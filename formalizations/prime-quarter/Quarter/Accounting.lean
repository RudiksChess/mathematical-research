import Quarter.Lifts
import Quarter.Coordinates

/-!
Counting the same lifts twice, first excluding short lifts, then excluding
all lifts that fit in a deep subtree. Intervals in this file are half-open,
given by a start and a length. Multiplicities in the list are retained.
-/
namespace Quarter.Upper.Tree
open Classical Real
noncomputable section
abbrev Lifts := List (ℕ × ℕ)

def within (l n : ℕ) (x : ℕ × ℕ) := l ≤ x.1 ∧ x.1 + x.2 ≤ l+n

def count (L : Lifts) (P : ℕ → Prop) (l n : ℕ) :=
  (L.filter fun x => decide (within l n x ∧ P x.2)).length

def raw (L : Lifts) (l n : ℕ) := count L (fun _ => True) l n

variable {L : Lifts} {P : ℕ → Prop} {l n m k Z : ℕ}

theorem raw_eq (L : Lifts) (l : ℕ) {n : ℕ} (hn : 0 < n) :
    raw L l n = Interval.inside L l (l+n-1) := by
  simp [raw,count,Interval.inside,within, Nat.sub_add_cancel (show 1 ≤ l+n by omega)]

theorem count_cons (x : ℕ × ℕ) :
    count (x::L) P l n = count L P l n + (if within l n x ∧ P x.2 then 1 else 0) := by
  by_cases h : within l n x ∧ P x.2 <;>
    simp only [count,List.filter_cons,h,and_true,decide_true,decide_false,Bool.false_eq_true,
      if_true,if_false,List.length_cons,Nat.add_zero]

theorem count_mono (h : n ≤ m) : count L P l n ≤ count L P l m := by
  induction L with
  | nil => simp [count]
  | cons x xs ih =>
    rw [count_cons,count_cons]
    have hsub : within l n x ∧ P x.2 → within l m x ∧ P x.2 :=
      fun e => ⟨⟨e.1.1,e.1.2.trans (Nat.add_le_add_left h l)⟩,e.2⟩
    split_ifs <;> first | omega | exact (by tauto)

theorem count_add (pos : ∀ x ∈ L, 0 < x.2) :
    count L P l n + count L P (l+n) m ≤ count L P l (n+m) := by
  induction L with
  | nil => simp [count]
  | cons x xs ih =>
    specialize ih (fun y hy => pos y (List.mem_cons_of_mem _ hy))
    have hx := pos x (by simp)
    rw [count_cons,count_cons,count_cons]
    by_cases px : P x.2
    · simp only [px,and_true,within]
      split_ifs <;> omega
    simpa only [px,and_false,if_false,Nat.add_zero] using ih

theorem count_all (h : ∀ j, j ≤ n → P j) :
    raw L l n ≤ count L P l n := by
  unfold raw
  induction L with
  | nil => simp [count]
  | cons x xs ih =>
    rw [count_cons,count_cons]
    by_cases a : within l n x
    · have e := h x.2 (by unfold within at a;omega)
      simp only [a,e,and_true,if_true]; omega
    simpa only [a,false_and,if_false,Nat.add_zero] using ih

theorem all_short (h : L.length ≤ raw L l n) : ∀ x ∈ L, x.2 ≤ n := by
  have hf : (L.filter fun x => decide (within l n x ∧ True)) = L :=
    List.filter_sublist.eq_of_length_le (by simpa [raw,count] using h)
  intro x hx
  have ha := (List.filter_eq_self.mp hf) _ hx
  simp [within] at ha
  omega

/-- Local data for the two truncations. A small spare requires one
interval inequality. A full join never increases the balance.
Artificial binary joins may have no extra root letters. -/
inductive Marked (Z : ℕ) (L : Lifts) : Tree → ℕ → ℕ → ℤ → Prop where
  | unit {B n hn h l d : _} : d ≤ 0 → Marked Z L (.unit B n hn h) l n d
  | stop {B hb h l n d : _} : n ≤ Z → d ≤ (raw L l n : ℤ) + 1 →
      Marked Z L (.stop B hb h) l n d
  | join {K h t u l n m a b r d : _} :
      Marked Z L t l n a → Marked Z L u (l+n) m b →
      n + m ≤ r → r ≤ n + m + 2 → d ≤ a + b →
      Marked Z L (.join K h t u) l r d
  | spare {mode c l n a r d : _} :
      Marked Z L c l n a → n ≤ r → r ≤ n+2 → d ≤ a+1 →
      d ≤ (raw L l r : ℤ)+1 → Marked Z L (.spare mode c) l r d

variable {t u : Tree} {d : ℤ}

theorem Marked.width (h : Marked Z L t l n d) : n ≤ t.widthBound Z := by
  induction h <;> simp only [widthBound] <;> omega

theorem Marked.short (h : Marked Z L t l n d) (pos : ∀ x ∈ L, 0 < x.2) :
    d ≤ (count L (· ≤ Z) l n : ℤ) + t.spares + t.stops := by
  induction h with
  | unit => omega
  | @stop _ _ _ l n d le hi =>
    have hh := count_all (L:=L) (l:=l) (P:=(· ≤ Z)) (n:=n) (fun _ hj => hj.trans le)
    simp only [spares,stops]; omega
  | @join _ _ t u l n m _ _ r _ _ _ le _ _ ih jh =>
    have hh := (count_add (P:=(· ≤ Z)) (n:=n) (l:=l) (m:=m) pos).trans (count_mono le)
    simp only [spares,stops,Nat.cast_add]; omega
  | @spare _ c l n _ r _ _ le _ _ _ ih =>
    have hh := count_mono (P:=(· ≤ Z)) (L:=L) (l:=l) le
    simp only [spares,stops,Nat.cast_add,Nat.cast_one]; omega

def cheap (t : Tree) (Z n : ℕ) := n ≤ Z ∨ ∃ j, 2 ≤ j ∧ Span Z t j n

/-- Below a shift of one, every further expanded spare is deep. -/
theorem Marked.second (h : Marked Z L t l n d) (pos : ∀ x ∈ L, 0 < x.2)
    (embed : ∀ j m, Span Z t j m → Span Z u (1+j) m) :
    d ≤ (count L (cheap u Z) l n : ℤ) + t.spares + t.exposedStops := by
  induction h with
  | unit => omega
  | @stop _ _ _ l n d le hi =>
    have hh := count_all (L:=L) (l:=l) (P:=cheap u Z) (n:=n)
      (fun _ hj => Or.inl (hj.trans le))
    simp only [spares,exposedStops]; omega
  | @join K one t v l n m _ _ r _ _ _ le _ _ ih jh =>
    specialize ih (fun j m hj => embed j m (.left K one v hj))
    specialize jh (fun j m hj => embed j m (.right K one t hj))
    have hh := (count_add (P:=cheap u Z) (n:=n) (l:=l) (m:=m) pos).trans (count_mono le)
    simp only [spares,exposedStops,Nat.cast_add]; omega
  | @spare mode c l n a r d mark _ hr _ hi _ =>
    have hh := count_all (L:=L) (l:=l) (P:=cheap u Z) (n:=r)
      (fun j hj => Or.inr ⟨1+mode.loss,by have := mode.range; omega,
        embed _ _ (.here mode c (hj.trans (by simp only [widthBound]; have := mark.width; omega)))⟩)
    simp only [spares,exposedStops,Nat.cast_add,Nat.cast_one]; omega


theorem Marked.medium {mode : Mode} {c : Tree}
    (h : Marked Z L (.spare mode c) l n d) (pos : ∀ x ∈ L, 0 < x.2) :
    d ≤ (count L (cheap (.spare mode c) Z) l n : ℤ) + (Tree.spare mode c).spares +
      (if mode.loss = 1 then c.exposedStops else 0 : ℕ) := by
  have hw := h.width
  cases h with
  | @spare _ _ _ m a _ _ child mn _ _ hi =>
    by_cases e : mode.loss = 1
    · have em : ∀ j r, Span Z c j r → Span Z (.spare mode c) (1+j) r := by
        intro j r hj
        simpa only [e] using Span.down mode hj
      have h₁ := child.second pos em
      have h₂ := count_mono (L:=L) (P:=cheap (.spare mode c) Z) (l:=l) mn
      simp only [e,if_true,spares,Nat.cast_add,Nat.cast_one]
      omega
    · have h₁ := count_all (L:=L) (l:=l) (P:=cheap (.spare mode c) Z) (n:=n)
        (fun j hj => Or.inr ⟨mode.loss,by have := mode.range; omega,.here mode c (hj.trans hw)⟩)
      simp only [e,if_false,spares,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      omega

def rateFor (t : Tree) (Z n : ℕ) : ℕ :=
  if n ≤ Z then 0 else if cheap t Z n then 1 else 2

theorem usage :
    count L (· ≤ Z) l n + count L (cheap t Z) l n +
      (L.map (fun x => rateFor t Z x.2)).sum ≤ 2*L.length := by
  induction L with
  | nil => simp [count]
  | cons x xs ih =>
    simp only [count,List.filter_cons,decide_eq_true_eq,List.length_cons,
      List.map_cons,List.sum_cons] at ih ⊢
    conv_lhs => enter [2,1]; unfold rateFor
    by_cases h : within l n x <;> by_cases h₁ : x.2 ≤ Z <;> by_cases h₂ : cheap t Z x.2 <;>
      simp only [h,h₁,h₂,and_true,and_false,if_true,if_false,List.length_cons] <;> omega


theorem Marked.located {mode : Mode} {c : Tree} {p z s : ℕ}
    (h : Marked Z L (.spare mode c) l n d) (pos : ∀ x ∈ L, 0 < x.2)
    (hall : L.length ≤ raw L l n) (hd : (L.length : ℤ) ≤ d)
    (hZ : 0 < Z) (hb : log Z ≤ 5 * (log p)^(5/6:ℝ))
    (hs : (s:ℝ) ≤ (log p)^(1/6:ℝ)) (he : (Tree.spare mode c).series 0 = p)
    (ht : (Tree.spare mode c).Truncated p s)
    (hz : z ≤ (L.map Prod.snd).prod) (hn : (L.length:ℝ) ≤ 2*log p) :
    Located p z := by
  let tree := Tree.spare mode c
  let xs := L.map fun x => (x.2,rateFor tree Z x.2)
  refine ⟨Z,hZ,hb,Or.inr ⟨s,mode,c,xs,hs,he,ht,?_,?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hp := pos y hy
    have hw := (all_short hall y hy).trans h.width
    unfold rateFor
    split
    · exact .small hp ‹_›
    split
    · rename_i hc
      rcases hc with h₁|⟨j,hj,sp⟩
      · contradiction
      exact .deep hp hj sp
    exact .outer hp mode.range.1 (.here mode c hw)
  · simpa [xs,List.map_map,Function.comp_def] using hz
  · simpa [xs] using hn
  · have h₁ := h.short pos
    have h₂ := h.medium pos
    have h₃ := usage (L:=L) (l:=l) (n:=n) (t:=tree) (Z:=Z)
    simp only [xs,List.map_map,Function.comp_def,mass,tree]
    simp only [tree] at h₃
    change d ≤ _ + _ + (c.stops : ℤ) at h₁
    omega

theorem small_located {p z : ℕ}
    (hall : L.length ≤ raw L l n) (hsmall : n ≤ Z)
    (hZ : 0 < Z) (hb : log Z ≤ 5 * (log p)^(5/6:ℝ))
    (hz : z ≤ (L.map Prod.snd).prod) (hn : (L.length:ℝ) ≤ 2*log p) :
    Located p z := by
  refine ⟨Z,hZ,hb,Or.inl ⟨L.length,hn,hz.trans ?_⟩⟩
  have le := all_short hall
  clear hall hz hn
  induction L with
  | nil => simp
  | cons x tail ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul ((le x (by simp)).trans hsmall)
      (ih (fun y hy => le y (List.mem_cons_of_mem _ hy)))

end
end Quarter.Upper.Tree
