import Quarter.Coordinates
import Quarter.Tortoise

/-! # Interval layout extracted from a trace of an actual word -/
namespace Quarter.Interval
open Fertility Joint List Tortoise

variable {W : ℕ → ℕ} {l r i j k : ℕ} {u v w : Word} {x : ℕ}
  {L R xs : List (ℕ × ℕ)}

private theorem two_hits {i j : ℕ} (h : i < j) (hj : j < w.length)
    (a : w[i]'(by omega) = x) (b : w[j] = x) : 2 ≤ w.count x := by
  induction w generalizing i j with
  | nil => simp at hj
  | cons y w ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [length_cons, Nat.succ_lt_succ_iff] at hj
      simp only [getElem_cons_succ] at b
      cases i with
      | zero =>
        simp only [getElem_cons_zero] at a
        subst y
        have hx : x ∈ w := b ▸ getElem_mem (show j < w.length by simpa using hj)
        rw [count_cons_self]
        have := count_pos_iff.mpr hx
        omega
      | succ i =>
        simp only [getElem_cons_succ] at a
        have := ih (Nat.lt_of_succ_lt_succ h) hj a b
        rw [count_cons]
        omega

private theorem three_hits {i j k : ℕ} (h : i < j) (g : j < k) (hk : k < w.length)
    (a : w[i]'(by omega) = x) (b : w[j]'(by omega) = x) (c : w[k] = x) :
    3 ≤ w.count x := by
  induction w generalizing i j k with
  | nil => simp at hk
  | cons y w ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases k with
      | zero => omega
      | succ k =>
        simp only [length_cons, Nat.succ_lt_succ_iff] at hk
        simp only [getElem_cons_succ] at b c
        cases i with
        | zero =>
          simp only [getElem_cons_zero] at a
          subst y
          rw [count_cons_self]
          have := two_hits (Nat.lt_of_succ_lt_succ g) (show k < w.length by simpa using hk) b c
          omega
        | succ i =>
          simp only [getElem_cons_succ] at a
          have := ih (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ g) hk a b c
          rw [count_cons]
          omega

theorem letters_cap (bd : Bounded 2 w) (h : i < j) (g : j < k)
    (a : letters w i = letters w j) : letters w j ≠ letters w k := by
  intro b
  by_cases hk : k < w.length
  · have hh := three_hits (w:=w) h g hk (x:=letters w j)
      (by simpa [letters,show i < w.length by omega] using a)
      (by simp [letters,show j < w.length by omega]) (by simpa [letters,hk] using b.symm)
    have := bd (letters w j)
    omega
  unfold letters at b
  simp only [dif_neg hk] at b
  split at b
  · next hj =>
    have := List.le_sum_of_mem (getElem_mem hj)
    omega
  · omega

theorem Reads.member (h : Reads W l w) (hi : l ≤ i) (he : i < l+w.length) :
    W i ∈ w := by
  have a := h (i-l) (by omega)
  rw [Nat.add_sub_of_le hi] at a
  rw [a]
  exact getElem_mem _

theorem Reads.last_bound {s : Fertility.Mode} (h : Reads W l w) (ne : w ≠ [])
    (pos : 0 < score s w) (hi : l ≤ i) (he : i ≤ l+w.length-1) :
    W i ≤ W (l+w.length-1) := by
  obtain rfl|⟨u,y,e⟩ := eq_nil_or_concat w
  · contradiction
  rw [concat_eq_append] at e
  subst w
  have hm := h.member hi (by simp at he ⊢; omega)
  simp only [length_append, length_singleton, ← Nat.add_assoc,Nat.add_sub_cancel,h.last]
  exact Nat.le_of_lt_succ (Upper.last_bound pos (Nat.lt_succ_self _) _ hm)

private theorem inside_extend (xs : List (ℕ×ℕ)) {a b c d : ℕ}
    (hab : a ≤ b) (hcd : c ≤ d) : inside xs b c ≤ inside xs a d := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [inside, filter_cons, decide_eq_true_eq] at ih ⊢
    split_ifs <;> (try simp only [length_cons]) <;> omega

private theorem inside_disjoint (xs : List (ℕ×ℕ)) (pos : ∀ x ∈ xs, 0 < x.2)
    {a k b : ℕ} (ha : a ≤ k) (hb : k < b) :
    inside xs a k + inside xs (k+1) b ≤ inside xs a b := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have hp := pos x (by simp)
    specialize ih (fun x hx => pos x (by simp [hx]))
    simp only [inside, filter_cons, decide_eq_true_eq] at ih ⊢
    split_ifs <;> (try simp only [length_cons]) <;> omega

def Node (W : ℕ → ℕ) (xs : List (ℕ×ℕ)) (l r : ℕ) : Prop :=
  ∃ (u : Word) (L : List (ℕ×ℕ)), u ≠ [] ∧ l+u.length = r+1 ∧ Reads W l u ∧
    Trace u L ∧ ∀ i j, l ≤ i → i ≤ j → j ≤ r →
      inside xs i j = inside (translate l L) i j

theorem root_node (tr : Trace w xs) (ne : w ≠ []) :
    Node (letters w) xs 0 (w.length-1) := by
  have hn := length_pos_iff.mpr ne
  exact ⟨w,xs,ne,by omega,reads_letters _,tr,fun _ _ _ _ _ => by simp [translate]⟩

theorem Node.last (h : Node W xs l r) (hi : l ≤ i) (hr : i ≤ r) : W i ≤ W r := by
  obtain ⟨u,L,ne,eq,read,tr,_⟩ := h
  have := read.last_bound ne tr.positive hi (by omega)
  rwa [eq,Nat.add_sub_cancel] at this

theorem Node.balance (h : Node W xs l r) :
    levels W r - levels W l = (inside xs l r : ℤ) := by
  obtain ⟨u,L,ne,eq,read,tr,sub⟩ := h
  have hl := length_pos_iff.mpr ne
  have hd := level_diff read ne
  rw [eq,Nat.add_sub_cancel,tr.balance] at hd
  rw [hd,sub l r le_rfl (by omega) le_rfl]
  unfold inside
  rw [List.filter_eq_self.mpr]
  · simp [translate]
  rintro a ha
  obtain ⟨⟨i,n⟩,hi,rfl⟩ := List.mem_map.mp ha
  have := tr.bounds hi
  simp only [decide_eq_true_eq]
  omega


private theorem inside_split (l : ℕ) (a : Word) (L R : List (ℕ×ℕ)) (i j : ℕ) :
    inside (translate l (L ++ translate a.length R)) i j =
      inside (translate l L) i j + inside (translate (l+a.length) R) i j := by
  simp [inside,translate,map_map,Function.comp_def,add_assoc]

private theorem off_right (tr : Trace w L) (h : l+w.length ≤ i) :
    inside (translate l L) i j = 0 := by
  unfold inside
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  rintro a ha
  obtain ⟨⟨k,n⟩,hk,rfl⟩ := List.mem_map.mp ha
  have := tr.bounds hk
  simp only [decide_eq_true_eq]
  omega

private theorem off_left (tr : Trace w L) (h : j < l) :
    inside (translate l L) i j = 0 := by
  unfold inside
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  rintro a ha
  obtain ⟨⟨k,n⟩,hk,rfl⟩ := List.mem_map.mp ha
  have := tr.bounds hk
  simp only [decide_eq_true_eq]
  omega

theorem Reads.descent (h : Reads W l (u ++ v)) (hd : edge u v = -1) :
    W (l+u.length) < W (l+u.length-1) := by
  obtain rfl|⟨a,x,e⟩ := eq_nil_or_concat u
  · simp at hd
  rw [concat_eq_append] at e
  subst u
  cases v with
  | nil => simp at hd
  | cons y ys =>
    rw [edge_pair] at hd
    rw [h.right.head]
    simp only [length_append,length_singleton,← Nat.add_assoc,Nat.add_sub_cancel,h.left.last]
    unfold Joint.cmp at hd
    split_ifs at hd
    omega

theorem Node.split (h : Node W xs l r) (hl : l < r) :
    ∃ k, l ≤ k ∧ k < r ∧ Node W xs l k ∧
      (k+1 < r → Node W xs (k+1) (r-1)) ∧
      ((W k = W r) ∨ ((∀ i, l ≤ i → i < r → W i < W r) ∧
        (k+1 < r → W (k+1) < W k))) := by
  obtain ⟨u,L,ne,eq,read,tr,sub⟩ := h
  cases tr with
  | nil => contradiction
  | single x => simp at eq; omega
  | @lift w x L nw low tr =>
    simp only [length_append,length_singleton] at eq
    have el : l+w.length = r := by omega
    have ew : W r = x := el ▸ read.last
    refine ⟨r-1,by omega,by omega,⟨w,L,nw,by omega,read.left,tr,?_⟩,
      fun _ => by omega, Or.inr ⟨?_,fun _ => by omega⟩⟩
    · intro i j hi hij hj
      rw [sub i j hi hij (by omega)]
      simp only [inside,translate,map_cons,filter_cons,decide_eq_true_eq]
      rw [if_neg (by omega)]
    · intro i hi hj
      rw [ew]
      exact low _ (read.left.member hi (by omega))
  | @split a b x L R kind trL trR =>
    simp only [length_append,length_singleton] at eq
    have na : a ≠ [] := by cases kind with
      | twice => simp
      | fresh ne _ _ _ _ => exact ne
    have ha := length_pos_iff.mpr na
    have ew : W r = x := by
      have e := read.last
      rw [length_append,show l+(a.length+b.length) = r by omega] at e
      exact e
    refine ⟨l+a.length-1,by omega,by omega,⟨a,L,na,by omega,read.left.left,trL,?_⟩,?_,?_⟩
    · intro i j hi hij hj
      rw [sub i j hi hij (by omega),inside_split,off_left trR (by omega),add_zero]
    · intro nonempty
      rw [Nat.sub_add_cancel (by omega)]
      refine ⟨b,R,length_pos_iff.mp (by omega),by omega,read.left.right,trR,?_⟩
      intro i j hi hij hj
      rw [sub i j (by omega) hij (by omega),inside_split,off_right trL hi,zero_add]
    · cases kind with
      | twice =>
        left
        rw [ew]
        simp only [length_append,length_singleton,← Nat.add_assoc,Nat.add_sub_cancel]
        exact read.left.left.last
      | fresh _ _ low _ hd =>
        right
        constructor
        · intro i hi hj
          rw [ew]
          exact low _ (read.left.member hi (by simp;omega))
        · intro _
          rw [Nat.sub_add_cancel (by omega)]
          exact read.left.descent hd

def layout (tr : Trace w xs) (bd : Bounded 2 w) : Layout where
  W := letters w
  V := levels (letters w)
  K := inside xs
  node := Node (letters w) xs
  cap := letters_cap bd
  step := by
    intro i
    rw [levels]
    unfold Joint.cmp
    split_ifs <;> omega
  descent := by
    intro i hi
    rw [levels]
    unfold Joint.cmp
    split_ifs <;> omega
  extend := fun ha _ hd => inside_extend xs ha hd
  disjoint := inside_disjoint xs (by
    rintro ⟨i,n⟩ he
    exact lt_of_lt_of_le (by decide : 0 < 2) (tr.bounds he).1)
  last := fun h _ hi hr => h.last hi hr
  balance := fun h => h.balance
  split := fun h ht => h.split ht


theorem inside_root (tr : Trace w xs) (ne : w ≠ []) :
    inside xs 0 (w.length-1) = xs.length := by
  have h := (root_node tr ne).balance
  have hd := level_diff (reads_letters w) ne
  rw [zero_add,tr.balance] at hd
  omega

theorem root_level (tr : Trace w xs) (ne : w ≠ []) :
    levels (letters w) (w.length-1) - levels (letters w) 0 = (xs.length : ℤ) := by
  simpa [tr.balance] using level_diff (reads_letters w) ne

end Quarter.Interval
