import Quarter.Overlap
import Quarter.Upper
import Joint.Reduction

/-! The two product rules and the lift estimate for actual tortoise words. -/
namespace Quarter.Tortoise
open Upper
open Fertility Joint List
noncomputable section
local notation "T" => score Fertility.Mode.tortoise
variable {w : Word} {x : ℕ}

def G (w : Word) : Series := fun j => forest T j w

private def partialG (l w : Word) : Series
  | 0 => T (l ++ w)
  | j+1 => cuts T (forest T j) l w

private theorem shifted (l : Word) (hw : Below w x) (j : ℕ) :
    partialG l (w ++ [x]) (j+1) =
      partialG l (w ++ [x]) j + partialG l w (j+2) := by
  induction j generalizing w l with
  | zero =>
    induction w generalizing l with
    | nil =>
      simp [partialG,cuts,(single x).one,forest,empty,add_comm]
    | cons a w ih =>
      have hw' : Below w x := fun b h => hw b (mem_cons_of_mem _ h)
      simp only [partialG,cons_append,cuts] at ih ⊢
      have e : forest T 0 (a::(w ++ [x])) = forest T 1 (a::w) := binary _ _ _ hw
      rw [ih _ hw', e]
      simp only [forest,append_assoc,singleton_append]
      omega
  | succ j ih =>
    induction w generalizing l with
    | nil =>
      have e := ih [] (w:=[]) (by simp [Below])
      simp only [partialG, nil_append] at e ⊢
      rw [cuts,cuts,cuts,cuts,cuts,forest_empty,forest_empty]
      change _ * G [x] (j+1) + _ = _ * G [x] j + _ + _
      have ee : G [x] (j+1) = G [x] j + G [] (j+2) := by
        cases j <;> exact e
      rw [ee]
      simp [G,forest_empty]
      ring
    | cons a w id =>
      have hw' : Below w x := fun b h => hw b (mem_cons_of_mem _ h)
      have e : G ((a::w) ++ [x]) (j+1) = G ((a::w) ++ [x]) j + G (a::w) (j+2) := by
        cases j <;> exact ih [] hw
      simp only [partialG,cons_append,cuts] at id ⊢
      specialize id (l++[a]) hw'
      simp only [G,cons_append] at e
      rw [e,id]
      ring


private theorem partial_nil (l : Word) : partialG l [] = fun _ => T l := by
  funext j
  cases j <;> simp [partialG,cuts,forest_empty]

private theorem partial_start (u : Word) : partialG [] u = G u := by
  funext j
  cases j <;> rfl

private theorem partial_cons (l u : Word) (y j : ℕ) :
    partialG l (y::u) (j+1) = T l * G (y::u) j + partialG (l++[y]) u (j+1) := by
  rfl

private theorem conv_cons (l u : Word) (y j : ℕ) (f : Series) :
    conv (partialG l (y::u)) f (j+1) =
      T l * conv (G (y::u)) f j + conv (partialG (l++[y]) u) f (j+1) := by
  unfold conv
  rw [Finset.sum_range_succ',Finset.sum_range_succ' (f:=fun i =>
    partialG (l++[y]) u i * f (j+1-i))]
  simp only [partial_cons,add_mul,mul_assoc,Nat.succ_sub_succ_eq_sub,
    Finset.sum_add_distrib,Finset.mul_sum]
  simp only [partialG, append_assoc,singleton_append]
  ring

private theorem shiftedT (hw : Below w x) (j : ℕ) :
    G (w ++ [x]) (j+1) = G (w ++ [x]) j + G w (j+2) := by
  cases j <;> exact shifted [] hw _

def Join (a b : Word) (x : ℕ) : Prop :=
  Below b x ∧ a ≠ [] ∧
  (∀ p u v q, a = p ++ u → b = v ++ q → u ≠ [] → v ≠ [] → T (u ++ v) = 0) ∧
  (∀ p u, a = p ++ u → u ≠ [] → T (u ++ b ++ [x]) = T u * T b)

private theorem join_nil (l b : Word) (h : Join l b x) (j : ℕ) :
    partialG l (b ++ [x]) (j+1) = conv (partialG l []) (G b) (j+1) := by
  have aux (v q : Word) (e : b = v ++ q) (nv : v ≠ []) :
      cuts T (forest T j) (l ++ v) (q ++ [x]) = T l * T b := by
    induction q generalizing v with
    | nil =>
      rw [append_nil] at e
      subst v
      rw [nil_append,cuts,h.2.2.1 [] l b [] rfl (by simp) h.2.1 nv,zero_mul,zero_add,
        cuts,forest_empty,mul_one,h.2.2.2 [] l rfl h.2.1]
    | cons y q ih =>
      rw [cons_append,cuts,h.2.2.1 [] l v (y::q) rfl e h.2.1 nv,zero_mul,zero_add,
        append_assoc]
      exact ih (v++[y]) (by simp [e]) (by simp)
  have e : partialG l (b ++ [x]) (j+1) = T l * G (b ++ [x]) j + T l * T b := by
    cases b with
    | nil =>
      have e := h.2.2.2 [] l rfl h.2.1
      rw [append_nil] at e
      rw [nil_append,partialG,cuts,cuts,forest_empty,mul_one,e]
      rfl
    | cons y b =>
      rw [cons_append,partialG,cuts,aux [y] b rfl (by simp)]
      rfl
  rw [e,partial_nil]
  clear aux e
  induction j with
  | zero =>
    have e0 : G (b++[x]) 0 = G b 1 := binary _ _ _ h.1
    rw [e0]; simp [conv,Finset.sum_range_succ,G,forest]
  | succ j ih =>
    unfold conv at ih ⊢
    rw [shiftedT h.1, Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    rw [← ih]
    ring

private theorem join_aux (l u b : Word) (h : Join (l++u) b x) (j : ℕ) :
    partialG l (u ++ (b ++ [x])) j = conv (partialG l u) (G b) j := by
  induction j generalizing l u with
  | zero =>
    rw [conv_zero,partialG,partialG,← append_assoc,← append_assoc]
    exact h.2.2.2 [] _ rfl h.2.1
  | succ j ih =>
    induction u generalizing l with
    | nil => rw [append_nil] at h; exact join_nil l b h j
    | cons y u id =>
      have h' : Join ([] ++ (y::u)) b x := by
        refine ⟨h.1, by simp, ?_, ?_⟩
        · intro p t v q e
          exact h.2.2.1 (l++p) t v q (by simpa using congrArg (l++·) e)
        · intro p t e
          exact h.2.2.2 (l++p) t (by simpa using congrArg (l++·) e)
      have e := ih [] _ h'
      rw [partial_start,partial_start] at e
      rw [cons_append,partial_cons,← cons_append,e,id _ (by simpa using h),conv_cons]

theorem join_series {a b : Word} (h : Join a b x) :
    G (a ++ b ++ [x]) = conv (G a) (G b) := by
  funext j
  have e := join_aux [] a b h j
  rw [partial_start,partial_start,← append_assoc] at e
  exact e

private theorem suffix_mark {a p u : Word} (h : a ++ [x] = p ++ u) (nu : u ≠ []) :
    ∃ t, u = t ++ [x] ∧ a = p ++ t := by
  obtain rfl | ⟨t,y,e⟩ := eq_nil_or_concat u
  · contradiction
  rw [concat_eq_append] at e
  subst u
  rw [← append_assoc] at h
  obtain ⟨e,hxy⟩ := append_inj' h rfl
  simp at hxy
  exact ⟨t,by rw [hxy],e⟩

theorem twice_join {a b : Word} (ha : Below a x) (hb : Below b x) : Join (a ++ [x]) b x := by
  refine ⟨hb,by simp,?_,?_⟩
  · intro p u v q e f nu nv
    obtain ⟨t,rfl,_⟩ := suffix_mark e nu
    exact bad _ _ _ _ nv (below_append.mp (f ▸ hb : Below (v ++ q) x)).1
  · intro p u e nu
    obtain ⟨t,rfl,rfl⟩ := suffix_mark e nu
    rw [tortoise_gap (below_append.mp ha).2 hb,binary _ _ _ (below_append.mp ha).2]

def Separated (a b : Word) : Prop :=
  ∀ p u v q, a = p ++ u → b = v ++ q → u ≠ [] → v ≠ [] → T (u ++ v) = 0

private theorem forced (l u b : Word) (h : Separated (l ++ u) b) (hn : l++u ≠ [])
    (nb : b ≠ []) :
    cuts T T l (u ++ b) = T (l++u) * T b := by
  induction u generalizing l with
  | nil =>
    rw [append_nil] at h hn
    have hz (v q : Word) (e : b = v ++ q) (nv : v ≠ []) :
        cuts T T (l ++ v) q = 0 := by
      induction q generalizing v with
      | nil => rw [cuts,h [] _ _ _ rfl e hn nv,zero_mul]
      | cons y q ih =>
        rw [cuts,h [] _ _ _ rfl e hn nv,zero_mul,zero_add,append_assoc]
        exact ih (v++[y]) (by simp [e]) (by simp)
    cases b with
    | nil => contradiction
    | cons y b =>
      rw [nil_append,cuts,hz [y] b rfl (by simp),add_zero,append_nil]
  | cons y u ih =>
    rw [cons_append,cuts,← cons_append,h l _ b [] rfl (by simp) (by simp) nb,
      mul_zero,zero_add,ih _ (by simpa using h) (by simp)]
    simp

theorem separated_join {a b : Word} (ha : a ≠ []) (hb : b ≠ [])
    (h : Separated a b) (hw : Below (a ++ b) x) : Join a b x := by
  refine ⟨(below_append.mp hw).2,ha,h,?_⟩
  intro p u e nu
  subst a
  rw [append_assoc] at hw
  rw [binary _ _ _ (below_append.mp hw).2]
  apply forced [] u b _ nu hb
  intro l t v q f
  exact h (p++l) t v q (by simpa using congrArg (p++·) f)


/-- Coefficient inequality implied by nonnegative z-polynomials of degree n.
It is preserved directly without converting series into polynomials. -/
def Degree (f : Series) (n : ℕ) : Prop :=
  ∀ j, (j+1) * f (j+1) ≤ (n+j) * f j

theorem Degree.mul {f g : Series} {m n : ℕ} (hf : Degree f m) (hg : Degree g n) :
    Degree (conv f g) (m+n) := by
  intro j
  unfold conv
  rw [Finset.mul_sum,Finset.mul_sum]
  calc
    _ = (∑ i ∈ Finset.range (j+2), i * f i * g (j+1-i)) +
        ∑ i ∈ Finset.range (j+2), f i * ((j+1-i)*g (j+1-i)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hij : i ≤ j+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      calc
        _ = (i+(j+1-i)) * (f i * g (j+1-i)) := by rw [Nat.add_sub_of_le hij]
        _ = _ := by ring
    _ ≤ _ := by
      rw [Finset.sum_range_succ',Finset.sum_range_succ (f:=fun i =>
        f i * ((j+1-i)*g (j+1-i)))]
      simp only [zero_mul, add_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_self, mul_zero]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [show j+1-i = j-i+1 by omega]
      refine (Nat.add_le_add (Nat.mul_le_mul_right _ (hf i))
        (Nat.mul_le_mul_left _ (hg (j-i)))).trans_eq ?_
      rw [show m+n+j = m+i+(n+(j-i)) by omega]
      ring

theorem degree_empty : Degree (G []) 1 := by
  intro j
  simp [G,forest_empty,add_comm]

theorem degree_lift (hw : Below w x) (d : Degree (G w) (w.length+1)) :
    Degree (G (w++[x])) ((w++[x]).length+1) := by
  intro j
  simp only [length_append,length_singleton]
  have hs (i : ℕ) :
      (i+1) * G w (i+2) ≤ (w.length+1) * G (w++[x]) i := by
    induction i with
    | zero =>
      rw [show G (w++[x]) 0 = G w 1 from binary _ _ _ hw]
      nlinarith only [d 1, Nat.zero_le (G w 1), Nat.zero_le (w.length * G w 1)]
    | succ i ih =>
      rw [shiftedT hw]
      nlinarith only [d (i+1+1), ih, Nat.zero_le (G w (i+2)), Nat.zero_le (w.length * G w (i+2))]
  rw [shiftedT hw]
  nlinarith only [hs j]

inductive Split : Word → Word → ℕ → Prop where
  | twice {a b x : _} : Below a x → Below b x → Split (a ++ [x]) b x
  | fresh {a b x : _} : a ≠ [] → b ≠ [] → Below (a ++ b) x → Separated a b →
      edge a b = -1 → Split a b x

/-- Each entry stores the zero-based left endpoint and the length of a lift. -/
def translate (n : ℕ) (L : List (ℕ × ℕ)) := L.map (fun e => (n + e.1, e.2))

inductive Trace : Word → List (ℕ × ℕ) → Prop where
  | nil : Trace [] []
  | single (x : ℕ) : Trace [x] []
  | lift {w x L : _} : w ≠ [] → Below w x → Trace w L →
      Trace (w ++ [x]) ((0,w.length+1)::L)
  | split {a b x L R : _} : Split a b x → Trace a L → Trace b R →
      Trace (a ++ b ++ [x]) (L ++ translate a.length R)

variable {a b : Word} {L R : List (ℕ × ℕ)}

theorem Split.join (h : Split a b x) : Join a b x := by
  cases h with
  | twice ha hb => exact twice_join ha hb
  | fresh na nb hw e _ => exact separated_join na nb e hw

theorem Split.score_eq (h : Split a b x) :
    T (a ++ b ++ [x]) = T a * T b := h.join.2.2.2 [] a rfl h.join.2.1

theorem Split.balance (h : Split a b x) : bal (a++b++[x]) = bal a + bal b := by
  cases h with
  | fresh na nb hw _ e =>
    rw [bal_last hw (by simp [na]),bal_join,e]
    omega
  | @twice a b x ha hb =>
    cases b with
    | nil => rw [append_nil,bal_join (a++[x]) [x],edge_pair]; simp [Joint.cmp,bal]
    | cons y b =>
      have hy := hb y (by simp)
      rw [append_assoc (a++[x]),bal_join,bal_last hb (by simp),cons_append,edge_pair]
      simp [Joint.cmp,hy,not_lt.mpr hy.le]
      omega

theorem Trace.balance (h : Trace w L) : bal w = (L.length : ℤ) := by
  induction h with
  | nil | single => simp [bal]
  | lift ne low _ ih => rw [bal_last low ne,ih]; simp
  | split s _ _ hl hr => rw [s.balance,hl,hr]; simp [translate]

theorem Trace.positive (h : Trace w L) : 0 < T w := by
  induction h with
  | nil => rw [empty]; decide
  | single x => rw [(Joint.single x).one]; decide
  | @lift w x L ne low _ ih =>
    rw [binary _ _ _ low]
    cases w with
    | nil => contradiction
    | cons y w => rw [cuts,empty,one_mul]; omega
  | split s _ _ hl hr => rw [s.score_eq]; exact Nat.mul_pos hl hr

theorem Trace.bounds (h : Trace w L) {i n : ℕ} (e : (i,n) ∈ L) :
    2 ≤ n ∧ i+n ≤ w.length := by
  induction h generalizing i with
  | nil | single => contradiction
  | @lift w x L ne low _ ih =>
    have len := length_pos_iff.mpr ne
    simp only [length_append,length_singleton]
    rcases mem_cons.mp e with e | e
    · simp at e
      omega
    · have := ih e
      omega
  | @split a b x L R s _ _ hl hr =>
    simp only [length_append,length_singleton]
    rcases mem_append.mp e with e | e
    · have := hl e
      omega
    · obtain ⟨⟨k,t⟩,he,eq⟩ := mem_map.mp e
      simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      have := hr he
      omega

theorem Trace.degree (h : Trace w L) : Degree (G w) (w.length+1) := by
  induction h with
  | nil => exact degree_empty
  | single x => exact degree_lift (w:=[]) (x:=x) (by simp [Below]) degree_empty
  | lift _ low _ ih => exact degree_lift low ih
  | @split a b x L R s _ _ hl hr =>
    rw [join_series s.join,show (a++b++[x]).length+1 = a.length+1+(b.length+1) by
          simp only [length_append,length_singleton]; omega]
    exact hl.mul hr

theorem Trace.gain (h : Trace w L) (hw : Below w x) :
    T (w++[x]) ≤ (w.length+1) * T w := by
  rw [binary _ _ _ hw]
  have e := h.degree 0
  rw [zero_add, one_mul, add_zero] at e
  exact e

theorem Trace.product (h : Trace w L) : T w ≤ (L.map Prod.snd).prod := by
  induction h with
  | nil => simp [empty]
  | single x => simp [(Joint.single x).one]
  | lift _ low t ih =>
    rw [map_cons,prod_cons]
    exact (t.gain low).trans (Nat.mul_le_mul_left _ ih)
  | split s _ _ hl hr =>
    rw [s.score_eq,map_append,prod_append]
    simpa [translate,Function.comp_def] using Nat.mul_le_mul hl hr


theorem Trace.log_bound (h : Trace w L) :
    Real.log (T w) ≤ (L.map fun e => Real.log (e.2 : ℝ)).sum := by
  induction h with
  | nil => simp [empty]
  | single x => simp [(Joint.single x).one]
  | @lift w x L ne low t ih =>
    have hp := t.positive
    have hpos : 0 < T (w++[x]) := (Trace.lift ne low t).positive
    have e := Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr (t.gain low))
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at e
    exact e.trans (add_le_add le_rfl ih)
  | split s l r hl hr =>
    have hl' := l.positive
    have hr' := r.positive
    rw [s.score_eq,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
      map_append,sum_append]
    simpa [translate,Function.comp_def] using add_le_add hl hr

private theorem no_cross (pa : 0 < T a) (pb : 0 < T b) (neg : T (a++b) = 0) :
    Separated a b := by
  intro l u v r e f nu nv
  subst a b
  by_contra! h
  have h1 := overlap pa (Nat.pos_of_ne_zero h) nu
  have h2 := overlap h1 pb nv
  rw [append_assoc (l++u),neg] at h2
  omega

private theorem split_first (bd : Bounded 2 (a++b++[x]))
    (pa : 0 < T a) (ha : Below a (x+1)) (hb : Below b x) :
    Split a b x ∨ Below (a++b) x := by
  by_cases hx : x ∈ a
  · left
    obtain rfl | ⟨u,y,e⟩ := eq_nil_or_concat a
    · contradiction
    rw [concat_eq_append] at e
    subst a
    have hy := ha y (by simp)
    have hyx : y = x := by
      by_contra h
      have h' := last_bound pa (by omega : y < x)
      exact (Nat.lt_irrefl x) (h' x hx)
    subst y
    refine Split.twice ?_ hb
    intro y h
    have h' := ha y (by simp [h])
    by_contra hlt
    obtain rfl : y = x := by omega
    have hcnt := count_pos_iff.mpr h
    specialize bd y
    simp only [count_append,count_singleton_self] at bd
    omega
  · right
    refine below_append.mpr ⟨?_,hb⟩
    intro y h
    have h' := ha y h
    have : y ≠ x := fun e => hx (e ▸ h)
    omega

/-- The exact trace exists for every positive word of multiplicity at most two. -/
theorem exists_trace {w : Word} (bd : Bounded 2 w) (p : 0 < T w) : ∃ L, Trace w L := by
  obtain rfl | ⟨u,x,e⟩ := eq_nil_or_concat w
  · exact ⟨_,Trace.nil⟩
  rw [concat_eq_append] at e
  subst w
  by_cases hu : u = []
  · subst u
    exact ⟨_, Trace.single x⟩
  obtain ⟨i,h⟩ := Joint.positive.mp p
  obtain ⟨_,_,a,b,_,rfl,l,r,ha,hb⟩ := invert h
  have pa := Joint.positive.mpr ⟨_,l⟩
  have pb := Joint.positive.mpr ⟨_,r⟩
  have bd' : Bounded 2 (a++b) := by
    intro y
    have := bd y
    rw [count_append] at this
    omega
  have build : Split a b x → ∃ L, Trace (a++b++[x]) L := by
    intro s
    have ba : Bounded 2 a := by
      intro y
      have := bd' y
      rw [count_append] at this
      omega
    have bb : Bounded 2 b := by
      intro y
      have := bd' y
      rw [count_append] at this
      omega
    obtain ⟨L,hl⟩ := exists_trace ba pa
    obtain ⟨R,hr⟩ := exists_trace bb pb
    exact ⟨_,Trace.split s hl hr⟩
  rcases split_first bd pa ha hb with s | low
  · exact build s
  by_cases neg : T (a++b) = 0
  · have na : a ≠ [] := by
      rintro rfl
      simp at neg
      omega
    have nb : b ≠ [] := by
      rintro rfl
      simp at neg
      omega
    exact build (.fresh na nb low (no_cross pa pb neg) (descend pa pb neg))
  · obtain ⟨L,hL⟩ := exists_trace bd' (Nat.pos_of_ne_zero neg)
    exact ⟨_, Trace.lift hu low hL⟩
termination_by w.length
decreasing_by all_goals subst_vars; simp <;> omega

theorem gain (bd : Bounded 2 w) (p : 0 < T w) (hw : Below w x) :
    T (w ++ [x]) ≤ (w.length+1) * T w := by
  obtain ⟨_,h⟩ := exists_trace bd p
  exact h.gain hw


end
end Quarter.Tortoise
