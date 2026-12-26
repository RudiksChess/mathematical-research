import WordLowerFamily

/-!
# Local identities needed for lower realization

These hypotheses concern individual stack operations, independently of the
optimizer, word size and choice of parameter box. WordLower.all_local in WordLowerIndependent proves them.
-/
namespace WordLower
open GapSearch GapBudget WordSpectrum

/-- Multiplication of an ordinary coefficient sequence by 1+X. -/
def boost (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | j+1 => f (j+1) + f j

theorem boost_inj : Function.Injective boost := by
  intro f g h
  funext j
  induction j with
  | zero => exact congrFun h 0
  | succ j ih =>
    have h' := congrFun h (j+1)
    rw [boost,boost,ih] at h'
    exact Nat.add_right_cancel h'

/-- Equal after adjusting the two lengths by powers of 1+X. -/
def Aligned (w v : Word) : Prop :=
  ∀ i : ℕ, i = 1 ∨ i = 3 →
    boost^[v.length] (cuts i w) = boost^[w.length] (cuts i v)

theorem Aligned.same {w v : Word} (h : Aligned w v) (he : w.length = v.length) :
    Same w v := by
  unfold Aligned at h
  rw [he] at h
  exact ⟨(boost_inj.iterate _) (h 1 (Or.inl rfl)),(boost_inj.iterate _) (h 3 (Or.inr rfl))⟩

def Starts (i : ℕ) (w : Word) (j b : ℕ) : Prop :=
  cuts i w j = b ∧ ∀ d < j, cuts i w d = 0

/-- Leading terms on a and agreement of both endpoint records with b.
Middle order is u and hare order is u+δ. -/
structure Stage (a b : Packed) (t u δ h m : ℕ) : Prop where
  tortoise : Starts 1 a.w t 1
  hare : Starts 3 a.w (u+δ) h
  middle : Starts 2 a.w u m
  agreement : Aligned a.w b.w

def Ready (a b : Packed) (h m : ℕ) := Stage a b 0 1 1 h m

inductive Padding : Packed → Packed → Prop
  | add (a : Packed) (d : Bool) : Padding a (addLeaf a d)
  | extra (a : Packed) : Padding a (wrap a)

/-- Individual word identities. Only the final two clauses concern the
tight-permutation completion. The right word tracks endpoint agreement. -/
structure Local : Prop where
  raw_block : ∀ {g : Gap} (b : Witness g) (i i' : ℕ),
    Stage (raw b.B i) (raw b.B i') g.2 0 1 g.1 (beta b.B*(2*i+3)) ∧
    cuts 2 (raw b.B i).w 1 = beta b.B*(2*i+3)*(i+1) + gamma b.B
  modify : ∀ {a a' : Packed} {t h m : ℕ}, Stage a a' t 0 1 h m → ∀ j j' : ℕ,
    Stage (wrap (join a (unit (2*j+1)) 1 one))
      (wrap (join a' (unit (2*j'+1)) 1 one)) t 1 0 h
      (cuts 2 a.w 1 + (2*j+4)*m)
  passive_block : ∀ p, Nat.Prime p → Stage (passive p) (passive p) 0 1 0 p p
  combine_step : ∀ {a a' b b' : Packed} {t u δ h m s q n : ℕ},
    Stage a a' t u δ h m → Stage b b' s 1 0 q n →
    Stage (join a b 1 one) (join a' b' 1 one) (t+s) (u+1) δ (h*q) (m*n)
  lift_step : ∀ {a a' : Packed} {t u h m : ℕ},
    Stage a a' (t+1) (u+1) 1 h m → Stage (lift a) (lift a') t u 1 h m
  double_step : ∀ {a a' : Packed} {u h m : ℕ},
    Stage a a' 0 (u+1) 1 h m →
    Stage (join a (leaf false) 2 two) (join a' (leaf false) 2 two) 0 u 1 h m
  pad_left : ∀ {a a' b : Packed} {h m : ℕ},
    Padding a b → Ready a a' h m → Ready b a' h m
  pad_right : ∀ {a a' b : Packed} {h m : ℕ},
    Padding a' b → Ready a a' h m → Ready a b h m
  terminal : ∀ {a : Packed} {h m : ℕ}, (labels a 2).length % 2 = 1 →
    let v := (wrap (wrap a)).w
    Starts 1 v 0 1 → Starts 2 v 1 m → Starts 3 v 2 h →
    fertility 1 (completion a) = 1 ∧ fertility 2 (completion a) = m ∧
      fertility 3 (completion a) = h
  terminal_records : ∀ {a b : Packed},
    (labels a 2).length % 2 = 1 → (labels b 2).length % 2 = 1 →
    let v := (wrap (wrap a)).w
    let w := (wrap (wrap b)).w
    cuts 3 v 0 = 0 → cuts 3 v 1 = 0 → Aligned v w →
    Aligned (completion a) (completion b)

namespace Local
variable {t u h m : ℕ} {a b : Packed} (law : Local)
include law

theorem modified_block {g : Gap} (B : Witness g) (i j i' j' : ℕ) :
    Stage (modified B.B i j) (modified B.B i' j') g.2 1 0 g.1 (quadratic B.B i j) := by
  obtain ⟨hw,hc⟩ := law.raw_block B i i'
  have he := law.modify hw j j'
  rw [hc] at he
  unfold modified quadratic
  convert he using 1
  ring

theorem reduce_single (d : ℕ) (hs : Stage a b (t+d) (u+d) 1 h m) :
    Stage (lifts a d) (lifts b d) t u 1 h m := by
  induction d generalizing t u with
  | zero => exact hs
  | succ d ih =>
    rw [lifts,lifts]
    apply law.lift_step
    apply ih
    rwa [show t+1+d = t+(d+1) by omega,show u+1+d = u+(d+1) by omega]

theorem reduce_double (d : ℕ) (hs : Stage a b 0 (u+d) 1 h m) :
    Stage (reductions a d) (reductions b d) 0 u 1 h m := by
  induction d generalizing u with
  | zero => exact hs
  | succ d ih =>
    rw [reductions,reductions]
    apply law.double_step
    apply ih
    rwa [show u+1+d = u+(d+1) by omega]

/-- Combining any list of blocks with one middle cut in their leading term. -/
theorem combine_many {ι : Type} (s : List ι) (x y : ι → Packed)
    (T H M : ι → ℕ) (hs : Stage a b t u 1 h m)
    (blocks : ∀ i ∈ s, Stage (x i) (y i) (T i) 1 0 (H i) (M i)) :
    Stage (combine a (s.map x)) (combine b (s.map y)) (t+(s.map T).sum) (u+s.length)
      1 (h*(s.map H).prod) (m*(s.map M).prod) := by
  induction s generalizing a b t u h m with
  | nil => simpa [combine] using hs
  | cons i s ih =>
    have ht := law.combine_step hs (blocks i (by simp))
    have he := ih ht (fun j hj => blocks j (List.mem_cons_of_mem _ hj))
    simp only [combine,List.map_cons,List.foldl_cons,List.sum_cons,List.prod_cons,
      List.length_cons,Nat.add_assoc,Nat.mul_assoc] at he ⊢
    rwa [Nat.add_comm 1 s.length] at he

omit law in
private theorem pad_one (P : Packed → Prop)
    (step : ∀ {x y}, Padding x y → P x → P y) (ha : P a) (K : ℕ) : P (pad K a) := by
  unfold pad correct
  apply step (Padding.add _ _)
  suffices ∀ (x : Packed), P x → ∀ j, P (pairs x j) by
    apply this
    split
    · exact ha
    · exact step (Padding.extra _) ha
  intro x hx j
  induction j with
  | zero => exact hx
  | succ j ih => exact step (Padding.add _ _) ih

theorem padded (hs : Ready a b h m) (K : ℕ) :
    Ready (wrap (wrap (pad K a))) (wrap (wrap (pad K b))) h m := by
  have hl := pad_one (fun x => Ready x b h m) law.pad_left hs K
  have hr := pad_one (fun y => Ready (pad K a) y h m) law.pad_right hl K
  exact law.pad_left (.extra _) (law.pad_left (.extra _)
    (law.pad_right (.extra _) (law.pad_right (.extra _) hr)))

theorem finish_eq (hs : Ready a b h m) (K : ℕ) (ha : a.n+5 ≤ K) (hb : b.n+5 ≤ K) :
    fertility 1 (finish K a) = 1 ∧ fertility 2 (finish K a) = m ∧
      fertility 3 (finish K a) = h ∧ Same (finish K a) (finish K b) := by
  have ht := law.padded hs K
  have pa : (labels (pad K a) 2).length % 2 = 1 := odd_correct _
  have pb : (labels (pad K b) 2).length % 2 = 1 := odd_correct _
  obtain ⟨h1,h2,h3⟩ := law.terminal pa ht.tortoise ht.middle ht.hare
  refine ⟨h1,h2,h3,?_⟩
  have he := law.terminal_records pa pb (ht.hare.2 _ (by decide))
    (ht.hare.2 _ (by decide)) ht.agreement
  exact he.same ((finish_uniform K a ha).1.1.trans (finish_uniform K b hb).1.1.symm)

end Local
end WordLower
#print axioms WordLower.Local.finish_eq
