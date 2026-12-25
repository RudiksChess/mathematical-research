import GapBudget

/-!
# Upper recursion of the fixed-endpoint classification

The input is a trace of local word decompositions and local numerical inequalities.
The proof tracks simultaneously the retained gap list, its product and cost,
and a rational bound for the evaluated middle cut polynomial.  Deriving a trace
from an actual word and proving the short-gap and terminal slot estimates remain
combinatorial arguments in the paper.  This module does not assume a global
growth bound or feasibility of a trace's output list.
-/

namespace EndpointUpper
open GapBudget

/-- Properties used of the number of prime factors counted with multiplicity. -/
structure Factors (Ω : Nat → Nat) : Prop where
  one : Ω 1 = 0
  mul : ∀ x y, 0 < x → 0 < y → Ω (x*y) = Ω x + Ω y
  pos : ∀ x, 2 ≤ x → 0 < Ω x

abbrev W := {x : Rat // 0 ≤ x}

/-- Parameters n ≥ 1 and L ≥ 1 are the evaluation scale and a uniform bound on
small words. The indices are hare leading coefficient, tortoise order, hare
order, retained list and a nonnegative rational mass. The mass is intended as
n^v (1+1/n)^(-3|A|) times the greater of C₂(A;1/n) and Z(A)/n where Z is the
crossing precursor for a singleton or a fresh single maximum, zero elsewhere.

For a full separated run, the coefficient multiplier is 1 for a single
maximum and 2 for the pair, accounting for both possible cut types. For a
short gap, only a positive crossing with a terminal pair costs the two
extra powers of n. The constructor `active` charges a retained entry in that case. -/
inductive Trace (R : Gap → Prop) (n L : Nat) :
    Nat → Nat → Nat → List Gap → W → Prop where
  | flat {x : W} (hx : x.val ≤ (↑(1 : Nat) : Rat)) : Trace R n L 1 0 0 [] x
  | concat {h t v gs x h' t' v' gs' y} {z : W}
      (left : Trace R n L h t v gs x) (right : Trace R n L h' t' v' gs' y)
      (hz : z.val ≤ x.val * y.val) :
      Trace R n L (h*h') (t+t'+1) (v+v'+1) (gs++gs') z
  | lift {h t v gs x a} {z : W}
      (child : Trace R n L h t v gs x) (ht : 1 ≤ t) (ha : 1 ≤ a) (hv : a ≤ v)
      (hz : z.val ≤ x.val) :
      Trace R n L h (t-1) (v-a) gs z
  | short {p t : Nat} {z : W}
      (hp : 2 ≤ p) (hz : z.val ≤ ↑L) : Trace R n L p t 0 [] z
  | separated {h t v gs x h' t' v' gs' y b} {z : W}
      (left : Trace R n L h t v gs x) (gap : Trace R n L h' t' v' gs' y)
      (hb : b = 1 ∨ b = 2) (hv : b ≤ v')
      (hz : z.val ≤ ↑b * (x.val * y.val)) :
      Trace R n L (h*h') (t+t') (v+(v'-b)+1) (gs++gs') z
  | passive {h t v gs x p t'} {z : W}
      (left : Trace R n L h t v gs x) (hp : 2 ≤ p) (hz : z.val ≤ ↑L * x.val) :
      Trace R n L (h*p) (t+t') (v+1) gs z
  | active {h t v gs x p t'} {z : W}
      (left : Trace R n L h t v gs x) (hp : 3 ≤ p) (hr : R (p,t'))
      (hz : z.val ≤ ↑(2*L*n^2 : Nat) * x.val) :
      Trace R n L (h*p) (t+t') (v+1) ((p,t')::gs) z

theorem product_append (xs ys : List Gap) : product (xs++ys) = product xs * product ys := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih => simp only [List.cons_append, product, ih, Nat.mul_assoc]

theorem cost_append (Ω : Nat → Nat) (xs ys : List Gap) :
    cost Ω (xs++ys) = cost Ω xs + cost Ω ys := by
  induction xs with
  | nil => simp [cost]
  | cons x xs ih => simp only [List.cons_append, cost, ih, Nat.add_assoc]

/-- A stronger form of the cost inequality avoids subtraction in Nat. -/
structure Valid (R : Gap → Prop) (Ω : Nat → Nat) (h t v : Nat) (gs : List Gap) : Prop where
  pos : 0 < h
  all : ∀ g ∈ gs, 3 ≤ g.1 ∧ R g
  divides : product gs ∣ h
  budget : cost Ω gs + v ≤ Ω h + t

variable {R : Gap → Prop} {Ω : Nat → Nat} {n L h t v : Nat} {gs : List Gap} {x : W}

private theorem validAppend {h' t' v' t'' v'' : Nat} {gs' : List Gap} (f : Factors Ω)
    (a : Valid R Ω h t v gs) (b : Valid R Ω h' t' v' gs')
    (drop : v''+t+t' ≤ v+v'+t'') : Valid R Ω (h*h') t'' v'' (gs++gs') := by
  refine ⟨Nat.mul_pos a.pos b.pos, ?_, ?_, ?_⟩
  · intro g hg
    exact (List.mem_append.mp hg).elim (a.all g) (b.all g)
  · rw [product_append]
    exact Nat.mul_dvd_mul a.divides b.divides
  · rw [cost_append, f.mul _ _ a.pos b.pos]
    have := a.budget
    have := b.budget
    omega

theorem valid (f : Factors Ω) (tr : Trace R n L h t v gs x) : Valid R Ω h t v gs := by
  induction tr with
  | flat _ => exact ⟨by decide, by simp, Nat.dvd_refl _, Nat.zero_le _⟩
  | concat _ _ _ a b => exact validAppend f a b (by omega)
  | lift _ _ _ _ _ a =>
    refine ⟨a.pos,a.all,a.divides,?_⟩
    have := a.budget
    omega
  | short hp _ => exact ⟨by omega,by simp,Nat.one_dvd _,Nat.zero_le _⟩
  | separated _ _ _ _ _ a b => exact validAppend f a b (by omega)
  | passive _ hp _ a =>
    refine ⟨Nat.mul_pos a.pos (by omega),a.all,Nat.dvd_mul_right_of_dvd a.divides _,?_⟩
    rw [f.mul _ _ a.pos (by omega)]
    have := f.pos _ hp
    have := a.budget
    omega
  | @active h t v gs x p t' z _ hp hr _ a =>
    refine ⟨Nat.mul_pos a.pos (by omega),?_,?_,?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact ⟨hp,hr⟩
      · exact a.all _ hmem
    · rw [product,Nat.mul_comm h p]
      exact Nat.mul_dvd_mul_left p a.divides
    · rw [cost, f.mul _ _ a.pos (by omega)]
      dsimp only
      have := f.pos p (by omega)
      have := a.budget
      omega

theorem feasible (f : Factors Ω) (tr : Trace R n L h 1 3 gs x) :
    2 ≤ Ω h ∧ Feasible R Ω h gs := by
  have hval := valid f tr
  have := hval.budget
  exact ⟨by omega,hval.all,hval.divides,by omega⟩

#print axioms feasible

def bound (L n a b : Nat) := (2*L)^a * n^b

private theorem bound_prod (L n i j a b : Nat) :
    bound L n i j * bound L n a b = bound L n (i+a) (j+b) := by
  unfold bound
  rw [Nat.pow_add,Nat.pow_add]
  ac_rfl

private theorem bound_mono {i j a b : Nat} (hL : 0 < L) (hn : 0 < n)
    (ha : i ≤ a) (hb : j ≤ b) :
    bound L n i j ≤ bound L n a b :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ha) (Nat.pow_le_pow_right hn hb)

private theorem times {a b : Nat} {z y : Rat}
    (hz : z ≤ ↑a) (hy : y ≤ ↑b) (hy0 : 0 ≤ y) : z*y ≤ ↑(a*b : Nat) := by
  rw [Rat.natCast_mul]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hz hy0)
    (Rat.mul_le_mul_of_nonneg_left hy Rat.natCast_nonneg)

private theorem scale {i j a b d e u : Nat} {y : Rat} (hL : 0 < L) (hn : 0 < n)
    (hy : y ≤ ↑(bound L n i j)) (hy0 : 0 ≤ y)
    (hu : u ≤ bound L n a b) (hi : a+i ≤ d) (hj : b+j ≤ e) :
    ↑u * y ≤ ↑(bound L n d e) := by
  have hh := times (Rat.natCast_le_natCast.mpr hu) hy hy0
  rw [bound_prod] at hh
  exact Rat.le_trans hh (Rat.natCast_le_natCast.mpr (bound_mono hL hn hi hj))

/-- The exponent Ω h + e at the current node. -/
def g (Ω : Nat → Nat) (h t v : Nat) := 2*Ω h+t-v

theorem growth (f : Factors Ω) (hn : 0 < n) (hL : 0 < L) (tr : Trace R n L h t v gs x) :
    x.val ≤ ↑(bound L n (g Ω h t v) (2*gs.length)) := by
  induction tr with
  | flat hx =>
    simpa [g,bound,f.one] using hx
  | concat a b hz ia ib =>
    have va := valid f a
    have vb := valid f b
    have hh := times ia ib (Subtype.property _)
    rw [bound_prod] at hh
    apply Rat.le_trans hz
    apply Rat.le_trans hh
    apply Rat.natCast_le_natCast.mpr
    apply bound_mono hL hn
    · unfold g
      rw [f.mul _ _ va.pos vb.pos]
      have := va.budget
      have := vb.budget
      omega
    · rw [List.length_append]
      omega
  | lift _ _ _ _ hz ia =>
    apply Rat.le_trans hz
    apply Rat.le_trans ia
    apply Rat.natCast_le_natCast.mpr
    apply bound_mono hL hn _ (Nat.le_refl _)
    unfold g
    omega
  | short hp hz =>
    apply Rat.le_trans hz
    apply Rat.natCast_le_natCast.mpr
    have hh : L ≤ bound L n 1 0 := by simp [bound]; omega
    apply Nat.le_trans hh
    apply bound_mono hL hn _ (Nat.zero_le _)
    unfold g
    have := f.pos _ hp
    omega
  | @separated h t v gs x h' t' v' gs' y b z a a' hb _ hz ia ib =>
    have va := valid f a
    have vb := valid f a'
    have hh := times ia ib y.property
    rw [bound_prod] at hh
    apply Rat.le_trans hz
    apply scale (a:=b-1) (b:=0) hL hn hh (Rat.mul_nonneg x.property y.property)
    · rcases hb with rfl | rfl
      · simp [bound]
      · simp [bound]; omega
    · unfold g
      rw [f.mul _ _ va.pos vb.pos]
      have := va.budget
      have := vb.budget
      omega
    · rw [List.length_append]
      omega
  | @passive h t v gs x p t' z a hp hz ia =>
    have va := valid f a
    apply Rat.le_trans hz
    apply scale (a:=1) (b:=0) hL hn ia x.property
    · simp [bound]; omega
    · unfold g
      rw [f.mul _ _ va.pos (by omega)]
      have := va.budget
      have := f.pos p hp
      omega
    · omega
  | @active h t v gs x p t' z a hp _ hz ia =>
    have va := valid f a
    apply Rat.le_trans hz
    apply scale (a:=1) (b:=2) hL hn ia x.property
    · simp [bound]
    · unfold g
      rw [f.mul _ _ va.pos (by omega)]
      have := va.budget
      have := f.pos p (by omega)
      omega
    · rw [List.length_cons]
      omega

#print axioms growth

/-- Elementary uniform normalization bound. For k ≤ n,
(1 + 1/n)^k ≤ 1 + k/n + (k/n)^2. -/
theorem normalize_part (k n : Nat) (hk : k ≤ n) :
    n^2 * (n+1)^k ≤ n^k * (n^2+n*k+k^2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ (n+1) k,Nat.pow_succ n k,← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (ih (by omega)))
    rw [Nat.mul_assoc,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have hh : k*k ≤ n*k := Nat.mul_le_mul_right _ (by omega)
    have eq : (n^2+n*k+k^2)*(n+1) + (n*k+n) =
        n * (n^2+n*(k+1)+(k+1)^2) + k*k := by grind
    omega

theorem normalize (hn : 0 < n) : (n+1)^(3*n) ≤ 27*n^(3*n) := by
  have h1 : (n+1)^n ≤ 3*n^n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hn (n:=2))
    apply Nat.le_trans (normalize_part n n (Nat.le_refl _))
    apply Nat.le_of_eq
    grind
  rw [Nat.mul_comm 3 n, Nat.pow_mul,Nat.pow_mul]
  have h2 := Nat.pow_le_pow_left h1 3
  rw [Nat.mul_pow] at h2
  exact h2

#print axioms normalize

/-- The terminal estimate after multiplying through by n^(3n).
The word length is n. The three-slot estimate M ≤ 3n² C₂(prefix;1/n),
v(prefix)=3 and |prefix| ≤ n give this relation for the normalized mass. -/
def Terminal (n M : Nat) (x : W) : Prop :=
  (↑(n^(3*n)*(n*M) : Nat) : Rat) ≤ ↑(3*(n+1)^(3*n) : Nat) * x.val

def factor (L : Nat) (Ω : Nat → Nat) (h : Nat) := 81 * (2*L)^(2*Ω h-2)

/-- Uniform upper estimate, simultaneously showing the arithmetic feasibility
required by the discrete optimization. -/
theorem classify {c M : Nat} (f : Factors Ω) (hn : 0 < n) (hL : 0 < L)
    (tr : Trace R n L h 1 3 gs x) (slot : Terminal n M x)
    (opt : Optimum R Ω h c) :
    Feasible R Ω h gs ∧ n*M ≤ factor L Ω h * n^(2*c) := by
  have hf := (feasible f tr).2
  refine ⟨hf,?_⟩
  have hx := growth f hn hL tr
  have hm := Rat.le_trans slot (Rat.mul_le_mul_of_nonneg_left hx Rat.natCast_nonneg)
  rw [← Rat.natCast_mul] at hm
  have hh := Rat.natCast_le_natCast.mp hm
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hn (n:=3*n))
  apply Nat.le_trans hh
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (normalize hn))
    (bound_mono (i:=g Ω h 1 3) (j:=2*gs.length) (a:=2*Ω h-2) (b:=2*c)
      hL hn (by unfold g; omega) (Nat.mul_le_mul_left _ (opt.2 gs hf))))
  unfold factor bound
  rw [← Nat.mul_assoc 3 27, show (3:Nat)*27=81 by decide]
  apply Nat.le_of_eq
  ac_rfl

theorem zero_case {M : Nat} (f : Factors Ω) (hn : 0 < n) (hL : 0 < L)
    (tr : Trace R n L h 1 3 gs x) (slot : Terminal n M x)
    (opt : Optimum R Ω h 0) (large : factor L Ω h < n) :
    M = 0 := by
  have hm := (classify f hn hL tr slot opt).2
  simp only [Nat.mul_zero,Nat.pow_zero,Nat.mul_one] at hm
  by_cases hz : M = 0
  · exact hz
  · have := Nat.le_mul_of_pos_right n (show 0 < M by omega)
    omega

theorem positive_case {M c : Nat} (f : Factors Ω) (hn : 0 < n) (hL : 0 < L)
    (tr : Trace R n L h 1 3 gs x) (slot : Terminal n M x)
    (opt : Optimum R Ω h c) (hc : 0 < c) :
    M ≤ factor L Ω h * n^(2*c-1) := by
  have hm := (classify f hn hL tr slot opt).2
  apply Nat.le_of_mul_le_mul_left _ hn
  apply Nat.le_trans hm
  rw [Nat.mul_left_comm n, ← Nat.pow_succ', show (2*c-1).succ = 2*c by omega]
  exact Nat.le_refl _

end EndpointUpper
#print axioms EndpointUpper.classify
#print axioms EndpointUpper.zero_case
#print axioms EndpointUpper.positive_case
