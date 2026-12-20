import Core

/-!
# Fifth-order obstruction for the standard family

We use truncated coefficients in X = z - 1 modulo 25. The generated family
is enlarged by allowing every product of the individual z, K and donor cores.
This file proves the arithmetic exclusion of 1 + X^5 in this larger family.
The identification with the word constructions is a separate mathematical step.
-/
namespace Branch.Higher
abbrev R := ZMod 25

@[ext] structure Jet where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  deriving DecidableEq

def mul (x y : Jet) : Jet :=
  ⟨x.a*y.a,
   x.a*y.b + x.b*y.a,
   x.a*y.c + x.b*y.b + x.c*y.a,
   x.a*y.d + x.b*y.c + x.c*y.b + x.d*y.a,
   x.a*y.e + x.b*y.d + x.c*y.c + x.d*y.b + x.e*y.a,
   x.a*y.f + x.b*y.e + x.c*y.d + x.d*y.c + x.e*y.b + x.f*y.a⟩

def add (x y : Jet) : Jet := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f⟩

/-- The Euler derivative X F'. -/
def D (x : Jet) : Jet := ⟨0,x.b,2*x.c,3*x.d,4*x.e,5*x.f⟩

theorem mul_comm' (x y : Jet) : mul x y = mul y x := by
  ext <;> simp only [mul] <;> ring

theorem mul_assoc' (x y w : Jet) : mul (mul x y) w = mul x (mul y w) := by
  ext <;> simp only [mul] <;> ring

theorem mul_add' (x y w : Jet) : mul x (add y w) = add (mul x y) (mul x w) := by
  ext <;> simp only [mul,add] <;> ring

theorem D_mul (x y : Jet) : D (mul x y) = add (mul y (D x)) (mul x (D y)) := by
  ext <;> simp only [D,add,mul] <;> ring

/-- This vanishes precisely when the fifth obstruction vanishes for a unit jet.
It is the ghost relation multiplied by 5, so no division by 5 is required. -/
def test (w : Jet) : R := w.f - w.b - 5*(2*w.b + 4*w.c + 4*w.d + 2*w.e)

def Valid (x : Jet) : Prop :=
  5*x.a=0 ∨ ∃ w, mul x w = D x ∧ test w = 0

theorem valid_mul {x y : Jet} (hx : Valid x) (hy : Valid y) : Valid (mul x y) := by
  rcases hx with hx | ⟨u,hu,hut⟩
  · left
    change 5*(x.a*y.a) = 0
    rw [← mul_assoc, hx, zero_mul]
  rcases hy with hy | ⟨v,hv,hvt⟩
  · left
    change 5*(x.a*y.a) = 0
    rw [mul_comm x.a, ← mul_assoc, hy, zero_mul]
  refine Or.inr ⟨add u v,?_,?_⟩
  · rw [mul_add', D_mul, mul_comm' x y, mul_assoc', hu, mul_comm' y x, mul_assoc', hv]
  · have h : test (add u v) = test u + test v := by
      simp only [test, add]
      ring
    rw [h,hut,hvt,zero_add]

def one : Jet := ⟨1,0,0,0,0,0⟩
def z : Jet := ⟨1,1,0,0,0,0⟩
def K : Jet := ⟨1,0,1,-1,1,-1⟩
def forbidden : Jet := ⟨1,0,0,0,0,1⟩

theorem forbidden_invalid : ¬ Valid forbidden := by
  rintro (h | ⟨w,hw,ht⟩)
  · exact (by decide : ¬ 5*forbidden.a=0) h
  have h0 : w.a = 0 := by simpa [forbidden,mul,D] using congrArg Jet.a hw
  have h1 : w.b = 0 := by simpa [forbidden,mul,D] using congrArg Jet.b hw
  have h2 : w.c = 0 := by simpa [forbidden,mul,D] using congrArg Jet.c hw
  have h3 : w.d = 0 := by simpa [forbidden,mul,D] using congrArg Jet.d hw
  have h4 : w.e = 0 := by simpa [forbidden,mul,D] using congrArg Jet.e hw
  have h5 : w.f = 5 := by simpa [forbidden,mul,D,h0] using congrArg Jet.f hw
  rw [test,h1,h2,h3,h4,h5] at ht
  exact (by decide : ¬ (5:R)-0-5*(2*0+4*0+4*0+2*0)=0) ht

/-- The coefficient of X^(i-1) in (z^n + z^(n+1) - 2) / X for i ≥ 1. -/
def coeff (n i : ℕ) : R := ↑(n.choose i) + ↑((n+1).choose i)
def donor (n : ℕ) : Jet :=
  ⟨coeff n 1, coeff n 2, coeff n 3, coeff n 4, coeff n 5, coeff n 6⟩

def step (x : Jet) : Jet := ⟨x.a+2,x.b+x.a,x.c+x.b,x.d+x.c,x.e+x.d,x.f+x.e⟩

lemma coeff_step (n i : ℕ) : coeff (n+1) (i+1) = coeff n (i+1) + coeff n i := by
  unfold coeff
  conv_lhs =>
    rw [Nat.choose_succ_succ, Nat.choose_succ_succ (n+1)]
  simp only [Nat.cast_add]
  ring

lemma donor_succ (n : ℕ) : donor (n+1) = step (donor n) := by
  have h0 : coeff n 0 = 2 := by
    simp only [coeff,Nat.choose_zero_right,Nat.cast_one]
    ring
  ext
  · exact (coeff_step n 0).trans (by rw [h0]; rfl)
  · exact coeff_step n 1
  · exact coeff_step n 2
  · exact coeff_step n 3
  · exact coeff_step n 4
  · exact coeff_step n 5

def check (x : Jet) : Bool :=
  let u := x.a⁻¹
  let b := u*x.b
  let c := u*(2*x.c-x.b*b)
  let d := u*(3*x.d-x.c*b-x.b*c)
  let e := u*(4*x.e-x.d*b-x.c*c-x.b*d)
  let f := u*(5*x.f-x.e*b-x.d*c-x.c*d-x.b*e)
  let w : Jet := ⟨0,b,c,d,e,f⟩
  decide (5*x.a=0) || decide (mul x w = D x ∧ test w = 0)

theorem check_valid {x : Jet} (h : check x = true) : Valid x := by
  simp only [check,Bool.or_eq_true,decide_eq_true_iff] at h
  exact h.elim Or.inl (fun hw => Or.inr ⟨_,hw⟩)

def walk : ℕ → Jet → Bool
  | 0, x => decide (x=one)
  | n+1, x => check x && walk n (step x)

lemma walk_sound (k n : ℕ) (h : walk k (donor n)=true) :
    donor (n+k) = one ∧ ∀ i < k, Valid (donor (n+i)) := by
  induction k generalizing n with
  | zero =>
    simp only [walk,decide_eq_true_iff] at h
    exact ⟨h,fun i hi => False.elim (by omega)⟩
  | succ k ih =>
    rw [walk,Bool.and_eq_true,← donor_succ] at h
    obtain ⟨bound,rows⟩ := ih (n+1) h.2
    constructor
    · rw [show n+k.succ=n+1+k by omega,bound]
    · intro i hi
      cases i with
      | zero => exact check_valid h.1
      | succ i =>
        rw [show n+i.succ=n+1+i by omega]
        exact rows i (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma block : walk 125 one = true := by decide +kernel


lemma donor_zero : donor 0 = one := by decide +kernel

theorem donor_period (n : ℕ) : donor (125+n) = donor n := by
  induction n with
  | zero =>
    have row := walk_sound 125 0 (by rw [donor_zero]; exact block)
    rw [donor_zero]
    exact row.1
  | succ n ih =>
    rw [← Nat.add_assoc, donor_succ, donor_succ n, ih]

theorem donor_valid (n : ℕ) : Valid (donor n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 125
    · have row := walk_sound 125 0 (by rw [donor_zero]; exact block)
      simpa only [Nat.zero_add] using row.2 n small
    · rw [show n = 125 + (n - 125) by omega,donor_period]
      exact ih (n-125) (by omega)

/-- The family permits arbitrary nesting, any number of matched
corrections, and even core parameter n = 0. Here q = 2*n+1. -/
inductive Generated : Jet → Prop
  | unit : Generated one
  | pad : Generated z
  | matched : Generated K
  | core (n : ℕ) : Generated (donor n)
  | prod {x y : Jet} : Generated x → Generated y → Generated (mul x y)

theorem generated_valid {F : Jet} (hF : Generated F) : Valid F := by
  induction hF with
  | unit => exact check_valid (by decide +kernel : check one = true)
  | pad => exact check_valid (by decide +kernel : check z = true)
  | matched => exact check_valid (by decide +kernel : check K = true)
  | core n => exact donor_valid n
  | prod _ _ ih ik => exact valid_mul ih ik

/-- Over Z/25, every product of cores, padding and corrections
misses 1+X⁵ as a jet through order five. -/
theorem no_order_five : ¬ Generated forbidden :=
  fun h => forbidden_invalid (generated_valid h)

end Branch.Higher
