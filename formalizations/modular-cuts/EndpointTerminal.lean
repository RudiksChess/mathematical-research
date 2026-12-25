import EndpointUpper

/-!
# Evaluating the three-slot terminal map

The nonempty cut coefficients are in ascending degree and are natural numbers.
"normalized" compares the value at 1/n with the normalized mass of a trace.
-/

namespace EndpointUpper
open GapBudget

def evaluate (n : Nat) : List Nat → Rat
  | [] => 0
  | a::xs => ↑a + evaluate n xs / ↑n

def slots3 (a b c : Nat) := 3*a+3*b+c

theorem eval_nonneg {n : Nat} (hn : 0 < n) (xs : List Nat) : 0 ≤ evaluate n xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    rw [evaluate]
    apply Rat.add_nonneg Rat.natCast_nonneg
    have h := Rat.natCast_pos.mpr hn
    apply Rat.le_of_mul_le_mul_left _ h
    rw [Rat.mul_zero,Rat.mul_comm (↑n),Rat.div_mul_cancel (Rat.ne_of_gt h)]
    exact ih

theorem slots_bound {n : Nat} (hn : 0 < n) (a b c : Nat) (xs : List Nat) :
    (↑(slots3 a b c) : Rat) ≤ ↑(3*n^2 : Nat) * evaluate n (a::b::c::xs) := by
  have hh : slots3 a b c ≤ 3*(n^2*a+n*b+c) := by
    have := Nat.le_mul_of_pos_left a (Nat.pow_pos hn (n:=2))
    have := Nat.le_mul_of_pos_left b hn
    unfold slots3
    omega
  have hne := Rat.ne_of_gt (Rat.natCast_pos.mpr hn)
  have eq : (↑(n^2 : Nat) : Rat) * evaluate n (a::b::c::xs) =
      ↑(n^2*a+n*b+c : Nat) + evaluate n xs / ↑n := by
    have cn := Rat.div_mul_cancel (a:=evaluate n (b::c::xs)) hne
    have dn := Rat.div_mul_cancel (a:=evaluate n (c::xs)) hne
    rw [evaluate] at cn
    rw [evaluate] at dn
    simp only [evaluate, Rat.natCast_pow, Rat.natCast_mul, Rat.natCast_add] at *
    grind
  have hg : 0 ≤ evaluate n xs / (↑n : Rat) := by
    apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr hn)
    rw [Rat.mul_zero,Rat.mul_comm (↑n),Rat.div_mul_cancel hne]
    exact eval_nonneg hn _
  apply Rat.le_trans (Rat.natCast_le_natCast.mpr hh)
  rw [Rat.natCast_mul,Rat.natCast_mul (3:Nat),Rat.mul_assoc,eq]
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  exact Rat.le_trans (Rat.le_refl) (by
    simpa only [Rat.add_zero] using (Rat.add_le_add_left (c:=(↑(n^2*a+n*b+c : Nat) : Rat))).mpr hg)

#print axioms slots_bound

variable {R : Gap → Prop} {Ω : Nat → Nat} {n L h ℓ : Nat} {gs : List Gap} {x : W}

/-- Value comparison after clearing the denominators of the prefix normalization. -/
def Normalized (n ℓ : Nat) (cs : List Nat) (x : W) : Prop :=
  (↑(n^(3*ℓ+3) : Nat) : Rat) * evaluate n cs ≤ ↑((n+1)^(3*ℓ) : Nat) * x.val

theorem terminal (hn : 0 < n) (hlen : ℓ ≤ n) (a b c : Nat) (xs : List Nat)
    (hnorm : Normalized n ℓ (a::b::c::xs) x) : Terminal n (slots3 a b c) x := by
  let d := 3*n-3*ℓ
  have heq : d+3*ℓ=3*n := by unfold d; omega
  have h1 := Rat.mul_le_mul_of_nonneg_left (slots_bound hn a b c xs)
    (Rat.natCast_nonneg (a:=n^(3*n)*n))
  have h2 := Rat.mul_le_mul_of_nonneg_left hnorm (Rat.natCast_nonneg (a:=3*n^d))
  rw [← Rat.mul_assoc,← Rat.natCast_mul, ← Rat.natCast_mul] at h1
  rw [← Rat.mul_assoc,← Rat.mul_assoc,← Rat.natCast_mul,← Rat.natCast_mul] at h2
  have heq2 : n^(3*n)*n*(3*n^2)=3*n^d*n^(3*ℓ+3) := by
    rw [Nat.mul_assoc 3,← Nat.pow_add,← Nat.add_assoc,heq,Nat.pow_add,
      show n^3 = n^2*n by exact Nat.pow_succ _ _]
    ac_rfl
  unfold Terminal
  rw [← Nat.mul_assoc]
  rw [heq2] at h1
  apply Rat.le_trans h1
  apply Rat.le_trans h2
  apply Rat.mul_le_mul_of_nonneg_right _ x.property
  apply Rat.natCast_le_natCast.mpr
  rw [Nat.mul_assoc, ← heq, Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))


theorem slot_classify {m : Nat} (f : Factors Ω) (hn : 0 < n) (hL : 0 < L)
    (tr : Trace R n L h 1 3 gs x) (hlen : ℓ ≤ n) (a b c : Nat) (xs : List Nat)
    (hnorm : Normalized n ℓ (a::b::c::xs) x) (opt : Optimum R Ω h m) :
    Feasible R Ω h gs ∧ n * slots3 a b c ≤ factor L Ω h * n^(2*m) :=
  classify f hn hL tr (terminal hn hlen a b c xs hnorm) opt

end EndpointUpper

#print axioms EndpointUpper.terminal
#print axioms EndpointUpper.slot_classify
