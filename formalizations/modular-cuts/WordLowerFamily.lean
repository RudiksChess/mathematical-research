import WordLowerPlan

/-! Exact product from the leading coefficients, the two-parameter
factorization, and the lower family on a common endpoint fibre. -/
namespace WordLower
open GapSearch GapBudget GapSchedule EndpointLower WordSpectrum

def beta (a : Packed) := fertility 2 a.w
def gamma (a : Packed) := fertility 2 (a.w ++ [a.n,a.n])

/-- For a = 2i+1 and b = 2j+1 the second linear factor a+2b+7
is 2(i+2j+5), so no integer division is needed. -/
def quadratic (B : Packed) (i j : ℕ) :=
  beta B * (2*i+3) * (i+2*j+5) + gamma B

theorem quadratic_identity (B : Packed) (i j : ℕ) :
    2 * (quadratic B i j - gamma B) =
      (2*i+1+2) * (beta B * (2*i+1+2*(2*j+1)+7)) := by
  rw [quadratic,Nat.add_sub_cancel]
  ring

namespace Plan
variable {h r k : ℕ} (p : Plan h r)

def factor (x : Box r k) (i : Fin r) :=
  quadratic (p.gaps i).B (x.2 i).1.val (x.2 i).2.val

def value (x : Box r k) :=
  beta p.primary.B * (oddParam x.1 + 2) * (∏ i, p.factor x i) * p.ps.prod

theorem value_pos (x : Box r k) : 0 < p.value x := by
  unfold value
  apply Nat.mul_pos
  · apply Nat.mul_pos
    · exact Nat.mul_pos p.primary.middle (by omega)
    · apply Finset.prod_pos
      intro i _
      exact Nat.add_pos_left (Nat.mul_pos
        (Nat.mul_pos (p.gaps i).middle (by omega)) (by omega)) _
  · exact List.prod_pos fun q hq => (p.primes q hq).pos

theorem value_raw (x : Box r k) : oddParam x.1 + 2 ∣ p.value x :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

theorem value_factor (x : Box r k) (i : Fin r) : p.factor x i ∣ p.value x :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (p.factor x) (Finset.mem_univ i)) _) _

theorem word_mem {K : ℕ} (hk : p.overhead + (4*r+2)*k ≤ K) (x : Box r k)
    (ht : fertility 1 (p.word K x) = 1) (hh : fertility 3 (p.word K x) = h) :
    p.word K x ∈ pool K h :=
  (mem_pool _ _ _).mpr ⟨(p.uniform K hk x).1,(p.uniform K hk x).2,ht,hh⟩

/-- Only the cut identities are needed here. Uniformity, positivity, and
all divisibilities come from the words and parameters above. -/
def family {K : ℕ} (hk : p.overhead + (4*r+2)*k ≤ K) (z : Box r k)
    (ht : ∀ x : Box r k, fertility 1 (p.word K x) = 1)
    (hh : ∀ x : Box r k, fertility 3 (p.word K x) = h)
    (hm : ∀ x : Box r k, fertility 2 (p.word K x) = p.value x)
    (he : ∀ x : Box r k, Same (p.word K z) (p.word K x)) :
    Family r k (values K h (p.word K z)) where
  M := p.value
  output x := mem_values.mpr ⟨_,p.word_mem hk x (ht x) (hh x),he x,hm x⟩
  pos := p.value_pos
  raw := p.value_raw
  P := p.factor
  β i := beta (p.gaps i).B
  γ i := gamma (p.gaps i).B
  beta_pos i := (p.gaps i).middle
  factor := p.value_factor
  formula x i := quadratic_identity (p.gaps i).B (x.2 i).1.val (x.2 i).2.val

/-- Every sufficiently large K admits a box of side comparable with K.
The coefficient is independent of K and of the selected parameter. -/
theorem scale (K : ℕ) (hK : p.overhead + (4*r+2) ≤ K) :
    ∃ k : ℕ, 0 < k ∧ p.overhead + (4*r+2)*k ≤ K ∧
      3*K ≤ (3*(p.overhead+2*(4*r+2)))*k := by
  let d := 4*r+2
  let k := (K-p.overhead)/d
  have hd : 0 < d := by unfold d; omega
  have hk : 1 ≤ k := Nat.div_pos (by unfold d; omega) hd
  have hlo : d*k ≤ K-p.overhead := Nat.mul_div_le _ _
  have hm := Nat.mod_lt (K-p.overhead) hd
  have he : d*k + (K-p.overhead)%d = K-p.overhead := Nat.div_add_mod _ _
  have hs : d ≤ d*k := Nat.le_mul_of_pos_right d hk
  have hs' : p.overhead ≤ p.overhead*k := Nat.le_mul_of_pos_right _ hk
  refine ⟨k,hk,?_,?_⟩
  · change p.overhead + d*k ≤ K
    omega
  · change 3*K ≤ 3*(p.overhead+2*d)*k
    rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc]
    omega

end Plan
end WordLower
#print axioms WordLower.Plan.family
#print axioms WordLower.Plan.scale
