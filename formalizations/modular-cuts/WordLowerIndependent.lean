import WordLowerTerminal
import WordRawMiddle

/-! The lower exponent without any upper estimate on arbitrary words.
It suffices to cap the subset of values produced by the explicit family. -/
namespace WordLower
open GapSearch EndpointLower WordSpectrum
namespace Plan

variable {h r k : ℕ} (p : Plan h r)

def pairConstant (i : Fin r) := 40 * beta (p.gaps i).B + gamma (p.gaps i).B

theorem factor_bound (x : Box r k) (i : Fin r) :
    p.factor x i ≤ p.pairConstant i * k^2 := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) x.1.isLt
  have h1 : 2*(x.2 i).1.val+3 ≤ 5*k := by omega
  have h2 : (x.2 i).1.val + 2*(x.2 i).2.val + 5 ≤ 8*k := by omega
  unfold factor quadratic pairConstant
  apply (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2)
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos hk : 0 < k^2))).trans
  exact le_of_eq (by ring)

def costConstant := 5 * beta p.primary.B * (∏ i, p.pairConstant i) * p.ps.prod

theorem value_bound (x : Box r k) :
    p.value x ≤ p.costConstant * k^(2*r+1) := by
  have hu : oddParam x.1 + 2 ≤ 5*k := by unfold oddParam; omega
  have he : (∏ i, p.factor x i) ≤ ∏ i, p.pairConstant i * k^2 :=
    Finset.prod_le_prod' fun i _ => p.factor_bound x i
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  unfold value costConstant
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) he)).trans
  rw [← pow_mul,pow_succ]
  exact le_of_eq (by ring)

theorem capped_family (law : Local) {K : ℕ} (hk : p.overhead + (4*r+2)*k ≤ K)
    (z : Box r k) :
    Nonempty (Family r k ((values K h (p.word K z)).filter
      fun m => m ≤ p.costConstant * k^(2*r+1))) := by
  have he := p.realized law hk
  let f := p.family hk z (fun x => (he x x).1) (fun x => (he x x).2.2.1)
    (fun x => (he x x).2.1) (fun x => (he z x).2.2.2)
  exact ⟨{ f with output := fun x => Finset.mem_filter.mpr ⟨f.output x,p.value_bound x⟩ }⟩

theorem independent (law : Local) (s : ℕ) :
    ∃ C : ℕ, ∀ K : ℕ, p.overhead + (4*r+2) ≤ K →
      K^((2*r+1)*s) ≤ C * (A K h)^s * K := by
  let R := 3*(p.overhead+2*(4*r+2))
  let d := 2*r+1
  obtain ⟨D,hD⟩ := Family.power_bound r s p.costConstant
  refine ⟨R^(d*s)*D,?_⟩
  intro K hK
  obtain ⟨k,hk,ha,hb⟩ := p.scale K hK
  have hkn : k ≤ K := (Nat.le_mul_of_pos_left k (show 0 < 4*r+2 by omega)).trans (by omega)
  let j : Fin k := ⟨0,hk⟩
  let z : Box r k := (j,fun _ => (j,j))
  have ht := p.realized law ha z z
  have hw := p.word_mem ha z ht.1 ht.2.2.1
  let S := (values K h (p.word K z)).filter fun m => m ≤ p.costConstant * k^d
  have hsize : S.card ≤ A K h :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (Finset.le_sup (f:=fun w => (values K h w).card) hw)
  obtain ⟨f⟩ := p.capped_family law ha z
  have he := hD hk f (fun _ hm => (Finset.mem_filter.mp hm).2)
  apply (Nat.pow_le_pow_left (show K ≤ R*k by unfold R; omega) (d*s)).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ he).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hsize s)
    (Nat.mul_le_mul_left D hkn))).trans
  exact le_of_eq (by unfold d; ring)

end Plan

/-- The local laws are consequences of the executable stack rule. -/
theorem all_local : Local := Reduced.toLocal {
  raw_block := raw_block middleRaw
  double_step := WordDouble.double_step
  terminal := WordLower.terminal
  terminal_records := WordLower.terminal_records
}

/-- A lower bound at every sufficiently large alphabet size. The threshold
is independent of s. The use of the arithmetic upper bound is confined to
the constructed family in the proof. -/
theorem lower_growth {h : ℕ} (hh : 0 < h) (hc : 2 ≤ Ω h) (ho : 0 < optimum h) :
    ∃ K₀ : ℕ, ∀ s : ℕ, ∃ C : ℕ, ∀ K : ℕ, K₀ ≤ K →
      K^((2*optimum h-1)*s) ≤ C * (A K h)^s * K := by
  obtain ⟨p⟩ := plan hh hc ho
  refine ⟨p.overhead + (4*(optimum h-1)+2),?_⟩
  intro s
  rw [show 2*optimum h-1 = 2*(optimum h-1)+1 by omega]
  exact p.independent all_local s

end WordLower
#print axioms WordLower.Plan.value_bound
#print axioms WordLower.all_local
#print axioms WordLower.lower_growth
