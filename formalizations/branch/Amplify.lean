import Moment

/-!
Elementary amplification of a single mixed coefficient by rescaling both
auxiliary coordinates. For nontrivial additive restriction each auxiliary
character occurs at most twice, since the first coordinate sees a square.
-/
namespace Branch
noncomputable section
namespace Amplify

variable {p : ℕ} [Fact p.Prime]

private lemma unit_ne_zero {u : ZMod p} (hu : u ≠ 0) : IsUnit u := by
  obtain ⟨k,rfl⟩ := ZMod.natCast_zmod_surjective u
  have hc : Nat.Coprime k p := by
    apply Nat.Coprime.symm
    rwa [Nat.Prime.coprime_iff_not_dvd Fact.out, ← CharP.cast_eq_zero_iff (ZMod p)]
  exact IsUnit.of_mul_eq_one _ (ZMod.coe_mul_inv_eq_one k hc)

private theorem dichotomy {a b : ZMod p} (h : a^2 = b^2) : a = b ∨ a = -b := by
  have hm : (a-b)*(a+b)=0 := by linear_combination h
  by_cases hs : a-b=0
  · exact .inl (sub_eq_zero.mp hs)
  · have hv := ZMod.mul_inv_of_unit _ (unit_ne_zero hs)
    have hz : a+b = 0 := by
      calc
        _ = (a-b)*(a-b)⁻¹*(a+b) := by rw [hv,one_mul]
        _ = 0 := by rw [mul_right_comm,hm,zero_mul]
    exact .inr (eq_neg_of_add_eq_zero_left hz)

def orbit (χ : AddChar (G p) ℂ) (t : U p) : AddChar (Aux p) ℂ where
  toFun u := χ (0, (t : ZMod p)^2 * u.1 - 3*(↑(t⁻¹) : ZMod p)^2 * u.2)
  map_zero_eq_one' := by
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero]
    exact χ.map_zero_eq_one
  map_add_eq_mul' := by
    intro a b
    rw [← AddChar.map_add_eq_mul]
    congr 1
    apply Prod.ext
    · simp
    · simp only [Prod.snd_add,Prod.fst_add]
      ring

lemma orbit_pair {χ : AddChar (G p) ℂ} (nontrivial : ¬∀ z, χ (0,z) = 1)
    {t u : U p} (h : orbit χ t = orbit χ u) : t=u ∨ t= -u := by
  have hs : (t : ZMod p)^2 = (u : ZMod p)^2 := by
    by_contra he
    apply nontrivial
    intro z
    let a := (t : ZMod p)^2
    let b := (u : ZMod p)^2
    have inv := ZMod.mul_inv_of_unit (a-b) (unit_ne_zero (sub_ne_zero.mpr he))
    let c := (a-b)⁻¹*z
    have heq := congrArg (fun φ : AddChar (Aux p) ℂ => φ (c,0)) h
    change χ (0,a*c - _ * 0) = χ (0,b*c - _ * 0) at heq
    simp only [mul_zero,sub_zero] at heq
    have xx : ((0,z) : G p) = (0,a*c)-(0,b*c) := by
      apply Prod.ext
      · simp
      · change z = a*c - b*c
        rw [← sub_mul, show c = _ from rfl, ← mul_assoc,inv, one_mul]
    rw [xx,AddChar.map_sub_eq_div,heq,div_self]
    exact norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; exact one_ne_zero)
  rcases dichotomy hs with h1|h1
  · exact .inl (Units.ext h1)
  · exact .inr (Units.ext h1)

lemma zero_case (χ : AddChar (G p) ℂ) (hχ : χ ≠ 0) (triv : ∀ z, χ (0,z) = 1) :
    coeff χ = 0 := by
  by_contra hn
  apply hχ
  apply AddChar.ext
  rintro ⟨a,b⟩
  rw [AddChar.zero_apply]
  have hh : χ (a,b) * coeff χ = coeff χ := by
    unfold coeff
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft a.toMul)
    intro x
    let y := a.toMul*x
    let d := b + (graph x).2 - (graph y).2
    have he : (a,b) + graph x = graph y + (0,d) := by
      apply Prod.ext
      · simp only [Prod.fst_add, add_zero]
        rfl
      · change b + (graph x).2 = (graph y).2 + (b + (graph x).2 - (graph y).2)
        ring
    rw [← AddChar.map_add_eq_mul,he,AddChar.map_add_eq_mul,triv,mul_one]
    rfl
  exact mul_right_cancel₀ hn (hh.trans (one_mul _).symm)

def twist (χ : AddChar (G p) ℂ) (x : U p) := χ (Additive.ofMul x,0)

lemma norm_orbit (χ : AddChar (G p) ℂ) (t : U p) :
    ‖∑ x : U p, twist χ x * orbit χ t (auxGraph x)‖ = ‖coeff χ‖ := by
  have he : coeff χ =
      χ (Additive.ofMul t,2) * ∑ x : U p, twist χ x * orbit χ t (auxGraph x) := by
    symm
    unfold coeff
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft t)
    intro x
    change χ (Additive.ofMul t,2) * (χ (Additive.ofMul x,0) *
      χ (0,(t : ZMod p)^2 * (x : ZMod p)^2 -
        3*(↑(t⁻¹) : ZMod p)^2 * (↑(x⁻¹) : ZMod p)^2)) = χ (graph (t*x))
    rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
    congr 1
    apply Prod.ext
    · simp only [Prod.fst_add,add_zero]
      rfl
    · simp only [Prod.snd_add,graph,valF,Units.val_mul,mul_inv_rev]
      ring
  rw [he, norm_mul, AddChar.norm_apply, one_mul]

lemma fiber_bound (χ : AddChar (G p) ℂ) (nontrivial : ¬∀ z, χ (0,z) = 1)
    (φ : AddChar (Aux p) ℂ) :
    (Finset.univ.filter (fun t => orbit χ t = φ)).card ≤ 2 := by
  by_cases h : ∃ t : U p, orbit χ t = φ
  · obtain ⟨t,ht⟩ := h
    apply le_trans _ (Finset.card_le_two (a:=t) (b:= -t))
    apply Finset.card_le_card
    intro u hu
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact orbit_pair nontrivial ((Finset.mem_filter.mp hu).2.trans ht.symm)
  · simp only [not_exists] at h
    simp [h]

lemma count_orbits (χ : AddChar (G p) ℂ) (nontrivial : ¬∀ z, χ (0,z) = 1)
    (f : AddChar (Aux p) ℂ → ℝ) (hf : ∀ φ, 0 ≤ f φ) :
    ∑ t : U p, f (orbit χ t) ≤ 2 * ∑ φ, f φ := by
  rw [← Finset.sum_fiberwise Finset.univ (orbit χ) (fun t => f (orbit χ t)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro φ _
  let B := Finset.univ.filter (fun t => orbit χ t = φ)
  calc
    _ = ∑ _ ∈ B, f φ := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.mp ht).2]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (fiber_bound χ nontrivial φ)) (hf φ)

end Amplify
open Amplify

theorem coeff_bound {p : ℕ} [Fact p.Prime] (hp : 223 ≤ p)
    (e : energy (@auxGraph p) ≤ 12*(p-1)^2)
    (χ : AddChar (G p) ℂ) (hχ : χ ≠ 0) :
    ‖coeff χ‖^4 ≤ 24*(p:ℝ)^2*((p:ℝ)-1) := by
  have hp1 : 1 ≤ p := by omega
  have hp2 : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  by_cases h : ∀ z, χ (0,z) = 1
  · rw [zero_case χ hχ h, norm_zero, zero_pow (by decide : 4 ≠ 0)]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hp2.le)
  let f : AddChar (Aux p) ℂ → ℝ := fun φ => ‖∑ x : U p, twist χ x * φ (auxGraph x)‖ ^ 4
  have hb : ∀ x : U p, ‖twist χ x‖ = 1 := fun _ => χ.norm_apply _
  have hm : ∑ φ, f φ ≤ (Fintype.card (Aux p) : ℝ) * (energy (@auxGraph p) : ℝ) :=
    moment4 auxGraph (twist χ) hb
  have hc : (Fintype.card (U p) : ℝ) = (p:ℝ) - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, Nat.cast_sub hp1,Nat.cast_one]
  have ha : (Fintype.card (Aux p) : ℝ) = (p:ℝ)^2 := by
    rw [Fintype.card_prod,ZMod.card,Nat.cast_mul,pow_two]
  have he : (energy (@auxGraph p) : ℝ) ≤ 12*((p:ℝ)-1)^2 := by
    have ew : (energy (@auxGraph p) : ℝ) ≤ ((12*(p-1)^2 : ℕ) : ℝ) := by exact_mod_cast e
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_sub hp1,Nat.cast_one] using ew
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hp2)).mp
  calc
    _ = ∑ t : U p, f (orbit χ t) := by
      simp only [f,norm_orbit,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc]
    _ ≤ 2 * ∑ φ, f φ := count_orbits χ h f (by intro φ; unfold f; positivity)
    _ ≤ 2 * ((Fintype.card (Aux p) : ℝ) * (energy (@auxGraph p) : ℝ)) :=
      mul_le_mul_of_nonneg_left hm (by norm_num)
    _ ≤ 2 * ((p:ℝ)^2 * (12*((p:ℝ)-1)^2)) := by
      rw [ha]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (by norm_num)
    _ = _ := by ring

end
end Branch
