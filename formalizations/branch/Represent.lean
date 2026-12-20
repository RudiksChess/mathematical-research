import Count
import Energy
import Margin

/-! Too many representations to all have identical slopes. -/
namespace Branch
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

private def sl (x : U p) := slope (x : ZMod p) (↑(x⁻¹))

omit [Fact p.Prime] in
private lemma graph_sum (x : Fin 7 → U p) (s : Finset (Fin 7)) :
    Reach s.card (↑(∑ i ∈ s, graph (x i)).1.toMul : ZMod p) (∑ i ∈ s, graph (x i)).2 := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,card_empty]; exact .nil
  | @insert i s h ih =>
    rw [sum_insert h,card_insert_of_notMem h]
    exact .cons (x i : ZMod p) (↑((x i)⁻¹)) (Units.mul_inv _) ih

private lemma slopeUnit {x : ZMod p} (hx : x ≠ 0) : IsUnit x := by
  obtain ⟨k,rfl⟩ := ZMod.natCast_zmod_surjective x
  have hc : Nat.Coprime k p := by
    apply Nat.Coprime.symm
    rwa [Nat.Prime.coprime_iff_not_dvd Fact.out, ← CharP.cast_eq_zero_iff (ZMod p)]
  exact (ZMod.isUnit_iff_coprime k p).mpr hc

private lemma two_slopes {x : Fin 7 → U p} {i j : Fin 7} (hs : sl (x i) ≠ sl (x j)) :
    Regular 7 (↑(∑ i, graph (x i)).1.toMul : ZMod p) (∑ i, graph (x i)).2 := by
  let s := (univ : Finset (Fin 7)).erase i
  have hji : j ≠ i := by rintro rfl; exact hs rfl
  have hj : j ∈ s := mem_erase.mpr ⟨hji,mem_univ _⟩
  have eq : (∑ i, graph (x i)) = graph (x i) +
      (graph (x j) + ∑ k ∈ s.erase j, graph (x k)) := by
    rw [add_sum_erase _ (fun k => graph (x k)) hj]
    exact (add_sum_erase _ (fun k => graph (x k)) (mem_univ i)).symm
  have hr := graph_sum x (s.erase j)
  rw [card_erase_of_mem hj, show s.card = 6 by simp [s]] at hr
  rw [eq]
  exact ⟨_,_,_,_,_,_,Units.mul_inv (x i),Units.mul_inv (x j),
    slopeUnit (sub_ne_zero.mpr hs),hr,rfl,rfl⟩

theorem singular_bound (hp : 223 ≤ p) (t : G p)
    (hn : ¬ Regular 7 (↑t.1.toMul : ZMod p) t.2) :
    reps graph t ≤ p*4^7 := by
  let bucket (a : ZMod p) := univ.filter fun x : Fin 7 → U p => ∀ i, sl (x i) = a
  have small (a : ZMod p) : (bucket a).card ≤ 4^7 := by
    let Y := {x : U p // sl x = a}
    have hy : Fintype.card Y ≤ 4 := by
      rw [Fintype.card_subtype]
      exact slope_fiber hp a
    let embed : ↥(bucket a) → (Fin 7 → Y) :=
      fun x i => ⟨x.val i,(mem_filter.mp x.property).2 i⟩
    have inj : Function.Injective embed := by
      intro x y h
      exact Subtype.ext (funext (fun i => congrArg Subtype.val (congrFun h i)))
    have le := Fintype.card_le_of_injective embed inj
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at le
    exact le.trans (Nat.pow_le_pow_left hy _)
  have u := card_biUnion_le_card_mul univ bucket (4^7) (fun a _ => small a)
  rw [card_univ,ZMod.card] at u
  apply le_trans (card_le_card ?_) u
  intro x hx
  have h := (mem_filter.mp hx).2
  refine mem_biUnion.mpr ⟨sl (x 0),mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro i
  by_contra hne
  exact hn (by rw [← h]; exact two_slopes hne)

theorem via_coeff (hp : 512 ≤ p)
    (bound : ∀ χ : AddChar (G p) ℂ, χ ≠ 0 →
      ‖coeff χ‖^4 ≤ 24*(p:ℝ)^2*((p:ℝ)-1)) (H v : ZMod p) (hH : IsUnit H) :
    Regular 7 H v := by
  classical
  let t : G p := (Additive.ofMul hH.unit,v)
  have ha : ∃ a : ℝ, 0 ≤ a ∧ a^4 ≤ 24*(p:ℝ)^2*((p:ℝ)-1) ∧
      ∀ χ : AddChar (G p) ℂ, χ ≠ 0 → ‖coeff χ‖ ≤ a := by
    let s := (univ : Finset (AddChar (G p) ℂ)).erase 0
    by_cases h : s.Nonempty
    · obtain ⟨χ,hχ,hmax⟩ := exists_max_image s (fun χ => ‖coeff χ‖) h
      exact ⟨_,norm_nonneg _,bound χ (mem_erase.mp hχ).1, fun ψ hψ =>
        hmax ψ (mem_erase.mpr ⟨hψ,mem_univ _⟩)⟩
    · have p1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      have hn := sub_nonneg.mpr p1
      exact ⟨0, le_rfl, by rw [zero_pow (by decide : 4 ≠ 0)]; positivity,
        fun χ hχ => (h ⟨χ,mem_erase.mpr ⟨hχ,mem_univ _⟩⟩).elim⟩
  obtain ⟨a,nonneg,high,maj⟩ := ha
  have small := margin (p:ℝ) a (by exact_mod_cast hp) nonneg high
  by_contra h
  have hs := singular_bound (by omega : 223 ≤ p) t (by simpa [t] using h)
  have hu := graph_energy (by omega : 223 ≤ p)
  have h1 : Fintype.card (U p) = p-1 := by rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  have h2 : Fintype.card (G p) = (p-1)*p := by
    rw [Fintype.card_prod,Fintype.card_additive,h1,ZMod.card]
  have out := count_bound graph t a nonneg maj
  have p1 : 1 ≤ p := by omega
  have hs' : (reps graph t : ℝ) ≤ (p:ℝ)*4^7 := by exact_mod_cast hs
  have hu' : (energy (@graph p) : ℝ) ≤ 6 * ((p:ℝ)-1)^2 := by
    have cast := (Nat.cast_le (α:=ℝ)).mpr hu
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub p1,Nat.cast_one] using cast
  rw [h1,h2,Nat.cast_mul,Nat.cast_sub p1,Nat.cast_one] at out
  have pn : 0 ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast p1)
  apply small.not_ge
  apply out.trans
  exact add_le_add (mul_le_mul_of_nonneg_left hs' (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' (by positivity)) (by positivity))
end
end Branch
