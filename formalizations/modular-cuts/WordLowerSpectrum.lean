import WordLowerIndependent
import WordSharp
import Mathlib.Data.Set.Finite.Basic

/-! Zero middle growth and the spectrum over all alphabet sizes.
The only construction input is the proved local law for actual words. -/
namespace WordLower
open GapSearch WordUpper WordSpectrum

variable {h K : ℕ}

/-- The spectrum of ordinary middle counts without a common-record restriction. -/
def spectrum (h : ℕ) : Set ℕ :=
  {m | ∃ K : ℕ, ∃ w ∈ pool K h, fertility 2 w = m}

theorem zero_eventually (hh : 0 < h) (hc : 2 ≤ Ω h) (ho : optimum h = 0) :
    ∃ K₀, ∀ K : ℕ, K₀ ≤ K →
      A K h = 1 ∧ ∀ w ∈ pool K h, fertility 2 w = 0 := by
  obtain ⟨k,hk⟩ := passive_exists all_local hh hc
  refine ⟨max k (h+2),?_⟩
  intro K hK
  obtain ⟨w,hw,_⟩ := hk K (by omega)
  exact ⟨(WordZero.zero_spectrum (by omega : 2 ≤ K) hh (by omega) ho).2.mpr ⟨w,hw⟩,
    fun _ hx => WordSharp.zero_middle (by omega) hh (by omega) ho hx⟩

private theorem large_composite {w : Word} (hh : 0 < h) (hk : 2 ≤ K)
    (hl : h < 2*K+4) (hw : w ∈ pool K h) : 2 ≤ Ω h := by
  obtain ⟨u,p⟩ := prefix_exists hk hh hw
  obtain ⟨ho,he⟩ := WordSharp.prefix_order p hk hh hl
  have hb := WordPrime.order_bound u p.ne p.bounded p.tortoise_first ho
  rw [he] at hb
  omega

/-- All exceptional sizes up to the sharp zero-middle threshold. -/
def smallCounts (h : ℕ) : Finset ℕ :=
  ((Finset.range (h/2+2)).filter (fun K => K < 2 ∨ 2*K+4 ≤ h)).biUnion
    (fun K => (pool K h).image (fertility 2))

private theorem mem_small {m : ℕ} :
    m ∈ smallCounts h ↔
      ∃ K : ℕ, (K < 2 ∨ 2*K+4 ≤ h) ∧ ∃ w ∈ pool K h, fertility 2 w = m := by
  simp only [smallCounts,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range,Finset.mem_image]
  constructor
  · rintro ⟨K,⟨_,hk⟩,hw⟩
    exact ⟨K,hk,hw⟩
  · rintro ⟨K,hk,hw⟩
    exact ⟨K,⟨by omega,hk⟩,hw⟩

/-- Exact finite reduction when the positive-growth criterion fails. -/
theorem finite_reduction (hh : 0 < h) (hz : ¬ (2 ≤ Ω h ∧ 0 < optimum h)) :
    spectrum h = (↑(if 2 ≤ Ω h then insert 0 (smallCounts h) else smallCounts h) : Set ℕ) := by
  ext m
  change (∃ K : ℕ, ∃ w ∈ pool K h, fertility 2 w = m) ↔
    m ∈ (if 2 ≤ Ω h then insert 0 (smallCounts h) else smallCounts h : Finset ℕ)
  constructor
  · rintro ⟨K,w,hw,rfl⟩
    by_cases hk : K < 2 ∨ 2*K+4 ≤ h
    · have hs := (mem_small (h:=h) (m:=fertility 2 w)).mpr ⟨K,hk,w,hw,rfl⟩
      split
      · exact Finset.mem_insert_of_mem hs
      · exact hs
    have hc := large_composite hh (by omega) (by omega) hw
    have ho : optimum h = 0 := by omega
    rw [if_pos hc,WordSharp.zero_middle (by omega) hh (by omega) ho hw]
    exact Finset.mem_insert_self _ _
  · intro hm
    have hs : 0 = m ∧ 2 ≤ Ω h ∨ m ∈ smallCounts h := by
      split at hm
      · rw [Finset.mem_insert] at hm
        rcases hm with rfl|hm
        · exact Or.inl ⟨rfl,by assumption⟩
        · exact Or.inr hm
      · exact Or.inr hm
    rcases hs with ⟨rfl,hc⟩|hs
    · obtain ⟨K,hK⟩ := passive_exists all_local hh hc
      exact ⟨K,hK K le_rfl⟩
    · obtain ⟨K,_,hw⟩ := mem_small.mp hs
      exact ⟨K,hw⟩

theorem spectrum_one : spectrum 1 = {1} := by
  rw [finite_reduction (by decide) (by decide +kernel),
    show Ω 1 = 0 from GapSchedule.factors.one,if_neg (by decide : ¬2 ≤ 0),
    show smallCounts 1 = {1} by decide +kernel]
  ext m; simp

private theorem bounded_by_finite (hf : (spectrum h).Finite) (K : ℕ) :
    A K h ≤ hf.toFinset.card := by
  apply Finset.sup_le
  intro w _
  apply Finset.card_le_card
  intro m hm
  obtain ⟨v,hv,_,he⟩ := mem_values.mp hm
  exact hf.mem_toFinset.mpr ⟨K,v,hv,he⟩

theorem infinite_iff (hh : 0 < h) :
    (spectrum h).Infinite ↔ 2 ≤ Ω h ∧ 0 < optimum h := by
  constructor
  · intro hi
    by_contra hz
    apply hi
    rw [finite_reduction hh hz]
    exact Finset.finite_toSet _
  · rintro ⟨hc,ho⟩ hf
    obtain ⟨k,hk⟩ := lower_growth hh hc ho
    obtain ⟨C,hC⟩ := hk 2
    let K := k + C * hf.toFinset.card^2 + 1
    have hp : 0 < K := Nat.succ_pos _
    have he : K*K ≤ C * hf.toFinset.card^2 * K := by
      calc
        K*K = K^2 := (pow_two K).symm
        _ ≤ K^((2*optimum h-1)*2) := Nat.pow_le_pow_right hp (by omega)
        _ ≤ C * (A K h)^2 * K := hC K (by unfold K; omega)
        _ ≤ _ := Nat.mul_le_mul_right K
          (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (bounded_by_finite hf K) 2))
    have := Nat.le_of_mul_le_mul_right he hp
    unfold K at this
    omega

end WordLower
#print axioms WordLower.zero_eventually
#print axioms WordLower.finite_reduction
#print axioms WordLower.spectrum_one
#print axioms WordLower.infinite_iff
