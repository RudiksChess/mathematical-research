import EndpointClassification
import WordOrders
import WordPositive

/-! The extremum over actual 3-uniform words and complete endpoint records.
The two remaining combinatorial inputs are stated explicitly in word form. -/
namespace WordSpectrum
open GapSearch EndpointCount EndpointUpper EndpointLower
open scoped Classical

/-- Letters are 0,...,K-1. -/
def pool (K h : ℕ) : Finset Word :=
  ((lists (List.range K) (3*K)).toFinset).filter fun w =>
    (List.range K).all (fun a => w.count a == 3) ∧ fertility 1 w = 1 ∧ fertility 3 w = h

theorem mem_pool (K h : ℕ) (w : Word) :
    w ∈ pool K h ↔
      (w.length = 3*K ∧ ∀ a ∈ w, a < K) ∧
      (∀ a < K, w.count a = 3) ∧ fertility 1 w = 1 ∧ fertility 3 w = h := by
  simp only [pool, Finset.mem_filter, List.mem_toFinset, lists_spec, List.mem_range,
    List.all_eq_true, beq_iff_eq]

def Same (w v : Word) := cuts 1 w = cuts 1 v ∧ cuts 3 w = cuts 3 v

noncomputable def values (K h : ℕ) (w : Word) : Finset ℕ :=
  ((pool K h).filter (Same w)).image (fertility 2)

theorem mem_values {K h M : ℕ} {w : Word} :
    M ∈ values K h w ↔ ∃ v ∈ pool K h, Same w v ∧ fertility 2 v = M := by
  simp only [values,Finset.mem_image,Finset.mem_filter,and_assoc]

noncomputable def A (K h : ℕ) := (pool K h).sup fun w => (values K h w).card

/-- Every eligible word supplies a recursively checkable upper trace. -/
def Upper (K h L : ℕ) := ∀ w ∈ pool K h, Supports (3*K) L h (fertility 2 w)

theorem support_values {K h L : ℕ} (hu : Upper K h L) (w : Word) :
    ∀ M ∈ values K h w, Supports (3*K) L h M := by
  intro M hm
  obtain ⟨v,hv,_,rfl⟩ := mem_values.mp hm
  exact hu v hv

theorem prime {K h L : ℕ} (hp : Nat.Prime h) (hu : Upper K h L) :
    pool K h = ∅ ∧ A K h = 0 := by
  have hz : pool K h = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨_,_,_,_,_,_,_,tr,_⟩ := hu w hw
    exact GapSchedule.prime_exclusion hp tr
  exact ⟨hz,by simp [A,hz]⟩

theorem zero {K h L : ℕ} (hh : 0 < h) (hl : 0 < L) (hu : Upper K h L)
    (hc : optimum h = 0) (ht : factor L Ω h < 3*K) (hw : (pool K h).Nonempty) :
    A K h = 1 ∧ ∀ w ∈ pool K h, fertility 2 w = 0 := by
  have hmem (w : Word) (hw0 : w ∈ pool K h) : fertility 2 w ∈ values K h w :=
    mem_values.mpr ⟨w,hw0,⟨rfl,rfl⟩,rfl⟩
  have hv (w : Word) (hw0 : w ∈ pool K h) : values K h w = {0} :=
    zero_singleton hh (by omega) hl (support_values hu w) ⟨_,hmem w hw0⟩ hc ht
  constructor
  · obtain ⟨w,hw',he⟩ := Finset.sup_mem_of_nonempty (f:=fun w => (values K h w).card) hw
    unfold A
    rw [← he]
    exact (congrArg Finset.card (hv w hw')).trans (Finset.card_singleton _)
  · intro w he
    have := hmem w he
    rwa [hv w he,Finset.mem_singleton] at this

/-- For each s>0 the loss in the lower exponent is at most 1/s.
The constant is independent of the alphabet size and witness. -/
theorem growth {h L : ℕ} (hh : 0 < h) (hl : 0 < L) (hc : 0 < optimum h)
    (R s : ℕ) :
    ∃ C : ℕ, ∀ {K k : ℕ} {w : Word}, 0 < K → 3*K ≤ R*k → Upper K h L →
      w ∈ pool K h → Family (optimum h - 1) k (values K h w) →
      let d := 2*optimum h - 1
      A K h ≤ factor L Ω h * (3*K)^d + 1 ∧ (3*K)^(d*s) ≤ C * (A K h)^s * (3*K) := by
  obtain ⟨C,he⟩ := EndpointClassification.growth hh hl hc R s
  refine ⟨C,?_⟩
  intro K k w hk hb hu hw hf
  constructor
  · exact Finset.sup_le fun v _ => positive_bound hh (by omega) hl (support_values hu v) hc
  · have h := (he (by omega) hb (support_values hu w) hf).2
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Finset.le_sup (f:=fun v => (values K _ v).card) hw) s)))

end WordSpectrum
#print axioms WordSpectrum.prime
#print axioms WordSpectrum.zero
#print axioms WordSpectrum.growth
