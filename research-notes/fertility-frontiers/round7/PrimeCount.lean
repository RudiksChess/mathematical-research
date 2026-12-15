import Dichotomy

namespace Threshold
open List Fertility
noncomputable section

/-- Usual multiplicative definition of a prime in the natural numbers. -/
def IsPrime (p : Nat) := 2 ≤ p ∧ ∀ a b : Nat, a*b = p → a = 1 ∨ b = 1

def Factors (n : Nat) (bs : List Nat) :=
  (∀ b ∈ bs, 2 ≤ b) ∧ bs.prod = n

theorem maximalFactors {n : Nat} (hn : 0 < n) :
    ∃ bs, Factors n bs ∧ ∀ cs, Factors n cs → cs.length ≤ bs.length := by
  have ex : ∃ bs, Factors n bs := by
    by_cases h : n = 1
    · exact ⟨[], by simp [Factors,h]⟩
    · exact ⟨[n],by simp [Factors]; omega⟩
  have bd (cs : List Nat) (h : Factors n cs) : cs.length ≤ n := by
    have e := FactorList.length_bound h.1
    rw [← prod_eq_foldr,h.2] at e
    omega
  suffices aux : ∀ t : Nat, (∀ cs, Factors n cs → cs.length ≤ t) →
      ∃ bs, Factors n bs ∧ ∀ cs, Factors n cs → cs.length ≤ bs.length from aux n bd
  intro t
  induction t with
  | zero =>
    obtain ⟨bs,h⟩ := ex
    exact fun b => ⟨bs,h,fun cs g => Nat.le_trans (b cs g) (Nat.zero_le _)⟩
  | succ t ih =>
    intro b
    by_cases r : ∃ bs, Factors n bs ∧ bs.length = t+1
    · obtain ⟨bs,h,he⟩ := r
      exact ⟨bs,h,fun cs g => he.symm ▸ b cs g⟩
    · apply ih
      intro cs g
      have e := b cs g
      have d : cs.length ≠ t+1 := fun a => r ⟨cs,g,a⟩
      omega

theorem maximalPrime {n : Nat} {bs : List Nat} (h : Factors n bs)
    (maximal : ∀ cs, Factors n cs → cs.length ≤ bs.length) :
    ∀ p ∈ bs, IsPrime p := by
  intro p hp
  have p2 := h.1 p hp
  refine ⟨p2,fun a b e => ?_⟩
  by_cases ha : a = 1
  · exact .inl ha
  by_cases hb : b = 1
  · exact .inr hb
  have pa : 2 ≤ a := by
    cases a with
    | zero => simp at e; omega
    | succ a => omega
  have pb : 2 ≤ b := by
    cases b with
    | zero => simp at e; omega
    | succ b => omega
  obtain ⟨l,r,rfl⟩ := append_of_mem hp
  have hz : Factors n (l ++ a::b::r) := by
    refine ⟨?_,?_⟩
    · intro z hmem
      simp only [mem_append,mem_cons] at hmem
      rcases hmem with h'|rfl|rfl|h'
      · exact h.1 _ (by simp [h'])
      · exact pa
      · exact pb
      · exact h.1 _ (by simp [h'])
    · rw [← h.2,prod_eq_foldr,prod_eq_foldr,FactorList.prod_append,FactorList.prod_append]
      simp [← Nat.mul_assoc,e]
  have impossible := maximal _ hz
  simp at impossible; omega

/-- Length of a longest factorization, with repeated primes counted separately. -/
def bigOmega (n : Nat) : Nat :=
  if h : 0 < n then (Classical.choose (maximalFactors h)).length else 0

theorem prime_product {n : Nat} (hn : 0 < n) :
    ∃ bs : List Nat, (∀ p ∈ bs, IsPrime p) ∧ bs.prod = n ∧ bs.length = bigOmega n := by
  have h := Classical.choose_spec (maximalFactors hn)
  exact ⟨_,maximalPrime h.1 h.2,h.1.2,by simp [bigOmega,hn]⟩

theorem factors_iff {k n : Nat} (hk : 1 ≤ k) (hn : 0 < n) :
    AtLeastFactors k n ↔ k ≤ bigOmega n := by
  have h := Classical.choose_spec (maximalFactors hn)
  simp only [bigOmega, dif_pos hn]
  constructor
  · rintro ⟨bs,rfl,ha,hb⟩
    exact h.2 bs ⟨ha,by rwa [prod_eq_foldr]⟩
  · intro hl
    obtain ⟨cs,hc,hf,he⟩ := groupFactors h.1.1 hk hl
    exact ⟨cs,hc,hf,he.trans ((prod_eq_foldr _).symm.trans h.1.2)⟩

theorem threshold {k n : Nat} (hk : 2 ≤ k) (hn : 0 < n) :
    (Tail (Row (Uniform k) n) ↔ k ≤ bigOmega n) ∧
    (Bdd (Row (Uniform k) n) ↔ bigOmega n < k) := by
  have h := uniform_dichotomy hk hn
  rwa [factors_iff (by omega) hn, Nat.not_le] at h

#print axioms prime_product
#print axioms threshold
end
end Threshold
