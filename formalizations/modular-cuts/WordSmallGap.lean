import WordDeficit

/-! A stricter finite retention test. Active gaps with positive hare
order must themselves contain a retained entry. At order one this forces
a hare leading coefficient of at least three. -/
namespace WordSmallGap
open GapSearch WordOrders WordUpper

variable {x t p : Nat} {w : Word}

theorem large_gap (hlo : 3 ≤ w.length) (hb : Bounded w)
    (ht : First 1 w t) (ho : cuts 1 w t = 1)
    (hh : 0 < cuts 3 w 0 + cuts 3 w 1) (hm : 0 < fertility 2 w)
    (ha : Below x w) (he : fertility 3 (w++[x,x]) = p) :
    10 ≤ p ∧ (8*w.length ≤ 3*p+1 ∨ 2*w.length+23 ≤ 3*p) := by
  have hn : w ≠ [] := List.length_pos_iff.mp (by omega)
  rw [double_formula ha hn] at he
  have hr : 0 < cuts 3 w 1 → 2*w.length ≤ 3*cuts 3 w 2+4 := refinement w hn hb 1
  by_cases hz : cuts 3 w 0 = 0
  · have hv : First 3 w 1 := by
      refine ⟨by omega,?_⟩
      intro i hi
      rwa [show i=0 by omega]
    have hm' : First 2 w 0 := ⟨hm,by intro j hj; omega⟩
    have h3 : 3 ≤ cuts 3 w 1 := WordDeficit.size_bound hn hb ht hv hm' ho
    specialize hr hv.1
    omega
  · have h0 : 2*w.length ≤ 3*cuts 3 w 1+2 := refinement w hn hb 0 (by omega)
    specialize hr (by omega)
    omega

private theorem pair_one (a b : Nat) : cuts 3 [a,b] 1 = 1 := by
  simp [cuts,List.range_succ,WordOrders.singleton]

private theorem pair_channel (a b : Nat) : fertility 3 [a,b] = fertility 1 [a,b] := by
  rcases Nat.lt_trichotomy a b with h|h|h
  · simp [fertility,List.permutations',List.eraseDups_cons,drain,feed,h,
      Nat.ne_of_lt h, Nat.ne_of_gt h,Nat.not_lt.mpr h.le]
  · subst b
    simp [fertility,List.permutations',List.eraseDups_cons,drain,feed]
  · simp [fertility,List.permutations',List.eraseDups_cons,drain,feed,h,
      Nat.ne_of_lt h, Nat.ne_of_gt h,Nat.not_lt.mpr h.le]


theorem shape (hn : w ≠ []) (hb : Bounded w)
    (ht : First 1 w t) (ho : cuts 1 w t = 1)
    (hh : 0 < cuts 3 w 0 + cuts 3 w 1) (hm : 0 < fertility 2 w)
    (ha : Below x w) (he : fertility 3 (w++[x,x]) = p) :
    (w.length = 1 ∧ p=3 ∧ t=0) ∨ (w.length = 2 ∧ p=6 ∧ t=0) ∨
    (3 ≤ w.length ∧ 10 ≤ p ∧ (8*w.length ≤ 3*p+1 ∨ 2*w.length+23 ≤ 3*p)) := by
  by_cases hlo : 3 ≤ w.length
  · exact Or.inr (Or.inr ⟨hlo,large_gap hlo hb ht ho hh hm ha he⟩)
  rw [double_formula ha hn] at he
  cases w with
  | nil => contradiction
  | cons a w =>
    cases w with
    | nil =>
      have hv : 0 < cuts 1 [a] 0 := by rw [cuts,WordOrders.singleton]; decide
      have ht' : t=0 := by
        by_contra! h
        exact hv.ne' (ht.2 0 (by omega))
      rw [vanishes 3 1 _ hn (by simp),vanishes 3 2 _ hn (by simp),cuts,WordOrders.singleton] at he
      exact Or.inl ⟨rfl,by omega,ht'⟩
    | cons b w =>
      have hw : w=[] := by
        simp only [List.length_cons] at hlo
        exact List.length_eq_zero_iff.mp (by omega)
      subst w
      have hp : 0 < cuts 3 [a,b] 0 := by
        by_contra! hz
        have hv : First 3 [a,b] 1 := by
          refine ⟨by rw [pair_one]; decide,?_⟩
          intro i hi
          rw [show i=0 by omega]
          omega
        have hm' : First 2 [a,b] 0 := ⟨hm,by intro j hj; omega⟩
        have h3 : 3 ≤ cuts 3 [a,b] 1 := WordDeficit.size_bound hn hb ht hv hm' ho
        rw [pair_one] at h3
        omega
      have hch : cuts 3 [a,b] 0 = cuts 1 [a,b] 0 := pair_channel a b
      have ht' : t=0 := by
        by_contra! h
        rw [hch,ht.2 0 (by omega)] at hp
        omega
      subst t
      rw [vanishes 3 2 _ hn (by simp),pair_one,hch,ho] at he
      exact Or.inr (Or.inl ⟨rfl,by omega,rfl⟩)

/-- Every retained gap with cost parameter p below ten is one of two
specific entries. The converse also follows from the singleton and equal pair. -/
theorem below_ten (hs : p < 10) : Retained (p,t) ↔ (p=3 ∨ p=6) ∧ t=0 := by
  constructor
  · intro hr
    obtain ⟨w,hn,_,ha,hb,⟨v,hv,hf,_⟩,he,hm,ht,ho⟩ := (retained_sharp p t).mp hr
    have hh : 0 < cuts 3 w 0 + cuts 3 w 1 := by
      rcases (show v=0 ∨ v=1 by omega) with rfl|rfl <;> omega
    have := shape hn hb ht ho hh hm ha he
    omega
  · rintro ⟨rfl|rfl,rfl⟩
    · exact GapSearch.singleton
    · refine ⟨[0,0],by decide,by simp,by decide,?_⟩
      decide

end WordSmallGap
#print axioms WordSmallGap.large_gap
#print axioms WordSmallGap.shape
#print axioms WordSmallGap.below_ten

namespace WordSmallGap
open GapSearch WordUpper

def cap (p : Nat) := if p=10 then 3 else (3*p-23)/2

def quick (p t : Nat) : Bool :=
  if p < 10 then decide ((p=3 ∨ p=6) ∧ t=0) else
  (List.range (cap p + 1)).any (fun n =>
    decide (t < n) && (lists (List.range n) n).any (passes (p,t)))

theorem quick_spec (p t : Nat) : quick p t = true ↔ Retained (p,t) := by
  rw [quick]
  split
  · rename_i ht
    rw [decide_eq_true_eq,below_ten ht]
  rename_i ht
  simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,lists_spec]
  constructor
  · rintro ⟨n,hn,h,w,⟨hw,ha⟩,hp⟩
    exact ⟨w,by unfold cap at hn; split at hn <;> omega,by rwa [hw],by omega,hp⟩
  · rintro ⟨w,_,ha,hw,hp⟩
    refine ⟨w.length,?_,hw,w,⟨rfl,ha⟩,hp⟩
    have hempty : w.isEmpty = false ↔ w ≠ [] := by cases w <;> simp
    simp only [passes,Bool.and_eq_true,Bool.not_eq_true',hempty,List.all_eq_true,
      decide_eq_true_eq,beq_iff_eq,List.mem_range] at hp
    obtain ⟨⟨⟨⟨⟨⟨hn,hc⟩,he⟩,hf⟩,hm⟩,ho⟩,hz⟩ := hp
    have hb : Bounded w := by
      intro a
      by_cases hm' : a ∈ w
      · exact hc a hm'
      · rw [List.count_eq_zero.mpr hm']; omega
    have := shape hn hb (t:=t) ⟨by omega,hz⟩ ho he hm ha hf
    unfold cap
    split <;> omega

theorem improvement (p : Nat) (hp : 11 ≤ p) : cap p + 9 = (3*p-5)/2 := by
  unfold cap
  split <;> omega

end WordSmallGap
#print axioms WordSmallGap.quick_spec
#print axioms WordSmallGap.improvement
