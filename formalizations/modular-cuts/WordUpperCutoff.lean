import WordUpperPrefix
import WordUpperProper

/-! Sharp gap and terminal cutoffs for the executable word maps. -/
namespace WordUpper
open GapSearch WordOrders WordSpectrum

variable {K h x : Nat} {w u : Word}

theorem Prefix.bounded (p : Prefix K h w u) : Bounded u := by
  intro a
  by_cases ha : a ∈ u
  · exact (p.triple a (p.below a ha)).le
  · exact (List.count_eq_zero.mpr ha).trans_le (Nat.zero_le _)

theorem Prefix.refinement (p : Prefix K h w u) : Refinement u :=
  fun j _ hj => WordUpper.refinement u p.ne p.bounded j hj.1

theorem Prefix.sharp_order (p : Prefix K h w u) (hh : 0 < h) (large : h < 2*K) :
    First 3 u 3 ∧ cuts 3 u 3 = h :=
  p.order hh (Or.inr ⟨large,p.refinement⟩)

theorem ordered_prefix (hk : 2 ≤ K) (hh : 0 < h) (large : h < 2*K)
    (hw : w ∈ pool K h) : ∃ u, Prefix K h w u ∧ First 3 u 3 ∧ cuts 3 u 3 = h := by
  obtain ⟨u,p⟩ := prefix_exists hk hh hw
  exact ⟨u,p,p.sharp_order hh large⟩

theorem gap_cutoff (hu : Below x u) (hn : u ≠ []) (hb : Bounded u)
    (hp : 0 < cuts 3 u 0 + cuts 3 u 1) :
    3 ≤ fertility 3 (u++[x,x]) ∧ 2*u.length+5 ≤ 3*fertility 3 (u++[x,x]) := by
  rw [double_formula hu hn]
  have e0 : 0 < cuts 3 u 0 → 2*u.length ≤ 3*cuts 3 u 1+2 := refinement u hn hb 0
  have e1 : 0 < cuts 3 u 1 → 2*u.length ≤ 3*cuts 3 u 2+4 := refinement u hn hb 1
  by_cases h0 : 0 < cuts 3 u 0
  · specialize e0 h0
    omega
  · specialize e1 (by omega)
    omega


theorem retained_sharp (p t : Nat) :
    Retained (p,t) ↔
    ∃ w : Word, w ≠ [] ∧ w.length ≤ (3*p-5)/2 ∧ Below w.length w ∧ Bounded w ∧
      (∃ v < 2, First 3 w v) ∧ fertility 3 (w ++ [w.length,w.length]) = p ∧
      0 < fertility 2 w ∧ First 1 w t ∧ cuts 1 w t = 1 := by
  rw [retained_iff]
  constructor
  · rintro ⟨w,hn,_,ha,hb,hf,he,hm,ht,ht'⟩
    have h : Bounded w := by
      intro a
      by_cases hw : a ∈ w
      · exact hb a hw
      · rw [List.count_eq_zero.mpr hw]; omega
    refine ⟨w,hn,?_,ha,h,hf,he,hm,ht,ht'⟩
    obtain ⟨v,hv,ho,_⟩ := hf
    have hp : 0 < cuts 3 w 0 + cuts 3 w 1 := by
      rcases (show v=0 ∨ v=1 by omega) with rfl|rfl <;> omega
    have hc := gap_cutoff ha hn h hp
    rw [he] at hc
    omega
  · rintro ⟨w,hn,hl,ha,hb,hf,he,hm,ht,ht'⟩
    exact ⟨w,hn,by omega,ha,fun a _ => hb a,hf,he,hm,ht,ht'⟩

/-- Witnesses for the original executable test obey the shorter cutoff. -/
theorem passes_bound (p t : Nat) (w : Word) (ha : Below w.length w)
    (hp : passes (p,t) w = true) : w.length ≤ (3*p-5)/2 := by
  have hempty : w.isEmpty = false ↔ w ≠ [] := by cases w <;> simp
  simp only [passes,Bool.and_eq_true,Bool.not_eq_true',hempty,
    List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨hn,hc⟩,he⟩,hf⟩,_⟩,_⟩,_⟩ := hp
  have hb : Bounded w := by
    intro a
    by_cases hw : a ∈ w
    · exact hc a hw
    · rw [List.count_eq_zero.mpr hw]; omega
  have h := gap_cutoff ha hn hb he
  rw [hf] at h
  omega

def retainedShort (p t : Nat) : Bool :=
  (List.range ((3*p-5)/2+1)).any (fun n =>
    decide (t < n) && (lists (List.range n) n).any (passes (p,t)))

theorem retainedShort_spec (p t : Nat) : retainedShort p t = true ↔ Retained (p,t) := by
  simp only [retainedShort,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,lists_spec]
  constructor
  · rintro ⟨n,hn,ht,w,⟨hw,ha⟩,hp⟩
    exact ⟨w,by omega,by rwa [hw],by omega,hp⟩
  · rintro ⟨w,_,ha,ht,hp⟩
    have := passes_bound p t w ha hp
    exact ⟨w.length,by omega,ht,w,⟨rfl,ha⟩,hp⟩

end WordUpper
#print axioms WordUpper.ordered_prefix
#print axioms WordUpper.gap_cutoff
#print axioms WordUpper.retained_sharp
#print axioms WordUpper.retainedShort_spec
