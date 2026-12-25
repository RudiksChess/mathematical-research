import WordLowerThirdAlign
import WordCompletion
import WordWeave

/-! The two tight permutations form a unit. The forced outer boundary
moves each leading term by one degree. Three fresh maxima extract exactly
the specified fertilities and preserve endpoint agreement. -/
namespace WordLower
open GapSearch WordTortoise WordUpper WordOrders

namespace End
def P (a : Packed) := (wrap (wrap a)).w
def R (a : Packed) := tight (leftLabels a) ++ tight (rightLabels a) ++ [a.n+1]
def W (a : Packed) := P a ++ R a
def first (a : Packed) := W a ++ [a.n+2]

variable {a : Packed} {m j p : ℕ}

theorem below (a : Packed) : Below (a.n+2) (W a) := by
  intro y hy
  rcases List.mem_append.mp hy with h|h
  · exact (wrap (wrap a)).lt _ h
  · rcases List.mem_append.mp h with h|h
    · exact Nat.lt_succ_of_lt (WordCompletion.tight_below a _ h)
    · exact (List.mem_singleton.mp h).trans_lt (Nat.lt_succ_self _)

theorem ne (a : Packed) : W a ≠ [] := by simp [W,R]

theorem form (a : Packed) : completion a = W a ++ [a.n+2,a.n+2,a.n+2] := by
  simp [completion,W,P,R,List.append_assoc]

theorem unit (ha : (labels a 2).length % 2 = 1) (hm : m=1 ∨ m=2 ∨ m=3) :
    cuts m (R a) = boost^[(R a).length-1] delta := by
  have ht := tight_distinct a
  have hp := parity a ha
  have hl := tight_unit (leftLabels a) hp.1 ((tight_perm _).nodup_iff.mp ht.1) hm
  have hr := tight_unit (rightLabels a) hp.2 ((tight_perm _).nodup_iff.mp ht.2) hm
  have he := WordCompletion.tight_below a
  obtain ⟨l,el⟩ := List.getLast?_eq_some_iff.mp (left_ends a)
  rw [el] at he hl
  have len : (R a).length-1 =
      2+((leftLabels a).length-1 + ((rightLabels a).length-1)) := by
    rw [R,List.length_append,List.length_append,(tight_perm _).length_eq,
      (tight_perm _).length_eq,List.length_singleton]
    omega
  rw [len,R,el,join_exact hm (right_ne _ ha) (right_below _) he,hl,hr,
    ← boost_convolution,conv_delta,Function.iterate_add_apply boost 2]
  rfl

theorem record (ha : (labels a 2).length % 2 = 1) (hm : m=1 ∨ m=2 ∨ m=3) :
    cuts m (W a) = prev (boost^[(R a).length-1] (cuts m (P a))) := by
  have he := WordCompletion.forced a ha m hm
  change cuts m (W a) = prev (convolution (cuts m (P a)) (cuts m (R a))) at he
  have hc := boost_convolution (cuts m (P a)) delta 0 ((R a).length-1)
  rw [zero_add,Function.iterate_zero_apply,conv_delta] at hc
  rw [he,unit ha hm,← hc]

theorem starts (ha : (labels a 2).length % 2 = 1) (hm : m=1 ∨ m=2 ∨ m=3)
    (hs : Starts m (P a) j p) : Starts m (W a) (j+1) p := by
  have e := (boosts_initial (cuts m (P a)) ((R a).length-1) j p).mpr hs
  unfold Starts
  rw [record ha hm]
  refine ⟨e.1,?_⟩
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact e.2 i (Nat.succ_lt_succ_iff.mp hi)

theorem first_record (ha : (labels a 2).length % 2 = 1) (hm : m=1 ∨ m=2 ∨ m=3) :
    cuts m (first a) = boost^[(R a).length+1] (cuts m (P a)) := by
  funext k
  have h : (R a).length+1 = 2+((R a).length-1) := by
    have h' : 0 < (R a).length := by simp [R]
    omega
  rw [first,fresh_exact (below a) (ne a) hm,record ha hm,boost_prev,h,
    Function.iterate_add_apply]
  rfl

theorem aligned {b : Packed} (ha : (labels a 2).length % 2 = 1)
    (hb : (labels b 2).length % 2 = 1) (he : Aligned (P a) (P b)) :
    Aligned (first a) (first b) := by
  intro m hm
  have h : m = 1 ∨ m = 2 ∨ m = 3 := hm.imp_right Or.inr
  have hl (c : Packed) : (first c).length = (P c).length+(R c).length+1 := by
    simp only [first,W,List.length_append,List.length_singleton]
  let n := (R a).length+(R b).length+2
  rw [hl,hl,first_record ha h,first_record hb h,← Function.iterate_add_apply,
    ← Function.iterate_add_apply,
    show (P b).length+(R b).length+1+((R a).length+1) = n+(P b).length by unfold n; omega,
    show (P a).length+(R a).length+1+((R b).length+1) = n+(P a).length by unfold n; omega,
    Function.iterate_add_apply,Function.iterate_add_apply boost n (P a).length,he m hm]

end End
open End

theorem terminal {a : Packed} {h m : ℕ} (ha : (labels a 2).length % 2 = 1)
    (ht : Starts 1 (P a) 0 1) (hm : Starts 2 (P a) 1 m) (hh : Starts 3 (P a) 2 h) :
    fertility 1 (completion a) = 1 ∧ fertility 2 (completion a) = m ∧
      fertility 3 (completion a) = h := by
  obtain ⟨ht1,ht0⟩ := End.starts ha (by decide) ht
  obtain ⟨hm2,hm0⟩ := End.starts ha (by decide) hm
  obtain ⟨hh3,hh0⟩ := End.starts ha (by decide) hh
  rw [End.form,tortoise_fibre (End.below a),WordSlots.card_slots2 _ _ (End.ne a),
    WordMiddle.triple_formula (End.below a) (End.ne a),WordUpper.triple_formula (End.below a) (End.ne a)]
  rw [ht0 0 (by decide),ht1,hm0 0 (by decide),hm0 1 (by decide),hm2,
    hh0 0 (by decide),hh0 1 (by decide),hh0 2 (by decide),hh3]
  simp

theorem terminal_records {a b : Packed}
    (ha : (labels a 2).length % 2 = 1) (hb : (labels b 2).length % 2 = 1)
    (h0 : cuts 3 (P a) 0 = 0) (h1 : cuts 3 (P a) 1 = 0) (he : Aligned (P a) (P b)) :
    Aligned (completion a) (completion b) := by
  have hs : Starts 3 (first a) 1 0 := by
    change Initial (cuts 3 (first a)) _ _
    rw [first_record ha (by decide),boosts_initial]
    exact ⟨h1,fun i hi => by rwa [show i=0 by omega]⟩
  have h := third_aligned (End.below a) (End.below b) hs (End.aligned ha hb he)
  rw [End.form,End.form]
  simpa only [List.append_assoc,List.singleton_append] using h

end WordLower
#print axioms WordLower.terminal
#print axioms WordLower.terminal_records
