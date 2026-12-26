import WordLowerWitness
import WordUpperCutoff

/-! Any active short gap on sparse labels contributes to the actual finite search. -/
namespace WordGap
open GapSearch WordUpper WordOrders WordLower

theorem retained {x t v : Nat} {B : Word} (hl : Below x B) (hb : B ≠ []) (hc : Bounded B)
    (hv : First 3 B v) (hs : v < 2) (hm : 0 < fertility 2 B)
    (ht : First 1 B t) (hone : cuts 1 B t = 1) :
    3 ≤ fertility 3 (B++[x,x]) ∧ Retained (fertility 3 (B++[x,x]),t) := by
  have hp := hv.1
  have hu : 0 < cuts 3 B 0 + cuts 3 B 1 := by
    rcases (show v=0 ∨ v=1 by omega) with rfl|rfl <;> omega
  obtain ⟨ha,hsize⟩ := gap_cutoff hl hb hc hu
  obtain ⟨C,f,hf,he,_,hn⟩ := compressBelow B x hb hl (fun a _ => hc a)
  have hlen : C.w.length = B.length := by simpa using congrArg List.length he
  have hn' : C.w ≠ [] := by intro e; rw [e,List.map_nil] at he; exact hb he.symm
  have hle : Below C.w.length C.w := by
    intro a h
    have ha' : a < C.n := by
      by_contra! hne
      exact (List.count_eq_zero.mp (C.count.out hne)) h
    omega
  have eq (m j : Nat) : cuts m C.w j = cuts m B j := by rw [← cuts_map hf,he]
  refine ⟨ha,(retained_sharp _ _).mpr ⟨C.w,hn',by omega,hle,?_,⟨v,hs,?_⟩,?_,?_,?_,eq 1 t |>.trans hone⟩⟩
  · intro a
    rw [← List.count_map_of_injective C.w f hf.injective a,he]
    exact hc _
  · simpa only [First,eq] using hv
  · rw [double_formula hle hn',double_formula hl hb,eq,eq,eq]
  · rwa [← fertility_map hf,he]
  · simpa only [First,eq] using ht

end WordGap
#print axioms WordGap.retained
