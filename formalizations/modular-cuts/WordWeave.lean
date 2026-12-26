import WordLowerUnit
import WordLowerTight

/-! The permutation used by the terminal completion is a unit at every
channel. Removing its extreme labels gives the same problem two letters
shorter, and the two labels contribute exactly two boosts. -/

namespace WordLower
open GapSearch WordUpper WordOrders WordTortoise

private theorem strict {l : Word} (hs : l.Pairwise (· ≤ ·)) (hd : l.Nodup) :
    l.Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hs
    obtain ⟨h₃,h₄⟩ := List.nodup_cons.mp hd
    refine List.pairwise_cons.mpr ⟨?_,ih h₂ h₄⟩
    intro b hb
    have := h₁ b hb
    have hne : a ≠ b := by rintro rfl; exact h₃ hb
    omega

private theorem single_delta (m x : ℕ) : cuts m [x] = delta := by
  funext k
  cases k with
  | zero => exact WordOrders.singleton _ _
  | succ k => exact vanishes _ _ _ (by simp) (by simp)

private theorem extremes {x z m : ℕ} {U : Word} (hm : m=1 ∨ m=2 ∨ m=3)
    (hn : U ≠ []) (hl : ∀ y ∈ U, x < y) (hu : Below z U) :
    cuts m (U++[x,z]) = boost (boost (cuts m U)) := by
  obtain ⟨A,y,rfl⟩ := WordForced.snoc hn
  have hxy := hl y (by simp)
  have hx : x < z := hxy.trans (hu y (by simp))
  have hb : Below y [x] := by simpa [Below]
  have hmax : Below z (A++[y]++[x]) := Below.append.mpr ⟨hu,by simpa [Below]⟩
  have he := join_exact hm (by simp) hb hmax
  rw [single_delta,conv_delta] at he
  simpa only [List.append_assoc,List.singleton_append] using he

theorem weave_unit (l : Word) (ho : l.length % 2 = 1) (hs : l.Pairwise (· < ·))
    {m : ℕ} (hm : m=1 ∨ m=2 ∨ m=3) : cuts m (weave l) = boost^[l.length-1] delta := by
  match l with
  | [] => simp at ho
  | [x] =>
    rw [weave]
    exact single_delta m x
  | x::y::ys =>
    let L := (y::ys).dropLast
    let z := (y::ys).getLast (by simp)
    have he : L ++ [z] = y::ys := List.dropLast_append_getLast (by simp)
    have hlen : L.length+2 = (x::y::ys).length := by simp [L]
    have hodd : L.length % 2 = 1 := by omega
    have hn : L ≠ [] := by intro h; simp [h] at hodd
    have hs' : (x::(L++[z])).Pairwise (· < ·) := by rwa [he]
    obtain ⟨hl,hu⟩ := List.pairwise_cons.mp hs'
    obtain ⟨hsL,_,huz⟩ := List.pairwise_append.mp hu
    have hp : (weave L).Perm L := List.perm_iff_count.mpr (count_weave L)
    have hne : weave L ≠ [] := by
      apply List.length_pos_iff.mp
      rw [hp.length_eq]
      exact List.length_pos_iff.mpr hn
    have h1 : ∀ a ∈ weave L, x < a :=
      fun a ha => hl a (List.mem_append_left _ (hp.mem_iff.mp ha))
    have h2 : Below z (weave L) := fun a ha => huz a (hp.mem_iff.mp ha) z (by simp)
    rw [weave]
    change cuts m (weave L ++ [x,z]) = _
    rw [extremes hm hne h1 h2,weave_unit L hodd hsL hm,
      show (x::y::ys).length-1 = 2+(L.length-1) by omega, Function.iterate_add_apply]
    rfl
termination_by l.length
decreasing_by simp

theorem tight_unit (l : Word) (ho : l.length % 2 = 1) (hd : l.Nodup)
    {m : ℕ} (hm : m=1 ∨ m=2 ∨ m=3) : cuts m (tight l) = boost^[l.length-1] delta := by
  let s := l.mergeSort (· ≤ ·)
  have hp : s.Perm l := List.mergeSort_perm _ _
  have hs : s.Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le:=fun x y : ℕ => decide (x ≤ y))
      (by simp; omega) (by simp; omega) l
    simpa [s] using h
  have he := weave_unit s (by rwa [hp.length_eq]) (strict hs (hp.nodup_iff.mpr hd)) hm
  rw [hp.length_eq] at he
  exact he

end WordLower
#print axioms WordLower.weave_unit
#print axioms WordLower.tight_unit
