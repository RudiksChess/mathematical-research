import Quarter.Path
import Quarter.Coordinates

/-!
The predecessor bound for every protected spare interval.  A smaller
predecessor would occupy a spare slot and give a crossing positive word.
-/
namespace Quarter.Upper

open Fertility Joint List Interval
local notation "H" => score Fertility.Mode.hare

variable {W : ℕ → ℕ} {i r : ℕ} {w : Word} {L : List (ℕ × ℕ)}

/-- Appending the last maximum to a singleton followed by a positive right
child realizes the extra slot. The right child can end at the same maximum. -/
private theorem prepend_node {u : Word} {x m : ℕ} (hu : 0 < H u)
    (h : Below u (m+1)) (hx : x < m) : 0 < H (x :: (u ++ [m])) := by
  obtain ⟨_,p⟩ := Joint.positive.mp hu
  obtain ⟨_,q⟩ := Joint.positive.mp (Hare.singleton x).positive
  exact Joint.positive.mpr ⟨_,Pass.node q p (by simpa [Below,leftBound] using hx) h⟩

private theorem spare_end (sp : Spare w) :
    ∃ u m, w = u ++ [m] ∧ Below u (m+1) ∧ 0 < H u := by
  cases sp with
  | @lift a x ha h =>
    exact ⟨a,x,rfl,below_mono h (Nat.le_succ x),ha.positive⟩
  | @lift2 a x ha h =>
    exact ⟨a++[x],x,by simp,
      below_append.mpr ⟨below_mono h (Nat.le_succ x),by simp [Below]⟩,
      (Hare.lift ha h).positive⟩
  | @join2 a b x ha hb sep h =>
    exact ⟨a++b++[x],x,by simp,
      below_append.mpr ⟨below_mono h (Nat.le_succ x),by simp [Below]⟩,
      (Hare.join ha hb sep h).positive⟩

theorem spare_guard (rd : Reads W i w) (pr : Protected W i w) (sp : Spare w)
    (T : Interval.Layout) (tw : T.W = W) :
    Interval.Guard T i (i+w.length-1) := by
  obtain ⟨u,m,rfl,hu,hp⟩ := spare_end sp
  unfold Interval.Guard
  rw [tw,show i+(u++[m]).length-1 = i+u.length by simp,rd.last]
  constructor
  · intro j lo hi
    have hle : j-i < (u++[m]).length := by simp; omega
    have hb : Below (u++[m]) (m+1) := below_append.mpr ⟨hu,by simp [Below]⟩
    have hj := hb _ (getElem_mem hle)
    have e := rd (j-i) hle
    rw [Nat.add_sub_of_le lo] at e
    omega
  · intro hi
    by_contra! h
    have he := pr hi (u++[m]) [] (by simp) (by simp)
    have hp' := prepend_node hp hu h
    omega

theorem spare_inside (rd : Reads W i w) (pr : Protected W i w) (sp : Spare w)
    (T : Interval.Layout) (tw : T.W = W) (tv : T.V = levels W) (tk : T.K = inside L)
    (root : T.node 0 r) (hsize : i+w.length ≤ r+1) :
    bal w ≤ (inside L i (i+w.length-1) : ℤ) + 1 := by
  have ne : w ≠ [] := by cases sp <;> simp
  have len := length_pos_iff.mpr ne
  have hi := Interval.spare T root (Nat.zero_le i)
    (by omega : i ≤ i+w.length-1) (by omega) (spare_guard rd pr sp T tw)
  rwa [tv,tk,level_diff rd ne] at hi

end Quarter.Upper
