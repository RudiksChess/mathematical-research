import WordLowerDerived
import WordMiddleFresh

/-! Appending the second adjacent maximum at capacity two or three
amounts to adding the neighboring coefficients and the current one. -/
namespace WordDouble
open GapSearch WordUpper WordOrders WordTortoise WordLower WordForced
variable {w : Word} {m x : ℕ}

def tri (f : ℕ → ℕ) (i : ℕ) := f (i+1) + f i + prev f i

private theorem rule (hn : w ≠ [])
    (h : ∀ i < w.length, fertility m (w.drop i ++ [x]) =
      cuts m (w.drop i) 1 + cuts m (w.drop i) 0) (k : ℕ) :
    cuts m (w++[x]) k = tri (cuts m w) k := by
  induction k generalizing w with
  | zero =>
    have he := h 0 (List.length_pos_iff.mpr hn)
    rw [List.drop_zero] at he
    exact he
  | succ k ih =>
    rw [snoc_sum hn]
    have hi (i : ℕ) (hi : i ∈ Finset.range (w.length-1)) :
        cuts m (w.drop (i+1) ++ [x]) k =
          cuts m (w.drop (i+1)) (k+1) + cuts m (w.drop (i+1)) k +
          prev (cuts m (w.drop (i+1))) k := by
      have hl := Finset.mem_range.mp hi
      have he : w.drop (i+1) ≠ [] := by rw [ne_eq,List.drop_eq_nil_iff]; omega
      apply ih he
      intro j hj
      rw [List.length_drop] at hj
      rw [List.drop_drop]
      exact h _ (by omega)
    have he := Finset.sum_congr (s₁:=Finset.range (w.length-1)) rfl
      (fun i hi' => congrArg (fun v => fertility m (w.take (i+1)) * v) (hi i hi'))
    rw [he]
    simp only [mul_add,Finset.sum_add_distrib]
    rw [Nat.add_assoc _ _ (fertility m w * _),prev_sum,← cut_sum,← cut_sum]
    rfl

theorem pair (hu : Below x w) (hm : m=2 ∨ m=3) :
    cuts m (w++[x]++[x]) = tri (cuts m (w++[x])) := by
  funext k
  apply rule (by simp)
  intro i hi
  rw [List.length_append,List.length_singleton] at hi
  rw [List.drop_append_of_le_length (show i ≤ w.length by omega)]
  by_cases e : w.drop i = []
  · rw [e,List.nil_append,vanishes m 1 [x] (by simp) (by simp)]
    rcases hm with rfl|rfl <;>
      simp [cuts,fertility,List.permutations',List.eraseDups_cons,drain,feed]
  have hl : Below x (w.drop i) := fun a ha => hu a (List.mem_of_mem_drop ha)
  rw [List.append_assoc,fresh_exact hl e (.inr hm) 1,fresh_exact hl e (.inr hm) 0]
  have he : fertility m (w.drop i ++ ([x] ++ [x])) =
      3*cuts m (w.drop i) 0 + 3*cuts m (w.drop i) 1 + cuts m (w.drop i) 2 := by
    rcases hm with rfl|rfl
    · exact WordMiddle.double_formula hl e
    · exact WordUpper.double_formula hl e
  rw [he]
  simp only [boost]
  ring

theorem tri_boost {f : ℕ → ℕ} (h : f 0 = 0) : tri (boost f) = boost (tri f) := by
  funext i
  match i with
  | 0 | 1 | i+2 => simp [tri,prev,boost,h] <;> ring

theorem iterate (f : ℕ → ℕ) (hf : f 0 = 0) (n : ℕ) :
    boost^[n] (tri f) = tri (boost^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',tri_boost]
    have he : Initial (boost^[n] f) 0 0 := (boosts_initial _ _ _ _).mpr ⟨hf,by simp⟩
    exact he.1

variable {a b : Packed}
def dbl (a : Packed) := join a (leaf false) 2 two
def sing (a : Packed) := join a (leaf false) 1 one
theorem first_record (a : Packed) : cuts 1 (dbl a).w = boost (cuts 1 (sing a).w) :=
  by simpa only [List.append_assoc] using adjacent_exact (fun _ h => ((juxtapose a (leaf false)).lt _ h).le)
theorem pair_record (a : Packed) (hm : m=2 ∨ m=3) :
    cuts m (dbl a).w = tri (cuts m (sing a).w) :=
  by simpa only [List.append_assoc] using pair (juxtapose a (leaf false)).lt hm

theorem copy_starts {i p : ℕ} (hm : m=1 ∨ m=2 ∨ m=3)
    (hi : Starts m a.w i p) : Starts m (sing a).w i p := by
  have h : Starts m (leaf false).w 0 1 := ⟨WordOrders.singleton m 0,by simp⟩
  simpa only [mul_one] using join_starts hm hi h

theorem reduce {i p : ℕ} (hm : m=2 ∨ m=3)
    (h : Starts m a.w (i+1) p) : Starts m (dbl a).w i p := by
  obtain ⟨he,hl⟩ := copy_starts (.inr hm) h
  unfold Starts
  rw [pair_record a hm]
  constructor
  · have hv : prev (cuts m (sing a).w) i = 0 := by
      cases i with
      | zero => rfl
      | succ j => exact hl _ (by omega)
    rw [tri,he,hl i (by omega),hv,add_zero,add_zero]
  · intro j hj
    have hv : prev (cuts m (sing a).w) j = 0 := by
      cases j with
      | zero => rfl
      | succ j => exact hl _ (by omega)
    rw [tri,hl (j+1) (by omega),hl j (by omega),hv]

theorem length_dbl (a : Packed) : (dbl a).w.length = (sing a).w.length + 1 := by
  simp [dbl,sing,join,run,Nat.add_assoc]

theorem double_step {u h p : ℕ} (hs : Stage a b 0 (u+1) 1 h p) :
    Stage (join a (leaf false) 2 two) (join b (leaf false) 2 two) 0 u 1 h p := by
  have aligned : Aligned (sing a).w (sing b).w :=
    joins_aligned hs.agreement (fun _ _ => rfl)
  change Stage (dbl a) (dbl b) 0 u 1 h p
  refine ⟨?_,reduce (by decide) hs.hare,reduce (by decide) hs.middle,?_⟩
  · unfold Starts
    rw [first_record]
    exact (boost_initial _ _ _).mpr (copy_starts (by decide) hs.tortoise)
  · intro i hi
    rw [length_dbl,length_dbl,Function.iterate_succ_apply',Function.iterate_succ_apply']
    rcases hi with rfl|rfl
    · rw [first_record,first_record,← Function.iterate_succ_apply,← Function.iterate_succ_apply,
        Function.iterate_succ_apply',Function.iterate_succ_apply',aligned 1 (by decide)]
    · have ha := copy_starts (by decide) hs.hare
      have hb := copy_starts (by decide) hs.other.2
      rw [pair_record _ (by decide),pair_record _ (by decide),
        iterate _ (ha.2 0 (by omega)),iterate _ (hb.2 0 (by omega)),aligned 3 (by decide)]
end WordDouble
#print axioms WordDouble.pair
#print axioms WordDouble.double_step
