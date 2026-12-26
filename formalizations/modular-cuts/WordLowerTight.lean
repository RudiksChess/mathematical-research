import WordLowerAudit
import WordForced

/-! The internal boundary of the two tight permutations is forced for
every capacity. In particular their concatenation is never a positive
output, the obstruction used at the repeated maximum. -/
namespace WordLower
open GapSearch

theorem tight_perm (l : Word) : (tight l).Perm l :=
  List.perm_iff_count.mpr (count_tight l)

theorem labels_unique (a : Packed) (d : ℕ) : (labels a d).Nodup :=
  List.nodup_range.filter _

theorem labels_distinct {a : Packed} {x y : ℕ} (h : x ∈ labels a 1)
    (e : y ∈ labels a 2) : x ≠ y := by
  rintro rfl
  have h1 := beq_iff_eq.mp (List.mem_filter.mp h).2
  have h2 := beq_iff_eq.mp (List.mem_filter.mp e).2
  omega

theorem tight_distinct (a : Packed) :
    (tight (leftLabels a)).Nodup ∧ (tight (rightLabels a)).Nodup := by
  rw [(tight_perm _).nodup_iff,(tight_perm _).nodup_iff]
  constructor
  · rw [leftLabels,List.nodup_append,List.nodup_append]
    refine ⟨⟨labels_unique _ _,(labels_unique _ _).drop,?_⟩,by simp,?_⟩
    · exact fun _ hx _ hy => labels_distinct hx (List.mem_of_mem_drop hy)
    · intro x hx y hy
      rw [List.mem_singleton] at hy
      subst y
      rcases List.mem_append.mp hx with e|e
      · exact (label_lt e).ne
      · exact (label_lt (List.mem_of_mem_drop e)).ne
  · rw [rightLabels,List.nodup_append]
    exact ⟨labels_unique _ _,(labels_unique _ _).take,
      fun _ hx _ hy => labels_distinct hx (List.mem_of_mem_take hy)⟩

theorem right_ne (a : Packed) (h : (labels a 2).length % 2 = 1) :
    tight (rightLabels a) ≠ [] := by
  apply List.ne_nil_of_length_pos
  rw [(tight_perm _).length_eq]
  have := (parity a h).2
  omega

theorem tight_zero (a : Packed) (h : (labels a 2).length % 2 = 1) (m : ℕ) :
    fertility m (tight (leftLabels a) ++ tight (rightLabels a)) = 0 :=
  WordForced.blocked m (List.mem_of_mem_getLast? (by rw [left_ends]; rfl))
    (right_ne a h) (right_below a)

theorem tight_forced (a : Packed) (h : (labels a 2).length % 2 = 1) (m k : ℕ) :
    cuts m (tight (leftLabels a) ++ tight (rightLabels a)) k =
      ∑ j ∈ Finset.range k, cuts m (tight (leftLabels a)) j *
        cuts m (tight (rightLabels a)) (k-1-j) := by
  obtain ⟨l,e⟩ := List.getLast?_eq_some_iff.mp (left_ends a)
  rw [e]
  exact WordForced.forced m k l (right_ne a h) (right_below a)

end WordLower
#print axioms WordLower.tight_distinct
#print axioms WordLower.tight_forced
