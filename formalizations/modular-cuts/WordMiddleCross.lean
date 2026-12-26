import WordMiddleFresh
import WordForced

/-! A positive crossing in the middle channel forces a terminal pair.
The interposed gap has a preimage and the left part has order at most one. -/
namespace WordMiddle
open GapSearch WordUpper WordOrders WordFibres WordPositive
variable {A B : Word} {x b m : Nat}

private theorem no_pair (hb : B ≠ []) (hl : Below x B) (P : Word)
    (he : P ++ [x,x] = A ++ [x] ++ (B ++ [x])) : False := by
  obtain ⟨q,y,rfl⟩ := WordForced.snoc hb
  have ee : (P++[x]) ++ [x] = ((A++[x]++q)++[y]) ++ [x] := by
    simpa [List.append_assoc] using he
  have e := List.append_cancel_right ee
  have eq : x = y := by
    have hh := congrArg List.getLast? e
    rw [List.getLast?_concat,List.getLast?_concat] at hh
    exact Option.some.inj hh
  have := hl y (by simp)
  omega

theorem crossing (ha : ∀ a ∈ A, a ≤ x) (hb : B ≠ []) (hl : Below x B)
    (hlo : 1 ≤ b) (hi : b ≤ 2) (hc : (A++[x]++(B++List.replicate b x)).count x ≤ 3)
    (hy : First 2 (A++[x]) m) (hpos : 0 < fertility 2 (A++[x]++(B++List.replicate b x))) :
    b=2 ∧ 0<fertility 2 B ∧ m≤1 := by
  obtain ⟨w,hw⟩ := (positive_fertility 2 _).mp hpos
  have e := conserves 2 w
  rw [hw] at e
  have hm : ∀ y ∈ w, y ≤ x := by
    intro y h
    have he := e.mem_iff.mpr h
    simp only [List.mem_append,List.mem_singleton,List.mem_replicate] at he
    rcases he with (h|rfl)|(h|⟨_,rfl⟩)
    · exact ha _ h
    · exact le_rfl
    · exact (hl _ h).le
    · exact le_rfl
  have eq := e.count_eq x
  rw [List.count_append,List.count_append,List.count_append,
    List.count_eq_zero.mpr hl.no,List.count_replicate] at eq hc
  simp only [List.count_singleton,if_true,beq_self_eq_true] at eq hc
  have he : w.count x = 2 ∨ w.count x = 3 := by omega
  rcases he with h|h
  · have : b=1 := by omega
    subst b
    obtain ⟨u,v,p,rfl,hu,hv,hp⟩ := split_three hm h
    rw [two hu hv hp] at hw
    exact False.elim (no_pair hb hl _ hw)
  obtain ⟨u,v,p,q,rfl,hu,hv,hp,hq⟩ := split_four hm h
  rw [middle hu hv hp hq] at hw
  have h2 : b=2 := by
    by_contra! hh
    have : b=1 := by omega
    subst b
    apply no_pair (A:=A) hb hl (drain 2 [] u ++ drain 2 [] v ++ drain 2 [] p ++ x::drain 2 [] q)
    simpa [List.append_assoc] using hw
  subst b
  have ha' : Below x A := by
    intro a hmem
    have := ha a hmem
    have he' : a ≠ x := by
      intro hh
      subst a
      have := List.count_pos_iff.mpr hmem
      omega
    omega
  rw [List.append_assoc A [x]] at hw
  obtain ⟨ea,eb⟩ := WordUpper.unique
    (Below.append.mpr ⟨Below.append.mpr ⟨hu.output 2,hv.output 2⟩,hp.output 2⟩) ha' hw
  refine ⟨rfl,(positive_fertility 2 B).mpr ⟨q,List.append_cancel_right eb⟩,?_⟩
  have hlast : 0 < fertility 2 (drain 2 [] v ++ drain 2 [] p ++ [x]) :=
    (positive_fertility 2 _).mpr ⟨_,one hv hp⟩
  rw [← ea,List.append_assoc (drain 2 [] u),List.append_assoc] at hy
  by_cases hn : drain 2 [] u = []
  · rw [hn,List.nil_append] at hy
    by_contra! hgt
    exact hlast.ne' (hy.2 0 (by omega))
  · have hpos := (positive_fertility 2 _).mpr ⟨u,rfl⟩
    have epos := (Nat.mul_pos hpos hlast).trans_le
      (concatenate 2 0 hn (by simp : drain 2 [] v ++ drain 2 [] p ++ [x] ≠ []))
    by_contra! hgt
    exact epos.ne' (hy.2 1 (by omega))

end WordMiddle
#print axioms WordMiddle.crossing
