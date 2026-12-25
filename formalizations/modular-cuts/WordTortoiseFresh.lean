import WordTortoise
import WordUpperRefine

/-! Each positive tortoise cut of a word ending in a fresh terminal run
restricts to a positive cut with at most one extra separator. -/
namespace WordTortoise
open GapSearch WordOrders WordPositive WordUpper


private theorem first_piece {U : Word} {x a : Nat}
    (hu : Below x U) (hn : U ≠ []) (ha : a ≤ 3)
    (hp : 0 < fertility 1 (U ++ List.replicate a x)) :
    0 < cuts 1 U 0 ∨ 0 < cuts 1 U 1 := by
  have he : Below x [] := by simp [Below]
  have hl : ∀ b ∈ U, b ≤ x := fun b hb => (hu b hb).le
  have he' : ∀ b ∈ U ++ [x], b ≤ x := by
    intro b hb
    rcases List.mem_append.mp hb with h|h
    · exact hl b h
    · simp at h; omega
  rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl|rfl
  · rw [List.replicate_zero,List.append_nil] at hp
    exact .inl hp
  · exact positive_lift hu hn hp
  · exact positive_lift hu hn (positive_separated hl he (by simpa using hp)).1
  · have h2 := (positive_separated he' he (by simpa using hp)).1
    exact positive_lift hu hn (positive_separated hl he (by simpa using h2)).1

theorem fresh_positive {U : Word} {x a j : Nat}
    (hu : Below x U) (hn : U ≠ []) (ha : a ≤ 3)
    (hp : 0 < cuts 1 (U ++ List.replicate a x) j) :
    ∃ i, i ≤ j+1 ∧ 0 < cuts 1 U i := by
  induction j generalizing U with
  | zero =>
    rcases first_piece hu hn ha hp with h|h
    · exact ⟨0,by omega,h⟩
    · exact ⟨1,by omega,h⟩
  | succ j ih =>
    obtain ⟨ps,hfl,hl,ht⟩ := (positive_cuts 1 _ _ (by simp [hn])).mp hp
    cases ps with
    | nil => simp at hl
    | cons p ps =>
      have hpf := (positive_fertility 1 p).mpr (ht p (by simp)).2
      have hpn := (ht p (by simp)).1
      rw [List.flatten_cons] at hfl
      rcases List.append_eq_append_iff.mp hfl with ⟨d,hU,hd⟩|⟨d,hp',hd⟩
      · by_cases hdn : d = []
        · rw [hdn,List.append_nil] at hU
          rw [hU]
          exact ⟨0,by omega,hpf⟩
        subst U
        have hdu := (Below.append.mp hu).2
        have hs : 0 < cuts 1 (d ++ List.replicate a x) j := by
          apply (positive_cuts 1 _ _ (by simp [hdn])).mpr
          exact ⟨ps,hd,Nat.succ.inj hl,fun y hy => ht y (List.mem_cons_of_mem _ hy)⟩
        obtain ⟨i,hi,hpos⟩ := ih hdu hdn hs
        exact ⟨i+1,by omega,(Nat.mul_pos hpf hpos).trans_le (concatenate _ _ hpn hdn)⟩
      · have hm : d = List.replicate d.length x := List.eq_replicate_of_mem fun y hy =>
          (List.mem_replicate.mp (hd.symm ▸ List.mem_append_left ps.flatten hy)).2
        have hs : d.length ≤ 3 := by
          have e := congrArg List.length hd
          rw [List.length_replicate,List.length_append] at e
          omega
        rw [hp',hm] at hpf
        rcases first_piece hu hn hs hpf with h|h
        · exact ⟨0,by omega,h⟩
        · exact ⟨1,by omega,h⟩

theorem fresh {U : Word} {x a t t' : Nat} (hu : Below x U) (hn : U ≠ [])
    (_hlo : 1 ≤ a) (ha : a ≤ 3) (hc : First 1 U t)
    (hp : First 1 (U ++ List.replicate a x) t') : t ≤ t'+1 := by
  obtain ⟨i,hi,hpos⟩ := fresh_positive hu hn ha hp.1
  exact Nat.le_trans (le_of_not_gt (fun h => hpos.ne' (hc.2 i h))) hi

end WordTortoise
#print axioms WordTortoise.fresh
