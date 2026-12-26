import WordLowerTriple

/-! Transport the endpoint records from one fresh maximum to three. -/
namespace WordLower
open GapSearch WordTortoise WordDouble WordUpper

private theorem add_boosts {f g h : ℕ → ℕ} (he : ∀ j, f j + g j = h j)
    (d j : ℕ) : boost^[d] f j + boost^[d] g j = boost^[d] h j := by
  induction d generalizing j with
  | zero => exact he j
  | succ d ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply']
    cases j with
    | zero => exact ih 0
    | succ j =>
      rw [boost,boost,boost,← ih,← ih]
      omega

private theorem third_norm {U : Word} {x : ℕ} (hu : Below x U)
    (hs : Starts 3 (U++[x]) 1 0) (d j : ℕ) :
    boost^[d] (cuts 3 (U++[x]++[x]++[x])) j + boost^[d] (cuts 3 (U++[x])) j =
      tri (tri (boost^[d] (cuts 3 (U++[x])))) j := by
  have hz := hs.2 0 (by decide)
  have hz' : tri (cuts 3 (U++[x])) 0 = 0 := by rw [tri,hs.1,hz,prev]
  rw [← WordDouble.iterate _ hz,← WordDouble.iterate _ hz']
  apply add_boosts
  intro k
  rw [third_record hu,pair hu (Or.inr rfl)]

theorem third_aligned {U V : Word} {x y : ℕ} (hu : Below x U) (hv : Below y V)
    (hs : Starts 3 (U++[x]) 1 0) (he : Aligned (U++[x]) (V++[y])) :
    Aligned (U++[x]++[x]++[x]) (V++[y]++[y]++[y]) := by
  have hs' := (he.starts_iff _ _ _ (Or.inr rfl)).mp hs
  intro m hm
  have lu : (U++[x]++[x]++[x]).length = (U++[x]).length+2 := by simp
  have lv : (V++[y]++[y]++[y]).length = (V++[y]).length+2 := by simp
  rw [lu,lv,Nat.add_comm _ 2,Nat.add_comm (U++[x]).length 2,
    Function.iterate_add_apply,Function.iterate_add_apply boost 2 (U++[x]).length]
  apply congrArg (boost^[2])
  rcases hm with rfl|rfl
  · have ht {w : Word} {a : ℕ} (h : Below a w) :
        cuts 1 (w++[a]++[a]++[a]) = boost^[2] (cuts 1 (w++[a])) := by
      simpa only [List.append_assoc,List.replicate_succ,List.replicate_zero] using
        adjacent_run (fun b hb => (h b hb).le) 2
    rw [ht hu,ht hv,← Function.iterate_add_apply,← Function.iterate_add_apply,
      Nat.add_comm _ 2,Nat.add_comm (U++[x]).length 2,
      Function.iterate_add_apply,Function.iterate_add_apply boost 2 (U++[x]).length,
      he _ (Or.inl rfl)]
  · funext k
    have h1 := third_norm hu hs (V++[y]).length k
    have h2 := third_norm hv hs' (U++[x]).length k
    rw [he _ (Or.inr rfl)] at h1
    exact Nat.add_right_cancel (h1.trans h2.symm)
end WordLower
#print axioms WordLower.third_aligned
