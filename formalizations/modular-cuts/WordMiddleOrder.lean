import WordPrime
/-! A cut in the middle channel can save two orders at a separated pair
only when the gap is itself a positive middle output. -/
namespace WordMiddle
open GapSearch WordOrders WordUpper
variable {A B : Word} {x b t s r : Nat}

private theorem minimum {V : Word} {i j : Nat} (h : First 2 V i) (hp : 0 < cuts 2 V j) :
    i ≤ j := le_of_not_gt fun he => hp.ne' (h.2 j he)

private theorem split {w : Word} {j : Nat} (hp : 0 < cuts 2 w (j+1)) :
    ∃ k, 0 < k ∧ k < w.length ∧ 0 < fertility 2 (w.take k) ∧
      0 < cuts 2 (w.drop k) j := by
  by_contra! h
  apply hp.ne'
  rw [WordForced.cut_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have := Finset.mem_range.mp hi
  by_cases hf : 0 < fertility 2 (w.take (i+1))
  · rw [Nat.eq_zero_of_le_zero (h (i+1) (by omega) (by omega) hf),mul_zero]
  · rw [Nat.eq_zero_of_not_pos hf,zero_mul]


variable (cross : ∀ {A B : Word} {x b m : Nat}, (∀ a ∈ A, a ≤ x) → B ≠ [] → Below x B →
    1 ≤ b → b ≤ 2 → (A++[x]++(B++List.replicate b x)).count x ≤ 3 →
    First 2 (A++[x]) m → 0 < fertility 2 (A++[x]++(B++List.replicate b x)) →
    b=2 ∧ 0 < fertility 2 B ∧ m ≤ 1)
variable (fr : ∀ {U : Word} {x a t t' : Nat}, Below x U → U ≠ [] → 1 ≤ a → a ≤ 3 →
    First 2 U t → First 2 (U ++ List.replicate a x) t' → t ≤ t'+a)

include cross fr in
theorem separated_bound (ha : ∀ a ∈ A, a ≤ x) (hb : B ≠ []) (hl : Below x B)
    (hlo : 1 ≤ b) (hi : b ≤ 2) (hc : (A++[x]++(B++List.replicate b x)).count x ≤ 3)
    (hy : First 2 (A++[x]) t) (hg : First 2 B s)
    (hp : 0 < cuts 2 (A++[x]++(B++List.replicate b x)) r) :
    t+s+1 ≤ r+b ∧ (t+1 ≤ r ∨ b=2 ∧ 0 < fertility 2 B) := by
  induction r generalizing A t with
  | zero =>
    obtain ⟨he,hf,ht⟩ := cross ha hb hl hlo hi hc hy hp
    have := minimum (j:=0) hg hf
    exact ⟨by omega,Or.inr ⟨he,hf⟩⟩
  | succ r ih =>
    obtain ⟨k,hk,hu,hf,hr⟩ := split hp
    simp only [List.length_append,List.length_singleton,List.length_replicate] at hu
    by_cases he : k ≤ A.length
    · rw [List.drop_append_of_le_length (by simp; omega : k ≤ (A++[x]).length),
        List.drop_append_of_le_length he] at hr
      rw [List.take_append_of_le_length (by simp; omega : k ≤ (A++[x]).length),
        List.take_append_of_le_length he] at hf
      have hn : A.drop k ++ [x] ≠ [] := by simp
      obtain ⟨j,hj,_⟩ := first_exists 2 _ hn
      have hc' : (A.drop k++[x]++(B++List.replicate b x)).count x ≤ 3 := by
        have h := congrArg (List.count x) (List.take_append_drop k A)
        simp only [List.count_append] at hc h ⊢
        omega
      have e := ih (fun a h => ha a (List.mem_of_mem_drop h)) hc' hj hr
      have hk' : A.take k ≠ [] := by
        apply List.ne_nil_of_length_pos
        rw [List.length_take]; omega
      have ho := (Nat.mul_pos hf hj.1).trans_le (concatenate 2 j hk' hn)
      rw [← List.append_assoc,List.take_append_drop] at ho
      have := minimum hy ho
      exact ⟨by omega,e.2.imp (by omega) id⟩
    by_cases ee : k = (A++[x]).length
    · rw [ee,List.take_left] at hf
      rw [ee,List.drop_left] at hr
      obtain ⟨j,hj,_⟩ := first_exists 2 (B++List.replicate b x) (by simp [hb])
      have := minimum (j:=0) hy hf
      have := minimum hj hr
      have := fr hl hb hlo (by omega) hg hj
      exact ⟨by omega,Or.inl (by omega)⟩
    have hun : (A++[x]).length < k := by simp at ee ⊢; omega
    rw [List.take_append,List.take_of_length_le hun.le] at hf
    let i := k - (A++[x]).length
    have hi' : 0 < i := by unfold i; omega
    by_cases hcut : i ≤ B.length
    · rw [List.take_append_of_le_length hcut] at hf
      have hn : B.take i ≠ [] := by
        apply List.ne_nil_of_length_pos
        rw [List.length_take]; omega
      have hx := WordForced.blocked 2 (A:=A++[x]) (x:=x) (by simp) hn
        (fun a ha' => hl a (List.mem_of_mem_take ha'))
      exact False.elim (hf.ne' hx)
    · have ei : i = B.length + 1 := by
        unfold i at *
        simp only [List.length_append,List.length_singleton] at *
        omega
      change 0 < fertility 2 (A++[x]++(B++List.replicate b x).take i) at hf
      rw [ei,List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left] at hf
      have hb' : (List.replicate b x).take 1 = [x] := by
        rcases (by omega : b=1 ∨ b=2) with rfl|rfl <;> rfl
      rw [hb'] at hf
      have hc' : (A++[x]++(B++List.replicate 1 x)).count x ≤ 3 := by
        simp only [List.count_append,List.count_replicate_self] at hc ⊢
        omega
      have := (cross ha hb hl (by decide) (by decide) hc' hy hf).1
      omega
end WordMiddle
#print axioms WordMiddle.separated_bound
