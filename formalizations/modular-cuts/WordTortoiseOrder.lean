import WordTortoiseFresh
import WordUpperCutoff
import WordForced

/-! A positive tortoise split restricts to the prefix through the maximum
and to the gap, losing at most one occupied slot between them. -/
namespace WordTortoise
open GapSearch WordOrders WordUpper

variable {A B : Word} {x b t s r : Nat}

private theorem minimum {V : Word} {i j : Nat} (h : First 1 V i) (hp : 0 < cuts 1 V j) :
    i ≤ j := le_of_not_gt fun he => hp.ne' (h.2 j he)

private theorem split {w : Word} {j : Nat} (hp : 0 < cuts 1 w (j+1)) :
    ∃ k, 0 < k ∧ k < w.length ∧ 0 < fertility 1 (w.take k) ∧
      0 < cuts 1 (w.drop k) j := by
  by_contra! h
  apply hp.ne'
  rw [WordForced.cut_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have := Finset.mem_range.mp hi
  by_cases hf : 0 < fertility 1 (w.take (i+1))
  · rw [Nat.eq_zero_of_le_zero (h (i+1) (by omega) (by omega) hf),mul_zero]
  · rw [Nat.eq_zero_of_not_pos hf,zero_mul]

section
variable (sep : ∀ {P B : Word} {x : Nat}, (∀ a ∈ P, a ≤ x) → Below x B →
    0 < fertility 1 (P ++ [x] ++ B ++ [x]) →
    0 < fertility 1 (P ++ [x]) ∧ 0 < fertility 1 B)
variable (fr : ∀ {U : Word} {x a t t' : Nat}, Below x U → U ≠ [] → 1 ≤ a → a ≤ 3 →
    First 1 U t → First 1 (U ++ List.replicate a x) t' → t ≤ t'+1)

include sep in
private theorem positive (ha : ∀ a ∈ A, a ≤ x) (hl : Below x B) (hlo : 1 ≤ b)
    (hi : b ≤ 2) (hp : 0 < fertility 1 (A++[x]++(B++List.replicate b x))) :
    0 < fertility 1 (A++[x]) ∧ 0 < fertility 1 B := by
  apply sep ha hl
  rcases (by omega : b=1 ∨ b=2) with rfl|rfl
  · simpa [List.append_assoc] using hp
  · have he : ∀ a ∈ A++[x]++B, a ≤ x := by
      intro a hu
      simp only [List.mem_append,List.mem_singleton] at hu
      rcases hu with (h|rfl)|h
      · exact ha _ h
      · exact le_rfl
      · exact (hl _ h).le
    exact (sep he (B:=[]) (by simp [Below]) (by simpa [List.append_assoc] using hp)).1

include sep fr in
theorem separated_bound (ha : ∀ a ∈ A, a ≤ x) (hb : B ≠ []) (hl : Below x B)
    (hlo : 1 ≤ b) (hi : b ≤ 2) (hy : First 1 (A++[x]) t) (hg : First 1 B s)
    (hp : 0 < cuts 1 (A++[x]++(B++List.replicate b x)) r) : t+s ≤ r := by
  induction r generalizing A t with
  | zero =>
    obtain ⟨he,hf⟩ := positive sep ha hl hlo hi hp
    have := minimum (j:=0) hy he
    have := minimum (j:=0) hg hf
    omega
  | succ r ih =>
    obtain ⟨k,hk,hu,hf,hr⟩ := split hp
    simp only [List.length_append,List.length_singleton,List.length_replicate] at hu
    by_cases he : k ≤ A.length
    · rw [List.drop_append_of_le_length (by simp; omega : k ≤ (A++[x]).length),
        List.drop_append_of_le_length he] at hr
      rw [List.take_append_of_le_length (by simp; omega : k ≤ (A++[x]).length),
        List.take_append_of_le_length he] at hf
      have hn : A.drop k ++ [x] ≠ [] := by simp
      obtain ⟨j,hj,_⟩ := first_exists 1 _ hn
      have e := ih (fun a h => ha a (List.mem_of_mem_drop h)) hj hr
      have hk' : A.take k ≠ [] := by
        apply List.ne_nil_of_length_pos
        rw [List.length_take]; omega
      have ho := (Nat.mul_pos hf hj.1).trans_le (concatenate 1 j hk' hn)
      rw [← List.append_assoc,List.take_append_drop] at ho
      have := minimum hy ho
      omega
    by_cases ee : k = (A++[x]).length
    · rw [ee,List.take_left] at hf
      rw [ee,List.drop_left] at hr
      obtain ⟨j,hj,_⟩ := first_exists 1 (B++List.replicate b x) (by simp [hb])
      have := minimum (j:=0) hy hf
      have := minimum hj hr
      have := fr hl hb hlo (by omega) hg hj
      omega
    have hun : (A++[x]).length < k := by simp at ee ⊢; omega
    rw [List.take_append,List.take_of_length_le hun.le] at hf
    let i := k - (A++[x]).length
    have hi' : 0 < i := by unfold i; omega
    by_cases hcut : i ≤ B.length
    · rw [List.take_append_of_le_length hcut] at hf
      have hn : B.take i ≠ [] := by
        apply List.ne_nil_of_length_pos
        rw [List.length_take]; omega
      have hx := WordForced.blocked 1 (A:=A++[x]) (x:=x) (by simp) hn
        (fun a ha' => hl a (List.mem_of_mem_take ha'))
      exact False.elim (hf.ne' hx)
    · have ei : i = B.length + 1 := by
        unfold i at *
        simp only [List.length_append,List.length_singleton] at *
        omega
      change 0 < fertility 1 (A++[x]++(B++List.replicate b x).take i) at hf
      rw [ei,List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left] at hf
      have hb' : (List.replicate b x).take 1 = [x] := by
        rcases (by omega : b=1 ∨ b=2) with rfl|rfl <;> rfl
      rw [hb',← List.append_assoc] at hf
      obtain ⟨he',hf'⟩ := sep ha hl hf
      have := minimum (j:=0) hy he'
      have := minimum (j:=0) hg hf'
      omega
end

theorem separated (ha : ∀ a ∈ A, a ≤ x) (hb : B ≠ []) (hl : Below x B)
    (hlo : 1 ≤ b) (hi : b ≤ 2) (_hcnt : (A++[x]++(B++List.replicate b x)).count x ≤ 3)
    (hy : First 1 (A++[x]) t) (hg : First 1 B s)
    (hp : First 1 (A++[x]++(B++List.replicate b x)) r) : t+s ≤ r :=
  separated_bound (fun h l p => positive_separated h l p)
    (fun h e a d c p => fresh h e a d c p) ha hb hl hlo hi hy hg hp.1

end WordTortoise
#print axioms WordTortoise.separated
