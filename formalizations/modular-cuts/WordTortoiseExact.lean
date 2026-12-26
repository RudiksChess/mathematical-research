import WordLowerLocal
import WordTortoiseLead
import WordMiddleFresh
import WordUpperProper

/-!
# Exact coefficient identities for terminal maxima

The same induction applies to all three capacities for a fresh maximum.
For the tortoise the argument also applies to an old maximum after a
nonempty lower gap. Each subsequent adjacent maximum only multiplies by
1+X. Combining these identities with the forced cut gives a full product
formula with no multiplicity restriction.
-/
namespace WordTortoise
open GapSearch WordUpper WordOrders WordForced WordLower WordFibres WordSlots WordPositive

variable {w : Word} {x m : ℕ}

def prev (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => f k

theorem boost_eq (f : ℕ → ℕ) (k : ℕ) : boost f k = f k + prev f k := by
  cases k <;> rfl

theorem snoc_sum (hn : w ≠ []) (m x k : ℕ) :
    cuts m (w++[x]) (k+1) =
      (∑ i ∈ Finset.range (w.length-1),
        fertility m (w.take (i+1)) * cuts m (w.drop (i+1) ++ [x]) k) +
      fertility m w * cuts m [x] k := by
  have hl := List.length_pos_iff.mpr hn
  rw [cut_sum,List.length_append,List.length_singleton,
    show w.length+1-1 = (w.length-1)+1 by omega,Finset.sum_range_succ,
    Nat.sub_add_cancel hl,List.take_left,List.drop_left]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [List.take_append_of_le_length (by omega : i+1 ≤ w.length),
    List.drop_append_of_le_length (by omega : i+1 ≤ w.length)]

theorem prev_sum (w : Word) (m x k : ℕ) :
    (∑ i ∈ Finset.range (w.length-1),
      fertility m (w.take (i+1)) * prev (cuts m (w.drop (i+1))) k) +
      fertility m w * cuts m [x] k = cuts m w k := by
  cases k with
  | zero => simp [prev,cuts,WordOrders.singleton]
  | succ k =>
    rw [vanishes m (k+1) [x] (by simp) (by simp),mul_zero,add_zero]
    exact (cut_sum m w k).symm

/-- Transfer the two-slot rule on terminal subwords to every coefficient. -/
theorem lift_rule (hn : w ≠ [])
    (h : ∀ i < w.length, fertility m (w.drop i ++ [x]) =
      2*cuts m (w.drop i) 0 + cuts m (w.drop i) 1) (k : ℕ) :
    cuts m (w++[x]) k = boost (boost (cuts m w)) (k+1) := by
  induction k generalizing w with
  | zero =>
    have he := h 0 (List.length_pos_iff.mpr hn)
    rw [List.drop_zero] at he
    rw [show cuts m (w++[x]) 0 = fertility m _ by rfl,he,boost,boost,boost]
    ring
  | succ k ih =>
    rw [snoc_sum hn]
    have hi (i : ℕ) (hi : i ∈ Finset.range (w.length-1)) :
        cuts m (w.drop (i+1) ++ [x]) k =
          cuts m (w.drop (i+1)) (k+1) + cuts m (w.drop (i+1)) k +
          (cuts m (w.drop (i+1)) k + prev (cuts m (w.drop (i+1))) k) := by
      have hl := Finset.mem_range.mp hi
      have he : w.drop (i+1) ≠ [] := by rw [ne_eq,List.drop_eq_nil_iff]; omega
      rw [ih he,boost,boost,boost_eq]
      intro j hj
      rw [List.length_drop] at hj
      rw [List.drop_drop]
      exact h _ (by omega)
    have he := Finset.sum_congr (s₁:=Finset.range (w.length-1)) rfl
      (fun i hi' => congrArg (fun v => fertility m (w.take (i+1)) * v) (hi i hi'))
    rw [he]
    simp only [mul_add,Finset.sum_add_distrib]
    rw [Nat.add_assoc _ _ (fertility m w * _),Nat.add_assoc _ _ (fertility m w * _),
      prev_sum,← cut_sum,← cut_sum,boost,boost,boost]


theorem repeat_rule (hn : w ≠ [])
    (h : ∀ i < w.length, fertility m (w.drop i ++ [x]) = fertility m (w.drop i))
    (k : ℕ) : cuts m (w++[x]) k = boost (cuts m w) k := by
  induction k generalizing w with
  | zero =>
    have he := h 0 (List.length_pos_iff.mpr hn)
    rw [List.drop_zero] at he
    exact he
  | succ k ih =>
    rw [snoc_sum hn]
    have hi (i : ℕ) (hi : i ∈ Finset.range (w.length-1)) :
        cuts m (w.drop (i+1) ++ [x]) k =
          cuts m (w.drop (i+1)) k + prev (cuts m (w.drop (i+1))) k := by
      have hl := Finset.mem_range.mp hi
      have he : w.drop (i+1) ≠ [] := by rw [ne_eq,List.drop_eq_nil_iff]; omega
      rw [ih he,boost_eq]
      intro j hj
      rw [List.length_drop] at hj
      rw [List.drop_drop]
      exact h _ (by omega)
    have he := Finset.sum_congr (s₁:=Finset.range (w.length-1)) rfl
      (fun i hi' => congrArg (fun v => fertility m (w.take (i+1)) * v) (hi i hi'))
    rw [he]
    simp only [mul_add,Finset.sum_add_distrib]
    rw [Nat.add_assoc,prev_sum,← cut_sum,boost]

theorem fresh_exact (hu : Below x w) (hn : w ≠ []) (hm : m = 1 ∨ m = 2 ∨ m = 3) (k : ℕ) :
    cuts m (w++[x]) k = boost (boost (cuts m w)) (k+1) := by
  apply lift_rule hn
  intro i hi
  have he : w.drop i ≠ [] := by rw [ne_eq,List.drop_eq_nil_iff]; omega
  have hb : Below x (w.drop i) := fun a ha => hu a (List.mem_of_mem_drop ha)
  rcases hm with rfl|rfl|rfl
  · exact fertility_lift hb he
  · exact WordMiddle.single_formula hb he
  · exact WordUpper.single_formula hb he

theorem nonterminal_fertility (ha : ∀ y ∈ w, y ≤ x) (hn : w ≠ [])
    (hl : w.getLast? ≠ some x) :
    fertility 1 (w++[x]) = 2*cuts 1 w 0 + cuts 1 w 1 := by
  rw [← card_slots2 1 w hn]
  apply last_fibre ha
  intro A B
  refine ⟨fun h => ⟨mem_slots2.mp h,?_⟩,fun h => mem_slots2.mpr h.1⟩
  have he := mem_slots2.mp h
  have hm : ∀ y ∈ drain 1 [] B, y ≤ x :=
    fun y hy => ha _ (he ▸ List.mem_append_right (drain 1 [] A) hy)
  apply Below.input (m:=1)
  intro y hy
  have hle := hm y hy
  by_contra! e
  have hxy : y = x := by omega
  subst y
  obtain ⟨p,hp⟩ := ends hm hy ((positive_fertility _ _).mpr ⟨B,rfl⟩)
  apply hl
  rw [← he,hp,← List.append_assoc]
  simp

theorem nonterminal_exact (ha : ∀ y ∈ w, y ≤ x) (hn : w ≠ [])
    (hl : w.getLast? ≠ some x) (k : ℕ) :
    cuts 1 (w++[x]) k = boost (boost (cuts 1 w)) (k+1) := by
  apply lift_rule hn
  intro i hi
  apply nonterminal_fertility (fun a h => ha a (List.mem_of_mem_drop h))
  · rw [ne_eq,List.drop_eq_nil_iff]; omega
  · rw [List.getLast?_drop,if_neg (Nat.not_le.mpr hi)]
    exact hl

theorem adjacent_exact (ha : ∀ y ∈ w, y ≤ x) :
    cuts 1 (w++[x]++[x]) = boost (cuts 1 (w++[x])) := by
  funext k
  apply repeat_rule (by simp)
  intro i hi
  rw [List.length_append,List.length_singleton] at hi
  rw [List.drop_append_of_le_length (by omega : i ≤ w.length)]
  have hm : ∀ y ∈ w.drop i, y ≤ x := fun y h => ha y (List.mem_of_mem_drop h)
  have he := fertility_separated hm (B:=[]) (by simp [Below])
  rwa [List.append_nil,show fertility 1 [] = 1 by rfl,mul_one] at he


def convolution (f g : ℕ → ℕ) (k : ℕ) :=
  ∑ j ∈ Finset.range (k+1), f j * g (k-j)

theorem forced_series {A B : Word} {y : ℕ} (m : ℕ) (hb : B ≠ []) (hl : Below y B) :
    cuts m (A++[y]++B) = prev (convolution (cuts m (A++[y])) (cuts m B)) := by
  funext k
  rw [forced m k A hb hl]
  cases k with
  | zero => simp [prev]
  | succ k => rw [prev,convolution,Nat.add_sub_cancel]

theorem boost_prev (f : ℕ → ℕ) (k : ℕ) :
    boost (boost (prev f)) (k+1) = boost (boost f) k := by
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- A single join at a forced boundary. The two alphabets may overlap. -/
theorem join_exact {A B : Word} {y : ℕ}
    (hm : m = 1 ∨ m = 2 ∨ m = 3) (hb : B ≠ []) (hl : Below y B)
    (hu : Below x (A++[y]++B)) :
    cuts m (A++[y]++B++[x]) =
      boost (boost (convolution (cuts m (A++[y])) (cuts m B))) := by
  funext k
  rw [fresh_exact hu (by simp) hm,forced_series m hb hl,boost_prev]

theorem adjacent_run (ha : ∀ y ∈ w, y ≤ x) (n : ℕ) :
    cuts 1 (w++List.replicate (n+1) x) = boost^[n] (cuts 1 (w++[x])) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hm : ∀ y ∈ w++List.replicate n x, y ≤ x := by
      intro y hy
      rcases List.mem_append.mp hy with h|h
      · exact ha _ h
      · exact (List.mem_replicate.mp h).2.le
    rw [Function.iterate_succ_apply',← ih,List.replicate_succ',← List.append_assoc,
      List.replicate_succ',← List.append_assoc,adjacent_exact hm]

/-- For b=n+1 the separated-maximum polynomial is (1+X)^(b+1)
times the product of the two child polynomials, in every degree. -/
theorem separated_exact {A B : Word} (ha : ∀ y ∈ A, y ≤ x)
    (hb : B ≠ []) (hl : Below x B) (n : ℕ) :
    cuts 1 (A++[x]++(B++List.replicate (n+1) x)) =
      boost^[n+2] (convolution (cuts 1 (A++[x])) (cuts 1 B)) := by
  have hm : ∀ y ∈ A++[x]++B, y ≤ x := by
    intro y hy
    simp only [List.mem_append,List.mem_singleton] at hy
    rcases hy with (h|rfl)|h
    · exact ha _ h
    · exact le_rfl
    · exact (hl _ h).le
  have hn : (A++[x]++B).getLast? ≠ some x := by
    rw [List.getLast?_append,List.getLast?_eq_some_getLast hb]
    intro h
    have he : B.getLast hb = x := Option.some.inj h
    exact hl.no (he ▸ List.getLast_mem hb)
  rw [← List.append_assoc,adjacent_run hm,Function.iterate_add_apply]
  apply congrArg (boost^[n])
  funext k
  rw [nonterminal_exact hm (by simp) hn,forced_series 1 hb hl,boost_prev]
  rfl

end WordTortoise

#print axioms WordTortoise.fresh_exact
#print axioms WordTortoise.join_exact
#print axioms WordTortoise.adjacent_run
#print axioms WordTortoise.separated_exact
