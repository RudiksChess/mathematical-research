import WordUpperSeparated

/-! When the old hare order pays for every new maximal letter, the exact
leading coefficient persists. Otherwise the slot formula gives a short run. -/

namespace WordUpper
open GapSearch WordForced WordOrders

variable {U : Word} {x a v : Nat}

theorem fresh_constant (hu : Below x U) (hn : U ≠ []) (ha : a ≤ 3)
    (hz : ∀ j < a, cuts 3 U j = 0) :
    fertility 3 (U ++ List.replicate a x) = cuts 3 U a := by
  rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl|rfl
  · rw [List.replicate_zero,List.append_nil]; rfl
  · change fertility 3 (U++[x]) = _
    rw [single_formula hu hn,hz 0 (by decide)]
    omega
  · change fertility 3 (U++[x,x]) = _
    rw [double_formula hu hn,hz 0 (by decide),hz 1 (by decide)]
    omega
  · change fertility 3 (U++[x,x,x]) = _
    rw [triple_formula hu hn,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide)]
    omega

theorem fresh_coefficient (hu : Below x U) (hn : U ≠ []) (ha : a ≤ 3)
    (k : Nat) (hz : ∀ j < k+a, cuts 3 U j = 0) :
    cuts 3 (U ++ List.replicate a x) k = cuts 3 U (k+a) := by
  induction k generalizing U with
  | zero =>
    rw [Nat.zero_add] at hz ⊢
    exact fresh_constant hu hn ha hz
  | succ k ih =>
    have hlen := List.length_pos_iff.mpr hn
    rw [cut_sum,show k.succ+a = (k+a)+1 by omega,cut_sum,
      List.length_append,List.length_replicate,show U.length + a - 1 = U.length - 1 + a by omega,
      Finset.sum_range_add]
    have he (j : Nat) : fertility 3 ((U ++ List.replicate a x).take (U.length-1+j+1)) = 0 := by
      rw [List.take_append,List.take_of_length_le (by omega),List.take_replicate]
      rw [fresh_constant hu hn (by omega) (fun d hd => hz d (by omega)),hz _ (by omega)]
    rw [Finset.sum_eq_zero (s:=Finset.range a) (fun i _ => by rw [he i,zero_mul]),add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [List.take_append_of_le_length (by omega : i+1 ≤ U.length),
      List.drop_append_of_le_length (by omega : i+1 ≤ U.length)]
    by_cases h0 : fertility 3 (U.take (i+1)) = 0
    · rw [h0,zero_mul,zero_mul]
    have hn' : U.drop (i+1) ≠ [] := by
      apply List.length_pos_iff.mp
      rw [List.length_drop]; omega
    have ha' : U.take (i+1) ≠ [] := by
      apply List.length_pos_iff.mp
      rw [List.length_take]; omega
    have hz' : ∀ d < k+a, cuts 3 (U.drop (i+1)) d = 0 := by
      intro d hd
      have hh := concatenate 3 d ha' hn'
      rw [List.take_append_drop,hz _ (by omega)] at hh
      exact (Nat.eq_zero_of_le_zero hh |> Nat.mul_eq_zero.mp).resolve_left h0
    rw [ih (fun b hb => hu b (List.mem_of_mem_drop hb)) hn' hz']

theorem fresh_order (hu : Below x U) (hn : U ≠ []) (ha : a ≤ 3)
    (ho : First 3 U (v+a)) :
    First 3 (U ++ List.replicate a x) v ∧
    cuts 3 (U ++ List.replicate a x) v = cuts 3 U (v+a) := by
  have he := fresh_coefficient hu hn ha v ho.2
  refine ⟨⟨by rw [he]; exact ho.1,?_⟩,he⟩
  intro j hj
  rw [fresh_coefficient hu hn ha j (fun i hi => ho.2 i (by omega)),ho.2 _ (by omega)]

end WordUpper
#print axioms WordUpper.fresh_order

namespace WordUpper
open GapSearch WordOrders

/-- At a short lift, only bounded-length children are possible. -/
theorem fresh_short {U : Word} {x a v : Nat}
    (hu : Below x U) (hn : U ≠ []) (hb : Bounded U) (ha : a ≤ 3)
    (ho : First 3 U v) (hs : v < a) :
    let p := fertility 3 (U ++ List.replicate a x)
    First 3 (U ++ List.replicate a x) 0 ∧ a+1 ≤ p ∧ U.length ≤ 2*p+3 := by
  have hp := ho.1
  have hr := refinement U hn hb v hp
  have h : a+1 ≤ fertility 3 (U ++ List.replicate a x) ∧
      U.length ≤ 2*fertility 3 (U ++ List.replicate a x)+3 := by
    rcases (show a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl
    · change 2 ≤ fertility 3 (U++[x]) ∧ U.length ≤ 2*fertility 3 (U++[x])+3
      rw [single_formula hu hn]
      obtain rfl : v=0 := by omega
      norm_num only at hr
      omega
    · change 3 ≤ fertility 3 (U++[x,x]) ∧ U.length ≤ 2*fertility 3 (U++[x,x])+3
      rw [double_formula hu hn]
      rcases (show v=0 ∨ v=1 by omega) with rfl|rfl <;> norm_num only at hr <;> omega
    · change 4 ≤ fertility 3 (U++[x,x,x]) ∧ U.length ≤ 2*fertility 3 (U++[x,x,x])+3
      rw [triple_formula hu hn]
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> norm_num only at hr <;> omega
  exact ⟨⟨Nat.lt_of_lt_of_le (Nat.succ_pos a) h.1,by intro i hi; omega⟩,h⟩

end WordUpper
#print axioms WordUpper.fresh_short
