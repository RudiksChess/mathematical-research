import Graph

/-!
Elementary fourth-moment counts for the two branch graphs.

Fix the first pair (x,y). In a nonexceptional collision the two unordered
pairs of squares agree. An exceptional pair occurs only at product square 3
for the main graph and at square sum 0 for the auxiliary graph.
-/
namespace Branch
open Finset
namespace Energy

variable {p : ℕ} [Fact p.Prime]
local instance : NoZeroDivisors (ZMod p) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    by_cases ha : a = 0
    · exact .inl ha
    right
    obtain ⟨k,rfl⟩ := ZMod.natCast_zmod_surjective a
    have hc : Nat.Coprime k p := by
      apply Nat.Coprime.symm
      rwa [Nat.Prime.coprime_iff_not_dvd Fact.out, ← CharP.cast_eq_zero_iff (ZMod p)]
    have ht := ZMod.coe_mul_inv_eq_one k hc
    calc
      _ = ((k : ZMod p) * (k : ZMod p)⁻¹)*b := by rw [ht,one_mul]
      _ = 0 := by rw [mul_right_comm,h,zero_mul]

def sqx (x : U p) : ZMod p := (x : ZMod p)^2

omit [Fact p.Prime] in
theorem sqx_mul (x : U p) : sqx x * sqx x⁻¹ = 1 := by
  unfold sqx
  rw [← mul_pow, Units.mul_inv, one_pow]

omit [Fact p.Prime] in
theorem add_inv (x y : U p) :
    sqx x * sqx y * (sqx x⁻¹ + sqx y⁻¹) = sqx x + sqx y := by
  calc
    _ = sqx x * (sqx y * sqx y⁻¹) + sqx y * (sqx x * sqx x⁻¹) := by ring
    _ = _ := by rw [sqx_mul, sqx_mul, mul_one, mul_one]

theorem common_pairs (x y z w : U p) (hs : sqx x + sqx y = sqx z + sqx w)
    (hm : sqx x * sqx y = sqx z * sqx w) :
    sqx z = sqx x ∨ sqx z = sqx y := by
  have h : (sqx z - sqx x) * (sqx z - sqx y) = 0 := by
    linear_combination hm - sqx z * hs
  simpa only [mul_eq_zero, sub_eq_zero] using h

omit [Fact p.Prime] in
theorem first_graph (x y z w : U p) (h : graph x + graph y = graph z + graph w) :
    x*y = z*w := congrArg (fun t : G p => t.1.toMul) h

theorem split_graph (x y z w : U p) (h : graph x + graph y = graph z + graph w) :
    sqx x * sqx y = 3 ∨ sqx z = sqx x ∨ sqx z = sqx y := by
  have hm : sqx x * sqx y = sqx z * sqx w := by
    simpa only [sqx, Units.val_mul, mul_pow] using congrArg sqx (first_graph x y z w h)
  have hv := congrArg Prod.snd h
  simp only [graph,Prod.snd_add,valF,←sq] at hv
  change sqx x+2-3*sqx x⁻¹ + (sqx y+2-3*sqx y⁻¹) =
      sqx z+2-3*sqx z⁻¹ + (sqx w+2-3*sqx w⁻¹) at hv
  have hzw := add_inv z w
  rw [← hm] at hzw
  have prod_eq :
      (sqx x * sqx y-3) * ((sqx x+sqx y)-(sqx z+sqx w)) = 0 := by
    linear_combination (sqx x * sqx y)*hv + 3*(add_inv x y) - 3*hzw
  rcases mul_eq_zero.mp prod_eq with he | he
  · exact .inl (sub_eq_zero.mp he)
  · exact .inr (common_pairs x y z w (sub_eq_zero.mp he) hm)

theorem split_aux (x y z w : U p) (h : auxGraph x + auxGraph y = auxGraph z + auxGraph w) :
    sqx x + sqx y = 0 ∨ sqx z = sqx x ∨ sqx z = sqx y := by
  have hs : sqx x+sqx y = sqx z+sqx w := congrArg Prod.fst h
  have hi : sqx x⁻¹+sqx y⁻¹ = sqx z⁻¹+sqx w⁻¹ := congrArg Prod.snd h
  by_cases hz : sqx x + sqx y = 0
  · exact .inl hz
  have hu : sqx z⁻¹+sqx w⁻¹ ≠ 0 := by
    intro bad
    apply hz
    rw [hs, ← add_inv z w, bad, mul_zero]
  right
  apply common_pairs x y z w hs
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (sqx x * sqx y - sqx z * sqx w) * (sqx z⁻¹ + sqx w⁻¹) = 0 from ?_)).resolve_right hu
  rw [sub_mul,add_inv z w, ← hi, add_inv x y, hs, sub_self]

theorem sq_bound (a : ZMod p) : #{x : U p | sqx x = a} ≤ 2 := by
  by_cases h : ∃ x : U p, sqx x = a
  · obtain ⟨x,rfl⟩ := h
    have sub : (univ.filter fun y : U p => sqx y = sqx x) ⊆ ({x,-x} : Finset (U p)) := by
      intro y hy
      have eq : (y : ZMod p)^2 = (x : ZMod p)^2 := (mem_filter.mp hy).2
      obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.mp eq
      · simp [Units.ext h]
      · have hm : y = -x := Units.ext h
        simp [hm]
    exact le_trans (card_le_card sub) (by exact le_trans (card_insert_le _ _) (by simp))
  · have h0 : (univ.filter fun x : U p => sqx x = a) = (∅ : Finset (U p)) := by
      ext x
      simp [not_exists.mp h x]
    simp [h0]

theorem two_bound (a b : ZMod p) :
    #{x : U p | sqx x = a ∨ sqx x = b} ≤ 4 := by
  rw [filter_or]
  exact le_trans (card_union_le _ _) (Nat.add_le_add (sq_bound a) (sq_bound b))

theorem energy_count {A : Type} [Add A] [DecidableEq A]
    (f : U p → A) (k : ℕ) (bad : U p → U p → Prop) [∀ x, DecidablePred (bad x)]
    (few : ∀ x : U p, #(univ.filter (bad x)) ≤ 2)
    (tails : ∀ x y z : U p, #{w : U p | f x + f y = f z + f w} ≤ k)
    (pairs : ∀ x y z w : U p, f x + f y = f z + f w →
      bad x y ∨ sqx z = sqx x ∨ sqx z = sqx y) :
    energy f ≤ 6*k*(p-1)^2 := by
  have card : #(univ : Finset (U p)) = p-1 := by
    rw [card_univ,ZMod.card_units_eq_totient,Nat.totient_prime Fact.out]
  have xy (x y : U p) :
      (∑ z : U p, ∑ w : U p, if f x + f y = f z + f w then 1 else 0 : ℕ) ≤
        4*k + (if bad x y then (p-1)*k else 0) := by
    simp_rw [←Finset.card_filter]
    by_cases hh : bad x y
    · rw [if_pos hh]
      calc
        _ ≤ ∑ _z : U p, k := sum_le_sum (fun z _ => tails x y z)
        _ = (p-1)*k := by rw [sum_const,card,smul_eq_mul]
        _ ≤ _ := Nat.le_add_left _ _
    · rw [if_neg hh, add_zero]
      calc
        _ ≤ ∑ z : U p, if sqx z=sqx x ∨ sqx z=sqx y then k else 0 := by
          apply sum_le_sum
          intro z _
          split
          · exact tails x y z
          · rename_i hno
            have empty : (univ.filter fun w : U p => f x+f y=f z+f w) = ∅ := by
              apply eq_empty_iff_forall_notMem.mpr
              intro w hw
              exact hno ((pairs x y z w (mem_filter.mp hw).2).resolve_left hh)
            rw [empty,card_empty]
        _ ≤ 4*k := by
          rw [← sum_filter, sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right k (two_bound _ _)
  unfold energy
  calc
    _ ≤ ∑ x : U p, ∑ y : U p, (4*k + (if bad x y then (p-1)*k else 0)) :=
      sum_le_sum (fun x _ => sum_le_sum (fun y _ => xy x y))
    _ ≤ ∑ _x : U p, ((p-1)*(4*k)+2*((p-1)*k)) := by
      apply sum_le_sum
      intro x _
      rw [sum_add_distrib, sum_const, card, smul_eq_mul, ←sum_filter, sum_const, smul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (few x)) _
    _ = _ := by rw [sum_const,card,smul_eq_mul]; ring

theorem prod_choice {x a b : ZMod p} (h : (x-a)*(x-b)=0) :
    x = a ∨ x = b := by
  simpa only [mul_eq_zero,sub_eq_zero] using h

end Energy
open Energy

variable {p : ℕ} [Fact p.Prime]

theorem graph_energy (_hp : 223 ≤ p) : energy (@graph p) ≤ 6*(p-1)^2 := by
  rw [← mul_one 6]
  apply energy_count graph 1 (fun x y => sqx x * sqx y = 3) _ _ split_graph
  · intro x
    apply le_trans _ (sq_bound (3*sqx x⁻¹))
    apply card_le_card
    intro y hy
    apply mem_filter.mpr
    have hxy := (mem_filter.mp hy).2
    exact ⟨mem_univ _, by rw [← hxy, mul_right_comm, sqx_mul, one_mul]⟩
  · intro x y z
    apply card_le_one.mpr
    intro a ha b hb
    exact mul_left_cancel ((first_graph x y z a (mem_filter.mp ha).2).symm.trans
      (first_graph x y z b (mem_filter.mp hb).2))

theorem aux_energy (_hp : 223 ≤ p) : energy (@auxGraph p) ≤ 12*(p-1)^2 := by
  apply energy_count auxGraph 2 (fun x y => sqx x + sqx y = 0) _ _ split_aux
  · intro x
    apply le_trans _ (sq_bound (-sqx x))
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,eq_neg_of_add_eq_zero_right (mem_filter.mp hy).2⟩
  · intro x y z
    apply le_trans _ (sq_bound (sqx x + sqx y - sqx z))
    apply card_le_card
    intro w hw
    have hs : sqx x+sqx y = sqx z+sqx w := congrArg Prod.fst (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [hs,add_sub_cancel_left]⟩

theorem slope_fiber (_hp : 223 ≤ p) (z : ZMod p) :
    #{x : U p | slope (x : ZMod p) (↑(x⁻¹)) = z} ≤ 4 := by
  by_cases h : ∃ a : U p, slope (a : ZMod p) (↑(a⁻¹)) = z
  · obtain ⟨a, rfl⟩ := h
    apply le_trans _ (two_bound (sqx a) (3*sqx a⁻¹))
    apply card_le_card
    intro x hx
    have he := (mem_filter.mp hx).2
    simp only [slope, ←sq] at he
    change sqx x+3*sqx x⁻¹=sqx a+3*sqx a⁻¹ at he
    have hf : (sqx x-sqx a)*(sqx x-3*sqx a⁻¹)=0 := by
      linear_combination sqx x*he - 3*(sqx_mul x) + 3*(sqx_mul a)
    exact mem_filter.mpr ⟨mem_univ _, prod_choice hf⟩
  · rw [show (univ.filter fun x : U p => slope (x : ZMod p) (↑(x⁻¹)) = z) = ∅ from
        eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨x,(mem_filter.mp hx).2⟩,card_empty]
    exact Nat.zero_le _
end Branch
