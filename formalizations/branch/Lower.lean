import Core

/-!
Finite obstruction certificates for the branch threshold. The table stores the
normalized second coordinate multiplied by 48. For lower bounds we need only
the implication from a representation to the corresponding table entry.
-/
namespace Branch
namespace Lower

abbrev Table := Array (Array Bool)

variable {m : ℕ} [NeZero m]

def tabulate (m : ℕ) (f : ZMod m → ZMod m → Bool) : Table :=
  Array.ofFn fun i : Fin m => Array.ofFn fun j : Fin m => f (i.val : ZMod m) (j.val : ZMod m)

def read (a : Table) (h v : ZMod m) : Bool := a[h.val]![v.val]!

theorem read_tab (f : ZMod m → ZMod m → Bool) (h v : ZMod m) :
    read (tabulate m f) h v = f h v := by
  unfold read tabulate
  rw [getElem!_pos _ h.val (by simpa using ZMod.val_lt h), Array.getElem_ofFn,
      getElem!_pos _ v.val (by simpa using ZMod.val_lt v), Array.getElem_ofFn]
  simp only [ZMod.natCast_zmod_val]

def moves (m : ℕ) : List (ZMod m × ZMod m) :=
  ((List.range m).map fun t : ℕ => (t : ZMod m)).filterMap fun x =>
    let y := x⁻¹
    if x*y = 1 then some (y, valF x y) else none

theorem moves_mem (x y : ZMod m) (hi : x*y = 1) : (y,valF x y) ∈ moves m := by
  unfold moves
  rw [List.mem_filterMap]
  refine ⟨x,List.mem_map.mpr ⟨x.val,List.mem_range.mpr (ZMod.val_lt x),ZMod.natCast_zmod_val x⟩,?_⟩
  simp [ZMod.inv_eq_of_mul_eq_one m x y hi,hi]

def table (m : ℕ) [NeZero m] : ℕ → Table
  | 0 => tabulate m fun h v => decide (h=1 ∧ v=0)
  | r+1 =>
    let prev := table m r
    let choices := moves m
    tabulate m fun h v => choices.any fun d => read prev (d.1*h) (v-d.2)

theorem table_sound {n : ℕ} {h v : ZMod m} (hr : Reach n h v) :
    read (table m n) h v = true := by
  induction hr with
  | nil => simp [table,read_tab]
  | @cons r h v x y hi _ ih =>
    rw [table]
    simp only [read_tab, List.any_eq_true]
    refine ⟨(y,valF x y),moves_mem x y hi,?_⟩
    simpa only [← mul_assoc, mul_comm y x, hi, one_mul, add_sub_cancel_left] using ih

def hit (m r H v : ℕ) [NeZero m] : ℕ → Bool :=
  let a := table m r
  fun j => read a (H : ZMod m) (48*(v : ZMod m) - 96*(j : ZMod m))

theorem hit_reduce {M r H v j : ℕ} [NeZero M] (div : m ∣ M)
    (hr : Reach r (H : ZMod M) (48*(v : ZMod M) - 96*(j : ZMod M))) :
    hit m r H v j = true := by
  apply table_sound
  simpa only [map_natCast, map_sub, map_mul, map_ofNat] using
    hr.map (ZMod.castHom div (ZMod m))

end Lower
open Lower

theorem noTen : ¬ Universal 10 0 := by
  intro u
  obtain ⟨j,hj,_,hr⟩ := u 25 (by decide) (by decide) 1 10 isUnit_one
  have h : hit 25 10 1 10 j = true := table_sound hr
  have eq : j = 0 := by omega
  rw [eq] at h
  have contra : hit 25 10 1 10 0 = false := by native_decide
  exact Bool.noConfusion (h.symm.trans contra)

theorem noSeven : ¬ Universal 7 2 := by
  intro u
  have hu : IsUnit (52 : ZMod 175) := by
    exact IsUnit.of_mul_eq_one _ (by decide : (52 : ZMod 175) *  (138 : ZMod 175) = 1)
  obtain ⟨j,hj,_,hr⟩ := u 175 (by decide) (by decide) 52 36 hu
  have a : hit 25 7 52 36 j = true := hit_reduce (M:=175) (by decide) hr
  have b : hit 7 7 52 36 j = true := hit_reduce (M:=175) (by decide) hr
  have contra : ((List.range 3).any fun i => hit 25 7 52 36 i && hit 7 7 52 36 i) = false := by
    native_decide
  have found : ((List.range 3).any fun i => hit 25 7 52 36 i && hit 7 7 52 36 i) = true :=
    List.any_eq_true.mpr ⟨j,List.mem_range.mpr (by omega),by simp [a,b]⟩
  exact Bool.noConfusion (found.symm.trans contra)

theorem noSix : ¬ Universal 6 6 := by
  intro u
  obtain ⟨j,hj,_,hr⟩ := u 29575 (by decide) (by decide) 1 14551 isUnit_one
  have a : hit 25 6 1 14551 j = true := hit_reduce (M:=29575) (by decide) hr
  have b : hit 7 6 1 14551 j = true := hit_reduce (M:=29575) (by decide) hr
  have d : hit 169 6 1 14551 j = true := hit_reduce (M:=29575) (by decide) hr
  let ok := fun i => hit 25 6 1 14551 i && hit 7 6 1 14551 i && hit 169 6 1 14551 i
  have contra : (List.range 7).any ok = false := by
    unfold ok
    native_decide
  have found : (List.range 7).any ok = true :=
    List.any_eq_true.mpr ⟨j,List.mem_range.mpr (by omega),by simp [ok,a,b,d]⟩
  exact Bool.noConfusion (found.symm.trans contra)

end Branch
