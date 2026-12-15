import Quarter.Accounting
import Quarter.Localize
import Quarter.Limits

/-! Every prime row, including the small primes. -/
namespace Quarter.Upper
open Joint Fertility List
local notation "H" => score Fertility.Mode.hare

theorem Spare.length {w : Word} (h : Spare w) : w.length < 2*H w := by
  rw [← f_zero w]
  cases h with
  | lift ha lo =>
    rw [one_spare lo (series_norm _)]
    have h := ha.pays.spare_size .single
    simp only [length_append,length_singleton]
    omega
  | lift2 ha lo =>
    rw [two_spare lo (series_norm _)]
    have h := ha.pays.spare_size .doubleOne
    simp only [length_append,length_cons,length_nil]
    omega
  | join2 ha hb sep lo =>
    rw [sep_double sep ha.ne hb.ne lo]
    have h := (ha.pays.mul hb.pays).spare_size .doubleTwo
    simp only [length_append,length_cons,length_nil]
    omega

end Quarter.Upper

namespace Quarter
open Joint Fertility Upper Tortoise
variable {p z : ℕ}

/-- Existence of the entry one for every row index at least two. -/
theorem one_mem_row (hp : 2 ≤ p) : 1 ∈ row p := by
  obtain ⟨w,n,ht,hb,hl,hc⟩ := Joint.block 1 hp
  have hw := realize_middle (v:=w) (n:=n) ⟨hl,hb,hc⟩ ht.ne
  rw [ht.one,ht.two] at hw
  exact hw

private theorem length_product {L : List (ℕ×ℕ)} {m : ℕ} (h : ∀ x ∈ L, x.2 ≤ m) :
    (L.map Prod.snd).prod ≤ m ^ L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- Explicit length-independent bound for every realized tortoise
count in a prime row. Nat.log 2 is the integer base-two logarithm. -/
theorem row_entry_bound (hp : p.Prime) (hz : z ∈ row p) :
    z ≤ (2*p-1) ^ Nat.log 2 p := by
  by_cases h : z = 0
  · simp [h]
  obtain ⟨w,ne,hu,hp',hz'⟩ := hz
  have he := (as_function Fertility.Mode.hare w).unique hp'
  have te := (as_function Fertility.Mode.tortoise w).unique hz'
  have bd : Bounded 2 w := by intro x; have := hu x; omega
  have ha := extract w bd (by rw [he]; exact hp.pos) ne
  obtain ⟨L,tr⟩ := exists_trace bd (by rw [te]; omega)
  obtain ⟨i,v,_,_,_,sp,hv,_,hin⟩ := localize bd ha hu (by rwa [he]) tr
  have hsize := sp.length
  rw [hv, he] at hsize
  rw [← Tree.raw_eq _ _ (List.length_pos_iff.mpr sp.ne)] at hin
  have hl := Tree.all_short hin
  have hb := ha.balance
  rw [tr.balance,Int.toNat_natCast,he] at hb
  rw [← te]
  apply tr.product.trans
  apply (length_product (m:=2*p-1) (fun x hx => (hl x hx).trans (by omega))).trans
  exact Nat.pow_le_pow_right (by have := hp.two_le; omega)
    (Nat.le_log_of_pow_le (by decide) hb)

/-- Finiteness and existence of the maximum are independent of any
asymptotic number-theoretic input. -/
theorem row_finite (hp : p.Prime) : (row p).Finite :=
  (Set.finite_Iic ((2*p-1)^Nat.log 2 p)).subset (fun _ hz => row_entry_bound hp hz)

theorem height_mem_row (hp : p.Prime) : height p ∈ row p :=
  Set.Nonempty.csSup_mem ⟨1,one_mem_row hp.two_le⟩ (row_finite hp)

theorem height_bounds (hp : p.Prime) :
    1 ≤ height p ∧ height p ≤ (2*p-1)^Nat.log 2 p :=
  ⟨le_csSup (row_finite hp).bddAbove (one_mem_row hp.two_le),
    row_entry_bound hp (height_mem_row hp)⟩

theorem width_bound (hp : p.Prime) : width p ≤ height p + 1 := by
  have hh : row p ⊆ (↑(Finset.Iic (height p)) : Set ℕ) :=
    fun _ hz => Finset.mem_Iic.mpr (le_csSup (row_finite hp).bddAbove hz)
  simpa only [width,Set.ncard_coe_finset,Nat.card_Iic] using Set.ncard_le_ncard hh

end Quarter
