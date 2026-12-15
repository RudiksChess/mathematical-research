import Joint.Reduction

/- A separated maximum cannot occur in a shortest prime middle block.
   Built against joint-fertility at 978bf0b. -/
namespace Joint
open Fertility Mode List
local notation "H" => score hare
local notation "T" => score tortoise

theorem prime_descent {p m : Nat} {u v : Word}
    (hp : 2 ≤ p) (prime : ∀ a b : Nat, a*b = p → a = 1 ∨ b = 1)
    (bd : Bounded 2 (u ++ [m] ++ v ++ [m]))
    (lu : Below u m) (lv : Below v m) (ne : v ≠ [])
    (hh : D H (u ++ [m] ++ v ++ [m]) = p)
    (ht : T (u ++ [m] ++ v ++ [m]) = p) :
    Bounded 2 v ∧ D H v = p ∧ T v = p ∧
      v.length < (u ++ [m] ++ v ++ [m]).length := by
  have bu : Bounded 2 u := by
    intro x
    have e := bd x
    simp only [count_append] at e
    omega
  have bv : Bounded 2 v := by
    intro x
    have e := bd x
    simp only [count_append] at e
    omega
  rw [hare_cut lu lv ne] at hh
  rw [tortoise_gap lu lv] at ht
  have bc : Bounded 2 [] := by intro x; simp
  have eh : D H u * D H v * H [] = p := by rw [empty,Nat.mul_one,hh]
  have et : D T u * T v * T [] = p := by rw [empty,Nat.mul_one,ht]
  obtain ⟨hv,tv⟩ := prime_middle hp prime bu bv bc lu lv ne eh et
  exact ⟨bv,hv,tv,by simp only [length_append, length_cons, length_nil]; omega⟩
#print axioms prime_descent
end Joint
