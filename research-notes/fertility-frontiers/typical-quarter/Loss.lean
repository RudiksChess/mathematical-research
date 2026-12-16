import Quarter.Guard
import Quarter.Layout
import Mathlib.Data.Finset.Card

/-! Necessary conditions on a lost lift in a spare interval.
The indices of both endpoints are inclusive, as in Quarter.Interval. -/
namespace Quarter.Interval
variable (T : Layout)

/-- A positive discrepancy forces a repeated letter immediately before the
interval and a complete tortoise child ending just before its last letter. -/
theorem loss_witness {l r a b : ℕ} (h : T.node l r) (hl : l ≤ a)
    (hab : a ≤ b) (hb : b ≤ r) (hg : Guard T a b)
    (loss : (T.K a b : ℤ) < T.V b - T.V a) :
    0 < a ∧ a < b ∧ T.W (a-1) = T.W b ∧ T.node a (b-1) := by
  by_cases al : a = l
  · subst l
    exact False.elim ((not_lt.mpr (aligned T h hab hb hg.1)) loss)
  have lt : a < b := by
    by_contra! ge
    have : a = b := by omega
    subst a
    omega
  obtain ⟨k,hk,hr,left,right,kind⟩ := T.split h (by omega)
  by_cases bk : b ≤ k
  · exact loss_witness left hl hab bk hg loss
  have ka : k < a := by
    by_contra! ha
    exact no_cross T hg left (by omega) ha (by omega)
  have hkr : k+1 < r := by omega
  by_cases br : b < r
  · exact loss_witness (right hkr) (by omega) hab (by omega) hg loss
  have eq : b = r := by omega
  subst r
  have letter : T.W (a-1) = T.W b :=
    le_antisymm (T.last h (a-1) (by omega) (by omega)) (hg.2 (by omega))
  have hx : k+1 = a := by
    rcases kind with rep | ⟨strict,_⟩
    · by_contra ne
      exact T.cap (show k < a-1 by omega) (show a-1 < b by omega)
        (rep.trans letter.symm) letter
    have := strict (a-1) (by omega) (by omega)
    omega
  exact ⟨by omega, lt, letter, hx ▸ right hkr⟩
termination_by r - l

/-- A spare starts behind a letter at least as large as its maximum.
No strictly lower ending interval starting there can use it for a loss. -/
theorem reset {l r a b c : ℕ} (h : T.node l r) (hl : l ≤ a)
    (hac : a ≤ c) (hcb : c < b) (hb : b ≤ r)
    (hg : Guard T a b) (small : T.W c < T.W b)
    (hm : ∀ i, a ≤ i → i ≤ c → T.W i ≤ T.W c) :
    T.V c - T.V a ≤ (T.K a c : ℤ) := by
  by_contra! loss
  have gc : Guard T a c := ⟨hm,fun ha => small.le.trans (hg.2 ha)⟩
  obtain ⟨ha,_,e,_⟩ := loss_witness T h hl hac (by omega) gc loss
  exact (not_lt.mpr (hg.2 ha)) (e.symm ▸ small : T.W (a-1) < T.W b)

/-- Each loss consumes two distinct positions. No endpoint can serve as
the preceding position of another loss. -/
theorem two_positions {l r : ℕ} (h : T.node l r) (S : Finset (ℕ × ℕ))
    (region : ∀ p ∈ S, l ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ r ∧ Guard T p.1 p.2 ∧
      (T.K p.1 p.2 : ℤ) < T.V p.2 - T.V p.1)
    (sep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.2 < q.1 ∨ q.2 < p.1)
    (slots : Finset ℕ) (cover : ∀ p ∈ S, p.1-1 ∈ slots ∧ p.2 ∈ slots) :
    2 * S.card ≤ slots.card := by
  have witness (p) (hp : p ∈ S) := by
    obtain ⟨l₁,a,b,g,d⟩ := region p hp
    exact loss_witness T h l₁ a b g d
  let f := fun p : ℕ × ℕ => p.1 - 1
  let g := fun p : ℕ × ℕ => p.2
  have hf : Set.InjOn f (↑S) := by
    intro p hp q hq e
    have := witness p hp
    have := witness q hq
    by_contra ne
    have := sep p hp q hq ne
    unfold f at e
    omega
  have hg : Set.InjOn g (↑S) := by
    intro p hp q hq e
    have := witness p hp
    have := witness q hq
    by_contra ne
    have := sep p hp q hq ne
    unfold g at e
    omega
  have dis : Disjoint (S.image f) (S.image g) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hy
    obtain ⟨_,ltp,wp,_⟩ := witness p hp
    obtain ⟨_,ltq,wq,_⟩ := witness q hq
    have e : p.1 - 1 = q.2 := ep.trans eq.symm
    rw [e] at wp
    exact T.cap (show q.1 - 1 < q.2 by omega) (show q.2 < p.2 by omega) wq wp
  have sub : S.image f ∪ S.image g ⊆ slots := by
    intro x hx
    rcases Finset.mem_union.mp hx with a|b
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp a
      exact (cover p hp).1
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp b
      exact (cover p hp).2
  have le := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn hf,
      Finset.card_image_of_injOn hg] at le
  omega

end Quarter.Interval

#print axioms Quarter.Interval.loss_witness
#print axioms Quarter.Interval.reset
#print axioms Quarter.Interval.two_positions

namespace Quarter.Upper
open Fertility Joint Interval Tortoise

/-- Apply the interval result to a protected spare in an actual word. -/
theorem actual_loss {w v : Word} {L : List (ℕ × ℕ)} {i : ℕ}
    (bd : Bounded 2 w) (tr : Trace w L) (rd : Reads (letters w) i v)
    (pr : Protected (letters w) i v) (sp : Spare v) (hs : i+v.length ≤ w.length)
    (loss : (inside L i (i+v.length-1) : ℤ) < bal v) :
    0 < i ∧ i < i+v.length-1 ∧ letters w (i-1) = letters w (i+v.length-1) ∧
      Node (letters w) L i (i+v.length-1-1) := by
  have hlen := List.length_pos_iff.mpr sp.ne
  have nw : w ≠ [] := by intro he; rw [he, List.length_nil] at hs; omega
  have g := spare_guard rd pr sp (layout tr bd) rfl
  apply loss_witness (layout tr bd) (root_node tr nw) (Nat.zero_le i) (by omega)
    (by omega) g
  change (inside L i (i+v.length-1) : ℤ) <
    levels (letters w) (i+v.length-1) - levels (letters w) i
  rwa [level_diff rd sp.ne]

end Quarter.Upper

namespace Typical.Packing

/-- In the initial list, t pairs use existing unique starters and n-t
require a binary join. A positive number of extra joins needs two blocks. -/
def Feasible (d r c b n : ℕ) : Prop :=
  n ≤ c ∧ ∃ t : ℕ, t ≤ n ∧ t + n ≤ r ∧ n - t ≤ b ∧
    (t < n → 2 ≤ d - n + t)

def optimum (d r c b : ℕ) : ℕ :=
  let n := min c ((r+b)/2)
  if 0 < n ∧ d-n = 1 ∧ r = n then n-1 else n

/-- The closed formula is the maximum over the starter constraints. -/
theorem packing_max {d r c b : ℕ} (cr : c ≤ r) (rd : r ≤ d) (bd : b < d) :
    Feasible d r c b (optimum d r c b) ∧
    ∀ n, Feasible d r c b n → n ≤ optimum d r c b := by
  unfold optimum Feasible
  dsimp only
  split <;> constructor
  · refine ⟨by omega, min (min c ((r+b)/2)-1) (r-(min c ((r+b)/2)-1)), ?_⟩
    omega
  · rintro n ⟨_,t,_,_,_,_⟩
    omega
  · refine ⟨by omega, min (min c ((r+b)/2)) (r-min c ((r+b)/2)), ?_⟩
    omega
  · rintro n ⟨_,t,_,_,_,_⟩
    omega

/-- Replacing two double leaves by three singletons preserves the
padding and cannot reduce the feasible number of matches. -/
theorem more_singles {d r c b n : ℕ} (h : Feasible d r c b n) :
    Feasible (d+1) (r+3) c (b+1) n := by
  obtain ⟨hc,t,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨hc,t,h₁,by omega,by omega,by omega⟩

end Typical.Packing

#print axioms Quarter.Upper.actual_loss
#print axioms Typical.Packing.packing_max
#print axioms Typical.Packing.more_singles
