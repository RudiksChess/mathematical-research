import WordLowerStretch

/-! Remaining lower identities after the single join, single lift,
passive blocks, modification, and both padding operations. -/
namespace WordLower
open GapSearch GapBudget

structure Reduced : Prop where
  raw_block : ∀ {g : Gap} (b : Witness g) (i i' : ℕ),
    Stage (raw b.B i) (raw b.B i') g.2 0 1 g.1 (beta b.B*(2*i+3)) ∧
    cuts 2 (raw b.B i).w 1 = beta b.B*(2*i+3)*(i+1) + gamma b.B
  double_step : ∀ {a a' : Packed} {u h m : ℕ},
    Stage a a' 0 (u+1) 1 h m →
    Stage (join a (leaf false) 2 two) (join a' (leaf false) 2 two) 0 u 1 h m
  terminal : ∀ {a : Packed} {h m : ℕ}, (labels a 2).length % 2 = 1 →
    let v := (wrap (wrap a)).w
    Starts 1 v 0 1 → Starts 2 v 1 m → Starts 3 v 2 h →
    fertility 1 (completion a) = 1 ∧ fertility 2 (completion a) = m ∧
      fertility 3 (completion a) = h
  terminal_records : ∀ {a b : Packed},
    (labels a 2).length % 2 = 1 → (labels b 2).length % 2 = 1 →
    let v := (wrap (wrap a)).w
    let w := (wrap (wrap b)).w
    cuts 3 v 0 = 0 → cuts 3 v 1 = 0 → Aligned v w →
    Aligned (completion a) (completion b)

theorem Reduced.toLocal (h : Reduced) : Local where
  raw_block := h.raw_block
  modify := WordLower.modify
  passive_block := WordLower.passive_block
  combine_step := WordLower.combine_step
  lift_step := WordLower.lift_step
  double_step := h.double_step
  pad_left := WordLower.pad_left
  pad_right := WordLower.pad_right
  terminal := h.terminal
  terminal_records := h.terminal_records

end WordLower
#print axioms WordLower.Reduced.toLocal
