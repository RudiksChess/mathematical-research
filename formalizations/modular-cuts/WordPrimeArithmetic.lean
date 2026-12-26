import WordPrimeShape
import GapSchedule

/-! The hare order and leading coefficient through every local operation. -/
namespace WordPrime
open GapSearch WordUpper WordOrders

variable {v t u y z x a b : Nat} {U A B : Word}

theorem first_unique {m : Nat} (h : First m U u) (g : First m U v) : u = v := by
  have := h.1
  have := g.1
  rcases Nat.lt_trichotomy u v with e|e|e
  · have := g.2 u e
    omega
  · exact e
  · have := h.2 v e
    omega

theorem constant (hlo : 1 ≤ a) (hi : a ≤ 3)
    (ho : First 3 ([] ++ List.replicate a x) v) : v=0 := by
  apply first_unique ho
  refine ⟨?_,by intro j hj; omega⟩
  rw [cuts,WordPositive.positive_fertility]
  refine ⟨List.replicate a x,?_⟩
  rcases (show a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl <;>
    simp [List.replicate_succ,drain,feed]

/-- Every fresh lift with a nonempty child gains at least one unit,
either from order reduction or from a new nontrivial leading factor. -/
theorem lift_gain (hu : Below x U) (hn : U ≠ []) (hc : Bounded U)
    (hlo : 1 ≤ a) (hi : a ≤ 3) (hv : First 3 U v)
    (hg : v ≤ Ω (cuts 3 U v) + t)
    (hp : First 3 (U ++ List.replicate a x) u) :
    u+1 ≤ Ω (cuts 3 (U ++ List.replicate a x) u) + t := by
  by_cases ha : a ≤ v
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ha
    rw [Nat.add_comm] at hd
    subst v
    obtain ⟨ho,he⟩ := fresh_order hu hn hi hv
    rw [first_unique hp ho,he]
    omega
  · obtain ⟨ho,hl,_⟩ := fresh_short hu hn hc hi hv (by omega)
    rw [first_unique hp ho,cuts]
    have := GapSchedule.factors.pos _ (show 2 ≤ fertility 3 (U ++ List.replicate a x) by omega)
    omega

theorem starts (hn : B ≠ []) (hl : Below x B) (b : Nat) :
    StartsLow x (B ++ List.replicate b x) := by
  cases B with
  | nil => contradiction
  | cons a B =>
    refine ⟨a,B++List.replicate b x,rfl,hl a (by simp),?_⟩
    intro k hk
    rcases List.mem_append.mp hk with h|h
    · exact (hl k h).le
    · exact (List.mem_replicate.mp h).2.le

/-- The no-return case b=0 uses the forced cut in both channels.
Positive b takes the extra unit needed at the separated cut from the lift. -/
theorem gap_balance {s r : Nat} (ha : ∀ a ∈ A, a ≤ x) (hb : B ≠ []) (hl : Below x B)
    (hi : b ≤ 2) (hc : (A++[x]++(B++List.replicate b x)).count x ≤ 3)
    (hB : Bounded B)
    (ht : First 1 (A++[x]) t) (hs : First 1 B s)
    (hy : First 3 (A++[x]) y) (hz : First 3 B z)
    (hY : y ≤ Ω (cuts 3 (A++[x]) y)+t) (hZ : z ≤ Ω (cuts 3 B z)+s)
    (hr : First 1 (A++[x]++(B++List.replicate b x)) r)
    (hv : First 3 (A++[x]++(B++List.replicate b x)) v)
    (hsplit : 1 ≤ b → t+s ≤ r) :
    v ≤ Ω (cuts 3 (A++[x]++(B++List.replicate b x)) v)+r := by
  by_cases he : b=0
  · subst b
    simp only [List.replicate_zero,List.append_nil] at hr hv ⊢
    have ht' := first_unique hr (WordForced.order ht hs hb hl).1
    obtain ⟨ho,eq⟩ := WordForced.order hy hz hb hl
    rw [first_unique hv ho,eq,GapSchedule.factors.mul _ _ hy.1 hz.1]
    omega
  · have hne := (starts hb hl b).ne
    obtain ⟨j,hj,_⟩ := first_exists 3 _ hne
    have h1 := lift_gain hl hb hB (by omega) (by omega) hz hZ hj
    obtain ⟨ho,eq⟩ := separated_order hy hj ha (starts hb hl b) hc
    rw [first_unique hv ho,eq,GapSchedule.factors.mul _ _ hy.1 hj.1]
    specialize hsplit (by omega)
    omega

end WordPrime
#print axioms WordPrime.constant
#print axioms WordPrime.lift_gain
#print axioms WordPrime.gap_balance
