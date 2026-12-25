import Std

/-!
# Optimization of the retained gap list on two infinite sequences

The list test is parameterized by a predicate on pairs (p,t) and a cost
function Ω. Only the availability of (3,0) and Ω(3)=1 are needed. The
combinatorial test for retention and the connection of its optimum with the
growth exponent are separate mathematical arguments.

Rudik Rompich's mathematical research project. Proof developed with OpenAI Codex.
-/

namespace GapBudget

abbrev Gap := Nat × Nat

def product : List Gap → Nat
  | [] => 1
  | g::gs => g.1 * product gs

def cost (Ω : Nat → Nat) : List Gap → Nat
  | [] => 0
  | g::gs => (Ω g.1 + g.2 - 1) + cost Ω gs

def Feasible (R : Gap → Prop) (Ω : Nat → Nat) (h : Nat) (gs : List Gap) : Prop :=
  (∀ g ∈ gs, 3 ≤ g.1 ∧ R g) ∧ product gs ∣ h ∧ cost Ω gs ≤ Ω h - 2

def Optimum (R : Gap → Prop) (Ω : Nat → Nat) (h r : Nat) : Prop :=
  (∃ gs, Feasible R Ω h gs ∧ gs.length = r) ∧
    ∀ gs, Feasible R Ω h gs → gs.length ≤ r

theorem product_bound (gs : List Gap) (h : ∀ g ∈ gs, 3 ≤ g.1) :
    3^gs.length ≤ product gs := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    rw [List.length_cons, product, Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (h g (List.mem_cons_self ..))
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem upper {R : Gap → Prop} {Ω : Nat → Nat} {h r : Nat}
    (hh : 0 < h) (hs : h < 3^(r+1)) (gs : List Gap) (hf : Feasible R Ω h gs) :
    gs.length ≤ r := by
  have hb := product_bound gs (fun a ha => (hf.1 a ha).1)
  have hd := Nat.le_of_dvd hh hf.2.1
  apply Nat.le_of_not_lt
  intro hlt
  have he := Nat.pow_le_pow_right (n:=3) (by decide) (Nat.succ_le_of_lt hlt)
  omega

theorem copies (Ω : Nat → Nat) (hΩ : Ω 3=1) (r : Nat) :
    product (List.replicate r (3,0)) = 3^r ∧ cost Ω (List.replicate r (3,0)) = 0 := by
  induction r with
  | zero => exact ⟨rfl,rfl⟩
  | succ r ih =>
    rw [List.replicate_succ, product, cost, ih.1, ih.2, Nat.pow_succ]
    simp [hΩ,Nat.mul_comm]

theorem optimal {R : Gap → Prop} {Ω : Nat → Nat} (hR : R (3,0)) (hΩ : Ω 3=1)
    (h r : Nat) (hh : 0 < h) (hd : 3^r ∣ h) (hs : h < 3^(r+1)) :
    Optimum R Ω h r := by
  refine ⟨⟨List.replicate r (3,0), ?_, List.length_replicate ..⟩, upper hh hs⟩
  obtain ⟨hp,hc⟩ := copies Ω hΩ r
  refine ⟨?_,by rwa [hp],by rw [hc]; exact Nat.zero_le _⟩
  intro g hg
  have he : g=(3,0) := (List.mem_replicate.mp hg).2
  subst g
  exact ⟨by decide,hR⟩

theorem powers {R : Gap → Prop} {Ω : Nat → Nat} (hR : R (3,0)) (hΩ : Ω 3=1)
    (r : Nat) : Optimum R Ω (3^r) r ∧ Optimum R Ω (2*3^r) r := by
  have hp : 0 < 3^r := Nat.pow_pos (by decide)
  constructor
  · exact optimal hR hΩ _ _ hp (Nat.dvd_refl _) (by rw [Nat.pow_succ]; omega)
  · exact optimal hR hΩ _ _ (by omega) ⟨2,Nat.mul_comm ..⟩ (by rw [Nat.pow_succ]; omega)

theorem parameter_budget (selected remaining Ωsum t : Nat)
    (h : Ωsum+t ≤ Ωsum+remaining-2+selected)
    (hp : 2 ≤ Ωsum+remaining) : t+2 ≤ selected+remaining := by
  omega

end GapBudget

#print axioms GapBudget.powers
#print axioms GapBudget.parameter_budget
