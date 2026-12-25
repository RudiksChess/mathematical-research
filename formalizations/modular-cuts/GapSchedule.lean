import GapSearch
import EndpointUpper

/-! Connect the finite optimization with the upper trace and the exact
number of single and double operations in the lower construction. -/
namespace GapSchedule
open GapBudget GapSearch EndpointUpper

theorem factors : Factors Ω where
  one := by simp [Ω]
  mul x y hx hy := by
    have e := (Nat.perm_primeFactorsList_mul hx.ne' hy.ne').length_eq
    simpa [Ω] using e
  pos x hx := by
    unfold Ω
    by_contra! e
    have h := Nat.prod_primeFactorsList (n:=x) (by omega)
    rw [List.length_eq_zero_iff.mp (by omega : x.primeFactorsList.length = 0)] at h
    simp at h
    omega

def singles (gs : List Gap) := (gs.map Prod.snd).sum

theorem balance {gs : List Gap} (hp : ∀ g ∈ gs, 3 ≤ g.1) :
    cost Ω gs + gs.length = Ω (product gs) + singles gs := by
  induction gs with
  | nil => simp [cost,product,singles,factors.one]
  | cons g gs ih =>
    have hg := hp g (by simp)
    have ht := fun a ha => hp a (List.mem_cons_of_mem _ ha)
    have h := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 3)) (product_bound gs ht)
    have e := factors.pos g.1 (by omega)
    have eq : singles (g :: gs) = g.2 + singles gs := by simp [singles]
    rw [cost,product,List.length_cons,eq,factors.mul _ _ (by omega) h]
    specialize ih ht
    omega

/-- Exactly enough operations to reach orders (0,2,2-δ).
The last inequality ensures positivity of the middle order throughout. -/
theorem schedule {h : Nat} (hh : 0 < h) (hc : 2 ≤ Ω h) :
    ∃ gs : List Gap, Feasible Retained Ω h gs ∧ gs.length = optimum h ∧
      let q := Ω (h / product gs)
      let l := gs.length + q
      ∃ doubles : Nat, singles gs + doubles + 2 = l ∧
        ∀ δ : Nat, δ ≤ 1 → l - δ - singles gs - doubles = 2 - δ ∧
          singles gs + doubles < l - δ := by
  obtain ⟨gs,hf,he⟩ := (optimum_spec hh).1
  refine ⟨gs,hf,he,?_⟩
  have prod := Nat.mul_div_cancel' hf.2.1
  have hp : 0 < product gs := Nat.pos_of_dvd_of_pos hf.2.1 hh
  have hq : 0 < h / product gs := Nat.div_pos (Nat.le_of_dvd hh hf.2.1) hp
  have e := factors.mul _ _ hp hq
  rw [prod] at e
  have b := balance (gs:=gs) fun a ha => (hf.1 a ha).1
  have u := hf.2.2
  dsimp
  exact ⟨gs.length + Ω (h / product gs) - singles gs - 2,by omega,by intro δ hδ; omega⟩

theorem one_gap {h : Nat} (hh : 0 < h) :
    0 < optimum h ↔ ∃ g : Gap, 3 ≤ g.1 ∧ Retained g ∧ g.1 ∣ h ∧
      Ω g.1 + g.2 - 1 ≤ Ω h - 2 := by
  constructor
  · intro ho
    obtain ⟨gs,hf,he⟩ := (optimum_spec hh).1
    cases gs with
    | nil => simp at he; omega
    | cons g gs =>
      have hg := hf.1 g (by simp)
      have hu := hf.2.2
      rw [cost] at hu
      exact ⟨g,hg.1,hg.2,dvd_trans (dvd_of_entry (List.mem_cons_self ..)) hf.2.1,by omega⟩
  · rintro ⟨g,hg,hr,hd,hu⟩
    have hf : Feasible Retained Ω h [g] := by simp [Feasible,product,cost,hg,hr,hd,hu]
    exact (optimum_spec hh).2 [g] hf

variable {n L h M : Nat} {gs : List Gap} {x : W}

theorem prime_exclusion (hp : Nat.Prime h) (tr : Trace Retained n L h 1 3 gs x) : False := by
  have h2 := (feasible factors tr).1
  rw [Ω,Nat.primeFactorsList_prime hp] at h2
  simp at h2

theorem upper_cases (hh : 0 < h) (hn : 0 < n) (hL : 0 < L)
    (tr : Trace Retained n L h 1 3 gs x) (slot : Terminal n M x) :
    (optimum h = 0 → factor L Ω h < n → M = 0) ∧
    (0 < optimum h → M ≤ factor L Ω h * n^(2*optimum h-1)) := by
  have o := optimum_spec hh
  constructor
  · intro e
    rw [e] at o
    exact zero_case factors hn hL tr slot o
  · exact positive_case factors hn hL tr slot o

end GapSchedule
#print axioms GapSchedule.schedule
#print axioms GapSchedule.one_gap
#print axioms GapSchedule.prime_exclusion
#print axioms GapSchedule.upper_cases
