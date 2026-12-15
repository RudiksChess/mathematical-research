import Quarter.Abundance
import Quarter.Truncate
import Quarter.Localize
import Joint.Reduction

/-! Both prime-row limsups from a single prime distribution input.
-/
noncomputable section
namespace Quarter
open Filter Real Fertility Joint Upper.Tree

/-- Geometric certificate, only on nontrivial tortoise counts.
A certificate records the stopped tree and a list of lift lengths with
their depth classes. See Upper.Tree.Located for the exact inequalities. -/
def Extraction : Prop :=
  ∀ᶠ p in primes, ∀ w : Word, w ≠ [] → Uniform 2 w →
    Fertility.score Mode.hare w = p → 1 < Fertility.score Mode.tortoise w →
    Located p (Fertility.score Mode.tortoise w)

theorem upper_of_extraction (h : Extraction) : UpperTarget := by
  intro a ha
  have prime : ∀ᶠ p in primes, Nat.Prime p := by
    exact eventually_inf_principal.mpr (Eventually.of_forall fun _ hp => hp)
  unfold Extraction at h
  filter_upwards [h, prime, prime_logs.eventually (located_limit a ha)] with p hex hp hl z hz
  by_cases small : z ≤ 1
  · obtain e|e : z = 0 ∨ z = 1 := by omega
    all_goals simp [e]; linarith
  obtain ⟨w,hn,hu,hh,ht⟩ := hz
  have he := (as_function Mode.hare w).unique hh
  have te := (as_function Mode.tortoise w).unique ht
  have cert := hex w hn hu he (by omega)
  rw [te] at cert
  exact hl p z hp rfl cert

open Interval

theorem extraction : Extraction := by
  have prime : ∀ᶠ p in primes, Nat.Prime p := by
    exact eventually_inf_principal.mpr (Eventually.of_forall fun _ hp => hp)
  have lim := (isLittleO_log_rpow_atTop (r:=(5/6:ℝ)) (by norm_num)).tendsto_div_nhds_zero
  unfold Extraction
  filter_upwards [prime,prime_logs.eventually (eventually_ge_atTop 8),
    prime_logs.eventually (lim.eventually_lt_const (show (0:ℝ) < 1 by norm_num))]
    with p hp hlog hsm w hw hu he hz
  have bd : Bounded 2 w := by intro x; have := hu x; omega
  have ha := Upper.extract w bd (he.symm ▸ hp.pos) hw
  obtain ⟨L,tr⟩ := Tortoise.exists_trace bd (by omega : 0 < Fertility.score Mode.tortoise w)
  obtain ⟨i,v,rd,hsize,pr,sp,eq,hd,hall⟩ := Upper.localize bd ha hu (he.symm ▸ hp) tr
  let t := log (p:ℝ)
  let s := ⌊t^(1/6:ℝ)⌋₊
  let C : Upper.Context :=
    ⟨layout tr bd,L,w.length-1,root_node tr hw,rfl,rfl,p,hp.pos,s⟩
  have hpl : C.Place i v := ⟨rd,pr,hsize.trans (by change w.length ≤ w.length-1+1; omega)⟩
  have ht : 8 ≤ t := hlog
  have ht₀ : 0 < t := by linarith
  change log t / t^(5/6:ℝ) < 1 at hsm
  have hl : log t ≤ t^(5/6:ℝ) := by
    simpa using ((div_lt_iff₀ (by positivity)).mp hsm).le
  have hZ : 0 < C.Z := threshold_pos p s
  have hb : log C.Z ≤ 5 * (log p)^(5/6:ℝ) := threshold_bound ht rfl hl
  have hr : L.length ≤ raw L i v.length := by
    rwa [raw_eq _ _ (List.length_pos_iff.mpr sp.ne)]
  have hn := Upper.trace_length ha tr
  rw [he] at hn
  by_cases big : C.Z < v.length
  · obtain ⟨tree,et,htr,mark,hbig⟩ := Upper.Context.truncate hpl sp
    obtain ⟨m,c,rfl⟩ := hbig big
    have e : (Upper.Tree.spare m c).series 0 = p := by
      rw [et,Upper.f_zero,eq,he]
    have pos (x : ℕ × ℕ) (hx : x ∈ L) : 0 < x.2 :=
      lt_of_lt_of_le (by decide : 0 < 2) (tr.bounds hx).1
    exact mark.located pos hr hd hZ hb (Nat.floor_le (by positivity)) e htr tr.product hn
  exact small_located hr (le_of_not_gt big) hZ hb tr.product hn

/-- Unconditional upper estimate for actual rows. -/
theorem prime_upper : RowBounds := from_target (upper_of_extraction extraction)

theorem sharp (ap : Placement.HasPrime) : Sharp :=
  sharp_of_bounds prime_upper (many_entries ap)

theorem sharp_dgm (ap : Placement.DGM) : Sharp :=
  sharp (Placement.hasPrime_of_dgm ap)

theorem sharp_uniform (ap : Placement.UniformShortIntervalSharp) : Sharp :=
  sharp (Placement.hasPrime_of_uniform ap)

end Quarter
