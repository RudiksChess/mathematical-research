import Quarter.Envelope
import Joint

noncomputable section
open Filter Real Topology
namespace Quarter

def row (p : ℕ) := {z : ℕ | Joint.Realizes p z}
def height (p : ℕ) := sSup (row p)
def width (p : ℕ) := (row p).ncard
def ratio (f : ℕ → ℕ) (p : ℕ) := log (f p : ℝ) / scale (log p)
def primes : Filter ℕ := atTop ⊓ 𝓟 {p : ℕ | p.Prime}

instance : primes.NeBot := by
  have h : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  exact frequently_iff_neBot.mp h

theorem prime_logs : Tendsto (fun p : ℕ => log p) primes atTop :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).mono_left inf_le_left

/-- Uniform in the target. No finiteness or bound on the row is assumed separately. -/
def UpperEstimate : Prop :=
  ∃ C : ℝ, ∀ᶠ p in primes, ∀ z ∈ row p, ∃ j : ℕ,
    log z ≤ objective (log p) j + C * (log p) ^ (11/6:ℝ)

/-- A weaker consequence of the paper's simultaneous lower estimate suffices. -/
def ManyEntries : Prop := ∀ a : ℝ, a < 1/4 →
  ∃ᶠ p in primes, ∃ s : Finset ℕ, (↑s : Set ℕ) ⊆ row p ∧
    a ≤ log s.card / scale (log p)

theorem error_limit (C : ℝ) :
    Tendsto (fun t : ℝ => C * t ^ (11/6:ℝ) / scale t) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (r:=1/6) (by norm_num)).tendsto_div_nhds_zero).const_mul C
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  have hp : 0 < t := by linarith
  have hl := log_pos ht
  have he : t ^ (11/6:ℝ) = t^2 / t^(1/6:ℝ) := by
    rw [show (11/6:ℝ) = 2 - 1/6 by norm_num, rpow_sub hp, rpow_two]
  unfold scale
  rw [he]
  field_simp

theorem constant_limit (C : ℝ) :
    Tendsto (fun t : ℝ => C / scale t) atTop (𝓝 0) := by
  have h := (log_small.div_atTop tendsto_id).const_mul C
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  have hp : 0 < t := by linarith
  have hl := log_pos ht
  simp only [id,scale]
  field_simp

theorem row_bound {p : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ z ∈ row p, log z ≤ b) :
    (row p).Finite ∧ log (height p) ≤ b ∧ log (width p) ≤ log (height p) + log 2 := by
  have sub : row p ⊆ Set.Iic ⌈exp b⌉₊ := by
    intro z hz
    change z ≤ _
    by_cases h0 : z = 0
    · simp [h0]
    have ht := exp_le_exp.mpr (h z hz)
    rw [exp_log (by positivity)] at ht
    exact_mod_cast ht.trans (Nat.le_ceil _)
  have hf := (Set.finite_Iic _).subset sub
  refine ⟨hf, ?_, ?_⟩
  · rcases (row p).eq_empty_or_nonempty with he|hne
    · simpa [height,he] using hb
    exact h _ (Nat.sSup_mem hne hf.bddAbove)
  · have sub' : row p ⊆ (↑(Finset.Iic (height p)) : Set ℕ) := by
      intro z hz
      exact Finset.mem_Iic.mpr (le_csSup hf.bddAbove hz)
    have hw : width p ≤ height p + 1 := by
      simpa only [width,Set.ncard_coe_finset,Nat.card_Iic] using Set.ncard_le_ncard sub'
    by_cases h₁ : width p = 0
    · simp only [h₁,Nat.cast_zero,log_zero]
      exact add_nonneg (log_natCast_nonneg _) (log_nonneg (by norm_num))
    by_cases h₂ : height p = 0
    · have hw' : width p = 1 := by omega
      simp [hw',h₂,log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
    have hw' : (width p : ℝ) ≤ height p * 2 := by
      exact_mod_cast (show width p ≤ height p * 2 by omega)
    rw [← log_mul (by positivity) (by norm_num)]
    exact log_le_log (by positivity) hw'

theorem uniform_upper (h : UpperEstimate) :
    ∀ a : ℝ, 1/4 < a → ∀ᶠ p in primes, (row p).Finite ∧
      ratio height p ≤ a ∧ ratio width p ≤ a := by
  obtain ⟨C,hC⟩ := h
  intro a ha
  have hlim := cap_limit.add (error_limit C)
  rw [add_zero] at hlim
  have hlim' := hlim.add (constant_limit (log 2))
  rw [add_zero] at hlim'
  filter_upwards [hC, prime_logs.eventually score_upper,
    prime_logs.eventually (eventually_gt_atTop 1),
    prime_logs.eventually (hlim.eventually_const_lt (show (0:ℝ)<1/4 by norm_num)),
    prime_logs.eventually (hlim'.eventually_lt_const ha)] with p hp hu ht hpos ha'
  let t := log (p:ℝ)
  let b := cap t + C * t ^ (11/6:ℝ) / scale t
  change 0 < b at hpos
  change b + log 2 / scale t < a at ha'
  have hs : 0 < scale t := scale_pos ht
  have hrow : ∀ z ∈ row p, log z ≤ b * scale t := by
    intro z hz
    obtain ⟨j,hj⟩ := hp _ hz
    rw [← div_le_iff₀ hs]
    apply (div_le_div_of_nonneg_right hj hs.le).trans
    rw [add_div]
    exact add_le_add (hu j) le_rfl
  obtain ⟨hf,hm,hw⟩ := row_bound (mul_pos hpos hs).le hrow
  have hmm := (div_le_iff₀ hs).mpr hm
  have hl : 0 ≤ log 2 / scale t := div_nonneg (log_nonneg (by norm_num)) hs.le
  refine ⟨hf, hmm.trans ((le_add_of_nonneg_right hl).trans ha'.le), ?_⟩
  refine (div_le_div_of_nonneg_right hw hs.le).trans ?_
  rw [add_div]
  exact (add_le_add hmm le_rfl).trans ha'.le


def UpperTarget : Prop := ∀ a : ℝ, 1/4 < a →
  ∀ᶠ p in primes, ∀ z ∈ row p, log z / scale (log p) ≤ a

def RowBounds : Prop := ∀ a : ℝ, 1/4 < a →
  ∀ᶠ p in primes, (row p).Finite ∧ ratio height p ≤ a ∧ ratio width p ≤ a

theorem from_target (h : UpperTarget) : RowBounds := by
  intro a ha
  obtain ⟨b,hb,hba⟩ := exists_between ha
  filter_upwards [h b hb, prime_logs.eventually (eventually_gt_atTop 1),
    prime_logs.eventually ((constant_limit (log 2)).eventually_lt_const
      (sub_pos.mpr hba))] with p hp ht he
  have hs := scale_pos ht
  have hpos : 0 < b := by linarith
  obtain ⟨hf,hm,hw⟩ := row_bound (p:=p) (mul_pos hpos hs).le
    (fun z hz => (div_le_iff₀ hs).mp (hp z hz))
  have hmm := (div_le_iff₀ hs).mpr hm
  refine ⟨hf,hmm.trans hba.le, (div_le_div_of_nonneg_right hw hs.le).trans ?_⟩
  rw [add_div]
  exact (add_le_add hmm he.le).trans (by linarith)

private theorem limsup_of_bounds {u : ℕ → ℝ}
    (hu : ∀ a : ℝ, 1/4 < a → ∀ᶠ p in primes, u p ≤ a)
    (hl : ∀ a : ℝ, a < 1/4 → ∃ᶠ p in primes, a ≤ u p) :
    limsup u primes = 1/4 := by
  have h₁ := isBoundedUnder_of_eventually_le (hu 1 (by norm_num))
  have h₂ : IsCoboundedUnder (· ≤ ·) primes u := by
    refine ⟨0, ?_⟩
    intro x hx
    obtain ⟨p,hp,hpx⟩ := ((hl 0 (by norm_num)).and_eventually (eventually_map.mp hx)).exists
    exact hp.trans hpx
  apply le_antisymm ((limsup_le_iff' h₂ h₁).mpr hu)
  exact le_of_forall_lt_imp_le_of_dense fun a ha =>
    le_limsup_of_frequently_le (hl a ha) h₁

def Sharp : Prop := limsup (ratio height) primes = 1/4 ∧
  limsup (ratio width) primes = 1/4

theorem sharp_of_bounds (hu : RowBounds) (hl : ManyEntries) : Sharp := by
  have joint (a : ℝ) (ha : a < 1/4) :
      ∃ᶠ p in primes, a ≤ ratio height p ∧ a ≤ ratio width p := by
    obtain ⟨b,hab,hb⟩ := exists_between ha
    apply (((hl b hb).and_eventually (hu 1 (by norm_num))).and_eventually
      (prime_logs.eventually ((eventually_gt_atTop (1:ℝ)).and
        ((constant_limit (log 2)).eventually_lt_const (sub_pos.mpr hab))))).mono
    rintro p ⟨⟨⟨s,hsub,hcard⟩,hf,-⟩,ht,he⟩
    have hle : s.card ≤ width p := by
      simpa only [Set.ncard_coe_finset,width] using Set.ncard_le_ncard hsub hf
    have hs := scale_pos ht
    have lw : log s.card ≤ log (width p) := by
      by_cases h : s.card = 0
      · simpa [h] using log_natCast_nonneg (width p)
      exact log_le_log (by positivity) (by exact_mod_cast hle)
    have hbw := hcard.trans (div_le_div_of_nonneg_right lw hs.le)
    have hh : ∀ z ∈ row p, log z ≤ log (height p) := by
      intro z hz
      by_cases h : z = 0
      · simpa [h] using log_natCast_nonneg (height p)
      exact log_le_log (by positivity) (Nat.cast_le.mpr (le_csSup hf.bddAbove hz))
    have h₀ := (row_bound (log_natCast_nonneg _) hh).2.2
    have hz := hbw.trans (div_le_div_of_nonneg_right h₀ hs.le)
    rw [add_div] at hz
    refine ⟨?_,hab.le.trans hbw⟩
    change log 2 / scale (log p) < b - a at he
    unfold ratio
    linarith
  exact ⟨limsup_of_bounds (fun a h => (hu a h).mono fun _ h => h.2.1)
      (fun a h => (joint a h).mono fun _ h => h.1),
    limsup_of_bounds (fun a h => (hu a h).mono fun _ h => h.2.2)
      (fun a h => (joint a h).mono fun _ h => h.2)⟩

theorem sharp_of_estimates (h : UpperEstimate) (l : ManyEntries) : Sharp :=
  sharp_of_bounds (uniform_upper h) l

end Quarter
