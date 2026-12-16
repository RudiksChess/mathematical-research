import Quarter.Choices
import Quarter.Labels
import Quarter.Placement
import Quarter.Limits

noncomputable section
namespace Quarter
open Filter Topology Real Lower

def rate (t : ℝ) :=
  (1 / (2 * (1 + log 10 / log t)) - 7 * (log t / t)) *
    (1/2 - log t / t) / (1 + log 2 / t)^2

theorem rate_limit : Tendsto rate atTop (𝓝 (1/4)) := by
  have one := tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℝ))
  have h := ((one.div ((one.add (tendsto_log_atTop.const_div_atTop (log 10))).const_mul 2)
    (by norm_num)).sub (log_small.const_mul 7)).mul
      ((tendsto_const_nhds (x:=(1/2:ℝ))).sub log_small)
  have g := h.div ((one.add (tendsto_id.const_div_atTop (log 2))).pow 2) (by norm_num)
  unfold rate
  norm_num [Pi.div_def] at g ⊢
  exact g

theorem rate_le {t v w : ℝ} (ht : 32 ≤ t) (hs : log t / t < 1/2)
    (hv : t ≤ v) (hu : v ≤ t + log 2)
    (hw : (↑(⌊t / (2*log (10*t))⌋₊ - 6 : ℕ) : ℝ) * (t/2 - log t) ≤ w) :
    rate t ≤ w / scale v := by
  have tp : 0 < t := by linarith
  have l := log_pos (show 1 < t by linarith)
  have k := log_pos (show 1 < 10*t by linarith)
  have m : 0 ≤ t/2 - log t := by linarith [(div_lt_iff₀ tp).mp hs]
  have h₀ : 0 ≤ w := (mul_nonneg (Nat.cast_nonneg _) m).trans hw
  have h₁ : t / (2*log (10*t)) - 7 ≤ (↑(⌊t / (2*log (10*t))⌋₊ - 6 : ℕ) : ℝ) := by
    let x := t / (2*log (10*t))
    have h : (⌊x⌋₊:ℝ) ≤ (↑(⌊x⌋₊ - 6 : ℕ) : ℝ) + 6 := by
      exact_mod_cast (show ⌊x⌋₊ ≤ ⌊x⌋₊ - 6 + 6 by omega)
    change x - 7 ≤ (↑(⌊x⌋₊ - 6 : ℕ) : ℝ)
    linarith [Nat.lt_floor_add_one x]
  have h₂ : scale v ≤ (t + log 2)^2 / log t :=
    div_le_div₀ (sq_nonneg _) (by nlinarith) l (log_le_log tp hv)
  have hv' := scale_pos (show 1 < v by linarith)
  have h₃ := div_le_div_of_nonneg_left h₀ hv' h₂
  refine le_trans ?_ h₃
  have eq : (1 + log 10 / log t) = log (10*t) / log t := by
    rw [log_mul (by norm_num) tp.ne']
    field_simp
    ring
  have eq' : (1 + log 2 / t) = (t + log 2)/t := by field_simp
  have hp : 0 < t + log 2 := by linarith [log_pos (by norm_num : (1:ℝ) < 2)]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right h₁ m).trans hw) (by positivity))
  unfold rate
  rw [eq,eq']
  exact le_of_eq (by field_simp)

def Supply (f : ℝ → ℝ) : Prop :=
  ∀ᶠ t : ℝ in atTop, ∀ A D : ℕ, 3 ≤ A → (A:ℝ) ≤ √(exp t) / t^6 →
    D.Coprime A → ∃ P : Finset ℕ, f t ≤ (P.card : ℝ) ∧
      ∀ p ∈ P, p.Prime ∧ exp t < (p:ℝ) ∧ (p:ℝ) < 2 * exp t ∧ p ≡ D [MOD A]

private theorem weaken_modulus {t A : ℝ} (ht : 1 ≤ t)
    (h : A ≤ √(exp t) / t^6) : A ≤ √(exp t) / t^4 := by
  have ht0 : 0 < t := by linarith
  exact h.trans (div_le_div_of_nonneg_left (sqrt_nonneg _) (by positivity)
    (pow_le_pow_right₀ ht (by decide)))

theorem supply_dgm (hdgm : Placement.DGM) : Supply (fun t => √(exp t)) := by
  filter_upwards [eventually_ge_atTop (16:ℝ)] with t ht A D hA hA' hc
  exact Placement.place hdgm (X:=exp t)
    (one_le_exp_iff.mpr (by linarith)) (by rw [log_exp]; exact ht) hA
    (by rw [log_exp]; exact weaken_modulus (by linarith) hA') hc

/-- Every prime supplied by the progression theorem supports a large family. -/
theorem abundant {f : ℝ → ℝ} (supply : Supply f) :
    ∀ᶠ t : ℝ in atTop, ∃ P : Finset ℕ, f t ≤ (P.card : ℝ) ∧
      ∀ p ∈ P, p.Prime ∧ exp t < (p:ℝ) ∧ (p:ℝ) < 2 * exp t ∧
        ∃ s : Finset ℕ, (↑s : Set ℕ) ⊆ row p ∧
          rate t ≤ log s.card / scale (log p) := by
  filter_upwards [supply,labels,choices,eventually_ge_atTop (32:ℝ),
    log_small.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with t hsup h₁ h₂ ht hs
  let r := ⌊t / (2 * log (10*t))⌋₊ - 6
  obtain ⟨hr,hrt,a,hi,ha,hA,hA'⟩ := h₁
  obtain ⟨B,hB,hq⟩ := h₂
  have ha' : ∀ i, (a i).Prime ∧ 11 ≤ a i := fun i => ⟨(ha i).1,(ha i).2.1⟩
  obtain ⟨P,hP,hp⟩ := hsup _ _ hA hA' (reduced a hi ha')
  refine ⟨P,hP,?_⟩
  intro p h
  obtain ⟨hprime,hlo,hhi,he⟩ := hp p h
  refine ⟨hprime,hlo,hhi,?_⟩
  haveI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let Y := (p:ℝ) / (8 * (modulus a : ℝ) * (r:ℝ))
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hap : 0 < (modulus a : ℝ) := by exact_mod_cast (by omega : 0 < modulus a)
  have hy : 80*t*exp (t/2) ≤ 2*Y := choices_fit ht hap hrp hrt
    (weaken_modulus (by linarith) hA') hlo
  have hzy : 10*t ≤ Y := by
    nlinarith [one_le_exp_iff.mpr (show 0 ≤ t/2 by linarith)]
  have hsc : 8 * (modulus a : ℝ) * (Fintype.card (Fin r) : ℝ) * Y = p := by
    rw [Fintype.card_fin]
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨s,hsize,hmem⟩ := realized_family a ha' he hsc hzy (fun i => (ha i).2.2) B
    (fun q hq' => ⟨(hq q hq').1,(hq q hq').2.1,(hq q hq').2.2.trans hy⟩)
  refine ⟨s,fun z hz => (hmem z hz).2,?_⟩
  have hlo' := log_lt_log (exp_pos _) hlo
  rw [log_exp] at hlo'
  have hhi' := log_lt_log ((exp_pos _).trans hlo) hhi
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hhi'
  apply rate_le ht hs hlo'.le (by linarith)
  rw [Fintype.card_fin] at hsize
  have hl := log_le_log (exp_pos _) hB
  rw [log_exp] at hl
  exact (mul_le_mul_of_nonneg_left (sub_le_sub hl (log_le_log hrp hrt)) hrp.le).trans
    (log_count (Nat.cast_pos.mp ((exp_pos _).trans_le hB)) hr hsize)

theorem many_entries_of_supply {f : ℝ → ℝ} (sup : Supply f) (hf : ∀ t, 0 < f t) : ManyEntries := by
  intro b hb
  apply frequently_inf_principal.mpr
  apply frequently_atTop.mpr
  intro n
  obtain ⟨t,⟨⟨P,hP,hp⟩,ht⟩,hn⟩ := (((abundant sup).and
    (rate_limit.eventually_const_lt hb)).and
      (tendsto_exp_atTop.eventually (eventually_ge_atTop (n:ℝ)))).exists
  obtain ⟨p,h⟩ := Finset.card_pos.mp (Nat.cast_pos.mp
    ((hf t).trans_le hP))
  obtain ⟨hpr,hlt,_,s,hsub,hcard⟩ := hp p h
  exact ⟨p,by exact_mod_cast hn.trans hlt.le,hpr,s,hsub,ht.le.trans hcard⟩

theorem supply_one (h : Placement.HasPrime) : Supply (fun _ => 1) := by
  filter_upwards [tendsto_exp_atTop.eventually h,eventually_ge_atTop (1:ℝ)] with t h₁ ht A D hA hs hc
  obtain ⟨p,hp⟩ := h₁ A D hA (by rw [log_exp]; exact weaken_modulus ht hs) hc
  refine ⟨{p},by simp,?_⟩
  simpa using hp

theorem many_entries (h : Placement.HasPrime) : ManyEntries :=
  many_entries_of_supply (supply_one h) (fun _ => one_pos)

/-- For the leading constant it suffices to find one prime with a
sixth power of the logarithm saved in the modulus range. -/
theorem many_entries_six (h :
    ∀ᶠ X : ℝ in atTop, ∀ A D : ℕ, 3 ≤ A → (A : ℝ) ≤ √X / (log X)^6 → D.Coprime A →
      ∃ p : ℕ, p.Prime ∧ X < (p : ℝ) ∧ (p : ℝ) < 2*X ∧ p ≡ D [MOD A]) : ManyEntries := by
  apply many_entries_of_supply (f:=fun _ => 1) _ (fun _ => one_pos)
  filter_upwards [tendsto_exp_atTop.eventually h] with t h₁ A D hA hs hc
  obtain ⟨p,hp⟩ := h₁ A D hA (by rw [log_exp]; exact hs) hc
  refine ⟨{p},by simp,?_⟩
  simpa using hp

end Quarter
