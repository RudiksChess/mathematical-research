import Quarter.Cost

/-! # Width of a spare subtree
Use one charge bound for each subtree, tracking the inclusive shifts
from the original root. A fake binary join for three children can only
inflate the width estimate.
-/
open Real
noncomputable section
namespace Quarter.Upper.Tree

/-- Z is a common upper bound for lengths of small spares. -/
def widthBound (Z : ℕ) : Tree → ℕ
  | .unit _ n .. => n
  | .stop .. => Z
  | .join _ _ l r => l.widthBound Z + r.widthBound Z + 2
  | .spare _ c => c.widthBound Z + 2

/-- Represents a lift of length n inside a spare subtree of inclusive
depth d. Inclusion is also allowed at the root. -/
inductive Span (Z : ℕ) : Tree → ℕ → ℕ → Prop where
  | here (m : Mode) (c : Tree) {n : ℕ} :
      n ≤ (spare m c).widthBound Z → Span Z (.spare m c) m.loss n
  | down {c d n : _} (m : Mode) : Span Z c d n → Span Z (.spare m c) (m.loss+d) n
  | left {l d n : _} (K : Series) (one : K 0 = 1) (r : Tree) :
      Span Z l d n → Span Z (.join K one l r) d n
  | right {r d n : _} (K : Series) (one : K 0 = 1) (l : Tree) :
      Span Z r d n → Span Z (.join K one l r) d n

def volume (Z A : ℕ) (t : Tree) := (3*A+2)*t.spares + (Z+2)*t.stops

theorem width_control {Z A : ℕ} (t : Tree)
    (h : ∀ d n, Bill t d n → n ≤ A) :
    t.widthBound Z + 2 ≤ 3*t.exposed + t.volume Z A := by
  induction t with
  | unit B n pos h =>
    simp only [widthBound, exposed, volume, spares, stops]
    omega
  | stop _ _ _ => simp [widthBound, exposed, volume, spares, stops]
  | join K one l r hl hr =>
    have a := hl (fun d n hb => h d n (.left K one r hb))
    have b := hr (fun d n hb => h d n (.right K one l hb))
    simp only [widthBound, exposed, volume, spares, stops, mul_add] at a b ⊢
    omega
  | spare m c ih =>
    have a := ih (fun d n hb => h _ n (.down m hb))
    have b := h _ _ (.here m c)
    simp only [widthBound, exposed, volume, spares, stops, mul_add, mul_one] at a ⊢
    omega

theorem Span.width {Z A d n : ℕ} {t : Tree} (span : Span Z t d n)
    (h : ∀ e j, d ≤ e → Bill t e j → j ≤ A) :
    n ≤ t.volume Z A := by
  induction span with
  | here m c le =>
    have a := width_control (Z:=Z) c
      (fun d n hb => h _ n (Nat.le_add_right _ _) (.down m hb))
    have b := h _ _ le_rfl (.here m c)
    simp only [widthBound, volume, spares, stops, mul_add, mul_one] at a le ⊢
    omega
  | down m _ ih =>
    apply (ih (fun e j he hb => h _ j (Nat.add_le_add_left he _) (.down m hb))).trans
    simp [volume, spares, stops, mul_add]
  | left K one r _ ih =>
    apply (ih (fun e j he hb => h _ j he (.left K one r hb))).trans
    simp only [volume, spares, stops, mul_add]
    omega
  | right K one l _ ih =>
    apply (ih (fun e j he hb => h _ j he (.right K one l hb))).trans
    simp only [volume, spares, stops, mul_add]
    omega

/-- The common overhead, independent of the inclusive depth. -/
def overhead (Z s : ℕ) (t : Tree) : ℕ := Z + t.volume Z (2*s)

theorem Span.log_bound {Z s d n i : ℕ} {t : Tree} (span : Span Z t d n)
    (ht : t.Truncated (t.series 0) s)
    (hZ : 0 < Z) (hn : 0 < n) (hi : 0 < i) (hid : i ≤ d) :
    log n ≤ log (t.overhead Z s) +
      (log (t.series 0) - log t.weight) / i := by
  have w₀ : 0 < (t.weight:ℝ) := by exact_mod_cast t.weight_pos
  have p₀ : 0 < (t.series 0:ℝ) := by exact_mod_cast t.const_pos
  have i₀ : 0 < (i:ℝ) := by exact_mod_cast hi
  have W := log_le_log w₀ (show (t.weight:ℝ) ≤ t.series 0 by exact_mod_cast t.weight_le)
  let U := (log (t.series 0) - log t.weight) / i
  have hU : 0 ≤ U := div_nonneg (sub_nonneg.mpr W) i₀.le
  have bound (e j : ℕ) (he : d ≤ e) (bill : Bill t e j) :
      j ≤ ⌊(2*s:ℝ)*exp U⌋₊ := by
    apply Nat.le_floor
    by_cases hj : j = 0
    · simp only [hj,Nat.cast_zero]
      positivity
    have j₀ : 0 < (j:ℝ) := by positivity
    have s₀ : 0 < (2*s:ℝ) := by
      have h := bill.depth ht (le_refl _)
      have : 0 < s := by omega
      positivity
    have h := log_le_log (by positivity : 0 < (t.weight:ℝ) * (j:ℝ)^i)
      (show (t.weight:ℝ)*(j:ℝ)^i ≤ (t.series 0:ℝ)*(2*s:ℝ)^i by
        exact_mod_cast bill.tier ht (hid.trans he))
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow] at h
    apply (log_le_log_iff j₀ (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_exp, ← sub_le_iff_le_add']
    unfold U
    rw [le_div_iff₀ i₀]
    linarith
  have ha := span.width bound
  have hf := Nat.floor_le (by positivity : 0 ≤ (2*s:ℝ)*exp U)
  have he := Real.one_le_exp_iff.mpr hU
  have H : 0 < (t.overhead Z s:ℝ) := by
    unfold overhead
    positivity
  have h' : (n:ℝ) ≤ (t.overhead Z s:ℝ)*exp U := by
    apply (Nat.cast_le (α:=ℝ) |>.mpr ha).trans
    unfold overhead volume
    push_cast
    have hb := mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α:=ℝ) t.spares)
    have hu := mul_le_mul_of_nonneg_left he
      (show 0 ≤ 2*(t.spares:ℝ) + (Z+2)*(t.stops:ℝ) by positivity)
    linarith only [hb, hu, show 0 ≤ (Z:ℝ)*exp U by positivity]
  have h := log_le_log (by positivity) h'
  rw [log_mul H.ne' (by positivity), log_exp] at h
  exact h


/-- The small, deep, and remaining large lift classes, with integer
rates 0, 1 and 2 respectively. -/
inductive LocatedAt (t : Tree) (Z : ℕ) : ℕ × ℕ → Prop where
  | small {n : _} : 0 < n → n ≤ Z → LocatedAt t Z (n,0)
  | deep {n d : _} : 0 < n → 2 ≤ d → Span Z t d n → LocatedAt t Z (n,1)
  | outer {n d : _} : 0 < n → 1 ≤ d → Span Z t d n → LocatedAt t Z (n,2)

theorem overhead_le {Z s : ℕ} (t : Tree) (hZ : 0 < Z) :
    log Z ≤ log (t.overhead Z s) :=
  log_le_log (by positivity) (by exact_mod_cast Nat.le_add_right Z _)

theorem LocatedAt.log_bound {t : Tree} {Z s : ℕ} {x : ℕ × ℕ} (h : LocatedAt t Z x)
    (ht : t.Truncated (t.series 0) s) (hZ : 0 < Z) :
    0 < x.1 ∧ log x.1 ≤ log (t.overhead Z s) +
      x.2 / 2 * (log (t.series 0) - log t.weight) := by
  cases h with
  | small hn h =>
    refine ⟨hn, ?_⟩
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
    exact (log_le_log (by positivity) (Nat.cast_le.mpr h)).trans (overhead_le t hZ)
  | deep hn hd hs =>
    refine ⟨hn, ?_⟩
    have h := hs.log_bound ht hZ hn (by decide : 0 < 2) hd
    push_cast at h ⊢
    linarith
  | outer hn hd hs =>
    refine ⟨hn, ?_⟩
    have h := hs.log_bound ht hZ hn (by decide : 0 < 1) hd
    push_cast at h ⊢
    linarith

theorem lift_product {t : Tree} {Z s : ℕ} (xs : List (ℕ × ℕ))
    (hall : ∀ x ∈ xs, LocatedAt t Z x)
    (ht : t.Truncated (t.series 0) s) (hZ : 0 < Z) :
    0 < (xs.map Prod.fst).prod ∧
    log (xs.map Prod.fst).prod ≤ xs.length * log (t.overhead Z s) +
      ((xs.map Prod.snd).sum : ℝ) / 2 * (log (t.series 0) - log t.weight) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hp,hle⟩ := (hall x (by simp)).log_bound ht hZ
    obtain ⟨hq,hl⟩ := ih (fun y hy => hall y (by simp [hy]))
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
    refine ⟨Nat.mul_pos hp hq, ?_⟩
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [log_mul (by positivity) (by positivity)]
    linarith

theorem halve : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

theorem stops_bound {t : Tree} : (t.stops : ℝ) ≤ 2*log (t.series 0) := by
  have h := log_le_log (by positivity : 0 < (2:ℝ)^t.stops)
    (show (2:ℝ)^t.stops ≤ t.series 0 by exact_mod_cast t.stops_count.trans t.weight_le)
  rw [log_pow] at h
  linarith [mul_le_mul_of_nonneg_left halve (Nat.cast_nonneg (α:=ℝ) t.stops)]

theorem overhead_growth {t : Tree} {Z s : ℕ} {x : ℝ}
    (hx : 2 ≤ x) (he : log (t.series 0) = x)
    (hb : (t.spares : ℝ) ≤ 2*x) (hs : (s : ℝ) ≤ x) (hZ : 0 < Z) :
    log (t.overhead Z s) ≤ log Z + log 32 + 2*log x := by
  have x₀ : 0 < x := by linarith
  have hst : (t.stops : ℝ) ≤ 2*x := by rw [← he]; exact stops_bound
  have hz : 1 ≤ (Z:ℝ) := by exact_mod_cast hZ
  have h : (t.overhead Z s:ℝ) ≤ Z * (32:ℝ) * x^2 := by
    unfold overhead volume
    push_cast
    have a := mul_le_mul (show 6*(s:ℝ)+2 ≤ 8*x by linarith) hb (by positivity)
      (by positivity)
    have b := mul_le_mul (show (Z:ℝ)+2 ≤ 3*Z by linarith) hst (by positivity)
      (by positivity)
    have c := mul_le_mul_of_nonneg_right hz (sq_nonneg x)
    have d := mul_le_mul_of_nonneg_left (show 1 ≤ x^2 by nlinarith)
      (Nat.cast_nonneg (α:=ℝ) Z)
    have e := mul_le_mul_of_nonneg_left (show x ≤ x^2 by nlinarith)
      (Nat.cast_nonneg (α:=ℝ) Z)
    linarith
  apply (log_le_log (by unfold overhead; positivity) h).trans
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow]
  norm_num


/-- Extraction obligation. The root of the localized region can be
small (first alternative) or a large spare (second alternative).
There is no logarithmic fertility bound among these hypotheses. -/
def Located (p z : ℕ) : Prop :=
  ∃ Z : ℕ, 0 < Z ∧ log Z ≤ 5 * (log p)^(5/6:ℝ) ∧
    ((∃ n : ℕ, (n:ℝ) ≤ 2*log p ∧ z ≤ Z^n) ∨
    ∃ (s : ℕ) (m : Mode) (c : Tree) (xs : List (ℕ × ℕ)),
      (s:ℝ) ≤ (log p)^(1/6:ℝ) ∧ (spare m c).series 0 = p ∧
      (spare m c).Truncated p s ∧
      (∀ x ∈ xs, LocatedAt (spare m c) Z x) ∧
      z ≤ (xs.map Prod.fst).prod ∧ (xs.length:ℝ) ≤ 2*log p ∧
      (xs.map Prod.snd).sum ≤ mass m c + 3*(spare m c).spares)

private theorem spare_scale {t : Tree} {s : ℕ} {x : ℝ}
    (hx : 2 ≤ x) (hp : 1 < t.series 0)
    (ht : t.Truncated (t.series 0) s) (hs : (s : ℝ) ≤ x^(1/6:ℝ)) :
    (t.spares : ℝ) ≤ 2*x^(5/6:ℝ) := by
  have hx' : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have ha : (t.spares : ℝ) ≤ ((s:ℝ)+1)*s := by exact_mod_cast spare_count _ hp ht
  have hu := Real.one_le_rpow hx' (show 0 ≤ (1/6:ℝ) by norm_num)
  apply ha.trans
  apply (mul_le_mul (show (s:ℝ)+1 ≤ 2*x^(1/6:ℝ) by linarith) hs
    (by positivity) (by positivity)).trans
  rw [mul_assoc, ← Real.rpow_add hx₀]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx'
    (by norm_num)) (by norm_num)

private theorem geometric {x : ℝ} {Z s z : ℕ} (m : Mode) (c : Tree)
    (xs : List (ℕ × ℕ)) (hx : 2 ≤ x)
    (hl : log x ≤ x^(5/6:ℝ)) (h32 : log 32 ≤ x^(5/6:ℝ))
    (hZ : 0 < Z) (hz : 0 < z)
    (hc : log Z ≤ 5*x^(5/6:ℝ))
    (hs : (s:ℝ) ≤ x^(1/6:ℝ))
    (hp : 1 < (spare m c).series 0)
    (he : log ((spare m c).series 0) = x)
    (ht : (spare m c).Truncated ((spare m c).series 0) s)
    (hall : ∀ y ∈ xs, LocatedAt (spare m c) Z y)
    (hprod : z ≤ (xs.map Prod.fst).prod) (hn : (xs.length:ℝ) ≤ 2*x)
    (hcost : (xs.map Prod.snd).sum ≤ mass m c + 3*(spare m c).spares) :
    log z ≤ (mass m c : ℝ) / 2 * (x - log c.weight) + 19*x^(11/6:ℝ) := by
  have x₀ : 0 < x := by linarith
  have rx (r : ℝ) (h : r ≤ 1) : x^r ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ x by linarith) h
  have hb := spare_scale hx hp ht hs
  have ho := overhead_growth hx he
    (hb.trans (mul_le_mul_of_nonneg_left (rx _ (by norm_num)) (by norm_num)))
    (hs.trans (rx _ (by norm_num))) hZ
  have overhead' : log ((spare m c).overhead Z s) ≤ 8*x^(5/6:ℝ) := by linarith
  have h := (log_le_log (by positivity) (Nat.cast_le.mpr hprod)).trans
    (lift_product xs hall ht hZ).2
  rw [he,weight] at h
  have hw : log c.weight ≤ x := by
    rw [← he]
    exact log_le_log (by exact_mod_cast c.weight_pos)
      (by exact_mod_cast c.weight_le.trans (strict m c).le)
  have hc' : ((xs.map Prod.snd).sum:ℝ) ≤
      (mass m c:ℝ) + 3*((spare m c).spares:ℝ) := by exact_mod_cast hcost
  have hc'' : ((xs.map Prod.snd).sum:ℝ)/2 ≤ (mass m c:ℝ)/2 + 3*x^(5/6:ℝ) := by
    linarith
  have h₁ := mul_le_mul hn overhead' (log_natCast_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hc'' (sub_nonneg.mpr hw)
  have h₃ := mul_nonneg (show 0 ≤ x^(5/6:ℝ) by positivity) (log_natCast_nonneg c.weight)
  rw [show (11/6:ℝ) = 1+5/6 by norm_num, Real.rpow_add x₀, Real.rpow_one]
  linarith only [h,h₁,h₂,h₃]

open Filter Topology

private theorem small_cost {Z p z n : ℕ} {t : ℝ} (ht : 2 ≤ t)
    (he : log p = t) (hz : 0 < z)
    (hZ : log Z ≤ 5 * (log p)^(5/6:ℝ))
    (hn : (n:ℝ) ≤ 2 * log p) (h : z ≤ Z^n) :
    log z / (t^2 / log t) ≤ 10*(log t / t^(1/6:ℝ)) := by
  have ht₀ : 0 < t := by linarith
  have hl : 0 < log t := log_pos (by linarith)
  have h' := log_le_log (by positivity : 0 < (z:ℝ))
    (show (z:ℝ) ≤ (Z:ℝ)^n by exact_mod_cast h)
  rw [log_pow] at h'
  rw [he] at hZ hn
  apply (div_le_div_of_nonneg_right (h'.trans
    (mul_le_mul hn hZ (log_natCast_nonneg _) (by positivity)))
    (show 0 ≤ t^2/log t by positivity)).trans
  rw [show (5/6:ℝ) = 1 - 1/6 by norm_num, Real.rpow_sub ht₀, Real.rpow_one]
  exact le_of_eq (by field_simp; ring)

theorem located_limit (a : ℝ) (ha : 1/4 < a) :
    ∀ᶠ t : ℝ in atTop, ∀ p z : ℕ, p.Prime → log p = t → Located p z →
      log z / (t^2 / log t) ≤ a := by
  have h₁ := (isLittleO_log_rpow_atTop (r:=(1/6:ℝ)) (by norm_num)).tendsto_div_nhds_zero
  have h₂ := (isLittleO_log_rpow_atTop (r:=(5/6:ℝ)) (by norm_num)).tendsto_div_nhds_zero
  have h₃ := tendsto_rpow_atTop (show (0:ℝ) < 5/6 by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℝ),cost_limit 19 a ha,
    h₁.eventually_lt_const (show 0 < a/10 by linarith),
    h₂.eventually_lt_const (show (0:ℝ) < 1 by norm_num),
    h₃.eventually (eventually_ge_atTop (log 32))] with t ht hc h₁' h₂' h₃' p z hp he hz
  by_cases zero : z = 0
  · simp [zero]
    linarith
  have hz₀ : 0 < z := Nat.pos_of_ne_zero zero
  have ht₀ : 0 < t := by linarith
  change log t / t^(1/6:ℝ) < a/10 at h₁'
  change log t / t^(5/6:ℝ) < 1 at h₂'
  have hl : log t ≤ t^(5/6:ℝ) := by
    simpa using ((div_lt_iff₀ (by positivity)).mp h₂').le
  obtain ⟨Z,hZ,hbound,hsmall|hlarge⟩ := hz
  · obtain ⟨n,hn,h⟩ := hsmall
    exact (small_cost ht he hz₀ hbound hn h).trans (by linarith)
  · obtain ⟨s,m,c,xs,hs,eq,htr,hall,hprod,hn,hcost⟩ := hlarge
    subst p
    rw [he] at hs hbound hn
    exact hc m c s z hp htr hs he
      (geometric m c xs ht hl h₃' hZ hz₀ hbound hs hp.one_lt he htr hall hprod hn hcost)

end Quarter.Upper.Tree

namespace Quarter.Upper

/-- Integer substitute for the fractional binomial-series comparison. -/
theorem pays_z : Pays z 1 2 := by
  intro j
  simpa [z] using Nat.le_mul_of_pos_left (2^j) (Nat.factorial_pos j)

theorem Pays.weaker {f g : Series} {m n : ℕ} (h : Pays f 1 n)
    (hfg : ∀ j, f j ≤ g j) (hm : m ≤ n) : Pays g 1 m := by
  intro j
  exact ((Nat.mul_le_mul_left 1 (Nat.pow_le_pow_left hm j)).trans (h j)).trans
    (Nat.mul_le_mul_left _ (hfg j))

theorem Pays.prefactor {f K : Series} {n : ℕ} (h : Pays f 1 n)
    (hK : ∀ j, z j ≤ K j) : Pays (conv K f) 1 (n+2) := by
  simpa only [one_mul,Nat.add_comm 2] using (pays_z.weaker hK le_rfl).mul h

theorem Pays.step {f : Series} {n : ℕ} (h : Pays f 1 n) (m : Mode) :
    Pays (m.step f) 1 (n+2) :=
  (h.prefactor (K:=z) (fun _ => le_rfl)).weaker
    (fun j => (Tree.z_mono f (Nat.le_add_right j m.loss)).trans (m.bound f j)) le_rfl

theorem Pays.spare_size {f : Series} {n : ℕ} (h : Pays f 1 n) (m : Mode) :
    n+2 ≤ 2*m.step f 0 := by
  have h' := (h.prefactor (K:=z) (fun _ => le_rfl)) 1
  simp only [pow_one,one_mul,Nat.factorial_one] at h'
  exact h'.trans (Nat.mul_le_mul_left _ ((Tree.z_mono f
    (show 1 ≤ 0+m.loss by simpa using m.range.1)).trans (m.bound f 0)))

namespace Tree

/-- Round the paper's length cutoff upwards. -/
def threshold (p s : ℕ) := ⌈2*((s:ℝ)+1) * exp (log p / (s+1:ℝ))⌉₊

theorem threshold_pos (p s : ℕ) : 0 < threshold p s := by
  apply Nat.ceil_pos.mpr
  positivity

theorem threshold_large {f : Series} {p s n : ℕ}
    (hp : 0 < p) (hn : threshold p s < n) (h : Pays (conv z f) 1 n) :
    Large p s f := by
  refine ⟨n,h,?_⟩
  have hs : 0 < (s:ℝ)+1 := by positivity
  have hN : 2*((s:ℝ)+1)*exp (log p / (s+1:ℝ)) < (n:ℝ) :=
    (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hn)
  have hpow := pow_lt_pow_left₀ hN (by positivity) (Nat.succ_ne_zero s)
  have e : exp (log p / (s+1:ℝ))^(s+1) = (p:ℝ) := by
    rw [← exp_nat_mul,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ hs.ne',exp_log (by positivity)]
  rw [mul_pow,e,mul_pow,mul_comm ((2:ℝ)^(s+1))] at hpow
  exact lt_of_le_of_lt (Nat.mul_le_mul_right p (Nat.mul_le_mul_right _
    (Nat.factorial_le_pow (s+1)))) (by exact_mod_cast hpow)

theorem threshold_bound {p : ℕ} {t : ℝ} (ht : 8 ≤ t) (hp : log p = t)
    (hl : log t ≤ t^(5/6:ℝ)) :
    log (threshold p ⌊t^(1/6:ℝ)⌋₊) ≤ 5*t^(5/6:ℝ) := by
  let s := ⌊t^(1/6:ℝ)⌋₊
  have t₀ : 0 < t := by linarith
  have s₀ : 0 < (s:ℝ)+1 := by positivity
  have hs : (s:ℝ) ≤ t := by
    apply (Nat.floor_le (by positivity : 0 ≤ t^(1/6:ℝ))).trans
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ t by linarith)
      (show (1/6:ℝ) ≤ 1 by norm_num)
  have hu : t / (s+1:ℝ) ≤ t^(5/6:ℝ) := by
    rw [div_le_iff₀ s₀]
    have h := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (t^(1/6:ℝ))).le
      (show 0 ≤ t^(5/6:ℝ) by positivity)
    rw [← Real.rpow_add t₀, show (5/6+1/6:ℝ) = 1 by norm_num,Real.rpow_one] at h
    exact h
  have he := Real.one_le_exp_iff.mpr (show 0 ≤ t / (s+1:ℝ) by positivity)
  have hZ : (threshold p s:ℝ) ≤ 8*t*exp (t/(s+1:ℝ)) := by
    unfold threshold
    rw [hp]
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    have h := mul_le_mul_of_nonneg_right (show 2*((s:ℝ)+1)+1 ≤ 8*t by linarith)
      (exp_pos (t/(s+1:ℝ))).le
    linarith
  apply (log_le_log (by exact_mod_cast threshold_pos p s) hZ).trans
  rw [log_mul (by positivity) (by positivity), log_exp, log_mul (by positivity) (by positivity)]
  linarith [log_le_log (by norm_num) ht, log_pos (show 1 < t by linarith)]

end Tree
end Quarter.Upper
