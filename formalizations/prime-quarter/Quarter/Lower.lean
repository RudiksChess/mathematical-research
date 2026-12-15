import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The arithmetic of the lower construction

We work with an arbitrary finite index type.  The coordinates of an ordered
choice need not be distinct.  We recover their multiplicities by reading
the prime factorization of the output and bound the size of every fiber.
-/

namespace Quarter.Lower
open Finset

variable {ι : Type*} [Fintype ι]

def multiplier (a b : ℕ) : ℕ := if a % 4 = b % 4 then 1 else 3

theorem multiplier_bounds (a b : ℕ) :
    1 ≤ multiplier a b ∧ multiplier a b ≤ 3 := by
  unfold multiplier
  split <;> decide

theorem wrap_count {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a ≤ b) :
    ∃ k : ℕ, a + 4*k = multiplier a b * b := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  use (multiplier a b * b - a) / 4
  unfold multiplier
  split <;> omega

def encode {B : Finset ℕ} (a : ι → ℕ) (b : ι → B) : ℕ :=
  ∏ i, multiplier (a i) (b i) * (b i : ℕ)

/-- Reading the exponent of a large prime recovers its exact multiplicity. -/
theorem multiplicity {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime ∧ 3 < q)
    (a : ι → ℕ) (b : ι → B) (q : B) :
    (encode a b).factorization q = Fintype.card {i // b i = q} := by
  unfold encode
  have hne (i : ι) : multiplier (a i) (b i) ≠ 0 :=
    Nat.ne_of_gt (multiplier_bounds _ _).1
  rw [Nat.factorization_prod (fun i _ ↦
    Nat.mul_ne_zero (hne i) (hB _ (b i).property).1.ne_zero),
    Finsupp.finset_sum_apply, Fintype.card_subtype, card_filter]
  apply sum_congr rfl
  intro i _
  have hd : ¬(q : ℕ) ∣ multiplier (a i) (b i) := by
    intro h
    have := Nat.le_of_dvd (multiplier_bounds _ _).1 h
    exact (not_le_of_gt (hB _ q.property).2) (this.trans (multiplier_bounds _ _).2)
  rw [Nat.factorization_mul (hne i) (hB _ (b i).property).1.ne_zero,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hd, zero_add,
      (hB _ (b i).property).1.factorization, Finsupp.single_apply]
  split
  · rename_i h
    rw [if_pos (Subtype.ext h)]
  · rename_i h
    rw [if_neg (fun eq ↦ h (congrArg Subtype.val eq))]

theorem collision {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime ∧ 3 < q)
    (a : ι → ℕ) {b d : ι → B} (h : encode a b = encode a d) :
    ∃ σ : Equiv.Perm ι, d ∘ σ = b := by
  let e (q : B) : {i // b i = q} ≃ {i // d i = q} :=
    Fintype.equivOfCardEq (by rw [← multiplicity hB a b, ← multiplicity hB a d, h])
  refine ⟨(Equiv.sigmaFiberEquiv b).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv d)), ?_⟩
  funext i
  exact (e (b i) ⟨i, rfl⟩).property

variable [DecidableEq ι]

theorem fiber_bound {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime ∧ 3 < q)
    (a : ι → ℕ) (z : ℕ) :
    #{b : ι → B | encode a b = z} ≤ (Fintype.card ι).factorial := by
  by_cases hz : ∃ d : ι → B, encode a d = z
  · obtain ⟨d, hd⟩ := hz
    let f (σ : Equiv.Perm ι) := d ∘ σ
    have hsub : (univ.filter fun b : ι → B ↦ encode a b = z) ⊆ univ.image f := by
      intro b hb
      obtain ⟨σ, hσ⟩ := collision hB a (((mem_filter.mp hb).2).trans hd.symm)
      exact mem_image.mpr ⟨σ, mem_univ _, hσ⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by
      rw [card_univ]; exact Fintype.card_perm.le))
  · push Not at hz
    simp [hz]

theorem image_bound {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime ∧ 3 < q)
    (a : ι → ℕ) :
    B.card ^ Fintype.card ι ≤
      (univ.image (encode (B := B) a)).card * (Fintype.card ι).factorial := by
  let f := encode (B := B) a
  have hmap : Set.MapsTo f (↑(univ : Finset (ι → B))) (↑(univ.image f)) :=
    fun x hx ↦ mem_image_of_mem f hx
  calc
    _ = #(univ : Finset (ι → B)) := by simp
    _ = ∑ z ∈ univ.image f, #{b : ι → B | f b = z} := card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _z ∈ univ.image f, (Fintype.card ι).factorial :=
      sum_le_sum fun z _ ↦ fiber_bound hB a z
    _ = _ := by simp [f]

def d (a : ℕ) : ℕ := (a^2 + 6*a + 1) / 4

def modulus (a : ι → ℕ) : ℕ := ∏ i, a i

def residue (a : ι → ℕ) : ℕ := ∑ i, (∏ j ∈ univ.erase i, a j) * d (a i)

theorem d_eq {a : ℕ} (ha : Odd a) : 4 * d a = a^2 + 6*a + 1 := by
  obtain ⟨u, rfl⟩ := ha
  unfold d
  rw [show (2*u+1)^2 + 6*(2*u+1) + 1 = 4 * (u^2 + 4*u + 2) by ring]
  omega

theorem d_unit {a : ℕ} (ha : 11 ≤ a) (ho : Odd a) : ¬a ∣ d a := by
  intro h
  have h1 := dvd_mul_of_dvd_right h 4
  rw [d_eq ho] at h1
  have h2 : a ∣ a^2 + 6*a := dvd_add (dvd_pow_self _ (by decide)) (dvd_mul_left _ _)
  have h3 := (Nat.dvd_add_right h2).mp h1
  have := Nat.le_of_dvd (by decide : 0 < 1) h3
  omega

/-- The chosen residue works for every finite family of distinct prime labels. -/
theorem reduced (a : ι → ℕ) (hi : Function.Injective a)
    (ha : ∀ i, (a i).Prime ∧ 11 ≤ a i) :
    (residue a).Coprime (modulus a) := by
  apply Nat.Coprime.prod_right
  intro i _
  apply Nat.Coprime.symm
  apply (ha i).1.coprime_iff_not_dvd.mpr
  intro h
  unfold residue at h
  rw [← add_sum_erase _ _ (mem_univ i)] at h
  have hrest : a i ∣ ∑ k ∈ univ.erase i, (∏ j ∈ univ.erase k, a j) * d (a k) := by
    apply Finset.dvd_sum
    intro k hk
    exact dvd_mul_of_dvd_left
      (dvd_prod_of_mem a (mem_erase.mpr ⟨(mem_erase.mp hk).1.symm, mem_univ _⟩)) _
  have hself := (Nat.dvd_add_left hrest).mp h
  have hprod : (a i).Coprime (∏ j ∈ univ.erase i, a j) := by
    apply Nat.Coprime.prod_right
    intro j hj
    exact (ha i).1.coprime_iff_not_dvd.mpr fun hd ↦
      (mem_erase.mp hj).1 (hi ((Nat.prime_dvd_prime_iff_eq (ha i).1 (ha j).1).mp hd).symm)
  rcases (ha i).1.dvd_mul.mp hself with hq | hq
  · exact (ha i).1.coprime_iff_not_dvd.mp hprod hq
  · have hl := (ha i).2
    exact d_unit hl ((ha i).1.odd_of_ne_two (by omega)) hq

/-- The integral padding parameter exists without any rounding of the scale. -/
theorem padding {A D n s : ℕ} (hA : 0 < A) (hn : n ≡ D [MOD A])
    (hsize : 2*D + 4*A ≤ n) (hbudget : 16*A*s ≤ 3*n) :
    ∃ c : ℕ, 2 ≤ c ∧ n = D + A*(2*s + c) := by
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' (show D ≤ n by omega)).mp hn.symm
  have hm' : n = D + A*m := by omega
  have hmin : 2*s + 2 ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hA
    linarith only [hm', hsize, hbudget]
  exact ⟨m - 2*s, by omega, by rw [Nat.add_sub_of_le (by omega : 2*s ≤ m), ← hm']⟩

omit [DecidableEq ι] in
theorem budget {A n : ℕ} {Y : ℝ} (k : ι → ℕ)
    (hscale : 8 * A * (Fintype.card ι : ℝ) * Y = n)
    (hk : ∀ i, 4 * (k i : ℝ) ≤ 6 * Y) :
    16 * A * (∑ i, k i) ≤ 3 * n := by
  have hs : 4 * (∑ i, (k i : ℝ)) ≤ (Fintype.card ι : ℝ) * (6 * Y) := by
    rw [mul_sum]
    simpa using sum_le_sum (s := univ) (fun i _ ↦ hk i)
  have hmul := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) A)
  have h : 16 * (A : ℝ) * ∑ i, (k i : ℝ) ≤ 3 * (n : ℝ) := by
    linarith only [hmul, hscale]
  exact_mod_cast h

omit [DecidableEq ι] in
theorem feasible {A D n : ℕ} {Y : ℝ} (a : ι → ℕ)
    (ha : ∀ i, Odd (a i)) (hA : 0 < A)
    (hn : n ≡ D [MOD A]) (hsize : 2*D + 4*A ≤ n)
    (hscale : 8 * A * (Fintype.card ι : ℝ) * Y = n)
    {B : Finset ℕ} (b : ι → B) (hb : ∀ i, Odd (b i : ℕ) ∧
      a i ≤ (b i : ℕ) ∧ ((b i : ℕ) : ℝ) ≤ 2*Y) :
    ∃ k : ι → ℕ, ∃ c : ℕ, 2 ≤ c ∧ n = D + A*(2*(∑ i, k i) + c) ∧
      encode a b = ∏ i, (a i + 4*k i) := by
  choose k hk using fun i ↦ wrap_count (ha i) (hb i).1 (hb i).2.1
  have hcap (i : ι) : 4 * (k i : ℝ) ≤ 6 * Y := by
    have hi : 4 * k i ≤ 3 * (b i : ℕ) := by
      have hmul := Nat.mul_le_mul_right (b i : ℕ) (multiplier_bounds (a i) (b i)).2
      have he := hk i
      omega
    have hi' : 4 * (k i : ℝ) ≤ 3 * ((b i : ℕ) : ℝ) := by exact_mod_cast hi
    linarith only [hi', (hb i).2.2]
  obtain ⟨c, hc, he⟩ := padding hA hn hsize (budget k hscale hcap)
  exact ⟨k, c, hc, he, prod_congr rfl fun i _ ↦ (hk i).symm⟩

omit [DecidableEq ι] in
theorem size_bound {B : Finset ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    (a : ι → ℕ) (b : ι → B) (hb : ∀ i, Y ≤ ((b i : ℕ) : ℝ)) :
    Y ^ Fintype.card ι ≤ (encode a b : ℝ) := by
  unfold encode
  rw [Nat.cast_prod, ← card_univ, ← prod_const]
  apply prod_le_prod (fun _ _ ↦ hY)
  intro i _
  exact (hb i).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _
    (multiplier_bounds (a i) (b i)).1))

/-- An upper bound for the initial cost before wraps and padding.
The integer called the residue here need not itself be below the modulus. -/
theorem residue_bound (a : ι → ℕ) {Y : ℝ} (ha : ∀ i, 11 ≤ a i)
    (hay : ∀ i, (a i : ℝ) ≤ Y) :
    (residue a : ℝ) ≤ modulus a * (Fintype.card ι : ℝ) * Y := by
  unfold residue
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _i : ι, (modulus a : ℝ) * Y := by
      apply sum_le_sum
      intro i _
      have hd : d (a i) ≤ a i * a i := by
        unfold d
        have hh : a i ^ 2 + 6 * a i + 1 ≤ 4 * (a i * a i) := by
          nlinarith [ha i]
        omega
      have hi : (∏ j ∈ univ.erase i, a j) * d (a i) ≤ modulus a * a i := by
        have h0 := Nat.mul_le_mul_left (∏ j ∈ univ.erase i, a j) hd
        rwa [← mul_assoc, prod_erase_mul _ _ (mem_univ i)] at h0
      refine (Nat.cast_le.mpr hi).trans ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (hay i) (Nat.cast_nonneg _)
    _ = _ := by simp; ring

/-- The scale condition already supplies the size condition of the paper. -/
theorem size_condition [Nonempty ι] (a : ι → ℕ) {Y : ℝ} {n : ℕ}
    (ha : ∀ i, 11 ≤ a i) (hay : ∀ i, (a i : ℝ) ≤ Y)
    (hscale : 8 * modulus a * (Fintype.card ι : ℝ) * Y = n) :
    2 * residue a + 4 * modulus a ≤ n := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hy : 1 ≤ Y := le_trans (by exact_mod_cast (show 1 ≤ a i by have := ha i; omega)) (hay i)
  have hr : 1 ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := ι))
  have h1 := one_le_mul_of_one_le_of_one_le hr hy
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (modulus a))
  have h3 : 2 * (residue a : ℝ) + 4 * (modulus a : ℝ) ≤ (n : ℝ) := by
    linarith only [residue_bound a ha hay, hscale, h2, Nat.cast_nonneg (α := ℝ) (modulus a)]
  exact_mod_cast h3

/-- The arithmetic part of the encoding lemma.  The auxiliary primes may
repeat.  Every output comes with an integer padding witness. -/
theorem many_between [Nonempty ι] (a : ι → ℕ) (ha : ∀ i, (a i).Prime ∧ 11 ≤ a i)
    {n : ℕ} {Y Z : ℝ} (hn : n ≡ residue a [MOD modulus a])
    (hscale : 8 * modulus a * (Fintype.card ι : ℝ) * Y = n)
    (hZY : Z ≤ Y) (hay : ∀ i, (a i : ℝ) ≤ Z)
    (B : Finset ℕ) (hB : ∀ q ∈ B, q.Prime ∧ Z ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Y) :
    ∃ S : Finset ℕ, B.card ^ Fintype.card ι ≤ S.card * (Fintype.card ι).factorial ∧
      ∀ z ∈ S, Z ^ Fintype.card ι ≤ (z : ℝ) ∧
      ∃ k : ι → ℕ, ∃ c : ℕ, 2 ≤ c ∧
        n = residue a + modulus a * (2 * (∑ i, k i) + c) ∧
        z = ∏ i, (a i + 4*k i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hy : (11 : ℝ) ≤ Z := (show (11 : ℝ) ≤ a i₀ by exact_mod_cast (ha i₀).2).trans (hay i₀)
  have hb (q : ℕ) (hq : q ∈ B) : q.Prime ∧ 3 < q := by
    have h11 : 11 ≤ q := by exact_mod_cast hy.trans (hB _ hq).2.1
    exact ⟨(hB _ hq).1, by omega⟩
  refine ⟨univ.image (encode (B := B) a), image_bound hb a, ?_⟩
  intro z hz
  obtain ⟨b, _, rfl⟩ := mem_image.mp hz
  refine ⟨size_bound (by linarith) a b (fun i ↦ (hB _ (b i).property).2.1), ?_⟩
  apply feasible a _ _ hn (size_condition a (fun i ↦ (ha i).2) (fun i ↦ (hay i).trans hZY) hscale) hscale b
  · intro i
    have hq := hB _ (b i).property
    have hh := (hb _ (b i).property).2
    exact ⟨hq.1.odd_of_ne_two (by omega),
      by exact_mod_cast (hay i).trans hq.2.1, hq.2.2⟩
  · intro i
    have hl := (ha i).2
    exact (ha i).1.odd_of_ne_two (by omega)
  · exact prod_pos (fun i _ ↦ (ha i).1.pos)

/-- Passing the exact factorial collision bound to natural logarithms. -/
theorem log_count {m r s : ℕ} (hm : 0 < m) (hr : 0 < r)
    (h : m ^ r ≤ s * r.factorial) :
    (r : ℝ) * (Real.log m - Real.log r) ≤ Real.log s := by
  have hp : 0 < s * r ^ r :=
    (pow_pos hm r).trans_le (h.trans (Nat.mul_le_mul_left s (Nat.factorial_le_pow r)))
  have hs : 0 < s := Nat.pos_of_mul_pos_right hp
  have hle : (m : ℝ) ^ r ≤ (s : ℝ) * (r : ℝ) ^ r := by
    exact_mod_cast h.trans (Nat.mul_le_mul_left s (Nat.factorial_le_pow r))
  have hl := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hm) r) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  linarith only [hl]

end Quarter.Lower
