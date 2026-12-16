import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Ring

/-!
# Prime and length charges in a truncated hare tree

The coefficients below are in u, so z = 1/(1-u) has every coefficient one.
We work with the normalized series F = G/z. Products are explicit Cauchy
products. Divisibility of a zero coefficient requires no special convention.

A tree here encodes the truncated product and shift calculation. Obtaining
such a tree from an arbitrary joint target is a separate obligation.
-/

namespace Quarter.Upper
open Finset

abbrev Series := ℕ → ℕ
def conv (f g : Series) (j : ℕ) : ℕ :=
  ∑ i ∈ range (j+1), f i * g (j-i)
def z : Series := fun _ => 1
def shift (d : ℕ) (f : Series) : Series := fun j => f (j+d)
def timesU (f : Series) : Series
  | 0 => 0
  | j+1 => f j

@[simp] theorem conv_zero (f g : Series) : conv f g 0 = f 0 * g 0 := by
  simp [conv]

theorem conv_term (f g : Series) {i j : ℕ} (h : i ≤ j) :
    f i * g (j-i) ≤ conv f g j :=
  single_le_sum (f := fun i => f i * g (j-i)) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (by omega))

theorem conv_left (f g : Series) (j : ℕ) : f j * g 0 ≤ conv f g j := by
  simpa using conv_term f g (le_refl j)

theorem conv_right (f g : Series) (j : ℕ) : f 0 * g j ≤ conv f g j := by
  simpa using conv_term f g (Nat.zero_le j)

theorem coeff_le (f : Series) {i j : ℕ} (h : i ≤ j) : f i ≤ conv z f j := by
  have := conv_term z f (Nat.sub_le j i)
  simpa [z, Nat.sub_sub_self h] using this

/-- Order ≥ a means that the coefficient at j absorbs a-j powers. -/
def HasOrder (q a : ℕ) (f : Series) : Prop := ∀ j, q ^ (a-j) ∣ f j

variable {q a b : ℕ} {f g : Series}
theorem order_zero (q : ℕ) (f : Series) : HasOrder q 0 f := by
  intro j
  simp

theorem HasOrder.weaken (h : HasOrder q a f) (le : b ≤ a) : HasOrder q b f :=
  fun j => (Nat.pow_dvd_pow q (Nat.sub_le_sub_right le j)).trans (h j)

theorem HasOrder.product (h : HasOrder q a f) (k : HasOrder q b g) :
    HasOrder q (a+b) (conv f g) := by
  intro j
  apply dvd_sum
  intro i hi
  have := Nat.mul_dvd_mul (h i) (k (j-i))
  rw [← pow_add] at this
  exact (Nat.pow_dvd_pow q (show a+b-j ≤ a-i+(b-(j-i)) by
    have := mem_range.mp hi
    omega)).trans this

theorem HasOrder.prefactor (h : HasOrder q a f) (K : Series) :
    HasOrder q a (conv K f) := by
  simpa using (order_zero q K).product h

theorem HasOrder.drop (h : HasOrder q a f) (d : ℕ) :
    HasOrder q (a-d) (shift d f) := by
  intro j
  rw [show a-d-j = a-(j+d) by omega]
  exact h (j+d)

theorem HasOrder.raise (h : HasOrder q a f) : HasOrder q a (timesU f) := by
  rintro (_|j)
  · exact dvd_zero _
  · exact (Nat.pow_dvd_pow q (Nat.sub_le_sub_left (Nat.le_succ j) a)).trans (h j)

inductive Mode where
  | single
  | doubleOne
  | doubleTwo

def Mode.loss : Mode → ℕ
  | .single | .doubleTwo => 1
  | .doubleOne => 2

theorem Mode.range (m : Mode) : 1 ≤ m.loss ∧ m.loss ≤ 2 := by
  cases m <;> decide

/-- All three spare cases, including the extra term from two distinct
factors containing the repeated maximum. -/
def Mode.step (m : Mode) (B : Series) : Series :=
  match m with
  | .single => shift 1 (conv z B)
  | .doubleOne => fun j => shift 2 (conv z B) j +
      timesU (conv z (shift 1 (conv z B))) j
  | .doubleTwo => fun j => shift 1 (conv z B) j +
      timesU (conv z (conv z B)) j

theorem Mode.order (m : Mode) (h : HasOrder q a f) :
    HasOrder q (a-m.loss) (m.step f) := by
  have h' := h.prefactor z
  cases m with
  | single => exact h'.drop 1
  | doubleOne =>
    intro j
    exact dvd_add ((h'.drop 2) j)
      ((((h'.drop 1).prefactor z).raise.weaken (show a-2 ≤ a-1 by omega)) j)
  | doubleTwo =>
    intro j
    exact dvd_add ((h'.drop 1) j)
      (((h'.prefactor z).raise.weaken (Nat.sub_le a 1)) j)

theorem Mode.bound (m : Mode) (f : Series) (j : ℕ) :
    conv z f (j + m.loss) ≤ m.step f j := by
  cases m <;> simp [step, shift, loss]

theorem Mode.retain (m : Mode) (f : Series) (j : ℕ) :
    f (j + m.loss) ≤ m.step f j :=
  (coeff_le f le_rfl).trans (m.bound f j)

/-- Pointwise lower bound for F ≥ P z^(n/2), retaining just the
leading monomial of each rising factorial. All arithmetic is exact. -/
def Pays (f : Series) (P n : ℕ) : Prop :=
  ∀ j, P * n^j ≤ j.factorial * 2^j * f j

theorem Pays.empty {P : ℕ} (h : P ≤ f 0) : Pays f P 0 := by
  rintro (_|j)
  · simpa using h
  · simp

theorem Pays.const {P n : ℕ} (h : Pays f P n) : P ≤ f 0 := by
  simpa using h 0

theorem Pays.mul {P Q m n : ℕ} (h : Pays f P m) (k : Pays g Q n) :
    Pays (conv f g) (P*Q) (m+n) := by
  intro j
  rw [add_pow, conv, mul_sum, mul_sum]
  apply sum_le_sum
  intro i hi
  have hij := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.cast_id]
  calc
    _ = (P*m^i) * (Q*n^(j-i)) * j.choose i := by ring
    _ ≤ (i.factorial * 2^i * f i) * ((j-i).factorial * 2^(j-i) * g (j-i)) *
        j.choose i := Nat.mul_le_mul_right _ (Nat.mul_le_mul (h i) (k (j-i)))
    _ = (j.choose i * i.factorial * (j-i).factorial) * (2^i * 2^(j-i)) *
        (f i * g (j-i)) := by ring
    _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hij, ← pow_add,
                     Nat.add_sub_of_le hij]

/-- A binary join can stand for the product of two blocks, for a full
node with prefactor, or be iterated to represent three blocks. -/
inductive Tree where
  | unit (B : Series) (n : ℕ) (pos : 0 < n) (bound : Pays B 1 n)
  | stop (B : Series) (low : 2 ≤ B 0) (pos : 0 < B 1)
  | join (K : Series) (one : K 0 = 1) (l r : Tree)
  | spare (m : Mode) (child : Tree)

namespace Tree

def series : Tree → Series
  | .unit B .. | .stop B .. => B
  | .join K _ l r => conv K (conv l.series r.series)
  | .spare m c => m.step c.series

/-- Product of the stopped spare counts. -/
def weight : Tree → ℕ
  | .unit .. => 1
  | .stop B .. => B 0
  | .join _ _ l r => l.weight * r.weight
  | .spare _ c => c.weight

/-- Total length of the units that can be reached before the next spare. -/
def exposed : Tree → ℕ
  | .unit _ n .. => n
  | .stop .. | .spare .. => 0
  | .join _ _ l r => l.exposed + r.exposed

theorem pays (t : Tree) : Pays t.series t.weight t.exposed := by
  induction t with
  | unit _ _ _ h => exact h
  | stop _ _ _ => exact Pays.empty le_rfl
  | join K one l r hl hr =>
    have h : Pays K 1 0 := Pays.empty one.ge
    simpa only [one_mul, zero_add, series, weight, exposed] using h.mul (hl.mul hr)
  | spare m c hc =>
    exact Pays.empty (hc.const.trans ((coeff_le _ (Nat.zero_le _)).trans (m.bound _ 0)))

theorem weight_le (t : Tree) : t.weight ≤ t.series 0 := t.pays.const

theorem weight_pos (t : Tree) : 0 < t.weight := by
  induction t with
  | unit _ _ _ _ => exact Nat.one_pos
  | stop _ low _ => exact Nat.lt_of_lt_of_le (by decide : 0 < 2) low
  | join _ _ _ _ hl hr => exact Nat.mul_pos hl hr
  | spare _ _ ih => exact ih

theorem const_pos (t : Tree) : 0 < t.series 0 := t.weight_pos.trans_le t.weight_le

theorem linear_pos (t : Tree) : 0 < t.series 1 := by
  induction t with
  | unit B n pos h =>
    have h' := h 1
    simp only [one_mul, pow_one, Nat.factorial_one] at h'
    change 0 < B 1
    omega
  | stop _ _ pos => exact pos
  | join K one l r hl _ =>
    apply lt_of_lt_of_le _ (conv_right K _ 1)
    rw [one, one_mul]
    exact (Nat.mul_pos hl r.const_pos).trans_le (conv_left _ _ 1)
  | spare m c _ =>
    exact c.const_pos.trans_le ((coeff_le _ (Nat.zero_le _)).trans (m.bound _ 1))

theorem strict (m : Mode) (c : Tree) : c.series 0 < (spare m c).series 0 := by
  have l := c.linear_pos
  apply lt_of_lt_of_le _ (m.bound _ 0)
  cases m <;> simp [Mode.loss, conv, sum_range_succ, z] <;> omega

/-- A bill is indexed by the inclusive shift d from the root to one spare
and by the length n of units charged to that spare. -/
inductive Bill : Tree → ℕ → ℕ → Prop where
  | here (m : Mode) (c : Tree) : Bill (.spare m c) m.loss c.exposed
  | down {c d n : _} (m : Mode) : Bill c d n → Bill (.spare m c) (m.loss+d) n
  | left {l d n : _} (K : Series) (one : K 0 = 1) (r : Tree) :
      Bill l d n → Bill (.join K one l r) d n
  | right {r d n : _} (K : Series) (one : K 0 = 1) (l : Tree) :
      Bill r d n → Bill (.join K one l r) d n

theorem Bill.coeff {t : Tree} {d n : ℕ} (h : Bill t d n) (j : ℕ) :
    t.weight * n^(j+d) ≤ (j+d).factorial * 2^(j+d) * t.series j := by
  induction h generalizing j with
  | here m c =>
    exact (c.pays _).trans (Nat.mul_le_mul_left _ (m.retain _ j))
  | down m _ ih =>
    rw [← Nat.add_assoc]
    exact (ih (j+m.loss)).trans (Nat.mul_le_mul_left _ (m.retain _ j))
  | @left l d n K one r _ ih =>
    have hj := conv_right K (conv l.series r.series) j
    rw [one, one_mul] at hj
    have hc := (Nat.mul_le_mul_left (l.series j) r.weight_le).trans
      ((conv_left _ _ j).trans hj)
    simp only [weight, series]
    rw [Nat.mul_right_comm]
    apply (Nat.mul_le_mul_right _ (ih j)).trans
    rw [Nat.mul_assoc _ (l.series j)]
    exact Nat.mul_le_mul_left _ hc
  | @right r d n K one l _ ih =>
    have hj := conv_right K (conv l.series r.series) j
    rw [one, one_mul] at hj
    have hc := (Nat.mul_le_mul_right (r.series j) l.weight_le).trans
      ((conv_right _ _ j).trans hj)
    simp only [weight, series]
    rw [Nat.mul_assoc]
    apply (Nat.mul_le_mul_left _ (ih j)).trans
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hc

/-- The manuscript's length charge, cleared of denominators. -/
theorem charge {t : Tree} {d n : ℕ} (h : Bill t d n) :
    t.weight * n^d ≤ d.factorial * 2^d * t.series 0 := by
  simpa only [zero_add] using h.coeff 0

def spares : Tree → ℕ
  | .unit .. | .stop .. => 0
  | .join _ _ l r => l.spares + r.spares
  | .spare _ c => c.spares + 1

/-- All stopped spares whose count is divisible by q. No choice of a
distinguished prime divisor is required. -/
def hits (q : ℕ) : Tree → ℕ
  | .unit .. => 0
  | .stop B .. => if q ∣ B 0 then 1 else 0
  | .join _ _ l r => l.hits q + r.hits q
  | .spare _ c => c.hits q

/-- Hits reachable without crossing another spare. -/
def direct (q : ℕ) : Tree → ℕ
  | .unit .. | .spare .. => 0
  | .stop B .. => if q ∣ B 0 then 1 else 0
  | .join _ _ l r => l.direct q + r.direct q

def firstTier (q : ℕ) (m : Mode) (c : Tree) :=
  if m.loss = 1 then c.direct q else 0

theorem hits_dvd (q : ℕ) (t : Tree) : q ^ t.hits q ∣ t.weight := by
  induction t with
  | unit _ _ _ _ => simp [hits]
  | stop B _ _ =>
    simp only [hits, weight]
    split <;> simp [*]
  | join _ _ _ _ hl hr =>
    rw [hits, weight, pow_add]
    exact Nat.mul_dvd_mul hl hr
  | spare _ _ ih => exact ih

theorem direct_le (q : ℕ) (t : Tree) : t.direct q ≤ t.hits q := by
  induction t with
  | unit _ _ _ _ | stop _ _ _ => exact le_rfl
  | join _ _ _ _ hl hr => exact Nat.add_le_add hl hr
  | spare _ _ _ => exact Nat.zero_le _

theorem stop_order (q : ℕ) (B : Series) :
    HasOrder q (if q ∣ B 0 then 1 else 0) B := by
  split
  · rintro (_|j)
    · simpa using ‹q ∣ B 0›
    · simp
  · exact order_zero _ _

theorem direct_order (q : ℕ) (t : Tree) : HasOrder q (t.direct q) t.series := by
  induction t with
  | unit _ _ _ _ | spare _ _ _ => exact order_zero q _
  | stop B _ _ => exact stop_order q B
  | join K _ _ _ hl hr => exact (hl.product hr).prefactor K

theorem hits_order (q : ℕ) (t : Tree) :
    HasOrder q (t.hits q - 2*t.spares) t.series := by
  induction t with
  | unit _ _ _ _ => exact order_zero q _
  | stop B _ _ => exact stop_order q B
  | join K _ _ _ hl hr =>
    rw [hits, spares]
    exact ((hl.product hr).prefactor K).weaken (by omega)
  | spare m _ ih =>
    rw [hits, spares]
    have := m.range
    exact (m.order ih).weaken (by omega)

theorem order_obstruction {p q a : ℕ} {F : Series} (hp : p.Prime) (he : F 0 = p)
    (hq : 2 ≤ q) (hlt : q < p) (h : HasOrder q a F) : a = 0 := by
  by_contra hn
  have hd := (h.weaken (show 1 ≤ a by omega)) 0
  simp only [Nat.sub_zero, pow_one, he] at hd
  rcases (Nat.dvd_prime hp).mp hd with _ | _ <;> omega

/-- Any divisor ≥ 2 hits at most 2b stops, and hits at most one stop
in the first tier. The prime at the root itself is excluded by strict
growth, with no additional assumption on the stopped counts. -/
theorem multiplicity (m : Mode) (c : Tree) {q : ℕ} (hq : 2 ≤ q)
    (hp : ((spare m c).series 0).Prime) :
    (spare m c).hits q ≤ 2*(spare m c).spares ∧ firstTier q m c ≤ 1 := by
  have hdir := c.direct_le q
  by_cases zero : c.hits q = 0
  · simp only [hits, firstTier]
    split <;> omega
  have hd : q ∣ c.weight :=
    (show q ∣ q^(c.hits q) by
      simpa using Nat.pow_dvd_pow q (show 1 ≤ c.hits q by omega)).trans (c.hits_dvd q)
  have hlt := (Nat.le_of_dvd c.weight_pos hd).trans_lt (c.weight_le.trans_lt (strict m c))
  constructor
  · have := order_obstruction hp rfl hq hlt ((spare m c).hits_order q)
    omega
  · have := order_obstruction hp rfl hq hlt (m.order (c.direct_order q))
    unfold firstTier
    split <;> omega


theorem z_mono (f : Series) {i j : ℕ} (h : i ≤ j) : conv z f i ≤ conv z f j := by
  induction h with
  | refl => exact le_rfl
  | @step j _ ih =>
    apply ih.trans
    unfold conv
    rw [sum_range_succ' (fun i => z i * f (j+1-i)) (j+1)]
    simp [z]

/-- The length threshold in integer form. At a large spare with product
B immediately below it, n stands for its length. The intended n satisfies
n > 2(s+1)p^(1/(s+1)). The hypothesis here only needs (s+1)! in place
of (s+1)^(s+1), and uses a coefficient bound on zB before shifting. -/
def Large (p s : ℕ) (B : Series) : Prop :=
  ∃ n, Pays (conv z B) 1 n ∧ (s+1).factorial * 2^(s+1) * p < n^(s+1)

def Truncated (p s : ℕ) : Tree → Prop
  | .unit .. | .stop .. => True
  | .join _ _ l r => l.Truncated p s ∧ r.Truncated p s
  | .spare _ c => Large p s c.series ∧ c.Truncated p s

variable {p s k : ℕ}

theorem Large.depth (h : Large p s f) (m : Mode) (bound : m.step f k ≤ p) :
    k + m.loss ≤ s := by
  obtain ⟨n, hn, h⟩ := h
  have pay := hn (s+1)
  rw [one_mul] at pay
  by_contra h'
  have hle := (z_mono f (show s+1 ≤ k+m.loss by omega)).trans
    ((m.bound f k).trans bound)
  exact Nat.not_lt_of_ge (pay.trans (Nat.mul_le_mul_left _ hle)) h

theorem Large.cost (h : Large p s f) (m : Mode) : p < (m.step f 0)^(s+1) := by
  obtain ⟨n, hn, h⟩ := h
  have pay := hn 1
  simp only [one_mul, pow_one, Nat.factorial_one] at pay
  have hle : n ≤ 2 * m.step f 0 :=
    pay.trans (Nat.mul_le_mul_left _ ((z_mono f (show 1 ≤ 0+m.loss by
      have := m.range
      omega)).trans (m.bound f 0)))
  apply Nat.lt_of_mul_lt_mul_left (a := 2^(s+1))
  rw [← Nat.mul_pow]
  apply lt_of_le_of_lt _ (h.trans_le (Nat.pow_le_pow_left hle _))
  exact Nat.mul_le_mul_right p (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))

theorem join_coeff (K : Series) (one : K 0 = 1) (l r : Tree)
    (h : (join K one l r).series k ≤ p) : l.series k ≤ p ∧ r.series k ≤ p := by
  have h' := (conv_right K (conv l.series r.series) k).trans h
  rw [one, one_mul] at h'
  exact ⟨(Nat.le_mul_of_pos_right _ r.const_pos).trans ((conv_left _ _ k).trans h'),
    (Nat.le_mul_of_pos_left _ l.const_pos).trans ((conv_right _ _ k).trans h')⟩

/-- Amortize the number of spares by the remaining shift budget s-k.
A join can branch arbitrarily since its constant terms multiply. -/
theorem spare_budget (t : Tree) (ht : t.Truncated p s) (h : t.series k ≤ p) :
    p ^ t.spares ≤ (t.series 0)^((s+1)*(s-k)) := by
  induction t generalizing k with
  | unit _ _ _ _ | stop _ _ _ =>
    rw [spares, pow_zero]
    exact Nat.one_le_pow _ _ (Tree.const_pos _)
  | join K one l r hl hr =>
    obtain ⟨hl',hr'⟩ := join_coeff K one l r h
    rw [Truncated] at ht
    rw [spares, pow_add, series, conv_zero, one, one_mul, conv_zero, mul_pow]
    exact Nat.mul_le_mul (hl ht.1 hl') (hr ht.2 hr')
  | spare m c ih =>
    rw [Truncated] at ht
    have depth := ht.1.depth m h
    have h' := ih ht.2 ((m.retain c.series k).trans h)
    have hg := Nat.pow_le_pow_left (strict m c).le ((s+1)*(s-(k+m.loss)))
    rw [spares, pow_succ]
    apply (Nat.mul_le_mul (h'.trans hg) (ht.1.cost m).le).trans
    change (spare m c).series 0 ^ _ * (spare m c).series 0 ^ _ ≤ _
    rw [← pow_add, ← Nat.mul_succ]
    exact Nat.pow_le_pow_right (Tree.const_pos _) (Nat.mul_le_mul_left _ (by
      have := m.range
      omega))

theorem spare_count (t : Tree) (hp : 1 < t.series 0) (ht : t.Truncated (t.series 0) s) :
    t.spares ≤ (s+1)*s :=
  (Nat.pow_le_pow_iff_right hp).mp (by simpa using t.spare_budget ht (le_refl _))

theorem Bill.depth {t : Tree} {d n : ℕ} (bill : Bill t d n)
    (ht : t.Truncated p s) (h : t.series k ≤ p) : k+d ≤ s := by
  induction bill generalizing k with
  | here m _ =>
    rw [Truncated] at ht
    exact ht.1.depth m h
  | down m _ ih =>
    rw [Truncated] at ht
    rw [← Nat.add_assoc]
    exact ih ht.2 ((m.retain _ _).trans h)
  | left K one r _ ih =>
    rw [Truncated] at ht
    exact ih ht.1 (join_coeff K one _ r h).1
  | right K one l _ ih =>
    rw [Truncated] at ht
    exact ih ht.2 (join_coeff K one l _ h).2

/-- Inclusive shifts at least i allow only the i-th root of the free
ratio p/P in the charged length. This is the integer form, with i=1
and i=2 giving the two tiers. -/
theorem Bill.tier {t : Tree} {d n i : ℕ} (bill : Bill t d n)
    (ht : t.Truncated (t.series 0) s) (hi : i ≤ d) :
    t.weight * n^i ≤ t.series 0 * (2*s)^i := by
  have hd : d ≤ s := by simpa using bill.depth ht (le_refl _)
  by_cases small : n ≤ 2*s
  · exact Nat.mul_le_mul t.weight_le (Nat.pow_le_pow_left small _)
  have big : 0 < n := by omega
  have hfac := (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left hd d)
  have h := (charge bill).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (2^d) hfac))
  rw [Nat.mul_comm (s^d) _, ← mul_pow, Nat.mul_comm _ (t.series 0),
    ← Nat.add_sub_of_le hi, pow_add, pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right (h.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.le_of_not_ge small) _))) (pow_pos big _)

def stops : Tree → ℕ
  | .unit .. => 0
  | .stop .. => 1
  | .join _ _ l r => l.stops + r.stops
  | .spare _ c => c.stops

def exposedStops : Tree → ℕ
  | .unit .. | .spare .. => 0
  | .stop .. => 1
  | .join _ _ l r => l.exposedStops + r.exposedStops

theorem stops_count (t : Tree) : 2^t.stops ≤ t.weight := by
  induction t with
  | unit _ _ _ _ => exact le_rfl
  | stop _ low _ => simpa only [stops, pow_one, weight]
  | join _ _ _ _ hl hr =>
    rw [stops, weight, pow_add]
    exact Nat.mul_le_mul hl hr
  | spare _ _ ih => exact ih

/-- Sum the multiplicities of all possible small divisors. The divisor
used to witness a small stopped value can be the value itself. -/
def smallDivisors (N : ℕ) (count : ℕ → ℕ) :=
  ∑ q ∈ range N, if 2 ≤ q then count q else 0

theorem smallDivisors_add (N : ℕ) (u v : ℕ → ℕ) :
    smallDivisors N (fun q => u q + v q) =
    smallDivisors N u + smallDivisors N v := by
  unfold smallDivisors
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  split <;> simp

theorem smallDivisors_cost {N a : ℕ} {count : ℕ → ℕ}
    (low : 2 ≤ a) (small : a < N) (yes : 1 ≤ count a) :
    1 ≤ smallDivisors N count := by
  apply le_trans _ (single_le_sum (f := fun q => if 2 ≤ q then count q else 0)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr small))
  simpa [low]

theorem smallDivisors_bound {K : ℕ} (N : ℕ) {count : ℕ → ℕ}
    (h : ∀ q, 2 ≤ q → count q ≤ K) : smallDivisors N count ≤ N*K := by
  calc
    _ ≤ ∑ _ ∈ range N, K := sum_le_sum (fun q _ => by
      split
      · exact h q (by assumption)
      · exact Nat.zero_le _)
    _ = _ := by simp

def hitsCost (t : Tree) (N : ℕ) := smallDivisors N (fun q => t.hits q)
def directCost (t : Tree) (N : ℕ) := smallDivisors (N^2) (fun q => t.direct q)

theorem hitsCost_join (K : Series) (one : K 0 = 1) (l r : Tree) (N : ℕ) :
    (join K one l r).hitsCost N = l.hitsCost N + r.hitsCost N :=
  smallDivisors_add N (fun q => l.hits q) (fun q => r.hits q)

theorem directCost_join (K : Series) (one : K 0 = 1) (l r : Tree) (N : ℕ) :
    (join K one l r).directCost N = l.directCost N + r.directCost N :=
  smallDivisors_add _ (fun q => l.direct q) (fun q => r.direct q)

theorem all_cost (t : Tree) {N : ℕ} (hN : 1 ≤ N) :
    N^t.stops ≤ t.weight * N^(t.hitsCost N) := by
  induction t with
  | unit _ _ _ _ =>
    rw [stops, pow_zero, weight, one_mul]
    exact Nat.one_le_pow _ _ hN
  | stop B low pos =>
    rw [stops, pow_one, weight]
    by_cases h : N ≤ B 0
    · exact h.trans (Nat.le_mul_of_pos_right _ (pow_pos hN _))
    have h' : 1 ≤ (stop B low pos).hitsCost N :=
      smallDivisors_cost low (by omega) (by simp [hits])
    exact (show N ≤ N^((stop B low pos).hitsCost N) by
      simpa using Nat.pow_le_pow_right hN h').trans (Nat.le_mul_of_pos_left _ (by omega))
  | join K one l r hl hr =>
    rw [stops, weight, hitsCost_join, pow_add, pow_add, Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul hl hr
  | spare _ _ ih => exact ih

theorem visible_cost (t : Tree) {N : ℕ} (hN : 1 ≤ N) :
    N^(t.stops+t.exposedStops) ≤ t.weight * N^(t.hitsCost N + 2*t.directCost N) := by
  induction t with
  | unit _ _ _ _ =>
    rw [stops, exposedStops, zero_add, pow_zero, weight, one_mul]
    exact Nat.one_le_pow _ _ hN
  | stop B low pos =>
    rw [stops, exposedStops, weight]
    by_cases h : N^2 ≤ B 0
    · exact h.trans (Nat.le_mul_of_pos_right _ (pow_pos hN _))
    have h' : 1 ≤ (stop B low pos).directCost N :=
      smallDivisors_cost low (by omega) (by simp [direct])
    apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0 < B 0 by omega))
    exact Nat.pow_le_pow_right hN (by omega)
  | join K one l r hl hr =>
    rw [stops, exposedStops, weight, hitsCost_join, directCost_join, mul_add,
      Nat.add_add_add_comm, Nat.add_add_add_comm (l.hitsCost N), pow_add, pow_add N
        (l.hitsCost N + _), Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul hl hr
  | spare m c _ =>
    rw [exposedStops, add_zero]
    exact (all_cost _ hN).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN
      (Nat.le_add_right _ _)))

/-- Twice the effective number m₁ + m₂/2 of long lifts. -/
def mass (m : Mode) (c : Tree) :=
  c.stops + if m.loss = 1 then c.exposedStops else 0

/-- Integer cutoff bound. No prime number theorem or approximation of
the primorial is needed for the leading constant. -/
theorem cutoff (m : Mode) (c : Tree) {N : ℕ} (hN : 1 ≤ N)
    (hp : ((spare m c).series 0).Prime) :
    N^(mass m c) ≤ c.weight * N^(N*(2*(spare m c).spares)+2*N^2) := by
  have h₁ : c.hitsCost N ≤ N*(2*(spare m c).spares) :=
    smallDivisors_bound N (fun _ hq => (multiplicity m c hq hp).1)
  unfold mass
  split
  next h =>
    have h₂ : c.directCost N ≤ N^2*1 := smallDivisors_bound _ (fun q hq => by
      simpa [firstTier,h] using (multiplicity m c (q:=q) hq hp).2)
    exact (c.visible_cost hN).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (by omega)))
  next =>
    rw [add_zero]
    exact (c.all_cost hN).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (by omega)))

end Tree
end Quarter.Upper
