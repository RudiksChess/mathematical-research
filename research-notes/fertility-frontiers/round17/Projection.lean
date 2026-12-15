import Std

/-! Discrete parts of the two projection arguments. Coordinates are indexed
    starting at zero. Integer slope and band parameters include all rational
    choices after a common rescaling. -/
namespace Projection

/-- The values of the group information straddle threshold t in this band. -/
def Cross (R : Int → Int → Int) (w b B t : Int) : Prop :=
  R w b < t ∧ t ≤ R w (b-B)

/-- Only nestedness and the coordinate range of the group enter this step. -/
structure Grid (R : Int → Int → Int) (lo hi : Int) : Prop where
  nested : ∀ w b b', b ≤ b' → R w b' ≤ R w b
  lower : ∀ w w' b, w ≤ w' → R w (b+hi*(w'-w)) ≤ R w' b
  upper : ∀ w w' b, w ≤ w' → R w' b ≤ R w (b+lo*(w'-w))

theorem band (R : Int → Int → Int) (lo hi w w' b b' B t : Int)
    (g : Grid R lo hi) (a : Cross R w b B t) (a' : Cross R w' b' B t)
    (ord : w ≤ w') :
    b-B-hi*(w'-w) < b' ∧ b' < b+B-lo*(w'-w) := by
  unfold Cross at *
  constructor
  · apply Classical.byContradiction
    intro h
    have := g.nested w (b'+hi*(w'-w)) (b-B) (by omega)
    have := g.lower w w' b' ord
    omega
  · apply Classical.byContradiction
    intro h
    have := g.nested w b (b'-B+lo*(w'-w)) (by omega)
    have := g.upper w w' (b'-B) ord
    omega

theorem simultaneous (L H : Int → Int → Int) (l i j h w w' b b' B t u : Int)
    (gL : Grid L l i) (gH : Grid H j h) (ord : w ≤ w')
    (a : Cross L w b B t) (a' : Cross L w' b' B t)
    (c : Cross H w b B u) (c' : Cross H w' b' B u) :
    (j-i)*(w'-w) < 2*B := by
  have := (band L l i w w' b b' B t gL a a' ord).1
  have := (band H j h w w' b b' B u gH c c' ord).2
  rw [Int.sub_mul]
  omega

/-- Action of taking one more shifted derivative in logarithmic coordinates. -/
def step (s : Int) (x : Nat → Int) : Nat → Int :=
  fun i => x (i+1) + s*x i

def shift (s : Int) (x : Nat → Int) : Nat → Nat → Int
  | 0 => x
  | n+1 => step s (shift s x n)

theorem commute (s : Int) (x : Nat → Int) (n : Nat) :
    shift s (step s x) n = shift s x (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step s (shift s (step s x) n) = step s (shift s x (n+1))
    rw [ih]

theorem triangular (s : Int) (x : Nat → Int) (k : Nat) :
    (∀ n ≤ k, shift s x n 0 = 0) ↔ (∀ n ≤ k, x n = 0) := by
  induction k generalizing x with
  | zero => simp [shift]
  | succ k ih =>
    constructor
    · intro h
      have hs : ∀ n ≤ k, step s x n = 0 :=
        (ih (step s x)).mp (fun n hn => by rw [commute]; exact h (n+1) (by omega))
      intro n hn
      induction n with
      | zero => exact h 0 (by omega)
      | succ n ind =>
        have z := hs n (by omega)
        simpa [step, ind (by omega)] using z
    · intro h n hn
      cases n with
      | zero => exact h 0 (by omega)
      | succ n =>
        rw [← commute]
        apply (ih (step s x)).mpr _ n (by omega)
        intro j hj
        simp [step, h j (by omega), h (j+1) (by omega)]

/-- x is the raw-moment difference. The padded moments of positive order
    vanish exactly on a line in the moment-curve direction. -/
theorem moment_line (s : Int) (x : Nat → Int) (k : Nat) :
    (∀ n ≤ k, shift s x (n+1) 0 = 0) ↔
    (∀ i ≤ k+1, x i = (-s)^i * x 0) := by
  simp only [← commute, triangular]
  constructor
  · intro h i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have a := h i (by omega)
      unfold step at a
      rw [ih (by omega)] at a
      rw [Int.pow_succ]
      grind
  · intro h i hi
    unfold step
    rw [h (i+1) (by omega), h i (by omega), Int.pow_succ]
    grind

/-- Cross-multiplication at two outputs with aligned first residues. -/
theorem divisor (a b c n m d e h : Int)
    (f : 2*b*d = a^2 + 3*b*a + n)
    (g : 2*c*e = a^2 + 3*c*a + m)
    (align : d - e = h*a) :
    a ∣ c*n - b*m := by
  refine ⟨2*b*c*h + (b-c)*a, ?_⟩
  grind

/-- Increasing information for nested residue classes (prime-power version). -/
structure Residues (R : Int → Int → Int) (lo hi : Int) : Prop where
  nested : ∀ w b b', b ≤ b' → R w b ≤ R w b'
  lower : ∀ w w' b, w ≤ w' → R w (b+lo*(w'-w)) ≤ R w' b
  upper : ∀ w w' b, w ≤ w' → R w' b ≤ R w (b+hi*(w'-w))

def Through (R : Int → Int → Int) (w b B t : Int) : Prop :=
  R w b < t ∧ t ≤ R w (b+B)

theorem residue_band (R : Int → Int → Int) (lo hi w w' b b' B t : Int)
    (g : Residues R lo hi) (a : Through R w b B t) (a' : Through R w' b' B t)
    (ord : w ≤ w') :
    b-B-hi*(w'-w) < b' ∧ b' < b+B-lo*(w'-w) := by
  unfold Through at *
  constructor
  · apply Classical.byContradiction
    intro h
    have := g.nested w (b'+B+hi*(w'-w)) b (by omega)
    have := g.upper w w' (b'+B) ord
    omega
  · apply Classical.byContradiction
    intro h
    have := g.nested w (b+B) (b'+lo*(w'-w)) (by omega)
    have := g.lower w w' b' ord
    omega

theorem residue_pair (L H : Int → Int → Int) (l i j h w w' b b' B t u : Int)
    (gL : Residues L l i) (gH : Residues H j h) (ord : w ≤ w')
    (a : Through L w b B t) (a' : Through L w' b' B t)
    (c : Through H w b B u) (c' : Through H w' b' B u) :
    (j-i)*(w'-w) < 2*B := by
  have := (residue_band L l i w w' b b' B t gL a a' ord).1
  have := (residue_band H j h w w' b b' B u gH c c' ord).2
  rw [Int.sub_mul]
  omega

/-- The restoration rule bounds orders even when a zero input order
    can jump to one after an admissible choice of the next shift. -/
theorem restore (v : Nat → Nat) (steps : Nat)
    (start : v 0 ≤ steps)
    (drop : ∀ i < steps, v i > 0 → v (i+1) + 1 = v i)
    (avoid : ∀ i < steps, v i = 0 → v (i+1) ≤ 1) :
    v steps ≤ 1 := by
  have bound : ∀ i ≤ steps, v i ≤ 1 ∨ v i + i ≤ steps := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have := ih (by omega)
      by_cases h : v i = 0
      · exact Or.inl (avoid i hi h)
      · have := drop i hi (by omega)
        omega
  have := bound steps (by omega)
  omega

#print axioms residue_band
#print axioms residue_pair
#print axioms restore
#print axioms band
#print axioms simultaneous
#print axioms commute
#print axioms triangular
#print axioms moment_line
#print axioms divisor

end Projection
