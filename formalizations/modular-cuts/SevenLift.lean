import Std

/-!
# Finite derivative and quadratic certificates for the lift at seven

The input formulas are the Laurent expressions for aL₂′, aL₃′, aJ′ and
a²J″/2. All arithmetic below is in Fin 7. The final theorem supplies a
solution in four variables of prescribed sum and quadratic contribution,
with unequal first two derivatives. The analytic normalization and lifting
to arbitrary powers are separate mathematical arguments.

Rudik Rompich’s mathematical research project. Proof developed with OpenAI Codex.
-/

namespace Branch.SevenLift

abbrev F := Fin 7

def inv (q : F) : F := q^5

def sx (q : F) : F :=
  let i := inv q
  inv 48 * (2*q^2+6*i^2)

def sy (q : F) : F :=
  let i := inv q
  inv 64 * (q+2*i-4*q^2-12*i^2-3*i^3)

def sj (q : F) : F :=
  let i := inv q
  inv 5760 * (180*i^4-4*q^4-320*q^2-1200*i^2)

def beta (q : F) : F :=
  let i := inv q
  inv 5760 * (1800*i^2-6*q^4-160*q^2-450*i^4)

def slope (q : F) := (sx q, sy q)

theorem slopes : ∀ q : F, q ≠ 0 →
    q*inv q = 1 ∧ sj q = 0 ∧
    (((q=1 ∨ q=6) ∧ slope q = (6,5) ∧ beta q = 6) ∨
     ((q=2 ∨ q=5) ∧ slope q = (1,2) ∧ beta q = 0) ∨
     (q=3 ∧ slope q = (0,2) ∧ beta q = 1) ∨
     (q=4 ∧ slope q = (0,5) ∧ beta q = 1)) := by
  decide +kernel

def minor (a b c : F) :=
  (sx b-sx a)*(sy c-sy a) - (sx c-sx a)*(sy b-sy a)

theorem rank : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    slope a ≠ slope b → slope a ≠ slope c → slope b ≠ slope c →
    minor a b c ≠ 0 := by
  decide +kernel

#print axioms slopes
#print axioms rank

structure Four where
  t : F
  u : F
  v : F
  w : F

def centered (r : F) : Four :=
  match r.val with
  | 0 => ⟨0,1,2,4⟩
  | 1 => ⟨2,5,0,0⟩
  | 2 => ⟨1,6,0,0⟩
  | 3 => ⟨1,6,2,5⟩
  | 4 => ⟨3,4,0,0⟩
  | 5 => ⟨3,4,2,5⟩
  | _ => ⟨3,4,1,6⟩

def solve (α β s y : F) : Four :=
  let c := 2*s
  let q := centered ((y-α*s-4*β*c^2)*inv β)
  ⟨c+q.t,c+q.u,c+q.v,c+q.w⟩

def f (α β t : F) := α*t+β*t^2
def df (α β t : F) := α+2*β*t

set_option maxHeartbeats 2000000 in
theorem quadratic : ∀ α β s y : F, β ≠ 0 →
    let q := solve α β s y
    q.t+q.u+q.v+q.w = s ∧
    f α β q.t + f α β q.u + f α β q.v + f α β q.w = y ∧
    df α β q.t ≠ df α β q.u := by
  decide +kernel

theorem full_minor : ∀ u v d : F, u ≠ v → d ≠ 0 → (u-v)*d ≠ 0 := by
  decide +kernel

/- Subtract the first repeated column from the second. The remaining
   4×4 minor has determinant up to sign (df₁−df₂) times the 3×3 minor. -/
theorem lift_step (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : slope a ≠ slope b) (hac : slope a ≠ slope c) (hbc : slope b ≠ slope c)
    (hβ : beta a ≠ 0) (α s y : F) :
    ∃ q : Four, q.t+q.u+q.v+q.w = s ∧
      f α (beta a) q.t + f α (beta a) q.u + f α (beta a) q.v + f α (beta a) q.w = y ∧
      (df α (beta a) q.t - df α (beta a) q.u)*minor a b c ≠ 0 := by
  obtain ⟨hs,hy,hd⟩ := quadratic α (beta a) s y hβ
  exact ⟨_,hs,hy,full_minor _ _ _ hd (rank a b c ha hb hc hab hac hbc)⟩

#print axioms quadratic
#print axioms lift_step

end Branch.SevenLift
