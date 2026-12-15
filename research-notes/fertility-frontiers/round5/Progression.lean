import Joint.Reduction

namespace Joint.Progression
open Fertility List Mode
noncomputable section
local notation "H" => score hare
local notation "T" => score tortoise
set_option maxHeartbeats 1000000
variable {a b c : Word} {m n : Nat} {s : Mode}

-- Transfer all cuts strictly before a boundary. The extra summand on
-- the left cancels the duplicate cut at that boundary on the right.
theorem transfer {F : Score} {r : Nat} (L : Word)
    (h : ∀ x y : Word, a = x ++ y → y ≠ [] → F (y ++ b) = F y * r) :
    cuts F F L (a ++ b) + F (L ++ a) * F [] * r =
      cuts F F L a * r + cuts F F (L ++ a) b := by
  induction a generalizing L with
  | nil => simp [cuts,Nat.add_comm]
  | cons x xs ih =>
    have h0 := h [] (x::xs) rfl (by simp)
    have step := ih (L ++ [x]) (by
      intro u v e ne
      exact h (x::u) v (by rw [e,cons_append]) ne)
    rw [cons_append,cuts,← cons_append,h0,cuts,
      Nat.add_mul, ← Nat.mul_assoc, Nat.add_assoc, Nat.add_assoc]
    simpa only [append_assoc,singleton_append] using
      congrArg (fun k => F L * F (x::xs) * r + k) step

-- No proper positive prefix of the right part may be consumed on the left.
theorem finishCuts (s : Mode) (a : Word) (nb : b ≠ [])
    (dead : ∀ x y : Word, b = x ++ y → x ≠ [] → score s (a ++ x) = 0) :
    cuts (score s) (score s) a (b ++ [m]) =
      score s a * score s (b ++ [m]) + score s (a ++ b ++ [m]) := by
  cases b with
  | nil => contradiction
  | cons x xs =>
    rw [cons_append,cuts,← cons_append,cuts_skip]
    · rw [cuts,cuts,empty,Nat.mul_one,append_assoc a [x] xs,singleton_append,
          dead (x::xs) [] (append_nil _).symm (by simp),Nat.zero_mul,Nat.zero_add]
    · intro u v e
      rw [append_assoc]
      exact dead (x::u) v (by rw [e,cons_append]) (by simp)

theorem joinCuts (s : Mode) (nb : b ≠ [])
    (dead : ∀ x y : Word, b = x ++ y → x ≠ [] → score s (a ++ x) = 0)
    (tail : ∀ x y : Word, a = x ++ y → y ≠ [] →
      score s (y ++ (b ++ [m])) = score s y * score s b)
    (value : score s (a ++ b ++ [m]) = score s a * score s b)
    (hb : Below b m) :
    D (score s) (a ++ b ++ [m]) =
      D (score s) a * score s b + score s a * D (score s) b := by
  have e := transfer (F:=score s) [] tail
  rw [nil_append,empty,Nat.mul_one,finishCuts s a nb dead,← append_assoc,
    value,binary s _ _ hb] at e
  unfold D
  omega

theorem tortoiseJoin (ha : Below a m) (hb : Below b m) (nb : b ≠ []) :
    D T (a ++ [m] ++ b ++ [m]) =
      D T (a ++ [m]) * T b + T (a ++ [m]) * D T b := by
  apply joinCuts _ nb _ _ _ hb
  · intro x y e nx
    exact bad _ _ _ _ nx (below_append.mp (e ▸ hb : Below (x ++ y) m)).1
  · intro x y e ny
    obtain ⟨u,z,hu⟩ := (eq_nil_or_concat y).resolve_left ny
    rw [concat_eq_append] at hu
    subst y
    rw [← append_assoc] at e
    obtain ⟨e1,e2⟩ := append_inj' e rfl
    simp at e2
    subst z
    have h := (below_append.mp (e1 ▸ ha : Below (x ++ u) m)).2
    rw [← append_assoc,tortoise_gap h hb,binary tortoise _ _ h]
  · rw [tortoise_gap ha hb,binary tortoise _ _ ha]

theorem strictJoin (s : Mode) (ha : Below (a ++ [m]) n)
    (hb : Below b m) (nb : b ≠ []) :
    score s (a ++ [m] ++ b ++ [n]) = score s (a ++ [m]) * score s b ∧
    D (score s) (a ++ [m] ++ b ++ [n]) =
      D (score s) (a ++ [m]) * score s b + score s (a ++ [m]) * D (score s) b := by
  have mn := ha m (by simp)
  have hb' := below_mono hb (Nat.le_of_lt mn)
  have val (u : Word) (hu : Below (u ++ [m]) n) :
      score s (u ++ [m] ++ b ++ [n]) = score s (u ++ [m]) * score s b := by
    rw [binary s _ _ (below_append.mpr ⟨hu,hb'⟩)]
    have R := rules s (k:=2) (by decide)
    exact forced R _ m hb (guard_base R nb hb)
  refine ⟨val a ha, joinCuts _ nb ?_ ?_ (val a ha) hb'⟩
  · intro x y e nx
    exact bad _ _ _ _ nx (below_append.mp (e ▸ hb : Below (x ++ y) m)).1
  · intro x y e ny
    obtain ⟨u,z,hu⟩ := (eq_nil_or_concat y).resolve_left ny
    rw [concat_eq_append] at hu
    subst y
    have h := (below_append.mp (e ▸ ha : Below (x ++ (u ++ [z])) n)).2
    rw [← append_assoc] at e
    have e2 := (append_inj' e rfl).2
    simp at e2
    subst z
    rw [← append_assoc]
    exact val u h

theorem sharedJoin (ha : Below a m) (hb : Below b m)
    (nb : b ≠ []) (mn : m < n) :
    H (a ++ [m] ++ (b ++ [m]) ++ [n]) = H (a ++ [m]) * H (b ++ [m]) ∧
    D H (a ++ [m] ++ (b ++ [m]) ++ [n]) =
      D H (a ++ [m]) * H (b ++ [m]) + H (a ++ [m]) * D H (b ++ [m]) := by
  have hm : Below [m] n := by simpa [Below] using mn
  have hb' := below_append.mpr ⟨below_mono hb (Nat.le_of_lt mn),hm⟩
  have val (u : Word) (hu : Below u m) :
      H (u ++ [m] ++ (b ++ [m]) ++ [n]) = H (u ++ [m]) * H (b ++ [m]) := by
    have h := below_append.mpr ⟨below_mono hu (Nat.le_of_lt mn),hm⟩
    rw [binary hare _ _ (below_append.mpr ⟨h,hb'⟩),← append_assoc]
    exact (hare_cut hu hb nb).trans (by
      rw [binary hare _ _ hu,binary hare _ _ hb])
  refine ⟨val a ha, joinCuts _ (by simp) ?_ ?_ (val a ha) hb'⟩
  · intro x y e nx
    rcases eq_nil_or_concat y with hy | ⟨u,z,hy⟩
    · simp [hy] at e
      rw [← e,← append_assoc]
      exact hare_gap _ hb nb
    · rw [concat_eq_append] at hy
      rw [hy,← append_assoc] at e
      have e1 := (append_inj' e rfl).1
      exact bad _ _ _ _ nx (below_append.mp (e1 ▸ hb : Below (x ++ u) m)).1
  · intro x y e ny
    obtain ⟨u,z,hu⟩ := (eq_nil_or_concat y).resolve_left ny
    rw [concat_eq_append] at hu
    subst y
    rw [← append_assoc] at e
    obtain ⟨e1,e2⟩ := append_inj' e rfl
    simp at e2
    subst z
    rw [← append_assoc]
    exact val u (below_append.mp (e1 ▸ ha : Below (x ++ u) m)).2

theorem freshD (s : Mode) (ha : Below a m) (hb : Below a n) :
    D (score s) (a ++ [m]) = D (score s) (a ++ [n]) := by
  suffices aux : ∀ L u : Word, a = L ++ u →
      cuts (score s) (score s) L (u ++ [m]) =
      cuts (score s) (score s) L (u ++ [n]) from aux [] a rfl
  intro L u
  induction u generalizing L with
  | nil =>
    intro e
    simp at e
    subst L
    simp only [nil_append,cuts,(single m).one,(single n).one,binary s _ _ ha,binary s _ _ hb]
  | cons x xs ih =>
    intro e
    rw [cons_append,cons_append,cuts,cuts,← cons_append,← cons_append]
    rw [binary s _ _ (below_append.mp (e ▸ ha : Below (L ++ x::xs) m)).2,
        binary s _ _ (below_append.mp (e ▸ hb : Below (L ++ x::xs) n)).2,
        ih (L ++ [x]) (by simpa using e)]

private theorem prodEq {a b x y : Nat} (u : a = x) (v : b = y) :
    a*b = x*y := by rw [u,v]
private theorem sumEq {a b x y : Nat} (u : a = x) (v : b = y) :
    a+b = x+y := by rw [u,v]
private theorem zeroEq {a : Nat} (u : a = 0) (b : Nat) :
    a*b = 0 := by rw [u,Nat.zero_mul]

private theorem cert0 : H [4,3,1,2,3,4] = 0 :=
  hare_gap (m:=4) (b:=[3,1,2,3]) [] (by unfold Below; decide) (by decide)

private theorem cert1 : H [4,3,1,2,3] = 0 :=
  bad hare [] 4 [3,1,2,3] (by decide) (by unfold Below; decide)

private theorem cert2 : H [4,3,1,2] = 0 :=
  bad hare [] 4 [3,1,2] (by decide) (by unfold Below; decide)

private theorem cert3 : H [4,3,1] = 0 :=
  bad hare [] 4 [3,1] (by decide) (by unfold Below; decide)

private theorem cert4 : H [4,3] = 0 :=
  bad hare [] 4 [3] (by decide) (by unfold Below; decide)

private theorem cert5 : forest H 1 [] = 1 :=
  (prodEq (empty hare) (empty hare))

private theorem cert6 : H [4] = 1 :=
  Eq.trans (binary hare [] 4 (by unfold Below; decide)) cert5

private theorem cert7 : H [3,1,2,3] = 0 :=
  hare_gap (m:=3) (b:=[1,2]) [] (by unfold Below; decide) (by decide)

private theorem cert8 : H [3,1,2] = 0 :=
  bad hare [] 3 [1,2] (by decide) (by unfold Below; decide)

private theorem cert9 : H [3,1] = 0 :=
  bad hare [] 3 [1] (by decide) (by unfold Below; decide)

private theorem cert10 : H [3] = 1 :=
  Eq.trans (binary hare [] 3 (by unfold Below; decide)) cert5

private theorem cert11 : H [1] = 1 :=
  Eq.trans (binary hare [] 1 (by unfold Below; decide)) cert5

private theorem cert12 : H [1] = 1 :=
  Eq.trans (binary hare [] 1 (by unfold Below; decide)) cert5

private theorem cert13 : forest H 1 [1] = 2 :=
  (sumEq (prodEq (empty hare) cert12)
    (prodEq cert11 (empty hare)))

private theorem cert14 : H [1,2] = 2 :=
  Eq.trans (binary hare [1] 2 (by unfold Below; decide)) cert13

private theorem cert15 : H [2] = 1 :=
  Eq.trans (binary hare [] 2 (by unfold Below; decide)) cert5

private theorem cert16 : H [1,2] = 2 :=
  Eq.trans (binary hare [1] 2 (by unfold Below; decide)) cert13

private theorem cert17 : forest H 1 [1,2] = 5 :=
  (sumEq (prodEq (empty hare) cert16)
    (sumEq (prodEq cert11 cert15)
    (prodEq cert14 (empty hare))))

private theorem cert18 : H [1,2,3] = 5 :=
  Eq.trans (binary hare [1,2] 3 (by unfold Below; decide)) cert17

private theorem cert19 : H [3,1,2,3] = 0 :=
  hare_gap (m:=3) (b:=[1,2]) [] (by unfold Below; decide) (by decide)

private theorem cert20 : forest H 1 [3,1,2,3] = 5 :=
  (sumEq (prodEq (empty hare) cert19)
    (sumEq (prodEq cert10 cert18)
    (sumEq (zeroEq cert9 (forest H 0 [2,3]))
    (sumEq (zeroEq cert8 (forest H 0 [3]))
    (zeroEq cert7 (forest H 0 []))))))

private theorem cert21 : H [3,1,2,3,4] = 5 :=
  Eq.trans (binary hare [3,1,2,3] 4 (by unfold Below; decide)) cert20

private theorem cert22 : H [4,3,1,2,3,4] = 0 :=
  hare_gap (m:=4) (b:=[3,1,2,3]) [] (by unfold Below; decide) (by decide)

private theorem cert23 : forest H 1 [4,3,1,2,3,4] = 5 :=
  (sumEq (prodEq (empty hare) cert22)
    (sumEq (prodEq cert6 cert21)
    (sumEq (zeroEq cert4 (forest H 0 [1,2,3,4]))
    (sumEq (zeroEq cert3 (forest H 0 [2,3,4]))
    (sumEq (zeroEq cert2 (forest H 0 [3,4]))
    (sumEq (zeroEq cert1 (forest H 0 [4]))
    (zeroEq cert0 (forest H 0 []))))))))

private theorem cert24 : forest T 1 [] = 1 :=
  (prodEq (empty tortoise) (empty tortoise))

private theorem cert25 : T [1] = 1 :=
  Eq.trans (binary tortoise [] 1 (by unfold Below; decide)) cert24

private theorem cert26 : T [1] = 1 :=
  Eq.trans (binary tortoise [] 1 (by unfold Below; decide)) cert24

private theorem cert27 : forest T 1 [1] = 2 :=
  (sumEq (prodEq (empty tortoise) cert26)
    (prodEq cert25 (empty tortoise)))

private theorem cert28 : T [1,2] = 2 :=
  Eq.trans (binary tortoise [1] 2 (by unfold Below; decide)) cert27

private theorem cert29 : T [3,1,2,3] = 2 :=
  Eq.trans (tortoise_gap (a:=[]) (b:=[1,2]) (m:=3) (by unfold Below; decide) (by unfold Below; decide)) (prodEq cert24 cert28)

private theorem cert30 : T [4,3,1,2,3,4] = 2 :=
  Eq.trans (tortoise_gap (a:=[]) (b:=[3,1,2,3]) (m:=4) (by unfold Below; decide) (by unfold Below; decide)) (prodEq cert24 cert29)

private theorem cert31 : T [4,3,1,2,3] = 0 :=
  bad tortoise [] 4 [3,1,2,3] (by decide) (by unfold Below; decide)

private theorem cert32 : T [4,3,1,2] = 0 :=
  bad tortoise [] 4 [3,1,2] (by decide) (by unfold Below; decide)

private theorem cert33 : T [4,3,1] = 0 :=
  bad tortoise [] 4 [3,1] (by decide) (by unfold Below; decide)

private theorem cert34 : T [4,3] = 0 :=
  bad tortoise [] 4 [3] (by decide) (by unfold Below; decide)

private theorem cert35 : T [4] = 1 :=
  Eq.trans (binary tortoise [] 4 (by unfold Below; decide)) cert24

private theorem cert36 : T [3,1,2] = 0 :=
  bad tortoise [] 3 [1,2] (by decide) (by unfold Below; decide)

private theorem cert37 : T [3,1] = 0 :=
  bad tortoise [] 3 [1] (by decide) (by unfold Below; decide)

private theorem cert38 : T [3] = 1 :=
  Eq.trans (binary tortoise [] 3 (by unfold Below; decide)) cert24

private theorem cert39 : T [2] = 1 :=
  Eq.trans (binary tortoise [] 2 (by unfold Below; decide)) cert24

private theorem cert40 : T [1,2] = 2 :=
  Eq.trans (binary tortoise [1] 2 (by unfold Below; decide)) cert27

private theorem cert41 : forest T 1 [1,2] = 5 :=
  (sumEq (prodEq (empty tortoise) cert40)
    (sumEq (prodEq cert25 cert39)
    (prodEq cert28 (empty tortoise))))

private theorem cert42 : T [1,2,3] = 5 :=
  Eq.trans (binary tortoise [1,2] 3 (by unfold Below; decide)) cert41

private theorem cert43 : T [3,1,2,3] = 2 :=
  Eq.trans (tortoise_gap (a:=[]) (b:=[1,2]) (m:=3) (by unfold Below; decide) (by unfold Below; decide)) (prodEq cert24 cert28)

private theorem cert44 : forest T 1 [3,1,2,3] = 9 :=
  (sumEq (prodEq (empty tortoise) cert43)
    (sumEq (prodEq cert38 cert42)
    (sumEq (zeroEq cert37 (forest T 0 [2,3]))
    (sumEq (zeroEq cert36 (forest T 0 [3]))
    (prodEq cert29 (empty tortoise))))))

private theorem cert45 : T [3,1,2,3,4] = 9 :=
  Eq.trans (binary tortoise [3,1,2,3] 4 (by unfold Below; decide)) cert44

private theorem cert46 : T [4,3,1,2,3,4] = 2 :=
  Eq.trans (tortoise_gap (a:=[]) (b:=[3,1,2,3]) (m:=4) (by unfold Below; decide) (by unfold Below; decide)) (prodEq cert24 cert29)

private theorem cert47 : forest T 1 [4,3,1,2,3,4] = 13 :=
  (sumEq (prodEq (empty tortoise) cert46)
    (sumEq (prodEq cert35 cert45)
    (sumEq (zeroEq cert34 (forest T 0 [1,2,3,4]))
    (sumEq (zeroEq cert33 (forest T 0 [2,3,4]))
    (sumEq (zeroEq cert32 (forest T 0 [3,4]))
    (sumEq (zeroEq cert31 (forest T 0 [4]))
    (prodEq cert30 (empty tortoise))))))))

private theorem cert48 : H [4,3,1,2,3,4,5] = 5 :=
  Eq.trans (binary hare [4,3,1,2,3,4] 5 (by unfold Below; decide)) cert23

private theorem cert49 : H [3,1,2,3,4] = 5 :=
  Eq.trans (binary hare [3,1,2,3] 4 (by unfold Below; decide)) cert20

private theorem cert50 : H [1,2,3] = 5 :=
  Eq.trans (binary hare [1,2] 3 (by unfold Below; decide)) cert17

private theorem cert51 : H [3] = 1 :=
  Eq.trans (binary hare [] 3 (by unfold Below; decide)) cert5

private theorem cert52 : H [2] = 1 :=
  Eq.trans (binary hare [] 2 (by unfold Below; decide)) cert5

private theorem cert53 : forest H 1 [2] = 2 :=
  (sumEq (prodEq (empty hare) cert15)
    (prodEq cert52 (empty hare)))

private theorem cert54 : H [2,3] = 2 :=
  Eq.trans (binary hare [2] 3 (by unfold Below; decide)) cert53

private theorem cert55 : forest H 1 [1,2,3] = 14 :=
  (sumEq (prodEq (empty hare) cert18)
    (sumEq (prodEq cert11 cert54)
    (sumEq (prodEq cert14 cert51)
    (prodEq cert50 (empty hare)))))

private theorem cert56 : H [1,2,3,4] = 14 :=
  Eq.trans (binary hare [1,2,3] 4 (by unfold Below; decide)) cert55

private theorem cert57 : forest H 1 [3,1,2,3,4] = 24 :=
  (sumEq (prodEq (empty hare) cert21)
    (sumEq (prodEq cert10 cert56)
    (sumEq (zeroEq cert9 (forest H 0 [2,3,4]))
    (sumEq (zeroEq cert8 (forest H 0 [3,4]))
    (sumEq (zeroEq cert7 (forest H 0 [4]))
    (prodEq cert49 (empty hare)))))))

private theorem cert58 : H [3,1,2,3,4,5] = 24 :=
  Eq.trans (binary hare [3,1,2,3,4] 5 (by unfold Below; decide)) cert57

private theorem cert59 : H [4,3,1,2,3,4,5] = 5 :=
  Eq.trans (binary hare [4,3,1,2,3,4] 5 (by unfold Below; decide)) cert23

private theorem cert60 : forest H 1 [4,3,1,2,3,4,5] = 34 :=
  (sumEq (prodEq (empty hare) cert59)
    (sumEq (prodEq cert6 cert58)
    (sumEq (zeroEq cert4 (forest H 0 [1,2,3,4,5]))
    (sumEq (zeroEq cert3 (forest H 0 [2,3,4,5]))
    (sumEq (zeroEq cert2 (forest H 0 [3,4,5]))
    (sumEq (zeroEq cert1 (forest H 0 [4,5]))
    (sumEq (zeroEq cert0 (forest H 0 [5]))
    (prodEq cert48 (empty hare)))))))))

private theorem cert61 : T [4,3,1,2,3,4,5] = 13 :=
  Eq.trans (binary tortoise [4,3,1,2,3,4] 5 (by unfold Below; decide)) cert47

private theorem cert62 : T [5] = 1 :=
  Eq.trans (binary tortoise [] 5 (by unfold Below; decide)) cert24

private theorem cert63 : T [3,1,2,3,4] = 9 :=
  Eq.trans (binary tortoise [3,1,2,3] 4 (by unfold Below; decide)) cert44

private theorem cert64 : T [4] = 1 :=
  Eq.trans (binary tortoise [] 4 (by unfold Below; decide)) cert24

private theorem cert65 : T [1,2,3] = 5 :=
  Eq.trans (binary tortoise [1,2] 3 (by unfold Below; decide)) cert41

private theorem cert66 : T [3] = 1 :=
  Eq.trans (binary tortoise [] 3 (by unfold Below; decide)) cert24

private theorem cert67 : T [2] = 1 :=
  Eq.trans (binary tortoise [] 2 (by unfold Below; decide)) cert24

private theorem cert68 : forest T 1 [2] = 2 :=
  (sumEq (prodEq (empty tortoise) cert39)
    (prodEq cert67 (empty tortoise)))

private theorem cert69 : T [2,3] = 2 :=
  Eq.trans (binary tortoise [2] 3 (by unfold Below; decide)) cert68

private theorem cert70 : forest T 1 [1,2,3] = 14 :=
  (sumEq (prodEq (empty tortoise) cert42)
    (sumEq (prodEq cert25 cert69)
    (sumEq (prodEq cert28 cert66)
    (prodEq cert65 (empty tortoise)))))

private theorem cert71 : T [1,2,3,4] = 14 :=
  Eq.trans (binary tortoise [1,2,3] 4 (by unfold Below; decide)) cert70

private theorem cert72 : forest T 1 [3,1,2,3,4] = 34 :=
  (sumEq (prodEq (empty tortoise) cert45)
    (sumEq (prodEq cert38 cert71)
    (sumEq (zeroEq cert37 (forest T 0 [2,3,4]))
    (sumEq (zeroEq cert36 (forest T 0 [3,4]))
    (sumEq (prodEq cert29 cert64)
    (prodEq cert63 (empty tortoise)))))))

private theorem cert73 : T [3,1,2,3,4,5] = 34 :=
  Eq.trans (binary tortoise [3,1,2,3,4] 5 (by unfold Below; decide)) cert72

private theorem cert74 : T [4,3,1,2,3,4,5] = 13 :=
  Eq.trans (binary tortoise [4,3,1,2,3,4] 5 (by unfold Below; decide)) cert47

private theorem cert75 : forest T 1 [4,3,1,2,3,4,5] = 62 :=
  (sumEq (prodEq (empty tortoise) cert74)
    (sumEq (prodEq cert35 cert73)
    (sumEq (zeroEq cert34 (forest T 0 [1,2,3,4,5]))
    (sumEq (zeroEq cert33 (forest T 0 [2,3,4,5]))
    (sumEq (zeroEq cert32 (forest T 0 [3,4,5]))
    (sumEq (zeroEq cert31 (forest T 0 [4,5]))
    (sumEq (prodEq cert30 cert62)
    (prodEq cert61 (empty tortoise)))))))))

private theorem cert76 : H [7,7,6,5,6] = 0 :=
  bad hare [7] 7 [6,5,6] (by decide) (by unfold Below; decide)

private theorem cert77 : H [7,7,6,5] = 0 :=
  bad hare [7] 7 [6,5] (by decide) (by unfold Below; decide)

private theorem cert78 : H [7,7,6] = 0 :=
  bad hare [7] 7 [6] (by decide) (by unfold Below; decide)

private theorem cert79 : forest H 2 [] = 1 :=
  (prodEq (empty hare) cert5)

private theorem cert80 : H [7,7] = 1 :=
  Eq.trans (hare_root (w:=[]) (m:=7) 2 (by unfold Below; decide)) cert79

private theorem cert81 : H [6,5,6] = 0 :=
  hare_gap (m:=6) (b:=[5]) [] (by unfold Below; decide) (by decide)

private theorem cert82 : H [7] = 1 :=
  Eq.trans (binary hare [] 7 (by unfold Below; decide)) cert5

private theorem cert83 : H [7,6,5,6] = 0 :=
  bad hare [] 7 [6,5,6] (by decide) (by unfold Below; decide)

private theorem cert84 : H [7,7,6,5,6] = 0 :=
  bad hare [7] 7 [6,5,6] (by decide) (by unfold Below; decide)

private theorem cert85 : forest H 1 [7,7,6,5,6] = 0 :=
  (sumEq (prodEq (empty hare) cert84)
    (sumEq (prodEq cert82 cert83)
    (sumEq (prodEq cert80 cert81)
    (sumEq (zeroEq cert78 (forest H 0 [5,6]))
    (sumEq (zeroEq cert77 (forest H 0 [6]))
    (zeroEq cert76 (forest H 0 [])))))))

private theorem cert86 : H [7,7,6,5,6,8] = 0 :=
  Eq.trans (binary hare [7,7,6,5,6] 8 (by unfold Below; decide)) cert85

private theorem cert87 : H [6,5,6] = 0 :=
  hare_gap (m:=6) (b:=[5]) [] (by unfold Below; decide) (by decide)

private theorem cert88 : H [6,5] = 0 :=
  bad hare [] 6 [5] (by decide) (by unfold Below; decide)

private theorem cert89 : H [6] = 1 :=
  Eq.trans (binary hare [] 6 (by unfold Below; decide)) cert5

private theorem cert90 : H [5] = 1 :=
  Eq.trans (binary hare [] 5 (by unfold Below; decide)) cert5

private theorem cert91 : H [5] = 1 :=
  Eq.trans (binary hare [] 5 (by unfold Below; decide)) cert5

private theorem cert92 : forest H 1 [5] = 2 :=
  (sumEq (prodEq (empty hare) cert91)
    (prodEq cert90 (empty hare)))

private theorem cert93 : H [5,6] = 2 :=
  Eq.trans (binary hare [5] 6 (by unfold Below; decide)) cert92

private theorem cert94 : forest H 1 [6,5,6] = 2 :=
  (sumEq (prodEq (empty hare) cert81)
    (sumEq (prodEq cert89 cert93)
    (sumEq (zeroEq cert88 (forest H 0 [6]))
    (zeroEq cert87 (forest H 0 [])))))

private theorem cert95 : H [6,5,6,8] = 2 :=
  Eq.trans (binary hare [6,5,6] 8 (by unfold Below; decide)) cert94

private theorem cert96 : H [7,6,5,6] = 0 :=
  bad hare [] 7 [6,5,6] (by decide) (by unfold Below; decide)

private theorem cert97 : H [7,6,5] = 0 :=
  bad hare [] 7 [6,5] (by decide) (by unfold Below; decide)

private theorem cert98 : H [7,6] = 0 :=
  bad hare [] 7 [6] (by decide) (by unfold Below; decide)

private theorem cert99 : forest H 1 [7,6,5,6] = 0 :=
  (sumEq (prodEq (empty hare) cert83)
    (sumEq (prodEq cert82 cert81)
    (sumEq (zeroEq cert98 (forest H 0 [5,6]))
    (sumEq (zeroEq cert97 (forest H 0 [6]))
    (zeroEq cert96 (forest H 0 []))))))

private theorem cert100 : H [7,6,5,6,8] = 0 :=
  Eq.trans (binary hare [7,6,5,6] 8 (by unfold Below; decide)) cert99

private theorem cert101 : H [7,7,6,5,6,8] = 0 :=
  Eq.trans (binary hare [7,7,6,5,6] 8 (by unfold Below; decide)) cert85

private theorem cert102 : forest H 1 [7,7,6,5,6,8] = 2 :=
  (sumEq (prodEq (empty hare) cert101)
    (sumEq (prodEq cert82 cert100)
    (sumEq (prodEq cert80 cert95)
    (sumEq (zeroEq cert78 (forest H 0 [5,6,8]))
    (sumEq (zeroEq cert77 (forest H 0 [6,8]))
    (sumEq (zeroEq cert76 (forest H 0 [8]))
    (zeroEq cert86 (forest H 0 []))))))))

private theorem cert103 : T [7,7,6,5,6] = 0 :=
  bad tortoise [7] 7 [6,5,6] (by decide) (by unfold Below; decide)

private theorem cert104 : T [7,7,6,5] = 0 :=
  bad tortoise [7] 7 [6,5] (by decide) (by unfold Below; decide)

private theorem cert105 : T [7,7,6] = 0 :=
  bad tortoise [7] 7 [6] (by decide) (by unfold Below; decide)

private theorem cert106 : T [7,7] = 1 :=
  Eq.trans (tortoise_gap (a:=[]) (b:=[]) (m:=7) (by unfold Below; decide) (by unfold Below; decide)) (prodEq cert24 (empty tortoise))

private theorem cert107 : T [5] = 1 :=
  Eq.trans (binary tortoise [] 5 (by unfold Below; decide)) cert24

private theorem cert108 : T [6,5,6] = 1 :=
  Eq.trans (tortoise_gap (a:=[]) (b:=[5]) (m:=6) (by unfold Below; decide) (by unfold Below; decide)) (prodEq cert24 cert107)

private theorem cert109 : T [7] = 1 :=
  Eq.trans (binary tortoise [] 7 (by unfold Below; decide)) cert24

private theorem cert110 : T [7,6,5,6] = 0 :=
  bad tortoise [] 7 [6,5,6] (by decide) (by unfold Below; decide)

private theorem cert111 : T [7,7,6,5,6] = 0 :=
  bad tortoise [7] 7 [6,5,6] (by decide) (by unfold Below; decide)

private theorem cert112 : forest T 1 [7,7,6,5,6] = 1 :=
  (sumEq (prodEq (empty tortoise) cert111)
    (sumEq (prodEq cert109 cert110)
    (sumEq (prodEq cert106 cert108)
    (sumEq (zeroEq cert105 (forest T 0 [5,6]))
    (sumEq (zeroEq cert104 (forest T 0 [6]))
    (zeroEq cert103 (forest T 0 [])))))))

private theorem cert113 : T [7,7,6,5,6,8] = 1 :=
  Eq.trans (binary tortoise [7,7,6,5,6] 8 (by unfold Below; decide)) cert112

private theorem cert114 : T [7,7,6,5,6,8] = 1 :=
  Eq.trans (binary tortoise [7,7,6,5,6] 8 (by unfold Below; decide)) cert112

private theorem cert115 : T [6,5,6] = 1 :=
  Eq.trans (tortoise_gap (a:=[]) (b:=[5]) (m:=6) (by unfold Below; decide) (by unfold Below; decide)) (prodEq cert24 cert107)

private theorem cert116 : T [6,5] = 0 :=
  bad tortoise [] 6 [5] (by decide) (by unfold Below; decide)

private theorem cert117 : T [6] = 1 :=
  Eq.trans (binary tortoise [] 6 (by unfold Below; decide)) cert24

private theorem cert118 : forest T 1 [5] = 2 :=
  (sumEq (prodEq (empty tortoise) cert62)
    (prodEq cert107 (empty tortoise)))

private theorem cert119 : T [5,6] = 2 :=
  Eq.trans (binary tortoise [5] 6 (by unfold Below; decide)) cert118

private theorem cert120 : forest T 1 [6,5,6] = 4 :=
  (sumEq (prodEq (empty tortoise) cert108)
    (sumEq (prodEq cert117 cert119)
    (sumEq (zeroEq cert116 (forest T 0 [6]))
    (prodEq cert115 (empty tortoise)))))

private theorem cert121 : T [6,5,6,8] = 4 :=
  Eq.trans (binary tortoise [6,5,6] 8 (by unfold Below; decide)) cert120

private theorem cert122 : T [7,6,5,6] = 0 :=
  bad tortoise [] 7 [6,5,6] (by decide) (by unfold Below; decide)

private theorem cert123 : T [7,6,5] = 0 :=
  bad tortoise [] 7 [6,5] (by decide) (by unfold Below; decide)

private theorem cert124 : T [7,6] = 0 :=
  bad tortoise [] 7 [6] (by decide) (by unfold Below; decide)

private theorem cert125 : forest T 1 [7,6,5,6] = 1 :=
  (sumEq (prodEq (empty tortoise) cert110)
    (sumEq (prodEq cert109 cert108)
    (sumEq (zeroEq cert124 (forest T 0 [5,6]))
    (sumEq (zeroEq cert123 (forest T 0 [6]))
    (zeroEq cert122 (forest T 0 []))))))

private theorem cert126 : T [7,6,5,6,8] = 1 :=
  Eq.trans (binary tortoise [7,6,5,6] 8 (by unfold Below; decide)) cert125

private theorem cert127 : forest T 1 [7,7,6,5,6,8] = 7 :=
  (sumEq (prodEq (empty tortoise) cert113)
    (sumEq (prodEq cert109 cert126)
    (sumEq (prodEq cert106 cert121)
    (sumEq (zeroEq cert105 (forest T 0 [5,6,8]))
    (sumEq (zeroEq cert104 (forest T 0 [6,8]))
    (sumEq (zeroEq cert103 (forest T 0 [8]))
    (prodEq cert114 (empty tortoise))))))))

private theorem cert128 : H [7,7,6,5,6,8,9] = 2 :=
  Eq.trans (binary hare [7,7,6,5,6,8] 9 (by unfold Below; decide)) cert102

private theorem cert129 : H [6,5,6,8] = 2 :=
  Eq.trans (binary hare [6,5,6] 8 (by unfold Below; decide)) cert94

private theorem cert130 : H [5,6] = 2 :=
  Eq.trans (binary hare [5] 6 (by unfold Below; decide)) cert92

private theorem cert131 : H [6] = 1 :=
  Eq.trans (binary hare [] 6 (by unfold Below; decide)) cert5

private theorem cert132 : forest H 1 [5,6] = 5 :=
  (sumEq (prodEq (empty hare) cert93)
    (sumEq (prodEq cert90 cert131)
    (prodEq cert130 (empty hare))))

private theorem cert133 : H [5,6,8] = 5 :=
  Eq.trans (binary hare [5,6] 8 (by unfold Below; decide)) cert132

private theorem cert134 : forest H 1 [6,5,6,8] = 9 :=
  (sumEq (prodEq (empty hare) cert95)
    (sumEq (prodEq cert89 cert133)
    (sumEq (zeroEq cert88 (forest H 0 [6,8]))
    (sumEq (zeroEq cert87 (forest H 0 [8]))
    (prodEq cert129 (empty hare))))))

private theorem cert135 : H [6,5,6,8,9] = 9 :=
  Eq.trans (binary hare [6,5,6,8] 9 (by unfold Below; decide)) cert134

private theorem cert136 : H [7,6,5,6,8] = 0 :=
  Eq.trans (binary hare [7,6,5,6] 8 (by unfold Below; decide)) cert99

private theorem cert137 : forest H 1 [7,6,5,6,8] = 2 :=
  (sumEq (prodEq (empty hare) cert100)
    (sumEq (prodEq cert82 cert95)
    (sumEq (zeroEq cert98 (forest H 0 [5,6,8]))
    (sumEq (zeroEq cert97 (forest H 0 [6,8]))
    (sumEq (zeroEq cert96 (forest H 0 [8]))
    (zeroEq cert136 (forest H 0 [])))))))

private theorem cert138 : H [7,6,5,6,8,9] = 2 :=
  Eq.trans (binary hare [7,6,5,6,8] 9 (by unfold Below; decide)) cert137

private theorem cert139 : H [7,7,6,5,6,8,9] = 2 :=
  Eq.trans (binary hare [7,7,6,5,6,8] 9 (by unfold Below; decide)) cert102

private theorem cert140 : forest H 1 [7,7,6,5,6,8,9] = 15 :=
  (sumEq (prodEq (empty hare) cert139)
    (sumEq (prodEq cert82 cert138)
    (sumEq (prodEq cert80 cert135)
    (sumEq (zeroEq cert78 (forest H 0 [5,6,8,9]))
    (sumEq (zeroEq cert77 (forest H 0 [6,8,9]))
    (sumEq (zeroEq cert76 (forest H 0 [8,9]))
    (sumEq (zeroEq cert86 (forest H 0 [9]))
    (prodEq cert128 (empty hare)))))))))


theorem emptyD (s : Mode) : D (score s) [] = 1 := by simp [D,cuts,empty]

/-- An iterated shared-maximum wrapper, before its final fresh maximum. -/
theorem wrapped (k : Nat) :
    ∃ B : Word, Pack B 5 (9+k) ∧ B ≠ [] ∧ D H B = 2 ∧
      D H (B ++ [9+k]) = 15+4*k ∧ T B = 1 ∧ D T B = 7+2*k := by
  induction k with
  | zero =>
    refine ⟨[7,7,6,5,6,8],⟨by unfold From; decide,by unfold Below; decide,?_⟩,
      by decide,cert102,cert140,cert113,cert127⟩
    intro x
    by_cases h : x ∈ [7,7,6,5,6,8]
    · exact (show ∀ y ∈ [7,7,6,5,6,8], count y [7,7,6,5,6,8] ≤ 2 by decide) x h
    · rw [count_eq_zero_of_not_mem h]; decide
  | succ k ih =>
    obtain ⟨B,p,ne,h,h',t,t'⟩ := ih
    have e : Pack [] 5 5 := ⟨by simp [From],by simp [Below],by simp [Bounded]⟩
    have h0 : Below [] (9+k) := by simp [Below]
    have hm := p.high
    refine ⟨[] ++ [9+k] ++ B ++ [9+k],e.mark p (by omega) (by omega),
      by simp,?_,?_,?_,?_⟩
    · rw [hare_cut h0 hm ne,emptyD,h]
    · rw [append_assoc ([] ++ [9+k])]
      rw [(sharedJoin h0 hm ne (show 9+k < 9+(k+1) by omega)).2,
        nil_append,(single _).one,(single _).two,(binary hare _ _ hm).trans h,h']
      omega
    · rw [tortoise_gap h0 hm,emptyD,t]
    · rw [tortoiseJoin h0 hm ne,nil_append,(single _).one,(single _).two,t,t']
      omega

private def A : Word := [4,3,1,2,3,4]

theorem initialPack : Pack A 1 5 := by
  refine ⟨by unfold From A; decide,by unfold Below A; decide,?_⟩
  intro x
  by_cases h : x ∈ A
  · exact (show ∀ y ∈ A, count y A ≤ 2 by unfold A; decide) x h
  · rw [count_eq_zero_of_not_mem h]; decide

theorem initialCounts (m : Nat) (hm : 5 ≤ m) :
    H (A ++ [m]) = 5 ∧ D H (A ++ [m]) = 34 ∧
    T (A ++ [m]) = 13 ∧ D T (A ++ [m]) = 62 := by
  have a := initialPack.high
  have b := below_mono a hm
  exact ⟨(binary hare _ _ b).trans cert23, (freshD hare b a).trans cert60,
         (binary tortoise _ _ b).trans cert47, (freshD tortoise b a).trans cert75⟩

theorem central (k : Nat) :
    ∃ V : Word, Pack V 1 (9+k+1) ∧ ∀ m : Nat, 9+k+1 ≤ m →
      H (V ++ [m]) = 10 ∧ D H (V ++ [m]) = 143+20*k ∧
      T (V ++ [m]) = 153+26*k := by
  obtain ⟨B,p,ne,h,h',t,t'⟩ := wrapped k
  have g : 5 ≤ 9+k := by omega
  have a := below_mono initialPack.high g
  obtain ⟨q1,q2,q3,q4⟩ := initialCounts _ g
  refine ⟨A ++ [9+k] ++ B ++ [9+k],initialPack.mark p (by decide) g,?_⟩
  intro m hm
  have sh := sharedJoin a p.high ne (show 9+k < m by omega)
  refine ⟨?_,?_,?_⟩
  · rw [append_assoc (A ++ [9+k]) B,sh.1,q1,(binary hare _ _ p.high).trans h]
  · rw [append_assoc (A ++ [9+k]) B,sh.2,q2,q1,h',(binary hare _ _ p.high).trans h]
    omega
  · rw [binary tortoise _ _ (below_mono (initialPack.mark p (by decide) g).high hm)]
    change D T (A ++ [9+k] ++ B ++ [9+k]) = _
    rw [tortoiseJoin a p.high ne,q4,q3,t,t']
    omega

theorem packFinal (ha : Pack a 1 m) (hb : Pack b m n)
    (h : 1 ≤ m) (g : m ≤ n) :
    Pack (a ++ [n] ++ b ++ [n+1]) 1 (n+2) := by
  have p := ha.mark hb h g
  have q := (below_append.mp p.high).1
  refine ⟨?_,below_append.mpr ⟨below_mono q (by omega),by simp [Below]⟩,?_⟩
  · intro x hx
    rcases mem_append.mp hx with hx | hx
    · exact p.low _ (mem_append_left _ hx)
    · simp at hx; omega
  · intro x
    have w := p.bound x
    rw [count_append] at w ⊢
    by_cases e : n+1 = x
    · subst x
      rw [count_eq_zero_of_not_mem (fun hx => Nat.lt_irrefl _ (q _ hx))]
      simp
    · rw [count_eq_zero_of_not_mem (show x ∉ [n+1] by simp; omega)]
      omega

/-- Terminal adjustment by any binary cut sum f ≥ 2. -/
theorem adjust {k u v w : Nat} (ha : Pack a 1 k) (hk : 1 ≤ k)
    (counts : ∀ m : Nat, k ≤ m → H (a ++ [m]) = u ∧
      D H (a ++ [m]) = v ∧ T (a ++ [m]) = w)
    (f : Nat) (hf : 2 ≤ f) :
    Realizes (v + u*f) w := by
  obtain ⟨b,m,t,hi,lo,bd⟩ := block k hf
  have pb : Pack b k m := ⟨lo,hi,bd⟩
  have km := Nat.le_of_lt (pb.order t.ne)
  have p := packFinal ha pb hk km
  have ha' : Below (a ++ [m]) (m+1) :=
    below_append.mpr ⟨below_mono ha.high (by omega),by simp [Below]⟩
  obtain ⟨h,d,g⟩ := counts m km
  have r := realize_middle p (by simp)
  rw [(strictJoin hare ha' hi t.ne).2, (strictJoin tortoise ha' hi t.ne).1,
      d,h,g,t.one,t.one,t.two,Nat.mul_one,Nat.mul_one] at r
  exact r

/-- A two-parameter family of simultaneous hare and tortoise counts. -/
theorem family (k f : Nat) (hf : 2 ≤ f) :
    Realizes (143 + 20*k + 10*f) (153 + 26*k) := by
  obtain ⟨V,p,h⟩ := central k
  exact adjust p (by omega) h f hf

/-- Every term of the arithmetic progression is a double-occurrence diagonal. -/
theorem diagonal (j : Nat) : Realizes (283+130*j) (283+130*j) := by
  have h := family (5+5*j) (4+3*j) (by omega)
  rw [show 143 + 20*(5+5*j) + 10*(4+3*j) = 283+130*j by omega,
      show 153 + 26*(5+5*j) = 283+130*j by omega] at h
  exact h

#print axioms family
#print axioms diagonal
end
end Joint.Progression
