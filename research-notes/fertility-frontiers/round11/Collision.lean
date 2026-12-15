import Joint

/-! Exact finite inequalities for histories with repeated residue records. -/
namespace Threshold.Collision
open Joint Fertility Mode List

abbrev Record := Nat × Nat

/-- Keep the last occurrence of each output, irrespective of its history. -/
def keys : List Record → List Record
  | [] => []
  | x :: xs => if x ∈ xs then keys xs else x :: keys xs

@[simp] theorem mem_keys {x : Record} {xs : List Record} : x ∈ keys xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [keys]
  | cons y ys ih =>
    by_cases h : y ∈ ys
    · simp [keys,h,ih]
      grind
    · simp [keys,h,ih]

theorem nodup_keys (xs : List Record) : (keys xs).Nodup := by
  induction xs with
  | nil => simp [keys]
  | cons y ys ih => by_cases h : y ∈ ys <;> simp [keys,h,ih]

/-- Each pair of positions with equal output is charged to the earlier position. -/
def collisions : List Record → Nat
  | [] => 0
  | x :: xs => count x xs + collisions xs

theorem loss (xs : List Record) : xs.length ≤ (keys xs).length + collisions xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · have := count_pos_iff.mpr h
      simp only [length_cons,keys,if_pos h,collisions]
      omega
    · simp only [length_cons,keys,if_neg h,collisions]
      omega

def total (ks : List Record) (f : Record → Nat) : Nat := (ks.map f).sum

@[simp] theorem total_nil (f : Record → Nat) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : Record) (xs : List Record) (f : Record → Nat) :
    total (x :: xs) f = f x + total xs f := by simp [total]

theorem update {ks : List Record} {x : Record} (nd : ks.Nodup) (hx : x ∈ ks)
    (f g : Record → Nat) (d : Nat) (same : ∀ y, x ≠ y → f y = g y)
    (inc : f x = g x + d) : total ks f = total ks g + d := by
  induction ks with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨hn,ht⟩ := nodup_cons.mp nd
    rcases mem_cons.mp hx with rfl | h
    · have eq : total ys f = total ys g := by
        unfold total
        rw [map_congr_left (fun z hz => same z (by grind))]
      rw [total_cons,total_cons,inc,eq]
      omega
    · rw [total_cons,total_cons,ih ht h,same y (by grind),Nat.add_assoc]

/-- Two moments over any duplicate-free covering set, including zero buckets. -/
theorem histogram (xs ks : List Record) (nd : ks.Nodup) (cover : xs ⊆ ks) :
    total ks (fun x => count x xs) = xs.length ∧
    total ks (fun x => count x xs * count x xs) = xs.length + 2 * collisions xs := by
  induction xs with
  | nil =>
    clear cover nd
    induction ks with
    | nil => simp [collisions]
    | cons k ks ih => simp_all [collisions]
  | cons x xs ih =>
    have hx := cover (mem_cons_self (a := x) (l := xs))
    obtain ⟨a,b⟩ := ih (fun _ h => cover (mem_cons_of_mem _ h))
    have p := update nd hx (fun y => count y (x::xs)) (fun y => count y xs) 1
      (fun _ ne => count_cons_of_ne ne) count_cons_self
    have q := update nd hx (fun y => count y (x::xs) * count y (x::xs))
      (fun y => count y xs * count y xs) (2 * count x xs + 1)
      (fun _ ne => by dsimp only; rw [count_cons_of_ne ne]) (by dsimp only; rw [count_cons_self]; grind)
    rw [p,q,a,b,length_cons,collisions]
    omega

private theorem amgm (a b : Nat) : 2*a*b ≤ a*a+b*b := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have : 2*a*(a+d) + d*d = a*a + (a+d)*(a+d) := by grind
    omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have : 2*(b+d)*b + d*d = (b+d)*(b+d) + b*b := by grind
    omega

private theorem line (a b d h f : Nat) (hh : h ∣ d) :
    2*a*b*d*f ≤ a*a*d*(d/h) + b*b*(h*(f*f)) := by
  have e := Nat.mul_div_cancel' hh
  calc
    2*a*b*d*f = 2*a*b*(h*(d/h))*f := by rw [e]
    _ = h * (2*(a*(d/h))*(b*f)) := by grind
    _ ≤ h * ((a*(d/h))*(a*(d/h)) + (b*f)*(b*f)) :=
      Nat.mul_le_mul_left _ (amgm _ _)
    _ = a*a*(h*(d/h))*(d/h) + b*b*(h*(f*f)) := by grind
    _ = _ := by rw [e]

theorem cauchy (ks : List Record) (f h : Record → Nat) (d : Nat)
    (divs : ∀ x ∈ ks, h x ∣ d) :
    d * (total ks f * total ks f) ≤
      total ks (fun x => d / h x) * total ks (fun x => h x * (f x * f x)) := by
  let a := total ks f
  let b := total ks (fun x => d / h x)
  let c := total ks (fun x => h x * (f x * f x))
  have aux (ys : List Record) (hy : ys ⊆ ks) :
      2*a*b*d*total ys f ≤ a*a*d*total ys (fun x => d / h x) +
        b*b*total ys (fun x => h x * (f x * f x)) := by
    induction ys with
    | nil => simp
    | cons x xs ih =>
      have u := line a b d (h x) (f x) (divs x (hy mem_cons_self))
      have v := ih (fun _ he => hy (mem_cons_of_mem x he))
      simp only [total_cons,Nat.mul_add]
      omega
  have q : 2*a*b*d*a ≤ a*a*d*b + b*b*c := aux ks (fun _ he => he)
  change d * (a*a) ≤ b*c
  by_cases hb : b = 0
  · have ha : a = 0 ∨ d = 0 := by
      by_cases hd : d = 0
      · exact Or.inr hd
      apply Or.inl
      cases ks with
      | nil => rfl
      | cons x xs =>
        have dv := divs x mem_cons_self
        have e := Nat.mul_div_cancel' dv
        have zz : d / h x = 0 := by
          have h0 : total (x::xs) (fun z => d / h z) = 0 := hb
          rw [total_cons] at h0
          exact (Nat.add_eq_zero_iff.mp h0).1
        rw [zz,Nat.mul_zero] at e
        exact (hd e.symm).elim
    rcases ha with ha|ha <;> simp [ha]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hb)
  have e : 2*a*b*d*a = a*a*d*b + b*(d*(a*a)) := by grind
  have g : b*b*c = b*(b*c) := by grind
  omega

/-- Sum of reciprocal scores, with common denominator d. -/
def mass (d : Nat) (ks : List Record) := total ks (fun x => d / x.1)

theorem floor_mass {ks : List Record} {y d : Nat}
    (cap : ∀ x ∈ ks, x.1 ≤ y) (divs : ∀ x ∈ ks, x.1 ∣ d) :
    d * ks.length ≤ mass d ks * y := by
  unfold mass
  induction ks with
  | nil => simp
  | cons x xs ih =>
    have p := ih (fun u hu => cap u (mem_cons_of_mem _ hu))
      (fun u hu => divs u (mem_cons_of_mem _ hu))
    have q := Nat.mul_le_mul_left (d/x.1) (cap x mem_cons_self)
    rw [Nat.div_mul_cancel (divs x mem_cons_self)] at q
    rw [length_cons,Nat.mul_succ,total_cons,Nat.add_mul]
    omega

theorem upper_moment {ks : List Record} {y : Nat} (cap : ∀ x ∈ ks, x.1 ≤ y)
    (f : Record → Nat) : total ks (fun x => x.1 * f x) ≤ y * total ks f := by
  induction ks with
  | nil => simp
  | cons x xs ih =>
    rw [total_cons,total_cons,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (cap x mem_cons_self))
      (ih (fun z hz => cap z (mem_cons_of_mem _ hz)))

theorem finite_criterion (xs : List Record) (y d : Nat)
    (cap : ∀ x ∈ xs, x.1 ≤ y) (divs : ∀ x ∈ xs, x.1 ∣ d) :
    let ks := keys xs
    let u := xs.length
    let c := collisions xs
    let w := mass d ks
    d * (u - c) ≤ w * y ∧
    d * (u * u) ≤ w * total ks (fun x => x.1 * (count x xs * count x xs)) ∧
    d * (u * u) ≤ w * (y * (u + 2*c)) := by
  have cap' : ∀ x ∈ keys xs, x.1 ≤ y := fun x h => cap x (mem_keys.mp h)
  have div' : ∀ x ∈ keys xs, x.1 ∣ d := fun x h => divs x (mem_keys.mp h)
  have lower := Nat.mul_le_mul_left d (Nat.sub_le_iff_le_add.mpr (loss xs))
  have h := cauchy (keys xs) (fun x => count x xs) Prod.fst d div'
  obtain ⟨p,q⟩ := histogram xs (keys xs) (nodup_keys xs) (fun _ h => mem_keys.mpr h)
  rw [p] at h
  have t := upper_moment cap' (fun x => count x xs * count x xs)
  rw [q] at t
  exact ⟨Nat.le_trans lower (floor_mass cap' div'),h,
    Nat.le_trans h (Nat.mul_le_mul_left _ t)⟩

/-- The common denominator y!, defined locally to use only Lean's core library. -/
def denom : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*denom n

theorem denom_pos (y : Nat) : 0 < denom y := by
  induction y with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem denom_dvd {b y : Nat} (hb : 0 < b) (hy : b ≤ y) : b ∣ denom y := by
  induction y with
  | zero => omega
  | succ n ih =>
    rw [denom]
    by_cases h : b = n+1
    · rw [h]
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

noncomputable section

local notation "H" => score hare
local notation "T" => score tortoise

def Good (y : Nat) (w : Word) : Prop :=
  Bounded 2 w ∧ 2 ≤ H w ∧ H w ≤ y ∧ 0 < T w ∧ w.length ≤ 2 * H w

def record (w : Word) : Record := (H w, D H w % H w)

def InFamily (y : Nat) (x : Record) : Prop :=
  ∃ w : Word, Good y w ∧ Nat.gcd (H w) (D H w) = 1 ∧ x = record w

/-- There is one word per history. Histories need not yield different words. -/
def survivors (ws : List Word) : List Record :=
  (ws.filter (fun w => Nat.gcd (H w) (D H w) == 1)).map record

theorem in_family {ws : List Word} {y : Nat} (ok : ∀ w ∈ ws, Good y w)
    {x : Record} (hx : x ∈ survivors ws) : InFamily y x := by
  obtain ⟨w,hw,e⟩ := mem_map.mp hx
  obtain ⟨hw,hu⟩ := mem_filter.mp hw
  exact ⟨w,ok w hw,eq_of_beq hu,e.symm⟩

/-- Produce a finite duplicate-free subfamily witnessing all three lower bounds. -/
theorem word_criterion (ws : List Word) (y : Nat) (ok : ∀ w ∈ ws, Good y w) :
    let xs := survivors ws
    let u := xs.length
    let c := collisions xs
    ∃ ks : List Record, ks.Nodup ∧ (∀ x, x ∈ ks ↔ x ∈ xs) ∧
      (∀ x ∈ ks, InFamily y x) ∧
      denom y * (u - c) ≤ mass (denom y) ks * y ∧
      denom y * (u * u) ≤ mass (denom y) ks *
        total ks (fun x => x.1 * (count x xs * count x xs)) ∧
      denom y * (u * u) ≤ mass (denom y) ks * (y * (u + 2*c)) := by
  refine ⟨keys (survivors ws),nodup_keys _,fun _ => mem_keys,
    fun _ hx => in_family ok (mem_keys.mp hx),finite_criterion _ _ _ ?_ ?_⟩
  · intro x hx
    obtain ⟨w,hw,_,rfl⟩ := in_family ok hx
    exact hw.2.2.1
  · intro x hx
    obtain ⟨w,hw,_,rfl⟩ := in_family ok hx
    exact denom_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) hw.2.1) hw.2.2.1

end

/-! Arithmetic of a final ordinary (d=0) or doubled (d=1) lift. -/

def tri : Nat → Nat
  | 0 => 0
  | s+1 => tri s + (s+1)

theorem twice_tri (s : Nat) : 2 * tri s = s * (s+1) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [tri,Nat.mul_add,ih]; grind

def lastH (b D s : Nat) := D + s*b

def lastD (b D E s d : Nat) :=
  lastH b D s + E + s*D + b*tri s + d*b

def gap (u v : Nat) := (u - v) + (v - u)

theorem last_identity (b D E s d : Nat) :
    2*b*lastD b D E s d + D*(D+b) =
      lastH b D s * (lastH b D s + 3*b) + 2*b*(E+d*b) := by
  have h : 2*b*(b*tri s) = b*b*(s*(s+1)) := by rw [← twice_tri]; grind
  unfold lastD lastH
  rw [Nat.mul_add,Nat.mul_add,h]
  grind

private theorem divides_gap {a q u v y k : Nat} (h : y + v = a*q + u)
    (hk : k ∣ a) : k ∣ y ↔ k ∣ gap u v := by
  have d : k ∣ a*q := Nat.dvd_mul_right_of_dvd hk _
  unfold gap
  rcases Nat.le_total v u with e | e
  · have eq : y = a*q + (u-v) := by omega
    rw [eq, Nat.sub_eq_zero_of_le e, Nat.add_zero, Nat.dvd_add_right d]
  · have eq : y + (v-u) = a*q := by omega
    rw [Nat.sub_eq_zero_of_le e,Nat.zero_add]
    rw [← eq] at d
    exact ⟨fun hy => (Nat.dvd_add_right hy).mp d,fun hz => (Nat.dvd_add_left hz).mp d⟩

theorem last_gcd_scaled (b D E s d : Nat) :
    Nat.gcd (lastH b D s) (2*b*lastD b D E s d) =
      Nat.gcd (lastH b D s) (gap (2*b*(E+d*b)) (D*(D+b))) := by
  have e := last_identity b D E s d
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((divides_gap e (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((divides_gap e (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))

private theorem cancel_coprime {a m : Nat} (h : Nat.gcd a m = 1) (n : Nat) :
    Nat.gcd a (m*n) = Nat.gcd a n := by
  apply Nat.dvd_antisymm
  · have z := Nat.gcd_dvd_gcd_of_dvd_left (m*n) (Nat.dvd_mul_right a n)
    rw [Nat.gcd_mul_right,h,Nat.one_mul] at z
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) z
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) _)

theorem last_gcd (b D E s d : Nat) (h : Nat.gcd (lastH b D s) (2*b) = 1) :
    Nat.gcd (lastH b D s) (lastD b D E s d) =
      Nat.gcd (lastH b D s) (gap (2*b*(E+d*b)) (D*(D+b))) := by
  rw [← cancel_coprime h,last_gcd_scaled]

/-- Two triples and one singleton. Here U−C = 1, but the support has size 3. -/
example :
    let xs : List Record := [(2,1),(3,1),(2,1),(3,2),(2,1),(3,1),(3,1)]
    collisions xs = 6 ∧ (keys xs).length = 3 ∧
    mass (denom 3) (keys xs) = 7 ∧
    total (keys xs) (fun x => List.count x xs * List.count x xs) = 19 ∧
    total (keys xs) (fun x => x.1 * (List.count x xs * List.count x xs)) = 48 := by
  decide

/-- Both modes at the parent z²+z³. The doubled shift loses coprimality. -/
example :
    lastH 2 5 2 = 9 ∧ lastD 2 5 9 2 0 = 34 ∧ lastD 2 5 9 2 1 = 36 ∧
    Nat.gcd 9 34 = 1 ∧ Nat.gcd 9 36 = 9 := by decide

/-- Dropping the coprimality hypothesis from last_gcd would be invalid. -/
example :
    Nat.gcd (lastH 3 9 3) (lastD 3 9 19 3 0) ≠
      Nat.gcd (lastH 3 9 3) (gap (2*3*19) (9*(9+3))) := by decide

/-- Absolute cross difference of the two shift-invariant rational constants. -/
def determinant (b D E d c F G e : Nat) :=
  gap (c*(2*b*(E+d*b)) + b*(F*(F+c))) (b*(2*c*(G+e*c)) + c*(D*(D+b)))

theorem collision_gcd_dvd {a b D E s d c F G t e : Nat}
    (ha : lastH b D s = a) (hc : lastH c F t = a)
    (hit : lastD b D E s d % a = lastD c F G t e % a) :
    a * Nat.gcd b c ∣ determinant b D E d c F G e := by
  have l := last_identity b D E s d
  have r := last_identity c F G t e
  rw [ha] at l
  rw [hc] at r
  obtain ⟨i,j,h⟩ := Nat.mod_eq_mod_iff.mp hit
  let p := c*(a+3*b)+2*b*c*i
  let q := b*(a+3*c)+2*b*c*j
  have eq : a*p + (c*(2*b*(E+d*b)) + b*(F*(F+c))) =
      a*q + (b*(2*c*(G+e*c)) + c*(D*(D+b))) := by
    unfold p q
    grind
  unfold determinant
  rw [show ∀ x y, gap x y = gap y x from fun _ _ => Nat.add_comm _ _]
  have dp : Nat.gcd b c ∣ p := Nat.dvd_add
    (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right b c) _)
    (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right b c) _) _)
  have dq : Nat.gcd b c ∣ q := Nat.dvd_add
    (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left b c) _)
    (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right b c) _) _)
  rw [← Nat.mul_one (a*q)] at eq
  exact (divides_gap eq (Nat.mul_dvd_mul_left a dq)).mp (Nat.mul_dvd_mul_left a dp)

private theorem gap_mod (a x y : Nat) : a ∣ gap x y ↔ x % a = y % a := by
  rcases Nat.le_total x y with e|e
  · unfold gap
    rw [Nat.sub_eq_zero_of_le e,Nat.zero_add]
    constructor
    · rintro ⟨k,h⟩
      apply Nat.mod_eq_mod_iff.mpr
      exact ⟨k,0,by rw [Nat.mul_comm k]; omega⟩
    · intro h
      obtain ⟨i,j,e'⟩ := Nat.mod_eq_mod_iff.mp h
      rw [show y-x = i*a-j*a by omega]
      exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
  · unfold gap
    rw [Nat.sub_eq_zero_of_le e,Nat.add_zero]
    constructor
    · rintro ⟨k,h⟩
      apply Nat.mod_eq_mod_iff.mpr
      exact ⟨0,k,by rw [Nat.mul_comm k]; omega⟩
    · intro h
      obtain ⟨i,j,e'⟩ := Nat.mod_eq_mod_iff.mp h
      rw [show x-y = j*a-i*a by omega]
      exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)

def testGap (a b D E d c F G e : Nat) :=
  gap (c*(a*a+2*b*(E+d*b)) + b*(F*(F+c))) (b*(a*a+2*c*(G+e*c)) + c*(D*(D+b)))

theorem collision_iff {a b D E s d c F G t e : Nat}
    (ha : lastH b D s = a) (hc : lastH c F t = a) (hb : 0 < b) (hp : 0 < c) :
    lastD b D E s d % a = lastD c F G t e % a ↔
    2*b*c*a ∣ testGap a b D E d c F G e := by
  have l := last_identity b D E s d
  have r := last_identity c F G t e
  rw [ha] at l
  rw [hc] at r
  have eq : c*(a*a+2*b*(E+d*b)) + b*(F*(F+c)) + 2*b*c*lastD c F G t e =
      b*(a*a+2*c*(G+e*c)) + c*(D*(D+b)) + 2*b*c*lastD b D E s d := by grind
  have z : testGap a b D E d c F G e =
      2*b*c * gap (lastD b D E s d) (lastD c F G t e) := by
    unfold testGap gap
    rw [Nat.mul_add (2*b*c), Nat.mul_sub, Nat.mul_sub]
    omega
  rw [z,← gap_mod]
  exact ⟨Nat.mul_dvd_mul_left _,Nat.dvd_of_mul_dvd_mul_left
    (Nat.mul_pos (Nat.mul_pos (by decide) hb) hp)⟩

#print axioms nodup_keys
#print axioms loss
#print axioms histogram
#print axioms cauchy
#print axioms finite_criterion
#print axioms denom_pos
#print axioms word_criterion
#print axioms last_identity
#print axioms last_gcd_scaled
#print axioms last_gcd
#print axioms collision_gcd_dvd
#print axioms collision_iff

end Threshold.Collision
