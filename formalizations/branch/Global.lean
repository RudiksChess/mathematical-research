import Lift
import Mathlib.Data.Nat.Factorization.Induction

/-! Local-to-global assembly for fixed correction count. -/
namespace Branch

theorem Reach.pair {R S : Type} [CommRing R] [CommRing S]
    {n : ℕ} {a b : R} {c d : S} (u : Reach n a b) (v : Reach n c d) :
    Reach n (a,c) (b,d) := by
  induction u generalizing c d with
  | nil => cases v; exact .nil
  | cons x y eq _ ih =>
    cases v with
    | cons z w eq' rest =>
      exact Reach.cons (x,z) (y,w) (Prod.ext eq eq') (ih rest)

def LocalAt (r m : ℕ) (H V : ZMod m) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ f : ZMod m →+* ZMod p, Regular r (f H) (f V)

theorem LocalAt.down {r m d : ℕ} {H V : ZMod m} (u : LocalAt r m H V)
    (f : ZMod m →+* ZMod d) : LocalAt r d (f H) (f V) :=
  fun p hp g => u p hp (g.comp f)

theorem LocalAt.power {r p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hc : (p^n).Coprime 6) {H V : ZMod (p^n)}
    (hH : IsUnit H) (u : LocalAt r (p^n) H V) : Regular r H V := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n
      revert H V
      rw [show p^(0+1)=p by simp]
      intro H V hH u
      exact u p hp (RingHom.id _)
    letI : NeZero p := ⟨hp.ne_zero⟩
    have hd := Nat.pow_dvd_pow p (show n ≤ n+1 by omega)
    let f := ZMod.castHom hd (ZMod (p^n))
    have h₂ : IsUnit (2 : ZMod (p^(n+1))) := by
      have h' := hc.symm.of_dvd_left (show 2 ∣ 6 by decide)
      simpa using (ZMod.isUnit_iff_coprime 2 (p^(n+1))).mpr h'
    exact Regular.lift (thick_zmod p n (by omega)) h₂ hH
      (ih (by omega) (hc.of_dvd_left hd) (hH.map f) (u.down f))

theorem local_global {r m : ℕ} (hr : 2 ≤ r) (hm : 1 < m) (hc : m.Coprime 6)
    {H V : ZMod m} (hH : IsUnit H) (u : LocalAt r m H V) : Reach r H V := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero | one => omega
  | prime_pow p n hp hn => exact (LocalAt.power hp hn hc hH u).toReach hr
  | coprime a b ha hb co iha ihb =>
    let e := ZMod.chineseRemainder co
    let f := (RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom
    let g := (RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom
    have A := iha ha hc.coprime_mul_right (hH.map f) (u.down f)
    have B := ihb hb hc.coprime_mul_left (hH.map g) (u.down g)
    have out : Reach r (e H) (e V) := A.pair B
    simpa using out.map e.symm.toRingHom

private def project {m : ℕ} (p : ℕ) (a : ZMod m) (b : ZMod p) : ZMod p :=
  if d : p ∣ m then ZMod.castHom d (ZMod p) a else b

private theorem project_unit {p m : ℕ} {a : ZMod m} (ha : IsUnit a) :
    IsUnit (project p a 1) := by
  unfold project
  split
  · exact ha.map _
  · exact isUnit_one

private theorem project_eq {p m : ℕ} (f : ZMod m →+* ZMod p)
    (a : ZMod m) (b : ZMod p) : project p a b = f a := by
  have d : p ∣ m := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast f, (ZMod.natCast_eq_zero_iff m m).mpr (dvd_refl _), map_zero]
  rw [project,dif_pos d,RingHom.ext_zmod (ZMod.castHom d (ZMod p)) f]

def PrimeCoverage : Prop := ∀ p : ℕ, p.Prime → 11 ≤ p →
  ∀ H v : ZMod p, IsUnit H → Regular 7 H v

theorem Regular.extend {R : Type} [CommRing R] {r : ℕ} {H V : R} (h : Regular 7 H V)
    (hr : 7 ≤ r) : Regular r H V := by
  induction r, hr using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.pad (by omega)

theorem universal_of_good (sup : PrimeCoverage) {r c : ℕ} (hr : 7 ≤ r)
    (good : Good r c) : Universal r c := by
  intro m hm hc H v hH
  let V := 48 * v
  obtain ⟨j,jc,jr,g5,g7⟩ := good (project 5 H 1) (project 5 V 0)
    (project 7 H 1) (project 7 V 0) (project_unit hH) (project_unit hH)
  refine ⟨j,jc,jr,local_global (by omega) hm hc hH ?_⟩
  intro p hp f
  change Regular r (f H) (f (V - 96 * (j : ZMod m)))
  rw [map_sub,map_mul f 96,map_ofNat f 96,map_natCast]
  by_cases h : 11 ≤ p
  · exact (sup p hp h _ _ (hH.map f)).extend hr
  have hd : p ∣ m := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast f, (ZMod.natCast_eq_zero_iff m m).mpr (dvd_refl _), map_zero]
  have pc := hc.of_dvd_left hd
  have small : p=5 ∨ p=7 := by
    have e : ∀ q : Fin 11, Nat.Prime q.val → q.val.Coprime 6 → q.val=5 ∨ q.val=7 := by decide
    exact e ⟨p,by omega⟩ hp pc
  rcases small with rfl | rfl
  · simpa only [project_eq f] using g5
  · simpa only [project_eq f] using g7

theorem Universal.more {r c a b : ℕ} (u : Universal r c) (ha : r ≤ a) (hb : c ≤ b) :
    Universal a b := by
  intro m hm hc H v hH
  obtain ⟨j,jc,jr,ok⟩ := u m hm hc H v hH
  refine ⟨j,jc.trans hb,jr.trans ha,?_⟩
  clear jr u
  induction a, ha using Nat.le_induction with
  | base => exact ok
  | succ _ _ ih => exact ih.pad
end Branch
