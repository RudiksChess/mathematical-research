import DivisorGrowth
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-! The arithmetic lower bound. A box consists of one free odd parameter
and r pairs of odd parameters. No assumption of bounded multiplicity is used. -/

namespace EndpointLower
noncomputable section

abbrev Box (r k : ℕ) := Fin k × (Fin r → Fin k × Fin k)

theorem size (r k : ℕ) : Fintype.card (Box r k) = k^(2*r+1) := by
  rw [Fintype.card_prod, Fintype.card_pi_const, Fintype.card_prod, Fintype.card_fin,
    pow_succ',pow_mul,pow_two]

def tau (B : ℕ) := (Finset.range (B+1)).sup (fun n => n.divisors.card)

theorem tau_bound (s : ℕ) : ∃ C : ℕ, ∀ B : ℕ, tau B ^ s ≤ C * (B+1) := by
  obtain ⟨C,hC⟩ := DivisorGrowth.bound s
  refine ⟨C+1,fun B => ?_⟩
  obtain ⟨m,hm,he⟩ := Finset.sup_mem_of_nonempty
    (f:=fun n : ℕ => n.divisors.card) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero B))
  unfold tau
  rw [← he]
  by_cases hz : m = 0
  · subst m
    simp only [Nat.divisors_zero,Finset.card_empty]
    exact (Nat.pow_le_pow_left (Nat.zero_le 1) s).trans (by rw [one_pow]; exact Nat.mul_pos (by omega) (by omega))
  · exact (hC m (by omega)).trans (Nat.mul_le_mul (by omega) (Finset.mem_range.mp hm).le)

def rank (n d : ℕ) : ℕ :=
  if h : d ∈ n.divisors then (Fintype.equivFin ↥n.divisors ⟨d,h⟩).val else 0

theorem recover {n d e : ℕ} (hn : 0 < n) (hd : d ∣ n) (he : e ∣ n)
    (h : rank n d = rank n e) : d = e := by
  rw [rank,rank,dif_pos (Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩),
    dif_pos (Nat.mem_divisors.mpr ⟨he,hn.ne'⟩)] at h
  exact congrArg Subtype.val ((Fintype.equivFin ↥n.divisors).injective (Fin.ext h))

theorem small {n d B : ℕ} (hn : 0 < n) (hu : n ≤ B) (hd : d ∣ n) :
    rank n d < tau B := by
  have h := Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩
  rw [rank,dif_pos h]
  apply lt_of_lt_of_le (Fin.isLt _)
  rw [Fintype.card_coe]
  exact Finset.le_sup (f:=fun m : ℕ => m.divisors.card) (Finset.mem_range.mpr (by omega))

def oddParam {k : ℕ} (i : Fin k) := 2*i.val+1

variable {r k : ℕ} {S : Finset ℕ}

/-- Arithmetic data supplied by the word construction. The product formula
is weakened to divisibility, retaining the exact expression for each pair. -/
structure Family (r k : ℕ) (S : Finset ℕ) where
  M : Box r k → ℕ
  output : ∀ x, M x ∈ S
  pos : ∀ x, 0 < M x
  raw : ∀ x, oddParam x.1 + 2 ∣ M x
  P : Box r k → Fin r → ℕ
  β : Fin r → ℕ
  γ : Fin r → ℕ
  beta_pos : ∀ i, 0 < β i
  factor : ∀ x i, P x i ∣ M x
  formula : ∀ x i, 2*(P x i - γ i) =
    (oddParam (x.2 i).1 + 2) * (β i * (oddParam (x.2 i).1 + 2*oddParam (x.2 i).2 + 7))

namespace Family
variable (f : Family r k S)

def residual (x : Box r k) (i : Fin r) := 2*(f.P x i - f.γ i)

theorem res_pos (x : Box r k) (i : Fin r) : 0 < f.residual x i := by
  rw [residual,f.formula]
  exact Nat.mul_pos (by omega) (Nat.mul_pos (f.beta_pos _) (by omega))

theorem res_dvd (x : Box r k) (i : Fin r) : oddParam (x.2 i).1 + 2 ∣ f.residual x i := by
  rw [residual,f.formula]
  exact dvd_mul_right _ _

variable {B : ℕ} (bound : ∀ n ∈ S, n ≤ B)

include f bound in
theorem counting : k^(2*r+1) ≤ S.card * tau (2*B)^(2*r+1) := by
  have hu (x : Box r k) := bound _ (f.output x)
  have hv (x : Box r k) : f.M x ≤ 2*B := by have := hu x; omega
  have hw (x : Box r k) (i : Fin r) : f.residual x i ≤ 2*B := by
    have := (Nat.le_of_dvd (f.pos x) (f.factor x i)).trans (hu x)
    unfold residual
    omega
  let code : Box r k → ↥S × Box r (tau (2*B)) := fun x =>
    (⟨f.M x,f.output x⟩, ⟨_,small (f.pos x) (hv x) (f.raw x)⟩, fun i =>
      (⟨_,small (f.pos x) (hv x) (f.factor x i)⟩,
       ⟨_,small (f.res_pos x i) (hw x i) (f.res_dvd x i)⟩))
  have hi : Function.Injective code := by
    intro x y he
    have hm : f.M x = f.M y := congrArg (fun p => p.1.val) he
    apply Prod.ext
    · have e : rank (f.M x) (oddParam x.1 + 2) = rank (f.M y) (oddParam y.1 + 2) :=
        congrArg (fun p => p.2.1.val) he
      rw [← hm] at e
      have h := recover (f.pos x) (f.raw x) (hm.symm ▸ f.raw y) e
      unfold oddParam at h
      exact Fin.ext (by omega)
    · funext i
      have e : rank (f.M x) (f.P x i) = rank (f.M y) (f.P y i) :=
        congrArg (fun p => (p.2.2 i).1.val) he
      rw [← hm] at e
      have hp := recover (f.pos x) (f.factor x i) (hm.symm ▸ f.factor y i) e
      have hr : f.residual x i = f.residual y i := by rw [residual,residual,hp]
      have eq : rank (f.residual x i) (oddParam (x.2 i).1 + 2) =
          rank (f.residual y i) (oddParam (y.2 i).1 + 2) := congrArg (fun p => (p.2.2 i).2.val) he
      rw [← hr] at eq
      have ha := recover (f.res_pos x i) (f.res_dvd x i) (hr.symm ▸ f.res_dvd y i) eq
      have ha' := Nat.add_right_cancel ha
      rw [residual,residual,f.formula,f.formula,ha'] at hr
      have hb := Nat.eq_of_mul_eq_mul_left (f.beta_pos i) (Nat.eq_of_mul_eq_mul_left (by omega) hr)
      unfold oddParam at ha' hb
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have h := Fintype.card_le_of_injective code hi
  rwa [size,Fintype.card_prod,Fintype.card_coe,size] at h

/-- Quantifiers matter. The same C works for all sizes n, boxes k and
output sets S. Taking s arbitrarily large gives the subpower loss. -/
theorem power_bound (r s D : ℕ) :
    ∃ C : ℕ, ∀ {n k : ℕ} {S : Finset ℕ}, 0 < n → Family r k S →
      (∀ m ∈ S, m ≤ D * n^(2*r+1)) → k^((2*r+1)*s) ≤ S.card^s * (C*n) := by
  let d := 2*r+1
  obtain ⟨A,hA⟩ := tau_bound (d*s*d)
  let C := A*(2*D+1)
  refine ⟨C,?_⟩
  intro n k S hn fam hb
  have h := Nat.pow_le_pow_left (fam.counting hb) s
  rw [mul_pow, ← pow_mul, ← pow_mul] at h
  apply h.trans
  apply Nat.mul_le_mul_left
  apply le_of_pow_le_pow_left₀ (show d ≠ 0 by unfold d; omega) (Nat.zero_le _)
  rw [← pow_mul, mul_pow]
  apply (hA _).trans
  calc
    _ ≤ A*((2*D+1)*n^d) := by
      apply Nat.mul_le_mul_left
      rw [add_mul,one_mul,mul_assoc]
      exact Nat.add_le_add_left (Nat.pow_pos hn) _
    _ = C * n^d := by unfold C; rw [Nat.mul_assoc]
    _ ≤ C^d * n^d := Nat.mul_le_mul_right _ (Nat.le_self_pow (by unfold d; omega) _)
end Family
end
end EndpointLower
#print axioms EndpointLower.Family.counting
#print axioms EndpointLower.Family.power_bound
