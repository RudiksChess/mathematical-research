import Lifts

namespace Threshold
open Joint Fertility Mode List
noncomputable section
variable {a b : Word} {m i j p q : Nat}

def Mass (a : Word) (i p : Nat) : Prop :=
  Lead (C H a) i p ∧ 2*p+a.length+i+1 ≤ 2*C H a (i+1)

theorem ps_mono {f : Nat → Nat} {i j : Nat} (h : i ≤ j) : ps f i ≤ ps f j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [ps]; omega

theorem twoTerm {f : Nat → Nat} {i j : Nat} (h : i+1 ≤ j) :
    f i + f (i+1) ≤ ps f j := by
  refine Nat.le_trans ?_ (ps_mono h)
  rw [ps]
  exact Nat.add_le_add_right ps_last _

theorem massWall (d : Wall hare a b) (na : a ≠ []) (nb : b ≠ [])
    (x : Mass a i p) (y : Mass b j q) : Mass (a ++ b) (i+j+1) (p*q) := by
  refine ⟨wallLead d na nb x.1 y.1, ?_⟩
  have cv := convLead x.1 y.1
  have z := wallSum d na nb (i+j+1)
  rw [ps,wallSum d na nb,cv.2.1] at z
  have lo : p * C H b (j+1) + C H a (i+1)*q ≤ conv (C H a) (C H b) (i+j+1) := by
    have h := twoTerm (f:=fun l => C H a l * C H b (i+j+1-l)) (i:=i)
      (j:=i+j+1) (by omega)
    dsimp only at h
    rw [show i+j+1-i=j+1 by omega,show i+j+1-(i+1)=j by omega,x.1.2.1,y.1.2.1] at h
    exact h
  have aa := Nat.mul_le_mul_right q x.2
  have bb := Nat.mul_le_mul_left p y.2
  have al := Nat.mul_le_mul_left (a.length+i+1) y.1.2.2
  have bl := Nat.mul_le_mul_right (b.length+j+1) x.1.2.2
  rw [show 2*p+a.length+i+1=2*p+(a.length+i+1) by omega, Nat.add_mul,
    Nat.mul_assoc, Nat.mul_assoc] at aa
  rw [show 2*q+b.length+j+1=2*q+(b.length+j+1) by omega, Nat.mul_add,
    Nat.mul_left_comm p 2, Nat.mul_left_comm p 2] at bb
  rw [Nat.mul_one] at al
  rw [Nat.one_mul] at bl
  rw [length_append]
  change p*q + C H (a++b) (i+j+1+1) = conv (C H a) (C H b) (i+j+1) at z
  omega

theorem spare (x : Mass a i p) {k : Nat} (h : i < k) :
    2 ≤ C H a k ∧ a.length ≤ 2*C H a k := by
  have e := incC hare a (show i+1 ≤ k by omega)
  have l := x.2
  have hp := x.1.2.2
  unfold H at *
  omega

theorem runExtra (h : Below a m) (x : Mass a i p) (k : Nat) :
    C H a (k+1) + k ≤ ps (fun j => C H (a ++ replicate (j+1) m) 0) k + i := by
  induction k with
  | zero =>
    rw [ps, show C H (a ++ replicate 1 m) 0 = C H a 1 from hare_root 1 h]
    simp
  | succ k ih =>
    rw [ps, show C H (a ++ replicate (k+1+1) m) 0 = C H a (k+1+1) from hare_root _ h]
    by_cases d : i ≤ k+1
    · have le := incC hare a d
      have e := x.1.2.1
      have hp := x.1.2.2
      unfold H at *
      omega
    · omega

theorem massRun (h : Below a m) (x : Mass a i p) (k : Nat) :
    ∃ l u, Mass (a ++ replicate (k+1) m) l u := by
  by_cases d : k+1 ≤ i
  · refine ⟨i-(k+1),p, leadH h x.1 _ d, ?_⟩
    rw [runH h, show i-(k+1)+(k+1)=i by omega,length_append,length_replicate]
    have := x.2
    omega
  · have z := spare x (show i < k+1 by omega)
    refine ⟨0,C H a (k+1), ⟨fun j hj => by omega, hare_root _ h, by omega⟩,?_⟩
    rw [runH h, Nat.zero_add, length_append,length_replicate]
    have le := incC hare a (show i+1 ≤ k+1+1 by omega)
    have e := runExtra h x k
    have g := x.2
    have hp := x.1.2.2
    unfold H at *
    omega
