import Std

/-! Endpoint divisor tests for an ordinary lift of a multiset of positive
integer exponents. Every exponent is listed once per unit of multiplicity. -/
namespace Ledger
open List

def first (p : List Nat) := p.sum
def second (p : List Nat) := (p.map (fun x => x*x)).sum
def defect (l d : Nat) (p : List Nat) :=
  (p.map (fun x => (x-l)*(l+d-x))).sum

/-- B_j = z² + ... + z^(j+1). -/
def block (j : Nat) := (range j).map (fun i => i+2)
def ordinary (p : List Nat) := p.flatMap block

theorem block_linear (j : Nat) : 2*first (block j) = j*j+3*j := by
  unfold first block
  induction j with
  | zero => decide
  | succ j ih =>
    rw [range_succ,map_append,sum_append,Nat.mul_add,ih]
    simp only [map_cons,map_nil,sum_cons,sum_nil,Nat.add_zero]
    grind

theorem lift_count (p : List Nat) : (ordinary p).length = first p := by
  unfold ordinary first
  induction p with
  | nil => rfl
  | cons j p ih => simp [ih,block] at *

theorem lift_linear (p : List Nat) :
    2*first (ordinary p) = second p + 3*first p := by
  induction p with
  | nil => decide
  | cons j p ih =>
    change 2*(block j ++ ordinary p).sum = (j*j+second p)+3*(j+first p)
    rw [sum_append,Nat.mul_add]
    change 2*first (block j)+2*first (ordinary p) = _
    rw [block_linear,ih,Nat.mul_add]
    omega

def Inside (l d : Nat) (p : List Nat) := ∀ x ∈ p, l ≤ x ∧ x ≤ l+d

theorem line {x l d : Nat} (lo : l ≤ x) (hi : x ≤ l+d) :
    x*x+l*(l+d)+(x-l)*(l+d-x)=(2*l+d)*x := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le lo
  have hv : v ≤ d := by omega
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hv
  rw [show l+(v+w)-(l+v)=w by omega,Nat.add_sub_cancel_left]
  grind

theorem ledger {p : List Nat} {l d : Nat} (h : Inside l d p) :
    second p+p.length*l*(l+d)+defect l d p = (2*l+d)*first p := by
  induction p with
  | nil => simp [first,second,defect]
  | cons x p ih =>
    have z := h x mem_cons_self
    have q := line z.1 z.2
    have r := ih (fun y hy => h y (mem_cons_of_mem _ hy))
    change x*x+second p+(p.length+1)*l*(l+d)+
      ((x-l)*(l+d-x)+defect l d p) = (2*l+d)*(x+first p)
    rw [Nat.succ_mul,Nat.add_mul,Nat.mul_add (2*l+d)]
    omega

structure Spans (p : List Nat) (l d : Nat) : Prop where
  low : 0 < l
  wide : 0 < d
  left : l ∈ p
  right : l+d ∈ p
  bound : Inside l d p

variable {p q : List Nat} {l d j : Nat}

private theorem weak (h : Inside l d p) :
    p.length*l ≤ first p ∧ l*first p ≤ second p ∧ second p ≤ (l+d)*first p := by
  induction p with
  | nil => simp [first,second]
  | cons x p ih =>
    obtain ⟨lo,hi⟩ := h x mem_cons_self
    obtain ⟨a,b,c⟩ := ih (fun z hz => h z (mem_cons_of_mem _ hz))
    change (p.length+1)*l ≤ x+first p ∧ l*(x+first p) ≤ x*x+second p ∧
      x*x+second p ≤ (l+d)*(x+first p)
    rw [Nat.succ_mul,Nat.mul_add,Nat.mul_add]
    exact ⟨by omega,Nat.add_le_add (Nat.mul_le_mul_right _ lo) b,
      Nat.add_le_add (Nat.mul_le_mul_right _ hi) c⟩

theorem strict (h : Spans p l d) :
    p.length*l < first p ∧ l*first p < second p ∧ second p < (l+d)*first p := by
  have aux (x : Nat) (hx : x ∈ p) :
      ∃ r : List Nat, Inside l d r ∧ p.length = r.length+1 ∧
        first p = x+first r ∧ second p = x*x+second r := by
    obtain ⟨a,b,rfl⟩ := append_of_mem hx
    refine ⟨a++b,fun z hz => h.bound z (by simp at hz ⊢; grind),?_,?_,?_⟩
    · simp;omega
    · simp [first];omega
    · simp [second];omega
  obtain ⟨u,hu,len,one,two⟩ := aux (l+d) h.right
  obtain ⟨v,hv,_,one',two'⟩ := aux l h.left
  have hd : l < l+d := Nat.lt_add_of_pos_right h.wide
  obtain ⟨a,b,_⟩ := weak hu
  have c := (weak hv).2.2
  refine ⟨?_,?_,?_⟩
  · rw [len,one,Nat.succ_mul]
    omega
  · rw [one,two,Nat.mul_add]
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hd
      (Nat.lt_trans h.low hd)) b
  · rw [one',two',Nat.mul_add]
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hd h.low) c

def remainder (p : List Nat) := (2*first (ordinary p)) % (ordinary p).length
def index (p : List Nat) (l : Nat) := second p / first p - l

theorem remainder_eq (p : List Nat) : remainder p = second p % first p := by
  rw [remainder,lift_count,lift_linear,Nat.add_mul_mod_self_right]

theorem decompose (h : Spans p l d) :
    index p l < d ∧
    second p = first p*l + (first p*index p l + remainder p) ∧
    0 < first p*index p l + remainder p := by
  obtain ⟨a,b,c⟩ := strict h
  have pos : 0 < first p := Nat.lt_of_le_of_lt (Nat.zero_le _) a
  have lo := (Nat.le_div_iff_mul_le pos).mpr (Nat.le_of_lt b)
  have hi := (Nat.div_lt_iff_lt_mul pos).mpr c
  have e := Nat.mod_add_div (second p) (first p)
  rw [show second p / first p = l+index p l from by unfold index; omega,
    Nat.mul_add,← remainder_eq] at e
  rw [Nat.mul_comm l] at b
  exact ⟨by unfold index; omega, by omega, by omega⟩

theorem endpoint (h : Spans p l d) :
    (l+d)*(first p-p.length*l) =
      first p*index p l + remainder p + defect l d p := by
  have a := (strict h).1
  have b := (decompose h).2.1
  have c := ledger h.bound
  have eq : (2*l+d)*first p = first p*l + (l+d)*first p := by grind
  rw [Nat.mul_sub,Nat.mul_comm (l+d) (p.length*l)]
  omega

theorem divisor (h : Spans p l d) :
    0 < first p*index p l + remainder p + defect l d p ∧
    l+d ∣ first p*index p l + remainder p + defect l d p :=
  ⟨Nat.lt_of_lt_of_le (decompose h).2.2 (Nat.le_add_right _ _),⟨_,(endpoint h).symm⟩⟩

theorem zero_defect (g : ∀ x ∈ p, x = l ∨ x = l+d) : defect l d p = 0 := by
    unfold defect
    have aux (r : List Nat) (sub : r ⊆ p) :
        (r.map (fun x => (x-l)*(l+d-x))).sum = 0 := by
      induction r with
      | nil => rfl
      | cons x r ih =>
        rw [map_cons,sum_cons,ih (fun _ hz => sub (mem_cons_of_mem _ hz))]
        rcases g x (sub mem_cons_self) with rfl|rfl <;> simp
    exact aux p (fun _ hz => hz)

theorem sparse (h : Spans p l d) (g : ∀ x ∈ p, x = l ∨ x = l+d) :
    l+d ∣ first p*index p l + remainder p := by
  have eq := zero_defect g
  simpa [eq] using (divisor h).2

/-- This common remainder uses just the linear residue of the child. -/
theorem linear_record (p : List Nat) :
    remainder p = (first (ordinary p) % (ordinary p).length * 2) % (ordinary p).length := by
  rw [Nat.mod_mul_mod,remainder,Nat.mul_comm 2]

theorem mass_unique (h : Spans p l d) (g : Spans q l d)
    (a : first p = first q) (r : remainder p = remainder q)
    (i : index p l = index q l) (e : defect l d p = defect l d q) :
    p.length = q.length := by
  have hp := endpoint h
  rw [a,r,i,e,← endpoint g] at hp
  have pos := Nat.lt_of_lt_of_le h.low (Nat.le_add_right l d)
  have z := Nat.eq_of_mul_eq_mul_left pos hp
  have x := (strict h).1
  have y := (strict g).1
  exact Nat.eq_of_mul_eq_mul_right h.low (by omega)

private theorem counts (pos : 0 < d) (g : ∀ x ∈ p, x = l ∨ x = l+d) :
    count l p + count (l+d) p = p.length ∧
    p.length*l + count (l+d) p*d = first p := by
  induction p with
  | nil => simp [first]
  | cons x p ih =>
    obtain ⟨u,v⟩ := ih (fun y hy => g y (mem_cons_of_mem _ hy))
    have ev : l ≠ l+d := by omega
    rcases g x mem_cons_self with rfl | rfl
    · rw [count_cons_self,count_cons_of_ne ev,length_cons,Nat.succ_mul]
      change _ ∧ _ = _ + first p
      omega
    · rw [count_cons_self,count_cons_of_ne ev.symm,length_cons,Nat.succ_mul,Nat.succ_mul]
      change _ ∧ _ = _ + first p
      omega

theorem sparse_unique (h : Spans p l d) (g : Spans q l d)
    (a : first p = first q) (r : remainder p = remainder q)
    (i : index p l = index q l)
    (u : ∀ x ∈ p, x = l ∨ x = l+d) (v : ∀ x ∈ q, x = l ∨ x = l+d) :
    Perm p q := by
  have len := mass_unique h g a r i ((zero_defect u).trans (zero_defect v).symm)
  obtain ⟨hp,ep⟩ := counts h.wide u
  obtain ⟨hq,eq⟩ := counts h.wide v
  rw [len,a] at ep
  have t := Nat.eq_of_mul_eq_mul_right h.wide (Nat.add_left_cancel (ep.trans eq.symm))
  apply perm_iff_count.mpr
  intro x
  by_cases left : x = l
  · subst x
    omega
  by_cases right : x = l+d
  · exact right.symm ▸ t
  have xp : x ∉ p := fun y => (u x y).elim left right
  have xq : x ∉ q := fun y => (v x y).elim left right
  rw [count_eq_zero.mpr xp,count_eq_zero.mpr xq]

example : first [3,3,6] = 12 ∧ remainder [3,3,6] = 6 ∧
    index [3,3,6] 3 = 1 ∧ defect 3 3 [3,3,6] = 0 := by decide

example : first [3,4,6] = 13 ∧ defect 3 3 [3,4,6] = 2 ∧
    6 ∣ 13*index [3,4,6] 3 + remainder [3,4,6] + 2 := by decide

#print axioms lift_count
#print axioms lift_linear
#print axioms ledger
#print axioms strict
#print axioms decompose
#print axioms endpoint
#print axioms divisor
#print axioms sparse
#print axioms linear_record
#print axioms mass_unique
#print axioms sparse_unique

end Ledger
