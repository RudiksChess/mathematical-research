import Joint.Hare

/- A lower bound for hare fertility, with no multiplicity restriction. -/
namespace Joint
open Fertility List Mode
noncomputable section
local notation "H" => score hare
variable {u v w : Word} {m : Nat}

private theorem subset_count {P Q : Word → Prop} {n r : Nat}
    (p : Counts P n) (q : Counts Q r) (h : ∀ x, P x → Q x) : n ≤ r := by
  classical
  obtain ⟨l, _, _, e⟩ := q
  obtain ⟨k,hk⟩ := count_exists (P := fun x => Q x ∧ ¬ P x) l
    (fun x hx => (e x).mpr hx.1)
  have hc := p.add hk (fun _ hp hx => hx.2 hp)
  have he : n + k = r := hc.unique ⟨l, by assumption, by assumption, by
    intro x
    rw [e]
    exact ⟨fun hq => if hp : P x then .inl hp else .inr ⟨hq,hp⟩,
      fun hx => hx.elim (h x) And.left⟩⟩
  omega

private theorem node_bound (l : Below u m) (r : Below v (m+1)) :
    H u * H v ≤ H (u ++ v ++ [m]) := by
  have c := (counts hare u).mul (counts hare v) (fun a b => a ++ m::b)
    (fun _ _ _ _ ha _ hc _ => marker (missing ha l) (missing hc l))
  apply subset_count c (counts hare _)
  rintro _ ⟨a,b,pa,pb,rfl⟩
  exact Pass.node pa pb l r

private theorem two_ends (l : Below w m) (hn : w ≠ []) :
    2 * H w ≤ H (w ++ [m]) := by
  have h : ∀ a b : Word, H (a ++ b) ≤ cuts H H a b := by
    intro a b
    induction b generalizing a with
    | nil => simp [cuts, empty]
    | cons x xs ih =>
      rw [cuts]
      exact Nat.le_trans (by simpa using ih (a ++ [x])) (Nat.le_add_left _ _)
  rw [binary hare _ _ l]
  cases w with
  | nil => contradiction
  | cons x xs =>
    have hh := h [x] xs
    simp only [singleton_append] at hh
    rw [cuts,nil_append,empty,Nat.one_mul]
    omega

private theorem edge_upper (a b : Word) : edge a b ≤ 1 := by
  unfold edge
  split
  · unfold cmp; split <;> first | omega | split <;> omega
  · decide

private theorem prefix_step (h : 0 < H w) (l : Below w (m+1))
    (lower : 2 ^ (bal w).toNat ≤ H w) :
    2 ^ (bal (w ++ [m])).toNat ≤ H (w ++ [m]) := by
  obtain ⟨i,p⟩ := positive.mp h
  cases p with
  | nil =>
    have hh := node_bound (m:=m) (u:=[]) (by simp [Below]) l
    simpa [bal,empty] using hh
  | @node a b u v x _ _ lu rv =>
    have hx : x < m+1 := l x (by simp)
    by_cases e : x = m
    · subst x
      have hh := node_bound (m:=m) (u:=[]) (by simp [Below]) l
      rw [empty,Nat.one_mul,nil_append] at hh
      have eq : bal (u ++ v ++ [m] ++ [m]) = bal (u ++ v ++ [m]) := by
        rw [bal_join,edge_pair]; simp [bal,cmp]
      rw [eq]
      exact Nat.le_trans lower hh
    · have sub : Below (u ++ v ++ [x]) m := by
        rw [below_append,below_append]
        exact ⟨⟨below_mono (b:=x) lu (by omega), below_mono (b:=x+1) rv (by omega)⟩,
          by simp [Below]; omega⟩
      have hh := two_ends sub (by simp)
      rw [bal_last sub (by simp)]
      apply Nat.le_trans _ hh
      apply Nat.le_trans _ (Nat.mul_le_mul_left 2 lower)
      rw [Nat.mul_comm, ← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A hare-positive target has at least two choices per unit of positive balance. -/
theorem hare_balance_bound (w : Word) (hp : 0 < H w) :
    2 ^ (bal w).toNat ≤ H w := by
  induction w using (measure (fun z : Word => z.length)).wf.induction with
  | h w ih =>
    have ih : ∀ a : Word, a.length < w.length → 0 < H a →
        2 ^ (bal a).toNat ≤ H a := ih
    obtain ⟨i,p⟩ := positive.mp hp
    cases p with
    | nil => simp [bal,empty]
    | @node a b u v m pa pb l r =>
      by_cases hn : 0 < H (u ++ v)
      · exact prefix_step hn (below_append.mpr ⟨below_mono (b:=m) l (by omega),r⟩)
          (ih _ (by simp) hn)
      have hu := positive.mpr ⟨_,pa⟩
      have hv := positive.mpr ⟨_,pb⟩
      have d := descend hu hv (Nat.eq_zero_of_not_pos hn)
      have bu := ih u (by simp) hu
      have bv := ih v (by simp; omega) hv
      apply Nat.le_trans _ (node_bound (m:=m) l r)
      apply Nat.le_trans _ (Nat.mul_le_mul bu bv)
      rw [← Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have hh := edge_upper (u ++ v) [m]
      rw [bal_join,bal_join u v,d]
      simp only [bal]
      omega

#print axioms hare_balance_bound

/-- The same bound holds simultaneously for every prefix, even an inadmissible one. -/
theorem hare_prefix_bound (w : Word) (hp : 0 < H w) :
    ∀ p s : Word, w = p ++ s → 2 ^ (bal p).toNat ≤ H w := by
  induction w using (measure (fun z : Word => z.length)).wf.induction with
  | h w ih =>
    have ih : ∀ a : Word, a.length < w.length → 0 < H a →
        ∀ p s : Word, a = p ++ s → 2 ^ (bal p).toNat ≤ H a := ih
    intro p s e
    obtain rfl | ⟨t,m,he⟩ := eq_nil_or_concat s
    · rw [append_nil] at e
      subst w
      exact hare_balance_bound _ hp
    rw [concat_eq_append] at he
    subst s
    rw [← append_assoc] at e
    subst w
    obtain ⟨i,pi⟩ := positive.mp hp
    obtain ⟨_,_,u,v,_,eq,pa,pb,l,r⟩ := invert pi
    have hu := positive.mpr ⟨_,pa⟩
    have hv := positive.mpr ⟨_,pb⟩
    have hw : Below (p ++ t) (m+1) := by
      rw [eq]
      exact below_append.mpr ⟨below_mono (b:=m) l (by omega),r⟩
    by_cases h : 0 < H (p ++ t)
    · have hh := node_bound (u:=[]) (by simp [Below]) hw
      rw [empty, Nat.one_mul, nil_append] at hh
      exact Nat.le_trans (ih _ (by simp) h p t rfl) hh
    have d := descend hu hv (by rw [← eq]; omega)
    have bu := ih u (by rw [eq]; simp) hu
    have bv := ih v (by rw [eq]; simp; omega) hv
    rw [eq]
    apply Nat.le_trans _ (node_bound (m:=m) l r)
    rcases append_eq_append_iff.mp eq with ⟨z,e1,e2⟩ | ⟨z,e1,e2⟩
    · have a := bu p z e1
      exact Nat.le_trans a (Nat.le_mul_of_pos_right _ hv)
    · subst p
      have a := hare_balance_bound u hu
      have b := bv z t e2
      apply Nat.le_trans _ (Nat.mul_le_mul a b)
      rw [← Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [bal_join]
      cases z with
      | nil => simp [bal]
      | cons x xs =>
        rw [e2] at d
        have de : edge u (x::xs) = -1 := by simpa [edge] using d
        omega

#print axioms hare_prefix_bound
end
end Joint
