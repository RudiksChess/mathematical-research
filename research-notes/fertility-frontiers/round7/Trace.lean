import Joint

namespace Threshold

/-- A convenient common majorant for the tortoise count of a short word. -/
def growth (p : Nat) : Nat := (2*p+1)^(2*p+1)

theorem growth_mono {p r : Nat} (h : p ≤ r) : growth p ≤ growth r := by
  unfold growth
  have e : 2*p+1 ≤ 2*r+1 := by omega
  exact Nat.le_trans (Nat.pow_le_pow_left e _) (Nat.pow_le_pow_right (by omega) e)

theorem growth_pos (p : Nat) : 0 < growth p := Nat.pow_pos (by omega)

namespace FactorList

theorem prod_append (as bs : List Nat) :
    (as ++ bs).foldr (· * ·) 1 = as.foldr (· * ·) 1 * bs.foldr (· * ·) 1 := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih,Nat.mul_assoc]

theorem length_bound {as : List Nat} (ha : ∀ a ∈ as, 2 ≤ a) :
    as.length + 1 ≤ as.foldr (· * ·) 1 := by
  induction as with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    obtain ⟨h,ht⟩ := List.forall_mem_cons.mp ha
    have bound := Nat.mul_le_mul h (ih ht)
    simp only [List.length_cons,List.foldr_cons]
    omega

theorem pos {as : List Nat} {p : Nat} (ha : ∀ a ∈ as, 2 ≤ a)
    (hp : as.foldr (· * ·) 1 = p) : 0 < p := by
  have := length_bound ha
  omega

end FactorList

/-- Keep the first k - 1 factors and combine the remaining nonempty suffix. -/
theorem groupFactors {as : List Nat} {k : Nat} (ha : ∀ a ∈ as, 2 ≤ a)
    (hk : 1 ≤ k) (hlen : k ≤ as.length) :
    ∃ bs : List Nat, bs.length = k ∧ (∀ b ∈ bs, 2 ≤ b) ∧
      bs.foldr (· * ·) 1 = as.foldr (· * ·) 1 := by
  induction k generalizing as with
  | zero => omega
  | succ k ih =>
    by_cases e : k = 0
    · subst k
      have hb := FactorList.length_bound ha
      refine ⟨[as.foldr (· * ·) 1],rfl,?_,by simp⟩
      simpa using (show 2 ≤ as.foldr (· * ·) 1 by omega)
    · cases as with
      | nil => simp at hlen
      | cons a as =>
        obtain ⟨h,ht⟩ := List.forall_mem_cons.mp ha
        obtain ⟨bs,hl,hb,hp⟩ := ih ht (by omega) (Nat.le_of_succ_le_succ hlen)
        exact ⟨a::bs,by simp [hl],List.forall_mem_cons.mpr ⟨h,hb⟩,by simp [hp]⟩

/-- The four coordinates are the leading orders for hare and tortoise,
followed by the corresponding leading coefficients. -/
inductive Trace : Nat → Nat → Nat → Nat → Prop where
  | const : Trace 0 0 1 1
  | forced {h t p q i j r w} :
      Trace h t p q → Trace i j r w →
      Trace (h+i+1) (t+j+1) (p*r) (q*w)
  | freshFull {h t p q a w} :
      Trace h t p q → 1 ≤ a → a ≤ h → (1 ≤ t → w = q) →
      Trace (h-a) (t-1) p w
  | freshSpare {t p q} : 2 ≤ p → Trace 0 t p q
  | gapFull {h t p q i j r w b} :
      Trace h t p q → Trace i j r w → 1 ≤ b → b ≤ i →
      Trace (h+(i-b)+1) (t+j) (p*r) (q*w)
  | gapSpare {h t p q j r w} :
      Trace h t p q → 2 ≤ r → (j = 0 → w ≤ growth r) →
      Trace (h+1) (t+j) (p*r) (q*w)

namespace Trace

/-- A stronger size bound with the actual number of factors as exponent
is preserved by multiplication without losing a factor at the unit. -/
def Cert (h t p q : Nat) : Prop :=
  ∃ as : List Nat, (∀ a ∈ as, 2 ≤ a) ∧ as.foldr (· * ·) 1 = p ∧
    h ≤ t + as.length ∧ (h = t + as.length → q ≤ (growth p)^as.length)

private theorem combine {h t p q i j r w H T : Nat}
    (left : Cert h t p q) (right : Cert i j r w)
    (ineq : H + t + j ≤ T + h + i) :
    Cert H T (p*r) (q*w) := by
  obtain ⟨as,ha,hp,hl,he⟩ := left
  obtain ⟨bs,hb,hr,bl,be⟩ := right
  have pp := FactorList.pos ha hp
  have pr := FactorList.pos hb hr
  refine ⟨as ++ bs,?_,by rw [FactorList.prod_append,hp,hr],?_,?_⟩
  · intro a hmem
    exact (List.mem_append.mp hmem).elim (ha a) (hb a)
  · rw [List.length_append]
    omega
  · rw [List.length_append,Nat.pow_add]
    intro hs
    apply Nat.mul_le_mul
    · exact Nat.le_trans (he (by omega))
        (Nat.pow_le_pow_left (growth_mono (Nat.le_mul_of_pos_right p pr)) _)
    · exact Nat.le_trans (be (by omega))
        (Nat.pow_le_pow_left (growth_mono (Nat.le_mul_of_pos_left r pp)) _)

theorem certificate {h t p q : Nat} (a : Trace h t p q) : Cert h t p q := by
  induction a with
  | const => exact ⟨[],by simp,rfl,by decide,by simp⟩
  | forced _ _ left right => exact combine left right (by omega)
  | freshFull _ ha hb same ih =>
    obtain ⟨as,hs,hp,hl,he⟩ := ih
    refine ⟨as,hs,hp,by omega,fun e => ?_⟩
    rw [same (by omega)]
    exact he (by omega)
  | @freshSpare t p q hp =>
    exact ⟨[p],by simpa using hp,by simp,by simp,by simp⟩
  | gapFull _ _ hb hi left right => exact combine left right (by omega)
  | @gapSpare h t p q j r w _ hr eligible ih =>
    have right : Cert 1 j r w := by
      refine ⟨[r],by simpa using hr,by simp,by simp,?_⟩
      intro e
      simp only [List.length_singleton] at e
      simpa using eligible (by omega)
    exact combine ih right (by omega)

/-- Existence of a factorization controlling the order difference and
a uniform upper bound for the tortoise coefficient in the equality case. -/
theorem invariant {h t p q : Nat} (a : Trace h t p q) :
    ∃ as : List Nat, (∀ x ∈ as, 2 ≤ x) ∧ as.foldr (· * ·) 1 = p ∧
      h ≤ t + as.length ∧ (h = t + as.length → q ≤ (growth p)^p) := by
  obtain ⟨as,ha,hp,hl,he⟩ := a.certificate
  have bound := FactorList.length_bound ha
  exact ⟨as,ha,hp,hl,fun e =>
    Nat.le_trans (he e) (Nat.pow_le_pow_right (growth_pos p) (by omega))⟩

theorem saturated {k t p q : Nat} (a : Trace k t p q) (hk : 1 ≤ k)
    (ht : t ≤ 1) (few : ¬ ∃ bs : List Nat, bs.length = k ∧
      (∀ b ∈ bs, 2 ≤ b) ∧ bs.foldr (· * ·) 1 = p) :
    t = 1 ∧ q ≤ (growth p)^p := by
  obtain ⟨as,ha,hp,hl,he⟩ := a.invariant
  have short : ¬k ≤ as.length := by
    intro hlen
    obtain ⟨bs,hb,hf,e⟩ := groupFactors ha hk hlen
    exact few ⟨bs,hb,hf,e.trans hp⟩
  exact ⟨by omega,he (by omega)⟩

end Trace

open Fertility List Mode

private theorem nodup_bound {xs ys : List Word} (nd : xs.Nodup)
    (incl : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := nodup_cons.mp nd
    obtain ⟨hy,hs⟩ := forall_mem_cons.mp incl
    have sub : ∀ z ∈ xs, z ∈ ys.erase x := by
      intro z hz
      have ne : z ≠ x := by
        intro h
        subst z
        contradiction
      exact (mem_erase_of_ne ne).mpr (hs z hz)
    have extended := ih ht sub
    rw [length_erase_of_mem hy] at extended
    rw [length_cons]
    cases ys with
    | nil => contradiction
    | cons y ys => simp at extended ⊢; exact extended

private theorem candidate_size (w : Word) (n : Nat) :
    (candidates w n).length = w.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [candidates,length_flatMap]
    simp only [length_map,ih,map_const',sum_replicate_nat,Nat.pow_succ]
    exact Nat.mul_comm _ _

private theorem pass_candidate {s : Mode} {w a : Word} (h : Pass s a w) :
    a ∈ candidates w w.length := by
  obtain ⟨he,hs⟩ := h.data
  rw [← he]
  have sub : ∀ x ∈ a, x ∈ w := fun x hx => (hs x).mp hx
  clear he hs h
  induction a with
  | nil => simp [candidates]
  | cons x a ih =>
    rw [length_cons,candidates]
    obtain ⟨hx,ht⟩ := forall_mem_cons.mp sub
    exact mem_flatMap.mpr ⟨x,hx,mem_map.mpr ⟨a,ih ht,rfl⟩⟩

/-- The distinct inverse inputs lie among all length-|w| words using
letters of w. The candidate list may overcount, which is harmless. -/
theorem crude (w : Word) (p : Nat) (h : w.length ≤ 2*p+1) :
    score tortoise w ≤ growth p := by
  obtain ⟨xs,nd,hl,hx⟩ := counts tortoise w
  have bound : xs.length ≤ (candidates w w.length).length :=
    nodup_bound nd (fun a ha => pass_candidate ((hx a).mp ha))
  rw [hl,candidate_size] at bound
  exact Nat.le_trans bound (Nat.le_trans (Nat.pow_le_pow_left h _)
    (Nat.pow_le_pow_right (by omega) h))

end Threshold
