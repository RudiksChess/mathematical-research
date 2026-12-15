import Words

/-!
A row is recorded using actual inverse images of the two sorting functions.
AtLeastFactors is the factor grouping formulation of Ω(n) ≥ k.
-/
namespace Threshold
open Fertility Joint Mode List
noncomputable section

def AtLeastFactors (k n : Nat) : Prop :=
  ∃ bs : List Nat, bs.length = k ∧ (∀ b ∈ bs, 2 ≤ b) ∧ bs.foldr (· * ·) 1 = n

def MaxCopies (k : Nat) (w : Word) :=
  ∀ m ∈ w, Below w (m+1) → count m w = k

def Row (P : Word → Prop) (n t : Nat) : Prop :=
  ∃ w : Word, w ≠ [] ∧ P w ∧ Counts (fun x => run hare x = w) n ∧
    Counts (fun x => run tortoise x = w) t

def Tail (r : Nat → Prop) := ∃ N, ∀ t ≥ N, r t
def Bdd (r : Nat → Prop) := ∃ N, ∀ t, r t → t ≤ N

variable {x w : Word} {k n m : Nat}

theorem uniformMax (h : Uniform k w) : MaxCopies k w := by
  intro m hm _
  exact (h m).resolve_left (Nat.ne_of_gt (count_pos_iff.mpr hm))

theorem hareShape (mx : MaxCopies k w) (ne : w ≠ []) (h : 0 < H w) :
    ∃ x : Word, ∃ m, w = x ++ replicate k m ∧ Below x m := by
  obtain ⟨a,z,b,rfl,ha,hb⟩ := pivot tortoise w ne
  change Below a (z+1) at ha
  change Below b z at hb
  have en := mx z (by simp) (maximal (s:=tortoise) ha hb)
  have nb : b = [] := by
    by_cases e : b = []
    · exact e
    · rw [← singleton_append,← append_assoc] at h
      exact False.elim ((Nat.ne_of_gt h) (bad hare _ _ _ e hb))
  subst b
  obtain ⟨u,j,eq,g⟩ := shape ha
  rw [show a ++ z::[] = a ++ [z] from rfl, eq] at h en ⊢
  rcases g with g | ⟨y,r,rfl,hy,hr,nr⟩
  · have no : z ∉ u := fun e => Nat.lt_irrefl _ (g _ e)
    simp only [count_append,count_eq_zero_of_not_mem no,count_replicate_self,Nat.zero_add] at en
    exact ⟨u,z,by rw [en],g⟩
  · rw [replicate_succ,append_assoc (y++[z])] at h
    have wall := hsep y hr nr (below_run (r:=j) (Nat.lt_succ_self z))
    have zero := wall.zero (by simp) (by simp)
    simp only [append_assoc, singleton_append] at zero h
    exact False.elim ((Nat.ne_of_gt h) zero)

theorem finiteBound (hk : 2 ≤ k) (hn : 0 < n) (few : ¬ AtLeastFactors k n)
    (mx : MaxCopies k w) (ne : w ≠ []) (h : H w = n) :
    T w ≤ growth n ^ n := by
  have gp := growth_pos n
  have ge : growth n ≤ growth n ^ n := by
    simpa using Nat.pow_le_pow_right gp (show 1 ≤ n from hn)
  by_cases z : T w = 0
  · omega
  obtain ⟨x,m,rfl,b⟩ := hareShape mx ne (by omega)
  cases k with
  | zero => omega
  | succ l =>
    by_cases nx : x = []
    · subst x
      rw [nil_append, show T (replicate (l+1) m) = 1 from
        (rules tortoise (k:=1) (by decide)).pure m _]
      omega
    obtain ⟨i,j,p,q,hm,tm,tr⟩ := wordTrace x nx
    have he : C H x (l+1) = n := (hare_root _ b).symm.trans h
    have te : T (x ++ replicate (l+1) m) = C T x 1 := tortoise_root l b
    have hi : i ≤ l+1 := by
      by_cases r : i ≤ l+1
      · exact r
      · have := hm.1.1 (l+1) (by omega)
        omega
    have hj : j ≤ 1 := by
      by_cases r : j ≤ 1
      · exact r
      · have := tm.1 1 (by omega)
        omega
    rcases Nat.eq_or_lt_of_le hi with e | e
    · subst i
      have ep : p = n := hm.1.2.1.symm.trans he
      subst p
      obtain ⟨r,bd⟩ := tr.saturated (by omega) hj few
      subst j
      rw [te,tm.2.1]
      exact bd
    · have len := (spare hm e).2
      rw [he] at len
      have fresh : T (x++[m]) = C T x 1 := binary tortoise _ _ b
      rw [te,←fresh]
      exact Nat.le_trans (crude _ _ (by simp; omega)) ge

theorem cofiniteBound (hk : 2 ≤ k) (many : AtLeastFactors k n) :
    Tail (Row (Uniform k) n) := by
  obtain ⟨bs,hl,hb,rfl⟩ := many
  cases bs with
  | nil => simp at hl; omega
  | cons a tail =>
    obtain ⟨ha,ht⟩ := forall_mem_cons.mp hb
    rw [length_cons] at hl
    by_cases e : k=2
    · subst k
      cases tail with
      | nil => simp at e
      | cons b rest =>
        have er : rest=[] := eq_nil_of_length_eq_zero (by simp_all)
        subst rest
        refine ⟨a+4,fun t h => ?_⟩
        simpa [Realizes, Row] using composite_row a b t ha (ht b (by simp)) h
    · obtain ⟨N,hN⟩ := cofinite_unconditional a k tail ha ht hl.symm (by omega)
      refine ⟨N,fun t ht => ?_⟩
      obtain ⟨w,ne,hw,he,te⟩ := hN t ht
      rw [← List.prod_eq_foldr, List.prod_cons,←he,←te]
      exact ⟨w,ne,hw,as_function hare w,as_function tortoise w⟩

theorem incompatible {r : Nat → Prop} (l : Bdd r) (h : Tail r) : False := by
  obtain ⟨b,p⟩ := l
  obtain ⟨a,q⟩ := h
  have := p (a+b+1) (q _ (by omega))
  omega

theorem dichotomy (P : Word → Prop) (hk : 2 ≤ k) (hn : 0 < n)
    (lo : ∀ w, Uniform k w → P w) (hi : ∀ w, P w → MaxCopies k w) :
    (Tail (Row P n) ↔ AtLeastFactors k n) ∧ (Bdd (Row P n) ↔ ¬AtLeastFactors k n) := by
  have pos (h : AtLeastFactors k n) : Tail (Row P n) := by
    obtain ⟨N,g⟩ := cofiniteBound hk h
    refine ⟨N,fun t ht => ?_⟩
    obtain ⟨w,ne,u,f,v⟩ := g t ht
    exact ⟨w,ne,lo w u,f,v⟩
  have neg (h : ¬AtLeastFactors k n) : Bdd (Row P n) := by
    refine ⟨growth n ^ n,?_⟩
    rintro t ⟨w,ne,u,f,v⟩
    rw [v.unique (as_function tortoise w)]
    exact finiteBound hk hn h (hi w u) ne ((as_function hare w).unique f)
  exact ⟨⟨fun t => Classical.byContradiction (fun h => incompatible (neg h) t),pos⟩,
    ⟨fun b h => incompatible b (pos h),neg⟩⟩

theorem uniform_dichotomy (hk : 2 ≤ k) (hn : 0 < n) :
    (Tail (Row (Uniform k) n) ↔ AtLeastFactors k n) ∧
    (Bdd (Row (Uniform k) n) ↔ ¬AtLeastFactors k n) :=
  dichotomy _ hk hn (fun _ h => h) (fun _ => uniformMax)

#print axioms finiteBound
#print axioms cofiniteBound
#print axioms dichotomy
#print axioms uniform_dichotomy
