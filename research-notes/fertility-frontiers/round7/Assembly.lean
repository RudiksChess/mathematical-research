import Prep
import Padding

def List.prod : List Nat → Nat
  | [] => 1
  | x :: xs => x * xs.prod

@[simp] theorem List.prod_nil : ([] : List Nat).prod = 1 := rfl

@[simp] theorem List.prod_cons (x : Nat) (xs : List Nat) :
    (x :: xs).prod = x * xs.prod := rfl

theorem List.prod_eq_foldr (xs : List Nat) : xs.prod = xs.foldr (· * ·) 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

namespace Threshold
open Joint Fertility List Mode

def inner (P R X : Word) (u : Nat) := P ++ R ++ [u] ++ X ++ [u]

def targetW (A : Word) (bs : List Word) (C : Word) (v m k : Nat) :=
  A ++ [v] ++ (bs.map (fun w => w ++ [v])).flatten ++ C ++ replicate k m

namespace AssemblyAux

/-- Realize a prescribed multiplicity function restricted to [0,b). -/
theorem histogram (b : Nat) (F : Nat → Nat) :
    ∃ D : Word, Below D b ∧ ∀ x, count x D = if x < b then F x else 0 := by
  induction b with
  | zero => exact ⟨[],by simp [Below],by simp⟩
  | succ b ih =>
    obtain ⟨D,hD,ct⟩ := ih
    refine ⟨D ++ replicate (F b) b, below_append.mpr
       ⟨below_mono hD (by omega), PadAux.run_below (by omega)⟩,?_⟩
    intro x
    simp only [count_append,ct,count_replicate,beq_iff_eq]
    by_cases h : b = x
    · subst x; simp
    · simp only [h,↓reduceIte]; split <;> split <;> omega

/-- Fill all low-label deficits before choosing any new labels. -/
theorem deficits {L : Word} {k b : Nat} (hL : Below L b) (hb : Bounded k L) :
    ∃ D : Word, Below D b ∧
      ∀ x, count x L + count x D = if x < b then k else 0 := by
  obtain ⟨D,hD,ct⟩ := histogram b (fun x => k - count x L)
  refine ⟨D,hD,?_⟩
  intro x
  rw [ct]
  by_cases h : x < b
  · simp only [h,↓reduceIte]
    have := hb x
    omega
  · have hz : count x L = 0 := count_eq_zero_of_not_mem (fun e => h (hL x e))
    simp [h,hz]

theorem tagged {bs : List Word} {tail : List Nat} (ha : Aligned bs tail) (x v : Nat) :
    count x (bs.map (fun w => w ++ [v])).flatten =
      count x bs.flatten + (if x = v then tail.length else 0) := by
  induction ha with
  | nil => simp
  | cons hw _ ih =>
    simp only [map_cons,flatten_cons,count_append,ih,length_cons,count_singleton,beq_iff_eq]
    by_cases h : x = v
    · subst x; simp; omega
    · simp [h,Ne.symm h]

/-- Separate the two padding words and the two outer markers from the
    high-letter preparation when counting a fixed label. -/
theorem target_count {bs : List Word} {tail : List Nat} (ha : Aligned bs tail)
    (P R X C : Word) (u v m k x : Nat) (hk : k = tail.length+1) :
    count x (targetW (inner P R X u) bs C v m k) =
      count x (P ++ X ++ [u,u] ++ bs.flatten) + count x (R ++ C) +
      (if x = v then k else 0) + (if x = m then k else 0) := by
  unfold targetW inner
  simp only [count_append, tagged ha, count_replicate,count_cons,count_nil,beq_iff_eq]
  simp only [show (v=x)=(x=v) from propext eq_comm,show (m=x)=(x=m) from propext eq_comm]
  repeat' first | split
  all_goals omega

/-- The low interval, the optional extra prepared letter, and
    the two outer markers contribute only whole groups of k. -/
theorem tally (x k b B h₂ h₁ u c d : Nat)
    (hk : 3 ≤ k) (hb : b ≤ B) (hz : B ≤ h₂) (hh : h₂ < h₁) (hu : h₁ ≤ u)
    (hd : c+d = if x < b then k else 0) :
    let value := c + (if x = h₁ ∨ x = h₂ then k-1 else 0) +
      (if h₁ < u ∧ x = u then k else 0) +
      (d + (if b ≤ x ∧ x < B then k else 0) +
        (if x = h₂ then 1 else 0) + (if x = h₁ then 1 else 0)) +
      (if x = u+1 then k else 0) + (if x = u+2 then k else 0)
    value = 0 ∨ value = k := by
  dsimp only
  have sum : c + d + (if b ≤ x ∧ x < B then k else 0) =
      (if x < B then k else 0) := by
    rw [hd]
    repeat' first | split
    all_goals omega
  have top : (if x = h₁ ∨ x = h₂ then k-1 else 0) +
      (if x = h₂ then 1 else 0) + (if x = h₁ then 1 else 0) =
      (if x = h₁ ∨ x = h₂ then k else 0) := by
    repeat' first | split
    all_goals omega
  by_cases h : x < B
  · right
    rw [if_pos h] at sum
    have hh1 : x ≠ h₁ := by omega
    have hh2 : x ≠ h₂ := by omega
    simp only [hh1,hh2,show x ≠ u by omega,show x ≠ u+1 by omega,show x ≠ u+2 by omega,
      or_self, and_false, ↓reduceIte]
    omega
  · rw [if_neg h] at sum
    by_cases hp : x = h₁ ∨ x = h₂
    · right
      rw [if_pos hp,if_pos hp] at top
      have hn : ¬ (h₁ < u ∧ x = u) := by omega
      simp only [hp,hn,show x ≠ u+1 by omega,show x ≠ u+2 by omega,↓reduceIte]
      omega
    · have hh1 : x ≠ h₁ := by omega
      have hh2 : x ≠ h₂ := by omega
      simp only [hh1,hh2,or_self,↓reduceIte]
      repeat' first | split
      all_goals omega

end AssemblyAux

/-- For k at least three, the joint row whose first coordinate is a
    product of k factors at least two contains every sufficiently large
    second coordinate. The counting and tight-word identities are
    explicit premises, separate from the multiset construction. -/
theorem cofinite
    (runT : ∀ (n a : Nat), 0 < n → Tight (replicate n a) (n+1))
    (joinT : ∀ (l r : Word) (a b f g : Nat), Tight l f → Tight r g →
      a ∈ l → Below r a → Below l b → Tight (l ++ r ++ [b]) (f+g))
    (identity : ∀ (P R X C : Word) (bs : List Word) (tail : List Nat)
        (f g a0 c u v m k : Nat),
      Tight P f → Tight R g → Tight X a0 → Tight C c → Aligned bs tail →
      (∃ a ∈ P, Below R a) → Below P u → Below X u → u < v →
      Below bs.flatten v → Below C v → v < m → k = tail.length+1 →
      let W := targetW (inner P R X u) bs C v m k
      score hare W = a0 * tail.prod ∧ score tortoise W = f + g + a0)
    (a0 k : Nat) (tail : List Nat) (ha0 : 2 ≤ a0) (ht : ∀ a ∈ tail, 2 ≤ a)
    (hk : k = tail.length+1) (hk3 : 3 ≤ k) :
    ∃ N, ∀ t ≥ N, ∃ w : Word, w ≠ [] ∧ Uniform k w ∧
      score hare w = a0 * tail.prod ∧ score tortoise w = t := by
  obtain ⟨b,f,L,hL,cap,prepare⟩ := prep runT joinT a0 k tail ha0 ht hk hk3
  obtain ⟨D,hD,deficit⟩ := AssemblyAux.deficits hL cap
  refine ⟨2 * D.length + k + k * (k+1) + f + 1 + a0, ?_⟩
  intro t ht'
  let n := t - (f + 1 + a0)
  have hn : 2 * D.length + k + k * (k+1) ≤ n := by unfold n; omega
  obtain ⟨B,hb,pad⟩ := simultaneous_padding runT joinT k b n D hk3 hD hn
  obtain ⟨h₁,h₂,u,P,X,bs,hz,hh,hu,tP,⟨a,ha,ha'⟩,bP,tX,bX,aligned,bbs,prepared⟩ :=
    prepare B hb
  obtain ⟨R,C,c,tR,tC,bR,bC,padded⟩ := pad h₂ h₁ hz hh
  let W := targetW (inner P R X u) bs C (u+1) (u+2) k
  refine ⟨W, ?_, ?_, ?_⟩
  · apply ne_nil_of_mem (a:=u+1)
    simp [W,targetW]
  · intro x
    have eq := AssemblyAux.target_count aligned P R X C u (u+1) (u+2) k x hk
    rw [prepared,padded] at eq
    change count x (targetW (inner P R X u) bs C (u+1) (u+2) k) = 0 ∨
      count x (targetW (inner P R X u) bs C (u+1) (u+2) k) = k
    rw [eq]
    exact AssemblyAux.tally x k b B h₂ h₁ u _ _ hk3 hb hz hh hu (deficit x)
  · have hs := identity P R X C bs tail f (n+1) a0 c u (u+1) (u+2) k
      tP tR tX tC aligned ⟨a,ha,below_mono bR ha'⟩ bP bX (by omega)
      bbs (below_mono bC (by omega)) (by omega) hk
    exact ⟨hs.1, hs.2.trans (by unfold n; omega)⟩

end Threshold
