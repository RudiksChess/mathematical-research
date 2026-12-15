import PrimeCount

namespace Threshold
open Fertility Joint Mode List
noncomputable section

variable {k n : Nat} {w : Word}

theorem runUniform (k a : Nat) : Uniform k (replicate k a) := by
  intro x
  by_cases h : a=x <;> simp [count_replicate,h]

theorem extendUniform {m : Nat} (lo : Below w m) (u : Uniform k w) :
    Uniform k (w ++ replicate k m) ∧ Uniform k (replicate k m ++ w) := by
  have f : Filled k 0 w := fun x => ⟨by rcases u x with e|e <;> omega, fun _ => u x⟩
  exact ⟨fun x => ((fresh lo f).1 x).2 (by omega),fun x => ((fresh lo f).2 x).2 (by omega)⟩

theorem someTarget (s : Mode) (hk : 2 ≤ k) (t : Nat) :
    ∃ w : Word, w ≠ [] ∧ Uniform k w ∧ score s w = t := by
  obtain ⟨w,u,e⟩ := uniform_spectrum s k hk t
  have h := (as_function s w).unique e
  by_cases nw : w = []
  · subst w
    rw [empty] at h
    exact ⟨_,nonempty_run (by omega : 0 < k),runUniform k 0,((runT k 0 (by omega)).one s).trans h⟩
  exact ⟨w,nw,u,h⟩

theorem higher (w : Word) : Below w (w.sum+1) := by
  induction w with
  | nil => simp [Below]
  | cons a w ih =>
    intro x hx
    rw [sum_cons]
    rcases mem_cons.mp hx with rfl|h
    · omega
    · have := ih _ h; omega

theorem zero_row (hk : 2 ≤ k) (t : Nat) : Row (Uniform k) 0 t := by
  obtain ⟨w,ne,u,e⟩ := someTarget tortoise hk t
  let m := w.sum+1
  have b : Below w m := higher w
  obtain _|_|k := k
  · omega
  · omega
  let y := [m] ++ w ++ replicate (k+1) m
  have hu : Uniform (k+2) y := by
    intro x
    have h := (extendUniform b u).1 x
    unfold y
    simp only [count_append,count_replicate,count_singleton] at h ⊢
    split <;> split at h <;> omega
  have hz : H y = 0 := by
    have d := hsep [] b ne (below_run (r:=k) (Nat.lt_succ_self m))
    have z := d.zero (by simp) (by simp)
    simpa [H,y,replicate_succ] using z
  have ht : T y = t := by
    have h : T ([m] ++ w ++ [m]) = t := by
      have h0 := tg (a:=[]) (m:=m) (by simp [Below]) b
      simpa [T,e,(single m).one] using h0
    have low : Below ([m] ++ w) (m+1) := below_append.mpr
      ⟨by simp [Below],below_mono b (by omega)⟩
    unfold y T
    clear hz hu y hk u
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [replicate_succ', ← append_assoc, tortoise_again (below_append.mpr
        ⟨low,below_run (r:=k+1) (Nat.lt_succ_self m)⟩) (by rw [replicate_succ',←append_assoc]; exact ⟨_,rfl⟩)]
      exact ih
  refine ⟨y,by simp [y],hu,?_,?_⟩
  · exact (hz ▸ as_function hare y : Counts (fun x => run hare x = y) 0)
  · exact (ht ▸ as_function tortoise y : Counts (fun x => run tortoise x = y) t)

theorem descending (hk : 2 ≤ k) (hn : 0 < n) (l : Nat) :
    ∃ w : Word, w ≠ [] ∧ Uniform k w ∧ Lead (C H w) l n ∧
      ∃ j q, l ≤ j ∧ Lead (C T w) j q := by
  induction l with
  | zero =>
    obtain ⟨w,ne,u,e⟩ := someTarget hare hk n
    obtain ⟨_,j,_,q,_,lt,_⟩ := wordTrace w ne
    exact ⟨w,ne,u,RowAux.leadZero e hn,j,q,by omega,lt⟩
  | succ l ih =>
    obtain ⟨w,ne,u,lh,j,q,hj,lt⟩ := ih
    have b := higher w
    let m := w.sum+1
    have t := runT k m (by omega)
    have d (s : Mode) : Wall s (replicate k m) w := by
      obtain _|k := k
      · omega
      rw [replicate_succ']
      exact Wall.low _ _ b
    have le (s : Mode) : Lead (C (score s) (replicate k m)) 0 1 :=
      ⟨fun _ h => by omega,t.one s,by decide⟩
    refine ⟨_,by simp [ne],(extendUniform b u).2,?_,j+1,q,by omega,?_⟩
    · simpa [H,m] using wallLead (d hare) t.ne ne (le hare) lh
    · simpa [T,m] using wallLead (d tortoise) t.ne ne (le tortoise) lt

theorem zero_column (hk : 2 ≤ k) (n : Nat) : Row (Uniform k) n 0 := by
  by_cases h : n = 0
  · subst n; exact zero_row hk _
  obtain ⟨w,ne,u,lh,j,q,hj,lt⟩ := descending hk (Nat.pos_of_ne_zero h) k
  have b := higher w
  let y := w ++ replicate k (w.sum+1)
  have he : score hare y = n := (hare_root k b).trans lh.2.1
  have te : score tortoise y = 0 :=
    (root_formula tortoise (by omega : 0 < k) b).trans (lt.1 1 (by omega))
  rw [←he]
  exact ⟨y,by simp [y,ne],(extendUniform b u).1,as_function _ _,
    (te ▸ as_function tortoise y : Counts (fun x => run tortoise x = y) 0)⟩

#print axioms zero_row
#print axioms zero_column
