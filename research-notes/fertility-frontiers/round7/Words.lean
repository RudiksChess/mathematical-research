import Trace
import Mass
import Identity

namespace Threshold
open Fertility Joint Mode List RowAux
noncomputable section

variable {a b : Word} {i j p q m k : Nat}

theorem massFrom (h : Below a m) (x : Mass a i p) (k : Nat)
    (e : Lead (C H (a ++ replicate (k+1) m)) j q) :
    Mass (a ++ replicate (k+1) m) j q := by
  obtain ⟨l,u,g⟩ := massRun h x k
  have eq : l = j := by
    have h1 := g.1.2
    have h2 := e.2
    rcases Nat.lt_trichotomy l j with d|d|d
    · have := e.1 _ d; omega
    · exact d
    · have := g.1.1 _ d; omega
  subst l
  rw [← e.2.1,g.1.2.1]
  exact g

def Good (a : Word) :=
  ∃ i j p q, Mass a i p ∧ Lead (C T a) j q ∧ Trace i j p q

theorem goodPure (m k : Nat) : Good (replicate (k+1) m) := by
  have r := runT (k+1) m (by omega)
  refine ⟨0,0,1,1, ⟨leadZero (r.one hare) (by decide),?_⟩,
    ⟨fun l hl => by omega,r.one tortoise,by decide⟩,Trace.const⟩
  change _ ≤ 2 * D (score hare) _
  rw [r.two,length_replicate]
  omega

theorem goodRun (h : Below a m) (g : Good a) (k : Nat) : Good (a ++ replicate (k+1) m) := by
  obtain ⟨i,j,p,q,x,y,z⟩ := g
  have te : ∃ u, Lead (C T (a++replicate (k+1) m)) (j-1) u ∧ (1 ≤ j → u=q) := by
    cases j with
    | zero =>
      have b := incC tortoise a (show 0 ≤ 1 by decide)
      have hq : 0 < C T a 0 := y.2.1.symm ▸ y.2.2
      exact ⟨C T a 1, ⟨fun l hl => by omega,tortoise_root k h,Nat.lt_of_lt_of_le hq b⟩,by omega⟩
    | succ j => exact ⟨q,repeatT (below_mono h (by omega)) (leadFreshT h y) k,fun _ => rfl⟩
  obtain ⟨u,l,d⟩ := te
  by_cases r : k+1 ≤ i
  · exact ⟨_,_,_,_,massFrom h x k (leadH h x.1 _ r),l,Trace.freshFull z (by omega) r d⟩
  · have v := (spare x (show i < k+1 by omega)).1
    exact ⟨_,_,_,_, massFrom h x k (leadZero (hare_root _ h) (Nat.lt_of_lt_of_le (by decide : 0 < 2) v)),l,Trace.freshSpare v⟩

theorem goodGap (ha : Below a (m+1)) (hb : Below b m) (nb : b ≠ [])
    (ga : Good (a++[m])) (gb : Good b) (k : Nat) :
    Good (a++[m]++b++replicate (k+1) m) := by
  obtain ⟨i,j,p,q,x,y,z⟩ := ga
  obtain ⟨l,n,r,w,u,v,t⟩ := gb
  have d : Wall hare (a++[m]) (b++replicate (k+1) m) := by
    rw [replicate_succ, show m :: replicate k m = [m] ++ replicate k m from rfl, ← append_assoc b]
    exact hsep _ hb nb (below_run (Nat.lt_succ_self m))
  have y' := gapT ha hb y v k
  rw [append_assoc (a++[m])] at y' ⊢
  by_cases h : k+1 ≤ l
  · exact ⟨_,_,_,_,massWall d (by simp) (by simp [nb]) x (massFrom hb u k (leadH hb u.1 _ h)),
      y',Trace.gapFull z t (by omega) h⟩
  · obtain ⟨e,g⟩ := spare u (show l < k+1 by omega)
    have bound : n=0 → w ≤ growth (C H b (k+1)) := by
      intro he
      subst n
      rw [← v.2.1]
      exact crude b _ (by omega)
    exact ⟨_,_,_,_,massWall d (by simp) (by simp [nb]) x
      (massFrom hb u k (leadZero (hare_root _ hb) (Nat.lt_of_lt_of_le (by decide : 0 < 2) e))), y',
      Trace.gapSpare z e bound⟩

theorem lastMax (h : Below a (m+1)) (hm : m ∈ a) :
    ∃ u v : Word, a = u ++ [m] ++ v ∧ Below u (m+1) ∧ Below v m := by
  obtain ⟨u,x,v,rfl,hu,hv⟩ := pivot tortoise a (ne_nil_of_mem hm)
  change Below u (x+1) at hu
  change Below v x at hv
  have le := h x (by simp)
  have lt : m < x+1 := maximal (s:=tortoise) hu hv m hm
  have : x=m := by omega
  subst x
  exact ⟨u,v,by simp,hu,hv⟩

theorem shape (h : Below a (m+1)) :
    ∃ u : Word, ∃ k : Nat, a ++ [m] = u ++ replicate (k+1) m ∧
      (Below u m ∨ ∃ y b : Word, u = y ++ [m] ++ b ∧
       Below y (m+1) ∧ Below b m ∧ b ≠ []) := by
  generalize e : a.length = n
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases hm : m ∈ a
    · obtain ⟨y,b,rfl,hy,hb⟩ := lastMax h hm
      by_cases nb : b = []
      · subst b
        simp at e
        obtain ⟨u,k,x,g⟩ := ih y.length (by omega) hy rfl
        refine ⟨u,k+1,?_,g⟩
        rw [append_nil,x,replicate_succ' (n:=k+1),← append_assoc]
      · exact ⟨_,0,rfl,.inr ⟨y,b,rfl,hy,hb,nb⟩⟩
    · refine ⟨a,0,rfl,.inl ?_⟩
      intro z hz
      have := h _ hz
      have : z ≠ m := by intro e; apply hm; rwa [← e]
      omega

theorem wordTrace (a : Word) (na : a ≠ []) : Good a := by
  generalize e : a.length = n
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    obtain ⟨p,m,b,rfl,hp,hb⟩ := pivot tortoise a na
    change Below p (m+1) at hp
    change Below b m at hb
    rw [← singleton_append,← append_assoc] at e ⊢
    by_cases d : b = []
    · subst b
      rw [append_nil] at e ⊢
      obtain ⟨u,k,g,h⟩ := shape hp
      rw [g] at e ⊢
      rcases h with h | ⟨y,b,rfl,hy,hb,nb⟩
      · by_cases h0 : u = []
        · subst u; rw [nil_append]; exact goodPure _ _
        · apply goodRun h
          exact ih _ (by simp at e; omega) u h0 rfl
      · apply goodGap hy hb nb
        · exact ih _ (by simp at e ⊢; omega) (y++[m]) (by simp) rfl
        · exact ih _ (by simp at e; omega) b nb rfl
    · have ne : p ++ [m] ≠ [] := by simp
      obtain ⟨_,_,_,_,x,y,z⟩ := ih _ (by simp at e ⊢; have := length_pos_iff.mpr d; omega) (p++[m]) ne rfl
      obtain ⟨_,_,_,_,u,v,t⟩ := ih _ (by simp at e; omega) b d rfl
      exact ⟨_,_,_,_,massWall (Wall.low _ _ hb) ne d x u,
        wallLead (Wall.low _ _ hb) ne d y v,Trace.forced z t⟩
