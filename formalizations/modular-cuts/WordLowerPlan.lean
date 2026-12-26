import WordLowerWitness
import WordLowerPad

/-! Turn a maximizing retained list into words at every parameter in a box.
The data are the gap witnesses, quotient primes, and the exact operation schedule.
No endpoint or middle fertility of a constructed word is part of a plan. -/
namespace WordLower
open GapSearch GapBudget GapSchedule EndpointLower

structure Plan (h r : ℕ) where
  first : Gap
  rest : List Gap
  size : rest.length = r
  feasible : Feasible Retained Ω h (first :: rest)
  primary : Witness first
  gaps : ∀ i : Fin r, Witness (rest.get (i.cast size.symm))
  ps : List ℕ
  primes : ∀ p ∈ ps, Nat.Prime p
  total : product (first :: rest) * ps.prod = h
  doubles : ℕ
  balance : singles (first :: rest) + doubles + 2 = r+1+ps.length

theorem plan {h : ℕ} (hh : 0 < h) (hc : 2 ≤ Ω h) (ho : 0 < optimum h) :
    Nonempty (Plan h (optimum h - 1)) := by
  obtain ⟨gs,hf,he,hd⟩ := schedule hh hc
  cases gs with
  | nil => simp at he; omega
  | cons g gs =>
    obtain ⟨d,hd,_⟩ := hd
    let q := h / product (g::gs)
    have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hh hf.2.1)
      (Nat.pos_of_dvd_of_pos hf.2.1 hh)
    have es : gs.length = optimum h - 1 := by simpa using congrArg Nat.pred he
    have hg := witness (hf.1 g (by simp)).2
    refine ⟨⟨g,gs,es,hf,Classical.choice hg,?_,q.primeFactorsList,
      fun _ hp => Nat.prime_of_mem_primeFactorsList hp,?_,d,?_⟩⟩
    · intro i
      exact Classical.choice (witness (hf.1 _ (List.mem_cons_of_mem _ (gs.get_mem _))).2)
    · rw [Nat.prod_primeFactorsList hq.ne']
      exact Nat.mul_div_cancel' hf.2.1
    · change _ = _ + _ + Ω q
      rw [← es]
      exact hd

def combine (a : Packed) (bs : List Packed) : Packed :=
  bs.foldl (fun b c => join b c 1 one) a

def lifts (a : Packed) : ℕ → Packed
  | 0 => a
  | j+1 => lift (lifts a j)

def reductions (a : Packed) : ℕ → Packed
  | 0 => a
  | j+1 => join (reductions a j) (leaf false) 2 two

theorem combine_size (a : Packed) (bs : List Packed) :
    (combine a bs).n = a.n + (bs.map fun b => b.n+1).sum := by
  induction bs generalizing a with
  | nil => simp [combine]
  | cons b bs ih =>
    change (combine (join a b 1 one) bs).n = _
    rw [ih,List.map_cons,List.sum_cons]
    change a.n + b.n + 1 + _ = _
    omega

theorem lifts_size (a : Packed) (j : ℕ) : (lifts a j).n = a.n+j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (lifts a j).n+1 = _
    omega

theorem reductions_size (a : Packed) (j : ℕ) : (reductions a j).n = a.n+2*j := by
  induction j with
  | zero => simp [reductions]
  | succ j ih =>
    change (reductions a j).n+1+1 = _
    omega

namespace Plan
variable {h r k : ℕ} (p : Plan h r)

def blocks (x : Box r k) : List Packed :=
  List.ofFn fun i => modified (p.gaps i).B (x.2 i).1.val (x.2 i).2.val

def core (x : Box r k) : Packed :=
  let a := raw p.primary.B x.1.val
  let b := combine a (p.blocks x ++ p.ps.map passive)
  reductions (lifts b (singles (p.first::p.rest))) p.doubles

def word (K : ℕ) (x : Box r k) : Word := finish K (p.core x)

/-- Fixed costs are independent of the box width. -/
def gapSize : ℕ := Finset.univ.sup (fun i => (p.gaps i).B.n)
def overhead : ℕ := p.primary.B.n + 8 + r*(p.gapSize+7) +
  ((p.ps.map passive).map fun b => b.n+1).sum +
  singles (p.first::p.rest) + 2*p.doubles

theorem blocks_size (x : Box r k) :
    ((p.blocks x).map fun b => b.n+1).sum ≤ r * (p.gapSize + 7 + 4*k) := by
  have ht : ∀ y ∈ ((p.blocks x).map fun b => b.n+1), y ≤ p.gapSize+7+4*k := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    have hg : (p.gaps i).B.n ≤ p.gapSize :=
      Finset.le_sup (f:=fun i => (p.gaps i).B.n) (Finset.mem_univ _)
    have ha := unit_size (2*(x.2 i).1.val+1) (by omega)
    have hb := unit_size (2*(x.2 i).2.val+1) (by omega)
    simp only [modified,wrap,join,run,juxtapose,raw]
    omega
  simpa only [List.length_map,blocks,List.length_ofFn,smul_eq_mul] using
    List.sum_le_card_nsmul _ _ ht

theorem core_size (x : Box r k) : (p.core x).n + 5 ≤ p.overhead + (4*r+2)*k := by
  have hu := unit_size (2*x.1.val+1) (by omega)
  have hb := p.blocks_size x
  rw [Nat.mul_add,← Nat.mul_assoc r 4 k,Nat.mul_comm r 4] at hb
  simp only [core,reductions_size,lifts_size,combine_size,List.map_append,List.sum_append,
    raw,overhead,Nat.add_mul]
  omega

theorem uniform (K : ℕ) (hk : p.overhead + (4*r+2)*k ≤ K) (x : Box r k) :
    Uniform K (p.word K x) :=
  finish_uniform K _ ((p.core_size x).trans hk)

end Plan
end WordLower

#print axioms WordLower.plan
#print axioms WordLower.Plan.uniform
