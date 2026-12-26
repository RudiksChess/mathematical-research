import WordTortoiseOrder
import WordPrimeArithmetic
import WordUpperCutoff

/-! Prime exclusion from the actual stack algorithm. The main inequality is
valid even if the tortoise leading coefficient is larger than one. -/

namespace WordPrime
open GapSearch WordUpper WordOrders WordSpectrum

theorem order_bound
    (w : Word) (hn : w ≠ []) (hc : Bounded w) {t v : Nat}
    (ht : First 1 w t) (hv : First 3 w v) :
    v ≤ Ω (cuts 3 w v) + t := by
  induction w using WellFounded.induction (measure (List.length (α:=Nat))).wf generalizing t v with
  | h w ih =>
    cases shape w hn hc with
    | @lift x a U hu hlo hi =>
      by_cases hU : U = []
      · subst U
        rw [constant hlo hi hv]
        exact Nat.zero_le _
      obtain ⟨r,hr,_⟩ := first_exists 1 _ hU
      obtain ⟨s,hs,_⟩ := first_exists 3 _ hU
      have hlen : U.length < (U ++ List.replicate a x).length := by
        rw [List.length_append,List.length_replicate]; omega
      have hb := (Bounded.append hc).1
      have hchild := ih U hlen hU hb hr hs
      have h1 := lift_gain hu hU hb hlo hi hs hchild hv
      have h2 := WordTortoise.fresh hu hU hlo hi hr ht
      omega
    | @gap x b A B ha hb hl hi =>
      have hy : A++[x] ≠ [] := by simp
      have hcnt := hc x
      obtain ⟨cy,cr⟩ := Bounded.append hc
      have cb := (Bounded.append cr).1
      have lenB := List.length_pos_iff.mpr hb
      have lenY : (A++[x]).length < (A++[x]++(B++List.replicate b x)).length := by
        rw [List.length_append (as:=A++[x]),List.length_append (as:=B)]; omega
      have lenB' : B.length < (A++[x]++(B++List.replicate b x)).length := by
        simp only [List.length_append,List.length_singleton]; omega
      obtain ⟨i,hi',_⟩ := first_exists 1 _ hy
      obtain ⟨j,hj,_⟩ := first_exists 1 _ hb
      obtain ⟨k,hk,_⟩ := first_exists 3 _ hy
      obtain ⟨l,hl',_⟩ := first_exists 3 _ hb
      exact gap_balance ha hb hl hi hcnt cb hi' hj hk hl'
        (ih _ lenY hy cy hi' hk) (ih B lenB' hb cb hj hl') ht hv
        (fun hlo => WordTortoise.separated ha hb hl hlo hi hcnt hi' hj ht)

theorem endpoint_factors {K h : Nat} (hk : 2 ≤ K) (hh : 0 < h) (large : h < 2*K)
    {w : Word} (hw : w ∈ pool K h) : 2 ≤ Ω h := by
  obtain ⟨u,p,ho,he⟩ := ordered_prefix hk hh large hw
  have h1 := order_bound u p.ne p.bounded p.tortoise_first ho
  rw [he] at h1
  omega

/-- In particular every prime endpoint has empty pool above the cutoff,
without a trace, mass bound, asymptotics, or local hypotheses. -/
theorem prime_empty {K h : Nat} (hp : Nat.Prime h) (large : h < 2*K) :
    pool K h = ∅ ∧ A K h = 0 := by
  have hk : 2 ≤ K := by have := hp.two_le; omega
  have he : pool K h = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hn := endpoint_factors hk hp.pos large hw
    rw [Ω,Nat.primeFactorsList_prime hp] at hn
    simp at hn
  exact ⟨he,by simp [A,he]⟩

theorem prime_lower {K h : Nat} (hp : Nat.Prime h) {w : Word} (hw : w ∈ pool K h) :
    2*K ≤ h := by
  by_contra! he
  rw [(prime_empty hp he).1] at hw
  exact Finset.notMem_empty _ hw

end WordPrime
#print axioms WordPrime.order_bound
#print axioms WordPrime.endpoint_factors
#print axioms WordPrime.prime_empty
#print axioms WordPrime.prime_lower
