import WordMiddleCross
import WordDeficitArithmetic
import WordSharp
import WordGap
import WordTortoiseLead
import WordMiddleFresh
import WordMiddleOrder

/-! The order deficit is charged against a complete retained list.
This strengthens the one-gap test, even for internal nodes with arbitrary
tortoise and hare orders. -/

namespace WordDeficit
open GapSearch WordUpper WordOrders WordPrime WordSpectrum

private theorem separated_good {A B : Word} {x b t s r u q v l j m : Nat}
    (ha : ∀ a ∈ A, a ≤ x) (hb : B ≠ []) (hl : Below x B)
    (hi : b ≤ 2) (hc : (A++[x]++(B++List.replicate b x)).count x ≤ 3)
    (cb : Bounded B)
    (ht : First 1 (A++[x]) t) (hs : First 1 B s)
    (hu : First 3 (A++[x]) u) (hq : First 3 B q)
    (hL : First 2 (A++[x]) l) (hj : First 2 B j)
    (ha' : cuts 1 (A++[x]) t=1 → Good (cuts 3 (A++[x]) u) t u l)
    (hb' : cuts 1 B s=1 → Good (cuts 3 B q) s q j)
    (hr : First 1 (A++[x]++(B++List.replicate b x)) r)
    (hv : First 3 (A++[x]++(B++List.replicate b x)) v)
    (hm : First 2 (A++[x]++(B++List.replicate b x)) m)
    (hone : cuts 1 (A++[x]++(B++List.replicate b x)) r = 1) :
    Good (cuts 3 (A++[x]++(B++List.replicate b x)) v) r v m := by
  by_cases he : b=0
  · subst b
    simp only [List.replicate_zero,List.append_nil] at hr hv hm hone ⊢
    obtain ⟨et,lead⟩ := WordForced.order ht hs hb hl
    obtain ⟨ev,prod⟩ := WordForced.order hu hq hb hl
    have em := (WordForced.order hL hj hb hl).1
    rw [first_unique hr et] at hone ⊢
    rw [lead] at hone
    rw [first_unique hv ev,prod,first_unique hm em]
    exact combine (ha' (Nat.eq_one_of_mul_eq_one_right hone))
      (hb' (Nat.eq_one_of_mul_eq_one_left hone)) (by omega) (by omega)
  have hlo : 1 ≤ b := by omega
  obtain ⟨oa,ob⟩ := WordTortoise.gap_lead ha hb hl hlo hi hc ht hs hr hone
  have hs' := WordTortoise.separated ha hb hl hlo hi hc ht hs hr
  obtain ⟨em,ec⟩ := WordMiddle.separated_bound (fun a h l lo i c y p => WordMiddle.crossing a h l lo i c y p)
    (fun a h l i t p => WordMiddle.fresh a h l i t p) ha hb hl hlo hi hc hL hj hm.1
  by_cases e : b ≤ q
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le e
    rw [Nat.add_comm] at hk
    subst q
    obtain ⟨ef,lead⟩ := fresh_order hl hb (by omega : b ≤ 3) hq
    obtain ⟨ev,prod⟩ := separated_order hu ef ha (starts hb hl b) hc
    rw [first_unique hv ev,prod,lead]
    exact combine (ha' oa) (hb' ob) (by omega) (by omega)
  · obtain ⟨ef,hp,_⟩ := fresh_short hl hb cb (by omega : b ≤ 3) hq (by omega)
    obtain ⟨ev,prod⟩ := separated_order hu ef ha (starts hb hl b) hc
    rw [first_unique hv ev,prod,cuts,Nat.add_zero]
    apply short (by omega) (ha' oa) hs' (by omega)
    rcases ec with h|⟨rfl,h⟩
    · exact Or.inl h
    · exact Or.inr (WordGap.retained hl hb cb hq (by omega) h hs ob)


theorem deficit (w : Word) (hn : w ≠ []) (hc : Bounded w) {t v m : Nat}
    (ht : First 1 w t) (hv : First 3 w v) (hm : First 2 w m) (hone : cuts 1 w t = 1) :
    Good (cuts 3 w v) t v m := by
  induction w using WellFounded.induction (measure (List.length (α:=Nat))).wf generalizing t v m with
  | h w ih =>
    cases shape w hn hc with
    | @lift x a U hu hlo hi =>
      by_cases hU : U = []
      · subst U
        have eq := constant hlo hi hv
        subst v
        exact base hv.1
      obtain ⟨r,hr,_⟩ := first_exists 1 _ hU
      obtain ⟨s,hs,_⟩ := first_exists 3 _ hU
      obtain ⟨l,hl,_⟩ := first_exists 2 _ hU
      have hlen : U.length < (U ++ List.replicate a x).length := by
        rw [List.length_append,List.length_replicate]; omega
      have hb := (Bounded.append hc).1
      by_cases he : a ≤ s
      · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le he
        rw [Nat.add_comm] at hk
        subst s
        obtain ⟨ef,lead⟩ := fresh_order hu hU hi hs
        rw [first_unique hv ef,lead]
        have h0 := WordTortoise.full_lift hu hU hlo hi hr ht hone
        have h1 := WordTortoise.fresh hu hU hlo hi hr ht
        have h2 := WordMiddle.fresh hu hU hlo hi hl hm
        exact fresh (ih U hlen hU hb hr hs hl h0) rfl h1 h2 hlo
      · have ef := (fresh_short hu hU hb hi hs (by omega)).1
        have eq := first_unique hv ef
        subst v
        exact base hv.1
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
      obtain ⟨p,hp,_⟩ := first_exists 2 _ hy
      obtain ⟨q,hq,_⟩ := first_exists 2 _ hb
      exact separated_good ha hb hl hi hcnt cb hi' hj hk hl' hp hq
        (ih _ lenY hy cy hi' hk hp) (ih B lenB' hb cb hj hl' hq) ht hv hm hone


/-- An internal node with at least two excess hare orders has a list
feasible even for the terminal budget. -/
theorem optimum_bound {w : Word} (hn : w ≠ []) (hc : Bounded w) {t v m : Nat}
    (ht : First 1 w t) (hv : First 3 w v) (hm : First 2 w m)
    (hone : cuts 1 w t = 1) (excess : t+2 ≤ v) :
    v ≤ m+2*optimum (cuts 3 w v) := by
  obtain ⟨gs,hg,he⟩ := deficit w hn hc ht hv hm hone
  have := hg.budget
  have hf : GapBudget.Feasible Retained Ω (cuts 3 w v) gs :=
    ⟨hg.all,hg.divides,by omega⟩
  have := (optimum_spec hg.pos).2 gs hf
  omega

/-- Without an excess hypothesis, a large deficit still forces a large
leading coefficient. -/
theorem size_bound {w : Word} (hn : w ≠ []) (hc : Bounded w) {t v m : Nat}
    (ht : First 1 w t) (hv : First 3 w v) (hm : First 2 w m)
    (hone : cuts 1 w t = 1) :
    3^((v+1-m)/2) ≤ cuts 3 w v := by
  obtain ⟨gs,hg,he⟩ := deficit w hn hc ht hv hm hone
  have hp := GapBudget.product_bound gs (fun g hg' => (hg.all g hg').1)
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 3)
      (show (v+1-m)/2 ≤ gs.length by omega))
    (hp.trans (Nat.le_of_dvd hg.pos hg.divides))

/-- At optimum one, the terminal slot corresponding to an uncut prefix
vanishes. Only the two- and three-piece cuts contribute. -/
theorem one_gap {K h : Nat} {w : Word} (hk : 2 ≤ K) (hh : 0 < h)
    (large : h < 2*K+4) (hw : w ∈ pool K h) (hc : optimum h = 1) :
    ∃ u, Prefix K h w u ∧ fertility 2 u = 0 ∧
      fertility 2 w = 3*cuts 2 u 1 + cuts 2 u 2 := by
  obtain ⟨u,p⟩ := prefix_exists hk hh hw
  obtain ⟨ho,he⟩ := WordSharp.prefix_order p hk hh large
  obtain ⟨m,hmu,_⟩ := first_exists 2 _ p.ne
  have h0 := optimum_bound p.ne p.bounded p.tortoise_first ho hmu p.tortoise_lead (by decide)
  rw [he,hc] at h0
  have hz := hmu.2 0 (by omega)
  refine ⟨u,p,hz,?_⟩
  rw [p.middle,EndpointUpper.slots3,hz]
  omega

end WordDeficit
#print axioms WordDeficit.deficit
#print axioms WordDeficit.optimum_bound
#print axioms WordDeficit.size_bound
#print axioms WordDeficit.one_gap
