import WordMiddleCross
import WordZeroArithmetic
import WordGap
import WordTortoiseLead
import WordMiddleFresh
import WordMiddleOrder

/-! A middle order strictly below the hare order at tortoise leading
coefficient one produces an actual retained gap, affordable within the
endpoint budget. No estimate on the size of the middle polynomial is needed. -/

namespace WordZero
open GapSearch WordUpper WordOrders WordPrime WordSpectrum

private theorem separated_good {A B : Word} {x b t s r u q v l j m : Nat}
    (ha : ∀ a ∈ A, a ≤ x) (hb : B ≠ []) (hl : Below x B)
    (hi : b ≤ 2) (hc : (A++[x]++(B++List.replicate b x)).count x ≤ 3)
    (ca : Bounded (A++[x])) (cb : Bounded B)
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
  have h1 := order_bound _ (by simp) ca ht hu
  have h2 := order_bound _ hb cb hs hq
  by_cases he : b=0
  · subst b
    simp only [List.replicate_zero,List.append_nil] at hr hv hm hone ⊢
    obtain ⟨et,lead⟩ := WordForced.order ht hs hb hl
    obtain ⟨ev,prod⟩ := WordForced.order hu hq hb hl
    have em := (WordForced.order hL hj hb hl).1
    rw [first_unique hr et] at hone ⊢
    rw [lead] at hone
    rw [first_unique hv ev,prod,first_unique hm em]
    exact forced hu.1 hq.1 h1 h2 (ha' (Nat.eq_one_of_mul_eq_one_right hone))
      (hb' (Nat.eq_one_of_mul_eq_one_left hone))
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
    exact full hu.1 hq.1 h1 h2 (ha' oa) (hb' ob) hs' hlo rfl em
  · obtain ⟨ef,hp,_⟩ := fresh_short hl hb cb (by omega : b ≤ 3) hq (by omega)
    obtain ⟨ev,prod⟩ := separated_order hu ef ha (starts hb hl b) hc
    rw [first_unique hv ev,prod,cuts,Nat.add_zero]
    apply short hu.1 (by omega) h1 (ha' oa) hs'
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
        rw [constant hlo hi hv]
        exact fun h => False.elim (Nat.not_lt_zero _ h)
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
        rw [first_unique hv ef]
        exact fun h => False.elim (Nat.not_lt_zero _ h)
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
      exact separated_good ha hb hl hi hcnt cy cb hi' hj hk hl' hp hq
        (ih _ lenY hy cy hi' hk hp) (ih B lenB' hb cb hj hl' hq) ht hv hm hone

theorem positive_middle {K h : Nat} {w : Word} (hk : 2 ≤ K) (hh : 0 < h)
    (large : h < 2*K) (hw : w ∈ pool K h) (hm : 0 < fertility 2 w) :
    0 < optimum h := by
  obtain ⟨u,p,ho,he⟩ := ordered_prefix hk hh large hw
  obtain ⟨m,hmu,_⟩ := first_exists 2 _ p.ne
  have ht : m < 3 := by
    by_contra! hn
    rw [p.middle,EndpointUpper.slots3,hmu.2 0 (by omega),hmu.2 1 (by omega),
      hmu.2 2 (by omega)] at hm
    omega
  have h0 := deficit u p.ne p.bounded p.tortoise_first ho hmu p.tortoise_lead ht
  rw [he] at h0
  exact h0.positive hh

theorem zero_middle {K h : Nat} (hk : 2 ≤ K) (hh : 0 < h) (large : h < 2*K)
    (hz : optimum h = 0) {w : Word} (hw : w ∈ pool K h) : fertility 2 w = 0 := by
  by_contra! hm
  have := positive_middle hk hh large hw (Nat.pos_of_ne_zero hm)
  omega

end WordZero
#print axioms WordZero.deficit
#print axioms WordZero.positive_middle
#print axioms WordZero.zero_middle

namespace WordZero
open GapSearch WordSpectrum

theorem zero_spectrum {K h : Nat} (hk : 2 ≤ K) (hh : 0 < h) (large : h < 2*K)
    (hz : optimum h = 0) :
    A K h ≤ 1 ∧ (A K h = 1 ↔ (pool K h).Nonempty) := by
  have hv (w : Word) (hw : w ∈ pool K h) : values K h w = {0} := by
    ext M
    rw [mem_values,Finset.mem_singleton]
    constructor
    · rintro ⟨v,hv,_,rfl⟩
      exact zero_middle hk hh large hz hv
    · rintro rfl
      exact ⟨w,hw,⟨rfl,rfl⟩,zero_middle hk hh large hz hw⟩
  by_cases he : (pool K h).Nonempty
  · obtain ⟨w,hw,e⟩ := Finset.sup_mem_of_nonempty (f:=fun w => (values K h w).card) he
    have h1 : A K h = 1 := by
      unfold A
      exact e.symm.trans (by simp only [hv w hw,Finset.card_singleton])
    exact ⟨h1.le,iff_of_true h1 he⟩
  · simp [A,Finset.not_nonempty_iff_eq_empty.mp he]

end WordZero
#print axioms WordZero.zero_spectrum
