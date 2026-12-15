import Joint.Reduction
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite encoding by words. We evaluate only the first two cuts required by
the construction, thereby avoiding any identities of formal power series. -/
namespace Quarter.Words
open Joint Fertility Mode List
noncomputable section
local notation "H" => score hare
local notation "T" => score tortoise
variable {l m n x y z a k h : Nat} {p v w : Word}
private theorem skip (s : Mode) (p t : Word) (hv : Below v x) (nv : v ≠ []) :
    cuts (score s) (score s) (p ++ [x]) (v ++ t) =
    score s (p ++ [x]) * score s (v ++ t) +
    cuts (score s) (score s) (p ++ [x] ++ v) t := by
  cases v with
  | nil => contradiction
  | cons u us =>
    rw [cons_append,cuts,cuts_skip]
    · simp
    · intro b c he
      rw [append_assoc]
      exact bad s p x (u::b) (by simp)
        (below_append.mp (show Below ((u::b) ++ c) x by simpa [he] using hv)).1

theorem join_score (s : Mode) (p : Word) (hv : Below v x) (nv : v ≠ [])
    (hy : Below (p ++ [x] ++ v) y) :
    score s (p ++ [x] ++ v ++ [y]) = score s (p ++ [x]) * score s v := by
  rw [binary s _ _ hy]
  exact forced (rules s (k:=2) (by decide)) p x hv
    (guard_base (rules s (k:=2) (by decide)) nv hv)

theorem join_d (s : Mode) (p : Word) (hv : Below v x) (nv : v ≠ [])
    (hy : Below (p ++ [x] ++ v) y) :
    D (score s) (p ++ [x] ++ v ++ [y]) =
      D (score s) (p ++ [x]) * score s v + score s (p ++ [x]) * D (score s) v := by
  have aux (L u : Word) (he : p = L ++ u) :
      cuts (score s) (score s) L (u ++ [x] ++ v ++ [y]) =
      cuts (score s) (score s) L (u ++ [x]) * score s v +
        score s (p ++ [x]) * D (score s) v := by
    induction u generalizing L with
    | nil =>
      rw [append_nil] at he
      subst L
      have hvy := (below_append.mp hy).2
      have hxy : Below ([] ++ [x] ++ v) y := by
        rw [append_assoc] at hy
        exact (below_append.mp hy).2
      rw [nil_append,append_assoc [x],singleton_append,cuts,skip s _ _ hv nv,
        binary s _ _ hvy, cuts,cuts,empty,bad s p x v nv hv]
      have e := join_score s [] hv nv hxy
      rw [nil_append, append_assoc [x], singleton_append, (single x).one] at e
      rw [e, cuts,cuts,empty,(single x).one, join_score s p hv nv hy]
      unfold D
      ring
    | cons b bs ih =>
      have hby : Below ((b::bs) ++ [x] ++ v) y := by
        rw [he,append_assoc,append_assoc] at hy
        rw [append_assoc]
        exact (below_append.mp hy).2
      rw [cons_append,cons_append,cons_append,cuts,cuts,← cons_append,← cons_append,
          ← cons_append,join_score s _ hv nv hby,ih _ (by simp [he])]
      ring
  exact aux [] p rfl


private theorem tail (s : Mode) (p : Word) (hv : Below v x) (nv : v ≠ [])
    (hy : Below (p ++ [x] ++ v) y) (hz : y < z) :
    cuts (score s) (score s) (p ++ [x]) (v ++ [y,z]) =
      score s (p ++ [x]) * D (score s) (v ++ [y]) + score s (p ++ [x]) * score s v +
      D (score s) (p ++ [x] ++ v ++ [y]) := by
  have hzy : Below (p ++ [x] ++ v ++ [y]) z :=
    below_append.mpr ⟨below_mono hy hz.le, by simpa [Below]⟩
  have hvz : Below (v ++ [y]) z := by
    rw [append_assoc] at hzy
    exact (below_append.mp hzy).2
  rw [skip s p _ hv nv,cuts,cuts,cuts,empty,(single z).one,bad s p x v nv hv,
      binary s _ _ hzy,join_score s p hv nv hy,
      show v ++ [y,z] = v ++ [y] ++ [z] by simp, binary s _ _ hvz]
  unfold D
  ring

private theorem seedStep (s : Mode) (hv : Below v x) (nv : v ≠ [])
    (hxy : x < y) (hz : y < z) :
    D (score s) ([x] ++ v ++ [y] ++ [z]) =
    D (score s) (v ++ [y]) + 2 * D (score s) v + 5 * score s v := by
  have hy : Below ([] ++ [x] ++ v) y :=
    below_append.mpr ⟨by simpa [Below], below_mono hv hxy.le⟩
  have hzy : Below ([x] ++ v ++ [y]) z :=
    below_append.mpr ⟨below_mono hy hz.le, by simpa [Below]⟩
  have e := join_d s [] hv nv hy
  have d := tail s [] hv nv hy hz
  simp only [nil_append,(single x).one,(single x).two] at d e
  change cuts _ _ [] _ = _
  rw [append_assoc,append_assoc, singleton_append, cuts, empty, nil_append,show [y] ++ [z] = [y,z] by rfl,d,
      ← singleton_append, ← append_assoc, show [y,z] = [y] ++ [z] by rfl,
      ← append_assoc,binary s _ _ hzy]
  change 1 * D (score s) _ + _ = _
  rw [e]
  ring


private theorem seedDouble (s : Mode) (hv : Below v x) (nv : v ≠ [])
    (hxy : x < y) (hz : y < z) :
    D (score s) ([x,x] ++ v ++ [y] ++ [z]) =
    D (score s) (v ++ [y]) + 3 * D (score s) v + 9 * score s v := by
  have hy : Below ([x] ++ [x] ++ v) y :=
    below_append.mpr ⟨by simpa [Below], below_mono hv hxy.le⟩
  have hzy : Below ([x,x] ++ v ++ [y]) z :=
    below_append.mpr ⟨below_mono hy hz.le, by simpa [Below]⟩
  have hy' : Below ([] ++ [x] ++ v) y :=
    below_append.mpr ⟨by simpa [Below], below_mono hv hxy.le⟩
  have hzy' : Below ([x] ++ v ++ [y]) z :=
    below_append.mpr ⟨below_mono hy' hz.le, by simpa [Below]⟩
  have e := join_d s [x] hv nv hy
  have d := tail s [x] hv nv hy hz
  have e' := join_d s [] hv nv hy'
  simp only [nil_append,singleton_append,(double x).one,(double x).two,
    (single x).one,(single x).two] at d e e'
  have f₁ : score s (x :: x :: (v ++ [y,z])) = D (score s) ([x,x] ++ v ++ [y]) := by
    simpa using (binary s _ _ hzy)
  have f₂ : score s (x :: (v ++ [y,z])) = D (score s) (x :: v ++ [y]) := by
    simpa using (binary s _ _ hzy')
  change cuts _ _ [] _ = _
  rw [append_assoc,append_assoc,show [y] ++ [z] = [y,z] by rfl,cons_append,
    cuts,empty,nil_append,singleton_append,cuts,(single x).one, singleton_append,d,f₁,f₂,e,e']
  ring


structure Seed (v : Word) (l n h : Nat) : Prop where
  pack : Pack v l n
  ne : v ≠ []
  two : ∀ s, score s v = 2
  d : ∀ s, D (score s) v + 1 = 2*h
  e : ∀ z, n ≤ z → D H (v ++ [z]) + 1 = h^2 + 2*h

private theorem base (l : Nat) : Seed [l,l+1] l (l+2) 3 := by
  have val (s : Mode) : score s [l,l+1] = 2 :=
    (binary s [l] (l+1) (by simp [Below])).trans ((single l).two s)
  have d (s : Mode) : D (score s) [l,l+1] = 5 := by
    simp [D,cuts,val,(single _).one,empty]
  refine ⟨⟨by simp [From], by simp [Below],fun _ => count_le_length⟩,by simp,val,
    fun s => by rw [d], ?_⟩
  intro z hz
  have ez : H [l,l+1,z] = 5 :=
    (binary hare [l,l+1] z (by simp [Below]; omega)).trans (d hare)
  have tail' : H [l+1,z] = 2 :=
    (binary hare [l+1] z (by simp [Below]; omega)).trans ((single _).two hare)
  simp [D,cuts,val,ez,tail',(single _).one,empty]

private theorem extendPack (hp : Pack v l n) (nv : v ≠ []) (u : Word)
    (r : Pack u n (n+1)) : Pack (u ++ v ++ [n+1]) l (n+2) := by
  have h := hp.order nv
  have he := (hp.cat r h.le (by omega)).cat
    (show Pack [n+1] (n+1) (n+2) from ⟨by simp [From], by simp [Below],
      fun _ => Nat.le_trans count_le_length (by simp)⟩) (by omega) (by omega)
  refine ⟨?_,?_,?_⟩
  · simpa [From,or_comm,or_left_comm,or_assoc] using he.low
  · simpa [Below,or_comm,or_left_comm,or_assoc] using he.high
  · intro a
    simpa [count_append,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using he.bound a

private theorem step (hs : Seed v l n h) : Seed ([n] ++ v ++ [n+1]) l (n+2) (h+2) := by
  have hp := hs.pack
  have e : Below ([] ++ [n] ++ v) (n+1) :=
    below_append.mpr ⟨by simp [Below], below_mono hp.high (by omega)⟩
  refine ⟨extendPack hp hs.ne _ ⟨by simp [From],by simp [Below],
      fun _ => Nat.le_trans count_le_length (by simp)⟩,by simp,?_,?_,?_⟩
  · intro s
    simpa [(single n).one, hs.two] using join_score s [] hp.high hs.ne e
  · intro s
    have d := join_d s [] hp.high hs.ne e
    simp only [nil_append, (single n).one, (single n).two, hs.two] at d
    rw [d]
    have := hs.d s
    omega
  · intro z hz
    rw [seedStep hare hp.high hs.ne (by omega) (by omega), hs.two]
    have := hs.d hare
    have := hs.e (n+1) (by omega)
    rw [show (h+2)^2 = h^2 + 4*h + 4 by ring]
    omega

private theorem step3 (hs : Seed v l n h) : Seed ([n,n] ++ v ++ [n+1]) l (n+2) (h+3) := by
  have hp := hs.pack
  have e : Below ([n] ++ [n] ++ v) (n+1) :=
    below_append.mpr ⟨by simp [Below], below_mono hp.high (by omega)⟩
  refine ⟨extendPack hp hs.ne _ ⟨by simp [From],by simp [Below],
      fun _ => count_le_length⟩,by simp,?_,?_,?_⟩
  · intro s
    simpa [(double n).one, hs.two] using join_score s [n] hp.high hs.ne e
  · intro s
    have d := join_d s [n] hp.high hs.ne e
    simp only [singleton_append, (double n).one, (double n).two, hs.two] at d
    rw [d]
    have := hs.d s
    omega
  · intro z hz
    rw [seedDouble hare hp.high hs.ne (by omega) (by omega), hs.two]
    have := hs.d hare
    have := hs.e (n+1) (by omega)
    rw [show (h+3)^2 = h^2 + 6*h + 9 by ring]
    omega

theorem seed (l h : Nat) (hh : 5 ≤ h) : ∃ v n, Seed v l n h := by
  match h with
  | 0 | 1 | 2 | 3 | 4 => omega
  | 5 => exact ⟨_,_, step (base l)⟩
  | 6 => exact ⟨_,_, step3 (base l)⟩
  | h+7 =>
    obtain ⟨v,n,hs⟩ := seed l (h+5) (by omega)
    exact ⟨_,_,step hs⟩
termination_by h


private theorem fresh_wrap (hv : Below v x) (nv : v ≠ []) :
    D H ((x::(v ++ [x])) ++ [x+1]) =
      D H (v ++ [x]) + 2*H (v ++ [x]) := by
  have dead : Dead H x (v ++ [x]) := by
    intro u t he nu
    rcases append_eq_append_iff.mp he with ⟨b,rfl,hb⟩ | ⟨b,hb,_⟩
    · rcases append_eq_singleton_iff.mp hb.symm with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · simpa using bad hare [] x v nv hv
      · simpa using hare_gap [] hv nv
    · exact bad hare [] x u nu (below_append.mp (hb ▸ hv : Below (u ++ b) x)).1
  have below : Below (v ++ [x]) (x+1) :=
    below_append.mpr ⟨below_mono hv (by omega), by simp [Below]⟩
  have low : Below (x::(v ++ [x])) (x+1) := by
    intro b hb
    rcases mem_cons.mp hb with rfl | hb
    · omega
    · exact below _ hb
  have e : H ((x::(v ++ [x])) ++ [x+1]) = H (v ++ [x]) := by
    rw [binary hare _ _ low, two_terms (rules hare (k:=2) (by decide)) (by simp) dead]
  have hz := dead _ [] (append_nil _).symm (by simp)
  unfold D
  rw [cons_append] at e ⊢
  rw [middle (rules hare (k:=2) (by decide)) (by simp) dead,e,binary hare _ _ below,
    cuts,hz,cuts,cons_append,empty,e]
  ring

private theorem t_wrap (hv : Below v x) (nv : v ≠ []) :
    D T (x::(v ++ [x])) = D T v + 2*T v := by
  have hd := (start_tower (rules tortoise (k:=2) (by decide)) hv 1).1
  have e : T (x::(v ++ [x])) = T v := by
    simpa [D,cuts,empty] using tortoise_gap (a:=[]) (by simp [Below]) hv
  unfold D
  rw [middle (rules tortoise (k:=2) (by decide)) nv hd, e, binary tortoise _ _ hv, cuts,
    hd _ [] (append_nil _).symm nv,cuts,cons_append,e,empty]
  ring

def cost (a : Nat) := (a^2 + 6*a + 1)/4

structure Factor (v : Word) (l n a k : Nat) : Prop where
  pack : Pack v l n
  ne : v ≠ []
  two : T v = 2
  hare : H (v ++ [n]) = a
  tort : D T v = a+4*k
  d : D H (v ++ [n]) = cost a + 2*k*a

theorem factor (l a k : Nat) (ha : 9 ≤ a) (odd : a % 2 = 1) :
    ∃ v n, Factor v l n a k := by
  induction k with
  | zero =>
    let h := (a+1)/2
    obtain ⟨v,n,hs⟩ := seed l h (by unfold h; omega)
    have hh : a+1 = 2*h := by unfold h; omega
    have dd : a^2+6*a+1=4*(h^2+a) := by
      calc
        _ = (a+1)^2 + 4*a := by ring
        _ = _ := by rw [hh]; ring
    have dh := hs.d hare
    have dt := hs.d tortoise
    have de := hs.e n le_rfl
    refine ⟨_,_,hs.pack,hs.ne,hs.two tortoise,?_,by omega,?_⟩
    · rw [binary hare _ _ hs.pack.high]
      unfold D at *
      omega
    · unfold cost
      omega
  | succ k ih =>
    obtain ⟨v,n,f⟩ := ih
    have hv := f.pack.high
    have hn := f.pack.order f.ne
    have pv := (show Pack [] l l from
      ⟨by simp [From],by simp [Below],by simp [Bounded]⟩).mark f.pack le_rfl hn.le
    have pp : Pack (n::(v ++ [n])) l (n+1) := by simpa using pv
    have eq : T (n::(v ++ [n])) = 2 := by
      simpa [D,cuts,empty,f.two] using tortoise_gap (a:=[]) (by simp [Below]) hv
    refine ⟨_,_,pp,by simp,eq,?_,?_,?_⟩
    · rw [binary hare _ _ pp.high]
      have := hare_cut (a:=[]) (by simp [Below]) hv f.ne
      simpa [D,cuts,empty,binary hare _ _ hv] using
        this.trans (by simpa [D,cuts,empty,binary hare _ _ hv] using f.hare : _ = a)
    · rw [t_wrap hv f.ne,f.tort,f.two]; ring
    · rw [fresh_wrap hv f.ne,f.d,f.hare]; ring


private theorem nextPack (pv : Pack v l m) (nv : v ≠ []) (pw : Pack w m n)
    (nw : w ≠ []) :
    Pack (w ++ [n] ++ v ++ [n+1]) l (n+2) := by
  have h := pv.order nv
  have g := pw.order nw
  have ps (b : Nat) : Pack [b] b (b+1) :=
    ⟨by simp [From],by simp [Below],fun _ => Nat.le_trans count_le_length (by simp)⟩
  have pp := (pv.cat (pw.cat (ps n) g.le (by omega)) h.le (by omega)).cat
    (ps (n+1)) (by omega) (by omega)
  refine ⟨?_,?_,?_⟩
  · simpa [From,or_comm,or_left_comm,or_assoc] using pp.low
  · simpa only [Below,mem_append,or_comm,or_left_comm,or_assoc] using pp.high
  · intro b
    simpa only [count_append,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using pp.bound b

variable {ι : Type*} [DecidableEq ι]
def fee (a : ι → ℕ) (s : Finset ι) : ℕ :=
  ∑ i ∈ s, (∏ j ∈ s.erase i, a j) * cost (a i)

private theorem fee_step (a : ι → ℕ) (s : Finset ι) (i : ι) (hi : i ∉ s) :
    fee a (insert i s) = (∏ j ∈ s, a j) * cost (a i) + a i * fee a s := by
  unfold fee
  rw [Finset.sum_insert hi,Finset.erase_insert hi,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have ne : i ≠ j := by intro e; exact hi (e.symm ▸ hj)
  rw [Finset.erase_insert_of_ne ne,Finset.prod_insert (by simp [hi]),Nat.mul_assoc]


/-- The product construction, including padding. No distinctness or primality
hypotheses are needed at this stage. -/
theorem assemble (a k : ι → ℕ) (s : Finset ι) (c : ℕ) (hc : 2 ≤ c)
    (ha : ∀ i, 9 ≤ a i) (odd : ∀ i, a i % 2 = 1) :
    ∃ v n, Pack v 1 n ∧ v ≠ [] ∧ H v = ∏ i ∈ s, a i ∧
      T v = ∏ i ∈ s, (a i+4*k i) ∧
      D H v = fee a s + (∏ i ∈ s, a i) * (2*(∑ i ∈ s, k i)+c) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨v,n,t,h,l,b⟩ := block 1 hc
    exact ⟨v,n,⟨l,h,b⟩,t.ne,by simp [t.one],by simp [t.one],by simp [fee,t.two]⟩
  | @insert i s hi ih =>
    obtain ⟨v,m,pv,nv,hh,ht,hd⟩ := ih
    obtain ⟨w,n,f⟩ := factor m (a i) (k i) (ha i) (odd i)
    have pp := nextPack pv nv f.pack f.ne
    have lv := below_mono pv.high (f.pack.order f.ne).le
    have e : Below (w ++ [n] ++ v) (n+1) :=
      below_append.mpr ⟨below_append.mpr ⟨below_mono f.pack.high (by omega),
        by simp [Below]⟩, below_mono lv (by omega)⟩
    have tq : T (w ++ [n]) = a i + 4*k i :=
      (binary tortoise _ _ f.pack.high).trans f.tort
    refine ⟨_,_,pp,by simp,?_,?_,?_⟩
    · rw [join_score hare w lv nv e, hh, f.hare, Finset.prod_insert hi]
    · rw [join_score tortoise w lv nv e, ht, tq, Finset.prod_insert hi]
    · rw [join_d hare w lv nv e,hh,hd,f.hare,f.d,fee_step a s i hi,
          Finset.prod_insert hi,Finset.sum_insert hi]
      ring

/-- Finite encoding in the actual joint fertility relation. -/
theorem encode [Fintype ι] (a k : ι → ℕ) (c : ℕ) (hc : 2 ≤ c)
    (ha : ∀ i, 9 ≤ a i) (odd : ∀ i, a i % 2 = 1) :
    Joint.Realizes (fee a Finset.univ + (∏ i, a i)*(2*(∑ i, k i)+c))
      (∏ i, (a i+4*k i)) := by
  obtain ⟨v,n,pv,nv,_,ht,hd⟩ := assemble a k Finset.univ c hc ha odd
  rw [← ht,← hd]
  exact realize_middle pv nv

end
end Quarter.Words
