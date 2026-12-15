import Collision
import Series

/-! Finite rigidity for ordinary lifts. Truncations use the actual weak cut
coefficients at every order. Two shifts encode one signed difference. -/
namespace Threshold.Projection
open Joint Fertility Mode List Collision
noncomputable section

abbrev Seq := Nat → Nat
def pad : Nat → Seq → Seq
  | 0, f => f
  | s+1, f => ps (pad s f)

def lift (f : Seq) (i : Nat) := ps (fun j => f (j+1)) i

def Agree (k : Nat) (f g : Seq) := ∀ i, i ≤ k → f i = g i
def Aligned (k : Nat) (f g : Seq) := ∃ s t : Nat, Agree k (pad s f) (pad t g)
def UnitJet (f : Seq) := Nat.gcd (f 0) (f 1) = 1
def delta (f g : Seq) := determinant (f 0) (f 1) (f 2) 0 (g 0) (g 1) (g 2) 0

variable {k s t : Nat} {f g : Seq}

@[simp] theorem pad_zero (s : Nat) (f : Seq) : pad s f 0 = f 0 := by
  induction s with
  | zero => rfl
  | succ s ih => exact ih

theorem pad_one (s : Nat) (f : Seq) : pad s f 1 = f 1 + s*f 0 := by
  induction s with
  | zero => simp [pad]
  | succ s ih =>
    change pad s f 0 + pad s f 1 = _
    rw [pad_zero,ih,Nat.succ_mul]
    omega

theorem pad_two (s : Nat) (f : Seq) : pad s f 2 = f 2 + s*f 1 + f 0*tri s := by
  induction s with
  | zero => simp [pad,tri]
  | succ s ih =>
    change pad s f 0 + pad s f 1 + pad s f 2 = _
    rw [pad_zero,pad_one,ih,tri]
    grind

theorem childH (s : Nat) (f : Seq) :
    lift (pad s f) 0 = lastH (f 0) (f 1) s := pad_one s f

theorem childD (s : Nat) (f : Seq) :
    lift (pad s f) 1 = lastD (f 0) (f 1) (f 2) s 0 := by
  change pad s f 1 + pad s f 2 = _
  rw [pad_one,pad_two]
  simp [lastD,lastH,Nat.add_assoc]

theorem undo_ps (h : Agree k (ps f) (ps g)) : Agree k f g := by
  intro i hi
  cases i with
  | zero => exact h 0 hi
  | succ i =>
    have p := h (i+1) hi
    rw [ps,ps,h i (by omega)] at p
    exact Nat.add_left_cancel p

theorem undo_pad (h : Agree k (pad s f) (pad s g)) : Agree k f g := by
  induction s with
  | zero => exact h
  | succ s ih => exact ih (undo_ps h)

theorem undo_lift (h : Agree k (lift f) (lift g)) (eq : f 0 = g 0) :
    Agree (k+1) f g := by
  intro i hi
  cases i with
  | zero => exact eq
  | succ i => exact undo_ps (f:=fun j => f (j+1)) (g:=fun j => g (j+1)) h i (by omega)

theorem same_record (h : Aligned (k+1) f g) :
    f 0 = g 0 ∧ f 1 % f 0 = g 1 % g 0 := by
  obtain ⟨s,t,hs⟩ := h
  have e := hs 0 (by omega)
  rw [pad_zero,pad_zero] at e
  have q := hs 1 (by omega)
  rw [pad_one,pad_one,e] at q
  rw [e]
  exact ⟨rfl,Nat.mod_eq_mod_iff.mpr ⟨s,t,q⟩⟩

theorem same_at_zero_shift (h : Aligned (k+1) f g)
    (hp : 0 < f 0) (e : f 1 = g 1) : Agree (k+1) f g := by
  have z := (same_record h).1
  obtain ⟨s,t,hs⟩ := h
  have q := hs 1 (by omega)
  rw [pad_one,pad_one,← z,← e] at q
  have eq := Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel q)
  subst t
  exact undo_pad hs

private theorem cancel_unit {a m n : Nat} (h : Nat.gcd a m = 1) (e : a ∣ n*m) :
    a ∣ n := by
  have z := Nat.gcd_dvd_gcd_of_dvd_left (m*n) (Nat.dvd_mul_right a n)
  rw [Nat.mul_comm] at e
  rw [Nat.gcd_mul_right,h,Nat.one_mul,Nat.gcd_eq_left e] at z
  exact z

private theorem reduce {b c D E F G : Nat} (h : Nat.gcd b D = 1)
    (eq : c*(2*b*E) + b*(F*(F+c)) = b*(2*c*G) + c*(D*(D+b))) : b ∣ c := by
  have p : b ∣ c*(2*b*E) + b*(F*(F+c)) :=
    Nat.dvd_add (Nat.dvd_mul_left_of_dvd
      (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left b 2) _) _) (Nat.dvd_mul_right _ _)
  rw [eq] at p
  have d := (Nat.dvd_add_right (Nat.dvd_mul_right b (2*c*G))).mp p
  rw [← Nat.mul_assoc] at d
  exact cancel_unit h (cancel_unit (by rw [Nat.gcd_add_self_right,h]) d)

theorem determinant_zero (hf : UnitJet f) (hg : UnitJet g) (e : delta f g = 0) :
    f 0 = g 0 := by
  simp only [delta,determinant,gap,Nat.zero_mul,Nat.add_zero] at e
  have eq : g 0*(2*f 0*f 2) + f 0*(g 1*(g 1+g 0)) =
      f 0*(2*g 0*g 2) + g 0*(f 1*(f 1+f 0)) := by omega
  exact Nat.dvd_antisymm (reduce hf eq) (reduce hg eq.symm)

theorem same_N (p : 0 < f 0) (eq : f 0 = g 0) :
    delta f g = 0 ↔
      2*f 0*f 2 + g 1*(g 1+f 0) = 2*f 0*g 2 + f 1*(f 1+f 0) := by
  simp only [delta,determinant,gap,Nat.zero_mul,Nat.add_zero,← eq,← Nat.mul_add]
  constructor
  · intro e
    apply Nat.eq_of_mul_eq_mul_left p
    omega
  · intro e
    simp [e]

theorem persistent (hp : 0 < f 0) (eq : f 0 = g 0)
    (hc : lift (pad s f) 0 = lift (pad t g) 0) :
    delta f g = 0 ↔ lift (pad s f) 1 = lift (pad t g) 1 := by
  rw [same_N hp eq,childD,childD,← eq]
  rw [childH,childH,← eq] at hc
  have p := last_identity (f 0) (f 1) (f 2) s 0
  have q := last_identity (f 0) (g 1) (g 2) t 0
  rw [hc,Nat.zero_mul,Nat.add_zero] at p
  rw [Nat.zero_mul,Nat.add_zero] at q
  constructor
  · intro e
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 2) hp)
    omega
  · intro e
    rw [e] at p
    omega

theorem two_class (p : 0 < f 0) :
    Aligned 2 f g ↔ f 0 = g 0 ∧ f 1 % f 0 = g 1 % g 0 ∧ delta f g = 0 := by
  constructor
  · intro h
    obtain ⟨e,r⟩ := same_record h
    obtain ⟨s,t,a⟩ := h
    refine ⟨e,r,(persistent (s:=s) (t:=t) p e (a 1 (by decide))).mpr ?_⟩
    change pad s f 1 + pad s f 2 = pad t g 1 + pad t g 2
    rw [a 1 (by decide),a 2 (by decide)]
  · rintro ⟨e,r,d⟩
    rw [← e] at r
    obtain ⟨s,t,h⟩ := Nat.mod_eq_mod_iff.mp r
    have a : pad s f 1 = pad t g 1 := by rw [pad_one,pad_one,← e,h]
    have b := (persistent (s:=s) (t:=t) p e a).mp d
    change pad s f 1 + pad s f 2 = pad t g 1 + pad t g 2 at b
    refine ⟨s,t,?_⟩
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · rw [pad_zero,pad_zero,e]
    · exact a
    · omega

/-- One coefficient is restored when an aligned pair of ordinary children has
vanishing determinant. This holds at arbitrary order. -/
theorem recover (p : 0 < f 0) (hf : UnitJet f) (hg : UnitJet g)
    (pos : 0 < lift (pad s f) 0)
    (hit : Aligned (k+1) (lift (pad s f)) (lift (pad t g)))
    (z : delta f g = 0) : Agree (k+2) (pad s f) (pad t g) := by
  have e := determinant_zero hf hg z
  have a := (same_record hit).1
  have d := (persistent p e a).mp z
  exact undo_lift (same_at_zero_shift hit pos d) (by rw [pad_zero,pad_zero,e])

/-- Rigidity in the form needed to charge each sporadic collision to a divisor. -/
theorem descent (p : 0 < f 0) (hf : UnitJet f) (hg : UnitJet g)
    (pos : 0 < lift (pad s f) 0)
    (hit : Aligned (k+1) (lift (pad s f)) (lift (pad t g)))
    (different : ¬ Aligned (k+2) f g) :
    0 < delta f g ∧ lift (pad s f) 0 * Nat.gcd (f 0) (g 0) ∣ delta f g := by
  refine ⟨Nat.pos_of_ne_zero (fun z => different ⟨s,t,recover p hf hg pos hit z⟩),?_⟩
  obtain ⟨a,r⟩ := same_record hit
  rw [← a,childD,childD] at r
  exact collision_gcd_dvd (childH s f).symm ((childH t g).symm.trans a.symm) r

theorem shifts_unique (p : 0 < f 0) (e : lift (pad s f) 0 = lift (pad t f) 0) :
    s = t := by
  rw [childH,childH,lastH,lastH] at e
  exact Nat.eq_of_mul_eq_mul_right p (Nat.add_left_cancel e)


/-! ### Realization of every ordinary shift on words -/

theorem ps_conv (f g : Seq) : conv (ps f) g = ps (conv f g) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ps,← ih]
    unfold conv
    rw [ps_shift, ps_shift (fun j => f j * g (n+1-j))]
    simp only [Nat.sub_zero,Nat.succ_sub_succ_eq_sub,ps,Nat.add_mul,ps_plus]
    omega

theorem conv_unit (g : Seq) : conv (fun _ => 1) g = ps g := by
  funext n
  simp [conv,ps_rev]

theorem singleton (m : Mode) (v : Nat) : C (score m) [v] = ps (fun _ => 1) := by
  funext i
  have h : Below [] v := by simp [Below]
  simpa only [nil_append,C,forest_empty] using freshC m h i

theorem pair_series (m : Mode) (v : Nat) :
    C (score m) [v,v] = ps (C (score m) [v]) := by
  funext i
  induction i with
  | zero =>
    change score m [v,v] = score m [v]
    rw [(double v).one m,(single v).one m]
  | succ i ih =>
    rw [ps,← ih]
    have p := rightC (score m) [v,v] i
    have q := rightC (score m) [v] i
    simp only [cuts,nil_append,cons_append,forest_empty,(single v).one m,(double v).one m,
      empty,Nat.mul_one] at p q
    rw [p,q]
    unfold C
    omega

theorem join_short (m : Mode) (u w : Word) (i v : Nat)
    (d : u = [v] ∧ i = 2 ∨ u = [v,v] ∧ i = 3)
    (nw : w ≠ []) (low : Below w v) :
    C (score m) (u ++ w ++ [v+1]) = pad i (C (score m) w) := by
  rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have e := wallFresh (Wall.low m [] low) (by simp) nw (m:=v+1)
      (by simp [Below]) (below_mono low (by omega))
    change C _ ([] ++ [v] ++ w ++ [v+1]) = _
    rw [funext e,nil_append,singleton,ps_conv,conv_unit]
    rfl
  · have e := wallFresh (Wall.low m [v] low) (by simp) nw (m:=v+1)
      (by simp [Below]) (below_mono low (by omega))
    change C _ ([v] ++ [v] ++ w ++ [v+1]) = _
    rw [funext e,show [v] ++ [v] = [v,v] from rfl,pair_series,singleton,
        ps_conv,ps_conv,conv_unit]
    rfl

theorem pad_add (i j : Nat) (f : Seq) : pad (i+j) f = pad j (pad i f) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,pad,pad,ih]

def Padded (w : Word) (i : Nat) := ∃ W : Word,
    W ≠ [] ∧ Bounded 2 W ∧ W.length = w.length + i ∧
    ∀ m : Mode, C (score m) W = pad i (C (score m) w)

theorem short_pad (w : Word) (nw : w ≠ []) (bw : Bounded 2 w)
    (i : Nat) (hi : i = 2 ∨ i = 3) : Padded w i := by
  let v := w.max nw + 1
  have low : Below w v := fun _ h => Nat.lt_succ_of_le (le_max_of_mem h)
  obtain ⟨u,d⟩ : ∃ u : Word, u = [v] ∧ i = 2 ∨ u = [v,v] ∧ i = 3 := by
    rcases hi with h|h
    · exact ⟨[v],Or.inl ⟨rfl,h⟩⟩
    · exact ⟨[v,v],Or.inr ⟨rfl,h⟩⟩
  have bd : Bounded 2 (u ++ w) := by
    intro x
    rw [count_append]
    by_cases hx : x = v
    · subst x
      rw [count_eq_zero.mpr (fun e => Nat.lt_irrefl _ (low v e))]
      rcases d with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
    · have no : x ∉ u := by rcases d with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [hx]
      rw [count_eq_zero.mpr no,Nat.zero_add]
      exact bw x
  have miss : v+1 ∉ u ++ w := by
    intro hv
    rcases mem_append.mp hv with h|h
    · rcases d with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp at h
    · have := low _ h
      omega
  refine ⟨u ++ w ++ [v+1],by simp,(add_fresh bd (by decide) miss).2,?_,
    fun m => join_short m u w i v d nw low⟩
  rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp <;> omega

theorem build_pad (w : Word) (nw : w ≠ []) (bw : Bounded 2 w)
    (s : Nat) (hs : s ≠ 1) : Padded w s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases z : s = 0
    · subst s
      exact ⟨w,nw,bw,rfl,fun _ => rfl⟩
    by_cases e : s = 2 ∨ s = 3
    · exact short_pad w nw bw s e
    obtain ⟨a,na,ba,la,ca⟩ := ih (s-2) (by omega) (by omega)
    obtain ⟨b,nb,bb,lb,cb⟩ := short_pad a na ba 2 (Or.inl rfl)
    refine ⟨b,nb,bb,by omega,?_⟩
    intro m
    rw [cb,ca,← pad_add,show s-2+2=s by omega]

def Child (w : Word) (s : Nat) (u : Word) :=
  ∃ l : Word, ∃ v : Nat, u = l ++ [v] ∧ Below l v ∧ l ≠ [] ∧
    Bounded 2 u ∧ u.length = w.length + s + 1 ∧
    (∀ m : Mode, C (score m) l = pad s (C (score m) w)) ∧
    (∀ m : Mode, C (score m) u = lift (pad s (C (score m) w)))

theorem build_child (w : Word) (nw : w ≠ []) (bw : Bounded 2 w)
    (s : Nat) (hs : s ≠ 1) : ∃ u : Word, Child w s u := by
  obtain ⟨l,nl,bl,ll,cl⟩ := build_pad w nw bw s hs
  let v := l.max nl + 1
  have low : Below l v := fun _ h => Nat.lt_succ_of_le (le_max_of_mem h)
  have miss : v ∉ l := fun e => Nat.lt_irrefl _ (low v e)
  refine ⟨l ++ [v],l,v,rfl,low,nl,(add_fresh bl (by decide) miss).2,by simp [ll],cl,?_⟩
  intro m
  rw [← cl m]
  exact funext (freshC m low)

variable {w u w' u' : Word}

theorem Child.series (h : Child w s u) (m : Mode) :
    C (score m) u = lift (pad s (C (score m) w)) := by
  obtain ⟨_,_,_,_,_,_,_,_,e⟩ := h
  exact e m

theorem Child.score_eq (h : Child w s u) (m : Mode) :
    score m u = D (score m) w + s*score m w := by
  change C (score m) u 0 = _
  rw [h.series m,childH]
  rfl

theorem Child.cut_eq (h : Child w s u) (m : Mode) :
    D (score m) u = score m u + C (score m) w 2 + s*D (score m) w +
      score m w * tri s := by
  change C (score m) u 1 = _
  rw [h.series m,childD,lastD,Nat.zero_mul,Nat.add_zero,h.score_eq m]
  rfl

theorem Child.deletion (h : Child w s u) :
    ∃ l : Word, ∃ v : Nat, u = l ++ [v] ∧ Below l v ∧ l ≠ [] ∧
      H l = H w ∧ T l = T w := by
  obtain ⟨l,v,e,low,nl,_,_,a,_⟩ := h
  refine ⟨l,v,e,low,nl,?_,?_⟩
  · change C H l 0 = _
    rw [a hare,pad_zero]
    rfl
  · change C T l 0 = _
    rw [a tortoise,pad_zero]
    rfl

def absN (f : Seq) := gap (2*f 0*f 2) (f 1*(f 1+f 0))

theorem Child.gcd (h : Child w s u) :
    Nat.gcd (H u) (2*H w*D H u) = Nat.gcd (H u) (absN (C H w)) := by
  change Nat.gcd (C H u 0) (2*C H w 0*C H u 1) = Nat.gcd (C H u 0) _
  rw [h.series hare,childH,childD]
  simpa only [Nat.zero_mul,Nat.add_zero,absN] using
    last_gcd_scaled (C H w 0) (C H w 1) (C H w 2) s 0

theorem Child.unit (h : Child w s u) (e : Nat.gcd (H u) (absN (C H w)) = 1) :
    UnitJet (C H u) := by
  rw [← h.gcd] at e
  have d := Nat.gcd_dvd_gcd_of_dvd_right (H u) (Nat.dvd_mul_left (D H u) (2*H w))
  rw [e] at d
  exact Nat.eq_one_of_dvd_one d

theorem Child.bounds (h : Child w s u) (hs : 2 ≤ s)
    (p : 2 ≤ H w) (l : w.length ≤ 2*H w) (q : 0 < T w) :
    2 ≤ H u ∧ 0 < T u ∧ u.length < 2*H u := by
  have e : H u = _ := h.score_eq hare
  have f : T u = _ := h.score_eq tortoise
  obtain ⟨_,_,_,_,_,_,len,_,_⟩ := h
  have r := Nat.mul_le_mul_right (H w) hs
  have g := Nat.mul_le_mul_left s p
  have z := Nat.mul_pos (by omega : 0 < s) q
  change H u = D H w + s * H w at e
  change T u = D T w + s * T w at f
  omega

/-- Every sufficiently large member of the given progression coprime to the
absolute invariant has a genuine unit child. Even output counts are allowed. -/
theorem realize {x a : Nat} (hw : Good x w)
    (large : D H w + 2*H w ≤ a) (r : a % H w = D H w % H w)
    (unit : Nat.gcd a (absN (C H w)) = 1) :
    ∃ s : Nat, ∃ u : Word, 2 ≤ s ∧ Child w s u ∧ H u = a ∧ Good a u ∧
      UnitJet (C H u) ∧ u.length < 2*a ∧
      ∃ l : Word, ∃ v : Nat, u = l ++ [v] ∧ Below l v ∧ l ≠ [] ∧
        0 < H l ∧ 0 < T l := by
  obtain ⟨bw,p,_,q,len⟩ := hw
  change 2 ≤ H w at p
  change 0 < T w at q
  have nw : w ≠ [] := by
    intro e
    subst w
    have z : H [] = 1 := empty hare
    omega
  obtain ⟨i,j,eq⟩ := Nat.mod_eq_mod_iff.mp r
  have le : i ≤ j := by
    apply Classical.byContradiction; intro hn
    have := Nat.mul_le_mul_right (H w) (show j+1 ≤ i by omega)
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_mul] at eq
  have e : a = D H w + s*H w := by omega
  have hs : 2 ≤ s := by
    apply Classical.byContradiction; intro hn
    have := Nat.mul_le_mul_right (H w) (show s ≤ 1 by omega)
    rw [Nat.one_mul] at this
    omega
  obtain ⟨u,h⟩ := build_child w nw bw s (by omega)
  have hu : H u = a := (h.score_eq hare).trans e.symm
  obtain ⟨pu,qu,lu⟩ := h.bounds hs p len q
  obtain ⟨l,v,el,low,nl,hl,tl⟩ := h.deletion
  have cap : Bounded 2 u := by obtain ⟨_,_,_,_,_,b,_⟩ := h; exact b
  exact ⟨s,u,hs,h,hu,⟨cap,pu,Nat.le_of_eq hu,qu,Nat.le_of_lt lu⟩,h.unit (hu.symm ▸ unit),
    by omega,l,v,el,low,nl,by omega,by omega⟩

theorem word_descent (c : Child w s u) (c' : Child w' t u')
    (p : 0 < H w) (hf : Nat.gcd (H w) (D H w) = 1)
    (hg : Nat.gcd (H w') (D H w') = 1)
    (pos : 0 < H u) (hit : Aligned (k+1) (C H u) (C H u'))
    (different : ¬ Aligned (k+2) (C H w) (C H w')) :
    0 < delta (C H w) (C H w') ∧
      H u * Nat.gcd (H w) (H w') ∣ delta (C H w) (C H w') := by
  change 0 < C H u 0 at pos
  change _ ∧ C H u 0 * _ ∣ _
  rw [c.series hare,c'.series hare] at hit
  rw [c.series hare] at pos ⊢
  exact descent p hf hg pos hit different

/-! ### A finite divisor bound for each pair of classes -/

def divisors (d : Nat) : List Nat :=
  (range (d+1)).filter (fun x => decide (0 < x ∧ x ∣ d))

private theorem list_bound {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,nd⟩ := nodup_cons.mp nd
    have mem : x ∈ ys := sub mem_cons_self
    have incl : xs ⊆ ys.erase x := by
      intro z hz
      exact (mem_erase_of_ne (show z ≠ x by grind)).mpr (sub (mem_cons_of_mem _ hz))
    have le := ih nd incl
    rw [length_erase_of_mem mem] at le
    have pos := length_pos_of_mem mem
    rw [length_cons]
    omega

def Hit (k : Nat) (f g : Seq) (z : Nat × Nat) :=
  0 < lift (pad z.1 f) 0 ∧ Aligned (k+1) (lift (pad z.1 f)) (lift (pad z.2 g))

theorem divisor_bound (p : 0 < f 0) (q : 0 < g 0) (hf : UnitJet f) (hg : UnitJet g)
    (different : ¬ Aligned (k+2) f g)
    (pairs : List (Nat × Nat)) (nd : pairs.Nodup)
    (hits : ∀ z ∈ pairs, Hit k f g z) :
    pairs.length ≤ (divisors (delta f g)).length := by
  let a : Nat × Nat → Nat := fun z => lift (pad z.1 f) 0
  have eq (z) (h : z ∈ pairs) : a z = lift (pad z.2 g) 0 :=
    (same_record (hits z h).2).1
  have inj : (pairs.map a).Nodup := by
    rw [Nodup,pairwise_map]
    have aux (l : List (Nat × Nat)) (nl : l.Nodup) (hl : l ⊆ pairs) :
        l.Pairwise (fun x y => a x ≠ a y) := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        obtain ⟨nm,ns⟩ := nodup_cons.mp nl
        refine pairwise_cons.mpr ⟨?_,ih ns (fun _ h => hl (mem_cons_of_mem _ h))⟩
        intro y hy e
        have lft := shifts_unique (s:=x.1) (t:=y.1) p e
        have rgt := shifts_unique q ((eq x (hl mem_cons_self)).symm.trans
          (e.trans (eq y (hl (mem_cons_of_mem _ hy)))))
        exact nm ((Prod.ext lft rgt).symm ▸ hy)
    exact aux pairs nd (fun _ h => h)
  have sub : pairs.map a ⊆ divisors (delta f g) := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hn
    obtain ⟨pos,hit⟩ := hits z hz
    obtain ⟨nz,dv⟩ := descent p hf hg pos hit different
    have dvd : a z ∣ delta f g := Nat.dvd_trans (Nat.dvd_mul_right _ _) dv
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd nz dvd)),
      decide_eq_true ⟨pos,dvd⟩⟩
  simpa using list_bound inj sub

theorem agree_pad (h : Agree k f g) (n : Nat) : Agree k (pad n f) (pad n g) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i hi
    exact ps_ext (fun j hj => ih j (Nat.le_trans hj hi))

/-- For arbitrary order, use the other linear quotient as the shift. This
avoids signed arithmetic while aligning the least nonnegative residues. -/
theorem normalize (p : 0 < f 0) :
    Aligned (k+1) f g ↔ Agree (k+1) (pad (g 1 / g 0) f) (pad (f 1 / f 0) g) := by
  constructor
  · intro h
    obtain ⟨e,r⟩ := same_record h
    obtain ⟨s,t,a⟩ := h
    have y := a 1 (by omega)
    rw [pad_one,pad_one,← e] at y
    rw [← e] at r ⊢
    have u := Nat.mod_add_div (f 1) (f 0)
    have v := Nat.mod_add_div (g 1) (f 0)
    rw [Nat.mul_comm (f 0)] at u v
    have m : (f 1 / f 0) + s = (g 1 / f 0) + t := by
      apply Nat.eq_of_mul_eq_mul_right p
      rw [Nat.add_mul,Nat.add_mul]
      omega
    have z := agree_pad a (g 1 / f 0)
    rw [← pad_add,← pad_add,Nat.add_comm t,← m,Nat.add_comm s,pad_add,pad_add] at z
    exact undo_pad z
  · exact fun h => ⟨_,_,h⟩

theorem one_class : Aligned 1 f g ↔ f 0 = g 0 ∧ f 1 % f 0 = g 1 % g 0 := by
  refine ⟨same_record,?_⟩
  rintro ⟨e,r⟩
  rw [← e] at r
  obtain ⟨s,t,h⟩ := Nat.mod_eq_mod_iff.mp r
  refine ⟨s,t,?_⟩
  intro i hi
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · rw [pad_zero,pad_zero,e]
  · rw [pad_one,pad_one,← e,h]

section Examples

private def leftJet : Seq
  | 0 => 2
  | 1 => 5
  | _ => 9

private def rightJet : Seq
  | 0 => 3
  | 1 => 10
  | _ => 24

/-- An actual sporadic collision of two different second-order classes. -/
example : Hit 0 leftJet rightJet (10,5) ∧ delta leftJet rightJet = 25 ∧
    ¬ Aligned 2 leftJet rightJet := by
  rw [two_class (by decide : 0 < leftJet 0)]
  unfold Hit
  rw [one_class,childH,childH,childD,childD]
  decide

/-- Persisting agreement despite unequal input linear coefficients. -/
example : Aligned 2 leftJet (pad 3 leftJet) ∧
    lift (pad 7 leftJet) 1 = lift (pad 4 (pad 3 leftJet)) 1 := by
  exact ⟨⟨3,0,fun _ _ => rfl⟩,rfl⟩

end Examples

/-! ### Signed invariants and the quartic -/

/-- Signed numerator of the quadratic invariant. -/
def N (f : Seq) : Int :=
  2*(f 0 : Int)*(f 2 : Int) - (f 1 : Int)*(f 1 + (f 0 : Int))

/-- Third centered sum times the square of the count. -/
def M (f : Seq) : Int :=
  let b : Int := f 0
  let d : Int := f 1
  let e : Int := f 2
  let r : Int := f 3
  b*b*(6*r-6*e+d) - 3*b*d*(2*e-d) + 2*d*d*d

theorem N_pad (s : Nat) (f : Seq) : N (pad s f) = N f := by
  suffices h : ∀ g, N (ps g) = N g by
    induction s with
    | zero => rfl
    | succ s ih => rw [pad,h,ih]
  intro g
  simp only [N,ps,Int.natCast_add]
  grind

theorem M_pad (s : Nat) (f : Seq) : M (pad s f) = M f := by
  suffices h : ∀ g, M (ps g) = M g by
    induction s with
    | zero => rfl
    | succ s ih => rw [pad,h,ih]
  intro g
  simp only [M,ps,Int.natCast_add]
  grind

/-- The first three terms of z S₁(g) + d u z² g suffice. -/
theorem quartic_raw (g w : Seq) (d : Nat)
    (a0 : w 0 = g 1) (a1 : w 1 = g 1 + g 2 + d*g 0)
    (a2 : w 2 = g 1 + g 2 + g 3 + d*(g 1 + 2*g 0)) :
    let a : Int := w 0
    let b : Int := g 0
    let nd := N g + 2*d*b*b
    12*b*b*N w = a^4 - a^2*b^2 + 6*a^2*nd + 4*a*M g - 3*nd^2 := by
  simp only [N,M,a0,a1,a2,Int.natCast_add,Int.natCast_mul]
  grind

theorem Child.quartic (h : Child w s u) (m : Mode) :
    let a : Int := score m u
    let b : Int := score m w
    let f := C (score m) w
    12*b*b*N (C (score m) u) =
      a^4 - a^2*b^2 + 6*a^2*N f + 4*a*M f - 3*(N f)^2 := by
  have l := h.series m
  have z := quartic_raw (pad s (C (score m) w)) (C (score m) u) 0
    (by rw [l]; rfl) (by rw [l,Nat.zero_mul,Nat.add_zero];rfl)
    (by rw [l,Nat.zero_mul,Nat.add_zero];rfl)
  simp only [pad_zero,N_pad,M_pad,Int.natCast_zero,Int.mul_zero,Int.zero_mul,Int.add_zero] at z
  exact z

theorem aligned_N (h : Aligned (k+2) f g) : N f = N g := by
  obtain ⟨s,t,e⟩ := h
  rw [← N_pad s f,← N_pad t g]
  unfold N
  rw [e 0 (by omega),e 1 (by omega),e 2 (by omega)]

theorem aligned_M (h : Aligned (k+3) f g) : M f = M g := by
  obtain ⟨s,t,e⟩ := h
  rw [← M_pad s f,← M_pad t g]
  unfold M
  rw [e 0 (by omega),e 1 (by omega),e 2 (by omega),e 3 (by omega)]

theorem two_signed (p : 0 < f 0) :
    Aligned 2 f g ↔ f 0 = g 0 ∧ f 1 % f 0 = g 1 % g 0 ∧ N f = N g := by
  constructor
  · intro h
    obtain ⟨e,r⟩ := same_record h
    exact ⟨e,r,aligned_N h⟩
  · rintro ⟨e,r,n⟩
    refine (two_class p).mpr ⟨e,r,(same_N p e).mpr ?_⟩
    unfold N at n
    rw [← e] at n
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,show ((2 : Nat) : Int) = 2 by rfl]
    omega

private theorem third_recovery (p : 0 < f 0) (e : Agree 2 f g)
    (r : M f = M g) : Agree 3 f g := by
  intro i hi
  by_cases h : i ≤ 2
  · exact e i h
  have idx : i = 3 := by omega
  subst i
  unfold M at r
  dsimp only at r
  rw [← e 0 (by decide),← e 1 (by decide),← e 2 (by decide)] at r
  have nz : (f 0 : Int) ≠ 0 := by omega
  have eq : (f 0 : Int) * f 0 * (6*(f 3 : Int)-6*f 2+f 1) =
      (f 0 : Int) * f 0 * (6*(g 3 : Int)-6*f 2+f 1) := by omega
  have := Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero nz nz) eq
  omega

theorem three_class (p : 0 < f 0) :
    Aligned 3 f g ↔ f 0 = g 0 ∧ f 1 % f 0 = g 1 % g 0 ∧ N f = N g ∧ M f = M g := by
  constructor
  · intro h
    obtain ⟨e,r⟩ := same_record h
    exact ⟨e,r,aligned_N h,aligned_M h⟩
  · rintro ⟨e,r,n,m⟩
    obtain ⟨s,t,a⟩ := (two_signed p).mpr ⟨e,r,n⟩
    exact ⟨s,t,third_recovery (by rw [pad_zero]; exact p) a
      (by rw [M_pad,M_pad,m])⟩

#print axioms normalize
#print axioms one_class
#print axioms two_class
#print axioms determinant_zero
#print axioms persistent
#print axioms recover
#print axioms descent
#print axioms shifts_unique
#print axioms build_pad
#print axioms build_child
#print axioms Child.series
#print axioms Child.score_eq
#print axioms Child.cut_eq
#print axioms Child.deletion
#print axioms Child.gcd
#print axioms Child.unit
#print axioms Child.bounds
#print axioms realize
#print axioms word_descent
#print axioms divisor_bound
#print axioms N_pad
#print axioms M_pad
#print axioms aligned_N
#print axioms aligned_M
#print axioms two_signed
#print axioms three_class
#print axioms quartic_raw
#print axioms Child.quartic

end
end Threshold.Projection
