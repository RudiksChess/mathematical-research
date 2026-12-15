import Series
namespace Threshold
open Joint Fertility Mode List
noncomputable section
variable {s : Mode} {a b : Word} {m i j p q : Nat}

/- Adapted from Joint.tortoise_gap. Earlier copies of m may occur in a. -/
theorem tg (ha : Below a (m+1)) (hb : Below b m) :
    T (a ++ [m] ++ b ++ [m]) = T (a ++ [m]) * T b := by
  apply (counts tortoise _).unique
  have inj : ∀ x y u v : Word, Pass tortoise x (a ++ [m]) → Pass tortoise y b →
      Pass tortoise u (a ++ [m]) → Pass tortoise v b →
      x ++ m::y = u ++ m::v → x = u ∧ y = v := by
    intro x y u v hx _ hu _ h
    obtain ⟨e,e'⟩ := append_inj h (hx.data.1.trans hu.data.1.symm)
    exact ⟨e,(cons.inj e').2⟩
  apply ((counts tortoise (a ++ [m])).mul (counts tortoise b)
      (fun x y => x ++ m::y) inj).congr
  intro x
  constructor
  · rintro ⟨l,r,hl,hr,rfl⟩
    exact Pass.node hl hr (below_append.mpr
      ⟨ha, by simp [Below,leftBound]⟩) hb
  · intro h
    obtain ⟨l,r,p,q,rfl,e,hl,hr,_,hq⟩ := invert h
    rcases append_eq_append_iff.mp e with ⟨u,rfl,hu⟩ | ⟨u,hu,rfl⟩
    · have hn : u = [] := by
        by_cases h0 : u = []
        · exact h0
        · exact (suf hl (below_append.mp (hu ▸ hb : Below (u ++ q) m)).1 h0).elim
      subst u
      simp at hu hl
      subst q
      exact ⟨l,r,hl,hr,rfl⟩
    · have hn : u = [] := by
        rcases eq_nil_or_concat u with h0 | ⟨t,y,ht⟩
        · exact h0
        rw [concat_eq_append] at ht
        subst u
        rw [← append_assoc] at hu
        have hy : [m] = [y] := (append_inj' hu rfl).2
        simp at hy
        exact (Nat.lt_irrefl _ (hq m (by simp [hy]))).elim
      subst u
      simp at hu hr
      subst p
      exact ⟨l,r,hl,hr,rfl⟩

theorem tgap (ha : Below a (m+1)) (hb : Below b m) (i : Nat) :
    C T (a ++ [m] ++ b ++ [m]) i = conv (C T (a ++ [m])) (C T b) i := by
  by_cases nb : b = []
  · subst b
    simp only [append_nil]
    have aux (w : Word) (hw : Below w (m+1)) (k : Nat) :
        C T (w ++ [m] ++ [m]) k = ps (C T (w ++ [m])) k := by
      induction k generalizing w with
      | zero => simpa [T, empty] using tg hw (show Below [] m by simp [Below])
      | succ k ih =>
        have z : T (w ++ [m] ++ [m]) = T (w ++ [m]) := by
          simpa [T,empty] using tg hw (show Below [] m by simp [Below])
        change cuts T (forest T k) [] _ = _
        rw [cut_cat, nil_append, cuts, cuts, forest_empty, Nat.mul_one, z, pre_congr
            (h:=fun x => ps (C T x) k) _, pre_ps]
        · have he : ps (fun i => pre T (fun x => C T x i) [] (w ++ [m])) k +
              T (w ++ [m]) * ps (fun _ => 1) k = ps (fun i => C T (w ++ [m]) (i+1)) k := by
            rw [← ps_mul, ← ps_plus]
            apply ps_ext
            intro l _
            rw [Nat.mul_one]
            exact preC tortoise _ _
          have o : C T [m] k = ps (fun _ => 1) k := by
            have e := freshC tortoise (w:=[]) (m:=m) (by simp [Below]) k
            simpa [C,T,forest_empty] using e
          rw [show forest T k [m] = _ from o, ps_shift]
          change _ = T _ + _
          omega
        · intro x y e ny
          obtain ⟨u,l,r⟩ := (eq_nil_or_concat y).resolve_left ny
          rw [concat_eq_append] at r
          subst y
          rw [← append_assoc] at e
          obtain ⟨r,h⟩ := append_inj' e rfl
          simp at h
          subst l
          exact ih _ (below_append.mp (r ▸ hw : Below (x ++ u) (m+1))).2
    rw [aux a ha i]
    unfold conv
    apply ps_ext
    intro k _
    simp [C,T,forest_empty]
  apply convStep tortoise (Wall.low _ _ hb) (by simp) nb hb
  intro x y e ny
  obtain ⟨u,l,r⟩ := (eq_nil_or_concat y).resolve_left ny
  rw [concat_eq_append] at r
  subst y
  rw [← append_assoc] at e
  obtain ⟨r,h⟩ := append_inj' e rfl
  simp at h
  subst l
  exact tg (below_append.mp (r ▸ ha : Below (x ++ u) (m+1))).2 hb

theorem hareDown {x : Nat} (hx : x < m) (hb : Below b (m+1)) (a : Word) :
    H (a ++ [m] ++ (x::b)) = 0 := by
  generalize e : b.length = n
  induction n using Nat.strongRecOn generalizing b a with
  | ind n ih =>
    obtain rfl | ⟨r,y,d⟩ := eq_nil_or_concat b
    · exact bad hare _ _ _ (by simp) (by simpa [Below])
    rw [concat_eq_append] at d
    subst b
    simp at e
    specialize ih r.length (by omega) (b:=r) (below_append.mp hb).1
    have hy := hb y (by simp)
    apply Classical.byContradiction; intro hn
    obtain ⟨z,h⟩ := positive.mp (Nat.pos_of_ne_zero hn)
    rw [← cons_append, ← append_assoc, append_assoc a] at h
    obtain ⟨_,_,l,u,_,eq,_,hu,hl,_⟩ := invert h
    change Below l y at hl
    rcases append_eq_append_iff.mp eq with ⟨t,el,_⟩ | ⟨t,_,et⟩
    · cases t with
      | nil =>
        simp only [append_nil] at el
        rw [el] at eq
        have eu := append_cancel_left eq
        rw [← eu] at hu
        have hz := ih [] rfl
        exact (Nat.ne_of_gt (positive.mpr ⟨_,hu⟩)) hz
      | cons c cs =>
        rw [el] at eq
        rw [append_assoc] at eq
        have hc := append_cancel_left eq
        simp at hc
        have := hl m (by simp [el, hc.1])
        omega
    · rw [et, ← append_assoc] at hu
      exact (Nat.ne_of_gt (positive.mpr ⟨_,hu⟩)) (ih t rfl)


theorem hsep (a : Word) {b c : Word} {m : Nat} (hb : Below b m)
    (nb : b ≠ []) (hc : Below c (m+1)) : Wall hare (a ++ [m]) (b ++ [m] ++ c) := by
  intro l r he nr u v e nu
  obtain ⟨t,y,g⟩ := (eq_nil_or_concat r).resolve_left nr
  rw [concat_eq_append] at g
  subst r
  rw [← append_assoc] at he
  have h := (append_inj' he rfl).2
  simp at h
  subst y
  obtain ⟨x,b,rfl⟩ := exists_cons_of_ne_nil nb
  obtain ⟨y,u,rfl⟩ := exists_cons_of_ne_nil nu
  simp only [cons_append, cons.injEq] at e
  obtain ⟨rfl,e⟩ := e
  have lo : Below (b ++ [x]) (m+1) := by
    apply below_mono _ (Nat.le_succ m)
    simp only [Below,mem_append,mem_singleton]
    exact fun a ha => hb a (by simp; exact ha.symm)
  have all : Below (b ++ [m] ++ c) (m+1) := below_append.mpr
    ⟨below_append.mpr ⟨(below_append.mp lo).1, by simp [Below]⟩,hc⟩
  rw [e] at all
  exact hareDown (hb x (by simp)) (below_append.mp all).1 _
def Lead (f : Nat → Nat) (i p : Nat) : Prop :=
  (∀ j, j < i → f j = 0) ∧ f i = p ∧ 0 < p

theorem ps_zero {f : Nat → Nat} {n : Nat} (e : ∀ j, j ≤ n → f j = 0) :
    ps f n = 0 := by
  induction n with
  | zero => exact e 0 (by omega)
  | succ n ih => rw [ps,ih (fun j hj => e _ (by omega)),e _ (by omega)]

theorem ps_sparse {f : Nat → Nat} {n i : Nat} (hi : i ≤ n)
    (e : ∀ j, j ≤ n → j ≠ i → f j = 0) : ps f n = f i := by
  induction n with
  | zero => have : i = 0 := by omega
            subst i; rfl
  | succ n ih =>
    rw [ps]
    by_cases h : i = n+1
    · subst i
      rw [ps_zero (fun j hj => e _ (by omega) (by omega)), Nat.zero_add]
    · rw [e _ (by omega) (by omega), Nat.add_zero, ih (by omega) (fun j hj => e _ (by omega))]

theorem convLead {f g : Nat → Nat} (x : Lead f i p) (y : Lead g j q) :
    Lead (conv f g) (i+j) (p*q) := by
  refine ⟨?_,?_,Nat.mul_pos x.2.2 y.2.2⟩
  · intro k hk
    apply ps_zero
    intro l hl
    by_cases h : l < i
    · rw [x.1 _ h, Nat.zero_mul]
    · rw [y.1 _ (by omega),Nat.mul_zero]
  · unfold conv
    rw [ps_sparse (i:=i) (by omega),x.2.1, Nat.add_sub_cancel_left, y.2.1]
    intro l hl ne
    by_cases h : l < i
    · rw [x.1 _ h, Nat.zero_mul]
    · rw [y.1 _ (by omega),Nat.mul_zero]

theorem ps_last {f : Nat → Nat} {k : Nat} : f k ≤ ps f k := by
  cases k <;> simp [ps]

theorem wallLead (d : Wall s a b) (na : a ≠ []) (nb : b ≠ [])
    (x : Lead (C (score s) a) i p) (y : Lead (C (score s) b) j q) :
    Lead (C (score s) (a++b)) (i+j+1) (p*q) := by
  have l := convLead x y
  have zero (k : Nat) (hk : k < i+j) : C (score s) (a++b) (k+1) = 0 := by
    have e := wallSum d na nb k
    rw [l.1 _ hk] at e
    exact Nat.eq_zero_of_le_zero (Nat.le_trans (ps_last (f:=fun i => C (score s) (a++b) (i+1)) (k:=k)) (Nat.le_of_eq e))
  refine ⟨?_,?_,l.2.2⟩
  · rintro (_|k) hk
    · exact d.zero na nb
    · exact zero k (by omega)
  · have e := wallSum d na nb (i+j)
    rw [ps_sparse (i:=i+j) (by omega) (fun k h e => zero k (by omega)), l.2.1] at e
    exact e
