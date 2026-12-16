import Quarter.Hare
import Quarter.Lifts

namespace Quarter.Upper
open Fertility Joint List
noncomputable section
local notation "H" => score Fertility.Mode.hare
variable {a b c w : Word} {x p s : ℕ}

def delta : Series := fun j => if j = 0 then 1 else 0
theorem delta_one : delta 0 = 1 := rfl
theorem conv_delta (f : Series) : conv delta f = f := by
  funext j
  simp [conv,delta,ite_mul]

theorem f_zero (w : Word) : F w 0 = H w := rfl

theorem singleton (x : ℕ) : F [x] = z := by
  have e := one_shift (w:=[]) (x:=x) (by simp [Below])
  rw [nil_append] at e
  rw [e]; funext j; exact forest_empty _ _

theorem pair_series (x : ℕ) : F [x,x] = conv z z := by
  have e := two_shift (w:=[]) (x:=x) (by simp [Below])
  rw [nil_append] at e
  have he (j : ℕ) : shift j (G []) = z := by funext n; exact forest_empty _ _
  rw [e,he,he]
  funext j
  cases j with
  | zero => rfl
  | succ j => rw [conv_z_step, timesU]

theorem Hare.pays (h : Hare w) : Pays (F w) 1 (w.length + 1) := by
  induction h with
  | singleton x => rw [Quarter.Upper.singleton]; exact pays_z
  | pair x =>
    rw [pair_series]
    exact (pays_z.prefactor (K:=z) (fun _ => le_rfl)).weaker (fun _ => le_rfl) (by simp)
  | lift ha h ih =>
    rw [one_spare h (series_norm _)]
    exact (ih.step .single).weaker (fun _ => le_rfl) (by simp)
  | lift2 ha h ih =>
    rw [two_spare h (series_norm _)]
    exact (ih.step .doubleOne).weaker (fun _ => le_rfl) (by simp)
  | join ha hb s h ia ib =>
    rw [sep_single s ha.ne hb.ne h]
    exact ((ia.mul ib).prefactor (K:=z) (fun _ => le_rfl)).weaker (fun _ => le_rfl)
      (by simp;omega)
  | join2 ha hb s h ia ib =>
    rw [sep_double s ha.ne hb.ne h]
    exact ((ia.mul ib).step .doubleTwo).weaker (fun _ => le_rfl) (by simp;omega)
  | three ha hb hc s _ t h ia ib ic =>
    rw [sep_triple s t ha.ne hb.ne hc.ne h]
    exact (((ia.mul ib).mul ic).prefactor (K:=doubled)
      (fun _ => Nat.le_add_right _ _)).weaker (fun _ => le_rfl) (by simp;omega)

theorem Hare.positive (h : Hare w) : 0 < H w := h.pays.const

theorem Hare.linear (h : Hare w) : 0 < F w 1 := by
  have e := h.pays 1
  simp only [pow_one,one_mul,Nat.factorial_one] at e
  omega

private theorem spare_eq {B : Series} {m : Mode} {n : ℕ}
    (h : Pays B 1 n) (e : F w = m.step B) (hn : 1 ≤ n) (hl : w.length ≤ n+2)
    (hp : 0 < p) :
    2 ≤ H w ∧ F w = m.step B ∧
    (Tree.threshold p s < w.length → Tree.Large p s B) := by
  refine ⟨?_,e,fun hg => Tree.threshold_large hp (hg.trans_le hl)
    (h.prefactor (K:=z) (fun _ => le_rfl))⟩
  rw [← f_zero w,e]
  have := h.spare_size m
  omega

theorem Hare.spare_single (ha : Hare a) (h : Below a x) (hp : 0 < p) :
    2 ≤ H (a++[x]) ∧ F (a++[x]) = Mode.single.step (F a) ∧
    (Tree.threshold p s < (a++[x]).length → Tree.Large p s (F a)) :=
  spare_eq ha.pays (one_spare h (series_norm _)) (by omega) (by simp) hp

theorem Hare.spare_double (ha : Hare a) (h : Below a x) (hp : 0 < p) :
    2 ≤ H (a++[x,x]) ∧ F (a++[x,x]) = Mode.doubleOne.step (F a) ∧
    (Tree.threshold p s < (a++[x,x]).length → Tree.Large p s (F a)) :=
  spare_eq ha.pays (two_spare h (series_norm _)) (by omega) (by simp) hp

theorem Hare.spare_pair (ha : Hare a) (hb : Hare b) (sep : Separated a b)
    (h : Below (a++b) x) (hp : 0 < p) :
    2 ≤ H (a++b++[x,x]) ∧ F (a++b++[x,x]) = Mode.doubleTwo.step (conv (F a) (F b)) ∧
    (Tree.threshold p s < (a++b++[x,x]).length → Tree.Large p s (conv (F a) (F b))) :=
  spare_eq (ha.pays.mul hb.pays) (sep_double sep ha.ne hb.ne h) (by omega) (by simp;omega) hp


theorem bal_double (h : Below a x) (na : a ≠ []) : bal (a++[x,x]) = bal a + 1 := by
  rw [show a++[x,x] = a++[x]++[x] by simp,bal_join,edge_pair,bal_last h na]
  simp [bal,Joint.cmp]

theorem Hare.separated_bal (ha : Hare a) (hb : Hare b) (s : Separated a b) :
    bal (a++b) = bal a + bal b - 1 := by
  rw [bal_join,Quarter.Upper.descend ha.positive hb.positive
      (s [] a b [] rfl (by simp) ha.ne hb.ne)]
  omega

theorem Hare.full_pair (ha : Hare a) (hb : Hare b) (s : Separated a b)
    (h : Below (a++b) x) :
    F (a++b++[x]) = conv z (conv (F a) (F b)) ∧
    H (a++b++[x]) = H a * H b ∧ bal (a++b++[x]) = bal a + bal b := by
  have e := sep_single s ha.ne hb.ne h
  refine ⟨e,?_,?_⟩
  · rw [← f_zero _,e,conv_zero,conv_zero,f_zero,f_zero,show z 0 = 1 by rfl,one_mul]
  · rw [bal_last h (by simp [ha.ne]),ha.separated_bal hb s]
    omega

theorem Hare.full_triple (ha : Hare a) (hb : Hare b) (hc : Hare c)
    (s : Separated a b) (t : Separated b c) (r : Separated (a++b) c)
    (h : Below (a++b++c) x) :
    F (a++b++c++[x,x]) = conv doubled (conv (conv (F a) (F b)) (F c)) ∧
    H (a++b++c++[x,x]) = H a * H b * H c ∧
    bal (a++b++c++[x,x]) = bal a + bal b + bal c - 1 := by
  have e := sep_triple s r ha.ne hb.ne hc.ne h
  refine ⟨e,?_,?_⟩
  · rw [← f_zero _,e,conv_zero,conv_zero,conv_zero,doubled_one,one_mul,f_zero,f_zero,f_zero]
  · have he : edge (a++b) c = edge b c := by
      obtain e | ⟨u,y,e⟩ := eq_nil_or_concat b
      · exact (hb.ne e).elim
      simp [e,concat_eq_append,edge]
    have ht := hb.separated_bal hc t
    rw [bal_join] at ht
    rw [bal_double h (by simp [ha.ne]),bal_join,he,ha.separated_bal hb s]
    omega

private theorem binary_bound (na : a ≠ []) : 2 * H a ≤ D H a := by
  have e (l u : Word) : H (l++u) ≤ cuts H H l u := by
    induction u generalizing l with
    | nil => simp [cuts,empty]
    | cons y u ih =>
      rw [cuts]
      exact le_trans (by simpa using ih (l++[y])) (Nat.le_add_left _ _)
  cases a with
  | nil => contradiction
  | cons y u =>
    rw [D,cuts,empty,one_mul,nil_append]
    have := e [y] u
    rw [singleton_append] at this
    omega

private theorem power_join {d e f : ℤ} {u v : ℕ} (hu : 2^d.toNat ≤ u)
    (hv : 2^e.toNat ≤ v) (hf : f ≤ d+e) :
    2^f.toNat ≤ u*v := by
  apply le_trans _ (Nat.mul_le_mul hu hv)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Hare.balance (h : Hare w) : 2 ^ (bal w).toNat ≤ H w := by
  induction h with
  | singleton x => simp [bal,(single x).one]
  | pair x => simp [bal,Joint.cmp,(double x).one]
  | lift ha h ih =>
    rw [binary _ _ _ h,bal_last h ha.ne]
    exact le_trans (power_join (d:=1) (by decide : 2^(1:ℤ).toNat ≤ 2) ih (by omega))
      (binary_bound ha.ne)
  | @lift2 a x ha h ih =>
    rw [bal_double h ha.ne]
    have e : D H a ≤ H (a++[x,x]) := by
      rw [show H (a++[x,x]) = G a 2 from hare_root 2 h]
      exact g_mono 1 a
    exact le_trans (power_join (by decide : 2^(1:ℤ).toNat ≤ 2) ih (by omega))
      ((binary_bound ha.ne).trans e)
  | join ha hb s h ia ib =>
    obtain ⟨_,e,b⟩ := ha.full_pair hb s h
    rw [e]
    exact power_join ia ib b.le
  | join2 ha hb s h ia ib =>
    rw [bal_double h (by simp [ha.ne]),ha.separated_bal hb s]
    have e := sep_double s ha.ne hb.ne h
    rw [← f_zero _,e]
    apply le_trans _ ((coeff_le _ (Nat.zero_le _)).trans (Mode.doubleTwo.bound _ 0))
    rw [conv_zero,f_zero,f_zero]
    exact power_join ia ib (by omega)
  | three ha hb hc s t r h ia ib ic =>
    obtain ⟨_,e,b⟩ := ha.full_triple hb hc s t r h
    rw [e]
    exact power_join (power_join ia ib le_rfl) ic (by omega)

end
end Quarter.Upper
