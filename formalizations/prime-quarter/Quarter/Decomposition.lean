import Quarter.Upper
import Joint.Reduction

/-! The two shifts for actual hare words, coefficient by coefficient. -/
namespace Quarter.Upper
open Fertility Joint List
noncomputable section
local notation "H" => score Fertility.Mode.hare
variable {w : Word} {x : ℕ}

def G (w : Word) : Series := fun j => forest H j w

def F (w : Word) : Series
  | 0 => H w
  | j+1 => G w (j+1) - G w j

private def partialG (l w : Word) : Series
  | 0 => H (l ++ w)
  | j+1 => cuts H (forest H j) l w

private theorem shifted (l : Word) (hw : Below w x) (j : ℕ) :
    partialG l (w ++ [x]) (j+1) =
      partialG l (w ++ [x]) j + partialG l w (j+2) := by
  induction j generalizing w l with
  | zero =>
    induction w generalizing l with
    | nil =>
      simp [partialG,cuts,(single x).one,forest,empty,add_comm]
    | cons a w ih =>
      have hw' : Below w x := fun b h => hw b (mem_cons_of_mem _ h)
      simp only [partialG,cons_append,cuts] at ih ⊢
      have e : forest H 0 (a::(w ++ [x])) = forest H 1 (a::w) := binary _ _ _ hw
      rw [ih _ hw', e]
      simp only [forest,append_assoc,singleton_append]
      omega
  | succ j ih =>
    induction w generalizing l with
    | nil =>
      have e := ih [] (w:=[]) (by simp [Below])
      simp only [partialG, nil_append] at e ⊢
      rw [cuts,cuts,cuts,cuts,cuts,forest_empty,forest_empty]
      change _ * G [x] (j+1) + _ = _ * G [x] j + _ + _
      have ee : G [x] (j+1) = G [x] j + G [] (j+2) := by
        cases j <;> exact e
      rw [ee]
      simp [G,forest_empty]
      ring
    | cons a w id =>
      have hw' : Below w x := fun b h => hw b (mem_cons_of_mem _ h)
      have e : G ((a::w) ++ [x]) (j+1) = G ((a::w) ++ [x]) j + G (a::w) (j+2) := by
        cases j <;> exact ih [] hw
      simp only [partialG,cons_append,cuts] at id ⊢
      specialize id (l++[a]) hw'
      simp only [G,cons_append] at e
      rw [e,id]
      ring


private theorem twice (hw : Below w x) : H (w ++ [x,x]) = G w 2 := by
  simpa [replicate_succ, G] using hare_root 2 hw

private theorem shifted2 (l : Word) (hw : Below w x) (j : ℕ) :
    partialG l (w ++ [x,x]) (j+1) =
      partialG l (w ++ [x,x]) j + partialG l (w ++ [x]) j + partialG l w (j+3) := by
  induction j generalizing w l with
  | zero =>
    induction w generalizing l with
    | nil =>
      simp [partialG,cuts,(single x).one,(double x).one,forest,empty]
      ring
    | cons a w ih =>
      have hw' : Below w x := fun b h => hw b (mem_cons_of_mem _ h)
      simp only [partialG,cons_append,cuts] at ih ⊢
      have e : forest H 0 (a::(w ++ [x,x])) = forest H 2 (a::w) := twice hw
      rw [ih _ hw',e]
      simp only [append_assoc,singleton_append]
      omega
  | succ j ih =>
    induction w generalizing l with
    | nil =>
      have e : G [x,x] (j+1) = G [x,x] j + G [x] j + G [] (j+3) := by
        cases j <;> exact ih [] (w:=[]) (by simp [Below])
      have f : G [x] (j+1) = G [x] j + G [] (j+2) := by
        cases j <;> exact shifted [] (w:=[]) (by simp [Below]) _
      simp only [partialG,nil_append,cuts,forest_empty]
      simp only [G,forest_empty] at e f
      rw [e,f]
      ring
    | cons a w id =>
      have hw' : Below w x := fun b h => hw b (mem_cons_of_mem _ h)
      have e : G ((a::w) ++ [x,x]) (j+1) =
          G ((a::w) ++ [x,x]) j + G ((a::w) ++ [x]) j + G (a::w) (j+3) := by
        cases j <;> exact ih [] hw
      simp only [partialG,cons_append,cuts] at id ⊢
      specialize id (l++[a]) hw'
      simp only [G,cons_append] at e
      rw [e,id]
      ring


theorem conv_z_step (f : Series) (j : ℕ) :
    conv z f (j+1) = f (j+1) + conv z f j := by
  unfold conv
  rw [Finset.sum_range_succ']
  simp [z, Nat.succ_sub_succ_eq_sub, add_comm]

theorem one_shift (hw : Below w x) : F (w ++ [x]) = shift 1 (G w) := by
  funext j
  cases j with
  | zero => exact binary _ _ _ hw
  | succ j =>
    have e : G (w ++ [x]) (j+1) = G (w ++ [x]) j + G w (j+2) := by
      cases j <;> exact shifted [] hw _
    rw [F,e,Nat.add_sub_cancel_left]
    rfl

theorem one_series (hw : Below w x) :
    G (w ++ [x]) = conv z (shift 1 (G w)) := by
  funext j
  induction j with
  | zero =>
    rw [conv_zero]
    simpa [z] using (show G (w ++ [x]) 0 = shift 1 (G w) 0 from binary _ _ _ hw)
  | succ j ih =>
    have e : G (w ++ [x]) (j+1) = G (w ++ [x]) j + G w (j+2) := by
      cases j <;> exact shifted [] hw _
    rw [e,ih,conv_z_step,add_comm]
    rfl

theorem two_shift (hw : Below w x) :
    F (w ++ [x,x]) = fun j =>
      shift 2 (G w) j + timesU (conv z (shift 1 (G w))) j := by
  funext j
  cases j with
  | zero => exact twice hw
  | succ j =>
    have e : G (w ++ [x,x]) (j+1) =
        G (w ++ [x,x]) j + G (w ++ [x]) j + G w (j+3) := by
      cases j <;> exact shifted2 [] hw _
    rw [F,e,← one_series hw, timesU,shift, add_assoc,Nat.add_sub_cancel_left,add_comm]

theorem two_series (hw : Below w x) :
    G (w ++ [x,x]) = conv z (F (w ++ [x,x])) := by
  funext j
  induction j with
  | zero => rw [conv_zero]; simp [z,F]; rfl
  | succ j ih =>
    have e : G (w ++ [x,x]) (j+1) =
        G (w ++ [x,x]) j + G (w ++ [x]) j + G w (j+3) := by
      cases j <;> exact shifted2 [] hw _
    rw [conv_z_step,← ih,F,e]
    omega

theorem one_spare (hw : Below w x) (e : G w = conv z (F w)) :
    F (w ++ [x]) = Mode.single.step (F w) := by rw [one_shift hw,e]; rfl

theorem two_spare (hw : Below w x) (e : G w = conv z (F w)) :
    F (w ++ [x,x]) = Mode.doubleOne.step (F w) := by rw [two_shift hw,e]; rfl


private theorem cut_mono {f g : Score} (l u : Word) (h : ∀ v, f v ≤ g v) :
    cuts H f l u ≤ cuts H g l u := by
  induction u generalizing l with
  | nil => exact Nat.mul_le_mul_left _ (h [])
  | cons x xs ih =>
    rw [cuts,cuts]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h _)) (ih _)

theorem g_mono (j : ℕ) (v : Word) : G v j ≤ G v (j+1) := by
  induction j generalizing v with
  | zero =>
    cases v with
    | nil => simp [G,forest_empty]
    | cons a v =>
      change H _ ≤ cuts H H [] (a::v)
      rw [cuts,empty,one_mul]
      exact Nat.le_add_right _ _
  | succ j ih => exact cut_mono [] v ih

theorem series_norm (w : Word) : G w = conv z (F w) := by
  funext j
  induction j with
  | zero => rw [conv_zero]; simp [z,F]; rfl
  | succ j ih =>
    rw [conv_z_step,← ih,F]
    exact (Nat.sub_add_cancel (g_mono j w)).symm

theorem double_two {B : Series} (hw : Below w x)
    (e : G w = timesU (conv z B)) :
    F (w ++ [x,x]) = Mode.doubleTwo.step B := by
  rw [two_shift hw,e]; rfl


/-- The exact boundary hypothesis. It suffices to exclude positive
hare factors crossing from the left word into the right word. -/
def Separated (a b : Word) : Prop :=
  ∀ p u v q, a = p ++ u → b = v ++ q → u ≠ [] → v ≠ [] → H (u ++ v) = 0

private theorem cut_forced (l b : Word) (h : ∀ v q, b = v ++ q → v ≠ [] → H (l ++ v) = 0)
    (j : ℕ) : partialG l b (j+1) = H l * G b j := by
  have hz (t u : Word) (e : b = t ++ u) (nt : t ≠ []) :
      cuts H (forest H j) (l ++ t) u = 0 := by
    induction u generalizing t with
    | nil => rw [cuts,h _ _ e nt,zero_mul]
    | cons y u ih =>
      rw [cuts,h _ _ e nt,zero_mul,zero_add,append_assoc]
      exact ih (t++[y]) (by simp [e]) (by simp)
  cases b with
  | nil => rfl
  | cons y u => rw [partialG,cuts,hz [y] u rfl (by simp),add_zero]; rfl

private theorem partial_nil (l : Word) : partialG l [] = fun _ => H l := by
  funext j
  cases j <;> simp [partialG,cuts,forest_empty]

private theorem partial_start (u : Word) : partialG [] u = G u := by
  funext j
  cases j <;> rfl

private theorem partial_cons (l u : Word) (y j : ℕ) :
    partialG l (y::u) (j+1) = H l * G (y::u) j + partialG (l++[y]) u (j+1) := by
  rfl

private theorem conv_cons (l u : Word) (y j : ℕ) (f : Series) :
    conv (partialG l (y::u)) f (j+1) =
      H l * conv (G (y::u)) f j + conv (partialG (l++[y]) u) f (j+1) := by
  unfold conv
  rw [Finset.sum_range_succ',Finset.sum_range_succ' (f:=fun i =>
    partialG (l++[y]) u i * f (j+1-i))]
  simp only [partial_cons,add_mul,mul_assoc,Nat.succ_sub_succ_eq_sub,
    Finset.sum_add_distrib,Finset.mul_sum]
  simp only [partialG, append_assoc,singleton_append]
  ring

private theorem sep_aux (l u b : Word) (h : Separated (l ++ u) b)
    (hn : l ++ u ≠ []) (nb : b ≠ []) (j : ℕ) :
    partialG l (u++b) (j+1) = conv (partialG l u) (F b) j := by
  induction j generalizing l u with
  | zero =>
    induction u generalizing l with
    | nil =>
      rw [nil_append,cut_forced l b (fun v q e nv => by simpa using h [] _ v q rfl e hn nv),conv_zero,partial_nil]
      rfl
    | cons y u ih =>
      have hz : H ((y::u) ++ b) = 0 := h l _ _ [] rfl (by simp) (by simp) nb
      rw [cons_append,partial_cons,← cons_append,ih _ (by simpa using h)
        (by simp),conv_zero,conv_zero]
      change H l * H _ + _ = _
      rw [hz, mul_zero,zero_add]
      simp [partialG]
  | succ j ih =>
    induction u generalizing l with
    | nil =>
      rw [nil_append,cut_forced l b (fun v q e nv => by simpa using h [] _ v q rfl e hn nv),partial_nil,series_norm b]
      simp [conv,z,Finset.mul_sum]
    | cons y u id =>
      have h' : Separated ([] ++ (y::u)) b := by
        intro p t v q e
        exact h (l++p) t v q (by simpa using congrArg (l++·) e)
      have e := ih [] _ h' (by simp)
      rw [partial_start,partial_start] at e
      rw [cons_append,partial_cons,← cons_append,e,id _ (by simpa using h)
        (by simp),conv_cons]


theorem sep_series {a b : Word} (h : Separated a b) (na : a ≠ []) (nb : b ≠ []) :
    G (a ++ b) = timesU (conv (G a) (F b)) := by
  funext j
  cases j with
  | zero => exact h [] a b [] rfl (by simp) na nb
  | succ j =>
    have e := sep_aux [] a b h na nb j
    rw [partial_start,partial_start] at e
    exact e

theorem conv_z_assoc (f g : Series) : conv (conv z f) g = conv z (conv f g) := by
  funext j
  induction j with
  | zero => simp [z]
  | succ j ih =>
    rw [conv_z_step,← ih]
    generalize hu : conv z f = u
    have hs : ∀ j, u (j+1) = f (j+1) + u j := by rw [← hu]; exact conv_z_step f
    have h0 : u 0 = f 0 := by rw [← hu];simp [z]
    unfold conv
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (f:=fun i => f i * g (j+1-i))]
    simp only [hs,h0,add_mul,Finset.sum_add_distrib,
      Nat.succ_sub_succ_eq_sub]
    ring

theorem sep_product {a b : Word} (h : Separated a b) (na : a ≠ []) (nb : b ≠ []) :
    G (a ++ b) = timesU (conv z (conv (F a) (F b))) := by
  rw [sep_series h na nb,series_norm a,conv_z_assoc]

theorem sep_single {a b : Word} (h : Separated a b) (na : a ≠ []) (nb : b ≠ [])
    (hw : Below (a ++ b) x) :
    F (a ++ b ++ [x]) = conv z (conv (F a) (F b)) := by
  rw [one_shift hw,sep_product h na nb]; rfl

theorem sep_double {a b : Word} (h : Separated a b) (na : a ≠ []) (nb : b ≠ [])
    (hw : Below (a ++ b) x) :
    F (a ++ b ++ [x,x]) = Mode.doubleTwo.step (conv (F a) (F b)) :=
  double_two hw (sep_product h na nb)


theorem conv_u_left (f g : Series) : conv (timesU f) g = timesU (conv f g) := by
  funext j
  cases j with
  | zero => simp [timesU]
  | succ j =>
    unfold conv
    rw [Finset.sum_range_succ']
    simp [timesU, Nat.succ_sub_succ_eq_sub]

theorem conv_u_right (f g : Series) : conv f (timesU g) = timesU (conv f g) := by
  funext j
  cases j with
  | zero => simp [timesU]
  | succ j =>
    unfold conv
    rw [Finset.sum_range_succ]
    simp only [timesU,Nat.sub_self,mul_zero,add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [Nat.succ_sub hle]

def doubled : Series := fun j => z j + timesU (timesU (conv z z)) j

theorem doubled_one : doubled 0 = 1 := rfl

theorem full_double {B : Series} (hw : Below w x)
    (e : G w = timesU (timesU (conv z B))) :
    F (w ++ [x,x]) = conv doubled B := by
  have he : conv doubled B = fun j =>
      conv z B j + conv (timesU (timesU (conv z z))) B j := by
    funext j
    simp only [conv,doubled,add_mul,Finset.sum_add_distrib]
  rw [two_shift hw,e,he,conv_u_left,conv_u_left,conv_z_assoc]
  change (fun j => conv z B j + timesU (conv z (timesU (conv z B))) j) = _
  rw [conv_u_right]

theorem sep_triple {a b c : Word} (h : Separated a b) (hh : Separated (a++b) c)
    (na : a ≠ []) (nb : b ≠ []) (nc : c ≠ []) (hw : Below (a ++ b ++ c) x) :
    F (a ++ b ++ c ++ [x,x]) = conv doubled (conv (conv (F a) (F b)) (F c)) := by
  apply full_double hw
  rw [sep_series hh (by simp [na]) nc,sep_product h na nb,conv_u_left,conv_z_assoc]

end
end Quarter.Upper
