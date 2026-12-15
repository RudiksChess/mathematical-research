import Joint
import Joint.Balance
namespace Threshold
open Joint Fertility List Mode
noncomputable section
abbrev C (F : Score) (w : Word) (i : Nat) := forest F i w
abbrev H := score hare
abbrev T := score tortoise
variable {F G J : Score} {s : Mode} {a b w : Word} {m n : Nat}

def ps (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | i+1 => ps f i + f (i+1)

def conv (f g : Nat → Nat) (i : Nat) := ps (fun j => f j * g (i-j)) i

def pre (f g : Score) (l : Word) : Word → Nat
  | [] => 0
  | x::xs => f l * g (x::xs) + pre f g (l ++ [x]) xs

theorem cut_cat (f g : Score) (l w v : Word) :
    cuts f g l (w ++ v) = pre f (fun x => g (x ++ v)) l w + cuts f g (l ++ w) v := by
  induction w generalizing l with
  | nil => simp [pre]
  | cons x xs ih => simp [pre, cuts, ih, Nat.add_assoc]

theorem pre_congr {f g h : Score} {w : Word} (l : Word)
    (e : ∀ a b : Word, w = a ++ b → b ≠ [] → g b = h b) :
    pre f g l w = pre f h l w := by
  induction w generalizing l with
  | nil => rfl
  | cons x xs ih =>
    rw [pre, pre, e [] _ rfl (by simp), ih _ (fun a b t => e (x::a) b (by simp [t]))]

theorem pre_plus (f g h : Score) (l w : Word) :
    pre f (fun x => g x + h x) l w = pre f g l w + pre f h l w := by
  induction w generalizing l with
  | nil => simp [pre]
  | cons x xs ih => rw [pre, pre, pre, ih, Nat.mul_add]; omega

theorem pre_times (f g : Score) (l w : Word) (n : Nat) :
    pre f (fun x => g x * n) l w = pre f g l w * n := by
  induction w generalizing l with
  | nil => simp [pre]
  | cons x xs ih => rw [pre, pre, ih, Nat.add_mul, Nat.mul_assoc]

theorem pre_ps (f : Score) (g : Word → Nat → Nat) (l w : Word) (n : Nat) :
    pre f (fun x => ps (g x) n) l w = ps (fun i => pre f (fun x => g x i) l w) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ps, pre_plus, ih]

theorem ps_plus (f g : Nat → Nat) (n : Nat) :
    ps (fun j => f j + g j) n = ps f n + ps g n := by
  induction n <;> simp only [ps] <;> omega

theorem ps_mul (a : Nat) (f : Nat → Nat) (n : Nat) :
    ps (fun j => a * f j) n = a * ps f n := by
  induction n <;> simp_all [ps, Nat.mul_add]

theorem ps_shift (f : Nat → Nat) (n : Nat) :
    ps f (n+1) = f 0 + ps (fun i => f (i+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ps, ih, ps, Nat.add_assoc]

theorem ps_ext {f g : Nat → Nat} {n : Nat} (e : ∀ i, i ≤ n → f i = g i) :
    ps f n = ps g n := by
  induction n with
  | zero => exact e 0 (by omega)
  | succ n ih => rw [ps, ps, ih (fun i hi => e _ (by omega)), e _ (by omega)]

theorem ps_rev (f : Nat → Nat) (n : Nat) : ps (fun i => f (n-i)) n = ps f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ps_shift]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih]
    rw [ps, Nat.add_comm]

theorem preC (s : Mode) (w : Word) (n : Nat) :
    pre (score s) (forest (score s) n) [] w + score s w = C (score s) w (n+1) := by
  have h := cut_cat (score s) (forest (score s) n) [] w []
  simpa [C, forest, cuts, forest_empty, show (fun x => forest (score s) n x) = forest (score s) n from rfl] using h.symm

theorem advance (s : Mode) (w : Word) (g : Nat → Nat) (n : Nat) :
    pre (score s) (fun x => conv (C (score s) x) g n) [] w + score s w * ps g (n+1)
    = conv (C (score s) w) g (n+1) := by
  unfold conv
  rw [pre_ps, ps, ps_shift _ n]
  simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.mul_add, C, forest]
  rw [Nat.add_comm (score s w * ps _ _), Nat.add_comm _ (_ + _), Nat.add_assoc, Nat.add_comm (_ * ps _ _), ← ps_rev g n, ← ps_mul, ← ps_plus]
  congr 1
  apply ps_ext
  intro i _
  rw [pre_times, ← Nat.add_mul, preC]
  rfl

def Wall (s : Mode) (a b : Word) : Prop :=
  ∀ x y : Word, a = x ++ y → y ≠ [] →
  ∀ u v : Word, b = u ++ v → u ≠ [] → score s (y ++ u) = 0

theorem Wall.sub (p : Wall s a b) {x y : Word} (e : a = x ++ y) : Wall s y b :=
  fun l r h => p (x ++ l) r (by simp [e,h])

theorem Wall.zero (p : Wall s a b) (na : a ≠ []) (nb : b ≠ []) :
    score s (a ++ b) = 0 := p [] a rfl na b [] (by simp) nb

theorem Wall.low (s : Mode) (a : Word) (hb : Below b m) : Wall s (a ++ [m]) b := by
  intro x y e ny u v d nu
  obtain ⟨p,z,h⟩ := (eq_nil_or_concat y).resolve_left ny
  rw [concat_eq_append] at h
  subst y
  rw [← append_assoc] at e
  have := (append_inj' e rfl).2
  simp at this
  subst z
  exact bad s p m u nu (below_append.mp (d ▸ hb : Below (u ++ v) m)).1

theorem stop (f g : Score) (a b : Word)
    (hz : ∀ u v : Word, b = u ++ v → u ≠ [] → f (a ++ u) = 0) :
    cuts f g a b = f a * g b := by
  have aux (u v : Word) (e : b = u ++ v) (h : u ≠ []) : cuts f g (a ++ u) v = 0 := by
    induction v generalizing u with
    | nil => simp [cuts, hz u [] e h]
    | cons x xs ih =>
      rw [cuts, hz u _ e h, Nat.zero_mul, Nat.zero_add, append_assoc]
      exact ih _ (by simp [e]) (by simp)
  cases b with
  | nil => rfl
  | cons x xs => rw [cuts, aux [x] xs rfl (by simp), Nat.add_zero]

theorem wallStep (p : Wall s a b) (na : a ≠ []) (n : Nat) :
    C (score s) (a ++ b) (n+1) =
    pre (score s) (fun x => C (score s) (x ++ b) n) [] a + score s a * C (score s) b n := by
  unfold C
  rw [forest, cut_cat, nil_append, stop _ _ a b (p [] a rfl na)]

theorem wallSum (p : Wall s a b) (na : a ≠ []) (nb : b ≠ []) (n : Nat) :
    ps (fun i => C (score s) (a ++ b) (i+1)) n =
    conv (C (score s) a) (C (score s) b) n := by
  have step {a : Word} (p : Wall s a b) (na : a ≠ []) (k : Nat) :
      ps (fun i => C (score s) (a ++ b) (i+1)) k =
        pre (score s) (fun x => ps (C (score s) (x ++ b)) k) [] a +
        score s a * ps (C (score s) b) k := by
    rw [ps_ext (g := fun i => pre (score s) (fun x => C (score s) (x ++ b) i) [] a +
          score s a * C (score s) b i) (fun i _ => wallStep p na i), ps_plus, ps_mul, pre_ps]

  induction n generalizing a with
  | zero =>
    rw [step p na, pre_congr (g:=fun x => ps (C (score s) (x ++ b)) 0) (h:=fun _ => 0) _ (fun x y e ny => (p.sub e).zero ny nb)]
    have z (l : Word) : pre (score s) (fun _ => 0) l a = 0 := by
      clear step p na
      induction a generalizing l <;> simp_all [pre]
    rw [z, Nat.zero_add]
    rfl
  | succ n ih =>
    rw [step p na, ← advance, pre_congr (g:=fun x => ps (C (score s) (x ++ b)) (n+1))
      (h:=fun x => conv (C (score s) x) (C (score s) b) n) _]
    intro x y e ny
    rw [ps_shift, show C (score s) (y ++ b) 0 = 0 from (p.sub e).zero ny nb, Nat.zero_add]
    exact ih (p.sub e) ny

theorem assocCut (f g h : Score) (l w : Word) :
    cuts f (cuts g h []) l w = cuts (cuts f g l) h [] w := by
  induction w generalizing l with
  | nil => simp [cuts, Nat.mul_assoc]
  | cons x xs ih =>
    have split (u v : Word) :
        cuts (cuts f g l) h (x::u) v =
          f l * cuts g h (x::u) v + cuts (cuts f g (l++[x])) h u v := by
      induction v generalizing u with
      | nil => simp [cuts, Nat.add_mul, Nat.mul_assoc]
      | cons y ys i =>
        rw [cuts, cuts, cuts, cons_append, i, cuts,
          Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
        omega
    rw [cuts, cuts, cuts, nil_append, split [] xs, ih,
      cuts, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem rightC (F : Score) (w : Word) (n : Nat) :
    C F w (n+1) = cuts (forest F n) F [] w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    have eq : forest F (n+1) = cuts (forest F n) F [] := funext ih
    change cuts F (forest F (n+1)) [] w = _
    rw [eq, assocCut]
    rw [← eq]; rfl

theorem endCut (f g : Score) (l w : Word) :
    f (l++w) * g [] ≤ cuts f g l w := by
  induction w generalizing l with
  | nil => simp [cuts]
  | cons x xs ih =>
    rw [cuts]
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    simpa using ih (l++[x])

theorem incC (s : Mode) (w : Word) {i j : Nat} (p : i ≤ j) :
    C (score s) w i ≤ C (score s) w j := by
  induction p with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    apply Nat.le_trans ih
    rw [rightC]
    simpa only [nil_append,empty,Nat.mul_one] using endCut (forest (score s) j) (score s) [] w

theorem freshC (s : Mode) (h : Below w m) (i : Nat) :
    C (score s) (w ++ [m]) i = ps (fun j => C (score s) w (j+1)) i := by
  induction i with
  | zero => exact binary s w m h
  | succ i ih =>
    have aux (l x : Word) (hx : Below x m) :
        cuts (forest (score s) i) (score s) l (x ++ [m]) =
        cuts (forest (score s) i) (forest (score s) 1) l x +
        C (score s) (l ++ x ++ [m]) i := by
      induction x generalizing l with
      | nil =>
        simp only [nil_append,append_nil,cuts,empty, Nat.mul_one,forest_empty]
        rw [show score s [m] = 1 from (single m).one s,Nat.mul_one]
      | cons x xs hi =>
        rw [cons_append, cuts, ← cons_append, binary s _ _ hx, cuts,
          hi _ (fun y hy => hx _ (by simp [hy])), append_assoc l]
        simp [C,forest,cuts,Nat.add_assoc]
    rw [rightC, aux _ _ h, nil_append, ih, ps]
    have e : cuts (forest (score s) i) (forest (score s) 1) [] w =
        C (score s) w (i+1+1) := by
      rw [forest,forest,assocCut, rightC]
      have hh : forest (score s) (i+1) = cuts (forest (score s) i) (score s) [] :=
        funext (fun x => rightC _ x i)
      rw [hh]
    rw [e,Nat.add_comm]

theorem convStep (s : Mode) (p : Wall s a b) (na : a ≠ []) (nb : b ≠ [])
    (hb : Below b m)
    (d : ∀ x y : Word, a = x ++ y → y ≠ [] →
      score s (y ++ b ++ [m]) = score s y * score s b) (i : Nat) :
    C (score s) (a ++ b ++ [m]) i = conv (C (score s) a) (C (score s) b) i := by
  induction i generalizing a with
  | zero => exact d [] a rfl na
  | succ i ih =>
    have tail : cuts (score s) (forest (score s) i) a (b ++ [m]) =
        score s a * ps (C (score s) b) (i+1) := by
      obtain ⟨x,xs,rfl⟩ := exists_cons_of_ne_nil nb
      have van (l v : Word) (e : xs = l ++ v) :
          cuts (score s) (forest (score s) i) (a ++ [x] ++ l) (v ++ [m]) =
          score s (a ++ (x::xs) ++ [m]) := by
        have hz := p [] a rfl na (x::l) v (by simp [e]) (by simp)
        rw [← show a ++ [x] ++ l = a ++ (x::l) by simp] at hz
        induction v generalizing l with
        | nil =>
          rw [nil_append,cuts,hz,Nat.zero_mul,Nat.zero_add,cuts,forest_empty,Nat.mul_one]
          simp [e]
        | cons y ys hi =>
          rw [cons_append,cuts,hz,Nat.zero_mul,Nat.zero_add,append_assoc _ l]
          apply hi _ (by simp [e])
          simpa using p [] a rfl na (x::(l ++ [y])) ys (by simp [e]) (by simp)
      rw [cons_append, cuts, ← append_nil (a++[x]), van [] xs rfl, ← cons_append,
          d [] _ rfl na, ps_shift, Nat.mul_add, Nat.add_comm]
      rw [← freshC s hb]
      rfl
    rw [append_assoc a, ← advance]
    change cuts (score s) (forest (score s) i) [] _ = _
    rw [cut_cat, nil_append, tail]
    congr 1
    apply pre_congr
    intro x y e ny
    rw [← append_assoc]
    exact ih (p.sub e) ny (fun u v h => d (x++u) v (by simp [e,h]))

theorem wallFresh (p : Wall s a b) (na : a ≠ []) (nb : b ≠ [])
    (ha : Below a m) (hb : Below b m) (i : Nat) :
    C (score s) (a ++ b ++ [m]) i = conv (C (score s) a) (C (score s) b) i := by
  rw [freshC s (below_append.mpr ⟨ha,hb⟩), wallSum p na nb]
