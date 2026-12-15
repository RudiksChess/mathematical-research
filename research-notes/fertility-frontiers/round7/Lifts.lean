import Leading
namespace Threshold
open Joint Fertility Mode List
noncomputable section
variable {s : Mode} {a b : Word} {m i j p q : Nat}

theorem chainC (f : Score) (w : Word) (i j : Nat) :
    cuts (forest f i) (forest f j) [] w = C f w (i+j+1) := by
  induction j generalizing i with
  | zero => exact (rightC f w i).symm
  | succ j ih =>
    rw [forest, assocCut]
    have e : cuts (forest f i) f [] = forest f (i+1) := funext (fun x => (rightC _ x _).symm)
    rw [e, ih, show i+1+j=i+(j+1) by omega]

theorem runCuts (f : Score) (l : Word) (m k : Nat) :
    cuts f H l (replicate k m) = ps (fun i => f (l ++ replicate i m)) k := by
  induction k generalizing l with
  | zero => simp [cuts,H,empty,ps]
  | succ k ih =>
    rw [ps_shift,replicate_succ,cuts,ih]
    rw [show H (m::replicate k m) = 1 from (rules hare (k:=1) (by decide)).pure m (k+1)]
    simp [replicate_succ]

theorem runH (h : Below a m) (i k : Nat) :
    C H (a ++ replicate (k+1) m) (i+1) =
      C H a (i+(k+1)+1) + ps (fun j => C H (a ++ replicate (j+1) m) i) k := by
  have aux (l x : Word) (hx : Below x m) :
      cuts (forest H i) H l (x ++ replicate (k+1) m) =
      cuts (forest H i) (forest H (k+1)) l x +
      ps (fun j => C H (l ++ x ++ replicate (j+1) m) i) k := by
    induction x generalizing l with
    | nil =>
      rw [nil_append, runCuts, ps_shift, cuts, show forest H (k+1) [] = 1 from forest_empty _ _]
      simp [C]
    | cons x xs ih =>
      rw [cons_append, cuts, ← cons_append, show H ((x::xs) ++ replicate (k+1) m) = _ from hare_root _ hx,
        ih _ (fun z hz => hx z (by simp [hz]))]
      conv => rhs; lhs; rw [cuts]
      simp [H,Nat.add_assoc]
  rw [rightC, aux _ _ h, chainC, nil_append]

theorem leadHaux (h : Below a m) (x : Lead (C H a) i p)
    (n k : Nat) (le : n+k ≤ i) :
    C H (a ++ replicate k m) n = C H a (n+k) := by
  induction n generalizing k with
  | zero => simpa [C,H,forest] using hare_root k h
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [runH h, ps_zero, Nat.add_zero, show n+1+(k+1)=n+(k+1)+1 by omega]
      intro j hj
      rw [ih _ (by omega), x.1 _ (by omega)]

theorem leadH (h : Below a m) (x : Lead (C H a) i p)
    (k : Nat) (le : k ≤ i) :
    Lead (C H (a ++ replicate k m)) (i-k) p := by
  refine ⟨fun l hl => ?_,?_,x.2.2⟩
  · rw [leadHaux h x _ _ (by omega), x.1 _ (by omega)]
  · rw [leadHaux h x _ _ (by omega), Nat.sub_add_cancel le, x.2.1]

theorem leadFreshT (h : Below a m) (x : Lead (C T a) (i+1) p) :
    Lead (C T (a ++ [m])) i p := by
  refine ⟨fun l hl => ?_,?_,x.2.2⟩
  · rw [freshC tortoise h, ps_zero (fun j hj => x.1 _ (by omega))]
  · rw [freshC tortoise h, ps_sparse (i:=i) (by omega) (fun j hj hn => x.1 _ (by omega)),x.2.1]

theorem repeatT (h : Below a (m+1)) (x : Lead (C T (a++[m])) i p) (k : Nat) :
    Lead (C T (a++replicate (k+1) m)) i p := by
  induction k with
  | zero => exact x
  | succ k ih =>
    rw [replicate_succ', ← append_assoc, replicate_succ', ← append_assoc] at *
    have e := tgap (below_append.mpr ⟨h,below_run (r:=k) (Nat.lt_succ_self _)⟩)
      (show Below [] m by simp [Below])
    simp only [append_nil] at e
    rw [funext e]
    simpa using convLead ih (show Lead (C T []) 0 1 from
      ⟨fun j hj => by omega,empty _,by decide⟩)

theorem gapT (ha : Below a (m+1)) (hb : Below b m)
    (x : Lead (C T (a++[m])) i p) (y : Lead (C T b) j q) (k : Nat) :
    Lead (C T (a++[m]++b++replicate (k+1) m)) (i+j) (p*q) := by
  apply repeatT
  · exact below_append.mpr ⟨below_append.mpr ⟨ha,by simp [Below]⟩,below_mono hb (by omega)⟩
  · rw [funext (tgap ha hb)]
    exact convLead x y
