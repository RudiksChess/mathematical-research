import Quarter.Accounting
import Quarter.Guard

namespace Quarter.Upper
open Joint Fertility Interval Tree
noncomputable section
local notation "H" => Fertility.score Fertility.Mode.hare

/-- The ambient tortoise layout and the prime used for the threshold. -/
structure Context where
  T : Interval.Layout
  L : Lifts
  r : ℕ
  root : T.node 0 r
  levels_eq : T.V = levels T.W
  counts_eq : T.K = inside L
  p : ℕ
  hp : 0 < p
  s : ℕ

namespace Context
variable (C : Context)
abbrev Z := threshold C.p C.s

structure Place (i : ℕ) (w : Word) : Prop where
  read : Reads C.T.W i w
  safe : Protected C.T.W i w
  fits : i + w.length ≤ C.r+1

def Cut (i : ℕ) (n : ℕ) (d : ℤ) (f : Series) :=
  ∃ t : Tree, t.series = f ∧ t.Truncated C.p C.s ∧ Marked C.Z C.L t i n d

def Done (i : ℕ) (w : Word) :=
  Cut C i w.length (bal w) (F w)

def RootCut (i : ℕ) (w : Word) :=
  ∃ t : Tree, t.series = F w ∧ t.Truncated C.p C.s ∧ Marked C.Z C.L t i w.length (bal w) ∧
    (C.Z < w.length → ∃ m c, t = Tree.spare m c)

variable {C} {i n m : ℕ} {a b c w : Word} {d e : ℤ} {f g : Series}

theorem Place.left (h : C.Place i (a++b)) : C.Place i a :=
  ⟨h.read.left,h.safe.left,by have := h.fits; simp only [List.length_append] at this; omega⟩

theorem Place.right (h : C.Place i (a++b)) (s : Separated a b) (na : a ≠ []) :
    C.Place (i+a.length) b :=
  ⟨h.read.right,Protected.right h.read s na,by simpa [Nat.add_assoc] using h.fits⟩

theorem Place.minor (h : C.Place i w) (sp : Spare w) :
    bal w ≤ (raw C.L i w.length : ℤ) + 1 := by
  rw [raw_eq _ _ (List.length_pos_iff.mpr sp.ne)]
  exact spare_inside h.read h.safe sp C.T rfl C.levels_eq C.counts_eq C.root h.fits

theorem Cut.join (A : C.Cut i n d f) (B : C.Cut (i+n) m e g)
    {k : ℕ} {u : ℤ} {K : Series} (one : K 0 = 1)
    (h₁ : n+m ≤ k) (h₂ : k ≤ n+m+2) (h₃ : u ≤ d+e) :
    C.Cut i k u (conv K (conv f g)) := by
  obtain ⟨l,rfl,hl,ml⟩ := A
  obtain ⟨r,rfl,hr,mr⟩ := B
  exact ⟨.join K one l r,rfl,⟨hl,hr⟩,.join ml mr h₁ h₂ h₃⟩

theorem pair_cut (A : C.Done i a) (B : C.Done (i+a.length) b) :
    C.Cut i (a++b).length (bal a + bal b) (conv (F a) (F b)) := by
  rw [← conv_delta (conv _ _)]
  exact Cut.join A B delta_one (by simp) (by simp) le_rfl

theorem wrap (pl : C.Place i w) (sp : Spare w) {mode : Mode}
    (A : C.Cut i n d f)
    (facts : 2 ≤ H w ∧ F w = mode.step f ∧ (C.Z < w.length → Large C.p C.s f))
    (h₁ : n ≤ w.length) (h₂ : w.length ≤ n+2) (h₃ : bal w ≤ d+1) :
    C.RootCut i w := by
  have h := pl.minor sp
  by_cases big : C.Z < w.length
  · obtain ⟨c,rfl,hc,mc⟩ := A
    exact ⟨.spare mode c,facts.2.1.symm,⟨facts.2.2 big,hc⟩,
      .spare mc h₁ h₂ h₃ h,fun _ => ⟨mode,c,rfl⟩⟩
  exact ⟨.stop (F w) facts.1 sp.hare.linear,rfl,True.intro,.stop (le_of_not_gt big) h,
    fun e => (big e).elim⟩

def Smaller (C : Context) (w : Word) :=
  ∀ v : Word, v.length < w.length → ∀ i, C.Place i v → Hare v → C.Done i v

theorem expand (pl : C.Place i w) (sp : Spare w) (ih : C.Smaller w) : C.RootCut i w := by
  cases sp with
  | lift ha h =>
    exact wrap pl (.lift ha h) (ih _ (by simp) _ pl.left ha)
      (ha.spare_single h C.hp) (by simp) (by simp) (bal_last h ha.ne).le
  | lift2 ha h =>
    exact wrap pl (.lift2 ha h) (ih _ (by simp) _ pl.left ha)
      (ha.spare_double h C.hp) (by simp) (by simp) (bal_double h ha.ne).le
  | join2 ha hb s h =>
    have A := ih _ (by simp) _ pl.left.left ha
    have B := ih _ (by simp;omega) _ (pl.left.right s ha.ne) hb
    exact wrap pl (.join2 ha hb s h) (pair_cut A B)
      (ha.spare_pair hb s h C.hp) (by simp) (by simp;omega)
      (by rw [bal_double h (by simp [ha.ne]),ha.separated_bal hb s]; omega)

theorem RootCut.done (h : C.RootCut i w) : C.Done i w := by
  obtain ⟨t,e,ht,hm,_⟩ := h
  exact ⟨t,e,ht,hm⟩

theorem build (w : Word) (i : ℕ) (pl : C.Place i w) (hw : Hare w) : C.Done i w := by
  induction w using (measure (fun v : Word => v.length)).wf.induction generalizing i with
  | h w ih =>
    have ih' : C.Smaller w := ih
    by_cases e : H w = 1
    · exact ⟨.unit (F w) w.length (List.length_pos_iff.mpr hw.ne)
        (hw.pays.weaker (fun _ => le_rfl) (Nat.le_succ _)),rfl,True.intro,
          .unit (hw.unit_balance e)⟩
    cases hw with
    | singleton x => exact (e ((Joint.single x).one _)).elim
    | pair x => exact (e ((Joint.double x).one _)).elim
    | lift ha h => exact (expand pl (.lift ha h) ih').done
    | lift2 ha h => exact (expand pl (.lift2 ha h) ih').done
    | join2 ha hb s h => exact (expand pl (.join2 ha hb s h) ih').done
    | join ha hb s h =>
      obtain ⟨he,_,hd⟩ := ha.full_pair hb s h
      have A := ih' _ (by simp) _ pl.left.left ha
      have B := ih' _ (by simp;omega) _ (pl.left.right s ha.ne) hb
      unfold Done
      rw [he,hd]
      exact Cut.join A B rfl (by simp) (by simp;omega) le_rfl
    | three ha hb hc s t r h =>
      obtain ⟨he,_,hd⟩ := ha.full_triple hb hc s t r h
      have A := ih' _ (by simp) _ pl.left.left.left ha
      have B := ih' _ (by simp;omega) _ (pl.left.left.right s ha.ne) hb
      have D := ih' _ (by simp;omega) _ (pl.left.right r (by simp [ha.ne])) hc
      unfold Done
      rw [he,hd]
      exact Cut.join (pair_cut A B) D doubled_one (by simp;omega) (by simp;omega) (by omega)

theorem truncate (pl : C.Place i w) (sp : Spare w) : C.RootCut i w :=
  expand pl sp (fun v _ j => build v j)

end Context
end
end Quarter.Upper
