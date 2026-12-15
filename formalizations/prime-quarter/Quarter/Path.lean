import Quarter.HareBounds
import Quarter.Coordinates

namespace Quarter.Upper
open Fertility Joint List Quarter.Interval
noncomputable section
local notation "H" => score Fertility.Mode.hare
variable {a b c w : Word} {x i p : ℕ} {W : ℕ → ℕ}

def Protected (W : ℕ → ℕ) (i : ℕ) (w : Word) : Prop :=
  0 < i → ∀ v u : Word, w = v ++ u → v ≠ [] → H (W (i-1) :: v) = 0

theorem Protected.left (h : Protected W i (a++b)) : Protected W i a := by
  intro hi v u e nv
  exact h hi v (u++b) (by simp [e]) nv

theorem Protected.right (h : Reads W i (a++b)) (s : Separated a b) (na : a ≠ []) :
    Protected W (i+a.length) b := by
  obtain rfl | ⟨t,y,e⟩ := eq_nil_or_concat a
  · contradiction
  rw [concat_eq_append] at e
  subst a
  intro _ v u he nv
  rw [length_append,length_singleton,show i + (t.length + 1) - 1 = i + t.length by omega,
    h.left.last]
  exact s t [y] v u rfl he (by simp) nv

inductive Spare : Word → Prop where
  | lift {a x : _} (ha : Hare a) (h : Below a x) : Spare (a ++ [x])
  | lift2 {a x : _} (ha : Hare a) (h : Below a x) : Spare (a ++ [x,x])
  | join2 {a b x : _} (ha : Hare a) (hb : Hare b) (s : Separated a b)
      (h : Below (a++b) x) : Spare (a++b++[x,x])

theorem Spare.hare (h : Spare w) : Hare w := by
  cases h with
  | lift ha h => exact .lift ha h
  | lift2 ha h => exact .lift2 ha h
  | join2 ha hb s h => exact .join2 ha hb s h

theorem Spare.ne (h : Spare w) : w ≠ [] := h.hare.ne


theorem Hare.unit_balance (h : Hare w) (e : H w = 1) : bal w ≤ 0 := by
  have h' := h.balance
  rw [e] at h'
  by_contra! hb
  have := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ (bal w).toNat by omega)
  omega

private def Route (W : ℕ → ℕ) (i : ℕ) (w : Word) :=
  ∃ j v, Reads W j v ∧ j+v.length ≤ i+w.length ∧ Protected W j v ∧ Spare v ∧
    H v = H w ∧ bal w ≤ bal v ∧
    (Uniform 2 w → v=w ∧ j=i ∨ bal w < bal v)

private theorem Route.here (h : Reads W i w) (g : Protected W i w) (hs : Spare w) :
    Route W i w := ⟨_,_,h,le_rfl,g,hs,rfl,le_rfl,fun _ => Or.inl ⟨rfl,rfl⟩⟩

private theorem Route.extend {j : ℕ} (r : Route W j a) (l : j+a.length ≤ i+w.length)
    (e : H w = H a) (b : bal w ≤ bal a) (d : Uniform 2 w → bal w < bal a) :
    Route W i w := by
  obtain ⟨k,v,hv,hk,g,hs,he,hb,_⟩ := r
  exact ⟨_,_,hv,hk.trans l,g,hs,he.trans e.symm,b.trans hb,
    fun u => Or.inr ((d u).trans_le hb)⟩

private theorem unique_last (h : Below w x) (u : Uniform 2 (w++[x])) : False := by
  have hh := u x
  have nx : x ∉ w := fun hx => Nat.lt_irrefl x (h x hx)
  simp [count_append,count_eq_zero_of_not_mem nx] at hh

private theorem route (h : Hare w) (rd : Reads W i w) (g : Protected W i w)
    (hp : (H w).Prime) : Route W i w := by
  induction h generalizing i with
  | singleton x => rw [(single x).one] at hp; exact (hp.ne_one rfl).elim
  | pair x => rw [(double x).one] at hp; exact (hp.ne_one rfl).elim
  | lift ha h _ => exact .here rd g (.lift ha h)
  | lift2 ha h _ => exact .here rd g (.lift2 ha h)
  | join2 ha hb s h _ _ => exact .here rd g (.join2 ha hb s h)
  | join ha hb s h ia ib =>
    obtain ⟨_,e,d⟩ := ha.full_pair hb s h
    rw [e,Nat.prime_mul_iff] at hp
    rcases hp with ⟨pa,eb⟩|⟨pb,ea⟩
    · have := hb.unit_balance eb
      exact (ia rd.left.left g.left.left pa).extend (by simp) (by rw [e,eb,mul_one])
        (by omega) (fun u => (unique_last h u).elim)
    · have := ha.unit_balance ea
      exact (ib rd.left.right (Protected.right rd.left s ha.ne) pb).extend
        (by simp;omega) (by rw [e,ea,one_mul]) (by omega) (fun u => (unique_last h u).elim)
  | three ha hb hc s t r h ia ib ic =>
    obtain ⟨_,e,d⟩ := ha.full_triple hb hc s t r h
    have mul1 {a b : ℕ} : a*b = 1 ↔ a=1 ∧ b=1 := by
      constructor
      · intro eq
        exact ⟨Nat.eq_one_of_dvd_one ⟨b,eq.symm⟩,
          Nat.eq_one_of_dvd_one ⟨a,by rw [mul_comm,eq]⟩⟩
      · rintro ⟨rfl,rfl⟩; rfl
    rw [e,Nat.prime_mul_iff,Nat.prime_mul_iff,mul1] at hp
    rcases hp with ⟨⟨pa,eb⟩|⟨pb,ea⟩,ec⟩|⟨pc,ea,eb⟩
    · have := hb.unit_balance eb
      have := hc.unit_balance ec
      exact (ia rd.left.left.left g.left.left.left pa).extend (by simp)
        (by rw [e];simp [eb,ec]) (by omega) (by intro;omega)
    · have := ha.unit_balance ea
      have := hc.unit_balance ec
      exact (ib rd.left.left.right (Protected.right rd.left.left s ha.ne) pb).extend
        (by simp;omega) (by rw [e];simp [ea,ec]) (by omega) (by intro;omega)
    · have := ha.unit_balance ea
      have := hb.unit_balance eb
      exact (ic rd.left.right (Protected.right rd.left r (by simp [ha.ne])) pc).extend
        (by simp;omega) (by rw [e];simp [ea,eb]) (by omega) (by intro;omega)

/-- A prime hare count is preserved all the way down the full nodes.
A nontrivial descent from a double-occurrence root gains one balance unit. -/
theorem prime_path (h : Hare w) (hw : Uniform 2 w) (hp : (H w).Prime) :
    ∃ i v, Reads (letters w) i v ∧ i+v.length ≤ w.length ∧
      Protected (letters w) i v ∧ Spare v ∧ H v = H w ∧ (v=w ∧ i=0 ∨ bal w < bal v) := by
  obtain ⟨i,v,rd,e,g,s,he,_,h'⟩ :=
    route h (reads_letters w) (by intro hi; omega) hp
  exact ⟨i,v,rd,by simpa using e,g,s,he,h' hw⟩

end
end Quarter.Upper
