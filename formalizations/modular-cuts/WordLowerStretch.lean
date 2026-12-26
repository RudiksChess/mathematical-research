import WordLowerUnit

/-! The operator (1+X)^d simultaneously transports leading terms,
normalised endpoint records, and the first two middle coefficients. -/
namespace WordLower
open GapSearch

variable {m i p d e : ℕ} {a b c f : Packed}

def Stretch (m : ℕ) (a b : Packed) (d : ℕ) :=
  b.w.length = a.w.length+d ∧ cuts m b.w = boost^[d] (cuts m a.w)

theorem Stretch.then_step (h : Stretch m a b d) (k : Stretch m b c e) :
    Stretch m a c (d+e) := by
  constructor
  · rw [k.1,h.1,Nat.add_assoc]
  · rw [k.2,h.2,← Function.iterate_add_apply,Nat.add_comm]

theorem Stretch.starts (h : Stretch m a b d) (hs : Starts m a.w i p) : Starts m b.w i p := by
  change Initial (cuts m _) _ _
  rw [h.2,boosts_initial]
  exact hs

private theorem move_left (h : Stretch m a b d) (k : Packed)
    (he : boost^[k.w.length] (cuts m a.w) = boost^[a.w.length] (cuts m k.w)) :
    boost^[k.w.length] (cuts m b.w) = boost^[b.w.length] (cuts m k.w) := by
  rw [h.2,h.1,← Function.iterate_add_apply,Nat.add_comm k.w.length d,
    Nat.add_comm a.w.length d,Function.iterate_add_apply,he,Function.iterate_add_apply]

theorem aligned_move (h : Aligned a.w b.w)
    (ha : ∀ m, m=1 ∨ m=3 → Stretch m a c d)
    (hb : ∀ m, m=1 ∨ m=3 → Stretch m b f e) :
    Aligned c.w f.w := by
  intro m hm
  exact (move_left (hb m hm) c (move_left (ha m hm) b (h m hm)).symm).symm

private theorem unchanged (a : Packed) (m : ℕ) : Stretch m a a 0 := ⟨rfl,rfl⟩

theorem stretch_pad (h : Padding a b) (hm : m=1 ∨ m=2 ∨ m=3)
    (hz : m=1 ∨ cuts m a.w 0 = 0) : Stretch m a b (b.w.length-a.w.length) := by
  cases h with
  | extra =>
    have he : (wrap a).w.length = a.w.length+2 := by simp [wrap]
    rw [he,Nat.add_sub_cancel_left]
    exact ⟨he,wrap_record a hm hz⟩
  | add d =>
    have he : (addLeaf a d).w.length = a.w.length + ((if d then 1 else 0)+2) := by
      rw [addLeaf,join_len]
      cases d <;> simp [leaf,Nat.add_assoc]
    rw [he,Nat.add_sub_cancel_left]
    exact ⟨he,join_unit hm (leaf_record hm d)⟩

theorem pad_left {h n : ℕ} (step : Padding a b) (s : Ready a c h n) :
    Ready b c h n := by
  have st := stretch_pad step (m:=1) (by decide) (Or.inl rfl)
  have sm := stretch_pad step (m:=2) (by decide) (Or.inr (s.middle.2 0 (by decide)))
  have sh := stretch_pad step (m:=3) (by decide) (Or.inr (s.hare.2 0 (by decide)))
  refine ⟨st.starts s.tortoise,sh.starts s.hare,sm.starts s.middle,
    aligned_move (d:=b.w.length-a.w.length) s.agreement ?_ (fun m _ => unchanged c m)⟩
  rintro _ (rfl|rfl)
  · exact st
  · exact sh

theorem pad_right {h n : ℕ} (step : Padding b c) (s : Ready a b h n) :
    Ready a c h n := by
  refine ⟨s.tortoise,s.hare,s.middle,aligned_move (e:=c.w.length-b.w.length)
    s.agreement (fun m _ => unchanged a m) ?_⟩
  rintro _ (rfl|rfl)
  · exact stretch_pad step (by decide) (Or.inl rfl)
  · exact stretch_pad step (by decide) (Or.inr (s.other.2.2 _ (by decide)))

theorem boost_zero (d : ℕ) (f : ℕ → ℕ) : boost^[d] f 0 = f 0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',boost,ih]

theorem boost_one (d : ℕ) (f : ℕ → ℕ) : boost^[d] f 1 = f 1 + d*f 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply',boost,boost_zero,ih]
    ring

theorem passive_block (p : ℕ) (hp : p.Prime) : Stage (passive p) (passive p) 0 1 0 p p := by
  have hp' := hp.two_le
  have hu (m : ℕ) (hm : m=1 ∨ m=2 ∨ m=3) :=
    (unit_record hm (p-1) (by omega)).2
  have hp2 (m : ℕ) (hm : m=2 ∨ m=3) : Starts m (passive p).w 1 p := by
    constructor
    · rw [passive,wrap_tail _ (Or.inr hm) 0,hu m (Or.inr hm),← Function.iterate_add_apply,
        show 2+(p-1-1)=p by omega,boost_one]
      simp [delta]
    · intro j hj
      rw [show j=0 by omega]
      exact wrap_zero _ hm
  refine ⟨⟨?_,by intro j hj; omega⟩,hp2 _ (by decide),hp2 _ (by decide),fun _ _ => rfl⟩
  rw [passive,wrap_record _ (Or.inl rfl) (Or.inl rfl),boost_zero,hu _ (Or.inl rfl),boost_zero]
  rfl

def expanded (a : Packed) (j : ℕ) := join a (unit (2*j+1)) 1 one

theorem stretch_expand (a : Packed) (j : ℕ) (hm : m=1 ∨ m=2 ∨ m=3) :
    Stretch m a (expanded a j) (2*j+2) := by
  obtain ⟨hl,hc⟩ := unit_record hm (2*j+1) (by omega)
  unfold expanded
  exact ⟨by rw [join_len,hl]; omega,join_unit hm hc⟩

theorem modify {t h n : ℕ} (s : Stage a b t 0 1 h n) (j j' : ℕ) :
    Stage (wrap (expanded a j)) (wrap (expanded b j')) t 1 0 h
      (cuts 2 a.w 1 + (2*j+4)*n) := by
  have hs {v : Packed} (k : ℕ) (hv : cuts 3 v.w 0 = 0) :
      ∀ m, m=1 ∨ m=3 → Stretch m v (wrap (expanded v k)) (2*k+2+2) := by
    intro m hm
    have hm' : m=1 ∨ m=2 ∨ m=3 := hm.imp_right Or.inr
    have st := stretch_expand v k hm'
    apply st.then_step
    refine ⟨by simp [wrap],wrap_record _ hm' ?_⟩
    rw [st.2,boost_zero]
    rcases hm with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr hv
  have ha := hs j (s.hare.2 0 (by decide))
  have hb := hs j' (s.other.2.2 0 (by decide))
  refine ⟨(ha 1 (Or.inl rfl)).starts s.tortoise,(ha 3 (Or.inr rfl)).starts s.hare,
    ⟨?_,?_⟩,aligned_move s.agreement ha hb⟩
  · rw [wrap_tail _ (by decide) 0,(stretch_expand a j (m:=2) (by decide)).2,
      ← Function.iterate_add_apply,boost_one,s.middle.1]
    ring
  · intro i hi
    rw [show i=0 by omega]
    exact wrap_zero _ (by decide)

end WordLower
#print axioms WordLower.modify
#print axioms WordLower.passive_block
#print axioms WordLower.pad_left
#print axioms WordLower.pad_right
