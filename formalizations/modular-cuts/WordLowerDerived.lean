import WordLowerAudit
import WordTortoiseExact

/-! Two of the local operations now follow from unconditional identities
for the entire cut sequence, simultaneously at all three capacities. -/
namespace WordLower
open GapSearch WordTortoise WordUpper

private theorem comm (f g : ℕ → ℕ) : convolution f g = convolution g f := by
  funext k
  unfold convolution
  rw [← Finset.sum_range_reflect (fun j => f j * g (k-j)) (k+1)]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [Nat.add_sub_cancel,show k-(k-i)=i by omega,Nat.mul_comm]

private theorem boost_conv (f g : ℕ → ℕ) :
    boost (convolution f g) = convolution (boost f) g := by
  funext k
  simp only [boost_eq,convolution,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_range_succ']
  cases k with
  | zero => simp [prev]
  | succ k =>
    simp only [prev,zero_mul,add_zero,Nat.add_sub_add_right]
    rfl

theorem boost_convolution (f g : ℕ → ℕ) (n d : ℕ) :
    boost^[n+d] (convolution f g) = convolution (boost^[n] f) (boost^[d] g) := by
  have aux (a b : ℕ → ℕ) (k : ℕ) :
      boost^[k] (convolution a b) = convolution (boost^[k] a) b := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,boost_conv,Function.iterate_succ_apply']
  rw [Function.iterate_add_apply,comm f g,aux,comm,aux]

theorem initial_convolution {f g : ℕ → ℕ} {t u h m : ℕ}
    (hf : Initial f t h) (hg : Initial g u m) :
    Initial (convolution f g) (t+u) (h*m) := by
  constructor
  · rw [convolution,Finset.sum_eq_single_of_mem t (Finset.mem_range.mpr (by omega))]
    · rw [Nat.add_sub_cancel_left,hf.1,hg.1]
    · intro i hi hne
      by_cases e : i < t
      · rw [hf.2 _ e,zero_mul]
      · have := Finset.mem_range.mp hi
        rw [hg.2 _ (by omega),mul_zero]
  · intro k hk
    rw [convolution]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases e : i < t
    · rw [hf.2 _ e,zero_mul]
    · have := Finset.mem_range.mp hi
      rw [hg.2 _ (by omega),mul_zero]

theorem Packed.ne (a : Packed) : a.w ≠ [] := by
  have he := (a.count.inside a.pos).1
  intro e
  rw [e,List.count_nil] at he
  omega

theorem Packed.lt (a : Packed) : Below a.n a.w := by
  intro x hx
  by_contra! h
  exact List.count_eq_zero.mp (a.count.out h) hx

variable {a b c d : Packed} {m i j p q : ℕ}

theorem join_record (a b : Packed) (hm : m = 1 ∨ m = 2 ∨ m = 3) :
    cuts m (join a b 1 one).w = boost^[2] (convolution (cuts m a.w) (cuts m b.w)) := by
  obtain ⟨A,y,he⟩ := WordForced.snoc a.ne
  have hy : y ∈ a.w := by rw [he]; simp
  have hb : Below (y+b.n) b.w := fun x hx => (b.lt x hx).trans_le (by omega)
  have hu := (juxtapose a b).lt
  change Below (a.n+b.n) (a.w.map (· + b.n) ++ b.w) at hu
  change cuts m (a.w.map (· + b.n) ++ b.w ++ [a.n+b.n]) = _
  have hshift : StrictMono (· + b.n) := fun _ _ h => Nat.add_lt_add_right h _
  have hrec : cuts m (a.w.map (· + b.n)) = cuts m a.w :=
    funext (cuts_map hshift m a.w)
  rw [he,List.map_append,List.map_singleton] at hu hrec ⊢
  rw [join_exact hm b.ne hb hu,hrec]
  rfl

theorem join_len (a b : Packed) : (join a b 1 one).w.length = a.w.length+b.w.length+1 := by
  simp [join,run,juxtapose,Nat.add_assoc]

theorem join_starts (hm : m = 1 ∨ m = 2 ∨ m = 3)
    (h : Starts m a.w i p) (e : Starts m b.w j q) :
    Starts m (join a b 1 one).w (i+j) (p*q) := by
  change Initial (cuts m _) _ _
  rw [join_record a b hm,boosts_initial]
  exact initial_convolution h e

theorem joins_aligned (hac : Aligned a.w c.w) (hbd : Aligned b.w d.w) :
    Aligned (join a b 1 one).w (join c d 1 one).w := by
  intro m hm
  have hv : m = 1 ∨ m = 2 ∨ m = 3 := hm.imp_right Or.inr
  rw [join_len,join_len,join_record _ _ hv,join_record _ _ hv,
    ← Function.iterate_add_apply,← Function.iterate_add_apply,
    show c.w.length+d.w.length+1+2 = 3+(c.w.length+d.w.length) by omega,
    show a.w.length+b.w.length+1+2 = 3+(a.w.length+b.w.length) by omega,
    Function.iterate_add_apply,Function.iterate_add_apply boost 3 (a.w.length+b.w.length),
    boost_convolution,boost_convolution,hac _ hm,hbd _ hm]

theorem combine_step {t u δ h m s q n : ℕ}
    (ha : Stage a c t u δ h m) (hb : Stage b d s 1 0 q n) :
    Stage (join a b 1 one) (join c d 1 one) (t+s) (u+1) δ (h*q) (m*n) := by
  refine ⟨?_,?_,join_starts (by decide) ha.middle hb.middle,joins_aligned ha.agreement hb.agreement⟩
  · simpa only [one_mul] using join_starts (by decide) ha.tortoise hb.tortoise
  · rw [show u+1+δ=u+δ+(1+0) by omega]
    exact join_starts (by decide) ha.hare hb.hare


theorem lift_record (a : Packed) (hm : m = 1 ∨ m = 2 ∨ m = 3)
    (hz : cuts m a.w 0 = 0) :
    prev (cuts m (lift a).w) = boost^[2] (cuts m a.w) := by
  funext k
  cases k with
  | zero => exact hz.symm
  | succ k => exact fresh_exact a.lt a.ne hm k

theorem lift_starts (hm : m = 1 ∨ m = 2 ∨ m = 3)
    (ha : Starts m a.w (i+1) p) : Starts m (lift a).w i p := by
  have h : Initial (prev (cuts m (lift a).w)) (i+1) p := by
    rw [lift_record a hm (ha.2 _ (Nat.succ_pos _)),boosts_initial]
    exact ha
  exact ⟨h.1,fun d hd => h.2 (d+1) (Nat.succ_lt_succ hd)⟩

private theorem prev_injective : Function.Injective prev :=
  fun _ _ h => funext fun j => congrFun h (j+1)

private theorem prev_commutes : Function.Commute prev boost := by
  intro f
  funext n
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

theorem lift_aligned (h : Aligned a.w b.w)
    (hz : ∀ i : ℕ, i = 1 ∨ i = 3 → cuts i a.w 0 = 0 ∧ cuts i b.w 0 = 0) :
    Aligned (lift a).w (lift b).w := by
  intro m hm
  have hv : m = 1 ∨ m = 2 ∨ m = 3 := hm.imp_right Or.inr
  apply prev_injective
  rw [prev_commutes.iterate_right _ _,prev_commutes.iterate_right _ _,
    lift_record _ hv (hz m hm).1,lift_record _ hv (hz m hm).2]
  have he (w : Packed) : (lift w).w.length = w.w.length+1 := by simp [lift,run]
  rw [he,he,← Function.iterate_add_apply,← Function.iterate_add_apply,
    show b.w.length+1+2 = 3+b.w.length by omega,
    show a.w.length+1+2 = 3+a.w.length by omega,
    Function.iterate_add_apply,Function.iterate_add_apply boost 3 a.w.length,h _ hm]

theorem lift_step {t u h m : ℕ} (hs : Stage a b (t+1) (u+1) 1 h m) :
    Stage (lift a) (lift b) t u 1 h m := by
  refine ⟨lift_starts (by decide) hs.tortoise,lift_starts (by decide) hs.hare,
    lift_starts (by decide) hs.middle,lift_aligned hs.agreement ?_⟩
  rintro _ (rfl|rfl)
  · exact ⟨hs.tortoise.2 _ (by omega),hs.other.1.2 _ (by omega)⟩
  · exact ⟨hs.hare.2 _ (by omega),hs.other.2.2 _ (by omega)⟩

end WordLower
#print axioms WordLower.combine_step
#print axioms WordLower.lift_step
