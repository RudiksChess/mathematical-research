import WordLowerRaw
import WordRawLinear

/-! Two initial coefficients of a raw crossing. Its left piece has cut
record (1+z)^(2i+2), so adding one more slot yields the first and second
binomial coefficients of exponent 2i+3. -/
namespace WordLower
open GapSearch WordTortoise WordUpper WordSlots

private theorem twice_boost_two (n : ℕ) :
    2 * (boost^[n] delta 2) + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',boost,boost_one]
    simp only [delta,Nat.mul_one,Nat.zero_add]
    ring_nf at ih ⊢
    omega

theorem raw_binomial (i : ℕ) :
    boost^[2*i+3] delta 2 = (2*i+3)*(i+1) := by
  have h := twice_boost_two (2*i+3)
  ring_nf at h ⊢
  omega

namespace Raw

variable {A : Word} {x : ℕ}

theorem extra_slot (ha : Below x A) (hn : A ≠ []) :
    (slots3 2 A).card = boost (cuts 2 (A++[x])) 1 ∧
    cuts 2 A 0 + 3*cuts 2 A 1 + 3*cuts 2 A 2 + cuts 2 A 3 =
      boost (cuts 2 (A++[x])) 2 := by
  have h (k : ℕ) := fresh_exact (m:=2) ha hn (by decide) k
  rw [card_slots3 2 A hn]
  constructor
  · rw [boost,h 1,h 0]
    simp only [boost]
    ring
  · rw [boost,h 2,h 1]
    simp only [boost]
    ring

theorem stem_ne (B : Packed) (i : ℕ) : stem B i ≠ [] := by simp [stem]

theorem middle_constant (B : Packed) (i : ℕ) :
    fertility 2 (raw B i).w = beta B*(2*i+3) := by
  have hs := stem_below B i
  rw [form,WordMiddle.separated_count hs (gap_below B i),
    (extra_slot hs (stem_ne B i)).1,stem_record B i (by decide),
    ← Function.iterate_succ_apply' boost (2*i+2) delta,boost_one]
  simp [delta,beta,Nat.mul_comm]

theorem next_slot (B : Packed) (i : ℕ) :
    cuts 2 (stem B i) 0 + 3*cuts 2 (stem B i) 1 + 3*cuts 2 (stem B i) 2 +
    cuts 2 (stem B i) 3 = (2*i+3)*(i+1) := by
  rw [(extra_slot (stem_below B i) (stem_ne B i)).2,
    stem_record B i (by decide),← Function.iterate_succ_apply' boost (2*i+2) delta]
  exact raw_binomial i

theorem head_count (B : Packed) (i : ℕ) :
    fertility 2 (stem B i ++ [root B i]) = 1 := by
  change cuts 2 (stem B i ++ [root B i]) 0 = 1
  rw [stem_record B i (by decide),boost_zero]
  rfl

theorem tail_count (B : Packed) (i : ℕ) :
    fertility 2 (B.w ++ [root B i,root B i]) = gamma B :=
  congrFun (tail_map B i 2) 0

theorem middle_linear (B : Packed) (i : ℕ) :
    cuts 2 (raw B i).w 1 = beta B*(2*i+3)*(i+1) + gamma B := by
  rw [form,WordMiddle.separated_linear (stem_below B i) (gap_below B i) (stem_ne B i) B.ne,
    head_count,tail_count,next_slot,beta]
  ring

end Raw

theorem raw_middle (B : Packed) (i : ℕ) :
    Starts 2 (raw B i).w 0 (beta B*(2*i+3)) ∧
    cuts 2 (raw B i).w 1 = beta B*(2*i+3)*(i+1) + gamma B :=
  ⟨⟨Raw.middle_constant B i,by intro d hd; omega⟩,Raw.middle_linear B i⟩

theorem middleRaw : MiddleRaw :=
  fun b i => ⟨Raw.middle_constant b.B i,Raw.middle_linear b.B i⟩

end WordLower
#print axioms WordLower.raw_middle
#print axioms WordLower.middleRaw
