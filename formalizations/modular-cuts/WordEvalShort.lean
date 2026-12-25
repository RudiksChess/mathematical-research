import WordEvaluation
import WordMass
import WordShort

/-! The same short-word bound applies simultaneously at every positive
evaluation denominator, including the two records of a short gap. -/
namespace WordEval
open GapSearch WordUpper WordOrders WordMass

private theorem bounded_ev {n L : Nat} (hn : 0 < n) (f : Seq)
    (hf : ∀ i, f i ≤ L) (d : Nat) : ev n f d ≤ ↑(d*L) := by
  induction d generalizing f with
  | zero => simp [ev]
  | succ d ih =>
    have nh : 0 < (n:ℚ) := by exact_mod_cast hn
    have n1 : 1 ≤ (n:ℚ) := by exact_mod_cast hn
    have he : ev n (shift f) d / n ≤ ↑(d*L) := by
      apply (div_le_iff₀ nh).mpr
      apply (ih (shift f) (fun i => hf (i+1))).trans
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) n1
    rw [ev,Nat.succ_mul,Nat.cast_add,add_comm (↑(d*L) : ℚ)]
    exact add_le_add (Nat.cast_le.mpr (hf 0)) he

theorem shortD {H : Nat} (hH : 0 < H) :
    ∃ L0 : Nat, 0 < L0 ∧ ∀ n : Nat, 0 < n →
      (∀ {w h t}, Data H w h t 0 → w.length ≤ 2*H+6 → E n w ≤ ↑L0) ∧
      (∀ {A B x b h t v k}, Data H (gap A B x b) h t v → (∀ y ∈ A, y ≤ x) →
        Below x B → B ≠ [] → 1 ≤ b → b ≤ 2 → First 3 B k → k < b →
        E n (B++List.replicate b x) ≤ ↑L0 ∧ E n B ≤ ↑L0) := by
  obtain ⟨L,hL,hl⟩ := WordShort.finite (2*H+6)
  refine ⟨(2*H+6)*L,Nat.mul_pos (by omega) hL,?_⟩
  intro n hn
  have bound (w : Word) (hw : w ≠ []) (hd : w.length ≤ 2*H+6) (hb : Bounded w) :
      E n w ≤ ↑((2*H+6)*L) :=
    (bounded_ev hn _ (hl w hw hd hb) w.length).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_right L hd))
  constructor
  · intro w h t d hd
    exact bound w d.ne hd d.bounded
  intro A B x b h t v k d ha hb hne _ hi hk hs
  unfold gap at d
  have bs := (Bounded.append d.bounded).2
  have bb := (Bounded.append bs).1
  obtain ⟨hp,_,hlen⟩ := fresh_short hb hne bb (by omega : b ≤ 3) hk hs
  obtain ⟨i,hi',_⟩ := first_exists 3 (A++[x]) (by simp)
  obtain ⟨ho,eq⟩ := separated_order hi' hp ha (WordPrime.starts hne hb b) (d.bounded x)
  have hv := WordPrime.first_unique d.hare ho
  subst v
  have hd := d.divides
  rw [← d.lead,eq] at hd
  have hdiv : fertility 3 (B++List.replicate b x) ∣ H :=
    dvd_trans (dvd_mul_left _ _) hd
  have := Nat.le_of_dvd hH hdiv
  exact ⟨bound _ (by simp [hne]) (by rw [List.length_append,List.length_replicate]; omega) bs,
    bound B hne (by omega) bb⟩

end WordEval
#print axioms WordEval.shortD
