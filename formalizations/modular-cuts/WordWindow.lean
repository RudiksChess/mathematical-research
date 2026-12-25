import WordUpperCutoff

/-! The finite score for high-degree coefficient windows. The maximization
ranges over exactly the feasible lists of the word-based retained-gap test. -/
namespace WordWindow
open GapBudget GapSearch WordUpper

def score (h : Nat) (gs : List Gap) : Nat :=
  if gs = [] then 0 else 2 * gs.length + (Ω h - 2 - cost Ω gs)

def candidates (h : Nat) : List (List Gap) :=
  ((List.range (h+1)).flatMap (lists (alphabet h))).filter (valid h)

def κ (h : Nat) : Nat :=
  (candidates h).foldr (fun gs n => max (score h gs) n) 0

theorem candidates_spec {h : Nat} (hh : 0 < h) (gs : List Gap) :
    gs ∈ candidates h ↔ Feasible Retained Ω h gs := by
  rw [candidates,List.mem_filter,valid_spec]
  refine ⟨And.right, fun hf => ⟨?_,hf⟩⟩
  have le : gs.length ≤ h := upper hh (Nat.lt_pow_self (by decide : 1 < 3) |>.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ h))) gs hf
  exact List.mem_flatMap.mpr ⟨gs.length,List.mem_range.mpr (by omega),
    (lists_spec _ _ _).mpr ⟨rfl,finite_alphabet hh hf⟩⟩

private theorem max_le (h r : Nat) (l : List (List Gap)) :
    l.foldr (fun gs n => max (score h gs) n) 0 ≤ r ↔ ∀ gs ∈ l, score h gs ≤ r := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.foldr_cons,Nat.max_le,ih]
    simp

theorem κ_le {h : Nat} (hh : 0 < h) (r : Nat) :
    κ h ≤ r ↔ ∀ gs, Feasible Retained Ω h gs → score h gs ≤ r := by
  simp only [κ,max_le,candidates_spec hh]

theorem score_le {h : Nat} (hh : 0 < h) {gs : List Gap}
    (hf : Feasible Retained Ω h gs) : score h gs ≤ κ h :=
  (κ_le hh _).mp (Nat.le_refl _) gs hf

/-- A zero-cost list of maximum length attains the entire spare budget. -/
theorem power_witness {h r : Nat} (hh : 0 < h) (hr : 0 < r) (hd : 3^r ∣ h)
    (hu : ∀ gs, Feasible Retained Ω h gs → gs.length ≤ r) :
    κ h = 2*r + (Ω h - 2) := by
  apply Nat.le_antisymm
  · apply (κ_le hh _).mpr
    intro gs hf
    have hl := hu gs hf
    unfold score
    split <;> omega
  have three : Ω 3 = 1 := by decide +kernel
  obtain ⟨hp,hc⟩ := copies Ω three r
  have hf : Feasible Retained Ω h (List.replicate r (3,0)) := by
    refine ⟨?_,by rwa [hp],by rw [hc]; exact Nat.zero_le _⟩
    intro g hg
    have he : g = (3,0) := (List.mem_replicate.mp hg).2
    subst g
    exact ⟨by decide,GapSearch.singleton⟩
  have he := score_le hh hf
  have hn : List.replicate r ((3,0) : Gap) ≠ [] :=
    List.length_pos_iff.mp (by rw [List.length_replicate]; exact hr)
  rw [score,if_neg hn,List.length_replicate,hc,Nat.sub_zero] at he
  exact he

theorem six : κ 6 = 2 := by
  rw [power_witness (h:=6) (r:=1) (by decide) (by decide) (by decide)
    (upper (by decide) (by decide))]
  decide +kernel

theorem nine : κ 9 = 4 := by
  rw [power_witness (h:=9) (r:=2) (by decide) (by decide) (by decide)
    (upper (by decide) (by decide))]
  decide +kernel

/- The sharpened gap bound is three at p=4. The kernel checks the
finite retained test on every permitted word, including repeated letters. -/
set_option maxHeartbeats 4000000 in
theorem four_zero : ¬ Retained (4,0) := by
  rw [← retainedShort_spec]
  decide +kernel

theorem twelve_length (gs : List Gap) (hf : Feasible Retained Ω 12 gs) :
    gs.length ≤ 1 := by
  have hl : gs.length ≤ 2 := upper (by decide) (by decide) gs hf
  match gs with
  | [] => simp
  | [_] => simp
  | (p,t)::(q,u)::tail =>
    have ht : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
    subst tail
    obtain ⟨hp,rp⟩ := hf.1 (p,t) (by simp)
    obtain ⟨hq,rq⟩ := hf.1 (q,u) (by simp)
    have hd := hf.2.1
    have hc := hf.2.2
    simp only [product,Nat.mul_one] at hd
    simp only [cost,Nat.add_zero,show Ω 12 = 3 by decide +kernel] at hc
    change 3 ≤ p at hp
    change 3 ≤ q at hq
    have le := Nat.le_of_dvd (by decide : 0 < 12) hd
    have ep : p = 3 ∨ p = 4 := by
      have := Nat.mul_le_mul_left p hq
      omega
    have eq : q = 3 ∨ q = 4 := by
      have := Nat.mul_le_mul_right q hp
      omega
    rcases ep with rfl|rfl <;> rcases eq with rfl|rfl
    · exact False.elim ((by decide : ¬ 3*3 ∣ 12) hd)
    · rw [show Ω 4 = 2 by decide +kernel] at hc
      have : u = 0 := by omega
      subst u
      exact False.elim (four_zero rq)
    · rw [show Ω 4 = 2 by decide +kernel] at hc
      have : t = 0 := by omega
      subst t
      exact False.elim (four_zero rp)
    · exact False.elim ((by decide : ¬ 4*4 ∣ 12) hd)

theorem twelve : κ 12 = 3 := by
  rw [power_witness (h:=12) (r:=1) (by decide) (by decide) (by decide) twelve_length]
  decide +kernel

end WordWindow
#print axioms WordWindow.six
#print axioms WordWindow.nine
#print axioms WordWindow.twelve
