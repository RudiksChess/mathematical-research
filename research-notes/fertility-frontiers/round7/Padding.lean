import Joint

namespace Threshold
open Joint Fertility List Mode

namespace PadAux

/-- The contribution of a constant word at the label x. -/
def atom (a j x : Nat) := if a = x then j else 0

/-- The contribution on a fresh interval of labels. -/
def band (k b B x : Nat) := if b ≤ x ∧ x < B then k else 0

theorem run_count (j a x : Nat) : count x (replicate j a) = atom a j x := by
  simp [count_replicate, atom]

theorem one_count (a x : Nat) : count x [a] = atom a 1 x := by
  simp [count_singleton, atom]

theorem sum_atom (a i j x : Nat) :
    atom a i x + atom a j x = atom a (i+j) x := by
  unfold atom
  split <;> omega

theorem band_right {k b B x : Nat} (h : b ≤ B) :
    band k b (B+1) x = band k b B x + atom B k x := by
  unfold band atom
  split <;> split <;> split <;> omega

theorem band_left {k b B x : Nat} (h : b < B) :
    band k b B x = band k (b+1) B x + atom b k x := by
  unfold band atom
  split <;> split <;> split <;> omega

theorem run_below {a b j : Nat} (h : a < b) : Below (replicate j a) b := by
  intro x hx
  exact (mem_replicate.mp hx).2 ▸ h

/-- The first word still has a letter at or above b. This lets us
    attach another low run. The second word may depend on both peaks. -/
def Ready (k b n : Nat) (L : Word) : Prop :=
  ∃ (B : Nat) (R : Word), b < B ∧ Tight R (n+1) ∧ R.length = n ∧
    Below R B ∧ (∃ a ∈ R, b ≤ a) ∧
    ∀ h₂ h₁ : Nat, B ≤ h₂ → h₂ < h₁ →
    ∃ (C : Word) (f : Nat), Tight C f ∧ Below C (h₁+1) ∧ h₁ ∈ C ∧
      ∀ x, count x (R ++ C) =
        count x L + band k b B x + atom h₂ 1 x + atom h₁ 1 x

variable
    (runT : ∀ (n a : Nat), 0 < n → Tight (replicate n a) (n+1))
    (joinT : ∀ (l r : Word) (a b f g : Nat), Tight l f → Tight r g →
      a ∈ l → Below r a → Below l b → Tight (l ++ r ++ [b]) (f+g))

include runT joinT in
theorem start (k b : Nat) (hk : 3 ≤ k) : Ready k b k [] := by
  refine ⟨b+4, replicate k (b+3), by omega, runT _ _ (by omega),
    length_replicate, run_below (by omega), ⟨b+3, mem_replicate.mpr ⟨by omega,rfl⟩,by omega⟩, ?_⟩
  intro h₂ h₁ hlo hhi
  have p := joinT _ _ (b+1) h₂ _ _ (runT k (b+1) (by omega)) (runT k b (by omega))
    (mem_replicate.mpr ⟨by omega,rfl⟩) (run_below (by omega)) (run_below (by omega))
  have q := joinT _ _ h₂ h₁ _ _ p (runT k (b+2) (by omega))
    (by simp) (run_below (by omega))
    (below_append.mpr ⟨below_append.mpr ⟨run_below (by omega),run_below (by omega)⟩,
      by simpa [Below] using hhi⟩)
  refine ⟨_,_,q,?_,by simp,?_⟩
  · simp only [below_append]
    exact ⟨⟨⟨⟨run_below (by omega),run_below (by omega)⟩,
      by simpa [Below] using (show h₂ < h₁+1 by omega)⟩,
      run_below (by omega)⟩,by simp [Below]⟩
  · intro x
    simp only [count_append,run_count,one_count,count_nil]
    rw [band_right (B:=b+3) (by omega), band_right (B:=b+2) (by omega),
        band_right (B:=b+1) (by omega), band_right (B:=b) (by omega)]
    have : band k b b x = 0 := by unfold band; split <;> omega
    omega

include runT joinT in
theorem extend {k b n a j : Nat} {L : Word} (hk : 3 ≤ k)
    (h : Ready k b n L) (ha : a < b) (hj : 0 < j) :
    Ready k b (n+j+1) (L ++ replicate j a) := by
  obtain ⟨B,R,hb,ht,hl,hbound,⟨r,hr,hrb⟩,makeC⟩ := h
  have tr := joinT _ _ r B _ _ ht (runT j a hj) hr (run_below (by omega)) hbound
  refine ⟨B+1, R ++ replicate j a ++ [B], by omega, ?_, ?_, ?_,
      ⟨B, by simp, by omega⟩, ?_⟩
  · rw [show n+j+1+1=n+1+(j+1) by omega]; exact tr
  · simp [hl, Nat.add_assoc]
  · exact below_append.mpr ⟨below_append.mpr ⟨below_mono hbound (by omega),
        run_below (by omega)⟩,by simp [Below]⟩
  intro h₂ h₁ hlo hhi
  obtain ⟨C,f,hc,cb,cm,cut⟩ := makeC B h₂ (by omega) (by omega)
  have tc := joinT _ _ h₂ h₁ _ _ hc (runT (k-2) B (by omega)) cm
    (run_below (by omega)) (below_mono cb (by omega))
  refine ⟨_,_,tc,?_,by simp,?_⟩
  · exact below_append.mpr ⟨below_append.mpr ⟨below_mono cb (by omega),
      run_below (by omega)⟩,by simp [Below]⟩
  intro x
  have z := cut x
  rw [count_append] at z
  simp only [count_append,run_count,one_count]
  rw [band_right (by omega)]
  have hbcount : atom B 1 x + atom B 1 x + atom B (k-2) x = atom B k x := by
    rw [sum_atom,sum_atom,show 1+1+(k-2)=k by omega]
  omega

/-- Relabel which part of the target count is treated as the low list. -/
theorem transport {k b c n : Nat} {L M : Word} (h : Ready k b n L) (hc : c ≤ b)
    (he : ∀ B, b < B → ∀ x, count x L + band k b B x = count x M + band k c B x) :
    Ready k c n M := by
  obtain ⟨B,R,hb,ht,hl,hbound,⟨r,hr,hrb⟩,makeC⟩ := h
  refine ⟨B,R,by omega,ht,hl,hbound,⟨r,hr,by omega⟩,?_⟩
  intro h₂ h₁ hlo hhi
  obtain ⟨C,f,hC,hbC,hmC,hct⟩ := makeC h₂ h₁ hlo hhi
  refine ⟨C,f,hC,hbC,hmC,?_⟩
  intro x
  rw [hct,he B hb x]

include runT joinT in
theorem low (k b : Nat) (L : Word) (hk : 3 ≤ k) (hL : Below L b) :
    Ready k b (2*L.length+k) L := by
  induction L with
  | nil => simpa using start runT joinT k b hk
  | cons a t ih =>
    have h := extend runT joinT (j:=1) hk (ih (fun x hx => hL x (by simp [hx])))
        (hL a (by simp)) (by omega)
    rw [show 2*(a::t).length+k = 2*t.length+k+1+1 by simp; omega]
    apply transport h (by omega)
    intro B _ x
    simp [count_cons,count_append]

/- A fresh label may be a single right child of length k. -/
include runT joinT in
theorem add_one {k b n : Nat} {L : Word} (hk : 3 ≤ k)
    (h : Ready k (b+1) n L) : Ready k b (n+(k+1)) L := by
  have u := extend runT joinT (a:=b) (j:=k) hk h (by omega) (by omega)
  rw [show n+(k+1)=n+k+1 by omega]
  apply transport u (by omega)
  intro B hB x
  rw [count_append,run_count,band_left (b:=b) (by omega)]
  omega

/- Or it may supply two successive right children of lengths 1 and k−1. -/
include runT joinT in
theorem add_two {k b n : Nat} {L : Word} (hk : 3 ≤ k)
    (h : Ready k (b+1) n L) : Ready k b (n+(k+2)) L := by
  have u := extend runT joinT (a:=b) (j:=1) hk h (by omega) (by omega)
  have v := extend runT joinT (a:=b) (j:=k-1) hk u (by omega) (by omega)
  rw [show n+(k+2)=n+1+1+(k-1)+1 by omega]
  apply transport v (by omega)
  intro B hB x
  simp only [count_append,run_count]
  rw [band_left (b:=b) (by omega)]
  have : atom b 1 x + atom b (k-1) x = atom b k x := by
    rw [sum_atom,show 1+(k-1)=k by omega]
  omega

/- Each of q fresh labels contributes either k+1 or k+2 positions. -/
include runT joinT in
theorem many (k b q r : Nat) (L : Word) (hk : 3 ≤ k)
    (hL : Below L b) (hr : r ≤ q) :
    Ready k b (2*L.length+k + (k+1)*q + r) L := by
  induction q generalizing b r with
  | zero =>
    have : r=0 := by omega
    simpa [this] using low runT joinT k b L hk hL
  | succ q ih =>
    have up : Below L (b+1) := below_mono hL (by omega)
    rw [Nat.mul_succ]
    cases r with
    | zero =>
      have h := add_one runT joinT hk (ih (b+1) 0 up (by omega))
      rw [show 2*L.length+k+((k+1)*q+(k+1))+0 =
          2*L.length+k+(k+1)*q+0+(k+1) by omega]
      exact h
    | succ r =>
      have h := add_two runT joinT hk (ih (b+1) r up (by omega))
      rw [show 2*L.length+k+((k+1)*q+(k+1))+(r+1) =
          2*L.length+k+(k+1)*q+r+(k+2) by omega]
      exact h

end PadAux

/-- Simultaneous completion with prescribed low deficits and two high peaks.
    The interval [b,B) is occupied exactly k times by the two words together. -/
theorem simultaneous_padding
    (runT : ∀ (n a : Nat), 0 < n → Tight (replicate n a) (n+1))
    (joinT : ∀ (l r : Word) (a b f g : Nat), Tight l f → Tight r g →
      a ∈ l → Below r a → Below l b → Tight (l ++ r ++ [b]) (f+g))
    (k b n : Nat) (L : Word) (hk : 3 ≤ k) (hL : Below L b)
    (hn : 2 * L.length + k + k * (k+1) ≤ n) :
    ∃ B ≥ b, ∀ h₂ h₁ : Nat, B ≤ h₂ → h₂ < h₁ →
    ∃ (R C : Word) (f : Nat), Tight R (n+1) ∧ Tight C f ∧ Below R h₂ ∧ Below C (h₁+1) ∧
      ∀ x, count x (R ++ C) = count x L + (if b ≤ x ∧ x < B then k else 0) +
        (if x = h₂ then 1 else 0) + (if x = h₁ then 1 else 0) := by
  let m := n - (2 * L.length + k)
  have hm : k * (k+1) ≤ m := by unfold m; omega
  have hq : k ≤ m / (k+1) := (Nat.le_div_iff_mul_le (by omega)).mpr hm
  have hr : m % (k+1) < k+1 := Nat.mod_lt _ (by omega)
  have h := PadAux.many runT joinT k b (m / (k+1)) (m % (k+1)) L hk hL (by omega)
  rw [Nat.add_assoc (2 * L.length + k), Nat.div_add_mod,
    show 2 * L.length + k + m = n by unfold m; omega] at h
  obtain ⟨B,R,hb,ht,_,hbound,_,makeC⟩ := h
  refine ⟨B,by omega,?_⟩
  intro h₂ h₁ hlo hhi
  obtain ⟨C,f,hC,hbC,_,hct⟩ := makeC h₂ h₁ hlo hhi
  refine ⟨R,C,f,ht,hC,below_mono hbound hlo,hbC,?_⟩
  intro x
  simpa only [PadAux.band, PadAux.atom, (show h₂ = x ↔ x = h₂ from eq_comm), (show h₁ = x ↔ x = h₁ from eq_comm)] using hct x

end Threshold
