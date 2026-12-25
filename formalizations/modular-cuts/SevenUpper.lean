import Std

/-!
# Upper certificate for the projection at seven

The six signed residue counts are a−e,e,b−i,i,d−k,k, in the order
+1,−1,+2,−2,+3,−3. The residual correction count is 5ℓ.
The theorem supplies each projected target with three distinct slopes and
four equal representatives of 1, −1, 3 or −3. The implication from these
conditions to lifting at all powers of seven is a separate written argument.

Rudik Rompich's mathematical research project. Proof developed with OpenAI Codex.
-/

namespace Branch.SevenUpper

def Good (a b d e i k : Nat) : Prop :=
  e ≤ a ∧ i ≤ b ∧ k ≤ d ∧
  ((1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ d) ∨ (1 ≤ a+b ∧ 1 ≤ k ∧ k < d)) ∧
  (4+e ≤ a ∨ 4 ≤ e ∨ 4+k ≤ d ∨ 4 ≤ k)

def Signed (a b d ℓ y p : Nat) : Prop :=
  ∃ e i k : Nat, Good a b d e i k ∧
    (2*b+d+34*ℓ+3*i+2*k)%7 = y ∧ (e+i+k+d)%2 = p

/- Any number of the six free signs may be assigned to ±2. -/
theorem window : ∀ B v : Fin 7, ∃ i k : Fin 7,
    i.val ≤ B.val ∧ k.val+B.val ≤ 6 ∧ (3*i.val+2*k.val)%7 = v.val := by
  decide +kernel

/- With no ±1 terms, use fourteen possible negative counts of 3. -/
theorem parity_window : ∀ v : Fin 7, ∀ s : Fin 2, ∃ n : Fin 14,
    (2*(n.val+1))%7 = v.val ∧ (n.val+1)%2 = s.val := by
  decide +kernel

theorem ordinary (a b d ℓ y p : Nat) (hy : y < 7) (hp : p < 2)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (hbd : 6 ≤ b+d)
    (hm : 5 ≤ a ∨ 7 ≤ d) : Signed a b d ℓ y p := by
  let B : Fin 7 := ⟨min b 6, by omega⟩
  let v : Fin 7 := ⟨(y+5*b+6*d+ℓ)%7, by omega⟩
  obtain ⟨i,k,hi,hk,hv⟩ := window B v
  change i.val ≤ min b 6 at hi
  change k.val + min b 6 ≤ 6 at hk
  change (3*i.val+2*k.val)%7 = (y+5*b+6*d+ℓ)%7 at hv
  refine ⟨(p+i.val+k.val+d)%2, i.val, k.val, ?_, ?_, ?_⟩
  · unfold Good
    omega
  · omega
  · omega

theorem no_twos (a d ℓ y p : Nat) (hy : y < 7) (hp : p < 2)
    (ha : 1 ≤ a) (hd : 8 ≤ d) : Signed a 0 d ℓ y p := by
  let k := 1+(4*(y+6*d+ℓ+5))%7
  refine ⟨(p+k+d)%2, 0, k, ?_, ?_, ?_⟩
  · unfold Good k
    omega
  · unfold k
    omega
  · omega

theorem no_ones (b d ℓ y p : Nat) (hy : y < 7) (hp : p < 2)
    (hb : 1 ≤ b) (hd : 15 ≤ d) : Signed 0 b d ℓ y p := by
  let v : Fin 7 := ⟨(y+5*b+6*d+ℓ)%7, by omega⟩
  let s : Fin 2 := ⟨(p+d)%2, by omega⟩
  obtain ⟨n,hv,hs⟩ := parity_window v s
  change (2*(n.val+1))%7 = (y+5*b+6*d+ℓ)%7 at hv
  change (n.val+1)%2 = (p+d)%2 at hs
  refine ⟨0, 0, n.val+1, ?_, ?_, ?_⟩
  · unfold Good
    omega
  · omega
  · omega

def Shape (r b d : Nat) : Prop :=
  b+d ≤ r ∧
    ((b+d < r ∧ ((1 ≤ b ∧ 1 ≤ d ∧ 6 ≤ b+d) ∨ (b = 0 ∧ 8 ≤ d)) ∧
      (b+d+5 ≤ r ∨ 7 ≤ d)) ∨ (b+d = r ∧ 1 ≤ b ∧ 15 ≤ d))

theorem assign (r b d ℓ y p : Nat) (hy : y < 7) (hp : p < 2)
    (h : Shape r b d) : Signed (r-(b+d)) b d ℓ y p := by
  rcases h with ⟨_,⟨ha,⟨hb,hd,hs⟩|⟨rfl,hd⟩,hm⟩|⟨ha,hb,hd⟩⟩
  · exact ordinary _ _ _ _ _ _ hy hp (by omega) hb hd hs (by omega)
  · exact no_twos _ _ _ _ _ hy hp (by omega) hd
  · rw [ha, Nat.sub_self]
    exact no_ones _ _ _ _ _ hy hp hb hd

#print axioms assign

def Available (r m T x : Nat) : Prop :=
  ∃ b d ℓ : Nat, ℓ ≤ m ∧ (b+2*d+6*ℓ)%147 = T ∧ (d+3*ℓ)%7 = x ∧ Shape r b d

/- D₇ is D+7 in the written proof. This avoids negative intermediate counts. -/
theorem choose_aux (r m T x b D₇ : Nat) (hm : m ≤ 10) (hr : 54 ≤ r)
    (hrm : 83 ≤ r+3*m) (hr₀ : m=0 → 84 ≤ r)
    (hT : T < 147) (hb : b ≤ 13) (he : b+2*D₇ = T+14) (hx : D₇%7 = x) :
    Available r m T x ∨ (T=14 ∧ x=0 ∧ 1 ≤ m) := by
  by_cases h : (1 ≤ b ∧ 8 ≤ D₇ ∧ 13 ≤ b+D₇) ∨ (b=0 ∧ 15 ≤ D₇)
  · left
    by_cases hl : 3*m+15 ≤ D₇
    · refine ⟨b, D₇-(3*m+7), m, Nat.le_refl _, ?_, ?_, ?_⟩
      · omega
      · omega
      · unfold Shape
        omega
    · refine ⟨b, D₇-7, 0, Nat.zero_le _, ?_, ?_, ?_⟩
      · omega
      · omega
      · unfold Shape
        omega
  by_cases hexc : b=0 ∧ D₇=14
  · by_cases hz : m=0
    · left
      refine ⟨7, 77, 0, Nat.zero_le _, ?_, ?_, ?_⟩
      · omega
      · omega
      · unfold Shape
        omega
    · right
      omega
  left
  by_cases hs : b ≤ 6
  · refine ⟨b+7, D₇+63-3*m, m, Nat.le_refl _, ?_, ?_, ?_⟩
    · omega
    · omega
    · unfold Shape
      omega
  · refine ⟨b-7, D₇+70-3*m, m, Nat.le_refl _, ?_, ?_, ?_⟩
    · omega
    · omega
    · unfold Shape
      omega

theorem choose (r m T x : Nat) (hm : m ≤ 10) (hr : 54 ≤ r)
    (hrm : 83 ≤ r+3*m) (hr₀ : m=0 → 84 ≤ r)
    (hT : T < 147) (hx : x < 7) :
    Available r m T x ∨ (T=14 ∧ x=0 ∧ 1 ≤ m) := by
  let b := (T+12*x)%14
  let D₇ := (T+14-b)/2
  apply choose_aux r m T x b D₇ hm hr hrm hr₀ hT
  · unfold b
    omega
  · unfold D₇ b
    omega
  · unfold D₇ b
    omega

#print axioms choose

def Reduced (r m T x y p : Nat) : Prop :=
  ∃ a b d ℓ : Nat, a+b+d = r ∧ ℓ ≤ m ∧ (b+2*d+6*ℓ)%147 = T ∧
    (d+3*ℓ)%7 = x ∧ Signed a b d ℓ y p

theorem exceptional (r m y p : Nat) (hr : 54 ≤ r) (hm : 1 ≤ m)
    (hy : y < 7) (hp : p < 2) : Reduced r m 14 0 y p := by
  by_cases hz : y = 0
  · refine ⟨r-4, 0, 4, 1, by omega, hm, rfl, rfl, p, 0, 2, ?_, ?_, ?_⟩
    · unfold Good
      omega
    · omega
    · omega
  · let k := (4*y)%7
    refine ⟨r-7, 0, 7, 0, by omega, Nat.zero_le _, rfl, rfl, (p+k+7)%2, 0, k, ?_, ?_, ?_⟩
    · unfold Good k
      omega
    · unfold k
      omega
    · omega

theorem reduced (r m T x y p : Nat) (hm : m ≤ 10) (hr : 54 ≤ r)
    (hrm : 83 ≤ r+3*m) (hr₀ : m=0 → 84 ≤ r)
    (hT : T < 147) (hx : x < 7) (hy : y < 7) (hp : p < 2) : Reduced r m T x y p := by
  rcases choose r m T x hm hr hrm hr₀ hT hx with ⟨b,d,ℓ,hl,ht,he,hs⟩|⟨rfl,rfl,hm'⟩
  · have hbd := hs.1
    exact ⟨_, b, d, ℓ, by omega, hl, ht, he, assign r b d ℓ y p hy hp hs⟩
  · exact exceptional r m y p hr hm' hy hp

/- H = (−1)^p 2^h mod 7. Given ℓ, L₂, L₃, J and the product use
   signed base representatives and the additive 5ℓ correction terms. -/
def Projected (r m h p x y J : Nat) : Prop :=
  ∃ a b d ℓ : Nat, a+b+d = r ∧ ℓ ≤ m ∧ (b+2*d)%3 = h ∧
    (7*b+22*d+10*ℓ)%7 = x ∧ (37*b+39*d+19*ℓ)%49 = J ∧ Signed a b d ℓ y p

theorem project (r m T h p x y J : Nat) (ht : T%3=h)
    (hj : (37*T+14*x)%49=J) (hr : Reduced r m T x y p) : Projected r m h p x y J := by
  obtain ⟨a,b,d,ℓ,he,hl,hT,hx,hs⟩ := hr
  exact ⟨a, b, d, ℓ, he, hl, by omega, by omega, by omega, hs⟩

def length (m : Nat) := if m=0 then 84 else if m=10 then 54 else 83-3*m

theorem upper (r m h p x y J : Nat) (hm : m ≤ 10) (hr : length m ≤ r)
    (hh : h < 3) (hp : p < 2) (hx : x < 7) (hy : y < 7) (hj : J < 49) :
    Projected r m h p x y J := by
  have hr' : 54 ≤ r ∧ 83 ≤ r+3*m ∧ (m=0 → 84 ≤ r) := by
    unfold length at hr
    split at hr
    · omega
    · split at hr <;> omega
  let S := 4*(J+35*x)
  let T := (S+49*(h+2*S))%147
  apply project r m T h p x y J
  · unfold T S
    omega
  · unfold T S
    omega
  · exact reduced _ _ _ _ _ _ hm hr'.1 hr'.2.1 hr'.2.2 (by unfold T; omega) hx hy hp

#print axioms upper

end Branch.SevenUpper
