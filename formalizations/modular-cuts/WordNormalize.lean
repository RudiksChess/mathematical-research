import WordMass
import WordEvaluation

/-! Passing from local inequalities on the actual evaluated middle record
to the scale used by the classification. The exponent of n is the first
nonzero hare degree, determined from the word. -/
namespace WordNormalize
open GapSearch WordUpper WordOrders WordMass EndpointUpper WordEval

structure Bounds (H n L : Nat) : Prop where
  flat : ∀ x a, 1 ≤ a → a ≤ 3 → E n (List.replicate a x) ≤ u n ^ (3*a)
  short : ∀ {w h t}, Data H w h t 0 → w.length ≤ 2*H+6 → E n w ≤ ↑L
  fresh : ∀ {U x a h t v}, Data H (run U x a) h t v → Below x U → U ≠ [] →
    1 ≤ a → a ≤ 3 → First 3 U (v+a) →
    E n (run U x a) ≤ (u n)^(3*a)*(n:ℚ)^a*E n U
  full : ∀ {A B x b h t v k}, Data H (gap A B x b) h t v → (∀ y ∈ A, y ≤ x) →
    Below x B → B ≠ [] → 1 ≤ b → b ≤ 2 → First 3 B k → b ≤ k →
    E n (gap A B x b) ≤ (b:ℚ)*(u n)^(3*b)*(n:ℚ)^b * (E n (A++[x])*E n B) / n
  passive : ∀ {A B x b h t v k}, Data H (gap A B x b) h t v → (∀ y ∈ A, y ≤ x) →
    Below x B → B ≠ [] → 1 ≤ b → b ≤ 2 → First 3 B k → k < b →
    (b = 1 ∨ fertility 2 B = 0) → E n (gap A B x b) ≤ (L:ℚ)*E n (A++[x]) / n
  active : ∀ {A B x h t v k}, Data H (gap A B x 2) h t v → (∀ y ∈ A, y ≤ x) →
    Below x B → B ≠ [] → First 3 B k → k < 2 → 0 < fertility 2 B →
    E n (gap A B x 2) ≤ ↑(2*L*n^2:Nat)*E n (A++[x]) / n
  split : ∀ {A x B h t v}, Data H (A ++ [x] ++ B) h t v → B ≠ [] → Below x B →
    E n (A ++ [x] ++ B) ≤ E n (A ++ [x])*E n B / n

noncomputable def v (w : Word) : Nat :=
  if hw : w ≠ [] then Classical.choose (first_exists 3 w hw).exists else 0

theorem first (w : Word) (hw : w ≠ []) : First 3 w (v w) := by
  rw [v,dif_pos hw]
  exact Classical.choose_spec (first_exists 3 w hw).exists

theorem eq_v {w : Word} {i : Nat} (hw : w ≠ []) (h : First 3 w i) : v w = i :=
  WordPrime.first_unique (first w hw) h

theorem u_pos (n : Nat) : 0 < u n := lt_of_lt_of_le zero_lt_one (u_one n)

noncomputable def mass (n : Nat) (w : Word) : W :=
  ⟨E n w * (n:ℚ)^(v w) / (u n)^(3*w.length),
    div_nonneg (mul_nonneg (E_nonneg n w) (by positivity)) (pow_nonneg (u_pos n).le _)⟩


variable {n H L : Nat} {Y B X : Word}

theorem scale {z : ℚ} (h : E n X ≤ z) :
    (mass n X).val ≤ z * (n:ℚ)^(v X) / u n ^ (3*X.length) :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
    (pow_nonneg (u_pos n).le _)

private theorem combine (hn : 0 < n) (c b : Nat)
    (hb : b ≤ v B) (ho : v X = v Y + (v B-b) + 1)
    (hl : X.length = Y.length + (B.length+b))
    (h : E n X ≤ (c:ℚ) * (u n)^(3*b)*(n:ℚ)^b * (E n Y * E n B) / n) :
    (mass n X).val ≤ (c:ℚ)*((mass n Y).val * (mass n B).val) := by
  apply (scale h).trans
  apply le_of_eq
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hb
  rw [hj,Nat.add_sub_cancel_left] at ho
  have nh : 0 < (n:ℚ) := by exact_mod_cast hn
  have uh := u_pos n
  simp only [mass,ho,hj,hl,Nat.mul_add,pow_add,pow_one]
  field_simp

private theorem extra (hn : 0 < n) (c : Nat)
    (ho : v X = v Y + 1) (hl : Y.length ≤ X.length)
    (h : E n X ≤ (c:ℚ) * E n Y / n) :
    (mass n X).val ≤ (c:ℚ)*(mass n Y).val := by
  apply (scale h).trans
  have nh : 0 < (n:ℚ) := by exact_mod_cast hn
  have uh := u_pos n
  have Epos := E_nonneg n Y
  apply le_trans _ (le_of_eq (show (c:ℚ)*E n Y / n * (n:ℚ)^(v X) / u n ^(3*Y.length) =
      (c:ℚ)*(mass n Y).val by
    simp only [mass,ho,pow_add,pow_one]
    field_simp
    ))
  apply div_le_div_of_nonneg_left _ (pow_pos uh _)
  · exact pow_le_pow_right₀ (u_one n) (Nat.mul_le_mul_left _ hl)
  · exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) Epos) nh.le) (by positivity)

private theorem lift (a : Nat)
    (ho : v Y = v X + a) (hl : X.length = Y.length+a)
    (h : E n X ≤ (u n)^(3*a)*(n:ℚ)^a * E n Y) :
    (mass n X).val ≤ (mass n Y).val := by
  apply (scale h).trans
  apply le_of_eq
  have uh := u_pos n
  simp only [mass,ho,hl,Nat.mul_add,pow_add]
  field_simp


private theorem gap_order {A : Word} {x b h t r k : Nat}
    (d : Data H (gap A B x b) h t r) (ha : ∀ y ∈ A, y ≤ x)
    (hl : Below x B) (hb : B ≠ []) (hi : b ≤ 2) (hk : First 3 B k) :
    v (gap A B x b) = v (A++[x]) + (k-b) + 1 := by
  have hY := first (A++[x]) (by simp)
  have hB : First 3 (B ++ List.replicate b x) (k-b) := by
    by_cases hh : b ≤ k
    · have he : First 3 B (k-b+b) := by rwa [Nat.sub_add_cancel hh]
      exact (fresh_order hl hb (by omega : b ≤ 3) he).1
    · rw [Nat.sub_eq_zero_of_le (by omega : k ≤ b)]
      have hc := (Bounded.append (Bounded.append d.bounded).2).1
      exact (fresh_short hl hb hc (by omega : b ≤ 3) hk (by omega)).1
  exact eq_v d.ne (separated_order hY hB ha (WordPrime.starts hb hl b) (d.bounded x)).1

private theorem terminal (hn : 0 < n) {w : Word} (d : Data H w H 1 3) :
    Normalized n w.length (cuts 2 w 0 :: cuts 2 w 1 :: cuts 2 w 2 ::
      ((List.range (w.length-3)).map fun i => cuts 2 w (i+3))) (mass n w) := by
  have hl : 3 ≤ w.length := by
    by_contra! he
    exact d.hare.1.ne' (vanishes 3 3 w d.ne he.le)
  have nh : 0 < (n:ℚ) := by exact_mod_cast hn
  have he : u n = ((n:ℚ)+1)/n := by
    rw [u,add_div,div_self nh.ne']
  unfold Normalized
  rw [evaluated n w hl]
  apply le_of_eq
  simp only [mass,eq_v d.ne d.hare,he,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,pow_add,div_pow]
  field_simp


theorem estimates (hn : 0 < n) (e : Bounds H n L) : Estimates H n L (mass n) where
  flat := by
    intro x a hlo hi
    have hne : List.replicate a x ≠ [] := by simp; omega
    have hz := WordPrime.constant (x:=x) hlo hi (first _ hne)
    rw [List.nil_append] at hz
    apply (scale (e.flat x a hlo hi)).trans
    rw [hz,pow_zero,mul_one,List.length_replicate,div_self (pow_pos (u_pos n) _).ne',Nat.cast_one]
  short := by
    intro w h t d hl
    apply (scale (e.short d hl)).trans
    rw [eq_v d.ne d.hare,pow_zero,mul_one]
    exact (div_le_iff₀ (pow_pos (u_pos n) _)).mpr (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (u_one n)))
  fresh := by
    intro U x a h t r d hu hU hlo hi hf
    exact lift a ((eq_v hU hf).trans (by rw [eq_v d.ne d.hare]))
      (by simp [run]) (e.fresh d hu hU hlo hi hf)
  full := by
    intro A B x b h t r k d ha hl hb hlo hi hk hbk
    apply combine hn b b
    · rwa [eq_v hb hk]
    · rw [eq_v hb hk]
      exact gap_order d ha hl hb hi hk
    · simp only [gap,List.length_append,List.length_replicate]
    · exact e.full d ha hl hb hlo hi hk hbk
  passive := by
    intro A B x b h t r k d ha hl hb hlo hi hk hkb hpass
    apply extra hn L
    · rw [gap_order d ha hl hb hi hk,Nat.sub_eq_zero_of_le hkb.le,Nat.add_zero]
    · simp only [gap,List.length_append]
      exact Nat.le_add_right _ _
    · exact e.passive d ha hl hb hlo hi hk hkb hpass
  active := by
    intro A B x h t r k d ha hl hb hk hkb hact
    apply extra hn (2*L*n^2)
    · rw [gap_order d ha hl hb (by decide) hk,Nat.sub_eq_zero_of_le hkb.le,Nat.add_zero]
    · simp only [gap,List.length_append]
      exact Nat.le_add_right _ _
    · exact e.active d ha hl hb hk hkb hact
  split := by
    intro A x B h t r d hb hl
    have he := (WordForced.order (first (A++[x]) (by simp)) (first B hb) hb hl).1
    have hs := e.split d hb hl
    have hh := combine (X:=A++[x]++B) (Y:=A++[x]) (B:=B) hn 1 0 (Nat.zero_le _)
      (by rw [Nat.sub_zero]; exact eq_v d.ne he) (by simp; omega) (by simpa using hs)
    simpa using hh
  mass := by
    intro w d _
    exact terminal hn d

end WordNormalize
#print axioms WordNormalize.estimates
