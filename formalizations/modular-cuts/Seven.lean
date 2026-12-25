import Std

/-!
# Sharp lower envelope for the mixed (25, 49) donor test

The main result is `Branch.Seven.lower_mixed`. Its hypotheses are existence
of two representations at the same length and budget. For each representation
we allow independent donor lists at the two primes but require a common
correction count. This relaxation suffices for a necessary lower bound.

The mathematical model here starts with locally normalized binomial cores,
their logarithmic derivatives, and the specified additive correction entries.
It does not formalize the reduction of word recurrences to these cores, the
passage to reduced residues, simultaneous realization of target jets by CRT,
or the upper bound. See branch-seven.md for the surrounding arguments.

Rudik Rompich's mathematical research project. Proof developed with OpenAI Codex.
-/

namespace Branch.Seven

/- The projected record at 49. h is the logarithm base 2 modulo sign
on F₇ˣ. f is (H^6-1)/7 modulo 7. x,y,j are L₂,L₃,J modulo 49. -/
structure Record where
  h : Nat
  f : Nat
  x : Nat
  y : Nat
  j : Nat
  deriving DecidableEq, Repr

structure Counts where
  a : Nat -- count of ±1
  b : Nat -- count of +2
  c : Nat -- count of −2
  d : Nat -- count of +3
  e : Nat -- count of −3
  u : Nat -- digit sum over ±1
  v : Nat -- digit sum over ±2
  w : Nat -- digit sum over +3
  t : Nat -- digit sum over −3
  deriving DecidableEq, Repr

def Counts.len (s : Counts) : Nat := s.a+s.b+s.c+s.d+s.e

def Counts.valid (s : Counts) : Prop :=
  (s.a = 0 → s.u = 0) ∧ (s.b+s.c = 0 → s.v = 0) ∧
  (s.d = 0 → s.w = 0) ∧ (s.e = 0 → s.t = 0)

def Counts.record (s : Counts) (ℓ : Nat) : Record :=
  ⟨(s.b+s.c+2*(s.d+s.e))%3,
   (2*(s.b+s.c)+6*(s.d+s.e)+6*(s.u+s.v+s.w+s.t))%7,
   (7*(s.b+s.c)+22*(s.d+s.e)+7*(6*s.u+s.v)+10*ℓ)%49,
   (30*s.b+47*s.c+36*s.d+45*s.e+7*(5*s.u+2*s.v+2*s.w+5*s.t)+34*ℓ)%49,
   (37*(s.b+s.c)+39*(s.d+s.e)+19*ℓ)%49⟩

/- Residual targets after subtracting four compulsory corrections. -/
def target₁ : Record := ⟨0,0,0,7,26⟩
def target₂ : Record := ⟨2,6,0,14,28⟩

/- The variables b and d below count ±2 and ±3 together. -/
theorem counts_first (b d ℓ : Nat) (len : b+d+3*ℓ ≤ 82)
    (h : (b+2*d)%3 = 0) (x : (d+3*ℓ)%7 = 0) (j : (37*b+39*d+19*ℓ)%49 = 26) :
    b = 6 ∧ d = 0 ∧ ℓ = 0 := by
  omega

theorem counts_second (b d : Nat) (len : b+d ≤ 83)
    (h : (b+2*d)%3 = 2) (x : d%7 = 0) (j : (37*b+39*d)%49 = 28) :
    b = 14 ∧ d = 0 ∨ b = 0 ∧ d = 7 := by
  omega

theorem first_case (b c u v : Nat) (bc : b+c=6)
    (hx : (7*(b+c)+7*(6*u+v))%49=0)
    (hy : (30*b+47*c+7*(5*u+2*v))%49=7) : False := by
  have hb : (30*b+47*c)%7=0 := by omega
  have heq : b=3 ∧ c=3 := by clear hx hy; omega
  obtain ⟨rfl,rfl⟩ := heq
  omega

theorem second_case (b c u v : Nat) (bc : b+c=14)
    (hx : (7*(b+c)+7*(6*u+v))%49=0)
    (hy : (30*b+47*c+7*(5*u+2*v))%49=14) : False := by
  have hb : (30*b+47*c)%7=0 := by omega
  have heq : b=0 ∨ b=7 ∨ b=14 := by clear hx hy; omega
  rcases heq with rfl|rfl|rfl <;> omega

theorem third_case (d e u w t : Nat) (de : d+e=7)
    (hd : d=0 → w=0) (he : e=0 → t=0)
    (hf : (6*(d+e)+6*(u+w+t))%7=6)
    (hx : (22*(d+e)+7*(6*u))%49=0)
    (hy : (36*d+45*e+7*(5*u+2*w+5*t))%49=14) : False := by
  have hb : (36*d+45*e)%7=0 := by clear hf hx hd he; omega
  have heq : d=0 ∨ e=0 := by clear hx hy hf hd he; omega
  have hu : u%7=1 := by clear hf hy hd he; omega
  have hwt : (w+t)%7=0 := by clear hx hy hd he; omega
  rcases heq with rfl|rfl <;> omega

theorem reduce_x (b d u v ℓ : Nat)
    (hx : (7*b+22*d+7*(6*u+v)+10*ℓ)%49=0) : (d+3*ℓ)%7=0 := by
  omega

theorem lower_first (s : Counts) (ℓ : Nat) (valid : s.valid)
    (h : s.len + 3*ℓ ≤ 82) : s.record ℓ ≠ target₁ := by
  have hm : (s.b+s.c)+(s.d+s.e)+3*ℓ ≤ 82 := by unfold Counts.len at h; omega
  intro he
  simp only [Counts.record, target₁, Record.mk.injEq] at he
  obtain ⟨hh,_,hx,hy,hj⟩ := he
  obtain ⟨hb,hd,hl⟩ := counts_first _ _ _ hm hh (reduce_x _ _ _ _ _ hx) hj
  clear hh hj
  obtain ⟨_,_,hw,ht⟩ := valid
  have hd₁ : s.d = 0 := Nat.eq_zero_of_add_eq_zero_right hd
  have hd₂ : s.e = 0 := Nat.eq_zero_of_add_eq_zero_left hd
  simp only [hd₁, hd₂, hw hd₁, ht hd₂, hl, Nat.mul_zero, Nat.add_zero] at hx hy
  exact first_case _ _ _ _ hb hx hy

theorem lower_second (s : Counts) (valid : s.valid)
    (h : s.len ≤ 83) : s.record 0 ≠ target₂ := by
  have hm : (s.b+s.c)+(s.d+s.e) ≤ 83 := by unfold Counts.len at h; omega
  intro he
  simp only [Counts.record, target₂, Record.mk.injEq] at he
  obtain ⟨hh,hf,hx,hy,hj⟩ := he
  have hr := reduce_x _ _ _ _ _ hx
  simp only [Nat.mul_zero, Nat.add_zero] at hx hy hj hr
  obtain ⟨_,hv,hw,ht⟩ := valid
  rcases counts_second _ _ hm hh hr hj with ⟨hb,hd⟩|⟨hb,hd⟩
  · clear hh hf hj
    have hd₁ : s.d = 0 := Nat.eq_zero_of_add_eq_zero_right hd
    have hd₂ : s.e = 0 := Nat.eq_zero_of_add_eq_zero_left hd
    simp only [hd₁, hd₂, hw hd₁, ht hd₂, Nat.mul_zero, Nat.add_zero] at hx hy
    exact second_case _ _ _ _ hb hx hy
  · clear hh hj
    have hb₁ : s.b = 0 := Nat.eq_zero_of_add_eq_zero_right hb
    have hb₂ : s.c = 0 := Nat.eq_zero_of_add_eq_zero_left hb
    simp only [hb₁, hb₂, hv hb, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hx hy hf
    exact third_case _ _ _ _ _ hd hw ht hf hx hy

def Meets (r c : Nat) (R : Record) : Prop :=
  ∃ (s : Counts) (ℓ : Nat), s.valid ∧ s.len = r ∧ 4+5*ℓ ≤ r ∧ 4+5*ℓ ≤ c ∧ s.record ℓ = R

/- The numerical bound is used together with the conclusion 4 ≤ c. -/
def threshold (c : Nat) : Nat :=
  if c ≤ 8 then 84 else if c ≤ 53 then 83-3*((c-4)/5) else 54

theorem lower (r c : Nat) (h₁ : Meets r c target₁) (h₂ : Meets r c target₂) :
    4 ≤ c ∧ threshold c ≤ r := by
  obtain ⟨s,ℓ,hs,hr,hl,hc,ht⟩ := h₁
  obtain ⟨s',ℓ',hs',hr',hl',hc',ht'⟩ := h₂
  have h : 83 ≤ s.len+3*ℓ := by
    apply Nat.le_of_not_lt
    intro h
    exact lower_first _ _ hs (by omega) ht
  have h' : ℓ'=0 → 84 ≤ s'.len := by
    intro he
    subst ℓ'
    apply Nat.le_of_not_lt
    intro h'
    exact lower_second _ hs' (by omega) ht'
  unfold threshold
  split
  · omega
  · split <;> omega

#print axioms lower

def logarithm (q : Fin 49) : Nat :=
  match q.val%7 with
  | 2 | 5 => 1
  | 3 | 4 => 2
  | _ => 0

def quotient (q : Fin 49) : Nat := ((q.val^6-1)/7)%7

set_option maxHeartbeats 2000000 in
theorem product :
    ∀ q r : Fin 49, q.val%7 ≠ 0 → r.val%7 ≠ 0 →
      (q*r).val%7 ≠ 0 ∧ logarithm (q*r) = (logarithm q + logarithm r)%3 ∧
      quotient (q*r) = (quotient q + quotient r)%7 := by
  decide +kernel

#print axioms product

/- Laurent coordinates in the written proof, reduced modulo 49.
   The inverses of 48, 64 and 5760 modulo 49 are 48, 36 and 20. -/
def atom (q : Fin 49) : Record :=
  let n := q.val
  let i := n^41 % 49
  ⟨logarithm q,
   quotient q,
   (48*(n^2+2+46*i^2))%49,
   (36*(47*n^2+n+45+47*i+6*i^2+i^3))%49,
   (20*(48*n^4+36*n^2+47+12*i^2+4*i^4))%49⟩

/- Standard core after removing the padding z². The binomials of
   (q−1)/2 and (q+1)/2 can use the nonnegative representatives n and n+1
   since all factorials through 5! are units modulo 49. -/
def binom2 (n : Nat) := n*(n-1)/2
def binom3 (n : Nat) := n*(n-1)*(n-2)/6
def binom4 (n : Nat) := n*(n-1)*(n-2)*(n-3)/24
def binom5 (n : Nat) := n*(n-1)*(n-2)*(n-3)*(n-4)/120

def core (q : Fin 49) : Record :=
  let n := ((q.val+48)*25)%49
  let i := q.val^41%49
  let a₁ := binom2 n + binom2 (n+1)
  let a₂ := binom3 n + binom3 (n+1)
  let a₃ := binom4 n + binom4 (n+1)
  let a₄ := binom5 n + binom5 (n+1)
  let w₁ := (i*a₁)%49
  let w₂ := (i*(2*a₂+48*a₁*w₁))%49
  let w₃ := (i*(3*a₃+48*(a₂*w₁+a₁*w₂)))%49
  let w₄ := (i*(4*a₄+48*(a₃*w₁+a₂*w₂+a₁*w₃)))%49
  let x := (w₂+w₁)%49
  let y := (w₃+48*w₁)%49
  let z := (w₄+w₁)%49
  ⟨logarithm q, quotient q, x, y, (x+4*y+2*z)%49⟩

theorem core_ok : ∀ q : Fin 49, q.val%7 ≠ 0 →
    (2*(((q.val+48)*25)%49)+1)%49 = q.val ∧ atom q = core q := by
  decide +kernel

#print axioms core_ok

/- For the signed residue a of q, its digit t satisfies q=a(1+7t) mod 49. -/
def tally (q : Fin 49) : Counts :=
  let digit := fun i => ((q.val*i - 1) / 7)%7
  match q.val%7 with
  | 1 => ⟨1,0,0,0,0,digit 1,0,0,0⟩
  | 6 => ⟨1,0,0,0,0,digit 48,0,0,0⟩
  | 2 => ⟨0,1,0,0,0,0,digit 25,0,0⟩
  | 5 => ⟨0,0,1,0,0,0,digit 24,0,0⟩
  | 3 => ⟨0,0,0,1,0,0,0,digit 33,0⟩
  | _ => ⟨0,0,0,0,1,0,0,0,digit 16⟩

theorem tally_ok :
    ∀ q : Fin 49, q.val%7 ≠ 0 →
    q.val * (q.val^41%49)%49 = 1 ∧ (tally q).len = 1 ∧ (tally q).valid ∧
    (tally q).record 0 = atom q := by
  unfold Counts.valid
  decide +kernel

#print axioms tally_ok

def Counts.plus (s r : Counts) : Counts :=
  ⟨s.a+r.a,s.b+r.b,s.c+r.c,s.d+r.d,s.e+r.e,s.u+r.u,s.v+r.v,s.w+r.w,s.t+r.t⟩

def Record.plus (s r : Record) : Record :=
  ⟨(s.h+r.h)%3,(s.f+r.f)%7,(s.x+r.x)%49,(s.y+r.y)%49,(s.j+r.j)%49⟩

theorem Counts.plus_len (s r : Counts) : (s.plus r).len = s.len+r.len := by
  simp only [Counts.len, Counts.plus]
  omega

theorem Counts.plus_valid (s r : Counts) (hs : s.valid) (hr : r.valid) : (s.plus r).valid := by
  unfold Counts.valid at *
  simp only [Counts.plus]
  omega

theorem Counts.plus_record (s r : Counts) (ℓ : Nat) :
    (s.plus r).record ℓ = (s.record 0).plus (r.record ℓ) := by
  simp only [Counts.plus, Counts.record, Record.plus, Record.mk.injEq,
    Nat.mul_zero, Nat.add_zero, ← Nat.add_mod]
  repeat' constructor
  all_goals omega

structure Output where
  H : Fin 49
  x : Nat
  y : Nat
  j : Nat
  deriving DecidableEq

def project (o : Output) : Record := ⟨logarithm o.H, quotient o.H, o.x, o.y, o.j⟩

/- The residual 5ℓ corrections contribute (10ℓ,34ℓ,19ℓ) mod 49. -/
def evaluate (ℓ : Nat) : List (Fin 49) → Output
  | [] => ⟨1, (10*ℓ)%49, (34*ℓ)%49, (19*ℓ)%49⟩
  | q :: qs =>
    let o := evaluate ℓ qs
    ⟨q*o.H, ((core q).x+o.x)%49, ((core q).y+o.y)%49, ((core q).j+o.j)%49⟩

theorem aggregate (ℓ : Nat) (qs : List (Fin 49)) (hu : ∀ q ∈ qs, q.val%7 ≠ 0) :
    (evaluate ℓ qs).H.val%7 ≠ 0 ∧
    ∃ s : Counts, s.valid ∧ s.len = qs.length ∧ s.record ℓ = project (evaluate ℓ qs) := by
  induction qs with
  | nil =>
    refine ⟨by change (1:Nat)%7 ≠ 0; decide, ⟨0,0,0,0,0,0,0,0,0⟩, ?_, rfl, ?_⟩
    · simp [Counts.valid]
    · simp [Counts.record, evaluate, project, quotient, logarithm]
  | cons q qs ih =>
    obtain ⟨hr, s, hs, hl, he⟩ := ih (fun r h => hu r (List.mem_cons_of_mem _ h))
    have hq := hu q (List.mem_cons_self ..)
    obtain ⟨hp, hh, hf⟩ := product _ _ hq hr
    obtain ⟨_, hlen, hv, ha⟩ := tally_ok q hq
    refine ⟨hp, (tally q).plus s, Counts.plus_valid _ _ hv hs, ?_, ?_⟩
    · rw [Counts.plus_len, hlen, hl, Nat.add_comm]
      rfl
    · rw [Counts.plus_record, ha, (core_ok q hq).2, he]
      simp only [evaluate, project, hh, hf, Record.plus]
      rfl

def Reaches (r c : Nat) (out : Output) : Prop :=
  ∃ (qs : List (Fin 49)) (j : Nat), (∀ q ∈ qs, q.val%7 ≠ 0) ∧ qs.length = r ∧
    j ≤ r ∧ j ≤ c ∧ (3*j)%5 = 2 ∧ evaluate ((j-4)/5) qs = out

theorem Reaches.meets {r c : Nat} {out : Output} (h : Reaches r c out) :
    Meets r c (project out) := by
  obtain ⟨qs, j, hu, hlen, hr, hc, hj, rfl⟩ := h
  obtain ⟨_, s, hs, hl, he⟩ := aggregate ((j-4)/5) qs hu
  exact ⟨s, _, hs, hl.trans hlen, by omega, by omega, he⟩

theorem lower_donors (r c : Nat)
    (h₁ : Reaches r c ⟨1,0,7,26⟩) (h₂ : Reaches r c ⟨3,0,14,28⟩) :
    4 ≤ c ∧ threshold c ≤ r := by
  exact lower r c h₁.meets h₂.meets

#print axioms lower_donors

namespace Five

/- Only H modulo 25 and the three L-coordinates modulo 5 are needed.
   For the degree-five binomial coefficients, use (q−1)/2 modulo 25.
   The first component computes H by multiplication. -/

structure Data where
  H : Fin 25
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq

def quotient (q : Fin 25) := ((q.val^4-1)/5)%5

theorem product :
    ∀ q r : Fin 25, q.val%5 ≠ 0 → r.val%5 ≠ 0 →
      (q*r).val%5 ≠ 0 ∧ quotient (q*r) = (quotient q + quotient r)%5 := by
  decide +kernel

def core (q : Fin 25) : Data :=
  let n := ((q.val+24)*13)%25
  let i := q.val^3%5
  let a₁ := binom2 n + binom2 (n+1)
  let a₂ := binom3 n + binom3 (n+1)
  let a₃ := binom4 n + binom4 (n+1)
  let a₄ := binom5 n + binom5 (n+1)
  let w₁ := (i*a₁)%5
  let w₂ := (i*(2*a₂+4*a₁*w₁))%5
  let w₃ := (i*(3*a₃+4*(a₂*w₁+a₁*w₂)))%5
  let w₄ := (i*(4*a₄+4*(a₃*w₁+a₂*w₂+a₁*w₃)))%5
  ⟨q, (w₂+w₁)%5, (w₃+4*w₁)%5, (w₄+w₁)%5⟩

def A (o : Data) : Nat := (o.z + 4*quotient o.H + o.x + 2*o.y)%5

theorem core_ok : ∀ q : Fin 25, q.val%5 ≠ 0 →
    (2*(((q.val+24)*13)%25)+1)%25 = q.val ∧ q.val * (q.val^3%5)%5 = 1 ∧
    (core q).H = q ∧ A (core q) = 0 := by
  decide +kernel

def plus (a b : Data) : Data :=
  ⟨a.H*b.H, (a.x+b.x)%5, (a.y+b.y)%5, (a.z+b.z)%5⟩

theorem plus_A (a b : Data) (ha : a.H.val%5 ≠ 0) (hb : b.H.val%5 ≠ 0) :
    (plus a b).H.val%5 ≠ 0 ∧ A (plus a b) = (A a + A b)%5 := by
  obtain ⟨hp,hq⟩ := product _ _ ha hb
  refine ⟨hp, ?_⟩
  simp only [A, plus, hq, ← Nat.add_mod]
  omega

def evaluate (j : Nat) : List (Fin 25) → Data
  | [] => ⟨1, (2*j)%5, (2*j)%5, (2*j)%5⟩
  | q :: qs => plus (core q) (evaluate j qs)

theorem invariant (j : Nat) (qs : List (Fin 25)) (hu : ∀ q ∈ qs, q.val%5 ≠ 0) :
    (evaluate j qs).H.val%5 ≠ 0 ∧ A (evaluate j qs) = (3*j)%5 := by
  induction qs with
  | nil =>
    refine ⟨by change (1:Nat)%5 ≠ 0; decide, ?_⟩
    simp only [evaluate, A, show quotient 1 = 0 by decide]
    omega
  | cons q qs ih =>
    obtain ⟨hr, he⟩ := ih (fun r h => hu r (List.mem_cons_of_mem _ h))
    have hq := hu q (List.mem_cons_self ..)
    obtain ⟨_, _, hh, ha⟩ := core_ok q hq
    obtain ⟨hp, ht⟩ := plus_A (core q) (evaluate j qs) (by rwa [hh]) hr
    exact ⟨hp, by rw [evaluate, ht, ha, he, Nat.zero_add, Nat.mod_mod]⟩

/- This is the projection of 1+3X⁴ at the prime 5. -/
def forces (r j : Nat) : Prop :=
  ∃ qs : List (Fin 25), (∀ q ∈ qs, q.val%5 ≠ 0) ∧ qs.length = r ∧
    evaluate j qs = ⟨1,0,0,2⟩

theorem forced {r j : Nat} (h : forces r j) : (3*j)%5 = 2 := by
  obtain ⟨qs, hu, _, ht⟩ := h
  have he := (invariant j qs hu).2
  rw [ht] at he
  exact he.symm

#print axioms forced

end Five

/- Apply all j corrections to the uncorrected seven-adic record.
   Their entries (2,−3,−6) are written with positive representatives. -/
def corrected (j : Nat) (o : Output) : Output :=
  ⟨o.H, (o.x+2*j)%49, (o.y+46*j)%49, (o.j+43*j)%49⟩

theorem residual (ℓ : Nat) (qs : List (Fin 49)) :
    evaluate ℓ qs = corrected (5*ℓ) (evaluate 0 qs) := by
  induction qs with
  | nil =>
    simp only [evaluate, corrected, Output.mk.injEq, eq_self, true_and]
    omega
  | cons q qs ih =>
    simp only [evaluate, ih, corrected, Output.mk.injEq, eq_self, true_and]
    omega

/- Mixed allows independent donor lists with a common correction count. -/
def Mixed (r c : Nat) (out : Output) : Prop :=
  ∃ (qs : List (Fin 49)) (j : Nat), (∀ q ∈ qs, q.val%7 ≠ 0) ∧ qs.length = r ∧
    j ≤ r ∧ j ≤ c ∧ Five.forces r j ∧ corrected j (evaluate 0 qs) = out

def subtractFour (o : Output) : Output :=
  ⟨o.H, (o.x+41)%49, (o.y+12)%49, (o.j+24)%49⟩

theorem subtract_corrected (j : Nat) (o : Output) (hj : (3*j)%5=2) :
    corrected (5*((j-4)/5)) o = subtractFour (corrected j o) := by
  simp only [corrected, subtractFour, Output.mk.injEq, eq_self, true_and]
  omega

theorem Mixed.reaches {r c : Nat} {out : Output} (h : Mixed r c out) :
    Reaches r c (subtractFour out) := by
  obtain ⟨qs, j, hu, hlen, hr, hc, ht, rfl⟩ := h
  have hj := Five.forced ht
  refine ⟨qs, j, hu, hlen, hr, hc, hj, ?_⟩
  rw [residual, subtract_corrected _ _ hj]

/-- The two mixed targets force the lower envelope for every budget. -/
theorem lower_mixed (r c : Nat)
    (h₁ : Mixed r c ⟨1,8,44,2⟩) (h₂ : Mixed r c ⟨3,8,2,4⟩) :
    4 ≤ c ∧ threshold c ≤ r := by
  exact lower_donors r c h₁.reaches h₂.reaches

#print axioms lower_mixed

end Branch.Seven
