import WordGap
import WordUpperBridge
import WordPrime
import WordTortoiseLead
import WordLowerGrowth

/-! The positive-growth branch. Local estimates are numerical assumptions on
the evaluated middle channel. Shape, child orders, leading coefficients,
divisibility, and extraction of the retained entries are proved here. -/
namespace WordMass
open GapSearch WordUpper WordSpectrum WordOrders EndpointUpper WordPrime

variable {A B U w : Word} {x a b H n L h t v : Nat} {f : Word → W}

def gap (A B : Word) (x b : Nat) := A ++ [x] ++ (B ++ List.replicate b x)
def run (U : Word) (x a : Nat) := U ++ List.replicate a x

/-- A sufficient set of local scalar inequalities. The intended f is the
middle polynomial at 1/n times n^v divided by (1+1/n)^(3 length).
None of these fields specifies a list, growth exponent or trace. -/
structure Estimates (H n L : Nat) (f : Word → W) : Prop where
  flat : ∀ x a, 1 ≤ a → a ≤ 3 → (f (List.replicate a x)).val ≤ ↑(1:Nat)
  short : ∀ {w h t}, Data H w h t 0 → w.length ≤ 2*H+6 → (f w).val ≤ ↑L
  fresh : ∀ {U x a h t v}, Data H (run U x a) h t v → Below x U → U ≠ [] →
    1 ≤ a → a ≤ 3 → First 3 U (v+a) → (f (run U x a)).val ≤ (f U).val
  full : ∀ {A B x b h t v k}, Data H (gap A B x b) h t v → (∀ y ∈ A, y ≤ x) →
    Below x B → B ≠ [] → 1 ≤ b → b ≤ 2 → First 3 B k → b ≤ k →
    (f (gap A B x b)).val ≤ ↑b * ((f (A++[x])).val * (f B).val)
  passive : ∀ {A B x b h t v k}, Data H (gap A B x b) h t v → (∀ y ∈ A, y ≤ x) →
    Below x B → B ≠ [] → 1 ≤ b → b ≤ 2 → First 3 B k → k < b →
    (b = 1 ∨ fertility 2 B = 0) → (f (gap A B x b)).val ≤ ↑L * (f (A++[x])).val
  active : ∀ {A B x h t v k}, Data H (gap A B x 2) h t v → (∀ y ∈ A, y ≤ x) →
    Below x B → B ≠ [] → First 3 B k → k < 2 → 0 < fertility 2 B →
    (f (gap A B x 2)).val ≤ ↑(2*L*n^2:Nat) * (f (A++[x])).val
  split : ∀ {A x B h t v}, Data H (A ++ [x] ++ B) h t v → B ≠ [] → Below x B →
    (f (A ++ [x] ++ B)).val ≤ (f (A ++ [x])).val * (f B).val
  mass : ∀ {u}, Data H u H 1 3 → u.length+3=n →
    Normalized n u.length (cuts 2 u 0 :: cuts 2 u 1 :: cuts 2 u 2 ::
      ((List.range (u.length-3)).map fun i => cuts 2 u (i+3))) (f u)

theorem run_rule (hh : 0 < H) (e : Estimates H n L f)
    (hu : Below x U) (hlo : 1 ≤ a) (hi : a ≤ 3) (d : Data H (run U x a) h t v) :
    Rule H n L f (run U x a) h t v := by
  unfold run at *
  by_cases hn : U = []
  · subst U
    have z := constant hlo hi d.hare
    subst v
    have ct : cuts 1 ([] ++ List.replicate a x) 0 = 1 := by
      rcases (show a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl <;>
        simp [cuts,fertility,List.permutations',List.eraseDups_cons,drain,feed]
    have ch : cuts 3 ([] ++ List.replicate a x) 0 = 1 := by
      rcases (show a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl <;>
        simp [cuts,fertility,List.permutations',List.eraseDups_cons,drain,feed]
    have ht := WordPrime.first_unique d.tor (show First 1 _ 0 from ⟨by rw [ct]; decide,by simp⟩)
    rw [ht,← d.lead,ch,List.nil_append]
    exact .constant (e.flat x a hlo hi)
  obtain ⟨i,ht,_⟩ := first_exists 1 _ hn
  obtain ⟨j,hj,_⟩ := first_exists 3 _ hn
  obtain ⟨it,hone⟩ := WordTortoise.full_order hu hn hlo hi ht d.tor d.one
  have hb := (Bounded.append d.bounded).1
  by_cases ha : a ≤ j
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ha
    rw [Nat.add_comm] at hk
    subst j
    obtain ⟨hr,he⟩ := fresh_order hu hn hi hj
    have hv := WordPrime.first_unique d.hare hr
    subst k
    have hc : Data H U h i (v+a) := ⟨hn,hb,ht,hone,hj,he.symm.trans d.lead,d.divides⟩
    have hd := Rule.fresh (w:=U ++ List.replicate a x) (n:=n) (L:=L) (f:=f)
      hc (by simp; omega) (by omega) hlo (by omega : a ≤ v+a) (e.fresh d hu hn hlo hi hj)
    rwa [show i-1=t by omega,Nat.add_sub_cancel] at hd
  · obtain ⟨hr,he,hl⟩ := fresh_short hu hn hb hi hj (by omega)
    have hv := WordPrime.first_unique d.hare hr
    subst v
    have he' : fertility 3 (U++List.replicate a x) = h := d.lead
    have := Nat.le_of_dvd hh d.divides
    exact .short (by omega) (e.short d (by rw [List.length_append,List.length_replicate]; omega))


theorem gap_rule (e : Estimates H n L f) (ha : ∀ y ∈ A, y ≤ x)
    (hb : B ≠ []) (hl : Below x B) (hlo : 1 ≤ b) (hi : b ≤ 2)
    (d : Data H (gap A B x b) h t v) : Rule H n L f (gap A B x b) h t v := by
  unfold gap at *
  have hc := d.bounded x
  have hy : A++[x] ≠ [] := by simp
  have hu := List.length_pos_iff.mpr hb
  have hlen : (A++[x]).length < (A++[x]++(B++List.replicate b x)).length := by
    rw [List.length_append (as:=A++[x]),List.length_append (as:=B)]; omega
  have hlen' : B.length < (A++[x]++(B++List.replicate b x)).length := by
    simp only [List.length_append,List.length_singleton]; omega
  obtain ⟨by',bs⟩ := Bounded.append d.bounded
  have bb := (Bounded.append bs).1
  obtain ⟨i,hi',_⟩ := first_exists 1 _ hy
  obtain ⟨j,hj,_⟩ := first_exists 1 _ hb
  obtain ⟨k,hk,_⟩ := first_exists 3 _ hy
  obtain ⟨l,hl',_⟩ := first_exists 3 _ hb
  have ht := WordTortoise.gap_order ha hb hl hlo hi hc hi' hj d.tor
  obtain ⟨hy1,hb1⟩ := WordTortoise.gap_lead ha hb hl hlo hi hc hi' hj d.tor d.one
  subst t
  have hg := starts hb hl b
  by_cases hbl : b ≤ l
  · obtain ⟨u,he⟩ := Nat.exists_eq_add_of_le hbl
    rw [Nat.add_comm] at he
    subst l
    obtain ⟨hp,hq⟩ := fresh_order hl hb (by omega : b ≤ 3) hl'
    obtain ⟨ho,eq⟩ := separated_order hk hp ha hg hc
    have ev := WordPrime.first_unique d.hare ho
    subst v
    rw [hq] at eq
    have ed := d.divides
    rw [← d.lead,eq] at ed ⊢
    have dl := dvd_trans (dvd_mul_right _ _) ed
    have dr := dvd_trans (dvd_mul_left _ _) ed
    have dl' : Data H (A++[x]) _ i k := ⟨hy,by',hi',hy1,hk,rfl,dl⟩
    have dr' : Data H B _ j (u+b) := ⟨hb,bb,hj,hb1,hl',rfl,dr⟩
    have rule := Rule.full (n:=n) (L:=L) (f:=f) dl' dr' hlen hlen'
      (by omega : b=1 ∨ b=2) (by omega) (e.full d ha hl hb hlo hi hl' (by omega))
    rwa [Nat.add_sub_cancel] at rule
  · obtain ⟨hp,hq,_⟩ := fresh_short hl hb bb (by omega : b ≤ 3) hl' (by omega)
    obtain ⟨ho,eq⟩ := separated_order hk hp ha hg hc
    have ev := WordPrime.first_unique d.hare ho
    subst v
    rw [show cuts 3 (B ++ List.replicate b x) 0 = fertility 3 (B ++ List.replicate b x) by rfl] at eq
    have ed := d.divides
    rw [← d.lead,eq] at ed ⊢
    have dl := dvd_trans (dvd_mul_right _ _) ed
    have dl' : Data H (A++[x]) _ i k := ⟨hy,by',hi',hy1,hk,rfl,dl⟩
    by_cases hpass : b = 1 ∨ fertility 2 B = 0
    · exact .passive dl' hlen (by omega) (e.passive d ha hl hb hlo hi hl' (by omega) hpass)
    · have eb : b=2 := by omega
      subst b
      have hm : 0 < fertility 2 B := by omega
      obtain ⟨h3,hr⟩ := WordGap.retained hl hb bb hl' (by omega) hm hj hb1
      exact .active dl' hlen h3 hr (e.active d ha hl hb hl' (by omega) hm)

theorem laws (hh : 0 < H) (e : Estimates H n L f) : Laws H n L f := by
  refine ⟨?_,e.split,e.mass⟩
  intro A x h t v d hmA
  generalize he : A++[x] = w at d ⊢
  cases shape w d.ne d.bounded with
  | lift hu hlo hi => exact run_rule hh e hu hlo hi d
  | @gap y b P Q ha hb hl hi =>
    by_cases hz : b=0
    · subst b
      simp only [List.replicate_zero,List.append_nil] at he
      have hent : WordForced.Ends (A++[x]) := by
        refine ⟨x,A,rfl,?_⟩
        intro a hm
        rcases List.mem_append.mp hm with h|h
        · exact hmA a h
        · simp at h; omega
      rw [he] at hent
      obtain ⟨a,R,eq,hmax⟩ := hent
      obtain ⟨q,j,rfl⟩ := WordForced.snoc hb
      have h1 := hmax y (by simp)
      have h2 := hl j (by simp)
      rw [← List.append_assoc] at eq
      have hj := congrArg List.getLast? eq
      rw [List.getLast?_concat,List.getLast?_concat] at hj
      have := Option.some.inj hj
      omega
    · exact gap_rule e ha hb hl (by omega) hi d

theorem upper {K : Nat} (hk : 2 ≤ K) (hh : 0 < H) (hl : H < 2*K)
    (e : Estimates H (3*K) L f) : Upper K H L :=
  upper_from_laws (laws hh e) hk hh hl

theorem growth (low : WordLower.Local) (hh : 0 < H) (hc : 2 ≤ Ω H)
    (ho : 0 < optimum H) (hl : 0 < L)
    (weights : ∀ K, 2 ≤ K → H < 2*K → ∃ f, Estimates H (3*K) L f) :
    ∃ K₀ : Nat, ∀ s : Nat, ∃ C : Nat, ∀ K : Nat, K₀ ≤ K →
      let d := 2*optimum H - 1
      WordSpectrum.A K H ≤ factor L Ω H * (3*K)^d + 1 ∧
        (3*K)^(d*s) ≤ C * (WordSpectrum.A K H)^s * (3*K) := by
  obtain ⟨B,hB⟩ := WordLower.growth low hh hc ho hl
  refine ⟨B+H+2,fun s => ?_⟩
  obtain ⟨C,hC⟩ := hB s
  refine ⟨C,fun K hk => ?_⟩
  obtain ⟨_,ef⟩ := weights K (by omega) (by omega)
  exact hC K (by omega) (upper (by omega) hh (by omega) ef)

end WordMass
#print axioms WordMass.laws
#print axioms WordMass.growth
