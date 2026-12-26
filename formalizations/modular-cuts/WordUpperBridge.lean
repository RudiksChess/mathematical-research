import WordUpperCutoff
import WordForced

/-! Recover the upper trace by induction on actual words. The remaining
local hypotheses are numerical control of the middle channel and one-step
rules at words ending in their maximum. No endpoint trace is assumed. -/
namespace WordUpper
open GapSearch WordOrders WordSpectrum EndpointUpper GapBudget

variable {w A B : Word} {n H L h t v x : Nat}

theorem decompose (hw : w ≠ []) :
    ∃ A : Word, ∃ x : Nat, ∃ B : Word, w = A ++ [x] ++ B ∧
      (∀ a ∈ A, a ≤ x) ∧ Below x B := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases h : ∀ b ∈ w, b < a
    · exact ⟨[],a,w,rfl,by simp,h⟩
    have hn : w ≠ [] := by intro e; simp [e] at h
    obtain ⟨A,x,B,rfl,ha,hb⟩ := ih hn
    have he : a ≤ x := by
      by_contra! hc
      apply h
      intro b hm
      simp only [List.mem_append,List.mem_singleton] at hm
      rcases hm with (hm|rfl)|hm
      · exact (ha b hm).trans_lt hc
      · exact hc
      · exact (hb b hm).trans hc
    exact ⟨a::A,x,B,rfl,by simp [he]; exact ha,hb⟩

structure Data (H : Nat) (w : Word) (h t v : Nat) : Prop where
  ne : w ≠ []
  bounded : Bounded w
  tor : First 1 w t
  one : cuts 1 w t = 1
  hare : First 3 w v
  lead : cuts 3 w v = h
  divides : h ∣ H

private theorem first_unique {m i j : Nat} (ha : First m w i) (hb : First m w j) : i=j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with e|e
  · exact ha.1.ne' (hb.2 i e)
  · exact hb.1.ne' (ha.2 j e)

theorem split_data (d : Data H (A ++ [x] ++ B) h t v) (hb : B ≠ []) (hl : Below x B) :
    ∃ h₁ t₁ v₁ h₂ t₂ v₂, Data H (A ++ [x]) h₁ t₁ v₁ ∧ Data H B h₂ t₂ v₂ ∧
      h=h₁*h₂ ∧ t=t₁+t₂+1 ∧ v=v₁+v₂+1 := by
  have ha : A ++ [x] ≠ [] := by simp
  obtain ⟨i,hi,_⟩ := first_exists 1 _ ha
  obtain ⟨j,hj,_⟩ := first_exists 1 _ hb
  obtain ⟨r,hr,_⟩ := first_exists 3 _ ha
  obtain ⟨s,hs,_⟩ := first_exists 3 _ hb
  obtain ⟨ht,et⟩ := WordForced.order hi hj hb hl
  obtain ⟨hv,ev⟩ := WordForced.order hr hs hb hl
  have h1 := first_unique d.tor ht
  have h2 := first_unique d.hare hv
  rw [← h1,d.one] at et
  rw [← h2,d.lead] at ev
  have hu := Nat.eq_one_of_mul_eq_one_right et.symm
  have hu' := Nat.eq_one_of_mul_eq_one_left et.symm
  have hd := d.divides
  rw [ev] at hd
  obtain ⟨ba,bb⟩ := Bounded.append d.bounded
  exact ⟨_,_,_,_,_,_,⟨ha,ba,hi,hu,hr,rfl,
      dvd_trans (dvd_mul_right _ _) hd⟩,
    ⟨hb,bb,hj,hu',hs,rfl,dvd_trans (dvd_mul_left _ _) hd⟩,
    ev,h1,h2⟩

/-- One step at a terminal maximum. Local mass comparisons use a single
function on words. Children must be shorter and have their actual orders. -/
inductive Rule (H n L : Nat) (f : Word → W) (w : Word) : Nat → Nat → Nat → Prop
  | constant (e : (f w).val ≤ (↑(1:Nat) : Rat)) : Rule H n L f w 1 0 0
  | short {p t} (hp : 2 ≤ p) (e : (f w).val ≤ ↑L) : Rule H n L f w p t 0
  | fresh {u h t v a} (child : Data H u h t v) (hu : u.length < w.length)
      (ht : 1 ≤ t) (ha : 1 ≤ a) (hv : a ≤ v) (e : (f w).val ≤ (f u).val) :
      Rule H n L f w h (t-1) (v-a)
  | full {u b h t v p j k a} (left : Data H u h t v) (right : Data H b p j k)
      (hu : u.length < w.length) (hb : b.length < w.length)
      (ha : a=1 ∨ a=2) (hk : a ≤ k)
      (e : (f w).val ≤ ↑a * ((f u).val * (f b).val)) :
      Rule H n L f w (h*p) (t+j) (v+(k-a)+1)
  | passive {u h t v p j} (left : Data H u h t v) (hu : u.length < w.length)
      (hp : 2 ≤ p) (e : (f w).val ≤ ↑L * (f u).val) :
      Rule H n L f w (h*p) (t+j) (v+1)
  | active {u h t v p j} (left : Data H u h t v) (hu : u.length < w.length)
      (hp : 3 ≤ p) (hr : Retained (p,j))
      (e : (f w).val ≤ ↑(2*L*n^2 : Nat) * (f u).val) :
      Rule H n L f w (h*p) (t+j) (v+1)

structure Laws (H n L : Nat) (f : Word → W) : Prop where
  terminal : ∀ {A x h t v}, Data H (A ++ [x]) h t v →
    (∀ a ∈ A, a ≤ x) → Rule H n L f (A ++ [x]) h t v
  split : ∀ {A x B h t v}, Data H (A ++ [x] ++ B) h t v → B ≠ [] → Below x B →
    (f (A ++ [x] ++ B)).val ≤ (f (A ++ [x])).val * (f B).val
  mass : ∀ {u}, Data H u H 1 3 → u.length+3=n →
    Normalized n u.length (cuts 2 u 0 :: cuts 2 u 1 :: cuts 2 u 2 ::
      ((List.range (u.length-3)).map fun i => cuts 2 u (i+3))) (f u)

variable {f : Word → W}

theorem derive (law : Laws H n L f) (d : Data H w h t v) :
    ∃ gs, Trace Retained n L h t v gs (f w) := by
  induction w using WellFounded.induction (measure List.length).wf generalizing h t v with
  | h w ih =>
    obtain ⟨A,x,B,rfl,ha,hb⟩ := decompose d.ne
    by_cases e : B = []
    · subst B
      rw [List.append_nil] at d ih ⊢
      cases law.terminal d ha with
      | constant he => exact ⟨_,.flat he⟩
      | short hp he => exact ⟨_,.short hp he⟩
      | fresh c hu ht ha' hv he =>
        obtain ⟨_,hc⟩ := ih _ hu c
        exact ⟨_,.lift hc ht ha' hv he⟩
      | full c r hu hr ha' hk he =>
        obtain ⟨_,hc⟩ := ih _ hu c
        obtain ⟨_,hd⟩ := ih _ hr r
        exact ⟨_,.separated hc hd ha' hk he⟩
      | passive c hu hp he =>
        obtain ⟨_,hc⟩ := ih _ hu c
        exact ⟨_,.passive hc hp he⟩
      | active c hu hp hr he =>
        obtain ⟨_,hc⟩ := ih _ hu c
        exact ⟨_,.active hc hp hr he⟩
    · obtain ⟨_,_,_,_,_,_,d₁,d₂,rfl,rfl,rfl⟩ := split_data d e hb
      have he := List.length_pos_iff.mpr e
      obtain ⟨_,t₁⟩ := ih _ (show (A++[x]).length < (A++[x]++B).length by
        rw [List.length_append (as:=A++[x])]; omega) d₁
      obtain ⟨_,t₂⟩ := ih _ (show B.length < (A++[x]++B).length by simp; omega) d₂
      exact ⟨_,.concat t₁ t₂ (law.split d e hb)⟩

theorem upper_from_laws {K : Nat} (law : Laws H (3*K) L f) (hk : 2 ≤ K)
    (hh : 0 < H) (large : H < 2*K) : Upper K H L := by
  intro w hw
  obtain ⟨u,p,ho,he⟩ := ordered_prefix hk hh large hw
  have d : Data H u H 1 3 :=
    ⟨p.ne,p.bounded,p.tortoise_first,p.tortoise_lead,ho,he,dvd_refl H⟩
  obtain ⟨gs,tr⟩ := derive law d
  have hl := p.size
  exact ⟨gs,f u,u.length,_,_,_,_,tr,by omega,law.mass d hl,p.middle⟩

end WordUpper
#print axioms WordUpper.split_data
#print axioms WordUpper.derive
#print axioms WordUpper.upper_from_laws
