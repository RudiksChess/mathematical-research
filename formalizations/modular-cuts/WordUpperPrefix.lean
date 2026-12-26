import WordUpperFibres
import WordSpectrum

/-! Terminal decomposition at the actual endpoint counts. The order
conclusion is unconditional for h < 4. For arbitrary h it uses only the
one-step refinement bound in the first three possible degrees. -/

namespace WordUpper
open GapSearch WordFibres WordSlots WordOrders WordSpectrum EndpointUpper

variable {w u : Word} {K h x : Nat}

theorem terminal_slots (hw : Below x w) (hne : w ≠ []) :
    fertility 1 (w ++ [x,x,x]) = 2*cuts 1 w 0 + cuts 1 w 1 ∧
    fertility 2 (w ++ [x,x,x]) = EndpointUpper.slots3 (cuts 2 w 0) (cuts 2 w 1) (cuts 2 w 2) ∧
    fertility 3 (w ++ [x,x,x]) = 4*cuts 3 w 0 + 6*cuts 3 w 1 + 4*cuts 3 w 2 + cuts 3 w 3 :=
  ⟨(tortoise_fibre hw).trans (card_slots2 1 w hne),
    (middle_fibre hw).trans (card_slots3 2 w hne),
    (hare_fibre hw).trans (card_slots4 3 w hne)⟩

structure Prefix (K h : Nat) (w u : Word) : Prop where
  eq : w = u ++ [K-1,K-1,K-1]
  size : u.length + 3 = 3*K
  ne : u ≠ []
  below : Below (K-1) u
  triple : ∀ a < K-1, u.count a = 3
  tortoise_first : First 1 u 1
  tortoise_lead : cuts 1 u 1 = 1
  middle : fertility 2 w = EndpointUpper.slots3 (cuts 2 u 0) (cuts 2 u 1) (cuts 2 u 2)
  hare : h = 4*cuts 3 u 0 + 6*cuts 3 u 1 + 4*cuts 3 u 2 + cuts 3 u 3

theorem prefix_exists (hk : 2 ≤ K) (hh : 0 < h) (hw : w ∈ pool K h) :
    ∃ u, Prefix K h w u := by
  obtain ⟨⟨hl,hb⟩,hc,ht,hH⟩ := (mem_pool K h w).mp hw
  obtain ⟨u,rfl,hu⟩ := positive_hare (x:=K-1)
    (fun a ha => by have := hb a ha; omega) (hc _ (by omega)) (by omega)
  simp only [List.length_append,List.length_cons,List.length_nil] at hl
  have hne : u ≠ [] := by intro e; rw [e,List.length_nil] at hl; omega
  obtain ⟨h1,h2,h3⟩ := terminal_slots hu hne
  have hv : cuts 1 u 0 = 0 := by omega
  refine ⟨u,rfl,hl,hne,hu,?_,⟨by omega,?_⟩,by omega,h2,hH.symm.trans h3⟩
  · intro a ha
    specialize hc a (by omega)
    simpa [List.count_append,show K-1 ≠ a by omega] using hc
  · intro i hi
    rwa [show i=0 by omega]

def Refinement (u : Word) : Prop :=
  ∀ j < 3, First 3 u j → 2*u.length ≤ 3*cuts 3 u (j+1)+2*(j+1)

theorem Prefix.order (p : Prefix K h w u) (hh : 0 < h)
    (small : h < 4 ∨ (h < 2*K ∧ Refinement u)) :
    First 3 u 3 ∧ cuts 3 u 3 = h := by
  have hs := p.hare
  have hl := p.size
  have hz (j : Nat) (hj : j < 3) (ho : First 3 u j) : False := by
    have hp := ho.1
    rcases small with he | ⟨he,hr⟩
    · rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> omega
    specialize hr j hj ho
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> norm_num only at hr <;> omega
  have h0 : cuts 3 u 0 = 0 := by
    by_contra h'
    exact hz 0 (by decide) ⟨by omega,by intro i hi; omega⟩
  have h1 : cuts 3 u 1 = 0 := by
    by_contra h'
    exact hz 1 (by decide) ⟨by omega,by intro i hi; rwa [show i=0 by omega]⟩
  have h2 : cuts 3 u 2 = 0 := by
    by_contra h'
    apply hz 2 (by decide)
    refine ⟨by omega,?_⟩
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> assumption
  refine ⟨⟨by omega,?_⟩,by omega⟩
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> assumption

end WordUpper
#print axioms WordUpper.prefix_exists
#print axioms WordUpper.Prefix.order
