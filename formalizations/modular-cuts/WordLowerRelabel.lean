import WordLowerBlocks
import Mathlib.Data.Finset.Sort

/-! Order-preserving renaming preserves the input fibres and every coefficient.
In particular a retained witness may be compressed to a dense alphabet. -/
namespace WordLower
open GapSearch WordFibres

variable {f : ℕ → ℕ}

theorem feed_map (hf : StrictMono f) (m a : ℕ) (s : Word) :
    feed m (f a) (s.map f) = ((feed m a s).1.map f, (feed m a s).2.map f) := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    have e : ((bs.take (m-1)).map f).all (· == f a) =
        (bs.take (m-1)).all (· == a) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true,List.mem_map,beq_iff_eq]
      constructor
      · exact fun h x hx => hf.injective (h _ ⟨x,hx,rfl⟩)
      · rintro h _ ⟨x,hx,rfl⟩; exact congrArg f (h _ hx)
    simp only [List.map_cons,feed,hf.lt_iff_lt,hf.injective.eq_iff,e,← List.map_take,
      List.length_map,ih]
    split <;> rfl

theorem drain_map (hf : StrictMono f) (m : ℕ) (s w : Word) :
    drain m (s.map f) (w.map f) = (drain m s w).map f := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,drain,feed_map hf,drain]
    exact (congrArg ((feed m a s).1.map f ++ ·) (ih _)).trans List.map_append.symm

theorem fertility_map (hf : StrictMono f) (m : ℕ) (w : Word) :
    fertility m (w.map f) = fertility m w := by
  let g := Function.invFun f
  have hi : ∀ xs : Word, (xs.map f).map g = xs := by
    intro xs
    rw [List.map_map]
    have he : g ∘ f = id := funext (Function.leftInverse_invFun hf.injective)
    rw [he,List.map_id]
  let emb : Word ↪ Word := ⟨List.map f,fun x y e => by
    rw [← hi x,← hi y,e]⟩
  have eq : fibre m (w.map f) = (fibre m w).map emb := by
    ext y
    rw [mem_fibre,Finset.mem_map]
    constructor
    · intro h
      have hy : (y.map g).map f = y := by
        rw [List.map_map]
        refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
        intro a ha
        have h' := (conserves m y).mem_iff.mpr ha
        rw [h] at h'
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp h'
        exact congrArg f (Function.leftInverse_invFun hf.injective b)
      refine ⟨y.map g, mem_fibre.mpr ?_, hy⟩
      apply emb.injective
      change (drain m [] (y.map g)).map f = _
      rw [← drain_map hf,hy]
      exact h
    · rintro ⟨x,hx,rfl⟩
      change drain m ([].map f) (x.map f) = _
      rw [drain_map hf,mem_fibre.mp hx]
  rw [← card_fibre,← card_fibre,eq,Finset.card_map]

theorem cuts_map (hf : StrictMono f) (m : ℕ) (w : Word) (j : ℕ) :
    cuts m (w.map f) j = cuts m w j := by
  induction j generalizing w with
  | zero => exact fertility_map hf m w
  | succ j ih =>
    simp only [cuts,List.length_map,← List.map_take,← List.map_drop,fertility_map hf,ih]

end WordLower
#print axioms WordLower.cuts_map
