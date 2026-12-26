import WordLowerReduced

/-! Endpoint records of the raw block. The coefficient identities at
capacity two are isolated from the two complete endpoint polynomials. -/
namespace WordLower
open GapSearch GapBudget WordTortoise WordUpper WordOrders
namespace Raw
def root (B : Packed) (i : ℕ) := B.n+1+(unit (2*i+1)).n
def stem (B : Packed) (i : ℕ) :=
  (unit (2*i+1)).w.map (· + (B.n+1)) ++ [B.n]
def tail (B : Packed) := B.w++[B.n,B.n]
variable (B : Packed) (i : ℕ)

theorem form : (raw B i).w =
    stem B i ++ [root B i] ++ (B.w ++ [root B i,root B i]) := by
  simp [raw,stem,root]

theorem size : (raw B i).w.length = B.w.length + (2*i+5) := by
  have he := (unit_record (m:=1) (by decide) (2*i+1) (by omega)).1
  simp only [form,stem,List.length_append,List.length_cons,List.length_nil,List.length_map,he]
  omega

theorem gap_below : Below (root B i) B.w := by
  intro x hx
  have := B.lt _ hx
  unfold root
  omega

theorem stem_below : Below (root B i) (stem B i) := by
  intro x hx
  unfold root
  rcases List.mem_append.mp hx with h|h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have := (unit (2*i+1)).lt v hv
    omega
  · rw [List.mem_singleton] at h
    omega

theorem stem_record {m : ℕ} (hm : m=1 ∨ m=2 ∨ m=3) :
    cuts m (stem B i ++ [root B i]) = boost^[2*i+2] delta := by
  let u := unit (2*i+1)
  let f := fun x : ℕ => x + (B.n+1)
  have hf : StrictMono f := fun _ _ h => Nat.add_lt_add_right h _
  have hc : cuts m (u.w.map f) = boost^[2*i] delta :=
    (funext (cuts_map hf m u.w)).trans (unit_record hm (2*i+1) (by omega)).2
  obtain ⟨p,x,he⟩ := WordForced.snoc u.ne
  have hl : Below (f x) [B.n] := by
    intro y hy
    rw [List.mem_singleton] at hy
    unfold f
    omega
  have hs := stem_below B i
  change Below (root B i) (u.w.map f ++ [B.n]) at hs
  change cuts m (u.w.map f ++ [B.n] ++ [root B i]) = _
  have hv : cuts m [B.n] = delta := by
    funext k
    cases k with
    | zero => exact WordOrders.singleton m _
    | succ k => exact vanishes _ _ _ (by simp) (by simp)
  rw [he,List.map_append,List.map_singleton] at hs hc ⊢
  rw [join_exact hm (by simp) hl hs,hc,hv,conv_delta,Nat.add_comm (2*i) 2,
    Function.iterate_add_apply]
  rfl

private theorem conv_left (f : ℕ → ℕ) (n : ℕ) :
    convolution (boost^[n] delta) f = boost^[n] f := by
  have he : convolution delta f = f := by
    funext k
    rw [convolution,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp [delta]
    · intro j _ hj
      cases j with
      | zero => contradiction
      | succ j => simp [delta]
  have h := boost_convolution delta f n 0
  rwa [he,Function.iterate_zero_apply,eq_comm] at h

theorem tor :
    cuts 1 (raw B i).w = boost^[2*i+5] (cuts 1 B.w) := by
  have hm : ∀ x ∈ stem B i, x ≤ root B i := fun x h => (stem_below B i x h).le
  rw [form,show [root B i,root B i] = List.replicate (1+1) (root B i) by rfl,
    separated_exact hm B.ne (gap_below B i),stem_record B i (by decide),conv_left,
    ← Function.iterate_add_apply,show 1+2+(2*i+2) = 2*i+5 by omega]

theorem tail_map (m : ℕ) : cuts m (B.w++[root B i,root B i]) = cuts m (tail B) := by
  let f (v : ℕ) := if v < B.n then v else v+1+(unit (2*i+1)).n
  have hf : StrictMono f := by intro x y h; unfold f; split_ifs <;> omega
  have hw : B.w.map f = B.w := by
    refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
    intro x hx
    exact if_pos (B.lt _ hx)
  have h : f B.n = root B i := by simp [f,root]
  have e := funext (cuts_map hf m (tail B))
  rwa [tail,List.map_append,hw,List.map_cons,List.map_cons,List.map_nil,h] at e

private theorem prev_boost (f : ℕ → ℕ) (n : ℕ) :
    prev (boost^[n] f) = boost^[n] (prev f) := by
  have h : Function.Commute prev boost := by
    intro g
    funext k
    cases k with
    | zero => rfl
    | succ k => cases k <;> rfl
  exact h.iterate_right n f

theorem hare :
    cuts 3 (raw B i).w = boost^[2*i+2] (prev (cuts 3 (tail B))) := by
  let x := root B i
  have hm : ∀ y ∈ stem B i, y ≤ x := fun y hy => (stem_below B i y hy).le
  have hc : (stem B i ++ [x] ++ (B.w ++ [x,x])).count x ≤ 3 := by
    change (_ ++ [_] ++ (_ ++ [root B i,root B i])).count (root B i) ≤ 3
    simp [x,List.count_append,List.count_eq_zero.mpr (stem_below B i).no,
      List.count_eq_zero.mpr (gap_below B i).no]
  have he : cuts 3 (raw B i).w =
      prev (convolution (cuts 3 (stem B i ++ [x])) (cuts 3 (B.w++[x,x]))) := by
    rw [form]
    funext k
    rw [WordUpper.separated k _ hm B.ne (gap_below B i) (by simp [x]) hc]
    cases k with
    | zero => simp [prev]
    | succ k => rw [prev,convolution,Nat.add_sub_cancel]
  rw [he,stem_record B i (by decide),tail_map B i,conv_left,prev_boost]

theorem aligned (j : ℕ) : Aligned (raw B i).w (raw B j).w := by
  rintro _ (rfl|rfl)
  · rw [tor,tor,size,size,← Function.iterate_add_apply,← Function.iterate_add_apply,
      show B.w.length+(2*j+5)+(2*i+5) = B.w.length+(2*i+5)+(2*j+5) by omega]
  · rw [hare,hare,size,size,← Function.iterate_add_apply,← Function.iterate_add_apply,
      show B.w.length+(2*j+5)+(2*i+2) = B.w.length+(2*i+5)+(2*j+2) by omega]

end Raw

def MiddleRaw : Prop := ∀ {g : Gap} (b : Witness g) (i : ℕ),
  fertility 2 (raw b.B i).w = beta b.B*(2*i+3) ∧
  cuts 2 (raw b.B i).w 1 = beta b.B*(2*i+3)*(i+1) + gamma b.B

theorem raw_block (law : MiddleRaw) {g : Gap} (b : Witness g) (i i' : ℕ) :
    Stage (raw b.B i) (raw b.B i') g.2 0 1 g.1 (beta b.B*(2*i+3)) ∧
    cuts 2 (raw b.B i).w 1 = beta b.B*(2*i+3)*(i+1) + gamma b.B := by
  refine ⟨⟨?_,?_,⟨(law b i).1,by simp⟩,Raw.aligned _ _ _⟩,(law b i).2⟩
  · change Initial (cuts 1 _) _ _
    rw [Raw.tor,boosts_initial]
    exact ⟨b.leading,b.earlier⟩
  · change Initial (cuts 3 _) 1 _
    rw [Raw.hare,boosts_initial]
    refine ⟨b.hare,?_⟩
    intro j hj
    rw [show j=0 by omega,prev]

end WordLower
#print axioms WordLower.Raw.tor
#print axioms WordLower.Raw.hare
#print axioms WordLower.raw_block
