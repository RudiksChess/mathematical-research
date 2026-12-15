import Joint

namespace Threshold
open Joint Fertility List Mode

/-- Match the prescribed factors in order to individual tight blocks. -/
inductive Aligned : List Word → List Nat → Prop where
  | nil : Aligned [] []
  | cons {w : Word} {a : Nat} {ws : List Word} {as : List Nat} :
      Tight w a → Aligned ws as → Aligned (w :: ws) (a :: as)

theorem Aligned.append {ws vs : List Word} {as bs : List Nat}
    (h : Aligned ws as) (g : Aligned vs bs) : Aligned (ws ++ vs) (as ++ bs) := by
  induction h with
  | nil => exact g
  | cons hw _ ih => exact .cons hw ih

namespace HighPrep

/-- The doubled maximum only occurs for a factor of three. -/
def weight (a : Nat) (pick : Bool) : Nat :=
  if pick then if a = 3 then 2 else 1 else 0

def Feasible (as : List Nat) (t : Nat) : Prop :=
  t ≤ as.length + count 3 as ∧ ((∀ a ∈ as, a = 3) → t % 2 = 0)

theorem step {a t : Nat} {as : List Nat} (ok : Feasible (a :: as) t) :
    ∃ (p : Bool) (r : Nat), Feasible as r ∧ t = r + weight a p := by
  obtain ⟨cap, parity⟩ := ok
  simp only [length_cons,count_cons,beq_iff_eq] at cap
  by_cases h0 : t = 0
  · exact ⟨false,0,⟨Nat.zero_le _,fun _ => rfl⟩,by simp [weight,h0]⟩
  by_cases ha : a = 3
  · subst a
    simp only [↓reduceIte] at cap
    by_cases h1 : t = 1
    · refine ⟨false,1,⟨?_,?_⟩,by simp [weight,h1]⟩
      · cases as with
        | nil =>
          have := parity (by simp)
          omega
        | cons => simp; omega
      · intro h
        have := parity (forall_mem_cons.mpr ⟨rfl,h⟩)
        omega
    · refine ⟨true,t-2,⟨by omega,?_⟩,by simp [weight]; omega⟩
      intro h
      have := parity (forall_mem_cons.mpr ⟨rfl,h⟩)
      omega
  · simp only [ha,↓reduceIte] at cap
    by_cases hall : ∀ x ∈ as, x = 3
    · have e : count 3 as = as.length :=
        count_eq_length.mpr (fun x hx => (hall x hx).symm)
      by_cases ev : t % 2 = 0
      · exact ⟨false,t,⟨by omega,fun _ => ev⟩,by simp [weight]⟩
      · exact ⟨true,t-1,⟨by omega,by omega⟩,by simp [weight,ha]; omega⟩
    · exact ⟨true,t-1,⟨by omega,fun h => False.elim (hall h)⟩,by simp [weight,ha]; omega⟩

/-- Fix the low portion first. Its multiset does not depend on the later high letter. -/
theorem slot (lo a : Nat) (ha : 2 ≤ a) (p : Bool) :
    ∃ (hi : Nat) (L : Word), lo ≤ hi ∧ Pack L lo hi ∧
      ∀ u ≥ hi, ∃ w : Word, Tight w a ∧ Below w (u+1) ∧
        ∀ x, count x w = count x L + (if x = u then weight a p else 0) := by
  cases p with
  | false =>
    obtain ⟨w,hi,hw,hb,hl,hc⟩ := block lo ha
    have pk : Pack w lo hi := ⟨hl,hb,hc⟩
    refine ⟨hi,w,Nat.le_of_lt (pk.order hw.ne),pk,?_⟩
    intro u hu
    exact ⟨w,hw,below_mono hb (by omega),by simp [weight]⟩
  | true =>
    have empty : Pack [] lo lo :=
      ⟨by simp [From],by simp [Below],by simp [Bounded]⟩
    match a with
    | 0 | 1 => omega
    | 2 =>
      refine ⟨lo,[],Nat.le_refl _,empty,?_⟩
      intro u _
      refine ⟨[u],single u,by simp [Below],?_⟩
      intro x
      by_cases h : x = u
      · subst x; simp [weight]
      · simp [h,Ne.symm h]
    | 3 =>
      refine ⟨lo,[],Nat.le_refl _,empty,?_⟩
      intro u _
      refine ⟨[u,u],double u,by simp [Below],?_⟩
      intro x
      by_cases h : x = u
      · subst x; simp [weight]
      · simp [h,Ne.symm h]
    | n+4 =>
      obtain ⟨w,y,hw,hb,hl,hc⟩ := block (f:=n+2) lo (by omega)
      have pk : Pack w lo y := ⟨hl,hb,hc⟩
      have hy := pk.order hw.ne
      have yl : From (y::w) lo := by
        intro x hx
        rcases mem_cons.mp hx with rfl | hx
        · omega
        · exact hl _ hx
      have yb : Below (y::w) (y+1) := by
        intro x hx
        rcases mem_cons.mp hx with rfl | hx
        · omega
        · exact Nat.lt_succ_of_lt (hb _ hx)
      have yc := (add_fresh (x:=y) hc (by decide) (fun h => Nat.lt_irrefl _ (hb y h))).1
      refine ⟨y+1,y::w,by omega,⟨yl,yb,yc⟩,?_⟩
      intro u hu
      refine ⟨(y::w) ++ [u],grow hw hb hu,below_append.mpr
          ⟨below_mono yb (by omega),by simp [Below]⟩,?_⟩
      intro x
      rw [count_append]
      by_cases h : x = u
      · subst x; simp [weight]
      · simp [h,Ne.symm h]

theorem normalTail (as : List Nat) (t : Nat) (ha : ∀ a ∈ as, 2 ≤ a) (ok : Feasible as t) :
    ∃ (b : Nat) (L : Word), Pack L 0 b ∧
      ∀ u ≥ b, ∃ ws : List Word, Aligned ws as ∧ Below ws.flatten (u+1) ∧
        ∀ x, count x ws.flatten = count x L + (if x = u then t else 0) := by
  induction as generalizing t with
  | nil =>
    have ht : t = 0 := by simpa using ok.1
    refine ⟨0,[],⟨by simp [From],by simp [Below],by simp [Bounded]⟩,?_⟩
    intro u _
    exact ⟨[],.nil,by simp [Below],by simp [ht]⟩
  | cons a as ih =>
    obtain ⟨h0,hrest⟩ := forall_mem_cons.mp ha
    obtain ⟨p,r,ok',ht⟩ := step ok
    obtain ⟨b,L,pk,ih'⟩ := ih r hrest ok'
    obtain ⟨hi,J,hb,pj,g⟩ := slot b a h0 p
    refine ⟨hi,L ++ J,pk.cat pj (Nat.zero_le _) hb,?_⟩
    intro u hu
    obtain ⟨w,hw,bw,cw⟩ := g u hu
    obtain ⟨ws,hws,bws,cws⟩ := ih' u (by omega)
    refine ⟨w::ws,.cons hw hws,by rw [flatten_cons]; exact below_append.mpr ⟨bw,bws⟩,?_⟩
    intro x
    rw [flatten_cons,count_append,count_append,cw,cws]
    split <;> omega

/-- Repeated two-letter blocks, kept separate to retain their individual factors. -/
theorem pairs (n y : Nat) :
    ∃ ws : List Word, Aligned ws (replicate n 3) ∧ Below ws.flatten (y+1) ∧
      ∀ x, count x ws.flatten = if x = y then n+n else 0 := by
  induction n with
  | zero => exact ⟨[],.nil,by simp [Below],by simp⟩
  | succ n ih =>
    obtain ⟨ws,hw,hb,hc⟩ := ih
    rw [replicate_succ]
    refine ⟨[y,y]::ws,.cons (double y) hw,?_,?_⟩
    · rw [flatten_cons]
      exact below_append.mpr ⟨by simp [Below],hb⟩
    · intro x
      rw [flatten_cons,count_append,hc]
      by_cases h : x = y
      · subst x; simp; omega
      · simp [h,Ne.symm h]

theorem repBelow {y b : Nat} (n : Nat) (h : y < b) : Below (replicate n y) b := by
  intro x hx
  exact (mem_replicate.mp hx).2.symm ▸ h

theorem repMem {n y : Nat} (h : 0 < n) : y ∈ replicate n y :=
  mem_replicate.mpr ⟨Nat.ne_of_gt h,rfl⟩

end HighPrep
open HighPrep

/-- Put two letters within one copy of completion. The whole low multiset
is fixed before the lower cutoff on the two high letters is supplied. -/
theorem prep
    (runT : ∀ (n a : Nat), 0 < n → Tight (replicate n a) (n+1))
    (joinT : ∀ (l r : Word) (a b f g : Nat), Tight l f → Tight r g →
      a ∈ l → Below r a → Below l b → Tight (l ++ r ++ [b]) (f+g))
    (a0 k : Nat) (tail : List Nat) (ha0 : 2 ≤ a0) (ht : ∀ a ∈ tail, 2 ≤ a)
    (hk : k = tail.length+1) (hk3 : 3 ≤ k) :
    ∃ b f : Nat, ∃ L : Word, Below L b ∧ Bounded k L ∧
      ∀ z ≥ b, ∃ h1 h2 u : Nat, ∃ P X : Word, ∃ blocks : List Word,
        z ≤ h2 ∧ h2 < h1 ∧ h1 ≤ u ∧ Tight P f ∧ (∃ a ∈ P, h2 ≤ a) ∧
        Below P u ∧ Tight X a0 ∧ Below X u ∧ Aligned blocks tail ∧
        Below blocks.flatten (u+1) ∧
        ∀ x, count x (P ++ X ++ [u,u] ++ blocks.flatten) =
          count x L + (if x = h1 ∨ x = h2 then k-1 else 0) +
          (if h1 < u ∧ x = u then k else 0) := by
  by_cases ok : Feasible tail (k-3)
  · obtain ⟨b,L,pk,make⟩ := normalTail tail (k-3) ht ok
    obtain ⟨X,d,tx,bx,lx,cx⟩ := block b ha0
    have px : Pack X b d := ⟨lx,bx,cx⟩
    have bd := px.order tx.ne
    have pl := pk.cat px (by omega) (by omega)
    refine ⟨d,k,L ++ X,pl.high,fun x => Nat.le_trans (pl.bound x) (by omega),?_⟩
    intro z hz
    obtain ⟨ws,hw,bw,cw⟩ := make (z+1) (by omega)
    have tp : Tight (replicate (k-1) z) k := by
      have := runT (k-1) z (by omega)
      rwa [show k-1+1 = k by omega] at this
    refine ⟨z+1,z,z+1,replicate (k-1) z,X,ws,by omega,by omega,by omega,tp,
      ⟨z,repMem (by omega),by omega⟩,repBelow _ (by omega),tx,below_mono bx (by omega),hw,bw,?_⟩
    intro x
    simp only [count_append,cw,count_replicate,count_cons,count_nil,beq_iff_eq]
    by_cases h1 : x = z+1
    · subst x; simp; omega
    by_cases h2 : x = z
    · subst x; simp; omega
    · simp [h1,h2,Ne.symm h1,Ne.symm h2]; omega
  · have hall : ∀ a ∈ tail, a = 3 := by
      apply Classical.byContradiction
      intro h
      exact ok ⟨by omega,fun e => False.elim (h e)⟩
    have odd : (k-3) % 2 ≠ 0 := fun h => ok ⟨by omega,fun _ => h⟩
    let j := (k-2)/2
    have hj : j+j = k-2 := by unfold j; omega
    obtain ⟨X,d,tx,bx,_,cx⟩ := block 0 ha0
    let L : Word := X ++ [d,d] ++ replicate k (d+1)
    have bl : Below L (d+2) :=
      below_append.mpr ⟨below_append.mpr ⟨below_mono bx (by omega),by simp [Below]⟩,
        repBelow _ (by omega)⟩
    have cl : Bounded k L := by
      intro x
      simp only [L,count_append,count_replicate,count_cons,count_nil,beq_iff_eq]
      have hx : d ≤ x → count x X = 0 := fun h =>
        count_eq_zero_of_not_mem (fun e => Nat.not_lt_of_ge h (bx x e))
      have := cx x
      repeat' first | split
      all_goals omega
    refine ⟨d+2,(k-1+1)+(k+1),L,bl,cl,?_⟩
    intro z hz
    obtain ⟨us,tu,bu,cu⟩ := pairs j (z+2)
    obtain ⟨qs,tq,bq,cq⟩ := pairs j (z+1)
    have tw : Aligned ([d,d] :: (us ++ qs)) tail := by
      have eq : tail = 3 :: (replicate j 3 ++ replicate j 3) := by
        rw [replicate_append_replicate,← replicate_succ]
        exact eq_replicate_iff.mpr ⟨by omega,hall⟩
      rw [eq]
      exact .cons (double d) (tu.append tq)
    have bw : Below ([d,d] :: (us ++ qs)).flatten (z+2+1) := by
      rw [flatten_cons,flatten_append]
      exact below_append.mpr ⟨by simp [Below]; omega,
        below_append.mpr ⟨bu,below_mono bq (by omega)⟩⟩
    have tp := joinT _ _ z (z+1) _ _ (runT (k-1) z (by omega))
      (runT k (d+1) (by omega)) (repMem (by omega)) (repBelow _ (by omega))
      (repBelow _ (by omega))
    refine ⟨z+1,z,z+2,_,X,_,by omega,by omega,by omega,tp,
      ⟨z+1,by simp,by omega⟩,?_,tx,below_mono bx (by omega),tw,bw,?_⟩
    · exact below_append.mpr ⟨below_append.mpr ⟨repBelow _ (by omega),repBelow _ (by omega)⟩,
        by simp [Below]⟩
    · intro x
      simp only [L,flatten_cons,flatten_append,count_append,count_replicate,
        count_cons,count_nil,beq_iff_eq,cu,cq]
      by_cases h1 : x = z+1
      · subst x; simp; omega
      by_cases h2 : x = z
      · subst x; simp; omega
      by_cases h3 : x = z+2
      · subst x; simp; omega
      · simp [h1,h2,h3,Ne.symm h1,Ne.symm h2,Ne.symm h3]; omega

end Threshold
