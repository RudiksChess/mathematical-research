import Assembly
import Series
import Leading

namespace Threshold
open Joint Fertility List Mode

theorem runT (n a : Nat) (hn : 0 < n) : Tight (replicate n a) (n+1) := by
  refine ⟨nonempty_run hn,fun s => (rules s (k:=2) (by decide)).pure a n,?_⟩
  intro s
  have pure := (rules s (k:=2) (by decide)).pure
  have cuts_run (i j : Nat) :
      cuts (score s) (score s) (replicate i a) (replicate j a) = j+1 := by
    induction j generalizing i with
    | zero => simp [cuts,pure,empty]
    | succ j ih =>
      rw [replicate_succ,cuts,← replicate_succ,← replicate_succ',ih,pure,pure]
      omega
  exact cuts_run 0 n

theorem joinT (l r : Word) (a b f g : Nat) (tl : Tight l f) (tr : Tight r g)
    (ha : a ∈ l) (hr : Below r a) (hl : Below l b) :
    Tight (l ++ r ++ [b]) (f+g) := by
  obtain ⟨p,z,e⟩ := (eq_nil_or_concat l).resolve_left tl.ne
  rw [concat_eq_append] at e
  subst l
  have haz : a ≤ z := by
    obtain ⟨i,hi⟩ := positive.mp (show 0 < score hare (p++[z]) by rw [tl.one]; decide)
    obtain ⟨_,_,u,v,_,ep,_,_,hu,hv⟩ := invert hi
    simp only [leftBound] at hu
    simp only [rightBound] at hv
    rw [ep] at ha
    rcases mem_append.mp ha with h | h
    · rcases mem_append.mp h with h | h
      · exact Nat.le_of_lt (hu a h)
      · exact Nat.le_of_lt_succ (hv a h)
    · exact Nat.le_of_eq (mem_singleton.mp h)
  have hza : Below r z := below_mono hr haz
  have hrb : Below r b := below_mono hr (Nat.le_of_lt (hl a ha))
  have conv_join (s : Mode) := wallFresh (Wall.low s p hza) tl.ne tr.ne hl hrb
  refine ⟨by simp,?_,?_⟩
  · intro s
    have h := conv_join s 0
    change score s (p ++ [z] ++ r ++ [b]) = score s (p ++ [z]) * score s r at h
    simpa only [tl.one,tr.one,Nat.mul_one] using h
  · intro s
    have h := conv_join s 1
    change D (score s) (p ++ [z] ++ r ++ [b]) =
      score s (p ++ [z]) * D (score s) r + D (score s) (p ++ [z]) * score s r at h
    rw [tl.one,tr.one,tl.two,tr.two,Nat.mul_one,Nat.one_mul,Nat.add_comm] at h
    exact h

namespace RowAux

theorem wallBinary {s : Mode} {a b : Word} (p : Wall s a b) (na : a ≠ []) (nb : b ≠ []) :
    D (score s) (a ++ b) = score s a * score s b :=
  wallSum p na nb 0

def marked (bs : List Word) (v : Nat) :=
  (bs.map (fun w => w ++ [v])).flatten

theorem markedBound {bs : List Word} {v : Nat} (hb : Below bs.flatten v) :
    Below (marked bs v) (v+1) := by
  induction bs with
  | nil => simp [marked,Below]
  | cons w ws ih =>
    rw [flatten_cons] at hb
    obtain ⟨hw,hs⟩ := below_append.mp hb
    exact below_append.mpr ⟨below_append.mpr ⟨below_mono hw (by omega),by simp [Below]⟩,
      ih hs⟩


theorem innerBound {P R X : Word} {u v : Nat} (p : Below P u) (r : Below R u)
    (x : Below X u) (e : u < v) : Below (inner P R X u) v := by
  have low : Below [u] v := by simp [Below,e]
  exact below_append.mpr ⟨below_append.mpr ⟨below_append.mpr
    ⟨below_mono (below_append.mpr ⟨p,r⟩) (Nat.le_of_lt e),low⟩,
     below_mono x (Nat.le_of_lt e)⟩,low⟩


/-- The first marked block has the desired initial hare factor
    and carries all of the variable tortoise count. -/
theorem innerScores {P R X : Word} {u v f g a0 : Nat}
    (tp : Tight P f) (tr : Tight R g) (tx : Tight X a0)
    (h : ∃ a ∈ P, Below R a) (p : Below P u) (x : Below X u) (e : u < v) :
    Below (inner P R X u) v ∧ H (inner P R X u ++ [v]) = a0 ∧
      T (inner P R X u ++ [v]) = f+g+a0 := by
  obtain ⟨a,ha,ra⟩ := h
  have r := below_mono ra (Nat.le_of_lt (p a ha))
  have tb := joinT _ _ _ _ _ _ tp tr ha ra p
  have bound := innerBound p r x e
  refine ⟨bound,?_,?_⟩
  · have sep : Wall hare (P ++ R ++ [u]) (X ++ [u]) := by
      simpa only [append_nil] using hsep (P++R) x tx.ne
        (show Below [] (u+1) by simp [Below])
    rw [show H (inner P R X u ++ [v]) = D H (inner P R X u) from binary hare _ _ bound]
    unfold inner
    rw [append_assoc (P ++ R ++ [u]) X [u],wallBinary sep tb.ne (by simp),
        tb.one, Nat.one_mul]
    exact (binary hare _ _ x).trans (tx.two hare)
  · have conv := tgap (below_mono (below_append.mpr ⟨p,r⟩) (Nat.le_succ _)) x 1
    change D (score tortoise) (inner P R X u) =
      score tortoise (P ++ R ++ [u]) * D (score tortoise) X +
      D (score tortoise) (P ++ R ++ [u]) * score tortoise X at conv
    rw [tb.one, tx.one, tb.two, tx.two, Nat.mul_one, Nat.one_mul, Nat.add_comm] at conv
    exact (binary tortoise _ _ bound).trans conv

/-- Marked tortoise blocks contribute their individual counts, which are one. -/
theorem tortChain {A Z : Word} {bs : List Word} {tail : List Nat} {c v : Nat}
    (ba : Below A (v+1)) (bz : Below Z v) (tz : Tight Z c)
    (al : Aligned bs tail) (bb : Below bs.flatten v) :
    D T (A ++ [v] ++ marked bs v ++ Z) = T (A ++ [v]) := by
  induction al generalizing A with
  | nil =>
    change D T (A ++ [v] ++ [] ++ Z) = _
    rw [append_nil,wallBinary (Wall.low tortoise _ bz) (by simp) tz.ne,tz.one,Nat.mul_one]
  | @cons w a ws as tw al ih =>
    rw [flatten_cons] at bb
    obtain ⟨bw,bws⟩ := below_append.mp bb
    have b' : Below (A ++ [v] ++ w) (v+1) := below_append.mpr
      ⟨below_append.mpr ⟨ba,by simp [Below]⟩,below_mono bw (Nat.le_succ _)⟩
    have gap := tgap ba bw 0
    change score tortoise (A ++ [v] ++ w ++ [v]) =
      score tortoise (A ++ [v]) * score tortoise w at gap
    rw [tw.one,Nat.mul_one] at gap
    change D T (A ++ [v] ++ ((w ++ [v]) ++ marked ws v) ++ Z) = _
    rw [← append_assoc (A ++ [v]) (w ++ [v]), ← append_assoc (A ++ [v]) w,
      ih b' bws]
    exact gap

theorem leadZero {w : Word} {p : Nat} (e : H w = p) (h : 0 < p) :
    Lead (C H w) 0 p := ⟨fun _ g => by omega,e,h⟩

theorem tightPos {w : Word} {a : Nat} (h : Tight w a) : 0 < a := by
  have ht := incC hare w (i:=0) (j:=1) (by omega)
  change score hare w ≤ D (score hare) w at ht
  rw [h.one,h.two] at ht
  exact ht

/-- Every hare cut must respect each marked boundary. The leading
    coefficient therefore multiplies through all the factors. -/
theorem hareChain {A Z : Word} {bs : List Word} {tail : List Nat} {c v p : Nat}
    (bz : Below Z v) (tz : Tight Z c) (al : Aligned bs tail) (bb : Below bs.flatten v)
    (hp : H (A ++ [v]) = p) (pos : 0 < p) :
    Lead (C H (A ++ [v] ++ marked bs v ++ Z)) (tail.length+1) (p * tail.prod) := by
  induction al generalizing A p with
  | nil =>
    have h := wallLead (Wall.low hare A bz) (by simp) tz.ne
      (leadZero hp pos) (leadZero (tz.one hare) (by decide))
    change Lead (C H (A ++ [v] ++ [] ++ Z)) 1 (p*1)
    rw [append_nil]
    exact h
  | @cons w a ws as tw al ih =>
    rw [flatten_cons] at bb
    obtain ⟨bw,bws⟩ := below_append.mp bb
    have b' : Below (marked ws v ++ Z) (v+1) :=
      below_append.mpr ⟨markedBound bws,below_mono bz (Nat.le_succ _)⟩
    have hw : H (w ++ [v]) = a := (binary hare _ _ bw).trans (tw.two hare)
    have h := ih bws hw (tightPos tw)
    rw [append_assoc (w ++ [v])] at h
    have lead := wallLead (hsep A bw tw.ne b') (by simp) (by simp)
      (leadZero hp pos) h
    change Lead (C H (A ++ [v] ++ ((w ++ [v]) ++ marked ws v) ++ Z))
      ((as.length+1)+1) (p*(a*as.prod))
    rw [append_assoc (A ++ [v]),append_assoc (w ++ [v])]
    simpa only [Nat.zero_add] using lead

end RowAux

open RowAux

/-- The simultaneous score formula for k−1 marked blocks. -/
theorem identity (P R X Z : Word) (bs : List Word) (tail : List Nat)
    (f g a0 c u v m k : Nat) (tp : Tight P f) (tr : Tight R g)
    (tx : Tight X a0) (tz : Tight Z c) (al : Aligned bs tail)
    (dom : ∃ a ∈ P, Below R a) (bp : Below P u) (bx : Below X u)
    (uv : u < v) (bb : Below bs.flatten v) (bz : Below Z v) (vm : v < m)
    (hk : k = tail.length+1) :
    let W := targetW (inner P R X u) bs Z v m k
    score hare W = a0 * tail.prod ∧ score tortoise W = f + g + a0 := by
  obtain ⟨bound,ha,ta⟩ := innerScores tp tr tx dom bp bx uv
  have big : Below (inner P R X u ++ [v] ++ marked bs v ++ Z) m :=
    below_append.mpr ⟨below_append.mpr
       ⟨below_append.mpr ⟨below_mono bound (by omega),by simp [Below,vm]⟩,
        below_mono (markedBound bb) (by omega)⟩,below_mono bz (by omega)⟩
  subst k
  constructor
  · exact (hare_root (tail.length+1) big).trans
      (hareChain bz tz al bb ha (tightPos tx)).2.1
  · exact (tortoise_root tail.length big).trans
      ((tortChain (below_mono bound (Nat.le_succ v)) bz tz al bb).trans ta)

/-- Every row indexed by a product of k factors at least two is cofinite
    in the joint k-uniform spectrum for k ≥ 3. -/
theorem cofinite_unconditional (a0 k : Nat) (tail : List Nat)
    (ha0 : 2 ≤ a0) (ht : ∀ a ∈ tail, 2 ≤ a)
    (hk : k = tail.length+1) (hk3 : 3 ≤ k) :
    ∃ N, ∀ t ≥ N, ∃ w : Word, w ≠ [] ∧ Uniform k w ∧
      score hare w = a0 * tail.prod ∧ score tortoise w = t :=
  cofinite runT joinT identity a0 k tail ha0 ht hk hk3

end Threshold
