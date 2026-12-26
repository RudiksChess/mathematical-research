import WordSpectrum

/-! Executable building blocks for the lower construction.
A packed word uses every letter below its alphabet size once to three times. -/
namespace WordLower
open GapSearch

def Fits (w : Word) (n : ℕ) : Prop :=
  ∀ x, if x < n then 1 ≤ w.count x ∧ w.count x ≤ 3 else w.count x = 0

structure Packed where
  w : Word
  n : ℕ
  pos : 0 < n
  count : Fits w n

theorem Fits.out {w : Word} {n x : ℕ} (h : Fits w n) (hx : n ≤ x) : w.count x = 0 := by
  simpa only [if_neg (Nat.not_lt.mpr hx)] using h x

theorem Fits.inside {w : Word} {n x : ℕ} (h : Fits w n) (hx : x < n) :
    1 ≤ w.count x ∧ w.count x ≤ 3 := by simpa only [if_pos hx] using h x

theorem Fits.transfer {w v : Word} {n : ℕ} (h : Fits w n)
    (hc : ∀ x, w.count x = v.count x) : Fits v n := by
  intro x
  rw [← hc x]
  exact h x

theorem shift_count (w : Word) (d x : ℕ) :
    (w.map (· + d)).count x = if x < d then 0 else w.count (x-d) := by
  split
  · apply List.count_eq_zero.mpr
    intro hx
    obtain ⟨a,_,e⟩ := List.mem_map.mp hx
    omega
  · have hh := List.count_map_of_injective w (· + d)
      (fun _ _ e => Nat.add_right_cancel e) (x-d)
    rwa [Nat.sub_add_cancel (by omega : d ≤ x)] at hh

def juxtapose (a b : Packed) : Packed where
  w := a.w.map (· + b.n) ++ b.w
  n := a.n + b.n
  pos := Nat.add_pos_left a.pos _
  count := by
    intro x
    rw [List.count_append,shift_count]
    by_cases h : x < b.n
    · rw [if_pos h,if_pos (by omega : x < a.n+b.n),zero_add]
      exact b.count.inside h
    · rw [if_neg h,b.count.out (by omega),add_zero]
      split
      · exact a.count.inside (by omega)
      · exact a.count.out (by omega)

theorem one : 1 ≤ (1 : ℕ) ∧ 1 ≤ 3 := by decide
theorem two : 1 ≤ (2 : ℕ) ∧ 2 ≤ 3 := by decide

def run (a : Packed) (d : ℕ) (hd : 1 ≤ d ∧ d ≤ 3) : Packed where
  w := a.w ++ List.replicate d a.n
  n := a.n+1
  pos := Nat.succ_pos _
  count := by
    intro x
    simp only [List.count_append,List.count_replicate,beq_iff_eq]
    by_cases h : a.n = x
    · subst x
      rw [if_pos rfl,a.count.out le_rfl,zero_add,if_pos (Nat.lt_succ_self _)]
      exact hd
    · rw [if_neg h,add_zero]
      split
      · exact a.count.inside (by omega)
      · exact a.count.out (by omega)

def join (a b : Packed) (d : ℕ) (hd : 1 ≤ d ∧ d ≤ 3) := run (juxtapose a b) d hd
def lift (a : Packed) := run a 1 one

def wrap (a : Packed) : Packed where
  w := [a.n] ++ a.w ++ [a.n]
  n := a.n+1
  pos := Nat.succ_pos _
  count := by
    apply (run a 2 two).count.transfer
    intro x
    change (a.w ++ [a.n,a.n]).count x = _
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega

def leaf (double : Bool) : Packed where
  w := if double then [0,0] else [0]
  n := 1
  pos := by decide
  count := by
    intro x
    cases x <;> cases double <;> simp

/-- A positive length gives the unit word of that length. -/
def unit : ℕ → Packed
  | 0 | 1 => leaf false
  | 2 => leaf true
  | n+3 => join (unit (n+1)) (leaf false) 1 one

theorem unit_size (m : ℕ) (hm : 0 < m) : (unit m).n ≤ m := by
  match m with
  | 0 => contradiction
  | 1 | 2 => decide
  | n+3 =>
    change (unit (n+1)).n + 1 + 1 ≤ _
    have := unit_size (n+1) (by omega)
    omega

def raw (B : Packed) (i : ℕ) : Packed :=
  let u := unit (2*i+1)
  let x := B.n+1+u.n
  { w := u.w.map (· + (B.n+1)) ++ [B.n,x] ++ B.w ++ [x,x]
    n := x+1
    pos := Nat.succ_pos _
    count := by
      let a := juxtapose u (lift B)
      have e : a.n = x := Nat.add_comm _ _
      apply Fits.transfer (w := a.w ++ [x,x,x])
      · rw [← e]
        exact (run a 3 (by decide)).count
      · intro y
        change (u.w.map (· + (B.n+1)) ++ (B.w ++ [B.n]) ++ [x,x,x]).count y = _
        simp only [List.count_append,List.count_cons,List.count_nil]
        omega }

def modified (B : Packed) (i j : ℕ) := wrap (join (raw B i) (unit (2*j+1)) 1 one)

def passive (p : ℕ) := wrap (unit (p-1))

end WordLower
#print axioms WordLower.raw
