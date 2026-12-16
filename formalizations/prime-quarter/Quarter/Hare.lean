import Quarter.Decomposition
import Quarter.Overlap

/-! Actual positive hare trees with one, two or three maximal child blocks. -/
namespace Quarter.Upper
open Fertility Joint List
noncomputable section
local notation "H" => score Fertility.Mode.hare
variable {a b c w : Word} {x : ℕ}

theorem separate (pa : 0 < H a) (pb : 0 < H b) (hz : H (a++b) = 0) : Separated a b := by
  rintro p u v q rfl rfl nu nv
  by_contra! pos
  have h := overlap pa (Nat.pos_of_ne_zero pos) nu
  have := overlap h pb nv
  simp only [append_assoc] at this hz
  omega

theorem separate3 (pa : 0 < H a) (pb : 0 < H b) (pc : 0 < H c)
    (hz : H (b++c) = 0) (hh : H (a++b++c) = 0) : Separated (a++b) c := by
  rintro p u v q e rfl nu nv
  rcases append_eq_append_iff.mp e with ⟨s,_,eu⟩ | ⟨s,ea,rfl⟩
  · exact separate pb pc hz s _ _ _ eu rfl nu nv
  · subst a
    by_cases ns : s = []
    · subst s
      simpa using separate pb pc hz [] b v q rfl rfl (by simpa using nu) nv
    by_contra! pos
    rw [append_assoc] at pos
    have h := overlap pa (Nat.pos_of_ne_zero pos) ns
    rw [← append_assoc] at h
    have := overlap h pc nv
    simp only [append_assoc] at this hh
    omega

private theorem exists_cut {f g : Score} (p : 0 < cuts f g a w) :
    ∃ u v, w = u ++ v ∧ 0 < f (a++u) ∧ 0 < g v := by
  induction w generalizing a with
  | nil =>
    rw [cuts] at p
    exact ⟨[],[],rfl,by simpa using Nat.pos_of_mul_pos_right p,Nat.pos_of_mul_pos_left p⟩
  | cons y ys ih =>
    rw [cuts] at p
    by_cases e : 0 < f a * g (y::ys)
    · exact ⟨[],_,rfl,by simpa using Nat.pos_of_mul_pos_right e,Nat.pos_of_mul_pos_left e⟩
    obtain ⟨u,v,he,pu,pv⟩ := ih (a:=a++[y]) (by omega)
    exact ⟨y::u,v,by simp [he],by simpa using pu,pv⟩

private theorem cut_le (a b : Word) : H a * H b ≤ D H (a++b) := by
  suffices h : ∀ l u : Word, H (l++u)*H b ≤ cuts H H l (u ++ b) from h [] a
  intro l u
  induction u generalizing l with
  | nil => cases b <;> simp [cuts]
  | cons x xs ih =>
    rw [cons_append,cuts]
    exact le_trans (by simpa using ih (l++[x])) (Nat.le_add_left _ _)

private theorem pair (h : 0 < D H w) :
    ∃ a b, w = a ++ b ∧ 0 < H a ∧ 0 < H b := by
  simpa using (exists_cut h)

private theorem triple (h : 0 < G w 2) (h0 : D H w = 0) :
    ∃ a b c, w = a ++ b ++ c ∧ 0 < H a ∧ 0 < H b ∧ 0 < H c ∧
      H (a++b) = 0 ∧ H (b++c) = 0 ∧ H w = 0 := by
  obtain ⟨a,t,rfl,pa,pt⟩ := exists_cut (f:=H) (g:=D H) (w:=w) (a:=[]) h
  rw [nil_append] at pa
  obtain ⟨b,c,rfl,pb,pc⟩ := pair pt
  have left := cut_le (a++b) c
  rw [append_assoc,h0] at left
  have right := cut_le a (b++c)
  rw [h0] at right
  have e := cut_le [] (a++(b++c))
  rw [nil_append,h0,empty,one_mul] at e
  refine ⟨a,b,c,by simp,pa,pb,pc,?_,?_,by omega⟩
  · by_contra! hp; have := Nat.mul_pos (Nat.pos_of_ne_zero hp) pc; omega
  · by_contra! hp; have := Nat.mul_pos pa (Nat.pos_of_ne_zero hp); omega

private theorem terminal (hp : 0 < H (w ++ [x])) (bd : Bounded 2 (w ++ [x])) :
    Below w x ∨ ∃ t, w = t ++ [x] ∧ Below t x := by
  have h : Below w (x+1) := (below_append.mp (last_bound hp (Nat.lt_succ_self x))).1
  by_cases hx : x ∈ w
  · obtain ⟨u,v,rfl⟩ := append_of_mem hx
    have b := bd x
    simp only [count_append,count_cons_self] at b
    have hh (y : Nat) (hy : y ∈ u ∨ y ∈ v) : y < x := by
      have := h y (by simp; tauto)
      by_cases ey : y = x
      · subst y
        rcases hy with hy|hy <;> have := count_pos_iff.mpr hy <;> omega
      omega
    have eq : v = [] := by
      by_contra nv
      have := hare_gap u (b:=v) (m:=x) (fun y hy => hh _ (.inr hy)) nv
      simp at this hp
      omega
    subst v
    exact Or.inr ⟨u,rfl,fun _ hu => hh _ (.inl hu)⟩
  · left
    intro y hy
    have := h y hy
    have : y ≠ x := by intro e; subst y; contradiction
    omega


/-- Indexed by its actual word, rather than by a free series. -/
inductive Hare : Word → Prop where
  | singleton (x : ℕ) : Hare [x]
  | pair (x : ℕ) : Hare [x,x]
  | lift {a x : _} (ha : Hare a) (h : Below a x) : Hare (a ++ [x])
  | lift2 {a x : _} (ha : Hare a) (h : Below a x) : Hare (a ++ [x,x])
  | join {a b x : _} (ha : Hare a) (hb : Hare b) (s : Separated a b)
      (h : Below (a++b) x) : Hare (a++b++[x])
  | join2 {a b x : _} (ha : Hare a) (hb : Hare b) (s : Separated a b)
      (h : Below (a++b) x) : Hare (a++b++[x,x])
  | three {a b c x : _} (ha : Hare a) (hb : Hare b) (hc : Hare c)
      (s : Separated a b) (t : Separated b c) (r : Separated (a++b) c)
      (h : Below (a++b++c) x) : Hare (a++b++c++[x,x])

theorem Hare.ne (p : Hare w) : w ≠ [] := by cases p <;> simp

private theorem nonempty (pa : 0 < H a) (pb : 0 < H b) (h : H (a++b) = 0) :
    a ≠ [] ∧ b ≠ [] := by
  constructor <;> intro e <;> simp [e] at h <;> omega

private theorem bound (h : Bounded 2 (a ++ b)) : Bounded 2 a ∧ Bounded 2 b := by
  constructor <;> intro x <;> have := h x <;> rw [count_append] at this <;> omega

theorem extract (w : Word) (bd : Bounded 2 w) (hp : 0 < H w) (nw : w ≠ []) :
    Hare w := by
  induction w using (measure (fun v : Word => v.length)).wf.induction with
  | h w ih =>
    have ih : ∀ v : Word, v.length < w.length → Bounded 2 v → 0 < H v → v ≠ [] → Hare v := ih
    obtain rfl | ⟨v,x,e⟩ := eq_nil_or_concat w
    · contradiction
    rw [concat_eq_append] at e
    subst w
    rcases terminal hp bd with hv|⟨t,rfl,ht⟩
    · have bv := (bound bd).1
      by_cases ev : v = []
      · subst v; exact .singleton x
      by_cases pv : 0 < H v
      · exact .lift (ih v (by simp) bv pv ev) hv
      rw [binary _ _ _ hv] at hp
      obtain ⟨a,b,rfl,pa,pb⟩ := pair hp
      have eq : H (a++b) = 0 := by omega
      have ns := nonempty pa pb eq
      exact .join (ih a (by simp) (bound bv).1 pa ns.1)
        (ih b (by simp; omega) (bound bv).2 pb ns.2) (separate pa pb eq) hv
    have bt := (bound (bound bd).1).1
    rw [append_assoc] at hp ⊢
    change Hare (t ++ [x,x])
    by_cases et : t = []
    · subst t; exact .pair x
    by_cases pt : 0 < H t
    · exact .lift2 (ih t (by simp) bt pt et) ht
    by_cases pd : 0 < D H t
    · obtain ⟨a,b,rfl,pa,pb⟩ := pair pd
      have eq : H (a++b) = 0 := by omega
      have ns := nonempty pa pb eq
      exact .join2 (ih a (by simp) (bound bt).1 pa ns.1)
        (ih b (by simp; omega) (bound bt).2 pb ns.2) (separate pa pb eq) ht
    have hp' : 0 < G t 2 := by rw [show G t 2 = H (t ++ [x,x]) from (hare_root 2 ht).symm]; exact hp
    obtain ⟨a,b,c,rfl,pa,pb,pc,ab,bc,h0⟩ := triple hp' (by omega)
    have ns := nonempty pa pb ab
    have nt := nonempty pb pc bc
    exact .three (ih a (by simp) (bound (bound bt).1).1 pa ns.1)
      (ih b (by simp;omega) (bound (bound bt).1).2 pb ns.2)
      (ih c (by simp; omega) (bound bt).2 pc nt.2)
      (separate pa pb ab) (separate pb pc bc) (separate3 pa pb pc bc h0) ht

end
end Quarter.Upper
