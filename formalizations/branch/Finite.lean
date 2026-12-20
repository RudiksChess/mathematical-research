import Core

/-!
# Finite regularity certificates

All sums are scaled by 48 as in Core. For the primes 5, 7, 11 and 13, search
directly, requiring the first two columns to be independent. For the remaining
small primes, two regular product-one triples supply every sum. A last entry
sets the desired product. Only certificates for the upper bounds are checked
here, so restricting the search to a subset of available entries is harmless.
-/
namespace Branch
namespace FiniteCheck
variable {p : ℕ}

def residues (p : ℕ) : List (ZMod p) :=
  (List.range p).map (fun n : ℕ => (n : ZMod p))

lemma covers [NeZero p] (x : ZMod p) : x ∈ residues p := by
  rw [residues, List.mem_map]
  exact ⟨x.val, List.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩

def units (p : ℕ) : List (ZMod p) :=
  (residues p).filter fun x => decide (x*x⁻¹ = 1)

lemma inv {x : ZMod p} (hx : x ∈ units p) : x*x⁻¹ = 1 :=
  of_decide_eq_true (List.mem_filter.mp hx).2

lemma entry [NeZero p] {x : ZMod p} (hx : IsUnit x) : x ∈ units p :=
  List.mem_filter.mpr ⟨covers x, decide_eq_true (ZMod.mul_inv_of_unit x hx)⟩

def indep (x z : ZMod p) : Bool :=
  let d := slope x x⁻¹ - slope z z⁻¹
  decide (d*d⁻¹=1)

lemma independent {x z : ZMod p} (h : indep x z = true) :
    IsUnit (slope x x⁻¹ - slope z z⁻¹) :=
  IsUnit.of_mul_eq_one _ (of_decide_eq_true h)

def raw (p : ℕ) : ℕ → List (ZMod p × ZMod p)
  | 0 => [(1,0)]
  | n+1 =>
    let prev := raw p n
    ((units p).flatMap fun x =>
      prev.map fun t => (x*t.1, valF x x⁻¹ + t.2)).eraseDups

lemma raw_ok {r : ℕ} {t : ZMod p × ZMod p} (h : t ∈ raw p r) :
    Reach r t.1 t.2 := by
  induction r generalizing t with
  | zero =>
    simp only [raw, List.mem_singleton] at h
    subst t
    exact Reach.nil
  | succ r ih =>
    simp only [raw, List.mem_eraseDups, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x,hx,t',ht',rfl⟩ := h
    exact Reach.cons x x⁻¹ (inv hx) (ih ht')

def regularRows (p r : ℕ) : List (ZMod p × ZMod p) :=
  let prev := raw p (r-2)
  ((units p).flatMap fun x =>
    ((units p).filter (indep x)).flatMap fun z =>
      prev.map fun t => (x*(z*t.1), valF x x⁻¹+(valF z z⁻¹+t.2))).eraseDups

lemma regular_ok {r : ℕ} {h v : ZMod p} (a : (h,v) ∈ regularRows p r) :
    Regular r h v := by
  simp only [regularRows, List.mem_eraseDups, List.mem_flatMap, List.mem_filter,
    List.mem_map, Prod.mk.injEq] at a
  obtain ⟨x,hx,z,⟨hz,hs⟩,t,ht,e,f⟩ := a
  exact ⟨x,x⁻¹,z,z⁻¹,t.1,t.2,inv hx,inv hz,independent hs,raw_ok ht,e,f⟩

def shared (r c : ℕ) : Bool :=
  let rows5 := regularRows 5 r
  let rows7 := regularRows 7 r
  (units 5).all fun a => (residues 5).all fun b =>
    (units 7).all fun d => (residues 7).all fun e =>
      (List.range (min r c + 1)).any fun j =>
        decide ((a,b-96*(j : ZMod 5)) ∈ rows5 ∧ (d,e-96*(j : ZMod 7)) ∈ rows7)

lemma shared_ok {r c : ℕ} (h : shared r c = true) : Good r c := by
  intro a b d e ha hd
  simp only [shared, List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_iff] at h
  obtain ⟨j,hj,h5,h7⟩ := h a (entry ha) b (covers b) d (entry hd) e (covers e)
  exact ⟨j, by omega, by omega, regular_ok h5, regular_ok h7⟩

def direct (p : ℕ) : Bool :=
  let rows := regularRows p 7
  (units p).all fun h => (residues p).all fun v => decide ((h,v) ∈ rows)

lemma direct_ok [NeZero p] (cert : direct p = true) (h v : ZMod p) (hh : IsUnit h) :
    Regular 7 h v := by
  simp only [direct, List.all_eq_true, decide_eq_true_iff] at cert
  exact regular_ok (cert h (entry hh) v (covers v))

def triples (p : ℕ) : List (ZMod p) :=
  let small := (units p).filter fun x => decide (x.val < 17)
  (small.flatMap fun x =>
    ((small.filter (indep x)).filter
      fun z => decide (x*(z*(x*z)⁻¹) = 1)).map fun z =>
         valF x x⁻¹ + (valF z z⁻¹ + valF (x*z)⁻¹ (x*z))).eraseDups

lemma triples_ok {t : ZMod p} (ht : t ∈ triples p) : Regular 3 1 t := by
  simp only [triples, List.mem_eraseDups, List.mem_flatMap, List.mem_map,
    List.mem_filter, decide_eq_true_iff] at ht
  obtain ⟨x,⟨hx,_⟩,z,⟨⟨⟨hz,_⟩,hs⟩,hprod⟩,rfl⟩ := ht
  have hu : (x*z)⁻¹ * (x*z) = 1 := by rw [mul_comm, mul_assoc]; exact hprod
  refine ⟨x,x⁻¹,z,z⁻¹,(x*z)⁻¹,valF (x*z)⁻¹ (x*z),inv hx,inv hz,
      independent hs,?_,hprod,rfl⟩
  simpa only [mul_one, add_zero] using Reach.cons (x*z)⁻¹ (x*z) hu Reach.nil

lemma join {h k v w : ZMod p} {r s : ℕ} (a : Reach r h v) (b : Reach s k w) :
    Reach (s+r) (h*k) (v+w) := by
  induction a with
  | nil => simpa only [one_mul,zero_add,Nat.add_zero] using b
  | cons x y hi _ ih =>
    simpa only [mul_assoc,add_assoc,Nat.add_succ] using Reach.cons x y hi ih

lemma sevenFrom {a b : ZMod p} (ha : Regular 3 1 a) (hb : Regular 3 1 b)
    (h : ZMod p) (hh : IsUnit h) :
    Regular 7 h (a+b+valF h h⁻¹) := by
  obtain ⟨x,y,z,w,d,t,hx,hz,hs,rest,h1,rfl⟩ := ha
  have last : Reach 1 h (valF h h⁻¹) := by
    simpa only [mul_one, add_zero] using Reach.cons h h⁻¹ (ZMod.mul_inv_of_unit h hh) Reach.nil
  have m := join (join rest (hb.toReach (by decide))) last
  refine ⟨x,y,z,w,_,_,hx,hz,hs,m,?_,?_⟩
  · simpa only [mul_assoc,one_mul] using congrArg (fun u => u*h) h1
  · simp only [add_assoc]

def quick (p : ℕ) : Bool :=
  let sums := triples p
  (residues p).all fun v => sums.any fun a => decide (v-a ∈ sums)

lemma quick_ok [NeZero p] (cert : quick p = true) (h v : ZMod p) (hh : IsUnit h) :
    Regular 7 h v := by
  simp only [quick, List.all_eq_true, List.any_eq_true, decide_eq_true_iff] at cert
  obtain ⟨a,ha,hb⟩ := cert (v-valF h h⁻¹) (covers _)
  have hreg := sevenFrom (triples_ok ha) (triples_ok hb) h hh
  rwa [show a+(v-valF h h⁻¹-a)+valF h h⁻¹ = v by ring] at hreg

def certAll : Bool :=
  (List.range 512).all fun n => if 11 ≤ n ∧ n.Prime then
    (if n < 17 then direct n else quick n) else true

theorem checked : certAll = true := by native_decide

end FiniteCheck
open FiniteCheck
theorem goodSeven : Good 7 3 := shared_ok (by native_decide)
theorem goodEight : Good 8 1 := shared_ok (by native_decide)
theorem goodEleven : Good 11 0 := shared_ok (by native_decide)

theorem finitePrimes512 (p : ℕ) (hp : p.Prime) (hl : 11 ≤ p) (hu : p < 512)
    (H v : ZMod p) (hH : IsUnit H) : Regular 7 H v := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have cert := List.all_eq_true.mp checked p (List.mem_range.mpr hu)
  rw [if_pos ⟨hl,hp⟩] at cert
  split at cert
  · exact direct_ok cert H v hH
  · exact quick_ok cert H v hH

theorem finitePrimes223 (p : ℕ) (hp : p.Prime) (hl : 11 ≤ p) (hu : p < 223)
    (H v : ZMod p) (hH : IsUnit H) : Regular 7 H v :=
  finitePrimes512 p hp hl (by omega) H v hH

theorem finitePrimes (p : ℕ) (hp : p.Prime) (hl : 11 ≤ p) (hu : p < 128)
    (H v : ZMod p) (hH : IsUnit H) : Regular 7 H v :=
  finitePrimes223 p hp hl (by omega) H v hH
end Branch
