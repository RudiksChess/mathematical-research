import Lifts

/-! Repair zero-tortoise components with arbitrary available factors.
The alphabet separation, boundary identities and multiplicity bound all
operate on words. This file needs the round-seven cut lemmas. -/

namespace Threshold.Transfer
open Joint Fertility Mode List
noncomputable section

variable {s : Mode} {w a b : Word} {v m i p : Nat}

/-! ### Relabeling by a uniform upward shift -/

def up (d : Nat) (w : Word) : Word := w.map (d + ·)

theorem up_inj (d : Nat) (e : up d a = up d b) : a = b := by
  have h := congrArg (fun w : Word => w.map (· - d)) e
  simpa [up,map_map,Function.comp_def] using h

theorem up_below (d : Nat) (h : Below w v) : Below (up d w) (d+v) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  have := h y hy
  exact Nat.add_lt_add_left this _

theorem up_pass (d : Nat) (pass : Pass s a w) : Pass s (up d a) (up d w) := by
  induction pass with
  | nil => exact .nil
  | @node a b l r m _ _ hl hr il ir =>
    have el : leftBound s (d+m) = d + leftBound s m := by
      cases s <;> simp [leftBound,Nat.add_assoc]
    have er : rightBound s (d+m) = d + rightBound s m := by
      cases s <;> simp [rightBound,Nat.add_assoc]
    have pl := up_below d hl
    have pr := up_below d hr
    rw [← el] at pl
    rw [← er] at pr
    simpa only [up,map_append,map_cons,map_nil] using Pass.node il ir pl pr

theorem up_score (s : Mode) (d : Nat) (w : Word) : score s (up d w) = score s w := by
  apply (counts s _).unique
  obtain ⟨xs,nd,len,enum⟩ := counts s w
  refine ⟨xs.map (up d),?_,by simp [len],?_⟩
  · rw [Nodup,pairwise_map]
    exact Pairwise.imp (fun e g => e (up_inj d g)) nd
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact up_pass d ((enum y).mp hy)
  · intro hx
    let y := x.map (· - d)
    have e : up d y = x := by
      unfold up y
      rw [map_map]
      conv => rhs; rw [← map_id x]
      apply map_inj_left.mpr
      intro z hz
      obtain ⟨r,_,rfl⟩ := mem_map.mp ((hx.data.2 z).mp hz)
      simp
    obtain ⟨z,hz⟩ := total s y
    have g := up_pass d hz
    rw [e] at g
    have eq := up_inj d (functional g hx)
    subst z
    exact mem_map.mpr ⟨y,(enum y).mpr hz,e⟩

theorem up_cuts (d : Nat) (f g : Score)
    (hf : ∀ a, f (up d a) = f a) (hg : ∀ a, g (up d a) = g a)
    (l w : Word) : cuts f g (up d l) (up d w) = cuts f g l w := by
  induction w generalizing l with
  | nil =>
    change f (up d l) * g (up d []) = f l * g []
    rw [hf,hg]
  | cons x xs ih =>
    rw [show up d (x::xs) = (d+x)::up d xs from rfl,cuts,cuts,
        ← show up d (x::xs) = (d+x)::up d xs from rfl,hf,hg,
        ← show up d (l++[x]) = up d l ++ [d+x] by simp [up],ih]

theorem up_series (s : Mode) (d : Nat) (w : Word) :
    C (score s) (up d w) = C (score s) w := by
  funext j
  induction j generalizing w with
  | zero => exact up_score s d w
  | succ j ih =>
    exact up_cuts d (score s) (forest (score s) j) (up_score s d) ih [] w

theorem up_pack (d : Nat) (hw : Below w v) (bw : Bounded 2 w) :
    Pack (up d w) d (d+v) := by
  refine ⟨?_,up_below d hw,?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    omega
  intro x
  by_cases hx : x ∈ up d w
  · obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    have eq (u : Word) : count (d+y) (up d u) = count y u := by
      induction u with
      | nil => rfl
      | cons z zs ih =>
        rw [show up d (z::zs) = (d+z)::up d zs from rfl,count_cons,count_cons,ih]
        simp
    exact (eq w).symm ▸ bw y
  · rw [count_eq_zero_of_not_mem hx]
    decide

theorem retag (s : Mode) (h : Below w v) (g : Below w m) :
    C (score s) (w ++ [m]) = C (score s) (w ++ [v]) := by
  funext j
  rw [freshC s g,freshC s h]

/-! ### One step, allowing unrelated alphabets -/

/-- The available word is y ++ [top]. No disjointness assumption is needed. -/
structure Ticket where
  y : Word
  top : Nat
  ne : y ≠ []
  low : Below y top
  cap : Bounded 2 y
  harePos : 0 < H (y ++ [top])
  tortoisePos : 0 < T y

def Ticket.word (e : Ticket) := e.y ++ [e.top]

/-- The word after a step is this prefix followed by the new top v+e.top+1.
The input word is a ++ [v]. -/
def attach (a : Word) (v : Nat) (e : Ticket) : Word :=
  a ++ [v+e.top] ++ up v e.y ++ [v+e.top]

theorem attach_pack (low : Below a v) (cap : Bounded 2 a) (e : Ticket) :
    Pack (attach a v e) 0 (v+e.top+1) := by
  have pa : Pack a 0 v := ⟨fun _ _ => Nat.zero_le _,low,cap⟩
  exact pa.mark (up_pack v e.low e.cap) (Nat.zero_le _) (by omega)

theorem attach_length (a : Word) (v : Nat) (e : Ticket) :
    (attach a v e).length = a.length + e.word.length + 1 := by
  simp [attach,up,Ticket.word,Nat.add_assoc]

/-- All hare cut coefficients obey the product identity. -/
theorem attach_hare (low : Below a v) (e : Ticket) (j : Nat) :
    C H (attach a v e ++ [v+e.top+1]) j =
      conv (C H (a ++ [v])) (C H e.word) j := by
  have lo := below_mono low (show v ≤ v+e.top by omega)
  have ly := up_below v e.low
  have ne : up v e.y ≠ [] := by simp [up,e.ne]
  have sep : Wall hare (a ++ [v+e.top]) (up v e.y ++ [v+e.top]) := by
    simpa only [append_nil] using hsep a ly ne (show Below [] (v+e.top+1) by simp [Below])
  have left : Below (a ++ [v+e.top]) (v+e.top+1) :=
    below_append.mpr ⟨below_mono lo (by omega),by simp [Below]⟩
  have right : Below (up v e.y ++ [v+e.top]) (v+e.top+1) :=
    below_append.mpr ⟨below_mono ly (by omega),by simp [Below]⟩
  have id := wallFresh sep (by simp) (by simp) left right j
  rw [retag hare low lo,← show up v e.word = up v e.y ++ [v+e.top] by
    simp [Ticket.word,up],up_series] at id
  simpa only [attach,H,append_assoc,up,Ticket.word,map_append,map_nil,map_cons] using id

/-- Exactly one unit of order is spent, and the leading coefficient
multiplies by the tortoise count of the ticket's prefix. -/
theorem attach_tortoise (low : Below a v) (cap : Bounded 2 a)
    (lead : Lead (C T (a ++ [v])) (i+1) p) (e : Ticket) :
    Lead (C T (attach a v e ++ [v+e.top+1])) i (p * T e.y) := by
  apply leadFreshT (attach_pack low cap e).high
  have lo := below_mono low (show v ≤ v+e.top by omega)
  have gap := funext (tgap (below_mono lo (Nat.le_succ _)) (up_below v e.low))
  change C T (attach a v e) = _ at gap
  have same : C T (a ++ [v+e.top]) = C T (a ++ [v]) := retag tortoise low lo
  have shifted : C T (up v e.y) = C T e.y := up_series tortoise v e.y
  rw [gap,same,shifted]
  exact convLead (i:=i+1) (j:=0) lead (show Lead (C T e.y) 0 (T e.y) from
    ⟨fun j hj => by omega,rfl,e.tortoisePos⟩)

/-! ### Iteration and the initial preparation -/

def hprod : List Ticket → Nat
  | [] => 1
  | e :: es => H e.word * hprod es

def hcut : List Ticket → Nat
  | [] => 0
  | e :: es => D H e.word * hprod es + H e.word * hcut es

def tprod : List Ticket → Nat
  | [] => 1
  | e :: es => T e.y * tprod es

def cost : List Ticket → Nat
  | [] => 0
  | e :: es => e.word.length + 1 + cost es

def Ticket.ofPositive (y : Word) (v : Nat) (ne : y ≠ []) (low : Below y v)
    (cap : Bounded 2 y) (hh : 0 < H y) (ht : 0 < T y) : Ticket := by
  have h := incC hare y (i:=0) (j:=1) (by omega)
  change H y ≤ D H y at h
  refine ⟨y,v,ne,low,cap,?_,ht⟩
  rw [show H (y ++ [v]) = D H y from binary hare _ _ low]
  exact Nat.lt_of_lt_of_le hh h

theorem ticket_pos (e : Ticket) : 0 < H e.word := e.harePos

theorem hprod_pos (es : List Ticket) : 0 < hprod es := by
  induction es with
  | nil => exact Nat.zero_lt_one
  | cons e _ ih => exact Nat.mul_pos (ticket_pos e) ih

theorem tprod_pos (es : List Ticket) : 0 < tprod es := by
  induction es with
  | nil => exact Nat.zero_lt_one
  | cons e _ ih => exact Nat.mul_pos e.tortoisePos ih

/-- Consume a list of available words. Its length may be less than
the order, in which case i records the remaining order. -/
theorem consume (es : List Ticket) (low : Below a v) (cap : Bounded 2 a)
    (lead : Lead (C T (a ++ [v])) (i + es.length) p) :
    ∃ (b : Word) (m : Nat), Pack b 0 m ∧ b.length = a.length + cost es ∧
      H (b ++ [m]) = H (a ++ [v]) * hprod es ∧
      D H (b ++ [m]) = D H (a ++ [v]) * hprod es + H (a ++ [v]) * hcut es ∧
      Lead (C T (b ++ [m])) i (p * tprod es) := by
  induction es generalizing a v p with
  | nil =>
    exact ⟨a,v,⟨fun _ _ => Nat.zero_le _,low,cap⟩,rfl,by simp [hprod],
      by simp [hprod,hcut],by simpa [tprod] using lead⟩
  | cons e es ih =>
    have pk := attach_pack low cap e
    have lower := attach_tortoise (i:=i+es.length) low cap lead e
    obtain ⟨b,m,pb,lb,hb,db,tb⟩ := ih pk.high pk.bound lower
    have h0 := attach_hare low e 0
    have h1 := attach_hare low e 1
    change H (attach a v e ++ [v+e.top+1]) = H (a ++ [v]) * H e.word at h0
    change D H (attach a v e ++ [v+e.top+1]) =
      H (a ++ [v]) * D H e.word + D H (a ++ [v]) * H e.word at h1
    refine ⟨b,m,pb,?_,?_,?_,?_⟩
    · rw [lb,attach_length,cost]
      omega
    · rw [hb,h0,hprod,Nat.mul_assoc]
    · rw [db,h0,h1,hprod,hcut]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
      omega
    · rw [tprod,← Nat.mul_assoc]
      exact tb

theorem start_series (s : Mode) (nw : w ≠ []) (low : Below w v) (i : Nat) :
    C (score s) (v::w ++ [v+1]) i =
      conv (C (score s) [v]) (C (score s) w) i := by
  exact wallFresh (Wall.low s [] low) (by simp) nw (by simp [Below])
    (below_mono low (by omega)) i

theorem start_tortoise (nw : w ≠ []) (low : Below w v)
    (lead : Lead (C T w) i p) :
    Lead (C T ((v::w) ++ [v+1])) i p := by
  have id : C T ((v::w) ++ [v+1]) = _ := funext (start_series tortoise nw low)
  have h0 : Lead (C T [v]) 0 1 := ⟨fun _ h => by omega,(single v).one _,by decide⟩
  rw [id]
  simpa using convLead h0 lead

theorem start_hare (nw : w ≠ []) (low : Below w v) :
    H ((v::w) ++ [v+1]) = H w ∧
    D H ((v::w) ++ [v+1]) = D H w + 2 * H w := by
  have h0 := start_series hare nw low 0
  have h1 := start_series hare nw low 1
  change H ((v::w) ++ [v+1]) = H [v] * H w at h0
  change D H ((v::w) ++ [v+1]) = H [v] * D H w + D H [v] * H w at h1
  rw [show H [v] = 1 from (single v).one hare,Nat.one_mul] at h0
  rw [show H [v] = 1 from (single v).one hare,show D H [v] = 2 from (single v).two hare,Nat.one_mul] at h1
  exact ⟨h0,h1⟩

/-- A component with order equal to the number of supplied tickets is
replaced by one of positive tortoise count. There is no joint alphabet
hypothesis. The final summand in the binary cut count is an exact multiple
of the new hare count. -/
theorem repair (w : Word) (es : List Ticket) (nw : w ≠ []) (bound : Bounded 2 w)
    (hp : 0 < H w) (lead : Lead (C T w) es.length p) :
    ∃ W : Word, W ≠ [] ∧ Bounded 2 W ∧ W.length = w.length + 2 + cost es ∧
      0 < H W ∧ 0 < T W ∧ H W = H w * hprod es ∧ T W = p * tprod es ∧
      D H W = D H w * hprod es + H w * hcut es + 2 * H W := by
  let v := w.max nw + 1
  have low : Below w v := by
    intro x hx
    exact Nat.lt_succ_of_le (le_max_of_mem hx)
  have ba : Below (v::w) (v+1) := by
    intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (low x hx)
  have ca := (add_fresh (x:=v) bound (by decide) (fun h => Nat.lt_irrefl _ (low v h))).1
  have lead0 := start_tortoise nw low lead
  obtain ⟨b,m,pb,lb,hb,db,tb⟩ := consume (p:=p) (i:=0) es ba ca (by simpa using lead0)
  obtain ⟨h0,h1⟩ := start_hare nw low
  rw [h0] at hb
  rw [h0,h1] at db
  have total : T (b ++ [m]) = p * tprod es := tb.2.1
  refine ⟨b ++ [m],by simp,?_,?_,?_,?_,hb,total,?_⟩
  · exact (add_fresh pb.bound (by decide) (fun h => Nat.lt_irrefl _ (pb.high m h))).2
  · simp only [length_append,length_nil,lb,length_cons]
    omega
  · rw [hb]
    exact Nat.mul_pos hp (hprod_pos es)
  · exact total.symm ▸ tb.2.2
  · rw [db,hb,Nat.add_mul,Nat.mul_assoc]
    omega

/-! ### Variation of the unused positive factors -/

theorem singleton_join (f : Score) (v : Nat)
    (h : f [v] = 1) (d : D f [v] = 2)
    {u w : Word} (eq : ∀ j, C f u j = conv (C f [v]) (C f w) j) :
    f u = f w ∧ D f u = D f w + 2*f w := by
  have e0 := eq 0
  have e1 := eq 1
  change f u = f [v] * f w at e0
  change D f u = f [v] * D f w + D f [v] * f w at e1
  rw [h,Nat.one_mul] at e0 e1
  rw [d] at e1
  exact ⟨e0,e1⟩

theorem stretch_one (e : Ticket) :
    ∃ g : Ticket, g.word.length = e.word.length + 2 ∧ T g.y = T e.y ∧
      H g.word = H e.word ∧ D H g.word = D H e.word + 2 * H e.word ∧
      T g.word = T e.word + 2 * T e.y := by
  let v := e.top
  let a := [v] ++ e.y ++ [v]
  have lo : Below [] 0 := by simp [Below]
  have pk : Pack a 0 (v+1) := by
    have pk0 := attach_pack lo (by simp [Bounded]) e
    simpa [a,v,attach,up] using pk0
  have hareid (j : Nat) :
      C H (a ++ [v+1]) j = conv (C H [0]) (C H e.word) j := by
    simpa [a,v,attach,up] using attach_hare lo e j
  have tortid (j : Nat) :
      C T a j = conv (C T [v]) (C T e.y) j :=
    tgap (a:=[]) (by simp [Below]) e.low j
  obtain ⟨hh,dh⟩ := singleton_join H 0 ((single 0).one _) ((single 0).two _) hareid
  obtain ⟨ht,dt⟩ := singleton_join T v ((single v).one _) ((single v).two _) tortid
  refine ⟨⟨a,v+1,by simp [a],pk.high,pk.bound,
    by rw [hh]; exact ticket_pos e,by rw [ht]; exact e.tortoisePos⟩,?_,ht,hh,dh,?_⟩
  · simp [Ticket.word,a]
  · change T (a ++ [v+1]) = T (e.y ++ [v]) + 2 * T e.y
    rw [show T (a ++ [v+1]) = D T a from binary tortoise _ _ pk.high,
        show T (e.y ++ [v]) = D T e.y from binary tortoise _ _ e.low,dt]

theorem stretch (e : Ticket) (k : Nat) :
    ∃ g : Ticket, g.word.length = e.word.length + 2*k ∧ T g.y = T e.y ∧
      H g.word = H e.word ∧ D H g.word = D H e.word + 2*k * H e.word ∧
      T g.word = T e.word + 2*k * T e.y := by
  induction k with
  | zero => exact ⟨e,by simp⟩
  | succ k ih =>
    obtain ⟨f,lf,tf,hf,df,vf⟩ := ih
    obtain ⟨g,lg,tg,hg,dg,vg⟩ := stretch_one f
    refine ⟨g,by omega,tg.trans tf,hg.trans hf,?_,?_⟩
    · rw [dg,df,hf,Nat.mul_succ,Nat.add_mul,Nat.add_assoc]
    · rw [vg,vf,tf,Nat.mul_succ,Nat.add_mul,Nat.add_assoc]

/-! ### Separated joins and double-occurrence completion -/

/-- A triple of counts on one actual middle word. -/
def Built (h d t : Nat) : Prop :=
  ∃ w : Word, w ≠ [] ∧ Bounded 2 w ∧ H w = h ∧ D H w = d ∧ T w = t

theorem repair_built (w : Word) (es : List Ticket) (nw : w ≠ []) (bound : Bounded 2 w)
    (hp : 0 < H w) (lead : Lead (C T w) es.length p) :
    Built (H w * hprod es)
      (D H w * hprod es + H w * hcut es + 2 * (H w * hprod es)) (p * tprod es) := by
  obtain ⟨W,n,b,_,_,_,h,t,d⟩ := repair w es nw bound hp lead
  rw [h] at d
  exact ⟨W,n,b,h,d,t⟩

theorem Ticket.built (e : Ticket) : Built (H e.word) (D H e.word) (T e.word) := by
  have bound := (add_fresh e.cap (by decide) (fun h =>
    Nat.lt_irrefl _ (e.low e.top h))).2
  exact ⟨e.word,by simp [Ticket.word],bound,rfl,rfl,rfl⟩

theorem separated (s : Mode) (lo : From a m) (hi : Below b m) : Wall s a b := by
  intro x y eq ny u v e nu
  obtain ⟨p,z,hz⟩ := (eq_nil_or_concat y).resolve_left ny
  rw [concat_eq_append] at hz
  subst y
  have mz : m ≤ z := lo z (by simp [eq])
  exact bad s p z u nu (below_mono (below_append.mp (e ▸ hi : Below (u ++ v) m)).1 mz)

theorem exists_pack (w : Word) (d : Nat) (nw : w ≠ []) (bw : Bounded 2 w) :
    ∃ z, d < z ∧ Pack (up d w) d z := by
  have low : Below w (w.max nw + 1) :=
    fun x hx => Nat.lt_succ_of_le (le_max_of_mem hx)
  exact ⟨_,by omega,up_pack d low bw⟩

variable {h d t h' d' t' : Nat}

theorem Built.join (one : Built h d t) (two : Built h' d' t') :
    Built (h*h') (h*d'+d*h') (t*t') := by
  obtain ⟨a,na,ba,rfl,rfl,rfl⟩ := one
  obtain ⟨b,nb,bb,rfl,rfl,rfl⟩ := two
  obtain ⟨m,hm,pm⟩ := exists_pack b 0 nb bb
  obtain ⟨n,hn,pn⟩ := exists_pack a m na ba
  have pk := pm.cat pn (by omega) (by omega)
  have high : Below (up m a ++ up 0 b) n :=
    below_append.mpr ⟨pn.high,below_mono pm.high (by omega)⟩
  have bound : Bounded 2 (up m a ++ up 0 b) := by
    intro x
    rw [count_append,Nat.add_comm,← count_append]
    exact pk.bound x
  have both (s : Mode) (i : Nat) :
      C (score s) (up m a ++ up 0 b ++ [n]) i =
        conv (C (score s) a) (C (score s) b) i := by
    rw [wallFresh (separated s pn.low pm.high) (by simp [up,na]) (by simp [up,nb])
      pn.high (below_mono pm.high (by omega)),up_series,up_series]
  exact ⟨_,by simp,(add_fresh bound (by decide)
    (fun hy => Nat.lt_irrefl _ (high n hy))).2,both hare 0,both hare 1,both tortoise 0⟩

theorem Built.complete (built : Built h d t) : Realizes d t := by
  obtain ⟨w,nw,bw,_,rfl,rfl⟩ := built
  obtain ⟨n,hn,pn⟩ := exists_pack w 1 nw bw
  have lo : Pack [] 1 1 := ⟨by simp [From],by simp [Below],by simp [Bounded]⟩
  have r := lift_block lo pn (by decide) (by simp [up,nw])
  have h1 : D H (up 1 w) = D H w := congrFun (up_series hare 1 w) 1
  have t0 : T (up 1 w) = T w := up_score tortoise 1 w
  have e1 : D H [] = 1 := by simp [D,H,cuts,empty]
  have e2 : D T [] = 1 := by simp [D,T,cuts,empty]
  change Realizes (D H [] * D H (up 1 w)) (D T [] * T (up 1 w)) at r
  rwa [e1,e2,h1,t0,Nat.one_mul,Nat.one_mul] at r

theorem Built.pad (built : Built h d t) {c : Nat} (hc : 2 ≤ c) :
    Realizes (d+h*c) t := by
  obtain ⟨w,_,tight,_,_,bw⟩ := block 0 hc
  have pad : Built 1 c 1 := ⟨w,tight.ne,bw,tight.one _,tight.two _,tight.one _⟩
  have result := (built.join pad).complete
  rwa [Nat.mul_one,Nat.mul_one,Nat.add_comm] at result

/-! ### Simultaneous variation with an exact budget -/

def budget : List (Ticket × Nat) → Nat
  | [] => 0
  | (_,k) :: es => k + budget es

def output : List (Ticket × Nat) → Nat
  | [] => 1
  | (e,k) :: es => (T e.word + 2*k * T e.y) * output es

theorem Built.vary (built : Built h d t) (es : List (Ticket × Nat)) :
    Built (h * hprod (es.map Prod.fst))
      (d * hprod (es.map Prod.fst) + h * hcut (es.map Prod.fst) +
        2 * budget es * (h * hprod (es.map Prod.fst)))
      (t * output es) := by
  induction es generalizing h d t with
  | nil => simpa [hprod,hcut,budget,output] using built
  | cons e es ih =>
    obtain ⟨e,k⟩ := e
    obtain ⟨g,_,_,hg,dg,tg⟩ := stretch e k
    have term := g.built
    rw [hg,dg,tg] at term
    have result := ih (built.join term)
    simp only [budget,output,map_cons,hprod,hcut]
    have eq :
        (h*(D H e.word+2*k*H e.word)+d*H e.word)*hprod (es.map Prod.fst) +
          h*H e.word*hcut (es.map Prod.fst) +
          2*budget es*(h*H e.word*hprod (es.map Prod.fst)) =
        d*(H e.word*hprod (es.map Prod.fst)) +
          h*(D H e.word*hprod (es.map Prod.fst)+H e.word*hcut (es.map Prod.fst)) +
          2*(k+budget es)*(h*(H e.word*hprod (es.map Prod.fst))) := by
      simp only [Nat.add_mul,Nat.mul_add]
      ac_rfl
    rw [eq,Nat.mul_assoc h,Nat.mul_assoc t] at result
    exact result

theorem Built.finish (built : Built h d t) (es : List (Ticket × Nat))
    {c : Nat} (hc : 2 ≤ c) :
    Realizes (d*hprod (es.map Prod.fst) + h*hcut (es.map Prod.fst) +
      (h*hprod (es.map Prod.fst)) * (2*budget es+c)) (t*output es) := by
  have result := (built.vary es).pad hc
  rw [Nat.mul_add (h*hprod (es.map Prod.fst)),← Nat.add_assoc,
    Nat.mul_comm (h*hprod (es.map Prod.fst)) (2*budget es)]
  exact result

/-- A fixed component together with exactly as many tickets as its current
tortoise order. Positive components may take an empty ticket list. -/
structure Component where
  w : Word
  ne : w ≠ []
  cap : Bounded 2 w
  hp : 0 < H w
  tickets : List Ticket
  topCount : Nat
  lead : Lead (C T w) tickets.length topCount

def Component.hare (x : Component) := H x.w * hprod x.tickets
def Component.cut (x : Component) := D H x.w * hprod x.tickets + H x.w * hcut x.tickets
def Component.tort (x : Component) := x.topCount * tprod x.tickets

theorem Component.repaired (x : Component) :
    Built x.hare (x.cut + 2*x.hare) x.tort :=
  repair_built x.w x.tickets x.ne x.cap x.hp x.lead

def fixedH : List Component → Nat
  | [] => 1
  | x :: xs => x.hare * fixedH xs

def fixedD : List Component → Nat
  | [] => 0
  | x :: xs => x.cut * fixedH xs + x.hare * fixedD xs

def fixedT : List Component → Nat
  | [] => 1
  | x :: xs => x.tort * fixedT xs

theorem fixed_pos (xs : List Component) : 0 < fixedH xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x _ ih => exact Nat.mul_pos (Nat.mul_pos x.hp (hprod_pos x.tickets)) ih

/-- A singleton seed handles the empty list and adds two to the binary
ratio. Preparing each component adds a further two. -/
theorem assemble (xs : List Component) :
    Built (fixedH xs) (fixedD xs + 2*(xs.length+1)*fixedH xs) (fixedT xs) := by
  induction xs with
  | nil =>
    exact ⟨[0],by simp,fun x => Nat.le_trans count_le_length (by simp),
      (single 0).one _,(single 0).two _,(single 0).one _⟩
  | cons x xs ih =>
    have combine := x.repaired.join ih
    simp only [fixedH,fixedD,fixedT,length_cons]
    have eq :
        x.hare * (fixedD xs + 2*(xs.length+1)*fixedH xs) +
          (x.cut + 2*x.hare) * fixedH xs =
        x.cut * fixedH xs + x.hare * fixedD xs +
          2*(xs.length+1+1)*(x.hare * fixedH xs) := by
      rw [Nat.mul_succ 2 (xs.length+1)]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
      ac_rfl
    rw [eq] at combine
    exact combine

def modulus (xs : List Component) (es : List (Ticket × Nat)) :=
  fixedH xs * hprod (es.map Prod.fst)

def offset (xs : List Component) (es : List (Ticket × Nat)) :=
  fixedD xs * hprod (es.map Prod.fst) + fixedH xs * hcut (es.map Prod.fst)

def charge (xs : List Component) (es : List (Ticket × Nat)) :=
  2*(xs.length+1) + 2*budget es

theorem transfer_formula (xs : List Component) (es : List (Ticket × Nat))
    {c : Nat} (hc : 2 ≤ c) :
    Realizes (offset xs es + modulus xs es * (charge xs es + c)) (fixedT xs * output es) := by
  have result := (assemble xs).finish es hc
  have eq :
      (fixedD xs + 2*(xs.length+1)*fixedH xs)*hprod (es.map Prod.fst) +
        fixedH xs*hcut (es.map Prod.fst) +
        (fixedH xs*hprod (es.map Prod.fst))*(2*budget es+c) =
      offset xs es + modulus xs es * (charge xs es + c) := by
    unfold offset modulus charge
    simp only [Nat.add_mul,Nat.mul_add]
    ac_rfl
  rw [eq] at result
  exact result

/-- A single sufficient arithmetic condition for a double-occurrence
witness after all requested repairs and independent variations. -/
theorem transfer (xs : List Component) (es : List (Ticket × Nat)) (n : Nat)
    (residue : n % modulus xs es = offset xs es % modulus xs es)
    (room : offset xs es + modulus xs es * (charge xs es + 2) ≤ n) :
    Realizes n (fixedT xs * output es) := by
  let h := modulus xs es
  let d := offset xs es
  let b := charge xs es
  have ph : 0 < h := Nat.mul_pos (fixed_pos xs) (hprod_pos _)
  change n % h = d % h at residue
  change d + h*(b+2) ≤ n at room
  have lhs := Nat.mod_add_div n h
  have rhs := Nat.mod_add_div d h
  have le : d/h + (b+2) ≤ n/h := by
    apply Nat.le_of_mul_le_mul_left _ ph
    rw [Nat.mul_add]
    omega
  let c := n/h - d/h - b
  have enough : 2 ≤ c := by unfold c; omega
  have eq : d + h*(b+c) = n := by
    have ec : d/h + (b+c) = n/h := by unfold c; omega
    rw [← ec,Nat.mul_add] at lhs
    omega
  rw [← eq]
  exact transfer_formula xs es enough

theorem output_pos (xs : List Component) (es : List (Ticket × Nat)) :
    0 < fixedT xs * output es := by
  apply Nat.mul_pos
  · induction xs with
    | nil => exact Nat.zero_lt_one
    | cons x _ ih => exact Nat.mul_pos (Nat.mul_pos x.lead.2.2 (tprod_pos x.tickets)) ih
  · induction es with
    | nil => exact Nat.zero_lt_one
    | cons entry _ ih =>
      obtain ⟨e,k⟩ := entry
      have pos : 0 < T e.word := by
        have h := incC tortoise e.y (i:=0) (j:=1) (by omega)
        change T e.y ≤ D T e.y at h
        rw [show T e.word = D T e.y from binary tortoise _ _ e.low]
        exact Nat.lt_of_lt_of_le e.tortoisePos h
      exact Nat.mul_pos (show 0 < T e.word + 2*k*T e.y by omega) ih

end
end Threshold.Transfer

#print axioms Threshold.Transfer.up_series
#print axioms Threshold.Transfer.attach_hare
#print axioms Threshold.Transfer.attach_tortoise
#print axioms Threshold.Transfer.consume
#print axioms Threshold.Transfer.repair
#print axioms Threshold.Transfer.stretch
#print axioms Threshold.Transfer.Built.join
#print axioms Threshold.Transfer.Built.complete
#print axioms Threshold.Transfer.Built.vary
#print axioms Threshold.Transfer.assemble
#print axioms Threshold.Transfer.transfer_formula
#print axioms Threshold.Transfer.transfer
#print axioms Threshold.Transfer.output_pos
