import Higher

/-!
For fixed unit constant and fixed coefficients through degree four, the
coefficient of degree five is forced modulo five. The equation is written
in ZMod 25, where 5*f = 5*g is equivalent to f = g modulo five.
-/
namespace Branch.Higher

theorem fiber (a b c d e f g : R) (ha : IsUnit a)
    (hf : Generated ⟨a,b,c,d,e,f⟩) (hg : Generated ⟨a,b,c,d,e,g⟩) :
    5 * f = 5 * g := by
  have nz : (5 : R)*a ≠ 0 := by
    intro h
    apply (by decide : (5 : R) ≠ 0)
    exact ha.mul_right_cancel (h.trans (zero_mul a).symm)
  obtain ⟨u,hu,tu⟩ := (generated_valid hf).resolve_left nz
  obtain ⟨v,hv,tv⟩ := (generated_valid hg).resolve_left nz
  simp only [mul,D, Jet.mk.injEq] at hu hv
  obtain ⟨u0,u1,u2,u3,u4,u5⟩ := hu
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := hv
  have ua : u.a = 0 := ha.mul_left_cancel (u0.trans (mul_zero a).symm)
  have va : v.a = 0 := ha.mul_left_cancel (v0.trans (mul_zero a).symm)
  have ub : u.b = v.b := by
    apply ha.mul_left_cancel
    simpa only [ua,va,mul_zero,add_zero] using u1.trans v1.symm
  have uc : u.c = v.c := by
    apply ha.mul_left_cancel
    simpa only [ua,va,ub,mul_zero,add_zero,add_left_inj] using u2.trans v2.symm
  have ud : u.d = v.d := by
    apply ha.mul_left_cancel
    simpa only [ua,va,ub,uc,mul_zero,add_zero,add_left_inj] using u3.trans v3.symm
  have ue : u.e = v.e := by
    apply ha.mul_left_cancel
    simpa only [ua,va,ub,uc,ud,mul_zero,add_zero,add_left_inj] using u4.trans v4.symm
  have uf : u.f = v.f := by
    simpa only [test,ub,uc,ud,ue,sub_left_inj] using tu.trans tv.symm
  rw [← u5,← v5,ua,va,ub,uc,ud,ue,uf,mul_zero,mul_zero]

end Branch.Higher
