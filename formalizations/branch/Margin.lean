import Graph

namespace Branch

/-- The fourth-power bound alone keeps the singular and Fourier errors
    strictly below the principal term for all real scales at least 512. -/
theorem margin (p a : ℝ) (hp : 512 ≤ p) (ha : 0 ≤ a)
    (hs : a^4 ≤ 24*p^2*(p-1)) :
    ((p-1)*p)*(p*4^7) + a^3*(((p-1)*p)*(6*(p-1)^2)) < (p-1)^7 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p-1 := by linarith
  have hp2 : p-1 ≤ p := by linarith
  have hhalf : a ≤ p/2 := by
    have h4 : a^4 ≤ (p/2)^4 := calc
      _ ≤ 24*p^2*(p-1) := hs
      _ ≤ 24*p^2*p := mul_le_mul_of_nonneg_left hp2 (by positivity)
      _ ≤ (p/2)^4 := by
        have h384 : 0 ≤ p - 384 := by linarith
        linarith [mul_nonneg h384 (show 0 ≤ p^3 by positivity)]
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h4
  have hsing : ((p-1)*p)*(p*4^7) ≤ p^7/100 := calc
    _ ≤ (p*p)*(p*4^7) := by gcongr
    _ = p^3*4^7 := by ring
    _ ≤ p^3*(p^4/100) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 512) hp 4]
    _ = p^7/100 := by ring
  have hf : a^3*(((p-1)*p)*(6*(p-1)^2)) ≤ 3*p^7/4 := calc
    _ ≤ (p/2)^3*((p*p)*(6*p^2)) := by gcongr
    _ = 3*p^7/4 := by ring
  have hlower : (99*p/100)^7 ≤ (p-1)^7 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 7
  linarith [show 0 < p^7 by positivity]

end Branch
