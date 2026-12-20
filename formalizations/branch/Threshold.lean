import Global
import Represent
import Amplify
import Finite
import Lower

/-! Exact arithmetic classification for the branch family, all moduli coprime to 6. -/
namespace Branch

theorem large_primes (p : ℕ) [Fact p.Prime] (hp : 512 ≤ p)
    (H v : ZMod p) (hH : IsUnit H) : Regular 7 H v :=
  via_coeff hp (coeff_bound (by omega) (aux_energy (by omega))) H v hH

theorem all_primes : PrimeCoverage := by
  intro p hp h H v hH
  by_cases hu : p < 512
  · exact finitePrimes512 p hp h hu H v hH
  · haveI : Fact p.Prime := ⟨hp⟩
    exact large_primes p (by omega) H v hH

def threshold (c : ℕ) : ℕ := if c = 0 then 11 else if c ≤ 2 then 8 else 7

theorem atThreshold (c : ℕ) : Universal (threshold c) c := by
  unfold threshold
  split
  · subst c
    exact universal_of_good all_primes (by decide) goodEleven
  · split
    · exact (universal_of_good all_primes (by decide) goodEight).more le_rfl (by omega)
    · exact (universal_of_good all_primes (by decide) goodSeven).more le_rfl (by omega)

theorem classification (r c : ℕ) : Universal r c ↔ threshold c ≤ r := by
  refine ⟨fun u => ?_, fun h => (atThreshold c).more h le_rfl⟩
  unfold threshold
  by_contra fail
  split at fail
  · exact noTen (u.more (by omega) (by omega))
  · split at fail
    · exact noSeven (u.more (by omega) (by omega))
    · apply noSix
      intro m hm hc H v hH
      obtain ⟨j,_,hj,a⟩ := u.more (a:=6) (b:=c) (by omega) le_rfl m hm hc H v hH
      exact ⟨j,hj,hj,a⟩

end Branch
