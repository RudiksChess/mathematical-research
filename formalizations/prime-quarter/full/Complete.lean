import Quarter
import PrimeSupply
import ErdosGRH.Bridge.PsiAP
import Main

/-! Bind the uniform estimate for ψ to the Dirichlet nonvanishing theorem.
This module is the entry point of the unified build. -/
namespace Quarter
open Filter

theorem psi_bound : PsiBound :=
  ErdosGRH.psi_AP_of_GRH_four LFunction_ne_zero_of_half_lt_re

theorem lower : ManyEntries := many_entries_six (prime_supply psi_bound)

theorem quarter :
    limsup (ratio height) primes = 1/4 ∧ limsup (ratio width) primes = 1/4 :=
  sharp_of_bounds prime_upper lower

end Quarter

#check Quarter.quarter
#print axioms LFunction_ne_zero_of_half_lt_re
#print axioms ErdosGRH.psi_AP_of_GRH_four
#print axioms Quarter.prime_supply
#print axioms Quarter.psi_bound
#print axioms Quarter.lower
#print axioms Quarter.quarter
