import HermiteLimit
import HermiteReduction

open MeasureTheory Set intervalIntegral Filter PowerSeries
open scoped PowerSeries

namespace HermiteDensity

theorem integrable_density_moment (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * density t) (Ioi 0) := by
  have hg := Real.GammaIntegral_convergent (s := (n : ℝ) + 1 + 1 / 2) (by positivity)
  refine (hg.div_const (Real.sqrt Real.pi)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hpos : 0 < t := ht
  rw [show (n : ℝ) + 1 + 1 / 2 - 1 = (n : ℝ) + 1 / 2 by ring,
      Real.rpow_add hpos, Real.rpow_natCast, ← Real.sqrt_eq_rpow, density]
  ring

theorem tendsto_boundedMoment (n : ℕ) :
    Tendsto (fun R : ℝ => boundedMoment R n) atTop (nhds (Hermite.halfMoment (n + 1))) := by
  unfold Hermite.halfMoment
  rw [← moment_succ n]
  exact intervalIntegral_tendsto_integral_Ioi 0 (integrable_density_moment n) tendsto_id

theorem factorial_moment_nonneg (q : Polynomial ℝ) :
    0 ≤ HermiteAtoms.evenFunctional
      (momentExponential (fun n => Hermite.halfMoment (n + 1))) (q ^ 2) := by
  have hcoeff := coeff_momentExponential_tendsto boundedMoment _ tendsto_boundedMoment
  have hlim := tendsto_evenFunctional _ _ hcoeff (q ^ 2)
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact bounded_moment_nonneg R hR q

theorem centered_eq_even_subst :
    (momentInput (fun n => Hermite.halfMoment (n + 1))).subst
      ((X : PowerSeries ℝ) ^ 2) = Hermite.centered := by
  ext n
  rw [coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0), Hermite.coeff_centered]
  by_cases h₀ : n = 0
  · subst n
    simp [momentInput]
  have hpar : 2 ∣ n ↔ n % 2 = 0 := Nat.dvd_iff_mod_eq_zero
  by_cases he : n % 2 = 0
  · rw [ite_eq_left (hpar.mpr he), ite_eq_right h₀]
    simp only [momentInput, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply,
      Hermite.moment, ite_eq_left he]
    have hn : n / 2 ≠ 0 := by omega
    rw [ite_eq_right hn, Hermite.halfMoment]
    have hn' : n / 2 - 1 + 1 = n / 2 := by omega
    rw [hn', show 2 * (n / 2) = n by omega]
  · rw [ite_eq_right (mt hpar.mp he), ite_eq_right h₀]
    simp [Hermite.moment, he]

theorem functional_eq_even :
    Hermite.functional = Real.exp 1 • HermiteAtoms.evenFunctional
      (momentExponential (fun n => Hermite.halfMoment (n + 1))) := by
  let input := momentInput (fun n => Hermite.halfMoment (n + 1))
  have ha : HasSubst input := HasSubst.of_constantCoeff_zero (momentInput_zero _)
  have hb : HasSubst ((X : PowerSeries ℝ) ^ 2) := HasSubst.X_pow (by decide)
  have hexp : (momentExponential (fun n => Hermite.halfMoment (n + 1))).subst
      ((X : PowerSeries ℝ) ^ 2) = (exp ℝ).subst Hermite.centered := by
    unfold momentExponential
    rw [subst_comp_subst_apply ha hb, centered_eq_even_subst]
  apply (Polynomial.basisMonomials ℝ).ext
  intro n
  simp only [Hermite.functional, Module.Basis.constr_basis, Hermite.exponential,
    HermiteAtoms.evenFunctional, coeff_smul, LinearMap.smul_apply]
  rw [← hexp, coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.dvd_iff_mod_eq_zero]

end HermiteDensity
