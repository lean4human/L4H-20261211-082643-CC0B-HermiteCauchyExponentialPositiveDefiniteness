import Target
import HermiteFull

theorem wishpool_solution : wishpool_target_prop := by
  apply strict_of_supergeometric_moments _ _ Hermite.functional_growth
  intro q
  rw [HermiteDensity.functional_eq_even, LinearMap.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_nonneg _) (HermiteDensity.factorial_moment_nonneg q)
