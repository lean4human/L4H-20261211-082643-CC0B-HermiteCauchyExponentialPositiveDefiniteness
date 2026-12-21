import Mathlib

open MeasureTheory Set

namespace HermiteDensity

noncomputable def density (t : ℝ) : ℝ :=
  Real.sqrt t * Real.exp (-t) / Real.sqrt Real.pi

theorem density_nonneg (t : ℝ) : 0 ≤ density t := by
  unfold density
  positivity

theorem density_pos {t : ℝ} (ht : 0 < t) : 0 < density t := by
  unfold density
  positivity

theorem density_le (t : ℝ) (ht : 0 ≤ t) : density t ≤ (Real.sqrt Real.pi)⁻¹ := by
  have hs : Real.sqrt t ≤ t + 1 := by
    nlinarith [Real.sq_sqrt ht, sq_nonneg (Real.sqrt t - 1 / 2)]
  have hmul : Real.sqrt t * Real.exp (-t) ≤ 1 := by
    calc
      _ ≤ Real.exp t * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (hs.trans (Real.add_one_le_exp t)) (by positivity)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [density, inv_eq_one_div]
  exact div_le_div_of_nonneg_right hmul (by positivity)

theorem density_lt_one (t : ℝ) (ht : 0 ≤ t) : density t < 1 := by
  have hπ : 1 < Real.sqrt Real.pi := by
    exact (Real.lt_sqrt (by norm_num)).2 (by nlinarith [Real.pi_gt_three])
  exact (density_le t ht).trans_lt (inv_lt_one_of_one_lt₀ hπ)

theorem gamma_half_factorial (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1 / 2) / Real.sqrt Real.pi =
      (Nat.factorial (2 * n) : ℝ) / ((4 : ℝ) ^ n * (Nat.factorial n : ℝ)) := by
  have h := Real.Gamma_mul_Gamma_add_half ((n : ℝ) + 1 / 2)
  rw [show (n : ℝ) + 1 / 2 + 1 / 2 = (n : ℝ) + 1 by ring,
    show 2 * ((n : ℝ) + 1 / 2) = ((2 * n : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial] at h
  rw [show 1 - (((2 * n : ℕ) : ℝ) + 1) = -((2 * n : ℕ) : ℝ) by ring,
    Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast,
    pow_mul, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] at h
  have hn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have hp : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hs : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp
  field_simp at h
  nlinarith only [h]

theorem moment_succ (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ n * density t =
      (Nat.factorial (2 * (n + 1)) : ℝ) / ((4 : ℝ) ^ (n + 1) * (Nat.factorial (n + 1) : ℝ)) := by
  rw [← gamma_half_factorial (n + 1), Real.Gamma_eq_integral (by positivity), ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have hexp : ((n + 1 : ℕ) : ℝ) + 1 / 2 - 1 = (n : ℝ) + 1 / 2 := by push_cast; ring
  dsimp only
  rw [hexp, Real.rpow_add ht', Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  unfold density
  ring

end HermiteDensity
