import HermiteMesh

open MeasureTheory Set intervalIntegral PowerSeries Filter
open scoped PowerSeries

namespace HermiteDensity

noncomputable def momentInput (moments : ℕ → ℝ) : PowerSeries ℝ :=
  mk fun n => if n = 0 then 0 else moments (n - 1)

noncomputable def momentExponential (moments : ℕ → ℝ) : PowerSeries ℝ :=
  (exp ℝ).subst (momentInput moments)

theorem momentInput_zero (moments : ℕ → ℝ) : constantCoeff (momentInput moments) = 0 := by
  simp [momentInput]

theorem coeff_derivative_momentInput (moments : ℕ → ℝ) (n : ℕ) :
    coeff n (d⁄dX (momentInput moments)) = moments n * ((n : ℝ) + 1) := by
  simp [momentInput, coeff_derivative]

theorem coeff_momentExponential_tendsto {T : Type*} {l : Filter T} (seq : T → ℕ → ℝ)
    (moments : ℕ → ℝ) (h : ∀ n, Tendsto (fun j => seq j n) l (nhds (moments n))) :
    ∀ n, Tendsto (fun j => coeff n (momentExponential (seq j))) l
      (nhds (coeff n (momentExponential moments))) := by
  apply HermiteAtoms.tendsto_coeff_of_derivative_recursion _
    (fun j => d⁄dX (momentInput (seq j))) _ (d⁄dX (momentInput moments))
  · simp only [momentExponential, HermiteAtoms.constantCoeff_exponential _ (momentInput_zero _)]
    exact tendsto_const_nhds
  · intro j
    exact HermiteAtoms.derivative_exponential _ (momentInput_zero (seq j))
  · exact HermiteAtoms.derivative_exponential _ (momentInput_zero moments)
  · intro n
    simp only [coeff_derivative_momentInput]
    exact (h n).mul_const _

theorem coeff_derivativeMoments_eq_powers (intervals : List (ℝ × ℝ)) (n : ℕ) :
    coeff n (HermiteAtoms.derivativeMoments intervals) = intervalPowers intervals n * ((n : ℝ) + 1) := by
  rw [HermiteAtoms.coeff_derivativeMoments]
  induction intervals with
  | nil => simp [intervalPowers]
  | cons p ps ih =>
    change p.2 ^ (n + 1) - p.1 ^ (n + 1) +
      (ps.map fun p => p.2 ^ (n + 1) - p.1 ^ (n + 1)).sum =
      ((∫ x in p.1..p.2, x ^ n) + intervalPowers ps n) * ((n : ℝ) + 1)
    rw [add_mul, ← ih, integral_pow, div_mul_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]

theorem intervalsSeries_eq_exponential (intervals : List (ℝ × ℝ)) :
    HermiteAtoms.intervalsSeries intervals = momentExponential (intervalPowers intervals) := by
  apply HermiteAtoms.same_of_deriv _ _ (HermiteAtoms.derivativeMoments intervals)
  · rw [HermiteAtoms.constantCoeff_intervalsSeries]
    exact (HermiteAtoms.constantCoeff_exponential _ (momentInput_zero _)).symm
  · exact HermiteAtoms.derivative_intervalsSeries intervals
  · have hrates : d⁄dX (momentInput (intervalPowers intervals)) =
        HermiteAtoms.derivativeMoments intervals := by
      ext n
      rw [coeff_derivative_momentInput, coeff_derivativeMoments_eq_powers]
    rw [← hrates]
    exact HermiteAtoms.derivative_exponential _ (momentInput_zero _)

theorem tendsto_evenFunctional {T : Type*} {l : Filter T} (seq : T → PowerSeries ℝ)
    (f : PowerSeries ℝ) (h : ∀ n, Tendsto (fun j => coeff n (seq j)) l (nhds (coeff n f)))
    (q : Polynomial ℝ) :
    Tendsto (fun j => HermiteAtoms.evenFunctional (seq j) q) l
      (nhds (HermiteAtoms.evenFunctional f q)) := by
  simp only [HermiteAtoms.evenFunctional, Module.Basis.constr_apply, Finsupp.sum]
  apply tendsto_finsetSum
  intro n _
  by_cases hn : n % 2 = 0
  · simpa only [ite_eq_left hn, smul_eq_mul] using (h (n / 2)).const_mul _
  · simp only [ite_eq_right hn, smul_zero]
    exact tendsto_const_nhds

noncomputable def boundedMoment (R : ℝ) (n : ℕ) : ℝ := ∫ t in (0 : ℝ)..R, t ^ n * density t

noncomputable def cellWidth (R : ℝ) (j : ℕ) : ℝ := R / ((j : ℝ) + 1)

theorem grid_cellWidth (R : ℝ) (j : ℕ) : grid (cellWidth R j) (j + 1) = R := by
  unfold grid cellWidth
  push_cast
  exact div_mul_cancel₀ _ (by positivity)

theorem tendsto_grid_moments (R : ℝ) (hR : 0 < R) (n : ℕ) :
    Tendsto (fun j : ℕ => intervalPowers (gridIntervals (cellWidth R j) (j + 1)) n)
      atTop (nhds (boundedMoment R n)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  have hw : Tendsto (cellWidth R) atTop (nhds (0 : ℝ)) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R
    rw [mul_zero] at h
    exact h.congr (fun j => (div_eq_mul_one_div R ((j : ℝ) + 1)).symm)
  have hb : Tendsto (fun j => (R ^ n - (0 : ℝ) ^ n) * cellWidth R j) atTop (nhds 0) := by
    simpa only [mul_zero] using hw.const_mul (R ^ n - (0 : ℝ) ^ n)
  apply squeeze_zero (fun _ => dist_nonneg) _ hb
  intro j
  have hpos : 0 < cellWidth R j := by unfold cellWidth; positivity
  have h := grid_error hpos (j + 1) n
  rw [grid_cellWidth] at h
  rw [dist_comm, Real.dist_eq]
  exact h

theorem bounded_moment_nonneg (R : ℝ) (hR : 0 < R) (q : Polynomial ℝ) :
    0 ≤ HermiteAtoms.evenFunctional (momentExponential (boundedMoment R)) (q ^ 2) := by
  let intervals := fun j : ℕ => gridIntervals (cellWidth R j) (j + 1)
  have hcoeff := coeff_momentExponential_tendsto (fun j => intervalPowers (intervals j))
    (boundedMoment R) (tendsto_grid_moments R hR)
  have hlim := tendsto_evenFunctional _ _ hcoeff (q ^ 2)
  apply ge_of_tendsto hlim
  filter_upwards with j
  rw [← intervalsSeries_eq_exponential]
  have hpos : 0 < cellWidth R j := by unfold cellWidth; positivity
  have hv := gridIntervals_valid hpos (j + 1)
  exact HermiteAtoms.intervalsSeries_nonneg _ hv.1 _ (grid_nonneg hpos.le _) hv.2 q

end HermiteDensity
