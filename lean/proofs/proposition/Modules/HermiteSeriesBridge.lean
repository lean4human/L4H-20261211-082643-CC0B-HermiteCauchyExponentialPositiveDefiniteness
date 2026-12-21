import HermiteAtoms

open PowerSeries
open scoped PowerSeries

namespace HermiteAtoms

theorem derivative_denominator (t : ℝ) : d⁄dX (denominator t) = -C t := by
  simp [denominator, Derivation.leibniz, smul_eq_mul]

theorem derivative_geom (t : ℝ) : d⁄dX (geom t) = C t * geom t ^ 2 := by
  have h := congrArg (fun f : PowerSeries ℝ => d⁄dX f) (denominator_mul_geom t)
  simp only [Derivation.leibniz, smul_eq_mul, derivative_one, derivative_denominator] at h
  have hmul : denominator t * d⁄dX (geom t) = C t * geom t := by
    linear_combination h
  calc
    _ = (denominator t * geom t) * d⁄dX (geom t) := by rw [denominator_mul_geom, one_mul]
    _ = geom t * (denominator t * d⁄dX (geom t)) := by ring
    _ = _ := by rw [hmul]; ring

noncomputable def derivativeMomentSeries (u v : ℝ) : PowerSeries ℝ :=
  C v * geom v - C u * geom u

theorem derivative_intervalFactor (u v : ℝ) :
    d⁄dX (intervalFactor u v) = intervalFactor u v * derivativeMomentSeries u v := by
  simp only [intervalFactor, derivativeMomentSeries, Derivation.leibniz, smul_eq_mul,
    derivative_denominator, derivative_geom]
  rw [show denominator u * geom v * (C v * geom v - C u * geom u) =
      denominator u * (C v * geom v ^ 2) - (C u * geom v) * (denominator u * geom u) by ring]
  rw [denominator_mul_geom]
  ring

noncomputable def derivativeMoments (intervals : List (ℝ × ℝ)) : PowerSeries ℝ :=
  (intervals.map fun p => derivativeMomentSeries p.1 p.2).sum

theorem derivative_intervalsSeries (intervals : List (ℝ × ℝ)) :
    d⁄dX (intervalsSeries intervals) = intervalsSeries intervals * derivativeMoments intervals := by
  induction intervals with
  | nil => simp [intervalsSeries, derivativeMoments]
  | cons p ps ih =>
    change d⁄dX (intervalFactor p.1 p.2 * intervalsSeries ps) =
      (intervalFactor p.1 p.2 * intervalsSeries ps) *
        (derivativeMomentSeries p.1 p.2 + derivativeMoments ps)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_intervalFactor, ih]
    ring

theorem constantCoeff_intervalsSeries (intervals : List (ℝ × ℝ)) :
    constantCoeff (intervalsSeries intervals) = 1 := by
  induction intervals with
  | nil => simp [intervalsSeries]
  | cons p ps ih =>
    change constantCoeff (intervalFactor p.1 p.2 * intervalsSeries ps) = 1
    rw [map_mul, ih, mul_one]
    simp [intervalFactor, denominator, geom]

theorem coeff_derivativeMoments (intervals : List (ℝ × ℝ)) (n : ℕ) :
    coeff n (derivativeMoments intervals) =
      (intervals.map fun p => p.2 ^ (n + 1) - p.1 ^ (n + 1)).sum := by
  induction intervals with
  | nil => simp [derivativeMoments]
  | cons p ps ih =>
    change coeff n (derivativeMomentSeries p.1 p.2 + derivativeMoments ps) = _
    simp only [map_add, ih, derivativeMomentSeries, map_sub, coeff_C_mul, geom, coeff_mk,
      List.map_cons, List.sum_cons]
    rw [pow_succ, pow_succ]
    ring

theorem same_of_deriv (f g a : PowerSeries ℝ) (h₀ : constantCoeff f = constantCoeff g)
    (hf : d⁄dX f = f * a) (hg : d⁄dX g = g * a) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h₀
    | succ n =>
      have hmul : coeff n (f * a) = coeff n (g * a) := by
        simp only [coeff_mul]
        apply Finset.sum_congr rfl
        intro pair hp
        rw [ih pair.1 (by have hpair := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]
      rw [← hf, ← hg, coeff_derivative, coeff_derivative] at hmul
      exact mul_right_cancel₀ (by positivity) hmul

theorem derivative_exponential (a : PowerSeries ℝ) (ha : constantCoeff a = 0) :
    d⁄dX ((exp ℝ).subst a) = (exp ℝ).subst a * d⁄dX a := by
  rw [derivative_subst (.of_constantCoeff_zero ha), derivative_exp]

theorem constantCoeff_exponential (a : PowerSeries ℝ) (ha : constantCoeff a = 0) :
    constantCoeff ((exp ℝ).subst a) = 1 := by
  change MvPowerSeries.constantCoeff ((exp ℝ).subst a) = 1
  rw [constantCoeff_subst_of_constantCoeff_zero ha, constantCoeff_exp, map_one]

theorem coeff_step (f a : PowerSeries ℝ) (hf : d⁄dX f = f * a) (n : ℕ) :
    coeff (n + 1) f = coeff n (f * a) / ((n : ℝ) + 1) := by
  apply (eq_div_iff (by positivity : (n : ℝ) + 1 ≠ 0)).2
  rw [← hf, coeff_derivative]

open Filter

theorem tendsto_coeff_of_derivative_recursion {A : Type*} {l : Filter A}
    (seq rates : A → PowerSeries ℝ) (f a : PowerSeries ℝ)
    (hinit : Tendsto (fun j => constantCoeff (seq j)) l (nhds (constantCoeff f)))
    (hseq : ∀ j, d⁄dX (seq j) = seq j * rates j)
    (hf : d⁄dX f = f * a)
    (hcoeff : ∀ n, Tendsto (fun j => coeff n (rates j)) l (nhds (coeff n a))) :
    ∀ n, Tendsto (fun j => coeff n (seq j)) l (nhds (coeff n f)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using hinit
    | succ n =>
      have hmul : Tendsto (fun j => coeff n (seq j * rates j)) l (nhds (coeff n (f * a))) := by
        simp only [coeff_mul]
        apply tendsto_finsetSum
        intro pair hp
        have hpair := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        exact (ih pair.1 (by omega)).mul (hcoeff pair.2)
      rw [coeff_step f a hf n]
      refine (hmul.div_const ((n : ℝ) + 1)).congr (fun j => ?_)
      exact (coeff_step (seq j) (rates j) (hseq j) n).symm

end HermiteAtoms
