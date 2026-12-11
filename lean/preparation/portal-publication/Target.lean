import Mathlib

def wishpool_target_prop : Prop :=
  let hermiteMoment : ℕ → ℝ := fun n =>
    if n % 2 = 0 then
      (Nat.factorial n : ℝ) /
        ((4 : ℝ) ^ (n / 2) * (Nat.factorial (n / 2) : ℝ))
    else 0
  let hermiteSeries : PowerSeries ℝ := PowerSeries.mk hermiteMoment
  let expSeries : PowerSeries ℝ :=
    Real.exp 1 • (PowerSeries.exp ℝ).subst (hermiteSeries - 1)
  let expHermite : Polynomial ℝ →ₗ[ℝ] ℝ :=
    (Polynomial.basisMonomials ℝ).constr ℝ
      (fun n => PowerSeries.coeff n expSeries)
  ∀ p : Polynomial ℝ, p ≠ 0 → 0 < expHermite (p ^ 2)
