import Mathlib

open Polynomial

theorem left_mul_annihilates_of_square_zero
    (functional : Polynomial ℝ →ₗ[ℝ] ℝ)
    (nonneg : ∀ q, 0 ≤ functional (q ^ 2))
    {p : Polynomial ℝ} (zero : functional (p ^ 2) = 0)
    (q : Polynomial ℝ) : functional (p * q) = 0 := by
  by_contra nonzero
  let scale : ℝ := (functional (q ^ 2) + 1) / (2 * functional (p * q))
  have scale_mul : scale * (2 * functional (p * q)) = functional (q ^ 2) + 1 := by
    dsimp [scale]
    field_simp
  have expansion : (q - scale • p) ^ 2 =
      q ^ 2 - (2 * scale) • (p * q) + (scale ^ 2) • (p ^ 2) := by
    simp only [smul_eq_C_mul, map_mul, map_ofNat, map_pow]
    ring
  have bound := nonneg (q - scale • p)
  rw [expansion, map_add, map_sub, LinearMap.map_smul, LinearMap.map_smul, zero] at bound
  simp only [smul_eq_mul, mul_zero, add_zero] at bound
  nlinarith

theorem exists_geometric_bound_of_annihilator
    (functional : Polynomial ℝ →ₗ[ℝ] ℝ)
    {p : Polynomial ℝ} (nonzero : p ≠ 0)
    (annihilates : ∀ q, functional (p * q) = 0) :
    ∃ bound : ℝ, 1 ≤ bound ∧
      ∀ n : ℕ, |functional (X ^ n)| ≤ bound ^ (n + 1) := by
  classical
  let degree := p.natDegree
  let recurrence : ℕ → ℝ := fun i => -(p.coeff i) / p.leadingCoeff
  let moment : ℕ → ℝ := fun n => functional (X ^ n)
  let bound := 1 + (∑ i ∈ Finset.range degree, |recurrence i|) +
    ∑ i ∈ Finset.range degree, |moment i|
  have recurrence_nonneg : 0 ≤ ∑ i ∈ Finset.range degree, |recurrence i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have moment_nonneg : 0 ≤ ∑ i ∈ Finset.range degree, |moment i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have bound_one : 1 ≤ bound := by dsimp [bound]; linarith
  have bound_nonneg : 0 ≤ bound := by linarith
  have recur_le : ∑ i ∈ Finset.range degree, |recurrence i| ≤ bound := by
    dsimp [bound]
    linarith
  have moment_le : ∑ i ∈ Finset.range degree, |moment i| ≤ bound := by
    dsimp [bound]
    linarith
  have coefficient_nonzero : p.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr nonzero
  have recurrence_eq (k : ℕ) :
      moment (degree + k) =
        ∑ i ∈ Finset.range degree, recurrence i * moment (i + k) := by
    have expanded : p * X ^ k =
        (∑ i ∈ Finset.range degree, C (p.coeff i) * X ^ (i + k)) +
        C p.leadingCoeff * X ^ (degree + k) := by
      conv_lhs => rw [as_sum_range_C_mul_X_pow p]
      change (∑ i ∈ Finset.range (degree + 1), C (p.coeff i) * X ^ i) * X ^ k = _
      rw [Finset.sum_range_succ, add_mul, Finset.sum_mul]
      simp only [mul_assoc, ← pow_add]
      rfl
    have equation := annihilates (X ^ k)
    rw [expanded, map_add, map_sum] at equation
    simp only [← smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul] at equation
    change (∑ i ∈ Finset.range degree, p.coeff i * moment (i + k)) +
      p.leadingCoeff * moment (degree + k) = 0 at equation
    apply (mul_left_inj' coefficient_nonzero).mp
    rw [Finset.sum_mul]
    calc
      moment (degree + k) * p.leadingCoeff =
          -(∑ i ∈ Finset.range degree, p.coeff i * moment (i + k)) := by linarith
      _ = ∑ i ∈ Finset.range degree, (recurrence i * moment (i + k)) * p.leadingCoeff := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [recurrence]
        field_simp
  refine ⟨bound, bound_one, ?_⟩
  change ∀ n : ℕ, |moment n| ≤ bound ^ (n + 1)
  intro n
  induction n using Nat.strong_induction_on with
  | h n inductionHypothesis =>
    by_cases small : n < degree
    · calc
        |moment n| ≤ ∑ i ∈ Finset.range degree, |moment i| :=
          Finset.single_le_sum (fun i _ => abs_nonneg (moment i)) (Finset.mem_range.mpr small)
        _ ≤ bound := moment_le
        _ ≤ bound ^ (n + 1) := by
          simpa using (pow_le_pow_right₀ bound_one (show 1 ≤ n + 1 by omega))
    · let k := n - degree
      have split : degree + k = n := by dsimp [k]; omega
      calc
        |moment n| = |∑ i ∈ Finset.range degree, recurrence i * moment (i + k)| := by
          rw [← recurrence_eq, split]
        _ ≤ ∑ i ∈ Finset.range degree, |recurrence i * moment (i + k)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range degree, |recurrence i| * bound ^ n := by
          apply Finset.sum_le_sum
          intro i member
          have i_lt : i < degree := Finset.mem_range.mp member
          have smaller : i + k < n := by omega
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact (inductionHypothesis _ smaller).trans
            (pow_le_pow_right₀ bound_one (by omega))
        _ ≤ bound ^ (n + 1) := by
          rw [← Finset.sum_mul, pow_succ, mul_comm (bound ^ n) bound]
          exact mul_le_mul_of_nonneg_right recur_le (pow_nonneg bound_nonneg _)

theorem strict_of_supergeometric_moments
    (functional : Polynomial ℝ →ₗ[ℝ] ℝ)
    (nonneg : ∀ q, 0 ≤ functional (q ^ 2))
    (growth : ∀ bound : ℝ, 1 ≤ bound →
      ∃ n : ℕ, bound ^ (n + 1) < |functional (X ^ n)|) :
    ∀ p : Polynomial ℝ, p ≠ 0 → 0 < functional (p ^ 2) := by
  intro p nonzero
  by_contra! fails
  have zero := le_antisymm fails (nonneg p)
  obtain ⟨bound, bound_one, all⟩ := exists_geometric_bound_of_annihilator functional nonzero
    (left_mul_annihilates_of_square_zero functional nonneg zero)
  obtain ⟨n, gt⟩ := growth bound bound_one
  exact (not_lt_of_ge (all n)) gt


theorem coeff_le_coeff_exp_subst
    (series : PowerSeries ℝ) (zero : PowerSeries.constantCoeff series = 0)
    (nonneg : ∀ n, 0 ≤ PowerSeries.coeff n series) (n : ℕ) :
    PowerSeries.coeff n series ≤
      PowerSeries.coeff n ((PowerSeries.exp ℝ).subst series) := by
  have subst_ok : PowerSeries.HasSubst series := by
    change IsNilpotent (PowerSeries.constantCoeff series)
    rw [zero]
    exact IsNilpotent.zero
  have pow_nonneg (k : ℕ) : 0 ≤ PowerSeries.coeff n (series ^ k) := by
    rw [PowerSeries.coeff_pow]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ nonneg _
  rw [PowerSeries.coeff_subst' subst_ok]
  calc
    PowerSeries.coeff n series =
        PowerSeries.coeff 1 (PowerSeries.exp ℝ) • PowerSeries.coeff n (series ^ 1) := by
      simp [PowerSeries.coeff_exp]
    _ ≤ _ := by
      refine single_le_finsum 1 (PowerSeries.coeff_subst_finite' subst_ok _ _) fun k ↦ ?_
      rw [PowerSeries.coeff_exp, smul_eq_mul]
      have cast_nonneg : (0 : ℚ) ≤ 1 / (k.factorial : ℚ) := by positivity
      exact mul_nonneg (by
        change (0 : ℝ) ≤ (↑(1 / (k.factorial : ℚ)) : ℝ)
        exact_mod_cast cast_nonneg) (pow_nonneg k)

noncomputable def Hermite.halfMoment (n : ℕ) : ℝ :=
  ((2 * n).factorial : ℝ) / (4 ^ n * n.factorial)

theorem Hermite.halfMoment_succ (n : ℕ) :
    Hermite.halfMoment (n + 1) = ((n : ℝ) + 1 / 2) * Hermite.halfMoment n := by
  unfold Hermite.halfMoment
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
  rw [Nat.factorial_succ, Nat.factorial_succ (2 * n), Nat.factorial_succ n]
  push_cast
  rw [pow_succ]
  have factorial_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have cast_succ_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp
  ring


theorem Hermite.halfMoment_nonneg (n : ℕ) : 0 ≤ Hermite.halfMoment n := by
  unfold Hermite.halfMoment
  positivity

theorem Hermite.halfMoment_ge_half (n : ℕ) : 1 / 2 ≤ Hermite.halfMoment n := by
  induction n with
  | zero => norm_num [Hermite.halfMoment]
  | succ n ih =>
    rw [Hermite.halfMoment_succ]
    rcases n with _ | n
    · norm_num [Hermite.halfMoment]
    · have lower : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 / 2 := by
        have : (0 : ℝ) ≤ n := by positivity
        push_cast
        linarith
      calc
        (1 : ℝ) / 2 ≤ Hermite.halfMoment (n + 1) := ih
        _ ≤ _ := by
          simpa using mul_le_mul_of_nonneg_right lower (Hermite.halfMoment_nonneg (n + 1))

theorem Hermite.halfMoment_growth (bound : ℝ) (bound_one : 1 ≤ bound) :
    ∃ k : ℕ, bound ^ (2 * k + 1) < Hermite.halfMoment k := by
  have bound_pos : 0 < bound := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * bound ^ 5)
  let step : ℝ := 4 * bound ^ 5
  have step_pos : 0 < step := by dsimp [step]; positivity
  have n_pos : 0 < n := by
    have cast_pos : (0 : ℝ) < (n : ℝ) := step_pos.trans hn
    exact_mod_cast cast_pos
  have iterate (j : ℕ) : step ^ j * (1 / 2) ≤ Hermite.halfMoment (n + j) := by
    induction j with
    | zero => simpa using Hermite.halfMoment_ge_half n
    | succ j inductionHypothesis =>
      rw [← Nat.add_assoc, Hermite.halfMoment_succ, pow_succ', mul_assoc]
      have step_le : step ≤ ((n + j : ℕ) : ℝ) + 1 / 2 := by
        push_cast
        have : (0 : ℝ) ≤ j := by positivity
        linarith
      exact mul_le_mul step_le inductionHypothesis (by positivity) (by linarith)
  refine ⟨n + n, lt_of_lt_of_le ?_ (iterate n)⟩
  have expo : 2 * (n + n) + 1 ≤ 5 * n := by omega
  have one_le : (1 : ℝ) ≤ bound ^ (5 * n) := one_le_pow₀ bound_one
  have four_le : (4 : ℝ) ≤ 4 ^ n := by
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) (show 1 ≤ n by omega)
  calc
    bound ^ (2 * (n + n) + 1) ≤ bound ^ (5 * n) := pow_le_pow_right₀ bound_one expo
    _ < 4 ^ n * bound ^ (5 * n) * (1 / 2) := by nlinarith
    _ = step ^ n * (1 / 2) := by simp only [step, mul_pow, pow_mul]



noncomputable def Hermite.moment (n : ℕ) : ℝ :=
  if n % 2 = 0 then
    (Nat.factorial n : ℝ) / ((4 : ℝ) ^ (n / 2) * (Nat.factorial (n / 2) : ℝ))
  else 0

noncomputable def Hermite.centered : PowerSeries ℝ := PowerSeries.mk Hermite.moment - 1

noncomputable def Hermite.exponential : PowerSeries ℝ :=
  Real.exp 1 • (PowerSeries.exp ℝ).subst Hermite.centered

noncomputable def Hermite.functional : Polynomial ℝ →ₗ[ℝ] ℝ :=
  (Polynomial.basisMonomials ℝ).constr ℝ (fun n => PowerSeries.coeff n Hermite.exponential)

theorem Hermite.coeff_centered (n : ℕ) :
    PowerSeries.coeff n Hermite.centered = if n = 0 then 0 else Hermite.moment n := by
  by_cases h : n = 0
  · subst n
    norm_num [Hermite.centered, Hermite.moment, PowerSeries.coeff_one]
  · simp [Hermite.centered, PowerSeries.coeff_one, h]

theorem Hermite.functional_growth (bound : ℝ) (bound_one : 1 ≤ bound) :
    ∃ n : ℕ, bound ^ (n + 1) < |Hermite.functional (X ^ n)| := by
  have zero : PowerSeries.constantCoeff Hermite.centered = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Hermite.coeff_centered]
    simp
  have nonneg (n : ℕ) : 0 ≤ PowerSeries.coeff n Hermite.centered := by
    rw [Hermite.coeff_centered]
    unfold Hermite.moment
    positivity
  obtain ⟨k, grows⟩ := Hermite.halfMoment_growth bound bound_one
  have k_ne : k ≠ 0 := by
    intro hz
    subst k
    norm_num [Hermite.halfMoment] at grows
    linarith
  have coeff_eq : PowerSeries.coeff (2 * k) Hermite.centered = Hermite.halfMoment k := by
    rw [Hermite.coeff_centered, ite_eq_right (by omega)]
    unfold Hermite.moment Hermite.halfMoment
    simp
  have monomial_eval : Hermite.functional (X ^ (2 * k)) =
      PowerSeries.coeff (2 * k) Hermite.exponential := by
    unfold Hermite.functional
    have eq_basis : (X : Polynomial ℝ) ^ (2 * k) = Polynomial.basisMonomials ℝ (2 * k) := by
      exact Polynomial.X_pow_eq_monomial _
    rw [eq_basis]
    exact (Polynomial.basisMonomials ℝ).constr_basis ℝ _ _
  have e_ge : 1 ≤ Real.exp 1 := by simp
  have exp_ge := coeff_le_coeff_exp_subst Hermite.centered zero nonneg (2 * k)
  have exp_nonneg := (nonneg (2 * k)).trans exp_ge
  refine ⟨2 * k, ?_⟩
  calc
    bound ^ (2 * k + 1) < Hermite.halfMoment k := grows
    _ ≤ PowerSeries.coeff (2 * k) ((PowerSeries.exp ℝ).subst Hermite.centered) :=
      coeff_eq ▸ exp_ge
    _ ≤ |Hermite.functional (X ^ (2 * k))| := by
      rw [monomial_eval, Hermite.exponential, PowerSeries.coeff_smul, smul_eq_mul,
        abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) exp_nonneg)]
      simpa using mul_le_mul_of_nonneg_right e_ge exp_nonneg
