import HermiteDensity
import HermiteSeriesBridge

open MeasureTheory Set intervalIntegral

namespace HermiteDensity

theorem continuous_density : Continuous density := by
  unfold density
  fun_prop

theorem cell_mass_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < (∫ x in a..b, density x) ∧ (∫ x in a..b, density x) ≤ b - a := by
  have hcont : IntervalIntegrable density volume a b :=
    continuous_density.intervalIntegrable a b
  have hpos : 0 < (∫ x in a..b, density x) :=
    intervalIntegral_pos_of_pos_on hcont (fun _ hx => density_pos (ha.trans_lt hx.1)) hab
  have hle := integral_mono_on hab.le hcont
    (continuous_const.intervalIntegrable a b) (g := fun _ => (1 : ℝ))
    (fun x hx => (density_lt_one x (ha.trans hx.1)).le)
  exact ⟨hpos, by simpa using hle⟩

theorem cell_error {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (n : ℕ) :
    let mass := ∫ x in a..b, density x
    |(∫ x in a..b, x ^ n * density x) - (∫ x in a..(a + mass), x ^ n)| ≤
      (b ^ n - a ^ n) * (b - a) := by
  dsimp only
  let mass := ∫ x in a..b, density x
  obtain ⟨hm₀, hmle⟩ := cell_mass_bounds ha hab
  have hsplit₀ : a ≤ a + mass := by dsimp [mass]; linarith
  have hsplit₁ : a + mass ≤ b := by dsimp [mass]; linarith
  have hcont : Continuous fun x => x ^ n * density x := (continuous_id.pow n).mul continuous_density
  have hweighted_lower : a ^ n * mass ≤ ∫ x in a..b, x ^ n * density x := by
    dsimp [mass]
    rw [← intervalIntegral.integral_const_mul]
    apply integral_mono_on hab.le
      ((continuous_const.mul continuous_density).intervalIntegrable a b)
      (hcont.intervalIntegrable a b)
    intro x hx
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hx.1 n) (density_nonneg x)
  have hweighted_upper : (∫ x in a..b, x ^ n * density x) ≤ b ^ n * mass := by
    dsimp [mass]
    rw [← intervalIntegral.integral_const_mul]
    apply integral_mono_on hab.le (hcont.intervalIntegrable a b)
      ((continuous_const.mul continuous_density).intervalIntegrable a b)
    intro x hx
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha.trans hx.1) hx.2 n) (density_nonneg x)
  have hunweighted_lower : a ^ n * mass ≤ ∫ x in a..(a + mass), x ^ n := by
    have h := integral_mono_on (μ := volume) hsplit₀ (continuous_const.intervalIntegrable a (a + mass))
      ((continuous_id.pow n).intervalIntegrable a (a + mass))
      (f := fun _ : ℝ => a ^ n) (g := fun x => x ^ n)
      (fun x hx => pow_le_pow_left₀ ha hx.1 n)
    simpa [intervalIntegral.integral_const, mul_comm] using h
  have hunweighted_upper : (∫ x in a..(a + mass), x ^ n) ≤ b ^ n * mass := by
    have h := integral_mono_on (μ := volume) hsplit₀ ((continuous_id.pow n).intervalIntegrable a (a + mass))
      (continuous_const.intervalIntegrable a (a + mass))
      (f := fun x : ℝ => x ^ n) (g := fun _ => b ^ n)
      (fun x hx => pow_le_pow_left₀ (ha.trans hx.1) (hx.2.trans hsplit₁) n)
    simpa [intervalIntegral.integral_const, mul_comm] using h
  change |(∫ x in a..b, x ^ n * density x) - (∫ x in a..(a + mass), x ^ n)| ≤ _
  calc
    _ ≤ (b ^ n - a ^ n) * mass := by
      rw [abs_le]
      constructor <;> linarith [sub_mul (b ^ n) (a ^ n) mass]
    _ ≤ (b ^ n - a ^ n) * (b - a) :=
      mul_le_mul_of_nonneg_left hmle (sub_nonneg.mpr (pow_le_pow_left₀ ha hab.le n))

noncomputable def grid (width : ℝ) (j : ℕ) : ℝ := width * j

theorem grid_nonneg {width : ℝ} (hw : 0 ≤ width) (j : ℕ) :
    0 ≤ grid width j := by unfold grid; positivity

theorem grid_step (width : ℝ) (j : ℕ) :
    grid width (j + 1) = grid width j + width := by
  unfold grid
  push_cast
  ring

theorem grid_strictMono {width : ℝ} (hw : 0 < width) : StrictMono (grid width) := by
  intro a b hab
  unfold grid
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hab) hw

noncomputable def gridIntervals (width : ℝ) : ℕ → List (ℝ × ℝ)
  | 0 => []
  | j + 1 =>
      (grid width j, grid width j + ∫ t in grid width j..grid width (j + 1), density t) ::
        gridIntervals width j

theorem gridIntervals_valid {width : ℝ} (hw : 0 < width) (count : ℕ) :
    HermiteAtoms.ValidIntervals (gridIntervals width count) ∧
      ∀ p ∈ gridIntervals width count, p.2 ≤ grid width count := by
  induction count with
  | zero => simp [gridIntervals, HermiteAtoms.ValidIntervals]
  | succ count ih =>
    let a := grid width count
    let b := grid width (count + 1)
    have hab : a < b := grid_strictMono hw (Nat.lt_succ_self count)
    have ha : 0 ≤ a := grid_nonneg hw.le count
    obtain ⟨hm₀, hm₁⟩ := cell_mass_bounds ha hab
    let m := ∫ t in a..b, density t
    have hend : a + m ≤ b := by dsimp [m]; linarith
    constructor
    · change 0 ≤ a ∧ a < a + m ∧ (∀ p ∈ gridIntervals width count, p.2 ≤ a) ∧
        HermiteAtoms.ValidIntervals (gridIntervals width count)
      exact ⟨ha, by dsimp [m]; linarith, ih.2, ih.1⟩
    · intro p hp
      change p ∈ (a, a + m) :: gridIntervals width count at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hend
      · exact (ih.2 p hp).trans hab.le

noncomputable def intervalPowers (intervals : List (ℝ × ℝ)) (n : ℕ) : ℝ :=
  (intervals.map fun p => ∫ t in p.1..p.2, t ^ n).sum

theorem grid_error {width : ℝ} (hw : 0 < width) (count n : ℕ) :
    |(∫ t in (0 : ℝ)..grid width count, t ^ n * density t) -
      intervalPowers (gridIntervals width count) n| ≤
      ((grid width count) ^ n - (0 : ℝ) ^ n) * width := by
  induction count with
  | zero => simp [grid, gridIntervals, intervalPowers]
  | succ count ih =>
    let a := grid width count
    let b := grid width (count + 1)
    have hstep : b = a + width := grid_step width count
    have ha : 0 ≤ a := grid_nonneg hw.le count
    have hab : a < b := grid_strictMono hw (Nat.lt_succ_self count)
    have hcont : Continuous fun t => t ^ n * density t := (continuous_id.pow n).mul continuous_density
    have hcell := cell_error ha hab n
    dsimp only at hcell
    let mass := ∫ t in a..b, density t
    let A := ∫ t in (0 : ℝ)..a, t ^ n * density t
    let B := ∫ t in a..b, t ^ n * density t
    let C := ∫ t in a..(a + mass), t ^ n
    let D := intervalPowers (gridIntervals width count) n
    change |(∫ t in (0 : ℝ)..b, t ^ n * density t) - (C + D)| ≤ (b ^ n - 0 ^ n) * width
    rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable 0 a)
       (hcont.intervalIntegrable a b)]
    change |A + B - (C + D)| ≤ _
    have hcell' : |B - C| ≤ (b ^ n - a ^ n) * width := by
      convert hcell using 1
      rw [show b - a = width by linarith]
    calc
      _ = |(A - D) + (B - C)| := by congr 1; ring
      _ ≤ |A - D| + |B - C| := abs_add_le ..
      _ ≤ (a ^ n - 0 ^ n) * width + (b ^ n - a ^ n) * width := add_le_add ih hcell'
      _ = _ := by ring

end HermiteDensity
