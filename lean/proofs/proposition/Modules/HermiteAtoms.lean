import Mathlib

open PowerSeries

namespace HermiteAtoms

noncomputable def geom (t : ℝ) : PowerSeries ℝ := mk fun n => t ^ n

noncomputable def denominator (t : ℝ) : PowerSeries ℝ := 1 - C t * X

noncomputable def intervalFactor (u v : ℝ) : PowerSeries ℝ :=
  denominator u * geom v

theorem denominator_mul_geom (t : ℝ) : denominator t * geom t = 1 := by
  have h := congrArg (rescale t) (mk_one_mul_one_sub_eq_one ℝ)
  simpa [rescale_mk, rescale_X, geom, denominator, mul_comm] using h

theorem split_geom (t u v : ℝ) (htv : t < v) :
    geom t * intervalFactor u v =
      C ((u - t) / (v - t)) * geom t + C ((v - u) / (v - t)) * geom v := by
  let a := (u - t) / (v - t)
  let b := (v - u) / (v - t)
  have hv : v - t ≠ 0 := ne_of_gt (sub_pos.mpr htv)
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp
    ring
  have huv : a * v + b * t = u := by
    dsimp [a, b]
    field_simp
    ring
  have habC : C a + C b = (1 : PowerSeries ℝ) := by rw [← map_add, hab, map_one]
  have huvC : C a * C v + C b * C t = C u := by rw [← map_mul, ← map_mul, ← map_add, huv]
  have denom : C a * denominator v + C b * denominator t = denominator u := by
    unfold denominator
    linear_combination habC - X * huvC
  change geom t * (denominator u * geom v) = C a * geom t + C b * geom v
  rw [← denom]
  calc
    _ = (C a * geom t) * (denominator v * geom v) +
        (C b * geom v) * (denominator t * geom t) := by ring
    _ = _ := by rw [denominator_mul_geom, denominator_mul_geom, mul_one, mul_one]

def ValidIntervals : List (ℝ × ℝ) → Prop
  | [] => True
  | (u,v) :: tail => 0 ≤ u ∧ u < v ∧ (∀ p ∈ tail, p.2 ≤ u) ∧ ValidIntervals tail

noncomputable def intervalsSeries (intervals : List (ℝ × ℝ)) : PowerSeries ℝ :=
  (intervals.map fun p => intervalFactor p.1 p.2).prod

noncomputable def atomicSeries (atoms : List (ℝ × ℝ)) : PowerSeries ℝ :=
  (atoms.map fun p => C p.2 * geom p.1).sum

noncomputable def splitAtoms (u v : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | (t,w) :: atoms =>
      (t, w * ((u - t) / (v - t))) :: (v, w * ((v - u) / (v - t))) :: splitAtoms u v atoms

theorem atomicSeries_split (u v : ℝ) (huv : u < v) (atoms : List (ℝ × ℝ))
    (ht : ∀ p ∈ atoms, p.1 ≤ u) :
    atomicSeries (splitAtoms u v atoms) = atomicSeries atoms * intervalFactor u v := by
  induction atoms with
  | nil => simp [atomicSeries, splitAtoms]
  | cons p ps ih =>
    rcases p with ⟨t,w⟩
    have htv : t < v := (ht (t,w) (by simp)).trans_lt huv
    have ht' : ∀ p ∈ ps, p.1 ≤ u := fun p hp => ht p (by simp [hp])
    change C (w * ((u - t) / (v - t))) * geom t +
      (C (w * ((v - u) / (v - t))) * geom v + atomicSeries (splitAtoms u v ps)) =
      (C w * geom t + atomicSeries ps) * intervalFactor u v
    rw [ih ht']
    rw [add_mul, mul_assoc, split_geom t u v htv, mul_add, map_mul, map_mul]
    ring

theorem splitAtoms_bounds (u v : ℝ) (huv : u < v) (atoms : List (ℝ × ℝ))
    (ht : ∀ p ∈ atoms, 0 ≤ p.1 ∧ p.1 ≤ u ∧ 0 ≤ p.2)
    (p : ℝ × ℝ) (hp : p ∈ splitAtoms u v atoms) :
    0 ≤ p.1 ∧ p.1 ≤ v ∧ 0 ≤ p.2 := by
  induction atoms with
  | nil => simp [splitAtoms] at hp
  | cons a ps ih =>
    rcases a with ⟨t,w⟩
    obtain ⟨ht₀, htu, hw⟩ := ht (t,w) (by simp)
    have hv := htu.trans_lt huv
    simp only [splitAtoms, List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact ⟨ht₀, hv.le, mul_nonneg hw (div_nonneg (sub_nonneg.mpr htu) (sub_pos.mpr hv).le)⟩
    · exact ⟨ht₀.trans hv.le, le_rfl,
        mul_nonneg hw (div_nonneg (sub_pos.mpr huv).le (sub_pos.mpr hv).le)⟩
    · exact ih (fun p hp => ht p (by simp [hp])) hp

theorem intervalsSeries_atomic (intervals : List (ℝ × ℝ)) (h : ValidIntervals intervals)
    (B : ℝ) (hB : 0 ≤ B) (upper : ∀ p ∈ intervals, p.2 ≤ B) :
    ∃ atoms : List (ℝ × ℝ), (∀ p ∈ atoms, 0 ≤ p.1 ∧ p.1 ≤ B ∧ 0 ≤ p.2) ∧
      intervalsSeries intervals = atomicSeries atoms := by
  induction intervals generalizing B with
  | nil =>
    refine ⟨[(0,1)], by simpa using hB, ?_⟩
    have hgeom : geom 0 = 1 := by
      ext n
      cases n <;> simp [geom]
    simp [intervalsSeries, atomicSeries, hgeom]
  | cons head tail ih =>
    rcases head with ⟨u,v⟩
    obtain ⟨hu, huv, htail, hvalid⟩ := h
    obtain ⟨atoms, hbound, heq⟩ := ih hvalid u hu htail
    refine ⟨splitAtoms u v atoms, ?_, ?_⟩
    · intro p hp
      obtain ⟨h₁,h₂,h₃⟩ := splitAtoms_bounds u v huv atoms hbound p hp
      exact ⟨h₁, h₂.trans (upper (u,v) (by simp)), h₃⟩
    · rw [atomicSeries_split u v huv atoms (fun p hp => (hbound p hp).2.1)]
      simp only [intervalsSeries, List.map_cons, List.prod_cons]
      rw [← intervalsSeries, heq, mul_comm]

noncomputable def evenFunctional (f : PowerSeries ℝ) : Polynomial ℝ →ₗ[ℝ] ℝ :=
  (Polynomial.basisMonomials ℝ).constr ℝ fun n =>
    if n % 2 = 0 then coeff (n / 2) f else 0

noncomputable def atomFunctional (t w : ℝ) : Polynomial ℝ →ₗ[ℝ] ℝ :=
  (w / 2) • ((Polynomial.aeval (Real.sqrt t)).toLinearMap +
    (Polynomial.aeval (-Real.sqrt t)).toLinearMap)

theorem evenFunctional_add (f g : PowerSeries ℝ) :
    evenFunctional (f + g) = evenFunctional f + evenFunctional g := by
  apply (Polynomial.basisMonomials ℝ).ext
  intro n
  simp only [evenFunctional, LinearMap.add_apply, Module.Basis.constr_basis, map_add]
  split <;> simp

theorem evenFunctional_zero : evenFunctional 0 = 0 := by
  apply (Polynomial.basisMonomials ℝ).ext
  intro n
  simp only [evenFunctional, Module.Basis.constr_basis, map_zero, ite_self,
    LinearMap.zero_apply]

theorem evenFunctional_atom (t w : ℝ) (ht : 0 ≤ t) :
    evenFunctional (C w * geom t) = atomFunctional t w := by
  apply (Polynomial.basisMonomials ℝ).ext
  intro n
  simp only [evenFunctional, Module.Basis.constr_basis, coeff_C_mul, geom, coeff_mk,
    atomFunctional, LinearMap.smul_apply, LinearMap.add_apply, AlgHom.toLinearMap_apply,
    smul_eq_mul]
  have hbasis : Polynomial.basisMonomials ℝ n = (Polynomial.X : Polynomial ℝ) ^ n := by
    change Polynomial.monomial n 1 = _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  simp only [hbasis, map_pow, Polynomial.aeval_X]
  have hs := Real.sq_sqrt ht
  by_cases parity : n % 2 = 0
  · rw [ite_eq_left parity]
    have heven : n = (n / 2) * 2 := by omega
    have hpos : Real.sqrt t ^ n = t ^ (n / 2) := by
      conv_lhs => rw [heven, Nat.mul_comm, pow_mul, hs]
    have hneg : (-Real.sqrt t) ^ n = t ^ (n / 2) := by
      conv_lhs => rw [heven, Nat.mul_comm, pow_mul, neg_sq, hs]
    rw [hpos, hneg]
    ring
  · rw [ite_eq_right parity]
    have hodd : n = (n / 2) * 2 + 1 := by omega
    have hpos : Real.sqrt t ^ n = t ^ (n / 2) * Real.sqrt t := by
      conv_lhs => rw [hodd, pow_succ, Nat.mul_comm (n / 2) 2, pow_mul, hs]
    have hneg : (-Real.sqrt t) ^ n = t ^ (n / 2) * -Real.sqrt t := by
      conv_lhs => rw [hodd, pow_succ, Nat.mul_comm (n / 2) 2, pow_mul, neg_sq, hs]
    rw [hpos, hneg]
    ring

theorem atomicSeries_nonneg (atoms : List (ℝ × ℝ))
    (ha : ∀ p ∈ atoms, 0 ≤ p.1 ∧ 0 ≤ p.2) (q : Polynomial ℝ) :
    0 ≤ evenFunctional (atomicSeries atoms) (q ^ 2) := by
  induction atoms with
  | nil =>
    change 0 ≤ evenFunctional 0 (q ^ 2)
    rw [evenFunctional_zero, LinearMap.zero_apply]
  | cons p ps ih =>
    obtain ⟨ht, hw⟩ := ha p (by simp)
    have ht' : ∀ p ∈ ps, 0 ≤ p.1 ∧ 0 ≤ p.2 := fun p hp => ha p (by simp [hp])
    change 0 ≤ evenFunctional (C p.2 * geom p.1 + atomicSeries ps) (q ^ 2)
    rw [evenFunctional_add, LinearMap.add_apply, evenFunctional_atom p.1 p.2 ht]
    apply add_nonneg _ (ih ht')
    simp only [atomFunctional, LinearMap.smul_apply, LinearMap.add_apply,
      AlgHom.toLinearMap_apply, map_pow, smul_eq_mul]
    positivity

theorem intervalsSeries_nonneg (intervals : List (ℝ × ℝ))
    (h : ValidIntervals intervals) (B : ℝ) (hB : 0 ≤ B)
    (upper : ∀ p ∈ intervals, p.2 ≤ B) (q : Polynomial ℝ) :
    0 ≤ evenFunctional (intervalsSeries intervals) (q ^ 2) := by
  obtain ⟨atoms, hbounds, heq⟩ := intervalsSeries_atomic intervals h B hB upper
  rw [heq]
  exact atomicSeries_nonneg atoms (fun p hp => ⟨(hbounds p hp).1, (hbounds p hp).2.2⟩) q

end HermiteAtoms
