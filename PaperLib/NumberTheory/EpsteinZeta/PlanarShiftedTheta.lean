module

public import PaperLib.NumberTheory.EpsteinZeta.ShiftedTheta
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.CosineTheta

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Algebra.Module.ZLattice.Dual

/-!
# Planar Shifted and Charged Theta Functions, Symplectic Self-Duality, and Circumcenters

This module develops the one-dimensional shifted classical Jacobi theta function, symplectic
self-duality for two-dimensional unit-covolume parametrized lattices, parametrized planar shifted
and cosine-charged theta functions with their Poisson summation duality and iterated
one-dimensional factorization, and fundamental-triangle circumcenter coordinates:

1. **1D shifted classical Jacobi theta (`Real.shiftedJacobiTheta`)**: the shifted Gaussian sum
   `∑_{k ∈ ℤ} exp (-π t (k + β)²)` with nonnegativity, `β = 0` reduction to `Real.jacobiTheta₃`,
   evenness, integer periodicity, summability and strict positivity for `t > 0`, Poisson summation
   duality with `Real.jacobiTheta₂Cos`, and differentiability with respect to the shift `β`.
2. **Planar symplectic form and 90-degree rotation (`ZLattice.planarSymplecticForm`,
   `ZLattice.planarRot90`)**: the alternating bilinear form `u 0 * v 1 - u 1 * v 0` on `ℝ²`, its
   realization via the linear isometry `planarRot90`, evaluation in `planarParamBasis`, and the
   exact self-symplectic duality `dual (planarParamLattice x y) = planarRot90 '' planarParamLattice
   x y`.
3. **Planar quadratic form, shifted theta, and charged theta (`ZLattice.planarQuadForm`,
   `ZLattice.planarParamShiftVec`, `ZLattice.planarShiftedTheta`, `ZLattice.planarChargedTheta`)**:
   explicit coordinate formulas matching `shiftedLatticeTheta` and `modulatedLatticeTheta` on
   `planarParamLattice x y`, complex exponential representation, Poisson summation duality between
   `planarShiftedTheta` and `planarChargedTheta`, and iterated factorization into
   `Real.shiftedJacobiTheta`.
4. **Fundamental-triangle circumcenters (`ZLattice.planarTriangleCircumcenterCoords`,
   `ZLattice.hexagonalCircumcenter`)**: explicit lattice coordinates of the circumcenter of the
   fundamental triangle `(0, v₁, v₂)`, specialization to the square and hexagonal lattices, equal
   squared distances to `0`, `v₁`, and `v₂`, and identification of the hexagonal circumcenter theta
   sum with `shiftedLatticeTheta unitTriangularLattice hexagonalCircumcenter`.

## Main declarations

* `Real.shiftedJacobiTheta`: one-dimensional shifted classical Jacobi theta function.
* `Real.shiftedJacobiTheta_eq_rpow_mul_jacobiTheta₂Cos`: 1D Poisson summation duality with
  `Real.jacobiTheta₂Cos`.
* `ZLattice.planarSymplecticForm`, `ZLattice.planarRot90`: planar symplectic form and 90-degree
  rotation linear isometry.
* `ZLattice.dual_planarParamLattice`: dual of `planarParamLattice x y` equals its 90-degree
  rotation.
* `ZLattice.planarQuadForm`, `ZLattice.planarParamShiftVec`, `ZLattice.planarShiftedTheta`,
  `ZLattice.planarChargedTheta`: coordinate planar shifted and charged theta functions.
* `ZLattice.planarShiftedTheta_eq_inv_mul_planarChargedTheta`,
  `ZLattice.planarShiftedTheta_eq_tsum_shiftedJacobiTheta`: planar Poisson summation and iterated
  1D theta factorization.
* `ZLattice.planarTriangleCircumcenterCoords`, `ZLattice.hexagonalCircumcenter`: circumcenter
  coordinates of fundamental triangles and the hexagonal circumcenter.
-/

public section

open scoped Real RealInnerProductSpace

/-! ### Section 1: 1D shifted classical Jacobi theta -/

namespace Real

/-- The one-dimensional shifted classical Jacobi theta function
`∑_{k ∈ ℤ} exp (-π t (k + β)²)`. -/
noncomputable def shiftedJacobiTheta (β t : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-Real.pi * t * ((k : ℝ) + β) ^ 2)

/-- Definitional expansion of `Real.shiftedJacobiTheta`. -/
theorem shiftedJacobiTheta_def (β t : ℝ) :
    shiftedJacobiTheta β t = ∑' k : ℤ, Real.exp (-Real.pi * t * ((k : ℝ) + β) ^ 2) := by
  rfl

/-- `Real.shiftedJacobiTheta` is always nonnegative. -/
theorem shiftedJacobiTheta_nonneg (β t : ℝ) : 0 ≤ shiftedJacobiTheta β t :=
  tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-- At `β = 0`, `Real.shiftedJacobiTheta` reduces to `Real.jacobiTheta₃`. -/
@[simp]
theorem shiftedJacobiTheta_zero (t : ℝ) : shiftedJacobiTheta 0 t = jacobiTheta₃ t := by
  rw [shiftedJacobiTheta_def, jacobiTheta₃_def]
  refine tsum_congr fun k ↦ ?_
  congr 1; ring

/-- `Real.shiftedJacobiTheta` is even in the shift parameter `β`. -/
@[simp]
theorem shiftedJacobiTheta_neg (β t : ℝ) : shiftedJacobiTheta (-β) t = shiftedJacobiTheta β t := by
  let σ : ℤ ≃ ℤ := Equiv.neg ℤ
  rw [shiftedJacobiTheta_def, shiftedJacobiTheta_def]
  conv_rhs => rw [← σ.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  change Real.exp (-Real.pi * t * ((k : ℝ) + -β) ^ 2) =
    Real.exp (-Real.pi * t * (((-k : ℤ) : ℝ) + β) ^ 2)
  congr 1; push_cast; ring

/-- Shifting `β` by an integer leaves `Real.shiftedJacobiTheta` unchanged. -/
theorem shiftedJacobiTheta_add_intCast (β t : ℝ) (m : ℤ) :
    shiftedJacobiTheta (β + m) t = shiftedJacobiTheta β t := by
  let σ : ℤ ≃ ℤ := Equiv.addRight m
  rw [shiftedJacobiTheta_def, shiftedJacobiTheta_def]
  conv_rhs => rw [← σ.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  change Real.exp (-Real.pi * t * ((k : ℝ) + (β + (m : ℝ))) ^ 2) =
    Real.exp (-Real.pi * t * (((k + m : ℤ) : ℝ) + β) ^ 2)
  congr 1; push_cast; ring

/-- `Real.shiftedJacobiTheta · t` is `1`-periodic in the shift parameter. -/
theorem shiftedJacobiTheta_periodic (t : ℝ) :
    Function.Periodic (fun β ↦ shiftedJacobiTheta β t) 1 := by
  intro β
  simpa using shiftedJacobiTheta_add_intCast β t 1

/-- For `t > 0`, the 1D shifted Jacobi theta series is summable for every shift `β`. -/
theorem summable_shiftedJacobiTheta (β : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℤ ↦ Real.exp (-Real.pi * t * ((k : ℝ) + β) ^ 2) := by
  have hdom : Summable fun k : ℤ ↦
      Real.exp (Real.pi * t * β ^ 2) * Real.exp (-Real.pi * (k : ℝ) ^ 2 * (t / 2)) :=
    (summable_exp_neg_pi_mul_sq_int (half_pos ht)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hdom
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ ((k : ℝ) + 2 * β) ^ 2 / 2 := by positivity
  have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
  nlinarith

/-- For `t > 0`, `Real.shiftedJacobiTheta β t` is strictly positive for every `β`. -/
theorem shiftedJacobiTheta_pos (β : ℝ) {t : ℝ} (ht : 0 < t) : 0 < shiftedJacobiTheta β t := by
  rw [shiftedJacobiTheta_def]
  have hle : Real.exp (-Real.pi * t * (((0 : ℤ) : ℝ) + β) ^ 2) ≤
      ∑' k : ℤ, Real.exp (-Real.pi * t * ((k : ℝ) + β) ^ 2) :=
    (summable_shiftedJacobiTheta β ht).le_tsum (0 : ℤ) fun _ _ ↦ (Real.exp_pos _).le
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- **1D shifted Poisson summation**: for `t > 0` and `β ∈ ℝ`,
`shiftedJacobiTheta β t = t ^ (-1/2) * jacobiTheta₂Cos t⁻¹ β`. -/
theorem shiftedJacobiTheta_eq_rpow_mul_jacobiTheta₂Cos (β : ℝ) {t : ℝ} (ht : 0 < t) :
    shiftedJacobiTheta β t = t ^ (-(1 / 2 : ℝ)) * jacobiTheta₂Cos t⁻¹ β := by
  have hpois := jacobiTheta₂Cos_eq_poisson (inv_pos.mpr ht) β
  have hsum : (∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) - β) ^ 2 / t⁻¹)) =
      shiftedJacobiTheta β t := by
    rw [← shiftedJacobiTheta_neg β t, shiftedJacobiTheta_def]
    refine tsum_congr fun n ↦ ?_
    congr 1
    rw [div_inv_eq_mul, sub_eq_add_neg]
    ring
  rw [hsum, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg] at hpois
  rw [hpois, ← mul_assoc, ← Real.rpow_add ht]
  norm_num

/-- Equivalent square-root form of 1D shifted Poisson summation:
`√(t⁻¹) * shiftedJacobiTheta β t⁻¹ = jacobiTheta₂Cos t β` for `t > 0`. -/
theorem sqrt_inv_mul_shiftedJacobiTheta_inv (β : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.sqrt t⁻¹ * shiftedJacobiTheta β t⁻¹ = jacobiTheta₂Cos t β := by
  rw [shiftedJacobiTheta_eq_rpow_mul_jacobiTheta₂Cos β (inv_pos.mpr ht), inv_inv,
    Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add (inv_pos.mpr ht)]
  norm_num

/-- For `t > 0`, `x ↦ shiftedJacobiTheta x t` is differentiable at every `β ∈ ℝ` with derivative
`t ^ (-1/2) * deriv (jacobiTheta₂Cos t⁻¹) β`. -/
theorem hasDerivAt_shiftedJacobiTheta_left (β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ shiftedJacobiTheta x t)
      (t ^ (-(1 / 2 : ℝ)) * deriv (jacobiTheta₂Cos t⁻¹) β) β := by
  have hfun : (fun x ↦ shiftedJacobiTheta x t) =
      fun x ↦ t ^ (-(1 / 2 : ℝ)) * jacobiTheta₂Cos t⁻¹ x := by
    ext x
    exact shiftedJacobiTheta_eq_rpow_mul_jacobiTheta₂Cos x ht
  rw [hfun]
  have hd : HasDerivAt (jacobiTheta₂Cos t⁻¹) (deriv (jacobiTheta₂Cos t⁻¹) β) β :=
    (hasDerivAt_jacobiTheta₂Cos_right (inv_pos.mpr ht) β).differentiableAt.hasDerivAt
  exact hd.const_mul (t ^ (-(1 / 2 : ℝ)))

/-- Derivative of `x ↦ shiftedJacobiTheta x t` with respect to the shift parameter `β` for
`t > 0`. -/
theorem deriv_shiftedJacobiTheta_left (β : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun x ↦ shiftedJacobiTheta x t) β =
      t ^ (-(1 / 2 : ℝ)) * deriv (jacobiTheta₂Cos t⁻¹) β :=
  (hasDerivAt_shiftedJacobiTheta_left β ht).deriv

end Real

/-! ### Section 2: Planar symplectic form, 90-degree rotation, and dual lattice -/

namespace ZLattice

/-- The standard symplectic (determinant) form `u 0 * v 1 - u 1 * v 0` on `ℝ²`. -/
def planarSymplecticForm (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Definitional expansion of `ZLattice.planarSymplecticForm`. -/
theorem planarSymplecticForm_def (u v : EuclideanSpace ℝ (Fin 2)) :
    planarSymplecticForm u v = u 0 * v 1 - u 1 * v 0 := by
  rfl

/-- `ZLattice.planarSymplecticForm` is skew-symmetric. -/
theorem planarSymplecticForm_skew (u v : EuclideanSpace ℝ (Fin 2)) :
    planarSymplecticForm u v = -planarSymplecticForm v u := by
  rw [planarSymplecticForm_def, planarSymplecticForm_def]; ring

/-- `ZLattice.planarSymplecticForm` vanishes on the diagonal. -/
@[simp]
theorem planarSymplecticForm_self (u : EuclideanSpace ℝ (Fin 2)) :
    planarSymplecticForm u u = 0 := by
  rw [planarSymplecticForm_def]; ring

/-- Additivity of `ZLattice.planarSymplecticForm` in the left argument. -/
theorem planarSymplecticForm_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    planarSymplecticForm (u₁ + u₂) v =
      planarSymplecticForm u₁ v + planarSymplecticForm u₂ v := by
  simp only [planarSymplecticForm_def, PiLp.add_apply]; ring

/-- Additivity of `ZLattice.planarSymplecticForm` in the right argument. -/
theorem planarSymplecticForm_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarSymplecticForm u (v₁ + v₂) =
      planarSymplecticForm u v₁ + planarSymplecticForm u v₂ := by
  simp only [planarSymplecticForm_def, PiLp.add_apply]; ring

/-- Scalar homogeneity of `ZLattice.planarSymplecticForm` in the left argument. -/
theorem planarSymplecticForm_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planarSymplecticForm (c • u) v = c * planarSymplecticForm u v := by
  simp only [planarSymplecticForm_def, PiLp.smul_apply, smul_eq_mul]; ring

/-- Scalar homogeneity of `ZLattice.planarSymplecticForm` in the right argument. -/
theorem planarSymplecticForm_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planarSymplecticForm u (c • v) = c * planarSymplecticForm u v := by
  simp only [planarSymplecticForm_def, PiLp.smul_apply, smul_eq_mul]; ring

/-- Counterclockwise 90-degree rotation `(u 0, u 1) ↦ (-u 1, u 0)` as a linear isometry equivalence
of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarRot90 :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := !₂[-u 1, u 0]
  invFun u := !₂[u 1, -u 0]
  map_add' u v := by
    ext i; fin_cases i <;> simp [add_comm]
  map_smul' c u := by
    ext i; fin_cases i <;> simp
  left_inv u := by
    ext i; fin_cases i <;> simp
  right_inv u := by
    ext i; fin_cases i <;> simp
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (-u 1) ^ 2 + u 0 ^ 2 = u 0 ^ 2 + u 1 ^ 2
    ring

/-- Explicit coordinate formula for `ZLattice.planarRot90`. -/
theorem planarRot90_def (u : EuclideanSpace ℝ (Fin 2)) :
    planarRot90 u = !₂[-u 1, u 0] := by
  rfl

/-- First coordinate of `ZLattice.planarRot90 u`. -/
@[simp]
theorem planarRot90_apply_zero (u : EuclideanSpace ℝ (Fin 2)) : planarRot90 u 0 = -u 1 := by
  rw [planarRot90_def]; simp

/-- Second coordinate of `ZLattice.planarRot90 u`. -/
@[simp]
theorem planarRot90_apply_one (u : EuclideanSpace ℝ (Fin 2)) : planarRot90 u 1 = u 0 := by
  rw [planarRot90_def]; simp

/-- The inner product `⟪planarRot90 u, v⟫_ℝ` equals the planar symplectic form
`planarSymplecticForm u v`. -/
theorem inner_planarRot90_left (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarRot90 u, v⟫ = planarSymplecticForm u v := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, planarSymplecticForm_def]
  simp only [RCLike.inner_apply, conj_trivial, planarRot90_apply_zero, planarRot90_apply_one]
  ring

/-- Evaluation of `ZLattice.planarSymplecticForm` in the coordinates of `planarParamBasis x hy`. -/
theorem planarSymplecticForm_planarParamBasis (x : ℝ) {y : ℝ} (hy : 0 < y)
    (u₁ u₂ v₁ v₂ : ℝ) :
    planarSymplecticForm
      (u₁ • planarParamBasis x hy 0 + u₂ • planarParamBasis x hy 1)
      (v₁ • planarParamBasis x hy 0 + v₂ • planarParamBasis x hy 1) =
    u₁ * v₂ - u₂ * v₁ := by
  have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hb01 : planarSymplecticForm (planarParamBasis x hy 0) (planarParamBasis x hy 1) = 1 := by
    rw [planarSymplecticForm_def, coe_planarParamBasis]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hsy]
    ring
  have hb10 : planarSymplecticForm (planarParamBasis x hy 1) (planarParamBasis x hy 0) = -1 := by
    rw [planarSymplecticForm_skew, hb01]
  simp only [planarSymplecticForm_add_left, planarSymplecticForm_add_right,
    planarSymplecticForm_smul_left, planarSymplecticForm_smul_right,
    planarSymplecticForm_self, hb01, hb10]
  ring

private lemma mem_span_pair_iff_int {E : Type*} [AddCommGroup E] (v₀ v₁ x : E) :
    x ∈ Submodule.span ℤ (Set.range ![v₀, v₁]) ↔ ∃ m n : ℤ, x = m • v₀ + n • v₁ := by
  have hrange : Set.range ![v₀, v₁] = {v₀, v₁} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_comm]
  rw [hrange, Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨m, n, h⟩ ↦ ⟨m, n, h.symm⟩⟩

private lemma mem_planarParamLattice_iff_exists_int (x : ℝ) {y : ℝ} (hy : 0 < y)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ planarParamLattice x y ↔
      ∃ k l : ℤ,
        (k : ℝ) • planarParamBasis x hy 0 + (l : ℝ) • planarParamBasis x hy 1 = v := by
  rw [planarParamLattice_def, mem_span_pair_iff_int, coe_planarParamBasis]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ← Int.cast_smul_eq_zsmul ℝ]
  exact ⟨fun ⟨k, l, h⟩ ↦ ⟨k, l, h.symm⟩, fun ⟨k, l, h⟩ ↦ ⟨k, l, h.symm⟩⟩

/-- **Self-symplectic duality of planar unit-covolume lattices**: for every `x : ℝ` and `y > 0`,
the dual lattice `dual (planarParamLattice x y)` equals the 90-degree rotation of
`planarParamLattice x y`. -/
theorem dual_planarParamLattice (x : ℝ) {y : ℝ} (hy : 0 < y) :
    dual (planarParamLattice x y) =
      (planarParamLattice x y).map (planarRot90.toLinearEquiv.toLinearMap.restrictScalars ℤ) := by
  let b := planarParamBasis x hy
  ext w
  rw [mem_dual, Submodule.mem_map]
  constructor
  · intro hw
    let u : EuclideanSpace ℝ (Fin 2) := planarRot90.symm w
    have hu_eq : w = planarRot90 u := (planarRot90.apply_symm_apply w).symm
    have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have hsy_inv : (Real.sqrt y)⁻¹ * Real.sqrt y = 1 := inv_mul_cancel₀ hsy
    have hb0_mem : b 0 ∈ planarParamLattice x y := by
      rw [planarParamLattice_eq_span_basis x hy]
      exact Submodule.subset_span ⟨0, rfl⟩
    have hb1_mem : b 1 ∈ planarParamLattice x y := by
      rw [planarParamLattice_eq_span_basis x hy]
      exact Submodule.subset_span ⟨1, rfl⟩
    obtain ⟨m₁, hm₁⟩ := hw (b 1) hb1_mem
    obtain ⟨m₂, hm₂⟩ := hw (b 0) hb0_mem
    have hu1 : u 1 = ((-m₂ : ℤ) : ℝ) * Real.sqrt y := by
      have hcalc : ⟪w, b 0⟫ = -(Real.sqrt y)⁻¹ * u 1 := by
        rw [hu_eq, PiLp.inner_apply, Fin.sum_univ_two, coe_planarParamBasis]
        simp only [RCLike.inner_apply, conj_trivial, planarRot90_apply_zero, planarRot90_apply_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      have hneg : -(Real.sqrt y)⁻¹ * u 1 = (m₂ : ℝ) := hcalc.symm.trans hm₂
      calc u 1 = -(-(Real.sqrt y)⁻¹ * u 1) * Real.sqrt y := by field_simp [hsy]
        _ = -(m₂ : ℝ) * Real.sqrt y := by rw [hneg]
        _ = ((-m₂ : ℤ) : ℝ) * Real.sqrt y := by push_cast; ring
    have hu0 : u 0 = (m₁ : ℝ) * (Real.sqrt y)⁻¹ + ((-m₂ : ℤ) : ℝ) * (x * (Real.sqrt y)⁻¹) := by
      have hcalc : ⟪w, b 1⟫ = -u 1 * (x * (Real.sqrt y)⁻¹) + u 0 * Real.sqrt y := by
        rw [hu_eq, PiLp.inner_apply, Fin.sum_univ_two, coe_planarParamBasis]
        simp only [RCLike.inner_apply, conj_trivial, planarRot90_apply_zero, planarRot90_apply_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      have hm1' : -u 1 * (x * (Real.sqrt y)⁻¹) + u 0 * Real.sqrt y = (m₁ : ℝ) :=
        hcalc.symm.trans hm₁
      rw [hu1] at hm1'
      have hterm : -(((-m₂ : ℤ) : ℝ) * Real.sqrt y) * (x * (Real.sqrt y)⁻¹) =
          (m₂ : ℝ) * x := by
        calc -(((-m₂ : ℤ) : ℝ) * Real.sqrt y) * (x * (Real.sqrt y)⁻¹)
            = (m₂ : ℝ) * x * ((Real.sqrt y)⁻¹ * Real.sqrt y) := by push_cast; ring
          _ = (m₂ : ℝ) * x := by rw [hsy_inv, mul_one]
      rw [hterm] at hm1'
      have hu0' : u 0 * Real.sqrt y = (m₁ : ℝ) - (m₂ : ℝ) * x := by linarith
      calc u 0 = (u 0 * Real.sqrt y) * (Real.sqrt y)⁻¹ := by field_simp [hsy]
        _ = ((m₁ : ℝ) - (m₂ : ℝ) * x) * (Real.sqrt y)⁻¹ := by rw [hu0']
        _ = (m₁ : ℝ) * (Real.sqrt y)⁻¹ + ((-m₂ : ℤ) : ℝ) * (x * (Real.sqrt y)⁻¹) := by
          push_cast; ring
    refine ⟨u, (mem_planarParamLattice_iff_exists_int x hy u).mpr ⟨m₁, -m₂, ?_⟩, hu_eq.symm⟩
    ext i; fin_cases i
    · simp [hu0, smul_eq_mul]
    · simp [hu1, smul_eq_mul]
  · rintro ⟨p, hp, rfl⟩ q hq
    obtain ⟨k₁, k₂, rfl⟩ := (mem_planarParamLattice_iff_exists_int x hy p).mp hp
    obtain ⟨l₁, l₂, rfl⟩ := (mem_planarParamLattice_iff_exists_int x hy q).mp hq
    refine ⟨k₁ * l₂ - k₂ * l₁, ?_⟩
    change ⟪planarRot90 ((k₁ : ℝ) • b 0 + (k₂ : ℝ) • b 1),
      (l₁ : ℝ) • b 0 + (l₂ : ℝ) • b 1⟫ = ((k₁ * l₂ - k₂ * l₁ : ℤ) : ℝ)
    rw [inner_planarRot90_left, planarSymplecticForm_planarParamBasis x hy]
    push_cast; ring

end ZLattice

/-! ### Section 3: Planar quadratic form, shift vector, and shifted & charged theta -/

namespace ZLattice

/-- The normalized positive-definite binary quadratic form
`Q_{x, y}(u, v) = ((u + x v)² + y² v²) / y`. -/
noncomputable def planarQuadForm (x y u v : ℝ) : ℝ :=
  ((u + x * v) ^ 2 + y ^ 2 * v ^ 2) / y

/-- Definitional expansion of `ZLattice.planarQuadForm`. -/
theorem planarQuadForm_def (x y u v : ℝ) :
    planarQuadForm x y u v = ((u + x * v) ^ 2 + y ^ 2 * v ^ 2) / y := by
  rfl

/-- Expanded polynomial form of `ZLattice.planarQuadForm`. -/
theorem planarQuadForm_eq_expand (x y u v : ℝ) :
    planarQuadForm x y u v = (u ^ 2 + 2 * x * u * v + (x ^ 2 + y ^ 2) * v ^ 2) / y := by
  rw [planarQuadForm_def]; ring

/-- For `y > 0`, `ZLattice.planarQuadForm x y u v` is nonnegative. -/
theorem planarQuadForm_nonneg (x : ℝ) {y : ℝ} (hy : 0 < y) (u v : ℝ) :
    0 ≤ planarQuadForm x y u v := by
  rw [planarQuadForm_def]
  exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hy.le

/-- The planar shift vector `b₁ v₁ + b₂ v₂` in the basis of `planarParamLattice x y`. -/
noncomputable def planarParamShiftVec (x y b₁ b₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  b₁ • !₂[(Real.sqrt y)⁻¹, 0] + b₂ • !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]

/-- Definitional expansion of `ZLattice.planarParamShiftVec`. -/
theorem planarParamShiftVec_def (x y b₁ b₂ : ℝ) :
    planarParamShiftVec x y b₁ b₂ =
      b₁ • !₂[(Real.sqrt y)⁻¹, 0] + b₂ • !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y] := by
  rfl

/-- First coordinate of `ZLattice.planarParamShiftVec`. -/
@[simp]
theorem planarParamShiftVec_apply_zero (x y b₁ b₂ : ℝ) :
    planarParamShiftVec x y b₁ b₂ 0 = (b₁ + x * b₂) * (Real.sqrt y)⁻¹ := by
  rw [planarParamShiftVec_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  ring

/-- Second coordinate of `ZLattice.planarParamShiftVec`. -/
@[simp]
theorem planarParamShiftVec_apply_one (x y b₁ b₂ : ℝ) :
    planarParamShiftVec x y b₁ b₂ 1 = b₂ * Real.sqrt y := by
  rw [planarParamShiftVec_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Representation of `ZLattice.planarParamShiftVec` in `planarParamBasis x hy`. -/
theorem planarParamShiftVec_eq_basis (x : ℝ) {y : ℝ} (hy : 0 < y) (b₁ b₂ : ℝ) :
    planarParamShiftVec x y b₁ b₂ =
      b₁ • planarParamBasis x hy 0 + b₂ • planarParamBasis x hy 1 := by
  rw [planarParamShiftVec_def, coe_planarParamBasis]
  rfl

/-- The squared Euclidean norm of `planarParamShiftVec x y u v` equals `planarQuadForm x y u v`
for `y > 0`. -/
theorem norm_sq_planarParamShiftVec (x : ℝ) {y : ℝ} (hy : 0 < y) (u v : ℝ) :
    ‖planarParamShiftVec x y u v‖ ^ 2 = planarQuadForm x y u v := by
  have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, planarQuadForm_def]
  simp only [Real.norm_eq_abs, sq_abs, planarParamShiftVec_apply_zero,
    planarParamShiftVec_apply_one]
  rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt hy.le]
  field_simp [hy.ne']

private lemma planarParamShiftVec_add (x y u₁ u₂ v₁ v₂ : ℝ) :
    planarParamShiftVec x y u₁ u₂ + planarParamShiftVec x y v₁ v₂ =
      planarParamShiftVec x y (u₁ + v₁) (u₂ + v₂) := by
  ext i; fin_cases i <;> simp <;> ring

private lemma planarParamShiftVec_zero (x y : ℝ) :
    planarParamShiftVec x y 0 0 = 0 := by
  ext i; fin_cases i <;> simp

private lemma planarParamShiftVec_int_injective (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Function.Injective fun p : ℤ × ℤ ↦ planarParamShiftVec x y p.1 p.2 := by
  intro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h
  have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have h1 : (l₁ : ℝ) * Real.sqrt y = (l₂ : ℝ) * Real.sqrt y := by
    simpa [planarParamShiftVec_apply_one] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  have hl : l₁ = l₂ := Int.cast_injective (mul_right_cancel₀ hsy h1)
  subst hl
  have h0 : ((k₁ : ℝ) + x * (l₁ : ℝ)) * (Real.sqrt y)⁻¹ =
      ((k₂ : ℝ) + x * (l₁ : ℝ)) * (Real.sqrt y)⁻¹ := by
    simpa [planarParamShiftVec_apply_zero] using
      congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hk' : (k₁ : ℝ) + x * (l₁ : ℝ) = (k₂ : ℝ) + x * (l₁ : ℝ) :=
    mul_right_cancel₀ (inv_ne_zero hsy) h0
  have hk : k₁ = k₂ := Int.cast_injective (add_right_cancel hk')
  rw [hk]

private noncomputable def planarParamLatticeEquiv (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ℤ × ℤ ≃ planarParamLattice x y := by
  have hto : ∀ p : ℤ × ℤ, planarParamShiftVec x y p.1 p.2 ∈ planarParamLattice x y := by
    intro p
    rw [mem_planarParamLattice_iff_exists_int x hy]
    exact ⟨p.1, p.2, (planarParamShiftVec_eq_basis x hy p.1 p.2).symm⟩
  have hsurj : Function.Surjective fun p : ℤ × ℤ ↦
      (⟨planarParamShiftVec x y p.1 p.2, hto p⟩ : planarParamLattice x y) := by
    rintro ⟨v, hv⟩
    obtain ⟨k, l, rfl⟩ := (mem_planarParamLattice_iff_exists_int x hy v).mp hv
    refine ⟨(k, l), ?_⟩
    exact Subtype.ext (planarParamShiftVec_eq_basis x hy k l)
  have hinj : Function.Injective fun p : ℤ × ℤ ↦
      (⟨planarParamShiftVec x y p.1 p.2, hto p⟩ : planarParamLattice x y) := by
    intro p₁ p₂ h
    exact planarParamShiftVec_int_injective x hy (congr_arg Subtype.val h)
  exact Equiv.ofBijective _ ⟨hinj, hsurj⟩

private noncomputable def dualPlanarParamLatticeEquiv (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ℤ × ℤ ≃ dual (planarParamLattice x y) := by
  let eL := planarParamLatticeEquiv x hy
  have hmem : ∀ q : EuclideanSpace ℝ (Fin 2),
      q ∈ dual (planarParamLattice x y) ↔ planarRot90.symm q ∈ planarParamLattice x y := by
    intro q
    rw [dual_planarParamLattice x hy, Submodule.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa using hp
    · intro hq
      exact ⟨planarRot90.symm q, hq, planarRot90.apply_symm_apply q⟩
  refine
    { toFun := fun p ↦ ⟨planarRot90 (eL p).1, (hmem _).mpr (by simp)⟩
      invFun := fun q ↦ eL.symm ⟨planarRot90.symm q.1, (hmem q.1).mp q.2⟩
      left_inv := fun p ↦ by
        dsimp only
        have hsub : (⟨planarRot90.symm (planarRot90 (eL p).1),
            (hmem _).mp ((hmem _).mpr (by simp))⟩ :
            planarParamLattice x y) = eL p := Subtype.ext (planarRot90.left_inv (eL p).1)
        rw [hsub, eL.symm_apply_apply]
      right_inv := fun q ↦ by
        ext : 1
        simp }

/-- The coordinate planar shifted theta function
`∑_{(k, l) ∈ ℤ²} exp (-π α Q_{x, y}(k + b₁, l + b₂))`. -/
noncomputable def planarShiftedTheta (x y b₁ b₂ α : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, Real.exp (-Real.pi * α * planarQuadForm x y ((p.1 : ℝ) + b₁) ((p.2 : ℝ) + b₂))

/-- Definitional expansion of `ZLattice.planarShiftedTheta`. -/
theorem planarShiftedTheta_def (x y b₁ b₂ α : ℝ) :
    planarShiftedTheta x y b₁ b₂ α =
      ∑' p : ℤ × ℤ,
        Real.exp (-Real.pi * α * planarQuadForm x y ((p.1 : ℝ) + b₁) ((p.2 : ℝ) + b₂)) := by
  rfl

/-- `ZLattice.planarShiftedTheta` is always nonnegative. -/
theorem planarShiftedTheta_nonneg (x y b₁ b₂ α : ℝ) : 0 ≤ planarShiftedTheta x y b₁ b₂ α :=
  tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Identification of `ZLattice.planarShiftedTheta` with `ZLattice.shiftedLatticeTheta` on
`planarParamLattice x y`. -/
theorem planarShiftedTheta_eq_shiftedLatticeTheta (x : ℝ) {y : ℝ} (hy : 0 < y)
    (b₁ b₂ α : ℝ) :
    planarShiftedTheta x y b₁ b₂ α =
      shiftedLatticeTheta (planarParamLattice x y) (planarParamShiftVec x y b₁ b₂) α := by
  let σ := planarParamLatticeEquiv x hy
  rw [planarShiftedTheta_def, shiftedLatticeTheta_def, ← σ.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hval : ((σ p : planarParamLattice x y) : EuclideanSpace ℝ (Fin 2)) +
      planarParamShiftVec x y b₁ b₂ =
      planarParamShiftVec x y ((p.1 : ℝ) + b₁) ((p.2 : ℝ) + b₂) :=
    planarParamShiftVec_add x y p.1 p.2 b₁ b₂
  rw [hval, norm_sq_planarParamShiftVec x hy]

/-- For `y > 0` and `α > 0`, the planar shifted theta series is summable. -/
theorem summable_planarShiftedTheta (x : ℝ) {y : ℝ} (hy : 0 < y) (b₁ b₂ : ℝ) {α : ℝ}
    (hα : 0 < α) :
    Summable fun p : ℤ × ℤ ↦
      Real.exp (-Real.pi * α * planarQuadForm x y ((p.1 : ℝ) + b₁) ((p.2 : ℝ) + b₂)) := by
  have _ : DiscreteTopology (planarParamLattice x y) := discreteTopology_planarParamLattice x hy
  let σ := planarParamLatticeEquiv x hy
  have hsum := (summable_shiftedLatticeTheta (planarParamLattice x y)
    (planarParamShiftVec x y b₁ b₂) hα).comp_injective σ.injective
  refine hsum.congr fun p ↦ ?_
  have hval : ((σ p : planarParamLattice x y) : EuclideanSpace ℝ (Fin 2)) +
      planarParamShiftVec x y b₁ b₂ =
      planarParamShiftVec x y ((p.1 : ℝ) + b₁) ((p.2 : ℝ) + b₂) :=
    planarParamShiftVec_add x y p.1 p.2 b₁ b₂
  change Real.exp (-Real.pi * α * ‖((σ p : planarParamLattice x y) : EuclideanSpace ℝ (Fin 2)) +
      planarParamShiftVec x y b₁ b₂‖ ^ 2) = _
  rw [hval, norm_sq_planarParamShiftVec x hy]

/-- For `y > 0` and `α > 0`, `ZLattice.planarShiftedTheta` is strictly positive. -/
theorem planarShiftedTheta_pos (x : ℝ) {y : ℝ} (hy : 0 < y) (b₁ b₂ : ℝ) {α : ℝ} (hα : 0 < α) :
    0 < planarShiftedTheta x y b₁ b₂ α := by
  have _ : DiscreteTopology (planarParamLattice x y) := discreteTopology_planarParamLattice x hy
  rw [planarShiftedTheta_eq_shiftedLatticeTheta x hy]
  exact shiftedLatticeTheta_pos (planarParamLattice x y) (planarParamShiftVec x y b₁ b₂) hα

/-- At zero shift `(0, 0)`, `ZLattice.planarShiftedTheta` reduces to `ZLattice.latticeTheta` of
`planarParamLattice x y`. -/
theorem planarShiftedTheta_zero_shift (x : ℝ) {y : ℝ} (hy : 0 < y) (α : ℝ) :
    planarShiftedTheta x y 0 0 α = latticeTheta (planarParamLattice x y) α := by
  rw [planarShiftedTheta_eq_shiftedLatticeTheta x hy, planarParamShiftVec_zero,
    shiftedLatticeTheta_zero]

/-- The coordinate planar cosine-charged theta function
`∑_{(k, l) ∈ ℤ²} exp (-π α Q_{x, y}(k, l)) cos (2 π (k b₂ - l b₁))`. -/
noncomputable def planarChargedTheta (x y b₁ b₂ α : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ,
    Real.exp (-Real.pi * α * planarQuadForm x y (p.1 : ℝ) (p.2 : ℝ)) *
      Real.cos (2 * Real.pi * ((p.1 : ℝ) * b₂ - (p.2 : ℝ) * b₁))

/-- Definitional expansion of `ZLattice.planarChargedTheta`. -/
theorem planarChargedTheta_def (x y b₁ b₂ α : ℝ) :
    planarChargedTheta x y b₁ b₂ α =
      ∑' p : ℤ × ℤ,
        Real.exp (-Real.pi * α * planarQuadForm x y (p.1 : ℝ) (p.2 : ℝ)) *
          Real.cos (2 * Real.pi * ((p.1 : ℝ) * b₂ - (p.2 : ℝ) * b₁)) := by
  rfl

/-- Identification of `ZLattice.planarChargedTheta` with `ZLattice.modulatedLatticeTheta` on the
dual lattice `dual (planarParamLattice x y)`. -/
theorem planarChargedTheta_eq_modulatedLatticeTheta (x : ℝ) {y : ℝ} (hy : 0 < y)
    (b₁ b₂ α : ℝ) :
    planarChargedTheta x y b₁ b₂ α =
      modulatedLatticeTheta (dual (planarParamLattice x y)) (planarParamShiftVec x y b₁ b₂) α := by
  let τ := dualPlanarParamLatticeEquiv x hy
  rw [planarChargedTheta_def, modulatedLatticeTheta_def, ← τ.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hnorm : ‖((τ p : dual (planarParamLattice x y)) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      planarQuadForm x y (p.1 : ℝ) (p.2 : ℝ) := by
    change ‖planarRot90 (planarParamShiftVec x y p.1 p.2)‖ ^ 2 = _
    rw [planarRot90.norm_map, norm_sq_planarParamShiftVec x hy]
  have hinner : ⟪((τ p : dual (planarParamLattice x y)) : EuclideanSpace ℝ (Fin 2)),
      planarParamShiftVec x y b₁ b₂⟫ = (p.1 : ℝ) * b₂ - (p.2 : ℝ) * b₁ := by
    change ⟪planarRot90 (planarParamShiftVec x y p.1 p.2), planarParamShiftVec x y b₁ b₂⟫ = _
    rw [inner_planarRot90_left, planarParamShiftVec_eq_basis x hy,
      planarParamShiftVec_eq_basis x hy, planarSymplecticForm_planarParamBasis x hy]
  rw [hnorm, hinner]

/-- For `y > 0` and `α > 0`, the planar charged theta series is summable. -/
theorem summable_planarChargedTheta (x : ℝ) {y : ℝ} (hy : 0 < y) (b₁ b₂ : ℝ) {α : ℝ}
    (hα : 0 < α) :
    Summable fun p : ℤ × ℤ ↦
      Real.exp (-Real.pi * α * planarQuadForm x y (p.1 : ℝ) (p.2 : ℝ)) *
        Real.cos (2 * Real.pi * ((p.1 : ℝ) * b₂ - (p.2 : ℝ) * b₁)) := by
  have _ : DiscreteTopology (planarParamLattice x y) := discreteTopology_planarParamLattice x hy
  have _ : IsZLattice ℝ (planarParamLattice x y) := isZLattice_planarParamLattice x hy
  let τ := dualPlanarParamLatticeEquiv x hy
  have hsum := (summable_modulatedLatticeTheta (dual (planarParamLattice x y))
    (planarParamShiftVec x y b₁ b₂) hα).comp_injective τ.injective
  refine hsum.congr fun p ↦ ?_
  have hnorm : ‖((τ p : dual (planarParamLattice x y)) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      planarQuadForm x y (p.1 : ℝ) (p.2 : ℝ) := by
    change ‖planarRot90 (planarParamShiftVec x y p.1 p.2)‖ ^ 2 = _
    rw [planarRot90.norm_map, norm_sq_planarParamShiftVec x hy]
  have hinner : ⟪((τ p : dual (planarParamLattice x y)) : EuclideanSpace ℝ (Fin 2)),
      planarParamShiftVec x y b₁ b₂⟫ = (p.1 : ℝ) * b₂ - (p.2 : ℝ) * b₁ := by
    change ⟪planarRot90 (planarParamShiftVec x y p.1 p.2), planarParamShiftVec x y b₁ b₂⟫ = _
    rw [inner_planarRot90_left, planarParamShiftVec_eq_basis x hy,
      planarParamShiftVec_eq_basis x hy, planarSymplecticForm_planarParamBasis x hy]
  change Real.exp (-Real.pi * α *
      ‖((τ p : dual (planarParamLattice x y)) : EuclideanSpace ℝ (Fin 2))‖ ^ 2) *
      Real.cos (2 * Real.pi *
        ⟪((τ p : dual (planarParamLattice x y)) : EuclideanSpace ℝ (Fin 2)),
          planarParamShiftVec x y b₁ b₂⟫) = _
  rw [hnorm, hinner]

/-- Complex exponential representation of `ZLattice.planarChargedTheta` for `y > 0` and `α > 0`. -/
theorem ofReal_planarChargedTheta (x : ℝ) {y : ℝ} (hy : 0 < y) (b₁ b₂ : ℝ) {α : ℝ}
    (hα : 0 < α) :
    ((planarChargedTheta x y b₁ b₂ α : ℝ) : ℂ) =
      ∑' p : ℤ × ℤ,
        Complex.exp (-(Real.pi : ℂ) * (α : ℂ) *
          (planarQuadForm x y (p.1 : ℝ) (p.2 : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((p.1 : ℝ) * b₂ - (p.2 : ℝ) * b₁ : ℝ) : ℂ)) := by
  have _ : DiscreteTopology (planarParamLattice x y) := discreteTopology_planarParamLattice x hy
  have _ : IsZLattice ℝ (planarParamLattice x y) := isZLattice_planarParamLattice x hy
  let τ := dualPlanarParamLatticeEquiv x hy
  rw [planarChargedTheta_eq_modulatedLatticeTheta x hy,
    ofReal_modulatedLatticeTheta (dual (planarParamLattice x y))
      (planarParamShiftVec x y b₁ b₂) hα, ← τ.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hnorm : ‖((τ p : dual (planarParamLattice x y)) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      planarQuadForm x y (p.1 : ℝ) (p.2 : ℝ) := by
    change ‖planarRot90 (planarParamShiftVec x y p.1 p.2)‖ ^ 2 = _
    rw [planarRot90.norm_map, norm_sq_planarParamShiftVec x hy]
  have hinner : ⟪((τ p : dual (planarParamLattice x y)) : EuclideanSpace ℝ (Fin 2)),
      planarParamShiftVec x y b₁ b₂⟫ = (p.1 : ℝ) * b₂ - (p.2 : ℝ) * b₁ := by
    change ⟪planarRot90 (planarParamShiftVec x y p.1 p.2), planarParamShiftVec x y b₁ b₂⟫ = _
    rw [inner_planarRot90_left, planarParamShiftVec_eq_basis x hy,
      planarParamShiftVec_eq_basis x hy, planarSymplecticForm_planarParamBasis x hy]
  rw [hnorm, hinner]

/-- **Planar shifted Poisson summation**: for `y > 0` and `α > 0`,
`planarShiftedTheta x y b₁ b₂ α = α⁻¹ * planarChargedTheta x y b₁ b₂ α⁻¹`. -/
theorem planarShiftedTheta_eq_inv_mul_planarChargedTheta (x : ℝ) {y : ℝ} (hy : 0 < y)
    (b₁ b₂ : ℝ) {α : ℝ} (hα : 0 < α) :
    planarShiftedTheta x y b₁ b₂ α = α⁻¹ * planarChargedTheta x y b₁ b₂ α⁻¹ := by
  have _ : DiscreteTopology (planarParamLattice x y) := discreteTopology_planarParamLattice x hy
  have _ : IsZLattice ℝ (planarParamLattice x y) := isZLattice_planarParamLattice x hy
  have hcov : covolume (planarParamLattice x y) = 1 :=
    (isUnitCovolume_planarParamLattice x hy).covolume_eq_one
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    simp
  rw [planarShiftedTheta_eq_shiftedLatticeTheta x hy,
    planarChargedTheta_eq_modulatedLatticeTheta x hy,
    shiftedLatticeTheta_poisson (planarParamLattice x y) (planarParamShiftVec x y b₁ b₂) hα,
    hcov, hdim]
  have hexp : (-(2 : ℝ) / 2 : ℝ) = -1 := by norm_num
  rw [inv_one, one_mul, show ((2 : ℕ) : ℝ) = 2 by norm_num, hexp, Real.rpow_neg_one]

/-- Dual form of planar shifted Poisson summation: for `y > 0` and `α > 0`,
`planarChargedTheta x y b₁ b₂ α = α⁻¹ * planarShiftedTheta x y b₁ b₂ α⁻¹`. -/
theorem planarChargedTheta_eq_inv_mul_planarShiftedTheta (x : ℝ) {y : ℝ} (hy : 0 < y)
    (b₁ b₂ : ℝ) {α : ℝ} (hα : 0 < α) :
    planarChargedTheta x y b₁ b₂ α = α⁻¹ * planarShiftedTheta x y b₁ b₂ α⁻¹ := by
  have h := planarShiftedTheta_eq_inv_mul_planarChargedTheta x hy b₁ b₂ (inv_pos.mpr hα)
  rw [inv_inv] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]

/-- **Iterated 1D theta factorization**: for `y > 0` and `α > 0`, `planarShiftedTheta` factors as
a weighted sum of 1D shifted Jacobi theta functions. -/
theorem planarShiftedTheta_eq_tsum_shiftedJacobiTheta (x : ℝ) {y : ℝ} (hy : 0 < y)
    (b₁ b₂ : ℝ) {α : ℝ} (hα : 0 < α) :
    planarShiftedTheta x y b₁ b₂ α =
      ∑' l : ℤ,
        Real.exp (-Real.pi * α * y * ((l : ℝ) + b₂) ^ 2) *
          Real.shiftedJacobiTheta (b₁ + x * b₂ + x * (l : ℝ)) (α / y) := by
  have hprod := summable_planarShiftedTheta x hy b₁ b₂ hα
  have hswap : Summable fun p : ℤ × ℤ ↦
      Real.exp (-Real.pi * α * planarQuadForm x y ((p.2 : ℝ) + b₁) ((p.1 : ℝ) + b₂)) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mpr hprod
  rw [planarShiftedTheta_def, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [hswap.tsum_prod]
  refine tsum_congr fun l ↦ ?_
  rw [Real.shiftedJacobiTheta_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← Real.exp_add, planarQuadForm_def]
  congr 1
  field_simp [hy.ne']
  ring

end ZLattice

/-! ### Section 4: Fundamental-triangle circumcenter coordinates and hexagonal circumcenter -/

namespace ZLattice

/-- Lattice basis coordinates `(a₁, a₂)` of the circumcenter of the fundamental triangle with
vertices `(0, v₁, v₂)` for the parametrized lattice `planarParamLattice x y`. -/
noncomputable def planarTriangleCircumcenterCoords (x y : ℝ) : ℝ × ℝ :=
  ((1 - x) * (x ^ 2 + y ^ 2) / (2 * y ^ 2), (-x + x ^ 2 + y ^ 2) / (2 * y ^ 2))

/-- Definitional expansion of `ZLattice.planarTriangleCircumcenterCoords`. -/
theorem planarTriangleCircumcenterCoords_def (x y : ℝ) :
    planarTriangleCircumcenterCoords x y =
      ((1 - x) * (x ^ 2 + y ^ 2) / (2 * y ^ 2), (-x + x ^ 2 + y ^ 2) / (2 * y ^ 2)) := by
  rfl

/-- First coordinate of `ZLattice.planarTriangleCircumcenterCoords`. -/
@[simp]
theorem planarTriangleCircumcenterCoords_fst (x y : ℝ) :
    (planarTriangleCircumcenterCoords x y).1 = (1 - x) * (x ^ 2 + y ^ 2) / (2 * y ^ 2) := by
  rfl

/-- Second coordinate of `ZLattice.planarTriangleCircumcenterCoords`. -/
@[simp]
theorem planarTriangleCircumcenterCoords_snd (x y : ℝ) :
    (planarTriangleCircumcenterCoords x y).2 = (-x + x ^ 2 + y ^ 2) / (2 * y ^ 2) := by
  rfl

/-- Linear relation `a₁ + x a₂ = 1 / 2` satisfied by the fundamental-triangle circumcenter
coordinates whenever `y ≠ 0`. -/
theorem planarTriangleCircumcenterCoords_linear_rel (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (planarTriangleCircumcenterCoords x y).1 +
      x * (planarTriangleCircumcenterCoords x y).2 = 1 / 2 := by
  simp only [planarTriangleCircumcenterCoords_fst, planarTriangleCircumcenterCoords_snd]
  field_simp [hy]
  ring

/-- Evaluation of `ZLattice.planarTriangleCircumcenterCoords` on the rhombic line `x = 1 / 2`. -/
theorem planarTriangleCircumcenterCoords_half {y : ℝ} (hy : y ≠ 0) :
    planarTriangleCircumcenterCoords (1 / 2) y =
      (1 / 4 + 1 / (16 * y ^ 2), 1 / 2 - 1 / (8 * y ^ 2)) := by
  ext
  · simp only [planarTriangleCircumcenterCoords_fst]
    field_simp [hy]
    ring
  · simp only [planarTriangleCircumcenterCoords_snd]
    field_simp [hy]
    ring

/-- For the square lattice `(x, y) = (0, 1)`, the circumcenter coordinates are `(1 / 2, 1 / 2)`. -/
theorem planarTriangleCircumcenterCoords_zero_one :
    planarTriangleCircumcenterCoords 0 1 = (1 / 2, 1 / 2) := by
  rw [planarTriangleCircumcenterCoords_def]
  norm_num

/-- For the hexagonal lattice `(x, y) = (1 / 2, √3 / 2)`, the circumcenter coordinates are
`(1 / 3, 1 / 3)`. -/
theorem planarTriangleCircumcenterCoords_hexagonal :
    planarTriangleCircumcenterCoords (1 / 2) (Real.sqrt 3 / 2) = (1 / 3, 1 / 3) := by
  have hy : Real.sqrt 3 / 2 ≠ 0 := by positivity
  rw [planarTriangleCircumcenterCoords_half hy]
  have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [hsq]
  norm_num

/-- **Circumcenter equidistance property**: the vector `z` with coordinates
`planarTriangleCircumcenterCoords x y` is equidistant from `0`, `planarParamBasis x hy 0`, and
`planarParamBasis x hy 1`. -/
theorem norm_sq_sub_planarParamBasis_circumcenter (x : ℝ) {y : ℝ} (hy : 0 < y) :
    let a := planarTriangleCircumcenterCoords x y
    let z := planarParamShiftVec x y a.1 a.2
    ‖z - planarParamBasis x hy 0‖ ^ 2 = ‖z‖ ^ 2 ∧
      ‖z - planarParamBasis x hy 1‖ ^ 2 = ‖z‖ ^ 2 := by
  intro a z
  have hz0 : z - planarParamBasis x hy 0 = planarParamShiftVec x y (a.1 - 1) a.2 := by
    simp only [z, planarParamShiftVec_eq_basis x hy, sub_smul, one_smul]
    abel
  have hz1 : z - planarParamBasis x hy 1 = planarParamShiftVec x y a.1 (a.2 - 1) := by
    simp only [z, planarParamShiftVec_eq_basis x hy, sub_smul, one_smul]
    abel
  rw [hz0, hz1, norm_sq_planarParamShiftVec x hy, norm_sq_planarParamShiftVec x hy,
    norm_sq_planarParamShiftVec x hy]
  simp only [a, planarQuadForm_def, planarTriangleCircumcenterCoords_fst,
    planarTriangleCircumcenterCoords_snd]
  constructor
  · field_simp [hy.ne']
    ring
  · field_simp [hy.ne']
    ring

/-- The circumcenter (deep hole) of the unit-covolume hexagonal lattice
`unitTriangularLattice`. -/
noncomputable def hexagonalCircumcenter : EuclideanSpace ℝ (Fin 2) :=
  planarParamShiftVec (1 / 2) (Real.sqrt 3 / 2) (1 / 3) (1 / 3)

/-- Definitional expansion of `ZLattice.hexagonalCircumcenter`. -/
theorem hexagonalCircumcenter_def :
    hexagonalCircumcenter =
      planarParamShiftVec (1 / 2) (Real.sqrt 3 / 2) (1 / 3) (1 / 3) := by
  rfl

/-- The squared norm (squared covering radius) of `ZLattice.hexagonalCircumcenter` equals
`2 / (3 √3)`. -/
theorem norm_sq_hexagonalCircumcenter :
    ‖hexagonalCircumcenter‖ ^ 2 = 2 / (3 * Real.sqrt 3) := by
  have hy : 0 < Real.sqrt 3 / 2 := by positivity
  rw [hexagonalCircumcenter_def, norm_sq_planarParamShiftVec (1 / 2) hy, planarQuadForm_def]
  have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [hsq]
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hs3]
  ring

/-- The planar shifted theta function at the hexagonal circumcenter coordinates equals
`shiftedLatticeTheta unitTriangularLattice hexagonalCircumcenter α`. -/
theorem planarShiftedTheta_hexagonal_circumcenter_eq (α : ℝ) :
    planarShiftedTheta (1 / 2) (Real.sqrt 3 / 2) (1 / 3) (1 / 3) α =
      shiftedLatticeTheta unitTriangularLattice hexagonalCircumcenter α := by
  have hy : 0 < Real.sqrt 3 / 2 := by positivity
  rw [planarShiftedTheta_eq_shiftedLatticeTheta (1 / 2) hy, unitTriangularLattice_def,
    hexagonalCircumcenter_def]

end ZLattice
