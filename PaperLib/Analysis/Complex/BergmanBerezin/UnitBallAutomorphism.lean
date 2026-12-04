/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BergmanBerezin.BerezinTransform
public import PaperLib.Analysis.SeveralComplexVariables.InvariantHarmonic.MobiusMeasure
public import PaperLib.Geometry.BoundedSymmetricDomain.HarishChandraBergman

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Unitary Transitivity, Euclidean Ball Bergman Kernels, and Automorphism Composition Operators

Specializes the multivariate Bergman–Berezin framework to the Euclidean complex unit ball
`Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` and the planar unit disk `Metric.ball (0 : ℂ) 1`:

* Unitary transitivity on spheres (`Complex.exists_linearIsometryEquiv_map_eq`,
  `Complex.exists_linearIsometryEquiv_euclideanSpace_eq_norm_single`,
  `Complex.exists_linearIsometryEquiv_euclideanSpace_real`) and unit-modulus Jacobian determinant of
  unitary automorphisms (`Complex.norm_det_linearIsometryEquiv_eq_one`).
* Exact Lebesgue volume `π^n / n!` of `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` and the
  explicit Bergman reproducing kernel formulas `Complex.bergmanKernel_unitBall_eq` and
  `Complex.bergmanKernel_unitDisk_eq`.
* Unitary-twisted Rudin Möbius automorphisms `Complex.unitBallTwistAut`, uniform inverse complex
  Jacobian determinant bounds, induced bounded Bergman composition operators
  `Complex.unitBallTwistAutBergmanAutCompOp` and `Complex.linearIsometryEquivBergmanAutCompOp`,
  and the simplified kernel-ratio Berezin transform formulas
  `Complex.bergmanBerezinTransform_unitBall_compOp` and
  `Complex.bergmanBerezinTransform_unitDisk_compOp`.
* Exact algebraic denominator identities `Complex.one_sub_inner_right_unitBallMobius` and
  `Complex.one_add_inner_right_unitBallMobius` for Rudin's Möbius involutions.

## Main declarations

* `Complex.exists_linearIsometryEquiv_map_eq`,
  `Complex.exists_linearIsometryEquiv_euclideanSpace_eq_norm_single`,
  `Complex.exists_linearIsometryEquiv_euclideanSpace_real`,
  `Complex.norm_det_linearIsometryEquiv_eq_one`.
* `Complex.volume_ball_unit_euclideanSpace_complex`,
  `Complex.volumeReal_ball_unit_euclideanSpace_complex`, `Complex.bergmanKernel_unitBall_eq`,
  `Complex.bergmanKernel_unitDisk_eq`.
* `Complex.unitBallTwistAut`, `Complex.isBiholomorphicOn_unitBallTwistAut`,
  `Complex.isBiholomorphicOn_linearIsometryEquiv_unitBall`,
  `Complex.unitBallMobius_norm_det_fderiv_le`, `Complex.unitBallTwistAut_inv_norm_det_fderiv_le`,
  `Complex.linearIsometryEquiv_inv_norm_det_fderiv_le`,
  `Complex.unitBallTwistAutBergmanAutCompOp`,
  `Complex.linearIsometryEquivBergmanAutCompOp`,
  `Complex.bergmanBerezinTransform_unitBall_compOp`,
  `Complex.bergmanBerezinTransform_unitDisk_compOp`.
* `Complex.one_sub_inner_right_unitBallMobius`, `Complex.one_add_inner_right_unitBallMobius`.
* `Complex.exists_bergmanBallBerezinRange_ne`: non-vacuity and separation witness on
  `EuclideanSpace ℂ (Fin 2)`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix

namespace Complex

open PaperLib.Complex

/-! ### Unitary Transitivity on Spheres and Determinant Norm -/

section UnitarySphereTransitivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Unitary transitivity on spheres**: in a finite-dimensional complex inner product space `E`,
for any two vectors `x, y : E` of equal norm there exists a surjective complex-linear isometry
`U : E ≃ₗᵢ[ℂ] E` mapping `x` to `y`. -/
theorem exists_linearIsometryEquiv_map_eq {x y : E} (h : ‖x‖ = ‖y‖) :
    ∃ U : E ≃ₗᵢ[ℂ] E, U x = y := by
  by_cases hx : x = 0
  · have hy : y = 0 := norm_eq_zero.mp (by rw [← h, hx, norm_zero])
    exact ⟨LinearIsometryEquiv.refl ℂ E, by simp [hx, hy]⟩
  have hy : y ≠ 0 := norm_pos_iff.mp (h ▸ norm_pos_iff.mpr hx)
  let _ : Nontrivial E := ⟨⟨x, 0, hx⟩⟩
  have hd_pos : 0 < Module.finrank ℂ E := Module.finrank_pos
  let d : ℕ := Module.finrank ℂ E
  let i₀ : Fin d := ⟨0, hd_pos⟩
  let ux : E := ((‖x‖ : ℝ)⁻¹ : ℂ) • x
  let uy : E := ((‖y‖ : ℝ)⁻¹ : ℂ) • y
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hux_norm : ‖ux‖ = 1 := by
    dsimp only [ux]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
      inv_mul_cancel₀ hx_pos.ne']
  have huy_norm : ‖uy‖ = 1 := by
    dsimp only [uy]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hy_pos.le,
      inv_mul_cancel₀ hy_pos.ne']
  have horth_x : Orthonormal ℂ (({i₀} : Set (Fin d)).domRestrict fun _ ↦ ux) :=
    ⟨fun _ ↦ hux_norm, fun a b hab ↦ (hab (Subsingleton.elim a b)).elim⟩
  have horth_y : Orthonormal ℂ (({i₀} : Set (Fin d)).domRestrict fun _ ↦ uy) :=
    ⟨fun _ ↦ huy_norm, fun a b hab ↦ (hab (Subsingleton.elim a b)).elim⟩
  obtain ⟨bx, hbx⟩ := horth_x.exists_orthonormalBasis_extension_of_card_eq (by simp [d])
  obtain ⟨by', hby⟩ := horth_y.exists_orthonormalBasis_extension_of_card_eq (by simp [d])
  let U : E ≃ₗᵢ[ℂ] E := bx.equiv by' (Equiv.refl (Fin d))
  refine ⟨U, ?_⟩
  have hUux : U ux = uy := by
    dsimp only [U]
    rw [← hbx i₀ rfl, ← hby i₀ rfl]
    exact bx.equiv_apply_basis by' (Equiv.refl (Fin d)) i₀
  have hx_eq : x = (‖x‖ : ℂ) • ux := by
    dsimp only [ux]
    rw [smul_smul, mul_inv_cancel₀ (ofReal_ne_zero.mpr hx_pos.ne'), one_smul]
  have hy_eq : y = (‖y‖ : ℂ) • uy := by
    dsimp only [uy]
    rw [smul_smul, mul_inv_cancel₀ (ofReal_ne_zero.mpr hy_pos.ne'), one_smul]
  rw [hx_eq, map_smul, hUux, h, ← hy_eq]

/-- In `EuclideanSpace ℂ (Fin n)` with `[NeZero n]`, any vector `a` can be mapped by a unitary
equivalence `U` to `(‖a‖ : ℂ) • EuclideanSpace.single 0 1`. -/
theorem exists_linearIsometryEquiv_euclideanSpace_eq_norm_single {n : ℕ} [NeZero n]
    (a : EuclideanSpace ℂ (Fin n)) :
    ∃ U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      U a = (‖a‖ : ℂ) • EuclideanSpace.single 0 1 := by
  have h0 : ‖(‖a‖ : ℂ) • EuclideanSpace.single (0 : Fin n) (1 : ℂ)‖ = ‖a‖ := by
    have he : ‖EuclideanSpace.single (0 : Fin n) (1 : ℂ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin n)).1 0
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a), he, mul_one]
  exact exists_linearIsometryEquiv_map_eq h0.symm

/-- Every vector `a : EuclideanSpace ℂ (Fin n)` can be mapped by a unitary equivalence `U` to a
vector with real coordinates. -/
theorem exists_linearIsometryEquiv_euclideanSpace_real {n : ℕ}
    (a : EuclideanSpace ℂ (Fin n)) :
    ∃ U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      ∀ i : Fin n, (U a i).im = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨LinearIsometryEquiv.refl ℂ _, fun i ↦ Fin.elim0 i⟩
  · have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_euclideanSpace_eq_norm_single a
    refine ⟨U, fun i ↦ ?_⟩
    rw [hU, PiLp.smul_apply, smul_eq_mul]
    simp [EuclideanSpace.single]
    split_ifs <;> simp

/-- Every surjective complex-linear isometry `U : E ≃ₗᵢ[ℂ] E` on a finite-dimensional complex
inner product space has unit-modulus determinant: `‖LinearMap.det U.toLinearMap‖ = 1`. -/
theorem norm_det_linearIsometryEquiv_eq_one (U : E ≃ₗᵢ[ℂ] E) :
    ‖LinearMap.det U.toLinearMap‖ = 1 := by
  let b := stdOrthonormalBasis ℂ E
  let M := LinearMap.toMatrix b.toBasis b.toBasis U.toLinearMap
  have hgram : Mᴴ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ k, Mᴴ i k * M k j) =
        ∑ k, inner ℂ (U (b i)) (b k) * inner ℂ (b k) (U (b j)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [M]
      rw [Matrix.conjTranspose_apply, LinearMap.toMatrix_apply, b.coe_toBasis,
        b.coe_toBasis_repr_apply, b.repr_apply_apply, LinearMap.toMatrix_apply,
        b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
      change starRingEnd ℂ ⟪b k, U (b i)⟫_ℂ * ⟪b k, U (b j)⟫_ℂ = _
      rw [inner_conj_symm]
    rw [hsum, b.sum_inner_mul_inner, U.inner_map_map, orthonormal_iff_ite.mp b.orthonormal]
  have hdet_sq : ‖LinearMap.det U.toLinearMap‖ ^ 2 = 1 := by
    have hd := congrArg Matrix.det hgram
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one,
      LinearMap.det_toMatrix b.toBasis U.toLinearMap] at hd
    change starRingEnd ℂ (LinearMap.det U.toLinearMap) * LinearMap.det U.toLinearMap = 1 at hd
    rw [mul_comm, Complex.mul_conj', ← ofReal_pow, ← ofReal_one, ofReal_inj] at hd
    exact hd
  nlinarith [norm_nonneg (LinearMap.det U.toLinearMap)]

end UnitarySphereTransitivity

/-! ### Volume and Bergman Kernel of the Complex Euclidean Unit Ball -/

section UnitBallVolumeAndKernel

/-- Exact Lebesgue volume of the unit ball `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`:
`volume (ball 0 1) = ENNReal.ofReal (π ^ n / n!)`. -/
theorem volume_ball_unit_euclideanSpace_complex (n : ℕ) :
    (volume : Measure (EuclideanSpace ℂ (Fin n))) (ball (0 : EuclideanSpace ℂ (Fin n)) 1) =
      ENNReal.ofReal (Real.pi ^ n / (n.factorial : ℝ)) := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℂ)
  have hmp : MeasurePreserving e.symm (volume : Measure (EuclideanSpace ℂ (Fin n)))
      (volume : Measure (Fin n → ℂ)) :=
    PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin n ↦ ℂ)
  let s : Set (Fin n → ℂ) := {x : Fin n → ℂ | ∑ i, ‖x i‖ ^ 2 < 1}
  have hs_open : IsOpen s := isOpen_lt
    (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).norm.pow 2) continuous_const
  have hpre : e.symm ⁻¹' s = ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    ext z
    simp only [Set.mem_preimage, s, Set.mem_ofPred_eq, mem_ball_zero_iff, e]
    change ∑ i, ‖z i‖ ^ 2 < 1 ↔ ‖z‖ < 1
    have hsq : ∑ i, ‖z i‖ ^ 2 = ‖z‖ ^ 2 := (EuclideanSpace.norm_sq_eq z).symm
    rw [hsq]
    constructor
    · intro h; nlinarith [norm_nonneg z]
    · intro h; nlinarith [norm_nonneg z]
  rw [← hpre, hmp.measure_preimage hs_open.measurableSet.nullMeasurableSet]
  have hvol := Complex.volume_sum_rpow_lt_one (Fin n) (p := 2) one_le_two
  simp only [Fintype.card_fin] at hvol
  have hs_eq : s = {x : Fin n → ℂ | ∑ i, ‖x i‖ ^ (2 : ℝ) < 1} := by
    ext x
    simp only [s, Set.mem_ofPred_eq, Real.rpow_two]
  rw [show s = {x : Fin n → ℂ | ∑ i, ‖x i‖ ^ (2 : ℝ) < 1} from hs_eq, hvol]
  have hg1 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    rw [show (2 : ℝ) / 2 + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hg2 : Real.Gamma (2 * (n : ℝ) / 2 + 1) = (n.factorial : ℝ) := by
    rw [show 2 * (n : ℝ) / 2 + 1 = (n : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]
  rw [hg1, hg2, mul_one]

/-- Real Lebesgue measure of `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`:
`volume.real (ball 0 1) = π ^ n / n!`. -/
theorem volumeReal_ball_unit_euclideanSpace_complex (n : ℕ) :
    (volume : Measure (EuclideanSpace ℂ (Fin n))).real
        (ball (0 : EuclideanSpace ℂ (Fin n)) 1) =
      Real.pi ^ n / (n.factorial : ℝ) := by
  rw [Measure.real, volume_ball_unit_euclideanSpace_complex, ENNReal.toReal_ofReal (by positivity)]

/-- Explicit Bergman kernel formula on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` (`n ≥ 1`):
`K_{𝔹ₙ}(w, z) = (n! / π^n) * ((1 - ⟪z, w⟫_ℂ) ^ (n + 1))⁻¹`. -/
theorem bergmanKernel_unitBall_eq {n : ℕ} [NeZero n]
    {w z : EuclideanSpace ℂ (Fin n)} (hw : w ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    bergmanKernel (volume : Measure (EuclideanSpace ℂ (Fin n)))
        (ball (0 : EuclideanSpace ℂ (Fin n)) 1) w z =
      ((n.factorial : ℂ) / (Real.pi : ℂ) ^ n) * ((1 - ⟪z, w⟫_ℂ) ^ (n + 1))⁻¹ := by
  have hk := (unitBallHarishChandraDomain (EuclideanSpace ℂ (Fin n))).bergmanKernel_eq
    (volume : Measure (EuclideanSpace ℂ (Fin n)))
    (unitBallHarishChandraDomain_domain (EuclideanSpace ℂ (Fin n)) ▸ hw)
    (unitBallHarishChandraDomain_domain (EuclideanSpace ℂ (Fin n)) ▸ hz)
  simp only [unitBallHarishChandraDomain_domain, unitBallHarishChandraDomain_genus,
    unitBallHarishChandraDomain_genericNorm, finrank_euclideanSpace_fin,
    unitBallGenericNorm_def] at hk
  rw [hk, volumeReal_ball_unit_euclideanSpace_complex]
  push_cast
  rw [inv_div]

/-- Explicit Bergman kernel formula on the planar open unit disk `Metric.ball (0 : ℂ) 1`:
`K_𝔻(w, z) = π⁻¹ * ((1 - w * star z) ^ 2)⁻¹`. -/
theorem bergmanKernel_unitDisk_eq {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanKernel (volume : Measure ℂ) (ball (0 : ℂ) 1) w z =
      ((Real.pi : ℂ)⁻¹) * ((1 - w * star z) ^ 2)⁻¹ := by
  have hk := unitDiskHarishChandraDomain.bergmanKernel_eq (volume : Measure ℂ)
    (unitDiskHarishChandraDomain_domain ▸ hw) (unitDiskHarishChandraDomain_domain ▸ hz)
  simp only [unitDiskHarishChandraDomain_domain, unitDiskHarishChandraDomain_genus,
    unitDiskHarishChandraDomain_genericNorm, unitBallGenericNorm_def] at hk
  have hvol : (volume : Measure ℂ).real (ball (0 : ℂ) 1) = Real.pi := by
    rw [Measure.real, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.coe_toReal, NNReal.coe_real_pi]
  rw [hk, hvol, RCLike.inner_apply, Complex.star_def, mul_comm]

end UnitBallVolumeAndKernel

/-! ### Unitary-Twisted Möbius Automorphisms and Composition Operators -/

section UnitBallAutomorphisms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Unitary-twisted Rudin Möbius automorphism `z ↦ U (unitBallMobius a z)` on a complex inner
product space `E`. -/
def unitBallTwistAut (a : E) (U : E ≃ₗᵢ[ℂ] E) (z : E) : E :=
  U (unitBallMobius a z)

/-- Definitional expansion of `Complex.unitBallTwistAut`. -/
theorem unitBallTwistAut_def (a : E) (U : E ≃ₗᵢ[ℂ] E) (z : E) :
    unitBallTwistAut a U z = U (unitBallMobius a z) := by
  rfl

/-- Evaluation of `Complex.unitBallTwistAut`. -/
@[simp, grind =]
theorem unitBallTwistAut_apply (a : E) (U : E ≃ₗᵢ[ℂ] E) (z : E) :
    unitBallTwistAut a U z = U (unitBallMobius a z) := by
  rfl

/-- Every surjective complex-linear isometry `U : E ≃ₗᵢ[ℂ] E` is a biholomorphic automorphism of
`Metric.ball (0 : E) 1`. -/
theorem isBiholomorphicOn_linearIsometryEquiv_unitBall (U : E ≃ₗᵢ[ℂ] E) :
    IsBiholomorphicOn U (ball (0 : E) 1) (ball (0 : E) 1) := by
  have hmaps : MapsTo U (ball (0 : E) 1) (ball (0 : E) 1) := fun z hz ↦ by
    simpa [mem_ball_zero_iff, U.norm_map] using hz
  have hsymm_maps : MapsTo U.symm (ball (0 : E) 1) (ball (0 : E) 1) := fun z hz ↦ by
    simpa [mem_ball_zero_iff, U.symm.norm_map] using hz
  exact IsBiholomorphicOn.of_inv U.toContinuousLinearEquiv.differentiable.differentiableOn
    U.symm.toContinuousLinearEquiv.differentiable.differentiableOn hmaps hsymm_maps
    (fun z _ ↦ U.symm_apply_apply z) (fun z _ ↦ U.apply_symm_apply z)

/-- For `a ∈ Metric.ball (0 : E) 1` and `U : E ≃ₗᵢ[ℂ] E`, `unitBallTwistAut a U` is a
biholomorphic automorphism of `Metric.ball (0 : E) 1`. -/
theorem isBiholomorphicOn_unitBallTwistAut {a : E} (ha : a ∈ ball (0 : E) 1) (U : E ≃ₗᵢ[ℂ] E) :
    IsBiholomorphicOn (unitBallTwistAut a U) (ball (0 : E) 1) (ball (0 : E) 1) :=
  (isBiholomorphicOn_linearIsometryEquiv_unitBall U).comp (isBiholomorphicOn_unitBallMobius ha)

end UnitBallAutomorphisms

section UnitBallJacobianAndOperators

/-- Uniform upper bound `‖det D_ℂ φ_a(y)‖ ≤ (1 - ‖a‖)⁻¹ ^ (n + 1)` on `Metric.ball 0 1`. -/
theorem unitBallMobius_norm_det_fderiv_le {n : ℕ} {a y : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hy : y ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ‖LinearMap.det (fderiv ℂ (unitBallMobius a) y).toLinearMap‖ ≤ (1 - ‖a‖)⁻¹ ^ (n + 1) := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hy_lt : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha_lt
  have h1a2 : 1 - ‖a‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖a‖]
  have hinner_le : ‖inner ℂ a y‖ ≤ ‖a‖ := by
    calc ‖inner ℂ a y‖ ≤ ‖a‖ * ‖y‖ := norm_inner_le_norm a y
      _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hy_lt.le (norm_nonneg a)
      _ = ‖a‖ := mul_one _
  have hden_ge : 1 - ‖a‖ ≤ ‖1 - inner ℂ a y‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖1 - inner ℂ a y‖ + ‖inner ℂ a y‖ := by
      simpa using norm_add_le (1 - inner ℂ a y) (inner ℂ a y)
    rw [norm_one] at htri
    linarith
  have hratio : (1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a y‖ ^ 2 ≤ ((1 - ‖a‖)⁻¹) ^ 2 := by
    have hden_sq : (1 - ‖a‖) ^ 2 ≤ ‖1 - inner ℂ a y‖ ^ 2 :=
      pow_le_pow_left₀ h1a.le hden_ge 2
    rw [inv_pow]
    calc (1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a y‖ ^ 2
        ≤ 1 / ‖1 - inner ℂ a y‖ ^ 2 :=
            div_le_div_of_nonneg_right h1a2 (sq_nonneg _)
      _ ≤ 1 / (1 - ‖a‖) ^ 2 :=
            one_div_le_one_div_of_le (sq_pos_of_pos h1a) hden_sq
      _ = ((1 - ‖a‖) ^ 2)⁻¹ := one_div _
  have hratio_nn : 0 ≤ (1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a y‖ ^ 2 :=
    div_nonneg (by nlinarith [norm_nonneg a]) (sq_nonneg _)
  have hsq := norm_det_fderiv_complex_unitBallMobius_sq ha (ball_subset_closedBall hy)
  have hdet_sq : ‖LinearMap.det (fderiv ℂ (unitBallMobius a) y).toLinearMap‖ ^ 2 ≤
      ((1 - ‖a‖)⁻¹ ^ (n + 1)) ^ 2 := by
    change ‖(fderiv ℂ (unitBallMobius a) y).det‖ ^ 2 ≤ ((1 - ‖a‖)⁻¹ ^ (n + 1)) ^ 2 at *
    rw [hsq, ← pow_mul, mul_comm (n + 1) 2, pow_mul]
    exact pow_le_pow_left₀ hratio_nn hratio (n + 1)
  exact le_of_sq_le_sq hdet_sq (by positivity)

/-- Uniform inverse complex Jacobian determinant bound for `U` alone on `ball (0 : E) 1`. -/
theorem linearIsometryEquiv_inv_norm_det_fderiv_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (U : E ≃ₗᵢ[ℂ] E)
    {ψ : E → E} (hl : LeftInvOn ψ U (ball (0 : E) 1)) (y : E) (hy : y ∈ ball (0 : E) 1) :
    ‖LinearMap.det (fderiv ℂ ψ y).toLinearMap‖ ≤ 1 := by
  have hev : ψ =ᶠ[𝓝 y] U.symm := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun w hw ↦ ?_
    have hsw : U.symm w ∈ ball (0 : E) 1 := by simpa [mem_ball_zero_iff, U.symm.norm_map] using hw
    simpa [U.apply_symm_apply] using hl hsw
  have hfd : fderiv ℂ ψ y = U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [hev.fderiv_eq]
    exact U.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [hfd]
  exact (norm_det_linearIsometryEquiv_eq_one U.symm).le

/-- Uniform inverse complex Jacobian determinant bound for `unitBallTwistAut a U` on
`Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`. -/
theorem unitBallTwistAut_inv_norm_det_fderiv_le {n : ℕ}
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    {ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hl : LeftInvOn ψ (unitBallTwistAut a U) (ball (0 : EuclideanSpace ℂ (Fin n)) 1))
    {y : EuclideanSpace ℂ (Fin n)} (hy : y ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ‖LinearMap.det (fderiv ℂ ψ y).toLinearMap‖ ≤ (1 - ‖a‖)⁻¹ ^ (n + 1) := by
  let ψ₀ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
    fun w ↦ unitBallMobius a (U.symm w)
  have hev : ψ =ᶠ[𝓝 y] ψ₀ := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun w hw ↦ ?_
    have hsw : U.symm w ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
      simpa [mem_ball_zero_iff, U.symm.norm_map] using hw
    have hmsw : unitBallMobius a (U.symm w) ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      mapsTo_unitBallMobius ha hsw
    have htw : unitBallTwistAut a U (unitBallMobius a (U.symm w)) = w := by
      rw [unitBallTwistAut_apply, unitBallMobius_unitBallMobius ha hsw, U.apply_symm_apply]
    simpa only [ψ₀, htw] using hl hmsw
  have hsuy : U.symm y ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    simpa [mem_ball_zero_iff, U.symm.norm_map] using hy
  have hd_mob : DifferentiableAt ℂ (unitBallMobius a) (U.symm y) :=
    (differentiableOn_unitBallMobius ha).differentiableAt (isOpen_ball.mem_nhds hsuy)
  have hd_us : HasFDerivAt U.symm U.symm.toContinuousLinearMap y :=
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hcomp : HasFDerivAt ψ₀
      ((fderiv ℂ (unitBallMobius a) (U.symm y)).comp U.symm.toContinuousLinearMap) y :=
    hd_mob.hasFDerivAt.comp y hd_us
  rw [hev.fderiv_eq, hcomp.fderiv]
  change ‖LinearMap.det ((fderiv ℂ (unitBallMobius a) (U.symm y)).toLinearMap.comp
      U.symm.toLinearMap)‖ ≤ _
  rw [LinearMap.det_comp, norm_mul, norm_det_linearIsometryEquiv_eq_one U.symm, mul_one]
  exact unitBallMobius_norm_det_fderiv_le ha hsuy

/-- Bounded composition operator on `bergmanSpace volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1)`
induced by `unitBallTwistAut a U`. -/
def unitBallTwistAutBergmanAutCompOp {n : ℕ} {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    bergmanSpace (volume : Measure (EuclideanSpace ℂ (Fin n)))
        (ball (0 : EuclideanSpace ℂ (Fin n)) 1) →L[ℂ]
      bergmanSpace (volume : Measure (EuclideanSpace ℂ (Fin n)))
        (ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
  bergmanAutCompOp (volume : Measure (EuclideanSpace ℂ (Fin n))) isOpen_ball
    (isBiholomorphicOn_unitBallTwistAut ha U) ((1 - ‖a‖)⁻¹ ^ (n + 1))
    (pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (mem_ball_zero_iff.mp ha).le)) _)
    (fun _ hl _ _ hy ↦ unitBallTwistAut_inv_norm_det_fderiv_le ha U hl hy)

/-- Definitional expansion of `Complex.unitBallTwistAutBergmanAutCompOp`. -/
theorem unitBallTwistAutBergmanAutCompOp_def {n : ℕ} {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    unitBallTwistAutBergmanAutCompOp ha U =
      bergmanAutCompOp (volume : Measure (EuclideanSpace ℂ (Fin n))) isOpen_ball
        (isBiholomorphicOn_unitBallTwistAut ha U) ((1 - ‖a‖)⁻¹ ^ (n + 1))
        (pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (mem_ball_zero_iff.mp ha).le)) _)
        (fun _ hl _ _ hy ↦ unitBallTwistAut_inv_norm_det_fderiv_le ha U hl hy) := by
  rfl

/-- Representative evaluation of `Complex.unitBallTwistAutBergmanAutCompOp`. -/
@[simp, grind =]
theorem unitBallTwistAutBergmanAutCompOp_representative {n : ℕ} {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (u : bergmanSpace (volume : Measure (EuclideanSpace ℂ (Fin n)))
      (ball (0 : EuclideanSpace ℂ (Fin n)) 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    BergmanSpace.representative (unitBallTwistAutBergmanAutCompOp ha U u) z =
      BergmanSpace.representative u (unitBallTwistAut a U z) :=
  bergmanAutCompOp_representative _ _ _ _ _ _ u hz

/-- Bounded composition operator on `bergmanSpace μ (ball (0 : E) 1)` induced by a unitary
equivalence `U : E ≃ₗᵢ[ℂ] E`. -/
def linearIsometryEquivBergmanAutCompOp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (U : E ≃ₗᵢ[ℂ] E) :
    bergmanSpace μ (ball (0 : E) 1) →L[ℂ] bergmanSpace μ (ball (0 : E) 1) :=
  bergmanAutCompOp μ isOpen_ball (isBiholomorphicOn_linearIsometryEquiv_unitBall U) 1
    zero_le_one (fun _ hl _ y hy ↦ linearIsometryEquiv_inv_norm_det_fderiv_le U hl y hy)

/-- Definitional expansion of `Complex.linearIsometryEquivBergmanAutCompOp`. -/
theorem linearIsometryEquivBergmanAutCompOp_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (U : E ≃ₗᵢ[ℂ] E) :
    linearIsometryEquivBergmanAutCompOp μ U =
      bergmanAutCompOp μ isOpen_ball (isBiholomorphicOn_linearIsometryEquiv_unitBall U) 1
        zero_le_one (fun _ hl _ y hy ↦ linearIsometryEquiv_inv_norm_det_fderiv_le U hl y hy) := by
  rfl

/-- Representative evaluation of `Complex.linearIsometryEquivBergmanAutCompOp`. -/
@[simp, grind =]
theorem linearIsometryEquivBergmanAutCompOp_representative {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (U : E ≃ₗᵢ[ℂ] E)
    (u : bergmanSpace μ (ball (0 : E) 1)) {z : E} (hz : z ∈ ball (0 : E) 1) :
    BergmanSpace.representative (linearIsometryEquivBergmanAutCompOp μ U u) z =
      BergmanSpace.representative u (U z) :=
  bergmanAutCompOp_representative _ _ _ _ _ _ u hz

/-- **Unit ball Berezin transform of any composition operator**: if `T` acts on
`bergmanSpace volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1)` (`n ≥ 1`) by precomposition with
`φ : ball 0 1 → ball 0 1`, then for every `z ∈ ball 0 1`,
`bergmanBerezinTransform volume isOpen_ball T z = ((1 - ‖z‖ ^ 2 : ℂ) / (1 - ⟪z, φ z⟫_ℂ)) ^ (n + 1)`.
-/
theorem bergmanBerezinTransform_unitBall_compOp {n : ℕ} [NeZero n]
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (hφ_maps : MapsTo φ (ball (0 : EuclideanSpace ℂ (Fin n)) 1)
      (ball (0 : EuclideanSpace ℂ (Fin n)) 1))
    (T : bergmanSpace (volume : Measure (EuclideanSpace ℂ (Fin n)))
        (ball (0 : EuclideanSpace ℂ (Fin n)) 1) →L[ℂ]
      bergmanSpace (volume : Measure (EuclideanSpace ℂ (Fin n)))
        (ball (0 : EuclideanSpace ℂ (Fin n)) 1))
    (hT : ∀ u, ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      BergmanSpace.representative (T u) z = BergmanSpace.representative u (φ z))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    bergmanBerezinTransform (volume : Measure (EuclideanSpace ℂ (Fin n))) isOpen_ball T z =
      (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - ⟪z, φ z⟫_ℂ)) ^ (n + 1) := by
  rw [bergmanBerezinTransform_compOp isOpen_ball isBounded_ball φ hφ_maps T hT hz,
    bergmanKernel_unitBall_eq (hφ_maps hz) hz, bergmanKernel_unitBall_eq hz hz]
  have hpi : (Real.pi : ℂ) ^ n ≠ 0 := pow_ne_zero n (ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hconst_ne : ((n.factorial : ℂ) / (Real.pi : ℂ) ^ n) ≠ 0 := div_ne_zero hfac hpi
  have hzz : 1 - ⟪z, z⟫_ℂ = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow,
      ← ofReal_one, ← ofReal_sub]
  rw [mul_div_mul_left _ _ hconst_ne, hzz, inv_div_inv, div_pow]

/-- **Unit disk Berezin transform of any composition operator**: if `T` acts on
`bergmanSpace volume (ball (0 : ℂ) 1)` by precomposition with `φ : ball 0 1 → ball 0 1`, then
for every `z ∈ ball 0 1`,
`bergmanBerezinTransform volume isOpen_ball T z = ((1 - ‖z‖ ^ 2 : ℂ) / (1 - φ z * star z)) ^ 2`.
-/
theorem bergmanBerezinTransform_unitDisk_compOp (φ : ℂ → ℂ)
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (T : bergmanSpace (volume : Measure ℂ) (ball (0 : ℂ) 1) →L[ℂ]
      bergmanSpace (volume : Measure ℂ) (ball (0 : ℂ) 1))
    (hT : ∀ u, ∀ z ∈ ball (0 : ℂ) 1,
      BergmanSpace.representative (T u) z = BergmanSpace.representative u (φ z))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanBerezinTransform (volume : Measure ℂ) isOpen_ball T z =
      (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - φ z * star z)) ^ 2 := by
  rw [bergmanBerezinTransform_compOp isOpen_ball isBounded_ball φ hφ_maps T hT hz,
    bergmanKernel_unitDisk_eq (hφ_maps hz) hz, bergmanKernel_unitDisk_eq hz hz]
  have hpi : ((Real.pi : ℂ)⁻¹) ≠ 0 := inv_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hzz : 1 - z * star z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj']
    push_cast; rfl
  rw [mul_div_mul_left _ _ hpi, hzz, inv_div_inv, div_pow]

end UnitBallJacobianAndOperators

/-! ### Exact Denominator Identities for Rudin's Möbius Involutions -/

section MobiusDenominators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Exact algebraic expansion of `1 - ⟪z, unitBallMobius a z⟫_ℂ` for `a ≠ 0` and
`a, z ∈ Metric.ball (0 : E) 1`. -/
theorem one_sub_inner_right_unitBallMobius {a z : E} (ha0 : a ≠ 0)
    (ha : a ∈ ball (0 : E) 1) (hz : z ∈ ball (0 : E) 1) :
    1 - ⟪z, unitBallMobius a z⟫_ℂ =
      (((‖a‖ ^ 2 * (1 - 2 * (⟪a, z⟫_ℂ).re) +
          (1 - Real.sqrt (1 - ‖a‖ ^ 2)) * ‖⟪a, z⟫_ℂ‖ ^ 2 +
          Real.sqrt (1 - ‖a‖ ^ 2) * ‖a‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ)) /
        (((‖a‖ ^ 2 : ℝ) : ℂ) * (1 - ⟪a, z⟫_ℂ)) := by
  have ha_ne_c : (‖a‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
  let c : ℂ := ⟪a, z⟫_ℂ
  have hden1 : 1 - c ≠ 0 := one_sub_inner_ne_zero_of_mem_ball_closedBall ha
    (ball_subset_closedBall hz)
  have hza : ⟪z, a⟫_ℂ = star c := by
    rw [RCLike.star_def]; exact (inner_conj_symm (𝕜 := ℂ) z a).symm
  have hzz : ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow]
  have hc_mul : c * star c = (‖c‖ : ℂ) ^ 2 := by
    rw [RCLike.star_def, Complex.mul_conj']
  have hc_add : c + star c = (2 : ℂ) * (c.re : ℂ) := by
    rw [RCLike.star_def, Complex.add_conj]; push_cast; ring
  rw [unitBallMobius_of_ne_zero ha0, inner_smul_right, inner_sub_right, inner_sub_right,
    inner_smul_right, inner_smul_right, inner_sub_right, inner_smul_right]
  rw [show ⟪z, a⟫_ℂ = star c from hza, show ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) from hzz,
    show ⟪a, z⟫_ℂ = c from rfl, show (‖a‖ : ℂ) ^ 2 = ((‖a‖ ^ 2 : ℝ) : ℂ) from (ofReal_pow _ _).symm]
  push_cast
  rw [← hc_mul, ← hc_add]
  field_simp [hden1, ha_ne_c]
  ring

/-- Exact algebraic expansion of `1 + ⟪z, unitBallMobius a z⟫_ℂ` (`1 - ⟪z, -unitBallMobius a z⟫_ℂ`)
for `a ≠ 0` and `a, z ∈ Metric.ball (0 : E) 1`. -/
theorem one_add_inner_right_unitBallMobius {a z : E} (ha0 : a ≠ 0)
    (ha : a ∈ ball (0 : E) 1) (hz : z ∈ ball (0 : E) 1) :
    1 + ⟪z, unitBallMobius a z⟫_ℂ =
      (((‖a‖ ^ 2 - (1 - Real.sqrt (1 - ‖a‖ ^ 2)) * ‖⟪a, z⟫_ℂ‖ ^ 2 -
          Real.sqrt (1 - ‖a‖ ^ 2) * ‖a‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) -
          2 * I * (((‖a‖ ^ 2 : ℝ) : ℂ) * ((⟪a, z⟫_ℂ).im : ℂ))) /
        (((‖a‖ ^ 2 : ℝ) : ℂ) * (1 - ⟪a, z⟫_ℂ)) := by
  have ha_ne_c : (‖a‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
  let c : ℂ := ⟪a, z⟫_ℂ
  have hden1 : 1 - c ≠ 0 := one_sub_inner_ne_zero_of_mem_ball_closedBall ha
    (ball_subset_closedBall hz)
  have hza : ⟪z, a⟫_ℂ = star c := by
    rw [RCLike.star_def]; exact (inner_conj_symm (𝕜 := ℂ) z a).symm
  have hzz : ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow]
  have hc_mul : c * star c = (‖c‖ : ℂ) ^ 2 := by
    rw [RCLike.star_def, Complex.mul_conj']
  have hc_sub : c - star c = (2 : ℂ) * I * (c.im : ℂ) := by
    rw [RCLike.star_def, Complex.sub_conj]; push_cast; ring
  rw [unitBallMobius_of_ne_zero ha0, inner_smul_right, inner_sub_right, inner_sub_right,
    inner_smul_right, inner_smul_right, inner_sub_right, inner_smul_right]
  rw [show ⟪z, a⟫_ℂ = star c from hza, show ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) from hzz,
    show ⟪a, z⟫_ℂ = c from rfl, show (‖a‖ : ℂ) ^ 2 = ((‖a‖ ^ 2 : ℝ) : ℂ) from (ofReal_pow _ _).symm]
  push_cast
  rw [show (2 : ℂ) * I * ((‖a‖ : ℂ) ^ 2 * (c.im : ℂ)) = (‖a‖ : ℂ) ^ 2 * ((2 : ℂ) * I * (c.im : ℂ))
    by ring, ← hc_mul, ← hc_sub]
  field_simp [hden1, ha_ne_c]
  ring

end MobiusDenominators

/-! ### Non-Vacuity and Separation Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section BallWitnesses

/-- Non-vacuity and separation witness on `EuclideanSpace ℂ (Fin 2)`: the identity operator and
the twisted automorphism composition operator for `a = (1 / 2 : ℂ) • EuclideanSpace.single 0 1`
have distinct Berezin ranges (`{1}` versus a range containing a point strictly inside `(0, 1)`). -/
theorem exists_bergmanBallBerezinRange_ne :
    Nontrivial (bergmanSpace (volume : Measure (EuclideanSpace ℂ (Fin 2)))
        (ball (0 : EuclideanSpace ℂ (Fin 2)) 1)) ∧
      ∃ (T₁ T₂ : bergmanSpace (volume : Measure (EuclideanSpace ℂ (Fin 2)))
            (ball (0 : EuclideanSpace ℂ (Fin 2)) 1) →L[ℂ]
          bergmanSpace (volume : Measure (EuclideanSpace ℂ (Fin 2)))
            (ball (0 : EuclideanSpace ℂ (Fin 2)) 1)),
        bergmanBerezinRange (volume : Measure (EuclideanSpace ℂ (Fin 2))) isOpen_ball T₁ ≠
          bergmanBerezinRange (volume : Measure (EuclideanSpace ℂ (Fin 2))) isOpen_ball T₂ := by
  have hnt : Nontrivial (bergmanSpace (volume : Measure (EuclideanSpace ℂ (Fin 2)))
      (ball (0 : EuclideanSpace ℂ (Fin 2)) 1)) := by
    obtain ⟨u, hu0, hu_mem⟩ :=
      exists_mem_bergmanSpace_witness (volume : Measure (EuclideanSpace ℂ (Fin 2)))
    exact ⟨⟨⟨u, hu_mem⟩, 0, fun h ↦ hu0 (congrArg Subtype.val h)⟩⟩
  let a : EuclideanSpace ℂ (Fin 2) := (1 / 2 : ℂ) • EuclideanSpace.single 0 1
  have ha_norm : ‖a‖ = 1 / 2 := by
    have he : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
    rw [norm_smul, he, mul_one, norm_div, norm_one, Complex.norm_ofNat]
  have ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    rw [mem_ball_zero_iff, ha_norm]; norm_num
  let T₁ := linearIsometryEquivBergmanAutCompOp (volume : Measure (EuclideanSpace ℂ (Fin 2)))
    (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 2)))
  let T₂ := unitBallTwistAutBergmanAutCompOp ha
    (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 2)))
  refine ⟨hnt, T₁, T₂, fun heq ↦ ?_⟩
  have hT₁_eq : T₁ = ContinuousLinearMap.id ℂ _ := by
    refine ContinuousLinearMap.ext fun u ↦ BergmanSpace.ext isOpen_ball fun z hz ↦ ?_
    rw [linearIsometryEquivBergmanAutCompOp_representative _ _ u hz,
      ContinuousLinearMap.id_apply]
    rfl
  have hR₁ : bergmanBerezinRange (volume : Measure (EuclideanSpace ℂ (Fin 2)))
      isOpen_ball T₁ = {1} := by
    rw [hT₁_eq]
    exact bergmanBerezinRange_id isOpen_ball isBounded_ball ⟨0, mem_ball_self zero_lt_one⟩
  let z : EuclideanSpace ℂ (Fin 2) := (1 / 2 : ℂ) • EuclideanSpace.single 1 1
  have hz_norm : ‖z‖ = 1 / 2 := by
    have he : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℂ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 1
    rw [norm_smul, he, mul_one, norm_div, norm_one, Complex.norm_ofNat]
  have hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    rw [mem_ball_zero_iff, hz_norm]; norm_num
  have hT₂_val : bergmanBerezinTransform (volume : Measure (EuclideanSpace ℂ (Fin 2)))
      isOpen_ball T₂ z ≠ 1 := by
    rw [bergmanBerezinTransform_unitBall_compOp (unitBallTwistAut a (LinearIsometryEquiv.refl ℂ _))
      (isBiholomorphicOn_iff.mp (isBiholomorphicOn_unitBallTwistAut ha _)).2.1.mapsTo T₂
      (fun u _ hw ↦ bergmanAutCompOp_representative volume isOpen_ball _ _ _ _ u hw) hz]
    have haz : ⟪a, z⟫_ℂ = 0 := by
      have horth : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
          EuclideanSpace.single 1 1⟫_ℂ = 0 :=
        (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide)
      dsimp only [a, z]
      rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
    have hza : ⟪z, a⟫_ℂ = 0 := by rw [← inner_conj_symm, haz, map_zero]
    have ha0 : a ≠ 0 := by intro h0; rw [h0, norm_zero] at ha_norm; norm_num at ha_norm
    have hzz : ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow]
    have hinner_mob : ⟪z, unitBallTwistAut a (LinearIsometryEquiv.refl ℂ _) z⟫_ℂ =
        -((Real.sqrt (1 - ‖a‖ ^ 2) * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [unitBallTwistAut_apply,
        show LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 2)) (unitBallMobius a z) =
          unitBallMobius a z from rfl,
        unitBallMobius_of_ne_zero ha0, haz, zero_div, zero_smul, sub_zero, sub_zero,
        inv_one, one_smul, sub_zero, inner_sub_right, hza, inner_smul_right, hzz, zero_sub,
        ← ofReal_mul]
    rw [hinner_mob, sub_neg_eq_add, ← ofReal_one, ← ofReal_add, ← ofReal_div, ← ofReal_pow]
    intro h1
    have hre := ofReal_injective h1
    have hs_pos : 0 < Real.sqrt (1 - ‖a‖ ^ 2) := by
      rw [ha_norm]; exact Real.sqrt_pos.mpr (by norm_num)
    have hz_pos : 0 < ‖z‖ ^ 2 := by rw [hz_norm]; norm_num
    have hden_gt : 1 < 1 + Real.sqrt (1 - ‖a‖ ^ 2) * ‖z‖ ^ 2 := by
      linarith [mul_pos hs_pos hz_pos]
    have hnum_lt : 1 - ‖z‖ ^ 2 < 1 := by linarith
    have hfrac_lt : (1 - ‖z‖ ^ 2) / (1 + Real.sqrt (1 - ‖a‖ ^ 2) * ‖z‖ ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hfrac_nn : 0 ≤ (1 - ‖z‖ ^ 2) / (1 + Real.sqrt (1 - ‖a‖ ^ 2) * ‖z‖ ^ 2) := by
      rw [hz_norm]; positivity
    have hpow_lt : ((1 - ‖z‖ ^ 2) / (1 + Real.sqrt (1 - ‖a‖ ^ 2) * ‖z‖ ^ 2)) ^ 3 < 1 :=
      pow_lt_one₀ hfrac_nn hfrac_lt (by norm_num)
    linarith
  have hmem : bergmanBerezinTransform (volume : Measure (EuclideanSpace ℂ (Fin 2)))
      isOpen_ball T₂ z ∈
      bergmanBerezinRange (volume : Measure (EuclideanSpace ℂ (Fin 2))) isOpen_ball T₁ := by
    rw [heq]
    exact (mem_bergmanBerezinRange_iff isOpen_ball).mpr ⟨z, hz, rfl⟩
  rw [hR₁, Set.mem_singleton_iff] at hmem
  exact hT₂_val hmem

end BallWitnesses

end Complex
