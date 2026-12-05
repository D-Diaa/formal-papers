module

public import PaperLib.Geometry.Hyperbolic.PattersonSullivan.PoincareBall
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Fuchsian Boundary Measures, Real Möbius Calculus, and Poincaré Ball Bounds

This module specializes two-dimensional conformal density theory on `HypSphere 1 = ∂ℍ²` to the
projective real line `OnePoint ℝ = ℝ ∪ {∞}` and its real affine line `ℝ`, establishing the
boundary homeomorphism and `PSL(2, ℝ)` equivariance, real Möbius calculus and transpose
involution on `SL(2, ℝ)`, Euclidean-boundedness vs. limit-set criteria in the Poincaré ball,
and the spherical Poisson kernel and real-line conformal equivariance formulas.

## Main declarations

* `PaperLib.HyperbolicConformal.onePointToHypSphere1`,
  `PaperLib.HyperbolicConformal.realToHypSphere1`:
  canonical homeomorphism `OnePoint ℝ ≃ₜ HypSphere 1` sending `∞ ↦ (1, 0)` and
  `t ↦ ((t² - 1) / (t² + 1), 2t / (t² + 1))`, its restriction `realToHypSphere1 : ℝ → HypSphere 1`,
  and `PSL(2, ℝ)`-equivariance `onePointToHypSphere1_smul` / `realToHypSphere1_sl2_smul`.
* `PaperLib.HyperbolicConformal.sl2RealDenom`, `PaperLib.HyperbolicConformal.sl2RealAction`,
  `PaperLib.HyperbolicConformal.inversionSL`, `PaperLib.HyperbolicConformal.transposeSL`: real
  Möbius action on `ℝ`, composition/inverse laws, first and second derivatives
  (`hasDerivAt_sl2RealAction`, `hasDerivAt_deriv_sl2RealAction`, `deriv_deriv_sl2RealAction_div`),
  interval monotonicity and images, transpose involution
  `transposeSL A = inversionSL * A⁻¹ * inversionSL⁻¹`, and exact hyperbolic displacement invariance
  (`cosh_hypDist_I_smul_I`, `dist_I_transposeSL_smul_I`).
* `PaperLib.HyperbolicConformal.norm_sub_poincareBallEmbed_infty_sq`,
  `PaperLib.HyperbolicConformal.norm_sub_poincareBallEmbed_real_sq`,
  `PaperLib.HyperbolicConformal.onePoint_infty_notMem_limitSet_of_bounded`,
  `PaperLib.HyperbolicConformal.realToHypSphere1_mem_limitSet_iff`: exact Poincaré ball distance
  formulas to boundary points `∞` and `x ∈ ℝ`, showing bounded orbits in `ℍ` keep `∞` out of
  `limitSet` and characterizing `realToHypSphere1 x ∈ limitSet V` by sequences converging to `x`
  in `ℂ`.
* `PaperLib.HyperbolicConformal.poissonKernel_hypOrigin_sl2Inv_realToHypSphere1`,
  `PaperLib.HyperbolicConformal.poissonKernel_hypOrigin_sl2Inv_infty`,
  `PaperLib.HyperbolicConformal.realMeasureOfConformalDensity`,
  `PaperLib.HyperbolicConformal.integral_realMeasureOfConformalDensity_eq_sl2RealAction`:
  explicit spherical Poisson kernel formula, pushforward/pullback of a `ConformalDensity 1 D` to
  `ℝ`, conformal transformation integral identity on `ℝ`, and concrete witnesses for `areaDensity 1`
  under `Matrix.SpecialLinearGroup.dilation` and `inversionSL`.

## References

* S. J. Patterson, *The limit set of a Fuchsian group*, Acta Math. 136 (1976), 241–273,
  DOI `10.1007/BF02392046`.
* A. F. Beardon, *The Geometry of Discrete Groups*, Springer, 1983,
  DOI `10.1007/978-1-4612-1146-4`.
* P. J. Nicholls, *The Ergodic Theory of Discrete Groups*, Cambridge University Press, 1989,
  DOI `10.1017/CBO9780511600678`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real InnerProductSpace Matrix MatrixGroups UpperHalfPlane OnePoint

namespace PaperLib.HyperbolicConformal

open TauCeti TauCeti.Mostow TauCeti.Mostow.LorentzGroup

private theorem norm_sq_euclid_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-! ### Part 1: Boundary Sphere `HypSphere 1` ↔ Projective Real Line `OnePoint ℝ` -/

section OnePointSphere

/-- Underlying bijection `OnePoint ℝ ≃ HypSphere 1` identifying `∞ ↦ (1, 0)` and
`t ↦ ((t² - 1)/(t² + 1), 2t/(t² + 1))`. -/
@[expose] def onePointEquivHypSphere1 : OnePoint ℝ ≃ HypSphere 1 where
  toFun
    | (∞ : OnePoint ℝ) => ⟨WithLp.toLp 2 ![1, 0], by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
        nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))]⟩
    | (t : ℝ) => ⟨WithLp.toLp 2 ![(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1)], by
        rw [mem_sphere_zero_iff_norm]
        have hd : (0 : ℝ) < t ^ 2 + 1 := by positivity
        have hsq : ‖(WithLp.toLp 2 ![(t ^ 2 - 1) / (t ^ 2 + 1),
            2 * t / (t ^ 2 + 1)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          field_simp [hd.ne']; ring
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(t ^ 2 - 1) / (t ^ 2 + 1),
          2 * t / (t ^ 2 + 1)] : EuclideanSpace ℝ (Fin 2))]⟩
  invFun θ :=
    if (θ : EuclideanSpace ℝ (Fin 2)) 0 = 1 then (∞ : OnePoint ℝ)
    else (((θ : EuclideanSpace ℝ (Fin 2)) 1 / (1 - (θ : EuclideanSpace ℝ (Fin 2)) 0) : ℝ) :
      OnePoint ℝ)
  left_inv p := by
    dsimp only
    induction p using OnePoint.rec with
    | infty => simp only [Matrix.cons_val_zero, ↓reduceIte]
    | coe t =>
      have hd : (0 : ℝ) < t ^ 2 + 1 := by positivity
      have hne : (t ^ 2 - 1) / (t ^ 2 + 1) ≠ 1 := by
        intro h; have := (div_eq_one_iff_eq hd.ne').mp h; linarith
      dsimp only
      change (if (t ^ 2 - 1) / (t ^ 2 + 1) = 1 then (∞ : OnePoint ℝ)
        else (((2 * t / (t ^ 2 + 1)) / (1 - (t ^ 2 - 1) / (t ^ 2 + 1)) : ℝ) : OnePoint ℝ)) =
        (t : OnePoint ℝ)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), OnePoint.coe_eq_coe]
      have hden : 1 - (t ^ 2 - 1) / (t ^ 2 + 1) ≠ 0 := sub_ne_zero.mpr hne.symm
      field_simp [hd.ne', hden]; ring
  right_inv θ := by
    dsimp only
    set x := (θ : EuclideanSpace ℝ (Fin 2)) 0
    set y := (θ : EuclideanSpace ℝ (Fin 2)) 1
    have hsq : x ^ 2 + y ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (θ : EuclideanSpace ℝ (Fin 2))
      rw [hypSphere_norm, one_pow, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs, x, y] using h.symm
    by_cases hx : x = 1
    · have hy : y = 0 := by nlinarith
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
      apply Subtype.ext; ext i; fin_cases i
      · exact hx.symm
      · exact hy.symm
    · have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
      set t := y / (1 - x)
      have hd : t ^ 2 + 1 = 2 / (1 - x) := by simp only [t]; field_simp [h1mx]; nlinarith
      apply Subtype.ext; ext i; fin_cases i
      · change (t ^ 2 - 1) / (t ^ 2 + 1) = x
        rw [hd]; simp only [t]; field_simp [h1mx]; nlinarith
      · change 2 * t / (t ^ 2 + 1) = y
        rw [hd]; simp only [t]; field_simp [h1mx]

theorem onePointEquivHypSphere1_infty_zero :
    (onePointEquivHypSphere1 (∞ : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := rfl

theorem onePointEquivHypSphere1_infty_one :
    (onePointEquivHypSphere1 (∞ : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl

theorem onePointEquivHypSphere1_coe_zero (t : ℝ) :
    (onePointEquivHypSphere1 (t : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2)) 0 =
      (t ^ 2 - 1) / (t ^ 2 + 1) := rfl

theorem onePointEquivHypSphere1_coe_one (t : ℝ) :
    (onePointEquivHypSphere1 (t : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2)) 1 =
      2 * t / (t ^ 2 + 1) := rfl

/-- Canonical homeomorphism `OnePoint ℝ ≃ₜ HypSphere 1` identifying `ℝ ∪ {∞}` with `S¹ = ∂ℍ²`,
sending `∞ ↦ (1, 0)` and `t ↦ ((t² - 1)/(t² + 1), 2t/(t² + 1))`. -/
@[expose] def onePointToHypSphere1 : OnePoint ℝ ≃ₜ HypSphere 1 := by
  refine Continuous.homeoOfEquivCompactToT2 (f := onePointEquivHypSphere1) ?_
  rw [OnePoint.continuous_iff]
  refine ⟨?_, ?_⟩
  · rw [coclosedCompact_eq_cocompact, hasBasis_cocompact.tendsto_left_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨closedBall (0 : ℝ) (Real.sqrt (4 / ε ^ 2 + 1)), isCompact_closedBall _ _, fun t ht ↦ ?_⟩
    apply hball; rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
    have hgt : Real.sqrt (4 / ε ^ 2 + 1) < |t| := by simpa [mem_closedBall, Real.dist_eq] using ht
    have hsq_gt : 4 / ε ^ 2 + 1 < t ^ 2 := by
      have := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity), sq_abs] at this
    have hd : 0 < t ^ 2 + 1 := by positivity
    have hnorm_sq : ‖(onePointEquivHypSphere1 t : EuclideanSpace ℝ (Fin 2)) -
        (onePointEquivHypSphere1 (∞ : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        4 / (t ^ 2 + 1) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [PiLp.sub_apply, Real.norm_eq_abs,
        sq_abs, onePointEquivHypSphere1_coe_zero, onePointEquivHypSphere1_coe_one,
        onePointEquivHypSphere1_infty_zero, onePointEquivHypSphere1_infty_one]
      field_simp [hd.ne']; ring
    have hlt_sq : 4 / (t ^ 2 + 1) < ε ^ 2 := by
      rw [div_lt_iff₀ hd]
      have h2 := mul_lt_mul_of_pos_right (show 4 / ε ^ 2 < t ^ 2 + 1 by linarith) (pow_pos hε 2)
      rw [div_mul_cancel₀ _ (pow_pos hε 2).ne'] at h2; linarith
    have _hnn := norm_nonneg ((onePointEquivHypSphere1 t : EuclideanSpace ℝ (Fin 2)) -
      (onePointEquivHypSphere1 (∞ : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2)))
    nlinarith [sq_nonneg (‖(onePointEquivHypSphere1 t : EuclideanSpace ℝ (Fin 2)) -
      (onePointEquivHypSphere1 (∞ : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2))‖ - ε)]
  · refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · exact (((continuous_id (X := ℝ)).pow 2).sub continuous_const).div
        (((continuous_id (X := ℝ)).pow 2).add continuous_const) (fun t ↦ by positivity)
    · exact (continuous_const.mul (continuous_id (X := ℝ))).div
        (((continuous_id (X := ℝ)).pow 2).add continuous_const) (fun t ↦ by positivity)

@[simp] theorem onePointToHypSphere1_infty_zero :
    (onePointToHypSphere1 (∞ : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := rfl

@[simp] theorem onePointToHypSphere1_infty_one :
    (onePointToHypSphere1 (∞ : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl

@[simp] theorem onePointToHypSphere1_coe_zero (t : ℝ) :
    (onePointToHypSphere1 (t : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2)) 0 =
      (t ^ 2 - 1) / (t ^ 2 + 1) := rfl

@[simp] theorem onePointToHypSphere1_coe_one (t : ℝ) :
    (onePointToHypSphere1 (t : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2)) 1 =
      2 * t / (t ^ 2 + 1) := rfl

theorem onePointToHypSphere1_symm_apply (θ : HypSphere 1) :
    onePointToHypSphere1.symm θ =
      if (θ : EuclideanSpace ℝ (Fin 2)) 0 = 1 then (∞ : OnePoint ℝ)
      else (((θ : EuclideanSpace ℝ (Fin 2)) 1 / (1 - (θ : EuclideanSpace ℝ (Fin 2)) 0) : ℝ) :
        OnePoint ℝ) := rfl

theorem onePointToHypSphere1_symm_eq_infty_iff (θ : HypSphere 1) :
    onePointToHypSphere1.symm θ = (∞ : OnePoint ℝ) ↔ (θ : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
  rw [onePointToHypSphere1_symm_apply]
  split_ifs with h <;> simp [h, OnePoint.coe_ne_infty]

/-- Canonical embedding `ℝ → HypSphere 1` obtained by restricting `onePointToHypSphere1` to `ℝ`. -/
@[expose] def realToHypSphere1 (x : ℝ) : HypSphere 1 := onePointToHypSphere1 (x : OnePoint ℝ)

theorem realToHypSphere1_def (x : ℝ) :
    realToHypSphere1 x = onePointToHypSphere1 (x : OnePoint ℝ) := by rfl

@[simp] theorem realToHypSphere1_apply_zero (x : ℝ) :
    (realToHypSphere1 x : EuclideanSpace ℝ (Fin 2)) 0 = (x ^ 2 - 1) / (x ^ 2 + 1) := rfl

@[simp] theorem realToHypSphere1_apply_one (x : ℝ) :
    (realToHypSphere1 x : EuclideanSpace ℝ (Fin 2)) 1 = 2 * x / (x ^ 2 + 1) := rfl

theorem realToHypSphere1_continuous : Continuous realToHypSphere1 :=
  onePointToHypSphere1.continuous.comp OnePoint.continuous_coe

theorem realToHypSphere1_injective : Function.Injective realToHypSphere1 :=
  onePointToHypSphere1.injective.comp OnePoint.coe_injective

theorem realToHypSphere1_ne_infty (x : ℝ) :
    realToHypSphere1 x ≠ onePointToHypSphere1 (∞ : OnePoint ℝ) := fun h ↦
  OnePoint.coe_ne_infty x (onePointToHypSphere1.injective h)

theorem range_realToHypSphere1 :
    Set.range realToHypSphere1 = {onePointToHypSphere1 (∞ : OnePoint ℝ)}ᶜ := by
  ext θ
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ realToHypSphere1_ne_infty x, fun hθ ↦ ?_⟩
  have hp : onePointToHypSphere1.symm θ ≠ (∞ : OnePoint ℝ) := fun h ↦
    hθ (Set.mem_singleton_iff.mpr (by rw [← onePointToHypSphere1.apply_symm_apply θ, h]))
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.mp hp
  exact ⟨x, by rw [realToHypSphere1_def, hx, onePointToHypSphere1.apply_symm_apply]⟩

theorem isOpenEmbedding_realToHypSphere1 : Topology.IsOpenEmbedding realToHypSphere1 :=
  onePointToHypSphere1.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

theorem measurableEmbedding_realToHypSphere1 : MeasurableEmbedding realToHypSphere1 :=
  isOpenEmbedding_realToHypSphere1.measurableEmbedding

private theorem smul_sphere_of_lorentzSymMatrix (A : SL(2, ℝ)) (u v k : ℝ) (hk : 0 < k)
    {θ θ' : HypSphere 1}
    (hθ : lorentzSymMatrix (1, (θ : EuclideanSpace ℝ (Fin 2))) = Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => k * u ^ 2 | ⟨0, _⟩, ⟨1, _⟩ => k * (u * v)
      | ⟨1, _⟩, ⟨0, _⟩ => k * (u * v) | ⟨1, _⟩, ⟨1, _⟩ => k * v ^ 2)
    (hne : (A 0 0 * u + A 0 1 * v) ^ 2 + (A 1 0 * u + A 1 1 * v) ^ 2 ≠ 0)
    (hx0 : (θ' : EuclideanSpace ℝ (Fin 2)) 0 =
      ((A 0 0 * u + A 0 1 * v) ^ 2 - (A 1 0 * u + A 1 1 * v) ^ 2) /
        ((A 0 0 * u + A 0 1 * v) ^ 2 + (A 1 0 * u + A 1 1 * v) ^ 2))
    (hx1 : (θ' : EuclideanSpace ℝ (Fin 2)) 1 =
      2 * ((A 0 0 * u + A 0 1 * v) * (A 1 0 * u + A 1 1 * v)) /
        ((A 0 0 * u + A 0 1 * v) ^ 2 + (A 1 0 * u + A 1 1 * v) ^ 2)) :
    θ' = sl2RToLorentz1 A • θ := by
  set p := A 0 0 * u + A 0 1 * v; set q := A 1 0 * u + A 1 1 * v
  set w := sl2RToLorentz1 A (1, (θ : EuclideanSpace ℝ (Fin 2)))
  have hmat : lorentzSymMatrix w = Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => k * p ^ 2 | ⟨0, _⟩, ⟨1, _⟩ => k * (p * q)
      | ⟨1, _⟩, ⟨0, _⟩ => k * (p * q) | ⟨1, _⟩, ⟨1, _⟩ => k * q ^ 2 := by
    rw [show w = sl2RToLorentz1 A (1, (θ : EuclideanSpace ℝ (Fin 2))) from rfl,
      lorentzSymMatrix_sl2RToLorentz1, hθ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, p, q] <;> ring
  have hw0 : w.1 + w.2 0 = k * p ^ 2 := by
    simpa [lorentzSymMatrix_def] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hmat
  have hw1 : w.1 - w.2 0 = k * q ^ 2 := by
    simpa [lorentzSymMatrix_def] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hmat
  have hw01 : w.2 1 = k * (p * q) := by
    simpa [lorentzSymMatrix_def] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hmat
  have hfac : lorentzFactor (sl2RToLorentz1 A) θ = w.1 := by
    simpa [w] using (congrArg Prod.fst (lorentz_apply_null (sl2RToLorentz1 A) θ)).symm
  have hw1_eq : w.1 = k * (p ^ 2 + q ^ 2) / 2 := by linarith
  have hw20 : w.2 0 = k * (p ^ 2 - q ^ 2) / 2 := by linarith
  apply Subtype.ext; ext i; fin_cases i
  · change (θ' : EuclideanSpace ℝ (Fin 2)) 0 = ((sl2RToLorentz1 A • θ : HypSphere 1) :
        EuclideanSpace ℝ (Fin 2)) 0
    rw [smul_sphere_coe, PiLp.smul_apply, smul_eq_mul, hfac, hx0]
    change _ = w.1⁻¹ * w.2 0; rw [hw1_eq, hw20]; field_simp [hk.ne', hne]
  · change (θ' : EuclideanSpace ℝ (Fin 2)) 1 = ((sl2RToLorentz1 A • θ : HypSphere 1) :
        EuclideanSpace ℝ (Fin 2)) 1
    rw [smul_sphere_coe, PiLp.smul_apply, smul_eq_mul, hfac, hx1]
    change _ = w.1⁻¹ * w.2 1; rw [hw1_eq, hw01]; field_simp [hk.ne', hne]

private theorem lorentzSymMatrix_onePoint_infty :
    lorentzSymMatrix (1, (onePointToHypSphere1 (∞ : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2))) =
      Matrix.of fun i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 2 * (1 : ℝ) ^ 2 | ⟨0, _⟩, ⟨1, _⟩ => 2 * ((1 : ℝ) * 0)
        | ⟨1, _⟩, ⟨0, _⟩ => 2 * ((1 : ℝ) * 0) | ⟨1, _⟩, ⟨1, _⟩ => 2 * (0 : ℝ) ^ 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [lorentzSymMatrix_def, Matrix.of_apply, onePointToHypSphere1_infty_zero,
      onePointToHypSphere1_infty_one] <;> norm_num

private theorem lorentzSymMatrix_onePoint_coe (t : ℝ) :
    lorentzSymMatrix (1, (onePointToHypSphere1 (t : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2))) =
      Matrix.of fun i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (2 / (t ^ 2 + 1)) * t ^ 2
        | ⟨0, _⟩, ⟨1, _⟩ => (2 / (t ^ 2 + 1)) * (t * 1)
        | ⟨1, _⟩, ⟨0, _⟩ => (2 / (t ^ 2 + 1)) * (t * 1)
        | ⟨1, _⟩, ⟨1, _⟩ => (2 / (t ^ 2 + 1)) * (1 : ℝ) ^ 2 := by
  have ht1 : t ^ 2 + 1 ≠ 0 := by positivity
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [lorentzSymMatrix_def, Matrix.of_apply, onePointToHypSphere1_coe_zero,
      onePointToHypSphere1_coe_one] <;>
    field_simp [ht1] <;> ring

private theorem sl2_row_sq_sum_ne_zero (A : SL(2, ℝ)) (u v : ℝ) (huv : u ≠ 0 ∨ v ≠ 0) :
    (A 0 0 * u + A 0 1 * v) ^ 2 + (A 1 0 * u + A 1 1 * v) ^ 2 ≠ 0 := by
  intro h0
  have hp : A 0 0 * u + A 0 1 * v = 0 := by nlinarith
  have hq : A 1 0 * u + A 1 1 * v = 0 := by nlinarith
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := A.fin_two_mul_sub_mul_eq_one
  have hu0 : u = 0 := by linear_combination A 1 1 * hp - A 0 1 * hq - u * hdet
  have hv0 : v = 0 := by linear_combination -A 1 0 * hp + A 0 0 * hq - v * hdet
  rcases huv with h | h <;> exact h (by assumption)

/-- `onePointToHypSphere1` intertwines the Möbius action of `PSL(2, ℝ)` on `OnePoint ℝ` with
the `LorentzGroup 1` boundary action on `HypSphere 1` along `psl2RToLorentz1`. -/
theorem onePointToHypSphere1_smul (g : PSL(2, ℝ)) (p : OnePoint ℝ) :
    onePointToHypSphere1 (g • p) = psl2RToLorentz1 g • onePointToHypSphere1 p := by
  induction g using QuotientGroup.induction_on with | H A =>
  rw [OnePoint.pslMk_smul, psl2RToLorentz1_mk]
  set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
  have hgl00 : (Matrix.SpecialLinearGroup.toGL A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = a := rfl
  have hgl01 : (Matrix.SpecialLinearGroup.toGL A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = b := rfl
  have hgl10 : (Matrix.SpecialLinearGroup.toGL A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = c := rfl
  have hgl11 : (Matrix.SpecialLinearGroup.toGL A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = d := rfl
  have hfrac : ∀ (p q : ℝ), q ≠ 0 → p ^ 2 + q ^ 2 ≠ 0 →
      (((p / q) ^ 2 - 1) / ((p / q) ^ 2 + 1) = (p ^ 2 - q ^ 2) / (p ^ 2 + q ^ 2) ∧
        2 * (p / q) / ((p / q) ^ 2 + 1) = 2 * (p * q) / (p ^ 2 + q ^ 2)) := fun p q hq hpq ↦ by
    have h1 : (p / q) ^ 2 + 1 = (p ^ 2 + q ^ 2) / q ^ 2 := by field_simp [hq]
    have h2 : (p / q) ^ 2 - 1 = (p ^ 2 - q ^ 2) / q ^ 2 := by field_simp [hq]
    exact ⟨by rw [h1, h2, div_div_div_cancel_right₀ (pow_ne_zero 2 hq)],
      by rw [h1]; field_simp [hq, hpq]⟩
  induction p using OnePoint.rec with
  | infty =>
    have hne := sl2_row_sq_sum_ne_zero A 1 0 (Or.inl one_ne_zero)
    have hne' : a ^ 2 + c ^ 2 ≠ 0 := by simpa [a, c] using hne
    rw [OnePoint.smul_infty_eq_ite]; split_ifs with hc0
    · have hc0' : c = 0 := hc0
      have ha0 : a ≠ 0 := fun h ↦ hne' (by simp [h, hc0'])
      refine smul_sphere_of_lorentzSymMatrix A 1 0 2 zero_lt_two
        lorentzSymMatrix_onePoint_infty hne ?_ ?_
      · rw [onePointToHypSphere1_infty_zero]
        change 1 = ((a * 1 + b * 0) ^ 2 - (c * 1 + d * 0) ^ 2) /
          ((a * 1 + b * 0) ^ 2 + (c * 1 + d * 0) ^ 2)
        simp only [mul_one, mul_zero, add_zero]; rw [hc0']; field_simp [ha0]; ring
      · rw [onePointToHypSphere1_infty_one]
        change 0 = 2 * ((a * 1 + b * 0) * (c * 1 + d * 0)) /
          ((a * 1 + b * 0) ^ 2 + (c * 1 + d * 0) ^ 2)
        simp [hc0']
    · have hc0' : c ≠ 0 := hc0
      obtain ⟨hx0, hx1⟩ := hfrac a c hc0' hne'
      refine smul_sphere_of_lorentzSymMatrix A 1 0 2 zero_lt_two
        lorentzSymMatrix_onePoint_infty hne ?_ ?_
      · rw [onePointToHypSphere1_coe_zero, hgl00, hgl10]
        simpa [a, c] using hx0
      · rw [onePointToHypSphere1_coe_one, hgl00, hgl10]
        simpa [a, c] using hx1
  | coe t =>
    have hne := sl2_row_sq_sum_ne_zero A t 1 (Or.inr one_ne_zero)
    have hne' : (a * t + b) ^ 2 + (c * t + d) ^ 2 ≠ 0 := by simpa [a, b, c, d] using hne
    rw [OnePoint.smul_some_eq_ite]; split_ifs with hden0
    · have hden0' : c * t + d = 0 := hden0
      have hp : a * t + b ≠ 0 := fun h ↦ hne' (by simp [h, hden0'])
      refine smul_sphere_of_lorentzSymMatrix A t 1 (2 / (t ^ 2 + 1)) (by positivity)
        (lorentzSymMatrix_onePoint_coe t) hne ?_ ?_
      · rw [onePointToHypSphere1_infty_zero]
        change 1 = ((a * t + b * 1) ^ 2 - (c * t + d * 1) ^ 2) /
          ((a * t + b * 1) ^ 2 + (c * t + d * 1) ^ 2)
        simp only [mul_one]; rw [hden0']; field_simp [hp]; ring
      · rw [onePointToHypSphere1_infty_one]
        change 0 = 2 * ((a * t + b * 1) * (c * t + d * 1)) /
          ((a * t + b * 1) ^ 2 + (c * t + d * 1) ^ 2)
        simp [hden0']
    · have hden0' : c * t + d ≠ 0 := hden0
      obtain ⟨hx0, hx1⟩ := hfrac (a * t + b) (c * t + d) hden0' hne'
      refine smul_sphere_of_lorentzSymMatrix A t 1 (2 / (t ^ 2 + 1)) (by positivity)
        (lorentzSymMatrix_onePoint_coe t) hne ?_ ?_
      · rw [onePointToHypSphere1_coe_zero, hgl00, hgl01, hgl10, hgl11]
        simpa [a, b, c, d] using hx0
      · rw [onePointToHypSphere1_coe_one, hgl00, hgl01, hgl10, hgl11]
        simpa [a, b, c, d] using hx1

end OnePointSphere

/-! ### Part 2: Real Möbius Calculus, Transpose Involution, and Displacement -/

section RealMoebius

/-- Real Möbius denominator `c * x + d` for `A = [[a, b], [c, d]] ∈ SL(2, ℝ)`. -/
def sl2RealDenom (A : SL(2, ℝ)) (x : ℝ) : ℝ := A 1 0 * x + A 1 1

theorem sl2RealDenom_def (A : SL(2, ℝ)) (x : ℝ) : sl2RealDenom A x = A 1 0 * x + A 1 1 := by rfl

@[simp] theorem sl2RealDenom_one (x : ℝ) : sl2RealDenom 1 x = 1 := by simp [sl2RealDenom_def]

theorem sl2RealDenom_neg (A : SL(2, ℝ)) (x : ℝ) : sl2RealDenom (-A) x = -sl2RealDenom A x := by
  simp [sl2RealDenom_def]; ring

/-- Real Möbius action `(a * x + b) / (c * x + d)` of `A ∈ SL(2, ℝ)` on `ℝ`. -/
def sl2RealAction (A : SL(2, ℝ)) (x : ℝ) : ℝ :=
  (A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1)

theorem sl2RealAction_def (A : SL(2, ℝ)) (x : ℝ) :
    sl2RealAction A x = (A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1) := by rfl

theorem sl2RealAction_eq_div (A : SL(2, ℝ)) (x : ℝ) :
    sl2RealAction A x = (A 0 0 * x + A 0 1) / sl2RealDenom A x := by rfl

@[simp] theorem sl2RealAction_one (x : ℝ) : sl2RealAction 1 x = x := by simp [sl2RealAction_def]

@[simp]
theorem sl2RealAction_neg (A : SL(2, ℝ)) (x : ℝ) : sl2RealAction (-A) x = sl2RealAction A x := by
  rw [sl2RealAction_def, sl2RealAction_def]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
  rw [show -A 0 0 * x + -A 0 1 = -(A 0 0 * x + A 0 1) by ring,
    show -A 1 0 * x + -A 1 1 = -(A 1 0 * x + A 1 1) by ring, neg_div_neg_eq]

theorem onePoint_pslMk_smul_coe (A : SL(2, ℝ)) {x : ℝ} (hx : sl2RealDenom A x ≠ 0) :
    (A : PSL(2, ℝ)) • (x : OnePoint ℝ) = (sl2RealAction A x : OnePoint ℝ) := by
  have hgl00 : (Matrix.SpecialLinearGroup.toGL A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = A 0 0 := rfl
  have hgl01 : (Matrix.SpecialLinearGroup.toGL A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = A 0 1 := rfl
  have hgl10 : (Matrix.SpecialLinearGroup.toGL A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = A 1 0 := rfl
  have hgl11 : (Matrix.SpecialLinearGroup.toGL A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = A 1 1 := rfl
  rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite, hgl10, hgl11, hgl00, hgl01]
  have hx' : A 1 0 * x + A 1 1 ≠ 0 := hx
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx']; rfl

theorem realToHypSphere1_sl2_smul (A : SL(2, ℝ)) {x : ℝ} (hx : sl2RealDenom A x ≠ 0) :
    sl2RToLorentz1 A • realToHypSphere1 x = realToHypSphere1 (sl2RealAction A x) := by
  rw [realToHypSphere1_def, realToHypSphere1_def, ← onePoint_pslMk_smul_coe A hx,
    onePointToHypSphere1_smul, psl2RToLorentz1_mk]

theorem sl2RealDenom_mul (A B : SL(2, ℝ)) {x : ℝ} (hx : sl2RealDenom B x ≠ 0) :
    sl2RealDenom (A * B) x = sl2RealDenom A (sl2RealAction B x) * sl2RealDenom B x := by
  set c := A 1 0; set d := A 1 1
  set p := B 0 0; set q := B 0 1; set r := B 1 0; set s := B 1 1
  have hx' : r * x + s ≠ 0 := hx
  have h10 : (A * B) 1 0 = c * p + d * r := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, c, d, p, r]
  have h11 : (A * B) 1 1 = c * q + d * s := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, c, d, q, s]
  rw [sl2RealDenom_def, h10, h11, sl2RealDenom_def, sl2RealAction_def, sl2RealDenom_def]
  change (c * p + d * r) * x + (c * q + d * s) = (c * ((p * x + q) / (r * x + s)) + d) * (r * x + s)
  field_simp [hx']; ring

theorem sl2RealAction_mul (A B : SL(2, ℝ)) {x : ℝ} (hxB : sl2RealDenom B x ≠ 0) :
    sl2RealAction (A * B) x = sl2RealAction A (sl2RealAction B x) := by
  set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
  set p := B 0 0; set q := B 0 1; set r := B 1 0; set s := B 1 1
  have hx' : r * x + s ≠ 0 := hxB
  have h00 : (A * B) 0 0 = a * p + b * r := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, a, b, p, r]
  have h01 : (A * B) 0 1 = a * q + b * s := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, a, b, q, s]
  have h10 : (A * B) 1 0 = c * p + d * r := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, c, d, p, r]
  have h11 : (A * B) 1 1 = c * q + d * s := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, c, d, q, s]
  rw [sl2RealAction_def, h00, h01, h10, h11, sl2RealAction_def, sl2RealAction_def]
  change ((a * p + b * r) * x + (a * q + b * s)) / ((c * p + d * r) * x + (c * q + d * s)) =
    (a * ((p * x + q) / (r * x + s)) + b) / (c * ((p * x + q) / (r * x + s)) + d)
  have hdiv : ((p * x + q) / (r * x + s)) * (r * x + s) = p * x + q := div_mul_cancel₀ _ hx'
  have hnum : (a * ((p * x + q) / (r * x + s)) + b) * (r * x + s) =
      (a * p + b * r) * x + (a * q + b * s) := by linear_combination a * hdiv
  have hden : (c * ((p * x + q) / (r * x + s)) + d) * (r * x + s) =
      (c * p + d * r) * x + (c * q + d * s) := by linear_combination c * hdiv
  rw [← hnum, ← hden, mul_div_mul_right _ _ hx']

theorem sl2RealDenom_inv_sl2RealAction (A : SL(2, ℝ)) {x : ℝ} (hx : sl2RealDenom A x ≠ 0) :
    sl2RealDenom A⁻¹ (sl2RealAction A x) = (sl2RealDenom A x)⁻¹ := by
  set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
  have hdet : a * d - b * c = 1 := A.fin_two_mul_sub_mul_eq_one
  have hx' : c * x + d ≠ 0 := hx
  rw [sl2RealDenom_def, sl2RealAction_def, Matrix.SpecialLinearGroup.inv_apply_one_zero,
    Matrix.SpecialLinearGroup.inv_apply_one_one, sl2RealDenom_def]
  change -c * ((a * x + b) / (c * x + d)) + a = (c * x + d)⁻¹
  field_simp [hx']; linear_combination hdet

theorem sl2RealAction_inv (A : SL(2, ℝ)) {x : ℝ} (hx : sl2RealDenom A x ≠ 0) :
    sl2RealAction A⁻¹ (sl2RealAction A x) = x := by
  set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
  have hdet : a * d - b * c = 1 := A.fin_two_mul_sub_mul_eq_one
  have hx' : c * x + d ≠ 0 := hx
  have hinv := sl2RealDenom_inv_sl2RealAction A hx
  rw [sl2RealAction_eq_div, hinv, div_inv_eq_mul, sl2RealAction_def,
    Matrix.SpecialLinearGroup.inv_apply_zero_zero, Matrix.SpecialLinearGroup.inv_apply_zero_one]
  change (d * ((a * x + b) / (c * x + d)) - b) * (c * x + d) = x
  have hdiv : ((a * x + b) / (c * x + d)) * (c * x + d) = a * x + b := div_mul_cancel₀ _ hx'
  have hmul : (d * ((a * x + b) / (c * x + d)) - b) * (c * x + d) =
      d * (a * x + b) - b * (c * x + d) := by linear_combination d * hdiv
  rw [hmul]; dsimp only [a, b, c, d] at hdet; linear_combination x * hdet

theorem sl2RealAction_apply_inv (A : SL(2, ℝ)) {y : ℝ} (hy : sl2RealDenom A⁻¹ y ≠ 0) :
    sl2RealAction A (sl2RealAction A⁻¹ y) = y := by simpa using sl2RealAction_inv A⁻¹ hy

theorem hasDerivAt_sl2RealAction (A : SL(2, ℝ)) {x : ℝ} (hx : sl2RealDenom A x ≠ 0) :
    HasDerivAt (sl2RealAction A) ((sl2RealDenom A x ^ 2)⁻¹) x := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := A.fin_two_mul_sub_mul_eq_one
  have hx' : A 1 0 * x + A 1 1 ≠ 0 := by simpa [sl2RealDenom_def] using hx
  have hnum : HasDerivAt (fun t ↦ A 0 0 * t + A 0 1) (A 0 0) x := by
    simpa using ((hasDerivAt_id x).const_mul (A 0 0)).add_const (A 0 1)
  have hden : HasDerivAt (fun t ↦ A 1 0 * t + A 1 1) (A 1 0) x := by
    simpa using ((hasDerivAt_id x).const_mul (A 1 0)).add_const (A 1 1)
  refine (hnum.div hden hx').congr_deriv ?_
  rw [sl2RealDenom_def,
    show A 0 0 * (A 1 0 * x + A 1 1) - (A 0 0 * x + A 0 1) * A 1 0 = 1 by
      linear_combination hdet, one_div]

theorem deriv_sl2RealAction (A : SL(2, ℝ)) {x : ℝ} (hx : sl2RealDenom A x ≠ 0) :
    deriv (sl2RealAction A) x = (sl2RealDenom A x ^ 2)⁻¹ :=
  (hasDerivAt_sl2RealAction A hx).deriv

theorem hasDerivAt_deriv_sl2RealAction (A : SL(2, ℝ)) {x : ℝ} (hx : sl2RealDenom A x ≠ 0) :
    HasDerivAt (fun t ↦ (sl2RealDenom A t ^ 2)⁻¹) (-2 * A 1 0 / sl2RealDenom A x ^ 3) x := by
  have hden : HasDerivAt (fun t ↦ sl2RealDenom A t) (A 1 0) x := by
    simpa [sl2RealDenom_def] using ((hasDerivAt_id x).const_mul (A 1 0)).add_const (A 1 1)
  have hsq : HasDerivAt (fun t ↦ sl2RealDenom A t ^ 2) (2 * sl2RealDenom A x * A 1 0) x :=
    (hden.pow 2).congr_deriv (by ring)
  refine (hsq.inv (pow_ne_zero 2 hx)).congr_deriv ?_
  field_simp [hx]

theorem hasDerivAt_deriv_sl2RealAction_eq (A : SL(2, ℝ)) {x : ℝ} (hx : sl2RealDenom A x ≠ 0) :
    HasDerivAt (deriv (sl2RealAction A)) (-2 * A 1 0 / sl2RealDenom A x ^ 3) x := by
  have hcont : Continuous (sl2RealDenom A) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hmem : {t : ℝ | sl2RealDenom A t ≠ 0} ∈ 𝓝 x :=
    (isOpen_ne_fun hcont continuous_const).mem_nhds hx
  refine (hasDerivAt_deriv_sl2RealAction A hx).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with t ht
  exact deriv_sl2RealAction A ht

theorem deriv_deriv_sl2RealAction_div (A : SL(2, ℝ)) {x : ℝ} (hx : sl2RealDenom A x ≠ 0) :
    deriv (deriv (sl2RealAction A)) x / deriv (sl2RealAction A) x =
      -2 * A 1 0 / sl2RealDenom A x := by
  rw [(hasDerivAt_deriv_sl2RealAction_eq A hx).deriv, deriv_sl2RealAction A hx]
  field_simp [hx]

theorem sl2RealAction_sub (A : SL(2, ℝ)) {u v : ℝ}
    (hu : sl2RealDenom A u ≠ 0) (hv : sl2RealDenom A v ≠ 0) :
    sl2RealAction A v - sl2RealAction A u = (v - u) / (sl2RealDenom A u * sl2RealDenom A v) := by
  set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
  have hdet : a * d - b * c = 1 := A.fin_two_mul_sub_mul_eq_one
  have hu' : c * u + d ≠ 0 := hu; have hv' : c * v + d ≠ 0 := hv
  rw [sl2RealAction_def, sl2RealAction_def, sl2RealDenom_def, sl2RealDenom_def]
  change (a * v + b) / (c * v + d) - (a * u + b) / (c * u + d) =
    (v - u) / ((c * u + d) * (c * v + d))
  rw [div_sub_div _ _ hv' hu', mul_comm (c * v + d) (c * u + d)]
  congr 1
  dsimp only [a, b, c, d] at hdet; linear_combination (v - u) * hdet

private theorem sl2RealDenom_mul_pos_on_Icc (A : SL(2, ℝ)) {u v x y : ℝ}
    (h : ∀ t ∈ Icc u v, sl2RealDenom A t ≠ 0)
    (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (hxy : x < y) :
    0 < sl2RealDenom A x * sl2RealDenom A y := by
  have hcont : ContinuousOn (sl2RealDenom A) (Icc x y) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  by_contra hle; push Not at hle
  have hlt : sl2RealDenom A x * sl2RealDenom A y < 0 :=
    lt_of_le_of_ne hle (mul_ne_zero (h x hx) (h y hy))
  rcases mul_neg_iff.mp hlt with ⟨hxp, hyn⟩ | ⟨hxn, hyp⟩
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hxy.le hcont ⟨hyn.le, hxp.le⟩
    exact h z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩ hz0
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hxy.le hcont ⟨hxn.le, hyp.le⟩
    exact h z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩ hz0

theorem strictMonoOn_sl2RealAction (A : SL(2, ℝ)) {u v : ℝ}
    (h : ∀ t ∈ Icc u v, sl2RealDenom A t ≠ 0) :
    StrictMonoOn (sl2RealAction A) (Icc u v) := fun x hx y hy hxy ↦ by
  have hdiff := sl2RealAction_sub A (h x hx) (h y hy)
  have hpos := div_pos (sub_pos.mpr hxy) (sl2RealDenom_mul_pos_on_Icc A h hx hy hxy)
  linarith

theorem monotoneOn_sl2RealAction (A : SL(2, ℝ)) {u v : ℝ}
    (h : ∀ t ∈ Icc u v, sl2RealDenom A t ≠ 0) :
    MonotoneOn (sl2RealAction A) (Icc u v) :=
  (strictMonoOn_sl2RealAction A h).monotoneOn

theorem image_Icc_sl2RealAction (A : SL(2, ℝ)) {u v : ℝ} (huv : u ≤ v)
    (h : ∀ t ∈ Icc u v, sl2RealDenom A t ≠ 0) :
    sl2RealAction A '' Icc u v = Icc (sl2RealAction A u) (sl2RealAction A v) := by
  have hcont : ContinuousOn (sl2RealAction A) (Icc u v) :=
    fun t ht ↦ ((hasDerivAt_sl2RealAction A (h t ht)).continuousAt).continuousWithinAt
  have hmono := monotoneOn_sl2RealAction A h
  refine Subset.antisymm ?_ (intermediate_value_Icc huv hcont)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨hmono (left_mem_Icc.mpr huv) ht ht.1, hmono ht (right_mem_Icc.mpr huv) ht.2⟩

/-- The Möbius inversion `[[0, 1], [-1, 0]]` in `SL(2, ℝ)`, acting as `x ↦ -1 / x`. -/
def inversionSL : SL(2, ℝ) :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => -1 | ⟨1, _⟩, ⟨1, _⟩ => 0, by
    rw [Matrix.det_fin_two]; norm_num⟩

theorem inversionSL_def :
    (inversionSL : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1
      | ⟨1, _⟩, ⟨0, _⟩ => -1 | ⟨1, _⟩, ⟨1, _⟩ => 0 := by rfl

@[simp] theorem inversionSL_apply_zero_zero : inversionSL 0 0 = 0 := by rfl

@[simp] theorem inversionSL_apply_zero_one : inversionSL 0 1 = 1 := by rfl

@[simp] theorem inversionSL_apply_one_zero : inversionSL 1 0 = -1 := by rfl

@[simp] theorem inversionSL_apply_one_one : inversionSL 1 1 = 0 := by rfl

@[simp]
theorem inversionSL_mul_inversionSL : inversionSL * inversionSL = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, inversionSL_def]

@[simp]
theorem inversionSL_inv : inversionSL⁻¹ = -inversionSL := by
  apply inv_eq_of_mul_eq_one_right; simp

/-- Matrix transpose on `SL(2, ℝ)`. -/
def transposeSL (A : SL(2, ℝ)) : SL(2, ℝ) := Matrix.SpecialLinearGroup.transpose A

theorem transposeSL_def (A : SL(2, ℝ)) :
    transposeSL A = Matrix.SpecialLinearGroup.transpose A := by rfl

@[simp] theorem transposeSL_apply (A : SL(2, ℝ)) (i j : Fin 2) : transposeSL A i j = A j i := by rfl

@[simp] theorem transposeSL_transposeSL (A : SL(2, ℝ)) : transposeSL (transposeSL A) = A := by
  ext i j; rfl

@[simp] theorem transposeSL_one : transposeSL 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem transposeSL_mul (A B : SL(2, ℝ)) :
    transposeSL (A * B) = transposeSL B * transposeSL A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transposeSL_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

@[simp]
theorem transposeSL_inv (A : SL(2, ℝ)) : transposeSL A⁻¹ = (transposeSL A)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← transposeSL_mul, mul_inv_cancel, transposeSL_one]

/-- Transpose involution as inversion conjugation: `Aᵀ = inversionSL * A⁻¹ * inversionSL⁻¹`. -/
theorem transposeSL_eq_conj_inversionSL (A : SL(2, ℝ)) :
    transposeSL A = inversionSL * A⁻¹ * inversionSL⁻¹ := by
  rw [inversionSL_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2RealDenom_inversionSL (x : ℝ) : sl2RealDenom inversionSL x = -x := by
  simp [sl2RealDenom_def]

theorem sl2RealAction_inversionSL (x : ℝ) : sl2RealAction inversionSL x = -(x⁻¹) := by
  simp [sl2RealAction_def, div_neg]

theorem sl2RealAction_transposeSL_zero (A : SL(2, ℝ)) :
    sl2RealAction (transposeSL A) 0 = A 1 0 / A 1 1 := by simp [sl2RealAction_def]

theorem deriv_sl2RealAction_transposeSL_zero {A : SL(2, ℝ)} (h11 : A 1 1 ≠ 0) :
    deriv (sl2RealAction (transposeSL A)) 0 = (A 1 1 ^ 2)⁻¹ := by
  have hden : sl2RealDenom (transposeSL A) 0 ≠ 0 := by simpa [sl2RealDenom_def] using h11
  rw [deriv_sl2RealAction _ hden]; simp [sl2RealDenom_def]

theorem deriv_sl2RealAction_transposeSL_zero_eq {A : SL(2, ℝ)} (h11 : A 1 1 ≠ 0) :
    deriv (sl2RealAction (transposeSL A)) 0 = deriv (sl2RealAction A) 0 := by
  have hden : sl2RealDenom A 0 ≠ 0 := by simpa [sl2RealDenom_def] using h11
  rw [deriv_sl2RealAction_transposeSL_zero h11, deriv_sl2RealAction A hden]
  simp [sl2RealDenom_def]

/-- Exact Frobenius-norm formula for hyperbolic displacement of `UpperHalfPlane.I` under
`A ∈ SL(2, ℝ)`: `cosh d(i, A·i) = (a² + b² + c² + d²) / 2`. -/
theorem cosh_hypDist_I_smul_I (A : SL(2, ℝ)) :
    Real.cosh (dist UpperHalfPlane.I (A • UpperHalfPlane.I)) =
      (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) / 2 := by
  rw [← hypDist_upperHalfPlaneEquivHypSpace1, upperHalfPlaneEquivHypSpace1_I,
    show upperHalfPlaneEquivHypSpace1 (A • UpperHalfPlane.I) =
      sl2RToLorentz1 A • hypOrigin 1 from by
      simpa [UpperHalfPlane.pslMk_smul, psl2RToLorentz1_mk] using
        upperHalfPlaneEquivHypSpace1_smul (A : PSL(2, ℝ)) UpperHalfPlane.I,
    cosh_hypDist_eq, ofWithMetric_hypOrigin, hypTime_zero, one_mul, inner_zero_left, sub_zero,
    ← hypLift_fst, hypLift_smul, ofWithMetric_hypOrigin, hypLift_zero]
  have h10 : lorentzSymMatrix ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lorentzSymMatrix_def]
  have hmat := lorentzSymMatrix_sl2RToLorentz1 A (1, (0 : EuclideanSpace ℝ (Fin 2)))
  rw [h10, Matrix.mul_one] at hmat
  have h00 : (sl2RToLorentz1 A (1, 0)).1 + (sl2RToLorentz1 A (1, 0)).2 0 =
      A 0 0 ^ 2 + A 0 1 ^ 2 := by
    simpa [lorentzSymMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, ← sq]
      using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hmat
  have h11 : (sl2RToLorentz1 A (1, 0)).1 - (sl2RToLorentz1 A (1, 0)).2 0 =
      A 1 0 ^ 2 + A 1 1 ^ 2 := by
    simpa [lorentzSymMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, ← sq]
      using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hmat
  linarith

theorem cosh_hypDist_hypOrigin_sl2_smul (A : SL(2, ℝ)) :
    Real.cosh (hypDist (hypOrigin 1) (sl2RToLorentz1 A • hypOrigin 1)) =
      (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) / 2 := by
  have heq : hypDist (hypOrigin 1) (sl2RToLorentz1 A • hypOrigin 1) =
      dist UpperHalfPlane.I (A • UpperHalfPlane.I) := by
    rw [← hypDist_upperHalfPlaneEquivHypSpace1, upperHalfPlaneEquivHypSpace1_I,
      show upperHalfPlaneEquivHypSpace1 (A • UpperHalfPlane.I) =
        sl2RToLorentz1 A • hypOrigin 1 from by
        simpa [UpperHalfPlane.pslMk_smul, psl2RToLorentz1_mk] using
          upperHalfPlaneEquivHypSpace1_smul (A : PSL(2, ℝ)) UpperHalfPlane.I]
  rw [heq, cosh_hypDist_I_smul_I]

theorem dist_I_transposeSL_smul_I (A : SL(2, ℝ)) :
    dist UpperHalfPlane.I (transposeSL A • UpperHalfPlane.I) =
      dist UpperHalfPlane.I (A • UpperHalfPlane.I) := by
  apply Real.cosh_injOn dist_nonneg dist_nonneg
  rw [cosh_hypDist_I_smul_I, cosh_hypDist_I_smul_I]; simp only [transposeSL_apply]; ring

theorem hypDist_hypOrigin_sl2_transposeSL (A : SL(2, ℝ)) :
    hypDist (hypOrigin 1) (sl2RToLorentz1 (transposeSL A) • hypOrigin 1) =
      hypDist (hypOrigin 1) (sl2RToLorentz1 A • hypOrigin 1) := by
  apply Real.cosh_injOn (hypDist_nonneg _ _) (hypDist_nonneg _ _)
  rw [cosh_hypDist_hypOrigin_sl2_smul, cosh_hypDist_hypOrigin_sl2_smul]
  simp only [transposeSL_apply]; ring

theorem hypDist_hypOrigin_psl_conj_inversion (g : PSL(2, ℝ)) :
    hypDist (hypOrigin 1)
        (psl2RToLorentz1 ((inversionSL : PSL(2, ℝ)) * g⁻¹ * (inversionSL : PSL(2, ℝ))⁻¹) •
          hypOrigin 1) =
      hypDist (hypOrigin 1) (psl2RToLorentz1 g • hypOrigin 1) := by
  induction g using QuotientGroup.induction_on with | H A =>
  have hmk : (inversionSL : PSL(2, ℝ)) * (A : PSL(2, ℝ))⁻¹ * (inversionSL : PSL(2, ℝ))⁻¹ =
      ((transposeSL A : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [transposeSL_eq_conj_inversionSL]; rfl
  rw [hmk, psl2RToLorentz1_mk, psl2RToLorentz1_mk, hypDist_hypOrigin_sl2_transposeSL]

end RealMoebius

/-! ### Part 3: Poincaré Ball Euclidean-Boundedness ↔ `∞ ∉ limitSet` Bridge -/

section PoincareBallBridge

private theorem poincareBallEmbed_upperHalfPlane_coord0 (z : ℍ) :
    (poincareBallEmbed (upperHalfPlaneEquivHypSpace1 z) : EuclideanSpace ℝ (Fin 2)) 0 =
      (z.re ^ 2 + z.im ^ 2 - 1) / (z.re ^ 2 + (z.im + 1) ^ 2) := by
  have hy : z.im ≠ 0 := z.im_ne_zero; have hden : z.re ^ 2 + (z.im + 1) ^ 2 ≠ 0 := by positivity
  rw [poincareBallEmbed_def, PiLp.smul_apply, smul_eq_mul,
    hypTime_upperHalfPlaneEquivHypSpace1, upperHalfPlaneEquivHypSpace1_coord0,
    show 1 + (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im) =
      (z.re ^ 2 + (z.im + 1) ^ 2) / (2 * z.im) by field_simp [hy]; ring]
  field_simp [hy, hden]

private theorem poincareBallEmbed_upperHalfPlane_coord1 (z : ℍ) :
    (poincareBallEmbed (upperHalfPlaneEquivHypSpace1 z) : EuclideanSpace ℝ (Fin 2)) 1 =
      2 * z.re / (z.re ^ 2 + (z.im + 1) ^ 2) := by
  have hy : z.im ≠ 0 := z.im_ne_zero; have hden : z.re ^ 2 + (z.im + 1) ^ 2 ≠ 0 := by positivity
  rw [poincareBallEmbed_def, PiLp.smul_apply, smul_eq_mul,
    hypTime_upperHalfPlaneEquivHypSpace1, upperHalfPlaneEquivHypSpace1_coord1,
    show 1 + (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im) =
      (z.re ^ 2 + (z.im + 1) ^ 2) / (2 * z.im) by field_simp [hy]; ring]
  field_simp [hy, hden]

theorem norm_sub_poincareBallEmbed_infty_sq (z : ℍ) :
    ‖(poincareBallEmbed (upperHalfPlaneEquivHypSpace1 z) : EuclideanSpace ℝ (Fin 2)) -
        (sphereToClosedBall (onePointToHypSphere1 ∞) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      4 / (z.re ^ 2 + (z.im + 1) ^ 2) := by
  have hden : z.re ^ 2 + (z.im + 1) ^ 2 ≠ 0 := by positivity
  rw [norm_sq_euclid_fin2]
  simp only [PiLp.sub_apply, sphereToClosedBall_def, poincareBallEmbed_upperHalfPlane_coord0,
    poincareBallEmbed_upperHalfPlane_coord1, onePointToHypSphere1_infty_zero,
    onePointToHypSphere1_infty_one]
  field_simp [hden]; ring

theorem norm_sub_poincareBallEmbed_real_sq (z : ℍ) (x : ℝ) :
    ‖(poincareBallEmbed (upperHalfPlaneEquivHypSpace1 z) : EuclideanSpace ℝ (Fin 2)) -
        (sphereToClosedBall (realToHypSphere1 x) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      4 * ((z.re - x) ^ 2 + z.im ^ 2) / ((z.re ^ 2 + (z.im + 1) ^ 2) * (x ^ 2 + 1)) := by
  have hden1 : z.re ^ 2 + (z.im + 1) ^ 2 ≠ 0 := by positivity
  have hden2 : x ^ 2 + 1 ≠ 0 := by positivity
  rw [norm_sq_euclid_fin2]
  simp only [PiLp.sub_apply, sphereToClosedBall_def, poincareBallEmbed_upperHalfPlane_coord0,
    poincareBallEmbed_upperHalfPlane_coord1, realToHypSphere1_apply_zero,
    realToHypSphere1_apply_one]
  field_simp [hden1, hden2]; ring

/-- If the image of `V ⊆ HypSpace 1` in `ℍ` is Euclidean-bounded (`‖z‖ ≤ R`), then `∞` is not in
`limitSet V`. -/
theorem onePoint_infty_notMem_limitSet_of_bounded {V : Set (HypSpace 1)} {R : ℝ}
    (hV : ∀ w ∈ V, ‖(upperHalfPlaneEquivHypSpace1.symm w : ℂ)‖ ≤ R) :
    onePointToHypSphere1 (∞ : OnePoint ℝ) ∉ limitSet V := by
  rw [mem_limitSet_iff]
  set M : ℝ := max R 0; have hM : 0 ≤ M := le_max_right R 0
  have hlb : ∀ w ∈ V, (2 / (M + 1)) ^ 2 ≤
      ‖(poincareBallEmbed w : EuclideanSpace ℝ (Fin 2)) -
        (sphereToClosedBall (onePointToHypSphere1 ∞) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
    intro w hw; set z := upperHalfPlaneEquivHypSpace1.symm w
    have hz : ‖(z : ℂ)‖ ≤ M := (hV w hw).trans (le_max_left R 0)
    have hnsq : z.re ^ 2 + z.im ^ 2 ≤ M ^ 2 := by
      have h := Complex.sq_norm (z : ℂ)
      rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, ← sq, ← sq] at h
      nlinarith [norm_nonneg (z : ℂ)]
    have him : z.im ≤ M := (le_abs_self _).trans ((Complex.abs_im_le_norm (z : ℂ)).trans hz)
    have hden : z.re ^ 2 + (z.im + 1) ^ 2 ≤ (M + 1) ^ 2 := by nlinarith
    have hw_eq : poincareBallEmbed w = poincareBallEmbed (upperHalfPlaneEquivHypSpace1 z) := by
      simp [z]
    rw [hw_eq, norm_sub_poincareBallEmbed_infty_sq, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  intro hclos
  obtain ⟨_, ⟨⟨w, hw, rfl⟩, hdist⟩⟩ := Metric.mem_closure_iff.mp hclos (2 / (M + 1)) (by positivity)
  have hlt : ‖(poincareBallEmbed w : EuclideanSpace ℝ (Fin 2)) -
      (sphereToClosedBall (onePointToHypSphere1 ∞) : EuclideanSpace ℝ (Fin 2))‖ <
      2 / (M + 1) := by simpa [dist_comm, Subtype.dist_eq, dist_eq_norm] using hdist
  linarith [pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero, hlb w hw]

/-- A real boundary point `realToHypSphere1 x` lies in `limitSet V` iff a sequence in
`upperHalfPlaneEquivHypSpace1.symm '' V ⊆ ℍ` converges to `(x : ℂ)` in `ℂ`. -/
theorem realToHypSphere1_mem_limitSet_iff (V : Set (HypSpace 1)) (x : ℝ) :
    realToHypSphere1 x ∈ limitSet V ↔
      ∃ z : ℕ → ℍ, (∀ n, z n ∈ upperHalfPlaneEquivHypSpace1.symm '' V) ∧
        Tendsto (fun n ↦ (z n : ℂ)) atTop (𝓝 (x : ℂ)) := by
  rw [mem_limitSet_iff]
  constructor
  · intro hclos
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hclos
    choose w hw_mem hw_eq using hu_mem
    refine ⟨fun n ↦ upperHalfPlaneEquivHypSpace1.symm (w n), fun n ↦ ⟨w n, hw_mem n, rfl⟩, ?_⟩
    have hnorm_lim : Tendsto (fun n ↦
        ‖(poincareBallEmbed (w n) : EuclideanSpace ℝ (Fin 2)) -
            (sphereToClosedBall (realToHypSphere1 x) : EuclideanSpace ℝ (Fin 2))‖ ^ 2)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ dist (u n) (sphereToClosedBall (realToHypSphere1 x)) ^ 2)
          atTop (𝓝 0) := by
        simpa using (hu_lim.dist
          (tendsto_const_nhds (x := sphereToClosedBall (realToHypSphere1 x)))).pow 2
      simpa [Subtype.dist_eq, dist_eq_norm, hw_eq] using h0
    have hz_bound : ∀ᶠ n in atTop,
        (upperHalfPlaneEquivHypSpace1.symm (w n)).re ^ 2 +
          ((upperHalfPlaneEquivHypSpace1.symm (w n)).im + 1) ^ 2 ≤ 4 + 8 * x ^ 2 := by
      filter_upwards [hnorm_lim.eventually (gt_mem_nhds (by positivity :
        (0 : ℝ) < 1 / (2 * (x ^ 2 + 1))))] with n hn
      set z := upperHalfPlaneEquivHypSpace1.symm (w n)
      have hwn : poincareBallEmbed (w n) = poincareBallEmbed (upperHalfPlaneEquivHypSpace1 z) := by
        simp [z]
      rw [hwn, norm_sub_poincareBallEmbed_real_sq] at hn
      have hden1 : 0 < z.re ^ 2 + (z.im + 1) ^ 2 := by positivity
      have hden2 : 0 < x ^ 2 + 1 := by positivity
      rw [div_lt_iff₀ (mul_pos hden1 hden2)] at hn
      have hq' : 8 * ((z.re - x) ^ 2 + z.im ^ 2) * (x ^ 2 + 1) <
          (z.re ^ 2 + (z.im + 1) ^ 2) * (x ^ 2 + 1) := by
        have _hm := mul_lt_mul_of_pos_left hn (by norm_num : (0 : ℝ) < 2)
        have hcancel : 2 * (1 / (2 * (x ^ 2 + 1)) *
            ((z.re ^ 2 + (z.im + 1) ^ 2) * (x ^ 2 + 1))) = z.re ^ 2 + (z.im + 1) ^ 2 := by
          field_simp [hden2.ne']
        nlinarith
      have hq : 8 * ((z.re - x) ^ 2 + z.im ^ 2) ≤ z.re ^ 2 + (z.im + 1) ^ 2 :=
        (le_of_mul_le_mul_right hq'.le hden2)
      have h1 : z.re ^ 2 ≤ 2 * (z.re - x) ^ 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (z.re - 2 * x)]
      have h2 : z.re ^ 2 + (z.im + 1) ^ 2 ≤ 2 * (z.re ^ 2 + z.im ^ 2) + 2 := by
        nlinarith [sq_nonneg (z.im - 1)]
      nlinarith
    have hcx_sq : Tendsto (fun n ↦
        ‖((upperHalfPlaneEquivHypSpace1.symm (w n) : ℍ) : ℂ) - (x : ℂ)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
        (by simpa using hnorm_lim.const_mul ((4 + 8 * x ^ 2) * (x ^ 2 + 1) / 4))
      filter_upwards [hz_bound] with n hzn
      set z := upperHalfPlaneEquivHypSpace1.symm (w n)
      have hcx : ‖(z : ℂ) - (x : ℂ)‖ ^ 2 = (z.re - x) ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
      have hwn : poincareBallEmbed (w n) = poincareBallEmbed (upperHalfPlaneEquivHypSpace1 z) :=
        congrArg poincareBallEmbed (upperHalfPlaneEquivHypSpace1.apply_symm_apply (w n)).symm
      change (‖(z : ℂ) - (x : ℂ)‖ ^ 2) ≤ _
      rw [hcx, hwn, norm_sub_poincareBallEmbed_real_sq]
      have hden1 : 0 < z.re ^ 2 + (z.im + 1) ^ 2 := by positivity
      have hden2 : 0 < x ^ 2 + 1 := by positivity
      have h48 : (4 + 8 * x ^ 2 : ℝ) ≠ 0 := by positivity
      calc (z.re - x) ^ 2 + z.im ^ 2
          = ((4 + 8 * x ^ 2) * (x ^ 2 + 1) / 4) *
              (4 * ((z.re - x) ^ 2 + z.im ^ 2) / ((z.re ^ 2 + (z.im + 1) ^ 2) * (x ^ 2 + 1))) *
              ((z.re ^ 2 + (z.im + 1) ^ 2) / (4 + 8 * x ^ 2)) := by
            field_simp [hden1.ne', hden2.ne', h48]
        _ ≤ ((4 + 8 * x ^ 2) * (x ^ 2 + 1) / 4) *
              (4 * ((z.re - x) ^ 2 + z.im ^ 2) / ((z.re ^ 2 + (z.im + 1) ^ 2) * (x ^ 2 + 1))) *
              1 := by gcongr; exact (div_le_one (by positivity)).mpr hzn
        _ = _ := by ring
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hsqrt : Tendsto (fun n ↦ Real.sqrt
        (‖((upperHalfPlaneEquivHypSpace1.symm (w n) : ℍ) : ℂ) - (x : ℂ)‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hcx_sq
    simp only [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  · rintro ⟨z, hz_mem, hz_lim⟩
    refine mem_closure_iff_seq_limit.mpr
      ⟨fun n ↦ poincareBallEmbed (upperHalfPlaneEquivHypSpace1 (z n)), fun n ↦ ?_, ?_⟩
    · obtain ⟨w, hw, hzw⟩ := hz_mem n
      exact ⟨w, hw, by dsimp only; rw [← hzw, upperHalfPlaneEquivHypSpace1.apply_symm_apply]⟩
    · rw [tendsto_subtype_rng, tendsto_iff_norm_sub_tendsto_zero]
      have hre : Tendsto (fun n ↦ (z n).re) atTop (𝓝 x) := by
        have h := (Complex.continuous_re.tendsto (x : ℂ)).comp hz_lim
        simpa only [Function.comp_def, Complex.ofReal_re, UpperHalfPlane.coe_re] using h
      have him : Tendsto (fun n ↦ (z n).im) atTop (𝓝 0) := by
        have h := (Complex.continuous_im.tendsto (x : ℂ)).comp hz_lim
        simpa only [Function.comp_def, Complex.ofReal_im, UpperHalfPlane.coe_im] using h
      have hsq : Tendsto (fun n ↦
          ‖(poincareBallEmbed (upperHalfPlaneEquivHypSpace1 (z n)) : EuclideanSpace ℝ (Fin 2)) -
              (sphereToClosedBall (realToHypSphere1 x) : EuclideanSpace ℝ (Fin 2))‖ ^ 2)
          atTop (𝓝 0) := by
        simp_rw [norm_sub_poincareBallEmbed_real_sq]
        have hnum : Tendsto (fun n ↦ 4 * (((z n).re - x) ^ 2 + (z n).im ^ 2)) atTop (𝓝 0) := by
          have := ((hre.sub (tendsto_const_nhds (x := x))).pow 2 |>.add (him.pow 2)).const_mul 4
          simpa using this
        have hden : Tendsto (fun n ↦ ((z n).re ^ 2 + ((z n).im + 1) ^ 2) * (x ^ 2 + 1))
            atTop (𝓝 ((x ^ 2 + (0 + 1) ^ 2) * (x ^ 2 + 1))) :=
          ((hre.pow 2).add ((him.add tendsto_const_nhds).pow 2)).mul tendsto_const_nhds
        have hdiv : Tendsto (fun n ↦ 4 * (((z n).re - x) ^ 2 + (z n).im ^ 2) /
            (((z n).re ^ 2 + ((z n).im + 1) ^ 2) * (x ^ 2 + 1)))
            atTop (𝓝 (0 / ((x ^ 2 + (0 + 1) ^ 2) * (x ^ 2 + 1)))) :=
          hnum.div hden (by positivity)
        simpa only [zero_div] using hdiv
      have hsqrt : Tendsto (fun n ↦ Real.sqrt
          (‖(poincareBallEmbed (upperHalfPlaneEquivHypSpace1 (z n)) : EuclideanSpace ℝ (Fin 2)) -
              (sphereToClosedBall (realToHypSphere1 x) : EuclideanSpace ℝ (Fin 2))‖ ^ 2))
          atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hsq
      simp only [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

end PoincareBallBridge

/-! ### Part 4: Spherical Poisson Kernel Formula, Real-Line Measure & Equivariance -/

section RealConformalDensity

private theorem poissonKernel_hypOrigin_sl2Inv_eq_inv_lorentzFactor
    (A : SL(2, ℝ)) (θ : HypSphere 1) :
    poissonKernel (hypOrigin 1) (sl2RToLorentz1 A⁻¹ • hypOrigin 1) θ =
      (lorentzFactor (sl2RToLorentz1 A) θ)⁻¹ := by
  rw [poissonKernel_def, busemann_hypOrigin, zero_sub, Real.exp_neg,
    busemann_smul_hypOrigin, ← map_inv, inv_inv, Real.exp_log (lorentzFactor_pos _ _)]

theorem poissonKernel_hypOrigin_sl2Inv_realToHypSphere1 (A : SL(2, ℝ)) (x : ℝ) :
    poissonKernel (hypOrigin 1) (sl2RToLorentz1 A⁻¹ • hypOrigin 1) (realToHypSphere1 x) =
      (1 + x ^ 2) / ((A 0 0 * x + A 0 1) ^ 2 + (A 1 0 * x + A 1 1) ^ 2) := by
  rw [poissonKernel_hypOrigin_sl2Inv_eq_inv_lorentzFactor]
  have hfac : lorentzFactor (sl2RToLorentz1 A) (realToHypSphere1 x) =
      (sl2RToLorentz1 A (1, (realToHypSphere1 x : EuclideanSpace ℝ (Fin 2)))).1 := by
    simpa using (congrArg Prod.fst (lorentz_apply_null (sl2RToLorentz1 A)
      (realToHypSphere1 x))).symm
  have hmat :=
    lorentzSymMatrix_sl2RToLorentz1 A (1, (realToHypSphere1 x : EuclideanSpace ℝ (Fin 2)))
  rw [realToHypSphere1_def, lorentzSymMatrix_onePoint_coe] at hmat
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hmat
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hmat
  simp only [lorentzSymMatrix_def, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, ← realToHypSphere1_def] at h00 h11
  have hl : lorentzFactor (sl2RToLorentz1 A) (realToHypSphere1 x) =
      ((A 0 0 * x + A 0 1) ^ 2 + (A 1 0 * x + A 1 1) ^ 2) / (1 + x ^ 2) := by
    rw [hfac]; have hx1 : x ^ 2 + 1 ≠ 0 := by positivity
    have hsum : 2 * (sl2RToLorentz1 A (1, (realToHypSphere1 x : EuclideanSpace ℝ (Fin 2)))).1 =
        2 * (((A 0 0 * x + A 0 1) ^ 2 + (A 1 0 * x + A 1 1) ^ 2) / (1 + x ^ 2)) := by
      have heq : (sl2RToLorentz1 A (1, (realToHypSphere1 x : EuclideanSpace ℝ (Fin 2)))).1 +
          (sl2RToLorentz1 A (1, (realToHypSphere1 x : EuclideanSpace ℝ (Fin 2)))).2 0 +
          ((sl2RToLorentz1 A (1, (realToHypSphere1 x : EuclideanSpace ℝ (Fin 2)))).1 -
          (sl2RToLorentz1 A (1, (realToHypSphere1 x : EuclideanSpace ℝ (Fin 2)))).2 0) =
          2 * (sl2RToLorentz1 A (1, (realToHypSphere1 x : EuclideanSpace ℝ (Fin 2)))).1 := by ring
      rw [← heq, h00, h11]; field_simp [hx1]; ring
    linarith
  rw [hl, inv_div]

theorem poissonKernel_hypOrigin_sl2Inv_realToHypSphere1_eq (A : SL(2, ℝ)) {x : ℝ}
    (hx : sl2RealDenom A x ≠ 0) :
    poissonKernel (hypOrigin 1) (sl2RToLorentz1 A⁻¹ • hypOrigin 1) (realToHypSphere1 x) =
      (1 + x ^ 2) / (1 + sl2RealAction A x ^ 2) * (sl2RealDenom A x ^ 2)⁻¹ := by
  set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
  have hx' : c * x + d ≠ 0 := hx
  rw [poissonKernel_hypOrigin_sl2Inv_realToHypSphere1, sl2RealAction_def, sl2RealDenom_def]
  change (1 + x ^ 2) / ((a * x + b) ^ 2 + (c * x + d) ^ 2) =
    (1 + x ^ 2) / (1 + ((a * x + b) / (c * x + d)) ^ 2) * ((c * x + d) ^ 2)⁻¹
  have hpow : (c * x + d) ^ 2 ≠ 0 := pow_ne_zero 2 hx'
  have hden_mul : (1 + ((a * x + b) / (c * x + d)) ^ 2) * (c * x + d) ^ 2 =
      (a * x + b) ^ 2 + (c * x + d) ^ 2 := by
    rw [add_mul, one_mul, div_pow, div_mul_cancel₀ _ hpow, add_comm]
  rw [← div_eq_mul_inv, div_div, hden_mul]

theorem poissonKernel_hypOrigin_sl2Inv_infty (A : SL(2, ℝ)) :
    poissonKernel (hypOrigin 1) (sl2RToLorentz1 A⁻¹ • hypOrigin 1)
        (onePointToHypSphere1 (∞ : OnePoint ℝ)) = (A 0 0 ^ 2 + A 1 0 ^ 2)⁻¹ := by
  rw [poissonKernel_hypOrigin_sl2Inv_eq_inv_lorentzFactor]
  have hfac : lorentzFactor (sl2RToLorentz1 A) (onePointToHypSphere1 (∞ : OnePoint ℝ)) =
      (sl2RToLorentz1 A (1, (onePointToHypSphere1 (∞ : OnePoint ℝ) :
        EuclideanSpace ℝ (Fin 2)))).1 := by
    simpa using (congrArg Prod.fst (lorentz_apply_null (sl2RToLorentz1 A)
      (onePointToHypSphere1 (∞ : OnePoint ℝ)))).symm
  have hmat := lorentzSymMatrix_sl2RToLorentz1 A
    (1, (onePointToHypSphere1 (∞ : OnePoint ℝ) : EuclideanSpace ℝ (Fin 2)))
  rw [lorentzSymMatrix_onePoint_infty] at hmat
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hmat
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hmat
  simp only [lorentzSymMatrix_def, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two] at h00 h11
  rw [show lorentzFactor (sl2RToLorentz1 A) (onePointToHypSphere1 (∞ : OnePoint ℝ)) =
    A 0 0 ^ 2 + A 1 0 ^ 2 by rw [hfac]; linarith]

/-- Pullback of the origin measure `M.measure (hypOrigin 1)` of a conformal density to `ℝ` along
`realToHypSphere1 : ℝ → HypSphere 1`. -/
def realMeasureOfConformalDensity {D : ℝ} (M : ConformalDensity 1 D) : Measure ℝ :=
  (M.measure (hypOrigin 1)).comap realToHypSphere1

theorem realMeasureOfConformalDensity_def {D : ℝ} (M : ConformalDensity 1 D) :
    realMeasureOfConformalDensity M = (M.measure (hypOrigin 1)).comap realToHypSphere1 := by rfl

instance isFiniteMeasure_realMeasureOfConformalDensity {D : ℝ} (M : ConformalDensity 1 D) :
    IsFiniteMeasure (realMeasureOfConformalDensity M) where
  measure_univ_lt_top := by
    rw [realMeasureOfConformalDensity_def, measurableEmbedding_realToHypSphere1.comap_apply,
      Set.image_univ]
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _))
      (measure_lt_top (M.measure (hypOrigin 1)) Set.univ)

theorem map_realMeasureOfConformalDensity {D : ℝ} (M : ConformalDensity 1 D)
    (hinf : M.measure (hypOrigin 1) {onePointToHypSphere1 (∞ : OnePoint ℝ)} = 0) :
    Measure.map realToHypSphere1 (realMeasureOfConformalDensity M) = M.measure (hypOrigin 1) := by
  rw [realMeasureOfConformalDensity_def, measurableEmbedding_realToHypSphere1.map_comap,
    range_realToHypSphere1]
  ext s hs
  rw [Measure.restrict_apply hs, Set.inter_comm, ← Set.sdiff_eq_compl_inter,
    measure_sdiff_null hinf]

theorem isProbabilityMeasure_realMeasureOfConformalDensity {D : ℝ} (M : ConformalDensity 1 D)
    (hinf : M.measure (hypOrigin 1) {onePointToHypSphere1 (∞ : OnePoint ℝ)} = 0)
    (hmass : M.totalMass (hypOrigin 1) = 1) :
    IsProbabilityMeasure (realMeasureOfConformalDensity M) where
  measure_univ := by
    rw [← Set.preimage_univ (f := realToHypSphere1),
      ← Measure.map_apply realToHypSphere1_continuous.measurable MeasurableSet.univ,
      map_realMeasureOfConformalDensity M hinf]
    rw [M.totalMass_def] at hmass
    exact (ENNReal.toReal_eq_one_iff _).mp hmass

theorem measure_singleton_infty_eq_zero_of_compl_limitSet {D : ℝ} (M : ConformalDensity 1 D)
    {V : Set (HypSpace 1)} (hsupp : M.measure (hypOrigin 1) (limitSet V)ᶜ = 0)
    (hinf : onePointToHypSphere1 (∞ : OnePoint ℝ) ∉ limitSet V) :
    M.measure (hypOrigin 1) {onePointToHypSphere1 (∞ : OnePoint ℝ)} = 0 :=
  measure_mono_null (Set.singleton_subset_iff.mpr hinf) hsupp

theorem map_smul_conformalDensity_inv_hypOrigin {D : ℝ} (M : ConformalDensity 1 D)
    (A : SL(2, ℝ))
    (hinv : Measure.map (fun θ : HypSphere 1 ↦ sl2RToLorentz1 A • θ) (M.measure (hypOrigin 1)) =
      M.measure (sl2RToLorentz1 A • hypOrigin 1)) :
    Measure.map (fun θ : HypSphere 1 ↦ sl2RToLorentz1 A • θ)
        (M.measure ((sl2RToLorentz1 A)⁻¹ • hypOrigin 1)) =
      M.measure (hypOrigin 1) := by
  set g := sl2RToLorentz1 A; set o := hypOrigin 1
  have hmeas : Measurable (fun θ : HypSphere 1 ↦ g • θ) :=
    (continuous_lorentzAction_sphere g).measurable
  have hdens_go : Measurable (fun θ : HypSphere 1 ↦
      ENNReal.ofReal (poissonKernel (g • o) o θ ^ D)) :=
    (((continuous_poissonKernel_snd (g • o) o).rpow_const
      fun θ ↦ Or.inl (poissonKernel_pos _ _ _).ne').measurable).ennreal_ofReal
  ext s hs
  calc Measure.map (fun θ : HypSphere 1 ↦ g • θ) (M.measure (g⁻¹ • o)) s
      = M.measure (g⁻¹ • o) ((fun θ : HypSphere 1 ↦ g • θ) ⁻¹' s) := Measure.map_apply hmeas hs
    _ = ∫⁻ θ in (fun θ : HypSphere 1 ↦ g • θ) ⁻¹' s,
          ENNReal.ofReal (poissonKernel o (g⁻¹ • o) θ ^ D) ∂(M.measure o) := by
        rw [M.conformal_law o (g⁻¹ • o), withDensity_apply _ (hmeas hs)]
    _ = ∫⁻ θ in (fun θ : HypSphere 1 ↦ g • θ) ⁻¹' s,
          ENNReal.ofReal (poissonKernel (g • o) o (g • θ) ^ D) ∂(M.measure o) := by
        refine setLIntegral_congr_fun (hmeas hs) fun θ _ ↦ ?_
        rw [show poissonKernel (g • o) o (g • θ) = poissonKernel o (g⁻¹ • o) θ by
          simpa [smul_inv_smul] using poissonKernel_smul g o (g⁻¹ • o) θ]
    _ = ∫⁻ η in s, ENNReal.ofReal (poissonKernel (g • o) o η ^ D)
          ∂(Measure.map (fun θ : HypSphere 1 ↦ g • θ) (M.measure o)) :=
        (setLIntegral_map hs hdens_go hmeas).symm
    _ = M.measure o s := by rw [hinv, ← withDensity_apply _ hs, ← M.conformal_law (g • o) o]

/-- **Real-line conformal equivariance integral identity**: if `M` is a `D`-conformal density
invariant under `sl2RToLorentz1 A` with `M.measure (hypOrigin 1) {∞} = 0` and
`sl2RealDenom A x ≠ 0` almost everywhere for `μ_ℝ := realMeasureOfConformalDensity M`, then
`∫ x, f x ∂μ_ℝ = ∫ x, ((1 + x²) / (1 + (A·x)²) * (c x + d)⁻²) ^ D • f (A·x) ∂μ_ℝ`. -/
theorem integral_realMeasureOfConformalDensity_eq_sl2RealAction {D : ℝ} (M : ConformalDensity 1 D)
    (A : SL(2, ℝ))
    (hinv : Measure.map (fun θ : HypSphere 1 ↦ sl2RToLorentz1 A • θ) (M.measure (hypOrigin 1)) =
      M.measure (sl2RToLorentz1 A • hypOrigin 1))
    (hinf : M.measure (hypOrigin 1) {onePointToHypSphere1 (∞ : OnePoint ℝ)} = 0)
    (hns : ∀ᵐ x ∂(realMeasureOfConformalDensity M), sl2RealDenom A x ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂(realMeasureOfConformalDensity M) =
      ∫ x, ((1 + x ^ 2) / (1 + sl2RealAction A x ^ 2) * (sl2RealDenom A x ^ 2)⁻¹) ^ D •
        f (sl2RealAction A x) ∂(realMeasureOfConformalDensity M) := by
  set μ_ℝ := realMeasureOfConformalDensity M; set g := sl2RToLorentz1 A
  let F : HypSphere 1 → E := fun θ ↦ (onePointToHypSphere1.symm θ).elim 0 f
  have hF_real : ∀ x : ℝ, F (realToHypSphere1 x) = f x := fun x ↦ by
    change ((onePointToHypSphere1.symm (onePointToHypSphere1 (x : OnePoint ℝ))).elim 0 f) = f x
    rw [onePointToHypSphere1.symm_apply_apply]; rfl
  have hmap : Measure.map realToHypSphere1 μ_ℝ = M.measure (hypOrigin 1) :=
    map_realMeasureOfConformalDensity M hinf
  have hmap_inv : Measure.map (lorentzSphereHomeo g) (M.measure (g⁻¹ • hypOrigin 1)) =
      M.measure (hypOrigin 1) := by
    rw [show (⇑(lorentzSphereHomeo g)) = fun θ ↦ g • θ from funext (lorentzSphereHomeo_apply g)]
    exact map_smul_conformalDensity_inv_hypOrigin M A hinv
  have hdens_meas : Measurable (fun θ : HypSphere 1 ↦
      ENNReal.ofReal (poissonKernel (hypOrigin 1) (g⁻¹ • hypOrigin 1) θ ^ D)) :=
    (((continuous_poissonKernel_snd (hypOrigin 1) (g⁻¹ • hypOrigin 1)).rpow_const
      fun θ ↦ Or.inl (poissonKernel_pos _ _ _).ne').measurable).ennreal_ofReal
  have hdens_fin : ∀ᵐ θ ∂(M.measure (hypOrigin 1)),
      ENNReal.ofReal (poissonKernel (hypOrigin 1) (g⁻¹ • hypOrigin 1) θ ^ D) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  calc ∫ x, f x ∂μ_ℝ
      = ∫ x, F (realToHypSphere1 x) ∂μ_ℝ := by simp_rw [hF_real]
    _ = ∫ θ, F θ ∂(M.measure (hypOrigin 1)) := by
        rw [← hmap, measurableEmbedding_realToHypSphere1.integral_map]
    _ = ∫ θ, F (g • θ) ∂(M.measure (g⁻¹ • hypOrigin 1)) := by
        rw [← hmap_inv, (lorentzSphereHomeo g).measurableEmbedding.integral_map]
        simp_rw [lorentzSphereHomeo_apply]
    _ = ∫ θ, poissonKernel (hypOrigin 1) (g⁻¹ • hypOrigin 1) θ ^ D • F (g • θ)
          ∂(M.measure (hypOrigin 1)) := by
        rw [M.conformal_law (hypOrigin 1) (g⁻¹ • hypOrigin 1),
          integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_fin]
        refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
        dsimp only; rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (poissonKernel_pos _ _ _).le D)]
    _ = ∫ x, poissonKernel (hypOrigin 1) (g⁻¹ • hypOrigin 1) (realToHypSphere1 x) ^ D •
          F (g • realToHypSphere1 x) ∂μ_ℝ := by
        rw [← hmap, measurableEmbedding_realToHypSphere1.integral_map]
    _ = ∫ x, ((1 + x ^ 2) / (1 + sl2RealAction A x ^ 2) * (sl2RealDenom A x ^ 2)⁻¹) ^ D •
          f (sl2RealAction A x) ∂μ_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [hns] with x hx
        have hpk : poissonKernel (hypOrigin 1) (g⁻¹ • hypOrigin 1) (realToHypSphere1 x) =
            (1 + x ^ 2) / (1 + sl2RealAction A x ^ 2) * (sl2RealDenom A x ^ 2)⁻¹ := by
          simpa [g, map_inv] using poissonKernel_hypOrigin_sl2Inv_realToHypSphere1_eq A hx
        rw [hpk, show g • realToHypSphere1 x = realToHypSphere1 (sl2RealAction A x) from
          realToHypSphere1_sl2_smul A hx, hF_real]

theorem integral_realMeasureOfConformalDensity_eq_sl2RealAction_of_isInvariant {D : ℝ}
    {Γ : Subgroup (LorentzGroup 1)} (M : ConformalDensity 1 D) (hM : M.IsInvariant Γ)
    {A : SL(2, ℝ)} (hA : sl2RToLorentz1 A ∈ Γ)
    (hinf : M.measure (hypOrigin 1) {onePointToHypSphere1 (∞ : OnePoint ℝ)} = 0)
    (hns : ∀ᵐ x ∂(realMeasureOfConformalDensity M), sl2RealDenom A x ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂(realMeasureOfConformalDensity M) =
      ∫ x, ((1 + x ^ 2) / (1 + sl2RealAction A x ^ 2) * (sl2RealDenom A x ^ 2)⁻¹) ^ D •
        f (sl2RealAction A x) ∂(realMeasureOfConformalDensity M) :=
  integral_realMeasureOfConformalDensity_eq_sl2RealAction M A
    ((ConformalDensity.isInvariant_def Γ M).mp hM _ hA (hypOrigin 1)) hinf hns f

/-! ### Nontrivial Witnesses (`areaDensity 1` under `dilation s` and `inversionSL`) -/

theorem isProbabilityMeasure_realMeasureOfConformalDensity_areaDensity :
    IsProbabilityMeasure (realMeasureOfConformalDensity (ConformalDensity.areaDensity 1)) := by
  refine isProbabilityMeasure_realMeasureOfConformalDensity (ConformalDensity.areaDensity 1) ?_
    (ConformalDensity.areaDensity_totalMass 1 (hypOrigin 1))
  have : NullSingletonClass (sphereMeasure 1) := nullSingletonClass_sphereMeasure (by norm_num)
  rw [ConformalDensity.areaDensity_measure, visualMeasure_hypOrigin, measure_singleton]

theorem sl2RealDenom_dilation (s x : ℝ) :
    sl2RealDenom (Matrix.SpecialLinearGroup.dilation s) x = Real.exp (-(s / 2)) := by
  simp [sl2RealDenom_def, Matrix.SpecialLinearGroup.coe_dilation]

theorem sl2RealAction_dilation (s x : ℝ) :
    sl2RealAction (Matrix.SpecialLinearGroup.dilation s) x = Real.exp s * x := by
  simp only [sl2RealAction_def, Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add]
  rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_right_comm, ← Real.exp_add, add_halves]

theorem integral_realMeasureOfConformalDensity_areaDensity_dilation (s : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂(realMeasureOfConformalDensity (ConformalDensity.areaDensity 1)) =
      ∫ x, ((1 + x ^ 2) / (1 + (Real.exp s * x) ^ 2) * Real.exp s) •
        f (Real.exp s * x) ∂(realMeasureOfConformalDensity (ConformalDensity.areaDensity 1)) := by
  have : NullSingletonClass (sphereMeasure 1) := nullSingletonClass_sphereMeasure (by norm_num)
  have hinf : (ConformalDensity.areaDensity 1).measure (hypOrigin 1)
      {onePointToHypSphere1 (∞ : OnePoint ℝ)} = 0 := by
    rw [ConformalDensity.areaDensity_measure, visualMeasure_hypOrigin, measure_singleton]
  have hns : ∀ᵐ x ∂(realMeasureOfConformalDensity (ConformalDensity.areaDensity 1)),
      sl2RealDenom (Matrix.SpecialLinearGroup.dilation s) x ≠ 0 :=
    Eventually.of_forall fun x ↦ by rw [sl2RealDenom_dilation]; exact (Real.exp_pos _).ne'
  have heq := integral_realMeasureOfConformalDensity_eq_sl2RealAction_of_isInvariant
    (ConformalDensity.areaDensity 1) (ConformalDensity.areaDensity_isInvariant 1 ⊤)
    (Subgroup.mem_top _) hinf hns f
  refine heq.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  dsimp only
  rw [sl2RealAction_dilation, sl2RealDenom_dilation, Nat.cast_one, Real.rpow_one]
  have hexp : (Real.exp (-(s / 2)) ^ 2)⁻¹ = Real.exp s := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * -(s / 2) = -s by ring, Real.exp_neg, inv_inv]
  rw [hexp]

theorem integral_realMeasureOfConformalDensity_areaDensity_inversion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂(realMeasureOfConformalDensity (ConformalDensity.areaDensity 1)) =
      ∫ x, f (-x⁻¹) ∂(realMeasureOfConformalDensity (ConformalDensity.areaDensity 1)) := by
  have : NullSingletonClass (sphereMeasure 1) := nullSingletonClass_sphereMeasure (by norm_num)
  have hinf : (ConformalDensity.areaDensity 1).measure (hypOrigin 1)
      {onePointToHypSphere1 (∞ : OnePoint ℝ)} = 0 := by
    rw [ConformalDensity.areaDensity_measure, visualMeasure_hypOrigin, measure_singleton]
  have h0 : realMeasureOfConformalDensity (ConformalDensity.areaDensity 1) {0} = 0 := by
    rw [realMeasureOfConformalDensity_def, measurableEmbedding_realToHypSphere1.comap_apply,
      Set.image_singleton, ConformalDensity.areaDensity_measure, visualMeasure_hypOrigin,
      measure_singleton]
  have hns : ∀ᵐ x ∂(realMeasureOfConformalDensity (ConformalDensity.areaDensity 1)),
      sl2RealDenom inversionSL x ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) h0
    simpa [sl2RealDenom_inversionSL] using hx
  have heq := integral_realMeasureOfConformalDensity_eq_sl2RealAction_of_isInvariant
    (ConformalDensity.areaDensity 1) (ConformalDensity.areaDensity_isInvariant 1 ⊤)
    (Subgroup.mem_top _) hinf hns f
  refine heq.trans (integral_congr_ae ?_)
  filter_upwards [hns] with x hx
  have hx0 : x ≠ 0 := by simpa [sl2RealDenom_inversionSL] using hx
  rw [sl2RealAction_inversionSL, sl2RealDenom_inversionSL, Nat.cast_one, Real.rpow_one]
  have hfac : (1 + x ^ 2) / (1 + (-x⁻¹) ^ 2) * ((-x) ^ 2)⁻¹ = 1 := by field_simp [hx0]; ring
  rw [hfac, one_smul]

end RealConformalDensity

end PaperLib.HyperbolicConformal

end
