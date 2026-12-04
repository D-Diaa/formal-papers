/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# Signed Riesz–Markov–Kakutani Isometric Equivalence on Compact Hausdorff Spaces

On any compact Hausdorff Borel space `K` (without assuming metrizability or second countability),
integration against signed Borel measures of regular variation
(`MeasureTheory.VectorMeasure.regularSubmodule K ℝ`) defines a surjective real-linear isometry onto
the strong dual `StrongDual ℝ C(K, ℝ)`.

This module establishes:
1. Total-variation norm preservation `‖VectorMeasure.regularSubmodule.toDual K ℝ μ‖ = ‖μ‖` via the
   polar Radon–Nikodym density `VectorMeasure.scalarRNDeriv`, `L¹` density of `C(K, ℝ)` for weakly
   regular finite Borel measures on normal spaces, and unit-ball radial truncation;
2. Surjectivity of `VectorMeasure.regularSubmodule.toDual K ℝ` by decomposing any
   `φ : StrongDual ℝ C(K, ℝ)` into positive and negative Riesz–Kantorovich parts on `C_c(K, ℝ)` and
   taking the difference `P.withDensityᵥ 1 - N.withDensityᵥ 1` of their regular Riesz measures;
3. The bundled linear isometric equivalence `VectorMeasure.regularSubmodule.toDualEquivReal`,
   uniqueness characterizations of `toDualEquivReal.symm` for regular signed and positive measures,
   and point-evaluation norm separation `‖evalCLM ℝ x - evalCLM ℝ y‖ = 2` (`x ≠ y`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `MeasureTheory.VectorMeasure.regularSubmodule.toDualEquivReal`: real-linear isometric equivalence
  between `VectorMeasure.regularSubmodule K ℝ` and `StrongDual ℝ C(K, ℝ)` on any compact Hausdorff
  Borel space `K`.

## Main results

* `MeasureTheory.VectorMeasure.regularSubmodule.norm_toDual_eq_norm_real`: operator norm equals
  total-variation norm `‖toDual K ℝ μ‖ = ‖μ‖`.
* `MeasureTheory.VectorMeasure.regularSubmodule.toDual_surjective_real`: surjectivity of
  `toDual K ℝ` onto `StrongDual ℝ C(K, ℝ)`.
* `MeasureTheory.VectorMeasure.regularSubmodule.symm_toDualEquivReal_eq_of_integral_eq`,
  `MeasureTheory.VectorMeasure.regularSubmodule.symm_toDualEquivReal_eq_withDensity`,
  `MeasureTheory.VectorMeasure.regularSubmodule.norm_eq_measureReal_univ_of_integral_eq`:
  uniqueness and norm identification for regular signed and positive representing measures.
* `MeasureTheory.VectorMeasure.regularSubmodule.toDualEquivReal_dirac`,
  `MeasureTheory.VectorMeasure.regularSubmodule.toDualEquivReal_symm_evalCLM`,
  `MeasureTheory.VectorMeasure.regularSubmodule.norm_dirac_sub_dirac`,
  `MeasureTheory.VectorMeasure.regularSubmodule.norm_evalCLM_sub_evalCLM`:
  Dirac/evaluation correspondence and point-mass separation of distance `2`.

## References

* S. Kakutani, *Concrete Representation of Abstract (M)-Spaces (A characterization of the Space of
  Continuous Functions)*, Ann. of Math. (2) **42** (1941), no. 4, 994–1024,
  `doi:10.2307/1968778`.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys and Monographs, vol. 15,
  American Mathematical Society, Providence, RI, 1977, `Zbl 0369.46039`.
* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, John Wiley & Sons,
  New York, 1984.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, `ISBN 0-07-100276-6`.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`, `ISBN 978-3-540-34513-8`.

## Tags

Riesz-Markov-Kakutani, signed measure, regular Borel measure, compact Hausdorff space,
total variation, dual space
-/

public section

noncomputable section

open Filter Set Topology
open scoped CompactlySupported ENNReal NNReal

namespace MeasureTheory

section CompactHausdorff

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]

/-! ### 1. Total-variation norm isometry -/

private def clipUnitReal (w : ℝ) : ℝ := (max 1 ‖w‖)⁻¹ * w

private lemma continuous_clipUnitReal : Continuous clipUnitReal :=
  ((continuous_const.max continuous_norm).inv₀ fun _ ↦ by positivity).mul continuous_id

private lemma norm_clipUnitReal_le_one (w : ℝ) : ‖clipUnitReal w‖ ≤ 1 := by
  rw [clipUnitReal, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _)))]
  by_cases hw : ‖w‖ ≤ 1
  · rw [max_eq_left hw, inv_one, one_mul]; exact hw
  · push Not at hw
    rw [max_eq_right hw.le, inv_mul_cancel₀ (ne_of_gt (lt_trans zero_lt_one hw))]

private lemma norm_clipUnitReal_sub_le {w z : ℝ} (hz : ‖z‖ = 1) :
    ‖clipUnitReal w - z‖ ≤ 2 * ‖w - z‖ := by
  have h1 : ‖clipUnitReal w - w‖ ≤ ‖w - z‖ := by
    by_cases hw : ‖w‖ ≤ 1
    · rw [clipUnitReal, max_eq_left hw, inv_one, one_mul, sub_self, norm_zero]
      exact norm_nonneg _
    · push Not at hw
      have hsub : clipUnitReal w - w = (‖w‖⁻¹ - 1) * w := by
        rw [clipUnitReal, max_eq_right hw.le, sub_mul, one_mul]
      rw [hsub, norm_mul, Real.norm_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ hw.le))]
      have hpos : 0 < ‖w‖ := lt_trans zero_lt_one hw
      have hmul : -(‖w‖⁻¹ - 1) * ‖w‖ = ‖w‖ - 1 := by
        rw [neg_sub, sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
      rw [hmul, ← hz]
      exact (abs_le.mp (abs_norm_sub_norm_le w z)).2
  have hsplit : clipUnitReal w - z = (clipUnitReal w - w) + (w - z) := by ring
  calc ‖clipUnitReal w - z‖ = ‖(clipUnitReal w - w) + (w - z)‖ := congrArg norm hsplit
    _ ≤ ‖clipUnitReal w - w‖ + ‖w - z‖ := norm_add_le _ _
    _ ≤ ‖w - z‖ + ‖w - z‖ := add_le_add h1 le_rfl
    _ = 2 * ‖w - z‖ := by ring

private lemma exists_continuous_norm_le_one_integral_sub_lt_real (ρ : Measure K) [IsFiniteMeasure ρ]
    [ρ.WeaklyRegular] {u : K → ℝ} (hu : AEStronglyMeasurable u ρ)
    (hu1 : ∀ᵐ x ∂ρ, ‖u x‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(K, ℝ), (∀ x, ‖f x‖ ≤ 1) ∧ ∫ x, ‖f x - u x‖ ∂ρ < ε := by
  have hu_int : Integrable u ρ :=
    Integrable.of_bound hu 1 (hu1.mono fun _ hx ↦ hx.le)
  set uLp : Lp ℝ 1 ρ := hu_int.toL1 u
  have hdense := ContinuousMap.toLp_denseRange (E := ℝ) (α := K) (p := 1) (μ := ρ) (𝕜 := ℝ)
    ENNReal.one_ne_top
  obtain ⟨_, ⟨f₀, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp
    (hdense.closure_range ▸ Set.mem_univ uLp) (ε / 2) (half_pos hε)
  have hf₀_int : ∫ x, ‖f₀ x - u x‖ ∂ρ < ε / 2 := by
    have hnorm : ‖ContinuousMap.toLp 1 ρ ℝ f₀ - uLp‖ = ∫ x, ‖f₀ x - u x‖ ∂ρ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 1 ρ ℝ f₀) uLp,
        ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) ρ f₀, hu_int.coeFn_toL1]
        with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3]
    rw [dist_comm, dist_eq_norm] at hy_dist
    exact hnorm ▸ hy_dist
  let f : C(K, ℝ) := ⟨fun x ↦ clipUnitReal (f₀ x), continuous_clipUnitReal.comp f₀.continuous⟩
  refine ⟨f, fun x ↦ norm_clipUnitReal_le_one (f₀ x), ?_⟩
  calc ∫ x, ‖f x - u x‖ ∂ρ
      ≤ ∫ x, 2 * ‖f₀ x - u x‖ ∂ρ :=
        integral_mono_ae ((f.integrable ρ).sub hu_int).norm
          (((f₀.integrable ρ).sub hu_int).norm.const_mul 2) <|
            hu1.mono fun _ hx ↦ norm_clipUnitReal_sub_le hx
    _ = 2 * ∫ x, ‖f₀ x - u x‖ ∂ρ := integral_const_mul _ _
    _ < 2 * (ε / 2) := by linarith
    _ = ε := by ring

/-- On a compact Hausdorff Borel space `K`, the integration functional
`VectorMeasure.regularSubmodule.toDual K ℝ μ` has operator norm equal to the total-variation norm
`‖μ‖ = |μ|(K)`. -/
@[simp, grind =]
theorem VectorMeasure.regularSubmodule.norm_toDual_eq_norm_real
    (μ : VectorMeasure.regularSubmodule K ℝ) :
    ‖VectorMeasure.regularSubmodule.toDual K ℝ μ‖ = ‖μ‖ := by
  refine le_antisymm (VectorMeasure.regularSubmodule.norm_toDual_le μ) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set ν : SignedMeasure K := (μ : SignedMeasure K)
  set ρ : Measure K := ν.variation
  set u : K → ℝ := VectorMeasure.scalarRNDeriv ν ρ
  have hu_ae : ∀ᵐ x ∂ρ, ‖u x‖ = 1 := VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one ν
  have hu_int : Integrable u ρ := VectorMeasure.integrable_scalarRNDeriv ν ρ
  have hdens : ρ.withDensityᵥ u = ν :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv ν ρ Measure.AbsolutelyContinuous.rfl
  obtain ⟨f, hf1, hfε⟩ := exists_continuous_norm_le_one_integral_sub_lt_real ρ
    hu_int.aestronglyMeasurable hu_ae hε
  have hf_norm : ‖f‖ ≤ 1 := (ContinuousMap.norm_le f zero_le_one).mpr hf1
  have hμf : VectorMeasure.regularSubmodule.toDual K ℝ μ f = ∫ x, f x * u x ∂ρ := by
    rw [VectorMeasure.regularSubmodule.toDual_apply]
    change ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; ν] = ∫ x, f x * u x ∂ρ
    rw [← hdens]
    exact VectorMeasure.integral_mul_withDensityᵥ hu_int
  have h1 : ∫ x, u x * u x ∂ρ = ρ.real Set.univ := by
    have h_eq : (fun x ↦ u x * u x) =ᵐ[ρ] fun _ ↦ (1 : ℝ) :=
      hu_ae.mono fun x hx ↦ by
        dsimp only
        rw [← abs_mul_abs_self, ← Real.norm_eq_abs, hx, mul_one]
    rw [MeasureTheory.integral_congr_ae h_eq, MeasureTheory.integral_const, smul_eq_mul, mul_one]
  have hint_fu : Integrable (fun x ↦ f x * u x) ρ :=
    hu_int.bdd_mul f.continuous.aestronglyMeasurable (ae_of_all _ hf1)
  have hint_uu : Integrable (fun x ↦ u x * u x) ρ :=
    Integrable.of_bound (hu_int.aestronglyMeasurable.mul hu_int.aestronglyMeasurable) 1
      (hu_ae.mono fun x hx ↦ by rw [norm_mul, hx, mul_one])
  have hdiff : ‖VectorMeasure.regularSubmodule.toDual K ℝ μ f - ρ.real Set.univ‖ < ε := by
    rw [hμf, ← h1, ← MeasureTheory.integral_sub hint_fu hint_uu]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt ?_
    refine (MeasureTheory.integral_mono_ae (hint_fu.sub hint_uu).norm
      ((f.integrable ρ).sub hu_int).norm (hu_ae.mono fun x hx ↦ ?_)).trans_lt hfε
    dsimp only [Pi.sub_apply]; rw [← sub_mul, norm_mul, hx, mul_one]
  have htri : ρ.real Set.univ - ‖VectorMeasure.regularSubmodule.toDual K ℝ μ f‖ ≤
      ‖VectorMeasure.regularSubmodule.toDual K ℝ μ f - ρ.real Set.univ‖ := by
    have hsub := norm_sub_norm_le (ρ.real Set.univ) (VectorMeasure.regularSubmodule.toDual K ℝ μ f)
    rwa [Real.norm_of_nonneg measureReal_nonneg, norm_sub_rev] at hsub
  have hle_op : ‖VectorMeasure.regularSubmodule.toDual K ℝ μ f‖ ≤
      ‖VectorMeasure.regularSubmodule.toDual K ℝ μ‖ :=
    ((VectorMeasure.regularSubmodule.toDual K ℝ μ).le_opNorm f).trans
      (mul_le_of_le_one_right (norm_nonneg _) hf_norm)
  rw [VectorMeasure.regularSubmodule.norm_def]
  linarith

/-! ### 2. Surjectivity via Riesz–Kantorovich order decomposition -/

private def dualCc (φ : StrongDual ℝ C(K, ℝ)) : C_c(K, ℝ) →ₗ[ℝ] ℝ where
  toFun f := φ f.toContinuousMap
  map_add' f g := map_add φ f.toContinuousMap g.toContinuousMap
  map_smul' r f := map_smul φ r f.toContinuousMap

omit [T2Space K] [MeasurableSpace K] [BorelSpace K] in
private lemma orderBounded_dualCc (φ : StrongDual ℝ C(K, ℝ)) (f : C_c(K, ℝ)) :
    BddAbove (dualCc φ '' Icc 0 f) := by
  refine ⟨‖φ‖ * ‖f.toContinuousMap‖, ?_⟩
  rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
  have hnorm : ‖g.toContinuousMap‖ ≤ ‖f.toContinuousMap‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ by
      simpa [Real.norm_of_nonneg (hg0 x)] using
        (hgf x).trans ((le_abs_self _).trans (f.toContinuousMap.norm_coe_le_norm x))
  calc dualCc φ g ≤ ‖dualCc φ g‖ := le_abs_self _
    _ ≤ ‖φ‖ * ‖g.toContinuousMap‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ * ‖f.toContinuousMap‖ :=
      mul_le_mul_of_nonneg_left hnorm (ContinuousLinearMap.opNorm_nonneg φ)

private abbrev posRieszMeasure (φ : StrongDual ℝ C(K, ℝ)) : Measure K :=
  RealRMK.rieszMeasure (TauCeti.RealRMK.posPart (dualCc φ) (orderBounded_dualCc φ))

private abbrev negRieszMeasure (φ : StrongDual ℝ C(K, ℝ)) : Measure K :=
  RealRMK.rieszMeasure (TauCeti.RealRMK.negPart (dualCc φ) (orderBounded_dualCc φ))

private def signedPartReal (φ : StrongDual ℝ C(K, ℝ)) : SignedMeasure K :=
  (posRieszMeasure φ).withDensityᵥ (fun _ ↦ (1 : ℝ)) -
    (negRieszMeasure φ).withDensityᵥ (fun _ ↦ (1 : ℝ))

private lemma regular_variation_signedPartReal (φ : StrongDual ℝ C(K, ℝ)) :
    (signedPartReal φ).variation.Regular := by
  have hle : (signedPartReal φ).variation ≤ posRieszMeasure φ + negRieszMeasure φ := by
    refine VectorMeasure.variation_sub_le.trans_eq ?_
    rw [Measure.variation_withDensityᵥ_one, Measure.variation_withDensityᵥ_one]
  exact (Measure.absolutelyContinuous_of_le hle).regular

private lemma integral_signedPartReal (φ : StrongDual ℝ C(K, ℝ)) (g : C(K, ℝ)) :
    ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; signedPartReal φ] = φ g := by
  have hsub := VectorMeasure.integral_sub_vectorMeasure (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := g) (μ := (posRieszMeasure φ).withDensityᵥ (fun _ ↦ (1 : ℝ)))
    (ν := (negRieszMeasure φ).withDensityᵥ (fun _ ↦ (1 : ℝ)))
    (by rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ_one]; exact g.integrable _)
    (by rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ_one]; exact g.integrable _)
  change ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ;
    (posRieszMeasure φ).withDensityᵥ (fun _ ↦ (1 : ℝ)) -
      (negRieszMeasure φ).withDensityᵥ (fun _ ↦ (1 : ℝ))] = φ g
  rw [hsub, VectorMeasure.integral_mul_withDensityᵥ_one,
    VectorMeasure.integral_mul_withDensityᵥ_one]
  exact TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart
    (orderBounded_dualCc φ) (CompactlySupportedContinuousMap.continuousMapEquiv g)

/-- On a compact Hausdorff Borel space `K`, every continuous linear functional
`φ : StrongDual ℝ C(K, ℝ)` lies in the range of `VectorMeasure.regularSubmodule.toDual K ℝ`. -/
theorem VectorMeasure.regularSubmodule.toDual_surjective_real :
    Function.Surjective (VectorMeasure.regularSubmodule.toDual K ℝ) := fun φ ↦
  ⟨⟨signedPartReal φ, VectorMeasure.mem_regularSubmodule.mpr (regular_variation_signedPartReal φ)⟩,
    ContinuousLinearMap.ext fun g ↦ by
      rw [VectorMeasure.regularSubmodule.toDual_apply]
      exact integral_signedPartReal φ g⟩

/-! ### 3. Bundled linear isometric equivalence and inverse identification -/

/-- **Compact Hausdorff Signed Riesz–Markov–Kakutani Isometric Equivalence**: on any compact
Hausdorff Borel space `K`, integration defines a real-linear isometric equivalence between the
space `VectorMeasure.regularSubmodule K ℝ` of signed Borel measures of regular variation and the
strong dual `StrongDual ℝ C(K, ℝ)`. -/
@[expose] def VectorMeasure.regularSubmodule.toDualEquivReal :
    VectorMeasure.regularSubmodule K ℝ ≃ₗᵢ[ℝ] StrongDual ℝ C(K, ℝ) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (VectorMeasure.regularSubmodule.toDual K ℝ).toLinearMap
      norm_map' := VectorMeasure.regularSubmodule.norm_toDual_eq_norm_real }
    VectorMeasure.regularSubmodule.toDual_surjective_real

/-- Unfolding identity relating `toDualEquivReal` to `toDual K ℝ`. -/
theorem VectorMeasure.regularSubmodule.toDualEquivReal_def
    (μ : VectorMeasure.regularSubmodule K ℝ) :
    VectorMeasure.regularSubmodule.toDualEquivReal μ =
      VectorMeasure.regularSubmodule.toDual K ℝ μ :=
  rfl

/-- Applying `toDualEquivReal μ` to `f : C(K, ℝ)` integrates `f` against `μ`. -/
@[simp, grind =]
theorem VectorMeasure.regularSubmodule.toDualEquivReal_apply
    (μ : VectorMeasure.regularSubmodule K ℝ) (f : C(K, ℝ)) :
    VectorMeasure.regularSubmodule.toDualEquivReal μ f =
      ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; (μ : SignedMeasure K)] :=
  VectorMeasure.regularSubmodule.toDual_apply μ f

/-- `toDualEquivReal` maps the Dirac signed measure `dirac x` to the evaluation functional
`ContinuousMap.evalCLM ℝ x`. -/
@[simp, grind =]
theorem VectorMeasure.regularSubmodule.toDualEquivReal_dirac (x : K) :
    VectorMeasure.regularSubmodule.toDualEquivReal (VectorMeasure.regularSubmodule.dirac x) =
      ContinuousMap.evalCLM ℝ x :=
  VectorMeasure.regularSubmodule.toDual_dirac x

/-- Evaluating `toDualEquivReal (dirac x)` at `f : C(K, ℝ)` gives `f x`. -/
theorem VectorMeasure.regularSubmodule.toDualEquivReal_dirac_apply (x : K) (f : C(K, ℝ)) :
    VectorMeasure.regularSubmodule.toDualEquivReal (VectorMeasure.regularSubmodule.dirac x) f =
      f x :=
  VectorMeasure.regularSubmodule.toDual_dirac_apply x f

/-- Left inverse identity: `toDualEquivReal.symm (toDual K ℝ μ) = μ`. -/
@[simp, grind =]
theorem VectorMeasure.regularSubmodule.toDualEquivReal_symm_toDual
    (μ : VectorMeasure.regularSubmodule K ℝ) :
    (VectorMeasure.regularSubmodule.toDualEquivReal (K := K)).symm
      (VectorMeasure.regularSubmodule.toDual K ℝ μ) = μ :=
  (VectorMeasure.regularSubmodule.toDualEquivReal (K := K)).symm_apply_apply μ

/-- Right inverse identity: `toDual K ℝ (toDualEquivReal.symm φ) = φ`. -/
@[simp, grind =]
theorem VectorMeasure.regularSubmodule.toDual_toDualEquivReal_symm (φ : StrongDual ℝ C(K, ℝ)) :
    VectorMeasure.regularSubmodule.toDual K ℝ
      ((VectorMeasure.regularSubmodule.toDualEquivReal (K := K)).symm φ) = φ :=
  (VectorMeasure.regularSubmodule.toDualEquivReal (K := K)).apply_symm_apply φ

/-- Integrating `f : C(K, ℝ)` against the representing measure `toDualEquivReal.symm φ` recovers
`φ f`. -/
@[simp, grind =]
theorem VectorMeasure.regularSubmodule.integral_toDualEquivReal_symm
    (φ : StrongDual ℝ C(K, ℝ)) (f : C(K, ℝ)) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ;
      (((VectorMeasure.regularSubmodule.toDualEquivReal (K := K)).symm φ :
        VectorMeasure.regularSubmodule K ℝ) : SignedMeasure K)] = φ f := by
  rw [← VectorMeasure.regularSubmodule.toDualEquivReal_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- `toDualEquivReal.symm` maps the point evaluation `ContinuousMap.evalCLM ℝ x` to `dirac x`. -/
@[simp, grind =]
theorem VectorMeasure.regularSubmodule.toDualEquivReal_symm_evalCLM (x : K) :
    (VectorMeasure.regularSubmodule.toDualEquivReal (K := K)).symm
      (ContinuousMap.evalCLM ℝ x : StrongDual ℝ C(K, ℝ)) =
      VectorMeasure.regularSubmodule.dirac x := by
  rw [← VectorMeasure.regularSubmodule.toDualEquivReal_dirac,
    (VectorMeasure.regularSubmodule.toDualEquivReal (K := K)).symm_apply_apply]

/-- The total variation of `toDualEquivReal.symm φ` on `Set.univ` equals the dual norm `‖φ‖`. -/
@[simp, grind =]
theorem VectorMeasure.regularSubmodule.variation_toDualEquivReal_symm_real_univ
    (φ : StrongDual ℝ C(K, ℝ)) :
    (((VectorMeasure.regularSubmodule.toDualEquivReal (K := K)).symm φ :
      VectorMeasure.regularSubmodule K ℝ) : SignedMeasure K).variation.real Set.univ = ‖φ‖ := by
  rw [← VectorMeasure.regularSubmodule.norm_def, LinearIsometryEquiv.norm_map]

omit [T2Space K] [BorelSpace K] in
/-- For a regular Borel measure `ν` on a compact space `K`, the unit-density signed measure
`ν.withDensityᵥ 1` has regular variation equal to `ν`. -/
theorem VectorMeasure.regularSubmodule.regular_variation_withDensityᵥ_one
    (ν : Measure K) [ν.Regular] :
    (ν.withDensityᵥ (fun _ ↦ (1 : ℝ))).variation.Regular := by
  rw [Measure.variation_withDensityᵥ_one]
  infer_instance

/-- If a signed Borel measure `ρ` with regular variation integrates every `f : C(K, ℝ)` to `φ f`,
then `toDualEquivReal.symm φ` equals `ρ` in `VectorMeasure.regularSubmodule K ℝ`. -/
theorem VectorMeasure.regularSubmodule.symm_toDualEquivReal_eq_of_integral_eq
    {φ : StrongDual ℝ C(K, ℝ)} {ρ : SignedMeasure K} [hρ : ρ.variation.Regular]
    (h : ∀ f : C(K, ℝ), ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; ρ] = φ f) :
    (VectorMeasure.regularSubmodule.toDualEquivReal (K := K)).symm φ =
      ⟨ρ, VectorMeasure.mem_regularSubmodule.mpr hρ⟩ := by
  apply (VectorMeasure.regularSubmodule.toDualEquivReal (K := K)).injective
  ext f
  rw [LinearIsometryEquiv.apply_symm_apply,
    VectorMeasure.regularSubmodule.toDualEquivReal_apply, h f]

/-- If a regular Borel measure `ν` on a compact Hausdorff Borel space `K` integrates every
`f : C(K, ℝ)` to `φ f`, then `toDualEquivReal.symm φ` is the unit-density signed measure
`ν.withDensityᵥ 1`. -/
theorem VectorMeasure.regularSubmodule.symm_toDualEquivReal_eq_withDensity
    {φ : StrongDual ℝ C(K, ℝ)} {ν : Measure K} [ν.Regular]
    (h : ∀ f : C(K, ℝ), ∫ x, f x ∂ν = φ f) :
    (VectorMeasure.regularSubmodule.toDualEquivReal (K := K)).symm φ =
      ⟨ν.withDensityᵥ (fun _ ↦ (1 : ℝ)),
        VectorMeasure.mem_regularSubmodule.mpr
          (VectorMeasure.regularSubmodule.regular_variation_withDensityᵥ_one ν)⟩ := by
  have : (ν.withDensityᵥ (fun _ ↦ (1 : ℝ))).variation.Regular :=
    VectorMeasure.regularSubmodule.regular_variation_withDensityᵥ_one ν
  refine VectorMeasure.regularSubmodule.symm_toDualEquivReal_eq_of_integral_eq fun f ↦ ?_
  rw [VectorMeasure.integral_mul_withDensityᵥ_one, h f]

/-- If a regular Borel measure `ν` on a compact Hausdorff Borel space `K` integrates every
`f : C(K, ℝ)` to `φ f`, then `‖φ‖ = ν.real Set.univ`. -/
theorem VectorMeasure.regularSubmodule.norm_eq_measureReal_univ_of_integral_eq
    {φ : StrongDual ℝ C(K, ℝ)} {ν : Measure K} [ν.Regular]
    (h : ∀ f : C(K, ℝ), ∫ x, f x ∂ν = φ f) :
    ‖φ‖ = ν.real Set.univ := by
  rw [← VectorMeasure.regularSubmodule.variation_toDualEquivReal_symm_real_univ,
    VectorMeasure.regularSubmodule.symm_toDualEquivReal_eq_withDensity h,
    Measure.variation_withDensityᵥ_one]

/-! ### 4. Point-mass norm separation -/

omit [CompactSpace K] in
/-- On a Hausdorff Borel space `K`, distinct Dirac signed measures `dirac x` and `dirac y` have
total-variation distance `2`. -/
theorem VectorMeasure.regularSubmodule.norm_dirac_sub_dirac {x y : K} (hxy : x ≠ y) :
    ‖(VectorMeasure.regularSubmodule.dirac x : VectorMeasure.regularSubmodule K ℝ) -
      VectorMeasure.regularSubmodule.dirac y‖ = 2 := by
  refine le_antisymm ?_ ?_
  · calc ‖(VectorMeasure.regularSubmodule.dirac x : VectorMeasure.regularSubmodule K ℝ) -
          VectorMeasure.regularSubmodule.dirac y‖
        ≤ ‖(VectorMeasure.regularSubmodule.dirac x : VectorMeasure.regularSubmodule K ℝ)‖ +
            ‖(VectorMeasure.regularSubmodule.dirac y : VectorMeasure.regularSubmodule K ℝ)‖ :=
          norm_sub_le _ _
      _ = 1 + 1 := by
          rw [VectorMeasure.regularSubmodule.norm_dirac,
            VectorMeasure.regularSubmodule.norm_dirac]
      _ = 2 := by norm_num
  · let μ : VectorMeasure.regularSubmodule K ℝ :=
      VectorMeasure.regularSubmodule.dirac x - VectorMeasure.regularSubmodule.dirac y
    let ν : SignedMeasure K := (μ : SignedMeasure K)
    have hx_meas : MeasurableSet ({x} : Set K) := isClosed_singleton.measurableSet
    have hy_meas : MeasurableSet ({y} : Set K) := isClosed_singleton.measurableSet
    have hdisj : Disjoint ({x} : Set K) {y} := Set.disjoint_singleton.mpr hxy
    have hν : ν = VectorMeasure.dirac x (1 : ℝ) - VectorMeasure.dirac y (1 : ℝ) := by
      dsimp only [ν, μ]
      rw [Submodule.coe_sub, VectorMeasure.regularSubmodule.coe_dirac,
        VectorMeasure.regularSubmodule.coe_dirac]
    have hνx : ν {x} = 1 := by
      rw [hν, _root_.sub_apply, VectorMeasure.dirac_apply_of_mem hx_meas (Set.mem_singleton x),
        VectorMeasure.dirac_apply_of_notMem
          (show y ∉ ({x} : Set K) from fun h ↦ hxy (Set.mem_singleton_iff.mp h).symm),
        sub_zero]
    have hνy : ν {y} = -1 := by
      rw [hν, _root_.sub_apply,
        VectorMeasure.dirac_apply_of_notMem
          (show x ∉ ({y} : Set K) from fun h ↦ hxy (Set.mem_singleton_iff.mp h)),
        VectorMeasure.dirac_apply_of_mem hy_meas (Set.mem_singleton y), zero_sub]
    have hle_x : 1 ≤ ν.variation.real {x} := by
      have h := VectorMeasure.norm_measure_le_variation (μ := ν) (E := {x}) (measure_ne_top _ _)
      rwa [hνx, norm_one] at h
    have hle_y : 1 ≤ ν.variation.real {y} := by
      have h := VectorMeasure.norm_measure_le_variation (μ := ν) (E := {y}) (measure_ne_top _ _)
      rwa [hνy, norm_neg, norm_one] at h
    calc (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ ν.variation.real {x} + ν.variation.real {y} := add_le_add hle_x hle_y
      _ = ν.variation.real ({x} ∪ {y}) := (measureReal_union hdisj hy_meas).symm
      _ ≤ ν.variation.real Set.univ := measureReal_mono (subset_univ _)
      _ = ‖μ‖ := (VectorMeasure.regularSubmodule.norm_def μ).symm

/-- On a compact Hausdorff Borel space `K`, evaluation functionals at distinct points `x ≠ y` have
dual operator-norm distance `2`. -/
theorem VectorMeasure.regularSubmodule.norm_evalCLM_sub_evalCLM {x y : K} (hxy : x ≠ y) :
    ‖(ContinuousMap.evalCLM ℝ x : StrongDual ℝ C(K, ℝ)) -
      (ContinuousMap.evalCLM ℝ y : StrongDual ℝ C(K, ℝ))‖ = 2 := by
  rw [← VectorMeasure.regularSubmodule.toDualEquivReal_dirac,
    ← VectorMeasure.regularSubmodule.toDualEquivReal_dirac, ← LinearIsometryEquiv.map_sub,
    LinearIsometryEquiv.norm_map, VectorMeasure.regularSubmodule.norm_dirac_sub_dirac hxy]

end CompactHausdorff

end MeasureTheory
