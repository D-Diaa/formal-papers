/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.ComplexMeasureDecomposition
public import PaperLib.Probability.LevyProcess.LevyExponent1D
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.Compactification.OnePoint.Basic

import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Unitized $L^1(\mathbb{R})$ Subalgebra, Winding Index, and Krein–Berger Theorem

Constructs the unitized $L^1(\mathbb{R})$ Banach subalgebra `ℂ ⊕ L¹(ℝ)` inside
`ConvMeasureAlgebra ℝ` (`unitizedL1Subalgebra`), proves its `‖c‖ + ‖f‖` norm decomposition,
completeness, and Gelfand character classification over `OnePoint ℝ`, establishes stabilization
and integrality of `kreinBergerIndex`, evaluates the Krein index kernel identity via Fubini, and
proves Krein–Berger's exponential representation theorem under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter Set TopologicalSpace Topology
open scoped MeasureTheory NNReal Topology ComplexConjugate

namespace MeasureTheory

/-! ### 0. Exponential Cauchy–Szegő kernels `e^{-x} 1_{(0,∞)}` and `e^{x} 1_{(-∞,0]}` -/

section ExponentialKernels

/-- Right-sided exponential kernel `x ↦ 1_{(0, ∞)}(x) e^{-x}`, transform `(1 - i t)⁻¹`. -/
def kreinRightKernel (x : ℝ) : ℂ := if 0 < x then (Real.exp (-x) : ℂ) else 0

/-- Left-sided exponential kernel `x ↦ 1_{(-∞, 0]}(x) e^{x}`, transform `(1 + i t)⁻¹`. -/
def kreinLeftKernel (x : ℝ) : ℂ := if x ≤ 0 then (Real.exp x : ℂ) else 0

/-- Evaluates `kreinRightKernel`. -/
@[simp, grind =] theorem kreinRightKernel_apply (x : ℝ) :
    kreinRightKernel x = if 0 < x then (Real.exp (-x) : ℂ) else 0 := by rw [kreinRightKernel]

/-- Evaluates `kreinLeftKernel`. -/
@[simp, grind =] theorem kreinLeftKernel_apply (x : ℝ) :
    kreinLeftKernel x = if x ≤ 0 then (Real.exp x : ℂ) else 0 := by rw [kreinLeftKernel]

/-- `kreinRightKernel` belongs to `L¹(ℝ)`. -/
theorem integrable_kreinRightKernel : Integrable kreinRightKernel volume := by
  rw [show kreinRightKernel = Set.indicator (Set.Ioi (0 : ℝ)) (fun y : ℝ ↦ (Real.exp (-y) : ℂ))
      from funext fun x ↦ by simp [Set.indicator_apply],
    integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_exp_neg_Ioi 0).ofReal

/-- `kreinLeftKernel` belongs to `L¹(ℝ)`. -/
theorem integrable_kreinLeftKernel : Integrable kreinLeftKernel volume := by
  rw [show kreinLeftKernel = Set.indicator (Set.Iic (0 : ℝ)) (fun y : ℝ ↦ (Real.exp y : ℂ))
      from funext fun x ↦ by simp [Set.indicator_apply],
    integrable_indicator_iff measurableSet_Iic]
  exact (integrableOn_exp_Iic 0).ofReal

private lemma one_sub_mul_I_ne_zero (t : ℝ) : (1 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

private lemma one_add_mul_I_ne_zero (t : ℝ) : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

/-- Fourier–Stieltjes transform of `kreinRightKernel` equals `(1 - t * I)⁻¹`. -/
theorem fourierStieltjesReal_kreinRightKernel (t : ℝ) :
    fourierStieltjesReal (ConvMeasureAlgebra.ofIntegrable kreinRightKernel).toMeasure t =
      (1 - (t : ℂ) * Complex.I)⁻¹ := by
  rw [ConvMeasureAlgebra.fourierStieltjesReal_ofIntegrable integrable_kreinRightKernel,
    show ∫ x : ℝ, kreinRightKernel x * Complex.exp ((t * x : ℝ) * Complex.I) =
      ∫ x : ℝ in Set.Ioi 0, Complex.exp ((-1 + (t : ℂ) * Complex.I) * x) by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : 0 < x <;> simp [kreinRightKernel_apply, hx, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1; ring,
    integral_exp_mul_complex_Ioi (by simp) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, one_div, ← inv_neg]
  congr 1; ring

/-- Fourier–Stieltjes transform of `kreinLeftKernel` equals `(1 + t * I)⁻¹`. -/
theorem fourierStieltjesReal_kreinLeftKernel (t : ℝ) :
    fourierStieltjesReal (ConvMeasureAlgebra.ofIntegrable kreinLeftKernel).toMeasure t =
      (1 + (t : ℂ) * Complex.I)⁻¹ := by
  rw [ConvMeasureAlgebra.fourierStieltjesReal_ofIntegrable integrable_kreinLeftKernel,
    show ∫ x : ℝ, kreinLeftKernel x * Complex.exp ((t * x : ℝ) * Complex.I) =
      ∫ x : ℝ in Set.Iic 0, Complex.exp ((1 + (t : ℂ) * Complex.I) * x) by
      rw [← integral_indicator measurableSet_Iic]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ≤ 0 <;> simp [kreinLeftKernel_apply, hx, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1; ring,
    integral_exp_mul_complex_Iic (by simp) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div]

private lemma fourierStieltjesReal_lp_toL1 {u : ℝ → ℂ} (hu : Integrable u volume) (t : ℝ) :
    fourierStieltjesReal (ConvMeasureAlgebra.lpToConvMeasureAlgebra (hu.toL1 u)).toMeasure t =
      ∫ x : ℝ, u x * Complex.exp ((t * x : ℝ) * Complex.I) := by
  rw [ConvMeasureAlgebra.lpToConvMeasureAlgebra_apply, ConvMeasureAlgebra.toMeasure_ofIntegrable,
    WithDensityᵥEq.congr_ae hu.coeFn_toL1, ← ConvMeasureAlgebra.toMeasure_ofIntegrable u,
    ConvMeasureAlgebra.fourierStieltjesReal_ofIntegrable hu]

private lemma fourierStieltjesReal_lp_kreinRightKernel (t : ℝ) :
    fourierStieltjesReal (ConvMeasureAlgebra.lpToConvMeasureAlgebra
      (integrable_kreinRightKernel.toL1 kreinRightKernel)).toMeasure t =
      (1 - (t : ℂ) * Complex.I)⁻¹ := by
  rw [fourierStieltjesReal_lp_toL1 integrable_kreinRightKernel t,
    ← ConvMeasureAlgebra.fourierStieltjesReal_ofIntegrable integrable_kreinRightKernel,
    fourierStieltjesReal_kreinRightKernel]

private lemma fourierStieltjesReal_lp_kreinLeftKernel (t : ℝ) :
    fourierStieltjesReal (ConvMeasureAlgebra.lpToConvMeasureAlgebra
      (integrable_kreinLeftKernel.toL1 kreinLeftKernel)).toMeasure t =
      (1 + (t : ℂ) * Complex.I)⁻¹ := by
  rw [fourierStieltjesReal_lp_toL1 integrable_kreinLeftKernel t,
    ← ConvMeasureAlgebra.fourierStieltjesReal_ofIntegrable integrable_kreinLeftKernel,
    fourierStieltjesReal_kreinLeftKernel]

end ExponentialKernels

/-! ### 1. Unitized `L¹(ℝ)` Banach subalgebra and Gelfand character classification -/

namespace ConvMeasureAlgebra

private lemma toMeasure_smul_one (c : ℂ) :
    (c • (1 : ConvMeasureAlgebra ℝ)).toMeasure = VectorMeasure.dirac 0 c := by
  rw [one_def, ← dirac_smul, mul_one, toMeasure_dirac]

/-- Total-variation norm identity `‖c • 1 + lpToConvMeasureAlgebra f‖ = ‖c‖ + ‖f‖`. -/
theorem norm_smul_one_add_lpToConvMeasureAlgebra (c : ℂ)
    (f : Lp ℂ 1 (volume : Measure ℝ)) :
    ‖c • (1 : ConvMeasureAlgebra ℝ) + lpToConvMeasureAlgebra f‖ = ‖c‖ + ‖f‖ := by
  have hms : (c • (1 : ConvMeasureAlgebra ℝ)).toMeasure.variation ⟂ₘ
      (lpToConvMeasureAlgebra f).toMeasure.variation := by
    refine ⟨({0} : Set ℝ)ᶜ, (measurableSet_singleton (0 : ℝ)).compl, ?_, ?_⟩
    · rw [toMeasure_smul_one, VectorMeasure.variation_dirac]; simp
    · rw [compl_compl]; exact ((isAbsContComplexMeasure_iff_variation_ac _).mp
        ((mem_range_lpToConvMeasureAlgebra_iff _).mp ⟨f, rfl⟩)) Real.volume_singleton
  rw [norm_def, toMeasure_add, VectorMeasure.variation_real_univ_add_of_mutuallySingular_variation
    hms, ← norm_def, ← norm_def, norm_smul, norm_one, mul_one, norm_lpToConvMeasureAlgebra]

private lemma smul_one_add_lp_injective :
    Function.Injective fun p : ℂ × Lp ℂ 1 (volume : Measure ℝ) ↦
      p.1 • (1 : ConvMeasureAlgebra ℝ) + lpToConvMeasureAlgebra p.2 := by
  rintro ⟨c₁, f₁⟩ ⟨c₂, f₂⟩ h; dsimp only at h
  have hnorm : ‖c₁ - c₂‖ + ‖f₁ - f₂‖ = 0 := by
    rw [← norm_smul_one_add_lpToConvMeasureAlgebra, sub_smul, map_sub,
      show (c₁ • 1 - c₂ • (1 : ConvMeasureAlgebra ℝ)) +
          (lpToConvMeasureAlgebra f₁ - lpToConvMeasureAlgebra f₂) =
        (c₁ • 1 + lpToConvMeasureAlgebra f₁) - (c₂ • 1 + lpToConvMeasureAlgebra f₂) by abel,
      h, sub_self, norm_zero]
  have hf : ‖f₁ - f₂‖ = 0 := le_antisymm (by linarith [norm_nonneg (c₁ - c₂)]) (norm_nonneg _)
  have hc : ‖c₁ - c₂‖ = 0 := le_antisymm (by linarith [norm_nonneg (f₁ - f₂)]) (norm_nonneg _)
  exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp hc)) (sub_eq_zero.mp (norm_eq_zero.mp hf))

private lemma mul_smul_one_add_lp (c₁ c₂ : ℂ) (f₁ f₂ : Lp ℂ 1 (volume : Measure ℝ)) :
    ∃ g : Lp ℂ 1 (volume : Measure ℝ),
      (c₁ • (1 : ConvMeasureAlgebra ℝ) + lpToConvMeasureAlgebra f₁) *
        (c₂ • (1 : ConvMeasureAlgebra ℝ) + lpToConvMeasureAlgebra f₂) =
          (c₁ * c₂) • 1 + lpToConvMeasureAlgebra g := by
  have hmem (c : ℂ) (f : Lp ℂ 1 (volume : Measure ℝ)) : c • lpToConvMeasureAlgebra f ∈
      absContIdeal := by
    rw [← map_smul, mem_absContIdeal_iff]
    exact (mem_range_lpToConvMeasureAlgebra_iff _).mp ⟨c • f, rfl⟩
  have hac : c₁ • lpToConvMeasureAlgebra f₂ + c₂ • lpToConvMeasureAlgebra f₁ +
      lpToConvMeasureAlgebra f₁ * lpToConvMeasureAlgebra f₂ ∈ absContIdeal :=
    absContIdeal.add_mem (absContIdeal.add_mem (hmem c₁ f₂) (hmem c₂ f₁))
      (absContIdeal.mul_mem_right _
        ((mem_absContIdeal_iff _).mpr ((mem_range_lpToConvMeasureAlgebra_iff _).mp ⟨f₁, rfl⟩)))
  obtain ⟨g, hg⟩ := (mem_range_lpToConvMeasureAlgebra_iff _).mpr ((mem_absContIdeal_iff _).mp hac)
  exact ⟨g, by rw [hg, add_mul, mul_add, mul_add, smul_mul_smul_comm, mul_one, smul_mul_assoc,
    one_mul, mul_smul_comm, mul_one]; abel⟩

/-- The unitized `L¹(ℝ)` Banach subalgebra `ℂ ⊕ L¹(ℝ)` inside `ConvMeasureAlgebra ℝ`. -/
def unitizedL1Subalgebra : Subalgebra ℂ (ConvMeasureAlgebra ℝ) where
  carrier :=
    {a | ∃ (c : ℂ) (f : Lp ℂ 1 (volume : Measure ℝ)), a = c • 1 + lpToConvMeasureAlgebra f}
  mul_mem' := by
    rintro a b ⟨c₁, f₁, rfl⟩ ⟨c₂, f₂, rfl⟩
    obtain ⟨g, hg⟩ := mul_smul_one_add_lp c₁ c₂ f₁ f₂; exact ⟨c₁ * c₂, g, hg⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨c₁, f₁, rfl⟩ ⟨c₂, f₂, rfl⟩
    exact ⟨c₁ + c₂, f₁ + f₂, by rw [add_smul, map_add]; abel⟩
  zero_mem' := ⟨0, 0, by simp⟩
  algebraMap_mem' c := ⟨c, 0, by rw [Algebra.algebraMap_eq_smul_one, map_zero, add_zero]⟩

/-- Membership characterization for `ConvMeasureAlgebra.unitizedL1Subalgebra`. -/
@[simp, grind =] theorem mem_unitizedL1Subalgebra_iff (a : ConvMeasureAlgebra ℝ) :
    a ∈ unitizedL1Subalgebra ↔
      ∃ (c : ℂ) (f : Lp ℂ 1 (volume : Measure ℝ)), a = c • 1 + lpToConvMeasureAlgebra f := Iff.rfl

/-- `unitizedL1Subalgebra` is closed in `ConvMeasureAlgebra ℝ` (hence a Banach algebra). -/
theorem isClosed_unitizedL1Subalgebra :
    IsClosed (unitizedL1Subalgebra : Set (ConvMeasureAlgebra ℝ)) := by
  let Φ : ℂ × Lp ℂ 1 (volume : Measure ℝ) → ConvMeasureAlgebra ℝ :=
    fun p ↦ p.1 • 1 + lpToConvMeasureAlgebra p.2
  have hrange : (unitizedL1Subalgebra : Set (ConvMeasureAlgebra ℝ)) = Set.range Φ := by
    ext a; simp only [SetLike.mem_coe, mem_unitizedL1Subalgebra_iff, Set.mem_range, Prod.exists,
      Φ, eq_comm]
  have hdist (p q : ℂ × Lp ℂ 1 (volume : Measure ℝ)) :
      dist (Φ p) (Φ q) = ‖p.1 - q.1‖ + ‖p.2 - q.2‖ := by
    rw [dist_eq_norm, show Φ p - Φ q = (p.1 - q.1) • 1 + lpToConvMeasureAlgebra (p.2 - q.2) by
      simp only [Φ, sub_smul, map_sub]; abel, norm_smul_one_add_lpToConvMeasureAlgebra]
  have hui : IsUniformInducing Φ := Metric.isUniformInducing_iff.mpr
    ⟨Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε / 2, half_pos hε, fun {p q} hpq ↦ by
      have hmax : max ‖p.1 - q.1‖ ‖p.2 - q.2‖ < ε / 2 := by
        rwa [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hpq
      rw [hdist]; linarith [le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖,
        le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖]⟩,
    fun ε hε ↦ ⟨ε, hε, fun {p q} hpq ↦ by
      rw [hdist] at hpq; rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_lt (by linarith [norm_nonneg (p.2 - q.2)])
        (by linarith [norm_nonneg (p.1 - q.1)])⟩⟩
  rw [hrange]; exact hui.isComplete_range.isClosed

private instance instCompleteSpaceUnitizedL1 : CompleteSpace unitizedL1Subalgebra :=
  isClosed_unitizedL1Subalgebra.completeSpace_coe

private instance instNormedCommRingUnitizedL1 : NormedCommRing unitizedL1Subalgebra :=
  { (inferInstance : NormedRing unitizedL1Subalgebra),
    (inferInstance : CommRing unitizedL1Subalgebra) with }

/-- Scalar component `c` of `a = c • 1 + lpToConvMeasureAlgebra f` in `unitizedL1Subalgebra`. -/
def unitizedL1Scalar (a : unitizedL1Subalgebra) : ℂ :=
  ((mem_unitizedL1Subalgebra_iff a.1).mp a.2).choose

/-- `L¹(ℝ)` density component `f` of `a = c • 1 + lpToConvMeasureAlgebra f`. -/
def unitizedL1Density (a : unitizedL1Subalgebra) : Lp ℂ 1 (volume : Measure ℝ) :=
  ((mem_unitizedL1Subalgebra_iff a.1).mp a.2).choose_spec.choose

/-- Canonical decomposition of `a : unitizedL1Subalgebra` into scalar and `L¹` parts. -/
theorem unitizedL1_decompose (a : unitizedL1Subalgebra) :
    (a : ConvMeasureAlgebra ℝ) =
      unitizedL1Scalar a • 1 + lpToConvMeasureAlgebra (unitizedL1Density a) :=
  ((mem_unitizedL1Subalgebra_iff a.1).mp a.2).choose_spec.choose_spec

/-- Uniqueness of the scalar and `L¹` components in `unitizedL1Subalgebra`. -/
theorem eq_unitizedL1Scalar_and_density {a : unitizedL1Subalgebra} {c : ℂ}
    {f : Lp ℂ 1 (volume : Measure ℝ)}
    (ha : (a : ConvMeasureAlgebra ℝ) = c • 1 + lpToConvMeasureAlgebra f) :
    unitizedL1Scalar a = c ∧ unitizedL1Density a = f := by
  have heq := @smul_one_add_lp_injective (unitizedL1Scalar a, unitizedL1Density a) (c, f)
    ((unitizedL1_decompose a).symm.trans ha)
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Norm identity `‖a‖ = ‖unitizedL1Scalar a‖ + ‖unitizedL1Density a‖`. -/
theorem norm_unitizedL1 (a : unitizedL1Subalgebra) :
    ‖a‖ = ‖unitizedL1Scalar a‖ + ‖unitizedL1Density a‖ := by
  change ‖(a : ConvMeasureAlgebra ℝ)‖ = _
  rw [unitizedL1_decompose a, norm_smul_one_add_lpToConvMeasureAlgebra]

/-- Canonical element `c • 1 + lpToConvMeasureAlgebra f` in `unitizedL1Subalgebra`. -/
def unitizedL1Mk (c : ℂ) (f : Lp ℂ 1 (volume : Measure ℝ)) : unitizedL1Subalgebra :=
  ⟨c • 1 + lpToConvMeasureAlgebra f, c, f, rfl⟩

/-- Coercion of `unitizedL1Mk c f` to `ConvMeasureAlgebra ℝ`. -/
@[simp] theorem coe_unitizedL1Mk (c : ℂ) (f : Lp ℂ 1 (volume : Measure ℝ)) :
    (unitizedL1Mk c f : ConvMeasureAlgebra ℝ) = c • 1 + lpToConvMeasureAlgebra f := by
  rw [unitizedL1Mk]

/-- Scalar part of `unitizedL1Mk c f`. -/
@[simp] theorem unitizedL1Scalar_mk (c : ℂ) (f : Lp ℂ 1 (volume : Measure ℝ)) :
    unitizedL1Scalar (unitizedL1Mk c f) = c :=
  (eq_unitizedL1Scalar_and_density (coe_unitizedL1Mk c f)).1

/-- `L¹` density part of `unitizedL1Mk c f`. -/
@[simp] theorem unitizedL1Density_mk (c : ℂ) (f : Lp ℂ 1 (volume : Measure ℝ)) :
    unitizedL1Density (unitizedL1Mk c f) = f :=
  (eq_unitizedL1Scalar_and_density (coe_unitizedL1Mk c f)).2

/-- `unitizedL1Mk 0 0 = 0`. -/
@[simp] theorem unitizedL1Mk_zero_zero : unitizedL1Mk 0 0 = 0 := by ext1; simp

/-- `unitizedL1Mk 1 0 = 1`. -/
@[simp] theorem unitizedL1Mk_one_zero : unitizedL1Mk 1 0 = 1 := by ext1; simp

/-- Scalar part of `1` in `unitizedL1Subalgebra`. -/
@[simp] theorem unitizedL1Scalar_one :
    unitizedL1Scalar 1 = 1 := by rw [← unitizedL1Mk_one_zero, unitizedL1Scalar_mk]

/-- Scalar part of `0` in `unitizedL1Subalgebra`. -/
@[simp] theorem unitizedL1Scalar_zero :
    unitizedL1Scalar 0 = 0 := by rw [← unitizedL1Mk_zero_zero, unitizedL1Scalar_mk]

/-- Additivity of `unitizedL1Scalar`. -/
@[simp] theorem unitizedL1Scalar_add (a b : unitizedL1Subalgebra) :
    unitizedL1Scalar (a + b) = unitizedL1Scalar a + unitizedL1Scalar b :=
  (eq_unitizedL1Scalar_and_density (c := unitizedL1Scalar a + unitizedL1Scalar b)
    (f := unitizedL1Density a + unitizedL1Density b) (by
    rw [Subalgebra.coe_add, unitizedL1_decompose a, unitizedL1_decompose b, add_smul, map_add]
    abel)).1

/-- Scalar compatibility of `unitizedL1Scalar`. -/
@[simp] theorem unitizedL1Scalar_smul (r : ℂ) (a : unitizedL1Subalgebra) :
    unitizedL1Scalar (r • a) = r * unitizedL1Scalar a :=
  (eq_unitizedL1Scalar_and_density (c := r * unitizedL1Scalar a)
    (f := r • unitizedL1Density a) (by
    rw [Subalgebra.coe_smul, unitizedL1_decompose a, smul_add, smul_smul, map_smul])).1

/-- Multiplicativity of `unitizedL1Scalar`. -/
@[simp] theorem unitizedL1Scalar_mul (a b : unitizedL1Subalgebra) :
    unitizedL1Scalar (a * b) = unitizedL1Scalar a * unitizedL1Scalar b := by
  obtain ⟨g, hg⟩ := mul_smul_one_add_lp (unitizedL1Scalar a) (unitizedL1Scalar b)
    (unitizedL1Density a) (unitizedL1Density b)
  exact (eq_unitizedL1Scalar_and_density (c := unitizedL1Scalar a * unitizedL1Scalar b)
    (f := g) (by rw [Subalgebra.coe_mul, unitizedL1_decompose a, unitizedL1_decompose b, hg])).1

private lemma fourierStieltjesReal_smul_one_add (c : ℂ) (f : Lp ℂ 1 (volume : Measure ℝ))
    (t : ℝ) :
    fourierStieltjesReal (c • (1 : ConvMeasureAlgebra ℝ) + lpToConvMeasureAlgebra f).toMeasure t =
      c + fourierStieltjesReal (lpToConvMeasureAlgebra f).toMeasure t := by
  rw [toMeasure_add, fourierStieltjesReal_add, toMeasure_smul_one, fourierStieltjesReal_dirac]
  simp

private lemma tendsto_fourierStieltjesReal_unitizedL1 (a : unitizedL1Subalgebra) :
    Tendsto (fun t : ℝ ↦ fourierStieltjesReal (a : ConvMeasureAlgebra ℝ).toMeasure t)
      (coclosedCompact ℝ) (𝓝 (unitizedL1Scalar a)) := by
  rw [coclosedCompact_eq_cocompact,
    show (fun t : ℝ ↦ fourierStieltjesReal (a : ConvMeasureAlgebra ℝ).toMeasure t) = fun t ↦
        unitizedL1Scalar a + fourierStieltjesReal
          (volume.withDensityᵥ (unitizedL1Density a : ℝ → ℂ)) t from funext fun t ↦ by
      conv_lhs => rw [unitizedL1_decompose a]
      rw [fourierStieltjesReal_smul_one_add, lpToConvMeasureAlgebra_apply,
        toMeasure_ofIntegrable]]
  simpa using (tendsto_const_nhds (x := unitizedL1Scalar a)).add
    (tendsto_fourierStieltjesReal_withDensityᵥ_cocompact (unitizedL1Density a))

private lemma onePoint_ext_rec {f g : C(OnePoint ℝ, ℂ)}
    (hinf : f OnePoint.infty = g OnePoint.infty)
    (hcoe : ∀ t : ℝ, f (t : OnePoint ℝ) = g (t : OnePoint ℝ)) : f = g := by
  ext p; induction p using OnePoint.rec with | infty => exact hinf | coe t => exact hcoe t

/-- Extended Fourier–Stieltjes transform on `OnePoint ℝ`, taking `unitizedL1Scalar a` at `∞`. -/
def unitizedL1FourierOnePoint : unitizedL1Subalgebra →ₐ[ℂ] C(OnePoint ℝ, ℂ) where
  toFun a := OnePoint.continuousMapMk
    ⟨fun t : ℝ ↦ fourierStieltjesReal (a : ConvMeasureAlgebra ℝ).toMeasure t,
      continuous_fourierStieltjesReal _⟩
    (unitizedL1Scalar a) (tendsto_fourierStieltjesReal_unitizedL1 a)
  map_one' := onePoint_ext_rec unitizedL1Scalar_one fun t ↦ by
    change fourierStieltjesReal (1 : ConvMeasureAlgebra ℝ).toMeasure t = 1
    rw [toMeasure_one, fourierStieltjesReal_dirac]; simp
  map_mul' a b := onePoint_ext_rec (unitizedL1Scalar_mul a b) fun t ↦ by
    change fourierStieltjesReal (a * b : unitizedL1Subalgebra).1.toMeasure t =
      fourierStieltjesReal a.1.toMeasure t * fourierStieltjesReal b.1.toMeasure t
    rw [Subalgebra.coe_mul, toMeasure_mul, fourierStieltjesReal_conv]
  map_zero' := onePoint_ext_rec unitizedL1Scalar_zero fun t ↦ by
    change fourierStieltjesReal (0 : ConvMeasureAlgebra ℝ).toMeasure t = 0
    rw [toMeasure_zero, fourierStieltjesReal_zero]
  map_add' a b := onePoint_ext_rec (unitizedL1Scalar_add a b) fun t ↦ by
    change fourierStieltjesReal (a + b : unitizedL1Subalgebra).1.toMeasure t =
      fourierStieltjesReal a.1.toMeasure t + fourierStieltjesReal b.1.toMeasure t
    rw [Subalgebra.coe_add, toMeasure_add, fourierStieltjesReal_add]
  commutes' c := onePoint_ext_rec
    (eq_unitizedL1Scalar_and_density (c := c) (f := 0) (by
      rw [Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one, map_zero, add_zero])).1
    fun t ↦ by
      change fourierStieltjesReal
        (algebraMap ℂ unitizedL1Subalgebra c : ConvMeasureAlgebra ℝ).toMeasure t = c
      rw [Subalgebra.coe_algebraMap, algebraMap_eq_dirac, toMeasure_dirac,
        fourierStieltjesReal_dirac]; simp

/-- Evaluation of `unitizedL1FourierOnePoint a` at a finite frequency `t : ℝ`. -/
@[simp] theorem unitizedL1FourierOnePoint_coe (a : unitizedL1Subalgebra) (t : ℝ) :
    unitizedL1FourierOnePoint a (t : OnePoint ℝ) =
      fourierStieltjesReal (a : ConvMeasureAlgebra ℝ).toMeasure t := by
  rw [unitizedL1FourierOnePoint]; rfl

/-- Evaluation of `unitizedL1FourierOnePoint a` at `OnePoint.infty`. -/
@[simp] theorem unitizedL1FourierOnePoint_infty (a : unitizedL1Subalgebra) :
    unitizedL1FourierOnePoint a OnePoint.infty = unitizedL1Scalar a := by
  rw [unitizedL1FourierOnePoint]; rfl

/-- Uniform norm contractivity `‖unitizedL1FourierOnePoint a‖ ≤ ‖a‖`. -/
theorem norm_unitizedL1FourierOnePoint_le (a : unitizedL1Subalgebra) :
    ‖unitizedL1FourierOnePoint a‖ ≤ ‖a‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg a)]
  intro p; induction p using OnePoint.rec with
  | infty => rw [unitizedL1FourierOnePoint_infty, norm_unitizedL1]
             linarith [norm_nonneg (unitizedL1Density a)]
  | coe t => rw [unitizedL1FourierOnePoint_coe]; exact norm_fourierStieltjesReal_le _ t

/-- Continuity of `unitizedL1FourierOnePoint`. -/
theorem continuous_unitizedL1FourierOnePoint :
    Continuous (unitizedL1FourierOnePoint : unitizedL1Subalgebra → C(OnePoint ℝ, ℂ)) :=
  AddMonoidHomClass.continuous_of_bound unitizedL1FourierOnePoint 1
    fun a ↦ (norm_unitizedL1FourierOnePoint_le a).trans_eq (one_mul _).symm

private def evalAlgHom (p : OnePoint ℝ) : unitizedL1Subalgebra →ₐ[ℂ] ℂ where
  toFun a := unitizedL1FourierOnePoint a p
  map_one' := by simp
  map_mul' x y := by simp
  map_zero' := by simp
  map_add' x y := by simp
  commutes' c := by rw [AlgHom.commutes]; rfl

private lemma unitizedL1FourierOnePoint_exp (a : unitizedL1Subalgebra) (p : OnePoint ℝ) :
    unitizedL1FourierOnePoint (NormedSpace.exp a) p =
      Complex.exp (unitizedL1FourierOnePoint a p) := by
  let +nondep : NormedAlgebra ℚ unitizedL1Subalgebra := .restrictScalars ℚ ℂ unitizedL1Subalgebra
  have hev := NormedSpace.map_exp (evalAlgHom p)
    ((continuous_eval_const p).comp continuous_unitizedL1FourierOnePoint) a
  rwa [← Complex.exp_eq_exp_ℂ] at hev

private lemma dirac_one_mul_lpToConvMeasureAlgebra (x : ℝ) (f : Lp ℂ 1 (volume : Measure ℝ)) :
    dirac x 1 * lpToConvMeasureAlgebra f =
      lpToConvMeasureAlgebra ((volume : Measure ℝ).translateLp 1 (-x) f) := by
  refine eq_of_fourierStieltjesAlgHom_eq fun t ↦ ?_
  have hrhs : ∫ y : ℝ, ((volume : Measure ℝ).translateLp 1 (-x) f) y *
        Complex.exp ((t * y : ℝ) * Complex.I) =
      ∫ y : ℝ, f (y - x) * Complex.exp ((t * y : ℝ) * Complex.I) := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) (-x) f] with y hy
    rw [hy, Function.comp_apply, ← sub_eq_add_neg]
  rw [fourierStieltjesAlgHom_apply, toMeasure_mul, fourierStieltjesReal_conv, toMeasure_dirac,
    fourierStieltjesReal_dirac, one_mul, lpToConvMeasureAlgebra_apply,
    fourierStieltjesReal_ofIntegrable (L1.integrable_coeFn f), fourierStieltjesAlgHom_apply,
    lpToConvMeasureAlgebra_apply, fourierStieltjesReal_ofIntegrable
      (L1.integrable_coeFn ((volume : Measure ℝ).translateLp 1 (-x) f)), hrhs]
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun z : ℝ ↦ f z * Complex.exp ((t * (z + x) : ℝ) * Complex.I)) x
  rw [show (fun z : ℝ ↦ f (z - x) * Complex.exp ((t * ((z - x) + x) : ℝ) * Complex.I)) =
      fun z ↦ f (z - x) * Complex.exp ((t * z : ℝ) * Complex.I) from
        funext fun z ↦ by simp only [sub_add_cancel],
    show (fun z : ℝ ↦ f z * Complex.exp ((t * (z + x) : ℝ) * Complex.I)) =
      fun z ↦ Complex.exp ((t * x : ℝ) * Complex.I) *
        (f z * Complex.exp ((t * z : ℝ) * Complex.I)) from funext fun z ↦ by
      rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring,
    integral_const_mul] at hshift
  exact hshift.symm

private lemma unitizedL1_algHom_norm_le (φ : unitizedL1Subalgebra →ₐ[ℂ] ℂ)
    (a : unitizedL1Subalgebra) : ‖φ a‖ ≤ ‖a‖ := by
  simpa [Metric.mem_closedBall] using
    spectrum.subset_closedBall_norm a (AlgHom.apply_mem_spectrum φ a)

private lemma continuous_character_eq_exp_mul_I {χ : ℝ → ℂ} (hcont : Continuous χ)
    (h0 : χ 0 = 1) (hmul : ∀ x y : ℝ, χ (x + y) = χ x * χ y) (hnorm : ∀ x : ℝ, ‖χ x‖ = 1) :
    ∃ ξ : ℝ, ∀ x : ℝ, χ x = Complex.exp ((ξ * x : ℝ) * Complex.I) := by
  have hne (x : ℝ) : χ x ≠ 0 := fun hx ↦ by have := hnorm x; simp [hx] at this
  let L := PaperLib.Complex.continuousLog χ
  have hLcont : Continuous L := PaperLib.Complex.continuous_continuousLog hcont hne
  have hL0 : L 0 = 0 := PaperLib.Complex.continuousLog_zero_of_eq_one h0
  have hLexp (x : ℝ) : Complex.exp (L x) = χ x := PaperLib.Complex.exp_continuousLog hcont hne x
  have hLadd (x y : ℝ) : L (x + y) = L x + L y := by
    obtain ⟨k, hk⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq (u := fun s ↦ L s + L y)
      (v := fun s ↦ L (s + y)) (hLcont.add continuous_const)
      (hLcont.comp (continuous_id.add continuous_const))
      (fun s ↦ by simp only [Complex.exp_add, hLexp, hmul])
    have hk0 : k = 0 := by
      have hz := hk 0; rw [zero_add, hL0, zero_add] at hz
      rcases mul_eq_zero.mp (by linear_combination -hz : (k : ℂ) * (2 * Real.pi * Complex.I) = 0)
        with h1 | h2
      · exact_mod_cast h1
      · exact False.elim ((by simp [Real.pi_ne_zero] : (2 * Real.pi * Complex.I : ℂ) ≠ 0) h2)
    have hxt := hk x; rw [hk0, Int.cast_zero, zero_mul, add_zero] at hxt; exact hxt
  let fReal : ℝ →L[ℝ] ℂ :=
    ({ toFun := L, map_zero' := hL0, map_add' := hLadd } : ℝ →+ ℂ).toRealLinearMap hLcont
  have hLx (x : ℝ) : L x = (x : ℂ) * L 1 := by
    have hx := map_smul fReal x (1 : ℝ); change L (x • 1) = x • L 1 at hx
    rwa [smul_eq_mul, mul_one, Complex.real_smul] at hx
  have hre : (L 1).re = 0 := by
    have h1 := hnorm 1; rwa [← hLexp 1, Complex.norm_exp, Real.exp_eq_one_iff] at h1
  let ξ : ℝ := (L 1).im
  have hL1 : L 1 = (ξ : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp [ξ])
  refine ⟨ξ, fun x ↦ ?_⟩; rw [← hLexp x, hLx x, hL1]; congr 1; push_cast; ring

/-- **Gelfand character classification**: every `φ : unitizedL1Subalgebra →ₐ[ℂ] ℂ` either
vanishes on `L¹(ℝ)` or evaluates `fourierStieltjesReal` at a unique `ξ : ℝ`. -/
theorem unitizedL1_algHom_classification (φ : unitizedL1Subalgebra →ₐ[ℂ] ℂ) :
    (∀ (c : ℂ) (f : Lp ℂ 1 (volume : Measure ℝ)), φ (unitizedL1Mk c f) = c) ∨
      ∃! ξ : ℝ, ∀ (c : ℂ) (f : Lp ℂ 1 (volume : Measure ℝ)),
        φ (unitizedL1Mk c f) =
          c + fourierStieltjesReal (lpToConvMeasureAlgebra f).toMeasure ξ := by
  let ι : Lp ℂ 1 (volume : Measure ℝ) → unitizedL1Subalgebra := fun f ↦ unitizedL1Mk 0 f
  have hι_coe (f : Lp ℂ 1 (volume : Measure ℝ)) : (ι f : ConvMeasureAlgebra ℝ) =
      lpToConvMeasureAlgebra f := by dsimp only [ι]; rw [coe_unitizedL1Mk, zero_smul, zero_add]
  have hsplit (c : ℂ) (f : Lp ℂ 1 (volume : Measure ℝ)) :
      unitizedL1Mk c f = algebraMap ℂ unitizedL1Subalgebra c + ι f := by
    ext1; rw [Subalgebra.coe_add, Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one,
      coe_unitizedL1Mk, hι_coe]
  by_cases hvan : ∀ f : Lp ℂ 1 (volume : Measure ℝ), φ (ι f) = 0
  · exact Or.inl fun c f ↦ by
      rw [hsplit, map_add, AlgHom.commutes, Algebra.algebraMap_self_apply, hvan f, add_zero]
  · push Not at hvan; obtain ⟨f₀, hf₀⟩ := hvan; refine Or.inr ?_
    let τ : ℝ → Lp ℂ 1 (volume : Measure ℝ) → unitizedL1Subalgebra :=
      fun x f ↦ ι ((volume : Measure ℝ).translateLp 1 (-x) f)
    have hτ_coe (x : ℝ) (f : Lp ℂ 1 (volume : Measure ℝ)) :
        (τ x f : ConvMeasureAlgebra ℝ) = dirac x 1 * lpToConvMeasureAlgebra f := by
      dsimp only [τ]; rw [hι_coe, dirac_one_mul_lpToConvMeasureAlgebra]
    let ιCLM := lpToConvMeasureAlgebra.mkContinuous 1
      fun g ↦ (norm_lpToConvMeasureAlgebra g).le.trans_eq (one_mul _).symm
    let φCLM := φ.toLinearMap.mkContinuous 1
      fun a ↦ (unitizedL1_algHom_norm_le φ a).trans_eq (one_mul _).symm
    have hτ_cont (f : Lp ℂ 1 (volume : Measure ℝ)) : Continuous (fun x : ℝ ↦ τ x f) :=
      continuous_induced_rng.mpr (continuous_const.add (ιCLM.continuous.comp
        ((Measure.continuous_translateLp (mu := (volume : Measure ℝ))
          (p := 1) (F := ℂ) (by norm_num) f).comp continuous_neg)))
    let χ : ℝ → ℂ := fun x ↦ φ (τ x f₀) / φ (ι f₀)
    have hχ_mul (x y : ℝ) : χ (x + y) = χ x * χ y := by
      have hid : τ (x + y) f₀ * ι f₀ = τ x f₀ * τ y f₀ := by
        have hd : dirac (x + y) (1 : ℂ) = dirac x 1 * dirac y 1 := by
          rw [dirac_mul_dirac, mul_one]
        ext1; rw [Subalgebra.coe_mul, Subalgebra.coe_mul, hτ_coe, hτ_coe, hτ_coe, hι_coe, hd]
        ring
      have hφ := congrArg φ hid; simp only [map_mul] at hφ; dsimp only [χ]
      rw [div_mul_div_comm, ← hφ, mul_div_mul_right _ _ hf₀]
    have hτ_norm (x : ℝ) : ‖τ x f₀‖ = ‖f₀‖ := by
      change ‖((τ x f₀ : unitizedL1Subalgebra) : ConvMeasureAlgebra ℝ)‖ = _
      dsimp only [τ]; rw [hι_coe, norm_lpToConvMeasureAlgebra, LinearIsometryEquiv.norm_map]
    have hχ_norm (x : ℝ) : ‖χ x‖ = 1 := by
      have hpow (n : ℕ) (z : ℝ) : χ (n • z) = χ z ^ n := by
        induction n with | zero => simp [χ, τ, div_self hf₀] | succ k ih =>
          rw [succ_nsmul, hχ_mul, ih, pow_succ]
      have hle (z : ℝ) : ‖χ z‖ ≤ 1 := by
        by_contra hgt; rw [not_le] at hgt
        obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop
          (‖f₀‖ / ‖φ (ι f₀)‖)).exists
        refine hn.not_ge ?_; rw [← norm_pow, ← hpow n z]; dsimp only [χ]; rw [norm_div]
        exact div_le_div_of_nonneg_right
          ((unitizedL1_algHom_norm_le φ _).trans_eq (hτ_norm (n • z))) (norm_nonneg _)
      have hprod : ‖χ (-x)‖ * ‖χ x‖ = 1 := by
        rw [← norm_mul, ← hχ_mul, neg_add_cancel]; simp [χ, τ, div_self hf₀]
      nlinarith [hle x, hle (-x), norm_nonneg (χ x), norm_nonneg (χ (-x))]
    have hχ_cont : Continuous χ := (φCLM.continuous.comp (hτ_cont f₀)).div_const _
    have hχ0 : χ 0 = 1 := by simp [χ, τ, div_self hf₀]
    obtain ⟨ξ, hξ⟩ := continuous_character_eq_exp_mul_I hχ_cont hχ0 hχ_mul hχ_norm
    have hval (g : Lp ℂ 1 (volume : Measure ℝ)) :
        φ (ι g) = fourierStieltjesReal (lpToConvMeasureAlgebra g).toMeasure ξ := by
      let F : ℝ → unitizedL1Subalgebra := fun x ↦ (g x) • τ x f₀
      have hF_int : Integrable F volume := ((L1.integrable_coeFn g).norm.const_mul ‖f₀‖).mono'
        ((Lp.aestronglyMeasurable g).smul (hτ_cont f₀).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [norm_smul, hτ_norm x, mul_comm])
      have hconv : ∫ x : ℝ, F x = ι g * ι f₀ := by
        rw [← Subtype.coe_inj]
        let V := (unitizedL1Subalgebra.val.toLinearMap).mkContinuous 1
          fun a ↦ by rw [one_mul]; exact le_rfl
        rw [show ((∫ x : ℝ, F x : unitizedL1Subalgebra) : ConvMeasureAlgebra ℝ) =
            ∫ x : ℝ, V (F x) from (V.integral_comp_comm hF_int).symm, Subalgebra.coe_mul]
        refine eq_of_fourierStieltjesAlgHom_eq fun t ↦ ?_
        let L := (fourierStieltjesAlgHom t).toLinearMap.mkContinuous 1
          fun b ↦ (norm_fourierStieltjesAlgHom_le t b).trans_eq (one_mul _).symm
        change L (∫ x : ℝ, V (F x)) =
          fourierStieltjesAlgHom t ((ι g : ConvMeasureAlgebra ℝ) * (ι f₀ : ConvMeasureAlgebra ℝ))
        rw [← L.integral_comp_comm (V.integrable_comp hF_int), map_mul]
        simp_rw [show ∀ x : ℝ, L (V (F x)) = (g x * Complex.exp ((t * x : ℝ) * Complex.I)) *
            fourierStieltjesAlgHom t (ι f₀ : ConvMeasureAlgebra ℝ) from fun x ↦ by
          change fourierStieltjesAlgHom t ((g x • τ x f₀ : unitizedL1Subalgebra) : _) = _
          rw [Subalgebra.coe_smul, map_smul, hτ_coe, map_mul, fourierStieltjesAlgHom_apply,
            toMeasure_dirac, fourierStieltjesReal_dirac, one_mul, smul_eq_mul, mul_assoc, hι_coe],
          integral_mul_const]
        congr 1; rw [hι_coe, fourierStieltjesAlgHom_apply, lpToConvMeasureAlgebra_apply,
          fourierStieltjesReal_ofIntegrable (L1.integrable_coeFn g)]
      have hφ_int : φ (ι g) * φ (ι f₀) =
          (∫ x : ℝ, g x * Complex.exp ((ξ * x : ℝ) * Complex.I)) * φ (ι f₀) := by
        rw [← map_mul, ← hconv]; change φCLM (∫ x : ℝ, F x) = _
        rw [← φCLM.integral_comp_comm hF_int, ← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        change φ (g x • τ x f₀) = _; rw [map_smul, smul_eq_mul,
          show φ (τ x f₀) = χ x * φ (ι f₀) from (div_mul_cancel₀ _ hf₀).symm, hξ x, ← mul_assoc]
      rw [mul_right_cancel₀ hf₀ hφ_int, lpToConvMeasureAlgebra_apply,
        fourierStieltjesReal_ofIntegrable (L1.integrable_coeFn g)]
    refine ⟨ξ, fun c f ↦ by rw [hsplit, map_add, AlgHom.commutes,
        Algebra.algebraMap_self_apply, hval f], fun η hη ↦ ?_⟩
    have hid := (hη 0 (integrable_kreinRightKernel.toL1 kreinRightKernel)).symm.trans
      (by simpa [zero_add] using hval (integrable_kreinRightKernel.toL1 kreinRightKernel))
    rw [zero_add, fourierStieltjesReal_lp_kreinRightKernel,
      fourierStieltjesReal_lp_kreinRightKernel, inv_inj] at hid
    rcases mul_eq_zero.mp (by linear_combination -hid : ((η : ℂ) - ξ) * Complex.I = 0) with
      h1 | h2
    · exact Complex.ofReal_injective (sub_eq_zero.mp h1)
    · exact False.elim (Complex.I_ne_zero h2)

/-- **One-point compactification Gelfand classification**: every character in
`WeakDual.characterSpace ℂ unitizedL1Subalgebra` is evaluation at a unique `p : OnePoint ℝ`. -/
theorem existsUnique_onePoint_characterSpace_unitizedL1
    (φ : WeakDual.characterSpace ℂ unitizedL1Subalgebra) :
    ∃! p : OnePoint ℝ, ∀ a : unitizedL1Subalgebra, φ a = unitizedL1FourierOnePoint a p := by
  let ψ : unitizedL1Subalgebra →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.equivAlgHom φ
  let a₀ := unitizedL1Mk 0 (integrable_kreinRightKernel.toL1 kreinRightKernel)
  have ha₀_val (t : ℝ) : unitizedL1FourierOnePoint a₀ (t : OnePoint ℝ) =
      (1 - (t : ℂ) * Complex.I)⁻¹ := by
    rw [unitizedL1FourierOnePoint_coe, coe_unitizedL1Mk, fourierStieltjesReal_smul_one_add,
      zero_add, fourierStieltjesReal_lp_kreinRightKernel]
  rcases unitizedL1_algHom_classification ψ with hinf | ⟨ξ, hξ, hξ_uniq⟩
  · refine ⟨OnePoint.infty, fun a ↦ ?_, fun q hq ↦ ?_⟩
    · rw [show φ a = ψ a from rfl, unitizedL1FourierOnePoint_infty,
        show a = unitizedL1Mk (unitizedL1Scalar a) (unitizedL1Density a) from
          Subtype.ext (unitizedL1_decompose a), hinf, unitizedL1Scalar_mk]
    · induction q using OnePoint.rec with | infty => rfl | coe t =>
        exfalso; have ht := hq a₀; rw [show φ a₀ = 0 from hinf _ _, ha₀_val t] at ht
        exact inv_ne_zero (one_sub_mul_I_ne_zero t) ht.symm
  · refine ⟨(ξ : OnePoint ℝ), fun a ↦ ?_, fun q hq ↦ ?_⟩
    · rw [show φ a = ψ a from rfl, unitizedL1FourierOnePoint_coe]
      conv_lhs => rw [show a = unitizedL1Mk (unitizedL1Scalar a) (unitizedL1Density a) from
        Subtype.ext (unitizedL1_decompose a), hξ]
      rw [unitizedL1_decompose a, fourierStieltjesReal_smul_one_add]
    · induction q using OnePoint.rec with
      | infty =>
        exfalso; have hinf : φ a₀ = 0 := by simp [hq a₀, a₀]
        have hval := hξ 0 (integrable_kreinRightKernel.toL1 kreinRightKernel)
        rw [show ψ a₀ = φ a₀ from rfl, hinf, zero_add, fourierStieltjesReal_lp_kreinRightKernel]
          at hval; exact inv_ne_zero (one_sub_mul_I_ne_zero ξ) hval.symm
      | coe t =>
        congr 1; refine hξ_uniq t fun c f ↦ ?_
        have ht := hq (unitizedL1Mk c f)
        rwa [show φ _ = ψ _ from rfl, unitizedL1FourierOnePoint_coe, coe_unitizedL1Mk,
          fourierStieltjesReal_smul_one_add] at ht

private lemma fourier_kreinNeg_eval (t : ℝ) :
    fourierStieltjesReal
      (unitizedL1Mk (-1) ((2 : ℂ) • integrable_kreinLeftKernel.toL1 kreinLeftKernel) :
        ConvMeasureAlgebra ℝ).toMeasure t =
      (1 - (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I) := by
  rw [coe_unitizedL1Mk, fourierStieltjesReal_smul_one_add, map_smul, toMeasure_smul,
    fourierStieltjesReal_smul, fourierStieltjesReal_lp_kreinLeftKernel]
  have h1 := one_add_mul_I_ne_zero t; field_simp; ring

private lemma fourier_kreinPos_eval (t : ℝ) :
    fourierStieltjesReal
      (unitizedL1Mk (-1) ((2 : ℂ) • integrable_kreinRightKernel.toL1 kreinRightKernel) :
        ConvMeasureAlgebra ℝ).toMeasure t =
      (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I) := by
  rw [coe_unitizedL1Mk, fourierStieltjesReal_smul_one_add, map_smul, toMeasure_smul,
    fourierStieltjesReal_smul, fourierStieltjesReal_lp_kreinRightKernel]
  have h2 := one_sub_mul_I_ne_zero t; field_simp; ring

private lemma kreinNeg_mul_kreinPos :
    unitizedL1Mk (-1) ((2 : ℂ) • integrable_kreinLeftKernel.toL1 kreinLeftKernel) *
      unitizedL1Mk (-1) ((2 : ℂ) • integrable_kreinRightKernel.toL1 kreinRightKernel) = 1 := by
  ext1; rw [Subalgebra.coe_mul, Subalgebra.coe_one]
  refine eq_of_fourierStieltjesAlgHom_eq fun t ↦ ?_
  rw [fourierStieltjesAlgHom_apply, toMeasure_mul, fourierStieltjesReal_conv,
    fourier_kreinNeg_eval, fourier_kreinPos_eval, fourierStieltjesAlgHom_apply, toMeasure_one,
    fourierStieltjesReal_dirac]
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  have h1 := one_add_mul_I_ne_zero t; have h2 := one_sub_mul_I_ne_zero t; field_simp

/-- Shift unit `e_neg = -1 + 2 • lp(kreinLeftKernel)` with Fourier `(1 - i t)/(1 + i t)`. -/
def kreinNegShiftUnit : unitizedL1Subalgebraˣ where
  val := unitizedL1Mk (-1) ((2 : ℂ) • integrable_kreinLeftKernel.toL1 kreinLeftKernel)
  inv := unitizedL1Mk (-1) ((2 : ℂ) • integrable_kreinRightKernel.toL1 kreinRightKernel)
  val_inv := kreinNeg_mul_kreinPos
  inv_val := (mul_comm _ _).trans kreinNeg_mul_kreinPos

/-- Finite-frequency value of `kreinNegShiftUnit`. -/
theorem unitizedL1FourierOnePoint_kreinNegShiftUnit_coe (t : ℝ) :
    unitizedL1FourierOnePoint (kreinNegShiftUnit : unitizedL1Subalgebra) (t : OnePoint ℝ) =
      (1 - (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I) :=
  (unitizedL1FourierOnePoint_coe _ t).trans (fourier_kreinNeg_eval t)

/-- Value of `kreinNegShiftUnit` at `OnePoint.infty`. -/
theorem unitizedL1FourierOnePoint_kreinNegShiftUnit_infty :
    unitizedL1FourierOnePoint (kreinNegShiftUnit : unitizedL1Subalgebra) OnePoint.infty = -1 :=
  (unitizedL1FourierOnePoint_infty _).trans (unitizedL1Scalar_mk _ _)

/-- Finite-frequency value of `kreinNegShiftUnit⁻¹`. -/
theorem unitizedL1FourierOnePoint_kreinNegShiftUnit_inv_coe (t : ℝ) :
    unitizedL1FourierOnePoint ((kreinNegShiftUnit⁻¹ : unitizedL1Subalgebraˣ) :
      unitizedL1Subalgebra) (t : OnePoint ℝ) =
      (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I) :=
  (unitizedL1FourierOnePoint_coe _ t).trans (fourier_kreinPos_eval t)

private lemma eval_kreinNegShiftUnit_zpow (p : OnePoint ℝ) (m : ℤ) :
    unitizedL1FourierOnePoint ((kreinNegShiftUnit ^ m : unitizedL1Subalgebraˣ) :
      unitizedL1Subalgebra) p =
      (unitizedL1FourierOnePoint (kreinNegShiftUnit : unitizedL1Subalgebra) p) ^ m := by
  have hz := congrArg Units.val (map_zpow
    (Units.map (evalAlgHom p : unitizedL1Subalgebra →* ℂ)) kreinNegShiftUnit m)
  rwa [Units.val_zpow_eq_zpow_val, Units.coe_map, Units.coe_map] at hz

/-- Finite-frequency value of `kreinNegShiftUnit ^ m` for `m : ℤ`. -/
theorem unitizedL1FourierOnePoint_kreinNegShiftUnit_zpow_coe (m : ℤ) (t : ℝ) :
    unitizedL1FourierOnePoint ((kreinNegShiftUnit ^ m : unitizedL1Subalgebraˣ) :
      unitizedL1Subalgebra) (t : OnePoint ℝ) =
      ((1 - (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I)) ^ m := by
  rw [eval_kreinNegShiftUnit_zpow, unitizedL1FourierOnePoint_kreinNegShiftUnit_coe]

/-- Value of `kreinNegShiftUnit ^ m` at `OnePoint.infty` for `m : ℤ`. -/
theorem unitizedL1FourierOnePoint_kreinNegShiftUnit_zpow_infty (m : ℤ) :
    unitizedL1FourierOnePoint ((kreinNegShiftUnit ^ m : unitizedL1Subalgebraˣ) :
      unitizedL1Subalgebra) OnePoint.infty = (-1 : ℂ) ^ m := by
  rw [eval_kreinNegShiftUnit_zpow, unitizedL1FourierOnePoint_kreinNegShiftUnit_infty]

end ConvMeasureAlgebra

/-! ### 2. Asymptotic winding index stabilization and integrality -/

section WindingIndex

private lemma continuousLog_eq_add_int_on_preconnected {h : ℝ → ℂ} {c : ℂ}
    (hc : Continuous h) (hne : ∀ t : ℝ, h t ≠ 0) (hc0 : c ≠ 0)
    {S : Set ℝ} (hS : IsPreconnected S) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    (hball : ∀ t ∈ S, ‖h t / c - 1‖ < 1) :
    ∃ k : ℤ, ∀ t ∈ S, PaperLib.Complex.continuousLog h t =
      Complex.log (h t / c) + Complex.log c + (k : ℂ) * (2 * Real.pi * Complex.I) := by
  have hslit (t : ℝ) (ht : t ∈ S) : h t / c ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have hlt := (abs_lt.mp ((Complex.abs_re_le_norm (h t / c - 1)).trans_lt (hball t ht))).1
    simp only [Complex.sub_re, Complex.one_re] at hlt; linarith
  let g : ℝ → ℂ := fun t ↦ Complex.log (h t / c) + Complex.log c
  have hg_cont : ContinuousOn g S :=
    ((hc.continuousOn.div_const c).clog hslit).add continuousOn_const
  have hdiff_exp (t : ℝ) (ht : t ∈ S) :
      Complex.exp (PaperLib.Complex.continuousLog h t - g t) = 1 := by
    rw [Complex.exp_sub, PaperLib.Complex.exp_continuousLog hc hne t]
    simp only [g, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit t ht)),
      Complex.exp_log hc0, div_mul_cancel₀ _ hc0, div_self (hne t)]
  have hconst (t : ℝ) (ht : t ∈ S) :
      PaperLib.Complex.continuousLog h t - g t = PaperLib.Complex.continuousLog h t₀ - g t₀ :=
    TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one
      (hS.image _ ((PaperLib.Complex.continuous_continuousLog hc hne).continuousOn.sub hg_cont))
      (by rintro w ⟨s, hs, rfl⟩; exact hdiff_exp s hs)
      (Set.mem_image_of_mem _ ht) (Set.mem_image_of_mem _ ht₀)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hdiff_exp t₀ ht₀)
  exact ⟨k, fun t ht ↦ by have := hconst t ht; linear_combination this + hk⟩

private lemma continuousLog_tendsto_of_cocompact {h : ℝ → ℂ} {c : ℂ}
    (hc : Continuous h) (hne : ∀ t : ℝ, h t ≠ 0) (hc0 : c ≠ 0)
    (htend : Tendsto h (cocompact ℝ) (𝓝 c)) :
    ∃ k : ℤ × ℤ,
      Tendsto (PaperLib.Complex.continuousLog h) atTop
        (𝓝 (Complex.log c + (k.1 : ℂ) * (2 * Real.pi * Complex.I))) ∧
      Tendsto (PaperLib.Complex.continuousLog h) atBot
        (𝓝 (Complex.log c + (k.2 : ℂ) * (2 * Real.pi * Complex.I))) := by
  have hsup : Tendsto h atBot (𝓝 c) ∧ Tendsto h atTop (𝓝 c) := by
    rwa [cocompact_eq_atBot_atTop, tendsto_sup] at htend
  have hball {l : Filter ℝ} (hl : Tendsto h l (𝓝 c)) : ∀ᶠ t in l, ‖h t / c - 1‖ < 1 := by
    have ht : Tendsto (fun t ↦ h t / c - 1) l (𝓝 0) := by
      simpa [div_self hc0] using (hl.div_const c).sub_const 1
    simpa [dist_zero_right] using ht.eventually (Metric.ball_mem_nhds 0 zero_lt_one)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hball hsup.2)
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.mp (hball hsup.1)
  obtain ⟨k₁, hk₁⟩ := continuousLog_eq_add_int_on_preconnected hc hne hc0 isPreconnected_Ici
    Set.self_mem_Ici hT₁
  obtain ⟨k₂, hk₂⟩ := continuousLog_eq_add_int_on_preconnected hc hne hc0 isPreconnected_Iic
    Set.self_mem_Iic hT₂
  have hlog_lim {l : Filter ℝ} (hl : Tendsto h l (𝓝 c)) :
      Tendsto (fun t : ℝ ↦ Complex.log (h t / c) + Complex.log c) l (𝓝 (Complex.log c)) := by
    have h1 := Filter.Tendsto.clog (by simpa [div_self hc0] using hl.div_const c)
      (by simp [Complex.mem_slitPlane_iff])
    simpa [Complex.log_one] using h1.add tendsto_const_nhds
  exact ⟨(k₁, k₂),
    ((hlog_lim hsup.2).add tendsto_const_nhds).congr'
      (eventually_atTop.mpr ⟨T₁, fun t ht ↦ (hk₁ t ht).symm⟩),
    ((hlog_lim hsup.1).add tendsto_const_nhds).congr'
      (eventually_atBot.mpr ⟨T₂, fun t ht ↦ (hk₂ t ht).symm⟩)⟩

private lemma add_int_two_pi_I_im (z : ℂ) (a : ℤ) :
    (z + (a : ℂ) * (2 * Real.pi * Complex.I)).im = z.im + 2 * Real.pi * a := by
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.I_re, Complex.I_im]; ring

private lemma continuousLog_im_tendsto {h : ℝ → ℂ} {c : ℂ} {l : Filter ℝ} {k : ℤ}
    (hl : Tendsto (PaperLib.Complex.continuousLog h) l
      (𝓝 (Complex.log c + (k : ℂ) * (2 * Real.pi * Complex.I)))) :
    Tendsto (fun t ↦ (PaperLib.Complex.continuousLog h t).im) l
      (𝓝 ((Complex.log c).im + 2 * Real.pi * k)) := by
  rw [← add_int_two_pi_I_im (Complex.log c) k]; exact (Complex.continuous_im.tendsto _).comp hl

/-- Stabilization and integrality of asymptotic arguments of `continuousLog h` at `±∞`. -/
theorem existsUnique_continuousLog_tendsto_atTop_atBot {h : ℝ → ℂ} {c : ℂ}
    (hc : Continuous h) (hne : ∀ t : ℝ, h t ≠ 0) (hc0 : c ≠ 0)
    (htend : Tendsto h (cocompact ℝ) (𝓝 c)) :
    ∃! k : ℤ × ℤ,
      Tendsto (fun t ↦ (PaperLib.Complex.continuousLog h t).im) atTop
        (𝓝 ((Complex.log c).im + 2 * Real.pi * k.1)) ∧
      Tendsto (fun t ↦ (PaperLib.Complex.continuousLog h t).im) atBot
        (𝓝 ((Complex.log c).im + 2 * Real.pi * k.2)) := by
  obtain ⟨k, hk_top, hk_bot⟩ := continuousLog_tendsto_of_cocompact hc hne hc0 htend
  have htop_im := continuousLog_im_tendsto hk_top; have hbot_im := continuousLog_im_tendsto hk_bot
  refine ⟨k, ⟨htop_im, hbot_im⟩, fun k' ⟨hk'1, hk'2⟩ ↦ ?_⟩
  have h1 := tendsto_nhds_unique hk'1 htop_im; have h2 := tendsto_nhds_unique hk'2 hbot_im
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  exact Prod.ext (Int.cast_injective (mul_left_cancel₀ hpi (by linarith)))
    (Int.cast_injective (mul_left_cancel₀ hpi (by linarith)))

/-- Integer winding index `kPos - kNeg` along `cocompact ℝ` (totalized to `0` off-domain). -/
def kreinBergerIndex (h : ℝ → ℂ) : ℤ := by
  classical
  exact if cond : ∃ c : ℂ, c ≠ 0 ∧ Continuous h ∧ (∀ t : ℝ, h t ≠ 0) ∧
      Tendsto h (cocompact ℝ) (𝓝 c) then
    let k := (existsUnique_continuousLog_tendsto_atTop_atBot cond.choose_spec.2.1
      cond.choose_spec.2.2.1 cond.choose_spec.1 cond.choose_spec.2.2.2).choose
    k.1 - k.2
  else 0

/-- Relates `kreinBergerIndex h` to `(lim_{+∞} arg h - lim_{-∞} arg h) / (2 * π)`. -/
theorem coe_kreinBergerIndex_eq_lim_sub_div_two_pi {h : ℝ → ℂ} {c : ℂ}
    (hc : Continuous h) (hne : ∀ t : ℝ, h t ≠ 0) (hc0 : c ≠ 0)
    (htend : Tendsto h (cocompact ℝ) (𝓝 c)) {Lpos Lneg : ℝ}
    (hpos : Tendsto (fun t ↦ (PaperLib.Complex.continuousLog h t).im) atTop (𝓝 Lpos))
    (hneg : Tendsto (fun t ↦ (PaperLib.Complex.continuousLog h t).im) atBot (𝓝 Lneg)) :
    ((kreinBergerIndex h : ℤ) : ℝ) = (Lpos - Lneg) / (2 * Real.pi) := by
  classical
  have cond : ∃ c : ℂ, c ≠ 0 ∧ Continuous h ∧ (∀ t : ℝ, h t ≠ 0) ∧
      Tendsto h (cocompact ℝ) (𝓝 c) := ⟨c, hc0, hc, hne, htend⟩
  rw [kreinBergerIndex, dite_eq_left_of_eq_true (eq_true cond)]
  set u := existsUnique_continuousLog_tendsto_atTop_atBot cond.choose_spec.2.1
    cond.choose_spec.2.2.1 cond.choose_spec.1 cond.choose_spec.2.2.2
  have h1 := tendsto_nhds_unique hpos u.choose_spec.1.1
  have h2 := tendsto_nhds_unique hneg u.choose_spec.1.2
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rw [h1, h2]; push_cast; field_simp; ring

/-- When `kreinBergerIndex h = 0`, `continuousLog h` converges to a common log of `c` at `±∞`. -/
theorem tendsto_continuousLog_cocompact_of_kreinBergerIndex_eq_zero {h : ℝ → ℂ} {c : ℂ}
    (hc : Continuous h) (hne : ∀ t : ℝ, h t ≠ 0) (hc0 : c ≠ 0)
    (htend : Tendsto h (cocompact ℝ) (𝓝 c)) (hidx : kreinBergerIndex h = 0) :
    ∃ L : ℂ, Complex.exp L = c ∧
      Tendsto (PaperLib.Complex.continuousLog h) (cocompact ℝ) (𝓝 L) := by
  obtain ⟨k, hk_top, hk_bot⟩ := continuousLog_tendsto_of_cocompact hc hne hc0 htend
  have hdiff := coe_kreinBergerIndex_eq_lim_sub_div_two_pi hc hne hc0 htend
    (continuousLog_im_tendsto hk_top) (continuousLog_im_tendsto hk_bot)
  rw [hidx, Int.cast_zero] at hdiff
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hk_eq : k.1 = k.2 := Int.cast_injective <| sub_eq_zero.mp
    ((mul_eq_zero.mp (by field_simp at hdiff; linarith)).resolve_right hpi)
  refine ⟨Complex.log c + (k.1 : ℂ) * (2 * Real.pi * Complex.I), ?_, ?_⟩
  · rw [Complex.exp_add, Complex.exp_log hc0, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [cocompact_eq_atBot_atTop, tendsto_sup]; exact ⟨hk_eq ▸ hk_bot, hk_top⟩

/-- Constant nonzero functions have winding index `0`. -/
theorem kreinBergerIndex_const {c : ℂ} (hc : c ≠ 0) :
    kreinBergerIndex (fun _ : ℝ ↦ c) = 0 := by
  have hlog (t : ℝ) : PaperLib.Complex.continuousLog (fun _ : ℝ ↦ c) t = Complex.log c :=
    congrFun (Complex.continuousLog_eq_of_exp_eq continuous_const
      (fun _ ↦ Complex.exp_log hc) rfl) t
  have h := coe_kreinBergerIndex_eq_lim_sub_div_two_pi continuous_const (fun _ ↦ hc) hc
    tendsto_const_nhds (by simp_rw [hlog]; exact tendsto_const_nhds)
    (by simp_rw [hlog]; exact tendsto_const_nhds)
  simp only [sub_self, zero_div, Int.cast_eq_zero] at h; exact h

/-- Additivity of `kreinBergerIndex` under pointwise multiplication. -/
theorem kreinBergerIndex_mul {h₁ h₂ : ℝ → ℂ} {c₁ c₂ : ℂ}
    (hc₁ : Continuous h₁) (hne₁ : ∀ t : ℝ, h₁ t ≠ 0) (hc₁0 : c₁ ≠ 0)
    (ht₁ : Tendsto h₁ (cocompact ℝ) (𝓝 c₁))
    (hc₂ : Continuous h₂) (hne₂ : ∀ t : ℝ, h₂ t ≠ 0) (hc₂0 : c₂ ≠ 0)
    (ht₂ : Tendsto h₂ (cocompact ℝ) (𝓝 c₂)) :
    kreinBergerIndex (fun t ↦ h₁ t * h₂ t) = kreinBergerIndex h₁ + kreinBergerIndex h₂ := by
  obtain ⟨k₁, ht₁', -⟩ := existsUnique_continuousLog_tendsto_atTop_atBot hc₁ hne₁ hc₁0 ht₁
  obtain ⟨k₂, ht₂', -⟩ := existsUnique_continuousLog_tendsto_atTop_atBot hc₂ hne₂ hc₂0 ht₂
  have hcm : Continuous (fun t ↦ h₁ t * h₂ t) := hc₁.mul hc₂
  have hnem (t : ℝ) : h₁ t * h₂ t ≠ 0 := mul_ne_zero (hne₁ t) (hne₂ t)
  obtain ⟨k₀, hk₀⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq
    ((PaperLib.Complex.continuous_continuousLog hc₁ hne₁).add
      (PaperLib.Complex.continuous_continuousLog hc₂ hne₂))
    (PaperLib.Complex.continuous_continuousLog hcm hnem) fun t ↦ by
      dsimp only [Pi.add_apply]
      rw [Complex.exp_add, PaperLib.Complex.exp_continuousLog hc₁ hne₁ t,
        PaperLib.Complex.exp_continuousLog hc₂ hne₂ t,
        PaperLib.Complex.exp_continuousLog hcm hnem t]
  have him (t : ℝ) : (PaperLib.Complex.continuousLog (fun s ↦ h₁ s * h₂ s) t).im =
      (PaperLib.Complex.continuousLog h₁ t).im + (PaperLib.Complex.continuousLog h₂ t).im +
        2 * Real.pi * k₀ := by
    have h := congrArg Complex.im (hk₀ t); dsimp only [Pi.add_apply] at h
    rwa [add_int_two_pi_I_im, Complex.add_im] at h
  have hm := coe_kreinBergerIndex_eq_lim_sub_div_two_pi hcm hnem (mul_ne_zero hc₁0 hc₂0)
    (ht₁.mul ht₂) (by simp_rw [him]; exact (ht₁'.1.add ht₂'.1).add tendsto_const_nhds)
    (by simp_rw [him]; exact (ht₁'.2.add ht₂'.2).add tendsto_const_nhds)
  have h1 := coe_kreinBergerIndex_eq_lim_sub_div_two_pi hc₁ hne₁ hc₁0 ht₁ ht₁'.1 ht₁'.2
  have h2 := coe_kreinBergerIndex_eq_lim_sub_div_two_pi hc₂ hne₂ hc₂0 ht₂ ht₂'.1 ht₂'.2
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  exact Int.cast_injective (by rw [hm, Int.cast_add, h1, h2]; field_simp; ring)

/-- Negation of `kreinBergerIndex` under pointwise inversion. -/
theorem kreinBergerIndex_inv {h : ℝ → ℂ} {c : ℂ} (hc : Continuous h) (hne : ∀ t : ℝ, h t ≠ 0)
    (hc0 : c ≠ 0) (htend : Tendsto h (cocompact ℝ) (𝓝 c)) :
    kreinBergerIndex (fun t ↦ (h t)⁻¹) = -kreinBergerIndex h := by
  have hc' : Continuous (fun t ↦ (h t)⁻¹) := hc.inv₀ hne
  have ht' : Tendsto (fun t ↦ (h t)⁻¹) (cocompact ℝ) (𝓝 c⁻¹) := htend.inv₀ hc0
  have hmul := kreinBergerIndex_mul hc hne hc0 htend hc' (fun t ↦ inv_ne_zero (hne t))
    (inv_ne_zero hc0) ht'
  rw [show (fun t ↦ h t * (h t)⁻¹) = fun _ ↦ (1 : ℂ) from funext fun t ↦ mul_inv_cancel₀ (hne t),
    kreinBergerIndex_const one_ne_zero] at hmul; linarith

/-- Homogeneity `kreinBergerIndex (fun t ↦ h t ^ m) = m * kreinBergerIndex h` for `m : ℤ`. -/
theorem kreinBergerIndex_zpow {h : ℝ → ℂ} {c : ℂ} (hc : Continuous h) (hne : ∀ t : ℝ, h t ≠ 0)
    (hc0 : c ≠ 0) (htend : Tendsto h (cocompact ℝ) (𝓝 c)) (m : ℤ) :
    kreinBergerIndex (fun t ↦ h t ^ m) = m * kreinBergerIndex h := by
  have hnat (n : ℕ) : kreinBergerIndex (fun t ↦ h t ^ n) = n * kreinBergerIndex h := by
    induction n with
    | zero => simp [kreinBergerIndex_const one_ne_zero]
    | succ k ih =>
      have hck : Continuous (fun t ↦ h t ^ k) := hc.pow k
      have htk : Tendsto (fun t ↦ h t ^ k) (cocompact ℝ) (𝓝 (c ^ k)) := htend.pow k
      rw [show (fun t ↦ h t ^ (k + 1)) = fun t ↦ h t * h t ^ k from funext fun t ↦
          pow_succ' (h t) k, kreinBergerIndex_mul hc hne hc0 htend hck
          (fun t ↦ pow_ne_zero k (hne t)) (pow_ne_zero k hc0) htk, ih]; push_cast; ring
  cases m with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    have hcn : Continuous (fun t ↦ h t ^ (n + 1)) := hc.pow (n + 1)
    have htn : Tendsto (fun t ↦ h t ^ (n + 1)) (cocompact ℝ) (𝓝 (c ^ (n + 1))) :=
      htend.pow (n + 1)
    rw [show (fun t ↦ h t ^ Int.negSucc n) = fun t ↦ (h t ^ (n + 1))⁻¹ from
        funext fun t ↦ zpow_negSucc (h t) n,
      kreinBergerIndex_inv hcn (fun t ↦ pow_ne_zero _ (hne t)) (pow_ne_zero _ hc0) htn,
      hnat (n + 1), Int.negSucc_eq]; push_cast; ring

end WindingIndex

/-! ### 3. Krein index kernel identity via Fubini's theorem -/

section KreinIndexKernel

/-- Krein index density `x ↦ Real.exp (-|x|) / x` (`0` at `0`). -/
def kreinIndexDensity (x : ℝ) : ℝ := if x = 0 then 0 else Real.exp (-|x|) / x

/-- Evaluates `kreinIndexDensity`. -/
@[simp, grind =] theorem kreinIndexDensity_apply (x : ℝ) :
    kreinIndexDensity x = if x = 0 then 0 else Real.exp (-|x|) / x := by rw [kreinIndexDensity]

/-- `kreinIndexDensity` is odd. -/
theorem kreinIndexDensity_neg (x : ℝ) : kreinIndexDensity (-x) = -kreinIndexDensity x := by
  by_cases hx : x = 0 <;> simp [kreinIndexDensity_apply, hx, abs_neg, div_neg]

private lemma kreinIndexDensity_eq_if (x : ℝ) :
    kreinIndexDensity x =
      if 0 < x then Real.exp (-x) / x else if x < 0 then -(Real.exp x / (-x)) else 0 := by
  rw [kreinIndexDensity_apply]; rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · simp only [hlt.ne, ↓reduceIte, not_lt_of_gt hlt, hlt, abs_of_neg hlt, neg_neg, div_neg]
  · simp
  · simp [hgt.ne', hgt, abs_of_pos hgt]

private lemma measurable_kreinIndexDensity : Measurable kreinIndexDensity := by
  rw [show kreinIndexDensity = fun x : ℝ ↦ if 0 < x then Real.exp (-x) / x else
      if x < 0 then -(Real.exp x / (-x)) else 0 from funext kreinIndexDensity_eq_if]
  exact Measurable.ite measurableSet_Ioi (by fun_prop)
    (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)

private lemma norm_cexp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hsin := Real.sin_sq_eq_half_sub (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at hsin
    have hpy := Real.cos_sq_add_sin_sq θ; rw [mul_pow, sq_abs, hsin]; linarith
  exact (le_of_sq_le_sq hsq.le (by positivity)).trans
    ((mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two).trans_eq
      (by rw [abs_div, abs_two, mul_div_cancel₀ _ two_ne_zero]))

private lemma integrable_exp_neg_abs : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_exp_Iic 0).congr_fun
    (fun x (hx : x ≤ 0) ↦ by simp [abs_of_nonpos hx]) measurableSet_Iic).union
    ((integrableOn_exp_neg_Ioi 0).congr_fun
      (fun x (hx : 0 < x) ↦ by simp [abs_of_pos hx]) measurableSet_Ioi)

/-- `(Complex.exp (i t x) - 1) * kreinIndexDensity x` is Lebesgue integrable on `ℝ`. -/
theorem integrable_cexp_sub_one_mul_kreinIndexDensity (t : ℝ) :
    Integrable (fun x : ℝ ↦ (Complex.exp ((t * x : ℝ) * Complex.I) - 1) *
      (kreinIndexDensity x : ℂ)) volume := by
  refine (integrable_exp_neg_abs.const_mul |t|).mono' (((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((t * x : ℝ) * Complex.I) - 1).measurable.mul
      (Complex.continuous_ofReal.measurable.comp
        measurable_kreinIndexDensity)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x = 0
  · simp [hx, abs_nonneg]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, kreinIndexDensity_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hx, abs_div, abs_of_pos (Real.exp_pos _)]
    have h1 := (norm_cexp_ofReal_mul_I_sub_one_le (t * x)).trans_eq (abs_mul t x)
    have hax : 0 < |x| := abs_pos.mpr hx
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by field_simp [hax.ne'])

private lemma integral_sin_mul_exp_neg_div_Ioi_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ℝ in Set.Ioi 0, Real.sin (t * x) * Real.exp (-x) / x = Real.arctan t := by
  let f : ℝ → ℝ → ℝ := fun s x ↦ Real.cos (s * x) * Real.exp (-x)
  have hF_int : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioi 0))) := by
    refine ((integrable_const (1 : ℝ)).mul_prod (integrableOn_exp_neg_Ioi 0)).mono'
      (by fun_prop : Continuous (Function.uncurry f)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry, f]; rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _), one_mul]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hinner_s (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
      ∫ s : ℝ in Set.Ioc 0 t, f s x = Real.sin (t * x) * Real.exp (-x) / x := by
    rw [← intervalIntegral.integral_of_le ht]
    have hd : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt (fun r : ℝ ↦ Real.sin (r * x) * Real.exp (-x) / x) (f s x) s := fun s _ ↦
      (((hasDerivAt_mul_const x).sin.mul_const (Real.exp (-x))).div_const x).congr_deriv
        (by dsimp only [f]; field_simp [hx.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s ↦ f s x).intervalIntegrable 0 t)]; simp [Real.sin_zero]
  have hinner_x (s : ℝ) : ∫ x : ℝ in Set.Ioi 0, f s x = (1 + s ^ 2)⁻¹ := by
    have hre := integral_re
      (integrableOn_exp_mul_complex_Ioi (a := -1 + (s : ℂ) * Complex.I) (by simp) 0)
    simp only [RCLike.re_to_complex] at hre
    have heq : (fun x : ℝ ↦ (Complex.exp ((-1 + (s : ℂ) * Complex.I) * x)).re) =
        fun x ↦ f s x := by
      ext x; rw [show (-1 + (s : ℂ) * Complex.I) * (x : ℂ) = ((-x : ℝ) : ℂ) +
          ((s * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_add,
        ← Complex.ofReal_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero, mul_comm]
    rw [heq, integral_exp_mul_complex_Ioi (by simp) 0] at hre; rw [hre]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, Complex.neg_re, one_div,
      Complex.inv_re, Complex.normSq_apply]
    rw [show (-1 + (s : ℂ) * Complex.I).re = -1 by simp,
      show (-1 + (s : ℂ) * Complex.I).im = s by simp]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ (hinner_s x hx).symm,
    (integral_integral_swap hF_int).symm,
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hinner_x s,
    ← intervalIntegral.integral_of_le ht]; simp

private lemma integral_sin_mul_exp_neg_div_Ioi (t : ℝ) :
    ∫ x : ℝ in Set.Ioi 0, Real.sin (t * x) * Real.exp (-x) / x = Real.arctan t := by
  rcases le_or_gt 0 t with ht | ht
  · exact integral_sin_mul_exp_neg_div_Ioi_of_nonneg ht
  · rw [show (fun x : ℝ ↦ Real.sin (t * x) * Real.exp (-x) / x) = fun x : ℝ ↦
        -(Real.sin ((-t) * x) * Real.exp (-x) / x) from funext fun x ↦ by
        rw [neg_mul, Real.sin_neg]; ring, integral_neg,
      integral_sin_mul_exp_neg_div_Ioi_of_nonneg (neg_nonneg.mpr ht.le), Real.arctan_neg, neg_neg]

/-- **Krein index kernel identity**:
`∫ x, (Complex.exp (i t x) - 1) * kreinIndexDensity x = Complex.I * (2 * Real.arctan t)`. -/
theorem integral_cexp_sub_one_mul_kreinIndexDensity (t : ℝ) :
    ∫ x : ℝ, (Complex.exp ((t * x : ℝ) * Complex.I) - 1) * (kreinIndexDensity x : ℂ) =
      Complex.I * (2 * Real.arctan t) := by
  have hint := integrable_cexp_sub_one_mul_kreinIndexDensity t
  have hre_int : Integrable (fun x : ℝ ↦ (Real.cos (t * x) - 1) * kreinIndexDensity x) volume :=
    hint.re.congr (ae_of_all _ fun x ↦ by
      dsimp only; simp only [RCLike.re_to_complex, Complex.mul_re, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re]; ring)
  have him_int : Integrable (fun x : ℝ ↦ Real.sin (t * x) * kreinIndexDensity x) volume :=
    hint.im.congr (ae_of_all _ fun x ↦ by
      dsimp only; simp only [RCLike.im_to_complex, Complex.mul_im, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im]; ring)
  have hre_zero : ∫ x : ℝ, (Real.cos (t * x) - 1) * kreinIndexDensity x = 0 := by
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding
      (fun x : ℝ ↦ (Real.cos (t * x) - 1) * kreinIndexDensity x)
    change ∫ x : ℝ, (Real.cos (t * (-x)) - 1) * kreinIndexDensity (-x) = _ at h1
    rw [show (fun x : ℝ ↦ (Real.cos (t * (-x)) - 1) * kreinIndexDensity (-x)) = fun x : ℝ ↦
        -((Real.cos (t * x) - 1) * kreinIndexDensity x) from funext fun x ↦ by
      rw [mul_neg, Real.cos_neg, kreinIndexDensity_neg]; ring, integral_neg] at h1; linarith
  have heven : ∫ x : ℝ, Real.sin (t * x) * kreinIndexDensity x =
      2 * ∫ x : ℝ in Set.Ioi 0, Real.sin (t * x) * Real.exp (-x) / x := by
    have hIic : ∫ x : ℝ in Set.Iic 0, Real.sin (t * x) * kreinIndexDensity x =
        ∫ x : ℝ in Set.Ioi 0, Real.sin (t * x) * kreinIndexDensity x := by
      have hcomp := integral_comp_neg_Ioi (0 : ℝ)
        (fun x : ℝ ↦ Real.sin (t * x) * kreinIndexDensity x)
      rw [neg_zero] at hcomp; rw [← hcomp]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        rw [mul_neg, Real.sin_neg, kreinIndexDensity_neg]; ring
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        him_int.integrableOn him_int.integrableOn, hIic, ← two_mul]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [kreinIndexDensity_eq_if, ite_eq_left_iff.mpr fun h ↦ absurd hx h]; ring
  rw [show (fun x : ℝ ↦ (Complex.exp ((t * x : ℝ) * Complex.I) - 1) *
        (kreinIndexDensity x : ℂ)) = fun x ↦
        Complex.ofRealCLM ((Real.cos (t * x) - 1) * kreinIndexDensity x) +
          Complex.I * Complex.ofRealCLM (Real.sin (t * x) * kreinIndexDensity x) from
      funext fun x ↦ by
        rw [Complex.exp_ofReal_mul_I]; simp only [Complex.ofRealCLM_apply]; push_cast; ring,
    integral_add (Complex.ofRealCLM.integrable_comp hre_int)
      ((Complex.ofRealCLM.integrable_comp him_int).const_mul Complex.I),
    integral_const_mul, Complex.ofRealCLM.integral_comp_comm hre_int,
    Complex.ofRealCLM.integral_comp_comm him_int, hre_zero, heven,
    integral_sin_mul_exp_neg_div_Ioi]; simp

/-- Exponential of the Krein index integral equals `(1 + t * I) / (1 - t * I)`. -/
theorem cexp_integral_kreinIndexDensity (t : ℝ) :
    Complex.exp (∫ x : ℝ, (Complex.exp ((t * x : ℝ) * Complex.I) - 1) *
      (kreinIndexDensity x : ℂ)) =
      (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I) := by
  rw [integral_cexp_sub_one_mul_kreinIndexDensity]
  have harg : Complex.exp ((Real.arctan t : ℂ) * Complex.I) =
      (1 + (t : ℂ) * Complex.I) / (Real.sqrt (1 + t ^ 2) : ℂ) := by
    rw [Complex.exp_ofReal_mul_I, Real.cos_arctan, Real.sin_arctan]; push_cast; ring
  have hsq : (Real.sqrt (1 + t ^ 2) : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by
    norm_cast; exact Real.sq_sqrt (by positivity)
  have h1 := one_add_mul_I_ne_zero t; have h2' := one_sub_mul_I_ne_zero t
  have hrt : (Real.sqrt (1 + t ^ 2) : ℂ) ≠ 0 := by
    norm_cast; exact (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show Complex.I * (2 * Real.arctan t) = (Real.arctan t : ℂ) * Complex.I +
      (Real.arctan t : ℂ) * Complex.I by ring, Complex.exp_add, harg, div_mul_div_comm, ← sq,
    ← sq, hsq, show ((1 + t ^ 2 : ℝ) : ℂ) = (1 + (t : ℂ) * Complex.I) * (1 - (t : ℂ) * Complex.I)
      by push_cast; ring_nf; simp [Complex.I_sq]]; field_simp

private lemma continuous_cayley_pos :
    Continuous (fun t : ℝ ↦ (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I)) :=
  (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).div
    (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)) one_sub_mul_I_ne_zero

private lemma tendsto_cayley_pos :
    Tendsto (fun t : ℝ ↦ (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I))
      (cocompact ℝ) (𝓝 (-1)) := by
  have hinv_r : Tendsto (fun t : ℝ ↦ t⁻¹) (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    exact ⟨tendsto_inv_atBot_zero, tendsto_inv_atTop_zero⟩
  have hinv : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹) (cocompact ℝ) (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hinv_r
  have hlim : Tendsto (fun t : ℝ ↦ ((t : ℂ)⁻¹ + Complex.I) / ((t : ℂ)⁻¹ - Complex.I))
      (cocompact ℝ) (𝓝 (-1)) := by
    rw [← show (0 + Complex.I) / (0 - Complex.I) = (-1 : ℂ) by simp]
    exact (hinv.add tendsto_const_nhds).div (hinv.sub tendsto_const_nhds) (by simp)
  have hne0 : ∀ᶠ t : ℝ in cocompact ℝ, t ≠ 0 := by
    rw [cocompact_eq_atBot_atTop, eventually_sup]
    exact ⟨eventually_ne_atBot 0, eventually_ne_atTop 0⟩
  exact hlim.congr' (hne0.mono fun t ht ↦ by
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht; field_simp)

/-- The Cayley transform `(1 + t * I) / (1 - t * I)` has winding index `1`. -/
theorem kreinBergerIndex_cayley_pos :
    kreinBergerIndex (fun t : ℝ ↦ (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I)) = 1 := by
  let h : ℝ → ℂ := fun t ↦ (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I)
  have hne (t : ℝ) : h t ≠ 0 := div_ne_zero (one_add_mul_I_ne_zero t) (one_sub_mul_I_ne_zero t)
  have hlog (t : ℝ) : PaperLib.Complex.continuousLog h t = Complex.I * (2 * Real.arctan t) :=
    congrFun (Complex.continuousLog_eq_of_exp_eq (ψ := fun s ↦ Complex.I * (2 * Real.arctan s))
      (by fun_prop)
      (fun s ↦ by rw [← integral_cexp_sub_one_mul_kreinIndexDensity,
        cexp_integral_kreinIndexDensity]) (by simp [h])) t
  have htop :
      Tendsto (fun t ↦ (PaperLib.Complex.continuousLog h t).im) atTop (𝓝 Real.pi) := by
    simpa [hlog, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring] using
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).const_mul (2 : ℝ)
  have hbot :
      Tendsto (fun t ↦ (PaperLib.Complex.continuousLog h t).im) atBot (𝓝 (-Real.pi)) := by
    simpa [hlog, show (2 : ℝ) * -(Real.pi / 2) = -Real.pi by ring] using
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).const_mul (2 : ℝ)
  have hcoe := coe_kreinBergerIndex_eq_lim_sub_div_two_pi continuous_cayley_pos hne (by norm_num)
    tendsto_cayley_pos htop hbot
  exact Int.cast_injective (by rw [hcoe]; field_simp [Real.pi_ne_zero]; ring)

/-- The inverse Cayley transform `(1 - t * I) / (1 + t * I)` has winding index `-1`. -/
theorem kreinBergerIndex_cayley_neg :
    kreinBergerIndex
      (fun t : ℝ ↦ (1 - (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I)) = -1 := by
  let h : ℝ → ℂ := fun t ↦ (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I)
  have hne (t : ℝ) : h t ≠ 0 := div_ne_zero (one_add_mul_I_ne_zero t) (one_sub_mul_I_ne_zero t)
  rw [show (fun t : ℝ ↦ (1 - (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I)) =
      fun t ↦ (h t)⁻¹ from funext fun t ↦ (inv_div _ _).symm,
    kreinBergerIndex_inv continuous_cayley_pos hne (by norm_num) tendsto_cayley_pos,
    kreinBergerIndex_cayley_pos]

end KreinIndexKernel

/-! ### 4. Stone–Weierstrass density, Krein–Berger theorem, and witnesses -/

section KreinBergerTheorem

open ConvMeasureAlgebra

/-- The Fourier image of `unitizedL1Subalgebra` in `C(OnePoint ℝ, ℂ)` is a `StarSubalgebra`. -/
def unitizedL1FourierStarSubalgebra : StarSubalgebra ℂ C(OnePoint ℝ, ℂ) :=
  { unitizedL1FourierOnePoint.range with
    star_mem' := by
      rintro F ⟨a, rfl⟩
      let c := unitizedL1Scalar a; let f := unitizedL1Density a
      have hf_int : Integrable (fun y : ℝ ↦ star (f (-y))) volume :=
        Complex.conjCLE.toContinuousLinearMap.integrable_comp (L1.integrable_coeFn f).comp_neg
      refine ⟨unitizedL1Mk (star c) (hf_int.toL1 _), onePoint_ext_rec (by
        change unitizedL1FourierOnePoint _ OnePoint.infty =
          star (unitizedL1FourierOnePoint a OnePoint.infty)
        rw [unitizedL1FourierOnePoint_infty, unitizedL1Scalar_mk,
          unitizedL1FourierOnePoint_infty]) fun t ↦ ?_⟩
      change unitizedL1FourierOnePoint _ (t : OnePoint ℝ) =
        star (unitizedL1FourierOnePoint a (t : OnePoint ℝ))
      rw [unitizedL1FourierOnePoint_coe, coe_unitizedL1Mk, fourierStieltjesReal_smul_one_add,
        fourierStieltjesReal_lp_toL1 hf_int t, unitizedL1FourierOnePoint_coe]
      conv_rhs => rw [unitizedL1_decompose a]
      rw [fourierStieltjesReal_smul_one_add, lpToConvMeasureAlgebra_apply,
        fourierStieltjesReal_ofIntegrable (L1.integrable_coeFn f), star_add]
      congr 1
      have hf_exp : Integrable (fun x : ℝ ↦ f x * Complex.exp ((t * x : ℝ) * Complex.I))
          volume := ((L1.integrable_coeFn f).bdd_mul (by fun_prop)
        (ae_of_all _ fun x ↦ by rw [Complex.norm_exp_ofReal_mul_I])).congr
        (ae_of_all _ fun x ↦ mul_comm _ _)
      have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (Homeomorph.neg ℝ).measurableEmbedding (fun x : ℝ ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ)
          (f x * Complex.exp ((t * x : ℝ) * Complex.I)))
      rw [show star (∫ x : ℝ, f x * Complex.exp ((t * x : ℝ) * Complex.I)) =
          (Complex.conjCLE : ℂ →L[ℝ] ℂ)
            (∫ x : ℝ, f x * Complex.exp ((t * x : ℝ) * Complex.I)) from rfl,
        ← (Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hf_exp, ← hcomp]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, starRingEnd_apply,
        star_mul']
      congr 1; rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I] }

/-- By Stone–Weierstrass on `OnePoint ℝ`, `unitizedL1FourierStarSubalgebra` is dense. -/
theorem unitizedL1FourierStarSubalgebra_topologicalClosure_eq_top :
    unitizedL1FourierStarSubalgebra.topologicalClosure = ⊤ := by
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
  intro p q hpq
  let a₀ := unitizedL1Mk 0 (integrable_kreinRightKernel.toL1 kreinRightKernel)
  have ha₀_val (t : ℝ) : unitizedL1FourierOnePoint a₀ (t : OnePoint ℝ) =
      (1 - (t : ℂ) * Complex.I)⁻¹ := by
    rw [unitizedL1FourierOnePoint_coe, coe_unitizedL1Mk, fourierStieltjesReal_smul_one_add,
      zero_add, fourierStieltjesReal_lp_kreinRightKernel]
  have ha₀_inf : unitizedL1FourierOnePoint a₀ OnePoint.infty = 0 := by simp [a₀]
  refine ⟨unitizedL1FourierOnePoint a₀, ⟨_, ⟨a₀, rfl⟩, rfl⟩, ?_⟩
  induction p using OnePoint.rec with
  | infty => induction q using OnePoint.rec with
    | infty => exact False.elim (hpq rfl)
    | coe t => rw [ha₀_inf, ha₀_val t]; exact (inv_ne_zero (one_sub_mul_I_ne_zero t)).symm
  | coe s => induction q using OnePoint.rec with
    | infty => rw [ha₀_val s, ha₀_inf]; exact inv_ne_zero (one_sub_mul_I_ne_zero s)
    | coe t =>
      intro hst; rw [ha₀_val s, ha₀_val t, inv_inj] at hst
      rcases mul_eq_zero.mp (by linear_combination -hst : ((s : ℂ) - t) * Complex.I = 0) with
        h1 | h2
      · exact hpq (congrArg OnePoint.some (Complex.ofReal_injective (sub_eq_zero.mp h1)))
      · exact Complex.I_ne_zero h2

/-- Invertible elements of `unitizedL1Subalgebra` with index `0` lie in `Set.range exp`. -/
theorem kreinBerger_mem_range_exp_of_index_zero (b : unitizedL1Subalgebra)
    (hinf : unitizedL1Scalar b ≠ 0)
    (hne : ∀ t : ℝ, unitizedL1FourierOnePoint b (t : OnePoint ℝ) ≠ 0)
    (hidx : kreinBergerIndex (fun t : ℝ ↦ unitizedL1FourierOnePoint b (t : OnePoint ℝ)) = 0) :
    b ∈ Set.range (NormedSpace.exp : unitizedL1Subalgebra → unitizedL1Subalgebra) := by
  let +nondep : NormedAlgebra ℚ unitizedL1Subalgebra := .restrictScalars ℚ ℂ unitizedL1Subalgebra
  let r : ℝ → ℂ := fun t ↦ unitizedL1FourierOnePoint b (t : OnePoint ℝ)
  have hr_cont : Continuous r :=
    (map_continuous (unitizedL1FourierOnePoint b)).comp OnePoint.continuous_coe
  have hr_tend : Tendsto r (cocompact ℝ) (𝓝 (unitizedL1Scalar b)) := by
    have hcont := (map_continuous (unitizedL1FourierOnePoint b)).continuousAt
      (x := OnePoint.infty)
    rwa [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact,
      unitizedL1FourierOnePoint_infty] at hcont
  obtain ⟨L, hLexp, hLtend⟩ :=
    tendsto_continuousLog_cocompact_of_kreinBergerIndex_eq_zero hr_cont hne hinf hr_tend hidx
  let w : C(OnePoint ℝ, ℂ) := OnePoint.continuousMapMk
    ⟨PaperLib.Complex.continuousLog r,
      PaperLib.Complex.continuous_continuousLog hr_cont hne⟩
    L (by rwa [coclosedCompact_eq_cocompact])
  have hw_exp (p : OnePoint ℝ) : Complex.exp (w p) = unitizedL1FourierOnePoint b p := by
    induction p using OnePoint.rec with
    | infty => exact hLexp | coe t => exact PaperLib.Complex.exp_continuousLog hr_cont hne t
  obtain ⟨_, ⟨q, rfl⟩, hq_ball⟩ := Metric.mem_closure_iff.mp
    (show w ∈ (unitizedL1FourierStarSubalgebra.topologicalClosure : Set C(OnePoint ℝ, ℂ)) by
      rw [unitizedL1FourierStarSubalgebra_topologicalClosure_eq_top]; trivial)
    (1 / 2 : ℝ) (by norm_num)
  let u₀ : unitizedL1Subalgebra := b * NormedSpace.exp (-q)
  have hu₀_re (p : OnePoint ℝ) : 0 < (unitizedL1FourierOnePoint u₀ p).re := by
    have hnorm : ‖w p - unitizedL1FourierOnePoint q p‖ < 1 / 2 :=
      (ContinuousMap.norm_coe_le_norm (w - unitizedL1FourierOnePoint q) p).trans_lt
        (by rwa [← dist_eq_norm])
    have hball : ‖Complex.exp (w p - unitizedL1FourierOnePoint q p) - 1‖ < 1 := by
      linarith [Complex.norm_exp_sub_one_le
        (by linarith : ‖w p - unitizedL1FourierOnePoint q p‖ ≤ 1)]
    rw [show unitizedL1FourierOnePoint u₀ p = Complex.exp (w p - unitizedL1FourierOnePoint q p) by
      dsimp only [u₀]; rw [map_mul, ContinuousMap.mul_apply, unitizedL1FourierOnePoint_exp,
        map_neg, ContinuousMap.neg_apply, ← hw_exp p, Complex.exp_sub, div_eq_mul_inv,
        Complex.exp_neg]]
    have hlt := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hball)).1
    simp only [Complex.sub_re, Complex.one_re] at hlt; linarith
  let seg : ℝ → unitizedL1Subalgebra := fun s ↦ (1 - s : ℂ) • 1 + (s : ℂ) • u₀
  have hseg_unit (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : IsUnit (seg s) := by
    by_contra hnu; obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hnu
    obtain ⟨p, hp, -⟩ := existsUnique_onePoint_characterSpace_unitizedL1 φ
    have hp0 : unitizedL1FourierOnePoint (seg s) p = 0 := by rw [← hp, hφ]
    have hpos : 0 < (unitizedL1FourierOnePoint (seg s) p).re := by
      rw [show (unitizedL1FourierOnePoint (seg s) p).re =
          (1 - s) + s * (unitizedL1FourierOnePoint u₀ p).re by
        dsimp only [seg]
        rw [map_add, map_smul, map_smul, map_one, ContinuousMap.add_apply,
          ContinuousMap.smul_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply]
        simp [Complex.add_re]]
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simp
      · have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2; have hu := hu₀_re p; positivity
    rw [hp0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  let γ : ℝ → unitizedL1Subalgebraˣ := fun s ↦
    (hseg_unit (Set.projIcc 0 1 zero_le_one s).1 (Set.projIcc 0 1 zero_le_one s).2).unit
  have hseg_cont : Continuous fun s : ℝ ↦ seg (Set.projIcc 0 1 zero_le_one s).1 :=
    ((continuous_const.sub (Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_projIcc))).smul continuous_const).add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)).smul
        continuous_const)
  have hγ_cont : Continuous γ := by
    rw [Units.continuous_iff]; refine ⟨hseg_cont, continuous_iff_continuousAt.mpr fun s ↦ ?_⟩
    rw [show (fun t : ℝ ↦ ((γ t)⁻¹ : unitizedL1Subalgebraˣ).1) =
        fun t ↦ Ring.inverse (seg (Set.projIcc 0 1 zero_le_one t).1) from
      funext fun t ↦ (Ring.inverse_unit (γ t)).symm]
    exact ContinuousAt.comp (f := fun t ↦ seg (Set.projIcc 0 1 zero_le_one t).1)
      (NormedRing.inverse_continuousAt (γ s)) hseg_cont.continuousAt
  have hconn : IsConnected (γ '' Set.Icc (0 : ℝ) 1) :=
    (isConnected_Icc zero_le_one).image γ hγ_cont.continuousOn
  have h0_mem : (1 : unitizedL1Subalgebraˣ) ∈ γ '' Set.Icc (0 : ℝ) 1 :=
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, Units.ext (by simp [γ, seg, Set.projIcc_left])⟩
  obtain ⟨u₁, hu₁_eq, hu₁_mem⟩ : ∃ u₁ : unitizedL1Subalgebraˣ,
      (u₁ : unitizedL1Subalgebra) = u₀ ∧ u₁ ∈ γ '' Set.Icc (0 : ℝ) 1 :=
    ⟨γ 1, by simp [γ, seg, Set.projIcc_right], 1, Set.right_mem_Icc.mpr zero_le_one, rfl⟩
  obtain ⟨v₀, hv₀⟩ :
      u₀ ∈ Set.range (NormedSpace.exp : unitizedL1Subalgebra → unitizedL1Subalgebra) := by
    rw [← hu₁_eq]; exact NormedSpace.connectedComponent_one_subset_preimage_range_exp
      (hconn.isPreconnected.subset_connectedComponent h0_mem hu₁_mem)
  exact ⟨v₀ + q, by rw [NormedSpace.exp_add_of_commute (Commute.all v₀ q), hv₀, mul_assoc,
    ← NormedSpace.exp_add_of_commute (Commute.all (-q) q), neg_add_cancel, NormedSpace.exp_zero,
    mul_one]⟩

private lemma fourier_unitizedL1_coe_eval (c : ℂ) {u : ℝ → ℂ} (hu : Integrable u volume) (t : ℝ) :
    unitizedL1FourierOnePoint (unitizedL1Mk c (hu.toL1 u)) (t : OnePoint ℝ) =
      c + ∫ x : ℝ, u x * Complex.exp ((t * x : ℝ) * Complex.I) := by
  rw [unitizedL1FourierOnePoint_coe, coe_unitizedL1Mk, fourierStieltjesReal_smul_one_add,
    fourierStieltjesReal_lp_toL1 hu t]

private lemma tendsto_cocompact_add_fourier {c : ℂ} {u : ℝ → ℂ} (hu : Integrable u volume) :
    Tendsto (fun t : ℝ ↦ c + ∫ x : ℝ, u x * Complex.exp ((t * x : ℝ) * Complex.I))
      (cocompact ℝ) (𝓝 c) := by
  have hcont := (map_continuous
    (unitizedL1FourierOnePoint (unitizedL1Mk c (hu.toL1 u)))).continuousAt
    (x := OnePoint.infty)
  rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact,
    unitizedL1FourierOnePoint_infty, unitizedL1Scalar_mk] at hcont
  exact hcont.congr (fourier_unitizedL1_coe_eval c hu)

/-- **Krein–Berger exponential representation theorem** (general `h 0` form). -/
theorem kreinBerger_exponential_representation {c : ℂ} (hc : c ≠ 0) {u : ℝ → ℂ}
    (hu : Integrable u volume)
    (hne : ∀ t : ℝ, c + ∫ x : ℝ, u x * Complex.exp ((t * x : ℝ) * Complex.I) ≠ 0) :
    ∃ v : ℝ → ℂ, Integrable v volume ∧
      ∀ t : ℝ, c + ∫ x : ℝ, u x * Complex.exp ((t * x : ℝ) * Complex.I) =
        (c + ∫ x : ℝ, u x) * Complex.exp (∫ x : ℝ,
          (Complex.exp ((t * x : ℝ) * Complex.I) - 1) *
            (v x + (kreinBergerIndex
              (fun s : ℝ ↦ c + ∫ x : ℝ, u x * Complex.exp ((s * x : ℝ) * Complex.I)) : ℂ) *
                kreinIndexDensity x)) := by
  let h : ℝ → ℂ := fun t ↦ c + ∫ x : ℝ, u x * Complex.exp ((t * x : ℝ) * Complex.I)
  let m : ℤ := kreinBergerIndex h
  let a := unitizedL1Mk c (hu.toL1 u)
  let b := a * ((kreinNegShiftUnit ^ m : unitizedL1Subalgebraˣ) : unitizedL1Subalgebra)
  have hcont : Continuous h := ((map_continuous (unitizedL1FourierOnePoint a)).comp
    OnePoint.continuous_coe).congr (fourier_unitizedL1_coe_eval c hu)
  have htend : Tendsto h (cocompact ℝ) (𝓝 c) := tendsto_cocompact_add_fourier hu
  let eNeg : ℝ → ℂ := fun t ↦ (1 - (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I)
  have heNeg_ne (t : ℝ) : eNeg t ≠ 0 :=
    div_ne_zero (one_sub_mul_I_ne_zero t) (one_add_mul_I_ne_zero t)
  have heNeg_cont : Continuous eNeg :=
    (continuous_cayley_pos.inv₀ fun t ↦ div_ne_zero (one_add_mul_I_ne_zero t)
      (one_sub_mul_I_ne_zero t)).congr fun t ↦ inv_div _ _
  have heNeg_tend : Tendsto eNeg (cocompact ℝ) (𝓝 (-1)) := by
    simpa [eNeg] using tendsto_cayley_pos.inv₀ (by norm_num)
  have hb_inf : unitizedL1Scalar b ≠ 0 := by
    rw [← unitizedL1FourierOnePoint_infty b, map_mul, ContinuousMap.mul_apply,
      unitizedL1FourierOnePoint_infty, unitizedL1Scalar_mk,
      unitizedL1FourierOnePoint_kreinNegShiftUnit_zpow_infty]
    exact mul_ne_zero hc (zpow_ne_zero m (by norm_num))
  have hb_eval (t : ℝ) : unitizedL1FourierOnePoint b (t : OnePoint ℝ) = h t * eNeg t ^ m := by
    dsimp only [b]; rw [map_mul, ContinuousMap.mul_apply, fourier_unitizedL1_coe_eval c hu t,
      unitizedL1FourierOnePoint_kreinNegShiftUnit_zpow_coe]
  have hb_ne (t : ℝ) : unitizedL1FourierOnePoint b (t : OnePoint ℝ) ≠ 0 := by
    rw [hb_eval t]; exact mul_ne_zero (hne t) (zpow_ne_zero m (heNeg_ne t))
  have hb_idx :
      kreinBergerIndex (fun t : ℝ ↦ unitizedL1FourierOnePoint b (t : OnePoint ℝ)) = 0 := by
    simp_rw [hb_eval]
    rw [kreinBergerIndex_mul hcont hne hc htend (heNeg_cont.zpow₀ m (fun t ↦ Or.inl (heNeg_ne t)))
      (fun t ↦ zpow_ne_zero m (heNeg_ne t)) (zpow_ne_zero m (by norm_num))
      (heNeg_tend.zpow₀ m (Or.inl (by norm_num))),
      kreinBergerIndex_zpow heNeg_cont heNeg_ne (by norm_num) heNeg_tend m,
      kreinBergerIndex_cayley_neg]; ring
  obtain ⟨v_elem, hv_elem⟩ := kreinBerger_mem_range_exp_of_index_zero b hb_inf hb_ne hb_idx
  let c₀ : ℂ := unitizedL1Scalar v_elem; let v : ℝ → ℂ := ⇑(unitizedL1Density v_elem)
  have hv_int : Integrable v volume := L1.integrable_coeFn (unitizedL1Density v_elem)
  refine ⟨v, hv_int, fun t ↦ ?_⟩
  have hm1 (s : ℝ) : Integrable (fun x : ℝ ↦ (Complex.exp ((s * x : ℝ) * Complex.I) - 1) * v x)
      volume := hv_int.bdd_mul (by fun_prop) (ae_of_all _ fun x ↦
    (norm_sub_le _ _).trans_eq (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]))
  have hmain (s : ℝ) : h s = Complex.exp (c₀ + ∫ x : ℝ, v x) * Complex.exp (∫ x : ℝ,
      (Complex.exp ((s * x : ℝ) * Complex.I) - 1) * (v x + (m : ℂ) * kreinIndexDensity x)) := by
    have hes : h s * eNeg s ^ m = Complex.exp (c₀ + ∫ x : ℝ, v x) *
        Complex.exp (∫ x : ℝ, (Complex.exp ((s * x : ℝ) * Complex.I) - 1) * v x) := by
      have hv_eq : v_elem = unitizedL1Mk c₀ (unitizedL1Density v_elem) :=
        Subtype.ext (unitizedL1_decompose v_elem)
      rw [← hb_eval s, ← hv_elem, unitizedL1FourierOnePoint_exp]
      conv_lhs => rw [hv_eq, unitizedL1FourierOnePoint_coe, coe_unitizedL1Mk,
        fourierStieltjesReal_smul_one_add, lpToConvMeasureAlgebra_apply,
        fourierStieltjesReal_ofIntegrable hv_int]
      rw [show c₀ + ∫ x : ℝ, v x * Complex.exp ((s * x : ℝ) * Complex.I) = (c₀ + ∫ x : ℝ, v x) +
          ∫ x : ℝ, (Complex.exp ((s * x : ℝ) * Complex.I) - 1) * v x by
        rw [show (fun x : ℝ ↦ v x * Complex.exp ((s * x : ℝ) * Complex.I)) = fun x : ℝ ↦
            (Complex.exp ((s * x : ℝ) * Complex.I) - 1) * v x + v x from funext fun x ↦ by ring,
          integral_add (hm1 s) hv_int]; ring, Complex.exp_add]
    have hker : (eNeg s ^ m)⁻¹ = Complex.exp ((m : ℂ) * ∫ x : ℝ,
        (Complex.exp ((s * x : ℝ) * Complex.I) - 1) * (kreinIndexDensity x : ℂ)) := by
      rw [← inv_zpow, inv_div, ← cexp_integral_kreinIndexDensity s, Complex.exp_int_mul]
    have hm2 : Integrable (fun x : ℝ ↦ (Complex.exp ((s * x : ℝ) * Complex.I) - 1) *
        ((m : ℂ) * kreinIndexDensity x)) volume :=
      ((integrable_cexp_sub_one_mul_kreinIndexDensity s).const_mul (m : ℂ)).congr
        (ae_of_all _ fun x ↦ by ring)
    rw [show h s = (h s * eNeg s ^ m) * (eNeg s ^ m)⁻¹ by
        rw [mul_assoc, mul_inv_cancel₀ (zpow_ne_zero m (heNeg_ne s)), mul_one],
      hes, hker, mul_assoc, ← Complex.exp_add]
    congr 2; rw [show (fun x : ℝ ↦ (Complex.exp ((s * x : ℝ) * Complex.I) - 1) *
        (v x + (m : ℂ) * kreinIndexDensity x)) = fun x : ℝ ↦
        (Complex.exp ((s * x : ℝ) * Complex.I) - 1) * v x + (Complex.exp ((s * x : ℝ) * Complex.I)
          - 1) * ((m : ℂ) * kreinIndexDensity x) from funext fun x ↦ by ring,
      integral_add (hm1 s) hm2, ← integral_const_mul]
    congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have h0_eq : c + ∫ x : ℝ, u x = Complex.exp (c₀ + ∫ x : ℝ, v x) := by simpa [h] using hmain 0
  rw [← h0_eq] at hmain; exact hmain t

/-- **Normalized Krein–Berger exponential representation** (`h 0 = 1` case). -/
theorem kreinBerger_exponential_representation_of_eval_zero_eq_one {c : ℂ} (hc : c ≠ 0)
    {u : ℝ → ℂ} (hu : Integrable u volume)
    (hne : ∀ t : ℝ, c + ∫ x : ℝ, u x * Complex.exp ((t * x : ℝ) * Complex.I) ≠ 0)
    (h0 : c + ∫ x : ℝ, u x = 1) :
    ∃ v : ℝ → ℂ, Integrable v volume ∧
      ∀ t : ℝ, c + ∫ x : ℝ, u x * Complex.exp ((t * x : ℝ) * Complex.I) =
        Complex.exp (∫ x : ℝ, (Complex.exp ((t * x : ℝ) * Complex.I) - 1) *
          (v x + (kreinBergerIndex
            (fun s : ℝ ↦ c + ∫ x : ℝ, u x * Complex.exp ((s * x : ℝ) * Complex.I)) : ℂ) *
              kreinIndexDensity x)) := by
  obtain ⟨v, hv, hrep⟩ := kreinBerger_exponential_representation hc hu hne
  exact ⟨v, hv, fun t ↦ by simpa [h0] using hrep t⟩

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: `(1 + t * I) / (1 - t * I)` has index `1` and `v = 0`. -/
theorem kreinNegShift_inv_witness :
    let h : ℝ → ℂ := fun t ↦ (-1 : ℂ) + ∫ x : ℝ,
      ((2 : ℂ) * kreinRightKernel x) * Complex.exp ((t * x : ℝ) * Complex.I)
    (∀ t : ℝ, h t = (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I)) ∧
    (∀ t : ℝ, h t ≠ 0) ∧ h 0 = 1 ∧ kreinBergerIndex h = 1 ∧
    ∀ t : ℝ, h t = Complex.exp (∫ x : ℝ, (Complex.exp ((t * x : ℝ) * Complex.I) - 1) *
      ((0 : ℂ) + (kreinBergerIndex h : ℂ) * kreinIndexDensity x)) := by
  intro h
  have hval (t : ℝ) : h t = (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I) := by
    dsimp only [h]; simp_rw [mul_assoc, integral_const_mul]
    have hk := fourierStieltjesReal_kreinRightKernel t
    rw [ConvMeasureAlgebra.fourierStieltjesReal_ofIntegrable integrable_kreinRightKernel] at hk
    rw [hk]; have h2 := one_sub_mul_I_ne_zero t; field_simp; ring
  have hidx : kreinBergerIndex h = 1 := by
    rw [show h = fun t : ℝ ↦ (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I) from
      funext hval, kreinBergerIndex_cayley_pos]
  refine ⟨hval, fun t ↦ ?_, by simp [hval 0], hidx, fun t ↦ ?_⟩
  · rw [hval t]; exact div_ne_zero (one_add_mul_I_ne_zero t) (one_sub_mul_I_ne_zero t)
  · simp only [hidx, Int.cast_one, zero_add, one_mul]
    rw [cexp_integral_kreinIndexDensity, hval t]

/-- Sharpness witness: `h 0 = 1` cannot be dropped (`c = 2`, `u = 0` fails at `t = 0`). -/
theorem not_exists_normalized_kreinBerger_of_const_two :
    ∀ (v : ℝ → ℂ) (m : ℤ),
      ¬∀ t : ℝ, (2 : ℂ) + ∫ x : ℝ, (0 : ℂ) * Complex.exp ((t * x : ℝ) * Complex.I) =
        Complex.exp (∫ x : ℝ, (Complex.exp ((t * x : ℝ) * Complex.I) - 1) *
          (v x + (m : ℂ) * kreinIndexDensity x)) := by
  intro v m h; have h0 := h 0; simp at h0

end KreinBergerTheorem

end MeasureTheory
