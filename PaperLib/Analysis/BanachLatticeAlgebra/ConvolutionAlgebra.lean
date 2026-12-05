module

public import PaperLib.Analysis.BanachLatticeAlgebra.Basic
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Analysis.LConvolution
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Signed Measure Convolution and Group $L^1$ Banach Lattice Algebras

This module constructs the signed-measure and group $L^1$ convolution Banach lattice algebras and
characterizes their commutativity, multiplicative identities, and discrete/continuous parts:

1. **Signed measure convolution (`MeasureTheory.RadonSignedMeasure`)**: `HasALNorm` (scoped in
   `BanachLatticeAlgebra.Convolution`), Jordan-difference convolution, double-integral formulas,
   unital BLA structure with identity `dirac 1`, total-mass multiplicativity, commutativity iff
   commutative monoid, discrete/continuous decomposition, and ideal property of continuous measures.
2. **Group $L^1$ convolution (`MeasureTheory.HaarL1Algebra G`)**: the closed band and convolution
   ideal of Haar-a.c. signed measures on a locally compact group `G`, isometric embedding `ofLp` and
   (`SigmaFinite`) equivalence `equivLp` with `Lp ℝ 1 (Measure.haar)`, Bochner convolution formula,
   commutativity iff `G` is abelian, and identity existence iff `G` is discrete.

## Main declarations

- `MeasureTheory.RadonSignedMeasure`: `instHasALNorm`, `instOne`, `instMul`,
  `ofMeasure_mul_ofMeasure`, `dirac_mul_dirac`, `instNormedRing`, `instNormOneClass`,
  `instNormedAlgebra`, `instIsLatticeOrderedRing`, `mul_apply_eq_integral`,
  `mul_apply_eq_integral_swap`, `mul_apply_univ`, `norm_mul_of_nonneg`, `mul_comm_iff`,
  `IsContinuous`, `IsDiscrete`, `discretePart`, `continuousPart`, `discretePart_add_continuousPart`,
  `eq_discretePart_and_continuousPart`, `discretePart_apply_eq_tsum_of_nonneg`,
  `isDiscrete_iff_eq_tsum_of_nonneg`, `IsContinuous.mul_left`, `IsContinuous.mul_right`,
  `IsContinuous.mul_self`
- `MeasureTheory.Lp.instOneHasALNorm`, `MeasureTheory.HaarL1Algebra`: `ofMeasureAc`, `ofLp`,
  `norm_ofLp`, `ofLp_le_iff`, `toLp`, `equivLp`, `equivLp_le_iff`, `toLp_mul_ae_of_nonneg`,
  `ae_integrable_toLp_mul`, `toLp_mul_ae`, `toLp_ofLp_mul_ae`, `mul_comm_iff`,
  `exists_isIdentity_iff_discreteTopology`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open BanachLatticeAlgebra (IsLatticeOrderedRing)
open scoped ENNReal NNReal Pointwise

namespace BanachLatticeAlgebra.Convolution
end BanachLatticeAlgebra.Convolution

/-! ### Section 1: Signed Measure Convolution Banach Lattice Algebra (`RadonSignedMeasure`) -/

namespace MeasureTheory.RadonSignedMeasure

section ALNorm

variable {α : Type*} [MeasurableSpace α]

private theorem ext_measurable {μ ν : RadonSignedMeasure α}
    (h : ∀ s : Set α, MeasurableSet s → μ s = ν s) : μ = ν :=
  RadonSignedMeasure.ext (VectorMeasure.ext fun s hs ↦ h s hs)

private theorem ofMeasure_congr {ρ σ : Measure α} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (h : ρ = σ) : ofMeasure ρ = ofMeasure σ := by subst h; rfl

private abbrev jPos (μ : RadonSignedMeasure α) : Measure α :=
  μ.toSignedMeasure.toJordanDecomposition.posPart

private abbrev jNeg (μ : RadonSignedMeasure α) : Measure α :=
  μ.toSignedMeasure.toJordanDecomposition.negPart

private theorem eq_sub_jordan (μ : RadonSignedMeasure α) :
    μ = ofMeasure (jPos μ) - ofMeasure (jNeg μ) := by
  rw [← posPart_def, ← negPart_def, posPart_sub_negPart]

private lemma integral_signed (ξ : RadonSignedMeasure α) {f : α → ℝ}
    (hf : ∀ ρ : Measure α, IsFiniteMeasure ρ → Integrable f ρ) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; ξ.toSignedMeasure] =
      (∫ x, f x ∂jPos ξ) - (∫ x, f x ∂jNeg ξ) :=
  VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ (by
    change Integrable _ ξ.toSignedMeasure.variation
    rw [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation]
    exact (hf (jPos ξ) inferInstance).add_measure (hf (jNeg ξ) inferInstance))

private theorem measure_eq_of_sub_ofMeasure_eq {ρ₁ σ₁ ρ₂ σ₂ : Measure α}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure σ₁] [IsFiniteMeasure ρ₂] [IsFiniteMeasure σ₂]
    (h : ofMeasure ρ₁ - ofMeasure σ₁ = ofMeasure ρ₂ - ofMeasure σ₂) : ρ₁ + σ₂ = ρ₂ + σ₁ := by
  ext s hs
  rw [← ENNReal.ofReal_toReal (measure_ne_top (ρ₁ + σ₂) s),
    ← ENNReal.ofReal_toReal (measure_ne_top (ρ₂ + σ₁) s)]
  have hs' := congrArg (fun ν : RadonSignedMeasure α ↦ ν s) h
  simp only [sub_apply, ofMeasure_apply hs] at hs'
  congr 1; change (ρ₁ + σ₂).real s = (ρ₂ + σ₁).real s
  rw [measureReal_add_apply, measureReal_add_apply]; linarith

@[simp, grind =] theorem ofMeasure_zero : ofMeasure (0 : Measure α) = 0 :=
  ext_measurable fun s hs ↦ by simp [ofMeasure_apply hs]

theorem ofMeasure_add (ρ σ : Measure α) [IsFiniteMeasure ρ] [IsFiniteMeasure σ] :
    ofMeasure (ρ + σ) = ofMeasure ρ + ofMeasure σ :=
  ext_measurable fun s hs ↦ by simp [ofMeasure_apply hs, measureReal_add_apply]

theorem ofMeasure_nnreal_smul (r : ℝ≥0) (ρ : Measure α) [IsFiniteMeasure ρ] :
    ofMeasure (r • ρ) = (r : ℝ) • ofMeasure ρ :=
  ext_measurable fun s hs ↦ by simp [ofMeasure_apply hs, measureReal_nnreal_smul_apply]

/-- Every nonnegative `RadonSignedMeasure` equals `ofMeasure` of its positive Jordan part. -/
theorem eq_ofMeasure_posPart_of_nonneg {μ : RadonSignedMeasure α} (hμ : 0 ≤ μ) :
    μ = ofMeasure μ.toSignedMeasure.toJordanDecomposition.posPart := by
  conv_lhs => rw [← posPart_sub_negPart μ]
  rw [posPart_def, negPart_def, ofMeasure_congr (negPart_eq_zero_of_nonneg hμ), ofMeasure_zero,
    sub_zero]

private theorem norm_eq_apply_univ_of_nonneg {μ : RadonSignedMeasure α} (hμ : 0 ≤ μ) :
    ‖μ‖ = μ Set.univ := by
  rw [eq_ofMeasure_posPart_of_nonneg hμ, norm_ofMeasure, ofMeasure_apply MeasurableSet.univ]

/-- `RadonSignedMeasure α` is an abstract `L`-space (`AL`-space): `‖μ + ν‖ = ‖μ‖ + ‖ν‖` for
`0 ≤ μ, ν` (scoped in `BanachLatticeAlgebra.Convolution`). -/
theorem instHasALNorm : HasALNorm (RadonSignedMeasure α) :=
  ⟨fun μ ν hμ hν ↦ by simp only [norm_eq_apply_univ_of_nonneg, add_nonneg hμ hν, add_apply, hμ, hν]⟩

scoped[BanachLatticeAlgebra.Convolution] attribute [instance]
  MeasureTheory.RadonSignedMeasure.instHasALNorm

end ALNorm

section Convolution

variable {M : Type*} [Monoid M] [MeasurableSpace M]

/-- Multiplicative identity `1 := dirac 1` on `RadonSignedMeasure M` (scoped in
`BanachLatticeAlgebra.Convolution`). -/
@[expose, instance_reducible]
def instOne : One (RadonSignedMeasure M) := ⟨dirac 1⟩

scoped[BanachLatticeAlgebra.Convolution] attribute [instance]
  MeasureTheory.RadonSignedMeasure.instOne

/-- Convolution multiplication on `RadonSignedMeasure M`, defined via `Measure.mconv` on Jordan
parts (scoped in `BanachLatticeAlgebra.Convolution`). -/
@[expose, instance_reducible]
def instMul : Mul (RadonSignedMeasure M) where
  mul μ ν :=
    ofMeasure (μ.toSignedMeasure.toJordanDecomposition.posPart ∗ₘ
        ν.toSignedMeasure.toJordanDecomposition.posPart +
      μ.toSignedMeasure.toJordanDecomposition.negPart ∗ₘ
        ν.toSignedMeasure.toJordanDecomposition.negPart) -
    ofMeasure (μ.toSignedMeasure.toJordanDecomposition.posPart ∗ₘ
        ν.toSignedMeasure.toJordanDecomposition.negPart +
      μ.toSignedMeasure.toJordanDecomposition.negPart ∗ₘ
        ν.toSignedMeasure.toJordanDecomposition.posPart)

scoped[BanachLatticeAlgebra.Convolution] attribute [instance]
  MeasureTheory.RadonSignedMeasure.instMul

section
open scoped BanachLatticeAlgebra.Convolution

theorem one_def : (1 : RadonSignedMeasure M) = dirac 1 := by rfl

/-- The identity `1 = dirac 1` in `RadonSignedMeasure M` has total-variation norm `1` (scoped in
`BanachLatticeAlgebra.Convolution`). -/
theorem instNormOneClass : NormOneClass (RadonSignedMeasure M) := ⟨norm_dirac 1⟩

theorem mul_def (μ ν : RadonSignedMeasure M) :
    μ * ν =
      ofMeasure (μ.toSignedMeasure.toJordanDecomposition.posPart ∗ₘ
          ν.toSignedMeasure.toJordanDecomposition.posPart +
        μ.toSignedMeasure.toJordanDecomposition.negPart ∗ₘ
          ν.toSignedMeasure.toJordanDecomposition.negPart) -
      ofMeasure (μ.toSignedMeasure.toJordanDecomposition.posPart ∗ₘ
          ν.toSignedMeasure.toJordanDecomposition.negPart +
        μ.toSignedMeasure.toJordanDecomposition.negPart ∗ₘ
          ν.toSignedMeasure.toJordanDecomposition.posPart) := by rfl

variable [MeasurableMul₂ M]

private def mconvDiff (ρ₁ σ₁ ρ₂ σ₂ : Measure M)
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure σ₁] [IsFiniteMeasure ρ₂] [IsFiniteMeasure σ₂] :
    RadonSignedMeasure M :=
  ofMeasure (ρ₁ ∗ₘ ρ₂ + σ₁ ∗ₘ σ₂) - ofMeasure (ρ₁ ∗ₘ σ₂ + σ₁ ∗ₘ ρ₂)

private theorem mconvDiff_congr {ρ₁ σ₁ ρ₁' σ₁' ρ₂ σ₂ ρ₂' σ₂' : Measure M}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure σ₁] [IsFiniteMeasure ρ₁'] [IsFiniteMeasure σ₁']
    [IsFiniteMeasure ρ₂] [IsFiniteMeasure σ₂] [IsFiniteMeasure ρ₂'] [IsFiniteMeasure σ₂']
    (h₁ : ρ₁ + σ₁' = ρ₁' + σ₁) (h₂ : ρ₂ + σ₂' = ρ₂' + σ₂) :
    mconvDiff ρ₁ σ₁ ρ₂ σ₂ = mconvDiff ρ₁' σ₁' ρ₂' σ₂' := by
  have hL : mconvDiff ρ₁ σ₁ ρ₂ σ₂ = mconvDiff ρ₁' σ₁' ρ₂ σ₂ := by
    rw [mconvDiff, mconvDiff, sub_eq_sub_iff_add_eq_add, ← ofMeasure_add, ← ofMeasure_add]
    refine ofMeasure_congr ?_
    calc (ρ₁ ∗ₘ ρ₂ + σ₁ ∗ₘ σ₂) + (ρ₁' ∗ₘ σ₂ + σ₁' ∗ₘ ρ₂)
        = (ρ₁ + σ₁') ∗ₘ ρ₂ + (ρ₁' + σ₁) ∗ₘ σ₂ := by
          rw [Measure.add_mconv, Measure.add_mconv]; abel
      _ = (ρ₁' + σ₁) ∗ₘ ρ₂ + (ρ₁ + σ₁') ∗ₘ σ₂ := by rw [h₁]
      _ = _ := by rw [Measure.add_mconv, Measure.add_mconv]; abel
  refine hL.trans ?_
  rw [mconvDiff, mconvDiff, sub_eq_sub_iff_add_eq_add, ← ofMeasure_add, ← ofMeasure_add]
  refine ofMeasure_congr ?_
  calc (ρ₁' ∗ₘ ρ₂ + σ₁' ∗ₘ σ₂) + (ρ₁' ∗ₘ σ₂' + σ₁' ∗ₘ ρ₂')
      = ρ₁' ∗ₘ (ρ₂ + σ₂') + σ₁' ∗ₘ (ρ₂' + σ₂) := by
        rw [Measure.mconv_add, Measure.mconv_add]; abel
    _ = ρ₁' ∗ₘ (ρ₂' + σ₂) + σ₁' ∗ₘ (ρ₂ + σ₂') := by rw [h₂]
    _ = _ := by rw [Measure.mconv_add, Measure.mconv_add]; abel

private theorem sub_ofMeasure_mul_sub_ofMeasure (ρ₁ σ₁ ρ₂ σ₂ : Measure M)
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure σ₁] [IsFiniteMeasure ρ₂] [IsFiniteMeasure σ₂] :
    (ofMeasure ρ₁ - ofMeasure σ₁) * (ofMeasure ρ₂ - ofMeasure σ₂) = mconvDiff ρ₁ σ₁ ρ₂ σ₂ := by
  simpa only [mconvDiff, jPos, jNeg, mul_def] using mconvDiff_congr
    (measure_eq_of_sub_ofMeasure_eq (eq_sub_jordan (ofMeasure ρ₁ - ofMeasure σ₁)).symm)
    (measure_eq_of_sub_ofMeasure_eq (eq_sub_jordan (ofMeasure ρ₂ - ofMeasure σ₂)).symm)

/-- `ofMeasure` intertwines measure convolution `∗ₘ` with convolution multiplication. -/
@[simp, grind =]
theorem ofMeasure_mul_ofMeasure (ρ τ : Measure M) [IsFiniteMeasure ρ] [IsFiniteMeasure τ] :
    ofMeasure ρ * ofMeasure τ = ofMeasure (ρ ∗ₘ τ) := by
  have h := sub_ofMeasure_mul_sub_ofMeasure ρ 0 τ 0
  rwa [ofMeasure_zero, sub_zero, sub_zero, mconvDiff,
    ofMeasure_congr (by simp : ρ ∗ₘ τ + (0 : Measure M) ∗ₘ 0 = ρ ∗ₘ τ),
    ofMeasure_congr (by simp : ρ ∗ₘ (0 : Measure M) + 0 ∗ₘ τ = 0),
    ofMeasure_zero, sub_zero] at h

/-- Point masses multiply via the monoid operation: `dirac g * dirac h = dirac (g * h)`. -/
@[simp, grind =]
theorem dirac_mul_dirac (g h : M) : dirac g * dirac h = dirac (g * h) := by
  rw [dirac_def, dirac_def, dirac_def, ofMeasure_mul_ofMeasure]
  exact ofMeasure_congr (Measure.dirac_mconv_dirac g h)

private theorem mconv_real_univ (ρ τ : Measure M) [IsFiniteMeasure τ] :
    (ρ ∗ₘ τ).real Set.univ = ρ.real Set.univ * τ.real Set.univ := by
  rw [measureReal_def, Measure.mconv, Measure.map_apply measurable_mul MeasurableSet.univ,
    preimage_univ, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul, measureReal_def,
    measureReal_def]

private theorem add_mul_aux (μ₁ μ₂ ν : RadonSignedMeasure M) : (μ₁ + μ₂) * ν = μ₁ * ν + μ₂ * ν := by
  have h12 : μ₁ + μ₂ = ofMeasure (jPos μ₁ + jPos μ₂) - ofMeasure (jNeg μ₁ + jNeg μ₂) := by
    conv_lhs => rw [eq_sub_jordan μ₁, eq_sub_jordan μ₂]
    rw [ofMeasure_add, ofMeasure_add]; abel
  conv_lhs => rw [h12, eq_sub_jordan ν, sub_ofMeasure_mul_sub_ofMeasure, mconvDiff]
  conv_rhs => rw [eq_sub_jordan μ₁, eq_sub_jordan μ₂, eq_sub_jordan ν,
    sub_ofMeasure_mul_sub_ofMeasure, sub_ofMeasure_mul_sub_ofMeasure, mconvDiff, mconvDiff]
  simp only [Measure.add_mconv, ofMeasure_add]; abel

private theorem mul_add_aux (μ ν₁ ν₂ : RadonSignedMeasure M) : μ * (ν₁ + ν₂) = μ * ν₁ + μ * ν₂ := by
  have h23 : ν₁ + ν₂ = ofMeasure (jPos ν₁ + jPos ν₂) - ofMeasure (jNeg ν₁ + jNeg ν₂) := by
    conv_lhs => rw [eq_sub_jordan ν₁, eq_sub_jordan ν₂]
    rw [ofMeasure_add, ofMeasure_add]; abel
  conv_lhs => rw [eq_sub_jordan μ, h23, sub_ofMeasure_mul_sub_ofMeasure, mconvDiff]
  conv_rhs => rw [eq_sub_jordan μ, eq_sub_jordan ν₁, eq_sub_jordan ν₂,
    sub_ofMeasure_mul_sub_ofMeasure, sub_ofMeasure_mul_sub_ofMeasure, mconvDiff, mconvDiff]
  simp only [Measure.mconv_add, ofMeasure_add]; abel

private theorem zero_mul_aux (ν : RadonSignedMeasure M) : 0 * ν = 0 := by
  rw [← sub_zero (0 : RadonSignedMeasure M), ← ofMeasure_zero (α := M), eq_sub_jordan ν,
    sub_ofMeasure_mul_sub_ofMeasure, mconvDiff]; simp

private theorem mul_zero_aux (μ : RadonSignedMeasure M) : μ * 0 = 0 := by
  rw [eq_sub_jordan μ, ← sub_zero (0 : RadonSignedMeasure M), ← ofMeasure_zero (α := M),
    sub_ofMeasure_mul_sub_ofMeasure, mconvDiff]; simp

private theorem neg_mul_aux (μ ν : RadonSignedMeasure M) : (-μ) * ν = -(μ * ν) :=
  eq_neg_of_add_eq_zero_left (by rw [← add_mul_aux, neg_add_cancel, zero_mul_aux])

private theorem mul_neg_aux (μ ν : RadonSignedMeasure M) : μ * (-ν) = -(μ * ν) :=
  eq_neg_of_add_eq_zero_left (by rw [← mul_add_aux, neg_add_cancel, mul_zero_aux])

private theorem mul_assoc_aux (μ ν τ : RadonSignedMeasure M) : (μ * ν) * τ = μ * (ν * τ) := by
  have sub_L (a b c : RadonSignedMeasure M) : (a - b) * c = a * c - b * c := by
    rw [sub_eq_add_neg, add_mul_aux, neg_mul_aux, ← sub_eq_add_neg]
  have sub_R (a b c : RadonSignedMeasure M) : a * (b - c) = a * b - a * c := by
    rw [sub_eq_add_neg, mul_add_aux, mul_neg_aux, ← sub_eq_add_neg]
  conv_lhs => rw [eq_sub_jordan μ, eq_sub_jordan ν, eq_sub_jordan τ]
  conv_rhs => rw [eq_sub_jordan μ, eq_sub_jordan ν, eq_sub_jordan τ]
  simp only [sub_L, sub_R, ofMeasure_mul_ofMeasure, Measure.mconv_assoc]

private theorem one_mul_aux (μ : RadonSignedMeasure M) : 1 * μ = μ := by
  conv_lhs => rw [one_def, dirac_def, eq_sub_jordan μ, sub_eq_add_neg]
  rw [mul_add_aux, mul_neg_aux, ofMeasure_mul_ofMeasure, ofMeasure_mul_ofMeasure,
    ofMeasure_congr (Measure.dirac_one_mconv (jPos μ)),
    ofMeasure_congr (Measure.dirac_one_mconv (jNeg μ)), ← sub_eq_add_neg, ← eq_sub_jordan μ]

private theorem mul_one_aux (μ : RadonSignedMeasure M) : μ * 1 = μ := by
  conv_lhs => rw [one_def, dirac_def, eq_sub_jordan μ, sub_eq_add_neg]
  rw [add_mul_aux, neg_mul_aux, ofMeasure_mul_ofMeasure, ofMeasure_mul_ofMeasure,
    ofMeasure_congr (Measure.mconv_dirac_one (jPos μ)),
    ofMeasure_congr (Measure.mconv_dirac_one (jNeg μ)), ← sub_eq_add_neg, ← eq_sub_jordan μ]

private theorem norm_mul_le_aux (μ ν : RadonSignedMeasure M) : ‖μ * ν‖ ≤ ‖μ‖ * ‖ν‖ := by
  have hnorm (ξ : RadonSignedMeasure M) :
      ‖ξ‖ = (jPos ξ).real Set.univ + (jNeg ξ).real Set.univ := by
    rw [norm_def, SignedMeasure.radonNorm_def, SignedMeasure.totalVariation, measureReal_add_apply]
  rw [mul_def, hnorm μ, hnorm ν]; refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_ofMeasure, norm_ofMeasure, measureReal_add_apply, measureReal_add_apply,
    mconv_real_univ, mconv_real_univ, mconv_real_univ, mconv_real_univ]; ring

/-- `RadonSignedMeasure M` is a unital normed ring under measure convolution, with identity
`1 = dirac 1` (scoped in `BanachLatticeAlgebra.Convolution`). -/
@[expose, instance_reducible]
def instNormedRing : NormedRing (RadonSignedMeasure M) :=
  { instNormedAddCommGroup with
    mul := (· * ·), one := 1,
    mul_assoc := by exact mul_assoc_aux, zero_mul := by exact zero_mul_aux,
    mul_zero := by exact mul_zero_aux, left_distrib := by exact mul_add_aux,
    right_distrib := by exact add_mul_aux, one_mul := by exact one_mul_aux,
    mul_one := by exact mul_one_aux, norm_mul_le := by exact norm_mul_le_aux }

end

scoped[BanachLatticeAlgebra.Convolution] attribute [instance]
  MeasureTheory.RadonSignedMeasure.instNormOneClass
  MeasureTheory.RadonSignedMeasure.instNormedRing

section
variable [MeasurableMul₂ M]
open scoped BanachLatticeAlgebra.Convolution

private theorem smul_ofMeasure_mul_ofMeasure {c : ℝ} (hc : 0 ≤ c) (ρ τ : Measure M)
    [IsFiniteMeasure ρ] [IsFiniteMeasure τ] :
    (c • ofMeasure ρ) * ofMeasure τ = c • (ofMeasure ρ * ofMeasure τ) := by
  let r : ℝ≥0 := ⟨c, hc⟩
  rw [show c = (r : ℝ) from rfl, ← ofMeasure_nnreal_smul r ρ, ofMeasure_mul_ofMeasure,
    ofMeasure_mul_ofMeasure, ← ofMeasure_nnreal_smul r (ρ ∗ₘ τ)]
  exact ofMeasure_congr (by change ((r : ℝ≥0∞) • ρ) ∗ₘ τ = _; rw [Measure.mconv_smul_left]; rfl)

private theorem ofMeasure_mul_smul_ofMeasure {c : ℝ} (hc : 0 ≤ c) (ρ τ : Measure M)
    [IsFiniteMeasure ρ] [IsFiniteMeasure τ] :
    ofMeasure ρ * (c • ofMeasure τ) = c • (ofMeasure ρ * ofMeasure τ) := by
  let r : ℝ≥0 := ⟨c, hc⟩
  rw [show c = (r : ℝ) from rfl, ← ofMeasure_nnreal_smul r τ, ofMeasure_mul_ofMeasure,
    ofMeasure_mul_ofMeasure, ← ofMeasure_nnreal_smul r (ρ ∗ₘ τ)]
  exact ofMeasure_congr (by change ρ ∗ₘ ((r : ℝ≥0∞) • τ) = _; rw [Measure.mconv_smul_right]; rfl)

private theorem smul_mul_assoc_aux (c : ℝ) (μ ν : RadonSignedMeasure M) :
    (c • μ) * ν = c • (μ * ν) := by
  have hnn {r : ℝ} (hr : 0 ≤ r) : (r • μ) * ν = r • (μ * ν) := by
    conv_lhs => rw [eq_sub_jordan μ, eq_sub_jordan ν]
    conv_rhs => rw [eq_sub_jordan μ, eq_sub_jordan ν]
    simp only [smul_sub, sub_mul, mul_sub, smul_ofMeasure_mul_ofMeasure hr]
  exact (le_or_gt 0 c).elim hnn fun hc ↦
    neg_inj.mp (by simpa [neg_smul, neg_mul] using hnn (neg_nonneg.mpr hc.le))

private theorem mul_smul_comm_aux (c : ℝ) (μ ν : RadonSignedMeasure M) :
    μ * (c • ν) = c • (μ * ν) := by
  have hnn {r : ℝ} (hr : 0 ≤ r) : μ * (r • ν) = r • (μ * ν) := by
    conv_lhs => rw [eq_sub_jordan μ, eq_sub_jordan ν]
    conv_rhs => rw [eq_sub_jordan μ, eq_sub_jordan ν]
    simp only [smul_sub, sub_mul, mul_sub, ofMeasure_mul_smul_ofMeasure hr]
  exact (le_or_gt 0 c).elim hnn fun hc ↦
    neg_inj.mp (by simpa [neg_smul, mul_neg] using hnn (neg_nonneg.mpr hc.le))

/-- `RadonSignedMeasure M` is a real Banach algebra under convolution (scoped in
`BanachLatticeAlgebra.Convolution`). -/
@[expose, instance_reducible]
def instNormedAlgebra : NormedAlgebra ℝ (RadonSignedMeasure M) :=
  { Algebra.ofModule (by exact smul_mul_assoc_aux) (by exact mul_smul_comm_aux) with
    norm_smul_le := norm_smul_le }

/-- `RadonSignedMeasure M` is a lattice-ordered ring under convolution (scoped in
`BanachLatticeAlgebra.Convolution`). -/
theorem instIsLatticeOrderedRing : IsLatticeOrderedRing (RadonSignedMeasure M) :=
  ⟨fun μ ν hμ hν ↦ by
    rw [eq_ofMeasure_posPart_of_nonneg hμ, eq_ofMeasure_posPart_of_nonneg hν,
      ofMeasure_mul_ofMeasure]; exact ofMeasure_nonneg _⟩

end

scoped[BanachLatticeAlgebra.Convolution] attribute [instance]
  MeasureTheory.RadonSignedMeasure.instNormedAlgebra
  MeasureTheory.RadonSignedMeasure.instIsLatticeOrderedRing

section
variable [MeasurableMul₂ M]
open scoped BanachLatticeAlgebra.Convolution

/-- **Total-mass multiplicativity**: `(μ * ν) Set.univ = μ Set.univ * ν Set.univ`. -/
@[simp, grind =] theorem mul_apply_univ (μ ν : RadonSignedMeasure M) :
    (μ * ν) Set.univ = μ Set.univ * ν Set.univ := by
  have h (ξ : RadonSignedMeasure M) :
      ξ Set.univ = (jPos ξ).real Set.univ - (jNeg ξ).real Set.univ := by
    rw [← coe_toSignedMeasure,
      ξ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]
  rw [mul_def, sub_apply, ofMeasure_apply MeasurableSet.univ, ofMeasure_apply MeasurableSet.univ,
    measureReal_add_apply, measureReal_add_apply, mconv_real_univ, mconv_real_univ,
    mconv_real_univ, mconv_real_univ, h μ, h ν]; ring

/-- Total-variation norm is multiplicative on the positive cone of `RadonSignedMeasure M`. -/
theorem norm_mul_of_nonneg {μ ν : RadonSignedMeasure M} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    ‖μ * ν‖ = ‖μ‖ * ‖ν‖ := by
  rw [norm_eq_apply_univ_of_nonneg (IsLatticeOrderedRing.mul_nonneg hμ hν), mul_apply_univ,
    norm_eq_apply_univ_of_nonneg hμ, norm_eq_apply_univ_of_nonneg hν]

private lemma integrable_indicator_mul_prod (ρ τ : Measure M) [IsFiniteMeasure ρ]
    [IsFiniteMeasure τ] {A : Set M} (hA : MeasurableSet A) :
    Integrable (fun p : M × M ↦ A.indicator (1 : M → ℝ) (p.1 * p.2)) (ρ.prod τ) :=
  Integrable.of_bound ((measurable_one.indicator hA).comp measurable_mul).aestronglyMeasurable 1
    (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; by_cases h : p.1 * p.2 ∈ A <;> simp [h])

omit [Monoid M] [MeasurableMul₂ M] in
private lemma integrable_indicator_mul_slice (ρ : Measure M) [IsFiniteMeasure ρ]
    {A : Set M} (hA : MeasurableSet A) {f : M → M} (hf : Measurable f) :
    Integrable (fun x : M ↦ A.indicator (1 : M → ℝ) (f x)) ρ :=
  Integrable.of_bound ((measurable_one.indicator hA).comp hf).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; by_cases h : f x ∈ A <;> simp [h])

private theorem mconv_real_apply_eq_integral (ρ τ : Measure M) [IsFiniteMeasure ρ]
    [IsFiniteMeasure τ] {A : Set M} (hA : MeasurableSet A) :
    (ρ ∗ₘ τ).real A = ∫ s : M, ∫ t : M, A.indicator (1 : M → ℝ) (s * t) ∂τ ∂ρ := by
  rw [← integral_prod _ (integrable_indicator_mul_prod ρ τ hA), ← integral_indicator_one hA,
    Measure.mconv, integral_map measurable_mul.aemeasurable
      (measurable_one.indicator hA).aestronglyMeasurable]

/-- **Double-integral convolution formula** for signed measures (`dν(t)` inner, `dμ(s)` outer):
`(μ * ν) A = ∫ᵛ s, (∫ᵛ t, A.indicator 1 (s * t) ∂[mul ℝ ℝ; ν.toSignedMeasure])
  ∂[mul ℝ ℝ; μ.toSignedMeasure]`. -/
theorem mul_apply_eq_integral (μ ν : RadonSignedMeasure M) {A : Set M} (hA : MeasurableSet A) :
    (μ * ν) A =
      ∫ᵛ s, (∫ᵛ t, A.indicator (1 : M → ℝ) (s * t)
          ∂[ContinuousLinearMap.mul ℝ ℝ; ν.toSignedMeasure])
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
  have hi (s : M) :
      ∫ᵛ t, A.indicator (1 : M → ℝ) (s * t) ∂[ContinuousLinearMap.mul ℝ ℝ; ν.toSignedMeasure] =
        (∫ t, A.indicator (1 : M → ℝ) (s * t) ∂jPos ν) -
          (∫ t, A.indicator (1 : M → ℝ) (s * t) ∂jNeg ν) :=
    integral_signed ν fun _ _ ↦ integrable_indicator_mul_slice _ hA (measurable_const_mul s)
  have hI (ρ τ : Measure M) [IsFiniteMeasure ρ] [IsFiniteMeasure τ] :=
    (integrable_indicator_mul_prod ρ τ hA).integral_prod_left
  simp_rw [hi]
  rw [integral_signed (f := fun s ↦ (∫ t, A.indicator (1 : M → ℝ) (s * t) ∂jPos ν) -
        (∫ t, A.indicator (1 : M → ℝ) (s * t) ∂jNeg ν)) μ fun ρ _ ↦ (hI ρ _).sub (hI ρ _),
    integral_sub (hI _ _) (hI _ _), integral_sub (hI _ _) (hI _ _),
    mul_def, sub_apply, ofMeasure_apply hA, ofMeasure_apply hA, measureReal_add_apply,
    measureReal_add_apply]
  simp_rw [mconv_real_apply_eq_integral _ _ hA]; ring

/-- **Swapped double-integral convolution formula** (`dμ(s)` inner, `dν(t)` outer):
`(μ * ν) A = ∫ᵛ t, (∫ᵛ s, A.indicator 1 (s * t) ∂[mul ℝ ℝ; μ.toSignedMeasure])
  ∂[mul ℝ ℝ; ν.toSignedMeasure]`. -/
theorem mul_apply_eq_integral_swap (μ ν : RadonSignedMeasure M) {A : Set M}
    (hA : MeasurableSet A) :
    (μ * ν) A =
      ∫ᵛ t, (∫ᵛ s, A.indicator (1 : M → ℝ) (s * t)
          ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure])
        ∂[ContinuousLinearMap.mul ℝ ℝ; ν.toSignedMeasure] := by
  have hi (t : M) :
      ∫ᵛ s, A.indicator (1 : M → ℝ) (s * t) ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] =
        (∫ s, A.indicator (1 : M → ℝ) (s * t) ∂jPos μ) -
          (∫ s, A.indicator (1 : M → ℝ) (s * t) ∂jNeg μ) :=
    integral_signed μ fun _ _ ↦ integrable_indicator_mul_slice _ hA (measurable_mul_const t)
  have hI (ρ τ : Measure M) [IsFiniteMeasure ρ] [IsFiniteMeasure τ] :=
    (integrable_indicator_mul_prod ρ τ hA).integral_prod_right
  have hswap (ρ τ : Measure M) [IsFiniteMeasure ρ] [IsFiniteMeasure τ] :
      (ρ ∗ₘ τ).real A = ∫ t : M, ∫ s : M, A.indicator (1 : M → ℝ) (s * t) ∂ρ ∂τ := by
    rw [mconv_real_apply_eq_integral ρ τ hA,
      integral_integral_swap (integrable_indicator_mul_prod ρ τ hA)]
  simp_rw [hi]
  rw [integral_signed (f := fun t ↦ (∫ s, A.indicator (1 : M → ℝ) (s * t) ∂jPos μ) -
        (∫ s, A.indicator (1 : M → ℝ) (s * t) ∂jNeg μ)) ν fun τ _ ↦ (hI _ τ).sub (hI _ τ),
    integral_sub (hI _ _) (hI _ _), integral_sub (hI _ _) (hI _ _),
    mul_def, sub_apply, ofMeasure_apply hA, ofMeasure_apply hA, measureReal_add_apply,
    measureReal_add_apply]
  simp_rw [hswap _ _]; ring

private theorem mconv_comm_of_comm (h : ∀ g k : M, g * k = k * g) (ρ τ : Measure M)
    [IsFiniteMeasure ρ] [IsFiniteMeasure τ] : ρ ∗ₘ τ = τ ∗ₘ ρ :=
  Measure.ext_of_lintegral _ fun _ hf ↦ by
    rw [Measure.lintegral_mconv hf, Measure.lintegral_mconv hf,
      lintegral_lintegral_swap (by fun_prop)]
    simp_rw [h]

/-- **Commutativity of `RadonSignedMeasure M`**: when singletons are measurable, convolution on
`RadonSignedMeasure M` is commutative if and only if `M` is commutative. -/
theorem mul_comm_iff [MeasurableSingletonClass M] :
    (∀ μ ν : RadonSignedMeasure M, μ * ν = ν * μ) ↔ ∀ g h : M, g * h = h * g := by
  refine ⟨fun h g k ↦ ?_, fun h μ ν ↦ ?_⟩
  · have hgk := congrArg (fun τ : RadonSignedMeasure M ↦ τ {g * k}) (h (dirac g) (dirac k))
    rw [dirac_mul_dirac, dirac_mul_dirac, dirac_apply _ (measurableSet_singleton _),
      dirac_apply _ (measurableSet_singleton _)] at hgk
    by_contra hne
    rw [Set.indicator_of_mem (mem_singleton _) 1,
      Set.indicator_of_notMem (by simpa using Ne.symm hne) 1] at hgk
    exact one_ne_zero hgk
  · rw [mul_def, mul_def,
      ofMeasure_congr (by rw [mconv_comm_of_comm h, mconv_comm_of_comm h (jNeg μ)] :
        jPos μ ∗ₘ jPos ν + jNeg μ ∗ₘ jNeg ν = _),
      ofMeasure_congr (by rw [mconv_comm_of_comm h, mconv_comm_of_comm h (jNeg μ), add_comm] :
        jPos μ ∗ₘ jNeg ν + jNeg μ ∗ₘ jPos ν = _)]

end

end Convolution

section DiscreteContinuous
open scoped BanachLatticeAlgebra.Convolution

variable {α : Type*} [MeasurableSpace α]

/-- A signed measure `μ : RadonSignedMeasure α` is *continuous* (atomless) if `μ {x} = 0` for all
`x : α`. -/
def IsContinuous (μ : RadonSignedMeasure α) : Prop := ∀ x : α, μ {x} = 0

theorem isContinuous_def (μ : RadonSignedMeasure α) : μ.IsContinuous = ∀ x : α, μ {x} = 0 := by
  rfl

@[simp, grind =] theorem isContinuous_iff (μ : RadonSignedMeasure α) :
    μ.IsContinuous ↔ ∀ x : α, μ {x} = 0 := by exact Iff.rfl

theorem isContinuous_iff_isDiffuseSignedMeasure (μ : RadonSignedMeasure α) :
    μ.IsContinuous ↔ IsDiffuseSignedMeasure μ.toSignedMeasure := by
  rw [isContinuous_iff, isDiffuseSignedMeasure_iff]; rfl

/-- A signed measure `μ : RadonSignedMeasure α` is *discrete* (purely atomic) if its total
variation concentrates on a countable subset of `α`. -/
def IsDiscrete (μ : RadonSignedMeasure α) : Prop := IsPurelyAtomicSignedMeasure μ.toSignedMeasure

theorem isDiscrete_def (μ : RadonSignedMeasure α) :
    μ.IsDiscrete = IsPurelyAtomicSignedMeasure μ.toSignedMeasure := by rfl

@[simp, grind =] theorem isDiscrete_iff (μ : RadonSignedMeasure α) :
    μ.IsDiscrete ↔ ∃ S : Set α, S.Countable ∧ μ.toSignedMeasure.totalVariation Sᶜ = 0 := by
  rw [isDiscrete_def, isPurelyAtomicSignedMeasure_iff]

/-- Purely atomic / discrete component `μ_d` of `μ : RadonSignedMeasure α`. -/
def discretePart (μ : RadonSignedMeasure α) : RadonSignedMeasure α :=
  ofSignedMeasure μ.toSignedMeasure.atomicPart

/-- Continuous / atomless component `μ_c` of `μ : RadonSignedMeasure α`. -/
def continuousPart (μ : RadonSignedMeasure α) : RadonSignedMeasure α :=
  ofSignedMeasure μ.toSignedMeasure.diffusePart

theorem discretePart_def (μ : RadonSignedMeasure α) :
    μ.discretePart = ofSignedMeasure μ.toSignedMeasure.atomicPart := by rfl

theorem continuousPart_def (μ : RadonSignedMeasure α) :
    μ.continuousPart = ofSignedMeasure μ.toSignedMeasure.diffusePart := by rfl

/-- `μ.continuousPart` is continuous (atomless). -/
theorem isContinuous_continuousPart (μ : RadonSignedMeasure α) : μ.continuousPart.IsContinuous := by
  rw [isContinuous_iff_isDiffuseSignedMeasure, continuousPart_def, toSignedMeasure_ofSignedMeasure]
  exact SignedMeasure.isDiffuseSignedMeasure_diffusePart μ.toSignedMeasure

private lemma ofSignedMeasure_sub (a b : SignedMeasure α) :
    ofSignedMeasure (a - b) = ofSignedMeasure a - ofSignedMeasure b :=
  RadonSignedMeasure.ext (by simp)

/-- For `0 ≤ μ`, `μ.discretePart` is `ofMeasure` of the atomic part of `jPos μ`. -/
theorem discretePart_eq_ofMeasure_of_nonneg {μ : RadonSignedMeasure α} (hμ : 0 ≤ μ) :
    μ.discretePart = ofMeasure μ.toSignedMeasure.toJordanDecomposition.posPart.atomicPart := by
  have h0 : (jNeg μ).atomicPart = 0 := by
    rw [jNeg, negPart_eq_zero_of_nonneg hμ, Measure.atomicPart_def]; simp
  rw [discretePart_def, SignedMeasure.atomicPart_def, ofSignedMeasure_sub, ← ofMeasure_def,
    ← ofMeasure_def, ofMeasure_congr h0, ofMeasure_zero, sub_zero]

/-- For `0 ≤ μ`, `μ.continuousPart` is `ofMeasure` of the diffuse part of `jPos μ`. -/
theorem continuousPart_eq_ofMeasure_of_nonneg {μ : RadonSignedMeasure α} (hμ : 0 ≤ μ) :
    μ.continuousPart = ofMeasure μ.toSignedMeasure.toJordanDecomposition.posPart.diffusePart := by
  have h0 : (jNeg μ).diffusePart = 0 := by
    rw [jNeg, negPart_eq_zero_of_nonneg hμ, Measure.diffusePart_def]; simp
  rw [continuousPart_def, SignedMeasure.diffusePart_def, ofSignedMeasure_sub, ← ofMeasure_def,
    ← ofMeasure_def, ofMeasure_congr h0, ofMeasure_zero, sub_zero]

/-- Nonnegativity of `μ.discretePart` for `0 ≤ μ`. -/
theorem discretePart_nonneg_of_nonneg {μ : RadonSignedMeasure α} (hμ : 0 ≤ μ) :
    0 ≤ μ.discretePart := discretePart_eq_ofMeasure_of_nonneg hμ ▸ ofMeasure_nonneg _

/-- Nonnegativity of `μ.continuousPart` for `0 ≤ μ`. -/
theorem continuousPart_nonneg_of_nonneg {μ : RadonSignedMeasure α} (hμ : 0 ≤ μ) :
    0 ≤ μ.continuousPart := continuousPart_eq_ofMeasure_of_nonneg hμ ▸ ofMeasure_nonneg _

section SingletonDecomposition

variable [MeasurableSingletonClass α]

/-- **Discrete / continuous decomposition**: `μ.discretePart + μ.continuousPart = μ`. -/
theorem discretePart_add_continuousPart (μ : RadonSignedMeasure α) :
    μ.discretePart + μ.continuousPart = μ :=
  RadonSignedMeasure.ext <| by
    rw [toSignedMeasure_add, discretePart_def, continuousPart_def, toSignedMeasure_ofSignedMeasure,
      toSignedMeasure_ofSignedMeasure, SignedMeasure.atomicPart_add_diffusePart]

/-- `μ.discretePart` is discrete (purely atomic). -/
theorem isDiscrete_discretePart (μ : RadonSignedMeasure α) : μ.discretePart.IsDiscrete := by
  rw [isDiscrete_def, discretePart_def, toSignedMeasure_ofSignedMeasure]
  exact SignedMeasure.isPurelyAtomicSignedMeasure_atomicPart μ.toSignedMeasure

/-- Uniqueness of the discrete / continuous decomposition `μ_d + μ_c = μ`. -/
theorem eq_discretePart_and_continuousPart {μ μd μc : RadonSignedMeasure α}
    (hsum : μd + μc = μ) (hd : μd.IsDiscrete) (hc : μc.IsContinuous) :
    μd = μ.discretePart ∧ μc = μ.continuousPart := by
  obtain ⟨h1, h2⟩ := SignedMeasure.eq_atomicPart_and_diffusePart (congrArg toSignedMeasure hsum)
    (by rwa [← isDiscrete_def]) (by rwa [← isContinuous_iff_isDiffuseSignedMeasure])
  exact ⟨by rw [discretePart_def, ← h1, ofSignedMeasure_toSignedMeasure],
    by rw [continuousPart_def, ← h2, ofSignedMeasure_toSignedMeasure]⟩

/-- Explicit point-mass summation formula for the discrete part of `0 ≤ μ`:
`μ.discretePart s = ∑' x : α, s.indicator (fun y ↦ μ {y}) x` on every measurable set `s`. -/
theorem discretePart_apply_eq_tsum_of_nonneg {μ : RadonSignedMeasure α} (hμ : 0 ≤ μ)
    {s : Set α} (hs : MeasurableSet s) :
    μ.discretePart s = ∑' x : α, s.indicator (fun y ↦ μ {y}) x := by
  classical
  set ρ := jPos μ
  have hμ_eq : μ = ofMeasure ρ := eq_ofMeasure_posPart_of_nonneg hμ
  rw [discretePart_eq_ofMeasure_of_nonneg hμ, ofMeasure_apply hs, measureReal_def,
    Measure.atomicPart_eq_sum_dirac ρ, Measure.sum_apply _ hs]
  have hfin : (∑' x : Measure.positiveSingletons ρ,
      (ρ {(x : α)} • Measure.dirac (x : α)) s) ≠ ⊤ := by
    rw [← Measure.sum_apply _ hs, ← Measure.atomicPart_eq_sum_dirac]
    exact measure_ne_top ρ.atomicPart s
  have hterm (x : Measure.positiveSingletons ρ) :
      ((ρ {(x : α)} • Measure.dirac (x : α)) s).toReal =
        s.indicator (fun y ↦ μ {y}) (x : α) := by
    have hμx : μ {(x : α)} = (ρ {(x : α)}).toReal := by
      rw [hμ_eq, ofMeasure_apply (measurableSet_singleton _), measureReal_def]
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases hxs : (x : α) ∈ s <;> simp [hxs, hμx]
  rw [ENNReal.tsum_toReal_eq fun x ↦ ne_top_of_le_ne_top hfin (le_tsum _ x)]
  simp_rw [hterm, tsum_subtype (Measure.positiveSingletons ρ) fun x ↦ s.indicator (fun y ↦ μ {y}) x]
  refine tsum_congr fun x ↦ ?_
  by_cases hxP : x ∈ Measure.positiveSingletons ρ
  · simp [Set.indicator_of_mem hxP]
  · rw [Set.indicator_of_notMem hxP]; rw [Measure.mem_positiveSingletons_iff, not_not] at hxP
    have hμ0 : μ {x} = 0 := by rw [hμ_eq, ofMeasure_apply (measurableSet_singleton x),
      measureReal_def, hxP, ENNReal.toReal_zero]
    by_cases hxs : x ∈ s <;> simp [hxs, hμ0]

/-- A nonnegative measure `0 ≤ μ` is discrete if and only if it is reconstructed on every
measurable set `s` by summing its singleton masses `∑' x, s.indicator (fun y ↦ μ {y}) x`. -/
theorem isDiscrete_iff_eq_tsum_of_nonneg {μ : RadonSignedMeasure α} (hμ : 0 ≤ μ) :
    μ.IsDiscrete ↔ ∀ s : Set α, MeasurableSet s →
      μ s = ∑' x : α, s.indicator (fun y ↦ μ {y}) x := by
  refine ⟨fun hd s hs ↦ ?_, fun h ↦ ?_⟩
  · conv_lhs => rw [(eq_discretePart_and_continuousPart (add_zero μ) hd fun _ ↦ rfl).1]
    exact discretePart_apply_eq_tsum_of_nonneg hμ hs
  · exact (ext_measurable fun s hs ↦ (h s hs).trans
      (discretePart_apply_eq_tsum_of_nonneg hμ hs).symm).symm ▸ isDiscrete_discretePart μ

end SingletonDecomposition

section ContinuousConvolution

private theorem nullSingleton_jordan_of_isContinuous
    [MeasurableSingletonClass α] {μ : RadonSignedMeasure α} (hμ : μ.IsContinuous) :
    NullSingletonClass (jPos μ) ∧ NullSingletonClass (jNeg μ) := by
  have htot := (isDiffuseSignedMeasure_iff_nullSingletonClass_totalVariation μ.toSignedMeasure).mp
    ((isContinuous_iff_isDiffuseSignedMeasure μ).mp hμ)
  refine ⟨⟨fun g ↦ ?_⟩, ⟨fun g ↦ ?_⟩⟩ <;>
  · have h := htot.measure_singleton g
    simp only [SignedMeasure.totalVariation, FunLike.coe_add, Pi.add_apply, add_eq_zero,
      jPos, jNeg] at h ⊢
    first | exact h.1 | exact h.2

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSingletonClass G]

private theorem mconv_singleton_eq_zero_right (ρ τ : Measure G)
    [IsFiniteMeasure τ] [NullSingletonClass τ] (g : G) : (ρ ∗ₘ τ) {g} = 0 := by
  rw [← lintegral_indicator_one (measurableSet_singleton g),
    Measure.lintegral_mconv (measurable_one.indicator (measurableSet_singleton g))]
  have hpt (s : G) : (fun t : G ↦ ({g} : Set G).indicator (1 : G → ℝ≥0∞) (s * t)) =
      ({s⁻¹ * g} : Set G).indicator 1 := by
    ext t; classical simp [Set.indicator_apply, eq_inv_mul_iff_mul_eq]
  simp_rw [hpt, lintegral_indicator_one (measurableSet_singleton _), measure_singleton]; simp

private theorem mconv_singleton_eq_zero_left (ρ τ : Measure G) [IsFiniteMeasure ρ]
    [IsFiniteMeasure τ] [NullSingletonClass ρ] (g : G) : (ρ ∗ₘ τ) {g} = 0 := by
  have hmeas : Measurable (({g} : Set G).indicator (1 : G → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_singleton g)
  have hprod : Measurable (Function.uncurry
      fun s t : G ↦ ({g} : Set G).indicator (1 : G → ℝ≥0∞) (s * t)) :=
    hmeas.comp measurable_mul
  rw [← lintegral_indicator_one (measurableSet_singleton g), Measure.lintegral_mconv hmeas,
    lintegral_lintegral_swap hprod.aemeasurable]
  have hpt (t : G) : (fun s : G ↦ ({g} : Set G).indicator (1 : G → ℝ≥0∞) (s * t)) =
      ({g * t⁻¹} : Set G).indicator 1 := by
    ext s; classical simp [Set.indicator_apply, eq_mul_inv_iff_mul_eq]
  simp_rw [hpt, lintegral_indicator_one (measurableSet_singleton _), measure_singleton]; simp

/-- **Left ideal property of continuous measures**: on a measurable group `G`, if `ν` is
continuous (atomless), then `μ * ν` is continuous for every `μ : RadonSignedMeasure G`. -/
theorem IsContinuous.mul_left {ν : RadonSignedMeasure G} (hν : ν.IsContinuous)
    (μ : RadonSignedMeasure G) : (μ * ν).IsContinuous := by
  obtain ⟨_, _⟩ := nullSingleton_jordan_of_isContinuous hν; intro g
  rw [mul_def, sub_apply, ofMeasure_apply (measurableSet_singleton g),
    ofMeasure_apply (measurableSet_singleton g), measureReal_add_apply, measureReal_add_apply]
  simp [measureReal_def, mconv_singleton_eq_zero_right _ _ g]

/-- **Right ideal property of continuous measures**: on a measurable group `G`, if `μ` is
continuous (atomless), then `μ * ν` is continuous for every `ν : RadonSignedMeasure G`. -/
theorem IsContinuous.mul_right {μ : RadonSignedMeasure G} (hμ : μ.IsContinuous)
    (ν : RadonSignedMeasure G) : (μ * ν).IsContinuous := by
  obtain ⟨_, _⟩ := nullSingleton_jordan_of_isContinuous hμ; intro g
  rw [mul_def, sub_apply, ofMeasure_apply (measurableSet_singleton g),
    ofMeasure_apply (measurableSet_singleton g), measureReal_add_apply, measureReal_add_apply]
  simp [measureReal_def, mconv_singleton_eq_zero_left _ _ g]

/-- **Atomlessness of continuous convolution squares**: if `μ : RadonSignedMeasure G` is
continuous (`∀ g, μ {g} = 0`), then `μ * μ` is also continuous (`∀ g, (μ * μ) {g} = 0`). -/
theorem IsContinuous.mul_self {μ : RadonSignedMeasure G} (hμ : μ.IsContinuous) :
    (μ * μ).IsContinuous := hμ.mul_left μ

end ContinuousConvolution

end DiscreteContinuous

end MeasureTheory.RadonSignedMeasure

/-! ### Section 2: Group $L^1(G)$ Convolution Banach Lattice Algebra (`HaarL1Algebra`) -/

namespace MeasureTheory.Lp

/-- Every real $L^1(\mu)$ space carries an abstract `L`-norm (`‖f + g‖ = ‖f‖ + ‖g‖` for
`0 ≤ f, g`). -/
theorem instOneHasALNorm {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    HasALNorm (Lp ℝ 1 μ) :=
  ⟨fun f g hf hg ↦ by
    simp_rw [L1.norm_eq_integral_norm]
    rw [← integral_add (L1.integrable_coeFn f).norm (L1.integrable_coeFn g).norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f g, (Lp.coeFn_nonneg f).mpr hf, (Lp.coeFn_nonneg g).mpr hg]
      with x hadd hfx hgx
    simp only [hadd, Pi.add_apply, Real.norm_eq_abs, Pi.zero_apply] at hfx hgx ⊢
    rw [abs_of_nonneg (add_nonneg hfx hgx), abs_of_nonneg hfx, abs_of_nonneg hgx]⟩

scoped[BanachLatticeAlgebra.Convolution] attribute [instance] MeasureTheory.Lp.instOneHasALNorm

end MeasureTheory.Lp

namespace MeasureTheory

/-- The group $L^1(G)$ convolution Banach lattice algebra of a locally compact topological group
`G`, realized as the closed band of signed measures in `MeasureTheory.RadonSignedMeasure G` whose
total variation is absolutely continuous with respect to left Haar measure `Measure.haar`. -/
@[ext]
structure HaarL1Algebra (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] where
  /-- Underlying signed measure in `RadonSignedMeasure G`. -/
  toRadonSignedMeasure : RadonSignedMeasure G
  /-- Absolute continuity of total variation with respect to left Haar measure. -/
  absolutelyContinuous' :
    toRadonSignedMeasure.toSignedMeasure.totalVariation ≪ Measure.haar (G := G)

namespace HaarL1Algebra

open scoped BanachLatticeAlgebra.Convolution

section BanachLattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]

/-- `toRadonSignedMeasure` is injective. -/
theorem toRadonSignedMeasure_injective :
    Function.Injective (toRadonSignedMeasure (G := G)) := fun _ _ ↦ HaarL1Algebra.ext

private theorem ac_iff_forall_null (μ : RadonSignedMeasure G) :
    μ.toSignedMeasure.totalVariation ≪ Measure.haar (G := G) ↔
      ∀ s : Set G, MeasurableSet s → Measure.haar s = 0 → μ s = 0 := by
  have h1 := SignedMeasure.absolutelyContinuous_ennreal_iff μ.toSignedMeasure
    (Measure.haar (G := G)).toENNRealVectorMeasure
  rw [VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at h1; rw [← h1]
  exact ⟨fun h s hs h0 ↦ h (by rwa [Measure.toENNRealVectorMeasure_apply_measurable hs]),
    fun h ↦ VectorMeasure.AbsolutelyContinuous.mk fun s hs h0 ↦
      h s hs (by rwa [Measure.toENNRealVectorMeasure_apply_measurable hs] at h0)⟩

private theorem ac_of_abs_le {μ ν : RadonSignedMeasure G} (hle : |ν| ≤ |μ|)
    (hμ : μ.toSignedMeasure.totalVariation ≪ Measure.haar (G := G)) :
    ν.toSignedMeasure.totalVariation ≪ Measure.haar (G := G) :=
  Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    have hμs : |μ| s = 0 := by
      rw [RadonSignedMeasure.abs_eq_totalVariation, RadonSignedMeasure.ofMeasure_apply hs,
        measureReal_def, hμ h0, ENNReal.toReal_zero]
    have hν0 : |ν| s = 0 := le_antisymm (hμs ▸ RadonSignedMeasure.le_iff.mp hle s hs)
      (RadonSignedMeasure.nonneg_iff.mp (abs_nonneg ν) s hs)
    rwa [RadonSignedMeasure.abs_eq_totalVariation, RadonSignedMeasure.ofMeasure_apply hs,
      measureReal_eq_zero_iff (measure_ne_top _ _)] at hν0

private theorem ac_add {μ ν : RadonSignedMeasure G}
    (hμ : μ.toSignedMeasure.totalVariation ≪ Measure.haar (G := G))
    (hν : ν.toSignedMeasure.totalVariation ≪ Measure.haar (G := G)) :
    (μ + ν).toSignedMeasure.totalVariation ≪ Measure.haar (G := G) :=
  (ac_iff_forall_null _).mpr fun s hs h0 ↦ by
    rw [RadonSignedMeasure.add_apply, (ac_iff_forall_null μ).mp hμ s hs h0,
      (ac_iff_forall_null ν).mp hν s hs h0, add_zero]

private theorem ac_neg {μ : RadonSignedMeasure G}
    (hμ : μ.toSignedMeasure.totalVariation ≪ Measure.haar (G := G)) :
    (-μ).toSignedMeasure.totalVariation ≪ Measure.haar (G := G) :=
  ac_of_abs_le (abs_neg μ).le hμ

private theorem ac_smul (c : ℝ) {μ : RadonSignedMeasure G}
    (hμ : μ.toSignedMeasure.totalVariation ≪ Measure.haar (G := G)) :
    (c • μ).toSignedMeasure.totalVariation ≪ Measure.haar (G := G) :=
  (ac_iff_forall_null _).mpr fun s hs h0 ↦ by
    rw [RadonSignedMeasure.smul_apply, (ac_iff_forall_null μ).mp hμ s hs h0, mul_zero]

private theorem ac_sup {μ ν : RadonSignedMeasure G}
    (hμ : μ.toSignedMeasure.totalVariation ≪ Measure.haar (G := G))
    (hν : ν.toSignedMeasure.totalVariation ≪ Measure.haar (G := G)) :
    (μ ⊔ ν).toSignedMeasure.totalVariation ≪ Measure.haar (G := G) := by
  have habs : |μ ⊔ ν| ≤ |(|μ| + |ν|)| := by
    rw [abs_of_nonneg (add_nonneg (abs_nonneg μ) (abs_nonneg ν))]
    exact sup_le (sup_le ((le_abs_self μ).trans (le_add_of_nonneg_right (abs_nonneg ν)))
      ((le_abs_self ν).trans (le_add_of_nonneg_left (abs_nonneg μ))))
      ((neg_le_neg le_sup_left).trans
        ((neg_le_abs μ).trans (le_add_of_nonneg_right (abs_nonneg ν))))
  exact ac_of_abs_le habs
    (ac_add (ac_of_abs_le (abs_abs μ).le hμ) (ac_of_abs_le (abs_abs ν).le hν))

private theorem ac_inf {μ ν : RadonSignedMeasure G}
    (hμ : μ.toSignedMeasure.totalVariation ≪ Measure.haar (G := G))
    (hν : ν.toSignedMeasure.totalVariation ≪ Measure.haar (G := G)) :
    (μ ⊓ ν).toSignedMeasure.totalVariation ≪ Measure.haar (G := G) := by
  rw [← neg_neg (μ ⊓ ν), neg_inf]; exact ac_neg (ac_sup (ac_neg hμ) (ac_neg hν))

/-- Construct an element of `HaarL1Algebra G` from a finite positive measure absolutely continuous
with respect to left Haar measure. -/
def ofMeasureAc (ρ : Measure G) [IsFiniteMeasure ρ] (hρ : ρ ≪ Measure.haar (G := G)) :
    HaarL1Algebra G :=
  ⟨RadonSignedMeasure.ofMeasure ρ, (ac_iff_forall_null _).mpr fun s hs h0 ↦ by
    rw [RadonSignedMeasure.ofMeasure_apply hs, measureReal_def, hρ h0, ENNReal.toReal_zero]⟩

theorem ofMeasureAc_def (ρ : Measure G) [IsFiniteMeasure ρ] (hρ : ρ ≪ Measure.haar (G := G)) :
    (ofMeasureAc ρ hρ).toRadonSignedMeasure = RadonSignedMeasure.ofMeasure ρ := by rw [ofMeasureAc]

/-- `HaarL1Algebra G` is a normed additive commutative group under total variation. -/
instance instNormedAddCommGroup : NormedAddCommGroup (HaarL1Algebra G) :=
  { zero := ⟨0, by exact (ac_iff_forall_null _).mpr fun _ _ _ ↦ rfl⟩,
    add := fun x y ↦ ⟨x.1 + y.1, by exact ac_add x.2 y.2⟩,
    neg := fun x ↦ ⟨-x.1, by exact ac_neg x.2⟩,
    sub := fun x y ↦ ⟨x.1 - y.1, by rw [sub_eq_add_neg]; exact ac_add x.2 (ac_neg y.2)⟩,
    nsmul := fun n x ↦ ⟨n • x.1, by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact ac_smul _ x.2⟩,
    zsmul := fun z x ↦ ⟨z • x.1, by rw [← Int.cast_smul_eq_zsmul ℝ]; exact ac_smul _ x.2⟩,
    add_assoc := fun _ _ _ ↦ HaarL1Algebra.ext (add_assoc _ _ _),
    zero_add := fun _ ↦ HaarL1Algebra.ext (zero_add _),
    add_zero := fun _ ↦ HaarL1Algebra.ext (add_zero _),
    nsmul_zero := fun _ ↦ HaarL1Algebra.ext (zero_nsmul _),
    nsmul_succ := fun _ _ ↦ HaarL1Algebra.ext (succ_nsmul _ _),
    neg_add_cancel := fun _ ↦ HaarL1Algebra.ext (neg_add_cancel _),
    zsmul_zero' := fun _ ↦ HaarL1Algebra.ext (SubNegMonoid.zsmul_zero' _),
    zsmul_succ' := fun _ _ ↦ HaarL1Algebra.ext (SubNegMonoid.zsmul_succ' _ _),
    zsmul_neg' := fun _ _ ↦ HaarL1Algebra.ext (SubNegMonoid.zsmul_neg' _ _),
    add_comm := fun _ _ ↦ HaarL1Algebra.ext (add_comm _ _),
    sub_eq_add_neg := fun _ _ ↦ HaarL1Algebra.ext (sub_eq_add_neg _ _),
    norm := fun x ↦ ‖x.1‖, dist := fun x y ↦ dist x.1 y.1, dist_self := fun x ↦ dist_self x.1,
    dist_comm := fun x y ↦ dist_comm x.1 y.1,
    dist_triangle := fun x y z ↦ dist_triangle x.1 y.1 z.1,
    dist_eq := fun x y ↦ NormedAddCommGroup.dist_eq x.1 y.1,
    eq_of_dist_eq_zero := fun h ↦ HaarL1Algebra.ext (eq_of_dist_eq_zero h) }

/-- Default inhabitant `0` of `HaarL1Algebra G`. -/
instance instInhabited : Inhabited (HaarL1Algebra G) := ⟨0⟩

/-- Real normed-space structure on `HaarL1Algebra G`. -/
instance instNormedSpace : NormedSpace ℝ (HaarL1Algebra G) :=
  { smul := fun c x ↦ ⟨c • x.1, by exact ac_smul c x.2⟩,
    one_smul := fun x ↦ HaarL1Algebra.ext (one_smul ℝ x.1),
    mul_smul := fun a b x ↦ HaarL1Algebra.ext (mul_smul a b x.1),
    smul_zero := fun a ↦ HaarL1Algebra.ext (smul_zero a),
    smul_add := fun a x y ↦ HaarL1Algebra.ext (smul_add a x.1 y.1),
    add_smul := fun a b x ↦ HaarL1Algebra.ext (add_smul a b x.1),
    zero_smul := fun x ↦ HaarL1Algebra.ext (zero_smul ℝ x.1),
    norm_smul_le := fun c x ↦ norm_smul_le c x.1 }

@[simp, grind =] theorem toRadonSignedMeasure_zero :
    (0 : HaarL1Algebra G).toRadonSignedMeasure = 0 := by rfl

@[simp, grind =] theorem toRadonSignedMeasure_add (x y : HaarL1Algebra G) :
    (x + y).toRadonSignedMeasure = x.toRadonSignedMeasure + y.toRadonSignedMeasure := by rfl

@[simp, grind =] theorem toRadonSignedMeasure_neg (x : HaarL1Algebra G) :
    (-x).toRadonSignedMeasure = -x.toRadonSignedMeasure := by rfl

@[simp, grind =] theorem toRadonSignedMeasure_sub (x y : HaarL1Algebra G) :
    (x - y).toRadonSignedMeasure = x.toRadonSignedMeasure - y.toRadonSignedMeasure := by rfl

@[simp, grind =] theorem toRadonSignedMeasure_smul (c : ℝ) (x : HaarL1Algebra G) :
    (c • x).toRadonSignedMeasure = c • x.toRadonSignedMeasure := by rfl

@[simp, grind =] theorem norm_toRadonSignedMeasure (x : HaarL1Algebra G) :
    ‖x.toRadonSignedMeasure‖ = ‖x‖ := by rfl

/-- `HaarL1Algebra G` is a complete Banach space (closed subspace of `RadonSignedMeasure G`). -/
instance instCompleteSpace : CompleteSpace (HaarL1Algebra G) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hiso : Isometry (toRadonSignedMeasure (G := G)) := Isometry.of_dist_eq fun _ _ ↦ rfl
  obtain ⟨μ, hμ⟩ := cauchySeq_tendsto_of_complete (hiso.uniformContinuous.comp_cauchySeq hu)
  refine ⟨⟨μ, (ac_iff_forall_null μ).mpr fun s hs h0 ↦ ?_⟩,
    by rw [Metric.tendsto_atTop] at hμ ⊢; exact hμ⟩
  have hcont : Continuous (fun ν : RadonSignedMeasure G ↦ ν s) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun ν₁ ν₂ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← RadonSignedMeasure.sub_apply]
      exact RadonSignedMeasure.abs_apply_le_norm (ν₁ - ν₂) s).continuous
  have htend : Tendsto (fun n ↦ (u n).1 s) atTop (𝓝 (μ s)) := (hcont.tendsto μ).comp hμ
  rw [show (fun n ↦ (u n).1 s) = fun _ ↦ (0 : ℝ) from
    funext fun n ↦ (ac_iff_forall_null (u n).1).mp (u n).2 s hs h0] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Setwise partial order on `HaarL1Algebra G` inherited from `RadonSignedMeasure G`. -/
instance instPartialOrder : PartialOrder (HaarL1Algebra G) :=
  { le := fun x y ↦ x.1 ≤ y.1, le_refl := fun x ↦ le_refl x.1, le_trans := fun _ _ _ ↦ le_trans,
    le_antisymm := fun _ _ h₁ h₂ ↦ HaarL1Algebra.ext (le_antisymm h₁ h₂) }

theorem le_iff {x y : HaarL1Algebra G} :
    x ≤ y ↔ x.toRadonSignedMeasure ≤ y.toRadonSignedMeasure := Iff.rfl

theorem nonneg_iff {x : HaarL1Algebra G} : 0 ≤ x ↔ 0 ≤ x.toRadonSignedMeasure := Iff.rfl

/-- Vector-lattice structure on `HaarL1Algebra G` as an order ideal of `RadonSignedMeasure G`. -/
instance instLattice : Lattice (HaarL1Algebra G) :=
  { sup := fun x y ↦ ⟨x.1 ⊔ y.1, by exact ac_sup x.2 y.2⟩,
    le_sup_left := fun x y ↦ le_sup_left (a := x.1) (b := y.1),
    le_sup_right := fun x y ↦ le_sup_right (a := x.1) (b := y.1),
    sup_le := fun _ _ _ h₁ h₂ ↦ sup_le (α := RadonSignedMeasure G) h₁ h₂,
    inf := fun x y ↦ ⟨x.1 ⊓ y.1, by exact ac_inf x.2 y.2⟩,
    inf_le_left := fun x y ↦ inf_le_left (a := x.1) (b := y.1),
    inf_le_right := fun x y ↦ inf_le_right (a := x.1) (b := y.1),
    le_inf := fun _ _ _ h₁ h₂ ↦ le_inf (α := RadonSignedMeasure G) h₁ h₂ }

@[simp, grind =] theorem toRadonSignedMeasure_sup (x y : HaarL1Algebra G) :
    (x ⊔ y).toRadonSignedMeasure = x.toRadonSignedMeasure ⊔ y.toRadonSignedMeasure := by rfl

@[simp, grind =] theorem toRadonSignedMeasure_inf (x y : HaarL1Algebra G) :
    (x ⊓ y).toRadonSignedMeasure = x.toRadonSignedMeasure ⊓ y.toRadonSignedMeasure := by rfl

@[simp, grind =] theorem toRadonSignedMeasure_abs (x : HaarL1Algebra G) :
    |x|.toRadonSignedMeasure = |x.toRadonSignedMeasure| := by rfl

private theorem posPart_sub_negPart_eq (x : HaarL1Algebra G) : (x ⊔ 0) - ((-x) ⊔ 0) = x :=
  HaarL1Algebra.ext <| by
    rw [toRadonSignedMeasure_sub, toRadonSignedMeasure_sup, toRadonSignedMeasure_sup,
      toRadonSignedMeasure_neg, toRadonSignedMeasure_zero, RadonSignedMeasure.sup_zero_eq_posPart,
      ← RadonSignedMeasure.negPart_eq_neg_sup_zero, RadonSignedMeasure.posPart_sub_negPart]

/-- Ordered additive monoid structure on `HaarL1Algebra G`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (HaarL1Algebra G) where
  add_le_add_left x y h z :=
    IsOrderedAddMonoid.add_le_add_left (α := RadonSignedMeasure G) x.1 y.1 h z.1

/-- Nonnegative scalar monotonicity on `HaarL1Algebra G`. -/
instance instPosSMulMono : PosSMulMono ℝ (HaarL1Algebra G) where
  smul_le_smul_of_nonneg_left a hc x y h :=
    show a • x.1 ≤ a • y.1 from smul_le_smul_of_nonneg_left h hc

/-- Solid norm on `HaarL1Algebra G`. -/
instance instHasSolidNorm : HasSolidNorm (HaarL1Algebra G) :=
  ⟨fun _ _ h ↦ HasSolidNorm.solid (α := RadonSignedMeasure G) h⟩

/-- Abstract `L`-norm on `HaarL1Algebra G`. -/
instance instHasALNorm : HasALNorm (HaarL1Algebra G) :=
  ⟨fun _ _ hx hy ↦ HasALNorm.norm_add_eq_add (E := RadonSignedMeasure G) hx hy⟩

/-- Embed `f : Lp ℝ 1 (Measure.haar)` into `HaarL1Algebra G` as the signed measure `f · haar`. -/
def ofLp (f : Lp ℝ 1 (Measure.haar (G := G))) : HaarL1Algebra G :=
  ⟨RadonSignedMeasure.ofSignedMeasure (measureIotaLp Measure.haar f), by
    have h1 := SignedMeasure.absolutelyContinuous_ennreal_iff
      (measureIotaLp (Measure.haar (G := G)) f) (Measure.haar (G := G)).toENNRealVectorMeasure
    rw [VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at h1
    rw [RadonSignedMeasure.toSignedMeasure_ofSignedMeasure]
    exact h1.mp (measureIota_absolutelyContinuous (Measure.haar (G := G)) f)⟩

theorem ofLp_def (f : Lp ℝ 1 (Measure.haar (G := G))) :
    (ofLp f).toRadonSignedMeasure =
      RadonSignedMeasure.ofSignedMeasure (measureIotaLp Measure.haar f) := by rw [ofLp]

/-- `ofLp` preserves addition. -/
theorem ofLp_add (f g : Lp ℝ 1 (Measure.haar (G := G))) : ofLp (f + g) = ofLp f + ofLp g :=
  HaarL1Algebra.ext <| RadonSignedMeasure.ext <| by simp only [toRadonSignedMeasure_add, ofLp_def,
    RadonSignedMeasure.toSignedMeasure_add, RadonSignedMeasure.toSignedMeasure_ofSignedMeasure,
    map_add]

/-- `ofLp` preserves scalar multiplication. -/
theorem ofLp_smul (c : ℝ) (f : Lp ℝ 1 (Measure.haar (G := G))) : ofLp (c • f) = c • ofLp f :=
  HaarL1Algebra.ext <| RadonSignedMeasure.ext <| by simp only [toRadonSignedMeasure_smul, ofLp_def,
    RadonSignedMeasure.toSignedMeasure_smul, RadonSignedMeasure.toSignedMeasure_ofSignedMeasure,
    map_smul]

/-- `ofLp` preserves subtraction. -/
theorem ofLp_sub (f g : Lp ℝ 1 (Measure.haar (G := G))) : ofLp (f - g) = ofLp f - ofLp g := by
  rw [sub_eq_add_neg, ofLp_add, ← neg_one_smul ℝ g, ofLp_smul, neg_one_smul, ← sub_eq_add_neg]

/-- `ofLp` preserves norms (`‖ofLp f‖ = ‖f‖`). -/
@[simp, grind =] theorem norm_ofLp (f : Lp ℝ 1 (Measure.haar (G := G))) : ‖ofLp f‖ = ‖f‖ := by
  change ‖(ofLp f).toRadonSignedMeasure‖ = ‖f‖
  rw [ofLp_def, RadonSignedMeasure.norm_ofSignedMeasure, radonNorm_measureIotaLp]

/-- `ofLp` preserves and reflects nonnegativity (`0 ≤ ofLp f ↔ 0 ≤ f`). -/
@[simp, grind =] theorem ofLp_nonneg_iff {f : Lp ℝ 1 (Measure.haar (G := G))} :
    0 ≤ ofLp f ↔ 0 ≤ f := by
  rw [nonneg_iff, RadonSignedMeasure.nonneg_iff, ← Lp.coeFn_nonneg]
  have hf_int := L1.integrable_coeFn f
  refine ⟨fun h ↦ ae_nonneg_of_forall_setIntegral_nonneg hf_int fun s hs _ ↦ ?_, fun hf s hs ↦ ?_⟩
  · have hs' := h s hs
    rwa [ofLp_def, RadonSignedMeasure.ofSignedMeasure_apply, measureIotaLp_apply,
      measureIota_apply hf_int hs] at hs'
  · rw [ofLp_def, RadonSignedMeasure.ofSignedMeasure_apply, measureIotaLp_apply,
      measureIota_apply hf_int hs]
    exact setIntegral_nonneg_ae hs (hf.mono fun _ hx _ ↦ hx)

/-- `ofLp` is an order embedding (`ofLp f ≤ ofLp g ↔ f ≤ g`). -/
@[simp, grind =] theorem ofLp_le_iff {f g : Lp ℝ 1 (Measure.haar (G := G))} :
    ofLp f ≤ ofLp g ↔ f ≤ g := by rw [← sub_nonneg, ← ofLp_sub, ofLp_nonneg_iff, sub_nonneg]

end BanachLattice

section LpEquiv

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SigmaFinite (Measure.haar (G := G))]

/-- Extract the Radon–Nikodym density in `Lp ℝ 1 (Measure.haar)` of `x : HaarL1Algebra G`. -/
def toLp (x : HaarL1Algebra G) : Lp ℝ 1 (Measure.haar (G := G)) :=
  measurePiLp Measure.haar x.toRadonSignedMeasure.toSignedMeasure

theorem toLp_def (x : HaarL1Algebra G) :
    toLp x = measurePiLp Measure.haar x.toRadonSignedMeasure.toSignedMeasure := by rw [toLp]

@[simp, grind =] theorem toLp_ofLp (f : Lp ℝ 1 (Measure.haar (G := G))) : toLp (ofLp f) = f := by
  rw [toLp_def, ofLp_def, RadonSignedMeasure.toSignedMeasure_ofSignedMeasure,
    measurePiLp_measureIotaLp]

@[simp, grind =] theorem ofLp_toLp (x : HaarL1Algebra G) : ofLp (toLp x) = x := by
  refine HaarL1Algebra.ext (RadonSignedMeasure.ext ?_)
  rw [ofLp_def, toLp_def, RadonSignedMeasure.toSignedMeasure_ofSignedMeasure]
  have h1 := SignedMeasure.absolutelyContinuous_ennreal_iff x.1.toSignedMeasure
    (Measure.haar (G := G)).toENNRealVectorMeasure
  rw [VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at h1
  have hae : (measurePiLp (Measure.haar (G := G)) x.1.toSignedMeasure : G → ℝ) =ᵐ[Measure.haar]
      x.1.toSignedMeasure.rnDeriv Measure.haar :=
    Integrable.coeFn_toL1 (x.1.toSignedMeasure.integrable_measurePiFn _)
  change (Measure.haar (G := G)).withDensityᵥ (measurePiLp Measure.haar x.1.toSignedMeasure) =
    x.1.toSignedMeasure
  rw [WithDensityᵥEq.congr_ae hae]
  exact SignedMeasure.withDensityᵥ_rnDeriv_eq x.1.toSignedMeasure Measure.haar (h1.mpr x.2)

/-- **Radon–Nikodym $L^1$–measure equivalence**: `MeasureTheory.Lp ℝ 1 (Measure.haar)` is
`ℝ`-linearly isometric to `HaarL1Algebra G`. -/
def equivLp : Lp ℝ 1 (Measure.haar (G := G)) ≃ₗᵢ[ℝ] HaarL1Algebra G :=
  { toFun := ofLp, invFun := toLp, left_inv := toLp_ofLp, right_inv := ofLp_toLp,
    map_add' := ofLp_add, map_smul' := ofLp_smul, norm_map' := norm_ofLp }

@[simp, grind =] theorem equivLp_apply (f : Lp ℝ 1 (Measure.haar (G := G))) :
    equivLp f = ofLp f := by rw [equivLp]; rfl

@[simp, grind =] theorem equivLp_symm_apply (x : HaarL1Algebra G) :
    equivLp.symm x = toLp x := by rw [equivLp]; rfl

/-- `equivLp` preserves and reflects nonnegativity (`0 ≤ equivLp f ↔ 0 ≤ f`). -/
@[grind =] theorem equivLp_nonneg_iff {f : Lp ℝ 1 (Measure.haar (G := G))} :
    0 ≤ equivLp f ↔ 0 ≤ f := by rw [equivLp_apply, ofLp_nonneg_iff]

/-- `equivLp` is an order isomorphism (`equivLp f ≤ equivLp g ↔ f ≤ g`). -/
@[grind =] theorem equivLp_le_iff {f g : Lp ℝ 1 (Measure.haar (G := G))} :
    equivLp f ≤ equivLp g ↔ f ≤ g := by rw [equivLp_apply, equivLp_apply, ofLp_le_iff]

end LpEquiv

section Mul

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [MeasurableMul₂ G]

private theorem ac_mul_right (μ : RadonSignedMeasure G) (y : HaarL1Algebra G) :
    (μ * y.toRadonSignedMeasure).toSignedMeasure.totalVariation ≪ Measure.haar (G := G) := by
  obtain ⟨hyp, hyn⟩ :=
    (SignedMeasure.totalVariation_absolutelyContinuous_iff _ _).mp y.absolutelyContinuous'
  have hm (ξ : Measure G) [IsFiniteMeasure ξ] {ν} [IsFiniteMeasure ν] (hν : ν ≪ Measure.haar) :=
    Measure.mconv_absolutelyContinuous (μ := ξ) hν
  refine (ac_iff_forall_null _).mpr fun s hs h0 ↦ ?_
  rw [RadonSignedMeasure.mul_def, RadonSignedMeasure.sub_apply,
    RadonSignedMeasure.ofMeasure_apply hs, RadonSignedMeasure.ofMeasure_apply hs,
    measureReal_add_apply, measureReal_add_apply]
  simp [measureReal_def, hm _ hyp h0, hm _ hyn h0]

/-- Convolution multiplication on `HaarL1Algebra G`, restricted from `RadonSignedMeasure G`. -/
instance instMul : Mul (HaarL1Algebra G) := ⟨fun x y ↦ ⟨x.1 * y.1, by exact ac_mul_right x.1 y⟩⟩

@[simp, grind =] theorem toRadonSignedMeasure_mul (x y : HaarL1Algebra G) :
    (x * y).toRadonSignedMeasure = x.toRadonSignedMeasure * y.toRadonSignedMeasure := by rfl

/-- `HaarL1Algebra G` is a non-unital Banach algebra under group measure convolution. -/
instance instNonUnitalNormedRing : NonUnitalNormedRing (HaarL1Algebra G) :=
  { instNormedAddCommGroup with
    mul := (· * ·), mul_assoc := fun a b c ↦ HaarL1Algebra.ext (mul_assoc a.1 b.1 c.1),
    zero_mul := fun a ↦ HaarL1Algebra.ext (zero_mul a.1),
    mul_zero := fun a ↦ HaarL1Algebra.ext (mul_zero a.1),
    left_distrib := fun a b c ↦ HaarL1Algebra.ext (left_distrib a.1 b.1 c.1),
    right_distrib := fun a b c ↦ HaarL1Algebra.ext (right_distrib a.1 b.1 c.1),
    norm_mul_le := fun a b ↦ norm_mul_le a.1 b.1 }

/-- Associativity of real scalar multiplication with convolution on `HaarL1Algebra G`. -/
instance instIsScalarTower : IsScalarTower ℝ (HaarL1Algebra G) (HaarL1Algebra G) :=
  ⟨fun c x y ↦ HaarL1Algebra.ext (smul_mul_assoc c x.1 y.1)⟩

/-- Commutativity of real scalar multiplication with right convolution on `HaarL1Algebra G`. -/
instance instSMulCommClass : SMulCommClass ℝ (HaarL1Algebra G) (HaarL1Algebra G) :=
  ⟨fun c x y ↦ HaarL1Algebra.ext (mul_smul_comm c x.1 y.1).symm⟩

/-- `HaarL1Algebra G` is a Banach lattice algebra: products of nonnegative elements are
nonnegative. -/
instance instIsLatticeOrderedRing : IsLatticeOrderedRing (HaarL1Algebra G) :=
  ⟨fun _ _ hx hy ↦ IsLatticeOrderedRing.mul_nonneg (A := RadonSignedMeasure G) hx hy⟩

end Mul

section ConvolutionIntegral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [MeasurableMul₂ G]
  [SigmaFinite (Measure.haar (G := G))]

/-- **Radon–Nikodym convolution density formula**: for `0 ≤ x` and `0 ≤ y` in `HaarL1Algebra G`,
the `L^1` density `toLp (x * y)` equals `(ν₁.rnDeriv haar ⋆ₘₗ[haar] ν₂.rnDeriv haar).toReal`
almost everywhere with respect to left Haar measure. -/
theorem toLp_mul_ae_of_nonneg {x y : HaarL1Algebra G} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (toLp (x * y) : G → ℝ) =ᵐ[Measure.haar (G := G)] fun g ↦
      (((x.toRadonSignedMeasure.toSignedMeasure.toJordanDecomposition.posPart.rnDeriv
          (Measure.haar (G := G)) ⋆ₘₗ[Measure.haar (G := G)]
        y.toRadonSignedMeasure.toSignedMeasure.toJordanDecomposition.posPart.rnDeriv
          (Measure.haar (G := G))) g)).toReal := by
  let μH := Measure.haar (G := G)
  let p₁ := x.1.toSignedMeasure.toJordanDecomposition.posPart
  let p₂ := y.1.toSignedMeasure.toJordanDecomposition.posPart
  have hν₁ := ((SignedMeasure.totalVariation_absolutelyContinuous_iff _ _).mp x.2).1
  have hν₂ := ((SignedMeasure.totalVariation_absolutelyContinuous_iff _ _).mp y.2).1
  have hxy_eq : (x * y).1 = RadonSignedMeasure.ofMeasure (p₁ ∗ₘ p₂) :=
    calc (x * y).1 = x.1 * y.1 := rfl
      _ = RadonSignedMeasure.ofMeasure p₁ * RadonSignedMeasure.ofMeasure p₂ :=
          congrArg₂ (· * ·) (RadonSignedMeasure.eq_ofMeasure_posPart_of_nonneg hx)
            (RadonSignedMeasure.eq_ofMeasure_posPart_of_nonneg hy)
      _ = _ := RadonSignedMeasure.ofMeasure_mul_ofMeasure _ _
  have hjd : (x * y).1.toSignedMeasure.toJordanDecomposition =
      ⟨p₁ ∗ₘ p₂, 0, Measure.MutuallySingular.zero_right⟩ := by
    rw [hxy_eq, RadonSignedMeasure.ofMeasure_def,
      RadonSignedMeasure.toSignedMeasure_ofSignedMeasure]
    exact SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  have hrn : (x * y).1.toSignedMeasure.rnDeriv μH =ᵐ[μH]
      fun g ↦ ((p₁ ∗ₘ p₂).rnDeriv μH g).toReal := by
    filter_upwards [Measure.rnDeriv_zero μH] with g hg0
    rw [SignedMeasure.rnDeriv_def, hjd]; simp [hg0]
  filter_upwards [Integrable.coeFn_toL1 ((x * y).1.toSignedMeasure.integrable_measurePiFn μH), hrn,
    rnDeriv_mconv (μ := μH) hν₁ hν₂] with g hcoeg hrng hmconv
  exact hcoeg.trans (hrng.trans (congrArg ENNReal.toReal hmconv))

private def mulInvMeasEquiv : G × G ≃ᵐ G × G :=
  { toFun := fun p ↦ (p.1 * p.2, p.2⁻¹), invFun := fun q ↦ (q.1 * q.2, q.2⁻¹),
    left_inv := fun p ↦ by simp, right_inv := fun q ↦ by simp,
    measurable_toFun := (measurable_fst.mul measurable_snd).prodMk measurable_snd.inv,
    measurable_invFun := (measurable_fst.mul measurable_snd).prodMk measurable_snd.inv }

private theorem measurePreserving_mulInvMeasEquiv :
    MeasurePreserving (mulInvMeasEquiv (G := G))
      ((Measure.haar (G := G)).prod Measure.haar) ((Measure.haar (G := G)).prod Measure.haar) :=
  ⟨(mulInvMeasEquiv (G := G)).measurable, by
    simpa [Function.comp_def, mulInvMeasEquiv] using ((measurePreserving_mul_prod_inv
      (Measure.haar (G := G)) (Measure.haar (G := G))).comp Measure.measurePreserving_swap).map_eq⟩

/-- For `x, y : HaarL1Algebra G`, `h ↦ toLp x (g * h) * toLp y h⁻¹` is Haar-integrable for
almost every `g : G`. -/
theorem ae_integrable_toLp_mul (x y : HaarL1Algebra G) :
    ∀ᵐ g ∂Measure.haar (G := G),
      Integrable (fun h : G ↦ (toLp x : G → ℝ) (g * h) * (toLp y : G → ℝ) h⁻¹)
        (Measure.haar (G := G)) := by
  have hint : Integrable (fun q : G × G ↦ (toLp x : G → ℝ) q.1 * (toLp y : G → ℝ) q.2)
      ((Measure.haar (G := G)).prod Measure.haar) :=
    (L1.integrable_coeFn (toLp x)).mul_prod (L1.integrable_coeFn (toLp y))
  have hcomp : Integrable
      (fun p : G × G ↦ (toLp x : G → ℝ) (p.1 * p.2) * (toLp y : G → ℝ) p.2⁻¹)
      ((Measure.haar (G := G)).prod Measure.haar) :=
    (measurePreserving_mulInvMeasEquiv.integrable_comp_emb
      (mulInvMeasEquiv (G := G)).measurableEmbedding).mpr hint
  exact hcomp.prod_right_ae

private theorem toLp_mul_ae_integral_of_nonneg {x y : HaarL1Algebra G}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (toLp (x * y) : G → ℝ) =ᵐ[Measure.haar (G := G)] fun g ↦
      ∫ h : G, (toLp x : G → ℝ) (g * h) * (toLp y : G → ℝ) h⁻¹ ∂Measure.haar (G := G) := by
  let μH := Measure.haar (G := G)
  have hrn_toLp {z : HaarL1Algebra G} (hz : 0 ≤ z) : (toLp z : G → ℝ) =ᵐ[μH] fun u ↦
      (z.1.toSignedMeasure.toJordanDecomposition.posPart.rnDeriv μH u).toReal := by
    have hcoe : (toLp z : G → ℝ) =ᵐ[μH] z.1.toSignedMeasure.measurePiFn μH :=
      Integrable.coeFn_toL1 (z.1.toSignedMeasure.integrable_measurePiFn μH)
    have hneg := RadonSignedMeasure.negPart_eq_zero_of_nonneg hz
    filter_upwards [hcoe, Measure.rnDeriv_zero μH] with u hu hz0
    rw [hu, SignedMeasure.measurePiFn_def, SignedMeasure.rnDeriv_def, hneg]; simp [hz0]
  let f₁ := x.1.toSignedMeasure.toJordanDecomposition.posPart.rnDeriv μH
  let f₂ := y.1.toSignedMeasure.toJordanDecomposition.posPart.rnDeriv μH
  have hf₁₀ : ∀ᵐ u ∂μH, f₁ u < ⊤ := Measure.rnDeriv_lt_top _ _
  have hf₂₀ : ∀ᵐ u ∂μH, f₂ u < ⊤ := Measure.rnDeriv_lt_top _ _
  have hall (g : G) : ∫ h : G, (toLp x : G → ℝ) (g * h) * (toLp y : G → ℝ) h⁻¹ ∂μH =
      ((f₁ ⋆ₘₗ[μH] f₂) g).toReal := by
    have hx_gh := (measurePreserving_mul_left μH g).quasiMeasurePreserving.ae_eq_comp (hrn_toLp hx)
    have hy_inv := (quasiMeasurePreserving_inv μH).ae_eq_comp (hrn_toLp hy)
    have hf₁_lt := (measurePreserving_mul_left μH g).quasiMeasurePreserving.ae
      (p := fun u ↦ f₁ u < ⊤) hf₁₀
    have hf₂_lt := (quasiMeasurePreserving_inv μH).ae (p := fun u ↦ f₂ u < ⊤) hf₂₀
    have hcongr : (fun h ↦ (toLp x : G → ℝ) (g * h) * (toLp y : G → ℝ) h⁻¹) =ᵐ[μH]
        fun h ↦ (f₁ (g * h) * f₂ h⁻¹).toReal := by
      filter_upwards [hx_gh, hy_inv] with h hh₁ hh₂
      dsimp only [Function.comp_def] at hh₁ hh₂; rw [hh₁, hh₂, ENNReal.toReal_mul]
    have hmeas : Measurable fun h : G ↦ f₁ (g * h) * f₂ h⁻¹ :=
      ((Measure.measurable_rnDeriv _ _).comp (measurable_const_mul g)).mul
        ((Measure.measurable_rnDeriv _ _).comp measurable_inv)
    have hlt : ∀ᵐ h ∂μH, f₁ (g * h) * f₂ h⁻¹ < ∞ := by
      filter_upwards [hf₁_lt, hf₂_lt] with h h1 h2 using ENNReal.mul_lt_top h1 h2
    rw [integral_congr_ae hcongr, integral_toReal hmeas.aemeasurable hlt, mlconvolution_def]
    conv_rhs => rw [← lintegral_mul_left_eq_self (fun y ↦ f₁ y * f₂ (y⁻¹ * g)) g]
    exact congrArg ENNReal.toReal
      (lintegral_congr fun h ↦ by simp only [mul_inv_rev, inv_mul_cancel_right])
  filter_upwards [toLp_mul_ae_of_nonneg hx hy] with g hg; rw [hg, hall g]

/-- **General signed $L^1(G)$ Bochner convolution integral**: for arbitrary
`x, y : HaarL1Algebra G`, `toLp (x * y) g = ∫ h, toLp x (g * h) * toLp y h⁻¹ ∂Measure.haar` for
Haar-almost every `g`. -/
theorem toLp_mul_ae (x y : HaarL1Algebra G) :
    (toLp (x * y) : G → ℝ) =ᵐ[Measure.haar (G := G)] fun g ↦
      ∫ h : G, (toLp x : G → ℝ) (g * h) * (toLp y : G → ℝ) h⁻¹ ∂Measure.haar (G := G) := by
  let xp := x ⊔ 0; let xn := (-x) ⊔ 0; let yp := y ⊔ 0; let yn := (-y) ⊔ 0
  have hlin {u v : HaarL1Algebra G} : toLp (u - v) = toLp u - toLp v := equivLp.symm.map_sub u v
  have hxy_alg : toLp (x * y) =
      (toLp (xp * yp) - toLp (xp * yn)) - (toLp (xn * yp) - toLp (xn * yn)) := by
    conv_lhs => rw [← posPart_sub_negPart_eq x, ← posPart_sub_negPart_eq y, sub_mul, mul_sub,
      mul_sub]
    rw [hlin, hlin, hlin]
  have hx_ae : (toLp x : G → ℝ) =ᵐ[Measure.haar (G := G)] fun u ↦
      (toLp xp : G → ℝ) u - (toLp xn : G → ℝ) u := by
    rw [← posPart_sub_negPart_eq x, hlin]; exact Lp.coeFn_sub _ _
  have hy_ae : (toLp y : G → ℝ) =ᵐ[Measure.haar (G := G)] fun v ↦
      (toLp yp : G → ℝ) v - (toLp yn : G → ℝ) v := by
    rw [← posPart_sub_negPart_eq y, hlin]; exact Lp.coeFn_sub _ _
  have hcoe_xy : (toLp (x * y) : G → ℝ) =ᵐ[Measure.haar (G := G)] fun g ↦
      ((toLp (xp * yp) : G → ℝ) g - (toLp (xp * yn) : G → ℝ) g) -
        ((toLp (xn * yp) : G → ℝ) g - (toLp (xn * yn) : G → ℝ) g) := by
    filter_upwards [hxy_alg ▸ Lp.coeFn_sub (toLp (xp * yp) - toLp (xp * yn))
      (toLp (xn * yp) - toLp (xn * yn)), Lp.coeFn_sub (toLp (xp * yp)) (toLp (xp * yn)),
      Lp.coeFn_sub (toLp (xn * yp)) (toLp (xn * yn))] with g hg h12 h34
    rw [hg, Pi.sub_apply, h12, h34, Pi.sub_apply, Pi.sub_apply]
  filter_upwards [hcoe_xy,
    toLp_mul_ae_integral_of_nonneg (x := xp) (y := yp) le_sup_right le_sup_right,
    toLp_mul_ae_integral_of_nonneg (x := xp) (y := yn) le_sup_right le_sup_right,
    toLp_mul_ae_integral_of_nonneg (x := xn) (y := yp) le_sup_right le_sup_right,
    toLp_mul_ae_integral_of_nonneg (x := xn) (y := yn) le_sup_right le_sup_right,
    ae_integrable_toLp_mul xp yp, ae_integrable_toLp_mul xp yn, ae_integrable_toLp_mul xn yp,
    ae_integrable_toLp_mul xn yn] with g hcg h1 h2 h3 h4 hi1 hi2 hi3 hi4
  have hfx := (measurePreserving_mul_left Measure.haar g).quasiMeasurePreserving.ae_eq_comp hx_ae
  have hfy := (quasiMeasurePreserving_inv Measure.haar).ae_eq_comp hy_ae
  have hint_ae : (fun h : G ↦ (toLp x : G → ℝ) (g * h) * (toLp y : G → ℝ) h⁻¹) =ᵐ[Measure.haar]
      fun h : G ↦ ((toLp xp : G → ℝ) (g * h) * (toLp yp : G → ℝ) h⁻¹ -
        (toLp xp : G → ℝ) (g * h) * (toLp yn : G → ℝ) h⁻¹) -
        ((toLp xn : G → ℝ) (g * h) * (toLp yp : G → ℝ) h⁻¹ -
        (toLp xn : G → ℝ) (g * h) * (toLp yn : G → ℝ) h⁻¹) := by
    filter_upwards [hfx, hfy] with h hx' hy'
    dsimp only [Function.comp_def] at hx' hy'; rw [hx', hy']; ring
  rw [hcg, h1, h2, h3, h4, integral_congr_ae hint_ae]
  symm; simpa only [Pi.sub_apply] using (integral_sub (hi1.sub hi2) (hi3.sub hi4)).trans
    (congrArg₂ (· - ·) (integral_sub hi1 hi2) (integral_sub hi3 hi4))

/-- **Convolution integral on `Lp ℝ 1 (Measure.haar)`**: for `φ, ψ : Lp ℝ 1 (Measure.haar)`,
`toLp (ofLp φ * ofLp ψ) g = ∫ h, φ (g * h) * ψ h⁻¹ ∂Measure.haar` for Haar-almost every `g`. -/
theorem toLp_ofLp_mul_ae (φ ψ : Lp ℝ 1 (Measure.haar (G := G))) :
    (toLp (ofLp φ * ofLp ψ) : G → ℝ) =ᵐ[Measure.haar (G := G)] fun g ↦
      ∫ h : G, (φ : G → ℝ) (g * h) * (ψ : G → ℝ) h⁻¹ ∂Measure.haar (G := G) := by
  have hφ : (toLp (ofLp φ) : G → ℝ) =ᵐ[Measure.haar (G := G)] (φ : G → ℝ) := by rw [toLp_ofLp]
  have hψ : (toLp (ofLp ψ) : G → ℝ) =ᵐ[Measure.haar (G := G)] (ψ : G → ℝ) := by rw [toLp_ofLp]
  filter_upwards [toLp_mul_ae (ofLp φ) (ofLp ψ)] with g hg
  refine hg.trans (integral_congr_ae ?_)
  filter_upwards [(measurePreserving_mul_left Measure.haar g).quasiMeasurePreserving.ae_eq_comp hφ,
    (quasiMeasurePreserving_inv Measure.haar).ae_eq_comp hψ] with h hh1 hh2
  exact congrArg₂ (· * ·) hh1 hh2

end ConvolutionIntegral

section GroupCharacterizations

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [MeasurableMul₂ G] [T2Space G]

/-- **Commutativity characterization of $L^1(G)$**: the convolution algebra `HaarL1Algebra G`
is commutative if and only if the locally compact Hausdorff group `G` is abelian. -/
theorem mul_comm_iff : (∀ x y : HaarL1Algebra G, x * y = y * x) ↔ ∀ g h : G, g * h = h * g := by
  refine ⟨fun hcomm g k ↦ ?_,
    fun hab x y ↦ HaarL1Algebra.ext ((RadonSignedMeasure.mul_comm_iff.mpr hab) x.1 y.1)⟩
  by_contra hne
  obtain ⟨O₁, O₂, hO₁, hO₂, hgk₁, hkg₂, hdisj⟩ := t2_separation hne
  have hnhds : (fun p : G × G ↦ p.1 * p.2) ⁻¹' O₁ ∩ (fun p : G × G ↦ p.2 * p.1) ⁻¹' O₂ ∈
      𝓝 (g, k) := Filter.inter_mem
    (continuous_mul.continuousAt.preimage_mem_nhds (hO₁.mem_nhds hgk₁))
    ((continuous_snd.mul continuous_fst).continuousAt.preimage_mem_nhds (hO₂.mem_nhds hkg₂))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds; obtain ⟨A, hA, B, hB, hAB⟩ := hnhds
  obtain ⟨Kg, hKg_comp, hKg_nhds⟩ := exists_compact_mem_nhds g
  obtain ⟨Kk, hKk_comp, hKk_nhds⟩ := exists_compact_mem_nhds k
  obtain ⟨U, hUA, hU_open, hgU⟩ := mem_nhds_iff.mp (Filter.inter_mem hA hKg_nhds)
  obtain ⟨V, hVB, hV_open, hkV⟩ := mem_nhds_iff.mp (Filter.inter_mem hB hKk_nhds)
  let μH := Measure.haar (G := G); let ρU := μH.restrict U; let ρV := μH.restrict V
  have _ : IsFiniteMeasure ρU := ⟨by simpa [ρU] using
    (measure_mono (hUA.trans inter_subset_right)).trans_lt hKg_comp.measure_lt_top⟩
  have _ : IsFiniteMeasure ρV := ⟨by simpa [ρV] using
    (measure_mono (hVB.trans inter_subset_right)).trans_lt hKk_comp.measure_lt_top⟩
  let x := ofMeasureAc ρU Measure.restrict_le_self.absolutelyContinuous
  let y := ofMeasureAc ρV Measure.restrict_le_self.absolutelyContinuous
  have hxy_pos : 0 < (x * y).1 O₁ := by
    rw [toRadonSignedMeasure_mul, ofMeasureAc_def, ofMeasureAc_def,
      RadonSignedMeasure.ofMeasure_mul_ofMeasure,
      RadonSignedMeasure.ofMeasure_apply hO₁.measurableSet, measureReal_def]
    refine ENNReal.toReal_pos (lt_of_lt_of_le (ENNReal.mul_pos (hU_open.measure_pos μH ⟨g,
      hgU⟩).ne' (hV_open.measure_pos μH ⟨k, hkV⟩).ne') ?_).ne' (measure_ne_top _ _)
    rw [← Measure.restrict_apply_self μH U, ← Measure.restrict_apply_self μH V,
      ← Measure.prod_prod, Measure.mconv, Measure.map_apply measurable_mul hO₁.measurableSet]
    exact measure_mono fun p hp ↦ (hAB ⟨(hUA hp.1).1, (hVB hp.2).1⟩).1
  have hyx_zero : (y * x).1 O₁ = 0 := by
    rw [toRadonSignedMeasure_mul, ofMeasureAc_def, ofMeasureAc_def,
      RadonSignedMeasure.ofMeasure_mul_ofMeasure,
      RadonSignedMeasure.ofMeasure_apply hO₁.measurableSet, measureReal_eq_zero_iff
      (measure_ne_top _ _), ← lintegral_indicator_one hO₁.measurableSet,
      Measure.lintegral_mconv (measurable_one.indicator hO₁.measurableSet)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    change ∀ᵐ b ∂(μH.restrict V), ∫⁻ a, O₁.indicator (1 : G → ℝ≥0∞) (b * a) ∂ρU = 0
    rw [ae_restrict_iff' hV_open.measurableSet]
    refine ae_of_all _ fun b hbV ↦ (lintegral_congr_ae ?_).trans lintegral_zero
    change ∀ᵐ a ∂(μH.restrict U), O₁.indicator (1 : G → ℝ≥0∞) (b * a) = 0
    rw [ae_restrict_iff' hU_open.measurableSet]
    exact ae_of_all _ fun a haU ↦ Set.indicator_of_notMem
      (hdisj.notMem_of_mem_right
        (hAB (show (a, b) ∈ A ×ˢ B from ⟨(hUA haU).1, (hVB hbV).1⟩)).2) 1
  linarith [congrArg (fun z : HaarL1Algebra G ↦ z.1 O₁) (hcomm x y)]

/-- **Identity characterization of $L^1(G)$**: the group convolution algebra `HaarL1Algebra G`
admits a two-sided multiplicative identity if and only if `G` carries the discrete topology. -/
theorem exists_isIdentity_iff_discreteTopology :
    (∃ e : HaarL1Algebra G, ∀ x : HaarL1Algebra G, e * x = x ∧ x * e = x) ↔ DiscreteTopology G := by
  let μH := Measure.haar (G := G)
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun hdisc ↦ ?_⟩
  · by_contra hndisc
    let τ := e.1.toSignedMeasure.totalVariation
    have hnot_open : ¬ IsOpen ({(1 : G)} : Set G) :=
      mt discreteTopology_iff_isOpen_singleton_one.mpr hndisc
    have hhalf (U : Set G) (hU : IsOpen U) (h1U : (1 : G) ∈ U) :
        ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V ⊆ U ∧ 2 * μH V ≤ μH U := by
      obtain ⟨g, hgU, hne⟩ : ∃ g ∈ U, g ≠ (1 : G) := by_contra fun hnone ↦ by
        push Not at hnone; exact hnot_open ((eq_singleton_iff_unique_mem.mpr ⟨h1U, hnone⟩) ▸ hU)
      obtain ⟨O₁, O₂, hO₁, hO₂, h1O₁, hgO₂, hdisj⟩ := t2_separation hne.symm
      let V : Set G := U ∩ O₁ ∩ ((fun x ↦ g * x) ⁻¹' (U ∩ O₂))
      have hV_open : IsOpen V :=
        (hU.inter hO₁).inter ((hU.inter hO₂).preimage (continuous_const_mul g))
      have hVU : V ⊆ U := inter_subset_left.trans inter_subset_left
      have hdisjVV' : Disjoint V ((fun y ↦ g⁻¹ * y) ⁻¹' V) := disjoint_left.mpr fun y hyV hyV' ↦
        hdisj.notMem_of_mem_left hyV.1.2 (by simpa using hyV'.2 : y ∈ U ∩ O₂).2
      refine ⟨V, hV_open, ⟨⟨h1U, h1O₁⟩, by simpa using ⟨hgU, hgO₂⟩⟩, hVU, ?_⟩
      calc 2 * μH V = μH V + μH ((fun y ↦ g⁻¹ * y) ⁻¹' V) := by
            rw [two_mul, measure_preimage_mul μH g⁻¹ V]
        _ = μH (V ∪ (fun y ↦ g⁻¹ * y) ⁻¹' V) := (measure_union hdisjVV'
            (hV_open.preimage (continuous_const_mul g⁻¹)).measurableSet).symm
        _ ≤ μH U := measure_mono (union_subset hVU fun y hy ↦ (by simpa using hy.2 : y ∈ U ∩ O₂).1)
    obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
    let W0 : {U : Set G // IsOpen U ∧ (1 : G) ∈ U} :=
      ⟨interior K₀, isOpen_interior, mem_interior_iff_mem_nhds.mpr hK₀_nhds⟩
    let W : ℕ → {U : Set G // IsOpen U ∧ (1 : G) ∈ U} := Nat.rec W0 fun _ cur ↦
      let h := hhalf cur.1 cur.2.1 cur.2.2
      ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
    have hW_anti : Antitone (fun n ↦ (W n).1) := antitone_nat_of_succ_le fun n ↦
      (Classical.choose_spec (hhalf (W n).1 (W n).2.1 (W n).2.2)).2.2.1
    have hW_pow : ∀ n : ℕ, (2 : ℝ≥0∞) ^ n * μH (W n).1 ≤ μH (W 0).1 := fun n ↦ by
      induction n with | zero => simp | succ n ih =>
        rw [pow_succ, mul_assoc]
        exact (mul_le_mul_of_nonneg_left (Classical.choose_spec (hhalf _ (W n).2.1
          (W n).2.2)).2.2.2 (by positivity)).trans ih
    have hW0_lt : μH (W 0).1 < ⊤ := (measure_mono interior_subset).trans_lt hK₀_comp.measure_lt_top
    have hInter_zero : μH (⋂ n, (W n).1) = 0 := by
      by_contra hne0
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt
        (ENNReal.div_ne_top hW0_lt.ne hne0 : μH (W 0).1 / μH (⋂ n, (W n).1) ≠ ⊤)
      have hpow : (N : ℝ≥0∞) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le
      have hbig := (ENNReal.div_lt_iff (.inl hne0)
        (.inl ((measure_mono (iInter_subset _ 0)).trans_lt hW0_lt).ne)).mp hN
      exact hbig.not_ge ((mul_le_mul_of_nonneg_right hpow (by positivity)).trans
        ((mul_le_mul_of_nonneg_left (measure_mono (iInter_subset _ N))
          (by positivity)).trans (hW_pow N)))
    have hτ0 : τ (⋂ n, (W n).1) = 0 := e.2 hInter_zero
    have htend : Tendsto (fun n ↦ τ (W n).1) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hτ0] using tendsto_measure_iInter_atTop
        (fun n ↦ (W n).2.1.measurableSet.nullMeasurableSet) hW_anti ⟨0, measure_ne_top τ (W 0).1⟩
    obtain ⟨n₀, hn₀⟩ := (htend.eventually (Iio_mem_nhds
      (by positivity : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2)))).exists
    let U₀ := (W n₀).1; have hU₀_open : IsOpen U₀ := (W n₀).2.1
    have hτU₀_real : τ.real U₀ < 1 / 2 := by
      rw [measureReal_def]; exact ENNReal.toReal_lt_of_lt_ofReal hn₀
    have hdiv_nhds : (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' U₀ ∈ 𝓝 ((1 : G), (1 : G)) :=
      (continuous_fst.mul continuous_snd.inv).continuousAt.preimage_mem_nhds
        (hU₀_open.mem_nhds (by simpa using (W n₀).2.2))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hdiv_nhds; obtain ⟨A, hA, B, hB, hAB⟩ := hdiv_nhds
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
    obtain ⟨V, hV_sub, hV_open, h1V⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem hA hB) hK_nhds)
    have hV_lt : μH V < ⊤ := (measure_mono (hV_sub.trans inter_subset_right)).trans_lt
      hK_comp.measure_lt_top
    have hV_real_pos : 0 < μH.real V :=
      ENNReal.toReal_pos (hV_open.measure_pos μH ⟨1, h1V⟩).ne' hV_lt.ne
    let ρV := μH.restrict V; have _ : IsFiniteMeasure ρV := ⟨by simpa [ρV] using hV_lt⟩
    let u : HaarL1Algebra G :=
      (μH.real V)⁻¹ • ofMeasureAc ρV Measure.restrict_le_self.absolutelyContinuous
    have huV : u.1 V = 1 := by
      change ((μH.real V)⁻¹ • RadonSignedMeasure.ofMeasure ρV) V = 1
      rw [RadonSignedMeasure.smul_apply, RadonSignedMeasure.ofMeasure_apply hV_open.measurableSet]
      dsimp only [ρV]; rw [measureReal_restrict_apply_self V, inv_mul_cancel₀ hV_real_pos.ne']
    have heuV : (e.1 * u.1) V = 1 := by rw [← toRadonSignedMeasure_mul, (he u).1, huV]
    have hle_abs : (e.1 * u.1) V ≤ (|e.1| * u.1) V := by
      have hu0 : 0 ≤ u.1 :=
        smul_nonneg (inv_nonneg.mpr hV_real_pos.le) (RadonSignedMeasure.ofMeasure_nonneg ρV)
      have h2 := RadonSignedMeasure.le_iff.mp
        (BanachLatticeAlgebra.abs_mul_le e.1 u.1) V hV_open.measurableSet
      rw [abs_of_nonneg hu0] at h2
      exact (RadonSignedMeasure.le_iff.mp (le_abs_self _) V hV_open.measurableSet).trans h2
    have hmconv_le : (τ ∗ₘ ρV) V ≤ μH V * τ U₀ := by
      rw [← lintegral_indicator_one hV_open.measurableSet,
        Measure.lintegral_mconv (measurable_one.indicator hV_open.measurableSet)]
      refine (lintegral_mono (g := U₀.indicator fun _ ↦ μH V) fun s ↦ ?_).trans_eq
        (by rw [lintegral_indicator hU₀_open.measurableSet, lintegral_const,
          Measure.restrict_apply_univ])
      by_cases hs : s ∈ U₀
      · rw [Set.indicator_of_mem hs]
        calc ∫⁻ t, V.indicator 1 (s * t) ∂ρV ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ρV :=
              lintegral_mono fun _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl)
                (fun _ ↦ zero_le_one)
          _ = μH V := by simp [ρV]
      · rw [Set.indicator_of_notMem hs]; refine ((lintegral_congr_ae ?_).trans lintegral_zero).le
        change ∀ᵐ t ∂(μH.restrict V), V.indicator (1 : G → ℝ≥0∞) (s * t) = 0
        rw [ae_restrict_iff' hV_open.measurableSet]
        exact ae_of_all _ fun t htV ↦ Set.indicator_of_notMem (fun hstV ↦ hs (by
          simpa [mul_inv_cancel_right] using
            hAB (show (s * t, t) ∈ A ×ˢ B from ⟨(hV_sub hstV).1.1, (hV_sub htV).1.2⟩))) 1
    have hprod_bound : (|e.1| * u.1) V ≤ τ.real U₀ := by
      change (|e.1| * ((μH.real V)⁻¹ • RadonSignedMeasure.ofMeasure ρV)) V ≤ τ.real U₀
      rw [mul_smul_comm, RadonSignedMeasure.abs_eq_totalVariation,
        RadonSignedMeasure.ofMeasure_mul_ofMeasure, RadonSignedMeasure.smul_apply,
        RadonSignedMeasure.ofMeasure_apply hV_open.measurableSet]
      refine (mul_le_mul_of_nonneg_left (by
        rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top hV_lt.ne (measure_ne_top τ U₀)) hmconv_le)
        (inv_nonneg.mpr hV_real_pos.le)).trans_eq (inv_mul_cancel_left₀ hV_real_pos.ne' _)
    linarith
  · refine ⟨⟨1, (ac_iff_forall_null 1).mpr fun s _ hs0 ↦ ?_⟩,
      fun x ↦ ⟨HaarL1Algebra.ext (one_mul x.1), HaarL1Algebra.ext (mul_one x.1)⟩⟩
    have hs_empty : s = ∅ := by_contra fun hne ↦
      ((@isOpen_discrete _ _ hdisc s).measure_pos μH (nonempty_iff_ne_empty.mpr hne)).ne' hs0
    subst hs_empty; exact VectorMeasure.empty _

end GroupCharacterizations

end HaarL1Algebra
end MeasureTheory

end
