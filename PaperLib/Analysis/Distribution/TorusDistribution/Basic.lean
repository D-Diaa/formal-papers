module

public import TauCeti.Analysis.Fourier.Torus.Smooth
public import PaperLib.Analysis.Fourier.TorusMultiplier

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodic Distributions on the Unit Torus

This module develops the space `PaperLib.UnitAddTorus.TorusDistribution d`
($\mathcal{T}'(\mathbb{T}^d)$) of periodic distributions on the $d$-dimensional unit additive torus
`UnitAddTorus d = (ℝ / ℤ)^d` (`[Fintype d]`), defined as complex-linear functionals on
`TauCeti.UnitAddTorus.smoothFunctions d` that are bounded with respect to some $C^N$ derivative
bound `TauCeti.UnitAddTorus.DerivBound N`.
We establish the exact Fourier characterization and synthesis of periodic distributions via
polynomially bounded sequences on `d → ℤ`, canonical embeddings of $L^1(\mathbb{T}^d)$,
$L^2(\mathbb{T}^d)$, and $C^\infty(\mathbb{T}^d)$, translation, distributional differentiation,
distributional convolution, weak-$*$ distributional convergence, and the periodic Dirac delta
distribution as an explicit convolution identity and singular witness outside $L^1(\mathbb{T}^d)$
and $C^\infty(\mathbb{T}^d)$.

## Main declarations

* `PaperLib.UnitAddTorus.TorusDistribution`: periodic distributions on `UnitAddTorus d`, equipped
  with `FunLike`, `AddCommGroup`, and `Module ℂ` instances, `@[simp]` evaluation lemmas, and
  `TorusDistribution.exists_derivBound`.
* `PaperLib.UnitAddTorus.TorusDistribution.fourierCoeff`,
  `PaperLib.UnitAddTorus.TorusDistribution.ext_fourierCoeff`,
  `PaperLib.UnitAddTorus.TorusDistribution.exists_bound_norm_fourierCoeff`,
  `PaperLib.UnitAddTorus.TorusDistribution.hasSum_apply`,
  `PaperLib.UnitAddTorus.TorusDistribution.apply_eq_tsum`,
  `PaperLib.UnitAddTorus.TorusDistribution.ofFourierCoeffs`,
  `PaperLib.UnitAddTorus.TorusDistribution.fourierCoeff_ofFourierCoeffs`: distributional Fourier
  coefficients, Fourier uniqueness, polynomial growth, duality pairing, and Fourier synthesis.
* `PaperLib.UnitAddTorus.TorusDistribution.ofIntegrable`,
  `PaperLib.UnitAddTorus.TorusDistribution.fourierCoeff_ofIntegrable`,
  `PaperLib.UnitAddTorus.TorusDistribution.ofIntegrable_injective_ae`,
  `PaperLib.UnitAddTorus.TorusDistribution.ofL2`,
  `PaperLib.UnitAddTorus.TorusDistribution.ofL2_injective`,
  `PaperLib.UnitAddTorus.TorusDistribution.ofSmooth`,
  `PaperLib.UnitAddTorus.TorusDistribution.ofSmooth_injective`: canonical embeddings of integrable,
  square-integrable, and smooth periodic functions.
* `PaperLib.UnitAddTorus.sub_mem_smoothFunctions`,
  `PaperLib.UnitAddTorus.TorusDistribution.translate`,
  `PaperLib.UnitAddTorus.TorusDistribution.fourierCoeff_translate`,
  `PaperLib.UnitAddTorus.TorusDistribution.translate_zero`,
  `PaperLib.UnitAddTorus.TorusDistribution.translate_add`,
  `PaperLib.UnitAddTorus.TorusDistribution.translate_ofIntegrable`,
  `PaperLib.UnitAddTorus.TorusDistribution.lineDeriv`,
  `PaperLib.UnitAddTorus.TorusDistribution.fourierCoeff_lineDeriv`: translation and directional
  derivatives of periodic distributions.
* `PaperLib.UnitAddTorus.TorusDistribution.conv`,
  `PaperLib.UnitAddTorus.TorusDistribution.fourierCoeff_conv`,
  `PaperLib.UnitAddTorus.TorusDistribution.conv_comm`,
  `PaperLib.UnitAddTorus.TorusDistribution.conv_assoc`,
  `PaperLib.UnitAddTorus.TorusDistribution.conv_ofIntegrable`: distributional periodic convolution
  and agreement with classical `UnitAddTorus.torusConv`.
* `PaperLib.UnitAddTorus.TorusDistribution.TendstoDist`,
  `PaperLib.UnitAddTorus.TorusDistribution.tendstoDist_of_fourierCoeff_bounded`: weak-$*$
  distributional convergence and dominated Fourier convergence.
* `PaperLib.UnitAddTorus.TorusDistribution.dirac`,
  `PaperLib.UnitAddTorus.TorusDistribution.fourierCoeff_dirac`,
  `PaperLib.UnitAddTorus.TorusDistribution.conv_dirac_zero`,
  `PaperLib.UnitAddTorus.TorusDistribution.dirac_zero_conv`,
  `PaperLib.UnitAddTorus.TorusDistribution.dirac_ne_zero`,
  `PaperLib.UnitAddTorus.TorusDistribution.dirac_ne_ofSmooth`,
  `PaperLib.UnitAddTorus.TorusDistribution.dirac_ne_ofIntegrable`: periodic Dirac delta
  distribution, convolution identity laws, and non-vacuity separation from smooth and integrable
  functions.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ComplexConjugate ContDiff ENNReal Real

namespace PaperLib.UnitAddTorus

open _root_.UnitAddTorus TauCeti.UnitAddTorus

/-! ### 1. Periodic Distributions and Algebraic Structure -/

section Defs

/-- A **periodic distribution** on the unit torus `UnitAddTorus d` is a complex-linear functional
on `TauCeti.UnitAddTorus.smoothFunctions d` that is bounded with respect to the $C^N$ derivative
bound `TauCeti.UnitAddTorus.DerivBound N` for some order `N : ℕ` and constant `C : ℝ`. -/
@[ext]
structure TorusDistribution (d : Type*) [Fintype d] where
  /-- The underlying complex-linear functional on smooth periodic test functions. -/
  toLinearMap : smoothFunctions d →ₗ[ℂ] ℂ
  /-- Continuity with respect to some $C^N$ derivative seminorm on the torus. -/
  bounded :
    ∃ (C : ℝ) (N : ℕ), ∀ (φ : smoothFunctions d) (M : ℝ),
      DerivBound N M (φ : UnitAddTorus d → ℂ) → ‖toLinearMap φ‖ ≤ C * M

namespace TorusDistribution

variable {d : Type*} [Fintype d]

/-- Periodic distributions act directly as functions on `smoothFunctions d`. -/
instance instFunLike : FunLike (TorusDistribution d) (smoothFunctions d) ℂ where
  coe u := u.toLinearMap
  coe_injective _ _ h := by ext1; exact LinearMap.ext (congr_fun h)

/-- Every periodic distribution is a complex-linear functional on `smoothFunctions d`. -/
instance instLinearMapClass : LinearMapClass (TorusDistribution d) ℂ (smoothFunctions d) ℂ where
  map_add u := u.toLinearMap.map_add'
  map_smulₛₗ u := u.toLinearMap.map_smul'

@[simp, grind =]
theorem toLinearMap_apply (u : TorusDistribution d) (φ : smoothFunctions d) :
    u.toLinearMap φ = u φ := by
  rfl

/-- Pointwise extensionality for periodic distributions on smooth test functions. -/
theorem ext_apply {u v : TorusDistribution d} (h : ∀ φ : smoothFunctions d, u φ = v φ) : u = v :=
  DFunLike.ext u v h

/-- Every periodic distribution admits a nonnegative constant `C ≥ 0` and order `N : ℕ` bounding
`‖u φ‖ ≤ C * M` whenever `DerivBound N M φ`. -/
theorem exists_derivBound (u : TorusDistribution d) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (φ : smoothFunctions d) (M : ℝ),
      DerivBound N M (φ : UnitAddTorus d → ℂ) → ‖u φ‖ ≤ C * M := by
  obtain ⟨C, N, hC⟩ := u.bounded
  refine ⟨max C 0, N, le_max_right C 0, fun φ M hM ↦ (hC φ M hM).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left C 0) hM.nonneg

/-- The zero periodic distribution on `UnitAddTorus d`. -/
instance instZero : Zero (TorusDistribution d) where
  zero :=
    { toLinearMap := 0
      bounded := ⟨0, 0, fun _ _ _ ↦ by simp⟩ }

@[simp, grind =]
theorem zero_apply (φ : smoothFunctions d) : (0 : TorusDistribution d) φ = 0 := by
  rfl

@[simp, grind =]
theorem toLinearMap_zero : (0 : TorusDistribution d).toLinearMap = 0 := by
  rfl

/-- Pointwise sum of two periodic distributions. -/
instance instAdd : Add (TorusDistribution d) where
  add u v :=
    { toLinearMap := u.toLinearMap + v.toLinearMap
      bounded := by
        obtain ⟨C₁, N₁, _, h₁⟩ := u.exists_derivBound
        obtain ⟨C₂, N₂, _, h₂⟩ := v.exists_derivBound
        refine ⟨C₁ + C₂, max N₁ N₂, fun φ M hM ↦ ?_⟩
        calc
          ‖u φ + v φ‖ ≤ ‖u φ‖ + ‖v φ‖ := norm_add_le _ _
          _ ≤ C₁ * M + C₂ * M :=
            add_le_add (h₁ φ M (hM.of_le (le_max_left N₁ N₂)))
              (h₂ φ M (hM.of_le (le_max_right N₁ N₂)))
          _ = (C₁ + C₂) * M := (add_mul C₁ C₂ M).symm }

@[simp, grind =]
theorem add_apply (u v : TorusDistribution d) (φ : smoothFunctions d) :
    (u + v) φ = u φ + v φ := by
  rfl

@[simp, grind =]
theorem toLinearMap_add (u v : TorusDistribution d) :
    (u + v).toLinearMap = u.toLinearMap + v.toLinearMap := by
  rfl

/-- Negation of a periodic distribution. -/
instance instNeg : Neg (TorusDistribution d) where
  neg u :=
    { toLinearMap := -u.toLinearMap
      bounded := by
        obtain ⟨C, N, h⟩ := u.bounded
        exact ⟨C, N, fun φ M hM ↦ by simpa only [LinearMap.neg_apply, norm_neg] using h φ M hM⟩ }

@[simp, grind =]
theorem neg_apply (u : TorusDistribution d) (φ : smoothFunctions d) :
    (-u) φ = -u φ := by
  rfl

@[simp, grind =]
theorem toLinearMap_neg (u : TorusDistribution d) :
    (-u).toLinearMap = -u.toLinearMap := by
  rfl

/-- Difference of two periodic distributions. -/
instance instSub : Sub (TorusDistribution d) where
  sub u v :=
    { toLinearMap := u.toLinearMap - v.toLinearMap
      bounded := by
        obtain ⟨C₁, N₁, _, h₁⟩ := u.exists_derivBound
        obtain ⟨C₂, N₂, _, h₂⟩ := v.exists_derivBound
        refine ⟨C₁ + C₂, max N₁ N₂, fun φ M hM ↦ ?_⟩
        calc
          ‖u φ - v φ‖ ≤ ‖u φ‖ + ‖v φ‖ := norm_sub_le _ _
          _ ≤ C₁ * M + C₂ * M :=
            add_le_add (h₁ φ M (hM.of_le (le_max_left N₁ N₂)))
              (h₂ φ M (hM.of_le (le_max_right N₁ N₂)))
          _ = (C₁ + C₂) * M := (add_mul C₁ C₂ M).symm }

@[simp, grind =]
theorem sub_apply (u v : TorusDistribution d) (φ : smoothFunctions d) :
    (u - v) φ = u φ - v φ := by
  rfl

@[simp, grind =]
theorem toLinearMap_sub (u v : TorusDistribution d) :
    (u - v).toLinearMap = u.toLinearMap - v.toLinearMap := by
  rfl

/-- Scalar multiplication of a periodic distribution by a scalar `c` over `ℂ`. -/
instance instSMulComplex : SMul ℂ (TorusDistribution d) where
  smul c u :=
    { toLinearMap := c • u.toLinearMap
      bounded := by
        obtain ⟨C, N, _, h⟩ := u.exists_derivBound
        refine ⟨‖c‖ * C, N, fun φ M hM ↦ ?_⟩
        rw [LinearMap.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h φ M hM) (norm_nonneg c) }

@[simp, grind =]
theorem smul_apply (c : ℂ) (u : TorusDistribution d) (φ : smoothFunctions d) :
    (c • u) φ = c * u φ := by
  rfl

@[simp, grind =]
theorem toLinearMap_smul (c : ℂ) (u : TorusDistribution d) :
    (c • u).toLinearMap = c • u.toLinearMap := by
  rfl

/-- Additive commutative group structure on `TorusDistribution d`. -/
instance instAddCommGroup : AddCommGroup (TorusDistribution d) where
  add_assoc _ _ _ := ext_apply fun _ ↦ add_assoc _ _ _
  zero_add _ := ext_apply fun _ ↦ zero_add _
  add_zero _ := ext_apply fun _ ↦ add_zero _
  neg_add_cancel _ := ext_apply fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext_apply fun _ ↦ sub_eq_add_neg _ _
  add_comm _ _ := ext_apply fun _ ↦ add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex vector space structure on `TorusDistribution d`. -/
instance instModuleComplex : Module ℂ (TorusDistribution d) :=
  Function.Injective.module ℂ
    ⟨⟨(DFunLike.coe : TorusDistribution d → smoothFunctions d → ℂ), rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective (fun _ _ ↦ rfl)

@[simp, grind =]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → TorusDistribution d)
    (φ : smoothFunctions d) : (∑ i ∈ s, f i) φ = ∑ i ∈ s, f i φ := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

end TorusDistribution

end Defs

/-! ### 2. Distributional Fourier Coefficients, Duality Pairing, and Fourier Synthesis -/

section Fourier

variable {d : Type*} [Fintype d]

namespace TorusDistribution

/-- The `k`-th **distributional Fourier coefficient** of `u : TorusDistribution d`, defined by
evaluating `u` against the smooth character `mFourierSmooth (-k)`. -/
def fourierCoeff (u : TorusDistribution d) (k : d → ℤ) : ℂ :=
  u (mFourierSmooth (-k))

/-- Definitional unfolding of `TorusDistribution.fourierCoeff`. -/
theorem fourierCoeff_def (u : TorusDistribution d) (k : d → ℤ) :
    u.fourierCoeff k = u (mFourierSmooth (-k)) := by
  rfl

@[simp, grind =]
theorem fourierCoeff_zero (k : d → ℤ) : (0 : TorusDistribution d).fourierCoeff k = 0 := by
  rfl

@[simp, grind =]
theorem fourierCoeff_add (u v : TorusDistribution d) (k : d → ℤ) :
    (u + v).fourierCoeff k = u.fourierCoeff k + v.fourierCoeff k := by
  rfl

@[simp, grind =]
theorem fourierCoeff_neg (u : TorusDistribution d) (k : d → ℤ) :
    (-u).fourierCoeff k = -u.fourierCoeff k := by
  rfl

@[simp, grind =]
theorem fourierCoeff_sub (u v : TorusDistribution d) (k : d → ℤ) :
    (u - v).fourierCoeff k = u.fourierCoeff k - v.fourierCoeff k := by
  rfl

@[simp, grind =]
theorem fourierCoeff_smul (c : ℂ) (u : TorusDistribution d) (k : d → ℤ) :
    (c • u).fourierCoeff k = c * u.fourierCoeff k := by
  rfl

@[simp, grind =]
theorem fourierCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → TorusDistribution d) (k : d → ℤ) :
    (∑ i ∈ s, f i).fourierCoeff k = ∑ i ∈ s, (f i).fourierCoeff k := by
  simp [fourierCoeff_def]

/-- **Fourier uniqueness for periodic distributions.** Two periodic distributions on
`UnitAddTorus d` with identical distributional Fourier coefficients are equal. -/
theorem ext_fourierCoeff {u v : TorusDistribution d}
    (h : ∀ k : d → ℤ, u.fourierCoeff k = v.fourierCoeff k) : u = v := by
  ext1
  refine linearMap_eq_of_apply_mFourierSmooth_eq u.bounded v.bounded fun k ↦ ?_
  rw [toLinearMap_apply, toLinearMap_apply]
  simpa only [fourierCoeff_def, neg_neg] using h (-k)

/-- **Polynomial growth of distributional Fourier coefficients.** Every periodic distribution `u`
admits a constant `C ≥ 0` and order `N : ℕ` such that `‖u.fourierCoeff k‖ ≤ C * (1 + ‖k‖) ^ N` for
all frequencies `k : d → ℤ`. -/
theorem exists_bound_norm_fourierCoeff (u : TorusDistribution d) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ k : d → ℤ, ‖u.fourierCoeff k‖ ≤ C * (1 + ‖k‖) ^ N := by
  obtain ⟨C₀, N, hC₀, hB⟩ := u.exists_derivBound
  let A : ℝ := 1 + 2 * π * Fintype.card d
  refine ⟨C₀ * A ^ N, N, by positivity, fun k ↦ ?_⟩
  have hdb : DerivBound N ((1 + 2 * π * Fintype.card d * ‖-k‖) ^ N)
      ((mFourierSmooth (-k) : smoothFunctions d) : UnitAddTorus d → ℂ) := by
    simpa only [coe_mFourierSmooth] using derivBound_mFourier (-k) N
  have h1 := hB (mFourierSmooth (-k)) _ hdb
  have hbase : 1 + 2 * π * Fintype.card d * ‖-k‖ ≤ A * (1 + ‖k‖) := by
    rw [norm_neg]
    have hk : 0 ≤ ‖k‖ := norm_nonneg k
    have h2π : 0 ≤ 2 * π * (Fintype.card d : ℝ) := by positivity
    dsimp only [A]
    nlinarith
  calc
    ‖u.fourierCoeff k‖ = ‖u (mFourierSmooth (-k))‖ := rfl
    _ ≤ C₀ * (1 + 2 * π * Fintype.card d * ‖-k‖) ^ N := h1
    _ ≤ C₀ * (A * (1 + ‖k‖)) ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase N) hC₀
    _ = C₀ * A ^ N * (1 + ‖k‖) ^ N := by rw [mul_pow, mul_assoc]

/-- **Fourier duality pairing for periodic distributions.** Applying `u : TorusDistribution d` to a
smooth test function `φ` expands as the unconditionally convergent series
`∑ k, mFourierCoeff φ k * u.fourierCoeff (-k)`. -/
theorem hasSum_apply (u : TorusDistribution d) (φ : smoothFunctions d) :
    HasSum (fun k : d → ℤ ↦ mFourierCoeff (φ : UnitAddTorus d → ℂ) k * u.fourierCoeff (-k))
      (u φ) := by
  obtain ⟨C, N, hB⟩ := u.bounded
  simpa only [fourierCoeff_def, neg_neg, toLinearMap_apply, smul_eq_mul] using
    u.toLinearMap.hasSum_mFourierCoeff_smul_apply hB φ

/-- Evaluation of `u` on `φ` as a topological sum `tsum` over frequencies. -/
theorem apply_eq_tsum (u : TorusDistribution d) (φ : smoothFunctions d) :
    u φ = ∑' k : d → ℤ, mFourierCoeff (φ : UnitAddTorus d → ℂ) k * u.fourierCoeff (-k) :=
  (u.hasSum_apply φ).tsum_eq.symm

/-- Reindexed `tsum` formula `u φ = ∑' k, u.fourierCoeff k * mFourierCoeff φ (-k)`. -/
theorem apply_eq_tsum_neg (u : TorusDistribution d) (φ : smoothFunctions d) :
    u φ = ∑' k : d → ℤ, u.fourierCoeff k * mFourierCoeff (φ : UnitAddTorus d → ℂ) (-k) := by
  rw [u.apply_eq_tsum φ, ← Equiv.tsum_eq (Equiv.neg (d → ℤ))]
  exact tsum_congr fun k ↦ by simp [Equiv.neg_apply, mul_comm]

private theorem norm_mul_mFourierCoeff_neg_le {c : (d → ℤ) → ℂ} {C : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hc : ∀ k, ‖c k‖ ≤ C * (1 + ‖k‖) ^ N)
    {φ : smoothFunctions d} {M : ℝ}
    (hM : DerivBound (N + Fintype.card d + 1) M (φ : UnitAddTorus d → ℂ)) (k : d → ℤ) :
    ‖c k * mFourierCoeff (φ : UnitAddTorus d → ℂ) (-k)‖ ≤
      C * 2 ^ (N + Fintype.card d + 2) * M * ((1 + ‖k‖) ^ (Fintype.card d + 1))⁻¹ := by
  have hdecay := one_add_norm_pow_mul_norm_mFourierCoeff_le_mul_inv
    ((mem_smoothFunctions.1 φ.2).of_le (mod_cast le_top)) hM (-k)
  rw [norm_neg] at hdecay
  calc
    ‖c k * mFourierCoeff (φ : UnitAddTorus d → ℂ) (-k)‖
        = ‖c k‖ * ‖mFourierCoeff (φ : UnitAddTorus d → ℂ) (-k)‖ := norm_mul _ _
    _ ≤ C * (1 + ‖k‖) ^ N * ‖mFourierCoeff (φ : UnitAddTorus d → ℂ) (-k)‖ :=
      mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _)
    _ = C * ((1 + ‖k‖) ^ N * ‖mFourierCoeff (φ : UnitAddTorus d → ℂ) (-k)‖) := by ring
    _ ≤ C * (2 ^ (N + Fintype.card d + 2) * M * ((1 + ‖k‖) ^ (Fintype.card d + 1))⁻¹) :=
      mul_le_mul_of_nonneg_left hdecay hC
    _ = C * 2 ^ (N + Fintype.card d + 2) * M * ((1 + ‖k‖) ^ (Fintype.card d + 1))⁻¹ := by ring

private theorem summable_norm_mul_mFourierCoeff_neg {c : (d → ℤ) → ℂ}
    (hc : ∃ (C : ℝ) (N : ℕ), ∀ k, ‖c k‖ ≤ C * (1 + ‖k‖) ^ N) (φ : smoothFunctions d) :
    Summable fun k : d → ℤ ↦ ‖c k * mFourierCoeff (φ : UnitAddTorus d → ℂ) (-k)‖ := by
  obtain ⟨C, N, hcB⟩ := hc
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  have hcB' (k : d → ℤ) : ‖c k‖ ≤ C' * (1 + ‖k‖) ^ N :=
    (hcB k).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_derivBound φ.2 (N + Fintype.card d + 1)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_mul_mFourierCoeff_neg_le hC' hcB' hM)
    (TauCeti.summable_pi_int_inv_one_add_norm_pow.mul_left
      (C' * 2 ^ (N + Fintype.card d + 2) * M))

/-- **Fourier synthesis of periodic distributions.** Every polynomially bounded complex sequence
`c : (d → ℤ) → ℂ` synthesizes a periodic distribution `ofFourierCoeffs c hc` given on smooth test
functions by `φ ↦ ∑' k, c k * mFourierCoeff φ (-k)`. -/
def ofFourierCoeffs (c : (d → ℤ) → ℂ)
    (hc : ∃ (C : ℝ) (N : ℕ), ∀ k : d → ℤ, ‖c k‖ ≤ C * (1 + ‖k‖) ^ N) :
    TorusDistribution d where
  toLinearMap :=
    { toFun := fun φ ↦ ∑' k : d → ℤ, c k * mFourierCoeff (φ : UnitAddTorus d → ℂ) (-k)
      map_add' := fun φ ψ ↦ by
        have hφ := (summable_norm_mul_mFourierCoeff_neg hc φ).of_norm
        have hψ := (summable_norm_mul_mFourierCoeff_neg hc ψ).of_norm
        rw [← hφ.tsum_add hψ]
        refine tsum_congr fun k ↦ ?_
        rw [Submodule.coe_add, mFourierCoeff_add (integrable_of_mem_smoothFunctions φ.2)
          (integrable_of_mem_smoothFunctions ψ.2), mul_add]
      map_smul' := fun r φ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Submodule.coe_smul_of_tower, mFourierCoeff_smul]
        rw [← tsum_mul_left]
        exact tsum_congr fun k ↦ by ring }
  bounded := by
    let C : ℝ := max hc.choose 0
    let N : ℕ := hc.choose_spec.choose
    have hC0 : 0 ≤ C := le_max_right _ 0
    have hcB (k : d → ℤ) : ‖c k‖ ≤ C * (1 + ‖k‖) ^ N :=
      (hc.choose_spec.choose_spec k).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ 0) (by positivity))
    let K : ℝ := ∑' k : d → ℤ, ((1 + ‖k‖) ^ (Fintype.card d + 1))⁻¹
    refine ⟨C * 2 ^ (N + Fintype.card d + 2) * K, N + Fintype.card d + 1, fun φ M hM ↦ ?_⟩
    have hsum : Summable fun k : d → ℤ ↦
        C * 2 ^ (N + Fintype.card d + 2) * M * ((1 + ‖k‖) ^ (Fintype.card d + 1))⁻¹ :=
      TauCeti.summable_pi_int_inv_one_add_norm_pow.mul_left
        (C * 2 ^ (N + Fintype.card d + 2) * M)
    calc
      ‖∑' k : d → ℤ, c k * mFourierCoeff (φ : UnitAddTorus d → ℂ) (-k)‖
          ≤ ∑' k : d → ℤ, ‖c k * mFourierCoeff (φ : UnitAddTorus d → ℂ) (-k)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_mul_mFourierCoeff_neg hc φ)
      _ ≤ ∑' k : d → ℤ,
            C * 2 ^ (N + Fintype.card d + 2) * M * ((1 + ‖k‖) ^ (Fintype.card d + 1))⁻¹ :=
        (summable_norm_mul_mFourierCoeff_neg hc φ).tsum_le_tsum
          (norm_mul_mFourierCoeff_neg_le hC0 hcB hM) hsum
      _ = C * 2 ^ (N + Fintype.card d + 2) * K * M := by
        rw [tsum_mul_left]; dsimp only [K]; ring

/-- Evaluation of `ofFourierCoeffs c hc` on a smooth test function `φ`. -/
theorem ofFourierCoeffs_apply (c : (d → ℤ) → ℂ)
    (hc : ∃ (C : ℝ) (N : ℕ), ∀ k : d → ℤ, ‖c k‖ ≤ C * (1 + ‖k‖) ^ N)
    (φ : smoothFunctions d) :
    ofFourierCoeffs c hc φ =
      ∑' k : d → ℤ, c k * mFourierCoeff (φ : UnitAddTorus d → ℂ) (-k) := by
  rfl

/-- The distributional Fourier coefficients of `ofFourierCoeffs c hc` recover `c`. -/
@[simp, grind =]
theorem fourierCoeff_ofFourierCoeffs (c : (d → ℤ) → ℂ)
    (hc : ∃ (C : ℝ) (N : ℕ), ∀ k : d → ℤ, ‖c k‖ ≤ C * (1 + ‖k‖) ^ N) (k : d → ℤ) :
    (ofFourierCoeffs c hc).fourierCoeff k = c k := by
  classical
  rw [fourierCoeff_def, ofFourierCoeffs_apply, coe_mFourierSmooth]
  rw [tsum_eq_single k]
  · simp [mFourierCoeff_mFourier]
  · intro m hm
    have hne : -k ≠ -m := neg_injective.ne hm.symm
    simp [mFourierCoeff_mFourier, hne]

/-- Every periodic distribution is synthesized from its own distributional Fourier coefficients. -/
@[simp]
theorem ofFourierCoeffs_fourierCoeff (u : TorusDistribution d)
    (hu : ∃ (C : ℝ) (N : ℕ), ∀ k : d → ℤ, ‖u.fourierCoeff k‖ ≤ C * (1 + ‖k‖) ^ N) :
    ofFourierCoeffs u.fourierCoeff hu = u :=
  ext_fourierCoeff (fourierCoeff_ofFourierCoeffs u.fourierCoeff hu)

end TorusDistribution

end Fourier

/-! ### 3. Canonical Embeddings of $L^1$, $L^2$, and $C^\infty$ -/

section Embeddings

variable {d : Type*} [Fintype d]

namespace TorusDistribution

private lemma norm_smooth_le_of_derivBound_zero {φ : smoothFunctions d} {M : ℝ}
    (hM : DerivBound 0 M (φ : UnitAddTorus d → ℂ)) (z : UnitAddTorus d) :
    ‖(φ : UnitAddTorus d → ℂ) z‖ ≤ M := by
  obtain ⟨x, rfl⟩ := surjective_coe z
  simpa only [norm_iteratedFDeriv_zero] using hM.norm_iteratedFDeriv_le le_rfl x

private lemma integrable_mul_smooth {f : UnitAddTorus d → ℂ} (hf : Integrable f)
    (φ : smoothFunctions d) :
    Integrable fun x : UnitAddTorus d ↦ f x * (φ : UnitAddTorus d → ℂ) x := by
  obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_derivBound φ.2 0
  have hφ := norm_smooth_le_of_derivBound_zero hM
  exact (hf.bdd_smul M (continuous_of_mem_smoothFunctions φ.2).aestronglyMeasurable
    (Eventually.of_forall hφ)).congr
      (Eventually.of_forall fun x ↦ by simp [smul_eq_mul, mul_comm])

/-- **Regular periodic distribution** associated to an integrable function `f : UnitAddTorus d → ℂ`,
acting on smooth test functions by `φ ↦ ∫ x, f x * φ x`. -/
def ofIntegrable (f : UnitAddTorus d → ℂ) (hf : Integrable f) : TorusDistribution d where
  toLinearMap :=
    { toFun := fun φ ↦ ∫ x : UnitAddTorus d, f x * (φ : UnitAddTorus d → ℂ) x
      map_add' := fun φ ψ ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add]
        exact integral_add (integrable_mul_smooth hf φ) (integrable_mul_smooth hf ψ)
      map_smul' := fun c φ ↦ by
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h : (fun x : UnitAddTorus d ↦ f x * (c * (φ : UnitAddTorus d → ℂ) x)) =
            fun x ↦ c * (f x * (φ : UnitAddTorus d → ℂ) x) :=
          funext fun _ ↦ mul_left_comm _ _ _
        rw [h, integral_const_mul] }
  bounded := by
    refine ⟨∫ x : UnitAddTorus d, ‖f x‖, 0, fun φ M hM ↦ ?_⟩
    have hφ := norm_smooth_le_of_derivBound_zero hM
    calc
      ‖∫ x : UnitAddTorus d, f x * (φ : UnitAddTorus d → ℂ) x‖
          ≤ ∫ x : UnitAddTorus d, ‖f x * (φ : UnitAddTorus d → ℂ) x‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x : UnitAddTorus d, ‖f x‖ * M := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hf.norm.mul_const M) (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hφ x) (norm_nonneg (f x))
      _ = (∫ x : UnitAddTorus d, ‖f x‖) * M := integral_mul_const M _

/-- Definitional evaluation of `ofIntegrable f hf` on `φ`. -/
@[simp, grind =]
theorem ofIntegrable_apply (f : UnitAddTorus d → ℂ) (hf : Integrable f) (φ : smoothFunctions d) :
    ofIntegrable f hf φ = ∫ x : UnitAddTorus d, f x * (φ : UnitAddTorus d → ℂ) x := by
  rfl

/-- Almost-everywhere congruence for `ofIntegrable`. -/
theorem ofIntegrable_congr_ae {f g : UnitAddTorus d → ℂ} {hf : Integrable f} {hg : Integrable g}
    (h : f =ᵐ[volume] g) : ofIntegrable f hf = ofIntegrable g hg := by
  refine ext_apply fun φ ↦ integral_congr_ae (h.mono fun x hx ↦ ?_)
  dsimp only; rw [hx]

@[simp]
theorem ofIntegrable_zero : ofIntegrable (0 : UnitAddTorus d → ℂ) (integrable_zero _ _ _) = 0 :=
  ext_apply fun _ ↦ by simp

theorem ofIntegrable_add {f g : UnitAddTorus d → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ofIntegrable (f + g) (hf.add hg) = ofIntegrable f hf + ofIntegrable g hg := by
  refine ext_apply fun φ ↦ ?_
  simp only [ofIntegrable_apply, add_apply, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_smooth hf φ) (integrable_mul_smooth hg φ)

theorem ofIntegrable_smul (c : ℂ) {f : UnitAddTorus d → ℂ} (hf : Integrable f) :
    ofIntegrable (c • f) (hf.smul c) = c • ofIntegrable f hf := by
  refine ext_apply fun φ ↦ ?_
  simp only [ofIntegrable_apply, smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    integral_const_mul]

/-- The distributional Fourier coefficients of `ofIntegrable f hf` coincide with the classical
Fourier coefficients `UnitAddTorus.mFourierCoeff f`. -/
@[simp, grind =]
theorem fourierCoeff_ofIntegrable (f : UnitAddTorus d → ℂ) (hf : Integrable f) (k : d → ℤ) :
    (ofIntegrable f hf).fourierCoeff k = mFourierCoeff f k := by
  rw [fourierCoeff_def, ofIntegrable_apply, coe_mFourierSmooth,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_comm])

private theorem ae_eq_zero_of_mFourierCoeff_eq_zero {f : UnitAddTorus d → ℂ} (hf : Integrable f)
    (h0 : ∀ k : d → ℤ, mFourierCoeff f k = 0) : f =ᵐ[volume] 0 := by
  have hint_cont (g : C(UnitAddTorus d, ℂ)) : ∫ x : UnitAddTorus d, f x * g x = 0 := by
    let Φ : C(UnitAddTorus d, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
      { toFun := fun ψ ↦ ∫ x : UnitAddTorus d, f x * ψ x
        map_add' := fun ψ₁ ψ₂ ↦ by
          simp only [ContinuousMap.add_apply, mul_add]
          exact integral_add
            ((hf.bdd_smul ‖ψ₁‖ ψ₁.continuous.aestronglyMeasurable
              (Eventually.of_forall fun x ↦ ψ₁.norm_coe_le_norm x)).congr
                (Eventually.of_forall fun x ↦ by simp [smul_eq_mul, mul_comm]))
            ((hf.bdd_smul ‖ψ₂‖ ψ₂.continuous.aestronglyMeasurable
              (Eventually.of_forall fun x ↦ ψ₂.norm_coe_le_norm x)).congr
                (Eventually.of_forall fun x ↦ by simp [smul_eq_mul, mul_comm]))
        map_smul' := fun c ψ ↦ by
          simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hmul : (fun x ↦ f x * (c * ψ x)) = fun x ↦ c * (f x * ψ x) :=
            funext fun _ ↦ mul_left_comm _ _ _
          rw [hmul, integral_const_mul] }
      (∫ x : UnitAddTorus d, ‖f x‖)
      (fun ψ ↦ by
        calc
          ‖∫ x : UnitAddTorus d, f x * ψ x‖
              ≤ ∫ x : UnitAddTorus d, ‖f x * ψ x‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x : UnitAddTorus d, ‖f x‖ * ‖ψ‖ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hf.norm.mul_const ‖ψ‖) (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm x) (norm_nonneg _)
          _ = (∫ x : UnitAddTorus d, ‖f x‖) * ‖ψ‖ := integral_mul_const ‖ψ‖ _)
    have hker_span : Submodule.span ℂ (Set.range (mFourier (d := d))) ≤
        LinearMap.ker Φ.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change ∫ x : UnitAddTorus d, f x * mFourier k x = 0
      have hk := h0 (-k)
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_neg] at hk
      simpa only [smul_eq_mul, mul_comm] using hk
    have hker_clos :
        (Submodule.span ℂ (Set.range (mFourier (d := d)))).topologicalClosure ≤
          LinearMap.ker Φ.toLinearMap :=
      Submodule.topologicalClosure_minimal _ hker_span Φ.isClosed_ker
    have htop : LinearMap.ker Φ.toLinearMap = ⊤ := by
      apply top_unique
      rwa [span_mFourier_closure_eq_top] at hker_clos
    have hg : g ∈ LinearMap.ker Φ.toLinearMap := htop.symm ▸ Submodule.mem_top
    exact hg
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hf fun s hs ↦ ?_
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · let g : ℕ → C(UnitAddTorus d, ℂ) := fun n ↦
      { toFun := fun x ↦ ((max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist x s) : ℝ) : ℂ)
        continuous_toFun := by fun_prop }
    have hg_bound (n : ℕ) (x : UnitAddTorus d) : ‖g n x‖ ≤ 1 := by
      simp only [g, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs]
      have h0 : 0 ≤ max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist x s) := le_max_left _ _
      have h1 : max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist x s) ≤ 1 :=
        max_le zero_le_one (sub_le_self 1 (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg))
      rw [abs_of_nonneg h0]
      exact h1
    have hg_lim (x : UnitAddTorus d) :
        Tendsto (fun n ↦ f x * g n x) atTop (𝓝 (s.indicator f x)) := by
      by_cases hxs : x ∈ s
      · have hd : Metric.infDist x s = 0 := Metric.infDist_zero_of_mem hxs
        simp [g, hd, Set.indicator_of_mem hxs]
      · rw [Set.indicator_of_notMem hxs]
        have hd : 0 < Metric.infDist x s := (hs.notMem_iff_infDist_pos hne).1 hxs
        apply tendsto_const_nhds.congr'
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x s)
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hle : 1 - (n : ℝ) * Metric.infDist x s ≤ 0 := by
          have h1 : 1 < (N : ℝ) * Metric.infDist x s := (div_lt_iff₀ hd).1 hN
          have h2 : (N : ℝ) * Metric.infDist x s ≤ (n : ℝ) * Metric.infDist x s :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hd.le
          linarith
        simp [g, max_eq_left hle]
    have hlim_int : Tendsto (fun n ↦ ∫ x : UnitAddTorus d, f x * g n x) atTop
        (𝓝 (∫ x : UnitAddTorus d, s.indicator f x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
        (fun n ↦ hf.aestronglyMeasurable.mul (g n).continuous.aestronglyMeasurable)
        hf.norm (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall hg_lim)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg (f x)) (hg_bound n x)
    have hzero_seq : (fun n ↦ ∫ x : UnitAddTorus d, f x * g n x) = fun _ ↦ 0 :=
      funext fun n ↦ hint_cont (g n)
    rw [hzero_seq] at hlim_int
    rw [← integral_indicator hs.measurableSet]
    exact tendsto_nhds_unique hlim_int tendsto_const_nhds

/-- **Injectivity of `ofIntegrable` up to almost-everywhere equality.** Two integrable functions on
`UnitAddTorus d` induce the same periodic distribution if and only if they are equal almost
everywhere with respect to `volume`. -/
theorem ofIntegrable_injective_ae {f g : UnitAddTorus d → ℂ} {hf : Integrable f}
    {hg : Integrable g} (h : ofIntegrable f hf = ofIntegrable g hg) : f =ᵐ[volume] g := by
  rw [← sub_ae_eq_zero]
  refine ae_eq_zero_of_mFourierCoeff_eq_zero (hf.sub hg) fun k ↦ ?_
  have hsub : f - g = f + (-1 : ℂ) • g := by ext x; simp [sub_eq_add_neg]
  rw [hsub, mFourierCoeff_add hf (hg.smul (-1)), mFourierCoeff_smul,
    ← fourierCoeff_ofIntegrable f hf k, ← fourierCoeff_ofIntegrable g hg k, h]
  simp

/-- **Canonical complex-linear embedding** of $L^2(\mathbb{T}^d)$ into `TorusDistribution d`. -/
def ofL2 : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) →ₗ[ℂ] TorusDistribution d where
  toFun f := ofIntegrable f ((Lp.memLp f).integrable one_le_two)
  map_add' f g := by
    have hf : Integrable f := (Lp.memLp f).integrable one_le_two
    have hg : Integrable g := (Lp.memLp g).integrable one_le_two
    exact (ofIntegrable_congr_ae (hf := (Lp.memLp (f + g)).integrable one_le_two)
      (hg := hf.add hg) (Lp.coeFn_add f g)).trans (ofIntegrable_add hf hg)
  map_smul' c f := by
    simp only [RingHom.id_apply]
    have hf : Integrable f := (Lp.memLp f).integrable one_le_two
    exact (ofIntegrable_congr_ae (hf := (Lp.memLp (c • f)).integrable one_le_two)
      (hg := hf.smul c) (Lp.coeFn_smul c f)).trans (ofIntegrable_smul c hf)

@[simp, grind =]
theorem ofL2_apply (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (φ : smoothFunctions d) :
    ofL2 f φ = ∫ x : UnitAddTorus d, f x * (φ : UnitAddTorus d → ℂ) x := by
  rfl

@[simp, grind =]
theorem fourierCoeff_ofL2 (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    (ofL2 f).fourierCoeff k = mFourierCoeff f k :=
  fourierCoeff_ofIntegrable f ((Lp.memLp f).integrable one_le_two) k

/-- The canonical embedding `ofL2 : L²(UnitAddTorus d, ℂ) →ₗ[ℂ] TorusDistribution d` is
injective. -/
theorem ofL2_injective : Function.Injective (ofL2 (d := d)) := fun f g h ↦
  UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ by
    rw [← fourierCoeff_ofL2, ← fourierCoeff_ofL2, h]

/-- **Regular periodic distribution** associated to a smooth function `f : smoothFunctions d`. -/
def ofSmooth (f : smoothFunctions d) : TorusDistribution d :=
  ofIntegrable (f : UnitAddTorus d → ℂ) (integrable_of_mem_smoothFunctions f.2)

/-- Definitional unfolding of `ofSmooth`. -/
theorem ofSmooth_def (f : smoothFunctions d) :
    ofSmooth f = ofIntegrable (f : UnitAddTorus d → ℂ) (integrable_of_mem_smoothFunctions f.2) := by
  rfl

@[simp, grind =]
theorem ofSmooth_apply (f φ : smoothFunctions d) :
    ofSmooth f φ =
      ∫ x : UnitAddTorus d, (f : UnitAddTorus d → ℂ) x * (φ : UnitAddTorus d → ℂ) x := by
  rfl

@[simp, grind =]
theorem fourierCoeff_ofSmooth (f : smoothFunctions d) (k : d → ℤ) :
    (ofSmooth f).fourierCoeff k = mFourierCoeff (f : UnitAddTorus d → ℂ) k :=
  fourierCoeff_ofIntegrable (f : UnitAddTorus d → ℂ) (integrable_of_mem_smoothFunctions f.2) k

@[simp]
theorem ofSmooth_zero : ofSmooth (0 : smoothFunctions d) = 0 := by
  rw [ofSmooth_def]; exact ofIntegrable_zero

theorem ofSmooth_add (f g : smoothFunctions d) :
    ofSmooth (f + g) = ofSmooth f + ofSmooth g :=
  ofIntegrable_add (integrable_of_mem_smoothFunctions f.2)
    (integrable_of_mem_smoothFunctions g.2)

theorem ofSmooth_smul (c : ℂ) (f : smoothFunctions d) :
    ofSmooth (c • f) = c • ofSmooth f :=
  ofIntegrable_smul c (integrable_of_mem_smoothFunctions f.2)

/-- The canonical embedding `ofSmooth : smoothFunctions d → TorusDistribution d` is injective. -/
theorem ofSmooth_injective : Function.Injective (ofSmooth (d := d)) := fun f g h ↦ by
  ext1
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq f.2 g.2 fun k ↦ ?_
  rw [← fourierCoeff_ofSmooth, ← fourierCoeff_ofSmooth, h]

end TorusDistribution

end Embeddings

/-! ### 4. Translation, Directional Derivatives, and Convolution of Periodic Distributions -/

section Operations

variable {d : Type*} [Fintype d]

/-- Translating a smooth periodic function `f` by `-y` preserves membership in
`smoothFunctions d`. -/
theorem sub_mem_smoothFunctions (y : UnitAddTorus d) {f : UnitAddTorus d → ℂ}
    (hf : f ∈ smoothFunctions d) : (fun z ↦ f (z - y)) ∈ smoothFunctions d := by
  obtain ⟨v, rfl⟩ := surjective_coe y
  rw [mem_smoothFunctions]
  have heq : (fun x : d → ℝ ↦ f ((fun i ↦ (x i : UnitAddCircle)) -
      fun i ↦ (v i : UnitAddCircle))) =
      fun x : d → ℝ ↦ (fun w : d → ℝ ↦ f fun i ↦ (w i : UnitAddCircle)) (x - v) := by
    funext x; congr 1
  rw [heq]
  exact (mem_smoothFunctions.1 hf).comp (contDiff_id.sub contDiff_const)

private theorem derivBound_sub_right (y : UnitAddTorus d) {N : ℕ} {M : ℝ}
    {f : UnitAddTorus d → ℂ} (hM : DerivBound N M f) :
    DerivBound N M (fun z ↦ f (z - y)) := by
  obtain ⟨v, rfl⟩ := surjective_coe y
  rw [derivBound_iff]
  intro j hj x
  let F : (d → ℝ) → ℂ := fun u ↦ f fun i ↦ (u i : UnitAddCircle)
  have heq : (fun w : d → ℝ ↦ f ((fun i ↦ (w i : UnitAddCircle)) -
      fun i ↦ (v i : UnitAddCircle))) = fun w : d → ℝ ↦ F (w - v) := by
    funext w; congr 1
  rw [heq, iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := F) j v x]
  exact hM.norm_iteratedFDeriv_le hj (x - v)

private def translateSmooth (y : UnitAddTorus d) (φ : smoothFunctions d) : smoothFunctions d :=
  ⟨fun z ↦ (φ : UnitAddTorus d → ℂ) (z - y), sub_mem_smoothFunctions y φ.2⟩

namespace TorusDistribution

/-- **Translation operator** on `TorusDistribution d` by `y : UnitAddTorus d`, defined on smooth
test functions by `(translate y u) φ = u ⟨fun z ↦ φ (z - y), _⟩` so that on regular functions it
corresponds to the shift `x ↦ f (x + y)`. -/
def translate (y : UnitAddTorus d) : TorusDistribution d →ₗ[ℂ] TorusDistribution d where
  toFun u :=
    { toLinearMap :=
        { toFun := fun φ ↦ u (translateSmooth y φ)
          map_add' := fun φ ψ ↦ by
            have h : translateSmooth y (φ + ψ) = translateSmooth y φ + translateSmooth y ψ := by
              ext z; rfl
            rw [h, map_add]
          map_smul' := fun c φ ↦ by
            have h : translateSmooth y (c • φ) = c • translateSmooth y φ := by
              ext z; rfl
            rw [h, map_smul, RingHom.id_apply] }
      bounded := by
        obtain ⟨C, N, hB⟩ := u.bounded
        refine ⟨C, N, fun φ M hM ↦ hB (translateSmooth y φ) M ?_⟩
        exact derivBound_sub_right y hM }
  map_add' _ _ := ext_apply fun _ ↦ rfl
  map_smul' _ _ := ext_apply fun _ ↦ rfl

/-- Evaluation of `translate y u` on a smooth test function `φ`. -/
@[simp, grind =]
theorem translate_apply (y : UnitAddTorus d) (u : TorusDistribution d) (φ : smoothFunctions d) :
    translate y u φ =
      u ⟨fun z ↦ (φ : UnitAddTorus d → ℂ) (z - y), sub_mem_smoothFunctions y φ.2⟩ := by
  rfl

/-- **Fourier coefficients of a translated distribution.** Translating `u` by `y` multiplies its
`k`-th Fourier coefficient by `mFourier k y`. -/
@[simp, grind =]
theorem fourierCoeff_translate (y : UnitAddTorus d) (u : TorusDistribution d) (k : d → ℤ) :
    (translate y u).fourierCoeff k = mFourier k y * u.fourierCoeff k := by
  rw [fourierCoeff_def, translate_apply]
  have hchar : (⟨fun z ↦ (mFourierSmooth (-k) : UnitAddTorus d → ℂ) (z - y),
      sub_mem_smoothFunctions y (mFourierSmooth (-k)).2⟩ : smoothFunctions d) =
      mFourier k y • mFourierSmooth (-k) := by
    ext z
    simp only [coe_mFourierSmooth, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      sub_eq_add_neg, mFourier_apply_add]
    have hneg : mFourier (-k) (-y) = mFourier k y := by
      obtain ⟨v, rfl⟩ := surjective_coe y
      have hmy : -(fun i ↦ (v i : UnitAddCircle)) = fun i ↦ ((-v i : ℝ) : UnitAddCircle) := by
        ext i; simp
      rw [hmy, mFourier_coe_apply, mFourier_coe_apply]
      congr 1
      simp only [Pi.neg_apply, Int.cast_neg, Complex.ofReal_neg, neg_mul_neg]
    rw [hneg, mul_comm]
  rw [hchar, map_smul, smul_eq_mul, fourierCoeff_def]

private lemma mFourier_apply_zero (k : d → ℤ) : mFourier k (0 : UnitAddTorus d) = 1 := by
  have h0 : (0 : UnitAddTorus d) = fun _ ↦ ((0 : ℝ) : UnitAddCircle) := by ext i; simp
  rw [h0, mFourier_coe_apply]
  simp

/-- Translation by `0` acts as the identity on `TorusDistribution d`. -/
@[simp]
theorem translate_zero (u : TorusDistribution d) : translate 0 u = u := by
  refine ext_fourierCoeff fun k ↦ ?_
  rw [fourierCoeff_translate, mFourier_apply_zero, one_mul]

/-- Translation satisfies the additive group action law
`translate (y₁ + y₂) u = translate y₁ (translate y₂ u)`. -/
theorem translate_add (y₁ y₂ : UnitAddTorus d) (u : TorusDistribution d) :
    translate (y₁ + y₂) u = translate y₁ (translate y₂ u) := by
  refine ext_fourierCoeff fun k ↦ ?_
  simp only [fourierCoeff_translate, mFourier_apply_add, mul_assoc]

/-- On regular integrable distributions, `translate y` corresponds to shifting the function by
`+ y`: `translate y (ofIntegrable f hf) = ofIntegrable (fun x ↦ f (x + y)) _`. -/
theorem translate_ofIntegrable (y : UnitAddTorus d) (f : UnitAddTorus d → ℂ) (hf : Integrable f) :
    translate y (ofIntegrable f hf) =
      ofIntegrable (fun x ↦ f (x + y)) (hf.comp_add_right y) := by
  refine ext_fourierCoeff fun k ↦ ?_
  rw [fourierCoeff_translate, fourierCoeff_ofIntegrable, fourierCoeff_ofIntegrable,
    mFourierCoeff_comp_add, smul_eq_mul]

private theorem derivBound_lineDeriv {w : d → ℝ} {N : ℕ} {M : ℝ} {f : UnitAddTorus d → ℂ}
    (hf : f ∈ smoothFunctions d) (hM : DerivBound (N + 1) M f) :
    DerivBound N (‖w‖ * M) (UnitAddTorus.lineDeriv f w) := by
  have hF := mem_smoothFunctions.1 hf
  rw [derivBound_iff]
  intro j hj x
  let ev : ((d → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ w
  have hev_norm : ‖ev‖ ≤ ‖w‖ :=
    ContinuousLinearMap.opNorm_le_bound ev (norm_nonneg w) fun L ↦ by
      simpa only [ev, ContinuousLinearMap.apply_apply, mul_comm] using L.le_opNorm w
  have hlift : (fun y : d → ℝ ↦ UnitAddTorus.lineDeriv f w (fun i ↦ (y i : UnitAddCircle))) =
      ev ∘ fderiv ℝ (fun y : d → ℝ ↦ f fun i ↦ (y i : UnitAddCircle)) :=
    funext fun y ↦ lineDeriv_coe y w (hF.differentiable (by simp) y)
  have hcd : ContDiff ℝ ∞ (fderiv ℝ fun y : d → ℝ ↦ f fun i ↦ (y i : UnitAddCircle)) :=
    (contDiff_infty_iff_fderiv.1 hF).2
  rw [hlift]
  calc
    ‖iteratedFDeriv ℝ j (ev ∘ fderiv ℝ fun y : d → ℝ ↦ f fun i ↦ (y i : UnitAddCircle)) x‖
        ≤ ‖ev‖ *
            ‖iteratedFDeriv ℝ j (fderiv ℝ fun y : d → ℝ ↦ f fun i ↦ (y i : UnitAddCircle)) x‖ :=
      ev.norm_iteratedFDeriv_comp_left hcd.contDiffAt (mod_cast le_top)
    _ ≤ ‖w‖ * ‖iteratedFDeriv ℝ (j + 1) (fun y : d → ℝ ↦ f fun i ↦ (y i : UnitAddCircle)) x‖ := by
      rw [norm_iteratedFDeriv_fderiv]
      exact mul_le_mul_of_nonneg_right hev_norm (norm_nonneg _)
    _ ≤ ‖w‖ * M :=
      mul_le_mul_of_nonneg_left (hM.norm_iteratedFDeriv_le (Nat.add_le_add_right hj 1) x)
        (norm_nonneg w)

private theorem lineDeriv_smooth_add (w : d → ℝ) (φ ψ : smoothFunctions d) :
    (⟨UnitAddTorus.lineDeriv (↑(φ + ψ)) w, lineDeriv_mem_smoothFunctions (φ + ψ).2 w⟩ :
      smoothFunctions d) =
      ⟨UnitAddTorus.lineDeriv φ w, lineDeriv_mem_smoothFunctions φ.2 w⟩ +
        ⟨UnitAddTorus.lineDeriv ψ w, lineDeriv_mem_smoothFunctions ψ.2 w⟩ := by
  apply Subtype.ext
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (lineDeriv_mem_smoothFunctions (φ + ψ).2 w)
    ((⟨UnitAddTorus.lineDeriv φ w, lineDeriv_mem_smoothFunctions φ.2 w⟩ +
      ⟨UnitAddTorus.lineDeriv ψ w, lineDeriv_mem_smoothFunctions ψ.2 w⟩ : smoothFunctions d).2)
    fun n ↦ ?_
  rw [mFourierCoeff_lineDeriv (φ + ψ).2 w n, Submodule.coe_add, Submodule.coe_add,
    mFourierCoeff_add (integrable_of_mem_smoothFunctions (lineDeriv_mem_smoothFunctions φ.2 w))
      (integrable_of_mem_smoothFunctions (lineDeriv_mem_smoothFunctions ψ.2 w)),
    mFourierCoeff_lineDeriv φ.2 w n, mFourierCoeff_lineDeriv ψ.2 w n,
    mFourierCoeff_add (integrable_of_mem_smoothFunctions φ.2)
      (integrable_of_mem_smoothFunctions ψ.2), mul_add]

private theorem lineDeriv_smooth_smul (w : d → ℝ) (c : ℂ) (φ : smoothFunctions d) :
    (⟨UnitAddTorus.lineDeriv (↑(c • φ)) w, lineDeriv_mem_smoothFunctions (c • φ).2 w⟩ :
      smoothFunctions d) =
      c • ⟨UnitAddTorus.lineDeriv φ w, lineDeriv_mem_smoothFunctions φ.2 w⟩ := by
  apply Subtype.ext
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (lineDeriv_mem_smoothFunctions (c • φ).2 w)
    ((c • ⟨UnitAddTorus.lineDeriv φ w, lineDeriv_mem_smoothFunctions φ.2 w⟩ : smoothFunctions d).2)
    fun n ↦ ?_
  rw [mFourierCoeff_lineDeriv (c • φ).2 w n, Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower, mFourierCoeff_smul, mFourierCoeff_smul,
    mFourierCoeff_lineDeriv φ.2 w n, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- **Distributional directional derivative** of `u : TorusDistribution d` along `w : d → ℝ`,
defined by duality `(lineDeriv w u) φ = -u (lineDeriv φ w)`. -/
def lineDeriv (w : d → ℝ) : TorusDistribution d →ₗ[ℂ] TorusDistribution d where
  toFun u :=
    { toLinearMap :=
        { toFun := fun φ ↦ -u ⟨UnitAddTorus.lineDeriv φ w, lineDeriv_mem_smoothFunctions φ.2 w⟩
          map_add' := fun φ ψ ↦ by
            rw [lineDeriv_smooth_add, map_add, neg_add]
          map_smul' := fun c φ ↦ by
            rw [lineDeriv_smooth_smul, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul,
              mul_neg] }
      bounded := by
        obtain ⟨C, N, _, hB⟩ := u.exists_derivBound
        refine ⟨C * ‖w‖, N + 1, fun φ M hM ↦ ?_⟩
        change ‖-u ⟨UnitAddTorus.lineDeriv φ w, lineDeriv_mem_smoothFunctions φ.2 w⟩‖ ≤
          C * ‖w‖ * M
        rw [norm_neg, mul_assoc]
        exact hB _ (‖w‖ * M) (derivBound_lineDeriv φ.2 hM) }
  map_add' _ _ := ext_apply fun _ ↦ neg_add _ _
  map_smul' c u := ext_apply fun φ ↦ by
    change -((c • u) ⟨UnitAddTorus.lineDeriv φ w, _⟩) =
      c * (-u ⟨UnitAddTorus.lineDeriv φ w, _⟩)
    rw [smul_apply, mul_neg]

@[simp, grind =]
theorem lineDeriv_apply (w : d → ℝ) (u : TorusDistribution d) (φ : smoothFunctions d) :
    lineDeriv w u φ = -u ⟨UnitAddTorus.lineDeriv φ w, lineDeriv_mem_smoothFunctions φ.2 w⟩ := by
  rfl

/-- **Fourier coefficients of a distributional directional derivative.** Differentiating `u` in
direction `w` multiplies its `k`-th Fourier coefficient by `2πi ∑ i, k i * w i`. -/
@[simp, grind =]
theorem fourierCoeff_lineDeriv (w : d → ℝ) (u : TorusDistribution d) (k : d → ℤ) :
    (lineDeriv w u).fourierCoeff k =
      (2 * π * I * ∑ i, (k i : ℂ) * w i) * u.fourierCoeff k := by
  rw [fourierCoeff_def, lineDeriv_apply]
  have hchar : (⟨UnitAddTorus.lineDeriv (mFourierSmooth (-k)) w,
      lineDeriv_mem_smoothFunctions (mFourierSmooth (-k)).2 w⟩ : smoothFunctions d) =
      (-(2 * π * I * ∑ i, (k i : ℂ) * w i)) • mFourierSmooth (-k) := by
    apply Subtype.ext
    refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
      (lineDeriv_mem_smoothFunctions (mFourierSmooth (-k)).2 w)
      (((-(2 * π * I * ∑ i, (k i : ℂ) * w i)) • mFourierSmooth (-k)).2) fun n ↦ ?_
    rw [mFourierCoeff_lineDeriv (mFourierSmooth (-k)).2 w n, Submodule.coe_smul_of_tower,
      mFourierCoeff_smul, coe_mFourierSmooth, smul_eq_mul]
    by_cases hnk : n = -k
    · subst hnk
      congr 1
      simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]
    · classical
      simp [mFourierCoeff_mFourier, Ne.symm hnk]
  rw [hchar, map_smul, smul_eq_mul, neg_mul, neg_neg, fourierCoeff_def]

/-- Distributional directional differentiation commutes with the embedding `ofSmooth`. -/
theorem lineDeriv_ofSmooth (w : d → ℝ) (f : smoothFunctions d) :
    lineDeriv w (ofSmooth f) =
      ofSmooth ⟨UnitAddTorus.lineDeriv f w, lineDeriv_mem_smoothFunctions f.2 w⟩ := by
  refine ext_fourierCoeff fun k ↦ ?_
  rw [fourierCoeff_lineDeriv, fourierCoeff_ofSmooth, fourierCoeff_ofSmooth,
    mFourierCoeff_lineDeriv f.2 w k]

/-- The pointwise product of the distributional Fourier coefficients of two periodic distributions
is polynomially bounded. -/
theorem exists_bound_mul_fourierCoeff (u v : TorusDistribution d) :
    ∃ (C : ℝ) (N : ℕ), ∀ k : d → ℤ,
      ‖u.fourierCoeff k * v.fourierCoeff k‖ ≤ C * (1 + ‖k‖) ^ N := by
  obtain ⟨C₁, N₁, _, h₁⟩ := u.exists_bound_norm_fourierCoeff
  obtain ⟨C₂, N₂, _, h₂⟩ := v.exists_bound_norm_fourierCoeff
  refine ⟨C₁ * C₂, N₁ + N₂, fun k ↦ ?_⟩
  calc
    ‖u.fourierCoeff k * v.fourierCoeff k‖
        = ‖u.fourierCoeff k‖ * ‖v.fourierCoeff k‖ := norm_mul _ _
    _ ≤ (C₁ * (1 + ‖k‖) ^ N₁) * (C₂ * (1 + ‖k‖) ^ N₂) :=
      mul_le_mul (h₁ k) (h₂ k) (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * (1 + ‖k‖) ^ (N₁ + N₂) := by rw [pow_add]; ring

/-- **Distributional periodic convolution** of `u, v : TorusDistribution d`, synthesized from the
pointwise product of Fourier coefficients `k ↦ u.fourierCoeff k * v.fourierCoeff k`. -/
def conv (u v : TorusDistribution d) : TorusDistribution d :=
  ofFourierCoeffs (fun k ↦ u.fourierCoeff k * v.fourierCoeff k)
    (exists_bound_mul_fourierCoeff u v)

/-- Definitional unfolding of `TorusDistribution.conv`. -/
theorem conv_def (u v : TorusDistribution d) :
    u.conv v = ofFourierCoeffs (fun k ↦ u.fourierCoeff k * v.fourierCoeff k)
      (exists_bound_mul_fourierCoeff u v) := by
  rfl

/-- **Fourier convolution theorem for periodic distributions.** The `k`-th Fourier coefficient of
`u.conv v` equals `u.fourierCoeff k * v.fourierCoeff k`. -/
@[simp, grind =]
theorem fourierCoeff_conv (u v : TorusDistribution d) (k : d → ℤ) :
    (u.conv v).fourierCoeff k = u.fourierCoeff k * v.fourierCoeff k :=
  fourierCoeff_ofFourierCoeffs _ _ k

/-- Distributional convolution is commutative. -/
theorem conv_comm (u v : TorusDistribution d) : u.conv v = v.conv u :=
  ext_fourierCoeff fun k ↦ by simp [fourierCoeff_conv, mul_comm]

/-- Distributional convolution is associative. -/
theorem conv_assoc (u v w : TorusDistribution d) :
    (u.conv v).conv w = u.conv (v.conv w) :=
  ext_fourierCoeff fun k ↦ by simp [fourierCoeff_conv, mul_assoc]

@[simp]
theorem zero_conv (u : TorusDistribution d) : (0 : TorusDistribution d).conv u = 0 :=
  ext_fourierCoeff fun k ↦ by simp

@[simp]
theorem conv_zero (u : TorusDistribution d) : u.conv 0 = 0 :=
  ext_fourierCoeff fun k ↦ by simp

theorem add_conv (u₁ u₂ v : TorusDistribution d) :
    (u₁ + u₂).conv v = u₁.conv v + u₂.conv v :=
  ext_fourierCoeff fun k ↦ by simp [add_mul]

theorem conv_add (u v₁ v₂ : TorusDistribution d) :
    u.conv (v₁ + v₂) = u.conv v₁ + u.conv v₂ :=
  ext_fourierCoeff fun k ↦ by simp [mul_add]

theorem smul_conv (c : ℂ) (u v : TorusDistribution d) :
    (c • u).conv v = c • (u.conv v) :=
  ext_fourierCoeff fun k ↦ by simp [mul_assoc]

theorem conv_smul (c : ℂ) (u v : TorusDistribution d) :
    u.conv (c • v) = c • (u.conv v) :=
  ext_fourierCoeff fun k ↦ by simp [mul_left_comm]

theorem translate_conv (y : UnitAddTorus d) (u v : TorusDistribution d) :
    translate y (u.conv v) = (translate y u).conv v :=
  ext_fourierCoeff fun k ↦ by simp [mul_assoc]

/-- **Compatibility of distributional and classical $L^1$ convolution.** For integrable functions
`f` and `g` on `UnitAddTorus d`, the distributional convolution of `ofIntegrable f hf` and
`ofIntegrable g hg` equals `ofIntegrable (torusConv f g) _`. -/
theorem conv_ofIntegrable {f g : UnitAddTorus d → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (ofIntegrable f hf).conv (ofIntegrable g hg) =
      ofIntegrable (torusConv f g) (integrable_torusConv hf hg) := by
  refine ext_fourierCoeff fun k ↦ ?_
  rw [fourierCoeff_conv, fourierCoeff_ofIntegrable, fourierCoeff_ofIntegrable,
    fourierCoeff_ofIntegrable, mFourierCoeff_torusConv hf hg k]

end TorusDistribution

end Operations

/-! ### 5. Weak-$*$ Distributional Convergence -/

section Convergence

variable {d : Type*} [Fintype d]

namespace TorusDistribution

/-- **Weak-$*$ distributional convergence** of a sequence `u : ℕ → TorusDistribution d` to
`v : TorusDistribution d`: `u n φ → v φ` in `ℂ` as `n → ∞` for every smooth test function `φ`. -/
def TendstoDist (u : ℕ → TorusDistribution d) (v : TorusDistribution d) : Prop :=
  ∀ φ : smoothFunctions d, Tendsto (fun n ↦ u n φ) atTop (𝓝 (v φ))

/-- Definitional unfolding of `TendstoDist`. -/
theorem tendstoDist_def (u : ℕ → TorusDistribution d) (v : TorusDistribution d) :
    TendstoDist u v = ∀ φ : smoothFunctions d, Tendsto (fun n ↦ u n φ) atTop (𝓝 (v φ)) := by
  rfl

/-- Characterization of `TendstoDist` by test-functionwise convergence. -/
@[grind =]
theorem tendstoDist_iff {u : ℕ → TorusDistribution d} {v : TorusDistribution d} :
    TendstoDist u v ↔ ∀ φ : smoothFunctions d, Tendsto (fun n ↦ u n φ) atTop (𝓝 (v φ)) := by
  rfl

/-- Weak-$*$ distributional limits in `TorusDistribution d` are unique. -/
theorem tendstoDist_unique {u : ℕ → TorusDistribution d} {v₁ v₂ : TorusDistribution d}
    (h₁ : TendstoDist u v₁) (h₂ : TendstoDist u v₂) : v₁ = v₂ :=
  ext_apply fun φ ↦ tendsto_nhds_unique (h₁ φ) (h₂ φ)

/-- Weak-$*$ distributional convergence implies modewise convergence of Fourier coefficients. -/
theorem tendsto_fourierCoeff_of_tendstoDist {u : ℕ → TorusDistribution d}
    {v : TorusDistribution d} (h : TendstoDist u v) (k : d → ℤ) :
    Tendsto (fun n ↦ (u n).fourierCoeff k) atTop (𝓝 (v.fourierCoeff k)) :=
  h (mFourierSmooth (-k))

/-- **Dominated Fourier convergence criterion for `TendstoDist`.** If the distributional Fourier
coefficients `(u n).fourierCoeff k` satisfy a uniform polynomial bound `C * (1 + ‖k‖) ^ N`
independent of `n` and converge modewise to `v.fourierCoeff k`, then `TendstoDist u v`. -/
theorem tendstoDist_of_fourierCoeff_bounded {u : ℕ → TorusDistribution d}
    {v : TorusDistribution d}
    (hbdd : ∃ (C : ℝ) (N : ℕ), ∀ (n : ℕ) (k : d → ℤ),
      ‖(u n).fourierCoeff k‖ ≤ C * (1 + ‖k‖) ^ N)
    (hlim : ∀ k : d → ℤ, Tendsto (fun n ↦ (u n).fourierCoeff k) atTop (𝓝 (v.fourierCoeff k))) :
    TendstoDist u v := by
  obtain ⟨C₀, N, hB⟩ := hbdd
  let C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right C₀ 0
  have hB' (n : ℕ) (k : d → ℤ) : ‖(u n).fourierCoeff k‖ ≤ C * (1 + ‖k‖) ^ N :=
    (hB n k).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))
  rw [tendstoDist_iff]
  intro φ
  obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_derivBound φ.2 (N + Fintype.card d + 1)
  have hsum : Summable fun k : d → ℤ ↦
      C * 2 ^ (N + Fintype.card d + 2) * M * ((1 + ‖k‖) ^ (Fintype.card d + 1))⁻¹ :=
    TauCeti.summable_pi_int_inv_one_add_norm_pow.mul_left
      (C * 2 ^ (N + Fintype.card d + 2) * M)
  have hterm_lim (k : d → ℤ) :
      Tendsto (fun n ↦ (u n).fourierCoeff k * mFourierCoeff (φ : UnitAddTorus d → ℂ) (-k))
        atTop (𝓝 (v.fourierCoeff k * mFourierCoeff (φ : UnitAddTorus d → ℂ) (-k))) :=
    (hlim k).mul_const _
  have hdom : ∀ᶠ n in atTop, ∀ k : d → ℤ,
      ‖(u n).fourierCoeff k * mFourierCoeff (φ : UnitAddTorus d → ℂ) (-k)‖ ≤
        C * 2 ^ (N + Fintype.card d + 2) * M * ((1 + ‖k‖) ^ (Fintype.card d + 1))⁻¹ :=
    Eventually.of_forall fun n k ↦ norm_mul_mFourierCoeff_neg_le hC (hB' n) hM k
  have htann := tendsto_tsum_of_dominated_convergence hsum hterm_lim hdom
  simpa only [← apply_eq_tsum_neg] using htann

end TorusDistribution

end Convergence

/-! ### 6. Periodic Dirac Delta Witness, Convolution Identity, and Separation -/

section Dirac

variable {d : Type*} [Fintype d]

namespace TorusDistribution

/-- **Periodic Dirac delta distribution** centered at `x₀ : UnitAddTorus d`, evaluating smooth
periodic test functions at `x₀`: `dirac x₀ φ = φ x₀`. -/
def dirac (x₀ : UnitAddTorus d) : TorusDistribution d where
  toLinearMap :=
    { toFun := fun φ ↦ (φ : UnitAddTorus d → ℂ) x₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  bounded := by
    refine ⟨1, 0, fun φ M hM ↦ ?_⟩
    rw [one_mul]
    exact norm_smooth_le_of_derivBound_zero hM x₀

/-- Definitional unfolding of `dirac`. -/
@[simp, grind =]
theorem dirac_apply (x₀ : UnitAddTorus d) (φ : smoothFunctions d) :
    dirac x₀ φ = (φ : UnitAddTorus d → ℂ) x₀ := by
  rfl

/-- The `k`-th distributional Fourier coefficient of `dirac x₀` is `mFourier (-k) x₀`. -/
@[simp, grind =]
theorem fourierCoeff_dirac (x₀ : UnitAddTorus d) (k : d → ℤ) :
    (dirac x₀).fourierCoeff k = mFourier (-k) x₀ := by
  rw [fourierCoeff_def, dirac_apply, coe_mFourierSmooth]

/-- Every Fourier coefficient of `dirac 0` equals `1`. -/
@[grind =]
theorem fourierCoeff_dirac_zero (k : d → ℤ) :
    (dirac (0 : UnitAddTorus d)).fourierCoeff k = 1 := by
  rw [fourierCoeff_dirac, mFourier_apply_zero]

/-- Translating `dirac x₀` by `y` shifts the center to `x₀ - y`: in particular,
`translate (-y) (dirac 0) = dirac y`. -/
theorem translate_dirac (y x₀ : UnitAddTorus d) :
    translate y (dirac x₀) = dirac (x₀ - y) :=
  ext_apply fun _ ↦ rfl

/-- `dirac 0` is the left identity for distributional periodic convolution. -/
@[simp]
theorem dirac_zero_conv (u : TorusDistribution d) :
    (dirac (0 : UnitAddTorus d)).conv u = u :=
  ext_fourierCoeff fun k ↦ by rw [fourierCoeff_conv, fourierCoeff_dirac_zero, one_mul]

/-- `dirac 0` is the right identity for distributional periodic convolution. -/
@[simp]
theorem conv_dirac_zero (u : TorusDistribution d) :
    u.conv (dirac (0 : UnitAddTorus d)) = u :=
  ext_fourierCoeff fun k ↦ by rw [fourierCoeff_conv, fourierCoeff_dirac_zero, mul_one]

/-- Every periodic Dirac delta distribution is nonzero. -/
theorem dirac_ne_zero (x₀ : UnitAddTorus d) : dirac x₀ ≠ 0 := fun h ↦ by
  have h1 := congr_arg (fun u : TorusDistribution d ↦ u.fourierCoeff 0) h
  simp [fourierCoeff_dirac, mFourier_zero] at h1

/-- The regular distribution of the constant function `1` is nonzero. -/
theorem ofIntegrable_one_ne_zero :
    ofIntegrable (fun _ : UnitAddTorus d ↦ (1 : ℂ)) (integrable_const 1) ≠ 0 := fun h ↦ by
  have h1 := congr_arg (fun u : TorusDistribution d ↦ u.fourierCoeff 0) h
  simp [fourierCoeff_ofIntegrable, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    mFourier_zero, MeasureTheory.probReal_univ] at h1

/-- **Separation from $C^\infty(\mathbb{T}^d)$.** In positive dimension `[Nonempty d]`, no periodic
Dirac delta distribution `dirac x₀` arises from a smooth function via `ofSmooth`. -/
theorem dirac_ne_ofSmooth [Nonempty d] (x₀ : UnitAddTorus d) (f : smoothFunctions d) :
    dirac x₀ ≠ ofSmooth f := fun h ↦ by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty d›
  obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_derivBound f.2 1
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * M)
  let k : d → ℤ := Pi.single i₀ (N : ℤ)
  have hk_norm : ‖k‖ = (N : ℝ) := by
    simp [k, Pi.norm_single]
  have hdecay := one_add_norm_pow_mul_norm_mFourierCoeff_le
    ((mem_smoothFunctions.1 f.2).of_le (mod_cast le_top)) hM k
  have hf_eq : ‖mFourierCoeff (f : UnitAddTorus d → ℂ) k‖ = 1 := by
    have hc := congr_arg (fun u : TorusDistribution d ↦ ‖u.fourierCoeff k‖) h
    simpa only [fourierCoeff_dirac, norm_mFourier_apply, fourierCoeff_ofSmooth] using hc.symm
  rw [pow_one, hk_norm, hf_eq, mul_one] at hdecay
  have hM0 : 0 ≤ M := hM.nonneg
  norm_num at hdecay
  linarith

/-- **Riemann--Lebesgue decay on $\mathbb{T}^d$ along unbounded frequency sequences.** For any
integrable function `f : UnitAddTorus d → ℂ` and any sequence `k : ℕ → d → ℤ` with
`‖k n‖ → ∞`, the Fourier coefficients `mFourierCoeff f (k n)` converge to `0`. -/
theorem tendsto_mFourierCoeff_of_tendsto_norm_atTop {f : UnitAddTorus d → ℂ} (hf : Integrable f)
    {k : ℕ → d → ℤ} (hk : Tendsto (fun n ↦ ‖k n‖) atTop atTop) :
    Tendsto (fun n ↦ mFourierCoeff f (k n)) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  let fL1 : Lp ℂ 1 (volume : Measure (UnitAddTorus d)) := hf.toL1 f
  have hd_cont : DenseRange (ContinuousMap.toLp (E := ℂ) 1
      (volume : Measure (UnitAddTorus d)) ℂ) :=
    ContinuousMap.toLp_denseRange ℂ volume ℂ (by norm_num)
  obtain ⟨g, hg⟩ : ∃ g : C(UnitAddTorus d, ℂ),
      dist fL1 (ContinuousMap.toLp (E := ℂ) 1 volume ℂ g) < ε / 2 := by
    obtain ⟨y, ⟨g, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 (hd_cont fL1) (ε / 2) (half_pos hε)
    exact ⟨g, hy⟩
  have hspan : g ∈ (Submodule.span ℂ (Set.range (mFourier (d := d)))).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]; trivial
  obtain ⟨P, hP_mem, hPg⟩ := Metric.mem_closure_iff.1 hspan (ε / 2) (half_pos hε)
  obtain ⟨s, c, rfl⟩ : ∃ (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ),
      P = ∑ m ∈ s, c m • mFourier m := by
    refine Submodule.span_induction (p := fun Q _ ↦ ∃ (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ),
      Q = ∑ m ∈ s, c m • mFourier m) ?_ ?_ ?_ ?_ hP_mem
    · rintro _ ⟨m, rfl⟩
      exact ⟨{m}, Pi.single m 1, by simp⟩
    · exact ⟨∅, 0, by simp⟩
    · rintro _ _ _ _ ⟨s₁, c₁, rfl⟩ ⟨s₂, c₂, rfl⟩
      refine ⟨s₁ ∪ s₂, fun m ↦ (if m ∈ s₁ then c₁ m else 0) + (if m ∈ s₂ then c₂ m else 0), ?_⟩
      simp only [add_smul, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left]
        · exact Finset.sum_congr rfl fun m hm ↦ by simp [hm]
        · intro m _ hm; simp [hm]
      · rw [← Finset.sum_subset Finset.subset_union_right]
        · exact Finset.sum_congr rfl fun m hm ↦ by simp [hm]
        · intro m _ hm; simp [hm]
    · rintro a _ _ ⟨s, c, rfl⟩
      exact ⟨s, fun m ↦ a * c m, by simp [Finset.smul_sum, mul_smul]⟩
  have hfP_L1 : ∫ x : UnitAddTorus d, ‖f x - (∑ m ∈ s, c m • mFourier m) x‖ < ε := by
    let P_cont : C(UnitAddTorus d, ℂ) := ∑ m ∈ s, c m • mFourier m
    let PL1 : Lp ℂ 1 (volume : Measure (UnitAddTorus d)) :=
      ContinuousMap.toLp (E := ℂ) 1 volume ℂ P_cont
    have hdist_Pg : dist PL1 (ContinuousMap.toLp (E := ℂ) 1 volume ℂ g) < ε / 2 := by
      rw [dist_eq_norm]
      change ‖ContinuousMap.toLp (E := ℂ) 1 volume ℂ P_cont -
        ContinuousMap.toLp (E := ℂ) 1 volume ℂ g‖ < ε / 2
      rw [← ContinuousLinearMap.map_sub]
      refine (ContinuousLinearMap.le_opNorm _ (P_cont - g)).trans_lt ?_
      have hop : ‖ContinuousMap.toLp (E := ℂ) 1 (volume : Measure (UnitAddTorus d)) ℂ‖ ≤ 1 := by
        have hle :=
          ContinuousMap.toLp_norm_le (α := UnitAddTorus d) (E := ℂ) (𝕜 := ℂ) (p := 1) volume
        have hmu : (measureUnivNNReal (volume : Measure (UnitAddTorus d)) : ℝ) = 1 := by
          rw [measureUnivNNReal, measure_univ, ENNReal.toNNReal_one, NNReal.coe_one]
        simpa [hmu] using hle
      have hnorm_Pg : ‖P_cont - g‖ < ε / 2 := by rwa [dist_comm, dist_eq_norm] at hPg
      calc
        ‖ContinuousMap.toLp (E := ℂ) 1 (volume : Measure (UnitAddTorus d)) ℂ‖ * ‖P_cont - g‖
            ≤ 1 * ‖P_cont - g‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
        _ < ε / 2 := by simpa using hnorm_Pg
    have hdist_fP : ‖fL1 - PL1‖ < ε := by
      rw [← dist_eq_norm]
      calc
        dist fL1 PL1 ≤ dist fL1 (ContinuousMap.toLp (E := ℂ) 1 volume ℂ g) +
            dist (ContinuousMap.toLp (E := ℂ) 1 volume ℂ g) PL1 := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
          rw [dist_comm _ PL1]
          exact add_lt_add hg hdist_Pg
        _ = ε := add_halves ε
    have hsub_int : Integrable (fun x : UnitAddTorus d ↦ f x - P_cont x) :=
      hf.sub (P_cont.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    have hnorm_eq : ‖fL1 - PL1‖ = ∫ x : UnitAddTorus d, ‖f x - P_cont x‖ := by
      rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (fL1 - PL1)),
        integral_norm_eq_lintegral_eNorm hsub_int.aestronglyMeasurable]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub fL1 PL1, hf.coeFn_toL1,
        ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) volume P_cont] with x hsub hf_ae hP_ae
      rw [Pi.sub_apply] at hsub
      rw [hsub, hf_ae, hP_ae]
    rwa [← hnorm_eq]
  let R : ℝ := ∑ m ∈ s, ‖m‖
  filter_upwards [hk.eventually_gt_atTop R] with n hn
  have hP_zero : mFourierCoeff (⇑(∑ m ∈ s, c m • mFourier m : C(UnitAddTorus d, ℂ))) (k n) = 0 := by
    have hcoe : (⇑(∑ m ∈ s, c m • mFourier m : C(UnitAddTorus d, ℂ)) : UnitAddTorus d → ℂ) =
        ∑ m ∈ s, c m • ⇑(mFourier m) := by ext x; simp
    rw [hcoe]
    have hsum_coeff : ∀ t : Finset (d → ℤ),
        mFourierCoeff (∑ m ∈ t, c m • ⇑(mFourier m)) (k n) =
          ∑ m ∈ t, c m * mFourierCoeff (mFourier m) (k n) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
          have h0 : (∑ m ∈ (∅ : Finset (d → ℤ)), c m • ⇑(mFourier m)) =
              (0 : ℂ) • (0 : UnitAddTorus d → ℂ) := by simp
          rw [h0, mFourierCoeff_smul]; simp
      | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            mFourierCoeff_add
              (((mFourier a).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).smul
                (c a))
              (integrable_finsetSum' t fun m _ ↦
                ((mFourier m).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).smul
                  (c m)),
            mFourierCoeff_smul, smul_eq_mul, ih]
    rw [hsum_coeff s]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmk : m ≠ k n := by
      intro heq
      have hle : ‖m‖ ≤ R := Finset.single_le_sum (fun j _ ↦ norm_nonneg j) hm
      rw [heq] at hle
      linarith
    simp [mFourierCoeff_mFourier, hmk.symm]
  rw [dist_zero_right]
  let P_cont : C(UnitAddTorus d, ℂ) := ∑ m ∈ s, c m • mFourier m
  have hdiff : mFourierCoeff f (k n) = mFourierCoeff (f - ⇑P_cont) (k n) := by
    have hsub : f - ⇑P_cont = f + (-1 : ℂ) • ⇑P_cont := by ext x; simp [sub_eq_add_neg]
    rw [hsub, mFourierCoeff_add hf
      ((P_cont.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).smul (-1)),
      mFourierCoeff_smul, hP_zero]
    simp
  rw [hdiff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  calc
    ‖∫ z : UnitAddTorus d, mFourier (-k n) z • (f - ⇑P_cont) z‖
        ≤ ∫ z : UnitAddTorus d, ‖mFourier (-k n) z • (f - ⇑P_cont) z‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ z : UnitAddTorus d, ‖f z - P_cont z‖ := by
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp [norm_mFourier_apply]
    _ < ε := hfP_L1

/-- **Separation from $L^1(\mathbb{T}^d)$.** In positive dimension `[Nonempty d]`, no periodic Dirac
delta distribution `dirac x₀` belongs to the image of `ofIntegrable`. -/
theorem dirac_ne_ofIntegrable [Nonempty d] (x₀ : UnitAddTorus d) (f : UnitAddTorus d → ℂ)
    (hf : Integrable f) : dirac x₀ ≠ ofIntegrable f hf := fun h ↦ by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty d›
  let k : ℕ → d → ℤ := fun n ↦ Pi.single i₀ (n : ℤ)
  have hk : Tendsto (fun n ↦ ‖k n‖) atTop atTop := by
    have hnorm : (fun n : ℕ ↦ ‖k n‖) = fun n : ℕ ↦ (n : ℝ) :=
      funext fun n ↦ by simp [k, Pi.norm_single]
    rw [hnorm]
    exact tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n ↦ ‖mFourierCoeff f (k n)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero] using
      tendsto_norm.comp (tendsto_mFourierCoeff_of_tendsto_norm_atTop hf hk)
  have hconst : (fun n : ℕ ↦ ‖mFourierCoeff f (k n)‖) = fun _ ↦ 1 := funext fun n ↦ by
    have hc := congr_arg (fun u : TorusDistribution d ↦ ‖u.fourierCoeff (k n)‖) h
    simpa only [fourierCoeff_dirac, norm_mFourier_apply, fourierCoeff_ofIntegrable] using hc.symm
  rw [hconst] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

end TorusDistribution

end Dirac

end PaperLib.UnitAddTorus
