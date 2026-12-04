/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Abel

/-!
# Symmetric Contraction Semigroups and Spectral Imaginary Powers

This module develops the functional-calculus foundation (under standard Lean axioms) for
symmetric contraction semigroups (Stein–Cowling diffusion semigroups without positivity
assumptions) and spectral imaginary powers $A^{i u}$ associated with a projection-valued measure
`E : TauCeti.ProjValMeasure ℝ H`, together with finite-spectrum projection-valued measures, the
unconditional $L^2$ imaginary-power base case, and hypothesis-sharpness counterexamples showing
both $C \ge 1$ and the necessity of $L^q(\mu)$-contractivity when $p \ne 2$.

## Main declarations

* `MeasureTheory.integral_mul_proj_singleton`: singleton spectral-eigenvalue identity
  `(E.integral φ) * E.proj {x} _ = φ x • E.proj {x} _`.
* `MeasureTheory.finiteSpectrumPVM`, `MeasureTheory.integral_finiteSpectrumPVM`: canonical
  projection-valued measure associated with a complete orthogonal family of projections and real
  eigenvalues, and its finite-sum functional calculus.
* `MeasureTheory.IsSymmetricContractionSemigroup`: Stein–Cowling symmetric contraction semigroup
  predicate requiring `IsNonnegProjValMeasure E` and uniform `L^q(μ)` contractivity of
  `semigroupOp E (t : ℂ)` on `L²(μ)` for all `t ≥ 0` and `1 ≤ q ≤ ∞`.
* `MeasureTheory.imaginaryPowerSymbol`, `MeasureTheory.spectralImaginaryPower`: bounded Borel
  symbol `λ ↦ 1_{(0, ∞)}(λ) λ^{i u}` and the associated spectral imaginary-power operator
  `A^{i u} = ∫_{(0, ∞)} λ^{i u} dE(λ)`, with group law on `(0, ∞)`, adjoint law, and unit
  `L²` operator-norm bound.
* `MeasureTheory.eLpNorm_spectralImaginaryPower_two_le`,
  `MeasureTheory.cowling_imaginaryPower_lp_two`: unconditional $p = 2$ base cases under standard
  Lean axioms.
* `MeasureTheory.isSymmetricContractionSemigroup_dirac_one_real`,
  `MeasureTheory.not_cowling_bound_of_lt_one`: sharpness witness on `(ℝ, volume)` refuting $C < 1$.
* `MeasureTheory.exists_nonnegPVM_not_cowling_bound_of_ne_two`: weighted two-point Hilbert-space
  counterexample proving that `IsNonnegProjValMeasure E` alone (without $L^q$ contractivity)
  cannot yield any measure-independent $L^p$ imaginary-power bound when $1 < p < \infty$ and
  $p \ne 2$.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Topology BigOperators
open Filter Metric Set TauCeti
open PaperLib.Spectral PaperLib.MeasureTheory

namespace MeasureTheory

/-! ### 1. Singleton Eigenprojections and Finite-Spectrum Projection-Valued Measures -/

section FiniteSpectrumPVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Multiplying any bounded Borel spectral integral `E.integral φ` by the singleton projection
`E.proj {x}` scales `E.proj {x}` by the scalar `φ x`. -/
theorem integral_mul_proj_singleton (E : ProjValMeasure ℝ H) (φ : BoundedBorelFunction ℝ)
    (x : ℝ) :
    E.integral φ * E.proj {x} (measurableSet_singleton x) =
      φ x • E.proj {x} (measurableSet_singleton x) := by
  have hind :
      φ * BoundedBorelFunction.indicator {x} (measurableSet_singleton x) 1 =
        φ x • BoundedBorelFunction.indicator {x} (measurableSet_singleton x) 1 := by
    ext y
    by_cases hy : y = x <;> simp [hy]
  rw [← E.integral_indicator (measurableSet_singleton x), ← map_mul, hind, map_smul]

/-- Spectral integral against `diracProjValMeasure a` evaluates the symbol at `a`. -/
@[simp]
theorem integral_diracProjValMeasure (a : ℝ) (φ : BoundedBorelFunction ℝ) :
    (diracProjValMeasure (H := H) a).integral φ = φ a • ContinuousLinearMap.id ℂ H := by
  have hproj :
      (diracProjValMeasure (H := H) a).proj {a} (measurableSet_singleton a) =
        ContinuousLinearMap.id ℂ H := by
    classical
    change (if a ∈ ({a} : Set ℝ) then ContinuousLinearMap.id ℂ H else 0) =
      ContinuousLinearMap.id ℂ H
    simp
  simpa [hproj, ContinuousLinearMap.mul_def] using
    integral_mul_proj_singleton (diracProjValMeasure (H := H) a) φ a

/-- Canonical projection-valued measure on `ℝ` associated with a finite complete family of
mutually orthogonal self-adjoint projections `P : ι → H →L[ℂ] H` and real eigenvalues
`lam : ι → ℝ`. -/
def finiteSpectrumPVM {ι : Type*} [Fintype ι] (P : ι → H →L[ℂ] H) (lam : ι → ℝ)
    (hsa : ∀ i, IsSelfAdjoint (P i)) (hidem : ∀ i, P i * P i = P i)
    (horth : ∀ ⦃i j⦄, i ≠ j → P i * P j = 0)
    (hsum : ∑ i : ι, P i = ContinuousLinearMap.id ℂ H) : ProjValMeasure ℝ H where
  proj B _ := by classical exact ∑ i ∈ Finset.univ.filter (fun i ↦ lam i ∈ B), P i
  diag ξ := ∑ i : ι, ENNReal.ofReal (‖P i ξ‖ ^ 2) • Measure.dirac (lam i)
  diag_finite ξ := ⟨by
    simp only [sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.ofReal_lt_top⟩
  inner_proj B hB ξ := by
    classical
    have hdiag_term : ∀ i : ι, ⟪ξ, P i ξ⟫_ℂ = ((‖P i ξ‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
      calc ⟪ξ, P i ξ⟫_ℂ
        _ = ⟪ξ, (P i * P i) ξ⟫_ℂ := by rw [hidem i]
        _ = ⟪(P i).adjoint ξ, P i ξ⟫_ℂ := by
          rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪P i ξ, P i ξ⟫_ℂ := by rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp (hsa i)]
        _ = ((‖P i ξ‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (P i ξ)
    simp only [sum_apply, inner_sum, hdiag_term, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hB]
    rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      by_cases hi : lam i ∈ B <;> simp [hi]))]
    push_cast
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : lam i ∈ B <;> simp [hi]
  proj_univ := by classical simpa using hsum
  proj_inter B₁ B₂ _ _ := by
    classical
    simp only [Finset.mul_sum, Finset.sum_mul]
    have hinner : ∀ j ∈ Finset.univ.filter (fun j ↦ lam j ∈ B₂),
        (∑ i ∈ Finset.univ.filter (fun i ↦ lam i ∈ B₁), P i * P j) =
          if lam j ∈ B₁ then P j else 0 := fun j _ ↦ by
      by_cases hj1 : lam j ∈ B₁
      · rw [ite_eq_left hj1, Finset.sum_eq_single j]
        · exact hidem j
        · intro i _ hij; exact horth hij
        · intro hjmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩) hjmem
      · rw [ite_eq_right hj1]
        refine Finset.sum_eq_zero fun i hi ↦ horth fun hij ↦ hj1 (hij ▸ (Finset.mem_filter.mp hi).2)
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [and_comm]

/-- Nonnegativity of `finiteSpectrumPVM` when every eigenvalue `lam i` is nonnegative. -/
theorem isNonnegProjValMeasure_finiteSpectrumPVM {ι : Type*} [Fintype ι]
    (P : ι → H →L[ℂ] H) (lam : ι → ℝ)
    (hsa : ∀ i, IsSelfAdjoint (P i)) (hidem : ∀ i, P i * P i = P i)
    (horth : ∀ ⦃i j⦄, i ≠ j → P i * P j = 0)
    (hsum : ∑ i : ι, P i = ContinuousLinearMap.id ℂ H) (hlam : ∀ i, 0 ≤ lam i) :
    IsNonnegProjValMeasure (finiteSpectrumPVM P lam hsa hidem horth hsum) := by
  classical
  change (∑ i ∈ Finset.univ.filter (fun i ↦ lam i ∈ Iio (0 : ℝ)), P i) = 0
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  exact absurd (Set.mem_Iio.mp (Finset.mem_filter.mp hi).2) (not_lt_of_ge (hlam i))

/-- Exact finite-sum functional calculus for `finiteSpectrumPVM`:
`(finiteSpectrumPVM P lam ...).integral φ = ∑ i, φ (lam i) • P i`. -/
theorem integral_finiteSpectrumPVM {ι : Type*} [Fintype ι]
    (P : ι → H →L[ℂ] H) (lam : ι → ℝ)
    (hsa : ∀ i, IsSelfAdjoint (P i)) (hidem : ∀ i, P i * P i = P i)
    (horth : ∀ ⦃i j⦄, i ≠ j → P i * P j = 0)
    (hsum : ∑ i : ι, P i = ContinuousLinearMap.id ℂ H) (φ : BoundedBorelFunction ℝ) :
    (finiteSpectrumPVM P lam hsa hidem horth hsum).integral φ =
      ∑ i : ι, φ (lam i) • P i := by
  classical
  set E := finiteSpectrumPVM P lam hsa hidem horth hsum
  have hproj_mul : ∀ i : ι,
      E.proj {lam i} (measurableSet_singleton (lam i)) * P i = P i := fun i ↦ by
    change (∑ j ∈ Finset.univ.filter (fun j ↦ lam j ∈ ({lam i} : Set ℝ)), P j) * P i = P i
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · exact hidem i
    · intro j _ hji; exact horth hji
    · intro himem; simp at himem
  have hterm : ∀ i : ι, E.integral φ * P i = φ (lam i) • P i := fun i ↦ by
    calc E.integral φ * P i
      _ = E.integral φ * (E.proj {lam i} (measurableSet_singleton (lam i)) * P i) := by
        rw [hproj_mul i]
      _ = (E.integral φ * E.proj {lam i} (measurableSet_singleton (lam i))) * P i := by
        rw [mul_assoc]
      _ = (φ (lam i) • E.proj {lam i} (measurableSet_singleton (lam i))) * P i := by
        rw [integral_mul_proj_singleton]
      _ = φ (lam i) • P i := by rw [smul_mul_assoc, hproj_mul i]
  calc E.integral φ
    _ = E.integral φ * ContinuousLinearMap.id ℂ H := rfl
    _ = E.integral φ * ∑ i : ι, P i := by rw [hsum]
    _ = ∑ i : ι, E.integral φ * P i := Finset.mul_sum _ _ _
    _ = ∑ i : ι, φ (lam i) • P i := Finset.sum_congr rfl fun i _ ↦ hterm i

end FiniteSpectrumPVM

/-! ### 2. Symmetric Contraction Semigroups and Spectral Imaginary Powers -/

section SymmetricContractionAndImaginaryPower

/-- A nonnegative projection-valued measure `E : ProjValMeasure ℝ (Lp ℂ 2 μ)` generates a
symmetric contraction semigroup (Stein–Cowling diffusion semigroup) if for every `t ≥ 0` and every
`1 ≤ q ≤ ∞`, the self-adjoint semigroup operator `semigroupOp E (t : ℂ)` contracts `eLpNorm · q μ`
on `Lp ℂ 2 μ`. -/
def IsSymmetricContractionSemigroup {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) : Prop :=
  IsNonnegProjValMeasure E ∧
    ∀ (t : ℝ), 0 ≤ t → ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ (f : Lp ℂ 2 μ),
      eLpNorm (semigroupOp E (t : ℂ) f : α → ℂ) q μ ≤ eLpNorm (f : α → ℂ) q μ

/-- Definitional unfolding of `MeasureTheory.IsSymmetricContractionSemigroup`. -/
theorem isSymmetricContractionSemigroup_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) :
    IsSymmetricContractionSemigroup μ E =
      (IsNonnegProjValMeasure E ∧
        ∀ (t : ℝ), 0 ≤ t → ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ (f : Lp ℂ 2 μ),
          eLpNorm (semigroupOp E (t : ℂ) f : α → ℂ) q μ ≤ eLpNorm (f : α → ℂ) q μ) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsSymmetricContractionSemigroup`. -/
@[grind =]
theorem isSymmetricContractionSemigroup_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} :
    IsSymmetricContractionSemigroup μ E ↔
      IsNonnegProjValMeasure E ∧
        ∀ (t : ℝ), 0 ≤ t → ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ (f : Lp ℂ 2 μ),
          eLpNorm (semigroupOp E (t : ℂ) f : α → ℂ) q μ ≤ eLpNorm (f : α → ℂ) q μ :=
  Iff.rfl

/-- Extraction of spectral nonnegativity from `IsSymmetricContractionSemigroup`. -/
theorem IsSymmetricContractionSemigroup.nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} (h : IsSymmetricContractionSemigroup μ E) :
    IsNonnegProjValMeasure E :=
  h.1

/-- Extraction of uniform $L^q(\mu)$ semigroup contractivity ($t \ge 0$, $1 \le q \le \infty$) from
`IsSymmetricContractionSemigroup`. -/
theorem IsSymmetricContractionSemigroup.eLpNorm_semigroupOp_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} (h : IsSymmetricContractionSemigroup μ E)
    {t : ℝ} (ht : 0 ≤ t) {q : ℝ≥0∞} (hq : 1 ≤ q) (f : Lp ℂ 2 μ) :
    eLpNorm (semigroupOp E (t : ℂ) f : α → ℂ) q μ ≤ eLpNorm (f : α → ℂ) q μ :=
  h.2 t ht q hq f

/-- The bounded Borel imaginary-power symbol `λ ↦ 1_{(0, ∞)}(λ) λ^{i u}` on `ℝ`, vanishing at
nonpositive spectral values `λ ≤ 0` so that zero-mode divisions/oscillations are avoided. -/
def imaginaryPowerSymbol (u : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun lam : ℝ ↦ if 0 < lam then (lam : ℂ) ^ (Complex.I * (u : ℂ)) else 0)
    (by
      have hpiece :
          (fun lam : ℝ ↦ if 0 < lam then (lam : ℂ) ^ (Complex.I * (u : ℂ)) else 0) =
            (Ioi (0 : ℝ)).piecewise (fun lam : ℝ ↦ (lam : ℂ) ^ (Complex.I * (u : ℂ))) 0 := by
        ext lam; rfl
      rw [hpiece]
      exact ContinuousOn.measurable_piecewise
        (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const fun lam hlam ↦
          Or.inl (by simpa using hlam))
        continuousOn_const measurableSet_Ioi)
    ⟨1, zero_le_one, fun lam ↦ by
      split_ifs with hlam
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos hlam]
        simp
      · simp⟩

/-- Pointwise evaluation of `MeasureTheory.imaginaryPowerSymbol`. -/
@[simp]
theorem imaginaryPowerSymbol_apply (u lam : ℝ) :
    imaginaryPowerSymbol u lam = if 0 < lam then (lam : ℂ) ^ (Complex.I * (u : ℂ)) else 0 := by
  simp [imaginaryPowerSymbol]

/-- Uniform modulus bound `‖imaginaryPowerSymbol u lam‖ ≤ 1`. -/
theorem norm_imaginaryPowerSymbol_le_one (u lam : ℝ) : ‖imaginaryPowerSymbol u lam‖ ≤ 1 := by
  rw [imaginaryPowerSymbol_apply]
  split_ifs with hlam
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos hlam]
    simp
  · simp

/-- Multiplicative homomorphism identity for `imaginaryPowerSymbol` under addition of exponents. -/
theorem imaginaryPowerSymbol_add (u₁ u₂ : ℝ) :
    imaginaryPowerSymbol (u₁ + u₂) = imaginaryPowerSymbol u₁ * imaginaryPowerSymbol u₂ := by
  ext lam
  simp only [BoundedBorelFunction.mul_apply, imaginaryPowerSymbol_apply]
  split_ifs with hlam
  · have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne,
      Complex.cpow_def_of_ne_zero hne, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp

/-- Pointwise complex conjugation of `imaginaryPowerSymbol u` negates `u`. -/
theorem imaginaryPowerSymbol_star (u : ℝ) :
    star (imaginaryPowerSymbol u) = imaginaryPowerSymbol (-u) := by
  ext lam
  simp only [BoundedBorelFunction.star_apply, imaginaryPowerSymbol_apply]
  split_ifs with hlam
  · have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    change starRingEnd ℂ ((lam : ℂ) ^ (Complex.I * (u : ℂ))) = _
    rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne, ← Complex.exp_conj,
      ← Complex.ofReal_log hlam.le]
    congr 1
    simp [Complex.conj_ofReal]
  · simp

/-- At $u = 0$, the imaginary-power symbol equals the indicator of $(0, \infty)$. -/
theorem imaginaryPowerSymbol_zero :
    imaginaryPowerSymbol 0 =
      BoundedBorelFunction.indicator (Ioi (0 : ℝ)) measurableSet_Ioi 1 := by
  ext lam
  simp [imaginaryPowerSymbol_apply, Set.indicator_apply]

section HilbertCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spectral imaginary power `A^{i u} = ∫_{(0, ∞)} λ^{i u} dE(λ)` associated with a
projection-valued measure `E : ProjValMeasure ℝ H`. -/
def spectralImaginaryPower (E : ProjValMeasure ℝ H) (u : ℝ) : H →L[ℂ] H :=
  E.integral (imaginaryPowerSymbol u)

/-- Definitional unfolding of `MeasureTheory.spectralImaginaryPower`. -/
theorem spectralImaginaryPower_def (E : ProjValMeasure ℝ H) (u : ℝ) :
    spectralImaginaryPower E u = E.integral (imaginaryPowerSymbol u) :=
  rfl

/-- At $u = 0$, the spectral imaginary power $A_E^0$ equals the spectral projection
$E((0, \infty))$ onto the strictly positive spectrum. -/
@[simp]
theorem spectralImaginaryPower_zero (E : ProjValMeasure ℝ H) :
    spectralImaginaryPower E 0 = E.proj (Ioi (0 : ℝ)) measurableSet_Ioi := by
  rw [spectralImaginaryPower_def, imaginaryPowerSymbol_zero,
    E.integral_indicator measurableSet_Ioi]

/-- Multiplicative group law `A^{i(u₁ + u₂)} = A^{i u₁} ∘L A^{i u₂}` on `(0, ∞)`. -/
theorem spectralImaginaryPower_add (E : ProjValMeasure ℝ H) (u₁ u₂ : ℝ) :
    spectralImaginaryPower E (u₁ + u₂) =
      spectralImaginaryPower E u₁ ∘L spectralImaginaryPower E u₂ := by
  rw [spectralImaginaryPower_def, imaginaryPowerSymbol_add, map_mul]
  rfl

/-- Adjoint identity `(A^{i u})* = A^{-i u}`. -/
theorem spectralImaginaryPower_adjoint (E : ProjValMeasure ℝ H) (u : ℝ) :
    (spectralImaginaryPower E u).adjoint = spectralImaginaryPower E (-u) := by
  rw [spectralImaginaryPower_def, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    imaginaryPowerSymbol_star]
  rfl

/-- Unconditional Hilbert-space contraction `‖A^{i u}‖ ≤ 1`. -/
theorem norm_spectralImaginaryPower_le_one (E : ProjValMeasure ℝ H) (u : ℝ) :
    ‖spectralImaginaryPower E u‖ ≤ 1 :=
  E.norm_integral_le zero_le_one (norm_imaginaryPowerSymbol_le_one u)

/-- Hilbert-space contraction applied to a vector: `‖A^{i u} f‖ ≤ ‖f‖`. -/
theorem norm_spectralImaginaryPower_apply_le (E : ProjValMeasure ℝ H) (u : ℝ) (f : H) :
    ‖spectralImaginaryPower E u f‖ ≤ ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans <| by
    simpa using mul_le_mul_of_nonneg_right (norm_spectralImaginaryPower_le_one E u) (norm_nonneg f)

end HilbertCalculus

end SymmetricContractionAndImaginaryPower

/-! ### 3. Base Cases (`p = 2`) and Hypothesis-Sharpness Counterexamples -/

section BaseAndSharpness

/-- **Unconditional `L²` base case**: for any measure `μ` and any projection-valued measure
`E : ProjValMeasure ℝ (Lp ℂ 2 μ)`, `spectralImaginaryPower E u` contracts `eLpNorm · 2 μ` with
constant `1`. -/
theorem eLpNorm_spectralImaginaryPower_two_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (u : ℝ) (f : Lp ℂ 2 μ) :
    eLpNorm (spectralImaginaryPower E u f : α → ℂ) 2 μ ≤ eLpNorm (f : α → ℂ) 2 μ := by
  rw [← Lp.eNorm_def, ← Lp.eNorm_def, eNorm_le_iff_norm_le]
  exact norm_spectralImaginaryPower_apply_le E u f

/-- **Unconditional `p = 2` Cowling bound**: at `p = 2`, the imaginary-power estimate holds under
standard Lean axioms for every `C ≥ 1`, every `ε ≥ 0`, every measure `μ`, and every `E` (even
without `IsSymmetricContractionSemigroup`). -/
theorem cowling_imaginaryPower_lp_two {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 ≤ ε)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (E : ProjValMeasure ℝ (Lp ℂ 2 μ))
    (u : ℝ) (f : Lp ℂ 2 μ) :
    eLpNorm (spectralImaginaryPower E u f : α → ℂ) (ENNReal.ofReal 2) μ ≤
      ENNReal.ofReal (C * Real.exp ((Real.pi * |1 / (2 : ℝ) - 1 / 2| + ε) * |u|)) *
        eLpNorm (f : α → ℂ) (ENNReal.ofReal 2) μ := by
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [htwo]
  have hcoef : 1 ≤ ENNReal.ofReal (C * Real.exp ((Real.pi * |1 / (2 : ℝ) - 1 / 2| + ε) * |u|)) := by
    rw [ENNReal.one_le_ofReal]
    have hexp : 1 ≤ Real.exp ((Real.pi * |1 / (2 : ℝ) - 1 / 2| + ε) * |u|) :=
      Real.one_le_exp (by positivity)
    nlinarith
  exact (eLpNorm_spectralImaginaryPower_two_le μ E u f).trans <| by
    calc eLpNorm (f : α → ℂ) 2 μ
      _ = 1 * eLpNorm (f : α → ℂ) 2 μ := (one_mul _).symm
      _ ≤ ENNReal.ofReal (C * Real.exp ((Real.pi * |1 / (2 : ℝ) - 1 / 2| + ε) * |u|)) *
            eLpNorm (f : α → ℂ) 2 μ := by gcongr

/-- On `(ℝ, volume)`, the unit-eigenvalue projection-valued measure `diracProjValMeasure 1`
generates the scalar damping semigroup `t ↦ exp(-t) • id` and satisfies
`IsSymmetricContractionSemigroup`. -/
theorem isSymmetricContractionSemigroup_dirac_one_real :
    IsSymmetricContractionSemigroup (volume : Measure ℝ)
      (diracProjValMeasure (H := Lp ℂ 2 (volume : Measure ℝ)) 1) := by
  refine ⟨?_, fun t ht q _ f ↦ ?_⟩
  · classical
    change (if (1 : ℝ) ∈ Iio (0 : ℝ) then _ else 0) = 0
    simp
  · have hsemi :
        semigroupOp (diracProjValMeasure (H := Lp ℂ 2 (volume : Measure ℝ)) 1) (t : ℂ) f =
          (Complex.exp (-(t : ℂ))) • f := by
      have ht' : 0 ≤ (t : ℂ).re := by simpa using ht
      rw [semigroupOp_def, integral_diracProjValMeasure]
      simp [semigroupSymbol_apply_of_re_nonneg ht']
    rw [hsemi, eLpNorm_congr_ae (Lp.coeFn_smul _ f), eLpNorm_const_smul]
    have hnorm : ‖Complex.exp (-(t : ℂ))‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_le_one, Complex.norm_exp]
      simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    calc ‖Complex.exp (-(t : ℂ))‖ₑ * eLpNorm (f : ℝ → ℂ) q volume
      _ ≤ 1 * eLpNorm (f : ℝ → ℂ) q volume := by gcongr
      _ = eLpNorm (f : ℝ → ℂ) q volume := one_mul _

/-- **Sharpness of `1 ≤ C`**: no constant `C < 1` can satisfy the Cowling imaginary-power bound on
`(ℝ, volume)` for any `p > 0` and any `ε ∈ ℝ`. -/
theorem not_cowling_bound_of_lt_one {p ε C : ℝ} (hp : 0 < p) (hC : C < 1) :
    ¬ (∀ (E : ProjValMeasure ℝ (Lp ℂ 2 (volume : Measure ℝ))),
        IsSymmetricContractionSemigroup (volume : Measure ℝ) E →
        ∀ (u : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)),
          eLpNorm (spectralImaginaryPower E u f : ℝ → ℂ) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C * Real.exp ((Real.pi * |1 / p - 1 / 2| + ε) * |u|)) *
              eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) volume) := by
  intro h
  set E := diracProjValMeasure (H := Lp ℂ 2 (volume : Measure ℝ)) 1
  have hvol_ne : (volume : Measure ℝ) (Icc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  set f : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hvol_ne (1 : ℂ)
  have hf_ae : (f : ℝ → ℂ) =ᵐ[volume] (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hspec : spectralImaginaryPower E 0 f = f := by
    rw [spectralImaginaryPower_def, integral_diracProjValMeasure]
    simp
  have hnorm_f : eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) volume = 1 := by
    have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
    have hmIcc : MeasurableSet (Icc (0 : ℝ) 1) := measurableSet_Icc
    rw [eLpNorm_congr_ae hf_ae,
      eLpNorm_indicator_const hmIcc.nullMeasurableSet hp_ne_zero ENNReal.ofReal_ne_top]
    simp [Real.volume_Icc]
  have hub := h E isSymmetricContractionSemigroup_dirac_one_real 0 f
  rw [hspec, hnorm_f] at hub
  simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at hub
  have hle : 1 ≤ C := by simpa using hub
  linarith

/-- Rank-one operator `ξ ↦ ⟪v, ξ⟫_ℂ • v` on a complex Hilbert space `H`. When `‖v‖ = 1`, this is
the orthogonal projection onto `ℂ ∙ v`. -/
def rankOneProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : H) : H →L[ℂ] H :=
  (InnerProductSpace.toDual ℂ H v).smulRight v

/-- Definitional unfolding of `MeasureTheory.rankOneProj`. -/
theorem rankOneProj_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : H) :
    rankOneProj v = (InnerProductSpace.toDual ℂ H v).smulRight v :=
  rfl

/-- Pointwise evaluation of `rankOneProj v`. -/
@[simp]
theorem rankOneProj_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v ξ : H) :
    rankOneProj v ξ = ⟪v, ξ⟫_ℂ • v :=
  rfl

/-- `rankOneProj v` is always self-adjoint. -/
theorem isSelfAdjoint_rankOneProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : H) :
    IsSelfAdjoint (rankOneProj v) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  apply ContinuousLinearMap.eq_of_diagonal
  intro ξ
  rw [ContinuousLinearMap.adjoint_inner_right, rankOneProj_apply,
    inner_smul_left, inner_smul_right, inner_conj_symm ξ v]
  ring

/-- Composition of two rank-one operators `rankOneProj u` and `rankOneProj v`. -/
theorem rankOneProj_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u v : H) :
    rankOneProj u * rankOneProj v = ⟪u, v⟫_ℂ • (InnerProductSpace.toDual ℂ H v).smulRight u := by
  ext ξ
  simp [ContinuousLinearMap.mul_def, smul_smul, mul_comm]

/-- Idempotence `rankOneProj v * rankOneProj v = rankOneProj v` when `⟪v, v⟫_ℂ = 1`. -/
theorem rankOneProj_mul_self_of_inner_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {v : H} (hv : ⟪v, v⟫_ℂ = 1) :
    rankOneProj v * rankOneProj v = rankOneProj v := by
  rw [rankOneProj_mul, hv, one_smul]
  rfl

/-- Orthogonality `rankOneProj u * rankOneProj v = 0` when `⟪u, v⟫_ℂ = 0`. -/
theorem rankOneProj_mul_eq_zero_of_inner_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {u v : H} (huv : ⟪u, v⟫_ℂ = 0) :
    rankOneProj u * rankOneProj v = 0 := by
  rw [rankOneProj_mul, huv, zero_smul]

private def weightedTwoPointMeasure (M : ℝ) : Measure Bool :=
  Measure.dirac false + ENNReal.ofReal (M ^ 2) • Measure.dirac true

private instance instIsFiniteMeasureWeightedTwoPoint (M : ℝ) :
    IsFiniteMeasure (weightedTwoPointMeasure M) := ⟨by
  simp [weightedTwoPointMeasure, ENNReal.add_lt_top, ENNReal.ofReal_lt_top]⟩

private lemma weightedTwoPointMeasure_false (M : ℝ) :
    weightedTwoPointMeasure M {false} = 1 := by
  simp [weightedTwoPointMeasure]

private lemma weightedTwoPointMeasure_true (M : ℝ) :
    weightedTwoPointMeasure M {true} = ENNReal.ofReal (M ^ 2) := by
  simp [weightedTwoPointMeasure]

private lemma ae_iff_weightedTwoPoint {M : ℝ} (hM : 0 < M) {P : Bool → Prop} :
    (∀ᵐ b ∂(weightedTwoPointMeasure M), P b) ↔ P false ∧ P true := by
  rw [ae_iff]
  constructor
  · intro hnull
    constructor
    · by_contra hnf
      have hle : weightedTwoPointMeasure M {false} ≤
          weightedTwoPointMeasure M {b : Bool | ¬ P b} :=
        measure_mono (Set.singleton_subset_iff.mpr hnf)
      rw [hnull, weightedTwoPointMeasure_false] at hle
      exact zero_lt_one.not_ge hle
    · by_contra hnt
      have hle : weightedTwoPointMeasure M {true} ≤
          weightedTwoPointMeasure M {b : Bool | ¬ P b} :=
        measure_mono (Set.singleton_subset_iff.mpr hnt)
      rw [hnull, weightedTwoPointMeasure_true] at hle
      exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hM)).not_ge hle
  · rintro ⟨hf, ht⟩
    have hempty : {b : Bool | ¬ P b} = ∅ := by
      ext b; cases b <;> simp [hf, ht]
    simp [hempty]

private def twoPointE₀ (M : ℝ) : Lp ℂ 2 (weightedTwoPointMeasure M) :=
  indicatorConstLp 2 (measurableSet_singleton false)
    (by rw [weightedTwoPointMeasure_false]; exact ENNReal.one_ne_top) (1 : ℂ)

private def twoPointE₁ (M : ℝ) : Lp ℂ 2 (weightedTwoPointMeasure M) :=
  indicatorConstLp 2 (measurableSet_singleton true)
    (by rw [weightedTwoPointMeasure_true]; exact ENNReal.ofReal_ne_top) ((M⁻¹ : ℝ) : ℂ)

private lemma twoPointE₀_coeFn (M : ℝ) :
    (twoPointE₀ M : Bool → ℂ) =ᵐ[weightedTwoPointMeasure M]
      ({false} : Set Bool).indicator (fun _ ↦ (1 : ℂ)) :=
  indicatorConstLp_coeFn

private lemma twoPointE₁_coeFn (M : ℝ) :
    (twoPointE₁ M : Bool → ℂ) =ᵐ[weightedTwoPointMeasure M]
      ({true} : Set Bool).indicator (fun _ ↦ ((M⁻¹ : ℝ) : ℂ)) :=
  indicatorConstLp_coeFn

private lemma twoPointE₀_val {M : ℝ} (hM : 0 < M) :
    (twoPointE₀ M : Bool → ℂ) false = 1 ∧ (twoPointE₀ M : Bool → ℂ) true = 0 := by
  simpa using (ae_iff_weightedTwoPoint hM).mp (twoPointE₀_coeFn M)

private lemma twoPointE₁_val {M : ℝ} (hM : 0 < M) :
    (twoPointE₁ M : Bool → ℂ) false = 0 ∧ (twoPointE₁ M : Bool → ℂ) true = ((M⁻¹ : ℝ) : ℂ) := by
  simpa using (ae_iff_weightedTwoPoint hM).mp (twoPointE₁_coeFn M)

private lemma integral_weightedTwoPoint (M : ℝ) (g : Bool → ℂ) :
    ∫ b, g b ∂(weightedTwoPointMeasure M) = g false + (M ^ 2 : ℝ) • g true := by
  have hint1 : Integrable g (Measure.dirac false) := integrable_dirac (by simp)
  have hint2 : Integrable g (ENNReal.ofReal (M ^ 2) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [weightedTwoPointMeasure, integral_add_measure hint1 hint2, integral_dirac,
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg M)]

private lemma inner_weightedTwoPoint (M : ℝ) (f g : Lp ℂ 2 (weightedTwoPointMeasure M)) :
    ⟪f, g⟫_ℂ = starRingEnd ℂ ((f : Bool → ℂ) false) * (g : Bool → ℂ) false +
      ((M ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ ((f : Bool → ℂ) true) * (g : Bool → ℂ) true) := by
  rw [L2.inner_def, integral_weightedTwoPoint]
  simp [Complex.real_smul, mul_comm]

private lemma inner_twoPoint_basis {M : ℝ} (hM : 0 < M) :
    ⟪twoPointE₀ M, twoPointE₀ M⟫_ℂ = 1 ∧
      ⟪twoPointE₁ M, twoPointE₁ M⟫_ℂ = 1 ∧
      ⟪twoPointE₀ M, twoPointE₁ M⟫_ℂ = 0 ∧
      ⟪twoPointE₁ M, twoPointE₀ M⟫_ℂ = 0 := by
  have h0 := twoPointE₀_val hM
  have h1 := twoPointE₁_val hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inner_weightedTwoPoint, h0.1, h0.2]; simp
  · rw [inner_weightedTwoPoint, h1.1, h1.2]
    simp only [map_zero, zero_mul, zero_add, Complex.conj_ofReal]
    push_cast
    field_simp [hM.ne']
  · rw [inner_weightedTwoPoint, h0.1, h0.2, h1.1]; simp
  · rw [inner_weightedTwoPoint, h0.2, h1.1]; simp

private lemma twoPoint_basis_decomp {M : ℝ} (hM : 0 < M)
    (ξ : Lp ℂ 2 (weightedTwoPointMeasure M)) :
    ξ = ⟪twoPointE₀ M, ξ⟫_ℂ • twoPointE₀ M + ⟪twoPointE₁ M, ξ⟫_ℂ • twoPointE₁ M := by
  have h0 := twoPointE₀_val hM
  have h1 := twoPointE₁_val hM
  have hae : ((⟪twoPointE₀ M, ξ⟫_ℂ • twoPointE₀ M + ⟪twoPointE₁ M, ξ⟫_ℂ • twoPointE₁ M :
      Lp ℂ 2 (weightedTwoPointMeasure M)) : Bool → ℂ) =ᵐ[weightedTwoPointMeasure M]
      fun b ↦ ⟪twoPointE₀ M, ξ⟫_ℂ * (twoPointE₀ M : Bool → ℂ) b +
        ⟪twoPointE₁ M, ξ⟫_ℂ * (twoPointE₁ M : Bool → ℂ) b :=
    (Lp.coeFn_add _ _).trans (Filter.EventuallyEq.add (Lp.coeFn_smul _ _) (Lp.coeFn_smul _ _))
  have hpt : (ξ : Bool → ℂ) =ᵐ[weightedTwoPointMeasure M]
      fun b ↦ ⟪twoPointE₀ M, ξ⟫_ℂ * (twoPointE₀ M : Bool → ℂ) b +
        ⟪twoPointE₁ M, ξ⟫_ℂ * (twoPointE₁ M : Bool → ℂ) b := by
    refine (ae_iff_weightedTwoPoint hM).mpr ⟨?_, ?_⟩
    · simp [inner_weightedTwoPoint, h0.1, h0.2, h1.1]
    · dsimp only
      rw [h0.2, h1.2, mul_zero, zero_add, inner_weightedTwoPoint, h1.1, h1.2]
      simp only [map_zero, zero_mul, zero_add, Complex.conj_ofReal]
      have hMne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
      push_cast
      field_simp [hMne]
  exact Lp.ext (hpt.trans hae.symm)

private lemma exists_twoPoint_swap_pvm {M : ℝ} (hM : 0 < M) :
    ∃ E : ProjValMeasure ℝ (Lp ℂ 2 (weightedTwoPointMeasure M)),
      IsNonnegProjValMeasure E ∧
        spectralImaginaryPower E (Real.pi / Real.log 2) (twoPointE₀ M) = twoPointE₁ M ∧
        spectralImaginaryPower E (Real.pi / Real.log 2) (twoPointE₁ M) = twoPointE₀ M := by
  obtain ⟨h00, h11, h01, h10⟩ := inner_twoPoint_basis hM
  let s2 : ℂ := Complex.ofReal ((Real.sqrt 2)⁻¹)
  have hs2_conj : starRingEnd ℂ s2 = s2 := Complex.conj_ofReal _
  have hs2_sq : s2 * s2 = (2⁻¹ : ℂ) := by
    dsimp [s2]
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let vP : Lp ℂ 2 (weightedTwoPointMeasure M) := s2 • (twoPointE₀ M + twoPointE₁ M)
  let vM : Lp ℂ 2 (weightedTwoPointMeasure M) := s2 • (twoPointE₀ M - twoPointE₁ M)
  have hvPP : ⟪vP, vP⟫_ℂ = 1 := by
    simp only [vP, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      hs2_conj, h00, h11, h01, h10]
    calc s2 * (s2 * (1 + 0) + s2 * (0 + 1))
      _ = (s2 * s2) * 2 := by ring
      _ = 1 := by rw [hs2_sq]; norm_num
  have hvMM : ⟪vM, vM⟫_ℂ = 1 := by
    simp only [vM, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      hs2_conj, h00, h11, h01, h10]
    calc s2 * (s2 * (1 - 0) - s2 * (0 - 1))
      _ = (s2 * s2) * 2 := by ring
      _ = 1 := by rw [hs2_sq]; norm_num
  have hvPM : ⟪vP, vM⟫_ℂ = 0 := by
    simp only [vP, vM, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      hs2_conj, h00, h11, h01, h10]
    ring
  have hvMP : ⟪vM, vP⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hvPM, map_zero]
  let P : Bool → Lp ℂ 2 (weightedTwoPointMeasure M) →L[ℂ] Lp ℂ 2 (weightedTwoPointMeasure M) :=
    fun b ↦ if b then rankOneProj vM else rankOneProj vP
  let lam : Bool → ℝ := fun b ↦ if b then 2 else 1
  have hsa : ∀ b : Bool, IsSelfAdjoint (P b) := fun b ↦ by
    cases b <;> simp [P, isSelfAdjoint_rankOneProj]
  have hidem : ∀ b : Bool, P b * P b = P b := fun b ↦ by
    cases b
    · exact rankOneProj_mul_self_of_inner_one hvPP
    · exact rankOneProj_mul_self_of_inner_one hvMM
  have horth : ∀ ⦃b₁ b₂ : Bool⦄, b₁ ≠ b₂ → P b₁ * P b₂ = 0 := fun b₁ b₂ hne ↦ by
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · exact rankOneProj_mul_eq_zero_of_inner_zero hvPM
    · exact rankOneProj_mul_eq_zero_of_inner_zero hvMP
    · exact absurd rfl hne
  have hvec_add : ∀ (a b : ℂ) (x y : Lp ℂ 2 (weightedTwoPointMeasure M)),
      a • x - a • y + (b • x + b • y) = (a + b) • x + (b - a) • y :=
    fun a b x y ↦ by rw [add_smul, sub_smul]; abel
  have hsum :
      (∑ b : Bool, P b) = ContinuousLinearMap.id ℂ (Lp ℂ 2 (weightedTwoPointMeasure M)) := by
    apply ContinuousLinearMap.ext
    intro ξ
    rw [Fintype.sum_bool, add_apply, ContinuousLinearMap.id_apply]
    simp only [P, ↓reduceIte, Bool.false_eq_true, rankOneProj_apply]
    conv_rhs => rw [twoPoint_basis_decomp hM ξ]
    simp only [vP, vM, inner_smul_left, inner_add_left, inner_sub_left, hs2_conj, smul_smul,
      smul_add, smul_sub]
    rw [hvec_add]
    have hc1 : (s2 * ⟪twoPointE₀ M, ξ⟫_ℂ - s2 * ⟪twoPointE₁ M, ξ⟫_ℂ) * s2 +
        (s2 * ⟪twoPointE₀ M, ξ⟫_ℂ + s2 * ⟪twoPointE₁ M, ξ⟫_ℂ) * s2 = ⟪twoPointE₀ M, ξ⟫_ℂ := by
      calc (s2 * ⟪twoPointE₀ M, ξ⟫_ℂ - s2 * ⟪twoPointE₁ M, ξ⟫_ℂ) * s2 +
          (s2 * ⟪twoPointE₀ M, ξ⟫_ℂ + s2 * ⟪twoPointE₁ M, ξ⟫_ℂ) * s2
        _ = 2 * ⟪twoPointE₀ M, ξ⟫_ℂ * (s2 * s2) := by ring
        _ = ⟪twoPointE₀ M, ξ⟫_ℂ := by rw [hs2_sq]; ring
    have hc2 : (s2 * ⟪twoPointE₀ M, ξ⟫_ℂ + s2 * ⟪twoPointE₁ M, ξ⟫_ℂ) * s2 -
        (s2 * ⟪twoPointE₀ M, ξ⟫_ℂ - s2 * ⟪twoPointE₁ M, ξ⟫_ℂ) * s2 = ⟪twoPointE₁ M, ξ⟫_ℂ := by
      calc (s2 * ⟪twoPointE₀ M, ξ⟫_ℂ + s2 * ⟪twoPointE₁ M, ξ⟫_ℂ) * s2 -
          (s2 * ⟪twoPointE₀ M, ξ⟫_ℂ - s2 * ⟪twoPointE₁ M, ξ⟫_ℂ) * s2
        _ = 2 * ⟪twoPointE₁ M, ξ⟫_ℂ * (s2 * s2) := by ring
        _ = ⟪twoPointE₁ M, ξ⟫_ℂ := by rw [hs2_sq]; ring
    rw [hc1, hc2]
  set E := finiteSpectrumPVM P lam hsa hidem horth hsum
  have hnonneg : IsNonnegProjValMeasure E :=
    isNonnegProjValMeasure_finiteSpectrumPVM P lam hsa hidem horth hsum
      (fun b ↦ by cases b <;> simp [lam])
  set u₀ : ℝ := Real.pi / Real.log 2
  have hsym1 : imaginaryPowerSymbol u₀ 1 = 1 := by simp
  have hsym2 : imaginaryPowerSymbol u₀ 2 = -1 := by
    rw [imaginaryPowerSymbol_apply, ite_eq_left (by norm_num : (0 : ℝ) < 2)]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have h2ne : ((2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num)
    rw [Complex.cpow_def_of_ne_zero h2ne, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp [u₀]
    have hexp_arg : ((Real.log 2 : ℂ) * (Complex.I * ((Real.pi / Real.log 2 : ℝ) : ℂ))) =
        (Real.pi : ℂ) * Complex.I := by
      have hlog2c : ((Real.log 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog2
      push_cast
      field_simp [hlog2c]
    rw [hexp_arg, Complex.exp_pi_mul_I]
  have hspec_op : spectralImaginaryPower E u₀ = P false - P true := by
    rw [spectralImaginaryPower_def, integral_finiteSpectrumPVM, Fintype.sum_bool]
    simp [lam, hsym1, hsym2, sub_eq_neg_add]
  have hPe₀_f : P false (twoPointE₀ M) = (2⁻¹ : ℂ) • (twoPointE₀ M + twoPointE₁ M) := by
    simp only [P, Bool.false_eq_true, ↓reduceIte, rankOneProj_apply, vP, inner_add_left,
      inner_smul_left, hs2_conj, h00, h10, add_zero, mul_one, smul_smul, hs2_sq]
  have hPe₀_t : P true (twoPointE₀ M) = (2⁻¹ : ℂ) • (twoPointE₀ M - twoPointE₁ M) := by
    simp only [P, ↓reduceIte, rankOneProj_apply, vM, inner_sub_left, inner_smul_left,
      hs2_conj, h00, h10, sub_zero, mul_one, smul_smul, hs2_sq]
  have hPe₁_f : P false (twoPointE₁ M) = (2⁻¹ : ℂ) • (twoPointE₀ M + twoPointE₁ M) := by
    simp only [P, Bool.false_eq_true, ↓reduceIte, rankOneProj_apply, vP, inner_add_left,
      inner_smul_left, hs2_conj, h01, h11, zero_add, mul_one, smul_smul, hs2_sq]
  have hPe₁_t : P true (twoPointE₁ M) = -(2⁻¹ : ℂ) • (twoPointE₀ M - twoPointE₁ M) := by
    simp only [P, ↓reduceIte, rankOneProj_apply, vM, inner_sub_left, inner_smul_left,
      hs2_conj, h01, h11, zero_sub, mul_neg, mul_one, smul_smul, neg_mul, hs2_sq]
  refine ⟨E, hnonneg, ?_, ?_⟩
  · rw [hspec_op, sub_apply, hPe₀_f, hPe₀_t]
    calc (2⁻¹ : ℂ) • (twoPointE₀ M + twoPointE₁ M) - (2⁻¹ : ℂ) • (twoPointE₀ M - twoPointE₁ M)
      _ = ((2⁻¹ : ℂ) - (2⁻¹ : ℂ)) • twoPointE₀ M + ((2⁻¹ : ℂ) + (2⁻¹ : ℂ)) • twoPointE₁ M := by
        rw [smul_add, smul_sub, sub_smul, add_smul]; abel
      _ = twoPointE₁ M := by norm_num
  · rw [hspec_op, sub_apply, hPe₁_f, hPe₁_t, neg_smul, sub_neg_eq_add, add_comm]
    calc (2⁻¹ : ℂ) • (twoPointE₀ M - twoPointE₁ M) + (2⁻¹ : ℂ) • (twoPointE₀ M + twoPointE₁ M)
      _ = ((2⁻¹ : ℂ) + (2⁻¹ : ℂ)) • twoPointE₀ M + ((2⁻¹ : ℂ) - (2⁻¹ : ℂ)) • twoPointE₁ M := by
        rw [smul_sub, smul_add, hvec_add]
      _ = twoPointE₀ M := by norm_num

private lemma eLpNorm_twoPointE₀ (M : ℝ) {p : ℝ} (hp : 0 < p) :
    eLpNorm (twoPointE₀ M : Bool → ℂ) (ENNReal.ofReal p) (weightedTwoPointMeasure M) = 1 := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_congr_ae (twoPointE₀_coeFn M),
    eLpNorm_indicator_const (measurableSet_singleton false).nullMeasurableSet
      hp_ne ENNReal.ofReal_ne_top,
    weightedTwoPointMeasure_false]
  simp

private lemma eLpNorm_twoPointE₁ {M p : ℝ} (hM : 0 < M) (hp : 0 < p) :
    eLpNorm (twoPointE₁ M : Bool → ℂ) (ENNReal.ofReal p) (weightedTwoPointMeasure M) =
      ENNReal.ofReal (M ^ (2 / p - 1)) := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_congr_ae (twoPointE₁_coeFn M),
    eLpNorm_indicator_const (measurableSet_singleton true).nullMeasurableSet
      hp_ne ENNReal.ofReal_ne_top,
    weightedTwoPointMeasure_true, ENNReal.toReal_ofReal hp.le, ← ofReal_norm,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM),
    ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos hM),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hM.le)]
  congr 1
  rw [show M ^ 2 = M ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hM.le,
    ← Real.rpow_neg_one M, ← Real.rpow_add hM]
  congr 1
  ring

/-- **Sharpness of `IsSymmetricContractionSemigroup` for `p ≠ 2`**: for every `1 < p < ∞` with
`p ≠ 2`, every `ε ∈ ℝ`, and every candidate constant `C ∈ ℝ`, there exist a finite (hence
`SigmaFinite`) measure `μ` on `Bool` and a nonnegative projection-valued measure
`E : ProjValMeasure ℝ (Lp ℂ 2 μ)` (with spectrum `{1, 2}`) that violates the Cowling
imaginary-power bound at `u = π / log 2`. Thus `L^q(μ)`-contractivity of `semigroupOp E` cannot be
omitted when `p ≠ 2`. -/
theorem exists_nonnegPVM_not_cowling_bound_of_ne_two {p ε C : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ (μ : Measure Bool) (_ : SigmaFinite μ) (E : ProjValMeasure ℝ (Lp ℂ 2 μ)),
      IsNonnegProjValMeasure E ∧
        ¬ (∀ (u : ℝ) (f : Lp ℂ 2 μ),
            eLpNorm (spectralImaginaryPower E u f : Bool → ℂ) (ENNReal.ofReal p) μ ≤
              ENNReal.ofReal (C * Real.exp ((Real.pi * |1 / p - 1 / 2| + ε) * |u|)) *
                eLpNorm (f : Bool → ℂ) (ENNReal.ofReal p) μ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let u₀ : ℝ := Real.pi / Real.log 2
  let B : ℝ := max (C * Real.exp ((Real.pi * |1 / p - 1 / 2| + ε) * |u₀|)) 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBpos : 0 < B := zero_lt_one.trans_le hB1
  let α : ℝ := |2 / p - 1|
  have hα : 0 < α := by
    dsimp [α]
    rw [abs_pos, sub_ne_zero]
    intro hdiv
    exact hp2 ((div_eq_one_iff_eq hp0.ne').mp hdiv).symm
  let M : ℝ := (B + 1) ^ (1 / α) + 2
  have hMpos : 0 < M := by
    have : 0 ≤ (B + 1) ^ (1 / α) := by positivity
    dsimp [M]
    linarith
  have hM_rpow : B < M ^ α := by
    have hbase : (B + 1) ^ (1 / α) < M := by dsimp [M]; linarith
    calc B < B + 1 := lt_add_one B
      _ = ((B + 1) ^ (1 / α)) ^ α := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
      _ < M ^ α := Real.rpow_lt_rpow (by positivity) hbase hα
  obtain ⟨E, hnonneg, hspec_e₀, hspec_e₁⟩ := exists_twoPoint_swap_pvm hMpos
  refine ⟨weightedTwoPointMeasure M, inferInstance, E, hnonneg, fun hall ↦ ?_⟩
  have hnorm_e₀ := eLpNorm_twoPointE₀ M hp0
  have hnorm_e₁ := eLpNorm_twoPointE₁ hMpos hp0
  have hcoef_le_B :
      ENNReal.ofReal (C * Real.exp ((Real.pi * |1 / p - 1 / 2| + ε) * |u₀|)) ≤
        ENNReal.ofReal B :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · have hα_eq : α = 2 / p - 1 := abs_of_pos (sub_pos.mpr ((one_lt_div hp0).mpr hlt))
    have hub := hall u₀ (twoPointE₀ M)
    rw [hspec_e₀, hnorm_e₀, hnorm_e₁, mul_one] at hub
    have hle := hub.trans hcoef_le_B
    have hreal : M ^ α ≤ B := by
      rw [hα_eq]
      exact (ENNReal.ofReal_le_ofReal_iff hBpos.le).mp hle
    linarith
  · have hα_eq : α = 1 - 2 / p := by
      have hneg : 2 / p - 1 < 0 := sub_neg.mpr ((div_lt_one hp0).mpr hgt)
      simpa [α] using abs_of_neg hneg
    have hub := hall u₀ (twoPointE₁ M)
    rw [hspec_e₁, hnorm_e₀, hnorm_e₁] at hub
    have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (B * M ^ (2 / p - 1)) := by
      calc (1 : ℝ≥0∞)
        _ ≤ ENNReal.ofReal B * ENNReal.ofReal (M ^ (2 / p - 1)) :=
          hub.trans (by gcongr)
        _ = ENNReal.ofReal (B * M ^ (2 / p - 1)) :=
          (ENNReal.ofReal_mul hBpos.le).symm
    have hreal : 1 ≤ B * M ^ (2 / p - 1) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa using hle)
    have hM_le : M ^ α ≤ B := by
      rw [hα_eq]
      calc M ^ (1 - 2 / p)
        _ ≤ (B * M ^ (2 / p - 1)) * M ^ (1 - 2 / p) :=
          le_mul_of_one_le_left (by positivity) hreal
        _ = B * (M ^ (2 / p - 1) * M ^ (1 - 2 / p)) := by ring
        _ = B := by rw [← Real.rpow_add hMpos, show (2 / p - 1) + (1 - 2 / p) = 0 by ring,
          Real.rpow_zero, mul_one]
    linarith

end BaseAndSharpness

end MeasureTheory
