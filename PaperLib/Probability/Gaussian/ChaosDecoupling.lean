/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GenericChaining.PartitionNorm
public import PaperLib.Probability.Concentration.MultilinearChaos.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.Concentration.GaussianLinearForm
import PaperLib.Probability.Concentration.GaussianMultilinearForm
import PaperLib.Probability.Concentration.MultilinearChaos.Decoupling
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Homogeneous Multilinear Gaussian Chaos and Decoupling Inequalities

Homogeneous order-$d$ multilinear chaos for real arrays on an arbitrary finite type $\iota$,
algebraic and tensor bridges, Gaussian $\mathcal{L}^p$ membership, centering, exact $L^2$
isometry, multilinear polarization, and two-sided $L^p$ decoupling inequalities ($p \ge 1$) for
general mutually independent symmetric random variables and standard product Gaussians (including
the sharp Gaussian convex polarization lower decoupling bound for even convex functions).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.IsSymmetricArray`, `PaperLib.ProbabilityTheory.IsZeroDiagonal`,
  `PaperLib.ProbabilityTheory.symmetrizeZeroDiag`
* `PaperLib.ProbabilityTheory.multilinearChaos`,
  `PaperLib.ProbabilityTheory.decoupledMultilinearChaos`

## Main results

* **Bridges**: `decoupledMultilinearChaos_eq_decoupledGaussianChaos`,
  `multilinearChaos_eq_strictMonoChaos`, `decoupledMultilinearChaos_eq_decoupledChaos`.
* **Gaussian moments & $L^2$ isometry**: `memLp_multilinearChaos_gaussian`,
  `memLp_decoupledMultilinearChaos_gaussian`, `integral_multilinearChaos_gaussian_eq_zero`,
  `integral_decoupledMultilinearChaos_gaussian_eq_zero`, `integral_sq_multilinearChaos_gaussian`,
  `integral_sq_decoupledMultilinearChaos_gaussian`,
  `integral_sq_multilinearChaos_eq_factorial_mul_decoupled`.
* **Polarization & decoupling**: `factorial_mul_decoupledMultilinearChaos_eq_polarization`,
  `eLpNorm_multilinearChaos_le_decoupled`, `eLpNorm_decoupledMultilinearChaos_le`,
  `rpow_integral_multilinearChaos_le_decoupled`, `rpow_integral_decoupledMultilinearChaos_le`,
  `integral_convex_decoupledMultilinearChaos_gaussian_le`,
  `rpow_integral_decoupledMultilinearChaos_gaussian_le`,
  `rpow_integral_multilinearChaos_gaussian_le_decoupled`,
  `rpow_integral_multilinearChaos_gaussian_two_sided_decoupling`,
  `HasLaw.rpow_integral_multilinearChaos_gaussian_two_sided_decoupling`.

## References

* S. Kwapień, *Decoupling Inequalities for Polynomial Chaos*, Ann. Probab. 15(3) (1987),
  1062–1071, doi:10.1214/aop/1176992081.
* V. H. de la Peña and S. J. Montgomery-Smith, *Decoupling Inequalities for the Tail
  Probabilities of Multivariate U-Statistics*, Ann. Probab. 23(2) (1995), 806–816,
  doi:10.1214/aop/1176988291.
* V. H. de la Peña and E. Giné, *Decoupling: From Dependence to Independence*, Springer (1999),
  doi:10.1007/978-1-4612-0537-1.
* R. Latała, *Estimates of Moments and Tails of Gaussian Chaoses*, Ann. Probab. 34(6) (2006),
  2315–2331, doi:10.1214/009117906000000421.

## Tags

gaussian chaos, multilinear chaos, decoupling, polarization, U-statistics, L2 isometry
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

private lemma integrable_sum_finset {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha, Pi.add_def] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_sum_finset {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha, Pi.add_def] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Symmetric Zero-Diagonal Arrays and Multilinear Chaos -/

section DefinitionsAndAlgebra

variable {d : ℕ} {ι : Type*}

/-- Permutation symmetry: `a (i ∘ σ) = a i` for every `σ : Equiv.Perm (Fin d)`. -/
def IsSymmetricArray (a : (Fin d → ι) → ℝ) : Prop :=
  ∀ (i : Fin d → ι) (σ : Equiv.Perm (Fin d)), a (i ∘ σ) = a i

/-- Definitional characterization of `PaperLib.ProbabilityTheory.IsSymmetricArray`. -/
theorem isSymmetricArray_def (a : (Fin d → ι) → ℝ) :
    IsSymmetricArray a ↔ ∀ (i : Fin d → ι) (σ : Equiv.Perm (Fin d)), a (i ∘ σ) = a i := by rfl

/-- Applying a symmetric array to a permuted multi-index leaves its value unchanged. -/
theorem IsSymmetricArray.apply_comp {a : (Fin d → ι) → ℝ} (ha : IsSymmetricArray a)
    (i : Fin d → ι) (σ : Equiv.Perm (Fin d)) : a (i ∘ σ) = a i := ha i σ

/-- The zero array is symmetric. -/
theorem IsSymmetricArray.zero : IsSymmetricArray (0 : (Fin d → ι) → ℝ) := fun _ _ ↦ rfl

/-- The sum of two symmetric arrays is symmetric. -/
theorem IsSymmetricArray.add {a b : (Fin d → ι) → ℝ} (ha : IsSymmetricArray a)
    (hb : IsSymmetricArray b) : IsSymmetricArray (a + b) := fun i σ ↦ by simp [ha i σ, hb i σ]

/-- Any real scalar multiple of a symmetric array is symmetric. -/
theorem IsSymmetricArray.smul (c : ℝ) {a : (Fin d → ι) → ℝ} (ha : IsSymmetricArray a) :
    IsSymmetricArray (c • a) := fun i σ ↦ by simp [ha i σ]

/-- Tetrahedral zero-diagonal condition: `a i = 0` whenever `i : Fin d → ι` is not injective. -/
def IsZeroDiagonal (a : (Fin d → ι) → ℝ) : Prop :=
  ∀ i : Fin d → ι, ¬ Function.Injective i → a i = 0

/-- Definitional characterization of `PaperLib.ProbabilityTheory.IsZeroDiagonal`. -/
theorem isZeroDiagonal_def (a : (Fin d → ι) → ℝ) :
    IsZeroDiagonal a ↔ ∀ i : Fin d → ι, ¬ Function.Injective i → a i = 0 := by rfl

/-- A zero-diagonal array vanishes at any non-injective multi-index. -/
theorem IsZeroDiagonal.apply_of_not_injective {a : (Fin d → ι) → ℝ} (ha : IsZeroDiagonal a)
    {i : Fin d → ι} (hi : ¬ Function.Injective i) : a i = 0 := ha i hi

/-- A zero-diagonal array vanishes whenever two distinct coordinates coincide. -/
theorem IsZeroDiagonal.apply_of_eq {a : (Fin d → ι) → ℝ} (ha : IsZeroDiagonal a)
    {i : Fin d → ι} {r s : Fin d} (hrs : r ≠ s) (heq : i r = i s) : a i = 0 :=
  ha i fun hinj ↦ hrs (hinj heq)

/-- The zero array is zero-diagonal. -/
theorem IsZeroDiagonal.zero : IsZeroDiagonal (0 : (Fin d → ι) → ℝ) := fun _ _ ↦ rfl

/-- The sum of two zero-diagonal arrays is zero-diagonal. -/
theorem IsZeroDiagonal.add {a b : (Fin d → ι) → ℝ} (ha : IsZeroDiagonal a)
    (hb : IsZeroDiagonal b) : IsZeroDiagonal (a + b) := fun i hi ↦ by simp [ha i hi, hb i hi]

/-- Any real scalar multiple of a zero-diagonal array is zero-diagonal. -/
theorem IsZeroDiagonal.smul (c : ℝ) {a : (Fin d → ι) → ℝ} (ha : IsZeroDiagonal a) :
    IsZeroDiagonal (c • a) := fun i hi ↦ by simp [ha i hi]

/-- Zero-diagonal symmetrization of an order-`d` real array. -/
noncomputable def symmetrizeZeroDiag (a : (Fin d → ι) → ℝ) (i : Fin d → ι) : ℝ :=
  have _ := Classical.propDecidable (Function.Injective i)
  if Function.Injective i then ((Nat.factorial d : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin d), a (i ∘ σ)
  else 0

/-- Defining formula for `PaperLib.ProbabilityTheory.symmetrizeZeroDiag`. -/
theorem symmetrizeZeroDiag_def (a : (Fin d → ι) → ℝ) (i : Fin d → ι) :
    symmetrizeZeroDiag a i =
      have _ := Classical.propDecidable (Function.Injective i)
      if Function.Injective i then ((Nat.factorial d : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin d), a (i ∘ σ)
      else 0 := by rfl

/-- `symmetrizeZeroDiag a` is always symmetric. -/
theorem isSymmetricArray_symmetrizeZeroDiag (a : (Fin d → ι) → ℝ) :
    IsSymmetricArray (symmetrizeZeroDiag a) := fun i τ ↦ by
  simp only [symmetrizeZeroDiag_def]
  have hiff : Function.Injective (i ∘ τ) ↔ Function.Injective i :=
    ⟨fun h x y hxy ↦ τ.symm.injective (h (by simpa [Function.comp_apply] using hxy)),
      fun h ↦ h.comp τ.injective⟩
  by_cases hi : Function.Injective i
  · simp only [hiff.mpr hi, hi, ↓reduceIte]
    exact congrArg _ (Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl)
  · simp only [mt hiff.mp hi, hi, ↓reduceIte]

/-- `symmetrizeZeroDiag a` is always zero-diagonal. -/
theorem isZeroDiagonal_symmetrizeZeroDiag (a : (Fin d → ι) → ℝ) :
    IsZeroDiagonal (symmetrizeZeroDiag a) := fun i hi ↦ by simp [symmetrizeZeroDiag_def, hi]

/-- If `a` is symmetric and zero-diagonal, then `symmetrizeZeroDiag a = a`. -/
theorem symmetrizeZeroDiag_eq_self {a : (Fin d → ι) → ℝ}
    (hsym : IsSymmetricArray a) (hdiag : IsZeroDiagonal a) : symmetrizeZeroDiag a = a := by
  funext i; simp only [symmetrizeZeroDiag_def]
  by_cases hi : Function.Injective i
  · simp only [hi, ↓reduceIte]
    rw [show ∑ σ : Equiv.Perm (Fin d), a (i ∘ σ) = (Nat.factorial d : ℝ) * a i by
      simp [hsym i, Fintype.card_perm], ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_mul]
  · simp only [hi, ↓reduceIte, hdiag i hi]

variable [Fintype ι]

/-- Homogeneous order-`d` multilinear chaos `S_d(a, g) = ∑ i, a i * ∏ r, g (i r)`. -/
def multilinearChaos (a : (Fin d → ι) → ℝ) (g : ι → ℝ) : ℝ :=
  ∑ i : Fin d → ι, a i * ∏ r : Fin d, g (i r)

/-- Defining expansion of `PaperLib.ProbabilityTheory.multilinearChaos`. -/
theorem multilinearChaos_def (a : (Fin d → ι) → ℝ) :
    multilinearChaos a = fun g ↦ ∑ i : Fin d → ι, a i * ∏ r : Fin d, g (i r) := by rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.multilinearChaos`. -/
@[simp, grind =] theorem multilinearChaos_apply (a : (Fin d → ι) → ℝ) (g : ι → ℝ) :
    multilinearChaos a g = ∑ i : Fin d → ι, a i * ∏ r : Fin d, g (i r) := by rfl

/-- The multilinear chaos of the zero array vanishes identically. -/
theorem multilinearChaos_zero (g : ι → ℝ) :
    multilinearChaos (0 : (Fin d → ι) → ℝ) g = 0 := by simp [multilinearChaos_apply]

/-- Additivity of `multilinearChaos` in the coefficient array. -/
theorem multilinearChaos_add (a b : (Fin d → ι) → ℝ) (g : ι → ℝ) :
    multilinearChaos (a + b) g = multilinearChaos a g + multilinearChaos b g := by
  simp [multilinearChaos_apply, add_mul, Finset.sum_add_distrib]

/-- Subtractivity of `multilinearChaos` in the coefficient array. -/
theorem multilinearChaos_sub (a b : (Fin d → ι) → ℝ) (g : ι → ℝ) :
    multilinearChaos (a - b) g = multilinearChaos a g - multilinearChaos b g := by
  simp [multilinearChaos_apply, sub_mul, Finset.sum_sub_distrib]

/-- Negation of `multilinearChaos` in the coefficient array. -/
theorem multilinearChaos_neg (a : (Fin d → ι) → ℝ) (g : ι → ℝ) :
    multilinearChaos (-a) g = -multilinearChaos a g := by
  simp [multilinearChaos_apply, Finset.sum_neg_distrib]

/-- Scalar homogeneity of `multilinearChaos` in the coefficient array. -/
theorem multilinearChaos_smul (c : ℝ) (a : (Fin d → ι) → ℝ) (g : ι → ℝ) :
    multilinearChaos (c • a) g = c * multilinearChaos a g := by
  simp [multilinearChaos_apply, mul_assoc, Finset.mul_sum]

/-- Degree-`d` homogeneity of `multilinearChaos` in the argument `g`. -/
theorem multilinearChaos_scale (a : (Fin d → ι) → ℝ) (c : ℝ) (g : ι → ℝ) :
    multilinearChaos a (c • g) = c ^ d * multilinearChaos a g := by
  simp only [multilinearChaos_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetrizing a zero-diagonal array leaves `multilinearChaos` unchanged. -/
theorem multilinearChaos_symmetrizeZeroDiag {a : (Fin d → ι) → ℝ}
    (hdiag : IsZeroDiagonal a) (g : ι → ℝ) :
    multilinearChaos (symmetrizeZeroDiag a) g = multilinearChaos a g := by
  simp only [multilinearChaos_apply, symmetrizeZeroDiag_def]
  have hterm : ∀ i : Fin d → ι,
      (have _ := Classical.propDecidable (Function.Injective i)
        if Function.Injective i then ((Nat.factorial d : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin d), a (i ∘ σ)
        else 0) * ∏ r : Fin d, g (i r) =
      ((Nat.factorial d : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin d), a (i ∘ σ) * ∏ r : Fin d, g (i r) := fun i ↦ by
    by_cases hi : Function.Injective i
    · simp only [hi, ↓reduceIte, mul_assoc, Finset.sum_mul]
    · simp only [hi, ↓reduceIte, zero_mul]
      refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ ?_)).symm
      rw [hdiag (i ∘ σ) fun h ↦
        hi fun x y hxy ↦ σ.symm.injective (h (by simpa [Function.comp_apply] using hxy)), zero_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [show ∀ σ : Equiv.Perm (Fin d),
      (∑ i : Fin d → ι, a (i ∘ σ) * ∏ r : Fin d, g (i r)) =
        ∑ i : Fin d → ι, a i * ∏ r : Fin d, g (i r) from fun σ ↦
      Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl ι)) _ _ fun i ↦ by
        change a (i ∘ σ) * ∏ r : Fin d, g (i r) = a (i ∘ σ) * ∏ r : Fin d, g (i (σ r))
        congr 1; exact (Equiv.prod_comp σ fun r ↦ g (i r)).symm,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_mul]

/-- Continuity of `multilinearChaos a` as a function of `g : ι → ℝ`. -/
@[fun_prop] theorem continuous_multilinearChaos (a : (Fin d → ι) → ℝ) :
    Continuous (multilinearChaos a) := by rw [multilinearChaos_def]; fun_prop

/-- Borel measurability of `multilinearChaos a` as a function of `g : ι → ℝ`. -/
@[fun_prop] theorem measurable_multilinearChaos (a : (Fin d → ι) → ℝ) :
    Measurable (multilinearChaos a) := (continuous_multilinearChaos a).measurable

/-- Decoupled order-`d` multilinear chaos `S̃_d(a, g) = ∑ i, a i * ∏ r, g r (i r)`. -/
def decoupledMultilinearChaos (a : (Fin d → ι) → ℝ) (g : Fin d → ι → ℝ) : ℝ :=
  ∑ i : Fin d → ι, a i * ∏ r : Fin d, g r (i r)

/-- Defining expansion of `PaperLib.ProbabilityTheory.decoupledMultilinearChaos`. -/
theorem decoupledMultilinearChaos_def (a : (Fin d → ι) → ℝ) :
    decoupledMultilinearChaos a = fun g ↦ ∑ i : Fin d → ι, a i * ∏ r : Fin d, g r (i r) := by rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.decoupledMultilinearChaos`. -/
@[simp, grind =] theorem decoupledMultilinearChaos_apply (a : (Fin d → ι) → ℝ)
    (g : Fin d → ι → ℝ) : decoupledMultilinearChaos a g =
      ∑ i : Fin d → ι, a i * ∏ r : Fin d, g r (i r) := by rfl

/-- The decoupled multilinear chaos of the zero array vanishes identically. -/
theorem decoupledMultilinearChaos_zero (g : Fin d → ι → ℝ) :
    decoupledMultilinearChaos (0 : (Fin d → ι) → ℝ) g = 0 := by
  simp [decoupledMultilinearChaos_apply]

/-- Additivity of `decoupledMultilinearChaos` in the coefficient array. -/
theorem decoupledMultilinearChaos_add (a b : (Fin d → ι) → ℝ) (g : Fin d → ι → ℝ) :
    decoupledMultilinearChaos (a + b) g =
      decoupledMultilinearChaos a g + decoupledMultilinearChaos b g := by
  simp [decoupledMultilinearChaos_apply, add_mul, Finset.sum_add_distrib]

/-- Subtractivity of `decoupledMultilinearChaos` in the coefficient array. -/
theorem decoupledMultilinearChaos_sub (a b : (Fin d → ι) → ℝ) (g : Fin d → ι → ℝ) :
    decoupledMultilinearChaos (a - b) g =
      decoupledMultilinearChaos a g - decoupledMultilinearChaos b g := by
  simp [decoupledMultilinearChaos_apply, sub_mul, Finset.sum_sub_distrib]

/-- Negation of `decoupledMultilinearChaos` in the coefficient array. -/
theorem decoupledMultilinearChaos_neg (a : (Fin d → ι) → ℝ) (g : Fin d → ι → ℝ) :
    decoupledMultilinearChaos (-a) g = -decoupledMultilinearChaos a g := by
  simp [decoupledMultilinearChaos_apply, Finset.sum_neg_distrib]

/-- Scalar homogeneity of `decoupledMultilinearChaos` in the coefficient array. -/
theorem decoupledMultilinearChaos_smul (c : ℝ) (a : (Fin d → ι) → ℝ) (g : Fin d → ι → ℝ) :
    decoupledMultilinearChaos (c • a) g = c * decoupledMultilinearChaos a g := by
  simp [decoupledMultilinearChaos_apply, mul_assoc, Finset.mul_sum]

/-- Evaluating `decoupledMultilinearChaos` on `(g, …, g)` recovers `multilinearChaos a g`. -/
theorem decoupledMultilinearChaos_diag (a : (Fin d → ι) → ℝ) (g : ι → ℝ) :
    decoupledMultilinearChaos a (fun _ ↦ g) = multilinearChaos a g := by rfl

/-- Continuity of `decoupledMultilinearChaos a` as a function of `g : Fin d → ι → ℝ`. -/
@[fun_prop] theorem continuous_decoupledMultilinearChaos (a : (Fin d → ι) → ℝ) :
    Continuous (decoupledMultilinearChaos a) := by rw [decoupledMultilinearChaos_def]; fun_prop

/-- Borel measurability of `decoupledMultilinearChaos a` as a function of `g : Fin d → ι → ℝ`. -/
@[fun_prop] theorem measurable_decoupledMultilinearChaos (a : (Fin d → ι) → ℝ) :
    Measurable (decoupledMultilinearChaos a) := (continuous_decoupledMultilinearChaos a).measurable

end DefinitionsAndAlgebra

/-! ### 2. Bridges to Tensor Decoupled Chaos and Strictly Increasing Chaos -/

section Bridges

/-- On `ι = Fin n`, `decoupledMultilinearChaos` coincides with tensor `decoupledGaussianChaos`. -/
theorem decoupledMultilinearChaos_eq_decoupledGaussianChaos {d n : ℕ}
    (a : (Fin d → Fin n) → ℝ) (g : Fin d → Fin n → ℝ) :
    decoupledMultilinearChaos a g =
      _root_.ProbabilityTheory.decoupledGaussianChaos (n := fun _ : Fin d ↦ n) a g := by rfl

private lemma strictMono_perm_eq_one {d : ℕ} {τ : Equiv.Perm (Fin d)} (hτ : StrictMono τ) :
    τ = 1 :=
  Equiv.ext fun r ↦ le_antisymm (by
    have hinv : StrictMono τ.symm := fun a b hab ↦ by
      by_contra h; exact not_le_of_gt hab (by simpa using hτ.monotone (le_of_not_gt h))
    simpa using hinv.id_le (τ r)) (hτ.id_le r)

private lemma existsUnique_perm_strictMono {d n : ℕ} {i : Fin d → Fin n}
    (hi : Function.Injective i) : ∃! σ : Equiv.Perm (Fin d), StrictMono (i ∘ σ) := by
  have h0 : StrictMono (i ∘ Tuple.sort i) :=
    (Tuple.monotone_sort i).strictMono_of_injective (hi.comp (Tuple.sort i).injective)
  refine ⟨Tuple.sort i, h0, fun σ hσ ↦ ?_⟩
  have hτ : StrictMono ((Tuple.sort i)⁻¹ * σ) := fun a b hab ↦
    h0.lt_iff_lt.mp (by simpa [Function.comp_apply, Equiv.Perm.mul_apply] using hσ hab)
  rw [← mul_one (Tuple.sort i), ← strictMono_perm_eq_one hτ]; simp

private lemma symmChaosCoeff_factorial_smul_eq {d n : ℕ} {a : (Fin d → Fin n) → ℝ}
    (hsym : IsSymmetricArray a) (hdiag : IsZeroDiagonal a) (i : Fin d → Fin n) :
    symmChaosCoeff ((Nat.factorial d : ℝ) • a) i = a i := by
  by_cases hi : Function.Injective i
  · obtain ⟨σ₀, hσ₀, huniq⟩ := existsUnique_perm_strictMono hi
    rw [symmChaosCoeff_def, Finset.sum_eq_single σ₀]
    · simp only [hσ₀, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hsym i σ₀]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_mul]
    · intro σ _ hne; simp [show ¬ StrictMono (i ∘ σ) from fun hs ↦ hne (huniq σ hs)]
    · exact fun h ↦ absurd (Finset.mem_univ σ₀) h
  · rw [symmChaosCoeff_eq_zero_of_not_injective _ hi, hdiag i hi]

/-- Bridge from `decoupledMultilinearChaos` on `Fin n` to `decoupledChaos (d! • a)`. -/
theorem decoupledMultilinearChaos_eq_decoupledChaos {d n : ℕ} {Ω : Type*}
    {a : (Fin d → Fin n) → ℝ} (hsym : IsSymmetricArray a) (hdiag : IsZeroDiagonal a)
    (ξ : Fin n → Ω → ℝ) (ω : Fin d → Ω) :
    decoupledMultilinearChaos a (fun r j ↦ ξ j (ω r)) =
      decoupledChaos ((Nat.factorial d : ℝ) • a) ξ ω :=
  Finset.sum_congr rfl fun i _ ↦ by rw [symmChaosCoeff_factorial_smul_eq hsym hdiag i]

/-- Bridge from `multilinearChaos` on `Fin n` to `strictMonoChaos (d! • a)`. -/
theorem multilinearChaos_eq_strictMonoChaos {d n : ℕ} {Ω : Type*}
    {a : (Fin d → Fin n) → ℝ} (hsym : IsSymmetricArray a) (hdiag : IsZeroDiagonal a)
    (ξ : Fin n → Ω → ℝ) (ω : Ω) :
    multilinearChaos a (fun j ↦ ξ j ω) =
      strictMonoChaos ((Nat.factorial d : ℝ) • a) ξ ω := by
  rw [← decoupledMultilinearChaos_diag,
    decoupledMultilinearChaos_eq_decoupledChaos hsym hdiag ξ (fun _ ↦ ω),
    decoupledChaos_const]

private lemma multilinearChaos_eq_strictMonoChaos_equiv {d : ℕ} {ι Ω : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) {a : (Fin d → ι) → ℝ}
    (hsym : IsSymmetricArray a) (hdiag : IsZeroDiagonal a) (ξ : ι → Ω → ℝ) :
    (fun ω ↦ multilinearChaos a (fun j ↦ ξ j ω)) =
      strictMonoChaos
        ((Nat.factorial d : ℝ) • fun k ↦ a (e.symm ∘ k)) (fun m ↦ ξ (e.symm m)) := funext fun ω ↦ by
  rw [← multilinearChaos_eq_strictMonoChaos (fun k σ ↦ hsym (e.symm ∘ k) σ)
    (fun k hk ↦ hdiag (e.symm ∘ k) fun h ↦ hk ((e.symm.injective.of_comp_iff k).mp h))]
  exact (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin d)) e.symm) _ _ fun _ ↦ rfl).symm

private lemma decoupledMultilinearChaos_eq_decoupledChaos_equiv {d : ℕ} {ι Ω : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) {a : (Fin d → ι) → ℝ}
    (hsym : IsSymmetricArray a) (hdiag : IsZeroDiagonal a) (ξ : ι → Ω → ℝ) :
    (fun ω : Fin d → Ω ↦ decoupledMultilinearChaos a (fun r j ↦ ξ j (ω r))) =
      decoupledChaos
        ((Nat.factorial d : ℝ) • fun k ↦ a (e.symm ∘ k)) (fun m ↦ ξ (e.symm m)) := funext fun ω ↦ by
  rw [← decoupledMultilinearChaos_eq_decoupledChaos (fun k σ ↦ hsym (e.symm ∘ k) σ)
    (fun k hk ↦ hdiag (e.symm ∘ k) fun h ↦ hk ((e.symm.injective.of_comp_iff k).mp h))]
  exact (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin d)) e.symm) _ _ fun _ ↦ rfl).symm

end Bridges

/-! ### 3. Gaussian Moments and Exact $L^2$ Isometry -/

section GaussianMoments

private lemma memLp_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (j : ι)
    {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (fun g : ι → ℝ ↦ g j) p (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hlaw : HasLaw (fun g : ι → ℝ ↦ g j) (gaussianReal 0 1)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
    ⟨(measurable_pi_apply j).aemeasurable,
      (MeasureTheory.measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) j).map_eq⟩
  lift p to ℝ≥0 using hp; exact hlaw.hasSubgaussianMGF_gaussianReal_zero.memLp p

private lemma memLp_finset_prod_of_all_finite {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset κ) {f : κ → Ω → ℝ}
    (hf : ∀ r ∈ s, ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp (f r) q μ) :
    ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp (fun ω ↦ ∏ r ∈ s, f r ω) p μ := by
  classical
  induction s using Finset.induction with
  | empty => intro p _; simpa using (memLp_const (1 : ℝ))
  | @insert a s ha ih =>
    intro p hp
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)
    rw [show (fun ω ↦ ∏ r ∈ insert a s, f r ω) = fun ω ↦ f a ω * ∏ r ∈ s, f r ω from
      funext fun ω ↦ Finset.prod_insert ha]
    rcases eq_or_ne p 0 with rfl | _
    · exact memLp_zero_iff_aestronglyMeasurable.mpr
        ((hfa 0 (by simp)).aestronglyMeasurable.mul (hfs 0 (by simp)).aestronglyMeasurable)
    · have _ : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
        rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
          ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]⟩
      exact (hfa (2 * p) (ENNReal.mul_ne_top (by simp) hp)).fun_mul
        (hfs (2 * p) (ENNReal.mul_ne_top (by simp) hp))

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- Every homogeneous multilinear chaos `multilinearChaos a` belongs to
$\mathcal{L}^p(\gamma_\iota)$ for every finite exponent `p ≠ ∞`. -/
theorem memLp_multilinearChaos_gaussian (a : (Fin d → ι) → ℝ) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (multilinearChaos a) p (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  rw [multilinearChaos_def]
  exact memLp_sum_finset Finset.univ fun i _ ↦ MemLp.const_mul (memLp_finset_prod_of_all_finite
    Finset.univ (fun r _ _ hq ↦ memLp_eval_pi_gaussianReal (i r) hq) p hp) (a i)

/-- Every decoupled multilinear chaos `decoupledMultilinearChaos a` belongs to
$\mathcal{L}^p(\gamma_\iota^{\otimes d})$ for every finite exponent `p ≠ ∞`. -/
theorem memLp_decoupledMultilinearChaos_gaussian (a : (Fin d → ι) → ℝ) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (decoupledMultilinearChaos a) p
      (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  rw [decoupledMultilinearChaos_def]
  refine memLp_sum_finset Finset.univ fun i _ ↦ MemLp.const_mul
    (memLp_finset_prod_of_all_finite Finset.univ (fun r _ _ hq ↦
      (memLp_eval_pi_gaussianReal (i r) hq).comp_measurePreserving
        (MeasureTheory.measurePreserving_eval
          (fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) r)) p hp) (a i)

private lemma integral_eval_pi_gaussianReal_comp (j : ι) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ g : ι → ℝ, f (g j) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x : ℝ, f x ∂gaussianReal 0 1 := by
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) j
  have h := integral_map hmp.measurable.aemeasurable (f := f)
    (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hmp.map_eq] at h; exact h.symm

private lemma integral_eval_pi_gaussianReal (j : ι) :
    ∫ g : ι → ℝ, g j ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  rw [integral_eval_pi_gaussianReal_comp j (f := fun x : ℝ ↦ x) measurable_id,
    integral_id_gaussianReal]

private lemma integral_sq_eval_pi_gaussianReal (j : ι) :
    ∫ g : ι → ℝ, (g j) ^ 2 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 1 := by
  rw [integral_eval_pi_gaussianReal_comp j (f := fun x : ℝ ↦ x ^ 2) (measurable_id.pow_const 2)]
  have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  rw [variance_eq_integral aemeasurable_id] at hv
  simpa [integral_id_gaussianReal] using hv

/-- For `d ≥ 1` and any zero-diagonal array `a`, `multilinearChaos a` has zero Gaussian mean. -/
theorem integral_multilinearChaos_gaussian_eq_zero (hd : 1 ≤ d) {a : (Fin d → ι) → ℝ}
    (hdiag : IsZeroDiagonal a) :
    ∫ g : ι → ℝ, multilinearChaos a g ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  simp only [multilinearChaos_apply]
  rw [integral_sum_finset Finset.univ fun i _ ↦ Integrable.const_mul
    ((memLp_finset_prod_of_all_finite Finset.univ
      (fun r _ _ hq ↦ memLp_eval_pi_gaussianReal (i r) hq) 1 (by simp)).integrable le_rfl) (a i)]
  refine Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_const_mul]
    by_cases hi : Function.Injective i
    · rw [((iIndepFun_pi (μ := fun _ : ι ↦ gaussianReal 0 1) (X := fun _ (x : ℝ) ↦ x)
          fun _ ↦ aemeasurable_id).precomp hi).integral_fun_prod_eq_prod_integral
          fun r ↦ (measurable_pi_apply (i r)).aestronglyMeasurable,
        Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d))
          (integral_eval_pi_gaussianReal (i ⟨0, hd⟩)), mul_zero]
    · rw [hdiag i hi, zero_mul]

/-- For `d ≥ 1` and any array `a`, `decoupledMultilinearChaos a` has zero Gaussian mean. -/
theorem integral_decoupledMultilinearChaos_gaussian_eq_zero (hd : 1 ≤ d) (a : (Fin d → ι) → ℝ) :
    ∫ g : Fin d → ι → ℝ, decoupledMultilinearChaos a g
      ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  simp only [decoupledMultilinearChaos_apply]
  rw [integral_sum_finset Finset.univ
    (f := fun i (g : Fin d → ι → ℝ) ↦ a i * ∏ r : Fin d, g r (i r)) fun i _ ↦
      Integrable.const_mul ((memLp_finset_prod_of_all_finite Finset.univ (fun r _ _ hq ↦
        (memLp_eval_pi_gaussianReal (i r) hq).comp_measurePreserving
          (MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ γ) r)) 1 (by simp)).integrable
        le_rfl) (a i)]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_const_mul,
      MeasureTheory.integral_fintype_prod_eq_prod (f := fun (r : Fin d) (x : ι → ℝ) ↦ x (i r)),
      Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d))
        (integral_eval_pi_gaussianReal (i ⟨0, hd⟩)), mul_zero]

/-- Exact $L^2$ isometry for decoupled multilinear Gaussian chaos. -/
theorem integral_sq_decoupledMultilinearChaos_gaussian (a : (Fin d → ι) → ℝ) :
    ∫ g : Fin d → ι → ℝ, (decoupledMultilinearChaos a g) ^ 2
      ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∑ i : Fin d → ι, (a i) ^ 2 :=
  _root_.ProbabilityTheory.integral_sq_multilinear_gaussian (α := fun _ : Fin d ↦ ι) a

private lemma sum_sq_eq_factorial_mul_sum_strictMono {n : ℕ} {b : (Fin d → Fin n) → ℝ}
    (hsym : IsSymmetricArray b) (hdiag : IsZeroDiagonal b) :
    (∑ i : Fin d → Fin n, (b i) ^ 2) =
      (Nat.factorial d : ℝ) * ∑ k ∈ Finset.univ.filter StrictMono, (b k) ^ 2 := by
  classical
  have h1 : (∑ i : Fin d → Fin n, (b i) ^ 2) =
      ∑ i ∈ Finset.univ.filter Function.Injective, (b i) ^ 2 := by
    rw [← Finset.sum_subset (Finset.filter_subset Function.Injective Finset.univ)]
    exact fun i _ hi ↦ by
      rw [hdiag i fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩), sq, mul_zero]
  have h2 : ∑ k ∈ Finset.univ.filter StrictMono, ∑ σ : Equiv.Perm (Fin d), (b (k ∘ σ)) ^ 2 =
      ∑ i ∈ Finset.univ.filter Function.Injective, (b i) ^ 2 := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ p.1 ∘ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun i hi ↦ ?_) fun _ _ ↦ rfl
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.injective.comp p.2.injective⟩
    · have h1' : StrictMono p₁.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
      have h2' : StrictMono p₂.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
      have hp2_eq : p₁.2 = p₂.2 := Equiv.symm_bijective.injective <|
        (existsUnique_perm_strictMono (h1'.injective.comp p₁.2.injective)).unique
          (by simpa [Function.comp_assoc] using h1')
          (by rw [heq]; simpa [Function.comp_assoc] using h2')
      exact Prod.ext (funext fun r ↦ by simpa [hp2_eq] using congrFun heq (p₁.2.symm r)) hp2_eq
    · obtain ⟨σ, hσ, _⟩ := existsUnique_perm_strictMono (Finset.mem_filter.mp hi).2
      exact ⟨(i ∘ σ, σ.symm), by simp [hσ], funext fun r ↦ by simp [Function.comp_apply]⟩
  rw [h1, ← h2]
  simp_rw [show ∀ k : Fin d → Fin n,
      ∑ σ : Equiv.Perm (Fin d), (b (k ∘ σ)) ^ 2 = (Nat.factorial d : ℝ) * (b k) ^ 2 from
    fun k ↦ by simp [hsym k, Fintype.card_perm], ← Finset.mul_sum]

/-- Exact $L^2$ isometry for symmetric zero-diagonal homogeneous multilinear Gaussian chaos. -/
theorem integral_sq_multilinearChaos_gaussian {a : (Fin d → ι) → ℝ}
    (hsym : IsSymmetricArray a) (hdiag : IsZeroDiagonal a) :
    ∫ g : ι → ℝ, (multilinearChaos a g) ^ 2 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      (Nat.factorial d : ℝ) * ∑ i : Fin d → ι, (a i) ^ 2 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let b : (Fin d → Fin (Fintype.card ι)) → ℝ := fun k ↦ a (e.symm ∘ k)
  have hbsym : IsSymmetricArray b := fun k σ ↦ hsym (e.symm ∘ k) σ
  have hbdiag : IsZeroDiagonal b := fun k hk ↦
    hdiag (e.symm ∘ k) fun hinj ↦ hk ((e.symm.injective.of_comp_iff k).mp hinj)
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin (Fintype.card ι) ↦ gaussianReal 0 1) := by
    simpa using MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (Fintype.card ι) ↦ gaussianReal 0 1) e
  have hcomp : ∀ g : ι → ℝ,
      multilinearChaos b (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e g) = multilinearChaos a g :=
    fun g ↦ Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin d)) e.symm) _ _ fun k ↦
      congrArg _ (Finset.prod_congr rfl fun r _ ↦ by
        simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply])
  rw [show ∫ g : ι → ℝ, (multilinearChaos a g) ^ 2 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x : Fin (Fintype.card ι) → ℝ, (multilinearChaos b x) ^ 2
        ∂(Measure.pi fun _ : Fin (Fintype.card ι) ↦ gaussianReal 0 1) from by
    rw [← hmp.integral_comp' (g := fun x ↦ (multilinearChaos b x) ^ 2)]
    exact integral_congr_ae (ae_of_all _ fun g ↦ by dsimp only; rw [hcomp g])]
  simp_rw [show ∀ x : Fin (Fintype.card ι) → ℝ, multilinearChaos b x =
      strictMonoChaos ((Nat.factorial d : ℝ) • b)
        (fun j (y : Fin (Fintype.card ι) → ℝ) ↦ y j) x from
    fun x ↦ multilinearChaos_eq_strictMonoChaos hbsym hbdiag (fun j y ↦ y j) x]
  rw [integral_strictMonoChaos_sq ((Nat.factorial d : ℝ) • b)
    (iIndepFun_pi (μ := fun _ ↦ gaussianReal 0 1) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id)
    (fun j ↦ memLp_eval_pi_gaussianReal j (by simp)) (fun j ↦ integral_eval_pi_gaussianReal j)]
  simp only [Pi.smul_apply, smul_eq_mul, integral_sq_eval_pi_gaussianReal, Finset.prod_const_one,
    mul_one, mul_pow, ← Finset.mul_sum]
  have hsum_b : ∑ i : Fin d → ι, (a i) ^ 2 = ∑ k : Fin d → Fin (Fintype.card ι), (b k) ^ 2 :=
    (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin d)) e.symm) _ _ fun _ ↦ rfl).symm
  rw [hsum_b, sum_sq_eq_factorial_mul_sum_strictMono hbsym hbdiag]; ring

/-- Exact $L^2$ comparison between coupled and decoupled symmetric zero-diagonal Gaussian chaos. -/
theorem integral_sq_multilinearChaos_eq_factorial_mul_decoupled {a : (Fin d → ι) → ℝ}
    (hsym : IsSymmetricArray a) (hdiag : IsZeroDiagonal a) :
    ∫ g : ι → ℝ, (multilinearChaos a g) ^ 2 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      (Nat.factorial d : ℝ) *
        ∫ g : Fin d → ι → ℝ, (decoupledMultilinearChaos a g) ^ 2
          ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  rw [integral_sq_multilinearChaos_gaussian hsym hdiag,
    integral_sq_decoupledMultilinearChaos_gaussian]

end GaussianMoments

/-! ### 4. Multilinear Polarization Identity -/

section Polarization

private def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

private lemma sum_prod_rademacherSign_eq {d : ℕ} (f : Fin d → Fin d) :
    (∑ ε : Fin d → Bool,
      (∏ r : Fin d, rademacherSign (ε r)) * ∏ r : Fin d, rademacherSign (ε (f r))) =
      if Function.Bijective f then (2 : ℝ) ^ d else 0 := by
  classical
  have hprod : ∀ ε : Fin d → Bool,
      (∏ r : Fin d, rademacherSign (ε r)) * ∏ r : Fin d, rademacherSign (ε (f r)) =
        ∏ s : Fin d, (rademacherSign (ε s)) ^ (1 + (Finset.univ.filter fun r ↦ f r = s).card) :=
    fun ε ↦ by
      rw [show ∏ r : Fin d, rademacherSign (ε (f r)) =
          ∏ s : Fin d, (rademacherSign (ε s)) ^ (Finset.univ.filter fun r ↦ f r = s).card from by
        rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        exact Finset.prod_congr rfl fun s _ ↦ by
          rw [← Finset.prod_const]
          exact Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2],
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun s _ ↦ by rw [pow_add, pow_one]
  simp_rw [hprod]
  rw [← Fintype.prod_sum fun s (b : Bool) ↦
    (rademacherSign b) ^ (1 + (Finset.univ.filter fun r ↦ f r = s).card)]
  by_cases hf : Function.Bijective f
  · simp only [hf, ↓reduceIte]
    have hcard : ∀ s : Fin d, (Finset.univ.filter fun r ↦ f r = s).card = 1 := fun s ↦ by
      obtain ⟨r₀, hr₀⟩ := hf.2 s
      rw [show (Finset.univ.filter fun r ↦ f r = s) = {r₀} from by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ hf.1 (h.trans hr₀.symm), fun h ↦ h ▸ hr₀⟩, Finset.card_singleton]
    simp_rw [hcard]; simp [rademacherSign]
  · simp only [hf, ↓reduceIte]
    obtain ⟨s₀, hs₀⟩ := not_forall.mp (show ¬ Function.Surjective f from
      fun hs ↦ hf ⟨Finite.injective_iff_surjective.mpr hs, hs⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
    rw [show (Finset.univ.filter fun r ↦ f r = s₀) = ∅ from by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; exact fun h ↦ hs₀ ⟨r, h⟩, Finset.card_empty]
    simp [rademacherSign]

/-- **Multilinear polarization identity** for symmetric order-`d` arrays:
`d! * decoupledMultilinearChaos a x` equals the Rademacher-signed average of
`multilinearChaos a (∑ r, ε_r x^(r))` over `ε ∈ {-1, +1}^d`. -/
theorem factorial_mul_decoupledMultilinearChaos_eq_polarization {d : ℕ} {ι : Type*} [Fintype ι]
    {a : (Fin d → ι) → ℝ} (hsym : IsSymmetricArray a) (x : Fin d → ι → ℝ) :
    (Nat.factorial d : ℝ) * decoupledMultilinearChaos a x =
      ((2 : ℝ) ^ d)⁻¹ *
        ∑ ε : Fin d → Bool,
          (∏ r : Fin d, (if ε r then (1 : ℝ) else -1)) *
            multilinearChaos a (fun j ↦ ∑ r : Fin d, (if ε r then (1 : ℝ) else -1) * x r j) := by
  classical
  have hexp : ∀ ε : Fin d → Bool,
      (∏ r : Fin d, (if ε r then (1 : ℝ) else -1)) *
        multilinearChaos a (fun j ↦ ∑ r : Fin d, (if ε r then (1 : ℝ) else -1) * x r j) =
      ∑ f : Fin d → Fin d,
        ((∏ r : Fin d, rademacherSign (ε r)) * ∏ r : Fin d, rademacherSign (ε (f r))) *
          ∑ i : Fin d → ι, a i * ∏ r : Fin d, x (f r) (i r) := fun ε ↦ by
    simp only [multilinearChaos_apply]; rw [Finset.mul_sum]
    simp_rw [show ∀ i : Fin d → ι, (∏ r : Fin d, (if ε r then (1 : ℝ) else -1)) *
        (a i * ∏ r : Fin d, ∑ s : Fin d, (if ε s then (1 : ℝ) else -1) * x s (i r)) =
        ∑ f : Fin d → Fin d,
          ((∏ r : Fin d, rademacherSign (ε r)) * ∏ r : Fin d, rademacherSign (ε (f r))) *
            (a i * ∏ r : Fin d, x (f r) (i r)) from fun i ↦ by
      rw [Fintype.prod_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ ↦ by
        rw [Finset.prod_mul_distrib]; dsimp only [rademacherSign]; ring]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
  simp_rw [hexp]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_prod_rademacherSign_eq, ite_mul, zero_mul, ← Finset.sum_filter]
  rw [(Finset.sum_bij (fun (σ : Equiv.Perm (Fin d)) _ ↦ (σ : Fin d → Fin d))
      (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
      (fun _ _ _ _ h ↦ Equiv.coe_fn_injective h)
      (fun f hf ↦ ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm]
  simp_rw [show ∀ σ : Equiv.Perm (Fin d),
      (∑ i : Fin d → ι, a i * ∏ r : Fin d, x (σ r) (i r)) = decoupledMultilinearChaos a x from
    fun σ ↦ Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl ι)) _ _ fun i ↦ by
      change a i * ∏ r : Fin d, x (σ r) (i r) = a (i ∘ σ.symm) * ∏ r : Fin d, x r (i (σ.symm r))
      rw [hsym i σ.symm]
      exact congrArg _ (by simpa [Equiv.apply_symm_apply] using
        (Equiv.prod_comp σ.symm fun r ↦ x (σ r) (i r)).symm),
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  field_simp [h2ne]

end Polarization

/-! ### 5. Two-Sided $L^p$ Decoupling for Independent Symmetric Random Variables -/

section GeneralDecoupling

private lemma eLpNorm_toReal_eq_rpow_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal = (∫ ω, |f ω| ^ p ∂μ) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [MeasureTheory.eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    MeasureTheory.eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow]
  have hint : Integrable (fun ω ↦ |f ω| ^ p) μ := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
      hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ by positivity) hint.aestronglyMeasurable]
  congr 2; exact lintegral_congr fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

private lemma rpow_integral_le_of_eLpNorm_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {f : Ω₁ → ℝ} {g : Ω₂ → ℝ}
    {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (hf : MemLp f (ENNReal.ofReal p) μ₁)
    (hg : MemLp g (ENNReal.ofReal p) μ₂)
    (hle : eLpNorm f (ENNReal.ofReal p) μ₁ ≤ ENNReal.ofReal c * eLpNorm g (ENNReal.ofReal p) μ₂) :
    (∫ ω, |f ω| ^ p ∂μ₁) ^ (1 / p) ≤ c * (∫ ω, |g ω| ^ p ∂μ₂) ^ (1 / p) := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    eLpNorm_toReal_eq_rpow_integral hp hf, eLpNorm_toReal_eq_rpow_integral hp hg] at h

section GeneralDecouplingTheorems

variable {d : ℕ} {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) (hd : 1 ≤ d)
  {a : (Fin d → ι) → ℝ} (hsym : IsSymmetricArray a) (hdiag : IsZeroDiagonal a)
  {ξ : ι → Ω → ℝ} (h_indep : iIndepFun ξ μ) (h_symm : ∀ j, IdentDistrib (ξ j) (-ξ j) μ μ)
  (h_lp : ∀ j, MemLp (ξ j) (ENNReal.ofReal p) μ)
include hp hd hsym hdiag h_indep h_symm h_lp

/-- **Upper $L^p$ decoupling (`eLpNorm` form)** for mutually independent symmetric RVs. -/
theorem eLpNorm_multilinearChaos_le_decoupled :
    eLpNorm (fun ω ↦ multilinearChaos a (fun j ↦ ξ j ω)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((d : ℝ) ^ d) *
        eLpNorm (fun ω : Fin d → Ω ↦ decoupledMultilinearChaos a (fun r j ↦ ξ j (ω r)))
          (ENNReal.ofReal p) (Measure.pi fun _ : Fin d ↦ μ) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [multilinearChaos_eq_strictMonoChaos_equiv e hsym hdiag ξ,
    decoupledMultilinearChaos_eq_decoupledChaos_equiv e hsym hdiag ξ]
  exact eLpNorm_strictMonoChaos_le_decoupledChaos
    hp hd _ (h_indep.precomp e.symm.injective) (fun m ↦ h_symm (e.symm m)) (fun m ↦ h_lp (e.symm m))

/-- **Lower $L^p$ decoupling (`eLpNorm` form)** for mutually independent symmetric RVs. -/
theorem eLpNorm_decoupledMultilinearChaos_le :
    eLpNorm (fun ω : Fin d → Ω ↦ decoupledMultilinearChaos a (fun r j ↦ ξ j (ω r)))
        (ENNReal.ofReal p) (Measure.pi fun _ : Fin d ↦ μ) ≤
      ENNReal.ofReal ((d : ℝ) ^ d / (Nat.factorial d : ℝ)) *
        eLpNorm (fun ω ↦ multilinearChaos a (fun j ↦ ξ j ω)) (ENNReal.ofReal p) μ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [multilinearChaos_eq_strictMonoChaos_equiv e hsym hdiag ξ,
    decoupledMultilinearChaos_eq_decoupledChaos_equiv e hsym hdiag ξ]
  exact eLpNorm_decoupledChaos_le_strictMonoChaos
    hp hd _ (h_indep.precomp e.symm.injective) (fun m ↦ h_symm (e.symm m)) (fun m ↦ h_lp (e.symm m))

/-- **Upper $L^p$ decoupling (real Bochner integral form)** for independent symmetric RVs. -/
theorem rpow_integral_multilinearChaos_le_decoupled :
    (∫ ω, |multilinearChaos a (fun j ↦ ξ j ω)| ^ p ∂μ) ^ (1 / p) ≤
      (d : ℝ) ^ d *
        (∫ ω : Fin d → Ω, |decoupledMultilinearChaos a (fun r j ↦ ξ j (ω r))| ^ p
          ∂Measure.pi fun _ : Fin d ↦ μ) ^ (1 / p) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  exact rpow_integral_le_of_eLpNorm_le (lt_of_lt_of_le zero_lt_one hp) (by positivity)
    (by rw [multilinearChaos_eq_strictMonoChaos_equiv e hsym hdiag ξ]
        exact memLp_strictMonoChaos _ (h_indep.precomp e.symm.injective)
          fun m ↦ h_lp (e.symm m))
    (by rw [decoupledMultilinearChaos_eq_decoupledChaos_equiv e hsym hdiag ξ]
        exact memLp_decoupledChaos _ fun m ↦ h_lp (e.symm m))
    (eLpNorm_multilinearChaos_le_decoupled hp hd hsym hdiag h_indep h_symm h_lp)

/-- **Lower $L^p$ decoupling (real Bochner integral form)** for independent symmetric RVs. -/
theorem rpow_integral_decoupledMultilinearChaos_le :
    (∫ ω : Fin d → Ω, |decoupledMultilinearChaos a (fun r j ↦ ξ j (ω r))| ^ p
        ∂Measure.pi fun _ : Fin d ↦ μ) ^ (1 / p) ≤
      ((d : ℝ) ^ d / (Nat.factorial d : ℝ)) *
        (∫ ω, |multilinearChaos a (fun j ↦ ξ j ω)| ^ p ∂μ) ^ (1 / p) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  exact rpow_integral_le_of_eLpNorm_le (lt_of_lt_of_le zero_lt_one hp) (by positivity)
    (by rw [decoupledMultilinearChaos_eq_decoupledChaos_equiv e hsym hdiag ξ]
        exact memLp_decoupledChaos _ fun m ↦ h_lp (e.symm m))
    (by rw [multilinearChaos_eq_strictMonoChaos_equiv e hsym hdiag ξ]
        exact memLp_strictMonoChaos _ (h_indep.precomp e.symm.injective)
          fun m ↦ h_lp (e.symm m))
    (eLpNorm_decoupledMultilinearChaos_le hp hd hsym hdiag h_indep h_symm h_lp)

end GeneralDecouplingTheorems

end GeneralDecoupling

/-! ### 6. Gaussian Convex Polarization and Two-Sided $L^p$ Decoupling -/

section GaussianDecoupling

private lemma hasLaw_finset_sum_gaussianReal {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : κ → Ω → ℝ} {v : κ → ℝ≥0}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hlaw : ∀ k, HasLaw (X k) (gaussianReal 0 (v k)) μ) (s : Finset κ) :
    HasLaw (fun ω ↦ ∑ k ∈ s, X k ω) (gaussianReal 0 (∑ k ∈ s, v k)) μ := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨measurable_const.aemeasurable, by simp [gaussianReal_zero_var, Measure.map_const]⟩
  | @insert a s ha ih =>
    have hind : X a ⟂ᵢ[μ] (fun ω ↦ ∑ k ∈ s, X k ω) := by
      have hfin := hindep.indepFun_finset {a} s (Finset.disjoint_singleton_left.mpr ha) hmeas
      have hcomp := hfin.comp
        (measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset κ)))
        (Finset.measurable_sum Finset.univ fun (k : s) _ ↦ measurable_pi_apply k)
      rwa [show ((fun g : ({a} : Finset κ) → ℝ ↦ g ⟨a, Finset.mem_singleton_self a⟩) ∘
            fun ω (i : ({a} : Finset κ)) ↦ X i.1 ω) = X a from rfl,
          show ((fun g : s → ℝ ↦ ∑ k : s, g k) ∘ fun ω (i : s) ↦ X i.1 ω) =
            fun ω ↦ ∑ k ∈ s, X k ω from funext fun ω ↦ Finset.sum_attach s (fun k ↦ X k ω)] at
        hcomp
    refine ⟨(Finset.measurable_sum (insert a s) fun k _ ↦ hmeas k).aemeasurable, ?_⟩
    rw [show (fun ω ↦ ∑ k ∈ insert a s, X k ω) = X a + fun ω ↦ ∑ k ∈ s, X k ω from
      funext fun ω ↦ Finset.sum_insert ha, Finset.sum_insert ha]
    simpa [zero_add] using gaussianReal_add_gaussianReal_of_indepFun hind (hlaw a) ih

private lemma hasLaw_normalized_rademacher_sum_gaussian {d : ℕ} (hd : 1 ≤ d) (ε : Fin d → Bool) :
    HasLaw (fun v : Fin d → ℝ ↦ (Real.sqrt d)⁻¹ * ∑ r : Fin d, rademacherSign (ε r) * v r)
      (gaussianReal 0 1) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  set ν : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  rw [show (fun v : Fin d → ℝ ↦ (Real.sqrt d)⁻¹ * ∑ r : Fin d, rademacherSign (ε r) * v r) =
      fun v ↦ ∑ r : Fin d, ((Real.sqrt d)⁻¹ * rademacherSign (ε r)) * v r from funext fun v ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hmeas : ∀ r : Fin d,
      Measurable (fun v : Fin d → ℝ ↦ ((Real.sqrt d)⁻¹ * rademacherSign (ε r)) * v r) :=
    fun r ↦ measurable_const.mul (measurable_pi_apply r)
  have hindep : iIndepFun
      (fun (r : Fin d) (v : Fin d → ℝ) ↦ ((Real.sqrt d)⁻¹ * rademacherSign (ε r)) * v r) ν :=
    (iIndepFun_pi (μ := fun _ ↦ gaussianReal 0 1) (X := fun _ (x : ℝ) ↦ x)
      fun _ ↦ aemeasurable_id).comp
      (fun r x ↦ ((Real.sqrt d)⁻¹ * rademacherSign (ε r)) * x)
      fun _ ↦ measurable_const.mul measurable_id
  let v₀ : ℝ≥0 := ⟨(d : ℝ)⁻¹, by positivity⟩
  have hlaw_r : ∀ r : Fin d,
      HasLaw (fun v : Fin d → ℝ ↦ ((Real.sqrt d)⁻¹ * rademacherSign (ε r)) * v r)
        (gaussianReal 0 v₀) ν := fun r ↦ ⟨(hmeas r).aemeasurable, by
    have heval := (MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) r).map_eq
    rw [show ν.map (fun v : Fin d → ℝ ↦ ((Real.sqrt d)⁻¹ * rademacherSign (ε r)) * v r) =
        (gaussianReal 0 1).map (fun x : ℝ ↦ ((Real.sqrt d)⁻¹ * rademacherSign (ε r)) * x) from by
      rw [← heval, Measure.map_map (f := fun v : Fin d → ℝ ↦ v r)
        (g := fun x : ℝ ↦ ((Real.sqrt d)⁻¹ * rademacherSign (ε r)) * x)
        (measurable_const.mul measurable_id) (measurable_pi_apply r)]; rfl,
      gaussianReal_map_const_mul]
    refine congrArg₂ gaussianReal (by ring) (NNReal.coe_injective ?_)
    have hsgn : (rademacherSign (ε r)) ^ 2 = 1 := by cases ε r <;> norm_num [rademacherSign]
    push_cast; rw [mul_one, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg d), hsgn, mul_one]; rfl⟩
  have hvar : ∑ _r : Fin d, v₀ = 1 := by
    apply NNReal.coe_injective; rw [NNReal.coe_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, v₀,
      NNReal.coe_one]
    exact mul_inv_cancel₀ (Nat.cast_pos (α := ℝ).mpr hd).ne'
  have hl := hasLaw_finset_sum_gaussianReal hmeas hindep hlaw_r Finset.univ
  rwa [hvar] at hl

private lemma measurePreserving_normalized_rademacher_sum {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 1 ≤ d) (ε : Fin d → Bool) :
    MeasurePreserving
      (fun (g : Fin d → ι → ℝ) (j : ι) ↦
        (Real.sqrt d)⁻¹ * ∑ r : Fin d, rademacherSign (ε r) * g r j)
      (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let L : (Fin d → ℝ) → ℝ := fun v ↦ (Real.sqrt d)⁻¹ * ∑ r : Fin d, rademacherSign (ε r) * v r
  have hL_mp : MeasurePreserving L (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
      (gaussianReal 0 1) :=
    ⟨by dsimp only [L]; fun_prop, (hasLaw_normalized_rademacher_sum_gaussian hd ε).map_eq⟩
  let eSig : ((_ : Fin d) × ι) ≃ ((_ : ι) × Fin d) :=
    ⟨fun p ↦ ⟨p.2, p.1⟩, fun p ↦ ⟨p.2, p.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eSig)
      (Measure.pi fun _ : (_ : Fin d) × ι ↦ gaussianReal 0 1)
      (Measure.pi fun _ : (_ : ι) × Fin d ↦ gaussianReal 0 1) := by
    simpa using MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : (_ : ι) × Fin d ↦ gaussianReal 0 1) eSig
  have hswap : MeasurePreserving (fun (g : Fin d → ι → ℝ) (j : ι) (r : Fin d) ↦ g r j)
      (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)
      (Measure.pi fun _ : ι ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
    rw [show (fun (g : Fin d → ι → ℝ) (j : ι) (r : Fin d) ↦ g r j) =
        ((MeasurableEquiv.piCurry (fun (_ : ι) (_ : Fin d) ↦ ℝ)) ∘
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eSig)) ∘
            (MeasurableEquiv.piCurry (fun (_ : Fin d) (_ : ι) ↦ ℝ)).symm from rfl]
    exact ((TauCeti.measurePreserving_piCurry (X := fun (_ : ι) (_ : Fin d) ↦ ℝ)
        (fun _ _ ↦ gaussianReal 0 1)).comp h2).comp
      (TauCeti.measurePreserving_piCurry (X := fun (_ : Fin d) (_ : ι) ↦ ℝ)
        (fun _ _ ↦ gaussianReal 0 1)).symm
  exact (MeasureTheory.measurePreserving_pi _ _ fun _ ↦ hL_mp).comp hswap

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- **Sharp Gaussian convex lower decoupling**: for `d ≥ 1`, any symmetric array `a`, and any
even convex `Φ : ℝ → ℝ` with `g ↦ Φ ((d^(d/2) / d!) * multilinearChaos a g)` integrable under
`γ_ι`, `∫ Φ(decoupledMultilinearChaos a g) ≤ ∫ Φ((d^(d/2) / d!) * multilinearChaos a g)`. -/
theorem integral_convex_decoupledMultilinearChaos_gaussian_le (hd : 1 ≤ d)
    {a : (Fin d → ι) → ℝ} (hsym : IsSymmetricArray a) {Φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ Φ) (heven : ∀ x, Φ (-x) = Φ x)
    (hint : Integrable
      (fun g : ι → ℝ ↦
        Φ (((d : ℝ) ^ ((d : ℝ) / 2) / (Nat.factorial d : ℝ)) * multilinearChaos a g))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) :
    ∫ g : Fin d → ι → ℝ, Φ (decoupledMultilinearChaos a g)
      ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      ∫ g : ι → ℝ,
        Φ (((d : ℝ) ^ ((d : ℝ) / 2) / (Nat.factorial d : ℝ)) * multilinearChaos a g)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  set γd : Measure (Fin d → ι → ℝ) := Measure.pi fun _ : Fin d ↦ γ
  set c : ℝ := (d : ℝ) ^ ((d : ℝ) / 2) / (Nat.factorial d : ℝ)
  let Z : (Fin d → Bool) → (Fin d → ι → ℝ) → (ι → ℝ) :=
    fun ε g j ↦ (Real.sqrt d)⁻¹ * ∑ r : Fin d, rademacherSign (ε r) * g r j
  have hsqrt_pow : (Real.sqrt d) ^ d = (d : ℝ) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]; ring_nf
  have hsqrt_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  have hpt : ∀ g : Fin d → ι → ℝ, Φ (decoupledMultilinearChaos a g) ≤
      ∑ ε : Fin d → Bool, ((2 : ℝ) ^ d)⁻¹ * Φ (c * multilinearChaos a (Z ε g)) := fun g ↦ by
    have hdec_eq : decoupledMultilinearChaos a g =
        ∑ ε : Fin d → Bool, ((2 : ℝ) ^ d)⁻¹ *
          ((∏ r : Fin d, rademacherSign (ε r)) * (c * multilinearChaos a (Z ε g))) := by
      have h1 : decoupledMultilinearChaos a g = ((Nat.factorial d : ℝ))⁻¹ * (((2 : ℝ) ^ d)⁻¹ *
          ∑ ε : Fin d → Bool, (∏ r : Fin d, rademacherSign (ε r)) *
            multilinearChaos a (fun j ↦ ∑ r : Fin d, rademacherSign (ε r) * g r j)) := by
        dsimp only [rademacherSign]
        rw [← factorial_mul_decoupledMultilinearChaos_eq_polarization hsym g, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_mul]
      rw [h1, ← mul_assoc, mul_comm ((Nat.factorial d : ℝ))⁻¹, mul_assoc, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [show (fun j : ι ↦ ∑ r : Fin d, rademacherSign (ε r) * g r j) = (Real.sqrt d) • Z ε g
            from funext fun j ↦ by
              simp only [Z, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne,
                one_mul], multilinearChaos_scale, hsqrt_pow]
      dsimp only [c]; ring
    rw [hdec_eq]
    refine (hconv.map_sum_le (t := Finset.univ) (w := fun _ : Fin d → Bool ↦ ((2 : ℝ) ^ d)⁻¹)
      (p := fun ε ↦ (∏ r : Fin d, rademacherSign (ε r)) * (c * multilinearChaos a (Z ε g)))
      (fun _ _ ↦ by positivity)
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          exact mul_inv_cancel₀ (by positivity))
      (fun _ _ ↦ Set.mem_univ _)).trans (Finset.sum_le_sum fun ε _ ↦ ?_)
    have hsq : (∏ r : Fin d, rademacherSign (ε r)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun r _ ↦ by cases ε r <;> norm_num [rademacherSign]
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [smul_eq_mul, h, heven]
  have hZ_mp : ∀ ε : Fin d → Bool, MeasurePreserving (Z ε) γd γ :=
    fun ε ↦ measurePreserving_normalized_rademacher_sum hd ε
  have hint_rhs_term : ∀ ε : Fin d → Bool,
      Integrable (fun g : Fin d → ι → ℝ ↦ ((2 : ℝ) ^ d)⁻¹ * Φ (c * multilinearChaos a (Z ε g)))
        γd := fun ε ↦ ((hZ_mp ε).integrable_comp_of_integrable hint).const_mul _
  have hint_rhs := integrable_sum_finset Finset.univ fun ε _ ↦ hint_rhs_term ε
  have hΦ_lb : ∀ x : ℝ, Φ 0 ≤ Φ x := fun x ↦ by
    have h0 := hconv.2 (Set.mem_univ x) (Set.mem_univ (-x))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 by simp [smul_eq_mul], heven] at h0
    linarith [show (1 / 2 : ℝ) • Φ x + (1 / 2 : ℝ) • Φ x = Φ x by simp [smul_eq_mul]; ring]
  have hint_lhs : Integrable (fun g : Fin d → ι → ℝ ↦ Φ (decoupledMultilinearChaos a g)) γd :=
    integrable_of_le_of_le
      ((continuousOn_univ.mp (hconv.continuousOn isOpen_univ)).comp
        (continuous_decoupledMultilinearChaos a)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ hΦ_lb _) (ae_of_all _ hpt) (integrable_const (Φ 0)) hint_rhs
  calc ∫ g : Fin d → ι → ℝ, Φ (decoupledMultilinearChaos a g) ∂γd
      ≤ ∫ g : Fin d → ι → ℝ,
          ∑ ε : Fin d → Bool, ((2 : ℝ) ^ d)⁻¹ * Φ (c * multilinearChaos a (Z ε g)) ∂γd :=
        integral_mono hint_lhs hint_rhs hpt
    _ = ∑ ε : Fin d → Bool,
          ((2 : ℝ) ^ d)⁻¹ * ∫ g : Fin d → ι → ℝ, Φ (c * multilinearChaos a (Z ε g)) ∂γd := by
        rw [integral_sum_finset Finset.univ fun ε _ ↦ hint_rhs_term ε]
        exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    _ = ∑ _ε : Fin d → Bool, ((2 : ℝ) ^ d)⁻¹ * ∫ g : ι → ℝ, Φ (c * multilinearChaos a g) ∂γ :=
        Finset.sum_congr rfl fun ε _ ↦ congrArg _ <| by
          have h := integral_map (hZ_mp ε).measurable.aemeasurable
            (f := fun g : ι → ℝ ↦ Φ (c * multilinearChaos a g))
            (by rw [(hZ_mp ε).map_eq]; exact hint.aestronglyMeasurable)
          rw [(hZ_mp ε).map_eq] at h; exact h.symm
    _ = ∫ g : ι → ℝ, Φ (c * multilinearChaos a g) ∂γ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
        rw [mul_inv_cancel₀ (by positivity), one_mul]

/-- **Sharp Gaussian $L^p$ lower decoupling** for any symmetric array `a` (`d ≥ 1`, `p ≥ 1`). -/
theorem rpow_integral_decoupledMultilinearChaos_gaussian_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    {a : (Fin d → ι) → ℝ} (hsym : IsSymmetricArray a) :
    (∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a g| ^ p
        ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) ≤
      ((d : ℝ) ^ ((d : ℝ) / 2) / (Nat.factorial d : ℝ)) *
        (∫ g : ι → ℝ, |multilinearChaos a g| ^ p
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) := by
  set c : ℝ := (d : ℝ) ^ ((d : ℝ) / 2) / (Nat.factorial d : ℝ)
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hc : 0 ≤ c := by positivity
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x| ^ p) :=
    ⟨convex_univ, fun x _ y _ a' b' ha' hb' hab ↦
      calc |a' • x + b' • y| ^ p = |a' * x + b' * y| ^ p := by simp [smul_eq_mul]
        _ ≤ (a' * |x| + b' * |y|) ^ p := Real.rpow_le_rpow (abs_nonneg _)
          ((abs_add_le _ _).trans_eq (by
            rw [abs_mul, abs_mul, abs_of_nonneg ha', abs_of_nonneg hb'])) hp0.le
        _ ≤ a' • |x| ^ p + b' • |y| ^ p := by
          simpa [smul_eq_mul] using (convexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) ha' hb' hab⟩
  have hint_abs : Integrable (fun g : ι → ℝ ↦ |multilinearChaos a g| ^ p)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      (memLp_multilinearChaos_gaussian a (p := ENNReal.ofReal p)
        ENNReal.ofReal_ne_top).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top
  have hscale_fun : (fun g : ι → ℝ ↦ |c * multilinearChaos a g| ^ p) =
      fun g ↦ c ^ p * |multilinearChaos a g| ^ p := funext fun g ↦ by
    rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
  have hle := integral_convex_decoupledMultilinearChaos_gaussian_le hd hsym hconv
    (fun x ↦ by rw [abs_neg]) (by rw [hscale_fun]; exact hint_abs.const_mul (c ^ p))
  rw [hscale_fun, integral_const_mul] at hle
  have hrpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hle
    (by positivity : (0 : ℝ) ≤ 1 / p)
  rwa [Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ by positivity),
    ← Real.rpow_mul hc, mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow

/-- **Gaussian $L^p$ upper decoupling** for symmetric zero-diagonal `a` (`d ≥ 1`, `p ≥ 1`). -/
theorem rpow_integral_multilinearChaos_gaussian_le_decoupled (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    {a : (Fin d → ι) → ℝ} (hsym : IsSymmetricArray a) (hdiag : IsZeroDiagonal a) :
    (∫ g : ι → ℝ, |multilinearChaos a g| ^ p
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) ≤
      (d : ℝ) ^ d *
        (∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a g| ^ p
          ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hsymm : ∀ j : ι, IdentDistrib (fun g : ι → ℝ ↦ g j) (-fun g : ι → ℝ ↦ g j) γ γ := fun j ↦ by
    have hmap1 := (MeasureTheory.measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) j).map_eq
    refine ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply j).neg.aemeasurable, ?_⟩
    rw [hmap1, show γ.map (-fun g : ι → ℝ ↦ g j) = (gaussianReal 0 1).map (fun x : ℝ ↦ -x) from by
      rw [← hmap1, Measure.map_map (f := fun g : ι → ℝ ↦ g j) (g := fun x : ℝ ↦ -x)
        measurable_neg (measurable_pi_apply j)]; rfl]
    simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))).symm
  exact rpow_integral_multilinearChaos_le_decoupled hp hd hsym hdiag
    (iIndepFun_pi (μ := fun _ : ι ↦ gaussianReal 0 1) (X := fun _ (x : ℝ) ↦ x)
      fun _ ↦ aemeasurable_id)
    hsymm (fun j ↦ memLp_eval_pi_gaussianReal j ENNReal.ofReal_ne_top)

/-- **Two-sided Gaussian $L^p$ decoupling** for symmetric zero-diagonal `a` (`d ≥ 1`, `p ≥ 1`). -/
theorem rpow_integral_multilinearChaos_gaussian_two_sided_decoupling (hd : 1 ≤ d) {p : ℝ}
    (hp : 1 ≤ p) {a : (Fin d → ι) → ℝ} (hsym : IsSymmetricArray a) (hdiag : IsZeroDiagonal a) :
    ((Nat.factorial d : ℝ) / (d : ℝ) ^ ((d : ℝ) / 2)) *
        (∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a g| ^ p
          ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) ≤
      (∫ g : ι → ℝ, |multilinearChaos a g| ^ p
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) ∧
    (∫ g : ι → ℝ, |multilinearChaos a g| ^ p
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) ≤
      (d : ℝ) ^ d *
        (∫ g : Fin d → ι → ℝ, |decoupledMultilinearChaos a g| ^ p
          ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)) ^ (1 / p) := by
  refine ⟨?_, rpow_integral_multilinearChaos_gaussian_le_decoupled hd hp hsym hdiag⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmul := mul_le_mul_of_nonneg_left
    (rpow_integral_decoupledMultilinearChaos_gaussian_le hd hp hsym)
    (by positivity : 0 ≤ (Nat.factorial d : ℝ) / (d : ℝ) ^ ((d : ℝ) / 2))
  have h1 : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have h2 : (d : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  rwa [← mul_assoc, show ((Nat.factorial d : ℝ) / (d : ℝ) ^ ((d : ℝ) / 2)) *
      ((d : ℝ) ^ ((d : ℝ) / 2) / (Nat.factorial d : ℝ)) = 1 by field_simp [h1, h2],
    one_mul] at hmul

/-- **Two-sided Gaussian $L^p$ decoupling on arbitrary probability spaces** via `HasLaw`. -/
theorem HasLaw.rpow_integral_multilinearChaos_gaussian_two_sided_decoupling
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {g : Ω → ι → ℝ} {g_dec : Ω' → Fin d → ι → ℝ}
    (hg : HasLaw g (Measure.pi fun _ : ι ↦ gaussianReal 0 1) μ)
    (hg_dec : HasLaw g_dec
      (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) μ')
    {p : ℝ} (hp : 1 ≤ p) (hd : 1 ≤ d) {a : (Fin d → ι) → ℝ}
    (hsym : IsSymmetricArray a) (hdiag : IsZeroDiagonal a) :
    ((Nat.factorial d : ℝ) / (d : ℝ) ^ ((d : ℝ) / 2)) *
        (∫ ω, |decoupledMultilinearChaos a (g_dec ω)| ^ p ∂μ') ^ (1 / p) ≤
      (∫ ω, |multilinearChaos a (g ω)| ^ p ∂μ) ^ (1 / p) ∧
    (∫ ω, |multilinearChaos a (g ω)| ^ p ∂μ) ^ (1 / p) ≤
      (d : ℝ) ^ d *
        (∫ ω, |decoupledMultilinearChaos a (g_dec ω)| ^ p ∂μ') ^ (1 / p) := by
  rw [show ∫ ω, |multilinearChaos a (g ω)| ^ p ∂μ =
      ∫ x : ι → ℝ, |multilinearChaos a x| ^ p ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) from by
      rw [← hg.map_eq, integral_map hg.aemeasurable]
      exact ((continuous_abs.comp (continuous_multilinearChaos a)).measurable.pow_const
        p).aestronglyMeasurable,
    show ∫ ω, |decoupledMultilinearChaos a (g_dec ω)| ^ p ∂μ' =
      ∫ x : Fin d → ι → ℝ, |decoupledMultilinearChaos a x| ^ p
        ∂(Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) from by
      rw [← hg_dec.map_eq, integral_map hg_dec.aemeasurable]
      exact ((continuous_abs.comp (continuous_decoupledMultilinearChaos a)).measurable.pow_const
        p).aestronglyMeasurable]
  exact PaperLib.ProbabilityTheory.rpow_integral_multilinearChaos_gaussian_two_sided_decoupling
    hd hp hsym hdiag

end GaussianDecoupling

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma sum_fin2_fun_eq (f : (Fin 2 → Fin 2) → ℝ) :
    (∑ i : Fin 2 → Fin 2, f i) = f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  rw [Fintype.sum_equiv (piFinTwoEquiv fun _ ↦ Fin 2) _
    (fun p : Fin 2 × Fin 2 ↦ f ![p.1, p.2]) (fun i ↦ by congr 1; ext r; fin_cases r <;> rfl)]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma eq_of_not_injective_fin2 {i : Fin 2 → Fin 2} (hi : ¬ Function.Injective i) :
    i 0 = i 1 := by
  by_contra hne; exact hi fun r s hrs ↦ by fin_cases r <;> fin_cases s <;> simp_all

-- (a) Non-degenerate `d = 2, ι = Fin 2` symmetric zero-diagonal Gaussian chaos (`a 01 = a 10 = 1`)
-- has exact `L^2` norm `2` and decoupled `L^2` norm `√2`.
example :
    ∃ a : (Fin 2 → Fin 2) → ℝ, IsSymmetricArray a ∧ IsZeroDiagonal a ∧
      (∫ g : Fin 2 → ℝ, |multilinearChaos a g| ^ (2 : ℝ)
        ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) ^ (1 / (2 : ℝ)) = 2 ∧
      (∫ g : Fin 2 → Fin 2 → ℝ, |decoupledMultilinearChaos a g| ^ (2 : ℝ)
        ∂(Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) ^
          (1 / (2 : ℝ)) = Real.sqrt 2 := by
  let a : (Fin 2 → Fin 2) → ℝ := fun i ↦ if i 0 ≠ i 1 then 1 else 0
  have hsym : IsSymmetricArray a := fun i σ ↦ by
    have h01 : σ 0 ≠ σ 1 := fun h ↦ by have := σ.injective h; norm_num at this
    have hne : (i (σ 0) ≠ i (σ 1)) ↔ (i 0 ≠ i 1) := by
      generalize h0 : σ 0 = u; generalize h1 : σ 1 = v; rw [h0, h1] at h01
      fin_cases u <;> fin_cases v <;> simp_all [ne_comm]
    simp only [a, Function.comp_apply, hne]
  have hdiag : IsZeroDiagonal a := fun i hi ↦ by simp [a, eq_of_not_injective_fin2 hi]
  have hsum : ∑ i : Fin 2 → Fin 2, (a i) ^ 2 = 2 := by rw [sum_fin2_fun_eq]; norm_num [a]
  refine ⟨a, hsym, hdiag, ?_, by
    simp_rw [Real.rpow_two, sq_abs, integral_sq_decoupledMultilinearChaos_gaussian a, hsum,
      ← Real.sqrt_eq_rpow]⟩
  simp_rw [Real.rpow_two, sq_abs, integral_sq_multilinearChaos_gaussian hsym hdiag, hsum]
  rw [← Real.sqrt_eq_rpow]; norm_num [Nat.factorial]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

-- (b) Sharpness of zero-diagonal: `d = 2, ι = Fin 1, a 00 = 1` has mean `1` and 2nd moment `3 ≠ 2`.
example :
    let a : (Fin 2 → Fin 1) → ℝ := fun _ ↦ 1
    IsSymmetricArray a ∧ ¬ IsZeroDiagonal a ∧
      (∫ g : Fin 1 → ℝ, multilinearChaos a g ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) = 1 ∧
      (∫ g : Fin 1 → ℝ, (multilinearChaos a g) ^ 2
        ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) = 3 ∧
      (Nat.factorial 2 : ℝ) * ∑ i : Fin 2 → Fin 1, (a i) ^ 2 = 2 := by
  dsimp only
  have hval : ∀ g : Fin 1 → ℝ, multilinearChaos (fun _ : Fin 2 → Fin 1 ↦ (1 : ℝ)) g = (g 0) ^ 2 :=
    fun g ↦ by simp [multilinearChaos_apply, Fin.prod_univ_two, sq]
  refine ⟨fun _ _ ↦ rfl, fun h ↦ by
      have := h (fun _ ↦ 0) fun hinj ↦ by have : (0 : Fin 2) = 1 := hinj rfl; norm_num at this
      norm_num at this,
    by simp_rw [hval]; exact integral_sq_eval_pi_gaussianReal (0 : Fin 1),
    by simp_rw [hval]
       rw [integral_eval_pi_gaussianReal_comp (0 : Fin 1) (f := fun x : ℝ ↦ (x ^ 2) ^ 2)
         ((measurable_id.pow_const 2).pow_const 2)]
       simpa [sub_zero, show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using
         TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1,
    by simp [Nat.factorial]⟩

-- (c) Sharpness of symmetry: `d = 2, ι = Fin 2, a 01 = 1, a 10 = -1` has `S_2 = 0` identically
-- while its decoupled `L^2` norm is `√2`.
example :
    ∃ a : (Fin 2 → Fin 2) → ℝ, IsZeroDiagonal a ∧ ¬ IsSymmetricArray a ∧
      (∀ g : Fin 2 → ℝ, multilinearChaos a g = 0) ∧
      (∫ g : Fin 2 → Fin 2 → ℝ, |decoupledMultilinearChaos a g| ^ (2 : ℝ)
        ∂(Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) ^
          (1 / (2 : ℝ)) = Real.sqrt 2 := by
  let a : (Fin 2 → Fin 2) → ℝ := fun i ↦ if i 0 < i 1 then 1 else if i 1 < i 0 then -1 else 0
  have hsum : ∑ i : Fin 2 → Fin 2, (a i) ^ 2 = 2 := by rw [sum_fin2_fun_eq]; norm_num [a]
  refine ⟨a, fun i hi ↦ by simp [a, eq_of_not_injective_fin2 hi],
    fun h ↦ by have := h id (Equiv.swap 0 1); norm_num [a, Function.comp_apply] at this,
    fun g ↦ by
      simp only [multilinearChaos_apply, Fin.prod_univ_two, sum_fin2_fun_eq]; norm_num [a]; ring,
    by simp_rw [Real.rpow_two, sq_abs, integral_sq_decoupledMultilinearChaos_gaussian a, hsum,
      ← Real.sqrt_eq_rpow]⟩

end Witnesses

end PaperLib.ProbabilityTheory
