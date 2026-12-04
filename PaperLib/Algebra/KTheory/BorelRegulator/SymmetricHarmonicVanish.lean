/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import PaperLib.Algebra.KTheory.BorelRegulator.MatsushimaEigenvalueBound

import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric-Space Harmonic Vanishing and Surjectivity of Borel's Map $j_N$

Archimedean-product Matsushima–Bochner positivity, harmonic parallelism, and surjectivity of
Borel's invariant-form map $j_N : I^q \to H^q$ below the Matsushima–Borel threshold, proved under
standard Lean axioms.

## Main definitions

* `RealPlace`, `ComplexPlace`, `ArchProductCovTensor`: real and complex infinite places and
  archimedean-product covariant form tensors over a number field $F_0$.
* `archProductNormSq`, `archProductMatsushimaForm`: total squared norm and product
  Matsushima–Bochner quadratic form.

## Main results

* `archProductMatsushimaForm_ge`, `archProductMatsushimaForm_ge_of_numberField`,
  `archProductMatsushimaForm_ge_of_totallyComplex`: uniform archimedean-product positivity of the
  Matsushima–Bochner quadratic form for $\mathrm{SL}_N(F_0 \otimes_{\mathbb{Q}} \mathbb{R})$.
* `parallel_ae_of_harmonic_real`, `parallel_of_harmonic_of_continuous_real`,
  `parallel_ae_of_harmonic_complex`, `parallel_ae_of_harmonic_numberField`: integrated
  Bochner–Weitzenböck parallelism ($\nabla \omega = 0$) for harmonic $q$-forms below threshold.
* `surjective_borelInvariantMap_of_hodge`, `bijective_borelInvariantMap_of_hodgeIso`: surjectivity
  and bijectivity of Borel's invariant-form map $j_N : I^q \to H^q$ for $4 q < N$.
* `ground_matsushima_positivity_5_8_12`: non-vacuous verification for $N \in \{5, 8, 12\}$.
* `exists_nonzero_realMatsushimaForm_eq_zero_two_one`,
  `exists_nonzero_complexMatsushimaForm_eq_zero_two_one`: exact sharpness at $N = 2, q = 1$.

## References

* Y. Matsushima, *On Betti numbers of compact, locally symmetric Riemannian manifolds*,
  Osaka Math. J. **14** (1962), 1–20.
* H. Garland, *A finiteness theorem for $K_2$ of a number field*,
  Ann. of Math. (2) **94** (1971), 534–548.
* A. Borel, *Stable real cohomology of arithmetic groups*,
  Ann. Sci. Éc. Norm. Supér. (4) **7** (1974), 235–272, §7 and Table 1.
-/

public noncomputable section

open Matrix MeasureTheory NumberField
open PaperLib.Algebra.KTheory.BorelRegulator.CartanCurvatureSpectrum
open PaperLib.Algebra.KTheory.BorelRegulator.MatsushimaEigenvalueBound
open scoped BigOperators ComplexConjugate Matrix

namespace PaperLib.Algebra.KTheory.BorelRegulator.SymmetricHarmonicVanish

universe u v w

/-! ### 1. Archimedean Products Over Number Fields -/

/-- Real infinite places of `F₀` (`\label{def:br-sshv-archprod}`). -/
@[expose] def RealPlace (F₀ : Type*) [Field F₀] : Type _ :=
  { w : InfinitePlace F₀ // w.IsReal }

/-- Complex infinite places of `F₀` (`\label{def:br-sshv-archprod}`). -/
@[expose] def ComplexPlace (F₀ : Type*) [Field F₀] : Type _ :=
  { w : InfinitePlace F₀ // w.IsComplex }

instance instFintypeRealPlace (F₀ : Type*) [Field F₀] [NumberField F₀] :
    Fintype (RealPlace F₀) := by
  classical
  exact Subtype.fintype (fun w : InfinitePlace F₀ ↦ w.IsReal)

instance instFintypeComplexPlace (F₀ : Type*) [Field F₀] [NumberField F₀] :
    Fintype (ComplexPlace F₀) := by
  classical
  exact Subtype.fintype (fun w : InfinitePlace F₀ ↦ w.IsComplex)

/-- Product covariant form tensor across real places `ιR` and complex places `ιC`
(`\label{def:br-sshv-archprod}`). -/
@[ext]
structure ArchProductCovTensor (ιR ιC : Type*) (N q : ℕ) where
  /-- Component at each real place `v : ιR` and local degree `d ≤ q`. -/
  realPart : ιR → (d : Fin (q + 1)) →
    (RealCartanTangent N →ₗ[ℝ] AlternatingMap ℝ (RealCartanTangent N) ℝ (Fin d.val))
  /-- Component at each complex place `w : ιC` and local degree `d ≤ q`. -/
  complexPart : ιC → (d : Fin (q + 1)) →
    (ComplexCartanTangent N →ₗ[ℝ] AlternatingMap ℝ (ComplexCartanTangent N) ℝ (Fin d.val))

instance instZeroArchProductCovTensor {ιR ιC : Type*} {N q : ℕ} :
    Zero (ArchProductCovTensor ιR ιC N q) :=
  ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ 0⟩⟩

/-- Total squared norm of an archimedean product covariant tensor
(`\label{def:br-sshv-archprod}`). -/
@[expose] def archProductNormSq {ιR ιC : Type*} [Fintype ιR] [Fintype ιC] {N q : ℕ}
    (ξ : ArchProductCovTensor ιR ιC N q) : ℝ :=
  (∑ v : ιR, ∑ d : Fin (q + 1),
    covFormNormSq (RealCartanTangent N) d.val (ξ.realPart v d)) +
  (∑ w : ιC, ∑ d : Fin (q + 1),
    covFormNormSq (ComplexCartanTangent N) d.val (ξ.complexPart w d))

/-- Product Matsushima–Bochner quadratic form (`\label{def:br-sshv-archprod}`). -/
@[expose] def archProductMatsushimaForm {ιR ιC : Type*} [Fintype ιR] [Fintype ιC] {N q : ℕ}
    (ξ : ArchProductCovTensor ιR ιC N q) : ℝ :=
  (∑ v : ιR, ∑ d : Fin (q + 1), realMatsushimaForm N d.val (ξ.realPart v d)) +
  (∑ w : ιC, ∑ d : Fin (q + 1), complexMatsushimaForm N d.val (ξ.complexPart w d))

/-- The total squared norm of an archimedean product covariant tensor is nonnegative. -/
theorem archProductNormSq_nonneg {ιR ιC : Type*} [Fintype ιR] [Fintype ιC] {N q : ℕ}
    (ξ : ArchProductCovTensor ιR ιC N q) : 0 ≤ archProductNormSq ξ :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ covFormNormSq_nonneg _ _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ covFormNormSq_nonneg _ _)

/-- An archimedean product covariant tensor has zero squared norm iff it is zero. -/
theorem archProductNormSq_eq_zero_iff {ιR ιC : Type*} [Fintype ιR] [Fintype ιC] {N q : ℕ}
    (ξ : ArchProductCovTensor ιR ιC N q) : archProductNormSq ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h0
    have hnnR : 0 ≤ ∑ v : ιR, ∑ d : Fin (q + 1),
        covFormNormSq (RealCartanTangent N) d.val (ξ.realPart v d) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ covFormNormSq_nonneg _ _
    have hnnC : 0 ≤ ∑ w : ιC, ∑ d : Fin (q + 1),
        covFormNormSq (ComplexCartanTangent N) d.val (ξ.complexPart w d) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ covFormNormSq_nonneg _ _
    obtain ⟨hR0, hC0⟩ := (add_eq_zero_iff_of_nonneg hnnR hnnC).mp h0
    refine ArchProductCovTensor.ext (funext fun v ↦ funext fun d ↦ ?_)
      (funext fun v ↦ funext fun d ↦ ?_)
    · exact (covFormNormSq_eq_zero_iff _ _).mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        covFormNormSq_nonneg _ _).mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ covFormNormSq_nonneg _ _).mp hR0 v (Finset.mem_univ v))
        d (Finset.mem_univ d))
    · exact (covFormNormSq_eq_zero_iff _ _).mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        covFormNormSq_nonneg _ _).mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ covFormNormSq_nonneg _ _).mp hC0 v (Finset.mem_univ v))
        d (Finset.mem_univ d))
  · rintro rfl
    have hR : ∀ v d, (0 : ArchProductCovTensor ιR ιC N q).realPart v d = 0 := fun _ _ ↦ rfl
    have hC : ∀ w d, (0 : ArchProductCovTensor ιR ιC N q).complexPart w d = 0 := fun _ _ ↦ rfl
    simp [archProductNormSq, hR, hC]

/-- **Archimedean Product Eigenvalue Lower Bound** (`\label{thm:br-sshv-archprod}`). -/
theorem archProductMatsushimaForm_ge {ιR ιC : Type*} [Fintype ιR] [Fintype ιC]
    {N q : ℕ} (hN : 2 ≤ N) (ξ : ArchProductCovTensor ιR ιC N q) :
    archProductMatsushimaForm ξ ≥
      (((N : ℝ) + 2 - 4 * (q : ℝ)) / 2) * archProductNormSq ξ := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hR : ∑ v : ιR, ∑ d : Fin (q + 1), realMatsushimaForm N d.val (ξ.realPart v d) ≥
      (((N : ℝ) + 2 - 4 * (q : ℝ)) / 2) * ∑ v : ιR, ∑ d : Fin (q + 1),
        covFormNormSq (RealCartanTangent N) d.val (ξ.realPart v d) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d _ ↦ ?_
    have hd : (d.val : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_lt_succ d.isLt
    have h2 : (((N : ℝ) + 2 - 4 * (q : ℝ)) / 2) *
        covFormNormSq (RealCartanTangent N) d.val (ξ.realPart v d) ≤
        (((N : ℝ) + 2 - 4 * (d.val : ℝ)) / 2) *
        covFormNormSq (RealCartanTangent N) d.val (ξ.realPart v d) :=
      mul_le_mul_of_nonneg_right (by linarith) (covFormNormSq_nonneg _ _)
    linarith [realMatsushimaForm_ge N d.val (ξ.realPart v d)]
  have hC : ∑ w : ιC, ∑ d : Fin (q + 1), complexMatsushimaForm N d.val (ξ.complexPart w d) ≥
      (((N : ℝ) + 2 - 4 * (q : ℝ)) / 2) * ∑ w : ιC, ∑ d : Fin (q + 1),
        covFormNormSq (ComplexCartanTangent N) d.val (ξ.complexPart w d) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d _ ↦ ?_
    have hd : (d.val : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_lt_succ d.isLt
    have h2 : (((N : ℝ) + 2 - 4 * (q : ℝ)) / 2) *
        covFormNormSq (ComplexCartanTangent N) d.val (ξ.complexPart w d) ≤
        ((N : ℝ) - 2 * (d.val : ℝ)) *
        covFormNormSq (ComplexCartanTangent N) d.val (ξ.complexPart w d) :=
      mul_le_mul_of_nonneg_right (by linarith) (covFormNormSq_nonneg _ _)
    linarith [complexMatsushimaForm_ge N d.val (ξ.complexPart w d)]
  unfold archProductMatsushimaForm archProductNormSq; linarith

/-- **Number-Field Archimedean Product Lower Bound** (`\label{thm:br-sshv-archprod}`). -/
theorem archProductMatsushimaForm_ge_of_numberField (F₀ : Type*) [Field F₀] [NumberField F₀]
    {N q : ℕ} (hN : 2 ≤ N)
    (ξ : ArchProductCovTensor (RealPlace F₀) (ComplexPlace F₀) N q) :
    archProductMatsushimaForm ξ ≥
      (((N : ℝ) + 2 - 4 * (q : ℝ)) / 2) * archProductNormSq ξ :=
  archProductMatsushimaForm_ge hN ξ

/-- **Totally Complex Stronger Threshold** $Q_q \ge (N - 2q)\|\xi\|^2$
(`\label{thm:br-sshv-archprod}`). -/
theorem archProductMatsushimaForm_ge_of_totallyComplex {ιR ιC : Type*} [Fintype ιR] [Fintype ιC]
    [IsEmpty ιR] {N q : ℕ} (ξ : ArchProductCovTensor ιR ιC N q) :
    archProductMatsushimaForm ξ ≥ ((N : ℝ) - 2 * (q : ℝ)) * archProductNormSq ξ := by
  unfold archProductMatsushimaForm archProductNormSq
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
  have hd : (d.val : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_lt_succ d.isLt
  have h2 : ((N : ℝ) - 2 * (q : ℝ)) *
      covFormNormSq (ComplexCartanTangent N) d.val (ξ.complexPart w d) ≤
      ((N : ℝ) - 2 * (d.val : ℝ)) *
      covFormNormSq (ComplexCartanTangent N) d.val (ξ.complexPart w d) :=
    mul_le_mul_of_nonneg_right (by linarith) (covFormNormSq_nonneg _ _)
  linarith [complexMatsushimaForm_ge N d.val (ξ.complexPart w d)]

/-! ### 2. Bochner–Weitzenböck Parallelism and Surjectivity of Borel's Map $j_N$ -/

/-- **Real Bochner–Weitzenböck Parallelism ($\mu$-a.e.)** for $4 q < N + 2$
(`\label{thm:br-sshv-bochner}`). -/
theorem parallel_ae_of_harmonic_real {M : Type u} [MeasurableSpace M] {μ : Measure M}
    {N q : ℕ} (hq : 4 * q < N + 2)
    (grad : M →
      (RealCartanTangent N →ₗ[ℝ] AlternatingMap ℝ (RealCartanTangent N) ℝ (Fin q)))
    (lapEnergy : ℝ) (hharm : lapEnergy = 0)
    (hint : Integrable (fun x ↦ realMatsushimaForm N q (grad x)) μ)
    (hBW : ∫ x, realMatsushimaForm N q (grad x) ∂μ ≤ (((N : ℝ) + 2) / 2) * lapEnergy) :
    ∀ᵐ x ∂μ, grad x = 0 := by
  have hc : (0 : ℝ) < ((N : ℝ) + 2 - 4 * (q : ℝ)) / 2 := by
    have : (4 * q : ℝ) < (N : ℝ) + 2 := by exact_mod_cast hq
    linarith
  have hnn : 0 ≤ᵐ[μ] fun x ↦ realMatsushimaForm N q (grad x) :=
    Filter.Eventually.of_forall fun x ↦
      le_trans (mul_nonneg hc.le (covFormNormSq_nonneg q _)) (realMatsushimaForm_ge N q _)
  have hint0 : ∫ x, realMatsushimaForm N q (grad x) ∂μ = 0 :=
    le_antisymm (by rw [hharm, mul_zero] at hBW; exact hBW) (integral_nonneg_of_ae hnn)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hint0
  filter_upwards [hae0] with x hx
  by_contra hne
  exact (realMatsushimaForm_pos_of_four_mul_lt_add_two hq hne).ne' hx

/-- **Pointwise Real Parallelism** for continuous covariant derivatives
(`\label{thm:br-sshv-bochner}`). -/
theorem parallel_of_harmonic_of_continuous_real {M : Type u} [TopologicalSpace M]
    [MeasurableSpace M] {μ : Measure M} [μ.IsOpenPosMeasure] {N q : ℕ} (hq : 4 * q < N + 2)
    (grad : M →
      (RealCartanTangent N →ₗ[ℝ] AlternatingMap ℝ (RealCartanTangent N) ℝ (Fin q)))
    (hcont : Continuous (fun x ↦ covFormNormSq (RealCartanTangent N) q (grad x)))
    (lapEnergy : ℝ) (hharm : lapEnergy = 0)
    (hint : Integrable (fun x ↦ realMatsushimaForm N q (grad x)) μ)
    (hBW : ∫ x, realMatsushimaForm N q (grad x) ∂μ ≤ (((N : ℝ) + 2) / 2) * lapEnergy) :
    ∀ x : M, grad x = 0 := by
  have hae := parallel_ae_of_harmonic_real hq grad lapEnergy hharm hint hBW
  intro x; by_contra hne
  have hpos : 0 < covFormNormSq (RealCartanTangent N) q (grad x) :=
    lt_of_le_of_ne (covFormNormSq_nonneg q _)
      (Ne.symm (mt (covFormNormSq_eq_zero_iff q _).mp hne))
  have hUpos := (isOpen_lt continuous_const hcont).measure_pos μ ⟨x, hpos⟩
  have hsub : { y | 0 < covFormNormSq (RealCartanTangent N) q (grad y) } ⊆ { y | grad y ≠ 0 } :=
    fun y hy h0 ↦ (ne_of_gt hy) ((covFormNormSq_eq_zero_iff q _).mpr h0)
  exact hUpos.ne' (measure_mono_null hsub (ae_iff.mp hae))

/-- **Complex Bochner–Weitzenböck Parallelism ($\mu$-a.e.)** for $2 q < N$
(`\label{thm:br-sshv-bochner}`). -/
theorem parallel_ae_of_harmonic_complex {M : Type u} [MeasurableSpace M] {μ : Measure M}
    {N q : ℕ} (hq : 2 * q < N)
    (grad : M →
      (ComplexCartanTangent N →ₗ[ℝ] AlternatingMap ℝ (ComplexCartanTangent N) ℝ (Fin q)))
    (lapEnergy : ℝ) (hharm : lapEnergy = 0)
    (hint : Integrable (fun x ↦ complexMatsushimaForm N q (grad x)) μ)
    (hBW : ∫ x, complexMatsushimaForm N q (grad x) ∂μ ≤ (N : ℝ) * lapEnergy) :
    ∀ᵐ x ∂μ, grad x = 0 := by
  have hc : (0 : ℝ) < (N : ℝ) - 2 * (q : ℝ) := by
    have : (2 * q : ℝ) < (N : ℝ) := by exact_mod_cast hq
    linarith
  have hnn : 0 ≤ᵐ[μ] fun x ↦ complexMatsushimaForm N q (grad x) :=
    Filter.Eventually.of_forall fun x ↦
      le_trans (mul_nonneg hc.le (covFormNormSq_nonneg q _)) (complexMatsushimaForm_ge N q _)
  have hint0 : ∫ x, complexMatsushimaForm N q (grad x) ∂μ = 0 :=
    le_antisymm (by rw [hharm, mul_zero] at hBW; exact hBW) (integral_nonneg_of_ae hnn)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hint0
  filter_upwards [hae0] with x hx
  by_contra hne
  exact (complexMatsushimaForm_pos_of_two_mul_lt hq hne).ne' hx

/-- **Number-Field Bochner–Weitzenböck Parallelism ($\mu$-a.e.)**
(`\label{thm:br-sshv-bochner}`). -/
theorem parallel_ae_of_harmonic_numberField (F₀ : Type*) [Field F₀] [NumberField F₀]
    {M : Type u} [MeasurableSpace M] {μ : Measure M}
    {N q : ℕ} (hN : 2 ≤ N) (hq : 4 * q < N + 2)
    (grad : M → ArchProductCovTensor (RealPlace F₀) (ComplexPlace F₀) N q)
    (lapEnergy : ℝ) (hharm : lapEnergy = 0)
    (hint : Integrable (fun x ↦ archProductMatsushimaForm (grad x)) μ)
    (hBW : ∫ x, archProductMatsushimaForm (grad x) ∂μ ≤ lapEnergy) :
    ∀ᵐ x ∂μ, grad x = 0 := by
  have hc : (0 : ℝ) < ((N : ℝ) + 2 - 4 * (q : ℝ)) / 2 := by
    have : (4 * q : ℝ) < (N : ℝ) + 2 := by exact_mod_cast hq
    linarith
  have hnn : 0 ≤ᵐ[μ] fun x ↦ archProductMatsushimaForm (grad x) :=
    Filter.Eventually.of_forall fun x ↦ le_trans (mul_nonneg hc.le (archProductNormSq_nonneg _))
      (archProductMatsushimaForm_ge_of_numberField F₀ hN _)
  have hint0 : ∫ x, archProductMatsushimaForm (grad x) ∂μ = 0 :=
    le_antisymm (by linarith [hharm]) (integral_nonneg_of_ae hnn)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hint0
  filter_upwards [hae0] with x hx
  have hle : (((N : ℝ) + 2 - 4 * (q : ℝ)) / 2) * archProductNormSq (grad x) ≤ 0 := by
    have := archProductMatsushimaForm_ge_of_numberField F₀ hN (grad x)
    linarith [show archProductMatsushimaForm (grad x) = 0 from hx]
  exact (archProductNormSq_eq_zero_iff _).mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle hc) (archProductNormSq_nonneg _))

/-- **Surjectivity of Borel's Invariant-Form Map** $j_N : I^q \twoheadrightarrow H^q$ for
$4 q < N$ (`\label{thm:br-sshv-borel-surj}`). -/
theorem surjective_borelInvariantMap_of_hodge (F₀ : Type*) [Field F₀] [NumberField F₀]
    {M : Type u} [TopologicalSpace M] [MeasurableSpace M] {μ : Measure M} [μ.IsOpenPosMeasure]
    {Ω : Type v} {H : Type w} {N q : ℕ} (hN : 2 ≤ N) (hq : 4 * q < N)
    (grad : Ω → M → ArchProductCovTensor (RealPlace F₀) (ComplexPlace F₀) N q)
    (lapEnergy : Ω → ℝ) (classMap : Ω → H)
    (hBW : ∀ ω, lapEnergy ω = 0 →
      Integrable (fun x ↦ archProductMatsushimaForm (grad ω x)) μ ∧
      Continuous (fun x ↦ archProductNormSq (grad ω x)) ∧
      ∫ x, archProductMatsushimaForm (grad ω x) ∂μ ≤ lapEnergy ω)
    (hHodge : ∀ c : H, ∃ ω : Ω, lapEnergy ω = 0 ∧ classMap ω = c) :
    Function.Surjective (fun ω : { ω : Ω // ∀ x : M, grad ω x = 0 } ↦ classMap ω.1) := by
  intro c
  obtain ⟨ω, hharm, rfl⟩ := hHodge c
  obtain ⟨hint, hcont, hEq⟩ := hBW ω hharm
  have hae := parallel_ae_of_harmonic_numberField F₀ hN (by omega) (grad ω) _ hharm hint hEq
  refine ⟨⟨ω, fun x ↦ ?_⟩, rfl⟩
  by_contra hne
  have hpos : 0 < archProductNormSq (grad ω x) :=
    lt_of_le_of_ne (archProductNormSq_nonneg _)
      (Ne.symm (mt (archProductNormSq_eq_zero_iff _).mp hne))
  have hUpos := (isOpen_lt continuous_const hcont).measure_pos μ ⟨x, hpos⟩
  have hsub : { y | 0 < archProductNormSq (grad ω y) } ⊆ { y | grad ω y ≠ 0 } :=
    fun y hy h0 ↦ (ne_of_gt hy) ((archProductNormSq_eq_zero_iff _).mpr h0)
  exact hUpos.ne' (measure_mono_null hsub (ae_iff.mp hae))

/-- **Bijectivity of Borel's Invariant-Form Map** under Hodge isomorphism
(`\label{thm:br-sshv-borel-surj}`). -/
theorem bijective_borelInvariantMap_of_hodgeIso (F₀ : Type*) [Field F₀] [NumberField F₀]
    {M : Type u} [TopologicalSpace M] [MeasurableSpace M] {μ : Measure M} [μ.IsOpenPosMeasure]
    {Ω : Type v} {H : Type w} {N q : ℕ} (hN : 2 ≤ N) (hq : 4 * q < N)
    (grad : Ω → M → ArchProductCovTensor (RealPlace F₀) (ComplexPlace F₀) N q)
    (lapEnergy : Ω → ℝ) (classMap : Ω → H)
    (hParHarm : ∀ ω, (∀ x, grad ω x = 0) → lapEnergy ω = 0)
    (hBW : ∀ ω, lapEnergy ω = 0 →
      Integrable (fun x ↦ archProductMatsushimaForm (grad ω x)) μ ∧
      Continuous (fun x ↦ archProductNormSq (grad ω x)) ∧
      ∫ x, archProductMatsushimaForm (grad ω x) ∂μ ≤ lapEnergy ω)
    (hHodgeIso : Function.Bijective (fun ω : { ω : Ω // lapEnergy ω = 0 } ↦ classMap ω.1)) :
    Function.Bijective (fun ω : { ω : Ω // ∀ x : M, grad ω x = 0 } ↦ classMap ω.1) :=
  ⟨fun ω₁ ω₂ hEq ↦ by
      have h := hHodgeIso.1 (a₁ := ⟨ω₁.1, hParHarm ω₁.1 ω₁.2⟩)
        (a₂ := ⟨ω₂.1, hParHarm ω₂.1 ω₂.2⟩) hEq
      exact Subtype.ext (congrArg (fun x : { ω : Ω // lapEnergy ω = 0 } ↦ x.1) h),
    surjective_borelInvariantMap_of_hodge F₀ hN hq grad lapEnergy classMap hBW
      fun c ↦ let ⟨⟨ω, hω⟩, hc⟩ := hHodgeIso.2 c; ⟨ω, hω, hc⟩⟩

/-! ### 3. Ground Verifications (`N = 5, 8, 12`; `q = 1, 2`) and Sharpness (`N = 2, q = 1`) -/

section GroundAndSharpness

/-- Diagonal traceless symmetric tangent vector $E_{00} - E_{11} \in
\mathrm{Sym}^0_N(\mathbb{R})$. -/
@[expose] def diagRealTangent (N : ℕ) (hN : 2 ≤ N) : RealCartanTangent N where
  mat := Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 -
    Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1
  isSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.single_apply]
    congr 1 <;> exact if_congr and_comm rfl rfl
  trace_zero := by simp [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]

/-- Off-diagonal traceless symmetric tangent vector $E_{01} + E_{10} \in
\mathrm{Sym}^0_N(\mathbb{R})$. -/
@[expose] def offDiagRealTangent (N : ℕ) (hN : 2 ≤ N) : RealCartanTangent N where
  mat := Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1 +
    Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ 1
  isSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply]
    rw [add_comm]
    congr 1 <;> exact if_congr and_comm rfl rfl
  trace_zero := by
    have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> simp_all

/-- Diagonal traceless Hermitian tangent vector $E_{00} - E_{11} \in
\mathrm{Herm}^0_N(\mathbb{C})$. -/
@[expose] def diagComplexTangent (N : ℕ) (hN : 2 ≤ N) : ComplexCartanTangent N where
  mat := Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 -
    Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1
  isHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.single_apply,
      star_sub, apply_ite star, star_one, star_zero]
    congr 1 <;> exact if_congr and_comm rfl rfl
  trace_zero := by simp [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]

/-- Off-diagonal traceless Hermitian tangent vector $E_{01} + E_{10} \in
\mathrm{Herm}^0_N(\mathbb{C})$. -/
@[expose] def offDiagComplexTangent (N : ℕ) (hN : 2 ≤ N) : ComplexCartanTangent N where
  mat := Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1 +
    Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ 1
  isHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.single_apply,
      star_add, apply_ite star, star_one, star_zero]
    rw [add_comm]
    congr 1 <;> exact if_congr and_comm rfl rfl
  trace_zero := by
    have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> simp_all

private def rankOneCovForm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin 1) where
  toFun X :=
    { toFun := fun w ↦ inner ℝ u X * inner ℝ v (w 0)
      map_update_add' := fun _ i _ _ ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0; simp [inner_add_right, mul_add]
      map_update_smul' := fun _ i _ _ ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0; simp [real_inner_smul_right]; ring
      map_eq_zero_of_eq' := fun _ i j _ hij ↦ absurd (Subsingleton.elim i j) hij }
  map_add' _ _ := by ext; simp [inner_add_right, add_mul]
  map_smul' _ _ := by ext; simp [real_inner_smul_right]; ring

private def rankOneTwoCovForm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v₁ v₂ : V) : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin 2) where
  toFun X :=
    { toFun := fun w ↦ inner ℝ u X *
        (inner ℝ v₁ (w 0) * inner ℝ v₂ (w 1) - inner ℝ v₁ (w 1) * inner ℝ v₂ (w 0))
      map_update_add' := fun _ i _ _ ↦ by fin_cases i <;> simp [inner_add_right] <;> ring
      map_update_smul' := fun _ i _ _ ↦ by fin_cases i <;> simp [real_inner_smul_right] <;> ring
      map_eq_zero_of_eq' := fun _ i j hv hij ↦ by fin_cases i <;> fin_cases j <;> simp_all }
  map_add' _ _ := by ext; simp [inner_add_right]; ring
  map_smul' _ _ := by ext; simp [real_inner_smul_right]; ring

private lemma diagReal_norm {N : ℕ} (hN : 2 ≤ N) :
    inner ℝ (diagRealTangent N hN) (diagRealTangent N hN) = 2 := by
  rw [realCartan_inner_eq, realTraceInner_eq_sum]
  have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h : ∀ i j : Fin N, (diagRealTangent N hN).mat i j * (diagRealTangent N hN).mat i j =
      (if ⟨0, by omega⟩ = i ∧ ⟨0, by omega⟩ = j then (1 : ℝ) else 0) +
      (if ⟨1, by omega⟩ = i ∧ ⟨1, by omega⟩ = j then (1 : ℝ) else 0) := fun i j ↦ by
    simp only [diagRealTangent, Matrix.sub_apply, Matrix.single_apply]; split_ifs <;> simp_all
  simp_rw [h, Finset.sum_add_distrib]
  rw [sum_ite_pair' (⟨0, by omega⟩ : Fin N) (⟨0, by omega⟩ : Fin N) (fun _ _ ↦ (1 : ℝ)),
    sum_ite_pair' (⟨1, by omega⟩ : Fin N) (⟨1, by omega⟩ : Fin N) (fun _ _ ↦ (1 : ℝ))]
  norm_num

private lemma offDiagReal_norm {N : ℕ} (hN : 2 ≤ N) :
    inner ℝ (offDiagRealTangent N hN) (offDiagRealTangent N hN) = 2 := by
  rw [realCartan_inner_eq, realTraceInner_eq_sum]
  have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h : ∀ i j : Fin N, (offDiagRealTangent N hN).mat i j * (offDiagRealTangent N hN).mat i j =
      (if ⟨0, by omega⟩ = i ∧ ⟨1, by omega⟩ = j then (1 : ℝ) else 0) +
      (if ⟨1, by omega⟩ = i ∧ ⟨0, by omega⟩ = j then (1 : ℝ) else 0) := fun i j ↦ by
    simp only [offDiagRealTangent, Matrix.add_apply, Matrix.single_apply]; split_ifs <;> simp_all
  simp_rw [h, Finset.sum_add_distrib]
  rw [sum_ite_pair' (⟨0, by omega⟩ : Fin N) (⟨1, by omega⟩ : Fin N) (fun _ _ ↦ (1 : ℝ)),
    sum_ite_pair' (⟨1, by omega⟩ : Fin N) (⟨0, by omega⟩ : Fin N) (fun _ _ ↦ (1 : ℝ))]
  norm_num

private lemma diagReal_offDiagReal_orth {N : ℕ} (hN : 2 ≤ N) :
    inner ℝ (diagRealTangent N hN) (offDiagRealTangent N hN) = 0 := by
  rw [realCartan_inner_eq, realTraceInner_eq_sum]
  have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [diagRealTangent, offDiagRealTangent, Matrix.sub_apply, Matrix.add_apply,
    Matrix.single_apply]; split_ifs <;> simp_all

private lemma diagComplex_norm {N : ℕ} (hN : 2 ≤ N) :
    inner ℝ (diagComplexTangent N hN) (diagComplexTangent N hN) = 2 := by
  rw [complexCartan_inner_eq, complexTraceInner_self_eq_sum]
  have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h : ∀ i j : Fin N, Complex.normSq ((diagComplexTangent N hN).mat i j) =
      (if ⟨0, by omega⟩ = i ∧ ⟨0, by omega⟩ = j then (1 : ℝ) else 0) +
      (if ⟨1, by omega⟩ = i ∧ ⟨1, by omega⟩ = j then (1 : ℝ) else 0) := fun i j ↦ by
    simp only [diagComplexTangent, Matrix.sub_apply, Matrix.single_apply]; split_ifs <;> simp_all
  simp_rw [h, Finset.sum_add_distrib]
  rw [sum_ite_pair' (⟨0, by omega⟩ : Fin N) (⟨0, by omega⟩ : Fin N) (fun _ _ ↦ (1 : ℝ)),
    sum_ite_pair' (⟨1, by omega⟩ : Fin N) (⟨1, by omega⟩ : Fin N) (fun _ _ ↦ (1 : ℝ))]
  norm_num

private lemma offDiagComplex_norm {N : ℕ} (hN : 2 ≤ N) :
    inner ℝ (offDiagComplexTangent N hN) (offDiagComplexTangent N hN) = 2 := by
  rw [complexCartan_inner_eq, complexTraceInner_self_eq_sum]
  have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h : ∀ i j : Fin N, Complex.normSq ((offDiagComplexTangent N hN).mat i j) =
      (if ⟨0, by omega⟩ = i ∧ ⟨1, by omega⟩ = j then (1 : ℝ) else 0) +
      (if ⟨1, by omega⟩ = i ∧ ⟨0, by omega⟩ = j then (1 : ℝ) else 0) := fun i j ↦ by
    simp only [offDiagComplexTangent, Matrix.add_apply, Matrix.single_apply]; split_ifs <;> simp_all
  simp_rw [h, Finset.sum_add_distrib]
  rw [sum_ite_pair' (⟨0, by omega⟩ : Fin N) (⟨1, by omega⟩ : Fin N) (fun _ _ ↦ (1 : ℝ)),
    sum_ite_pair' (⟨1, by omega⟩ : Fin N) (⟨0, by omega⟩ : Fin N) (fun _ _ ↦ (1 : ℝ))]
  norm_num

private lemma diagComplex_offDiagComplex_orth {N : ℕ} (hN : 2 ≤ N) :
    inner ℝ (diagComplexTangent N hN) (offDiagComplexTangent N hN) = 0 := by
  rw [complexCartan_inner_eq, complexTrace_eq_sum, Complex.re_sum]
  have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Complex.re_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [diagComplexTangent, offDiagComplexTangent, Matrix.sub_apply, Matrix.add_apply,
    Matrix.single_apply]; split_ifs <;> simp_all

private lemma sharpness_pair_rep_and_norm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {u v : V}
    (hu : inner ℝ u u = 2) (hv : inner ℝ v v = 2) (huv : inner ℝ u v = 0) :
    let ξ := rankOneCovForm u u - rankOneCovForm v v
    ξ ≠ 0 ∧ covFormNormSq V 1 ξ = 8 ∧
      ∀ X, oneFormRep ξ X = inner ℝ u X • u - inner ℝ v X • v := by
  intro ξ
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm, huv]
  have hrep : ∀ X, oneFormRep ξ X = inner ℝ u X • u - inner ℝ v X • v := fun X ↦ by
    apply ext_inner_right ℝ; intro Y
    rw [oneFormRep_inner]
    simp [ξ, rankOneCovForm, inner_sub_left, real_inner_smul_left]
  have hne : ξ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun f ↦ f u (fun _ ↦ u)) h0
    change inner ℝ u u * inner ℝ u u - inner ℝ v u * inner ℝ v u = 0 at h1
    rw [hu, hvu] at h1; norm_num at h1
  have hnorm : covFormNormSq V 1 ξ = 8 := by
    rw [covFormNormSq_one_eq_rep]
    simp_rw [hrep, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hu, hv, huv, hvu]
    simp only [mul_zero, sub_zero, zero_sub, sub_neg_eq_add, Finset.sum_add_distrib]
    have hsu : ∑ k, inner ℝ u (stdOrthonormalBasis ℝ V k) *
        (inner ℝ u (stdOrthonormalBasis ℝ V k) * 2) = 4 := by
      have h := (stdOrthonormalBasis ℝ V).sum_inner_mul_inner u u
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      have h2 : ∑ k, inner ℝ u (stdOrthonormalBasis ℝ V k) *
          inner ℝ u (stdOrthonormalBasis ℝ V k) = 2 := by
        simp_rw [real_inner_comm u (stdOrthonormalBasis ℝ V _)] at h
        exact h.trans hu
      rw [h2]; norm_num
    have hsv : ∑ k, inner ℝ v (stdOrthonormalBasis ℝ V k) *
        (inner ℝ v (stdOrthonormalBasis ℝ V k) * 2) = 4 := by
      have h := (stdOrthonormalBasis ℝ V).sum_inner_mul_inner v v
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      have h2 : ∑ k, inner ℝ v (stdOrthonormalBasis ℝ V k) *
          inner ℝ v (stdOrthonormalBasis ℝ V k) = 2 := by
        simp_rw [real_inner_comm v (stdOrthonormalBasis ℝ V _)] at h
        exact h.trans hv
      rw [h2]; norm_num
    rw [hsu, hsv]; norm_num
  exact ⟨hne, hnorm, hrep⟩

/-- **Explicit Ground Verification for `N = 5, 8, 12` and `q = 1, 2`**
(`\label{prop:br-sshv-ground}`). -/
theorem ground_matsushima_positivity_5_8_12 :
    (borelThresholdReal 5 = 1 ∧ borelThresholdReal 8 = 1 ∧ borelThresholdReal 12 = 2) ∧
    (matsushimaThresholdReal 5 = 1 ∧ matsushimaThresholdReal 8 = 2 ∧
      matsushimaThresholdReal 12 = 3) ∧
    (borelThresholdComplex 5 = 2 ∧ borelThresholdComplex 8 = 3 ∧
      borelThresholdComplex 12 = 5) ∧
    (∃ ξ : RealCartanTangent 5 →ₗ[ℝ] AlternatingMap ℝ (RealCartanTangent 5) ℝ (Fin 1),
      ξ ≠ 0 ∧ 0 < realMatsushimaForm 5 1 ξ) ∧
    (∃ ξ : RealCartanTangent 8 →ₗ[ℝ] AlternatingMap ℝ (RealCartanTangent 8) ℝ (Fin 1),
      ξ ≠ 0 ∧ 0 < realMatsushimaForm 8 1 ξ) ∧
    (∃ ξ : RealCartanTangent 8 →ₗ[ℝ] AlternatingMap ℝ (RealCartanTangent 8) ℝ (Fin 2),
      ξ ≠ 0 ∧ 0 < realMatsushimaForm 8 2 ξ) ∧
    (∃ ξ : RealCartanTangent 12 →ₗ[ℝ]
        AlternatingMap ℝ (RealCartanTangent 12) ℝ (Fin 2),
      ξ ≠ 0 ∧ 0 < realMatsushimaForm 12 2 ξ) ∧
    (∃ ξ : ComplexCartanTangent 5 →ₗ[ℝ]
        AlternatingMap ℝ (ComplexCartanTangent 5) ℝ (Fin 2),
      ξ ≠ 0 ∧ 0 < complexMatsushimaForm 5 2 ξ) ∧
    (∃ ξ : ComplexCartanTangent 8 →ₗ[ℝ]
        AlternatingMap ℝ (ComplexCartanTangent 8) ℝ (Fin 2),
      ξ ≠ 0 ∧ 0 < complexMatsushimaForm 8 2 ξ) ∧
    (∃ ξ : ComplexCartanTangent 12 →ₗ[ℝ]
        AlternatingMap ℝ (ComplexCartanTangent 12) ℝ (Fin 2),
      ξ ≠ 0 ∧ 0 < complexMatsushimaForm 12 2 ξ) := by
  have hone_ne : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u : V},
      inner ℝ u u = 2 → rankOneCovForm u u ≠ 0 := by
    intro V _ _ u hu h0
    have hv := congrArg (fun f ↦ f u (fun _ ↦ u)) h0
    change inner ℝ u u * inner ℝ u u = 0 at hv
    rw [hu] at hv; norm_num at hv
  have htwo_ne : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u v : V},
      inner ℝ u u = 2 → inner ℝ v v = 2 → inner ℝ u v = 0 →
        rankOneTwoCovForm u u v ≠ 0 := by
    intro V _ _ u v hu hv huv h0
    have hev := congrArg (fun f ↦ f u ![u, v]) h0
    have hvu : inner ℝ v u = 0 := by rw [real_inner_comm, huv]
    change inner ℝ u u * (inner ℝ u u * inner ℝ v v - inner ℝ u v * inner ℝ v u) = 0 at hev
    rw [hu, hv, huv, hvu] at hev; norm_num at hev
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hne := hone_ne (diagReal_norm (N := 5) (by decide))
    exact ⟨_, hne, realMatsushimaForm_pos_of_four_mul_lt (by decide) hne⟩
  · have hne := hone_ne (diagReal_norm (N := 8) (by decide))
    exact ⟨_, hne, realMatsushimaForm_pos_of_four_mul_lt (by decide) hne⟩
  · have hne := htwo_ne (diagReal_norm (N := 8) (by decide))
      (offDiagReal_norm (N := 8) (by decide)) (diagReal_offDiagReal_orth (N := 8) (by decide))
    exact ⟨_, hne, realMatsushimaForm_pos_of_four_mul_lt_add_two (by decide) hne⟩
  · have hne := htwo_ne (diagReal_norm (N := 12) (by decide))
      (offDiagReal_norm (N := 12) (by decide)) (diagReal_offDiagReal_orth (N := 12) (by decide))
    exact ⟨_, hne, realMatsushimaForm_pos_of_four_mul_lt (by decide) hne⟩
  · have hne := htwo_ne (diagComplex_norm (N := 5) (by decide))
      (offDiagComplex_norm (N := 5) (by decide))
      (diagComplex_offDiagComplex_orth (N := 5) (by decide))
    exact ⟨_, hne, complexMatsushimaForm_pos_of_two_mul_lt (by decide) hne⟩
  · have hne := htwo_ne (diagComplex_norm (N := 8) (by decide))
      (offDiagComplex_norm (N := 8) (by decide))
      (diagComplex_offDiagComplex_orth (N := 8) (by decide))
    exact ⟨_, hne, complexMatsushimaForm_pos_of_two_mul_lt (by decide) hne⟩
  · have hne := htwo_ne (diagComplex_norm (N := 12) (by decide))
      (offDiagComplex_norm (N := 12) (by decide))
      (diagComplex_offDiagComplex_orth (N := 12) (by decide))
    exact ⟨_, hne, complexMatsushimaForm_pos_of_two_mul_lt (by decide) hne⟩

/-- **Exact Real Sharpness Counterexample at `N = 2, q = 1`** ($\mathbb{H}^2 =
\mathrm{SL}_2(\mathbb{R})/\mathrm{SO}(2)$) (`\label{prop:br-sshv-sharpness}`). -/
theorem exists_nonzero_realMatsushimaForm_eq_zero_two_one :
    ∃ ξ : RealCartanTangent 2 →ₗ[ℝ] AlternatingMap ℝ (RealCartanTangent 2) ℝ (Fin 1),
      ξ ≠ 0 ∧
      realCurvatureInteraction 2 1 ξ = -2 * covFormNormSq (RealCartanTangent 2) 1 ξ ∧
      realMatsushimaForm 2 1 ξ = 0 := by
  let u := diagRealTangent 2 (by decide); let v := offDiagRealTangent 2 (by decide)
  let ξ := rankOneCovForm u u - rankOneCovForm v v
  let b := stdOrthonormalBasis ℝ (RealCartanTangent 2)
  obtain ⟨hne, hnorm, hrep⟩ := sharpness_pair_rep_and_norm
    (diagReal_norm (N := 2) (by decide)) (offDiagReal_norm (by decide))
    (diagReal_offDiagReal_orth (by decide))
  have hinter : realCurvatureInteraction 2 1 ξ = -16 := by
    change ∑ k, ∑ i, altFormInner _ 1 (altMapDeriv 1 (realCurvatureLin (b k) (b i)) (ξ (b k)))
      (ξ (b i)) = -16
    rw [curvInteraction_one_eq_rep]
    have hki : ∀ k i, -inner ℝ (oneFormRep ξ (b k))
        (realCurvatureLin (b k) (b i) (oneFormRep ξ (b i))) =
        (inner ℝ u (b k) * inner ℝ v (b i) - inner ℝ v (b k) * inner ℝ u (b i)) *
          Matrix.trace (matBracket (b k).mat (b i).mat * matBracket u.mat v.mat) := fun k i ↦ by
      rw [real_inner_comm, show realCurvatureLin (b k) (b i) (oneFormRep ξ (b i)) =
        realCurvature (b k) (b i) (oneFormRep ξ (b i)) from rfl, realCurvature_inner_eq, neg_neg,
        hrep (b i), hrep (b k)]
      have hbr : matBracket (inner ℝ u (b i) • u.mat - inner ℝ v (b i) • v.mat)
          (inner ℝ u (b k) • u.mat - inner ℝ v (b k) • v.mat) =
          (inner ℝ u (b k) * inner ℝ v (b i) - inner ℝ v (b k) * inner ℝ u (b i)) •
            matBracket u.mat v.mat := by
        rw [matBracket_sub_left, matBracket_sub_right, matBracket_sub_right,
          matBracket_smul_left, matBracket_smul_right, matBracket_self,
          matBracket_smul_left, matBracket_smul_right,
          matBracket_smul_left, matBracket_smul_right, matBracket_antisymm v.mat u.mat,
          matBracket_smul_left, matBracket_smul_right, matBracket_self]
        ext a c
        simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply,
          smul_eq_mul]; ring
      change Matrix.trace (matBracket (b k).mat (b i).mat *
        matBracket (inner ℝ u (b i) • u.mat - inner ℝ v (b i) • v.mat)
          (inner ℝ u (b k) • u.mat - inner ℝ v (b k) • v.mat)) = _
      rw [hbr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [← Finset.sum_neg_distrib]
    simp_rw [← Finset.sum_neg_distrib,
      show stdOrthonormalBasis ℝ (RealCartanTangent 2) = b from rfl, hki]
    have hrep_mat : ∀ (Z : RealCartanTangent 2),
        ∑ k, inner ℝ Z (b k) • (b k).mat = Z.mat := fun Z ↦ by
      have h := congrArg (RealCartanTangent.toMatrixLinearMap 2) (b.sum_repr' Z)
      simp only [map_sum, map_smul] at h
      change ∑ k, inner ℝ (b k) Z • (b k).mat = Z.mat at h
      simp_rw [real_inner_comm Z] at h; exact h
    have hprod : ∀ (A B : RealCartanTangent 2),
        ∑ k, ∑ i, (inner ℝ A (b k) * inner ℝ B (b i)) *
          Matrix.trace ((b k).mat * (b i).mat * matBracket u.mat v.mat) =
        Matrix.trace (A.mat * B.mat * matBracket u.mat v.mat) := fun A B ↦ by
      conv_rhs => rw [← hrep_mat A, ← hrep_mat B]
      simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hbil : ∀ (X Y : RealCartanTangent 2),
        ∑ k, ∑ i, (inner ℝ X (b k) * inner ℝ Y (b i)) *
          Matrix.trace (matBracket (b k).mat (b i).mat * matBracket u.mat v.mat) =
        Matrix.trace (matBracket X.mat Y.mat * matBracket u.mat v.mat) := fun X Y ↦ by
      have hbr : ∀ P Q : Matrix (Fin 2) (Fin 2) ℝ,
          Matrix.trace (matBracket P Q * matBracket u.mat v.mat) =
            Matrix.trace (P * Q * matBracket u.mat v.mat) -
              Matrix.trace (Q * P * matBracket u.mat v.mat) := fun P Q ↦
        trace_matBracket_mul_sub P Q _
      simp_rw [hbr, mul_sub, Finset.sum_sub_distrib]
      rw [hprod X Y]
      congr 1
      rw [Finset.sum_comm]
      have h2 := hprod Y X
      simpa only [mul_comm (inner ℝ Y _) (inner ℝ X _)] using h2
    simp_rw [sub_mul, Finset.sum_sub_distrib, hbil]
    have htr_uv : Matrix.trace (matBracket u.mat v.mat * matBracket u.mat v.mat) = -8 := by
      simp [u, v, diagRealTangent, offDiagRealTangent, matBracket_apply, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]; norm_num
    rw [matBracket_antisymm v.mat u.mat, Matrix.neg_mul, Matrix.trace_neg, htr_uv]; norm_num
  exact ⟨ξ, hne, by rw [hinter, hnorm]; norm_num,
    by rw [realMatsushimaForm_eq, hinter, hnorm]; norm_num⟩

/-- **Exact Complex Sharpness Counterexample at `N = 2, q = 1`** ($\mathbb{H}^3 =
\mathrm{SL}_2(\mathbb{C})/\mathrm{SU}(2)$) (`\label{prop:br-sshv-sharpness}`). -/
theorem exists_nonzero_complexMatsushimaForm_eq_zero_two_one :
    ∃ ξ : ComplexCartanTangent 2 →ₗ[ℝ]
      AlternatingMap ℝ (ComplexCartanTangent 2) ℝ (Fin 1),
      ξ ≠ 0 ∧
      complexCurvatureInteraction 2 1 ξ = -2 * covFormNormSq (ComplexCartanTangent 2) 1 ξ ∧
      complexMatsushimaForm 2 1 ξ = 0 := by
  let u := diagComplexTangent 2 (by decide); let v := offDiagComplexTangent 2 (by decide)
  let ξ := rankOneCovForm u u - rankOneCovForm v v
  let b := stdOrthonormalBasis ℝ (ComplexCartanTangent 2)
  obtain ⟨hne, hnorm, hrep⟩ := sharpness_pair_rep_and_norm
    (diagComplex_norm (N := 2) (by decide)) (offDiagComplex_norm (by decide))
    (diagComplex_offDiagComplex_orth (by decide))
  have hinter : complexCurvatureInteraction 2 1 ξ = -16 := by
    change ∑ k, ∑ i, altFormInner _ 1
      (altMapDeriv 1 (complexCurvatureLin (b k) (b i)) (ξ (b k))) (ξ (b i)) = -16
    rw [curvInteraction_one_eq_rep]
    have hki : ∀ k i, -inner ℝ (oneFormRep ξ (b k))
        (complexCurvatureLin (b k) (b i) (oneFormRep ξ (b i))) =
        (inner ℝ u (b k) * inner ℝ v (b i) - inner ℝ v (b k) * inner ℝ u (b i)) *
          (Matrix.trace (matBracket (b k).mat (b i).mat * matBracket u.mat v.mat)).re :=
      fun k i ↦ by
        rw [real_inner_comm, show complexCurvatureLin (b k) (b i) (oneFormRep ξ (b i)) =
          complexCurvature (b k) (b i) (oneFormRep ξ (b i)) from rfl, complexCurvature_inner_eq,
          neg_neg, hrep (b i), hrep (b k)]
        have hbr : matBracket
            ((inner ℝ u (b i) : ℂ) • u.mat - (inner ℝ v (b i) : ℂ) • v.mat)
            ((inner ℝ u (b k) : ℂ) • u.mat - (inner ℝ v (b k) : ℂ) • v.mat) =
            (((inner ℝ u (b k) * inner ℝ v (b i) -
              inner ℝ v (b k) * inner ℝ u (b i)) : ℝ) : ℂ) • matBracket u.mat v.mat := by
          rw [matBracket_sub_left, matBracket_sub_right, matBracket_sub_right,
            matBracket_smul_left, matBracket_smul_right, matBracket_self,
            matBracket_smul_left, matBracket_smul_right,
            matBracket_smul_left, matBracket_smul_right, matBracket_antisymm v.mat u.mat,
            matBracket_smul_left, matBracket_smul_right, matBracket_self]
          ext a c
          simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply,
            smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]; ring
        change (Matrix.trace (matBracket (b k).mat (b i).mat *
          matBracket ((inner ℝ u (b i) : ℂ) • u.mat - (inner ℝ v (b i) : ℂ) • v.mat)
            ((inner ℝ u (b k) : ℂ) • u.mat - (inner ℝ v (b k) : ℂ) • v.mat))).re = _
        rw [hbr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← Finset.sum_neg_distrib]
    simp_rw [← Finset.sum_neg_distrib,
      show stdOrthonormalBasis ℝ (ComplexCartanTangent 2) = b from rfl, hki]
    have hrep_mat : ∀ (Z : ComplexCartanTangent 2),
        ∑ k, (inner ℝ Z (b k) : ℂ) • (b k).mat = Z.mat := fun Z ↦ by
      have h := congrArg (ComplexCartanTangent.toMatrixLinearMap 2) (b.sum_repr' Z)
      simp only [map_sum, map_smul] at h
      change ∑ k, (inner ℝ (b k) Z : ℂ) • (b k).mat = Z.mat at h
      simp_rw [real_inner_comm Z] at h; exact h
    have hprod : ∀ (A B : ComplexCartanTangent 2),
        ∑ k, ∑ i, (inner ℝ A (b k) * inner ℝ B (b i)) *
          (Matrix.trace ((b k).mat * (b i).mat * matBracket u.mat v.mat)).re =
        (Matrix.trace (A.mat * B.mat * matBracket u.mat v.mat)).re := fun A B ↦ by
      conv_rhs => rw [← hrep_mat A, ← hrep_mat B]
      simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hbil : ∀ (X Y : ComplexCartanTangent 2),
        ∑ k, ∑ i, (inner ℝ X (b k) * inner ℝ Y (b i)) *
          (Matrix.trace (matBracket (b k).mat (b i).mat * matBracket u.mat v.mat)).re =
        (Matrix.trace (matBracket X.mat Y.mat * matBracket u.mat v.mat)).re := fun X Y ↦ by
      have hbr : ∀ P Q : Matrix (Fin 2) (Fin 2) ℂ,
          (Matrix.trace (matBracket P Q * matBracket u.mat v.mat)).re =
            (Matrix.trace (P * Q * matBracket u.mat v.mat)).re -
              (Matrix.trace (Q * P * matBracket u.mat v.mat)).re := fun P Q ↦ by
        rw [trace_matBracket_mul_sub, Complex.sub_re]
      simp_rw [hbr, mul_sub, Finset.sum_sub_distrib]
      rw [hprod X Y]
      congr 1
      rw [Finset.sum_comm]
      have h2 := hprod Y X
      simpa only [mul_comm (inner ℝ Y _) (inner ℝ X _)] using h2
    simp_rw [sub_mul, Finset.sum_sub_distrib, hbil]
    have htr_uv : (Matrix.trace (matBracket u.mat v.mat * matBracket u.mat v.mat)).re = -8 := by
      simp [u, v, diagComplexTangent, offDiagComplexTangent, matBracket_apply, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]; norm_num
    rw [matBracket_antisymm v.mat u.mat, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re,
      htr_uv]; norm_num
  exact ⟨ξ, hne, by rw [hinter, hnorm]; norm_num,
    by rw [complexMatsushimaForm_eq, hinter, hnorm]; norm_num⟩

end GroundAndSharpness

end PaperLib.Algebra.KTheory.BorelRegulator.SymmetricHarmonicVanish
