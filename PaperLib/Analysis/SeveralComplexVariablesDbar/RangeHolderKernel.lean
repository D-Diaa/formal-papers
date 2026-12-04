module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CauchyFantappie
public import PaperLib.Analysis.SeveralComplexVariablesDbar.DolbeaultForm
public import PaperLib.Analysis.SeveralComplexVariablesDbar.FiniteTypeDomain

import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundHormander
import PaperLib.Analysis.SeveralComplexVariablesDbar.RangeHolderProof
import PaperLib.Analysis.SeveralComplexVariablesDbar.RangeNormalFamily
import PaperLib.Meta.Linter.UnusedPropHyp
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.Complex.Pompeiu.Basic
import TauCeti.Analysis.Complex.Pompeiu.Holder.Basic
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Lieb–Range Exhaustion-Kernel $L^\infty$ and Hölder Regularity for $\bar\partial$

Under standard Lean axioms, exhaustion-kernel normal-family $L^\infty$ theorem
(`Complex.range_exhaustionKernel_normalFamily`) and canonical missing-pillar Hölder regularity
megatheorem (`Complex.range_exhaustionKernel_holderRegularity`) for the Lieb–Range / Range
exhaustion-kernel method on bounded pseudoconvex domains in `EuclideanSpace ℂ (Fin (m + 2))`,
together with their unbundled exhaustion-kernel predicate (`Complex.IsExhaustionHolderKernelAt`),
canonical Bochner–Martinelli volume kernel (`Complex.bochnerMartinelliConst`,
`Complex.bochnerMartinelliVolumeKernel`), (under standard Lean axioms) and
`@[megatheorem_corollary]`
specializations,
and unmarked (under standard Lean axioms) dimension-one realizations and unbounded-domain sharpness
obstructions.

## Main declarations

* **Canonical Bochner–Martinelli volume kernel & exhaustion-kernel interface (in Lean with standard
  axioms)**:
  - `Complex.bochnerMartinelliConst`, `Complex.bochnerMartinelliVolumeKernel`,
    `Complex.integrableOn_bochnerMartinelliVolumeKernel`: canonical normalization
    `(n - 1)! / π ^ n`, weakly singular volume kernel on `EuclideanSpace ℂ (Fin n)`, and local
    `L¹`-integrability on bounded subsets of `ℂ^{n+1}`.
  - `Complex.IsExhaustionHolderKernelAt`: unbundled exhaustion-kernel `L¹(∂D_k)` and interior
    Hardy–Littlewood gradient blow-up predicate at exponent `α : ℝ` on `Ω ⊆ ℂ^{m+2}`.
* **Base-case (under standard Lean axioms) witnesses and sharpness obstructions (unmarked)**:
  - `Complex.hasSuboptimalHolderDbarEstimate_fin1_of_isOpen_isBounded`,
    `Complex.hasSupNormDbarEstimate_fin1_of_isOpen_isBounded`: unconditional one-dimensional
    `(1 / Δ - δ)`-Hölder and `L^\infty` `∂̄`-estimates on every bounded open subset of `ℂ^1` via
    `TauCeti.cauchyTransform`.
  - `Complex.hasSuboptimalHolderDbarEstimate_unitDisc_fin1`,
    `Complex.hasSupNormDbarEstimate_unitDisc_fin1`: concrete unit-disc witnesses at `Δ = 2`.
  - `Complex.not_hasSupNormDbarEstimate_univ`,
    `Complex.not_hasSuboptimalHolderDbarEstimate_univ`: unbounded-domain sharpness counterexamples
    on `univ ⊆ EuclideanSpace ℂ (Fin (n + 1))` via Liouville's theorem on `d(conj z_0)`.
* **standard Lean axioms Lieb–Range exhaustion-kernel normal-family $L^\infty$ theorem &
  specializations**:
  - `Complex.range_exhaustionKernel_normalFamily` (Lieb–Range 1980; Range 1986, Ch. VII;
    Range 1990): uniform `L^\infty` `∂̄`-estimate on bounded pseudoconvex `Ω ⊆ ℂ^{m+2}` from an
    exhaustion with uniformly `L¹(σ_k)`-bounded Henkin–Cauchy–Fantappiè boundary kernels.
  - `Complex.hasSupNormDbarEstimate_of_isExhaustionHolderKernelAt`,
    `Complex.hasSupNormDbarEstimate_of_holderExhaustion`,
    `Complex.hasSupNormDbarEstimate_of_realAnalytic_holderExhaustion`.
* **Canonical `megatheorem` pillar & `@[megatheorem_corollary]` specializations**:
  - `Complex.range_exhaustionKernel_holderRegularity` (Lieb–Range 1980; Range 1986, Ch. VII;
    Range 1990): suboptimal `(1 / Δ - δ)`-Hölder `∂̄`-regularity on bounded pseudoconvex
    `Ω ⊆ ℂ^{m+2}` with local `C²` defining functions and `IsExhaustionHolderKernelAt`.
  - `Complex.hasSuboptimalHolderDbarEstimate_of_realAnalytic_exhaustion`,
    `Complex.hasSuboptimalHolderDbarEstimate_of_boundedFiniteType_exhaustion`.
-/

@[expose] public section

open Bornology Filter Finset MeasureTheory Metric Set TauCeti
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology

namespace Complex

/-! ### Bochner–Martinelli Volume Kernel and Exhaustion-Kernel Interface -/

section ExhaustionKernelInterface

/-- Canonical Bochner–Martinelli normalization constant `(n - 1)! / π ^ n` on `ℂ^n`. -/
noncomputable def bochnerMartinelliConst (n : ℕ) : ℝ :=
  ((n - 1).factorial : ℝ) / Real.pi ^ n

/-- Definitional unfolding of `bochnerMartinelliConst`. -/
theorem bochnerMartinelliConst_def (n : ℕ) :
    bochnerMartinelliConst n = ((n - 1).factorial : ℝ) / Real.pi ^ n := rfl

/-- In dimension `n = 1`, `bochnerMartinelliConst 1 = Real.pi⁻¹`. -/
@[simp, grind =]
theorem bochnerMartinelliConst_one : bochnerMartinelliConst 1 = Real.pi⁻¹ := by
  simp [bochnerMartinelliConst_def]

/-- The Bochner–Martinelli normalization constant `bochnerMartinelliConst n` is positive. -/
theorem bochnerMartinelliConst_pos (n : ℕ) : 0 < bochnerMartinelliConst n := by
  rw [bochnerMartinelliConst_def]
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos Real.pi_pos n)

/-- Canonical Bochner–Martinelli `(0, 1)`-volume kernel
`z, ζ ↦ -((n - 1)! / (π ^ n * ‖ζ - z‖ ^ (2 * n))) • conj (ζ - z)` on `EuclideanSpace ℂ (Fin n)`.
At `n = 1` this reduces to the planar Cauchy kernel `π⁻¹ * (z - ζ)⁻¹`. -/
noncomputable def bochnerMartinelliVolumeKernel (n : ℕ)
    (z ζ : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  (-((bochnerMartinelliConst n / ‖ζ - z‖ ^ (2 * n) : ℝ) : ℂ)) • bochnerMartinelliSupport ζ z

/-- Definitional unfolding of `bochnerMartinelliVolumeKernel`. -/
theorem bochnerMartinelliVolumeKernel_def (n : ℕ) (z ζ : EuclideanSpace ℂ (Fin n)) :
    bochnerMartinelliVolumeKernel n z ζ =
      (-((bochnerMartinelliConst n / ‖ζ - z‖ ^ (2 * n) : ℝ) : ℂ)) •
        bochnerMartinelliSupport ζ z := rfl

/-- Formula for `bochnerMartinelliVolumeKernel n z ζ`. -/
@[simp, grind =]
theorem bochnerMartinelliVolumeKernel_apply (n : ℕ) (z ζ : EuclideanSpace ℂ (Fin n)) :
    bochnerMartinelliVolumeKernel n z ζ =
      (-((bochnerMartinelliConst n / ‖ζ - z‖ ^ (2 * n) : ℝ) : ℂ)) •
        bochnerMartinelliSupport ζ z := rfl

private lemma norm_bochnerMartinelliSupport (n : ℕ) (ζ z : EuclideanSpace ℂ (Fin n)) :
    ‖bochnerMartinelliSupport ζ z‖ = ‖ζ - z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [bochnerMartinelliSupport_ofLp, RCLike.norm_conj, PiLp.sub_apply]

/-- Pointwise norm of the canonical Bochner–Martinelli volume kernel on `ℂ^{n+1}`:
`‖K_BM(z, ζ)‖ = c_{n+1} * ‖z - ζ‖ ^ (1 - 2(n + 1))`. -/
theorem norm_bochnerMartinelliVolumeKernel (n : ℕ) (z ζ : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖bochnerMartinelliVolumeKernel (n + 1) z ζ‖ =
      bochnerMartinelliConst (n + 1) * ‖z - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ)) := by
  rw [bochnerMartinelliVolumeKernel_apply, norm_smul, norm_neg, Complex.norm_real,
    norm_bochnerMartinelliSupport, Real.norm_of_nonneg
      (div_nonneg (bochnerMartinelliConst_pos _).le (pow_nonneg (norm_nonneg _) _))]
  rcases eq_or_ne ζ z with rfl | hne
  · simp only [sub_self, norm_zero, zero_pow (by omega : 2 * (n + 1) ≠ 0), div_zero, zero_mul]
    have hexp : (1 - 2 * ((n + 1 : ℕ) : ℝ)) ≠ 0 := by
      have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      linarith
    rw [Real.zero_rpow hexp, mul_zero]
  · have hpos : 0 < ‖z - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    rw [norm_sub_rev ζ z, div_mul_eq_mul_div, mul_div_assoc]
    congr 1
    calc ‖z - ζ‖ / ‖z - ζ‖ ^ (2 * (n + 1)) =
        ‖z - ζ‖ ^ (1 : ℝ) / ‖z - ζ‖ ^ ((2 * (n + 1) : ℕ) : ℝ) := by
          rw [Real.rpow_one, Real.rpow_natCast]
      _ = ‖z - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_sub hpos]; congr 1; push_cast; ring

/-- The canonical Bochner–Martinelli volume kernel is locally `L¹`-integrable on every bounded
subset of `EuclideanSpace ℂ (Fin (n + 1))`. -/
theorem integrableOn_bochnerMartinelliVolumeKernel {n : ℕ}
    {D : Set (EuclideanSpace ℂ (Fin (n + 1)))} (hD_bdd : Bornology.IsBounded D)
    (z : EuclideanSpace ℂ (Fin (n + 1))) :
    IntegrableOn (fun ζ ↦ ‖bochnerMartinelliVolumeKernel (n + 1) z ζ‖) D volume := by
  obtain ⟨R, hDR⟩ := hD_bdd.subset_ball z
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) = 2 * (n + 1) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin (n + 1))),
      Complex.finrank_real_complex, finrank_euclideanSpace, Fintype.card_fin]
  have hs : -(Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) : ℝ) <
      1 - 2 * ((n + 1 : ℕ) : ℝ) := by
    rw [hfin]; push_cast; linarith
  have hint : IntegrableOn (fun ζ ↦ ‖z - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ))) (ball z R) volume :=
    TauCeti.integrableOn_norm_sub_rpow_ball hs z
  have heq : (fun ζ ↦ ‖bochnerMartinelliVolumeKernel (n + 1) z ζ‖) =
      fun ζ ↦ bochnerMartinelliConst (n + 1) * ‖z - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ)) :=
    funext fun ζ ↦ norm_bochnerMartinelliVolumeKernel n z ζ
  rw [heq]
  exact IntegrableOn.mono_set (hint.const_mul (bochnerMartinelliConst (n + 1))) hDR

/-- **Unbundled Exhaustion-Kernel Hölder Condition**: a domain `Ω ⊆ ℂ^{m+2}` satisfies
`IsExhaustionHolderKernelAt Ω α` if there exist constants `K₁, K₂ ≥ 0`, an increasing pseudoconvex
piecewise-`C¹` exhaustion `(D_k, σ_k, ν_k)` of `Ω` (`closure (D k) ⊆ Ω`, `⋃ k, D k = Ω`),
smooth-in-`ζ` holomorphic Leray supports `P_k` on `(D k, frontier (D k))`, and boundary kernels
`Kbdy_k` uniformly `L¹(σ_k)`-bounded by `K₁` such that for every `∂̄`-closed `(0, 1)`-form `f` on
`closure Ω`, the Henkin solution operator solves `∂̄_0 u = f` on `D k` and the boundary operator is
`ℝ`-differentiable on `D k` with Hardy–Littlewood gradient bound
`‖fderiv ℝ (henkinBoundaryOp ...) z‖ ≤ K₂ * dolbeaultSupNormOn (closure Ω) f *
infDist z (frontier (D k)) ^ (-(1 - α))`. -/
def IsExhaustionHolderKernelAt {m : ℕ}
    (Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))) (α : ℝ) : Prop :=
  ∃ (K₁ K₂ : ℝ)
    (D : ℕ → Set (EuclideanSpace ℂ (Fin (m + 2))))
    (σ : ℕ → Measure (EuclideanSpace ℂ (Fin (m + 2))))
    (ν : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)))
    (P : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) →
      EuclideanSpace ℂ (Fin (m + 2)))
    (Kbdy : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) →
      EuclideanSpace ℂ (Fin (m + 2)) →L[ℂ] EuclideanSpace ℂ (Fin (m + 2))),
    0 ≤ K₁ ∧ 0 ≤ K₂ ∧ (∀ k, HasPiecewiseC1Boundary (D k) (σ k) (ν k)) ∧
    (∀ k, IsPseudoconvex (D k)) ∧ (∀ k, closure (D k) ⊆ Ω) ∧ Monotone D ∧ (⋃ k, D k) = Ω ∧
    (∀ k, IsHolomorphicLeraySupport (D k) (frontier (D k)) (P k)) ∧
    (∀ k, ∀ z ∈ D k, ContDiffOn ℝ ∞ (fun ζ ↦ P k ζ z) {ζ | lerayDenominator (P k) ζ z ≠ 0}) ∧
    (∀ k, ∀ z ∈ D k, Integrable (fun ζ ↦ ‖Kbdy k z ζ‖) (σ k)) ∧
    (∀ k, ∀ z ∈ D k, (∫ ζ, ‖Kbdy k z ζ‖ ∂(σ k)) ≤ K₁) ∧
    (∀ k, ∀ f : DolbeaultForm (m + 2) 1, IsClosedDolbeaultFormOnClosure Ω f →
      IsDbar0SolutionOn (D k) f
        (henkinSolutionOp (D k) (σ k) (ν k) (bochnerMartinelliVolumeKernel (m + 2)) (Kbdy k)
          (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ)))) ∧
    ∀ k, ∀ f : DolbeaultForm (m + 2) 1, IsClosedDolbeaultFormOnClosure Ω f →
      DifferentiableOn ℝ (henkinBoundaryOp (D k) (σ k) (ν k) (Kbdy k)
        (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ))) (D k) ∧
      ∀ z ∈ D k, ‖fderiv ℝ (henkinBoundaryOp (D k) (σ k) (ν k) (Kbdy k)
          (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ))) z‖ ≤
        K₂ * dolbeaultSupNormOn (closure Ω) f * infDist z (frontier (D k)) ^ (-(1 - α))

/-- Explicit unfolding of `Complex.IsExhaustionHolderKernelAt`. -/
theorem isExhaustionHolderKernelAt_def {m : ℕ}
    (Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))) (α : ℝ) :
    IsExhaustionHolderKernelAt Ω α =
      ∃ (K₁ K₂ : ℝ)
        (D : ℕ → Set (EuclideanSpace ℂ (Fin (m + 2))))
        (σ : ℕ → Measure (EuclideanSpace ℂ (Fin (m + 2))))
        (ν : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)))
        (P : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) →
          EuclideanSpace ℂ (Fin (m + 2)))
        (Kbdy : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) →
          EuclideanSpace ℂ (Fin (m + 2)) →L[ℂ] EuclideanSpace ℂ (Fin (m + 2))),
        0 ≤ K₁ ∧ 0 ≤ K₂ ∧ (∀ k, HasPiecewiseC1Boundary (D k) (σ k) (ν k)) ∧
        (∀ k, IsPseudoconvex (D k)) ∧ (∀ k, closure (D k) ⊆ Ω) ∧ Monotone D ∧ (⋃ k, D k) = Ω ∧
        (∀ k, IsHolomorphicLeraySupport (D k) (frontier (D k)) (P k)) ∧
        (∀ k, ∀ z ∈ D k,
          ContDiffOn ℝ ∞ (fun ζ ↦ P k ζ z) {ζ | lerayDenominator (P k) ζ z ≠ 0}) ∧
        (∀ k, ∀ z ∈ D k, Integrable (fun ζ ↦ ‖Kbdy k z ζ‖) (σ k)) ∧
        (∀ k, ∀ z ∈ D k, (∫ ζ, ‖Kbdy k z ζ‖ ∂(σ k)) ≤ K₁) ∧
        (∀ k, ∀ f : DolbeaultForm (m + 2) 1, IsClosedDolbeaultFormOnClosure Ω f →
          IsDbar0SolutionOn (D k) f
            (henkinSolutionOp (D k) (σ k) (ν k) (bochnerMartinelliVolumeKernel (m + 2)) (Kbdy k)
              (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ)))) ∧
        ∀ k, ∀ f : DolbeaultForm (m + 2) 1, IsClosedDolbeaultFormOnClosure Ω f →
          DifferentiableOn ℝ (henkinBoundaryOp (D k) (σ k) (ν k) (Kbdy k)
            (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ))) (D k) ∧
          ∀ z ∈ D k, ‖fderiv ℝ (henkinBoundaryOp (D k) (σ k) (ν k) (Kbdy k)
              (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ))) z‖ ≤
            K₂ * dolbeaultSupNormOn (closure Ω) f * infDist z (frontier (D k)) ^ (-(1 - α)) := rfl

/-- Characterization of `IsExhaustionHolderKernelAt`. -/
@[simp, grind =]
theorem isExhaustionHolderKernelAt_iff {m : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {α : ℝ} :
    IsExhaustionHolderKernelAt Ω α ↔
      ∃ (K₁ K₂ : ℝ)
        (D : ℕ → Set (EuclideanSpace ℂ (Fin (m + 2))))
        (σ : ℕ → Measure (EuclideanSpace ℂ (Fin (m + 2))))
        (ν : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)))
        (P : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) →
          EuclideanSpace ℂ (Fin (m + 2)))
        (Kbdy : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) →
          EuclideanSpace ℂ (Fin (m + 2)) →L[ℂ] EuclideanSpace ℂ (Fin (m + 2))),
        0 ≤ K₁ ∧ 0 ≤ K₂ ∧ (∀ k, HasPiecewiseC1Boundary (D k) (σ k) (ν k)) ∧
        (∀ k, IsPseudoconvex (D k)) ∧ (∀ k, closure (D k) ⊆ Ω) ∧ Monotone D ∧ (⋃ k, D k) = Ω ∧
        (∀ k, IsHolomorphicLeraySupport (D k) (frontier (D k)) (P k)) ∧
        (∀ k, ∀ z ∈ D k,
          ContDiffOn ℝ ∞ (fun ζ ↦ P k ζ z) {ζ | lerayDenominator (P k) ζ z ≠ 0}) ∧
        (∀ k, ∀ z ∈ D k, Integrable (fun ζ ↦ ‖Kbdy k z ζ‖) (σ k)) ∧
        (∀ k, ∀ z ∈ D k, (∫ ζ, ‖Kbdy k z ζ‖ ∂(σ k)) ≤ K₁) ∧
        (∀ k, ∀ f : DolbeaultForm (m + 2) 1, IsClosedDolbeaultFormOnClosure Ω f →
          IsDbar0SolutionOn (D k) f
            (henkinSolutionOp (D k) (σ k) (ν k) (bochnerMartinelliVolumeKernel (m + 2)) (Kbdy k)
              (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ)))) ∧
        ∀ k, ∀ f : DolbeaultForm (m + 2) 1, IsClosedDolbeaultFormOnClosure Ω f →
          DifferentiableOn ℝ (henkinBoundaryOp (D k) (σ k) (ν k) (Kbdy k)
            (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ))) (D k) ∧
          ∀ z ∈ D k, ‖fderiv ℝ (henkinBoundaryOp (D k) (σ k) (ν k) (Kbdy k)
              (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ))) z‖ ≤
            K₂ * dolbeaultSupNormOn (closure Ω) f * infDist z (frontier (D k)) ^ (-(1 - α)) :=
  Iff.rfl

end ExhaustionKernelInterface

/-! ### standard Lean axioms Dimension-One Cauchy–Pompeiu Hölder & $L^\infty$ Realization -/

section Dim1HolderRealization

private lemma integrable_sub_inv_smul_of_bdd_support {g : ℂ → ℂ} {R M : ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hsupp : Function.support g ⊆ closedBall (0 : ℂ) R)
    (hM : ∀ ζ, ‖g ζ‖ ≤ M) (w : ℂ) :
    Integrable (fun ζ : ℂ ↦ (w - ζ)⁻¹ • g ζ) volume :=
  TauCeti.integrable_sub_inv_smul_of_memLp (p := ⊤) (q := 1) (by norm_num)
    (memLp_top_of_bound hg_meas M (Filter.Eventually.of_forall hM)) hsupp w

/-- Uniform `γ`-Hölder estimate for the planar Cauchy transform of bounded measurable data
supported in `closedBall 0 R`, for every `0 < γ < 1`. -/
private lemma norm_cauchyTransform_sub_le_rpow {g : ℂ → ℂ} {R M γ : ℝ}
    (hR : 0 < R) (hM_nn : 0 ≤ M) (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hg_meas : AEStronglyMeasurable g volume) (hsupp : Function.support g ⊆ closedBall (0 : ℂ) R)
    (hM : ∀ ζ, ‖g ζ‖ ≤ M) {x y : ℂ} (hx : x ∈ closedBall (0 : ℂ) R)
    (hy : y ∈ closedBall (0 : ℂ) R) :
    ‖TauCeti.cauchyTransform g x - TauCeti.cauchyTransform g y‖ ≤
      ((10 + 4 / (1 - γ)) * (2 * R) ^ (1 - γ)) * M * ‖x - y‖ ^ γ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [Real.zero_rpow hγ_pos.ne']
  set d : ℝ := ‖x - y‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hd_le_2R : d ≤ 2 * R := by
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
    exact (norm_sub_le x y).trans (by linarith)
  have h1mγ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt1
  have hdiff_eq : TauCeti.cauchyTransform g x - TauCeti.cauchyTransform g y =
      (Real.pi : ℂ)⁻¹ • ∫ ζ in closedBall (0 : ℂ) R, ((x - ζ)⁻¹ - (y - ζ)⁻¹) • g ζ := by
    let Rnn : ℝ≥0 := ⟨R, hR.le⟩
    rw [TauCeti.cauchyTransform_eq_integral_closedBall (r := Rnn) hsupp x,
      TauCeti.cauchyTransform_eq_integral_closedBall (r := Rnn) hsupp y, ← smul_sub]
    congr 1
    rw [← integral_sub
      (integrable_sub_inv_smul_of_bdd_support hg_meas hsupp hM x).integrableOn
      (integrable_sub_inv_smul_of_bdd_support hg_meas hsupp hM y).integrableOn]
    refine setIntegral_congr_fun measurableSet_closedBall fun ζ _ ↦ ?_
    simp only [smul_eq_mul]; ring
  have hint_ker : IntegrableOn (fun ζ : ℂ ↦ ‖(x - ζ)⁻¹ - (y - ζ)⁻¹‖) (closedBall (0 : ℂ) R) :=
    (((Complex.locallyIntegrable_sub_inv x).integrableOn_isCompact (isCompact_closedBall 0 R)).sub
      ((Complex.locallyIntegrable_sub_inv y).integrableOn_isCompact
        (isCompact_closedBall 0 R))).norm
  have hnorm_le_ker : ‖TauCeti.cauchyTransform g x - TauCeti.cauchyTransform g y‖ ≤
      Real.pi⁻¹ * (M * ∫ ζ in closedBall (0 : ℂ) R, ‖(x - ζ)⁻¹ - (y - ζ)⁻¹‖) := by
    rw [hdiff_eq, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint_ker.const_mul M)
      (Filter.Eventually.of_forall fun ζ ↦ ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM ζ) (norm_nonneg _)
  let A : Set ℂ := closedBall (0 : ℂ) R ∩ closedBall x (2 * d)
  let B : Set ℂ := closedBall (0 : ℂ) R \ closedBall x (2 * d)
  have hA_meas : MeasurableSet A := measurableSet_closedBall.inter measurableSet_closedBall
  have hB_meas : MeasurableSet B := measurableSet_closedBall.diff measurableSet_closedBall
  have hAB_union : closedBall (0 : ℂ) R = A ∪ B := (inter_union_sdiff _ _).symm
  have hAB_disj : Disjoint A B := disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hsplit : (∫ ζ in closedBall (0 : ℂ) R, ‖(x - ζ)⁻¹ - (y - ζ)⁻¹‖) =
      (∫ ζ in A, ‖(x - ζ)⁻¹ - (y - ζ)⁻¹‖) + ∫ ζ in B, ‖(x - ζ)⁻¹ - (y - ζ)⁻¹‖ := by
    rw [hAB_union, setIntegral_union hAB_disj hB_meas (hint_ker.mono_set inter_subset_left)
      (hint_ker.mono_set Set.sdiff_subset)]
  have hint_A : (∫ ζ in A, ‖(x - ζ)⁻¹ - (y - ζ)⁻¹‖) ≤
      10 * Real.pi * (2 * R) ^ (1 - γ) * d ^ γ := by
    have hix : IntegrableOn (fun ζ : ℂ ↦ ‖ζ - x‖⁻¹) (closedBall x (2 * d)) := by
      simpa only [IntegrableOn, norm_inv, norm_sub_rev] using
        ((Complex.locallyIntegrable_sub_inv x).integrableOn_isCompact
          (isCompact_closedBall x (2 * d))).norm
    have hiy : IntegrableOn (fun ζ : ℂ ↦ ‖ζ - y‖⁻¹) (closedBall y (3 * d)) := by
      simpa only [IntegrableOn, norm_inv, norm_sub_rev] using
        ((Complex.locallyIntegrable_sub_inv y).integrableOn_isCompact
          (isCompact_closedBall y (3 * d))).norm
    have hA_sub_x : A ⊆ closedBall x (2 * d) := inter_subset_right
    have hA_sub_y : A ⊆ closedBall y (3 * d) := fun ζ hζ ↦ by
      rw [mem_closedBall, dist_eq_norm]
      have h1 : ‖ζ - x‖ ≤ 2 * d := by simpa [mem_closedBall, dist_eq_norm] using hζ.2
      calc ‖ζ - y‖ = ‖(ζ - x) + (x - y)‖ := by ring_nf
        _ ≤ ‖ζ - x‖ + ‖x - y‖ := norm_add_le _ _
        _ ≤ 2 * d + d := by linarith
        _ = 3 * d := by ring
    have hstep1 : (∫ ζ in A, ‖(x - ζ)⁻¹ - (y - ζ)⁻¹‖) ≤
        (∫ ζ in A, ‖ζ - x‖⁻¹) + ∫ ζ in A, ‖ζ - y‖⁻¹ := by
      rw [← integral_add (hix.mono_set hA_sub_x) (hiy.mono_set hA_sub_y)]
      refine setIntegral_mono_on (hint_ker.mono_set inter_subset_left)
        ((hix.mono_set hA_sub_x).add (hiy.mono_set hA_sub_y)) hA_meas fun ζ _ ↦ ?_
      calc ‖(x - ζ)⁻¹ - (y - ζ)⁻¹‖ ≤ ‖(x - ζ)⁻¹‖ + ‖(y - ζ)⁻¹‖ := norm_sub_le _ _
        _ = ‖ζ - x‖⁻¹ + ‖ζ - y‖⁻¹ := by rw [norm_inv, norm_inv, norm_sub_rev x ζ, norm_sub_rev y ζ]
    have h1 : (∫ ζ in A, ‖ζ - x‖⁻¹) ≤ 4 * Real.pi * d := by
      calc (∫ ζ in A, ‖ζ - x‖⁻¹) ≤ ∫ ζ in closedBall x (2 * d), ‖ζ - x‖⁻¹ :=
            setIntegral_mono_set hix (Filter.Eventually.of_forall fun _ ↦ by positivity)
              hA_sub_x.eventuallySubset
        _ = 2 * Real.pi * (2 * d) := TauCeti.integral_norm_sub_inv_closedBall (by positivity) x
        _ = 4 * Real.pi * d := by ring
    have h2 : (∫ ζ in A, ‖ζ - y‖⁻¹) ≤ 6 * Real.pi * d := by
      calc (∫ ζ in A, ‖ζ - y‖⁻¹) ≤ ∫ ζ in closedBall y (3 * d), ‖ζ - y‖⁻¹ :=
            setIntegral_mono_set hiy (Filter.Eventually.of_forall fun _ ↦ by positivity)
              hA_sub_y.eventuallySubset
        _ = 2 * Real.pi * (3 * d) := TauCeti.integral_norm_sub_inv_closedBall (by positivity) y
        _ = 6 * Real.pi * d := by ring
    have hd_rpow : d ≤ (2 * R) ^ (1 - γ) * d ^ γ :=
      calc d = d ^ (1 - γ) * d ^ γ := by rw [← Real.rpow_add hd_pos]; simp
        _ ≤ (2 * R) ^ (1 - γ) * d ^ γ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hd_pos.le hd_le_2R h1mγ_pos.le) (Real.rpow_nonneg hd_pos.le _)
    calc (∫ ζ in A, ‖(x - ζ)⁻¹ - (y - ζ)⁻¹‖) ≤ 10 * Real.pi * d := by linarith
      _ ≤ 10 * Real.pi * ((2 * R) ^ (1 - γ) * d ^ γ) :=
          mul_le_mul_of_nonneg_left hd_rpow (by positivity)
      _ = 10 * Real.pi * (2 * R) ^ (1 - γ) * d ^ γ := by ring
  have hint_B : (∫ ζ in B, ‖(x - ζ)⁻¹ - (y - ζ)⁻¹‖) ≤
      (4 * Real.pi / (1 - γ)) * (2 * R) ^ (1 - γ) * d ^ γ := by
    have hB_sub : B ⊆ closedBall x (2 * R) := fun ζ hζ ↦ by
      rw [mem_closedBall, dist_eq_norm]
      have hζR : ‖ζ‖ ≤ R := mem_closedBall_zero_iff.mp hζ.1
      have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
      exact (norm_sub_le ζ x).trans (by linarith)
    have hs_gt : -(Module.finrank ℝ ℂ : ℝ) < -(1 + γ) := by
      rw [Complex.finrank_real_complex]; norm_num; linarith
    have hint_rpow_ball : IntegrableOn (fun ζ : ℂ ↦ ‖x - ζ‖ ^ (-(1 + γ))) (ball x (2 * R)) :=
      TauCeti.integrableOn_norm_sub_rpow_ball hs_gt x
    have hint_rpow_cl : IntegrableOn (fun ζ : ℂ ↦ ‖x - ζ‖ ^ (-(1 + γ))) (closedBall x (2 * R)) := by
      simpa only [IntegrableOn, Measure.restrict_congr_set
        (volume.addHaar_closedBall_ae_eq_ball x (2 * R))] using hint_rpow_ball
    have hpt : ∀ ζ ∈ B, ‖(x - ζ)⁻¹ - (y - ζ)⁻¹‖ ≤ 2 * d ^ γ * ‖x - ζ‖ ^ (-(1 + γ)) := by
      intro ζ hζ
      have hgt : 2 * d < ‖ζ - x‖ := by
        simpa only [mem_closedBall, dist_eq_norm, not_le] using hζ.2
      have hzx_pos : 0 < ‖ζ - x‖ := by linarith
      have hzy_ge : ‖ζ - x‖ / 2 ≤ ‖ζ - y‖ := by
        have htri : ‖ζ - x‖ ≤ ‖ζ - y‖ + ‖y - x‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (ζ - y) (y - x)
        rw [norm_sub_rev y x] at htri
        linarith
      have hzy_pos : 0 < ‖ζ - y‖ := by linarith
      have hxz_ne : x - ζ ≠ 0 := sub_ne_zero.mpr (fun h ↦ by simp [h] at hzx_pos)
      have hyz_ne : y - ζ ≠ 0 := sub_ne_zero.mpr (fun h ↦ by simp [h] at hzy_pos)
      have halg : (x - ζ)⁻¹ - (y - ζ)⁻¹ = (y - x) / ((x - ζ) * (y - ζ)) := by
        field_simp [hxz_ne, hyz_ne]; ring
      have hnorm_alg : ‖(x - ζ)⁻¹ - (y - ζ)⁻¹‖ = d / (‖ζ - x‖ * ‖ζ - y‖) := by
        rw [halg, norm_div, norm_mul, norm_sub_rev y x, norm_sub_rev x ζ, norm_sub_rev y ζ]
      have hle_sq : d / (‖ζ - x‖ * ‖ζ - y‖) ≤ 2 * (d / ‖ζ - x‖) * ‖ζ - x‖⁻¹ := by
        have hden : ‖ζ - x‖ * (‖ζ - x‖ / 2) ≤ ‖ζ - x‖ * ‖ζ - y‖ :=
          mul_le_mul_of_nonneg_left hzy_ge hzx_pos.le
        have hstep := div_le_div_of_nonneg_left hd_pos.le (by positivity) hden
        refine hstep.trans_eq ?_
        field_simp [hzx_pos.ne']
      have hratio_le : d / ‖ζ - x‖ ≤ 1 := (div_le_one hzx_pos).mpr (by linarith)
      have hratio_pow : d / ‖ζ - x‖ ≤ (d / ‖ζ - x‖) ^ γ := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge (div_pos hd_pos hzx_pos) hratio_le hγ_lt1.le
      calc ‖(x - ζ)⁻¹ - (y - ζ)⁻¹‖ = d / (‖ζ - x‖ * ‖ζ - y‖) := hnorm_alg
        _ ≤ 2 * (d / ‖ζ - x‖) * ‖ζ - x‖⁻¹ := hle_sq
        _ ≤ 2 * (d / ‖ζ - x‖) ^ γ * ‖ζ - x‖⁻¹ := by gcongr
        _ = 2 * d ^ γ * ‖x - ζ‖ ^ (-(1 + γ)) := by
            rw [Real.div_rpow hd_pos.le hzx_pos.le, norm_sub_rev x ζ,
              Real.rpow_neg hzx_pos.le, Real.rpow_add hzx_pos, Real.rpow_one, mul_inv]
            ring
    have hval : (∫ ζ in closedBall x (2 * R), ‖x - ζ‖ ^ (-(1 + γ))) =
        2 * Real.pi * ((2 * R) ^ (1 - γ) / (1 - γ)) := by
      rw [Measure.restrict_congr_set (volume.addHaar_closedBall_ae_eq_ball x (2 * R))]
      have h := TauCeti.integral_norm_sub_rpow_ball (mu := volume) hs_gt
        (by positivity : 0 ≤ 2 * R) x
      norm_num [Complex.finrank_real_complex, measureReal_def, Complex.volume_ball] at h
      simpa only [show -γ + -1 = -(1 + γ) by ring, show (2 : ℝ) + -(1 + γ) = 1 - γ by ring] using h
    calc (∫ ζ in B, ‖(x - ζ)⁻¹ - (y - ζ)⁻¹‖) ≤
        ∫ ζ in B, 2 * d ^ γ * ‖x - ζ‖ ^ (-(1 + γ)) :=
          setIntegral_mono_on (hint_ker.mono_set Set.sdiff_subset)
            ((hint_rpow_cl.mono_set hB_sub).const_mul (2 * d ^ γ)) hB_meas hpt
      _ = 2 * d ^ γ * ∫ ζ in B, ‖x - ζ‖ ^ (-(1 + γ)) := integral_const_mul _ _
      _ ≤ 2 * d ^ γ * ∫ ζ in closedBall x (2 * R), ‖x - ζ‖ ^ (-(1 + γ)) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_rpow_cl
            (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hB_sub.eventuallySubset) (by positivity)
      _ = 2 * d ^ γ * (2 * Real.pi * ((2 * R) ^ (1 - γ) / (1 - γ))) := by rw [hval]
      _ = (4 * Real.pi / (1 - γ)) * (2 * R) ^ (1 - γ) * d ^ γ := by ring
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  calc ‖TauCeti.cauchyTransform g x - TauCeti.cauchyTransform g y‖ ≤
      Real.pi⁻¹ * (M * ((10 * Real.pi * (2 * R) ^ (1 - γ) * d ^ γ) +
        ((4 * Real.pi / (1 - γ)) * (2 * R) ^ (1 - γ) * d ^ γ))) := by
        refine hnorm_le_ker.trans ?_
        rw [hsplit]
        gcongr
    _ = ((10 + 4 / (1 - γ)) * (2 * R) ^ (1 - γ)) * M * d ^ γ := by
        field_simp [hpi_ne, h1mγ_pos.ne']

/-- **Unconditional One-Dimensional Realization of `HasSuboptimalHolderDbarEstimate`** (in Lean with
standard axioms):
every bounded open domain `Ω ⊆ ℂ^1` unconditionally satisfies `HasSuboptimalHolderDbarEstimate Ω Δ`
for every `1 ≤ Δ`, witnessed by the planar Cauchy–Pompeiu transform `TauCeti.cauchyTransform`. -/
theorem hasSuboptimalHolderDbarEstimate_fin1_of_isOpen_isBounded
    {Ω : Set (EuclideanSpace ℂ (Fin 1))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {Δ : ℝ} (hΔ : 1 ≤ Δ) : HasSuboptimalHolderDbarEstimate Ω Δ := by
  let proj0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) 0
  let emb0 : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single 0 1)
  have hproj_emb : ∀ w : ℂ, proj0 (emb0 w) = w := fun w ↦ by simp [proj0, emb0]
  have hemb_proj : ∀ z : EuclideanSpace ℂ (Fin 1), emb0 (proj0 z) = z := fun z ↦ by
    ext j; fin_cases j; simp [proj0, emb0]
  have hnorm_proj : ∀ z : EuclideanSpace ℂ (Fin 1), ‖proj0 z‖ = ‖z‖ := fun z ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [proj0]
  have hdist_proj : ∀ x y : EuclideanSpace ℂ (Fin 1), dist (proj0 x) (proj0 y) = dist x y :=
    fun x y ↦ by rw [dist_eq_norm, dist_eq_norm, ← map_sub, hnorm_proj]
  obtain ⟨R₀, hR₀_sub⟩ := hΩ_bdd.subset_ball (0 : EuclideanSpace ℂ (Fin 1))
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  let U : Set ℂ := emb0 ⁻¹' Ω
  have hU_open : IsOpen U := hΩ_open.preimage emb0.continuous
  have hU_sub : U ⊆ closedBall (0 : ℂ) R := fun w hw ↦ by
    rw [mem_closedBall_zero_iff]
    have hlt : ‖emb0 w‖ < R₀ := mem_ball_zero_iff.mp (hR₀_sub hw)
    rw [← hnorm_proj (emb0 w), hproj_emb w] at hlt
    linarith [le_max_left R₀ 0]
  have hmemU : ∀ {z : EuclideanSpace ℂ (Fin 1)}, z ∈ Ω → proj0 z ∈ U := fun {z} hz ↦ by
    change emb0 (proj0 z) ∈ Ω; rwa [hemb_proj]
  intro δ hδ
  let γ : ℝ≥0 := Real.toNNReal (1 / Δ - δ)
  let K_hold : ℝ := if (γ : ℝ) < 1 then (10 + 4 / (1 - (γ : ℝ))) * (2 * R) ^ (1 - (γ : ℝ)) else 0
  let C : ℝ := max (8 * R) K_hold + 2
  have hC_pos : 0 < C := by positivity
  have h8R_le : 8 * R ≤ C := (le_max_left _ K_hold).trans (le_add_of_nonneg_right (by norm_num))
  have hK_le : K_hold ≤ C := (le_max_right _ K_hold).trans (le_add_of_nonneg_right (by norm_num))
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  let M_f : ℝ := dolbeaultSupNormOn (closure Ω) f
  have hMf_nn : 0 ≤ M_f := dolbeaultSupNormOn_nonneg (closure Ω) f
  have hpt_norm : ∀ z : EuclideanSpace ℂ (Fin 1),
      dolbeaultPointwiseNorm f z = ‖f (singleOrderEmb 0) z‖ := fun z ↦ by
    rw [dolbeaultPointwiseNorm_def]
    have huniv : (Finset.univ : Finset (Fin 1 ↪o Fin 1)) = {singleOrderEmb 0} := by
      ext I; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact (singleOrderEmb_apply_zero I).symm.trans (by rw [Fin.eq_zero (I 0)])
    rw [huniv, Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)]
  have hf_le : ∀ z ∈ Ω, ‖f (singleOrderEmb 0) z‖ ≤ M_f := fun z hz ↦ by
    rw [← hpt_norm z]
    exact dolbeaultPointwiseNorm_le_dolbeaultSupNormOn (hf.bddAbove_closure hΩ_bdd)
      (subset_closure hz)
  let f₀ : ℂ → ℂ := fun w ↦ f (singleOrderEmb 0) (emb0 w)
  have hf₀_c1 : ContDiffOn ℝ 1 f₀ U :=
    (hf.toDomain.1 (singleOrderEmb 0)).comp (emb0.restrictScalars ℝ).contDiff.contDiffOn
      (fun _ hw ↦ hw)
  have hf₀_bdd : ∀ w ∈ U, ‖f₀ w‖ ≤ M_f := fun w hw ↦ hf_le (emb0 w) hw
  let g : ℂ → ℂ := U.indicator f₀
  have hg_meas : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
      (hf₀_c1.continuousOn.aestronglyMeasurable hU_open.measurableSet)
  have hg_supp : Function.support g ⊆ closedBall (0 : ℂ) R :=
    support_indicator_subset.trans hU_sub
  have hg_bdd : ∀ ζ, ‖g ζ‖ ≤ M_f := fun ζ ↦ by
    dsimp only [g]; by_cases hζ : ζ ∈ U
    · rw [indicator_of_mem hζ]; exact hf₀_bdd ζ hζ
    · rw [indicator_of_notMem hζ, norm_zero]; exact hMf_nn
  have hg_int : Integrable g volume := by
    have hbound_int : Integrable ((closedBall (0 : ℂ) R).indicator fun _ ↦ M_f) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))
    refine hbound_int.mono' hg_meas (Filter.Eventually.of_forall fun ζ ↦ ?_)
    by_cases hζ : ζ ∈ closedBall (0 : ℂ) R
    · rw [indicator_of_mem hζ]; exact hg_bdd ζ
    · rw [indicator_of_notMem hζ, Function.notMem_support.mp fun hm ↦ hζ (hg_supp hm), norm_zero]
  let u : EuclideanSpace ℂ (Fin 1) → ℂ := fun z ↦ TauCeti.cauchyTransform g (proj0 z)
  have hu_sol : IsDbar0SolutionOn Ω f u := by
    refine ⟨fun z hz ↦ ?_, fun I z hz ↦ ?_⟩
    · have hd := (cauchyTransform_indicator_solves_dbar hU_open hf₀_c1 hg_int (hmemU hz)).1
      exact (hd.comp z (proj0.restrictScalars ℝ).differentiableAt).differentiableWithinAt
    · obtain ⟨hd, hbar⟩ := cauchyTransform_indicator_solves_dbar hU_open hf₀_c1 hg_int (hmemU hz)
      have hI0 : I 0 = 0 := Fin.eq_zero (I 0)
      have hI_eq : I = singleOrderEmb 0 := (singleOrderEmb_apply_zero I).symm.trans (by rw [hI0])
      rw [hI_eq, dbar0_apply, singleOrderEmb_apply, dbarCoord_def]
      have hfd : fderiv ℝ u z = (fderiv ℝ (TauCeti.cauchyTransform g) (proj0 z)).comp
          (proj0.restrictScalars ℝ) :=
        (hd.hasFDerivAt.comp z (proj0.restrictScalars ℝ).hasFDerivAt).fderiv
      have h1 : (proj0.restrictScalars ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) = 1 := by
        simp [proj0]
      have hI : (proj0.restrictScalars ℝ) (Complex.I •
          (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))) = Complex.I := by
        change proj0 (Complex.I • (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))) = Complex.I
        rw [map_smul]; simp [proj0]
      rw [TauCeti.conjWirtingerDeriv_apply, hfd, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, h1, hI]
      have hbar' : (2 : ℂ)⁻¹ • (fderiv ℝ (TauCeti.cauchyTransform g) (proj0 z) 1 +
          Complex.I • fderiv ℝ (TauCeti.cauchyTransform g) (proj0 z) Complex.I) = f₀ (proj0 z) := by
        simpa only [TauCeti.conjWirtingerDeriv_apply, smul_eq_mul, mul_one] using hbar
      rw [hbar']; dsimp only [f₀]; rw [hemb_proj z]
  have hu_4R : ∀ z ∈ Ω, ‖u z‖ ≤ 4 * R * M_f := fun z hz ↦ by
    have h1 := TauCeti.norm_pi_inv_smul_integral_sub_inv_smul_le hR_pos.le hR_pos.le hg_supp hg_bdd
      (hU_sub (hmemU hz))
    dsimp only [u]; rw [TauCeti.cauchyTransform_apply]; linarith
  have hu_C : ∀ z ∈ Ω, ‖u z‖ ≤ C * M_f := fun z hz ↦
    (hu_4R z hz).trans (by nlinarith [mul_le_mul_of_nonneg_right h8R_le hMf_nn])
  refine ⟨u, hu_sol, ⟨C * M_f, by rintro _ ⟨z, hz, rfl⟩; exact hu_C z hz⟩,
    scalarSupNormOn_le (by positivity) hu_C, ?_⟩
  rcases le_or_gt (1 / Δ - δ) 0 with hnonpos | hpos
  · change HolderOnWith (Real.toNNReal (C * M_f)) γ u Ω
    dsimp only [γ]; rw [Real.toNNReal_of_nonpos hnonpos]
    intro x hx y hy
    rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, edist_dist,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal (C * M_f) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm]
    calc ‖u x - u y‖ ≤ ‖u x‖ + ‖u y‖ := norm_sub_le _ _
      _ ≤ 4 * R * M_f + 4 * R * M_f := add_le_add (hu_4R x hx) (hu_4R y hy)
      _ ≤ C * M_f := by nlinarith [mul_le_mul_of_nonneg_right h8R_le hMf_nn]
  · have hγ_coe : (γ : ℝ) = 1 / Δ - δ := Real.coe_toNNReal _ hpos.le
    have hγ_pos : 0 < (γ : ℝ) := hγ_coe ▸ hpos
    have hγ_lt1 : (γ : ℝ) < 1 := by
      rw [hγ_coe]; linarith [div_le_one_of_le₀ hΔ (by positivity)]
    have hK_eq : K_hold = (10 + 4 / (1 - (γ : ℝ))) * (2 * R) ^ (1 - (γ : ℝ)) := by
      simp [K_hold, hγ_lt1]
    change HolderOnWith (Real.toNNReal (C * M_f)) γ u Ω
    intro x hx y hy
    have hdist_le : dist (u x) (u y) ≤ C * M_f * dist x y ^ (γ : ℝ) := by
      rw [dist_eq_norm]
      have h1 := norm_cauchyTransform_sub_le_rpow hR_pos hMf_nn hγ_pos hγ_lt1 hg_meas hg_supp
        hg_bdd (hU_sub (hmemU hx)) (hU_sub (hmemU hy))
      rw [← dist_eq_norm (proj0 x) (proj0 y), hdist_proj x y, ← hK_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK_le hMf_nn) (Real.rpow_nonneg dist_nonneg _))
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal (C * M_f) (by positivity), ENNReal.ofReal_rpow_of_nonneg dist_nonneg
        γ.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hdist_le

/-- **Unconditional One-Dimensional Realization of `HasSupNormDbarEstimate`** (in Lean with standard
axioms):
every bounded open domain `Ω ⊆ ℂ^1` unconditionally satisfies `HasSupNormDbarEstimate Ω`. -/
theorem hasSupNormDbarEstimate_fin1_of_isOpen_isBounded
    {Ω : Set (EuclideanSpace ℂ (Fin 1))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    HasSupNormDbarEstimate Ω :=
  hasSupNormDbarEstimate_of_hasSuboptimalHolderDbarEstimate
    (hasSuboptimalHolderDbarEstimate_fin1_of_isOpen_isBounded hΩ_open hΩ_bdd le_rfl)

/-- **Concrete (under standard Lean axioms) base-case witness**: the unit disc `ball 0 1 ⊆ ℂ^1`
satisfies
`HasSuboptimalHolderDbarEstimate` at `Δ = 2`. -/
theorem hasSuboptimalHolderDbarEstimate_unitDisc_fin1 :
    HasSuboptimalHolderDbarEstimate (ball (0 : EuclideanSpace ℂ (Fin 1)) 1) 2 :=
  hasSuboptimalHolderDbarEstimate_fin1_of_isOpen_isBounded isOpen_ball isBounded_ball (by norm_num)

/-- **Concrete (under standard Lean axioms) base-case witness**: the unit disc `ball 0 1 ⊆ ℂ^1`
satisfies
`HasSupNormDbarEstimate`. -/
theorem hasSupNormDbarEstimate_unitDisc_fin1 :
    HasSupNormDbarEstimate (ball (0 : EuclideanSpace ℂ (Fin 1)) 1) :=
  hasSupNormDbarEstimate_fin1_of_isOpen_isBounded isOpen_ball isBounded_ball

end Dim1HolderRealization

/-! ### standard Lean axioms Unbounded-Domain Sharpness Obstructions -/

section UnboundedDomainObstructions

/-- **Sharpness Obstruction (Necessity of Boundedness for `HasSupNormDbarEstimate`)** (in Lean with
standard axioms):
for every `n : ℕ`, the unbounded pseudoconvex space `univ ⊆ EuclideanSpace ℂ (Fin (n + 1))` fails
`HasSupNormDbarEstimate`, witnessed by `d(conj z_0)` and Liouville's theorem. -/
theorem not_hasSupNormDbarEstimate_univ (n : ℕ) :
    ¬ HasSupNormDbarEstimate (univ : Set (EuclideanSpace ℂ (Fin (n + 1)))) := by
  rintro ⟨_, _, hsol⟩
  let e₀ : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single 0 1
  let L_conj : EuclideanSpace ℂ (Fin (n + 1)) →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (0 : Fin (n + 1))).restrictScalars ℝ)
  obtain ⟨u, ⟨hu_diff, hu_dbar⟩, hu_bdd, _⟩ := hsol (dbar0 L_conj)
    (isClosedDolbeaultFormOnClosure_dbar0_of_contDiff _ L_conj.contDiff)
  let M : ℝ := max (scalarSupNormOn univ u) 0
  have hu_le : ∀ z : EuclideanSpace ℂ (Fin (n + 1)), ‖u z‖ ≤ M := fun z ↦
    (norm_le_scalarSupNormOn hu_bdd (mem_univ z)).trans (le_max_left _ _)
  let ι : ℂ →L[ℂ] EuclideanSpace ℂ (Fin (n + 1)) := (ContinuousLinearMap.id ℂ ℂ).smulRight e₀
  let h : ℂ → ℂ := fun ζ ↦ u (ι ζ) - starRingEnd ℂ ζ
  have hh_holo : Differentiable ℂ h := fun ζ ↦ by
    have hu_at : DifferentiableAt ℝ u (ι ζ) :=
      (hu_diff (ι ζ) (mem_univ _)).differentiableAt Filter.univ_mem
    have huι_at : DifferentiableAt ℝ (u ∘ ι) ζ :=
      DifferentiableAt.comp ζ hu_at (ι.restrictScalars ℝ).differentiableAt
    have hdbar_at := hu_dbar (singleOrderEmb 0) (ι ζ) (mem_univ _)
    rw [dbar0_apply, dbar0_apply, singleOrderEmb_apply, dbarCoord_def, dbarCoord_def] at hdbar_at
    have hL_dbar : TauCeti.conjWirtingerDeriv L_conj (ι ζ) e₀ = 1 := by
      have hI : Complex.I • e₀ = EuclideanSpace.single 0 Complex.I := by
        ext k; simp [e₀, PiLp.single_apply]
      rw [TauCeti.conjWirtingerDeriv_apply, L_conj.fderiv, hI]
      simp only [L_conj, e₀, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply, ContinuousLinearMap.coe_restrictScalars', PiLp.proj_apply,
        PiLp.single_apply, ↓reduceIte, map_one, Complex.conj_I, smul_eq_mul, mul_neg,
        Complex.I_mul_I, neg_neg]
      norm_num
    rw [hL_dbar] at hdbar_at
    have hh_diff : DifferentiableAt ℝ h ζ := huι_at.sub Complex.conjCLE.differentiableAt
    rw [TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hh_diff]
    have hf_uι : fderiv ℝ (u ∘ ι) ζ = (fderiv ℝ u (ι ζ)).comp (ι.restrictScalars ℝ) :=
      (hu_at.hasFDerivAt.comp ζ (ι.restrictScalars ℝ).hasFDerivAt).fderiv
    have hf_h : fderiv ℝ h ζ = fderiv ℝ (u ∘ ι) ζ - Complex.conjCLE.toContinuousLinearMap :=
      (huι_at.hasFDerivAt.sub Complex.conjCLE.hasFDerivAt).fderiv
    rw [TauCeti.conjWirtingerDeriv_apply, hf_h, sub_apply, sub_apply, hf_uι,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    simp only [smul_eq_mul, mul_one]
    have hι1 : (ι.restrictScalars ℝ) 1 = e₀ := by simp [ι]
    have hιI : (ι.restrictScalars ℝ) Complex.I = Complex.I • e₀ := by simp [ι]
    rw [hι1, hιI]
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I]
    have hdbar_eq : (2 : ℂ)⁻¹ * (fderiv ℝ u (ι ζ) e₀ +
        Complex.I * fderiv ℝ u (ι ζ) (Complex.I • e₀)) = 1 := by
      simpa only [TauCeti.conjWirtingerDeriv_apply, smul_eq_mul] using hdbar_at
    linear_combination hdbar_eq + (2 : ℂ)⁻¹ * Complex.I_sq
  have hshift : ∀ ζ w : ℂ, h (ζ + w) - h ζ = h w - h 0 := fun ζ w ↦ by
    let H : ℂ → ℂ := fun z ↦ h (z + w) - h z
    have hH_bdd : Bornology.IsBounded (range H) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨2 * M + ‖w‖, ?_⟩; rintro _ ⟨z, rfl⟩; rw [mem_closedBall_zero_iff]
      have hH_eq : H z = u (ι (z + w)) - u (ι z) - starRingEnd ℂ w := by
        dsimp [H, h]; rw [map_add (starRingEnd ℂ) z w]; ring
      rw [hH_eq]
      calc ‖u (ι (z + w)) - u (ι z) - starRingEnd ℂ w‖ ≤
          ‖u (ι (z + w)) - u (ι z)‖ + ‖starRingEnd ℂ w‖ := norm_sub_le _ _
        _ ≤ ‖u (ι (z + w))‖ + ‖u (ι z)‖ + ‖w‖ := by
            rw [RCLike.norm_conj]; linarith [norm_sub_le (u (ι (z + w))) (u (ι z))]
        _ ≤ 2 * M + ‖w‖ := by linarith [hu_le (ι (z + w)), hu_le (ι z)]
    simpa [H] using ((hh_holo.comp (differentiable_id.add_const w)).sub
      hh_holo).apply_eq_apply_of_bounded hH_bdd ζ 0
  have hnat : ∀ (w : ℂ) (k : ℕ), h ((k : ℕ) • w) - h 0 = (k : ℕ) • (h w - h 0) := fun w k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, succ_nsmul]; linear_combination hshift (k • w) w + ih
  have hu_const : ∀ w : ℂ, u (ι w) = h 0 := fun w ↦ by
    have hdiff0 : h w - h 0 + starRingEnd ℂ w = 0 := by
      by_contra hne
      have hpos : 0 < ‖h w - h 0 + starRingEnd ℂ w‖ := norm_pos_iff.mpr hne
      obtain ⟨k, hk⟩ := exists_nat_gt ((M + ‖h 0‖) / ‖h w - h 0 + starRingEnd ℂ w‖)
      have hmul_gt := (div_lt_iff₀ hpos).mp hk
      have hk_id : (k : ℕ) • (h w - h 0 + starRingEnd ℂ w) = u (ι (k • w)) - h 0 := by
        rw [smul_add, ← hnat w k, show (k : ℕ) • starRingEnd ℂ w = starRingEnd ℂ ((k : ℕ) • w) by
          simp]
        dsimp [h]; ring
      have hnorm_le : ‖(k : ℕ) • (h w - h 0 + starRingEnd ℂ w)‖ ≤ M + ‖h 0‖ := by
        rw [hk_id]; exact (norm_sub_le _ _).trans (by linarith [hu_le (ι (k • w))])
      rw [nsmul_eq_mul, norm_mul, RCLike.norm_natCast] at hnorm_le
      linarith
    exact sub_eq_zero.mp ((by dsimp [h]; ring : u (ι w) - h 0 = _).trans hdiff0)
  have hconj_eq : (starRingEnd ℂ : ℂ → ℂ) = fun w : ℂ ↦ h 0 - h w :=
    funext fun w ↦ by dsimp [h]; rw [hu_const w]; ring
  exact not_differentiableAt_complex_conj_zero
    (hconj_eq ▸ (differentiableAt_const (h 0)).sub (hh_holo 0))

/-- **Sharpness Obstruction (Necessity of Boundedness for `HasSuboptimalHolderDbarEstimate`)**
(under standard Lean axioms): for every `n : ℕ` and every `Δ : ℝ`, `univ ⊆ EuclideanSpace ℂ (Fin
(n + 1))` fails
`HasSuboptimalHolderDbarEstimate _ Δ`. -/
theorem not_hasSuboptimalHolderDbarEstimate_univ (n : ℕ) (Δ : ℝ) :
    ¬ HasSuboptimalHolderDbarEstimate (univ : Set (EuclideanSpace ℂ (Fin (n + 1)))) Δ := fun h ↦
  not_hasSupNormDbarEstimate_univ n (hasSupNormDbarEstimate_of_hasSuboptimalHolderDbarEstimate h)

end UnboundedDomainObstructions

/-! ### Canonical Lieb–Range / Range Exhaustion-Kernel Megatheorems and Corollaries -/

section RangeExhaustionMegatheorems

private lemma integral_norm_bochnerMartinelliVolumeKernel_le {n : ℕ}
    {D : Set (EuclideanSpace ℂ (Fin (n + 1)))} {R : ℝ}
    (hD_sub : D ⊆ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) R)
    {z : EuclideanSpace ℂ (Fin (n + 1))} (hz : z ∈ D) :
    (∫ ζ in D, ‖bochnerMartinelliVolumeKernel (n + 1) z ζ‖) ≤
      ∫ w in ball (0 : EuclideanSpace ℂ (Fin (n + 1))) (2 * R),
        ‖bochnerMartinelliVolumeKernel (n + 1) 0 w‖ := by
  have hD_ball : D ⊆ ball z (2 * R) := fun ζ hζ ↦ by
    rw [mem_ball, dist_eq_norm]
    have hζR : ‖ζ‖ < R := mem_ball_zero_iff.mp (hD_sub hζ)
    have hzR : ‖z‖ < R := mem_ball_zero_iff.mp (hD_sub hz)
    exact (norm_sub_le ζ z).trans_lt (by linarith)
  have hint_ball :
      IntegrableOn (fun ζ ↦ ‖bochnerMartinelliVolumeKernel (n + 1) z ζ‖)
        (ball z (2 * R)) volume :=
    integrableOn_bochnerMartinelliVolumeKernel isBounded_ball z
  have hmono_int : (∫ ζ in D, ‖bochnerMartinelliVolumeKernel (n + 1) z ζ‖) ≤
      ∫ ζ in ball z (2 * R), ‖bochnerMartinelliVolumeKernel (n + 1) z ζ‖ :=
    setIntegral_mono_set hint_ball (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      hD_ball.eventuallySubset
  have hshift : ∀ ζ : EuclideanSpace ℂ (Fin (n + 1)),
      ‖bochnerMartinelliVolumeKernel (n + 1) z ζ‖ =
        ‖bochnerMartinelliVolumeKernel (n + 1) 0 (ζ - z)‖ := fun ζ ↦ by
    rw [norm_bochnerMartinelliVolumeKernel, norm_bochnerMartinelliVolumeKernel,
      zero_sub, norm_neg, norm_sub_rev]
  have htrans : (∫ ζ in ball z (2 * R), ‖bochnerMartinelliVolumeKernel (n + 1) z ζ‖) =
      ∫ w in ball (0 : EuclideanSpace ℂ (Fin (n + 1))) (2 * R),
        ‖bochnerMartinelliVolumeKernel (n + 1) 0 w‖ := by
    calc (∫ ζ in ball z (2 * R), ‖bochnerMartinelliVolumeKernel (n + 1) z ζ‖)
        = ∫ ζ, (ball z (2 * R)).indicator
            (fun ζ ↦ ‖bochnerMartinelliVolumeKernel (n + 1) z ζ‖) ζ :=
          (integral_indicator measurableSet_ball).symm
      _ = ∫ ζ, (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) (2 * R)).indicator
            (fun w ↦ ‖bochnerMartinelliVolumeKernel (n + 1) 0 w‖) (ζ - z) := by
          congr 1; ext ζ
          have hmem : ζ ∈ ball z (2 * R) ↔
              ζ - z ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) (2 * R) := by
            simp [mem_ball, dist_eq_norm]
          by_cases h : ζ ∈ ball z (2 * R)
          · rw [indicator_of_mem h, indicator_of_mem (hmem.mp h), hshift ζ]
          · rw [indicator_of_notMem h, indicator_of_notMem (mt hmem.mpr h)]
      _ = ∫ w, (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) (2 * R)).indicator
            (fun w ↦ ‖bochnerMartinelliVolumeKernel (n + 1) 0 w‖) w :=
          integral_sub_right_eq_self _ z
      _ = ∫ w in ball (0 : EuclideanSpace ℂ (Fin (n + 1))) (2 * R),
            ‖bochnerMartinelliVolumeKernel (n + 1) 0 w‖ :=
          integral_indicator measurableSet_ball
  exact hmono_int.trans_eq htrans

/-- **Canonical Lieb–Range / Range Exhaustion-Kernel Normal-Family $L^\infty$ Theorem**
(Lieb–Range 1980, *Math. Ann.* 253, 145–164; Range 1986, Ch. VII; Range 1990): for every `m : ℕ`
and every bounded pseudoconvex domain `Ω ⊆ ℂ^{m+2}`, if `Ω` admits an increasing pseudoconvex
piecewise-`C¹` exhaustion `(D_k, σ_k, ν_k)` carrying smooth-in-`ζ` holomorphic Leray supports
`P_k` and uniformly `L¹(σ_k)`-bounded Henkin boundary kernels `Kbdy_k` (`∫ ‖Kbdy_k z ζ‖ dσ_k ≤ K₁`)
completing the canonical Bochner–Martinelli volume potential to a `∂̄_0`-solution on each `D_k`,
then `Ω` satisfies `HasSupNormDbarEstimate Ω`. -/
@[nolint unusedExplicitPropHyp]
theorem range_exhaustionKernel_normalFamily {m : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {K₁ : ℝ}
    {D : ℕ → Set (EuclideanSpace ℂ (Fin (m + 2)))}
    {σ : ℕ → Measure (EuclideanSpace ℂ (Fin (m + 2)))}
    {ν : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2))}
    {P : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) →
      EuclideanSpace ℂ (Fin (m + 2))}
    {Kbdy : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) →
      EuclideanSpace ℂ (Fin (m + 2)) →L[ℂ] EuclideanSpace ℂ (Fin (m + 2))}
    (hΩ_bdd : Bornology.IsBounded Ω) (_hΩ_psc : IsPseudoconvex Ω) (hK₁ : 0 ≤ K₁)
    (hB : ∀ k, HasPiecewiseC1Boundary (D k) (σ k) (ν k))
    (hpsc : ∀ k, IsPseudoconvex (D k))
    (hcl : ∀ k, closure (D k) ⊆ Ω)
    (hmono : Monotone D)
    (hiU : (⋃ k, D k) = Ω)
    (_hler : ∀ k, IsHolomorphicLeraySupport (D k) (frontier (D k)) (P k))
    (_hsm : ∀ k, ∀ z ∈ D k,
      ContDiffOn ℝ ∞ (fun ζ ↦ P k ζ z) {ζ | lerayDenominator (P k) ζ z ≠ 0})
    (hint : ∀ k, ∀ z ∈ D k, Integrable (fun ζ ↦ ‖Kbdy k z ζ‖) (σ k))
    (hl1 : ∀ k, ∀ z ∈ D k, (∫ ζ, ‖Kbdy k z ζ‖ ∂(σ k)) ≤ K₁)
    (hsol : ∀ k, ∀ f : DolbeaultForm (m + 2) 1, IsClosedDolbeaultFormOnClosure Ω f →
      IsDbar0SolutionOn (D k) f
        (henkinSolutionOp (D k) (σ k) (ν k) (bochnerMartinelliVolumeKernel (m + 2)) (Kbdy k)
          (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ)))) :
    HasSupNormDbarEstimate Ω := by
  obtain ⟨R₀, hR₀_sub⟩ := hΩ_bdd.subset_ball (0 : EuclideanSpace ℂ (Fin (m + 2)))
  let R : ℝ := max R₀ 0 + 1
  have hΩ_ball : Ω ⊆ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) R :=
    hR₀_sub.trans (ball_subset_ball ((le_max_left R₀ 0).trans (le_add_of_nonneg_right zero_le_one)))
  let K₀ : ℝ :=
    ∫ w in ball (0 : EuclideanSpace ℂ (Fin (m + 2))) (2 * R),
      ‖bochnerMartinelliVolumeKernel (m + 2) 0 w‖
  have hK₀_nn : 0 ≤ K₀ := setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _
  let C : ℝ := K₀ + K₁ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  let M_f : ℝ := dolbeaultSupNormOn (closure Ω) f
  have hMf_nn : 0 ≤ M_f := dolbeaultSupNormOn_nonneg (closure Ω) f
  let f_vec : EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) :=
    fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ)
  let u : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → ℂ := fun k ↦
    henkinSolutionOp (D k) (σ k) (ν k) (bochnerMartinelliVolumeKernel (m + 2)) (Kbdy k) f_vec
  have hf_bdd_cl : ∀ k, ∀ ζ ∈ closure (D k), ‖f_vec ζ‖ ≤ M_f := fun k ζ hζ ↦ by
    rw [norm_toLp_singleOrderEmb]
    exact dolbeaultPointwiseNorm_le_dolbeaultSupNormOn (hf.bddAbove_closure hΩ_bdd)
      (subset_closure (hcl k hζ))
  have hu_bdd : ∀ k, ∀ z ∈ D k, ‖u k z‖ ≤ C * M_f := fun k z hz ↦ by
    have hD_sub : D k ⊆ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) R :=
      (subset_closure.trans (hcl k)).trans hΩ_ball
    have hle : ‖u k z‖ ≤ (K₀ + K₁) * M_f := norm_henkinSolutionOp_le (hB k) hMf_nn (hf_bdd_cl k)
      (integrableOn_bochnerMartinelliVolumeKernel (hB k).isBounded z)
      (integral_norm_bochnerMartinelliVolumeKernel_le hD_sub hz)
      (hint k z hz) (hl1 k z hz)
    exact hle.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hMf_nn)
  obtain ⟨u_lim, hu_lim_sol, hu_lim_bdd⟩ :=
    exists_isDbar0SolutionOn_exhaustion_limit
      (fun k ↦ (hpsc k).isOpen) (fun k ↦ (hB k).isBounded) hcl hmono hiU
      (fun k ↦ hsol k f hf) hu_bdd
  exact ⟨u_lim, hu_lim_sol, ⟨C * M_f, by rintro _ ⟨z, hz, rfl⟩; exact hu_lim_bdd z hz⟩,
    scalarSupNormOn_le (mul_nonneg hC_pos.le hMf_nn) hu_lim_bdd⟩

/-- **Canonical Lieb–Range / Range Exhaustion-Kernel $(1/\Delta - \delta)$-Hölder Regularity
Theorem** (Lieb–Range 1980, *Math. Ann.* 253, 145–164; Range 1986, Ch. VII; Range 1990): for every
`m : ℕ`, every `1 ≤ Δ`, and every bounded pseudoconvex domain `Ω ⊆ ℂ^{m+2}` admitting local `C²`
defining functions across `frontier Ω`, if `IsExhaustionHolderKernelAt Ω (1 / Δ - δ)` holds for
every `0 < δ` with `0 < 1 / Δ - δ`, then `Ω` satisfies `HasSuboptimalHolderDbarEstimate Ω Δ`. -/
theorem range_exhaustionKernel_holderRegularity {m : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {Δ : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_psc : IsPseudoconvex Ω)
    (hdef : ∀ p ∈ frontier Ω, ∃ U r, IsDefiningFunctionAt Ω p U r)
    (hΔ : 1 ≤ Δ)
    (hexh : ∀ δ : ℝ, 0 < δ → 0 < 1 / Δ - δ → IsExhaustionHolderKernelAt Ω (1 / Δ - δ)) :
    HasSuboptimalHolderDbarEstimate Ω Δ := by
  refine range_exhaustionKernel_holderRegularity_core (bochnerMartinelliConst_pos (m + 2))
    (bochnerMartinelliVolumeKernel_apply (m + 2)) hΩ_bdd hΩ_psc hdef hΔ fun δ hδ hpos ↦ ?_
  obtain ⟨K₁, K₂, D, σ, ν, _, Kbdy, hK₁, hK₂, hB, _, hcl, hmono, hiU, _, _, hint, hl1, hsol,
    hgrad⟩ := isExhaustionHolderKernelAt_iff.mp (hexh δ hδ hpos)
  exact ⟨K₁, K₂, D, σ, ν, Kbdy, hK₁, hK₂, hB, hcl, hmono, hiU, hint, hl1, hsol, hgrad⟩

/-- **Real-Analytic Boundary Elimination for `range_exhaustionKernel_holderRegularity`**: on any
bounded real-analytic pseudoconvex domain `Ω ⊆ ℂ^{m+2}` and `1 ≤ Δ`, the local `C²`
defining-function hypothesis holds automatically via
`HasRealAnalyticBoundary.exists_isDefiningFunctionAt`. -/
theorem hasSuboptimalHolderDbarEstimate_of_realAnalytic_exhaustion {m : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} (hΩ : IsBoundedRealAnalyticPseudoconvexDomain Ω)
    {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hexh : ∀ δ : ℝ, 0 < δ → 0 < 1 / Δ - δ → IsExhaustionHolderKernelAt Ω (1 / Δ - δ)) :
    HasSuboptimalHolderDbarEstimate Ω Δ := by
  refine range_exhaustionKernel_holderRegularity hΩ.isBounded hΩ.isPseudoconvex (fun p hp ↦ ?_)
    hΔ hexh
  obtain ⟨U, r, _, hdef⟩ := hΩ.hasRealAnalyticBoundary.exists_isDefiningFunctionAt hp
  exact ⟨U, r, hdef⟩

/-- **Finite-Type Domain Specialization of `range_exhaustionKernel_holderRegularity`**: every
bounded real-analytic finite-type domain `Ω ⊆ ℂ^{m+2}` of sharp D'Angelo `1`-type `Δ ≥ 1`
satisfying `IsExhaustionHolderKernelAt Ω (1 / Δ - δ)` for all `0 < δ < 1 / Δ` satisfies
`HasSuboptimalHolderDbarEstimate Ω Δ`. -/
theorem hasSuboptimalHolderDbarEstimate_of_boundedFiniteType_exhaustion {m : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {Δ : ℝ}
    (hΩ : IsBoundedRealAnalyticFiniteTypeDomain Ω Δ) (hΔ : 1 ≤ Δ)
    (hexh : ∀ δ : ℝ, 0 < δ → 0 < 1 / Δ - δ → IsExhaustionHolderKernelAt Ω (1 / Δ - δ)) :
    HasSuboptimalHolderDbarEstimate Ω Δ :=
  hasSuboptimalHolderDbarEstimate_of_realAnalytic_exhaustion hΩ.toPseudoconvex hΔ hexh

/-- **Normal-Family $L^\infty$ Estimate from Any Single Exhaustion-Kernel Exponent**: on a bounded
pseudoconvex domain `Ω ⊆ ℂ^{m+2}`, `IsExhaustionHolderKernelAt Ω α` at any single exponent `α : ℝ`
implies `HasSupNormDbarEstimate Ω` directly via `range_exhaustionKernel_normalFamily`. -/
theorem hasSupNormDbarEstimate_of_isExhaustionHolderKernelAt {m : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {α : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_psc : IsPseudoconvex Ω)
    (hexh : IsExhaustionHolderKernelAt Ω α) :
    HasSupNormDbarEstimate Ω := by
  obtain ⟨K₁, _, D, σ, ν, P, Kbdy, hK₁, _, hB, hpsc, hcl, hmono, hiU, hler, hsm, hint, hl1, hsol,
    _⟩ := isExhaustionHolderKernelAt_iff.mp hexh
  exact range_exhaustionKernel_normalFamily hΩ_bdd hΩ_psc hK₁ hB hpsc hcl hmono hiU hler hsm hint
    hl1 hsol

/-- **Normal-Family $L^\infty$ Specialization from Exhaustion Hölder Hypotheses**: whenever
`IsExhaustionHolderKernelAt Ω (1 / Δ - δ)` holds for all `0 < δ` with `0 < 1 / Δ - δ` at `1 ≤ Δ`
on a bounded pseudoconvex domain `Ω ⊆ ℂ^{m+2}`, specializing at `δ₀ = 1 / (2 * Δ)` yields
`HasSupNormDbarEstimate Ω` without requiring local `C²` defining functions. -/
theorem hasSupNormDbarEstimate_of_holderExhaustion {m : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_psc : IsPseudoconvex Ω)
    {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hexh : ∀ δ : ℝ, 0 < δ → 0 < 1 / Δ - δ → IsExhaustionHolderKernelAt Ω (1 / Δ - δ)) :
    HasSupNormDbarEstimate Ω := by
  have hδ_pos : 0 < 1 / (2 * Δ) := by positivity
  have hdiff_pos : 0 < 1 / Δ - 1 / (2 * Δ) := by
    have h : 1 / Δ - 1 / (2 * Δ) = 1 / (2 * Δ) := by
      field_simp [show Δ ≠ 0 by linarith]; ring
    rw [h]; exact hδ_pos
  exact hasSupNormDbarEstimate_of_isExhaustionHolderKernelAt hΩ_bdd hΩ_psc
    (hexh (1 / (2 * Δ)) hδ_pos hdiff_pos)

/-- **Real-Analytic Normal-Family $L^\infty$ Specialization**: on any bounded real-analytic
pseudoconvex domain `Ω ⊆ ℂ^{m+2}` with `1 ≤ Δ`, exhaustion-kernel Hölder bounds at all
`0 < δ < 1 / Δ` imply `HasSupNormDbarEstimate Ω`. -/
theorem hasSupNormDbarEstimate_of_realAnalytic_holderExhaustion {m : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} (hΩ : IsBoundedRealAnalyticPseudoconvexDomain Ω)
    {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hexh : ∀ δ : ℝ, 0 < δ → 0 < 1 / Δ - δ → IsExhaustionHolderKernelAt Ω (1 / Δ - δ)) :
    HasSupNormDbarEstimate Ω :=
  hasSupNormDbarEstimate_of_holderExhaustion hΩ.isBounded hΩ.isPseudoconvex hΔ hexh

end RangeExhaustionMegatheorems

end Complex
