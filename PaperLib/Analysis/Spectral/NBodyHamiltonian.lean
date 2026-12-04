/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.NBodyCluster
public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
public import PaperLib.Analysis.PDE.SchrodingerPotential
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import PaperLib.Analysis.UnboundedOperator.RealMultiplication

/-!
# Generalized $N$-Body Sub-Hamiltonians, Threshold Spectra, and Potential Decomposition

This module provides operator-theoretic and potential-decomposition foundations for generalized
$N$-body Schrödinger operators on finite-dimensional real inner product spaces:

* **Smooth long-range and $\Delta$-compact potential splitting**:
  `PaperLib.NBodyCluster.HasSmoothLongRangeDecay`, `PaperLib.NBodyCluster.IsDeltaCompact`,
  `PaperLib.NBodyCluster.IsDeltaCompactSingular`, and
  `PaperLib.NBodyCluster.HasShortRangeSplitting` on a real inner product space `Y`.
* **Generalized $N$-body sub-Hamiltonian families and threshold sets**:
  `PaperLib.NBodyCluster.SubHamiltonianFamily` (the cluster-lattice-indexed family of self-adjoint
  sub-Hamiltonians `H^a` on `L²(X^a, ℂ)` with `H^⊥ = 0`), threshold sets `thresholdSet`,
  `threePlusThresholdSet`, `twoClusterThresholdSet`, `activeThresholdClusters`, spectral bottoms
  `twoClusterBottom`, `threeClusterBottom`, and the HVZ spectral-inclusion property
  `SubHamiltonianFamily.HasHVZInclusion`.
* **Inter-cluster potential compatibility and Schrödinger realizations**:
  `PaperLib.NBodyCluster.freeSubHamiltonianFamily` (proved to satisfy `HasHVZInclusion`),
  `PaperLib.NBodyCluster.ClusterPotentialFamily`, `PaperLib.NBodyCluster.internalPotential`,
  `PaperLib.NBodyCluster.interClusterPotential`, the inter-cluster decomposition identity
  `PaperLib.NBodyCluster.internalPotential_eq_add_interClusterPotential`, and
  `PaperLib.NBodyCluster.schrodingerSubHamiltonianFamily`.

All results are proved under standard Lean axioms.
-/

noncomputable section

open scoped ContDiff ENNReal InnerProductSpace
open MeasureTheory SchrodingerPotential

namespace PaperLib.NBodyCluster

/-! ### Section 1: Smooth Long-Range and $\Delta$-Compact Potential Splitting -/

section SmoothLongRange

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A real potential `V₁ : Y → ℝ` has smooth long-range decay of order `ρ` if `V₁ ∈ C^∞(Y, ℝ)` and
every `n`-th Fréchet derivative satisfies `‖Dⁿ V₁(y)‖ ≤ C_n (1 + ‖y‖²)^{-(ρ + n)/2}`. -/
@[expose] public def HasSmoothLongRangeDecay (ρ : ℝ) (V₁ : Y → ℝ) : Prop :=
  ContDiff ℝ ∞ V₁ ∧
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : Y, ‖iteratedFDeriv ℝ n V₁ y‖ ≤ C * (1 + ‖y‖ ^ 2) ^ (-(ρ + (n : ℝ)) / 2)

/-- The zero potential has smooth long-range decay of every order `ρ : ℝ`. -/
public theorem hasSmoothLongRangeDecay_zero (ρ : ℝ) :
    HasSmoothLongRangeDecay ρ (0 : Y → ℝ) := by
  refine ⟨contDiff_const, fun n ↦ ⟨0, le_rfl, fun y ↦ ?_⟩⟩
  rw [iteratedFDeriv_zero]
  simp

/-- Smooth long-range decay of order `ρ` is closed under addition. -/
public theorem HasSmoothLongRangeDecay.add {ρ : ℝ} {V₁ W₁ : Y → ℝ}
    (hV : HasSmoothLongRangeDecay ρ V₁) (hW : HasSmoothLongRangeDecay ρ W₁) :
    HasSmoothLongRangeDecay ρ (V₁ + W₁) := by
  refine ⟨hV.1.add hW.1, fun n ↦ ?_⟩
  rcases hV.2 n with ⟨CV, hCV0, hCV⟩
  rcases hW.2 n with ⟨CW, hCW0, hCW⟩
  refine ⟨CV + CW, add_nonneg hCV0 hCW0, fun y ↦ ?_⟩
  have hVn : ContDiff ℝ n V₁ := hV.1.of_le (WithTop.coe_le_coe.mpr le_top)
  have hWn : ContDiff ℝ n W₁ := hW.1.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [iteratedFDeriv_add hVn hWn, Pi.add_apply]
  calc
    ‖iteratedFDeriv ℝ n V₁ y + iteratedFDeriv ℝ n W₁ y‖
      ≤ ‖iteratedFDeriv ℝ n V₁ y‖ + ‖iteratedFDeriv ℝ n W₁ y‖ := norm_add_le _ _
    _ ≤ CV * (1 + ‖y‖ ^ 2) ^ (-(ρ + (n : ℝ)) / 2) +
          CW * (1 + ‖y‖ ^ 2) ^ (-(ρ + (n : ℝ)) / 2) := add_le_add (hCV y) (hCW y)
    _ = (CV + CW) * (1 + ‖y‖ ^ 2) ^ (-(ρ + (n : ℝ)) / 2) := by ring

/-- Smooth long-range decay of order `ρ` is closed under scalar multiplication. -/
public theorem HasSmoothLongRangeDecay.smul {ρ : ℝ} {V₁ : Y → ℝ} (c : ℝ)
    (hV : HasSmoothLongRangeDecay ρ V₁) :
    HasSmoothLongRangeDecay ρ (c • V₁) := by
  refine ⟨hV.1.const_smul c, fun n ↦ ?_⟩
  rcases hV.2 n with ⟨C, hC0, hC⟩
  have hVn : ContDiff ℝ n V₁ := hV.1.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC0, fun y ↦ ?_⟩
  rw [iteratedFDeriv_const_smul_apply hVn.contDiffAt, norm_smul, Real.norm_eq_abs]
  calc
    |c| * ‖iteratedFDeriv ℝ n V₁ y‖
      ≤ |c| * (C * (1 + ‖y‖ ^ 2) ^ (-(ρ + (n : ℝ)) / 2)) :=
        mul_le_mul_of_nonneg_left (hC y) (abs_nonneg c)
    _ = |c| * C * (1 + ‖y‖ ^ 2) ^ (-(ρ + (n : ℝ)) / 2) := by ring

/-- Smooth long-range decay of order `ρ` is closed under negation. -/
public theorem HasSmoothLongRangeDecay.neg {ρ : ℝ} {V₁ : Y → ℝ}
    (hV : HasSmoothLongRangeDecay ρ V₁) :
    HasSmoothLongRangeDecay ρ (-V₁) := by
  simpa using hV.smul (-1)

/-- Smooth long-range decay of order `ρ` is closed under subtraction. -/
public theorem HasSmoothLongRangeDecay.sub {ρ : ℝ} {V₁ W₁ : Y → ℝ}
    (hV : HasSmoothLongRangeDecay ρ V₁) (hW : HasSmoothLongRangeDecay ρ W₁) :
    HasSmoothLongRangeDecay ρ (V₁ - W₁) := by
  rw [sub_eq_add_neg]
  exact hV.add hW.neg

/-- Smooth long-range decay is antitone in the decay order `ρ`. -/
public theorem HasSmoothLongRangeDecay.mono {ρ ρ' : ℝ} {V₁ : Y → ℝ}
    (hρ : ρ' ≤ ρ) (hV : HasSmoothLongRangeDecay ρ V₁) :
    HasSmoothLongRangeDecay ρ' V₁ := by
  refine ⟨hV.1, fun n ↦ ?_⟩
  rcases hV.2 n with ⟨C, hC0, hC⟩
  refine ⟨C, hC0, fun y ↦ (hC y).trans ?_⟩
  have hbase : 1 ≤ 1 + ‖y‖ ^ 2 := by linarith [sq_nonneg ‖y‖]
  have hexp : -(ρ + (n : ℝ)) / 2 ≤ -(ρ' + (n : ℝ)) / 2 := by linarith
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hexp) hC0

/-- Every smooth long-range potential of nonnegative order `ρ ≥ 0` is uniformly bounded. -/
public theorem HasSmoothLongRangeDecay.bounded_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) {V₁ : Y → ℝ}
    (hV : HasSmoothLongRangeDecay ρ V₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Y, |V₁ y| ≤ C := by
  rcases hV.2 0 with ⟨C, hC0, hC⟩
  refine ⟨C, hC0, fun y ↦ ?_⟩
  have h0 := hC y
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
  have hbase : 1 ≤ 1 + ‖y‖ ^ 2 := by linarith [sq_nonneg ‖y‖]
  have hexp : -(ρ + ((0 : ℕ) : ℝ)) / 2 ≤ 0 := by simp; linarith
  have hrpow : (1 + ‖y‖ ^ 2) ^ (-(ρ + ((0 : ℕ) : ℝ)) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase hexp
  exact h0.trans (mul_le_of_le_one_right hC0 hrpow)

/-- Every smooth long-range potential of nonnegative order `ρ ≥ 0` belongs to `L^∞(Y, ℝ)`. -/
public theorem HasSmoothLongRangeDecay.memLp_top_of_nonneg
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {V₁ : Y → ℝ} (hV : HasSmoothLongRangeDecay ρ V₁) :
    MemLp V₁ (⊤ : ℝ≥0∞) (volume : Measure Y) := by
  obtain ⟨C, _, hC⟩ := hV.bounded_of_nonneg hρ
  exact memLp_top_of_bound hV.1.continuous.measurable.aestronglyMeasurable C
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hC y)

private lemma exists_norm_bound_of_hasCompactSupport {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : E → F}
    (hf : Continuous f) (hsupp : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E, ‖f y‖ ≤ M := by
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hsupp
  refine ⟨max M 0, le_max_right M 0, fun y ↦ (hM y).trans (le_max_left M 0)⟩

/-- Any smooth compactly supported potential has smooth long-range decay of every order `ρ : ℝ`. -/
public theorem hasSmoothLongRangeDecay_of_hasCompactSupport {ρ : ℝ} {V₁ : Y → ℝ}
    (hV : ContDiff ℝ ∞ V₁) (hsupp : HasCompactSupport V₁) :
    HasSmoothLongRangeDecay ρ V₁ := by
  refine ⟨hV, fun n ↦ ?_⟩
  have hcont : Continuous (iteratedFDeriv ℝ n V₁) :=
    (hV.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_iteratedFDeriv le_rfl
  have hsupp_n : HasCompactSupport (iteratedFDeriv ℝ n V₁) := hsupp.iteratedFDeriv n
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_of_hasCompactSupport hcont hsupp_n
  obtain ⟨R, hR⟩ := (hsupp_n.isCompact.isBounded).subset_closedBall (0 : Y)
  set R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  set α : ℝ := -(ρ + (n : ℝ)) / 2
  have hbase_pos : 0 < 1 + R₀ ^ 2 := by positivity
  set c₀ : ℝ := min 1 ((1 + R₀ ^ 2) ^ α)
  have hc₀_pos : 0 < c₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos hbase_pos α)
  refine ⟨M / c₀, div_nonneg hM0 hc₀_pos.le, fun y ↦ ?_⟩
  by_cases hy : y ∈ tsupport (iteratedFDeriv ℝ n V₁)
  · have hyR : ‖y‖ ≤ R₀ := by
      have hball := hR hy
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      exact hball.trans (le_max_left R 0)
    have hy_sq : 1 + ‖y‖ ^ 2 ≤ 1 + R₀ ^ 2 := by
      have : ‖y‖ ^ 2 ≤ R₀ ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg y), abs_of_nonneg hR₀]
        exact hyR)
      linarith
    have hy_pos : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have hy_ge_one : 1 ≤ 1 + ‖y‖ ^ 2 := by linarith [sq_nonneg ‖y‖]
    have hc₀_le : c₀ ≤ (1 + ‖y‖ ^ 2) ^ α := by
      rcases le_or_gt α 0 with hα | hα
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hy_pos hy_sq hα)
      · exact (min_le_left _ _).trans (Real.one_le_rpow hy_ge_one hα.le)
    calc
      ‖iteratedFDeriv ℝ n V₁ y‖ ≤ M := hM y
      _ = (M / c₀) * c₀ := (div_mul_cancel₀ M hc₀_pos.ne').symm
      _ ≤ (M / c₀) * (1 + ‖y‖ ^ 2) ^ α :=
        mul_le_mul_of_nonneg_left hc₀_le (div_nonneg hM0 hc₀_pos.le)
  · have hzero : iteratedFDeriv ℝ n V₁ y = 0 := image_eq_zero_of_notMem_tsupport hy
    rw [hzero, norm_zero]
    exact mul_nonneg (div_nonneg hM0 hc₀_pos.le) (Real.rpow_nonneg (by positivity) α)

end SmoothLongRange

section DeltaCompactSplitting

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- A measurable real potential `V₂ : Y → ℝ` is `Δ`-compact (relatively compact with respect to
the free Schrödinger operator `H₀ = -Δ`) if multiplication by `V₂` factors through a compact
operator `M` composed with `-Δ + I`. -/
@[expose] public def IsDeltaCompact (V₂ : Y → ℝ) : Prop :=
  Measurable V₂ ∧
    ∃ M : Lp ℂ 2 (volume : Measure Y) →L[ℂ] Lp ℂ 2 (volume : Measure Y),
      (∀ u : (freeSchrodingerOp Y).domain, ∀ᵐ y ∂(volume : Measure Y),
        (M ((freeSchrodingerOp Y) u + (u : Lp ℂ 2 (volume : Measure Y)))) y =
          (V₂ y : ℂ) * (u : Lp ℂ 2 (volume : Measure Y)) y) ∧
      IsCompactOperator M

/-- The zero potential is `Δ`-compact (witnessed by `M = 0`). -/
public theorem isDeltaCompact_zero :
    IsDeltaCompact (0 : Y → ℝ) := by
  refine ⟨measurable_const, 0, fun u ↦ ?_, isCompactOperator_zero⟩
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Y)] with y _
  simp

/-- The `Δ`-compactness property is closed under addition. -/
public theorem IsDeltaCompact.add {V₂ W₂ : Y → ℝ}
    (hV : IsDeltaCompact V₂) (hW : IsDeltaCompact W₂) :
    IsDeltaCompact (V₂ + W₂) := by
  rcases hV with ⟨hmeasV, MV, hMV_ae, hMV_cpt⟩
  rcases hW with ⟨hmeasW, MW, hMW_ae, hMW_cpt⟩
  refine ⟨hmeasV.add hmeasW, MV + MW, fun u ↦ ?_, hMV_cpt.add hMW_cpt⟩
  set z : Lp ℂ 2 (volume : Measure Y) :=
    (freeSchrodingerOp Y) u + (u : Lp ℂ 2 (volume : Measure Y))
  filter_upwards [Lp.coeFn_add (MV z) (MW z), hMV_ae u, hMW_ae u] with y hadd h1 h2
  simp only [add_apply, hadd, Pi.add_apply, Complex.ofReal_add]
  dsimp only [z]
  rw [h1, h2]
  ring

/-- The `Δ`-compactness property is closed under real scalar multiplication. -/
public theorem IsDeltaCompact.smul (c : ℝ) {V₂ : Y → ℝ} (hV : IsDeltaCompact V₂) :
    IsDeltaCompact (c • V₂) := by
  rcases hV with ⟨hmeasV, MV, hMV_ae, hMV_cpt⟩
  refine ⟨hmeasV.const_smul c, (c : ℂ) • MV, fun u ↦ ?_, hMV_cpt.smul (c : ℂ)⟩
  set z : Lp ℂ 2 (volume : Measure Y) :=
    (freeSchrodingerOp Y) u + (u : Lp ℂ 2 (volume : Measure Y))
  filter_upwards [Lp.coeFn_smul (c : ℂ) (MV z), hMV_ae u] with y hsmul h1
  simp only [smul_apply, hsmul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  dsimp only [z]
  rw [h1]
  ring

/-- The `Δ`-compactness property is closed under negation. -/
public theorem IsDeltaCompact.neg {V₂ : Y → ℝ} (hV : IsDeltaCompact V₂) :
    IsDeltaCompact (-V₂) := by
  simpa using hV.smul (-1)

/-- The `Δ`-compactness property is closed under subtraction. -/
public theorem IsDeltaCompact.sub {V₂ W₂ : Y → ℝ}
    (hV : IsDeltaCompact V₂) (hW : IsDeltaCompact W₂) :
    IsDeltaCompact (V₂ - W₂) := by
  rw [sub_eq_add_neg]
  exact hV.add hW.neg

/-- A potential `V₂ : Y → ℝ` is compactly supported `Δ`-compact singular if it has compact
support and is `Δ`-compact. -/
@[expose] public def IsDeltaCompactSingular (V₂ : Y → ℝ) : Prop :=
  HasCompactSupport V₂ ∧ IsDeltaCompact V₂

/-- Every compactly supported `Δ`-compact singular potential has compact support. -/
public theorem IsDeltaCompactSingular.hasCompactSupport {V₂ : Y → ℝ}
    (h : IsDeltaCompactSingular V₂) : HasCompactSupport V₂ :=
  h.1

/-- Every compactly supported `Δ`-compact singular potential is `Δ`-compact. -/
public theorem IsDeltaCompactSingular.isDeltaCompact {V₂ : Y → ℝ}
    (h : IsDeltaCompactSingular V₂) : IsDeltaCompact V₂ :=
  h.2

/-- The zero potential is compactly supported `Δ`-compact singular. -/
public theorem isDeltaCompactSingular_zero :
    IsDeltaCompactSingular (0 : Y → ℝ) :=
  ⟨HasCompactSupport.zero, isDeltaCompact_zero⟩

/-- The compactly supported `Δ`-compact singularity property is closed under addition. -/
public theorem IsDeltaCompactSingular.add {V₂ W₂ : Y → ℝ}
    (hV : IsDeltaCompactSingular V₂) (hW : IsDeltaCompactSingular W₂) :
    IsDeltaCompactSingular (V₂ + W₂) :=
  ⟨hV.1.add hW.1, hV.2.add hW.2⟩

/-- The compactly supported `Δ`-compact singularity property is closed under scalar
multiplication. -/
public theorem IsDeltaCompactSingular.smul (c : ℝ) {V₂ : Y → ℝ}
    (hV : IsDeltaCompactSingular V₂) :
    IsDeltaCompactSingular (c • V₂) :=
  ⟨hV.1.smul_left, hV.2.smul c⟩

/-- The compactly supported `Δ`-compact singularity property is closed under negation. -/
public theorem IsDeltaCompactSingular.neg {V₂ : Y → ℝ}
    (hV : IsDeltaCompactSingular V₂) :
    IsDeltaCompactSingular (-V₂) :=
  ⟨hV.1.neg, hV.2.neg⟩

/-- The compactly supported `Δ`-compact singularity property is closed under subtraction. -/
public theorem IsDeltaCompactSingular.sub {V₂ W₂ : Y → ℝ}
    (hV : IsDeltaCompactSingular V₂) (hW : IsDeltaCompactSingular W₂) :
    IsDeltaCompactSingular (V₂ - W₂) :=
  ⟨hV.1.sub hW.1, hV.2.sub hW.2⟩

/-- A potential `V : Y → ℝ` has a short-range/long-range splitting of order `ρ > 0` if `V = V₁ + V₂`
with `V₁` having smooth long-range decay of order `ρ` and `V₂` being compactly supported
`Δ`-compact singular. -/
@[expose] public def HasShortRangeSplitting (ρ : ℝ) (V : Y → ℝ) : Prop :=
  0 < ρ ∧ ∃ V₁ V₂ : Y → ℝ,
    (∀ y, V y = V₁ y + V₂ y) ∧ HasSmoothLongRangeDecay ρ V₁ ∧ IsDeltaCompactSingular V₂

/-- The zero potential admits a short-range splitting for every `ρ > 0`. -/
public theorem hasShortRangeSplitting_zero {ρ : ℝ} (hρ : 0 < ρ) :
    HasShortRangeSplitting ρ (0 : Y → ℝ) :=
  ⟨hρ, 0, 0, fun _ ↦ by simp, hasSmoothLongRangeDecay_zero ρ, isDeltaCompactSingular_zero⟩

/-- The short-range splitting property is closed under addition of potentials. -/
public theorem HasShortRangeSplitting.add {ρ : ℝ} {V W : Y → ℝ}
    (hV : HasShortRangeSplitting ρ V) (hW : HasShortRangeSplitting ρ W) :
    HasShortRangeSplitting ρ (V + W) := by
  rcases hV with ⟨hρ, V₁, V₂, hVeq, hV₁, hV₂⟩
  rcases hW with ⟨_, W₁, W₂, hWeq, hW₁, hW₂⟩
  refine ⟨hρ, V₁ + W₁, V₂ + W₂, fun y ↦ ?_, hV₁.add hW₁, hV₂.add hW₂⟩
  simp only [Pi.add_apply, hVeq y, hWeq y]
  ring

/-- The short-range splitting property is closed under scalar multiplication. -/
public theorem HasShortRangeSplitting.smul (c : ℝ) {ρ : ℝ} {V : Y → ℝ}
    (hV : HasShortRangeSplitting ρ V) :
    HasShortRangeSplitting ρ (c • V) := by
  rcases hV with ⟨hρ, V₁, V₂, hVeq, hV₁, hV₂⟩
  refine ⟨hρ, c • V₁, c • V₂, fun y ↦ ?_, hV₁.smul c, hV₂.smul c⟩
  simp only [Pi.smul_apply, smul_eq_mul, hVeq y]
  ring

/-- The short-range splitting property is closed under negation. -/
public theorem HasShortRangeSplitting.neg {ρ : ℝ} {V : Y → ℝ}
    (hV : HasShortRangeSplitting ρ V) :
    HasShortRangeSplitting ρ (-V) := by
  simpa using hV.smul (-1)

/-- The short-range splitting property is closed under subtraction. -/
public theorem HasShortRangeSplitting.sub {ρ : ℝ} {V W : Y → ℝ}
    (hV : HasShortRangeSplitting ρ V) (hW : HasShortRangeSplitting ρ W) :
    HasShortRangeSplitting ρ (V - W) := by
  rw [sub_eq_add_neg]
  exact hV.add hW.neg

/-- The short-range splitting property is antitone in the decay order `ρ > 0`. -/
public theorem HasShortRangeSplitting.mono {ρ ρ' : ℝ} (hρ' : 0 < ρ') (hρ : ρ' ≤ ρ) {V : Y → ℝ}
    (hV : HasShortRangeSplitting ρ V) :
    HasShortRangeSplitting ρ' V := by
  rcases hV with ⟨_, V₁, V₂, hVeq, hV₁, hV₂⟩
  exact ⟨hρ', V₁, V₂, hVeq, hV₁.mono hρ, hV₂⟩

/-- Every smooth compactly supported potential admits a short-range splitting for any `ρ > 0`. -/
public theorem hasShortRangeSplitting_of_hasCompactSupport {ρ : ℝ} (hρ : 0 < ρ) {V : Y → ℝ}
    (hV : ContDiff ℝ ∞ V) (hsupp : HasCompactSupport V) :
    HasShortRangeSplitting ρ V :=
  ⟨hρ, V, 0, fun _ ↦ by simp, hasSmoothLongRangeDecay_of_hasCompactSupport hV hsupp,
    isDeltaCompactSingular_zero⟩

end DeltaCompactSplitting

/-- The constant potential `1` on `ℝ` is not compactly supported `Δ`-compact singular, because
its support is all of `ℝ` and therefore noncompact. -/
public theorem not_isDeltaCompactSingular_const_one :
    ¬ IsDeltaCompactSingular (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro h
  have hsupp : HasCompactSupport (fun _ : ℝ ↦ (1 : ℝ)) := h.1
  have htsupp : tsupport (fun _ : ℝ ↦ (1 : ℝ)) = Set.univ := by
    have hfun : Function.support (fun _ : ℝ ↦ (1 : ℝ)) = Set.univ := by
      ext x
      simp
    rw [tsupport, hfun, closure_univ]
  have hcompact : IsCompact (Set.univ : Set ℝ) := by
    simpa [HasCompactSupport, htsupp] using hsupp
  exact noncompact_univ ℝ hcompact

/-- For every `ρ > 0`, there exists a nonzero potential `V : ℝ → ℝ` admitting a short-range
splitting of order `ρ`. -/
public theorem exists_ne_zero_hasShortRangeSplitting {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ V : ℝ → ℝ, V ≠ 0 ∧ HasShortRangeSplitting ρ V := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨b, ?_, hasShortRangeSplitting_of_hasCompactSupport hρ b.contDiff b.hasCompactSupport⟩
  intro hzero
  have h0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have h0' : b 0 = 0 := congr_fun hzero 0
  linarith

/-! ### Section 2: Generalized $N$-Body Sub-Hamiltonian Families, Inter-Cluster Compatibility,
and Threshold Spectra -/

section SubHamiltonian

variable {X A : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [SemilatticeSup A] [BoundedOrder A]

/-- A cluster-lattice-indexed family of self-adjoint sub-Hamiltonians `H^a` on `L²(X^a, ℂ)` for
a generalized $N$-body structure `S`, normalized by `H^⊥ = 0`.

This structure isolates the lattice-indexed operator and threshold bookkeeping (`thresholdSet`,
`twoClusterBottom`, `threeClusterBottom`) from inter-cluster dynamical and potential
compatibility, which is supplied separately by `SubHamiltonianFamily.HasHVZInclusion` and
`schrodingerSubHamiltonianFamily`. -/
public structure SubHamiltonianFamily (S : GeneralizedNBodyStructure X A)
    [∀ a : A, MeasurableSpace (S.internalSubspace a)]
    [∀ a : A, BorelSpace (S.internalSubspace a)] where
  /-- The sub-Hamiltonian `H^a` acting on `L²(X^a, ℂ)`. -/
  subOp : ∀ a : A,
    Lp ℂ 2 (volume : Measure (S.internalSubspace a)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (S.internalSubspace a))
  /-- Each sub-Hamiltonian `H^a` is self-adjoint. -/
  isSelfAdjoint_subOp : ∀ a : A, IsSelfAdjoint (subOp a)
  /-- The bottom sub-Hamiltonian on `X^⊥ = {0}` vanishes. -/
  subOp_bot : subOp ⊥ = 0

namespace SubHamiltonianFamily

variable {S : GeneralizedNBodyStructure X A}
  [∀ a : A, MeasurableSpace (S.internalSubspace a)]
  [∀ a : A, BorelSpace (S.internalSubspace a)]

/-- The total Hamiltonian `H = H^⊤` on `L²(X^⊤, ℂ)`. -/
@[expose] public def totalOp (H : SubHamiltonianFamily S) :
    Lp ℂ 2 (volume : Measure (S.internalSubspace (⊤ : A))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (S.internalSubspace (⊤ : A))) :=
  H.subOp ⊤

/-- The threshold set `𝒯(H) = ⋃_{#a ≥ 2} σ_pp(H^a) ∩ ℝ`. -/
@[expose] public def thresholdSet (H : SubHamiltonianFamily S) : Set ℝ :=
  ⋃ (a : A) (_ : 2 ≤ S.clusterCount a), {r : ℝ | (r : ℂ) ∈ (H.subOp a).pointSpectrum}

/-- Membership characterization for `SubHamiltonianFamily.thresholdSet`. -/
public theorem mem_thresholdSet_iff (H : SubHamiltonianFamily S) (r : ℝ) :
    r ∈ H.thresholdSet ↔ ∃ a : A, 2 ≤ S.clusterCount a ∧ (r : ℂ) ∈ (H.subOp a).pointSpectrum := by
  simp [thresholdSet]

/-- The `≥ 3`-cluster threshold set `𝒯_3(H) = ⋃_{#a ≥ 3} σ_pp(H^a) ∩ ℝ`. -/
@[expose] public def threePlusThresholdSet (H : SubHamiltonianFamily S) : Set ℝ :=
  ⋃ (a : A) (_ : 3 ≤ S.clusterCount a), {r : ℝ | (r : ℂ) ∈ (H.subOp a).pointSpectrum}

/-- Membership characterization for `SubHamiltonianFamily.threePlusThresholdSet`. -/
public theorem mem_threePlusThresholdSet_iff (H : SubHamiltonianFamily S) (r : ℝ) :
    r ∈ H.threePlusThresholdSet ↔
      ∃ a : A, 3 ≤ S.clusterCount a ∧ (r : ℂ) ∈ (H.subOp a).pointSpectrum := by
  simp [threePlusThresholdSet]

/-- The pure two-cluster threshold set `𝒯_2(H) = 𝒯(H) \ 𝒯_3(H)`. -/
@[expose] public def twoClusterThresholdSet (H : SubHamiltonianFamily S) : Set ℝ :=
  H.thresholdSet \ H.threePlusThresholdSet

/-- Membership characterization for `SubHamiltonianFamily.twoClusterThresholdSet`. -/
public theorem mem_twoClusterThresholdSet_iff (H : SubHamiltonianFamily S) (r : ℝ) :
    r ∈ H.twoClusterThresholdSet ↔ r ∈ H.thresholdSet ∧ r ∉ H.threePlusThresholdSet :=
  Iff.rfl

/-- The set of proper cluster decompositions `a ≠ ⊤` having `lam₀` as an eigenvalue of `H^a`. -/
@[expose] public def activeThresholdClusters (H : SubHamiltonianFamily S) (lam₀ : ℝ) : Set A :=
  {a : A | a ≠ ⊤ ∧ (lam₀ : ℂ) ∈ (H.subOp a).pointSpectrum}

/-- Membership characterization for `SubHamiltonianFamily.activeThresholdClusters`. -/
public theorem mem_activeThresholdClusters_iff (H : SubHamiltonianFamily S) (lam₀ : ℝ) (a : A) :
    a ∈ H.activeThresholdClusters lam₀ ↔ a ≠ ⊤ ∧ (lam₀ : ℂ) ∈ (H.subOp a).pointSpectrum :=
  Iff.rfl

/-- The infimum `Σ_2(H)` of the spectra of all two-cluster sub-Hamiltonians (`#a = 2`). -/
@[expose] public def twoClusterBottom (H : SubHamiltonianFamily S) : EReal :=
  ⨅ (a : A) (_ : S.clusterCount a = 2),
    ⨅ (r : ℝ) (_ : (r : ℂ) ∈ (H.subOp a).spectrum), (r : EReal)

/-- The infimum `Σ_3(H)` of the spectra of all `≥ 3`-cluster sub-Hamiltonians (`#a ≥ 3`). -/
@[expose] public def threeClusterBottom (H : SubHamiltonianFamily S) : EReal :=
  ⨅ (a : A) (_ : 3 ≤ S.clusterCount a),
    ⨅ (r : ℝ) (_ : (r : ℂ) ∈ (H.subOp a).spectrum), (r : EReal)

/-- Every pure two-cluster threshold belongs to the full threshold set. -/
public theorem twoClusterThresholdSet_subset_thresholdSet (H : SubHamiltonianFamily S) :
    H.twoClusterThresholdSet ⊆ H.thresholdSet :=
  Set.sdiff_subset

/-- If `lam₀` is a pure two-cluster threshold and `a` is an active threshold cluster at `lam₀`,
then `a` must be a two-cluster decomposition (`#a = 2`). -/
public theorem clusterCount_eq_two_of_mem_twoClusterThresholdSet_of_mem_activeThresholdClusters
    {H : SubHamiltonianFamily S} {lam₀ : ℝ} {a : A}
    (hlam : lam₀ ∈ H.twoClusterThresholdSet) (ha : a ∈ H.activeThresholdClusters lam₀) :
    S.clusterCount a = 2 := by
  rcases ha with ⟨hne_top, hpt⟩
  have hpos := S.clusterCount_pos a
  have hne_one : S.clusterCount a ≠ 1 := fun h1 ↦
    hne_top ((S.clusterCount_eq_one_iff a).mp h1)
  have hnot_ge_three : ¬ 3 ≤ S.clusterCount a := fun h3 ↦
    hlam.2 ((H.mem_threePlusThresholdSet_iff lam₀).mpr ⟨a, h3, hpt⟩)
  omega

/-- Every pure two-cluster threshold `lam₀ ∈ 𝒯_2(H)` bounds `Σ_2(H)` from above. -/
public theorem twoClusterBottom_le_of_mem_twoClusterThresholdSet
    {H : SubHamiltonianFamily S} {lam₀ : ℝ}
    (hlam : lam₀ ∈ H.twoClusterThresholdSet) :
    H.twoClusterBottom ≤ (lam₀ : EReal) := by
  rcases (H.mem_thresholdSet_iff lam₀).mp hlam.1 with ⟨a, _, hpt⟩
  have hnot3 : ¬ 3 ≤ S.clusterCount a := fun h3 ↦
    hlam.2 ((H.mem_threePlusThresholdSet_iff lam₀).mpr ⟨a, h3, hpt⟩)
  have hpos := S.clusterCount_pos a
  have hcnt : S.clusterCount a = 2 := by omega
  have hspec : (lam₀ : ℂ) ∈ (H.subOp a).spectrum :=
    (H.subOp a).pointSpectrum_subset_spectrum hpt
  exact iInf_le_of_le a (iInf_le_of_le hcnt (iInf_le_of_le lam₀ (iInf_le _ hspec)))

/-- If `lam₀` is a pure two-cluster threshold and `3 ≤ #a`, then any spectral point `(lam₀ : ℂ)`
of `H^a` must lie in the non-discrete (essential) spectrum of `H^a`. -/
public theorem mem_nonDiscreteSpectrum_of_mem_twoClusterThresholdSet
    {H : SubHamiltonianFamily S} {lam₀ : ℝ} {a : A}
    (hlam : lam₀ ∈ H.twoClusterThresholdSet) (ha : 3 ≤ S.clusterCount a)
    (hspec : (lam₀ : ℂ) ∈ (H.subOp a).spectrum) :
    (lam₀ : ℂ) ∈ (H.subOp a).nonDiscreteSpectrum := by
  refine ⟨hspec, fun hdisc ↦ hlam.2 ?_⟩
  exact (H.mem_threePlusThresholdSet_iff lam₀).mpr
    ⟨a, ha, (H.subOp a).discreteSpectrum_subset_pointSpectrum hdisc⟩

/-- Inter-cluster HVZ spectral inclusion property: whenever `b < a` in the cluster lattice, the
entire spectrum of `H^b` embeds into the non-discrete (essential) spectrum of `H^a`. -/
@[expose] public def HasHVZInclusion (H : SubHamiltonianFamily S) : Prop :=
  ∀ {a b : A}, b < a → (H.subOp b).spectrum ⊆ (H.subOp a).nonDiscreteSpectrum

/-- Under `HasHVZInclusion`, the spectrum of `H^b` is contained in the spectrum of `H^a` whenever
`b ≤ a`. -/
public theorem HasHVZInclusion.spectrum_subset_of_le {H : SubHamiltonianFamily S}
    (hHVZ : H.HasHVZInclusion) {a b : A} (hba : b ≤ a) :
    (H.subOp b).spectrum ⊆ (H.subOp a).spectrum := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · exact Set.Subset.rfl
  · exact (hHVZ hlt).trans (LinearPMap.nonDiscreteSpectrum_subset_spectrum _)

/-- Under `HasHVZInclusion`, every threshold in `𝒯(H)` lies in the real non-discrete (essential)
spectrum of the total Hamiltonian `H^⊤`. -/
public theorem HasHVZInclusion.thresholdSet_subset_realNonDiscreteSpectrum_totalOp
    {H : SubHamiltonianFamily S} (hHVZ : H.HasHVZInclusion) :
    H.thresholdSet ⊆ H.totalOp.realNonDiscreteSpectrum := by
  intro r hr
  rcases (H.mem_thresholdSet_iff r).mp hr with ⟨a, ha2, hpt⟩
  have hne : a ≠ ⊤ := fun htop ↦ by
    have h1 : S.clusterCount a = 1 := (S.clusterCount_eq_one_iff a).mpr htop
    omega
  have hlt : a < ⊤ := lt_top_iff_ne_top.mpr hne
  exact hHVZ hlt ((H.subOp a).pointSpectrum_subset_spectrum hpt)

private lemma exists_twoCluster_ge_of_ne_top (S : GeneralizedNBodyStructure X A)
    {b : A} (hb : b ≠ ⊤) :
    ∃ a : A, b ≤ a ∧ S.clusterCount a = 2 := by
  have hfin := S.finite_index
  let _ : Fintype A := Fintype.ofFinite A
  classical
  let s : Finset A := Finset.univ.filter (fun c ↦ b ≤ c ∧ c ≠ ⊤)
  have hs : s.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, le_rfl, hb⟩⟩
  obtain ⟨a, ha_max⟩ := s.exists_maximal hs
  have ha_props := (Finset.mem_filter.mp ha_max.1).2
  refine ⟨a, ha_props.1, (S.clusterCount_eq_two_iff a).mpr ⟨ha_props.2, fun c hac ↦ ?_⟩⟩
  by_contra hc_top
  have hc_mem : c ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ c, ha_props.1.trans hac.le, hc_top⟩
  have hca : c ≤ a := ha_max.2 hc_mem hac.le
  exact hac.not_ge hca

/-- Under `HasHVZInclusion`, the two-cluster bottom never exceeds the three-cluster bottom:
`Σ_2(H) ≤ Σ_3(H)`. -/
public theorem HasHVZInclusion.twoClusterBottom_le_threeClusterBottom
    {H : SubHamiltonianFamily S} (hHVZ : H.HasHVZInclusion) :
    H.twoClusterBottom ≤ H.threeClusterBottom := by
  refine le_iInf fun b ↦ le_iInf fun hb3 ↦ le_iInf fun r ↦ le_iInf fun hr ↦ ?_
  have hb_ne_top : b ≠ ⊤ := fun htop ↦ by
    have h1 : S.clusterCount b = 1 := (S.clusterCount_eq_one_iff b).mpr htop
    omega
  obtain ⟨a, hba, ha2⟩ := exists_twoCluster_ge_of_ne_top S hb_ne_top
  have hr_a : (r : ℂ) ∈ (H.subOp a).spectrum := hHVZ.spectrum_subset_of_le hba hr
  exact iInf_le_of_le a (iInf_le_of_le ha2 (iInf_le_of_le r (iInf_le _ hr_a)))

end SubHamiltonianFamily

/-- The free generalized $N$-body sub-Hamiltonian family, given by `0` at `a = ⊥` and the free
Schrödinger operator `-Δ_{X^a}` on `L²(X^a, ℂ)` for `a ≠ ⊥`. -/
public def freeSubHamiltonianFamily (S : GeneralizedNBodyStructure X A)
    [∀ a : A, MeasurableSpace (S.internalSubspace a)]
    [∀ a : A, BorelSpace (S.internalSubspace a)] :
    SubHamiltonianFamily S where
  subOp a := by
    classical exact if a = ⊥ then 0 else freeSchrodingerOp (S.internalSubspace a)
  isSelfAdjoint_subOp a := by
    classical
    split_ifs with ha
    · exact LinearPMap.isSelfAdjoint_zero
    · exact isSelfAdjoint_freeSchrodingerOp (S.internalSubspace a)
  subOp_bot := by
    classical
    simp

/-- For any `a : A`, the free sub-Hamiltonian `(freeSubHamiltonianFamily S).subOp a` is `0` if
`a = ⊥` and `freeSchrodingerOp (S.internalSubspace a)` otherwise. -/
public theorem freeSubHamiltonianFamily_subOp_apply
    (S : GeneralizedNBodyStructure X A)
    [∀ a : A, MeasurableSpace (S.internalSubspace a)]
    [∀ a : A, BorelSpace (S.internalSubspace a)] [DecidableEq A] (a : A) :
    (freeSubHamiltonianFamily S).subOp a =
      if a = ⊥ then 0 else freeSchrodingerOp (S.internalSubspace a) := by
  unfold freeSubHamiltonianFamily
  split_ifs with h <;> simp [h]

/-- For `a ≠ ⊥`, the free sub-Hamiltonian `(freeSubHamiltonianFamily S).subOp a` is
`freeSchrodingerOp (S.internalSubspace a)`. -/
@[simp]
public theorem freeSubHamiltonianFamily_subOp_apply_of_ne_bot
    (S : GeneralizedNBodyStructure X A)
    [∀ a : A, MeasurableSpace (S.internalSubspace a)]
    [∀ a : A, BorelSpace (S.internalSubspace a)]
    {a : A} (ha : a ≠ ⊥) :
    (freeSubHamiltonianFamily S).subOp a = freeSchrodingerOp (S.internalSubspace a) := by
  classical
  change (if a = ⊥ then 0 else freeSchrodingerOp (S.internalSubspace a)) = _
  simp [ha]

private lemma spectrum_zero_linearPMap_subset {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (0 : H →ₗ.[ℂ] H).spectrum ⊆ ({0} : Set ℂ) := by
  intro z hz
  by_contra hz0
  have hz' : z ≠ 0 := by simpa using hz0
  rw [LinearPMap.mem_spectrum_iff, LinearPMap.mem_resolventSet_iff] at hz
  apply hz
  refine ⟨z⁻¹ • ContinuousLinearMap.id ℂ H, fun _ ↦ trivial, fun y ↦ ?_, fun x ↦ ?_⟩
  · simp only [LinearPMap.zero_apply, sub_zero, smul_apply, ContinuousLinearMap.id_apply,
      ← mul_smul, mul_inv_cancel₀ hz', one_smul]
  · simp only [LinearPMap.zero_apply, sub_zero, smul_apply, ContinuousLinearMap.id_apply,
      ← mul_smul, inv_mul_cancel₀ hz', one_smul]

private lemma spectrum_freeSchrodingerOp_eq_ofReal_Ici
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    (freeSchrodingerOp E).spectrum = Complex.ofReal '' Set.Ici (0 : ℝ) := by
  let f : E → ℝ := fun ξ ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2
  rw [freeSchrodingerOp_def, LinearPMap.spectrum_unitaryConj,
    MeasureTheory.spectrum_mulRealLp_eq_ofReal_essentialRange (volume : Measure E) f
      (by fun_prop)]
  congr 1
  have hess : essentialRange (volume : Measure E) f = closure (f '' Set.univ) :=
    MeasureTheory.essentialRange_eq_closure_image_of_continuousOn volume
      isOpen_univ (by simp) (fun U hU _ hUne ↦ hU.measure_ne_zero volume hUne)
      (by fun_prop : Continuous f).continuousOn
  rw [hess]
  have himg : f '' Set.univ = Set.Ici (0 : ℝ) := by
    ext r
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ici, f]
    constructor
    · rintro ⟨ξ, rfl⟩
      positivity
    · intro hr
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let t : ℝ := Real.sqrt r / (2 * Real.pi * ‖v‖)
      refine ⟨t • v, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
      calc
        4 * Real.pi ^ 2 * (t * ‖v‖) ^ 2
          = 4 * Real.pi ^ 2 * ((Real.sqrt r / (2 * Real.pi * ‖v‖)) * ‖v‖) ^ 2 := rfl
        _ = Real.sqrt r ^ 2 := by field_simp [Real.pi_ne_zero, hv_pos.ne']; ring
        _ = r := hsq
  rw [himg, isClosed_Ici.closure_eq]

private lemma pointSpectrum_freeSchrodingerOp_eq_empty
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    (freeSchrodingerOp E).pointSpectrum = ∅ := by
  let f : E → ℝ := fun ξ ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2
  rw [freeSchrodingerOp_def, LinearPMap.pointSpectrum_unitaryConj]
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  rcases (LinearPMap.mem_pointSpectrum_iff).mp hz with ⟨g, hg0, hgeig⟩
  by_cases him : z.im = 0
  · let r : ℝ := z.re
    have hzr : z = (r : ℂ) := Complex.ext rfl him
    rw [hzr] at hgeig
    have hnull : (volume : Measure E) (f ⁻¹' {r}) = 0 := by
      by_cases hr0 : r < 0
      · have hempty : f ⁻¹' {r} = ∅ := by
          ext ξ
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, f]
          have : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
          linarith
        rw [hempty, measure_empty]
      · push Not at hr0
        let rad : ℝ := Real.sqrt r / (2 * Real.pi)
        have hset : f ⁻¹' {r} = Metric.sphere (0 : E) rad := by
          ext ξ
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_sphere, dist_zero_right,
            f, rad]
          constructor
          · intro hξ
            have hnorm_sq : ‖ξ‖ ^ 2 = (Real.sqrt r / (2 * Real.pi)) ^ 2 := by
              have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
              field_simp [Real.pi_ne_zero]
              linarith
            have hrad0 : 0 ≤ Real.sqrt r / (2 * Real.pi) := by positivity
            exact sq_eq_sq₀ (norm_nonneg ξ) hrad0 |>.mp hnorm_sq
          · intro hξ
            rw [hξ]
            have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
            field_simp [Real.pi_ne_zero]
            linarith
        rw [hset]
        exact Measure.addHaar_sphere volume (0 : E) rad
    exact hg0 (MeasureTheory.no_eigenvalue_of_measure_preimage_eq_zero volume f hnull g hgeig)
  · have hae := (MeasureTheory.mulRealLp_apply_eq_smul_iff volume f g z).mp hgeig
    have hg_zero_ae : ((g : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [hae] with ξ hξ
      by_contra hne
      have hfz := hξ hne
      have him0 : ((f ξ : ℂ)).im = z.im := congrArg Complex.im hfz
      simp only [Complex.ofReal_im] at him0
      exact him him0.symm
    exact hg0 (Lp.ext (hg_zero_ae.trans (Lp.coeFn_zero ℂ 2 volume).symm))

private lemma nonDiscreteSpectrum_freeSchrodingerOp_eq_ofReal_Ici
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    (freeSchrodingerOp E).nonDiscreteSpectrum = Complex.ofReal '' Set.Ici (0 : ℝ) := by
  have hdisc : (freeSchrodingerOp E).discreteSpectrum = ∅ :=
    Set.eq_empty_of_subset_empty
      ((LinearPMap.discreteSpectrum_subset_pointSpectrum _).trans
        (by rw [pointSpectrum_freeSchrodingerOp_eq_empty]))
  rw [LinearPMap.nonDiscreteSpectrum_def, hdisc, Set.sdiff_empty,
    spectrum_freeSchrodingerOp_eq_ofReal_Ici]

/-- The free generalized $N$-body sub-Hamiltonian family satisfies the HVZ spectral inclusion
property: for every `b < a`, `σ(H₀^b) ⊆ σ_ess(H₀^a) = [0, ∞)`. -/
public theorem freeSubHamiltonianFamily_hasHVZInclusion
    (S : GeneralizedNBodyStructure X A)
    [∀ a : A, MeasurableSpace (S.internalSubspace a)]
    [∀ a : A, BorelSpace (S.internalSubspace a)] :
    (freeSubHamiltonianFamily S).HasHVZInclusion := by
  intro a b hba
  have ha_ne_bot : a ≠ ⊥ := hba.ne_bot
  have ha_sub_ne : S.internalSubspace a ≠ ⊥ := by
    intro hbot
    exact ha_ne_bot (S.internalSubspace_injective (hbot.trans S.internalSubspace_bot.symm))
  have _ : Nontrivial (S.internalSubspace a) := Submodule.nontrivial_iff_ne_bot.mpr ha_sub_ne
  rw [freeSubHamiltonianFamily_subOp_apply_of_ne_bot S ha_ne_bot,
    nonDiscreteSpectrum_freeSchrodingerOp_eq_ofReal_Ici]
  by_cases hb_bot : b = ⊥
  · subst hb_bot
    rw [(freeSubHamiltonianFamily S).subOp_bot]
    refine spectrum_zero_linearPMap_subset.trans ?_
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    exact ⟨0, Set.self_mem_Ici, Complex.ofReal_zero⟩
  · have hb_sub_ne : S.internalSubspace b ≠ ⊥ := by
      intro hbot
      exact hb_bot (S.internalSubspace_injective (hbot.trans S.internalSubspace_bot.symm))
    have _ : Nontrivial (S.internalSubspace b) := Submodule.nontrivial_iff_ne_bot.mpr hb_sub_ne
    rw [freeSubHamiltonianFamily_subOp_apply_of_ne_bot S hb_bot,
      spectrum_freeSchrodingerOp_eq_ofReal_Ici]

/-- A family of bounded Borel-measurable cluster potentials `V_c : X^c → ℝ` (`c : A`) on a
generalized $N$-body structure `S`, normalized by `V_⊥ = 0`. -/
public structure ClusterPotentialFamily (S : GeneralizedNBodyStructure X A)
    [∀ a : A, MeasurableSpace (S.internalSubspace a)]
    [∀ a : A, BorelSpace (S.internalSubspace a)] where
  /-- The cluster potential `V_c` depending on internal coordinates in `X^c`. -/
  potential : ∀ c : A, S.internalSubspace c → ℝ
  /-- The bottom cluster potential on `X^⊥ = {0}` vanishes. -/
  potential_bot : potential ⊥ = 0
  /-- Each cluster potential `V_c` is Borel measurable. -/
  measurable_potential : ∀ c : A, Measurable (potential c)
  /-- Each cluster potential `V_c` is uniformly bounded. -/
  bounded_potential : ∀ c : A, ∃ C : ℝ, ∀ y : S.internalSubspace c, |potential c y| ≤ C

/-- Orthogonal projection from `X^a` onto `X^c` whenever `c ≤ a`. -/
@[expose] public def internalProjBetween (S : GeneralizedNBodyStructure X A) {c a : A}
    (_hca : c ≤ a) : S.internalSubspace a →L[ℝ] S.internalSubspace c where
  toFun x := ⟨S.internalProj c (x : X), S.internalProj_mem c x⟩
  map_add' x y := Subtype.ext (map_add (S.internalProj c) (x : X) (y : X))
  map_smul' r x := Subtype.ext (map_smul (S.internalProj c) r (x : X))
  cont := (S.internalProj c).continuous.comp continuous_subtype_val |>.subtype_mk _

@[simp]
public theorem internalProjBetween_coe (S : GeneralizedNBodyStructure X A) {c a : A}
    (hca : c ≤ a) (x : S.internalSubspace a) :
    ((internalProjBetween S hca x : S.internalSubspace c) : X) = S.internalProj c (x : X) :=
  rfl

/-- Functoriality of orthogonal internal projections: for `c ≤ b ≤ a`, projecting `X^a → X^b`
and then `X^b → X^c` agrees with projecting `X^a → X^c`. -/
public theorem internalProjBetween_comp (S : GeneralizedNBodyStructure X A) {c b a : A}
    (hcb : c ≤ b) (hba : b ≤ a) (x : S.internalSubspace a) :
    internalProjBetween S hcb (internalProjBetween S hba x) =
      internalProjBetween S (hcb.trans hba) x := by
  ext1
  simp only [internalProjBetween_coe]
  have hdiff : (x : X) - S.internalProj b (x : X) ∈ S.externalSubspace c := by
    have hxt : (x : X) - S.internalProj b (x : X) = S.externalProj b (x : X) := by
      have hsum := S.internalProj_add_externalProj b (x : X)
      exact sub_eq_of_eq_add' hsum.symm
    rw [hxt]
    exact ((S.le_iff_externalSubspace_ge c b).mp hcb) (S.externalProj_mem b (x : X))
  have hproj_zero : S.internalProj c ((x : X) - S.internalProj b (x : X)) = 0 := by
    rw [S.internalProj_def, Submodule.starProjection_apply_eq_zero_iff]
    rw [S.externalSubspace_def] at hdiff
    exact hdiff
  rw [map_sub, sub_eq_zero] at hproj_zero
  exact hproj_zero.symm

/-- Total internal potential `V^a(x) = ∑_{c ≤ a} V_c(π^c x)` on `X^a`. -/
public def internalPotential (S : GeneralizedNBodyStructure X A)
    [∀ a : A, MeasurableSpace (S.internalSubspace a)]
    [∀ a : A, BorelSpace (S.internalSubspace a)]
    (V : ClusterPotentialFamily S) (a : A) (x : S.internalSubspace a) : ℝ := by
  have := S.finite_index
  let _ : Fintype A := Fintype.ofFinite A
  classical
  exact ∑ c : A, if h : c ≤ a then V.potential c (internalProjBetween S h x) else 0

/-- Inter-cluster potential `I_b^a(x) = ∑_{c ≤ a, c ≰ b} V_c(π^c x)` on `X^a` for `b, a : A`. -/
public def interClusterPotential (S : GeneralizedNBodyStructure X A)
    [∀ a : A, MeasurableSpace (S.internalSubspace a)]
    [∀ a : A, BorelSpace (S.internalSubspace a)]
    (V : ClusterPotentialFamily S) (b a : A) (x : S.internalSubspace a) : ℝ := by
  have := S.finite_index
  let _ : Fintype A := Fintype.ofFinite A
  classical
  exact ∑ c : A, if h : c ≤ a ∧ ¬ c ≤ b then V.potential c (internalProjBetween S h.1 x) else 0

/-- Inter-cluster potential decomposition: whenever `b ≤ a`, the total internal potential on `X^a`
splits as `V^a(x) = V^b(π_b^a x) + I_b^a(x)`. -/
public theorem internalPotential_eq_add_interClusterPotential
    (S : GeneralizedNBodyStructure X A)
    [∀ a : A, MeasurableSpace (S.internalSubspace a)]
    [∀ a : A, BorelSpace (S.internalSubspace a)]
    (V : ClusterPotentialFamily S) {b a : A} (hba : b ≤ a) (x : S.internalSubspace a) :
    internalPotential S V a x =
      internalPotential S V b (internalProjBetween S hba x) + interClusterPotential S V b a x := by
  unfold internalPotential interClusterPotential
  classical
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hca : c ≤ a
  · by_cases hcb : c ≤ b
    · simp [hca, hcb, internalProjBetween_comp]
    · simp [hca, hcb]
  · have hcb : ¬ c ≤ b := fun h ↦ hca (h.trans hba)
    simp [hca, hcb]

/-- Every internal potential `V^a` built from a bounded measurable `ClusterPotentialFamily`
belongs to `L^∞(X^a, ℝ)`. -/
public theorem memLp_internalPotential (S : GeneralizedNBodyStructure X A)
    [∀ a : A, MeasurableSpace (S.internalSubspace a)]
    [∀ a : A, BorelSpace (S.internalSubspace a)]
    (V : ClusterPotentialFamily S) (a : A) :
    MemLp (internalPotential S V a) (⊤ : ℝ≥0∞) (volume : Measure (S.internalSubspace a)) := by
  have := S.finite_index
  let _ : Fintype A := Fintype.ofFinite A
  classical
  have hmeas : Measurable (internalPotential S V a) := by
    unfold internalPotential
    refine Finset.measurable_sum _ fun c _ ↦ ?_
    by_cases hca : c ≤ a
    · simp only [hca, ↓reduceDIte]
      exact (V.measurable_potential c).comp (internalProjBetween S hca).continuous.measurable
    · simp only [hca, ↓reduceDIte]
      exact measurable_const
  choose C hC using V.bounded_potential
  refine memLp_top_of_bound hmeas.aestronglyMeasurable (∑ c : A, |C c|) (ae_of_all _ fun x ↦ ?_)
  unfold internalPotential
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  by_cases hca : c ≤ a
  · simp only [hca, ↓reduceDIte]
    exact (hC c _).trans (le_abs_self (C c))
  · simp [hca]

/-- The generalized $N$-body Schrödinger sub-Hamiltonian family associated with a bounded
measurable cluster potential family `V`: `H^⊥ = 0` and `H^a = -Δ_{X^a} + V^a` for `a ≠ ⊥`. -/
public def schrodingerSubHamiltonianFamily (S : GeneralizedNBodyStructure X A)
    [∀ a : A, MeasurableSpace (S.internalSubspace a)]
    [∀ a : A, BorelSpace (S.internalSubspace a)]
    (V : ClusterPotentialFamily S) :
    SubHamiltonianFamily S where
  subOp a := by
    classical exact if a = ⊥ then 0 else
      schrodingerHamiltonian (internalPotential S V a) (memLp_internalPotential S V a)
  isSelfAdjoint_subOp a := by
    classical
    split_ifs with ha
    · exact LinearPMap.isSelfAdjoint_zero
    · exact isSelfAdjoint_schrodingerHamiltonian _ _
  subOp_bot := by
    classical
    simp

/-- For `a ≠ ⊥`, the Schrödinger sub-Hamiltonian `(schrodingerSubHamiltonianFamily S V).subOp a`
is `schrodingerHamiltonian (internalPotential S V a) (memLp_internalPotential S V a)`. -/
@[simp]
public theorem schrodingerSubHamiltonianFamily_subOp_apply_of_ne_bot
    (S : GeneralizedNBodyStructure X A)
    [∀ a : A, MeasurableSpace (S.internalSubspace a)]
    [∀ a : A, BorelSpace (S.internalSubspace a)]
    (V : ClusterPotentialFamily S) {a : A} (ha : a ≠ ⊥) :
    (schrodingerSubHamiltonianFamily S V).subOp a =
      schrodingerHamiltonian (internalPotential S V a) (memLp_internalPotential S V a) := by
  classical
  change (if a = ⊥ then 0 else
    schrodingerHamiltonian (internalPotential S V a) (memLp_internalPotential S V a)) = _
  simp [ha]

/-- When all cluster potentials vanish identically, `schrodingerSubHamiltonianFamily` reduces to
`freeSubHamiltonianFamily`. -/
public theorem schrodingerSubHamiltonianFamily_zero_subOp
    (S : GeneralizedNBodyStructure X A)
    [∀ a : A, MeasurableSpace (S.internalSubspace a)]
    [∀ a : A, BorelSpace (S.internalSubspace a)]
    (V : ClusterPotentialFamily S) (hV0 : ∀ c : A, V.potential c = 0) (a : A) :
    (schrodingerSubHamiltonianFamily S V).subOp a = (freeSubHamiltonianFamily S).subOp a := by
  by_cases ha : a = ⊥
  · subst ha
    rw [(schrodingerSubHamiltonianFamily S V).subOp_bot, (freeSubHamiltonianFamily S).subOp_bot]
  · rw [schrodingerSubHamiltonianFamily_subOp_apply_of_ne_bot S V ha,
      freeSubHamiltonianFamily_subOp_apply_of_ne_bot S ha, schrodingerHamiltonian_def]
    have hpot0 : internalPotential S V a = 0 := by
      ext x
      unfold internalPotential
      classical
      simp [hV0]
    have hmul0 : potentialMulCLM (internalPotential S V a) (memLp_internalPotential S V a) = 0 := by
      ext1 f
      have hae : (potentialMulCLM (internalPotential S V a)
          (memLp_internalPotential S V a) f : S.internalSubspace a → ℂ) =ᵐ[volume] 0 := by
        filter_upwards [potentialMulCLM_apply_ae (internalPotential S V a)
          (memLp_internalPotential S V a) f] with x hx
        rw [hx, hpot0]
        simp
      exact Lp.ext (hae.trans (Lp.coeFn_zero ℂ 2 volume).symm)
    rw [hmul0]
    refine LinearPMap.ext ?_ ?_
    · simp [LinearPMap.add_domain, LinearMap.toPMap_domain]
    · intro x hx₁ hx₂
      change freeSchrodingerOp (S.internalSubspace a) ⟨x, hx₁.1⟩ +
        (0 : Lp ℂ 2 (volume : Measure (S.internalSubspace a))) =
        freeSchrodingerOp (S.internalSubspace a) ⟨x, hx₂⟩
      rw [add_zero]

end SubHamiltonian

end PaperLib.NBodyCluster

end
