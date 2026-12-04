module

public import PaperLib.Analysis.Sobolev.ContinuousBoundary
public import TauCeti.Analysis.Sobolev.W1p.Multiplication

import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Boundary Density of Whole-Space Test Functions in Continuous-Boundary Domains

This module establishes the boundary-density theorem for first-order Sobolev spaces on arbitrary
(possibly unbounded) open sets `Ω ⊆ F` with continuous boundary (`Set.HasContinuousBoundary`):
the restrictions `{φ|_Ω | φ ∈ C_c^∞(F)}` of whole-space test functions are dense in
`W^{1,p}(Ω, volume)` for `1 ≤ p < ∞`, and in particular in `H¹(Ω) = TauCeti.W1p volume Ω 2`.

The proof combines three steps:
1. **Smooth radial truncation**: multiplying any `u ∈ W^{1,p}(Ω, μ)` (`1 ≤ p < ∞`) by rescaled
   smooth bumps `x ↦ ψ (R⁻¹ • x)` converges to `u` in `W^{1,p}(Ω, μ)` as `R → ∞`, placing every
   Sobolev function in the closure of elements vanishing almost everywhere outside a closed ball.
2. **Partition of unity and interior/chart splitting**: covering `closure Ω ∩ closedBall 0 R` by
   finitely many interior balls (whose cutoff pieces lie in `W^{1,p}_0(Ω)` and hence are
   approximable by `C_c^∞(Ω) ⊆ C_c^∞(F)|_Ω`) and continuous boundary chart neighborhoods.
3. **Inward normal shift in chart coordinates**: on each boundary chart, pushing the localized
   function inward by `(δ, 0)` produces a Sobolev function on an open neighborhood `V_δ` of
   `closure (e_i '' Ω)`, which after cutoff and zero extension lies in `W^{1,p}(⊤)` and
   converges back to the chart piece in `W^{1,p}` as `δ ↓ 0` by `TauCeti.tendsto_affinePullbackLp`
   and strong continuity of `L^p` translations.

## Main declarations

* `TauCeti.W1p.tendsto_contDiffSMul_rescaled_bump_of_ne_top`,
  `TauCeti.W1p.tendsto_contDiffSMul_rescaled_bump`: radial bump truncation converges in
  `W^{1,p}(Ω, μ)` (`1 ≤ p < ∞`) and `W^{1,2}(Ω, volume)`.
* `TauCeti.W1p.mem_closure_ae_eq_zero_outside_closedBall_of_ne_top`,
  `TauCeti.W1p.mem_closure_ae_eq_zero_outside_closedBall`: any Sobolev function lies in the
  closure of elements vanishing almost everywhere outside some closed ball.
* `TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_hasContinuousBoundary_of_ne_top`,
  `TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_hasContinuousBoundary`: restrictions of
  whole-space test functions are dense in `W^{1,p}(Ω, volume)` (`1 ≤ p < ∞`) and
  `H¹(Ω) = W^{1,2}(Ω, volume)` for every open set `Ω` with continuous boundary.
* `TauCeti.W1p.denseRange_restrictL_of_euclidean_hasContinuousBoundary`: specialization to
  `EuclideanSpace ℝ (Fin (d + 1))` with tangential space `EuclideanSpace ℝ (Fin d)`.
* `Set.hasContinuousBoundary_euclidean_ball`, `TauCeti.W1p.nontrivial_of_nonempty`,
  `TauCeti.W1p.unitInterval_boundaryDensity_witness`,
  `TauCeti.W1p.euclid1_unitInterval_boundaryDensity_witness`,
  `TauCeti.W1p.euclid2_ball_boundaryDensity_witness`: Euclidean ball continuous-boundary bridge and
  concrete `[Nontrivial]` witnesses on `(0, 1) ⊆ ℝ`, `EuclideanSpace ℝ (Fin 1)`, and
  `ball 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal

namespace TauCeti.W1p

/-! ### Section 1: Smooth Radial Truncation on Arbitrary Open Sets -/

section RadialTruncation

private lemma exists_norm_fderiv_bump_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (ψ : ContDiffBump (0 : F)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : F, ‖fderiv ℝ ψ y‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((ψ.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).norm.bddAbove_range_of_hasCompactSupport (ψ.hasCompactSupport.fderiv ℝ).norm
  exact ⟨C, (norm_nonneg _).trans (hC ⟨0, rfl⟩), fun y ↦ hC ⟨y, rfl⟩⟩

private lemma norm_gradient_rescaled_bump_le_aux {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (ψ : ContDiffBump (0 : F)) {C : ℝ}
    (hC : ∀ y : F, ‖fderiv ℝ ψ y‖ ≤ C) (R : ℝ) (x : F) :
    ‖∇ (fun y : F ↦ ψ (R⁻¹ • y)) x‖ ≤ |R⁻¹| * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [norm_gradient_eq_norm_fderiv]
  have hfderiv : fderiv ℝ (fun y : F ↦ ψ (R⁻¹ • y)) x =
      (fderiv ℝ ψ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ F) :=
    (((ψ.contDiff (n := 1)).differentiable one_ne_zero (R⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul R⁻¹)).fderiv
  rw [hfderiv]
  calc ‖(fderiv ℝ ψ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ F)‖
      ≤ ‖fderiv ℝ ψ (R⁻¹ • x)‖ * ‖R⁻¹ • ContinuousLinearMap.id ℝ F‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C * (|R⁻¹| * ‖ContinuousLinearMap.id ℝ F‖) := by
        refine mul_le_mul (hC (R⁻¹ • x)) ?_ (norm_nonneg _) hC0
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ C * (|R⁻¹| * 1) := by gcongr; exact ContinuousLinearMap.norm_id_le
    _ = |R⁻¹| * C := by ring

private lemma rescaled_bump_eventuallyEq_one {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (ψ : ContDiffBump (0 : F)) {x : F} {R : ℝ}
    (hR : 0 < R) (hx : ‖x‖ + 1 < R * ψ.rIn) :
    (fun y : F ↦ ψ (R⁻¹ • y)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with y hy
  apply ψ.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    inv_mul_le_iff₀ hR]
  have hyx : ‖y‖ ≤ ‖x‖ + 1 := by
    calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 1 + ‖x‖ := add_le_add (mem_ball_iff_norm.mp hy).le le_rfl
      _ = ‖x‖ + 1 := add_comm _ _
  linarith

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Smooth radial bump truncation converges in `W^{1,p}(Ω, μ)`** for `1 ≤ p < ∞`: multiplying
`u ∈ W^{1,p}(Ω, μ)` by `x ↦ ψ (R⁻¹ • x)` converges to `u` as `R → ∞`. -/
theorem tendsto_contDiffSMul_rescaled_bump_of_ne_top {mu : Measure F} [mu.IsAddHaarMeasure]
    {Omega : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (ψ : ContDiffBump (0 : F)) {M : ℝ → ℝ} (hM : ∀ R, 0 ≤ M R)
    (hpsi : ∀ R, ContDiff ℝ ∞ (fun x : F ↦ ψ (R⁻¹ • x)))
    (hpsiM : ∀ R, ∀ x ∈ Omega, |ψ (R⁻¹ • x)| ≤ M R)
    (hgradM : ∀ R, ∀ x ∈ Omega, ‖∇ (fun y : F ↦ ψ (R⁻¹ • y)) x‖ ≤ M R)
    (u : W1p mu Omega p) :
    Tendsto (fun R : ℝ ↦ W1p.contDiffSMul (fun x ↦ ψ (R⁻¹ • x))
      (hpsi R) (hM R) (hpsiM R) (hgradM R) u) atTop (𝓝 u) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderiv_bump_le ψ
  let nu : Measure F := mu.restrict (Omega : Set F)
  let v : ℝ → W1p mu Omega p := fun R ↦
    W1p.contDiffSMul (fun x ↦ ψ (R⁻¹ • x)) (hpsi R) (hM R) (hpsiM R) (hgradM R) u
  have hval_tendsto : Tendsto (fun R : ℝ ↦ W1p.value (v R)) atTop (𝓝 (W1p.value u)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have heq : ∀ R : ℝ, eLpNorm (⇑(W1p.value (v R)) - ⇑(W1p.value u)) p nu =
        eLpNorm ((fun x ↦ ψ (R⁻¹ • x) • W1p.value u x) - ⇑(W1p.value u)) p nu := fun R ↦ by
      refine eLpNorm_congr_ae ?_
      filter_upwards [W1p.value_contDiffSMul_ae (hpsi R) (hM R) (hpsiM R) (hgradM R) u]
        with x hvR
      rw [Pi.sub_apply, Pi.sub_apply]
      exact congrArg (· - W1p.value u x) hvR
    refine (tendsto_congr heq).mpr ?_
    refine tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hp
      (Eventually.of_forall fun R ↦
        ((ψ.continuous.comp (continuous_const_smul R⁻¹)).aestronglyMeasurable).smul
          (Lp.aestronglyMeasurable _))
      (Lp.memLp (W1p.value u))
      (eventually_ge_atTop (1 : ℝ) |>.mono fun R _ ↦ Eventually.of_forall fun x ↦ by
        rw [smul_eq_mul, ← sub_one_mul, ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        have hbd : |ψ (R⁻¹ • x) - 1| ≤ 1 := abs_le.mpr
          ⟨by linarith [ψ.nonneg (x := R⁻¹ • x)], by linarith [ψ.le_one (x := R⁻¹ • x)]⟩
        exact mul_le_of_le_one_left (abs_nonneg _) hbd)
      (Eventually.of_forall fun x ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 ((‖x‖ + 1) / ψ.rIn))] with R hR
    have hR_pos : 0 < R := (lt_of_le_of_lt (le_max_left _ _) hR).trans_le' zero_le_one
    have hx_lt : ‖x‖ + 1 < R * ψ.rIn :=
      (div_lt_iff₀ ψ.rIn_pos).mp ((le_max_right _ _).trans_lt hR)
    simp only [(rescaled_bump_eventuallyEq_one ψ hR_pos hx_lt).eq_of_nhds, one_smul]
  have hgrad_tendsto : Tendsto (fun R : ℝ ↦ W1p.gradient (v R)) atTop (𝓝 (W1p.gradient u)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    let fGrad : ℝ → F → F := fun R x ↦
      ψ (R⁻¹ • x) • W1p.gradient u x + W1p.value u x • ∇ (fun y : F ↦ ψ (R⁻¹ • y)) x
    have heq : ∀ R : ℝ, eLpNorm (⇑(W1p.gradient (v R)) - ⇑(W1p.gradient u)) p nu =
        eLpNorm (fGrad R - ⇑(W1p.gradient u)) p nu := fun R ↦ by
      refine eLpNorm_congr_ae ?_
      filter_upwards [W1p.gradient_contDiffSMul_ae (hpsi R) (hM R) (hpsiM R) (hgradM R) u]
        with x hgR
      rw [Pi.sub_apply, Pi.sub_apply]
      exact congrArg (· - W1p.gradient u x) hgR
    refine (tendsto_congr heq).mpr ?_
    let bound : F → ℝ := fun x ↦ 2 * ‖W1p.gradient u x‖ + C * ‖W1p.value u x‖
    have hbound_mem : MemLp bound p nu :=
      ((Lp.memLp (W1p.gradient u)).norm.const_mul 2).add
        ((Lp.memLp (W1p.value u)).norm.const_mul C)
    refine tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hp
      (Eventually.of_forall fun R ↦ by
        have h1 : AEStronglyMeasurable (fun x ↦ ψ (R⁻¹ • x) • W1p.gradient u x) nu :=
          ((ψ.continuous.comp (continuous_const_smul R⁻¹)).aestronglyMeasurable).smul
            (Lp.aestronglyMeasurable _)
        have h2 : AEStronglyMeasurable (fun x ↦ W1p.value u x •
            ∇ (fun y : F ↦ ψ (R⁻¹ • y)) x) nu :=
          (Lp.aestronglyMeasurable _).smul
            ((ContDiff.continuous_gradient (hpsi R) (by simp)).aestronglyMeasurable)
        exact h1.add h2)
      hbound_mem
      (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR ↦ Eventually.of_forall fun x ↦ by
        rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hR_pos : 0 < R := by linarith
        have hinv : |R⁻¹| ≤ 1 := by
          rw [abs_of_pos (inv_pos.mpr hR_pos)]
          exact inv_le_one_of_one_le₀ hR
        have hsub : fGrad R x - W1p.gradient u x =
            (ψ (R⁻¹ • x) - 1) • W1p.gradient u x +
              W1p.value u x • ∇ (fun y : F ↦ ψ (R⁻¹ • y)) x := by
          dsimp only [fGrad]; rw [sub_smul, one_smul]; abel
        rw [hsub]
        have h1 : ‖(ψ (R⁻¹ • x) - 1) • W1p.gradient u x‖ ≤ ‖W1p.gradient u x‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          have hbd : |ψ (R⁻¹ • x) - 1| ≤ 1 := abs_le.mpr
            ⟨by linarith [ψ.nonneg (x := R⁻¹ • x)], by linarith [ψ.le_one (x := R⁻¹ • x)]⟩
          exact mul_le_of_le_one_left (norm_nonneg _) hbd
        have h2 : ‖W1p.value u x • ∇ (fun y : F ↦ ψ (R⁻¹ • y)) x‖ ≤ C * ‖W1p.value u x‖ := by
          rw [norm_smul]
          have hg := (norm_gradient_rescaled_bump_le_aux ψ hC R x).trans
            (mul_le_of_le_one_left hC0 hinv)
          calc ‖W1p.value u x‖ * ‖∇ (fun y : F ↦ ψ (R⁻¹ • y)) x‖
              ≤ ‖W1p.value u x‖ * C := mul_le_mul_of_nonneg_left hg (norm_nonneg _)
            _ = C * ‖W1p.value u x‖ := mul_comm _ _
        have hbd_nn : 0 ≤ bound x := add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
          (mul_nonneg hC0 (norm_nonneg _))
        rw [Real.norm_of_nonneg hbd_nn]
        calc ‖(ψ (R⁻¹ • x) - 1) • W1p.gradient u x +
                W1p.value u x • ∇ (fun y : F ↦ ψ (R⁻¹ • y)) x‖
            ≤ ‖(ψ (R⁻¹ • x) - 1) • W1p.gradient u x‖ +
              ‖W1p.value u x • ∇ (fun y : F ↦ ψ (R⁻¹ • y)) x‖ := norm_add_le _ _
          _ ≤ ‖W1p.gradient u x‖ + C * ‖W1p.value u x‖ := add_le_add h1 h2
          _ ≤ 2 * ‖W1p.gradient u x‖ + C * ‖W1p.value u x‖ := by
              linarith [norm_nonneg (W1p.gradient u x)])
      (Eventually.of_forall fun x ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 ((‖x‖ + 1) / ψ.rIn))] with R hR
    have hR_pos : 0 < R := (lt_of_le_of_lt (le_max_left _ _) hR).trans_le' zero_le_one
    have hx_lt : ‖x‖ + 1 < R * ψ.rIn :=
      (div_lt_iff₀ ψ.rIn_pos).mp ((le_max_right _ _).trans_lt hR)
    have hev := rescaled_bump_eventuallyEq_one ψ hR_pos hx_lt
    have hval1 : ψ (R⁻¹ • x) = 1 := hev.eq_of_nhds
    have hgrad0 : ∇ (fun y : F ↦ ψ (R⁻¹ • y)) x = 0 := by
      rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
    simp only [fGrad, hval1, one_smul, hgrad0, smul_zero, add_zero]
  exact W1p.tendsto_iff_value_gradient.mpr ⟨hval_tendsto, hgrad_tendsto⟩

/-- **Smooth radial bump truncation converges in `H¹(Ω) = W^{1,2}(Ω, volume)`** as `R → ∞`. -/
theorem tendsto_contDiffSMul_rescaled_bump {Omega : Opens F} (ψ : ContDiffBump (0 : F))
    {M : ℝ → ℝ} (hM : ∀ R, 0 ≤ M R)
    (hpsi : ∀ R, ContDiff ℝ ∞ (fun x : F ↦ ψ (R⁻¹ • x)))
    (hpsiM : ∀ R, ∀ x ∈ Omega, |ψ (R⁻¹ • x)| ≤ M R)
    (hgradM : ∀ R, ∀ x ∈ Omega, ‖∇ (fun y : F ↦ ψ (R⁻¹ • y)) x‖ ≤ M R)
    (u : W1p volume Omega 2) :
    Tendsto (fun R : ℝ ↦ W1p.contDiffSMul (fun x ↦ ψ (R⁻¹ • x))
      (hpsi R) (hM R) (hpsiM R) (hgradM R) u) atTop (𝓝 u) :=
  W1p.tendsto_contDiffSMul_rescaled_bump_of_ne_top (by norm_num) ψ hM hpsi hpsiM hgradM u

/-- For `1 ≤ p < ∞`, every `u ∈ W^{1,p}(Ω, μ)` belongs to the closure of elements vanishing
almost everywhere outside some closed ball `closedBall 0 R`. -/
theorem mem_closure_ae_eq_zero_outside_closedBall_of_ne_top {mu : Measure F}
    [mu.IsAddHaarMeasure] {Omega : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : W1p mu Omega p) :
    u ∈ closure {v : W1p mu Omega p |
      ∃ R : ℝ, 0 < R ∧ ∀ᵐ x ∂mu.restrict Omega, x ∉ closedBall (0 : F) R → W1p.value v x = 0} := by
  let ψ : ContDiffBump (0 : F) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderiv_bump_le ψ
  let M : ℝ → ℝ := fun R ↦ max 1 (|R⁻¹| * C)
  have hM : ∀ R, 0 ≤ M R := fun _ ↦ zero_le_one.trans (le_max_left _ _)
  have hpsi : ∀ R : ℝ, ContDiff ℝ ∞ (fun x : F ↦ ψ (R⁻¹ • x)) :=
    fun R ↦ ψ.contDiff.comp (contDiff_const_smul _)
  have hpsiM : ∀ R, ∀ x ∈ Omega, |ψ (R⁻¹ • x)| ≤ M R := fun R x _ ↦
    (abs_of_nonneg (ψ.nonneg (x := R⁻¹ • x))).symm ▸
      (ψ.le_one (x := R⁻¹ • x)).trans (le_max_left _ _)
  have hgradM : ∀ R, ∀ x ∈ Omega, ‖∇ (fun y : F ↦ ψ (R⁻¹ • y)) x‖ ≤ M R := fun R x _ ↦
    (norm_gradient_rescaled_bump_le_aux ψ hC R x).trans (le_max_right _ _)
  refine mem_closure_of_tendsto
    (W1p.tendsto_contDiffSMul_rescaled_bump_of_ne_top hp ψ hM hpsi hpsiM hgradM u) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  refine ⟨2 * R, by linarith, ?_⟩
  filter_upwards [W1p.value_contDiffSMul_ae (hpsi R) (hM R) (hpsiM R) (hgradM R) u] with x hx hxR
  have hx_lt : 2 * R < ‖x‖ := by simpa [mem_closedBall_zero_iff, not_le] using hxR
  have hψ0 : ψ (R⁻¹ • x) = 0 := ψ.zero_of_le_dist (by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)),
      show ψ.rOut = 2 from rfl, le_inv_mul_iff₀ (by linarith)]
    linarith)
  rw [hx, hψ0, zero_smul]

/-- Every `u ∈ H¹(Ω) = W^{1,2}(Ω, volume)` belongs to the closure of elements vanishing almost
everywhere outside some closed ball `closedBall 0 R`. -/
theorem mem_closure_ae_eq_zero_outside_closedBall {Omega : Opens F} (u : W1p volume Omega 2) :
    u ∈ closure {v : W1p volume Omega 2 | ∃ R : ℝ, 0 < R ∧
      ∀ᵐ x ∂volume.restrict Omega, x ∉ closedBall (0 : F) R → W1p.value v x = 0} :=
  W1p.mem_closure_ae_eq_zero_outside_closedBall_of_ne_top (by norm_num) u

end RadialTruncation

/-! ### Section 2: Chart-Localized Boundary Approximation and Density -/

section BoundaryChartApprox

private lemma restrictL_ofTestFunctionₗ_monoCLM {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Omega : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : 𝓓(Omega, ℝ)) :
    W1p.restrictL (mu := volume) (le_top : Omega ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ p (TestFunction.monoCLM ℝ φ)) =
      W1p.ofTestFunctionₗ volume Omega p φ := by
  refine W1p.ext_value (Lp.ext ?_)
  have hmono : ae (volume.restrict (Omega : Set F)) ≤
      ae (volume.restrict ((⊤ : Opens F) : Set F)) :=
    ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr le_top) le_rfl)
  filter_upwards [W1p.value_restrictL_ae (mu := volume) (p := p) (le_top : Omega ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ p (TestFunction.monoCLM ℝ φ)),
    (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⊤) (p := p)
      (TestFunction.monoCLM ℝ φ)).filter_mono hmono,
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Omega) (p := p) φ] with x h1 h2 h3
  rw [h1, h2, h3, TestFunction.monoCLM_apply]
  simp

private lemma w1p0Submodule_subset_closure_restrictL_range {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Omega : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    (w1p0Submodule volume Omega p : Set (W1p volume Omega p)) ⊆
      closure (Set.range (fun φ : 𝓓((⊤ : Opens F), ℝ) ↦
        W1p.restrictL (mu := volume) (le_top : Omega ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ p φ))) := by
  refine w1p0Submodule_subset_of_isClosed isClosed_closure fun φ ↦ ?_
  exact subset_closure ⟨TestFunction.monoCLM ℝ φ, restrictL_ofTestFunctionₗ_monoCLM φ⟩

private lemma norm_toLp_pair_zero {E : Type*} [NormedAddCommGroup E] {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖WithLp.toLp 2 (δ, (0 : E))‖ = δ := by
  rw [WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖δ‖ ^ 2 + ‖(0 : E)‖ ^ 2) = δ
  simp only [norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_of_nonneg hδ]
  exact Real.sqrt_sq hδ

private lemma ae_indicator_eq_zero_of_notMem {G H : Type*} [MeasurableSpace G]
    [TopologicalSpace G] [OpensMeasurableSpace G] [Zero H] {μ : Measure G} {Ω : Opens G}
    {K : Set G} {g : G → H} (hg : ∀ᵐ z ∂μ.restrict Ω, z ∉ K → g z = 0) :
    ∀ᵐ z ∂μ, z ∉ K → (Ω : Set G).indicator g z = 0 := by
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hg] with z hz hzK
  by_cases hzΩ : z ∈ (Ω : Set G)
  · rw [indicator_of_mem hzΩ, hz hzΩ hzK]
  · rw [indicator_of_notMem hzΩ]

private lemma exists_shift_top_of_chart_model {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {Ω : Opens (WithLp 2 (ℝ × E))} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsContinuousChartWith
      (AffineIsometryEquiv.refl ℝ _) φ a b)
    {K : Set (WithLp 2 (ℝ × E))} (hK : IsCompact K) (hKC : K ⊆ normalCylinder a b)
    (w : W1p volume Ω p) (hw : ∀ᵐ z ∂volume.restrict Ω, z ∉ K → W1p.value w z = 0)
    (hwg : ∀ᵐ z ∂volume.restrict Ω, z ∉ K → W1p.gradient w z = 0)
    {r₀ : ℝ} (hr₀C : cthickening r₀ K ⊆ normalCylinder a b) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ r₀) :
    let G := WithLp 2 (ℝ × E)
    let ν : G := WithLp.toLp 2 (δ, (0 : E))
    ∃ W : W1p volume ⊤ p,
      W1p.value (W1p.restrictL (le_top : Ω ≤ ⊤) W) =ᵐ[volume.restrict Ω]
        (fun z ↦ (Ω : Set G).indicator (W1p.value w : G → ℝ) (z + ν)) ∧
      W1p.gradient (W1p.restrictL (le_top : Ω ≤ ⊤) W) =ᵐ[volume.restrict Ω]
        (fun z ↦ (Ω : Set G).indicator (W1p.gradient w : G → G) (z + ν)) := by
  let G := WithLp 2 (ℝ × E)
  let ν : G := WithLp.toLp 2 (δ, (0 : E))
  let S : Set G := (· + ν) ⁻¹' K
  have hS_cpt : IsCompact S := (Homeomorph.addRight ν).isClosedEmbedding.isCompact_preimage hK
  let U : Opens G := ⟨normalCylinder a b ∩ (· + ν) ⁻¹' (Ω : Set G),
    (isOpen_normalCylinder a b).inter (Ω.isOpen.preimage (continuous_id.add continuous_const))⟩
  let O : Opens G := ⟨Sᶜ, hS_cpt.isClosed.isOpen_compl⟩
  let V : Opens G := U ⊔ O
  have hclV : closure (Ω : Set G) ⊆ (V : Set G) := fun z hz ↦ by
    by_cases hzS : z ∈ S
    · left
      have hzK : z + ν ∈ K := hzS
      have hz_cyl : z ∈ normalCylinder a b := by
        refine hr₀C (Metric.mem_cthickening_iff.mpr ?_)
        refine (Metric.infEDist_le_edist_of_mem hzK).trans ?_
        rw [edist_dist, dist_eq_norm, show z - (z + ν) = -ν by abel, norm_neg,
          norm_toLp_pair_zero hδ_pos.le]
        exact ENNReal.ofReal_le_ofReal hδ_le
      have hφ_le : φ z.snd ≤ z.fst := by
        have hmem : z ∈ (AffineIsometryEquiv.refl ℝ G) '' closure (Ω : Set G) ∩
            normalCylinder a b := ⟨by simpa using hz, hz_cyl⟩
        rw [hchart.image_closure_inter_normalCylinder] at hmem
        exact hmem.1
      have hz_shift : z + ν ∈ (Ω : Set G) := by
        have hz_shift_C : AffineIsometryEquiv.refl ℝ G (z + ν) ∈ normalCylinder a b := hKC hzK
        rw [hchart.mem_iff hz_shift_C]
        change φ (z + ν).snd < (z + ν).fst
        rw [WithLp.add_fst, WithLp.add_snd]
        simp only [ν, WithLp.toLp_fst, WithLp.toLp_snd, add_zero]
        linarith
      exact ⟨hz_cyl, hz_shift⟩
    · right; exact hzS
  have hΩV : Ω ≤ V := subset_closure.trans hclV
  let f : G → ℝ := fun z ↦ (Ω : Set G).indicator (W1p.value w : G → ℝ) (z + ν)
  let g : G → G := fun z ↦ (Ω : Set G).indicator (W1p.gradient w : G → G) (z + ν)
  have hweakU : HasWeakFDerivOn volume U f (fun z ↦ innerSL ℝ (g z)) := by
    have hmaps : MapsTo (· + ν) U Ω := fun _ hz ↦ hz.2
    refine (((W1p.hasWeakFDerivOn w).comp_add_right hmaps).congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hz
      simp only [f, indicator_of_mem (hmaps hz)]
    · filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hz
      simp only [g, indicator_of_mem (hmaps hz)]
  have h_tr_val := ae_indicator_eq_zero_of_notMem hw
  have h_tr_grad := ae_indicator_eq_zero_of_notMem hwg
  have hqmp := (measurePreserving_add_right (volume : Measure G) ν).quasiMeasurePreserving
  have hweakO : HasWeakFDerivOn volume O f (fun z ↦ innerSL ℝ (g z)) := by
    have hfO : (0 : G → ℝ) =ᵐ[volume.restrict O] f := by
      filter_upwards [ae_restrict_of_ae (hqmp.ae h_tr_val),
        ae_restrict_mem O.isOpen.measurableSet] with z hz hzO
      exact (hz hzO).symm
    have hgO : (0 : G → G →L[ℝ] ℝ) =ᵐ[volume.restrict O] fun z ↦ innerSL ℝ (g z) := by
      filter_upwards [ae_restrict_of_ae (hqmp.ae h_tr_grad),
        ae_restrict_mem O.isOpen.measurableSet] with z hz hzO
      dsimp only [g]; rw [Pi.zero_apply, hz hzO, map_zero]
    exact (hasWeakFDerivOn_zero.congr_ae hfO).congr_ae_deriv hgO
  have hweakV : HasWeakFDerivOn volume V f (fun z ↦ innerSL ℝ (g z)) := hweakU.sup hweakO
  have hf_mem : MemLp f p (volume.restrict V) :=
    (((memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr
      (Lp.memLp (W1p.value w))).comp_measurePreserving
        (measurePreserving_add_right volume ν)).restrict _
  have hg_mem : MemLp g p (volume.restrict V) :=
    (((memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr
      (Lp.memLp (W1p.gradient w))).comp_measurePreserving
        (measurePreserving_add_right volume ν)).restrict _
  let wV : W1p volume V p := W1p.mk (hf_mem.toLp f) (hg_mem.toLp g)
    ((hweakV.congr_ae hf_mem.coeFn_toLp.symm).congr_ae_deriv
      (hg_mem.coeFn_toLp.mono fun z hz ↦ by simp only [hz]))
  have hwV_val : W1p.value wV = hf_mem.toLp f := W1p.value_mk _ _ _
  have hwV_grad : W1p.gradient wV = hg_mem.toLp g := W1p.gradient_mk _ _ _
  let Kδ : Set G := closure (Ω : Set G) ∩ S
  obtain ⟨θ, Mθ, hθ, -, hθ1, hθ_cpt, hθ_ts, hMθ0, hθM, hθgM⟩ :=
    (hS_cpt.inter_left isClosed_closure).exists_contDiff_cutoff_with_bounds V.isOpen
      (fun _ hz ↦ hclV hz.1)
  have hθM' : ∀ z ∈ (V : Set G), |θ z| ≤ Mθ := fun z _ ↦ hθM z
  have hθgM' : ∀ z ∈ (V : Set G), ‖∇ θ z‖ ≤ Mθ := fun z _ ↦ hθgM z
  let θw : W1p volume V p := W1p.contDiffSMul θ hθ hMθ0 hθM' hθgM' wV
  have hθw_mem : θw ∈ w1p0Submodule volume V p :=
    W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport hp hθ hMθ0 hθM' hθgM' hθ_cpt hθ_ts wV
  let W : W1p volume ⊤ p := (W1p0.extendByZeroL (le_top : V ≤ ⊤) ⟨θw, hθw_mem⟩).1
  have hres_eq : W1p.restrictL (le_top : Ω ≤ ⊤) W = W1p.restrictL hΩV wV := by
    refine W1p.ext_value (Lp.ext ?_)
    have hW_val := W1p0.value_extendByZeroL (mu := volume) (p := p) (le_top : V ≤ ⊤) ⟨θw, hθw_mem⟩
    have hext_coe := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤))
      (coeFn_extendByZeroLpₗᵢ ℝ V.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : V ≤ ⊤)) (W1p.value θw))
    filter_upwards [W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) W,
      W1p.value_restrictL_ae hΩV wV, hext_coe,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩV)
        (W1p.value_contDiffSMul_ae hθ hMθ0 hθM' hθgM' wV),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩV) hf_mem.coeFn_toLp,
      ae_restrict_of_ae (hqmp.ae h_tr_val),
      ae_restrict_mem Ω.isOpen.measurableSet] with z hW1 hwV1 hExt hθw hf_ae hzS0 hzΩ
    rw [hW1, hwV1]
    have hW_coe : W1p.value W z = (V : Set G).indicator (W1p.value θw : G → ℝ) z := by
      change W1p.value (W1p0.extendByZeroL (le_top : V ≤ ⊤) ⟨θw, hθw_mem⟩ : W1p volume ⊤ p) z = _
      rw [hW_val]; exact hExt
    rw [hW_coe, indicator_of_mem (hΩV hzΩ), hθw, hwV_val, hf_ae, smul_eq_mul]
    by_cases hzS : z ∈ S
    · rw [show θ z = 1 from interior_subset (hθ1 ⟨subset_closure hzΩ, hzS⟩), one_mul]
    · rw [show f z = 0 from hzS0 hzS, mul_zero]
  refine ⟨W, ?_, ?_⟩
  · rw [hres_eq]
    filter_upwards [W1p.value_restrictL_ae hΩV wV,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩV) hf_mem.coeFn_toLp]
      with z h1 h2; rw [h1, hwV_val, h2]
  · rw [hres_eq]
    filter_upwards [W1p.gradient_restrictL_ae hΩV wV,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩV) hg_mem.coeFn_toLp]
      with z h1 h2; rw [h1, hwV_grad, h2]

private lemma tendsto_value_restrict_of_ae_indicator_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {Ω : Opens E} {ν : ℕ → E}
    (hν : Tendsto ν atTop (𝓝 0)) (f : Lp ℝ p (volume.restrict Ω))
    {seq : ℕ → Lp ℝ p (volume.restrict Ω)}
    (hseq : ∀ n, (seq n : E → ℝ) =ᵐ[volume.restrict Ω]
      fun z ↦ (Ω : Set E).indicator (f : E → ℝ) (z + ν n)) :
    Tendsto seq atTop (𝓝 f) := by
  let ext_val : Lp ℝ p (volume.restrict ((⊤ : Opens E) : Set E)) :=
    extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr le_top) f
  have hext_val_ae : (ext_val : E → ℝ) =ᵐ[volume] (Ω : Set E).indicator (f : E → ℝ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) f
  have hmeas_le : volume.restrict (Ω : Set E) ≤
      (1 : ℝ≥0∞) • volume.restrict ((⊤ : Opens E) : Set E) := by
    simpa only [one_smul] using
      Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤))
  let resVal : Lp ℝ p (volume.restrict ((⊤ : Opens E) : Set E)) →L[ℝ] Lp ℝ p (volume.restrict Ω) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top hmeas_le
  have htop_lim : Tendsto (fun n ↦ affinePullbackLp volume p
      (ContinuousLinearEquiv.refl ℝ E) (ν n) ext_val) atTop (𝓝 ext_val) :=
    tendsto_affinePullbackLp hp tendsto_const_nhds hν ext_val
  have hres_eq_n : ∀ n, resVal (affinePullbackLp volume p
      (ContinuousLinearEquiv.refl ℝ E) (ν n) ext_val) = seq n := fun n ↦ Lp.ext <| by
    have hmono : ae (volume.restrict (Ω : Set E)) ≤
        ae (volume.restrict ((⊤ : Opens E) : Set E)) :=
      ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr le_top) le_rfl)
    have hqmp := (measurePreserving_add_right (volume : Measure E) (ν n)).quasiMeasurePreserving
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hmeas_le
        (affinePullbackLp volume p (ContinuousLinearEquiv.refl ℝ E) (ν n) ext_val),
      (affinePullbackLp_ae (ContinuousLinearEquiv.refl ℝ E) (ν n) ext_val).filter_mono hmono,
      ae_restrict_of_ae (hqmp.ae hext_val_ae), hseq n] with z h1 h2 h3 h4
    rw [h1, h2]
    change (ext_val : E → ℝ) (z + ν n) = seq n z
    exact h3.trans h4.symm
  have hres_eq_0 : resVal ext_val = f := Lp.ext <| by
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hmeas_le ext_val,
      coeFn_extendByZeroLpₗᵢ_restrict ℝ Ω.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) f] with z h1 h2
    exact h1.trans h2
  simpa only [Function.comp_def, hres_eq_n, hres_eq_0] using
    (resVal.continuous.tendsto ext_val).comp htop_lim

private lemma tendsto_lp_restrict_of_ae_indicator_add {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {Ω : Opens E} {ν : ℕ → E} (hν : Tendsto ν atTop (𝓝 0)) (f : Lp H p (volume.restrict Ω))
    {seq : ℕ → Lp H p (volume.restrict Ω)}
    (hseq : ∀ n, (seq n : E → H) =ᵐ[volume.restrict Ω]
      fun z ↦ (Ω : Set E).indicator (f : E → H) (z + ν n)) :
    Tendsto seq atTop (𝓝 f) := by
  have h_mem : MemLp ((Ω : Set E).indicator (f : E → H)) p (volume : Measure E) :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr (Lp.memLp f)
  let ext_f : Lp H p (volume : Measure E) := h_mem.toLp _
  have hmeas_le : volume.restrict (Ω : Set E) ≤ (1 : ℝ≥0∞) • (volume : Measure E) := by
    simpa only [one_smul] using Measure.restrict_le_self
  let res : Lp H p (volume : Measure E) →L[ℝ] Lp H p (volume.restrict Ω) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top hmeas_le
  have htop_lim : Tendsto (fun n ↦ (volume : Measure E).translateLp p (ν n) ext_f)
      atTop (𝓝 ext_f) := by
    have hc := (Measure.continuous_translateLp (mu := (volume : Measure E)) hp ext_f).tendsto 0
    rw [Measure.translateLp_zero] at hc
    exact hc.comp hν
  have hres_eq_n : ∀ n, res ((volume : Measure E).translateLp p (ν n) ext_f) = seq n :=
    fun n ↦ Lp.ext <| by
      have hqmp := (measurePreserving_add_right (volume : Measure E) (ν n)).quasiMeasurePreserving
      filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hmeas_le
          ((volume : Measure E).translateLp p (ν n) ext_f),
        ae_restrict_of_ae (Measure.coeFn_translateLp (mu := (volume : Measure E)) (ν n) ext_f),
        ae_restrict_of_ae (hqmp.ae h_mem.coeFn_toLp), hseq n] with z h1 h2 h3 h4
      rw [h1, h2, Function.comp_apply]
      exact h3.trans h4.symm
  have hres_eq_0 : res ext_f = f := Lp.ext <| by
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hmeas_le ext_f,
      ae_restrict_of_ae h_mem.coeFn_toLp, ae_restrict_mem Ω.isOpen.measurableSet] with z h1 h2 hzΩ
    rw [h1, h2, indicator_of_mem hzΩ]
  simpa only [Function.comp_def, hres_eq_n, hres_eq_0] using
    (res.continuous.tendsto ext_f).comp htop_lim

private lemma mem_closure_restrictL_of_chart_model {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {Ω : Opens (WithLp 2 (ℝ × E))} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsContinuousChartWith
      (AffineIsometryEquiv.refl ℝ _) φ a b)
    {K : Set (WithLp 2 (ℝ × E))} (hK : IsCompact K) (hKC : K ⊆ normalCylinder a b)
    {w : W1p volume Ω p}
    (hw : ∀ᵐ z ∂volume.restrict Ω, z ∉ K → W1p.value w z = 0) :
    w ∈ closure (Set.range (fun ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) ↦
      W1p.restrictL (mu := volume) (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p ψ))) := by
  let G := WithLp 2 (ℝ × E)
  have hwg : ∀ᵐ z ∂volume.restrict Ω, z ∉ K → W1p.gradient w z = 0 :=
    W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed hK.isClosed hw
  obtain ⟨r₀, hr₀, hr₀C⟩ := hK.exists_cthickening_subset_open (isOpen_normalCylinder a b) hKC
  let δ : ℕ → ℝ := fun n ↦ (r₀ / 2) * (1 / ((n : ℝ) + 1))
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp only [δ]; positivity
  have hδ_le : ∀ n, δ n ≤ r₀ := fun n ↦ by
    dsimp only [δ]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    nlinarith
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, mul_zero] using
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let ν : ℕ → G := fun n ↦ WithLp.toLp 2 (δ n, (0 : E))
  have hν_norm : ∀ n, ‖ν n‖ = δ n := fun n ↦ norm_toLp_pair_zero (hδ_pos n).le
  have hν_lim : Tendsto ν atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [hν_norm] using hδ_lim
  choose W hW_val hW_grad using fun n : ℕ ↦
    exists_shift_top_of_chart_model hp hchart hK hKC w hw hwg hr₀C (hδ_pos n) (hδ_le n)
  have hW_mem : ∀ n, W1p.restrictL (le_top : Ω ≤ ⊤) (W n) ∈
      closure (Set.range (fun ψ : 𝓓((⊤ : Opens G), ℝ) ↦
        W1p.restrictL (mu := volume) (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p ψ))) := by
    intro n
    have him := image_closure_subset_closure_image
      (W1p.restrictL (mu := volume) (p := p) (le_top : Ω ≤ ⊤)).continuous
      (mem_image_of_mem _ (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (E := G) hp (W n)))
    rwa [← Set.range_comp] at him
  exact isClosed_closure.mem_of_tendsto (W1p.tendsto_iff_value_gradient.mpr
      ⟨tendsto_value_restrict_of_ae_indicator_add hp hν_lim (W1p.value w) hW_val,
       tendsto_lp_restrict_of_ae_indicator_add hp hν_lim (W1p.gradient w) hW_grad⟩)
    (Eventually.of_forall hW_mem)

private lemma mem_closure_restrictL_of_chart {F E : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Omega : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Omega : Set F).IsContinuousChartWith e φ a b)
    {η : F → ℝ} (hη : ContDiff ℝ ∞ η) {M : ℝ} (hM : 0 ≤ M)
    (hηM : ∀ x ∈ Omega, |η x| ≤ M) (hηgM : ∀ x ∈ Omega, ‖∇ η x‖ ≤ M)
    (hη_ts : tsupport η ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Omega p) :
    W1p.contDiffSMul η hη hM hηM hηgM u ∈
      closure (Set.range (fun ψ : 𝓓((⊤ : Opens F), ℝ) ↦
        W1p.restrictL (mu := volume) (le_top : Omega ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p ψ))) := by
  have hfin_E : FiniteDimensional ℝ E := by
    let ι : E →ₗ[ℝ] F :=
      { toFun := fun y ↦ e.linearIsometryEquiv.symm (WithLp.toLp 2 ((0 : ℝ), y))
        map_add' := fun y₁ y₂ ↦ by rw [← map_add]; congr 1; apply WithLp.ofLp_injective 2; simp
        map_smul' := fun c y ↦ by rw [← map_smul]; congr 1; apply WithLp.ofLp_injective 2; simp }
    exact FiniteDimensional.of_injective ι fun y₁ y₂ h ↦ by
      simpa [ι] using congrArg WithLp.snd (e.linearIsometryEquiv.symm.injective h)
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let G := WithLp 2 (ℝ × E)
  let Ω' : Opens G := ⟨e '' (Omega : Set F), e.toHomeomorph.isOpenMap _ Omega.isOpen⟩
  have hUV : (Ω' : Set G) = e.symm ⁻¹' (Omega : Set F) := by
    change e '' (Omega : Set F) = e.symm ⁻¹' (Omega : Set F)
    ext z; exact ⟨fun ⟨_, hx, hxz⟩ ↦ hxz ▸ by simpa using hx,
      fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩
  have hVU : (Omega : Set F) = e ⁻¹' (Ω' : Set G) := by
    change (Omega : Set F) = e ⁻¹' (e '' (Omega : Set F)); ext x; simp
  have hchart' : (Ω' : Set G).IsContinuousChartWith (AffineIsometryEquiv.refl ℝ G) φ a b :=
    (Set.isContinuousChartWith_def ..).mpr ⟨hchart.height_pos, hchart.radius_pos, hchart.continuous,
      by
        change id '' (e '' (Omega : Set F)) ∩ normalCylinder a b =
          {z : G | φ z.snd < z.fst} ∩ normalCylinder a b
        rw [image_id, hchart.image_inter_normalCylinder]⟩
  have hK : IsCompact (e '' tsupport η) :=
    (isCompact_of_isClosed_isBounded (isClosed_tsupport η)
      ((e.antilipschitzWith.isBounded_preimage (isBounded_normalCylinder a b)).subset
        hη_ts)).image e.continuous
  let K : Set G := e '' tsupport η
  have hKC : K ⊆ normalCylinder a b := image_subset_iff.mpr hη_ts
  let v := W1p.contDiffSMul η hη hM hηM hηgM u
  let w : W1p volume Ω' p := W1p.compAffineIsometryEquivL e.symm hUV v
  have hw_zero : ∀ᵐ z ∂volume.restrict Ω', z ∉ K → W1p.value w z = 0 := by
    have hqmp := e.symm.measurePreserving.quasiMeasurePreserving.restrict
      (s := (Ω' : Set G)) (t := (Omega : Set F)) (fun z (hz : z ∈ (Ω' : Set G)) ↦ by
        change z ∈ e.symm ⁻¹' (Omega : Set F)
        rwa [← hUV])
    filter_upwards [W1p.value_compAffineIsometryEquivL_ae e.symm hUV v,
      hqmp.ae (W1p.value_contDiffSMul_ae hη hM hηM hηgM u)] with z h1 h2 hzK
    rw [h1, h2]
    have hη0 : η (e.symm z) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
      hzK ⟨e.symm z, hmem, e.apply_symm_apply z⟩
    rw [hη0, zero_smul]
  have hw_mem := mem_closure_restrictL_of_chart_model hp hchart' hK hKC hw_zero
  let T : W1p volume Ω' p →L[ℝ] W1p volume Omega p := W1p.compAffineIsometryEquivL e hVU
  have hTv : T w = v :=
    W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e.symm hUV hVU v
  change v ∈ _
  rw [← hTv]
  have he_cd : ContDiff ℝ ∞ (e : F → G) := by
    have he_eq : (e : F → G) = fun x ↦ e.linearIsometryEquiv x + e 0 := funext fun x ↦ by
      simpa using e.map_vadd 0 x
    rw [he_eq]
    exact e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add
      contDiff_const
  have hT_sub : T '' Set.range (fun ψ : 𝓓((⊤ : Opens G), ℝ) ↦
      W1p.restrictL (mu := volume) (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p ψ)) ⊆
      Set.range (fun φ : 𝓓((⊤ : Opens F), ℝ) ↦
        W1p.restrictL (mu := volume) (le_top : Omega ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)) := by
    rintro _ ⟨_, ⟨ψ, rfl⟩, rfl⟩
    let ψ' : 𝓓((⊤ : Opens F), ℝ) :=
      ⟨fun x ↦ ψ (e x), ψ.contDiff.comp he_cd,
        ψ.hasCompactSupport.comp_homeomorph e.toHomeomorph, subset_univ _⟩
    refine ⟨ψ', W1p.ext_value (Lp.ext ?_)⟩
    have hqmp := e.measurePreserving.quasiMeasurePreserving.restrict
      (s := (Omega : Set F)) (t := (Ω' : Set G)) (fun x (hx : x ∈ (Omega : Set F)) ↦ by
        change x ∈ e ⁻¹' (Ω' : Set G)
        rwa [← hVU])
    have hmono' : ae (volume.restrict (Ω' : Set G)) ≤
        ae (volume.restrict ((⊤ : Opens G) : Set G)) :=
      ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr le_top) le_rfl)
    have hmono : ae (volume.restrict (Omega : Set F)) ≤
        ae (volume.restrict ((⊤ : Opens F) : Set F)) :=
      ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr le_top) le_rfl)
    filter_upwards [W1p.value_compAffineIsometryEquivL_ae e hVU
        (W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p ψ)),
      hqmp.ae (W1p.value_restrictL_ae (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p ψ)),
      hqmp.ae ((W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⊤) (p := p) ψ).filter_mono
        hmono'),
      W1p.value_restrictL_ae (le_top : Omega ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p ψ'),
      (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⊤) (p := p) ψ').filter_mono hmono]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]; rfl
  exact (closure_mono hT_sub) (image_closure_subset_closure_image T.continuous
    (mem_image_of_mem T hw_mem))

/-- **Density of restrictions of whole-space test functions on continuous-boundary domains**:
for `1 ≤ p < ∞`, if `Omega ⊆ F` is open with continuous boundary (`Set.HasContinuousBoundary E`),
then `{φ|_Omega | φ ∈ C_c^∞(F)}` is dense in `W^{1,p}(Omega, volume)`. -/
theorem denseRange_restrictL_ofTestFunctionₗ_top_of_hasContinuousBoundary_of_ne_top
    {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Omega : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hΩ : (Omega : Set F).HasContinuousBoundary E) :
    DenseRange (fun φ : 𝓓((⊤ : Opens F), ℝ) ↦
      W1p.restrictL (mu := volume) (le_top : Omega ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)) := by
  classical
  let Rng : Set (W1p volume Omega p) := Set.range (fun φ : 𝓓((⊤ : Opens F), ℝ) ↦
    W1p.restrictL (mu := volume) (le_top : Omega ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ))
  let S_cl : ClosedSubmodule ℝ (W1p volume Omega p) :=
    (LinearMap.range ((W1p.restrictL (mu := volume) (p := p)
      (le_top : Omega ≤ ⊤)).toLinearMap.comp (W1p.ofTestFunctionₗ volume ⊤ p))).closure
  have hRng_eq : (S_cl : Set (W1p volume Omega p)) = closure Rng := by
    rw [Submodule.coe_closure, LinearMap.coe_range]; rfl
  intro u
  rw [← hRng_eq]
  have htrunc := W1p.mem_closure_ae_eq_zero_outside_closedBall_of_ne_top hp u
  refine closure_minimal (fun v hv ↦ ?_) S_cl.isClosed htrunc
  obtain ⟨R, -, hv_zero⟩ := hv
  let K : Set F := closure (Omega : Set F) ∩ closedBall 0 R
  have hK_closed : IsClosed K := isClosed_closure.inter isClosed_closedBall
  have hK : IsCompact K := (isCompact_closedBall 0 R).inter_left isClosed_closure
  have hcover_loc : ∀ x : K, ∃ U : Set F, IsOpen U ∧ x.1 ∈ U ∧ Bornology.IsBounded U ∧
      (U ⊆ Omega ∨ ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
        (Omega : Set F).IsContinuousChartWith e φ a b ∧ U = e ⁻¹' normalCylinder a b) := by
    rintro ⟨x, hxK⟩
    by_cases hxΩ : x ∈ (Omega : Set F)
    · exact ⟨(Omega : Set F) ∩ ball x 1, Omega.isOpen.inter isOpen_ball,
        ⟨hxΩ, mem_ball_self zero_lt_one⟩, isBounded_ball.subset inter_subset_right,
        Or.inl inter_subset_left⟩
    · have hx_fr : x ∈ frontier (Omega : Set F) := ⟨hxK.1, by rwa [Omega.isOpen.interior_eq]⟩
      obtain ⟨e, φ, a, b, hex, hchart⟩ := ((Set.hasContinuousBoundaryAt_iff ..).mp
        (((Set.hasContinuousBoundary_iff ..).mp hΩ).2 x hx_fr))
      exact ⟨e ⁻¹' normalCylinder a b, (isOpen_normalCylinder a b).preimage e.continuous,
        by simpa [hex] using zero_mem_normalCylinder (E := E) hchart.height_pos hchart.radius_pos,
        e.antilipschitzWith.isBounded_preimage (isBounded_normalCylinder a b),
        Or.inr ⟨e, φ, a, b, hchart, rfl⟩⟩
  choose U ho hxU hbound hpiece using hcover_loc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U ho fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  let V : t → Set F := fun i ↦ U i.1
  have hV : K ⊆ ⋃ i : t, V i := fun x hx ↦
    let ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx); mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, F) hK_closed V
    (fun i ↦ ho i.1) hV
  have hdiff (i : t) : ContDiff ℝ ∞ (ρ i) := contMDiff_iff_contDiff.mp (ρ i).contMDiff
  have hcpt (i : t) : HasCompactSupport (ρ i) :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hbound i.1).subset (hρ i))
  choose M hM hρM hρgM using fun i : t ↦
    ((hdiff i).of_le (by simp)).exists_abs_le_and_norm_gradient_le (hcpt i)
  have hv_sum : v = ∑ i : t, W1p.contDiffSMul (ρ i) (hdiff i) (hM i)
      (fun x _ ↦ hρM i x) (fun x _ ↦ hρgM i x) v := by
    refine W1p.ext_value (Lp.ext ?_)
    have hval (i : t) := W1p.value_contDiffSMul_ae (hdiff i) (hM i)
      (fun x _ ↦ hρM i x) (fun x _ ↦ hρgM i x) v
    filter_upwards [W1p.value_finsetSum_ae (Omega := Omega) Finset.univ
        (fun i : t ↦ W1p.contDiffSMul (ρ i) (hdiff i) (hM i)
          (fun x _ ↦ hρM i x) (fun x _ ↦ hρgM i x) v),
      ae_all_iff.mpr hval, hv_zero, ae_restrict_mem Omega.isOpen.measurableSet]
      with x hsum hvi hv0 hxΩ
    rw [hsum]
    simp only [hvi, smul_eq_mul, ← Finset.sum_mul]
    by_cases hxR : x ∈ closedBall (0 : F) R
    · have hone := ρ.sum_eq_one ⟨subset_closure hxΩ, hxR⟩
      rw [finsum_eq_sum_of_fintype] at hone; rw [hone, one_mul]
    · rw [hv0 hxR, mul_zero]
  rw [hv_sum]
  refine S_cl.sum_mem fun i _ ↦ ?_
  change _ ∈ (S_cl : Set (W1p volume Omega p))
  rw [hRng_eq]
  rcases hpiece i.1 with hsub | ⟨e, φ, a, b, hchart, hUeq⟩
  · refine w1p0Submodule_subset_closure_restrictL_range ?_
    exact W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport hp (hdiff i) (hM i)
      (fun x _ ↦ hρM i x) (fun x _ ↦ hρgM i x) (hcpt i) ((hρ i).trans hsub) v
  · exact mem_closure_restrictL_of_chart hp hchart (hdiff i) (hM i)
      (fun x _ ↦ hρM i x) (fun x _ ↦ hρgM i x) ((hρ i).trans hUeq.subset) v

/-- **Meyers–Serrin boundary density for continuous-boundary domains**: for any open set
`Omega ⊆ F` with continuous boundary (`Set.HasContinuousBoundary E`), the restrictions of
whole-space test functions `{φ|_Omega | φ ∈ C_c^∞(F)}` are dense in `H¹(Omega)`. -/
theorem denseRange_restrictL_ofTestFunctionₗ_top_of_hasContinuousBoundary
    {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Omega : Opens F} (hΩ : (Omega : Set F).HasContinuousBoundary E) :
    DenseRange (fun φ : 𝓓((⊤ : Opens F), ℝ) ↦
      W1p.restrictL (mu := volume) (le_top : Omega ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) :=
  W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_hasContinuousBoundary_of_ne_top (by norm_num) hΩ

end BoundaryChartApprox

/-! ### Section 3: Euclidean Specialization and Concrete `[Nontrivial]` Witnesses -/

section EuclideanAndWitnesses

/-- Canonical coordinate-splitting linear isometry equivalence
`EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`. -/
private def euclideanSplitLIE (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (x 0, WithLp.toLp 2 (Fin.tail x.ofLp))
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective 2; simp; rfl
      map_smul' := fun c x ↦ by apply WithLp.ofLp_injective 2; simp; rfl
      invFun := fun p ↦ WithLp.toLp 2 (@Fin.cons d (fun _ ↦ ℝ) p.fst p.snd.ofLp)
      left_inv := fun x ↦ by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail]
      right_inv := fun p ↦ by
        apply WithLp.ofLp_injective 2; ext <;> simp }
  norm_map' := fun x ↦ by
    change ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 (Fin.tail x.ofLp))‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.toLp_fst, WithLp.toLp_snd, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_succ]
    simp [Real.norm_eq_abs, sq_abs, Fin.tail]

private lemma euclideanSplitLIE_symm_apply_zero {d : ℕ}
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    ((euclideanSplitLIE d).symm p) 0 = p.fst :=
  congrArg WithLp.fst ((euclideanSplitLIE d).apply_symm_apply p)

/-- Every open Euclidean ball of positive radius in `EuclideanSpace ℝ (Fin (d + 1))` has
continuous boundary modelled on `EuclideanSpace ℝ (Fin d)`. -/
theorem _root_.Set.hasContinuousBoundary_euclidean_ball {d : ℕ}
    (c : EuclideanSpace ℝ (Fin (d + 1))) {r : ℝ} (hr : 0 < r) :
    (ball c r).HasContinuousBoundary (EuclideanSpace ℝ (Fin d)) := by
  let g := (euclideanSplitLIE d).toAffineIsometryEquiv
  have himg : g '' ball c r = ball (g c) r := by
    ext z
    exact ⟨fun ⟨_, hx, hxz⟩ ↦ hxz ▸ by simpa [mem_ball, g.isometry.dist_eq] using hx,
      fun hz ↦ ⟨g.symm z, by simpa [mem_ball, ← g.isometry.dist_eq] using hz,
        g.apply_symm_apply z⟩⟩
  rw [← Set.hasContinuousBoundary_image_affineIsometryEquiv_iff (E := EuclideanSpace ℝ (Fin d)) g,
    himg]
  exact Set.hasContinuousBoundary_ball (g c) hr

/-- **Euclidean boundary density**: for any open set `Omega ⊆ EuclideanSpace ℝ (Fin (d + 1))` with
continuous boundary modelled on `EuclideanSpace ℝ (Fin d)`, restrictions of whole-space test
functions are dense in `H¹(Omega) = W1p volume Omega 2`. -/
theorem denseRange_restrictL_of_euclidean_hasContinuousBoundary {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).HasContinuousBoundary
      (EuclideanSpace ℝ (Fin d))) :
    DenseRange (fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))), ℝ) ↦
      W1p.restrictL (mu := volume) (le_top : Omega ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) :=
  W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_hasContinuousBoundary hΩ

/-- Any nonempty open set `Omega ⊆ F` supports a nontrivial Sobolev space `W^{1,p}(Omega, μ)`. -/
theorem nontrivial_of_nonempty {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {mu : Measure F}
    [mu.IsAddHaarMeasure] {Omega : Opens F} (hΩ : (Omega : Set F).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Nontrivial (W1p mu Omega p) := by
  obtain ⟨w, hw⟩ := W1p0.exists_value_ne_zero (mu := mu) (Omega := Omega) (p := p) hΩ
  exact nontrivial_of_ne (w : W1p mu Omega p) 0 fun h ↦
    hw (by simp [h, ← W1p.valueL_apply])

private lemma exists_not_mem_w1p0Submodule_of_bounded_nonempty {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [Nontrivial F] {Omega : Opens F} (hΩ_bdd : Bornology.IsBounded (Omega : Set F))
    (hΩ_ne : (Omega : Set F).Nonempty) :
    ∃ u : W1p volume Omega 2, u ∉ w1p0Submodule volume Omega 2 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let w : F := ‖v‖⁻¹ • v
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨g, -, hg⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume)
    (Omega := Omega) (p := 2) hΩ_bdd (innerSL ℝ w)
  refine ⟨g, fun hg0 ↦ ?_⟩
  have hinner : ∀ᵐ x ∂volume.restrict Omega, ⟪W1p.gradient g x, w⟫_ℝ = 1 := by
    filter_upwards [hg] with x hx
    rw [hx]
    have hdual : (InnerProductSpace.toDual ℝ F).symm (innerSL ℝ w) = w :=
      (InnerProductSpace.toDual ℝ F).symm_apply_eq.mpr rfl
    rw [hdual, real_inner_self_eq_norm_sq, hw_norm, one_pow]
  have hint := W1p0.setIntegral_inner_gradient_eq_zero hΩ_bdd ⟨g, hg0⟩ w
  rw [integral_congr_ae hinner, setIntegral_const, smul_eq_mul, mul_one] at hint
  have hpos : 0 < (volume : Measure F).real (Omega : Set F) :=
    ENNReal.toReal_pos (Omega.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bdd.measure_lt_top.ne
  linarith

/-- Concrete witness on `(0, 1) ⊆ ℝ`: `H¹(0, 1)` is nontrivial, strictly larger than `H¹_0(0, 1)`,
and restrictions of `C_c^∞(ℝ)` test functions are dense in `H¹(0, 1)`. -/
theorem unitInterval_boundaryDensity_witness :
    let I : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    Nontrivial (W1p (volume : Measure ℝ) I 2) ∧
      (∃ u : W1p (volume : Measure ℝ) I 2, u ∉ w1p0Submodule volume I 2) ∧
      DenseRange (fun φ : 𝓓((⊤ : Opens ℝ), ℝ) ↦
        W1p.restrictL (mu := volume) (le_top : I ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) := by
  let I : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
  have hne : (I : Set ℝ).Nonempty :=
    ⟨1 / 2, show (1 / 2 : ℝ) ∈ Ioo 0 1 from ⟨by norm_num, by norm_num⟩⟩
  exact ⟨W1p.nontrivial_of_nonempty hne,
    exists_not_mem_w1p0Submodule_of_bounded_nonempty (isBounded_Ioo 0 1) hne,
    W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_hasContinuousBoundary
      (Set.hasContinuousBoundary_Ioo (EuclideanSpace ℝ (Fin 0)) 0 1)⟩

/-- Concrete witness on `(0, 1)` embedded in `EuclideanSpace ℝ (Fin 1)`: `H¹(I)` is nontrivial,
strictly larger than `H¹_0(I)`, and restrictions of `C_c^∞(EuclideanSpace ℝ (Fin 1))` test functions
are dense in `H¹(I)`. -/
theorem euclid1_unitInterval_boundaryDensity_witness :
    let I₁ : Opens (EuclideanSpace ℝ (Fin 1)) :=
      ⟨{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (0 : ℝ) 1},
        isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)⟩
    Nontrivial (W1p (volume : Measure (EuclideanSpace ℝ (Fin 1))) I₁ 2) ∧
      (∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 1))) I₁ 2,
        u ∉ w1p0Submodule volume I₁ 2) ∧
      DenseRange (fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 1))), ℝ) ↦
        W1p.restrictL (mu := volume) (le_top : I₁ ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) := by
  let I₁ : Opens (EuclideanSpace ℝ (Fin 1)) :=
    ⟨{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (0 : ℝ) 1},
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)⟩
  let e : ℝ ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((Set.realToWithLpProdLIE (EuclideanSpace ℝ (Fin 0))).trans
      (euclideanSplitLIE 0).symm).toAffineIsometryEquiv
  have he_apply : ∀ t : ℝ, e t 0 = t := fun t ↦
    (euclideanSplitLIE_symm_apply_zero _).trans (Set.realToWithLpProdLIE_apply _ t)
  have himg : e '' Ioo (0 : ℝ) 1 = (I₁ : Set (EuclideanSpace ℝ (Fin 1))) := by
    ext x
    exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ by simpa [I₁, he_apply t] using ht,
      fun hx ↦ ⟨x 0, hx, by ext i; fin_cases i; exact he_apply (x 0)⟩⟩
  have hcb : (I₁ : Set (EuclideanSpace ℝ (Fin 1))).HasContinuousBoundary
      (EuclideanSpace ℝ (Fin 0)) := by
    rw [← himg]
    exact (Set.hasContinuousBoundary_Ioo (EuclideanSpace ℝ (Fin 0)) 0 1).image_affineIsometryEquiv e
  have hbdd : Bornology.IsBounded (I₁ : Set (EuclideanSpace ℝ (Fin 1))) :=
    himg ▸ e.lipschitzWith.isBounded_image (isBounded_Ioo (0 : ℝ) 1)
  have hne : (I₁ : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    ⟨WithLp.toLp 2 (fun _ ↦ 1 / 2), by simp [I₁]; norm_num⟩
  exact ⟨W1p.nontrivial_of_nonempty hne,
    exists_not_mem_w1p0Submodule_of_bounded_nonempty hbdd hne,
    W1p.denseRange_restrictL_of_euclidean_hasContinuousBoundary hcb⟩

/-- Concrete witness on the unit disk `ball 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`: `H¹(B(0, 1))` is
nontrivial, strictly larger than `H¹_0(B(0, 1))`, and restrictions of `C_c^∞(ℝ²)` test functions
are dense in `H¹(B(0, 1))`. -/
theorem euclid2_ball_boundaryDensity_witness :
    let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    Nontrivial (W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) B 2) ∧
      (∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) B 2,
        u ∉ w1p0Submodule volume B 2) ∧
      DenseRange (fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) ↦
        W1p.restrictL (mu := volume) (le_top : B ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) := by
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
  have hne : (B : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  exact ⟨W1p.nontrivial_of_nonempty hne,
    exists_not_mem_w1p0Submodule_of_bounded_nonempty isBounded_ball hne,
    W1p.denseRange_restrictL_of_euclidean_hasContinuousBoundary
      (Set.hasContinuousBoundary_euclidean_ball (0 : EuclideanSpace ℝ (Fin 2)) one_pos)⟩

end EuclideanAndWitnesses

end TauCeti.W1p

end
