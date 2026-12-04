/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.Semigroups.WeightedEvolution.WeightedLp
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Time-Dependent Multiplication Operators $M(m_0)$

This module constructs and analyzes time-dependent multiplication operators
$M(m_0) \in \mathcal{L}(L_{2,\rho}(\mathbb{R}; H))$ induced by strongly measurable,
essentially uniformly bounded operator-valued mappings $M : \mathbb{R} \to \mathcal{L}(H)$
over an arbitrary real Hilbert space $H$ (without separability or finite-dimensionality).
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.WeightedEvolution.multOp`: bounded multiplication operator on `WeightedL2 ρ H`
  acting pointwise a.e. by `(multOp ρ M ... u)(t) = M t (u t)`.

## Main results

* `PaperLib.WeightedEvolution.aestronglyMeasurable_apply_of_strong`,
  `PaperLib.WeightedEvolution.aestronglyMeasurable_comp_of_strong`,
  `PaperLib.WeightedEvolution.memLp_multOp_apply`: strong measurability without separability
  and weighted $L^2$ preservation.
* `PaperLib.WeightedEvolution.coeFn_multOp_apply`,
  `PaperLib.WeightedEvolution.coeFn_multOp_apply_volume`,
  `PaperLib.WeightedEvolution.norm_multOp_le`, `PaperLib.WeightedEvolution.multOp_congr_ae`,
  `PaperLib.WeightedEvolution.multOp_const`, `PaperLib.WeightedEvolution.multOp_id`,
  `PaperLib.WeightedEvolution.multOp_add`, `PaperLib.WeightedEvolution.multOp_smul`,
  `PaperLib.WeightedEvolution.multOp_comp`: pointwise action, norm, and algebraic properties.
* `PaperLib.WeightedEvolution.isSelfAdjoint_multOp`,
  `PaperLib.WeightedEvolution.adjoint_multOp_eq`,
  `PaperLib.WeightedEvolution.lowerFormBound_multOp`,
  `PaperLib.WeightedEvolution.smul_one_le_multOp`,
  `PaperLib.WeightedEvolution.isStrictlyPositive_multOp`: adjoint and order properties.
* `PaperLib.WeightedEvolution.hasWeakLineDerivOn_multOp_of_lipschitz`: weak-derivative product
  rule for globally Lipschitz bounded operator families.

## References

* R. Picard, *A structural observation for linear material laws in classical mathematical
  physics*, Math. Methods Appl. Sci. 32(14) (2009), 1768–1803, `doi:10.1002/mma.1110`.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Springer (2000), `doi:10.1007/b97696`; Semigroup Forum (2001), `doi:10.1007/s002330010042`.
* J. Prüss, *Evolutionary Integral Equations and Applications*, Birkhäuser (1993),
  `doi:10.1007/978-3-0348-8570-6`.
* T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer (2016), `doi:10.1007/978-3-319-48520-1`.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ContDiff ENNReal InnerProductSpace LinearPMap Distributions Topology

namespace PaperLib.WeightedEvolution

section StrongMeasurabilityAndMultOp

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Pointwise evaluation `t ↦ M t (f t)` of a strongly measurable operator-valued function `M`
on an `AEStronglyMeasurable` vector-valued function `f` is `AEStronglyMeasurable`, without
assuming separability of `H`. -/
theorem aestronglyMeasurable_apply_of_strong {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {M : α → (H →L[ℝ] H)} (hM_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M t x) μ)
    {f : α → H} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun t ↦ M t (f t)) μ := by
  let g : α → H := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
  have hs_meas : ∀ n : ℕ, AEStronglyMeasurable (fun t ↦ M t (hg.approx n t)) μ := fun n ↦ by
    let s : SimpleFunc α H := hg.approx n
    have heq : (fun t ↦ M t (s t)) =
        fun t ↦ ∑ y ∈ s.range, (s ⁻¹' {y}).indicator (fun r ↦ M r y) t := by
      funext t
      have hmem : s t ∈ s.range := SimpleFunc.mem_range_self s t
      symm
      rw [Finset.sum_eq_single (s t) (fun y _ hy ↦ ?_) (fun hnot ↦ absurd hmem hnot)]
      · simp
      · have hnot : t ∉ s ⁻¹' {y} := fun h ↦ hy h.symm
        simp [Set.indicator_of_notMem hnot]
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun y _ ↦
      (hM_meas y).indicator (s.measurableSet_fiber y)
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun n ↦ M t (hg.approx n t)) atTop (𝓝 (M t (g t))) :=
    Eventually.of_forall fun t ↦
      (M t).continuous.continuousAt.tendsto.comp (hg.tendsto_approx t)
  have hg_meas : AEStronglyMeasurable (fun t ↦ M t (g t)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hs_meas hlim
  exact hg_meas.congr (hfg.symm.mono fun t ht ↦ by dsimp only; rw [ht])

/-- Composition `t ↦ M₁ t ∘L M₂ t` of two strongly measurable operator-valued functions is strongly
measurable (`∀ x, AEStronglyMeasurable (fun t ↦ (M₁ t ∘L M₂ t) x) μ`). -/
theorem aestronglyMeasurable_comp_of_strong {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {M₁ M₂ : α → (H →L[ℝ] H)}
    (hM₁ : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₁ t x) μ)
    (hM₂ : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₂ t x) μ) (x : H) :
    AEStronglyMeasurable (fun t ↦ (M₁ t ∘L M₂ t) x) μ :=
  aestronglyMeasurable_apply_of_strong hM₁ (hM₂ x)

/-- Pointwise action of a strongly measurable, essentially uniformly bounded operator family
`M : ℝ → (H →L[ℝ] H)` preserves `WeightedL2 ρ H` with `eLpNorm` bound `ENNReal.ofReal C`. -/
theorem memLp_multOp_apply (ρ : ℝ) {M : ℝ → (H →L[ℝ] H)}
    (hM_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M t x) volume)
    {C : ℝ} (hM_bdd : ∀ᵐ t ∂volume, ‖M t‖ ≤ C) (u : WeightedL2 ρ H) :
    MemLp (fun t ↦ M t (u t)) 2 (expWeightMeasure ρ) ∧
      eLpNorm (fun t ↦ M t (u t)) 2 (expWeightMeasure ρ) ≤
        ENNReal.ofReal C * eLpNorm (u : ℝ → H) 2 (expWeightMeasure ρ) := by
  have hC0 : 0 ≤ C := by
    obtain ⟨t, ht⟩ := hM_bdd.exists
    exact (norm_nonneg (M t)).trans ht
  have hu_meas : AEStronglyMeasurable (u : ℝ → H) (expWeightMeasure ρ) :=
    (Lp.memLp u).aestronglyMeasurable
  have hM_meas_ρ : ∀ x : H, AEStronglyMeasurable (fun t ↦ M t x) (expWeightMeasure ρ) :=
    fun x ↦ (hM_meas x).mono_ac (expWeightMeasure_absolutelyContinuous_volume ρ)
  have hMu_meas : AEStronglyMeasurable (fun t ↦ M t (u t)) (expWeightMeasure ρ) :=
    aestronglyMeasurable_apply_of_strong hM_meas_ρ hu_meas
  have hpt : ∀ᵐ t ∂(expWeightMeasure ρ), ‖M t (u t)‖ ≤ ‖C • (u : ℝ → H) t‖ := by
    filter_upwards [(expWeightMeasure_absolutelyContinuous_volume ρ) hM_bdd] with t ht
    calc ‖M t (u t)‖ ≤ ‖M t‖ * ‖u t‖ := (M t).le_opNorm (u t)
      _ ≤ C * ‖u t‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ = ‖C • (u : ℝ → H) t‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC0]
  have heLp : eLpNorm (fun t ↦ M t (u t)) 2 (expWeightMeasure ρ) ≤
      ENNReal.ofReal C * eLpNorm (u : ℝ → H) 2 (expWeightMeasure ρ) := by
    calc eLpNorm (fun t ↦ M t (u t)) 2 (expWeightMeasure ρ)
        ≤ eLpNorm (fun t ↦ C • (u : ℝ → H) t) 2 (expWeightMeasure ρ) :=
          eLpNorm_mono_ae hMu_meas hpt
      _ = ‖C‖ₑ * eLpNorm (u : ℝ → H) 2 (expWeightMeasure ρ) :=
          eLpNorm_const_smul C (u : ℝ → H) 2 (expWeightMeasure ρ)
      _ = ENNReal.ofReal C * eLpNorm (u : ℝ → H) 2 (expWeightMeasure ρ) := by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC0]
  have hlt : eLpNorm (fun t ↦ M t (u t)) 2 (expWeightMeasure ρ) < ⊤ :=
    heLp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top u))
  exact ⟨hlt, heLp⟩

/-- Bounded time-dependent multiplication operator `M(m₀) : WeightedL2 ρ H →L[ℝ] WeightedL2 ρ H`
acting pointwise a.e. by `(M(m₀) u)(t) = M t (u t)`. -/
def multOp (ρ : ℝ)
    (M : ℝ → (H →L[ℝ] H)) (hM_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M t x) volume)
    {C : ℝ} (hM_bdd : ∀ᵐ t ∂volume, ‖M t‖ ≤ C) :
    WeightedL2 ρ H →L[ℝ] WeightedL2 ρ H :=
  have hC0 : 0 ≤ C := by
    obtain ⟨t, ht⟩ := hM_bdd.exists
    exact (norm_nonneg (M t)).trans ht
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_multOp_apply ρ hM_meas hM_bdd u).1.toLp (fun t ↦ M t (u t))
      map_add' := fun u₁ u₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_multOp_apply ρ hM_meas hM_bdd (u₁ + u₂)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_multOp_apply ρ hM_meas hM_bdd u₁).1.toLp _)
            ((memLp_multOp_apply ρ hM_meas hM_bdd u₂).1.toLp _),
          (memLp_multOp_apply ρ hM_meas hM_bdd u₁).1.coeFn_toLp,
          (memLp_multOp_apply ρ hM_meas hM_bdd u₂).1.coeFn_toLp,
          Lp.coeFn_add u₁ u₂] with t h12 hadd h1 h2 hsum
        rw [h12, hadd, Pi.add_apply, h1, h2, hsum, Pi.add_apply, map_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [(memLp_multOp_apply ρ hM_meas hM_bdd (c • u)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_multOp_apply ρ hM_meas hM_bdd u).1.toLp _),
          (memLp_multOp_apply ρ hM_meas hM_bdd u).1.coeFn_toLp,
          Lp.coeFn_smul c u] with t hc hsm h1 hcu
        rw [hc, RingHom.id_apply, hsm, Pi.smul_apply, h1, hcu, Pi.smul_apply, map_smul] }
    C
    fun u ↦ by
      have heLp := (memLp_multOp_apply ρ hM_meas hM_bdd u).2
      change ‖(memLp_multOp_apply ρ hM_meas hM_bdd u).1.toLp (fun t ↦ M t (u t))‖ ≤ C * ‖u‖
      rw [Lp.norm_toLp _ (memLp_multOp_apply ρ hM_meas hM_bdd u).1, Lp.norm_def]
      calc (eLpNorm (fun t ↦ M t (u t)) 2 (expWeightMeasure ρ)).toReal
          ≤ (ENNReal.ofReal C * eLpNorm (u : ℝ → H) 2 (expWeightMeasure ρ)).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top u).ne) heLp
        _ = C * (eLpNorm (u : ℝ → H) 2 (expWeightMeasure ρ)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]

/-- Pointwise a.e. action of `multOp` with respect to `expWeightMeasure ρ`. -/
theorem coeFn_multOp_apply (ρ : ℝ) {M : ℝ → (H →L[ℝ] H)}
    (hM_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M t x) volume)
    {C : ℝ} (hM_bdd : ∀ᵐ t ∂volume, ‖M t‖ ≤ C) (u : WeightedL2 ρ H) :
    (multOp ρ M hM_meas hM_bdd u : ℝ → H) =ᵐ[expWeightMeasure ρ] fun t ↦ M t (u t) :=
  (memLp_multOp_apply ρ hM_meas hM_bdd u).1.coeFn_toLp

/-- Pointwise a.e. action of `multOp` with respect to Lebesgue measure `volume`. -/
theorem coeFn_multOp_apply_volume (ρ : ℝ) {M : ℝ → (H →L[ℝ] H)}
    (hM_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M t x) volume)
    {C : ℝ} (hM_bdd : ∀ᵐ t ∂volume, ‖M t‖ ≤ C) (u : WeightedL2 ρ H) :
    (multOp ρ M hM_meas hM_bdd u : ℝ → H) =ᵐ[volume] fun t ↦ M t (u t) :=
  (volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
    (coeFn_multOp_apply ρ hM_meas hM_bdd u)

/-- Operator norm bound `‖multOp ρ M ...‖ ≤ C`. -/
theorem norm_multOp_le (ρ : ℝ) {M : ℝ → (H →L[ℝ] H)}
    (hM_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M t x) volume)
    {C : ℝ} (hM_bdd : ∀ᵐ t ∂volume, ‖M t‖ ≤ C) :
    ‖multOp ρ M hM_meas hM_bdd‖ ≤ C := by
  have hC0 : 0 ≤ C := by
    obtain ⟨t, ht⟩ := hM_bdd.exists
    exact (norm_nonneg (M t)).trans ht
  dsimp only [multOp]
  exact LinearMap.mkContinuous_norm_le _ hC0 _

/-- Almost-everywhere congruence of `multOp`. -/
theorem multOp_congr_ae (ρ : ℝ) {M₁ M₂ : ℝ → (H →L[ℝ] H)}
    (hM₁ : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₁ t x) volume)
    {C₁ : ℝ} (hB₁ : ∀ᵐ t ∂volume, ‖M₁ t‖ ≤ C₁)
    (hM₂ : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₂ t x) volume)
    {C₂ : ℝ} (hB₂ : ∀ᵐ t ∂volume, ‖M₂ t‖ ≤ C₂)
    (hae : M₁ =ᵐ[volume] M₂) :
    multOp ρ M₁ hM₁ hB₁ = multOp ρ M₂ hM₂ hB₂ := by
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  filter_upwards [coeFn_multOp_apply ρ hM₁ hB₁ u, coeFn_multOp_apply ρ hM₂ hB₂ u,
    (expWeightMeasure_absolutelyContinuous_volume ρ).ae_eq hae] with t h1 h2 hM
  rw [h1, h2, hM]

/-- Constant operator family `fun _ ↦ B` induces `B.compLpL 2 (expWeightMeasure ρ)`. -/
theorem multOp_const (ρ : ℝ) (B : H →L[ℝ] H) :
    multOp ρ (fun _ ↦ B) (fun _ ↦ aestronglyMeasurable_const)
      (Eventually.of_forall fun _ ↦ le_rfl) = B.compLpL 2 (expWeightMeasure ρ) := by
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  filter_upwards [coeFn_multOp_apply ρ (fun _ ↦ aestronglyMeasurable_const)
      (Eventually.of_forall fun _ ↦ le_rfl) u,
    B.coeFn_compLpL (p := 2) (μ := expWeightMeasure ρ) u] with t h1 h2
  rw [h1, h2]

/-- Constant identity family induces `ContinuousLinearMap.id ℝ (WeightedL2 ρ H)`. -/
theorem multOp_id (ρ : ℝ) :
    multOp ρ (fun _ ↦ ContinuousLinearMap.id ℝ H) (fun _ ↦ aestronglyMeasurable_const)
      (Eventually.of_forall fun _ ↦ le_rfl) = ContinuousLinearMap.id ℝ (WeightedL2 ρ H) := by
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  filter_upwards [coeFn_multOp_apply ρ (fun _ ↦ aestronglyMeasurable_const)
      (Eventually.of_forall fun _ ↦ le_rfl) u] with t ht
  rw [ht]
  rfl

/-- Linearity of `multOp` under pointwise addition. -/
theorem multOp_add (ρ : ℝ) {M₁ M₂ : ℝ → (H →L[ℝ] H)}
    (hM₁ : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₁ t x) volume)
    {C₁ : ℝ} (hB₁ : ∀ᵐ t ∂volume, ‖M₁ t‖ ≤ C₁)
    (hM₂ : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₂ t x) volume)
    {C₂ : ℝ} (hB₂ : ∀ᵐ t ∂volume, ‖M₂ t‖ ≤ C₂)
    (hM₁₂ : ∀ x : H, AEStronglyMeasurable (fun t ↦ (M₁ t + M₂ t) x) volume :=
      fun x ↦ (hM₁ x).add (hM₂ x))
    (hB₁₂ : ∀ᵐ t ∂volume, ‖M₁ t + M₂ t‖ ≤ C₁ + C₂ := by
      filter_upwards [hB₁, hB₂] with t h1 h2
      exact (norm_add_le _ _).trans (add_le_add h1 h2)) :
    multOp ρ (fun t ↦ M₁ t + M₂ t) hM₁₂ hB₁₂ =
      multOp ρ M₁ hM₁ hB₁ + multOp ρ M₂ hM₂ hB₂ := by
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  filter_upwards [coeFn_multOp_apply ρ hM₁₂ hB₁₂ u,
    Lp.coeFn_add (multOp ρ M₁ hM₁ hB₁ u) (multOp ρ M₂ hM₂ hB₂ u),
    coeFn_multOp_apply ρ hM₁ hB₁ u, coeFn_multOp_apply ρ hM₂ hB₂ u] with t h12 hadd h1 h2
  change (multOp ρ (fun t ↦ M₁ t + M₂ t) hM₁₂ hB₁₂ u : ℝ → H) t =
    ((multOp ρ M₁ hM₁ hB₁ u + multOp ρ M₂ hM₂ hB₂ u : WeightedL2 ρ H) : ℝ → H) t
  rw [h12, hadd, Pi.add_apply, h1, h2, add_apply]

/-- Linearity of `multOp` under scalar multiplication. -/
theorem multOp_smul (ρ a : ℝ) {M : ℝ → (H →L[ℝ] H)}
    (hM : ∀ x : H, AEStronglyMeasurable (fun t ↦ M t x) volume)
    {C : ℝ} (hB : ∀ᵐ t ∂volume, ‖M t‖ ≤ C)
    (hMa : ∀ x : H, AEStronglyMeasurable (fun t ↦ (a • M t) x) volume :=
      fun x ↦ (hM x).const_smul a)
    (hBa : ∀ᵐ t ∂volume, ‖a • M t‖ ≤ |a| * C := by
      filter_upwards [hB] with t ht
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg a)) :
    multOp ρ (fun t ↦ a • M t) hMa hBa = a • multOp ρ M hM hB := by
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  filter_upwards [coeFn_multOp_apply ρ hMa hBa u,
    Lp.coeFn_smul a (multOp ρ M hM hB u),
    coeFn_multOp_apply ρ hM hB u] with t h1 h2 h3
  change (multOp ρ (fun t ↦ a • M t) hMa hBa u : ℝ → H) t =
    ((a • multOp ρ M hM hB u : WeightedL2 ρ H) : ℝ → H) t
  rw [h1, h2, Pi.smul_apply, h3, smul_apply]

/-- Multiplicativity of `multOp`: `(M₁ ∘ M₂)(m₀) = M₁(m₀) ∘L M₂(m₀)`. -/
theorem multOp_comp (ρ : ℝ) {M₁ M₂ : ℝ → (H →L[ℝ] H)}
    (hM₁ : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₁ t x) volume)
    {C₁ : ℝ} (hB₁ : ∀ᵐ t ∂volume, ‖M₁ t‖ ≤ C₁)
    (hM₂ : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₂ t x) volume)
    {C₂ : ℝ} (hB₂ : ∀ᵐ t ∂volume, ‖M₂ t‖ ≤ C₂)
    (hM₁₂ : ∀ x : H, AEStronglyMeasurable (fun t ↦ (M₁ t ∘L M₂ t) x) volume :=
      aestronglyMeasurable_comp_of_strong hM₁ hM₂)
    (hB₁₂ : ∀ᵐ t ∂volume, ‖M₁ t ∘L M₂ t‖ ≤ C₁ * C₂ := by
      filter_upwards [hB₁, hB₂] with t h1 h2
      have h20 : 0 ≤ C₂ := (norm_nonneg _).trans h2
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) h20)) :
    multOp ρ (fun t ↦ M₁ t ∘L M₂ t) hM₁₂ hB₁₂ =
      multOp ρ M₁ hM₁ hB₁ ∘L multOp ρ M₂ hM₂ hB₂ := by
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  filter_upwards [coeFn_multOp_apply ρ hM₁₂ hB₁₂ u,
    coeFn_multOp_apply ρ hM₁ hB₁ (multOp ρ M₂ hM₂ hB₂ u),
    coeFn_multOp_apply ρ hM₂ hB₂ u] with t h12 h1 h2
  change (multOp ρ (fun t ↦ M₁ t ∘L M₂ t) hM₁₂ hB₁₂ u : ℝ → H) t =
    ((multOp ρ M₁ hM₁ hB₁ (multOp ρ M₂ hM₂ hB₂ u) : WeightedL2 ρ H) : ℝ → H) t
  rw [h12, ContinuousLinearMap.comp_apply, h1, h2]

end StrongMeasurabilityAndMultOp

section HilbertOrderAndAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `M t` is self-adjoint a.e., then `multOp ρ M ...` is self-adjoint on `WeightedL2 ρ H`. -/
theorem isSelfAdjoint_multOp (ρ : ℝ) {M : ℝ → (H →L[ℝ] H)}
    (hM_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M t x) volume)
    {C : ℝ} (hM_bdd : ∀ᵐ t ∂volume, ‖M t‖ ≤ C)
    (hsa : ∀ᵐ t ∂volume, IsSelfAdjoint (M t)) :
    IsSelfAdjoint (multOp ρ M hM_meas hM_bdd) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪multOp ρ M hM_meas hM_bdd u, v⟫_ℝ = ⟪u, multOp ρ M hM_meas hM_bdd v⟫_ℝ
  rw [WeightedL2.inner_eq_integral_volume, WeightedL2.inner_eq_integral_volume]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_multOp_apply_volume ρ hM_meas hM_bdd u,
    coeFn_multOp_apply_volume ρ hM_meas hM_bdd v, hsa] with t hu hv hsat
  rw [hu, hv]
  exact congrArg (Real.exp (-2 * ρ * t) * ·)
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsat) (u t) (v t))

/-- Adjoint of `multOp ρ M` equals `multOp ρ (fun t ↦ (M t).adjoint)` whenever `t ↦ (M t)† x` is
strongly measurable for each `x : H`. -/
theorem adjoint_multOp_eq (ρ : ℝ) {M : ℝ → (H →L[ℝ] H)}
    (hM_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M t x) volume)
    {C : ℝ} (hM_bdd : ∀ᵐ t ∂volume, ‖M t‖ ≤ C)
    (hMadj_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ (M t).adjoint x) volume)
    (hMadj_bdd : ∀ᵐ t ∂volume, ‖(M t).adjoint‖ ≤ C := by
      filter_upwards [hM_bdd] with t ht
      simpa only [ContinuousLinearMap.adjoint.norm_map] using ht) :
    (multOp ρ M hM_meas hM_bdd).adjoint =
      multOp ρ (fun t ↦ (M t).adjoint) hMadj_meas hMadj_bdd := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, WeightedL2.inner_eq_integral_volume,
    WeightedL2.inner_eq_integral_volume]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_multOp_apply_volume ρ hM_meas hM_bdd v,
    coeFn_multOp_apply_volume ρ hMadj_meas hMadj_bdd u] with t hv hu
  rw [hv, hu, ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace H] in
/-- Pointwise a.e. lower quadratic-form bound `c ‖x‖² ≤ ⟪M t x, x⟫` lifts to `WeightedL2 ρ H`.
-/
theorem lowerFormBound_multOp (ρ : ℝ) {M : ℝ → (H →L[ℝ] H)}
    (hM_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M t x) volume)
    {C : ℝ} (hM_bdd : ∀ᵐ t ∂volume, ‖M t‖ ≤ C) {c : ℝ}
    (hlo : ∀ᵐ t ∂volume, ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪M t x, x⟫_ℝ) (u : WeightedL2 ρ H) :
    c * ‖u‖ ^ 2 ≤ ⟪multOp ρ M hM_meas hM_bdd u, u⟫_ℝ := by
  have hL2 : ⟪u, u⟫_ℝ = ∫ t : ℝ, Real.exp (-2 * ρ * t) * ‖(u : ℝ → H) t‖ ^ 2 ∂volume := by
    rw [WeightedL2.inner_eq_integral_volume]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq]
  have hnorm_sq : ‖u‖ ^ 2 = ∫ t : ℝ, Real.exp (-2 * ρ * t) * ‖(u : ℝ → H) t‖ ^ 2 ∂volume := by
    rw [← real_inner_self_eq_norm_sq, hL2]
  have hu_int : Integrable (fun t : ℝ ↦ Real.exp (-2 * ρ * t) * ‖(u : ℝ → H) t‖ ^ 2) volume := by
    have heq : (fun t : ℝ ↦ Real.exp (-2 * ρ * t) * ‖(u : ℝ → H) t‖ ^ 2) =ᵐ[volume]
        fun t ↦ ⟪(weightedL2ToUnweighted ρ H u : ℝ → H) t,
          (weightedL2ToUnweighted ρ H u : ℝ → H) t⟫_ℝ := by
      filter_upwards [coeFn_weightedL2ToUnweighted ρ u] with t ht
      rw [ht, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        ← mul_assoc, ← Real.exp_add, show -ρ * t + -ρ * t = -2 * ρ * t by ring]
    exact (L2.integrable_inner (weightedL2ToUnweighted ρ H u)
      (weightedL2ToUnweighted ρ H u)).congr heq.symm
  have hMu_int : Integrable
      (fun t : ℝ ↦ Real.exp (-2 * ρ * t) * ⟪(multOp ρ M hM_meas hM_bdd u : ℝ → H) t, u t⟫_ℝ)
      volume := by
    have heq : (fun t : ℝ ↦ Real.exp (-2 * ρ * t) *
          ⟪(multOp ρ M hM_meas hM_bdd u : ℝ → H) t, u t⟫_ℝ) =ᵐ[volume]
        fun t ↦ ⟪(weightedL2ToUnweighted ρ H (multOp ρ M hM_meas hM_bdd u) : ℝ → H) t,
          (weightedL2ToUnweighted ρ H u : ℝ → H) t⟫_ℝ := by
      filter_upwards [coeFn_weightedL2ToUnweighted ρ (multOp ρ M hM_meas hM_bdd u),
        coeFn_weightedL2ToUnweighted ρ u] with t hm hu0
      rw [hm, hu0, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← Real.exp_add,
        show -ρ * t + -ρ * t = -2 * ρ * t by ring]
    exact (L2.integrable_inner (weightedL2ToUnweighted ρ H (multOp ρ M hM_meas hM_bdd u))
      (weightedL2ToUnweighted ρ H u)).congr heq.symm
  rw [WeightedL2.inner_eq_integral_volume, hnorm_sq, ← integral_const_mul]
  refine integral_mono_ae (hu_int.const_mul c) hMu_int ?_
  filter_upwards [coeFn_multOp_apply_volume ρ hM_meas hM_bdd u, hlo] with t ht hlot
  rw [ht]
  calc c * (Real.exp (-2 * ρ * t) * ‖u t‖ ^ 2)
      = Real.exp (-2 * ρ * t) * (c * ‖u t‖ ^ 2) := by ring
    _ ≤ Real.exp (-2 * ρ * t) * ⟪M t (u t), u t⟫_ℝ :=
        mul_le_mul_of_nonneg_left (hlot (u t)) (Real.exp_pos _).le

/-- Pointwise a.e. lower Loewner bound `c • 1 ≤ M t` lifts to `c • 1 ≤ multOp ρ M ...`. -/
theorem smul_one_le_multOp (ρ : ℝ) {M : ℝ → (H →L[ℝ] H)}
    (hM_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M t x) volume)
    {C : ℝ} (hM_bdd : ∀ᵐ t ∂volume, ‖M t‖ ≤ C)
    (hsa : ∀ᵐ t ∂volume, IsSelfAdjoint (M t)) {c : ℝ}
    (hlo : ∀ᵐ t ∂volume, ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪M t x, x⟫_ℝ) :
    c • (1 : WeightedL2 ρ H →L[ℝ] WeightedL2 ρ H) ≤ multOp ρ M hM_meas hM_bdd := by
  rw [ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn
      (isSelfAdjoint_multOp ρ hM_meas hM_bdd hsa),
    ContinuousLinearMap.lowerFormBoundOn_iff]
  intro u _
  rw [RCLike.re_to_real]
  exact lowerFormBound_multOp ρ hM_meas hM_bdd hlo u

/-- Strictly positive self-adjoint multiplication operators: if `M t` is self-adjoint and
`d ‖x‖² ≤ ⟪M t x, x⟫` a.e. with `d > 0`, then `multOp ρ M ...` is strictly positive. -/
theorem isStrictlyPositive_multOp (ρ : ℝ) {M : ℝ → (H →L[ℝ] H)}
    (hM_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M t x) volume)
    {C : ℝ} (hM_bdd : ∀ᵐ t ∂volume, ‖M t‖ ≤ C)
    (hsa : ∀ᵐ t ∂volume, IsSelfAdjoint (M t)) {d : ℝ} (hd : 0 < d)
    (hlo : ∀ᵐ t ∂volume, ∀ x : H, d * ‖x‖ ^ 2 ≤ ⟪M t x, x⟫_ℝ) :
    IsStrictlyPositive (multOp ρ M hM_meas hM_bdd) :=
  ContinuousLinearMap.isStrictlyPositive_of_smul_one_le (isSelfAdjoint_multOp ρ hM_meas hM_bdd hsa)
    hd (smul_one_le_multOp ρ hM_meas hM_bdd hsa hlo)

end HilbertOrderAndAdjoint

section LipschitzCommutator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem integrableOn_comp_add_prod {a b c d : ℝ}
    {f : ℝ → H} (hf : Integrable f volume) :
    Integrable (fun p : ℝ × ℝ ↦ f (p.1 + p.2))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Ioc c d))) := by
  let μ₁ := volume.restrict (Icc a b)
  let μ₂ := volume.restrict (Ioc c d)
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have : IsFiniteMeasure μ₂ := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  let g := hf.aestronglyMeasurable.mk f
  have hg_sm : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hfg : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have hadd_ae : (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) =ᵐ[μ₁.prod μ₂]
      fun p : ℝ × ℝ ↦ g (p.1 + p.2) := by
    let N : Set ℝ := {s | f s ≠ g s}
    have hN0 : volume N = 0 := ae_iff.mp hfg
    have hNm : MeasurableSet (toMeasurable volume N) := measurableSet_toMeasurable volume N
    have hNm0 : volume (toMeasurable volume N) = 0 := by rwa [measure_toMeasurable]
    have hsub : {p : ℝ × ℝ | f (p.1 + p.2) ≠ g (p.1 + p.2)} ⊆
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' toMeasurable volume N := fun p hp ↦
      subset_toMeasurable volume N hp
    have hpt0 : ∀ t : ℝ,
        μ₂ (Prod.mk t ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' toMeasurable volume N)) = 0 := by
      intro t
      have hpre : (fun r ↦ t + r) ⁻¹' toMeasurable volume N =
          (fun r ↦ r + t) ⁻¹' toMeasurable volume N := by
        ext r; simp [add_comm]
      refine le_antisymm ?_ bot_le
      calc μ₂ (Prod.mk t ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' toMeasurable volume N))
          ≤ volume ((fun r ↦ t + r) ⁻¹' toMeasurable volume N) := Measure.restrict_apply_le _ _
        _ = volume (toMeasurable volume N) := by
            rw [hpre, ← Measure.map_apply (measurable_add_const t) hNm,
              map_add_right_eq_self volume t]
        _ = 0 := hNm0
    have hzero : Measure.prod μ₁ μ₂ {p : ℝ × ℝ | f (p.1 + p.2) ≠ g (p.1 + p.2)} = 0 := by
      refine measure_mono_null hsub ?_
      rw [Measure.prod_apply (hNm.preimage measurable_add)]
      simp [hpt0]
    exact ae_iff.mpr hzero
  have hg_comp_sm : StronglyMeasurable fun p : ℝ × ℝ ↦ g (p.1 + p.2) :=
    hg_sm.comp_measurable measurable_add
  refine ⟨hg_comp_sm.aestronglyMeasurable.congr hadd_ae.symm, ?_⟩
  rw [HasFiniteIntegral]
  have hmeas_norm : Measurable fun p : ℝ × ℝ ↦ ‖g (p.1 + p.2)‖ₑ := hg_comp_sm.eNorm
  have heq_lint : ∫⁻ p : ℝ × ℝ, ‖f (p.1 + p.2)‖ₑ ∂(μ₁.prod μ₂) =
      ∫⁻ p : ℝ × ℝ, ‖g (p.1 + p.2)‖ₑ ∂(μ₁.prod μ₂) :=
    lintegral_congr_ae (hadd_ae.mono fun p hp ↦ congrArg eNorm hp)
  rw [heq_lint, lintegral_prod _ hmeas_norm.aemeasurable]
  have hinner_bd : ∀ t : ℝ, ∫⁻ r : ℝ, ‖g (t + r)‖ₑ ∂μ₂ ≤ ∫⁻ s : ℝ, ‖g s‖ₑ ∂volume := fun t ↦ by
    calc ∫⁻ r : ℝ, ‖g (t + r)‖ₑ ∂μ₂
        ≤ ∫⁻ r : ℝ, ‖g (t + r)‖ₑ ∂volume := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ s : ℝ, ‖g s‖ₑ ∂volume := by
          simpa only [add_comm t] using lintegral_add_right_eq_self (fun s ↦ ‖g s‖ₑ) t
  calc ∫⁻ t : ℝ, ∫⁻ r : ℝ, ‖g (t + r)‖ₑ ∂μ₂ ∂μ₁
      ≤ ∫⁻ _ : ℝ, ∫⁻ s : ℝ, ‖g s‖ₑ ∂volume ∂μ₁ := lintegral_mono hinner_bd
    _ = (∫⁻ s : ℝ, ‖g s‖ₑ ∂volume) * μ₁ univ := lintegral_const _
    _ < ⊤ := by
        have hfg_lint : ∫⁻ s : ℝ, ‖g s‖ₑ ∂volume = ∫⁻ s : ℝ, ‖f s‖ₑ ∂volume :=
          lintegral_congr_ae (hfg.symm.mono fun s hs ↦ congrArg eNorm hs)
        rw [hfg_lint]
        exact ENNReal.mul_lt_top hf.hasFiniteIntegral (measure_lt_top μ₁ univ)

private theorem tendsto_average_add_integral {R C : ℝ} (_hR : 0 < R) (hC : 0 ≤ C)
    (Φ : ℝ → (H →L[ℝ] H)) (hΦ_cont : Continuous Φ)
    (hΦ_supp : ∀ t : ℝ, t ∉ Icc (-R) R → Φ t = 0)
    (hΦ_bdd : ∀ t : ℝ, ‖Φ t‖ ≤ C)
    {v : ℝ → H} (hv : LocallyIntegrable v volume) :
    Tendsto (fun n : ℕ ↦
      (1 / ((n : ℝ) + 1))⁻¹ •
        ∫ t : ℝ, Φ t (∫ s in t..(t + 1 / ((n : ℝ) + 1)), v s ∂volume) ∂volume)
      atTop (𝓝 (∫ t : ℝ, Φ t (v t) ∂volume)) := by
  let v₀ : ℝ → H := (Icc (-R) (R + 1)).indicator v
  have hv₀ : Integrable v₀ volume :=
    IntegrableOn.integrable_indicator (hv.integrableOn_isCompact isCompact_Icc) measurableSet_Icc
  let G : ℝ → H := fun r ↦ ∫ s : ℝ, Φ (s - r) (v s) ∂volume
  have hG_int : ∀ r ∈ Icc (-1 : ℝ) 1, Integrable (fun s : ℝ ↦ Φ (s - r) (v s)) volume := by
    intro r hr
    have hΦ_meas : ∀ x : H, AEStronglyMeasurable (fun s : ℝ ↦ Φ (s - r) x) volume := fun x ↦
      ((hΦ_cont.comp (continuous_id.sub continuous_const)).clm_apply
        continuous_const).aestronglyMeasurable
    have hmeas := aestronglyMeasurable_apply_of_strong hΦ_meas hv.aestronglyMeasurable
    let bnd : ℝ → ℝ := (Icc (-R - 1) (R + 1)).indicator (fun x ↦ C * ‖v x‖)
    have hbnd : Integrable bnd volume :=
      IntegrableOn.integrable_indicator
        ((hv.integrableOn_isCompact isCompact_Icc).norm.const_mul C) measurableSet_Icc
    refine hbnd.mono' hmeas (Eventually.of_forall fun s ↦ ?_)
    dsimp only [bnd]
    by_cases hs : s ∈ Icc (-R - 1) (R + 1)
    · rw [Set.indicator_of_mem hs]
      exact (Φ (s - r)).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hΦ_bdd _) (norm_nonneg _))
    · have hnot : s - r ∉ Icc (-R) R := fun hmem ↦
        hs ⟨by linarith [hmem.1, hr.1], by linarith [hmem.2, hr.2]⟩
      rw [hΦ_supp _ hnot, zero_apply, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hC (norm_nonneg _)) s
  have hG_contOn : ContinuousOn G (Icc (-1) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let bnd : ℝ → ℝ := (Icc (-R - 1) (R + 1)).indicator (fun x ↦ C * ‖v x‖)
    have hbnd : Integrable bnd volume :=
      IntegrableOn.integrable_indicator
        ((hv.integrableOn_isCompact isCompact_Icc).norm.const_mul C) measurableSet_Icc
    refine continuous_of_dominated (F := fun r : Icc (-1 : ℝ) 1 ↦ fun s ↦ Φ (s - r.1) (v s))
      (fun r ↦ (hG_int r.1 r.2).aestronglyMeasurable) (fun r ↦ Eventually.of_forall fun s ↦ ?_)
      hbnd (Eventually.of_forall fun s ↦ ?_)
    · dsimp only [bnd]
      by_cases hs : s ∈ Icc (-R - 1) (R + 1)
      · rw [Set.indicator_of_mem hs]
        exact (Φ (s - r.1)).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hΦ_bdd _) (norm_nonneg _))
      · have hnot : s - r.1 ∉ Icc (-R) R := fun hmem ↦
          hs ⟨by linarith [hmem.1, r.2.1], by linarith [hmem.2, r.2.2]⟩
        rw [hΦ_supp _ hnot, zero_apply, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hC (norm_nonneg _)) s
    · exact (hΦ_cont.comp (continuous_const.sub continuous_subtype_val)).clm_apply continuous_const
  have hG_cont : ContinuousAt G 0 :=
    hG_contOn.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hG_eq_add : ∀ r ∈ Ioc (0 : ℝ) 1,
      G r = ∫ t in Icc (-R) R, Φ t (v₀ (t + r)) ∂volume := fun r hr ↦ by
    have h1 : G r = ∫ t : ℝ, Φ t (v (t + r)) ∂volume := by
      dsimp only [G]
      simpa only [add_sub_cancel_right] using
        (integral_add_right_eq_self (fun s ↦ Φ (s - r) (v s)) r).symm
    rw [h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      rw [hΦ_supp t ht, zero_apply]]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have hmem : t + r ∈ Icc (-R) (R + 1) :=
      ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.2]⟩
    dsimp only [v₀]
    rw [Set.indicator_of_mem hmem]
  have hswap : ∀ h ∈ Ioc (0 : ℝ) 1,
      ∫ t : ℝ, Φ t (∫ s in t..(t + h), v s ∂volume) ∂volume =
        ∫ r in Ioc (0 : ℝ) h, G r ∂volume := fun h hh ↦ by
    have ht_eq : ∀ t ∈ Icc (-R) R,
        Φ t (∫ s in t..(t + h), v s ∂volume) = ∫ r in Ioc (0 : ℝ) h, Φ t (v₀ (t + r)) ∂volume :=
      fun t ht ↦ by
      have hint_v : IntervalIntegrable v volume t (t + h) :=
        (hv.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
      have hint_r : IntervalIntegrable (fun r ↦ v (t + r)) volume 0 h := by
        simpa only [sub_self, add_sub_cancel_left] using hint_v.comp_add_left t
      have hint_v₀ : IntervalIntegrable (fun r ↦ v₀ (t + r)) volume 0 h := by
        refine hint_r.congr fun r hr ↦ ?_
        rw [uIoc_of_le hh.1.le] at hr
        have hmem : t + r ∈ Icc (-R) (R + 1) :=
          ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.2, hh.2]⟩
        exact (Set.indicator_of_mem hmem v).symm
      have hcomp_add : ∫ r in (0 : ℝ)..h, v (t + r) ∂volume = ∫ s in t..(t + h), v s ∂volume := by
        simpa only [add_zero] using intervalIntegral.integral_comp_add_left v t (a := 0) (b := h)
      calc Φ t (∫ s in t..(t + h), v s ∂volume)
          = Φ t (∫ r in (0 : ℝ)..h, v (t + r) ∂volume) := by rw [hcomp_add]
        _ = Φ t (∫ r in (0 : ℝ)..h, v₀ (t + r) ∂volume) := by
              congr 1
              refine intervalIntegral.integral_congr fun r hr ↦ ?_
              rw [uIcc_of_le hh.1.le] at hr
              have hmem : t + r ∈ Icc (-R) (R + 1) :=
                ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.2, hh.2]⟩
              exact (Set.indicator_of_mem hmem v).symm
        _ = ∫ r in (0 : ℝ)..h, Φ t (v₀ (t + r)) ∂volume :=
              ((Φ t).intervalIntegral_comp_comm hint_v₀).symm
        _ = ∫ r in Ioc (0 : ℝ) h, Φ t (v₀ (t + r)) ∂volume :=
              intervalIntegral.integral_of_le hh.1.le
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        rw [hΦ_supp t ht, zero_apply],
      setIntegral_congr_fun measurableSet_Icc ht_eq]
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ Φ p.1 (v₀ (p.1 + p.2)))
        ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Ioc 0 h))) := by
      let μ₁ := volume.restrict (Icc (-R) R)
      let μ₂ := volume.restrict (Ioc (0 : ℝ) h)
      have hadd_int := integrableOn_comp_add_prod (a := -R) (b := R) (c := 0) (d := h) hv₀
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Φ p.1 (v₀ (p.1 + p.2))) (μ₁.prod μ₂) :=
        aestronglyMeasurable_apply_of_strong
          (fun x ↦ ((hΦ_cont.comp continuous_fst).clm_apply
            continuous_const).aestronglyMeasurable)
          hadd_int.aestronglyMeasurable
      refine (hadd_int.norm.const_mul C).mono' hmeas (Eventually.of_forall fun p ↦ ?_)
      exact (Φ p.1).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hΦ_bdd _) (norm_nonneg _))
    rw [integral_integral_swap hprod_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    exact (hG_eq_add r ⟨hr.1, hr.2.trans hh.2⟩).symm
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδG⟩ := Metric.continuousAt_iff.mp hG_cont (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ one_pos)
  refine ⟨N, fun n hn ↦ ?_⟩
  let h : ℝ := 1 / ((n : ℝ) + 1)
  have hpos : 0 < h := by positivity
  have hlt : h < min δ 1 := by
    have hle : h ≤ 1 / ((N : ℝ) + 1) := by dsimp only [h]; gcongr
    exact hle.trans_lt hN
  have hh1 : h ∈ Ioc (0 : ℝ) 1 := ⟨hpos, (hlt.trans_le (min_le_right _ _)).le⟩
  have hG0_eq : G 0 = ∫ t : ℝ, Φ t (v t) ∂volume := by
    dsimp only [G]
    simp only [sub_zero]
  rw [← hG0_eq, dist_eq_norm, hswap h hh1]
  have hG_int_h : IntegrableOn G (Ioc 0 h) volume :=
    hG_contOn.integrableOn_Icc.mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) hh1.2))
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ G 0) (Ioc 0 h) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hconst_eq : ∫ _ in Ioc (0 : ℝ) h, G 0 ∂volume = h • G 0 := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hpos.le, sub_zero]
  have hdiff : h⁻¹ • (∫ r in Ioc (0 : ℝ) h, G r ∂volume) - G 0 =
      h⁻¹ • ∫ r in Ioc (0 : ℝ) h, (G r - G 0) ∂volume := by
    rw [integral_sub hG_int_h hconst_int, hconst_eq, smul_sub, smul_smul,
      inv_mul_cancel₀ hpos.ne', one_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  have hnorm_int : ∫ r in Ioc (0 : ℝ) h, ‖G r - G 0‖ ∂volume ≤ h * (ε / 2) := by
    calc ∫ r in Ioc (0 : ℝ) h, ‖G r - G 0‖ ∂volume
        ≤ ∫ _ in Ioc (0 : ℝ) h, (ε / 2) ∂volume := by
          refine setIntegral_mono_on (hG_int_h.sub hconst_int).norm
            (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun r hr ↦ ?_
          have hdist : dist r 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
            exact hr.2.trans_lt (hlt.trans_le (min_le_left _ _))
          rw [← dist_eq_norm]
          exact (hδG hdist).le
      _ = h * (ε / 2) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpos.le, sub_zero]
  calc h⁻¹ * ‖∫ r in Ioc (0 : ℝ) h, (G r - G 0) ∂volume‖
      ≤ h⁻¹ * ∫ r in Ioc (0 : ℝ) h, ‖G r - G 0‖ ∂volume :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_pos.mpr hpos).le
    _ ≤ h⁻¹ * (h * (ε / 2)) := mul_le_mul_of_nonneg_left hnorm_int (inv_pos.mpr hpos).le
    _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ < ε := half_lt_self hε

private theorem exists_partition_Icc {R : ℝ} (hR : 0 < R) (m : ℕ) (hm : 0 < m) :
    ∃ (J : Fin m → Set ℝ) (pt : Fin m → ℝ),
      (∀ i : Fin m, MeasurableSet (J i)) ∧
      (∀ i : Fin m, J i ⊆ Icc (-R) R) ∧
      (∀ i : Fin m, pt i ∈ Icc (-R) R) ∧
      (∀ i : Fin m, ∀ t ∈ J i, |t - pt i| ≤ 2 * R / (m : ℝ)) ∧
      (Pairwise fun i j ↦ Disjoint (J i) (J j)) ∧
      (⋃ i : Fin m, J i) = Icc (-R) R := by
  let Δ : ℝ := 2 * R / (m : ℝ)
  have hΔ : 0 < Δ := by positivity
  let pt : Fin m → ℝ := fun i ↦ -R + (i : ℝ) * Δ
  let J : Fin m → Set ℝ := fun i ↦
    if i.1 = 0 then Icc (-R) (-R + Δ) else Ioc (pt i) (pt i + Δ)
  have hpt_sub : ∀ i : Fin m, pt i ∈ Icc (-R) R := fun i ↦ by
    have him : ((i : ℝ)) ≤ (m : ℝ) := Nat.cast_le.mpr i.2.le
    refine ⟨by dsimp [pt]; nlinarith, ?_⟩
    dsimp [pt, Δ]
    have hmul : (i : ℝ) * (2 * R / (m : ℝ)) ≤ (m : ℝ) * (2 * R / (m : ℝ)) :=
      mul_le_mul_of_nonneg_right him hΔ.le
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')] at hmul
    linarith
  have hJ_meas : ∀ i : Fin m, MeasurableSet (J i) := fun i ↦ by
    dsimp only [J]
    split_ifs
    · exact measurableSet_Icc
    · exact measurableSet_Ioc
  have hJ_sub : ∀ i : Fin m, J i ⊆ Icc (-R) R := fun i t ht ↦ by
    have him : ((i : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast i.2
    have htop : -R + ((i : ℝ) + 1) * Δ ≤ R := by
      dsimp only [Δ]
      have hmul : ((i : ℝ) + 1) * (2 * R / (m : ℝ)) ≤ (m : ℝ) * (2 * R / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right him hΔ.le
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')] at hmul
      linarith
    dsimp only [J] at ht
    split_ifs at ht with h0
    · refine ⟨ht.1, ht.2.trans ?_⟩
      have hi0 : (i : ℝ) = 0 := by simp [h0]
      rw [hi0, zero_add, one_mul] at htop
      exact htop
    · refine ⟨by dsimp only [pt] at ht; nlinarith [ht.1], ht.2.trans ?_⟩
      dsimp only [pt]
      linarith
  have hJ_dist : ∀ i : Fin m, ∀ t ∈ J i, |t - pt i| ≤ Δ := fun i t ht ↦ by
    dsimp only [J] at ht
    split_ifs at ht with h0
    · have hpt0 : pt i = -R := by simp [pt, h0]
      rw [hpt0, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJ_disj : Pairwise fun i j ↦ Disjoint (J i) (J j) := fun i j hij ↦ by
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    have hj0 : j.1 ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.1) hlt)
    have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
    rw [Set.disjoint_left]
    intro t hti htj
    have hti_ub : t ≤ -R + ((i : ℝ) + 1) * Δ := by
      dsimp only [J] at hti
      split_ifs at hti with h0
      · have hi0 : (i : ℝ) = 0 := by simp [h0]
        rw [hi0, zero_add, one_mul]
        exact hti.2
      · dsimp only [pt] at hti
        linarith [hti.2]
    have htj_lb : -R + (j : ℝ) * Δ < t := by
      dsimp only [J] at htj
      simp only [hj0, ↓reduceIte] at htj
      exact htj.1
    have hmid : ((i : ℝ) + 1) * Δ ≤ (j : ℝ) * Δ := mul_le_mul_of_nonneg_right hle hΔ.le
    linarith
  have hJ_univ : (⋃ i : Fin m, J i) = Icc (-R) R := by
    refine Set.Subset.antisymm (Set.iUnion_subset hJ_sub) fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · refine Set.mem_iUnion.mpr ⟨⟨0, hm⟩, ?_⟩
      dsimp only [J]
      simp only [ite_true]
      exact ⟨le_rfl, by linarith⟩
    · let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ pt i < t
      have hS_ne : S.Nonempty := ⟨⟨0, hm⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [pt] using hgt⟩⟩
      let i := S.max' hS_ne
      have hi_mem : pt i < t := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
      have hi_ub : t ≤ pt i + Δ := by
        by_cases him : i.1 + 1 = m
        · have hm_eq : -R + (m : ℝ) * Δ = R := by
            dsimp only [Δ]
            rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
            ring
          have him' : (i : ℝ) + 1 = (m : ℝ) := by exact_mod_cast him
          have htop : pt i + Δ = R := by
            dsimp only [pt]
            rw [add_assoc, ← add_one_mul, him', hm_eq]
          exact htop ▸ ht.2
        · have hij : i.1 + 1 < m := Nat.lt_of_le_of_ne i.2 him
          let j : Fin m := ⟨i.1 + 1, hij⟩
          by_contra hnot
          have hj_mem : j ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hptj : pt j = pt i + Δ := by
              dsimp only [pt, j]; push_cast; ring
            linarith
          have hle := S.le_max' j hj_mem
          have hltj : i < j := Fin.lt_def.mpr (Nat.lt_succ_self i.1)
          exact absurd (lt_of_lt_of_le hltj hle) (lt_irrefl _)
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      dsimp only [J]
      split_ifs with h0
      · have hpt0 : pt i = -R := by simp [pt, h0]
        rw [hpt0] at hi_mem hi_ub
        exact ⟨hi_mem.le, hi_ub⟩
      · exact ⟨hi_mem, hi_ub⟩
  exact ⟨J, pt, hJ_meas, hJ_sub, hpt_sub, hJ_dist, hJ_disj, hJ_univ⟩

omit [CompleteSpace H] in
private lemma integrable_phi_smul_diffQuot_const {R Mφ L : ℝ} (hMφ : 0 ≤ Mφ)
    (hL : 0 ≤ L) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ_bd : ∀ t : ℝ, |φ t| ≤ Mφ)
    (M₀ : ℝ → (H →L[ℝ] H)) (hM₀_cont : Continuous M₀)
    (hM₀_lip : ∀ s t : ℝ, ‖M₀ t - M₀ s‖ ≤ L * |t - s|)
    {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Icc (-R) R)
    {h : ℝ} (hh : 0 < h) (x : H) :
    Integrable (E.indicator fun s ↦ φ s • (h⁻¹ • (M₀ (s + h) - M₀ s) x)) volume := by
  let bnd : ℝ → ℝ := (Icc (-R) R).indicator fun _ ↦ Mφ * (L * ‖x‖)
  have hbnd : Integrable bnd volume :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hc : Continuous fun s : ℝ ↦ φ s • (h⁻¹ • (M₀ (s + h) - M₀ s) x) :=
    φ.continuous.smul (continuous_const.smul
      (((hM₀_cont.comp (continuous_id.add continuous_const)).sub hM₀_cont).clm_apply
        continuous_const))
  refine hbnd.mono' (hc.aestronglyMeasurable.indicator hE_meas) (Eventually.of_forall fun t ↦ ?_)
  dsimp only [bnd]
  by_cases hti : t ∈ E
  · have htI : t ∈ Icc (-R) R := hE_sub hti
    rw [Set.indicator_of_mem hti, Set.indicator_of_mem htI, norm_smul, Real.norm_eq_abs,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    have hM : ‖(M₀ (t + h) - M₀ t) x‖ ≤ L * h * ‖x‖ :=
      ((M₀ (t + h) - M₀ t).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right
          ((hM₀_lip t (t + h)).trans_eq (by rw [add_sub_cancel_left, abs_of_pos hh]))
          (norm_nonneg x))
    have hinv : h⁻¹ * ‖(M₀ (t + h) - M₀ t) x‖ ≤ L * ‖x‖ := by
      calc h⁻¹ * ‖(M₀ (t + h) - M₀ t) x‖ ≤ h⁻¹ * (L * h * ‖x‖) :=
            mul_le_mul_of_nonneg_left hM (inv_nonneg.mpr hh.le)
        _ = (h⁻¹ * h) * (L * ‖x‖) := by ring
        _ = L * ‖x‖ := by rw [inv_mul_cancel₀ hh.ne', one_mul]
    exact mul_le_mul (hφ_bd t) hinv (by positivity) hMφ
  · rw [Set.indicator_of_notMem hti, norm_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ by positivity) t

omit [CompleteSpace H] in
private lemma integrable_phi_smul_deriv_const {R Mφ C₁ : ℝ} (hMφ : 0 ≤ Mφ)
    (hC₁ : 0 ≤ C₁) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ_bd : ∀ t : ℝ, |φ t| ≤ Mφ)
    (M₀' : ℝ → (H →L[ℝ] H)) (hM₀'_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀' t x) volume)
    (hM₀'_bdd : ∀ᵐ t ∂volume, ‖M₀' t‖ ≤ C₁)
    {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Icc (-R) R) (x : H) :
    Integrable (E.indicator fun s ↦ φ s • M₀' s x) volume := by
  let bnd : ℝ → ℝ := (Icc (-R) R).indicator fun _ ↦ Mφ * (C₁ * ‖x‖)
  have hbnd : Integrable bnd volume :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  refine hbnd.mono' ((φ.continuous.aestronglyMeasurable.smul (hM₀'_meas x)).indicator hE_meas) ?_
  filter_upwards [hM₀'_bdd] with t ht
  dsimp only [bnd]
  by_cases hti : t ∈ E
  · have htI : t ∈ Icc (-R) R := hE_sub hti
    rw [Set.indicator_of_mem hti, Set.indicator_of_mem htI, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hφ_bd t) ((M₀' t).le_opNorm x |>.trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg x))) (norm_nonneg _) hMφ
  · rw [Set.indicator_of_notMem hti, norm_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ by positivity) t

omit [CompleteSpace H] in
private theorem tendsto_slope_lipschitz_multOp {R L C₁ : ℝ} (hR : 0 < R) (hL : 0 ≤ L) (hC₁ : 0 ≤ C₁)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ_supp : tsupport (φ : ℝ → ℝ) ⊆ Icc (-R) R)
    (M₀ : ℝ → (H →L[ℝ] H)) (hM₀_lip : ∀ s t : ℝ, ‖M₀ t - M₀ s‖ ≤ L * |t - s|)
    (M₀' : ℝ → (H →L[ℝ] H))
    (hM₀'_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀' t x) volume)
    (hM₀'_bdd : ∀ᵐ t ∂volume, ‖M₀' t‖ ≤ C₁)
    (hM₀_deriv : ∀ x : H, ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ M₀ s x) (M₀' t x) t)
    {w : ℝ → H} (hw_cont : Continuous w) :
    Tendsto (fun n : ℕ ↦
      ∫ t : ℝ, φ t • ((1 / ((n : ℝ) + 1))⁻¹ • (M₀ (t + 1 / ((n : ℝ) + 1)) - M₀ t) (w t)) ∂volume)
      atTop (𝓝 (∫ t : ℝ, φ t • (M₀' t (w t)) ∂volume)) := by
  have hM₀_cont : Continuous M₀ :=
    (LipschitzWith.of_dist_le' fun t s ↦ by
      rw [dist_eq_norm]
      simpa only [Real.dist_eq] using hM₀_lip s t).continuous
  have hIcc_ne : (Icc (-R) R).Nonempty := ⟨0, ⟨by linarith, by linarith⟩⟩
  have hφ_zero : ∀ t : ℝ, t ∉ Icc (-R) R → φ t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hφ_supp hmem)
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne φ.continuous.norm.continuousOn
  let Mφ : ℝ := ‖φ t₀‖ + 1
  have hMφ_pos : 0 < Mφ := by positivity
  have hφ_bd : ∀ t : ℝ, |φ t| ≤ Mφ := fun t ↦ by
    by_cases ht : t ∈ Icc (-R) R
    · exact (ht₀ ht).trans (by linarith)
    · rw [hφ_zero t ht, abs_zero]
      exact hMφ_pos.le
  obtain ⟨t₁, _, ht₁⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hw_cont.norm.continuousOn
  let Mw : ℝ := ‖w t₁‖ + 1
  have hlim_int : Integrable (fun t : ℝ ↦ φ t • M₀' t (w t)) volume := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ φ t • M₀' t (w t)) volume :=
      φ.continuous.aestronglyMeasurable.smul
        (aestronglyMeasurable_apply_of_strong hM₀'_meas hw_cont.aestronglyMeasurable)
    let bnd : ℝ → ℝ := (Icc (-R) R).indicator fun _ ↦ Mφ * (C₁ * Mw)
    have hbnd : Integrable bnd volume :=
      (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
    refine hbnd.mono' hmeas ?_
    filter_upwards [hM₀'_bdd] with t ht
    dsimp only [bnd]
    by_cases htI : t ∈ Icc (-R) R
    · rw [Set.indicator_of_mem htI, norm_smul, Real.norm_eq_abs]
      have h1 : ‖M₀' t (w t)‖ ≤ C₁ * Mw :=
        ((M₀' t).le_opNorm _).trans (mul_le_mul ht ((ht₁ htI).trans (by linarith))
          (norm_nonneg _) hC₁)
      exact mul_le_mul (hφ_bd t) h1 (norm_nonneg _) hMφ_pos.le
    · rw [hφ_zero t htI, zero_smul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) t
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : ℝ := Mφ * (2 * R) * (L + C₁ + 1) + 1
  have hK : 0 < K := by positivity
  let δ₁ : ℝ := ε / (3 * K)
  have hδ₁ : 0 < δ₁ := by positivity
  obtain ⟨η, hη, hηw⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hw_cont.continuousOn) δ₁ hδ₁
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (show 0 < η / (2 * R + 1) by positivity)
  let m : ℕ := m₀ + 1
  have hm_pos : 0 < m := Nat.succ_pos m₀
  have hΔ_lt : 2 * R / (m : ℝ) < η := by
    have h1 : (1 : ℝ) / (m : ℝ) < η / (2 * R + 1) := by simpa only [m, Nat.cast_succ] using hm₀
    calc 2 * R / (m : ℝ) = (2 * R) * (1 / (m : ℝ)) := by ring
      _ < (2 * R) * (η / (2 * R + 1)) := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = ((2 * R) / (2 * R + 1)) * η := by ring
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) hη.le
      _ = η := one_mul η
  obtain ⟨J, pt, hJ_meas, hJ_sub, hpt_sub, hJ_dist, hJ_disj, hJ_univ⟩ :=
    exists_partition_Icc hR m hm_pos
  let wstep : ℝ → H := fun t ↦ ∑ i : Fin m, (J i).indicator (fun _ ↦ w (pt i)) t
  have hwstep_close : ∀ t ∈ Icc (-R) R, ‖w t - wstep t‖ < δ₁ := fun t ht ↦ by
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hJ_univ.symm ▸ ht)
    have hwstep_eq : wstep t = w (pt i₀) := by
      dsimp only [wstep]
      rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ i₀) hnot)]
      · exact Set.indicator_of_mem hi₀ _
      · exact Set.indicator_of_notMem (fun htj ↦ Set.disjoint_left.mp (hJ_disj hj.symm) hi₀ htj) _
    rw [hwstep_eq, ← dist_eq_norm]
    exact hηw t ht (pt i₀) (hpt_sub i₀) ((hJ_dist i₀ t hi₀).trans_lt hΔ_lt)
  have hpiece_tendsto : ∀ i : Fin m,
      Tendsto (fun n : ℕ ↦ ∫ t : ℝ, (J i).indicator
        (fun s ↦ φ s • ((1 / ((n : ℝ) + 1))⁻¹ • (M₀ (s + 1 / ((n : ℝ) + 1)) - M₀ s) (w (pt i))))
        t ∂volume)
        atTop (𝓝 (∫ t : ℝ, (J i).indicator (fun s ↦ φ s • M₀' s (w (pt i))) t ∂volume)) := by
    intro i
    let x : H := w (pt i)
    let F : ℕ → ℝ → H := fun n ↦ (J i).indicator
      (fun s ↦ φ s • ((1 / ((n : ℝ) + 1))⁻¹ • (M₀ (s + 1 / ((n : ℝ) + 1)) - M₀ s) x))
    let F₀ : ℝ → H := (J i).indicator (fun s ↦ φ s • M₀' s x)
    let bnd : ℝ → ℝ := (Icc (-R) R).indicator fun _ ↦ Mφ * (max L C₁ * ‖x‖)
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦
      (integrable_phi_smul_diffQuot_const hMφ_pos.le hL φ hφ_bd M₀ hM₀_cont hM₀_lip
        (hJ_meas i) (hJ_sub i) (by positivity) x).aestronglyMeasurable
    have hbnd : Integrable bnd volume :=
      (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
    have hF_bdd : ∀ n : ℕ, ∀ᵐ t ∂volume, ‖F n t‖ ≤ bnd t := fun n ↦ Eventually.of_forall fun t ↦ by
      let h : ℝ := 1 / ((n : ℝ) + 1)
      have hpos : 0 < h := by positivity
      dsimp only [bnd]
      by_cases hti : t ∈ J i
      · have htI : t ∈ Icc (-R) R := hJ_sub i hti
        rw [show F n t = φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) x) from Set.indicator_of_mem hti _,
          Set.indicator_of_mem htI, norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos)]
        have hM : ‖(M₀ (t + h) - M₀ t) x‖ ≤ L * h * ‖x‖ :=
          ((M₀ (t + h) - M₀ t).le_opNorm x).trans (mul_le_mul_of_nonneg_right
            ((hM₀_lip t (t + h)).trans_eq (by rw [add_sub_cancel_left, abs_of_pos hpos]))
            (norm_nonneg x))
        have hinv : h⁻¹ * ‖(M₀ (t + h) - M₀ t) x‖ ≤ L * ‖x‖ := by
          calc h⁻¹ * ‖(M₀ (t + h) - M₀ t) x‖ ≤ h⁻¹ * (L * h * ‖x‖) :=
                mul_le_mul_of_nonneg_left hM (inv_nonneg.mpr hpos.le)
            _ = (h⁻¹ * h) * (L * ‖x‖) := by ring
            _ = L * ‖x‖ := by rw [inv_mul_cancel₀ hpos.ne', one_mul]
        exact mul_le_mul (hφ_bd t) (hinv.trans (mul_le_mul_of_nonneg_right
          (le_max_left L C₁) (norm_nonneg x))) (by positivity) hMφ_pos.le
      · rw [show F n t = 0 from Set.indicator_of_notMem hti _, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) t
    have hF_lim : ∀ᵐ t ∂volume, Tendsto (fun n : ℕ ↦ F n t) atTop (𝓝 (F₀ t)) := by
      filter_upwards [hM₀_deriv x] with t ht
      by_cases hti : t ∈ J i
      · simp only [F, F₀, Set.indicator_of_mem hti]
        have h_seq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            tendsto_one_div_add_atTop_nhds_zero_nat
            (Eventually.of_forall fun _ ↦ by rw [Set.mem_Ioi]; positivity)
        exact tendsto_const_nhds.smul ((ht.tendsto_slope_zero_right.comp h_seq).congr fun _ ↦ rfl)
      · simp only [F, F₀, Set.indicator_of_notMem hti]
        exact tendsto_const_nhds
    exact tendsto_integral_of_dominated_convergence bnd hF_meas hbnd hF_bdd hF_lim
  have hstep_tendsto :
      Tendsto (fun n : ℕ ↦
        ∫ t : ℝ, φ t • ((1 / ((n : ℝ) + 1))⁻¹ • (M₀ (t + 1 / ((n : ℝ) + 1)) - M₀ t) (wstep t))
          ∂volume)
        atTop (𝓝 (∫ t : ℝ, φ t • M₀' t (wstep t) ∂volume)) := by
    have hsum_n : ∀ n : ℕ,
        (∫ t : ℝ, φ t • ((1 / ((n : ℝ) + 1))⁻¹ • (M₀ (t + 1 / ((n : ℝ) + 1)) - M₀ t) (wstep t))
          ∂volume) =
        ∑ i : Fin m, ∫ t : ℝ, (J i).indicator
          (fun s ↦ φ s • ((1 / ((n : ℝ) + 1))⁻¹ • (M₀ (s + 1 / ((n : ℝ) + 1)) - M₀ s) (w (pt i))))
          t ∂volume := fun n ↦ by
      have heq : (fun t : ℝ ↦ φ t • ((1 / ((n : ℝ) + 1))⁻¹ •
            (M₀ (t + 1 / ((n : ℝ) + 1)) - M₀ t) (wstep t))) =
          fun t ↦ ∑ i : Fin m, (J i).indicator
            (fun s ↦ φ s • ((1 / ((n : ℝ) + 1))⁻¹ •
              (M₀ (s + 1 / ((n : ℝ) + 1)) - M₀ s) (w (pt i)))) t := funext fun t ↦ by
        dsimp only [wstep]
        rw [map_sum, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hti : t ∈ J i <;> simp [hti]
      rw [heq, integral_finsetSum _ fun i _ ↦
        integrable_phi_smul_diffQuot_const hMφ_pos.le hL φ hφ_bd M₀ hM₀_cont hM₀_lip
          (hJ_meas i) (hJ_sub i) (by positivity) (w (pt i))]
    have hsum_0 : (∫ t : ℝ, φ t • M₀' t (wstep t) ∂volume) =
        ∑ i : Fin m, ∫ t : ℝ, (J i).indicator (fun s ↦ φ s • M₀' s (w (pt i))) t ∂volume := by
      have heq : (fun t : ℝ ↦ φ t • M₀' t (wstep t)) =
          fun t ↦ ∑ i : Fin m,
            (J i).indicator (fun s ↦ φ s • M₀' s (w (pt i))) t := funext fun t ↦ by
        dsimp only [wstep]
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hti : t ∈ J i <;> simp [hti]
      rw [heq, integral_finsetSum _ fun i _ ↦
        integrable_phi_smul_deriv_const hMφ_pos.le hC₁ φ hφ_bd M₀' hM₀'_meas hM₀'_bdd
          (hJ_meas i) (hJ_sub i) (w (pt i))]
    simp only [hsum_n, hsum_0]
    exact tendsto_finsetSum _ fun i _ ↦ hpiece_tendsto i
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hstep_tendsto (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  let h : ℝ := 1 / ((n : ℝ) + 1)
  have hpos : 0 < h := by positivity
  have hint_fn : Integrable (fun t : ℝ ↦ φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (w t))) volume := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (w t))) volume :=
      (φ.continuous.smul (continuous_const.smul
        (((hM₀_cont.comp (continuous_id.add continuous_const)).sub hM₀_cont).clm_apply
          hw_cont))).aestronglyMeasurable
    let bnd : ℝ → ℝ := (Icc (-R) R).indicator fun _ ↦ Mφ * (L * Mw)
    have hbnd : Integrable bnd volume :=
      (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
    refine hbnd.mono' hmeas (Eventually.of_forall fun t ↦ ?_)
    dsimp only [bnd]
    by_cases htI : t ∈ Icc (-R) R
    · rw [Set.indicator_of_mem htI, norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos)]
      have hM : ‖(M₀ (t + h) - M₀ t) (w t)‖ ≤ L * h * ‖w t‖ :=
        ((M₀ (t + h) - M₀ t).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((hM₀_lip t (t + h)).trans_eq (by rw [add_sub_cancel_left, abs_of_pos hpos]))
          (norm_nonneg _))
      have hinv : h⁻¹ * ‖(M₀ (t + h) - M₀ t) (w t)‖ ≤ L * Mw := by
        calc h⁻¹ * ‖(M₀ (t + h) - M₀ t) (w t)‖ ≤ h⁻¹ * (L * h * ‖w t‖) :=
              mul_le_mul_of_nonneg_left hM (inv_nonneg.mpr hpos.le)
          _ = (h⁻¹ * h) * (L * ‖w t‖) := by ring
          _ = L * ‖w t‖ := by rw [inv_mul_cancel₀ hpos.ne', one_mul]
          _ ≤ L * Mw := mul_le_mul_of_nonneg_left ((ht₁ htI).trans (by linarith)) hL
      exact mul_le_mul (hφ_bd t) hinv (by positivity) hMφ_pos.le
    · rw [hφ_zero t htI, zero_smul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) t
  have hint_step_n :
      Integrable (fun t : ℝ ↦ φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (wstep t))) volume := by
    have heq : (fun t : ℝ ↦ φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (wstep t))) =
        fun t ↦ ∑ i : Fin m, (J i).indicator
          (fun s ↦ φ s • (h⁻¹ • (M₀ (s + h) - M₀ s) (w (pt i)))) t := funext fun t ↦ by
      dsimp only [wstep]
      rw [map_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hti : t ∈ J i <;> simp [hti]
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦
      integrable_phi_smul_diffQuot_const hMφ_pos.le hL φ hφ_bd M₀ hM₀_cont hM₀_lip
        (hJ_meas i) (hJ_sub i) hpos (w (pt i))
  have hint_step_0 : Integrable (fun t : ℝ ↦ φ t • M₀' t (wstep t)) volume := by
    have heq : (fun t : ℝ ↦ φ t • M₀' t (wstep t)) =
        fun t ↦ ∑ i : Fin m, (J i).indicator (fun s ↦ φ s • M₀' s (w (pt i))) t := funext fun t ↦ by
      dsimp only [wstep]
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hti : t ∈ J i <;> simp [hti]
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦
      integrable_phi_smul_deriv_const hMφ_pos.le hC₁ φ hφ_bd M₀' hM₀'_meas hM₀'_bdd
        (hJ_meas i) (hJ_sub i) (w (pt i))
  have herr_bd : ∀ {f : ℝ → H} (c : ℝ), Integrable f volume → 0 ≤ c →
      (∀ᵐ t ∂volume, ‖f t‖ ≤ (Icc (-R) R).indicator (fun _ ↦ c) t) →
      c * (2 * R) < ε / 3 → ‖∫ t : ℝ, f t ∂volume‖ < ε / 3 := fun {f} c hf _ hpt hlt ↦ by
    have hbnd : Integrable ((Icc (-R) R).indicator fun _ : ℝ ↦ c) volume :=
      (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
    calc ‖∫ t : ℝ, f t ∂volume‖ ≤ ∫ t : ℝ, ‖f t‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, (Icc (-R) R).indicator (fun _ ↦ c) t ∂volume := integral_mono_ae hf.norm hbnd hpt
      _ = c * (2 * R) := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by linarith)]
          ring
      _ < ε / 3 := hlt
  have herr1 : dist (∫ t : ℝ, φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (w t)) ∂volume)
      (∫ t : ℝ, φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (wstep t)) ∂volume) < ε / 3 := by
    rw [dist_eq_norm, ← integral_sub hint_fn hint_step_n]
    refine herr_bd (Mφ * (L * δ₁)) (hint_fn.sub hint_step_n) (by positivity)
      (Eventually.of_forall fun t ↦ ?_) ?_
    · rw [← smul_sub, ← smul_sub, ← map_sub]
      by_cases htI : t ∈ Icc (-R) R
      · rw [Set.indicator_of_mem htI, norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos)]
        have hM : ‖(M₀ (t + h) - M₀ t) (w t - wstep t)‖ ≤ L * h * δ₁ :=
          ((M₀ (t + h) - M₀ t).le_opNorm _).trans (mul_le_mul
            ((hM₀_lip t (t + h)).trans_eq (by rw [add_sub_cancel_left, abs_of_pos hpos]))
            (hwstep_close t htI).le (norm_nonneg _) (by positivity))
        have hinv : h⁻¹ * ‖(M₀ (t + h) - M₀ t) (w t - wstep t)‖ ≤ L * δ₁ := by
          calc h⁻¹ * ‖(M₀ (t + h) - M₀ t) (w t - wstep t)‖ ≤ h⁻¹ * (L * h * δ₁) :=
                mul_le_mul_of_nonneg_left hM (inv_nonneg.mpr hpos.le)
            _ = L * δ₁ := by field_simp [hpos.ne']
        exact mul_le_mul (hφ_bd t) hinv (by positivity) hMφ_pos.le
      · rw [hφ_zero t htI, zero_smul, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) t
    · have h1 : Mφ * L * (2 * R) < K := by dsimp only [K]; nlinarith [hR, hMφ_pos, hL, hC₁]
      calc Mφ * (L * δ₁) * (2 * R) = (Mφ * L * (2 * R)) * δ₁ := by ring
        _ < K * δ₁ := mul_lt_mul_of_pos_right h1 hδ₁
        _ = ε / 3 := by dsimp only [δ₁]; field_simp [hK.ne']
  have herr2 : dist (∫ t : ℝ, φ t • M₀' t (wstep t) ∂volume)
      (∫ t : ℝ, φ t • M₀' t (w t) ∂volume) < ε / 3 := by
    rw [dist_eq_norm, ← integral_sub hint_step_0 hlim_int]
    refine herr_bd (Mφ * (C₁ * δ₁)) (hint_step_0.sub hlim_int) (by positivity) ?_ ?_
    · filter_upwards [hM₀'_bdd] with t ht
      rw [← smul_sub, ← map_sub]
      by_cases htI : t ∈ Icc (-R) R
      · rw [Set.indicator_of_mem htI, norm_smul, Real.norm_eq_abs]
        have hM : ‖M₀' t (wstep t - w t)‖ ≤ C₁ * δ₁ :=
          ((M₀' t).le_opNorm _).trans (mul_le_mul ht
            (by rw [norm_sub_rev]; exact (hwstep_close t htI).le) (norm_nonneg _) hC₁)
        exact mul_le_mul (hφ_bd t) hM (norm_nonneg _) hMφ_pos.le
      · rw [hφ_zero t htI, zero_smul, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) t
    · have h1 : Mφ * C₁ * (2 * R) < K := by dsimp only [K]; nlinarith [hR, hMφ_pos, hL, hC₁]
      calc Mφ * (C₁ * δ₁) * (2 * R) = (Mφ * C₁ * (2 * R)) * δ₁ := by ring
        _ < K * δ₁ := mul_lt_mul_of_pos_right h1 hδ₁
        _ = ε / 3 := by dsimp only [δ₁]; field_simp [hK.ne']
  have hmid := hN n hn
  calc dist (∫ t : ℝ, φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (w t)) ∂volume)
        (∫ t : ℝ, φ t • M₀' t (w t) ∂volume)
      ≤ dist (∫ t : ℝ, φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (w t)) ∂volume)
          (∫ t : ℝ, φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (wstep t)) ∂volume) +
        dist (∫ t : ℝ, φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (wstep t)) ∂volume)
          (∫ t : ℝ, φ t • M₀' t (wstep t) ∂volume) +
        dist (∫ t : ℝ, φ t • M₀' t (wstep t) ∂volume)
          (∫ t : ℝ, φ t • M₀' t (w t) ∂volume) :=
        (dist_triangle _ _ _).trans (add_le_add (dist_triangle _ _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add herr1 hmid) herr2
    _ = ε := by ring

/-- Weak-derivative product rule for globally Lipschitz bounded operator families `M₀`:
if `v` is the weak derivative of `u` on `ℝ`, then `t ↦ M₀ t (v t) + M₀' t (u t)` is the weak
derivative of `t ↦ M₀ t (u t)`. -/
theorem hasWeakLineDerivOn_multOp_of_lipschitz {u v : ℝ → H}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (huv : TauCeti.HasWeakLineDerivOn volume ⊤ u v 1)
    (M₀ : ℝ → (H →L[ℝ] H)) {C₀ L : ℝ} (hM₀_bdd : ∀ᵐ t ∂volume, ‖M₀ t‖ ≤ C₀)
    (hM₀_lip : ∀ s t : ℝ, ‖M₀ t - M₀ s‖ ≤ L * |t - s|)
    (M₀' : ℝ → (H →L[ℝ] H)) (hM₀'_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀' t x) volume)
    {C₁ : ℝ} (hM₀'_bdd : ∀ᵐ t ∂volume, ‖M₀' t‖ ≤ C₁)
    (hM₀_deriv : ∀ x : H, ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ M₀ s x) (M₀' t x) t) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (fun t ↦ M₀ t (u t))
      (fun t ↦ M₀ t (v t) + M₀' t (u t)) 1 := by
  have hM₀_cont : Continuous M₀ :=
    (LipschitzWith.of_dist_le' fun t s ↦ by
      rw [dist_eq_norm]
      simpa only [Real.dist_eq] using hM₀_lip s t).continuous
  have hM₀_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀ t x) volume := fun x ↦
    (hM₀_cont.clm_apply continuous_const).aestronglyMeasurable
  have hL0 : 0 ≤ L := by
    have h1 := hM₀_lip 0 1
    simp only [sub_zero, abs_one, mul_one] at h1
    exact (norm_nonneg _).trans h1
  have hC₀0 : 0 ≤ C₀ := by
    obtain ⟨t, ht⟩ := hM₀_bdd.exists
    exact (norm_nonneg _).trans ht
  have hC₁0 : 0 ≤ C₁ := by
    obtain ⟨t, ht⟩ := hM₀'_bdd.exists
    exact (norm_nonneg _).trans ht
  have hM₀_all : ∀ t : ℝ, ‖M₀ t‖ ≤ C₀ := fun t ↦ by
    by_contra hlt
    rw [not_le] at hlt
    have hopen : IsOpen {s : ℝ | C₀ < ‖M₀ s‖} := isOpen_lt continuous_const hM₀_cont.norm
    have hpos : 0 < volume {s : ℝ | C₀ < ‖M₀ s‖} := hopen.measure_pos volume ⟨t, hlt⟩
    have hzero : volume {s : ℝ | C₀ < ‖M₀ s‖} = 0 :=
      measure_mono_null (fun s hs ↦ not_le.mpr hs) (ae_iff.mp hM₀_bdd)
    exact hpos.ne' hzero
  have hloc_apply : ∀ (N : ℝ → (H →L[ℝ] H)) (C : ℝ) (f : ℝ → H),
      (∀ x : H, AEStronglyMeasurable (fun t ↦ N t x) volume) →
      (∀ᵐ t ∂volume, ‖N t‖ ≤ C) → LocallyIntegrable f volume →
      LocallyIntegrable (fun t ↦ N t (f t)) volume := fun N C f hNm hNb hf ↦ by
    have hC : 0 ≤ C := by obtain ⟨t, ht⟩ := hNb.exists; exact (norm_nonneg _).trans ht
    refine (hf.smul C).mono (aestronglyMeasurable_apply_of_strong hNm hf.aestronglyMeasurable) ?_
    filter_upwards [hNb] with t ht
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
    exact ((N t).le_opNorm _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have hMu_loc := hloc_apply M₀ C₀ u hM₀_meas hM₀_bdd hu
  have hMv_loc := hloc_apply M₀ C₀ v hM₀_meas hM₀_bdd hv
  have hM'u_loc := hloc_apply M₀' C₁ u hM₀'_meas hM₀'_bdd hu
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, hMu_loc.locallyIntegrableOn _,
    (hMv_loc.add hM'u_loc).locallyIntegrableOn _, fun φ ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hφ_supp : tsupport (φ : ℝ → ℝ) ⊆ Icc (-R) R := fun t ht ↦ by
    have hdist : dist t 0 ≤ R₀ := hR₀ ht
    rw [Real.dist_eq, sub_zero, abs_le] at hdist
    exact ⟨by linarith [le_max_left R₀ 1, hdist.1], by linarith [le_max_left R₀ 1, hdist.2]⟩
  have hφ_zero : ∀ t : ℝ, t ∉ Icc (-R) R → φ t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hφ_supp hmem)
  obtain ⟨c, hc⟩ := huv.exists_ae_eq_add_intervalIntegral_top 0
  let w : ℝ → H := fun t ↦ c + ∫ s in (0 : ℝ)..t, v s
  have hw_cont : Continuous w := continuous_const.add
    (intervalIntegral.continuous_primitive
      (fun a b ↦ (hv.integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0)
  have hw_ftc : ∀ t h : ℝ, w (t + h) - w t = ∫ s in t..(t + h), v s := fun t h ↦ by
    dsimp only [w]
    rw [add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left
      (hv.integrableOn_isCompact (isCompact_uIcc (a := 0) (b := t + h))).intervalIntegrable
      (hv.integrableOn_isCompact (isCompact_uIcc (a := 0) (b := t))).intervalIntegrable
  have hIcc_ne : (Icc (-R) R).Nonempty := ⟨0, ⟨by linarith, by linarith⟩⟩
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne φ.continuous.norm.continuousOn
  let Mφ : ℝ := ‖φ t₀‖ + 1
  have hMφ_pos : 0 < Mφ := by positivity
  have hφ_bd : ∀ t : ℝ, |φ t| ≤ Mφ := fun t ↦ by
    by_cases ht : t ∈ Icc (-R) R
    · exact (ht₀ ht).trans (by linarith)
    · rw [hφ_zero t ht, abs_zero]
      exact hMφ_pos.le
  have hφd_cont : Continuous (deriv (φ : ℝ → ℝ)) :=
    ContDiff.continuous_deriv φ.contDiff (by simp)
  obtain ⟨t_d, _, ht_d⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hφd_cont.norm.continuousOn
  let Mφ' : ℝ := ‖deriv (φ : ℝ → ℝ) t_d‖ + 1
  have hMφ'_pos : 0 < Mφ' := by positivity
  have hφd_bd : ∀ t : ℝ, ‖deriv (φ : ℝ → ℝ) t‖ ≤ Mφ' := fun t ↦ by
    by_cases ht : t ∈ Icc (-R) R
    · exact (ht_d ht).trans (by linarith)
    · have hnot : t ∉ tsupport (φ : ℝ → ℝ) := fun hmem ↦ ht (hφ_supp hmem)
      simp [(notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq, hMφ'_pos.le]
  let lhs : ℕ → H := fun n ↦
    ∫ t : ℝ, ((φ (t - 1 / ((n : ℝ) + 1)) - φ t) / (1 / ((n : ℝ) + 1))) • M₀ t (w t) ∂volume
  have hlhs_lim :
      Tendsto lhs atTop (𝓝 (-∫ t : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • M₀ t (w t) ∂volume)) := by
    obtain ⟨t₁, _, ht₁⟩ := (isCompact_Icc (a := -R - 1) (b := R + 1)).exists_isMaxOn
      ⟨0, ⟨by linarith, by linarith⟩⟩ hw_cont.norm.continuousOn
    let Mw1 : ℝ := ‖w t₁‖ + 1
    let bnd : ℝ → ℝ := (Icc (-R - 1) (R + 1)).indicator fun _ ↦ Mφ' * (C₀ * Mw1)
    have hbnd : Integrable bnd volume :=
      (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable
        (fun t : ℝ ↦ ((φ (t - 1 / ((n : ℝ) + 1)) - φ t) / (1 / ((n : ℝ) + 1))) • M₀ t (w t))
        volume := fun n ↦
      ((((φ.continuous.comp (continuous_id.sub continuous_const)).sub
        φ.continuous).div_const _).smul (hM₀_cont.clm_apply hw_cont)).aestronglyMeasurable
    have hbdd : ∀ n : ℕ, ∀ᵐ t ∂volume,
        ‖((φ (t - 1 / ((n : ℝ) + 1)) - φ t) / (1 / ((n : ℝ) + 1))) • M₀ t (w t)‖ ≤ bnd t :=
      fun n ↦ Eventually.of_forall fun t ↦ by
      let h : ℝ := 1 / ((n : ℝ) + 1)
      have hpos : 0 < h := by positivity
      have hle1 : h ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      dsimp only [bnd]
      by_cases htI : t ∈ Icc (-R - 1) (R + 1)
      · rw [Set.indicator_of_mem htI, norm_smul, Real.norm_eq_abs]
        have hmv : ‖φ (t - h) - φ t‖ ≤ Mφ' * ‖(t - h) - t‖ :=
          convex_univ.norm_image_sub_le_of_norm_deriv_le
            (fun s _ ↦ φ.contDiff.differentiable (by simp) s)
            (fun s _ ↦ hφd_bd s) (Set.mem_univ t) (Set.mem_univ (t - h))
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_sub_cancel_left, abs_neg,
          abs_of_pos hpos] at hmv
        have hq : |((φ (t - h) - φ t) / h)| ≤ Mφ' := by
          rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
          exact hmv
        have hMw : ‖M₀ t (w t)‖ ≤ C₀ * Mw1 :=
          ((M₀ t).le_opNorm _).trans (mul_le_mul (hM₀_all t)
            ((ht₁ htI).trans (by linarith)) (norm_nonneg _) hC₀0)
        exact mul_le_mul hq hMw (norm_nonneg _) hMφ'_pos.le
      · have h1 : t ∉ Icc (-R) R := fun hm ↦ htI ⟨by linarith [hm.1], by linarith [hm.2]⟩
        have h2 : t - h ∉ Icc (-R) R := fun hm ↦
          htI ⟨by linarith [hm.1, hpos], by linarith [hm.2, hle1]⟩
        rw [hφ_zero (t - h) h2, hφ_zero t h1, sub_self, zero_div, zero_smul, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) t
    have hlim : ∀ᵐ t ∂volume, Tendsto
        (fun n : ℕ ↦ ((φ (t - 1 / ((n : ℝ) + 1)) - φ t) / (1 / ((n : ℝ) + 1))) • M₀ t (w t))
        atTop (𝓝 ((-lineDeriv ℝ (φ : ℝ → ℝ) t 1) • M₀ t (w t))) :=
      Eventually.of_forall fun t ↦ by
      have hd : HasDerivAt (φ : ℝ → ℝ) (lineDeriv ℝ (φ : ℝ → ℝ) t 1) t := by
        rw [(φ.contDiff.differentiable (by simp) t).lineDeriv_eq_fderiv]
        exact (φ.contDiff.differentiable (by simp) t).hasFDerivAt.hasDerivAt
      have h_neg : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝[<] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg)
          (Eventually.of_forall fun _ ↦ by rw [Set.mem_Iio, neg_lt_zero]; positivity)
      have h_dq : Tendsto
          (fun n : ℕ ↦ (φ (t - 1 / ((n : ℝ) + 1)) - φ t) / (1 / ((n : ℝ) + 1)))
          atTop (𝓝 (-lineDeriv ℝ (φ : ℝ → ℝ) t 1)) := by
        refine (hd.tendsto_slope_zero_left.comp h_neg).neg.congr fun n ↦ ?_
        dsimp only [Function.comp_apply]
        rw [smul_eq_mul, inv_neg, ← sub_eq_add_neg]
        ring
      exact h_dq.smul tendsto_const_nhds
    simpa only [neg_smul, integral_neg] using
      tendsto_integral_of_dominated_convergence bnd hmeas hbnd hbdd hlim
  have hlhs_lim2 : Tendsto lhs atTop
      (𝓝 ((∫ t : ℝ, φ t • M₀ t (v t) ∂volume) + ∫ t : ℝ, φ t • M₀' t (w t) ∂volume)) := by
    let Φ : ℝ → (H →L[ℝ] H) := fun t ↦ φ t • M₀ t
    have hΦ_cont : Continuous Φ := φ.continuous.smul hM₀_cont
    have hΦ_supp : ∀ t : ℝ, t ∉ Icc (-R) R → Φ t = 0 := fun t ht ↦ by
      dsimp only [Φ]; rw [hφ_zero t ht, zero_smul]
    have hΦ_bdd : ∀ t : ℝ, ‖Φ t‖ ≤ Mφ * C₀ := fun t ↦ by
      dsimp only [Φ]; rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hφ_bd t) (hM₀_all t) (norm_nonneg _) hMφ_pos.le
    have hJ1 := tendsto_average_add_integral hR (by positivity) Φ hΦ_cont hΦ_supp hΦ_bdd hv
    have hJ2 := tendsto_slope_lipschitz_multOp hR hL0 hC₁0 φ hφ_supp M₀ hM₀_lip M₀'
      hM₀'_meas hM₀'_bdd hM₀_deriv hw_cont
    let J3 : ℕ → H := fun n ↦
      ∫ t : ℝ, φ t • ((1 / ((n : ℝ) + 1))⁻¹ •
        (M₀ (t + 1 / ((n : ℝ) + 1)) - M₀ t) (w (t + 1 / ((n : ℝ) + 1)) - w t)) ∂volume
    have hJ3 : Tendsto J3 atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let K₃ : ℝ := Mφ * L * (2 * R) + 1
      have hK₃ : 0 < K₃ := by positivity
      obtain ⟨δ, hδ, hδw⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous
          (hw_cont.continuousOn (s := Icc (-R) (R + 1))))
        (ε / K₃) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ one_pos)
      refine ⟨N, fun n hn ↦ ?_⟩
      let h : ℝ := 1 / ((n : ℝ) + 1)
      have hpos : 0 < h := by positivity
      have hlt : h < min δ 1 := (by dsimp only [h]; gcongr : h ≤ 1 / ((N : ℝ) + 1)).trans_lt hN
      have hle1 : h ≤ 1 := (hlt.trans_le (min_le_right _ _)).le
      have hltδ : h < δ := hlt.trans_le (min_le_left _ _)
      have hmeas3 : AEStronglyMeasurable (fun t : ℝ ↦
          φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (w (t + h) - w t))) volume :=
        (φ.continuous.smul (continuous_const.smul
          (((hM₀_cont.comp (continuous_id.add continuous_const)).sub hM₀_cont).clm_apply
            ((hw_cont.comp (continuous_id.add continuous_const)).sub
              hw_cont)))).aestronglyMeasurable
      let bnd3 : ℝ → ℝ := (Icc (-R) R).indicator fun _ ↦ Mφ * (L * (ε / K₃))
      have hbnd3 : Integrable bnd3 volume :=
        (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
      have hpt3 : ∀ t : ℝ, ‖φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (w (t + h) - w t))‖ ≤ bnd3 t :=
        fun t ↦ by
        dsimp only [bnd3]
        by_cases htI : t ∈ Icc (-R) R
        · rw [Set.indicator_of_mem htI, norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hpos)]
          have hw_dist : ‖w (t + h) - w t‖ ≤ ε / K₃ := by
            rw [← dist_eq_norm]
            exact (hδw (t + h) ⟨by linarith [htI.1, hpos], by linarith [htI.2, hle1]⟩
              t ⟨htI.1, by linarith [htI.2]⟩ (by
                rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hpos]; exact hltδ)).le
          have hM : ‖(M₀ (t + h) - M₀ t) (w (t + h) - w t)‖ ≤ L * h * (ε / K₃) :=
            ((M₀ (t + h) - M₀ t).le_opNorm _).trans (mul_le_mul
              ((hM₀_lip t (t + h)).trans_eq (by rw [add_sub_cancel_left, abs_of_pos hpos]))
              hw_dist (norm_nonneg _) (by positivity))
          have hinv : h⁻¹ * ‖(M₀ (t + h) - M₀ t) (w (t + h) - w t)‖ ≤ L * (ε / K₃) := by
            calc h⁻¹ * ‖(M₀ (t + h) - M₀ t) (w (t + h) - w t)‖ ≤ h⁻¹ * (L * h * (ε / K₃)) :=
                  mul_le_mul_of_nonneg_left hM (inv_nonneg.mpr hpos.le)
              _ = L * (ε / K₃) := by field_simp [hpos.ne']
          exact mul_le_mul (hφ_bd t) hinv (by positivity) hMφ_pos.le
        · rw [hφ_zero t htI, zero_smul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ by positivity) t
      rw [dist_zero_right]
      calc ‖J3 n‖ ≤ ∫ t : ℝ, ‖φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (w (t + h) - w t))‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, bnd3 t ∂volume :=
            integral_mono (hbnd3.mono' hmeas3 (Eventually.of_forall hpt3)).norm hbnd3 hpt3
        _ = Mφ * L * (2 * R) * (ε / K₃) := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Real.volume_real_Icc_of_le (by linarith)]
            ring
        _ < K₃ * (ε / K₃) := mul_lt_mul_of_pos_right (by dsimp only [K₃]; linarith) (by positivity)
        _ = ε := mul_div_cancel₀ _ hK₃.ne'
    have hcomp_int : ∀ {f : ℝ → H}, Continuous f →
        (∀ t : ℝ, t ∉ Icc (-R - 1) (R + 1) → f t = 0) → Integrable f volume :=
      fun hc hsupp ↦ hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R - 1) (b := R + 1))
          fun t ht ↦ by_contra fun hnot ↦ ht (hsupp t hnot))
    have hcomp_Icc : ∀ {f : ℝ → H}, Continuous f →
        (∀ t : ℝ, t ∉ Icc (-R) R → f t = 0) → Integrable f volume := fun hc hs ↦
      hcomp_int hc fun t ht ↦ hs t fun hm ↦ ht ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hdecomp : ∀ n : ℕ, lhs n =
        ((1 / ((n : ℝ) + 1))⁻¹ • ∫ t : ℝ, Φ t (∫ s in t..(t + 1 / ((n : ℝ) + 1)), v s ∂volume)
          ∂volume) +
        (∫ t : ℝ, φ t • ((1 / ((n : ℝ) + 1))⁻¹ • (M₀ (t + 1 / ((n : ℝ) + 1)) - M₀ t) (w t))
          ∂volume) +
        J3 n := fun n ↦ by
      let h : ℝ := 1 / ((n : ℝ) + 1)
      have hpos : 0 < h := by positivity
      have hle1 : h ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hint_sub : Integrable (fun t : ℝ ↦ (φ (t - h) / h) • M₀ t (w t)) volume :=
        hcomp_int (((φ.continuous.comp (continuous_id.sub continuous_const)).div_const h).smul
          (hM₀_cont.clm_apply hw_cont)) fun t ht ↦ by
          rw [hφ_zero (t - h) fun hm ↦ ht ⟨by linarith [hm.1, hpos], by linarith [hm.2, hle1]⟩,
            zero_div, zero_smul]
      have hint_un : Integrable (fun t : ℝ ↦ (φ t / h) • M₀ t (w t)) volume :=
        hcomp_Icc ((φ.continuous.div_const h).smul (hM₀_cont.clm_apply hw_cont)) fun t ht ↦ by
          rw [hφ_zero t ht, zero_div, zero_smul]
      have hint_shift : Integrable (fun t : ℝ ↦ (φ t / h) • M₀ (t + h) (w (t + h))) volume :=
        hcomp_Icc ((φ.continuous.div_const h).smul
          ((hM₀_cont.comp (continuous_id.add continuous_const)).clm_apply
            (hw_cont.comp (continuous_id.add continuous_const)))) fun t ht ↦ by
          rw [hφ_zero t ht, zero_div, zero_smul]
      have hint_1 : Integrable (fun t : ℝ ↦ Φ t (h⁻¹ • (w (t + h) - w t))) volume :=
        hcomp_Icc (hΦ_cont.clm_apply (continuous_const.smul
          ((hw_cont.comp (continuous_id.add continuous_const)).sub hw_cont))) fun t ht ↦ by
          rw [hΦ_supp t ht, zero_apply]
      have hint_2 : Integrable (fun t : ℝ ↦ φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (w t))) volume :=
        hcomp_Icc (φ.continuous.smul (continuous_const.smul
          (((hM₀_cont.comp (continuous_id.add continuous_const)).sub hM₀_cont).clm_apply
            hw_cont))) fun t ht ↦ by rw [hφ_zero t ht, zero_smul]
      have hint_3 : Integrable (fun t : ℝ ↦
          φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (w (t + h) - w t))) volume :=
        hcomp_Icc (φ.continuous.smul (continuous_const.smul
          (((hM₀_cont.comp (continuous_id.add continuous_const)).sub hM₀_cont).clm_apply
            ((hw_cont.comp (continuous_id.add continuous_const)).sub hw_cont)))) fun t ht ↦ by
          rw [hφ_zero t ht, zero_smul]
      have hint_12 : Integrable (fun t : ℝ ↦
          Φ t (h⁻¹ • (w (t + h) - w t)) + φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (w t))) volume :=
        hint_1.add hint_2
      have hshift : ∫ t : ℝ, (φ (t - h) / h) • M₀ t (w t) ∂volume =
          ∫ t : ℝ, (φ t / h) • M₀ (t + h) (w (t + h)) ∂volume := by
        simpa only [add_sub_cancel_right] using
          (integral_add_right_eq_self (fun t : ℝ ↦ (φ (t - h) / h) • M₀ t (w t)) h).symm
      have hlhs_eq :
          lhs n = ∫ t : ℝ, (φ t / h) • (M₀ (t + h) (w (t + h)) - M₀ t (w t)) ∂volume := by
        have hsp : lhs n = (∫ t : ℝ, (φ (t - h) / h) • M₀ t (w t) ∂volume) -
            ∫ t : ℝ, (φ t / h) • M₀ t (w t) ∂volume := by
          dsimp only [lhs]
          rw [← integral_sub hint_sub hint_un]
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          change ((φ (t - h) - φ t) / h) • M₀ t (w t) =
            (φ (t - h) / h) • M₀ t (w t) - (φ t / h) • M₀ t (w t)
          rw [sub_div, sub_smul]
        rw [hsp, hshift, ← integral_sub hint_shift hint_un]
        exact integral_congr_ae (Eventually.of_forall fun t ↦ (smul_sub _ _ _).symm)
      have hJ1_eq : (h⁻¹ • ∫ t : ℝ, Φ t (∫ s in t..(t + h), v s ∂volume) ∂volume) =
          ∫ t : ℝ, Φ t (h⁻¹ • (w (t + h) - w t)) ∂volume := by
        rw [← integral_smul h⁻¹]
        exact integral_congr_ae
          (Eventually.of_forall fun t ↦ by dsimp only; rw [map_smul, hw_ftc t h])
      have hJ3_eq : J3 n =
          ∫ t : ℝ, φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (w (t + h) - w t)) ∂volume := rfl
      change lhs n = (h⁻¹ • ∫ t : ℝ, Φ t (∫ s in t..(t + h), v s ∂volume) ∂volume) +
        (∫ t : ℝ, φ t • (h⁻¹ • (M₀ (t + h) - M₀ t) (w t)) ∂volume) + J3 n
      rw [hlhs_eq, hJ1_eq, hJ3_eq, ← integral_add hint_1 hint_2, ← integral_add hint_12 hint_3]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only [Φ]
      simp only [smul_apply, map_smul, map_sub, sub_apply, smul_smul, div_eq_inv_mul]
      module
    have hlim_sum : Tendsto (fun n : ℕ ↦
        ((1 / ((n : ℝ) + 1))⁻¹ • ∫ t : ℝ, Φ t (∫ s in t..(t + 1 / ((n : ℝ) + 1)), v s ∂volume)
          ∂volume) +
        (∫ t : ℝ, φ t • ((1 / ((n : ℝ) + 1))⁻¹ • (M₀ (t + 1 / ((n : ℝ) + 1)) - M₀ t) (w t))
          ∂volume) + J3 n)
        atTop (𝓝 ((∫ t : ℝ, φ t • M₀ t (v t) ∂volume) + ∫ t : ℝ, φ t • M₀' t (w t) ∂volume)) := by
      simpa only [add_zero, Φ, smul_apply] using (hJ1.add hJ2).add hJ3
    exact hlim_sum.congr fun n ↦ (hdecomp n).symm
  have hlim_eq := tendsto_nhds_unique hlhs_lim hlhs_lim2
  have heq_u_w₁ : (∫ t : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • M₀ t (u t) ∂volume) =
      ∫ t : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • M₀ t (w t) ∂volume :=
    integral_congr_ae (hc.mono fun t ht ↦ by dsimp only; rw [ht])
  have heq_u_w₂ : (∫ t : ℝ, φ t • (M₀ t (v t) + M₀' t (u t)) ∂volume) =
      (∫ t : ℝ, φ t • M₀ t (v t) ∂volume) + ∫ t : ℝ, φ t • M₀' t (w t) ∂volume := by
    have hi1 : Integrable (fun t : ℝ ↦ φ t • M₀ t (v t)) volume :=
      φ.integrable_smul (hMv_loc.locallyIntegrableOn _)
    have hi2 : Integrable (fun t : ℝ ↦ φ t • M₀' t (w t)) volume :=
      (φ.integrable_smul (hM'u_loc.locallyIntegrableOn _)).congr
        (hc.mono fun t ht ↦ by dsimp only; rw [ht])
    rw [← integral_add hi1 hi2]
    exact integral_congr_ae (hc.mono fun t ht ↦ by dsimp only; rw [ht, smul_add])
  rw [heq_u_w₁, heq_u_w₂]
  exact neg_eq_iff_eq_neg.mp hlim_eq

end LipschitzCommutator

section Witnesses

-- Nontrivial witness for `multOp`: the scalar time-varying multiplier
-- `M t = (2 + Real.sin t) • id` on `WeightedL2 1 ℝ` is bounded, self-adjoint, strictly positive
-- with lower bound `1`, and operator norm `≤ 3`.
example :
    ∃ M : ℝ → (ℝ →L[ℝ] ℝ),
      (∀ x : ℝ, AEStronglyMeasurable (fun t ↦ M t x) volume) ∧
      (∀ᵐ t ∂volume, ‖M t‖ ≤ 3) ∧
      (∀ᵐ t ∂volume, IsSelfAdjoint (M t)) ∧
      (∀ᵐ t ∂volume, ∀ x : ℝ, (1 : ℝ) * ‖x‖ ^ 2 ≤ ⟪M t x, x⟫_ℝ) ∧
      ∃ (hmeas : ∀ x : ℝ, AEStronglyMeasurable (fun t ↦ M t x) volume)
        (hbdd : ∀ᵐ t ∂volume, ‖M t‖ ≤ 3),
        IsStrictlyPositive (multOp 1 M hmeas hbdd) ∧
        ‖multOp 1 M hmeas hbdd‖ ≤ 3 := by
  let M : ℝ → (ℝ →L[ℝ] ℝ) := fun t ↦ (2 + Real.sin t) • ContinuousLinearMap.id ℝ ℝ
  have hM_cont : Continuous M :=
    (continuous_const.add Real.continuous_sin).smul continuous_const
  have hmeas : ∀ x : ℝ, AEStronglyMeasurable (fun t ↦ M t x) volume := fun x ↦
    (hM_cont.clm_apply continuous_const).aestronglyMeasurable
  have hbdd : ∀ᵐ t ∂volume, ‖M t‖ ≤ 3 := Eventually.of_forall fun t ↦ by
    dsimp only [M]
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one,
      abs_of_nonneg (by linarith [Real.neg_one_le_sin t])]
    linarith [Real.sin_le_one t]
  have hsa : ∀ᵐ t ∂volume, IsSelfAdjoint (M t) := Eventually.of_forall fun t ↦ by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪M t x, y⟫_ℝ = ⟪x, M t y⟫_ℝ
    simp only [M, smul_apply, ContinuousLinearMap.coe_id', id_eq,
      real_inner_smul_left, real_inner_smul_right]
  have hlo : ∀ᵐ t ∂volume, ∀ x : ℝ, (1 : ℝ) * ‖x‖ ^ 2 ≤ ⟪M t x, x⟫_ℝ :=
    Eventually.of_forall fun t x ↦ by
      dsimp only [M]
      rw [smul_apply, ContinuousLinearMap.coe_id', id_eq,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      nlinarith [Real.neg_one_le_sin t, sq_nonneg ‖x‖]
  exact ⟨M, hmeas, hbdd, hsa, hlo, hmeas, hbdd,
    isStrictlyPositive_multOp 1 hmeas hbdd hsa one_pos hlo, norm_multOp_le 1 hmeas hbdd⟩

end Witnesses

end PaperLib.WeightedEvolution
