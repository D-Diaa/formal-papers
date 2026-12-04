/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Topological.HighRankCone.RankKCone
public import PaperLib.Dynamics.Topological.HighRankCone.LinearCocycle
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Tereščák's k-Exponential Separation Theorem

This module develops bundle graph and cograph transforms, continuous splitting projections,
uniform exponential domination, asymptotic cone absorption, and Tereščák's $k$-exponential
separation theorem for continuous linear cocycles over compact base dynamics preserving a
rank-$k$ cone. All results are proved unconditionally under standard Lean axioms.

The underlying continuous linear cocycle structure (`LinearCocycle`) and discrete Lyapunov
functionals (`coneLyapunov`, `coneChainLyapunov`) are developed in
`PaperLib.Dynamics.Topological.HighRankCone.LinearCocycle`.

## Main Definitions and Results

* `IsConeDominated`: uniform block-domination predicate for a continuous linear cocycle `Φ`
  relative to an idempotent projection `P`, invertible diagonal block family `eA`, cone
  parameters `α`, `β`, contraction rate `q`, and exponential domination rate `domRate`.
* `smulCLE`, `scalingProj_block_bounds`, `isConeDominated_const_scalingProj`: block-norm
  estimates and verification of `IsConeDominated` for constant scaling-projection cocycles.
* `existsUnique_invariant_graphSection`: existence and uniqueness of a continuous
  cocycle-invariant rank-`k` graph section `L : K →ᵇ (P.range →L[ℝ] P.ker)` with `‖L‖ ≤ α`.
* `existsUnique_invariant_cographSection`: existence and uniqueness of a continuous
  cocycle-invariant cograph section `S : K →ᵇ (P.ker →L[ℝ] P.range)` with `‖S‖ ≤ β`.
* `splittingProj`: explicit continuous splitting projections onto `graphSubmodule P (L x)` along
  `cographSubmodule P (S x)`.
* `uniform_exponential_domination`: uniform exponential domination of the rank-`k` subbundle over
  the complementary subbundle.
* `asymptotic_cone_absorption`: absorption of every vector outside `E₂(x)` into every strictly
  wider standard cone `standardCone P α'`, with vanishing discrete cone Lyapunov functional.
* `terescak_k_exponential_separation`: existence of a continuous cocycle-invariant splitting
  `E = E₁(x) ⊕ E₂(x)` with `dim E₁(x) = k`, `E₁(x) ⊆ standardCone P α`,
  `E₂(x) ∩ standardCone P α = {0}`, continuous splitting projections, uniform exponential
  domination, uniqueness of the invariant rank-`k` subbundle, and asymptotic cone absorption.

## References

* P. Poláčik and I. Tereščák, *Exponential separation and invariant bundles for maps in ordered
  Banach spaces with applications to parabolic equations*, J. Dynam. Differential Equations **5**
  (1993), 279–303. DOI: `10.1007/bf01053163`.
-/

public section

namespace PaperLib.Dynamics.Topological.HighRankCone.TerescakSeparation

open scoped BoundedContinuousFunction
open PaperLib.Dynamics.Topological.HighRankCone
open PaperLib.Dynamics.Topological.HighRankCone.RankKCone
open PaperLib.Dynamics.Topological.HighRankCone.LinearCocycle

/-- Uniform cone-domination predicate for a continuous linear cocycle `Φ` over `K` relative to
an idempotent continuous projection `P`, invertible diagonal blocks `eA`, and parameters
`α, β, q, domRate`. -/
structure IsConeDominated {K : Type*} [TopologicalSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : LinearCocycle K E) (P : E →L[ℝ] E) (hP : IsIdempotentElem P)
    (eA : K → (P.range ≃L[ℝ] P.range)) (α β q domRate : ℝ) : Prop where
  /-- Agreement of `eA x` with `blockA P (Φ.gen x)`. -/
  hA : ∀ x, (eA x).toContinuousLinearMap = blockA P (Φ.gen x)
  /-- Continuity of the inverse diagonal block `x ↦ (eA x).symm`. -/
  continuous_eA_symm : Continuous (fun x => (eA x).symm.toContinuousLinearMap)
  /-- Nonnegativity of the graph-cone opening parameter `α`. -/
  hα : 0 ≤ α
  /-- Nonnegativity of the cograph opening parameter `β`. -/
  hβ : 0 ≤ β
  /-- Strict transversality condition `α * β < 1`. -/
  hαβ : α * β < 1
  /-- Nonnegativity of the contraction factor `q`. -/
  hq_nonneg : 0 ≤ q
  /-- Strict contraction bound `q < 1`. -/
  hq_lt_one : q < 1
  /-- Nonnegativity of the exponential domination rate `domRate`. -/
  hdom_nonneg : 0 ≤ domRate
  /-- Strict exponential domination bound `domRate < 1`. -/
  hdom_lt_one : domRate < 1
  /-- Uniform Neumann-series margin for `blockA + blockB ∘ L`. -/
  hB : ∀ x, ‖(eA x).symm.toContinuousLinearMap‖ * ‖blockB P (Φ.gen x)‖ * α ≤ q
  /-- Uniform self-map bound for the bundle graph transform on the `α`-ball. -/
  hCD : ∀ x, ‖(eA x).symm.toContinuousLinearMap‖ *
      (‖blockC P hP (Φ.gen x)‖ + ‖blockD P hP (Φ.gen x)‖ * α) ≤
      α * (1 - ‖(eA x).symm.toContinuousLinearMap‖ * ‖blockB P (Φ.gen x)‖ * α)
  /-- Uniform contraction bound for the bundle graph transform. -/
  hG_lip : ∀ x, ‖(eA x).symm.toContinuousLinearMap‖ *
      (‖blockD P hP (Φ.gen x)‖ + α * ‖blockB P (Φ.gen x)‖) ≤
      q * (1 - ‖(eA x).symm.toContinuousLinearMap‖ * ‖blockB P (Φ.gen x)‖ * α)
  /-- Uniform self-map bound for the bundle cograph transform on the `β`-ball. -/
  hK_self : ∀ x, ‖(eA x).symm.toContinuousLinearMap‖ *
      (‖blockC P hP (Φ.gen x)‖ * β ^ 2 + ‖blockD P hP (Φ.gen x)‖ * β +
        ‖blockB P (Φ.gen x)‖) ≤ β
  /-- Uniform contraction bound for the bundle cograph transform. -/
  hK_lip : ∀ x, ‖(eA x).symm.toContinuousLinearMap‖ *
      (2 * ‖blockC P hP (Φ.gen x)‖ * β + ‖blockD P hP (Φ.gen x)‖) ≤ q
  /-- Uniform one-step exponential domination inequality between `E₂` and `E₁`. -/
  hdom : ∀ x, ‖(eA x).symm.toContinuousLinearMap‖ *
      (‖blockC P hP (Φ.gen x)‖ * β + ‖blockD P hP (Φ.gen x)‖) ≤
      domRate * (1 - ‖(eA x).symm.toContinuousLinearMap‖ * ‖blockB P (Φ.gen x)‖ * α)

/-- Scalar multiplication by a nonzero real number as a continuous linear equivalence. -/
@[expose] noncomputable def smulCLE {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ} (hc : c ≠ 0) : F ≃L[ℝ] F where
  toFun v := c • v
  map_add' := smul_add c
  map_smul' r v := smul_comm c r v
  invFun v := c⁻¹ • v
  left_inv v := inv_smul_smul₀ hc v
  right_inv v := smul_inv_smul₀ hc v
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

/-- Evaluation of `smulCLE hc` on a vector. -/
@[simp] lemma smulCLE_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ} (hc : c ≠ 0) (v : F) :
    smulCLE hc v = c • v := rfl

/-- Evaluation of `(smulCLE hc).symm` on a vector. -/
@[simp] lemma smulCLE_symm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ} (hc : c ≠ 0) (v : F) :
    (smulCLE hc).symm v = c⁻¹ • v := rfl

section ConeDomination

variable {K : Type*} [TopologicalSpace K]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Block norms of the scaling-projection operator `μ₁ • P + μ₂ • (1 - P)` satisfy the uniform
cone-domination hypotheses whenever `0 ≤ μ₂ < μ₁`. -/
lemma scalingProj_block_bounds {P : E →L[ℝ] E} (hP : IsIdempotentElem P)
    {μ₁ μ₂ : ℝ} (hμ₂ : 0 ≤ μ₂) (hμ : μ₂ < μ₁) :
    (smulCLE (show μ₁ ≠ 0 by linarith) : P.range ≃L[ℝ] P.range).toContinuousLinearMap =
        blockA P (μ₁ • P + μ₂ • (ContinuousLinearMap.id ℝ E - P)) ∧
      ‖(smulCLE (show μ₁ ≠ 0 by linarith) : P.range ≃L[ℝ] P.range).symm.toContinuousLinearMap‖ ≤
        μ₁⁻¹ ∧
      blockB P (μ₁ • P + μ₂ • (ContinuousLinearMap.id ℝ E - P)) = 0 ∧
      blockC P hP (μ₁ • P + μ₂ • (ContinuousLinearMap.id ℝ E - P)) = 0 ∧
      ‖blockD P hP (μ₁ • P + μ₂ • (ContinuousLinearMap.id ℝ E - P))‖ ≤ μ₂ := by
  have hP_apply : ∀ v : E, P (P v) = P v := fun v => DFunLike.congr_fun hP v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨v, hv⟩
    obtain ⟨w, rfl⟩ := hv
    rw [ContinuousLinearEquiv.coe_coe, smulCLE_apply, blockA_apply]
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
      map_sub, hP_apply, sub_self, smul_zero, add_zero, SetLike.val_smul]
    exact congr_arg (μ₁ • ·) (hP_apply _).symm
  · have hμ₁ : 0 < μ₁ := by linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hμ₁.le) fun v => ?_
    rw [ContinuousLinearEquiv.coe_coe, smulCLE_symm_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hμ₁.le)]
  · ext ⟨v, hv⟩
    have hv' : P v = 0 := hv
    rw [zero_apply, ZeroMemClass.coe_zero, blockB_apply]
    simp [hv']
  · ext ⟨v, hv⟩
    obtain ⟨w, rfl⟩ := hv
    rw [zero_apply, ZeroMemClass.coe_zero, blockC_apply]
    simp [hP_apply, sub_self]
  · refine ContinuousLinearMap.opNorm_le_bound _ hμ₂ fun ⟨v, hv⟩ => ?_
    have hv' : P v = 0 := hv
    have hD : (blockD P hP (μ₁ • P + μ₂ • (ContinuousLinearMap.id ℝ E - P)) ⟨v, hv⟩ : E) =
        μ₂ • v := by
      rw [blockD_apply]
      simp [hv']
    change ‖(blockD P hP (μ₁ • P + μ₂ • (ContinuousLinearMap.id ℝ E - P)) ⟨v, hv⟩ : E)‖ ≤
      μ₂ * ‖v‖
    rw [hD, norm_smul, Real.norm_of_nonneg hμ₂]

/-- A constant cocycle with generator `μ₁ • P + μ₂ • (1 - P)` satisfies `IsConeDominated` for
any `0 ≤ μ₂ < μ₁` and any idempotent projection `P`. -/
lemma isConeDominated_const_scalingProj (σ : K ≃ₜ K)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P)
    {μ₁ μ₂ : ℝ} (hμ₂ : 0 ≤ μ₂) (hμ : μ₂ < μ₁) :
    IsConeDominated
      (LinearCocycle.const σ (μ₁ • P + μ₂ • (ContinuousLinearMap.id ℝ E - P)))
      P hP (fun _ => smulCLE (by linarith : μ₁ ≠ 0)) 1 (1 / 2) (μ₂ / μ₁) (μ₂ / μ₁) := by
  let T := μ₁ • P + μ₂ • (ContinuousLinearMap.id ℝ E - P)
  let eA : P.range ≃L[ℝ] P.range := smulCLE (by linarith : μ₁ ≠ 0)
  have hb := scalingProj_block_bounds hP hμ₂ hμ
  have hAeq : eA.toContinuousLinearMap = blockA P T := hb.1
  have hAinv : ‖eA.symm.toContinuousLinearMap‖ ≤ μ₁⁻¹ := hb.2.1
  have hB0 : blockB P T = 0 := hb.2.2.1
  have hC0 : blockC P hP T = 0 := hb.2.2.2.1
  have hDle : ‖blockD P hP T‖ ≤ μ₂ := hb.2.2.2.2
  have hμ₁ : 0 < μ₁ := by linarith
  have hq0 : 0 ≤ μ₂ / μ₁ := div_nonneg hμ₂ hμ₁.le
  have hq1 : μ₂ / μ₁ < 1 := (div_lt_one hμ₁).2 hμ
  have hAD : ‖eA.symm.toContinuousLinearMap‖ * ‖blockD P hP T‖ ≤ μ₂ / μ₁ := by
    calc ‖eA.symm.toContinuousLinearMap‖ * ‖blockD P hP T‖
        ≤ μ₁⁻¹ * μ₂ := mul_le_mul hAinv hDle (norm_nonneg _) (inv_nonneg.2 hμ₁.le)
      _ = μ₂ / μ₁ := by ring
  refine
    { hA := fun _ => hAeq
      continuous_eA_symm := continuous_const
      hα := zero_le_one
      hβ := by norm_num
      hαβ := by norm_num
      hq_nonneg := hq0
      hq_lt_one := hq1
      hdom_nonneg := hq0
      hdom_lt_one := hq1
      hB := fun _ => ?_
      hCD := fun _ => ?_
      hG_lip := fun _ => ?_
      hK_self := fun _ => ?_
      hK_lip := fun _ => ?_
      hdom := fun _ => ?_ }
  · change ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * 1 ≤ μ₂ / μ₁
    simp only [hB0, norm_zero, mul_zero, zero_mul]
    exact hq0
  · change ‖eA.symm.toContinuousLinearMap‖ * (‖blockC P hP T‖ + ‖blockD P hP T‖ * 1) ≤
      1 * (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * 1)
    simp only [hB0, hC0, norm_zero, zero_add, mul_one, mul_zero, sub_zero]
    exact hAD.trans hq1.le
  · change ‖eA.symm.toContinuousLinearMap‖ * (‖blockD P hP T‖ + 1 * ‖blockB P T‖) ≤
      (μ₂ / μ₁) * (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * 1)
    simp only [hB0, norm_zero, mul_zero, add_zero, sub_zero, mul_one]
    exact hAD
  · change ‖eA.symm.toContinuousLinearMap‖ *
      (‖blockC P hP T‖ * (1 / 2) ^ 2 + ‖blockD P hP T‖ * (1 / 2) + ‖blockB P T‖) ≤ 1 / 2
    simp only [hB0, hC0, norm_zero, zero_mul, zero_add, add_zero]
    linarith [hAD, hq1]
  · change ‖eA.symm.toContinuousLinearMap‖ *
      (2 * ‖blockC P hP T‖ * (1 / 2) + ‖blockD P hP T‖) ≤ μ₂ / μ₁
    simp only [hC0, norm_zero, mul_zero, zero_mul, zero_add]
    exact hAD
  · change ‖eA.symm.toContinuousLinearMap‖ *
      (‖blockC P hP T‖ * (1 / 2) + ‖blockD P hP T‖) ≤
      (μ₂ / μ₁) * (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * 1)
    simp only [hB0, hC0, norm_zero, zero_mul, zero_add, mul_zero, sub_zero, mul_one]
    exact hAD

private lemma continuous_clm_comp {X E₁ E₂ E₃ : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] {f : X → (E₂ →L[ℝ] E₃)} {g : X → (E₁ →L[ℝ] E₂)}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => (f x).comp (g x)) := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  have h1 : ∀ᶠ x in nhds x₀, ‖f x‖ ≤ ‖f x₀‖ + 1 :=
    (hf.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hx => hx.le
  have hle : ∀ᶠ x in nhds x₀,
      ‖(f x).comp (g x) - (f x₀).comp (g x₀)‖ ≤
        (‖f x₀‖ + 1) * ‖g x - g x₀‖ + ‖f x - f x₀‖ * ‖g x₀‖ :=
    h1.mono fun x hx => by
      have hsub : (f x).comp (g x) - (f x₀).comp (g x₀) =
          (f x).comp (g x - g x₀) + (f x - f x₀).comp (g x₀) := by
        ext v
        simp [sub_add_sub_cancel]
      rw [hsub]
      refine (norm_add_le _ _).trans <| (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
        (ContinuousLinearMap.opNorm_comp_le _ _)).trans <| by gcongr
  exact squeeze_zero_norm' hle <| by
    have hgt := (tendsto_sub_nhds_zero_iff.mpr (hg.continuousAt (x := x₀))).norm
    have hft := (tendsto_sub_nhds_zero_iff.mpr (hf.continuousAt (x := x₀))).norm
    simpa using (hgt.const_mul (‖f x₀‖ + 1)).add (hft.mul_const ‖g x₀‖)

/-- For any continuous section `L` in the `α`-ball, the pushed-forward graph operator
`x ↦ graphTransform P hP (Φ.gen (Φ.base.symm x)) (L (Φ.base.symm x))` is continuous on `K`. -/
lemma continuous_bundleGraphOp {Φ : LinearCocycle K E} {P : E →L[ℝ] E} {hP : IsIdempotentElem P}
    [Module.Finite ℝ P.range] {eA : K → (P.range ≃L[ℝ] P.range)} {α β q domRate : ℝ}
    (hd : IsConeDominated Φ P hP eA α β q domRate)
    (L : K →ᵇ (P.range →L[ℝ] P.ker)) (hL : ‖L‖ ≤ α) :
    Continuous (fun x =>
      graphTransform P hP (Φ.gen (Φ.base.symm x)) (L (Φ.base.symm x))) := by
  obtain ⟨hA_cont, hB_cont, hC_cont, hD_cont⟩ := Φ.continuous_blocks hP
  let M : K → (P.range →L[ℝ] P.range) :=
    fun x => blockA P (Φ.gen x) + (blockB P (Φ.gen x)).comp (L x)
  let N : K → (P.range →L[ℝ] P.ker) :=
    fun x => blockC P hP (Φ.gen x) + (blockD P hP (Φ.gen x)).comp (L x)
  let R : K → (P.range →L[ℝ] P.range) := fun x => Ring.inverse (M x)
  have hM_cont : Continuous M := hA_cont.add (continuous_clm_comp hB_cont L.continuous)
  have hN_cont : Continuous N := hC_cont.add (continuous_clm_comp hD_cont L.continuous)
  have hinv : ∀ x, M x * R x = 1 ∧ R x * M x = 1 ∧
      ‖R x‖ ≤ (1 - q)⁻¹ * ‖(eA x).symm.toContinuousLinearMap‖ := by
    intro x
    let S : P.range →L[ℝ] P.range :=
      (eA x).symm.toContinuousLinearMap.comp ((blockB P (Φ.gen x)).comp (L x))
    have hS_le : ‖S‖ ≤ q := by
      calc ‖S‖
          ≤ ‖(eA x).symm.toContinuousLinearMap‖ * ‖(blockB P (Φ.gen x)).comp (L x)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖(eA x).symm.toContinuousLinearMap‖ * (‖blockB P (Φ.gen x)‖ * ‖L x‖) := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖(eA x).symm.toContinuousLinearMap‖ * (‖blockB P (Φ.gen x)‖ * α) := by
            gcongr; exact (L.norm_coe_le_norm x).trans hL
        _ = ‖(eA x).symm.toContinuousLinearMap‖ * ‖blockB P (Φ.gen x)‖ * α := by ring
        _ ≤ q := hd.hB x
    have hS_lt : ‖-S‖ < 1 := by rw [norm_neg]; exact hS_le.trans_lt hd.hq_lt_one
    let uS : (P.range →L[ℝ] P.range)ˣ := Units.oneSub (-S) hS_lt
    let uA : (P.range →L[ℝ] P.range)ˣ :=
      ⟨(eA x).toContinuousLinearMap, (eA x).symm.toContinuousLinearMap,
        by ext v; simp, by ext v; simp⟩
    let uM : (P.range →L[ℝ] P.range)ˣ := uA * uS
    have huS_val : (uS : P.range →L[ℝ] P.range) = 1 + S := by
      simp [uS, Units.val_oneSub, sub_neg_eq_add]
    have huM : (uM : P.range →L[ℝ] P.range) = M x := by
      apply ContinuousLinearMap.ext; intro v
      have h1 : (uM : P.range →L[ℝ] P.range) v =
          (eA x).toContinuousLinearMap ((1 + S) v) := by simp [uM, uA, huS_val]
      rw [h1, add_apply, one_apply_eq_self, map_add]
      change (eA x).toContinuousLinearMap v +
        (eA x) ((eA x).symm (blockB P (Φ.gen x) (L x v))) = _
      rw [hd.hA x, ContinuousLinearEquiv.apply_symm_apply]; rfl
    have hR_eq : R x = (↑uM⁻¹ : P.range →L[ℝ] P.range) := by
      change Ring.inverse (M x) = _; rw [← huM, Ring.inverse_unit]
    have huS_eq : (↑uS⁻¹ : P.range →L[ℝ] P.range) = 1 - S * ↑uS⁻¹ :=
      eq_sub_of_add_eq <| by
        have h1 : (1 + S) * (↑uS⁻¹ : P.range →L[ℝ] P.range) = 1 := by simp [huS_val]
        rwa [add_mul, one_mul] at h1
    have h1_le : ‖(1 : P.range →L[ℝ] P.range)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    have huS_norm : ‖(↑uS⁻¹ : P.range →L[ℝ] P.range)‖ ≤ (1 - q)⁻¹ := by
      have h1 : ‖(↑uS⁻¹ : P.range →L[ℝ] P.range)‖ ≤
          1 + q * ‖(↑uS⁻¹ : P.range →L[ℝ] P.range)‖ := by
        calc ‖(↑uS⁻¹ : P.range →L[ℝ] P.range)‖
            = ‖1 - S * (↑uS⁻¹ : P.range →L[ℝ] P.range)‖ := congr_arg norm huS_eq
          _ ≤ ‖(1 : P.range →L[ℝ] P.range)‖ +
              ‖S * (↑uS⁻¹ : P.range →L[ℝ] P.range)‖ := norm_sub_le _ _
          _ ≤ 1 + ‖S‖ * ‖(↑uS⁻¹ : P.range →L[ℝ] P.range)‖ :=
              add_le_add h1_le (ContinuousLinearMap.opNorm_comp_le _ _)
          _ ≤ 1 + q * ‖(↑uS⁻¹ : P.range →L[ℝ] P.range)‖ := by gcongr
      have hpos : 0 < 1 - q := sub_pos.mpr hd.hq_lt_one
      rw [← one_div (1 - q), le_div_iff₀' hpos]
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [← huM, hR_eq]; exact uM.val_inv
    · rw [← huM, hR_eq]; exact uM.inv_val
    · rw [hR_eq]
      have huM_inv : (↑uM⁻¹ : P.range →L[ℝ] P.range) =
          (↑uS⁻¹ : P.range →L[ℝ] P.range) * (eA x).symm.toContinuousLinearMap := by
        simp [uM, uA, mul_inv_rev]
      rw [huM_inv]
      calc ‖(↑uS⁻¹ : P.range →L[ℝ] P.range) * (eA x).symm.toContinuousLinearMap‖
          ≤ ‖(↑uS⁻¹ : P.range →L[ℝ] P.range)‖ * ‖(eA x).symm.toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (1 - q)⁻¹ * ‖(eA x).symm.toContinuousLinearMap‖ := by gcongr
  have hR_cont : Continuous R := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
    have hpos : 0 < 1 - q := sub_pos.mpr hd.hq_lt_one
    have hbound : ∀ᶠ x in nhds x₀,
        ‖(eA x).symm.toContinuousLinearMap‖ ≤ ‖(eA x₀).symm.toContinuousLinearMap‖ + 1 :=
      (hd.continuous_eA_symm.norm.continuousAt.eventually
        (gt_mem_nhds (lt_add_one _))).mono fun _ hx => hx.le
    let C₀ : ℝ := (1 - q)⁻¹ * (‖(eA x₀).symm.toContinuousLinearMap‖ + 1) * ‖R x₀‖
    have hle : ∀ᶠ x in nhds x₀, ‖R x - R x₀‖ ≤ C₀ * ‖M x - M x₀‖ :=
      hbound.mono fun x hx => by
        have hres : R x - R x₀ = R x * (M x₀ - M x) * R x₀ := by
          rw [mul_sub, sub_mul, mul_assoc, (hinv x₀).1, mul_one, (hinv x).2.1, one_mul]
        rw [hres]
        have hRx : ‖R x‖ ≤ (1 - q)⁻¹ * (‖(eA x₀).symm.toContinuousLinearMap‖ + 1) :=
          (hinv x).2.2.trans (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hpos.le))
        calc ‖R x * (M x₀ - M x) * R x₀‖
            ≤ ‖R x * (M x₀ - M x)‖ * ‖R x₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖R x‖ * ‖M x₀ - M x‖) * ‖R x₀‖ := by
              gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖R x‖ * ‖R x₀‖ * ‖M x - M x₀‖ := by rw [norm_sub_rev]; ring
          _ ≤ ((1 - q)⁻¹ * (‖(eA x₀).symm.toContinuousLinearMap‖ + 1)) *
              ‖R x₀‖ * ‖M x - M x₀‖ := by gcongr
          _ = C₀ * ‖M x - M x₀‖ := rfl
    have hMt : Filter.Tendsto (fun x => ‖M x - M x₀‖) (nhds x₀) (nhds 0) := by
      simpa using (tendsto_sub_nhds_zero_iff.mpr hM_cont.continuousAt).norm
    exact squeeze_zero_norm' hle (by simpa using hMt.const_mul C₀)
  have hgt_eq : (fun x => graphTransform P hP (Φ.gen x) (L x)) =
      (fun x => (N x).comp (R x)) := by
    funext x
    exact graphTransform_eq_comp_of_inverse hP (hinv x).1 (hinv x).2.1
  have hcont : Continuous (fun x => graphTransform P hP (Φ.gen x) (L x)) := by
    rw [hgt_eq]
    exact continuous_clm_comp hN_cont hR_cont
  exact hcont.comp Φ.base.symm.continuous

/-- The bundle graph transform acting on the closed `α`-ball of continuous sections over a
compact base space `K`. -/
noncomputable def bundleGraphMap [CompactSpace K]
    {Φ : LinearCocycle K E} {P : E →L[ℝ] E} {hP : IsIdempotentElem P}
    [Module.Finite ℝ P.range] {eA : K → (P.range ≃L[ℝ] P.range)} {α β q domRate : ℝ}
    (hd : IsConeDominated Φ P hP eA α β q domRate)
    (L : Metric.closedBall (0 : K →ᵇ (P.range →L[ℝ] P.ker)) α) :
    K →ᵇ (P.range →L[ℝ] P.ker) :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => graphTransform P hP (Φ.gen (Φ.base.symm x)) (L.1 (Φ.base.symm x)),
      continuous_bundleGraphOp hd L.1 (mem_closedBall_zero_iff.mp L.2)⟩

/-- The bundle graph transform maps the closed `α`-ball into itself and is a `q`-contraction. -/
lemma bundleGraphMap_self_and_contract [CompactSpace K]
    {Φ : LinearCocycle K E} {P : E →L[ℝ] E} {hP : IsIdempotentElem P}
    [Module.Finite ℝ P.range] {eA : K → (P.range ≃L[ℝ] P.range)} {α β q domRate : ℝ}
    (hd : IsConeDominated Φ P hP eA α β q domRate) :
    (∀ L : Metric.closedBall (0 : K →ᵇ (P.range →L[ℝ] P.ker)) α,
      bundleGraphMap hd L ∈ Metric.closedBall (0 : K →ᵇ (P.range →L[ℝ] P.ker)) α) ∧
    (∀ L₁ L₂ : Metric.closedBall (0 : K →ᵇ (P.range →L[ℝ] P.ker)) α,
      ‖bundleGraphMap hd L₁ - bundleGraphMap hd L₂‖ ≤ q * ‖L₁.1 - L₂.1‖) := by
  refine ⟨?_, ?_⟩
  · intro L
    rw [mem_closedBall_zero_iff]
    refine (BoundedContinuousFunction.norm_le hd.hα).mpr fun x => ?_
    let y := Φ.base.symm x
    have hα : 0 ≤ α := hd.hα
    have hL : ‖L.1 y‖ ≤ α :=
      (BoundedContinuousFunction.norm_coe_le_norm L.1 y).trans (mem_closedBall_zero_iff.mp L.2)
    have hB : ‖(eA y).symm.toContinuousLinearMap‖ * ‖blockB P (Φ.gen y)‖ * α < 1 :=
      (hd.hB y).trans_lt hd.hq_lt_one
    have hCD := hd.hCD y
    change ‖graphTransform P hP (Φ.gen y) (L.1 y)‖ ≤ α
    apply norm_graphTransform_le hP (eA y) (hd.hA y) <;> assumption
  · intro L₁ L₂
    refine (BoundedContinuousFunction.norm_le
      (mul_nonneg hd.hq_nonneg (norm_nonneg _))).mpr fun x => ?_
    let y := Φ.base.symm x
    have hL₁ : ‖L₁.1 y‖ ≤ α :=
      (BoundedContinuousFunction.norm_coe_le_norm L₁.1 y).trans (mem_closedBall_zero_iff.mp L₁.2)
    have hL₂ : ‖L₂.1 y‖ ≤ α :=
      (BoundedContinuousFunction.norm_coe_le_norm L₂.1 y).trans (mem_closedBall_zero_iff.mp L₂.2)
    have hB : ‖(eA y).symm.toContinuousLinearMap‖ * ‖blockB P (Φ.gen y)‖ * α < 1 :=
      (hd.hB y).trans_lt hd.hq_lt_one
    have hden : 0 < 1 - ‖(eA y).symm.toContinuousLinearMap‖ * ‖blockB P (Φ.gen y)‖ * α :=
      sub_pos.mpr hB
    have hfrac :
        ‖(eA y).symm.toContinuousLinearMap‖ *
          (‖blockD P hP (Φ.gen y)‖ + α * ‖blockB P (Φ.gen y)‖) /
          (1 - ‖(eA y).symm.toContinuousLinearMap‖ * ‖blockB P (Φ.gen y)‖ * α) ≤ q :=
      (div_le_iff₀ hden).mpr (hd.hG_lip y)
    have hstep :
        ‖graphTransform P hP (Φ.gen y) (L₁.1 y) -
          graphTransform P hP (Φ.gen y) (L₂.1 y)‖ ≤
          q * ‖L₁.1 y - L₂.1 y‖ :=
      (norm_graphTransform_sub_le hP (eA y) (hd.hA y) hd.hα hB (hd.hCD y) hL₁ hL₂).trans
        (mul_le_mul_of_nonneg_right hfrac (norm_nonneg _))
    change ‖graphTransform P hP (Φ.gen y) (L₁.1 y) -
      graphTransform P hP (Φ.gen y) (L₂.1 y)‖ ≤ q * ‖L₁.1 - L₂.1‖
    exact hstep.trans
      (mul_le_mul_of_nonneg_left
        (BoundedContinuousFunction.norm_coe_le_norm (L₁.1 - L₂.1) y) hd.hq_nonneg)

/-- Existence and uniqueness of a continuous cocycle-invariant rank-`k` graph section
`L : K →ᵇ (P.range →L[ℝ] P.ker)` with `‖L‖ ≤ α`. -/
theorem existsUnique_invariant_graphSection [CompactSpace K] [CompleteSpace E]
    {Φ : LinearCocycle K E} {P : E →L[ℝ] E} {hP : IsIdempotentElem P}
    [Module.Finite ℝ P.range] {eA : K → (P.range ≃L[ℝ] P.range)} {α β q domRate : ℝ}
    (hd : IsConeDominated Φ P hP eA α β q domRate) :
    ∃! L : K →ᵇ (P.range →L[ℝ] P.ker),
      ‖L‖ ≤ α ∧
      ∀ x : K, Submodule.map (Φ.gen x).toLinearMap (graphSubmodule P (L x)) =
        graphSubmodule P (L (Φ.base x)) := by
  let B := Metric.closedBall (0 : K →ᵇ (P.range →L[ℝ] P.ker)) α
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  let F : B → B := fun L => ⟨bundleGraphMap hd L, (bundleGraphMap_self_and_contract hd).1 L⟩
  let q' : NNReal := ⟨q, hd.hq_nonneg⟩
  have hF : ContractingWith q' F := by
    refine ⟨hd.hq_lt_one, LipschitzWith.of_dist_le_mul fun L₁ L₂ => ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact (bundleGraphMap_self_and_contract hd).2 L₁ L₂
  let L0 : B := ⟨0, Metric.mem_closedBall_self hd.hα⟩
  rcases hF.exists_fixedPoint L0 (edist_ne_top _ _) with ⟨L, hL_fix, _⟩
  have hL_norm : ‖L.1‖ ≤ α := mem_closedBall_zero_iff.mp L.2
  have hbij : ∀ (M : K →ᵇ (P.range →L[ℝ] P.ker)) (hM : ‖M‖ ≤ α) (x : K),
      Function.Bijective
        (blockA P (Φ.gen x) + (blockB P (Φ.gen x)).comp (M x)) := by
    intro M hM x
    set f : P.range →L[ℝ] P.range :=
      blockA P (Φ.gen x) + (blockB P (Φ.gen x)).comp (M x)
    have hinj : Function.Injective f.toLinearMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      have hfu : blockA P (Φ.gen x) u + blockB P (Φ.gen x) (M x u) = 0 := hu
      have heA : (eA x) u = -blockB P (Φ.gen x) (M x u) := by
        have h1 : (eA x) u = blockA P (Φ.gen x) u :=
          DFunLike.congr_fun (hd.hA x) u
        rw [h1]
        exact eq_neg_of_add_eq_zero_left hfu
      have hu_eq : u = -(eA x).symm (blockB P (Φ.gen x) (M x u)) := by
        have h2 := congr_arg (eA x).symm heA
        simpa using h2
      have hMx : ‖M x‖ ≤ α := (M.norm_coe_le_norm x).trans hM
      have hnorm : ‖u‖ ≤ q * ‖u‖ := by
        calc
          ‖u‖ = ‖-(eA x).symm (blockB P (Φ.gen x) (M x u))‖ := congr_arg norm hu_eq
          _ = ‖(eA x).symm (blockB P (Φ.gen x) (M x u))‖ := norm_neg _
          _ ≤ ‖(eA x).symm.toContinuousLinearMap‖ * ‖blockB P (Φ.gen x) (M x u)‖ :=
            (eA x).symm.toContinuousLinearMap.le_opNorm _
          _ ≤ ‖(eA x).symm.toContinuousLinearMap‖ *
              (‖blockB P (Φ.gen x)‖ * ‖M x u‖) := by
            gcongr
            exact (blockB P (Φ.gen x)).le_opNorm _
          _ ≤ ‖(eA x).symm.toContinuousLinearMap‖ *
              (‖blockB P (Φ.gen x)‖ * (‖M x‖ * ‖u‖)) := by
            gcongr
            exact (M x).le_opNorm _
          _ = (‖(eA x).symm.toContinuousLinearMap‖ * ‖blockB P (Φ.gen x)‖ * ‖M x‖) *
              ‖u‖ := by ring
          _ ≤ (‖(eA x).symm.toContinuousLinearMap‖ * ‖blockB P (Φ.gen x)‖ * α) *
              ‖u‖ := by gcongr
          _ ≤ q * ‖u‖ := by
            gcongr
            exact hd.hB x
      have hu0 : ‖u‖ = 0 := by nlinarith [norm_nonneg u, hd.hq_lt_one]
      exact norm_eq_zero.mp hu0
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hL_eq : ∀ x : K, graphTransform P hP (Φ.gen x) (L.1 x) = L.1 (Φ.base x) := by
    intro x
    have h := congr_arg (fun f : B => f.1 (Φ.base x)) hL_fix
    simpa [F, bundleGraphMap] using h
  refine ⟨L.1, ⟨hL_norm, fun x => ?_⟩, fun L' ⟨hL'_norm, hL'_inv⟩ => ?_⟩
  · rw [map_graphSubmodule_eq_graphTransform hP (L.1 x) (hbij L.1 hL_norm x), hL_eq x]
  · let L'B : B := ⟨L', mem_closedBall_zero_iff.mpr hL'_norm⟩
    have hL'_fix : F L'B = L'B := by
      apply Subtype.ext
      ext y u
      set x := Φ.base.symm y
      have hxy : Φ.base x = y := Φ.base.apply_symm_apply y
      have hsub : graphSubmodule P (graphTransform P hP (Φ.gen x) (L' x)) =
          graphSubmodule P (L' y) := by
        rw [← map_graphSubmodule_eq_graphTransform hP (L' x) (hbij L' hL'_norm x),
          hL'_inv x, hxy]
      have hu : (u : E) + (graphTransform P hP (Φ.gen x) (L' x) u : E) ∈
          graphSubmodule P (L' y) := by
        rw [← hsub]
        exact mem_graphSubmodule_iff.mpr ⟨u, rfl⟩
      rcases mem_graphSubmodule_iff.mp hu with ⟨u', hu'⟩
      have hPu : ∀ w : P.range, P w.1 = w.1 := fun ⟨_, z, rfl⟩ => DFunLike.congr_fun hP z
      have hPker : ∀ w : P.ker, P w.1 = 0 := fun w => w.2
      have hu'_eq : (u' : E) = (u : E) := by
        have hPeq := congr_arg P hu'
        simp only [map_add, hPu, hPker, add_zero] at hPeq
        exact hPeq
      have hu'_sub : u' = u := Subtype.ext hu'_eq
      subst hu'_sub
      exact (add_left_cancel hu').symm
    have hdist : dist L'B L = 0 := by
      have h1 : dist L'B L ≤ q * dist L'B L := by
        have h2 := hF.2.dist_le_mul L'B L
        rw [hL'_fix, hL_fix] at h2
        exact h2
      nlinarith [dist_nonneg (x := L'B) (y := L), hd.hq_lt_one]
    exact congr_arg Subtype.val (dist_eq_zero.mp hdist)

/-- Pointwise bundle cograph operator
`(eA x)⁻¹ ∘ (S (σ x) ∘ (C x ∘ S x + D x) - B x)` associated with a continuous section `S`. -/
noncomputable def bundleCographOp (Φ : LinearCocycle K E) (P : E →L[ℝ] E)
    (hP : IsIdempotentElem P) (eA : K → (P.range ≃L[ℝ] P.range))
    (S : K →ᵇ (P.ker →L[ℝ] P.range)) (x : K) : P.ker →L[ℝ] P.range :=
  (eA x).symm.toContinuousLinearMap.comp
    ((S (Φ.base x)).comp
        ((blockC P hP (Φ.gen x)).comp (S x) + blockD P hP (Φ.gen x)) -
      blockB P (Φ.gen x))

/-- Continuity of the pointwise bundle cograph operator on `K`. -/
lemma continuous_bundleCographOp {Φ : LinearCocycle K E} {P : E →L[ℝ] E}
    {hP : IsIdempotentElem P} {eA : K → (P.range ≃L[ℝ] P.range)} {α β q domRate : ℝ}
    (hd : IsConeDominated Φ P hP eA α β q domRate)
    (S : K →ᵇ (P.ker →L[ℝ] P.range)) :
    Continuous (bundleCographOp Φ P hP eA S) := by
  rcases Φ.continuous_blocks hP with ⟨_, hB, hC, hD⟩
  exact continuous_clm_comp hd.continuous_eA_symm
    ((continuous_clm_comp (S.continuous.comp Φ.base.continuous)
      ((continuous_clm_comp hC S.continuous).add hD)).sub hB)

/-- The bundle cograph transform acting on continuous sections over a compact space `K`. -/
noncomputable def bundleCographMap [CompactSpace K]
    {Φ : LinearCocycle K E} {P : E →L[ℝ] E} {hP : IsIdempotentElem P}
    {eA : K → (P.range ≃L[ℝ] P.range)} {α β q domRate : ℝ}
    (hd : IsConeDominated Φ P hP eA α β q domRate)
    (S : K →ᵇ (P.ker →L[ℝ] P.range)) :
    K →ᵇ (P.ker →L[ℝ] P.range) :=
  BoundedContinuousFunction.mkOfCompact
    ⟨bundleCographOp Φ P hP eA S, continuous_bundleCographOp hd S⟩

/-- The bundle cograph transform maps the closed `β`-ball into itself and is a `q`-contraction. -/
lemma bundleCographMap_self_and_contract [CompactSpace K]
    {Φ : LinearCocycle K E} {P : E →L[ℝ] E} {hP : IsIdempotentElem P}
    {eA : K → (P.range ≃L[ℝ] P.range)} {α β q domRate : ℝ}
    (hd : IsConeDominated Φ P hP eA α β q domRate) :
    (∀ S : K →ᵇ (P.ker →L[ℝ] P.range), ‖S‖ ≤ β → ‖bundleCographMap hd S‖ ≤ β) ∧
    (∀ S₁ S₂ : K →ᵇ (P.ker →L[ℝ] P.range), ‖S₁‖ ≤ β → ‖S₂‖ ≤ β →
      ‖bundleCographMap hd S₁ - bundleCographMap hd S₂‖ ≤ q * ‖S₁ - S₂‖) := by
  have hβ : 0 ≤ β := hd.hβ
  refine ⟨?_, ?_⟩
  · intro S hS
    refine (BoundedContinuousFunction.norm_le hd.hβ).2 fun x => ?_
    change ‖bundleCographOp Φ P hP eA S x‖ ≤ β
    unfold bundleCographOp
    set Ainv := (eA x).symm.toContinuousLinearMap
    set C := blockC P hP (Φ.gen x)
    set D := blockD P hP (Φ.gen x)
    set B := blockB P (Φ.gen x)
    have hSx : ‖S x‖ ≤ β := (BoundedContinuousFunction.norm_coe_le_norm S x).trans hS
    have hSσ : ‖S (Φ.base x)‖ ≤ β :=
      (BoundedContinuousFunction.norm_coe_le_norm S (Φ.base x)).trans hS
    have hCD : ‖C.comp (S x) + D‖ ≤ ‖C‖ * β + ‖D‖ := by
      calc ‖C.comp (S x) + D‖
          ≤ ‖C.comp (S x)‖ + ‖D‖ := norm_add_le _ _
        _ ≤ ‖C‖ * ‖S x‖ + ‖D‖ := by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖C‖ * β + ‖D‖ := by gcongr
    have hinner : ‖(S (Φ.base x)).comp (C.comp (S x) + D) - B‖ ≤
        ‖C‖ * β ^ 2 + ‖D‖ * β + ‖B‖ := by
      calc ‖(S (Φ.base x)).comp (C.comp (S x) + D) - B‖
          ≤ ‖(S (Φ.base x)).comp (C.comp (S x) + D)‖ + ‖B‖ := norm_sub_le _ _
        _ ≤ ‖S (Φ.base x)‖ * ‖C.comp (S x) + D‖ + ‖B‖ := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ β * (‖C‖ * β + ‖D‖) + ‖B‖ := by gcongr
        _ = ‖C‖ * β ^ 2 + ‖D‖ * β + ‖B‖ := by ring
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans <| by gcongr).trans (hd.hK_self x)
  · intro S₁ S₂ hS₁ hS₂
    refine (BoundedContinuousFunction.norm_le
      (mul_nonneg hd.hq_nonneg (norm_nonneg _))).2 fun x => ?_
    change ‖bundleCographOp Φ P hP eA S₁ x - bundleCographOp Φ P hP eA S₂ x‖ ≤ q * ‖S₁ - S₂‖
    set Ainv := (eA x).symm.toContinuousLinearMap
    set C := blockC P hP (Φ.gen x)
    set D := blockD P hP (Φ.gen x)
    have hdiff : bundleCographOp Φ P hP eA S₁ x - bundleCographOp Φ P hP eA S₂ x =
        Ainv.comp ((S₁ (Φ.base x) - S₂ (Φ.base x)).comp (C.comp (S₁ x) + D) +
          (S₂ (Φ.base x)).comp (C.comp (S₁ x - S₂ x))) := by
      apply ContinuousLinearMap.ext; intro v
      simp only [bundleCographOp, sub_apply, ContinuousLinearMap.comp_apply,
        add_apply, map_sub, map_add]; abel
    have hS₁x : ‖S₁ x‖ ≤ β := (BoundedContinuousFunction.norm_coe_le_norm S₁ x).trans hS₁
    have hS₂σ : ‖S₂ (Φ.base x)‖ ≤ β :=
      (BoundedContinuousFunction.norm_coe_le_norm S₂ (Φ.base x)).trans hS₂
    have hdx : ‖S₁ x - S₂ x‖ ≤ ‖S₁ - S₂‖ :=
      BoundedContinuousFunction.norm_coe_le_norm (S₁ - S₂) x
    have hdσ : ‖S₁ (Φ.base x) - S₂ (Φ.base x)‖ ≤ ‖S₁ - S₂‖ :=
      BoundedContinuousFunction.norm_coe_le_norm (S₁ - S₂) (Φ.base x)
    have hCD : ‖C.comp (S₁ x) + D‖ ≤ ‖C‖ * β + ‖D‖ := by
      calc ‖C.comp (S₁ x) + D‖
          ≤ ‖C.comp (S₁ x)‖ + ‖D‖ := norm_add_le _ _
        _ ≤ ‖C‖ * ‖S₁ x‖ + ‖D‖ := by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖C‖ * β + ‖D‖ := by gcongr
    have hterm1 : ‖(S₁ (Φ.base x) - S₂ (Φ.base x)).comp (C.comp (S₁ x) + D)‖ ≤
        ‖S₁ - S₂‖ * (‖C‖ * β + ‖D‖) := by
      calc ‖(S₁ (Φ.base x) - S₂ (Φ.base x)).comp (C.comp (S₁ x) + D)‖
          ≤ ‖S₁ (Φ.base x) - S₂ (Φ.base x)‖ * ‖C.comp (S₁ x) + D‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖S₁ - S₂‖ * (‖C‖ * β + ‖D‖) := by gcongr
    have hterm2 : ‖(S₂ (Φ.base x)).comp (C.comp (S₁ x - S₂ x))‖ ≤
        β * (‖C‖ * ‖S₁ - S₂‖) := by
      calc ‖(S₂ (Φ.base x)).comp (C.comp (S₁ x - S₂ x))‖
          ≤ ‖S₂ (Φ.base x)‖ * ‖C.comp (S₁ x - S₂ x)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ β * (‖C‖ * ‖S₁ x - S₂ x‖) := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ β * (‖C‖ * ‖S₁ - S₂‖) := by gcongr
    rw [hdiff]
    calc ‖Ainv.comp ((S₁ (Φ.base x) - S₂ (Φ.base x)).comp (C.comp (S₁ x) + D) +
            (S₂ (Φ.base x)).comp (C.comp (S₁ x - S₂ x)))‖
        ≤ ‖Ainv‖ * ‖(S₁ (Φ.base x) - S₂ (Φ.base x)).comp (C.comp (S₁ x) + D) +
            (S₂ (Φ.base x)).comp (C.comp (S₁ x - S₂ x))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Ainv‖ * (‖(S₁ (Φ.base x) - S₂ (Φ.base x)).comp (C.comp (S₁ x) + D)‖ +
            ‖(S₂ (Φ.base x)).comp (C.comp (S₁ x - S₂ x))‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖Ainv‖ * (‖S₁ - S₂‖ * (‖C‖ * β + ‖D‖) + β * (‖C‖ * ‖S₁ - S₂‖)) := by gcongr
      _ = (‖Ainv‖ * (2 * ‖C‖ * β + ‖D‖)) * ‖S₁ - S₂‖ := by ring
      _ ≤ q * ‖S₁ - S₂‖ := by gcongr; exact hd.hK_lip x

/-- Existence and uniqueness of a continuous cocycle-invariant cograph section
`S : K →ᵇ (P.ker →L[ℝ] P.range)` with `‖S‖ ≤ β`. -/
theorem existsUnique_invariant_cographSection [CompactSpace K]
    {Φ : LinearCocycle K E} {P : E →L[ℝ] E} {hP : IsIdempotentElem P}
    [Module.Finite ℝ P.range] {eA : K → (P.range ≃L[ℝ] P.range)} {α β q domRate : ℝ}
    (hd : IsConeDominated Φ P hP eA α β q domRate) :
    ∃! S : K →ᵇ (P.ker →L[ℝ] P.range),
      ‖S‖ ≤ β ∧ bundleCographMap hd S = S := by
  obtain ⟨hself, hcontract⟩ := bundleCographMap_self_and_contract hd
  let B := Metric.closedBall (0 : K →ᵇ (P.ker →L[ℝ] P.range)) β
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty B := ⟨⟨0, mem_closedBall_zero_iff.mpr (by simpa using hd.hβ)⟩⟩
  let f : B → B := fun S =>
    ⟨bundleCographMap hd S.1,
      mem_closedBall_zero_iff.mpr (hself S.1 (mem_closedBall_zero_iff.mp S.2))⟩
  let qNN : NNReal := ⟨q, hd.hq_nonneg⟩
  have hf : ContractingWith qNN f := by
    refine ⟨by exact_mod_cast hd.hq_lt_one, LipschitzWith.of_dist_le_mul fun S₁ S₂ => ?_⟩
    change dist (bundleCographMap hd S₁.1) (bundleCographMap hd S₂.1) ≤ q * dist S₁.1 S₂.1
    rw [dist_eq_norm, dist_eq_norm]
    exact hcontract S₁.1 S₂.1 (mem_closedBall_zero_iff.mp S₁.2) (mem_closedBall_zero_iff.mp S₂.2)
  refine ⟨(hf.fixedPoint f).1,
    ⟨mem_closedBall_zero_iff.mp (hf.fixedPoint f).2,
      congrArg Subtype.val hf.fixedPoint_isFixedPt⟩,
    ?_⟩
  rintro S ⟨hS_norm, hS_fix⟩
  have hS_mem : S ∈ B := mem_closedBall_zero_iff.mpr hS_norm
  have hfix : Function.IsFixedPt f ⟨S, hS_mem⟩ := Subtype.ext hS_fix
  exact congrArg Subtype.val (hf.fixedPoint_unique hfix)

/-- A fixed point of `bundleCographMap` generates a cocycle-invariant cograph subbundle
`Φ.gen x (E₂ x) ≤ E₂ (σ x)`. -/
lemma cographSubmodule_invariant [CompactSpace K]
    {Φ : LinearCocycle K E} {P : E →L[ℝ] E} {hP : IsIdempotentElem P}
    {eA : K → (P.range ≃L[ℝ] P.range)} {α β q domRate : ℝ}
    (hd : IsConeDominated Φ P hP eA α β q domRate)
    {S : K →ᵇ (P.ker →L[ℝ] P.range)}
    (hfix : bundleCographMap hd S = S) (x : K) :
    Submodule.map (Φ.gen x).toLinearMap (cographSubmodule P (S x)) ≤
      cographSubmodule P (S (Φ.base x)) := by
  have hfix_x : bundleCographOp Φ P hP eA S x = S x := by
    simpa [bundleCographMap] using congr_arg (fun f => f x) hfix
  rintro _ ⟨_, hv, rfl⟩
  rcases mem_cographSubmodule_iff.mp hv with ⟨u₀, rfl⟩
  let u' : P.ker :=
    blockC P hP (Φ.gen x) (S x u₀) + blockD P hP (Φ.gen x) u₀
  have hblock :
      blockA P (Φ.gen x) (S x u₀) + blockB P (Φ.gen x) u₀ = S (Φ.base x) u' := by
    have h2 := congr_arg (eA x) (congr_arg (fun f => f u₀) hfix_x)
    simp only [bundleCographOp, ContinuousLinearMap.comp_apply, sub_apply,
      add_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h2
    rw [show eA x (S x u₀) = blockA P (Φ.gen x) (S x u₀) from
      congr_arg (fun f => f (S x u₀)) (hd.hA x)] at h2
    exact (sub_eq_iff_eq_add.mp h2).symm
  refine mem_cographSubmodule_iff.mpr ⟨u', ?_⟩
  rw [← hblock, Submodule.coe_add, blockA_apply, blockB_apply, map_add]
  dsimp only [u']
  rw [Submodule.coe_add, blockC_apply, blockD_apply]
  abel

/-- Helper bound `‖(S x).comp (L x)‖ < 1` for sections in the `α`- and `β`-balls. -/
lemma norm_cograph_comp_graph_lt_one
    {Φ : LinearCocycle K E} {P : E →L[ℝ] E} {hP : IsIdempotentElem P}
    {eA : K → (P.range ≃L[ℝ] P.range)} {α β q domRate : ℝ}
    (hd : IsConeDominated Φ P hP eA α β q domRate)
    {L : K →ᵇ (P.range →L[ℝ] P.ker)} (hL : ‖L‖ ≤ α)
    {S : K →ᵇ (P.ker →L[ℝ] P.range)} (hS : ‖S‖ ≤ β) (x : K) :
    ‖(S x).comp (L x)‖ < 1 := by
  have hSx : ‖S x‖ ≤ β := (BoundedContinuousFunction.norm_coe_le_norm S x).trans hS
  have hLx : ‖L x‖ ≤ α := (BoundedContinuousFunction.norm_coe_le_norm L x).trans hL
  calc ‖(S x).comp (L x)‖
      ≤ ‖S x‖ * ‖L x‖ := ContinuousLinearMap.opNorm_comp_le (S x) (L x)
    _ ≤ β * α := mul_le_mul hSx hLx (norm_nonneg _) hd.hβ
    _ = α * β := mul_comm β α
    _ < 1 := hd.hαβ

/-- Explicit splitting projection onto `graphSubmodule P (L x)` along `cographSubmodule P (S x)`
constructed via the Neumann inverse of `id - S x ∘ L x`. -/
noncomputable def splittingProj
    {Φ : LinearCocycle K E} {P : E →L[ℝ] E} {hP : IsIdempotentElem P}
    [Module.Finite ℝ P.range] {eA : K → (P.range ≃L[ℝ] P.range)} {α β q domRate : ℝ}
    (hd : IsConeDominated Φ P hP eA α β q domRate)
    (L : K →ᵇ (P.range →L[ℝ] P.ker)) (hL : ‖L‖ ≤ α)
    (S : K →ᵇ (P.ker →L[ℝ] P.range)) (hS : ‖S‖ ≤ β) (x : K) : E →L[ℝ] E :=
  have : CompleteSpace P.range := FiniteDimensional.completeSpace ℝ P.range
  let u := Units.oneSub ((S x).comp (L x)) (norm_cograph_comp_graph_lt_one hd hL hS x)
  let invSL : P.range →L[ℝ] P.range := ↑u⁻¹
  let lift : P.range →L[ℝ] E := P.range.subtypeL + P.ker.subtypeL.comp (L x)
  let projP : E →L[ℝ] P.range := P.codRestrict P.range (fun v => ⟨v, rfl⟩)
  let projQ : E →L[ℝ] P.ker :=
    (ContinuousLinearMap.id ℝ E - P).codRestrict P.ker (fun v => by
      change P (v - P v) = 0
      rw [map_sub, ← mul_apply_eq_comp, hP.eq, sub_self])
  lift.comp (invSL.comp (projP - (S x).comp projQ))

/-- Properties of the explicit splitting projection: idempotence, exact range `graphSubmodule`,
exact kernel `cographSubmodule`, and continuity in the operator norm on `K`. -/
lemma splittingProj_props
    {Φ : LinearCocycle K E} {P : E →L[ℝ] E} {hP : IsIdempotentElem P}
    [Module.Finite ℝ P.range] {eA : K → (P.range ≃L[ℝ] P.range)} {α β q domRate : ℝ}
    (hd : IsConeDominated Φ P hP eA α β q domRate)
    (L : K →ᵇ (P.range →L[ℝ] P.ker)) (hL : ‖L‖ ≤ α)
    (S : K →ᵇ (P.ker →L[ℝ] P.range)) (hS : ‖S‖ ≤ β) :
    (∀ x, IsIdempotentElem (splittingProj hd L hL S hS x)) ∧
    (∀ x, (splittingProj hd L hL S hS x).range = graphSubmodule P (L x)) ∧
    (∀ x, (splittingProj hd L hL S hS x).ker = cographSubmodule P (S x)) ∧
    Continuous (splittingProj hd L hL S hS) := by
  have : CompleteSpace P.range := FiniteDimensional.completeSpace ℝ P.range
  let projP : E →L[ℝ] P.range := P.codRestrict P.range (fun v => ⟨v, rfl⟩)
  let projQ : E →L[ℝ] P.ker :=
    (ContinuousLinearMap.id ℝ E - P).codRestrict P.ker (fun v => by
      change P (v - P v) = 0
      rw [map_sub, ← mul_apply_eq_comp, hP.eq, sub_self])
  have hprojP_range : ∀ u : P.range, projP u = u := by
    intro u
    ext
    rcases u.2 with ⟨w, hw⟩
    change P w = (u : E) at hw
    change P (u : E) = (u : E)
    rw [← hw, ← mul_apply_eq_comp, hP.eq]
  have hprojQ_range : ∀ u : P.range, projQ u = 0 := by
    intro u
    ext
    rcases u.2 with ⟨w, hw⟩
    change P w = (u : E) at hw
    change (u : E) - P (u : E) = 0
    rw [← hw, ← mul_apply_eq_comp, hP.eq, sub_self]
  have hprojP_ker : ∀ u : P.ker, projP u = 0 := by
    intro u
    ext
    change P (u : E) = 0
    exact u.2
  have hprojQ_ker : ∀ u : P.ker, projQ u = u := by
    intro u
    ext
    have hu : P (u : E) = 0 := u.2
    change (u : E) - P (u : E) = (u : E)
    rw [hu, sub_zero]
  let A : K → (P.range →L[ℝ] P.range) := fun x => (S x).comp (L x)
  let u : ∀ x, (P.range →L[ℝ] P.range)ˣ :=
    fun x => Units.oneSub (A x) (norm_cograph_comp_graph_lt_one hd hL hS x)
  let invSL : K → (P.range →L[ℝ] P.range) := fun x => ↑(u x)⁻¹
  let lift : K → (P.range →L[ℝ] E) :=
    fun x => P.range.subtypeL + P.ker.subtypeL.comp (L x)
  let B : K → (E →L[ℝ] P.range) := fun x => projP - (S x).comp projQ
  have hsplit : ∀ x, splittingProj hd L hL S hS x =
      (lift x).comp ((invSL x).comp (B x)) := fun _ => rfl
  have hBlift : ∀ x, (B x).comp (lift x) = ↑(u x) := by
    intro x
    ext v
    change (projP ((v : E) + (L x v : E)) - S x (projQ ((v : E) + (L x v : E))) : E) =
      (((1 - A x) v : P.range) : E)
    have h1 : projP ((v : E) + (L x v : E)) = v := by
      rw [map_add, hprojP_range, hprojP_ker, add_zero]
    have h2 : projQ ((v : E) + (L x v : E)) = L x v := by
      rw [map_add, hprojQ_range, hprojQ_ker, zero_add]
    rw [h1, h2]
    rfl
  have hinvBlift : ∀ x, (invSL x).comp ((B x).comp (lift x)) =
      ContinuousLinearMap.id ℝ P.range := by
    intro x
    rw [hBlift x]
    exact (u x).inv_mul
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    change (splittingProj hd L hL S hS x).comp (splittingProj hd L hL S hS x) =
      splittingProj hd L hL S hS x
    rw [hsplit x]
    calc ((lift x).comp ((invSL x).comp (B x))).comp ((lift x).comp ((invSL x).comp (B x)))
        = (lift x).comp
            (((invSL x).comp ((B x).comp (lift x))).comp ((invSL x).comp (B x))) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = (lift x).comp ((invSL x).comp (B x)) := by
            rw [hinvBlift x, ContinuousLinearMap.id_comp]
  · intro x
    ext v
    rw [LinearMap.mem_range, ContinuousLinearMap.coe_coe, mem_graphSubmodule_iff, hsplit x]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨(invSL x) (B x w), rfl⟩
    · rintro ⟨w, rfl⟩
      refine ⟨lift x w, ?_⟩
      change lift x ((invSL x).comp ((B x).comp (lift x)) w) = lift x w
      rw [hinvBlift x, ContinuousLinearMap.id_apply]
  · intro x
    ext v
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mem_cographSubmodule_iff, hsplit x]
    have hlift_inj : Function.Injective (lift x) := by
      intro w₁ w₂ h
      have := congrArg projP h
      change projP ((w₁ : E) + (L x w₁ : E)) = projP ((w₂ : E) + (L x w₂ : E)) at this
      simpa [map_add, hprojP_range, hprojP_ker] using this
    have hinv_inj : Function.Injective (invSL x) := by
      intro w₁ w₂ h
      have := congrArg (↑(u x) : P.range →L[ℝ] P.range) h
      have hmul : (↑(u x) : P.range →L[ℝ] P.range).comp (invSL x) =
          ContinuousLinearMap.id ℝ P.range := (u x).mul_inv
      have h1 : (↑(u x) : P.range →L[ℝ] P.range) (invSL x w₁) = w₁ := by
        simpa [ContinuousLinearMap.comp_apply] using
          congrArg (fun T : P.range →L[ℝ] P.range => T w₁) hmul
      have h2 : (↑(u x) : P.range →L[ℝ] P.range) (invSL x w₂) = w₂ := by
        simpa [ContinuousLinearMap.comp_apply] using
          congrArg (fun T : P.range →L[ℝ] P.range => T w₂) hmul
      rwa [h1, h2] at this
    constructor
    · intro hv
      have hv0 : B x v = 0 := by
        apply hinv_inj
        apply hlift_inj
        simpa [ContinuousLinearMap.comp_apply] using hv
      have hPQ : projP v = S x (projQ v) := sub_eq_zero.mp hv0
      refine ⟨projQ v, ?_⟩
      rw [← hPQ]
      change P v + (v - P v) = v
      abel
    · rintro ⟨w, rfl⟩
      change lift x (invSL x (B x ((S x w : E) + (w : E)))) = 0
      have hBw : B x ((S x w : E) + (w : E)) = 0 := by
        change projP ((S x w : E) + (w : E)) - S x (projQ ((S x w : E) + (w : E))) = 0
        rw [map_add, map_add, hprojP_range, hprojP_ker, hprojQ_range, hprojQ_ker,
          add_zero, zero_add, sub_self]
      rw [hBw, map_zero, map_zero]
  · have hA_cont : Continuous A := continuous_clm_comp S.continuous L.continuous
    have hA_norm : ∀ x, ‖A x‖ ≤ α * β := by
      intro x
      calc ‖(S x).comp (L x)‖
          ≤ ‖S x‖ * ‖L x‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖S‖ * ‖L‖ := mul_le_mul (S.norm_coe_le_norm x) (L.norm_coe_le_norm x)
            (norm_nonneg _) (norm_nonneg _)
        _ ≤ β * α := mul_le_mul hS hL (norm_nonneg _) hd.hβ
        _ = α * β := mul_comm _ _
    have hpos : 0 < 1 - α * β := sub_pos.mpr hd.hαβ
    let M : ℝ := 1 / (1 - α * β)
    have hM_nonneg : 0 ≤ M := div_nonneg zero_le_one hpos.le
    have hinv_norm : ∀ x, ‖invSL x‖ ≤ M := by
      intro x
      have hmul : (1 - A x) * invSL x = 1 := (u x).mul_inv
      have heq : invSL x = 1 + A x * invSL x := by
        have := congrArg (fun T => T + A x * invSL x) hmul
        simpa [sub_mul, one_mul, sub_add_cancel] using this
      have h1 : ‖invSL x‖ ≤ 1 + (α * β) * ‖invSL x‖ := by
        calc ‖invSL x‖
            = ‖1 + A x * invSL x‖ := congrArg norm heq
          _ ≤ ‖(1 : P.range →L[ℝ] P.range)‖ + ‖A x * invSL x‖ := norm_add_le _ _
          _ ≤ 1 + ‖A x‖ * ‖invSL x‖ :=
              add_le_add ContinuousLinearMap.norm_id_le (ContinuousLinearMap.opNorm_comp_le _ _)
          _ ≤ 1 + (α * β) * ‖invSL x‖ :=
              add_le_add_right (mul_le_mul_of_nonneg_right (hA_norm x) (norm_nonneg _)) 1
      have h2 : ‖invSL x‖ * (1 - α * β) ≤ 1 := by linarith
      exact (le_div_iff₀ hpos).mpr h2
    have hinv_cont : Continuous invSL := by
      rw [continuous_iff_continuousAt]
      intro x₀
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      have h1 : Filter.Tendsto (fun x => M * ‖A x - A x₀‖ * M) (nhds x₀) (nhds 0) := by
        have hA0 : Filter.Tendsto (fun x => ‖A x - A x₀‖) (nhds x₀) (nhds 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hA_cont.continuousAt
        simpa using (tendsto_const_nhds.mul hA0).mul tendsto_const_nhds
      refine squeeze_zero (fun x => norm_nonneg _) (fun x => ?_) h1
      have hres : invSL x - invSL x₀ = invSL x * (A x - A x₀) * invSL x₀ := by
        have hsub : A x - A x₀ = (1 - A x₀) - (1 - A x) := by abel
        rw [hsub, mul_sub, sub_mul, mul_assoc]
        have hx : invSL x * (1 - A x) = 1 := (u x).inv_mul
        have hx₀ : (1 - A x₀) * invSL x₀ = 1 := (u x₀).mul_inv
        rw [hx₀, mul_one, hx, one_mul]
      rw [hres]
      calc ‖invSL x * (A x - A x₀) * invSL x₀‖
          ≤ ‖invSL x * (A x - A x₀)‖ * ‖invSL x₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖invSL x‖ * ‖A x - A x₀‖) * ‖invSL x₀‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ M * ‖A x - A x₀‖ * M :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hinv_norm x) (norm_nonneg _))
              (hinv_norm x₀) (norm_nonneg _) (mul_nonneg hM_nonneg (norm_nonneg _))
    have hlift_cont : Continuous lift :=
      continuous_const.add (continuous_clm_comp continuous_const L.continuous)
    have hB_cont : Continuous B :=
      continuous_const.sub (continuous_clm_comp S.continuous continuous_const)
    have hfun : splittingProj hd L hL S hS = fun x => (lift x).comp ((invSL x).comp (B x)) := by
      ext x v; rfl
    rw [hfun]
    exact continuous_clm_comp hlift_cont (continuous_clm_comp hinv_cont hB_cont)

/-- Cocycle invariance of the graph and cograph subbundles for all iterates `n : ℕ`. -/
lemma invariant_subbundles_iter
    {Φ : LinearCocycle K E} {P : E →L[ℝ] E}
    {L : K →ᵇ (P.range →L[ℝ] P.ker)} {S : K →ᵇ (P.ker →L[ℝ] P.range)}
    (hL_inv : ∀ x, Submodule.map (Φ.gen x).toLinearMap (graphSubmodule P (L x)) =
      graphSubmodule P (L (Φ.base x)))
    (hS_inv : ∀ x, Submodule.map (Φ.gen x).toLinearMap (cographSubmodule P (S x)) ≤
      cographSubmodule P (S (Φ.base x)))
    (n : ℕ) (x : K) :
    Submodule.map (Φ.op n x).toLinearMap (graphSubmodule P (L x)) =
      graphSubmodule P (L (Φ.base^[n] x)) ∧
    Submodule.map (Φ.op n x).toLinearMap (cographSubmodule P (S x)) ≤
      cographSubmodule P (S (Φ.base^[n] x)) := by
  induction n with
  | zero =>
    rw [LinearCocycle.op_zero, Function.iterate_zero_apply]
    exact ⟨Submodule.map_id _, (Submodule.map_id _).le⟩
  | succ n ih =>
    have hcomp : (Φ.op (n + 1) x).toLinearMap =
        (Φ.gen (Φ.base^[n] x)).toLinearMap.comp (Φ.op n x).toLinearMap := by
      rw [LinearCocycle.op_succ]
      rfl
    constructor
    · rw [hcomp, Submodule.map_comp, ih.1, Function.iterate_succ_apply', hL_inv]
    · rw [hcomp, Submodule.map_comp, Function.iterate_succ_apply']
      exact (Submodule.map_mono ih.2).trans (hS_inv _)

/-- One-step domination inequality in projected coordinates together with injectivity of `P ∘ gen`
on the graph subbundle. -/
lemma oneStep_domination
    {Φ : LinearCocycle K E} {P : E →L[ℝ] E} {hP : IsIdempotentElem P}
    {eA : K → (P.range ≃L[ℝ] P.range)} {α β q domRate : ℝ}
    (hd : IsConeDominated Φ P hP eA α β q domRate)
    {L : K →ᵇ (P.range →L[ℝ] P.ker)} (hL : ‖L‖ ≤ α)
    {S : K →ᵇ (P.ker →L[ℝ] P.range)} (hS : ‖S‖ ≤ β)
    (x : K) {v₁ v₂ : E}
    (hv₁ : v₁ ∈ graphSubmodule P (L x)) (hv₂ : v₂ ∈ cographSubmodule P (S x)) :
    (P (Φ.gen x v₁) = 0 → P v₁ = 0) ∧
    ‖(ContinuousLinearMap.id ℝ E - P) (Φ.gen x v₂)‖ * ‖P v₁‖ ≤
      domRate * ‖(ContinuousLinearMap.id ℝ E - P) v₂‖ * ‖P (Φ.gen x v₁)‖ := by
  rcases mem_graphSubmodule_iff.mp hv₁ with ⟨u₁, hu₁⟩
  rcases mem_cographSubmodule_iff.mp hv₂ with ⟨u₂, hu₂⟩
  have hPu₁ : P (u₁ : E) = (u₁ : E) := by
    rcases u₁.2 with ⟨w, hw⟩
    change P w = (u₁ : E) at hw
    rw [← hw, ← mul_apply_eq_comp, hP.eq]
  have hPLu₁ : P (L x u₁ : E) = 0 := (L x u₁).2
  have hPv₁ : P v₁ = (u₁ : E) := by
    rw [← hu₁, map_add, hPu₁, hPLu₁, add_zero]
  have hPSu₂ : P (S x u₂ : E) = (S x u₂ : E) := by
    rcases (S x u₂).2 with ⟨w, hw⟩
    change P w = (S x u₂ : E) at hw
    rw [← hw, ← mul_apply_eq_comp, hP.eq]
  have hPu₂ : P (u₂ : E) = 0 := u₂.2
  have hQv₂ : (ContinuousLinearMap.id ℝ E - P) v₂ = (u₂ : E) := by
    simp only [sub_apply, ContinuousLinearMap.id_apply]
    rw [← hu₂, map_add, hPSu₂, hPu₂, add_zero, add_sub_cancel_left]
  set y₁ : P.range := ⟨P (Φ.gen x v₁), ⟨Φ.gen x v₁, rfl⟩⟩
  have hblock1 : y₁ = eA x u₁ + blockB P (Φ.gen x) (L x u₁) := by
    apply Subtype.ext
    have hA_eq : (eA x u₁ : E) = (blockA P (Φ.gen x) u₁ : E) :=
      congr_arg Subtype.val (DFunLike.congr_fun (hd.hA x) u₁)
    rw [Submodule.coe_add, hA_eq, blockA_apply, blockB_apply, ← map_add, ← map_add, hu₁]
  have hu₁_eq : u₁ = (eA x).symm y₁ - (eA x).symm (blockB P (Φ.gen x) (L x u₁)) := by
    have h := congrArg (eA x).symm hblock1
    simp only [map_add, ContinuousLinearEquiv.symm_apply_apply] at h
    exact eq_sub_of_add_eq h.symm
  have hLx : ‖L x‖ ≤ α := (L.norm_coe_le_norm x).trans hL
  have hSx : ‖S x‖ ≤ β := (S.norm_coe_le_norm x).trans hS
  set a : ℝ := ‖(eA x).symm.toContinuousLinearMap‖
  set c : ℝ := 1 - a * ‖blockB P (Φ.gen x)‖ * α
  have hc : 0 < c := by
    have hB := hd.hB x
    linarith [hd.hq_lt_one]
  have hnorm_u₁ : ‖u₁‖ ≤ a * ‖P (Φ.gen x v₁)‖ +
      (a * ‖blockB P (Φ.gen x)‖ * α) * ‖u₁‖ := by
    calc ‖u₁‖
        = ‖(eA x).symm y₁ - (eA x).symm (blockB P (Φ.gen x) (L x u₁))‖ :=
          congrArg norm hu₁_eq
      _ ≤ ‖(eA x).symm y₁‖ + ‖(eA x).symm (blockB P (Φ.gen x) (L x u₁))‖ :=
          norm_sub_le _ _
      _ ≤ a * ‖y₁‖ + a * ‖blockB P (Φ.gen x) (L x u₁)‖ := by
          gcongr
          · exact (eA x).symm.toContinuousLinearMap.le_opNorm y₁
          · exact (eA x).symm.toContinuousLinearMap.le_opNorm _
      _ ≤ a * ‖P (Φ.gen x v₁)‖ + a * (‖blockB P (Φ.gen x)‖ * (α * ‖u₁‖)) := by
          have hy₁ : ‖y₁‖ = ‖P (Φ.gen x v₁)‖ := rfl
          rw [hy₁]
          gcongr
          calc ‖blockB P (Φ.gen x) (L x u₁)‖
              ≤ ‖blockB P (Φ.gen x)‖ * ‖L x u₁‖ := (blockB P (Φ.gen x)).le_opNorm _
            _ ≤ ‖blockB P (Φ.gen x)‖ * (‖L x‖ * ‖u₁‖) := by
                gcongr
                exact (L x).le_opNorm u₁
            _ ≤ ‖blockB P (Φ.gen x)‖ * (α * ‖u₁‖) := by gcongr
      _ = a * ‖P (Φ.gen x v₁)‖ + (a * ‖blockB P (Φ.gen x)‖ * α) * ‖u₁‖ := by ring
  have h1 : c * ‖P v₁‖ ≤ a * ‖P (Φ.gen x v₁)‖ := by
    have hu₁_norm : ‖P v₁‖ = ‖u₁‖ := by rw [hPv₁]; rfl
    rw [hu₁_norm]
    dsimp [c]
    rw [sub_mul, one_mul]
    exact sub_le_iff_le_add.mpr hnorm_u₁
  have hQ_v₂_img : (ContinuousLinearMap.id ℝ E - P) (Φ.gen x v₂) =
      (blockC P hP (Φ.gen x) (S x u₂) : E) + (blockD P hP (Φ.gen x) u₂ : E) := by
    rw [blockC_apply, blockD_apply, ← hu₂, map_add, sub_apply,
      ContinuousLinearMap.id_apply, map_add]
    abel
  set b : ℝ := ‖blockC P hP (Φ.gen x)‖ * β + ‖blockD P hP (Φ.gen x)‖
  have hb : 0 ≤ b := add_nonneg (mul_nonneg (norm_nonneg _) hd.hβ) (norm_nonneg _)
  have h2 : ‖(ContinuousLinearMap.id ℝ E - P) (Φ.gen x v₂)‖ ≤
      b * ‖(ContinuousLinearMap.id ℝ E - P) v₂‖ := by
    rw [hQ_v₂_img, hQv₂]
    calc ‖(blockC P hP (Φ.gen x) (S x u₂) : E) + (blockD P hP (Φ.gen x) u₂ : E)‖
        ≤ ‖(blockC P hP (Φ.gen x) (S x u₂) : E)‖ +
            ‖(blockD P hP (Φ.gen x) u₂ : E)‖ := norm_add_le _ _
      _ = ‖blockC P hP (Φ.gen x) (S x u₂)‖ + ‖blockD P hP (Φ.gen x) u₂‖ := rfl
      _ ≤ ‖blockC P hP (Φ.gen x)‖ * ‖S x u₂‖ + ‖blockD P hP (Φ.gen x)‖ * ‖u₂‖ := by
          gcongr
          · exact (blockC P hP (Φ.gen x)).le_opNorm _
          · exact (blockD P hP (Φ.gen x)).le_opNorm _
      _ ≤ ‖blockC P hP (Φ.gen x)‖ * (‖S x‖ * ‖u₂‖) +
            ‖blockD P hP (Φ.gen x)‖ * ‖u₂‖ := by
          gcongr
          exact (S x).le_opNorm u₂
      _ ≤ ‖blockC P hP (Φ.gen x)‖ * (β * ‖u₂‖) +
            ‖blockD P hP (Φ.gen x)‖ * ‖u₂‖ := by gcongr
      _ = b * ‖(u₂ : E)‖ := by dsimp [b]; ring
  constructor
  · intro h0
    rw [h0, norm_zero, mul_zero] at h1
    have hle : ‖P v₁‖ ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  · refine le_of_mul_le_mul_left ?_ hc
    have hdom : a * b ≤ domRate * c := hd.hdom x
    calc c * (‖(ContinuousLinearMap.id ℝ E - P) (Φ.gen x v₂)‖ * ‖P v₁‖)
        = ‖(ContinuousLinearMap.id ℝ E - P) (Φ.gen x v₂)‖ * (c * ‖P v₁‖) := by ring
      _ ≤ (b * ‖(ContinuousLinearMap.id ℝ E - P) v₂‖) * (a * ‖P (Φ.gen x v₁)‖) := by
          gcongr
      _ = (a * b) * ‖(ContinuousLinearMap.id ℝ E - P) v₂‖ * ‖P (Φ.gen x v₁)‖ := by ring
      _ ≤ (domRate * c) * ‖(ContinuousLinearMap.id ℝ E - P) v₂‖ * ‖P (Φ.gen x v₁)‖ := by
          gcongr
      _ = c * (domRate * ‖(ContinuousLinearMap.id ℝ E - P) v₂‖ * ‖P (Φ.gen x v₁)‖) := by
          ring

/-- Multi-step domination inequality in projected coordinates for all `n : ℕ`. -/
lemma iter_domination_proj
    {Φ : LinearCocycle K E} {P : E →L[ℝ] E} {hP : IsIdempotentElem P}
    {eA : K → (P.range ≃L[ℝ] P.range)} {α β q domRate : ℝ}
    (hd : IsConeDominated Φ P hP eA α β q domRate)
    {L : K →ᵇ (P.range →L[ℝ] P.ker)} (hL : ‖L‖ ≤ α)
    {S : K →ᵇ (P.ker →L[ℝ] P.range)} (hS : ‖S‖ ≤ β)
    (hL_inv : ∀ x, Submodule.map (Φ.gen x).toLinearMap (graphSubmodule P (L x)) =
      graphSubmodule P (L (Φ.base x)))
    (hS_inv : ∀ x, Submodule.map (Φ.gen x).toLinearMap (cographSubmodule P (S x)) ≤
      cographSubmodule P (S (Φ.base x)))
    (n : ℕ) (x : K) {v₁ v₂ : E}
    (hv₁ : v₁ ∈ graphSubmodule P (L x)) (hv₂ : v₂ ∈ cographSubmodule P (S x)) :
    (P (Φ.op n x v₁) = 0 → P v₁ = 0) ∧
    ‖(ContinuousLinearMap.id ℝ E - P) (Φ.op n x v₂)‖ * ‖P v₁‖ ≤
      domRate ^ n * ‖(ContinuousLinearMap.id ℝ E - P) v₂‖ * ‖P (Φ.op n x v₁)‖ := by
  induction n with
  | zero =>
    rw [LinearCocycle.op_zero]
    simp
  | succ n ih =>
    rcases ih with ⟨hinj_n, hdom_n⟩
    have hsub := invariant_subbundles_iter hL_inv hS_inv n x
    have hw₁ : Φ.op n x v₁ ∈ graphSubmodule P (L (Φ.base^[n] x)) := by
      rw [← hsub.1]
      exact ⟨v₁, hv₁, rfl⟩
    have hw₂ : Φ.op n x v₂ ∈ cographSubmodule P (S (Φ.base^[n] x)) :=
      hsub.2 ⟨v₂, hv₂, rfl⟩
    rcases oneStep_domination hd hL hS (Φ.base^[n] x) hw₁ hw₂ with ⟨hinj_step, hdom_step⟩
    rw [LinearCocycle.op_succ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    refine ⟨fun h0 => hinj_n (hinj_step h0), ?_⟩
    have hdom_nonneg : 0 ≤ domRate := hd.hdom_nonneg
    by_cases hzero : P (Φ.op n x v₁) = 0
    · have hv1_zero : P v₁ = 0 := hinj_n hzero
      rw [hv1_zero, norm_zero, mul_zero]
      positivity
    · have hpos : 0 < ‖P (Φ.op n x v₁)‖ := norm_pos_iff.mpr hzero
      refine le_of_mul_le_mul_right ?_ hpos
      calc
        ‖(ContinuousLinearMap.id ℝ E - P) (Φ.gen (Φ.base^[n] x) (Φ.op n x v₂))‖ *
            ‖P v₁‖ * ‖P (Φ.op n x v₁)‖
          = (‖(ContinuousLinearMap.id ℝ E - P) (Φ.gen (Φ.base^[n] x) (Φ.op n x v₂))‖ *
              ‖P (Φ.op n x v₁)‖) * ‖P v₁‖ := by ring
        _ ≤ (domRate * ‖(ContinuousLinearMap.id ℝ E - P) (Φ.op n x v₂)‖ *
              ‖P (Φ.gen (Φ.base^[n] x) (Φ.op n x v₁))‖) * ‖P v₁‖ :=
            mul_le_mul_of_nonneg_right hdom_step (norm_nonneg _)
        _ = domRate * (‖(ContinuousLinearMap.id ℝ E - P) (Φ.op n x v₂)‖ * ‖P v₁‖) *
              ‖P (Φ.gen (Φ.base^[n] x) (Φ.op n x v₁))‖ := by ring
        _ ≤ domRate * (domRate ^ n * ‖(ContinuousLinearMap.id ℝ E - P) v₂‖ *
              ‖P (Φ.op n x v₁)‖) *
              ‖P (Φ.gen (Φ.base^[n] x) (Φ.op n x v₁))‖ := by
            gcongr
        _ = domRate ^ (n + 1) * ‖(ContinuousLinearMap.id ℝ E - P) v₂‖ *
              ‖P (Φ.gen (Φ.base^[n] x) (Φ.op n x v₁))‖ * ‖P (Φ.op n x v₁)‖ := by
            ring

/-- Uniform exponential domination of the rank-`k` subbundle `E₁` over the complementary
subbundle `E₂` with explicit uniform constant
`M = (1 + α) * (1 + β) * ‖P‖ * ‖id - P‖`. -/
theorem uniform_exponential_domination
    {Φ : LinearCocycle K E} {P : E →L[ℝ] E} {hP : IsIdempotentElem P}
    {eA : K → (P.range ≃L[ℝ] P.range)} {α β q domRate : ℝ}
    (hd : IsConeDominated Φ P hP eA α β q domRate)
    {L : K →ᵇ (P.range →L[ℝ] P.ker)} (hL : ‖L‖ ≤ α)
    {S : K →ᵇ (P.ker →L[ℝ] P.range)} (hS : ‖S‖ ≤ β)
    (hL_inv : ∀ x, Submodule.map (Φ.gen x).toLinearMap (graphSubmodule P (L x)) =
      graphSubmodule P (L (Φ.base x)))
    (hS_inv : ∀ x, Submodule.map (Φ.gen x).toLinearMap (cographSubmodule P (S x)) ≤
      cographSubmodule P (S (Φ.base x)))
    (n : ℕ) (x : K) {v₁ v₂ : E}
    (hv₁ : v₁ ∈ graphSubmodule P (L x)) (hv₂ : v₂ ∈ cographSubmodule P (S x)) :
    ‖Φ.op n x v₂‖ * ‖v₁‖ ≤
      ((1 + α) * (1 + β) * ‖P‖ * ‖ContinuousLinearMap.id ℝ E - P‖) *
        domRate ^ n * ‖Φ.op n x v₁‖ * ‖v₂‖ := by
  have h1α : 0 ≤ 1 + α := by linarith [hd.hα]
  have h1β : 0 ≤ 1 + β := by linarith [hd.hβ]
  have hdom_pow : 0 ≤ domRate ^ n := pow_nonneg hd.hdom_nonneg n
  have hdom := (iter_domination_proj hd hL hS hL_inv hS_inv n x hv₁ hv₂).2
  have hΦv₂ : Φ.op n x v₂ ∈ cographSubmodule P (S (Φ.base^[n] x)) :=
    (invariant_subbundles_iter hL_inv hS_inv n x).2 ⟨v₂, hv₂, rfl⟩
  have hv₁_bound : ‖v₁‖ ≤ (1 + α) * ‖P v₁‖ := by
    obtain ⟨u, hu⟩ := mem_graphSubmodule_iff.mp hv₁
    have hPu : P (u : E) = (u : E) := by
      rcases u.2 with ⟨w, hw⟩
      rw [← hw]
      change P (P w) = P w
      rw [← mul_apply_eq_comp, hP.eq]
    have hPv₁ : P v₁ = (u : E) := by
      rw [← hu]
      simp [hPu]
    have hLu : ‖(L x u : E)‖ ≤ α * ‖(u : E)‖ := by
      calc ‖(L x u : E)‖ = ‖L x u‖ := rfl
        _ ≤ ‖L x‖ * ‖u‖ := (L x).le_opNorm u
        _ ≤ α * ‖(u : E)‖ :=
          mul_le_mul_of_nonneg_right
            (le_trans (BoundedContinuousFunction.norm_coe_le_norm L x) hL) (norm_nonneg u)
    rw [hPv₁]
    calc ‖v₁‖ = ‖(u : E) + (L x u : E)‖ := by rw [← hu]
      _ ≤ ‖(u : E)‖ + ‖(L x u : E)‖ := norm_add_le _ _
      _ ≤ ‖(u : E)‖ + α * ‖(u : E)‖ := by linarith
      _ = (1 + α) * ‖(u : E)‖ := by ring
  have hv₂_bound :
      ‖Φ.op n x v₂‖ ≤ (1 + β) * ‖(ContinuousLinearMap.id ℝ E - P) (Φ.op n x v₂)‖ := by
    obtain ⟨u, hu⟩ := mem_cographSubmodule_iff.mp hΦv₂
    have hPSu : P (S (Φ.base^[n] x) u : E) = (S (Φ.base^[n] x) u : E) := by
      rcases (S (Φ.base^[n] x) u).2 with ⟨w, hw⟩
      rw [← hw]
      change P (P w) = P w
      rw [← mul_apply_eq_comp, hP.eq]
    have hQu : (ContinuousLinearMap.id ℝ E - P) (Φ.op n x v₂) = (u : E) := by
      rw [← hu]
      simp [hPSu]
    have hSu : ‖(S (Φ.base^[n] x) u : E)‖ ≤ β * ‖(u : E)‖ := by
      calc ‖(S (Φ.base^[n] x) u : E)‖ = ‖S (Φ.base^[n] x) u‖ := rfl
        _ ≤ ‖S (Φ.base^[n] x)‖ * ‖u‖ := (S (Φ.base^[n] x)).le_opNorm u
        _ ≤ β * ‖(u : E)‖ :=
          mul_le_mul_of_nonneg_right
            (le_trans (BoundedContinuousFunction.norm_coe_le_norm S (Φ.base^[n] x)) hS)
            (norm_nonneg u)
    rw [hQu]
    calc ‖Φ.op n x v₂‖ = ‖(S (Φ.base^[n] x) u : E) + (u : E)‖ := by rw [← hu]
      _ ≤ ‖(S (Φ.base^[n] x) u : E)‖ + ‖(u : E)‖ := norm_add_le _ _
      _ ≤ β * ‖(u : E)‖ + ‖(u : E)‖ := by linarith
      _ = (1 + β) * ‖(u : E)‖ := by ring
  have hPv₁_le : ‖P (Φ.op n x v₁)‖ ≤ ‖P‖ * ‖Φ.op n x v₁‖ :=
    P.le_opNorm (Φ.op n x v₁)
  have hQv₂_le :
      ‖(ContinuousLinearMap.id ℝ E - P) v₂‖ ≤ ‖ContinuousLinearMap.id ℝ E - P‖ * ‖v₂‖ :=
    (ContinuousLinearMap.id ℝ E - P).le_opNorm v₂
  calc
    ‖Φ.op n x v₂‖ * ‖v₁‖
        ≤ ((1 + β) * ‖(ContinuousLinearMap.id ℝ E - P) (Φ.op n x v₂)‖) *
            ((1 + α) * ‖P v₁‖) :=
          mul_le_mul hv₂_bound hv₁_bound (norm_nonneg _) (mul_nonneg h1β (norm_nonneg _))
    _ = (1 + α) * (1 + β) *
          (‖(ContinuousLinearMap.id ℝ E - P) (Φ.op n x v₂)‖ * ‖P v₁‖) := by ring
    _ ≤ (1 + α) * (1 + β) *
          (domRate ^ n * ‖(ContinuousLinearMap.id ℝ E - P) v₂‖ *
            ‖P (Φ.op n x v₁)‖) :=
          mul_le_mul_of_nonneg_left hdom (mul_nonneg h1α h1β)
    _ ≤ (1 + α) * (1 + β) *
          (domRate ^ n * (‖ContinuousLinearMap.id ℝ E - P‖ * ‖v₂‖) *
            (‖P‖ * ‖Φ.op n x v₁‖)) := by gcongr
    _ = ((1 + α) * (1 + β) * ‖P‖ * ‖ContinuousLinearMap.id ℝ E - P‖) *
          domRate ^ n * ‖Φ.op n x v₁‖ * ‖v₂‖ := by ring

/-- Asymptotic cone absorption: any vector `v ∉ E₂(x)` is eventually absorbed into every
strictly wider standard cone `standardCone P α'` (`α' > α`), so its discrete Lyapunov functional
vanishes for all sufficiently large times. -/
theorem asymptotic_cone_absorption
    {Φ : LinearCocycle K E} {P : E →L[ℝ] E} {hP : IsIdempotentElem P}
    [Module.Finite ℝ P.range] {eA : K → (P.range ≃L[ℝ] P.range)} {α β q domRate : ℝ}
    (hd : IsConeDominated Φ P hP eA α β q domRate)
    {L : K →ᵇ (P.range →L[ℝ] P.ker)} (hL : ‖L‖ ≤ α)
    {S : K →ᵇ (P.ker →L[ℝ] P.range)} (hS : ‖S‖ ≤ β)
    (hL_inv : ∀ x, Submodule.map (Φ.gen x).toLinearMap (graphSubmodule P (L x)) =
      graphSubmodule P (L (Φ.base x)))
    (hS_inv : ∀ x, Submodule.map (Φ.gen x).toLinearMap (cographSubmodule P (S x)) ≤
      cographSubmodule P (S (Φ.base x)))
    {α' : ℝ} (hα' : α < α') (x : K) {v : E} (hv : v ∉ cographSubmodule P (S x)) :
    ∃ N : ℕ, ∀ n ≥ N,
      Φ.op n x v ∈ standardCone P α' ∧
      coneLyapunov (standardCone P α') (Φ.op n x v) = 0 := by
  have hLx : ‖L x‖ ≤ α := le_trans (BoundedContinuousFunction.norm_coe_le_norm L x) hL
  have hSx : ‖S x‖ ≤ β := le_trans (BoundedContinuousFunction.norm_coe_le_norm S x) hS
  have hLK : ‖L x‖ * ‖S x‖ < 1 :=
    lt_of_le_of_lt (mul_le_mul hLx hSx (norm_nonneg _) hd.hα) hd.hαβ
  have hcompl := (isCompl_graph_cograph hP (L x) (S x) hLK).1
  have hv_sup : v ∈ graphSubmodule P (L x) ⊔ cographSubmodule P (S x) := by
    rw [hcompl.sup_eq_top]
    trivial
  rcases Submodule.mem_sup.mp hv_sup with ⟨v₁, hv₁, v₂, hv₂, hv_eq⟩
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    apply hv
    rw [← hv_eq, h0, zero_add]
    exact hv₂
  have hPv₁_ne : P v₁ ≠ 0 := by
    intro hP0
    have hv₁_cone : v₁ ∈ standardCone P α :=
      (graphSubmodule_subset_standardCone_iff hP hd.hα (L x)).mpr hLx hv₁
    have hle : ‖v₁ - P v₁‖ ≤ α * ‖P v₁‖ := mem_standardCone_iff.mp hv₁_cone
    rw [hP0, sub_zero, norm_zero, mul_zero] at hle
    exact hv₁_ne (norm_le_zero_iff.mp hle)
  have hPv₁_pos : 0 < ‖P v₁‖ := norm_pos_iff.mpr hPv₁_ne
  have hα'_pos : 0 < α' := lt_of_le_of_lt hd.hα hα'
  have hpos_rhs : 0 < (α' - α) * ‖P v₁‖ := mul_pos (sub_pos.mpr hα') hPv₁_pos
  have htend : Filter.Tendsto (fun n : ℕ =>
      (1 + α' * β) * ‖(ContinuousLinearMap.id ℝ E - P) v₂‖ * domRate ^ n)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hd.hdom_nonneg hd.hdom_lt_one).const_mul
        ((1 + α' * β) * ‖(ContinuousLinearMap.id ℝ E - P) v₂‖)
  have hev : ∀ᶠ n in Filter.atTop,
      (1 + α' * β) * ‖(ContinuousLinearMap.id ℝ E - P) v₂‖ * domRate ^ n <
        (α' - α) * ‖P v₁‖ :=
    htend.eventually (gt_mem_nhds hpos_rhs)
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hmem : Φ.op n x v ∈ standardCone P α' := by
    let w₁ := Φ.op n x v₁
    let w₂ := Φ.op n x v₂
    have hw_eq : Φ.op n x v = w₁ + w₂ := by
      rw [← hv_eq, map_add]
    have hinv := invariant_subbundles_iter hL_inv hS_inv n x
    have hw₁ : w₁ ∈ graphSubmodule P (L (Φ.base^[n] x)) := by
      rw [← hinv.1]
      exact ⟨v₁, hv₁, rfl⟩
    have hw₂ : w₂ ∈ cographSubmodule P (S (Φ.base^[n] x)) :=
      hinv.2 ⟨v₂, hv₂, rfl⟩
    have hLn : ‖L (Φ.base^[n] x)‖ ≤ α :=
      le_trans (BoundedContinuousFunction.norm_coe_le_norm L _) hL
    have hSn : ‖S (Φ.base^[n] x)‖ ≤ β :=
      le_trans (BoundedContinuousFunction.norm_coe_le_norm S _) hS
    have hw₁_cone : ‖(ContinuousLinearMap.id ℝ E - P) w₁‖ ≤ α * ‖P w₁‖ := by
      have hmem₁ := mem_standardCone_iff.mp
        ((graphSubmodule_subset_standardCone_iff hP hd.hα (L (Φ.base^[n] x))).mpr hLn hw₁)
      simpa only [sub_apply, ContinuousLinearMap.id_apply] using hmem₁
    have hw₂_bound : ‖P w₂‖ ≤ β * ‖(ContinuousLinearMap.id ℝ E - P) w₂‖ := by
      rcases mem_cographSubmodule_iff.mp hw₂ with ⟨u, hu⟩
      have hPu : P (u : E) = 0 := LinearMap.mem_ker.mp u.2
      have hPSu : P (S (Φ.base^[n] x) u : E) = (S (Φ.base^[n] x) u : E) :=
        let ⟨z, hz⟩ := (S (Φ.base^[n] x) u).2; hz ▸ congr_arg (fun f => f z) hP.eq
      have hPw₂ : P w₂ = (S (Φ.base^[n] x) u : E) := by
        rw [← hu]; simp only [map_add, hPu, hPSu, add_zero]
      have hQw₂ : (ContinuousLinearMap.id ℝ E - P) w₂ = (u : E) := by
        rw [sub_apply, ContinuousLinearMap.id_apply, hPw₂, ← hu, add_sub_cancel_left]
      rw [hPw₂, hQw₂]
      exact (ContinuousLinearMap.le_opNorm (S (Φ.base^[n] x)) u).trans
        (mul_le_mul_of_nonneg_right hSn (norm_nonneg _))
    have hdom := (iter_domination_proj hd hL hS hL_inv hS_inv n x hv₁ hv₂).2
    have h1ab : 0 ≤ 1 + α' * β := by linarith [mul_nonneg hα'_pos.le hd.hβ]
    have hstep1 : (1 + α' * β) * ‖(ContinuousLinearMap.id ℝ E - P) w₂‖ * ‖P v₁‖ ≤
        (α' - α) * ‖P w₁‖ * ‖P v₁‖ := by
      have h1 := mul_le_mul_of_nonneg_left hdom h1ab
      have h2 := mul_le_mul_of_nonneg_right (le_of_lt (hN n hn)) (norm_nonneg (P w₁))
      ring_nf at h1 h2 ⊢; linarith
    have hstep2 :
        (1 + α' * β) * ‖(ContinuousLinearMap.id ℝ E - P) w₂‖ ≤ (α' - α) * ‖P w₁‖ :=
      le_of_mul_le_mul_right hstep1 hPv₁_pos
    rw [mem_standardCone_iff]
    rw [show Φ.op n x v - P (Φ.op n x v) = (ContinuousLinearMap.id ℝ E - P) (Φ.op n x v) by
      simp only [sub_apply, ContinuousLinearMap.id_apply]]
    rw [hw_eq, map_add, map_add]
    have htri1 :
        ‖(ContinuousLinearMap.id ℝ E - P) w₁ + (ContinuousLinearMap.id ℝ E - P) w₂‖ ≤
          ‖(ContinuousLinearMap.id ℝ E - P) w₁‖ + ‖(ContinuousLinearMap.id ℝ E - P) w₂‖ :=
      norm_add_le _ _
    have htri2 : ‖P w₁‖ - ‖P w₂‖ ≤ ‖P w₁ + P w₂‖ := by
      have h := norm_add_le (P w₁ + P w₂) (-P w₂)
      simp only [add_neg_cancel_right, norm_neg] at h
      linarith
    have hmul_tri2 : α' * (‖P w₁‖ - ‖P w₂‖) ≤ α' * ‖P w₁ + P w₂‖ :=
      mul_le_mul_of_nonneg_left htri2 hα'_pos.le
    have hmul_w2 : α' * ‖P w₂‖ ≤ α' * (β * ‖(ContinuousLinearMap.id ℝ E - P) w₂‖) :=
      mul_le_mul_of_nonneg_left hw₂_bound hα'_pos.le
    linarith
  exact ⟨hmem, coneLyapunov_of_mem hmem⟩

/-- **Tereščák's $k$-Exponential Separation Theorem**: a continuous linear cocycle over a compact
base space `K` with uniform rank-`k` cone domination admits a continuous cocycle-invariant
splitting `E = E₁(x) ⊕ E₂(x)` with continuous projections `proj(x)`, `dim E₁(x) = k`,
`E₁(x) ⊆ standardCone P α`, `E₂(x) ∩ standardCone P α = {0}`, uniform exponential domination of
`E₁` over `E₂`, uniqueness of the invariant rank-`k` cone subbundle, and asymptotic cone
absorption outside `E₂(x)`. -/
theorem terescak_k_exponential_separation [CompactSpace K] [CompleteSpace E]
    {Φ : LinearCocycle K E} {P : E →L[ℝ] E} {hP : IsIdempotentElem P}
    [Module.Finite ℝ P.range] {eA : K → (P.range ≃L[ℝ] P.range)} {α β q domRate : ℝ}
    (hd : IsConeDominated Φ P hP eA α β q domRate)
    {k : ℕ} (hdim : Module.finrank ℝ P.range = k) :
    ∃ (L : K →ᵇ (P.range →L[ℝ] P.ker)) (S : K →ᵇ (P.ker →L[ℝ] P.range))
      (proj : K → (E →L[ℝ] E)) (M : ℝ),
      ‖L‖ ≤ α ∧ ‖S‖ ≤ β ∧ 0 < M ∧ Continuous proj ∧
      (∀ x, Module.Finite ℝ (graphSubmodule P (L x)) ∧
        Module.finrank ℝ (graphSubmodule P (L x)) = k) ∧
      (∀ x, (graphSubmodule P (L x) : Set E) ⊆ standardCone P α) ∧
      (∀ x, (cographSubmodule P (S x) : Set E) ∩ standardCone P α = {0}) ∧
      (∀ x, IsCompl (graphSubmodule P (L x)) (cographSubmodule P (S x)) ∧
        IsIdempotentElem (proj x) ∧
        (proj x).range = graphSubmodule P (L x) ∧
        (proj x).ker = cographSubmodule P (S x)) ∧
      (∀ n x, Submodule.map (Φ.op n x).toLinearMap (graphSubmodule P (L x)) =
          graphSubmodule P (L (Φ.base^[n] x)) ∧
        Submodule.map (Φ.op n x).toLinearMap (cographSubmodule P (S x)) ≤
          cographSubmodule P (S (Φ.base^[n] x))) ∧
      (∀ n x, ∀ v₁ ∈ graphSubmodule P (L x), ∀ v₂ ∈ cographSubmodule P (S x),
        ‖Φ.op n x v₂‖ * ‖v₁‖ ≤ M * domRate ^ n * ‖Φ.op n x v₁‖ * ‖v₂‖) ∧
      (∀ L' : K →ᵇ (P.range →L[ℝ] P.ker), ‖L'‖ ≤ α →
        (∀ x, Submodule.map (Φ.gen x).toLinearMap (graphSubmodule P (L' x)) =
          graphSubmodule P (L' (Φ.base x))) → L' = L) ∧
      (∀ x, ∀ v ∈ graphSubmodule P (L x), coneLyapunov (standardCone P α) v = 0) ∧
      (∀ x, ∀ v ∈ cographSubmodule P (S x), v ≠ 0 →
        coneLyapunov (standardCone P α) v = 1) ∧
      (∀ {α' : ℝ}, α < α' → ∀ x, ∀ v, v ∉ cographSubmodule P (S x) →
        ∃ N : ℕ, ∀ n ≥ N,
          Φ.op n x v ∈ standardCone P α' ∧
          coneLyapunov (standardCone P α') (Φ.op n x v) = 0) := by
  rcases existsUnique_invariant_graphSection hd with ⟨L, ⟨hL, hL_inv⟩, hL_uniq⟩
  rcases existsUnique_invariant_cographSection hd with ⟨S, ⟨hS, hS_fix⟩, -⟩
  have hS_inv : ∀ x, Submodule.map (Φ.gen x).toLinearMap (cographSubmodule P (S x)) ≤
      cographSubmodule P (S (Φ.base x)) := fun x => cographSubmodule_invariant hd hS_fix x
  let proj := splittingProj hd L hL S hS
  rcases splittingProj_props hd L hL S hS with ⟨hproj_idem, hproj_range, hproj_ker, hproj_cont⟩
  let M₀ : ℝ := (1 + α) * (1 + β) * ‖P‖ * ‖ContinuousLinearMap.id ℝ E - P‖
  let M : ℝ := M₀ + 1
  have hM₀_nonneg : 0 ≤ M₀ := by
    have hα := hd.hα
    have hβ := hd.hβ
    positivity
  have hLx : ∀ x, ‖L x‖ ≤ α := fun x => (BoundedContinuousFunction.norm_coe_le_norm L x).trans hL
  have hSx : ∀ x, ‖S x‖ ≤ β := fun x => (BoundedContinuousFunction.norm_coe_le_norm S x).trans hS
  have hLSx : ∀ x, ‖L x‖ * ‖S x‖ < 1 := fun x =>
    lt_of_le_of_lt (mul_le_mul (hLx x) (hSx x) (norm_nonneg _) hd.hα) hd.hαβ
  have hαSx : ∀ x, α * ‖S x‖ < 1 := fun x =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hSx x) hd.hα) hd.hαβ
  have hgraph_sub : ∀ x, (graphSubmodule P (L x) : Set E) ⊆ standardCone P α := fun x =>
    (graphSubmodule_subset_standardCone_iff hP hd.hα (L x)).2 (hLx x)
  have hcograph_inter : ∀ x,
      (cographSubmodule P (S x) : Set E) ∩ standardCone P α = {0} := fun x =>
    Set.Subset.antisymm
      ((isCompl_graph_cograph hP (L x) (S x) (hLSx x)).2.2 hd.hα (hαSx x))
      (Set.singleton_subset_iff.2 ⟨(cographSubmodule P (S x)).zero_mem,
        hgraph_sub x (graphSubmodule P (L x)).zero_mem⟩)
  refine ⟨L, S, proj, M, hL, hS, by linarith, hproj_cont, ?_, hgraph_sub, hcograph_inter, ?_,
    fun n x => invariant_subbundles_iter hL_inv hS_inv n x, ?_,
    fun L' hL' hL'_inv => hL_uniq L' ⟨hL', hL'_inv⟩, ?_, ?_,
    fun hα' x v hv => asymptotic_cone_absorption hd hL hS hL_inv hS_inv hα' x hv⟩
  · intro x
    simpa [hdim] using graphSubmodule_finrank hP (L x)
  · intro x
    exact ⟨(isCompl_graph_cograph hP (L x) (S x) (hLSx x)).1,
      hproj_idem x, hproj_range x, hproj_ker x⟩
  · intro n x v₁ hv₁ v₂ hv₂
    have hdom := uniform_exponential_domination hd hL hS hL_inv hS_inv n x hv₁ hv₂
    have hfac : 0 ≤ domRate ^ n * ‖Φ.op n x v₁‖ * ‖v₂‖ := by
      have hdn := hd.hdom_nonneg
      positivity
    have hle : M₀ * (domRate ^ n * ‖Φ.op n x v₁‖ * ‖v₂‖) ≤
        M * (domRate ^ n * ‖Φ.op n x v₁‖ * ‖v₂‖) :=
      mul_le_mul_of_nonneg_right (by linarith) hfac
    linarith [hdom, hle]
  · intro x v hv
    exact coneLyapunov_of_mem (hgraph_sub x hv)
  · intro x v hv hv0
    have hvC : v ∉ standardCone P α := by
      intro hmem
      have h0 : v ∈ ({0} : Set E) := by
        rw [← hcograph_inter x]
        exact ⟨hv, hmem⟩
      exact hv0 (Set.mem_singleton_iff.mp h0)
    exact coneLyapunov_of_notMem hvC

end ConeDomination

/-! ### Non-Vacuity Check -/

example :
    ∃ (P : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) (hP : IsIdempotentElem P)
      (eA : Bool → (P.range ≃L[ℝ] P.range))
      (Φ : LinearCocycle Bool (ℝ × ℝ × ℝ)),
      IsConeDominated Φ P hP eA 1 (1 / 2) (1 / 2) (1 / 2) ∧
      Φ.base false ≠ false ∧
      Module.finrank ℝ P.range = 2 := by
  let P : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod 0)
  have hP : IsIdempotentElem P := by
    apply ContinuousLinearMap.ext; intro v; ext <;> simp [P]
  let e : P.range ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun v => (v.1.1, v.1.2.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ⟨(p.1, p.2, 0), ⟨(p.1, p.2, 0), by simp [P]⟩⟩
      left_inv := fun ⟨v, w, hw⟩ => by ext <;> simp [← hw, P]
      right_inv := fun ⟨_, _⟩ => rfl }
  have hdim : Module.finrank ℝ P.range = 2 := by
    simpa using e.finrank_eq
  let σ : Bool ≃ₜ Bool :=
    { toEquiv := Equiv.swap false true
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let hd := isConeDominated_const_scalingProj σ hP
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
  have _ := terescak_k_exponential_separation hd hdim
  exact ⟨P, hP, _, _, by simpa using hd, by decide, hdim⟩

end PaperLib.Dynamics.Topological.HighRankCone.TerescakSeparation
