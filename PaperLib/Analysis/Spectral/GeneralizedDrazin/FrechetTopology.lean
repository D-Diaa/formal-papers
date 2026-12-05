/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.PNat.Basic

/-!
# Banach-Image Decomposition of the Analytic Core and Fréchet Topology on the Quasinilpotent Part

Operator-theoretic Banach and Fréchet space infrastructure for the analytic core $\mathcal{K}(T)$
and the quasinilpotent part $\mathcal{H}_0(T)$ of a bounded linear operator $T \in \mathcal{B}(X)$:
separability of $C_0(\mathbb{N}, X)$, the closed sequence spaces $Y_m$ and evaluation operators
$E_m$ decomposing $\mathcal{K}(T) = \bigcup_{m \ge 1} E_m(Y_m)$, the extended supremum norms
$p_k(x) = \sup_{r \ge 0} k^r \|T^r x\| \in [0, \infty]$ characterizing $\mathcal{H}_0(T)$, and
the separable Fréchet space `ContinuousLinearMap.QuasinilpotentPartSpace` with its explicit metric
$d(x, y) = \sum_{k=1}^\infty 2^{-k} \min\{1, p_k(x - y)\}$ and embedding into
$\prod_{k \ge 1} C_0(\mathbb{N}, X)$.

## Main declarations

* `ZeroAtInftyContinuousMap.separableSpace_nat`, `ZeroAtInftyContinuousMap.instSeparableSpaceNat`.
* `ContinuousLinearMap.analyticCoreSeqSpace`, `ContinuousLinearMap.isClosed_analyticCoreSeqSpace`,
  `ContinuousLinearMap.analyticCoreEvalCLM`,
  `ContinuousLinearMap.range_analyticCoreEvalCLM_le_analyticCore`,
  `ContinuousLinearMap.analyticCore_eq_iSup_range_analyticCoreEvalCLM`,
  `ContinuousLinearMap.coe_analyticCore_eq_iUnion_range_analyticCoreEvalCLM`.
* `ContinuousLinearMap.quasinilpotentExtendedNorm`,
  `ContinuousLinearMap.mem_quasinilpotentPart_iff_quasinilpotentExtendedNorm_lt_top`.
* `ContinuousLinearMap.QuasinilpotentPartSpace`, `ContinuousLinearMap.quasinilpotentSeminorm`,
  `ContinuousLinearMap.quasinilpotentSeminorm_restrict_le`,
  `ContinuousLinearMap.withSeminorms_quasinilpotentSeminorm`,
  `ContinuousLinearMap.QuasinilpotentPartSpace.valCLM`,
  `ContinuousLinearMap.QuasinilpotentPartSpace.restrictCLM`,
  `ContinuousLinearMap.QuasinilpotentPartSpace.instCompleteSpace`,
  `ContinuousLinearMap.QuasinilpotentPartSpace.instIsFrechetSpace`,
  `ContinuousLinearMap.quasinilpotentDist`, `ContinuousLinearMap.quasinilpotentMetricSpace`,
  `ContinuousLinearMap.quasinilpotentMetricSpace_toTopologicalSpace`,
  `ContinuousLinearMap.QuasinilpotentPartSpace.toPiC0`,
  `ContinuousLinearMap.QuasinilpotentPartSpace.isEmbedding_toPiC0`,
  `ContinuousLinearMap.QuasinilpotentPartSpace.instSeparableSpace`.
-/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped ENNReal NNReal Uniformity ZeroAtInfty

/-! ### 1. Separability of `C₀(ℕ, X)` and Banach-image decomposition of $\mathcal{K}(T)$ -/

namespace ZeroAtInftyContinuousMap

/-- $C_0(\mathbb{N}, X)$ is separable whenever $X$ is a separable seminormed group. -/
theorem separableSpace_nat {X : Type*} [SeminormedAddCommGroup X]
    [TopologicalSpace.SeparableSpace X] : TopologicalSpace.SeparableSpace C₀(ℕ, X) := by
  set S : Set C₀(ℕ, X) := ⋃ j : ℕ, Set.range (ZeroAtInftyContinuousMap.singleCLM ℕ j)
  have hS : TopologicalSpace.IsSeparable S := .iUnion fun j ↦
    TopologicalSpace.isSeparable_range (ZeroAtInftyContinuousMap.singleCLM ℕ j).continuous
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine (hS.span (R := ℕ)).closure.mono fun f _ ↦
    mem_closure_of_tendsto (ZeroAtInftyContinuousMap.hasSum_single f)
      (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.subset_span (Set.mem_iUnion.mpr ⟨j, f j,
          ZeroAtInftyContinuousMap.singleCLM_apply j (f j)⟩))

/-- Canonical `SeparableSpace` instance on $C_0(\mathbb{N}, X)$ for separable $X$. -/
instance instSeparableSpaceNat {X : Type*} [SeminormedAddCommGroup X]
    [TopologicalSpace.SeparableSpace X] : TopologicalSpace.SeparableSpace C₀(ℕ, X) :=
  separableSpace_nat

end ZeroAtInftyContinuousMap

namespace ContinuousLinearMap

section AnalyticCoreBanachImages
variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The closed sequence subspace
$Y_m = \{y \in C_0(\mathbb{N}, X) : m T y_{n+1} = y_n \ \forall n\}$ for $T \in \mathcal{B}(X)$. -/
def analyticCoreSeqSpace (T : X →L[𝕜] X) (m : ℕ) : Submodule 𝕜 C₀(ℕ, X) where
  carrier := {y : C₀(ℕ, X) | ∀ n : ℕ, (m : 𝕜) • T (y (n + 1)) = y n}
  zero_mem' n := by simp
  add_mem' {y z} hy hz n := by
    simp only [FunLike.coe_add, Pi.add_apply, map_add, smul_add, hy n, hz n]
  smul_mem' c {y} hy n := by
    simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_comm (m : 𝕜) c, hy n]

theorem analyticCoreSeqSpace_def (T : X →L[𝕜] X) (m : ℕ) :
    (T.analyticCoreSeqSpace m : Set C₀(ℕ, X)) =
      {y : C₀(ℕ, X) | ∀ n : ℕ, (m : 𝕜) • T (y (n + 1)) = y n} := rfl

@[simp, grind =] theorem mem_analyticCoreSeqSpace_iff {T : X →L[𝕜] X} {m : ℕ} {y : C₀(ℕ, X)} :
    y ∈ T.analyticCoreSeqSpace m ↔ ∀ n : ℕ, (m : 𝕜) • T (y (n + 1)) = y n := Iff.rfl

/-- Each subspace $Y_m \le C_0(\mathbb{N}, X)$ is closed. -/
theorem isClosed_analyticCoreSeqSpace (T : X →L[𝕜] X) (m : ℕ) :
    IsClosed (T.analyticCoreSeqSpace m : Set C₀(ℕ, X)) := by
  have hEq : (T.analyticCoreSeqSpace m : Set C₀(ℕ, X)) =
      ⋂ n : ℕ, {y : C₀(ℕ, X) | (m : 𝕜) • T (y (n + 1)) = y n} := by
    ext y; simp [mem_analyticCoreSeqSpace_iff]
  have heval : ∀ n : ℕ, Continuous (fun y : C₀(ℕ, X) ↦ y n) := fun n ↦
    (ZeroAtInftyContinuousMap.evalCLM 𝕜 n).continuous.congr
      (ZeroAtInftyContinuousMap.evalCLM_apply 𝕜 n)
  rw [hEq]
  exact isClosed_iInter fun n ↦
    isClosed_eq ((continuous_const_smul (m : 𝕜)).comp (T.continuous.comp (heval (n + 1)))) (heval n)

/-- When $X$ is complete, each $Y_m$ is a Banach space (`CompleteSpace`). -/
instance instCompleteSpaceAnalyticCoreSeqSpace [CompleteSpace X] (T : X →L[𝕜] X) (m : ℕ) :
    CompleteSpace ↥(T.analyticCoreSeqSpace m) :=
  (T.isClosed_analyticCoreSeqSpace m).completeSpace_coe

/-- When $X$ is separable, each $Y_m$ is separable. -/
instance instSeparableSpaceAnalyticCoreSeqSpace [TopologicalSpace.SeparableSpace X]
    (T : X →L[𝕜] X) (m : ℕ) : TopologicalSpace.SeparableSpace ↥(T.analyticCoreSeqSpace m) := by
  have : SecondCountableTopology C₀(ℕ, X) := UniformSpace.secondCountable_of_separable C₀(ℕ, X)
  infer_instance

/-- The bounded evaluation operator $E_m : Y_m \to X$, $y \mapsto y_0$. -/
noncomputable def analyticCoreEvalCLM (T : X →L[𝕜] X) (m : ℕ) :
    ↥(T.analyticCoreSeqSpace m) →L[𝕜] X :=
  (ZeroAtInftyContinuousMap.evalCLM 𝕜 (0 : ℕ)).comp (T.analyticCoreSeqSpace m).subtypeL

theorem analyticCoreEvalCLM_def (T : X →L[𝕜] X) (m : ℕ) :
    T.analyticCoreEvalCLM m =
      (ZeroAtInftyContinuousMap.evalCLM 𝕜 (0 : ℕ)).comp (T.analyticCoreSeqSpace m).subtypeL := rfl

@[simp, grind =] theorem analyticCoreEvalCLM_apply (T : X →L[𝕜] X) (m : ℕ)
    (y : T.analyticCoreSeqSpace m) : T.analyticCoreEvalCLM m y = (y : C₀(ℕ, X)) 0 :=
  ZeroAtInftyContinuousMap.evalCLM_apply 𝕜 (0 : ℕ) (y : C₀(ℕ, X))

/-- Pointwise contractive estimate $\|E_m(y)\| \le \|y\|_\infty$. -/
theorem norm_analyticCoreEvalCLM_apply_le (T : X →L[𝕜] X) (m : ℕ) (y : T.analyticCoreSeqSpace m) :
    ‖T.analyticCoreEvalCLM m y‖ ≤ ‖y‖ := by
  rw [analyticCoreEvalCLM_apply]; exact ZeroAtInftyContinuousMap.norm_coe_le_norm (y : C₀(ℕ, X)) 0
end AnalyticCoreBanachImages

section AnalyticCoreEvalNorm
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Operator norm bound $\|E_m\| \le 1$ on $Y_m$. -/
theorem norm_analyticCoreEvalCLM_le (T : X →L[𝕜] X) (m : ℕ) : ‖T.analyticCoreEvalCLM m‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun y ↦ by
    simpa only [one_mul] using T.norm_analyticCoreEvalCLM_apply_le m y
end AnalyticCoreEvalNorm

section AnalyticCoreUnion
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- For every $m \ge 1$, the image $E_m(Y_m)$ is contained in the analytic core $\mathcal{K}(T)$. -/
theorem range_analyticCoreEvalCLM_le_analyticCore (T : X →L[𝕜] X) {m : ℕ} (hm : 1 ≤ m) :
    LinearMap.range (T.analyticCoreEvalCLM m).toLinearMap ≤ T.analyticCore := by
  rintro x ⟨y, rfl⟩
  refine mem_analyticCore_iff_exists_const.mpr
    ⟨fun n ↦ ((m : 𝕜) ^ n) • (y : C₀(ℕ, X)) n, ‖y‖, (m : ℝ), norm_nonneg y,
      Nat.cast_pos.mpr hm, by simp, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [map_smul, pow_succ, mul_smul, y.2 n]
  · rw [norm_smul, norm_pow, RCLike.norm_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_right (ZeroAtInftyContinuousMap.norm_coe_le_norm (y : C₀(ℕ, X)) n)
      (by positivity)

/-- Every vector in $\mathcal{K}(T)$ lies in the range of $E_m$ for some $m \in \mathbb{N}_+$. -/
theorem exists_mem_range_analyticCoreEvalCLM_of_mem_analyticCore {T : X →L[𝕜] X} {x : X}
    (hx : x ∈ T.analyticCore) : ∃ m : ℕ+, x ∈ Set.range (T.analyticCoreEvalCLM m) := by
  obtain ⟨u, c, hc, hu0, huT, hub⟩ := mem_analyticCore_iff.mp hx
  obtain ⟨m, hm⟩ := exists_nat_gt (max c 1)
  have hm1 : 1 ≤ m := by exact_mod_cast (lt_of_le_of_lt (le_max_right c 1) hm).le
  have hcm : c < m := lt_of_le_of_lt (le_max_left c 1) hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hmk_ne : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm1)
  have hf : Tendsto (fun n : ℕ ↦ ((m : 𝕜)⁻¹ ^ n) • u n) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one hm_pos).mpr hcm)).mul_const ‖x‖)
    rw [norm_smul, norm_pow, norm_inv, RCLike.norm_natCast, inv_pow, div_pow, div_eq_inv_mul,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (hub n) (by positivity)
  let y : C₀(ℕ, X) := ZeroAtInftyContinuousMap.mkOfDiscrete _ hf
  have hy : y ∈ T.analyticCoreSeqSpace m := fun n ↦ by
    simp only [y, ZeroAtInftyContinuousMap.coe_mkOfDiscrete, map_smul, huT n, smul_smul, pow_succ',
      ← mul_assoc, mul_inv_cancel₀ hmk_ne, one_mul]
  exact ⟨⟨m, hm1⟩, ⟨y, hy⟩, by rw [analyticCoreEvalCLM_apply]; simp [y, hu0]⟩

/-- The analytic core $\mathcal{K}(T)$ equals the supremum of $E_m(Y_m)$ over $m \in \mathbb{N}_+$.
-/
theorem analyticCore_eq_iSup_range_analyticCoreEvalCLM (T : X →L[𝕜] X) :
    (⨆ m : ℕ+, LinearMap.range (T.analyticCoreEvalCLM m).toLinearMap) = T.analyticCore := by
  refine le_antisymm (iSup_le fun m ↦ T.range_analyticCoreEvalCLM_le_analyticCore m.pos)
    fun x hx ↦ ?_
  obtain ⟨m, y, rfl⟩ := exists_mem_range_analyticCoreEvalCLM_of_mem_analyticCore hx
  exact Submodule.mem_iSup_of_mem m ⟨y, rfl⟩

/-- Set-theoretic union decomposition $\mathcal{K}(T) = \bigcup_{m \ge 1} E_m(Y_m)$. -/
theorem coe_analyticCore_eq_iUnion_range_analyticCoreEvalCLM (T : X →L[𝕜] X) :
    (T.analyticCore : Set X) = ⋃ m : ℕ+, Set.range (T.analyticCoreEvalCLM m) := by
  ext x; simp only [SetLike.mem_coe, Set.mem_iUnion]
  exact ⟨exists_mem_range_analyticCoreEvalCLM_of_mem_analyticCore, fun ⟨m, y, hy⟩ ↦
    T.range_analyticCoreEvalCLM_le_analyticCore m.pos ⟨y, hy⟩⟩
end AnalyticCoreUnion

/-! ### 2. Extended supremum norms $p_k(x) \in [0, \infty]$ characterizing $\mathcal{H}_0(T)$ -/

section QuasinilpotentExtendedNorm
variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The extended supremum seminorm $p_k(x) = \sup_{r \ge 0} k^r \|T^r x\| \in [0, \infty]$. -/
noncomputable def quasinilpotentExtendedNorm (T : X →L[𝕜] X) (k : ℕ) (x : X) : ℝ≥0∞ :=
  ⨆ r : ℕ, (k : ℝ≥0∞) ^ r * (‖(T ^ r) x‖₊ : ℝ≥0∞)

theorem quasinilpotentExtendedNorm_def (T : X →L[𝕜] X) (k : ℕ) (x : X) :
    T.quasinilpotentExtendedNorm k x = ⨆ r : ℕ, (k : ℝ≥0∞) ^ r * (‖(T ^ r) x‖₊ : ℝ≥0∞) := rfl

@[simp, grind =] theorem quasinilpotentExtendedNorm_zero (T : X →L[𝕜] X) (k : ℕ) :
    T.quasinilpotentExtendedNorm k 0 = 0 := by simp [quasinilpotentExtendedNorm]

/-- Every term $k^r \|T^r x\|$ is bounded by `T.quasinilpotentExtendedNorm k x`. -/
theorem pow_mul_nnnorm_le_quasinilpotentExtendedNorm (T : X →L[𝕜] X) (k r : ℕ) (x : X) :
    (k : ℝ≥0∞) ^ r * (‖(T ^ r) x‖₊ : ℝ≥0∞) ≤ T.quasinilpotentExtendedNorm k x :=
  le_iSup (fun n : ℕ ↦ (k : ℝ≥0∞) ^ n * (‖(T ^ n) x‖₊ : ℝ≥0∞)) r

/-- Lower bound $\|x\| \le p_k(x)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem nnnorm_le_quasinilpotentExtendedNorm (T : X →L[𝕜] X) (k : ℕ) (x : X) :
    (‖x‖₊ : ℝ≥0∞) ≤ T.quasinilpotentExtendedNorm k x := by
  simpa using T.pow_mul_nnnorm_le_quasinilpotentExtendedNorm k 0 x

@[simp, grind =] theorem quasinilpotentExtendedNorm_zero_index (T : X →L[𝕜] X) (x : X) :
    T.quasinilpotentExtendedNorm 0 x = (‖x‖₊ : ℝ≥0∞) := by
  refine le_antisymm (iSup_le fun r ↦ ?_) (T.nnnorm_le_quasinilpotentExtendedNorm 0 x)
  cases r with | zero => simp | succ r => simp

private lemma tendsto_const_rpow_inv_nat' {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ a ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  simpa [Function.comp_def] using
    ((Real.continuous_const_rpow ha.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
      tendsto_inv_atTop_nhds_zero_nat

/-- **Extended-norm characterization of $\mathcal{H}_0(T)$**: $x \in \mathcal{H}_0(T)$ iff
$p_k(x) < \infty$ for every integer $k \ge 1$. -/
theorem mem_quasinilpotentPart_iff_quasinilpotentExtendedNorm_lt_top (T : X →L[𝕜] X) (x : X) :
    x ∈ T.quasinilpotentPart ↔ ∀ k : ℕ, 1 ≤ k → T.quasinilpotentExtendedNorm k x < ⊤ := by
  constructor
  · intro hx k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (((mem_quasinilpotentPart_iff.mp hx).eventually (gt_mem_nhds (by positivity :
        (0 : ℝ) < (2 * (k : ℝ))⁻¹))).and (eventually_ge_atTop 1))
    let M : ℝ≥0 := ((Finset.range N).sup fun r ↦ (k : ℝ≥0) ^ r * ‖(T ^ r) x‖₊) ⊔ 1
    refine lt_of_le_of_lt (iSup_le fun r ↦ ?_) (ENNReal.coe_lt_top (r := M))
    have hnn : (k : ℝ≥0) ^ r * ‖(T ^ r) x‖₊ ≤ M := by
      by_cases hrN : r < N
      · exact (Finset.le_sup (f := fun n ↦ (k : ℝ≥0) ^ n * ‖(T ^ n) x‖₊)
          (Finset.mem_range.mpr hrN)).trans le_sup_left
      · obtain ⟨hlt, hr1⟩ := hN r (Nat.le_of_not_lt hrN)
        have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hr1)
        have h1 : ‖(T ^ r) x‖ ≤ ((2 * (k : ℝ))⁻¹) ^ r := by
          have hle := Real.rpow_le_rpow (by positivity) hlt.le (Nat.cast_nonneg r)
          rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hr_ne, Real.rpow_one,
            Real.rpow_natCast] at hle
        have hpow : (k : ℝ) ^ r * ‖(T ^ r) x‖ ≤ 1 := calc
          (k : ℝ) ^ r * ‖(T ^ r) x‖ ≤ (k : ℝ) ^ r * ((2 * (k : ℝ))⁻¹) ^ r := by gcongr
          _ = ((2 : ℝ)⁻¹) ^ r := by
              rw [← mul_pow, mul_inv, ← mul_assoc, mul_comm (k : ℝ), mul_assoc,
                mul_inv_cancel₀ hk_pos.ne', mul_one]
          _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        exact (show (k : ℝ≥0) ^ r * ‖(T ^ r) x‖₊ ≤ 1 by exact_mod_cast hpow).trans le_sup_right
    simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast] using
      ENNReal.coe_le_coe.mpr hnn
  · intro hfin
    rw [mem_quasinilpotentPart_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (max (2 / ε) 1)
    have hk1 : 1 ≤ k := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hk).le
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have h2k : 2 * (k : ℝ)⁻¹ < ε := by
      have hlt : 2 / ε < k := lt_of_le_of_lt (le_max_left _ _) hk
      rw [div_lt_iff₀ hε] at hlt
      calc 2 * (k : ℝ)⁻¹ = 2 / (k : ℝ) := (div_eq_mul_inv 2 (k : ℝ)).symm
        _ < ε := (div_lt_iff₀ hk_pos).mpr (by linarith)
    set M : ℝ := max (T.quasinilpotentExtendedNorm k x).toReal 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (((tendsto_const_rpow_inv_nat' hM_pos).eventually (gt_mem_nhds one_lt_two)).and
        (eventually_ge_atTop 1))
    refine ⟨N, fun r hrN ↦ ?_⟩
    obtain ⟨hMr, hr1⟩ := hN r hrN
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hr1)
    have hM_bound : (k : ℝ) ^ r * ‖(T ^ r) x‖ ≤ M := by
      have h1 := ENNReal.toReal_mono (hfin k hk1).ne
        (T.pow_mul_nnnorm_le_quasinilpotentExtendedNorm k r x)
      exact (by simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using h1 :
        (k : ℝ) ^ r * ‖(T ^ r) x‖ ≤ (T.quasinilpotentExtendedNorm k x).toReal).trans
        (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hnorm : ‖(T ^ r) x‖ ≤ M * ((k : ℝ)⁻¹) ^ r := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      simpa [mul_comm] using hM_bound
    calc ‖(T ^ r) x‖ ^ (r : ℝ)⁻¹
        ≤ (M * ((k : ℝ)⁻¹) ^ r) ^ (r : ℝ)⁻¹ := by gcongr
      _ = M ^ (r : ℝ)⁻¹ * (((k : ℝ)⁻¹) ^ r) ^ (r : ℝ)⁻¹ := Real.mul_rpow hM_pos.le (by positivity)
      _ = M ^ (r : ℝ)⁻¹ * (k : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hr_ne,
            Real.rpow_one]
      _ < 2 * (k : ℝ)⁻¹ := mul_lt_mul_of_pos_right hMr (inv_pos.mpr hk_pos)
      _ < ε := h2k

/-- Convenience form of `mem_quasinilpotentPart_iff_quasinilpotentExtendedNorm_lt_top` over `ℕ`. -/
theorem mem_quasinilpotentPart_iff_quasinilpotentExtendedNorm_succ_lt_top (T : X →L[𝕜] X)
    (x : X) : x ∈ T.quasinilpotentPart ↔ ∀ k : ℕ, T.quasinilpotentExtendedNorm (k + 1) x < ⊤ := by
  rw [T.mem_quasinilpotentPart_iff_quasinilpotentExtendedNorm_lt_top]
  exact ⟨fun h k ↦ h (k + 1) (Nat.succ_pos k),
    fun h k hk ↦ Nat.succ_pred_eq_of_pos hk ▸ h (k - 1)⟩

/-- Every vector in $\mathcal{H}_0(T)$ has finite extended norm $p_k(x) < \infty$ for all $k$. -/
theorem quasinilpotentExtendedNorm_lt_top_of_mem {T : X →L[𝕜] X} {x : X}
    (hx : x ∈ T.quasinilpotentPart) (k : ℕ) : T.quasinilpotentExtendedNorm k x < ⊤ := by
  cases k with
  | zero => simp
  | succ k => exact (T.mem_quasinilpotentPart_iff_quasinilpotentExtendedNorm_succ_lt_top x).mp hx k
end QuasinilpotentExtendedNorm

/-! ### 3. Fréchet topology, explicit metric, and separability on $\mathcal{H}_0(T)$ -/

section QuasinilpotentPartSpaceDef
variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Type synonym for $\mathcal{H}_0(T)$ equipped with the Fréchet topology generated by
$(p_k)$, avoiding any diamond with the normed subspace topology on `↥T.quasinilpotentPart`. -/
def QuasinilpotentPartSpace (T : X →L[𝕜] X) : Type _ := ↥T.quasinilpotentPart

namespace QuasinilpotentPartSpace
/-- Underlying vector in $X$ of an element of `T.QuasinilpotentPartSpace`. -/
def val {T : X →L[𝕜] X} (x : T.QuasinilpotentPartSpace) : X := Subtype.val x

/-- Every element of `T.QuasinilpotentPartSpace` lies in `T.quasinilpotentPart`. -/
theorem val_mem {T : X →L[𝕜] X} (x : T.QuasinilpotentPartSpace) : x.val ∈ T.quasinilpotentPart :=
  Subtype.property x

/-- Constructor for `T.QuasinilpotentPartSpace` from a vector in `T.quasinilpotentPart`. -/
def mk {T : X →L[𝕜] X} (x : X) (hx : x ∈ T.quasinilpotentPart) : T.QuasinilpotentPartSpace :=
  ⟨x, hx⟩

@[simp, grind =] theorem val_mk {T : X →L[𝕜] X} (x : X) (hx : x ∈ T.quasinilpotentPart) :
    (mk x hx).val = x := rfl

@[ext] theorem ext {T : X →L[𝕜] X} {x y : T.QuasinilpotentPartSpace} (h : x.val = y.val) :
    x = y := Subtype.ext h

/-- Additive commutative group structure on `T.QuasinilpotentPartSpace`. -/
instance instAddCommGroup (T : X →L[𝕜] X) : AddCommGroup T.QuasinilpotentPartSpace :=
  inferInstanceAs (AddCommGroup ↥T.quasinilpotentPart)

/-- Module structure on `T.QuasinilpotentPartSpace` for compatible scalar rings `R`. -/
instance instModule {R : Type*} [Semiring R] [Module R X] [SMul R 𝕜] [IsScalarTower R 𝕜 X]
    (T : X →L[𝕜] X) : Module R T.QuasinilpotentPartSpace :=
  inferInstanceAs (Module R ↥T.quasinilpotentPart)

/-- Scalar tower instance on `T.QuasinilpotentPartSpace`. -/
instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ X] [Module R₂ X] [SMul R₁ 𝕜] [SMul R₂ 𝕜]
    [IsScalarTower R₁ 𝕜 X] [IsScalarTower R₂ 𝕜 X] [IsScalarTower R₁ R₂ X]
    (T : X →L[𝕜] X) : IsScalarTower R₁ R₂ T.QuasinilpotentPartSpace :=
  inferInstanceAs (IsScalarTower R₁ R₂ ↥T.quasinilpotentPart)

@[simp, grind =] theorem val_zero (T : X →L[𝕜] X) : (0 : T.QuasinilpotentPartSpace).val = 0 := rfl

@[simp, grind =] theorem val_add {T : X →L[𝕜] X} (x y : T.QuasinilpotentPartSpace) :
    (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem val_neg {T : X →L[𝕜] X} (x : T.QuasinilpotentPartSpace) :
    (-x).val = -x.val := rfl

@[simp, grind =] theorem val_sub {T : X →L[𝕜] X} (x y : T.QuasinilpotentPartSpace) :
    (x - y).val = x.val - y.val := rfl

@[simp, grind =] theorem val_smul {R : Type*} [Semiring R] [Module R X] [SMul R 𝕜]
    [IsScalarTower R 𝕜 X] {T : X →L[𝕜] X} (c : R) (x : T.QuasinilpotentPartSpace) :
    (c • x).val = c • x.val := rfl

/-- Canonical `𝕜`-linear equivalence `T.QuasinilpotentPartSpace ≃ₗ[𝕜] ↥T.quasinilpotentPart`. -/
def equivSubmodule (T : X →L[𝕜] X) : T.QuasinilpotentPartSpace ≃ₗ[𝕜] ↥T.quasinilpotentPart where
  toFun x := x; invFun x := x; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem coe_equivSubmodule_apply (T : X →L[𝕜] X) (x : T.QuasinilpotentPartSpace) :
    (equivSubmodule T x : X) = x.val := rfl

@[simp, grind =] theorem val_equivSubmodule_symm (T : X →L[𝕜] X) (x : ↥T.quasinilpotentPart) :
    ((equivSubmodule T).symm x).val = (x : X) := rfl

/-- The restriction of $T$ to $\mathcal{H}_0(T)$ as a `𝕜`-linear endomorphism of
`T.QuasinilpotentPartSpace`. -/
def restrictEnd (T : X →L[𝕜] X) : T.QuasinilpotentPartSpace →ₗ[𝕜] T.QuasinilpotentPartSpace where
  toFun x := mk (T x.val) (T.mapsTo_quasinilpotentPart x.val_mem)
  map_add' x y := ext (map_add T x.val y.val)
  map_smul' c x := ext (map_smul T c x.val)

@[simp, grind =] theorem val_restrictEnd (T : X →L[𝕜] X) (x : T.QuasinilpotentPartSpace) :
    (restrictEnd T x).val = T x.val := rfl
end QuasinilpotentPartSpace

/-- For any $x \in \mathcal{H}_0(T)$ and $k \in \mathbb{N}$, $r \mapsto k^r \|T^r x\|$ is bounded
above in $\mathbb{R}$. -/
theorem bddAbove_range_pow_mul_norm_pow (T : X →L[𝕜] X) (k : ℕ)
    (x : T.QuasinilpotentPartSpace) :
    BddAbove (Set.range fun r : ℕ ↦ (k : ℝ) ^ r * ‖(T ^ r) x.val‖) := by
  refine ⟨(T.quasinilpotentExtendedNorm k x.val).toReal, ?_⟩
  rintro _ ⟨r, rfl⟩
  have h1 := ENNReal.toReal_mono (T.quasinilpotentExtendedNorm_lt_top_of_mem x.val_mem k).ne
    (T.pow_mul_nnnorm_le_quasinilpotentExtendedNorm k r x.val)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using h1

/-- The $k$-th norm $p_k(x) = \sup_{r \ge 0} k^r \|T^r x\|$ on `T.QuasinilpotentPartSpace`. -/
noncomputable def quasinilpotentSeminorm (T : X →L[𝕜] X) (k : ℕ) :
    Seminorm 𝕜 T.QuasinilpotentPartSpace where
  toFun x := ⨆ r : ℕ, (k : ℝ) ^ r * ‖(T ^ r) x.val‖
  map_zero' := by simp
  add_le' x y := ciSup_le fun r ↦ calc
    (k : ℝ) ^ r * ‖(T ^ r) (x + y).val‖
        = (k : ℝ) ^ r * ‖(T ^ r) x.val + (T ^ r) y.val‖ := by
          rw [QuasinilpotentPartSpace.val_add, map_add]
    _ ≤ (k : ℝ) ^ r * (‖(T ^ r) x.val‖ + ‖(T ^ r) y.val‖) := by gcongr; exact norm_add_le _ _
    _ = (k : ℝ) ^ r * ‖(T ^ r) x.val‖ + (k : ℝ) ^ r * ‖(T ^ r) y.val‖ := mul_add _ _ _
    _ ≤ (⨆ n : ℕ, (k : ℝ) ^ n * ‖(T ^ n) x.val‖) + (⨆ n : ℕ, (k : ℝ) ^ n * ‖(T ^ n) y.val‖) :=
        add_le_add (le_ciSup (T.bddAbove_range_pow_mul_norm_pow k x) r)
          (le_ciSup (T.bddAbove_range_pow_mul_norm_pow k y) r)
  neg' x := by simp only [QuasinilpotentPartSpace.val_neg, map_neg, norm_neg]
  smul' c x := by
    simp only [QuasinilpotentPartSpace.val_smul, map_smul, norm_smul, mul_left_comm ((k : ℝ) ^ _)]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm

theorem quasinilpotentSeminorm_apply (T : X →L[𝕜] X) (k : ℕ) (x : T.QuasinilpotentPartSpace) :
    T.quasinilpotentSeminorm k x = ⨆ r : ℕ, (k : ℝ) ^ r * ‖(T ^ r) x.val‖ := rfl

/-- Each term $k^r \|T^r x\|$ is bounded by $p_k(x)$. -/
theorem pow_mul_norm_pow_le_quasinilpotentSeminorm (T : X →L[𝕜] X) (k r : ℕ)
    (x : T.QuasinilpotentPartSpace) :
    (k : ℝ) ^ r * ‖(T ^ r) x.val‖ ≤ T.quasinilpotentSeminorm k x :=
  le_ciSup (T.bddAbove_range_pow_mul_norm_pow k x) r

private lemma ofReal_pow_mul_norm_eq (k r : ℕ) (v : X) :
    (k : ℝ≥0∞) ^ r * (‖v‖₊ : ℝ≥0∞) = ENNReal.ofReal ((k : ℝ) ^ r * ‖v‖) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg k),
    ENNReal.ofReal_natCast, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

/-- The real seminorm $p_k(x)$ agrees with the real value of `T.quasinilpotentExtendedNorm`. -/
theorem quasinilpotentSeminorm_eq_toReal_quasinilpotentExtendedNorm (T : X →L[𝕜] X) (k : ℕ)
    (x : T.QuasinilpotentPartSpace) :
    T.quasinilpotentSeminorm k x = (T.quasinilpotentExtendedNorm k x.val).toReal := by
  have hne : T.quasinilpotentExtendedNorm k x.val ≠ ⊤ :=
    (T.quasinilpotentExtendedNorm_lt_top_of_mem x.val_mem k).ne
  refine le_antisymm (ciSup_le fun r ↦ ?_) ?_
  · have h1 := ENNReal.toReal_mono hne (T.pow_mul_nnnorm_le_quasinilpotentExtendedNorm k r x.val)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using h1
  · rw [← ENNReal.ofReal_le_ofReal_iff (apply_nonneg _ _), ENNReal.ofReal_toReal hne]
    refine iSup_le fun r ↦ ?_
    rw [ofReal_pow_mul_norm_eq]
    exact ENNReal.ofReal_le_ofReal (T.pow_mul_norm_pow_le_quasinilpotentSeminorm k r x)

/-- The ambient norm $\|x\|$ is bounded by $p_k(x)$ for every $k \in \mathbb{N}$. -/
theorem norm_val_le_quasinilpotentSeminorm (T : X →L[𝕜] X) (k : ℕ)
    (x : T.QuasinilpotentPartSpace) : ‖x.val‖ ≤ T.quasinilpotentSeminorm k x := by
  simpa using T.pow_mul_norm_pow_le_quasinilpotentSeminorm k 0 x

/-- The ambient norm $\|x\|$ is bounded by $p_1(x)$. -/
theorem norm_val_le_quasinilpotentSeminorm_one (T : X →L[𝕜] X)
    (x : T.QuasinilpotentPartSpace) : ‖x.val‖ ≤ T.quasinilpotentSeminorm 1 x :=
  T.norm_val_le_quasinilpotentSeminorm 1 x

@[simp, grind =] theorem quasinilpotentSeminorm_zero_index (T : X →L[𝕜] X)
    (x : T.QuasinilpotentPartSpace) : T.quasinilpotentSeminorm 0 x = ‖x.val‖ := by
  rw [quasinilpotentSeminorm_eq_toReal_quasinilpotentExtendedNorm,
    quasinilpotentExtendedNorm_zero_index]; simp

@[simp, grind =] theorem quasinilpotentSeminorm_eq_zero_iff (T : X →L[𝕜] X) (k : ℕ)
    {x : T.QuasinilpotentPartSpace} : T.quasinilpotentSeminorm k x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ QuasinilpotentPartSpace.ext (norm_eq_zero.mp ?_), fun h ↦ by subst h; simp⟩
  exact le_antisymm (h ▸ T.norm_val_le_quasinilpotentSeminorm k x) (norm_nonneg _)

/-- The norm family $(p_k)_{k \in \mathbb{N}}$ is monotone nondecreasing: $p_k \le p_m$ for
$k \le m$. -/
theorem monotone_quasinilpotentSeminorm (T : X →L[𝕜] X) : Monotone T.quasinilpotentSeminorm := by
  intro k m hkm x
  refine ciSup_le fun r ↦ calc
    (k : ℝ) ^ r * ‖(T ^ r) x.val‖ ≤ (m : ℝ) ^ r * ‖(T ^ r) x.val‖ := by gcongr
    _ ≤ T.quasinilpotentSeminorm m x := T.pow_mul_norm_pow_le_quasinilpotentSeminorm m r x

/-- Contraction estimate $p_k(T x) \le k^{-1} p_k(x)$ for every integer $k \ge 1$. -/
theorem quasinilpotentSeminorm_restrict_le (T : X →L[𝕜] X) {k : ℕ} (hk : 1 ≤ k)
    (x : T.QuasinilpotentPartSpace) :
    T.quasinilpotentSeminorm k (QuasinilpotentPartSpace.restrictEnd T x) ≤
      (k : ℝ)⁻¹ * T.quasinilpotentSeminorm k x := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  refine ciSup_le fun r ↦ ?_
  have hpow : (T ^ r) (T x.val) = (T ^ (r + 1)) x.val := by rw [pow_succ, _root_.mul_apply_eq_comp]
  rw [QuasinilpotentPartSpace.val_restrictEnd, hpow]
  calc (k : ℝ) ^ r * ‖(T ^ (r + 1)) x.val‖
      = (k : ℝ)⁻¹ * ((k : ℝ) ^ (r + 1) * ‖(T ^ (r + 1)) x.val‖) := by
        rw [pow_succ' (k : ℝ) r, ← mul_assoc, inv_mul_cancel_left₀ hk_ne]
    _ ≤ (k : ℝ)⁻¹ * T.quasinilpotentSeminorm k x :=
        mul_le_mul_of_nonneg_left
          (T.pow_mul_norm_pow_le_quasinilpotentSeminorm k (r + 1) x) (by positivity)
end QuasinilpotentPartSpaceDef

section QuasinilpotentPartSpaceTopology
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Uniform structure on `T.QuasinilpotentPartSpace` generated by `T.quasinilpotentSeminorm`. -/
noncomputable instance QuasinilpotentPartSpace.instUniformSpace (T : X →L[𝕜] X) :
    UniformSpace T.QuasinilpotentPartSpace :=
  (SeminormFamily.moduleFilterBasis T.quasinilpotentSeminorm).toAddGroupFilterBasis.uniformSpace

/-- `T.QuasinilpotentPartSpace` is a uniform additive group. -/
instance QuasinilpotentPartSpace.instIsUniformAddGroup (T : X →L[𝕜] X) :
    IsUniformAddGroup T.QuasinilpotentPartSpace :=
  (SeminormFamily.moduleFilterBasis
    T.quasinilpotentSeminorm).toAddGroupFilterBasis.isUniformAddGroup

/-- The topology of `T.QuasinilpotentPartSpace` is generated by `T.quasinilpotentSeminorm`. -/
theorem withSeminorms_quasinilpotentSeminorm (T : X →L[𝕜] X) :
    WithSeminorms T.quasinilpotentSeminorm := ⟨rfl⟩

/-- The topology of `T.QuasinilpotentPartSpace` is equivalently generated by $(p_{k+1})_{k \ge 0}$.
-/
theorem withSeminorms_quasinilpotentSeminorm_succ (T : X →L[𝕜] X) :
    WithSeminorms (fun k : ℕ ↦ T.quasinilpotentSeminorm (k + 1)) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf,
    (SeminormFamily.withSeminorms_iff_nhds_eq_iInf T.quasinilpotentSeminorm).mp
      T.withSeminorms_quasinilpotentSeminorm]
  refine le_antisymm (le_iInf fun k ↦ iInf_le _ (k + 1)) (le_iInf fun k ↦ ?_)
  cases k with
  | zero =>
    refine (iInf_le _ 0).trans fun s ⟨U, hU, hUs⟩ ↦ ?_
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun x hx ↦ hUs (hball ?_)⟩
    simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (apply_nonneg _ _)] at hx ⊢
    exact (T.monotone_quasinilpotentSeminorm (Nat.zero_le 1) x).trans_lt hx
  | succ k => exact iInf_le _ k

/-- Scalar multiplication by `𝕜` is continuous on `T.QuasinilpotentPartSpace`. -/
instance QuasinilpotentPartSpace.instContinuousSMul (T : X →L[𝕜] X) :
    ContinuousSMul 𝕜 T.QuasinilpotentPartSpace :=
  T.withSeminorms_quasinilpotentSeminorm.continuousSMul

/-- `T.QuasinilpotentPartSpace` is locally convex over `ℝ` when `𝕜` is a normed `ℝ`-algebra. -/
instance QuasinilpotentPartSpace.instLocallyConvexSpace [NormedSpace ℝ 𝕜] [Module ℝ X]
    [IsScalarTower ℝ 𝕜 X] (T : X →L[𝕜] X) : LocallyConvexSpace ℝ T.QuasinilpotentPartSpace :=
  T.withSeminorms_quasinilpotentSeminorm.toLocallyConvexSpace

/-- `T.QuasinilpotentPartSpace` is first-countable. -/
instance QuasinilpotentPartSpace.instFirstCountableTopology (T : X →L[𝕜] X) :
    FirstCountableTopology T.QuasinilpotentPartSpace :=
  T.withSeminorms_quasinilpotentSeminorm.firstCountableTopology

/-- `T.QuasinilpotentPartSpace` is Hausdorff (`T2Space`). -/
instance QuasinilpotentPartSpace.instT2Space (T : X →L[𝕜] X) :
    T2Space T.QuasinilpotentPartSpace := by
  have : T1Space T.QuasinilpotentPartSpace :=
    T.withSeminorms_quasinilpotentSeminorm.T1_of_separating fun x hx ↦
      ⟨0, fun h0 ↦ hx ((T.quasinilpotentSeminorm_eq_zero_iff 0).mp h0)⟩
  infer_instance

/-- The continuous linear inclusion `T.QuasinilpotentPartSpace →L[𝕜] X`. -/
noncomputable def QuasinilpotentPartSpace.valCLM (T : X →L[𝕜] X) :
    T.QuasinilpotentPartSpace →L[𝕜] X :=
  let f : T.QuasinilpotentPartSpace →ₗ[𝕜] X :=
    { toFun := QuasinilpotentPartSpace.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { __ := f
    cont := T.withSeminorms_quasinilpotentSeminorm.continuous_normedSpace_rng X f
      ⟨{0}, 1, fun x ↦ by
        simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton, one_smul,
          quasinilpotentSeminorm_zero_index]; exact le_rfl⟩ }

@[simp, grind =] theorem QuasinilpotentPartSpace.valCLM_apply (T : X →L[𝕜] X)
    (x : T.QuasinilpotentPartSpace) : QuasinilpotentPartSpace.valCLM T x = x.val := rfl

/-- The restriction of $T$ to `T.QuasinilpotentPartSpace` as a continuous linear endomorphism. -/
noncomputable def QuasinilpotentPartSpace.restrictCLM (T : X →L[𝕜] X) :
    T.QuasinilpotentPartSpace →L[𝕜] T.QuasinilpotentPartSpace where
  __ := QuasinilpotentPartSpace.restrictEnd T
  cont := by
    refine WithSeminorms.continuous_of_isBounded T.withSeminorms_quasinilpotentSeminorm
      T.withSeminorms_quasinilpotentSeminorm (QuasinilpotentPartSpace.restrictEnd T) fun k ↦ ?_
    cases k with
    | zero =>
      refine ⟨{0}, ‖T‖₊, fun x ↦ ?_⟩
      simp only [Seminorm.comp_apply, quasinilpotentSeminorm_zero_index,
        QuasinilpotentPartSpace.val_restrictEnd, Finset.sup_singleton, smul_apply,
        NNReal.smul_def, smul_eq_mul, coe_nnNorm]
      exact T.le_opNorm x.val
    | succ k =>
      refine ⟨{k + 1}, 1, fun x ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
      calc T.quasinilpotentSeminorm (k + 1) (QuasinilpotentPartSpace.restrictEnd T x)
          ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * T.quasinilpotentSeminorm (k + 1) x :=
            T.quasinilpotentSeminorm_restrict_le (Nat.succ_pos k) x
        _ ≤ 1 * T.quasinilpotentSeminorm (k + 1) x := by
            gcongr; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
        _ = T.quasinilpotentSeminorm (k + 1) x := one_mul _

@[simp, grind =] theorem QuasinilpotentPartSpace.restrictCLM_apply (T : X →L[𝕜] X)
    (x : T.QuasinilpotentPartSpace) :
    QuasinilpotentPartSpace.restrictCLM T x = QuasinilpotentPartSpace.restrictEnd T x := rfl

/-- When $X$ is a Banach space, `T.QuasinilpotentPartSpace` is complete (`CompleteSpace`). -/
instance QuasinilpotentPartSpace.instCompleteSpace [CompleteSpace X] (T : X →L[𝕜] X) :
    CompleteSpace T.QuasinilpotentPartSpace := by
  have : (𝓤 T.QuasinilpotentPartSpace).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have huX : CauchySeq (fun j ↦ (u j).val) :=
    (uniformContinuous_of_continuousAt_zero (QuasinilpotentPartSpace.valCLM T)
      (QuasinilpotentPartSpace.valCLM T).continuous.continuousAt).comp_cauchySeq hu
  obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete huX
  have hstep : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ r : ℕ,
      (k : ℝ) ^ r * ‖(T ^ r) ((u j).val - x)‖ ≤ ε := by
    intro k ε hε
    have hmem : {p : T.QuasinilpotentPartSpace × T.QuasinilpotentPartSpace |
        T.quasinilpotentSeminorm k (p.2 - p.1) < ε} ∈ 𝓤 T.QuasinilpotentPartSpace := by
      rw [uniformity_eq_comap_nhds_zero]
      exact Filter.preimage_mem_comap (t := {y | T.quasinilpotentSeminorm k y < ε})
        ((T.withSeminorms_quasinilpotentSeminorm.continuous_seminorm k).tendsto' 0 0
          (map_zero _) (gt_mem_nhds hε))
    obtain ⟨J, hJ⟩ := cauchySeq_iff.mp hu _ hmem
    refine ⟨J, fun j hj r ↦ ?_⟩
    have htend : Tendsto (fun l : ℕ ↦ (k : ℝ) ^ r * ‖(T ^ r) ((u j).val - (u l).val)‖)
        atTop (𝓝 ((k : ℝ) ^ r * ‖(T ^ r) ((u j).val - x)‖)) :=
      ((((T ^ r).continuous.tendsto _).comp (tendsto_const_nhds.sub hx_lim)).norm).const_mul _
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨J, fun l hl ↦ ?_⟩)
    have hlt : T.quasinilpotentSeminorm k (u j - u l) < ε := by
      rw [← neg_sub, map_neg_eq_map]; exact hJ j hj l hl
    exact (T.pow_mul_norm_pow_le_quasinilpotentSeminorm k r (u j - u l)).trans hlt.le
  have hx_mem : x ∈ T.quasinilpotentPart := by
    rw [T.mem_quasinilpotentPart_iff_quasinilpotentExtendedNorm_lt_top]
    intro k _
    obtain ⟨J, hJ⟩ := hstep k 1 zero_lt_one
    refine lt_of_le_of_lt (iSup_le fun r ↦ ?_)
      (ENNReal.ofReal_lt_top (r := 1 + T.quasinilpotentSeminorm k (u J)))
    have htri : ‖(T ^ r) x‖ ≤ ‖(T ^ r) ((u J).val - x)‖ + ‖(T ^ r) (u J).val‖ := by
      have hx_eq : x = -((u J).val - x) + (u J).val := by abel
      calc ‖(T ^ r) x‖ = ‖-((T ^ r) ((u J).val - x)) + (T ^ r) (u J).val‖ := by
            conv_lhs => rw [hx_eq, map_add, map_neg]
        _ ≤ ‖-((T ^ r) ((u J).val - x))‖ + ‖(T ^ r) (u J).val‖ := norm_add_le _ _
        _ = ‖(T ^ r) ((u J).val - x)‖ + ‖(T ^ r) (u J).val‖ := by rw [norm_neg]
    have hbound : (k : ℝ) ^ r * ‖(T ^ r) x‖ ≤ 1 + T.quasinilpotentSeminorm k (u J) := calc
      (k : ℝ) ^ r * ‖(T ^ r) x‖
          ≤ (k : ℝ) ^ r * (‖(T ^ r) ((u J).val - x)‖ + ‖(T ^ r) (u J).val‖) := by gcongr
      _ = (k : ℝ) ^ r * ‖(T ^ r) ((u J).val - x)‖ + (k : ℝ) ^ r * ‖(T ^ r) (u J).val‖ :=
          mul_add _ _ _
      _ ≤ 1 + T.quasinilpotentSeminorm k (u J) :=
          add_le_add (hJ J le_rfl r) (T.pow_mul_norm_pow_le_quasinilpotentSeminorm k r (u J))
    rw [ofReal_pow_mul_norm_eq]; exact ENNReal.ofReal_le_ofReal hbound
  refine ⟨QuasinilpotentPartSpace.mk x hx_mem, ?_⟩
  rw [T.withSeminorms_quasinilpotentSeminorm.tendsto_nhds u (QuasinilpotentPartSpace.mk x hx_mem)]
  intro k ε hε
  obtain ⟨J, hJ⟩ := hstep k (ε / 2) (half_pos hε)
  exact eventually_atTop.mpr ⟨J, fun j hj ↦ (ciSup_le fun r ↦ hJ j hj r).trans_lt (half_lt_self hε)⟩

/-- When $X$ is a Banach space, `T.QuasinilpotentPartSpace` is a Fréchet space. -/
instance QuasinilpotentPartSpace.instIsFrechetSpace [CompleteSpace X] (T : X →L[𝕜] X) :
    IsFrechetSpace 𝕜 T.QuasinilpotentPartSpace :=
  IsFrechetSpace.of_withSeminorms T.withSeminorms_quasinilpotentSeminorm

/-! #### Explicit Fréchet metric $d(x, y) = \sum_{k=1}^\infty 2^{-k} \min\{1, p_k(x - y)\}$ -/

/-- The explicit Fréchet distance
$d(x, y) = \sum_{k=1}^\infty 2^{-k} \min\{1, p_k(x - y)\}$ on `T.QuasinilpotentPartSpace`. -/
noncomputable def quasinilpotentDist (T : X →L[𝕜] X) (x y : T.QuasinilpotentPartSpace) : ℝ :=
  ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ (k + 1) * min 1 (T.quasinilpotentSeminorm (k + 1) (x - y))

theorem quasinilpotentDist_def (T : X →L[𝕜] X) (x y : T.QuasinilpotentPartSpace) :
    T.quasinilpotentDist x y =
      ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ (k + 1) * min 1 (T.quasinilpotentSeminorm (k + 1) (x - y)) := rfl

/-- The series defining `T.quasinilpotentDist x y` is summable. -/
theorem summable_quasinilpotentDist_term (T : X →L[𝕜] X) (x y : T.QuasinilpotentPartSpace) :
    Summable (fun k : ℕ ↦
      ((2 : ℝ)⁻¹) ^ (k + 1) * min 1 (T.quasinilpotentSeminorm (k + 1) (x - y))) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (by positivity) (le_min zero_le_one (apply_nonneg _ _)))
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _))
    (by simpa only [pow_succ'] using
      (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left _)

@[simp, grind =] theorem quasinilpotentDist_self (T : X →L[𝕜] X) (x : T.QuasinilpotentPartSpace) :
    T.quasinilpotentDist x x = 0 := by simp [quasinilpotentDist]

/-- Nonnegativity of `ContinuousLinearMap.quasinilpotentDist`. -/
theorem quasinilpotentDist_nonneg (T : X →L[𝕜] X) (x y : T.QuasinilpotentPartSpace) :
    0 ≤ T.quasinilpotentDist x y :=
  tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (le_min zero_le_one (apply_nonneg _ _))

/-- Symmetry of `ContinuousLinearMap.quasinilpotentDist`. -/
theorem quasinilpotentDist_comm (T : X →L[𝕜] X) (x y : T.QuasinilpotentPartSpace) :
    T.quasinilpotentDist x y = T.quasinilpotentDist y x :=
  tsum_congr fun _ ↦ by rw [← neg_sub y x, map_neg_eq_map]

/-- Triangle inequality for `ContinuousLinearMap.quasinilpotentDist`. -/
theorem quasinilpotentDist_triangle (T : X →L[𝕜] X) (x y z : T.QuasinilpotentPartSpace) :
    T.quasinilpotentDist x z ≤ T.quasinilpotentDist x y + T.quasinilpotentDist y z := by
  rw [quasinilpotentDist, quasinilpotentDist, quasinilpotentDist,
    ← (T.summable_quasinilpotentDist_term x y).tsum_add (T.summable_quasinilpotentDist_term y z)]
  refine (T.summable_quasinilpotentDist_term x z).tsum_le_tsum (fun k ↦ ?_)
    ((T.summable_quasinilpotentDist_term x y).add (T.summable_quasinilpotentDist_term y z))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : T.quasinilpotentSeminorm (k + 1) (x - z) ≤
      T.quasinilpotentSeminorm (k + 1) (x - y) + T.quasinilpotentSeminorm (k + 1) (y - z) := by
    rw [show x - z = (x - y) + (y - z) by abel]; exact map_add_le_add _ _ _
  have ha := apply_nonneg (T.quasinilpotentSeminorm (k + 1)) (x - y)
  have hb := apply_nonneg (T.quasinilpotentSeminorm (k + 1)) (y - z)
  rcases le_total 1 (T.quasinilpotentSeminorm (k + 1) (x - y)) with h1 | h1 <;>
    rcases le_total 1 (T.quasinilpotentSeminorm (k + 1) (y - z)) with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]; exact (min_le_left _ _).trans (by norm_num)
  · rw [min_eq_left h1, min_eq_right h2]; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h1, min_eq_left h2]; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h1, min_eq_right h2]; exact (min_le_right _ _).trans hsub

/-- Definiteness of `ContinuousLinearMap.quasinilpotentDist`: $d(x, y) = 0 \implies x = y$. -/
theorem eq_of_quasinilpotentDist_eq_zero (T : X →L[𝕜] X) {x y : T.QuasinilpotentPartSpace}
    (h : T.quasinilpotentDist x y = 0) : x = y := by
  have h0 := (T.summable_quasinilpotentDist_term x y).le_tsum 0 fun _ _ ↦
    mul_nonneg (by positivity) (le_min zero_le_one (apply_nonneg _ _))
  rw [← quasinilpotentDist_def, h] at h0
  have hle : T.quasinilpotentSeminorm 1 (x - y) ≤ 0 := by
    rcases min_cases 1 (T.quasinilpotentSeminorm 1 (x - y)) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  exact sub_eq_zero.mp <| (T.quasinilpotentSeminorm_eq_zero_iff 1).mp <|
    le_antisymm hle (apply_nonneg _ _)

/-- Neighborhood characterization of the Fréchet topology on `T.QuasinilpotentPartSpace` by open
balls of `T.quasinilpotentDist`. -/
theorem mem_nhds_iff_quasinilpotentDist (T : X →L[𝕜] X) {x : T.QuasinilpotentPartSpace}
    {s : Set T.QuasinilpotentPartSpace} :
    s ∈ 𝓝 x ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ y : T.QuasinilpotentPartSpace,
      T.quasinilpotentDist y x < ε → y ∈ s := by
  have hgeo : Summable (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 1)) := by
    simpa only [pow_succ'] using
      (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left _
  have hgeo_sum : ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ (k + 1) = 1 := by
    simp_rw [pow_succ', ← one_div]; rw [tsum_mul_left, tsum_geometric_two]; norm_num
  constructor
  · intro hs
    obtain ⟨⟨F, r⟩, hr, hFr⟩ :=
      (T.withSeminorms_quasinilpotentSeminorm_succ.hasBasis_ball (x := x)).mem_iff.mp hs
    set k : ℕ := F.sup id
    refine ⟨((2 : ℝ)⁻¹) ^ (k + 1) * min (1 / 2) r, by positivity, fun y hy ↦ hFr ?_⟩
    have hterm := (T.summable_quasinilpotentDist_term y x).le_tsum k fun _ _ ↦
      mul_nonneg (by positivity) (le_min zero_le_one (apply_nonneg _ _))
    have hlt_min : min 1 (T.quasinilpotentSeminorm (k + 1) (y - x)) < min (1 / 2) r :=
      lt_of_mul_lt_mul_left (hterm.trans_lt hy) (by positivity)
    have hp_lt : T.quasinilpotentSeminorm (k + 1) (y - x) < r := by
      have h1 : min 1 (T.quasinilpotentSeminorm (k + 1) (y - x)) < 1 :=
        hlt_min.trans_le ((min_le_left _ _).trans (by norm_num))
      rcases min_cases 1 (T.quasinilpotentSeminorm (k + 1) (y - x)) with ⟨heq, _⟩ | ⟨heq, _⟩
      · linarith
      · rw [heq] at hlt_min; exact hlt_min.trans_le (min_le_right _ _)
    rw [Seminorm.mem_ball]
    refine Seminorm.finset_sup_apply_lt hr fun j hj ↦
      (T.monotone_quasinilpotentSeminorm
        (Nat.add_le_add_right (Finset.le_sup (f := id) hj) 1) (y - x)).trans_lt hp_lt
  · rintro ⟨ε, hε, hball⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp <| (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (gt_mem_nhds (half_pos hε))
    have hU : (T.quasinilpotentSeminorm N).ball x (ε / 2) ∈ 𝓝 x := by
      rw [(T.withSeminorms_quasinilpotentSeminorm.hasBasis_ball (x := x)).mem_iff]
      exact ⟨({N}, ε / 2), half_pos hε, fun y hy ↦ by simpa using hy⟩
    refine Filter.mem_of_superset hU fun y hy ↦ hball y ?_
    rw [Seminorm.mem_ball] at hy
    rw [quasinilpotentDist, ← (T.summable_quasinilpotentDist_term y x).sum_add_tsum_nat_add N]
    have hhead : ∑ k ∈ Finset.range N,
        ((2 : ℝ)⁻¹) ^ (k + 1) * min 1 (T.quasinilpotentSeminorm (k + 1) (y - x)) ≤ ε / 2 := calc
      _ ≤ ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ (k + 1) * (ε / 2) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
            ((T.monotone_quasinilpotentSeminorm (Finset.mem_range.mp hk) (y - x)).trans hy.le))
            (by positivity)
      _ = (∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ (k + 1)) * (ε / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
          (hgeo_sum ▸ hgeo.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity) (half_pos hε).le
      _ = ε / 2 := one_mul _
    have htail : ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ (k + N + 1) *
        min 1 (T.quasinilpotentSeminorm (k + N + 1) (y - x)) < ε / 2 := by
      have hsumm_tail : Summable (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + N + 1)) := by
        simpa [add_assoc] using (summable_nat_add_iff N).mpr hgeo
      have hsumm_d := (summable_nat_add_iff N).mpr (T.summable_quasinilpotentDist_term y x)
      have hle := hsumm_d.tsum_le_tsum
        (fun _ ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _)) hsumm_tail
      have heq : ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ (k + N + 1) = ((2 : ℝ)⁻¹) ^ N := by
        have hrew : ∀ k : ℕ, ((2 : ℝ)⁻¹) ^ (k + N + 1) = ((2 : ℝ)⁻¹) ^ N * ((2 : ℝ)⁻¹) ^ (k + 1) :=
          fun k ↦ by rw [← pow_add]; congr 1; omega
        simp_rw [hrew, tsum_mul_left, hgeo_sum, mul_one]
      exact hle.trans_lt (heq ▸ hN N le_rfl)
    linarith

/-- Explicit metric space structure on `T.QuasinilpotentPartSpace` defined by
`T.quasinilpotentDist` (a `def` rather than an `instance` to avoid a diamond with
`QuasinilpotentPartSpace.instUniformSpace`). -/
@[instance_reducible]
noncomputable def quasinilpotentMetricSpace (T : X →L[𝕜] X) :
    MetricSpace T.QuasinilpotentPartSpace :=
  MetricSpace.ofDistTopology T.quasinilpotentDist T.quasinilpotentDist_self
    T.quasinilpotentDist_comm T.quasinilpotentDist_triangle
    (fun s ↦ by
      rw [isOpen_iff_mem_nhds]
      refine forall_congr' fun x ↦ ⟨fun h hx ↦ ?_, fun h hx ↦ ?_⟩
      · obtain ⟨ε, hε, hball⟩ := T.mem_nhds_iff_quasinilpotentDist.mp (h hx)
        exact ⟨ε, hε, fun y hy ↦ hball y (by rwa [T.quasinilpotentDist_comm])⟩
      · obtain ⟨ε, hε, hball⟩ := h hx
        exact T.mem_nhds_iff_quasinilpotentDist.mpr
          ⟨ε, hε, fun y hy ↦ hball y (by rwa [T.quasinilpotentDist_comm])⟩)
    (fun _ _ h ↦ T.eq_of_quasinilpotentDist_eq_zero h)

/-- The topology induced by `T.quasinilpotentMetricSpace` coincides with the `WithSeminorms`
Fréchet topology on `T.QuasinilpotentPartSpace`. -/
theorem quasinilpotentMetricSpace_toTopologicalSpace (T : X →L[𝕜] X) :
    (T.quasinilpotentMetricSpace).toUniformSpace.toTopologicalSpace =
      (QuasinilpotentPartSpace.instUniformSpace T).toTopologicalSpace := rfl

end QuasinilpotentPartSpaceTopology

/-! #### Canonical embedding into $\prod_{k \ge 1} C_0(\mathbb{N}, X)$ and separability -/

section QuasinilpotentPartSpaceSeparable
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The weighted orbit sequence $r \mapsto (k + 1)^r T^r x$ vanishes at infinity for every
$x \in \mathcal{H}_0(T)$ and $k \in \mathbb{N}$. -/
theorem QuasinilpotentPartSpace.tendsto_scaled_pow_cofinite (T : X →L[𝕜] X) (k : ℕ)
    (x : T.QuasinilpotentPartSpace) :
    Tendsto (fun r : ℕ ↦ ((k + 1 : 𝕜) ^ r) • (T ^ r) x.val) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
    (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const (T.quasinilpotentSeminorm (2 * (k + 1)) x))
  have hnorm : ‖((k + 1 : 𝕜) ^ r) • (T ^ r) x.val‖ = ((k + 1 : ℕ) : ℝ) ^ r * ‖(T ^ r) x.val‖ := by
    rw [norm_smul, norm_pow]; congr 2
    simpa [Nat.cast_add, Nat.cast_one] using RCLike.norm_natCast (K := 𝕜) (k + 1)
  rw [hnorm]
  calc ((k + 1 : ℕ) : ℝ) ^ r * ‖(T ^ r) x.val‖
      = ((2 : ℝ)⁻¹) ^ r * (((2 * (k + 1) : ℕ) : ℝ) ^ r * ‖(T ^ r) x.val‖) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow,
          inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
    _ ≤ ((2 : ℝ)⁻¹) ^ r * T.quasinilpotentSeminorm (2 * (k + 1)) x :=
        mul_le_mul_of_nonneg_left
          (T.pow_mul_norm_pow_le_quasinilpotentSeminorm (2 * (k + 1)) r x) (by positivity)

/-- The canonical linear map $\Phi : \mathcal{H}_0(T) \to \prod_{k \ge 1} C_0(\mathbb{N}, X)$
sending $x \mapsto ((k^r T^r x)_{r \ge 0})_{k \ge 1}$. -/
noncomputable def QuasinilpotentPartSpace.toPiC0 (T : X →L[𝕜] X) :
    T.QuasinilpotentPartSpace →ₗ[𝕜] (ℕ → C₀(ℕ, X)) where
  toFun x k := ZeroAtInftyContinuousMap.mkOfDiscrete
    (fun r : ℕ ↦ ((k + 1 : 𝕜) ^ r) • (T ^ r) x.val)
    (QuasinilpotentPartSpace.tendsto_scaled_pow_cofinite T k x)
  map_add' x y := funext fun k ↦ by
    ext r; simp [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, map_add, smul_add]
  map_smul' c x := funext fun k ↦ by
    ext r; simp [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, map_smul, smul_comm ((k + 1 : 𝕜) ^ r) c]

@[simp, grind =] theorem QuasinilpotentPartSpace.toPiC0_apply (T : X →L[𝕜] X)
    (x : T.QuasinilpotentPartSpace) (k r : ℕ) :
    QuasinilpotentPartSpace.toPiC0 T x k r = ((k + 1 : 𝕜) ^ r) • (T ^ r) x.val :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) r

/-- Each coordinate norm $\|\pi_k(\Phi(x))\|_\infty$ equals $p_{k+1}(x)$. -/
theorem QuasinilpotentPartSpace.norm_toPiC0_apply (T : X →L[𝕜] X) (x : T.QuasinilpotentPartSpace)
    (k : ℕ) : ‖QuasinilpotentPartSpace.toPiC0 T x k‖ = T.quasinilpotentSeminorm (k + 1) x := by
  rw [ZeroAtInftyContinuousMap.norm_eq_iSup_norm, quasinilpotentSeminorm_apply]
  refine iSup_congr fun r ↦ ?_
  rw [toPiC0_apply, norm_smul, norm_pow]; congr 2
  simpa [Nat.cast_add, Nat.cast_one] using RCLike.norm_natCast (K := 𝕜) (k + 1)

/-- The canonical map `QuasinilpotentPartSpace.toPiC0 T` is a topological embedding into
$\prod_{k \ge 1} C_0(\mathbb{N}, X)$. -/
theorem QuasinilpotentPartSpace.isEmbedding_toPiC0 (T : X →L[𝕜] X) :
    Topology.IsEmbedding (QuasinilpotentPartSpace.toPiC0 T) := by
  have hpi := withSeminorms_pi (𝕜 := 𝕜) (E := fun _ : ℕ ↦ C₀(ℕ, X))
    fun _ ↦ norm_withSeminorms 𝕜 C₀(ℕ, X)
  have hind := (QuasinilpotentPartSpace.toPiC0 T).withSeminorms_induced
    (hpi.congr_equiv (Equiv.sigmaPUnit ℕ).symm)
  have hfam :
      SeminormFamily.comp ((SeminormFamily.sigma fun i : ℕ ↦
          SeminormFamily.comp (fun _ : PUnit ↦ normSeminorm 𝕜 C₀(ℕ, X)) (LinearMap.proj i))
        ∘ ⇑(Equiv.sigmaPUnit ℕ).symm) (QuasinilpotentPartSpace.toPiC0 T) =
        fun k : ℕ ↦ T.quasinilpotentSeminorm (k + 1) := by
    ext k x; exact QuasinilpotentPartSpace.norm_toPiC0_apply T x k
  have htop : (inferInstance : TopologicalSpace T.QuasinilpotentPartSpace) =
      TopologicalSpace.induced (QuasinilpotentPartSpace.toPiC0 T) inferInstance := by
    rw [T.withSeminorms_quasinilpotentSeminorm_succ.topology_eq_withSeminorms]
    let _ : TopologicalSpace T.QuasinilpotentPartSpace :=
      TopologicalSpace.induced (QuasinilpotentPartSpace.toPiC0 T) inferInstance
    rw [hind.topology_eq_withSeminorms, hfam]
  refine ⟨⟨htop⟩, fun x y hxy ↦ ?_⟩
  have h0 := congrArg (fun f : ℕ → C₀(ℕ, X) ↦ f 0 0) hxy
  rw [QuasinilpotentPartSpace.toPiC0_apply, QuasinilpotentPartSpace.toPiC0_apply] at h0
  exact QuasinilpotentPartSpace.ext (by simpa using h0)

/-- When $X$ is separable, `T.QuasinilpotentPartSpace` is a separable Fréchet space. -/
instance QuasinilpotentPartSpace.instSeparableSpace [TopologicalSpace.SeparableSpace X]
    (T : X →L[𝕜] X) : TopologicalSpace.SeparableSpace T.QuasinilpotentPartSpace := by
  have : SecondCountableTopology C₀(ℕ, X) := UniformSpace.secondCountable_of_separable C₀(ℕ, X)
  have : SecondCountableTopology T.QuasinilpotentPartSpace :=
    (QuasinilpotentPartSpace.isEmbedding_toPiC0 T).isInducing.secondCountableTopology
  infer_instance
end QuasinilpotentPartSpaceSeparable

/-! ### 4. Concrete nontrivial witnesses -/

section Witnesses

/-- Positive witness: `(0 : ℂ →L[ℂ] ℂ).QuasinilpotentPartSpace` is nontrivial, Fréchet, and
separable. -/
theorem witness_quasinilpotentPartSpace_zero_complex :
    Nontrivial (0 : ℂ →L[ℂ] ℂ).QuasinilpotentPartSpace ∧
      IsFrechetSpace ℂ (0 : ℂ →L[ℂ] ℂ).QuasinilpotentPartSpace ∧
      TopologicalSpace.SeparableSpace (0 : ℂ →L[ℂ] ℂ).QuasinilpotentPartSpace := by
  have h1 : (1 : ℂ) ∈ (0 : ℂ →L[ℂ] ℂ).quasinilpotentPart := by
    rw [quasinilpotentPart_zero_complex]; trivial
  refine ⟨⟨0, QuasinilpotentPartSpace.mk 1 h1, fun h ↦ ?_⟩, inferInstance, inferInstance⟩
  exact zero_ne_one (congrArg QuasinilpotentPartSpace.val h)

/-- Witness on `1 : ℂ →L[ℂ] ℂ`: $Y_2(I_{\mathbb{C}})$ is a nontrivial separable Banach space and
$p_2(1) = \infty$. -/
theorem witness_analyticCoreSeqSpace_one_complex :
    Nontrivial ↥((1 : ℂ →L[ℂ] ℂ).analyticCoreSeqSpace 2) ∧
      CompleteSpace ↥((1 : ℂ →L[ℂ] ℂ).analyticCoreSeqSpace 2) ∧
      TopologicalSpace.SeparableSpace ↥((1 : ℂ →L[ℂ] ℂ).analyticCoreSeqSpace 2) ∧
      (1 : ℂ →L[ℂ] ℂ).quasinilpotentExtendedNorm 2 (1 : ℂ) = ⊤ := by
  have hf : Tendsto (fun n : ℕ ↦ ((2 : ℂ)⁻¹) ^ n) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)
  let y : C₀(ℕ, ℂ) := ZeroAtInftyContinuousMap.mkOfDiscrete _ hf
  have hy : y ∈ (1 : ℂ →L[ℂ] ℂ).analyticCoreSeqSpace 2 := fun n ↦ by
    simp only [y, ZeroAtInftyContinuousMap.coe_mkOfDiscrete, one_apply_eq_self, smul_eq_mul,
      Nat.cast_ofNat, pow_succ', ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
  refine ⟨⟨0, ⟨y, hy⟩, fun h ↦ ?_⟩, inferInstance, inferInstance,
    eq_top_iff.mpr (le_of_not_gt fun hlt ↦ ?_)⟩
  · have h0 := congrArg (fun z : (1 : ℂ →L[ℂ] ℂ).analyticCoreSeqSpace 2 ↦ (z : C₀(ℕ, ℂ)) 0) h
    simp [y] at h0
  · obtain ⟨r, hr⟩ := exists_nat_gt ((1 : ℂ →L[ℂ] ℂ).quasinilpotentExtendedNorm 2 (1 : ℂ)).toReal
    have hr_le : (r : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast Nat.lt_two_pow_self (n := r)
    have hpow : (2 : ℝ≥0∞) ^ r ≤ (1 : ℂ →L[ℂ] ℂ).quasinilpotentExtendedNorm 2 (1 : ℂ) := by
      simpa using (1 : ℂ →L[ℂ] ℂ).pow_mul_nnnorm_le_quasinilpotentExtendedNorm 2 r (1 : ℂ)
    have hbound : (2 : ℝ) ^ r ≤ ((1 : ℂ →L[ℂ] ℂ).quasinilpotentExtendedNorm 2 (1 : ℂ)).toReal := by
      simpa [ENNReal.toReal_pow] using ENNReal.toReal_mono hlt.ne hpow
    linarith
end Witnesses

end ContinuousLinearMap
