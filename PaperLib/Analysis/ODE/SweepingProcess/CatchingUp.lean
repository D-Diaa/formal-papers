/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SweepingProcess.Approximation
public import PaperLib.Analysis.ODE.SweepingProcess.Basic
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularSet.Projection

import PaperLib.Analysis.ODE.HilbertAC
import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Moreau Catching-Up Algorithm and Existence for Perturbed Sweeping Processes

Existence and uniqueness of Bochner absolutely continuous solutions to perturbed Moreau sweeping
processes $\dot{x}(t) \in -N^P(C(t); x(t)) + h(t)$ on $[0, L]$ ($0 < L$) in an arbitrary real
Hilbert space $H$ (without finite-dimensionality or separability assumptions), for normalized
$1$-Lipschitz moving uniformly $\rho$-prox-regular sets ($0 < \rho \le +\infty$) and essentially
bounded Bochner-integrable perturbations $h \in L^\infty([0, L]; H)$ (`ODE` namespace):

1. **Discrete Moreau catching-up scheme** (`ODE.catchingUpSeq`):
   for dyadic mesh step $\delta_k = L / 2^k$ small enough that $(M + 1)\delta_k < \rho$, recursive
   metric projection $u_{k, j+1} = \pi_{C(t_{j+1}^k)}(u_{k,j} + \delta_k h_{k,j})$ onto the
   uniformly $\rho$-prox-regular fibers $C(t_{j+1}^k)$ satisfies $u_{k,j} \in C(t_j^k)$, step
   increment bound $\|u_{k,j+1} - u_{k,j}\| \le (2M + 1)\delta_k$, and discrete proximal normal
   inclusion $h_{k,j} - \delta_k^{-1}(u_{k,j+1} - u_{k,j}) \in N^P(C(t_{j+1}^k); u_{k,j+1})$
   with residual norm at most $M + 1$.
2. **Piecewise affine interpolants and step-end approximations**:
   piecewise constant discrete velocities (`ODE.catchingUpVel`), their Bochner primitives
   (`ODE.catchingUpCurve`), right-endpoint time selectors (`ODE.catchingUpGridRight`), and step-end
   state approximations (`ODE.catchingUpStepEnd`), satisfying uniform $(2M + 1)$-Lipschitz bounds
   and almost-everywhere discrete normal inclusions on $[0, L]$.
3. **Uniform Cauchy convergence and viability**:
   two-level Grönwall energy comparison across dyadic meshes via uniform $\rho$-prox-regularity
   and $L^1$ convergence of dyadic cell averages yields uniform convergence $x_k \to x$ on $[0, L]$
   to a Bochner absolutely continuous curve with $x(0) = x_0$ and $x(t) \in C(t)$ everywhere on
   $[0, L]$.
4. **Weak $L^2$ velocity extraction and Mazur convex-combination limit**:
   sequential Banach–Alaoglu compactness in $L^2([0, L]; H)$ combined with Mazur's convex
   combination lemma (`ODE.exists_seq_convexCombo_tendsto_ae_of_tendsto_toWeakSpace`) passes to
   the limit in the uniform $\rho$-prox-regular normal inequality
   (`ODE.exists_sweepingSolOn_normalized_of_ae_norm_le`,
   `ODE.existsUnique_sweepingSolOn_normalized_of_ae_norm_le`,
   `ODE.exists_sweepingSolOn_const_convex_of_ae_norm_le`).

## Main declarations

* `ODE.catchingUpSeq`, `ODE.catchingUpSeq_def`, `ODE.catchingUpSeq_zero`,
  `ODE.catchingUpSeq_succ`: recursive Moreau catching-up scheme on level-`k` dyadic partitions.
* `ODE.catchingUpSeq_mem`, `ODE.norm_catchingUpSeq_succ_sub_le`,
  `ODE.sub_catchingUpSeq_succ_mem_proximalNormalCone`, `ODE.norm_sub_catchingUpSeq_succ_le`:
  viability, step-size bounds, and discrete proximal normal cone inclusions for catching-up
  iterates.
* `ODE.catchingUpVel`, `ODE.catchingUpCurve`, `ODE.catchingUpGridRight`, `ODE.catchingUpStepEnd`:
  piecewise affine catching-up interpolants and step-end approximations.
* `ODE.exists_sweepingSolOn_normalized_of_ae_norm_le`: existence of a perturbed sweeping process
  solution on `[0, L]` (`0 < L`) for a normalized $1$-Lipschitz moving uniformly $\rho$-prox-regular
  set and essentially bounded Bochner-integrable forcing in an arbitrary real Hilbert space.
* `ODE.existsUnique_sweepingSolOn_normalized_of_ae_norm_le`: existence and uniqueness on `[0, L]`.
* `ODE.exists_sweepingSolOn_const_convex_of_ae_norm_le`: existence for a fixed nonempty closed
  convex set and essentially bounded forcing.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace ODE

/-! ### 1. Discrete Moreau Catching-Up Scheme -/

section CatchingUpSeq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Recursive Moreau catching-up sequence on the level-`k` dyadic partition of `[0, L]` starting
from `x₀`: at step `j`, advances `u_j` by `dyadicStep 0 L k • h_{k,j}` (where `h_{k,j}` is the
cell average of `h` on `[dyadicGrid 0 L k j, dyadicGrid 0 L k (j + 1)]`) and projects onto
`C (dyadicGrid 0 L k (j + 1))`. -/
def catchingUpSeq (C : ℝ → Set H) (h : ℝ → H) (L : ℝ) (x₀ : H) (k : ℕ) : ℕ → H
  | 0 => x₀
  | j + 1 =>
    let u := catchingUpSeq C h L x₀ k j
    let hkj := (dyadicStep 0 L k)⁻¹ • ∫ s in dyadicGrid 0 L k j..dyadicGrid 0 L k (j + 1), h s
    Metric.nearestPointProj (C (dyadicGrid 0 L k (j + 1))) (u + dyadicStep 0 L k • hkj)

/-- Definitional unfolding of `ODE.catchingUpSeq`. -/
theorem catchingUpSeq_def (C : ℝ → Set H) (h : ℝ → H) (L : ℝ) (x₀ : H) (k : ℕ) :
    catchingUpSeq C h L x₀ k = fun
      | 0 => x₀
      | j + 1 =>
        let u := catchingUpSeq C h L x₀ k j
        let hkj := (dyadicStep 0 L k)⁻¹ •
          ∫ s in dyadicGrid 0 L k j..dyadicGrid 0 L k (j + 1), h s
        Metric.nearestPointProj (C (dyadicGrid 0 L k (j + 1))) (u + dyadicStep 0 L k • hkj) := by
  funext j
  cases j <;> rfl

/-- Initial value `catchingUpSeq C h L x₀ k 0 = x₀`. -/
@[simp]
theorem catchingUpSeq_zero (C : ℝ → Set H) (h : ℝ → H) (L : ℝ) (x₀ : H) (k : ℕ) :
    catchingUpSeq C h L x₀ k 0 = x₀ :=
  rfl

/-- Step recurrence for `ODE.catchingUpSeq`. -/
theorem catchingUpSeq_succ (C : ℝ → Set H) (h : ℝ → H) (L : ℝ) (x₀ : H) (k j : ℕ) :
    catchingUpSeq C h L x₀ k (j + 1) =
      Metric.nearestPointProj (C (dyadicGrid 0 L k (j + 1)))
        (catchingUpSeq C h L x₀ k j +
          dyadicStep 0 L k •
            ((dyadicStep 0 L k)⁻¹ •
              ∫ s in dyadicGrid 0 L k j..dyadicGrid 0 L k (j + 1), h s)) :=
  rfl

private lemma tendsto_dyadicStep_zero' (a b : ℝ) :
    Tendsto (dyadicStep a b) atTop (𝓝 0) := by
  have heq : dyadicStep a b = fun k : ℕ ↦ (b - a) * (2 : ℝ)⁻¹ ^ k := by
    ext k
    simp [dyadicStep_def, div_eq_mul_inv, inv_pow]
  have hpow : Tendsto (fun k : ℕ ↦ (b - a) * (2 : ℝ)⁻¹ ^ k) atTop (𝓝 ((b - a) * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [heq]
  simpa only [mul_zero] using hpow

private lemma exists_dyadicStep_mul_lt_of_pos {ρ : ℝ≥0∞} (hρ : 0 < ρ) (L M : ℝ) :
    ∃ N : ℕ, ∀ k ≥ N, ENNReal.ofReal ((M + 1) * dyadicStep 0 L k) < ρ := by
  by_cases htop : ρ = ⊤
  · subst htop
    exact ⟨0, fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  · have hρ_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
    have hlim : Tendsto (fun k ↦ (M + 1) * dyadicStep 0 L k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_dyadicStep_zero' 0 L).const_mul (M + 1)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ρ.toReal hρ_pos
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlt : (M + 1) * dyadicStep 0 L k < ρ.toReal := by
      have hk' := hN k hk
      rw [Real.dist_eq, sub_zero] at hk'
      exact (abs_lt.mp hk').2
    rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hlt

private lemma norm_cellAvg_le_of_ae_norm_le {h : ℝ → H} {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 L), ‖h t‖ ≤ M) {k j : ℕ} (hj : j < 2 ^ k) :
    ‖(dyadicStep 0 L k)⁻¹ • ∫ s in dyadicGrid 0 L k j..dyadicGrid 0 L k (j + 1), h s‖ ≤ M := by
  have hlt : dyadicGrid 0 L k j < dyadicGrid 0 L k (j + 1) :=
    dyadicGrid_strictMono hL k (Nat.lt_succ_self j)
  have hmem : dyadicGrid 0 L k (j + 1) ∈ Ioc (dyadicGrid 0 L k j) (dyadicGrid 0 L k (j + 1)) :=
    ⟨hlt, le_rfl⟩
  rw [← dyadicCellAvg_eq_on_cell hj hmem]
  exact norm_dyadicCellAvg_le_of_ae_norm_le hM hbound k _

private lemma catchingUpSeq_step_spec [CompleteSpace H] {C : ℝ → Set H} {ρ : ℝ≥0∞} {L M : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hC : IsSweepingMovingSet C (fun t ↦ t) ρ 0 L)
    {h : ℝ → H} (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 L), ‖h t‖ ≤ M)
    {k : ℕ} (hk : ENNReal.ofReal ((M + 1) * dyadicStep 0 L k) < ρ)
    {j : ℕ} (hj : j < 2 ^ k) {u : H} (hu : u ∈ C (dyadicGrid 0 L k j)) :
    let hkj := (dyadicStep 0 L k)⁻¹ • ∫ s in dyadicGrid 0 L k j..dyadicGrid 0 L k (j + 1), h s
    let u' := Metric.nearestPointProj (C (dyadicGrid 0 L k (j + 1))) (u + dyadicStep 0 L k • hkj)
    u' ∈ C (dyadicGrid 0 L k (j + 1)) ∧
      ‖u' - u‖ ≤ (2 * M + 1) * dyadicStep 0 L k ∧
      hkj - (dyadicStep 0 L k)⁻¹ • (u' - u) ∈
        PaperLib.Optimization.proximalNormalCone (C (dyadicGrid 0 L k (j + 1))) u' ∧
      ‖hkj - (dyadicStep 0 L k)⁻¹ • (u' - u)‖ ≤ M + 1 := by
  intro hkj u'
  let δ : ℝ := dyadicStep 0 L k
  have hδ_pos : 0 < δ := dyadicStep_pos hL k
  have ht_j : dyadicGrid 0 L k j ∈ Icc 0 L := dyadicGrid_mem_Icc hL.le hj.le
  have ht_j1 : dyadicGrid 0 L k (j + 1) ∈ Icc 0 L :=
    dyadicGrid_mem_Icc hL.le (Nat.succ_le_of_lt hj)
  have hhkj_norm : ‖hkj‖ ≤ M := norm_cellAvg_le_of_ae_norm_le hL hM hbound hj
  obtain ⟨y, hy_mem, hy_norm⟩ := hC.dist_le ht_j1 ht_j hu
  have hy_norm' : ‖u - y‖ ≤ δ := by
    refine hy_norm.trans_eq ?_
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (dyadicGrid_strictMono hL k (Nat.lt_succ_self j))),
      dyadicGrid_sub_dyadicGrid]
  let w : H := u + δ • hkj
  have hinf_le : Metric.infDist w (C (dyadicGrid 0 L k (j + 1))) ≤ (M + 1) * δ := by
    have h1 : Metric.infDist w (C (dyadicGrid 0 L k (j + 1))) ≤ dist w y :=
      Metric.infDist_le_dist_of_mem hy_mem
    rw [dist_eq_norm, show w - y = (u - y) + δ • hkj by dsimp [w]; abel] at h1
    calc Metric.infDist w (C (dyadicGrid 0 L k (j + 1)))
        ≤ ‖u - y‖ + ‖δ • hkj‖ := h1.trans (norm_add_le _ _)
      _ = ‖u - y‖ + δ * ‖hkj‖ := by rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
      _ ≤ δ + δ * M := add_le_add hy_norm' (mul_le_mul_of_nonneg_left hhkj_norm hδ_pos.le)
      _ = (M + 1) * δ := by ring
  have hinf_lt : ENNReal.ofReal (Metric.infDist w (C (dyadicGrid 0 L k (j + 1)))) < ρ :=
    (ENNReal.ofReal_le_ofReal hinf_le).trans_lt hk
  have hunp : w ∈ Metric.unpSet (C (dyadicGrid 0 L k (j + 1))) :=
    PaperLib.Optimization.IsUniformlyProxRegular.mem_unpSet_of_infDist_lt
      (hC.isUniformlyProxRegular ht_j1) (hC.nonempty ht_j1) hinf_lt
  have hu'_mem : u' ∈ C (dyadicGrid 0 L k (j + 1)) :=
    Metric.nearestPointProj_mem_of_mem_unpSet hunp
  have hwu'_norm : ‖w - u'‖ ≤ (M + 1) * δ := by
    rw [← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet hunp]
    exact hinf_le
  have hu'u_norm : ‖u' - u‖ ≤ (2 * M + 1) * δ := by
    calc ‖u' - u‖ = ‖(w - u) - (w - u')‖ := by congr 1; abel
      _ ≤ ‖w - u‖ + ‖w - u'‖ := norm_sub_le _ _
      _ = δ * ‖hkj‖ + ‖w - u'‖ := by
          rw [show w - u = δ • hkj by dsimp [w]; abel, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      _ ≤ δ * M + (M + 1) * δ :=
          add_le_add (mul_le_mul_of_nonneg_left hhkj_norm hδ_pos.le) hwu'_norm
      _ = (2 * M + 1) * δ := by ring
  have hcone_w :
      w - u' ∈ PaperLib.Optimization.proximalNormalCone (C (dyadicGrid 0 L k (j + 1))) u' :=
    PaperLib.Optimization.IsUniformlyProxRegular.sub_nearestPointProj_mem_proximalNormalCone
      (hC.isUniformlyProxRegular ht_j1) (hC.nonempty ht_j1) hinf_lt
  have hcone_eq : δ⁻¹ • (w - u') = hkj - δ⁻¹ • (u' - u) := by
    dsimp [w]
    rw [show u + δ • hkj - u' = δ • hkj - (u' - u) by abel, smul_sub,
      inv_smul_smul₀ hδ_pos.ne']
  have hcone : hkj - δ⁻¹ • (u' - u) ∈
      PaperLib.Optimization.proximalNormalCone (C (dyadicGrid 0 L k (j + 1))) u' := by
    rw [← hcone_eq]
    exact PaperLib.Optimization.smul_mem_proximalNormalCone (inv_nonneg.mpr hδ_pos.le) hcone_w
  have hcone_norm : ‖hkj - δ⁻¹ • (u' - u)‖ ≤ M + 1 := by
    rw [← hcone_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
    calc δ⁻¹ * ‖w - u'‖ ≤ δ⁻¹ * ((M + 1) * δ) :=
          mul_le_mul_of_nonneg_left hwu'_norm (inv_nonneg.mpr hδ_pos.le)
      _ = M + 1 := by field_simp [hδ_pos.ne']
  exact ⟨hu'_mem, hu'u_norm, hcone, hcone_norm⟩

/-- Viability of discrete catching-up iterates:
`catchingUpSeq C h L x₀ k j ∈ C (dyadicGrid 0 L k j)` for all `j ≤ 2 ^ k` whenever
`(M + 1) * dyadicStep 0 L k < ρ`. -/
theorem catchingUpSeq_mem [CompleteSpace H] {C : ℝ → Set H} {ρ : ℝ≥0∞} {L M : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hC : IsSweepingMovingSet C (fun t ↦ t) ρ 0 L)
    {h : ℝ → H} (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 L), ‖h t‖ ≤ M)
    {x₀ : H} (hx₀ : x₀ ∈ C 0)
    {k : ℕ} (hk : ENNReal.ofReal ((M + 1) * dyadicStep 0 L k) < ρ) :
    ∀ {j : ℕ}, j ≤ 2 ^ k → catchingUpSeq C h L x₀ k j ∈ C (dyadicGrid 0 L k j)
  | 0, _ => by simpa using hx₀
  | j + 1, hj =>
    (catchingUpSeq_step_spec hL hM hC hbound hk (Nat.lt_of_succ_le hj)
      (catchingUpSeq_mem hL hM hC hbound hx₀ hk (Nat.le_of_succ_le hj))).1

/-- Step-size norm bound `‖u_{k,j+1} - u_{k,j}‖ ≤ (2 * M + 1) * dyadicStep 0 L k` (`j < 2 ^ k`). -/
theorem norm_catchingUpSeq_succ_sub_le [CompleteSpace H] {C : ℝ → Set H} {ρ : ℝ≥0∞} {L M : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hC : IsSweepingMovingSet C (fun t ↦ t) ρ 0 L)
    {h : ℝ → H} (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 L), ‖h t‖ ≤ M)
    {x₀ : H} (hx₀ : x₀ ∈ C 0)
    {k : ℕ} (hk : ENNReal.ofReal ((M + 1) * dyadicStep 0 L k) < ρ)
    {j : ℕ} (hj : j < 2 ^ k) :
    ‖catchingUpSeq C h L x₀ k (j + 1) - catchingUpSeq C h L x₀ k j‖ ≤
      (2 * M + 1) * dyadicStep 0 L k :=
  (catchingUpSeq_step_spec hL hM hC hbound hk hj
    (catchingUpSeq_mem hL hM hC hbound hx₀ hk hj.le)).2.1

/-- Discrete proximal normal cone inclusion at step `j < 2 ^ k` for `ODE.catchingUpSeq`. -/
theorem sub_catchingUpSeq_succ_mem_proximalNormalCone [CompleteSpace H]
    {C : ℝ → Set H} {ρ : ℝ≥0∞} {L M : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hC : IsSweepingMovingSet C (fun t ↦ t) ρ 0 L)
    {h : ℝ → H} (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 L), ‖h t‖ ≤ M)
    {x₀ : H} (hx₀ : x₀ ∈ C 0)
    {k : ℕ} (hk : ENNReal.ofReal ((M + 1) * dyadicStep 0 L k) < ρ)
    {j : ℕ} (hj : j < 2 ^ k) :
    ((dyadicStep 0 L k)⁻¹ • ∫ s in dyadicGrid 0 L k j..dyadicGrid 0 L k (j + 1), h s) -
        (dyadicStep 0 L k)⁻¹ •
          (catchingUpSeq C h L x₀ k (j + 1) - catchingUpSeq C h L x₀ k j) ∈
      PaperLib.Optimization.proximalNormalCone (C (dyadicGrid 0 L k (j + 1)))
        (catchingUpSeq C h L x₀ k (j + 1)) :=
  (catchingUpSeq_step_spec hL hM hC hbound hk hj
    (catchingUpSeq_mem hL hM hC hbound hx₀ hk hj.le)).2.2.1

/-- Discrete proximal normal residual bound at step `j < 2 ^ k` for `ODE.catchingUpSeq`. -/
theorem norm_sub_catchingUpSeq_succ_le [CompleteSpace H]
    {C : ℝ → Set H} {ρ : ℝ≥0∞} {L M : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hC : IsSweepingMovingSet C (fun t ↦ t) ρ 0 L)
    {h : ℝ → H} (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 L), ‖h t‖ ≤ M)
    {x₀ : H} (hx₀ : x₀ ∈ C 0)
    {k : ℕ} (hk : ENNReal.ofReal ((M + 1) * dyadicStep 0 L k) < ρ)
    {j : ℕ} (hj : j < 2 ^ k) :
    ‖((dyadicStep 0 L k)⁻¹ • ∫ s in dyadicGrid 0 L k j..dyadicGrid 0 L k (j + 1), h s) -
        (dyadicStep 0 L k)⁻¹ •
          (catchingUpSeq C h L x₀ k (j + 1) - catchingUpSeq C h L x₀ k j)‖ ≤ M + 1 :=
  (catchingUpSeq_step_spec hL hM hC hbound hk hj
    (catchingUpSeq_mem hL hM hC hbound hx₀ hk hj.le)).2.2.2

end CatchingUpSeq

/-! ### 2. Continuous-Time Piecewise Interpolants and Step-End Approximations -/

section DiscreteCurves

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Piecewise constant velocity on `(0, L]` interpolating the discrete increments of
`ODE.catchingUpSeq C h L x₀ k`. -/
def catchingUpVel (C : ℝ → Set H) (h : ℝ → H) (L : ℝ) (x₀ : H) (k : ℕ) (t : ℝ) : H :=
  ∑ j ∈ Finset.range (2 ^ k),
    (Ioc (dyadicGrid 0 L k j) (dyadicGrid 0 L k (j + 1))).indicator
      (fun _ ↦ (dyadicStep 0 L k)⁻¹ •
        (catchingUpSeq C h L x₀ k (j + 1) - catchingUpSeq C h L x₀ k j)) t

/-- Piecewise affine catching-up trajectory `x_k(t) = x₀ + ∫ s in 0..t, catchingUpVel ... s`. -/
def catchingUpCurve (C : ℝ → Set H) (h : ℝ → H) (L : ℝ) (x₀ : H) (k : ℕ) (t : ℝ) : H :=
  x₀ + ∫ s in (0 : ℝ)..t, catchingUpVel C h L x₀ k s

/-- Right-endpoint time selector on `[0, L]`: maps `0` to `0` and each cell
`Ioc (dyadicGrid 0 L k j) (dyadicGrid 0 L k (j + 1))` to `dyadicGrid 0 L k (j + 1)`. -/
def catchingUpGridRight (L : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if t = 0 then 0
  else ∑ j ∈ Finset.range (2 ^ k),
    (Ioc (dyadicGrid 0 L k j) (dyadicGrid 0 L k (j + 1))).indicator
      (fun _ ↦ dyadicGrid 0 L k (j + 1)) t

/-- Step-end piecewise constant state approximation on `[0, L]`: maps `0` to `x₀` and each cell
`Ioc (dyadicGrid 0 L k j) (dyadicGrid 0 L k (j + 1))` to `catchingUpSeq C h L x₀ k (j + 1)`. -/
def catchingUpStepEnd (C : ℝ → Set H) (h : ℝ → H) (L : ℝ) (x₀ : H) (k : ℕ) (t : ℝ) : H :=
  if t = 0 then x₀
  else ∑ j ∈ Finset.range (2 ^ k),
    (Ioc (dyadicGrid 0 L k j) (dyadicGrid 0 L k (j + 1))).indicator
      (fun _ ↦ catchingUpSeq C h L x₀ k (j + 1)) t

private lemma pairwise_disjoint_dyadicCells (L : ℝ) (k : ℕ) :
    Pairwise (Disjoint on fun j ↦ Ioc (dyadicGrid 0 L k j) (dyadicGrid 0 L k (j + 1))) := by
  intro i j hij
  rcases le_or_gt 0 L with hL | hL
  · wlog hlt : i < j generalizing i j
    · exact (this hij.symm ((Nat.lt_or_gt_of_ne hij).resolve_left hlt)).symm
    exact Set.Ioc_disjoint_Ioc_of_le (dyadicGrid_monotone hL k hlt)
  · have hstep : dyadicStep 0 L k < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hL) (by positivity)
    have hempty : Ioc (dyadicGrid 0 L k i) (dyadicGrid 0 L k (i + 1)) = ∅ :=
      Ioc_eq_empty (not_lt.mpr (by rw [dyadicGrid_succ]; linarith))
    change Disjoint (Ioc (dyadicGrid 0 L k i) (dyadicGrid 0 L k (i + 1))) _
    rw [hempty]
    exact disjoint_bot_left

private lemma exists_mem_dyadicCell {L t : ℝ} {k : ℕ} (ht : t ∈ Ioc 0 L) :
    ∃ j < 2 ^ k, t ∈ Ioc (dyadicGrid 0 L k j) (dyadicGrid 0 L k (j + 1)) := by
  classical
  let S : Finset ℕ := (Finset.range (2 ^ k)).filter (fun j ↦ t ≤ dyadicGrid 0 L k (j + 1))
  have hpow_pos : 0 < 2 ^ k := by positivity
  have hlast : 2 ^ k - 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.sub_lt hpow_pos one_pos, ?_⟩
    rw [Nat.sub_add_cancel hpow_pos, dyadicGrid_two_pow]
    exact ht.2
  let j : ℕ := S.min' ⟨2 ^ k - 1, hlast⟩
  have hj_mem : j ∈ S := Finset.min'_mem S ⟨2 ^ k - 1, hlast⟩
  rw [Finset.mem_filter, Finset.mem_range] at hj_mem
  refine ⟨j, hj_mem.1, ?_, hj_mem.2⟩
  by_cases hj0 : j = 0
  · rw [hj0, dyadicGrid_zero]
    exact ht.1
  · have hpred_lt : j - 1 < j := Nat.sub_lt (Nat.pos_of_ne_zero hj0) one_pos
    have hpred_not : j - 1 ∉ S := fun hm ↦ not_le_of_gt hpred_lt (Finset.min'_le S (j - 1) hm)
    rw [Finset.mem_filter, Finset.mem_range, not_and] at hpred_not
    have hlt := lt_of_not_ge (hpred_not (hpred_lt.trans hj_mem.1))
    rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] at hlt

private lemma catchingUpVel_eq_on_cell (C : ℝ → Set H) (h : ℝ → H) (L : ℝ) (x₀ : H)
    {k j : ℕ} (hj : j < 2 ^ k) {t : ℝ}
    (ht : t ∈ Ioc (dyadicGrid 0 L k j) (dyadicGrid 0 L k (j + 1))) :
    catchingUpVel C h L x₀ k t =
      (dyadicStep 0 L k)⁻¹ •
        (catchingUpSeq C h L x₀ k (j + 1) - catchingUpSeq C h L x₀ k j) := by
  rw [catchingUpVel, Finset.sum_eq_single j]
  · simp [ht]
  · intro i _ hij
    exact Set.indicator_of_notMem
      (Set.disjoint_right.mp (pairwise_disjoint_dyadicCells L k hij) ht) _
  · intro hj'
    exact False.elim (hj' (Finset.mem_range.mpr hj))

private lemma catchingUpGridRight_eq_on_cell {L t : ℝ} (hL : 0 < L) {k j : ℕ} (hj : j < 2 ^ k)
    (ht : t ∈ Ioc (dyadicGrid 0 L k j) (dyadicGrid 0 L k (j + 1))) :
    catchingUpGridRight L k t = dyadicGrid 0 L k (j + 1) := by
  have ht0 : t ≠ 0 := ((dyadicGrid_mem_Icc hL.le hj.le).1.trans_lt ht.1).ne'
  rw [catchingUpGridRight, ite_eq_right ht0, Finset.sum_eq_single j]
  · simp [ht]
  · intro i _ hij
    exact Set.indicator_of_notMem
      (Set.disjoint_right.mp (pairwise_disjoint_dyadicCells L k hij) ht) _
  · intro hj'
    exact False.elim (hj' (Finset.mem_range.mpr hj))

private lemma catchingUpStepEnd_eq_on_cell (C : ℝ → Set H) (h : ℝ → H) {L t : ℝ} (hL : 0 < L)
    (x₀ : H) {k j : ℕ} (hj : j < 2 ^ k)
    (ht : t ∈ Ioc (dyadicGrid 0 L k j) (dyadicGrid 0 L k (j + 1))) :
    catchingUpStepEnd C h L x₀ k t = catchingUpSeq C h L x₀ k (j + 1) := by
  have ht0 : t ≠ 0 := ((dyadicGrid_mem_Icc hL.le hj.le).1.trans_lt ht.1).ne'
  rw [catchingUpStepEnd, ite_eq_right ht0, Finset.sum_eq_single j]
  · simp [ht]
  · intro i _ hij
    exact Set.indicator_of_notMem
      (Set.disjoint_right.mp (pairwise_disjoint_dyadicCells L k hij) ht) _
  · intro hj'
    exact False.elim (hj' (Finset.mem_range.mpr hj))

private lemma catchingUpVel_aestronglyMeasurable (C : ℝ → Set H) (h : ℝ → H) (L : ℝ) (x₀ : H)
    (k : ℕ) {μ : Measure ℝ} :
    AEStronglyMeasurable (catchingUpVel C h L x₀ k) μ := by
  rw [show catchingUpVel C h L x₀ k = fun t ↦ ∑ j ∈ Finset.range (2 ^ k),
      (Ioc (dyadicGrid 0 L k j) (dyadicGrid 0 L k (j + 1))).indicator
        (fun _ ↦ (dyadicStep 0 L k)⁻¹ •
          (catchingUpSeq C h L x₀ k (j + 1) - catchingUpSeq C h L x₀ k j)) t from rfl]
  exact Finset.aestronglyMeasurable_fun_sum _ fun _ _ ↦
    aestronglyMeasurable_const.indicator measurableSet_Ioc

private lemma catchingUpVel_integrable (C : ℝ → Set H) (h : ℝ → H) (L : ℝ) (x₀ : H) (k : ℕ) :
    Integrable (catchingUpVel C h L x₀ k) volume := by
  rw [show catchingUpVel C h L x₀ k = fun t ↦ ∑ j ∈ Finset.range (2 ^ k),
      (Ioc (dyadicGrid 0 L k j) (dyadicGrid 0 L k (j + 1))).indicator
        (fun _ ↦ (dyadicStep 0 L k)⁻¹ •
          (catchingUpSeq C h L x₀ k (j + 1) - catchingUpSeq C h L x₀ k j)) t from rfl]
  refine integrable_finsetSum _ fun j _ ↦ ?_
  let c : H := (dyadicStep 0 L k)⁻¹ •
    (catchingUpSeq C h L x₀ k (j + 1) - catchingUpSeq C h L x₀ k j)
  exact (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (s := Ioc (dyadicGrid 0 L k j) (dyadicGrid 0 L k (j + 1))) (C := c)
      (hs := measure_Ioc_lt_top.ne))

private lemma catchingUpVel_intervalIntegrable (C : ℝ → Set H) (h : ℝ → H) (L : ℝ) (x₀ : H)
    (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (catchingUpVel C h L x₀ k) volume a b :=
  (catchingUpVel_integrable C h L x₀ k).intervalIntegrable

private lemma norm_catchingUpVel_le [CompleteSpace H] {C : ℝ → Set H} {ρ : ℝ≥0∞} {L M : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hC : IsSweepingMovingSet C (fun t ↦ t) ρ 0 L)
    {h : ℝ → H} (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 L), ‖h t‖ ≤ M)
    {x₀ : H} (hx₀ : x₀ ∈ C 0)
    {k : ℕ} (hk : ENNReal.ofReal ((M + 1) * dyadicStep 0 L k) < ρ) (t : ℝ) :
    ‖catchingUpVel C h L x₀ k t‖ ≤ 2 * M + 1 := by
  by_cases ht : t ∈ Ioc 0 L
  · obtain ⟨j, hj, htj⟩ := exists_mem_dyadicCell ht
    have hδ_pos : 0 < dyadicStep 0 L k := dyadicStep_pos hL k
    rw [catchingUpVel_eq_on_cell C h L x₀ hj htj, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
    calc (dyadicStep 0 L k)⁻¹ *
          ‖catchingUpSeq C h L x₀ k (j + 1) - catchingUpSeq C h L x₀ k j‖
        ≤ (dyadicStep 0 L k)⁻¹ * ((2 * M + 1) * dyadicStep 0 L k) :=
          mul_le_mul_of_nonneg_left (norm_catchingUpSeq_succ_sub_le hL hM hC hbound hx₀ hk hj)
            (inv_nonneg.mpr hδ_pos.le)
      _ = 2 * M + 1 := by field_simp [hδ_pos.ne']
  · have hzero : catchingUpVel C h L x₀ k t = 0 := by
      rw [catchingUpVel]
      refine Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem ?_ _
      exact fun htj ↦ ht (Ioc_dyadicGrid_subset_Ioc (Finset.mem_range.mp hj) htj)
    rw [hzero, norm_zero]
    positivity

private lemma catchingUpCurve_zero (C : ℝ → Set H) (h : ℝ → H) (L : ℝ) (x₀ : H) (k : ℕ) :
    catchingUpCurve C h L x₀ k 0 = x₀ := by
  simp [catchingUpCurve]

private lemma catchingUpCurve_dyadicGrid [CompleteSpace H] (C : ℝ → Set H) (h : ℝ → H)
    {L : ℝ} (hL : 0 < L) (x₀ : H) (k : ℕ) :
    ∀ {j : ℕ}, j ≤ 2 ^ k → catchingUpCurve C h L x₀ k (dyadicGrid 0 L k j) =
      catchingUpSeq C h L x₀ k j
  | 0, _ => by simp [catchingUpCurve]
  | j + 1, hj => by
    have hj_lt : j < 2 ^ k := Nat.lt_of_succ_le hj
    have ih := catchingUpCurve_dyadicGrid C h hL x₀ k hj_lt.le
    have huv : dyadicGrid 0 L k j ≤ dyadicGrid 0 L k (j + 1) :=
      (dyadicGrid_strictMono hL k (Nat.lt_succ_self j)).le
    have hδ_pos : 0 < dyadicStep 0 L k := dyadicStep_pos hL k
    have hcell :
        ∫ s in dyadicGrid 0 L k j..dyadicGrid 0 L k (j + 1), catchingUpVel C h L x₀ k s =
          catchingUpSeq C h L x₀ k (j + 1) - catchingUpSeq C h L x₀ k j := by
      rw [intervalIntegral.integral_of_le huv]
      have hcongr :
          ∫ s in Ioc (dyadicGrid 0 L k j) (dyadicGrid 0 L k (j + 1)),
            catchingUpVel C h L x₀ k s =
          ∫ _ in Ioc (dyadicGrid 0 L k j) (dyadicGrid 0 L k (j + 1)),
            (dyadicStep 0 L k)⁻¹ •
              (catchingUpSeq C h L x₀ k (j + 1) - catchingUpSeq C h L x₀ k j) :=
        setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦
          catchingUpVel_eq_on_cell C h L x₀ hj_lt hs
      rw [hcongr, setIntegral_const, Real.volume_real_Ioc_of_le huv,
        dyadicGrid_sub_dyadicGrid, smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]
    dsimp only [catchingUpCurve] at ih ⊢
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (catchingUpVel_intervalIntegrable C h L x₀ k _ _)
      (catchingUpVel_intervalIntegrable C h L x₀ k _ _),
      ← add_assoc, ih, hcell, add_sub_cancel]

private lemma catchingUpCurve_ac (C : ℝ → Set H) (h : ℝ → H) (L : ℝ) (x₀ : H) (k : ℕ) :
    IsAbsolutelyContinuousOn (catchingUpCurve C h L x₀ k) 0 L :=
  ⟨catchingUpVel C h L x₀ k, catchingUpVel_intervalIntegrable C h L x₀ k 0 L,
    fun _ _ ↦ by simp [catchingUpCurve]⟩

private lemma catchingUpCurve_lipschitzOnWith [CompleteSpace H] {C : ℝ → Set H} {ρ : ℝ≥0∞}
    {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (hC : IsSweepingMovingSet C (fun t ↦ t) ρ 0 L)
    {h : ℝ → H} (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 L), ‖h t‖ ≤ M)
    {x₀ : H} (hx₀ : x₀ ∈ C 0)
    {k : ℕ} (hk : ENNReal.ofReal ((M + 1) * dyadicStep 0 L k) < ρ) :
    LipschitzOnWith ⟨2 * M + 1, by positivity⟩ (catchingUpCurve C h L x₀ k) (Icc 0 L) :=
  IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le
    (catchingUpVel_intervalIntegrable C h L x₀ k 0 L) (fun _ _ ↦ by simp [catchingUpCurve])
    (Eventually.of_forall fun t ↦ norm_catchingUpVel_le hL hM hC hbound hx₀ hk t)

private lemma catchingUpGridRight_mem_Icc {L : ℝ} (hL : 0 < L) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 L) :
    catchingUpGridRight L k t ∈ Icc 0 L := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp [catchingUpGridRight, hL.le]
  · obtain ⟨j, hj, htj⟩ := exists_mem_dyadicCell ⟨ht0, ht.2⟩
    rw [catchingUpGridRight_eq_on_cell hL hj htj]
    exact dyadicGrid_mem_Icc hL.le (Nat.succ_le_of_lt hj)

private lemma abs_catchingUpGridRight_sub_le {L : ℝ} (hL : 0 < L) (k : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 L) :
    |catchingUpGridRight L k t - t| ≤ dyadicStep 0 L k := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp [catchingUpGridRight, dyadicStep_nonneg hL.le k]
  · obtain ⟨j, hj, htj⟩ := exists_mem_dyadicCell ⟨ht0, ht.2⟩
    rw [catchingUpGridRight_eq_on_cell hL hj htj, abs_of_nonneg (sub_nonneg.mpr htj.2)]
    linarith [htj.1, dyadicGrid_sub_dyadicGrid 0 L k j]

private lemma catchingUpStepEnd_mem [CompleteSpace H] {C : ℝ → Set H} {ρ : ℝ≥0∞} {L M : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hC : IsSweepingMovingSet C (fun t ↦ t) ρ 0 L)
    {h : ℝ → H} (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 L), ‖h t‖ ≤ M)
    {x₀ : H} (hx₀ : x₀ ∈ C 0)
    {k : ℕ} (hk : ENNReal.ofReal ((M + 1) * dyadicStep 0 L k) < ρ)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    catchingUpStepEnd C h L x₀ k t ∈ C (catchingUpGridRight L k t) := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · simpa [catchingUpStepEnd, catchingUpGridRight] using hx₀
  · obtain ⟨j, hj, htj⟩ := exists_mem_dyadicCell ⟨ht0, ht.2⟩
    rw [catchingUpStepEnd_eq_on_cell C h hL x₀ hj htj, catchingUpGridRight_eq_on_cell hL hj htj]
    exact catchingUpSeq_mem hL hM hC hbound hx₀ hk (Nat.succ_le_of_lt hj)

private lemma norm_catchingUpCurve_sub_stepEnd_le [CompleteSpace H] {C : ℝ → Set H} {ρ : ℝ≥0∞}
    {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (hC : IsSweepingMovingSet C (fun t ↦ t) ρ 0 L)
    {h : ℝ → H} (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 L), ‖h t‖ ≤ M)
    {x₀ : H} (hx₀ : x₀ ∈ C 0)
    {k : ℕ} (hk : ENNReal.ofReal ((M + 1) * dyadicStep 0 L k) < ρ)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    ‖catchingUpCurve C h L x₀ k t - catchingUpStepEnd C h L x₀ k t‖ ≤
      (2 * M + 1) * dyadicStep 0 L k := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp [catchingUpCurve, catchingUpStepEnd, mul_nonneg (by positivity : 0 ≤ 2 * M + 1)
      (dyadicStep_nonneg hL.le k)]
  · obtain ⟨j, hj, htj⟩ := exists_mem_dyadicCell ⟨ht0, ht.2⟩
    rw [catchingUpStepEnd_eq_on_cell C h hL x₀ hj htj,
      ← catchingUpCurve_dyadicGrid C h hL x₀ k (Nat.succ_le_of_lt hj), norm_sub_rev]
    dsimp only [catchingUpCurve]
    rw [add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left
        (catchingUpVel_intervalIntegrable C h L x₀ k _ _)
        (catchingUpVel_intervalIntegrable C h L x₀ k _ _)]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M + 1)
      (f := catchingUpVel C h L x₀ k) (a := t) (b := dyadicGrid 0 L k (j + 1))
      fun s _ ↦ norm_catchingUpVel_le hL hM hC hbound hx₀ hk s
    rw [abs_of_nonneg (sub_nonneg.mpr htj.2)] at hint
    refine hint.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [htj.1, dyadicGrid_sub_dyadicGrid 0 L k j]

private lemma ae_catchingUpCurve_deriv_spec [CompleteSpace H] {C : ℝ → Set H} {ρ : ℝ≥0∞}
    {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (hC : IsSweepingMovingSet C (fun t ↦ t) ρ 0 L)
    {h : ℝ → H} (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 L), ‖h t‖ ≤ M)
    {x₀ : H} (hx₀ : x₀ ∈ C 0)
    {k : ℕ} (hk : ENNReal.ofReal ((M + 1) * dyadicStep 0 L k) < ρ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 L),
      HasDerivAt (catchingUpCurve C h L x₀ k) (catchingUpVel C h L x₀ k t) t ∧
      deriv (catchingUpCurve C h L x₀ k) t = catchingUpVel C h L x₀ k t ∧
      dyadicCellAvg h 0 L k t - catchingUpVel C h L x₀ k t ∈
        PaperLib.Optimization.proximalNormalCone (C (catchingUpGridRight L k t))
          (catchingUpStepEnd C h L x₀ k t) ∧
      ‖dyadicCellAvg h 0 L k t - catchingUpVel C h L x₀ k t‖ ≤ M + 1 := by
  have hae_deriv := IsAbsolutelyContinuousOn.ae_hasDerivAt hL.le
    (catchingUpVel_intervalIntegrable C h L x₀ k 0 L)
    (γ := catchingUpCurve C h L x₀ k) (fun _ _ ↦ by simp [catchingUpCurve])
  have hae_ioc : ∀ᵐ t ∂volume.restrict (Icc 0 L), t ∈ Ioc 0 L := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [hae_deriv, hae_ioc] with t hdt ht
  obtain ⟨j, hj, htj⟩ := exists_mem_dyadicCell ht
  refine ⟨hdt, hdt.deriv, ?_, ?_⟩
  · rw [dyadicCellAvg_eq_on_cell hj htj, catchingUpVel_eq_on_cell C h L x₀ hj htj,
      catchingUpGridRight_eq_on_cell hL hj htj, catchingUpStepEnd_eq_on_cell C h hL x₀ hj htj]
    exact sub_catchingUpSeq_succ_mem_proximalNormalCone hL hM hC hbound hx₀ hk hj
  · rw [dyadicCellAvg_eq_on_cell hj htj, catchingUpVel_eq_on_cell C h L x₀ hj htj]
    exact norm_sub_catchingUpSeq_succ_le hL hM hC hbound hx₀ hk hj

end DiscreteCurves

/-! ### 3. Uniform Cauchy Estimate and Limit Curve Construction -/

section UniformCauchyAndLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma isAbsolutelyContinuousOn_sub' {γ₁ γ₂ : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (h₁ : IsAbsolutelyContinuousOn γ₁ a b) (h₂ : IsAbsolutelyContinuousOn γ₂ a b) :
    IsAbsolutelyContinuousOn (fun s ↦ γ₁ s - γ₂ s) a b := by
  obtain ⟨v₁, hv₁, hrep₁⟩ := h₁
  obtain ⟨v₂, hv₂, hrep₂⟩ := h₂
  refine ⟨fun s ↦ v₁ s - v₂ s, hv₁.sub hv₂, fun t ht ↦ ?_⟩
  dsimp only
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  rw [hrep₁ t ht, hrep₂ t ht,
    intervalIntegral.integral_sub (hv₁.mono_set hsub) (hv₂.mono_set hsub)]
  abel

private lemma ae_deriv_half_norm_sq' {γ : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsAbsolutelyContinuousOn γ a b) :
    ∀ᵐ s ∂volume.restrict (Icc a b),
      deriv (fun u ↦ (1 / 2 : ℝ) * ‖γ u‖ ^ 2) s = ⟪γ s, deriv γ s⟫_ℝ := by
  obtain ⟨v, hv, hrep⟩ := hγ
  filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv hrep] with s hds
  have hsq : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖γ u‖ ^ 2)
      ((1 / 2 : ℝ) * (2 * ⟪γ s, v s⟫_ℝ)) s :=
    (hds.norm_sq).const_mul (1 / 2 : ℝ)
  rw [hsq.deriv, hds.deriv]
  ring

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma isAbsolutelyContinuousOn_half_norm_sq_of_lipschitzOnWith' {γ : ℝ → H} {a b : ℝ}
    (hab : a ≤ b) {K : ℝ≥0} (hγ : LipschitzOnWith K γ (Icc a b)) :
    IsAbsolutelyContinuousOn (fun u ↦ (1 / 2 : ℝ) * ‖γ u‖ ^ 2) a b := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hγ.continuousOn
  have hB_nn : 0 ≤ B := (norm_nonneg (γ a)).trans (hB a ⟨le_rfl, hab⟩)
  let L₀ : ℝ≥0 := ⟨(B + 1) * K, by positivity⟩
  have hlip : LipschitzOnWith L₀ (fun u ↦ (1 / 2 : ℝ) * ‖γ u‖ ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine LipschitzOnWith.of_dist_le_mul fun u hu w hw ↦ ?_
    rw [Real.dist_eq,
      show (1 / 2 : ℝ) * ‖γ u‖ ^ 2 - (1 / 2 : ℝ) * ‖γ w‖ ^ 2 =
        (1 / 2 : ℝ) * (‖γ u‖ + ‖γ w‖) * (‖γ u‖ - ‖γ w‖) by ring,
      abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (by positivity : 0 ≤ ‖γ u‖ + ‖γ w‖)]
    have h1 : (1 / 2 : ℝ) * (‖γ u‖ + ‖γ w‖) ≤ B + 1 := by linarith [hB u hu, hB w hw]
    have h2 : |‖γ u‖ - ‖γ w‖| ≤ K * dist u w :=
      (abs_norm_sub_norm_le _ _).trans (by rw [← dist_eq_norm]; exact hγ.dist_le_mul u hu w hw)
    calc (1 / 2 : ℝ) * (‖γ u‖ + ‖γ w‖) * |‖γ u‖ - ‖γ w‖|
        ≤ (B + 1) * (K * dist u w) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (L₀ : ℝ) * dist u w := by
        change (B + 1) * (K * dist u w) = ((B + 1) * K) * dist u w
        ring
  have haci := hlip.absolutelyContinuousOnInterval
  exact ⟨deriv (fun u ↦ (1 / 2 : ℝ) * ‖γ u‖ ^ 2), haci.intervalIntegrable_deriv,
    fun t ht ↦ by
      have hsub : uIcc a t ⊆ uIcc a b := by
        rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
      rw [(haci.mono hsub).integral_deriv_eq_sub, add_sub_cancel]⟩

private lemma half_norm_sq_catchingUpCurve_sub_le {C : ℝ → Set H} {ρ : ℝ≥0∞} {L M : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hC : IsSweepingMovingSet C (fun t ↦ t) ρ 0 L)
    {h : ℝ → H} (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 L), ‖h t‖ ≤ M)
    {x₀ : H} (hx₀ : x₀ ∈ C 0)
    {k m : ℕ} (hk : ENNReal.ofReal ((M + 1) * dyadicStep 0 L k) < ρ)
    (hm : ENNReal.ofReal ((M + 1) * dyadicStep 0 L m) < ρ)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    let r : ℝ := (M + 1) * (ρ⁻¹).toReal
    let E : ℝ := (2 * M + 2) * (dyadicStep 0 L k + dyadicStep 0 L m)
    let Bx : ℝ := 2 * (2 * M + 1) * L
    (1 / 2 : ℝ) * ‖catchingUpCurve C h L x₀ k t - catchingUpCurve C h L x₀ m t‖ ^ 2 ≤
      Real.exp (4 * r * L) *
        (L * (2 * r * E ^ 2 + 2 * (M + 1) * E) +
          Bx * ∫ s in (0 : ℝ)..L, ‖dyadicCellAvg h 0 L k s - dyadicCellAvg h 0 L m s‖) := by
  intro r E Bx
  let xk := catchingUpCurve C h L x₀ k
  let xm := catchingUpCurve C h L x₀ m
  let hk_avg := dyadicCellAvg h 0 L k
  let hm_avg := dyadicCellAvg h 0 L m
  let θk := catchingUpGridRight L k
  let θm := catchingUpGridRight L m
  let yk := catchingUpStepEnd C h L x₀ k
  let ym := catchingUpStepEnd C h L x₀ m
  let ϑ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖xk s - xm s‖ ^ 2
  let ε : ℝ → ℝ := fun s ↦ 2 * r * E ^ 2 + 2 * (M + 1) * E + Bx * ‖hk_avg s - hm_avg s‖
  have hr_nn : 0 ≤ r := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hE_nn : 0 ≤ E := mul_nonneg (by positivity)
    (add_nonneg (dyadicStep_nonneg hL.le k) (dyadicStep_nonneg hL.le m))
  have hxk_lip := catchingUpCurve_lipschitzOnWith hL hM hC hbound hx₀ hk
  have hxm_lip := catchingUpCurve_lipschitzOnWith hL hM hC hbound hx₀ hm
  have hdiff_ac : IsAbsolutelyContinuousOn (fun s ↦ xk s - xm s) 0 L :=
    isAbsolutelyContinuousOn_sub' hL.le (catchingUpCurve_ac C h L x₀ k)
      (catchingUpCurve_ac C h L x₀ m)
  have hϑ_ac : IsAbsolutelyContinuousOn ϑ 0 L :=
    isAbsolutelyContinuousOn_half_norm_sq_of_lipschitzOnWith' hL.le (hxk_lip.sub hxm_lip)
  have hBx_bound : ∀ s ∈ Icc 0 L, ‖xk s - xm s‖ ≤ Bx := fun s hs ↦ by
    have h1 : ‖xk s - x₀‖ ≤ (2 * M + 1) * L := by
      rw [← catchingUpCurve_zero C h L x₀ k, ← dist_eq_norm]
      refine (hxk_lip.dist_le_mul s hs 0 ⟨le_rfl, hL.le⟩).trans ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_left hs.2 (by positivity : (0 : ℝ) ≤ 2 * M + 1)
    have h2 : ‖xm s - x₀‖ ≤ (2 * M + 1) * L := by
      rw [← catchingUpCurve_zero C h L x₀ m, ← dist_eq_norm]
      refine (hxm_lip.dist_le_mul s hs 0 ⟨le_rfl, hL.le⟩).trans ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_left hs.2 (by positivity : (0 : ℝ) ≤ 2 * M + 1)
    calc ‖xk s - xm s‖ ≤ ‖xk s - x₀‖ + ‖x₀ - xm s‖ :=
          norm_sub_le_norm_sub_add_norm_sub (xk s) x₀ (xm s)
      _ = ‖xk s - x₀‖ + ‖xm s - x₀‖ := by rw [norm_sub_rev x₀ (xm s)]
      _ ≤ (2 * M + 1) * L + (2 * M + 1) * L := add_le_add h1 h2
      _ = Bx := by dsimp [Bx]; ring
  have hϑ_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 L), deriv ϑ s ≤ ε s + (4 * r) * ϑ s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_deriv_half_norm_sq' hL.le hdiff_ac,
      ae_catchingUpCurve_deriv_spec hL hM hC hbound hx₀ hk,
      ae_catchingUpCurve_deriv_spec hL hM hC hbound hx₀ hm] with s hs hd_sq hsk hsm
    obtain ⟨hdxk, hderiv_k, hζk_cone, hζk_norm⟩ := hsk
    obtain ⟨hdxm, hderiv_m, hζm_cone, hζm_norm⟩ := hsm
    rw [hd_sq]
    have hsub_d : deriv (fun u ↦ xk u - xm u) s = deriv xk s - deriv xm s := by
      dsimp only [xk, xm]
      rw [hdxk.deriv, hdxm.deriv]
      exact (hdxk.sub hdxm).deriv
    rw [hsub_d]
    let ζk : H := hk_avg s - deriv xk s
    let ζm : H := hm_avg s - deriv xm s
    have hζk_cone' : ζk ∈ PaperLib.Optimization.proximalNormalCone (C (θk s)) (yk s) := by
      dsimp only [ζk, hk_avg, xk, θk, yk]; rwa [hderiv_k]
    have hζm_cone' : ζm ∈ PaperLib.Optimization.proximalNormalCone (C (θm s)) (ym s) := by
      dsimp only [ζm, hm_avg, xm, θm, ym]; rwa [hderiv_m]
    have hζk_norm' : ‖ζk‖ ≤ M + 1 := by dsimp only [ζk, hk_avg, xk]; rwa [hderiv_k]
    have hζm_norm' : ‖ζm‖ ≤ M + 1 := by dsimp only [ζm, hm_avg, xm]; rwa [hderiv_m]
    have hθ_dist : |θk s - θm s| ≤ dyadicStep 0 L k + dyadicStep 0 L m :=
      (abs_sub_le (θk s) s (θm s)).trans (by
        rw [abs_sub_comm s (θm s)]
        exact add_le_add (abs_catchingUpGridRight_sub_le hL k hs)
          (abs_catchingUpGridRight_sub_le hL m hs))
    have hcross (a b : ℕ) (ha : ENNReal.ofReal ((M + 1) * dyadicStep 0 L a) < ρ)
        (hb : ENNReal.ofReal ((M + 1) * dyadicStep 0 L b) < ρ)
        (hab_sum : dyadicStep 0 L a + dyadicStep 0 L b = dyadicStep 0 L k + dyadicStep 0 L m)
        (ζa : H) (hζa_cone : ζa ∈ PaperLib.Optimization.proximalNormalCone
          (C (catchingUpGridRight L a s)) (catchingUpStepEnd C h L x₀ a s))
        (hζa_norm : ‖ζa‖ ≤ M + 1)
        (hθ_ab : |catchingUpGridRight L b s - catchingUpGridRight L a s| ≤
          dyadicStep 0 L k + dyadicStep 0 L m) :
        ⟪ζa, catchingUpCurve C h L x₀ b s - catchingUpCurve C h L x₀ a s⟫_ℝ ≤
          r * ‖catchingUpCurve C h L x₀ a s - catchingUpCurve C h L x₀ b s‖ ^ 2 +
            r * E ^ 2 + (M + 1) * E := by
      let xa := catchingUpCurve C h L x₀ a
      let xb := catchingUpCurve C h L x₀ b
      let ya := catchingUpStepEnd C h L x₀ a s
      let yb := catchingUpStepEnd C h L x₀ b s
      obtain ⟨z, hz_mem, hz_norm⟩ := hC.dist_le (catchingUpGridRight_mem_Icc hL a hs)
        (catchingUpGridRight_mem_Icc hL b hs)
        (catchingUpStepEnd_mem hL hM hC hbound hx₀ hb hs)
      have hzy_b : ‖z - yb‖ ≤ dyadicStep 0 L k + dyadicStep 0 L m := by
        rw [norm_sub_rev]; exact hz_norm.trans hθ_ab
      have herr_norm : ‖(xb s - xa s) - (z - ya)‖ ≤ E := by
        rw [show (xb s - xa s) - (z - ya) = (xb s - yb) + (yb - z) + (ya - xa s) by abel]
        calc ‖(xb s - yb) + (yb - z) + (ya - xa s)‖
            ≤ ‖(xb s - yb) + (yb - z)‖ + ‖ya - xa s‖ := norm_add_le _ _
          _ ≤ (‖xb s - yb‖ + ‖yb - z‖) + ‖ya - xa s‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ((2 * M + 1) * dyadicStep 0 L b + (dyadicStep 0 L k + dyadicStep 0 L m)) +
                (2 * M + 1) * dyadicStep 0 L a := by
              rw [norm_sub_rev yb z, norm_sub_rev ya (xa s)]
              exact add_le_add
                (add_le_add (norm_catchingUpCurve_sub_stepEnd_le hL hM hC hbound hx₀ hb hs) hzy_b)
                (norm_catchingUpCurve_sub_stepEnd_le hL hM hC hbound hx₀ ha hs)
          _ = E := by
              dsimp [E]
              calc (2 * M + 1) * dyadicStep 0 L b + (dyadicStep 0 L k + dyadicStep 0 L m) +
                    (2 * M + 1) * dyadicStep 0 L a
                  = (2 * M + 1) * (dyadicStep 0 L a + dyadicStep 0 L b) +
                      (dyadicStep 0 L k + dyadicStep 0 L m) := by ring
                _ = (2 * M + 1) * (dyadicStep 0 L k + dyadicStep 0 L m) +
                      (dyadicStep 0 L k + dyadicStep 0 L m) := by rw [hab_sum]
                _ = (2 * M + 2) * (dyadicStep 0 L k + dyadicStep 0 L m) := by ring
      have hprox := (hC.isUniformlyProxRegular (catchingUpGridRight_mem_Icc hL a hs)).inner_le
        (catchingUpStepEnd_mem hL hM hC hbound hx₀ ha hs) hζa_cone hz_mem
      have hzya_norm : ‖z - ya‖ ≤ ‖xa s - xb s‖ + E := by
        calc ‖z - ya‖ = ‖((z - ya) - (xb s - xa s)) + (xb s - xa s)‖ := by congr 1; abel
          _ ≤ ‖(z - ya) - (xb s - xa s)‖ + ‖xb s - xa s‖ := norm_add_le _ _
          _ = ‖(xb s - xa s) - (z - ya)‖ + ‖xa s - xb s‖ := by
              rw [norm_sub_rev (z - ya) (xb s - xa s), norm_sub_rev (xb s) (xa s)]
          _ ≤ E + ‖xa s - xb s‖ := add_le_add herr_norm le_rfl
          _ = ‖xa s - xb s‖ + E := add_comm _ _
      have hsq_le : ‖z - ya‖ ^ 2 ≤ 2 * ‖xa s - xb s‖ ^ 2 + 2 * E ^ 2 := by
        have h1 : ‖z - ya‖ ^ 2 ≤ (‖xa s - xb s‖ + E) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hzya_norm 2
        nlinarith [sq_nonneg (‖xa s - xb s‖ - E)]
      have hprox' : ⟪ζa, z - ya⟫_ℝ ≤ r * ‖xa s - xb s‖ ^ 2 + r * E ^ 2 := by
        have hcoeff : ((ρ⁻¹).toReal * ‖ζa‖ / 2) ≤ r / 2 := by
          dsimp [r]; have := ENNReal.toReal_nonneg (a := ρ⁻¹); nlinarith
        calc ⟪ζa, z - ya⟫_ℝ
            ≤ ((ρ⁻¹).toReal * ‖ζa‖ / 2) * ‖z - ya‖ ^ 2 := hprox
          _ ≤ (r / 2) * (2 * ‖xa s - xb s‖ ^ 2 + 2 * E ^ 2) :=
              mul_le_mul hcoeff hsq_le (sq_nonneg _) (by positivity)
          _ = r * ‖xa s - xb s‖ ^ 2 + r * E ^ 2 := by ring
      have herr_inner : ⟪ζa, (xb s - xa s) - (z - ya)⟫_ℝ ≤ (M + 1) * E :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul hζa_norm herr_norm (norm_nonneg _) (by positivity))
      have hsplit : ⟪ζa, xb s - xa s⟫_ℝ = ⟪ζa, z - ya⟫_ℝ + ⟪ζa, (xb s - xa s) - (z - ya)⟫_ℝ := by
        rw [← inner_add_right]; congr 1; abel
      rw [hsplit]; linarith
    have hk_term : ⟪ζk, xm s - xk s⟫_ℝ ≤ r * ‖xk s - xm s‖ ^ 2 + r * E ^ 2 + (M + 1) * E :=
      hcross k m hk hm rfl ζk hζk_cone' hζk_norm' (by simpa only [abs_sub_comm] using hθ_dist)
    have hm_term : ⟪ζm, xk s - xm s⟫_ℝ ≤ r * ‖xk s - xm s‖ ^ 2 + r * E ^ 2 + (M + 1) * E := by
      have h1 := hcross m k hm hk (add_comm _ _) ζm hζm_cone' hζm_norm' hθ_dist
      dsimp only [xk, xm]
      simpa only [norm_sub_rev (catchingUpCurve C h L x₀ m s) (catchingUpCurve C h L x₀ k s)]
        using h1
    have hforc_term : ⟪xk s - xm s, hk_avg s - hm_avg s⟫_ℝ ≤ Bx * ‖hk_avg s - hm_avg s‖ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hBx_bound s hs) (norm_nonneg _))
    have hvel_split : deriv xk s - deriv xm s = (hk_avg s - hm_avg s) - ζk + ζm := by
      dsimp [ζk, ζm]; abel
    rw [hvel_split, inner_add_right, inner_sub_right,
      show ⟪xk s - xm s, ζk⟫_ℝ = -⟪ζk, xm s - xk s⟫_ℝ by
        rw [real_inner_comm, ← inner_neg_right, neg_sub],
      real_inner_comm ζm (xk s - xm s)]
    have hrhs_eq : ε s + (4 * r) * ϑ s =
        2 * (r * ‖xk s - xm s‖ ^ 2 + r * E ^ 2 + (M + 1) * E) + Bx * ‖hk_avg s - hm_avg s‖ := by
      dsimp [ε, ϑ]; ring
    rw [hrhs_eq]
    linarith
  have hε_int : IntegrableOn ε (Icc 0 L) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hL.le]
    exact intervalIntegrable_const.add
      (((dyadicCellAvg_intervalIntegrable h 0 L k).sub
        (dyadicCellAvg_intervalIntegrable h 0 L m)).norm.const_mul Bx)
  have hγ_int : IntegrableOn (fun _ : ℝ ↦ 4 * r) (Icc 0 L) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hgron := gronwall_ac_le hL.le hϑ_ac hε_int hγ_int hϑ_deriv t ht
  have hϑ0 : ϑ 0 = 0 := by simp [ϑ, xk, xm, catchingUpCurve_zero]
  rw [hϑ0, zero_mul, zero_add] at hgron
  have hsub_uIcc : uIcc 0 t ⊆ uIcc 0 L := by
    rw [uIcc_of_le ht.1, uIcc_of_le hL.le]; exact Icc_subset_Icc_right ht.2
  have hint_ε : IntervalIntegrable ε volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hε_int
  have hε_nn : ∀ s : ℝ, 0 ≤ ε s := fun s ↦ by dsimp [ε]; positivity
  have hint_le :
      ∫ s in (0 : ℝ)..t, ε s * Real.exp (∫ τ in s..t, (4 * r)) ≤
        Real.exp (4 * r * L) * ∫ s in (0 : ℝ)..L, ε s := by
    have hcongr_exp :
        ∫ s in (0 : ℝ)..t, ε s * Real.exp (∫ τ in s..t, (4 * r)) =
          ∫ s in (0 : ℝ)..t, ε s * Real.exp ((t - s) * (4 * r)) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    have h1 :
        ∫ s in (0 : ℝ)..t, ε s * Real.exp ((t - s) * (4 * r)) ≤
          ∫ s in (0 : ℝ)..t, ε s * Real.exp (4 * r * L) := by
      refine intervalIntegral.integral_mono_on ht.1
        ((hint_ε.mono_set hsub_uIcc).mul_continuousOn (by fun_prop))
        ((hint_ε.mono_set hsub_uIcc).mul_const _) fun s hs ↦ ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hε_nn s)
      nlinarith [hs.1, hs.2, ht.2]
    have h2 : ∫ s in (0 : ℝ)..t, ε s ≤ ∫ s in (0 : ℝ)..L, ε s :=
      intervalIntegral.integral_mono_interval (a := 0) (b := t) (c := 0) (d := L)
        le_rfl ht.1 ht.2 (Eventually.of_forall hε_nn) hint_ε
    rw [hcongr_exp]
    rw [intervalIntegral.integral_mul_const, mul_comm _ (Real.exp (4 * r * L))] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  have hint_ε_eq :
      ∫ s in (0 : ℝ)..L, ε s =
        L * (2 * r * E ^ 2 + 2 * (M + 1) * E) +
          Bx * ∫ s in (0 : ℝ)..L, ‖hk_avg s - hm_avg s‖ := by
    dsimp [ε]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (((dyadicCellAvg_intervalIntegrable h 0 L k).sub
        (dyadicCellAvg_intervalIntegrable h 0 L m)).norm.const_mul Bx),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul]
  exact hgron.trans (hint_le.trans_eq (by rw [hint_ε_eq]))

private lemma exists_tendstoUniformlyOn_catchingUpCurve {C : ℝ → Set H} {ρ : ℝ≥0∞} {L M : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hC : IsSweepingMovingSet C (fun t ↦ t) ρ 0 L)
    {h : ℝ → H} (hh : IntervalIntegrable h volume 0 L)
    (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 L), ‖h t‖ ≤ M)
    {x₀ : H} (hx₀ : x₀ ∈ C 0)
    {N : ℕ} (hN : ∀ k ≥ N, ENNReal.ofReal ((M + 1) * dyadicStep 0 L k) < ρ) :
    ∃ x : ℝ → H,
      TendstoUniformlyOn (fun n ↦ catchingUpCurve C h L x₀ (N + n)) x atTop (Icc 0 L) ∧
      x 0 = x₀ ∧
      IsAbsolutelyContinuousOn x 0 L ∧
      ∀ t ∈ Icc 0 L, x t ∈ C t := by
  let xSeq : ℕ → ℝ → H := fun n ↦ catchingUpCurve C h L x₀ (N + n)
  let r : ℝ := (M + 1) * (ρ⁻¹).toReal
  let Bx : ℝ := 2 * (2 * M + 1) * L
  have haddN : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
    simpa only [Nat.add_comm N] using tendsto_add_atTop_nat N
  have hE_lim :
      Tendsto (fun n : ℕ ↦ (2 * M + 2) * (dyadicStep 0 L (N + n) + dyadicStep 0 L (N + n)))
        atTop (𝓝 0) := by
    have hstep := (tendsto_dyadicStep_zero' 0 L).comp haddN
    simpa only [Function.comp_def, add_zero, mul_zero] using (hstep.add hstep).const_mul (2 * M + 2)
  have hh_l1 : Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..L, ‖dyadicCellAvg h 0 L (N + n) s - h s‖)
      atTop (𝓝 0) :=
    (tendsto_integral_norm_dyadicCellAvg_sub hL.le hh).comp haddN
  have hcauchy_unif : UniformCauchySeqOn xSeq atTop (Icc 0 L) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let η : ℝ := (1 / 2 : ℝ) * ε ^ 2 / Real.exp (4 * r * L)
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hpoly_lim : Tendsto (fun n : ℕ ↦
        let e := (2 * M + 2) * (dyadicStep 0 L (N + n) + dyadicStep 0 L (N + n))
        L * (2 * r * e ^ 2 + 2 * (M + 1) * e)) atTop (𝓝 0) := by
      have h1 := ((hE_lim.pow 2).const_mul (2 * r)).add (hE_lim.const_mul (2 * (M + 1)))
      simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using h1.const_mul L
    obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hpoly_lim) (η / 2) (half_pos hη_pos)
    obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp (hh_l1.const_mul (2 * (Bx + 1)))) (η / 2)
      (half_pos hη_pos)
    refine ⟨max K₁ K₂, fun n hn m hm t ht ↦ ?_⟩
    have hn1 : K₁ ≤ n := (le_max_left _ _).trans hn
    have hm1 : K₁ ≤ m := (le_max_left _ _).trans hm
    have hn2 : K₂ ≤ n := (le_max_right _ _).trans hn
    have hm2 : K₂ ≤ m := (le_max_right _ _).trans hm
    let p : ℕ := min n m
    have hp1 : K₁ ≤ p := le_min hn1 hm1
    have hE_mono : (2 * M + 2) * (dyadicStep 0 L (N + n) + dyadicStep 0 L (N + m)) ≤
        (2 * M + 2) * (dyadicStep 0 L (N + p) + dyadicStep 0 L (N + p)) := by
      have hstep_anti : Antitone (dyadicStep 0 L) := fun a b hab ↦ by
        dsimp [dyadicStep_def]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hL.le) (by positivity)
          (pow_le_pow_right₀ (by norm_num) hab)
      have h1 := hstep_anti (Nat.add_le_add_left (min_le_left n m) N)
      have h2 := hstep_anti (Nat.add_le_add_left (min_le_right n m) N)
      have : 0 ≤ 2 * M + 2 := by positivity
      nlinarith
    have hpoly_le :
        let E := (2 * M + 2) * (dyadicStep 0 L (N + n) + dyadicStep 0 L (N + m))
        L * (2 * r * E ^ 2 + 2 * (M + 1) * E) < η / 2 := by
      intro E
      let Ep := (2 * M + 2) * (dyadicStep 0 L (N + p) + dyadicStep 0 L (N + p))
      have hE_le : E ≤ Ep := hE_mono
      have hE_nn : 0 ≤ E := mul_nonneg (by positivity)
        (add_nonneg (dyadicStep_nonneg hL.le _) (dyadicStep_nonneg hL.le _))
      have hr_nn : 0 ≤ r := mul_nonneg (by positivity) ENNReal.toReal_nonneg
      have hle_p : L * (2 * r * E ^ 2 + 2 * (M + 1) * E) ≤
          L * (2 * r * Ep ^ 2 + 2 * (M + 1) * Ep) := by
        have hsq : E ^ 2 ≤ Ep ^ 2 := pow_le_pow_left₀ hE_nn hE_le 2
        exact mul_le_mul_of_nonneg_left (by nlinarith [hr_nn, hM, hE_le, hsq]) hL.le
      have hp_lt := hK₁ p hp1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
        have hEp_nn : 0 ≤ Ep := hE_nn.trans hE_le
        positivity)] at hp_lt
      exact hle_p.trans_lt hp_lt
    have hforc_le :
        Bx * ∫ s in (0 : ℝ)..L, ‖dyadicCellAvg h 0 L (N + n) s - dyadicCellAvg h 0 L (N + m) s‖ <
          η / 2 := by
      have hi_n := dyadicCellAvg_intervalIntegrable h 0 L (N + n)
      have hi_m := dyadicCellAvg_intervalIntegrable h 0 L (N + m)
      have htri :
          ∫ s in (0 : ℝ)..L, ‖dyadicCellAvg h 0 L (N + n) s - dyadicCellAvg h 0 L (N + m) s‖ ≤
            (∫ s in (0 : ℝ)..L, ‖dyadicCellAvg h 0 L (N + n) s - h s‖) +
              ∫ s in (0 : ℝ)..L, ‖dyadicCellAvg h 0 L (N + m) s - h s‖ := by
        have hmono := intervalIntegral.integral_mono hL.le (hi_n.sub hi_m).norm
          ((hi_n.sub hh).norm.add (hi_m.sub hh).norm) fun s ↦
            (norm_sub_le_norm_sub_add_norm_sub _ (h s) _).trans_eq (by
              rw [norm_sub_rev (h s)])
        rw [intervalIntegral.integral_add (hi_n.sub hh).norm (hi_m.sub hh).norm] at hmono
        exact hmono
      have hn_lt : 2 * (Bx + 1) * ∫ s in (0 : ℝ)..L, ‖dyadicCellAvg h 0 L (N + n) s - h s‖ <
          η / 2 := by
        have h1 := hK₂ n hn2
        rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ norm_nonneg _))] at h1
        exact h1
      have hm_lt : 2 * (Bx + 1) * ∫ s in (0 : ℝ)..L, ‖dyadicCellAvg h 0 L (N + m) s - h s‖ <
          η / 2 := by
        have h1 := hK₂ m hm2
        rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ norm_nonneg _))] at h1
        exact h1
      have hint_nn :
          0 ≤ ∫ s in (0 : ℝ)..L, ‖dyadicCellAvg h 0 L (N + n) s - dyadicCellAvg h 0 L (N + m) s‖ :=
        intervalIntegral.integral_nonneg hL.le fun _ _ ↦ norm_nonneg _
      calc Bx * ∫ s in (0 : ℝ)..L, ‖dyadicCellAvg h 0 L (N + n) s - dyadicCellAvg h 0 L (N + m) s‖
          ≤ (Bx + 1) *
              ∫ s in (0 : ℝ)..L, ‖dyadicCellAvg h 0 L (N + n) s - dyadicCellAvg h 0 L (N + m) s‖ :=
            mul_le_mul_of_nonneg_right (by linarith) hint_nn
        _ ≤ (Bx + 1) * ((∫ s in (0 : ℝ)..L, ‖dyadicCellAvg h 0 L (N + n) s - h s‖) +
              ∫ s in (0 : ℝ)..L, ‖dyadicCellAvg h 0 L (N + m) s - h s‖) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ < η / 2 := by linarith
    have hgron := half_norm_sq_catchingUpCurve_sub_le hL hM hC hbound hx₀
      (hN (N + n) (Nat.le_add_right N n)) (hN (N + m) (Nat.le_add_right N m)) ht
    have hsq_lt : (1 / 2 : ℝ) * ‖xSeq n t - xSeq m t‖ ^ 2 < (1 / 2 : ℝ) * ε ^ 2 := by
      have hexp_pos : 0 < Real.exp (4 * r * L) := Real.exp_pos _
      calc (1 / 2 : ℝ) * ‖xSeq n t - xSeq m t‖ ^ 2
          ≤ Real.exp (4 * r * L) *
              (L * (2 * r * ((2 * M + 2) *
                  (dyadicStep 0 L (N + n) + dyadicStep 0 L (N + m))) ^ 2 +
                2 * (M + 1) * ((2 * M + 2) *
                  (dyadicStep 0 L (N + n) + dyadicStep 0 L (N + m)))) +
               Bx * ∫ s in (0 : ℝ)..L,
                 ‖dyadicCellAvg h 0 L (N + n) s - dyadicCellAvg h 0 L (N + m) s‖) := hgron
        _ < Real.exp (4 * r * L) * (η / 2 + η / 2) :=
            mul_lt_mul_of_pos_left (add_lt_add hpoly_le hforc_le) hexp_pos
        _ = (1 / 2 : ℝ) * ε ^ 2 := by dsimp [η]; field_simp [hexp_pos.ne']; ring
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (xSeq n t - xSeq m t), hε]
  have hpnt_cauchy : ∀ t ∈ Icc 0 L, CauchySeq (fun n ↦ xSeq n t) := fun t ht ↦
    hcauchy_unif.cauchySeq ht
  choose x_pt hx_pt using fun t (ht : t ∈ Icc 0 L) ↦
    cauchySeq_tendsto_of_complete (hpnt_cauchy t ht)
  let x : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 L then x_pt t ht else 0
  have hx_tendsto : TendstoUniformlyOn xSeq x atTop (Icc 0 L) :=
    hcauchy_unif.tendstoUniformlyOn_of_tendsto fun t ht ↦ by
      simpa only [x, dite_eq_left ht] using hx_pt t ht
  have hx0 : x 0 = x₀ := by
    have hlim := hx_tendsto.tendsto_at ⟨le_rfl, hL.le⟩
    have hconst : (fun n ↦ xSeq n 0) = fun _ ↦ x₀ := funext fun n ↦ catchingUpCurve_zero _ _ _ _ _
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hx_lip : LipschitzOnWith ⟨2 * M + 1, by positivity⟩ x (Icc 0 L) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    have hlim1 := hx_tendsto.tendsto_at hs
    have hlim2 := hx_tendsto.tendsto_at ht
    have hdist_lim : Tendsto (fun n ↦ dist (xSeq n s) (xSeq n t)) atTop (𝓝 (dist (x s) (x t))) :=
      hlim1.dist hlim2
    refine le_of_tendsto hdist_lim (Eventually.of_forall fun n ↦ ?_)
    exact (catchingUpCurve_lipschitzOnWith hL hM hC hbound hx₀
      (hN (N + n) (Nat.le_add_right N n))).dist_le_mul s hs t ht
  have hx_ac : IsAbsolutelyContinuousOn x 0 L :=
    isAbsolutelyContinuousOn_of_lipschitzOnWith_hilbert hL.le hx_lip
  have hx_mem : ∀ t ∈ Icc 0 L, x t ∈ C t := by
    intro t ht
    have hstep (n : ℕ) : ∃ c ∈ C t, ‖catchingUpStepEnd C h L x₀ (N + n) t - c‖ ≤
        dyadicStep 0 L (N + n) := by
      obtain ⟨c, hc_mem, hc_norm⟩ := hC.dist_le ht
        (catchingUpGridRight_mem_Icc hL (N + n) ht)
        (catchingUpStepEnd_mem hL hM hC hbound hx₀ (hN (N + n) (Nat.le_add_right N n)) ht)
      exact ⟨c, hc_mem, hc_norm.trans (abs_catchingUpGridRight_sub_le hL (N + n) ht)⟩
    choose c hc_mem hc_norm using hstep
    have hc_lim : Tendsto c atTop (𝓝 (x t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h1 : Tendsto (fun n ↦ (2 * M + 2) * dyadicStep 0 L (N + n)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          ((tendsto_dyadicStep_zero' 0 L).comp haddN).const_mul (2 * M + 2)
      have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (hx_tendsto.tendsto_at ht)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa only [add_zero] using h1.add h2)
      calc ‖c n - x t‖ ≤ ‖c n - xSeq n t‖ + ‖xSeq n t - x t‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (‖c n - catchingUpStepEnd C h L x₀ (N + n) t‖ +
              ‖catchingUpStepEnd C h L x₀ (N + n) t - xSeq n t‖) + ‖xSeq n t - x t‖ :=
            add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl
        _ ≤ dyadicStep 0 L (N + n) + (2 * M + 1) * dyadicStep 0 L (N + n) + ‖xSeq n t - x t‖ := by
          rw [norm_sub_rev (c n) (catchingUpStepEnd C h L x₀ (N + n) t),
            norm_sub_rev (catchingUpStepEnd C h L x₀ (N + n) t) (xSeq n t)]
          exact add_le_add
            (add_le_add (hc_norm n) (norm_catchingUpCurve_sub_stepEnd_le hL hM hC hbound hx₀
              (hN (N + n) (Nat.le_add_right N n)) ht))
            le_rfl
        _ = (2 * M + 2) * dyadicStep 0 L (N + n) + ‖xSeq n t - x t‖ := by ring
    exact (hC.isClosed ht).mem_of_tendsto hc_lim (Eventually.of_forall hc_mem)
  exact ⟨x, hx_tendsto, hx0, hx_ac, hx_mem⟩

end UniformCauchyAndLimit

/-! ### 4. Existence and Uniqueness Theorems for Perturbed Sweeping Processes -/

section MainExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma tendsto_convexCombo_of_tendsto {u : ℕ → H} {u₀ : H}
    (hu : Tendsto u atTop (𝓝 u₀)) {s : ℕ → Finset ℕ} {c : ℕ → ℕ → ℝ}
    (hsc : ∀ K, ∀ j ∈ s K, K ≤ j ∧ 0 ≤ c K j) (hsum : ∀ K, ∑ j ∈ s K, c K j = 1) :
    Tendsto (fun K ↦ ∑ j ∈ s K, c K j • u j) atTop (𝓝 u₀) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hu) (ε / 2) (half_pos hε)
  refine ⟨K₀, fun K hK ↦ ?_⟩
  have h1 : (∑ j ∈ s K, c K j • u j) - u₀ = ∑ j ∈ s K, c K j • (u j - u₀) := by
    calc (∑ j ∈ s K, c K j • u j) - u₀
        = (∑ j ∈ s K, c K j • u j) - (∑ j ∈ s K, c K j) • u₀ := by rw [hsum K, one_smul]
      _ = ∑ j ∈ s K, (c K j • u j - c K j • u₀) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      _ = ∑ j ∈ s K, c K j • (u j - u₀) :=
          Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
  rw [dist_eq_norm, h1]
  calc ‖∑ j ∈ s K, c K j • (u j - u₀)‖
      ≤ ∑ j ∈ s K, ‖c K j • (u j - u₀)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ s K, c K j * (ε / 2) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        obtain ⟨hjK, hcj⟩ := hsc K j hj
        rw [norm_smul, Real.norm_of_nonneg hcj]
        refine mul_le_mul_of_nonneg_left ?_ hcj
        rw [← dist_eq_norm]
        exact (hK₀ j (hK.trans hjK)).le
    _ = (∑ j ∈ s K, c K j) * (ε / 2) := (Finset.sum_mul _ _ _).symm
    _ = ε / 2 := by rw [hsum K, one_mul]
    _ < ε := half_lt_self hε

private lemma tendsto_convexCombo_real_of_tendsto {a : ℕ → ℝ} {a₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) {s : ℕ → Finset ℕ} {c : ℕ → ℕ → ℝ}
    (hsc : ∀ K, ∀ j ∈ s K, K ≤ j ∧ 0 ≤ c K j) (hsum : ∀ K, ∑ j ∈ s K, c K j = 1) :
    Tendsto (fun K ↦ ∑ j ∈ s K, c K j * a j) atTop (𝓝 a₀) := by
  simpa only [smul_eq_mul] using tendsto_convexCombo_of_tendsto (u := a) ha hsc hsum

/-- **Existence of perturbed sweeping process solutions (Moreau catching-up theorem)**:
in an arbitrary real Hilbert space `H` (without finite-dimensionality or separability
assumptions), if `0 < L`, `0 ≤ M`, `C` is a normalized `1`-Lipschitz moving uniformly
`ρ`-prox-regular set on `[0, L]` (`0 < ρ ≤ ∞`), `h` is interval integrable on `0..L` with
`‖h t‖ ≤ M` almost everywhere on `Icc 0 L`, and `x₀ ∈ C 0`, then there exists a Bochner
absolutely continuous solution `x` of `ODE.IsSweepingSolOn C h 0 L x` with `x 0 = x₀`. -/
theorem exists_sweepingSolOn_normalized_of_ae_norm_le [CompleteSpace H]
    {C : ℝ → Set H} {ρ : ℝ≥0∞} {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hC : IsSweepingMovingSet C (fun t ↦ t) ρ 0 L)
    {h : ℝ → H} (hh : IntervalIntegrable h volume 0 L)
    (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 L), ‖h t‖ ≤ M)
    {x₀ : H} (hx₀ : x₀ ∈ C 0) :
    ∃ x : ℝ → H, IsSweepingSolOn C h 0 L x ∧ x 0 = x₀ := by
  obtain ⟨N, hN⟩ := exists_dyadicStep_mul_lt_of_pos hC.pos L M
  obtain ⟨x, hx_tendsto, hx0, hx_ac, hx_mem⟩ :=
    exists_tendstoUniformlyOn_catchingUpCurve hL hM hC hh hbound hx₀ hN
  let μ : Measure ℝ := volume.restrict (Ioc 0 L)
  let vSeq : ℕ → ℝ → H := fun n ↦ catchingUpVel C h L x₀ (N + n)
  have hv_meas (n : ℕ) : AEStronglyMeasurable (vSeq n) μ :=
    catchingUpVel_aestronglyMeasurable C h L x₀ (N + n)
  have hv_bound (n : ℕ) : ∀ᵐ t ∂μ, ‖vSeq n t‖ ≤ 2 * M + 1 :=
    Eventually.of_forall fun t ↦
      norm_catchingUpVel_le hL hM hC hbound hx₀ (hN (N + n) (Nat.le_add_right N n)) t
  obtain ⟨v₀, hv₀_meas, hv₀_bound, φ, hφ_mono, ⟨_, _, hweak_φ⟩, hweakStar⟩ :=
    TauCeti.exists_subseq_intervalIntegral_weakStar_of_ae_norm_le hL.le hv_meas hv_bound
  have hv₀_mem : MemLp v₀ 2 μ := MemLp.of_bound hv₀_meas (2 * M + 1) hv₀_bound
  have hv₀_int : IntervalIntegrable v₀ volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr (hv₀_mem.integrable one_le_two)
  have hx_rep : ∀ t ∈ Icc 0 L, x t = x 0 + ∫ s in (0 : ℝ)..t, v₀ s := by
    intro t ht
    have hsub_uIcc : uIcc 0 t ⊆ uIcc 0 L := by
      rw [uIcc_of_le ht.1, uIcc_of_le hL.le]; exact Icc_subset_Icc_right ht.2
    have hid_inner (w : ℝ → H) (hw : IntervalIntegrable w volume 0 L) (e : H) :
        ∫ s in (0 : ℝ)..L, ⟪w s, (Ioc 0 t).indicator (fun _ : ℝ ↦ e) s⟫_ℝ =
          ⟪∫ s in (0 : ℝ)..t, w s, e⟫_ℝ := by
      have hind : (fun s ↦ ⟪w s, (Ioc 0 t).indicator (fun _ : ℝ ↦ e) s⟫_ℝ) =
          (Ioc 0 t).indicator (fun s ↦ ⟪w s, e⟫_ℝ) := by
        ext s; by_cases hs : s ∈ Ioc 0 t <;> simp [hs]
      rw [intervalIntegral.integral_of_le hL.le, hind, setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc_right ht.2), ← intervalIntegral.integral_of_le ht.1]
      have hcomm := (innerSL ℝ e).intervalIntegral_comp_comm (hw.mono_set hsub_uIcc)
      simpa only [innerSL_apply_apply, real_inner_comm] using hcomm
    have hvec_eq : ∫ s in (0 : ℝ)..t, v₀ s = x t - x 0 := by
      refine ext_inner_right ℝ fun e ↦ ?_
      let ψ : ℝ → H := (Ioc 0 t).indicator (fun _ ↦ e)
      have hψ_mem : MemLp ψ 2 μ := by
        refine MemLp.of_bound (aestronglyMeasurable_const.indicator measurableSet_Ioc)
          ‖e‖ (Eventually.of_forall fun s ↦ ?_)
        by_cases hs : s ∈ Ioc 0 t <;> simp [ψ, hs]
      have hψ_int : IntervalIntegrable ψ volume 0 L :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr (hψ_mem.integrable one_le_two)
      have hlim1 : Tendsto (fun m ↦ ⟪∫ s in (0 : ℝ)..t, vSeq (φ m) s, e⟫_ℝ) atTop
          (𝓝 ⟪∫ s in (0 : ℝ)..t, v₀ s, e⟫_ℝ) := by
        have hws := hweakStar ψ hψ_int
        simpa only [ψ, hid_inner (vSeq _) (catchingUpVel_intervalIntegrable _ _ _ _ _ 0 L) e,
          hid_inner v₀ hv₀_int e] using hws
      have hlim2 : Tendsto (fun m ↦ ⟪∫ s in (0 : ℝ)..t, vSeq (φ m) s, e⟫_ℝ) atTop
          (𝓝 ⟪x t - x 0, e⟫_ℝ) := by
        have hcurve_lim : Tendsto
            (fun m ↦ catchingUpCurve C h L x₀ (N + φ m) t - x₀) atTop (𝓝 (x t - x 0)) := by
          rw [hx0]
          exact ((hx_tendsto.tendsto_at ht).comp hφ_mono.tendsto_atTop).sub tendsto_const_nhds
        have hint_eq : ∀ m, ∫ s in (0 : ℝ)..t, vSeq (φ m) s =
            catchingUpCurve C h L x₀ (N + φ m) t - x₀ := fun m ↦ by
          dsimp only [vSeq, catchingUpCurve]; abel
        simp_rw [hint_eq]
        exact ((continuous_id.inner (𝕜 := ℝ) continuous_const).continuousAt.tendsto).comp
          hcurve_lim
      exact tendsto_nhds_unique hlim1 hlim2
    rw [hvec_eq, add_sub_cancel]
  have hx_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 L), deriv x t = v₀ t :=
    (IsAbsolutelyContinuousOn.ae_hasDerivAt hL.le hv₀_int hx_rep).mono fun _ h ↦ h.deriv
  -- Extract a further subsequence along which `dyadicCellAvg h 0 L` converges a.e. to `h`
  have hh_memLp : MemLp h 2 μ := by
    refine MemLp.of_bound ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp
      hh).aestronglyMeasurable M ?_
    exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hbound
  have havg_memLp (m : ℕ) : MemLp (dyadicCellAvg h 0 L (N + φ m)) 2 μ :=
    MemLp.of_bound (dyadicCellAvg_aestronglyMeasurable h 0 L (N + φ m)) M
      (Eventually.of_forall fun t ↦ norm_dyadicCellAvg_le_of_ae_norm_le hM hbound _ t)
  let hDiffLp : ℕ → Lp H 2 μ := fun m ↦
    (havg_memLp m).toLp (dyadicCellAvg h 0 L (N + φ m)) - hh_memLp.toLp h
  have hDiffLp_lim : Tendsto hDiffLp atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have haddN_φ : Tendsto (fun m : ℕ ↦ N + φ m) atTop atTop := by
      have h1 : Tendsto (fun m : ℕ ↦ N + m) atTop atTop := by
        simpa only [Nat.add_comm N] using tendsto_add_atTop_nat N
      exact h1.comp hφ_mono.tendsto_atTop
    have hsq_lim := (tendsto_integral_sq_dyadicCellAvg_sub hL.le hh hbound).comp haddN_φ
    have hnorm_sq (m : ℕ) :
        ‖hDiffLp m‖ ^ 2 = ∫ t in (0 : ℝ)..L, ‖dyadicCellAvg h 0 L (N + φ m) t - h t‖ ^ 2 := by
      have hae : (hDiffLp m : ℝ → H) =ᵐ[μ] fun t ↦ dyadicCellAvg h 0 L (N + φ m) t - h t := by
        filter_upwards [Lp.coeFn_sub ((havg_memLp m).toLp _) (hh_memLp.toLp h),
          (havg_memLp m).coeFn_toLp, hh_memLp.coeFn_toLp] with t h1 h2 h3
        dsimp only [hDiffLp]
        simp only [h1, Pi.sub_apply, h2, h3]
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hL.le]
      refine integral_congr_ae ?_
      filter_upwards [hae] with t ht
      rw [ht, real_inner_self_eq_norm_sq]
    have hlim_sq : Tendsto (fun m ↦ ‖hDiffLp m‖ ^ 2) atTop (𝓝 0) := by
      simpa only [hnorm_sq, Function.comp_def] using hsq_lim
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hlim_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hDiffLp_lim).exists_seq_tendsto_ae
  let σ : ℕ → ℕ := fun m ↦ N + φ (ψ m)
  have hσ_ge (m : ℕ) : N ≤ σ m := Nat.le_add_right N _
  have hσ_tendsto : Tendsto σ atTop atTop := by
    have h1 : Tendsto (fun k : ℕ ↦ N + k) atTop atTop := by
      simpa only [Nat.add_comm N] using tendsto_add_atTop_nat N
    exact h1.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
  have hh_ae_lim : ∀ᵐ t ∂μ, Tendsto (fun m ↦ dyadicCellAvg h 0 L (σ m) t) atTop (𝓝 (h t)) := by
    filter_upwards [hψ_ae, Lp.coeFn_zero H 2 μ, hh_memLp.coeFn_toLp,
      ae_all_iff.mpr fun m ↦ Lp.coeFn_sub ((havg_memLp (ψ m)).toLp _) (hh_memLp.toLp h),
      ae_all_iff.mpr fun m ↦ (havg_memLp (ψ m)).coeFn_toLp] with t ht_lim hzero hht hsub havg
    rw [hzero, Pi.zero_apply] at ht_lim
    have hdiff_lim : Tendsto (fun m ↦ dyadicCellAvg h 0 L (σ m) t - h t) atTop (𝓝 0) := by
      refine ht_lim.congr fun m ↦ ?_
      dsimp only [hDiffLp, σ]
      rw [hsub m, Pi.sub_apply, havg m, hht]
    simpa only [sub_add_cancel, zero_add] using hdiff_lim.add_const (h t)
  -- Weak `L²` convergence along `σ` and Mazur convex-combination extraction
  have hv_mem (m : ℕ) : MemLp (catchingUpVel C h L x₀ (σ m)) 2 μ :=
    MemLp.of_bound (catchingUpVel_aestronglyMeasurable C h L x₀ (σ m)) (2 * M + 1)
      (Eventually.of_forall fun t ↦
        norm_catchingUpVel_le hL hM hC hbound hx₀ (hN (σ m) (hσ_ge m)) t)
  have hv_weak :
      Tendsto (fun m ↦ toWeakSpace ℝ (Lp H 2 μ) ((hv_mem m).toLp (catchingUpVel C h L x₀ (σ m))))
        atTop (𝓝 (toWeakSpace ℝ (Lp H 2 μ) (hv₀_mem.toLp v₀))) :=
    hweak_φ.comp hψ_mono.tendsto_atTop
  obtain ⟨s, c, hsc, hsum, hv_mazur⟩ :=
    exists_seq_convexCombo_tendsto_ae_of_tendsto_toWeakSpace hv_mem hv₀_mem hv_weak
  -- Pass to the limit in the proximal normal cone inequality a.e. on `Icc 0 L`
  have hae_cone :
      ∀ᵐ t ∂volume.restrict (Icc 0 L),
        h t - deriv x t ∈ PaperLib.Optimization.proximalNormalCone (C t) (x t) := by
    have hμ_eq : μ = volume.restrict (Icc 0 L) := Measure.restrict_congr_set Ioc_ae_eq_Icc
    have hae_disc : ∀ᵐ t ∂volume.restrict (Icc 0 L), ∀ m : ℕ,
        dyadicCellAvg h 0 L (σ m) t - catchingUpVel C h L x₀ (σ m) t ∈
          PaperLib.Optimization.proximalNormalCone (C (catchingUpGridRight L (σ m) t))
            (catchingUpStepEnd C h L x₀ (σ m) t) ∧
        ‖dyadicCellAvg h 0 L (σ m) t - catchingUpVel C h L x₀ (σ m) t‖ ≤ M + 1 :=
      ae_all_iff.mpr fun m ↦
        (ae_catchingUpCurve_deriv_spec hL hM hC hbound hx₀ (hN (σ m) (hσ_ge m))).mono
          fun _ hm ↦ ⟨hm.2.2.1, hm.2.2.2⟩
    rw [← hμ_eq] at hx_deriv hae_disc
    rw [← hμ_eq]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hx_deriv, hh_ae_lim, hv_mazur, hae_disc]
      with t ht_ioc hdx hh_lim hv_lim hdisc
    have ht : t ∈ Icc 0 L := Ioc_subset_Icc_self ht_ioc
    rw [PaperLib.Optimization.mem_proximalNormalCone_iff]
    let σ₀ : ℝ := (M + 1) * (ρ⁻¹).toReal / 2
    refine ⟨hx_mem t ht, σ₀, by dsimp [σ₀]; have := ENNReal.toReal_nonneg (a := ρ⁻¹); positivity,
      fun y hy ↦ ?_⟩
    have hy_approx (m : ℕ) : ∃ ym ∈ C (catchingUpGridRight L (σ m) t),
        ‖y - ym‖ ≤ dyadicStep 0 L (σ m) := by
      obtain ⟨ym, hym_mem, hym_norm⟩ := hC.dist_le (catchingUpGridRight_mem_Icc hL (σ m) ht) ht hy
      exact ⟨ym, hym_mem, hym_norm.trans (by
        rw [abs_sub_comm]; exact abs_catchingUpGridRight_sub_le hL (σ m) ht)⟩
    choose ym hym_mem hym_norm using hy_approx
    have hstep_lim : Tendsto (fun m ↦ dyadicStep 0 L (σ m)) atTop (𝓝 0) :=
      (tendsto_dyadicStep_zero' 0 L).comp hσ_tendsto
    have hym_lim : Tendsto ym atTop (𝓝 y) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hstep_lim
      rw [norm_sub_rev]; exact hym_norm m
    have hyk_lim : Tendsto (fun m ↦ catchingUpStepEnd C h L x₀ (σ m) t) atTop (𝓝 (x t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h1 : Tendsto (fun m ↦ (2 * M + 1) * dyadicStep 0 L (σ m)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hstep_lim.const_mul (2 * M + 1)
      have h2 := tendsto_iff_norm_sub_tendsto_zero.mp
        ((hx_tendsto.tendsto_at ht).comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (by simpa only [add_zero] using h1.add h2)
      calc ‖catchingUpStepEnd C h L x₀ (σ m) t - x t‖
          ≤ ‖catchingUpStepEnd C h L x₀ (σ m) t - catchingUpCurve C h L x₀ (σ m) t‖ +
              ‖catchingUpCurve C h L x₀ (σ m) t - x t‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (2 * M + 1) * dyadicStep 0 L (σ m) +
              ‖catchingUpCurve C h L x₀ (N + φ (ψ m)) t - x t‖ := by
            rw [norm_sub_rev (catchingUpStepEnd C h L x₀ (σ m) t)]
            exact add_le_add (norm_catchingUpCurve_sub_stepEnd_le hL hM hC hbound hx₀
              (hN (σ m) (hσ_ge m)) ht) le_rfl
    let ζ : ℕ → H := fun m ↦ dyadicCellAvg h 0 L (σ m) t - catchingUpVel C h L x₀ (σ m) t
    let α : ℕ → ℝ := fun m ↦
      σ₀ * ‖ym m - catchingUpStepEnd C h L x₀ (σ m) t‖ ^ 2 +
        (M + 1) * (‖y - ym m‖ + ‖catchingUpStepEnd C h L x₀ (σ m) t - x t‖)
    have hα_lim : Tendsto α atTop (𝓝 (σ₀ * ‖y - x t‖ ^ 2)) := by
      have hdiff_lim : Tendsto (fun m ↦ ym m - catchingUpStepEnd C h L x₀ (σ m) t)
          atTop (𝓝 (y - x t)) := hym_lim.sub hyk_lim
      have hsq : Tendsto (fun m ↦ σ₀ * ‖ym m - catchingUpStepEnd C h L x₀ (σ m) t‖ ^ 2)
          atTop (𝓝 (σ₀ * ‖y - x t‖ ^ 2)) :=
        (hdiff_lim.norm.pow 2).const_mul σ₀
      have herr1 := tendsto_iff_norm_sub_tendsto_zero.mp hym_lim
      have herr2 := tendsto_iff_norm_sub_tendsto_zero.mp hyk_lim
      have herr :
          Tendsto (fun m ↦ (M + 1) * (‖y - ym m‖ + ‖catchingUpStepEnd C h L x₀ (σ m) t - x t‖))
            atTop (𝓝 0) := by
        have hsum0 : Tendsto (fun m ↦ ‖y - ym m‖ + ‖catchingUpStepEnd C h L x₀ (σ m) t - x t‖)
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun m ↦ ‖y - ym m‖) atTop (𝓝 0) := by
            simpa only [norm_sub_rev] using herr1
          simpa only [add_zero] using h1.add herr2
        simpa only [mul_zero] using hsum0.const_mul (M + 1)
      simpa only [add_zero] using hsq.add herr
    have hζ_le (m : ℕ) : ⟪ζ m, y - x t⟫_ℝ ≤ α m := by
      obtain ⟨hζ_cone, hζ_norm⟩ := hdisc m
      have hprox := (hC.isUniformlyProxRegular (catchingUpGridRight_mem_Icc hL (σ m) ht)).inner_le
        (catchingUpStepEnd_mem hL hM hC hbound hx₀ (hN (σ m) (hσ_ge m)) ht) hζ_cone (hym_mem m)
      have hprox' : ⟪ζ m, ym m - catchingUpStepEnd C h L x₀ (σ m) t⟫_ℝ ≤
          σ₀ * ‖ym m - catchingUpStepEnd C h L x₀ (σ m) t‖ ^ 2 := by
        refine hprox.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        dsimp [σ₀]; have := ENNReal.toReal_nonneg (a := ρ⁻¹); nlinarith
      have hsplit : ⟪ζ m, y - x t⟫_ℝ =
          ⟪ζ m, ym m - catchingUpStepEnd C h L x₀ (σ m) t⟫_ℝ +
            ⟪ζ m, (y - ym m) + (catchingUpStepEnd C h L x₀ (σ m) t - x t)⟫_ℝ := by
        rw [← inner_add_right]; congr 1; abel
      have herr : ⟪ζ m, (y - ym m) + (catchingUpStepEnd C h L x₀ (σ m) t - x t)⟫_ℝ ≤
          (M + 1) * (‖y - ym m‖ + ‖catchingUpStepEnd C h L x₀ (σ m) t - x t‖) :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul hζ_norm (norm_add_le _ _) (norm_nonneg _) (by positivity))
      rw [hsplit]; dsimp [α]; linarith
    have hcombo_le (K : ℕ) :
        ⟪∑ m ∈ s K, c K m • ζ m, y - x t⟫_ℝ ≤ ∑ m ∈ s K, c K m * α m := by
      rw [sum_inner]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (hζ_le m) (hsc K m hm).2
    have hζ_combo_lim : Tendsto (fun K ↦ ∑ m ∈ s K, c K m • ζ m) atTop (𝓝 (h t - deriv x t)) := by
      have heq : (fun K ↦ ∑ m ∈ s K, c K m • ζ m) =
          fun K ↦ (∑ m ∈ s K, c K m • dyadicCellAvg h 0 L (σ m) t) -
            ∑ m ∈ s K, c K m • catchingUpVel C h L x₀ (σ m) t := by
        ext K
        dsimp only [ζ]
        simp_rw [smul_sub]
        rw [Finset.sum_sub_distrib]
      rw [heq, hdx]
      exact (tendsto_convexCombo_of_tendsto hh_lim hsc hsum).sub hv_lim
    have hlhs_lim : Tendsto (fun K ↦ ⟪∑ m ∈ s K, c K m • ζ m, y - x t⟫_ℝ) atTop
        (𝓝 ⟪h t - deriv x t, y - x t⟫_ℝ) :=
      ((continuous_id.inner (𝕜 := ℝ) continuous_const).continuousAt.tendsto).comp hζ_combo_lim
    have hrhs_lim : Tendsto (fun K ↦ ∑ m ∈ s K, c K m * α m) atTop (𝓝 (σ₀ * ‖y - x t‖ ^ 2)) :=
      tendsto_convexCombo_real_of_tendsto hα_lim hsc hsum
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hcombo_le)
  exact ⟨x, ⟨hx_ac, hae_cone⟩, hx0⟩

/-- **Existence and uniqueness of perturbed sweeping process solutions** on `[0, L]` (`0 < L`)
for a normalized `1`-Lipschitz moving uniformly `ρ`-prox-regular set and essentially bounded
forcing in an arbitrary real Hilbert space. -/
theorem existsUnique_sweepingSolOn_normalized_of_ae_norm_le [CompleteSpace H]
    {C : ℝ → Set H} {ρ : ℝ≥0∞} {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hC : IsSweepingMovingSet C (fun t ↦ t) ρ 0 L)
    {h : ℝ → H} (hh : IntervalIntegrable h volume 0 L)
    (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 L), ‖h t‖ ≤ M)
    {x₀ : H} (hx₀ : x₀ ∈ C 0) :
    ∃ x : ℝ → H, IsSweepingSolOn C h 0 L x ∧ x 0 = x₀ ∧
      ∀ y : ℝ → H, IsSweepingSolOn C h 0 L y → y 0 = x₀ → EqOn y x (Icc 0 L) := by
  obtain ⟨x, hx_sol, hx0⟩ :=
    exists_sweepingSolOn_normalized_of_ae_norm_le hL hM hC hh hbound hx₀
  exact ⟨x, hx_sol, hx0, fun y hy hy0 ↦ hy.eqOn_of_eq hC hh hx_sol (hy0.trans hx0.symm)⟩

/-- **Existence of perturbed sweeping process solutions for a fixed closed convex set**:
in an arbitrary real Hilbert space `H`, for any nonempty closed convex set `C₀ ⊆ H`, `0 < L`,
`0 ≤ M`, `IntervalIntegrable h volume 0 L` with `‖h t‖ ≤ M` almost everywhere on `Icc 0 L`,
and `x₀ ∈ C₀`, there exists a Bochner absolutely continuous solution `x` of
`ODE.IsSweepingSolOn (fun _ ↦ C₀) h 0 L x` with `x 0 = x₀`. -/
theorem exists_sweepingSolOn_const_convex_of_ae_norm_le [CompleteSpace H]
    {C₀ : Set H} (hne : C₀.Nonempty) (hcl : IsClosed C₀) (hconv : Convex ℝ C₀)
    {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {h : ℝ → H} (hh : IntervalIntegrable h volume 0 L)
    (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 L), ‖h t‖ ≤ M)
    {x₀ : H} (hx₀ : x₀ ∈ C₀) :
    ∃ x : ℝ → H, IsSweepingSolOn (fun _ ↦ C₀) h 0 L x ∧ x 0 = x₀ := by
  have hC : IsSweepingMovingSet (fun _ ↦ C₀) (fun t ↦ t) ⊤ 0 L :=
    ⟨hL.le, ⟨fun _ ↦ 1, intervalIntegrable_const, fun _ _ ↦ by simp⟩, by simp,
      fun _ _ ↦ ⟨hne, PaperLib.Optimization.isUniformlyProxRegular_of_convex hcl hconv (by simp)⟩,
      fun _ _ _ _ x hx ↦ ⟨x, hx, by simp⟩⟩
  exact exists_sweepingSolOn_normalized_of_ae_norm_le hL hM hC hh hbound hx₀

end MainExistence

end ODE
