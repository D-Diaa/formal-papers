/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PaperLib.Dynamics.PlanarPolynomial.EquilibriumClassification
public import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
public import TauCeti.Analysis.ODE.LyapunovPerron.VectorField

/-!
# Local Stable and Unstable Invariant Manifolds of Planar Hyperbolic Saddles

This module establishes the existence and $C^n$ regularity of the one-dimensional local stable
and unstable invariant manifolds of a hyperbolic saddle equilibrium $x_0 \in \mathbb{R}^2$ of a
$C^n$ ($n \ge 1$) planar vector field $V : \mathbb{R}^2 \to \mathbb{R}^2$.

Combining the exponential dichotomy of $DV(x_0)$ (`det DV(x_0) < 0`) with the Lyapunov–Perron
local invariant graph theorems (`ContinuousLinearMap.exists_localStableGraph_of_contDiffAt` and
`ContinuousLinearMap.exists_localUnstableGraph_of_contDiffAt`), we obtain a rank-one stable
projection $P : \mathbb{R}^2 \to_L \mathbb{R}^2$ commuting with $DV(x_0)$, together with local
$C^n$ graph maps $g_s$ (over $\mathrm{range}\, P$) and $g_u$ (over $\mathrm{range}(I-P)$)
tangent at $0$ to the stable and unstable eigenspaces, characterizing all locally forward-trapped
and backward-trapped trajectories near $x_0$.
-/

open Set Filter Topology Metric PaperLib.Dynamics
open scoped NNReal

namespace Dynamics

private lemma eigendirections_of_isHyperbolicSaddleAt
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} (h : IsHyperbolicSaddleAt V x₀) :
    ∃ (lam₁ lam₂ : ℝ) (v₁ v₂ : ℝ × ℝ), 0 < lam₁ ∧ lam₂ < 0 ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
      fderiv ℝ V x₀ v₁ = lam₁ • v₁ ∧ fderiv ℝ V x₀ v₂ = lam₂ • v₂ := by
  rcases h with ⟨_, _, hdet⟩
  set M := planarDerivMatrix V x₀
  have hdisc : 0 < M.trace ^ 2 - 4 * M.det := by nlinarith [sq_nonneg M.trace]
  let lam₁ := (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
  let lam₂ := (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
  have hsq : Real.sqrt (M.trace ^ 2 - 4 * M.det) ^ 2 = M.trace ^ 2 - 4 * M.det :=
    Real.sq_sqrt hdisc.le
  have hprod : lam₁ * lam₂ = M.det := by dsimp [lam₁, lam₂]; linear_combination -(1 / 4 : ℝ) * hsq
  have hlt : lam₂ < lam₁ := by
    have : 0 < Real.sqrt (M.trace ^ 2 - 4 * M.det) := Real.sqrt_pos.mpr hdisc
    dsimp [lam₁, lam₂]; linarith
  have hlam₁_pos : 0 < lam₁ := by nlinarith
  have hlam₂_neg : lam₂ < 0 := by nlinarith
  obtain ⟨Q, hQdet, hMQ⟩ := exists_diag_matrix_conj hdisc
  let e := linearEquivOfDetNeZero Q hQdet
  refine ⟨lam₁, lam₂, e (1, 0), e (0, 1), hlam₁_pos, hlam₂_neg, ?_, ?_, ?_, ?_⟩
  · intro hv
    have := congrArg e.symm hv
    simp only [e.symm_apply_apply, map_zero, Prod.mk_eq_zero, one_ne_zero, false_and] at this
  · intro hv
    have := congrArg e.symm hv
    simp only [e.symm_apply_apply, map_zero, Prod.mk_eq_zero, one_ne_zero, and_false] at this
  · rw [fderiv_eq_matToPlanarCLM]
    apply e.symm.injective
    rw [linearConj_symm_of_matrix_eq M (Matrix.diagonal ![lam₁, lam₂]) Q hQdet hMQ,
      e.symm_apply_apply, map_smul, e.symm_apply_apply]
    ext <;> simp
  · rw [fderiv_eq_matToPlanarCLM]
    apply e.symm.injective
    rw [linearConj_symm_of_matrix_eq M (Matrix.diagonal ![lam₁, lam₂]) Q hQdet hMQ,
      e.symm_apply_apply, map_smul, e.symm_apply_apply]
    ext <;> simp

private lemma exp_smul_apply_of_eigenvec {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {lam : ℝ} {v : ℝ × ℝ}
    (hv : A v = lam • v) (t : ℝ) :
    NormedSpace.exp (t • A) v = Real.exp (t * lam) • v := by
  have hpow : ∀ k : ℕ, ((t • A) ^ k) v = (t * lam) ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, smul_apply, map_smul, hv, smul_smul, smul_smul,
        pow_succ']
      congr 1; ring
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hsumm : Summable fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (t • A) ^ k := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable (𝕂 := ℝ) (t • A))
  have happly :
      (∑' k : ℕ, ((k.factorial : ℝ)⁻¹ • (t • A) ^ k)) v =
        ∑' k : ℕ, (((k.factorial : ℝ)⁻¹ • (t • A) ^ k) v) :=
    (ContinuousLinearMap.apply ℝ (ℝ × ℝ) v).map_tsum hsumm
  rw [happly]
  have hterm :
      (fun k : ℕ ↦ (((k.factorial : ℝ)⁻¹ • (t • A) ^ k) v)) =
        fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * (t * lam) ^ k) • v := by
    funext k
    rw [smul_apply, hpow k, smul_smul]
  rw [hterm]
  have hreal : Summable fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (t * lam) ^ k := by
    simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial (t * lam)
  rw [hreal.tsum_smul_const]
  congr 1
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  simp [smul_eq_mul]

private lemma saddle_projection_ranks
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} (h : IsHyperbolicSaddleAt V x₀)
    {P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ z : ℝ × ℝ,
      ‖NormedSpace.exp (t • fderiv ℝ V x₀) (P z)‖ ≤ K * Real.exp (-α * t) * ‖z‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ z : ℝ × ℝ,
      ‖NormedSpace.exp (t • fderiv ℝ V x₀) (z - P z)‖ ≤ K * Real.exp (α * t) * ‖z‖)
    (hα : 0 < α) (hP : IsIdempotentElem P) :
    Module.finrank ℝ (LinearMap.range (P : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) = 1 ∧
      Module.finrank ℝ
        (LinearMap.range
          ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
            (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) = 1 := by
  obtain ⟨lam₁, lam₂, v₁, v₂, hlam₁, hlam₂, hv₁, hv₂, heig₁, heig₂⟩ :=
    eigendirections_of_isHyperbolicSaddleAt h
  set Plin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (P : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
  set Qlin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
  have hker : LinearMap.ker Plin = LinearMap.range Qlin := by
    ext w
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Plin, Qlin,
      ContinuousLinearMap.coe_coe, sub_apply, ContinuousLinearMap.id_apply]
    constructor
    · intro hw
      exact ⟨w, by rw [hw, sub_zero]⟩
    · rintro ⟨u, rfl⟩
      have hid : P (P u) = P u := congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ T u) hP
      rw [map_sub, hid, sub_self]
  have hsum :
      Module.finrank ℝ (LinearMap.range Plin) + Module.finrank ℝ (LinearMap.range Qlin) = 2 := by
    rw [← hker, LinearMap.finrank_range_add_finrank_ker Plin, Module.finrank_prod,
      Module.finrank_self]
  have hP_ne_zero : Plin ≠ 0 := by
    intro h0
    have hPv₂ : P v₂ = 0 := congrArg (fun f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) ↦ f v₂) h0
    let T : ℝ := (Real.log ((K : ℝ) + 1) + 1) / (-lam₂ + α)
    have hden : 0 < -lam₂ + α := by linarith [show (0 : ℝ) < α from hα]
    have hT_pos : 0 < T :=
      div_pos (by linarith [Real.log_nonneg (by linarith [K.coe_nonneg] : (1 : ℝ) ≤ K + 1)]) hden
    have hb := hu (-T) (by linarith) v₂
    rw [hPv₂, sub_zero, exp_smul_apply_of_eigenvec heig₂ (-T), norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at hb
    have hle : Real.exp (-T * lam₂) ≤ (K : ℝ) * Real.exp (α * -T) :=
      le_of_mul_le_mul_right hb (norm_pos_iff.mpr hv₂)
    have hprod_exp : Real.exp ((-lam₂ + α) * T) ≤ K := by
      have h1 : Real.exp ((-lam₂ + α) * T) = Real.exp (-T * lam₂) * Real.exp (-(α * -T)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1, Real.exp_neg]
      calc
        Real.exp (-T * lam₂) * (Real.exp (α * -T))⁻¹ ≤
            ((K : ℝ) * Real.exp (α * -T)) * (Real.exp (α * -T))⁻¹ :=
          mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (Real.exp_nonneg _))
        _ = K := by field_simp [(Real.exp_pos _).ne']
    have hgt : (K : ℝ) + 1 < Real.exp ((-lam₂ + α) * T) := by
      have harg : (-lam₂ + α) * T = Real.log ((K : ℝ) + 1) + 1 := by
        dsimp [T]; field_simp [hden.ne']
      rw [harg]
      calc
        (K : ℝ) + 1 = Real.exp (Real.log ((K : ℝ) + 1)) :=
          (Real.exp_log (by linarith [K.coe_nonneg])).symm
        _ < Real.exp (Real.log ((K : ℝ) + 1) + 1) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hQ_ne_zero : Qlin ≠ 0 := by
    intro h0
    have hQv₁ : v₁ - P v₁ = 0 := congrArg (fun f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) ↦ f v₁) h0
    have hPv₁ : P v₁ = v₁ := (sub_eq_zero.mp hQv₁).symm
    let T : ℝ := (Real.log ((K : ℝ) + 1) + 1) / (lam₁ + α)
    have hden : 0 < lam₁ + α := by linarith [show (0 : ℝ) < α from hα]
    have hT_pos : 0 < T :=
      div_pos (by linarith [Real.log_nonneg (by linarith [K.coe_nonneg] : (1 : ℝ) ≤ K + 1)]) hden
    have hb := hs T hT_pos.le v₁
    rw [hPv₁, exp_smul_apply_of_eigenvec heig₁ T, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at hb
    have hle : Real.exp (T * lam₁) ≤ (K : ℝ) * Real.exp (-α * T) :=
      le_of_mul_le_mul_right hb (norm_pos_iff.mpr hv₁)
    have hprod_exp : Real.exp ((lam₁ + α) * T) ≤ K := by
      have h1 : Real.exp ((lam₁ + α) * T) = Real.exp (T * lam₁) * Real.exp (-(-α * T)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1, Real.exp_neg]
      calc
        Real.exp (T * lam₁) * (Real.exp (-α * T))⁻¹ ≤
            ((K : ℝ) * Real.exp (-α * T)) * (Real.exp (-α * T))⁻¹ :=
          mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (Real.exp_nonneg _))
        _ = K := by field_simp [(Real.exp_pos _).ne']
    have hgt : (K : ℝ) + 1 < Real.exp ((lam₁ + α) * T) := by
      have harg : (lam₁ + α) * T = Real.log ((K : ℝ) + 1) + 1 := by
        dsimp [T]; field_simp [hden.ne']
      rw [harg]
      calc
        (K : ℝ) + 1 = Real.exp (Real.log ((K : ℝ) + 1)) :=
          (Real.exp_log (by linarith [K.coe_nonneg])).symm
        _ < Real.exp (Real.log ((K : ℝ) + 1) + 1) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hrP : 0 < Module.finrank ℝ (LinearMap.range Plin) := by
    rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, ne_eq, Submodule.eq_bot_iff]
    intro hall
    exact hP_ne_zero (LinearMap.ext fun v ↦ hall (Plin v) ⟨v, rfl⟩)
  have hrQ : 0 < Module.finrank ℝ (LinearMap.range Qlin) := by
    rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, ne_eq, Submodule.eq_bot_iff]
    intro hall
    exact hQ_ne_zero (LinearMap.ext fun v ↦ hall (Qlin v) ⟨v, rfl⟩)
  exact ⟨by omega, by omega⟩

public section

/-- **Local stable and unstable invariant manifolds of a planar hyperbolic saddle.**
At a hyperbolic saddle `x₀` of a `C^n` (`1 ≤ n`) planar vector field `V`, there exists a
rank-one projection `P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)` commuting with `fderiv ℝ V x₀` such that:
1. Near `x₀`, the local stable manifold is the `C^n` graph
   `{z + gₛ z | z ∈ range P ∩ closedBall 0 ρₛ}` tangent to the 1-dimensional stable subspace
   `range P`, characterizing all forward-trapped solutions in `closedBall 0 rₛ` (and every such
   solution converges to `0` as `t → +∞`).
2. Near `x₀`, the local unstable manifold is the `C^n` graph
   `{z + gᵤ z | z ∈ range (id - P) ∩ closedBall 0 ρᵤ}` tangent to the 1-dimensional unstable
   subspace `range (id - P)`, characterizing all backward-trapped solutions in `closedBall 0 rᵤ`
   (and every such solution converges to `0` as `t → -∞`). -/
theorem exists_planar_saddle_invariant_graphs
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hV : ContDiffAt ℝ n V x₀) (hsaddle : IsHyperbolicSaddleAt V x₀) :
    ∃ (P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      IsIdempotentElem P ∧ Commute (fderiv ℝ V x₀) P ∧
      Module.finrank ℝ (LinearMap.range (P : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) = 1 ∧
      Module.finrank ℝ
        (LinearMap.range
          ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
            (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) = 1 ∧
      (∃ rₛ > 0, ∃ ρₛ > 0, ∃ gₛ : (ℝ × ℝ) → (ℝ × ℝ), ∃ Cₛ : ℝ≥0,
        LipschitzWith Cₛ gₛ ∧ gₛ 0 = 0 ∧ HasFDerivAt gₛ (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ closedBall (0 : ℝ × ℝ) ρₛ, ContDiffAt ℝ n gₛ z) ∧
        (∀ z, P (gₛ z) = 0) ∧ (∀ z, gₛ (P z) = gₛ z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V (x₀ + w)) (Ici 0) ∧
          y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 rₛ)) ∧ ‖P z‖ ≤ ρₛ} =
          (fun z ↦ z + gₛ z) '' (Set.range P ∩ closedBall 0 ρₛ) ∧
        (∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V (x₀ + w)) (Ici 0) →
          MapsTo y (Ici 0) (closedBall 0 rₛ) → Tendsto y atTop (𝓝 0))) ∧
      (∃ rᵤ > 0, ∃ ρᵤ > 0, ∃ gᵤ : (ℝ × ℝ) → (ℝ × ℝ), ∃ Cᵤ : ℝ≥0,
        LipschitzWith Cᵤ gᵤ ∧ gᵤ 0 = 0 ∧ HasFDerivAt gᵤ (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ closedBall (0 : ℝ × ℝ) ρᵤ, ContDiffAt ℝ n gᵤ z) ∧
        (∀ z, (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) (gᵤ z) = 0) ∧
        (∀ z, gᵤ ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) z) = gᵤ z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V (x₀ + w)) (Iic 0) ∧
          y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 rᵤ)) ∧ ‖z - P z‖ ≤ ρᵤ} =
          (fun z ↦ z + gᵤ z) ''
            (Set.range (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) ∩ closedBall 0 ρᵤ) ∧
        (∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V (x₀ + w)) (Iic 0) →
          MapsTo y (Iic 0) (closedBall 0 rᵤ) → Tendsto y atBot (𝓝 0))) := by
  have hx₀ : V x₀ = 0 := hsaddle.1
  have hdet : (planarDerivMatrix V x₀).det < 0 := hsaddle.2.2
  have hA : HasFDerivAt V (fderiv ℝ V x₀) x₀ :=
    (hV.differentiableAt (Nat.cast_ne_zero.mpr (by omega))).hasFDerivAt
  obtain ⟨P, hP, hAP, K, α, _, hα, hs, hu⟩ :=
    (fderiv ℝ V x₀).exists_projection_exponential_bounds_of_charpoly
      (charpoly_roots_re_ne_zero_of_det_trace (Or.inl hdet))
  obtain ⟨hrP, hrQ⟩ := saddle_projection_ranks hsaddle hs hu hα hP
  refine ⟨P, hP, hAP, hrP, hrQ, ?_, ?_⟩
  · exact ContinuousLinearMap.exists_localStableGraph_of_contDiffAt
      (fderiv ℝ V x₀) P hs hu hα hP hAP hn hV hx₀ hA
  · exact ContinuousLinearMap.exists_localUnstableGraph_of_contDiffAt
      (fderiv ℝ V x₀) P hs hu hα hP hAP hn hV hx₀ hA

/-- **Local stable invariant manifold of a planar hyperbolic saddle.** -/
theorem exists_planar_saddle_stable_graph
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hV : ContDiffAt ℝ n V x₀) (hsaddle : IsHyperbolicSaddleAt V x₀) :
    ∃ (P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      IsIdempotentElem P ∧ Commute (fderiv ℝ V x₀) P ∧
      Module.finrank ℝ (LinearMap.range (P : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) = 1 ∧
      ∃ rₛ > 0, ∃ ρₛ > 0, ∃ gₛ : (ℝ × ℝ) → (ℝ × ℝ), ∃ Cₛ : ℝ≥0,
        LipschitzWith Cₛ gₛ ∧ gₛ 0 = 0 ∧ HasFDerivAt gₛ (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ closedBall (0 : ℝ × ℝ) ρₛ, ContDiffAt ℝ n gₛ z) ∧
        (∀ z, P (gₛ z) = 0) ∧ (∀ z, gₛ (P z) = gₛ z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V (x₀ + w)) (Ici 0) ∧
          y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 rₛ)) ∧ ‖P z‖ ≤ ρₛ} =
          (fun z ↦ z + gₛ z) '' (Set.range P ∩ closedBall 0 ρₛ) ∧
        (∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V (x₀ + w)) (Ici 0) →
          MapsTo y (Ici 0) (closedBall 0 rₛ) → Tendsto y atTop (𝓝 0)) := by
  obtain ⟨P, hP, hAP, hrP, _, hstab, _⟩ :=
    exists_planar_saddle_invariant_graphs hn hV hsaddle
  exact ⟨P, hP, hAP, hrP, hstab⟩

/-- **Local unstable invariant manifold of a planar hyperbolic saddle.** -/
theorem exists_planar_saddle_unstable_graph
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hV : ContDiffAt ℝ n V x₀) (hsaddle : IsHyperbolicSaddleAt V x₀) :
    ∃ (P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      IsIdempotentElem P ∧ Commute (fderiv ℝ V x₀) P ∧
      Module.finrank ℝ
        (LinearMap.range
          ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
            (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) = 1 ∧
      ∃ rᵤ > 0, ∃ ρᵤ > 0, ∃ gᵤ : (ℝ × ℝ) → (ℝ × ℝ), ∃ Cᵤ : ℝ≥0,
        LipschitzWith Cᵤ gᵤ ∧ gᵤ 0 = 0 ∧ HasFDerivAt gᵤ (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ closedBall (0 : ℝ × ℝ) ρᵤ, ContDiffAt ℝ n gᵤ z) ∧
        (∀ z, (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) (gᵤ z) = 0) ∧
        (∀ z, gᵤ ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) z) = gᵤ z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V (x₀ + w)) (Iic 0) ∧
          y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 rᵤ)) ∧ ‖z - P z‖ ≤ ρᵤ} =
          (fun z ↦ z + gᵤ z) ''
            (Set.range (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) ∩ closedBall 0 ρᵤ) ∧
        (∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V (x₀ + w)) (Iic 0) →
          MapsTo y (Iic 0) (closedBall 0 rᵤ) → Tendsto y atBot (𝓝 0)) := by
  obtain ⟨P, hP, hAP, _, hrQ, _, hunst⟩ :=
    exists_planar_saddle_invariant_graphs hn hV hsaddle
  exact ⟨P, hP, hAP, hrQ, hunst⟩

end

end Dynamics

namespace PaperLib.Dynamics

public section

export _root_.Dynamics (exists_planar_saddle_invariant_graphs
  exists_planar_saddle_stable_graph exists_planar_saddle_unstable_graph)

end

end PaperLib.Dynamics
