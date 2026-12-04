/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.NearLinearEstimate
public import PaperLib.Analysis.PDE.CoulombEigenfunction.NearPotentialEstimate
import PaperLib.Analysis.PDE.CoulombEigenfunction.DerivativeBootstrapStep
import PaperLib.Analysis.PDE.CoulombEigenfunction.NearPotentialVhat
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Fournais–Sørensen Single-Particle Smoothness and Derivative Bounds

Pure-proof under standard Lean axioms of Fournais–Sørensen (2018) single-particle $C^\infty$
regularity and pointwise
exponentially decaying derivative estimates for exponentially decaying weak eigenfunctions of
multi-center $N$-particle Coulomb Schrödinger operators $H = -\Delta + V$.

For any weak Coulomb eigenfunction $\psi$ satisfying `IsWeakCoulombEigenfunction R Z E ψ`
and `HasExpDecay κ ψ` (`0 < κ`), the continuous Kato representative $\psi'$
(`ψ =ᵐ[volume] ψ'`) is smooth in each particle coordinate $x_i$ on
$\{u \in \mathbb{R}^3 \mid \ell_i(x[i \mapsto u]) > 0\}$
and satisfies for every order $m \in \mathbb{N}$ the pointwise bound
$$
  \|D_{x_i}^m \psi'(\mathbf{x})\|
    \le C_m \, \min(\ell_i(\mathbf{x}), 1)^{-(m - 1)} \, e^{-\kappa \|\mathbf{x}\|},
$$
and in particular for $m \ge 1$ the Fournais–Sørensen bound
$$
  \|D_{x_i}^m \psi'(\mathbf{x})\|
    \le C_m \bigl(1 + \ell_i(\mathbf{x})^{1 - m}\bigr) e^{-\kappa \|\mathbf{x}\|}.
$$

## Main declarations

* `singleDeriv_eq_iteratedFDeriv_updateParticle`: identification of `singleDeriv ψ' i m x` with
  `iteratedFDeriv ℝ m (fun u ↦ ψ' (updateParticle x i u)) (x i)`.
* `IsWeakCoulombEigenfunction.exists_contDiff_singleParticle_expDecay`: single-particle $C^\infty$
  regularity on the particle-regular set and arbitrary-order pointwise derivative bounds with
  exponential decay.
* `IsWeakCoulombEigenfunction.exists_norm_iteratedFDeriv_singleParticle_le_one_add`: Fournais–
  Sørensen form with weight `1 + particleDist R i x ^ (1 - (m : ℤ))` for `1 ≤ m`.
-/

public section
noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace MeasureTheory Metric Real Set TauCeti Topology
open PaperLib.Analysis.PDE.CoulombEigenfunction
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

section DerivativeBounds

/-! ### Single-Particle Derivative Bootstrap Step and Induction -/

private lemma bootstrap_contDiffOn_succ {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {κ : ℝ} (hκ : 0 < κ) {ψ' : Config N → ℂ} {m : ℕ} {B : ℕ → ℝ}
    (hIH : SingleParticleBound R i κ ψ' m B)
    {M_unif K₂ : ℝ} (hM_unif_pos : 0 < M_unif) (hK₂_pos : 0 < K₂)
    (hdq_unif_bd : ∀ {z : Config N}, 0 < rDist R i z → ∀ (a : Fin 3) {s : ℝ},
      s ≠ 0 → |s| ≤ rDist R i z / 4096 →
      ‖dqSingle ψ' i m z a s‖ ≤ M_unif * (rDist R i z)⁻¹ ^ m * Real.exp (-κ * ‖z‖))
    (hdq_cauchy_bd : ∀ {ε : ℝ} {z : Config N},
      0 < ε → ε ≤ 1 / 8192 → 0 < rDist R i z →
      ∀ (a : Fin 3) {s₁ s₂ : ℝ}, s₁ ≠ 0 → s₂ ≠ 0 →
      |s₁| ≤ ε * rDist R i z → |s₂| ≤ ε * rDist R i z →
      ‖dqSingle ψ' i m z a s₁ - dqSingle ψ' i m z a s₂‖ ≤
        K₂ * ε ^ (1 / 2 : ℝ) * (rDist R i z)⁻¹ ^ m * Real.exp (-κ * ‖z‖)) :
    ∀ x₀ : Config N, 0 < rDist R i x₀ →
      ContDiffOn ℝ (m + 1) (fun u ↦ ψ' (x₀ + particleEmbed i u))
        (ball 0 (rDist R i x₀ / 4)) ∧
      ‖singleDeriv ψ' i (m + 1) x₀‖ ≤
        3 * M_unif * (rDist R i x₀)⁻¹ ^ m * Real.exp (-κ * ‖x₀‖) := by
  intro x₀ hx₀
  set r₀ := rDist R i x₀; set ρ₀ := r₀ / 4
  let φ : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦ ψ' (x₀ + particleEmbed i u)
  have hφ_m : ContDiffOn ℝ m φ (ball 0 ρ₀) := hIH.1 x₀ hx₀
  let dq_u : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ →
      ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ := fun a u s ↦
    s⁻¹ • (iteratedFDeriv ℝ m φ (u + s • EuclideanSpace.single a 1) -
      iteratedFDeriv ℝ m φ u)
  set K_loc : ℝ := K₂ * (r₀ / 2)⁻¹ ^ m * (r₀ / 2) ^ (-1 / 2 : ℝ)
  have hK_loc_nn : 0 ≤ K_loc := by positivity
  have hdq_u_cauchy : ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ₀, ∀ a : Fin 3,
      ∀ {s₁ s₂ : ℝ}, 0 < |s₁| → 0 < |s₂| →
        |s₁| ≤ r₀ / 16384 → |s₂| ≤ r₀ / 16384 →
        ‖dq_u a u s₁ - dq_u a u s₂‖ ≤ K_loc * (max |s₁| |s₂|) ^ (1 / 2 : ℝ) := by
    intro u hu a s₁ s₂ hs₁0 hs₂0 hs₁_le hs₂_le
    set z := x₀ + particleEmbed i u
    have hu_n : ‖particleEmbed i u‖ < ρ₀ := by
      rw [norm_particleEmbed]; exact mem_ball_zero_iff.mp hu
    have hrz : r₀ / 2 < rDist R i z := by
      have hlip := abs_rDist_sub_le R i x₀ z
      rw [show x₀ - z = -particleEmbed i u by dsimp [z]; abel, norm_neg] at hlip
      dsimp [ρ₀] at hu_n; linarith [(abs_sub_le_iff.mp hlip).1]
    have hrz_pos : 0 < rDist R i z := lt_trans (by positivity) hrz
    set t : ℝ := max |s₁| |s₂|
    set ε : ℝ := t / (r₀ / 2)
    have ht_pos : 0 < t := lt_of_lt_of_le hs₁0 (le_max_left _ _)
    have hε_pos : 0 < ε := by positivity
    have hε_le : ε ≤ 1 / 8192 := by
      dsimp [ε, t]; rw [div_le_iff₀ (by positivity : 0 < r₀ / 2)]
      exact (max_le hs₁_le hs₂_le).trans (by linarith)
    have hs₁_er : |s₁| ≤ ε * rDist R i z := by
      have h1 : |s₁| ≤ t := le_max_left _ _
      have h2 : t = ε * (r₀ / 2) := by dsimp [ε]; field_simp [hx₀.ne']
      nlinarith [hrz.le]
    have hs₂_er : |s₂| ≤ ε * rDist R i z := by
      have h1 : |s₂| ≤ t := le_max_right _ _
      have h2 : t = ε * (r₀ / 2) := by dsimp [ε]; field_simp [hx₀.ne']
      nlinarith [hrz.le]
    have heq_dq : ∀ s : ℝ, dq_u a u s = dqSingle ψ' i m z a s := fun s ↦ by
      rw [dqSingle_def]
      dsimp only [dq_u, φ, z]
      have h1 : x₀ + particleEmbed i (u + s • EuclideanSpace.single a (1 : ℝ)) =
          x₀ + particleEmbed i u + s • particleEmbed i (EuclideanSpace.single a 1) := by
        rw [particleEmbed_add, particleEmbed_smul, add_assoc]
      rw [← singleDeriv_add_particleEmbed, ← singleDeriv_add_particleEmbed, h1]
    rw [heq_dq s₁, heq_dq s₂]
    have hbd := hdq_cauchy_bd hε_pos hε_le hrz_pos a (abs_pos.mp hs₁0) (abs_pos.mp hs₂0)
      hs₁_er hs₂_er
    have hexp1 : Real.exp (-κ * ‖z‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg z])
    have hinv_r : (rDist R i z)⁻¹ ^ m ≤ (r₀ / 2)⁻¹ ^ m :=
      pow_le_pow_left₀ (inv_nonneg.mpr (rDist_nonneg R i z))
        (inv_anti₀ (by positivity) hrz.le) m
    have hε_rpow : ε ^ (1 / 2 : ℝ) = (r₀ / 2) ^ (-1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
      dsimp [ε]; rw [div_eq_mul_inv, mul_rpow ht_pos.le (by positivity), mul_comm]
      congr 1; rw [← rpow_neg_one (r₀ / 2), ← rpow_mul (by positivity)]; norm_num
    calc ‖dqSingle ψ' i m z a s₁ - dqSingle ψ' i m z a s₂‖
        ≤ K₂ * ε ^ (1 / 2 : ℝ) * (rDist R i z)⁻¹ ^ m * Real.exp (-κ * ‖z‖) := hbd
      _ ≤ K₂ * ε ^ (1 / 2 : ℝ) * (r₀ / 2)⁻¹ ^ m * 1 := by gcongr
      _ = K_loc * t ^ (1 / 2 : ℝ) := by rw [mul_one, hε_rpow]; dsimp [K_loc]; ring
  let g' : Fin 3 → EuclideanSpace ℝ (Fin 3) →
      ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ := fun a u ↦
    Filter.limUnder (𝓝[≠] (0 : ℝ)) (dq_u a u)
  have hg'_tend : ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ₀, ∀ a : Fin 3,
      Tendsto (dq_u a u) (𝓝[≠] (0 : ℝ)) (𝓝 (g' a u)) := fun u hu a ↦ by
    refine tendsto_nhds_limUnder (CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨inferInstance,
      fun η hη ↦ ?_⟩))
    set δ₁ : ℝ := min (r₀ / 16384) ((η / (2 * (K_loc + 1))) ^ 2)
    have hδ₁_pos : 0 < δ₁ := by positivity
    refine ⟨dq_u a u '' (Ioo (-δ₁) δ₁ \ {0}), Filter.image_mem_map (mem_nhdsWithin.mpr
      ⟨Ioo (-δ₁) δ₁, isOpen_Ioo, ⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩, fun y hy ↦ hy⟩), ?_⟩
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    have hy₁_0 : 0 < |y₁| := abs_pos.mpr hy₁.2
    have hy₂_0 : 0 < |y₂| := abs_pos.mpr hy₂.2
    have hy₁_lt : |y₁| < δ₁ := abs_lt.mpr hy₁.1
    have hy₂_lt : |y₂| < δ₁ := abs_lt.mpr hy₂.1
    have h12 := hdq_u_cauchy u hu a hy₁_0 hy₂_0 (hy₁_lt.le.trans (min_le_left _ _))
      (hy₂_lt.le.trans (min_le_left _ _))
    have hmax_lt : max |y₁| |y₂| < (η / (2 * (K_loc + 1))) ^ 2 :=
      (max_lt hy₁_lt hy₂_lt).trans_le (min_le_right _ _)
    have hrpow_lt : (max |y₁| |y₂|) ^ (1 / 2 : ℝ) ≤ η / (2 * (K_loc + 1)) := by
      calc (max |y₁| |y₂|) ^ (1 / 2 : ℝ)
          ≤ ((η / (2 * (K_loc + 1))) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hmax_lt.le (by norm_num)
        _ = η / (2 * (K_loc + 1)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
    have hK_lt : K_loc < K_loc + 1 := by linarith
    calc dist (dq_u a u y₁) (dq_u a u y₂)
        = ‖dq_u a u y₁ - dq_u a u y₂‖ := dist_eq_norm _ _
      _ ≤ K_loc * (max |y₁| |y₂|) ^ (1 / 2 : ℝ) := h12
      _ ≤ K_loc * (η / (2 * (K_loc + 1))) := mul_le_mul_of_nonneg_left hrpow_lt hK_loc_nn
      _ < (K_loc + 1) * (η / (2 * (K_loc + 1))) := mul_lt_mul_of_pos_right hK_lt (by positivity)
      _ = η / 2 := by field_simp [(by positivity : 0 < K_loc + 1).ne']
      _ < η := half_lt_self hη
  have hg'_err : ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ₀, ∀ a : Fin 3,
      ∀ s : ℝ, 0 < |s| → |s| ≤ r₀ / 16384 →
        ‖dq_u a u s - g' a u‖ ≤ K_loc * |s| ^ (1 / 2 : ℝ) := by
    intro u hu a s hs0 hs_le
    have hmem : Ioo (-|s|) |s| \ {0} ∈ 𝓝[≠] (0 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Ioo (-|s|) |s|, isOpen_Ioo, ⟨by linarith, hs0⟩, fun y hy ↦ hy⟩
    have hle_ev : ∀ᶠ y in 𝓝[≠] (0 : ℝ),
        ‖dq_u a u s - dq_u a u y‖ ≤ K_loc * |s| ^ (1 / 2 : ℝ) := by
      filter_upwards [hmem] with y hy
      have hy0 : 0 < |y| := abs_pos.mpr hy.2
      have hy_lt : |y| ≤ |s| := (abs_lt.mpr hy.1).le
      simpa [max_eq_left hy_lt] using hdq_u_cauchy u hu a hs0 hy0 hs_le (hy_lt.trans hs_le)
    exact le_of_tendsto ((continuous_const.sub continuous_id).norm.continuousAt.tendsto.comp
      (hg'_tend u hu a)) hle_ev
  have hg'_cont : ∀ a : Fin 3, ContinuousOn (g' a) (ball 0 ρ₀) := by
    intro a
    rw [Metric.continuousOn_iff]
    intro u₀ hu₀ η hη
    have hgap : 0 < ρ₀ - ‖u₀‖ := sub_pos.mpr (mem_ball_zero_iff.mp hu₀)
    set s : ℝ := min (min (r₀ / 16384) ((ρ₀ - ‖u₀‖) / 4))
      ((η / (3 * (K_loc + 1))) ^ 2)
    have hs_pos : 0 < s := by positivity
    have hs_le1 : s ≤ r₀ / 16384 := (min_le_left _ _).trans (min_le_left _ _)
    have hs_le2 : s ≤ (ρ₀ - ‖u₀‖) / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hs_le3 : K_loc * |s| ^ (1 / 2 : ℝ) ≤ η / 3 := by
      rw [abs_of_pos hs_pos]
      calc K_loc * s ^ (1 / 2 : ℝ)
          ≤ (K_loc + 1) * ((η / (3 * (K_loc + 1))) ^ 2) ^ (1 / 2 : ℝ) := by
            refine mul_le_mul (by linarith) (Real.rpow_le_rpow hs_pos.le
              (min_le_right _ _) (by norm_num)) (by positivity) (by positivity)
        _ = η / 3 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
            norm_num; field_simp [(by positivity : 0 < K_loc + 1).ne']
    have hu₀s :
        u₀ + s • EuclideanSpace.single a (1 : ℝ) ∈
          ball (0 : EuclideanSpace ℝ (Fin 3)) ρ₀ := by
      rw [mem_ball_zero_iff]
      calc ‖u₀ + s • EuclideanSpace.single a (1 : ℝ)‖
          ≤ ‖u₀‖ + ‖s • EuclideanSpace.single a (1 : ℝ)‖ := norm_add_le _ _
        _ = ‖u₀‖ + s := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, norm_euclideanSingle, mul_one]
        _ < ρ₀ := by linarith
    have hcont_m : ContinuousOn (iteratedFDeriv ℝ m φ) (ball 0 ρ₀) :=
      (hφ_m.continuousOn_iteratedFDerivWithin le_rfl isOpen_ball.uniqueDiffOn).congr
        fun v hv ↦ (iteratedFDerivWithin_of_isOpen m isOpen_ball hv).symm
    have hdq_cont : ContinuousAt (fun u ↦ dq_u a u s) u₀ := by
      have h1 : ContinuousAt (fun u ↦ iteratedFDeriv ℝ m φ
            (u + s • EuclideanSpace.single a (1 : ℝ))) u₀ :=
        ContinuousAt.comp (g := iteratedFDeriv ℝ m φ)
          (f := fun u ↦ u + s • EuclideanSpace.single a (1 : ℝ))
          (hcont_m.continuousAt (isOpen_ball.mem_nhds hu₀s))
          ((continuous_id.add continuous_const).continuousAt)
      have h2 : ContinuousAt (iteratedFDeriv ℝ m φ) u₀ :=
        hcont_m.continuousAt (isOpen_ball.mem_nhds hu₀)
      exact (h1.sub h2).const_smul s⁻¹
    obtain ⟨δc, hδc_pos, hδc⟩ := Metric.continuousAt_iff.mp hdq_cont (η / 3) (by positivity)
    refine ⟨min δc ((ρ₀ - ‖u₀‖) / 4), by positivity, fun u hu hdu ↦ ?_⟩
    have h1 : ‖dq_u a u s - g' a u‖ ≤ η / 3 :=
      (hg'_err u hu a s (abs_pos.mpr hs_pos.ne') (by rwa [abs_of_pos hs_pos])).trans hs_le3
    have h2 : ‖dq_u a u₀ s - g' a u₀‖ ≤ η / 3 :=
      (hg'_err u₀ hu₀ a s (abs_pos.mpr hs_pos.ne') (by rwa [abs_of_pos hs_pos])).trans hs_le3
    have h3 : ‖dq_u a u s - dq_u a u₀ s‖ < η / 3 := by
      rw [← dist_eq_norm]; exact hδc (hdu.trans_le (min_le_left _ _))
    rw [dist_eq_norm]
    calc ‖g' a u - g' a u₀‖
        = ‖(g' a u - dq_u a u s) + (dq_u a u s - dq_u a u₀ s) +
            (dq_u a u₀ s - g' a u₀)‖ := by congr 1; abel
      _ ≤ ‖g' a u - dq_u a u s‖ + ‖dq_u a u s - dq_u a u₀ s‖ +
            ‖dq_u a u₀ s - g' a u₀‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖dq_u a u s - g' a u‖ + ‖dq_u a u s - dq_u a u₀ s‖ +
            ‖dq_u a u₀ s - g' a u₀‖ := by
          rw [norm_sub_rev (g' a u), norm_sub_rev (dq_u a u₀ s)]
      _ < η / 3 + η / 3 + η / 3 :=
          add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt h1 h3) h2
      _ = η := by ring
  let L_op : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ := fun u₀ ↦
    ∑ a : Fin 3,
      (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (g' a u₀)
  have hL_hasFDeriv : ∀ u₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ₀,
      HasFDerivAt (iteratedFDeriv ℝ m φ) (L_op u₀) u₀ := by
    intro u₀ hu₀
    set ρ₁ : ℝ := min (ρ₀ - ‖u₀‖) (r₀ / 16384)
    have hρ₁ : 0 < ρ₁ := lt_min (sub_pos.mpr (mem_ball_zero_iff.mp hu₀)) (by positivity)
    have hsub : ball u₀ ρ₁ ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ₀ := fun u hu ↦ by
      rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm] at hu
      calc ‖u‖ = ‖(u - u₀) + u₀‖ := by congr 1; abel
        _ ≤ ‖u - u₀‖ + ‖u₀‖ := norm_add_le _ _
        _ < ρ₁ + ‖u₀‖ := by linarith
        _ ≤ ρ₀ := by linarith [min_le_left (ρ₀ - ‖u₀‖) (r₀ / 16384)]
    refine hasFDerivAt_of_coord_diffQuot_tendsto hρ₁
      (fun a ↦ (hg'_cont a).continuousAt (isOpen_ball.mem_nhds hu₀))
      (η := fun t : ℝ ↦ K_loc * t ^ (1 / 2 : ℝ)) ?_ fun a u hu t ht0 ht_lt ↦
        hg'_err u (hsub hu) a t ht0 (ht_lt.le.trans (min_le_right _ _))
    have h0_val : K_loc * (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := by
      rw [Real.zero_rpow (by norm_num), mul_zero]
    have h_tend : Tendsto (fun t : ℝ ↦ K_loc * t ^ (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ K_loc * t ^ (1 / 2 : ℝ)) :=
        continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))
      simpa [h0_val] using hcont.tendsto (0 : ℝ)
    exact h_tend.mono_left nhdsWithin_le_nhds
  have hL_cont : ContinuousOn (fun u ↦ L_op u) (ball 0 ρ₀) := by
    have hterm : ∀ a : Fin 3, ContinuousOn (fun u ↦
        (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (g' a u))
        (ball 0 ρ₀) := fun a ↦
      (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3))
        (ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ)
        (EuclideanSpace.proj a)).continuous.comp_continuousOn (hg'_cont a)
    have h012 : (fun u ↦ L_op u) = fun u ↦
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (g' 0 u) +
          (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (g' 1 u) +
          (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
            (g' 2 u) := by
      ext1 u; simp [L_op, Fin.sum_univ_three]
    rw [h012]
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  let cL := (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 3)) ℂ).symm
  refine ⟨?_, ?_⟩
  · rw [show (↑m + 1 : ℕ∞ω) = ((m + 1 : ℕ) : ℕ∞ω) from rfl,
      contDiffOn_nat_iff_continuousOn_differentiableOn isOpen_ball.uniqueDiffOn]
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rcases eq_or_lt_of_le hk with rfl | hk_lt
      · have hcont_m1 : ContinuousOn (fun u ↦ cL (L_op u)) (ball 0 ρ₀) :=
          cL.continuous.comp_continuousOn hL_cont
        refine hcont_m1.congr fun u hu ↦ ?_
        rw [iteratedFDerivWithin_of_isOpen (m + 1) isOpen_ball hu]
        ext w
        rw [← Fin.cons_self_tail w, iteratedFDeriv_succ_apply_left, (hL_hasFDeriv u hu).fderiv]
        rfl
      · exact hφ_m.continuousOn_iteratedFDerivWithin
          (by exact_mod_cast Nat.lt_succ_iff.mp hk_lt) isOpen_ball.uniqueDiffOn
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hk_lt
      · intro u hu
        have hev : (fun v ↦ iteratedFDerivWithin ℝ k φ (ball 0 ρ₀) v) =ᶠ[𝓝 u]
            (fun v ↦ iteratedFDeriv ℝ k φ v) :=
          eventually_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦
            iteratedFDerivWithin_of_isOpen k isOpen_ball hv
        exact ((hL_hasFDeriv u hu).differentiableAt.congr_of_eventuallyEq
          hev).differentiableWithinAt
      · exact hφ_m.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hk_lt)
          isOpen_ball.uniqueDiffOn
  · have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 ρ₀ :=
      mem_ball_self (by positivity)
    have hsd_eq : singleDeriv ψ' i (m + 1) x₀ = cL (L_op 0) := by
      ext w
      rw [← Fin.cons_self_tail w, singleDeriv_def, iteratedFDeriv_succ_apply_left,
        (hL_hasFDeriv 0 h0_mem).fderiv]
      rfl
    have hg'0_bd : ∀ a : Fin 3,
        ‖g' a 0‖ ≤ M_unif * r₀⁻¹ ^ m * Real.exp (-κ * ‖x₀‖) := fun a ↦ by
      have hpos_r : 0 < r₀ / 16384 := by positivity
      have hmem : Ioo (-(r₀ / 16384)) (r₀ / 16384) \ {0} ∈ 𝓝[≠] (0 : ℝ) :=
        mem_nhdsWithin.mpr ⟨Ioo (-(r₀ / 16384)) (r₀ / 16384), isOpen_Ioo,
          ⟨neg_lt_zero.mpr hpos_r, hpos_r⟩, fun y hy ↦ hy⟩
      refine le_of_tendsto (hg'_tend 0 h0_mem a).norm ?_
      filter_upwards [hmem] with s hs
      have hs_abs : |s| ≤ r₀ / 4096 := (abs_lt.mpr hs.1).le.trans (by linarith)
      have heq0 : dq_u a 0 s = dqSingle ψ' i m x₀ a s := by
        rw [dqSingle_def]
        dsimp only [dq_u, φ]
        rw [zero_add, ← particleEmbed_smul, singleDeriv_add_particleEmbed, singleDeriv_def]
      rw [heq0]; exact hdq_unif_bd hx₀ a hs.2 hs_abs
    have hLop_norm : ‖L_op 0‖ ≤ 3 * M_unif * r₀⁻¹ ^ m * Real.exp (-κ * ‖x₀‖) := by
      set B_norm : ℝ := M_unif * r₀⁻¹ ^ m * Real.exp (-κ * ‖x₀‖)
      have hB_nn : 0 ≤ B_norm := by positivity
      have hterm_norm : ∀ a : Fin 3,
          ‖(EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (g' a 0)‖ ≤
            B_norm := fun a ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ hB_nn fun v ↦ ?_
        rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
        have hv : ‖(EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v‖ ≤ ‖v‖ :=
          PiLp.norm_apply_le v a
        rw [Real.norm_eq_abs] at hv
        calc |(EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v| * ‖g' a 0‖
            ≤ ‖v‖ * B_norm := mul_le_mul hv (hg'0_bd a) (norm_nonneg _) (norm_nonneg _)
          _ = B_norm * ‖v‖ := mul_comm _ _
      have hsum_eq : L_op 0 = ∑ a : Fin 3,
          (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (g' a 0) := rfl
      rw [hsum_eq]
      refine (norm_sum_le _ _).trans ?_
      have hsum_le : ∑ a : Fin 3,
          ‖(EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (g' a 0)‖ ≤
          ∑ _ : Fin 3, B_norm := Finset.sum_le_sum fun a _ ↦ hterm_norm a
      exact hsum_le.trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B_norm]
        ring)
    have hnorm_cL : ‖cL (L_op 0)‖ = ‖L_op 0‖ := LinearIsometryEquiv.norm_map cL (L_op 0)
    rw [hsd_eq, hnorm_cL]; exact hLop_norm

private lemma singleParticle_bootstrap {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (i : Fin N)
    {E κ C_kato M₀ : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) (hM₀ : 0 ≤ M₀)
    {ψ' : Config N → ℂ} (hcont : Continuous ψ')
    (hdec : ∀ y, ‖ψ' y‖ ≤ M₀ * Real.exp (-κ * ‖y‖))
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    (hres : ∀ lam > 0, ∀ x : Config N,
      ψ' x = yukawaConv lam
        (fun y ↦ ((lam ^ 2 + E - coulombPotential R Z y : ℝ) : ℂ) * ψ' y) x)
    (m : ℕ) :
    ∃ B : ℕ → ℝ, SingleParticleBound R i κ ψ' m B := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ max M₀ 1, fun x₀ _ ↦ ?_, fun k hk ↦ ?_⟩
    · rw [show ((0 : ℕ) : ℕ∞ω) = 0 from rfl, contDiffOn_zero]
      exact (hcont.comp (continuous_const.add (particleEmbedCLM i).continuous)).continuousOn
    · obtain rfl : k = 0 := Nat.le_zero.mp hk
      refine ⟨by positivity, fun x _ ↦ ?_⟩
      simp only [Nat.zero_sub, pow_zero, mul_one]
      have h0 : ‖singleDeriv ψ' i 0 x‖ = ‖ψ' x‖ := by
        refine le_antisymm ?_ ?_
        · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun _ ↦ ?_
          simp [singleDeriv_def]
        · exact le_of_eq (by simp [singleDeriv_def])
      rw [h0]
      exact (hdec x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨C_far, hCfar_pos, hFar⟩ :=
      far_term_smooth_and_bounds R Z i hκ hCk hM₀ hcont hdec hLip m
    obtain ⟨K_fderiv, hKf_pos, K_hold, hKh_pos, K_rem_lip, hKrl_pos, hLin⟩ :=
      near_lin_term_bounds R i hκ hCk hcont hLip hB
    obtain ⟨K_Vi_gen, hKVi_gen_pos, K_Vi_step_gen, hKVis_gen_pos, hVi_gen⟩ :=
      near_Vi_term_bounds R Z i hκ hcont hB
    set K_Vi : ℝ := (128 : ℝ)⁻¹ ^ 2 * K_Vi_gen
    set K_Vi_step : ℝ := (128 : ℝ)⁻¹ ^ 2 * K_Vi_step_gen
    have hKVi_pos : 0 < K_Vi := by positivity
    have hKVis_pos : 0 < K_Vi_step := by positivity
    obtain ⟨K_Vhat, hKVhat_pos, hVhat⟩ :=
      near_Vhat_term_bounds R Z i hκ hcont hB
    set c_sh : ℝ := 2 ^ m * Real.exp κ
    have hc_sh_pos : 0 < c_sh := by positivity
    set Λ : ℝ := max (max (8 * κ + |E| + 1) 1)
      (max (8 * K_Vi * c_sh + 1) (8 * K_Vhat * c_sh + 1))
    have hΛ_far : max (8 * κ + |E| + 1) 1 ≤ Λ := le_max_left _ _
    have hΛ1 : 1 ≤ Λ := le_trans (le_max_right _ _) hΛ_far
    have hVi : ∀ z : Config N, 0 < rDist R i z →
        let r₀ := rDist R i z; let δ := r₀ / 128
        let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
        let g_Vi : Config N → ℂ := fun y ↦
          radialCutoff (16 * δ) (z - y) • (((particlePotential R Z i y : ℝ) : ℂ) * ψ' y)
        let T_Vi : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
          ∫ w, nearYukawaKernel lam (4 * δ) w • g_Vi (z - w + particleEmbed i u)
        ContDiffOn ℝ m T_Vi (ball 0 ρ) ∧
        (∀ {M_bd : ℝ}, 0 ≤ M_bd →
          ∀ (a : Fin 3) {s : ℝ}, s ≠ 0 → |s| ≤ r₀ / 4096 →
          (∀ w : Config N, ‖w‖ < 4 * δ →
            ‖s⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
                (s • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
              M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) →
          ‖s⁻¹ • (iteratedFDeriv ℝ m T_Vi (s • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m T_Vi 0)‖ ≤
            (K_Vi_step + K_Vi * Λ⁻¹ ^ 2 * M_bd) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) ∧
        (∀ {M_bd D_osc ε : ℝ}, 0 ≤ M_bd → 0 ≤ D_osc → 0 < ε → ε ≤ 1 / 8192 →
          (∀ w : Config N, ‖w‖ < 4 * δ →
            ∀ a : Fin 3, ∀ s : ℝ, s ≠ 0 → |s| ≤ 2 * (ε * r₀) →
            ‖s⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
                (s • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
              M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) →
          (∀ w : Config N, ‖w‖ < 4 * δ → ∀ a : Fin 3, ∀ {s₁ s₂ : ℝ},
            s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ ε * r₀ → |s₂| ≤ ε * r₀ →
            ‖s₁⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
                (s₁ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0) -
              s₂⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
                (s₂ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
              D_osc * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) →
          ∀ (a : Fin 3) {s₁ s₂ : ℝ},
            s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ ε * r₀ → |s₂| ≤ ε * r₀ →
            ‖s₁⁻¹ • (iteratedFDeriv ℝ m T_Vi (s₁ • EuclideanSpace.single a 1) -
                iteratedFDeriv ℝ m T_Vi 0) -
              s₂⁻¹ • (iteratedFDeriv ℝ m T_Vi (s₂ • EuclideanSpace.single a 1) -
                iteratedFDeriv ℝ m T_Vi 0)‖ ≤
              (K_Vi_step * (1 + M_bd) * ε + K_Vi * Λ⁻¹ ^ 2 * D_osc) *
                r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) := by
      intro z hz
      set r₀ := rDist R i z; set δ := r₀ / 128; set lam := 128 * Λ / r₀; set ρ := r₀ / 2048
      obtain ⟨hcd, hdq, hosc⟩ := hVi_gen hz (lam := lam) (δ_ker := 4 * δ) (δ_cut := 16 * δ)
        (ρ := ρ) (by positivity) (by positivity) (by positivity) (by positivity)
        (by dsimp [δ, ρ]; linarith) (by dsimp [δ, ρ]; linarith) (by dsimp [ρ]; linarith)
      have hrlam : (r₀ * lam)⁻¹ ^ 2 = (128 : ℝ)⁻¹ ^ 2 * Λ⁻¹ ^ 2 := by
        dsimp [lam]; field_simp [hz.ne', (zero_lt_one.trans_le hΛ1).ne']
      have hΛinv : Λ⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hΛ1)
      refine ⟨hcd, ?_, ?_⟩
      · intro M_bd hM_bd a s hs0 hs hM
        refine (hdq hM_bd a hs0 (hs.trans_lt (by dsimp [ρ]; linarith)) hM).trans ?_
        rw [hrlam]
        have hr_nn : 0 ≤ r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by positivity
        have hstep_le : K_Vi_step_gen * ((128 : ℝ)⁻¹ ^ 2 * Λ⁻¹ ^ 2) ≤ K_Vi_step := by
          calc K_Vi_step_gen * ((128 : ℝ)⁻¹ ^ 2 * Λ⁻¹ ^ 2)
              = K_Vi_step * Λ⁻¹ ^ 2 := by dsimp [K_Vi_step]; ring
            _ ≤ K_Vi_step * 1 := mul_le_mul_of_nonneg_left hΛinv hKVis_pos.le
            _ = K_Vi_step := mul_one _
        have hcalc : (K_Vi_step_gen + K_Vi_gen * M_bd) * ((128 : ℝ)⁻¹ ^ 2 * Λ⁻¹ ^ 2) ≤
            K_Vi_step + K_Vi * Λ⁻¹ ^ 2 * M_bd := by
          calc (K_Vi_step_gen + K_Vi_gen * M_bd) * ((128 : ℝ)⁻¹ ^ 2 * Λ⁻¹ ^ 2)
              = K_Vi_step_gen * ((128 : ℝ)⁻¹ ^ 2 * Λ⁻¹ ^ 2) + K_Vi * Λ⁻¹ ^ 2 * M_bd := by
                dsimp [K_Vi]; ring
            _ ≤ K_Vi_step + K_Vi * Λ⁻¹ ^ 2 * M_bd := add_le_add hstep_le le_rfl
        nlinarith only [hcalc, hr_nn]
      · intro M_bd D_osc ε hM_bd hD_osc hε hε_le hM hD a s₁ s₂ hs₁0 hs₂0 hs₁ hs₂
        have h2η : 2 * (ε * r₀) ≤ ρ := by dsimp [ρ]; nlinarith [hz, hε_le]
        refine (hosc hM_bd hD_osc (mul_pos hε hz) h2η hM hD a hs₁0 hs₂0 hs₁ hs₂).trans ?_
        rw [hrlam, show (ε * r₀) / r₀ = ε by field_simp [hz.ne']]
        have hr_nn : 0 ≤ r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by positivity
        have hstep_le : K_Vi_step_gen * (1 + M_bd) * ε * ((128 : ℝ)⁻¹ ^ 2 * Λ⁻¹ ^ 2) ≤
            K_Vi_step * (1 + M_bd) * ε := by
          calc K_Vi_step_gen * (1 + M_bd) * ε * ((128 : ℝ)⁻¹ ^ 2 * Λ⁻¹ ^ 2)
              = (K_Vi_step * (1 + M_bd) * ε) * Λ⁻¹ ^ 2 := by dsimp [K_Vi_step]; ring
            _ ≤ (K_Vi_step * (1 + M_bd) * ε) * 1 :=
                mul_le_mul_of_nonneg_left hΛinv (by positivity)
            _ = K_Vi_step * (1 + M_bd) * ε := mul_one _
        have hcalc : (K_Vi_step_gen * (1 + M_bd) * ε + K_Vi_gen * D_osc) *
              ((128 : ℝ)⁻¹ ^ 2 * Λ⁻¹ ^ 2) ≤
            K_Vi_step * (1 + M_bd) * ε + K_Vi * Λ⁻¹ ^ 2 * D_osc := by
          calc (K_Vi_step_gen * (1 + M_bd) * ε + K_Vi_gen * D_osc) *
                ((128 : ℝ)⁻¹ ^ 2 * Λ⁻¹ ^ 2)
              = K_Vi_step_gen * (1 + M_bd) * ε * ((128 : ℝ)⁻¹ ^ 2 * Λ⁻¹ ^ 2) +
                  K_Vi * Λ⁻¹ ^ 2 * D_osc := by dsimp [K_Vi]; ring
            _ ≤ K_Vi_step * (1 + M_bd) * ε + K_Vi * Λ⁻¹ ^ 2 * D_osc :=
                add_le_add hstep_le le_rfl
        nlinarith only [hcalc, hr_nn]
    have hΛ_Vi : K_Vi * Λ⁻¹ ^ 2 * c_sh ≤ 1 / 8 := by
      have hΛ_ge : 8 * K_Vi * c_sh ≤ Λ := by
        have := le_trans (le_max_left _ _) (le_max_right (max (8 * κ + |E| + 1) 1)
          (max (8 * K_Vi * c_sh + 1) (8 * K_Vhat * c_sh + 1)))
        linarith
      have hinv_le : Λ⁻¹ ≤ (8 * K_Vi * c_sh)⁻¹ := inv_anti₀ (by positivity) hΛ_ge
      have hsq_le : Λ⁻¹ ^ 2 ≤ Λ⁻¹ := by
        nlinarith [inv_nonneg.mpr (zero_le_one.trans hΛ1), inv_le_one_of_one_le₀ hΛ1]
      calc K_Vi * Λ⁻¹ ^ 2 * c_sh
          ≤ K_Vi * Λ⁻¹ * c_sh := by gcongr
        _ ≤ K_Vi * (8 * K_Vi * c_sh)⁻¹ * c_sh := by gcongr
        _ = 1 / 8 := by field_simp [hKVi_pos.ne', hc_sh_pos.ne']
    have hΛ_Vhat : K_Vhat * Λ⁻¹ * c_sh ≤ 1 / 8 := by
      have hΛ_ge : 8 * K_Vhat * c_sh ≤ Λ := by
        have := le_trans (le_max_right _ _) (le_max_right (max (8 * κ + |E| + 1) 1)
          (max (8 * K_Vi * c_sh + 1) (8 * K_Vhat * c_sh + 1)))
        linarith
      have hinv_le : Λ⁻¹ ≤ (8 * K_Vhat * c_sh)⁻¹ := inv_anti₀ (by positivity) hΛ_ge
      calc K_Vhat * Λ⁻¹ * c_sh
          ≤ K_Vhat * (8 * K_Vhat * c_sh)⁻¹ * c_sh := by gcongr
        _ = 1 / 8 := by field_simp [hKVhat_pos.ne', hc_sh_pos.ne']
    have hΛ_absorb : (K_Vi * Λ⁻¹ ^ 2 + K_Vhat * Λ⁻¹) * c_sh ≤ (1 / 4 : ℝ) := by
      linarith only [hΛ_Vi, hΛ_Vhat]
    obtain ⟨M_unif, hM_unif_pos, hdq_unif_bd⟩ := bootstrap_dq_unif_bound R Z i hκ hCk hM₀
      hcont hdec hLip hres hB hΛ_far (hCfar_pos (m + 1)).le
      (fun z hz ↦ ⟨(hFar hz (rDist_le_one R i z) hΛ_far z).1.of_le
          (by exact_mod_cast (by omega : m + 1 ≤ m + 2)),
        fun u hu ↦ by
          simpa using (hFar hz (rDist_le_one R i z) hΛ_far z).2 (m + 1)
            (by omega) (by omega) u hu⟩)
      hKf_pos.le (fun z hz ↦ ⟨(hLin hΛ_far z hz).1, (hLin hΛ_far z hz).2.1⟩)
      hKVi_pos.le hKVis_pos.le (fun z hz ↦ ⟨(hVi z hz).1, (hVi z hz).2.1⟩)
      hKVhat_pos.le (fun z hz ↦ ⟨(hVhat hΛ1 z hz).1, (hVhat hΛ1 z hz).2.1⟩)
      (by norm_num : (1 / 4 : ℝ) < 1) hΛ_absorb
    obtain ⟨K₂, hK₂_pos, hdq_cauchy_bd⟩ := bootstrap_dq_cauchy_bound R Z i hκ hCk hM₀
      hcont hdec hLip hres hB hΛ_far (hCfar_pos (m + 2)).le
      (fun z hz ↦ ⟨(hFar hz (rDist_le_one R i z) hΛ_far z).1,
        fun u hu ↦ by
          simpa using (hFar hz (rDist_le_one R i z) hΛ_far z).2 (m + 2)
            le_rfl (by omega) u hu⟩)
      hKh_pos.le hKrl_pos.le (fun z hz ↦ ⟨(hLin hΛ_far z hz).1, (hLin hΛ_far z hz).2.2⟩)
      hKVi_pos.le hKVis_pos.le (fun z hz ↦ ⟨(hVi z hz).1, (hVi z hz).2.2⟩)
      hKVhat_pos.le (fun z hz ↦ ⟨(hVhat hΛ1 z hz).1, (hVhat hΛ1 z hz).2.2⟩)
      (by norm_num : (1 / 4 : ℝ) < 1 / 2) hΛ_absorb hM_unif_pos hdq_unif_bd
    have hx₀_res := bootstrap_contDiffOn_succ R i hκ hB hM_unif_pos hK₂_pos
      hdq_unif_bd hdq_cauchy_bd
    refine ⟨fun k ↦ if k = m + 1 then 3 * M_unif else B k,
      fun x₀ hx₀ ↦ (hx₀_res x₀ hx₀).1, fun k hk ↦ ?_⟩
    rcases eq_or_lt_of_le hk with rfl | hk_lt
    · simp only [↓reduceIte, Nat.add_sub_cancel]
      exact ⟨by positivity, fun x₀ hx₀ ↦ (hx₀_res x₀ hx₀).2⟩
    · simp only [hk_lt.ne, ↓reduceIte]
      exact hB.2 k (Nat.lt_succ_iff.mp hk_lt)

/-- Identification of `singleDeriv G i m x` with the order-`m` Fréchet derivative of the
single-particle slice `u ↦ G (updateParticle x i u)` evaluated at `x i`. -/
theorem singleDeriv_eq_iteratedFDeriv_updateParticle {N : ℕ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : Config N → F) (i : Fin N)
    (m : ℕ) (x : Config N) :
    singleDeriv G i m x = iteratedFDeriv ℝ m (fun u ↦ G (updateParticle x i u)) (x i) := by
  have hx : updateParticle x i 0 + particleEmbed i (x i) = x := by
    ext j a; by_cases hj : j = i <;> simp [hj]
  have hfun : (fun v ↦ G (updateParticle x i 0 + particleEmbed i v)) =
      fun v ↦ G (updateParticle x i v) := by
    ext v; congr 1; ext j a; by_cases hj : j = i <;> simp [hj]
  conv_lhs => rw [← hx, singleDeriv_add_particleEmbed, hfun]

/-- Fournais–Sørensen (2018) single-particle $C^\infty$ regularity away from collisions and
exponentially decaying derivative bounds of all orders for exponentially decaying weak Coulomb
eigenfunctions. -/
theorem IsWeakCoulombEigenfunction.exists_contDiff_singleParticle_expDecay {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E κ : ℝ}
    {ψ : Config N → ℂ} (hψ : IsWeakCoulombEigenfunction R Z E ψ)
    (hκ : 0 < κ) (hdec : HasExpDecay κ ψ) :
    ∃ (ψ' : Config N → ℂ) (C : ℕ → ℝ), (∀ m, 0 < C m) ∧
      ψ =ᵐ[volume] ψ' ∧ Continuous ψ' ∧ HasExpDecay κ ψ' ∧
      (∀ (i : Fin N) (x : Config N),
        ContDiffOn ℝ ∞ (fun u ↦ ψ' (updateParticle x i u))
          {u : EuclideanSpace ℝ (Fin 3) | 0 < particleDist R i (updateParticle x i u)}) ∧
      (∀ (m : ℕ) (i : Fin N) (x : Config N), 0 < particleDist R i x →
        ‖iteratedFDeriv ℝ m (fun u ↦ ψ' (updateParticle x i u)) (x i)‖ ≤
          C m * (min (particleDist R i x) 1)⁻¹ ^ (m - 1) * Real.exp (-κ * ‖x‖)) := by
  obtain ⟨ψ', C_kato, hCk_pos, hae, hcont, hdec_exp, hres, hLip, _, _⟩ :=
    hψ.exists_lipschitz_expDecay hκ hdec
  obtain ⟨M₀, hdec'⟩ := (hasExpDecay_def κ ψ').mp hdec_exp
  have hM₀ : 0 ≤ M₀ := by
    have := (norm_nonneg (ψ' 0)).trans (hdec' 0)
    simpa using this
  choose B hB using fun (i : Fin N) (m : ℕ) ↦
    singleParticle_bootstrap R Z i hκ hCk_pos.le hM₀ hcont hdec' hLip hres m
  refine ⟨ψ', fun m ↦ 1 + ∑ i : Fin N, B i m m, fun m ↦ ?_, hae, hcont, hdec_exp, ?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ i : Fin N, B i m m :=
      Finset.sum_nonneg fun i _ ↦ (hB i m).2 m le_rfl |>.1.le
    linarith
  · intro i x
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      {u | 0 < particleDist R i (updateParticle x i u)}
    have hcd_nat : ∀ (n : ℕ) (u₀ : EuclideanSpace ℝ (Fin 3)), u₀ ∈ U →
        ContDiffAt ℝ n (fun u ↦ ψ' (updateParticle x i u)) u₀ := by
      intro n u₀ hu₀
      set x₀ := updateParticle x i u₀
      have hx₀ : 0 < rDist R i x₀ := by
        change 0 < particleDist R i x₀ at hu₀
        simp only [rDist_def, lt_min_iff, zero_lt_one, hu₀, and_true]
      have hcd_loc := (hB i n).1 x₀ hx₀
      have hfun : (fun u ↦ ψ' (updateParticle x i u)) =
          (fun v ↦ ψ' (x₀ + particleEmbed i v)) ∘ (fun u ↦ u - u₀) := by
        ext u; dsimp [x₀]; congr 1
        ext j a; by_cases hj : j = i <;> simp [hj]
      rw [hfun]
      have hcd_at0 : ContDiffAt ℝ n (fun v ↦ ψ' (x₀ + particleEmbed i v)) (u₀ - u₀) := by
        rw [sub_self]
        exact hcd_loc.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
      exact hcd_at0.comp u₀ (f := fun u : EuclideanSpace ℝ (Fin 3) ↦ u - u₀)
        (contDiffAt_id.sub contDiffAt_const)
    intro u₀ hu₀
    have hcd_top : ContDiffAt ℝ ∞ (fun u ↦ ψ' (updateParticle x i u)) u₀ :=
      contDiffAt_infty.mpr fun n ↦ hcd_nat n u₀ hu₀
    exact hcd_top.contDiffWithinAt
  · intro m i x hx
    have hrx : 0 < rDist R i x := by
      simp only [rDist_def, lt_min_iff, zero_lt_one, hx, and_true]
    have hsd := (hB i m).2 m le_rfl |>.2 x hrx
    rw [singleDeriv_eq_iteratedFDeriv_updateParticle] at hsd
    refine hsd.trans ?_
    have hle : B i m m ≤ 1 + ∑ j : Fin N, B j m m := by
      have hmem : B i m m ≤ ∑ j : Fin N, B j m m :=
        Finset.single_le_sum (fun j _ ↦ (hB j m).2 m le_rfl |>.1.le) (Finset.mem_univ i)
      linarith
    have hr_nn : 0 ≤ (rDist R i x)⁻¹ ^ (m - 1) * Real.exp (-κ * ‖x‖) := by positivity
    simpa [rDist_def, mul_assoc] using mul_le_mul_of_nonneg_right hle hr_nn

/-- Fournais–Sørensen (2018) single-particle derivative bound with weight
`1 + particleDist R i x ^ (1 - (m : ℤ))` for `1 ≤ m`. -/
theorem IsWeakCoulombEigenfunction.exists_norm_iteratedFDeriv_singleParticle_le_one_add {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E κ : ℝ}
    {ψ : Config N → ℂ} (hψ : IsWeakCoulombEigenfunction R Z E ψ)
    (hκ : 0 < κ) (hdec : HasExpDecay κ ψ) :
    ∃ (ψ' : Config N → ℂ) (C : ℕ → ℝ), (∀ m, 0 < C m) ∧
      ψ =ᵐ[volume] ψ' ∧ Continuous ψ' ∧ HasExpDecay κ ψ' ∧
      (∀ (i : Fin N) (x : Config N),
        ContDiffOn ℝ ∞ (fun u ↦ ψ' (updateParticle x i u))
          {u : EuclideanSpace ℝ (Fin 3) | 0 < particleDist R i (updateParticle x i u)}) ∧
      (∀ (m : ℕ), 1 ≤ m → ∀ (i : Fin N) (x : Config N), 0 < particleDist R i x →
        ‖iteratedFDeriv ℝ m (fun u ↦ ψ' (updateParticle x i u)) (x i)‖ ≤
          C m * (1 + particleDist R i x ^ (1 - (m : ℤ))) * Real.exp (-κ * ‖x‖)) := by
  obtain ⟨ψ', C, hC_pos, hae, hcont, hdec', hcd, hbd⟩ :=
    hψ.exists_contDiff_singleParticle_expDecay hκ hdec
  refine ⟨ψ', C, hC_pos, hae, hcont, hdec', hcd, fun m hm i x hx ↦ ?_⟩
  refine (hbd m i x hx).trans ?_
  have hwt :
      (min (particleDist R i x) 1)⁻¹ ^ (m - 1) ≤ 1 + particleDist R i x ^ (1 - (m : ℤ)) := by
    by_cases h1 : 1 ≤ particleDist R i x
    · rw [min_eq_right h1, inv_one, one_pow]
      linarith [zpow_nonneg hx.le (1 - (m : ℤ))]
    · push Not at h1
      rw [min_eq_left h1.le]
      have hz : (1 - (m : ℤ)) = -((m - 1 : ℕ) : ℤ) := by omega
      rw [hz, zpow_neg, zpow_natCast, inv_pow]
      linarith
  have hexp_nn : 0 ≤ Real.exp (-κ * ‖x‖) := (Real.exp_pos _).le
  have hC_nn : 0 ≤ C m := (hC_pos m).le
  calc C m * (min (particleDist R i x) 1)⁻¹ ^ (m - 1) * Real.exp (-κ * ‖x‖)
      ≤ C m * (1 + particleDist R i x ^ (1 - (m : ℤ))) * Real.exp (-κ * ‖x‖) := by gcongr

end DerivativeBounds

end CoulombEigenfunction
