/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.WeightedPHarmonic.Regularity

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceCompare
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Strict Positivity of `C¹` Representatives of Positive Weak Weighted `p`-Harmonic Functions

On an arbitrary smooth boundaryless Riemannian manifold $(M, g)$ with $C^3$ potential
$h : M \to \mathbb{R}$, this module upgrades
`exists_c1_and_c3_off_critical_of_isWeakWeightedPHarmonic`
under a.e. positivity $w > 0$ on an open set $\Omega \subseteq M$ to strict pointwise positivity
$w_0(x) > 0$ everywhere on $\Omega$ for the canonical $C^1(\Omega) \cap C^3(\{\nabla w_0 \ne 0\})$
representative $w_0$, without assuming `ContinuousOn w Ω` or any Harnack/dimension restriction:

1. **Nonnegativity on $\Omega$**: since `riemannianVolume I M` is strictly positive on nonempty open
   sets, `w₀ < 0` at a point would yield a nonempty open set where `w₀ < 0`, contradicting
   `0 < w` a.e. on $\Omega$.
2. **Strict positivity via Hopf barrier comparison in coordinates**: if `w₀ c = 0` at some
   `c ∈ Ω`, pulling `w₀` back to a coordinate ball `ball z₀ R` (`dim M = d + 1`) yields a `C¹`
   nonnegative weak metric $p$-harmonic function `v` vanishing at `z₀` and positive a.e. Choosing
   `y₁` near `z₀` with `v y₁ > 0`, testing the weak equation and a divergence-positive exponential
   radial barrier `ψ(y) = exp(-α‖y - y₁‖²) - exp(-α r₂²)` on an annulus around `y₁` containing `z₀`
   with `(c·ψ - v - ε)⁺ ∈ W^{1,p}_0(B_R(z₀))` yields a contradiction by monotonicity of the metric
   $p$-Laplace flux.
3. **Log-transform regularity and PDE without `ContinuousOn w Ω`**
   (`exists_pos_c1_and_c3_off_critical_log_transform_of_isWeakWeightedPHarmonic`): immediately
   produces `w₀ > 0` on $\Omega$ and
   $u = -(p - 1)\ln w_0 \in C^1(\Omega) \cap C^3(\{\nabla u \ne 0\})$
   solving the classical log-$p$-harmonic PDE.
4. **Sharpness and non-vacuity witnesses**: positive witness on `ℝ²` (`w(z) = z 0 + 2`) and
   negative witness (`w(z) = z 0`, which is weak $p$-harmonic on `ball 0 1` and changes sign).

## Main declarations

* `TauCeti.Manifold.exists_pos_c1_and_c3_off_critical_of_isWeakWeightedPHarmonic`
* `TauCeti.Manifold.exists_pos_c1_and_c3_off_critical_log_transform_of_isWeakWeightedPHarmonic`
* `TauCeti.Manifold.isWeakWeightedPHarmonic_pos_witness_euclidean`
* `TauCeti.Manifold.exists_isWeakWeightedPHarmonic_sign_changing_euclidean`
-/

public section

noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Riemannian.Tensor Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

section Positivity

private def eucDiv {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
    (y : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (d + 1))) (fderiv ℝ F y).toLinearMap

private lemma continuousOn_eucDiv {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) : ContinuousOn (eucDiv F) U := by
  let L : (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) →ₗ[ℝ] ℝ :=
    { toFun := fun T ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (d + 1))) T.toLinearMap
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hL : Continuous L := L.continuous_of_finiteDimensional
  exact hL.comp_continuousOn (hF.continuousOn_fderiv_of_isOpen hU le_rfl)

private lemma eucDiv_smul {d : ℕ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {W : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hf : DifferentiableAt ℝ f y) (hW : DifferentiableAt ℝ W y) :
    eucDiv (fun z ↦ f z • W z) y = f y * eucDiv W y + inner ℝ (∇ f y) (W y) := by
  let E_d := EuclideanSpace ℝ (Fin (d + 1))
  have hfd : HasFDerivAt (fun z ↦ f z • W z)
      (f y • fderiv ℝ W y + (fderiv ℝ f y).smulRight (W y)) y :=
    hf.hasFDerivAt.smul hW.hasFDerivAt
  let b := stdOrthonormalBasis ℝ E_d
  rw [eucDiv, hfd.fderiv, eucDiv, LinearMap.trace_eq_sum_inner _ b,
    LinearMap.trace_eq_sum_inner _ b, Finset.mul_sum]
  have hterm : ∀ i,
      inner ℝ (b i) ((f y • fderiv ℝ W y + (fderiv ℝ f y).smulRight (W y)).toLinearMap (b i)) =
        f y * inner ℝ (b i) ((fderiv ℝ W y).toLinearMap (b i)) +
          inner ℝ (∇ f y) (b i) * inner ℝ (b i) (W y) := fun i ↦ by
    change inner ℝ (b i) (f y • fderiv ℝ W y (b i) + (fderiv ℝ f y (b i)) • W y) = _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ← toDual_gradient,
      InnerProductSpace.toDual_apply_apply]
    change f y * inner ℝ (b i) (fderiv ℝ W y (b i)) +
        inner ℝ (∇ f y) (b i) * inner ℝ (b i) (W y) =
      f y * inner ℝ (b i) (fderiv ℝ W y (b i)) +
        inner ℝ (∇ f y) (b i) * inner ℝ (b i) (W y)
    rfl
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  exact b.sum_inner_mul_inner (∇ f y) (W y)

private lemma eucDiv_const_smul {d : ℕ} (c : ℝ)
    {W : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {y : EuclideanSpace ℝ (Fin (d + 1))} (hW : DifferentiableAt ℝ W y) :
    eucDiv (fun z ↦ c • W z) y = c * eucDiv W y := by
  simpa using eucDiv_smul (differentiableAt_const c) hW

private lemma gradient_exp_neg_mul_norm_sq {d : ℕ} (a : ℝ)
    (y₁ y : EuclideanSpace ℝ (Fin (d + 1))) :
    ∇ (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.exp (-a * ‖z - y₁‖ ^ 2)) y =
      -(2 * a * Real.exp (-a * ‖y - y₁‖ ^ 2)) • (y - y₁) := by
  let E_d := EuclideanSpace ℝ (Fin (d + 1))
  have hexp_fd : HasFDerivAt (fun z : E_d ↦ Real.exp (-a * ‖z - y₁‖ ^ 2))
      ((-(2 * a * Real.exp (-a * ‖y - y₁‖ ^ 2))) • innerSL ℝ (y - y₁)) y := by
    refine (((hasFDerivAt_id y).sub_const y₁).norm_sq.const_mul (-a)).exp.congr_fderiv ?_
    ext v
    simp
    ring
  rw [gradient, hexp_fd.fderiv, map_smul]
  have hdual : (InnerProductSpace.toDual ℝ E_d).symm (innerSL ℝ (y - y₁)) = y - y₁ := by
    apply (InnerProductSpace.toDual ℝ E_d).injective
    ext v
    simp
  rw [hdual]

private lemma metricPLaplaceVec_neg_smul {E_d : Type*} [NormedAddCommGroup E_d]
    [InnerProductSpace ℝ E_d] {p s : ℝ} (hs : 0 < s) (T : E_d →L[ℝ] E_d) (ξ : E_d)
    (hq : 0 ≤ inner ℝ (T ξ) ξ) :
    TauCeti.PDE.metricPLaplaceVec p T (-s • ξ) =
      -(s ^ (p - 1)) • TauCeti.PDE.metricPLaplaceVec p T ξ := by
  rw [TauCeti.PDE.metricPLaplaceVec_def, TauCeti.PDE.metricPLaplaceVec_def,
    neg_smul, map_neg, map_smul, inner_neg_left, inner_neg_right, neg_neg,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
    Real.mul_rpow (sq_nonneg s) hq, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le,
    Nat.cast_ofNat, smul_neg, neg_smul, smul_smul, smul_smul]
  congr 2
  rw [mul_right_comm, ← Real.rpow_add_one hs.ne']
  congr 2
  ring

private lemma memLp_of_continuousOn_closedBall {d : ℕ} {F : Type*}
    [NormedAddCommGroup F]
    {z₀ : EuclideanSpace ℝ (Fin (d + 1))} {R : ℝ} {q : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → F}
    (hf : ContinuousOn f (closedBall z₀ R)) :
    MemLp f q (volume.restrict (ball z₀ R)) := by
  have : IsFiniteMeasure (volume.restrict (ball z₀ R)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact isBounded_ball.measure_lt_top⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hf
  exact MemLp.of_bound
    ((hf.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) C
    ((ae_restrict_mem measurableSet_ball).mono fun z hz ↦ hC z (ball_subset_closedBall hz))

private lemma contDiff_exp_neg_mul_norm_sq {d : ℕ} (a : ℝ)
    (y₁ : EuclideanSpace ℝ (Fin (d + 1))) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.exp (-a * ‖y - y₁‖ ^ 2)) := by
  have hnorm : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖y - y₁‖ ^ 2) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖y - y₁‖ ^ 2) =
        fun y ↦ inner ℝ (y - y₁) (y - y₁) := funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
  exact Real.contDiff_exp.comp (contDiff_const.mul hnorm)

private lemma euclidean_positive_barrier_contradiction {d : ℕ} {p : ℝ} (hp : 1 < p)
    {z₀ : EuclideanSpace ℝ (Fin (d + 1))} {R R₀ : ℝ} (hR : 0 < R) (hR_lt : R < R₀)
    {ρh : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (d + 1)) →
      (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))}
    {v : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hρh_cd : ContDiffOn ℝ 1 ρh (ball z₀ R₀))
    (hG_cd : ContDiffOn ℝ 1 G (ball z₀ R₀))
    {m_ρh M_ρh m_G M_G : ℝ} (hmρh : 0 < m_ρh) (hmG : 0 < m_G)
    (hρ_bnd : ∀ z ∈ ball z₀ R, m_ρh ≤ ρh z ∧ ρh z ≤ M_ρh)
    (hG_sym : ∀ z ∈ ball z₀ R, (G z).toLinearMap.IsSymmetric)
    (hG_bnd : ∀ z ∈ ball z₀ R, ∀ ξ,
      m_G * ‖ξ‖ ^ 2 ≤ inner ℝ (G z ξ) ξ ∧ inner ℝ (G z ξ) ξ ≤ M_G * ‖ξ‖ ^ 2)
    (hv_cd : ContDiffOn ℝ 1 v (ball z₀ R₀))
    (hv_z₀ : v z₀ = 0)
    (hv_nn : ∀ z ∈ ball z₀ R, 0 ≤ v z)
    (hv_pos_ae : ∀ᵐ z ∂volume.restrict (ball z₀ R), 0 < v z)
    (hv_sol : ∀ φ : 𝓓(⟨ball z₀ R, isOpen_ball⟩, ℝ),
      ∫ z in ball z₀ R,
          ⟪ρh z • TauCeti.PDE.metricPLaplaceVec p (G z) (∇ v z),
            ∇ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) z⟫_ℝ = 0) :
    False := by
  classical
  let E_d := EuclideanSpace ℝ (Fin (d + 1))
  let B : Opens E_d := ⟨ball z₀ R, isOpen_ball⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_fact : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
  have hB_fin : volume (B : Set E_d) ≠ ⊤ := isBounded_ball.measure_lt_top.ne
  -- Step 1: Pick `y₁ ∈ ball z₀ (R / 3)` with `0 < v y₁`, then build the annulus around `y₁`.
  have hsub_R3 : ball z₀ (R / 3) ⊆ ball z₀ R := ball_subset_ball (by linarith)
  have hv_pos_R3 : ∀ᵐ z ∂volume.restrict (ball z₀ (R / 3)), 0 < v z :=
    ae_restrict_of_ae_restrict_of_subset hsub_R3 hv_pos_ae
  have : NeZero (volume.restrict (ball z₀ (R / 3))) := ⟨fun h0 ↦
    (Metric.measure_ball_pos volume z₀ (show (0 : ℝ) < R / 3 by positivity)).ne' (by
      have h := congrArg (fun ν : Measure E_d ↦ ν Set.univ) h0
      rw [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at h
      exact h)⟩
  obtain ⟨y₁, hy₁_ball, hy₁_pos⟩ :=
    ((ae_restrict_mem measurableSet_ball).and hv_pos_R3).exists
  have hy₁_ne_z₀ : y₁ ≠ z₀ := fun heq ↦ by rw [heq, hv_z₀] at hy₁_pos; exact lt_irrefl 0 hy₁_pos
  let d₁ : ℝ := ‖y₁ - z₀‖
  have hd₁_pos : 0 < d₁ := norm_pos_iff.mpr (sub_ne_zero.mpr hy₁_ne_z₀)
  have hd₁_lt : d₁ < R / 3 := by simpa [d₁, dist_eq_norm] using mem_ball.mp hy₁_ball
  let δ : ℝ := v y₁ / 2
  have hδ_pos : 0 < δ := half_pos hy₁_pos
  have hy₁_R₀ : y₁ ∈ ball z₀ R₀ := (hsub_R3.trans (ball_subset_ball hR_lt.le)) hy₁_ball
  have hv_cont_y₁ : ContinuousAt v y₁ :=
    hv_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds hy₁_R₀)
  obtain ⟨r_c, hrc_pos, hrc_sub⟩ := Metric.continuousAt_iff.mp hv_cont_y₁ δ hδ_pos
  let r₁ : ℝ := min (r_c / 2) (min (d₁ / 2) (R / 6))
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hrc_pos) (lt_min (half_pos hd₁_pos) (by positivity))
  have hr₁_rc : r₁ < r_c := (min_le_left _ _).trans_lt (half_lt_self hrc_pos)
  have hr₁_d₁ : r₁ < d₁ :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hd₁_pos))
  have hv_closedBall : ∀ y ∈ closedBall y₁ r₁, δ ≤ v y := fun y hy ↦ by
    have hlt := hrc_sub (lt_of_le_of_lt (mem_closedBall.mp hy) hr₁_rc)
    rw [Real.dist_eq] at hlt
    dsimp [δ] at hlt ⊢; linarith [(abs_lt.mp hlt).1]
  let r₂ : ℝ := d₁ + R / 6
  have hr₁_r₂ : r₁ < r₂ := hr₁_d₁.trans (lt_add_of_pos_right d₁ (by positivity))
  have hr₂_sub : closedBall y₁ r₂ ⊆ ball z₀ R := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖y - y₁‖ ≤ r₂ := by simpa [dist_eq_norm] using mem_closedBall.mp hy
    calc ‖y - z₀‖ ≤ ‖y - y₁‖ + ‖y₁ - z₀‖ := norm_sub_le_norm_sub_add_norm_sub y y₁ z₀
      _ ≤ r₂ + d₁ := by dsimp [d₁]; gcongr
      _ = 2 * d₁ + R / 6 := by dsimp [r₂]; ring
      _ < 2 * (R / 3) + R / 6 := by linarith
      _ < R := by linarith
  have hz₀_dist : dist z₀ y₁ = d₁ := by rw [dist_eq_norm, norm_sub_rev]
  let A_ring : Set E_d := closedBall y₁ r₂ \ ball y₁ r₁
  have hA_compact : IsCompact A_ring := (isCompact_closedBall y₁ r₂).diff isOpen_ball
  have hA_sub_B : A_ring ⊆ ball z₀ R := sdiff_subset.trans hr₂_sub
  have hz₀_A : z₀ ∈ A_ring := ⟨mem_closedBall.mpr (by rw [hz₀_dist]; dsimp [r₂]; linarith),
    fun hz ↦ by rw [mem_ball, hz₀_dist] at hz; exact (lt_irrefl _ (hr₁_d₁.trans hz))⟩
  -- Step 2: Define radial flux `W` on `U_W = ball z₀ R \ closedBall y₁ (r₁ / 2)`.
  let U_W : Set E_d := ball z₀ R \ closedBall y₁ (r₁ / 2)
  have hU_W_open : IsOpen U_W := isOpen_ball.sdiff isClosed_closedBall
  have hA_sub_UW : A_ring ⊆ U_W := fun y hy ↦ ⟨hr₂_sub hy.1, fun hcb ↦ by
    have h1 : r₁ ≤ ‖y - y₁‖ := by simpa [dist_eq_norm, not_lt] using hy.2
    have h2 : ‖y - y₁‖ ≤ r₁ / 2 := by simpa [dist_eq_norm] using mem_closedBall.mp hcb
    linarith⟩
  let W : E_d → E_d := fun y ↦ ρh y • TauCeti.PDE.metricPLaplaceVec p (G y) (y - y₁)
  have hq_pos : ∀ y ∈ U_W, 0 < inner ℝ (G y (y - y₁)) (y - y₁) := fun y hy ↦ by
    have hyB : y ∈ ball z₀ R := hy.1
    have hny : r₁ / 2 < ‖y - y₁‖ := by simpa [dist_eq_norm, not_le] using hy.2
    exact lt_of_lt_of_le (mul_pos hmG (sq_pos_of_pos (lt_trans (half_pos hr₁_pos) hny)))
      (hG_bnd y hyB (y - y₁)).1
  have hW_cd : ContDiffOn ℝ 1 W U_W := fun y hy ↦ by
    have hyR₀ : y ∈ ball z₀ R₀ := ball_subset_ball hR_lt.le hy.1
    have hρy : ContDiffAt ℝ 1 ρh y := hρh_cd.contDiffAt (isOpen_ball.mem_nhds hyR₀)
    have hGy : ContDiffAt ℝ 1 G y := hG_cd.contDiffAt (isOpen_ball.mem_nhds hyR₀)
    have hsuby : ContDiffAt ℝ 1 (fun z : E_d ↦ z - y₁) y :=
      (contDiff_id.sub contDiff_const).contDiffAt
    have hGsub : ContDiffAt ℝ 1 (fun z : E_d ↦ G z (z - y₁)) y := hGy.clm_apply hsuby
    have hpow : ContDiffAt ℝ 1 (fun z : E_d ↦
        (inner ℝ (G z (z - y₁)) (z - y₁)) ^ ((p - 2) / 2)) y :=
      (Real.contDiffAt_rpow_const (n := 1) (p := (p - 2) / 2)
        (Or.inl (hq_pos y hy).ne')).comp (g := fun t : ℝ ↦ t ^ ((p - 2) / 2))
        y (hGsub.inner ℝ hsuby)
    have hW_eq : W = fun z ↦ ρh z •
        ((inner ℝ (G z (z - y₁)) (z - y₁)) ^ ((p - 2) / 2) • G z (z - y₁)) := by
      funext z; simp only [W, TauCeti.PDE.metricPLaplaceVec_def]
    rw [hW_eq]
    exact (hρy.smul (hpow.smul hGsub)).contDiffWithinAt
  have hdivW_cont : ContinuousOn (eucDiv W) U_W := continuousOn_eucDiv hU_W_open hW_cd
  obtain ⟨M_W0, hM_W0⟩ := hA_compact.exists_bound_of_continuousOn (hdivW_cont.mono hA_sub_UW)
  let M_W : ℝ := max M_W0 0
  have hdivW_bd : ∀ y ∈ A_ring, |eucDiv W y| ≤ M_W := fun y hy ↦ by
    simpa only [Real.norm_eq_abs] using (hM_W0 y hy).trans (le_max_left _ _)
  let c₀ : ℝ := m_ρh * (m_G * r₁ ^ 2) ^ (p / 2)
  have hc₀_pos : 0 < c₀ :=
    mul_pos hmρh (Real.rpow_pos_of_pos (mul_pos hmG (sq_pos_of_pos hr₁_pos)) _)
  have hinnerW_ge : ∀ y ∈ A_ring, c₀ ≤ inner ℝ (y - y₁) (W y) := fun y hy ↦ by
    have hyB : y ∈ ball z₀ R := hr₂_sub hy.1
    have hny : r₁ ≤ ‖y - y₁‖ := by simpa [dist_eq_norm, not_lt] using hy.2
    have hmg_nn : 0 ≤ m_G * r₁ ^ 2 := (mul_pos hmG (sq_pos_of_pos hr₁_pos)).le
    have hq_ge : m_G * r₁ ^ 2 ≤ inner ℝ (G y (y - y₁)) (y - y₁) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁_pos.le hny 2) hmG.le).trans
        (hG_bnd y hyB (y - y₁)).1
    have heq : inner ℝ (y - y₁) (W y) =
        ρh y * inner ℝ (G y (y - y₁)) (y - y₁) ^ (p / 2) := by
      dsimp only [W]
      rw [TauCeti.PDE.metricPLaplaceVec_def, real_inner_smul_right, real_inner_smul_right]
      have hq_comm : ⟪y - y₁, (G y) (y - y₁)⟫_ℝ = ⟪(G y) (y - y₁), y - y₁⟫_ℝ :=
        real_inner_comm _ _
      simp_rw [← hq_comm]
      have hq_pos_y : 0 < ⟪y - y₁, (G y) (y - y₁)⟫_ℝ := by
        rw [hq_comm]; exact hq_pos y (hA_sub_UW hy)
      rw [← Real.rpow_add_one hq_pos_y.ne' ((p - 2) / 2)]
      congr 2; ring
    rw [heq]
    exact mul_le_mul (hρ_bnd y hyB).1 (Real.rpow_le_rpow hmg_nn hq_ge (by positivity))
      (Real.rpow_nonneg hmg_nn _) (hmρh.le.trans (hρ_bnd y hyB).1)
  -- Step 3: Exponential barrier `ψ` with positive divergence on `A_ring`.
  let α : ℝ := (M_W + 1) / (2 * (p - 1) * c₀) + 1
  have hα_pos : 0 < α := by positivity
  have hα_ge : M_W + 1 ≤ 2 * (p - 1) * α * c₀ := by
    have hdenom : 0 < 2 * (p - 1) * c₀ := by positivity
    calc M_W + 1 = 2 * (p - 1) * ((M_W + 1) / (2 * (p - 1) * c₀)) * c₀ := by
          field_simp [hdenom.ne']
      _ ≤ 2 * (p - 1) * α * c₀ := by gcongr; dsimp [α]; linarith
  let ψ : E_d → ℝ := fun y ↦ Real.exp (-α * ‖y - y₁‖ ^ 2) - Real.exp (-α * r₂ ^ 2)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (contDiff_exp_neg_mul_norm_sq α y₁).sub contDiff_const
  have hψ_le_one : ∀ y, ψ y ≤ 1 := fun y ↦ by
    dsimp [ψ]
    have hexp1 : Real.exp (-α * ‖y - y₁‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα_pos.le) (sq_nonneg _))
    linarith [Real.exp_pos (-α * r₂ ^ 2)]
  have hψ_nonpos_out : ∀ y, r₂ ≤ ‖y - y₁‖ → ψ y ≤ 0 := fun y hy ↦ by
    dsimp [ψ]
    rw [sub_nonpos, Real.exp_le_exp]
    have hsq : r₂ ^ 2 ≤ ‖y - y₁‖ ^ 2 := pow_le_pow_left₀ (hr₁_pos.le.trans hr₁_r₂.le) hy 2
    nlinarith
  have hψ_z₀_pos : 0 < ψ z₀ := by
    dsimp [ψ]
    rw [sub_pos, Real.exp_lt_exp]
    have hz : ‖z₀ - y₁‖ ^ 2 < r₂ ^ 2 := by
      have h1 : ‖z₀ - y₁‖ = d₁ := by simpa [dist_eq_norm] using hz₀_dist
      rw [h1]
      exact pow_lt_pow_left₀ (by dsimp [r₂]; linarith) hd₁_pos.le two_ne_zero
    nlinarith
  let c : ℝ := δ / 2
  have hc_pos : 0 < c := half_pos hδ_pos
  let ε : ℝ := c * ψ z₀ / 2
  have hε_pos : 0 < ε := by positivity
  let f : E_d → ℝ := fun y ↦ Real.exp (-(p - 1) * α * ‖y - y₁‖ ^ 2)
  have hf_cd : ContDiff ℝ ∞ f := by
    convert contDiff_exp_neg_mul_norm_sq ((p - 1) * α) y₁ using 3; ring
  let F : E_d → E_d := fun y ↦ ρh y • TauCeti.PDE.metricPLaplaceVec p (G y) (c • ∇ ψ y)
  have hF_eq : ∀ y ∈ U_W, F y = -((2 * α * c) ^ (p - 1)) • (f y • W y) := fun y hy ↦ by
    have hgrad_ψ : ∇ ψ y = -(2 * α * Real.exp (-α * ‖y - y₁‖ ^ 2)) • (y - y₁) := by
      have hsub_g : ∇ ψ y =
          ∇ (fun z : E_d ↦ Real.exp (-α * ‖z - y₁‖ ^ 2)) y := by
        rw [gradient, gradient, fderiv_sub_const]
      rw [hsub_g, gradient_exp_neg_mul_norm_sq]
    let s : ℝ := 2 * α * c * Real.exp (-α * ‖y - y₁‖ ^ 2)
    have hs_pos : 0 < s := by positivity
    have hsm : c • ∇ ψ y = -s • (y - y₁) := by
      rw [hgrad_ψ, smul_smul]
      congr 1; dsimp [s]; ring
    have hs_pow : s ^ (p - 1) = (2 * α * c) ^ (p - 1) * f y := by
      dsimp [s, f]
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    dsimp only [F, W]
    rw [hsm, metricPLaplaceVec_neg_smul hs_pos (G y) (y - y₁) (hq_pos y hy).le, hs_pow,
      smul_smul, smul_smul, smul_smul]
    congr 1; ring
  have hF_cd : ContDiffOn ℝ 1 F U_W := fun y hy ↦ by
    have hcongr : F =ᶠ[𝓝 y] fun z ↦ -((2 * α * c) ^ (p - 1)) • (f z • W z) :=
      Filter.mem_of_superset (hU_W_open.mem_nhds hy) hF_eq
    have hrhs : ContDiffAt ℝ 1 (fun z ↦ -((2 * α * c) ^ (p - 1)) • (f z • W z)) y :=
      ((hf_cd.contDiffAt.of_le (by simp)).smul
        (hW_cd.contDiffAt (hU_W_open.mem_nhds hy))).const_smul _
    exact (hrhs.congr_of_eventuallyEq hcongr).contDiffWithinAt
  have hdivF_pos : ∀ y ∈ A_ring, 0 < eucDiv F y := fun y hy ↦ by
    have hyUW : y ∈ U_W := hA_sub_UW hy
    have hcongr : F =ᶠ[𝓝 y] fun z ↦ -((2 * α * c) ^ (p - 1)) • (f z • W z) :=
      Filter.mem_of_superset (hU_W_open.mem_nhds hyUW) hF_eq
    have hf_diff : DifferentiableAt ℝ f y := (hf_cd.differentiable (by simp)) y
    have hW_diff : DifferentiableAt ℝ W y := (hW_cd.differentiableOn one_ne_zero).differentiableAt
      (hU_W_open.mem_nhds hyUW)
    have hev_div : eucDiv F y = -((2 * α * c) ^ (p - 1)) * eucDiv (fun z ↦ f z • W z) y := by
      rw [eucDiv, hcongr.fderiv_eq]
      exact eucDiv_const_smul (-((2 * α * c) ^ (p - 1))) (hf_diff.smul hW_diff)
    have hgrad_f : ∇ f y = -(2 * (p - 1) * α * f y) • (y - y₁) := by
      have hf_eq : f = fun z ↦ Real.exp (-((p - 1) * α) * ‖z - y₁‖ ^ 2) :=
        funext fun z ↦ by dsimp [f]; congr 2; ring
      have h_exp : Real.exp (-((p - 1) * α) * ‖y - y₁‖ ^ 2) = f y := by
        dsimp [f]; congr 2; ring
      calc ∇ f y = ∇ (fun z ↦ Real.exp (-((p - 1) * α) * ‖z - y₁‖ ^ 2)) y := by rw [hf_eq]
        _ = -(2 * ((p - 1) * α) * Real.exp (-((p - 1) * α) * ‖y - y₁‖ ^ 2)) • (y - y₁) :=
              gradient_exp_neg_mul_norm_sq ((p - 1) * α) y₁ y
        _ = -(2 * (p - 1) * α * f y) • (y - y₁) := by rw [h_exp]; congr 1; ring
    rw [hev_div, eucDiv_smul hf_diff hW_diff, hgrad_f, real_inner_smul_left]
    have hfac_eq : -((2 * α * c) ^ (p - 1)) *
        (f y * eucDiv W y + -(2 * (p - 1) * α * f y) * inner ℝ (y - y₁) (W y)) =
        (2 * α * c) ^ (p - 1) * f y *
          (2 * (p - 1) * α * inner ℝ (y - y₁) (W y) - eucDiv W y) := by ring
    rw [hfac_eq]
    have hpos1 : 0 < (2 * α * c) ^ (p - 1) * f y := by dsimp [f]; positivity
    have hpos2 : 0 < 2 * (p - 1) * α * inner ℝ (y - y₁) (W y) - eucDiv W y := by
      have h1 : M_W + 1 ≤ 2 * (p - 1) * α * inner ℝ (y - y₁) (W y) :=
        hα_ge.trans (mul_le_mul_of_nonneg_left (hinnerW_ge y hy) (by positivity))
      linarith [(abs_le.mp (hdivW_bd y hy)).2]
    exact mul_pos hpos1 hpos2
  -- Step 4: Smooth cutoff `η` around `A_ring` inside `U_W`, and test function `u_ε ∈ W^{1,p}_0(B)`.
  obtain ⟨η, hη_cd, -, hη_one, hη_cpt, hη_ts⟩ :=
    hA_compact.exists_contDiff_cutoff_eventuallyEq_one hU_W_open hA_sub_UW
  let F_cut : E_d → E_d := fun y ↦ if y ∈ U_W then η y • F y else 0
  have hFcut_cd : ContDiff ℝ 1 F_cut := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport η
    · have hyUW : y ∈ U_W := hη_ts hy
      have hev : F_cut =ᶠ[𝓝 y] fun z ↦ η z • F z :=
        Filter.mem_of_superset (hU_W_open.mem_nhds hyUW) fun z hz ↦ by simp [F_cut, hz]
      exact ((hη_cd.contDiffAt.of_le (by simp)).smul
        (hF_cd.contDiffAt (hU_W_open.mem_nhds hyUW))).congr_of_eventuallyEq hev
    · have hev : F_cut =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hy] with z hz
        dsimp only [F_cut]
        split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hz]
      exact (contDiffAt_const (c := (0 : E_d))).congr_of_eventuallyEq hev
  have hFcut_cpt : HasCompactSupport F_cut :=
    hη_cpt.of_isClosed_subset (isClosed_tsupport F_cut) <|
      closure_minimal (fun y hy ↦ subset_tsupport η (by
        intro h0; apply hy; dsimp only [F_cut]; split_ifs <;> simp [h0])) (isClosed_tsupport η)
  have hFcut_A : ∀ y ∈ A_ring, F_cut =ᶠ[𝓝 y] F := fun y hy ↦ by
    filter_upwards [hU_W_open.mem_nhds (hA_sub_UW hy), hη_one y hy] with z hz hηz
    simp [F_cut, hz, hηz]
  have hdivFcut_cont : Continuous (eucDiv F_cut) :=
    continuousOn_univ.mp (continuousOn_eucDiv isOpen_univ hFcut_cd.contDiffOn)
  have hdivFcut_cpt : HasCompactSupport (eucDiv F_cut) :=
    hFcut_cpt.of_isClosed_subset (isClosed_tsupport _) <|
      closure_minimal (fun y hy ↦ by
        by_contra hn; apply hy
        simp [eucDiv, fderiv_of_notMem_tsupport ℝ hn]) (isClosed_tsupport F_cut)
  -- Construct `vW, ψW ∈ W1p volume B p` and `u_ε := W1p.posPartAbove`.
  have hv_memLp : MemLp v (ENNReal.ofReal p) (volume.restrict B) :=
    memLp_of_continuousOn_closedBall (hv_cd.continuousOn.mono
      (closedBall_subset_ball hR_lt))
  have hgv_cd : ContinuousOn (∇ v) (closedBall z₀ R) :=
    (InnerProductSpace.toDual ℝ E_d).symm.continuous.comp_continuousOn
      ((hv_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono (closedBall_subset_ball hR_lt))
  have hgv_memLp : MemLp (∇ v) (ENNReal.ofReal p) (volume.restrict B) :=
    memLp_of_continuousOn_closedBall hgv_cd
  have hv_weak : TauCeti.HasWeakFDerivOn volume B v (fun z ↦ innerSL ℝ (∇ v z)) := by
    have heq : (fun z ↦ innerSL ℝ (∇ v z)) = fderiv ℝ v :=
      funext fun z ↦ by
        ext w; change inner ℝ (∇ v z) w = (fderiv ℝ v z) w; rw [← toDual_gradient]; rfl
    rw [heq]
    exact TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hv_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
        (ball_subset_ball hR_lt.le) |>.locallyIntegrableOn measurableSet_ball)
      fun z hz ↦ (hv_cd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball hR_lt.le hz))
  let vW : TauCeti.W1p volume B (ENNReal.ofReal p) :=
    TauCeti.W1p.mk (hv_memLp.toLp v) (hgv_memLp.toLp (∇ v))
      ((hv_weak.congr_ae hv_memLp.coeFn_toLp.symm).congr_ae_deriv
        (hgv_memLp.coeFn_toLp.mono fun _ h ↦ congrArg (innerSL ℝ) h.symm))
  have hgψ_cd : ContinuousOn (∇ ψ) (closedBall z₀ R) :=
    (InnerProductSpace.toDual ℝ E_d).symm.continuous.comp_continuousOn
      (hψ_cd.continuous_fderiv (by simp)).continuousOn
  have hgψ_memLp : MemLp (∇ ψ) (ENNReal.ofReal p) (volume.restrict B) :=
    memLp_of_continuousOn_closedBall hgψ_cd
  let ψW : TauCeti.W1p volume B (ENNReal.ofReal p) :=
    TauCeti.W1p.mk
      ((memLp_of_continuousOn_closedBall hψ_cd.continuous.continuousOn).toLp ψ)
      (hgψ_memLp.toLp (∇ ψ))
      (((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
          (hψ_cd.of_le (by simp)).contDiffOn).congr_ae (MemLp.coeFn_toLp _).symm).congr_ae_deriv
        ((MemLp.coeFn_toLp _).mono fun _ h ↦ congrArg (innerSL ℝ) h.symm))
  let h_W := c • ψW - vW
  let u_ε := TauCeti.W1p.posPartAbove hp_ne_top hε_pos.le h_W
  have hhW_val : ⇑(TauCeti.W1p.value h_W) =ᵐ[volume.restrict B] fun y ↦ c * ψ y - v y := by
    have hsm : ⇑(TauCeti.W1p.value (c • ψW)) =ᵐ[volume.restrict B] fun y ↦ c * ψ y := by
      filter_upwards [TauCeti.W1p.value_smul_ae c ψW,
        (memLp_of_continuousOn_closedBall hψ_cd.continuous.continuousOn).coeFn_toLp] with y h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, TauCeti.W1p.value_mk, h2]
    have hv_val : ⇑(TauCeti.W1p.value vW) =ᵐ[volume.restrict B] v := by
      simpa only [vW, TauCeti.W1p.value_mk] using hv_memLp.coeFn_toLp
    filter_upwards [TauCeti.W1p.value_sub_ae (c • ψW) vW, hsm, hv_val] with y h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hhW_grad : ⇑(TauCeti.W1p.gradient h_W) =ᵐ[volume.restrict B] fun y ↦ c • ∇ ψ y - ∇ v y := by
    have hgrad_smul : TauCeti.W1p.gradient (c • ψW) = c • TauCeti.W1p.gradient ψW := by
      rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
    have hψ_grad : ⇑(TauCeti.W1p.gradient ψW) =ᵐ[volume.restrict B] ∇ ψ := by
      simpa only [ψW, TauCeti.W1p.gradient_mk] using hgψ_memLp.coeFn_toLp
    have hvg' : ⇑(TauCeti.W1p.gradient vW) =ᵐ[volume.restrict B] ∇ v := by
      simpa only [vW, TauCeti.W1p.gradient_mk] using hgv_memLp.coeFn_toLp
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (c • ψW)) (TauCeti.W1p.gradient vW),
      Lp.coeFn_smul c (TauCeti.W1p.gradient ψW),
      hψ_grad, hvg'] with y hsub hsm hψg hvg
    rw [TauCeti.W1p.gradient_sub, hsub, Pi.sub_apply, hgrad_smul, hsm, Pi.smul_apply, hψg, hvg]
  have huε_val : ⇑(TauCeti.W1p.value u_ε) =ᵐ[volume.restrict B]
      fun y ↦ max (c * ψ y - v y - ε) 0 := by
    filter_upwards [TauCeti.W1p.value_posPartAbove_ae hp_ne_top hε_pos.le h_W, hhW_val]
      with y h1 h2
    rw [h1, h2]
  have huε_grad : ⇑(TauCeti.W1p.gradient u_ε) =ᵐ[volume.restrict B]
      {y | ε < c * ψ y - v y}.indicator (fun y ↦ c • ∇ ψ y - ∇ v y) := by
    filter_upwards [TauCeti.W1p.gradient_posPartAbove_ae hp_ne_top hε_pos.le h_W,
      hhW_val, hhW_grad] with y h1 h2 h3
    rw [h1]
    by_cases hy : ε < c * ψ y - v y
    · have hy' : ε < TauCeti.W1p.value h_W y := by rwa [h2]
      rw [Set.indicator_of_mem (show y ∈ {y | ε < c * ψ y - v y} from hy),
        Set.indicator_of_mem (show y ∈ {y | ε < TauCeti.W1p.value h_W y} from hy'), h3]
    · have hy' : ¬ ε < TauCeti.W1p.value h_W y := by rwa [h2]
      rw [Set.indicator_of_notMem (show y ∉ {y | ε < c * ψ y - v y} from hy),
        Set.indicator_of_notMem (show y ∉ {y | ε < TauCeti.W1p.value h_W y} from hy')]
  have hout_neg : ∀ y ∈ (B : Set E_d), y ∉ A_ring → c * ψ y - v y - ε < 0 := fun y hyB hyA ↦ by
    have hnot : ¬ (y ∈ closedBall y₁ r₂ ∧ y ∉ ball y₁ r₁) := hyA
    by_cases hcb : y ∈ closedBall y₁ r₂
    · have hy_r₁ : y ∈ ball y₁ r₁ := by_contra fun hn ↦ hnot ⟨hcb, hn⟩
      have hv_ge : δ ≤ v y := hv_closedBall y (ball_subset_closedBall hy_r₁)
      have hψ_le : c * ψ y ≤ δ / 2 := by
        calc c * ψ y ≤ c * 1 := mul_le_mul_of_nonneg_left (hψ_le_one y) hc_pos.le
          _ = δ / 2 := mul_one _
      linarith
    · have hle : r₂ ≤ ‖y - y₁‖ := by
        rw [mem_closedBall, dist_eq_norm, not_le] at hcb; exact hcb.le
      have hψ_le0 : c * ψ y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc_pos.le (hψ_nonpos_out y hle)
      linarith [hv_nn y hyB]
  have huε_mem0 : u_ε ∈ TauCeti.w1p0Submodule volume B (ENNReal.ofReal p) := by
    refine TauCeti.W1p.mem_w1p0Submodule_of_isCompact hp_ne_top hA_compact hA_sub_B ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, huε_val] with y hyB hval hyA
    rw [hval, max_eq_right (hout_neg y hyB hyA).le]
  -- Step 5: Test `v` and `F_cut` against `u_ε` via `integral_eq_of_mem_w1p0Submodule_bounded`.
  let g_v : E_d → E_d := fun y ↦ ρh y • TauCeti.PDE.metricPLaplaceVec p (G y) (∇ v y)
  have hgv_lp : MemLp g_v (ENNReal.ofReal (p / (p - 1))) (volume.restrict B) := by
    have : IsFiniteMeasure (volume.restrict (B : Set E_d)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hB_fin.lt_top⟩
    have hsm : AEStronglyMeasurable g_v (volume.restrict B) :=
      (hρh_cd.continuousOn.mono (ball_subset_ball hR_lt.le) |>.aestronglyMeasurable
        measurableSet_ball).smul <| TauCeti.PDE.aestronglyMeasurable_metricPLaplaceVec
          (hG_cd.continuousOn.mono (ball_subset_ball hR_lt.le) |>.aestronglyMeasurable
            measurableSet_ball) hgv_memLp.aestronglyMeasurable
    obtain ⟨C_gv, hCgv⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hgv_cd
    let M_gv : ℝ := M_ρh * (M_G ^ (p / 2) * (max C_gv 0) ^ (p - 1))
    refine MemLp.of_bound hsm M_gv ((ae_restrict_mem measurableSet_ball).mono fun y hyB ↦ ?_)
    have h1 : ‖g_v y‖ = |ρh y| * ‖TauCeti.PDE.metricPLaplaceVec p (G y) (∇ v y)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    have h2 : |ρh y| ≤ M_ρh := by
      rw [abs_of_pos (hmρh.trans_le (hρ_bnd y hyB).1)]; exact (hρ_bnd y hyB).2
    have h3 : ‖TauCeti.PDE.metricPLaplaceVec p (G y) (∇ v y)‖ ≤
        M_G ^ (p / 2) * (max C_gv 0) ^ (p - 1) := by
      have hM_nn : 0 ≤ M_G := by
        have h0 := (hG_bnd z₀ (mem_ball_self hR) (EuclideanSpace.single 0 1)).1.trans
          (hG_bnd z₀ (mem_ball_self hR) (EuclideanSpace.single 0 1)).2
        have h1n : ‖(EuclideanSpace.single 0 (1 : ℝ) : E_d)‖ ^ 2 = 1 := by simp
        rw [h1n, mul_one, mul_one] at h0; exact hmG.le.trans h0
      refine (TauCeti.PDE.norm_metricPLaplaceVec_le hp hmG hM_nn (hG_sym y hyB)
        (fun ξ ↦ (hG_bnd y hyB ξ).1) (fun ξ ↦ (hG_bnd y hyB ξ).2) (∇ v y)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hM_nn _)
      exact Real.rpow_le_rpow (norm_nonneg _) ((hCgv y (ball_subset_closedBall hyB)).trans
        (le_max_left _ _)) hp1.le
    rw [h1]
    exact mul_le_mul h2 h3 (norm_nonneg _) (hmρh.le.trans ((hρ_bnd y hyB).1.trans (hρ_bnd y hyB).2))
  have hint_v : ∫ y in ball z₀ R, ⟪g_v y, TauCeti.W1p.gradient u_ε y⟫_ℝ = 0 := by
    have h := TauCeti.PDE.integral_eq_of_mem_w1p0Submodule_bounded (mu := volume) (Ω := B)
      hp hB_fin hgv_lp (f := fun _ ↦ (0 : ℝ)) (M_f := (0 : ℝ)) aestronglyMeasurable_zero
      (Eventually.of_forall fun _ ↦ by simp)
      (fun φ ↦ by
        change ∫ x in ball z₀ R, ⟪g_v x, ∇ (φ : E_d → ℝ) x⟫_ℝ =
          ∫ x in ball z₀ R, (0 : ℝ) * (φ : E_d → ℝ) x
        simpa only [zero_mul, integral_zero] using hv_sol φ) huε_mem0
    change ∫ y in ↑B, ⟪g_v y, TauCeti.W1p.gradient u_ε y⟫_ℝ = 0
    simpa only [zero_mul, integral_zero] using h
  obtain ⟨M_F, hMF⟩ := hFcut_cd.continuous.norm.bddAbove_range_of_hasCompactSupport
    (hFcut_cpt.comp_left norm_zero)
  obtain ⟨M_dF, hMdF⟩ := hdivFcut_cont.abs.bddAbove_range_of_hasCompactSupport
    (hdivFcut_cpt.comp_left abs_zero)
  have hint_F : ∫ y in ball z₀ R, ⟪F_cut y, TauCeti.W1p.gradient u_ε y⟫_ℝ =
      ∫ y in ball z₀ R, (-eucDiv F_cut y) * TauCeti.W1p.value u_ε y := by
    have hF_lp : MemLp F_cut (ENNReal.ofReal (p / (p - 1))) (volume.restrict B) :=
      memLp_of_continuousOn_closedBall hFcut_cd.continuous.continuousOn
    have hF_weak : TauCeti.HasWeakFDerivOn volume B F_cut (fderiv ℝ F_cut) :=
      TauCeti.hasWeakFDerivOn_of_differentiableOn
        ((hFcut_cd.continuous_fderiv one_ne_zero).continuousOn.locallyIntegrableOn
          measurableSet_ball)
        fun y _ ↦ (hFcut_cd.differentiable one_ne_zero y)
    refine TauCeti.PDE.integral_eq_of_mem_w1p0Submodule_bounded (mu := volume) (Ω := B)
      hp hB_fin hF_lp (M_f := max M_dF 0)
      (hdivFcut_cont.neg.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      (Eventually.of_forall fun y ↦ by
        change |-(eucDiv F_cut y)| ≤ max M_dF 0
        rw [abs_neg]; exact (hMdF (mem_range_self y)).trans (le_max_left _ _)) (fun φ ↦ ?_) huε_mem0
    have hdiv := hF_weak.integral_inner_gradient_eq_neg_integral_smul_trace φ
    have hL : ∫ y in (B : Set E_d), ⟪F_cut y, ∇ (φ : E_d → ℝ) y⟫_ℝ =
        ∫ y, ⟪∇ (φ : E_d → ℝ) y, F_cut y⟫_ℝ := by
      rw [TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient
        φ F_cut φ.tsupport_subset]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ real_inner_comm _ _)
    have hR : ∫ y in (B : Set E_d), (-eucDiv F_cut y) * (φ : E_d → ℝ) y =
        -∫ y, (φ : E_d → ℝ) y • (LinearMap.trace ℝ E_d) (fderiv ℝ F_cut y).toLinearMap := by
      rw [← integral_neg, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (φ.tsupport_subset h), mul_zero]]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      change (-eucDiv F_cut y) * (φ : E_d → ℝ) y = -((φ : E_d → ℝ) y • eucDiv F_cut y)
      rw [neg_mul, smul_eq_mul, mul_comm]
    change ∫ y in (B : Set E_d), ⟪F_cut y, ∇ (φ : E_d → ℝ) y⟫_ℝ =
      ∫ y in (B : Set E_d), (-eucDiv F_cut y) * (φ : E_d → ℝ) y
    rw [hL, hR, hdiv]
  -- Step 6: Subtract and deduce `∫ Φ = 0`, contradicting positivity at `z₀`.
  have hLHS_nn : 0 ≤ ∫ y in ball z₀ R, ⟪F_cut y - g_v y, TauCeti.W1p.gradient u_ε y⟫_ℝ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, huε_grad] with y hyB hgrad_y
    rw [hgrad_y]
    by_cases hyε : ε < c * ψ y - v y
    · have hyA : y ∈ A_ring := by_contra fun hn ↦ (hout_neg y hyB hn).not_gt (sub_pos.mpr hyε)
      have hFc : F_cut y = F y := (hFcut_A y hyA).eq_of_nhds
      rw [Set.indicator_of_mem (show y ∈ {y | ε < c * ψ y - v y} from hyε), hFc]
      dsimp only [F, g_v]
      rw [← smul_sub, real_inner_smul_left]
      refine mul_nonneg (hmρh.le.trans (hρ_bnd y hyB).1) ?_
      obtain ⟨R_op, _, _, _, _, _, hR_flux⟩ := TauCeti.PDE.exists_symm_sqrt_equiv hmG
        (hG_sym y hyB) (hG_bnd y hyB · |>.1) (hG_bnd y hyB · |>.2)
      rw [inner_sub_left, hR_flux hp, hR_flux hp, ← inner_sub_left, map_sub]
      exact TauCeti.PDE.inner_pLaplaceVec_sub_nonneg hp _ _
    · simp [hyε]
  let Φ : E_d → ℝ := fun y ↦ eucDiv F_cut y * max (c * ψ y - v y - ε) 0
  have hdiff_eq : ∫ y in ball z₀ R, ⟪F_cut y - g_v y, TauCeti.W1p.gradient u_ε y⟫_ℝ =
      -∫ y in ball z₀ R, Φ y := by
    have hsub_int : ∫ y in ball z₀ R, ⟪F_cut y - g_v y, TauCeti.W1p.gradient u_ε y⟫_ℝ =
        (∫ y in ball z₀ R, ⟪F_cut y, TauCeti.W1p.gradient u_ε y⟫_ℝ) -
          ∫ y in ball z₀ R, ⟪g_v y, TauCeti.W1p.gradient u_ε y⟫_ℝ := by
      have hgrad_int : Integrable (fun y ↦ ‖TauCeti.W1p.gradient u_ε y‖) (volume.restrict B) := by
        have : IsFiniteMeasure (volume.restrict (B : Set E_d)) := ⟨by
          rw [Measure.restrict_apply_univ]; exact hB_fin.lt_top⟩
        exact ((Lp.memLp (TauCeti.W1p.gradient u_ε)).integrable (by simpa using hp.le)).norm
      have h1 : Integrable (fun y ↦ ⟪F_cut y, TauCeti.W1p.gradient u_ε y⟫_ℝ) (volume.restrict B) :=
        (hgrad_int.const_mul (max M_F 0)).mono'
          ((hFcut_cd.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self).inner
            (Lp.aestronglyMeasurable _))
          (Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right ((hMF (mem_range_self y)).trans (le_max_left _ _))
                (norm_nonneg _)))
      have h2 : Integrable (fun y ↦ ⟪g_v y, TauCeti.W1p.gradient u_ε y⟫_ℝ) (volume.restrict B) := by
        obtain ⟨C_gv, hCgv⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hgv_cd
        let M_gv : ℝ := M_ρh * (M_G ^ (p / 2) * (max C_gv 0) ^ (p - 1))
        have hM_nn : 0 ≤ M_G := by
          have h0 := (hG_bnd z₀ (mem_ball_self hR) (EuclideanSpace.single 0 1)).1.trans
            (hG_bnd z₀ (mem_ball_self hR) (EuclideanSpace.single 0 1)).2
          have h1n : ‖(EuclideanSpace.single 0 (1 : ℝ) : E_d)‖ ^ 2 = 1 := by simp
          rw [h1n, mul_one, mul_one] at h0; exact hmG.le.trans h0
        have hsm : AEStronglyMeasurable g_v (volume.restrict B) :=
          (hρh_cd.continuousOn.mono (ball_subset_ball hR_lt.le) |>.aestronglyMeasurable
            measurableSet_ball).smul <| TauCeti.PDE.aestronglyMeasurable_metricPLaplaceVec
              (hG_cd.continuousOn.mono (ball_subset_ball hR_lt.le) |>.aestronglyMeasurable
                measurableSet_ball) hgv_memLp.aestronglyMeasurable
        refine (hgrad_int.const_mul M_gv).mono' (hsm.inner (Lp.aestronglyMeasurable _))
          ((ae_restrict_mem measurableSet_ball).mono fun y hyB ↦ ?_)
        rw [Real.norm_eq_abs]
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hmρh.trans_le (hρ_bnd y hyB).1)]
        refine mul_le_mul (hρ_bnd y hyB).2
          ((TauCeti.PDE.norm_metricPLaplaceVec_le hp hmG hM_nn (hG_sym y hyB)
            (fun ξ ↦ (hG_bnd y hyB ξ).1) (fun ξ ↦ (hG_bnd y hyB ξ).2) (∇ v y)).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
                ((hCgv y (ball_subset_closedBall hyB)).trans (le_max_left _ _)) hp1.le)
                (Real.rpow_nonneg hM_nn _)))
          (norm_nonneg _) (hmρh.le.trans ((hρ_bnd y hyB).1.trans (hρ_bnd y hyB).2))
      change ∫ y in B, ⟪F_cut y - g_v y, TauCeti.W1p.gradient u_ε y⟫_ℝ =
          (∫ y in B, ⟪F_cut y, TauCeti.W1p.gradient u_ε y⟫_ℝ) -
            ∫ y in B, ⟪g_v y, TauCeti.W1p.gradient u_ε y⟫_ℝ
      rw [← integral_sub h1 h2]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ inner_sub_left _ _ _)
    rw [hsub_int, hint_F, hint_v, sub_zero, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [huε_val] with y hval
    rw [hval]; dsimp only [Φ]; ring
  have hΦ_nonneg : ∀ y ∈ ball z₀ R, 0 ≤ Φ y := fun y hyB ↦ by
    dsimp only [Φ]
    by_cases hyA : y ∈ A_ring
    · have hdiv_eq : eucDiv F_cut y = eucDiv F y := by
        rw [eucDiv, eucDiv, (hFcut_A y hyA).fderiv_eq]
      rw [hdiv_eq]
      exact mul_nonneg (hdivF_pos y hyA).le (le_max_right _ _)
    · rw [max_eq_right (hout_neg y hyB hyA).le, mul_zero]
  have hΦ_cont : ContinuousOn Φ (ball z₀ R) :=
    hdivFcut_cont.continuousOn.mul <|
      (continuous_id.max continuous_const).comp_continuousOn
        (((continuousOn_const.mul hψ_cd.continuous.continuousOn).sub
          (hv_cd.continuousOn.mono (ball_subset_ball hR_lt.le))).sub continuousOn_const)
  have hΦ_z₀ : 0 < Φ z₀ := by
    dsimp only [Φ]
    have hdiv_eq : eucDiv F_cut z₀ = eucDiv F z₀ := by
      rw [eucDiv, eucDiv, (hFcut_A z₀ hz₀_A).fderiv_eq]
    rw [hdiv_eq]
    have hval_z₀ : c * ψ z₀ - v z₀ - ε = ε := by rw [hv_z₀]; dsimp [ε]; ring
    rw [hval_z₀, max_eq_left hε_pos.le]
    exact mul_pos (hdivF_pos z₀ hz₀_A) hε_pos
  have hΦ_int_pos : 0 < ∫ y in ball z₀ R, Φ y := by
    obtain ⟨r_p, hrp_pos, hrp_sub⟩ := Metric.continuousOn_iff.mp hΦ_cont z₀ (mem_ball_self hR)
      (Φ z₀ / 2) (half_pos hΦ_z₀)
    let r_q : ℝ := min r_p (R / 2)
    have hrq_pos : 0 < r_q := lt_min hrp_pos (half_pos hR)
    have hrq_sub : ball z₀ r_q ⊆ ball z₀ R :=
      ball_subset_ball ((min_le_right _ _).trans (by linarith))
    have hΦ_ge : ∀ y ∈ ball z₀ r_q, Φ z₀ / 2 ≤ Φ y := fun y hy ↦ by
      have h1 := hrp_sub y (hrq_sub hy) (lt_of_lt_of_le (mem_ball.mp hy) (min_le_left _ _))
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1]
    have hΦ_int : IntegrableOn Φ (ball z₀ R) := by
      obtain ⟨C_Φ, hCΦ⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn
        (hdivFcut_cont.continuousOn.mul <|
          (continuous_id.max continuous_const).comp_continuousOn
            (((continuousOn_const.mul hψ_cd.continuous.continuousOn).sub
              (hv_cd.continuousOn.mono (closedBall_subset_ball hR_lt))).sub continuousOn_const))
      exact (integrableOn_const (C := max C_Φ 0) isBounded_ball.measure_lt_top.ne).mono'
        (hΦ_cont.aestronglyMeasurable measurableSet_ball)
        ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦
          (hCΦ y (ball_subset_closedBall hy)).trans (le_max_left _ _))
    have hvol_rq : 0 < (volume (ball z₀ r_q)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume z₀ hrq_pos).ne'
        isBounded_ball.measure_lt_top.ne
    have hstep1 : (Φ z₀ / 2) * (volume (ball z₀ r_q)).toReal ≤ ∫ y in ball z₀ r_q, Φ y := by
      have hc_int : ∫ _ in ball z₀ r_q, Φ z₀ / 2 = (Φ z₀ / 2) * (volume (ball z₀ r_q)).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      rw [← hc_int]
      exact setIntegral_mono_on (integrableOn_const isBounded_ball.measure_lt_top.ne)
        (hΦ_int.mono_set hrq_sub) measurableSet_ball (fun y hy ↦ hΦ_ge y hy)
    have hstep2 : ∫ y in ball z₀ r_q, Φ y ≤ ∫ y in ball z₀ R, Φ y :=
      setIntegral_mono_set hΦ_int
        ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦ hΦ_nonneg y hy)
        hrq_sub.eventuallySubset
    exact (mul_pos (half_pos hΦ_z₀) hvol_rq).trans_le (hstep1.trans hstep2)
  linarith

end Positivity

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

local instance instManifoldOne_wph_pos : IsManifold I 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldTwo_wph_pos : IsManifold I 2 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContRiemZero_wph_pos :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := (∞ : ℕ∞ω))

/-- **Strict positivity and interior $C^{1,\alpha}$ / off-critical $C^3$ regularity for positive
weak weighted $p$-harmonic functions**: without assuming `ContinuousOn w Ω`, if $w$ is weak
weighted $p$-harmonic (`1 < p`) on an open set $\Omega \subseteq M$ with $h \in C^3(\Omega)$ and
$0 < w$ almost everywhere on $\Omega$, then its canonical
$C^1(\Omega) \cap C^3(\{\nabla w_0 \ne 0\})$
representative $w_0$ is strictly positive everywhere on $\Omega$. -/
theorem exists_pos_c1_and_c3_off_critical_of_isWeakWeightedPHarmonic
    {h : M → ℝ} {p : ℝ} (hp : 1 < p) {Ω : Set M} (hΩ : IsOpen Ω)
    (hh : ContMDiffOn I 𝓘(ℝ) 3 h Ω) {w : M → ℝ} (hw : IsWeakWeightedPHarmonic I h p Ω w)
    (hwpos : ∀ᵐ x ∂(TauCeti.riemannianVolume I M).restrict Ω, 0 < w x) :
    ∃ w₀ : M → ℝ,
      w =ᵐ[(TauCeti.riemannianVolume I M).restrict Ω] w₀ ∧
      (∀ x ∈ Ω, 0 < w₀ x) ∧
      ContMDiffOn I 𝓘(ℝ) 1 w₀ Ω ∧
      ContMDiffOn I 𝓘(ℝ) 3 w₀ {x ∈ Ω | mgradient I w₀ x ≠ 0} ∧
      ∀ x ∈ {x ∈ Ω | mgradient I w₀ x ≠ 0},
        weightedLaplacian I h w₀ x +
          (p - 2) * infinityLaplacian I w₀ x / ‖mgradient I w₀ x‖ ^ 2 = 0 := by
  classical
  let μ := TauCeti.riemannianVolume I M
  obtain ⟨w₀, hw_ae, hw₀_c1, hw₀_c3, hw₀_pde⟩ :=
    exists_c1_and_c3_off_critical_of_isWeakWeightedPHarmonic hp hΩ hh hw
  have hw₀_ae_pos : ∀ᵐ x ∂μ.restrict Ω, 0 < w₀ x := by
    filter_upwards [hwpos, hw_ae] with x hx heq; rwa [← heq]
  have hw₀_nn : ∀ x ∈ Ω, 0 ≤ w₀ x := fun c hc ↦ by
    by_contra hlt
    push Not at hlt
    let U : Set M := Ω ∩ w₀ ⁻¹' Iio 0
    have hU_open : IsOpen U := hw₀_c1.continuousOn.isOpen_inter_preimage hΩ isOpen_Iio
    have hU_pos : 0 < μ U := hU_open.measure_pos μ ⟨c, hc, hlt⟩
    have hU_ae : ∀ᵐ x ∂μ.restrict U, 0 < w₀ x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hw₀_ae_pos
    have : NeZero (μ.restrict U) := ⟨fun h0 ↦ hU_pos.ne' (by
      have h := congrArg (fun ν : Measure M ↦ ν Set.univ) h0
      simpa [Measure.restrict_apply_univ] using h)⟩
    obtain ⟨y, hyU, hypos⟩ := ((ae_restrict_mem hU_open.measurableSet).and hU_ae).exists
    exact lt_asymm hypos hyU.2
  have hw₀_pos : ∀ x ∈ Ω, 0 < w₀ x := fun c hc ↦ by
    by_contra hnpos
    have hw₀_c : w₀ c = 0 := le_antisymm (not_lt.mp hnpos) (hw₀_nn c hc)
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hdim0 | hdim_pos
    · have hsubE : Subsingleton E := (Module.finrank_eq_zero_iff_of_free ℝ E).mp hdim0
      have hsrc : (chartAt H c).source = {c} := by
        ext y; constructor
        · intro hy
          exact (chartAt H c).injOn hy (mem_chart_source H c)
            (I.injective (Subsingleton.elim (I (chartAt H c y)) (I (chartAt H c c))))
        · intro hy; rw [mem_singleton_iff.mp hy]; exact mem_chart_source H c
      have hsing_open : IsOpen ({c} : Set M) := hsrc ▸ (chartAt H c).open_source
      have hsing_pos : 0 < μ {c} := hsing_open.measure_pos μ ⟨c, mem_singleton c⟩
      have hsing_ae : ∀ᵐ x ∂μ.restrict {c}, 0 < w₀ x :=
        ae_restrict_of_ae_restrict_of_subset (singleton_subset_iff.mpr hc) hw₀_ae_pos
      have : NeZero (μ.restrict ({c} : Set M)) := ⟨fun h0 ↦ hsing_pos.ne' (by
        have h := congrArg (fun ν : Measure M ↦ ν Set.univ) h0
        simpa [Measure.restrict_apply_univ] using h)⟩
      obtain ⟨y, hyc, hypos⟩ := ((ae_restrict_mem hsing_open.measurableSet).and hsing_ae).exists
      rw [mem_singleton_iff.mp hyc, hw₀_c] at hypos
      exact lt_irrefl 0 hypos
    obtain ⟨d, hdim⟩ : ∃ d : ℕ, Module.finrank ℝ E = d + 1 :=
      ⟨Module.finrank ℝ E - 1, by omega⟩
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
    let z₀ := chartToEuc I hdim c c
    obtain ⟨R, R₀, hR, hR_lt, hcb_R, hK_Ω, hball_R₀, hball_Ω⟩ :=
      chart_ball_radii (I := I) hdim hΩ hc
    obtain ⟨hρh_cd3, hG_cd3, m_ρh, M_ρh, L_ρ, m_G, M_G, L_G, hmρh, _, _, hmG, _, _,
      hρb, _, hGe, _⟩ :=
      chart_weight_and_metric_bounds (I := I) hdim hh c hR hR_lt hcb_R hK_Ω hball_R₀ hball_Ω
    have hw₀_weak : IsWeakWeightedPHarmonic I h p Ω w₀ := hw.congr_ae I hw_ae.symm
    obtain ⟨uW, huW_val, huW_sol⟩ :=
      exists_chart_weakMetricPLaplace_of_isWeakWeightedPHarmonic hdim hp hΩ hw₀_weak c hcb_R hK_Ω
    let v : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := w₀ ∘ chartFromEuc I hdim c
    have hv_cd : ContDiffOn ℝ 1 v (ball z₀ R₀) :=
      contMDiffOn_iff_contDiffOn.mp <| hw₀_c1.comp
        (((contMDiffOn_chartFromEuc hdim c).of_le (by simp)).mono hball_R₀)
        fun z hz ↦ hball_Ω ⟨z, hz, rfl⟩
    have hv_z₀ : v z₀ = 0 := by
      dsimp [v, z₀]; rw [chartFromEuc_chartToEuc hdim (mem_chart_source H c), hw₀_c]
    have hv_nn : ∀ z ∈ ball z₀ R, 0 ≤ v z := fun z hz ↦
      hw₀_nn _ (hK_Ω ⟨z, ball_subset_closedBall hz, rfl⟩)
    have hBt : ball z₀ R ⊆ chartTarget I hdim c := ball_subset_closedBall.trans hcb_R
    have hv_pos_ae : ∀ᵐ z ∂volume.restrict (ball z₀ R), 0 < v z := by
      change ∀ᵐ z ∂volume.restrict (ball z₀ R), 0 < w₀ (chartFromEuc I hdim c z)
      refine (ae_chartFromEuc_iff hdim c isOpen_ball hBt (P := fun x ↦ 0 < w₀ x)).mpr ?_
      obtain ⟨-, -, -, -, hfrom⟩ := chartU_props hdim c isOpen_ball hBt
      have hU_Ω : (extChartAt I c).source ∩ chartToEuc I hdim c ⁻¹' ball z₀ R ⊆ Ω := by
        rw [← hfrom]; exact (image_mono ball_subset_closedBall).trans hK_Ω
      exact ae_restrict_of_ae_restrict_of_subset hU_Ω hw₀_ae_pos
    have huW_grad_ae : ⇑(TauCeti.W1p.gradient uW) =ᵐ[volume.restrict (ball z₀ R)] ∇ v := by
      let B : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⟨ball z₀ R, isOpen_ball⟩
      have hw1 : TauCeti.HasWeakFDerivOn volume B v
          (fun z ↦ innerSL ℝ (TauCeti.W1p.gradient uW z)) :=
        (TauCeti.W1p.hasWeakFDerivOn uW).congr_ae huW_val
      have hw2 : TauCeti.HasWeakFDerivOn volume B v (fun z ↦ innerSL ℝ (∇ v z)) :=
        TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hv_cd.mono (ball_subset_ball hR_lt.le))
      have hae_op := hw1.ae_eq hw2
      filter_upwards [hae_op] with z hz
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).injective hz
    have hv_sol : ∀ φ : 𝓓(⟨ball z₀ R, isOpen_ball⟩, ℝ),
        ∫ z in ball z₀ R,
            ⟪(chartDensityCoord I hdim c z * Real.exp (-h (chartFromEuc I hdim c z))) •
              TauCeti.PDE.metricPLaplaceVec p (chartMetricOpCoord I hdim c z) (∇ v z),
              ∇ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) z⟫_ℝ = 0 := fun φ ↦ by
      rw [← huW_sol φ]
      refine integral_congr_ae ?_
      filter_upwards [huW_grad_ae] with z hz
      rw [hz]
    exact euclidean_positive_barrier_contradiction hp hR hR_lt
      (hρh_cd3.of_le (by norm_num)) (hG_cd3.of_le (by norm_num)) hmρh hmG hρb
      (fun z hz ↦ chartMetricOpCoord_isSymmetric (I := I) hdim c
        (hcb_R (ball_subset_closedBall hz)))
      hGe hv_cd hv_z₀ hv_nn hv_pos_ae hv_sol
  exact ⟨w₀, hw_ae, hw₀_pos, hw₀_c1, hw₀_c3, hw₀_pde⟩

/-- **Logarithmic transform regularity and PDE for a positive weak weighted $p$-harmonic function
without continuity hypothesis**: under `1 < p`, `h ∈ C^3(Ω)`, `IsWeakWeightedPHarmonic I h p Ω w`,
and `0 < w` almost everywhere on `Ω`, there exists a globally positive $C^1(\Omega)$
representative `w₀` (`w =ᵐ w₀`) whose log transform $u := -(p - 1)\ln w_0$ belongs to
$C^1(\Omega) \cap C^3(\{\nabla u \ne 0\})$ and satisfies the classical log-$p$-harmonic PDE
pointwise off $\{\nabla u = 0\}$. -/
theorem exists_pos_c1_and_c3_off_critical_log_transform_of_isWeakWeightedPHarmonic
    {h : M → ℝ} {p : ℝ} (hp : 1 < p) {Ω : Set M} (hΩ : IsOpen Ω)
    (hh : ContMDiffOn I 𝓘(ℝ) 3 h Ω) {w : M → ℝ} (hw : IsWeakWeightedPHarmonic I h p Ω w)
    (hwpos : ∀ᵐ x ∂(TauCeti.riemannianVolume I M).restrict Ω, 0 < w x) :
    ∃ w₀ : M → ℝ,
      w =ᵐ[(TauCeti.riemannianVolume I M).restrict Ω] w₀ ∧
      (∀ x ∈ Ω, 0 < w₀ x) ∧
      ContMDiffOn I 𝓘(ℝ) 1 w₀ Ω ∧
      let u : M → ℝ := fun x ↦ -(p - 1) * Real.log (w₀ x)
      ContMDiffOn I 𝓘(ℝ) 1 u Ω ∧
      ContMDiffOn I 𝓘(ℝ) 3 u {x ∈ Ω | mgradient I u x ≠ 0} ∧
      ∀ x ∈ {x ∈ Ω | mgradient I u x ≠ 0},
        weightedLaplacian I h u x +
          (p - 2) * infinityLaplacian I u x / ‖mgradient I u x‖ ^ 2 = ‖mgradient I u x‖ ^ 2 := by
  obtain ⟨w₀, hw_ae, hw₀_pos, hw₀_c1, hw₀_c3, hw₀_pde⟩ :=
    exists_pos_c1_and_c3_off_critical_of_isWeakWeightedPHarmonic hp hΩ hh hw hwpos
  obtain ⟨hu1, hu3, huPDE⟩ :=
    contMDiffOn_one_and_three_log_transform_of_classic hp hΩ hw₀_pos hw₀_c1 hw₀_c3 hw₀_pde
  exact ⟨w₀, hw_ae, hw₀_pos, hw₀_c1, hu1, hu3, huPDE⟩

end MainTheorems

section Witnesses

/-- **Positive non-vacuity witness**: a positive linear $p$-harmonic function on the unit ball in
`ℝ²` satisfies `exists_pos_c1_and_c3_off_critical_of_isWeakWeightedPHarmonic` with globally
positive $C^1$ representative. -/
theorem isWeakWeightedPHarmonic_pos_witness_euclidean {p : ℝ} (hp : 1 < p) :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let _ : RiemannianBundle (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
      ⟨(riemannianMetricVectorSpace E2).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E2) ∞ E2 (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) le_top
    let _ : IsContinuousRiemannianBundle E2 (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E2)) (n := (∞ : ℕ∞ω))
    let Ω : Set E2 := ball (0 : E2) 1
    let w : E2 → ℝ := fun z ↦ z 0 + 2
    IsWeakWeightedPHarmonic 𝓘(ℝ, E2) 0 p Ω w ∧
      (∀ᵐ z ∂(TauCeti.riemannianVolume 𝓘(ℝ, E2) E2).restrict Ω, 0 < w z) ∧
      ∃ w₀ : E2 → ℝ, w =ᵐ[(TauCeti.riemannianVolume 𝓘(ℝ, E2) E2).restrict Ω] w₀ ∧
        ∀ z ∈ Ω, 0 < w₀ z := by
  intro E2 hRiem hContRiem hContZero Ω w
  let _ := hRiem
  let _ := hContRiem
  let _ := hContZero
  let _ : IsManifold 𝓘(ℝ, E2) 1 E2 := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsManifold 𝓘(ℝ, E2) 2 E2 := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E2) 1 E2 (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  obtain ⟨hw, hwpos, -⟩ := isWeakWeightedPHarmonic_linear_ball hp
  obtain ⟨w₀, hw_ae, hw₀_pos, -, -, -⟩ :=
    exists_pos_c1_and_c3_off_critical_of_isWeakWeightedPHarmonic (I := 𝓘(ℝ, E2)) hp isOpen_ball
      (contMDiffOn_const (c := (0 : ℝ))) hw
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun z hz ↦ hwpos z hz)
  exact ⟨hw, (ae_restrict_mem isOpen_ball.measurableSet).mono fun z hz ↦ hwpos z hz,
    w₀, hw_ae, hw₀_pos⟩

/-- **Negative sharpness witness**: `w(z) = z 0` is weak $p$-harmonic (`h = 0`, `1 < p`) on the
unit ball in `ℝ²` (`Ω = ball 0 1`), yet changes sign (`w 0 = 0`), demonstrating that the
positivity hypothesis in `exists_pos_c1_and_c3_off_critical_of_isWeakWeightedPHarmonic` is
non-vacuous and sharp. -/
theorem exists_isWeakWeightedPHarmonic_sign_changing_euclidean {p : ℝ} (hp : 1 < p) :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let _ : RiemannianBundle (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
      ⟨(riemannianMetricVectorSpace E2).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E2) ∞ E2 (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) le_top
    let Ω : Set E2 := ball (0 : E2) 1
    ∃ w : E2 → ℝ,
      IsWeakWeightedPHarmonic 𝓘(ℝ, E2) 0 p Ω w ∧
      ¬ (∀ z ∈ Ω, 0 < w z) := by
  intro E2 hRiem hContRiem Ω
  let _ := hRiem
  let _ := hContRiem
  let _ : IsManifold 𝓘(ℝ, E2) 1 E2 := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsManifold 𝓘(ℝ, E2) 2 E2 := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E2) 1 E2 (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsContinuousRiemannianBundle E2 (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E2)) (n := (∞ : ℕ∞ω))
  obtain ⟨hw2, -, -⟩ := isWeakWeightedPHarmonic_linear_ball hp
  let w : E2 → ℝ := fun z ↦ z 0
  let w2 : E2 → ℝ := fun z ↦ z 0 + 2
  let e0 : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have hw_lin : w = fun z ↦ inner ℝ z e0 := funext fun z ↦ by
    dsimp [w, e0]; rw [EuclideanSpace.inner_single_right]; simp
  have hw_cd : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) 1 w := by
    have h1 : (fun z : E2 ↦ inner ℝ z e0) =
        fun z ↦ (innerSL ℝ e0).comp (ContinuousLinearMap.id ℝ E2) z := by
      funext z; simp [real_inner_comm]
    rw [hw_lin, h1]
    exact ((innerSL ℝ e0).comp (ContinuousLinearMap.id ℝ E2)).contDiff.contMDiff.of_le le_top
  have hmg_eq : ∀ z : E2, mgradient 𝓘(ℝ, E2) w z = mgradient 𝓘(ℝ, E2) w2 z := fun z ↦ by
    have hfd1 : HasFDerivAt w (innerSL ℝ e0) z := by
      rw [hw_lin]
      have hlin := (innerSL ℝ e0).hasFDerivAt (x := z)
      have heq : (innerSL ℝ e0 : E2 → ℝ) = fun x : E2 ↦ inner ℝ x e0 :=
        funext fun x ↦ by simp [real_inner_comm]
      rwa [heq] at hlin
    have hfd2 : HasFDerivAt w2 (innerSL ℝ e0) z := by
      simpa only [w2] using hfd1.add_const (2 : ℝ)
    rw [mgradient_eq_gradient_of_eq rfl w z, mgradient_eq_gradient_of_eq rfl w2 z,
      gradient, gradient, hfd1.fderiv, hfd2.fderiv]
  obtain ⟨g2, hg2, hweak2⟩ := (isWeakWeightedPHarmonic_def 𝓘(ℝ, E2) 0 p Ω w2).mp hw2
  have hg2_ae : ∀ᵐ z ∂(TauCeti.riemannianVolume 𝓘(ℝ, E2) E2).restrict Ω,
      mgradient 𝓘(ℝ, E2) w2 z = g2 z :=
    HasLocalWeakMGradientLp.ae_eq (I := 𝓘(ℝ, E2)) hp.le isOpen_ball
      (HasLocalWeakMGradientLp.of_contMDiffOn_one (I := 𝓘(ℝ, E2)) (zero_lt_one.trans hp).le
        isOpen_ball (by
          have h2 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) 1 w2 := hw_cd.add (contMDiff_const (c := (2 : ℝ)))
          exact h2.contMDiffOn)) hg2
  refine ⟨w, (isWeakWeightedPHarmonic_def 𝓘(ℝ, E2) 0 p Ω w).mpr
    ⟨mgradient 𝓘(ℝ, E2) w,
      HasLocalWeakMGradientLp.of_contMDiffOn_one (I := 𝓘(ℝ, E2)) (zero_lt_one.trans hp).le
        isOpen_ball hw_cd.contMDiffOn,
      fun φ hφ hφc hφsub ↦ ?_⟩,
    fun hpos ↦ lt_irrefl (0 : ℝ) (by simpa [w] using hpos 0 (mem_ball_self zero_lt_one))⟩
  rw [← hweak2 φ hφ hφc hφsub]
  refine setIntegral_congr_ae isOpen_ball.measurableSet ?_
  filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mp hg2_ae] with z hz hzΩ
  rw [hmg_eq z, hz hzΩ]

end Witnesses

end TauCeti.Manifold

end
