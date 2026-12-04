/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ComplexHessian.BallSmoothDirichlet
public import PaperLib.Analysis.ComplexHessian.BedfordTaylor

import PaperLib.Analysis.ComplexHessian.BedfordTaylorExistence
import PaperLib.Analysis.ComplexHessian.GardingCone
import PaperLib.Analysis.ComplexHessian.Minkowski
import PaperLib.Analysis.ComplexHessian.SemiConcaveMA
import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Locality
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Complex.LeviForm

/-!
# Smooth Unit-Ball Bedford–Taylor Dirichlet Existence

Standard Lean axioms proof of existence for the Bedford–Taylor pluripotential complex
Monge–Ampère Dirichlet problem $(dd^c u)^n = f\,dV$ on the unit ball $B_1(0) \subset \mathbb{C}^n$
($1 \le n$) with smooth strictly positive right-hand side $f \in C^2(\mathbb{C}^n)$ and smooth
boundary datum $g \in C^2(\mathbb{C}^n)$.

1. **Lower and upper Alexandrov `T₂` Monge–Ampère bounds**: at any interior point $z_0 \in B_1(0)$
   where the smooth Perron envelope `Complex.smoothBallPerronEnvelope n f g` admits a second-order
   Taylor expansion with quadratic model $Q$, both $f(z_0) \le 2^n H_n[Q](z_0)$ (via upper
   quadratic barrier and `Complex.smooth_ball_comparison`) and $2^n H_n[Q](z_0) \le f(z_0)$ (via
   lower quadratic perturbation glued with a finite regularized maximum collar into
   `Complex.smoothBallPerronSet`).
2. **Smooth unit-ball Dirichlet existence**: radial mollification of the semiconcave Perron
   envelope combined with Alexandrov's a.e. $T_2$ theorem and Lebesgue dominated convergence
   identifies the Bedford–Taylor measure of `Complex.smoothBallPerronEnvelope n f g` with
   $f\,dV$ on every concentric subball and hence on $B_1(0)$.

## Main declarations

* `Complex.bedfordTaylor_exists_dirichlet_unitBall_smooth`: existence of a continuous
  plurisubharmonic pluripotential solution on $B_1(0)$ agreeing with $g$ on $\partial B_1(0)$.
-/

public section

noncomputable section

open Asymptotics ComplexConjugate Filter Function Matrix MeasureTheory Metric Set
open scoped BigOperators CompactlySupported ComplexOrder ContDiff ENNReal Gradient
  InnerProductSpace Real Topology

namespace Complex

/-! ### Section 1: Lower Monge–Ampère Bound at a `T₂` Point -/

section LowerBound

variable {n : ℕ}

private lemma contDiff_quadModel (c : ℝ) (p z₀ : EuclideanSpace ℂ (Fin n))
    (A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)) :
    ContDiff ℝ ∞ (fun z ↦ c + ⟪p, z - z₀⟫_ℝ + ⟪A (z - z₀), z - z₀⟫_ℝ / 2) :=
  (contDiff_const.add ((innerSL ℝ p).contDiff.comp (contDiff_id.sub contDiff_const))).add
    (((A.contDiff.comp (contDiff_id.sub contDiff_const)).inner ℝ
      (contDiff_id.sub contDiff_const)).div_const 2)

private lemma leviMatrix_quad_const_eq (c₁ c₂ : ℝ) (p z₀ : EuclideanSpace ℂ (Fin n))
    (A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    leviMatrix (fun w ↦ c₁ + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2) z =
      leviMatrix (fun w ↦ c₂ + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2) z := by
  have heq : (fun w ↦ c₁ + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2) =
      fun w ↦ (c₂ + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2) + (c₁ - c₂) := by
    ext w; ring
  rw [heq, leviMatrix_add_const]

private lemma le_two_pow_mul_complexHessianOp_of_isLittleO (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ} (hf_c2 : ContDiff ℝ 2 f) (hg_c2 : ContDiff ℝ 2 g)
    {z₀ p : EuclideanSpace ℂ (Fin n)} (hz₀ : z₀ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    {A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)} (hA_symm : A.IsSymmetric)
    (hQ_psd : (leviMatrix
      (fun w ↦ smoothBallPerronEnvelope n f g z₀ + ⟪p, w - z₀⟫_ℝ +
        ⟪A (w - z₀), w - z₀⟫_ℝ / 2) z₀).PosSemidef)
    (hu_T2 : (fun z ↦ smoothBallPerronEnvelope n f g z - smoothBallPerronEnvelope n f g z₀ -
        ⟪p, z - z₀⟫_ℝ - ⟪A (z - z₀), z - z₀⟫_ℝ / 2) =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ 2) :
    f z₀ ≤ (2 : ℝ) ^ n *
      complexHessianOp n
        (fun w ↦ smoothBallPerronEnvelope n f g z₀ + ⟪p, w - z₀⟫_ℝ +
          ⟪A (w - z₀), w - z₀⟫_ℝ / 2) z₀ := by
  let E := EuclideanSpace ℂ (Fin n)
  let u := smoothBallPerronEnvelope n f g
  let Q : E → ℝ := fun w ↦ u z₀ + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2
  by_contra hlt; push Not at hlt
  let Q₀ : ℝ → E → ℝ := fun ε w ↦ Q w + ε * ‖w - z₀‖ ^ 2
  have htend_Q : Tendsto (fun ε : ℝ ↦ (2 : ℝ) ^ n * complexHessianOp n (Q₀ ε) z₀) (𝓝 0)
      (𝓝 ((2 : ℝ) ^ n * complexHessianOp n Q z₀)) :=
    tendsto_const_nhds.mul
      (tendsto_complexHessianOp_quad_add_mul_norm_sq n (u z₀) p z₀ hA_symm z₀)
  obtain ⟨ε₀, hε₀_pos, hε₀_lt⟩ := Metric.eventually_nhds_iff.mp
    (htend_Q.eventually (Iio_mem_nhds hlt))
  let ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀_pos
  have hQε_lt : (2 : ℝ) ^ n * complexHessianOp n (Q₀ ε) z₀ < f z₀ :=
    hε₀_lt (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hε₀_pos)
  have hu_T2' : (fun z ↦ u z - Q z) =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ 2 :=
    hu_T2.congr_left fun z ↦ by dsimp only [u, Q]; ring
  have hnhd_ball : ∀ᶠ z in 𝓝 z₀, z ∈ ball (0 : E) 1 := isOpen_ball.eventually_mem hz₀
  have hnhd_f : ∀ᶠ z in 𝓝 z₀, (2 : ℝ) ^ n * complexHessianOp n (Q₀ ε) z₀ < f z :=
    hf_c2.continuous.continuousAt.eventually (Ioi_mem_nhds hQε_lt)
  have hnhd_o : ∀ᶠ z in 𝓝 z₀, ‖u z - Q z‖ ≤ (ε / 2) * ‖‖z - z₀‖ ^ 2‖ :=
    hu_T2'.bound (half_pos hε_pos)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hnhd_ball.and (hnhd_f.and hnhd_o))
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hcl_sub : closedBall z₀ r ⊆ ball (0 : E) 1 := fun z hz ↦
    (hr₀_sub z (closedBall_subset_ball (half_lt_self hr₀_pos) hz)).1
  have hf_gt : ∀ z ∈ closedBall z₀ r, (2 : ℝ) ^ n * complexHessianOp n (Q₀ ε) z₀ < f z :=
    fun z hz ↦ (hr₀_sub z (closedBall_subset_ball (half_lt_self hr₀_pos) hz)).2.1
  have hu_err : ∀ z ∈ closedBall z₀ r, |u z - Q z| ≤ (ε / 2) * ‖z - z₀‖ ^ 2 := fun z hz ↦ by
    have h := (hr₀_sub z (closedBall_subset_ball (half_lt_self hr₀_pos) hz)).2.2
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖z - z₀‖)] using h
  let c_add : ℝ := u z₀ - (ε / 4) * r ^ 2
  let Qpos : E → ℝ :=
    fun w ↦ c_add + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2 + ε * ‖w - z₀‖ ^ 2
  have hQpos_psd : (leviMatrix
      (fun w ↦ c_add + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2) z₀).PosSemidef := by
    rw [leviMatrix_quad_const_eq c_add (u z₀) p z₀ A z₀]
    exact hQ_psd
  obtain ⟨hQpos_psh, hQpos_op⟩ :=
    isPlurisubharmonicOn_quad_add_mul_norm_sq n c_add p z₀ hA_symm hQpos_psd hε_pos.le
  have hQpos_op_eq : ∀ z, complexHessianOp n Qpos z = complexHessianOp n (Q₀ ε) z₀ := fun z ↦ by
    have h0 := (isPlurisubharmonicOn_quad_add_mul_norm_sq n (u z₀) p z₀ hA_symm hQ_psd
      hε_pos.le).2 z₀
    rw [hQpos_op z, leviMatrix_quad_const_eq c_add (u z₀) p z₀ A z₀, ← h0]
  have hQpos_cd : ContDiff ℝ 2 Qpos :=
    ((contDiff_quadModel c_add p z₀ A).of_le (by simp)).add
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))
  have hv_le_Qpos : ∀ v ∈ smoothBallPerronSet n f g, v z₀ ≤ u z₀ - (ε / 4) * r ^ 2 := by
    intro v hv
    have hv' := hv
    rw [smoothBallPerronSet_def] at hv'
    rcases hv' with ⟨hv_cont, hv_c2, hv_psh, hv_ma, -⟩
    have hball_open_sub : ball z₀ r ⊆ ball (0 : E) 1 := ball_subset_closedBall.trans hcl_sub
    have hcmp := smooth_ball_comparison hn hr_pos (hv_c2.mono hball_open_sub)
      (hQpos_cd.contDiffOn.mono (subset_univ _)) (hv_psh.mono hball_open_sub)
      (hv_cont.mono (hcl_sub.trans ball_subset_closedBall))
      hQpos_cd.continuous.continuousOn
      (fun z hz ↦ by
        have h1 : (2 : ℝ) ^ n * complexHessianOp n Qpos z < f z := by
          rw [hQpos_op_eq z]
          exact hf_gt z (ball_subset_closedBall hz)
        have h2 : f z ≤ (2 : ℝ) ^ n * complexHessianOp n v z := hv_ma z (hball_open_sub hz)
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        exact le_of_mul_le_mul_left (h1.le.trans h2) h2pos)
      (fun z hz ↦ by
        have hz_cb : z ∈ closedBall z₀ r := sphere_subset_closedBall hz
        have hvu : v z ≤ u z := le_smoothBallPerronEnvelope hn hg_c2.continuous.continuousOn
          hv (ball_subset_closedBall (hcl_sub hz_cb))
        have huQ : u z ≤ Q z + (ε / 2) * ‖z - z₀‖ ^ 2 := by
          linarith [(abs_le.mp (hu_err z hz_cb)).2]
        have hnr : ‖z - z₀‖ = r := by simpa [mem_sphere_iff_norm] using hz
        have hQpos_val : Qpos z = Q z + (3 * ε / 4) * r ^ 2 := by
          dsimp only [Qpos, Q, c_add]
          rw [hnr]
          ring
        rw [hnr] at huQ
        linarith [show 0 < (ε / 4) * r ^ 2 by positivity])
      z₀ (mem_ball_self hr_pos)
    have hQpos_z₀ : Qpos z₀ = u z₀ - (ε / 4) * r ^ 2 := by
      simp [Qpos, c_add]
    rwa [← hQpos_z₀]
  have hne : ((fun v : E → ℝ ↦ v z₀) '' smoothBallPerronSet n f g).Nonempty :=
    (smoothBallPerronSet_nonempty hn hf_c2.continuous.continuousOn hg_c2).image _
  have hu_le : u z₀ ≤ u z₀ - (ε / 4) * r ^ 2 := by
    conv_lhs => dsimp only [u]; rw [smoothBallPerronEnvelope_apply]
    refine csSup_le hne ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hv_le_Qpos v hv
  linarith [show 0 < (ε / 4) * r ^ 2 by positivity]

end LowerBound

/-! ### Section 2: Finite Regularized Maximum & Upper Monge–Ampère Bound at a `T₂` Point -/

section UpperBound

variable {n : ℕ}

private lemma smoothMax_mem_smoothBallPerronSet (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ} {γ : ℝ} (hγ : 0 < γ)
    {v₁ v₂ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hv₁ : v₁ ∈ smoothBallPerronSet n f g) (hv₂ : v₂ ∈ smoothBallPerronSet n f g) :
    smoothMax γ v₁ v₂ ∈ smoothBallPerronSet n f g := by
  rw [smoothBallPerronSet_def] at hv₁ hv₂ ⊢
  rcases hv₁ with ⟨hv₁_cont, hv₁_c2, hv₁_psh, hv₁_ma, hv₁_bdry⟩
  rcases hv₂ with ⟨hv₂_cont, hv₂_c2, hv₂_psh, hv₂_ma, hv₂_bdry⟩
  refine ⟨?_, contDiffOn_smoothMax (by simp) hγ.ne' hv₁_c2 hv₂_c2,
    isPlurisubharmonicOn_smoothMax hγ isOpen_ball hv₁_c2 hv₂_c2 hv₁_psh hv₂_psh, ?_, ?_⟩
  · exact contDiffOn_zero.mp
      (contDiffOn_smoothMax (by simp) hγ.ne'
        (contDiffOn_zero.mpr hv₁_cont) (contDiffOn_zero.mpr hv₂_cont))
  · intro z hz
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hle := le_complexHessianOp_smoothMax_of_isPlurisubharmonicOn hn hγ isOpen_ball
      (c := f z / (2 : ℝ) ^ n) hv₁_c2 hv₂_c2 hv₁_psh hv₂_psh hz
      ((div_le_iff₀' h2pos).mpr (hv₁_ma z hz)) ((div_le_iff₀' h2pos).mpr (hv₂_ma z hz))
    exact (div_le_iff₀' h2pos).mp hle
  · intro z hz
    exact (smoothMax_le_max hγ z).trans (max_le (hv₁_bdry z hz) (hv₂_bdry z hz))

private def foldMax {E : Type*} (γ : ℝ) (v₀ : E → ℝ) : List (E → ℝ) → E → ℝ
  | [] => v₀
  | v :: vs => foldMax γ (smoothMax γ v₀ v) vs

private lemma foldMax_mem_smoothBallPerronSet (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ} {γ : ℝ} (hγ : 0 < γ) :
    ∀ (vs : List (EuclideanSpace ℂ (Fin n) → ℝ)) (v₀ : EuclideanSpace ℂ (Fin n) → ℝ),
      v₀ ∈ smoothBallPerronSet n f g →
      (∀ v ∈ vs, v ∈ smoothBallPerronSet n f g) →
      foldMax γ v₀ vs ∈ smoothBallPerronSet n f g
  | [], _, hv₀, _ => hv₀
  | v :: vs, v₀, hv₀, hvs =>
      foldMax_mem_smoothBallPerronSet hn hγ vs (smoothMax γ v₀ v)
        (smoothMax_mem_smoothBallPerronSet hn hγ hv₀ (hvs v List.mem_cons_self))
        (fun w hw ↦ hvs w (List.mem_cons_of_mem v hw))

private lemma le_foldMax {E : Type*} {γ : ℝ} (hγ : 0 < γ) :
    ∀ (vs : List (E → ℝ)) (v₀ : E → ℝ) (z : E),
      v₀ z - (vs.length : ℝ) * (γ / 2) ≤ foldMax γ v₀ vs z ∧
        ∀ v ∈ vs, v z - (vs.length : ℝ) * (γ / 2) ≤ foldMax γ v₀ vs z
  | [], v₀, z => by simp [foldMax]
  | v :: vs, v₀, z => by
    obtain ⟨ih₀, ih_vs⟩ := le_foldMax hγ vs (smoothMax γ v₀ v) z
    have hsm₀ : v₀ z - γ / 2 ≤ smoothMax γ v₀ v z :=
      (sub_le_sub_right (le_max_left _ _) _).trans (max_sub_half_le_smoothMax hγ z)
    have hsm₁ : v z - γ / 2 ≤ smoothMax γ v₀ v z :=
      (sub_le_sub_right (le_max_right _ _) _).trans (max_sub_half_le_smoothMax hγ z)
    have hlen : ((v :: vs).length : ℝ) = (vs.length : ℝ) + 1 := by
      simp [Nat.cast_add]
    refine ⟨?_, ?_⟩
    · dsimp only [foldMax]
      rw [hlen]
      linarith
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw_vs
      · dsimp only [foldMax]
        rw [hlen]
        linarith
      · dsimp only [foldMax]
        rw [hlen]
        linarith [ih_vs w hw_vs]

private lemma two_pow_mul_complexHessianOp_le_of_isLittleO (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hf_pos : ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, 0 < f z)
    (hg_c2 : ContDiff ℝ 2 g)
    {z₀ p : EuclideanSpace ℂ (Fin n)} (hz₀ : z₀ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    {A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)} (hA_symm : A.IsSymmetric)
    (hQ_psd : (leviMatrix
      (fun w ↦ smoothBallPerronEnvelope n f g z₀ + ⟪p, w - z₀⟫_ℝ +
        ⟪A (w - z₀), w - z₀⟫_ℝ / 2) z₀).PosSemidef)
    (hu_T2 : (fun z ↦ smoothBallPerronEnvelope n f g z - smoothBallPerronEnvelope n f g z₀ -
        ⟪p, z - z₀⟫_ℝ - ⟪A (z - z₀), z - z₀⟫_ℝ / 2) =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ 2) :
    (2 : ℝ) ^ n *
      complexHessianOp n
        (fun w ↦ smoothBallPerronEnvelope n f g z₀ + ⟪p, w - z₀⟫_ℝ +
          ⟪A (w - z₀), w - z₀⟫_ℝ / 2) z₀ ≤ f z₀ := by
  let E := EuclideanSpace ℂ (Fin n)
  let u := smoothBallPerronEnvelope n f g
  let Q : E → ℝ := fun w ↦ u z₀ + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2
  by_contra hlt; push Not at hlt
  have hf_z₀ : 0 < f z₀ := hf_pos z₀ (ball_subset_closedBall hz₀)
  have hQ_det_pos : 0 < (leviMatrix Q z₀).det.re := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [← hermitianElemSymm_self, ← complexHessianOp_def]
    exact lt_of_mul_lt_mul_left (by simpa only [mul_zero] using hf_z₀.trans hlt) h2pos.le
  have hQ_pd : (leviMatrix Q z₀).PosDef := posDef_of_posSemidef_of_det_re_pos hn hQ_psd hQ_det_pos
  obtain ⟨δ, hδ_pos, hQ_sub_pd⟩ := exists_pos_sub_posDef_of_posDef hn hQ_pd
  let Q₀_sub : ℝ → E → ℝ := fun ε w ↦ Q w - ε * ‖w - z₀‖ ^ 2
  have htend_Q : Tendsto (fun ε : ℝ ↦ (2 : ℝ) ^ n * complexHessianOp n (Q₀_sub ε) z₀) (𝓝 0)
      (𝓝 ((2 : ℝ) ^ n * complexHessianOp n Q z₀)) :=
    tendsto_const_nhds.mul
      (tendsto_complexHessianOp_quad_sub_mul_norm_sq n (u z₀) p z₀ hA_symm z₀)
  obtain ⟨ε₀, hε₀_pos, hε₀_gt⟩ := Metric.eventually_nhds_iff.mp
    (htend_Q.eventually (Ioi_mem_nhds hlt))
  let ε : ℝ := min (ε₀ / 2) δ
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) hδ_pos
  have hεδ : ε ≤ δ := min_le_right _ _
  have hQε_gt : f z₀ < (2 : ℝ) ^ n * complexHessianOp n (Q₀_sub ε) z₀ :=
    hε₀_gt (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε₀_pos))
  have hu_T2' : (fun z ↦ u z - Q z) =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ 2 :=
    hu_T2.congr_left fun z ↦ by dsimp only [u, Q]; ring
  have hnhd_ball : ∀ᶠ z in 𝓝 z₀, z ∈ ball (0 : E) 1 := isOpen_ball.eventually_mem hz₀
  have hnhd_f : ∀ᶠ z in 𝓝 z₀, f z < (2 : ℝ) ^ n * complexHessianOp n (Q₀_sub ε) z₀ :=
    hf_c2.continuous.continuousAt.eventually (Iio_mem_nhds hQε_gt)
  have hnhd_o : ∀ᶠ z in 𝓝 z₀, ‖u z - Q z‖ ≤ (ε / 4) * ‖‖z - z₀‖ ^ 2‖ :=
    hu_T2'.bound (by positivity)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hnhd_ball.and (hnhd_f.and hnhd_o))
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hcl_sub : closedBall z₀ r ⊆ ball (0 : E) 1 := fun z hz ↦
    (hr₀_sub z (closedBall_subset_ball (half_lt_self hr₀_pos) hz)).1
  have hf_lt : ∀ z ∈ closedBall z₀ r, f z < (2 : ℝ) ^ n * complexHessianOp n (Q₀_sub ε) z₀ :=
    fun z hz ↦ (hr₀_sub z (closedBall_subset_ball (half_lt_self hr₀_pos) hz)).2.1
  have hu_err : ∀ z ∈ closedBall z₀ r, |u z - Q z| ≤ (ε / 4) * ‖z - z₀‖ ^ 2 := fun z hz ↦ by
    have h := (hr₀_sub z (closedBall_subset_ball (half_lt_self hr₀_pos) hz)).2.2
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖z - z₀‖)] using h
  let c_sub : ℝ := u z₀ + (ε / 2) * r ^ 2
  let Qneg : E → ℝ :=
    fun w ↦ c_sub + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2 - ε * ‖w - z₀‖ ^ 2
  have hQneg_sub_psd : (leviMatrix
      (fun w ↦ c_sub + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2) z₀ -
      (δ : ℂ) • 1).PosSemidef := by
    rw [leviMatrix_quad_const_eq c_sub (u z₀) p z₀ A z₀]
    exact hQ_sub_pd.posSemidef
  obtain ⟨hQneg_psh, hQneg_op⟩ :=
    isPlurisubharmonicOn_quad_sub_mul_norm_sq n c_sub p z₀ hA_symm hε_pos.le hεδ hQneg_sub_psd
  have hQneg_op_eq :
      ∀ z, complexHessianOp n Qneg z = complexHessianOp n (Q₀_sub ε) z₀ := fun z ↦ by
    have h0 := (isPlurisubharmonicOn_quad_sub_mul_norm_sq n (u z₀) p z₀ hA_symm hε_pos.le hεδ
      hQ_sub_pd.posSemidef).2 z₀
    rw [hQneg_op z, leviMatrix_quad_const_eq c_sub (u z₀) p z₀ A z₀, ← h0]
  have hQneg_cd : ContDiff ℝ 2 Qneg :=
    ((contDiff_quadModel c_sub p z₀ A).of_le (by simp)).sub
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))
  let η : ℝ := (ε / 8) * r ^ 2
  have hη_pos : 0 < η := by positivity
  have hcov_pt : ∀ w ∈ sphere z₀ r, ∃ v ∈ smoothBallPerronSet n f g, ∃ ρ : ℝ, 0 < ρ ∧
      ball w ρ ⊆ ball (0 : E) 1 ∧ ∀ z ∈ ball w ρ, Qneg z + η < v z := by
    intro w hw
    have hw_cb : w ∈ closedBall z₀ r := sphere_subset_closedBall hw
    have hw_ball : w ∈ ball (0 : E) 1 := hcl_sub hw_cb
    have hnr : ‖w - z₀‖ = r := by simpa [mem_sphere_iff_norm] using hw
    have hQneg_w : Qneg w ≤ u w - 2 * η := by
      have hQ_u : Q w ≤ u w + (ε / 4) * r ^ 2 := by
        have h := hu_err w hw_cb
        rw [hnr] at h
        linarith [(abs_le.mp h).1]
      dsimp only [Q] at hQ_u
      dsimp only [Qneg, c_sub, η]
      rw [hnr]
      linarith
    have hne : ((fun v : E → ℝ ↦ v w) '' smoothBallPerronSet n f g).Nonempty :=
      (smoothBallPerronSet_nonempty hn hf_c2.continuous.continuousOn hg_c2).image _
    have hu_lt : u w - η < sSup ((fun v : E → ℝ ↦ v w) '' smoothBallPerronSet n f g) := by
      rw [← smoothBallPerronEnvelope_apply]
      linarith
    obtain ⟨_, ⟨v, hv, rfl⟩, hv_gt⟩ := exists_lt_of_lt_csSup hne hu_lt
    have hv_gt' : η < v w - Qneg w := by linarith
    have hv' := hv
    rw [smoothBallPerronSet_def] at hv'
    have hv_cont_at : ContinuousAt v w :=
      hv'.1.continuousAt
        (mem_nhds_iff.mpr ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, hw_ball⟩)
    have hdiff_cont : ContinuousAt (fun z ↦ v z - Qneg z) w :=
      hv_cont_at.sub hQneg_cd.continuous.continuousAt
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.eventually_nhds_iff_ball.mp
      ((isOpen_ball.eventually_mem hw_ball).and (hdiff_cont.eventually (Ioi_mem_nhds hv_gt')))
    exact ⟨v, hv, ρ, hρ_pos, fun z hz ↦ (hρ_sub z hz).1, fun z hz ↦ by linarith [(hρ_sub z hz).2]⟩
  choose! v hv_mem ρ hv_spec using hcov_pt
  obtain ⟨t, ht_sub, ht_fin, hcov⟩ := (isCompact_sphere z₀ r).elim_finite_subcover_image
    (c := fun w ↦ ball w (ρ w)) (fun _ _ ↦ isOpen_ball)
    (fun w hw ↦ mem_biUnion hw (mem_ball_self (hv_spec w hw).1))
  let s : Finset E := ht_fin.toFinset
  have hs_sub : ∀ w ∈ s, w ∈ sphere z₀ r := fun w hw ↦ ht_sub (ht_fin.mem_toFinset.mp hw)
  have hsph_cov : sphere z₀ r ⊆ ⋃ w ∈ s, ball w (ρ w) := fun z hz ↦ by
    obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.mp (hcov hz)
    exact mem_biUnion (ht_fin.mem_toFinset.mpr hwt) hzw
  have hs_ne : s.Nonempty := by
    have he_norm : ‖(EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ) : EuclideanSpace ℂ (Fin n))‖ = 1 := by
      simp
    let z_sph : E := z₀ + r • (EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ) : EuclideanSpace ℂ (Fin n))
    have hz_sph : z_sph ∈ sphere z₀ r := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le,
        he_norm, mul_one]
    obtain ⟨w, hws, _⟩ := mem_iUnion₂.mp (hsph_cov hz_sph)
    exact ⟨w, hws⟩
  obtain ⟨v₀, vs, hL⟩ : ∃ v₀ vs, s.toList.map v = v₀ :: vs := by
    cases hL : s.toList.map v with
    | nil =>
      exfalso
      have hemp : s.toList = [] := List.map_eq_nil_iff.mp hL
      obtain ⟨w, hw⟩ := hs_ne
      exact List.not_mem_nil (hemp ▸ Finset.mem_toList.mpr hw)
    | cons v₀ vs => exact ⟨v₀, vs, rfl⟩
  let γ₀ : ℝ := η / ((vs.length : ℝ) + 1)
  have hγ₀_pos : 0 < γ₀ := div_pos hη_pos (by positivity)
  let vStar : E → ℝ := foldMax γ₀ v₀ vs
  have hv₀_mem : v₀ ∈ smoothBallPerronSet n f g := by
    have hmem : v₀ ∈ s.toList.map v := by rw [hL]; exact List.mem_cons_self
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hmem
    exact hv_mem w (hs_sub w (Finset.mem_toList.mp hw))
  have hvs_mem : ∀ w ∈ vs, w ∈ smoothBallPerronSet n f g := by
    intro u₁ hu₁
    have hmem : u₁ ∈ s.toList.map v := by rw [hL]; exact List.mem_cons_of_mem v₀ hu₁
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hmem
    exact hv_mem w (hs_sub w (Finset.mem_toList.mp hw))
  have hvStar_mem : vStar ∈ smoothBallPerronSet n f g :=
    foldMax_mem_smoothBallPerronSet hn hγ₀_pos vs v₀ hv₀_mem hvs_mem
  let U_cov : Set E := ⋃ w ∈ s, ball w (ρ w)
  have hU_cov_open : IsOpen U_cov := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hvStar_gt_cov : ∀ z ∈ U_cov, Qneg z + η / 2 < vStar z := by
    intro z hz
    obtain ⟨w, hws, hzw⟩ := mem_iUnion₂.mp hz
    have hvw_gt : Qneg z + η < v w z := (hv_spec w (hs_sub w hws)).2.2 z hzw
    have hvw_mem : v w ∈ v₀ :: vs := by
      rw [← hL]
      exact List.mem_map_of_mem (Finset.mem_toList.mpr hws)
    have hloss : (vs.length : ℝ) * (γ₀ / 2) ≤ η / 2 := by
      dsimp only [γ₀]
      have hden : (0 : ℝ) < (vs.length : ℝ) + 1 := by positivity
      calc (vs.length : ℝ) * (η / ((vs.length : ℝ) + 1) / 2)
          = ((vs.length : ℝ) / ((vs.length : ℝ) + 1)) * (η / 2) := by ring
        _ ≤ 1 * (η / 2) :=
            mul_le_mul_of_nonneg_right ((div_le_one hden).mpr (by linarith)) (by positivity)
        _ = η / 2 := one_mul _
    obtain ⟨hfold₀, hfold_vs⟩ := le_foldMax hγ₀_pos vs v₀ z
    have hvw_le : v w z - (vs.length : ℝ) * (γ₀ / 2) ≤ vStar z := by
      rcases List.mem_cons.mp hvw_mem with h_eq | h_in
      · simpa [h_eq] using hfold₀
      · exact hfold_vs (v w) h_in
    linarith
  obtain ⟨δ_col, hδ_col_pos, hδ_col_sub⟩ :=
    (isCompact_sphere z₀ r).exists_thickening_subset_open hU_cov_open hsph_cov
  let r₁ : ℝ := max (r / 2) (r - δ_col / 2)
  have hr₁_pos : 0 < r₁ := lt_max_of_lt_left (half_pos hr_pos)
  have hr₁_lt : r₁ < r := max_lt (half_lt_self hr_pos) (sub_lt_self r (half_pos hδ_col_pos))
  have hcollar : ∀ z ∈ ball z₀ r ∩ (closedBall z₀ r₁)ᶜ, Qneg z + η / 2 < vStar z := by
    intro z ⟨hz_b, hz_ncb⟩
    have hdist_gt : r₁ < ‖z - z₀‖ := by
      rw [mem_compl_iff, mem_closedBall_iff_norm, not_le] at hz_ncb
      exact hz_ncb
    have hdist_lt : ‖z - z₀‖ < r := by
      rw [mem_ball_iff_norm] at hz_b
      exact hz_b
    have hnorm_pos : 0 < ‖z - z₀‖ := hr₁_pos.trans hdist_gt
    let w₀ : E := z₀ + (r / ‖z - z₀‖) • (z - z₀)
    have hw₀_sph : w₀ ∈ sphere z₀ r := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr_pos.le hnorm_pos.le),
        div_mul_cancel₀ _ hnorm_pos.ne']
    have hzw₀_dist : dist z w₀ < δ_col := by
      have hvec : z - w₀ = (1 - r / ‖z - z₀‖) • (z - z₀) := by
        dsimp only [w₀]
        rw [sub_smul, one_smul]
        abel
      rw [dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs]
      have hneg : 1 - r / ‖z - z₀‖ ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hnorm_pos, one_mul]
        exact hdist_lt.le
      rw [abs_of_nonpos hneg]
      have hcalc : -(1 - r / ‖z - z₀‖) * ‖z - z₀‖ = r - ‖z - z₀‖ := by
        field_simp [hnorm_pos.ne']; ring
      rw [hcalc]
      have hsub_le : r - r₁ ≤ δ_col / 2 := by
        linarith [le_max_right (r / 2) (r - δ_col / 2)]
      linarith
    exact hvStar_gt_cov z (hδ_col_sub (Metric.mem_thickening_iff.mpr ⟨w₀, hw₀_sph, hzw₀_dist⟩))
  classical
  let γ₂ : ℝ := η / 4
  have hγ₂_pos : 0 < γ₂ := by positivity
  let W : E → ℝ := fun z ↦ if z ∈ ball z₀ r then smoothMaxRaw γ₂ vStar Qneg z else vStar z
  let U₁ : Set E := ball z₀ r
  let U₂ : Set E := (closedBall z₀ r₁)ᶜ
  have hU₁_open : IsOpen U₁ := isOpen_ball
  have hU₂_open : IsOpen U₂ := isClosed_closedBall.isOpen_compl
  have hU₁_sub : U₁ ⊆ ball (0 : E) 1 := ball_subset_closedBall.trans hcl_sub
  have hW_U₁ : EqOn W (smoothMaxRaw γ₂ vStar Qneg) U₁ := fun z hz ↦ by
    dsimp only [W]
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hz)
  have hW_U₂ : EqOn W vStar U₂ := fun z hz ↦ by
    dsimp only [W]
    split_ifs with hzb
    · have hgt := hcollar z ⟨hzb, hz⟩
      exact smoothMaxRaw_eq_left hγ₂_pos (by dsimp only [γ₂]; linarith)
    · rfl
  have hvStar' := hvStar_mem
  rw [smoothBallPerronSet_def] at hvStar'
  rcases hvStar' with ⟨hvStar_cont, hvStar_c2, hvStar_psh, hvStar_ma, hvStar_bdry⟩
  have hW_cont : ContinuousOn W (closedBall 0 1) := by
    intro z hz
    by_cases hzb : z ∈ U₁
    · have hsm_c2 : ContDiffOn ℝ 2 (smoothMaxRaw γ₂ vStar Qneg) U₁ :=
        contDiffOn_smoothMaxRaw (by simp) hγ₂_pos.ne' (hvStar_c2.mono hU₁_sub)
          hQneg_cd.contDiffOn
      have hev : W =ᶠ[𝓝 z] smoothMaxRaw γ₂ vStar Qneg :=
        eventually_of_mem (hU₁_open.mem_nhds hzb) hW_U₁
      exact ((hsm_c2.continuousOn.continuousAt (hU₁_open.mem_nhds hzb)).congr
        hev.symm).continuousWithinAt
    · have hz₂ : z ∈ U₂ := fun hmem ↦ hzb (closedBall_subset_ball hr₁_lt hmem)
      have hev : W =ᶠ[𝓝 z] vStar := eventually_of_mem (hU₂_open.mem_nhds hz₂) hW_U₂
      exact (hvStar_cont z hz).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_eventually_nhds hev) (hW_U₂ hz₂)
  have hW_c2 : ContDiffOn ℝ 2 W (ball 0 1) := by
    intro z hz
    by_cases hzb : z ∈ U₁
    · have hsm_c2 : ContDiffOn ℝ 2 (smoothMaxRaw γ₂ vStar Qneg) U₁ :=
        contDiffOn_smoothMaxRaw (by simp) hγ₂_pos.ne' (hvStar_c2.mono hU₁_sub)
          hQneg_cd.contDiffOn
      have hev : W =ᶠ[𝓝 z] smoothMaxRaw γ₂ vStar Qneg :=
        eventually_of_mem (hU₁_open.mem_nhds hzb) hW_U₁
      exact ((hsm_c2.contDiffAt (hU₁_open.mem_nhds hzb)).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · have hz₂ : z ∈ U₂ := fun hmem ↦ hzb (closedBall_subset_ball hr₁_lt hmem)
      have hev : W =ᶠ[𝓝 z] vStar := eventually_of_mem (hU₂_open.mem_nhds hz₂) hW_U₂
      exact ((hvStar_c2.contDiffAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq
        hev).contDiffWithinAt
  have hW_psh : IsPlurisubharmonicOn (fun z ↦ (W z : EReal)) (ball 0 1) := by
    refine isPlurisubharmonicOn_of_locally isOpen_ball fun z hz ↦ ?_
    by_cases hzb : z ∈ U₁
    · refine ⟨U₁, hU₁_open, hzb, hU₁_sub, ?_⟩
      refine (isPlurisubharmonicOn_smoothMaxRaw hγ₂_pos hU₁_open (hvStar_c2.mono hU₁_sub)
        hQneg_cd.contDiffOn (hvStar_psh.mono hU₁_sub) (hQneg_psh.mono (subset_univ _))).congr ?_
      intro w hw
      simp [hW_U₁ hw]
    · have hz₂ : z ∈ U₂ := fun hmem ↦ hzb (closedBall_subset_ball hr₁_lt hmem)
      refine ⟨ball 0 1 ∩ U₂, isOpen_ball.inter hU₂_open, ⟨hz, hz₂⟩, inter_subset_left, ?_⟩
      refine (hvStar_psh.mono inter_subset_left).congr ?_
      intro w hw
      simp [hW_U₂ hw.2]
  have hW_ma : ∀ z ∈ ball (0 : E) 1, f z ≤ (2 : ℝ) ^ n * complexHessianOp n W z := by
    intro z hz
    by_cases hzb : z ∈ U₁
    · have hev : W =ᶠ[𝓝 z] smoothMaxRaw γ₂ vStar Qneg :=
        eventually_of_mem (hU₁_open.mem_nhds hzb) hW_U₁
      rw [complexHessianOp_congr_of_eventuallyEq n hev]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hQneg_ma : f z ≤ (2 : ℝ) ^ n * complexHessianOp n Qneg z := by
        rw [hQneg_op_eq z]
        exact (hf_lt z (ball_subset_closedBall hzb)).le
      have hle := le_complexHessianOp_smoothMaxRaw_of_isPlurisubharmonicOn hn hγ₂_pos hU₁_open
        (c := f z / (2 : ℝ) ^ n) (hvStar_c2.mono hU₁_sub) hQneg_cd.contDiffOn
        (hvStar_psh.mono hU₁_sub) (hQneg_psh.mono (subset_univ _)) hzb
        ((div_le_iff₀' h2pos).mpr (hvStar_ma z hz)) ((div_le_iff₀' h2pos).mpr hQneg_ma)
      exact (div_le_iff₀' h2pos).mp hle
    · have hz₂ : z ∈ U₂ := fun hmem ↦ hzb (closedBall_subset_ball hr₁_lt hmem)
      have hev : W =ᶠ[𝓝 z] vStar := eventually_of_mem (hU₂_open.mem_nhds hz₂) hW_U₂
      rw [complexHessianOp_congr_of_eventuallyEq n hev]
      exact hvStar_ma z hz
  have hW_bdry : ∀ z ∈ sphere (0 : E) 1, W z ≤ g z := by
    intro z hz
    have hz_not_U₁ : z ∉ U₁ := fun hmem ↦ by
      have hz_b := hU₁_sub hmem
      rw [mem_ball_zero_iff] at hz_b
      rw [mem_sphere_zero_iff_norm] at hz
      linarith
    have heq : W z = vStar z := by
      dsimp only [W]
      exact ite_eq_right_iff.mpr fun hmem ↦ False.elim (hz_not_U₁ hmem)
    rw [heq]
    exact hvStar_bdry z hz
  have hW_mem : W ∈ smoothBallPerronSet n f g := by
    rw [smoothBallPerronSet_def]
    exact ⟨hW_cont, hW_c2, hW_psh, hW_ma, hW_bdry⟩
  have hW_le : W z₀ ≤ u z₀ := le_smoothBallPerronEnvelope hn hg_c2.continuous.continuousOn hW_mem
    (ball_subset_closedBall hz₀)
  have hW_z₀ : W z₀ = smoothMaxRaw γ₂ vStar Qneg z₀ := by
    dsimp only [W]
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (mem_ball_self hr_pos))
  have hQneg_le_W : Qneg z₀ ≤ W z₀ := by
    rw [hW_z₀]
    exact (le_max_right _ _).trans (max_le_smoothMaxRaw hγ₂_pos z₀)
  have hQneg_z₀ : Qneg z₀ = u z₀ + (ε / 2) * r ^ 2 := by simp [Qneg, c_sub]
  linarith [show 0 < (ε / 2) * r ^ 2 by positivity]

end UpperBound

/-! ### Section 3: Smooth Unit-Ball Dirichlet Existence -/

section DirichletExistence

private lemma norm_add_radius_lt_one_of_closedBall_subset_ball {n : ℕ} (hn : 1 ≤ n)
    {z₀ : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall z₀ r ⊆ ball (0 : EuclideanSpace ℂ (Fin n)) 1) : ‖z₀‖ + r < 1 := by
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    let e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ)
    have he : ‖e‖ = 1 := by simp [e]
    have hmem : r • e ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) r := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, he, mul_one]
    have hb := hsub hmem
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, he, mul_one] at hb
    simpa using hb
  · have hnorm_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
    let w : EuclideanSpace ℂ (Fin n) := z₀ + (r / ‖z₀‖) • z₀
    have hw_cb : w ∈ closedBall z₀ r := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr.le hnorm_pos.le),
        div_mul_cancel₀ _ hnorm_pos.ne']
    have hw_b := hsub hw_cb
    rw [mem_ball_zero_iff] at hw_b
    have hw_eq : w = (1 + r / ‖z₀‖) • z₀ := by
      dsimp only [w]
      rw [add_smul, one_smul]
    rw [hw_eq, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hnorm_pos.ne'] at hw_b
    exact hw_b

private lemma bedfordTaylorMeasure_restrict_ball_eq {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hf_pos : ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, 0 < f z)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closedBall 0 1))
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (ball 0 1))
    {K R₁ R₂ : ℝ} (hR₁_pos : 0 < R₁) (hR₁_lt_R₂ : R₁ < R₂) (hR₂_lt_1 : R₂ < 1) (hK_nn : 0 ≤ K)
    (hu_semi_R₂ : TauCeti.IsSemiConcaveOn K (ball (0 : EuclideanSpace ℂ (Fin n)) R₂) u)
    (hT2_eq : ∀ z₀ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) R₁,
      ∀ p : EuclideanSpace ℂ (Fin n),
      ∀ A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n), A.IsSymmetric →
      (leviMatrix
        (fun w ↦ u z₀ + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2) z₀).PosSemidef →
      ((fun z ↦ u z - u z₀ - ⟪p, z - z₀⟫_ℝ - ⟪A (z - z₀), z - z₀⟫_ℝ / 2) =o[𝓝 z₀]
        fun z ↦ ‖z - z₀‖ ^ 2) →
      (2 : ℝ) ^ n *
        complexHessianOp n (fun w ↦ u z₀ + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2) z₀ =
          f z₀) :
    (bedfordTaylorMeasure (ball (0 : EuclideanSpace ℂ (Fin n)) 1) u).restrict (ball 0 R₁) =
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
        (fun z ↦ ENNReal.ofReal (f z))).restrict (ball 0 R₁) := by
  have hR₁_lt_1 : R₁ < 1 := hR₁_lt_R₂.trans hR₂_lt_1
  have hR₂_ball_sub : ball (0 : EuclideanSpace ℂ (Fin n)) R₂ ⊆ ball 0 1 :=
    ball_subset_ball hR₂_lt_1.le
  have hR₁_ball_sub : ball (0 : EuclideanSpace ℂ (Fin n)) R₁ ⊆ ball 0 R₂ :=
    ball_subset_ball hR₁_lt_R₂.le
  obtain ⟨φ, hφ_reg, hφ_unif, hφ_T2⟩ := exists_mollified_psh_of_isSemiConcaveOn hR₁_pos hR₁_lt_R₂
    hK_nn (hu_cont.mono (hR₂_ball_sub.trans ball_subset_closedBall)) (hu_psh.mono hR₂_ball_sub)
    hu_semi_R₂
  let δ₀ : ℝ := (R₂ - R₁) / 4
  have hδ₀_pos : 0 < δ₀ := by positivity
  let δ : ℕ → ℝ := fun k ↦ δ₀ / ((k : ℝ) + 1)
  have hδ_mem : ∀ k : ℕ, δ k ∈ Ioc (0 : ℝ) ((R₂ - R₁) / 4) := fun k ↦
    ⟨div_pos hδ₀_pos (by positivity),
      div_le_self hδ₀_pos.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])⟩
  have hδ_tend : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop),
        Eventually.of_forall fun k ↦ (hδ_mem k).1⟩
  let ψ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ := fun k ↦ φ (δ k)
  have hψ_reg : ∀ k, ContDiffOn ℝ 2 (ψ k) (ball 0 R₁) ∧
      IsPlurisubharmonicOn (fun z ↦ (ψ k z : EReal)) (ball 0 R₁) := fun k ↦
    ⟨((hφ_reg (δ k) (hδ_mem k)).1.of_le (by simp)).contDiffOn, (hφ_reg (δ k) (hδ_mem k)).2.1⟩
  have hψ_unif : TendstoUniformlyOn ψ u atTop (ball 0 R₁) := fun v hv ↦
    hδ_tend.eventually (hφ_unif v hv)
  have hψ_lim : TendstoLocallyUniformlyOn ψ u atTop (ball 0 R₁) :=
    hψ_unif.tendstoLocallyUniformlyOn
  have hbt : IsBedfordTaylorMeasureOn (ball 0 1) u (bedfordTaylorMeasure (ball 0 1) u) :=
    isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
      ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure isOpen_ball
        (hu_cont.mono ball_subset_closedBall) hu_psh⟩
  have hae_T2 := hu_semi_R₂.ae_existsUnique_isSymmetric_isLittleO (μ := volume) isOpen_ball
  have hae_conv : ∀ᵐ w ∂volume, w ∈ ball (0 : EuclideanSpace ℂ (Fin n)) R₁ →
      Tendsto (fun k ↦ (2 : ℝ) ^ n * complexHessianOp n (ψ k) w) atTop (𝓝 (f w)) := by
    filter_upwards [hae_T2] with w hw hw_R₁
    obtain ⟨-, A, ⟨hA_symm, -, hu_T2⟩, -⟩ := hw (hR₁_ball_sub hw_R₁)
    obtain ⟨ht_op, hQ_psd⟩ := hφ_T2 w hw_R₁ (∇ u w) A hA_symm hu_T2
    have heq_f := hT2_eq w hw_R₁ (∇ u w) A hA_symm hQ_psd hu_T2
    have ht_ψ := (tendsto_const_nhds (x := (2 : ℝ) ^ n)).mul (ht_op.comp hδ_tend)
    change Tendsto (fun k ↦ (2 : ℝ) ^ n * complexHessianOp n (ψ k) w) atTop (𝓝 (f w))
    rwa [heq_f] at ht_ψ
  have hμ_fin : ∀ L : Set (EuclideanSpace ℂ (Fin n)), IsCompact L →
      L ⊆ ball (0 : EuclideanSpace ℂ (Fin n)) R₁ →
      bedfordTaylorMeasure (ball (0 : EuclideanSpace ℂ (Fin n)) 1) u L < ⊤ :=
    fun L hL hL_sub ↦ hbt.2.1 L hL (hL_sub.trans (ball_subset_ball hR₁_lt_1.le))
  have hν_fin : ∀ L : Set (EuclideanSpace ℂ (Fin n)), IsCompact L →
      L ⊆ ball (0 : EuclideanSpace ℂ (Fin n)) R₁ →
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
        (fun z ↦ ENNReal.ofReal (f z))) L < ⊤ := fun L hL _ ↦ by
    rw [withDensity_apply _ hL.measurableSet]
    obtain ⟨Mf, hMf⟩ := hL.exists_bound_of_continuousOn hf_c2.continuous.continuousOn
    have hle : ∫⁻ z in L, ENNReal.ofReal (f z) ∂volume ≤
        ∫⁻ _z in L, ENNReal.ofReal (max Mf 0) ∂volume :=
      setLIntegral_mono' hL.measurableSet fun z hz ↦
        ENNReal.ofReal_le_ofReal ((le_abs_self (f z)).trans ((hMf z hz).trans (le_max_left _ _)))
    rw [setLIntegral_const] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL.measure_lt_top)
  refine measure_restrict_eq_of_integral_cc_eq isOpen_ball hμ_fin hν_fin fun χ hχ_sub ↦ ?_
  have hbt_lim := hbt.2.2 (ball 0 R₁) isOpen_ball (ball_subset_ball hR₁_lt_1.le) ψ hψ_reg
    hψ_lim χ hχ_sub
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable
      (fun z ↦ χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z))
      (volume.restrict (ball (0 : EuclideanSpace ℂ (Fin n)) R₁)) := fun k ↦
    have hcd : ContDiffOn ℝ 2 (ψ k) univ :=
      ((hφ_reg (δ k) (hδ_mem k)).1.of_le (by simp)).contDiffOn
    have hop : Continuous (complexHessianOp n (ψ k)) :=
      continuousOn_univ.mp (continuousOn_complexHessianOp_self isOpen_univ hcd)
    (χ.continuous.mul (continuous_const.mul hop)).aestronglyMeasurable
  have hbound_int : Integrable (fun z ↦ ‖χ z‖ * K ^ n)
      (volume.restrict (ball (0 : EuclideanSpace ℂ (Fin n)) R₁)) :=
    ((χ.continuous.integrable_of_hasCompactSupport
      χ.hasCompactSupport).norm.mul_const (K ^ n)).restrict
  have hbound_le : ∀ k : ℕ, ∀ᵐ z ∂(volume.restrict (ball (0 : EuclideanSpace ℂ (Fin n)) R₁)),
      ‖χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z)‖ ≤ ‖χ z‖ * K ^ n := fun k ↦
    ae_restrict_of_forall_mem isOpen_ball.measurableSet fun z hz ↦ by
      obtain ⟨h_nn, h_le⟩ := (hφ_reg (δ k) (hδ_mem k)).2.2 z hz
      rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (by positivity) h_nn)]
      exact mul_le_mul_of_nonneg_left h_le (norm_nonneg _)
  have hlim_ae : ∀ᵐ z ∂(volume.restrict (ball (0 : EuclideanSpace ℂ (Fin n)) R₁)),
      Tendsto (fun k ↦ χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z)) atTop
        (𝓝 (χ z * f z)) := by
    rw [ae_restrict_iff' isOpen_ball.measurableSet]
    filter_upwards [hae_conv] with z hz hz_R₁
    exact tendsto_const_nhds.mul (hz hz_R₁)
  have hdct_lim : Tendsto
      (fun k ↦ ∫ z in ball (0 : EuclideanSpace ℂ (Fin n)) R₁,
        χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume)
      atTop (𝓝 (∫ z in ball (0 : EuclideanSpace ℂ (Fin n)) R₁, χ z * f z ∂volume)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun z ↦ ‖χ z‖ * K ^ n)
      hF_meas hbound_int hbound_le hlim_ae
  have hμ_int : ∫ z in ball (0 : EuclideanSpace ℂ (Fin n)) R₁,
      χ z ∂(bedfordTaylorMeasure (ball 0 1) u) =
      ∫ z in ball (0 : EuclideanSpace ℂ (Fin n)) R₁, χ z * f z ∂volume :=
    tendsto_nhds_unique hbt_lim hdct_lim
  have hf_meas : AEMeasurable (fun z ↦ ENNReal.ofReal (f z))
      (volume.restrict (ball (0 : EuclideanSpace ℂ (Fin n)) R₁)) :=
    (ENNReal.continuous_ofReal.comp hf_c2.continuous).aemeasurable
  have hf_top : ∀ᵐ z ∂(volume.restrict (ball (0 : EuclideanSpace ℂ (Fin n)) R₁)),
      ENNReal.ofReal (f z) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hν_int : ∫ z in ball (0 : EuclideanSpace ℂ (Fin n)) R₁,
      χ z ∂((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
        (fun z ↦ ENNReal.ofReal (f z))) =
      ∫ z in ball (0 : EuclideanSpace ℂ (Fin n)) R₁, χ z * f z ∂volume := by
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hf_meas hf_top χ
      isOpen_ball.measurableSet]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
    have hf_nn : 0 ≤ f z :=
      (hf_pos z (ball_subset_closedBall (ball_subset_ball hR₁_lt_1.le hz))).le
    rw [ENNReal.toReal_ofReal hf_nn, smul_eq_mul, mul_comm]
  exact hμ_int.trans hν_int.symm

/-- **Existence for the Bedford–Taylor complex Monge–Ampère Dirichlet problem on the unit ball
with smooth positive datum (`1 ≤ n`)**: for `f, g ∈ C²(ℂⁿ)` with `f > 0` on `closedBall 0 1`,
`Complex.smoothBallPerronEnvelope n f g` is continuous on `closedBall 0 1`, equals `g` on
`sphere 0 1`, and is a pluripotential Monge–Ampère solution of `(dd^c u)^n = f dV` on
`ball 0 1`. -/
theorem bedfordTaylor_exists_dirichlet_unitBall_smooth {n : ℕ} (hn : 1 ≤ n)
    {f g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_pos : ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, 0 < f z)
    (hg_c2 : ContDiff ℝ 2 g) :
    ContinuousOn (smoothBallPerronEnvelope n f g) (closedBall 0 1) ∧
      IsPluripotentialMASol (ball 0 1) (fun z _ ↦ f z) (smoothBallPerronEnvelope n f g) ∧
      EqOn (smoothBallPerronEnvelope n f g) g (sphere 0 1) := by
  obtain ⟨hu_cont, hu_psh, hu_bdry, hu_semi, _⟩ :=
    smoothBallPerronEnvelope_dirichlet_data hn hf_c2 hf_pos hg_c2
  refine ⟨hu_cont, (isPluripotentialMASol_iff _ _ _).mpr
    ⟨hu_cont.mono ball_subset_closedBall, hu_psh, ?_⟩, hu_bdry⟩
  refine measure_restrict_eq_of_eq_on_closedBall_subset isOpen_ball fun z₀ r hr hball_sub ↦ ?_
  have hsum_lt : ‖z₀‖ + r < 1 := norm_add_radius_lt_one_of_closedBall_subset_ball hn hr hball_sub
  let R₁ : ℝ := (‖z₀‖ + r + 1) / 2
  let R₂ : ℝ := (R₁ + 1) / 2
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; linarith [norm_nonneg z₀]
  have hR₁_lt_1 : R₁ < 1 := by dsimp only [R₁]; linarith
  have hR₁_lt_R₂ : R₁ < R₂ := by dsimp only [R₂]; linarith
  have hR₂_lt_1 : R₂ < 1 := by dsimp only [R₂]; linarith
  have hR₂_pos : 0 < R₂ := hR₁_pos.trans hR₁_lt_R₂
  have hball_R₁ : ball z₀ r ⊆ ball (0 : EuclideanSpace ℂ (Fin n)) R₁ := fun z hz ↦ by
    rw [mem_ball_iff_norm] at hz
    rw [mem_ball_zero_iff]
    calc ‖z‖ = ‖(z - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ < r + ‖z₀‖ := by linarith
      _ < R₁ := by dsimp only [R₁]; linarith
  obtain ⟨K, hK_nn, hu_semi_R₂⟩ := hu_semi R₂ ⟨hR₂_pos, hR₂_lt_1⟩
  have hR₁_eq := bedfordTaylorMeasure_restrict_ball_eq hf_c2 hf_pos hu_cont hu_psh
    hR₁_pos hR₁_lt_R₂ hR₂_lt_1 hK_nn hu_semi_R₂ fun w hw_R₁ p A hA_symm hQ_psd hu_T2 ↦ by
      have hw_1 : w ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
        ball_subset_ball hR₁_lt_1.le hw_R₁
      exact le_antisymm
        (two_pow_mul_complexHessianOp_le_of_isLittleO hn hf_c2 hf_pos hg_c2 hw_1 hA_symm hQ_psd
          hu_T2)
        (le_two_pow_mul_complexHessianOp_of_isLittleO hn hf_c2 hg_c2 hw_1 hA_symm hQ_psd hu_T2)
  calc (bedfordTaylorMeasure (ball (0 : EuclideanSpace ℂ (Fin n)) 1)
          (smoothBallPerronEnvelope n f g)).restrict (ball z₀ r)
      = (bedfordTaylorMeasure (ball (0 : EuclideanSpace ℂ (Fin n)) 1)
          (smoothBallPerronEnvelope n f g)).restrict (ball z₀ r ∩ ball 0 R₁) := by
          rw [inter_eq_left.mpr hball_R₁]
    _ = ((bedfordTaylorMeasure (ball (0 : EuclideanSpace ℂ (Fin n)) 1)
            (smoothBallPerronEnvelope n f g)).restrict (ball 0 R₁)).restrict (ball z₀ r) :=
          (Measure.restrict_restrict isOpen_ball.measurableSet).symm
    _ = (((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
            (fun z ↦ ENNReal.ofReal (f z))).restrict (ball 0 R₁)).restrict (ball z₀ r) := by
          rw [hR₁_eq]
    _ = ((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
            (fun z ↦ ENNReal.ofReal (f z))).restrict (ball z₀ r ∩ ball 0 R₁) :=
          Measure.restrict_restrict isOpen_ball.measurableSet
    _ = ((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
            (fun z ↦ ENNReal.ofReal (f z))).restrict (ball z₀ r) := by
          rw [inter_eq_left.mpr hball_R₁]

end DirichletExistence

end Complex
