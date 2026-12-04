module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.BlaschkeGeometry
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.RadialPot

import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.DomainExhaustion
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.ExactBarriers
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.InteriorBootstrap
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.InteriorThirdOrder
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.PogorelovEstimates
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Smooth-Exhaustion Reduction for Classical Cheng–Yau Potentials

This file reduces the existence of classical Cheng–Yau Monge–Ampère potentials
(`TauCeti.IsChengYauPotential Ω u`) on arbitrary bounded nonempty open convex domains
`Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) to their existence on smooth strictly convex bounded
domains (`TauCeti.SmoothStrictlyConvexDomain n`).

## Proof outline

1. **Inner exhaustion (`DomainExhaustion.lean`)**: shift `Ω` so `0 ∈ Ω` and exhaust `Ω` from
   inside by smooth strictly convex domains `D k` with `closure (D k).domain ⊆ (D (k + 1)).domain`
   and `⋃ k, (D k).domain = Ω`.
2. **Monotone limit & boundary barriers**: solve `(-u_k)^(n+2) det(D² u_k) = 1` on `(D k).domain`
   with `u_k = 0` on `frontier (D k).domain`. By the comparison principle (`ExactBarriers`),
   `u_{k+1} ≤ u_k < 0`, bounded below globally by `ballBarrier 0 R_out` and at every boundary
   point `z ∈ frontier Ω` by the supporting-simplex barrier `b_z` (`b_z z = 0`). The pointwise
   decreasing limit `u` satisfies `b_z ≤ u ≤ 0` on `closure Ω`, so `u` is continuous at
   `frontier Ω` with `u = 0` on `frontier Ω`.
3. **Uniform interior `C³` bounds & `C^∞` bootstrap**: on any ball `closedBall x₀ r ⊆ Ω`, an inner
   ball barrier bounds `-u_k ≥ 4 c₀ > 0`; compactness of `closure Ω \ ⋃_z {b_z > -c₀}` keeps
   `{u_k < -c₀}` uniformly inside `(D k).domain`, giving a convexity `C¹` bound, hence uniform `C²`
   (`PogorelovEstimates`) and `C³` (`InteriorThirdOrder`) bounds on `closedBall x₀ r`.
   Arzelà–Ascoli yields `C^{2,1/2}_loc` convergence of a subsequence to `u`, transferring the PDE
   and positive definiteness of `D² u`, and `contDiffOn_of_chengYau_holder_hessian` upgrades `u`
   to `C^∞(Ω)`.

## Main declaration

- `TauCeti.exists_isChengYauPotential_of_smooth_exhaustion`: existence of `IsChengYauPotential Ω u`
  on any bounded nonempty open convex domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) assuming existence on every
  `SmoothStrictlyConvexDomain n`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal Real

namespace TauCeti

section ExhaustionHelpers

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Convexity interior gradient bound: if `w` is `C²` with positive semidefinite Hessian and
satisfies `-M₀ ≤ w ≤ 0` on `ball x δ`, then `‖∇ w x‖ ≤ M₀ / δ`. -/
private lemma norm_gradient_le_of_convex_ball {W : Set E} (hW : IsOpen W)
    {x : E} {δ M₀ : ℝ} (hδ : 0 < δ) (hM₀ : 0 ≤ M₀) (hball : ball x δ ⊆ W)
    {w : E → ℝ} (hw : ContDiffOn ℝ 2 w W)
    (hpsd : ∀ y ∈ ball x δ, ∀ v : E, 0 ≤ ⟪fderiv ℝ (∇ w) y v, v⟫_ℝ)
    (hlow : ∀ y ∈ ball x δ, -M₀ ≤ w y) (hup : ∀ y ∈ ball x δ, w y ≤ 0) :
    ‖∇ w x‖ ≤ M₀ / δ := by
  by_cases hgn : ∇ w x = 0
  · rw [hgn, norm_zero]; exact div_nonneg hM₀ hδ.le
  have hgn_pos : 0 < ‖∇ w x‖ := norm_pos_iff.mpr hgn
  let e : E := ‖∇ w x‖⁻¹ • ∇ w x
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgn_pos.ne']
  have he_inner : ⟪e, ∇ w x⟫_ℝ = ‖∇ w x‖ := by
    rw [real_inner_comm, real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
    field_simp [hgn_pos.ne']
  have hgrad_cd : ContDiffOn ℝ 1 (∇ w) W :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
      (hw.fderiv_of_isOpen hW (by norm_num))
  have hstep : ∀ t ∈ Ioo (0 : ℝ) δ, t * ‖∇ w x‖ ≤ M₀ := by
    intro t ht
    let φ : ℝ → ℝ := fun s ↦ w (x + s • e)
    let g : ℝ → ℝ := fun s ↦ ⟪e, ∇ w (x + s • e)⟫_ℝ
    have hmem : ∀ s ∈ Icc (0 : ℝ) t, x + s • e ∈ ball x δ := fun s hs ↦ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs.1, he_norm, mul_one]
      exact hs.2.trans_lt ht.2
    have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ x + r • e) e s := fun s ↦ by
      simpa using ((hasDerivAt_id s).smul_const e).const_add x
    have hφ_d : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt φ (g s) s := fun s hs ↦ by
      have hd : DifferentiableAt ℝ w (x + s • e) :=
        (hw.contDiffAt (hW.mem_nhds (hball (hmem s hs)))).differentiableAt (by simp)
      have hc := hd.hasFDerivAt.comp_hasDerivAt s (hline s)
      rw [← inner_gradient_left, real_inner_comm] at hc
      exact hc
    have hg_d : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivAt g ⟪fderiv ℝ (∇ w) (x + s • e) e, e⟫_ℝ s := fun s hs ↦ by
      have hd : DifferentiableAt ℝ (∇ w) (x + s • e) :=
        (hgrad_cd.contDiffAt (hW.mem_nhds (hball (hmem s hs)))).differentiableAt one_ne_zero
      let L : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E e
      have hcomp := L.hasFDerivAt.comp_hasDerivAt s (hd.hasFDerivAt.comp_hasDerivAt s (hline s))
      simpa only [L, g, Function.comp_def, InnerProductSpace.toDual_apply_apply,
        real_inner_comm] using hcomp
    have hg_mono : MonotoneOn g (Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s hs ↦ (hg_d s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hg_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hg_d s (interior_subset hs)).deriv]
          exact hpsd _ (hmem s (interior_subset hs)) e)
    let ψ : ℝ → ℝ := fun s ↦ φ s - s * ‖∇ w x‖
    have hψ_d : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt ψ (g s - ‖∇ w x‖) s := fun s hs ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ r * ‖∇ w x‖) (1 * ‖∇ w x‖) s :=
        (hasDerivAt_id s).mul_const ‖∇ w x‖
      simpa only [ψ, one_mul] using (hφ_d s hs).fun_sub hlin
    have hψ_mono : MonotoneOn ψ (Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s hs ↦ (hψ_d s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hψ_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hsI : s ∈ Icc (0 : ℝ) t := interior_subset hs
          rw [(hψ_d s hsI).deriv]
          have h0 : g 0 = ‖∇ w x‖ := by simpa [g] using he_inner
          linarith [hg_mono ⟨le_rfl, ht.1.le⟩ hsI hsI.1])
    have hle := hψ_mono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1.le
    have hψ0 : ψ 0 = w x := by simp [ψ, φ]
    have hx_low : -M₀ ≤ w x := hlow x (mem_ball_self hδ)
    have hxt_up : w (x + t • e) ≤ 0 := hup _ (hmem t ⟨ht.1.le, le_rfl⟩)
    dsimp only [ψ, φ] at hle
    linarith
  by_contra hlt
  push Not at hlt
  have hdiv_lt : M₀ / ‖∇ w x‖ < δ := by
    rw [div_lt_iff₀ hgn_pos]
    rw [div_lt_iff₀ hδ] at hlt
    linarith
  let t : ℝ := (M₀ / ‖∇ w x‖ + δ) / 2
  have ht_mem : t ∈ Ioo (0 : ℝ) δ := by
    refine ⟨?_, ?_⟩
    · have : 0 ≤ M₀ / ‖∇ w x‖ := div_nonneg hM₀ hgn_pos.le
      dsimp only [t]; linarith
    · dsimp only [t]; linarith
  have ht_gt : M₀ / ‖∇ w x‖ < t := by dsimp only [t]; linarith
  have hmul_gt : M₀ < t * ‖∇ w x‖ := (div_lt_iff₀ hgn_pos).mp ht_gt
  linarith [hstep t ht_mem]

/-- A symmetric positive semidefinite operator on `ℝⁿ` with nonzero determinant is strictly
positive definite. -/
private lemma posDef_of_isSymmetric_nonneg_det_ne_zero {H : E →L[ℝ] E}
    (hSym : H.toLinearMap.IsSymmetric) (hPSD : ∀ v : E, 0 ≤ ⟪H v, v⟫_ℝ)
    (hdet : H.det ≠ 0) :
    ∀ v : E, v ≠ 0 → 0 < ⟪H v, v⟫_ℝ := by
  intro v hv
  refine lt_of_le_of_ne (hPSD v) fun h0 ↦ ?_
  have hunit : IsUnit H.toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det H.toLinearMap).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨u, hu⟩ := hunit
  have hHv_ne : H v ≠ 0 := fun hHv0 ↦ by
    have h1 : (↑u⁻¹ * H.toLinearMap) v = v := by
      rw [← hu, Units.inv_mul, one_apply_eq_self]
    have h2 : (↑u⁻¹ * H.toLinearMap) v = 0 := by
      change (↑u⁻¹ : E →ₗ[ℝ] E) (H v) = 0
      rw [hHv0, map_zero]
    exact hv (h1.symm.trans h2)
  let w : E := H v
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hHv_ne)
  have hHw_nn : 0 ≤ ⟪H w, w⟫_ℝ := hPSD w
  have hden_pos : 0 < ⟪H w, w⟫_ℝ + 1 := by linarith
  let t : ℝ := ‖w‖ ^ 2 / (⟪H w, w⟫_ℝ + 1)
  have ht_pos : 0 < t := div_pos hw_pos hden_pos
  have hexp : ⟪H (v - t • w), v - t • w⟫_ℝ =
      -2 * t * ‖w‖ ^ 2 + t ^ 2 * ⟪H w, w⟫_ℝ := by
    have hsym_wv : ⟪H w, v⟫_ℝ = ‖w‖ ^ 2 := by
      have hs := hSym w v
      change ⟪H w, v⟫_ℝ = ⟪w, H v⟫_ℝ at hs
      rw [hs, real_inner_self_eq_norm_sq]
    have hHv_w : ⟪H v, w⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, h0.symm, hsym_wv, hHv_w]
    ring
  have hnn := hPSD (v - t • w)
  rw [hexp] at hnn
  have ht_mul : t * (⟪H w, w⟫_ℝ + 1) = ‖w‖ ^ 2 := div_mul_cancel₀ _ hden_pos.ne'
  have hstrict : t ^ 2 * ⟪H w, w⟫_ℝ < t * ‖w‖ ^ 2 := by
    have h1 : t ^ 2 * ⟪H w, w⟫_ℝ < t ^ 2 * (⟪H w, w⟫_ℝ + 1) := by
      nlinarith [sq_pos_of_pos ht_pos]
    have h2 : t ^ 2 * (⟪H w, w⟫_ℝ + 1) = t * (t * (⟪H w, w⟫_ℝ + 1)) := by ring
    rw [h2, ht_mul] at h1
    exact h1
  nlinarith

private lemma fderiv_gradient_eq_comp_fderiv_fderiv {w : E → ℝ} {x : E}
    (hw : ContDiffAt ℝ 2 w x) :
    fderiv ℝ (∇ w) x =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ w) x) := by
  let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
  have hd : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp := L.hasFDerivAt.comp x hd.hasFDerivAt
  exact hcomp.fderiv

private lemma norm_fderiv_fderiv_eq_norm_fderiv_gradient {w : E → ℝ} {x : E}
    (hw : ContDiffAt ℝ 2 w x) :
    ‖fderiv ℝ (fderiv ℝ w) x‖ = ‖fderiv ℝ (∇ w) x‖ := by
  rw [fderiv_gradient_eq_comp_fderiv_fderiv hw]
  let L := (InnerProductSpace.toDual ℝ E).symm
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have h1 : ‖fderiv ℝ (fderiv ℝ w) x v‖ =
        ‖(L.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ w) x)) v‖ :=
      (L.norm_map _).symm
    rw [h1]
    exact ContinuousLinearMap.le_opNorm _ v
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have h1 : ‖(L.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ w) x)) v‖ =
        ‖fderiv ℝ (fderiv ℝ w) x v‖ := L.norm_map _
    rw [h1]
    exact ContinuousLinearMap.le_opNorm _ v

private lemma norm_fderiv_eq_norm_gradient (w : E → ℝ) (x : E) :
    ‖fderiv ℝ w x‖ = ‖∇ w x‖ := by
  change ‖fderiv ℝ w x‖ = ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ w x)‖
  exact ((InnerProductSpace.toDual ℝ E).symm.norm_map _).symm

private lemma norm_fderiv_three_eq_iteratedFDeriv (w : E → ℝ) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x‖ = ‖iteratedFDeriv ℝ 3 w x‖ := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv,
    norm_iteratedFDeriv_fderiv]

private lemma continuous_clm_det : Continuous (fun A : E →L[ℝ] E ↦ A.det) := by
  have heq : (fun A : E →L[ℝ] E ↦ A.det) = fun A ↦
      (Matrix.of fun i j : Fin n ↦
        ⟪A (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ).det :=
    funext fun A ↦ det_toLinearMap_eq_matrixDet A
  rw [heq]
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  have h1 : Continuous fun A : E →L[ℝ] E ↦ A (EuclideanSpace.single j 1) :=
    (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j 1)).continuous
  exact h1.inner continuous_const

/-- Arzelà–Ascoli sequential compactness on a closed ball for uniformly bounded, uniformly
Lipschitz sequences with values in a finite-dimensional normed space. -/
private lemma exists_subseq_tendstoUniformlyOn_of_lipschitz
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {x₀ : E} {ρ M L : ℝ} (hL : 0 ≤ L) {F : ℕ → E → Y}
    (hM : ∀ p, ∀ x ∈ closedBall x₀ ρ, ‖F p x‖ ≤ M)
    (hLip : ∀ p, ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ,
      dist (F p x) (F p y) ≤ L * dist x y) :
    ∃ (φ : ℕ → ℕ) (G : E → Y), StrictMono φ ∧ ContinuousOn G (closedBall x₀ ρ) ∧
      TendstoUniformlyOn (fun p ↦ F (φ p)) G atTop (closedBall x₀ ρ) := by
  let K : Set E := closedBall x₀ ρ
  have instComp : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ ρ)
  have hF_cont : ∀ p, ContinuousOn (F p) K := fun p ↦ by
    refine Metric.continuousOn_iff.mpr fun x hx ε hε ↦
      ⟨ε / (L + 1), by positivity, fun y hy hxy ↦ ?_⟩
    have h1 := hLip p y hy x hx
    have h2 : L * dist y x ≤ L * (ε / (L + 1)) :=
      mul_le_mul_of_nonneg_left hxy.le hL
    have h3 : L * (ε / (L + 1)) < ε := by
      have hpos : 0 < L + 1 := by linarith
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith
    exact h1.trans_lt (h2.trans_lt h3)
  let f : ℕ → BoundedContinuousFunction K Y := fun p ↦
    BoundedContinuousFunction.mkOfBound
      ⟨K.domRestrict (F p), (hF_cont p).domRestrict⟩ (2 * M)
      fun z w ↦ (dist_le_norm_add_norm _ _).trans (by
        have hz := hM p z.1 z.2
        have hw := hM p w.1 w.2
        change ‖F p z.1‖ + ‖F p w.1‖ ≤ 2 * M
        linarith)
  have hf_apply : ∀ p (z : K), f p z = F p z.1 := fun _ _ ↦ rfl
  let A : Set (BoundedContinuousFunction K Y) := range f
  have hcomp_cl : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : Y) M)
      (isCompact_closedBall 0 M) A ?_ ?_
    · rintro g z ⟨p, rfl⟩
      rw [mem_closedBall_zero_iff, hf_apply]
      exact hM p z.1 z.2
    · intro z
      rw [Metric.equicontinuousAt_iff_pair]
      intro ε hε
      let δ : ℝ := ε / (2 * (L + 1))
      have hδ : 0 < δ := by positivity
      refine ⟨Metric.ball z δ, Metric.ball_mem_nhds z hδ, ?_⟩
      rintro w₁ hw₁ w₂ hw₂ ⟨_, p, rfl⟩
      rw [hf_apply, hf_apply]
      have hwdist : dist w₁.1 w₂.1 < 2 * δ := by
        calc dist w₁.1 w₂.1 ≤ dist w₁.1 z.1 + dist z.1 w₂.1 := dist_triangle _ _ _
          _ = dist w₁ z + dist w₂ z := by rw [dist_comm z.1 w₂.1]; rfl
          _ < δ + δ := add_lt_add (mem_ball.mp hw₁) (mem_ball.mp hw₂)
          _ = 2 * δ := by ring
      have h1 := hLip p w₁.1 w₁.2 w₂.1 w₂.2
      have h2 : L * dist w₁.1 w₂.1 ≤ L * (2 * δ) := mul_le_mul_of_nonneg_left hwdist.le hL
      have h3 : L * (2 * δ) < ε := by
        have hpos : 0 < L + 1 := by linarith
        have h2δ : 2 * δ = ε / (L + 1) := by dsimp only [δ]; field_simp [hpos.ne']
        rw [h2δ, mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith
      exact h1.trans_lt (h2.trans_lt h3)
  obtain ⟨g, -, φ, hφ_mono, hφ_tend⟩ :=
    hcomp_cl.isSeqCompact (fun p ↦ subset_closure ⟨p, rfl⟩)
  classical
  let G : E → Y := fun x ↦ if hx : x ∈ K then g ⟨x, hx⟩ else 0
  have hG_cont : ContinuousOn G K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hreq : K.domRestrict G = g := funext fun z ↦ by simp [G, z.2]
    rw [hreq]
    exact g.continuous
  have htu : TendstoUniformlyOn (fun p ↦ F (φ p)) G atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφ_tend) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun p hp x hx ↦ ?_⟩
    have hpt : dist (g ⟨x, hx⟩) (f (φ p) ⟨x, hx⟩) ≤ dist g (f (φ p)) := by
      rw [dist_comm, dist_comm g]
      exact BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : K)
    have hGx : G x = g ⟨x, hx⟩ := by simp [G, hx]
    rw [hGx, ← hf_apply (φ p) ⟨x, hx⟩]
    exact hpt.trans_lt (by simpa [dist_comm] using hN p hp)
  exact ⟨φ, G, hφ_mono, hG_cont, htu⟩

/-- Compact subsets of an increasing open union are contained in a single stage. -/
private lemma exists_subset_of_isCompact_iUnion_mono {U : ℕ → Set E}
    (hU_open : ∀ k, IsOpen (U k)) (hU_mono : ∀ k m, k ≤ m → U k ⊆ U m)
    {K : Set E} (hK : IsCompact K) (hK_sub : K ⊆ ⋃ k, U k) :
    ∃ k₀ : ℕ, K ⊆ U k₀ := by
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU_open hK_sub
  let k₀ : ℕ := s.sup id
  refine ⟨k₀, hs.trans ?_⟩
  intro x hx
  simp only [mem_iUnion] at hx
  obtain ⟨k, hks, hxk⟩ := hx
  exact hU_mono k k₀ (Finset.le_sup (f := id) hks) hxk

/-- Extract `C²` regularity, local `1/2`-Hölder Hessian, positive definiteness, and the
Cheng–Yau PDE on `ball x₀ r` from uniform `C¹`/`C²`/`C³` bounds for a pointwise-convergent
sequence of Cheng–Yau potentials on `closedBall x₀ r`. -/
private lemma local_regularity_of_uniform_C3 {x₀ : E} {r M₁ Lam M₃ : ℝ}
    (hr : 0 < r) (hLam : 0 ≤ Lam) (hM₃ : 0 ≤ M₃)
    {u : E → ℝ} {v : ℕ → E → ℝ}
    (hv_cd : ∀ p, ContDiffOn ℝ ∞ (v p) (ball x₀ (2 * r)))
    (hv_pd : ∀ p, ∀ x ∈ ball x₀ (2 * r),
      ∀ ξ : E, ξ ≠ 0 → 0 < ⟪fderiv ℝ (∇ (v p)) x ξ, ξ⟫_ℝ)
    (hv_pde : ∀ p, ∀ x ∈ ball x₀ (2 * r),
      (-v p x) ^ (n + 2) * (fderiv ℝ (∇ (v p)) x).det = 1)
    (hv_tend : ∀ x ∈ ball x₀ r, Tendsto (fun p ↦ v p x) atTop (𝓝 (u x)))
    (hbd₁ : ∀ p, ∀ x ∈ closedBall x₀ r, ‖fderiv ℝ (v p) x‖ ≤ M₁)
    (hbd₂ : ∀ p, ∀ x ∈ closedBall x₀ r, ‖fderiv ℝ (fderiv ℝ (v p)) x‖ ≤ Lam)
    (hbd₃ : ∀ p, ∀ x ∈ closedBall x₀ r, ‖iteratedFDeriv ℝ 3 (v p) x‖ ≤ M₃) :
    ContDiffOn ℝ 2 u (ball x₀ r) ∧
    (∃ K : ℝ≥0,
      HolderOnWith K (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 2 u) (closedBall x₀ (r / 2))) ∧
    (∀ ξ : E, ξ ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x₀ ξ, ξ⟫_ℝ) ∧
    (-u x₀) ^ (n + 2) * (fderiv ℝ (∇ u) x₀).det = 1 := by
  have hcb_sub : closedBall x₀ r ⊆ ball x₀ (2 * r) := closedBall_subset_ball (by linarith)
  have hlip₁ : ∀ p, ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r,
      dist (fderiv ℝ (v p) x) (fderiv ℝ (v p) y) ≤ Lam * dist x y := by
    intro p x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    refine (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le ?_ (hbd₂ p) hy hx
    intro z hz
    exact (((hv_cd p).contDiffAt (isOpen_ball.mem_nhds (hcb_sub hz))).fderiv_right (m := 1)
      (by simp)).differentiableAt one_ne_zero
  have hlip₂ : ∀ p, ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r,
      dist (fderiv ℝ (fderiv ℝ (v p)) x) (fderiv ℝ (fderiv ℝ (v p)) y) ≤
        M₃ * dist x y := by
    intro p x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    have hbd₃' : ∀ z ∈ closedBall x₀ r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (v p))) z‖ ≤ M₃ :=
      fun z hz ↦ by rw [norm_fderiv_three_eq_iteratedFDeriv]; exact hbd₃ p z hz
    refine (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le ?_ hbd₃' hy hx
    intro z hz
    have hcd3 : ContDiffAt ℝ 3 (v p) z :=
      ((hv_cd p).contDiffAt (isOpen_ball.mem_nhds (hcb_sub hz))).of_le (by simp)
    have h1 : ContDiffAt ℝ 2 (fderiv ℝ (v p)) z := hcd3.fderiv_right (m := 2) (by norm_num)
    exact (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let Pair := (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)
  let F : ℕ → E → Pair := fun p x ↦ (fderiv ℝ (v p) x, fderiv ℝ (fderiv ℝ (v p)) x)
  obtain ⟨φ, G, hφ_mono, hG_cont, hG_tu⟩ :=
    exists_subseq_tendstoUniformlyOn_of_lipschitz (F := F) (M := max M₁ Lam) (L := max Lam M₃)
      (le_max_of_le_left hLam)
      (fun p x hx ↦ by rw [Prod.norm_def]; exact max_le_max (hbd₁ p x hx) (hbd₂ p x hx))
      (fun p x hx y hy ↦ by
        rw [Prod.dist_eq]
        refine max_le ?_ ?_
        · exact (hlip₁ p x hx y hy).trans
            (mul_le_mul_of_nonneg_right (le_max_left Lam M₃) dist_nonneg)
        · exact (hlip₂ p x hx y hy).trans
            (mul_le_mul_of_nonneg_right (le_max_right Lam M₃) dist_nonneg))
  let g₁ : E → E →L[ℝ] ℝ := fun x ↦ (G x).1
  let g₂ : E → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ (G x).2
  have hg₁_tu :
      TendstoUniformlyOn (fun p ↦ fderiv ℝ (v (φ p))) g₁ atTop (ball x₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff] at hG_tu ⊢
    intro ε hε
    filter_upwards [hG_tu ε hε] with p hp x hx
    exact (le_max_left (dist (G x).1 (F (φ p) x).1) _).trans_lt (hp x (ball_subset_closedBall hx))
  have hg₂_tu :
      TendstoUniformlyOn (fun p ↦ fderiv ℝ (fderiv ℝ (v (φ p)))) g₂ atTop
        (ball x₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff] at hG_tu ⊢
    intro ε hε
    filter_upwards [hG_tu ε hε] with p hp x hx
    exact (le_max_right _ (dist (G x).2 (F (φ p) x).2)).trans_lt (hp x (ball_subset_closedBall hx))
  have hball_sub2 : ball x₀ r ⊆ ball x₀ (2 * r) := ball_subset_ball (by linarith)
  have hu_fd : ∀ x ∈ ball x₀ r, HasFDerivAt u (g₁ x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hg₁_tu
      (fun p y hy ↦ (((hv_cd (φ p)).contDiffAt
        (isOpen_ball.mem_nhds (hball_sub2 hy))).differentiableAt (by simp)).hasFDerivAt)
      (fun y hy ↦ (hv_tend y hy).comp hφ_mono.tendsto_atTop) hx
  have hg₁_fd : ∀ x ∈ ball x₀ r, HasFDerivAt g₁ (g₂ x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hg₂_tu
      (fun p y hy ↦ (((hv_cd (φ p)).contDiffAt
        (isOpen_ball.mem_nhds (hball_sub2 hy))).fderiv_right (m := 1)
          (by simp)).differentiableAt one_ne_zero |>.hasFDerivAt)
      (fun y hy ↦ hg₁_tu.tendsto_at hy) hx
  have hfd_eq : EqOn (fderiv ℝ u) g₁ (ball x₀ r) := fun x hx ↦ (hu_fd x hx).fderiv
  have hfd2_eq : EqOn (fderiv ℝ (fderiv ℝ u)) g₂ (ball x₀ r) := fun x hx ↦ by
    have hev : fderiv ℝ u =ᶠ[𝓝 x] g₁ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hfd_eq
    rw [hev.fderiv_eq]
    exact (hg₁_fd x hx).fderiv
  have hu_c2 : ContDiffOn ℝ 2 u (ball x₀ r) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) + 1 : ℕ) by norm_num,
      Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ (hu_fd x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), ?_⟩
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) + 1 : ℕ) by norm_num,
      Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ ?_, fun h ↦ absurd h (by simp),
      contDiffOn_zero.mpr (((continuous_snd.comp_continuousOn hG_cont).mono
        ball_subset_closedBall).congr hfd2_eq)⟩
    have hev : fderiv ℝ u =ᶠ[𝓝 x] g₁ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hfd_eq
    exact ((hg₁_fd x hx).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
  have hhol : ∃ K : ℝ≥0,
      HolderOnWith K (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 2 u) (closedBall x₀ (r / 2)) := by
    let K : ℝ≥0 := (M₃ * Real.sqrt r).toNNReal
    refine ⟨K, (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).mp ?_⟩
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hx' : x ∈ ball x₀ r := closedBall_subset_ball (by linarith) hx
    have hy' : y ∈ ball x₀ r := closedBall_subset_ball (by linarith) hy
    rw [hfd2_eq hx', hfd2_eq hy']
    have hlip_lim : dist (g₂ x) (g₂ y) ≤ M₃ * dist x y :=
      le_of_tendsto ((hg₂_tu.tendsto_at hx').dist (hg₂_tu.tendsto_at hy'))
        (Filter.Eventually.of_forall fun p ↦
          hlip₂ (φ p) x (ball_subset_closedBall hx') y (ball_subset_closedBall hy'))
    have hd_le : dist x y ≤ r := by
      rw [mem_closedBall] at hx hy
      calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle _ _ _
        _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
        _ ≤ r / 2 + r / 2 := add_le_add hx hy
        _ = r := add_halves r
    have hhalf : dist x y ≤ Real.sqrt r * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      have hcast : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      rw [hcast, ← Real.sqrt_eq_rpow]
      calc dist x y = Real.sqrt (dist x y) * Real.sqrt (dist x y) :=
            (Real.mul_self_sqrt dist_nonneg).symm
        _ ≤ Real.sqrt r * Real.sqrt (dist x y) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd_le) (Real.sqrt_nonneg _)
    have hK_coe : (K : ℝ) = M₃ * Real.sqrt r :=
      Real.coe_toNNReal _ (mul_nonneg hM₃ (Real.sqrt_nonneg r))
    rw [hK_coe, mul_assoc]
    exact hlip_lim.trans (mul_le_mul_of_nonneg_left hhalf hM₃)
  have hx₀_ball : x₀ ∈ ball x₀ r := mem_ball_self hr
  have hhess_tend :
      Tendsto (fun p ↦ fderiv ℝ (∇ (v (φ p))) x₀) atTop
        (𝓝 (fderiv ℝ (∇ u) x₀)) := by
    let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
    let compL : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E) :=
      ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E L
    have h0 : Tendsto (fun p ↦ fderiv ℝ (fderiv ℝ (v (φ p))) x₀) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ u) x₀)) := by
      rw [hfd2_eq hx₀_ball]
      exact hg₂_tu.tendsto_at hx₀_ball
    have hlim_eq : compL (fderiv ℝ (fderiv ℝ u) x₀) = fderiv ℝ (∇ u) x₀ :=
      (fderiv_gradient_eq_comp_fderiv_fderiv
        (hu_c2.contDiffAt (isOpen_ball.mem_nhds hx₀_ball))).symm
    have h1 := compL.continuous.continuousAt.tendsto.comp h0
    rw [hlim_eq] at h1
    refine h1.congr fun p ↦ ?_
    exact (fderiv_gradient_eq_comp_fderiv_fderiv
      (((hv_cd (φ p)).contDiffAt (isOpen_ball.mem_nhds (hball_sub2 hx₀_ball))).of_le
        (by simp))).symm
  have hpde_x₀ : (-u x₀) ^ (n + 2) * (fderiv ℝ (∇ u) x₀).det = 1 := by
    have h1 :
        Tendsto (fun p ↦ (-v (φ p) x₀) ^ (n + 2) * (fderiv ℝ (∇ (v (φ p))) x₀).det)
          atTop (𝓝 ((-u x₀) ^ (n + 2) * (fderiv ℝ (∇ u) x₀).det)) :=
      (((hv_tend x₀ hx₀_ball).comp hφ_mono.tendsto_atTop).neg.pow (n + 2)).mul
        (continuous_clm_det.continuousAt.tendsto.comp hhess_tend)
    have h2 :
        Tendsto (fun p ↦ (-v (φ p) x₀) ^ (n + 2) * (fderiv ℝ (∇ (v (φ p))) x₀).det)
          atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr fun p ↦ ?_
      exact (hv_pde (φ p) x₀ (hball_sub2 hx₀_ball)).symm
    exact tendsto_nhds_unique h1 h2
  have hpd_x₀ : ∀ ξ : E, ξ ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x₀ ξ, ξ⟫_ℝ := by
    have hsym : (fderiv ℝ (∇ u) x₀).toLinearMap.IsSymmetric :=
      isSymmetric_fderiv_gradient_of_contDiffOn isOpen_ball hu_c2 hx₀_ball
    have hdet_ne : (fderiv ℝ (∇ u) x₀).det ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hpde_x₀
      exact zero_ne_one hpde_x₀
    have hpsd : ∀ ξ : E, 0 ≤ ⟪fderiv ℝ (∇ u) x₀ ξ, ξ⟫_ℝ := fun ξ ↦ by
      have hcont : Continuous fun A : E →L[ℝ] E ↦ ⟪A ξ, ξ⟫_ℝ :=
        (ContinuousLinearMap.apply ℝ E ξ).continuous.inner continuous_const
      have ht : Tendsto (fun p ↦ ⟪fderiv ℝ (∇ (v (φ p))) x₀ ξ, ξ⟫_ℝ)
          atTop (𝓝 ⟪fderiv ℝ (∇ u) x₀ ξ, ξ⟫_ℝ) :=
        hcont.continuousAt.tendsto.comp hhess_tend
      refine ge_of_tendsto ht (Filter.Eventually.of_forall fun p ↦ ?_)
      rcases eq_or_ne ξ 0 with rfl | hξ
      · simp
      · exact (hv_pd (φ p) x₀ (hball_sub2 hx₀_ball) ξ hξ).le
    exact posDef_of_isSymmetric_nonneg_det_ne_zero hsym hpsd hdet_ne
  exact ⟨hu_c2, hhol, hpd_x₀, hpde_x₀⟩

end ExhaustionHelpers

section MainExhaustion

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Core exhaustion theorem under the normalization `0 ∈ Ω`. -/
private lemma exists_isChengYauPotential_of_zero_mem (hn : 1 ≤ n)
    (hSmooth : ∀ D : SmoothStrictlyConvexDomain n,
      ∃ u : E → ℝ, IsChengYauPotential D.domain u)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (h0 : (0 : E) ∈ Ω)
    (hΩ_conv : Convex ℝ Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ u : E → ℝ, IsChengYauPotential Ω u := by
  obtain ⟨D, hD_sub, hD_cl_next, -, hD_union⟩ :=
    exists_smoothStrictlyConvexDomain_exhaustion hΩ_open h0 hΩ_conv hΩ_bdd
  have hD_mono : ∀ k m : ℕ, k ≤ m → (D k).domain ⊆ (D m).domain := fun k m hkm ↦ by
    induction hkm with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (subset_closure.trans (hD_cl_next _))
  have hD_cl_sub : ∀ k : ℕ, closure (D k).domain ⊆ Ω := fun k ↦
    (hD_cl_next k).trans (hD_sub (k + 1))
  choose u_seq hu_seq using fun k ↦ hSmooth (D k)
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball (0 : E)
  let R_out : ℝ := max R₀ 1
  have hR_out : 0 < R_out := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hΩ_ball : Ω ⊆ ball (0 : E) R_out := hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  let M_glob : ℝ := R_out ^ ((n : ℝ) / ((n : ℝ) + 1))
  have hM_glob_pos : 0 < M_glob := Real.rpow_pos_of_pos hR_out _
  have hu_le_zero : ∀ (k : ℕ), ∀ x ∈ closure (D k).domain, u_seq k x ≤ 0 := fun k _ hx ↦
    (hu_seq k).nonpos_on_closure (D k).isOpen_domain hx
  -- Monotonicity: `u_seq m ≤ u_seq k` on `closure (D k).domain` for `k ≤ m`.
  have hu_anti :
      ∀ k m : ℕ, k ≤ m → ∀ x ∈ closure (D k).domain, u_seq m x ≤ u_seq k x := by
    intro k m hkm
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact fun _ _ ↦ le_rfl
    · have hcl_sub_m : closure (D k).domain ⊆ closure (D m).domain :=
        (hD_cl_next k).trans ((hD_mono (k + 1) m hlt).trans subset_closure)
      exact le_of_chengYau_ge_of_le_frontier (D k).isOpen_domain (D k).bounded
        ((hu_seq m).continuousOn.mono hcl_sub_m) (hu_seq k).continuousOn
        (((hu_seq m).contDiffOn.of_le (by simp)).mono (hD_mono k m hkm))
        ((hu_seq k).contDiffOn.of_le (by simp))
        (fun x hx ↦ (hu_seq m).neg_on x (hD_mono k m hkm hx))
        (hu_seq k).neg_on
        (fun x hx v hv ↦ (hu_seq m).posDef_hessian x (hD_mono k m hkm hx) v hv)
        (fun z hz ↦ by
          rw [(hu_seq k).zero_on_frontier z hz]
          exact hu_le_zero m z (hcl_sub_m hz.1))
        (fun x hx ↦ by
          rw [(hu_seq k).pde x hx, (hu_seq m).pde x (hD_mono k m hkm hx)])
  -- Universal lower bound from `ballBarrier 0 R_out`.
  have hu_ge_ball :
      ∀ (k : ℕ), ∀ x ∈ closure (D k).domain, ballBarrier 0 R_out x ≤ u_seq k x := by
    intro k
    have hcl_ball : closure (D k).domain ⊆ ball (0 : E) R_out :=
      (hD_cl_sub k).trans hΩ_ball
    exact le_of_chengYau_ge_of_le_frontier (D k).isOpen_domain (D k).bounded
      ((continuousOn_ballBarrier 0 R_out).mono (hcl_ball.trans ball_subset_closedBall))
      (hu_seq k).continuousOn
      (((contDiffOn_ballBarrier 0 hR_out).of_le (by simp)).mono
        (subset_closure.trans hcl_ball))
      ((hu_seq k).contDiffOn.of_le (by simp))
      (fun x hx ↦ ballBarrier_neg hR_out (hcl_ball (subset_closure hx)))
      (hu_seq k).neg_on
      (fun x hx v hv ↦ inner_fderiv_gradient_ballBarrier_pos hR_out
        (hcl_ball (subset_closure hx)) hv)
      (fun z hz ↦ by
        rw [(hu_seq k).zero_on_frontier z hz]
        exact (ballBarrier_neg hR_out (hcl_ball hz.1)).le)
      (fun x hx ↦ by
        rw [(hu_seq k).pde x hx, chengYauPDE_ballBarrier hR_out (hcl_ball (subset_closure hx))])
  have hu_ge_Mglob : ∀ (k : ℕ), ∀ x ∈ closure (D k).domain, -M_glob ≤ u_seq k x := by
    intro k x hx
    have hbb := hu_ge_ball k x hx
    have hsqrt_le : Real.sqrt (R_out ^ 2 - ‖x - 0‖ ^ 2) ≤ R_out := by
      calc Real.sqrt (R_out ^ 2 - ‖x - 0‖ ^ 2)
          ≤ Real.sqrt (R_out ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖x - 0‖])
        _ = R_out := Real.sqrt_sq hR_out.le
    have hbb_ge : -M_glob ≤ ballBarrier 0 R_out x := by
      rw [ballBarrier_apply]
      have hrp_pos : 0 < R_out ^ (-(1 : ℝ) / ((n : ℝ) + 1)) := Real.rpow_pos_of_pos hR_out _
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le hrp_pos.le
      have hprod : R_out ^ (-(1 : ℝ) / ((n : ℝ) + 1)) * R_out = M_glob := by
        have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        calc R_out ^ (-(1 : ℝ) / ((n : ℝ) + 1)) * R_out
            = R_out ^ (-(1 : ℝ) / ((n : ℝ) + 1)) * R_out ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = R_out ^ (-(1 : ℝ) / ((n : ℝ) + 1) + 1) := (Real.rpow_add hR_out _ _).symm
          _ = M_glob := by
              dsimp only [M_glob]
              congr 1; field_simp [hnp.ne']; ring
      rw [← neg_div]
      linarith
    exact hbb_ge.trans hbb
  -- Supporting-simplex barriers at every `z ∈ frontier Ω`.
  have hSimplex : ∀ z : frontier Ω, ∃ b : E → ℝ,
      Continuous b ∧ (∀ x ∈ closure Ω, b x ≤ 0) ∧ b z.1 = 0 ∧
      ∀ k : ℕ, ∀ x ∈ closure (D k).domain, b x ≤ u_seq k x := by
    intro z
    obtain ⟨b, hb_cont, hb_cd, hb_neg, hb_cl, hb_zero, hb_pd, hb_pde⟩ :=
      exists_supportingSimplex_barrier hn hΩ_open hΩ_bdd hΩ_conv z.2
    refine ⟨b, hb_cont, hb_cl, hb_zero, fun k ↦ ?_⟩
    exact le_of_chengYau_ge_of_le_frontier (D k).isOpen_domain (D k).bounded
      hb_cont.continuousOn (hu_seq k).continuousOn
      ((hb_cd.of_le (by simp)).mono (hD_sub k))
      ((hu_seq k).contDiffOn.of_le (by simp))
      (fun x hx ↦ hb_neg x (hD_sub k hx))
      (hu_seq k).neg_on
      (fun x hx v hv ↦ hb_pd x (hD_sub k hx) v hv)
      (fun w hw ↦ by
        rw [(hu_seq k).zero_on_frontier w hw]
        exact hb_cl w (subset_closure (hD_cl_sub k hw.1)))
      (fun x hx ↦ by
        rw [(hu_seq k).pde x hx, hb_pde x (hD_sub k hx)])
  choose b_fr hb_cont hb_cl hb_zero hb_le using hSimplex
  -- Pointwise decreasing limit `u` on `Ω`, extended by `0` outside `Ω`.
  classical
  let u : E → ℝ := fun x ↦
    if x ∈ Ω then sInf {y : ℝ | ∃ k : ℕ, x ∈ (D k).domain ∧ y = u_seq k x} else 0
  have hS_ne :
      ∀ x ∈ Ω, ({y : ℝ | ∃ k : ℕ, x ∈ (D k).domain ∧ y = u_seq k x}).Nonempty := fun x hx ↦ by
    rw [← hD_union, mem_iUnion] at hx
    obtain ⟨k, hxk⟩ := hx
    exact ⟨u_seq k x, k, hxk, rfl⟩
  have hS_bdd :
      ∀ x ∈ Ω, BddBelow {y : ℝ | ∃ k : ℕ, x ∈ (D k).domain ∧ y = u_seq k x} := fun x _ ↦
    ⟨-M_glob, by rintro _ ⟨k, hxk, rfl⟩; exact hu_ge_Mglob k x (subset_closure hxk)⟩
  have hu_le_seq : ∀ (k : ℕ), ∀ x ∈ (D k).domain, u x ≤ u_seq k x := fun k x hx ↦ by
    have hxΩ : x ∈ Ω := hD_sub k hx
    simp only [u, hxΩ, ↓reduceIte]
    exact csInf_le (hS_bdd x hxΩ) ⟨k, hx, rfl⟩
  have hu_tend : ∀ x ∈ Ω, Tendsto (fun k ↦ u_seq k x) atTop (𝓝 (u x)) := by
    intro x hxΩ
    have hxU : x ∈ ⋃ k, (D k).domain := hD_union.symm ▸ hxΩ
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hxU
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hux : u x = sInf {y : ℝ | ∃ k : ℕ, x ∈ (D k).domain ∧ y = u_seq k x} := by
      simp [u, hxΩ]
    have hlt_inf :
        sInf {y : ℝ | ∃ k : ℕ, x ∈ (D k).domain ∧ y = u_seq k x} < u x + ε := by
      linarith
    obtain ⟨_, ⟨k₁, hk₁, rfl⟩, hk₁_lt⟩ := exists_lt_of_csInf_lt (hS_ne x hxΩ) hlt_inf
    refine ⟨max k₀ k₁, fun k hk ↦ ?_⟩
    have hxk : x ∈ (D k).domain := hD_mono k₀ k (le_trans (le_max_left _ _) hk) hk₀
    have hle1 : u x ≤ u_seq k x := hu_le_seq k x hxk
    have hle2 : u_seq k x ≤ u_seq k₁ x :=
      hu_anti k₁ k (le_trans (le_max_right _ _) hk) x (subset_closure hk₁)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith
  have hu_neg : ∀ x ∈ Ω, u x < 0 := fun x hxΩ ↦ by
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hD_union.symm ▸ hxΩ)
    exact (hu_le_seq k x hxk).trans_lt ((hu_seq k).neg_on x hxk)
  have hu_zero_fr : ∀ z ∈ frontier Ω, u z = 0 := fun z hz ↦ by
    have hz_not : z ∉ Ω := by rw [frontier, hΩ_open.interior_eq] at hz; exact hz.2
    simp [u, hz_not]
  have hu_le_zero_cl : ∀ x ∈ closure Ω, u x ≤ 0 := fun x _ ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact (hu_neg x hxΩ).le
    · simp [u, hxΩ]
  have hu_ge_bfr : ∀ (z : frontier Ω), ∀ x ∈ closure Ω, b_fr z x ≤ u x := fun z x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · simp only [u, hxΩ, ↓reduceIte]
      refine le_csInf (hS_ne x hxΩ) ?_
      rintro _ ⟨k, hxk, rfl⟩
      exact hb_le z k x (subset_closure hxk)
    · simp only [u, hxΩ, ↓reduceIte]
      exact hb_cl z x hx
  have hu_cont_fr : ∀ z ∈ frontier Ω, ContinuousWithinAt u (closure Ω) z := fun z hz ↦ by
    have hzb : Tendsto (b_fr ⟨z, hz⟩) (𝓝[closure Ω] z) (𝓝 0) := by
      have hc : Tendsto (b_fr ⟨z, hz⟩) (𝓝[closure Ω] z) (𝓝 (b_fr ⟨z, hz⟩ z)) :=
        (hb_cont ⟨z, hz⟩).continuousWithinAt
      have hbz : b_fr ⟨z, hz⟩ z = 0 := hb_zero ⟨z, hz⟩
      rwa [hbz] at hc
    have h0' : Tendsto (fun _ : E ↦ (0 : ℝ)) (𝓝[closure Ω] z) (𝓝 0) := tendsto_const_nhds
    have hsq := tendsto_of_tendsto_of_tendsto_of_le_of_le' hzb h0'
      (eventually_nhdsWithin_of_forall fun x hx ↦ hu_ge_bfr ⟨z, hz⟩ x hx)
      (eventually_nhdsWithin_of_forall fun x hx ↦ hu_le_zero_cl x hx)
    simpa only [ContinuousWithinAt, hu_zero_fr z hz] using hsq
  -- Local interior `C^{2,1/2}` regularity, positive definiteness, and PDE at every `x₀ ∈ Ω`.
  have hlocal : ∀ x₀ ∈ Ω, ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ContDiffOn ℝ 2 u (ball x₀ r) ∧
      (∃ K : ℝ≥0,
        HolderOnWith K (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 2 u) (closedBall x₀ (r / 2))) ∧
      (∀ ξ : E, ξ ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x₀ ξ, ξ⟫_ℝ) ∧
      (-u x₀) ^ (n + 2) * (fderiv ℝ (∇ u) x₀).det = 1 := by
    intro x₀ hx₀
    obtain ⟨ε₀, hε₀, hε₀_sub⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
    let r : ℝ := ε₀ / 4
    have hr : 0 < r := by positivity
    have h2r_sub : closedBall x₀ (2 * r) ⊆ Ω :=
      (closedBall_subset_ball (by dsimp only [r]; linarith)).trans hε₀_sub
    obtain ⟨k₀, hk₀_sub⟩ := exists_subset_of_isCompact_iUnion_mono
      (fun k ↦ (D k).isOpen_domain) hD_mono (isCompact_closedBall x₀ (2 * r))
      (h2r_sub.trans hD_union.symm.subset)
    let c₀ : ℝ := r ^ ((n : ℝ) / ((n : ℝ) + 1)) / 4
    have hc₀ : 0 < c₀ := by positivity
    -- Inner-ball lower bound on `-u_seq k` across `closedBall x₀ r` for all `k ≥ k₀`.
    have hu_deep : ∀ k ≥ k₀, ∀ x ∈ closedBall x₀ r, u_seq k x ≤ -4 * c₀ := by
      intro k hk x hx
      have hbx_sub : ball x r ⊆ (D k).domain := fun y hy ↦ by
        refine hD_mono k₀ k hk (hk₀_sub ?_)
        rw [mem_closedBall] at hx ⊢
        rw [mem_ball] at hy
        linarith [dist_triangle y x x₀]
      have hcbx_sub : closedBall x r ⊆ closure (D k).domain := by
        rw [← closure_ball x hr.ne']
        exact closure_mono hbx_sub
      have hge := neg_ge_rpow_of_ball_subset_chengYauPDE hr
        ((hu_seq k).continuousOn.mono hcbx_sub)
        (((hu_seq k).contDiffOn.of_le (by simp)).mono hbx_sub)
        (fun y hy ↦ (hu_seq k).neg_on y (hbx_sub hy))
        (fun y hy v hv ↦ (hu_seq k).posDef_hessian y (hbx_sub hy) v hv)
        (fun z hz ↦ hu_le_zero k z (hcbx_sub (sphere_subset_closedBall hz)))
        (fun y hy ↦ (hu_seq k).pde y (hbx_sub hy))
      dsimp only [c₀]
      linarith
    -- Compact confinement of sublevel sets `{u_seq k < -c₀}` away from `frontier Ω`.
    let U : Set E := ⋃ z : frontier Ω, {x : E | -c₀ < b_fr z x}
    have hU_open : IsOpen U :=
      isOpen_iUnion fun z ↦ isOpen_lt continuous_const (hb_cont z)
    have hfr_sub_U : frontier Ω ⊆ U := fun z hz ↦
      mem_iUnion.mpr ⟨⟨z, hz⟩, by
        change -c₀ < b_fr ⟨z, hz⟩ z
        have hbz : b_fr ⟨z, hz⟩ z = 0 := hb_zero ⟨z, hz⟩
        linarith⟩
    let F : Set E := closure Ω \ U
    have hF_comp : IsCompact F := hΩ_bdd.isCompact_closure.diff hU_open
    have hF_sub_Ω : F ⊆ Ω := fun x ⟨hxcl, hxnU⟩ ↦ by
      by_contra hxnΩ
      have hxfr : x ∈ frontier Ω := ⟨hxcl, by rwa [hΩ_open.interior_eq]⟩
      exact hxnU (hfr_sub_U hxfr)
    have hsublevel_F :
        ∀ (k : ℕ), ∀ x ∈ (D k).domain, u_seq k x < -c₀ → x ∈ F := fun k x hx hlt ↦ by
      refine ⟨subset_closure (hD_sub k hx), fun hxU ↦ ?_⟩
      obtain ⟨z, hz⟩ := mem_iUnion.mp hxU
      have hle := hb_le z k x (subset_closure hx)
      have hgt : -c₀ < b_fr z x := hz
      linarith
    obtain ⟨k₁', hk₁'_sub⟩ := exists_subset_of_isCompact_iUnion_mono
      (fun k ↦ (D k).isOpen_domain) hD_mono hF_comp (hF_sub_Ω.trans hD_union.symm.subset)
    let k₁ : ℕ := max k₀ k₁'
    have hk₁_ge0 : k₀ ≤ k₁ := le_max_left _ _
    have hk₁_F : F ⊆ (D k₁).domain := hk₁'_sub.trans (hD_mono k₁' k₁ (le_max_right _ _))
    obtain ⟨δ₀, hδ₀, hthick⟩ :=
      hF_comp.exists_thickening_subset_open (D k₁).isOpen_domain hk₁_F
    -- Uniform `C⁰` and `C¹` bounds on `{u_seq k < -c₀}` for all `k ≥ k₁`.
    let M₁ : ℝ := M_glob / δ₀
    have hM₁ : 0 ≤ M₁ := div_nonneg hM_glob_pos.le hδ₀.le
    have hbd₀ :
        ∀ k ≥ k₁, ∀ x ∈ (D k).domain, u_seq k x < -c₀ → -u_seq k x - c₀ ≤ M_glob :=
      fun k _ x hx _ ↦ by linarith [hu_ge_Mglob k x (subset_closure hx)]
    have hbd₁ :
        ∀ k ≥ k₁, ∀ x ∈ (D k).domain, u_seq k x < -c₀ → ‖∇ (u_seq k) x‖ ≤ M₁ := by
      intro k hk x hx hlt
      have hxF : x ∈ F := hsublevel_F k x hx hlt
      have hball_sub : ball x δ₀ ⊆ (D k).domain := fun y hy ↦ by
        refine hD_mono k₁ k hk (hthick ?_)
        exact Metric.mem_thickening_iff.mpr ⟨x, hxF, by simpa [Metric.mem_ball] using hy⟩
      exact norm_gradient_le_of_convex_ball (D k).isOpen_domain hδ₀ hM_glob_pos.le hball_sub
        ((hu_seq k).contDiffOn.of_le (by simp))
        (fun y hy v ↦ by
          rcases eq_or_ne v 0 with rfl | hv
          · simp
          · exact ((hu_seq k).posDef_hessian y (hball_sub hy) v hv).le)
        (fun y hy ↦ hu_ge_Mglob k y (subset_closure (hball_sub hy)))
        (fun y hy ↦ ((hu_seq k).neg_on y (hball_sub hy)).le)
    -- Uniform `C²` and `C³` bounds on `closedBall x₀ r` for all `k ≥ k₁`.
    let Lam : ℝ := (pogorelovConst n M_glob M₁ 0 0 + 1) / c₀ ^ 2
    have hPog_nn : 0 ≤ pogorelovConst n M_glob M₁ 0 0 :=
      pogorelovConst_nonneg n hM_glob_pos.le hM₁ le_rfl le_rfl
    have hLam_pos : 0 < Lam := by dsimp only [Lam]; positivity
    let lam : ℝ := (1 / (M_glob + c₀) ^ (n + 2)) / Lam ^ (n - 1)
    let C3 : ℝ := chengYauCalabiConst n (2 * c₀) lam Lam M_glob M₁
    let M₃ : ℝ := (Lam * Real.sqrt Lam * Real.sqrt C3) / (2 * c₀)
    have hM₃_nn : 0 ≤ M₃ := by dsimp only [M₃]; positivity
    have hcb_in_D : ∀ p : ℕ, ball x₀ (2 * r) ⊆ (D (k₁ + p)).domain := fun p ↦
      ball_subset_closedBall.trans
        (hk₀_sub.trans (hD_mono k₀ (k₁ + p) (hk₁_ge0.trans (Nat.le_add_right k₁ p))))
    have hbd_f1 :
        ∀ p : ℕ, ∀ x ∈ closedBall x₀ r, ‖fderiv ℝ (u_seq (k₁ + p)) x‖ ≤ M₁ := by
      intro p x hx
      rw [norm_fderiv_eq_norm_gradient]
      have hxD : x ∈ (D (k₁ + p)).domain :=
        hcb_in_D p (closedBall_subset_ball (by linarith) hx)
      have hdeep := hu_deep (k₁ + p) (hk₁_ge0.trans (Nat.le_add_right k₁ p)) x hx
      exact hbd₁ (k₁ + p) (Nat.le_add_right k₁ p) x hxD (by linarith)
    have hbd_f2 : ∀ p : ℕ, ∀ x ∈ closedBall x₀ r,
        ‖fderiv ℝ (fderiv ℝ (u_seq (k₁ + p))) x‖ ≤ Lam := by
      intro p x hx
      have hxD : x ∈ (D (k₁ + p)).domain :=
        hcb_in_D p (closedBall_subset_ball (by linarith) hx)
      have hdeep := hu_deep (k₁ + p) (hk₁_ge0.trans (Nat.le_add_right k₁ p)) x hx
      have hcd2 : ContDiffAt ℝ 2 (u_seq (k₁ + p)) x :=
        ((hu_seq (k₁ + p)).contDiffOn.contDiffAt
          ((D (k₁ + p)).isOpen_domain.mem_nhds hxD)).of_le (by simp)
      rw [norm_fderiv_fderiv_eq_norm_fderiv_gradient hcd2]
      have hPog := pogorelov_hessian_bound_of_isChengYauPotential hn
        (D (k₁ + p)).isOpen_domain (D (k₁ + p)).bounded (hu_seq (k₁ + p)) hc₀
        hM_glob_pos.le hM₁ (hbd₀ (k₁ + p) (Nat.le_add_right k₁ p))
        (hbd₁ (k₁ + p) (Nat.le_add_right k₁ p))
      refine norm_le_of_isSymmetric_of_inner_le
        ((hu_seq (k₁ + p)).isSymmetric_hessian (D (k₁ + p)).isOpen_domain hxD)
        hLam_pos.le fun v ↦ ?_
      have hpd_nn : 0 ≤ ⟪fderiv ℝ (∇ (u_seq (k₁ + p))) x v, v⟫_ℝ := by
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        · exact ((hu_seq (k₁ + p)).posDef_hessian x hxD v hv).le
      rw [abs_of_nonneg hpd_nn]
      have h1 := hPog x hxD (by linarith) v
      have hc0_sq : c₀ ^ 2 ≤ (-u_seq (k₁ + p) x - c₀) ^ 2 := by nlinarith
      have h2 : c₀ ^ 2 * ⟪fderiv ℝ (∇ (u_seq (k₁ + p))) x v, v⟫_ℝ ≤
          (pogorelovConst n M_glob M₁ 0 0 + 1) * ‖v‖ ^ 2 := by
        have h' := (mul_le_mul_of_nonneg_right hc0_sq hpd_nn).trans h1
        nlinarith [sq_nonneg ‖v‖]
      have hdiv := (le_div_iff₀' (sq_pos_of_pos hc₀)).mpr h2
      simpa only [Lam, mul_div_right_comm] using hdiv
    have hbd_f3 : ∀ p : ℕ, ∀ x ∈ closedBall x₀ r,
        ‖iteratedFDeriv ℝ 3 (u_seq (k₁ + p)) x‖ ≤ M₃ := by
      intro p x hx
      have hxD : x ∈ (D (k₁ + p)).domain :=
        hcb_in_D p (closedBall_subset_ball (by linarith) hx)
      have hdeep := hu_deep (k₁ + p) (hk₁_ge0.trans (Nat.le_add_right k₁ p)) x hx
      have hC3 := (chengYau_interior_C3_of_C1_bounds hn (D (k₁ + p)).isOpen_domain
        (D (k₁ + p)).bounded (hu_seq (k₁ + p)) hc₀ hM_glob_pos.le hM₁
        (hbd₀ (k₁ + p) (Nat.le_add_right k₁ p)) (hbd₁ (k₁ + p) (Nat.le_add_right k₁ p))
        x hxD (by linarith)).2
      have h2c_le : 2 * c₀ ≤ -u_seq (k₁ + p) x - 2 * c₀ := by linarith
      have hmul : (2 * c₀) * ‖iteratedFDeriv ℝ 3 (u_seq (k₁ + p)) x‖ ≤
          Lam * Real.sqrt Lam * Real.sqrt C3 :=
        (mul_le_mul_of_nonneg_right h2c_le (norm_nonneg _)).trans hC3
      exact (le_div_iff₀' (by positivity : 0 < 2 * c₀)).mpr hmul
    obtain ⟨hu_c2, hhol, hpd_x₀, hpde_x₀⟩ := local_regularity_of_uniform_C3
      (v := fun p ↦ u_seq (k₁ + p)) hr hLam_pos.le hM₃_nn
      (fun p ↦ (hu_seq (k₁ + p)).contDiffOn.mono (hcb_in_D p))
      (fun p x hx ξ hξ ↦ (hu_seq (k₁ + p)).posDef_hessian x (hcb_in_D p hx) ξ hξ)
      (fun p x hx ↦ (hu_seq (k₁ + p)).pde x (hcb_in_D p hx))
      (fun x hx ↦ (hu_tend x (h2r_sub (closedBall_subset_closedBall (by linarith)
        (ball_subset_closedBall hx)))).comp
        ((tendsto_add_atTop_nat k₁).congr fun p ↦ Nat.add_comm p k₁))
      hbd_f1 hbd_f2 hbd_f3
    exact ⟨r, hr, (closedBall_subset_closedBall (by linarith)).trans h2r_sub,
      hu_c2, hhol, hpd_x₀, hpde_x₀⟩
  -- Assemble global `C^{2,1/2}_loc`, positive definiteness, PDE, and bootstrap to `C^∞(Ω)`.
  have hu_c2 : ContDiffOn ℝ 2 u Ω := fun x hx ↦ by
    obtain ⟨r, hr, -, hc2, -⟩ := hlocal x hx
    exact (hc2.contDiffAt (ball_mem_nhds x hr)).contDiffWithinAt
  have hu_hol : ∀ x ∈ Ω, ∃ ρ > 0, closedBall x ρ ⊆ Ω ∧
      ∃ K : ℝ≥0,
        HolderOnWith K (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 2 u) (closedBall x ρ) := by
    intro x hx
    obtain ⟨r, hr, hsub, -, ⟨K, hK⟩, -⟩ := hlocal x hx
    exact ⟨r / 2, half_pos hr, (closedBall_subset_closedBall (by linarith)).trans hsub, K, hK⟩
  have hu_pd :
      ∀ x ∈ Ω, ∀ ξ : E, ξ ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x ξ, ξ⟫_ℝ := fun x hx ↦ by
    obtain ⟨-, -, -, -, -, hpd, -⟩ := hlocal x hx
    exact hpd
  have hu_pde : ∀ x ∈ Ω, (-u x) ^ (n + 2) * (fderiv ℝ (∇ u) x).det = 1 := fun x hx ↦ by
    obtain ⟨-, -, -, -, -, -, hpde⟩ := hlocal x hx
    exact hpde
  have hu_smooth : ContDiffOn ℝ ∞ u Ω :=
    contDiffOn_of_chengYau_holder_hessian hn (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
      hΩ_open hu_c2 hu_hol hu_neg hu_pd contDiffOn_const hu_pde
  have hu_cont_cl : ContinuousOn u (closure Ω) := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact (hu_smooth.continuousOn.continuousAt (hΩ_open.mem_nhds hxΩ)).continuousWithinAt
    · exact hu_cont_fr x ⟨hx, by rwa [hΩ_open.interior_eq]⟩
  exact ⟨u,
    { continuousOn := hu_cont_cl
      contDiffOn := hu_smooth
      neg_on := hu_neg
      zero_on_frontier := hu_zero_fr
      posDef_hessian := hu_pd
      pde := hu_pde }⟩

/-- **Smooth-exhaustion reduction for classical Cheng–Yau potentials.**
Let `n ≥ 1`, and assume every smooth strictly convex bounded domain
`D : SmoothStrictlyConvexDomain n` admits a classical Cheng–Yau potential
`IsChengYauPotential D.domain u`. Then every bounded nonempty open convex domain
`Ω ⊆ EuclideanSpace ℝ (Fin n)` admits a classical Cheng–Yau potential
`IsChengYauPotential Ω u`. -/
theorem exists_isChengYauPotential_of_smooth_exhaustion
    {n : ℕ} (hn : 1 ≤ n)
    (hSmooth : ∀ D : SmoothStrictlyConvexDomain n,
      ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsChengYauPotential D.domain u)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩ_conv : Convex ℝ Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsChengYauPotential Ω u := by
  obtain ⟨a, ha⟩ := hΩ_ne
  let Ω' : Set (EuclideanSpace ℝ (Fin n)) := (fun x ↦ x + a) ⁻¹' Ω
  have hΩ'_open : IsOpen Ω' := hΩ_open.preimage (continuous_id.add continuous_const)
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω' := by simpa [Ω'] using ha
  have hΩ'_conv : Convex ℝ Ω' := by
    intro x hx y hy s t hs ht hst
    change (s • x + t • y) + a ∈ Ω
    have hcomb : (s • x + t • y) + a = s • (x + a) + t • (y + a) := by
      calc (s • x + t • y) + a
          = s • x + t • y + (s + t) • a := by rw [hst, one_smul]
        _ = s • (x + a) + t • (y + a) := by rw [add_smul, smul_add, smul_add]; abel
    rw [hcomb]
    exact hΩ_conv hx hy hs ht hst
  have hΩ'_bdd : Bornology.IsBounded Ω' := by
    obtain ⟨R, hR⟩ := hΩ_bdd.subset_ball a
    rw [Metric.isBounded_iff_subset_ball 0]
    refine ⟨R, fun x hx ↦ ?_⟩
    have h1 : dist (x + a) a < R := hR hx
    simpa [Metric.mem_ball, dist_eq_norm] using h1
  obtain ⟨u', hu'⟩ :=
    exists_isChengYauPotential_of_zero_mem hn hSmooth hΩ'_open h0 hΩ'_conv hΩ'_bdd
  exact ⟨fun x ↦ u' (x - a), isChengYauPotential_comp_sub_right hΩ_open a hu'⟩

end MainExhaustion

end TauCeti
