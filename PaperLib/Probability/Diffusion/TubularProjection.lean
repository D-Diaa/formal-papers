/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import PaperLib.Probability.MarkovProcess.PathLawFamily
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Tubular Metric Projection and Saisho Dyadic Step-Projection on $C^{2,\alpha}$ Domains
Uniform tubular metric projection, radial increment clamping, Saisho's oscillation estimate, and
Arzelà–Ascoli precompactness on domains satisfying `HasCkHolderDefiningBoundary 2 α r₀ M Ω`.

## Main definitions
* `PaperLib.ProbabilityTheory.tubularProjection`, `PaperLib.ProbabilityTheory.clampIncrement`.
* `PaperLib.ProbabilityTheory.skorokhodStepState`, `PaperLib.ProbabilityTheory.skorokhodStepPush`,
  `PaperLib.ProbabilityTheory.skorokhodStepLocalTime`,
  `PaperLib.ProbabilityTheory.skorokhodDyadicInterp`.

## Main results
* `PaperLib.ProbabilityTheory.inner_inwardUnitNormal_ge_neg_mul_norm_sq`,
  `PaperLib.ProbabilityTheory.lipschitzOnWith_inwardUnitNormal`,
  `PaperLib.ProbabilityTheory.tubularProjection_normal_eq`,
  `PaperLib.ProbabilityTheory.norm_tubularProjection_sub_le`.
* `PaperLib.ProbabilityTheory.skorokhodStep_oscillation_le`,
  `PaperLib.ProbabilityTheory.skorokhodDyadicInterp_oscillation_le`,
  `PaperLib.ProbabilityTheory.exists_subseq_tendsto_skorokhodDyadicInterp`.

## References
* [P.-L. Lions and A.-S. Sznitman, *Stochastic differential equations with reflecting boundary
  conditions*][lionssznitman1984] (1984), Comm. Pure Appl. Math. 37 (4), 511–537.
* [Y. Saisho, *Stochastic differential equations for multi-dimensional domain with reflecting
  boundary*][saisho1987] (1987), Probab. Theory Related Fields 74 (3), 455–477.

## Tags
tubular projection, exterior sphere condition, inward unit normal, Saisho oscillation estimate
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set
open _root_.ProbabilityTheory TauCeti.PDE
open scoped BoundedContinuousFunction ContDiff ENNReal Gradient InnerProductSpace NNReal Topology
namespace PaperLib.ProbabilityTheory

/-! ### 1. Boundary Geometry and Tubular Metric Projection -/
section TubularProjection
variable {d : ℕ}
private lemma norm_gradient_sub_le_of_ball {q : EuclideanSpace ℝ (Fin d)} {r₀ M : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hbd : ∀ m : ℕ, m ≤ 2 → ∀ w ∈ ball q r₀, ‖iteratedFDeriv ℝ m φ w‖ ≤ M)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ ball q r₀) (hv : v ∈ ball q r₀) : ‖gradient φ u -
    gradient φ v‖ ≤ M * ‖u - v‖ := by
  have hnorm_fd : ∀ w ∈ ball q r₀, ‖fderiv ℝ (iteratedFDeriv ℝ 1 φ) w‖ ≤ M := fun w hw ↦ by
    have heq : ‖iteratedFDeriv ℝ 2 φ w‖ = ‖fderiv ℝ (iteratedFDeriv ℝ 1 φ) w‖ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        LinearIsometryEquiv.norm_map]
    exact heq ▸ hbd 2 le_rfl w hw
  have hit_le : ‖iteratedFDeriv ℝ 1 φ u - iteratedFDeriv ℝ 1 φ v‖ ≤ M * ‖u - v‖ :=
    (convex_ball q r₀).norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ ↦ hφ.contDiffAt.differentiableAt_iteratedFDeriv (by norm_num)) hnorm_fd hv hu
  have hfd_le : ‖fderiv ℝ φ u - fderiv ℝ φ v‖ ≤
      ‖iteratedFDeriv ℝ 1 φ u - iteratedFDeriv ℝ 1 φ v‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h ↦ by
      rw [show (fderiv ℝ φ u - fderiv ℝ φ v) h =
        (iteratedFDeriv ℝ 1 φ u - iteratedFDeriv ℝ 1 φ v) (fun _ ↦ h) by
          simp [iteratedFDeriv_one_apply]]
      exact ((iteratedFDeriv ℝ 1 φ u - iteratedFDeriv ℝ 1 φ v).le_opNorm
        (fun _ ↦ h)).trans (by simp)
  have hgr_eq : ‖gradient φ u - gradient φ v‖ = ‖fderiv ℝ φ u - fderiv ℝ φ v‖ := by
    change ‖(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ φ u) -
      (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ φ v)‖ = _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact hgr_eq ▸ hfd_le.trans hit_le
private lemma defining_nonneg_of_mem_closure {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {q x : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) (hΩ_eq : Ω ∩ ball q r₀ = {w ∈ ball q r₀ | 0 < φ w}) (hx_cl : x ∈ closure Ω)
    (hx_ball : x ∈ ball q r₀) : 0 ≤ φ x := by
  by_contra hlt; push Not at hlt
  obtain ⟨w, ⟨hw_ball, hw_neg⟩, hw_Ω⟩ := mem_closure_iff.mp hx_cl _
    (isOpen_ball.inter (isOpen_lt hφ continuous_const)) ⟨hx_ball, hlt⟩
  have hw_mem : w ∈ Ω ∩ ball q r₀ := ⟨hw_Ω, hw_ball⟩
  rw [hΩ_eq] at hw_mem; exact lt_asymm hw_neg hw_mem.2
/-- Uniform exterior sphere inequality on `frontier Ω` for `x ∈ closure Ω`. -/
theorem inner_inwardUnitNormal_ge_neg_mul_norm_sq {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {q x : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ frontier Ω) (hx : x ∈ closure Ω) : - (M / 2 + 2 / r₀ + 1) * ‖x - q‖ ^ 2 ≤ ⟪x - q,
    inwardUnitNormal Ω q⟫_ℝ := by
  have hr₀ : 0 < r₀ := hΩ.radius_pos; have hM : 0 < M := hΩ.bound_pos
  rcases le_or_gt (r₀ / 2) ‖x - q‖ with hfar | hnear
  · have habs := abs_real_inner_le_norm (x - q) (inwardUnitNormal Ω q)
    rw [hΩ.norm_inwardUnitNormal hq, mul_one] at habs
    have h2 : 1 ≤ (2 / r₀) * ‖x - q‖ :=
      (show (1 : ℝ) = (2 / r₀) * (r₀ / 2) by field_simp [hr₀.ne']).trans_le
        (mul_le_mul_of_nonneg_left hfar (by positivity))
    have h1le : 1 ≤ (M / 2 + 2 / r₀ + 1) * ‖x - q‖ := by nlinarith [norm_nonneg (x - q)]
    have hle := (one_mul ‖x - q‖).symm.trans_le (mul_le_mul_of_nonneg_right h1le (norm_nonneg _))
    nlinarith [neg_le_of_abs_le habs]
  · obtain ⟨_, _, _, _, _, _, hdef⟩ := hasCkHolderDefiningBoundary_iff.mp hΩ
    obtain ⟨φ, hφ, hφq, hgrad1, hbd, _, hΩ_eq, hfr_eq⟩ := hdef q hq
    have hφx_nn : 0 ≤ φ x := defining_nonneg_of_mem_closure hφ.continuous hΩ_eq hx
      (by rw [mem_ball, dist_eq_norm]; linarith)
    let v : EuclideanSpace ℝ (Fin d) := x - q
    let Ψ : ℝ → ℝ := fun s ↦ φ (q + s • v) - s * ⟪gradient φ q, v⟫_ℝ - (M / 2) * ‖v‖ ^ 2 * s ^ 2
    have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    have hΨ_deriv : ∀ s ∈ Icc (0 : ℝ) 1, ∃ dΨ : ℝ, HasDerivAt Ψ dΨ s ∧ dΨ ≤ 0 := fun s hs ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ q + r • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add q
      have h1 : HasDerivAt (fun r : ℝ ↦ φ (q + r • v)) ⟪gradient φ (q + s • v), v⟫_ℝ s :=
        (((hφ_c1.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s hlin).congr_deriv
          (by rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]; rfl)
      have h2 : HasDerivAt (fun r : ℝ ↦ r * ⟪gradient φ q, v⟫_ℝ) ⟪gradient φ q, v⟫_ℝ s := by
        simpa using (hasDerivAt_id s).mul_const ⟪gradient φ q, v⟫_ℝ
      have h3 : HasDerivAt (fun r : ℝ ↦ (M / 2) * ‖v‖ ^ 2 * r ^ 2) (M * ‖v‖ ^ 2 * s) s :=
        ((by simpa using hasDerivAt_pow 2 s : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s).const_mul
          ((M / 2) * ‖v‖ ^ 2)).congr_deriv (by ring)
      refine ⟨_, (h1.sub h2).sub h3, ?_⟩
      have hs_ball : q + s • v ∈ ball q r₀ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hs.1]; nlinarith [hs.2, norm_nonneg v]
      have hgr := norm_gradient_sub_le_of_ball hφ hbd hs_ball (mem_ball_self hr₀)
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at hgr
      have hinner_le : ⟪gradient φ (q + s • v), v⟫_ℝ - ⟪gradient φ q, v⟫_ℝ ≤
          M * (s * ‖v‖) * ‖v‖ := by
        rw [← inner_sub_left]
        exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgr (norm_nonneg v))
      linarith
    have hΨ10 : Ψ 1 ≤ Ψ 0 := (antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s hs ↦ (hΨ_deriv s hs).choose_spec.1.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hΨ_deriv s (interior_subset hs)).choose_spec.1.differentiableAt
        |>.differentiableWithinAt)
      (fun s hs ↦ by obtain ⟨dΨ, hd, hle⟩ := hΨ_deriv s (interior_subset hs); rwa [hd.deriv]))
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hgrad_lb : -(M / 2) * ‖v‖ ^ 2 ≤ ⟪gradient φ q, v⟫_ℝ := by
      have h0 : Ψ 0 = 0 := by simp [Ψ, hφq]
      have h1 : Ψ 1 = φ x - ⟪gradient φ q, v⟫_ℝ - (M / 2) * ‖v‖ ^ 2 := by simp [Ψ, v]
      linarith
    have hgrad_pos : 0 < ‖gradient φ q‖ := lt_of_lt_of_le zero_lt_one hgrad1
    rw [inwardUnitNormal_eq_of_localDefining hr₀ hφ_c1.contDiffOn hφq
      (norm_pos_iff.mp hgrad_pos) hΩ_eq hfr_eq, real_inner_smul_right, real_inner_comm]
    have hstep1 := mul_le_mul_of_nonneg_left hgrad_lb (inv_nonneg.mpr hgrad_pos.le)
    have hmul := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hgrad1)
      (by positivity : 0 ≤ (M / 2) * ‖v‖ ^ 2)
    have hpos_r : 0 ≤ 2 / r₀ := by positivity
    nlinarith [sq_nonneg ‖v‖]
private lemma norm_inv_smul_sub_le {g₁ g₂ : EuclideanSpace ℝ (Fin d)} (hg₁ : g₁ ≠ 0)
    (hg₂ : (1 / 2 : ℝ) ≤ ‖g₂‖) : ‖‖g₂‖⁻¹ • g₂ - ‖g₁‖⁻¹ • g₁‖ ≤ 4 * ‖g₂ - g₁‖ := by
  have hg₁_pos : 0 < ‖g₁‖ := norm_pos_iff.mpr hg₁; have hg₂_pos : 0 < ‖g₂‖ := by linarith
  have hsplit : ‖g₂‖⁻¹ • g₂ - ‖g₁‖⁻¹ • g₁ =
      ‖g₂‖⁻¹ • (g₂ - g₁) + (‖g₂‖⁻¹ * (‖g₁‖ - ‖g₂‖)) • (‖g₁‖⁻¹ • g₁) := by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hg₁_pos.ne', hg₂_pos.ne']; ring
  have hu₁ : ‖‖g₁‖⁻¹ • g₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg₁_pos.le), inv_mul_cancel₀ hg₁_pos.ne']
  have hinv₂_le : ‖g₂‖⁻¹ ≤ 2 :=
    (inv_le_comm₀ hg₂_pos (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  have htri := hsplit ▸ norm_add_le (‖g₂‖⁻¹ • (g₂ - g₁)) ((‖g₂‖⁻¹ * (‖g₁‖ - ‖g₂‖)) • (‖g₁‖⁻¹ • g₁))
  rw [norm_smul, norm_smul, hu₁, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hg₂_pos.le),
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hg₂_pos.le), abs_sub_comm] at htri
  have habs := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le g₂ g₁) (inv_nonneg.mpr hg₂_pos.le)
  nlinarith [norm_nonneg (g₂ - g₁)]
/-- Global Lipschitz bound for `inwardUnitNormal Ω` on `frontier Ω`. -/
theorem norm_inwardUnitNormal_sub_le {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {q₁ q₂ : EuclideanSpace ℝ (Fin d)}
    (hq₁ : q₁ ∈ frontier Ω) (hq₂ : q₂ ∈ frontier Ω) : ‖inwardUnitNormal Ω q₁ - inwardUnitNormal Ω
    q₂‖ ≤ (8 * M + 4 / r₀) * ‖q₁ - q₂‖ := by
  have hr₀ : 0 < r₀ := hΩ.radius_pos; have hM : 0 < M := hΩ.bound_pos
  rcases lt_or_ge ‖q₁ - q₂‖ (min (r₀ / 2) (2 * M)⁻¹) with hnear | hfar
  · have hlt_r : dist q₂ q₁ < r₀ := by
      rw [dist_comm, dist_eq_norm]; linarith [hnear.trans_le (min_le_left _ _)]
    have hle_M : ‖q₂ - q₁‖ ≤ (2 * M)⁻¹ := by
      rw [norm_sub_rev]; exact hnear.le.trans (min_le_right _ _)
    obtain ⟨_, _, _, _, _, _, hdef⟩ := hasCkHolderDefiningBoundary_iff.mp hΩ
    obtain ⟨φ, hφ, hφq₁, hgrad1, hbd, _, hΩ_eq, hfr_eq⟩ := hdef q₁ hq₁
    have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    have hq₂_ball : q₂ ∈ ball q₁ r₀ := mem_ball.mpr hlt_r
    have hgr_diff := norm_gradient_sub_le_of_ball hφ hbd hq₂_ball (mem_ball_self hr₀)
    have hgr_half : ‖gradient φ q₂ - gradient φ q₁‖ ≤ 1 / 2 :=
      hgr_diff.trans ((mul_le_mul_of_nonneg_left hle_M hM.le).trans_eq (by field_simp [hM.ne']))
    have hg₂_lb : (1 / 2 : ℝ) ≤ ‖gradient φ q₂‖ := by
      have htri := norm_sub_norm_le (gradient φ q₁) (gradient φ q₂)
      rw [norm_sub_rev] at htri; linarith
    have hg₁_ne := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hgrad1)
    have hsub : ball q₂ (r₀ - dist q₂ q₁) ⊆ ball q₁ r₀ := ball_subset_ball' (by linarith)
    have hφq₂ : φ q₂ = 0 := by
      have hm : q₂ ∈ frontier Ω ∩ ball q₁ r₀ := ⟨hq₂, hq₂_ball⟩; rw [hfr_eq] at hm; exact hm.2
    have hΩ₂ : Ω ∩ ball q₂ (r₀ - dist q₂ q₁) = {w ∈ ball q₂ (r₀ - dist q₂ q₁) | 0 < φ w} := by
      ext w; simp only [mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨hwΩ, hwb⟩ ↦ ⟨hwb, ?_⟩, fun ⟨hwb, hφw⟩ ↦ ⟨?_, hwb⟩⟩
      · have hm : w ∈ Ω ∩ ball q₁ r₀ := ⟨hwΩ, hsub hwb⟩; rw [hΩ_eq] at hm; exact hm.2
      · have hm : w ∈ {x ∈ ball q₁ r₀ | 0 < φ x} := ⟨hsub hwb, hφw⟩; rw [← hΩ_eq] at hm; exact hm.1
    have hfr₂ : frontier Ω ∩ ball q₂ (r₀ - dist q₂ q₁) =
        {w ∈ ball q₂ (r₀ - dist q₂ q₁) | φ w = 0} := by
      ext w; simp only [mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨hwf, hwb⟩ ↦ ⟨hwb, ?_⟩, fun ⟨hwb, hφw⟩ ↦ ⟨?_, hwb⟩⟩
      · have hm : w ∈ frontier Ω ∩ ball q₁ r₀ := ⟨hwf, hsub hwb⟩; rw [hfr_eq] at hm; exact hm.2
      · have hm : w ∈ {x ∈ ball q₁ r₀ | φ x = 0} := ⟨hsub hwb, hφw⟩; rw [← hfr_eq] at hm; exact hm.1
    rw [norm_sub_rev,
      inwardUnitNormal_eq_of_localDefining (sub_pos.mpr hlt_r) hφ_c1.contDiffOn hφq₂
        (norm_pos_iff.mp (by linarith)) hΩ₂ hfr₂,
      inwardUnitNormal_eq_of_localDefining hr₀ hφ_c1.contDiffOn hφq₁ hg₁_ne hΩ_eq hfr_eq]
    have h1 := (norm_inv_smul_sub_le hg₁_ne hg₂_lb).trans
      (mul_le_mul_of_nonneg_left hgr_diff (by norm_num))
    rw [norm_sub_rev q₂ q₁] at h1
    have hpos_r : 0 ≤ 4 / r₀ := by positivity
    nlinarith [norm_nonneg (q₁ - q₂)]
  · have h2 : ‖inwardUnitNormal Ω q₁ - inwardUnitNormal Ω q₂‖ ≤ 2 := by
      have h := norm_sub_le (inwardUnitNormal Ω q₁) (inwardUnitNormal Ω q₂)
      rw [hΩ.norm_inwardUnitNormal hq₁, hΩ.norm_inwardUnitNormal hq₂] at h; linarith
    rcases min_cases (r₀ / 2) (2 * M)⁻¹ with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at hfar
      have hle := (show (2 : ℝ) = (4 / r₀) * (r₀ / 2) by field_simp [hr₀.ne']; norm_num).trans_le
        (mul_le_mul_of_nonneg_left hfar (by positivity))
      exact h2.trans (hle.trans (by nlinarith [norm_nonneg (q₁ - q₂)]))
    · rw [hmin] at hfar
      have hle := (show (2 : ℝ) = (4 * M) * (2 * M)⁻¹ by field_simp [hM.ne']; norm_num).trans_le
        (mul_le_mul_of_nonneg_left hfar (by positivity))
      have hpos_r : 0 ≤ 4 / r₀ := by positivity
      exact h2.trans (hle.trans (by nlinarith [norm_nonneg (q₁ - q₂)]))
/-- `LipschitzOnWith` formulation of the boundary Lipschitz bound for `inwardUnitNormal Ω`. -/
theorem lipschitzOnWith_inwardUnitNormal {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) : LipschitzOnWith
    (Real.toNNReal (8 * M + 4 / r₀)) (inwardUnitNormal Ω) (frontier Ω) := by
  refine LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_
  have hpos : 0 ≤ 8 * M + 4 / r₀ := by have := hΩ.radius_pos; have := hΩ.bound_pos; positivity
  rw [Real.coe_toNNReal _ hpos, dist_eq_norm, dist_eq_norm]
  exact norm_inwardUnitNormal_sub_le hΩ hq₁ hq₂
/-- Nearest-point metric projection onto `closure Ω` (with identity fallback on `∅`). -/
def tubularProjection (Ω : Set (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ q ∈ closure Ω, Metric.infDist y (closure Ω) = dist y q then
    Classical.choose h else y
/-- On the empty domain, `tubularProjection ∅ y = y`. -/
@[simp] theorem tubularProjection_empty (y : EuclideanSpace ℝ (Fin d)) : tubularProjection
    (∅ : Set (EuclideanSpace ℝ (Fin d))) y = y := by
  classical
  simp [tubularProjection]
/-- Whenever `Ω` is nonempty, `tubularProjection Ω y ∈ closure Ω` for every `y`. -/
theorem tubularProjection_mem_closure {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_ne : Ω.Nonempty)
    (y : EuclideanSpace ℝ (Fin d)) : tubularProjection Ω y ∈ closure Ω := by
  classical
  have hex := isClosed_closure.exists_infDist_eq_dist hΩ_ne.closure y
  simpa only [tubularProjection, dite_eq_left hex] using (Classical.choose_spec hex).1
/-- Whenever `Ω` is nonempty, `‖y - tubularProjection Ω y‖ = Metric.infDist y (closure Ω)`. -/
theorem norm_sub_tubularProjection_eq_infDist {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_ne : Ω.Nonempty) (y : EuclideanSpace ℝ (Fin d)) : ‖y - tubularProjection Ω y‖ =
    Metric.infDist y (closure Ω) := by
  classical
  have hex := isClosed_closure.exists_infDist_eq_dist hΩ_ne.closure y
  have hspec : Metric.infDist y (closure Ω) = dist y (tubularProjection Ω y) := by
    simpa only [tubularProjection, dite_eq_left hex] using (Classical.choose_spec hex).2
  rw [← dist_eq_norm, hspec]
/-- Every point `y ∈ closure Ω` is fixed by `tubularProjection Ω`. -/
theorem tubularProjection_eq_self {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ closure Ω) : tubularProjection Ω y = y := by
  have hnorm : ‖y - tubularProjection Ω y‖ = 0 := by
    rw [norm_sub_tubularProjection_eq_infDist (closure_nonempty_iff.mp ⟨y, hy⟩) y,
      Metric.infDist_zero_of_mem hy]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm
private lemma minimizer_normal_eq {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {y q : EuclideanSpace ℝ (Fin d)}
    (hy_not : y ∉ closure Ω) (hq_cl : q ∈ closure Ω)
    (hq_dist : Metric.infDist y (closure Ω) = dist y q) : q ∈ frontier Ω ∧ q - y = Metric.infDist y
    (closure Ω) • inwardUnitNormal Ω q := by
  have hdy_pos : 0 < Metric.infDist y (closure Ω) :=
    (isClosed_closure.notMem_iff_infDist_pos ⟨q, hq_cl⟩).mp hy_not
  have hnorm_yq : ‖y - q‖ = Metric.infDist y (closure Ω) := by rw [← dist_eq_norm, hq_dist]
  have hq_not_Ω : q ∉ Ω := fun hqΩ ↦ by
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hΩ.isOpen q hqΩ
    let t : ℝ := min (δ / 2) (‖y - q‖ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (half_pos (hnorm_yq.symm ▸ hdy_pos))
    let q' : EuclideanSpace ℝ (Fin d) := q + (t / ‖y - q‖) • (y - q)
    have hq'_mem : q' ∈ closure Ω := subset_closure (hball <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos ht_pos (hnorm_yq.symm ▸ hdy_pos)),
        div_mul_cancel₀ _ (hnorm_yq.symm ▸ hdy_pos).ne']
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    have hsub : y - q' = (1 - t / ‖y - q‖) • (y - q) := by
      dsimp only [q']; rw [sub_add_eq_sub_sub, sub_smul, one_smul]
    have hcoef_nn : 0 ≤ 1 - t / ‖y - q‖ :=
      sub_nonneg.mpr ((div_le_one (hnorm_yq.symm ▸ hdy_pos)).mpr
        ((min_le_right _ _).trans (by linarith)))
    have hdist_q' : dist y q' = ‖y - q‖ - t := by
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef_nn, sub_mul,
        one_mul, div_mul_cancel₀ _ (hnorm_yq.symm ▸ hdy_pos).ne']
    linarith [Metric.infDist_le_dist_of_mem (x := y) hq'_mem, hnorm_yq]
  have hq_fr : q ∈ frontier Ω := ⟨hq_cl, by rwa [hΩ.isOpen.interior_eq]⟩
  refine ⟨hq_fr, ?_⟩
  obtain ⟨_, hν_norm, ⟨ε, hε_pos, hray⟩, htan⟩ :=
    hasInwardUnitNormalAt_iff.mp (hΩ.hasInwardUnitNormalAt hq_fr)
  let ν : EuclideanSpace ℝ (Fin d) := inwardUnitNormal Ω q
  have hinner_nn : 0 ≤ ⟪q - y, ν⟫_ℝ := by
    by_contra hneg; push Not at hneg
    have hpos_yq : 0 < ⟪y - q, ν⟫_ℝ := by rw [← neg_sub q y, inner_neg_left]; linarith
    let r : ℝ := min (ε / 2) ⟪y - q, ν⟫_ℝ; have hr_pos : 0 < r := lt_min (half_pos hε_pos) hpos_yq
    have hmem_r : q + r • ν ∈ closure Ω :=
      subset_closure (hray r ⟨hr_pos, (min_le_left _ _).trans_lt (half_lt_self hε_pos)⟩)
    have hle_r : ‖y - q‖ ≤ ‖y - (q + r • ν)‖ := by
      rw [hnorm_yq, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hmem_r
    have hsq_le : ‖y - q‖ ^ 2 ≤ ‖(y - q) - r • ν‖ ^ 2 := by
      rw [← sub_add_eq_sub_sub y q (r • ν)]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (norm_nonneg _)]; exact hle_r)
    have hexp := norm_sub_sq_real (y - q) (r • ν)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hr_pos.le, hν_norm, mul_one] at hexp
    nlinarith [min_le_right (ε / 2) ⟪y - q, ν⟫_ℝ]
  have horth : ∀ τ : EuclideanSpace ℝ (Fin d), ⟪τ, ν⟫_ℝ = 0 → ⟪q - y, τ⟫_ℝ = 0 := fun τ hτ ↦ by
    obtain ⟨γ, hγ0, hγd, hγfr⟩ := htan τ hτ
    let f : ℝ → ℝ := fun r ↦ ⟪γ r - y, γ r - y⟫_ℝ
    have hf_deriv : HasDerivAt f (2 * ⟪q - y, τ⟫_ℝ) 0 :=
      ((hγd.sub_const y).inner ℝ (hγd.sub_const y)).congr_deriv
        (by rw [hγ0, real_inner_comm τ (q - y)]; ring)
    have hf_min : IsLocalMin f 0 := by
      filter_upwards [hγfr] with r hr
      have hle : ‖y - q‖ ≤ ‖γ r - y‖ := by
        rw [hnorm_yq, norm_sub_rev (γ r) y, ← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem (frontier_subset_closure hr)
      dsimp only [f]; rw [hγ0, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_rev]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (norm_nonneg _)]; exact hle)
    linarith [hf_min.hasDerivAt_eq_zero hf_deriv]
  let c : ℝ := ⟪q - y, ν⟫_ℝ; let τ : EuclideanSpace ℝ (Fin d) := (q - y) - c • ν
  have hτ_orth : ⟪τ, ν⟫_ℝ = 0 := by
    dsimp only [τ]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]
    simp [c]
  have hτ_self : ⟪τ, τ⟫_ℝ = 0 := by
    have h1 : ⟪τ, τ⟫_ℝ = ⟪q - y, τ⟫_ℝ - c * ⟪ν, τ⟫_ℝ := by
      conv_lhs => rw [show τ = (q - y) - c • ν from rfl]
      rw [inner_sub_left, real_inner_smul_left]
    rw [h1, horth τ hτ_orth, real_inner_comm τ ν, hτ_orth]; ring
  have hdecomp : q - y = c • ν := sub_eq_zero.mp (inner_self_eq_zero.mp hτ_self)
  have hn : ‖q - y‖ = ‖c • ν‖ := congrArg norm hdecomp
  rw [norm_sub_rev, hnorm_yq, norm_smul, Real.norm_of_nonneg hinner_nn, hν_norm, mul_one] at hn
  dsimp only [c] at hdecomp; rwa [← hn] at hdecomp
private lemma minimizer_variational_le {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {y q x : EuclideanSpace ℝ (Fin d)}
    (hq_cl : q ∈ closure Ω) (hq_dist : Metric.infDist y (closure Ω) = dist y q)
    (hx : x ∈ closure Ω) : ⟪x - q, y - q⟫_ℝ ≤ (M / 2 + 2 / r₀ + 1) * ‖y - q‖ * ‖x - q‖ ^ 2 := by
  by_cases hy : y ∈ closure Ω
  · have hyq : y = q := dist_eq_zero.mp (by rw [← hq_dist, Metric.infDist_zero_of_mem hy])
    rw [hyq]; simp
  · obtain ⟨hq_fr, hqy⟩ := minimizer_normal_eq hΩ hy hq_cl hq_dist
    have hnorm_yq : Metric.infDist y (closure Ω) = ‖y - q‖ := by rw [hq_dist, dist_eq_norm]
    have hlhs : ⟪x - q, y - q⟫_ℝ = -‖y - q‖ * ⟪x - q, inwardUnitNormal Ω q⟫_ℝ := by
      conv_lhs => rw [show y - q = -(q - y) by abel, hqy]
      rw [inner_neg_right, real_inner_smul_right, hnorm_yq]; ring
    rw [hlhs]
    nlinarith [inner_inwardUnitNormal_ge_neg_mul_norm_sq hΩ hq_fr hx, norm_nonneg (y - q)]
/-- Outside `closure Ω`, `tubularProjection Ω y` lies on `frontier Ω` along `inwardUnitNormal`. -/
theorem tubularProjection_normal_eq {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hΩ_ne : Ω.Nonempty)
    {y : EuclideanSpace ℝ (Fin d)} (hy_not : y ∉ closure Ω) : tubularProjection Ω y ∈ frontier Ω ∧
      tubularProjection Ω y - y =
        Metric.infDist y (closure Ω) • inwardUnitNormal Ω (tubularProjection Ω y) :=
  minimizer_normal_eq hΩ hy_not (tubularProjection_mem_closure hΩ_ne y)
    (by rw [dist_eq_norm, norm_sub_tubularProjection_eq_infDist hΩ_ne y])
/-- Variational inequality for `tubularProjection Ω y` against any `x ∈ closure Ω`. -/
theorem inner_sub_tubularProjection_le {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hΩ_ne : Ω.Nonempty)
    (y : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    ⟪x - tubularProjection Ω y, y - tubularProjection Ω y⟫_ℝ ≤
      (M / 2 + 2 / r₀ + 1) * ‖y - tubularProjection Ω y‖ * ‖x - tubularProjection Ω y‖ ^ 2 :=
  minimizer_variational_le hΩ (tubularProjection_mem_closure hΩ_ne y)
    (by rw [dist_eq_norm, norm_sub_tubularProjection_eq_infDist hΩ_ne y]) hx
private lemma norm_minimizer_sub_le_two {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {y₁ y₂ q₁ q₂ : EuclideanSpace ℝ (Fin d)}
    (hy₁ : Metric.infDist y₁ (closure Ω) ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹)
    (hy₂ : Metric.infDist y₂ (closure Ω) ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹) (hq₁_cl : q₁ ∈ closure Ω)
    (hq₁_dist : Metric.infDist y₁ (closure Ω) = dist y₁ q₁) (hq₂_cl : q₂ ∈ closure Ω)
    (hq₂_dist : Metric.infDist y₂ (closure Ω) = dist y₂ q₂) : ‖q₁ - q₂‖ ≤ 2 * ‖y₁ - y₂‖ := by
  let C₀ : ℝ := M / 2 + 2 / r₀ + 1
  have hC₀_pos : 0 < C₀ := by have := hΩ.radius_pos; have := hΩ.bound_pos; positivity
  have hc₁ : C₀ * ‖y₁ - q₁‖ ≤ 1 / 4 := by
    rw [← dist_eq_norm, ← hq₁_dist]
    exact (mul_le_mul_of_nonneg_left hy₁ hC₀_pos.le).trans_eq
      (by change C₀ * (4 * C₀)⁻¹ = 1 / 4; field_simp [hC₀_pos.ne'])
  have hc₂ : C₀ * ‖y₂ - q₂‖ ≤ 1 / 4 := by
    rw [← dist_eq_norm, ← hq₂_dist]
    exact (mul_le_mul_of_nonneg_left hy₂ hC₀_pos.le).trans_eq
      (by change C₀ * (4 * C₀)⁻¹ = 1 / 4; field_simp [hC₀_pos.ne'])
  have hv₁ : ⟪q₂ - q₁, y₁ - q₁⟫_ℝ ≤ (1 / 4 : ℝ) * ‖q₁ - q₂‖ ^ 2 := by
    have h := minimizer_variational_le hΩ hq₁_cl hq₁_dist hq₂_cl; rw [norm_sub_rev q₂ q₁] at h
    exact h.trans (mul_le_mul_of_nonneg_right hc₁ (sq_nonneg _))
  have hv₂ : ⟪q₁ - q₂, y₂ - q₂⟫_ℝ ≤ (1 / 4 : ℝ) * ‖q₁ - q₂‖ ^ 2 :=
    (minimizer_variational_le hΩ hq₂_cl hq₂_dist hq₁_cl).trans
      (mul_le_mul_of_nonneg_right hc₂ (sq_nonneg _))
  have halg : ‖q₁ - q₂‖ ^ 2 - ⟪q₁ - q₂, y₁ - y₂⟫_ℝ =
      ⟪q₂ - q₁, y₁ - q₁⟫_ℝ + ⟪q₁ - q₂, y₂ - q₂⟫_ℝ := by
    have h1 : ⟪q₁ - q₂, (q₁ - q₂) - (y₁ - y₂)⟫_ℝ = ‖q₁ - q₂‖ ^ 2 - ⟪q₁ - q₂, y₁ - y₂⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    rw [← h1, show (q₁ - q₂) - (y₁ - y₂) = (y₂ - q₂) - (y₁ - q₁) by abel, inner_sub_right,
      ← neg_sub q₁ q₂, inner_neg_left]; ring
  have hhalf : (1 / 2 : ℝ) * ‖q₁ - q₂‖ ^ 2 ≤ ‖q₁ - q₂‖ * ‖y₁ - y₂‖ := by
    linarith [real_inner_le_norm (q₁ - q₂) (y₁ - y₂)]
  rcases eq_or_lt_of_le (norm_nonneg (q₁ - q₂)) with hzero | hpos
  · linarith [norm_nonneg (y₁ - y₂)]
  · nlinarith
/-- Two-Lipschitz bound for `tubularProjection Ω` on the uniform tubular neighborhood. -/
theorem norm_tubularProjection_sub_le {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hΩ_ne : Ω.Nonempty)
    {y₁ y₂ : EuclideanSpace ℝ (Fin d)}
    (hy₁ : Metric.infDist y₁ (closure Ω) ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹)
    (hy₂ : Metric.infDist y₂ (closure Ω) ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹) :
    ‖tubularProjection Ω y₁ - tubularProjection Ω y₂‖ ≤ 2 * ‖y₁ - y₂‖ :=
  norm_minimizer_sub_le_two hΩ hy₁ hy₂
    (tubularProjection_mem_closure hΩ_ne y₁)
    (by rw [dist_eq_norm, norm_sub_tubularProjection_eq_infDist hΩ_ne y₁])
    (tubularProjection_mem_closure hΩ_ne y₂)
    (by rw [dist_eq_norm, norm_sub_tubularProjection_eq_infDist hΩ_ne y₂])
/-- Uniqueness of nearest points in `closure Ω` on the uniform tubular neighborhood. -/
theorem eq_tubularProjection_of_mem_closure_of_dist_eq {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω)
    {y q : EuclideanSpace ℝ (Fin d)}
    (hy : Metric.infDist y (closure Ω) ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹) (hq_cl : q ∈ closure Ω)
    (hq_dist : Metric.infDist y (closure Ω) = dist y q) : q = tubularProjection Ω y := by
  have hΩ_ne : Ω.Nonempty := closure_nonempty_iff.mp ⟨q, hq_cl⟩
  have hle := norm_minimizer_sub_le_two hΩ hy hy hq_cl hq_dist
    (tubularProjection_mem_closure hΩ_ne y)
    (by rw [dist_eq_norm, norm_sub_tubularProjection_eq_infDist hΩ_ne y])
  rw [sub_self, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
end TubularProjection

/-! ### 2. Clamped Dyadic Step-Projection, Saisho Estimate, and Precompactness -/
section StepProjection
variable {d : ℕ}
/-- Radial clamping of `v ∈ ℝ^d` to the closed ball of radius `ρ`. -/
@[expose] def clampIncrement (ρ : ℝ) (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if ‖v‖ ≤ ρ then v else (ρ / ‖v‖) • v
/-- Clamping the zero increment returns `0`. -/
@[simp]
theorem clampIncrement_zero (ρ : ℝ) : clampIncrement ρ (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [clampIncrement]
/-- Increments of norm `≤ ρ` are fixed by `clampIncrement ρ`. -/
theorem clampIncrement_eq_self {ρ : ℝ} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ ρ) :
    clampIncrement ρ v = v := ite_eq_left hv
/-- `clampIncrement ρ` is odd: `clampIncrement ρ (-v) = -clampIncrement ρ v`. -/
theorem clampIncrement_neg (ρ : ℝ) (v : EuclideanSpace ℝ (Fin d)) : clampIncrement ρ (-v) =
    -clampIncrement ρ v := by
  dsimp only [clampIncrement]; rw [norm_neg]; split_ifs <;> simp [smul_neg]
/-- For `0 ≤ ρ`, `‖clampIncrement ρ v‖ ≤ ρ`. -/
theorem norm_clampIncrement_le {ρ : ℝ} (hρ : 0 ≤ ρ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖clampIncrement ρ v‖ ≤ ρ := by
  dsimp only [clampIncrement]; split_ifs with hv
  · exact hv
  · push Not at hv; have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt hρ hv
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
/-- For `0 ≤ ρ`, `‖clampIncrement ρ v‖ ≤ ‖v‖`. -/
theorem norm_clampIncrement_le_norm {ρ : ℝ} (hρ : 0 ≤ ρ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖clampIncrement ρ v‖ ≤ ‖v‖ := by
  dsimp only [clampIncrement]; split_ifs with hv
  · exact le_rfl
  · push Not at hv; have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt hρ hv
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
    exact hv.le
/-- For `0 ≤ ρ`, clamping an increment changes it by at most its own norm. -/
theorem norm_sub_clampIncrement_le {ρ : ℝ} (hρ : 0 ≤ ρ) (v : EuclideanSpace ℝ (Fin d)) : ‖v -
    clampIncrement ρ v‖ ≤ ‖v‖ := by
  dsimp only [clampIncrement]; split_ifs with hv
  · simp
  · push Not at hv; have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt hρ hv
    have hnn : 0 ≤ 1 - ρ / ‖v‖ := sub_nonneg.mpr ((div_le_one hv_pos).mpr hv.le)
    rw [show v - (ρ / ‖v‖) • v = (1 - ρ / ‖v‖) • v by rw [sub_smul, one_smul], norm_smul,
      Real.norm_of_nonneg hnn, sub_mul, one_mul, div_mul_cancel₀ _ hv_pos.ne']
    linarith
/-- For `0 < ρ`, `clampIncrement ρ` is globally continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_clampIncrement {ρ : ℝ} (hρ : 0 < ρ) : Continuous (clampIncrement (d := d) ρ)
    := by
  have heq : clampIncrement (d := d) ρ = fun v ↦ (ρ * (max ρ ‖v‖)⁻¹) • v := by
    ext v i; dsimp only [clampIncrement]; split_ifs with hv
    · rw [max_eq_left hv, mul_inv_cancel₀ hρ.ne', one_smul]
    · push Not at hv; rw [max_eq_right hv.le, div_eq_mul_inv]
  rw [heq]
  exact (continuous_const.mul ((continuous_const.max continuous_norm).inv₀
    fun v ↦ (lt_of_lt_of_le hρ (le_max_left _ _)).ne')).smul continuous_id
/-- Recursive level-`n` dyadic step-projection states with radial clamp radius `ρ`. -/
@[expose] def skorokhodStepState (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ℕ → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)
  | 0, _ => z
  | k + 1, w => tubularProjection Ω (skorokhodStepState Ω ρ z n k w +
      clampIncrement ρ (w ((k + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)))
/-- At step `k = 0`, `skorokhodStepState` equals the initial state `z`. -/
@[simp] theorem skorokhodStepState_zero (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (n : ℕ) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    skorokhodStepState Ω ρ z n 0 w = z := rfl
/-- Step recursion unfolding of `skorokhodStepState` at `k + 1`. -/
theorem skorokhodStepState_succ (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (n k : ℕ) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    skorokhodStepState Ω ρ z n (k + 1) w = tubularProjection Ω (skorokhodStepState Ω ρ z n k w +
        clampIncrement ρ
          (w ((k + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((k : ℝ≥0) / (2 : ℝ≥0) ^ n))) := rfl
/-- Step boundary push norm at dyadic step `k` of level `n`. -/
@[expose] def skorokhodStepPush (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (n k : ℕ) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : ℝ :=
  ‖skorokhodStepState Ω ρ z n (k + 1) w - (skorokhodStepState Ω ρ z n k w +
    clampIncrement ρ (w ((k + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)))‖
/-- Cumulative discrete boundary local time up to step `k` at dyadic level `n`. -/
@[expose] def skorokhodStepLocalTime (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (n k : ℕ) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ j ∈ Finset.range k, skorokhodStepPush Ω ρ z n j w
/-- At step `k = 0`, `skorokhodStepLocalTime` vanishes. -/
@[simp] theorem skorokhodStepLocalTime_zero (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (n : ℕ) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    skorokhodStepLocalTime Ω ρ z n 0 w = 0 := by simp [skorokhodStepLocalTime]
/-- Step recursion for `skorokhodStepLocalTime` at `k + 1`. -/
theorem skorokhodStepLocalTime_succ (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (n k : ℕ) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    skorokhodStepLocalTime Ω ρ z n (k + 1) w =
      skorokhodStepLocalTime Ω ρ z n k w + skorokhodStepPush Ω ρ z n k w :=
  Finset.sum_range_succ _ k
/-- Dyadic shift cocycle of `skorokhodStepState` across `k₀ + j` steps. -/
theorem skorokhodStepState_add (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (n k₀ j : ℕ) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    skorokhodStepState Ω ρ z n (k₀ + j) w = skorokhodStepState Ω ρ
    (skorokhodStepState Ω ρ z n k₀ w) n j (pathShift ((k₀ : ℝ≥0) / (2 : ℝ≥0) ^ n) w) := by
  induction j with
  | zero => rfl
  | succ j' ih =>
    have ht1 : ((k₀ + (j' + 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n =
        (j' + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n + (k₀ : ℝ≥0) / (2 : ℝ≥0) ^ n := by
      push_cast; rw [← add_div]; ring_nf
    have ht0 : ((k₀ + j' : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n =
        (j' : ℝ≥0) / (2 : ℝ≥0) ^ n + (k₀ : ℝ≥0) / (2 : ℝ≥0) ^ n := by
      push_cast; rw [← add_div]; ring_nf
    rw [Nat.add_succ, skorokhodStepState_succ, skorokhodStepState_succ, ih]
    simp only [pathShift_apply, ← ht1, ← ht0]; push_cast; rw [add_assoc]
/-- Whenever `z ∈ closure Ω`, every dyadic step state remains in `closure Ω`. -/
theorem skorokhodStepState_mem_closure {Ω : Set (EuclideanSpace ℝ (Fin d))} (ρ : ℝ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω) (n k : ℕ)
    (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : skorokhodStepState Ω ρ z n k w ∈ closure Ω := by
  cases k with
  | zero => exact hz
  | succ _ => exact tubularProjection_mem_closure (closure_nonempty_iff.mp ⟨z, hz⟩) _
/-- Nonnegativity of `skorokhodStepPush`. -/
theorem skorokhodStepPush_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (n k : ℕ) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    0 ≤ skorokhodStepPush Ω ρ z n k w := norm_nonneg _
/-- Upper bound `skorokhodStepPush ≤ min ρ ‖Δw‖` when `z ∈ closure Ω` and `0 ≤ ρ`. -/
theorem skorokhodStepPush_le {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω) (hρ : 0 ≤ ρ) (n k : ℕ)
    (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : skorokhodStepPush Ω ρ z n k w ≤
      min ρ ‖w ((k + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)‖ := by
  let z_k := skorokhodStepState Ω ρ z n k w
  let Δ := clampIncrement ρ (w ((k + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((k : ℝ≥0) / (2 : ℝ≥0) ^ n))
  have heq : skorokhodStepPush Ω ρ z n k w = Metric.infDist (z_k + Δ) (closure Ω) := by
    change ‖tubularProjection Ω (z_k + Δ) - (z_k + Δ)‖ = _
    rw [norm_sub_rev, norm_sub_tubularProjection_eq_infDist (closure_nonempty_iff.mp ⟨z, hz⟩)]
  have hle_Δ : Metric.infDist (z_k + Δ) (closure Ω) ≤ ‖Δ‖ :=
    (Metric.infDist_le_dist_of_mem (skorokhodStepState_mem_closure ρ hz n k w)).trans_eq
      (by simp [z_k, dist_eq_norm])
  rw [heq]
  exact le_min (hle_Δ.trans (norm_clampIncrement_le hρ _))
    (hle_Δ.trans (norm_clampIncrement_le_norm hρ _))
/-- Positive `skorokhodStepPush` forces the next step state onto `frontier Ω`. -/
theorem skorokhodStepState_succ_mem_frontier_of_push_pos {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {ρ : ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω) {n k : ℕ}
    {w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hpos : 0 < skorokhodStepPush Ω ρ z n k w) :
    skorokhodStepState Ω ρ z n (k + 1) w ∈ frontier Ω := by
  let y_k := skorokhodStepState Ω ρ z n k w +
    clampIncrement ρ (w ((k + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((k : ℝ≥0) / (2 : ℝ≥0) ^ n))
  refine (tubularProjection_normal_eq hΩ (closure_nonempty_iff.mp ⟨z, hz⟩) fun hy_cl ↦ ?_).1
  have h0 : skorokhodStepPush Ω ρ z n k w = 0 := by
    change ‖tubularProjection Ω y_k - y_k‖ = 0
    rw [tubularProjection_eq_self hy_cl, sub_self, norm_zero]
  linarith
/-- Step increment decomposition into clamped path increment plus inward normal push. -/
theorem skorokhodStepState_succ_sub {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (ρ : ℝ) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ closure Ω) (n k : ℕ) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : skorokhodStepState Ω ρ
    z n (k + 1) w - skorokhodStepState Ω ρ z n k w = clampIncrement ρ
    (w ((k + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)) + skorokhodStepPush Ω ρ z n
    k w • inwardUnitNormal Ω (skorokhodStepState Ω ρ z n (k + 1) w) := by
  have hΩ_ne : Ω.Nonempty := closure_nonempty_iff.mp ⟨z, hz⟩
  let z_k := skorokhodStepState Ω ρ z n k w
  let Δ := clampIncrement ρ (w ((k + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((k : ℝ≥0) / (2 : ℝ≥0) ^ n))
  let y_k := z_k + Δ
  change tubularProjection Ω y_k - z_k =
    Δ + ‖tubularProjection Ω y_k - y_k‖ • inwardUnitNormal Ω (tubularProjection Ω y_k)
  by_cases hy : y_k ∈ closure Ω
  · rw [tubularProjection_eq_self hy, sub_self, norm_zero, zero_smul, add_zero]; simp [y_k]
  · obtain ⟨_, hnorm_eq⟩ := tubularProjection_normal_eq hΩ hΩ_ne hy
    rw [norm_sub_rev, norm_sub_tubularProjection_eq_infDist hΩ_ne, ← hnorm_eq]
    dsimp only [y_k]; abel
/-- Two-Lipschitz step bound for `skorokhodStepState` when `z ∈ closure Ω` and `0 ≤ ρ ≤ ρ₀`. -/
theorem norm_skorokhodStepState_succ_sub_le {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {ρ : ℝ} (hρ_nn : 0 ≤ ρ)
    (hρ_le : ρ ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω)
    (n k : ℕ) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    ‖skorokhodStepState Ω ρ z n (k + 1) w - skorokhodStepState Ω ρ z n k w‖ ≤
      2 * ‖w ((k + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)‖ := by
  have hΩ_ne : Ω.Nonempty := closure_nonempty_iff.mp ⟨z, hz⟩
  let yk := skorokhodStepState Ω ρ z n k w +
    clampIncrement ρ (w ((k + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((k : ℝ≥0) / (2 : ℝ≥0) ^ n))
  have hzk_cl := skorokhodStepState_mem_closure ρ hz n k w
  have hyk_dist : Metric.infDist yk (closure Ω) ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹ :=
    (Metric.infDist_le_dist_of_mem hzk_cl).trans
      (by simpa [yk, dist_eq_norm] using (norm_clampIncrement_le hρ_nn _).trans hρ_le)
  have h2lip := norm_tubularProjection_sub_le hΩ hΩ_ne hyk_dist
    (by rw [Metric.infDist_zero_of_mem hzk_cl]; exact le_trans hρ_nn hρ_le)
  have hZsucc : skorokhodStepState Ω ρ z n (k + 1) w = tubularProjection Ω yk :=
    skorokhodStepState_succ Ω ρ z n k w
  rw [tubularProjection_eq_self hzk_cl, ← hZsucc] at h2lip
  have hyk_sub : ‖yk - skorokhodStepState Ω ρ z n k w‖ ≤
      ‖w ((k + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)‖ := by
    simp only [yk, add_sub_cancel_left]; exact norm_clampIncrement_le_norm hρ_nn _
  linarith
private lemma skorokhodStep_congr_of_le {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : ℝ}
    {z : EuclideanSpace ℝ (Fin d)} {n k : ℕ} {w₁ w₂ : C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (h : ∀ j ≤ k, w₁ ((j : ℝ≥0) / (2 : ℝ≥0) ^ n) = w₂ ((j : ℝ≥0) / (2 : ℝ≥0) ^ n)) :
    skorokhodStepState Ω ρ z n k w₁ = skorokhodStepState Ω ρ z n k w₂ ∧ ∀ j < k, skorokhodStepPush
    Ω ρ z n j w₁ = skorokhodStepPush Ω ρ z n j w₂ := by
  induction k with
  | zero => exact ⟨rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ k' ih =>
    obtain ⟨hst, hpush⟩ := ih (fun j hj ↦ h j (Nat.le_succ_of_le hj))
    have hk1 : w₁ ((k' + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) = w₂ ((k' + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
      simpa only [Nat.cast_add, Nat.cast_one] using h (k' + 1) le_rfl
    have hk0 := h k' (Nat.le_succ k')
    have hst_succ : skorokhodStepState Ω ρ z n (k' + 1) w₁ =
        skorokhodStepState Ω ρ z n (k' + 1) w₂ := by
      simp only [skorokhodStepState_succ, hst, hk1, hk0]
    refine ⟨hst_succ, fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact hpush j hlt
    · simp only [skorokhodStepPush, hst_succ, hst, hk1, hk0]
/-- Stopping `w` at any horizon `s ≥ k / 2^n` leaves `skorokhodStepState` at step `k` unchanged. -/
theorem skorokhodStepState_pathStop_of_le (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (n k : ℕ) {s : ℝ≥0}
    (hs : (k : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ s) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    skorokhodStepState Ω ρ z n k (pathStop s w) = skorokhodStepState Ω ρ z n k w :=
  (skorokhodStep_congr_of_le fun j hj ↦ by
    simp [(div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)).trans hs]).1
/-- Causality of `skorokhodStepState` at its own grid time `k / 2^n`. -/
theorem skorokhodStepState_pathStop (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (n k : ℕ) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    skorokhodStepState Ω ρ z n k (pathStop ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) w) =
      skorokhodStepState Ω ρ z n k w :=
  skorokhodStepState_pathStop_of_le Ω ρ z n k le_rfl w
/-- Stopping `w` at `s ≥ k / 2^n` leaves `skorokhodStepLocalTime` at step `k` unchanged. -/
theorem skorokhodStepLocalTime_pathStop_of_le (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (n k : ℕ) {s : ℝ≥0}
    (hs : (k : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ s) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    skorokhodStepLocalTime Ω ρ z n k (pathStop s w) = skorokhodStepLocalTime Ω ρ z n k w :=
  Finset.sum_congr rfl fun j hj ↦
    (skorokhodStep_congr_of_le (Ω := Ω) (ρ := ρ) (z := z) (n := n) (k := k)
      (w₁ := pathStop s w) (w₂ := w) fun l hl ↦ by
        simp [(div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)).trans hs]).2
      j (Finset.mem_range.mp hj)
/-- Causality of `skorokhodStepLocalTime` at its own grid time `k / 2^n`. -/
theorem skorokhodStepLocalTime_pathStop (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (n k : ℕ) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    skorokhodStepLocalTime Ω ρ z n k (pathStop ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) w) =
      skorokhodStepLocalTime Ω ρ z n k w :=
  skorokhodStepLocalTime_pathStop_of_le Ω ρ z n k le_rfl w
/-- Joint continuity of `skorokhodStepState` on `closure Ω ×ˢ Set.univ` when `0 < ρ ≤ ρ₀`. -/
theorem continuousOn_skorokhodStepState {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹) (n k : ℕ) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
      skorokhodStepState Ω ρ p.1 n k p.2) (closure Ω ×ˢ Set.univ) := by
  induction k with
  | zero => exact continuous_fst.continuousOn
  | succ k' ih =>
    intro p₀ hp₀; have hΩ_ne : Ω.Nonempty := closure_nonempty_iff.mp ⟨p₀.1, hp₀.1⟩
    let Φ : EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) := fun p ↦ skorokhodStepState Ω ρ p.1 n k' p.2 +
      clampIncrement ρ (p.2 ((k' + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - p.2 ((k' : ℝ≥0) / (2 : ℝ≥0) ^ n))
    have hev1 : Continuous
        (fun p : EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
          p.2 ((k' + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n)) := (continuous_eval_const _).comp continuous_snd
    have hev0 : Continuous
        (fun p : EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
          p.2 ((k' : ℝ≥0) / (2 : ℝ≥0) ^ n)) := (continuous_eval_const _).comp continuous_snd
    have hΦ_cont : ContinuousOn Φ (closure Ω ×ˢ Set.univ) :=
      ih.add (((continuous_clampIncrement hρ_pos).comp (hev1.sub hev0)).continuousOn)
    have htub_cont : ContinuousOn (tubularProjection Ω)
        {y | Metric.infDist y (closure Ω) ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹} :=
      (LipschitzOnWith.of_dist_le_mul (K := 2) fun y₁ hy₁ y₂ hy₂ ↦ by
        simpa [dist_eq_norm] using norm_tubularProjection_sub_le hΩ hΩ_ne hy₁ hy₂).continuousOn
    have hmaps : MapsTo Φ (closure Ω ×ˢ Set.univ)
        {y | Metric.infDist y (closure Ω) ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹} := fun p hp ↦
      (Metric.infDist_le_dist_of_mem (skorokhodStepState_mem_closure ρ hp.1 n k' p.2)).trans
        (by simpa [Φ, dist_eq_norm] using (norm_clampIncrement_le hρ_pos.le _).trans hρ_le)
    exact (htub_cont.comp hΦ_cont hmaps) p₀ hp₀
/-- Continuity of `w ↦ skorokhodStepState Ω ρ z n k w` for `z ∈ closure Ω` and `0 < ρ ≤ ρ₀`. -/
theorem continuous_skorokhodStepState {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω) (n k : ℕ) :
    Continuous (skorokhodStepState Ω ρ z n k) :=
  (continuousOn_skorokhodStepState hΩ hρ_pos hρ_le n k).comp_continuous
    (Continuous.prodMk_right z) fun _ ↦ ⟨hz, trivial⟩
/-- Continuity of `w ↦ skorokhodStepLocalTime Ω ρ z n k w` for `z ∈ closure Ω`, `0 < ρ ≤ ρ₀`. -/
theorem continuous_skorokhodStepLocalTime {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_le : ρ ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω)
    (n k : ℕ) : Continuous (skorokhodStepLocalTime Ω ρ z n k) := by
  induction k with
  | zero => simpa [funext (skorokhodStepLocalTime_zero Ω ρ z n)] using continuous_const
  | succ j ih =>
    have hc1 := continuous_skorokhodStepState hΩ hρ_pos hρ_le hz n (j + 1)
    have hc0 := continuous_skorokhodStepState hΩ hρ_pos hρ_le hz n j
    have hcl : Continuous (fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ clampIncrement ρ
        (w ((j + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((j : ℝ≥0) / (2 : ℝ≥0) ^ n))) :=
      (continuous_clampIncrement hρ_pos).comp
        ((continuous_eval_const _).sub (continuous_eval_const _))
    exact (ih.fun_add (hc1.fun_sub (hc0.fun_add hcl)).norm).congr
      fun w ↦ (skorokhodStepLocalTime_succ Ω ρ z n j w).symm
/-- Saisho's interior-ball oscillation estimate for dyadic step-projections on `[k₀, k₁]`. -/
theorem skorokhodStep_oscillation_le {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {ρ r : ℝ}
    (hρ_le : ρ ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹) (hr_pos : 0 < r)
    (hr_C₀ : 100 * (M / 2 + 2 / r₀ + 1) * r ≤ 1) (hr_Ln : 20 * (8 * M + 4 / r₀) * r ≤ 1)
    (hr_ρ : 4 * r ≤ ρ) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω) {n k₀ k₁ : ℕ}
    (hk : k₀ ≤ k₁) {w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hw_osc : ∀ j, k₀ ≤ j → j ≤ k₁ →
      ‖w ((j : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((k₀ : ℝ≥0) / (2 : ℝ≥0) ^ n)‖ ≤ r / 8) :
    skorokhodStepLocalTime Ω ρ z n k₁ w - skorokhodStepLocalTime Ω ρ z n k₀ w ≤ 3 * r ∧
      ∀ m, k₀ ≤ m → m ≤ k₁ →
        ‖skorokhodStepState Ω ρ z n m w - skorokhodStepState Ω ρ z n k₀ w‖ ≤ 4 * r := by
  have hΩ_ne : Ω.Nonempty := closure_nonempty_iff.mp ⟨z, hz⟩
  have hρ_pos : 0 < ρ := by linarith
  have hρ₀_nn : 0 ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹ := le_trans hρ_pos.le hρ_le
  let tGrid : ℕ → ℝ≥0 := fun j ↦ (j : ℝ≥0) / (2 : ℝ≥0) ^ n
  let Z : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ skorokhodStepState Ω ρ z n j w
  let dPush : ℕ → ℝ := fun j ↦ skorokhodStepPush Ω ρ z n j w
  have htGrid_succ : ∀ j : ℕ, ((j + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) = tGrid (j + 1) := by simp [tGrid]
  have hΔ_le : ∀ j, k₀ ≤ j → j < k₁ → ‖w (tGrid (j + 1)) - w (tGrid j)‖ ≤ r / 4 :=
    fun j hjk₀ hjk₁ ↦ by
      have htri : ‖w (tGrid (j + 1)) - w (tGrid j)‖ ≤
          ‖w (tGrid (j + 1)) - w (tGrid k₀)‖ + ‖w (tGrid j) - w (tGrid k₀)‖ := by
        simpa [sub_sub_sub_cancel_right] using
          norm_sub_le (w (tGrid (j + 1)) - w (tGrid k₀)) (w (tGrid j) - w (tGrid k₀))
      linarith [hw_osc (j + 1) (by omega) (by omega), hw_osc j hjk₀ (by omega)]
  have hclamp_eq : ∀ j, k₀ ≤ j → j < k₁ → clampIncrement ρ
      (w ((j + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((j : ℝ≥0) / (2 : ℝ≥0) ^ n)) =
        w (tGrid (j + 1)) - w (tGrid j) := fun j hjk₀ hjk₁ ↦ by
    rw [htGrid_succ j]; exact clampIncrement_eq_self ((hΔ_le j hjk₀ hjk₁).trans (by linarith))
  have hstep_eq : ∀ j, k₀ ≤ j → j < k₁ → Z (j + 1) - Z j =
      (w (tGrid (j + 1)) - w (tGrid j)) + dPush j • inwardUnitNormal Ω (Z (j + 1)) :=
    fun j hjk₀ hjk₁ ↦ hclamp_eq j hjk₀ hjk₁ ▸ skorokhodStepState_succ_sub hΩ ρ hz n j w
  have hd_le_quarter : ∀ j, k₀ ≤ j → j < k₁ → dPush j ≤ r / 4 := fun j hjk₀ hjk₁ ↦
    (htGrid_succ j ▸ (skorokhodStepPush_le hz hρ_pos.le n j w).trans (min_le_right _ _)).trans
      (hΔ_le j hjk₀ hjk₁)
  have hlt_diff : skorokhodStepLocalTime Ω ρ z n k₁ w - skorokhodStepLocalTime Ω ρ z n k₀ w =
      ∑ j ∈ Finset.Ico k₀ k₁, dPush j := (Finset.sum_Ico_eq_sub _ hk).symm
  have hfree_walk : ∀ m, k₀ ≤ m → m ≤ k₁ → (∀ j, k₀ ≤ j → j < m → dPush j = 0) →
      Z m - Z k₀ = w (tGrid m) - w (tGrid k₀) := by
    intro m hmk₀ hmk₁ hzero; induction m, hmk₀ using Nat.le_induction with
    | base => simp
    | succ m' hm' ih =>
      have h1 := ih (by omega) fun j hj1 hj2 ↦ hzero j hj1 (by omega)
      have h2 := hstep_eq m' hm' (Nat.lt_of_succ_le hmk₁)
      rw [hzero m' hm' (Nat.lt_succ_self m'), zero_smul, add_zero] at h2
      calc Z (m' + 1) - Z k₀ = (Z (m' + 1) - Z m') + (Z m' - Z k₀) := by abel
        _ = (w (tGrid (m' + 1)) - w (tGrid m')) + (w (tGrid m') - w (tGrid k₀)) := by rw [h2, h1]
        _ = w (tGrid (m' + 1)) - w (tGrid k₀) := by abel
  classical
  let S_pos := (Finset.Ico k₀ k₁).filter (fun j ↦ 0 < dPush j)
  rcases S_pos.eq_empty_or_nonempty with hemp | hne
  · have hall_zero : ∀ j, k₀ ≤ j → j < k₁ → dPush j = 0 := fun j hj1 hj2 ↦
      le_antisymm (not_lt.mp fun hp ↦ Finset.notMem_empty j
        (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hj2⟩, hp⟩))
        (skorokhodStepPush_nonneg Ω ρ z n j w)
    exact ⟨by rw [hlt_diff, Finset.sum_eq_zero fun j hj ↦
                hall_zero j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2]; linarith,
      fun m hm1 hm2 ↦ by
        rw [hfree_walk m hm1 hm2 fun j hj1 hj2 ↦ hall_zero j hj1 (hj2.trans_le hm2)]
        exact (hw_osc m hm1 hm2).trans (by linarith)⟩
  · let j₀ : ℕ := S_pos.min' hne; have hj₀_mem : j₀ ∈ S_pos := Finset.min'_mem S_pos hne
    obtain ⟨hj₀_Ico, hj₀_pos⟩ := Finset.mem_filter.mp hj₀_mem
    obtain ⟨hj₀_ge, hj₀_lt⟩ := Finset.mem_Ico.mp hj₀_Ico
    have hbefore_zero : ∀ j, k₀ ≤ j → j < j₀ → dPush j = 0 := fun j hj1 hj2 ↦
      le_antisymm (not_lt.mp fun hp ↦ not_le_of_gt hj2 (Finset.min'_le S_pos j
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hj2.trans hj₀_lt⟩, hp⟩)))
        (skorokhodStepPush_nonneg Ω ρ z n j w)
    let qStar : EuclideanSpace ℝ (Fin d) := Z (j₀ + 1); have hqStar_fr : qStar ∈ frontier Ω :=
      skorokhodStepState_succ_mem_frontier_of_push_pos hΩ hz hj₀_pos
    have hqStar_norm_n : ‖inwardUnitNormal Ω qStar‖ = 1 := hΩ.norm_inwardUnitNormal hqStar_fr
    have hw_j₀1 : ∀ l, k₀ ≤ l → l ≤ k₁ → ‖w (tGrid l) - w (tGrid (j₀ + 1))‖ ≤ r / 4 :=
      fun l hl0 hl1 ↦ by
        have htri : ‖w (tGrid l) - w (tGrid (j₀ + 1))‖ ≤
            ‖w (tGrid l) - w (tGrid k₀)‖ + ‖w (tGrid (j₀ + 1)) - w (tGrid k₀)‖ := by
          simpa [sub_sub_sub_cancel_right] using
            norm_sub_le (w (tGrid l) - w (tGrid k₀)) (w (tGrid (j₀ + 1)) - w (tGrid k₀))
        linarith [hw_osc l hl0 hl1, hw_osc (j₀ + 1) (by omega) hj₀_lt]
    have hqStar_sub_Zk₀ : ‖qStar - Z k₀‖ ≤ (5 / 8 : ℝ) * r := by
      have hst := hstep_eq j₀ hj₀_ge hj₀_lt
      have heq : qStar - Z k₀ = (Z j₀ - Z k₀) + (w (tGrid (j₀ + 1)) - w (tGrid j₀)) +
          dPush j₀ • inwardUnitNormal Ω qStar := by
        dsimp only [qStar]
        calc Z (j₀ + 1) - Z k₀ = (Z j₀ - Z k₀) + (Z (j₀ + 1) - Z j₀) := by abel
          _ = _ := by rw [hst]; abel
      rw [heq, hfree_walk j₀ hj₀_ge hj₀_lt.le hbefore_zero]
      have hn3 : ‖dPush j₀ • inwardUnitNormal Ω qStar‖ = dPush j₀ := by
        rw [norm_smul, Real.norm_of_nonneg (skorokhodStepPush_nonneg _ _ _ _ _ _),
          hqStar_norm_n, mul_one]
      have htri3 := (norm_add_le
        ((w (tGrid j₀) - w (tGrid k₀)) + (w (tGrid (j₀ + 1)) - w (tGrid j₀)))
        (dPush j₀ • inwardUnitNormal Ω qStar)).trans (add_le_add_left (norm_add_le _ _) _)
      linarith [hw_osc j₀ hj₀_ge hj₀_lt.le, hΔ_le j₀ hj₀_ge hj₀_lt, hd_le_quarter j₀ hj₀_ge hj₀_lt]
    let xStar : EuclideanSpace ℝ (Fin d) := qStar + r • inwardUnitNormal Ω qStar
    let V : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦
      (Z m - xStar) - (w (tGrid m) - w (tGrid (j₀ + 1)))
    have hnr_qStar : ‖r • inwardUnitNormal Ω qStar‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hqStar_norm_n, mul_one]
    have hV_base : ‖V (j₀ + 1)‖ = r := by
      have heq : V (j₀ + 1) = -(r • inwardUnitNormal Ω qStar) := by
        dsimp only [V, xStar, qStar]; abel
      rw [heq, norm_neg, hnr_qStar]
    have hV_step : ∀ m, j₀ + 1 ≤ m → m < k₁ →
        V (m + 1) - V m = dPush m • inwardUnitNormal Ω (Z (m + 1)) := fun m _ hm2 ↦ by
      have hst := hstep_eq m (by omega) hm2; dsimp only [V]
      calc ((Z (m + 1) - xStar) - (w (tGrid (m + 1)) - w (tGrid (j₀ + 1)))) -
            ((Z m - xStar) - (w (tGrid m) - w (tGrid (j₀ + 1))))
          = (Z (m + 1) - Z m) - (w (tGrid (m + 1)) - w (tGrid m)) := by abel
        _ = dPush m • inwardUnitNormal Ω (Z (m + 1)) := by rw [hst, add_sub_cancel_left]
    have hone_step : ∀ m, j₀ + 1 ≤ m → m < k₁ → ‖V m‖ ≤ r →
        ‖V (m + 1)‖ ^ 2 - ‖V m‖ ^ 2 ≤ -(r / 2) * dPush m := by
      intro m hm1 hm2 hVm_le
      rcases eq_or_lt_of_le (skorokhodStepPush_nonneg Ω ρ z n m w) with hd0 | hdpos
      · have hd0' : dPush m = 0 := hd0.symm
        have hv := hV_step m hm1 hm2; rw [hd0', zero_smul] at hv; rw [sub_eq_zero.mp hv, hd0']; simp
      · have hqm_fr : Z (m + 1) ∈ frontier Ω :=
          skorokhodStepState_succ_mem_frontier_of_push_pos hΩ hz hdpos
        have hZm_qStar : ‖Z m - qStar‖ ≤ (9 / 4 : ℝ) * r := by
          have hsp : Z m - qStar = V m + r • inwardUnitNormal Ω qStar +
              (w (tGrid m) - w (tGrid (j₀ + 1))) := by dsimp only [V, xStar]; abel
          rw [hsp]
          have htri3 := (norm_add_le (V m + r • inwardUnitNormal Ω qStar)
            (w (tGrid m) - w (tGrid (j₀ + 1)))).trans (add_le_add_left (norm_add_le _ _) _)
          linarith [hw_j₀1 m (by omega) hm2.le]
        have hqm_qStar : ‖Z (m + 1) - qStar‖ ≤ 5 * r := by
          let ym := Z m + clampIncrement ρ
            (w ((m + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((m : ℝ≥0) / (2 : ℝ≥0) ^ n))
          have hZsucc_eq : Z (m + 1) = tubularProjection Ω ym :=
            skorokhodStepState_succ Ω ρ z n m w
          have hym_dist : Metric.infDist ym (closure Ω) ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹ := by
            refine (Metric.infDist_le_dist_of_mem
              (skorokhodStepState_mem_closure ρ hz n m w)).trans ?_
            rw [dist_eq_norm]; dsimp only [ym, Z]; rw [add_sub_cancel_left]
            exact (norm_clampIncrement_le hρ_pos.le _).trans hρ_le
          have hqStar_cl := frontier_subset_closure hqStar_fr
          have h2lip := norm_tubularProjection_sub_le hΩ hΩ_ne hym_dist
            (by rw [Metric.infDist_zero_of_mem hqStar_cl]; exact hρ₀_nn)
          have hym_eq : ym - qStar = (Z m - qStar) + (w (tGrid (m + 1)) - w (tGrid m)) := by
            dsimp only [ym]; rw [hclamp_eq m (by omega) hm2]; abel
          rw [tubularProjection_eq_self hqStar_cl, ← hZsucc_eq, hym_eq] at h2lip
          linarith [norm_add_le (Z m - qStar) (w (tGrid (m + 1)) - w (tGrid m)),
            hΔ_le m (by omega) hm2]
        have hinner_le : ⟪V (m + 1), inwardUnitNormal Ω (Z (m + 1))⟫_ℝ ≤ -(r / 4) := by
          let νm := inwardUnitNormal Ω (Z (m + 1))
          have hνm_norm : ‖νm‖ = 1 := hΩ.norm_inwardUnitNormal hqm_fr
          have hV_sp : V (m + 1) = (Z (m + 1) - qStar) - r • inwardUnitNormal Ω qStar -
              (w (tGrid (m + 1)) - w (tGrid (j₀ + 1))) := by dsimp only [V, xStar]; abel
          have ht1 : ⟪Z (m + 1) - qStar, νm⟫_ℝ ≤ (1 / 4 : ℝ) * r := by
            have hsph := inner_inwardUnitNormal_ge_neg_mul_norm_sq hΩ hqm_fr
              (frontier_subset_closure hqStar_fr)
            have hneg_in : ⟪Z (m + 1) - qStar, νm⟫_ℝ = -⟪qStar - Z (m + 1), νm⟫_ℝ := by
              rw [← neg_sub qStar, inner_neg_left]
            have hsq : ‖qStar - Z (m + 1)‖ ^ 2 ≤ 25 * r ^ 2 := by
              rw [norm_sub_rev]; nlinarith [norm_nonneg (Z (m + 1) - qStar)]
            have hC₀_pos : 0 < M / 2 + 2 / r₀ + 1 := by
              have := hΩ.radius_pos; have := hΩ.bound_pos; positivity
            nlinarith
          have ht2 : -r * ⟪inwardUnitNormal Ω qStar, νm⟫_ℝ ≤ -r + (1 / 4 : ℝ) * r := by
            have hlip := norm_inwardUnitNormal_sub_le hΩ hqStar_fr hqm_fr
            have hdiff_in : 1 - ⟪inwardUnitNormal Ω qStar, νm⟫_ℝ =
                ⟪νm - inwardUnitNormal Ω qStar, νm⟫_ℝ := by
              rw [inner_sub_left, real_inner_self_eq_norm_sq, hνm_norm, one_pow]
            have hcs : ⟪νm - inwardUnitNormal Ω qStar, νm⟫_ℝ ≤ ‖inwardUnitNormal Ω qStar - νm‖ :=
              (real_inner_le_norm _ _).trans_eq (by rw [hνm_norm, mul_one, norm_sub_rev])
            have hLn_pos : 0 < 8 * M + 4 / r₀ := by
              have := hΩ.radius_pos; have := hΩ.bound_pos; positivity
            rw [norm_sub_rev qStar] at hlip
            nlinarith [hlip.trans (mul_le_mul_of_nonneg_left hqm_qStar hLn_pos.le)]
          have habs := abs_real_inner_le_norm (w (tGrid (m + 1)) - w (tGrid (j₀ + 1))) νm
          rw [hνm_norm, mul_one] at habs
          rw [hV_sp, inner_sub_left, inner_sub_left, real_inner_smul_left]
          linarith [neg_le_of_abs_le habs, hw_j₀1 (m + 1) (by omega) hm2]
        have hVm_eq : V m = V (m + 1) - dPush m • inwardUnitNormal Ω (Z (m + 1)) :=
          eq_sub_of_add_eq' (eq_add_of_sub_eq (hV_step m hm1 hm2)).symm
        have hsq := norm_sub_sq_real (V (m + 1)) (dPush m • inwardUnitNormal Ω (Z (m + 1)))
        rw [← hVm_eq, real_inner_smul_right] at hsq
        nlinarith [sq_nonneg ‖dPush m • inwardUnitNormal Ω (Z (m + 1))‖]
    have hV_ind : ∀ m, j₀ + 1 ≤ m → m ≤ k₁ → ‖V m‖ ≤ r := by
      intro m hm1 hm2; induction m, hm1 using Nat.le_induction with
      | base => exact hV_base.le
      | succ m' hm' ih =>
        have hVm' := ih (by omega)
        have hdiss := hone_step m' hm' (by omega) hVm'
        have hd_nn := skorokhodStepPush_nonneg Ω ρ z n m' w; have hsq : ‖V m'‖ ^ 2 ≤ r ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr_pos.le]; exact hVm')
        nlinarith [norm_nonneg (V (m' + 1))]
    refine ⟨?_, fun m hm1 hm2 ↦ ?_⟩
    · have hle_sum : ∑ m ∈ Finset.Ico (j₀ + 1) k₁, (‖V (m + 1)‖ ^ 2 - ‖V m‖ ^ 2) ≤
          ∑ m ∈ Finset.Ico (j₀ + 1) k₁, (-(r / 2) * dPush m) :=
        Finset.sum_le_sum fun m hm ↦ hone_step m (Finset.mem_Ico.mp hm).1
          (Finset.mem_Ico.mp hm).2 (hV_ind m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2.le)
      rw [Finset.sum_Ico_sub (fun m ↦ ‖V m‖ ^ 2) hj₀_lt, hV_base, ← Finset.mul_sum] at hle_sum
      have htail_le : ∑ m ∈ Finset.Ico (j₀ + 1) k₁, dPush m ≤ 2 * r := by
        nlinarith [sq_nonneg ‖V k₁‖]
      have hhead_zero : ∑ m ∈ Finset.Ico k₀ j₀, dPush m = 0 := Finset.sum_eq_zero fun m hm ↦
          hbefore_zero m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2
      have hsplit_sum : ∑ j ∈ Finset.Ico k₀ k₁, dPush j =
          (∑ j ∈ Finset.Ico k₀ j₀, dPush j) + dPush j₀ + ∑ j ∈ Finset.Ico (j₀ + 1) k₁, dPush j := by
        rw [← Finset.sum_Ico_consecutive _ hj₀_ge hj₀_lt.le,
          ← Finset.sum_Ico_consecutive _ (Nat.le_succ j₀) hj₀_lt]; simp [add_assoc]
      rw [hlt_diff, hsplit_sum, hhead_zero]; linarith [hd_le_quarter j₀ hj₀_ge hj₀_lt]
    · rcases le_or_gt m j₀ with hmj₀ | hjm
      · rw [hfree_walk m hm1 hm2 fun j hj1 hj2 ↦ hbefore_zero j hj1 (hj2.trans_le hmj₀)]
        exact (hw_osc m hm1 hm2).trans (by linarith)
      · have hsp : Z m - Z k₀ = V m + r • inwardUnitNormal Ω qStar +
            (w (tGrid m) - w (tGrid (j₀ + 1))) + (qStar - Z k₀) := by dsimp only [V, xStar]; abel
        rw [hsp]
        have h1 := norm_add_le
          (V m + r • inwardUnitNormal Ω qStar + (w (tGrid m) - w (tGrid (j₀ + 1)))) (qStar - Z k₀)
        have h2 := norm_add_le (V m + r • inwardUnitNormal Ω qStar)
          (w (tGrid m) - w (tGrid (j₀ + 1)))
        linarith [norm_add_le (V m) (r • inwardUnitNormal Ω qStar),
          hV_ind m (by omega) hm2, hw_j₀1 m hm1 hm2, hnr_qStar]
private lemma dyadicInterp_eq_affine_on_Icc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (x : ℕ → V) (m : ℕ) {t : ℝ≥0}
    (ht : t ∈ Icc ((m : ℝ≥0) / (2 : ℝ≥0) ^ n) ((m + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n)) :
    (let k := Nat.floor ((2 : ℝ) ^ n * (t : ℝ));
      x k + ((2 : ℝ) ^ n * (t : ℝ) - (k : ℝ)) • (x (k + 1) - x k)) =
      x m + ((2 : ℝ) ^ n * (t : ℝ) - (m : ℝ)) • (x (m + 1) - x m) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlo : (m : ℝ) ≤ (2 : ℝ) ^ n * (t : ℝ) := by
    have h1 : (m : ℝ) / (2 : ℝ) ^ n ≤ (t : ℝ) := by exact_mod_cast ht.1
    calc (m : ℝ) = (2 : ℝ) ^ n * ((m : ℝ) / (2 : ℝ) ^ n) := by field_simp [hpow_pos.ne']
      _ ≤ (2 : ℝ) ^ n * (t : ℝ) := mul_le_mul_of_nonneg_left h1 hpow_pos.le
  have hhi : (2 : ℝ) ^ n * (t : ℝ) ≤ (m : ℝ) + 1 := by
    have h1 : (t : ℝ) ≤ ((m : ℝ) + 1) / (2 : ℝ) ^ n := by exact_mod_cast ht.2
    calc (2 : ℝ) ^ n * (t : ℝ) ≤ (2 : ℝ) ^ n * (((m : ℝ) + 1) / (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left h1 hpow_pos.le
      _ = (m : ℝ) + 1 := by field_simp [hpow_pos.ne']
  rcases lt_or_eq_of_le hhi with hlt | heq
  · have hfl : Nat.floor ((2 : ℝ) ^ n * (t : ℝ)) = m :=
      (Nat.floor_eq_iff (by positivity)).mpr ⟨hlo, by exact_mod_cast hlt⟩
    dsimp only; rw [hfl]
  · have hfl : Nat.floor ((2 : ℝ) ^ n * (t : ℝ)) = m + 1 := by
      rw [heq, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
    dsimp only; rw [hfl, heq]; push_cast; simp
private lemma continuous_dyadicInterpFun {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (x : ℕ → V) : Continuous (fun t : ℝ≥0 ↦ let k := Nat.floor ((2 : ℝ) ^ n * (t : ℝ));
      x k + ((2 : ℝ) ^ n * (t : ℝ) - (k : ℝ)) • (x (k + 1) - x k)) := by
  let f : ℝ≥0 → V := fun t ↦ let k := Nat.floor ((2 : ℝ) ^ n * (t : ℝ))
    x k + ((2 : ℝ) ^ n * (t : ℝ) - (k : ℝ)) • (x (k + 1) - x k)
  have hcont_Iic : ∀ M : ℕ, ContinuousOn f (Iic ((M : ℝ≥0) / (2 : ℝ≥0) ^ n)) := by
    intro M; induction M with
    | zero =>
      have h0 : Iic (((0 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) = {0} :=
        subset_antisymm (fun t ht ↦ mem_singleton_iff.mpr
          (nonpos_iff_eq_zero.mp (by simpa using ht))) (singleton_subset_iff.mpr (by simp))
      rw [h0]; exact continuousOn_singleton _ _
    | succ m ih =>
      have haff : ContinuousOn
          (fun t : ℝ≥0 ↦ x m + ((2 : ℝ) ^ n * (t : ℝ) - (m : ℝ)) • (x (m + 1) - x m))
          (Icc ((m : ℝ≥0) / (2 : ℝ≥0) ^ n) ((m + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n)) :=
        (continuous_const.add
          (((continuous_const.mul NNReal.continuous_coe).sub continuous_const).smul
            continuous_const)).continuousOn
      have hright := haff.congr fun t ht ↦ dyadicInterp_eq_affine_on_Icc n x m ht
      have hunion : Iic ((m : ℝ≥0) / (2 : ℝ≥0) ^ n) ∪
          Icc ((m : ℝ≥0) / (2 : ℝ≥0) ^ n) ((m + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) =
            Iic (((m + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
        ext t; simp only [mem_union, mem_Iic, mem_Icc, Nat.cast_add, Nat.cast_one]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.trans (div_le_div_of_nonneg_right le_self_add
          (by positivity))) And.right, fun h ↦ (le_total t ((m : ℝ≥0) / (2 : ℝ≥0) ^ n)).imp
            id fun hge ↦ ⟨hge, h⟩⟩
      rw [← hunion]; exact ih.union_of_isClosed hright isClosed_Iic isClosed_Icc
  rw [continuous_iff_continuousAt]; intro t; let M : ℕ := Nat.floor ((2 : ℝ) ^ n * (t : ℝ)) + 1
  have hlt : t < (M : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h1 : (2 : ℝ) ^ n * (t : ℝ) < (M : ℝ) := by
      dsimp only [M]; push_cast; exact Nat.lt_floor_add_one _
    refine NNReal.coe_lt_coe.mp ?_; push_cast
    exact (lt_div_iff₀ hpow_pos).mpr (by rw [mul_comm]; exact h1)
  exact (hcont_Iic M).continuousAt (Iic_mem_nhds hlt)
/-- Continuous piecewise-linear interpolation of `x : ℕ → V` on the level-`n` dyadic grid. -/
def skorokhodDyadicInterp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (x : ℕ → V) : C(ℝ≥0, V) :=
  ⟨fun t ↦ let k := Nat.floor ((2 : ℝ) ^ n * (t : ℝ))
    x k + ((2 : ℝ) ^ n * (t : ℝ) - (k : ℝ)) • (x (k + 1) - x k), continuous_dyadicInterpFun n x⟩
/-- Explicit pointwise formula for `skorokhodDyadicInterp`. -/
theorem skorokhodDyadicInterp_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (x : ℕ → V) (t : ℝ≥0) : skorokhodDyadicInterp n x t =
      let k := Nat.floor ((2 : ℝ) ^ n * (t : ℝ))
      x k + ((2 : ℝ) ^ n * (t : ℝ) - (k : ℝ)) • (x (k + 1) - x k) := by rfl
/-- Evaluation of `skorokhodDyadicInterp` at dyadic grid points `k / 2^n`. -/
theorem skorokhodDyadicInterp_grid {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ)
    (x : ℕ → V) (k : ℕ) : skorokhodDyadicInterp n x ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) = x k := by
  have ht : ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) ∈
      Icc ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) ((k + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) :=
    ⟨le_rfl, div_le_div_of_nonneg_right le_self_add (by positivity)⟩
  rw [skorokhodDyadicInterp_apply, dyadicInterp_eq_affine_on_Icc n x k ht]
  have hmul : (2 : ℝ) ^ n * (((k : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) = (k : ℝ) := by
    push_cast; field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]
  rw [hmul, sub_self, zero_smul, add_zero]
/-- At `t = 0`, `skorokhodDyadicInterp n x 0 = x 0`. -/
@[simp] theorem skorokhodDyadicInterp_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (x : ℕ → V) : skorokhodDyadicInterp n x 0 = x 0 := by
  simpa using skorokhodDyadicInterp_grid n x 0
/-- Distance from `skorokhodDyadicInterp n x t` to its enclosing dyadic grid values. -/
theorem norm_skorokhodDyadicInterp_sub_floor_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (x : ℕ → V) (t : ℝ≥0) : let k := Nat.floor ((2 : ℝ) ^ n * (t : ℝ))
    ‖skorokhodDyadicInterp n x t - x k‖ ≤ ‖x (k + 1) - x k‖ ∧
      ‖skorokhodDyadicInterp n x t - x (k + 1)‖ ≤ ‖x (k + 1) - x k‖ := by
  intro k
  have hθ0 : 0 ≤ (2 : ℝ) ^ n * (t : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hθ1 : (2 : ℝ) ^ n * (t : ℝ) - (k : ℝ) ≤ 1 := by
    linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ n * (t : ℝ))]
  have hgen : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ‖(x k + r • (x (k + 1) - x k)) - x k‖ ≤ ‖x (k + 1) - x k‖ ∧
        ‖(x k + r • (x (k + 1) - x k)) - x (k + 1)‖ ≤ ‖x (k + 1) - x k‖ := fun r hr0 hr1 ↦
    ⟨by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0]
        exact mul_le_of_le_one_left (norm_nonneg _) hr1,
      by rw [show (x k + r • (x (k + 1) - x k)) - x (k + 1) = (r - 1) • (x (k + 1) - x k) by
           rw [sub_smul, one_smul]; abel, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
         nlinarith [norm_nonneg (x (k + 1) - x k)]⟩
  rw [skorokhodDyadicInterp_apply]; exact hgen _ hθ0 hθ1
/-- Piecewise-linear dyadic interpolation preserves monotonicity of real sequences. -/
theorem monotone_skorokhodDyadicInterp (n : ℕ) {x : ℕ → ℝ} (hx : Monotone x) : Monotone
    (skorokhodDyadicInterp n x) := by
  intro s t hst; rw [skorokhodDyadicInterp_apply, skorokhodDyadicInterp_apply]
  let ks := Nat.floor ((2 : ℝ) ^ n * (s : ℝ)); let kt := Nat.floor ((2 : ℝ) ^ n * (t : ℝ))
  have hk_le : ks ≤ kt :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst) (by positivity))
  let θs := (2 : ℝ) ^ n * (s : ℝ) - (ks : ℝ); let θt := (2 : ℝ) ^ n * (t : ℝ) - (kt : ℝ)
  have hθs_le : θs ≤ 1 := by linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ n * (s : ℝ))]
  have hθt_nn : 0 ≤ θt := sub_nonneg.mpr (Nat.floor_le (by positivity))
  change x ks + θs * (x (ks + 1) - x ks) ≤ x kt + θt * (x (kt + 1) - x kt)
  rcases eq_or_lt_of_le hk_le with hkeq | hklt
  · have hθ_le : θs ≤ θt := by
      dsimp only [θs, θt]; rw [hkeq]
      exact sub_le_sub_right
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst) (pow_nonneg zero_le_two n)) _
    have hxdiff : 0 ≤ x (kt + 1) - x kt := sub_nonneg.mpr (hx (Nat.le_succ kt))
    rw [congrArg x hkeq, congrArg (fun j ↦ x (j + 1)) hkeq]; nlinarith
  · nlinarith [sub_nonneg.mpr (hx (Nat.le_succ ks)), sub_nonneg.mpr (hx (Nat.le_succ kt)), hx hklt]
/-- Continuous-time equicontinuity bound for piecewise-linear dyadic step-projections. -/
theorem skorokhodDyadicInterp_oscillation_le {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω)
    {ρ r δ : ℝ} (hρ_le : ρ ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹) (hr_pos : 0 < r)
    (hr_C₀ : 100 * (M / 2 + 2 / r₀ + 1) * r ≤ 1) (hr_Ln : 20 * (8 * M + 4 / r₀) * r ≤ 1)
    (hr_ρ : 4 * r ≤ ρ) (hδ_le : δ ≤ 1 / 2) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω)
    {w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    (hw_mod : ∀ u ∈ Icc (0 : ℝ≥0) (T + 1), ∀ v ∈ Icc (0 : ℝ≥0) (T + 1),
      |(u : ℝ) - (v : ℝ)| ≤ 3 * δ → ‖w u - w v‖ ≤ r / 8)
    {n : ℕ} (hn : (1 / 2 : ℝ) ^ n ≤ δ) {s t : ℝ≥0}
    (hs : s ∈ Icc (0 : ℝ≥0) T) (ht : t ∈ Icc (0 : ℝ≥0) T) (hst : |(t : ℝ) - (s : ℝ)| ≤ δ) :
    ‖skorokhodDyadicInterp n (fun k ↦ skorokhodStepState Ω ρ z n k w) t -
        skorokhodDyadicInterp n (fun k ↦ skorokhodStepState Ω ρ z n k w) s‖ ≤ 8 * r ∧
      |skorokhodDyadicInterp n (fun k ↦ skorokhodStepLocalTime Ω ρ z n k w) t -
        skorokhodDyadicInterp n (fun k ↦ skorokhodStepLocalTime Ω ρ z n k w) s| ≤ 3 * r := by
  wlog hle : s ≤ t generalizing s t
  · push Not at hle
    have hsymm := this ht hs (by rw [abs_sub_comm]; exact hst) hle.le
    rwa [norm_sub_rev, abs_sub_comm]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hρ_nn : 0 ≤ ρ := by linarith
  have hmesh_le : 1 / (2 : ℝ) ^ n ≤ δ := by simpa only [one_div, inv_pow] using hn
  let k₀ : ℕ := Nat.floor ((2 : ℝ) ^ n * (s : ℝ)); let kt : ℕ := Nat.floor ((2 : ℝ) ^ n * (t : ℝ))
  let k₁ : ℕ := kt + 1; have hk₀_kt : k₀ ≤ kt :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hle) hpow_pos.le)
  have ht_k₀_le : (((k₀ : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) ≤ (s : ℝ) := by
    push_cast; exact (div_le_iff₀ hpow_pos).mpr
      (by linarith [Nat.floor_le (show 0 ≤ (2 : ℝ) ^ n * (s : ℝ) by positivity)])
  have ht_k₁_le_t : (((k₁ : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) ≤ (t : ℝ) + δ := by
    have h1 : (kt : ℝ) ≤ (2 : ℝ) ^ n * (t : ℝ) := Nat.floor_le (by positivity)
    dsimp only [k₁]; push_cast
    exact (div_le_iff₀ hpow_pos).mpr (by nlinarith [(div_le_iff₀ hpow_pos).mp hmesh_le])
  have hw_osc : ∀ j, k₀ ≤ j → j ≤ k₁ →
      ‖w ((j : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((k₀ : ℝ≥0) / (2 : ℝ≥0) ^ n)‖ ≤ r / 8 :=
    fun j hj0 hj1 ↦ by
      have hj_le_k₁ : (((j : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) ≤
          (((k₁ : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj1) (by positivity))
      have hj_ge_k₀ : (((k₀ : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) ≤
          (((j : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj0) (by positivity))
      have hk₀_ge : (s : ℝ) - δ ≤ (((k₀ : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) := by
        have h1 : (2 : ℝ) ^ n * (s : ℝ) - 1 ≤ (k₀ : ℝ) := by
          linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ n * (s : ℝ))]
        have h2 : (s : ℝ) - 1 / (2 : ℝ) ^ n ≤ (k₀ : ℝ) / (2 : ℝ) ^ n := by
          rw [show (s : ℝ) - 1 / (2 : ℝ) ^ n =
            ((2 : ℝ) ^ n * (s : ℝ) - 1) / (2 : ℝ) ^ n by field_simp [hpow_pos.ne']]
          exact div_le_div_of_nonneg_right h1 hpow_pos.le
        push_cast; linarith
      have hj_mem : ((j : ℝ≥0) / (2 : ℝ≥0) ^ n) ∈ Icc (0 : ℝ≥0) (T + 1) := ⟨zero_le, by
          have ht_le : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht.2
          exact_mod_cast (by linarith : (((j : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) ≤ (T : ℝ) + 1)⟩
      have hk₀_mem : ((k₀ : ℝ≥0) / (2 : ℝ≥0) ^ n) ∈ Icc (0 : ℝ≥0) (T + 1) := ⟨zero_le, by
          have hs_le : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hs.2
          exact_mod_cast (by linarith : (((k₀ : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) ≤ (T : ℝ) + 1)⟩
      refine hw_mod _ hj_mem _ hk₀_mem ?_
      rw [abs_of_nonneg (by linarith)]; linarith [(le_abs_self ((t : ℝ) - (s : ℝ))).trans hst]
  obtain ⟨hL_osc, hZ_osc⟩ := skorokhodStep_oscillation_le hΩ hρ_le hr_pos hr_C₀ hr_Ln hr_ρ hz
    (Nat.le_succ_of_le hk₀_kt) hw_osc
  refine ⟨?_, ?_⟩
  · let xZ := fun k ↦ skorokhodStepState Ω ρ z n k w
    have hZ_s_fl := (norm_skorokhodDyadicInterp_sub_floor_le n xZ s).1
    have hZ_t_fl := (norm_skorokhodDyadicInterp_sub_floor_le n xZ t).1
    have hb2 : ‖xZ kt - xZ k₀‖ ≤ 4 * r := hZ_osc kt hk₀_kt (Nat.le_succ kt)
    have hstep_half : ∀ m, k₀ ≤ m → m ≤ kt → ‖xZ (m + 1) - xZ m‖ ≤ r / 2 := fun m hm0 hm1 ↦ by
      have hw_m : ‖w ((m + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((m : ℝ≥0) / (2 : ℝ≥0) ^ n)‖ ≤ r / 4 := by
        rw [show ((m + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) =
          (((m + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) by push_cast; rfl]
        have h := norm_sub_le
          (w (((m + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((k₀ : ℝ≥0) / (2 : ℝ≥0) ^ n))
          (w ((m : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((k₀ : ℝ≥0) / (2 : ℝ≥0) ^ n))
        rw [sub_sub_sub_cancel_right] at h
        linarith [hw_osc (m + 1) (by omega) (by omega), hw_osc m hm0 (by omega)]
      exact (norm_skorokhodStepState_succ_sub_le hΩ hρ_nn hρ_le hz n m w).trans (by linarith)
    have hb1 := hstep_half k₀ le_rfl hk₀_kt; have hb_kt := hstep_half kt hk₀_kt le_rfl
    have htri1 := norm_sub_le (skorokhodDyadicInterp n xZ t - xZ k₀)
      (skorokhodDyadicInterp n xZ s - xZ k₀)
    have htri2 := norm_add_le (skorokhodDyadicInterp n xZ t - xZ kt) (xZ kt - xZ k₀)
    rw [sub_sub_sub_cancel_right] at htri1; rw [sub_add_sub_cancel] at htri2
    change ‖skorokhodDyadicInterp n xZ t - skorokhodDyadicInterp n xZ s‖ ≤ 8 * r; linarith
  · let xL := fun k ↦ skorokhodStepLocalTime Ω ρ z n k w
    have hL_mono := monotone_skorokhodDyadicInterp n (monotone_nat_of_le_succ fun k ↦ by
      change skorokhodStepLocalTime Ω ρ z n k w ≤ skorokhodStepLocalTime Ω ρ z n (k + 1) w
      rw [skorokhodStepLocalTime_succ]; linarith [skorokhodStepPush_nonneg Ω ρ z n k w])
    have hs_ge : (k₀ : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ s := NNReal.coe_le_coe.mp ht_k₀_le
    have ht_le : t ≤ (k₁ : ℝ≥0) / (2 : ℝ≥0) ^ n := by
      have h1 : (2 : ℝ) ^ n * (t : ℝ) ≤ (k₁ : ℝ) := by
        dsimp only [k₁, kt]; push_cast; exact (Nat.lt_floor_add_one _).le
      exact NNReal.coe_le_coe.mp (by push_cast; exact (le_div_iff₀ hpow_pos).mpr (by linarith))
    rw [abs_of_nonneg (sub_nonneg.mpr (hL_mono hle))]
    calc skorokhodDyadicInterp n xL t - skorokhodDyadicInterp n xL s
        ≤ skorokhodDyadicInterp n xL ((k₁ : ℝ≥0) / (2 : ℝ≥0) ^ n) -
            skorokhodDyadicInterp n xL ((k₀ : ℝ≥0) / (2 : ℝ≥0) ^ n) :=
          sub_le_sub (hL_mono ht_le) (hL_mono hs_ge)
      _ = xL k₁ - xL k₀ := by rw [skorokhodDyadicInterp_grid, skorokhodDyadicInterp_grid]
      _ ≤ 3 * r := hL_osc
private lemma subset_Icc_nat_of_isCompact_step {K : Set ℝ≥0} (hK : IsCompact K) : ∃ N : ℕ, K ⊆ Icc
    (0 : ℝ≥0) N := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall 0; obtain ⟨N, hN⟩ := exists_nat_ge B
  refine ⟨N, fun t ht ↦ ⟨zero_le, ?_⟩⟩
  have h1 : dist t 0 ≤ B := hB ht
  rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg] at h1
  exact_mod_cast h1.trans hN
private lemma exists_subseq_tendsto_on_Icc_step {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (F : ℕ → C(ℝ≥0, Y)) (T : ℝ≥0)
    (hbdd : ∃ (y₀ : Y) (R : ℝ), ∀ m, ∀ t ∈ Icc (0 : ℝ≥0) T, F m t ∈ closedBall y₀ R)
    (hequi : ∀ ε > 0, ∃ δ > 0, ∀ m, ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
      dist s t < δ → dist (F m s) (F m t) < ε) :
    ∃ (g : C(Icc (0 : ℝ≥0) T, Y)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ (F (φ k)).restrict (Icc (0 : ℝ≥0) T)) atTop (𝓝 g) := by
  obtain ⟨y₀, R, hR⟩ := hbdd
  let B : ℕ → (Icc (0 : ℝ≥0) T →ᵇ Y) := fun m ↦
    BoundedContinuousFunction.mkOfCompact ((F m).restrict (Icc (0 : ℝ≥0) T))
  have hin_s : ∀ f ∈ range B, ∀ x : Icc (0 : ℝ≥0) T, f x ∈ closedBall y₀ R := by
    rintro _ ⟨m, rfl⟩ ⟨t, ht⟩; exact hR m t ht
  have hH : Equicontinuous (fun f : range B ↦ (f.1 : Icc (0 : ℝ≥0) T → Y)) := by
    intro ⟨t₀, ht₀⟩; rw [Metric.equicontinuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hequi ε hε
    exact ⟨δ, hδ_pos, fun ⟨t, ht⟩ hdist ⟨_, ⟨m, rfl⟩⟩ ↦
      hδ m t₀ ht₀ t ht (by simpa [Subtype.dist_eq, dist_comm] using hdist)⟩
  obtain ⟨gB, _, φ, hφ, hlimB⟩ := (BoundedContinuousFunction.arzela_ascoli (closedBall y₀ R)
    (isCompact_closedBall y₀ R) (range B) (fun f x hf ↦ hin_s f hf x) hH).tendsto_subseq
    fun m ↦ subset_closure (mem_range_self m)
  let iso := ContinuousMap.isometryEquivBoundedOfCompact (Icc (0 : ℝ≥0) T) Y
  exact ⟨iso.symm gB, φ, hφ, ((iso.symm.continuous.tendsto gB).comp hlimB).congr fun _ ↦ rfl⟩
private lemma exists_subseq_tendsto_compactOpen_step {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (F : ℕ → C(ℝ≥0, Y))
    (hbdd : ∀ N : ℕ, ∃ (y₀ : Y) (R : ℝ), ∀ m, ∀ t ∈ Icc (0 : ℝ≥0) N, F m t ∈ closedBall y₀ R)
    (hequi : ∀ (N : ℕ), ∀ ε > 0, ∃ δ > 0, ∀ m, ∀ s ∈ Icc (0 : ℝ≥0) N, ∀ t ∈ Icc (0 : ℝ≥0) N,
      dist s t < δ → dist (F m s) (F m t) < ε) :
    ∃ (f : C(ℝ≥0, Y)) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 f) := by
  have hstep : ∀ (N : ℕ) (ψ : ℕ → ℕ), StrictMono ψ → ∃ χ : ℕ → ℕ, StrictMono χ ∧
      ∃ g : C(Icc (0 : ℝ≥0) N, Y),
        Tendsto (fun k ↦ (F (ψ (χ k))).restrict (Icc (0 : ℝ≥0) N)) atTop (𝓝 g) := fun N ψ _ ↦ by
    obtain ⟨g, χ, hχ, hlim⟩ := exists_subseq_tendsto_on_Icc_step (F ∘ ψ) (N : ℝ≥0)
      (let ⟨y₀, R, hR⟩ := hbdd N; ⟨y₀, R, fun k t ht ↦ hR (ψ k) t ht⟩)
      (fun ε hε ↦ let ⟨δ, hδ, h⟩ := hequi N ε hε; ⟨δ, hδ, fun k ↦ h (ψ k)⟩)
    exact ⟨χ, hχ, g, hlim⟩
  classical
  let nextSub : ℕ → (ℕ → ℕ) → (ℕ → ℕ) := fun N ψ ↦
    if h : StrictMono ψ then Classical.choose (hstep N ψ h) else id
  let chain : ℕ → (ℕ → ℕ) := Nat.rec id (fun N ψ ↦ ψ ∘ nextSub N ψ)
  have hchain_mono : ∀ N : ℕ, StrictMono (chain N) := fun N ↦ by
    induction N with
    | zero => exact strictMono_id
    | succ N' ih =>
      refine ih.comp ?_; dsimp only [nextSub]; rw [dite_eq_left ih]
      exact (Classical.choose_spec (hstep N' (chain N') ih)).1
  have hnext : ∀ n : ℕ, StrictMono (nextSub n (chain n)) := fun n ↦ by
    dsimp only [nextSub]; rw [dite_eq_left (hchain_mono n)]
    exact (Classical.choose_spec (hstep n (chain n) (hchain_mono n))).1
  have hchain_conv : ∀ N : ℕ, ∃ g : C(Icc (0 : ℝ≥0) N, Y),
      Tendsto (fun k ↦ (F (chain (N + 1) k)).restrict (Icc (0 : ℝ≥0) N)) atTop (𝓝 g) := fun N ↦ by
    have ih := hchain_mono N
    have heq : chain (N + 1) = chain N ∘ Classical.choose (hstep N (chain N) ih) := by
      change chain N ∘ nextSub N (chain N) = _; dsimp only [nextSub]; rw [dite_eq_left ih]
    rw [heq]; exact (Classical.choose_spec (hstep N (chain N) ih)).2
  let diag : ℕ → ℕ := fun k ↦ chain k k
  have hdiag_mono : StrictMono diag := strictMono_nat_of_lt_succ fun k ↦
    hchain_mono k ((Nat.lt_succ_self k).trans_le ((hnext k).id_le (k + 1)))
  have htail_factor : ∀ N j : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ chain (N + j) = chain N ∘ τ := by
    intro N j; induction j with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ j' ih =>
      obtain ⟨τ, hτ, heq⟩ := ih
      refine ⟨τ ∘ nextSub (N + j') (chain (N + j')), hτ.comp (hnext (N + j')), ?_⟩
      change chain (N + j') ∘ nextSub (N + j') (chain (N + j')) = _; rw [heq]; rfl
  have hdiag_Icc : ∀ N : ℕ, ∃ g : C(Icc (0 : ℝ≥0) N, Y),
      Tendsto (fun k ↦ (F (diag k)).restrict (Icc (0 : ℝ≥0) N)) atTop (𝓝 g) := fun N ↦ by
    obtain ⟨g, hg⟩ := hchain_conv N; refine ⟨g, (tendsto_add_atTop_iff_nat (N + 1)).mp ?_⟩
    let idx : ℕ → ℕ := fun j ↦ Classical.choose (htail_factor (N + 1) j) (j + (N + 1))
    have hidx_eq : ∀ j, diag (j + (N + 1)) = chain (N + 1) (idx j) := fun j ↦ by
      dsimp only [diag, idx]; rw [add_comm j (N + 1)]
      exact congrFun (Classical.choose_spec (htail_factor (N + 1) j)).2 ((N + 1) + j)
    have hidx_top : Tendsto idx atTop atTop := tendsto_atTop_mono
      (fun j ↦ (Nat.le_add_right j (N + 1)).trans
        ((Classical.choose_spec (htail_factor (N + 1) j)).1.id_le _)) tendsto_id
    exact (hg.comp hidx_top).congr fun j ↦ by simp [hidx_eq j]
  obtain ⟨f, hf⟩ := (ContinuousMap.exists_tendsto_compactOpen_iff_forall (F ∘ diag)).mpr fun K hK ↦
    let ⟨N, hsub⟩ := subset_Icc_nat_of_isCompact_step hK; let ⟨g, hg⟩ := hdiag_Icc N
    let incl : C(K, Icc (0 : ℝ≥0) N) := ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
    ⟨g.comp incl, ((ContinuousMap.continuous_precomp incl).tendsto g).comp hg⟩
  exact ⟨f, diag, hdiag_mono, hf⟩
private lemma bdd_of_equicontinuous_on_Icc_step {Y : Type*} [PseudoMetricSpace Y]
    (F : ℕ → C(ℝ≥0, Y)) (N : ℕ) {y₀ : Y} {R₀ : ℝ} (h0 : ∀ m, dist (F m 0) y₀ ≤ R₀)
    {δ : ℝ} (hδ_pos : 0 < δ) (hequi : ∀ m, ∀ s ∈ Icc (0 : ℝ≥0) N, ∀ t ∈ Icc (0 : ℝ≥0) N,
      dist s t < δ → dist (F m s) (F m t) < 1) :
    ∃ R : ℝ, ∀ m, ∀ t ∈ Icc (0 : ℝ≥0) N, F m t ∈ closedBall y₀ R := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / δ); let K : ℕ := max K₀ 1
  have hK_pos : (0 : ℝ) < K := by positivity
  have hstep : 1 / (K : ℝ) < δ := (div_lt_iff₀ hK_pos).mpr <| by
    have hgt : 1 / δ < (K : ℝ) := hK₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    nlinarith [(div_lt_iff₀ hδ_pos).mp hgt]
  have hind : ∀ (j m : ℕ), ∀ t ∈ Icc (0 : ℝ≥0) N, (t : ℝ) ≤ (j : ℝ) / K →
      dist (F m t) y₀ ≤ R₀ + (j : ℝ) := by
    intro j; induction j with
    | zero =>
      intro m t _ ht; rw [Nat.cast_zero, zero_div] at ht
      simpa [nonpos_iff_eq_zero.mp (NNReal.coe_le_coe.mp ht)] using h0 m
    | succ j' ih =>
      intro m t ht hle; rcases le_or_gt (t : ℝ) ((j' : ℝ) / K) with h1 | h1
      · push_cast; linarith [ih m t ht h1]
      · let s : ℝ≥0 := Real.toNNReal ((j' : ℝ) / K)
        have hs_coe : (s : ℝ) = (j' : ℝ) / K := Real.coe_toNNReal _ (by positivity)
        have hs_mem : s ∈ Icc (0 : ℝ≥0) N :=
          ⟨zero_le, (NNReal.coe_le_coe.mp (hs_coe ▸ h1.le)).trans ht.2⟩
        have hd : dist s t < δ := by
          rw [dist_comm, NNReal.dist_eq, hs_coe, abs_of_nonneg (by linarith)]
          have hsub_le : (t : ℝ) - (j' : ℝ) / K ≤ 1 / K := by
            push_cast at hle; rw [add_div] at hle; linarith
          exact hsub_le.trans_lt hstep
        have hdF := hequi m s hs_mem t ht hd; push_cast
        exact (dist_triangle _ (F m s) y₀).trans
          (by rw [dist_comm (F m t)]; linarith [ih m s hs_mem (by rw [hs_coe])])
  exact ⟨R₀ + ((N * K : ℕ) : ℝ), fun m t ht ↦ mem_closedBall.mpr <| hind (N * K) m t ht <| by
    push_cast; rw [mul_div_cancel_right₀ _ hK_pos.ne']; exact_mod_cast ht.2⟩
/-- Arzelà–Ascoli precompactness of dyadic step-projection interpolations along subsequences. -/
theorem exists_subseq_tendsto_skorokhodDyadicInterp {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ (4 * (M / 2 + 2 / r₀ + 1))⁻¹)
    {zSeq : ℕ → EuclideanSpace ℝ (Fin d)} (hzSeq : ∀ m, zSeq m ∈ closure Ω)
    {z : EuclideanSpace ℝ (Fin d)} (hz_lim : Tendsto zSeq atTop (𝓝 z))
    {wSeq : ℕ → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} {w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hw_lim : Tendsto wSeq atTop (𝓝 w)) {nSeq : ℕ → ℕ} (hnSeq : Tendsto nSeq atTop atTop)
    (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) :
    ∃ (Z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (L : C(ℝ≥0, ℝ)) (χ : ℕ → ℕ),
      Tendsto (ψ ∘ χ) atTop atTop ∧ (∀ t : ℝ≥0, Z t ∈ closure Ω) ∧ L 0 = 0 ∧ Monotone L ∧
      Tendsto (fun m ↦ skorokhodDyadicInterp (nSeq (ψ (χ m)))
        (fun k ↦ skorokhodStepState Ω ρ (zSeq (ψ (χ m))) (nSeq (ψ (χ m))) k
          (wSeq (ψ (χ m))))) atTop (𝓝 Z) ∧
      Tendsto (fun m ↦ skorokhodDyadicInterp (nSeq (ψ (χ m)))
        (fun k ↦ skorokhodStepLocalTime Ω ρ (zSeq (ψ (χ m))) (nSeq (ψ (χ m))) k
          (wSeq (ψ (χ m))))) atTop (𝓝 L) ∧
      ∀ (T : ℝ≥0) {η : ℝ}, 0 < η → ∀ᶠ m in atTop,
        (1 / 2 : ℝ) ^ nSeq (ψ (χ m)) < 1 ∧
        ∀ u ∈ Icc (0 : ℝ≥0) (T + 2), ∀ v ∈ Icc (0 : ℝ≥0) (T + 2),
          |(u : ℝ) - (v : ℝ)| ≤ (1 / 2 : ℝ) ^ nSeq (ψ (χ m)) →
            ‖wSeq (ψ (χ m)) u - wSeq (ψ (χ m)) v‖ < η := by
  let C₀ : ℝ := M / 2 + 2 / r₀ + 1; let Ln : ℝ := 8 * M + 4 / r₀
  have hC₀_pos : 0 < C₀ := by have := hΩ.radius_pos; have := hΩ.bound_pos; positivity
  have hLn_pos : 0 < Ln := by have := hΩ.radius_pos; have := hΩ.bound_pos; positivity
  let rStar : ℝ := min (100 * C₀)⁻¹ (min (20 * Ln)⁻¹ (ρ / 4))
  have hrStar_pos : 0 < rStar := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let ZSeq : ℕ → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := fun m ↦
    skorokhodDyadicInterp (nSeq m) (fun k ↦ skorokhodStepState Ω ρ (zSeq m) (nSeq m) k (wSeq m))
  let LSeq : ℕ → C(ℝ≥0, ℝ) := fun m ↦
    skorokhodDyadicInterp (nSeq m) (fun k ↦ skorokhodStepLocalTime Ω ρ (zSeq m) (nSeq m) k (wSeq m))
  have hw_unif : ∀ T : ℝ≥0, TendstoUniformlyOn (fun m u ↦ wSeq m u) w atTop (Icc (0 : ℝ≥0) T) :=
    fun T ↦ by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp (ContinuousMap.tendsto_compactOpen_restrict hw_lim
        (Icc (0 : ℝ≥0) T)) ε hε] with m hm u hu
      rw [dist_comm]; exact (ContinuousMap.dist_lt_iff hε).mp hm ⟨u, hu⟩
  have hfin_equi : ∀ (N K : ℕ) {ε : ℝ}, 0 < ε → ∃ δ₂ > 0, ∀ m < K,
      ∀ s ∈ Icc (0 : ℝ≥0) N, ∀ t ∈ Icc (0 : ℝ≥0) N, dist s t < δ₂ →
        dist (ZSeq m s) (ZSeq m t) < ε ∧ dist (LSeq m s) (LSeq m t) < ε := by
    intro N K ε hε; induction K with
    | zero => exact ⟨1, zero_lt_one, fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨δ₂', hδ₂'_pos, hprev⟩ := ih
      obtain ⟨δZ, hδZ_pos, hδZ⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous (ZSeq m).continuous.continuousOn) ε hε
      obtain ⟨δL, hδL_pos, hδL⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous (LSeq m).continuous.continuousOn) ε hε
      refine ⟨min δ₂' (min δZ δL), lt_min hδ₂'_pos (lt_min hδZ_pos hδL_pos),
        fun j hj s hs t ht hst ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hprev j hlt s hs t ht (hst.trans_le (min_le_left _ _))
      · exact ⟨hδZ s hs t ht (hst.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
          hδL s hs t ht (hst.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hequi_both : ∀ (N : ℕ) {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ m,
      ∀ s ∈ Icc (0 : ℝ≥0) N, ∀ t ∈ Icc (0 : ℝ≥0) N, dist s t < δ →
        dist (ZSeq m s) (ZSeq m t) < ε ∧ dist (LSeq m s) (LSeq m t) < ε := fun N {ε} hε ↦ by
    let r : ℝ := min rStar (ε / 16); have hr_pos : 0 < r := lt_min hrStar_pos (by positivity)
    have hr_le : r ≤ rStar := min_le_left _ _; have hr_C₀ : 100 * C₀ * r ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hr_le.trans (min_le_left _ _)) (by positivity)).trans_eq
        (mul_inv_cancel₀ (by positivity))
    have hr_Ln : 20 * Ln * r ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hr_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
    have hr_ρ : 4 * r ≤ ρ := by linarith [hr_le.trans ((min_le_right _ _).trans (min_le_right _ _))]
    obtain ⟨δw, hδw_pos, hδw⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) ((N : ℝ≥0) + 1))
        w.continuous.continuousOn) (r / 16) (by positivity)
    let δ₁ : ℝ := min (1 / 2) (δw / 4)
    have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (by positivity)
    have hpow_lim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ nSeq m) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).comp hnSeq
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((hpow_lim.eventually (gt_mem_nhds hδ₁_pos)).and
      (Metric.tendstoUniformlyOn_iff.mp (hw_unif ((N : ℝ≥0) + 1)) (r / 32) (by positivity)))
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hfin_equi N M₀ hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun m s hs t ht hst ↦ ?_⟩
    rcases lt_or_ge m M₀ with hlt | hge
    · exact hδ₂ m hlt s hs t ht (hst.trans_le (min_le_right _ _))
    · obtain ⟨hpow_m, hw_m⟩ := hM₀ m hge
      have hw_mod_m : ∀ u ∈ Icc (0 : ℝ≥0) ((N : ℝ≥0) + 1), ∀ v ∈ Icc (0 : ℝ≥0) ((N : ℝ≥0) + 1),
          |(u : ℝ) - (v : ℝ)| ≤ 3 * δ₁ → ‖wSeq m u - wSeq m v‖ ≤ r / 8 := fun u hu v hv huv ↦ by
        have hd : dist u v < δw := by rw [NNReal.dist_eq]; linarith [min_le_right (1 / 2) (δw / 4)]
        have h1 : ‖wSeq m u - w u‖ < r / 32 := by rw [← dist_eq_norm, dist_comm]; exact hw_m u hu
        have h2 : ‖w u - w v‖ < r / 16 := by rw [← dist_eq_norm]; exact hδw u hu v hv hd
        have h3 : ‖w v - wSeq m v‖ < r / 32 := by rw [← dist_eq_norm]; exact hw_m v hv
        have ht1 := norm_add_le (wSeq m u - w u) (w u - wSeq m v)
        have ht2 := norm_add_le (w u - w v) (w v - wSeq m v)
        rw [sub_add_sub_cancel] at ht1 ht2; linarith
      have hst' : |(t : ℝ) - (s : ℝ)| ≤ δ₁ := by
        rw [abs_sub_comm]; exact (NNReal.dist_eq s t ▸ hst.trans_le (min_le_left _ _)).le
      obtain ⟨hZ_le, hL_le⟩ := skorokhodDyadicInterp_oscillation_le hΩ hρ_le hr_pos hr_C₀ hr_Ln
        hr_ρ (min_le_left _ _) (hzSeq m) hw_mod_m hpow_m.le hs ht hst'
      have hr_ε : r ≤ ε / 16 := min_le_right _ _
      rw [dist_comm (ZSeq m s), dist_eq_norm, dist_comm (LSeq m s), Real.dist_eq]
      exact ⟨by linarith, by linarith⟩
  obtain ⟨Rz₀, hRz₀⟩ := (Metric.isBounded_range_of_tendsto zSeq hz_lim).subset_closedBall z
  have hbdd_Z : ∀ N : ℕ, ∃ R : ℝ, ∀ m, ∀ t ∈ Icc (0 : ℝ≥0) N, ZSeq m t ∈ closedBall z R :=
    fun N ↦ let ⟨δ, hδ_pos, hδ⟩ := hequi_both N zero_lt_one
      bdd_of_equicontinuous_on_Icc_step ZSeq N (R₀ := Rz₀)
        (fun m ↦ by simpa [ZSeq] using mem_closedBall.mp (hRz₀ (mem_range_self m)))
        hδ_pos fun m s hs t ht hd ↦ (hδ m s hs t ht hd).1
  have hbdd_L : ∀ N : ℕ, ∃ R : ℝ, ∀ m, ∀ t ∈ Icc (0 : ℝ≥0) N, LSeq m t ∈ closedBall 0 R :=
    fun N ↦ let ⟨δ, hδ_pos, hδ⟩ := hequi_both N zero_lt_one
      bdd_of_equicontinuous_on_Icc_step LSeq N (R₀ := 0)
        (fun m ↦ by simp [LSeq]) hδ_pos fun m s hs t ht hd ↦ (hδ m s hs t ht hd).2
  obtain ⟨Z, χ₁, hχ₁, hZ_lim⟩ := exists_subseq_tendsto_compactOpen_step (ZSeq ∘ ψ)
    (fun N ↦ let ⟨R, hR⟩ := hbdd_Z N; ⟨z, R, fun m t ht ↦ hR (ψ m) t ht⟩)
    (fun N ε hε ↦ let ⟨δ, hδ, h⟩ := hequi_both N hε
      ⟨δ, hδ, fun m s hs t ht hd ↦ (h (ψ m) s hs t ht hd).1⟩)
  obtain ⟨L, χ₂, hχ₂, hL_lim⟩ := exists_subseq_tendsto_compactOpen_step (LSeq ∘ ψ ∘ χ₁)
    (fun N ↦ let ⟨R, hR⟩ := hbdd_L N; ⟨0, R, fun m t ht ↦ hR (ψ (χ₁ m)) t ht⟩)
    (fun N ε hε ↦ let ⟨δ, hδ, h⟩ := hequi_both N hε
      ⟨δ, hδ, fun m s hs t ht hd ↦ (h (ψ (χ₁ m)) s hs t ht hd).2⟩)
  let φ : ℕ → ℕ := ψ ∘ χ₁ ∘ χ₂
  have hφ_top : Tendsto φ atTop atTop := hψ.comp (hχ₁.comp hχ₂).tendsto_atTop
  have hZφ : Tendsto (ZSeq ∘ φ) atTop (𝓝 Z) := hZ_lim.comp hχ₂.tendsto_atTop
  have hLφ : Tendsto (LSeq ∘ φ) atTop (𝓝 L) := hL_lim
  have hZφ_pt : ∀ t, Tendsto (fun m ↦ ZSeq (φ m) t) atTop (𝓝 (Z t)) :=
    fun t ↦ ((continuous_eval_const t).tendsto Z).comp hZφ
  have hLφ_pt : ∀ t, Tendsto (fun m ↦ LSeq (φ m) t) atTop (𝓝 (L t)) :=
    fun t ↦ ((continuous_eval_const t).tendsto L).comp hLφ
  have hpow_φ_lim : Tendsto (fun m ↦ (1 / 2 : ℝ) ^ nSeq (φ m)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (hnSeq.comp hφ_top)
  have hw_step_ev : ∀ (T : ℝ≥0) {η : ℝ}, 0 < η → ∀ᶠ m in atTop,
      (1 / 2 : ℝ) ^ nSeq (φ m) < 1 ∧ ∀ u ∈ Icc (0 : ℝ≥0) (T + 2), ∀ v ∈ Icc (0 : ℝ≥0) (T + 2),
        |(u : ℝ) - (v : ℝ)| ≤ (1 / 2 : ℝ) ^ nSeq (φ m) → ‖wSeq (φ m) u - wSeq (φ m) v‖ < η :=
    fun T {η} hη ↦ by
      obtain ⟨δw, hδw_pos, hδw⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) (T + 2))
          w.continuous.continuousOn) (η / 2) (half_pos hη)
      filter_upwards [hpow_φ_lim.eventually (gt_mem_nhds (lt_min hδw_pos zero_lt_one)),
        hφ_top.eventually (Metric.tendstoUniformlyOn_iff.mp (hw_unif (T + 2)) (η / 4)
          (by positivity))] with m hm hw_m
      refine ⟨hm.trans_le (min_le_right _ _), fun u hu v hv huv ↦ ?_⟩
      have h1 : ‖wSeq (φ m) u - w u‖ < η / 4 := by rw [← dist_eq_norm, dist_comm]; exact hw_m u hu
      have h2 : ‖w u - w v‖ < η / 2 := dist_eq_norm (w u) (w v) ▸
        hδw u hu v hv (NNReal.dist_eq u v ▸ huv.trans_lt (hm.trans_le (min_le_left _ _)))
      have h3 : ‖w v - wSeq (φ m) v‖ < η / 4 := by rw [← dist_eq_norm]; exact hw_m v hv
      have ht1 := norm_add_le (wSeq (φ m) u - w u) (w u - wSeq (φ m) v)
      have ht2 := norm_add_le (w u - w v) (w v - wSeq (φ m) v)
      rw [sub_add_sub_cancel] at ht1 ht2; linarith
  have hZ_cl : ∀ t : ℝ≥0, Z t ∈ closure Ω := fun t ↦ by
    have hfl_lim : Tendsto (fun m ↦ skorokhodStepState Ω ρ (zSeq (φ m)) (nSeq (φ m))
        (Nat.floor ((2 : ℝ) ^ nSeq (φ m) * (t : ℝ))) (wSeq (φ m))) atTop (𝓝 (Z t)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
        (((hZφ_pt t).eventually (Metric.ball_mem_nhds (Z t) (half_pos hε))).and
          (hw_step_ev t (by positivity : 0 < ε / 4)))
      refine ⟨M₀, fun m hm ↦ ?_⟩; obtain ⟨hm1, hpow1, hm2⟩ := hM₀ m hm
      let n := nSeq (φ m); let k := Nat.floor ((2 : ℝ) ^ n * (t : ℝ))
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have htk_r : (k : ℝ) / (2 : ℝ) ^ n ≤ (t : ℝ) := (div_le_iff₀ hpow_pos).mpr
        (by linarith [Nat.floor_le (show 0 ≤ (2 : ℝ) ^ n * (t : ℝ) by positivity)])
      have hstep_le : (1 : ℝ) / (2 : ℝ) ^ n ≤ 1 := by simpa only [one_div, inv_pow] using hpow1.le
      have htk1_mem : ((k + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n) ∈ Icc (0 : ℝ≥0) (t + 2) :=
        ⟨zero_le, NNReal.coe_le_coe.mp (by push_cast; rw [add_div]; linarith :
          (((k + 1 : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) ≤ ((t + 2 : ℝ≥0) : ℝ))⟩
      have htk_mem : ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) ∈ Icc (0 : ℝ≥0) (t + 2) :=
        ⟨zero_le, (NNReal.coe_le_coe.mp (by push_cast; exact htk_r)).trans le_self_add⟩
      have hΔ_lt := hm2 _ htk1_mem _ htk_mem (by
        push_cast; rw [add_div, add_sub_cancel_left, abs_of_nonneg (by positivity), one_div_pow])
      have hfl_dist : dist (skorokhodStepState Ω ρ (zSeq (φ m)) n k (wSeq (φ m)))
          (ZSeq (φ m) t) ≤ ε / 2 := by
        rw [dist_comm, dist_eq_norm]
        exact ((norm_skorokhodDyadicInterp_sub_floor_le n _ t).1.trans
          (norm_skorokhodStepState_succ_sub_le hΩ hρ_pos.le hρ_le (hzSeq (φ m)) n k
            (wSeq (φ m)))).trans (by linarith [hΔ_lt.le])
      exact (dist_triangle _ (ZSeq (φ m) t) (Z t)).trans_lt (by linarith [mem_ball.mp hm1])
    exact isClosed_closure.mem_of_tendsto hfl_lim (Eventually.of_forall fun m ↦
      skorokhodStepState_mem_closure ρ (hzSeq (φ m)) (nSeq (φ m)) _ (wSeq (φ m)))
  have hLSeq_mono : ∀ m, Monotone (LSeq (φ m)) := fun m ↦ monotone_skorokhodDyadicInterp _
    (monotone_nat_of_le_succ fun k ↦ by
      rw [skorokhodStepLocalTime_succ]
      linarith [skorokhodStepPush_nonneg Ω ρ (zSeq (φ m)) (nSeq (φ m)) k (wSeq (φ m))])
  have hL0 : L 0 = 0 := tendsto_nhds_unique (hLφ_pt 0)
    (by simp only [LSeq, skorokhodDyadicInterp_zero, skorokhodStepLocalTime_zero]
        exact tendsto_const_nhds)
  have hL_mono : Monotone L := fun s t hst ↦
    le_of_tendsto_of_tendsto (hLφ_pt s) (hLφ_pt t) (Eventually.of_forall fun m ↦ hLSeq_mono m hst)
  exact ⟨Z, L, χ₁ ∘ χ₂, hφ_top, hZ_cl, hL0, hL_mono, hZφ, hLφ, hw_step_ev⟩
end StepProjection
end PaperLib.ProbabilityTheory
