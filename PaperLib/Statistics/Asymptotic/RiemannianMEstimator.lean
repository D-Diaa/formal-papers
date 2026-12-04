module

public import PaperLib.Statistics.Asymptotic.MEstimator
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Geometry.Manifold.Riemannian.CriticalHessian
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Coordinates
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Compact × Convex Strong Consistency and Riemannian Normal-Coordinate Huber Sandwich CLT

Formalizes compact × convex slice-minimizer consistency on `Θ₁ ×ˢ Θ₂` and lifts the Euclidean
Huber sandwich CLT and plug-in whitening Slutsky theorems to Riemannian normal coordinates.

## Main declarations
* `ProbabilityTheory.{sliceArgmin,globalArgmin,convex_min_boundary}`,
  `ProbabilityTheory.exists_bounded_open_slice_minimizers_subset`,
  `ProbabilityTheory.nonempty_and_isCompact_globalArgmin_of_compact_convex`,
  `ProbabilityTheory.{tendsto,ae_tendsto}_argmin_of_{uniform,ae_uniform}_tendsto_compact_convex`.
* `TauCeti.Manifold.{maximalGeodesic_sub,riemannianExp_neg_curveVelocity,normalExp,coordLog}`,
  `TauCeti.Manifold.{gradCoord,hessCoordMatrix,normalCoordHessian}`,
  `TauCeti.Manifold.{mfderiv_riemannianLog_neg_curveVelocity,normalCoordHessian_eq_hessian}`,
  `TauCeti.Manifold.normalCoordHessian_eq_mvfderiv_normalCoordinateField`.
* `ProbabilityTheory.tendstoInDistribution_riemannian_huber_sandwich_multivariateGaussian`,
  `ProbabilityTheory.tendsto_measureReal_hessCoordMatrix_sub_ge`,
  `ProbabilityTheory.tendstoInDistribution_riemannian_empirical_hessian_slutsky`,
  `ProbabilityTheory.tendstoInDistribution_riemannian_sandwich_whitened_slutsky`,
  `ProbabilityTheory.tendstoInDistribution_riemannian_information_equality_slutsky`,
  `ProbabilityTheory.exists_{compact_convex_argmin,riemannian_huber_sandwich_circle}_witness`.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric ProbabilityTheory Set
  Topology WithLp
open scoped InnerProductSpace Manifold MatrixOrder Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace Topology

/-! ### 1. Compact × Convex Strong Consistency -/
namespace ProbabilityTheory
section CompactConvexConsistency
open scoped ENNReal
/-- The set of `Θ₂`-minimizers of the `θ₁`-slice `z ↦ M (θ₁, z)`. -/
def sliceArgmin {Θ₁ E : Type*} (M : Θ₁ × E → ℝ) (Θ₂ : Set E) (θ₁ : Θ₁) : Set E :=
  {θ₂ ∈ Θ₂ | IsMinOn (fun z ↦ M (θ₁, z)) Θ₂ θ₂}
/-- Unfolding lemma for `ProbabilityTheory.sliceArgmin`. -/
theorem sliceArgmin_def {Θ₁ E : Type*} (M : Θ₁ × E → ℝ) (Θ₂ : Set E) (θ₁ : Θ₁) :
    sliceArgmin M Θ₂ θ₁ = {θ₂ ∈ Θ₂ | IsMinOn (fun z ↦ M (θ₁, z)) Θ₂ θ₂} := rfl
/-- Membership characterization for `ProbabilityTheory.sliceArgmin`. -/
@[simp, grind =] theorem mem_sliceArgmin_iff {Θ₁ E : Type*} {M : Θ₁ × E → ℝ} {Θ₂ : Set E}
    {θ₁ : Θ₁} {θ₂ : E} :
    θ₂ ∈ sliceArgmin M Θ₂ θ₁ ↔ θ₂ ∈ Θ₂ ∧ IsMinOn (fun z ↦ M (θ₁, z)) Θ₂ θ₂ := Iff.rfl
/-- The set of global minimizers of `M : α → ℝ` on `S : Set α`. -/
def globalArgmin {α : Type*} (M : α → ℝ) (S : Set α) : Set α := {p ∈ S | IsMinOn M S p}
/-- Unfolding lemma for `ProbabilityTheory.globalArgmin`. -/
theorem globalArgmin_def {α : Type*} (M : α → ℝ) (S : Set α) :
    globalArgmin M S = {p ∈ S | IsMinOn M S p} := rfl
/-- Membership characterization for `ProbabilityTheory.globalArgmin`. -/
@[simp, grind =] theorem mem_globalArgmin_iff {α : Type*} {M : α → ℝ} {S : Set α} {p : α} :
    p ∈ globalArgmin M S ↔ p ∈ S ∧ IsMinOn M S p := Iff.rfl
/-- **Convex boundary barrier**: if `f` is convex on `Θ₂`, `C` is open with `closure C ⊆ Θ₂`,
`x₀ ∈ C` satisfies `f x₀ < b`, and `b ≤ f y` on `frontier C`, then every `x' ∈ Θ₂ \ C` satisfies
`b ≤ f x'` and `f x₀ < f x'`. -/
theorem convex_min_boundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Θ₂ C : Set E} {x₀ : E} {f : E → ℝ} {b : ℝ} (hC_open : IsOpen C) (hC_sub : closure C ⊆ Θ₂)
    (hx₀ : x₀ ∈ C) (hf : ConvexOn ℝ Θ₂ f) (hb₀ : f x₀ < b) (hbdry : ∀ y ∈ frontier C, b ≤ f y) :
    ∀ x' ∈ Θ₂ \ C, b ≤ f x' ∧ f x₀ < f x' := by
  rintro x' ⟨hx'Θ, hx'C⟩
  let γ : ℝ → E := fun t ↦ (1 - t) • x₀ + t • x'; have hγ_cont : Continuous γ := by fun_prop
  let T : Set ℝ := Set.Icc 0 1 ∩ γ ⁻¹' Cᶜ; have hT_bdd : BddBelow T := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hT_ne : T.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [γ] using hx'C⟩; let t := sInf T
  have ht_mem : t ∈ T :=
    (isClosed_Icc.inter (hC_open.isClosed_compl.preimage hγ_cont)).csInf_mem hT_ne hT_bdd
  have ht_pos : 0 < t := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (hC_open.preimage hγ_cont) 0 (by simpa [γ])
    refine hδ_pos.trans_le (le_csInf hT_ne fun s hs ↦ ?_)
    by_contra! hlt; exact hs.2 (hδ (by simpa [Real.dist_eq, abs_of_nonneg hs.1.1] using hlt))
  have ht_cl : γ t ∈ closure C := mem_closure_of_tendsto (hγ_cont.continuousAt.tendsto.comp <| by
      simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub ((tendsto_const_nhds
        (x := t)).div_atTop (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 2)))))
      (Eventually.of_forall fun n ↦ by
        have h1 : 0 ≤ t - t / ((n : ℝ) + 2) := by
          linarith [div_le_self ht_pos.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)]
        have h2 : t - t / ((n : ℝ) + 2) < t := by
          linarith [div_pos ht_pos (by positivity : (0 : ℝ) < n + 2)]
        by_contra hnot
        exact not_le_of_gt h2 (csInf_le hT_bdd ⟨⟨h1, h2.le.trans ht_mem.1.2⟩, hnot⟩))
  have hb_le : b ≤ f (γ t) := hbdry (γ t) (by
    change γ t ∈ closure C \ interior C; rw [hC_open.interior_eq]; exact ⟨ht_cl, ht_mem.2⟩)
  have hconv : f (γ t) ≤ (1 - t) * f x₀ + t * f x' := by
    simpa [γ, smul_eq_mul] using hf.2 (hC_sub (subset_closure hx₀)) hx'Θ
      (sub_nonneg.mpr ht_mem.1.2) ht_mem.1.1 (by ring)
  exact ⟨(mul_le_mul_iff_right₀ ht_pos).mp (by nlinarith [ht_mem.1.2]),
    (mul_lt_mul_iff_right₀ ht_pos).mp (by linarith)⟩
private lemma exists_bounded_open_closure_subset_of_isCompact {E : Type*} [MetricSpace E]
    {S U : Set E} (hS : IsCompact S) (hU : IsOpen U)
    (hSU : S ⊆ U) : ∃ V : Set E, IsOpen V ∧ Bornology.IsBounded V ∧ S ⊆ V ∧ closure V ⊆ U := by
  have hrad : ∀ x ∈ S, ∃ r > 0, Metric.closedBall x r ⊆ U := fun x hx ↦
    Metric.mem_nhds_iff.mp (hU.mem_nhds (hSU hx)) |> fun ⟨r, hr, hb⟩ ↦
      ⟨r / 2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hb⟩
  choose! r hr_pos hr_sub using hrad
  obtain ⟨F, hFS, hF_fin, hF_cov⟩ := hS.elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball) fun x hx ↦ Set.mem_iUnion₂.mpr
      ⟨x, hx, Metric.mem_ball_self (hr_pos x hx)⟩
  exact ⟨⋃ x ∈ F, Metric.ball x (r x), isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball,
    Bornology.isBounded_biUnion hF_fin |>.mpr fun _ _ ↦ Metric.isBounded_ball,
    fun _ hx ↦ Set.mem_iUnion₂.mpr (Set.mem_iUnion₂.mp (hF_cov hx)), by
      rw [hF_fin.closure_biUnion]; exact Set.iUnion₂_subset fun x hxF ↦
        closure_ball_subset_closedBall.trans (hr_sub x (hFS hxF))⟩
private lemma exists_open_nhds_frontier_gap {Θ₁ E : Type*} [TopologicalSpace Θ₁]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Θ₂ K : Set E}
    {M : Θ₁ × E → ℝ} {θ₁₀ : Θ₁} {x₀ : E} (hK_open : IsOpen K) (hK_bdd : Bornology.IsBounded K)
    (hK_cl : closure K ⊆ interior Θ₂) (hfr_ne : (frontier K).Nonempty)
    (hM_cont : ContinuousOn M (Set.univ ×ˢ Θ₂)) (hx₀_min : x₀ ∈ sliceArgmin M Θ₂ θ₁₀)
    (hx₀_int : x₀ ∈ interior Θ₂) (hS_sub : sliceArgmin M Θ₂ θ₁₀ ⊆ K) :
    ∃ W : Set Θ₁, IsOpen W ∧ θ₁₀ ∈ W ∧ ∃ b_lo b_hi : ℝ, b_lo < b_hi ∧
      (∀ θ₁ ∈ W, M (θ₁, x₀) < b_lo) ∧ (∀ θ₁ ∈ W, ∀ y ∈ frontier K, b_hi < M (θ₁, y)) := by
  have hfr_sub := frontier_subset_closure.trans (hK_cl.trans interior_subset)
  have hfr_cpt : IsCompact (frontier K) :=
    hK_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨y_m, hy_m_mem, hy_m_min⟩ := hfr_cpt.exists_isMinOn hfr_ne (hM_cont.comp
    ((continuous_const (y := θ₁₀)).prodMk continuous_id).continuousOn
      fun _ h ↦ ⟨trivial, hfr_sub h⟩)
  have hm_lt : M (θ₁₀, x₀) < M (θ₁₀, y_m) := by
    have hy_nm : ¬ (y_m ∈ Θ₂ ∧ ∀ z ∈ Θ₂, M (θ₁₀, y_m) ≤ M (θ₁₀, z)) :=
      fun h ↦ hy_m_mem.2 (hK_open.interior_eq.symm ▸ hS_sub h)
    rw [not_and] at hy_nm; have hnot := hy_nm (hfr_sub hy_m_mem); push Not at hnot
    obtain ⟨z, hz, hz_lt⟩ := hnot; exact (hx₀_min.2 hz).trans_lt hz_lt
  let ε := (M (θ₁₀, y_m) - M (θ₁₀, x₀)) / 3
  have hM_at (y : E) (hy : y ∈ interior Θ₂) : ContinuousAt M (θ₁₀, y) := hM_cont.continuousAt
    (Filter.mem_of_superset ((isOpen_univ.prod isOpen_interior).mem_nhds (⟨trivial, hy⟩ :
      (θ₁₀, y) ∈ (Set.univ : Set Θ₁) ×ˢ interior Θ₂)) (Set.prod_mono Subset.rfl interior_subset))
  obtain ⟨W₀, hW₀_sub, hW₀_open, hθ₁₀_W₀⟩ := _root_.mem_nhds_iff.mp (((hM_at x₀ hx₀_int).comp
    (f := fun θ₁ ↦ (θ₁, x₀)) (continuous_id.prodMk continuous_const).continuousAt).eventually
      (gt_mem_nhds (by dsimp [ε]; linarith : M (θ₁₀, x₀) < M (θ₁₀, x₀) + ε)))
  have hfr_cov : ∀ y ∈ frontier K, ∃ U₁ : Set Θ₁, ∃ U₂ : Set E, IsOpen U₁ ∧ IsOpen U₂ ∧
      θ₁₀ ∈ U₁ ∧ y ∈ U₂ ∧ ∀ θ₁ ∈ U₁, ∀ z ∈ U₂, M (θ₁₀, y_m) - ε < M (θ₁, z) := fun y hy ↦ by
    have hlt : M (θ₁₀, y_m) - ε < M (θ₁₀, y) := by
      have hy_le : M (θ₁₀, y_m) ≤ M (θ₁₀, y) := hy_m_min hy; dsimp [ε]; linarith
    have hnhds :=
      (hM_at y (hK_cl (frontier_subset_closure hy))).preimage_mem_nhds (Ioi_mem_nhds hlt)
    rw [nhds_prod_eq] at hnhds; obtain ⟨A₁, hA₁, A₂, hA₂, hA_sub⟩ := Filter.mem_prod_iff.mp hnhds
    obtain ⟨U₁, hU₁_sub, hU₁_open, hθU₁⟩ := _root_.mem_nhds_iff.mp hA₁
    obtain ⟨U₂, hU₂_sub, hU₂_open, hyU₂⟩ := _root_.mem_nhds_iff.mp hA₂
    exact ⟨U₁, U₂, hU₁_open, hU₂_open, hθU₁, hyU₂, fun θ₁ h1 z h2 ↦ hA_sub ⟨hU₁_sub h1, hU₂_sub h2⟩⟩
  choose! U₁ U₂ hU₁_open hU₂_open hθU₁ hyU₂ hU_gt using hfr_cov
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hfr_cpt.elim_finite_subcover_image
    (fun y hy ↦ hU₂_open y hy) fun y hy ↦ Set.mem_iUnion₂.mpr ⟨y, hy, hyU₂ y hy⟩
  refine ⟨(⋂ y ∈ F, U₁ y) ∩ W₀, (hF_fin.isOpen_biInter fun y hy ↦ hU₁_open y
    (hF_sub hy)).inter hW₀_open, ⟨Set.mem_iInter₂.mpr fun y hy ↦ hθU₁ y (hF_sub hy), hθ₁₀_W₀⟩,
    M (θ₁₀, x₀) + ε, M (θ₁₀, y_m) - ε, by dsimp [ε]; linarith, fun _ hθ₁ ↦ hW₀_sub hθ₁.2,
    fun θ₁ hθ₁ y hy ↦ ?_⟩
  obtain ⟨y₀, hy₀F, hyU₂'⟩ := Set.mem_iUnion₂.mp (hF_cov hy)
  exact hU_gt y₀ (hF_sub hy₀F) θ₁ (Set.mem_iInter₂.mp hθ₁.1 y₀ hy₀F) y hyU₂'

/-- **Compact × convex slice-minimizer localization (Lemma `KSDminSet`)**: around every `θ₁₀ : Θ₁`,
there exist an open neighborhood `V₁ ∋ θ₁₀` and a bounded open `V₂` with `closure V₂ ⊆ interior Θ₂`
containing `sliceArgmin M Θ₂ θ₁` for all `θ₁ ∈ V₁`. -/
theorem exists_bounded_open_slice_minimizers_subset {Θ₁ E : Type*} [TopologicalSpace Θ₁]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Θ₂ : Set E}
    {M : Θ₁ × E → ℝ} (hM_cont : ContinuousOn M (Set.univ ×ˢ Θ₂))
    (hM_conv : ∀ θ₁ : Θ₁, ConvexOn ℝ Θ₂ (fun z ↦ M (θ₁, z))) (hmin_ne : ∀ θ₁ : Θ₁,
      (sliceArgmin M Θ₂ θ₁).Nonempty) (hmin_cpt : ∀ θ₁ : Θ₁, IsCompact (sliceArgmin M Θ₂ θ₁))
    (hmin_int : ∀ θ₁ : Θ₁, sliceArgmin M Θ₂ θ₁ ⊆ interior Θ₂) (θ₁₀ : Θ₁) :
    ∃ V₁ : Set Θ₁, IsOpen V₁ ∧ θ₁₀ ∈ V₁ ∧ ∃ V₂ : Set E, IsOpen V₂ ∧ Bornology.IsBounded V₂ ∧
      closure V₂ ⊆ interior Θ₂ ∧ ∀ θ₁ ∈ V₁, sliceArgmin M Θ₂ θ₁ ⊆ V₂ := by
  obtain ⟨V₂, hV₂_open, hV₂_bdd, hS_sub, hV₂_cl⟩ :=
    exists_bounded_open_closure_subset_of_isCompact (hmin_cpt θ₁₀) isOpen_interior (hmin_int θ₁₀)
  obtain ⟨x₀, hx₀_min⟩ := hmin_ne θ₁₀; have hx₀_V₂ := hS_sub hx₀_min
  have hV₂_cl_sub := hV₂_cl.trans interior_subset
  by_cases hfr_ne : (frontier V₂).Nonempty
  · obtain ⟨V₁, hV₁_open, hθ₁₀_V₁, _, _, _, hlo, hhi⟩ := exists_open_nhds_frontier_gap hV₂_open
      hV₂_bdd hV₂_cl hfr_ne hM_cont hx₀_min (hmin_int θ₁₀ hx₀_min) hS_sub
    exact ⟨V₁, hV₁_open, hθ₁₀_V₁, V₂, hV₂_open, hV₂_bdd, hV₂_cl, fun θ₁ hθ₁ z hz ↦ by
      by_contra hz_nV₂; exact not_le_of_gt (convex_min_boundary hV₂_open hV₂_cl_sub hx₀_V₂
        (hM_conv θ₁) ((hlo θ₁ hθ₁).trans (by linarith)) (fun y hy ↦ (hhi θ₁ hθ₁ y hy).le.trans'
          (by linarith)) z ⟨hz.1, hz_nV₂⟩).2 (hz.2 (hV₂_cl_sub (subset_closure hx₀_V₂)))⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hfr_ne
    exact ⟨Set.univ, isOpen_univ, trivial, V₂, hV₂_open, hV₂_bdd, hV₂_cl, fun θ₁ _ z hz ↦ by
      by_contra hz_nV₂; exact not_le_of_gt (convex_min_boundary hV₂_open hV₂_cl_sub hx₀_V₂
        (hM_conv θ₁) (lt_add_one (M (θ₁, x₀))) (fun y hy ↦ by simp [hfr_ne] at hy)
        z ⟨hz.1, hz_nV₂⟩).2 (hz.2 (hV₂_cl_sub (subset_closure hx₀_V₂)))⟩
private lemma exists_bounded_open_covering_all_slices {Θ₁ E : Type*} [TopologicalSpace Θ₁]
    [CompactSpace Θ₁] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Θ₂ : Set E} {M : Θ₁ × E → ℝ} (hM_cont : ContinuousOn M
      (Set.univ ×ˢ Θ₂)) (hM_conv : ∀ θ₁ : Θ₁, ConvexOn ℝ Θ₂ (fun z ↦ M (θ₁, z)))
    (hmin_ne : ∀ θ₁ : Θ₁, (sliceArgmin M Θ₂ θ₁).Nonempty) (hmin_cpt : ∀ θ₁ : Θ₁,
      IsCompact (sliceArgmin M Θ₂ θ₁)) (hmin_int : ∀ θ₁ : Θ₁, sliceArgmin M Θ₂ θ₁ ⊆ interior Θ₂) :
    ∃ K : Set E, IsOpen K ∧ Bornology.IsBounded K ∧ closure K ⊆ interior Θ₂ ∧
      ∀ θ₁ : Θ₁, sliceArgmin M Θ₂ θ₁ ⊆ K := by
  choose V₁ hV₁_open hθ_V₁ V₂ hV₂_open hV₂_bdd hV₂_cl hV₂_sub using
    exists_bounded_open_slice_minimizers_subset hM_cont hM_conv hmin_ne hmin_cpt hmin_int
  obtain ⟨F, hF_cov⟩ := (isCompact_univ : IsCompact (Set.univ : Set Θ₁)).elim_finite_subcover
    V₁ hV₁_open fun θ₁ _ ↦ Set.mem_iUnion.mpr ⟨θ₁, hθ_V₁ θ₁⟩
  exact ⟨⋃ θ₁ ∈ F, V₂ θ₁, isOpen_biUnion fun θ₁ _ ↦ hV₂_open θ₁,
    (Bornology.isBounded_biUnion_finset F).mpr fun θ₁ _ ↦ hV₂_bdd θ₁,
    by rw [F.closure_biUnion]; exact Set.iUnion₂_subset fun θ₁ _ ↦ hV₂_cl θ₁, fun θ₁ ↦ by
      obtain ⟨θ₁b, hF, hm⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ θ₁))
      exact (hV₂_sub θ₁b θ₁ hm).trans (Set.subset_biUnion_of_mem hF)⟩

/-- **Nonemptiness and compactness of the global argmin set**: under the slice-minimizer
assumptions on compact nonempty `Θ₁`, `globalArgmin M (Set.univ ×ˢ Θ₂)` is nonempty and compact. -/
theorem nonempty_and_isCompact_globalArgmin_of_compact_convex {Θ₁ E : Type*} [TopologicalSpace Θ₁]
    [CompactSpace Θ₁] [Nonempty Θ₁] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Θ₂ : Set E} {M : Θ₁ × E → ℝ} (hM_cont : ContinuousOn M
      (Set.univ ×ˢ Θ₂)) (hM_conv : ∀ θ₁ : Θ₁, ConvexOn ℝ Θ₂ (fun z ↦ M (θ₁, z)))
    (hmin_ne : ∀ θ₁ : Θ₁, (sliceArgmin M Θ₂ θ₁).Nonempty) (hmin_cpt : ∀ θ₁ : Θ₁,
      IsCompact (sliceArgmin M Θ₂ θ₁)) (hmin_int : ∀ θ₁ : Θ₁, sliceArgmin M Θ₂ θ₁ ⊆ interior Θ₂) :
    (globalArgmin M (Set.univ ×ˢ Θ₂)).Nonempty ∧ IsCompact (globalArgmin M (Set.univ ×ˢ Θ₂)) := by
  obtain ⟨K, _, hK_bdd, hK_cl, hK_cov⟩ :=
    exists_bounded_open_covering_all_slices hM_cont hM_conv hmin_ne hmin_cpt hmin_int
  let S : Set (Θ₁ × E) := Set.univ ×ˢ closure K
  have hS_sub : S ⊆ Set.univ ×ˢ Θ₂ := Set.prod_mono Subset.rfl (hK_cl.trans interior_subset)
  have hS_cpt : IsCompact S := (isCompact_univ : IsCompact (Set.univ : Set Θ₁)).prod
    hK_bdd.isCompact_closure
  obtain ⟨p₀, hp₀S, hp₀_min⟩ := hS_cpt.exists_isMinOn (by
    obtain ⟨θ₁⟩ := ‹Nonempty Θ₁›; obtain ⟨x₀, hx₀⟩ := hmin_ne θ₁
    exact ⟨(θ₁, x₀), trivial, subset_closure (hK_cov θ₁ hx₀)⟩) (hM_cont.mono hS_sub)
  have hp₀_glob : p₀ ∈ globalArgmin M (Set.univ ×ˢ Θ₂) := ⟨hS_sub hp₀S, fun q hq ↦ by
    obtain ⟨x, hx⟩ := hmin_ne q.1
    exact (hp₀_min ⟨trivial, subset_closure (hK_cov q.1 hx)⟩).trans (hx.2 hq.2)⟩
  have hglob_eq : globalArgmin M (Set.univ ×ˢ Θ₂) = Subtype.val '' ((fun x : S ↦ M x.1) ⁻¹'
      Set.Iic (M p₀)) := by
    ext p; simp only [Set.mem_image, Set.mem_preimage, Set.mem_Iic, Subtype.exists,
      exists_and_right, exists_eq_right, S]
    exact ⟨fun hp ↦ ⟨⟨trivial, subset_closure (hK_cov p.1 ⟨hp.1.2, fun z hz ↦ hp.2
      ⟨trivial, hz⟩⟩)⟩, hp.2 hp₀_glob.1⟩, fun ⟨hpS, hp_le⟩ ↦ ⟨hS_sub hpS, fun q hq ↦ hp_le.trans
      (hp₀_glob.2 hq)⟩⟩
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp hS_cpt
  rw [hglob_eq]; exact ⟨⟨p₀, by rw [← hglob_eq]; exact hp₀_glob⟩, (isClosed_Iic.preimage
    (continuousOn_iff_continuous_domRestrict.mp (hM_cont.mono hS_sub))).isCompact.image
      continuous_subtype_val⟩
private lemma tendsto_argmin_of_uniform_tendsto_on_box {Θ₁ E : Type*} [PseudoMetricSpace Θ₁]
    [CompactSpace Θ₁] [Nonempty Θ₁] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Θ₂ K : Set E} {M : Θ₁ × E → ℝ} {M_n : ℕ → Θ₁ × E → ℝ} (hK_open : IsOpen K)
    (hK_bdd : Bornology.IsBounded K) (hK_cl : closure K ⊆ interior Θ₂)
    (hK_cov : ∀ θ₁ : Θ₁, sliceArgmin M Θ₂ θ₁ ⊆ K) (hM_cont : ContinuousOn M (Set.univ ×ˢ Θ₂))
    (hM_conv : ∀ θ₁ : Θ₁, ConvexOn ℝ Θ₂ (fun z ↦ M (θ₁, z))) (hmin_ne : ∀ θ₁ : Θ₁,
      (sliceArgmin M Θ₂ θ₁).Nonempty) (hmin_cpt : ∀ θ₁ : Θ₁, IsCompact (sliceArgmin M Θ₂ θ₁))
    (hmin_int : ∀ θ₁ : Θ₁, sliceArgmin M Θ₂ θ₁ ⊆ interior Θ₂) (hMn_cont : ∀ n, ContinuousOn (M_n n)
      (Set.univ ×ˢ Θ₂)) (hMn_conv : ∀ n, ∀ θ₁ : Θ₁, ConvexOn ℝ Θ₂ (fun z ↦ M_n n (θ₁, z)))
    (hunif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.univ ×ˢ closure K, |M_n n p - M p| < ε) :
    (∀ᶠ n : ℕ in atTop, (globalArgmin (M_n n) (Set.univ ×ˢ Θ₂)).Nonempty) ∧
      ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ globalArgmin (M_n n) (Set.univ ×ˢ Θ₂),
        ∃ p₀ ∈ globalArgmin M (Set.univ ×ˢ Θ₂), dist p p₀ < δ := by
  have hK_cl_Θ₂ := hK_cl.trans interior_subset; let C_prod : Set (Θ₁ × E) := Set.univ ×ˢ closure K
  have hC_sub : C_prod ⊆ Set.univ ×ˢ Θ₂ := Set.prod_mono Subset.rfl hK_cl_Θ₂
  have hC_cpt : IsCompact C_prod := (isCompact_univ : IsCompact (Set.univ : Set Θ₁)).prod
    hK_bdd.isCompact_closure
  have hC_ne : C_prod.Nonempty := by
    obtain ⟨θ₁⟩ := ‹Nonempty Θ₁›; obtain ⟨x₀, hx₀⟩ := hmin_ne θ₁
    exact ⟨(θ₁, x₀), trivial, subset_closure (hK_cov θ₁ hx₀)⟩
  have hbar_exists : ∃ ε₀ > 0, ∃ x_pick : Θ₁ → E, (∀ θ₁ : Θ₁, x_pick θ₁ ∈ K) ∧
      (∀ θ₁ : Θ₁, ∀ y ∈ frontier K, M (θ₁, x_pick θ₁) + ε₀ < M (θ₁, y)) := by
    by_cases hfr_ne : (frontier K).Nonempty
    · have hloc (θ₁₀ : Θ₁) : ∃ W : Set Θ₁, IsOpen W ∧ θ₁₀ ∈ W ∧ ∃ x_w ∈ K, ∃ ε_w > 0,
          ∀ θ₁ ∈ W, ∀ y ∈ frontier K, M (θ₁, x_w) + ε_w < M (θ₁, y) := by
        obtain ⟨x_w, hx_w_min⟩ := hmin_ne θ₁₀
        obtain ⟨W, hW_o, hθ_W, b_lo, b_hi, hblt, hlo, hhi⟩ := exists_open_nhds_frontier_gap
          hK_open hK_bdd hK_cl hfr_ne hM_cont hx_w_min (hmin_int θ₁₀ hx_w_min) (hK_cov θ₁₀)
        exact ⟨W, hW_o, hθ_W, x_w, hK_cov θ₁₀ hx_w_min, b_hi - b_lo, sub_pos.mpr hblt,
          fun θ₁ hθ₁ y hy ↦ by linarith [hlo θ₁ hθ₁, hhi θ₁ hθ₁ y hy]⟩
      choose! W hW_open hθ_W x_w hx_w ε_w hε_w hW_ineq using hloc
      obtain ⟨F_θ, hF_θ_cov⟩ := (isCompact_univ : IsCompact
        (Set.univ : Set Θ₁)).elim_finite_subcover W hW_open fun θ₁ _ ↦ Set.mem_iUnion.mpr
          ⟨θ₁, hθ_W θ₁⟩
      have hF_θ_ne : F_θ.Nonempty := by
        obtain ⟨θ₁⟩ := ‹Nonempty Θ₁›
        obtain ⟨θ₁b, hθ₁bF, _⟩ := Set.mem_iUnion₂.mp (hF_θ_cov (Set.mem_univ θ₁))
        exact ⟨θ₁b, hθ₁bF⟩
      classical
      let pick : Θ₁ → E := fun θ₁ ↦
        if h : ∃ θ₁b ∈ F_θ, θ₁ ∈ W θ₁b then x_w h.choose else x_w hF_θ_ne.choose
      refine ⟨F_θ.inf' hF_θ_ne ε_w, (Finset.lt_inf'_iff hF_θ_ne).mpr fun θ₁ _ ↦ hε_w θ₁,
        pick, fun θ₁ ↦ by dsimp only [pick]; split_ifs <;> exact hx_w _, fun θ₁ y hy ↦ ?_⟩
      obtain ⟨θ₁b, hθ₁bF, hθ₁W⟩ := Set.mem_iUnion₂.mp (hF_θ_cov (Set.mem_univ θ₁))
      have hex : ∃ θ₁b ∈ F_θ, θ₁ ∈ W θ₁b := ⟨θ₁b, hθ₁bF, hθ₁W⟩; dsimp only [pick]
      rw [dite_eq_left hex]
      linarith [Finset.inf'_le ε_w hex.choose_spec.1, hW_ineq hex.choose θ₁ hex.choose_spec.2 y hy]
    · rw [Set.not_nonempty_iff_eq_empty] at hfr_ne; obtain ⟨θ₁₀⟩ := ‹Nonempty Θ₁›
      obtain ⟨x₀, hx₀⟩ := hmin_ne θ₁₀; exact ⟨1, zero_lt_one, fun _ ↦ x₀, fun _ ↦
        hK_cov θ₁₀ hx₀, fun _ y hy ↦ by simp [hfr_ne] at hy⟩
  obtain ⟨ε₀, hε₀_pos, x_pick, hx_pick_K, hx_pick_gap⟩ := hbar_exists
  have hinside : ∀ᶠ n : ℕ in atTop, (globalArgmin (M_n n) (Set.univ ×ˢ Θ₂)).Nonempty ∧
      globalArgmin (M_n n) (Set.univ ×ˢ Θ₂) ⊆ Set.univ ×ˢ K := by
    filter_upwards [hunif (ε₀ / 3) (by positivity)] with n hn_unif
    have hslice_bar (θ₁ : Θ₁) : ∀ x' ∈ Θ₂ \ K, M_n n (θ₁, x_pick θ₁) < M_n n (θ₁, x') :=
      fun x' hx' ↦ (convex_min_boundary hK_open hK_cl_Θ₂ (hx_pick_K θ₁) (hMn_conv n θ₁)
        (by have := (abs_lt.mp (hn_unif (θ₁, x_pick θ₁) ⟨trivial, subset_closure (hx_pick_K θ₁)⟩)).2
            linarith : M_n n (θ₁, x_pick θ₁) < M (θ₁, x_pick θ₁) + ε₀ / 2) (fun y hy ↦ by
          have := (abs_lt.mp (hn_unif (θ₁, y) ⟨trivial, frontier_subset_closure hy⟩)).1
          linarith [hx_pick_gap θ₁ y hy]) x' hx').2
    obtain ⟨pₙ, hpₙC, hpₙ_min⟩ := hC_cpt.exists_isMinOn hC_ne ((hMn_cont n).mono hC_sub)
    refine ⟨⟨pₙ, hC_sub hpₙC, fun q hq ↦ ?_⟩, fun q hq ↦ ⟨trivial, ?_⟩⟩
    · by_cases hqK : q.2 ∈ K
      · exact hpₙ_min ⟨trivial, subset_closure hqK⟩
      · exact (hpₙ_min ⟨trivial, subset_closure (hx_pick_K q.1)⟩).trans
          (hslice_bar q.1 q.2 ⟨hq.2, hqK⟩).le
    · by_contra hqnK; exact not_le_of_gt (hslice_bar q.1 q.2 ⟨hq.1.2, hqnK⟩)
        (hq.2 ⟨trivial, hK_cl_Θ₂ (subset_closure (hx_pick_K q.1))⟩)
  refine ⟨hinside.mono fun _ h ↦ h.1, fun δ hδ ↦ ?_⟩
  obtain ⟨⟨p₀, hp₀_glob⟩, _⟩ :=
    nonempty_and_isCompact_globalArgmin_of_compact_convex hM_cont hM_conv hmin_ne hmin_cpt hmin_int
  let U_δ : Set (Θ₁ × E) := ⋃ q₀ ∈ globalArgmin M (Set.univ ×ˢ Θ₂), Metric.ball q₀ δ
  by_cases hdiff_ne : (C_prod \ U_δ).Nonempty
  · obtain ⟨p_m, hp_m_mem, hp_m_min⟩ := (hC_cpt.diff (isOpen_biUnion fun _ _ ↦
      Metric.isOpen_ball)).exists_isMinOn hdiff_ne (hM_cont.mono (Set.sdiff_subset.trans hC_sub))
    have hε_δ : 0 < M p_m - M p₀ := by
      by_contra! hle
      exact hp_m_mem.2 (Set.mem_biUnion ⟨hC_sub hp_m_mem.1,
        fun q hq ↦ (by linarith : M p_m ≤ M p₀).trans (hp₀_glob.2 hq)⟩ (Metric.mem_ball_self hδ))
    have hp₀_C : p₀ ∈ C_prod := ⟨trivial, subset_closure (hK_cov p₀.1
      ⟨hp₀_glob.1.2, fun z hz ↦ hp₀_glob.2 ⟨trivial, hz⟩⟩)⟩
    filter_upwards [hinside, hunif ((M p_m - M p₀) / 2) (by positivity)] with n hn_in hn_unif p hp
    have hp_C : p ∈ C_prod := ⟨trivial, subset_closure (hn_in.2 hp).2⟩
    have hM_lt : M p < M p_m := by
      have := (abs_lt.mp (hn_unif p hp_C)).1; have : M_n n p ≤ M_n n p₀ := hp.2 hp₀_glob.1
      linarith [(abs_lt.mp (hn_unif p₀ hp₀_C)).2]
    obtain ⟨q₀, hq₀, hdist⟩ := Set.mem_iUnion₂.mp (show p ∈ U_δ from by
      by_contra hnot; exact not_le_of_gt hM_lt (hp_m_min ⟨hp_C, hnot⟩))
    exact ⟨q₀, hq₀, Metric.mem_ball.mp hdist⟩
  · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hdiff_ne
    filter_upwards [hinside] with n hn_in p hp
    obtain ⟨q₀, hq₀, hdist⟩ :=
      Set.mem_iUnion₂.mp (hdiff_ne ⟨trivial, subset_closure (hn_in.2 hp).2⟩)
    exact ⟨q₀, hq₀, Metric.mem_ball.mp hdist⟩
section CompactConvexMain
variable {Θ₁ E : Type*} [PseudoMetricSpace Θ₁] [CompactSpace Θ₁] [Nonempty Θ₁]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Θ₂ : Set E} {M : Θ₁ × E → ℝ}
/-- **Deterministic compact × convex strong consistency (Thm `MKSDEconsistency`)**: on compact
nonempty `Θ₁` and convex `Θ₂ ⊆ E`, uniform convergence `M_n → M` on compact subsets of `Θ₁ ×ˢ Θ₂`
yields eventual nonemptiness and convergence of `globalArgmin (M_n n)` to `globalArgmin M`. -/
theorem tendsto_argmin_of_uniform_tendsto_compact_convex {M_n : ℕ → Θ₁ × E → ℝ}
    (hM_cont : ContinuousOn M (Set.univ ×ˢ Θ₂)) (hM_conv : ∀ θ₁ : Θ₁, ConvexOn ℝ Θ₂ (fun z ↦
      M (θ₁, z))) (hmin_ne : ∀ θ₁ : Θ₁, (sliceArgmin M Θ₂ θ₁).Nonempty) (hmin_cpt : ∀ θ₁ : Θ₁,
      IsCompact (sliceArgmin M Θ₂ θ₁)) (hmin_int : ∀ θ₁ : Θ₁, sliceArgmin M Θ₂ θ₁ ⊆ interior Θ₂)
    (hMn_cont : ∀ n, ContinuousOn (M_n n) (Set.univ ×ˢ Θ₂)) (hMn_conv : ∀ n, ∀ θ₁ : Θ₁,
      ConvexOn ℝ Θ₂ (fun z ↦ M_n n (θ₁, z))) (hunif : ∀ K_sub : Set (Θ₁ × E), IsCompact K_sub →
      K_sub ⊆ Set.univ ×ˢ Θ₂ → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ K_sub, |M_n n p - M p| < ε) :
    (∀ᶠ n : ℕ in atTop, (globalArgmin (M_n n) (Set.univ ×ˢ Θ₂)).Nonempty) ∧ ∀ δ > 0, ∀ᶠ n : ℕ in
      atTop, ∀ p ∈ globalArgmin (M_n n) (Set.univ ×ˢ Θ₂), ∃ p₀ ∈ globalArgmin M (Set.univ ×ˢ Θ₂),
        dist p p₀ < δ := by
  obtain ⟨K, hK_open, hK_bdd, hK_cl, hK_cov⟩ :=
    exists_bounded_open_covering_all_slices hM_cont hM_conv hmin_ne hmin_cpt hmin_int
  exact tendsto_argmin_of_uniform_tendsto_on_box hK_open hK_bdd hK_cl hK_cov hM_cont hM_conv
    hmin_ne hmin_cpt hmin_int hMn_cont hMn_conv (hunif _ ((isCompact_univ : IsCompact
      (Set.univ : Set Θ₁)).prod hK_bdd.isCompact_closure) (Set.prod_mono Subset.rfl
      (hK_cl.trans interior_subset)))
/-- **Almost-sure compact × convex strong consistency (Thm `MKSDEconsistency`, a.s. form)**. -/
theorem ae_tendsto_argmin_of_ae_uniform_tendsto_compact_convex {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {M_n : ℕ → Ω → Θ₁ × E → ℝ} (hM_cont : ContinuousOn M (Set.univ ×ˢ Θ₂))
    (hM_conv : ∀ θ₁ : Θ₁, ConvexOn ℝ Θ₂ (fun z ↦ M (θ₁, z))) (hmin_ne : ∀ θ₁ : Θ₁,
      (sliceArgmin M Θ₂ θ₁).Nonempty) (hmin_cpt : ∀ θ₁ : Θ₁, IsCompact (sliceArgmin M Θ₂ θ₁))
    (hmin_int : ∀ θ₁ : Θ₁, sliceArgmin M Θ₂ θ₁ ⊆ interior Θ₂) (hMn_cont : ∀ᵐ ω ∂μ, ∀ n,
      ContinuousOn (M_n n ω) (Set.univ ×ˢ Θ₂)) (hMn_conv : ∀ᵐ ω ∂μ, ∀ n, ∀ θ₁ : Θ₁,
      ConvexOn ℝ Θ₂ (fun z ↦ M_n n ω (θ₁, z))) (hunif : ∀ K_sub : Set (Θ₁ × E), IsCompact K_sub →
      K_sub ⊆ Set.univ ×ˢ Θ₂ → ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ K_sub,
        |M_n n ω p - M p| < ε) : ∀ᵐ ω ∂μ, (∀ᶠ n : ℕ in atTop, (globalArgmin (M_n n ω)
      (Set.univ ×ˢ Θ₂)).Nonempty) ∧ ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ globalArgmin (M_n n ω)
      (Set.univ ×ˢ Θ₂), ∃ p₀ ∈ globalArgmin M (Set.univ ×ˢ Θ₂), dist p p₀ < δ := by
  obtain ⟨K, hK_open, hK_bdd, hK_cl, hK_cov⟩ :=
    exists_bounded_open_covering_all_slices hM_cont hM_conv hmin_ne hmin_cpt hmin_int
  filter_upwards [hMn_cont, hMn_conv, hunif _ ((isCompact_univ : IsCompact
    (Set.univ : Set Θ₁)).prod hK_bdd.isCompact_closure) (Set.prod_mono Subset.rfl
    (hK_cl.trans interior_subset))] with ω hω_cont hω_conv hω_unif
  exact tendsto_argmin_of_uniform_tendsto_on_box hK_open hK_bdd hK_cl hK_cov hM_cont hM_conv
    hmin_ne hmin_cpt hmin_int hω_cont hω_conv hω_unif
end CompactConvexMain
end CompactConvexConsistency
end ProbabilityTheory
/-! ### 2. Riemannian Normal Coordinates, Geodesic Reversal, and Normal-Coordinate Hessian -/
namespace TauCeti.Manifold
section NormalCoordinatesAndHessian
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
section GeodesicReversal
variable [I.Boundaryless] [T2Space M]
/-- **Geodesic reversal along a maximal geodesic**: if `T` and `T - s` lie in
`geodesicInterval I M θ₀ v`, then `s` lies in the restarted geodesic interval at
`maximalGeodesic I M θ₀ v T` with velocity `-curveVelocity I (maximalGeodesic I M θ₀ v) T`, and
the restarted geodesic traces `s ↦ maximalGeodesic I M θ₀ v (T - s)`. -/
theorem maximalGeodesic_sub {θ₀ : M} {v : TangentSpace I θ₀} {T s : ℝ}
    (hT : T ∈ geodesicInterval I M θ₀ v) (hTs : T - s ∈ geodesicInterval I M θ₀ v) :
    s ∈ geodesicInterval I M (maximalGeodesic I M θ₀ v T)
        (-curveVelocity I (maximalGeodesic I M θ₀ v) T) ∧
      maximalGeodesic I M (maximalGeodesic I M θ₀ v T)
        (-curveVelocity I (maximalGeodesic I M θ₀ v) T) s = maximalGeodesic I M θ₀ v (T - s) := by
  let γ := maximalGeodesic I M θ₀ v; let φ : ℝ → ℝ := fun r ↦ -1 * r + T
  let J' := φ ⁻¹' geodesicInterval I M θ₀ v
  have hγ_geo := (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) θ₀ v).isGeodesicCurveOn
  have hJ'_open : IsOpen J' := isOpen_geodesicInterval.preimage (by fun_prop)
  have hJ'_ord : J'.OrdConnected := ⟨fun _ ha _ hb _ hr ↦ by
    simpa only [J', Set.mem_preimage, φ, neg_mul, one_mul, neg_add_eq_sub] using
      ordConnected_geodesicInterval.out (by simpa [J', φ, neg_add_eq_sub] using hb)
        (by simpa [J', φ, neg_add_eq_sub] using ha) ⟨by linarith [hr.2], by linarith [hr.1]⟩⟩
  obtain ⟨δ₁, _, hB₁⟩ := Metric.isOpen_iff.mp hJ'_open (min 0 s) (by
    rcases min_choice 0 s with h | h <;> rw [h]; exacts [by simpa [J', φ] using hT,
      by simpa [J', φ, neg_add_eq_sub] using hTs])
  obtain ⟨δ₂, _, hB₂⟩ := Metric.isOpen_iff.mp hJ'_open (max 0 s) (by
    rcases max_choice 0 s with h | h <;> rw [h]; exacts [by simpa [J', φ] using hT,
      by simpa [J', φ, neg_add_eq_sub] using hTs])
  let δ := min δ₁ δ₂ / 2; have hδ : 0 < δ := by dsimp [δ]; positivity
  let U_int := Set.Ioo (min 0 s - δ) (max 0 s + δ)
  have h0_U : 0 ∈ U_int := ⟨by linarith [min_le_left (0 : ℝ) s], by linarith [le_max_left 0 s]⟩
  have hs_U : s ∈ U_int := ⟨by linarith [min_le_right (0 : ℝ) s], by linarith [le_max_right 0 s]⟩
  have hvel0 : curveVelocityWithin I (γ ∘ φ) U_int 0 = -curveVelocity I γ T := by
    have hcomp_v := curveVelocity_comp ((((hasDerivAt_id 0).const_mul (-1)).add_const T).congr_deriv
      (by ring) : HasDerivAt φ (-1) 0) (by simpa [φ] using (hγ_geo.contMDiffOn.contMDiffAt
        (isOpen_geodesicInterval.mem_nhds hT)).mdifferentiableAt (by simp))
    simp only [neg_one_smul] at hcomp_v; rw [show (-1 : ℝ) * 0 + T = T by ring] at hcomp_v
    rwa [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0_U)]
  have hfrom : IsGeodesicCurveOnFrom I (γ ∘ φ) U_int (γ T) (-curveVelocity I γ T) :=
    ⟨hγ_geo.comp_affine (-1) T (uniqueDiffOn_Ioo _ _) (fun _ hr ↦ hJ'_ord.out
      (hB₁ (by rw [Metric.mem_ball, Real.dist_eq, show min 0 s - δ - min 0 s = -δ by ring, abs_neg,
        abs_of_pos hδ]; dsimp [δ]; linarith [min_le_left δ₁ δ₂]))
      (hB₂ (by rw [Metric.mem_ball, Real.dist_eq, show max 0 s + δ - max 0 s = δ by ring,
        abs_of_pos hδ]; dsimp [δ]; linarith [min_le_right δ₁ δ₂])) ⟨hr.1.le, hr.2.le⟩),
      h0_U, TotalSpace.ext (by simp [φ]) (heq_of_eq hvel0)⟩
  exact ⟨hfrom.subset_geodesicInterval hs_U,
    by simpa [φ, sub_eq_neg_add] using hfrom.eqOn_maximalGeodesic hs_U⟩

/-- **Geodesic reversal at time `1` for `riemannianExp`**: if `v ∈ expDomain I M θ₀`, then
`-mfderiv 𝓘(ℝ, TangentSpace I θ₀) I (riemannianExp I M θ₀) v v` lies in
`expDomain I M (riemannianExp I M θ₀ v)` and exponentiates back to `θ₀`. -/
theorem riemannianExp_neg_curveVelocity {θ₀ : M} {v : TangentSpace I θ₀}
    (hv : v ∈ expDomain I M θ₀) : let p := riemannianExp I M θ₀ v;
    let w := mfderiv 𝓘(ℝ, TangentSpace I θ₀) I (riemannianExp I M θ₀) v v;
    -w ∈ expDomain I M p ∧ riemannianExp I M p (-w) = θ₀ := by
  intro p w; have hw_eq : w = curveVelocity I (maximalGeodesic I M θ₀ v) 1 := by
    have hsub : ∀ (t : TangentSpace I θ₀) (_ : t = (1 : ℝ) • v), mfderiv 𝓘(ℝ, TangentSpace I θ₀) I
        (riemannianExp I M θ₀) t v = curveVelocity I (maximalGeodesic I M θ₀ v) 1 := fun t ht ↦ by
      rw [← funext (riemannianExp_smul θ₀ v), curveVelocity_riemannianExp_smul (by simpa using hv)]
      subst ht; rfl
    exact hsub v (one_smul ℝ v).symm
  obtain ⟨hmem, heq⟩ := maximalGeodesic_sub (mem_expDomain_iff.mp hv)
    (by rw [sub_self]; exact zero_mem_geodesicInterval)
  rw [← riemannianExp_def θ₀ v, ← hw_eq] at hmem heq
  exact ⟨mem_expDomain_iff.mpr hmem, by rw [riemannianExp_def, heq, sub_self, maximalGeodesic_zero]⟩

omit [I.Boundaryless] [T2Space M] in
/-- **Geodesic log-reversal derivative**: on a normal domain `U` at `θ₀`, for
`p ∈ riemannianExp I M θ₀ '' U`, `mfderiv I 𝓘(ℝ, TangentSpace I θ₀) (riemannianLog I M θ₀ U)`
maps `-mfderiv 𝓘(ℝ, TangentSpace I θ₀) I (riemannianExp I M θ₀) v v` to `-v`. -/
theorem mfderiv_riemannianLog_neg_curveVelocity {θ₀ : M} {U : Set (TangentSpace I θ₀)}
    (hU : IsNormalDomain I M θ₀ U) {p : M} (hp : p ∈ riemannianExp I M θ₀ '' U) :
    let v := riemannianLog I M θ₀ U p
    let w := mfderiv 𝓘(ℝ, TangentSpace I θ₀) I (riemannianExp I M θ₀) v v
    mfderiv I 𝓘(ℝ, TangentSpace I θ₀) (riemannianLog I M θ₀ U) (riemannianExp I M θ₀ v) (-w) =
      -v := by
  intro v w; rw [map_neg]; congr 1
  exact DFunLike.congr_fun
    (hU.mfderiv_riemannianLog_comp_mfderiv_riemannianExp (riemannianLog_mem hp)) v
/-- If the reversed radial velocity at `p = exp_{θ₀}(log_{θ₀} p)` also lies in a normal domain
`W` at `p`, then `mfderiv I 𝓘(ℝ, TangentSpace I θ₀) (riemannianLog I M θ₀ U) p
(riemannianLog I M p W θ₀) = -riemannianLog I M θ₀ U p`. -/
theorem mfderiv_riemannianLog_riemannianLog {θ₀ p : M} {U : Set (TangentSpace I θ₀)}
    {W : Set (TangentSpace I p)} (hU : IsNormalDomain I M θ₀ U) (hW : IsNormalDomain I M p W)
    (hp : p ∈ riemannianExp I M θ₀ '' U) (hwW : -(riemannianExp_riemannianLog hp ▸
      mfderiv 𝓘(ℝ, TangentSpace I θ₀) I (riemannianExp I M θ₀) (riemannianLog I M θ₀ U p)
        (riemannianLog I M θ₀ U p) : TangentSpace I p) ∈ W) :
    mfderiv I 𝓘(ℝ, TangentSpace I θ₀) (riemannianLog I M θ₀ U) p (riemannianLog I M p W θ₀) =
      -riemannianLog I M θ₀ U p := by
  let v := riemannianLog I M θ₀ U p
  have hrev := riemannianExp_neg_curveVelocity (hU.subset_expDomain (riemannianLog_mem hp))
  have hmain : ∀ (q : M) (hq : riemannianExp I M θ₀ v = q) (W' : Set (TangentSpace I q))
      (hW' : IsNormalDomain I M q W') (hw' : -(hq ▸ mfderiv 𝓘(ℝ, TangentSpace I θ₀) I
        (riemannianExp I M θ₀) v v : TangentSpace I q) ∈ W'), mfderiv I 𝓘(ℝ, TangentSpace I θ₀)
      (riemannianLog I M θ₀ U) q (riemannianLog I M q W' θ₀) = -v := fun q hq W' hW' hw' ↦ by
    subst hq; have hlog := hW'.riemannianLog_riemannianExp hw'; rw [hrev.2] at hlog
    rw [hlog]; exact mfderiv_riemannianLog_neg_curveVelocity hU hp
  exact hmain p (riemannianExp_riemannianLog hp) W hW hwW
end GeodesicReversal
section NormalCoordinateCalculus
section CoordDefs
variable {ι : Type*} [Fintype ι]
variable (I M) in
/-- Euclidean-coordinate normal exponential map `v ↦ exp_{θ₀} (b.repr.symm v)`. -/
noncomputable def normalExp (θ₀ : M) (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀))
    (v : EuclideanSpace ℝ ι) : M := riemannianExp I M θ₀ (b.repr.symm v)
/-- Unfolding lemma for `TauCeti.Manifold.normalExp`. -/
theorem normalExp_def (θ₀ : M) (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀))
    (v : EuclideanSpace ℝ ι) : normalExp I M θ₀ b v = riemannianExp I M θ₀ (b.repr.symm v) := rfl
@[simp] theorem normalExp_zero [I.Boundaryless] [T2Space M] (θ₀ : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) :
    normalExp I M θ₀ b 0 = θ₀ := by simp [normalExp_def]
variable (I M) in
/-- Normal-coordinate chart map `θ ↦ b.repr (riemannianLog I M θ₀ U θ)`. -/
noncomputable def coordLog (θ₀ : M) (U : Set (TangentSpace I θ₀))
    (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) (θ : M) : EuclideanSpace ℝ ι :=
  b.repr (riemannianLog I M θ₀ U θ)
/-- Unfolding lemma for `TauCeti.Manifold.coordLog`. -/
theorem coordLog_def (θ₀ : M) (U : Set (TangentSpace I θ₀))
    (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) (θ : M) :
    coordLog I M θ₀ U b θ = b.repr (riemannianLog I M θ₀ U θ) := rfl
@[simp] theorem coordLog_self [I.Boundaryless] [T2Space M] {θ₀ : M} {U : Set (TangentSpace I θ₀)}
    (hU : IsNormalDomain I M θ₀ U) (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) :
    coordLog I M θ₀ U b θ₀ = 0 := by simp [coordLog_def, hU.riemannianLog_self]
@[simp] theorem coordLog_normalExp {θ₀ : M} {U : Set (TangentSpace I θ₀)}
    (hU : IsNormalDomain I M θ₀ U) (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀))
    {v : EuclideanSpace ℝ ι} (hv : b.repr.symm v ∈ U) :
    coordLog I M θ₀ U b (normalExp I M θ₀ b v) = v := by
  simp [coordLog_def, normalExp_def, hU.riemannianLog_riemannianExp hv]
@[simp] theorem normalExp_coordLog {θ₀ : M} {U : Set (TangentSpace I θ₀)}
    (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) {θ : M} (hθ : θ ∈ riemannianExp I M θ₀ '' U) :
    normalExp I M θ₀ b (coordLog I M θ₀ U b θ) = θ := by
  simp [normalExp_def, coordLog_def, riemannianExp_riemannianLog hθ]
theorem contMDiffAt_normalExp [I.Boundaryless] [T2Space M] {θ₀ : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) {v : EuclideanSpace ℝ ι}
    (hv : b.repr.symm v ∈ expDomain I M θ₀) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ ι) I ∞ (normalExp I M θ₀ b) v :=
  (contMDiffAt_riemannianExp hv).comp v (b.repr.symm.toContinuousLinearMap.contDiff.contMDiff v)
theorem continuousOn_coordLog {θ₀ : M} {U : Set (TangentSpace I θ₀)}
    (hU : IsNormalDomain I M θ₀ U) (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) :
    ContinuousOn (coordLog I M θ₀ U b) (riemannianExp I M θ₀ '' U) :=
  b.repr.continuous.comp_continuousOn hU.continuousOn_riemannianLog
theorem continuousAt_coordLog {θ₀ : M} {U : Set (TangentSpace I θ₀)}
    (hU : IsNormalDomain I M θ₀ U) (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) {θ : M}
    (hθ : θ ∈ riemannianExp I M θ₀ '' U) : ContinuousAt (coordLog I M θ₀ U b) θ :=
  (continuousOn_coordLog hU b).continuousAt (hU.isOpen_image.mem_nhds hθ)
theorem measurable_coordLog [MeasurableSpace M] [BorelSpace M] {θ₀ : M}
    {U : Set (TangentSpace I θ₀)} (hU : IsNormalDomain I M θ₀ U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) : Measurable (coordLog I M θ₀ U b) := by
  classical
  let V := riemannianExp I M θ₀ '' U
  let c₀ : EuclideanSpace ℝ ι := b.repr (Classical.choice inferInstance)
  rw [show coordLog I M θ₀ U b = V.piecewise (coordLog I M θ₀ U b) (fun _ ↦ c₀) from by
    ext q; by_cases hqV : q ∈ V
    · simp [Set.piecewise_eq_of_mem _ _ _ hqV]
    · simp [Set.piecewise_eq_of_notMem _ _ _ hqV, coordLog_def, riemannianLog_def,
        invFunOn_neg hqV, c₀]]
  exact (continuousOn_coordLog hU b).measurable_piecewise continuousOn_const
    hU.isOpen_image.measurableSet
variable (I M) in
/-- Euclidean normal-coordinate gradient of `f : M → ℝ` at `v : EuclideanSpace ℝ ι`. -/
noncomputable def gradCoord (θ₀ : M) (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀))
    (f : M → ℝ) (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := gradient (f ∘ normalExp I M θ₀ b) v
/-- Unfolding lemma for `TauCeti.Manifold.gradCoord`. -/
theorem gradCoord_def (θ₀ : M) (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀))
    (f : M → ℝ) (v : EuclideanSpace ℝ ι) :
    gradCoord I M θ₀ b f v = gradient (f ∘ normalExp I M θ₀ b) v := rfl
end CoordDefs
private lemma hasFDerivAt_comp_riemannianExp_zero [I.Boundaryless] [T2Space M] {θ₀ : M}
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f θ₀) :
    HasFDerivAt (f ∘ riemannianExp I M θ₀) (mvfderiv I f θ₀) 0 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hexp_d := (contMDiffAt_riemannianExp (zero_mem_expDomain (I := I) (M := M)
    θ₀)).mdifferentiableAt (by simp)
  refine (hf.comp_of_eq (0 : TangentSpace I θ₀) hexp_d
    (riemannianExp_zero θ₀)).differentiableAt.hasFDerivAt.congr_fderiv ?_; ext u
  rw [show fderiv ℝ (f ∘ riemannianExp I M θ₀) 0 u = mfderiv 𝓘(ℝ, TangentSpace I θ₀) 𝓘(ℝ)
      (f ∘ riemannianExp I M θ₀) 0 u by rw [mfderiv_eq_fderiv]; rfl,
    mfderiv_comp_of_eq hf hexp_d (riemannianExp_zero θ₀)]
  change (mfderiv I 𝓘(ℝ) f (riemannianExp I M θ₀ 0))
    ((mfderiv 𝓘(ℝ, TangentSpace I θ₀) I (riemannianExp I M θ₀) 0) u) = mvfderiv I f θ₀ u
  rw [mfderiv_riemannianExp_apply_zero, riemannianExp_zero]; rfl

/-- At `0`, `gradCoord` equals the orthonormal-basis coordinates of `mgradient I f θ₀`. -/
theorem gradCoord_zero_eq_repr_mgradient [I.Boundaryless] [T2Space M] {ι : Type*} [Fintype ι]
    {θ₀ : M} (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) {f : M → ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ) f θ₀) : gradCoord I M θ₀ b f 0 = b.repr (mgradient I f θ₀) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hcomp_exp0 : HasFDerivAt (f ∘ riemannianExp I M θ₀) (mvfderiv I f θ₀)
      (b.repr.symm (0 : EuclideanSpace ℝ ι)) := by
    simpa only [map_zero] using hasFDerivAt_comp_riemannianExp_zero hf
  have hcomp : HasFDerivAt (f ∘ normalExp I M θ₀ b) (innerSL ℝ (b.repr (mgradient I f θ₀))) 0 := by
    have h1 : HasFDerivAt (f ∘ normalExp I M θ₀ b)
        ((mvfderiv I f θ₀).comp b.repr.symm.toContinuousLinearMap) 0 := by
      simpa only [normalExp_def, Function.comp_def] using
        hcomp_exp0.comp (0 : EuclideanSpace ℝ ι) b.repr.symm.toContinuousLinearMap.hasFDerivAt
    refine h1.congr_fderiv ?_; ext w; rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [show ⟪b.repr (mgradient I f θ₀), w⟫_ℝ = ⟪mgradient I f θ₀, b.repr.symm w⟫_ℝ by
      simpa only [b.repr.apply_symm_apply] using b.repr.inner_map_map _ (b.repr.symm w),
      inner_mgradient]; rfl
  exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient
theorem gradCoord_zero_eq_zero [I.Boundaryless] [T2Space M] {ι : Type*} [Fintype ι] {θ₀ : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f θ₀)
    (hcrit : mvfderiv I f θ₀ = 0) : gradCoord I M θ₀ b f 0 = 0 := by
  rw [gradCoord_zero_eq_repr_mgradient b hf, mgradient_eq_zero_iff.mpr hcrit, map_zero]
variable (I M) in
/-- Euclidean normal-coordinate Hessian matrix of `f : M → ℝ` at `v` in orthonormal basis `b`. -/
noncomputable def hessCoordMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (θ₀ : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) (f : M → ℝ) (v : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ := Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (f ∘ normalExp I M θ₀ b)) v
  (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
/-- Unfolding lemma for `TauCeti.Manifold.hessCoordMatrix`. -/
theorem hessCoordMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (θ₀ : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) (f : M → ℝ) (v : EuclideanSpace ℝ ι) :
    hessCoordMatrix I M θ₀ b f v = Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ
      (f ∘ normalExp I M θ₀ b)) v (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := rfl
/-- Fréchet derivative of `gradCoord` at `v` equals `Matrix.toEuclideanCLM (hessCoordMatrix ...)`.
-/
theorem hasFDerivAt_gradCoord {ι : Type*} [Fintype ι] [DecidableEq ι] {θ₀ : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) {f : M → ℝ} {v : EuclideanSpace ℝ ι}
    (hg : ContDiffAt ℝ 2 (f ∘ normalExp I M θ₀ b) v) : HasFDerivAt (gradCoord I M θ₀ b f)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (hessCoordMatrix I M θ₀ b f v)) v := by
  let g := f ∘ normalExp I M θ₀ b
  let D := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap.comp
    (fderiv ℝ (fderiv ℝ g) v)
  have hD : HasFDerivAt (gradCoord I M θ₀ b f) D v := ((InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap.hasFDerivAt.comp v ((hg.fderiv_right
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero).hasFDerivAt)
  refine hD.congr_fderiv ?_; ext x i
  have hinner : ⟪D x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      fderiv ℝ (fderiv ℝ g) v x (EuclideanSpace.single i 1) := InnerProductSpace.toDual_symm_apply
  rw [show (D x) i = fderiv ℝ (fderiv ℝ g) v x (EuclideanSpace.single i 1) from by simpa
    [EuclideanSpace.single, Pi.single_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    using hinner]
  conv_lhs => rw [show x = ∑ j : ι, x j • EuclideanSpace.single j (1 : ℝ) from by
    ext k; simp [EuclideanSpace.single, Pi.single_apply]]
  simp only [map_sum, map_smul, sum_apply, smul_apply, Matrix.toEuclideanCLM_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hessCoordMatrix_def, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm]
variable (I M) in
/-- **Normal-coordinate Hessian** of `f : M → ℝ` at `θ₀` on `TangentSpace I θ₀`. -/
noncomputable def normalCoordHessian (θ₀ : M) (f : M → ℝ) :
    TangentSpace I θ₀ →L[ℝ] TangentSpace I θ₀ →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (f ∘ riemannianExp I M θ₀)) 0
/-- Unfolding lemma for `TauCeti.Manifold.normalCoordHessian`. -/
theorem normalCoordHessian_def (θ₀ : M) (f : M → ℝ) :
    normalCoordHessian I M θ₀ f = fderiv ℝ (fderiv ℝ (f ∘ riemannianExp I M θ₀)) 0 := rfl
/-- **Normal-coordinate Hessian identity (along `normalCoordinateField`)**: for `C²` `f` at `θ₀`
and any normal domain `U` at `θ₀`, `normalCoordHessian I M θ₀ f v w` equals both
`mvfderiv I (fun y ↦ mvfderiv I f y (normalCoordinateField I M θ₀ U w y)) θ₀ v` and
`hessian I f θ₀ v w`. -/
theorem normalCoordHessian_eq_mvfderiv_normalCoordinateField [I.Boundaryless] [T2Space M] {θ₀ : M}
    {U : Set (TangentSpace I θ₀)} (hU : IsNormalDomain I M θ₀ U) {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f θ₀) (v w : TangentSpace I θ₀) :
    normalCoordHessian I M θ₀ f v w = mvfderiv I (fun y ↦ mvfderiv I f y
      (normalCoordinateField I M θ₀ U w y)) θ₀ v ∧ normalCoordHessian I M θ₀ f v w =
      hessian I f θ₀ v w := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let g := f ∘ riemannianExp I M θ₀
  let φ : M → ℝ := fun y ↦ mvfderiv I f y (normalCoordinateField I M θ₀ U w y)
  have hDg := ((contMDiffAt_iff_contDiffAt.mp ((by simpa only [riemannianExp_zero] using hf :
    ContMDiffAt I 𝓘(ℝ) 2 f (riemannianExp I M θ₀ 0)).comp 0 ((contMDiffAt_riemannianExp
      (zero_mem_expDomain θ₀)).of_le (by simp)))).fderiv_right
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hev_f : ∀ᶠ y in 𝓝 (riemannianExp I M θ₀ 0), ContMDiffAt I 𝓘(ℝ) 2 f y := by
    rw [riemannianExp_zero]; exact (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf
  have hev_eq : (fun u ↦ fderiv ℝ g u w) =ᶠ[𝓝 (0 : TangentSpace I θ₀)]
      φ ∘ riemannianExp I M θ₀ := by
    filter_upwards [Filter.Eventually.and (hU.isOpen.mem_nhds hU.zero_mem)
      ((continuousAt_riemannianExp (zero_mem_expDomain θ₀)).eventually hev_f)] with u ⟨huU, hfu⟩
    have hcomp := (hfu.mdifferentiableAt two_ne_zero).hasMFDerivAt.comp u
      ((contMDiffAt_riemannianExp (hU.subset_expDomain huU)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    rw [show fderiv ℝ g u = mfderiv 𝓘(ℝ, TangentSpace I θ₀) 𝓘(ℝ) g u from mfderiv_eq_fderiv.symm,
      hcomp.mfderiv]
    simp only [Function.comp_apply, φ, hU.normalCoordinateField_riemannianExp huU w]; rfl
  have hX := hU.mdifferentiableAt_normalCoordinateField w hU.self_mem_image
  have hφ_mdiff : MDifferentiableAt I 𝓘(ℝ) φ θ₀ := ((hf.contMDiffAt_mvfderiv_apply (m := 1)
    (by norm_num)).mdifferentiableAt one_ne_zero).comp θ₀ hX
  have h1 : normalCoordHessian I M θ₀ f v w = mvfderiv I φ θ₀ v := by
    rw [normalCoordHessian_def, ← fderiv_clm_apply_const_apply hDg w v, hev_eq.fderiv_eq,
      (hasFDerivAt_comp_riemannianExp_zero hφ_mdiff).fderiv]
  have h2 := hessian_apply_eq_mvfderiv_sub (I := I) θ₀ hf
    (normalCoordinateField I M θ₀ U v) (normalCoordinateField I M θ₀ U w) hX
  simp only [hU.normalCoordinateField_self, hU.leviCivitaConnection_normalCoordinateField_self,
    zero_apply, map_zero, sub_zero] at h2; exact ⟨h1, h1.trans h2.symm⟩

/-- **Normal-coordinate Hessian equals the Riemannian covariant Hessian**. -/
theorem normalCoordHessian_eq_hessian [I.Boundaryless] [T2Space M] {θ₀ : M} {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f θ₀) (v w : TangentSpace I θ₀) :
    normalCoordHessian I M θ₀ f v w = hessian I f θ₀ v w :=
  let ⟨_, _, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) θ₀
  (normalCoordHessian_eq_mvfderiv_normalCoordinateField hU hf v w).2

/-- At a critical point, `normalCoordHessian` also equals `criticalHessian`. -/
theorem normalCoordHessian_eq_criticalHessian [I.Boundaryless] [T2Space M] {θ₀ : M} {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f θ₀) (hcrit : mfderiv I 𝓘(ℝ) f θ₀ = 0)
    (v w : TangentSpace I θ₀) : normalCoordHessian I M θ₀ f v w = criticalHessian I f θ₀ v w := by
  rw [normalCoordHessian_eq_hessian hf v w]
  exact hessian_eq_criticalHessian hf (by ext a; exact DFunLike.congr_fun hcrit a) v w

/-- At `0`, `hessCoordMatrix I M θ₀ b f 0` equals the Gram matrix of `hessian I f θ₀` in `b`. -/
theorem hessCoordMatrix_zero_eq_hessian [I.Boundaryless] [T2Space M] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {θ₀ : M} (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f θ₀) (i j : ι) :
    hessCoordMatrix I M θ₀ b f 0 i j = hessian I f θ₀ (b i) (b j) := by
  let ψ := b.repr.symm
  have hexp_c2 : ContDiffAt ℝ 2 (f ∘ riemannianExp I M θ₀) (ψ 0) := by
    simpa only [ψ, map_zero] using contMDiffAt_iff_contDiffAt.mp
      ((by simpa only [riemannianExp_zero] using hf : ContMDiffAt I 𝓘(ℝ) 2 f
        (riemannianExp I M θ₀ 0)).comp 0 ((contMDiffAt_riemannianExp
          (zero_mem_expDomain θ₀)).of_le (by simp)))
  have hD_lin : fderiv ℝ ψ = fun _ ↦ b.repr.symm.toContinuousLinearMap :=
    funext fun _ ↦ b.repr.symm.toContinuousLinearMap.fderiv
  have hsingle (k : ι) : b.repr.symm (EuclideanSpace.single k (1 : ℝ)) = b k := by
    simp [OrthonormalBasis.repr_symm_single]
  rw [hessCoordMatrix_def, Matrix.of_apply]; change fderiv ℝ (fderiv ℝ ((f ∘ riemannianExp I M θ₀) ∘
    ψ)) 0 (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) = _
  rw [fderiv_fderiv_comp_apply hexp_c2 (b.repr.symm.toContinuousLinearMap.contDiff.contDiffAt
    (x := 0)) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1), show fderiv ℝ (fderiv ℝ ψ) 0
    = 0 by rw [hD_lin, fderiv_fun_const]; rfl, hD_lin, show ψ 0 = 0 from map_zero _]
  simp only [zero_apply, map_zero, add_zero]
  change fderiv ℝ (fderiv ℝ (f ∘ riemannianExp I M θ₀)) 0 (b.repr.symm (EuclideanSpace.single j 1))
    (b.repr.symm (EuclideanSpace.single i 1)) = _
  rw [hsingle, hsingle, ← normalCoordHessian_def, normalCoordHessian_eq_hessian hf (b j) (b i),
    hessian_symm θ₀ hf]
end NormalCoordinateCalculus
end NormalCoordinatesAndHessian
end TauCeti.Manifold
/-! ### 3. Riemannian Normal-Coordinate Huber Sandwich CLT and Plug-in Slutsky -/
namespace ProbabilityTheory
section RiemannianHuberSandwich
open TauCeti.Manifold

/-- An entrywise `δ`-ball around `A₀` in `Matrix ι ι ℝ` lies in any neighborhood `U ∈ 𝓝 A₀`. -/
private lemma matrix_entrywise_ball_subset_mem_nhds
    {ι : Type*} [Finite ι] {A₀ : Matrix ι ι ℝ} {U : Set (Matrix ι ι ℝ)} (hU : U ∈ 𝓝 A₀) :
    ∃ δ > 0, ∀ M : Matrix ι ι ℝ, (∀ a b : ι, |M a b - A₀ a b| < δ) → M ∈ U := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨a₀⟩⟩
  · exact ⟨1, zero_lt_one, fun M _ ↦ by
      have hM : M = A₀ := Subsingleton.elim _ _; rw [hM]; exact mem_of_mem_nhds hU⟩
  · let _ : Fintype ι := Fintype.ofFinite ι
    have hU' : (Matrix.of : (ι → ι → ℝ) → Matrix ι ι ℝ) ⁻¹' U ∈ 𝓝 (fun a b ↦ A₀ a b) :=
      (continuous_id : Continuous (Matrix.of : (ι → ι → ℝ) → _)).continuousAt.preimage_mem_nhds hU
    rw [nhds_pi] at hU'; obtain ⟨_, _, t₁, ht₁, ht₁_sub⟩ := Filter.mem_pi.mp hU'
    have ht₂ (a : ι) : ∃ d > 0, ∀ x : ι → ℝ, (∀ b, |x b - A₀ a b| < d) → x ∈ t₁ a := by
      have hta := ht₁ a; rw [nhds_pi] at hta; obtain ⟨_, _, s, hs, hs_sub⟩ := Filter.mem_pi.mp hta
      choose g hg_pos hg_sub using fun b ↦ Metric.mem_nhds_iff.mp (hs b)
      exact ⟨Finset.univ.inf' ⟨a₀, Finset.mem_univ a₀⟩ g, (Finset.lt_inf'_iff _).mpr fun b _ ↦
        hg_pos b, fun x hx ↦ hs_sub fun b _ ↦ hg_sub b (by
          simpa [Real.dist_eq] using (hx b).trans_le (Finset.inf'_le g (Finset.mem_univ b)))⟩
    choose d hd_pos hd_sub using ht₂
    exact ⟨Finset.univ.inf' ⟨a₀, Finset.mem_univ a₀⟩ d, (Finset.lt_inf'_iff _).mpr fun a _ ↦
      hd_pos a, fun M hM ↦ ht₁_sub fun a _ ↦ hd_sub a (M a) fun b ↦
        (hM a b).trans_le (Finset.inf'_le d (Finset.mem_univ a))⟩
private lemma tendsto_measureReal_entrywise_comp_within {J ι κ : Type*} {Ω : J → Type*}
    [Finite ι] [∀ i, MeasurableSpace (Ω i)] {P : (i : J) → Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)] {l : Filter J} {A : (i : J) → Ω i → Matrix ι ι ℝ}
    {A₀ : Matrix ι ι ℝ} {S : Set (Matrix ι ι ℝ)} {f : Matrix ι ι ℝ → Matrix κ κ ℝ}
    (hA_prob : ∀ r c : ι, ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ |A i ω r c - A₀ r c|}) l (𝓝 0)) (hS : Tendsto (fun i ↦ (P i).real
      {ω | A i ω ∉ S}) l (𝓝 0)) (hf : ContinuousWithinAt f S A₀) : ∀ r c : κ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |f (A i ω) r c - f A₀ r c|}) l (𝓝 0) := by
  let _ : Fintype ι := Fintype.ofFinite ι; intro r c ε hε
  obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (((Continuous.matrix_elem continuous_id r c).continuousAt.comp_continuousWithinAt hf)
      (Metric.ball_mem_nhds (f A₀ r c) hε))
  obtain ⟨δ, hδ_pos, hδ_mem⟩ := matrix_entrywise_ball_subset_mem_nhds hU_nhds
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ (measureReal_mono (fun ω hω ↦ by
    change ε ≤ |f (A i ω) r c - f A₀ r c| at hω; by_cases hωS : A i ω ∈ S
    · right; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; by_contra! hlt
      exact not_le_of_gt (hU_sub ⟨hδ_mem (A i ω) fun a b ↦ hlt (a, b), hωS⟩) hω
    · exact Or.inl hωS : {ω : Ω i | ε ≤ |f (A i ω) r c - f A₀ r c|} ⊆ {ω : Ω i | A i ω ∉ S} ∪
      ⋃ p : ι × ι, {ω : Ω i | δ ≤ |A i ω p.1 p.2 - A₀ p.1 p.2|})).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_iUnion_fintype_le _))))
    (by simpa only [add_zero, Finset.sum_const, nsmul_zero] using hS.add (tendsto_finsetSum
      Finset.univ fun (p : ι × ι) _ ↦ hA_prob p.1 p.2 _ hδ_pos))

section RiemannianHuberCore
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private lemma exists_ball_contDiffAt_comp_normalExp {Θ : Type*} [TopologicalSpace Θ]
    [ChartedSpace H Θ] [IsManifold I (⊤ : ℕ∞) Θ] [T2Space Θ]
    [RiemannianBundle (fun x : Θ ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : Θ ↦ TangentSpace I x)] {ι : Type*}
    [Fintype ι] {θ₀ : Θ} {U : Set (TangentSpace I θ₀)} (hU : IsNormalDomain I Θ θ₀ U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) {M : Θ → ℝ} (hM_c2 : ContMDiffAt I 𝓘(ℝ) 2 M θ₀)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_sub : Metric.ball (0 : TangentSpace I θ₀) ρ ⊆ U) :
    ∃ ρ_M > 0, ρ_M ≤ ρ ∧ (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ ι) ρ_M,
      ContDiffAt ℝ 2 (M ∘ normalExp I Θ θ₀ b) v) ∧ (∀ f : Θ → ℝ, ContMDiffOn I 𝓘(ℝ) 2 f
        (riemannianExp I Θ θ₀ '' Metric.ball 0 ρ) → ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ ι) ρ_M,
          ContDiffAt ℝ 2 (f ∘ normalExp I Θ θ₀ b) v) := by
  let V_M : Set Θ := {y : Θ | ContMDiffAt I 𝓘(ℝ) 2 M y}
  have h0_dom : b.repr.symm (0 : EuclideanSpace ℝ ι) ∈ expDomain I Θ θ₀ := by
    simpa only [map_zero] using zero_mem_expDomain (I := I) (M := Θ) θ₀
  have hpre_M : normalExp I Θ θ₀ b ⁻¹' V_M ∈ 𝓝 (0 : EuclideanSpace ℝ ι) :=
    (contMDiffAt_normalExp b h0_dom).continuousAt.preimage_mem_nhds (by
      simpa only [normalExp_zero] using
        Filter.eventually_iff.1 ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hM_c2))
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.mem_nhds_iff.mp hpre_M; let ρ_M := min ρ ρ₁
  have hbv_fn {v : EuclideanSpace ℝ ι} (hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ ι) ρ_M) :
      b.repr.symm v ∈ Metric.ball (0 : TangentSpace I θ₀) ρ := by
    rw [mem_ball_zero_iff, b.repr.symm.norm_map]
    exact (mem_ball_zero_iff.mp hv).trans_le (min_le_left _ _)
  have hexp_at (v : EuclideanSpace ℝ ι) (hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ ι) ρ_M) :
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ ι) I 2 (normalExp I Θ θ₀ b) v :=
    (contMDiffAt_normalExp b (hU.subset_expDomain (hρ_sub (hbv_fn hv)))).of_le (by simp)
  exact ⟨ρ_M, lt_min hρ_pos hρ₁_pos, min_le_left _ _, fun v hv ↦ contMDiffAt_iff_contDiffAt.mp
    ((hρ₁_sub (Metric.ball_subset_ball (min_le_right _ _) hv)).comp v (hexp_at v hv)),
    fun f hf v hv ↦ contMDiffAt_iff_contDiffAt.mp ((hf.contMDiffAt ((hU.ball hρ_sub
      hρ_pos).isOpen_image.mem_nhds ⟨b.repr.symm v, hbv_fn hv, rfl⟩)).comp v (hexp_at v hv))⟩

private lemma tendsto_measureReal_coordLog_ge {J ι : Type*} {Ω : J → Type*} [Fintype ι]
    [∀ i, MeasurableSpace (Ω i)] {P : (i : J) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {l : Filter J} {Θ : Type*} [MetricSpace Θ] [ChartedSpace H Θ] [IsManifold I (⊤ : ℕ∞) Θ]
    [RiemannianBundle (fun x : Θ ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : Θ ↦ TangentSpace I x)] {θ₀ : Θ}
    {U : Set (TangentSpace I θ₀)} (hU : IsNormalDomain I Θ θ₀ U) (b : OrthonormalBasis ι ℝ
      (TangentSpace I θ₀)) {θ_hat : (i : J) → Ω i → Θ} (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun i ↦ (P i).real {ω | ε ≤ dist (θ_hat i ω) θ₀}) l (𝓝 0)) : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun i ↦ (P i).real {ω | ε ≤ ‖coordLog I Θ θ₀ U b (θ_hat i ω)‖}) l (𝓝 0) := by
  intro ε hε; have hball := Metric.continuousAt_iff.mp (continuousAt_coordLog hU b
    hU.self_mem_image) ε hε; rw [coordLog_self hU b] at hball; obtain ⟨δ, hδ_pos, hδ⟩ := hball
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono fun ω hω ↦ ?_)
    (hθ_cons δ hδ_pos)
  simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hlt
  exact not_le_of_gt (by simpa [dist_zero_right] using hδ hlt) hω
private lemma huber_equicont_of_riemannian_hessian_equicont {J ι : Type*} {Ω : J → Type*}
    [Fintype ι] [∀ i, MeasurableSpace (Ω i)] {P : (i : J) → Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)] {l : Filter J} {Θ : Type*} [TopologicalSpace Θ] [ChartedSpace H Θ]
    [IsManifold I (⊤ : ℕ∞) Θ] [T2Space Θ] [RiemannianBundle (fun x : Θ ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : Θ ↦ TangentSpace I x)] {θ₀ : Θ}
    {U : Set (TangentSpace I θ₀)} (hU : IsNormalDomain I Θ θ₀ U) (b : OrthonormalBasis ι ℝ
      (TangentSpace I θ₀)) {r : J → ℝ} {M : Θ → ℝ} {M_n : (i : J) → Ω i → Θ → ℝ} {θ_hat :
      (i : J) → Ω i → Θ} {ρ : ℝ} (hr : Tendsto r l atTop) (hM_c2 : ContMDiffAt I 𝓘(ℝ) 2 M θ₀)
    (hρ_pos : 0 < ρ) (hρ_sub : Metric.ball (0 : TangentSpace I θ₀) ρ ⊆ U) (hMn_c2 : ∀ i ω,
      ContMDiffOn I 𝓘(ℝ) 2 (M_n i ω) (riemannianExp I Θ θ₀ '' Metric.ball 0 ρ)) (hθ_vcons :
      ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖coordLog I Θ θ₀ U b (θ_hat i ω)‖})
        l (𝓝 0)) (hHess_eq : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun i ↦ (P i).real
      {ω | ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ ι) δ, ε ≤ ‖fderiv ℝ (gradCoord I Θ θ₀ b
        (M_n i ω)) v - fderiv ℝ (gradCoord I Θ θ₀ b M) v‖}) l (𝓝 0)) : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun i ↦ (P i).real {ω | ε * ((r i)⁻¹ + ‖coordLog I Θ θ₀ U b (θ_hat i ω)‖) ≤
        ‖(gradCoord I Θ θ₀ b (M_n i ω) (coordLog I Θ θ₀ U b (θ_hat i ω)) - gradCoord I Θ θ₀ b M
          (coordLog I Θ θ₀ U b (θ_hat i ω))) - (gradCoord I Θ θ₀ b (M_n i ω) 0 -
          gradCoord I Θ θ₀ b M 0)‖}) l (𝓝 0) := by
  intro ε hε; obtain ⟨δ, hδ_pos, hδ_lim⟩ := hHess_eq ε hε
  obtain ⟨ρ_M, hρM_pos, _, hg_c2, hf_c2⟩ :=
    exists_ball_contDiffAt_comp_normalExp hU b hM_c2 hρ_pos hρ_sub
  let ρ' := min ρ_M δ; have hρ'_pos : 0 < ρ' := lt_min hρM_pos hδ_pos
  have hgrad_diff (f : Θ → ℝ) (v : EuclideanSpace ℝ ι) (hf : ContDiffAt ℝ 2
      (f ∘ normalExp I Θ θ₀ b) v) : DifferentiableAt ℝ (gradCoord I Θ θ₀ b f) v :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap.differentiableAt
      (x := fderiv ℝ (f ∘ normalExp I Θ θ₀ b) v)).comp v
      ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero)
  have hsub_ev : ∀ᶠ i in l, ∀ ω, (ε * ((r i)⁻¹ + ‖coordLog I Θ θ₀ U b (θ_hat i ω)‖) ≤
      ‖(gradCoord I Θ θ₀ b (M_n i ω) (coordLog I Θ θ₀ U b (θ_hat i ω)) - gradCoord I Θ θ₀ b M
        (coordLog I Θ θ₀ U b (θ_hat i ω))) - (gradCoord I Θ θ₀ b (M_n i ω) 0 -
        gradCoord I Θ θ₀ b M 0)‖) → ρ' ≤ ‖coordLog I Θ θ₀ U b (θ_hat i ω)‖ ∨ ∃ v ∈ Metric.ball
      (0 : EuclideanSpace ℝ ι) δ, ε ≤ ‖fderiv ℝ (gradCoord I Θ θ₀ b (M_n i ω)) v -
        fderiv ℝ (gradCoord I Θ θ₀ b M) v‖ := by
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hr_pos ω hbad
    by_contra! hok; rcases hok with ⟨hball, hhess⟩
    let Δ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
      fun v ↦ gradCoord I Θ θ₀ b (M_n i ω) v - gradCoord I Θ θ₀ b M v
    have hmvt := (convex_ball (0 : EuclideanSpace ℝ ι) ρ').norm_image_sub_le_of_norm_fderivWithin_le
      (fun v hv ↦ ((hgrad_diff _ v (hf_c2 (M_n i ω) (hMn_c2 i ω) v (Metric.ball_subset_ball
        (min_le_left _ _) hv))).sub (hgrad_diff _ v (hg_c2 v (Metric.ball_subset_ball (min_le_left
          _ _) hv)))).differentiableWithinAt)
      (fun v hv ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hv, ((hgrad_diff _ v (hf_c2 (M_n i ω)
          (hMn_c2 i ω) v (Metric.ball_subset_ball (min_le_left _ _) hv))).hasFDerivAt.sub
            (hgrad_diff _ v (hg_c2 v (Metric.ball_subset_ball (min_le_left _ _)
              hv))).hasFDerivAt).fderiv]
        exact (hhess v (Metric.ball_subset_ball (min_le_right _ _) hv)).le)
      (Metric.mem_ball_self hρ'_pos) (mem_ball_zero_iff.mpr hball)
    have h1 : ‖(gradCoord I Θ θ₀ b (M_n i ω) (coordLog I Θ θ₀ U b (θ_hat i ω)) -
        gradCoord I Θ θ₀ b M (coordLog I Θ θ₀ U b (θ_hat i ω))) - (gradCoord I Θ θ₀ b (M_n i ω)
        0 - gradCoord I Θ θ₀ b M 0)‖ ≤ ε * ‖coordLog I Θ θ₀ U b (θ_hat i ω)‖ := by
      simpa only [Pi.sub_apply, sub_zero] using hmvt
    exact not_le_of_gt (by nlinarith [inv_pos.mpr hr_pos]) hbad
  have hle_ev : ∀ᶠ i in l, (P i).real {ω | ε * ((r i)⁻¹ + ‖coordLog I Θ θ₀ U b (θ_hat i ω)‖) ≤
      ‖(gradCoord I Θ θ₀ b (M_n i ω) (coordLog I Θ θ₀ U b (θ_hat i ω)) - gradCoord I Θ θ₀ b M
        (coordLog I Θ θ₀ U b (θ_hat i ω))) - (gradCoord I Θ θ₀ b (M_n i ω) 0 -
        gradCoord I Θ θ₀ b M 0)‖} ≤ (P i).real {ω | ρ' ≤ ‖coordLog I Θ θ₀ U b (θ_hat i ω)‖} +
      (P i).real {ω | ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ ι) δ,
        ε ≤ ‖fderiv ℝ (gradCoord I Θ θ₀ b (M_n i ω)) v - fderiv ℝ (gradCoord I Θ θ₀ b M) v‖} :=
    hsub_ev.mono fun i hi ↦ (measureReal_mono fun ω hω ↦ hi ω hω).trans (measureReal_union_le _ _)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle_ev
    (by simpa only [add_zero] using (hθ_vcons ρ' hρ'_pos).add hδ_lim)

/-- **Riemannian Normal-Coordinate Huber Sandwich CLT**: lifts
`ProbabilityTheory.tendstoInDistribution_huber_sandwich_multivariateGaussian` to Riemannian normal
coordinates around `θ₀ : Θ`. -/
theorem tendstoInDistribution_riemannian_huber_sandwich_multivariateGaussian {J ι Ω' Ω'' : Type*}
    {Ω : J → Type*} [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (Ω i)]
    {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {l : Filter J} [l.IsCountablyGenerated] {Θ : Type*} [MetricSpace Θ]
    [ChartedSpace H Θ] [IsManifold I (⊤ : ℕ∞) Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [RiemannianBundle (fun x : Θ ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : Θ ↦ TangentSpace I x)] {θ₀ : Θ}
    {U : Set (TangentSpace I θ₀)} (hU : IsNormalDomain I Θ θ₀ U) (b : OrthonormalBasis ι ℝ
      (TangentSpace I θ₀)) {r : J → ℝ} {M : Θ → ℝ} {M_n : (i : J) → Ω i → Θ → ℝ} {θ_hat :
      (i : J) → Ω i → Θ} {I₀ S₀ : Matrix ι ι ℝ} {Z : Ω' → EuclideanSpace ℝ ι} {W : Ω'' →
      EuclideanSpace ℝ ι} (hI₀_unit : IsUnit I₀.det) (hI₀_eq : ∀ a c : ι, I₀ a c = hessian I M θ₀
      (b a) (b c)) (hS₀ : S₀.PosSemidef) (hr : Tendsto r l atTop) (hM_c2 : ContMDiffAt I 𝓘(ℝ) 2
      M θ₀) (hM_crit : mvfderiv I M θ₀ = 0) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_sub : Metric.ball
      (0 : TangentSpace I θ₀) ρ ⊆ U) (hMn_c2 : ∀ i ω, ContMDiffOn I 𝓘(ℝ) 2 (M_n i ω)
      (riemannianExp I Θ θ₀ '' Metric.ball 0 ρ)) (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (θ_hat i ω) θ₀}) l (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖r i • gradCoord I Θ θ₀ b
      (M_n i ω) (coordLog I Θ θ₀ U b (θ_hat i ω))‖}) l (𝓝 0)) (hHess_eq : ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun i ↦ (P i).real {ω | ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ ι)
        δ, ε ≤ ‖fderiv ℝ (gradCoord I Θ θ₀ b (M_n i ω)) v - fderiv ℝ (gradCoord I Θ θ₀ b M) v‖})
        l (𝓝 0)) (hCLT : TendstoInDistribution (fun i ω ↦ r i • gradCoord I Θ θ₀ b (M_n i ω) 0) l
      Z P P') (hZ : HasLaw Z (multivariateGaussian 0 S₀) P') (hW : HasLaw W (multivariateGaussian 0
      (I₀⁻¹ * S₀ * I₀⁻¹.transpose)) P'') : TendstoInDistribution (fun i ω ↦ r i • coordLog I Θ θ₀
      U b (θ_hat i ω)) l W P P'' := by
  let _ : IsManifold I 1 Θ := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have hΨ0 := gradCoord_zero_eq_zero b (hM_c2.mdifferentiableAt (by norm_num)) hM_crit
  obtain ⟨_, hρM_pos, _, hg_c2, _⟩ := exists_ball_contDiffAt_comp_normalExp hU b hM_c2 hρ_pos hρ_sub
  have hΨ_deriv : HasFDerivAt (gradCoord I Θ θ₀ b M) (Matrix.toEuclideanCLM (𝕜 := ℝ) I₀) 0 := by
    have hmat : hessCoordMatrix I Θ θ₀ b M 0 = I₀ := by
      ext a c; rw [hessCoordMatrix_zero_eq_hessian b hM_c2 a c, hI₀_eq a c]
    simpa only [hmat] using hasFDerivAt_gradCoord b (hg_c2 0 (Metric.mem_ball_self hρM_pos))
  have hv_cons := tendsto_measureReal_coordLog_ge hU b hθ_cons
  have hequicont := huber_equicont_of_riemannian_hessian_equicont hU b hr hM_c2 hρ_pos hρ_sub
    hMn_c2 hv_cons hHess_eq
  simpa only [sub_zero] using tendstoInDistribution_huber_sandwich_multivariateGaussian
    (θ_hat := fun i ω ↦ coordLog I Θ θ₀ U b (θ_hat i ω)) hI₀_unit hS₀ hr hΨ0 hΨ_deriv
    (fun i ↦ (measurable_coordLog hU b).comp_aemeasurable (hθ_meas i)) (fun ε hε ↦ by
      simpa only [sub_zero] using hv_cons ε hε) hZ_approx (fun ε hε ↦ by
      simpa only [sub_zero] using hequicont ε hε) hCLT hZ hW

/-- **Riemannian empirical-Hessian entrywise convergence in probability**: under `hHess_eq`, `C²`
regularity of `M`, and consistency `θ_hat → θ₀`, `hessCoordMatrix I Θ θ₀ b (M_n i ω)
(coordLog I Θ θ₀ U b (θ_hat i ω))` converges entrywise in probability to `I₀`. -/
theorem tendsto_measureReal_hessCoordMatrix_sub_ge {J ι : Type*} {Ω : J → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, MeasurableSpace (Ω i)] {P : (i : J) → Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)] {l : Filter J} {Θ : Type*} [MetricSpace Θ] [ChartedSpace H Θ]
    [IsManifold I (⊤ : ℕ∞) Θ] [RiemannianBundle (fun x : Θ ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : Θ ↦ TangentSpace I x)] {θ₀ : Θ}
    {U : Set (TangentSpace I θ₀)} (hU : IsNormalDomain I Θ θ₀ U) (b : OrthonormalBasis ι ℝ
      (TangentSpace I θ₀)) {M : Θ → ℝ} {M_n : (i : J) → Ω i → Θ → ℝ} {θ_hat : (i : J) → Ω i → Θ}
    {I₀ : Matrix ι ι ℝ} (hI₀_eq : ∀ a c : ι, I₀ a c = hessian I M θ₀ (b a) (b c)) (hM_c2 :
      ContMDiffAt I 𝓘(ℝ) 2 M θ₀) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_sub : Metric.ball
      (0 : TangentSpace I θ₀) ρ ⊆ U) (hMn_c2 : ∀ i ω, ContMDiffOn I 𝓘(ℝ) 2 (M_n i ω)
      (riemannianExp I Θ θ₀ '' Metric.ball 0 ρ)) (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦
      (P i).real {ω | ε ≤ dist (θ_hat i ω) θ₀}) l (𝓝 0)) (hHess_eq : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ,
      0 < δ ∧ Tendsto (fun i ↦ (P i).real {ω | ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ ι) δ,
        ε ≤ ‖fderiv ℝ (gradCoord I Θ θ₀ b (M_n i ω)) v - fderiv ℝ (gradCoord I Θ θ₀ b M) v‖}) l
      (𝓝 0)) : ∀ a c : ι, ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |hessCoordMatrix
      I Θ θ₀ b (M_n i ω) (coordLog I Θ θ₀ U b (θ_hat i ω)) a c - I₀ a c|}) l (𝓝 0) := by
  intro a c ε hε; obtain ⟨δ, hδ_pos, hδ_lim⟩ := hHess_eq (ε / 2) (half_pos hε)
  obtain ⟨ρ_M, hρM_pos, _, hg_c2, hf_c2⟩ :=
    exists_ball_contDiffAt_comp_normalExp hU b hM_c2 hρ_pos hρ_sub
  have hg0 := hg_c2 0 (Metric.mem_ball_self hρM_pos)
  have hg_grad : ContDiffAt ℝ 1 (gradCoord I Θ θ₀ b M) 0 :=
    ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap.contDiff
      (n := (⊤ : WithTop ℕ∞))).of_le (by simp)).contDiffAt).comp (0 : EuclideanSpace ℝ ι)
      (hg0.fderiv_right (m := 1) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  obtain ⟨δ_M, hδM_pos, hδM_ball⟩ := Metric.continuousAt_iff.mp
    (hg_grad.continuousAt_fderiv (by norm_num)) (ε / 2) (half_pos hε)
  let ρ' := min ρ_M (min δ δ_M)
  obtain ⟨δ_θ, hδθ_pos, hδθ⟩ := Metric.continuousAt_iff.mp (continuousAt_coordLog hU b
    hU.self_mem_image) ρ' (lt_min hρM_pos (lt_min hδ_pos hδM_pos)); rw [coordLog_self hU b] at hδθ
  have hsingle (k : ι) : ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ ι)‖ = 1 := by simp
  have hmat_entry (f : Θ → ℝ) (v : EuclideanSpace ℝ ι) (hf : ContDiffAt ℝ 2
      (f ∘ normalExp I Θ θ₀ b) v) : hessCoordMatrix I Θ θ₀ b f v a c =
      ⟪fderiv ℝ (gradCoord I Θ θ₀ b f) v (EuclideanSpace.single c 1),
        EuclideanSpace.single a 1⟫_ℝ := by
    rw [(hasFDerivAt_gradCoord b hf).fderiv]; simp [Matrix.toEuclideanCLM_apply,
      Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
  have hsub (i : J) : {ω | ε ≤ |hessCoordMatrix I Θ θ₀ b (M_n i ω) (coordLog I Θ θ₀ U b
      (θ_hat i ω)) a c - I₀ a c|} ⊆ {ω | δ_θ ≤ dist (θ_hat i ω) θ₀} ∪ {ω | ∃ v ∈ Metric.ball
        (0 : EuclideanSpace ℝ ι) δ, ε / 2 ≤ ‖fderiv ℝ (gradCoord I Θ θ₀ b (M_n i ω)) v -
        fderiv ℝ (gradCoord I Θ θ₀ b M) v‖} := fun ω hω ↦ by
    change ε ≤ |hessCoordMatrix I Θ θ₀ b (M_n i ω) (coordLog I Θ θ₀ U b (θ_hat i ω)) a c -
      I₀ a c| at hω; by_contra hok; rw [Set.mem_union, not_or] at hok
    let v := coordLog I Θ θ₀ U b (θ_hat i ω)
    have hv_ball : v ∈ Metric.ball (0 : EuclideanSpace ℝ ι) ρ' := by
      simpa [v, dist_zero_right] using hδθ (lt_of_not_ge hok.1)
    have hv_M := Metric.ball_subset_ball (min_le_left _ _) hv_ball
    have hv_δ := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hv_ball
    have hv_δM := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hv_ball
    have h1 : |hessCoordMatrix I Θ θ₀ b (M_n i ω) v a c -
        hessCoordMatrix I Θ θ₀ b M v a c| < ε / 2 := by
      rw [hmat_entry (M_n i ω) v (hf_c2 (M_n i ω) (hMn_c2 i ω) v hv_M),
        hmat_entry M v (hg_c2 v hv_M), ← inner_sub_left]
      exact ((abs_real_inner_le_norm _ _).trans (by simpa [hsingle a, hsingle c] using
        ((fderiv ℝ (gradCoord I Θ θ₀ b (M_n i ω)) v - fderiv ℝ (gradCoord I Θ θ₀ b M) v).le_opNorm
          (EuclideanSpace.single c (1 : ℝ))))).trans_lt
        (lt_of_not_ge fun hge ↦ hok.2 ⟨v, hv_δ, hge⟩)
    have h2 : |hessCoordMatrix I Θ θ₀ b M v a c - I₀ a c| < ε / 2 := by
      rw [hmat_entry M v (hg_c2 v hv_M), hI₀_eq a c, ← hessCoordMatrix_zero_eq_hessian b hM_c2 a c,
        hmat_entry M 0 hg0, ← inner_sub_left]
      exact ((abs_real_inner_le_norm _ _).trans (by simpa [hsingle a, hsingle c] using
        ((fderiv ℝ (gradCoord I Θ θ₀ b M) v - fderiv ℝ (gradCoord I Θ θ₀ b M) 0).le_opNorm
          (EuclideanSpace.single c (1 : ℝ))))).trans_lt
        (by simpa [dist_eq_norm] using hδM_ball hv_δM)
    exact not_le_of_gt ((abs_sub_le _ _ _).trans_lt (by linarith)) hω
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ (measureReal_mono (hsub i)).trans
    (measureReal_union_le _ _)) (by simpa only [add_zero] using (hθ_cons δ_θ hδθ_pos).add hδ_lim)

end RiemannianHuberCore
private lemma tendstoInDistribution_matrix_multivariateGaussian_of_entrywise {J ι Ω' Ω'' : Type*}
    {Ω : J → Type*} [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (Ω i)]
    {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {l : Filter J} [l.IsCountablyGenerated] {V_seq : (i : J) → Ω i →
      EuclideanSpace ℝ ι} {A_seq : (i : J) → Ω i → Matrix ι ι ℝ} {A₀ V_cov T_cov : Matrix ι ι ℝ}
    {W : Ω'' → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι} (hV_psd : V_cov.PosSemidef)
    (hW_clt : TendstoInDistribution V_seq l W P P'') (hW : HasLaw W (multivariateGaussian 0 V_cov)
      P'') (hA_meas : ∀ i, AEMeasurable (A_seq i) (P i)) (hA_prob : ∀ a c : ι, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |A_seq i ω a c - A₀ a c|}) l (𝓝 0)) (hcov :
      A₀ * V_cov * A₀.transpose = T_cov) (hZ : HasLaw Z (multivariateGaussian 0 T_cov) P') :
    TendstoInDistribution (fun i ω ↦ (A_seq i ω).toEuclideanLin (V_seq i ω)) l Z P P' := by
  have hfwd := hW_clt.matrix_toEuclideanLin_of_tendsto_measure_entrywise hA_meas hA_prob
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ A₀.toEuclideanLin x) :=
    A₀.toEuclideanLin.toContinuousLinearMap.continuous
  have hlaw_map : P''.map (fun ω'' ↦ A₀.toEuclideanLin (W ω'')) = multivariateGaussian 0 T_cov := by
    change P''.map ((fun x ↦ A₀.toEuclideanLin x) ∘ W) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hcont.measurable.aemeasurable hW.aemeasurable,
      hW.map_eq, ← hcov]
    simpa only [add_zero, map_zero] using
      TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι) hV_psd A₀ 0
  exact ⟨hfwd.forall_aemeasurable, hZ.aemeasurable, (ProbabilityMeasure.toMeasure_injective
    (hlaw_map.trans hZ.map_eq.symm) : (⟨P''.map (fun ω'' ↦ A₀.toEuclideanLin (W ω'')),
      inferInstance⟩ : ProbabilityMeasure _) = ⟨P'.map Z, inferInstance⟩) ▸ hfwd.tendsto⟩
section SlutskyCorollaries
variable {J ι Ω' Ω'' : Type*} {Ω : J → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, MeasurableSpace (Ω i)] {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace Ω'']
  {P'' : Measure Ω''} [IsProbabilityMeasure P''] {l : Filter J} [l.IsCountablyGenerated]
  {E H Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Θ] [ChartedSpace H Θ]
  [IsManifold I (⊤ : ℕ∞) Θ] [RiemannianBundle (fun x : Θ ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : Θ ↦ TangentSpace I x)]
  {θ₀ : Θ} {U : Set (TangentSpace I θ₀)}

/-- **Empirical-Hessian unwhitened Slutsky corollary**: if `r i • coordLog I Θ θ₀ U b (θ_hat i ω)`
converges in distribution to `multivariateGaussian 0 (I₀⁻¹ * S₀ * I₀⁻¹ᵀ)` (`IsUnit I₀.det`,
`S₀.PosSemidef`) and `I_hat i → I₀` entrywise in probability, then
`(I_hat i ω).toEuclideanLin (r i • coordLog I Θ θ₀ U b (θ_hat i ω))` converges in distribution to
`multivariateGaussian 0 S₀`. -/
theorem tendstoInDistribution_riemannian_empirical_hessian_slutsky
    (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) {r : J → ℝ} {θ_hat : (i : J) → Ω i → Θ}
    {I_hat : (i : J) → Ω i → Matrix ι ι ℝ} {I₀ S₀ : Matrix ι ι ℝ} {Z : Ω' → EuclideanSpace ℝ ι}
    {W : Ω'' → EuclideanSpace ℝ ι} (hI₀_unit : IsUnit I₀.det) (hS₀ : S₀.PosSemidef) (hW_clt :
      TendstoInDistribution (fun i ω ↦ r i • coordLog I Θ θ₀ U b (θ_hat i ω)) l W P P'') (hW :
      HasLaw W (multivariateGaussian 0 (I₀⁻¹ * S₀ * I₀⁻¹.transpose)) P'') (hI_meas : ∀ i,
      AEMeasurable (I_hat i) (P i)) (hI_prob : ∀ a c : ι, ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦
      (P i).real {ω | ε ≤ |I_hat i ω a c - I₀ a c|}) l (𝓝 0)) (hZ : HasLaw Z
      (multivariateGaussian 0 S₀) P') : TendstoInDistribution (fun i ω ↦
      (I_hat i ω).toEuclideanLin (r i • coordLog I Θ θ₀ U b (θ_hat i ω))) l Z P P' := by
  have hcov : I₀ * (I₀⁻¹ * S₀ * I₀⁻¹.transpose) * I₀.transpose = S₀ := by
    have hL := Matrix.mul_nonsing_inv I₀ hI₀_unit
    have hR : I₀⁻¹.transpose * I₀.transpose = 1 := by
      rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
    calc I₀ * (I₀⁻¹ * S₀ * I₀⁻¹.transpose) * I₀.transpose
        = (I₀ * I₀⁻¹) * S₀ * (I₀⁻¹.transpose * I₀.transpose) := by simp only [Matrix.mul_assoc]
      _ = S₀ := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
  exact tendstoInDistribution_matrix_multivariateGaussian_of_entrywise (by simpa
    [Matrix.conjTranspose_eq_transpose_of_trivial] using hS₀.mul_mul_conjTranspose_same I₀⁻¹)
    hW_clt hW hI_meas hI_prob hcov hZ

/-- **Plug-in sandwich whitening Slutsky corollary**: under `IsUnit I₀.det`, `S₀.PosDef`,
entrywise convergence in probability `I_hat i → I₀` and `S_hat i → S₀` with
`(P i).real {ω | ¬ (S_hat i ω).IsHermitian} → 0`, the whitened statistic converges in
distribution to `multivariateGaussian 0 1`. -/
theorem tendstoInDistribution_riemannian_sandwich_whitened_slutsky
    (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) {r : J → ℝ} {θ_hat : (i : J) → Ω i → Θ}
    {I_hat S_hat : (i : J) → Ω i → Matrix ι ι ℝ} {I₀ S₀ : Matrix ι ι ℝ} {W₀ : Ω' →
      EuclideanSpace ℝ ι} {W : Ω'' → EuclideanSpace ℝ ι} (hI₀_unit : IsUnit I₀.det) (hS₀_pd :
      S₀.PosDef) (hW_clt : TendstoInDistribution (fun i ω ↦ r i • coordLog I Θ θ₀ U b (θ_hat i ω))
      l W P P'') (hW : HasLaw W (multivariateGaussian 0 (I₀⁻¹ * S₀ * I₀⁻¹.transpose)) P'')
    (hI_meas : ∀ i, AEMeasurable (I_hat i) (P i)) (hS_meas : ∀ i, AEMeasurable (S_hat i) (P i))
    (hI_prob : ∀ a c : ι, ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ |I_hat i ω a c - I₀ a c|}) l (𝓝 0)) (hS_prob : ∀ a c : ι, ∀ ε : ℝ, 0 < ε → Tendsto
      (fun i ↦ (P i).real {ω | ε ≤ |S_hat i ω a c - S₀ a c|}) l (𝓝 0)) (hS_herm : Tendsto
      (fun i ↦ (P i).real {ω | ¬ (S_hat i ω).IsHermitian}) l (𝓝 0)) (hW₀ : HasLaw W₀
      (multivariateGaussian 0 1) P') : TendstoInDistribution (fun i ω ↦ (CFC.sqrt ((I_hat i ω)⁻¹ *
      S_hat i ω * (I_hat i ω)⁻¹.transpose))⁻¹.toEuclideanLin (r i • coordLog I Θ θ₀ U b
      (θ_hat i ω))) l W₀ P P' := by
  let V₀ := I₀⁻¹ * S₀ * I₀⁻¹.transpose
  have hV₀_pd : V₀.PosDef := by simpa [V₀, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS₀_pd.mul_mul_conjTranspose_same (B := I₀⁻¹) (Matrix.vecMul_injective_iff_isUnit.mpr
      (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det I₀).mpr hI₀_unit)))
  let F : Matrix ι ι ℝ × Matrix ι ι ℝ → Matrix ι ι ℝ := fun p ↦ p.1⁻¹ * p.2 * p.1⁻¹.transpose
  let V_hat : (i : J) → Ω i → Matrix ι ι ℝ := fun i ω ↦ F (I_hat i ω, S_hat i ω)
  have htr_meas : Measurable (Matrix.transpose : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  have hinv_cont : ContinuousAt Inv.inv I₀ := by
    apply continuousAt_matrix_inv I₀; rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hI₀_unit.ne_zero
  have hV_prob : ∀ a c : ι, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |V_hat i ω a c - V₀ a c|}) l (𝓝 0) := fun a c ε hε ↦ by
    have htr_cont : Continuous (Matrix.transpose : Matrix ι ι ℝ → Matrix ι ι ℝ) := by fun_prop
    have hF_cont : ContinuousAt F (I₀, S₀) := ((hinv_cont.comp continuousAt_fst).mul
      continuousAt_snd).mul (htr_cont.continuousAt.comp (hinv_cont.comp continuousAt_fst))
    have hmem : {p : Matrix ι ι ℝ × Matrix ι ι ℝ | |F p a c - V₀ a c| < ε} ∈ 𝓝 (I₀, S₀) :=
      ((Continuous.matrix_elem continuous_id a c).continuousAt.comp hF_cont)
        (Metric.ball_mem_nhds (V₀ a c) hε)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem; obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := hmem
    obtain ⟨δ₁, hδ₁_pos, hB₁⟩ := matrix_entrywise_ball_subset_mem_nhds hU₁
    obtain ⟨δ₂, hδ₂_pos, hB₂⟩ := matrix_entrywise_ball_subset_mem_nhds hU₂
    let S₁ (i : J) := ⋃ p : ι × ι, {ω : Ω i | δ₁ ≤ |I_hat i ω p.1 p.2 - I₀ p.1 p.2|}
    let S₂ (i : J) := ⋃ p : ι × ι, {ω : Ω i | δ₂ ≤ |S_hat i ω p.1 p.2 - S₀ p.1 p.2|}
    have hsub (i : J) : {ω | ε ≤ |V_hat i ω a c - V₀ a c|} ⊆ S₁ i ∪ S₂ i := fun ω hω ↦ by
      change ε ≤ |F (I_hat i ω, S_hat i ω) a c - V₀ a c| at hω; by_contra hok
      rw [Set.mem_union, not_or] at hok; exact not_le_of_gt (hU_sub ⟨hB₁ _ fun r s ↦
        lt_of_not_ge fun h ↦ hok.1 (Set.mem_iUnion.mpr ⟨(r, s), h⟩), hB₂ _ fun r s ↦
        lt_of_not_ge fun h ↦ hok.2 (Set.mem_iUnion.mpr ⟨(r, s), h⟩)⟩) hω
    have hle (i : J) : (P i).real {ω | ε ≤ |V_hat i ω a c - V₀ a c|} ≤
        ∑ p : ι × ι, (P i).real {ω | δ₁ ≤ |I_hat i ω p.1 p.2 - I₀ p.1 p.2|} +
        ∑ p : ι × ι, (P i).real {ω | δ₂ ≤ |S_hat i ω p.1 p.2 - S₀ p.1 p.2|} :=
      (measureReal_mono (hsub i)).trans ((measureReal_union_le _ _).trans (add_le_add
        (measureReal_iUnion_fintype_le fun p : ι × ι ↦ {ω | δ₁ ≤ |I_hat i ω p.1 p.2 - I₀ p.1 p.2|})
        (measureReal_iUnion_fintype_le
          fun p : ι × ι ↦ {ω | δ₂ ≤ |S_hat i ω p.1 p.2 - S₀ p.1 p.2|})))
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) hle (by
      simpa only [add_zero, Finset.sum_const, nsmul_zero] using
        (tendsto_finsetSum Finset.univ fun (p : ι × ι) _ ↦ hI_prob p.1 p.2 _ hδ₁_pos).add
          (tendsto_finsetSum Finset.univ fun (p : ι × ι) _ ↦ hS_prob p.1 p.2 _ hδ₂_pos))
  have hV_herm : Tendsto (fun i ↦ (P i).real {ω | ¬ (V_hat i ω).IsHermitian}) l (𝓝 0) := by
    have hsub (i : J) : {ω | ¬ (V_hat i ω).IsHermitian} ⊆ {ω | ¬ (S_hat i ω).IsHermitian} :=
      fun ω hω hSh ↦ hω (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hSh ⊢
        dsimp only [V_hat, F]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSh,
          Matrix.mul_assoc])
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono (hsub i)) hS_herm
  exact tendstoInDistribution_matrix_multivariateGaussian_of_entrywise hV₀_pd.posSemidef hW_clt hW
    (fun i ↦ (TauCeti.measurable_matrix_inv.comp CFC.measurable_sqrt).comp_aemeasurable
      (((TauCeti.measurable_matrix_inv.comp_aemeasurable (hI_meas i)).mul (hS_meas i)).mul
        (htr_meas.comp_aemeasurable (TauCeti.measurable_matrix_inv.comp_aemeasurable (hI_meas i)))))
    (tendsto_measureReal_entrywise_comp_within (f := fun V : Matrix ι ι ℝ ↦ (CFC.sqrt V)⁻¹)
      hV_prob hV_herm (hV₀_pd.tendsto_inv_cfc_sqrt_of_isHermitian continuousWithinAt_id
        self_mem_nhdsWithin))
    (by rw [hV₀_pd.inv_cfc_sqrt_transpose, hV₀_pd.inv_cfc_sqrt_mul_mul_inv_cfc_sqrt]) hW₀

/-- **Information-equality plug-in whitening Slutsky corollary (MKSDE / Bartlett form)**: when
`I₀.PosDef`, `r i • coordLog I Θ θ₀ U b (θ_hat i ω) → N(0, I₀⁻¹)`, `I_hat i → I₀` entrywise in
probability, and `(P i).real {ω | ¬ (I_hat i ω).IsHermitian} → 0`, then
`(CFC.sqrt (I_hat i ω)).toEuclideanLin (r i • coordLog I Θ θ₀ U b (θ_hat i ω))` converges in
distribution to `multivariateGaussian 0 1`. -/
theorem tendstoInDistribution_riemannian_information_equality_slutsky
    (b : OrthonormalBasis ι ℝ (TangentSpace I θ₀)) {r : J → ℝ} {θ_hat : (i : J) → Ω i → Θ}
    {I_hat : (i : J) → Ω i → Matrix ι ι ℝ} {I₀ : Matrix ι ι ℝ} {W₀ : Ω' → EuclideanSpace ℝ ι}
    {W : Ω'' → EuclideanSpace ℝ ι} (hI₀_pd : I₀.PosDef) (hW_clt : TendstoInDistribution
      (fun i ω ↦ r i • coordLog I Θ θ₀ U b (θ_hat i ω)) l W P P'') (hW : HasLaw W
      (multivariateGaussian 0 I₀⁻¹) P'') (hI_meas : ∀ i, AEMeasurable (I_hat i) (P i)) (hI_prob :
      ∀ a c : ι, ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |I_hat i ω a c - I₀ a c|})
        l (𝓝 0)) (hI_herm : Tendsto (fun i ↦ (P i).real {ω | ¬ (I_hat i ω).IsHermitian}) l
      (𝓝 0)) (hW₀ : HasLaw W₀ (multivariateGaussian 0 1) P') : TendstoInDistribution (fun i ω ↦
      (CFC.sqrt (I_hat i ω)).toEuclideanLin (r i • coordLog I Θ θ₀ U b (θ_hat i ω))) l W₀ P P' := by
  have hcov : CFC.sqrt I₀ * I₀⁻¹ * (CFC.sqrt I₀).transpose = 1 := by
    rw [show (CFC.sqrt I₀).transpose = CFC.sqrt I₀ by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hI₀_pd.posDef_cfc_sqrt.isHermitian.eq],
      Matrix.mul_assoc, hI₀_pd.inv_mul_cfc_sqrt, hI₀_pd.cfc_sqrt_mul_inv_cfc_sqrt]
  exact tendstoInDistribution_matrix_multivariateGaussian_of_entrywise hI₀_pd.inv.posSemidef
    hW_clt hW (fun i ↦ CFC.measurable_sqrt.comp_aemeasurable (hI_meas i))
    (tendsto_measureReal_entrywise_comp_within (f := CFC.sqrt) hI_prob hI_herm
      (hI₀_pd.tendsto_cfc_sqrt_of_isHermitian continuousWithinAt_id self_mem_nhdsWithin))
    hcov hW₀
end SlutskyCorollaries
end RiemannianHuberSandwich
/-! ### 4. Active Non-Vacuity Witnesses on `Circle × ℝ` and `Circle` -/
section NonVacuityWitnesses
/-- Active coupled compact × convex witness on `Circle × ℝ` equipped with `gaussianReal 0 1`,
exhibiting nontrivial slice minimizers `sliceArgmin M (Set.Ioo (-2) 2) z = {(z : ℂ).re}` and
almost-sure convergence of empirical minimizers to the unique global minimizer `(1, 1)`. -/
theorem exists_compact_convex_argmin_witness : Nontrivial (Circle × ℝ) ∧ ∃ (Θ₂ : Set ℝ)
    (M : Circle × ℝ → ℝ) (M_n : ℕ → ℝ → Circle × ℝ → ℝ), globalArgmin M (Set.univ ×ˢ Θ₂) =
      {((1 : Circle), (1 : ℝ))} ∧ (∀ z : Circle, sliceArgmin M Θ₂ z = {(z : ℂ).re}) ∧
      ∀ᵐ ω ∂(gaussianReal 0 1), (∀ᶠ n : ℕ in atTop, (globalArgmin (M_n n ω)
        (Set.univ ×ˢ Θ₂)).Nonempty) ∧ ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ globalArgmin (M_n n ω)
          (Set.univ ×ˢ Θ₂), ∃ p₀ ∈ globalArgmin M (Set.univ ×ˢ Θ₂), dist p p₀ < δ := by
  let M : Circle × ℝ → ℝ := fun p ↦ (1 - (p.1 : ℂ).re) + (p.2 - (p.1 : ℂ).re) ^ 2
  let M_n : ℕ → ℝ → Circle × ℝ → ℝ := fun n ω p ↦
    (1 - (p.1 : ℂ).re) + (p.2 - ((p.1 : ℂ).re + ((n : ℝ) + 1)⁻¹ * (ω / (1 + |ω|)))) ^ 2
  have hre_abs (z : Circle) : |(z : ℂ).re| ≤ 1 :=
    (Complex.abs_re_le_norm (z : ℂ)).trans (Circle.norm_coe z).le
  have hre_Ioo (z : Circle) : (z : ℂ).re ∈ Set.Ioo (-2 : ℝ) 2 :=
    let h := abs_le.mp (hre_abs z); ⟨by linarith, by linarith⟩
  have hslice_eq (z : Circle) : sliceArgmin M (Set.Ioo (-2 : ℝ) 2) z = {(z : ℂ).re} := by
    ext x; simp only [mem_sliceArgmin_iff, Set.mem_singleton_iff, IsMinOn, IsMinFilter,
      Filter.eventually_principal]; refine ⟨fun ⟨_, hmin⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have h1 := hmin (z : ℂ).re (hre_Ioo z); dsimp only [M] at h1
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1
      nlinarith [sq_nonneg (x - (z : ℂ).re)]
    · subst hx; refine ⟨hre_Ioo z, fun y _ ↦ ?_⟩; dsimp only [M]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      linarith [sq_nonneg (y - (z : ℂ).re)]
  refine ⟨inferInstance, Set.Ioo (-2 : ℝ) 2, M, M_n, ?_, hslice_eq, ?_⟩
  · ext ⟨z, x⟩; simp only [mem_globalArgmin_iff, Set.mem_prod, Set.mem_univ, Set.mem_Ioo,
      true_and, Set.mem_singleton_iff, Prod.ext_iff, IsMinOn, IsMinFilter,
      Filter.eventually_principal, M]
    have hz_le : (z : ℂ).re ≤ 1 := (Complex.re_le_norm (z : ℂ)).trans (Circle.norm_coe z).le
    constructor
    · rintro ⟨_, hmin⟩; have h1 := hmin ((1 : Circle), (1 : ℝ)) (by norm_num)
      simp only [Circle.coe_one, Complex.one_re, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero] at h1
      have hre : (z : ℂ).re = 1 := by nlinarith [sq_nonneg (x - (z : ℂ).re)]
      have him : (z : ℂ).im = 0 := by
        have hns : Complex.normSq (z : ℂ) = 1 := by
          rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
        rw [Complex.normSq_apply, hre] at hns; nlinarith [sq_nonneg (z : ℂ).im]
      exact ⟨Subtype.ext (Complex.ext hre him), by
        have hsq : (x - 1) ^ 2 ≤ 0 := by rw [hre] at h1; linarith
        nlinarith [sq_nonneg (x - 1)]⟩
    · rintro ⟨rfl, rfl⟩; refine ⟨by norm_num, fun ⟨z', x'⟩ _ ↦ ?_⟩
      have := (Complex.re_le_norm (z' : ℂ)).trans (Circle.norm_coe z').le
      simp only [Circle.coe_one, Complex.one_re, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]; nlinarith [sq_nonneg (x' - (z' : ℂ).re)]
  · have hconv (c d : ℝ) : ConvexOn ℝ (Set.Ioo (-2 : ℝ) 2) (fun z ↦ c + (z - d) ^ 2) :=
      ⟨convex_Ioo (-2 : ℝ) 2, fun x _ y _ a b ha hb hab ↦ by
        dsimp; have heq : a * (c + (x - d) ^ 2) + b * (c + (y - d) ^ 2) -
            (c + (a * x + b * y - d) ^ 2) = a * b * (x - y) ^ 2 := by
          rw [show a = 1 - b by linarith]; ring
        linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]⟩
    refine ae_tendsto_argmin_of_ae_uniform_tendsto_compact_convex (by fun_prop :
      Continuous M).continuousOn (fun z ↦ hconv (1 - (z : ℂ).re) (z : ℂ).re) (fun z ↦
        ⟨(z : ℂ).re, by rw [hslice_eq z]; exact Set.mem_singleton _⟩) (fun z ↦ by
          rw [hslice_eq z]; exact isCompact_singleton) (fun z ↦ by
            rw [hslice_eq z, isOpen_Ioo.interior_eq]
            exact Set.singleton_subset_iff.mpr (hre_Ioo z))
      (ae_of_all _ fun ω n ↦ (by fun_prop : Continuous (M_n n ω)).continuousOn)
      (ae_of_all _ fun ω n z ↦ hconv (1 - (z : ℂ).re) ((z : ℂ).re + ((n : ℝ) + 1)⁻¹ *
        (ω / (1 + |ω|)))) fun K_sub hK_cpt _ ↦ ae_of_all _ fun ω ε hε ↦ ?_
    obtain ⟨R, hR⟩ := (hK_cpt.image continuous_snd).isBounded.exists_norm_le
    let R₀ := max R 0; let C := 2 * (R₀ + 2) + 1
    filter_upwards [((tendsto_one_div_add_atTop_nhds_zero_nat).mul_const C).eventually
      (gt_mem_nhds (by simpa using hε : (0 : ℝ) * C < ε))] with n hn p hpK
    let d := ((n : ℝ) + 1)⁻¹ * (ω / (1 + |ω|))
    have hd_le : |d| ≤ ((n : ℝ) + 1)⁻¹ := by
      simpa [d, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] using
        mul_le_of_le_one_right (by positivity) (by
          rw [abs_div, abs_of_pos (by positivity : 0 < 1 + |ω|)]
          exact div_le_one_of_le₀ (by linarith [abs_nonneg ω]) (by positivity))
    have hp_le : |p.2| ≤ R₀ :=
      ((Real.norm_eq_abs p.2).symm ▸ hR p.2 (Set.mem_image_of_mem _ hpK)).trans (le_max_left R 0)
    have hinv1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h1 : |-2 * (p.2 - (p.1 : ℂ).re) + d| ≤ C := by
      have := calc |-2 * (p.2 - (p.1 : ℂ).re) + d| ≤ |-2 * (p.2 - (p.1 : ℂ).re)| + |d| :=
            abs_add_le _ _
        _ = 2 * |p.2 - (p.1 : ℂ).re| + |d| := by rw [abs_mul]; norm_num
        _ ≤ 2 * (|p.2| + |(p.1 : ℂ).re|) + 1 := by linarith [abs_sub p.2 (p.1 : ℂ).re]
        _ ≤ 2 * (R₀ + 1) + 1 := by linarith [hre_abs p.1]
      dsimp [C]; linarith
    rw [show M_n n ω p - M p = d * (-2 * (p.2 - (p.1 : ℂ).re) + d) by dsimp [M_n, M]; ring, abs_mul]
    exact (mul_le_mul hd_le h1 (abs_nonneg _) (by positivity)).trans_lt
      (by simpa [C, div_eq_mul_inv] using hn)

/-- Active Riemannian Huber sandwich witness on `Metric.sphere (0 : ℂ) 1` and sample space
`(EuclideanSpace ℝ (Fin 1), multivariateGaussian 0 ![![4]])`: `I₀ = ![![2]] ≠ S₀ = ![![4]]` while
`I₀⁻¹ * S₀ * I₀⁻¹ᵀ = 1` gives standard normal convergence of both `r n • coordLog ...` and its
plug-in whitened form. -/
theorem exists_riemannian_huber_sandwich_circle_witness :
    let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 1) (⊤ : ℕ∞) (EuclideanSpace ℝ (Fin 1)) (fun x :
      Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) x) := IsContMDiffRiemannianBundle.of_le le_top
    let _ : IsManifold (𝓡 1) (⊤ : ℕ∞) (Metric.sphere (0 : ℂ) 1) := IsManifold.of_le le_top
    let θ₀ : Metric.sphere (0 : ℂ) 1 := ⟨(1 : ℂ), by simp⟩
    ∃ (r₀ : ℝ) (_ : 0 < r₀) (_ : TauCeti.Manifold.IsNormalDomain (𝓡 1) (Metric.sphere (0 : ℂ) 1)
      θ₀ (Metric.ball (0 : TangentSpace (𝓡 1) θ₀) r₀)) (b : OrthonormalBasis (Fin 1) ℝ
      (TangentSpace (𝓡 1) θ₀)) (M : Metric.sphere (0 : ℂ) 1 → ℝ) (M_n : ℕ →
      EuclideanSpace ℝ (Fin 1) → Metric.sphere (0 : ℂ) 1 → ℝ) (θ_hat : ℕ →
      EuclideanSpace ℝ (Fin 1) → Metric.sphere (0 : ℂ) 1) (r : ℕ → ℝ) (I₀ S₀ : Matrix (Fin 1)
      (Fin 1) ℝ), I₀ ≠ S₀ ∧ IsUnit I₀.det ∧ S₀.PosDef ∧ (∀ a c : Fin 1, I₀ a c =
      TauCeti.Manifold.hessian (𝓡 1) M θ₀ (b a) (b c)) ∧ Tendsto r atTop atTop ∧ (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (multivariateGaussian 0 S₀).real {ω | ε ≤ ‖r n • TauCeti.Manifold.gradCoord
        (𝓡 1) (Metric.sphere (0 : ℂ) 1) θ₀ b (M_n n ω) (TauCeti.Manifold.coordLog (𝓡 1)
        (Metric.sphere (0 : ℂ) 1) θ₀ (Metric.ball 0 r₀) b (θ_hat n ω))‖}) atTop (𝓝 0)) ∧
      TendstoInDistribution (fun n ω ↦ r n • TauCeti.Manifold.coordLog (𝓡 1)
        (Metric.sphere (0 : ℂ) 1) θ₀ (Metric.ball 0 r₀) b (θ_hat n ω)) atTop id
        (fun _ ↦ multivariateGaussian 0 S₀) (multivariateGaussian 0 (1 : Matrix (Fin 1)
        (Fin 1) ℝ)) ∧ TendstoInDistribution (fun n ω ↦ (CFC.sqrt (I₀⁻¹ * S₀ *
        I₀⁻¹.transpose))⁻¹.toEuclideanLin (r n • TauCeti.Manifold.coordLog (𝓡 1) (Metric.sphere
        (0 : ℂ) 1) θ₀ (Metric.ball 0 r₀) b (θ_hat n ω))) atTop id (fun _ ↦
        multivariateGaussian 0 S₀) (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 1) (⊤ : ℕ∞) (EuclideanSpace ℝ (Fin 1)) (fun x :
    Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) x) := IsContMDiffRiemannianBundle.of_le le_top
  let _ : IsManifold (𝓡 1) (⊤ : ℕ∞) (Metric.sphere (0 : ℂ) 1) := IsManifold.of_le le_top
  let S1 := Metric.sphere (0 : ℂ) 1; let θ₀ : S1 := ⟨(1 : ℂ), by simp [S1]⟩
  obtain ⟨r₀, hr₀, hU⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := 𝓡 1) (M := S1) θ₀
  let b := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 1) θ₀)).reindex
    (finCongr finrank_euclideanSpace_fin)
  let I₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  let S₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![4]]
  let P₀ : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 S₀
  have _ : IsProbabilityMeasure P₀ := inferInstance
  have hI₀_ne_S₀ : I₀ ≠ S₀ := fun h ↦ by
    have := congrFun (congrFun h 0) 0; norm_num [I₀, S₀] at this
  have hI₀_unit : IsUnit I₀.det := by rw [show I₀.det = 2 by simp [I₀, Matrix.det_unique]]; norm_num
  have hS₀_pd : S₀.PosDef := (Matrix.posDef_iff_dotProduct_mulVec).mpr ⟨by
    ext i j; fin_cases i; fin_cases j; simp [S₀], fun x hx ↦ by
      rw [show star x ⬝ᵥ S₀.mulVec x = 4 * x 0 ^ 2 by simp [S₀, dotProduct, Matrix.mulVec]; ring]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero fun h0 ↦ hx (funext fun i ↦ by
        fin_cases i; exact h0))⟩
  have hsand : I₀⁻¹ * S₀ * I₀⁻¹.transpose = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show I₀⁻¹ = Matrix.of ![![(1 / 2 : ℝ)]] from Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i; fin_cases j; norm_num [I₀, Matrix.mul_apply])]
    ext i j; fin_cases i; fin_cases j; norm_num [S₀, Matrix.mul_apply]
  let q₀ : ℂ := mvfderiv (𝓡 1) ((↑) : S1 → ℂ) θ₀ (b 0)
  have hq₀_re : q₀.re = 0 := by
    have h := TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) θ₀ (b 0)
    rw [Complex.inner] at h
    simp only [show ((θ₀ : S1) : ℂ) = 1 from rfl, map_one, mul_one] at h; exact h
  have hq₀_sq : inner ℝ q₀ q₀ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖q₀‖ = 1 by
    simpa [q₀, b.orthonormal.1 0] using (TauCeti.norm_tangentSpace_sphere (E := ℂ) (n := 1) θ₀
      (b 0)).symm, one_pow]
  let M : S1 → ℝ := fun z ↦ -2 * (z : ℂ).re; let r : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let M_n : ℕ → EuclideanSpace ℝ (Fin 1) → S1 → ℝ :=
    fun n ω z ↦ -2 * (z : ℂ).re + (ω 0 / r n) * inner ℝ q₀ (z : ℂ)
  let nexp := TauCeti.Manifold.normalExp (𝓡 1) S1 θ₀ b
  let clog := TauCeti.Manifold.coordLog (𝓡 1) S1 θ₀ (Metric.ball 0 r₀) b
  let gcoord := TauCeti.Manifold.gradCoord (𝓡 1) S1 θ₀ b
  let θ_hat : ℕ → EuclideanSpace ℝ (Fin 1) → S1 :=
    fun n ω ↦ nexp (WithLp.toLp 2 ![Real.arctan (-(ω 0) / (2 * r n))])
  have hr_pos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr_top : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hexp_coe (x : EuclideanSpace ℝ (Fin 1)) : (nexp x : ℂ) =
      Real.cos (x 0) • (1 : ℂ) + Real.sin (x 0) • q₀ := by
    dsimp only [nexp]; rw [TauCeti.Manifold.normalExp_def, show b.repr.symm x = x 0 • b 0 by simpa
      [b.repr.apply_symm_apply, Fin.sum_univ_one] using (b.sum_repr (b.repr.symm x)).symm,
      TauCeti.coe_riemannianExp_sphere (E := ℂ) (n := 1)]
    have hsin : (Real.sin |x 0| / |x 0|) * x 0 = Real.sin (x 0) := by
      rcases lt_trichotomy (x 0) 0 with h | h | h
      · rw [abs_of_neg h, Real.sin_neg]; field_simp [h.ne]
      · simp [h]
      · rw [abs_of_pos h]; field_simp [h.ne']
    simp only [show ‖x 0 • b 0‖ = |x 0| by rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 0,
      mul_one], Real.cos_abs, θ₀, map_smul, smul_smul, hsin]; rfl
  have hre_coe (x : EuclideanSpace ℝ (Fin 1)) : (Real.cos (x 0) • (1 : ℂ) + Real.sin (x 0) •
      q₀).re = Real.cos (x 0) := by rw [Complex.add_re, Complex.real_smul, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.one_re, hq₀_re]; ring
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hproj_fd (x : EuclideanSpace ℝ (Fin 1)) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
      y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hgrad_M (x : EuclideanSpace ℝ (Fin 1)) : gcoord M x = (2 * Real.sin (x 0)) • e₀ := by
    have h1 := ((Real.hasDerivAt_cos (x 0)).const_mul (-2)).comp_hasFDerivAt x (hproj_fd x)
    rw [show ((fun y ↦ -2 * Real.cos y) ∘ fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) = M ∘ nexp from
      funext fun y ↦ by dsimp [M]; rw [hexp_coe, hre_coe]] at h1
    exact (hasGradientAt_iff_hasFDerivAt.mpr (h1.congr_fderiv (by ext w; simp [e₀,
      EuclideanSpace.single, PiLp.inner_apply, RCLike.inner_apply]))).gradient
  have hgrad_Mn (n : ℕ) (ω x : EuclideanSpace ℝ (Fin 1)) :
      gcoord (M_n n ω) x = (2 * Real.sin (x 0) + (ω 0 / r n) * Real.cos (x 0)) • e₀ := by
    have h1 := ((((Real.hasDerivAt_cos (x 0)).const_mul (-2)).add ((Real.hasDerivAt_sin
      (x 0)).const_mul (ω 0 / r n)))).comp_hasFDerivAt x (hproj_fd x)
    rw [show (((fun y ↦ -2 * Real.cos y) + fun y ↦ (ω 0 / r n) * Real.sin y) ∘ fun y :
      EuclideanSpace ℝ (Fin 1) ↦ y 0) = M_n n ω ∘ nexp from funext fun y ↦ by
        change _ = -2 * (nexp y : ℂ).re + (ω 0 / r n) * inner ℝ q₀ (nexp y : ℂ)
        rw [hexp_coe, hre_coe, inner_add_right, inner_smul_right, inner_smul_right, hq₀_sq, mul_one,
          show inner ℝ q₀ (1 : ℂ) = 0 by rw [Complex.inner]; simpa using hq₀_re,
          mul_zero, zero_add]; rfl] at h1
    exact (hasGradientAt_iff_hasFDerivAt.mpr (h1.congr_fderiv (by ext w; simp [e₀,
      EuclideanSpace.single, PiLp.inner_apply, RCLike.inner_apply]))).gradient
  have hM_cmd : ContMDiff (𝓡 1) 𝓘(ℝ) (⊤ : ℕ∞) M := ((-2 : ℝ) •
    Complex.reCLM).contDiff.contMDiff.comp ((contMDiff_coe_sphere (E := ℂ) (n := 1)).of_le le_top)
  have hMn_cmd (n : ℕ) (ω : EuclideanSpace ℝ (Fin 1)) : ContMDiff (𝓡 1) 𝓘(ℝ) (⊤ : ℕ∞) (M_n n ω) :=
    hM_cmd.add (((ω 0 / r n) • innerSL ℝ q₀).contDiff.contMDiff.comp
      ((contMDiff_coe_sphere (E := ℂ) (n := 1)).of_le le_top))
  have hM_c2 : ContMDiffAt (𝓡 1) 𝓘(ℝ) 2 M θ₀ := (hM_cmd.of_le (by simp)).contMDiffAt
  have hI₀_eq : ∀ a c : Fin 1, I₀ a c = TauCeti.Manifold.hessian (𝓡 1) M θ₀ (b a) (b c) := by
    intro a c; rw [Subsingleton.elim a 0, Subsingleton.elim c 0,
      ← TauCeti.Manifold.hessCoordMatrix_zero_eq_hessian b hM_c2 0 0]
    have h1 := (((Real.hasDerivAt_sin 0).const_mul 2).comp_hasFDerivAt 0 (hproj_fd 0)).smul_const e₀
    rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((fun y ↦ 2 * Real.sin y) ∘ fun y :
      EuclideanSpace ℝ (Fin 1) ↦ y 0) y • e₀) = gcoord M from funext fun y ↦ (hgrad_M y).symm] at h1
    simpa [I₀, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, dotProduct, e₀,
      EuclideanSpace.single] using congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) ↦ L e₀ 0) (h1.unique (TauCeti.Manifold.hasFDerivAt_gradCoord b
        (contMDiffAt_iff_contDiffAt.mp ((hM_cmd.of_le (by simp)).contMDiffAt.comp 0
          ((TauCeti.Manifold.contMDiffAt_normalExp b (by simp [map_zero])).of_le (by simp))))))
  have hM_crit : mvfderiv (𝓡 1) M θ₀ = 0 := TauCeti.Manifold.mgradient_eq_zero_iff.mp (by
    apply b.repr.injective; rw [← TauCeti.Manifold.gradCoord_zero_eq_repr_mgradient b
      (hM_c2.mdifferentiableAt (by simp))]; change gcoord M 0 = b.repr 0; rw [hgrad_M]; simp)
  have hθ_coe (n : ℕ) (ω : EuclideanSpace ℝ (Fin 1)) : (θ_hat n ω : ℂ) = Real.cos (Real.arctan
      (-(ω 0) / (2 * r n))) • (1 : ℂ) + Real.sin (Real.arctan (-(ω 0) / (2 * r n))) • q₀ := by
    simpa [θ_hat] using hexp_coe (WithLp.toLp 2 ![Real.arctan (-(ω 0) / (2 * r n))])
  have hθ_cont (n : ℕ) : Continuous (θ_hat n) := continuous_induced_rng.mpr (by
    change Continuous fun ω ↦ (θ_hat n ω : ℂ)
    rw [show (fun ω ↦ ((θ_hat n ω : ℂ))) = _ from funext (hθ_coe n)]; fun_prop)
  have harctan (ω : EuclideanSpace ℝ (Fin 1)) : Tendsto (fun n ↦ Real.arctan (-(ω 0) / (2 * r n)))
      atTop (𝓝 0) := by simpa only [Function.comp_def, Real.arctan_zero] using
    Real.continuous_arctan.continuousAt.tendsto.comp ((tendsto_const_nhds (x := -(ω 0))).div_atTop
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))))
  have hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P₀.real {ω | ε ≤ dist (θ_hat n ω) θ₀})
      atTop (𝓝 0) := fun ε hε ↦ tendsto_measureReal_dist_ge_of_tendsto_ae
    (fun n ↦ (hθ_cont n).measurable.aemeasurable) (ae_of_all _ fun ω ↦ by
      rw [tendsto_subtype_rng]; change Tendsto (fun n ↦ (θ_hat n ω : ℂ)) atTop (𝓝 (1 : ℂ))
      rw [show (fun n ↦ ((θ_hat n ω : ℂ))) = _ from funext fun n ↦ hθ_coe n ω]
      simpa using ((Real.continuous_cos.continuousAt.tendsto.comp (harctan ω)).smul
        (tendsto_const_nhds (x := (1 : ℂ)))).add ((Real.continuous_sin.continuousAt.tendsto.comp
          (harctan ω)).smul (tendsto_const_nhds (x := q₀)))) hε
  have hZ_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P₀.real
      {ω | ε ≤ ‖r n • gcoord (M_n n ω) (clog (θ_hat n ω))‖}) atTop (𝓝 0) := fun ε hε ↦ by
    have hZ_meas (n : ℕ) : AEMeasurable (fun ω ↦ r n • gcoord (M_n n ω) (clog (θ_hat n ω))) P₀ := by
      rw [show (fun ω ↦ r n • gcoord (M_n n ω) (clog (θ_hat n ω))) = fun ω ↦ r n • ((2 * Real.sin
        ((clog (θ_hat n ω)) 0) + (ω 0 / r n) * Real.cos ((clog (θ_hat n ω)) 0)) • e₀) from
          funext fun ω ↦ by rw [hgrad_Mn]]
      have hcm := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable).comp
        ((TauCeti.Manifold.measurable_coordLog hU b).comp (hθ_cont n).measurable)
      exact (((((Real.continuous_sin.measurable.comp hcm).const_mul 2).add (((EuclideanSpace.proj
        (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.div_const (r n)).mul
        (Real.continuous_cos.measurable.comp hcm))).smul_const e₀).const_smul (r n)).aemeasurable
    have hZ_ae : ∀ᵐ ω ∂P₀, Tendsto (fun n ↦ r n • gcoord (M_n n ω) (clog (θ_hat n ω)))
        atTop (𝓝 0) := ae_of_all _ fun ω ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(harctan ω).eventually (Metric.ball_mem_nhds 0 hr₀)] with n hn_ball
      let v_hat : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.arctan (-(ω 0) / (2 * r n))]
      have hv_norm : ‖b.repr.symm v_hat‖ < r₀ := by
        rw [b.repr.symm.norm_map, show ‖v_hat‖ = |Real.arctan (-(ω 0) / (2 * r n))| from by
          rw [PiLp.norm_eq_of_L2]; simp [v_hat, Real.sqrt_sq_eq_abs]]
        simpa [Real.dist_eq] using hn_ball
      have hzero : 2 * Real.sin (v_hat 0) + (ω 0 / r n) * Real.cos (v_hat 0) = 0 := by
        have hden : 0 < Real.sqrt (1 + (-(ω 0) / (2 * r n)) ^ 2) := by positivity
        simp only [v_hat, Matrix.cons_val_zero, Real.sin_arctan, Real.cos_arctan]
        field_simp [hden.ne', (hr_pos n).ne']; ring
      change 0 = r n • gcoord (M_n n ω) (clog (θ_hat n ω)); dsimp only [clog, θ_hat, nexp]
      rw [TauCeti.Manifold.coordLog_normalExp hU b (mem_ball_zero_iff.mpr hv_norm), hgrad_Mn,
        hzero, zero_smul, smul_zero]
    simpa only [dist_zero_right] using tendsto_measureReal_dist_ge_of_tendsto_ae hZ_meas hZ_ae hε
  have hHess_eq : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun n ↦ P₀.real
      {ω | ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δ,
        ε ≤ ‖fderiv ℝ (gcoord (M_n n ω)) v - fderiv ℝ (gcoord M) v‖}) atTop (𝓝 0) := fun ε hε ↦ by
    have hlim := tendsto_measureReal_dist_ge_of_tendsto_ae (P := P₀) (c := (0 : ℝ))
      (fun n ↦ (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.abs).div_const
        (r n)).measurable.aemeasurable) (ae_of_all _ fun ω ↦ by
      simpa [r, div_eq_mul_inv] using (tendsto_const_nhds (x := |ω 0|)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))) hε
    refine ⟨1, zero_lt_one, squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono fun ω ⟨v, _, hge⟩ ↦ ?_) hlim⟩
    change ε ≤ |(|ω 0| / r n) - 0|; rw [sub_zero, abs_of_nonneg (by positivity)]
    refine hge.trans ?_
    have hderiv_sc (a b : ℝ) : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (a * Real.sin (x 0) + b * Real.cos (x 0)) • e₀)
        (((a * Real.cos (v 0) - b * Real.sin (v 0)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap).smulRight e₀) v := by
      refine (((((Real.hasDerivAt_sin (v 0)).const_mul a).add ((Real.hasDerivAt_cos (v 0)).const_mul
        b)).comp_hasFDerivAt v (hproj_fd v)).smul_const e₀).congr_fderiv ?_
      ext w; simp [sub_eq_add_neg]
    have hfd_M : DifferentiableAt ℝ (gcoord M) v :=
      (show gcoord M = fun x ↦ (2 * Real.sin (x 0) + 0 * Real.cos (x 0)) • e₀ from funext fun x ↦
        by simp [hgrad_M x]).symm ▸ (hderiv_sc 2 0).differentiableAt
    have hfd_Mn : DifferentiableAt ℝ (gcoord (M_n n ω)) v :=
      (show gcoord (M_n n ω) = fun x ↦ (2 * Real.sin (x 0) + (ω 0 / r n) * Real.cos (x 0)) • e₀
        from funext (hgrad_Mn n ω)).symm ▸ (hderiv_sc 2 (ω 0 / r n)).differentiableAt
    rw [← (hfd_Mn.hasFDerivAt.sub hfd_M.hasFDerivAt).fderiv, show gcoord (M_n n ω) - gcoord M =
      fun x ↦ (0 * Real.sin (x 0) + (ω 0 / r n) * Real.cos (x 0)) • e₀ from by
        ext x i; simp [hgrad_Mn, hgrad_M]; ring, (by simpa using hderiv_sc 0 (ω 0 / r n) :
      HasFDerivAt (fun x ↦ (0 * Real.sin (x 0) + (ω 0 / r n) * Real.cos (x 0)) • e₀)
        (((-(ω 0 / r n) * Real.sin (v 0)) • (EuclideanSpace.proj (𝕜 := ℝ)
          (0 : Fin 1)).toContinuousLinearMap).smulRight e₀) v).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', norm_smul, Real.norm_eq_abs,
      show ‖e₀‖ = 1 by simp [e₀], mul_one, abs_mul, abs_neg, abs_div, abs_of_pos (hr_pos n)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (v 0)) (by positivity))
      (by simpa using PiLp.norm_apply_le w (0 : Fin 1)) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hCLT : TendstoInDistribution (fun n ω ↦ r n • gcoord (M_n n ω) 0) atTop id (fun _ ↦ P₀)
      P₀ := by
    have heq : (fun n ω ↦ r n • gcoord (M_n n ω) 0) = fun _ ω ↦ ω := funext fun n ↦ funext fun ω ↦
      by
        rw [hgrad_Mn]; simp only [PiLp.zero_apply, Real.sin_zero, mul_zero, Real.cos_zero,
          mul_one, zero_add, smul_smul, mul_div_cancel₀ _ (hr_pos n).ne']
        ext i; fin_cases i; simp [e₀]
    rw [heq]; exact tendstoInDistribution_const aemeasurable_id
  have hW_law : HasLaw (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (multivariateGaussian 0 (I₀⁻¹ * S₀ * I₀⁻¹.transpose))
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := hsand.symm ▸ HasLaw.id
  have hclt_coord := tendstoInDistribution_riemannian_huber_sandwich_multivariateGaussian hU b
    hI₀_unit hI₀_eq hS₀_pd.posSemidef hr_top hM_c2 hM_crit (half_pos hr₀) (Metric.ball_subset_ball
      (half_le_self hr₀.le)) (fun n ω ↦ (hMn_cmd n ω).contMDiffOn.of_le (by simp)) (fun n ↦
      (hθ_cont n).measurable.aemeasurable) hθ_cons hZ_approx hHess_eq hCLT HasLaw.id hW_law
  have hS_herm_tend : Tendsto (fun _ : ℕ ↦ P₀.real {ω | ¬ S₀.IsHermitian}) atTop (𝓝 0) := by
    have hemp : {ω : EuclideanSpace ℝ (Fin 1) | ¬ S₀.IsHermitian} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ h hS₀_pd.isHermitian
    rw [hemp]; simp only [measureReal_empty, tendsto_const_nhds]
  exact ⟨r₀, hr₀, hU, b, M, M_n, θ_hat, r, I₀, S₀, hI₀_ne_S₀, hI₀_unit, hS₀_pd, hI₀_eq, hr_top,
    hZ_approx, hclt_coord, tendstoInDistribution_riemannian_sandwich_whitened_slutsky
      (I_hat := fun _ _ ↦ I₀) (S_hat := fun _ _ ↦ S₀) b hI₀_unit hS₀_pd hclt_coord hW_law
      (fun _ ↦ aemeasurable_const) (fun _ ↦ aemeasurable_const) (fun _ _ ε hε ↦ by
        simp [hε.not_ge]) (fun _ _ ε hε ↦ by simp [hε.not_ge]) hS_herm_tend HasLaw.id⟩
end NonVacuityWitnesses
end ProbabilityTheory
end
