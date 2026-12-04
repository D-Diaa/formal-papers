module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Geometry.FractionalPerimeter.EllipticKernel

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Regular $C^{k,\gamma}$ Boundaries, Null Frontier Measure, and Riesz Mean Curvature

This module defines local $C^{k,\gamma}$ boundary regularity for open sets
$E \subseteq \mathbb{R}^d$ ($d \ge 1$, $k \ge 1$, $\gamma \in [0, 1]$) via rigid graph charts
(`MeasureTheory.HasLocalCkHolderBoundary`) and establishes two fundamental geometric-analytic
properties of regular boundaries:

1. **Null Lebesgue measure of $C^{1,0}$ frontiers**: every open set with a local $C^{k,\gamma}$
   boundary ($k \ge 1$) has $d$-dimensional Lebesgue null frontier
   (`MeasureTheory.volume_frontier_eq_zero_of_hasLocalCkHolderBoundary`).
2. **Principal-value convergence of Riesz mean curvature**: for $0 < s < \alpha$ with
   $\alpha \in (0, 1]$, every open set with a local $C^{1,\alpha}$ boundary admits a finite real
   principal-value $s$-mean curvature $\mathrm{H}_{k_{d+s}, E}(x) \in \mathbb{R}$ at every boundary
   point $x \in \partial E$
   (`MeasureTheory.exists_hasNonlocalMeanCurvature_riesz_of_hasLocalCkHolderBoundary`), so that
   `nonlocalMeanCurvatureK (rieszKernel ((d : ℝ) + s)) E x = 0` characterizes genuine
   principal-value vanishing
   (`MeasureTheory.nonlocalMeanCurvatureK_riesz_eq_zero_iff_hasNonlocalMeanCurvature`).

## Main declarations

* `MeasureTheory.HasLocalCkHolderBoundary`, `MeasureTheory.hasLocalCkHolderBoundary_def`,
  `MeasureTheory.hasLocalCkHolderBoundary_iff`
* `MeasureTheory.HasCkHolderBoundary.hasLocalCkHolderBoundary`,
  `MeasureTheory.HasLocalCkHolderBoundary.isOpen`,
  `MeasureTheory.HasLocalCkHolderBoundary.mono_order`,
  `MeasureTheory.hasLocalCkHolderBoundary_euclideanUpperHalfSpace`
* `MeasureTheory.volume_frontier_eq_zero_of_hasLocalCkHolderBoundary`,
  `MeasureTheory.volume_frontier_eq_zero_of_hasCkHolderBoundary`
* `MeasureTheory.exists_hasNonlocalMeanCurvature_riesz_of_hasLocalCkHolderBoundary`,
  `MeasureTheory.nonlocalMeanCurvatureK_riesz_eq_zero_iff_hasNonlocalMeanCurvature`
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Module PaperLib.MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal

section LocalCkHolderBoundary

variable {d : ℕ}

/-- Local $C^{k,\gamma}$ boundary regularity ($k \ge 1$, $\gamma \in [0, 1]$) for an open domain
$E \subseteq \mathbb{R}^d$ ($d > 0$): every point $z \in \partial E$ admits a local rigid graph
chart $C$ centered at $z$ matching $E$ on a boundary cylinder $\mathcal{C}_d(r_0, M)$ with
$C^{k,\gamma}$ profile bounds. -/
def HasLocalCkHolderBoundary (k : ℕ) (γ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < d ∧ 1 ≤ k ∧ 0 ≤ γ ∧ γ ≤ 1 ∧ IsOpen E ∧
  ∀ z ∈ frontier E, ∃ r₀ > 0, ∃ M > 0, ∃ C : BoundaryGraphChart d,
    C.center = z ∧ C.profile 0 = 0 ∧ ContDiff ℝ k C.profile ∧
    (∀ m ≤ k, ∀ x : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ m C.profile x‖ ≤ M) ∧
    (0 < γ → ∀ a b : EuclideanSpace ℝ (Fin (d - 1)),
      ‖iteratedFDeriv ℝ k C.profile a - iteratedFDeriv ℝ k C.profile b‖ ≤ M * ‖a - b‖ ^ γ) ∧
    C.MatchesCylinder r₀ M E

/-- Unfolding of `HasLocalCkHolderBoundary`. -/
theorem hasLocalCkHolderBoundary_def (k : ℕ) (γ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    HasLocalCkHolderBoundary k γ E ↔
      0 < d ∧ 1 ≤ k ∧ 0 ≤ γ ∧ γ ≤ 1 ∧ IsOpen E ∧
      ∀ z ∈ frontier E, ∃ r₀ > 0, ∃ M > 0, ∃ C : BoundaryGraphChart d,
        C.center = z ∧ C.profile 0 = 0 ∧ ContDiff ℝ k C.profile ∧
        (∀ m ≤ k, ∀ x : EuclideanSpace ℝ (Fin (d - 1)),
          ‖iteratedFDeriv ℝ m C.profile x‖ ≤ M) ∧
        (0 < γ → ∀ a b : EuclideanSpace ℝ (Fin (d - 1)),
          ‖iteratedFDeriv ℝ k C.profile a - iteratedFDeriv ℝ k C.profile b‖ ≤
            M * ‖a - b‖ ^ γ) ∧
        C.MatchesCylinder r₀ M E :=
  Iff.rfl

/-- Characterization of `HasLocalCkHolderBoundary`. -/
@[grind =]
theorem hasLocalCkHolderBoundary_iff {k : ℕ} {γ : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))} :
    HasLocalCkHolderBoundary k γ E ↔
      0 < d ∧ 1 ≤ k ∧ 0 ≤ γ ∧ γ ≤ 1 ∧ IsOpen E ∧
      ∀ z ∈ frontier E, ∃ r₀ > 0, ∃ M > 0, ∃ C : BoundaryGraphChart d,
        C.center = z ∧ C.profile 0 = 0 ∧ ContDiff ℝ k C.profile ∧
        (∀ m ≤ k, ∀ x : EuclideanSpace ℝ (Fin (d - 1)),
          ‖iteratedFDeriv ℝ m C.profile x‖ ≤ M) ∧
        (0 < γ → ∀ a b : EuclideanSpace ℝ (Fin (d - 1)),
          ‖iteratedFDeriv ℝ k C.profile a - iteratedFDeriv ℝ k C.profile b‖ ≤
            M * ‖a - b‖ ^ γ) ∧
        C.MatchesCylinder r₀ M E :=
  Iff.rfl

/-- Every domain with a uniform $C^{k,\gamma}$ boundary has a local $C^{k,\gamma}$ boundary. -/
theorem HasCkHolderBoundary.hasLocalCkHolderBoundary {k : ℕ} {γ r₀ M : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (h : HasCkHolderBoundary k γ r₀ M E) :
    HasLocalCkHolderBoundary k γ E := by
  rcases hasCkHolderBoundary_iff.mp h with ⟨hd, hk, hγ₀, hγ₁, hr₀, hM, hopen, hcharts⟩
  refine hasLocalCkHolderBoundary_iff.mpr ⟨hd, hk, hγ₀, hγ₁, hopen, fun z hz ↦ ?_⟩
  obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hcharts z hz
  exact ⟨r₀, hr₀, M, hM, C, hcent, h0, hcd, hbd, hhold, hmatch⟩

/-- Every domain satisfying `HasLocalCkHolderBoundary` is open. -/
theorem HasLocalCkHolderBoundary.isOpen {k : ℕ} {γ : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (h : HasLocalCkHolderBoundary k γ E) :
    IsOpen E :=
  (hasLocalCkHolderBoundary_iff.mp h).2.2.2.2.1

private lemma boundaryGraphChart_matchesCylinder_mono {d : ℕ} {C : BoundaryGraphChart d}
    {r₀ r₁ M₀ M₁ : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hr₁ : r₁ ≤ r₀) (hcyl_bound : (2 * M₁ + 2) * r₁ ≤ (2 * M₀ + 2) * r₀)
    (hmatch : C.MatchesCylinder r₀ M₀ E) :
    C.MatchesCylinder r₁ M₁ E := by
  have hsub : boundaryCylinder d r₁ M₁ ⊆ boundaryCylinder d r₀ M₀ := by
    intro y hy
    rw [mem_boundaryCylinder] at hy ⊢
    exact ⟨hy.1.trans_le hr₁, hy.2.trans_le hcyl_bound⟩
  rw [BoundaryGraphChart.matchesCylinder_iff] at hmatch ⊢
  constructor
  · have heq := congrArg (fun S ↦ S ∩ boundaryCylinder d r₁ M₁) hmatch.1
    rw [inter_assoc, inter_eq_self_of_subset_right hsub] at heq
    rw [heq]
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq]
    tauto
  · have heq := congrArg (fun S ↦ S ∩ boundaryCylinder d r₁ M₁) hmatch.2
    rw [inter_assoc, inter_eq_self_of_subset_right hsub] at heq
    rw [heq]
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq]
    tauto

/-- Monotonicity in regularity order: a local $C^{k_2,\gamma}$ boundary ($k_1 \le k_2$,
$k_1 \ge 1$) is also a local $C^{k_1,\gamma}$ boundary. -/
theorem HasLocalCkHolderBoundary.mono_order {k₁ k₂ : ℕ} {γ : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (h : HasLocalCkHolderBoundary k₂ γ E) :
    HasLocalCkHolderBoundary k₁ γ E := by
  rcases eq_or_lt_of_le hk₁₂ with rfl | hk_lt
  · exact h
  rcases hasLocalCkHolderBoundary_iff.mp h with ⟨hd, _, hγ₀, hγ₁, hopen, hcharts⟩
  refine hasLocalCkHolderBoundary_iff.mpr ⟨hd, hk₁, hγ₀, hγ₁, hopen, fun z hz ↦ ?_⟩
  obtain ⟨r₀, hr₀, M, hM, C, hcent, h0, hcd, hbd, _, hmatch⟩ := hcharts z hz
  have hk_succ : k₁ + 1 ≤ k₂ := hk_lt
  have hcd₁ : ContDiff ℝ k₁ C.profile :=
    hcd.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hk₁₂))
  have hcd_succ : ContDiff ℝ (k₁ + 1) C.profile :=
    hcd.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hk_succ))
  have hcyl_le : (2 * (2 * M) + 2) * (r₀ / 3) ≤ (2 * M + 2) * r₀ := by
    have hmul : (2 * (2 * M) + 2) * (r₀ / 3) = ((4 * M + 2) / 3) * r₀ := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (by linarith) hr₀.le
  have hmatch₁ : C.MatchesCylinder (r₀ / 3) (2 * M) E :=
    boundaryGraphChart_matchesCylinder_mono (by linarith) hcyl_le hmatch
  refine ⟨r₀ / 3, by positivity, 2 * M, by positivity, C, hcent, h0, hcd₁, ?_, ?_, hmatch₁⟩
  · intro m hm x
    exact (hbd m (hm.trans hk₁₂) x).trans (by linarith)
  · intro _hγ_pos a b
    let g := iteratedFDeriv ℝ k₁ C.profile
    rcases le_total 1 ‖a - b‖ with hab | hab
    · have ha : ‖g a‖ ≤ M := hbd k₁ hk₁₂ a
      have hb : ‖g b‖ ≤ M := hbd k₁ hk₁₂ b
      have h1 : (1 : ℝ) ≤ ‖a - b‖ ^ γ := Real.one_le_rpow hab hγ₀
      calc
        ‖g a - g b‖ ≤ ‖g a‖ + ‖g b‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add ha hb
        _ = (2 * M) * 1 := by ring
        _ ≤ (2 * M) * ‖a - b‖ ^ γ := mul_le_mul_of_nonneg_left h1 (by positivity)
    · have hk_lt_top : (k₁ : WithTop ℕ∞) < (k₁ : WithTop ℕ∞) + 1 := by
        have h1 : ((k₁ : ℕ∞) : WithTop ℕ∞) < (((k₁ + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
          WithTop.coe_lt_coe.mpr (Nat.cast_lt.mpr (by omega))
        simpa [Nat.cast_add, Nat.cast_one] using h1
      have hg_diff : Differentiable ℝ g := hcd_succ.differentiable_iteratedFDeriv hk_lt_top
      have hg_fderiv : ∀ x, ‖fderiv ℝ g x‖ ≤ M := fun x ↦ by
        rw [norm_fderiv_iteratedFDeriv]
        exact hbd (k₁ + 1) hk_succ x
      have hmvt : ‖g a - g b‖ ≤ M * ‖a - b‖ :=
        convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hg_diff x)
          (fun x _ ↦ hg_fderiv x) (mem_univ b) (mem_univ a)
      by_cases hab_ne : a = b
      · subst hab_ne
        rw [sub_self, norm_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
      · have hpos : 0 < ‖a - b‖ := norm_sub_pos_iff.mpr hab_ne
        have hrpow : ‖a - b‖ ≤ ‖a - b‖ ^ γ := by
          simpa using Real.rpow_le_rpow_of_exponent_ge hpos hab hγ₁
        calc
          ‖g a - g b‖ ≤ M * ‖a - b‖ := hmvt
          _ ≤ M * ‖a - b‖ ^ γ := mul_le_mul_of_nonneg_left hrpow hM.le
          _ ≤ (2 * M) * ‖a - b‖ ^ γ :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)

/-- For $d > 0$, $k \ge 1$, and $\gamma \in [0, 1]$, the open upper half-space $\mathbb{R}^d_+$
has a local $C^{k,\gamma}$ boundary. -/
theorem hasLocalCkHolderBoundary_euclideanUpperHalfSpace {d k : ℕ} {γ : ℝ}
    (hd : 0 < d) (hk : 1 ≤ k) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    HasLocalCkHolderBoundary k γ (euclideanUpperHalfSpace d) :=
  (hasCkHolderBoundary_euclideanUpperHalfSpace hd hk hγ₀ hγ₁ zero_lt_one
    zero_lt_one).hasLocalCkHolderBoundary

end LocalCkHolderBoundary

section NullFrontierMeasure

private lemma measurePreserving_toCoord {d : ℕ} (C : BoundaryGraphChart d) :
    MeasurePreserving C.toCoord volume volume := by
  have hsub : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x - C.center) volume volume :=
    measurePreserving_sub_right volume C.center
  have hcomp : C.toCoord = C.rotation ∘ fun x : EuclideanSpace ℝ (Fin d) ↦ x - C.center := by
    ext x i
    simp [BoundaryGraphChart.toCoord_apply]
  rw [hcomp]
  exact C.rotation.measurePreserving.comp hsub

private def toCoordHomeomorph {d : ℕ} (C : BoundaryGraphChart d) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) where
  toFun := C.toCoord
  invFun := C.fromCoord
  left_inv := C.fromCoord_toCoord
  right_inv := C.toCoord_fromCoord
  continuous_toFun := by
    simp only [BoundaryGraphChart.toCoord_def]
    fun_prop
  continuous_invFun := by
    simp only [BoundaryGraphChart.fromCoord_def]
    fun_prop

private lemma continuous_tangentialCoord (d : ℕ) :
    Continuous (@tangentialCoord d) := by
  have hfn : (@tangentialCoord d) = fun x ↦
      WithLp.toLp 2 fun i : Fin (d - 1) ↦
        x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩ :=
    funext tangentialCoord_def
  rw [hfn]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (d - 1) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  exact (EuclideanSpace.proj
    ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩ :
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous

private lemma volume_graph_toCoord_eq_zero {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : Continuous ψ) :
    volume {y : EuclideanSpace ℝ (Fin d) |
      verticalCoord (C.toCoord y) = ψ (tangentialCoord (C.toCoord y))} = 0 := by
  let E' := EuclideanSpace ℝ (Fin (d - 1))
  let S_prod : Set (ℝ × E') := {p | p.1 = ψ p.2}
  have hS_prod : MeasurableSet S_prod :=
    (isClosed_eq continuous_fst (hψ.comp continuous_snd)).measurableSet
  have hvol_prod : volume S_prod = 0 := by
    rw [Measure.volume_eq_prod ℝ E', Measure.prod_apply_symm hS_prod]
    have hslice : ∀ y' : E', volume ((fun x : ℝ ↦ (x, y')) ⁻¹' S_prod) = 0 := fun y' ↦ by
      have hset : (fun x : ℝ ↦ (x, y')) ⁻¹' S_prod = {ψ y'} := by
        ext x
        simp [S_prod]
      rw [hset, Real.volume_singleton]
    simp_rw [hslice]
    simp
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ × E' :=
    WithLp.ofLp ∘ TauCeti.PDE.euclideanSplitEquiv hd
  have hpres_Φ : MeasurePreserving Φ volume volume :=
    (WithLp.volume_preserving_ofLp ℝ E').comp (TauCeti.PDE.measurePreserving_euclideanSplitEquiv hd)
  let G : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | verticalCoord z = ψ (tangentialCoord z)}
  have hpre_Φ : Φ ⁻¹' S_prod = G := by
    ext z
    have h1 : (Φ z).1 = verticalCoord z := TauCeti.PDE.fst_euclideanSplitEquiv hd z
    have h2 : (Φ z).2 = tangentialCoord z := TauCeti.PDE.snd_euclideanSplitEquiv hd z
    simp only [mem_preimage, S_prod, G, mem_ofPred_eq, h1, h2]
  have hvol_G : volume G = 0 := by
    rw [← hpre_Φ, hpres_Φ.measure_preimage hS_prod.nullMeasurableSet, hvol_prod]
  have hpre_to : C.toCoord ⁻¹' G =
      {y : EuclideanSpace ℝ (Fin d) |
        verticalCoord (C.toCoord y) = ψ (tangentialCoord (C.toCoord y))} := by
    ext y
    simp [G]
  rw [← hpre_to, (measurePreserving_toCoord C).measure_preimage (NullMeasurableSet.of_null hvol_G),
    hvol_G]

/-- Every open set $E \subseteq \mathbb{R}^d$ with a local $C^{k,\gamma}$ boundary ($k \ge 1$) has
$d$-dimensional Lebesgue null frontier `volume (frontier E) = 0`. -/
theorem volume_frontier_eq_zero_of_hasLocalCkHolderBoundary
    {d k : ℕ} {γ : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : HasLocalCkHolderBoundary k γ E) :
    volume (frontier E) = 0 := by
  rcases hE with ⟨hd, hk, _, _, _, hcharts⟩
  have hpatch : ∀ z ∈ frontier E, ∃ r₀ > 0, volume (frontier E ∩ Metric.ball z r₀) = 0 := by
    intro z hz
    obtain ⟨r₀, hr₀, M, hM, C, hcent, _, hcd, _, _, hmatch⟩ := hcharts z hz
    refine ⟨r₀, hr₀, ?_⟩
    have hcont : Continuous C.profile :=
      (hcd.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast hk : (1 : ℕ∞) ≤ k))).continuous
    have hsub : frontier E ∩ Metric.ball z r₀ ⊆
        {y : EuclideanSpace ℝ (Fin d) |
          verticalCoord (C.toCoord y) = C.profile (tangentialCoord (C.toCoord y))} := by
      intro y hy
      rw [inter_comm, ← hcent, C.inter_ball_frontier_eq hmatch hr₀ hM.le, mem_ofPred_eq] at hy
      exact hy.2
    exact measure_mono_null hsub (volume_graph_toCoord_eq_zero hd C hcont)
  choose r hr_pos hr_null using fun z : frontier E ↦ hpatch z.1 z.2
  obtain ⟨s, hs_count, hs_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun z : frontier E ↦ Metric.ball z.1 (r z))
      (fun _ ↦ Metric.isOpen_ball)
  have hfrontier_sub : frontier E ⊆ ⋃ z ∈ s, frontier E ∩ Metric.ball z.1 (r z) := by
    intro y hy
    have hy_mem : y ∈ ⋃ z : frontier E, Metric.ball z.1 (r z) :=
      mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
    rw [← hs_cov] at hy_mem
    rcases mem_iUnion₂.mp hy_mem with ⟨z, hzs, hyb⟩
    exact mem_iUnion₂.mpr ⟨z, hzs, hy, hyb⟩
  exact measure_mono_null hfrontier_sub
    ((measure_biUnion_null_iff hs_count).mpr fun z _ ↦ hr_null z)

/-- Every domain with a uniform $C^{k,\gamma}$ boundary ($k \ge 1$) has Lebesgue null frontier. -/
theorem volume_frontier_eq_zero_of_hasCkHolderBoundary
    {d k : ℕ} {γ r₀ M : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : HasCkHolderBoundary k γ r₀ M E) :
    volume (frontier E) = 0 :=
  volume_frontier_eq_zero_of_hasLocalCkHolderBoundary hE.hasLocalCkHolderBoundary

end NullFrontierMeasure

section RieszMeanCurvatureConvergence

private lemma tangentialCoord_neg {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    tangentialCoord (-w) = -tangentialCoord w := by
  ext i
  simp

private lemma verticalCoord_neg {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    verticalCoord (-w) = -verticalCoord w := by
  simp [verticalCoord_apply_of_pos hd]

private lemma integrable_cusp_domination {d : ℕ} (hd : 0 < d) {s α : ℝ}
    (hsα : s < α) (hα₀ : 0 ≤ α) (r₀ : ℝ) {M : ℝ} (hM : 0 < M)
    (C : BoundaryGraphChart d)
    (L : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] ℝ) :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        if ‖tangentialCoord (C.toCoord y)‖ < r₀ ∧
            |verticalCoord (C.toCoord y) - L (tangentialCoord (C.toCoord y))| ≤
              M * ‖tangentialCoord (C.toCoord y)‖ ^ (1 + α) ∧
            tangentialCoord (C.toCoord y) ≠ 0
        then 2 * ‖tangentialCoord (C.toCoord y)‖ ^ (-((d : ℝ) + s))
        else 0)
      volume := by
  let E' := EuclideanSpace ℝ (Fin (d - 1))
  let g_prod : ℝ × E' → ℝ := fun p ↦
    if ‖p.2‖ < r₀ ∧ |p.1 - L p.2| ≤ M * ‖p.2‖ ^ (1 + α) ∧ p.2 ≠ 0
    then 2 * ‖p.2‖ ^ (-((d : ℝ) + s))
    else 0
  have hg_set : MeasurableSet
      {p : ℝ × E' | ‖p.2‖ < r₀ ∧ |p.1 - L p.2| ≤ M * ‖p.2‖ ^ (1 + α) ∧ p.2 ≠ 0} := by
    have h1 : MeasurableSet {p : ℝ × E' | ‖p.2‖ < r₀} :=
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).measurableSet
    have h2 : MeasurableSet {p : ℝ × E' | |p.1 - L p.2| ≤ M * ‖p.2‖ ^ (1 + α)} :=
      (isClosed_le
        (continuous_abs.comp (continuous_fst.sub (L.continuous.comp continuous_snd)))
        (continuous_const.mul ((continuous_norm.comp continuous_snd).rpow_const
          (fun _ ↦ Or.inr (by linarith))))).measurableSet
    have h3 : MeasurableSet {p : ℝ × E' | p.2 ≠ 0} :=
      (isOpen_ne.preimage continuous_snd).measurableSet
    exact h1.inter (h2.inter h3)
  have hg_meas : Measurable g_prod :=
    Measurable.piecewise hg_set (by fun_prop) measurable_const
  have hg_nonneg : ∀ p : ℝ × E', 0 ≤ g_prod p := fun p ↦ by
    dsimp only [g_prod]
    split_ifs
    · positivity
    · exact le_rfl
  have hg_int : Integrable g_prod volume := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h_enorm : (fun p : ℝ × E' ↦ ‖g_prod p‖ₑ) = fun p ↦ ENNReal.ofReal (g_prod p) := by
      ext p
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg p)]
    rw [h_enorm, Measure.volume_eq_prod ℝ E']
    change (∫⁻ p : ℝ × E', (ENNReal.ofReal ∘ g_prod) p ∂(volume.prod volume)) < ⊤
    rw [lintegral_prod_symm _ (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable]
    let q : ℝ := -(Module.finrank ℝ E' : ℝ) + (α - s)
    have hslice : ∀ z' : E',
        (∫⁻ t : ℝ, ENNReal.ofReal (g_prod (t, z'))) ≤
          (Metric.ball (0 : E') r₀).indicator
            (fun w : E' ↦ ENNReal.ofReal (4 * M) * ENNReal.ofReal (‖w‖ ^ q)) z' := by
      intro z'
      by_cases hz' : ‖z'‖ < r₀ ∧ z' ≠ 0
      · rcases hz' with ⟨hz'_ball, hz'_ne⟩
        have hz'_mem : z' ∈ Metric.ball (0 : E') r₀ := mem_ball_zero_iff.mpr hz'_ball
        rw [indicator_of_mem hz'_mem]
        let R : ℝ := M * ‖z'‖ ^ (1 + α)
        have : 0 ≤ R := by positivity
        have hind_eq : (fun t : ℝ ↦ ENNReal.ofReal (g_prod (t, z'))) =
            (Set.Icc (L z' - R) (L z' + R)).indicator
              (fun _ ↦ ENNReal.ofReal (2 * ‖z'‖ ^ (-((d : ℝ) + s)))) := by
          ext t
          dsimp only [g_prod]
          have hmem_iff : |t - L z'| ≤ R ↔ t ∈ Set.Icc (L z' - R) (L z' + R) := by
            rw [abs_sub_le_iff, mem_Icc]
            constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> linarith
          by_cases ht : t ∈ Set.Icc (L z' - R) (L z' + R)
          · have habs : |t - L z'| ≤ R := hmem_iff.mpr ht
            simp [hz'_ball, hz'_ne, ht, R, habs]
          · have habs : ¬ |t - L z'| ≤ R := fun h ↦ ht (hmem_iff.mp h)
            simp [ht, R, habs]
        rw [hind_eq, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
        have hlen : (L z' + R) - (L z' - R) = 2 * M * ‖z'‖ ^ (1 + α) := by
          dsimp only [R]
          ring
        rw [hlen, ← ENNReal.ofReal_mul (by positivity)]
        have hnorm_pos : 0 < ‖z'‖ := norm_pos_iff.mpr hz'_ne
        have hfin : (Module.finrank ℝ E' : ℝ) = (d : ℝ) - 1 := by
          rw [finrank_euclideanSpace_fin, Nat.cast_sub hd, Nat.cast_one]
        have hexp : -((d : ℝ) + s) + (1 + α) = q := by
          dsimp only [q]
          linarith
        have hmul_eq : (2 * ‖z'‖ ^ (-((d : ℝ) + s))) * (2 * M * ‖z'‖ ^ (1 + α)) =
            (4 * M) * (‖z'‖ ^ (-((d : ℝ) + s)) * ‖z'‖ ^ (1 + α)) := by
          ring
        rw [hmul_eq, ← Real.rpow_add hnorm_pos, hexp, ENNReal.ofReal_mul (by positivity)]
      · have h0 : ∀ t : ℝ, ENNReal.ofReal (g_prod (t, z')) = 0 := by
          intro t
          have hfalse : ¬ (‖z'‖ < r₀ ∧ |t - L z'| ≤ M * ‖z'‖ ^ (1 + α) ∧ z' ≠ 0) :=
            fun ⟨h1, _, h3⟩ ↦ hz' ⟨h1, h3⟩
          simp [g_prod, hfalse]
        simp_rw [h0]
        simp
    have hq_lt : -(Module.finrank ℝ E' : ℝ) < q := by
      dsimp only [q]
      linarith
    have hrpow_int : IntegrableOn (fun w : E' ↦ ‖w‖ ^ q) (Metric.ball 0 r₀) volume :=
      TauCeti.integrableOn_norm_rpow_ball hq_lt
    have hrpow_lt_top :
        (∫⁻ w in Metric.ball (0 : E') r₀, ENNReal.ofReal (‖w‖ ^ q)) < ⊤ := by
      have hfi := hrpow_int.2
      rw [HasFiniteIntegral] at hfi
      have h_eq : (fun w : E' ↦ ENNReal.ofReal (‖w‖ ^ q)) = fun w ↦ ‖‖w‖ ^ q‖ₑ := by
        ext w
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)]
      rwa [h_eq]
    calc
      ∫⁻ z' : E', ∫⁻ t : ℝ, ENNReal.ofReal (g_prod (t, z'))
          ≤ ∫⁻ z' : E', (Metric.ball (0 : E') r₀).indicator
              (fun w : E' ↦ ENNReal.ofReal (4 * M) * ENNReal.ofReal (‖w‖ ^ q)) z' :=
            lintegral_mono hslice
      _ = ∫⁻ z' in Metric.ball (0 : E') r₀,
              ENNReal.ofReal (4 * M) * ENNReal.ofReal (‖z'‖ ^ q) :=
            lintegral_indicator measurableSet_ball _
      _ = ENNReal.ofReal (4 * M) *
              ∫⁻ z' in Metric.ball (0 : E') r₀, ENNReal.ofReal (‖z'‖ ^ q) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (by fun_prop))
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrpow_lt_top
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ × E' :=
    WithLp.ofLp ∘ TauCeti.PDE.euclideanSplitEquiv hd
  have hpres_Φ : MeasurePreserving Φ volume volume :=
    (WithLp.volume_preserving_ofLp ℝ E').comp (TauCeti.PDE.measurePreserving_euclideanSplitEquiv hd)
  have hemb_Φ : MeasurableEmbedding Φ :=
    (WithLp.homeomorphProd 2 ℝ E').measurableEmbedding.comp
      (TauCeti.PDE.euclideanSplitEquiv hd).toHomeomorph.measurableEmbedding
  let Ψ : EuclideanSpace ℝ (Fin d) → ℝ × E' := Φ ∘ C.toCoord
  have hpres_Ψ : MeasurePreserving Ψ volume volume :=
    hpres_Φ.comp (measurePreserving_toCoord C)
  have hemb_Ψ : MeasurableEmbedding Ψ :=
    hemb_Φ.comp (toCoordHomeomorph C).measurableEmbedding
  have hcomp_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦
      if ‖tangentialCoord (C.toCoord y)‖ < r₀ ∧
          |verticalCoord (C.toCoord y) - L (tangentialCoord (C.toCoord y))| ≤
            M * ‖tangentialCoord (C.toCoord y)‖ ^ (1 + α) ∧
          tangentialCoord (C.toCoord y) ≠ 0
      then 2 * ‖tangentialCoord (C.toCoord y)‖ ^ (-((d : ℝ) + s))
      else 0) = g_prod ∘ Ψ := by
    ext y
    have h1 : (Ψ y).1 = verticalCoord (C.toCoord y) :=
      TauCeti.PDE.fst_euclideanSplitEquiv hd (C.toCoord y)
    have h2 : (Ψ y).2 = tangentialCoord (C.toCoord y) :=
      TauCeti.PDE.snd_euclideanSplitEquiv hd (C.toCoord y)
    dsimp only [Function.comp_def, g_prod]
    rw [h1, h2]
  rw [hcomp_eq]
  exact (hpres_Ψ.integrable_comp_emb hemb_Ψ).mpr hg_int

private lemma setIntegral_tangentHalfSpace_annulus_eq_zero {d : ℕ} (hd : 0 < d) (s : ℝ)
    (C : BoundaryGraphChart d) (L : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] ℝ)
    (r₀ ε : ℝ) :
    (∫ y in Metric.ball C.center r₀ \ Metric.ball C.center ε,
      signedCharacteristic
        {w : EuclideanSpace ℝ (Fin d) |
          L (tangentialCoord (C.toCoord w)) < verticalCoord (C.toCoord w)} y *
        rieszKernel ((d : ℝ) + s) (C.center - y)) = 0 := by
  let x := C.center
  let H_tan : Set (EuclideanSpace ℝ (Fin d)) :=
    {w | L (tangentialCoord (C.toCoord w)) < verticalCoord (C.toCoord w)}
  let P : Set (EuclideanSpace ℝ (Fin d)) :=
    {w | verticalCoord (C.toCoord w) = L (tangentialCoord (C.toCoord w))}
  have hP_null : volume P = 0 := volume_graph_toCoord_eq_zero hd C L.continuous
  let σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ 2 • x - y
  have hσ_inv : Function.Involutive σ := fun y ↦ by
    dsimp only [σ]
    abel
  have hpres_σ : MeasurePreserving σ volume volume := by
    have hcomp : σ = (fun w : EuclideanSpace ℝ (Fin d) ↦ 2 • x + w) ∘ (fun y ↦ -y) := by
      ext y i
      simp [σ, sub_eq_add_neg]
    rw [hcomp]
    exact (measurePreserving_add_left volume (2 • x)).comp (Measure.measurePreserving_neg volume)
  have hemb_σ : MeasurableEmbedding σ := by
    let e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
      { toFun := σ
        invFun := σ
        left_inv := hσ_inv
        right_inv := hσ_inv
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact e.measurableEmbedding
  let A : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x r₀ \ Metric.ball x ε
  have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hσ_pre : σ ⁻¹' A = A := by
    ext y
    have hdist : ∀ r : ℝ, σ y ∈ Metric.ball x r ↔ y ∈ Metric.ball x r := fun r ↦ by
      rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm]
      have hsub : σ y - x = -(y - x) := by
        dsimp only [σ]
        abel
      rw [hsub, norm_neg]
    simp only [A, mem_preimage, Set.mem_sdiff, hdist]
  have hσ_ae : ∀ᵐ y ∂volume,
      signedCharacteristic H_tan (σ y) * rieszKernel ((d : ℝ) + s) (x - σ y) =
        -(signedCharacteristic H_tan y * rieszKernel ((d : ℝ) + s) (x - y)) := by
    filter_upwards [compl_mem_ae_iff.mpr hP_null] with y hyP
    rw [mem_compl_iff, mem_ofPred_eq] at hyP
    have hsub_x : x - σ y = -(x - y) := by
      dsimp only [σ]
      abel
    have hto : C.toCoord (σ y) = -C.toCoord y := by
      have hsub_c : σ y - x = -(y - x) := by
        dsimp only [σ]
        abel
      rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply]
      change C.rotation (σ y - x) = -C.rotation (y - x)
      rw [hsub_c, map_neg]
    have hL_neg : L (tangentialCoord (C.toCoord (σ y))) =
        -L (tangentialCoord (C.toCoord y)) := by
      rw [hto, tangentialCoord_neg, map_neg]
    have hv_neg : verticalCoord (C.toCoord (σ y)) =
        -verticalCoord (C.toCoord y) := by
      rw [hto, verticalCoord_neg hd]
    have hsgn : signedCharacteristic H_tan (σ y) = -signedCharacteristic H_tan y := by
      rcases lt_or_gt_of_ne hyP with hlt | hgt
      · have hy_not : y ∉ H_tan := by
          simp only [H_tan, mem_ofPred_eq, not_lt]
          exact hlt.le
        have hσ_mem : σ y ∈ H_tan := by
          simp only [H_tan, mem_ofPred_eq, hL_neg, hv_neg, neg_lt_neg_iff]
          exact hlt
        rw [signedCharacteristic_of_mem hσ_mem, signedCharacteristic_of_notMem hy_not]
      · have hy_mem : y ∈ H_tan := hgt
        have hσ_not : σ y ∉ H_tan := by
          simp only [H_tan, mem_ofPred_eq, hL_neg, hv_neg, not_lt, neg_le_neg_iff]
          exact hgt.le
        rw [signedCharacteristic_of_notMem hσ_not, signedCharacteristic_of_mem hy_mem, neg_neg]
    rw [hsgn, hsub_x, rieszKernel_neg ((d : ℝ) + s), neg_mul]
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ signedCharacteristic H_tan y * rieszKernel ((d : ℝ) + s) (x - y)
  have hint_eq : (∫ y in A, g y) = -∫ y in A, g y := by
    calc
      ∫ y in A, g y
          = ∫ y in σ ⁻¹' A, g (σ y) := (hpres_σ.setIntegral_preimage_emb hemb_σ g A).symm
      _ = ∫ y in A, g (σ y) := by rw [hσ_pre]
      _ = ∫ y in A, -g y := setIntegral_congr_ae hA_meas (hσ_ae.mono fun y hy _ ↦ hy)
      _ = -∫ y in A, g y := integral_neg g
  change (∫ y in A, g y) = 0
  linarith

private lemma taylor_profile_sub_fderiv_zero {d : ℕ} {α M : ℝ}
    (hα₀ : 0 ≤ α) (hM : 0 ≤ M)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ0 : ψ 0 = 0)
    (hcd : ContDiff ℝ 1 ψ)
    (hhold : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)),
      ‖iteratedFDeriv ℝ 1 ψ a - iteratedFDeriv ℝ 1 ψ b‖ ≤ M * ‖a - b‖ ^ α)
    (z' : EuclideanSpace ℝ (Fin (d - 1))) :
    |ψ z' - fderiv ℝ ψ 0 z'| ≤ M * ‖z'‖ ^ (1 + α) := by
  let L := fderiv ℝ ψ 0
  let φ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun w ↦ ψ w - L w
  have hψ_diff : Differentiable ℝ ψ := hcd.differentiable (by simp)
  have hφ_diff : Differentiable ℝ φ := hψ_diff.sub L.differentiable
  have hφ_fderiv : ∀ w, fderiv ℝ φ w = fderiv ℝ ψ w - L := fun w ↦ by
    have hd1 : HasFDerivAt ψ (fderiv ℝ ψ w) w := (hψ_diff w).hasFDerivAt
    have hd2 : HasFDerivAt L L w := L.hasFDerivAt
    exact (hd1.sub hd2).fderiv
  have hbound : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ‖z'‖,
      ‖fderiv ℝ φ w‖ ≤ M * ‖z'‖ ^ α := fun w hw ↦ by
    rw [mem_closedBall_zero_iff] at hw
    rw [hφ_fderiv w]
    have hsub : fderiv ℝ ψ w - L =
        (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin (d - 1))) ℝ)
          (iteratedFDeriv ℝ 1 ψ w - iteratedFDeriv ℝ 1 ψ 0) := by
      ext v
      simp [L, iteratedFDeriv_one_apply]
    rw [hsub, LinearIsometryEquiv.norm_map]
    have hle1 := hhold w 0
    rw [sub_zero] at hle1
    have hrpow : ‖w‖ ^ α ≤ ‖z'‖ ^ α :=
      Real.rpow_le_rpow (norm_nonneg w) hw hα₀
    exact hle1.trans (mul_le_mul_of_nonneg_left hrpow hM)
  have hconv : Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ‖z'‖) :=
    convex_closedBall 0 ‖z'‖
  have hmvt : ‖φ z' - φ 0‖ ≤ (M * ‖z'‖ ^ α) * ‖z' - 0‖ :=
    hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hφ_diff w) hbound (mem_closedBall_self (norm_nonneg z'))
      (mem_closedBall_zero_iff.mpr le_rfl)
  have hφ0 : φ 0 = 0 := by simp [φ, hψ0]
  rw [hφ0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
  rcases eq_or_ne z' 0 with rfl | hz'
  · rw [hψ0, map_zero, sub_zero, norm_zero, abs_zero]
    exact mul_nonneg hM (Real.rpow_nonneg le_rfl _)
  · have hpos : 0 < ‖z'‖ := norm_pos_iff.mpr hz'
    have hpow : ‖z'‖ ^ α * ‖z'‖ = ‖z'‖ ^ (1 + α) := by
      rw [add_comm, Real.rpow_add hpos, Real.rpow_one]
    rwa [mul_assoc, hpow] at hmvt

/-- If $0 < s < \alpha$ and $E \subseteq \mathbb{R}^d$ has a local $C^{1,\alpha}$ boundary, then
the principal-value $s$-mean curvature $\mathrm{H}_{k_{d+s}, E}(x)$ exists as a finite real number
at every $x \in \partial E$. -/
theorem exists_hasNonlocalMeanCurvature_riesz_of_hasLocalCkHolderBoundary
    {d : ℕ} {s α : ℝ} (hs0 : 0 < s) (hsα : s < α)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : HasLocalCkHolderBoundary 1 α E)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier E) :
    ∃ H : ℝ,
      HasNonlocalMeanCurvature (rieszKernel (d := d) ((d : ℝ) + s)) E x (H : EReal) := by
  rcases hE with ⟨hd, _, hα₀, _, hopen, hcharts⟩
  obtain ⟨r₀, hr₀, M, hM, C, hcent, h0, hcd, _, hhold, hmatch⟩ := hcharts x hx
  have hα_pos : 0 < α := hs0.trans hsα
  have hhold' := hhold hα_pos
  let L : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] ℝ := fderiv ℝ C.profile 0
  let H_tan : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | L (tangentialCoord (C.toCoord y)) < verticalCoord (C.toCoord y)}
  have hH_tan_open : IsOpen H_tan := by
    have hcont1 : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        L (tangentialCoord (C.toCoord y)) :=
      L.continuous.comp ((continuous_tangentialCoord d).comp (toCoordHomeomorph C).continuous)
    have hcont2 : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        verticalCoord (C.toCoord y) :=
      (continuous_verticalCoord d).comp (toCoordHomeomorph C).continuous
    exact isOpen_lt hcont1 hcont2
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ signedCharacteristic E y * rieszKernel ((d : ℝ) + s) (x - y)
  let f_tan : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ signedCharacteristic H_tan y * rieszKernel ((d : ℝ) + s) (x - y)
  let diff_fn : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦
      (signedCharacteristic E y - signedCharacteristic H_tan y) *
        rieszKernel ((d : ℝ) + s) (x - y)
  let h_trunc : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ε y ↦ (Metric.ball x r₀ \ Metric.ball x ε).indicator diff_fn y
  let h_lim : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Metric.ball x r₀ \ {x}).indicator diff_fn
  let dom : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    if ‖tangentialCoord (C.toCoord y)‖ < r₀ ∧
        |verticalCoord (C.toCoord y) - L (tangentialCoord (C.toCoord y))| ≤
          M * ‖tangentialCoord (C.toCoord y)‖ ^ (1 + α) ∧
        tangentialCoord (C.toCoord y) ≠ 0
    then 2 * ‖tangentialCoord (C.toCoord y)‖ ^ (-((d : ℝ) + s))
    else 0
  have hdom_nonneg : ∀ y, 0 ≤ dom y := fun y ↦ by
    dsimp only [dom]
    split_ifs
    · positivity
    · exact le_rfl
  have hdom_int : Integrable dom volume :=
    integrable_cusp_domination hd hsα hα₀ r₀ hM C L
  have h_meas : ∀ ε : ℝ, AEStronglyMeasurable (h_trunc ε) volume := by
    intro ε
    have hE_meas : Measurable (signedCharacteristic E) :=
      measurable_signedCharacteristic hopen.measurableSet
    have hH_meas : Measurable (signedCharacteristic H_tan) :=
      measurable_signedCharacteristic hH_tan_open.measurableSet
    have hK_meas : Measurable
        (fun y : EuclideanSpace ℝ (Fin d) ↦ rieszKernel ((d : ℝ) + s) (x - y)) :=
      (isEllipticFractionalKernel_riesz d s).measurable.comp (measurable_const.sub measurable_id)
    exact (((hE_meas.sub hH_meas).mul hK_meas).indicator
      (measurableSet_ball.diff measurableSet_ball)).aestronglyMeasurable
  have hdiff_x : diff_fn x = 0 := by
    have hne : -((d : ℝ) + s) ≠ 0 := by linarith
    have hrpow : (0 : ℝ) ^ (-((d : ℝ) + s)) = 0 := Real.zero_rpow hne
    dsimp only [diff_fn]
    rw [rieszKernel_apply, sub_self, norm_zero, hrpow, mul_zero]
  have h_bound : ∀ ε : ℝ, ∀ y : EuclideanSpace ℝ (Fin d), ‖h_trunc ε y‖ ≤ dom y := by
    intro ε y
    dsimp only [h_trunc]
    by_cases hy : y ∈ Metric.ball x r₀ \ Metric.ball x ε
    · rw [indicator_of_mem hy]
      rcases hy with ⟨hy_ball, _⟩
      by_cases hyx : y = x
      · rw [hyx, hdiff_x, norm_zero]
        exact hdom_nonneg x
      · have hy_cyl : C.toCoord y ∈ boundaryCylinder d r₀ M :=
          C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le (hcent.symm ▸ hy_ball)
        let z := C.toCoord y
        let z' := tangentialCoord z
        let z_d := verticalCoord z
        have hz'_lt : ‖z'‖ < r₀ := (mem_boundaryCylinder.mp hy_cyl).1
        have hmem_E : y ∈ E ↔ C.profile z' < z_d := by
          have h1 : C.toCoord y ∈ C.toCoord '' E ∩ boundaryCylinder d r₀ M ↔
              C.toCoord y ∈ {w | w ∈ boundaryCylinder d r₀ M ∧
                C.profile (tangentialCoord w) < verticalCoord w} := by
            rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1]
          simp only [mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord, mem_ofPred_eq] at h1
          exact ⟨fun hyE ↦ (h1.mp ⟨hyE, hy_cyl⟩).2, fun hlt ↦ (h1.mpr ⟨hy_cyl, hlt⟩).1⟩
        have hmem_H : y ∈ H_tan ↔ L z' < z_d := Iff.rfl
        by_cases hsgn : signedCharacteristic E y = signedCharacteristic H_tan y
        · simp [diff_fn, hsgn, hdom_nonneg y]
        · have hne_iff : ¬ ((C.profile z' < z_d) ↔ (L z' < z_d)) := by
            intro hiff
            have hy_iff : y ∈ E ↔ y ∈ H_tan := hmem_E.trans (hiff.trans hmem_H.symm)
            by_cases hyE : y ∈ E
            · exact hsgn (by
                rw [signedCharacteristic_of_mem hyE, signedCharacteristic_of_mem (hy_iff.mp hyE)])
            · exact hsgn (by
                rw [signedCharacteristic_of_notMem hyE,
                  signedCharacteristic_of_notMem (fun h ↦ hyE (hy_iff.mpr h))])
          have hz'_ne : z' ≠ 0 := by
            intro hz0
            have hprof0 : C.profile z' = 0 := by rw [hz0, h0]
            have hL0 : L z' = 0 := by rw [hz0, L.map_zero]
            exact hne_iff (by rw [hprof0, hL0])
          have hcusp : |z_d - L z'| ≤ M * ‖z'‖ ^ (1 + α) := by
            have hbtw : |z_d - L z'| ≤ |C.profile z' - L z'| := by
              by_cases h1 : C.profile z' < z_d
              · have h2 : ¬ L z' < z_d := fun h2 ↦ hne_iff ⟨fun _ ↦ h2, fun _ ↦ h1⟩
                rw [not_lt] at h2
                rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_neg (sub_neg.mpr (h1.trans_le h2))]
                linarith
              · have h2 : L z' < z_d := by
                  by_contra h2
                  exact hne_iff ⟨fun ha ↦ absurd ha h1, fun hb ↦ absurd hb h2⟩
                rw [not_lt] at h1
                rw [abs_of_pos (sub_pos.mpr h2), abs_of_pos (sub_pos.mpr (h2.trans_le h1))]
                linarith
            exact hbtw.trans (taylor_profile_sub_fderiv_zero hα₀ hM.le h0 hcd hhold' z')
          have hdom_eq : dom y = 2 * ‖z'‖ ^ (-((d : ℝ) + s)) := by
            dsimp only [dom]
            split_ifs with h
            · rfl
            · exact absurd ⟨hz'_lt, hcusp, hz'_ne⟩ h
          rw [hdom_eq]
          have hnorm_z : ‖z‖ = ‖x - y‖ := by
            dsimp only [z]
            rw [BoundaryGraphChart.toCoord_apply, C.rotation.norm_map, hcent,
              ← neg_sub x y, norm_neg]
          have hz'_pos : 0 < ‖z'‖ := norm_pos_iff.mpr hz'_ne
          have hz'_le_xy : ‖z'‖ ≤ ‖x - y‖ := hnorm_z ▸ norm_tangentialCoord_le z
          have hrpow_le : ‖x - y‖ ^ (-((d : ℝ) + s)) ≤ ‖z'‖ ^ (-((d : ℝ) + s)) :=
            Real.rpow_le_rpow_of_nonpos hz'_pos hz'_le_xy (by linarith)
          have hsgn_le : |signedCharacteristic E y - signedCharacteristic H_tan y| ≤ 2 := by
            calc
              |signedCharacteristic E y - signedCharacteristic H_tan y|
                  ≤ |signedCharacteristic E y| + |signedCharacteristic H_tan y| := abs_sub _ _
              _ = 1 + 1 := by rw [abs_signedCharacteristic, abs_signedCharacteristic]
              _ = 2 := by norm_num
          have hK_nn : 0 ≤ rieszKernel ((d : ℝ) + s) (x - y) :=
            rieszKernel_nonneg ((d : ℝ) + s) (x - y)
          dsimp only [diff_fn]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
          calc
            |signedCharacteristic E y - signedCharacteristic H_tan y| *
              rieszKernel ((d : ℝ) + s) (x - y)
                ≤ 2 * rieszKernel ((d : ℝ) + s) (x - y) := mul_le_mul_of_nonneg_right hsgn_le hK_nn
            _ = 2 * ‖x - y‖ ^ (-((d : ℝ) + s)) := by rw [rieszKernel_apply]
            _ ≤ 2 * ‖z'‖ ^ (-((d : ℝ) + s)) :=
              mul_le_mul_of_nonneg_left hrpow_le zero_le_two
    · rw [indicator_of_notMem hy, norm_zero]
      exact hdom_nonneg y
  have h_lim_pt : ∀ y : EuclideanSpace ℝ (Fin d),
      Tendsto (fun ε ↦ h_trunc ε y) (nhdsWithin 0 (Set.Ioi 0)) (nhds (h_lim y)) := by
    intro y
    by_cases hyx : y = x
    · rw [hyx]
      have hconst : (fun ε ↦ h_trunc ε x) = fun _ ↦ 0 := by
        ext ε
        dsimp only [h_trunc]
        by_cases h : x ∈ Metric.ball x r₀ \ Metric.ball x ε
        · rw [indicator_of_mem h, hdiff_x]
        · rw [indicator_of_notMem h]
      have hx_lim : h_lim x = 0 := by simp [h_lim]
      rw [hconst, hx_lim]
      exact tendsto_const_nhds
    · have hdist : 0 < dist y x := dist_pos.mpr hyx
      have hev : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), h_trunc ε y = h_lim y := by
        filter_upwards [Ioo_mem_nhdsGT hdist] with ε hε
        have hy_not_ball : y ∉ Metric.ball x ε := by
          rw [mem_ball, not_lt]
          exact hε.2.le
        by_cases hy0 : y ∈ Metric.ball x r₀
        · have h1 : y ∈ Metric.ball x r₀ \ Metric.ball x ε := ⟨hy0, hy_not_ball⟩
          have h2 : y ∈ Metric.ball x r₀ \ {x} := ⟨hy0, hyx⟩
          simp [h_trunc, h_lim, h1, h2]
        · have h1 : y ∉ Metric.ball x r₀ \ Metric.ball x ε := fun h ↦ hy0 h.1
          have h2 : y ∉ Metric.ball x r₀ \ {x} := fun h ↦ hy0 h.1
          simp [h_trunc, h_lim, h1, h2]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htend_loc : Tendsto (fun ε ↦ ∫ y, h_trunc ε y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ y, h_lim y)) :=
    tendsto_integral_filter_of_dominated_convergence dom
      (Eventually.of_forall h_meas)
      (Eventually.of_forall fun ε ↦ Eventually.of_forall (h_bound ε))
      hdom_int
      (Eventually.of_forall h_lim_pt)
  let I_tail : ℝ := ∫ y in (Metric.ball x r₀)ᶜ, f y
  let H : ℝ := (∫ y, h_lim y) + I_tail
  refine ⟨H, ?_⟩
  rw [hasNonlocalMeanCurvature_iff]
  have hev_trunc : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      truncNonlocalMeanCurvature (rieszKernel (d := d) ((d : ℝ) + s)) E x ε =
        (∫ y, h_trunc ε y) + I_tail := by
    filter_upwards [Ioo_mem_nhdsGT hr₀] with ε hε
    rcases hε with ⟨hε0, hεr₀⟩
    let A : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x r₀ \ Metric.ball x ε
    have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
    have hcompl_eq : (Metric.ball x ε)ᶜ = A ∪ (Metric.ball x r₀)ᶜ := by
      ext y
      simp only [A, mem_compl_iff, mem_union, Set.mem_sdiff]
      by_cases hy : y ∈ Metric.ball x r₀
      · simp [hy]
      · have hyε : y ∉ Metric.ball x ε := fun h ↦ hy (Metric.ball_subset_ball hεr₀.le h)
        simp [hy, hyε]
    have hdisj : Disjoint A (Metric.ball x r₀)ᶜ :=
      Set.disjoint_left.mpr fun y hy1 hy2 ↦ hy2 hy1.1
    have hf_compl : IntegrableOn f (Metric.ball x ε)ᶜ volume :=
      integrableOn_signedCharacteristic_mul_kernel_compl_ball hs0
        (isEllipticFractionalKernel_riesz d s) hopen.measurableSet x hε0
    have hf_A : IntegrableOn f A volume := hf_compl.mono_set (fun _ h ↦ h.2)
    have hf_tail : IntegrableOn f (Metric.ball x r₀)ᶜ volume :=
      integrableOn_signedCharacteristic_mul_kernel_compl_ball hs0
        (isEllipticFractionalKernel_riesz d s) hopen.measurableSet x hr₀
    have htan_compl : IntegrableOn f_tan (Metric.ball x ε)ᶜ volume :=
      integrableOn_signedCharacteristic_mul_kernel_compl_ball hs0
        (isEllipticFractionalKernel_riesz d s) hH_tan_open.measurableSet x hε0
    have htan_A : IntegrableOn f_tan A volume := htan_compl.mono_set (fun _ h ↦ h.2)
    have hsplit_union : (∫ y in (Metric.ball x ε)ᶜ, f y) =
        (∫ y in A, f y) + (∫ y in (Metric.ball x r₀)ᶜ, f y) := by
      rw [hcompl_eq]
      exact setIntegral_union hdisj isOpen_ball.isClosed_compl.measurableSet hf_A hf_tail
    have hdiff_eq : (fun y ↦ f y - f_tan y) = diff_fn := by
      ext y
      dsimp only [f, f_tan, diff_fn]
      ring
    have hloc_eq : (∫ y, h_trunc ε y) = (∫ y in A, f y) - (∫ y in A, f_tan y) := by
      rw [integral_indicator hA_meas, ← integral_sub hf_A htan_A, hdiff_eq]
    have htan_zero : (∫ y in A, f_tan y) = 0 := by
      simpa [A, f_tan, hcent] using setIntegral_tangentHalfSpace_annulus_eq_zero hd s C L r₀ ε
    rw [truncNonlocalMeanCurvature_def]
    change (∫ y in (Metric.ball x ε)ᶜ, f y) = (∫ y, h_trunc ε y) + I_tail
    rw [hsplit_union, hloc_eq, htan_zero, sub_zero]
  have htend_real : Tendsto
      (fun ε ↦ truncNonlocalMeanCurvature (rieszKernel (d := d) ((d : ℝ) + s)) E x ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds H) :=
    (htend_loc.add_const I_tail).congr' (hev_trunc.mono fun _ h ↦ h.symm)
  exact (continuous_coe_real_ereal.tendsto H).comp htend_real

/-- Under local $C^{1,\alpha}$ boundary regularity ($0 < s < \alpha$), the principal-value
$s$-mean curvature `nonlocalMeanCurvatureK (rieszKernel ((d : ℝ) + s)) E x` vanishes if and only if
`HasNonlocalMeanCurvature (rieszKernel ((d : ℝ) + s)) E x 0` holds. -/
theorem nonlocalMeanCurvatureK_riesz_eq_zero_iff_hasNonlocalMeanCurvature
    {d : ℕ} {s α : ℝ} (hs0 : 0 < s) (hsα : s < α)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : HasLocalCkHolderBoundary 1 α E)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier E) :
    nonlocalMeanCurvatureK (rieszKernel (d := d) ((d : ℝ) + s)) E x = 0 ↔
      HasNonlocalMeanCurvature (rieszKernel (d := d) ((d : ℝ) + s)) E x 0 := by
  refine ⟨fun hlim ↦ ?_, fun h0 ↦ h0.nonlocalMeanCurvatureK_eq⟩
  obtain ⟨H, hH⟩ :=
    exists_hasNonlocalMeanCurvature_riesz_of_hasLocalCkHolderBoundary hs0 hsα hE hx
  have hH_eq : (H : EReal) = 0 := hH.nonlocalMeanCurvatureK_eq.symm.trans hlim
  rwa [hH_eq] at hH

end RieszMeanCurvatureConvergence

end MeasureTheory

end
