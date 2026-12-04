module

public import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
public import PaperLib.Geometry.SpaceForm.LambdaBall
public import Mathlib.Analysis.Convex.Body

import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.ParallelVolume
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Inner Parallel Bodies and the Euclidean Inner Parallel Coarea Formula

Minkowski erosion calculus of inner parallel sets `Convex.innerParallel` and bundled inner parallel
bodies `Convex.innerParallelBody` (monoid/semigroup, topological, isometric/affine equivariance,
inclusion concavity, incenter-homothety, interior superlevel, and metric inradius erosion laws),
together with the Euclidean inner parallel coarea formula expressing
`volume.real (innerParallel t A)` as the integral of boundary Hausdorff measures
`(μHE[n - 1] (frontier (innerParallel s A))).toReal`.

## Main declarations

- `Convex.innerParallel`, `Convex.innerParallelBody`: Minkowski erosion set and bundled
  `ConvexBody`, with `Convex.innerParallel_def`, `Convex.mem_innerParallel`,
  `Convex.innerParallel_zero`, `Convex.innerParallelBody_def`, `Convex.coe_innerParallelBody`, and
  `Convex.mem_innerParallelBody`.
- Algebraic, topological, concavity, and inradius laws: `Convex.innerParallel_of_neg`,
  `Convex.innerParallel_mono_set`, `Convex.innerParallel_antitone_radius`,
  `Convex.innerParallel_image_isometryEquiv`, `Convex.innerParallel_vadd`,
  `Convex.isClosed_innerParallel`, `Convex.isCompact_innerParallel`, `Convex.convex_innerParallel`,
  `Convex.innerParallel_add_smul_closedBall_subset`, `Convex.innerParallel_innerParallel`,
  `Convex.innerParallel_smul_pos`, `Convex.smul_innerParallel_add_smul_innerParallel_subset`,
  `Convex.homothety_subset_innerParallel_of_closedBall_subset`,
  `Convex.exists_closedBall_inradius_subset`,
  `Convex.interior_innerParallel_nonempty_of_lt_inradius`,
  `Convex.inradius_pos_of_isCompact_convex_nonempty_interior`,
  `Convex.innerParallel_nonempty_iff_le_inradius`, `Convex.innerParallel_eq_empty_of_inradius_lt`,
  `Convex.interior_innerParallel_eq`, `Convex.inradius_innerParallel`.
- Euclidean inner parallel coarea formulas:
  `Convex.volume_real_innerParallel_eq_zero_of_inradius_le`,
  `Convex.volume_real_innerParallel_eq_integral_frontier`,
  `Convex.volume_real_eq_integral_frontier_innerParallel`.
- Non-vacuity and non-tautology witness on `EuclideanSpace ℝ (Fin 2)`:
  `Convex.innerParallel_unitDisk_finTwo_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Convex

/-! ### 1. Inner Parallel Sets: Algebraic, Topological, and Equivariance Laws -/

section PseudoMetricSpace
variable {E : Type*} [PseudoMetricSpace E]

/-- The inner parallel set (Minkowski erosion) of `A ⊆ E` at signed distance `t : ℝ`. -/
@[expose] def innerParallel (t : ℝ) (A : Set E) : Set E := {x : E | Metric.closedBall x t ⊆ A}

/-- Definitional unfolding of `Convex.innerParallel`. -/
theorem innerParallel_def (t : ℝ) (A : Set E) :
    innerParallel t A = {x : E | Metric.closedBall x t ⊆ A} := rfl

@[simp, grind =] theorem mem_innerParallel {t : ℝ} {A : Set E} {x : E} :
    x ∈ innerParallel t A ↔ Metric.closedBall x t ⊆ A := Iff.rfl

/-- For strictly negative erosion radius `t < 0`, `innerParallel t A = Set.univ`. -/
theorem innerParallel_of_neg {t : ℝ} (ht : t < 0) (A : Set E) : innerParallel t A = Set.univ := by
  ext x; simp [Metric.closedBall_eq_empty.mpr ht]

/-- Monotonicity of `innerParallel t` with respect to set inclusion `A ⊆ B`. -/
theorem innerParallel_mono_set {t : ℝ} {A B : Set E} (hAB : A ⊆ B) :
    innerParallel t A ⊆ innerParallel t B := fun _ hx ↦ hx.trans hAB

/-- Antitonicity of `innerParallel t A` with respect to the erosion radius `s ≤ t`. -/
theorem innerParallel_antitone_radius {s t : ℝ} (hst : s ≤ t) (A : Set E) :
    innerParallel t A ⊆ innerParallel s A := fun _ ↦ (Metric.closedBall_subset_closedBall hst).trans

/-- Isometric equivariance of `innerParallel` under an isometric equivalence `Φ : E ≃ᵢ F`. -/
theorem innerParallel_image_isometryEquiv {F : Type*} [PseudoMetricSpace F]
    (Φ : E ≃ᵢ F) (t : ℝ) (A : Set E) : innerParallel t (Φ '' A) = Φ '' innerParallel t A := by
  ext y; simp only [mem_innerParallel, mem_image]; constructor
  · intro hy; refine ⟨Φ.symm y, fun x hx ↦ ?_, Φ.apply_symm_apply y⟩
    rcases hy (Metric.mem_closedBall.mpr <| by
      rw [← Φ.symm.dist_eq, Φ.symm_apply_apply]; exact Metric.mem_closedBall.mp hx) with
      ⟨a, ha, hax⟩
    rwa [← Φ.injective hax]
  · rintro ⟨x, hx, rfl⟩ z hz
    refine ⟨Φ.symm z, hx (Metric.mem_closedBall.mpr ?_), Φ.apply_symm_apply z⟩
    rw [← Φ.dist_eq, Φ.apply_symm_apply]; exact Metric.mem_closedBall.mp hz
end PseudoMetricSpace

section MetricSpace
variable {E : Type*} [MetricSpace E]

/-- At radius `0` in a metric space, `innerParallel 0 A = A`. -/
@[simp, grind =] theorem innerParallel_zero (A : Set E) : innerParallel 0 A = A := by ext x; simp

/-- For nonnegative radius `0 ≤ t` in a metric space, `innerParallel t A ⊆ A`. -/
theorem innerParallel_subset_self {t : ℝ} (ht : 0 ≤ t) (A : Set E) : innerParallel t A ⊆ A :=
  (innerParallel_antitone_radius ht A).trans_eq (innerParallel_zero A)

private lemma inradius_empty_eq_zero : SpaceForm.inradius (∅ : Set E) = 0 := by
  rw [SpaceForm.inradius_def]
  have hem : {r : ℝ | 0 ≤ r ∧ ∃ x : E, Metric.closedBall x r ⊆ (∅ : Set E)} = ∅ := by
    ext r; simp only [mem_ofPred_eq, subset_empty_iff, mem_empty_iff_false, iff_false, not_and,
      not_exists]
    exact fun hr x hx ↦ Set.notMem_empty x (hx ▸ Metric.mem_closedBall_self hr)
  rw [hem, Real.sSup_empty]
end MetricSpace

section SeminormedAddCommGroup
variable {E : Type*} [SeminormedAddCommGroup E]

private lemma mem_innerParallel_iff_forall_closedBall_zero {t : ℝ} {A : Set E} {x : E} :
    x ∈ innerParallel t A ↔ ∀ v ∈ Metric.closedBall (0 : E) t, x + v ∈ A := by
  rw [mem_innerParallel]
  refine ⟨fun hx v hv ↦ hx (by simpa [dist_eq_norm, mem_closedBall_zero_iff] using hv),
    fun hx y hy ↦ ?_⟩
  simpa only [add_sub_cancel] using
    hx (y - x) (by simpa [dist_eq_norm, mem_closedBall_zero_iff] using hy)

/-- Translation equivariance of `innerParallel` in a seminormed additive group. -/
theorem innerParallel_vadd (v : E) (t : ℝ) (A : Set E) :
    innerParallel t (v +ᵥ A) = v +ᵥ innerParallel t A := by
  ext y; rw [mem_innerParallel_iff_forall_closedBall_zero, mem_vadd_set_iff_neg_vadd_mem,
    mem_innerParallel_iff_forall_closedBall_zero]
  exact forall₂_congr fun w _ ↦ by
    rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, vadd_eq_add, add_assoc]

/-- If `A` is closed in a seminormed group, then `innerParallel t A` is closed for every `t : ℝ`. -/
theorem isClosed_innerParallel (t : ℝ) {A : Set E} (hA : IsClosed A) :
    IsClosed (innerParallel t A) := by
  have heq : innerParallel t A = ⋂ v ∈ Metric.closedBall (0 : E) t, (· + v) ⁻¹' A := by
    ext x; rw [mem_innerParallel_iff_forall_closedBall_zero, mem_iInter₂]; rfl
  exact heq ▸ isClosed_biInter fun v _ ↦ hA.preimage (continuous_id.add continuous_const)

section SeminormedSpace
variable [NormedSpace ℝ E]

/-- Minkowski erosion-dilation adjunction (`0 ≤ t`). -/
theorem innerParallel_add_smul_closedBall_subset {t : ℝ} (ht : 0 ≤ t) (A : Set E) :
    innerParallel t A + t • Metric.closedBall (0 : E) 1 ⊆ A := by
  rintro _ ⟨x, hx, _, ⟨u, hu, rfl⟩, rfl⟩; refine hx (Metric.mem_closedBall.mpr ?_)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht]
  exact mul_le_of_le_one_right ht (mem_closedBall_zero_iff.mp hu)

/-- Convexity of `A` is preserved by `innerParallel t` for every `t : ℝ`. -/
theorem convex_innerParallel (t : ℝ) {A : Set E} (hA : Convex ℝ A) :
    Convex ℝ (innerParallel t A) := by
  intro x hx y hy a b ha hb hab
  rw [mem_innerParallel_iff_forall_closedBall_zero] at hx hy ⊢; intro v hv
  have hcomb : a • x + b • y + v = a • (x + v) + b • (y + v) := by
    calc a • x + b • y + v = a • x + b • y + (a + b) • v := by rw [hab, one_smul]
      _ = a • (x + v) + b • (y + v) := by rw [add_smul, smul_add, smul_add]; abel
  exact hcomb ▸ hA (hx v hv) (hy v hv) ha hb hab
end SeminormedSpace
end SeminormedAddCommGroup

section NormedSpace
variable {E : Type*} [NormedAddCommGroup E]

/-- If `A` is compact in a normed group and `0 ≤ t`, then `innerParallel t A` is compact. -/
theorem isCompact_innerParallel {A : Set E} (hA : IsCompact A) {t : ℝ} (ht : 0 ≤ t) :
    IsCompact (innerParallel t A) :=
  hA.of_isClosed_subset (isClosed_innerParallel t hA.isClosed) (innerParallel_subset_self ht A)

section RealNormedSpace
variable [NormedSpace ℝ E]

private lemma exists_mem_unitClosedBall_of_mem_closedBall {x w : E} {r : ℝ} (hr : 0 ≤ r)
    (hw : w ∈ Metric.closedBall x r) : ∃ u ∈ Metric.closedBall (0 : E) 1, w = x + r • u := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [show w = x by simpa using hw]⟩
  · refine ⟨r⁻¹ • (w - x), ?_, by rw [smul_inv_smul₀ hr_pos.ne', add_sub_cancel]⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      inv_mul_le_iff₀ hr_pos, mul_one, ← dist_eq_norm]
    exact Metric.mem_closedBall.mp hw

/-- Semigroup law for iterated Minkowski erosions (`0 ≤ s`, `0 ≤ t`). -/
theorem innerParallel_innerParallel {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (A : Set E) :
    innerParallel s (innerParallel t A) = innerParallel (t + s) A := by
  ext x; simp only [mem_innerParallel_iff_forall_closedBall_zero]; constructor
  · intro hx u hu
    rcases (add_nonneg ht hs).eq_or_lt with hts0 | hts_pos
    · simpa [show u = 0 by simpa [← hts0] using hu] using
        hx 0 (by simp [show s = 0 by linarith]) 0 (by simp [show t = 0 by linarith])
    · have hu_norm : ‖u‖ ≤ t + s := mem_closedBall_zero_iff.mp hu
      have hv : (s / (t + s)) • u ∈ Metric.closedBall (0 : E) s := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hs hts_pos.le)]
        exact (mul_le_mul_of_nonneg_left hu_norm (div_nonneg hs hts_pos.le)).trans_eq
          (div_mul_cancel₀ s hts_pos.ne')
      have hw : (t / (t + s)) • u ∈ Metric.closedBall (0 : E) t := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg ht hts_pos.le)]
        exact (mul_le_mul_of_nonneg_left hu_norm (div_nonneg ht hts_pos.le)).trans_eq
          (div_mul_cancel₀ t hts_pos.ne')
      have hsum : x + (s / (t + s)) • u + (t / (t + s)) • u = x + u := by
        rw [add_assoc, ← add_smul, show s / (t + s) + t / (t + s) = 1 by
          field_simp [hts_pos.ne']; ring, one_smul]
      exact hsum ▸ hx _ hv _ hw
  · intro hx v hv w hw; rw [add_assoc]; refine hx (v + w) (mem_closedBall_zero_iff.mpr ?_)
    exact ((norm_add_le v w).trans
      (add_le_add (mem_closedBall_zero_iff.mp hv) (mem_closedBall_zero_iff.mp hw))).trans_eq
      (add_comm s t)

/-- Positive scalar dilation equivariance (`0 < c`). -/
theorem innerParallel_smul_pos {c : ℝ} (hc : 0 < c) (t : ℝ) (A : Set E) :
    innerParallel (c * t) (c • A) = c • innerParallel t A := by
  ext y; simp only [mem_innerParallel, mem_smul_set]; constructor
  · intro hy; refine ⟨c⁻¹ • y, fun x hx ↦ ?_, smul_inv_smul₀ hc.ne' y⟩
    have hcx : c • x ∈ Metric.closedBall y (c * t) := by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show c • x - y = c • (x - c⁻¹ • y) by rw [smul_sub, smul_inv_smul₀ hc.ne'],
        norm_smul, Real.norm_of_nonneg hc.le]
      exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hx) hc.le
    rcases hy hcx with ⟨a, ha, hax⟩; rwa [← smul_right_inj hc.ne' |>.mp hax]
  · rintro ⟨x, hx, rfl⟩ z hz; refine ⟨c⁻¹ • z, hx ?_, smul_inv_smul₀ hc.ne' z⟩
    rw [Metric.mem_closedBall, dist_eq_norm,
      show c⁻¹ • z - x = c⁻¹ • (z - c • x) by rw [smul_sub, inv_smul_smul₀ hc.ne'],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_le_iff₀ hc, ← dist_eq_norm]
    exact Metric.mem_closedBall.mp hz

/-- Inclusion concavity of inner parallel sets for convex `A`, `0 ≤ s`, `0 ≤ t`, `θ ∈ [0, 1]`. -/
theorem smul_innerParallel_add_smul_innerParallel_subset {A : Set E} (hA : Convex ℝ A)
    {s t θ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hθ : θ ∈ Set.Icc 0 1) :
    (1 - θ) • innerParallel t A + θ • innerParallel s A ⊆
      innerParallel ((1 - θ) * t + θ * s) A := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  have hr : 0 ≤ (1 - θ) * t + θ * s := add_nonneg (mul_nonneg h1θ ht) (mul_nonneg hθ.1 hs)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ w hw
  obtain ⟨u, hu, rfl⟩ := exists_mem_unitClosedBall_of_mem_closedBall hr hw
  have hcomb : (1 - θ) • x + θ • y + ((1 - θ) * t + θ * s) • u =
      (1 - θ) • (x + t • u) + θ • (y + s • u) := by
    rw [add_smul, mul_smul, mul_smul, smul_add, smul_add]; abel
  exact hcomb ▸ hA (innerParallel_add_smul_closedBall_subset ht A ⟨x, hx, t • u, ⟨u, hu, rfl⟩, rfl⟩)
    (innerParallel_add_smul_closedBall_subset hs A ⟨y, hy, s • u, ⟨u, hu, rfl⟩, rfl⟩)
    h1θ hθ.1 (sub_add_cancel 1 θ)

/-- Incenter homothety inclusion: if convex `A` contains `Metric.closedBall o r` (`0 < r`), then
`(1 - t / r) • A + (t / r) • {o} ⊆ innerParallel t A` for `t ∈ Set.Icc 0 r`. -/
theorem homothety_subset_innerParallel_of_closedBall_subset {A : Set E} (hA : Convex ℝ A)
    {o : E} {r t : ℝ} (hr : 0 < r) (hball : Metric.closedBall o r ⊆ A) (ht : t ∈ Set.Icc 0 r) :
    (1 - t / r) • A + (t / r) • ({o} : Set E) ⊆ innerParallel t A := by
  have htr0 : 0 ≤ t / r := div_nonneg ht.1 hr.le
  have htr1 : 0 ≤ 1 - t / r := sub_nonneg.mpr ((div_le_one hr).mpr ht.2)
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨o', ho', rfl⟩, rfl⟩ w hw
  have ho_eq : o' = o := mem_singleton_iff.mp ho'; subst o'
  obtain ⟨u, hu, rfl⟩ := exists_mem_unitClosedBall_of_mem_closedBall ht.1 hw
  have horu : o + r • u ∈ A := hball <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hu)
  have hcomb : (1 - t / r) • a + (t / r) • o + t • u =
      (1 - t / r) • a + (t / r) • (o + r • u) := by
    rw [smul_add, smul_smul, div_mul_cancel₀ t hr.ne', add_assoc]
  exact hcomb ▸ hA ha horu htr1 htr0 (sub_add_cancel 1 (t / r))

/-- Every nonempty compact subset `A` of a real normed space contains an inscribed closed ball
`Metric.closedBall o (SpaceForm.inradius A) ⊆ A` centered at some `o ∈ A`. -/
theorem exists_closedBall_inradius_subset {A : Set E} (hAc : IsCompact A) (hAne : A.Nonempty) :
    ∃ o ∈ A, Metric.closedBall o (SpaceForm.inradius A) ⊆ A := by
  rcases (SpaceForm.inradius_nonneg A).eq_or_lt with hr0 | hr_pos
  · obtain ⟨o, ho⟩ := hAne; exact ⟨o, ho, by simp [← hr0, ho]⟩
  · exact SpaceForm.exists_inscribed_ball hAc hAne fun o ↦ closure_ball o hr_pos.ne'

/-- For compact `A` in a real normed space and `0 ≤ t < SpaceForm.inradius A`,
`interior (innerParallel t A)` is nonempty. -/
theorem interior_innerParallel_nonempty_of_lt_inradius {A : Set E} (hAc : IsCompact A) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t < SpaceForm.inradius A) : (interior (innerParallel t A)).Nonempty := by
  have hAne : A.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    linarith [ht0.trans_lt ht, hempty ▸ (inradius_empty_eq_zero (E := E))]
  obtain ⟨o, _, hball⟩ := exists_closedBall_inradius_subset hAc hAne
  refine ⟨o, mem_interior_iff_mem_nhds.mpr <|
    Filter.mem_of_superset (Metric.ball_mem_nhds o (sub_pos.mpr ht)) fun y hy z hz ↦
      hball (Metric.mem_closedBall.mpr ?_)⟩
  calc dist z o ≤ dist z y + dist y o := dist_triangle z y o
    _ ≤ t + (SpaceForm.inradius A - t) :=
        add_le_add (Metric.mem_closedBall.mp hz) (Metric.mem_ball.mp hy).le
    _ = SpaceForm.inradius A := add_sub_cancel t _

section NontrivialNormedSpace
variable [Nontrivial E]

private lemma exists_notMem_of_isBounded {A : Set E} (hAb : Bornology.IsBounded A) :
    ∃ z₀ : E, z₀ ∉ A := by
  obtain ⟨R, hR⟩ := hAb.subset_closedBall (0 : E)
  obtain ⟨z₀, hz₀⟩ := exists_norm_eq E (add_nonneg (le_max_right R 0) zero_le_one)
  exact ⟨z₀, fun hmem ↦ by linarith [mem_closedBall_zero_iff.mp (hR hmem), le_max_left R 0]⟩

private lemma bddAbove_inradius_of_isBounded {A : Set E} (hAb : Bornology.IsBounded A) :
    BddAbove {r : ℝ | 0 ≤ r ∧ ∃ x : E, Metric.closedBall x r ⊆ A} := by
  obtain ⟨z₀, hz₀⟩ := exists_notMem_of_isBounded hAb
  exact SpaceForm.bddAbove_inradius_set_of_ne_univ hAb hz₀

/-- In a nontrivial real normed space, any compact subset `A` with nonempty interior has strictly
positive metric inradius `0 < SpaceForm.inradius A`. -/
theorem inradius_pos_of_isCompact_convex_nonempty_interior {A : Set E} (hAc : IsCompact A)
    (hAi : (interior A).Nonempty) : 0 < SpaceForm.inradius A := by
  obtain ⟨x₀, hx₀⟩ := hAi
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀)
  have hsub : Metric.closedBall x₀ (δ / 2) ⊆ A :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans (hball.trans interior_subset)
  exact (half_pos hδ).trans_le (SpaceForm.le_inradius_of_closedBall_subset (half_pos hδ).le hsub
    (bddAbove_inradius_of_isBounded hAc.isBounded))

/-- For nonempty compact `A` in a nontrivial real normed space, `innerParallel t A` is nonempty if
and only if `t ≤ SpaceForm.inradius A`. -/
theorem innerParallel_nonempty_iff_le_inradius {A : Set E} (hAc : IsCompact A) (hAne : A.Nonempty)
    {t : ℝ} : (innerParallel t A).Nonempty ↔ t ≤ SpaceForm.inradius A := by
  rcases lt_or_ge t 0 with ht_neg | ht0
  · rw [innerParallel_of_neg ht_neg]
    exact ⟨fun _ ↦ ht_neg.le.trans (SpaceForm.inradius_nonneg A), fun _ ↦ Set.univ_nonempty⟩
  · refine ⟨fun ⟨x, hx⟩ ↦ SpaceForm.le_inradius_of_closedBall_subset ht0 hx
      (bddAbove_inradius_of_isBounded hAc.isBounded), fun htle ↦ ?_⟩
    obtain ⟨o, _, ho⟩ := exists_closedBall_inradius_subset hAc hAne
    exact ⟨o, innerParallel_antitone_radius htle A ho⟩

/-- If `SpaceForm.inradius A < t` for compact `A` in a nontrivial real normed space, then
`innerParallel t A = ∅`. -/
theorem innerParallel_eq_empty_of_inradius_lt {A : Set E} (hAc : IsCompact A) {t : ℝ}
    (ht : SpaceForm.inradius A < t) : innerParallel t A = ∅ := by
  have ht_pos : 0 < t := (SpaceForm.inradius_nonneg A).trans_lt ht
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  linarith [SpaceForm.le_inradius_of_closedBall_subset ht_pos.le hx
    (bddAbove_inradius_of_isBounded hAc.isBounded)]

private lemma interior_innerParallel_eq_setOf_lt_infDist {A : Set E} (hAb : Bornology.IsBounded A)
    {t : ℝ} (ht : 0 ≤ t) : interior (innerParallel t A) = {x : E | t < Metric.infDist x Aᶜ} := by
  obtain ⟨z₀, hz₀⟩ := exists_notMem_of_isBounded hAb
  have hcompl_ne : Aᶜ.Nonempty := ⟨z₀, hz₀⟩
  ext x; simp only [mem_ofPred_eq]; constructor
  · intro hx
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    have hx_sum : x ∈ innerParallel (t + δ / 2) A := by
      rw [← innerParallel_innerParallel (half_pos hδ).le ht A]
      exact (Metric.closedBall_subset_ball (half_lt_self hδ)).trans (hball.trans interior_subset)
    have hle : t + δ / 2 ≤ Metric.infDist x Aᶜ := by
      rw [Metric.le_infDist hcompl_ne]; intro y hy
      by_contra hlt; push Not at hlt; rw [dist_comm] at hlt
      exact hy (hx_sum (Metric.mem_closedBall.mpr hlt.le))
    linarith [half_pos hδ]
  · intro hlt
    set ε := (Metric.infDist x Aᶜ - t) / 2
    refine mem_interior_iff_mem_nhds.mpr <|
      Filter.mem_of_superset (Metric.ball_mem_nhds x (half_pos (sub_pos.mpr hlt)))
        fun y hy z hz ↦ ?_
    by_contra hzA
    have htri : dist x z < t + ε := by
      calc dist x z ≤ dist x y + dist y z := dist_triangle x y z
        _ = dist y x + dist z y := by rw [dist_comm x y, dist_comm y z]
        _ < ε + t := add_lt_add_of_lt_of_le (Metric.mem_ball.mp hy) (Metric.mem_closedBall.mp hz)
        _ = t + ε := add_comm _ _
    linarith [Metric.infDist_le_dist_of_mem (x := x) (s := Aᶜ) hzA,
      show 2 * ε = Metric.infDist x Aᶜ - t by dsimp only [ε]; ring]

/-- Superlevel distance characterization of `interior (innerParallel t A)` (`0 ≤ t`). -/
theorem interior_innerParallel_eq {A : Set E} (hAb : Bornology.IsBounded A) {t : ℝ} (ht : 0 ≤ t) :
    interior (innerParallel t A) = {x ∈ interior A | t < Metric.infDist x Aᶜ} := by
  ext x
  have hmem : x ∈ interior (innerParallel t A) ↔ t < Metric.infDist x Aᶜ := by
    rw [interior_innerParallel_eq_setOf_lt_infDist hAb ht]; rfl
  rw [hmem]
  exact ⟨fun hlt ↦ ⟨interior_mono (innerParallel_subset_self ht A) (hmem.mpr hlt), hlt⟩, And.right⟩

/-- Erosion law for the metric inradius (`t ∈ Set.Icc 0 (SpaceForm.inradius A)`). -/
theorem inradius_innerParallel {A : Set E} (hAc : IsCompact A) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (SpaceForm.inradius A)) :
    SpaceForm.inradius (innerParallel t A) = SpaceForm.inradius A - t := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · have h0 := inradius_empty_eq_zero (E := E)
    simp [le_antisymm (h0 ▸ ht.2) ht.1, h0]
  · refine le_antisymm ?_ ?_
    · rw [SpaceForm.inradius_def]
      refine Real.sSup_le (fun s ⟨hs0, x, hx⟩ ↦ ?_) (sub_nonneg.mpr ht.2)
      have hx_sum : x ∈ innerParallel (t + s) A := by
        rwa [← innerParallel_innerParallel hs0 ht.1 A]
      linarith [SpaceForm.le_inradius_of_closedBall_subset (add_nonneg ht.1 hs0) hx_sum
        (bddAbove_inradius_of_isBounded hAc.isBounded)]
    · obtain ⟨o, _, ho⟩ := exists_closedBall_inradius_subset hAc hAne
      have ho_sub : o ∈ innerParallel (SpaceForm.inradius A - t) (innerParallel t A) := by
        rwa [innerParallel_innerParallel (sub_nonneg.mpr ht.2) ht.1 A, add_sub_cancel]
      exact SpaceForm.le_inradius_of_closedBall_subset (sub_nonneg.mpr ht.2) ho_sub
        (bddAbove_inradius_of_isBounded (isCompact_innerParallel hAc ht.1).isBounded)

/-- `innerParallel t A` bundled as a `ConvexBody E` for `t ∈ Set.Icc 0 (SpaceForm.inradius A)`. -/
@[expose] def innerParallelBody {A : Set E} (hAc : IsCompact A) (hA : Convex ℝ A)
    (hAne : A.Nonempty) {t : ℝ} (ht : t ∈ Set.Icc 0 (SpaceForm.inradius A)) : ConvexBody E :=
  ⟨innerParallel t A, convex_innerParallel t hA, isCompact_innerParallel hAc ht.1,
    (innerParallel_nonempty_iff_le_inradius hAc hAne).mpr ht.2⟩

/-- Definitional unfolding of `Convex.innerParallelBody`. -/
theorem innerParallelBody_def {A : Set E} (hAc : IsCompact A) (hA : Convex ℝ A) (hAne : A.Nonempty)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (SpaceForm.inradius A)) :
    innerParallelBody hAc hA hAne ht =
      ⟨innerParallel t A, convex_innerParallel t hA, isCompact_innerParallel hAc ht.1,
        (innerParallel_nonempty_iff_le_inradius hAc hAne).mpr ht.2⟩ := rfl

@[simp, grind =] theorem coe_innerParallelBody {A : Set E} (hAc : IsCompact A) (hA : Convex ℝ A)
    (hAne : A.Nonempty) {t : ℝ} (ht : t ∈ Set.Icc 0 (SpaceForm.inradius A)) :
    (innerParallelBody hAc hA hAne ht : Set E) = innerParallel t A := rfl

@[simp, grind =] theorem mem_innerParallelBody {A : Set E} {hAc : IsCompact A} {hA : Convex ℝ A}
    {hAne : A.Nonempty} {t : ℝ} {ht : t ∈ Set.Icc 0 (SpaceForm.inradius A)} {x : E} :
    x ∈ innerParallelBody hAc hA hAne ht ↔ Metric.closedBall x t ⊆ A := Iff.rfl
end NontrivialNormedSpace
end RealNormedSpace
end NormedSpace

/-! ### 2. Euclidean Inner Parallel Coarea Formula -/

section Coarea

private lemma nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)

/-- Beyond `SpaceForm.inradius A ≤ t` in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`), the inner parallel
set of a compact convex set `A` has zero Lebesgue volume. -/
theorem volume_real_innerParallel_eq_zero_of_inradius_le {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAc : IsCompact A) (hA : Convex ℝ A) {t : ℝ}
    (ht : SpaceForm.inradius A ≤ t) : volume.real (innerParallel t A) = 0 := by
  have := nontrivial_euclideanSpace_of_one_le hn
  have ht0 : 0 ≤ t := (SpaceForm.inradius_nonneg A).trans ht
  have hint_empty : interior (innerParallel t A) = ∅ := by
    by_contra hne
    have hpos := inradius_pos_of_isCompact_convex_nonempty_interior
      (isCompact_innerParallel hAc ht0) (Set.nonempty_iff_ne_empty.mpr hne)
    rcases ht.eq_or_lt with rfl | hlt
    · rw [inradius_innerParallel hAc ⟨SpaceForm.inradius_nonneg A, le_rfl⟩, sub_self] at hpos
      exact lt_irrefl 0 hpos
    · rw [innerParallel_eq_empty_of_inradius_lt hAc hlt, inradius_empty_eq_zero] at hpos
      exact lt_irrefl 0 hpos
  have hvol0 := ((convex_innerParallel t hA).addHaar_eq_zero_iff_interior_eq_empty
    (μ := volume)).mpr hint_empty
  simp [Measure.real, hvol0]

/-- **Inner Parallel Coarea Formula**: for any compact convex set `A ⊆ EuclideanSpace ℝ (Fin n)`
(`1 ≤ n`) and `t ∈ Set.Icc 0 (SpaceForm.inradius A)`,
`volume.real (innerParallel t A) = ∫ s in t..(SpaceForm.inradius A),
  (μHE[n - 1] (frontier (innerParallel s A))).toReal`. -/
theorem volume_real_innerParallel_eq_integral_frontier {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAc : IsCompact A) (hA : Convex ℝ A)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (SpaceForm.inradius A)) :
    volume.real (innerParallel t A) =
      ∫ s in t..(SpaceForm.inradius A), (μHE[n - 1] (frontier (innerParallel s A))).toReal := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := nontrivial_euclideanSpace_of_one_le hn
  set r := SpaceForm.inradius A; set S : Set E := Aᶜ; set R : ℝ := r + 1
  obtain ⟨z₀, hz₀⟩ := exists_notMem_of_isBounded hAc.isBounded
  have hSne : S.Nonempty := ⟨z₀, hz₀⟩
  have hbA := bddAbove_inradius_of_isBounded hAc.isBounded
  have hclS : closure S = (interior A)ᶜ := closure_compl
  have hTR_eq : Metric.thickening R S \ closure S = interior A := by
    ext x
    rw [Set.mem_sdiff, hclS, mem_compl_iff, not_not, Metric.mem_thickening_iff_infDist_lt hSne]
    refine ⟨And.right, fun hx ↦ ⟨?_, hx⟩⟩; by_contra hge; push Not at hge
    have hsub : Metric.closedBall x (r + 1 / 2) ⊆ A := fun y hy ↦ by
      by_contra hyA
      have h2 : dist x y ≤ r + 1 / 2 := by rw [dist_comm]; exact Metric.mem_closedBall.mp hy
      linarith [Metric.infDist_le_dist_of_mem (x := x) (s := S) hyA]
    linarith [SpaceForm.le_inradius_of_closedBall_subset
      (by linarith [SpaceForm.inradius_nonneg A]) hsub hbA]
  have hdiff_sub1 : interior (innerParallel t A) ⊆
      (Metric.thickening R S \ closure S) \ (Metric.thickening t S \ closure S) := fun x hx ↦ by
    rw [interior_innerParallel_eq hAc.isBounded ht.1] at hx
    rw [hTR_eq, Set.mem_sdiff, Set.mem_sdiff, hclS, mem_compl_iff, not_not,
      Metric.mem_thickening_iff_infDist_lt hSne]
    exact ⟨hx.1, fun h ↦ not_lt_of_ge h.1.le hx.2⟩
  have hdiff_sub2 : (Metric.thickening R S \ closure S) \ (Metric.thickening t S \ closure S) ⊆
      innerParallel t A := fun x hx ↦ by
    rw [hTR_eq] at hx; rcases hx with ⟨hxi, hxnot⟩
    have hge : t ≤ Metric.infDist x S := by
      by_contra hlt; push Not at hlt
      exact hxnot ⟨(Metric.mem_thickening_iff_infDist_lt hSne).mpr hlt,
        by rw [hclS, mem_compl_iff, not_not]; exact hxi⟩
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [innerParallel_zero]; exact interior_subset hxi
    · rw [mem_innerParallel, ← closure_ball x ht_pos.ne']
      refine closure_minimal (fun y hy ↦ ?_) hAc.isClosed; by_contra hyA
      have h2 : dist x y < t := by rw [dist_comm]; exact Metric.mem_ball.mp hy
      linarith [Metric.infDist_le_dist_of_mem (x := x) (s := S) hyA]
  have hvol_diff : volume ((Metric.thickening R S \ closure S) \
      (Metric.thickening t S \ closure S)) = volume (innerParallel t A) := by
    refine le_antisymm (measure_mono hdiff_sub2) ?_
    have hsub_fr : innerParallel t A \ interior (innerParallel t A) ⊆
        frontier (innerParallel t A) := fun x hx ↦ ⟨subset_closure hx.1, hx.2⟩
    have hnull : volume (innerParallel t A \ interior (innerParallel t A)) = 0 :=
      measure_mono_null hsub_fr ((convex_innerParallel t hA).addHaar_frontier volume)
    calc volume (innerParallel t A)
        ≤ volume (interior (innerParallel t A) ∪
            (innerParallel t A \ interior (innerParallel t A))) :=
          measure_mono fun x hx ↦
            (Classical.em (x ∈ interior (innerParallel t A))).elim Or.inl fun hxi ↦ Or.inr ⟨hx, hxi⟩
      _ ≤ volume (interior (innerParallel t A)) +
            volume (innerParallel t A \ interior (innerParallel t A)) := measure_union_le _ _
      _ = volume (interior (innerParallel t A)) := by rw [hnull, add_zero]
      _ ≤ _ := measure_mono hdiff_sub1
  set g : ℝ → ℝ≥0∞ := fun s ↦ TauCeti.perimeter volume ⊤ {x : E | s < Metric.infDist x S}
  have hg_meas : Measurable g :=
    TauCeti.measurable_perimeter_setOf_lt (continuous_infDist_pt S).aemeasurable
  have hg_cthick : ∀ s : ℝ, 0 ≤ s →
      TauCeti.perimeter volume ⊤ (Metric.cthickening s S) = g s := fun s hs ↦ by
    rw [← TauCeti.perimeter_compl (s := Metric.cthickening s S),
      TauCeti.compl_cthickening_eq_setOf_lt_infDist hSne hs]
  have hg_zero : ∀ s : ℝ, r ≤ s → g s = 0 := fun s hrs ↦ by
    have hs0 : 0 ≤ s := (SpaceForm.inradius_nonneg A).trans hrs
    have hvol0 : volume (innerParallel s A) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp
        (volume_real_innerParallel_eq_zero_of_inradius_le hn hAc hA hrs) |>.resolve_right
          (isCompact_innerParallel hAc hs0).measure_lt_top.ne
    have hempty := ((convex_innerParallel s hA).addHaar_eq_zero_iff_interior_eq_empty
      (μ := volume)).mp hvol0
    dsimp only [g]
    rw [← interior_innerParallel_eq_setOf_lt_infDist hAc.isBounded hs0, hempty,
      TauCeti.perimeter_empty]
  have hg_front : ∀ s ∈ Set.Ioo (0 : ℝ) r,
      g s = μHE[n - 1] (frontier (innerParallel s A)) := fun s hs ↦ by
    have hsi := interior_innerParallel_nonempty_of_lt_inradius hAc hs.1.le hs.2
    have hae : interior (innerParallel s A) =ᵐ[volume] innerParallel s A :=
      interior_ae_eq_of_null_frontier ((convex_innerParallel s hA).addHaar_frontier volume)
    dsimp only [g]
    have hper := Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior
      (convex_innerParallel s hA) hsi
    rw [← interior_innerParallel_eq_setOf_lt_infDist hAc.isBounded hs.1.le,
      TauCeti.perimeter_congr_ae (ae_restrict_of_ae hae), hper, finrank_euclideanSpace_fin]
  have hlint_thick : ∀ ρ : ℝ, volume (Metric.thickening ρ S \ closure S) =
      ∫⁻ s in Set.Ioc 0 ρ, g s := fun ρ ↦ by
    rw [TauCeti.measure_thickening_sdiff_closure_eq_setLIntegral_perimeter (μ := volume) S ρ,
      ← setLIntegral_congr Ioo_ae_eq_Ioc]
    exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hg_cthick s hs.1.le
  have hIrR : ∫⁻ s in Set.Ioc r R, g s = 0 :=
    (setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hg_zero s hs.1.le).trans lintegral_zero
  have hsum_lint : volume (Metric.thickening R S \ closure S) =
      volume (Metric.thickening t S \ closure S) + ∫⁻ s in Set.Ioo t r, g s := by
    have hu1 := (Ioc_union_Ioc_eq_Ioc (SpaceForm.inradius_nonneg A) (by linarith : r ≤ R)).symm
    rw [hlint_thick R, hu1,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), hIrR, add_zero,
      (Ioc_union_Ioc_eq_Ioc ht.1 ht.2).symm,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      ← hlint_thick t, setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  have hTR_fin : volume (Metric.thickening R S \ closure S) ≠ ∞ :=
    hTR_eq ▸ ((measure_mono interior_subset).trans_lt hAc.measure_lt_top).ne
  have hTt_sub : Metric.thickening t S \ closure S ⊆ Metric.thickening R S \ closure S :=
    sdiff_subset_sdiff_left (Metric.thickening_mono (by linarith [ht.2]) S)
  have hTt_fin : volume (Metric.thickening t S \ closure S) ≠ ∞ :=
    ((measure_mono hTt_sub).trans_lt (lt_top_iff_ne_top.mpr hTR_fin)).ne
  have hvol_eq_lint : volume (innerParallel t A) =
      ∫⁻ s in Set.Ioo t r, μHE[n - 1] (frontier (innerParallel s A)) := by
    have hnm : NullMeasurableSet (Metric.thickening t S \ closure S) volume :=
      (isOpen_thickening.measurableSet.diff isClosed_closure.measurableSet).nullMeasurableSet
    have hsdiff := measure_sdiff hTt_sub hnm hTt_fin
    rw [hvol_diff, hsum_lint, ENNReal.add_sub_cancel_left hTt_fin] at hsdiff
    exact hsdiff.trans (setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      hg_front s ⟨ht.1.trans_lt hs.1, hs.2⟩)
  set h : ℝ → ℝ≥0∞ := fun s ↦ μHE[n - 1] (frontier (innerParallel s A))
  have hh_aemeas : AEMeasurable h (volume.restrict (Set.Ioo t r)) :=
    hg_meas.aemeasurable.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hg_front s ⟨ht.1.trans_lt hs.1, hs.2⟩)
  have hh_lt_top : ∫⁻ s in Set.Ioo t r, h s ≠ ∞ :=
    hvol_eq_lint ▸ (isCompact_innerParallel hAc ht.1).measure_lt_top.ne
  rw [intervalIntegral.integral_of_le ht.2, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    integral_toReal hh_aemeas (ae_lt_top' hh_aemeas hh_lt_top), ← hvol_eq_lint, Measure.real]

/-- **Total Volume via Inner Parallel Frontiers**: for any compact convex set
`A ⊆ EuclideanSpace ℝ (Fin n)` (`1 ≤ n`),
`volume.real A = ∫ s in 0..(SpaceForm.inradius A),
  (μHE[n - 1] (frontier (innerParallel s A))).toReal`. -/
theorem volume_real_eq_integral_frontier_innerParallel {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAc : IsCompact A) (hA : Convex ℝ A) :
    volume.real A =
      ∫ s in (0 : ℝ)..(SpaceForm.inradius A),
        (μHE[n - 1] (frontier (innerParallel s A))).toReal := by
  simpa only [innerParallel_zero] using
    volume_real_innerParallel_eq_integral_frontier hn hAc hA ⟨le_rfl, SpaceForm.inradius_nonneg A⟩
end Coarea
/-! ### 3. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive and negative membership witnesses for `Convex.innerParallel` on the closed unit disk
in `EuclideanSpace ℝ (Fin 2)`: `0` lies in the `1`-inner-parallel set, whereas `0` does not lie in
the `2`-inner-parallel set (which is empty). -/
theorem innerParallel_unitDisk_finTwo_witness :
    let D : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ innerParallel 1 D ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ innerParallel 2 D ∧
      innerParallel 2 D = ∅ := by
  intro D
  refine ⟨Subset.rfl, ?_, ?_⟩
  · intro h2
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hmem : (2 : ℝ) • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      simp [e₀, norm_smul]
    have h1 := mem_closedBall_zero_iff.mp (h2 hmem)
    simp [e₀, norm_smul] at h1
  · refine innerParallel_eq_empty_of_inradius_lt (isCompact_closedBall 0 1) ?_
    calc SpaceForm.inradius D ≤ 1 := by
          rw [SpaceForm.inradius_def]
          refine Real.sSup_le (fun r ⟨hr0, x, hx⟩ ↦ ?_) zero_le_one
          linarith [(TauCeti.closedBall_subset_closedBall_iff hr0).mp hx,
            dist_nonneg (x := x) (y := 0)]
      _ < 2 := one_lt_two

end Witnesses
end Convex

end
end
