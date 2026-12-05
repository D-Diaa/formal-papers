module

public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Symmetrization.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Perimeter

import Mathlib.Topology.MetricSpace.Closeds
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.Analysis.BoundedVariation.Submodularity
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Ball

/-!
# Closed Steiner Symmetrization, Hyperspace Convergence, and Polar Inclusion

Measure-theoretic closed Steiner symmetrization `Set.closedSteinerSymmetral` for arbitrary
compact and null-measurable sets, spherical symmetrization `Set.sphericalSymmetral`, hyperspace
circumradius and Hausdorff-to-`L¹` convergence, and the Lutwak–Yang–Zhang polar Steiner inclusion
and boundary-equality theorem.

## Main declarations

- `Set.closedSteinerSymmetral`, `Set.sphericalSymmetral`: closed Steiner and spherical symmetrals.
- `ConvexBody.closedSteinerSymmetral_eq_steinerSymmetral`, `IsCompact.closedSteinerSymmetral`,
  `Set.closedSteinerSymmetral_ae_eq_tauCeti`, `Set.volume_closedSteinerSymmetral`,
  `Set.perimeter_closedSteinerSymmetral_le`, `Set.closedSteinerSymmetral_iInter_of_antitone`:
  section upper semicontinuity, compactness, volume/perimeter/interior/nested-intersection laws.
- `Set.circumradius`, `Set.tendsto_circumradius_of_tendsto_hausdorffDist`,
  `Set.tendsto_circumradius_iInter_of_antitone`,
  `Set.exists_subseq_tendsto_hausdorffDist_of_isCompact_subset_closedBall`,
  `Set.tendsto_volume_symmDiff_of_tendsto_hausdorffDist`: circumradius, Blaschke selection,
  equal-volume Hausdorff-to-`L¹` convergence, and grid witness `Set.unitIntervalGrid`.
- `ConvexBody.steinerSymmetral_polarBody_le_polarBody_iff`,
  `ConvexBody.innerSupportFun_eq_one_of_steinerSymmetral_polarBody_eq_polarBody`:
  Lutwak–Yang–Zhang polar Steiner inclusion and boundary equality.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Pointwise symmDiff Topology

/-! ### Private directional and measure helpers -/

section PrivateHelpers
private lemma norm_unitDir {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : u ≠ 0) : ‖‖u‖⁻¹ • u‖ = 1 := by
  have hpos := norm_pos_iff.mpr hu
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

private lemma orthComplProj_add_inner_unitDir {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : u ≠ 0) (x : E) :
    EuclideanGeometry.orthComplProj u x + ⟪‖u‖⁻¹ • u, x⟫_ℝ • (‖u‖⁻¹ • u) = x := by
  rw [← EuclideanGeometry.orthComplProj_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hu)) u,
    add_comm, EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one (norm_unitDir hu) x]

private lemma orthComplProj_mem_image_iff_nonempty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : u ≠ 0) (A : Set E) (x : E) :
    EuclideanGeometry.orthComplProj u x ∈ EuclideanGeometry.orthComplProj u '' A ↔
      (Set.steinerLineSection u A x).Nonempty :=
  ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨⟪‖u‖⁻¹ • u, y⟫_ℝ, by
    rw [Set.mem_steinerLineSection_iff, ← hyx, orthComplProj_add_inner_unitDir hu y]; exact hy⟩,
   fun ⟨t, ht⟩ ↦ ⟨_, ht, by simp [EuclideanGeometry.orthComplProj_self]⟩⟩

private lemma volume_steinerLineSection_smul_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : c ≠ 0) {u : E} (hu : u ≠ 0) (A : Set E) (x : E) :
    volume (Set.steinerLineSection (c • u) A x) = volume (Set.steinerLineSection u A x) := by
  have hproj := EuclideanGeometry.orthComplProj_smul_left hc u
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hunit : ‖c • u‖⁻¹ • (c • u) = -(‖u‖⁻¹ • u) := by
      rw [norm_smul, Real.norm_of_nonpos hc_neg.le, smul_smul, mul_inv,
        show (-c)⁻¹ * ‖u‖⁻¹ * c = -‖u‖⁻¹ by field_simp [hc], neg_smul]
    rw [show Set.steinerLineSection (c • u) A x = Neg.neg ⁻¹' Set.steinerLineSection u A x by
      ext t; simp [Set.mem_steinerLineSection_iff, hproj, hunit],
      (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding]
  · have hunit : ‖c • u‖⁻¹ • (c • u) = ‖u‖⁻¹ • u := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le, smul_smul, mul_inv,
        show c⁻¹ * ‖u‖⁻¹ * c = ‖u‖⁻¹ by rw [mul_right_comm, inv_mul_cancel₀ hc, one_mul]]
    congr 1; ext t; simp [Set.mem_steinerLineSection_iff, hproj, hunit]

private lemma norm_orthComplProj_add_smul_unitDir_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : u ≠ 0) (x : E) (t : ℝ) :
    ‖EuclideanGeometry.orthComplProj u x + t • (‖u‖⁻¹ • u)‖ ^ 2 =
      ‖EuclideanGeometry.orthComplProj u x‖ ^ 2 + t ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_smul_right,
    EuclideanGeometry.inner_orthComplProj_left, mul_zero, mul_zero, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, norm_unitDir hu, mul_one, sq_abs]

private lemma steinerLineSection_subset_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : u ≠ 0) {A : Set E} {R : ℝ}
    (hA : A ⊆ Metric.closedBall (0 : E) R) (x : E) : Set.steinerLineSection u A x ⊆ Icc (-R) R :=
  fun t ht ↦ by
    have hnorm : ‖EuclideanGeometry.orthComplProj u x + t • (‖u‖⁻¹ • u)‖ ≤ R :=
      mem_closedBall_zero_iff.mp (hA (Set.mem_steinerLineSection_iff.mp ht))
    have hsq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hnorm)).mpr hnorm
    rw [norm_orthComplProj_add_smul_unitDir_sq hu x t] at hsq
    have htsq : t ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg ‖EuclideanGeometry.orthComplProj u x‖]
    exact abs_le.mp ((sq_le_sq₀ (abs_nonneg t) ((norm_nonneg _).trans hnorm)).mp (by rwa [sq_abs]))

private lemma two_mul_ofReal_lt_iff {a : ℝ} {L : ℝ≥0∞} :
    ENNReal.ofReal a < L / 2 ↔ ENNReal.ofReal (2 * a) < L := by
  by_cases ha : 0 ≤ a
  · rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
      ENNReal.lt_div_iff_mul_lt (.inl (by norm_num)) (.inl (by norm_num))]
  · push Not at ha; rw [ENNReal.ofReal_of_nonpos ha.le, ENNReal.ofReal_of_nonpos (by linarith)]
    exact ⟨fun h ↦ pos_iff_ne_zero.mpr (fun hL ↦ by simp [hL] at h),
      fun h ↦ ENNReal.div_pos h.ne' (by norm_num)⟩

private lemma isCompact_steinerLineSection_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : u ≠ 0) {A : Set E} (hA : IsCompact A) (x : E) :
    IsCompact (Set.steinerLineSection u A x) :=
  let ⟨_, hR⟩ := hA.isBounded.subset_closedBall (0 : E)
  isCompact_Icc.of_isClosed_subset (hA.isClosed.preimage (by fun_prop))
    (steinerLineSection_subset_Icc hu hR x)

private lemma steinerLineSection_eq_Icc_of_isCompact_of_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : u ≠ 0) {A : Set E} (hA_cpt : IsCompact A)
    (hA_conv : Convex ℝ A) {x : E} (hne : (Set.steinerLineSection u A x).Nonempty) :
    Set.steinerLineSection u A x =
      Icc (sInf (Set.steinerLineSection u A x)) (sSup (Set.steinerLineSection u A x)) := by
  have hsect_cpt := isCompact_steinerLineSection_aux hu hA_cpt x
  have hsect_conv : Convex ℝ (Set.steinerLineSection u A x) := fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
    rw [Set.mem_steinerLineSection_iff] at ht₁ ht₂ ⊢; convert hA_conv ht₁ ht₂ ha hb hab using 1
    calc EuclideanGeometry.orthComplProj u x + (a * t₁ + b * t₂) • (‖u‖⁻¹ • u)
        = (a + b) • EuclideanGeometry.orthComplProj u x + (a * t₁ + b * t₂) • (‖u‖⁻¹ • u) := by
          rw [hab, one_smul]
      _ = a • _ + b • _ := by module
  exact Subset.antisymm (fun _ ht ↦ ⟨csInf_le hsect_cpt.bddBelow ht,
    le_csSup hsect_cpt.bddAbove ht⟩) (fun _ ht ↦ hsect_conv.ordConnected.out
    (hsect_cpt.isClosed.csInf_mem hne hsect_cpt.bddBelow)
    (hsect_cpt.isClosed.csSup_mem hne hsect_cpt.bddAbove) ht)

private lemma volume_steinerLineSection_eq_line {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : ‖u‖ = 1) (A : Set E) (x : E) :
    volume {t : ℝ | x + t • u ∈ A} = volume (Set.steinerLineSection u A x) := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hunit : ‖u‖⁻¹ • u = u := by simp [hu]
  conv_lhs => rw [← orthComplProj_add_inner_unitDir hu0 x]; simp only [hunit]
  rw [TauCeti.volume_lineSection_add_smul u A (EuclideanGeometry.orthComplProj u x) ⟪u, x⟫_ℝ]
  congr 1; ext t; simp [Set.mem_steinerLineSection_iff, hunit]
end PrivateHelpers

/-! ### Closed Steiner symmetrization and spherical symmetrization (`def:symm-closed-steiner`) -/

namespace Set
section ClosedSteinerSymmetral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Measure-theoretic closed Steiner symmetral of `A ⊆ E` along `u : E`. -/
noncomputable def closedSteinerSymmetral (u : E) (A : Set E) : Set E :=
  @ite _ (u = 0) (Classical.propDecidable _) A
    {x : E | EuclideanGeometry.orthComplProj u x ∈ EuclideanGeometry.orthComplProj u '' A ∧
      ENNReal.ofReal (2 * |⟪‖u‖⁻¹ • u, x⟫_ℝ|) ≤ volume (steinerLineSection u A x)}

/-- Definitional unfolding of `Set.closedSteinerSymmetral`. -/
theorem closedSteinerSymmetral_def (u : E) (A : Set E) : closedSteinerSymmetral u A =
    @ite _ (u = 0) (Classical.propDecidable _) A
      {x : E | EuclideanGeometry.orthComplProj u x ∈ EuclideanGeometry.orthComplProj u '' A ∧
        ENNReal.ofReal (2 * |⟪‖u‖⁻¹ • u, x⟫_ℝ|) ≤ volume (steinerLineSection u A x)} := rfl

@[simp, grind =]
theorem closedSteinerSymmetral_zero (A : Set E) : closedSteinerSymmetral (0 : E) A = A := by
  simp [closedSteinerSymmetral_def]

/-- Membership criterion for `Set.closedSteinerSymmetral` in any nonzero direction `u ≠ 0`. -/
theorem mem_closedSteinerSymmetral {u : E} (hu : u ≠ 0) {A : Set E} {x : E} :
    x ∈ closedSteinerSymmetral u A ↔
      EuclideanGeometry.orthComplProj u x ∈ EuclideanGeometry.orthComplProj u '' A ∧
        ENNReal.ofReal (2 * |⟪‖u‖⁻¹ • u, x⟫_ℝ|) ≤ volume (steinerLineSection u A x) := by
  simp [closedSteinerSymmetral_def, hu]

/-- Unconditional membership characterization of `Set.closedSteinerSymmetral`. -/
theorem mem_closedSteinerSymmetral_iff (u : E) (A : Set E) (x : E) :
    x ∈ closedSteinerSymmetral u A ↔ (u = 0 ∧ x ∈ A) ∨
      (u ≠ 0 ∧ EuclideanGeometry.orthComplProj u x ∈ EuclideanGeometry.orthComplProj u '' A ∧
        ENNReal.ofReal (2 * |⟪‖u‖⁻¹ • u, x⟫_ℝ|) ≤ volume (steinerLineSection u A x)) := by
  by_cases hu : u = 0 <;> simp [hu, mem_closedSteinerSymmetral]

@[simp, grind =]
theorem closedSteinerSymmetral_empty (u : E) : closedSteinerSymmetral u (∅ : Set E) = ∅ := by
  by_cases hu : u = 0 <;> [simp [hu]; (ext x; simp [mem_closedSteinerSymmetral hu])]

@[simp, grind =]
theorem closedSteinerSymmetral_univ (u : E) : closedSteinerSymmetral u (univ : Set E) = univ := by
  by_cases hu : u = 0; case pos => simp [hu]
  ext x; rw [mem_closedSteinerSymmetral hu, image_univ]
  exact iff_of_true ⟨⟨EuclideanGeometry.orthComplProj u x, by simp⟩,
    by rw [show steinerLineSection u univ x = univ by ext t; simp, Real.volume_univ]; exact le_top⟩
    trivial

/-- Monotonicity of `Set.closedSteinerSymmetral` under set inclusion. -/
theorem closedSteinerSymmetral_mono (u : E) {A B : Set E} (hAB : A ⊆ B) :
    closedSteinerSymmetral u A ⊆ closedSteinerSymmetral u B := by
  by_cases hu : u = 0; case pos => simpa [hu] using hAB
  intro x hx; rw [mem_closedSteinerSymmetral hu] at hx ⊢
  exact ⟨image_mono hAB hx.1,
    hx.2.trans (measure_mono fun t ht ↦ hAB (mem_steinerLineSection_iff.mp ht))⟩

/-- Rescaling the direction by a nonzero scalar leaves `Set.closedSteinerSymmetral` unchanged. -/
theorem closedSteinerSymmetral_smul_left {c : ℝ} (hc : c ≠ 0) (u : E) (A : Set E) :
    closedSteinerSymmetral (c • u) A = closedSteinerSymmetral u A := by
  by_cases hu : u = 0; case pos => simp [hu]
  ext x; rw [mem_closedSteinerSymmetral (smul_ne_zero hc hu), mem_closedSteinerSymmetral hu,
    EuclideanGeometry.orthComplProj_smul_left hc u, volume_steinerLineSection_smul_left hc hu,
    show |⟪‖c • u‖⁻¹ • (c • u), x⟫_ℝ| = |⟪‖u‖⁻¹ • u, x⟫_ℝ| by
      rw [norm_smul, Real.norm_eq_abs, smul_smul, mul_inv, mul_assoc, real_inner_smul_left,
        real_inner_smul_left, abs_mul, abs_mul, abs_mul, abs_mul, abs_inv, abs_abs,
        show |c|⁻¹ * (|‖u‖⁻¹| * |c|) = |‖u‖⁻¹| by
          rw [mul_comm |‖u‖⁻¹|, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hc), one_mul]]]

@[simp, grind =]
theorem closedSteinerSymmetral_neg (u : E) (A : Set E) :
    closedSteinerSymmetral (-u) A = closedSteinerSymmetral u A := by
  simpa using closedSteinerSymmetral_smul_left (c := -1) (by norm_num) u A

@[simp, grind =]
theorem closedSteinerSymmetral_nonempty_iff (u : E) (A : Set E) :
    (closedSteinerSymmetral u A).Nonempty ↔ A.Nonempty := by
  by_cases hu : u = 0; · simp [hu]
  exact ⟨fun ⟨x, hx⟩ ↦ let ⟨y, hy, _⟩ := ((mem_closedSteinerSymmetral hu).mp hx).1; ⟨y, hy⟩,
    fun ⟨x₀, hx₀⟩ ↦ ⟨EuclideanGeometry.orthComplProj u x₀,
      (mem_closedSteinerSymmetral hu).mpr ⟨⟨x₀, hx₀, by simp⟩, by simp [real_inner_smul_left]⟩⟩⟩

/-- Scaling covariance of `Set.closedSteinerSymmetral` under arbitrary real dilations `c • A`. -/
theorem closedSteinerSymmetral_smul (u : E) (c : ℝ) (A : Set E) :
    closedSteinerSymmetral u (c • A) = c • closedSteinerSymmetral u A := by
  by_cases hu : u = 0; case pos => simp [hu]
  by_cases hc : c = 0
  · subst hc; rcases A.eq_empty_or_nonempty with rfl | hAne; · simp
    rw [zero_smul_set hAne, zero_smul_set ((closedSteinerSymmetral_nonempty_iff u A).mpr hAne)]
    ext x; rw [mem_closedSteinerSymmetral hu, Set.mem_zero]
    refine ⟨fun ⟨⟨y, hy, hyx⟩, hvol⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨0, Set.zero_mem_zero, rfl⟩, by simp⟩⟩
    rw [Set.mem_zero] at hy; subst hy; rw [map_zero] at hyx
    have hne0 : (‖u‖⁻¹ • u : E) ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_unitDir hu]; simp)
    rw [show steinerLineSection u (0 : Set E) x = {0} by
      ext t; simp [mem_steinerLineSection_iff, ← hyx, hne0], Real.volume_singleton,
      nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hvol
    have h0 : ⟪‖u‖⁻¹ • u, x⟫_ℝ = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
    rw [← orthComplProj_add_inner_unitDir hu x, ← hyx, h0, zero_smul, add_zero]
  · ext x; rw [mem_smul_set_iff_inv_smul_mem₀ hc, mem_closedSteinerSymmetral hu,
      mem_closedSteinerSymmetral hu]
    have hproj : EuclideanGeometry.orthComplProj u x ∈
        EuclideanGeometry.orthComplProj u '' (c • A) ↔
        EuclideanGeometry.orthComplProj u (c⁻¹ • x) ∈ EuclideanGeometry.orthComplProj u '' A := by
      simp only [mem_image, mem_smul_set_iff_inv_smul_mem₀ hc, map_smul]
      exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨c⁻¹ • y, hy, by rw [map_smul, h]⟩, fun ⟨y, hy, h⟩ ↦ ⟨c • y,
        by rwa [inv_smul_smul₀ hc], by rw [map_smul, h, smul_inv_smul₀ hc]⟩⟩
    rw [show steinerLineSection u (c • A) x =
        (fun t ↦ c⁻¹ * t) ⁻¹' steinerLineSection u A (c⁻¹ • x) by
        ext t; simp only [mem_steinerLineSection_iff, mem_preimage,
          mem_smul_set_iff_inv_smul_mem₀ hc, map_smul, smul_add, smul_smul, mul_assoc],
      Real.volume_preimage_mul_left (inv_ne_zero hc), inv_inv, real_inner_smul_right, abs_mul,
      abs_inv, show ENNReal.ofReal (2 * |⟪‖u‖⁻¹ • u, x⟫_ℝ|) =
        ENNReal.ofReal |c| * ENNReal.ofReal (2 * (|c|⁻¹ * |⟪‖u‖⁻¹ • u, x⟫_ℝ|)) by
        rw [← ENNReal.ofReal_mul (abs_nonneg c)]; congr 1; field_simp [abs_ne_zero.mpr hc],
      ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (abs_pos.mpr hc)).ne'
        ENNReal.ofReal_ne_top, hproj]

@[simp, grind =]
theorem orthComplProj_image_closedSteinerSymmetral (u : E) (A : Set E) :
    EuclideanGeometry.orthComplProj u '' closedSteinerSymmetral u A =
      EuclideanGeometry.orthComplProj u '' A := by
  by_cases hu : u = 0; case pos => simp [hu]
  ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ((mem_closedSteinerSymmetral hu).mp hx).1,
    fun ⟨x, hx, h⟩ ↦ ⟨EuclideanGeometry.orthComplProj u x,
      (mem_closedSteinerSymmetral hu).mpr ⟨⟨x, hx, by simp⟩, by simp [real_inner_smul_left]⟩,
      by rw [← h, EuclideanGeometry.orthComplProj_orthComplProj]⟩⟩

@[simp, grind =]
theorem preimage_orthReflection_closedSteinerSymmetral (u : E) (A : Set E) :
    EuclideanGeometry.orthReflection u ⁻¹' closedSteinerSymmetral u A =
      closedSteinerSymmetral u A := by
  by_cases hu : u = 0; case pos => simp [hu]
  ext x; rw [mem_preimage, mem_closedSteinerSymmetral hu, mem_closedSteinerSymmetral hu,
    EuclideanGeometry.orthComplProj_orthReflection,
    show steinerLineSection u A (EuclideanGeometry.orthReflection u x) = steinerLineSection u A x by
      ext t; simp [mem_steinerLineSection_iff],
    show ⟪‖u‖⁻¹ • u, EuclideanGeometry.orthReflection u x⟫_ℝ = -⟪‖u‖⁻¹ • u, x⟫_ℝ by
      rw [← EuclideanGeometry.orthReflection_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hu)) u,
        EuclideanGeometry.inner_orthReflection_self_right], abs_neg]

@[simp, grind =]
theorem orthReflection_image_closedSteinerSymmetral (u : E) (A : Set E) :
    EuclideanGeometry.orthReflection u '' closedSteinerSymmetral u A =
      closedSteinerSymmetral u A := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact mem_preimage.mp <|
      (preimage_orthReflection_closedSteinerSymmetral u A).symm ▸ hx
  · intro hy; exact ⟨EuclideanGeometry.orthReflection u y, mem_preimage.mp <|
      (preimage_orthReflection_closedSteinerSymmetral u A).symm ▸ hy,
      EuclideanGeometry.orthReflection_orthReflection u y⟩

@[simp, grind =]
theorem closedSteinerSymmetral_idem (u : E) (A : Set E) :
    closedSteinerSymmetral u (closedSteinerSymmetral u A) = closedSteinerSymmetral u A := by
  by_cases hu : u = 0; case pos => simp [hu]
  ext x; rw [mem_closedSteinerSymmetral hu, mem_closedSteinerSymmetral hu,
    orthComplProj_image_closedSteinerSymmetral]
  by_cases hproj : EuclideanGeometry.orthComplProj u x ∈ EuclideanGeometry.orthComplProj u '' A
  case neg => simp [hproj]
  rw [show steinerLineSection u (closedSteinerSymmetral u A) x =
      {t : ℝ | ENNReal.ofReal (2 * |t|) ≤ volume (steinerLineSection u A x)} by
    ext t
    have hpt : EuclideanGeometry.orthComplProj u
        (EuclideanGeometry.orthComplProj u x + t • (‖u‖⁻¹ • u)) =
        EuclideanGeometry.orthComplProj u x := by simp [EuclideanGeometry.orthComplProj_self]
    have hst : steinerLineSection u A (EuclideanGeometry.orthComplProj u x + t • (‖u‖⁻¹ • u)) =
        steinerLineSection u A x := by ext s; simp [mem_steinerLineSection_iff, hpt]
    have hit : ⟪‖u‖⁻¹ • u, EuclideanGeometry.orthComplProj u x + t • (‖u‖⁻¹ • u)⟫_ℝ = t := by
      rw [inner_add_right, real_inner_smul_left, EuclideanGeometry.inner_orthComplProj_right,
        mul_zero, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_unitDir hu,
        one_pow, mul_one]
    simp [mem_steinerLineSection_iff, mem_closedSteinerSymmetral hu, hpt, hproj, hst, hit]]
  set L := volume (steinerLineSection u A x)
  rcases eq_or_ne L ⊤ with htop | hfin; · simp [htop]
  rw [show {t : ℝ | ENNReal.ofReal (2 * |t|) ≤ L} = Icc (-(L.toReal / 2)) (L.toReal / 2) by
    ext t; rw [mem_ofPred_eq, mem_Icc, ← abs_le, ENNReal.ofReal_le_iff_le_toReal hfin,
      le_div_iff₀' (by norm_num : (0 : ℝ) < 2)], Real.volume_Icc, sub_neg_eq_add, add_halves,
    ENNReal.ofReal_toReal hfin]

@[simp, grind =]
theorem closedSteinerSymmetral_closedBall_zero (u : E) (r : ℝ) :
    closedSteinerSymmetral u (Metric.closedBall (0 : E) r) = Metric.closedBall (0 : E) r := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Metric.closedBall_eq_empty.mpr hr, closedSteinerSymmetral_empty]
  · by_cases hu : u = 0; case pos => simp [hu]
    ext x; rw [mem_closedSteinerSymmetral hu, mem_closedBall_zero_iff]
    by_cases hproj : ‖EuclideanGeometry.orthComplProj u x‖ ≤ r
    · have hsq_nn : 0 ≤ r ^ 2 - ‖EuclideanGeometry.orthComplProj u x‖ ^ 2 := by
        nlinarith [norm_nonneg (EuclideanGeometry.orthComplProj u x)]
      have hpyth : ‖x‖ ^ 2 = ⟪‖u‖⁻¹ • u, x⟫_ℝ ^ 2 + ‖EuclideanGeometry.orthComplProj u x‖ ^ 2 := by
        have h := EuclideanGeometry.norm_sq_eq_inner_sq_add_norm_orthComplProj_sq
          (norm_unitDir hu) x
        rwa [EuclideanGeometry.orthComplProj_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hu)) u]
          at h
      rw [show steinerLineSection u (Metric.closedBall (0 : E) r) x =
          Icc (-√(r ^ 2 - ‖EuclideanGeometry.orthComplProj u x‖ ^ 2))
            √(r ^ 2 - ‖EuclideanGeometry.orthComplProj u x‖ ^ 2) by
          ext t; rw [mem_steinerLineSection_iff, mem_closedBall_zero_iff, mem_Icc, ← abs_le,
            Real.le_sqrt (abs_nonneg t) hsq_nn, ← (sq_le_sq₀ (norm_nonneg _) hr),
            norm_orthComplProj_add_smul_unitDir_sq hu, sq_abs, le_sub_iff_add_le'],
        Real.volume_Icc, sub_neg_eq_add, ← two_mul, ENNReal.ofReal_le_ofReal_iff (by positivity)]
      refine ⟨fun ⟨_, hle⟩ ↦ (sq_le_sq₀ (norm_nonneg x) hr).mp ?_, fun hx ↦
        ⟨⟨EuclideanGeometry.orthComplProj u x, mem_closedBall_zero_iff.mpr hproj, by simp⟩, ?_⟩⟩
      · have hsq := (Real.le_sqrt (abs_nonneg _) hsq_nn).mp (by linarith); rw [sq_abs] at hsq
        linarith
      · have hsq := (sq_le_sq₀ (norm_nonneg x) hr).mpr hx
        linarith [(Real.le_sqrt (abs_nonneg _) hsq_nn).mpr (by rw [sq_abs]; linarith [hpyth])]
    · exact iff_of_false (fun ⟨⟨y, hy, hyx⟩, _⟩ ↦ hproj (hyx ▸
        (EuclideanGeometry.norm_orthComplProj_apply_le u y).trans (mem_closedBall_zero_iff.mp hy)))
        fun hx ↦ hproj ((EuclideanGeometry.norm_orthComplProj_apply_le u x).trans hx)
end ClosedSteinerSymmetral

section SphericalSymmetral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Spherical (Schwarz) symmetral `A^⋆` of `A ⊆ E`: `∅` if `A = ∅`, and otherwise the
origin-centered closed ball of radius `(volume.real A / volume.real (closedBall 0 1)) ^ (1 / d)`. -/
noncomputable def sphericalSymmetral (A : Set E) : Set E :=
  @ite _ (A = ∅) (Classical.propDecidable _) ∅ (Metric.closedBall (0 : E)
    (((volume A).toReal / (volume (Metric.closedBall (0 : E) 1)).toReal) ^
      (1 / (Module.finrank ℝ E : ℝ))))

/-- Definitional unfolding of `Set.sphericalSymmetral`. -/
theorem sphericalSymmetral_def (A : Set E) : sphericalSymmetral A =
    @ite _ (A = ∅) (Classical.propDecidable _) ∅ (Metric.closedBall (0 : E) (((volume A).toReal /
      (volume (Metric.closedBall (0 : E) 1)).toReal) ^ (1 / (Module.finrank ℝ E : ℝ)))) := rfl

@[simp, grind =]
theorem sphericalSymmetral_empty : sphericalSymmetral (∅ : Set E) = ∅ := by
  simp [sphericalSymmetral_def]

/-- For nonempty `A ⊆ E`, `sphericalSymmetral A` is `Metric.closedBall 0 r(A)`. -/
theorem sphericalSymmetral_eq_closedBall {A : Set E} (hA : A.Nonempty) :
    sphericalSymmetral A = Metric.closedBall (0 : E)
      (((volume A).toReal / (volume (Metric.closedBall (0 : E) 1)).toReal) ^
        (1 / (Module.finrank ℝ E : ℝ))) := by simp [sphericalSymmetral_def, hA.ne_empty]

/-- The spherical symmetral of any subset `A ⊆ E` is compact. -/
theorem isCompact_sphericalSymmetral (A : Set E) : IsCompact (sphericalSymmetral A) := by
  rcases A.eq_empty_or_nonempty with rfl | hA <;>
    [simp; (rw [sphericalSymmetral_eq_closedBall hA]; exact isCompact_closedBall _ _)]

/-- Spherical symmetrization preserves the volume of every finite-volume subset `A ⊆ E`. -/
theorem volume_sphericalSymmetral {A : Set E} (hfin : volume A ≠ ∞) :
    volume (sphericalSymmetral A) = volume A := by
  rcases A.eq_empty_or_nonempty with rfl | hA; · simp
  rw [sphericalSymmetral_eq_closedBall hA]
  set r : ℝ := ((volume A).toReal / (volume (Metric.closedBall (0 : E) 1)).toReal) ^
    (1 / (Module.finrank ℝ E : ℝ))
  have hr_nonneg : 0 ≤ r := by positivity
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.eq_univ_of_nonempty hA,
      Subsingleton.eq_univ_of_nonempty ⟨0, Metric.mem_closedBall_self hr_nonneg⟩]
  · have hd_ne : (Module.finrank ℝ E : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := E)).ne'
    have hvol1_pos : 0 < (volume (Metric.closedBall (0 : E) 1)).toReal := ENNReal.toReal_pos
      ((Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
        (measure_mono Metric.ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
    rw [Measure.addHaar_closedBall' volume (0 : E) hr_nonneg, show r ^ Module.finrank ℝ E =
      (volume A).toReal / (volume (Metric.closedBall (0 : E) 1)).toReal by
      dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hd_ne, Real.rpow_one]]
    conv_lhs => rhs; rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hvol1_pos.ne',
      ENNReal.ofReal_toReal hfin]

/-- Real-valued volume preservation under spherical symmetrization for finite-volume sets. -/
theorem volume_real_sphericalSymmetral {A : Set E} (hfin : volume A ≠ ∞) :
    volume.real (sphericalSymmetral A) = volume.real A := by
  rw [measureReal_def, measureReal_def, volume_sphericalSymmetral hfin]

@[simp, grind =]
theorem closedSteinerSymmetral_sphericalSymmetral (u : E) (A : Set E) :
    closedSteinerSymmetral u (sphericalSymmetral A) = sphericalSymmetral A := by
  rcases A.eq_empty_or_nonempty with rfl | hA <;>
    [simp; rw [sphericalSymmetral_eq_closedBall hA, closedSteinerSymmetral_closedBall_zero]]
end SphericalSymmetral
end Set
namespace ConvexBody

/-- On `K : ConvexBody E`, `Set.sphericalSymmetral (K : Set E)` is `closedBall 0 K.volumeRadius`. -/
theorem sphericalSymmetral_coe {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : ConvexBody E) :
    Set.sphericalSymmetral (K : Set E) = Metric.closedBall (0 : E) K.volumeRadius := by
  rw [Set.sphericalSymmetral_eq_closedBall K.nonempty, volumeRadius_def, one_div, measureReal_def,
    measureReal_def]
end ConvexBody

/-! ### Compactness, perimeter, and nested intersection (`thm:symm-closed-steiner-basic`) -/

namespace Set
section ClosedSteinerProperties
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On every compact convex set `A ⊆ E`, `Set.closedSteinerSymmetral` agrees with the chord-span
closed Steiner symmetral `Set.steinerSymmetral`. -/
theorem closedSteinerSymmetral_eq_steinerSymmetral_of_isCompact_of_convex (u : E) {A : Set E}
    (hA_cpt : IsCompact A) (hA_conv : Convex ℝ A) :
    closedSteinerSymmetral u A = steinerSymmetral u A := by
  by_cases hu : u = 0; case pos => simp [hu]
  ext x; rw [mem_closedSteinerSymmetral hu, mem_steinerSymmetral_iff_of_ne_zero hu,
    orthComplProj_mem_image_iff_nonempty hu]
  refine and_congr_right fun hne ↦ ?_
  have hsect_cpt := isCompact_steinerLineSection_aux hu hA_cpt x
  have hIcc := steinerLineSection_eq_Icc_of_isCompact_of_convex hu hA_cpt hA_conv hne
  have hle : sInf (steinerLineSection u A x) ≤ sSup (steinerLineSection u A x) :=
    let ⟨_, ht⟩ := hne; (csInf_le hsect_cpt.bddBelow ht).trans (le_csSup hsect_cpt.bddAbove ht)
  rw [show volume (steinerLineSection u A x) =
      ENNReal.ofReal (sSup (steinerLineSection u A x) - sInf (steinerLineSection u A x)) by
      conv_lhs => rw [hIcc, Real.volume_Icc], ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hle)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For any nonzero direction `u ≠ 0` and compact set `A ⊆ E`, the line-section length
`x ↦ volume (steinerLineSection u A x)` is upper semicontinuous on `E`. -/
theorem upperSemicontinuous_volume_steinerLineSection {u : E} (hu : u ≠ 0) {A : Set E}
    (hA : IsCompact A) :
    UpperSemicontinuous (fun x : E ↦ volume (steinerLineSection u A x)) := by
  intro x₀ y hy; obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall (0 : E)
  obtain ⟨U, hAU, hU_open, hUy⟩ := Set.exists_isOpen_lt_of_lt (steinerLineSection u A x₀) y hy
  let φ : E × ℝ → E := fun p ↦ EuclideanGeometry.orthComplProj u p.1 + p.2 • (‖u‖⁻¹ • u)
  obtain ⟨V, W, hV_open, _, hx₀V, hKW, hVW⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc.diff hU_open) (hA.isClosed.isOpen_compl.preimage (by dsimp [φ]; fun_prop))
    (show ({x₀} : Set E) ×ˢ (Icc (-R) R \ U) ⊆ φ ⁻¹' Aᶜ by
      rintro ⟨x, t⟩ ⟨hx, ht⟩ hmem; rw [mem_singleton_iff] at hx; subst hx
      exact ht.2 (hAU (by simpa [φ, mem_steinerLineSection_iff] using hmem)))
  filter_upwards [hV_open.mem_nhds (hx₀V rfl)] with x hx
  have hsub : steinerLineSection u A x ⊆ U := fun t ht ↦ by
    by_contra htU; exact hVW (⟨hx, hKW ⟨steinerLineSection_subset_Icc hu hR x ht, htU⟩⟩ :
      (x, t) ∈ V ×ˢ W) (by simpa [φ, mem_steinerLineSection_iff] using ht)
  exact (measure_mono hsub).trans_lt hUy

/-- Upper semicontinuity of the section-length profile on the orthogonal hyperplane `(ℝ ∙ u)ᗮ`. -/
theorem upperSemicontinuous_volume_steinerLineSection_orth {u : E} (hu : u ≠ 0) {A : Set E}
    (hA : IsCompact A) :
    UpperSemicontinuous (fun x' : (ℝ ∙ u)ᗮ ↦ volume (steinerLineSection u A (x' : E))) :=
  (upperSemicontinuous_volume_steinerLineSection hu hA).comp continuous_subtype_val
end ClosedSteinerProperties
end Set
namespace IsCompact
/-- **Compactness of closed Steiner symmetrals**: if `A ⊆ E` is compact, then
`Set.closedSteinerSymmetral u A` is compact for every direction `u : E`. -/
theorem closedSteinerSymmetral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Set E} (hA : IsCompact A) (u : E) : IsCompact (Set.closedSteinerSymmetral u A) := by
  by_cases hu : u = 0; case pos => simpa [hu] using hA
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩; · simp
  obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall (0 : E)
  have hclosed_len : IsClosed {x : E |
      ENNReal.ofReal (2 * |⟪‖u‖⁻¹ • u, x⟫_ℝ|) ≤ volume (Set.steinerLineSection u A x)} := by
    rw [← isOpen_compl_iff, isOpen_iff_eventually]
    intro x₀ hx₀; simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hx₀
    obtain ⟨m, hm1, hm2⟩ := exists_between hx₀
    filter_upwards [Set.upperSemicontinuous_volume_steinerLineSection hu hA x₀ m hm1,
      (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun x : E ↦
        2 * |⟪‖u‖⁻¹ • u, x⟫_ℝ|)).continuousAt.tendsto (Ioi_mem_nhds hm2)] with x hx1 hx2
    exact not_le_of_gt (hx1.trans hx2)
  refine (((hA.image (EuclideanGeometry.orthComplProj u).continuous).prod
    (isCompact_Icc (a := -R) (b := R))).image
    (by fun_prop : Continuous fun p : E × ℝ ↦ p.1 + p.2 • (‖u‖⁻¹ • u))).of_isClosed_subset (by
    rw [show Set.closedSteinerSymmetral u A =
        ((EuclideanGeometry.orthComplProj u) ⁻¹' (EuclideanGeometry.orthComplProj u '' A)) ∩
          {x : E | ENNReal.ofReal (2 * |⟪‖u‖⁻¹ • u, x⟫_ℝ|) ≤
            volume (Set.steinerLineSection u A x)} by
          ext x; rw [Set.mem_closedSteinerSymmetral hu]; rfl]
    exact ((hA.image (EuclideanGeometry.orthComplProj u).continuous).isClosed.preimage
      (EuclideanGeometry.orthComplProj u).continuous).inter hclosed_len) fun x hx ↦ ?_
  rw [Set.mem_closedSteinerSymmetral hu] at hx
  have hvol_le : ENNReal.ofReal (2 * |⟪‖u‖⁻¹ • u, x⟫_ℝ|) ≤ ENNReal.ofReal (2 * R) :=
    hx.2.trans ((measure_mono (steinerLineSection_subset_Icc hu hR x)).trans_eq
      (by rw [Real.volume_Icc, sub_neg_eq_add, ← two_mul]))
  have hR0 : 0 ≤ R := (norm_nonneg a₀).trans (mem_closedBall_zero_iff.mp (hR ha₀))
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at hvol_le
  exact ⟨(EuclideanGeometry.orthComplProj u x, ⟪‖u‖⁻¹ • u, x⟫_ℝ),
    ⟨hx.1, abs_le.mp (by linarith)⟩, orthComplProj_add_inner_unitDir hu x⟩
end IsCompact
namespace Set
section ClosedSteinerProperties
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `TauCeti.steinerSymmetrization` is always contained in `Set.closedSteinerSymmetral`. -/
theorem steinerSymmetrization_subset_closedSteinerSymmetral {u : E} (hu : ‖u‖ = 1) (A : Set E) :
    TauCeti.steinerSymmetrization u hu A ⊆ closedSteinerSymmetral u A := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  intro x hx; rw [TauCeti.mem_steinerSymmetrization_iff, Metric.mem_eball, edist_zero_right,
    Real.eNorm_eq_ofReal_abs, volume_steinerLineSection_eq_line hu A x] at hx
  rw [mem_closedSteinerSymmetral hu0, show ‖u‖⁻¹ • u = u by simp [hu]]
  have hpos : 0 < volume (steinerLineSection u A x) := by
    by_contra! hle; rw [nonpos_iff_eq_zero.mp hle, ENNReal.zero_div] at hx; exact not_lt_zero hx
  exact ⟨(orthComplProj_mem_image_iff_nonempty hu0 A x).mpr
    (nonempty_iff_ne_empty.2 fun hempty ↦ by simp [hempty] at hpos),
    (two_mul_ofReal_lt_iff.mp hx).le⟩

/-- **Almost-everywhere agreement with `TauCeti.steinerSymmetrization`** for unit `u` and
null-measurable `A`. -/
theorem closedSteinerSymmetral_ae_eq_tauCeti [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {u : E} (hu : ‖u‖ = 1) {A : Set E} (hA : NullMeasurableSet A volume) :
    closedSteinerSymmetral u A =ᵐ[volume] TauCeti.steinerSymmetrization u hu A := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hunit : ‖u‖⁻¹ • u = u := by simp [hu]
  set S₁ := closedSteinerSymmetral u A; set S₂ := TauCeti.steinerSymmetrization u hu A
  have hsub : S₂ ⊆ S₁ := steinerSymmetrization_subset_closedSteinerSymmetral hu A
  let Φ := (TauCeti.orthogonalLineEquiv u hu).symm
  let L : (ℝ ∙ u)ᗮ → ℝ≥0∞ := fun y ↦ volume {t : ℝ | (y : E) + t • u ∈ A}
  have hL : AEMeasurable L volume := TauCeti.aemeasurable_volume_lineSection u hu hA
  let L' : (ℝ ∙ u)ᗮ → ℝ≥0∞ := hL.mk L
  let M₀ : Set ((ℝ ∙ u)ᗮ × ℝ) := {p | ENNReal.ofReal (2 * |p.2|) = L' p.1}
  have hM₀_meas : MeasurableSet M₀ := (isClosed_diagonal (X := ℝ≥0∞)).measurableSet.preimage
    ((ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.mul (continuous_abs.measurable.comp measurable_snd))).prodMk
      (hL.measurable_mk.comp measurable_fst))
  have hM₀_vol : (volume.prod volume) M₀ = 0 := by
    rw [Measure.prod_apply hM₀_meas]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y ↦ measure_mono_null
      (fun t ht ↦ ?_)
      (((finite_singleton ((L' y).toReal / 2)).insert (-(L' y).toReal / 2)).measure_zero volume))
    simp only [M₀, mem_preimage, mem_ofPred_eq] at ht
    rcases eq_or_ne (L' y) ⊤ with htop | hfin
    · rw [htop] at ht; exact absurd ht ENNReal.ofReal_ne_top
    · have h2t : 2 * |t| = (L' y).toReal := by rw [← ht, ENNReal.toReal_ofReal (by positivity)]
      rcases abs_eq (div_nonneg ENNReal.toReal_nonneg (by positivity)) |>.mp
          (by linarith : |t| = (L' y).toReal / 2) with h | h <;> [exact Or.inr (by simp [h]);
        exact Or.inl (by linarith)]
  have hΦ_mp : MeasurePreserving Φ volume (volume.prod volume) :=
    MeasurePreserving.symm (TauCeti.orthogonalLineEquiv u hu).toHomeomorph.toMeasurableEquiv
      (TauCeti.measurePreserving_orthogonalLineEquiv u hu)
  let Z : Set (ℝ ∙ u)ᗮ := toMeasurable volume {y | L y ≠ L' y}
  have hN₀_vol : volume (Φ ⁻¹' M₀) = 0 := by
    rw [hΦ_mp.measure_preimage hM₀_meas.nullMeasurableSet, hM₀_vol]
  have hN₁_vol : volume (Φ ⁻¹' (Z ×ˢ univ)) = 0 := by
    rw [hΦ_mp.measure_preimage ((measurableSet_toMeasurable _ _).prod MeasurableSet.univ
      ).nullMeasurableSet, Measure.prod_prod, show volume Z = 0 by
      rw [measure_toMeasurable]; exact ae_iff.mp hL.ae_eq_mk, zero_mul]
  have hsub_Z : S₁ \ S₂ ⊆ Φ ⁻¹' M₀ ∪ Φ ⁻¹' (Z ×ˢ univ) := fun x ⟨hx1, hx2⟩ ↦ by
    rw [mem_closedSteinerSymmetral hu0, hunit] at hx1
    rw [TauCeti.mem_steinerSymmetrization_iff, Metric.mem_eball, edist_zero_right,
      Real.eNorm_eq_ofReal_abs, two_mul_ofReal_lt_iff, not_lt] at hx2
    have hsect_eq : volume (steinerLineSection u A x) = L (Φ x).1 := by
      have h1 : ((Φ x).1 : E) = EuclideanGeometry.orthComplProj u x := by
        simpa [Φ, TauCeti.orthogonalLineEquiv_symm_fst] using
          (EuclideanGeometry.orthComplProj_apply_of_norm_eq_one hu x).symm
      dsimp only [L]; rw [h1]; congr 1; ext t; simp [mem_steinerLineSection_iff, hunit]
    have heq : ENNReal.ofReal (2 * |(Φ x).2|) = L (Φ x).1 := by
      rw [TauCeti.orthogonalLineEquiv_symm_snd u hu x]
      exact le_antisymm (hx1.2.trans_eq hsect_eq)
        ((by rw [volume_steinerLineSection_eq_line hu A x, hsect_eq] :
          volume {t : ℝ | x + t • u ∈ A} = L (Φ x).1).symm.trans_le hx2)
    by_cases hLL' : L (Φ x).1 = L' (Φ x).1
    · exact Or.inl (by simp only [M₀, mem_preimage, mem_ofPred_eq]; rw [← hLL', heq])
    · exact Or.inr ⟨subset_toMeasurable volume {y | L y ≠ L' y} hLL', trivial⟩
  exact measure_symmDiff_eq_zero_iff.mp (by
    rw [symmDiff_def, sdiff_eq_empty.mpr hsub, union_empty]
    exact measure_mono_null hsub_Z
      (le_antisymm ((measure_union_le _ _).trans (by rw [hN₀_vol, hN₁_vol, add_zero])) zero_le))

/-- `Set.closedSteinerSymmetral` preserves Lebesgue null-measurability. -/
theorem nullMeasurableSet_closedSteinerSymmetral [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (u : E) {A : Set E} (hA : NullMeasurableSet A volume) :
    NullMeasurableSet (closedSteinerSymmetral u A) volume := by
  by_cases hu : u = 0; case pos => simpa [hu] using hA
  have he := norm_unitDir hu
  rw [← closedSteinerSymmetral_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hu)) u]
  exact (TauCeti.nullMeasurableSet_steinerSymmetrization _ he hA).congr
    (closedSteinerSymmetral_ae_eq_tauCeti he hA).symm

/-- `Set.closedSteinerSymmetral` preserves Lebesgue volume for every null-measurable set `A`. -/
@[simp, grind =]
theorem volume_closedSteinerSymmetral [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (u : E) {A : Set E} (hA : NullMeasurableSet A volume) :
    volume (closedSteinerSymmetral u A) = volume A := by
  by_cases hu : u = 0; case pos => simp [hu]
  have he := norm_unitDir hu
  rw [← closedSteinerSymmetral_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hu)) u,
    measure_congr (closedSteinerSymmetral_ae_eq_tauCeti he hA),
    TauCeti.volume_steinerSymmetrization _ he hA]

/-- `Set.closedSteinerSymmetral` preserves real-valued volume for every null-measurable set. -/
theorem volume_real_closedSteinerSymmetral [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (u : E) {A : Set E} (hA : NullMeasurableSet A volume) :
    volume.real (closedSteinerSymmetral u A) = volume.real A := by
  rw [measureReal_def, measureReal_def, volume_closedSteinerSymmetral u hA]

/-- `Set.closedSteinerSymmetral` does not increase the volume of symmetric differences. -/
theorem volume_closedSteinerSymmetral_symmDiff_le [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (u : E) {A B : Set E} (hA : NullMeasurableSet A volume)
    (hB : NullMeasurableSet B volume) :
    volume (closedSteinerSymmetral u A ∆ closedSteinerSymmetral u B) ≤ volume (A ∆ B) := by
  by_cases hu : u = 0; case pos => simp [hu]
  have he := norm_unitDir hu
  rw [← closedSteinerSymmetral_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hu)) u,
    ← closedSteinerSymmetral_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hu)) u,
    measure_congr ((closedSteinerSymmetral_ae_eq_tauCeti he hA).symmDiff
      (closedSteinerSymmetral_ae_eq_tauCeti he hB))]
  exact TauCeti.volume_steinerSymmetrization_symmDiff_le _ he hA hB

/-- **Perimeter monotonicity**: closed Steiner symmetrization does not increase De Giorgi
perimeter. -/
theorem perimeter_closedSteinerSymmetral_le [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (u : E) {A : Set E} (hA : NullMeasurableSet A volume) (hfin : volume A ≠ ∞) :
    TauCeti.perimeter volume ⊤ (closedSteinerSymmetral u A) ≤ TauCeti.perimeter volume ⊤ A := by
  by_cases hu : u = 0; case pos => simp [hu]
  have he := norm_unitDir hu
  rw [← closedSteinerSymmetral_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hu)) u,
    TauCeti.perimeter_congr_ae (ae_restrict_of_ae (closedSteinerSymmetral_ae_eq_tauCeti he hA))]
  exact TauCeti.perimeter_steinerSymmetrization_le _ he hA hfin

/-- Closed Steiner symmetrization preserves nonempty interior. -/
theorem interior_closedSteinerSymmetral_nonempty (u : E) {A : Set E}
    (hA : (interior A).Nonempty) : (interior (closedSteinerSymmetral u A)).Nonempty := by
  by_cases hu : u = 0; case pos => simpa [hu] using hA
  obtain ⟨x₀, hx₀⟩ := hA; obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have he := norm_unitDir hu; set e : E := ‖u‖⁻¹ • u
  have hsymm : TauCeti.steinerSymmetrization e he (Metric.ball x₀ ρ) =
      Metric.ball (x₀ - ⟪e, x₀⟫_ℝ • e) ρ := by
    rw [show Metric.ball x₀ ρ = x₀ +ᵥ Metric.ball (0 : E) ρ by
        ext y; simp [dist_eq_norm, sub_eq_add_neg],
      TauCeti.steinerSymmetrization_vadd, TauCeti.steinerSymmetrization_ball_zero]
    ext y; simp [dist_eq_norm, sub_eq_add_neg, add_comm]
  have hsub : Metric.ball (x₀ - ⟪e, x₀⟫_ℝ • e) ρ ⊆ closedSteinerSymmetral u A := by
    rw [← closedSteinerSymmetral_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hu)) u]
    exact (hsymm ▸ steinerSymmetrization_subset_closedSteinerSymmetral he _).trans
      (closedSteinerSymmetral_mono e (hball.trans interior_subset))
  exact ⟨_, interior_mono hsub (by rw [isOpen_ball.interior_eq]; exact Metric.mem_ball_self hρ)⟩

/-- **Nested intersection identity**: for any decreasing sequence of compact sets `A i`, closed
Steiner symmetrization commutes with countable intersection. -/
theorem closedSteinerSymmetral_iInter_of_antitone (u : E) {A : ℕ → Set E}
    (hA_cpt : ∀ i, IsCompact (A i)) (hA_anti : Antitone A) :
    closedSteinerSymmetral u (⋂ i, A i) = ⋂ i, closedSteinerSymmetral u (A i) := by
  by_cases hu : u = 0; case pos => simp [hu]
  refine Subset.antisymm (subset_iInter fun i ↦ closedSteinerSymmetral_mono u (iInter_subset A i))
    fun x hx ↦ ?_
  rw [mem_iInter] at hx; rw [mem_closedSteinerSymmetral hu]
  refine ⟨?_, ?_⟩
  · let F : ℕ → Set E := fun i ↦
      A i ∩ (EuclideanGeometry.orthComplProj u) ⁻¹' {EuclideanGeometry.orthComplProj u x}
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
      (fun i y hy ↦ ⟨hA_anti (Nat.le_succ i) hy.1, hy.2⟩)
      (fun i ↦ let ⟨y, hy, hyx⟩ := ((mem_closedSteinerSymmetral hu).mp (hx i)).1; ⟨y, hy, hyx⟩)
      ((hA_cpt 0).inter_right
        (isClosed_singleton.preimage (EuclideanGeometry.orthComplProj u).continuous))
      (fun i ↦ (hA_cpt i).isClosed.inter
        (isClosed_singleton.preimage (EuclideanGeometry.orthComplProj u).continuous))
    rw [mem_iInter] at hy; exact ⟨y, mem_iInter.mpr fun i ↦ (hy i).1, (hy 0).2⟩
  · let S : ℕ → Set ℝ := fun i ↦ steinerLineSection u (A i) x
    have hS_cpt : ∀ i, IsCompact (S i) := fun i ↦ isCompact_steinerLineSection_aux hu (hA_cpt i) x
    rw [show steinerLineSection u (⋂ i, A i) x = ⋂ i, S i by
      ext t; simp [S, mem_steinerLineSection_iff]]
    exact ge_of_tendsto (tendsto_measure_iInter_atTop
      (fun i ↦ (hS_cpt i).isClosed.measurableSet.nullMeasurableSet)
      (fun i j hij t ht ↦ hA_anti hij (mem_steinerLineSection_iff.mp ht))
      ⟨0, (hS_cpt 0).measure_lt_top.ne⟩)
      (Eventually.of_forall fun i ↦ ((mem_closedSteinerSymmetral hu).mp (hx i)).2)
end ClosedSteinerProperties

section NonConvexWitness
private lemma orthComplProj_one_real (y : ℝ) : EuclideanGeometry.orthComplProj (1 : ℝ) y = 0 := by
  rw [EuclideanGeometry.orthComplProj_apply]; simp [smul_eq_mul]

/-- Non-convex 1D witness: for `A = [-3, -2] ∪ [2, 3]`, the closed Steiner symmetral along `1`
is `[-1, 1]`. -/
theorem closedSteinerSymmetral_nonConvexUnion_finOne :
    closedSteinerSymmetral (1 : ℝ) (Icc (-3 : ℝ) (-2) ∪ Icc 2 3) = Icc (-1 : ℝ) 1 := by
  let A : Set ℝ := Icc (-3 : ℝ) (-2) ∪ Icc 2 3
  have hvol : volume A = 2 := by
    rw [measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
      measurableSet_Icc, Real.volume_Icc, Real.volume_Icc]; norm_num
  ext x; rw [mem_closedSteinerSymmetral one_ne_zero, orthComplProj_one_real x,
    show steinerLineSection (1 : ℝ) A x = A by
      ext t; simp [mem_steinerLineSection_iff, orthComplProj_one_real],
    hvol, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  simp only [norm_one, inv_one, smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_one,
    ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ 2), mem_Icc, ← abs_le]
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦
    ⟨⟨2, Or.inr ⟨le_rfl, by norm_num⟩, orthComplProj_one_real 2⟩, by linarith⟩⟩

/-- The convex chord-span symmetral of `[-3, -2] ∪ [2, 3]` along `1` is `[-3, 3]`, strictly larger
than its measure-theoretic closed Steiner symmetral `[-1, 1]`. -/
theorem steinerSymmetral_nonConvexUnion_finOne :
    steinerSymmetral (1 : ℝ) (Icc (-3 : ℝ) (-2) ∪ Icc 2 3) = Icc (-3 : ℝ) 3 := by
  let A : Set ℝ := Icc (-3 : ℝ) (-2) ∪ Icc 2 3
  have hne : A.Nonempty := ⟨2, Or.inr ⟨le_rfl, by norm_num⟩⟩
  have hsup : sSup A = 3 := le_antisymm
    (csSup_le hne fun _ hy ↦ hy.elim (fun h ↦ by linarith [h.2]) (fun h ↦ h.2))
    (le_csSup ⟨3, fun _ hy ↦ hy.elim (fun h ↦ by linarith [h.2]) (fun h ↦ h.2)⟩
      (Or.inr ⟨by norm_num, le_rfl⟩))
  have hinf : sInf A = -3 := le_antisymm
    (csInf_le ⟨-3, fun _ hy ↦ hy.elim (fun h ↦ h.1) (fun h ↦ by linarith [h.1])⟩
      (Or.inl ⟨le_rfl, by norm_num⟩))
    (le_csInf hne fun _ hy ↦ hy.elim (fun h ↦ h.1) (fun h ↦ by linarith [h.1]))
  ext x; rw [mem_steinerSymmetral_iff_of_ne_zero one_ne_zero,
    show steinerLineSection (1 : ℝ) A x = A by
      ext t; simp [mem_steinerLineSection_iff, orthComplProj_one_real], hsup, hinf]
  simp only [hne, true_and, norm_one, inv_one, one_smul, RCLike.inner_apply, conj_trivial,
    mem_Icc, ← abs_le]; norm_num

/-- De Giorgi perimeter of `[-3, -2] ∪ [2, 3]` is `4`, strictly greater than `2 = P([-1, 1])`. -/
theorem perimeter_nonConvexUnion_finOne :
    TauCeti.perimeter volume ⊤ (Icc (-3 : ℝ) (-2) ∪ Icc 2 3) = 4 ∧
      TauCeti.perimeter volume ⊤ (closedSteinerSymmetral (1 : ℝ) (Icc (-3 : ℝ) (-2) ∪ Icc 2 3)) =
        2 := by
  let A : Set ℝ := Icc (-3 : ℝ) (-2) ∪ Icc 2 3
  have hP_Icc : ∀ a b : ℝ, a < b → TauCeti.perimeter volume ⊤ (Icc a b) = 2 := fun a b hab ↦ by
    rw [TauCeti.perimeter_congr_ae (ae_restrict_of_ae Ioo_ae_eq_Icc.symm)]
    exact TauCeti.Real.perimeter_Ioo hab
  have hle : TauCeti.perimeter volume ⊤ A ≤ 4 := by
    have hu := TauCeti.perimeter_union_le (μ := (volume : Measure ℝ)) (Ω := ⊤)
      (s := Icc (-3 : ℝ) (-2)) (t := Icc (2 : ℝ) 3)
      measurableSet_Icc.nullMeasurableSet measurableSet_Icc.nullMeasurableSet
    rw [hP_Icc (-3) (-2) (by norm_num), hP_Icc 2 3 (by norm_num)] at hu
    simpa [show (2 : ℝ≥0∞) + 2 = 4 by norm_num] using hu
  have hge : 4 ≤ TauCeti.perimeter volume ⊤ A := by
    refine TauCeti.Real.four_le_perimeter (measurableSet_Icc.union measurableSet_Icc
      ).nullMeasurableSet ((isCompact_Icc.union isCompact_Icc).measure_lt_top.ne) fun I hI hAE ↦ ?_
    have hhit : ∀ a b : ℝ, a < b → Ioo a b ⊆ A → (I ∩ Ioo a b).Nonempty := fun a b hab hsub ↦ by
      by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
      have hpos : 0 < volume (Ioo a b) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
      have hsub' : Ioo a b ⊆ A \ I := fun x hx ↦ ⟨hsub hx, fun hxI ↦
        Set.eq_empty_iff_forall_notMem.mp hempty x ⟨hxI, hx⟩⟩
      exact absurd (hpos.trans_le ((measure_mono hsub').trans_eq (ae_eq_set.mp hAE).1)) (by simp)
    obtain ⟨x₁, hx₁I, hx₁⟩ :=
      hhit (-3) (-2) (by norm_num) (Ioo_subset_Icc_self.trans subset_union_left)
    obtain ⟨x₂, hx₂I, hx₂⟩ :=
      hhit 2 3 (by norm_num) (Ioo_subset_Icc_self.trans subset_union_right)
    have hsub_gap : Ioo (-1 : ℝ) 1 ⊆ I \ A := fun x hx ↦
      ⟨hI.out hx₁I hx₂I ⟨by linarith [hx₁.2, hx.1], by linarith [hx.2, hx₂.1]⟩,
        fun h ↦ h.elim (fun h1 ↦ by linarith [hx.1, h1.2]) (fun h2 ↦ by linarith [hx.2, h2.1])⟩
    exact absurd ((show 0 < volume (Ioo (-1 : ℝ) 1) by rw [Real.volume_Ioo]; norm_num).trans_le
      ((measure_mono hsub_gap).trans_eq (ae_eq_set.mp hAE).2)) (by simp)
  exact ⟨le_antisymm hle hge, by
    rw [closedSteinerSymmetral_nonConvexUnion_finOne]; exact hP_Icc (-1) 1 (by norm_num)⟩
end NonConvexWitness
end Set
namespace ConvexBody
/-- On every convex body `K : ConvexBody E`, `Set.closedSteinerSymmetral u (K : Set E)` agrees
with `Set.steinerSymmetral u (K : Set E)`. -/
theorem closedSteinerSymmetral_eq_steinerSymmetral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) (K : ConvexBody E) :
    Set.closedSteinerSymmetral u (K : Set E) = Set.steinerSymmetral u (K : Set E) :=
  Set.closedSteinerSymmetral_eq_steinerSymmetral_of_isCompact_of_convex u K.isCompact K.convex
end ConvexBody

/-! ### Hyperspace circumradius and `L¹` convergence (`thm:symm-hausdorff-circumradius-l1`) -/

namespace Set
section Circumradius
variable {E : Type*} [SeminormedAddCommGroup E]
/-- Circumradius `R(A) = sSup (norm '' A)` of a set `A ⊆ E` about the origin. -/
noncomputable def circumradius (A : Set E) : ℝ := sSup (norm '' A)

/-- Definitional unfolding of `Set.circumradius`. -/
theorem circumradius_def (A : Set E) : circumradius A = sSup (norm '' A) := rfl

@[simp, grind =]
theorem circumradius_empty : circumradius (∅ : Set E) = 0 := by simp [circumradius_def]

/-- The circumradius of any subset `A ⊆ E` is nonnegative. -/
theorem circumradius_nonneg (A : Set E) : 0 ≤ circumradius A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩; · simp
  by_cases hbdd : BddAbove (norm '' A)
  · exact (norm_nonneg x₀).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  · simp [circumradius_def, Real.sSup_of_not_bddAbove hbdd]

/-- Every element of a bounded set `A ⊆ E` has norm at most `A.circumradius`. -/
theorem norm_le_circumradius {A : Set E} (hA : Bornology.IsBounded A) {x : E} (hx : x ∈ A) :
    ‖x‖ ≤ circumradius A := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall (0 : E)
  exact le_csSup ⟨R, by rintro _ ⟨y, hy, rfl⟩; exact mem_closedBall_zero_iff.mp (hR hy)⟩
    ⟨x, hx, rfl⟩

/-- Every bounded set `A ⊆ E` is contained in `Metric.closedBall 0 (circumradius A)`. -/
theorem subset_closedBall_circumradius {A : Set E} (hA : Bornology.IsBounded A) :
    A ⊆ Metric.closedBall (0 : E) (circumradius A) :=
  fun _ hx ↦ mem_closedBall_zero_iff.mpr (norm_le_circumradius hA hx)

/-- Characterization `circumradius A ≤ R ↔ ∀ x ∈ A, ‖x‖ ≤ R` for nonempty bounded sets. -/
theorem circumradius_le_iff {A : Set E} (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A)
    {R : ℝ} : circumradius A ≤ R ↔ ∀ x ∈ A, ‖x‖ ≤ R :=
  ⟨fun hR _ hx ↦ (norm_le_circumradius hA_bdd hx).trans hR,
    fun hR ↦ csSup_le (hA_ne.image norm) fun _ ⟨x, hx, h⟩ ↦ h ▸ hR x hx⟩

/-- Monotonicity of `Set.circumradius` under inclusion into a bounded set. -/
theorem circumradius_mono {A B : Set E} (hAB : A ⊆ B) (hB : Bornology.IsBounded B) :
    circumradius A ≤ circumradius B := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne; · simpa using circumradius_nonneg B
  exact (circumradius_le_iff hA_ne (hB.subset hAB)).mpr fun _ hx ↦ norm_le_circumradius hB (hAB hx)

@[simp, grind =]
theorem circumradius_closedBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
    {r : ℝ} (hr : 0 ≤ r) : circumradius (Metric.closedBall (0 : F) r) = r := by
  refine le_antisymm ((circumradius_le_iff (Metric.nonempty_closedBall.mpr hr)
    isBounded_closedBall).mpr fun _ hx ↦ mem_closedBall_zero_iff.mp hx) ?_
  obtain ⟨e, he⟩ := exists_norm_eq F zero_le_one
  simpa [norm_smul, Real.norm_of_nonneg hr, he] using norm_le_circumradius isBounded_closedBall
    (x := r • e) (by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr, he, mul_one])
end Circumradius

section HausdorffAndCircumradius
/-- Circumradius is `1`-Lipschitz with respect to the Hausdorff distance on nonempty bounded
sets. -/
theorem abs_circumradius_sub_le_hausdorffDist {E : Type*} [NormedAddCommGroup E] {A B : Set E}
    (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A) (hB_ne : B.Nonempty)
    (hB_bdd : Bornology.IsBounded B) :
    |circumradius A - circumradius B| ≤ Metric.hausdorffDist A B := by
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne hB_ne hA_bdd hB_bdd
  have hstep : ∀ (X Y : Set E), X.Nonempty → Bornology.IsBounded X → Bornology.IsBounded Y →
      Metric.hausdorffEDist X Y ≠ ⊤ → circumradius X ≤ circumradius Y + Metric.hausdorffDist X Y :=
    fun X Y hX_ne hX_bdd hY_bdd hXY ↦
      le_of_forall_pos_le_add fun ε hε ↦ (circumradius_le_iff hX_ne hX_bdd).mpr fun x hx ↦ by
        obtain ⟨y, hy, hxy⟩ :=
          Metric.exists_dist_lt_of_hausdorffDist_lt hx (lt_add_of_pos_right _ hε) hXY
        have hnorm : ‖x‖ ≤ ‖y‖ + dist x y :=
          (add_sub_cancel y x ▸ norm_add_le y (x - y)).trans_eq (by rw [dist_eq_norm])
        linarith [norm_le_circumradius hY_bdd hy]
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr (hstep A B hA_ne hA_bdd hB_bdd hfin), ?_⟩
  rw [sub_le_iff_le_add', Metric.hausdorffDist_comm]
  exact hstep B A hB_ne hB_bdd hA_bdd (by rwa [Metric.hausdorffEDist_comm])

/-- **Hausdorff continuity of circumradius**: if `A i → B` in Hausdorff distance on nonempty
bounded sets, then `circumradius (A i) → circumradius B`. -/
theorem tendsto_circumradius_of_tendsto_hausdorffDist {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} {l : Filter ι} {A : ι → Set E} {B : Set E}
    (hA_ne : ∀ i, (A i).Nonempty) (hA_bdd : ∀ i, Bornology.IsBounded (A i))
    (hB_ne : B.Nonempty) (hB_bdd : Bornology.IsBounded B)
    (hlim : Tendsto (fun i ↦ Metric.hausdorffDist (A i) B) l (𝓝 0)) :
    Tendsto (fun i ↦ circumradius (A i)) l (𝓝 (circumradius B)) := by
  rw [Metric.tendsto_nhds] at hlim ⊢; intro ε hε; filter_upwards [hlim ε hε] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at hi
  exact (abs_circumradius_sub_le_hausdorffDist (hA_ne i) (hA_bdd i) hB_ne hB_bdd).trans_lt hi

/-- Decreasing compact sets converge in Hausdorff distance to their intersection. -/
theorem tendsto_hausdorffDist_iInter_of_antitone {X : Type*} [MetricSpace X] {A : ℕ → Set X}
    (hA_cpt : ∀ i, IsCompact (A i)) (hA_anti : Antitone A) :
    Tendsto (fun i ↦ Metric.hausdorffDist (A i) (⋂ j, A j)) atTop (𝓝 0) := by
  set L : Set X := ⋂ j, A j
  rw [Metric.tendsto_nhds]; intro ε hε; have hε2 : 0 < ε / 2 := half_pos hε
  let F : ℕ → Set X := fun i ↦ A i ∩ {x : X | ε / 2 ≤ Metric.infDist x L}
  have hF_not_all : ¬ ∀ i, (F i).Nonempty := fun hne ↦ by
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
      (fun i y hy ↦ ⟨hA_anti (Nat.le_succ i) hy.1, hy.2⟩) hne
      ((hA_cpt 0).inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt L)))
      (fun i ↦ (hA_cpt i).isClosed.inter
        (isClosed_le continuous_const (Metric.continuous_infDist_pt L)))
    simp only [F, mem_iInter, mem_inter_iff, mem_ofPred_eq] at hx
    have hinf0 : Metric.infDist x L = 0 :=
      Metric.infDist_zero_of_mem (mem_iInter.mpr fun i ↦ (hx i).1)
    linarith [(hx 0).2]
  push Not at hF_not_all; obtain ⟨N, hFN⟩ := hF_not_all
  rw [eventually_atTop]; refine ⟨N, fun i hi ↦ ?_⟩
  have hdist_le : Metric.hausdorffDist (A i) L ≤ ε / 2 := Metric.hausdorffDist_le_of_infDist hε2.le
    (fun x hx ↦ by
      by_contra! hgt; exact Set.eq_empty_iff_forall_notMem.mp hFN x ⟨hA_anti hi hx, hgt.le⟩)
    (fun x hx ↦ by rw [Metric.infDist_zero_of_mem (mem_iInter.mp hx i)]; exact hε2.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]; linarith

/-- **Nested intersection circumradius convergence**: for any decreasing sequence of nonempty
compact sets `A i`, `circumradius (A i) → circumradius (⋂ j, A j)`. -/
theorem tendsto_circumradius_iInter_of_antitone {E : Type*} [NormedAddCommGroup E] {A : ℕ → Set E}
    (hA_cpt : ∀ i, IsCompact (A i)) (hA_ne : ∀ i, (A i).Nonempty) (hA_anti : Antitone A) :
    Tendsto (fun i ↦ circumradius (A i)) atTop (𝓝 (circumradius (⋂ j, A j))) :=
  tendsto_circumradius_of_tendsto_hausdorffDist hA_ne (fun i ↦ (hA_cpt i).isBounded)
    (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
      (fun i ↦ hA_anti (Nat.le_succ i)) hA_ne (hA_cpt 0) (fun i ↦ (hA_cpt i).isClosed))
    ((hA_cpt 0).isBounded.subset (iInter_subset A 0))
    (tendsto_hausdorffDist_iInter_of_antitone hA_cpt hA_anti)

/-- Closed Steiner symmetrization does not increase the circumradius of any bounded set. -/
theorem circumradius_closedSteinerSymmetral_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) {A : Set E} (hA : Bornology.IsBounded A) :
    circumradius (closedSteinerSymmetral u A) ≤ circumradius A := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne; · simp
  have hsub : closedSteinerSymmetral u A ⊆ Metric.closedBall (0 : E) (circumradius A) :=
    (closedSteinerSymmetral_mono u (subset_closedBall_circumradius hA)).trans_eq
      (closedSteinerSymmetral_closedBall_zero u _)
  exact (circumradius_le_iff ((closedSteinerSymmetral_nonempty_iff u A).mpr hA_ne)
    (isBounded_closedBall.subset hsub)).mpr fun x hx ↦ mem_closedBall_zero_iff.mp (hsub hx)

/-- **Compact Blaschke selection** (general compact envelope): every sequence of nonempty compact
subsets of a compact set `C` in a metric space has a Hausdorff-convergent subsequence. -/
theorem exists_subseq_tendsto_hausdorffDist_of_isCompact_subset {X : Type*} [MetricSpace X]
    {C : Set X} (hC : IsCompact C) {A : ℕ → Set X} (hA_cpt : ∀ i, IsCompact (A i))
    (hA_ne : ∀ i, (A i).Nonempty) (hA_sub : ∀ i, A i ⊆ C) :
    ∃ B : Set X, IsCompact B ∧ B.Nonempty ∧ B ⊆ C ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ Metric.hausdorffDist (A (φ k)) B) atTop (𝓝 0) := by
  let K : ℕ → NonemptyCompacts X := fun i ↦ ⟨⟨A i, hA_cpt i⟩, hA_ne i⟩
  obtain ⟨L, hLC, φ, hφ, hlim⟩ :=
    (NonemptyCompacts.isCompact_subsets_of_isCompact hC).tendsto_subseq
      (fun i ↦ show K i ∈ {M : NonemptyCompacts X | (M : Set X) ⊆ C} from hA_sub i)
  refine ⟨(L : Set X), L.isCompact, L.nonempty, hLC, φ, hφ, ?_⟩
  rw [Metric.tendsto_nhds] at hlim ⊢; intro ε hε; filter_upwards [hlim ε hε] with k hk
  rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hk
  simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg, K] using hk

/-- **Compact Blaschke selection** (closed-ball envelope): in a proper normed group, every
uniformly bounded sequence of nonempty compact sets has a Hausdorff-convergent subsequence. -/
theorem exists_subseq_tendsto_hausdorffDist_of_isCompact_subset_closedBall {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] {R : ℝ} {A : ℕ → Set E}
    (hA_cpt : ∀ i, IsCompact (A i)) (hA_ne : ∀ i, (A i).Nonempty)
    (hA_sub : ∀ i, A i ⊆ Metric.closedBall (0 : E) R) :
    ∃ B : Set E, IsCompact B ∧ B.Nonempty ∧ B ⊆ Metric.closedBall (0 : E) R ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ Metric.hausdorffDist (A (φ k)) B) atTop (𝓝 0) :=
  exists_subseq_tendsto_hausdorffDist_of_isCompact_subset (isCompact_closedBall 0 R)
    hA_cpt hA_ne hA_sub
end HausdorffAndCircumradius

section EqualVolumeL1Convergence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Equal-volume Hausdorff-to-`L¹` convergence**: if `A i → B` in Hausdorff distance with `B`
nonempty compact and `volume B ≤ liminf i, volume (A i)`, then `volume (A i ∆ B) → 0`. -/
theorem tendsto_volume_symmDiff_of_tendsto_hausdorffDist {ι : Type*} {l : Filter ι}
    {A : ι → Set E} {B : Set E} (hB_cpt : IsCompact B) (hB_ne : B.Nonempty)
    (hA_ne : ∀ i, (A i).Nonempty) (hA_bdd : ∀ i, Bornology.IsBounded (A i))
    (hA_meas : ∀ i, NullMeasurableSet (A i) volume)
    (hH : Tendsto (fun i ↦ Metric.hausdorffDist (A i) B) l (𝓝 0))
    (hvol : volume B ≤ liminf (fun i ↦ volume (A i)) l) :
    Tendsto (fun i ↦ volume (A i ∆ B)) l (𝓝 0) := by
  let U : ℕ → Set E := fun k ↦ Metric.cthickening (1 / ((k : ℝ) + 1)) B \ B
  have hU_tendsto : Tendsto (fun k ↦ volume (U k)) atTop (𝓝 0) := by
    have hU_inter : ⋂ k : ℕ, U k = ∅ := by
      ext x
      simp only [U, mem_iInter, mem_sdiff, mem_cthickening_iff, mem_empty_iff_false, iff_false]
      intro hx
      have hinf0 : Metric.infDist x B ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; rw [zero_add]
        exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hx k).1).trans hk.le
      exact (hx 0).2 ((hB_cpt.isClosed.mem_iff_infDist_zero hB_ne).mpr
        (le_antisymm hinf0 Metric.infDist_nonneg))
    have h := tendsto_measure_iInter_atTop (s := U)
      (fun k ↦ (Metric.isClosed_cthickening.measurableSet.diff
        hB_cpt.isClosed.measurableSet).nullMeasurableSet)
      (fun m n hmn x hx ↦ ⟨Metric.cthickening_mono (by gcongr) B hx.1, hx.2⟩)
      ⟨0, measure_ne_top_of_subset sdiff_subset
        (hB_cpt.cthickening.measure_lt_top (μ := volume)).ne⟩
    rwa [hU_inter, measure_empty] at h
  have hsub_thick : ∀ i (r : ℝ), 0 ≤ r → Metric.hausdorffDist (A i) B ≤ r →
      A i ⊆ Metric.cthickening r B := fun i r _ hr x hxA ↦ by
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hA_ne i) hB_ne
      (hA_bdd i) hB_cpt.isBounded
    refine Metric.mem_cthickening_iff.mpr ((Metric.infEDist_le_hausdorffEDist_of_mem hxA).trans ?_)
    rw [← ENNReal.ofReal_toReal hfin]; exact ENNReal.ofReal_le_ofReal hr
  have h_out : Tendsto (fun i ↦ volume (A i \ B)) l (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]; intro ε hε
    obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.mp hU_tendsto) ε hε).exists
    filter_upwards [Metric.tendsto_nhds.mp hH (1 / ((k : ℝ) + 1)) (by positivity)] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at hi
    have hsub : A i \ B ⊆ U k := fun x hx ↦ ⟨hsub_thick i _ (by positivity) hi.le hx.1, hx.2⟩
    exact (measure_mono hsub).trans hk
  have h_ev_fin : ∀ᶠ i in l, volume (A i) < ∞ := by
    filter_upwards [Metric.tendsto_nhds.mp hH 1 zero_lt_one] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at hi
    exact (measure_mono (hsub_thick i 1 zero_le_one hi.le)).trans_lt
      hB_cpt.cthickening.measure_lt_top
  have h_in : Tendsto (fun i ↦ volume (B \ A i)) l (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]; intro ε hε
    rcases eq_zero_or_pos (volume B) with hB0 | hB_pos
    · exact Eventually.of_forall fun i ↦
        (measure_mono sdiff_subset).trans (by rw [hB0]; exact bot_le)
    · obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_between (lt_min (ENNReal.half_pos hε.ne') hB_pos)
      have hev_vol := eventually_lt_of_lt_liminf
        ((ENNReal.sub_lt_self hB_cpt.measure_lt_top.ne hB_pos.ne' hδ_pos.ne').trans_le hvol)
      filter_upwards [h_ev_fin, hev_vol, (ENNReal.tendsto_nhds_zero.mp h_out) δ hδ_pos] with
        i hi_fin hi_vol hi_out
      have hB_split : volume (B \ A i) + volume (B ∩ A i) = volume B := by
        rw [add_comm]; exact measure_inter_add_sdiff₀ B (hA_meas i)
      have hA_split : volume (A i \ B) + volume (B ∩ A i) = volume (A i) := by
        rw [inter_comm]; exact measure_sdiff_add_inter (A i) hB_cpt.isClosed.measurableSet
      have hle2δ : volume (B \ A i) ≤ δ + δ := by
        rw [← ENNReal.add_le_add_iff_right hi_fin.ne]
        calc volume (B \ A i) + volume (A i)
            = (volume (B \ A i) + volume (B ∩ A i)) + volume (A i \ B) := by
                rw [← hA_split]; abel
          _ = volume B + volume (A i \ B) := by rw [hB_split]
          _ ≤ (volume (A i) + δ) + δ := add_le_add (tsub_le_iff_right.mp hi_vol.le) hi_out
          _ = (δ + δ) + volume (A i) := by abel
      have h1 := (lt_of_lt_of_le hδ_lt (min_le_left _ _)).le
      exact hle2δ.trans (by simpa [ENNReal.add_halves] using add_le_add h1 h1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h_out.add h_in) (fun _ ↦ bot_le) fun i ↦ by
      rw [symmDiff_def]; exact measure_union_le _ _

/-- Equal-volume specialization of `tendsto_volume_symmDiff_of_tendsto_hausdorffDist`. -/
theorem tendsto_volume_symmDiff_of_tendsto_hausdorffDist_of_volume_eq {ι : Type*} {l : Filter ι}
    {A : ι → Set E} {B : Set E} (hB_cpt : IsCompact B) (hB_ne : B.Nonempty)
    (hA_ne : ∀ i, (A i).Nonempty) (hA_bdd : ∀ i, Bornology.IsBounded (A i))
    (hA_meas : ∀ i, NullMeasurableSet (A i) volume)
    (hH : Tendsto (fun i ↦ Metric.hausdorffDist (A i) B) l (𝓝 0))
    (hvol : ∀ i, volume (A i) = volume B) :
    Tendsto (fun i ↦ volume (A i ∆ B)) l (𝓝 0) := by
  by_cases hl : l.NeBot
  · exact tendsto_volume_symmDiff_of_tendsto_hausdorffDist hB_cpt hB_ne hA_ne hA_bdd hA_meas hH
      (by simp [hvol])
  · rw [not_neBot.mp hl]; exact tendsto_bot
end EqualVolumeL1Convergence

section GridWitness
/-- The finite uniform grid `{k / (i + 1) | 0 ≤ k ≤ i + 1}` inside `[0, 1] ⊆ ℝ`. -/
noncomputable def unitIntervalGrid (i : ℕ) : Set ℝ :=
  (fun k : ℕ ↦ (k : ℝ) / ((i : ℝ) + 1)) '' Iic (i + 1)

/-- Definitional unfolding of `Set.unitIntervalGrid`. -/
theorem unitIntervalGrid_def (i : ℕ) :
    unitIntervalGrid i = (fun k : ℕ ↦ (k : ℝ) / ((i : ℝ) + 1)) '' Iic (i + 1) := rfl

/-- Each grid `unitIntervalGrid i` is compact. -/
theorem isCompact_unitIntervalGrid (i : ℕ) : IsCompact (unitIntervalGrid i) :=
  ((Set.finite_Iic (i + 1)).image _).isCompact

/-- Each grid `unitIntervalGrid i` is nonempty. -/
theorem nonempty_unitIntervalGrid (i : ℕ) : (unitIntervalGrid i).Nonempty :=
  ⟨0, 0, Nat.zero_le _, by simp⟩

/-- Each grid `unitIntervalGrid i` is contained in `[0, 1]`. -/
theorem unitIntervalGrid_subset_Icc (i : ℕ) : unitIntervalGrid i ⊆ Icc (0 : ℝ) 1 := by
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)⟩

/-- Hausdorff distance from `unitIntervalGrid i` to `[0, 1]` equals `(2 * (i + 1))⁻¹`. -/
theorem hausdorffDist_unitIntervalGrid_Icc (i : ℕ) :
    Metric.hausdorffDist (unitIntervalGrid i) (Icc (0 : ℝ) 1) = (2 * ((i : ℝ) + 1))⁻¹ := by
  have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hle : Metric.hausdorffDist (unitIntervalGrid i) (Icc (0 : ℝ) 1) ≤ (2 * ((i : ℝ) + 1))⁻¹ := by
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity)
      (fun x hx ↦ ⟨x, unitIntervalGrid_subset_Icc i hx, by simp [hi_pos.le]⟩) fun t ht ↦ ?_
    let m := Nat.floor (t * ((i : ℝ) + 1) + 1 / 2); let k := min (i + 1) m
    refine ⟨(k : ℝ) / ((i : ℝ) + 1), ⟨k, mem_Iic.mpr (min_le_left _ _), rfl⟩, ?_⟩
    have hfl_le := Nat.floor_le (by nlinarith [ht.1] : 0 ≤ t * ((i : ℝ) + 1) + 1 / 2)
    have hfl_gt := Nat.lt_floor_add_one (t * ((i : ℝ) + 1) + 1 / 2)
    have hk_diff : |t * ((i : ℝ) + 1) - k| ≤ 1 / 2 := by
      dsimp only [k]; rcases le_total (i + 1) m with hmin | hmin
      · have h1 : ((i + 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr hmin
        have h2 : t * ((i : ℝ) + 1) ≤ (i : ℝ) + 1 := by nlinarith [ht.2]
        push_cast at h1; rw [min_eq_left hmin, Nat.cast_add, Nat.cast_one, abs_le]
        exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hmin, abs_le]; exact ⟨by linarith, by linarith⟩
    rw [Real.dist_eq, show t - (k : ℝ) / ((i : ℝ) + 1) = (t * ((i : ℝ) + 1) - k) / ((i : ℝ) + 1) by
      field_simp [hi_pos.ne'], abs_div, abs_of_pos hi_pos, div_le_iff₀ hi_pos]
    exact hk_diff.trans_eq (by field_simp [hi_pos.ne'])
  have hge : (2 * ((i : ℝ) + 1))⁻¹ ≤ Metric.hausdorffDist (unitIntervalGrid i) (Icc (0 : ℝ) 1) := by
    let x₀ : ℝ := (2 * ((i : ℝ) + 1))⁻¹
    have hx₀ : x₀ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
      dsimp only [x₀]; rw [inv_le_one₀ (by positivity)]; linarith⟩
    rw [Metric.hausdorffDist_comm]
    refine le_trans ((Metric.le_infDist (nonempty_unitIntervalGrid i)).mpr ?_)
      (Metric.infDist_le_hausdorffDist_of_mem hx₀
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (nonempty_Icc.mpr zero_le_one) (nonempty_unitIntervalGrid i) (isBounded_Icc 0 1)
        (isCompact_unitIntervalGrid i).isBounded))
    rintro _ ⟨k, -, rfl⟩; rw [Real.dist_eq]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [x₀, abs_of_pos hi_pos]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hsub : x₀ ≤ (k : ℝ) / ((i : ℝ) + 1) - x₀ := by
        dsimp only [x₀]; rw [show (k : ℝ) / ((i : ℝ) + 1) - (2 * ((i : ℝ) + 1))⁻¹ =
          (2 * k - 1) / (2 * ((i : ℝ) + 1)) by field_simp [hi_pos.ne'],
          inv_eq_one_div, div_le_div_iff_of_pos_right (by positivity)]; linarith
      exact hsub.trans (le_abs_self _) |>.trans_eq (abs_sub_comm _ _)
  exact le_antisymm hle hge

/-- `unitIntervalGrid i` converges to `[0, 1]` in Hausdorff distance. -/
theorem tendsto_hausdorffDist_unitIntervalGrid_Icc :
    Tendsto (fun i : ℕ ↦ Metric.hausdorffDist (unitIntervalGrid i) (Icc (0 : ℝ) 1))
      atTop (𝓝 0) := by
  simp_rw [hausdorffDist_unitIntervalGrid_Icc]; exact tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two)

/-- Sharpness witness for Hausdorff-to-`L¹` convergence:
`volume (unitIntervalGrid i ∆ [0, 1]) = 1` for every `i`, even though
`hausdorffDist (unitIntervalGrid i) [0, 1] → 0`. -/
theorem volume_unitIntervalGrid_symmDiff_Icc (i : ℕ) :
    volume (unitIntervalGrid i ∆ Icc (0 : ℝ) 1) = 1 := by
  have hvol_G : volume (unitIntervalGrid i) = 0 :=
    ((Set.finite_Iic (i + 1)).image _).measure_zero volume
  rw [show unitIntervalGrid i ∆ Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 \ unitIntervalGrid i by
      rw [symmDiff_def, sdiff_eq_empty.mpr (unitIntervalGrid_subset_Icc i), empty_union],
    measure_sdiff (unitIntervalGrid_subset_Icc i)
      (isCompact_unitIntervalGrid i).isClosed.measurableSet.nullMeasurableSet
      (by rw [hvol_G]; exact ENNReal.zero_ne_top), hvol_G, tsub_zero, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]
end GridWitness
end Set

/-! ### Lutwak–Yang–Zhang polar Steiner inclusion (`thm:symm-polar-steiner-inclusion`) -/

namespace ConvexBody
section PolarSteinerInclusion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma coe_mem_polarBody_iff {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (y : E) :
    y ∈ (K.polarBody hK : Set E) ↔ K.innerSupportFun y ≤ 1 := by
  rw [SetLike.mem_coe, mem_polarBody, K.innerSupportFun_le_iff]

private lemma mem_interior_polarBody_of_innerSupportFun_lt_one {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) {y : E} (hy : K.innerSupportFun y < 1) :
    y ∈ interior (K.polarBody hK : Set E) := by
  have hopen : IsOpen {z : E | K.innerSupportFun z < 1} :=
    isOpen_lt K.continuous_innerSupportFun continuous_const
  exact interior_mono (fun z hz ↦ (coe_mem_polarBody_iff hK z).mpr (le_of_lt hz))
    (by rw [hopen.interior_eq]; exact hy)

private lemma innerSupportFun_lt_one_of_mem_interior_polarBody {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) {y : E}
    (hy : y ∈ interior (K.polarBody hK : Set E)) : K.innerSupportFun y < 1 := by
  have htend : Tendsto (fun t : ℝ ↦ t • y) (𝓝 1) (𝓝 y) := by
    simpa using (tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 1) (𝓝 1)).smul
      (tendsto_const_nhds (x := y))
  obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp (htend (isOpen_interior.mem_nhds hy))
  have hle := (coe_mem_polarBody_iff hK ((1 + δ / 2) • y)).mp <| interior_subset <|
    hmem (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)
  rw [K.innerSupportFun_smul_of_nonneg y (by linarith)] at hle
  nlinarith [half_pos hδ, show 0 ≤ K.innerSupportFun y by
    simpa using K.inner_le_innerSupportFun y (interior_subset hK)]

private lemma steinerLineSection_polarBody_eq_Icc {u : E} (hu : ‖u‖ = 1) {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) {x' : E}
    (hne : (Set.steinerLineSection u (K.polarBody hK : Set E) x').Nonempty) :
    let I := Set.steinerLineSection u (K.polarBody hK : Set E) x'
    I = Icc (sInf I) (sSup I) ∧
      K.innerSupportFun (EuclideanGeometry.orthComplProj u x' + sInf I • u) = 1 ∧
      K.innerSupportFun (EuclideanGeometry.orthComplProj u x' + sSup I • u) = 1 := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hunit : ‖u‖⁻¹ • u = u := by simp [hu]
  set I := Set.steinerLineSection u (K.polarBody hK : Set E) x'
  have hI_cpt := isCompact_steinerLineSection_aux hu0 (K.polarBody hK).isCompact x'
  have h_not_lt : ∀ ξ : ℝ, K.innerSupportFun (EuclideanGeometry.orthComplProj u x' + ξ • u) < 1 →
      ∃ δ > 0, ξ - δ / 2 ∈ I ∧ ξ + δ / 2 ∈ I := fun ξ hlt ↦ by
    obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp ((K.continuous_innerSupportFun.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousAt.tendsto
      (Iio_mem_nhds hlt))
    refine ⟨δ, hδ, ?_, ?_⟩ <;> rw [Set.mem_steinerLineSection_iff, hunit, coe_mem_polarBody_iff hK]
    · exact (hmem (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg,
        abs_of_pos (half_pos hδ)]; linarith)).le
    · exact (hmem (by rw [Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (half_pos hδ)]; linarith)).le
  refine ⟨steinerLineSection_eq_Icc_of_isCompact_of_convex hu0
      (K.polarBody hK).isCompact (K.polarBody hK).convex hne, ?_, ?_⟩
  · refine le_antisymm ((coe_mem_polarBody_iff hK _).mp (by
      simpa [I, Set.mem_steinerLineSection_iff, hunit] using
        hI_cpt.isClosed.csInf_mem hne hI_cpt.bddBelow)) ?_
    by_contra! hlt; obtain ⟨δ, hδ, hlo, _⟩ := h_not_lt (sInf I) hlt
    linarith [csInf_le hI_cpt.bddBelow hlo, half_pos hδ]
  · refine le_antisymm ((coe_mem_polarBody_iff hK _).mp (by
      simpa [I, Set.mem_steinerLineSection_iff, hunit] using
        hI_cpt.isClosed.csSup_mem hne hI_cpt.bddAbove)) ?_
    by_contra! hlt; obtain ⟨δ, hδ, _, hhi⟩ := h_not_lt (sSup I) hlt
    linarith [le_csSup hI_cpt.bddAbove hhi, half_pos hδ]

private lemma orthComplProj_add_smul_mem_polarBody {u : E} (hu : ‖u‖ = 1) {K L : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E))
    (himp : ∀ x' ∈ (ℝ ∙ u)ᗮ, ∀ t s : ℝ, t ≠ -s →
      K.innerSupportFun (x' + t • u) = 1 → K.innerSupportFun (x' - s • u) = 1 →
      L.innerSupportFun (x' + ((t + s) / 2) • u) ≤ 1)
    {x' : E} (hx' : x' ∈ (ℝ ∙ u)ᗮ) (τ : ℝ)
    (hne : (Set.steinerLineSection u (K.polarBody hK : Set E) x').Nonempty)
    (hlt : sInf (Set.steinerLineSection u (K.polarBody hK : Set E) x') <
      sSup (Set.steinerLineSection u (K.polarBody hK : Set E) x'))
    (hτ : |τ| ≤ (sSup (Set.steinerLineSection u (K.polarBody hK : Set E) x') -
      sInf (Set.steinerLineSection u (K.polarBody hK : Set E) x')) / 2) :
    x' + τ • u ∈ (L.polarBody hL : Set E) := by
  have hpx' := (EuclideanGeometry.orthComplProj_eq_self_iff u x').mpr
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx')
  obtain ⟨_, ha_eq, hb_eq⟩ := steinerLineSection_polarBody_eq_Icc hu hK hne
  rw [hpx'] at ha_eq hb_eq
  set a := sInf (Set.steinerLineSection u (K.polarBody hK : Set E) x')
  set b := sSup (Set.steinerLineSection u (K.polarBody hK : Set E) x')
  have hpos : x' + ((b - a) / 2) • u ∈ (L.polarBody hL : Set E) :=
    (coe_mem_polarBody_iff hL _).mpr <| by
      simpa [sub_neg_eq_add, sub_eq_add_neg] using
        himp x' hx' b (-a) (by linarith) hb_eq (by simpa using ha_eq)
  have hneg : x' + (-((b - a) / 2)) • u ∈ (L.polarBody hL : Set E) :=
    (coe_mem_polarBody_iff hL _).mpr <| by
      simpa [sub_neg_eq_add, show (a + -b) / 2 = -((b - a) / 2) by ring] using
        himp x' hx' a (-b) (by linarith) ha_eq (by simpa using hb_eq)
  have hba : 0 < b - a := sub_pos.mpr hlt; have hτ_le := abs_le.mp hτ
  let α : ℝ := 1 / 2 + τ / (b - a); let β : ℝ := 1 / 2 - τ / (b - a)
  have hα : 0 ≤ α := by
    dsimp only [α]; rw [← neg_le_iff_add_nonneg',
      show -(1 / 2 : ℝ) = -((b - a) / 2) / (b - a) by field_simp [hba.ne']]
    exact div_le_div_of_nonneg_right hτ_le.1 hba.le
  have hβ : 0 ≤ β := by dsimp only [β]; rw [sub_nonneg, div_le_iff₀ hba]; linarith [hτ_le.2]
  rw [show x' + τ • u = α • (x' + ((b - a) / 2) • u) + β • (x' + (-((b - a) / 2)) • u) by
    have hcoef : α * ((b - a) / 2) + β * (-((b - a) / 2)) = τ := by
      dsimp only [α, β]; field_simp [hba.ne']; ring
    symm; rw [smul_add, smul_add, add_add_add_comm, ← add_smul, smul_smul, smul_smul, ← add_smul,
      show α + β = 1 by dsimp only [α, β]; ring, one_smul, hcoef]]
  exact (L.polarBody hL).convex hpos hneg hα hβ (by dsimp only [α, β]; ring)

/-- **Lutwak–Yang–Zhang polar inclusion characterization**: for unit `u` and
origin-interior convex bodies `K, L`, `(K.polarBody hK).steinerSymmetral u ≤ L.polarBody hL` iff
for all `x' ∈ (ℝ ∙ u)ᗮ` and `t ≠ -s`, `h_K(x' + t • u) = 1 = h_K(x' - s • u)` implies
`h_L(x' + ((t + s) / 2) • u) ≤ 1`. -/
theorem steinerSymmetral_polarBody_le_polarBody_iff {u : E} (hu : ‖u‖ = 1)
    {K L : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hL : (0 : E) ∈ interior (L : Set E)) :
    (K.polarBody hK).steinerSymmetral u ≤ L.polarBody hL ↔
      ∀ x' ∈ (ℝ ∙ u)ᗮ, ∀ t s : ℝ, t ≠ -s → K.innerSupportFun (x' + t • u) = 1 →
        K.innerSupportFun (x' - s • u) = 1 → L.innerSupportFun (x' + ((t + s) / 2) • u) ≤ 1 := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hunit : ‖u‖⁻¹ • u = u := by simp [hu]
  constructor
  · intro hle x' hx' t s _ ht hs
    have hpx' := (EuclideanGeometry.orthComplProj_eq_self_iff u x').mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx')
    have hrx' := EuclideanGeometry.orthReflection_eq_self_of_inner_eq_zero
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx')
    have hmid_eq : (1 / 2 : ℝ) • ((x' + t • u) + EuclideanGeometry.orthReflection u (x' - s • u)) =
        x' + ((t + s) / 2) • u := by
      rw [map_sub, hrx', map_smul, EuclideanGeometry.orthReflection_self, smul_neg, sub_neg_eq_add]
      module
    refine (coe_mem_polarBody_iff hL _).mp (hle (hmid_eq ▸ ?_))
    rw [← SetLike.mem_coe, coe_steinerSymmetral, Set.mem_steinerSymmetral_iff_midpoint hu0
      (K.polarBody hK).isCompact (K.polarBody hK).convex]
    exact ⟨x' + t • u, (coe_mem_polarBody_iff hK _).mpr ht.le,
      x' - s • u, (coe_mem_polarBody_iff hK _).mpr hs.le, by simp [hpx'], rfl⟩
  · intro himp z hz
    rw [← SetLike.mem_coe, coe_steinerSymmetral, Set.mem_steinerSymmetral_iff_of_ne_zero hu0] at hz
    obtain ⟨hne, hle⟩ := hz; set x' := EuclideanGeometry.orthComplProj u z; set τ := ⟪u, z⟫_ℝ
    have hx' : x' ∈ (ℝ ∙ u)ᗮ := EuclideanGeometry.orthComplProj_mem_orthogonal u z
    have hpx' := (EuclideanGeometry.orthComplProj_eq_self_iff u x').mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx')
    have hz_eq : z = x' + τ • u := by
      simpa [x', τ, hunit] using (orthComplProj_add_inner_unitDir hu0 z).symm
    have hsect_x' : Set.steinerLineSection u (K.polarBody hK : Set E) x' =
        Set.steinerLineSection u (K.polarBody hK : Set E) z := by
      ext ξ; simp [Set.mem_steinerLineSection_iff, x']
    rw [← hsect_x'] at hne hle; rw [hunit] at hle
    set a := sInf (Set.steinerLineSection u (K.polarBody hK : Set E) x')
    set b := sSup (Set.steinerLineSection u (K.polarBody hK : Set E) x')
    have hI_cpt := isCompact_steinerLineSection_aux hu0 (K.polarBody hK).isCompact x'
    have hab : a ≤ b := let ⟨_, ht⟩ := hne; (csInf_le hI_cpt.bddBelow ht).trans
      (le_csSup hI_cpt.bddAbove ht)
    rcases hab.eq_or_lt with heq | hlt
    · have hτ0 : τ = 0 := abs_nonpos_iff.mp (by rw [heq, sub_self, zero_div] at hle; exact hle)
      rw [hz_eq, hτ0, zero_smul, add_zero]
      have hx'a : x' + a • u ∈ (K.polarBody hK : Set E) := by
        have hmem := hI_cpt.isClosed.csInf_mem hne hI_cpt.bddBelow
        rw [Set.mem_steinerLineSection_iff, hunit, hpx'] at hmem; exact hmem
      have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
      refine (L.polarBody hL).isClosed.mem_of_tendsto
        (by simpa using hlim.smul (tendsto_const_nhds (x := x'))) (Eventually.of_forall fun n ↦ ?_)
      set c : ℝ := 1 - ((n : ℝ) + 2)⁻¹
      have hc0 : 0 ≤ c := sub_nonneg.mpr ((inv_le_one₀ (by linarith)).mpr (by linarith))
      have hc1 : c < 1 := sub_lt_self 1 (by positivity)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (c • (x' + a • u))
        (mem_interior_polarBody_of_innerSupportFun_lt_one hK <| by
          rw [K.innerSupportFun_smul_of_nonneg _ hc0]
          exact lt_of_le_of_lt (mul_le_of_le_one_right hc0
            ((coe_mem_polarBody_iff hK _).mp hx'a)) hc1)
      have hcx' : c • x' ∈ (ℝ ∙ u)ᗮ := Submodule.smul_mem _ c hx'
      have hpcx' := (EuclideanGeometry.orthComplProj_eq_self_iff u (c • x')).mpr
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hcx')
      have hmem_I : ∀ s ∈ Icc (c * a - δ / 2) (c * a + δ / 2),
          s ∈ Set.steinerLineSection u (K.polarBody hK : Set E) (c • x') := fun s hs ↦ by
        rw [Set.mem_steinerLineSection_iff, hunit, hpcx']; refine interior_subset <| hball ?_
        rw [Metric.mem_ball, dist_eq_norm, smul_add, smul_smul,
          show (c • x' + s • u) - (c • x' + (c * a) • u) = (s - c * a) • u by module,
          norm_smul, Real.norm_eq_abs, hu, mul_one, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hc_cpt := isCompact_steinerLineSection_aux hu0 (K.polarBody hK).isCompact (c • x')
      have hlo := csInf_le hc_cpt.bddBelow (hmem_I (c * a - δ / 2) ⟨by linarith, by linarith⟩)
      have hhi := le_csSup hc_cpt.bddAbove (hmem_I (c * a + δ / 2) ⟨by linarith, by linarith⟩)
      simpa using orthComplProj_add_smul_mem_polarBody hu hK hL himp hcx' 0
        ⟨c * a, hmem_I (c * a) ⟨by linarith, by linarith⟩⟩ (by linarith)
        (by rw [abs_zero]; exact div_nonneg (sub_nonneg.mpr (by linarith)) zero_le_two)
    · rw [hz_eq]; exact orthComplProj_add_smul_mem_polarBody hu hK hL himp hx' τ hne hlt hle

/-- **Lutwak–Yang–Zhang polar boundary equality**: if
`(K.polarBody hK).steinerSymmetral u = L.polarBody hL`, then for every `x' ∈ (ℝ ∙ u)ᗮ` and
`t ≠ -s`, `h_K(x' + t • u) = 1 = h_K(x' - s • u)` implies `h_L(x' + ((t + s) / 2) • u) = 1`. -/
theorem innerSupportFun_eq_one_of_steinerSymmetral_polarBody_eq_polarBody {u : E} (hu : ‖u‖ = 1)
    {K L : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hL : (0 : E) ∈ interior (L : Set E))
    (heq : (K.polarBody hK).steinerSymmetral u = L.polarBody hL)
    {x' : E} (hx' : x' ∈ (ℝ ∙ u)ᗮ) {t s : ℝ} (hts : t ≠ -s)
    (ht : K.innerSupportFun (x' + t • u) = 1) (hs : K.innerSupportFun (x' - s • u) = 1) :
    L.innerSupportFun (x' + ((t + s) / 2) • u) = 1 := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hunit : ‖u‖⁻¹ • u = u := by simp [hu]
  have hpx' := (EuclideanGeometry.orthComplProj_eq_self_iff u x').mpr
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx')
  refine le_antisymm
    ((steinerSymmetral_polarBody_le_polarBody_iff hu hK hL).mp heq.le x' hx' t s hts ht hs) ?_
  by_contra! hlt1; set z₀ : E := x' + ((t + s) / 2) • u
  obtain ⟨δ, hδ, hball_z₀⟩ := Metric.isOpen_iff.mp isOpen_interior z₀
    (heq ▸ mem_interior_polarBody_of_innerSupportFun_lt_one hL hlt1)
  let I := Set.steinerLineSection u (K.polarBody hK : Set E) x'
  have ht_I : t ∈ I := by
    rw [Set.mem_steinerLineSection_iff, hunit, hpx', coe_mem_polarBody_iff hK]; exact ht.le
  have hnegs_I : -s ∈ I := by
    rw [Set.mem_steinerLineSection_iff, hunit, hpx', coe_mem_polarBody_iff hK, neg_smul,
      ← sub_eq_add_neg]; exact hs.le
  obtain ⟨hI_eq, _, _⟩ := steinerLineSection_polarBody_eq_Icc hu hK ⟨t, ht_I⟩
  set a := sInf I; set b := sSup I
  have ht_Icc : t ∈ Icc a b := hI_eq ▸ ht_I; have hnegs_Icc : -s ∈ Icc a b := hI_eq ▸ hnegs_I
  have hmem_pm : ∀ σ : ℝ, |σ| ≤ δ / 2 → |(t + s) / 2 + σ| ≤ (b - a) / 2 := fun σ hσ ↦ by
    have hmem : z₀ + σ • u ∈ (K.polarBody hK).steinerSymmetral u := interior_subset <| hball_z₀
      (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu,
        mul_one]; linarith)
    rw [← SetLike.mem_coe, coe_steinerSymmetral, Set.mem_steinerSymmetral_iff_of_ne_zero hu0]
      at hmem
    have h2 := hmem.2
    rw [hunit, show Set.steinerLineSection u (K.polarBody hK : Set E) (z₀ + σ • u) = I by
        ext ξ; simp [Set.mem_steinerLineSection_iff, I, z₀, hpx'],
      show ⟪u, z₀ + σ • u⟫_ℝ = (t + s) / 2 + σ by
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hu, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx',
          one_pow, mul_one, mul_one, zero_add]] at h2; exact h2
  have hdiff_lt : |t - (-s)| < b - a := by
    have h1 := abs_le.mp (hmem_pm (δ / 2) (by rw [abs_of_pos (half_pos hδ)]))
    have h2 := abs_le.mp (hmem_pm (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδ)]))
    have hrad : |(t + s) / 2| < (b - a) / 2 :=
      abs_lt.mpr ⟨by linarith [half_pos hδ], by linarith [half_pos hδ]⟩
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hrad; rw [sub_neg_eq_add]; linarith
  have hex_oo : ∃ ξ₀ ∈ Ioo a b, K.innerSupportFun (x' + ξ₀ • u) = 1 := by
    by_cases ht_oo : t ∈ Ioo a b; case pos => exact ⟨t, ht_oo, ht⟩
    by_cases hs_oo : -s ∈ Ioo a b
    · exact ⟨-s, hs_oo, by simpa [neg_smul, ← sub_eq_add_neg] using hs⟩
    · exfalso; simp only [mem_Ioo, not_and_or, not_lt] at ht_oo hs_oo
      rcases ht_oo with h | h <;> rcases hs_oo with h' | h'
      · exact hts ((le_antisymm h ht_Icc.1).trans (le_antisymm h' hnegs_Icc.1).symm)
      · rw [le_antisymm h ht_Icc.1, le_antisymm hnegs_Icc.2 h', abs_sub_comm, abs_of_nonneg
          (sub_nonneg.mpr (ht_Icc.1.trans ht_Icc.2))] at hdiff_lt; exact lt_irrefl _ hdiff_lt
      · rw [le_antisymm ht_Icc.2 h, le_antisymm h' hnegs_Icc.1, abs_of_nonneg
          (sub_nonneg.mpr (ht_Icc.1.trans ht_Icc.2))] at hdiff_lt; exact lt_irrefl _ hdiff_lt
      · exact hts ((le_antisymm ht_Icc.2 h).trans (le_antisymm hnegs_Icc.2 h').symm)
  obtain ⟨ξ₀, hξ₀_oo, _⟩ := hex_oo; set M := (K.polarBody hK).circumradius
  have ht1 : Tendsto (fun α : ℝ ↦ (1 - α) * a + α * M) (𝓝 0) (𝓝 a) := by
    simpa using (show Continuous fun α : ℝ ↦ (1 - α) * a + α * M by fun_prop).tendsto 0
  have ht2 : Tendsto (fun α : ℝ ↦ (1 - α) * b - α * M) (𝓝 0) (𝓝 b) := by
    simpa using (show Continuous fun α : ℝ ↦ (1 - α) * b - α * M by fun_prop).tendsto 0
  have hev : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ),
      α < 1 ∧ (1 - α) * a + α * M < ξ₀ ∧ ξ₀ < (1 - α) * b - α * M := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      nhdsWithin_le_nhds (ht1 (Iio_mem_nhds hξ₀_oo.1)),
      nhdsWithin_le_nhds (ht2 (Ioi_mem_nhds hξ₀_oo.2))] with α h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨α, ⟨hα_lt_one, hα_a, hα_b⟩, hα_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt_one
  let r₁ := min (α * (δ / 2)) (min (ξ₀ - ((1 - α) * a + α * M)) (((1 - α) * b - α * M) - ξ₀))
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (lt_min (sub_pos.mpr hα_a) (sub_pos.mpr hα_b))
  have hball_K : Metric.ball (x' + ξ₀ • u) r₁ ⊆ (K.polarBody hK : Set E) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    let w' : E := EuclideanGeometry.orthComplProj u w - x'; let ζ : ℝ := ⟪u, w⟫_ℝ
    have hw'_orth : w' ∈ (ℝ ∙ u)ᗮ := Submodule.sub_mem _
      (EuclideanGeometry.orthComplProj_mem_orthogonal u w) hx'
    have hw'_norm : ‖w'‖ ≤ α * (δ / 2) := by
      rw [show w' = EuclideanGeometry.orthComplProj u (w - (x' + ξ₀ • u)) by
        simp [w', map_sub, map_add, hpx']]
      exact (EuclideanGeometry.norm_orthComplProj_apply_le u _).trans
        (hw.le.trans (min_le_left _ _))
    have hζ_diff : |ζ - ξ₀| < min (ξ₀ - ((1 - α) * a + α * M)) (((1 - α) * b - α * M) - ξ₀) := by
      rw [show ζ - ξ₀ = ⟪u, w - (x' + ξ₀ • u)⟫_ℝ by
        rw [inner_sub_right, inner_add_right,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx', zero_add, inner_smul_right,
          real_inner_self_eq_norm_sq, hu, one_pow, mul_one]]
      exact ((abs_real_inner_le_norm _ _).trans_eq (by rw [hu, one_mul])).trans_lt
        (hw.trans_le (min_le_right _ _))
    let y' : E := x' + α⁻¹ • w'
    have hy'_symm : y' + ((t + s) / 2) • u ∈ (K.polarBody hK).steinerSymmetral u :=
      interior_subset <| hball_z₀ (by
        rw [Metric.mem_ball, dist_eq_norm, show (y' + ((t + s) / 2) • u) - z₀ = α⁻¹ • w' by
          dsimp only [y', z₀]; module, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
        exact ((mul_le_mul_of_nonneg_left hw'_norm (by positivity)).trans_eq
          (by field_simp [hα_pos.ne'])).trans_lt (half_lt_self hδ))
    have hy'_proj : y' ∈ EuclideanGeometry.orthComplProj u '' (K.polarBody hK : Set E) := by
      rw [← SetLike.mem_coe, coe_steinerSymmetral, Set.mem_steinerSymmetral_iff_of_ne_zero hu0]
        at hy'_symm
      have hy'_p : EuclideanGeometry.orthComplProj u (y' + ((t + s) / 2) • u) = y' := by
        rw [map_add, (EuclideanGeometry.orthComplProj_eq_self_iff u y').mpr
          (Submodule.mem_orthogonal_singleton_iff_inner_right.mp
            (Submodule.add_mem _ hx' (Submodule.smul_mem _ α⁻¹ hw'_orth))),
          EuclideanGeometry.orthComplProj_smul_self, add_zero]
      exact hy'_p ▸ (orthComplProj_mem_image_iff_nonempty hu0 _ _).mpr hy'_symm.1
    obtain ⟨p, hpK, hpy'⟩ := hy'_proj; set η : ℝ := ⟪u, p⟫_ℝ
    have hp_eq : p = y' + η • u := by
      simpa [η, hpy', hunit] using (orthComplProj_add_inner_unitDir hu0 p).symm
    have hη_le : -M ≤ η ∧ η ≤ M := abs_le.mp <|
      ((abs_real_inner_le_norm u p).trans_eq (by rw [hu, one_mul])).trans
        ((K.polarBody hK).norm_le_circumradius hpK)
    let ξ : ℝ := (1 - α)⁻¹ * (ζ - α * η)
    have hξ_lo : (1 - α) * a < ζ - α * η := by
      linarith [(abs_lt.mp (hζ_diff.trans_le (min_le_left _ _))).1,
        mul_le_mul_of_nonneg_left hη_le.2 hα_pos.le]
    have hξ_hi : ζ - α * η < (1 - α) * b := by
      linarith [(abs_lt.mp (hζ_diff.trans_le (min_le_right _ _))).2,
        mul_le_mul_of_nonneg_left hη_le.1 hα_pos.le]
    have hx'_ξ_mem : x' + ξ • u ∈ (K.polarBody hK : Set E) := by
      have hmemI : ξ ∈ I := by
        dsimp only [I]; rw [hI_eq]
        exact ⟨(le_inv_mul_iff₀ h1α_pos).mpr hξ_lo.le, (inv_mul_le_iff₀ h1α_pos).mpr hξ_hi.le⟩
      rw [Set.mem_steinerLineSection_iff, hunit, hpx'] at hmemI; exact hmemI
    rw [show w = (1 - α) • (x' + ξ • u) + α • p by
      have hw_decomp : w = x' + w' + ζ • u := by
        have h := orthComplProj_add_inner_unitDir hu0 w; rw [hunit] at h
        conv_lhs => rw [← h]
        dsimp only [w', ζ]; module
      have hcomb : (1 - α) * ξ + α * η = ζ := by
        dsimp only [ξ]; rw [← mul_assoc, mul_inv_cancel₀ h1α_pos.ne', one_mul, sub_add_cancel]
      rw [hp_eq, hw_decomp]; dsimp only [y']; symm
      calc (1 - α) • (x' + ξ • u) + α • (x' + α⁻¹ • w' + η • u)
          = ((1 - α) + α) • x' + (α * α⁻¹) • w' + ((1 - α) * ξ + α * η) • u := by module
        _ = x' + w' + ζ • u := by
            rw [sub_add_cancel, one_smul, mul_inv_cancel₀ hα_pos.ne', one_smul, hcomb]]
    exact (K.polarBody hK).convex hx'_ξ_mem hpK h1α_pos.le hα_pos.le (sub_add_cancel 1 α)
  have hlt := innerSupportFun_lt_one_of_mem_interior_polarBody hK
    (interior_mono hball_K (by rw [isOpen_ball.interior_eq]; exact Metric.mem_ball_self hr₁_pos))
  linarith
end PolarSteinerInclusion

section PolarSteinerWitness
/-- Non-vacuity witness for polar Steiner inclusion on `EuclideanSpace ℝ (Fin 2)`:
for `B = closedBall 0 1` and `u = e₀`, `S_u(B°) = B°` and the polar boundary equality holds. -/
theorem exists_polarBody_steinerSymmetral_witness_finTwo :
    ∃ (u : EuclideanSpace ℝ (Fin 2)) (K : ConvexBody (EuclideanSpace ℝ (Fin 2))),
      ‖u‖ = 1 ∧ ∃ hK : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set _),
        (K.polarBody hK).steinerSymmetral u = K.polarBody hK ∧
        ∀ x' ∈ (ℝ ∙ u)ᗮ, ∀ t s : ℝ, t ≠ -s →
          K.innerSupportFun (x' + t • u) = 1 → K.innerSupportFun (x' - s • u) = 1 →
          K.innerSupportFun (x' + ((t + s) / 2) • u) = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hB : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior ((closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one : ConvexBody _) : Set _) :=
    zero_mem_interior_closedBall zero_lt_one
  have heq : ((closedBall 0 1 zero_le_one).polarBody hB).steinerSymmetral e₀ =
      (closedBall 0 1 zero_le_one).polarBody hB := by rw [polarBody_closedBall zero_lt_one]; simp
  exact ⟨e₀, _, he₀, hB, heq, fun _ hx' _ _ hts ht hs ↦
    innerSupportFun_eq_one_of_steinerSymmetral_polarBody_eq_polarBody he₀ hB hB heq hx' hts ht hs⟩
end PolarSteinerWitness
end ConvexBody
