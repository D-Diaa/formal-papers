module

public import PaperLib.Geometry.Convex.JohnUniqueness
public import PaperLib.Geometry.Convex.Polar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Loewner Ellipsoids, Polarity Duality, and Symmetric Contact Decompositions

This module develops the dual outer-ellipsoid counterpart to
`PaperLib.Geometry.Convex.JohnUniqueness`: affine Loewner position
(`Convex.IsAffineLoewnerPosition`), minimal-volume enclosing ellipsoids
(`Convex.IsLoewnerEllipsoid`), their volume-minimization characterization for arbitrary additive
Haar measures, exact polarity duality with affine John position for origin-symmetric convex
bodies, existence of linear normalizations placing origin-symmetric convex bodies and difference
bodies $K - K$ into Loewner ball position (with $\mathrm{diam}(T(K)) = 1$), and Keith Ball's
contact-point decomposition of the identity into at most $n(n + 1) / 2$ unit vectors of
$C \cap S^{n-1}$ (in particular $6$ vectors in $\mathbb{R}^3$).

## Main declarations

- **Affine Loewner position and Loewner ellipsoids**: `Convex.IsAffineLoewnerPosition`,
  `Convex.isAffineLoewnerPosition_def`, `Convex.isAffineLoewnerPosition_iff`,
  `Convex.isAffineLoewnerPosition_iff_continuousLinearEquiv`, `Convex.IsLoewnerEllipsoid`,
  `Convex.isLoewnerEllipsoid_def`, `Convex.isLoewnerEllipsoid_iff`,
  `Convex.IsLoewnerEllipsoid.isEllipsoid`, `Convex.IsLoewnerEllipsoid.subset`,
  `Convex.IsLoewnerEllipsoid.nonempty`, `Convex.IsLoewnerEllipsoid.isBounded`,
  `Convex.isLoewnerEllipsoid_image_affineEquiv_iff`,
  `Convex.isLoewnerEllipsoid_image_linearIsometryEquiv_iff`,
  `Convex.isLoewnerEllipsoid_closedBall_one_iff`,
  `Convex.isLoewnerEllipsoid_iff_minimal_volume`.
- **Polarity duality and linear normalization**:
  `Convex.isAffineLoewnerPosition_iff_isAffineJohnPosition_polarBody`,
  `Convex.exists_linearEquiv_isAffineLoewnerPosition_of_neg_eq`,
  `Convex.exists_linearEquiv_isAffineLoewnerPosition_sub_self`,
  `Convex.diam_eq_one_of_isAffineLoewnerPosition_sub_self`.
- **Ball's symmetric contact decomposition**:
  `Convex.exists_loewner_decomposition`, `Convex.exists_loewner_decomposition_matrix`,
  `Convex.exists_loewner_decomposition_three`.
- **Positive and negative witnesses**:
  `Convex.isAffineLoewnerPosition_closedBall_one`, `Convex.isLoewnerEllipsoid_closedBall`,
  `Convex.isLoewnerEllipsoid_closedBall_one`, `Convex.isAffineLoewnerPosition_closedBall_iff`,
  `Convex.not_isAffineLoewnerPosition_closedBall_half`, `Convex.not_isLoewnerEllipsoid_empty_right`.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Convex

/-! ### Private affine and linear-algebra helpers -/

private theorem affineEquiv_apply_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ᵃ[ℝ] E) (x : E) : e x = e.linear x + e 0 := by
  have h := e.map_vadd 0 x
  simpa [vadd_eq_add] using h

private def affineEquivOfLinearEquivAdd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E ≃ₗ[ℝ] E) (c : E) : E ≃ᵃ[ℝ] E :=
  T.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E c)

private theorem affineEquivOfLinearEquivAdd_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E ≃ₗ[ℝ] E) (c x : E) : affineEquivOfLinearEquivAdd T c x = T x + c :=
  add_comm c (T x)

private lemma symm_zero_eq_zero_of_image_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {e : E ≃ᵃ[ℝ] E} (h : e '' closedBall (0 : E) 1 = closedBall (0 : E) 1) :
    e 0 = 0 := by
  have h' : (AffineEquiv.refl ℝ E) '' closedBall (0 : E) 1 = e '' closedBall (0 : E) 1 := by
    simpa using h.symm
  exact (IsEllipsoid.affineEquiv_zero_eq h').symm

private lemma linearIsometryEquiv_of_image_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {e : E ≃ᵃ[ℝ] E} (h : e '' closedBall (0 : E) 1 = closedBall (0 : E) 1) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ x : E, e x = U x := by
  have he0 : e 0 = 0 := symm_zero_eq_zero_of_image_closedBall h
  have helin (x : E) : e x = e.linear x := by simpa [he0] using affineEquiv_apply_eq e x
  have himg : e.linear '' closedBall (0 : E) 1 = closedBall (0 : E) 1 := by
    have h' : e.linear '' closedBall (0 : E) 1 = e '' closedBall (0 : E) 1 := by
      congr 1; ext x; exact (helin x).symm
    exact h'.trans h
  have hnorm_le (x : E) : ‖e.linear x‖ ≤ ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hmem : e.linear (‖x‖⁻¹ • x) ∈ closedBall (0 : E) 1 :=
      himg ▸ ⟨‖x‖⁻¹ • x, mem_closedBall_zero_iff.2 (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxpos.le),
          inv_mul_cancel₀ hxpos.ne']), rfl⟩
    rw [mem_closedBall_zero_iff, map_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_le_one₀ hxpos] at hmem
    exact hmem
  have hnorm_ge (x : E) : ‖x‖ ≤ ‖e.linear x‖ := by
    by_cases hx : e.linear x = 0
    · have : x = 0 := e.linear.injective (by simpa using hx)
      simp [this]
    have hxpos : 0 < ‖e.linear x‖ := norm_pos_iff.2 hx
    have hmem : ‖e.linear x‖⁻¹ • e.linear x ∈ e.linear '' closedBall (0 : E) 1 := by
      rw [himg, mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_cancel₀ hxpos.ne']
    obtain ⟨y, hy, hyx⟩ := hmem
    have : e.linear (‖e.linear x‖⁻¹ • x) = e.linear y := by rw [map_smul, hyx]
    rw [← e.linear.injective this, mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_le_one₀ hxpos] at hy
    exact hy
  exact ⟨{ e.linear with norm_map' := fun x ↦ le_antisymm (hnorm_le x) (hnorm_ge x) }, helin⟩

/-! ### Affine Loewner position (`IsAffineLoewnerPosition`) -/

section AffineLoewnerPositionBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `K` of a real normed space `E` is in *affine Loewner position* if it lies in the
closed unit ball `Metric.closedBall (0 : E) 1` and `closedBall 0 1` has minimal volume among all
affine ellipsoids `e '' closedBall 0 1` containing `K`, expressed linearly by `1 ≤ |e.linear.det|`.
Finite dimensionality is required in existence and duality theorems because `LinearMap.det`
defaults to `1` on infinite-dimensional spaces. -/
def IsAffineLoewnerPosition (K : Set E) : Prop :=
  K ⊆ closedBall (0 : E) 1 ∧
    ∀ e : E ≃ᵃ[ℝ] E, K ⊆ e '' closedBall (0 : E) 1 → 1 ≤ |(e.linear : E →ₗ[ℝ] E).det|

/-- Definitional characterization of `Convex.IsAffineLoewnerPosition`. -/
theorem isAffineLoewnerPosition_def (K : Set E) :
    IsAffineLoewnerPosition K =
      (K ⊆ closedBall (0 : E) 1 ∧
        ∀ e : E ≃ᵃ[ℝ] E, K ⊆ e '' closedBall (0 : E) 1 → 1 ≤ |(e.linear : E →ₗ[ℝ] E).det|) :=
  rfl

/-- Unfolded characterization of `Convex.IsAffineLoewnerPosition`. -/
@[grind =]
theorem isAffineLoewnerPosition_iff {K : Set E} :
    IsAffineLoewnerPosition K ↔
      K ⊆ closedBall (0 : E) 1 ∧
        ∀ e : E ≃ᵃ[ℝ] E, K ⊆ e '' closedBall (0 : E) 1 → 1 ≤ |(e.linear : E →ₗ[ℝ] E).det| :=
  Iff.rfl

theorem IsAffineLoewnerPosition.subset_closedBall {K : Set E} (hK : IsAffineLoewnerPosition K) :
    K ⊆ closedBall (0 : E) 1 := hK.1

theorem IsAffineLoewnerPosition.one_le_abs_det {K : Set E} (hK : IsAffineLoewnerPosition K)
    {e : E ≃ᵃ[ℝ] E} (he : K ⊆ e '' closedBall (0 : E) 1) :
    1 ≤ |(e.linear : E →ₗ[ℝ] E).det| :=
  hK.2 e he

theorem IsAffineLoewnerPosition.isBounded {K : Set E} (hK : IsAffineLoewnerPosition K) :
    Bornology.IsBounded K :=
  isBounded_closedBall.subset hK.subset_closedBall

/-- In finite dimensions, `IsAffineLoewnerPosition K` is equivalently expressed via continuous
linear equivalences `S : E ≃L[ℝ] E` and translations `v : E`. -/
theorem isAffineLoewnerPosition_iff_continuousLinearEquiv [FiniteDimensional ℝ E] {K : Set E} :
    IsAffineLoewnerPosition K ↔
      K ⊆ closedBall (0 : E) 1 ∧
        ∀ (S : E ≃L[ℝ] E) (v : E),
          K ⊆ (fun x ↦ S x + v) '' closedBall (0 : E) 1 → 1 ≤ |(S : E →L[ℝ] E).det| := by
  refine and_congr_right fun _ ↦ ⟨fun h S v hsub ↦ ?_, fun h e he ↦ ?_⟩
  · let e : E ≃ᵃ[ℝ] E := affineEquivOfLinearEquivAdd S.toLinearEquiv v
    have himg : e '' closedBall (0 : E) 1 = (fun x ↦ S x + v) '' closedBall (0 : E) 1 := by
      congr 1; funext x; exact affineEquivOfLinearEquivAdd_apply S.toLinearEquiv v x
    have hlin : (e.linear : E →ₗ[ℝ] E) = ((S : E →L[ℝ] E) : E →ₗ[ℝ] E) := by ext x; rfl
    have hdet := h e (hsub.trans himg.symm.subset)
    change 1 ≤ |((S : E →L[ℝ] E) : E →ₗ[ℝ] E).det|
    rwa [← hlin]
  · let S : E ≃L[ℝ] E := e.linear.toContinuousLinearEquiv
    have himg : (fun x ↦ S x + e 0) '' closedBall (0 : E) 1 = e '' closedBall (0 : E) 1 := by
      congr 1; funext x; exact (affineEquiv_apply_eq e x).symm
    have hlin : ((S : E →L[ℝ] E) : E →ₗ[ℝ] E) = (e.linear : E →ₗ[ℝ] E) := by ext x; rfl
    have hdet := h S (e 0) (he.trans himg.symm.subset)
    change 1 ≤ |((S : E →L[ℝ] E) : E →ₗ[ℝ] E).det| at hdet
    rwa [hlin] at hdet

private theorem abs_det_le_one_of_opNorm_le_one [FiniteDimensional ℝ E]
    {S : E →L[ℝ] E} (hS : ‖S‖ ≤ 1) : |S.det| ≤ 1 := by
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E →L[ℝ] E) 1).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.abs.continuousOn
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := exists_nat_gt (max C 0 / (|S.det| - 1))
  have hpow_norm : ‖S ^ (k + 1)‖ ≤ 1 := (norm_pow_le' S (Nat.succ_pos k)).trans
    ((pow_le_pow_left₀ (norm_nonneg S) hS _).trans_eq (one_pow _))
  have hcoe (m : ℕ) : ((S ^ m : E →L[ℝ] E) : E →ₗ[ℝ] E) = (S : E →ₗ[ℝ] E) ^ m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, pow_succ, ContinuousLinearMap.toLinearMap_mul, ih]
  have hleC : |S.det| ^ (k + 1) ≤ C := by
    have hbd := hC (S ^ (k + 1)) (mem_closedBall_zero_iff.2 hpow_norm)
    rw [Real.norm_eq_abs, abs_abs, ContinuousLinearMap.det, hcoe (k + 1), map_pow, abs_pow] at hbd
    exact hbd
  have hbern : 1 + ((k + 1 : ℕ) : ℝ) * (|S.det| - 1) ≤ |S.det| ^ (k + 1) := by
    simpa [add_sub_cancel] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ |S.det| - 1) (k + 1)
  have hgt : max C 0 < (k : ℝ) * (|S.det| - 1) := (div_lt_iff₀ (sub_pos.2 hlt)).1 hk
  push_cast at hbern; nlinarith [le_max_left C 0]

/-- Positive witness: `Metric.closedBall (0 : E) 1` is in affine Loewner position. -/
@[simp]
theorem isAffineLoewnerPosition_closedBall_one [FiniteDimensional ℝ E] :
    IsAffineLoewnerPosition (closedBall (0 : E) 1) := by
  rw [isAffineLoewnerPosition_iff_continuousLinearEquiv]
  refine ⟨Subset.rfl, fun S v hsub ↦ ?_⟩
  have hop : ‖(S.symm : E →L[ℝ] E)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx ↦ ?_
    obtain ⟨y₁, hy₁, hyx₁⟩ := hsub (mem_closedBall_zero_iff.2 hx.le)
    obtain ⟨y₂, hy₂, hyx₂⟩ := hsub (by rw [mem_closedBall_zero_iff, norm_neg, hx])
    have hdiff : S (y₁ - y₂) = (2 : ℝ) • x := by
      dsimp only at hyx₁ hyx₂
      rw [map_sub, show S y₁ = x - v from eq_sub_of_add_eq hyx₁,
        show S y₂ = -x - v from eq_sub_of_add_eq hyx₂]
      rw [two_smul]; abel
    have hsymm : y₁ - y₂ = (2 : ℝ) • (S.symm : E →L[ℝ] E) x := by
      have h1 : S.symm (S (y₁ - y₂)) = S.symm ((2 : ℝ) • x) := congrArg S.symm hdiff
      rw [S.symm_apply_apply, map_smul] at h1
      exact h1
    have hnorm : 2 * ‖(S.symm : E →L[ℝ] E) x‖ ≤ 2 := by
      calc 2 * ‖(S.symm : E →L[ℝ] E) x‖ = ‖(2 : ℝ) • (S.symm : E →L[ℝ] E) x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ = ‖y₁ - y₂‖ := by rw [hsymm]
        _ ≤ ‖y₁‖ + ‖y₂‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (mem_closedBall_zero_iff.1 hy₁) (mem_closedBall_zero_iff.1 hy₂)
        _ = 2 := by norm_num
    linarith
  have hdet_inv : |(S.symm : E →L[ℝ] E).det| ≤ 1 := abs_det_le_one_of_opNorm_le_one hop
  have hmul : (S : E →L[ℝ] E).det * (S.symm : E →L[ℝ] E).det = 1 := by
    change LinearMap.det ((S : E →L[ℝ] E) : E →ₗ[ℝ] E) *
      LinearMap.det ((S.symm : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1
    rw [← LinearMap.det_comp, show ((S : E →L[ℝ] E) : E →ₗ[ℝ] E).comp
      ((S.symm : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id by ext x; simp, LinearMap.det_id]
  have hpos : 0 < |(S.symm : E →L[ℝ] E).det| :=
    abs_pos.2 S.symm.toLinearEquiv.isUnit_det'.ne_zero
  have habs : |(S : E →L[ℝ] E).det| * |(S.symm : E →L[ℝ] E).det| = 1 := by
    rw [← abs_mul, hmul, abs_one]
  nlinarith

/-- In a nontrivial finite-dimensional real normed space, `closedBall 0 r` is in affine Loewner
position if and only if `r = 1`. -/
@[grind =]
theorem isAffineLoewnerPosition_closedBall_iff [FiniteDimensional ℝ E] [Nontrivial E] {r : ℝ} :
    IsAffineLoewnerPosition (closedBall (0 : E) r) ↔ r = 1 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact isAffineLoewnerPosition_closedBall_one⟩
  by_cases hr0 : r ≤ 0
  · have hhalf_det :
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E).det = (1 / 2 : ℝ) ^ finrank ℝ E := by
      change ((1 / 2 : ℝ) • LinearMap.id (R := ℝ) (M := E)).det = (1 / 2 : ℝ) ^ finrank ℝ E
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    have hhalf_ne : ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E).det ≠ 0 := by
      rw [hhalf_det]; positivity
    let S : E ≃L[ℝ] E :=
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E).toContinuousLinearEquivOfDetNeZero hhalf_ne
    have hS_coe : (S : E →L[ℝ] E) = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E :=
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hhalf_ne
    rcases hr0.lt_or_eq with hrlt | rfl
    · have h' : closedBall (0 : E) r = ∅ := by ext x; simp [hrlt]
      rw [h'] at h
      have hdet := (isAffineLoewnerPosition_iff_continuousLinearEquiv.1 h).2 S 0 (by simp)
      rw [hS_coe, hhalf_det, abs_of_nonneg (by positivity)] at hdet
      have : (1 / 2 : ℝ) ^ finrank ℝ E < 1 :=
        pow_lt_one₀ (by positivity) (by norm_num) finrank_pos.ne'
      linarith
    · have hdet := (isAffineLoewnerPosition_iff_continuousLinearEquiv.1 h).2 S 0 (fun x hx ↦ by
        rw [mem_closedBall_zero_iff] at hx
        have hx0 : x = 0 := norm_le_zero_iff.1 hx
        subst hx0; exact ⟨0, mem_closedBall_zero_iff.2 (by simp), by simp⟩)
      rw [hS_coe, hhalf_det, abs_of_nonneg (by positivity)] at hdet
      have : (1 / 2 : ℝ) ^ finrank ℝ E < 1 :=
        pow_lt_one₀ (by positivity) (by norm_num) finrank_pos.ne'
      linarith
  · push Not at hr0
    obtain ⟨u, hu⟩ := exists_norm_eq (E := E) one_pos.le
    have hru : r • u ∈ closedBall (0 : E) r := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one]
    have hr_le : r ≤ 1 := by
      have := mem_closedBall_zero_iff.1 (h.subset_closedBall hru)
      rwa [norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one] at this
    let S : E ≃L[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E r hr0.ne').toContinuousLinearEquiv
    have hsub : closedBall (0 : E) r ⊆ (fun x ↦ S x + 0) '' closedBall (0 : E) 1 := by
      intro x hx
      refine ⟨r⁻¹ • x, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le),
          inv_mul_le_one₀ hr0]
        exact mem_closedBall_zero_iff.1 hx
      · change r • (r⁻¹ • x) + 0 = x
        rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_zero]
    have hdet := (isAffineLoewnerPosition_iff_continuousLinearEquiv.1 h).2 S 0 hsub
    have hSdet : (S : E →L[ℝ] E).det = r ^ finrank ℝ E := by
      change (r • LinearMap.id (R := ℝ) (M := E)).det = r ^ finrank ℝ E
      simp
    rw [hSdet, abs_of_nonneg (pow_nonneg hr0.le _)] at hdet
    by_contra hne
    have hr_lt : r < 1 := lt_of_le_of_ne hr_le hne
    have := pow_lt_one₀ hr0.le hr_lt (finrank_pos (R := ℝ) (M := E)).ne'
    linarith

/-- Negative witness: in any nontrivial finite-dimensional space, `closedBall (0 : E) (1 / 2)` is
not in affine Loewner position. -/
theorem not_isAffineLoewnerPosition_closedBall_half [FiniteDimensional ℝ E] [Nontrivial E] :
    ¬ IsAffineLoewnerPosition (closedBall (0 : E) (1 / 2)) := by
  rw [isAffineLoewnerPosition_closedBall_iff]; norm_num

private lemma abs_det_linearIsometryEquiv [FiniteDimensional ℝ E] (U : E ≃ₗᵢ[ℝ] E) :
    |(U.toLinearEquiv : E →ₗ[ℝ] E).det| = 1 := by
  have hle (V : E ≃ₗᵢ[ℝ] E) : |(V.toLinearEquiv : E →ₗ[ℝ] E).det| ≤ 1 := by
    have hop : ‖(V.toContinuousLinearEquiv : E →L[ℝ] E)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        change ‖V x‖ ≤ 1 * ‖x‖
        rw [one_mul, V.norm_map]
    exact abs_det_le_one_of_opNorm_le_one hop
  have hmul : (U.toLinearEquiv : E →ₗ[ℝ] E).det *
      (U.symm.toLinearEquiv : E →ₗ[ℝ] E).det = 1 := by
    rw [← LinearMap.det_comp, show (U.toLinearEquiv : E →ₗ[ℝ] E).comp
      (U.symm.toLinearEquiv : E →ₗ[ℝ] E) = LinearMap.id by ext x; simp, LinearMap.det_id]
  have habs : |(U.toLinearEquiv : E →ₗ[ℝ] E).det| *
      |(U.symm.toLinearEquiv : E →ₗ[ℝ] E).det| = 1 := by rw [← abs_mul, hmul, abs_one]
  nlinarith [hle U, hle U.symm, abs_nonneg (U.toLinearEquiv : E →ₗ[ℝ] E).det,
    abs_nonneg (U.symm.toLinearEquiv : E →ₗ[ℝ] E).det]

/-- Linear isometry equivalences preserve affine Loewner position. -/
@[grind =]
theorem isAffineLoewnerPosition_image_linearIsometryEquiv_iff [FiniteDimensional ℝ E]
    (U : E ≃ₗᵢ[ℝ] E) (K : Set E) :
    IsAffineLoewnerPosition (U '' K) ↔ IsAffineLoewnerPosition K := by
  have himg (V : E ≃ₗᵢ[ℝ] E) {A : Set E} (hA : IsAffineLoewnerPosition A) :
      IsAffineLoewnerPosition (V '' A) := by
    refine ⟨?_, fun e he ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff, V.norm_map]
      exact mem_closedBall_zero_iff.1 (hA.subset_closedBall hx)
    · let e' : E ≃ᵃ[ℝ] E := e.trans V.symm.toLinearEquiv.toAffineEquiv
      have he' : A ⊆ e' '' closedBall (0 : E) 1 := by
        intro x hx
        obtain ⟨y, hy, hyx⟩ := he ⟨x, hx, rfl⟩
        exact ⟨y, hy, by dsimp [e']; rw [hyx, V.symm_apply_apply]⟩
      have hdet := hA.one_le_abs_det he'
      have hcomp : (e'.linear : E →ₗ[ℝ] E).det =
          (V.symm.toLinearEquiv : E →ₗ[ℝ] E).det * (e.linear : E →ₗ[ℝ] E).det :=
        LinearMap.det_comp _ _
      rwa [hcomp, abs_mul, abs_det_linearIsometryEquiv V.symm, one_mul] at hdet
  refine ⟨fun h ↦ ?_, himg U⟩
  have h' := himg U.symm h
  rwa [← image_comp, show (U.symm : E → E) ∘ U = id by ext x; simp, image_id] at h'

end AffineLoewnerPositionBasic

/-! ### Loewner ellipsoids (`IsLoewnerEllipsoid`) and minimal volume -/

section LoewnerEllipsoid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `S` is a **Loewner ellipsoid** of `K` if an affine equivalence `e` sends `K` into affine
Loewner position (`IsAffineLoewnerPosition (e '' K)`) and maps `S` onto the closed unit ball
(`S = e.symm '' closedBall 0 1`). -/
def IsLoewnerEllipsoid (K S : Set E) : Prop :=
  ∃ e : E ≃ᵃ[ℝ] E, IsAffineLoewnerPosition (e '' K) ∧ S = e.symm '' closedBall (0 : E) 1

/-- Definitional equality for `Convex.IsLoewnerEllipsoid`. -/
theorem isLoewnerEllipsoid_def (K S : Set E) :
    IsLoewnerEllipsoid K S =
      (∃ e : E ≃ᵃ[ℝ] E, IsAffineLoewnerPosition (e '' K) ∧ S = e.symm '' closedBall (0 : E) 1) :=
  rfl

/-- Characterization of `Convex.IsLoewnerEllipsoid`. -/
@[grind =]
theorem isLoewnerEllipsoid_iff {K S : Set E} :
    IsLoewnerEllipsoid K S ↔
      ∃ e : E ≃ᵃ[ℝ] E, IsAffineLoewnerPosition (e '' K) ∧ S = e.symm '' closedBall (0 : E) 1 :=
  Iff.rfl

/-- Every Loewner ellipsoid is an affine ellipsoid. -/
theorem IsLoewnerEllipsoid.isEllipsoid {K S : Set E} (h : IsLoewnerEllipsoid K S) :
    IsEllipsoid S :=
  let ⟨e, _, hS⟩ := h; ⟨e.symm, hS⟩

/-- Every Loewner ellipsoid of `K` contains `K`. -/
theorem IsLoewnerEllipsoid.subset {K S : Set E} (h : IsLoewnerEllipsoid K S) : K ⊆ S := by
  obtain ⟨e, he, rfl⟩ := h
  intro x hx
  exact ⟨e x, he.subset_closedBall ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩

/-- Every Loewner ellipsoid is nonempty. -/
theorem IsLoewnerEllipsoid.nonempty {K S : Set E} (h : IsLoewnerEllipsoid K S) : S.Nonempty :=
  h.isEllipsoid.nonempty

/-- Any set admitting a Loewner ellipsoid in a finite-dimensional real normed space is bounded. -/
theorem IsLoewnerEllipsoid.isBounded [FiniteDimensional ℝ E] {K S : Set E}
    (h : IsLoewnerEllipsoid K S) : Bornology.IsBounded K :=
  h.isEllipsoid.isConvexBody.isBounded.subset h.subset

/-- Negative witness: `∅` is never a Loewner ellipsoid. -/
@[simp]
theorem not_isLoewnerEllipsoid_empty_right (K : Set E) : ¬ IsLoewnerEllipsoid K (∅ : Set E) :=
  fun h ↦ let ⟨_, hx⟩ := h.nonempty; hx

/-- Loewner ellipsoids are equivariant under affine equivalences. -/
@[simp, grind =]
theorem isLoewnerEllipsoid_image_affineEquiv_iff (f : E ≃ᵃ[ℝ] E) (K S : Set E) :
    IsLoewnerEllipsoid (f '' K) (f '' S) ↔ IsLoewnerEllipsoid K S := by
  have himg (g : E ≃ᵃ[ℝ] E) {A B : Set E} (h : IsLoewnerEllipsoid A B) :
      IsLoewnerEllipsoid (g '' A) (g '' B) := by
    obtain ⟨e, he, rfl⟩ := h
    refine ⟨g.symm.trans e, ?_, ?_⟩
    · simpa [← image_comp] using he
    · rw [← image_comp]; rfl
  refine ⟨fun h ↦ ?_, himg f⟩
  simpa [← image_comp] using himg f.symm h

/-- The image of a Loewner ellipsoid of `K` under an affine equivalence `f` is a Loewner ellipsoid
of `f '' K`. -/
theorem IsLoewnerEllipsoid.image_affineEquiv {K S : Set E} (h : IsLoewnerEllipsoid K S)
    (f : E ≃ᵃ[ℝ] E) : IsLoewnerEllipsoid (f '' K) (f '' S) :=
  (isLoewnerEllipsoid_image_affineEquiv_iff f K S).2 h

/-- Loewner ellipsoids are equivariant under linear isometry equivalences. -/
@[simp, grind =]
theorem isLoewnerEllipsoid_image_linearIsometryEquiv_iff (g : E ≃ₗᵢ[ℝ] E) (K S : Set E) :
    IsLoewnerEllipsoid (g '' K) (g '' S) ↔ IsLoewnerEllipsoid K S :=
  isLoewnerEllipsoid_image_affineEquiv_iff g.toLinearEquiv.toAffineEquiv K S

/-- `closedBall 0 1` is a Loewner ellipsoid of `K` if and only if `K` is in affine Loewner
position. -/
@[grind =]
theorem isLoewnerEllipsoid_closedBall_one_iff [FiniteDimensional ℝ E] (K : Set E) :
    IsLoewnerEllipsoid K (closedBall (0 : E) 1) ↔ IsAffineLoewnerPosition K := by
  constructor
  · rintro ⟨e, he, hB⟩
    obtain ⟨U, hU⟩ := linearIsometryEquiv_of_image_closedBall hB.symm
    have hK : K = U '' (e '' K) := by
      ext y
      simp only [mem_image]
      exact ⟨fun hy ↦ ⟨e y, ⟨y, hy, rfl⟩, by rw [← hU, e.symm_apply_apply]⟩,
        fun ⟨z, ⟨x, hx, hz⟩, hzy⟩ ↦ by rw [← hzy, ← hz, ← hU, e.symm_apply_apply]; exact hx⟩
    rw [hK, isAffineLoewnerPosition_image_linearIsometryEquiv_iff]
    exact he
  · intro hK
    exact ⟨AffineEquiv.refl ℝ E, by simpa using hK, by simp⟩

/-- Positive witness: `closedBall 0 1` is a Loewner ellipsoid of itself. -/
@[simp]
theorem isLoewnerEllipsoid_closedBall_one [FiniteDimensional ℝ E] :
    IsLoewnerEllipsoid (closedBall (0 : E) 1) (closedBall (0 : E) 1) :=
  (isLoewnerEllipsoid_closedBall_one_iff _).2 isAffineLoewnerPosition_closedBall_one

/-- Every closed ball of positive radius is its own Loewner ellipsoid. -/
theorem isLoewnerEllipsoid_closedBall [FiniteDimensional ℝ E] (c : E) {r : ℝ} (hr : 0 < r) :
    IsLoewnerEllipsoid (closedBall c r) (closedBall c r) := by
  let f : E ≃ᵃ[ℝ] E :=
    (AffineEquiv.homothetyUnitsMulHom (0 : E) (Units.mk0 r hr.ne')).trans
      (AffineEquiv.constVAdd ℝ E c)
  have hf : f '' closedBall (0 : E) 1 = closedBall c r := by
    ext y
    simp only [f, mem_image, mem_closedBall, dist_eq_norm, sub_zero, AffineEquiv.trans_apply,
      AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply, vsub_eq_sub,
      vadd_eq_add, add_zero, AffineEquiv.constVAdd_apply, Units.val_mk0]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hx
    · intro hy
      refine ⟨r⁻¹ • (y - c), ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_one₀ hr]
        exact hy
      · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  rw [← hf, isLoewnerEllipsoid_image_affineEquiv_iff]
  exact isLoewnerEllipsoid_closedBall_one

/-- **Measure-theoretic equivalence.** In a finite-dimensional real normed space equipped with an
additive Haar measure `μ`, `S` is a Loewner ellipsoid of `K` if and only if `S` is an ellipsoid
containing `K` of minimal `μ.real`-volume among all ellipsoids containing `K`. -/
theorem isLoewnerEllipsoid_iff_minimal_volume [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (K S : Set E) :
    IsLoewnerEllipsoid K S ↔
      IsEllipsoid S ∧ K ⊆ S ∧ ∀ S', IsEllipsoid S' → K ⊆ S' → μ.real S ≤ μ.real S' := by
  have himg_vol (e : E ≃ᵃ[ℝ] E) :
      μ.real (e '' closedBall (0 : E) 1) =
        |(e.linear : E →ₗ[ℝ] E).det| * μ.real (closedBall (0 : E) 1) := by
    have heq : e '' closedBall (0 : E) 1 = e 0 +ᵥ (e.linear '' closedBall (0 : E) 1) := by
      ext y
      simp only [mem_image, mem_closedBall_zero_iff, mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨e.linear x, ⟨x, hx, rfl⟩,
          by rw [← hxy, affineEquiv_apply_eq e x, add_comm]⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, affineEquiv_apply_eq e x, add_comm]⟩⟩
    rw [heq, measureReal_def, measure_vadd]
    change (μ ((e.linear : E →ₗ[ℝ] E) '' closedBall (0 : E) 1)).toReal =
      |(e.linear : E →ₗ[ℝ] E).det| * μ.real (closedBall (0 : E) 1)
    rw [μ.addHaar_image_linearMap (e.linear : E →ₗ[ℝ] E),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def]
  have hball_pos : 0 < μ.real (closedBall (0 : E) 1) :=
    (isEllipsoid_closedBall_one (E := E)).measureReal_pos μ
  constructor
  · intro h
    refine ⟨h.isEllipsoid, h.subset, fun S' hS' hKS' ↦ ?_⟩
    obtain ⟨e, he, rfl⟩ := h
    obtain ⟨f, rfl⟩ := hS'
    let g : E ≃ᵃ[ℝ] E := f.trans e
    have hg : e '' K ⊆ g '' closedBall (0 : E) 1 := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hKS' hx
      exact ⟨y, hy, by dsimp [g]; rw [hyx]⟩
    have hdet : 1 ≤ |(g.linear : E →ₗ[ℝ] E).det| := he.one_le_abs_det hg
    have hdet_eq : (g.linear : E →ₗ[ℝ] E).det =
        (e.linear : E →ₗ[ℝ] E).det * (f.linear : E →ₗ[ℝ] E).det :=
      LinearMap.det_comp _ _
    have he_symm_pos : 0 < |(e.symm.linear : E →ₗ[ℝ] E).det| :=
      abs_pos.2 e.symm.linear.isUnit_det'.ne_zero
    have he_mul : |(e.symm.linear : E →ₗ[ℝ] E).det| * |(e.linear : E →ₗ[ℝ] E).det| = 1 := by
      rw [← abs_mul, ← LinearMap.det_comp, show (e.symm.linear : E →ₗ[ℝ] E).comp
        (e.linear : E →ₗ[ℝ] E) = LinearMap.id by ext x; simp, LinearMap.det_id, abs_one]
    have hle_det : |(e.symm.linear : E →ₗ[ℝ] E).det| ≤ |(f.linear : E →ₗ[ℝ] E).det| := by
      calc |(e.symm.linear : E →ₗ[ℝ] E).det|
          ≤ |(e.symm.linear : E →ₗ[ℝ] E).det| * |(g.linear : E →ₗ[ℝ] E).det| :=
            le_mul_of_one_le_right he_symm_pos.le hdet
        _ = (|(e.symm.linear : E →ₗ[ℝ] E).det| * |(e.linear : E →ₗ[ℝ] E).det|) *
              |(f.linear : E →ₗ[ℝ] E).det| := by
            rw [hdet_eq, abs_mul, mul_assoc]
        _ = |(f.linear : E →ₗ[ℝ] E).det| := by rw [he_mul, one_mul]
    rw [himg_vol e.symm, himg_vol f]
    exact mul_le_mul_of_nonneg_right hle_det hball_pos.le
  · rintro ⟨⟨f, rfl⟩, hKf, hmin⟩
    refine ⟨f.symm, ⟨fun y hy ↦ ?_, fun g hg ↦ ?_⟩, by simp⟩
    · obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨z, hz, hzx⟩ := hKf hx
      rwa [← hzx, f.symm_apply_apply]
    · let S' : Set E := (g.trans f) '' closedBall (0 : E) 1
      have hKS' : K ⊆ S' := fun x hx ↦ by
        obtain ⟨z, hz, hzx⟩ := hg ⟨x, hx, rfl⟩
        exact ⟨z, hz, by dsimp [S']; rw [hzx, f.apply_symm_apply]⟩
      have hvol := hmin S' ⟨g.trans f, rfl⟩ hKS'
      rw [himg_vol f, himg_vol (g.trans f)] at hvol
      have hle_f : |(f.linear : E →ₗ[ℝ] E).det| ≤ |((g.trans f).linear : E →ₗ[ℝ] E).det| :=
        le_of_mul_le_mul_right hvol hball_pos
      have hdet_eq : ((g.trans f).linear : E →ₗ[ℝ] E).det =
          (f.linear : E →ₗ[ℝ] E).det * (g.linear : E →ₗ[ℝ] E).det :=
        LinearMap.det_comp _ _
      have hf_pos : 0 < |(f.linear : E →ₗ[ℝ] E).det| :=
        abs_pos.2 f.linear.isUnit_det'.ne_zero
      rw [hdet_eq, abs_mul] at hle_f
      exact (le_mul_iff_one_le_right hf_pos).1 hle_f

end LoewnerEllipsoid

/-! ### Polarity duality between John and Loewner positions -/

section PolarityDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- For an origin-symmetric set `K`, any affine ellipsoid containing `K` already contains `K` after
centering at the origin. -/
private lemma symmetric_subset_linear_of_subset_affine {K : Set E} (hKsym : -K = K)
    {e : E ≃ᵃ[ℝ] E} (he : K ⊆ e '' closedBall (0 : E) 1) :
    K ⊆ e.linear '' closedBall (0 : E) 1 := by
  intro x hx
  have hnegx : -x ∈ K := by rwa [← hKsym, Set.mem_neg, neg_neg]
  obtain ⟨y₁, hy₁, hyx₁⟩ := he hx
  obtain ⟨y₂, hy₂, hyx₂⟩ := he hnegx
  refine ⟨(1 / 2 : ℝ) • (y₁ - y₂), ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := mem_closedBall_zero_iff.1 hy₁
    have h2 := mem_closedBall_zero_iff.1 hy₂
    calc (1 / 2 : ℝ) * ‖y₁ - y₂‖ ≤ (1 / 2 : ℝ) * (‖y₁‖ + ‖y₂‖) := by
          gcongr; exact norm_sub_le y₁ y₂
      _ ≤ (1 / 2 : ℝ) * (1 + 1) := by gcongr
      _ = 1 := by norm_num
  · have h1 : e.linear y₁ + e 0 = x := by rw [← affineEquiv_apply_eq]; exact hyx₁
    have h2 : e.linear y₂ + e 0 = -x := by rw [← affineEquiv_apply_eq]; exact hyx₂
    rw [map_smul, map_sub]
    calc (1 / 2 : ℝ) • (e.linear y₁ - e.linear y₂) = (1 / 2 : ℝ) • (x - -x) := by
          congr 1
          have hsub : e.linear y₁ - e.linear y₂ = (e.linear y₁ + e 0) - (e.linear y₂ + e 0) := by
            abel
          rw [hsub, h1, h2]
      _ = x := by rw [sub_neg_eq_add, ← two_smul ℝ x, smul_smul]; norm_num

private lemma det_adjoint_real (f : E →ₗ[ℝ] E) : (LinearMap.adjoint f).det = f.det := by
  let b := stdOrthonormalBasis ℝ E
  rw [← LinearMap.det_toMatrix b.toBasis f,
    ← LinearMap.det_toMatrix b.toBasis (LinearMap.adjoint f),
    LinearMap.toMatrix_adjoint b b f]
  have hconj : Matrix.conjTranspose (LinearMap.toMatrix b.toBasis b.toBasis f) =
      (LinearMap.toMatrix b.toBasis b.toBasis f).transpose := by
    ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.det_transpose]

private lemma det_adjoint_clm (f : E →L[ℝ] E) :
    (ContinuousLinearMap.adjoint f).det = f.det := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det,
    ← ContinuousLinearMap.adjoint_toLinearMap, det_adjoint_real]

private lemma oneSidedPolar_image_linearEquiv_closedBall (A : E ≃L[ℝ] E) :
    InnerProductSpace.oneSidedPolar (A '' closedBall (0 : E) 1) =
      (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E)) '' closedBall (0 : E) 1 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  ext y
  rw [InnerProductSpace.mem_oneSidedPolar]
  have hball : (∀ x ∈ closedBall (0 : E) 1, ⟪A x, y⟫_ℝ ≤ 1) ↔
      ‖ContinuousLinearMap.adjoint (A : E →L[ℝ] E) y‖ ≤ 1 := by
    constructor
    · intro hy
      by_cases h0 : ContinuousLinearMap.adjoint (A : E →L[ℝ] E) y = 0
      · simp [h0]
      set z := ContinuousLinearMap.adjoint (A : E →L[ℝ] E) y
      have hz : 0 < ‖z‖ := norm_pos_iff.2 h0
      have hmem := hy (‖z‖⁻¹ • z) (mem_closedBall_zero_iff.2 (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz.le), inv_mul_cancel₀ hz.ne']))
      change ⟪(A : E →L[ℝ] E) (‖z‖⁻¹ • z), y⟫_ℝ ≤ 1 at hmem
      rw [← ContinuousLinearMap.adjoint_inner_right] at hmem
      change ⟪‖z‖⁻¹ • z, z⟫_ℝ ≤ 1 at hmem
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        show ‖z‖⁻¹ * ‖z‖ ^ 2 = ‖z‖ by field_simp [hz.ne']] at hmem
      exact hmem
    · intro hz x hx
      change ⟪(A : E →L[ℝ] E) x, y⟫_ℝ ≤ 1
      rw [← ContinuousLinearMap.adjoint_inner_right]
      calc ⟪x, ContinuousLinearMap.adjoint (A : E →L[ℝ] E) y⟫_ℝ
          ≤ ‖x‖ * ‖ContinuousLinearMap.adjoint (A : E →L[ℝ] E) y‖ := real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul (mem_closedBall_zero_iff.1 hx) hz (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hadj_inv (w : E) :
      ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E)
        (ContinuousLinearMap.adjoint (A : E →L[ℝ] E) w) = w := by
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    change ⟪A (A.symm u), w⟫_ℝ = ⟪u, w⟫_ℝ
    rw [A.apply_symm_apply]
  have hadj_inv' (w : E) :
      ContinuousLinearMap.adjoint (A : E →L[ℝ] E)
        (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) w) = w := by
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    change ⟪A.symm (A u), w⟫_ℝ = ⟪u, w⟫_ℝ
    rw [A.symm_apply_apply]
  constructor
  · intro hy
    have hz : ‖ContinuousLinearMap.adjoint (A : E →L[ℝ] E) y‖ ≤ 1 :=
      hball.1 fun x hx ↦ hy (A x) ⟨x, hx, rfl⟩
    exact ⟨ContinuousLinearMap.adjoint (A : E →L[ℝ] E) y, mem_closedBall_zero_iff.2 hz,
      hadj_inv y⟩
  · rintro ⟨w, hw, rfl⟩ _ ⟨x, hx, rfl⟩
    refine hball.2 ?_ x hx
    simpa [hadj_inv'] using mem_closedBall_zero_iff.1 hw

omit [FiniteDimensional ℝ E] in
private lemma neg_oneSidedPolar_eq_of_neg_eq {K : Set E} (hKsym : -K = K) :
    -(InnerProductSpace.oneSidedPolar K) = InnerProductSpace.oneSidedPolar K := by
  ext y
  simp only [Set.mem_neg, InnerProductSpace.mem_oneSidedPolar]
  constructor
  · intro hy x hx
    have hx' : -x ∈ K := by rwa [← hKsym, Set.mem_neg, neg_neg]
    simpa [inner_neg_left, inner_neg_right] using hy (-x) hx'
  · intro hy x hx
    have hx' : -x ∈ K := by rwa [← hKsym, Set.mem_neg, neg_neg]
    simpa [inner_neg_left, inner_neg_right] using hy (-x) hx'

/-- **Polarity duality between Loewner position and John position.** An origin-symmetric convex
body `K` with `0 ∈ interior K` is in affine Loewner position if and only if its one-sided polar body
`K.polarBody hK0` is in affine John position. -/
theorem isAffineLoewnerPosition_iff_isAffineJohnPosition_polarBody (K : ConvexBody E)
    (hK0 : (0 : E) ∈ interior (K : Set E)) (hKsym : -(K : Set E) = (K : Set E)) :
    IsAffineLoewnerPosition (K : Set E) ↔ IsAffineJohnPosition (K.polarBody hK0 : Set E) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hQsym : -(K.polarBody hK0 : Set E) = (K.polarBody hK0 : Set E) := by
    rw [ConvexBody.coe_polarBody]
    exact neg_oneSidedPolar_eq_of_neg_eq hKsym
  have hball_one : closedBall (0 : E) 1 = closedBall (0 : E) (1 : ℝ)⁻¹ := by simp
  constructor
  · intro hK
    refine ⟨?_, fun S v hmaps ↦ ?_⟩
    · rw [ConvexBody.coe_polarBody, hball_one,
        ← InnerProductSpace.oneSidedPolar_closedBall one_pos]
      exact InnerProductSpace.oneSidedPolar_antitone hK.subset_closedBall
    · by_cases hS0 : S.det = 0
      · simp [hS0]
      let Se : E ≃L[ℝ] E := S.toContinuousLinearEquivOfDetNeZero hS0
      have hSsub : Se '' closedBall (0 : E) 1 ⊆ (K.polarBody hK0 : Set E) := by
        rintro _ ⟨x, hx, rfl⟩
        have hx1 : S x + v ∈ (K.polarBody hK0 : Set E) := hmaps hx
        have hnegx : -x ∈ closedBall (0 : E) 1 := by simpa using hx
        have hx2 : S (-x) + v ∈ (K.polarBody hK0 : Set E) := hmaps hnegx
        have hx2' : -S (-x) - v ∈ (K.polarBody hK0 : Set E) := by
          have : -(S (-x) + v) ∈ (K.polarBody hK0 : Set E) := by
            rwa [← hQsym, Set.mem_neg, neg_neg]
          rwa [neg_add, ← sub_eq_add_neg] at this
        have hconv := (K.polarBody hK0).convex hx1 hx2' (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have heq : (1 / 2 : ℝ) • (S x + v) + (1 / 2 : ℝ) • (-S (-x) - v) = Se x := by
          change (1 / 2 : ℝ) • (S x + v) + (1 / 2 : ℝ) • (-S (-x) - v) = S x
          rw [map_neg, neg_neg]
          module
        rwa [heq] at hconv
      have hpolar_sub : (K : Set E) ⊆
          (ContinuousLinearMap.adjoint (Se.symm : E →L[ℝ] E)) '' closedBall (0 : E) 1 := by
        rw [← K.oneSidedPolar_polarBody hK0, ← oneSidedPolar_image_linearEquiv_closedBall Se]
        exact InnerProductSpace.oneSidedPolar_antitone hSsub
      let A : E ≃L[ℝ] E :=
        (ContinuousLinearMap.adjoint (Se.symm : E →L[ℝ] E)).toContinuousLinearEquivOfDetNeZero (by
          rw [det_adjoint_clm]
          exact Se.symm.toLinearEquiv.isUnit_det'.ne_zero)
      have hdet_A : 1 ≤ |(A : E →L[ℝ] E).det| := by
        have hK_sub : (K : Set E) ⊆ (fun x ↦ A x + 0) '' closedBall (0 : E) 1 := by
          simpa [A] using hpolar_sub
        exact (isAffineLoewnerPosition_iff_continuousLinearEquiv.1 hK).2 A 0 hK_sub
      have hA_det : (A : E →L[ℝ] E).det = (S.det)⁻¹ := by
        rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero, det_adjoint_clm]
        have hcomp : ((Se.symm : E →L[ℝ] E) : E →ₗ[ℝ] E).comp
            (S : E →ₗ[ℝ] E) = LinearMap.id := by
          ext x; exact Se.symm_apply_apply x
        have hmul := congrArg LinearMap.det hcomp
        rw [LinearMap.det_comp, LinearMap.det_id] at hmul
        exact eq_inv_of_mul_eq_one_left hmul
      rw [hA_det, abs_inv] at hdet_A
      simpa using inv_le_one_of_one_le₀ hdet_A
  · intro hQ
    rw [isAffineLoewnerPosition_iff_continuousLinearEquiv]
    refine ⟨?_, fun A v hKA ↦ ?_⟩
    · rw [← K.oneSidedPolar_polarBody hK0, hball_one,
        ← InnerProductSpace.oneSidedPolar_closedBall one_pos]
      exact InnerProductSpace.oneSidedPolar_antitone hQ.closedBall_subset
    · let e : E ≃ᵃ[ℝ] E := affineEquivOfLinearEquivAdd A.toLinearEquiv v
      have hKe : (K : Set E) ⊆ e '' closedBall (0 : E) 1 := by
        intro x hx
        obtain ⟨y, hy, hyx⟩ := hKA hx
        exact ⟨y, hy, by dsimp [e]; rw [affineEquivOfLinearEquivAdd_apply]; exact hyx⟩
      have hKlin : (K : Set E) ⊆ A '' closedBall (0 : E) 1 := by
        have hlin := symmetric_subset_linear_of_subset_affine hKsym hKe
        have heq : (e.linear : E → E) = A := by ext x; rfl
        rwa [heq] at hlin
      have hQsub : (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E)) '' closedBall (0 : E) 1 ⊆
          (K.polarBody hK0 : Set E) := by
        rw [← oneSidedPolar_image_linearEquiv_closedBall A, ConvexBody.coe_polarBody]
        exact InnerProductSpace.oneSidedPolar_antitone hKlin
      have hmaps : MapsTo
          (fun x ↦ ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) x + (0 : E))
          (closedBall (0 : E) 1) (K.polarBody hK0 : Set E) := fun x hx ↦ by
        simpa using hQsub ⟨x, hx, rfl⟩
      have hdet := hQ.abs_det_le_one hmaps
      have hAsymm_det : |(ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E)).det| =
          |(A : E →L[ℝ] E).det|⁻¹ := by
        rw [det_adjoint_clm, ContinuousLinearMap.det, ContinuousLinearMap.det]
        have hcomp : ((A.symm : E →L[ℝ] E) : E →ₗ[ℝ] E).comp
            ((A : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id := by
          ext x; exact A.symm_apply_apply x
        have hmul := congrArg LinearMap.det hcomp
        rw [LinearMap.det_comp, LinearMap.det_id] at hmul
        rw [eq_inv_of_mul_eq_one_left hmul, abs_inv]
      rw [hAsymm_det] at hdet
      have hpos : 0 < |(A : E →L[ℝ] E).det| := abs_pos.2 A.toLinearEquiv.isUnit_det'.ne_zero
      have hmul' := mul_le_mul_of_nonneg_left hdet hpos.le
      rwa [mul_inv_cancel₀ hpos.ne', mul_one] at hmul'

omit [FiniteDimensional ℝ E] in
/-- Every origin-symmetric convex body `C` in a finite-dimensional real inner product space has
`0 ∈ interior C`. -/
lemma zero_mem_interior_of_neg_eq {C : Set E} (hC : IsConvexBody C) (hCsym : -C = C) :
    (0 : E) ∈ interior C := by
  obtain ⟨x, hx⟩ := hC.nonempty_interior
  have hneg : -x ∈ interior C := by
    have hmem : -x ∈ (Homeomorph.neg E) '' interior C := ⟨x, hx, rfl⟩
    rw [Homeomorph.image_interior] at hmem
    simpa [image_neg_eq_neg, hCsym] using hmem
  have hzero : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by module
  rw [← hzero]
  exact hC.convex.interior hx hneg (by norm_num) (by norm_num) (by norm_num)

/-- **Existence of symmetric Loewner position.** Every origin-symmetric full-dimensional convex
body `C` in a finite-dimensional real inner product space admits a linear bijection `T : E ≃L[ℝ] E`
placing `T '' C` into affine Loewner position. -/
theorem exists_linearEquiv_isAffineLoewnerPosition_of_neg_eq {C : Set E} (hC : IsConvexBody C)
    (hCsym : -C = C) :
    ∃ T : E ≃L[ℝ] E, IsAffineLoewnerPosition (T '' C) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hC0 : (0 : E) ∈ interior C := zero_mem_interior_of_neg_eq hC hCsym
  let Cb : ConvexBody E := hC.toConvexBody
  have hCb0 : (0 : E) ∈ interior (Cb : Set E) := hC0
  let Q : ConvexBody E := Cb.polarBody hCb0
  have hQ_int : (0 : E) ∈ interior (Q : Set E) := Cb.zero_mem_interior_polarBody hCb0
  have hQsym : -(Q : Set E) = (Q : Set E) := by
    rw [ConvexBody.coe_polarBody]
    exact neg_oneSidedPolar_eq_of_neg_eq hCsym
  obtain ⟨S, hS⟩ := exists_isJohnEllipsoid Q.isCompact ⟨0, hQ_int⟩
  let negIso : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hnegQ : negIso '' (Q : Set E) = (Q : Set E) := by
    simpa [negIso, image_neg_eq_neg] using hQsym
  have hSneg : negIso '' S = S := by
    have h1 : IsJohnEllipsoid (Q : Set E) (negIso '' S) := by
      simpa only [hnegQ] using hS.image_linearIsometryEquiv negIso
    exact h1.eq_of_isJohnEllipsoid Q.convex hS
  obtain ⟨A, c, hSA⟩ := isEllipsoid_iff_exists_linearEquiv_add.1 hS.isEllipsoid
  have hc_zero : c = 0 := by
    have hnegSA : (fun x ↦ (A.trans negIso.toLinearEquiv) x + (-c)) '' closedBall (0 : E) 1 =
        (fun x ↦ A x + c) '' closedBall (0 : E) 1 := by
      calc (fun x ↦ (A.trans negIso.toLinearEquiv) x + (-c)) '' closedBall (0 : E) 1
          = negIso '' ((fun x ↦ A x + c) '' closedBall (0 : E) 1) := by
            ext y
            simp only [mem_image, LinearEquiv.trans_apply,
              LinearIsometryEquiv.coe_toLinearEquiv]
            exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨A x + c, ⟨x, hx, rfl⟩, by
                rw [← hxy]; change -(A x + c) = -(A x) + -c; abel⟩,
              fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, by
                rw [← hxy]; change -(A x) + -c = -(A x + c); abel⟩⟩
        _ = negIso '' S := by rw [← hSA]
        _ = S := hSneg
        _ = (fun x ↦ A x + c) '' closedBall (0 : E) 1 := hSA
    have hceq := IsEllipsoid.center_unique hnegSA
    have h2c : (2 : ℝ) • c = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 hceq.symm
    exact (smul_eq_zero.1 h2c).resolve_left (by norm_num)
  have hSlin : S = A '' closedBall (0 : E) 1 := by simpa [hc_zero] using hSA
  let Ae : E ≃L[ℝ] E := A.toContinuousLinearEquiv
  have hJohnQ : IsAffineJohnPosition (Ae.symm '' (Q : Set E)) := by
    rw [← isJohnEllipsoid_closedBall_one_iff]
    have hAe_ball : Ae.symm '' S = closedBall (0 : E) 1 := by
      rw [hSlin, ← image_comp]
      ext y; simp [Ae]
    simpa [hAe_ball] using hS.image_affineEquiv Ae.symm.toAffineEquiv
  let T : E ≃L[ℝ] E :=
    (ContinuousLinearMap.adjoint (Ae : E →L[ℝ] E)).toContinuousLinearEquivOfDetNeZero (by
      rw [det_adjoint_clm]
      exact Ae.toLinearEquiv.isUnit_det'.ne_zero)
  refine ⟨T, ?_⟩
  let TC : ConvexBody E := (hC.image_affineEquiv T.toAffineEquiv).toConvexBody
  have hTC_sym : -(TC : Set E) = (TC : Set E) := by
    change -(T '' C) = T '' C
    ext y; simp only [Set.mem_neg, mem_image]
    constructor
    · rintro ⟨x, hx, hxy⟩
      refine ⟨-x, by rwa [← hCsym, Set.mem_neg, neg_neg], ?_⟩
      rw [map_neg, hxy, neg_neg]
    · rintro ⟨x, hx, hxy⟩
      refine ⟨-x, by rwa [← hCsym, Set.mem_neg, neg_neg], ?_⟩
      rw [map_neg, ← hxy]
  have hTC0 : (0 : E) ∈ interior (TC : Set E) :=
    zero_mem_interior_of_neg_eq (hC.image_affineEquiv T.toAffineEquiv) hTC_sym
  change IsAffineLoewnerPosition (TC : Set E)
  rw [isAffineLoewnerPosition_iff_isAffineJohnPosition_polarBody TC hTC0 hTC_sym]
  have hpolar_eq : (TC.polarBody hTC0 : Set E) = Ae.symm '' (Q : Set E) := by
    ext y
    rw [ConvexBody.coe_polarBody, InnerProductSpace.mem_oneSidedPolar]
    change (∀ z ∈ T '' C, ⟪z, y⟫_ℝ ≤ 1) ↔ y ∈ Ae.symm '' (Q : Set E)
    have hadj : ∀ x : E, ⟪T x, y⟫_ℝ = ⟪x, Ae y⟫_ℝ := fun x ↦ by
      change ⟪ContinuousLinearMap.adjoint (Ae : E →L[ℝ] E) x, y⟫_ℝ = ⟪x, (Ae : E →L[ℝ] E) y⟫_ℝ
      exact ContinuousLinearMap.adjoint_inner_left (Ae : E →L[ℝ] E) y x
    simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hadj]
    constructor
    · intro hy
      refine ⟨Ae y, ?_, Ae.symm_apply_apply y⟩
      rw [ConvexBody.coe_polarBody, InnerProductSpace.mem_oneSidedPolar]
      exact fun x hx ↦ hy x hx
    · rintro ⟨q, hq, rfl⟩ x hx
      rw [Ae.apply_symm_apply]
      rw [ConvexBody.coe_polarBody, InnerProductSpace.mem_oneSidedPolar] at hq
      exact hq x hx
  rwa [hpolar_eq]

/-- **Difference-body Loewner normalization.** Every full-dimensional convex body `K` in a
finite-dimensional real inner product space admits a linear bijection `T : E ≃L[ℝ] E` such that
`T '' K - T '' K` is in affine Loewner position. -/
theorem exists_linearEquiv_isAffineLoewnerPosition_sub_self {K : Set E} (hK : IsConvexBody K) :
    ∃ T : E ≃L[ℝ] E, IsAffineLoewnerPosition (T '' K - T '' K) := by
  have hdiff : IsConvexBody (K - K) := hK.differenceBody
  have hsym : -(K - K) = K - K := by
    ext z; simp only [Set.mem_neg, Set.mem_sub]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by rw [← neg_neg z, ← h]; abel⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by rw [← h]; abel⟩⟩
  obtain ⟨T, hT⟩ := exists_linearEquiv_isAffineLoewnerPosition_of_neg_eq hdiff hsym
  have himg : T '' (K - K) = T '' K - T '' K := by
    ext z; simp only [mem_image, Set.mem_sub]
    exact ⟨fun ⟨_, ⟨a, ha, b, hb, h1⟩, h2⟩ ↦
        ⟨T a, ⟨a, ha, rfl⟩, T b, ⟨b, hb, rfl⟩, by rw [← h2, ← h1, map_sub]⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩ ↦
        ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by rw [← h, map_sub]⟩⟩
  exact ⟨T, himg ▸ hT⟩

end PolarityDuality

/-! ### Keith Ball's contact-point decomposition in symmetric Loewner position -/

section BallDecomposition

private lemma card_upperTri {n : ℕ} :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) / 2 := by
  rw [Fintype.card_subtype]
  have hsum : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)).card =
      ∑ i : Fin n, (n - i.val) := by
    rw [show Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2) =
        Finset.univ.biUnion (fun i : Fin n ↦
          (Finset.univ.filter (fun j : Fin n ↦ i ≤ j)).image (fun j ↦ (i, j))) by
      ext ⟨a, b⟩; simp]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by simpa using h)]
      have hfin : (Finset.univ.filter (fun j : Fin n ↦ i ≤ j)).card = n - i.val := by
        have himg : Finset.univ.filter (fun j : Fin n ↦ i ≤ j) =
            (Finset.Ico i.val n).attach.image (fun k ↦ ⟨k.1, (Finset.mem_Ico.1 k.2).2⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
          exact ⟨fun hij ↦ ⟨j.val, ⟨hij, j.isLt⟩, rfl⟩,
            fun ⟨k, ⟨hk1, hk2⟩, hkj⟩ ↦ by subst hkj; exact hk1⟩
        rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
          simpa using congrArg Fin.val h)), Finset.card_attach, Nat.card_Ico]
      exact hfin
    · intro i _ j _ hij
      simp only [Function.onFun, Finset.disjoint_left]
      rintro ⟨a, b⟩ ha hb
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rcases ha with ⟨_, _, ha⟩
      rcases hb with ⟨_, _, hb⟩
      exact hij ((congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm)
  rw [hsum]
  clear hsum
  have h2 : 2 * ∑ i : Fin n, (n - i.val) = n * (n + 1) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, tsub_zero, Fin.val_succ]
      have hshift : ∑ i : Fin m, (m + 1 - (i.val + 1)) = ∑ i : Fin m, (m - i.val) :=
        Finset.sum_congr rfl fun i _ ↦ by omega
      rw [hshift, mul_add, ih]
      ring
  rw [← h2]
  exact (Nat.mul_div_cancel_left _ (by norm_num)).symm

/-- **Keith Ball's contact-point decomposition** for symmetric Loewner position:
if `C ⊆ E` (`dim E = n ≥ 1`) is an origin-symmetric convex body in affine Loewner position, then
there exist `m = n * (n + 1) / 2` points `u i ∈ C ∩ sphere 0 1` and nonnegative weights
`lam i ≥ 0` summing to `n` such that `∑ i, lam i • rankOne ℝ (u i) (u i) = id`. -/
theorem exists_loewner_decomposition {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {C : Set E} (hC : IsConvexBody C) (hCsym : -C = C)
    (hCLoewner : IsAffineLoewnerPosition C) :
    ∃ (u : Fin (finrank ℝ E * (finrank ℝ E + 1) / 2) → E)
      (lam : Fin (finrank ℝ E * (finrank ℝ E + 1) / 2) → ℝ),
      (∀ i, u i ∈ C ∩ sphere (0 : E) 1) ∧
      (∀ i, 0 ≤ lam i) ∧
      ∑ i, lam i = finrank ℝ E ∧
      ∑ i, lam i • InnerProductSpace.rankOne ℝ (u i) (u i) = ContinuousLinearMap.id ℝ E := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set n := finrank ℝ E
  have hn : 0 < n := finrank_pos
  set m := n * (n + 1) / 2
  have hC0 : (0 : E) ∈ interior C := zero_mem_interior_of_neg_eq hC hCsym
  let Cb : ConvexBody E := hC.toConvexBody
  let Q : ConvexBody E := Cb.polarBody hC0
  have hQ_john : IsAffineJohnPosition (Q : Set E) :=
    (isAffineLoewnerPosition_iff_isAffineJohnPosition_polarBody Cb hC0 hCsym).1 hCLoewner
  have hcontact_eq : johnContactSet (Q : Set E) = C ∩ sphere (0 : E) 1 := by
    ext u
    rw [mem_johnContactSet_iff, mem_inter_iff, mem_sphere_zero_iff_norm, and_comm]
    refine and_congr_left fun _ ↦ ?_
    change (∀ y ∈ (Q : Set E), ⟪y, u⟫_ℝ ≤ 1) ↔ u ∈ (Cb : Set E)
    rw [← InnerProductSpace.mem_oneSidedPolar, Cb.oneSidedPolar_polarBody hC0]
  obtain ⟨k, w, c, hw, hc, hcsum, hid, -⟩ :=
    hQ_john.exists_sum_rankOne_eq_id_and_sum_eq_zero Q.convex Q.isCompact
  have hwC : ∀ j, w j ∈ C ∩ sphere (0 : E) 1 := fun j ↦ hcontact_eq ▸ hw j
  let ι := {p : Fin n × Fin n // p.1 ≤ p.2}
  have hι : Fintype.card ι = m := card_upperTri
  let b := stdOrthonormalBasis ℝ E
  let M : E → (ι → ℝ) := fun x p ↦ ⟪b p.1.1, x⟫_ℝ * ⟪x, b p.1.2⟫_ℝ
  let I₀ : ι → ℝ := fun p ↦ if p.1.1 = p.1.2 then 1 else 0
  have hM_sum : (n : ℝ)⁻¹ • I₀ ∈ convexHull ℝ (M '' (C ∩ sphere (0 : E) 1)) := by
    have hweight_sum : ∑ j : Fin k, (n : ℝ)⁻¹ * c j = 1 := by
      rw [← Finset.mul_sum, hcsum, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne')]
    have hsum_eq : ∑ j : Fin k, ((n : ℝ)⁻¹ * c j) • M (w j) = (n : ℝ)⁻¹ • I₀ := by
      ext p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hid_entry := congrArg (fun A : E →L[ℝ] E ↦ ⟪b p.1.1, A (b p.1.2)⟫_ℝ) hid
      simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply, ContinuousLinearMap.id_apply,
        inner_sum, inner_smul_right, b.inner_eq_ite] at hid_entry
      calc ∑ j : Fin k, (n : ℝ)⁻¹ * c j * (⟪b p.1.1, w j⟫_ℝ * ⟪w j, b p.1.2⟫_ℝ)
          = (n : ℝ)⁻¹ * ∑ j : Fin k, c j * (⟪w j, b p.1.2⟫_ℝ * ⟪b p.1.1, w j⟫_ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (n : ℝ)⁻¹ * (if p.1.1 = p.1.2 then 1 else 0) := by rw [← hid_entry]
    rw [← hsum_eq]
    exact (convex_convexHull ℝ _).sum_mem
      (fun j _ ↦ mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (hc j).le)
      hweight_sum (fun j _ ↦ subset_convexHull ℝ _ ⟨w j, hwC j, rfl⟩)
  obtain ⟨κ, _, z, α, hzs, hz_ind, hα_pos, hα_sum, hz_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hM_sum
  choose u₀ hu₀ hMu₀ using fun j ↦ hzs (mem_range_self j)
  let tr : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ ∑ i : Fin n, A ⟨(i, i), le_rfl⟩
      map_add' := fun A B ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r A ↦ by simp [Finset.mul_sum] }
  have htr_surj : Function.Surjective tr := fun r ↦ by
    refine ⟨fun p ↦ if p.1 = (⟨0, hn⟩, ⟨0, hn⟩) then r else 0, ?_⟩
    change ∑ i : Fin n, (if (i, i) = (⟨0, hn⟩, ⟨0, hn⟩) then r else 0) = r
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro i _ hi
      simp [Prod.ext_iff, hi]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hker_dim : finrank ℝ (LinearMap.ker tr) + 1 = m := by
    have h := LinearMap.finrank_range_add_finrank_ker tr
    rw [LinearMap.range_eq_top.2 htr_surj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, hι] at h
    omega
  have htr_z (j : κ) : tr (z j) = 1 := by
    rw [← hMu₀ j]
    have hnorm1 : ‖u₀ j‖ = 1 := mem_sphere_zero_iff_norm.1 (hu₀ j).2
    have hnorm_sq : ∑ i : Fin n, ‖b.repr (u₀ j) i‖ ^ 2 = 1 := by
      have h1 : ‖b.repr (u₀ j)‖ ^ 2 = ‖u₀ j‖ ^ 2 := by rw [b.repr.norm_map]
      rw [hnorm1, one_pow, EuclideanSpace.norm_sq_eq] at h1
      exact h1
    calc tr (M (u₀ j)) = ∑ i : Fin n, ⟪b i, u₀ j⟫_ℝ * ⟪u₀ j, b i⟫_ℝ := rfl
      _ = ∑ i : Fin n, ‖b.repr (u₀ j) i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs, real_inner_comm (u₀ j) (b i), sq]
      _ = 1 := hnorm_sq
  have hspan_le : vectorSpan ℝ (Set.range z) ≤ LinearMap.ker tr := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨j₁, rfl⟩, _, ⟨j₂, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change tr (z j₁ - z j₂) = 0
    rw [map_sub, htr_z j₁, htr_z j₂, sub_self]
  have hcard : Fintype.card κ ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact hz_ind.card_le_finrank_succ.trans
      ((Nat.add_le_add_right (Submodule.finrank_mono hspan_le) 1).trans_eq hker_dim)
  obtain ⟨j₀⟩ : Nonempty κ := by
    by_contra h
    simp [not_nonempty_iff.1 h] at hα_sum
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  let u : Fin m → E := Function.extend g u₀ (fun _ ↦ u₀ j₀)
  let lam : Fin m → ℝ := fun i ↦ n * Function.extend g α 0 i
  refine ⟨u, lam, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · dsimp only [u]
    by_cases hi : ∃ j, g j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [g.injective.extend_apply]
      exact hu₀ j
    · rw [Function.extend_apply' _ _ _ hi]
      exact hu₀ j₀
  · dsimp only [lam]
    by_cases hi : ∃ j, g j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [g.injective.extend_apply]
      exact mul_nonneg (Nat.cast_nonneg n) (hα_pos j).le
    · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, mul_zero]
  · simp only [lam, ← Finset.mul_sum]
    have hsum_ext : ∑ i : Fin m, Function.extend g α 0 i = ∑ j : κ, α j := by
      exact (Fintype.sum_of_injective g g.injective α (Function.extend g α 0)
        (fun i hi ↦ Function.extend_apply' α (0 : Fin m → ℝ) i hi)
        fun j ↦ (g.injective.extend_apply α 0 j).symm).symm
    rw [hsum_ext, hα_sum, mul_one]
  · apply ContinuousLinearMap.coe_injective
    refine b.toBasis.ext fun l ↦ ext_inner_left_basis b.toBasis fun k' ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, _root_.sum_apply,
      _root_.smul_apply, rankOne_apply, ContinuousLinearMap.id_apply, inner_sum, inner_smul_right,
      b.inner_eq_ite]
    have hsum_lam : ∑ i : Fin m, lam i * (⟪b k', u i⟫_ℝ * ⟪u i, b l⟫_ℝ) =
        (n : ℝ) * ∑ j : κ, α j * (⟪b k', u₀ j⟫_ℝ * ⟪u₀ j, b l⟫_ℝ) := by
      have hterm (i : Fin m) : lam i * (⟪b k', u i⟫_ℝ * ⟪u i, b l⟫_ℝ) =
          (n : ℝ) * (Function.extend g α 0 i * (⟪b k', u i⟫_ℝ * ⟪u i, b l⟫_ℝ)) := by
        dsimp [lam]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      exact (Fintype.sum_of_injective g g.injective
        (fun j ↦ α j * (⟪b k', u₀ j⟫_ℝ * ⟪u₀ j, b l⟫_ℝ))
        (fun i ↦ Function.extend g α 0 i * (⟪b k', u i⟫_ℝ * ⟪u i, b l⟫_ℝ))
        (fun i hi ↦ by simp [Function.extend_apply' _ _ _ hi])
        fun j ↦ by simp [u, g.injective.extend_apply]).symm
    have hentry : ∀ a₁ a₂ : Fin n,
        ∑ j : κ, α j * (⟪b a₁, u₀ j⟫_ℝ * ⟪u₀ j, b a₂⟫_ℝ) =
          (n : ℝ)⁻¹ * (if a₁ = a₂ then 1 else 0) := by
      intro a₁ a₂
      rcases le_or_gt a₁ a₂ with ha | ha
      · let p : ι := ⟨(a₁, a₂), ha⟩
        have hp := congrFun hz_eq p
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hMu₀, I₀] at hp
        exact hp
      · let p : ι := ⟨(a₂, a₁), ha.le⟩
        have hp := congrFun hz_eq p
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hMu₀, I₀] at hp
        have hne : a₁ ≠ a₂ := ha.ne'
        have hne' : a₂ ≠ a₁ := ha.ne
        simp only [p, hne, hne', ↓reduceIte, mul_zero] at hp ⊢
        rw [← hp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [M]
        rw [← real_inner_comm (b a₁) (u₀ j), ← real_inner_comm (u₀ j) (b a₂),
          mul_comm (⟪u₀ j, b a₁⟫_ℝ)]
    calc ∑ i : Fin m, lam i * (⟪u i, b l⟫_ℝ * ⟪b k', u i⟫_ℝ)
        = ∑ i : Fin m, lam i * (⟪b k', u i⟫_ℝ * ⟪u i, b l⟫_ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (n : ℝ) * ∑ j : κ, α j * (⟪b k', u₀ j⟫_ℝ * ⟪u₀ j, b l⟫_ℝ) := hsum_lam
      _ = (n : ℝ) * ((n : ℝ)⁻¹ * (if k' = l then 1 else 0)) := by rw [hentry k' l]
      _ = if k' = l then 1 else 0 := mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne') _

/-- **Matrix-outer-product form** of Ball's decomposition in `EuclideanSpace ℝ (Fin n)`:
`∑ i, lam i • Matrix.vecMulVec (u i).ofLp (u i).ofLp = 1`. -/
theorem exists_loewner_decomposition_matrix {n : ℕ} [NeZero n]
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsConvexBody C) (hCsym : -C = C)
    (hCLoewner : IsAffineLoewnerPosition C) :
    ∃ (u : Fin (n * (n + 1) / 2) → EuclideanSpace ℝ (Fin n))
      (lam : Fin (n * (n + 1) / 2) → ℝ),
      (∀ i, u i ∈ C ∩ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
      (∀ i, 0 ≤ lam i) ∧
      ∑ i, lam i = n ∧
      ∑ i, lam i • Matrix.vecMulVec (u i).ofLp (u i).ofLp = 1 := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  obtain ⟨u', lam', hu', hlam', hsum', hid'⟩ :=
    exists_loewner_decomposition hC hCsym hCLoewner
  let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)) *
      (finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1) / 2) ≃ Fin (n * (n + 1) / 2) :=
    finCongr (by rw [hfin])
  refine ⟨u' ∘ e.symm, lam' ∘ e.symm, fun i ↦ hu' (e.symm i), fun i ↦ hlam' (e.symm i), ?_, ?_⟩
  · simpa [Function.comp_apply, e.symm.sum_comp, hfin] using hsum'
  · ext a b
    have hEntry := congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
      ⟪EuclideanSpace.single a 1, A (EuclideanSpace.single b 1)⟫_ℝ) hid'
    simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply, ContinuousLinearMap.id_apply,
      inner_sum, inner_smul_right, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] at hEntry
    have hlhs : (∑ i : Fin (n * (n + 1) / 2),
        (lam' ∘ e.symm) i •
          Matrix.vecMulVec ((u' ∘ e.symm) i).ofLp ((u' ∘ e.symm) i).ofLp) a b =
        ∑ i, lam' i * (u' i b * u' i a) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        Function.comp_apply]
      rw [e.symm.sum_comp (fun j ↦ lam' j * ((u' j).ofLp a * (u' j).ofLp b))]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlhs, hEntry, Matrix.one_apply, PiLp.single_apply]
    by_cases hab : a = b <;> simp [hab, eq_comm]

/-- **Three-dimensional contact decomposition** (Ball / Aliev Proposition 1.1):
if `C ⊆ EuclideanSpace ℝ (Fin 3)` is an origin-symmetric convex body in affine Loewner position,
there exist `6` points `u i ∈ C ∩ sphere 0 1` and nonnegative weights `lam i ≥ 0` summing to `3`
with `∑ i, lam i • Matrix.vecMulVec (u i).ofLp (u i).ofLp = 1`. -/
theorem exists_loewner_decomposition_three {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsConvexBody C) (hCsym : -C = C) (hCLoewner : IsAffineLoewnerPosition C) :
    ∃ (u : Fin 6 → EuclideanSpace ℝ (Fin 3)) (lam : Fin 6 → ℝ),
      (∀ i, u i ∈ C ∩ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (∀ i, 0 ≤ lam i) ∧
      ∑ i, lam i = 3 ∧
      ∑ i, lam i • Matrix.vecMulVec (u i).ofLp (u i).ofLp = 1 := by
  simpa using exists_loewner_decomposition_matrix hC hCsym hCLoewner

/-- If `K` is a full-dimensional convex body in a nontrivial finite-dimensional real inner product
space and `K - K` is in affine Loewner position, then `Metric.diam K = 1`. -/
theorem diam_eq_one_of_isAffineLoewnerPosition_sub_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {K : Set E}
    (hK : IsConvexBody K) (hKL : IsAffineLoewnerPosition (K - K)) :
    Metric.diam K = 1 := by
  have hdiff : IsConvexBody (K - K) := hK.differenceBody
  have hsym : -(K - K) = K - K := by
    ext z; simp only [Set.mem_neg, Set.mem_sub]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by rw [← neg_neg z, ← h]; abel⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by rw [← h]; abel⟩⟩
  obtain ⟨u, _, hu, _, _, _⟩ := exists_loewner_decomposition hdiff hsym hKL
  have hm : 0 < finrank ℝ E * (finrank ℝ E + 1) / 2 := by
    have hn : 0 < finrank ℝ E := finrank_pos
    have hge : 2 ≤ finrank ℝ E * (finrank ℝ E + 1) := by nlinarith
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := (hu ⟨0, hm⟩).1
  have hnorm1 : dist x y = 1 := by
    have hxy' : x - y = u ⟨0, hm⟩ := hxy
    rw [dist_eq_norm, hxy']
    exact mem_sphere_zero_iff_norm.1 (hu ⟨0, hm⟩).2
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun a ha b hb ↦ ?_
    rw [dist_eq_norm]
    exact mem_closedBall_zero_iff.1 (hKL.subset_closedBall (sub_mem_sub ha hb))
  · exact hnorm1 ▸ Metric.dist_le_diam_of_mem hK.isBounded hx hy

end BallDecomposition

end Convex
