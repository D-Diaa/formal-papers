module

public import PaperLib.Analysis.Kakeya.BasicExt

import PaperLib.Geometry.Convex.NonSymmetricJohn
import Mathlib.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.Convex.Measure

/-!
# Direction-Separated Convex Packing and Transverse Tube Intersections

This module establishes two foundational geometric estimates for `MeasureTheory.EuclideanTube` in
$\mathbb{R}^n$:

1. **Direction-separated convex packing density**: every finite family of unit-length $\delta$-tubes
   with projectively $\delta$-separated directions (`δ ≤ Metric.dirSine T₁.dir T₂.dir` for distinct
   tubes) has `MeasureTheory.maxConvexDensity` bounded by a dimension-dependent constant
   `MeasureTheory.dirSeparatedConvexConst n`. Consequently,
   `MeasureTheory.HasConvexWolffKakeyaAt n` implies `MeasureTheory.KakeyaVolumeConjectureAt n`.
2. **Transverse tube intersection volumes**: upper bound `MeasureTheory.volume_real_inter_tube_le`
   and concentric lower bound `MeasureTheory.le_volume_real_inter_tube_same_center` on the volume
   of the intersection of two $\delta$-tubes in terms of `Metric.dirSine`.

## Main declarations

- `MeasureTheory.dirSeparatedConvexConst`, `MeasureTheory.dirSeparatedConvexConst_def`,
  `MeasureTheory.dirSeparatedConvexConst_pos`.
- `MeasureTheory.maxConvexDensity_le_of_pairwise_dirSine`,
  `MeasureTheory.typicalMultiplicity_le_of_pairwise_dirSine_of_convexWolff`,
  `MeasureTheory.kakeyaVolumeConjectureAt_of_hasConvexWolffKakeyaAt`.
- `MeasureTheory.volume_real_inter_tube_le`,
  `MeasureTheory.le_volume_real_inter_tube_same_center`.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace MeasureTheory

/-! ### 1. Direction-separated tubes have bounded convex packing density -/

section DirSeparatedConvexDensity

/-- Dimension-dependent constant bounding `MeasureTheory.maxConvexDensity` for families of
projectively `δ`-separated unit-length `δ`-tubes in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def dirSeparatedConvexConst (n : ℕ) : ℝ :=
  max 1 (2 * (n : ℝ) ^ 2 * √(n : ℝ) * (12 * (n : ℝ) * ((n : ℝ) + 1)) ^ (n - 1) *
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))

/-- Definitional unfolding of `MeasureTheory.dirSeparatedConvexConst`. -/
lemma dirSeparatedConvexConst_def (n : ℕ) :
    dirSeparatedConvexConst n =
      max 1 (2 * (n : ℝ) ^ 2 * √(n : ℝ) * (12 * (n : ℝ) * ((n : ℝ) + 1)) ^ (n - 1) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := rfl

/-- `MeasureTheory.dirSeparatedConvexConst n` is strictly positive for every `n : ℕ`. -/
theorem dirSeparatedConvexConst_pos (n : ℕ) : 0 < dirSeparatedConvexConst n :=
  zero_lt_one.trans_le (le_max_left _ _)

private lemma volume_real_closedBall_one_pos (d : ℕ) :
    0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume 0 zero_lt_one).ne'
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top.ne

/-- The closed ball of radius `δ / 2` centered at `T.center` is contained in any unit-length
`δ`-tube `T` when `δ ≤ 1`. -/
lemma closedBall_half_subset_tube {n : ℕ} {T : EuclideanTube n} {δ : ℝ}
    (hR : T.radius = δ) (hL : T.length = 1) (hδ1 : δ ≤ 1) :
    closedBall T.center (δ / 2) ⊆ T.toSet := fun x hx ↦ by
  have hδ : 0 < δ := hR ▸ T.radius_pos
  rw [mem_closedBall, dist_eq_norm] at hx; rw [EuclideanTube.mem_toSet_iff, hR, hL]
  have hcs := abs_real_inner_le_norm (x - T.center) T.dir; rw [T.norm_dir, mul_one] at hcs
  exact ⟨(norm_orthReject_le T.norm_dir _).trans (hx.trans (by linarith)),
    hcs.trans (hx.trans (by linarith))⟩

private lemma measureReal_image_affineEquiv_euclid {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    volume.real (e '' s) = |LinearMap.det e.linear.toLinearMap| * volume.real s := by
  have hpt (x : EuclideanSpace ℝ (Fin n)) : e x = e.linear x + e 0 := by
    simpa [vadd_eq_add, add_comm] using e.map_vadd (0 : EuclideanSpace ℝ (Fin n)) x
  have himg : e '' s = (fun y ↦ -(e 0) + y) ⁻¹' ((e.linear : _ →ₗ[ℝ] _) '' s) := by
    ext y; simp only [mem_image, mem_preimage, LinearEquiv.coe_coe]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, hpt x]; abel⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by rw [hpt x, hxy]; abel⟩⟩
  have hm : volume (e '' s) = ENNReal.ofReal |LinearMap.det e.linear.toLinearMap| * volume s := by
    rw [himg, measure_preimage_add, Measure.addHaar_image_linearMap]
  simp [Measure.real, hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma interior_axisBox_coord_lt {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ interior (EuclideanBox.axisBox c w hw).toSet) (i : Fin n) : |x i - c i| < w i := by
  obtain ⟨ε, hε, hball⟩ := isOpen_iff.mp isOpen_interior x hx
  have he : ‖(ε / 2) • EuclideanSpace.single i (1 : ℝ)‖ = ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (half_pos hε).le,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i, mul_one]
  have hy := (EuclideanBox.mem_toSet_axisBox_iff.mp <| interior_subset <| hball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, he]; linarith) i
  have hz := (EuclideanBox.mem_toSet_axisBox_iff.mp <| interior_subset <| hball <| by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, he]; linarith) i
  simp only [EuclideanSpace.single, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, mul_one, ↓reduceIte] at hy hz
  rcases le_total 0 (x i - c i) with ha | ha
  · rw [abs_of_nonneg ha]; rw [abs_of_nonneg (by linarith)] at hy; linarith
  · rw [abs_of_nonpos ha]; rw [abs_of_nonpos (by linarith)] at hz; linarith

private lemma norm_sub_le_sqrt_succ_mul_drop_coord {n : ℕ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {j : Fin n}
    {v₁ v₂ : EuclideanSpace ℝ (Fin n)} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (hj₁ : 1 / √(n : ℝ) ≤ ⟪v₁, b j⟫_ℝ) (hj₂ : 1 / √(n : ℝ) ≤ ⟪v₂, b j⟫_ℝ) (hn : 1 ≤ n) :
    ‖v₁ - v₂‖ ≤
      √((n : ℝ) + 1) * √(∑ i ∈ Finset.univ.erase j, (⟪v₁, b i⟫_ℝ - ⟪v₂, b i⟫_ℝ) ^ 2) := by
  set S := Finset.univ.erase j; set x : Fin n → ℝ := fun i ↦ ⟪v₁, b i⟫_ℝ
  set y : Fin n → ℝ := fun i ↦ ⟪v₂, b i⟫_ℝ; set D := ∑ i ∈ S, (x i - y i) ^ 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx1 : ∑ i : Fin n, x i ^ 2 = 1 := by simpa [hv₁] using b.sum_sq_inner_left v₁
  have hy1 : ∑ i : Fin n, y i ^ 2 = 1 := by simpa [hv₂] using b.sum_sq_inner_left v₂
  have hxy_norm : ‖v₁ - v₂‖ ^ 2 = ∑ i : Fin n, (x i - y i) ^ 2 := by
    rw [← b.sum_sq_inner_left (v₁ - v₂)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [x, y, inner_sub_left]
  have hdiff : x j ^ 2 - y j ^ 2 = -∑ i ∈ S, (x i - y i) * (x i + y i) := by
    have hxs := Finset.add_sum_erase Finset.univ (fun i ↦ x i ^ 2) (Finset.mem_univ j)
    have hys := Finset.add_sum_erase Finset.univ (fun i ↦ y i ^ 2) (Finset.mem_univ j)
    rw [← Finset.sum_neg_distrib]
    exact (show x j ^ 2 - y j ^ 2 = ∑ i ∈ S, (y i ^ 2 - x i ^ 2) by
      rw [Finset.sum_sub_distrib]; linarith).trans (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hsum_add : ∑ i ∈ S, (x i + y i) ^ 2 ≤ 4 := by
    calc ∑ i ∈ S, (x i + y i) ^ 2 ≤ ∑ i ∈ S, (2 * x i ^ 2 + 2 * y i ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (x i - y i)]
      _ ≤ ∑ i : Fin n, (2 * x i ^ 2 + 2 * y i ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity
      _ = 4 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx1, hy1]; norm_num
  have hj_sq : 4 / (n : ℝ) ≤ (x j + y j) ^ 2 := by
    rw [← show (2 / √(n : ℝ)) ^ 2 = 4 / (n : ℝ) by rw [div_pow, Real.sq_sqrt hn_pos.le]; norm_num]
    exact pow_le_pow_left₀ (by positivity)
      ((show 2 / √(n : ℝ) = 1 / √(n : ℝ) + 1 / √(n : ℝ) by ring) ▸ add_le_add hj₁ hj₂) 2
  have hcs : (x j ^ 2 - y j ^ 2) ^ 2 ≤ D * ∑ i ∈ S, (x i + y i) ^ 2 := by
    rw [hdiff, neg_sq]; exact Finset.sum_mul_sq_le_sq_mul_sq S _ _
  have hsq_j : (x j - y j) ^ 2 * (4 / (n : ℝ)) ≤ 4 * D :=
    calc _ ≤ (x j - y j) ^ 2 * (x j + y j) ^ 2 := mul_le_mul_of_nonneg_left hj_sq (sq_nonneg _)
      _ = (x j ^ 2 - y j ^ 2) ^ 2 := by ring
      _ ≤ 4 * D := (hcs.trans (mul_le_mul_of_nonneg_left hsum_add
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans_eq (mul_comm _ _)
  have hj_le : (x j - y j) ^ 2 ≤ (n : ℝ) * D :=
    le_of_mul_le_mul_right (hsq_j.trans_eq (by field_simp)) (by positivity)
  have htotal : ‖v₁ - v₂‖ ^ 2 ≤ ((n : ℝ) + 1) * D := by
    rw [hxy_norm, ← Finset.add_sum_erase Finset.univ (fun i ↦ (x i - y i) ^ 2) (Finset.mem_univ j)]
    linarith
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt htotal).trans_eq (Real.sqrt_mul (by positivity) D))

private lemma max_abs_inner_ge_inv_sqrt {n : ℕ} (hn : 1 ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ∃ j : Fin n, 1 / √(n : ℝ) ≤ |⟪v, b j⟫_ℝ| := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun i ↦ |⟪v, b i⟫_ℝ|)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
  have hle : (1 : ℝ) ≤ (n : ℝ) * |⟪v, b j⟫_ℝ| ^ 2 := by
    rw [show (1 : ℝ) = ∑ i : Fin n, |⟪v, b i⟫_ℝ| ^ 2 by
      simpa [hv, sq_abs] using (b.sum_sq_inner_left v).symm]
    exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hj i (Finset.mem_univ i)) 2)
      |>.trans_eq (by simp)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨j, ?_⟩
  rw [← Real.sqrt_sq (abs_nonneg ⟪v, b j⟫_ℝ), div_le_iff₀ (Real.sqrt_pos.mpr hn_pos),
    mul_comm, ← Real.sqrt_mul hn_pos.le, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hle

private lemma gram_norm_sq_eq_sum_singularValues {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖A x‖ ^ 2 = ∑ i : Fin n, (A.singularValues i *
      ⟪A.isSymmetric_adjoint_comp_self.eigenvectorBasis
        finrank_euclideanSpace_fin i, x⟫_ℝ) ^ 2 := by
  let hG := A.isSymmetric_adjoint_comp_self
  let b := hG.eigenvectorBasis finrank_euclideanSpace_fin
  have hGx : (LinearMap.adjoint A ∘ₗ A) x =
      ∑ j : Fin n, (A.singularValues j ^ 2 * ⟪b j, x⟫_ℝ) • b j := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hG.apply_eigenvectorBasis finrank_euclideanSpace_fin j,
      ← A.sq_singularValues_fin finrank_euclideanSpace_fin j, RCLike.ofReal_real_eq_id, id_eq,
      smul_smul, mul_comm]
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
    hGx, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, real_inner_comm x (b j)]; ring

private lemma pack_tubes_fixed_coord_le {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (σ : Fin n → ℝ)
    (hσ_pos : ∀ i : Fin n, 0 < σ i) (hσ_le : ∀ i : Fin n, σ i ≤ 4 * (n : ℝ) / δ) (j : Fin n)
    (𝕋_j : Finset (EuclideanTube n)) (hT_ge : ∀ T ∈ 𝕋_j, 1 / √(n : ℝ) ≤ |⟪T.dir, b j⟫_ℝ|)
    (hT_coord : ∀ T ∈ 𝕋_j, ∀ i : Fin n, σ i * |⟪T.dir, b i⟫_ℝ| ≤ 2 * (n : ℝ))
    (hsep : (𝕋_j : Set (EuclideanTube n)).Pairwise (fun T₁ T₂ ↦ δ ≤ dirSine T₁.dir T₂.dir)) :
    ((𝕋_j.card : ℝ) * (∏ i ∈ Finset.univ.erase j, σ i) * δ ^ (n - 1)) ≤
      (12 * (n : ℝ) * ((n : ℝ) + 1)) ^ (n - 1) := by
  classical
  let v (T : EuclideanTube n) := if 0 ≤ ⟪T.dir, b j⟫_ℝ then T.dir else -T.dir
  have hv_norm (T) : ‖v T‖ = 1 := by dsimp [v]; split_ifs <;> simp [T.norm_dir]
  have hv_j {T} (hT : T ∈ 𝕋_j) : 1 / √(n : ℝ) ≤ ⟪v T, b j⟫_ℝ := by
    dsimp [v]; split_ifs with h0
    · exact (abs_of_nonneg h0) ▸ hT_ge T hT
    · rw [inner_neg_left, ← abs_of_neg (not_le.mp h0)]; exact hT_ge T hT
  have hv_sep {T₁ T₂} (h₁ : T₁ ∈ 𝕋_j) (h₂ : T₂ ∈ 𝕋_j) (hne : T₁ ≠ T₂) : δ ≤ ‖v T₁ - v T₂‖ := by
    have hds : dirSine (v T₁) (v T₂) = dirSine T₁.dir T₂.dir := by dsimp [v]; split_ifs <;> simp
    exact (hsep h₁ h₂ hne).trans (hds ▸ (dirSine_le_min_norm_sub_norm_add
      (hv_norm T₁) (hv_norm T₂)).trans (min_le_left _ _))
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hzero : Finset.univ.erase j = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦
      (Finset.mem_erase.mp hi).1 (Subsingleton.elim i j)
    have hcard1 : (𝕋_j.card : ℝ) ≤ 1 := by
      exact_mod_cast Finset.card_le_one.mpr fun T₁ h₁ T₂ h₂ ↦ by
        by_contra hne; have h0 := norm_sub_le_sqrt_succ_mul_drop_coord (hv_norm T₁) (hv_norm T₂)
          (hv_j h₁) (hv_j h₂) hn
        rw [hzero, Finset.sum_empty, Real.sqrt_zero, mul_zero] at h0; linarith [hv_sep h₁ h₂ hne]
    rw [hzero]; simp [hcard1]
  · let r₀ := δ / (2 * ((n : ℝ) + 1)); have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let w : Fin n → ℝ := fun i ↦ if i = j then 1 / 2 else r₀
    have hw_pos (i) : 0 < w i := by dsimp [w]; split_ifs <;> positivity
    let B (T : EuclideanTube n) :=
      EuclideanBox.axisBox (WithLp.toLp 2 fun i ↦ if i = j then 0 else ⟪v T, b i⟫_ℝ) w hw_pos
    let W : Fin n → ℝ := fun i ↦ if i = j then 1 / 2 else 2 * (n : ℝ) / σ i + δ
    have hW_pos (i) : 0 < W i := by
      dsimp [W]; split_ifs
      · norm_num
      · exact add_pos_of_nonneg_of_pos (div_nonneg (by positivity) (hσ_pos i).le) hδ
    let B_big := EuclideanBox.axisBox 0 W hW_pos
    have hB_sub : ∀ T ∈ 𝕋_j, (B T).toSet ⊆ B_big.toSet := fun T hT x hx ↦ by
      rw [EuclideanBox.mem_toSet_axisBox_iff] at hx ⊢; intro i; have hxi := hx i
      simp only [PiLp.zero_apply, sub_zero] at hxi ⊢
      by_cases hij : i = j
      · subst hij; simpa [w, W] using hxi
      · have hxi' : |x i - ⟪v T, b i⟫_ℝ| ≤ r₀ := by simpa [w, hij] using hxi
        have hMi : |⟪v T, b i⟫_ℝ| ≤ 2 * (n : ℝ) / σ i := by
          rw [le_div_iff₀ (hσ_pos i), mul_comm]
          have hab : |⟪v T, b i⟫_ℝ| = |⟪T.dir, b i⟫_ℝ| := by
            dsimp [v]; split_ifs <;> simp [inner_neg_left]
          exact hab ▸ hT_coord T hT i
        have hr₀_le : r₀ ≤ δ := div_le_self hδ.le (by norm_cast; omega)
        simp only [W, hij, ↓reduceIte]
        exact ((show x i = (x i - ⟪v T, b i⟫_ℝ) + ⟪v T, b i⟫_ℝ by ring) ▸ abs_add_le _ _).trans
          (by linarith)
    have hdisj_int : (𝕋_j : Set (EuclideanTube n)).Pairwise
        (fun T₁ T₂ ↦ Disjoint (interior (B T₁).toSet) (interior (B T₂).toSet)) := by
      intro T₁ h₁ T₂ h₂ hne; rw [disjoint_left]; intro x hx₁ hx₂
      have hcoord_lt : ∀ i ∈ Finset.univ.erase j,
          (⟪v T₁, b i⟫_ℝ - ⟪v T₂, b i⟫_ℝ) ^ 2 < (δ / ((n : ℝ) + 1)) ^ 2 := fun i hi ↦ by
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        have h1 := interior_axisBox_coord_lt hw_pos hx₁ i
        have h2 := interior_axisBox_coord_lt hw_pos hx₂ i; simp only [w, hij, ↓reduceIte] at h1 h2
        have habs : |⟪v T₁, b i⟫_ℝ - ⟪v T₂, b i⟫_ℝ| < δ / ((n : ℝ) + 1) := by
          have htri : |⟪v T₁, b i⟫_ℝ - ⟪v T₂, b i⟫_ℝ| ≤
              |x i - ⟪v T₁, b i⟫_ℝ| + |x i - ⟪v T₂, b i⟫_ℝ| := by
            rw [← abs_sub_comm (⟪v T₁, b i⟫_ℝ) (x i)]; exact abs_sub_le _ _ _
          have h2r : r₀ + r₀ = δ / ((n : ℝ) + 1) := by dsimp [r₀]; field_simp; norm_num
          linarith
        rw [← sq_abs]; exact pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
      have hne_erase : (Finset.univ.erase j).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin]; omega
      have hsum_lt : ∑ i ∈ Finset.univ.erase j, (⟪v T₁, b i⟫_ℝ - ⟪v T₂, b i⟫_ℝ) ^ 2 <
          δ ^ 2 / ((n : ℝ) + 1) :=
        (Finset.sum_lt_sum_of_nonempty hne_erase hcoord_lt).trans_le <| by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin]
          exact (mul_le_mul_of_nonneg_right (by norm_cast; omega : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1)
            (sq_nonneg _)).trans_eq (by field_simp)
      have hsqrt_lt : √((n : ℝ) + 1) *
          √(∑ i ∈ Finset.univ.erase j, (⟪v T₁, b i⟫_ℝ - ⟪v T₂, b i⟫_ℝ) ^ 2) < δ := by
        rw [← Real.sqrt_mul hnp.le, Real.sqrt_lt' hδ]
        exact (mul_lt_mul_of_pos_left hsum_lt hnp).trans_eq (by field_simp)
      linarith [hv_sep h₁ h₂ hne, norm_sub_le_sqrt_succ_mul_drop_coord (hv_norm T₁) (hv_norm T₂)
        (hv_j h₁) (hv_j h₂) hn]
    have hvol_pack : ∑ T ∈ 𝕋_j, volume.real (B T).toSet ≤ volume.real B_big.toSet := by
      rw [← measureReal_biUnion_finset₀ (fun T₁ h₁ T₂ h₂ hne ↦
          (B T₁).convex_toSet.aedisjoint_of_disjoint_interior (B T₂).convex_toSet
            (hdisj_int h₁ h₂ hne))
        (fun T _ ↦ (B T).measurableSet_toSet.nullMeasurableSet)
        (fun T _ ↦ (B T).volume_toSet_lt_top.ne)]
      exact measureReal_mono (iUnion₂_subset hB_sub) B_big.volume_toSet_lt_top.ne
    have hvol_small (T) : volume.real (B T).toSet = (δ / ((n : ℝ) + 1)) ^ (n - 1) := by
      rw [(B T).volume_real_toSet, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hcongr : ∏ i ∈ Finset.univ.erase j, (2 * (B T).halfWidth i) =
          ∏ _i ∈ Finset.univ.erase j, (δ / ((n : ℝ) + 1)) := Finset.prod_congr rfl fun i hi ↦ by
        simp only [B, EuclideanBox.axisBox_halfWidth, w, (Finset.mem_erase.mp hi).1, ↓reduceIte]
        dsimp [r₀]; field_simp
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin]; simp [B, w]
    have hvol_big :
        volume.real B_big.toSet ≤ (12 * (n : ℝ)) ^ (n - 1) / ∏ i ∈ Finset.univ.erase j, σ i := by
      rw [B_big.volume_real_toSet, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        show 2 * B_big.halfWidth j = 1 by simp [B_big, W], one_mul]
      calc _ = ∏ i ∈ Finset.univ.erase j, (2 * (2 * (n : ℝ) / σ i + δ)) :=
            Finset.prod_congr rfl fun i hi ↦ by simp [B_big, W, (Finset.mem_erase.mp hi).1]
        _ ≤ ∏ i ∈ Finset.univ.erase j, (12 * (n : ℝ) / σ i) := by
            refine Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg zero_le_two
              (add_nonneg (div_nonneg (by positivity) (hσ_pos i).le) hδ.le)) fun i _ ↦ ?_
            have hδ_le : δ ≤ 4 * (n : ℝ) / σ i := (le_div_iff₀ (hσ_pos i)).mpr
              (by rw [mul_comm]; exact (le_div_iff₀ hδ).mp (hσ_le i))
            have h12 : 2 * (2 * (n : ℝ) / σ i + 4 * (n : ℝ) / σ i) = 12 * (n : ℝ) / σ i := by ring
            linarith
        _ = (12 * (n : ℝ)) ^ (n - 1) / ∏ i ∈ Finset.univ.erase j, σ i := by
            rw [Finset.prod_div_distrib, Finset.prod_const,
              Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    simp_rw [hvol_small, Finset.sum_const, nsmul_eq_mul] at hvol_pack
    have hle1 := hvol_pack.trans hvol_big
    rw [div_pow, le_div_iff₀ (Finset.prod_pos fun i _ ↦ hσ_pos i)] at hle1
    have hle2 := mul_le_mul_of_nonneg_right hle1 (by positivity : 0 ≤ ((n : ℝ) + 1) ^ (n - 1))
    rw [show (𝕋_j.card : ℝ) * (δ ^ (n - 1) / ((n : ℝ) + 1) ^ (n - 1)) *
        (∏ i ∈ Finset.univ.erase j, σ i) * ((n : ℝ) + 1) ^ (n - 1) =
        (𝕋_j.card : ℝ) * (∏ i ∈ Finset.univ.erase j, σ i) * δ ^ (n - 1) by field_simp] at hle2
    simpa [mul_pow, mul_assoc, mul_left_comm, mul_comm] using hle2

private lemma pack_tubes_in_john_box_card_le {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {K' : Set (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (he_outer : e '' K' ⊆ closedBall 0 n) {𝕋_K : Finset (EuclideanTube n)}
    (h𝕋_sub : ∀ T ∈ 𝕋_K, T.toSet ⊆ K') (h𝕋 : ∀ T ∈ 𝕋_K, T.radius = δ ∧ T.length = 1)
    (hsep : (𝕋_K : Set (EuclideanTube n)).Pairwise (fun T₁ T₂ ↦ δ ≤ dirSine T₁.dir T₂.dir)) :
    (𝕋_K.card : ℝ) * |LinearMap.det e.linear.toLinearMap| * δ ^ (n - 1) ≤
      2 * (n : ℝ) ^ 2 * √(n : ℝ) * (12 * (n : ℝ) * ((n : ℝ) + 1)) ^ (n - 1) := by
  classical
  rcases 𝕋_K.eq_empty_or_nonempty with rfl | ⟨T₀, hT₀⟩
  · simp only [Finset.card_empty, CharP.cast_eq_zero, zero_mul]; positivity
  let A := e.linear.toLinearMap; let σ (i : Fin n) := A.singularValues i
  let b := A.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace_fin
  have hdet_eq : |A.det| = ∏ i : Fin n, σ i := by
    rw [← LinearMap.normDet_eq_abs_det, LinearMap.normDet_eq_prod_singularValues,
      finrank_euclideanSpace_fin, Fin.prod_univ_eq_prod_range]
  have hσ_pos (i : Fin n) : 0 < σ i := lt_of_le_of_ne (A.singularValues_nonneg i) fun hi0 ↦ by
    have hdet_pos : 0 < |A.det| := abs_pos.mpr (LinearEquiv.isUnit_det' e.linear).ne_zero
    linarith [hdet_eq ▸ Finset.prod_eq_zero (Finset.mem_univ i) hi0.symm]
  have hA_diff {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K') (hy : y ∈ K') :
      ‖A (x - y)‖ ≤ 2 * n := by
    have hpt (z) : e z = A z + e 0 := by
      simpa [A, vadd_eq_add, add_comm] using e.map_vadd (0 : EuclideanSpace ℝ (Fin n)) z
    rw [show A (x - y) = e x - e y by rw [hpt x, hpt y, map_sub]; abel]
    exact (norm_sub_le (e x) (e y)).trans (by
      linarith [mem_closedBall_zero_iff.mp (he_outer ⟨x, hx, rfl⟩),
        mem_closedBall_zero_iff.mp (he_outer ⟨y, hy, rfl⟩)])
  have hσ_mul_inner (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : σ i * |⟪b i, x⟫_ℝ| ≤ ‖A x‖ := by
    have hsq : (σ i * |⟪b i, x⟫_ℝ|) ^ 2 ≤ ‖A x‖ ^ 2 := by
      rw [gram_norm_sq_eq_sum_singularValues A x, mul_pow, sq_abs, ← mul_pow]
      exact Finset.single_le_sum (f := fun k : Fin n ↦ (A.singularValues k * ⟪b k, x⟫_ℝ) ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
    nlinarith [mul_nonneg (hσ_pos i).le (abs_nonneg ⟪b i, x⟫_ℝ), norm_nonneg (A x)]
  have hσ_le (i : Fin n) : σ i ≤ 4 * (n : ℝ) / δ := by
    have hT₀_ball := (closedBall_half_subset_tube (h𝕋 T₀ hT₀).1 (h𝕋 T₀ hT₀).2 hδ1).trans
      (h𝕋_sub T₀ hT₀)
    have hx1 : T₀.center + (δ / 2) • b i ∈ K' := hT₀_ball (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hδ).le, b.orthonormal.1 i, mul_one])
    have hdiff := hA_diff hx1 (hT₀_ball (mem_closedBall_self (half_pos hδ).le))
    rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg (half_pos hδ).le] at hdiff
    have hbi : ‖A (b i)‖ = σ i := by
      have hsq := gram_norm_sq_eq_sum_singularValues A (b i)
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by
        change (σ k * ⟪b k, b i⟫_ℝ) ^ 2 = 0; simp [orthonormal_iff_ite.mp b.orthonormal k i, hki])
        (by simp)] at hsq
      change ‖A (b i)‖ ^ 2 = (σ i * ⟪b i, b i⟫_ℝ) ^ 2 at hsq
      simp at hsq; nlinarith [norm_nonneg (A (b i)), (hσ_pos i).le]
    exact (le_div_iff₀ hδ).mpr (by linarith [hbi ▸ hdiff])
  have hT_coord : ∀ T ∈ 𝕋_K, ∀ i : Fin n, σ i * |⟪T.dir, b i⟫_ℝ| ≤ 2 * (n : ℝ) := fun T hT i ↦ by
    have hpt_mem (s : ℝ) (hs : |s| = 1 / 2) : T.center + s • T.dir ∈ K' := h𝕋_sub T hT (by
      rw [EuclideanTube.mem_toSet_iff, add_sub_cancel_left, orthReject_smul,
        orthReject_self_of_norm_eq_one T.norm_dir, smul_zero, norm_zero,
        real_inner_smul_left, real_inner_self_eq_norm_sq, T.norm_dir, one_pow, mul_one,
        (h𝕋 T hT).2, hs]; exact ⟨T.radius_pos.le, le_rfl⟩)
    have hdiff := hA_diff (hpt_mem (1 / 2) (by norm_num)) (hpt_mem (-1 / 2) (by norm_num))
    rw [show (T.center + (1 / 2 : ℝ) • T.dir) - (T.center + (-1 / 2 : ℝ) • T.dir) = T.dir by
      module] at hdiff; rw [real_inner_comm]; exact (hσ_mul_inner i T.dir).trans hdiff
  let 𝕋_j (j : Fin n) := 𝕋_K.filter (fun T ↦ 1 / √(n : ℝ) ≤ |⟪T.dir, b j⟫_ℝ|)
  have hcard_sum : (𝕋_K.card : ℝ) ≤ ∑ j : Fin n, ((𝕋_j j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card fun T hT ↦ by
      obtain ⟨j, hj⟩ := max_abs_inner_ge_inv_sqrt hn b T.norm_dir
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hT, hj⟩⟩).trans
      Finset.card_biUnion_le
  have hj_bound (j : Fin n) : ((𝕋_j j).card : ℝ) * (∏ i : Fin n, σ i) * δ ^ (n - 1) ≤
      2 * (n : ℝ) * √(n : ℝ) * (12 * (n : ℝ) * ((n : ℝ) + 1)) ^ (n - 1) := by
    rcases (𝕋_j j).eq_empty_or_nonempty with h_empty | ⟨T_j, hT_j⟩
    · rw [h_empty]; simp only [Finset.card_empty, CharP.cast_eq_zero, zero_mul]; positivity
    have hσj_le : σ j ≤ 2 * (n : ℝ) * √(n : ℝ) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h3 : σ j * (1 / √(n : ℝ)) ≤ 2 * (n : ℝ) :=
        (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hT_j).2 (hσ_pos j).le).trans
          (hT_coord T_j (Finset.mem_filter.mp hT_j).1 j)
      rwa [mul_one_div, div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)] at h3
    have hdrop := pack_tubes_fixed_coord_le hn hδ b σ hσ_pos hσ_le j (𝕋_j j)
      (fun T hT ↦ (Finset.mem_filter.mp hT).2)
      (fun T hT i ↦ hT_coord T (Finset.mem_filter.mp hT).1 i)
      (hsep.mono (Finset.coe_subset.mpr (Finset.filter_subset _ 𝕋_K)))
    rw [show ((𝕋_j j).card : ℝ) * (∏ i : Fin n, σ i) * δ ^ (n - 1) =
        σ j * (((𝕋_j j).card : ℝ) * (∏ i ∈ Finset.univ.erase j, σ i) * δ ^ (n - 1)) by
      rw [← Finset.mul_prod_erase Finset.univ σ (Finset.mem_univ j)]; ring]
    exact mul_le_mul hσj_le hdrop (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun i _ ↦ (hσ_pos i).le)) (pow_nonneg hδ.le _)) (by positivity)
  have hstep : (𝕋_K.card : ℝ) * |LinearMap.det e.linear.toLinearMap| * δ ^ (n - 1) ≤
      ∑ j : Fin n, ((𝕋_j j).card : ℝ) * (∏ i : Fin n, σ i) * δ ^ (n - 1) := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← hdet_eq]; gcongr
  exact hstep.trans ((Finset.sum_le_sum fun j _ ↦ hj_bound j).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))

/-- **Bounded convex packing density of direction-separated tubes.** Any finite family `𝕋` of
unit-length `δ`-tubes (`0 < δ ≤ 1`, `1 ≤ n`) with projectively `δ`-separated directions
(`δ ≤ Metric.dirSine T₁.dir T₂.dir` for distinct `T₁, T₂ ∈ 𝕋`) has maximum convex packing density
bounded above by `MeasureTheory.dirSeparatedConvexConst n`. -/
theorem maxConvexDensity_le_of_pairwise_dirSine {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {𝕋 : Finset (EuclideanTube n)} (h𝕋 : ∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1)
    (hsep : (𝕋 : Set (EuclideanTube n)).Pairwise (fun T₁ T₂ ↦ δ ≤ dirSine T₁.dir T₂.dir)) :
    maxConvexDensity 𝕋 EuclideanTube.toSet ≤ dirSeparatedConvexConst n := by
  classical
  refine csSup_le (nonempty_convexPackDensity 𝕋 EuclideanTube.toSet) ?_
  rintro _ ⟨K, hK_conv, hK_vol, rfl⟩; let 𝕋_K := 𝕋.filter (fun T ↦ T.toSet ⊆ K)
  rw [convexPackDensity_def, show ∑ T ∈ 𝕋, indicator {T | T.toSet ⊆ K} (fun T ↦ volume.real T.toSet)
      T = ∑ T ∈ 𝕋_K, volume.real T.toSet by
    simp_rw [indicator_apply, mem_ofPred_eq]; exact (Finset.sum_filter _ _).symm]
  by_cases h_empty : 𝕋_K = ∅
  · rw [h_empty, Finset.sum_empty, zero_div]; exact (dirSeparatedConvexConst_pos n).le
  · have hK_int : (interior K).Nonempty :=
      hK_conv.addHaar_pos_iff_interior_nonempty.mp (ENNReal.toReal_pos_iff.mp hK_vol).1
    have hK_bd : Bornology.IsBounded K :=
      (Measure.isBounded_iff_measure_ne_top_of_convex volume hK_conv hK_int).mpr
        (ENNReal.toReal_pos_iff.mp hK_vol).2.ne
    let K' := closure K
    have hK'_vol : volume.real K' = volume.real K := by
      simp only [Measure.real]
      rw [measure_congr (closure_ae_eq_of_null_frontier (hK_conv.addHaar_frontier volume))]
    have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1,
      fun h ↦ by have := congrFun (congrArg WithLp.ofLp h) ⟨0, hn⟩; norm_num at this⟩⟩
    obtain ⟨e, he_inner, he_outer, _⟩ := Convex.exists_affineEquiv_john_ellipsoid hK_conv.closure
      (isCompact_of_isClosed_isBounded isClosed_closure hK_bd.closure)
      (hK_int.mono (interior_mono subset_closure))
    rw [finrank_euclideanSpace_fin] at he_outer
    have hdet_pos : 0 < |LinearMap.det e.linear.toLinearMap| :=
      abs_pos.mpr (LinearEquiv.isUnit_det' e.linear).ne_zero
    have heK'_ge : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
        volume.real (e '' K') := measureReal_mono he_inner
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) n).measure_lt_top.trans_le'
        (measure_mono he_outer)).ne
    have h𝕋_K_rad : ∀ T ∈ 𝕋_K, T.radius = δ ∧ T.length = 1 :=
      fun T hT ↦ h𝕋 T (Finset.mem_filter.mp hT).1
    have hpack := pack_tubes_in_john_box_card_le hn hδ hδ1 e he_outer
      (fun T hT ↦ (Finset.mem_filter.mp hT).2.trans subset_closure) h𝕋_K_rad
      (hsep.mono (Finset.coe_subset.mpr (Finset.filter_subset _ 𝕋)))
    have hball_n_pos := volume_real_closedBall_one_pos n
    have hball_nm1_pos := volume_real_closedBall_one_pos (n - 1)
    rw [Finset.sum_congr rfl fun T hT ↦ by
        rw [T.volume_real_toSet, (h𝕋_K_rad T hT).1, (h𝕋_K_rad T hT).2, one_mul],
      Finset.sum_const, nsmul_eq_mul, div_le_iff₀ hK_vol]
    have hmul_det : (𝕋_K.card : ℝ) * (δ ^ (n - 1) *
          volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)) *
          |LinearMap.det e.linear.toLinearMap| ≤
          dirSeparatedConvexConst n * volume.real (e '' K') :=
      (show _ = ((𝕋_K.card : ℝ) * |LinearMap.det e.linear.toLinearMap| * δ ^ (n - 1)) *
          volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) by ring).trans_le <|
        (mul_le_mul_of_nonneg_right hpack hball_nm1_pos.le).trans <|
          (show _ = (2 * (n : ℝ) ^ 2 * √(n : ℝ) * (12 * (n : ℝ) * ((n : ℝ) + 1)) ^ (n - 1) *
              volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
              volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) *
              volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) by field_simp).trans_le <|
            mul_le_mul (le_max_right _ _) heK'_ge hball_n_pos.le (dirSeparatedConvexConst_pos n).le
    rw [measureReal_image_affineEquiv_euclid e K', hK'_vol,
      mul_comm |LinearMap.det e.linear.toLinearMap| (volume.real K), ← mul_assoc] at hmul_det
    exact le_of_mul_le_mul_right (by simpa only [mul_assoc] using hmul_det) hdet_pos

/-- Conditional typical-multiplicity bound for projectively `δ`-separated unit-length `δ`-tubes
assuming `MeasureTheory.HasConvexWolffKakeyaAt n`. -/
theorem typicalMultiplicity_le_of_pairwise_dirSine_of_convexWolff {n : ℕ} (hn : 1 ≤ n)
    (h : HasConvexWolffKakeyaAt n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ 𝕋 : Finset (EuclideanTube n),
      (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
      (𝕋 : Set (EuclideanTube n)).Pairwise (fun T₁ T₂ ↦ δ ≤ dirSine T₁.dir T₂.dir) →
      typicalMultiplicity 𝕋 EuclideanTube.toSet ≤ C * δ ^ (-ε) := by
  obtain ⟨C, hC, hbound⟩ := (hasConvexWolffKakeyaAt_iff.mp h) ε hε
  refine ⟨C * dirSeparatedConvexConst n, mul_pos hC (dirSeparatedConvexConst_pos n),
    fun δ hδ hδ1 𝕋 h𝕋 hsep ↦ ?_⟩
  exact ((hbound δ hδ hδ1 𝕋 h𝕋).trans (mul_le_mul_of_nonneg_left
    (maxConvexDensity_le_of_pairwise_dirSine hn hδ hδ1 h𝕋 hsep)
    (mul_nonneg hC.le (Real.rpow_nonneg hδ.le _)))).trans_eq (by ring)

/-- In any dimension `n`, the convex-Wolff Kakeya property implies the Kakeya volume conjecture. -/
theorem kakeyaVolumeConjectureAt_of_hasConvexWolffKakeyaAt {n : ℕ} (h : HasConvexWolffKakeyaAt n) :
    KakeyaVolumeConjectureAt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact kakeyaVolumeConjectureAt_zero
  · intro ε hε c₀ hc₀
    obtain ⟨C, hC, hmult⟩ := typicalMultiplicity_le_of_pairwise_dirSine_of_convexWolff hn h hε
    let ω := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
    have hω_pos : 0 < ω := volume_real_closedBall_one_pos (n - 1)
    refine ⟨c₀ * ω / C, by positivity, fun δ hδ hδ1 𝕋 h𝕋 hsep hcard ↦ ?_⟩
    have hrpow_cancel : δ ^ (-((n : ℝ) - 1)) * δ ^ (n - 1) = 1 := by
      rw [← Real.rpow_natCast δ (n - 1), Nat.cast_sub hn, Nat.cast_one,
        ← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
    have hlower : c₀ * ω ≤ ∑ T ∈ 𝕋, volume.real T.toSet := by
      rw [Finset.sum_congr rfl fun T hT ↦ by
        rw [T.volume_real_toSet, (h𝕋 T hT).1, (h𝕋 T hT).2, one_mul],
        Finset.sum_const, nsmul_eq_mul]
      exact (show c₀ * ω = (c₀ * δ ^ (-((n : ℝ) - 1))) * (δ ^ (n - 1) * ω) by
        rw [← mul_assoc, mul_assoc c₀, hrpow_cancel, mul_one]).trans_le (by gcongr)
    have hle_prod : c₀ * ω ≤ (C * (δ ^ ε)⁻¹) *
        volume.real (unionTubeSet 𝕋 EuclideanTube.toSet) := by
      rw [← Real.rpow_neg hδ.le ε]
      exact hlower.trans (sum_volume_real_eq_typicalMultiplicity_mul_volume_real_union
        (𝕋 := 𝕋) (toSet := EuclideanTube.toSet) (fun T _ ↦ T.volume_toSet_lt_top) ▸
        mul_le_mul_of_nonneg_right (hmult δ hδ hδ1 𝕋 h𝕋 hsep) measureReal_nonneg)
    have hδ_eps_pos : 0 < δ ^ ε := Real.rpow_pos_of_pos hδ ε
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    have hmul := mul_le_mul_of_nonneg_right hle_prod hδ_eps_pos.le
    rw [show (C * (δ ^ ε)⁻¹) * volume.real (unionTubeSet 𝕋 EuclideanTube.toSet) * δ ^ ε =
        volume.real (unionTubeSet 𝕋 EuclideanTube.toSet) * C by field_simp] at hmul; linarith

end DirSeparatedConvexDensity

/-! ### 2. Transverse tube intersection volumes -/

section TubeIntersectionVolume

/-- Upper bound on the intersection volume of two transverse `δ`-tubes in `ℝ^n`:
`volume.real (T₁.toSet ∩ T₂.toSet) ≤ 8 * ω_{n-1} * δ^n / dirSine T₁.dir T₂.dir`. -/
theorem volume_real_inter_tube_le {n : ℕ} {T₁ T₂ : EuclideanTube n} {δ : ℝ} (hδ : 0 < δ)
    (hT₁ : T₁.radius = δ) (hT₂ : T₂.radius = δ) (hs : 0 < dirSine T₁.dir T₂.dir) :
    volume.real (T₁.toSet ∩ T₂.toSet) ≤
      8 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) * δ ^ n /
        dirSine T₁.dir T₂.dir := by
  rcases (T₁.toSet ∩ T₂.toSet).eq_empty_or_nonempty with h_empty | ⟨x₀, hx₀₁, hx₀₂⟩
  · rw [h_empty, measureReal_empty]; positivity
  let s := dirSine T₁.dir T₂.dir
  let c' := T₁.center + ⟪x₀ - T₁.center, T₁.dir⟫_ℝ • T₁.dir
  let T' : EuclideanTube n :=
    { center := c', dir := T₁.dir, radius := δ, length := 8 * δ / s,
      norm_dir := T₁.norm_dir, radius_pos := hδ, length_pos := by positivity }
  have hsub : T₁.toSet ∩ T₂.toSet ⊆ T'.toSet := fun x ⟨hx₁_mem, hx₂_mem⟩ ↦ by
    have hx₁ := EuclideanTube.mem_toSet_iff.mp hx₁_mem; rw [EuclideanTube.mem_toSet_iff]
    refine ⟨?_, ?_⟩
    · dsimp [T']; rw [show orthReject T₁.dir (x - c') = orthReject T₁.dir (x - T₁.center) by
        rw [show x - c' = (x - T₁.center) - ⟪x₀ - T₁.center, T₁.dir⟫_ℝ • T₁.dir by dsimp [c']; abel,
          orthReject_sub, orthReject_smul, orthReject_self_of_norm_eq_one T₁.norm_dir, smul_zero,
          sub_zero], ← hT₁]; exact hx₁.1
    · have h_orth : ⟪x₀ - c', T₁.dir⟫_ℝ = 0 := by
        rw [show x₀ - c' = orthReject T₁.dir (x₀ - T₁.center) by
          dsimp [c']; rw [orthReject_apply]; abel]; exact inner_orthReject_self T₁.norm_dir _
      have hx₁_c := hT₁ ▸ T₁.toSet_subset_closedTube hx₁_mem
      have hx₀₁_c := hT₁ ▸ T₁.toSet_subset_closedTube hx₀₁
      have hx₂_c := hT₂ ▸ T₂.toSet_subset_closedTube hx₂_mem
      have hx₀₂_c := hT₂ ▸ T₂.toSet_subset_closedTube hx₀₂
      have hdist := (le_div_iff₀ hs).mpr (mul_comm (dist x x₀) s ▸
        dirSine_mul_dist_le_four_mul T₁.norm_dir T₂.norm_dir hδ.le hx₁_c hx₀₁_c hx₂_c hx₀₂_c)
      have hcs : |⟪x - x₀, T₁.dir⟫_ℝ| ≤ dist x x₀ := by
        rw [dist_eq_norm]; simpa [T₁.norm_dir] using abs_real_inner_le_norm (x - x₀) T₁.dir
      rw [show ⟪x - c', T₁.dir⟫_ℝ = ⟪x - x₀, T₁.dir⟫_ℝ by
        rw [show x - c' = (x - x₀) + (x₀ - c') by abel, inner_add_left, h_orth, add_zero]]
      exact hcs.trans (hdist.trans_eq (by dsimp [T']; ring))
  have hvol := (measureReal_mono hsub T'.volume_toSet_lt_top.ne).trans_eq T'.volume_real_toSet
  have hpow : δ * δ ^ (n - 1) = δ ^ n := by rw [← pow_succ', Nat.sub_add_cancel T₁.one_le_dim]
  refine hvol.trans_eq ?_; dsimp [T']
  rw [show (8 * δ / s) * δ ^ (n - 1) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1)))
      1) = 8 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) *
      (δ * δ ^ (n - 1)) / s by ring, hpow]

/-- Concentric lower bound on the intersection volume of two transverse unit-length `δ`-tubes
sharing the same center with `4 * δ ≤ dirSine T₁.dir T₂.dir`. -/
theorem le_volume_real_inter_tube_same_center {n : ℕ} {T₁ T₂ : EuclideanTube n} {δ : ℝ}
    (hδ : 0 < δ) (hT₁ : T₁.radius = δ ∧ T₁.length = 1) (hT₂ : T₂.radius = δ ∧ T₂.length = 1)
    (hc : T₁.center = T₂.center) (hsin : 4 * δ ≤ dirSine T₁.dir T₂.dir) :
    (2 : ℝ) ^ (-(n - 1 : ℤ)) *
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) * δ ^ n /
        dirSine T₁.dir T₂.dir ≤ volume.real (T₁.toSet ∩ T₂.toSet) := by
  let s := dirSine T₁.dir T₂.dir; have hs_pos : 0 < s := by linarith
  have hs_le_one : s ≤ 1 := dirSine_le_one _ _; have hδ_le_q : δ ≤ 1 / 4 := by linarith
  let T' : EuclideanTube n :=
    { center := T₁.center, dir := T₁.dir, radius := δ / 2, length := δ / s,
      norm_dir := T₁.norm_dir, radius_pos := half_pos hδ, length_pos := div_pos hδ hs_pos }
  have hsub : T'.toSet ⊆ T₁.toSet ∩ T₂.toSet := fun x hx ↦ by
    rw [EuclideanTube.mem_toSet_iff] at hx; dsimp [T'] at hx
    have hδ2s : δ / (2 * s) ≤ 1 / 8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    refine ⟨?_, ?_⟩
    · rw [EuclideanTube.mem_toSet_iff, hT₁.1, hT₁.2]
      exact ⟨hx.1.trans (by linarith), by linarith [hx.2, show (δ / s) / 2 = δ / (2 * s) by ring]⟩
    · rw [EuclideanTube.mem_toSet_iff, hT₂.1, hT₂.2, ← hc]; set w := x - T₁.center
      have hrej_w : orthReject T₂.dir w =
          ⟪w, T₁.dir⟫_ℝ • orthReject T₂.dir T₁.dir + orthReject T₂.dir (orthReject T₁.dir w) := by
        conv_lhs => rw [show w = ⟪w, T₁.dir⟫_ℝ • T₁.dir + orthReject T₁.dir w by
          simp [orthReject_apply]]
        rw [orthReject_add, orthReject_smul]
      have h1 : ‖⟪w, T₁.dir⟫_ℝ • orthReject T₂.dir T₁.dir‖ ≤ δ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, norm_orthReject_unit_eq_dirSine T₁.norm_dir T₂.norm_dir]
        exact (mul_le_mul_of_nonneg_right ((show (δ / s) / 2 = δ / (2 * s) by ring) ▸ hx.2)
          hs_pos.le).trans_eq (by field_simp)
      have hrej_norm : ‖orthReject T₂.dir w‖ ≤ δ := hrej_w ▸ (norm_add_le _ _).trans
        (by linarith [(norm_orthReject_le T₂.norm_dir _).trans hx.1])
      have hax_norm : |⟪w, T₂.dir⟫_ℝ| ≤ 1 / 2 := by
        have hpyth := norm_sq_eq_inner_sq_add_norm_orthReject_sq T₁.norm_dir w
        have hinner_sq : ⟪w, T₁.dir⟫_ℝ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
            ((show (δ / s) / 2 = δ / (2 * s) by ring) ▸ hx.2 |>.trans hδ2s) 2
        have hrej_sq : ‖orthReject T₁.dir w‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hx.1.trans (by linarith)) 2
        have hw_le : ‖w‖ ≤ 1 / 2 := by nlinarith [norm_nonneg w]
        have hcs := abs_real_inner_le_norm w T₂.dir; rw [T₂.norm_dir, mul_one] at hcs
        exact hcs.trans hw_le
      exact ⟨hrej_norm, hax_norm⟩
  have hvol_mono := measureReal_mono hsub
    (ne_top_of_le_ne_top T₁.volume_toSet_lt_top.ne (measure_mono inter_subset_left))
  rw [T'.volume_real_toSet] at hvol_mono; have hn1 : 1 ≤ n := T₁.one_le_dim
  have hzpow : ((2 : ℝ) ^ (-(n - 1 : ℤ))) = ((2 : ℝ) ^ (n - 1))⁻¹ := by
    rw [← (by omega : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1), zpow_neg, zpow_natCast]
  have hpow : δ * δ ^ (n - 1) = δ ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn1]
  exact (show (δ / s) * (δ / 2) ^ (n - 1) *
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) = (2 : ℝ) ^ (-(n - 1 : ℤ)) *
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) * δ ^ n / s by
    rw [hzpow, div_pow, ← hpow]; ring) ▸ hvol_mono

end TubeIntersectionVolume

end MeasureTheory
