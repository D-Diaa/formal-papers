module

public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import PaperLib.Geometry.Euclidean.TwoDistance.Basic

/-!
# Rotated Planar Squares, Isometry Classification, and Homothety

Euclidean geometry of rotated and translated planar squares in `EuclideanSpace ℝ (Fin 2)`,
their invariance and transitivity under global planar isometries, congruence of equal-side
squares, side-length uniqueness, and equivalence of parallel sides with positive homothety.

## Main declarations

* `EuclideanGeometry.closedSquare`, `EuclideanGeometry.coordSquare`,
  `EuclideanGeometry.IsSquareOfSide`, `EuclideanGeometry.IsUnitSquare`.
* `EuclideanGeometry.image_isometryEquiv_closedSquare`,
  `EuclideanGeometry.IsSquareOfSide.image_isometryEquiv`,
  `EuclideanGeometry.IsSquareOfSide.exists_isometryEquiv_coordSquare`,
  `EuclideanGeometry.IsSquareOfSide.areCongruent`, `EuclideanGeometry.eq_of_closedSquare_eq`.
* `EuclideanGeometry.SquaresHaveParallelSides`,
  `EuclideanGeometry.squaresHaveParallelSides_iff_isHomotheticSet`.
-/

@[expose] public section

namespace EuclideanGeometry

open Metric Real Set
open scoped EuclideanSpace InnerProductSpace Pointwise RealInnerProductSpace

section PlanarSquares

/-- The closed square centered at `c : EuclideanSpace ℝ (Fin 2)` rotated counterclockwise by `θ`
of edge length `a`: the image of `centeredSquare a` under `p ↦ c + planarRot θ p`. -/
noncomputable def closedSquare (c : EuclideanSpace ℝ (Fin 2)) (θ a : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun p ↦ c + planarRot θ p) '' centeredSquare a

/-- Definitional unfolding of `EuclideanGeometry.closedSquare`. -/
theorem closedSquare_def (c : EuclideanSpace ℝ (Fin 2)) (θ a : ℝ) :
    closedSquare c θ a = (fun p ↦ c + planarRot θ p) '' centeredSquare a := rfl

/-- Membership characterization for `EuclideanGeometry.closedSquare` via inverse rotation. -/
@[simp, grind =]
theorem mem_closedSquare_iff {c p : EuclideanSpace ℝ (Fin 2)} {θ a : ℝ} :
    p ∈ closedSquare c θ a ↔ planarRot (-θ) (p - c) ∈ centeredSquare a := by
  rw [closedSquare_def, Set.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [add_sub_cancel_left, ← planarRot_add] using hq
  · intro hp
    refine ⟨planarRot (-θ) (p - c), hp, ?_⟩
    rw [← planarRot_add, add_neg_cancel, planarRot_zero]
    simp

/-- Dot-product characterization for `EuclideanGeometry.closedSquare`. -/
theorem mem_closedSquare_iff_inner {c p : EuclideanSpace ℝ (Fin 2)} {θ a : ℝ} :
    p ∈ closedSquare c θ a ↔
      |⟪p - c, planarRot θ (planarPoint 1 0)⟫_ℝ| ≤ a / 2 ∧
        |⟪p - c, planarRot θ (planarPoint 0 1)⟫_ℝ| ≤ a / 2 := by
  rw [mem_closedSquare_iff, mem_centeredSquare_iff_abs]
  have h0 : planarRot (-θ) (p - c) 0 = ⟪p - c, planarRot θ (planarPoint 1 0)⟫_ℝ := by
    rw [planarRot_apply_zero, Real.cos_neg, Real.sin_neg,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, planarRot_apply_zero, planarRot_apply_one]
  have h1 : planarRot (-θ) (p - c) 1 = ⟪p - c, planarRot θ (planarPoint 0 1)⟫_ℝ := by
    rw [planarRot_apply_one, Real.cos_neg, Real.sin_neg,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, planarRot_apply_zero, planarRot_apply_one]
  rw [h0, h1]

/-- At angle `0`, `closedSquare c 0 a` is the translate `c +ᵥ centeredSquare a`. -/
@[simp, grind =]
theorem closedSquare_zero (c : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    closedSquare c 0 a = c +ᵥ centeredSquare a := by
  ext p
  rw [closedSquare_def, Set.mem_image, Set.mem_vadd_set]
  simp [vadd_eq_add]

/-- `closedSquare 0 0 a` equals `centeredSquare a`. -/
theorem closedSquare_zero_zero (a : ℝ) : closedSquare 0 0 a = centeredSquare a := by
  rw [closedSquare_zero, zero_vadd]

/-- Rotating a square by `π / 2` yields the same point set. -/
@[simp]
theorem closedSquare_add_pi_div_two (c : EuclideanSpace ℝ (Fin 2)) (θ a : ℝ) :
    closedSquare c (θ + π / 2) a = closedSquare c θ a := by
  ext p
  rw [mem_closedSquare_iff, mem_closedSquare_iff, neg_add, add_comm (-θ), planarRot_add]
  have hrot : ∀ q : EuclideanSpace ℝ (Fin 2), planarRot (-(π / 2)) q = squareSymmetry 1 q := by
    intro q
    ext i
    fin_cases i <;>
      simp [planarRot_apply_zero, planarRot_apply_one, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hrot, squareSymmetry_mem_centeredSquare_iff]

/-- Rotating a square by `π` yields the same point set. -/
@[simp]
theorem closedSquare_add_pi (c : EuclideanSpace ℝ (Fin 2)) (θ a : ℝ) :
    closedSquare c (θ + π) a = closedSquare c θ a := by
  rw [show θ + π = (θ + π / 2) + π / 2 by ring, closedSquare_add_pi_div_two,
    closedSquare_add_pi_div_two]

/-- Every `closedSquare c θ a` is convex. -/
theorem convex_closedSquare (c : EuclideanSpace ℝ (Fin 2)) (θ a : ℝ) :
    Convex ℝ (closedSquare c θ a) := by
  have hcent : Convex ℝ (centeredSquare a) := by
    intro x hx y hy u v hu hv huv
    rw [mem_centeredSquare_iff] at hx hy ⊢
    exact ⟨(convex_Icc (-a / 2) (a / 2)) hx.1 hy.1 hu hv huv,
      (convex_Icc (-a / 2) (a / 2)) hx.2 hy.2 hu hv huv⟩
  let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineEquiv.vaddConst ℝ c).toAffineMap.comp (planarRot θ).toLinearMap.toAffineMap
  have hf : (fun p ↦ c + planarRot θ p) '' centeredSquare a = f '' centeredSquare a := by
    ext p
    simp [f, vadd_eq_add, add_comm]
  rw [closedSquare_def, hf]
  exact hcent.affine_image f

/-- Every `closedSquare c θ a` is closed. -/
theorem isClosed_closedSquare (c : EuclideanSpace ℝ (Fin 2)) (θ a : ℝ) :
    IsClosed (closedSquare c θ a) := by
  let g : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
    (planarRot θ).toIsometryEquiv.trans (IsometryEquiv.vaddConst c)
  have hg : closedSquare c θ a = g '' centeredSquare a := by
    ext p
    simp [closedSquare_def, g, vadd_eq_add, add_comm]
  rw [hg]
  exact g.toHomeomorph.isClosed_image.mpr (isClosed_centeredSquare a)

private lemma norm_le_of_mem_centeredSquare {a : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ centeredSquare a) : ‖x‖ ≤ |a| := by
  rw [mem_centeredSquare_iff_abs] at hx
  have ha0 : 0 ≤ a := by linarith [abs_nonneg (x 0), hx.1]
  have hsq : ‖x‖ ^ 2 ≤ |a| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, abs_of_nonneg ha0]
    have hx0 : ‖x 0‖ ^ 2 ≤ (a / 2) ^ 2 := by
      rw [Real.norm_eq_abs]
      nlinarith [hx.1, abs_nonneg (x 0)]
    have hx1 : ‖x 1‖ ^ 2 ≤ (a / 2) ^ 2 := by
      rw [Real.norm_eq_abs]
      nlinarith [hx.2, abs_nonneg (x 1)]
    nlinarith
  nlinarith [norm_nonneg x, abs_nonneg a]

/-- Every `closedSquare c θ a` is compact. -/
theorem isCompact_closedSquare (c : EuclideanSpace ℝ (Fin 2)) (θ a : ℝ) :
    IsCompact (closedSquare c θ a) := by
  have hbdd : Bornology.IsBounded (centeredSquare a) := by
    rw [Metric.isBounded_iff]
    refine ⟨|a| + |a|, fun x hx y hy ↦ ?_⟩
    have hdist : dist x y ≤ ‖x‖ + ‖y‖ := by
      rw [dist_eq_norm]
      exact norm_sub_le x y
    linarith [norm_le_of_mem_centeredSquare hx, norm_le_of_mem_centeredSquare hy]
  have hcomp_cent : IsCompact (centeredSquare a) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_centeredSquare a) hbdd
  exact hcomp_cent.image (continuous_const.add (planarRot θ).continuous)

/-- For `0 ≤ a`, `closedSquare c θ a` is nonempty (containing its center `c`). -/
theorem nonempty_closedSquare {c : EuclideanSpace ℝ (Fin 2)} {θ a : ℝ} (ha : 0 ≤ a) :
    (closedSquare c θ a).Nonempty :=
  ⟨c, by
    rw [mem_closedSquare_iff, sub_self, map_zero, mem_centeredSquare_iff_abs]
    simp; linarith⟩

/-- Distance between any two points of `closedSquare c θ a` (`0 ≤ a`) is at most `√2 * a`. -/
theorem dist_le_of_mem_closedSquare {c p q : EuclideanSpace ℝ (Fin 2)} {θ a : ℝ} (ha : 0 ≤ a)
    (hp : p ∈ closedSquare c θ a) (hq : q ∈ closedSquare c θ a) :
    dist p q ≤ Real.sqrt 2 * a := by
  rw [mem_closedSquare_iff, mem_centeredSquare_iff_abs] at hp hq
  set x := planarRot (-θ) (p - c)
  set y := planarRot (-θ) (q - c)
  have hdist : dist p q = dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, (planarRot (-θ)).norm_map]
    simp [sub_sub_sub_cancel_right]
  rw [hdist, ← sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg 2) ha), dist_sq_eq,
    mul_pow, Real.sq_sqrt (by norm_num)]
  have h0 : |x 0 - y 0| ≤ a := by
    calc |x 0 - y 0| ≤ |x 0| + |y 0| := abs_sub _ _
      _ ≤ a / 2 + a / 2 := add_le_add hp.1 hq.1
      _ = a := by ring
  have h1 : |x 1 - y 1| ≤ a := by
    calc |x 1 - y 1| ≤ |x 1| + |y 1| := abs_sub _ _
      _ ≤ a / 2 + a / 2 := add_le_add hp.2 hq.2
      _ = a := by ring
  have hsq0 : (x 0 - y 0) ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs (x 0 - y 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hsq1 : (x 1 - y 1) ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs (x 1 - y 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  linarith

/-- The axis-aligned closed coordinate square `[0, a]^2 ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def coordSquare (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc 0 a ∧ p 1 ∈ Set.Icc 0 a}

/-- Definitional unfolding of `EuclideanGeometry.coordSquare`. -/
theorem coordSquare_def (a : ℝ) :
    coordSquare a = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc 0 a ∧ p 1 ∈ Set.Icc 0 a} := rfl

/-- Membership characterization for `EuclideanGeometry.coordSquare`. -/
@[simp, grind =]
theorem mem_coordSquare_iff {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ coordSquare a ↔ p 0 ∈ Set.Icc 0 a ∧ p 1 ∈ Set.Icc 0 a := Iff.rfl

/-- `coordSquare 1` coincides with `EuclideanGeometry.unitCoordSquare`. -/
@[simp, grind =]
theorem coordSquare_one_eq_unitCoordSquare : coordSquare 1 = unitCoordSquare := by
  rw [coordSquare_def, unitCoordSquare_def]

/-- `coordSquare a` equals `closedSquare (planarPoint (a / 2) (a / 2)) 0 a`. -/
theorem coordSquare_eq_closedSquare (a : ℝ) :
    coordSquare a = closedSquare (planarPoint (a / 2) (a / 2)) 0 a := by
  ext p
  rw [closedSquare_zero, mem_coordSquare_iff, Set.mem_vadd_set]
  constructor
  · rintro ⟨⟨hx0, hxa⟩, ⟨hy0, hya⟩⟩
    refine ⟨p - planarPoint (a / 2) (a / 2), ?_, by simp [vadd_eq_add]⟩
    rw [mem_centeredSquare_iff]
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  · rintro ⟨q, hq, rfl⟩
    rw [mem_centeredSquare_iff] at hq
    simp only [vadd_eq_add, PiLp.add_apply, planarPoint_apply_zero, planarPoint_apply_one,
      Set.mem_Icc]
    exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩

private lemma exists_cos_sin_eq_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ∃ θ : ℝ, u = planarPoint (Real.cos θ) (Real.sin θ) := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hu0_abs : |u 0| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg (u 1)]
  obtain ⟨hu0_lo, hu0_hi⟩ := abs_le.mp hu0_abs
  set α := Real.arccos (u 0)
  have hcos : Real.cos α = u 0 := Real.cos_arccos hu0_lo hu0_hi
  have hsin_sq : Real.sin α ^ 2 = u 1 ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq α, hcos, hsq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hpos | hneg
  · refine ⟨α, ?_⟩
    ext i
    fin_cases i <;> simp [hcos, hpos]
  · refine ⟨-α, ?_⟩
    ext i
    fin_cases i
    · simp [Real.cos_neg, hcos]
    · simp [Real.sin_neg, hneg]

private lemma isometryEquiv_decomp (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) :
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
      (∀ p, Φ p = c + planarRot θ p) ∨
        (∀ p, Φ p = c + planarRot θ (squareSymmetry 4 p)) := by
  set c := Φ 0
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ Φ p - c
  have hTnorm : ∀ p, ‖T p‖ = ‖p‖ := fun p ↦
    calc ‖T p‖ = dist (Φ p) (Φ 0) := (dist_eq_norm (Φ p) c).symm
      _ = dist p 0 := Φ.dist_eq p 0
      _ = ‖p‖ := dist_zero_right p
  have hTdist : ∀ p q, ‖T p - T q‖ = ‖p - q‖ := fun p q ↦ by
    have hsub : T p - T q = Φ p - Φ q := by simp [T]
    rw [hsub, ← dist_eq_norm, ← dist_eq_norm]
    exact Φ.dist_eq p q
  have hTinner : ∀ p q, ⟪T p, T q⟫_ℝ = ⟪p, q⟫_ℝ := fun p q ↦ by
    have h1 := norm_sub_sq_real (T p) (T q)
    have h2 := norm_sub_sq_real p q
    rw [hTdist p q, hTnorm p, hTnorm q] at h1
    linarith
  set e₀ := planarPoint 1 0
  set e₁ := planarPoint 0 1
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have he₁ : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
    nlinarith [norm_nonneg e₁]
  have he_orth : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, e₀, e₁]
  have hu₀_norm : ‖T e₀‖ = 1 := (hTnorm e₀).trans he₀
  have hu₁_norm : ‖T e₁‖ = 1 := (hTnorm e₁).trans he₁
  have hu_orth : ⟪T e₀, T e₁⟫_ℝ = 0 := (hTinner e₀ e₁).trans he_orth
  have hT_lin : ∀ p, T p = p 0 • T e₀ + p 1 • T e₁ := fun p ↦ by
    have hp_e₀ : ⟪p, e₀⟫_ℝ = p 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, e₀]
    have hp_e₁ : ⟪p, e₁⟫_ℝ = p 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, e₁]
    have hzero : ‖T p - (p 0 • T e₀ + p 1 • T e₁)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, hu₀_norm, hu₁_norm,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs,
        inner_smul_left, inner_smul_right, hu_orth,
        inner_add_right, inner_smul_right, inner_smul_right,
        hTinner p e₀, hTinner p e₁, hp_e₀, hp_e₁, hTnorm p,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, starRingEnd_apply, star_trivial, mul_zero]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  obtain ⟨θ, hθ⟩ := exists_cos_sin_eq_of_norm_eq_one hu₀_norm
  have hrot_e₀ : T e₀ = planarRot θ e₀ := by
    rw [hθ]
    ext i
    fin_cases i <;> simp [planarRot_apply_zero, planarRot_apply_one, e₀]
  have hrot_e₁ : T e₁ = planarRot θ e₁ ∨ T e₁ = -(planarRot θ e₁) := by
    have horth' : ⟪planarPoint (Real.cos θ) (Real.sin θ), T e₁⟫_ℝ = 0 := hθ ▸ hu_orth
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth'
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, planarPoint_apply_zero,
      planarPoint_apply_one] at horth'
    have hsq1 : T e₁ 0 ^ 2 + T e₁ 1 ^ 2 = 1 := by
      have h1 : ‖T e₁‖ ^ 2 = 1 := by rw [hu₁_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hdiff : (T e₁ 0 + Real.sin θ) ^ 2 + (T e₁ 1 - Real.cos θ) ^ 2 = 0 ∨
        (T e₁ 0 - Real.sin θ) ^ 2 + (T e₁ 1 + Real.cos θ) ^ 2 = 0 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      have hdet : (T e₁ 0 + Real.sin θ) ^ 2 + (T e₁ 1 - Real.cos θ) ^ 2 =
          2 - 2 * (-Real.sin θ * T e₁ 0 + Real.cos θ * T e₁ 1) := by nlinarith
      have hdet2 : (T e₁ 0 - Real.sin θ) ^ 2 + (T e₁ 1 + Real.cos θ) ^ 2 =
          2 + 2 * (-Real.sin θ * T e₁ 0 + Real.cos θ * T e₁ 1) := by nlinarith
      have hval : (-Real.sin θ * T e₁ 0 + Real.cos θ * T e₁ 1) ^ 2 = 1 := by
        nlinarith [horth', hsq1, hsc]
      rcases sq_eq_one_iff.mp hval with hpos | hneg
      · left; linarith
      · right; linarith
    rcases hdiff with h1 | h2
    · left
      have hx : T e₁ 0 = -Real.sin θ := by
        nlinarith [sq_nonneg (T e₁ 0 + Real.sin θ), sq_nonneg (T e₁ 1 - Real.cos θ)]
      have hy : T e₁ 1 = Real.cos θ := by
        nlinarith [sq_nonneg (T e₁ 0 + Real.sin θ), sq_nonneg (T e₁ 1 - Real.cos θ)]
      ext i
      fin_cases i <;> simp [planarRot_apply_zero, planarRot_apply_one, e₁, hx, hy]
    · right
      have hx : T e₁ 0 = Real.sin θ := by
        nlinarith [sq_nonneg (T e₁ 0 - Real.sin θ), sq_nonneg (T e₁ 1 + Real.cos θ)]
      have hy : T e₁ 1 = -Real.cos θ := by
        nlinarith [sq_nonneg (T e₁ 0 - Real.sin θ), sq_nonneg (T e₁ 1 + Real.cos θ)]
      ext i
      fin_cases i <;> simp [planarRot_apply_zero, planarRot_apply_one, e₁, hx, hy]
  refine ⟨c, θ, ?_⟩
  rcases hrot_e₁ with hpos | hneg
  · left
    intro p
    have hp_decomp : p = p 0 • e₀ + p 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    have hTp : T p = planarRot θ p := by
      rw [hT_lin p, hrot_e₀, hpos, ← map_smul, ← map_smul, ← map_add, ← hp_decomp]
    calc Φ p = c + T p := by simp [T]
      _ = c + planarRot θ p := by rw [hTp]
  · right
    intro p
    have hsq_decomp : squareSymmetry 4 p = p 0 • e₀ + (-p 1) • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    have hTp : T p = planarRot θ (squareSymmetry 4 p) := by
      rw [hT_lin p, hrot_e₀, hneg, smul_neg, ← neg_smul, ← map_smul, ← map_smul, ← map_add,
        ← hsq_decomp]
    calc Φ p = c + T p := by simp [T]
      _ = c + planarRot θ (squareSymmetry 4 p) := by rw [hTp]

private lemma squareSymmetry_four_planarRot (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    squareSymmetry 4 (planarRot θ p) = planarRot (-θ) (squareSymmetry 4 p) := by
  ext i
  fin_cases i
  · simp [squareSymmetry_four_apply, planarRot_apply_zero, Real.cos_neg, Real.sin_neg]
  · simp [squareSymmetry_four_apply, planarRot_apply_one, Real.cos_neg, Real.sin_neg]
    ring

private lemma squareSymmetry_four_add (p q : EuclideanSpace ℝ (Fin 2)) :
    squareSymmetry 4 (p + q) = squareSymmetry 4 p + squareSymmetry 4 q := by
  rw [← squareSymmetryLinearIsometryEquiv_apply 4, ← squareSymmetryLinearIsometryEquiv_apply 4,
    ← squareSymmetryLinearIsometryEquiv_apply 4, map_add]

/-- Image of `closedSquare c θ a` under any planar isometry equivalence `Φ` is a `closedSquare`
of the same edge length `a` centered at `Φ c`. -/
theorem image_isometryEquiv_closedSquare
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (θ a : ℝ) :
    ∃ θ' : ℝ, Φ '' closedSquare c θ a = closedSquare (Φ c) θ' a := by
  obtain ⟨c₀, ψ, hΦ⟩ := isometryEquiv_decomp Φ
  rcases hΦ with hdir | hrefl
  · refine ⟨ψ + θ, ?_⟩
    ext y
    simp only [Set.mem_image, closedSquare_def]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨q, hq, ?_⟩
      rw [hdir (c + planarRot θ q), hdir c, map_add, add_assoc, planarRot_add]
    · rintro ⟨q, hq, rfl⟩
      refine ⟨c + planarRot θ q, ⟨q, hq, rfl⟩, ?_⟩
      rw [hdir (c + planarRot θ q), hdir c, map_add, add_assoc, planarRot_add]
  · refine ⟨ψ - θ, ?_⟩
    ext y
    simp only [Set.mem_image, closedSquare_def]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨squareSymmetry 4 q,
        (squareSymmetry_mem_centeredSquare_iff 4 a q).mpr hq, ?_⟩
      rw [hrefl (c + planarRot θ q), hrefl c, squareSymmetry_four_add, map_add,
        squareSymmetry_four_planarRot, ← planarRot_add, add_assoc]
      rfl
    · rintro ⟨q, hq, rfl⟩
      refine ⟨c + planarRot θ (squareSymmetry 4 q),
        ⟨squareSymmetry 4 q, (squareSymmetry_mem_centeredSquare_iff 4 a q).mpr hq, rfl⟩, ?_⟩
      have h44 : squareSymmetry 4 (squareSymmetry 4 q) = q := by
        ext i; fin_cases i <;> simp [squareSymmetry_four_apply]
      rw [hrefl (c + planarRot θ (squareSymmetry 4 q)), hrefl c, squareSymmetry_four_add, map_add,
        squareSymmetry_four_planarRot, h44, ← planarRot_add, add_assoc]
      rfl

/-- Predicate asserting that `S ⊆ EuclideanSpace ℝ (Fin 2)` is a closed square of side length
`a ≥ 0`. -/
def IsSquareOfSide (a : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  0 ≤ a ∧ ∃ c : EuclideanSpace ℝ (Fin 2), ∃ θ : ℝ, S = closedSquare c θ a

/-- Definitional unfolding of `EuclideanGeometry.IsSquareOfSide`. -/
theorem isSquareOfSide_def (a : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsSquareOfSide a S =
      (0 ≤ a ∧ ∃ c : EuclideanSpace ℝ (Fin 2), ∃ θ : ℝ, S = closedSquare c θ a) := rfl

/-- Characterization of `EuclideanGeometry.IsSquareOfSide`. -/
@[simp, grind =]
theorem isSquareOfSide_iff {a : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))} :
    IsSquareOfSide a S ↔
      0 ≤ a ∧ ∃ c : EuclideanSpace ℝ (Fin 2), ∃ θ : ℝ, S = closedSquare c θ a := Iff.rfl

/-- Predicate asserting that `U ⊆ EuclideanSpace ℝ (Fin 2)` is a closed unit square. -/
def IsUnitSquare (U : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsSquareOfSide 1 U

/-- Definitional unfolding of `EuclideanGeometry.IsUnitSquare`. -/
theorem isUnitSquare_def (U : Set (EuclideanSpace ℝ (Fin 2))) :
    IsUnitSquare U = IsSquareOfSide 1 U := rfl

/-- Characterization of `EuclideanGeometry.IsUnitSquare`. -/
@[simp, grind =]
theorem isUnitSquare_iff {U : Set (EuclideanSpace ℝ (Fin 2))} :
    IsUnitSquare U ↔ ∃ c : EuclideanSpace ℝ (Fin 2), ∃ θ : ℝ, U = closedSquare c θ 1 := by
  simp [IsUnitSquare, isSquareOfSide_iff]

/-- Every `closedSquare c θ a` with `0 ≤ a` satisfies `IsSquareOfSide a`. -/
theorem isSquareOfSide_closedSquare {a : ℝ} (ha : 0 ≤ a) (c : EuclideanSpace ℝ (Fin 2))
    (θ : ℝ) : IsSquareOfSide a (closedSquare c θ a) :=
  ⟨ha, c, θ, rfl⟩

/-- `centeredSquare a` with `0 ≤ a` satisfies `IsSquareOfSide a`. -/
theorem isSquareOfSide_centeredSquare {a : ℝ} (ha : 0 ≤ a) :
    IsSquareOfSide a (centeredSquare a) :=
  ⟨ha, 0, 0, (closedSquare_zero_zero a).symm⟩

/-- `coordSquare a` with `0 ≤ a` satisfies `IsSquareOfSide a`. -/
theorem isSquareOfSide_coordSquare {a : ℝ} (ha : 0 ≤ a) :
    IsSquareOfSide a (coordSquare a) :=
  ⟨ha, planarPoint (a / 2) (a / 2), 0, coordSquare_eq_closedSquare a⟩

/-- `unitCoordSquare` is a unit square. -/
theorem isUnitSquare_unitCoordSquare : IsUnitSquare unitCoordSquare := by
  rw [← coordSquare_one_eq_unitCoordSquare]
  exact isSquareOfSide_coordSquare zero_le_one

/-- `centeredSquare 1` is a unit square. -/
theorem isUnitSquare_centeredSquare : IsUnitSquare (centeredSquare 1) :=
  isSquareOfSide_centeredSquare zero_le_one

/-- Every square of side `a` is convex. -/
theorem IsSquareOfSide.convex {a : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsSquareOfSide a S) : Convex ℝ S := by
  obtain ⟨_, c, θ, rfl⟩ := hS
  exact convex_closedSquare c θ a

/-- Every square of side `a` is closed. -/
theorem IsSquareOfSide.isClosed {a : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsSquareOfSide a S) : IsClosed S := by
  obtain ⟨_, c, θ, rfl⟩ := hS
  exact isClosed_closedSquare c θ a

/-- Every square of side `a` is compact. -/
theorem IsSquareOfSide.isCompact {a : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsSquareOfSide a S) : IsCompact S := by
  obtain ⟨_, c, θ, rfl⟩ := hS
  exact isCompact_closedSquare c θ a

/-- Every square of side `a ≥ 0` is nonempty. -/
theorem IsSquareOfSide.nonempty {a : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsSquareOfSide a S) : S.Nonempty := by
  obtain ⟨ha, c, θ, rfl⟩ := hS
  exact nonempty_closedSquare ha

/-- Diameter bound for points in a square of side `a`. -/
theorem IsSquareOfSide.dist_le {a : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsSquareOfSide a S) {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S) (hq : q ∈ S) :
    dist p q ≤ Real.sqrt 2 * a := by
  obtain ⟨ha, c, θ, rfl⟩ := hS
  exact dist_le_of_mem_closedSquare ha hp hq

/-- Diameter bound for points in a unit square. -/
theorem IsUnitSquare.dist_le {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsUnitSquare U)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ U) (hq : q ∈ U) :
    dist p q ≤ Real.sqrt 2 := by
  simpa using IsSquareOfSide.dist_le hU hp hq

/-- Planar isometries preserve `IsSquareOfSide a`. -/
theorem IsSquareOfSide.image_isometryEquiv {a : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsSquareOfSide a S) (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) :
    IsSquareOfSide a (Φ '' S) := by
  obtain ⟨ha, c, θ, rfl⟩ := hS
  obtain ⟨θ', hθ'⟩ := image_isometryEquiv_closedSquare Φ c θ a
  exact ⟨ha, Φ c, θ', hθ'⟩

/-- Planar isometries preserve `IsUnitSquare`. -/
theorem IsUnitSquare.image_isometryEquiv {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsUnitSquare U) (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) :
    IsUnitSquare (Φ '' U) :=
  IsSquareOfSide.image_isometryEquiv hU Φ

/-- Any square of side length `a` is the image of `coordSquare a` under a planar isometry
equivalence. -/
theorem IsSquareOfSide.exists_isometryEquiv_coordSquare {a : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsSquareOfSide a S) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2), Φ '' S = coordSquare a := by
  obtain ⟨_, c, θ, rfl⟩ := hS
  let Φ₁ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
    (IsometryEquiv.vaddConst (-c)).trans (planarRot (-θ)).toIsometryEquiv
  let Φ₂ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
    IsometryEquiv.vaddConst (planarPoint (a / 2) (a / 2))
  refine ⟨Φ₁.trans Φ₂, ?_⟩
  rw [coordSquare_eq_closedSquare, closedSquare_zero]
  ext y
  simp only [Set.mem_image, IsometryEquiv.trans_apply, Φ₁, Φ₂, IsometryEquiv.vaddConst_apply,
    vadd_eq_add, LinearIsometryEquiv.coe_toIsometryEquiv, mem_closedSquare_iff, Set.mem_vadd_set]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨planarRot (-θ) (p + -c), ?_, add_comm _ _⟩
    simpa [sub_eq_add_neg] using hp
  · rintro ⟨q, hq, rfl⟩
    refine ⟨c + planarRot θ q, ?_, ?_⟩
    · simpa [add_sub_cancel_left, ← planarRot_add] using hq
    · have hrot : planarRot (-θ) (c + planarRot θ q + -c) = q := by
        rw [add_comm c (planarRot θ q), add_assoc, add_neg_cancel, add_zero, ← planarRot_add,
          neg_add_cancel, planarRot_zero]
        rfl
      rw [hrot, add_comm]

/-- Any two squares of the same side length `a` are related by a global planar isometry
equivalence and hence are congruent. -/
theorem IsSquareOfSide.exists_isometryEquiv_eq {a : ℝ}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} (h₁ : IsSquareOfSide a S₁)
    (h₂ : IsSquareOfSide a S₂) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2), Φ '' S₁ = S₂ := by
  obtain ⟨Φ₁, hΦ₁⟩ := h₁.exists_isometryEquiv_coordSquare
  obtain ⟨Φ₂, hΦ₂⟩ := h₂.exists_isometryEquiv_coordSquare
  refine ⟨Φ₁.trans Φ₂.symm, ?_⟩
  ext x
  simp only [Set.mem_image, IsometryEquiv.trans_apply]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp1 : Φ₁ p ∈ coordSquare a := hΦ₁ ▸ ⟨p, hp, rfl⟩
    rw [← hΦ₂] at hp1
    obtain ⟨q, hq, hqeq⟩ := hp1
    simpa [← hqeq] using hq
  · intro hx
    have hx2 : Φ₂ x ∈ coordSquare a := hΦ₂ ▸ ⟨x, hx, rfl⟩
    rw [← hΦ₁] at hx2
    obtain ⟨p, hp, hpeq⟩ := hx2
    exact ⟨p, hp, by rw [hpeq, Φ₂.symm_apply_apply]⟩

/-- Any two squares of the same side length `a` are congruent. -/
theorem IsSquareOfSide.areCongruent {a : ℝ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (h₁ : IsSquareOfSide a S₁) (h₂ : IsSquareOfSide a S₂) : S₁.AreCongruent S₂ := by
  obtain ⟨Φ, hΦ⟩ := h₁.exists_isometryEquiv_eq h₂
  rw [← hΦ]
  exact Set.AreCongruent.of_isometry Φ.isometry Φ.injective

/-- Two squares of the same side length are congruent in side length: equality of `closedSquare`
sets with nonnegative sides implies equality of side lengths. -/
theorem eq_of_closedSquare_eq {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {θ₁ θ₂ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (heq : closedSquare c₁ θ₁ a = closedSquare c₂ θ₂ b) :
    a = b := by
  have hle : ∀ {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {θ₁ θ₂ a b : ℝ},
      0 ≤ a → 0 ≤ b → closedSquare c₁ θ₁ a ⊆ closedSquare c₂ θ₂ b → a ≤ b := by
    intro c₁ c₂ θ₁ θ₂ a b ha hb hsub
    set p₁ := c₁ + planarRot θ₁ (planarPoint (a / 2) (a / 2))
    set p₂ := c₁ + planarRot θ₁ (planarPoint (-a / 2) (-a / 2))
    have hp₁ : p₁ ∈ closedSquare c₂ θ₂ b := hsub <| by
      rw [mem_closedSquare_iff, add_sub_cancel_left, ← planarRot_add, neg_add_cancel,
        planarRot_zero, LinearIsometryEquiv.coe_refl, id_eq, mem_centeredSquare_iff]
      simp only [planarPoint_apply_zero, planarPoint_apply_one, Set.mem_Icc]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hp₂ : p₂ ∈ closedSquare c₂ θ₂ b := hsub <| by
      rw [mem_closedSquare_iff, add_sub_cancel_left, ← planarRot_add, neg_add_cancel,
        planarRot_zero, LinearIsometryEquiv.coe_refl, id_eq, mem_centeredSquare_iff]
      simp only [planarPoint_apply_zero, planarPoint_apply_one, Set.mem_Icc]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hdist_eq : dist p₁ p₂ = Real.sqrt 2 * a := by
      rw [dist_eq_norm]
      have hdiff : p₁ - p₂ = planarRot θ₁ (planarPoint a a) := by
        simp only [p₁, p₂, add_sub_add_left_eq_sub, ← map_sub]
        congr 1
        ext i; fin_cases i <;> simp <;> ring
      have hzero : (0 : EuclideanSpace ℝ (Fin 2)) = planarPoint 0 0 := by
        ext i; fin_cases i <;> simp
      rw [hdiff, (planarRot θ₁).norm_map, ← dist_zero_right, hzero, dist_planarPoint]
      simp only [sub_zero, ← two_mul]
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq ha]
    have hle_dist := dist_le_of_mem_closedSquare hb hp₁ hp₂
    rw [hdist_eq] at hle_dist
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  exact le_antisymm (hle ha hb heq.subset) (hle hb ha heq.symm.subset)

/-- Predicate asserting that two squares `S` and `U` have parallel sides. -/
def SquaresHaveParallelSides (S U : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ c₁ c₂ : EuclideanSpace ℝ (Fin 2), ∃ θ a b : ℝ,
    0 < a ∧ 0 < b ∧ S = closedSquare c₁ θ a ∧ U = closedSquare c₂ θ b

/-- Definitional unfolding of `EuclideanGeometry.SquaresHaveParallelSides`. -/
theorem squaresHaveParallelSides_def (S U : Set (EuclideanSpace ℝ (Fin 2))) :
    SquaresHaveParallelSides S U =
      ∃ c₁ c₂ : EuclideanSpace ℝ (Fin 2), ∃ θ a b : ℝ,
        0 < a ∧ 0 < b ∧ S = closedSquare c₁ θ a ∧ U = closedSquare c₂ θ b := rfl

private theorem smul_closedSquare_of_pos (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) {a r : ℝ}
    (hr : 0 < r) (v : EuclideanSpace ℝ (Fin 2)) :
    v +ᵥ r • closedSquare c θ a = closedSquare (v + r • c) θ (r * a) := by
  ext y
  simp only [Set.mem_vadd_set, Set.mem_smul_set, mem_closedSquare_iff, mem_centeredSquare_iff_abs,
    vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨p, ⟨hp0, hp1⟩, rfl⟩, rfl⟩
    have hsub : v + r • p - (v + r • c) = r • (p - c) := by rw [smul_sub]; abel
    rw [hsub, map_smul, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      abs_mul, abs_mul, abs_of_pos hr]
    constructor
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hp0 hr.le
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hp1 hr.le
  · rintro ⟨hy0, hy1⟩
    refine ⟨r • (c + planarRot θ (r⁻¹ • planarRot (-θ) (y - (v + r • c)))),
      ⟨c + planarRot θ (r⁻¹ • planarRot (-θ) (y - (v + r • c))), ?_, rfl⟩, ?_⟩
    · rw [add_sub_cancel_left, ← planarRot_add, neg_add_cancel, planarRot_zero]
      simp only [LinearIsometryEquiv.coe_refl, id_eq, PiLp.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hr)]
      constructor
      · have hle : |planarRot (-θ) (y - (v + r • c)) 0| ≤ r * (a / 2) := by
          simpa [mul_div_assoc] using hy0
        calc r⁻¹ * |planarRot (-θ) (y - (v + r • c)) 0|
            ≤ r⁻¹ * (r * (a / 2)) := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hr).le
          _ = a / 2 := by field_simp [hr.ne']
      · have hle : |planarRot (-θ) (y - (v + r • c)) 1| ≤ r * (a / 2) := by
          simpa [mul_div_assoc] using hy1
        calc r⁻¹ * |planarRot (-θ) (y - (v + r • c)) 1|
            ≤ r⁻¹ * (r * (a / 2)) := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hr).le
          _ = a / 2 := by field_simp [hr.ne']
    · rw [smul_add, map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
        ← planarRot_add, add_neg_cancel, planarRot_zero, LinearIsometryEquiv.coe_refl, id_eq]
      abel

/-- For positive-side squares `S` and `U`, having parallel sides is equivalent to being positively
homothetic (`PaperLib.Convex.IsHomotheticSet`). -/
theorem squaresHaveParallelSides_iff_isHomotheticSet {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {S U : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsSquareOfSide a S)
    (hU : IsSquareOfSide b U) :
    SquaresHaveParallelSides S U ↔ PaperLib.Convex.IsHomotheticSet S U := by
  obtain ⟨_, c₁, θ₁, rfl⟩ := hS
  obtain ⟨_, c₂, θ₂, rfl⟩ := hU
  constructor
  · rintro ⟨c₁', c₂', θ, a', b', ha', hb', hS', hU'⟩
    have haeq : a = a' := eq_of_closedSquare_eq ha.le ha'.le hS'
    have hbeq : b = b' := eq_of_closedSquare_eq hb.le hb'.le hU'
    subst haeq; subst hbeq
    refine ⟨c₂' - (b / a) • c₁', b / a, div_pos hb ha, ?_⟩
    rw [hS', hU', smul_closedSquare_of_pos c₁' θ (div_pos hb ha)]
    congr 1
    · abel
    · field_simp [ha.ne']
  · rintro ⟨v, r, hr, hU'⟩
    rw [smul_closedSquare_of_pos c₁ θ₁ hr v] at hU'
    have hside : b = r * a := eq_of_closedSquare_eq hb.le (mul_pos hr ha).le hU'
    refine ⟨c₁, v + r • c₁, θ₁, a, r * a, ha, mul_pos hr ha, rfl, hU'⟩

end PlanarSquares

end EuclideanGeometry
