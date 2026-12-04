module

public import PaperLib.Geometry.Convex.JohnEllipsoid.Basic
public import PaperLib.Geometry.Convex.NonSymmetricJohn
public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Convex.Zonoid.EllipsoidSandwich
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Geometry.Convex.JohnUniqueness
import PaperLib.MeasureTheory.Integral.BrascampLieb
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# John Contact-Point Decomposition, Sharp Inclusion Ratios, and Multiplicative Banach–Mazur Distance

This module formalizes John's contact-point characterization of the unit-ball John position
(`ConvexBody.IsJohnDecomposition`), proves necessity and sufficiency via an eigenvalue-trace
log-inequality argument, deduces the sharp `√n` (origin-symmetric) and `n` / `-n` (general)
inclusion ratios, develops the affine multiplicative Banach–Mazur distance
`ConvexBody.multBanachMazurDist` together with its bridge to the linear symmetric
`ConvexBody.banachMazurDist`, establishes the John Banach–Mazur distance bounds (`√n`, `n`, `n²`),
and provides explicit sharpness witnesses (the unit ball, the planar unit square, and the planar
equilateral triangle).

## Main declarations

- **John contact-point decomposition**: `ConvexBody.IsJohnDecomposition`,
  `ConvexBody.isJohnDecomposition_def`, `ConvexBody.isJohnDecomposition_iff`,
  `ConvexBody.IsJohnDecomposition.mem_body`, `ConvexBody.IsJohnDecomposition.mem_sphere`,
  `ConvexBody.IsJohnDecomposition.support_le_one`, `ConvexBody.IsJohnDecomposition.weights_pos`,
  `ConvexBody.IsJohnDecomposition.sum_weights_smul_eq_zero`,
  `ConvexBody.IsJohnDecomposition.sum_rankOne_eq_id`,
  `ConvexBody.IsJohnDecomposition.mem_frontier`,
  `ConvexBody.IsJohnDecomposition.mem_johnContactSet`,
  `ConvexBody.IsJohnDecomposition.sum_weights_inner_sq`,
  `ConvexBody.IsJohnDecomposition.sum_weights_eq_dim`,
  `ConvexBody.IsJohnEllipsoid.exists_isJohnDecomposition`,
  `ConvexBody.isJohnEllipsoid_unitBall_of_isJohnDecomposition`,
  `ConvexBody.isJohnEllipsoid_unitBall_iff_exists_isJohnDecomposition`.
- **Sharp inclusion ratios**:
  `ConvexBody.IsJohnDecomposition.norm_le_sqrt_dim_of_isOriginSymmetric`,
  `ConvexBody.IsJohnEllipsoid.unitBall_subset_and_subset_sqrt_dim`,
  `ConvexBody.IsJohnEllipsoid.unitBall_subset_and_subset_closedBall_sqrt_dim`,
  `ConvexBody.IsJohnDecomposition.norm_le_dim`,
  `ConvexBody.IsJohnEllipsoid.unitBall_subset_and_subset_neg_dim_smul`,
  `ConvexBody.IsJohnEllipsoid.unitBall_subset_and_subset_dim_smul`,
  `ConvexBody.IsJohnEllipsoid.unitBall_subset_and_subset_closedBall_dim`,
  `ConvexBody.exists_mapAffine_sandwich_sqrt_dim_of_isOriginSymmetric`,
  `ConvexBody.exists_mapAffine_sandwich_neg_dim`.
- **Multiplicative Banach–Mazur distance**: `ConvexBody.multBanachMazurSet`,
  `ConvexBody.multBanachMazurSet_def`, `ConvexBody.mem_multBanachMazurSet_iff`,
  `ConvexBody.multBanachMazurDist`, `ConvexBody.multBanachMazurDist_def`,
  `ConvexBody.bddBelow_multBanachMazurSet`, `ConvexBody.nonempty_multBanachMazurSet`,
  `ConvexBody.multBanachMazurDist_le_of_sandwich`, `ConvexBody.one_le_multBanachMazurDist`,
  `ConvexBody.multBanachMazurDist_self`, `ConvexBody.multBanachMazurSet_comm`,
  `ConvexBody.multBanachMazurDist_comm`, `ConvexBody.multBanachMazurDist_triangle`,
  `ConvexBody.multBanachMazurDist_mapAffine_left`,
  `ConvexBody.multBanachMazurDist_mapAffine_right`,
  `ConvexBody.multBanachMazurDist_le_banachMazurDist`,
  `ConvexBody.multBanachMazurSet_eq_banachMazurSet_of_isOriginSymmetric`,
  `ConvexBody.multBanachMazurDist_eq_banachMazurDist_of_isOriginSymmetric`,
  `ConvexBody.multBanachMazurDist_closedBall_le_sqrt_dim`,
  `ConvexBody.multBanachMazurDist_closedBall_le_dim`,
  `ConvexBody.multBanachMazurDist_le_dim_of_isOriginSymmetric`,
  `ConvexBody.multBanachMazurDist_le_dim_sq`.
- **Sharpness witnesses**: `ConvexBody.exists_isJohnDecomposition_unitBall`,
  `ConvexBody.isJohnDecomposition_unitSquareEuclideanFinTwo`,
  `ConvexBody.isJohnEllipsoid_unitSquareEuclideanFinTwo`,
  `ConvexBody.multBanachMazurDist_unitSquareEuclideanFinTwo_closedBall`,
  `ConvexBody.exists_mem_unitSquareEuclideanFinTwo_norm_eq_sqrt_two`,
  `ConvexBody.equilateralTriangleEuclideanFinTwo`,
  `ConvexBody.coe_equilateralTriangleEuclideanFinTwo`,
  `ConvexBody.mem_equilateralTriangleEuclideanFinTwo`,
  `ConvexBody.isJohnDecomposition_equilateralTriangleEuclideanFinTwo`,
  `ConvexBody.isJohnEllipsoid_equilateralTriangleEuclideanFinTwo`,
  `ConvexBody.exists_mem_equilateralTriangleEuclideanFinTwo_norm_eq_two`.

All results are proved under standard Lean axioms.
-/

public section

open InnerProductSpace MeasureTheory Metric Module Set
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### John's contact-point decomposition (`ConvexBody.IsJohnDecomposition`) -/

section JohnDecomposition

variable {n m : ℕ}

/-- A John contact-point decomposition of a convex body `K ⊆ ℝⁿ` relative to the closed unit ball:
unit contact vectors `u i ∈ K` with supporting inner-product bound `⟪x, u i⟫ ≤ 1` on `K` and
strictly positive weights `c i` satisfying `∑ c i • u i = 0` and the rank-one decomposition of
the identity `∑ (c i * ⟪u i, x⟫) • u i = x`. -/
def IsJohnDecomposition (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u : Fin m → EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ) : Prop :=
  (∀ i, u i ∈ K) ∧
  (∀ i, ‖u i‖ = 1) ∧
  (∀ i, ∀ x ∈ K, ⟪x, u i⟫_ℝ ≤ 1) ∧
  (∀ i, 0 < c i) ∧
  (∑ i, c i • u i = 0) ∧
  (∀ x : EuclideanSpace ℝ (Fin n), ∑ i, (c i * ⟪u i, x⟫_ℝ) • u i = x)

/-- Definitional equality for `ConvexBody.IsJohnDecomposition`. -/
theorem isJohnDecomposition_def (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u : Fin m → EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ) :
    K.IsJohnDecomposition u c =
      ((∀ i, u i ∈ K) ∧ (∀ i, ‖u i‖ = 1) ∧ (∀ i, ∀ x ∈ K, ⟪x, u i⟫_ℝ ≤ 1) ∧
        (∀ i, 0 < c i) ∧ (∑ i, c i • u i = 0) ∧
        (∀ x : EuclideanSpace ℝ (Fin n), ∑ i, (c i * ⟪u i, x⟫_ℝ) • u i = x)) := by rfl

/-- Characterization of `ConvexBody.IsJohnDecomposition`. -/
@[simp, grind =]
theorem isJohnDecomposition_iff {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {u : Fin m → EuclideanSpace ℝ (Fin n)} {c : Fin m → ℝ} :
    K.IsJohnDecomposition u c ↔
      (∀ i, u i ∈ K) ∧ (∀ i, ‖u i‖ = 1) ∧ (∀ i, ∀ x ∈ K, ⟪x, u i⟫_ℝ ≤ 1) ∧
        (∀ i, 0 < c i) ∧ (∑ i, c i • u i = 0) ∧
        (∀ x : EuclideanSpace ℝ (Fin n), ∑ i, (c i * ⟪u i, x⟫_ℝ) • u i = x) := by rfl

variable {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
  {u : Fin m → EuclideanSpace ℝ (Fin n)} {c : Fin m → ℝ}

/-- Every contact vector in a John decomposition lies in `K`. -/
theorem IsJohnDecomposition.mem_body (h : K.IsJohnDecomposition u c) (i : Fin m) : u i ∈ K :=
  h.1 i

/-- Every contact vector in a John decomposition has unit Euclidean norm. -/
theorem IsJohnDecomposition.mem_sphere (h : K.IsJohnDecomposition u c) (i : Fin m) : ‖u i‖ = 1 :=
  h.2.1 i

/-- Every contact vector in a John decomposition defines a supporting half-space `⟪·, u i⟫ ≤ 1`. -/
theorem IsJohnDecomposition.support_le_one (h : K.IsJohnDecomposition u c) (i : Fin m)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) : ⟪x, u i⟫_ℝ ≤ 1 := h.2.2.1 i x hx

/-- Every weight in a John decomposition is strictly positive. -/
theorem IsJohnDecomposition.weights_pos (h : K.IsJohnDecomposition u c) (i : Fin m) : 0 < c i :=
  h.2.2.2.1 i

/-- The weighted contact vectors sum to zero. -/
theorem IsJohnDecomposition.sum_weights_smul_eq_zero (h : K.IsJohnDecomposition u c) :
    ∑ i, c i • u i = 0 := h.2.2.2.2.1

/-- The weighted rank-one projections onto the contact vectors resolve the identity. -/
theorem IsJohnDecomposition.sum_rankOne_eq_id (h : K.IsJohnDecomposition u c)
    (x : EuclideanSpace ℝ (Fin n)) : ∑ i, (c i * ⟪u i, x⟫_ℝ) • u i = x := h.2.2.2.2.2 x

/-- Every contact vector in a John decomposition lies on the topological boundary of `K`. -/
theorem IsJohnDecomposition.mem_frontier (h : K.IsJohnDecomposition u c) (i : Fin m) :
    u i ∈ frontier (K : Set (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨subset_closure (h.mem_body i), fun hint ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior (u i) hint
  have hmem : u i + (r / 2) • u i ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), h.mem_sphere i, mul_one]
    linarith
  have hle : ⟪u i + (r / 2) • u i, u i⟫_ℝ ≤ 1 := h.support_le_one i hmem
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    h.mem_sphere i] at hle
  linarith

/-- Every contact vector in a John decomposition belongs to `Convex.johnContactSet K`. -/
theorem IsJohnDecomposition.mem_johnContactSet (h : K.IsJohnDecomposition u c) (i : Fin m) :
    u i ∈ Convex.johnContactSet (K : Set (EuclideanSpace ℝ (Fin n))) :=
  Convex.mem_johnContactSet_iff.2 ⟨h.mem_sphere i, fun _ hx ↦ h.support_le_one i hx⟩

/-- Parseval identity for a John contact-point decomposition: `∑ c_i ⟪u_i, x⟫² = ‖x‖²`. -/
theorem IsJohnDecomposition.sum_weights_inner_sq (h : K.IsJohnDecomposition u c)
    (x : EuclideanSpace ℝ (Fin n)) : ∑ i, c i * ⟪u i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 :=
  (MeasureTheory.forall_sum_smul_inner_smul_eq_iff_norm_sq c u).1 h.sum_rankOne_eq_id x

/-- Trace identity for a John contact-point decomposition: `∑ c_i = n`. -/
theorem IsJohnDecomposition.sum_weights_eq_dim (h : K.IsJohnDecomposition u c) :
    ∑ i, c i = n := by
  have hsum := MeasureTheory.sum_eq_finrank_of_forall_sum_smul_inner_smul_eq
    h.sum_rankOne_eq_id h.mem_sphere
  simpa [finrank_euclideanSpace_fin] using hsum

/-- **John's theorem (necessity).** If the closed unit ball is the John ellipsoid of `K`, then `K`
admits a John contact-point decomposition. -/
theorem IsJohnEllipsoid.exists_isJohnDecomposition
    (hJ : K.IsJohnEllipsoid (Ellipsoid.unitBall n)) :
    ∃ (m : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ),
      K.IsJohnDecomposition u c := by
  have hPos : Convex.IsAffineJohnPosition (K : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← Convex.isJohnEllipsoid_closedBall_one_iff, ← Ellipsoid.toSet_unitBall n]
    exact (isJohnEllipsoid_iff_convex_isJohnEllipsoid K (Ellipsoid.unitBall n)).1 hJ
  obtain ⟨m, u, c, hu, hc, _, hdecomp, hzero⟩ :=
    hPos.exists_sum_rankOne_eq_id_and_sum_eq_zero K.convex K.isCompact
  refine ⟨m, u, c, fun i ↦ ?_, fun i ↦ (Convex.mem_johnContactSet_iff.1 (hu i)).1,
    fun i x hx ↦ (Convex.mem_johnContactSet_iff.1 (hu i)).2 x hx, hc, hzero, fun x ↦ ?_⟩
  · exact hPos.closedBall_subset
      (mem_closedBall_zero_iff.2 (Convex.mem_johnContactSet_iff.1 (hu i)).1.le)
  · have hx := DFunLike.congr_fun hdecomp x
    simpa [sum_apply, smul_apply, rankOne_apply, smul_smul] using hx

private theorem det_le_one_of_isJohnDecomposition
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} {u : Fin m → EuclideanSpace ℝ (Fin n)}
    {c : Fin m → ℝ} (hD : K.IsJohnDecomposition u c) {ℰ' : Ellipsoid n}
    (hsub : ℰ'.toConvexBody ≤ K) : LinearMap.det ℰ'.linear ≤ 1 := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  set A := ℰ'.linear
  set b := ℰ'.isSymmetric.eigenvectorBasis hn
  set lam := ℰ'.isSymmetric.eigenvalues hn
  have hlam_pos : ∀ j, 0 < lam j := fun j ↦ by
    have hne : (b j : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ by
      have h1 := b.orthonormal.1 j
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have hpos := ℰ'.posDef (b j) hne
    have hAb : A (b j) = lam j • b j := ℰ'.isSymmetric.apply_eigenvectorBasis hn j
    rwa [hAb, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]
      at hpos
  have hdet_eq : LinearMap.det A = ∏ j, lam j := by
    rw [← LinearMap.det_toMatrix b.toBasis]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis A = Matrix.diagonal lam := by
      ext i j
      have hAb : A (b j) = lam j • b j := ℰ'.isSymmetric.apply_eigenvectorBasis hn j
      by_cases hij : i = j
      · subst hij
        simp [LinearMap.toMatrix_apply, hAb]
      · simp [hij, LinearMap.toMatrix_apply, hAb]
    rw [hmat, Matrix.det_diagonal]
  have hquad : ∀ x : EuclideanSpace ℝ (Fin n), ⟪A x, x⟫_ℝ = ∑ j, lam j * ⟪b j, x⟫_ℝ ^ 2 := by
    intro x
    have hx : ∑ j, ⟪b j, x⟫_ℝ • b j = x := b.sum_repr' x
    have hAx : A x = ∑ j, (lam j * ⟪b j, x⟫_ℝ) • b j := by
      conv_lhs => rw [← hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, ℰ'.isSymmetric.apply_eigenvectorBasis hn j, smul_smul, mul_comm]
      rfl
    rw [hAx, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left]
    ring
  have htr_le : ∑ j, lam j ≤ n := by
    have hstep : ∀ i : Fin m, ⟪ℰ'.center, u i⟫_ℝ + ⟪A (u i), u i⟫_ℝ ≤ 1 := by
      intro i
      have hmem : ℰ'.center + A (u i) ∈ K :=
        hsub (ℰ'.mem_toConvexBody_iff.2
          (ℰ'.mem_toSet_iff.2 ⟨u i, mem_closedBall_zero_iff.2 (hD.mem_sphere i).le, rfl⟩))
      simpa [inner_add_left] using hD.support_le_one i hmem
    have hsum_le :
        ∑ i, c i * (⟪ℰ'.center, u i⟫_ℝ + ⟪A (u i), u i⟫_ℝ) ≤ ∑ i, c i := by
      calc ∑ i, c i * (⟪ℰ'.center, u i⟫_ℝ + ⟪A (u i), u i⟫_ℝ)
          ≤ ∑ i, c i * 1 :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hstep i) (hD.weights_pos i).le
        _ = ∑ i, c i := by simp
    have hzero : ∑ i, c i * ⟪ℰ'.center, u i⟫_ℝ = 0 := by
      calc ∑ i, c i * ⟪ℰ'.center, u i⟫_ℝ
          = ⟪ℰ'.center, ∑ i, c i • u i⟫_ℝ := by
              rw [inner_sum]
              exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm
        _ = 0 := by rw [hD.sum_weights_smul_eq_zero, inner_zero_right]
    have hquad_sum : ∑ i, c i * ⟪A (u i), u i⟫_ℝ = ∑ j, lam j := by
      calc ∑ i, c i * ⟪A (u i), u i⟫_ℝ
          = ∑ i, c i * ∑ j, lam j * ⟪b j, u i⟫_ℝ ^ 2 := by
              exact Finset.sum_congr rfl fun i _ ↦ by rw [hquad (u i)]
        _ = ∑ i, ∑ j, lam j * (c i * ⟪u i, b j⟫_ℝ ^ 2) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [real_inner_comm (b j) (u i)]
              ring
        _ = ∑ j, ∑ i, lam j * (c i * ⟪u i, b j⟫_ℝ ^ 2) := Finset.sum_comm
        _ = ∑ j, lam j * ∑ i, c i * ⟪u i, b j⟫_ℝ ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ j, lam j * ‖(b j : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hD.sum_weights_inner_sq (b j)]
        _ = ∑ j, lam j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [b.orthonormal.1 j, one_pow, mul_one]
    have hsplit :
        ∑ i, c i * (⟪ℰ'.center, u i⟫_ℝ + ⟪A (u i), u i⟫_ℝ) =
          (∑ i, c i * ⟪ℰ'.center, u i⟫_ℝ) + ∑ i, c i * ⟪A (u i), u i⟫_ℝ := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, hzero, zero_add, hquad_sum, hD.sum_weights_eq_dim] at hsum_le
    exact hsum_le
  have hlog : Real.log (LinearMap.det A) ≤ 0 := by
    rw [hdet_eq, Real.log_prod fun j _ ↦ (hlam_pos j).ne']
    calc ∑ j, Real.log (lam j)
        ≤ ∑ j, (lam j - 1) :=
          Finset.sum_le_sum fun j _ ↦ Real.log_le_sub_one_of_pos (hlam_pos j)
      _ = (∑ j, lam j) - n := by simp [Finset.sum_sub_distrib]
      _ ≤ 0 := sub_nonpos.2 htr_le
  have hdet_pos : 0 < LinearMap.det A := ℰ'.det_pos
  have hexp := Real.exp_le_exp.2 hlog
  rwa [Real.exp_log hdet_pos, Real.exp_zero] at hexp

/-- **John's theorem (sufficiency).** If the closed unit ball is contained in `K` and `K` admits a
John contact-point decomposition, then the closed unit ball is the John ellipsoid of `K`. -/
theorem isJohnEllipsoid_unitBall_of_isJohnDecomposition
    (hsub : (Ellipsoid.unitBall n).toConvexBody ≤ K)
    (hD : K.IsJohnDecomposition u c) :
    K.IsJohnEllipsoid (Ellipsoid.unitBall n) := by
  refine isJohnEllipsoid_iff.2 ⟨hsub, fun ℰ' hℰ' ↦ ?_⟩
  rw [ℰ'.volumeReal_toSet, (Ellipsoid.unitBall n).volumeReal_toSet,
    Ellipsoid.linear_unitBall, LinearMap.det_id, one_mul]
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg (det_le_one_of_isJohnDecomposition hD hℰ')

/-- **John's contact-point characterization.** The closed unit ball is the John ellipsoid of `K` if
and only if it is contained in `K` and `K` admits a John contact-point decomposition. -/
theorem isJohnEllipsoid_unitBall_iff_exists_isJohnDecomposition
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    K.IsJohnEllipsoid (Ellipsoid.unitBall n) ↔
      (Ellipsoid.unitBall n).toConvexBody ≤ K ∧
        ∃ (m : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ),
          K.IsJohnDecomposition u c := by
  refine ⟨fun hJ ↦ ⟨(isJohnEllipsoid_iff.1 hJ).1, hJ.exists_isJohnDecomposition⟩, ?_⟩
  rintro ⟨hsub, m, u, c, hD⟩
  exact isJohnEllipsoid_unitBall_of_isJohnDecomposition hsub hD

end JohnDecomposition

/-! ### Sharp inclusion ratios (`√n` symmetric, `n` / `-n` general) -/

section InclusionRatios

variable {n m : ℕ}

/-- Every point of an origin-symmetric convex body admitting a John decomposition satisfies
`‖x‖ ≤ √n`. -/
theorem IsJohnDecomposition.norm_le_sqrt_dim_of_isOriginSymmetric
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} {u : Fin m → EuclideanSpace ℝ (Fin n)}
    {c : Fin m → ℝ} (hSym : K.IsOriginSymmetric) (hD : K.IsJohnDecomposition u c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) :
    ‖x‖ ≤ Real.sqrt n := by
  have hsq : ‖x‖ ^ 2 ≤ n := by
    calc ‖x‖ ^ 2
        = ∑ i, c i * ⟪u i, x⟫_ℝ ^ 2 := (hD.sum_weights_inner_sq x).symm
      _ ≤ ∑ i, c i * 1 := by
          refine Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left ?_ (hD.weights_pos i).le
          have h1 : ⟪u i, x⟫_ℝ ≤ 1 := by
            rw [real_inner_comm]
            exact hD.support_le_one i hx
          have h2 : -1 ≤ ⟪u i, x⟫_ℝ := by
            have hneg : ⟪-x, u i⟫_ℝ ≤ 1 := hD.support_le_one i (hSym.neg_mem hx)
            rw [inner_neg_left, real_inner_comm] at hneg
            linarith
          nlinarith
      _ = n := by simp [hD.sum_weights_eq_dim]
  exact Real.le_sqrt_of_sq_le hsq

/-- Sharp `√n` sandwich for an origin-symmetric convex body in John position. -/
theorem IsJohnEllipsoid.unitBall_subset_and_subset_sqrt_dim
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hSym : K.IsOriginSymmetric)
    (hJ : K.IsJohnEllipsoid (Ellipsoid.unitBall n)) :
    (Ellipsoid.unitBall n).toSet ⊆ (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      (K : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Real.sqrt n) • (Ellipsoid.unitBall n).toSet := by
  obtain ⟨m, u, c, hD⟩ := hJ.exists_isJohnDecomposition
  refine ⟨fun x hx ↦ (isJohnEllipsoid_iff.1 hJ).1 (Ellipsoid.mem_toConvexBody_iff.2 hx),
    fun x hx ↦ ?_⟩
  have hnorm : ‖x‖ ≤ Real.sqrt n := hD.norm_le_sqrt_dim_of_isOriginSymmetric hSym hx
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, Real.sqrt_zero] at hnorm ⊢
    have hx0 : x = 0 := norm_le_zero_iff.1 hnorm
    refine ⟨0, ?_, by simp [hx0]⟩
    rw [Ellipsoid.toSet_unitBall]
    exact mem_closedBall_self zero_le_one
  · have hpos : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
    refine ⟨(Real.sqrt n)⁻¹ • x, ?_, smul_inv_smul₀ hpos.ne' x⟩
    rw [Ellipsoid.toSet_unitBall, mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
    exact inv_mul_le_one₀ hpos |>.2 hnorm

/-- Closed-ball form of the sharp `√n` sandwich for an origin-symmetric convex body in John
position. -/
theorem IsJohnEllipsoid.unitBall_subset_and_subset_closedBall_sqrt_dim
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hSym : K.IsOriginSymmetric)
    (hJ : K.IsJohnEllipsoid (Ellipsoid.unitBall n)) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      (K : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall 0 (Real.sqrt n) := by
  obtain ⟨m, u, c, hD⟩ := hJ.exists_isJohnDecomposition
  refine ⟨fun x hx ↦ (isJohnEllipsoid_iff.1 hJ).1
    (Ellipsoid.mem_toConvexBody_iff.2 (by rwa [Ellipsoid.toSet_unitBall])),
    fun x hx ↦ mem_closedBall_zero_iff.2
      (hD.norm_le_sqrt_dim_of_isOriginSymmetric hSym hx)⟩

/-- Every point of a (not necessarily symmetric) convex body admitting a John decomposition
satisfies `‖x‖ ≤ n`. -/
theorem IsJohnDecomposition.norm_le_dim
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} {u : Fin m → EuclideanSpace ℝ (Fin n)}
    {c : Fin m → ℝ} (hD : K.IsJohnDecomposition u c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) :
    ‖x‖ ≤ n := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · set v : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
    have hxv : ⟪x, v⟫_ℝ = ‖x‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0), one_mul]
    have hsum_v : ∑ i, c i * ⟪u i, v⟫_ℝ = 0 := by
      calc ∑ i, c i * ⟪u i, v⟫_ℝ
          = ⟪∑ i, c i • u i, v⟫_ℝ := by
              rw [sum_inner]
              exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
        _ = 0 := by rw [hD.sum_weights_smul_eq_zero, inner_zero_left]
    have hsum_x : ∑ i, c i * ⟪u i, x⟫_ℝ = 0 := by
      calc ∑ i, c i * ⟪u i, x⟫_ℝ
          = ⟪∑ i, c i • u i, x⟫_ℝ := by
              rw [sum_inner]
              exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
        _ = 0 := by rw [hD.sum_weights_smul_eq_zero, inner_zero_left]
    have hdecomp : ‖x‖ = ∑ i, c i * (1 - ⟪u i, x⟫_ℝ) * (-⟪u i, v⟫_ℝ) := by
      calc ‖x‖ = ⟪x, v⟫_ℝ := hxv.symm
        _ = ⟪∑ i, (c i * ⟪u i, x⟫_ℝ) • u i, v⟫_ℝ := by rw [hD.sum_rankOne_eq_id x]
        _ = ∑ i, c i * ⟪u i, x⟫_ℝ * ⟪u i, v⟫_ℝ := by
              rw [sum_inner]
              exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
        _ = (∑ i, c i * ⟪u i, x⟫_ℝ * ⟪u i, v⟫_ℝ) - ∑ i, c i * ⟪u i, v⟫_ℝ := by
              rw [hsum_v, sub_zero]
        _ = ∑ i, c i * (1 - ⟪u i, x⟫_ℝ) * (-⟪u i, v⟫_ℝ) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
    calc ‖x‖
        = ∑ i, c i * (1 - ⟪u i, x⟫_ℝ) * (-⟪u i, v⟫_ℝ) := hdecomp
      _ ≤ ∑ i, c i * (1 - ⟪u i, x⟫_ℝ) * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : 0 ≤ 1 - ⟪u i, x⟫_ℝ := by
            have := hD.support_le_one i hx
            rw [real_inner_comm] at this
            linarith
          have h2 : -⟪u i, v⟫_ℝ ≤ 1 := by
            have hcs := abs_real_inner_le_norm (u i) v
            rw [hD.mem_sphere i, hv_norm, mul_one] at hcs
            exact (neg_le.1 (neg_le_of_abs_le hcs))
          exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (hD.weights_pos i).le h1)
      _ = (∑ i, c i) - ∑ i, c i * ⟪u i, x⟫_ℝ := by
          simp_rw [mul_one, mul_sub, mul_one, Finset.sum_sub_distrib]
      _ = n := by rw [hD.sum_weights_eq_dim, hsum_x, sub_zero]

/-- Sharp `n` dilation sandwich for a general convex body in John position. -/
theorem IsJohnEllipsoid.unitBall_subset_and_subset_dim_smul
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hJ : K.IsJohnEllipsoid (Ellipsoid.unitBall n)) :
    (Ellipsoid.unitBall n).toSet ⊆ (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      (K : Set (EuclideanSpace ℝ (Fin n))) ⊆ (n : ℝ) • (Ellipsoid.unitBall n).toSet := by
  obtain ⟨m, u, c, hD⟩ := hJ.exists_isJohnDecomposition
  refine ⟨fun x hx ↦ (isJohnEllipsoid_iff.1 hJ).1 (Ellipsoid.mem_toConvexBody_iff.2 hx),
    fun x hx ↦ ?_⟩
  have hnorm : ‖x‖ ≤ n := hD.norm_le_dim hx
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero] at hnorm ⊢
    have hx0 : x = 0 := norm_le_zero_iff.1 hnorm
    refine ⟨0, ?_, by simp [hx0]⟩
    rw [Ellipsoid.toSet_unitBall]
    exact mem_closedBall_self zero_le_one
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    refine ⟨(n : ℝ)⁻¹ • x, ?_, smul_inv_smul₀ hpos.ne' x⟩
    rw [Ellipsoid.toSet_unitBall, mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
    exact inv_mul_le_one₀ hpos |>.2 hnorm

/-- Sharp `-n` dilation sandwich for a general convex body in John position.
Since the unit ball is origin-symmetric, `(-n) • B = n • B`. -/
theorem IsJohnEllipsoid.unitBall_subset_and_subset_neg_dim_smul
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hJ : K.IsJohnEllipsoid (Ellipsoid.unitBall n)) :
    (Ellipsoid.unitBall n).toSet ⊆ (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      (K : Set (EuclideanSpace ℝ (Fin n))) ⊆ (-(n : ℝ)) • (Ellipsoid.unitBall n).toSet := by
  have ⟨h1, h2⟩ := hJ.unitBall_subset_and_subset_dim_smul
  refine ⟨h1, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := h2 hx
  refine ⟨-y, ?_, by simp [smul_neg, neg_smul]⟩
  rw [Ellipsoid.toSet_unitBall, mem_closedBall_zero_iff, norm_neg]
  rwa [Ellipsoid.toSet_unitBall, mem_closedBall_zero_iff] at hy

/-- Closed-ball form of the sharp `n` sandwich for a general convex body in John position. -/
theorem IsJohnEllipsoid.unitBall_subset_and_subset_closedBall_dim
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hJ : K.IsJohnEllipsoid (Ellipsoid.unitBall n)) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      (K : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall 0 n := by
  obtain ⟨m, u, c, hD⟩ := hJ.exists_isJohnDecomposition
  refine ⟨fun x hx ↦ (isJohnEllipsoid_iff.1 hJ).1
    (Ellipsoid.mem_toConvexBody_iff.2 (by rwa [Ellipsoid.toSet_unitBall])),
    fun x hx ↦ mem_closedBall_zero_iff.2 (hD.norm_le_dim hx)⟩

private theorem mapAffine_symm_eq_unitBall (ℰ : Ellipsoid n) :
    ℰ.mapAffine ℰ.affineEquiv.symm = Ellipsoid.unitBall n := by
  apply Ellipsoid.toSet_injective
  rw [Ellipsoid.toSet_mapAffine, ← ℰ.affineEquiv_image_closedBall, ← Set.image_comp,
    Ellipsoid.toSet_unitBall]
  have hcomp : (ℰ.affineEquiv.symm ∘ ℰ.affineEquiv : _ → _) = id := by
    funext x
    exact ℰ.affineEquiv.symm_apply_apply x
  rw [hcomp, Set.image_id]

/-- Every origin-symmetric convex body with nonempty interior can be linearly transformed so that
`B₂ⁿ ⊆ T(K) ⊆ √n B₂ⁿ`. -/
theorem exists_mapAffine_sandwich_sqrt_dim_of_isOriginSymmetric
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hSym : K.IsOriginSymmetric)
    (hInt : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ T '' (K : Set _) ∧
        T '' (K : Set _) ⊆ Metric.closedBall 0 (Real.sqrt n) := by
  obtain ⟨ℰ, hJ⟩ := K.exists_isJohnEllipsoid hInt
  have hcenter : ℰ.center = 0 := hJ.center_eq_zero_of_isOriginSymmetric hSym
  let T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ℰ.linearEquiv.symm.toContinuousLinearEquiv
  have hEq : (ℰ.affineEquiv.symm : EuclideanSpace ℝ (Fin n) → _) = T := by
    funext x
    apply ℰ.affineEquiv.injective
    rw [ℰ.affineEquiv.apply_symm_apply, ℰ.affineEquiv_apply, hcenter, zero_add,
      ← ℰ.linearEquiv_apply]
    exact (ℰ.linearEquiv.apply_symm_apply x).symm
  have hJ' : (K.mapAffine ℰ.affineEquiv.symm).IsJohnEllipsoid (Ellipsoid.unitBall n) := by
    rw [← mapAffine_symm_eq_unitBall ℰ]
    exact hJ.mapAffine ℰ.affineEquiv.symm
  have hSym' : (K.mapAffine ℰ.affineEquiv.symm).IsOriginSymmetric := by
    rw [isOriginSymmetric_iff]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_mapAffine_iff.1 hy
    refine mem_mapAffine_iff.2 ⟨-x, hSym.neg_mem hx, ?_⟩
    simp [hEq]
  have ⟨h1, h2⟩ := hJ'.unitBall_subset_and_subset_closedBall_sqrt_dim hSym'
  refine ⟨T, ?_, ?_⟩
  · rw [coe_mapAffine, hEq] at h1
    exact h1
  · rw [coe_mapAffine, hEq] at h2
    exact h2

/-- Every convex body with nonempty interior admits an affine equivalence `e`
satisfying `B₂ⁿ ⊆ e(K) ⊆ (-n) B₂ⁿ`. -/
theorem exists_mapAffine_sandwich_neg_dim
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hInt : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ e '' (K : Set _) ∧
        e '' (K : Set _) ⊆ (-(n : ℝ)) • Metric.closedBall 0 1 := by
  obtain ⟨ℰ, hJ⟩ := K.exists_isJohnEllipsoid hInt
  have hJ' : (K.mapAffine ℰ.affineEquiv.symm).IsJohnEllipsoid (Ellipsoid.unitBall n) := by
    rw [← mapAffine_symm_eq_unitBall ℰ]
    exact hJ.mapAffine ℰ.affineEquiv.symm
  have ⟨h1, h2⟩ := hJ'.unitBall_subset_and_subset_neg_dim_smul
  rw [coe_mapAffine, Ellipsoid.toSet_unitBall] at h1 h2
  exact ⟨ℰ.affineEquiv.symm, h1, h2⟩

end InclusionRatios

/-! ### Multiplicative Banach–Mazur distance (`ConvexBody.multBanachMazurDist`) -/

section MultBanachMazur

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of admissible affine sandwich factors `a ≥ 1` between convex bodies `K, L ⊆ E`:
`y +ᵥ L ⊆ e '' K ⊆ a • (y +ᵥ L)` for some affine equivalence `e : E ≃ᵃ[ℝ] E` and shift `y : E`. -/
def multBanachMazurSet (K L : ConvexBody E) : Set ℝ :=
  {a : ℝ | 1 ≤ a ∧ ∃ (e : E ≃ᵃ[ℝ] E) (y : E),
    (y +ᵥ (L : Set E)) ⊆ e '' (K : Set E) ∧ e '' (K : Set E) ⊆ a • (y +ᵥ (L : Set E))}

/-- Definitional equality for `ConvexBody.multBanachMazurSet`. -/
theorem multBanachMazurSet_def (K L : ConvexBody E) :
    K.multBanachMazurSet L =
      {a : ℝ | 1 ≤ a ∧ ∃ (e : E ≃ᵃ[ℝ] E) (y : E),
        (y +ᵥ (L : Set E)) ⊆ e '' (K : Set E) ∧ e '' (K : Set E) ⊆ a • (y +ᵥ (L : Set E))} := by
  rfl

/-- Membership criterion for `ConvexBody.multBanachMazurSet`. -/
@[simp, grind =]
theorem mem_multBanachMazurSet_iff {K L : ConvexBody E} {a : ℝ} :
    a ∈ K.multBanachMazurSet L ↔
      1 ≤ a ∧ ∃ (e : E ≃ᵃ[ℝ] E) (y : E),
        (y +ᵥ (L : Set E)) ⊆ e '' (K : Set E) ∧ e '' (K : Set E) ⊆ a • (y +ᵥ (L : Set E)) := by
  rfl

/-- The affine multiplicative Banach–Mazur distance between convex bodies `K, L ⊆ E`:
`d_BM(K, L) = inf { a ≥ 1 | ∃ e : E ≃ᵃ[ℝ] E, ∃ y : E, y +ᵥ L ⊆ e '' K ⊆ a • (y +ᵥ L) }`. -/
noncomputable def multBanachMazurDist (K L : ConvexBody E) : ℝ :=
  sInf (K.multBanachMazurSet L)

/-- Definitional equality for `ConvexBody.multBanachMazurDist`. -/
theorem multBanachMazurDist_def (K L : ConvexBody E) :
    K.multBanachMazurDist L = sInf (K.multBanachMazurSet L) := by rfl

/-- Every `ConvexBody.multBanachMazurSet K L` is bounded below by `1`. -/
theorem bddBelow_multBanachMazurSet (K L : ConvexBody E) :
    BddBelow (K.multBanachMazurSet L) :=
  ⟨1, fun _ ha ↦ ha.1⟩

/-- If `K` and `L` have nonempty interiors, then `K.multBanachMazurSet L` is nonempty. -/
theorem nonempty_multBanachMazurSet {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty) :
    (K.multBanachMazurSet L).Nonempty := by
  obtain ⟨xK, hxK⟩ := hK
  obtain ⟨xL, hxL⟩ := hL
  obtain ⟨rK, hrK, hballK⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hxK)
  obtain ⟨rL, hrL, hballL⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hxL)
  obtain ⟨RK, hRK⟩ := K.isBounded.subset_closedBall xK
  obtain ⟨RL, hRL⟩ := L.isBounded.subset_closedBall xL
  set RK' : ℝ := max RK 1
  set RL' : ℝ := max RL 1
  have hRK'_pos : 0 < RK' := zero_lt_one.trans_le (le_max_right _ _)
  have hRL'_pos : 0 < RL' := zero_lt_one.trans_le (le_max_right _ _)
  set c : ℝ := RL' / rK
  have hc_pos : 0 < c := div_pos hRL'_pos hrK
  set a : ℝ := max 1 (c * RK' / rL)
  have ha_ge : 1 ≤ a := le_max_left _ _
  have ha_pos : 0 < a := zero_lt_one.trans_le ha_ge
  let e : E ≃ᵃ[ℝ] E :=
    (AffineEquiv.vaddConst ℝ (-xK)).trans
      (LinearEquiv.smulOfNeZero ℝ E c hc_pos.ne').toAffineEquiv
  refine ⟨a, ha_ge, e, -xL, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hw
    have hz_norm : ‖-xL + z‖ ≤ RL' := by
      have hdist : dist z xL ≤ RL := hRL hz
      rw [dist_eq_norm] at hdist
      calc ‖-xL + z‖ = ‖z - xL‖ := by rw [sub_eq_neg_add, add_comm]
        _ ≤ RL := hdist
        _ ≤ RL' := le_max_left _ _
    have hmemK : c⁻¹ • (-xL + z) + xK ∈ K := by
      apply hballK
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hc_pos.le)]
      calc c⁻¹ * ‖-xL + z‖ ≤ c⁻¹ * RL' :=
            mul_le_mul_of_nonneg_left hz_norm (inv_nonneg.2 hc_pos.le)
        _ = rK := by
            dsimp [c]
            field_simp [hRL'_pos.ne', hrK.ne']
    refine ⟨c⁻¹ • (-xL + z) + xK, hmemK, ?_⟩
    simp only [e, AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply,
      LinearEquiv.coe_toAffineEquiv, LinearEquiv.smulOfNeZero_apply, vadd_eq_add]
    rw [show c⁻¹ • (-xL + z) + xK + -xK = c⁻¹ • (-xL + z) by abel,
      smul_inv_smul₀ hc_pos.ne']
  · obtain ⟨x, hx, rfl⟩ := hw
    have hx_norm : ‖x - xK‖ ≤ RK' := by
      have hdist : dist x xK ≤ RK := hRK hx
      rw [dist_eq_norm] at hdist
      exact hdist.trans (le_max_left _ _)
    have he_val : e x = c • (x - xK) := by
      simp only [e, AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply,
        LinearEquiv.coe_toAffineEquiv, LinearEquiv.smulOfNeZero_apply, vadd_eq_add]
      rw [sub_eq_neg_add, add_comm]
    have hmemL : a⁻¹ • e x + xL ∈ L := by
      apply hballL
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 ha_pos.le), he_val, norm_smul,
        Real.norm_of_nonneg hc_pos.le]
      have hca : c * RK' / rL ≤ a := le_max_right _ _
      have hca' : c * RK' ≤ a * rL := (div_le_iff₀ hrL).1 hca
      calc a⁻¹ * (c * ‖x - xK‖) ≤ a⁻¹ * (c * RK') :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hx_norm hc_pos.le) (inv_nonneg.2 ha_pos.le)
        _ ≤ a⁻¹ * (a * rL) := mul_le_mul_of_nonneg_left hca' (inv_nonneg.2 ha_pos.le)
        _ = rL := by rw [← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul]
    refine ⟨a⁻¹ • e x, ⟨a⁻¹ • e x + xL, hmemL, ?_⟩, smul_inv_smul₀ ha_pos.ne' (e x)⟩
    simp [vadd_eq_add]

/-- Upper bound on `multBanachMazurDist` from an explicit affine sandwich. -/
theorem multBanachMazurDist_le_of_sandwich {K L : ConvexBody E} {a : ℝ} (ha : 1 ≤ a)
    (e : E ≃ᵃ[ℝ] E) (y : E)
    (h₁ : (y +ᵥ (L : Set E)) ⊆ e '' (K : Set E))
    (h₂ : e '' (K : Set E) ⊆ a • (y +ᵥ (L : Set E))) :
    K.multBanachMazurDist L ≤ a :=
  csInf_le (bddBelow_multBanachMazurSet K L) ⟨ha, e, y, h₁, h₂⟩

/-- Whenever `K.multBanachMazurSet L` is nonempty, `1 ≤ K.multBanachMazurDist L`. -/
theorem one_le_multBanachMazurDist {K L : ConvexBody E}
    (h : (K.multBanachMazurSet L).Nonempty) :
    1 ≤ K.multBanachMazurDist L :=
  le_csInf h fun _ ha ↦ ha.1

/-- The multiplicative Banach–Mazur distance from any convex body to itself is `1`. -/
theorem multBanachMazurDist_self (K : ConvexBody E) : K.multBanachMazurDist K = 1 := by
  have h1 : (1 : ℝ) ∈ K.multBanachMazurSet K :=
    ⟨le_rfl, AffineEquiv.refl ℝ E, 0, by simp, by simp⟩
  exact le_antisymm (csInf_le (bddBelow_multBanachMazurSet K K) h1)
    (one_le_multBanachMazurDist ⟨1, h1⟩)

private theorem multBanachMazurSet_comm_subset (K L : ConvexBody E) :
    K.multBanachMazurSet L ⊆ L.multBanachMazurSet K := by
  intro a ⟨ha, e, y, h₁, h₂⟩
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  let T := e.linear
  let c := e 0
  let e' : E ≃ᵃ[ℝ] E :=
    ((AffineEquiv.vaddConst ℝ y).trans T.symm.toAffineEquiv).trans
      (LinearEquiv.smulOfNeZero ℝ E a ha_pos.ne').toAffineEquiv
  have he_apply : ∀ x : E, e x = T x + c := fun x ↦ by
    simpa [T, c, vadd_eq_add] using e.map_vadd 0 x
  have he'_apply : ∀ z : E, e' z = a • T.symm (y + z) := fun z ↦ by
    simp [e', vadd_eq_add, add_comm]
  refine ⟨ha, e', T.symm c, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := hw
    have hk_in : e k ∈ a • (y +ᵥ (L : Set E)) := h₂ ⟨k, hk, rfl⟩
    obtain ⟨u, ⟨l, hl, rfl⟩, hu⟩ := hk_in
    refine ⟨l, hl, ?_⟩
    dsimp only
    rw [he'_apply l, vadd_eq_add]
    have h1 : T k + c = a • (y + l) := by rw [← he_apply k, ← hu]; rfl
    have h2 : T.symm (T k + c) = T.symm (a • (y + l)) := congrArg T.symm h1
    rw [map_add, LinearEquiv.symm_apply_apply, map_smul, add_comm] at h2
    exact h2.symm
  · obtain ⟨l, hl, rfl⟩ := hw
    have hl_in : y +ᵥ l ∈ e '' (K : Set E) := h₁ ⟨l, hl, rfl⟩
    obtain ⟨k, hk, hk_eq⟩ := hl_in
    refine ⟨T.symm c +ᵥ k, ⟨k, hk, rfl⟩, ?_⟩
    dsimp only
    rw [he'_apply l]
    have h1 : T k + c = y + l := by rw [← he_apply k, hk_eq]; rfl
    have h2 : T.symm (y + l) = T.symm c +ᵥ k := by
      rw [← h1, map_add, LinearEquiv.symm_apply_apply, vadd_eq_add, add_comm]
    rw [h2]

/-- The admissible multiplicative Banach–Mazur sandwich set is symmetric in `K` and `L`. -/
theorem multBanachMazurSet_comm (K L : ConvexBody E) :
    K.multBanachMazurSet L = L.multBanachMazurSet K :=
  Set.Subset.antisymm (multBanachMazurSet_comm_subset K L) (multBanachMazurSet_comm_subset L K)

/-- The multiplicative Banach–Mazur distance is symmetric: `d(K, L) = d(L, K)`. -/
theorem multBanachMazurDist_comm (K L : ConvexBody E) :
    K.multBanachMazurDist L = L.multBanachMazurDist K := by
  rw [multBanachMazurDist_def, multBanachMazurDist_def, multBanachMazurSet_comm]

private theorem mul_mem_multBanachMazurSet {K L M : ConvexBody E} {a b : ℝ}
    (ha : a ∈ K.multBanachMazurSet L) (hb : b ∈ L.multBanachMazurSet M) :
    a * b ∈ K.multBanachMazurSet M := by
  obtain ⟨ha1, e₁, y₁, h₁₁, h₁₂⟩ := ha
  obtain ⟨hb1, e₂, y₂, h₂₁, h₂₂⟩ := hb
  have hab1 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha1 hb1
  let T₂ := e₂.linear
  let c₂ := e₂ 0
  have he₂_apply : ∀ z : E, e₂ z = T₂ z + c₂ := fun z ↦ by
    simpa [T₂, c₂, vadd_eq_add] using e₂.map_vadd 0 z
  let d : E := c₂ - T₂ y₁
  let u : E := if a * b = 1 then 0 else ((1 - a) / (a * b - 1)) • d
  have hu_eq : (1 - a) • d + (1 - a * b) • u = 0 := by
    by_cases h1 : a * b = 1
    · have ha_eq : a = 1 := le_antisymm (by nlinarith) ha1
      simp [u, ha_eq]
    · have hne : a * b - 1 ≠ 0 := sub_ne_zero.2 h1
      simp only [u, h1, ↓reduceIte, smul_smul]
      rw [← add_smul]
      have hcoeff : (1 - a) + (1 - a * b) * ((1 - a) / (a * b - 1)) = 0 := by
        field_simp [hne]
        ring
      rw [hcoeff, zero_smul]
  let e₃ : E ≃ᵃ[ℝ] E :=
    (e₁.trans T₂.toAffineEquiv).trans (AffineEquiv.vaddConst ℝ (d + u))
  have he₃_apply : ∀ x : E, e₃ x = T₂ (e₁ x) + (d + u) := fun x ↦ by
    simp [e₃, vadd_eq_add]
  refine ⟨hab1, e₃, y₂ + u, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨m, hm, rfl⟩ := hw
    have hm_in : y₂ +ᵥ m ∈ e₂ '' (L : Set E) := h₂₁ ⟨m, hm, rfl⟩
    obtain ⟨l, hl, hl_eq⟩ := hm_in
    have hl_in : y₁ +ᵥ l ∈ e₁ '' (K : Set E) := h₁₁ ⟨l, hl, rfl⟩
    obtain ⟨k, hk, hk_eq⟩ := hl_in
    refine ⟨k, hk, ?_⟩
    dsimp only
    rw [he₃_apply k, hk_eq, vadd_eq_add, map_add]
    have hT2l : T₂ y₁ + T₂ l + (d + u) = (T₂ l + c₂) + u := by
      dsimp [d]
      abel
    rw [hT2l, ← he₂_apply l, hl_eq, vadd_eq_add, vadd_eq_add]
    abel
  · obtain ⟨k, hk, rfl⟩ := hw
    have hk_in : e₁ k ∈ a • (y₁ +ᵥ (L : Set E)) := h₁₂ ⟨k, hk, rfl⟩
    obtain ⟨v₁, ⟨l, hl, rfl⟩, hv₁⟩ := hk_in
    have hl_in : e₂ l ∈ b • (y₂ +ᵥ (M : Set E)) := h₂₂ ⟨l, hl, rfl⟩
    obtain ⟨v₂, ⟨m, hm, rfl⟩, hv₂⟩ := hl_in
    refine ⟨(y₂ + u) +ᵥ m, ⟨m, hm, rfl⟩, ?_⟩
    have he₁k : e₁ k = a • (y₁ + l) := by rw [← hv₁]; rfl
    have he₂l : e₂ l = b • (y₂ + m) := by rw [← hv₂]; rfl
    have hT2l : T₂ (y₁ + l) = e₂ l - d := by
      rw [map_add, he₂_apply l]
      dsimp [d]
      abel
    dsimp only
    rw [he₃_apply k, he₁k, map_smul, hT2l, he₂l, smul_sub, smul_smul, vadd_eq_add]
    symm
    calc (a * b) • (y₂ + m) - a • d + (d + u)
        = (a * b) • (y₂ + u + m) + ((1 - a) • d + (1 - a * b) • u) := by
            rw [sub_smul, one_smul, sub_smul, one_smul, smul_add, smul_add, smul_add]
            abel
      _ = (a * b) • (y₂ + u + m) := by rw [hu_eq, add_zero]

/-- Multiplicative triangle inequality for `multBanachMazurDist`:
`d(K, M) ≤ d(K, L) * d(L, M)` whenever `K`, `L`, `M` have nonempty interiors. -/
theorem multBanachMazurDist_triangle {K L M : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty)
    (hM : (interior (M : Set E)).Nonempty) :
    K.multBanachMazurDist M ≤ K.multBanachMazurDist L * L.multBanachMazurDist M := by
  have hKL : (K.multBanachMazurSet L).Nonempty := nonempty_multBanachMazurSet hK hL
  have hLM : (L.multBanachMazurSet M).Nonempty := nonempty_multBanachMazurSet hL hM
  have h1KL : 0 < K.multBanachMazurDist L :=
    zero_lt_one.trans_le (one_le_multBanachMazurDist hKL)
  have hstep1 : ∀ b ∈ L.multBanachMazurSet M,
      K.multBanachMazurDist M ≤ K.multBanachMazurDist L * b := by
    intro b hb
    have hb_pos : 0 < b := zero_lt_one.trans_le hb.1
    rw [← div_le_iff₀ hb_pos]
    refine le_csInf hKL fun a ha ↦ ?_
    rw [div_le_iff₀ hb_pos]
    exact csInf_le (bddBelow_multBanachMazurSet K M) (mul_mem_multBanachMazurSet ha hb)
  rw [← div_le_iff₀' h1KL]
  refine le_csInf hLM fun b hb ↦ ?_
  rw [div_le_iff₀' h1KL]
  exact hstep1 b hb

/-- Left affine invariance of `multBanachMazurDist`. -/
theorem multBanachMazurDist_mapAffine_left [FiniteDimensional ℝ E]
    (e₀ : E ≃ᵃ[ℝ] E) (K L : ConvexBody E) :
    (K.mapAffine e₀).multBanachMazurDist L = K.multBanachMazurDist L := by
  suffices hset : (K.mapAffine e₀).multBanachMazurSet L = K.multBanachMazurSet L by
    rw [multBanachMazurDist_def, multBanachMazurDist_def, hset]
  ext a
  simp only [mem_multBanachMazurSet_iff, coe_mapAffine]
  constructor
  · rintro ⟨ha, e, y, h₁, h₂⟩
    refine ⟨ha, e₀.trans e, y, ?_, ?_⟩
    · simpa [Set.image_image] using h₁
    · simpa [Set.image_image] using h₂
  · rintro ⟨ha, e, y, h₁, h₂⟩
    refine ⟨ha, e₀.symm.trans e, y, ?_, ?_⟩
    · simpa [Set.image_image] using h₁
    · simpa [Set.image_image] using h₂

/-- Right affine invariance of `multBanachMazurDist`. -/
theorem multBanachMazurDist_mapAffine_right [FiniteDimensional ℝ E]
    (e₀ : E ≃ᵃ[ℝ] E) (K L : ConvexBody E) :
    K.multBanachMazurDist (L.mapAffine e₀) = K.multBanachMazurDist L := by
  rw [multBanachMazurDist_comm, multBanachMazurDist_mapAffine_left, multBanachMazurDist_comm]

/-- The affine multiplicative Banach–Mazur distance is at most the linear
`ConvexBody.banachMazurDist` whenever the linear sandwich set is nonempty. -/
theorem multBanachMazurDist_le_banachMazurDist {K L : ConvexBody E}
    (h : (K.banachMazurSet L).Nonempty) :
    K.multBanachMazurDist L ≤ K.banachMazurDist L := by
  rw [multBanachMazurDist_def, banachMazurDist_def, ← banachMazurSet_def]
  refine csInf_le_csInf (bddBelow_multBanachMazurSet K L) h fun a ha ↦ ?_
  obtain ⟨ha1, T, h₁, h₂⟩ := mem_banachMazurSet_iff.1 ha
  refine ⟨ha1, T.toLinearEquiv.toAffineEquiv, 0, ?_, ?_⟩
  · simpa using h₁
  · simpa using h₂

/-- For origin-symmetric convex bodies in a finite-dimensional space, the affine and linear
Banach–Mazur sandwich sets coincide (proved by midpoint averaging). -/
theorem multBanachMazurSet_eq_banachMazurSet_of_isOriginSymmetric [FiniteDimensional ℝ E]
    {K L : ConvexBody E} (hK : K.IsOriginSymmetric) (hL : L.IsOriginSymmetric) :
    K.multBanachMazurSet L = K.banachMazurSet L := by
  ext a
  simp only [mem_multBanachMazurSet_iff, mem_banachMazurSet_iff]
  constructor
  · rintro ⟨ha, e, y, h₁, h₂⟩
    let T : E ≃L[ℝ] E := e.linear.toContinuousLinearEquiv
    have he_apply : ∀ x : E, e x = T x + e 0 := fun x ↦ by
      simpa [T, vadd_eq_add] using e.map_vadd 0 x
    refine ⟨ha, T, fun l hl ↦ ?_, fun w hw ↦ ?_⟩
    · have hl1 : y +ᵥ l ∈ e '' (K : Set E) := h₁ ⟨l, hl, rfl⟩
      have hl2 : y +ᵥ (-l) ∈ e '' (K : Set E) := h₁ ⟨-l, hL.neg_mem hl, rfl⟩
      obtain ⟨k₁, hk₁, hk₁_eq⟩ := hl1
      obtain ⟨k₂, hk₂, hk₂_eq⟩ := hl2
      have hmid : (1 / 2 : ℝ) • k₁ + (1 / 2 : ℝ) • (-k₂) ∈ K :=
        K.convex hk₁ (hK.neg_mem hk₂) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨(1 / 2 : ℝ) • k₁ + (1 / 2 : ℝ) • (-k₂), hmid, ?_⟩
      have h1' : T k₁ + e 0 = y + l := by rw [← he_apply k₁, hk₁_eq]; rfl
      have h2' : T k₂ + e 0 = y + (-l) := by rw [← he_apply k₂, hk₂_eq]; rfl
      have hdiff : T k₁ - T k₂ = (2 : ℝ) • l := by
        have hsub : (T k₁ + e 0) - (T k₂ + e 0) = (y + l) - (y + (-l)) := by rw [h1', h2']
        have hlhs : (T k₁ + e 0) - (T k₂ + e 0) = T k₁ - T k₂ := by abel
        have hrhs : (y + l) - (y + (-l)) = (2 : ℝ) • l := by rw [two_smul]; abel
        rw [hlhs, hrhs] at hsub
        exact hsub
      calc T ((1 / 2 : ℝ) • k₁ + (1 / 2 : ℝ) • (-k₂))
          = (1 / 2 : ℝ) • (T k₁ - T k₂) := by
              rw [map_add, map_smul, map_smul, map_neg, smul_sub, smul_neg, sub_eq_add_neg]
        _ = (1 / 2 : ℝ) • ((2 : ℝ) • l) := by rw [hdiff]
        _ = l := by rw [smul_smul]; norm_num
    · obtain ⟨k, hk, rfl⟩ := hw
      have hk1 : e k ∈ a • (y +ᵥ (L : Set E)) := h₂ ⟨k, hk, rfl⟩
      have hk2 : e (-k) ∈ a • (y +ᵥ (L : Set E)) := h₂ ⟨-k, hK.neg_mem hk, rfl⟩
      obtain ⟨v₁, ⟨l₁, hl₁, rfl⟩, hv₁⟩ := hk1
      obtain ⟨v₂, ⟨l₂, hl₂, rfl⟩, hv₂⟩ := hk2
      have hmid : (1 / 2 : ℝ) • l₁ + (1 / 2 : ℝ) • (-l₂) ∈ L :=
        L.convex hl₁ (hL.neg_mem hl₂) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨(1 / 2 : ℝ) • l₁ + (1 / 2 : ℝ) • (-l₂), hmid, ?_⟩
      have h1' : T k + e 0 = a • (y + l₁) := by rw [← he_apply k, ← hv₁]; rfl
      have h2' : -T k + e 0 = a • (y + l₂) := by
        have hneg := he_apply (-k)
        rw [map_neg T] at hneg
        rw [← hneg, ← hv₂]
        rfl
      have hdiff : (2 : ℝ) • T k = a • (l₁ - l₂) := by
        have hsub : (T k + e 0) - (-T k + e 0) = a • (y + l₁) - a • (y + l₂) := by rw [h1', h2']
        have hlhs : (T k + e 0) - (-T k + e 0) = (2 : ℝ) • T k := by rw [two_smul]; abel
        have hrhs : a • (y + l₁) - a • (y + l₂) = a • (l₁ - l₂) := by
          rw [← smul_sub]
          congr 1
          abel
        rw [hlhs, hrhs] at hsub
        exact hsub
      calc a • ((1 / 2 : ℝ) • l₁ + (1 / 2 : ℝ) • (-l₂))
          = (1 / 2 : ℝ) • (a • (l₁ - l₂)) := by
              rw [smul_add, smul_smul, smul_smul, smul_neg, ← sub_eq_add_neg, ← smul_sub,
                mul_comm a (1 / 2), ← smul_smul]
        _ = (1 / 2 : ℝ) • ((2 : ℝ) • T k) := by rw [hdiff]
        _ = T k := by rw [smul_smul]; norm_num
  · rintro ⟨ha, T, h₁, h₂⟩
    refine ⟨ha, T.toLinearEquiv.toAffineEquiv, 0, ?_, ?_⟩
    · simpa using h₁
    · simpa using h₂

/-- For origin-symmetric convex bodies in a finite-dimensional space,
`ConvexBody.multBanachMazurDist` agrees with `ConvexBody.banachMazurDist`. -/
theorem multBanachMazurDist_eq_banachMazurDist_of_isOriginSymmetric [FiniteDimensional ℝ E]
    {K L : ConvexBody E} (hK : K.IsOriginSymmetric) (hL : L.IsOriginSymmetric) :
    K.multBanachMazurDist L = K.banachMazurDist L := by
  rw [multBanachMazurDist_def, banachMazurDist_def, ← banachMazurSet_def,
    multBanachMazurSet_eq_banachMazurSet_of_isOriginSymmetric hK hL]

end MultBanachMazur

/-! ### John Banach–Mazur distance bounds (`√n`, `n`, `n²`) -/

section JohnBanachMazurBounds

variable {n : ℕ}

private theorem nonempty_interior_closedBall_unit (n : ℕ) :
    (interior (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one :
      Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
  refine ⟨0, ?_⟩
  rw [coe_closedBall]
  exact interior_mono Metric.ball_subset_closedBall
    ((isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1)).interior_eq.symm ▸
      Metric.mem_ball_self zero_lt_one)

/-- John's Banach–Mazur bound for origin-symmetric bodies: `d_BM(K, B₂ⁿ) ≤ √n`. -/
theorem multBanachMazurDist_closedBall_le_sqrt_dim (hn : 0 < n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hSym : K.IsOriginSymmetric)
    (hInt : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    K.multBanachMazurDist (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one) ≤
      Real.sqrt n := by
  obtain ⟨T, h₁, h₂⟩ := exists_mapAffine_sandwich_sqrt_dim_of_isOriginSymmetric hSym hInt
  have hsqrt_ge : 1 ≤ Real.sqrt n := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg n), one_pow]
    exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := zero_lt_one.trans_le hsqrt_ge
  refine multBanachMazurDist_le_of_sandwich hsqrt_ge T.toLinearEquiv.toAffineEquiv 0 ?_ ?_
  · simpa [coe_closedBall] using h₁
  · intro w hw
    have hwnorm : ‖w‖ ≤ Real.sqrt n := mem_closedBall_zero_iff.1 (h₂ hw)
    refine ⟨(Real.sqrt n)⁻¹ • w, ?_, smul_inv_smul₀ hsqrt_pos.ne' w⟩
    simp only [zero_vadd, coe_closedBall, mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hsqrt_pos.le)]
    exact (inv_mul_le_one₀ hsqrt_pos).2 hwnorm

/-- John's Banach–Mazur bound for general convex bodies: `d_BM(K, B₂ⁿ) ≤ n`. -/
theorem multBanachMazurDist_closedBall_le_dim (hn : 0 < n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hInt : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    K.multBanachMazurDist (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one) ≤ n := by
  obtain ⟨e, h₁, h₂⟩ := exists_mapAffine_sandwich_neg_dim hInt
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine multBanachMazurDist_le_of_sandwich hn_ge e 0 ?_ ?_
  · simpa [coe_closedBall] using h₁
  · intro w hw
    obtain ⟨y, hy, rfl⟩ := h₂ hw
    refine ⟨-y, ?_, by simp [smul_neg, neg_smul]⟩
    simp only [zero_vadd, coe_closedBall, mem_closedBall_zero_iff, norm_neg]
    exact mem_closedBall_zero_iff.1 hy

/-- John's diameter bound for origin-symmetric convex bodies: `d_BM(K₁, K₂) ≤ n`. -/
theorem multBanachMazurDist_le_dim_of_isOriginSymmetric (hn : 0 < n)
    {K₁ K₂ : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hSym₁ : K₁.IsOriginSymmetric) (hSym₂ : K₂.IsOriginSymmetric)
    (hInt₁ : (interior (K₁ : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hInt₂ : (interior (K₂ : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    K₁.multBanachMazurDist K₂ ≤ n := by
  let B := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one
  have hB : (interior (B : Set (EuclideanSpace ℝ (Fin n)))).Nonempty :=
    nonempty_interior_closedBall_unit n
  have h1 : K₁.multBanachMazurDist B ≤ Real.sqrt n :=
    multBanachMazurDist_closedBall_le_sqrt_dim hn hSym₁ hInt₁
  have h2 : K₂.multBanachMazurDist B ≤ Real.sqrt n :=
    multBanachMazurDist_closedBall_le_sqrt_dim hn hSym₂ hInt₂
  calc K₁.multBanachMazurDist K₂
      ≤ K₁.multBanachMazurDist B * B.multBanachMazurDist K₂ :=
        multBanachMazurDist_triangle hInt₁ hB hInt₂
    _ = K₁.multBanachMazurDist B * K₂.multBanachMazurDist B := by
        rw [multBanachMazurDist_comm B K₂]
    _ ≤ Real.sqrt n * Real.sqrt n :=
        mul_le_mul h1 h2 (zero_le_one.trans
          (one_le_multBanachMazurDist (nonempty_multBanachMazurSet hInt₂ hB)))
          (Real.sqrt_nonneg n)
    _ = n := Real.mul_self_sqrt (Nat.cast_nonneg n)

/-- John's diameter bound for general convex bodies: `d_BM(K₁, K₂) ≤ n²`. -/
theorem multBanachMazurDist_le_dim_sq (hn : 0 < n)
    {K₁ K₂ : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hInt₁ : (interior (K₁ : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hInt₂ : (interior (K₂ : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    K₁.multBanachMazurDist K₂ ≤ (n : ℝ) ^ 2 := by
  let B := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one
  have hB : (interior (B : Set (EuclideanSpace ℝ (Fin n)))).Nonempty :=
    nonempty_interior_closedBall_unit n
  have h1 : K₁.multBanachMazurDist B ≤ n := multBanachMazurDist_closedBall_le_dim hn hInt₁
  have h2 : K₂.multBanachMazurDist B ≤ n := multBanachMazurDist_closedBall_le_dim hn hInt₂
  calc K₁.multBanachMazurDist K₂
      ≤ K₁.multBanachMazurDist B * B.multBanachMazurDist K₂ :=
        multBanachMazurDist_triangle hInt₁ hB hInt₂
    _ = K₁.multBanachMazurDist B * K₂.multBanachMazurDist B := by
        rw [multBanachMazurDist_comm B K₂]
    _ ≤ (n : ℝ) * n :=
        mul_le_mul h1 h2 (zero_le_one.trans
          (one_le_multBanachMazurDist (nonempty_multBanachMazurSet hInt₂ hB)))
          (Nat.cast_nonneg n)
    _ = (n : ℝ) ^ 2 := (sq (n : ℝ)).symm

end JohnBanachMazurBounds

/-! ### Non-vacuity and sharpness witnesses -/

section SharpnessWitnesses

/-- The closed unit ball in `ℝⁿ` admits an explicit `2n`-point John contact-point decomposition
using the signed standard basis `±e_i` with uniform weight `1 / 2`. -/
theorem exists_isJohnDecomposition_unitBall (n : ℕ) :
    ∃ (m : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ),
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one).IsJohnDecomposition u c := by
  let u : Fin (n + n) → EuclideanSpace ℝ (Fin n) :=
    Fin.addCases (fun i ↦ EuclideanSpace.single i 1) (fun i ↦ -(EuclideanSpace.single i 1))
  let c : Fin (n + n) → ℝ := fun _ ↦ 1 / 2
  have hu_left : ∀ i : Fin n, u (Fin.castAdd n i) = EuclideanSpace.single i 1 := fun i ↦
    Fin.addCases_left i
  have hu_right : ∀ i : Fin n, u (Fin.natAdd n i) = -(EuclideanSpace.single i 1) := fun i ↦
    Fin.addCases_right i
  have hu_norm : ∀ k : Fin (n + n), ‖u k‖ = 1 := fun k ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · rw [hu_left]; simp
    · rw [hu_right]; simp
  refine ⟨n + n, u, c, ?_, hu_norm, ?_, fun _ ↦ by norm_num, ?_, ?_⟩
  · intro k
    rw [mem_closedBall, dist_zero_right, hu_norm k]
  · intro k x hx
    rw [mem_closedBall, dist_zero_right] at hx
    calc ⟪x, u k⟫_ℝ ≤ |⟪x, u k⟫_ℝ| := le_abs_self _
      _ ≤ ‖x‖ * ‖u k‖ := abs_real_inner_le_norm x (u k)
      _ ≤ 1 * 1 := by rw [hu_norm k]; linarith
      _ = 1 := one_mul 1
  · rw [Fin.sum_univ_add]
    simp_rw [hu_left, hu_right, c, smul_neg, Finset.sum_neg_distrib, add_neg_cancel]
  · intro x
    rw [Fin.sum_univ_add]
    have h1 : ∀ i : Fin n,
        (c (Fin.castAdd n i) * ⟪u (Fin.castAdd n i), x⟫_ℝ) • u (Fin.castAdd n i) =
          ((1 / 2 : ℝ) * x i) • EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
      rw [hu_left]
      simp [c, EuclideanSpace.inner_single_left]
    have h2 : ∀ i : Fin n,
        (c (Fin.natAdd n i) * ⟪u (Fin.natAdd n i), x⟫_ℝ) • u (Fin.natAdd n i) =
          ((1 / 2 : ℝ) * x i) • EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
      rw [hu_right]
      simp [c, inner_neg_left, EuclideanSpace.inner_single_left, smul_neg]
    simp_rw [h1, h2, ← Finset.sum_add_distrib, ← add_smul]
    have hsum : ∀ i : Fin n, ((1 / 2 : ℝ) * x i + (1 / 2 : ℝ) * x i) = x i := fun i ↦ by ring
    simp_rw [hsum]
    ext j
    simp [Pi.single_apply]

/-- Explicit 4-point John contact-point decomposition of the planar unit square `[-1, 1]²`. -/
theorem isJohnDecomposition_unitSquareEuclideanFinTwo :
    unitSquareEuclideanFinTwo.IsJohnDecomposition
      ![EuclideanSpace.single 0 (1 : ℝ), -(EuclideanSpace.single 0 (1 : ℝ)),
        EuclideanSpace.single 1 (1 : ℝ), -(EuclideanSpace.single 1 (1 : ℝ))]
      (fun _ ↦ (1 / 2 : ℝ)) := by
  set u : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanSpace.single 0 (1 : ℝ), -(EuclideanSpace.single 0 (1 : ℝ)),
      EuclideanSpace.single 1 (1 : ℝ), -(EuclideanSpace.single 1 (1 : ℝ))]
  have hu0 : u 0 = EuclideanSpace.single 0 (1 : ℝ) := rfl
  have hu1 : u 1 = -(EuclideanSpace.single 0 (1 : ℝ)) := rfl
  have hu2 : u 2 = EuclideanSpace.single 1 (1 : ℝ) := rfl
  have hu3 : u 3 = -(EuclideanSpace.single 1 (1 : ℝ)) := rfl
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i x hx ↦ ?_, fun _ ↦ by norm_num, ?_, fun x ↦ ?_⟩
  · fin_cases i
    · change u 0 ∈ unitSquareEuclideanFinTwo
      rw [hu0, mem_unitSquareEuclideanFinTwo]; simp
    · change u 1 ∈ unitSquareEuclideanFinTwo
      rw [hu1, mem_unitSquareEuclideanFinTwo]; simp
    · change u 2 ∈ unitSquareEuclideanFinTwo
      rw [hu2, mem_unitSquareEuclideanFinTwo]; simp
    · change u 3 ∈ unitSquareEuclideanFinTwo
      rw [hu3, mem_unitSquareEuclideanFinTwo]; simp
  · fin_cases i
    · change ‖u 0‖ = 1; rw [hu0]; simp
    · change ‖u 1‖ = 1; rw [hu1]; simp
    · change ‖u 2‖ = 1; rw [hu2]; simp
    · change ‖u 3‖ = 1; rw [hu3]; simp
  · rw [mem_unitSquareEuclideanFinTwo] at hx
    rcases hx with ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩⟩
    fin_cases i
    · change ⟪x, u 0⟫_ℝ ≤ 1
      simp only [hu0, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
      linarith
    · change ⟪x, u 1⟫_ℝ ≤ 1
      simp only [hu1, inner_neg_right, EuclideanSpace.inner_single_right, one_mul,
        starRingEnd_apply, star_trivial]
      linarith
    · change ⟪x, u 2⟫_ℝ ≤ 1
      simp only [hu2, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
      linarith
    · change ⟪x, u 3⟫_ℝ ≤ 1
      simp only [hu3, inner_neg_right, EuclideanSpace.inner_single_right, one_mul,
        starRingEnd_apply, star_trivial]
      linarith
  · rw [Fin.sum_univ_four, hu0, hu1, hu2, hu3]
    ext j
    fin_cases j <;> simp
  · rw [Fin.sum_univ_four, hu0, hu1, hu2, hu3]
    ext j
    fin_cases j <;>
      simp [EuclideanSpace.inner_single_left, inner_neg_left] <;>
      ring

/-- The closed unit disk is the John ellipsoid of the planar unit square `[-1, 1]²`. -/
theorem isJohnEllipsoid_unitSquareEuclideanFinTwo :
    unitSquareEuclideanFinTwo.IsJohnEllipsoid (Ellipsoid.unitBall 2) := by
  refine isJohnEllipsoid_unitBall_of_isJohnDecomposition ?_
    isJohnDecomposition_unitSquareEuclideanFinTwo
  intro x hx
  rw [Ellipsoid.mem_toConvexBody_iff, Ellipsoid.toSet_unitBall, mem_closedBall_zero_iff] at hx
  rw [mem_unitSquareEuclideanFinTwo]
  have h0 : |x 0| ≤ 1 := (PiLp.norm_apply_le x 0).trans hx
  have h1 : |x 1| ≤ 1 := (PiLp.norm_apply_le x 1).trans hx
  exact ⟨abs_le.1 h0, abs_le.1 h1⟩

/-- The multiplicative Banach–Mazur distance between the planar unit square and the unit disk
attains the sharp symmetric John bound `√2`. -/
theorem multBanachMazurDist_unitSquareEuclideanFinTwo_closedBall :
    unitSquareEuclideanFinTwo.multBanachMazurDist
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one) = Real.sqrt 2 := by
  rw [multBanachMazurDist_eq_banachMazurDist_of_isOriginSymmetric
    isOriginSymmetric_unitSquareEuclideanFinTwo (isOriginSymmetric_closedBall_zero zero_le_one)]
  exact banachMazurDist_unitSquareEuclideanFinTwo_closedBall

/-- Sharpness of the symmetric `√2` inclusion bound: the corner `(1, 1)` of the planar unit square
has Euclidean norm `√2`. -/
theorem exists_mem_unitSquareEuclideanFinTwo_norm_eq_sqrt_two :
    ∃ x ∈ unitSquareEuclideanFinTwo, ‖x‖ = Real.sqrt 2 := by
  refine ⟨WithLp.toLp 2 ![1, 1], ?_, ?_⟩
  · rw [mem_unitSquareEuclideanFinTwo]
    simp
  · rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
    norm_num

private noncomputable def equilateralTriangleSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ≤ 1 ∧ -(1 / 2 : ℝ) * x 0 + (Real.sqrt 3 / 2) * x 1 ≤ 1 ∧
    -(1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2) * x 1 ≤ 1}

private theorem convex_equilateralTriangleSet : Convex ℝ equilateralTriangleSet := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hx1, hx2⟩
  rcases hy with ⟨hy0, hy1, hy2⟩
  change (a • x + b • y) 0 ≤ 1 ∧
    -(1 / 2 : ℝ) * (a • x + b • y) 0 + (Real.sqrt 3 / 2) * (a • x + b • y) 1 ≤ 1 ∧
    -(1 / 2 : ℝ) * (a • x + b • y) 0 - (Real.sqrt 3 / 2) * (a • x + b • y) 1 ≤ 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private theorem isCompact_equilateralTriangleSet : IsCompact equilateralTriangleSet := by
  have hclosed : IsClosed equilateralTriangleSet := by
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      PiLp.continuous_apply 2 _ 1
    have hs0 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 1} :=
      isClosed_le hc0 continuous_const
    have hs1 : IsClosed {x : EuclideanSpace ℝ (Fin 2) |
        -(1 / 2 : ℝ) * x 0 + (Real.sqrt 3 / 2) * x 1 ≤ 1} :=
      isClosed_le ((continuous_const.mul hc0).add (continuous_const.mul hc1)) continuous_const
    have hs2 : IsClosed {x : EuclideanSpace ℝ (Fin 2) |
        -(1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2) * x 1 ≤ 1} :=
      isClosed_le ((continuous_const.mul hc0).sub (continuous_const.mul hc1)) continuous_const
    exact hs0.inter (hs1.inter hs2)
  have hsub : equilateralTriangleSet ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    intro x hx
    rcases hx with ⟨h0, h1, h2⟩
    rw [mem_closedBall_zero_iff]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hbound1 : Real.sqrt 3 * x 1 ≤ 2 + x 0 := by linarith
    have hbound2 : -(Real.sqrt 3 * x 1) ≤ 2 + x 0 := by linarith
    have hb_sq : 3 * x 1 ^ 2 ≤ (2 + x 0) ^ 2 := by
      have habs : (Real.sqrt 3 * x 1) ^ 2 ≤ (2 + x 0) ^ 2 := by nlinarith
      nlinarith [hsq3]
    have hnorm_sq : ‖x‖ ^ 2 ≤ 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      nlinarith
    have hnorm : ‖x‖ ≤ Real.sqrt 4 := Real.le_sqrt_of_sq_le hnorm_sq
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset hclosed hsub

private theorem nonempty_equilateralTriangleSet : equilateralTriangleSet.Nonempty := by
  refine ⟨0, ?_⟩
  simp [equilateralTriangleSet]

/-- The regular equilateral triangle in `ℝ²` circumscribed about the closed unit disk, defined by
`x₀ ≤ 1`, `-(1/2) x₀ + (√3/2) x₁ ≤ 1`, and `-(1/2) x₀ - (√3/2) x₁ ≤ 1`. -/
noncomputable def equilateralTriangleEuclideanFinTwo : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  ⟨equilateralTriangleSet, convex_equilateralTriangleSet,
    isCompact_equilateralTriangleSet, nonempty_equilateralTriangleSet⟩

/-- Underlying set of `ConvexBody.equilateralTriangleEuclideanFinTwo`. -/
theorem coe_equilateralTriangleEuclideanFinTwo :
    (equilateralTriangleEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ≤ 1 ∧ -(1 / 2 : ℝ) * x 0 + (Real.sqrt 3 / 2) * x 1 ≤ 1 ∧
        -(1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2) * x 1 ≤ 1} := by rfl

/-- Coordinate characterization of membership in `ConvexBody.equilateralTriangleEuclideanFinTwo`. -/
@[simp, grind =]
theorem mem_equilateralTriangleEuclideanFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ equilateralTriangleEuclideanFinTwo ↔
      x 0 ≤ 1 ∧ -(1 / 2 : ℝ) * x 0 + (Real.sqrt 3 / 2) * x 1 ≤ 1 ∧
        -(1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2) * x 1 ≤ 1 := by rfl

/-- Explicit 3-point John contact-point decomposition of the planar equilateral triangle
circumscribed about the unit disk. -/
theorem isJohnDecomposition_equilateralTriangleEuclideanFinTwo :
    equilateralTriangleEuclideanFinTwo.IsJohnDecomposition
      ![WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2],
        WithLp.toLp 2 ![-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)]]
      (fun _ ↦ (2 / 3 : ℝ)) := by
  set u : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0],
      WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2],
      WithLp.toLp 2 ![-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)]]
  have hu00 : u 0 0 = 1 := rfl
  have hu01 : u 0 1 = 0 := rfl
  have hu10 : u 1 0 = -(1 / 2 : ℝ) := rfl
  have hu11 : u 1 1 = Real.sqrt 3 / 2 := rfl
  have hu20 : u 2 0 = -(1 / 2 : ℝ) := rfl
  have hu21 : u 2 1 = -(Real.sqrt 3 / 2) := rfl
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinner : ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 3),
      ⟪x, u i⟫_ℝ = x 0 * u i 0 + x 1 * u i 1 := fun x i ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i x hx ↦ ?_, fun _ ↦ by norm_num, ?_, fun x ↦ ?_⟩
  · fin_cases i
    · change u 0 ∈ equilateralTriangleEuclideanFinTwo
      rw [mem_equilateralTriangleEuclideanFinTwo, hu00, hu01]; norm_num
    · change u 1 ∈ equilateralTriangleEuclideanFinTwo
      rw [mem_equilateralTriangleEuclideanFinTwo, hu10, hu11]
      refine ⟨by norm_num, by nlinarith [hsq3], by nlinarith [hsq3]⟩
    · change u 2 ∈ equilateralTriangleEuclideanFinTwo
      rw [mem_equilateralTriangleEuclideanFinTwo, hu20, hu21]
      refine ⟨by norm_num, by nlinarith [hsq3], by nlinarith [hsq3]⟩
  · fin_cases i
    · change ‖u 0‖ = 1
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hu00, hu01]; norm_num
    · change ‖u 1‖ = 1
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hu10, hu11]
      simp only [Real.norm_eq_abs, sq_abs]
      have hval : (-(1 / 2 : ℝ)) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by nlinarith [hsq3]
      rw [hval, Real.sqrt_one]
    · change ‖u 2‖ = 1
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hu20, hu21]
      simp only [Real.norm_eq_abs, sq_abs]
      have hval : (-(1 / 2 : ℝ)) ^ 2 + (-(Real.sqrt 3 / 2)) ^ 2 = 1 := by nlinarith [hsq3]
      rw [hval, Real.sqrt_one]
  · rw [mem_equilateralTriangleEuclideanFinTwo] at hx
    rcases hx with ⟨hx0, hx1, hx2⟩
    rw [hinner x i]
    fin_cases i
    · change x 0 * u 0 0 + x 1 * u 0 1 ≤ 1; rw [hu00, hu01]; linarith
    · change x 0 * u 1 0 + x 1 * u 1 1 ≤ 1; rw [hu10, hu11]; linarith
    · change x 0 * u 2 0 + x 1 * u 2 1 ≤ 1; rw [hu20, hu21]; linarith
  · rw [Fin.sum_univ_three]
    ext j
    match j with
    | 0 =>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hu00, hu10, hu20]
      ring
    | 1 =>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hu01, hu11, hu21]
      ring
  · rw [Fin.sum_univ_three]
    have h0 : ⟪u 0, x⟫_ℝ = x 0 * u 0 0 + x 1 * u 0 1 := by rw [real_inner_comm, hinner x 0]
    have h1 : ⟪u 1, x⟫_ℝ = x 0 * u 1 0 + x 1 * u 1 1 := by rw [real_inner_comm, hinner x 1]
    have h2 : ⟪u 2, x⟫_ℝ = x 0 * u 2 0 + x 1 * u 2 1 := by rw [real_inner_comm, hinner x 2]
    rw [h0, h1, h2]
    ext j
    match j with
    | 0 =>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu00, hu01, hu10, hu11, hu20, hu21]
      ring
    | 1 =>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu00, hu01, hu10, hu11, hu20, hu21]
      calc _ = x 1 * (Real.sqrt 3 ^ 2 / 3) := by ring
        _ = x 1 := by rw [hsq3]; ring

/-- The closed unit disk is the John ellipsoid of the circumscribed planar equilateral triangle. -/
theorem isJohnEllipsoid_equilateralTriangleEuclideanFinTwo :
    equilateralTriangleEuclideanFinTwo.IsJohnEllipsoid (Ellipsoid.unitBall 2) := by
  refine isJohnEllipsoid_unitBall_of_isJohnDecomposition ?_
    isJohnDecomposition_equilateralTriangleEuclideanFinTwo
  intro x hx
  rw [Ellipsoid.mem_toConvexBody_iff, Ellipsoid.toSet_unitBall, mem_closedBall_zero_iff] at hx
  rw [mem_equilateralTriangleEuclideanFinTwo]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm_sq : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
    have h1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1)]
  · nlinarith [sq_nonneg (x 0 + 1 / 2), sq_nonneg (x 1 - Real.sqrt 3 / 2),
      sq_nonneg (Real.sqrt 3 / 2 * x 0 + 1 / 2 * x 1), hsq3]
  · nlinarith [sq_nonneg (x 0 + 1 / 2), sq_nonneg (x 1 + Real.sqrt 3 / 2),
      sq_nonneg (Real.sqrt 3 / 2 * x 0 - 1 / 2 * x 1), hsq3]

/-- Sharpness of the non-symmetric `n` inclusion bound in dimension `2`: the vertex `(-2, 0)` of
the equilateral triangle circumscribed about the unit disk has Euclidean norm `2`. -/
theorem exists_mem_equilateralTriangleEuclideanFinTwo_norm_eq_two :
    ∃ x ∈ equilateralTriangleEuclideanFinTwo, ‖x‖ = 2 := by
  refine ⟨WithLp.toLp 2 ![-2, 0], ?_, ?_⟩
  · rw [mem_equilateralTriangleEuclideanFinTwo]
    simp
    norm_num
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_zero, zero_pow two_ne_zero, add_zero]
    exact Real.sqrt_sq (by norm_num)

end SharpnessWitnesses

end ConvexBody
