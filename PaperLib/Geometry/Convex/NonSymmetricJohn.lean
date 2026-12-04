module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Convex.AffineNormalization
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Non-Symmetric John's Ellipsoid Theorem and Affine Cube Sandwiching

This module establishes John's ellipsoid theorem for general (not necessarily centrally symmetric)
convex bodies in finite-dimensional real inner product spaces (John 1948; Ball 1992), together with
the simplex asymmetry bound from `TauCeti.Analysis.Convex.AffineNormalization` and the affine
cube-sandwiching corollary in `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- `Convex.exists_mem_interior_neg_inv_finrank_smul_subset`: simplex asymmetry bound
  `-(1 / n) • (-c +ᵥ K) ⊆ -c +ᵥ K` in any nontrivial `n`-dimensional real normed space.
- `Convex.IsAffineJohnPosition`: `closedBall 0 1 ⊆ K` and `|S.det| ≤ 1` for every affine image
  `S (closedBall 0 1) + v ⊆ K`, with API (`isAffineJohnPosition_def`, `closedBall_subset`,
  `abs_det_le_one`, `isAffineJohnPosition_closedBall_one`, `isAffineJohnPosition_closedBall_iff`,
  `not_isAffineJohnPosition_empty`, `not_isAffineJohnPosition_closedBall_two`,
  `isAffineJohnPosition_image_linearIsometryEquiv_iff`, `isAffineJohnPosition_neg_iff`).
- `Convex.exists_affineEquiv_isAffineJohnPosition`: existence of affine John position.
- `Convex.johnContactSet`, `Convex.johnContactSet_def`, `Convex.mem_johnContactSet_iff`,
  `Convex.isCompact_johnContactSet`, `Convex.johnContactSet_closedBall_one`,
  `Convex.johnContactSet_closedBall_two`: contact set `{u | ‖u‖ = 1 ∧ ∀ x ∈ K, ⟪x, u⟫_ℝ ≤ 1}`.
- `Convex.IsAffineJohnPosition.exists_contact_inner_apply_add_nonneg`: first-order optimality.
- `Convex.IsAffineJohnPosition.exists_sum_rankOne_eq_id_and_sum_eq_zero`: non-symmetric John
  decomposition `∑ cᵢ • rankOne ℝ uᵢ uᵢ = id` with `∑ cᵢ • uᵢ = 0` and `∑ cᵢ = finrank ℝ E`.
- `Convex.IsAffineJohnPosition.johnContactSet_nonempty`,
  `Convex.IsAffineJohnPosition.subset_closedBall_finrank`,
  `Convex.IsAffineJohnPosition.neg_inv_finrank_smul_subset`,
  `Convex.exists_affineEquiv_john_ellipsoid`: outer-ball and asymmetry inclusions.
- `Convex.exists_affineEquiv_symmUnitCube_sandwich`: affine cube sandwiching in
  `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`).
-/

@[expose] public section

open Filter InnerProductSpace Metric Module Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Convex

/-! ### Simplex asymmetry bound -/

section SimplexAsymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Simplex asymmetry bound.** Every compact convex set `K` with nonempty interior in a
nontrivial `n`-dimensional real normed space contains an interior point `c` (the centroid of a
maximal-volume inscribed simplex) such that `-(1 / n) • (-c +ᵥ K) ⊆ -c +ᵥ K`. -/
theorem exists_mem_interior_neg_inv_finrank_smul_subset [Nontrivial E] {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty) :
    ∃ c ∈ interior K, -(1 / (finrank ℝ E : ℝ)) • (-c +ᵥ K) ⊆ -c +ᵥ K := by
  have hspan : affineSpan ℝ K = ⊤ := top_unique <|
    (isOpen_interior.affineSpan_eq_top hK_int).symm.le.trans (affineSpan_mono ℝ interior_subset)
  obtain ⟨b, hbK, hsub⟩ := hK_comp.exists_affineBasis_subset_image_homothety_convexHull hspan
    (Fintype.card_fin (finrank ℝ E + 1))
  set c : E := Finset.univ.centroid ℝ b
  have hΔ : convexHull ℝ (range b) ⊆ K := convexHull_min (range_subset_iff.2 hbK) hK_conv
  have hn : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (finrank_pos (R := ℝ) (M := E)).ne'
  refine ⟨c, interior_mono hΔ b.centroid_mem_interior_convexHull, ?_⟩
  rintro _ ⟨y, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hsub hx
  refine ⟨z, hΔ hz, ?_⟩
  simp only [AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub, neg_add_cancel_comm_assoc,
    smul_smul]
  rw [show -(1 / (finrank ℝ E : ℝ)) * -(finrank ℝ E : ℝ) = 1 by field_simp, one_smul]
  abel

end SimplexAsymmetry

/-! ### Affine John position -/

section AffineJohnPositionBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `K` of a real normed space `E` is in *affine John position* if the closed unit ball
`Metric.closedBall (0 : E) 1` lies in `K` and has maximal volume among all affine images
`S (closedBall 0 1) + v ⊆ K`, expressed linearly by `|S.det| ≤ 1`. Finite dimensionality is
required in theorems because `LinearMap.det` defaults to `1` on infinite-dimensional spaces. -/
def IsAffineJohnPosition (K : Set E) : Prop :=
  closedBall (0 : E) 1 ⊆ K ∧
    ∀ (S : E →L[ℝ] E) (v : E),
      MapsTo (fun x ↦ S x + v) (closedBall (0 : E) 1) K → |S.det| ≤ 1

/-- Definitional characterization of `IsAffineJohnPosition`. -/
theorem isAffineJohnPosition_def (K : Set E) :
    IsAffineJohnPosition K ↔
      closedBall (0 : E) 1 ⊆ K ∧
        ∀ (S : E →L[ℝ] E) (v : E),
          MapsTo (fun x ↦ S x + v) (closedBall (0 : E) 1) K → |S.det| ≤ 1 := Iff.rfl

theorem IsAffineJohnPosition.closedBall_subset {K : Set E} (hK : IsAffineJohnPosition K) :
    closedBall (0 : E) 1 ⊆ K := hK.1

theorem IsAffineJohnPosition.abs_det_le_one {K : Set E} (hK : IsAffineJohnPosition K)
    {S : E →L[ℝ] E} {v : E} (h : MapsTo (fun x ↦ S x + v) (closedBall (0 : E) 1) K) :
    |S.det| ≤ 1 := hK.2 S v h

theorem IsAffineJohnPosition.zero_mem {K : Set E} (hK : IsAffineJohnPosition K) : (0 : E) ∈ K :=
  hK.closedBall_subset (mem_closedBall_self zero_le_one)

theorem IsAffineJohnPosition.zero_mem_interior {K : Set E} (hK : IsAffineJohnPosition K) :
    (0 : E) ∈ interior K :=
  interior_mono (ball_subset_closedBall.trans hK.closedBall_subset)
    (by rw [isOpen_ball.interior_eq]; exact mem_ball_self one_pos)

theorem IsAffineJohnPosition.nonempty {K : Set E} (hK : IsAffineJohnPosition K) : K.Nonempty :=
  ⟨0, hK.zero_mem⟩

@[simp]
theorem not_isAffineJohnPosition_empty : ¬ IsAffineJohnPosition (∅ : Set E) := fun h ↦ h.zero_mem

end AffineJohnPositionBasic

section AffineJohnPosition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every contraction `S : E →L[ℝ] E` on a finite-dimensional real normed space has `|S.det| ≤ 1`,
proved by compactness of the operator unit ball applied to the iterates `S ^ k`. -/
private theorem abs_det_le_one_of_opNorm_le_one {S : E →L[ℝ] E} (hS : ‖S‖ ≤ 1) : |S.det| ≤ 1 := by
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

/-- Positive witness: the closed unit ball `Metric.closedBall (0 : E) 1` is in affine John
position. -/
@[simp]
theorem isAffineJohnPosition_closedBall_one : IsAffineJohnPosition (closedBall (0 : E) 1) := by
  refine ⟨Subset.rfl, fun S v hmaps ↦ abs_det_le_one_of_opNorm_le_one ?_⟩
  refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx ↦ ?_
  have h1 : ‖S x + v‖ ≤ 1 := mem_closedBall_zero_iff.1 (hmaps (mem_closedBall_zero_iff.2 hx.le))
  have h2 : ‖S (-x) + v‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 (hmaps (by rw [mem_closedBall_zero_iff, norm_neg, hx]))
  have hsub := norm_sub_le (S x + v) (S (-x) + v)
  rw [show (S x + v) - (S (-x) + v) = (2 : ℝ) • S x by rw [map_neg, two_smul]; abel,
    norm_smul, Real.norm_of_nonneg (by positivity)] at hsub
  linarith

/-- In a nontrivial finite-dimensional real normed space, the closed ball `closedBall 0 r` is in
affine John position if and only if `r = 1`. -/
@[grind =]
theorem isAffineJohnPosition_closedBall_iff [Nontrivial E] {r : ℝ} :
    IsAffineJohnPosition (closedBall (0 : E) r) ↔ r = 1 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact isAffineJohnPosition_closedBall_one⟩
  obtain ⟨u, hu⟩ := exists_norm_eq (E := E) one_pos.le
  have hr_ge : 1 ≤ r := by
    have := mem_closedBall_zero_iff.1 (h.closedBall_subset (mem_closedBall_zero_iff.2 hu.le))
    linarith
  have hmaps : MapsTo (fun x ↦ (r • ContinuousLinearMap.id ℝ E) x + (0 : E))
      (closedBall (0 : E) 1) (closedBall (0 : E) r) := fun x hx ↦ by
    rw [mem_closedBall_zero_iff] at hx ⊢
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, add_zero, norm_smul,
      Real.norm_of_nonneg (by linarith : 0 ≤ r)]
    nlinarith
  have hdet := h.abs_det_le_one hmaps
  rw [ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one,
    abs_of_nonneg (pow_nonneg (by linarith) _)] at hdet
  by_contra hne
  exact (one_lt_pow₀ (lt_of_le_of_ne hr_ge (Ne.symm hne))
    (finrank_pos (R := ℝ) (M := E)).ne').not_ge hdet

/-- Negative witness: in any nontrivial space, `closedBall (0 : E) 2` is not in affine John
position. -/
theorem not_isAffineJohnPosition_closedBall_two [Nontrivial E] :
    ¬ IsAffineJohnPosition (closedBall (0 : E) 2) := by
  rw [isAffineJohnPosition_closedBall_iff]; norm_num

private theorem abs_det_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) :
    |(U.toContinuousLinearEquiv : E →L[ℝ] E).det| = 1 := by
  have hle (V : E ≃ₗᵢ[ℝ] E) : |(V.toContinuousLinearEquiv : E →L[ℝ] E).det| ≤ 1 :=
    abs_det_le_one_of_opNorm_le_one (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simp [V.norm_map])
  have hmul : (U.toContinuousLinearEquiv : E →L[ℝ] E).det *
      (U.symm.toContinuousLinearEquiv : E →L[ℝ] E).det = 1 := by
    change LinearMap.det _ * LinearMap.det _ = 1
    rw [← LinearMap.det_comp, show ((U.toContinuousLinearEquiv : E →L[ℝ] E) : E →ₗ[ℝ] E).comp
        ((U.symm.toContinuousLinearEquiv : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id by ext x; simp,
      LinearMap.det_id]
  have habs : |(U.toContinuousLinearEquiv : E →L[ℝ] E).det| *
      |(U.symm.toContinuousLinearEquiv : E →L[ℝ] E).det| = 1 := by rw [← abs_mul, hmul, abs_one]
  nlinarith [hle U, hle U.symm, abs_nonneg (U.toContinuousLinearEquiv : E →L[ℝ] E).det,
    abs_nonneg (U.symm.toContinuousLinearEquiv : E →L[ℝ] E).det]

/-- Linear isometry equivalences preserve affine John position. -/
@[grind =]
theorem isAffineJohnPosition_image_linearIsometryEquiv_iff (U : E ≃ₗᵢ[ℝ] E) (K : Set E) :
    IsAffineJohnPosition (U '' K) ↔ IsAffineJohnPosition K := by
  have himg (V : E ≃ₗᵢ[ℝ] E) {A : Set E} (hA : IsAffineJohnPosition A) :
      IsAffineJohnPosition (V '' A) := by
    refine ⟨fun x hx ↦ ⟨V.symm x, hA.closedBall_subset ?_, V.apply_symm_apply x⟩,
      fun S v hmaps ↦ ?_⟩
    · rw [mem_closedBall_zero_iff] at hx ⊢; simpa [V.symm.norm_map] using hx
    · set S' : E →L[ℝ] E := (V.symm.toContinuousLinearEquiv : E →L[ℝ] E).comp S
      have hmaps' : MapsTo (fun x ↦ S' x + V.symm v) (closedBall (0 : E) 1) A := fun x hx ↦ by
        obtain ⟨y, hy, hyx⟩ := hmaps hx
        have heq : S' x + V.symm v = y := by
          dsimp only at hyx; change V.symm (S x) + V.symm v = y
          rw [← map_add, ← hyx, V.symm_apply_apply]
        dsimp only; rwa [heq]
      have hdet := hA.abs_det_le_one hmaps'
      have hcomp : S'.det = (V.symm.toContinuousLinearEquiv : E →L[ℝ] E).det * S.det :=
        LinearMap.det_comp _ _
      rwa [hcomp, abs_mul, abs_det_linearIsometryEquiv V.symm, one_mul] at hdet
  refine ⟨fun h ↦ ?_, himg U⟩
  have h' := himg U.symm h
  rwa [← image_comp, show (U.symm : E → E) ∘ U = id by ext x; simp, image_id] at h'

/-- Central reflection preserves affine John position. -/
@[grind =]
theorem isAffineJohnPosition_neg_iff (K : Set E) :
    IsAffineJohnPosition (-K) ↔ IsAffineJohnPosition K := by
  rw [show (-K : Set E) = (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) '' K by
    ext x; simp [Set.mem_neg]]
  exact isAffineJohnPosition_image_linearIsometryEquiv_iff (LinearIsometryEquiv.neg ℝ) K

/-- **Existence of a maximal-volume inscribed ellipsoid.** Every compact set `K` with nonempty
interior in a finite-dimensional real normed space can be placed into affine John position by an
affine equivalence `e : E ≃ᵃ[ℝ] E`. -/
theorem exists_affineEquiv_isAffineJohnPosition {K : Set E} (hK_comp : IsCompact K)
    (hK_int : (interior K).Nonempty) : ∃ e : E ≃ᵃ[ℝ] E, IsAffineJohnPosition (e '' K) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  set 𝒜 : Set ((E →L[ℝ] E) × E) :=
    {p | MapsTo (fun x ↦ p.1 x + p.2) (closedBall (0 : E) 1) K}
  obtain ⟨c, hc⟩ := hK_int
  obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  set r : ℝ := r' / 2 with hr_def
  have hr : 0 < r := half_pos hr'
  have hp₀ : (r • ContinuousLinearMap.id ℝ E, c) ∈ 𝒜 := fun x hx ↦ by
    rw [mem_closedBall_zero_iff] at hx
    refine interior_subset (hball ?_)
    dsimp only
    rw [mem_ball, dist_eq_norm, _root_.smul_apply, ContinuousLinearMap.id_apply,
      add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith [hr_def]
  have h𝒜_closed : IsClosed 𝒜 := by
    rw [show 𝒜 = ⋂ x ∈ closedBall (0 : E) 1, {p : (E →L[ℝ] E) × E | p.1 x + p.2 ∈ K} by
      ext p; simp [𝒜, MapsTo]]
    exact isClosed_biInter fun x _ ↦ hK_comp.isClosed.preimage
      (((ContinuousLinearMap.apply ℝ E x).continuous.comp continuous_fst).add continuous_snd)
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
  set B : ℝ := max R 0
  have hK_bd (y : E) (hy : y ∈ K) : ‖y‖ ≤ B :=
    (mem_closedBall_zero_iff.1 (hR hy)).trans (le_max_left R 0)
  have h𝒜_sub : 𝒜 ⊆ closedBall (0 : (E →L[ℝ] E) × E) (2 * B) := by
    rintro ⟨S, v⟩ hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    have hv : ‖v‖ ≤ B := hK_bd v (by simpa using hp (mem_closedBall_self zero_le_one))
    refine ⟨ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith [le_max_right R 0])
      fun x hx ↦ ?_, by linarith [le_max_right R 0]⟩
    have h1 : ‖S x + v‖ ≤ B := hK_bd _ (hp (mem_closedBall_zero_iff.2 hx.le))
    have hsub := norm_sub_le (S x + v) v
    rw [add_sub_cancel_right] at hsub
    linarith
  obtain ⟨⟨T₀, v₀⟩, hT₀v₀, hmax⟩ :=
    ((isCompact_closedBall _ _).of_isClosed_subset h𝒜_closed h𝒜_sub).exists_isMaxOn ⟨_, hp₀⟩
      ((ContinuousLinearMap.continuous_det.comp continuous_fst).abs.continuousOn)
  have hpos : 0 < |T₀.det| := by
    have hle : |(r • ContinuousLinearMap.id ℝ E).det| ≤ |T₀.det| := hmax hp₀
    rw [ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one,
      abs_of_nonneg (pow_nonneg hr.le _)] at hle
    exact (pow_pos hr _).trans_le hle
  let T : E ≃L[ℝ] E := T₀.toContinuousLinearEquivOfDetNeZero (abs_pos.1 hpos)
  let e : E ≃ᵃ[ℝ] E := (T.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E v₀)).symm
  have he_symm (x : E) : e.symm x = T₀ x + v₀ := add_comm v₀ (T₀ x)
  refine ⟨e, fun x hx ↦ ⟨e.symm x, by rw [he_symm]; exact hT₀v₀ hx, e.apply_symm_apply x⟩,
    fun S w hmaps ↦ ?_⟩
  have hcomp_mem : (T₀.comp S, T₀ w + v₀) ∈ 𝒜 := fun x hx ↦ by
    obtain ⟨y, hyK, hyx⟩ := hmaps hx
    dsimp only at hyx ⊢
    rwa [ContinuousLinearMap.comp_apply, ← add_assoc, ← map_add, ← he_symm, ← hyx,
      e.symm_apply_apply]
  have hle : |(T₀.comp S).det| ≤ |T₀.det| := hmax hcomp_mem
  rw [show (T₀.comp S).det = T₀.det * S.det from LinearMap.det_comp _ _, abs_mul] at hle
  exact (mul_le_iff_le_one_right hpos).1 hle

end AffineJohnPosition

/-! ### Contact set and support function helpers -/

section ContactSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The contact set of `K`: unit vectors `u` for which `⟪·, u⟫ ≤ 1` on `K`. When `K` contains the
closed unit ball, these are the unit vectors whose supporting hyperplane to the unit ball also
supports `K`. -/
def johnContactSet (K : Set E) : Set E :=
  {u : E | ‖u‖ = 1 ∧ ∀ x ∈ K, ⟪x, u⟫_ℝ ≤ 1}

/-- Definitional characterization of `johnContactSet`. -/
theorem johnContactSet_def (K : Set E) :
    johnContactSet K = {u : E | ‖u‖ = 1 ∧ ∀ x ∈ K, ⟪x, u⟫_ℝ ≤ 1} := rfl

@[simp, grind =]
theorem mem_johnContactSet_iff {K : Set E} {u : E} :
    u ∈ johnContactSet K ↔ ‖u‖ = 1 ∧ ∀ x ∈ K, ⟪x, u⟫_ℝ ≤ 1 := Iff.rfl

theorem johnContactSet_subset_sphere (K : Set E) : johnContactSet K ⊆ sphere (0 : E) 1 :=
  fun _ hu ↦ mem_sphere_zero_iff_norm.2 hu.1

/-- In a finite-dimensional real inner product space, `johnContactSet K` is always compact. -/
theorem isCompact_johnContactSet [FiniteDimensional ℝ E] (K : Set E) :
    IsCompact (johnContactSet K) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  rw [show johnContactSet K = sphere (0 : E) 1 ∩ ⋂ x ∈ K, {u : E | ⟪x, u⟫_ℝ ≤ 1} by
    ext u; simp [mem_johnContactSet_iff]]
  exact (isCompact_sphere (0 : E) 1).inter_right <|
    isClosed_biInter fun x _ ↦ isClosed_le (by fun_prop) continuous_const

/-- Positive witness: the contact set of the closed unit ball is the entire unit sphere. -/
@[simp, grind =]
theorem johnContactSet_closedBall_one :
    johnContactSet (closedBall (0 : E) 1) = sphere (0 : E) 1 := by
  ext u
  rw [mem_johnContactSet_iff, mem_sphere_zero_iff_norm]
  refine ⟨And.left, fun hu ↦ ⟨hu, fun x hx ↦ ?_⟩⟩
  calc ⟪x, u⟫_ℝ ≤ ‖x‖ * ‖u‖ := real_inner_le_norm x u
    _ ≤ 1 * 1 := mul_le_mul (mem_closedBall_zero_iff.1 hx) hu.le (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Negative witness: the contact set of `closedBall (0 : E) 2` is empty. -/
@[simp, grind =]
theorem johnContactSet_closedBall_two : johnContactSet (closedBall (0 : E) 2) = ∅ := by
  ext u
  simp only [mem_johnContactSet_iff, mem_empty_iff_false, iff_false, not_and]
  intro hu hle
  have hval := hle ((2 : ℝ) • u) (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one])
  rw [inner_smul_left, real_inner_self_eq_norm_sq, hu] at hval
  norm_num at hval

/-! #### Internal support-function helpers -/

private noncomputable def supportVal (K : Set E) (w : E) : ℝ :=
  sSup ((fun x ↦ ⟪x, w⟫_ℝ) '' K)

private theorem exists_supportVal_eq {K : Set E} (hK_comp : IsCompact K) (hKne : K.Nonempty)
    (w : E) : ∃ x ∈ K, ⟪x, w⟫_ℝ = supportVal K w := by
  have hcont : Continuous fun x : E ↦ ⟪x, w⟫_ℝ := by fun_prop
  obtain ⟨x, hx, hmax⟩ := hK_comp.exists_isMaxOn hKne hcont.continuousOn
  exact ⟨x, hx, le_antisymm (le_csSup (hK_comp.image hcont).bddAbove ⟨x, hx, rfl⟩)
    (csSup_le (hKne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy))⟩

private theorem inner_le_supportVal {K : Set E} (hK_comp : IsCompact K) {x : E} (hx : x ∈ K)
    (w : E) : ⟪x, w⟫_ℝ ≤ supportVal K w :=
  le_csSup (hK_comp.image (by fun_prop : Continuous fun z : E ↦ ⟪z, w⟫_ℝ)).bddAbove ⟨x, hx, rfl⟩

private theorem one_le_supportVal {K : Set E} (hK_comp : IsCompact K)
    (hball : closedBall (0 : E) 1 ⊆ K) {w : E} (hw : ‖w‖ = 1) : 1 ≤ supportVal K w := by
  have h := inner_le_supportVal hK_comp (hball (mem_closedBall_zero_iff.2 hw.le)) w
  rwa [real_inner_self_eq_norm_sq, hw, one_pow] at h

private theorem continuous_supportVal {K : Set E} (hK_comp : IsCompact K) (hKne : K.Nonempty) :
    Continuous (supportVal K) := by
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
  set B : ℝ := max R 0
  have hle (w₁ w₂ : E) : supportVal K w₁ - supportVal K w₂ ≤ B * ‖w₁ - w₂‖ := by
    obtain ⟨x, hx, hxw⟩ := exists_supportVal_eq hK_comp hKne w₁
    calc supportVal K w₁ - supportVal K w₂ ≤ ⟪x, w₁⟫_ℝ - ⟪x, w₂⟫_ℝ := by
            linarith [inner_le_supportVal hK_comp hx w₂]
      _ = ⟪x, w₁ - w₂⟫_ℝ := (inner_sub_right x w₁ w₂).symm
      _ ≤ ‖x‖ * ‖w₁ - w₂‖ := real_inner_le_norm x (w₁ - w₂)
      _ ≤ B * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right
            ((mem_closedBall_zero_iff.1 (hR hx)).trans (le_max_left R 0)) (norm_nonneg _)
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal B) fun w₁ w₂ ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal B (le_max_right R 0), abs_le]
  exact ⟨by have := hle w₂ w₁; rw [norm_sub_rev] at this; linarith, hle w₁ w₂⟩

private theorem mem_of_forall_inner_le_supportVal [FiniteDimensional ℝ E] {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hKne : K.Nonempty) {y : E}
    (hy : ∀ w : E, ‖w‖ = 1 → ⟪y, w⟫_ℝ ≤ supportVal K w) : y ∈ K := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  by_contra hyK
  obtain ⟨f, t, hft, hfy⟩ := geometric_hahn_banach_closed_point hK_conv hK_comp.isClosed hyK
  set u : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfu (x : E) : f x = ⟪x, u⟫_ℝ := by
    rw [real_inner_comm]; change f x = (InnerProductSpace.toDual ℝ E) u x; simp [u]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 fun hu0 ↦ by
    obtain ⟨x₀, hx₀⟩ := hKne
    have h1 := hft x₀ hx₀
    rw [hfu, hu0, inner_zero_right] at h1
    rw [hfu, hu0, inner_zero_right] at hfy; linarith
  set w : E := ‖u‖⁻¹ • u
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  obtain ⟨x₀, hx₀, hxw⟩ := exists_supportVal_eq hK_comp hKne w
  have hlt : ⟪x₀, u⟫_ℝ < ⟪y, u⟫_ℝ := lt_trans (hfu x₀ ▸ hft x₀ hx₀) (hfu y ▸ hfy)
  have hle := hy w hw
  rw [← hxw, inner_smul_right, inner_smul_right] at hle
  linarith [mul_lt_mul_of_pos_left hlt (inv_pos.2 hu_pos)]

end ContactSet

/-! ### Non-symmetric John's theorem (first-order optimality & decomposition) -/

section JohnDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If a continuous function `φ : E → ℝ` is strictly negative on `johnContactSet K`, then there
exist `s > 0` and `r > 0` such that `φ u < -s` on `johnContactSet K` and `1 + r ≤ supportVal K w`
for every unit vector `w` with `-s ≤ φ w`. -/
private theorem exists_supportVal_gap {K : Set E} (hK_comp : IsCompact K)
    (hK : IsAffineJohnPosition K) {φ : E → ℝ} (hφ : Continuous φ)
    (hneg : ∀ u ∈ johnContactSet K, φ u < 0) :
    ∃ s r : ℝ, 0 < s ∧ 0 < r ∧ ∀ w : E, ‖w‖ = 1 → -s ≤ φ w → 1 + r ≤ supportVal K w := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨s, hs, hsC⟩ : ∃ s : ℝ, 0 < s ∧ ∀ u ∈ johnContactSet K, φ u < -s := by
    rcases (johnContactSet K).eq_empty_or_nonempty with hC₀ | hCne
    · exact ⟨1, one_pos, fun u hu ↦ by simp [hC₀] at hu⟩
    · obtain ⟨u₀, hu₀, hmax⟩ := (isCompact_johnContactSet K).exists_isMaxOn hCne hφ.continuousOn
      exact ⟨-φ u₀ / 2, by linarith [hneg u₀ hu₀], fun u hu ↦ by
        have : φ u ≤ φ u₀ := hmax hu; linarith [hneg u₀ hu₀]⟩
  set A : Set E := sphere (0 : E) 1 ∩ {w | -s ≤ φ w}
  have hA : IsCompact A :=
    (isCompact_sphere (0 : E) 1).inter_right (isClosed_le continuous_const hφ)
  rcases A.eq_empty_or_nonempty with hA₀ | hAne
  · exact ⟨s, 1, hs, one_pos, fun w hw hφw ↦ by
      have : w ∈ A := ⟨mem_sphere_zero_iff_norm.2 hw, hφw⟩; simp [hA₀] at this⟩
  · obtain ⟨w₀, ⟨hw₀s, hw₀φ⟩, hmin⟩ :=
      hA.exists_isMinOn hAne (continuous_supportVal hK_comp hK.nonempty).continuousOn
    have hw₀ : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.1 hw₀s
    have hgt1 : 1 < supportVal K w₀ :=
      lt_of_le_of_ne (one_le_supportVal hK_comp hK.closedBall_subset hw₀) fun heq ↦ by
        have hw₀C : w₀ ∈ johnContactSet K :=
          ⟨hw₀, fun x hx ↦ (inner_le_supportVal hK_comp hx w₀).trans heq.symm.le⟩
        have : -s ≤ φ w₀ := hw₀φ
        linarith [hsC w₀ hw₀C]
    refine ⟨s, supportVal K w₀ - 1, hs, by linarith, fun w hw hφw ↦ ?_⟩
    have : supportVal K w₀ ≤ supportVal K w := hmin ⟨mem_sphere_zero_iff_norm.2 hw, hφw⟩
    linarith

/-- **First-order optimality of affine John position.** If a compact convex set `K` is in affine
John position in a nontrivial finite-dimensional real inner product space, then for every operator
`H : E →L[ℝ] E` with `0 ≤ trace H` and every vector `v : E`, some contact point
`u ∈ johnContactSet K` satisfies `0 ≤ ⟪u, H u⟫ + ⟪v, u⟫`. -/
theorem IsAffineJohnPosition.exists_contact_inner_apply_add_nonneg [Nontrivial E] {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK : IsAffineJohnPosition K)
    (H : E →L[ℝ] E) (hH : 0 ≤ LinearMap.trace ℝ E H) (v : E) :
    ∃ u ∈ johnContactSet K, 0 ≤ ⟪u, H u⟫_ℝ + ⟪v, u⟫_ℝ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  by_contra! hneg
  set φ : E → ℝ := fun w ↦ ⟪w, H w⟫_ℝ + ⟪v, w⟫_ℝ
  obtain ⟨s, r, hs, hr, hrA⟩ := exists_supportVal_gap hK_comp hK (by fun_prop : Continuous φ) hneg
  set H' : E →L[ℝ] E := ContinuousLinearMap.adjoint H
  obtain ⟨P, hP⟩ := ContinuousLinearMap.exists_le_norm_det_id_sub_smul (-H)
  have hsmall (M L : ℝ) (hL : 0 < L) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * M < L :=
    nhdsWithin_le_nhds (((continuous_id.mul continuous_const).tendsto' 0 0
      (zero_mul M)).eventually (gt_mem_nhds hL))
  obtain ⟨δ, ⟨⟨⟨⟨hδ₁, hδ₂⟩, hδ₃⟩, hδ₄⟩, hδ₅⟩, hδ⟩ :=
    ((((hsmall 1 1 one_pos).and (hsmall (‖v‖ + s / 2) 1 one_pos)).and
      (hsmall (‖H'‖ ^ 2) s hs)).and
      (hsmall (‖H'‖ + ‖v‖ + s / 2 * (1 + r)) r hr)).and
      (hsmall P (s / 2) (half_pos hs)) |>.and self_mem_nhdsWithin |>.exists
  replace hδ₁ : δ < 1 := by simpa using hδ₁
  set c : ℝ := 1 - δ * (s / 2) with hc_def
  have hc : 0 < c := by nlinarith [hc_def, norm_nonneg v]
  have hunit (w : E) (hw : ‖w‖ = 1) : ‖w + δ • H' w‖ + δ * ⟪v, w⟫_ℝ ≤ c * supportVal K w := by
    have hH'w : ‖H' w‖ ≤ ‖H'‖ := by simpa [hw] using H'.le_opNorm w
    have hvw : ⟪v, w⟫_ℝ ≤ ‖v‖ := by simpa [hw] using real_inner_le_norm v w
    by_cases hcase : φ w < -s
    · have hrhs : 0 ≤ 1 - δ * (⟪v, w⟫_ℝ + s / 2) := by
        linarith [mul_le_mul_of_nonneg_left (show ⟪v, w⟫_ℝ + s / 2 ≤ ‖v‖ + s / 2 by linarith) hδ.le]
      have hsq : ‖w + δ • H' w‖ ^ 2 ≤ (1 - δ * (⟪v, w⟫_ℝ + s / 2)) ^ 2 := by
        rw [norm_add_sq_real, hw, inner_smul_right,
          show ⟪w, H' w⟫_ℝ = ⟪w, H w⟫_ℝ by
            rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm],
          norm_smul, Real.norm_of_nonneg hδ.le, mul_pow]
        have : δ ^ 2 * ‖H' w‖ ^ 2 ≤ δ ^ 2 * ‖H'‖ ^ 2 := by gcongr
        nlinarith [mul_lt_mul_of_pos_left hδ₃ hδ, mul_lt_mul_of_pos_left hcase hδ,
          sq_nonneg (δ * (⟪v, w⟫_ℝ + s / 2))]
      linarith [hc_def, (pow_le_pow_iff_left₀ (norm_nonneg _) hrhs two_ne_zero).1 hsq,
        le_mul_of_one_le_right hc.le (one_le_supportVal hK_comp hK.closedBall_subset hw)]
    · have htri : ‖w + δ • H' w‖ ≤ 1 + δ * ‖H'‖ :=
        (norm_add_le _ _).trans (by rw [hw, norm_smul, Real.norm_of_nonneg hδ.le]; gcongr)
      nlinarith [hc_def, mul_le_mul_of_nonneg_left (hrA w hw (not_lt.1 hcase)) hc.le]
  set S : E →L[ℝ] E := c⁻¹ • (ContinuousLinearMap.id ℝ E + δ • H)
  set b : E := c⁻¹ • (δ • v)
  have hmaps : MapsTo (fun x ↦ S x + b) (closedBall (0 : E) 1) K := fun x hx ↦ by
    refine mem_of_forall_inner_le_supportVal hK_conv hK_comp hK.nonempty fun w hw ↦ ?_
    have hinner : ⟪S x + b, w⟫_ℝ = c⁻¹ * (⟪x, w + δ • H' w⟫_ℝ + δ * ⟪v, w⟫_ℝ) := by
      have hadj : ⟪x, H' w⟫_ℝ = ⟪H x, w⟫_ℝ := ContinuousLinearMap.adjoint_inner_right H x w
      simp only [S, b, _root_.smul_apply, _root_.add_apply, ContinuousLinearMap.id_apply,
        inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_add_right, inner_smul_right,
        hadj]
      ring
    have hcs : ⟪x, w + δ • H' w⟫_ℝ ≤ ‖w + δ • H' w‖ := (real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hx) (norm_nonneg _)).trans_eq
        (one_mul _)
    rw [hinner]
    calc c⁻¹ * (⟪x, w + δ • H' w⟫_ℝ + δ * ⟪v, w⟫_ℝ)
        ≤ c⁻¹ * (‖w + δ • H' w‖ + δ * ⟪v, w⟫_ℝ) := by gcongr
      _ ≤ c⁻¹ * (c * supportVal K w) := by gcongr; exact hunit w hw
      _ = supportVal K w := inv_mul_cancel_left₀ hc.ne' _
  have hdet := hK.abs_det_le_one hmaps
  rw [ContinuousLinearMap.det_smul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.2 hc.le) _),
    inv_pow, inv_mul_le_one₀ (pow_pos hc _)] at hdet
  have hraw : 1 - δ * LinearMap.trace ℝ E (-H) - P * δ ^ 2 ≤
      |(ContinuousLinearMap.id ℝ E - δ • (-H)).det| := by
    simpa [RCLike.re_to_real] using hP δ ⟨hδ.le, hδ₁.le⟩
  rw [show LinearMap.trace ℝ E (-H) = -LinearMap.trace ℝ E H from
      map_neg (LinearMap.trace ℝ E) (H : E →ₗ[ℝ] E),
    show ContinuousLinearMap.id ℝ E - δ • (-H) = ContinuousLinearMap.id ℝ E + δ • H by
      simp [sub_neg_eq_add]] at hraw
  have hcn : c ^ finrank ℝ E ≤ c :=
    pow_le_of_le_one hc.le (by nlinarith [hc_def]) (finrank_pos (R := ℝ) (M := E)).ne'
  nlinarith [hc_def, mul_lt_mul_of_pos_left hδ₅ hδ, mul_nonneg hδ.le hH]

/-- In orthonormal-basis coordinates, the pair `((n⁻¹) • I, 0)` lies in the convex hull of the
pairs `((⟪b p.1, u⟫ * ⟪u, b p.2⟫), u)` over contact points `u ∈ johnContactSet K`. -/
private theorem inv_finrank_smul_zero_mem_convexHull [Nontrivial E] {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK : IsAffineJohnPosition K)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ((finrank ℝ E : ℝ)⁻¹ • (fun p : ι × ι ↦ ⟪b p.1, b p.2⟫_ℝ), (0 : E)) ∈
      convexHull ℝ ((fun u : E ↦ (fun p : ι × ι ↦ ⟪b p.1, u⟫_ℝ * ⟪u, b p.2⟫_ℝ, u)) ''
        johnContactSet K) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set n := finrank ℝ E
  set M : E → (ι × ι → ℝ) × E := fun u ↦ (fun p : ι × ι ↦ ⟪b p.1, u⟫_ℝ * ⟪u, b p.2⟫_ℝ, u)
  set I₀ : ι × ι → ℝ := fun p ↦ ⟪b p.1, b p.2⟫_ℝ
  have hQ : IsCompact (convexHull ℝ (M '' johnContactSet K)) :=
    ((isCompact_johnContactSet K).image (by fun_prop : Continuous M)).convexHull
  by_contra hx
  obtain ⟨f, t, hft, hfQ⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hQ.isClosed hx
  set f₁ : (ι × ι → ℝ) →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ (ι × ι → ℝ) E)
  set f₂ : E →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inr ℝ (ι × ι → ℝ) E)
  have hf_split (A : ι × ι → ℝ) (y : E) : f (A, y) = f₁ A + f₂ y := by
    conv_lhs => rw [show (A, y) = (A, 0) + (0, y) by simp]
    rw [map_add]; rfl
  set e : ι × ι → ι × ι → ℝ := fun p q ↦ if p = q then 1 else 0
  have hf₁ (A : ι × ι → ℝ) : f₁ A = ∑ p, A p * f₁ (e p) := by
    simpa [smul_eq_mul] using (f₁ : (ι × ι → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ A
  set v₀ : E := (InnerProductSpace.toDual ℝ E).symm f₂
  have hf₂ (y : E) : f₂ y = ⟪v₀, y⟫_ℝ := by
    change f₂ y = (InnerProductSpace.toDual ℝ E) v₀ y; simp [v₀]
  let H : E →L[ℝ] E :=
    t • ContinuousLinearMap.id ℝ E - ∑ p, f₁ (e p) • rankOne ℝ (b p.2) (b p.1)
  have hHu (u : E) (hu : ‖u‖ = 1) : ⟪u, H u⟫_ℝ + ⟪-v₀, u⟫_ℝ = t - f (M u) := by
    rw [hf_split, hf₁, hf₂]
    simp only [H, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      _root_.sum_apply, rankOne_apply, inner_sub_right, inner_smul_right, inner_sum,
      inner_neg_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    rw [show ∑ p : ι × ι, f₁ (e p) * (⟪b p.1, u⟫_ℝ * ⟪u, b p.2⟫_ℝ) =
        ∑ p : ι × ι, (M u).1 p * f₁ (e p) from Finset.sum_congr rfl fun p _ ↦ by dsimp [M]; ring]
    ring
  have htr : LinearMap.trace ℝ E H = t * n - f₁ I₀ := by
    have hθ : LinearMap.trace ℝ E H =
        ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)) H := rfl
    rw [hf₁ I₀, hθ]; simp [H, trace_rankOne, I₀, n, mul_comm]
  have hfI : f ((n : ℝ)⁻¹ • I₀, (0 : E)) = (n : ℝ)⁻¹ * f₁ I₀ := by
    rw [hf_split, map_smul, smul_eq_mul, map_zero, add_zero]
  rw [hfI, inv_mul_lt_iff₀ (Nat.cast_pos.2 (finrank_pos (R := ℝ) (M := E)))] at hft
  obtain ⟨u, hu, hnonneg⟩ :=
    hK.exists_contact_inner_apply_add_nonneg hK_conv hK_comp H (by linarith) (-v₀)
  linarith [hfQ (M u) (subset_convexHull ℝ _ ⟨u, hu, rfl⟩), hHu u hu.1]

/-- **John's theorem (non-symmetric decomposition).** For any compact convex set `K` in affine John
position in a finite-dimensional real inner product space `E`, there exist finitely many contact
points `u i ∈ johnContactSet K` and strictly positive weights `c i` such that
`∑ i, c i = finrank ℝ E`, `∑ i, c i • rankOne ℝ (u i) (u i) = id`, and `∑ i, c i • u i = 0`. -/
theorem IsAffineJohnPosition.exists_sum_rankOne_eq_id_and_sum_eq_zero {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK : IsAffineJohnPosition K) :
    ∃ (m : ℕ) (u : Fin m → E) (c : Fin m → ℝ),
      (∀ i, u i ∈ johnContactSet K) ∧
      (∀ i, 0 < c i) ∧
      ∑ i, c i = finrank ℝ E ∧
      ∑ i, c i • rankOne ℝ (u i) (u i) = ContinuousLinearMap.id ℝ E ∧
      ∑ i, c i • u i = 0 := by
  classical
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      by simp [finrank_zero_of_subsingleton], by ext x; exact Subsingleton.elim _ _, by simp⟩
  set n := finrank ℝ E
  have hn : 0 < n := finrank_pos
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨ι, _, z, w, hzs, -, hw₀, hw₁, hwz⟩ :=
    eq_pos_convex_span_of_mem_convexHull (inv_finrank_smul_zero_mem_convexHull hK_conv hK_comp hK b)
  choose u hu hMu using fun i ↦ hzs (mem_range_self i)
  let σ := Fintype.equivFin ι
  refine ⟨Fintype.card ι, u ∘ σ.symm, fun j ↦ n * w (σ.symm j),
    fun j ↦ hu (σ.symm j), fun j ↦ mul_pos (Nat.cast_pos.2 hn) (hw₀ (σ.symm j)), ?_, ?_, ?_⟩
  · rw [σ.symm.sum_comp (fun i ↦ (n : ℝ) * w i), ← Finset.mul_sum, hw₁, mul_one]
  · simp only [Function.comp_apply]
    rw [σ.symm.sum_comp (fun i ↦ ((n : ℝ) * w i) • rankOne ℝ (u i) (u i))]
    apply ContinuousLinearMap.coe_injective
    refine b.toBasis.ext fun k ↦ ext_inner_left_basis b.toBasis fun j ↦ ?_
    have hjk := congrFun (congrArg Prod.fst hwz) (j, k)
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← hMu] at hjk
    simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, _root_.sum_apply,
      _root_.smul_apply, rankOne_apply, ContinuousLinearMap.id_apply, inner_sum, inner_smul_right]
    calc ∑ i, (n : ℝ) * w i * (⟪u i, b k⟫_ℝ * ⟪b j, u i⟫_ℝ)
        = n * ∑ i, w i * (⟪b j, u i⟫_ℝ * ⟪u i, b k⟫_ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ⟪b j, b k⟫_ℝ := by rw [hjk, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')]
  · simp only [Function.comp_apply]
    rw [σ.symm.sum_comp (fun i ↦ ((n : ℝ) * w i) • u i)]
    have hsnd := congrArg Prod.snd hwz
    simp only [Prod.snd_sum, Prod.smul_snd, ← hMu] at hsnd
    calc ∑ i, ((n : ℝ) * w i) • u i = (n : ℝ) • ∑ i, w i • u i := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
      _ = 0 := by rw [hsnd, smul_zero]

/-- Every compact convex set in affine John position in a nontrivial finite-dimensional real inner
product space has at least one contact point. -/
theorem IsAffineJohnPosition.johnContactSet_nonempty [Nontrivial E] {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK : IsAffineJohnPosition K) :
    (johnContactSet K).Nonempty := by
  obtain ⟨u, hu, -⟩ := hK.exists_contact_inner_apply_add_nonneg hK_conv hK_comp 0 (by simp) 0
  exact ⟨u, hu⟩

/-! ### Outer ball, asymmetry bound, and full John ellipsoid theorem -/

/-- **Outer ball inclusion.** Every compact convex set `K` in affine John position in an
`n`-dimensional real inner product space satisfies `K ⊆ Metric.closedBall 0 n`. -/
theorem IsAffineJohnPosition.subset_closedBall_finrank {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK : IsAffineJohnPosition K) :
    K ⊆ closedBall (0 : E) (finrank ℝ E) := by
  obtain ⟨m, u, c, hu, hc, hcsum, hid, hzero⟩ :=
    hK.exists_sum_rankOne_eq_id_and_sum_eq_zero hK_conv hK_comp
  intro x hx
  rw [mem_closedBall_zero_iff]
  have hsum_zero : ∑ i, c i * ⟪x, u i⟫_ℝ = 0 := by
    simpa only [inner_sum, inner_smul_right, inner_zero_right] using
      congrArg (fun z : E ↦ ⟪x, z⟫_ℝ) hzero
  have hsq : ‖x‖ ^ 2 = ∑ i, c i * (1 - ⟪x, u i⟫_ℝ) * (-⟪x, u i⟫_ℝ) := by
    have h := congrArg (fun A : E →L[ℝ] E ↦ ⟪x, A x⟫_ℝ) hid
    simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply, ContinuousLinearMap.id_apply,
      inner_sum, inner_smul_right, real_inner_self_eq_norm_sq] at h
    rw [show ∑ i, c i * (1 - ⟪x, u i⟫_ℝ) * (-⟪x, u i⟫_ℝ) =
        ∑ i, c i * ⟪x, u i⟫_ℝ * ⟪x, u i⟫_ℝ - ∑ i, c i * ⟪x, u i⟫_ℝ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
      hsum_zero, sub_zero, ← h]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (u i) x]; ring
  have hle : ‖x‖ ^ 2 ≤ (finrank ℝ E : ℝ) * ‖x‖ := by
    calc ‖x‖ ^ 2 = ∑ i, c i * (1 - ⟪x, u i⟫_ℝ) * (-⟪x, u i⟫_ℝ) := hsq
      _ ≤ ∑ i, c i * (1 - ⟪x, u i⟫_ℝ) * ‖x‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ((abs_real_inner_le_norm x (u i)).trans
            (by rw [(hu i).1, mul_one]))) (mul_nonneg (hc i).le (sub_nonneg.2 ((hu i).2 x hx)))
      _ = (∑ i, c i - ∑ i, c i * ⟪x, u i⟫_ℝ) * ‖x‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (finrank ℝ E : ℝ) * ‖x‖ := by rw [hcsum, hsum_zero, sub_zero]
  nlinarith [norm_nonneg x]

/-- **Asymmetry bound in affine John position.** Every compact convex set `K` in affine John
position in a nontrivial `n`-dimensional real inner product space satisfies
`-(1 / n) • K ⊆ K`. -/
theorem IsAffineJohnPosition.neg_inv_finrank_smul_subset [Nontrivial E] {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK : IsAffineJohnPosition K) :
    -(1 / (finrank ℝ E : ℝ)) • K ⊆ K := by
  have hn_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 (finrank_pos (R := ℝ) (M := E))
  rintro _ ⟨x, hx, rfl⟩
  refine hK.closedBall_subset ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg, one_div,
    abs_of_pos (inv_pos.2 hn_pos)]
  exact (inv_mul_le_one₀ hn_pos).2
    (mem_closedBall_zero_iff.1 (hK.subset_closedBall_finrank hK_conv hK_comp hx))

/-- **Non-symmetric John's ellipsoid theorem.** Every compact convex set `K` with nonempty interior
in a nontrivial `n`-dimensional real inner product space `E` admits an affine equivalence
`e : E ≃ᵃ[ℝ] E` such that `closedBall 0 1 ⊆ e '' K ⊆ closedBall 0 n` and
`-(1 / n) • (e '' K) ⊆ e '' K`. -/
theorem exists_affineEquiv_john_ellipsoid [Nontrivial E] {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty) :
    ∃ e : E ≃ᵃ[ℝ] E,
      closedBall (0 : E) 1 ⊆ e '' K ∧
      e '' K ⊆ closedBall (0 : E) (finrank ℝ E) ∧
      -(1 / (finrank ℝ E : ℝ)) • (e '' K) ⊆ e '' K := by
  obtain ⟨e, he⟩ := exists_affineEquiv_isAffineJohnPosition hK_comp hK_int
  have hconv' : Convex ℝ (e '' K) := hK_conv.affine_image e.toAffineMap
  have hcomp' : IsCompact (e '' K) := hK_comp.image
    (AffineMap.continuous_linear_iff.1 e.toAffineMap.linear.continuous_of_finiteDimensional)
  exact ⟨e, he.closedBall_subset, he.subset_closedBall_finrank hconv' hcomp',
    he.neg_inv_finrank_smul_subset hconv' hcomp'⟩

end JohnDecomposition

/-! ### Affine cube sandwiching in `EuclideanSpace ℝ (Fin n)` -/

section CubeSandwich

/-- **Affine cube-sandwiching corollary.** Every compact convex set `K` with nonempty interior in
`EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) admits an affine equivalence `e` sandwiching `e '' K` between
the symmetric unit cube `{x | ∀ i, |x i| ≤ 1}` and its `n ^ (3 / 2)`-dilate while keeping
`-(1 / n) • (e '' K) ⊆ e '' K`. -/
theorem exists_affineEquiv_symmUnitCube_sandwich {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} ⊆ e '' K ∧
      e '' K ⊆ ((n : ℝ) ^ (3 / 2 : ℝ)) • {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} ∧
      -(1 / (n : ℝ)) • (e '' K) ⊆ e '' K := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨0, EuclideanSpace.single
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1, fun h ↦ by
      have := congrFun (congrArg WithLp.ofLp h) ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
      norm_num at this⟩⟩
  obtain ⟨e₀, hball, houter, hsymm⟩ := exists_affineEquiv_john_ellipsoid hK_conv hK_comp hK_int
  rw [finrank_euclideanSpace_fin] at houter hsymm
  let s : ℝˣ := Units.mk0 √(n : ℝ) hsqrt_pos.ne'
  let e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e₀.trans (AffineEquiv.homothetyUnitsMulHom (0 : EuclideanSpace ℝ (Fin n)) s)
  have he_apply (x : EuclideanSpace ℝ (Fin n)) : e x = √(n : ℝ) • e₀ x := by
    simp [e, s, AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply]
  have himg : e '' K = √(n : ℝ) • (e₀ '' K) := by
    ext y
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨e₀ x, ⟨x, hx, rfl⟩, (he_apply x).symm⟩,
      by rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, he_apply x⟩⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [himg]
    intro x hx
    have hnorm : ‖x‖ ≤ √(n : ℝ) := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt <| (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq
        (by simp)
      rw [Real.norm_eq_abs]; nlinarith [hx i, abs_nonneg (x i)]
    refine ⟨(√(n : ℝ))⁻¹ • x, hball ?_,
      by dsimp; rw [smul_smul, mul_inv_cancel₀ hsqrt_pos.ne', one_smul]⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsqrt_pos.le)]
    exact (inv_mul_le_one₀ hsqrt_pos).2 hnorm
  · rw [himg]
    set R : ℝ := (n : ℝ) ^ (3 / 2 : ℝ) with hR_def
    have hR_eq : R = (n : ℝ) * √(n : ℝ) := by
      rw [hR_def, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hR_pos : 0 < R := by rw [hR_eq]; positivity
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨R⁻¹ • (√(n : ℝ) • z), fun i ↦ ?_,
      by dsimp; rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]⟩
    have hcoord : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hR_pos),
      abs_of_pos hsqrt_pos]
    rw [inv_mul_le_iff₀ hR_pos, mul_one, hR_eq]
    calc √(n : ℝ) * |z i| ≤ √(n : ℝ) * ‖z‖ := mul_le_mul_of_nonneg_left hcoord hsqrt_pos.le
      _ ≤ √(n : ℝ) * n := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (houter hz))
          hsqrt_pos.le
      _ = n * √(n : ℝ) := mul_comm _ _
  · rw [himg]
    rintro _ ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨-(1 / (n : ℝ)) • z, hsymm ⟨z, hz, rfl⟩, by dsimp; rw [smul_comm]⟩

end CubeSandwich

end Convex
