module

public import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.Adjoint
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Horizontal Weak Conformality, Dilation Calculus, and Conformal Submersions

Linear-algebraic and Riemannian-manifold theory of horizontally weakly conformal and horizontally
conformal maps built on `TauCeti`'s partial-isometry, Riemannian gradient, conformal rescaling, and
Riemannian submersion infrastructure.

## Main declarations

- `ContinuousLinearMap.IsHorizontallyWeaklyConformalWith`, `IsHorizontallyWeaklyConformal`,
  `IsHorizontallyConformalWith`, `IsHorizontallyConformal`, `horizontalDilation`: linear horizontal
  conformality predicates and canonical Hilbert--Schmidt dilation.
- `ContinuousLinearMap.isHorizontallyWeaklyConformalWith_iff_comp_adjoint`,
  `isHorizontallyWeaklyConformalWith_iff_inner_adjoint`, `IsHorizontallyWeaklyConformalWith.unique`,
  `sum_bilinear_map_apply`, `sum_norm_map_sq`, `isHorizontallyConformalWith_one_iff`,
  `isHorizontallyConformal_of_ker_eq_bot_iff`, `IsHorizontallyWeaklyConformalWith.comp`.
- `TauCeti.IsHorizontallyWeaklyConformalAtWith`, `IsHorizontallyWeaklyConformalWith`,
  `IsHorizontallyWeaklyConformal`, `IsHorizontallyConformalWith`,
  `mgradient_comp_eq_mfderiv_adjoint`, `IsHorizontallyWeaklyConformalWith.inner_mgradient_comp`,
  `contMDiff_dilation_sq`, `IsHorizontallyConformalWith.contMDiff_dilation`, `isSubmersion`,
  `isHorizontallyConformalWith_one_iff_isRiemannianSubmersion`,
  `isHorizontallyConformalWith_iff_isRiemannianSubmersion_rescale`,
  `IsHorizontallyConformalWith.isRiemannianSubmersion_rescale`, and `[Nontrivial]` witnesses.
-/

public section

open Bundle Function Manifold Set
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace ContinuousLinearMap

/-! ### 1. Linear horizontal weak conformality and horizontal conformality -/
section Definitions
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : E →L[ℝ] F} {lam : ℝ}
/-- `L : E →L[ℝ] F` is **horizontally weakly conformal with dilation** `lam : ℝ` if `0 ≤ lam`,
`lam = 0 → L = 0`, and `0 < lam` implies surjectivity and horizontal inner-product scaling by
`lam ^ 2` on `L.kerᗮ`. -/
def IsHorizontallyWeaklyConformalWith (L : E →L[ℝ] F) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ (lam = 0 → L = 0) ∧ (0 < lam →
    Surjective L ∧ ∀ u ∈ L.kerᗮ, ∀ v ∈ L.kerᗮ, ⟪L u, L v⟫_ℝ = lam ^ 2 * ⟪u, v⟫_ℝ)

/-- Definitional unfolding of `ContinuousLinearMap.IsHorizontallyWeaklyConformalWith`. -/
theorem isHorizontallyWeaklyConformalWith_def (L : E →L[ℝ] F) (lam : ℝ) :
    L.IsHorizontallyWeaklyConformalWith lam = (0 ≤ lam ∧ (lam = 0 → L = 0) ∧ (0 < lam →
      Surjective L ∧ ∀ u ∈ L.kerᗮ, ∀ v ∈ L.kerᗮ, ⟪L u, L v⟫_ℝ = lam ^ 2 * ⟪u, v⟫_ℝ)) := by
  rw [IsHorizontallyWeaklyConformalWith]

/-- Equivalence characterization of `ContinuousLinearMap.IsHorizontallyWeaklyConformalWith`. -/
@[grind =] theorem isHorizontallyWeaklyConformalWith_iff :
    L.IsHorizontallyWeaklyConformalWith lam ↔ 0 ≤ lam ∧ (lam = 0 → L = 0) ∧ (0 < lam →
      Surjective L ∧ ∀ u ∈ L.kerᗮ, ∀ v ∈ L.kerᗮ, ⟪L u, L v⟫_ℝ = lam ^ 2 * ⟪u, v⟫_ℝ) := by
  rw [IsHorizontallyWeaklyConformalWith]

/-- Nonnegativity of the dilation `lam`. -/
theorem IsHorizontallyWeaklyConformalWith.nonneg (h : L.IsHorizontallyWeaklyConformalWith lam) :
    0 ≤ lam := h.1

/-- Vanishing of `L` when `lam = 0`. -/
theorem IsHorizontallyWeaklyConformalWith.eq_zero_of_eq_zero
    (h : L.IsHorizontallyWeaklyConformalWith lam) (h0 : lam = 0) : L = 0 := h.2.1 h0

/-- Surjectivity of `L` when `0 < lam`. -/
theorem IsHorizontallyWeaklyConformalWith.surjective_of_pos
    (h : L.IsHorizontallyWeaklyConformalWith lam) (hpos : 0 < lam) : Surjective L := (h.2.2 hpos).1

/-- Horizontal inner-product scaling by `lam ^ 2` on `L.kerᗮ` for every dilation `lam`. -/
theorem IsHorizontallyWeaklyConformalWith.inner_map_map
    (h : L.IsHorizontallyWeaklyConformalWith lam) {u v : E} (hu : u ∈ L.kerᗮ) (hv : v ∈ L.kerᗮ) :
    ⟪L u, L v⟫_ℝ = lam ^ 2 * ⟪u, v⟫_ℝ := by
  rcases h.nonneg.eq_or_lt with rfl | hpos
  · simp [h.eq_zero_of_eq_zero rfl]
  · exact (h.2.2 hpos).2 u hu v hv

/-- Horizontal norm scaling by `lam` on `L.kerᗮ`. -/
theorem IsHorizontallyWeaklyConformalWith.norm_map (h : L.IsHorizontallyWeaklyConformalWith lam)
    {u : E} (hu : u ∈ L.kerᗮ) : ‖L u‖ = lam * ‖u‖ := by
  have hsq : ‖L u‖ ^ 2 = (lam * ‖u‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, h.inner_map_map hu hu, real_inner_self_eq_norm_sq, mul_pow]
  nlinarith [norm_nonneg (L u), mul_nonneg h.nonneg (norm_nonneg u)]

/-- `L` is **horizontally weakly conformal** if it admits some real dilation `lam`. -/
def IsHorizontallyWeaklyConformal (L : E →L[ℝ] F) : Prop :=
  ∃ lam : ℝ, L.IsHorizontallyWeaklyConformalWith lam

/-- Definitional unfolding of `ContinuousLinearMap.IsHorizontallyWeaklyConformal`. -/
theorem isHorizontallyWeaklyConformal_def (L : E →L[ℝ] F) : L.IsHorizontallyWeaklyConformal =
    ∃ lam : ℝ, L.IsHorizontallyWeaklyConformalWith lam := by rw [IsHorizontallyWeaklyConformal]

/-- Existential characterization of `ContinuousLinearMap.IsHorizontallyWeaklyConformal`. -/
@[grind =] theorem isHorizontallyWeaklyConformal_iff : L.IsHorizontallyWeaklyConformal ↔
    ∃ lam : ℝ, L.IsHorizontallyWeaklyConformalWith lam := by rw [IsHorizontallyWeaklyConformal]

/-- `L` is **horizontally conformal with dilation** `lam` (`0 < lam`). -/
def IsHorizontallyConformalWith (L : E →L[ℝ] F) (lam : ℝ) : Prop :=
  L.IsHorizontallyWeaklyConformalWith lam ∧ 0 < lam

/-- Definitional unfolding of `ContinuousLinearMap.IsHorizontallyConformalWith`. -/
theorem isHorizontallyConformalWith_def (L : E →L[ℝ] F) (lam : ℝ) : L.IsHorizontallyConformalWith
    lam = (L.IsHorizontallyWeaklyConformalWith lam ∧ 0 < lam) := by rw [IsHorizontallyConformalWith]

/-- Conjunction characterization of `ContinuousLinearMap.IsHorizontallyConformalWith`. -/
@[grind =] theorem isHorizontallyConformalWith_iff : L.IsHorizontallyConformalWith lam ↔
    L.IsHorizontallyWeaklyConformalWith lam ∧ 0 < lam := by rw [IsHorizontallyConformalWith]

/-- Characterization of `IsHorizontallyConformalWith` via `0 < lam`, surjectivity, and `L.kerᗮ`. -/
theorem isHorizontallyConformalWith_iff_surjective_and_inner :
    L.IsHorizontallyConformalWith lam ↔ 0 < lam ∧ Surjective L ∧
      ∀ u ∈ L.kerᗮ, ∀ v ∈ L.kerᗮ, ⟪L u, L v⟫_ℝ = lam ^ 2 * ⟪u, v⟫_ℝ :=
  ⟨fun ⟨h, hp⟩ ↦ ⟨hp, h.surjective_of_pos hp, fun _ hu _ hv ↦ h.inner_map_map hu hv⟩,
    fun ⟨hp, hs, hi⟩ ↦ ⟨⟨hp.le, fun h0 ↦ absurd h0 hp.ne', fun _ ↦ ⟨hs, hi⟩⟩, hp⟩⟩

/-- Strict positivity of the dilation of a horizontally conformal linear map. -/
theorem IsHorizontallyConformalWith.pos (h : L.IsHorizontallyConformalWith lam) : 0 < lam := h.2

/-- Surjectivity of a horizontally conformal linear map. -/
theorem IsHorizontallyConformalWith.surjective (h : L.IsHorizontallyConformalWith lam) :
    Surjective L := h.1.surjective_of_pos h.2

/-- `L` is **horizontally conformal** if it is horizontally conformal with some positive `lam`. -/
def IsHorizontallyConformal (L : E →L[ℝ] F) : Prop := ∃ lam : ℝ, L.IsHorizontallyConformalWith lam

/-- Definitional unfolding of `ContinuousLinearMap.IsHorizontallyConformal`. -/
theorem isHorizontallyConformal_def (L : E →L[ℝ] F) : L.IsHorizontallyConformal =
    ∃ lam : ℝ, L.IsHorizontallyConformalWith lam := by rw [IsHorizontallyConformal]

/-- Existential characterization of `ContinuousLinearMap.IsHorizontallyConformal`. -/
@[grind =] theorem isHorizontallyConformal_iff : L.IsHorizontallyConformal ↔
    ∃ lam : ℝ, L.IsHorizontallyConformalWith lam := by rw [IsHorizontallyConformal]

/-- When `L.ker = ⊥` and `0 < lam`, `IsHorizontallyConformalWith` is global scaling by `lam ^ 2`. -/
theorem isHorizontallyConformalWith_of_ker_eq_bot_iff (hker : L.ker = ⊥) (hlam : 0 < lam) :
    L.IsHorizontallyConformalWith lam ↔
      Surjective L ∧ ∀ u v : E, ⟪L u, L v⟫_ℝ = lam ^ 2 * ⟪u, v⟫_ℝ := by
  rw [isHorizontallyConformalWith_iff_surjective_and_inner]
  have horth : L.kerᗮ = ⊤ := by rw [hker, Submodule.bot_orthogonal_eq_top]
  exact ⟨fun ⟨_, hs, hi⟩ ↦ ⟨hs, fun u v ↦ hi u (by simp [horth]) v (by simp [horth])⟩,
    fun ⟨hs, hi⟩ ↦ ⟨hlam, hs, fun u _ v _ ↦ hi u v⟩⟩

/-- When `L.ker = ⊥`, horizontal conformality coincides with `Surjective L ∧ IsConformalMap L`. -/
theorem isHorizontallyConformal_of_ker_eq_bot_iff (hker : L.ker = ⊥) :
    L.IsHorizontallyConformal ↔ Surjective L ∧ IsConformalMap L := by
  have horth : L.kerᗮ = ⊤ := by rw [hker, Submodule.bot_orthogonal_eq_top]
  refine ⟨fun ⟨lam, h⟩ ↦ ⟨h.surjective, (isConformalMap_iff L).mpr ⟨lam ^ 2, sq_pos_of_pos h.pos,
      fun u v ↦ h.1.inner_map_map (by simp [horth]) (by simp [horth])⟩⟩, fun ⟨hsurj, hconf⟩ ↦ ?_⟩
  obtain ⟨c, hc, hinner⟩ := (isConformalMap_iff L).mp hconf
  exact ⟨Real.sqrt c, isHorizontallyConformalWith_iff_surjective_and_inner.mpr
    ⟨Real.sqrt_pos.mpr hc, hsurj, fun u _ v _ ↦ by rw [Real.sq_sqrt hc.le, hinner u v]⟩⟩
end Definitions

/-! ### 2. Adjoint characterizations, uniqueness, partial-isometry bridge, and composition -/
section AdjointAndBridges
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {L : E →L[ℝ] F} {lam lam₁ lam₂ : ℝ}
/-- Equivalence of `L ∘L L† = lam ^ 2 • id` and `⟪L† w₁, L† w₂⟫_ℝ = lam ^ 2 * ⟪w₁, w₂⟫_ℝ`. -/
theorem comp_adjoint_eq_smul_id_iff_inner_adjoint :
    L ∘L adjoint L = (lam ^ 2) • ContinuousLinearMap.id ℝ F ↔
      ∀ w₁ w₂ : F, ⟪adjoint L w₁, adjoint L w₂⟫_ℝ = lam ^ 2 * ⟪w₁, w₂⟫_ℝ := by
  refine ⟨fun h w₁ w₂ ↦ ?_, fun h ↦ ext fun w₂ ↦ ext_inner_left ℝ fun w₁ ↦ ?_⟩
  · rw [adjoint_inner_left, ← comp_apply, h]; simp [real_inner_smul_right]
  · rw [comp_apply, ← adjoint_inner_left, h w₁ w₂]; simp [real_inner_smul_right]

/-- Rescaling a horizontally weakly conformal map (`0 < lam`) by `lam⁻¹` is a partial isometry. -/
theorem IsHorizontallyWeaklyConformalWith.isPartialIsometry_inv_smul
    (h : L.IsHorizontallyWeaklyConformalWith lam) (hpos : 0 < lam) :
    (lam⁻¹ • L).IsPartialIsometry := by
  rw [isPartialIsometry_iff_norm_map]
  have hker : (lam⁻¹ • L).ker = L.ker :=
    LinearMap.ker_smul (L : E →ₗ[ℝ] F) lam⁻¹ (inv_ne_zero hpos.ne')
  intro u hu; rw [hker] at hu
  rw [smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), h.norm_map hu,
    inv_mul_cancel_left₀ hpos.ne']

/-- Unconditional forward adjoint operator identity `L ∘L L† = (lam ^ 2) • id`. -/
theorem IsHorizontallyWeaklyConformalWith.comp_adjoint_eq
    (h : L.IsHorizontallyWeaklyConformalWith lam) :
    L ∘L adjoint L = (lam ^ 2) • ContinuousLinearMap.id ℝ F := by
  rcases h.nonneg.eq_or_lt with rfl | hpos
  · simp [h.eq_zero_of_eq_zero rfl]
  · have hpi := h.isPartialIsometry_inv_smul hpos
    refine ext fun y ↦ ?_
    obtain ⟨x, hx⟩ := h.surjective_of_pos hpos y
    have happ := hpi.apply_adjoint_apply (lam • x)
    rw [show (lam⁻¹ • L) (lam • x) = y by rw [smul_apply, map_smul, hx, inv_smul_smul₀ hpos.ne'],
      map_smul] at happ
    simp only [smul_apply, map_smul, smul_smul] at happ
    have hm := congrArg ((lam ^ 2) • ·) happ
    rw [smul_smul, show lam ^ 2 * (lam⁻¹ * lam⁻¹) = 1 by field_simp [hpos.ne']] at hm
    simpa only [comp_apply, smul_apply, id_apply, one_smul] using hm

/-- Forward adjoint inner-product identity `⟪L† w₁, L† w₂⟫_ℝ = lam ^ 2 * ⟪w₁, w₂⟫_ℝ`. -/
theorem IsHorizontallyWeaklyConformalWith.inner_adjoint_adjoint
    (h : L.IsHorizontallyWeaklyConformalWith lam) (w₁ w₂ : F) :
    ⟪adjoint L w₁, adjoint L w₂⟫_ℝ = lam ^ 2 * ⟪w₁, w₂⟫_ℝ :=
  comp_adjoint_eq_smul_id_iff_inner_adjoint.mp h.comp_adjoint_eq w₁ w₂

/-- Unconditional forward adjoint norm scaling `‖L† w‖ = lam * ‖w‖`. -/
theorem IsHorizontallyWeaklyConformalWith.norm_adjoint
    (h : L.IsHorizontallyWeaklyConformalWith lam) (w : F) : ‖adjoint L w‖ = lam * ‖w‖ := by
  have hsq : ‖adjoint L w‖ ^ 2 = (lam * ‖w‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, h.inner_adjoint_adjoint w w, real_inner_self_eq_norm_sq,
      mul_pow]
  nlinarith [norm_nonneg (adjoint L w), mul_nonneg h.nonneg (norm_nonneg w)]

/-- **Adjoint operator characterization:** for `0 ≤ lam`, `L ∘L L† = (lam ^ 2) • id`. -/
theorem isHorizontallyWeaklyConformalWith_iff_comp_adjoint (hlam : 0 ≤ lam) :
    L.IsHorizontallyWeaklyConformalWith lam ↔
      L ∘L adjoint L = (lam ^ 2) • ContinuousLinearMap.id ℝ F := by
  refine ⟨IsHorizontallyWeaklyConformalWith.comp_adjoint_eq, fun hadj ↦ ?_⟩
  rw [isHorizontallyWeaklyConformalWith_iff]
  refine ⟨hlam, fun h0 ↦ ?_, fun hpos ↦ ?_⟩
  · subst h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul] at hadj
    refine ext fun x ↦ ext_inner_right ℝ fun w ↦ ?_
    have hw : adjoint L w = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ), adjoint_inner_left, ← comp_apply, hadj, zero_apply,
        inner_zero_right]
    rw [← adjoint_inner_right, hw, inner_zero_right, zero_apply, inner_zero_left]
  · refine ⟨fun w ↦ ⟨(lam ^ 2)⁻¹ • adjoint L w, ?_⟩, fun u hu v _ ↦ ?_⟩
    · rw [map_smul, ← comp_apply, hadj, smul_apply, id_apply, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne'), one_smul]
    · set S : E →L[ℝ] F := lam⁻¹ • L
      have hSS : S ∘L adjoint S = ContinuousLinearMap.id ℝ F := ext fun w ↦ by
        have hw := DFunLike.congr_fun hadj w
        simp only [S, comp_apply, id_apply, smul_apply, map_smul] at hw ⊢
        rw [hw, smul_smul, smul_smul, show lam⁻¹ * lam⁻¹ * lam ^ 2 = 1 by field_simp [hpos.ne'],
          one_smul]
      have hSpi : S.IsPartialIsometry := isPartialIsometry_adjoint_iff.mp <|
        isPartialIsometry_iff.mpr <| ext fun w ↦ by
          simpa only [comp_apply, id_apply, adjoint_adjoint] using
            congrArg (adjoint S) (DFunLike.congr_fun hSS w)
      have hker : S.ker = L.ker :=
        LinearMap.ker_smul (L : E →ₗ[ℝ] F) lam⁻¹ (inv_ne_zero hpos.ne')
      have hadj_u := hSpi.adjoint_apply_apply (hker.symm ▸ hu)
      simp only [S, smul_apply, map_smul, smul_smul] at hadj_u
      have hm := congrArg ((lam ^ 2) • ·) hadj_u
      rw [smul_smul, show lam ^ 2 * (lam⁻¹ * lam⁻¹) = 1 by field_simp [hpos.ne'], one_smul] at hm
      rw [← adjoint_inner_left, hm, real_inner_smul_left]

/-- **Adjoint inner-product characterization** on `F` for `0 ≤ lam`. -/
theorem isHorizontallyWeaklyConformalWith_iff_inner_adjoint (hlam : 0 ≤ lam) :
    L.IsHorizontallyWeaklyConformalWith lam ↔
      ∀ w₁ w₂ : F, ⟪adjoint L w₁, adjoint L w₂⟫_ℝ = lam ^ 2 * ⟪w₁, w₂⟫_ℝ :=
  (isHorizontallyWeaklyConformalWith_iff_comp_adjoint hlam).trans
    comp_adjoint_eq_smul_id_iff_inner_adjoint

/-- Adjoint inner-product characterization of `IsHorizontallyConformalWith` for `0 < lam`. -/
theorem isHorizontallyConformalWith_iff_inner_adjoint (hlam : 0 < lam) :
    L.IsHorizontallyConformalWith lam ↔
      ∀ w₁ w₂ : F, ⟪adjoint L w₁, adjoint L w₂⟫_ℝ = lam ^ 2 * ⟪w₁, w₂⟫_ℝ := by
  rw [isHorizontallyConformalWith_iff, isHorizontallyWeaklyConformalWith_iff_inner_adjoint hlam.le,
    and_iff_left hlam]

/-- **Uniqueness of horizontal dilation.** When `F` is nontrivial, `L` determines `lam` uniquely. -/
theorem IsHorizontallyWeaklyConformalWith.unique [Nontrivial F]
    (h₁ : L.IsHorizontallyWeaklyConformalWith lam₁)
    (h₂ : L.IsHorizontallyWeaklyConformalWith lam₂) : lam₁ = lam₂ := by
  obtain ⟨w, hw⟩ := exists_ne (0 : F)
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hw) (by rw [← h₁.norm_adjoint w, h₂.norm_adjoint w])

/-- **Partial-isometry bridge:** dilation `1` coincides with surjective partial isometries. -/
theorem isHorizontallyWeaklyConformalWith_one_iff :
    L.IsHorizontallyWeaklyConformalWith 1 ↔ Surjective L ∧ L.IsPartialIsometry := by
  refine ⟨fun h ↦ ⟨h.surjective_of_pos one_pos,
      by simpa using h.isPartialIsometry_inv_smul one_pos⟩,
    fun ⟨hsurj, hpi⟩ ↦ isHorizontallyWeaklyConformalWith_iff.mpr
      ⟨zero_le_one, by norm_num, fun _ ↦ ⟨hsurj, fun u hu v _ ↦ ?_⟩⟩⟩
  rw [one_pow, one_mul, ← adjoint_inner_left, hpi.adjoint_apply_apply hu]

/-- Horizontal conformality with dilation `1` coincides with being a surjective partial isometry. -/
theorem isHorizontallyConformalWith_one_iff :
    L.IsHorizontallyConformalWith 1 ↔ Surjective L ∧ L.IsPartialIsometry := by
  rw [isHorizontallyConformalWith_iff, isHorizontallyWeaklyConformalWith_one_iff,
    and_iff_left one_pos]

/-- **Multiplicativity of dilation under linear composition.** -/
theorem IsHorizontallyWeaklyConformalWith.comp {L₁ : E →L[ℝ] F} {L₂ : F →L[ℝ] G}
    (h₂ : L₂.IsHorizontallyWeaklyConformalWith lam₂)
    (h₁ : L₁.IsHorizontallyWeaklyConformalWith lam₁) :
    (L₂.comp L₁).IsHorizontallyWeaklyConformalWith (lam₂ * lam₁) := by
  rw [isHorizontallyWeaklyConformalWith_iff_inner_adjoint (mul_nonneg h₂.nonneg h₁.nonneg)]
  intro w₁ w₂
  rw [adjoint_comp, comp_apply, comp_apply, h₁.inner_adjoint_adjoint, h₂.inner_adjoint_adjoint]
  ring

/-- Multiplicativity of positive dilations under linear composition. -/
theorem IsHorizontallyConformalWith.comp {L₁ : E →L[ℝ] F} {L₂ : F →L[ℝ] G}
    (h₂ : L₂.IsHorizontallyConformalWith lam₂) (h₁ : L₁.IsHorizontallyConformalWith lam₁) :
    (L₂.comp L₁).IsHorizontallyConformalWith (lam₂ * lam₁) := ⟨h₂.1.comp h₁.1, mul_pos h₂.2 h₁.2⟩

private theorem isHorizontallyWeaklyConformalWith_conj_equiv
    {E' F' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F']
    (eE : E' ≃L[ℝ] E) (eF : F ≃L[ℝ] F') {s : ℝ} (hs : 0 < s)
    (heE : ∀ u v : E', ⟪u, v⟫_ℝ = s ^ 2 * ⟪eE u, eE v⟫_ℝ)
    (heF : ∀ w₁ w₂ : F, ⟪eF w₁, eF w₂⟫_ℝ = ⟪w₁, w₂⟫_ℝ) :
    ((eF : F →L[ℝ] F').comp (L.comp (eE : E' →L[ℝ] E))).IsHorizontallyWeaklyConformalWith
        (lam / s) ↔ L.IsHorizontallyWeaklyConformalWith lam := by
  by_cases hlam : 0 ≤ lam
  · set M := (eF : F →L[ℝ] F').comp (L.comp (eE : E' →L[ℝ] E))
    have hadj : ∀ w : F', adjoint M w = (s ^ 2)⁻¹ • eE.symm (adjoint L (eF.symm w)) := fun w ↦
      ext_inner_right ℝ fun u ↦ by
        rw [adjoint_inner_left, real_inner_smul_left, heE, ContinuousLinearEquiv.apply_symm_apply,
          ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hs.ne'), one_mul, adjoint_inner_left]
        dsimp only [M, comp_apply, ContinuousLinearEquiv.coe_coe]
        nth_rw 1 [← ContinuousLinearEquiv.apply_symm_apply eF w]
        exact heF (eF.symm w) (L (eE u))
    have hpair : ∀ w₁ w₂ : F', ⟪adjoint M w₁, adjoint M w₂⟫_ℝ =
        (s ^ 2)⁻¹ * ⟪adjoint L (eF.symm w₁), adjoint L (eF.symm w₂)⟫_ℝ := fun w₁ w₂ ↦ by
      rw [hadj, hadj, real_inner_smul_left, real_inner_smul_right, heE,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      field_simp [hs.ne']
    rw [isHorizontallyWeaklyConformalWith_iff_inner_adjoint (div_nonneg hlam hs.le),
      isHorizontallyWeaklyConformalWith_iff_inner_adjoint hlam]
    refine ⟨fun h w₁ w₂ ↦ ?_, fun h w₁ w₂ ↦ ?_⟩
    · have hw := h (eF w₁) (eF w₂)
      rw [hpair, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.symm_apply_apply, heF] at hw
      have hm := congrArg (s ^ 2 * ·) hw
      rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hs.ne')] at hm
      exact hm.trans (by field_simp [hs.ne'])
    · rw [hpair, h, ← heF (eF.symm w₁) (eF.symm w₂),
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      field_simp [hs.ne']
  · refine ⟨fun h ↦ (hlam ?_).elim, fun h ↦ (hlam h.nonneg).elim⟩
    have := mul_nonneg h.nonneg hs.le; rwa [div_mul_cancel₀ _ hs.ne'] at this
end AdjointAndBridges

/-! ### 3. Hilbert–Schmidt identity, bilinear trace scaling, and canonical dilation -/
section HilbertSchmidt
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : E →L[ℝ] F} {lam : ℝ}
/-- Canonical **horizontal dilation** `√((finrank ℝ F)⁻¹ * ∑ i, ‖L (bE i)‖ ^ 2)` of `L`. -/
noncomputable def horizontalDilation (L : E →L[ℝ] F) : ℝ :=
  Real.sqrt ((Module.finrank ℝ F : ℝ)⁻¹ * ∑ i, ‖L (stdOrthonormalBasis ℝ E i)‖ ^ 2)

/-- Definitional unfolding of `ContinuousLinearMap.horizontalDilation`. -/
theorem horizontalDilation_def (L : E →L[ℝ] F) : L.horizontalDilation =
    Real.sqrt ((Module.finrank ℝ F : ℝ)⁻¹ * ∑ i, ‖L (stdOrthonormalBasis ℝ E i)‖ ^ 2) := by
  rw [horizontalDilation]

/-- Nonnegativity of `ContinuousLinearMap.horizontalDilation`. -/
@[simp] theorem horizontalDilation_nonneg (L : E →L[ℝ] F) : 0 ≤ L.horizontalDilation :=
  Real.sqrt_nonneg _

/-- The zero operator has zero horizontal dilation. -/
@[simp, grind =] theorem horizontalDilation_zero : (0 : E →L[ℝ] F).horizontalDilation = 0 := by
  simp [horizontalDilation_def]
variable [FiniteDimensional ℝ F]
/-- Criterion for horizontal weak conformality on an orthonormal basis `bF` of `F`. -/
theorem isHorizontallyWeaklyConformalWith_iff_orthonormalBasis_adjoint
    {κ : Type*} [Fintype κ] (bF : OrthonormalBasis κ ℝ F) (hlam : 0 ≤ lam) :
    L.IsHorizontallyWeaklyConformalWith lam ↔
      (∀ j : κ, ‖adjoint L (bF j)‖ = lam) ∧
        Pairwise fun j k ↦ ⟪adjoint L (bF j), adjoint L (bF k)⟫_ℝ = 0 := by
  classical
  rw [isHorizontallyWeaklyConformalWith_iff_inner_adjoint hlam]
  have horth := orthonormal_iff_ite.mp bF.orthonormal
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩, fun ⟨hnorm, hpair⟩ w₁ w₂ ↦ ?_⟩
  · have hj := h (bF j) (bF j)
    rw [real_inner_self_eq_norm_sq, horth j j] at hj
    simp only [↓reduceIte, mul_one] at hj
    nlinarith [norm_nonneg (adjoint L (bF j))]
  · dsimp only
    rw [h (bF j) (bF k), horth j k, ite_eq_right_iff.mpr fun h' ↦ (hjk h').elim, mul_zero]
  · have hite : ∀ j k : κ, ⟪adjoint L (bF j), adjoint L (bF k)⟫_ℝ =
        if j = k then lam ^ 2 else 0 := fun j k ↦ by
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte, real_inner_self_eq_norm_sq, hnorm j]
      · rw [ite_eq_right_iff.mpr fun h' ↦ (hjk h').elim, hpair hjk]
    rw [← bF.sum_repr' w₁, ← bF.sum_repr' w₂]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, hite, horth]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring

/-- **Bilinear trace scaling.** Summing `B (L (bE i)) (L (bE i))` over an orthonormal basis `bE`
of `E` scales the trace `∑ j, B (bF j) (bF j)` over an orthonormal basis `bF` of `F` by `lam ^
2`. -/
theorem IsHorizontallyWeaklyConformalWith.sum_bilinear_map_apply
    {ι κ V : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid V] [Module ℝ V]
    (h : L.IsHorizontallyWeaklyConformalWith lam)
    (bE : OrthonormalBasis ι ℝ E) (bF : OrthonormalBasis κ ℝ F) (B : F →ₗ[ℝ] F →ₗ[ℝ] V) :
    ∑ i : ι, B (L (bE i)) (L (bE i)) = (lam ^ 2) • ∑ j : κ, B (bF j) (bF j) := by
  classical
  have hexp : ∀ i : ι, L (bE i) = ∑ j : κ, ⟪adjoint L (bF j), bE i⟫_ℝ • bF j := fun i ↦ by
    conv_lhs => rw [← bF.sum_repr' (L (bE i))]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [adjoint_inner_left]
  simp_rw [hexp, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_smul]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hcol : ∑ k : κ, ∑ i : ι,
      (⟪adjoint L (bF j), bE i⟫_ℝ * ⟪adjoint L (bF k), bE i⟫_ℝ) • B (bF k) (bF j) =
      ∑ k : κ, (lam ^ 2 * ⟪bF j, bF k⟫_ℝ) • B (bF k) (bF j) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.sum_smul, ← h.inner_adjoint_adjoint, ← bE.sum_inner_mul_inner]
      exact congrArg (· • B (bF k) (bF j))
        (Finset.sum_congr rfl fun i _ ↦ congrArg _ (real_inner_comm _ _))
  rw [hcol, Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  · rw [real_inner_self_eq_norm_sq, bF.orthonormal.1 j, one_pow, mul_one]
  · rw [bF.orthonormal.2 hkj.symm, mul_zero, zero_smul]

/-- **Hilbert–Schmidt norm identity:** `∑ i, ‖L (bE i)‖ ^ 2 = (finrank ℝ F : ℝ) * lam ^ 2`. -/
theorem IsHorizontallyWeaklyConformalWith.sum_norm_map_sq {ι : Type*} [Fintype ι]
    (h : L.IsHorizontallyWeaklyConformalWith lam) (bE : OrthonormalBasis ι ℝ E) :
    ∑ i : ι, ‖L (bE i)‖ ^ 2 = (Module.finrank ℝ F : ℝ) * lam ^ 2 := by
  let bF := stdOrthonormalBasis ℝ F
  have hp1 : ∀ i : ι, ‖L (bE i)‖ ^ 2 = ∑ j : Fin (Module.finrank ℝ F),
      ⟪adjoint L (bF j), bE i⟫_ℝ * ⟪bE i, adjoint L (bF j)⟫_ℝ := fun i ↦ by
    rw [← real_inner_self_eq_norm_sq, ← bF.sum_inner_mul_inner (L (bE i)) (L (bE i))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    · rw [real_inner_comm, adjoint_inner_left]
    · rw [← adjoint_inner_left, real_inner_comm]
  simp_rw [hp1]; rw [Finset.sum_comm]
  have hcol : ∀ j : Fin (Module.finrank ℝ F),
      ∑ i : ι, ⟪adjoint L (bF j), bE i⟫_ℝ * ⟪bE i, adjoint L (bF j)⟫_ℝ = lam ^ 2 := fun j ↦ by
    rw [bE.sum_inner_mul_inner, real_inner_self_eq_norm_sq, h.norm_adjoint, bF.orthonormal.1 j,
      mul_one]
  simp [hcol]

/-- When `F` is nontrivial, the dilation of `L` equals `L.horizontalDilation`. -/
theorem IsHorizontallyWeaklyConformalWith.eq_horizontalDilation [Nontrivial F]
    (h : L.IsHorizontallyWeaklyConformalWith lam) : lam = L.horizontalDilation := by
  have hfin : (Module.finrank ℝ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  rw [horizontalDilation_def, h.sum_norm_map_sq (stdOrthonormalBasis ℝ E),
    inv_mul_cancel_left₀ hfin, Real.sqrt_sq h.nonneg]

/-- `L` is horizontally weakly conformal iff it has dilation `L.horizontalDilation`. -/
theorem isHorizontallyWeaklyConformal_iff_horizontalDilation :
    L.IsHorizontallyWeaklyConformal ↔ L.IsHorizontallyWeaklyConformalWith L.horizontalDilation := by
  refine ⟨fun ⟨lam, h⟩ ↦ ?_, fun h ↦ ⟨L.horizontalDilation, h⟩⟩
  rcases subsingleton_or_nontrivial F with _ | _
  · obtain rfl : L = 0 := Subsingleton.elim L 0; simp [isHorizontallyWeaklyConformalWith_iff]
  · exact h.eq_horizontalDilation ▸ h

/-- When `F` is nontrivial, `IsHorizontallyConformal` uses dilation `L.horizontalDilation`. -/
theorem isHorizontallyConformal_iff_horizontalDilation [Nontrivial F] :
    L.IsHorizontallyConformal ↔ L.IsHorizontallyConformalWith L.horizontalDilation :=
  ⟨fun ⟨_, h, hp⟩ ↦ h.eq_horizontalDilation ▸ ⟨h, hp⟩, fun h ↦ ⟨L.horizontalDilation, h⟩⟩
end HilbertSchmidt
end ContinuousLinearMap

namespace TauCeti

/-! ### 4. Manifold horizontal weak conformality and horizontal conformality -/
section ManifoldDefinitions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] {φ : M → N} {lam : M → ℝ} {c : ℝ} {x : M}
variable (I J) in
/-- `φ : M → N` is **horizontally weakly conformal at** `x : M` **with dilation** `c : ℝ` if `φ`
is differentiable at `x` and `mfderiv I J φ x` is horizontally weakly conformal with dilation
`c`. -/
def IsHorizontallyWeaklyConformalAtWith (φ : M → N) (c : ℝ) (x : M) : Prop :=
  MDifferentiableAt I J φ x ∧ (mfderiv I J φ x).IsHorizontallyWeaklyConformalWith c

/-- Definitional unfolding of `TauCeti.IsHorizontallyWeaklyConformalAtWith`. -/
theorem isHorizontallyWeaklyConformalAtWith_def (φ : M → N) (c : ℝ) (x : M) :
    IsHorizontallyWeaklyConformalAtWith I J φ c x =
      (MDifferentiableAt I J φ x ∧ (mfderiv I J φ x).IsHorizontallyWeaklyConformalWith c) := by
  rw [IsHorizontallyWeaklyConformalAtWith]

/-- Equivalence characterization of `TauCeti.IsHorizontallyWeaklyConformalAtWith`. -/
@[grind =] theorem isHorizontallyWeaklyConformalAtWith_iff :
    IsHorizontallyWeaklyConformalAtWith I J φ c x ↔
      MDifferentiableAt I J φ x ∧ (mfderiv I J φ x).IsHorizontallyWeaklyConformalWith c := by
  rw [IsHorizontallyWeaklyConformalAtWith]

/-- Differentiability at `x` from `IsHorizontallyWeaklyConformalAtWith`. -/
theorem IsHorizontallyWeaklyConformalAtWith.mdifferentiableAt
    (h : IsHorizontallyWeaklyConformalAtWith I J φ c x) : MDifferentiableAt I J φ x := h.1

/-- Linear horizontal weak conformality of `mfderiv` at `x`. -/
theorem IsHorizontallyWeaklyConformalAtWith.isHorizontallyWeaklyConformalWith_mfderiv
    (h : IsHorizontallyWeaklyConformalAtWith I J φ c x) :
    (mfderiv I J φ x).IsHorizontallyWeaklyConformalWith c := h.2

variable (I J) in
/-- `φ : M → N` is **horizontally weakly conformal with dilation** `lam : M → ℝ` everywhere. -/
def IsHorizontallyWeaklyConformalWith (φ : M → N) (lam : M → ℝ) : Prop :=
  ∀ x : M, IsHorizontallyWeaklyConformalAtWith I J φ (lam x) x

/-- Definitional unfolding of `TauCeti.IsHorizontallyWeaklyConformalWith`. -/
theorem isHorizontallyWeaklyConformalWith_def (φ : M → N) (lam : M → ℝ) :
    IsHorizontallyWeaklyConformalWith I J φ lam =
      ∀ x : M, IsHorizontallyWeaklyConformalAtWith I J φ (lam x) x := by
  rw [IsHorizontallyWeaklyConformalWith]

/-- Pointwise characterization of `TauCeti.IsHorizontallyWeaklyConformalWith`. -/
@[grind =] theorem isHorizontallyWeaklyConformalWith_iff :
    IsHorizontallyWeaklyConformalWith I J φ lam ↔
      ∀ x : M, IsHorizontallyWeaklyConformalAtWith I J φ (lam x) x := by
  rw [IsHorizontallyWeaklyConformalWith]

/-- Characterization via `MDifferentiable` and pointwise linear horizontal weak conformality. -/
theorem isHorizontallyWeaklyConformalWith_iff_mdifferentiable_and_mfderiv :
    IsHorizontallyWeaklyConformalWith I J φ lam ↔
      MDifferentiable I J φ ∧
        ∀ x : M, (mfderiv I J φ x).IsHorizontallyWeaklyConformalWith (lam x) := by
  rw [isHorizontallyWeaklyConformalWith_iff]
  exact ⟨fun h ↦ ⟨fun x ↦ (h x).1, fun x ↦ (h x).2⟩, fun ⟨hd, hm⟩ x ↦ ⟨hd x, hm x⟩⟩

/-- Pointwise differentiability of a horizontally weakly conformal map. -/
theorem IsHorizontallyWeaklyConformalWith.mdifferentiableAt
    (h : IsHorizontallyWeaklyConformalWith I J φ lam) (x : M) : MDifferentiableAt I J φ x := (h x).1

/-- Pointwise linear horizontal weak conformality of `mfderiv`. -/
theorem IsHorizontallyWeaklyConformalWith.isHorizontallyWeaklyConformalWith_mfderiv
    (h : IsHorizontallyWeaklyConformalWith I J φ lam) (x : M) :
    (mfderiv I J φ x).IsHorizontallyWeaklyConformalWith (lam x) := (h x).2

variable (I J) in
/-- `φ : M → N` is **horizontally weakly conformal** if it admits some dilation `lam : M → ℝ`. -/
def IsHorizontallyWeaklyConformal (φ : M → N) : Prop :=
  ∃ lam : M → ℝ, IsHorizontallyWeaklyConformalWith I J φ lam

/-- Definitional unfolding of `TauCeti.IsHorizontallyWeaklyConformal`. -/
theorem isHorizontallyWeaklyConformal_def (φ : M → N) : IsHorizontallyWeaklyConformal I J φ =
      ∃ lam : M → ℝ, IsHorizontallyWeaklyConformalWith I J φ lam := by
  rw [IsHorizontallyWeaklyConformal]

/-- Existential characterization of `TauCeti.IsHorizontallyWeaklyConformal`. -/
@[grind =] theorem isHorizontallyWeaklyConformal_iff : IsHorizontallyWeaklyConformal I J φ ↔
      ∃ lam : M → ℝ, IsHorizontallyWeaklyConformalWith I J φ lam := by
  rw [IsHorizontallyWeaklyConformal]

variable (I J) in
/-- `φ : M → N` is **horizontally conformal with dilation** `lam` (`C^∞` and `∀ x, 0 < lam x`). -/
def IsHorizontallyConformalWith (φ : M → N) (lam : M → ℝ) : Prop :=
  ContMDiff I J ∞ φ ∧ IsHorizontallyWeaklyConformalWith I J φ lam ∧ ∀ x : M, 0 < lam x

/-- Definitional unfolding of `TauCeti.IsHorizontallyConformalWith`. -/
theorem isHorizontallyConformalWith_def (φ : M → N) (lam : M → ℝ) :
    IsHorizontallyConformalWith I J φ lam =
      (ContMDiff I J ∞ φ ∧ IsHorizontallyWeaklyConformalWith I J φ lam ∧ ∀ x : M, 0 < lam x) := by
  rw [IsHorizontallyConformalWith]

/-- Conjunction characterization of `TauCeti.IsHorizontallyConformalWith`. -/
@[grind =] theorem isHorizontallyConformalWith_iff : IsHorizontallyConformalWith I J φ lam ↔
      ContMDiff I J ∞ φ ∧ IsHorizontallyWeaklyConformalWith I J φ lam ∧ ∀ x : M, 0 < lam x := by
  rw [IsHorizontallyConformalWith]

/-- Characterization via `ContMDiff` and pointwise `IsHorizontallyConformalWith` of `mfderiv`. -/
theorem isHorizontallyConformalWith_iff_contMDiff_and_mfderiv :
    IsHorizontallyConformalWith I J φ lam ↔
      ContMDiff I J ∞ φ ∧ ∀ x : M, (mfderiv I J φ x).IsHorizontallyConformalWith (lam x) := by
  rw [isHorizontallyConformalWith_iff, isHorizontallyWeaklyConformalWith_iff]
  exact ⟨fun ⟨hc, hw, hp⟩ ↦ ⟨hc, fun x ↦ ⟨(hw x).2, hp x⟩⟩,
    fun ⟨hc, hm⟩ ↦ ⟨hc, fun x ↦ ⟨(hc x).mdifferentiableAt (by simp), (hm x).1⟩, fun x ↦ (hm x).2⟩⟩

/-- Smoothness (`C^∞`) of a horizontally conformal map. -/
theorem IsHorizontallyConformalWith.contMDiff (h : IsHorizontallyConformalWith I J φ lam) :
    ContMDiff I J ∞ φ := h.1

/-- Underlying `IsHorizontallyWeaklyConformalWith` of a horizontally conformal map. -/
theorem IsHorizontallyConformalWith.isHorizontallyWeaklyConformalWith
    (h : IsHorizontallyConformalWith I J φ lam) : IsHorizontallyWeaklyConformalWith I J φ lam :=
  h.2.1

/-- Strict positivity of the dilation function `lam`. -/
theorem IsHorizontallyConformalWith.pos (h : IsHorizontallyConformalWith I J φ lam) (x : M) :
    0 < lam x := h.2.2 x

/-- Pointwise surjectivity of `mfderiv` for a horizontally conformal map. -/
theorem IsHorizontallyConformalWith.surjective_mfderiv
    (h : IsHorizontallyConformalWith I J φ lam) (x : M) : Surjective (mfderiv I J φ x) :=
  (h.2.1.isHorizontallyWeaklyConformalWith_mfderiv x).surjective_of_pos (h.2.2 x)

/-- Pointwise horizontal norm scaling of `mfderiv` for a horizontally conformal map. -/
theorem IsHorizontallyConformalWith.norm_mfderiv (h : IsHorizontallyConformalWith I J φ lam) (x : M)
    {u : TangentSpace I x} (hu : u ∈ (mfderiv I J φ x).kerᗮ) : ‖mfderiv I J φ x u‖ = lam x * ‖u‖ :=
  (h.2.1.isHorizontallyWeaklyConformalWith_mfderiv x).norm_map hu
end ManifoldDefinitions

/-! ### 5. Manifold composition, flat-space bridges, and gradient pullback -/
section CompositionAndGradients
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] {φ : M → N} {lam : M → ℝ} {x : M}
/-- `φ` is horizontally weakly conformal iff its dilation is `mfderiv`'s `horizontalDilation`. -/
theorem isHorizontallyWeaklyConformal_iff_mfderiv_horizontalDilation :
    IsHorizontallyWeaklyConformal I J φ ↔
      IsHorizontallyWeaklyConformalWith I J φ (fun x ↦ (mfderiv I J φ x).horizontalDilation) := by
  rw [isHorizontallyWeaklyConformal_iff]
  refine ⟨fun ⟨lam, h⟩ x ↦ ⟨h.mdifferentiableAt x, ?_⟩, fun h ↦ ⟨_, h⟩⟩
  rw [← ContinuousLinearMap.isHorizontallyWeaklyConformal_iff_horizontalDilation]
  exact ⟨lam x, h.isHorizontallyWeaklyConformalWith_mfderiv x⟩
section Composition
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  [RiemannianBundle (fun z : P ↦ TangentSpace K z)] {ψ : N → P} {μ : N → ℝ}
/-- Pointwise multiplicativity of horizontal dilation under manifold composition. -/
theorem IsHorizontallyWeaklyConformalAtWith.comp {c₁ c₂ : ℝ}
    (hψ : IsHorizontallyWeaklyConformalAtWith J K ψ c₂ (φ x))
    (hφ : IsHorizontallyWeaklyConformalAtWith I J φ c₁ x) :
    IsHorizontallyWeaklyConformalAtWith I K (ψ ∘ φ) (c₂ * c₁) x :=
  ⟨hψ.mdifferentiableAt.comp x hφ.mdifferentiableAt,
    mfderiv_comp x hψ.mdifferentiableAt hφ.mdifferentiableAt ▸
      hψ.isHorizontallyWeaklyConformalWith_mfderiv.comp
        hφ.isHorizontallyWeaklyConformalWith_mfderiv⟩

/-- **Multiplicativity of dilation under manifold composition** (`fun x ↦ μ (φ x) * lam x`). -/
theorem IsHorizontallyWeaklyConformalWith.comp (hψ : IsHorizontallyWeaklyConformalWith J K ψ μ)
    (hφ : IsHorizontallyWeaklyConformalWith I J φ lam) :
    IsHorizontallyWeaklyConformalWith I K (ψ ∘ φ) (fun x ↦ μ (φ x) * lam x) :=
  fun x ↦ (hψ (φ x)).comp (hφ x)

/-- Multiplicativity of positive dilations under smooth horizontally conformal composition. -/
theorem IsHorizontallyConformalWith.comp (hψ : IsHorizontallyConformalWith J K ψ μ)
    (hφ : IsHorizontallyConformalWith I J φ lam) :
    IsHorizontallyConformalWith I K (ψ ∘ φ) (fun x ↦ μ (φ x) * lam x) :=
  ⟨hψ.contMDiff.comp hφ.contMDiff,
    hψ.isHorizontallyWeaklyConformalWith.comp hφ.isHorizontallyWeaklyConformalWith,
    fun x ↦ mul_pos (hψ.pos (φ x)) (hφ.pos x)⟩
end Composition
section Gradients
variable [IsManifold I 1 M] [IsManifold J 1 N] {u v : N → ℝ}
/-- **Adjoint gradient chain rule** pulling `mgradient J u (φ x)` back by `(mfderiv I J φ x)†`. -/
theorem mgradient_comp_eq_mfderiv_adjoint
    (hu : MDifferentiableAt J 𝓘(ℝ) u (φ x)) (hφ : MDifferentiableAt I J φ x) :
    Manifold.mgradient I (u ∘ φ) x =
      ContinuousLinearMap.adjoint (mfderiv I J φ x) (Manifold.mgradient J u (φ x)) :=
  ext_inner_right ℝ fun w ↦ by
    rw [Manifold.inner_mgradient_comp hu hφ, ContinuousLinearMap.adjoint_inner_left]

/-- **Manifold gradient inner-product pullback:** scaling gradient inner products by `lam x ^ 2`. -/
theorem IsHorizontallyWeaklyConformalWith.inner_mgradient_comp
    (hφ : IsHorizontallyWeaklyConformalWith I J φ lam)
    (hu : MDifferentiableAt J 𝓘(ℝ) u (φ x)) (hv : MDifferentiableAt J 𝓘(ℝ) v (φ x)) :
    ⟪Manifold.mgradient I (u ∘ φ) x, Manifold.mgradient I (v ∘ φ) x⟫_ℝ =
      lam x ^ 2 * ⟪Manifold.mgradient J u (φ x), Manifold.mgradient J v (φ x)⟫_ℝ := by
  rw [mgradient_comp_eq_mfderiv_adjoint hu (hφ.mdifferentiableAt x),
    mgradient_comp_eq_mfderiv_adjoint hv (hφ.mdifferentiableAt x),
    (hφ.isHorizontallyWeaklyConformalWith_mfderiv x).inner_adjoint_adjoint]
end Gradients
end CompositionAndGradients
section FlatModelSpace
variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {f : V₁ → V₂} {lam : V₁ → ℝ} {c : ℝ} {x : V₁}
/-- On flat inner product spaces, `mfderiv` has horizontal dilation `c` iff `fderiv ℝ f x` does. -/
theorem mfderiv_isHorizontallyWeaklyConformalWith_iff :
    (mfderiv 𝓘(ℝ, V₁) 𝓘(ℝ, V₂) f x).IsHorizontallyWeaklyConformalWith c ↔
      (fderiv ℝ f x).IsHorizontallyWeaklyConformalWith c := by
  rw [mfderiv_eq_fderiv]
  simpa only [div_one] using ContinuousLinearMap.isHorizontallyWeaklyConformalWith_conj_equiv
    (L := fderiv ℝ f x) (lam := c) (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm one_pos
    (fun u v ↦ by rw [one_pow, one_mul]; exact Manifold.inner_tangentSpace_vectorSpace u v)
    (fun w₁ w₂ ↦ by
      simpa using Manifold.inner_tangentSpace_vectorSpace
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm w₁)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm w₂))

/-- Flat-space characterization of `IsHorizontallyWeaklyConformalWith` via `fderiv`. -/
theorem isHorizontallyWeaklyConformalWith_modelSpace_iff :
    IsHorizontallyWeaklyConformalWith 𝓘(ℝ, V₁) 𝓘(ℝ, V₂) f lam ↔
      Differentiable ℝ f ∧ ∀ x : V₁, (fderiv ℝ f x).IsHorizontallyWeaklyConformalWith (lam x) := by
  rw [isHorizontallyWeaklyConformalWith_iff_mdifferentiable_and_mfderiv]
  exact and_congr ⟨fun h x ↦ (h x).differentiableAt, fun h x ↦ (h x).mdifferentiableAt⟩
    (forall_congr' fun _ ↦ mfderiv_isHorizontallyWeaklyConformalWith_iff)
end FlatModelSpace

/-! ### 6. Smoothness of dilation, submersions, and conformal Riemannian-submersion rescaling -/
section SmoothnessAndSubmersions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] {φ : M → N} {lam : M → ℝ}
section AmbientMetric
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M] [IsManifold J ∞ N]
section SmoothDilation
variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] [Nontrivial F]
/-- **Smoothness of `lam ^ 2`** for `C^∞` horizontally weakly conformal maps (`Nontrivial F`). -/
theorem IsHorizontallyWeaklyConformalWith.contMDiff_dilation_sq
    (h : IsHorizontallyWeaklyConformalWith I J φ lam) (hφ : ContMDiff I J ∞ φ) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ lam x ^ 2) := by
  intro x₀
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  obtain ⟨V, hVopen, hx₀V, u, huFrame, huOrth⟩ := TauCeti.exists_isLocalFrameOn_orthonormal
    (I := J) (F := F) (V := fun y : N ↦ TangentSpace J y) (n := ∞) (φ x₀)
  let i₀ : Fin (Module.finrank ℝ F) := ⟨0, Module.finrank_pos⟩
  let W : (y : M) → TangentSpace J (φ y) := fun y ↦ u i₀ (φ y)
  have hW : ContMDiffAt I (J.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F (φ y) (W y)) x₀ :=
    (huFrame.contMDiffAt hVopen hx₀V i₀).comp x₀ (hφ x₀)
  have hadj : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E y (ContinuousLinearMap.adjoint (mfderiv I J φ y) (W y))) x₀ :=
    ContMDiffAt.mfderiv_adjoint_apply (n := ∞) (by simpa using hφ x₀) hW
  have hinner : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ⟪ContinuousLinearMap.adjoint (mfderiv I J φ y) (W y),
        ContinuousLinearMap.adjoint (mfderiv I J φ y) (W y)⟫_ℝ) x₀ :=
    ContMDiffAt.inner_bundle (E := fun x : M ↦ TangentSpace I x) (F := E) hadj hadj
  refine hinner.congr_of_eventuallyEq ?_
  filter_upwards [(hφ x₀).continuousAt.preimage_mem_nhds (hVopen.mem_nhds hx₀V)] with y hy
  dsimp only [W]
  rw [(h.isHorizontallyWeaklyConformalWith_mfderiv y).inner_adjoint_adjoint,
    real_inner_self_eq_norm_sq, (huOrth (φ y) hy).1 i₀, one_pow, mul_one]

/-- **Smoothness of positive dilation `lam`.** -/
theorem IsHorizontallyWeaklyConformalWith.contMDiff_dilation_of_pos
    (h : IsHorizontallyWeaklyConformalWith I J φ lam) (hφ : ContMDiff I J ∞ φ)
    (hpos : ∀ x, 0 < lam x) : ContMDiff I 𝓘(ℝ) ∞ lam :=
  fun x ↦ ((Real.contDiffAt_sqrt (pow_ne_zero 2 (hpos x).ne')).comp_contMDiffAt (I := I)
    (f := fun y : M ↦ lam y ^ 2) (h.contMDiff_dilation_sq hφ x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (Real.sqrt_sq (hpos y).le).symm)

/-- Smoothness of `lam ^ 2` for a horizontally conformal map (`Nontrivial F`). -/
theorem IsHorizontallyConformalWith.contMDiff_dilation_sq
    (h : IsHorizontallyConformalWith I J φ lam) : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ lam x ^ 2) :=
  h.isHorizontallyWeaklyConformalWith.contMDiff_dilation_sq h.contMDiff

/-- Smoothness of `lam` for a horizontally conformal map (`Nontrivial F`). -/
theorem IsHorizontallyConformalWith.contMDiff_dilation
    (h : IsHorizontallyConformalWith I J φ lam) : ContMDiff I 𝓘(ℝ) ∞ lam :=
  h.isHorizontallyWeaklyConformalWith.contMDiff_dilation_of_pos h.contMDiff h.pos
end SmoothDilation
/-- **Submersion regularity:** horizontally conformal maps on `[I.Boundaryless]` are submersions. -/
theorem IsHorizontallyConformalWith.isSubmersion [I.Boundaryless]
    (h : IsHorizontallyConformalWith I J φ lam) : Manifold.IsSubmersion I J ∞ φ :=
  (h.contMDiff.isSubmersionOfComplement_of_surjective_mfderiv (by simp)
    h.surjective_mfderiv).isSubmersion

/-- Every Riemannian submersion is horizontally conformal with constant dilation `1`. -/
theorem IsRiemannianSubmersion.isHorizontallyConformalWith_one (h : IsRiemannianSubmersion I J φ) :
    IsHorizontallyConformalWith I J φ 1 := by
  rw [isHorizontallyConformalWith_iff_contMDiff_and_mfderiv]
  refine ⟨h.isSubmersion.contMDiff, fun x ↦ ?_⟩
  rw [Pi.one_apply, ContinuousLinearMap.isHorizontallyConformalWith_one_iff]
  exact ⟨h.isSubmersion.surjective_mfderiv (by simp) x, h.isPartialIsometry_mfderiv x⟩

/-- **Riemannian-submersion bridge at dilation `1`** on boundaryless smooth Riemannian manifolds. -/
theorem isHorizontallyConformalWith_one_iff_isRiemannianSubmersion [I.Boundaryless] :
    IsHorizontallyConformalWith I J φ 1 ↔ IsRiemannianSubmersion I J φ :=
  ⟨fun h ↦ ⟨h.isSubmersion, fun x v hv ↦ by simpa using h.norm_mfderiv x hv⟩,
    IsRiemannianSubmersion.isHorizontallyConformalWith_one⟩
end AmbientMetric
section ConformalRescaling
variable [IsManifold I ∞ M]
private def withMetricTangentEquiv
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : WithMetric g) :
    TangentSpace I p ≃L[ℝ] TangentSpace I p.ofWithMetric where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (mfderiv I I WithMetric.ofWithMetric p).toLinearMap
    (mfderiv I I (WithMetric.toWithMetric g) p.ofWithMetric).toLinearMap
    (LinearMap.ext fun v ↦ WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric p.ofWithMetric v)
    (LinearMap.ext fun v ↦ by
      have hp := WithMetric.toWithMetric_ofWithMetric g p
      have h := WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric p v
      rwa [hp] at h)
  continuous_toFun := (mfderiv I I WithMetric.ofWithMetric p).continuous
  continuous_invFun := (mfderiv I I (WithMetric.toWithMetric g) p.ofWithMetric).continuous

private theorem withMetricTangentEquiv_coe
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : WithMetric g) :
    (withMetricTangentEquiv g p : TangentSpace I p →L[ℝ] TangentSpace I p.ofWithMetric) =
      mfderiv I I WithMetric.ofWithMetric p := rfl

private theorem withMetricTangentEquiv_apply
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : WithMetric g)
    (v : TangentSpace I p) :
    withMetricTangentEquiv g p v = mfderiv I I WithMetric.ofWithMetric p v := rfl

private theorem withMetricTangentEquiv_symm_apply
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : WithMetric g)
    (v : TangentSpace I p.ofWithMetric) : (withMetricTangentEquiv g p).symm v =
      mfderiv I I (WithMetric.toWithMetric g) p.ofWithMetric v := rfl
section RescaleSubmersion
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
/-- Transfer of `IsHorizontallyConformalWith` between `M` and `WithMetric` of the ambient metric. -/
theorem isHorizontallyConformalWith_comp_ofWithMetric_iff
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsHorizontallyConformalWith I J
        (φ ∘ (WithMetric.ofWithMetric :
          WithMetric (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
            (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)) → M))
        (lam ∘ WithMetric.ofWithMetric) ↔
      IsHorizontallyConformalWith I J φ lam := by
  set g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [isHorizontallyConformalWith_iff_contMDiff_and_mfderiv,
    isHorizontallyConformalWith_iff_contMDiff_and_mfderiv]
  have hcont : ContMDiff I J ∞ (φ ∘ (WithMetric.ofWithMetric : WithMetric g → M)) ↔
      ContMDiff I J ∞ φ :=
    ⟨fun hc ↦ hc.comp (WithMetric.contMDiff_toWithMetric (g := g)),
      fun hc ↦ hc.comp WithMetric.contMDiff_ofWithMetric⟩
  have hpt : ∀ p : WithMetric g,
      (mfderiv I J (φ ∘ (WithMetric.ofWithMetric : WithMetric g → M)) p).IsHorizontallyConformalWith
        (lam p.ofWithMetric) ↔
      (mfderiv I J φ p.ofWithMetric).IsHorizontallyConformalWith (lam p.ofWithMetric) := fun p ↦ by
    have hiff := ContinuousLinearMap.isHorizontallyWeaklyConformalWith_conj_equiv
      (L := mfderiv I J φ p.ofWithMetric) (lam := lam p.ofWithMetric)
      (withMetricTangentEquiv g p) (ContinuousLinearEquiv.refl ℝ _) one_pos
      (fun u v ↦ by
        rw [one_pow, one_mul, WithMetric.inner_def,
          ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl) (fun _ _ ↦ rfl)
    rw [div_one, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_comp,
      withMetricTangentEquiv_coe] at hiff
    rw [ContinuousLinearMap.isHorizontallyConformalWith_iff,
      ContinuousLinearMap.isHorizontallyConformalWith_iff, WithMetric.mfderiv_comp_ofWithMetric]
    exact and_congr hiff Iff.rfl
  exact and_congr hcont ⟨fun hm x ↦ (hpt (WithMetric.toWithMetric g x)).mp
    (hm (WithMetric.toWithMetric g x)), fun hm p ↦ (hpt p).mpr (hm p.ofWithMetric)⟩
variable [IsManifold J ∞ N] [I.Boundaryless]
/-- **Conformal rescaling equivalence on `WithMetric`.** `φ` is horizontally conformal with
positive dilation `lam` on `WithMetric g` iff `φ` is a Riemannian submersion on `WithMetric
(g.rescale (fun x ↦ lam x ^ 2) ...)`. -/
theorem isHorizontallyConformalWith_iff_isRiemannianSubmersion_rescale
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hl : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ lam x ^ 2)) (hpos : ∀ x, 0 < lam x) :
    IsHorizontallyConformalWith I J
        (φ ∘ (WithMetric.ofWithMetric : WithMetric g → M)) (lam ∘ WithMetric.ofWithMetric) ↔
      IsRiemannianSubmersion I J
        (φ ∘ (WithMetric.ofWithMetric :
          WithMetric (g.rescale (fun x ↦ lam x ^ 2) hl (fun x ↦ sq_pos_of_pos (hpos x))) → M)) := by
  set g' := g.rescale (fun x ↦ lam x ^ 2) hl (fun x ↦ sq_pos_of_pos (hpos x))
  rw [← isHorizontallyConformalWith_one_iff_isRiemannianSubmersion,
    isHorizontallyConformalWith_iff_contMDiff_and_mfderiv,
    isHorizontallyConformalWith_iff_contMDiff_and_mfderiv]
  have hcont : ContMDiff I J ∞ (φ ∘ (WithMetric.ofWithMetric : WithMetric g → M)) ↔
      ContMDiff I J ∞ (φ ∘ (WithMetric.ofWithMetric : WithMetric g' → M)) :=
    ⟨fun hc ↦ (hc.comp (WithMetric.contMDiff_toWithMetric (g := g))).comp
        (WithMetric.contMDiff_ofWithMetric (g := g')),
      fun hc ↦ (hc.comp (WithMetric.contMDiff_toWithMetric (g := g'))).comp
        (WithMetric.contMDiff_ofWithMetric (g := g))⟩
  have hpt : ∀ x : M,
      (mfderiv I J (φ ∘ (WithMetric.ofWithMetric : WithMetric g → M))
          (WithMetric.toWithMetric g x)).IsHorizontallyConformalWith (lam x) ↔
        (mfderiv I J (φ ∘ (WithMetric.ofWithMetric : WithMetric g' → M))
          (WithMetric.toWithMetric g' x)).IsHorizontallyConformalWith 1 := fun x ↦ by
    set p : WithMetric g := WithMetric.toWithMetric g x
    set p' : WithMetric g' := WithMetric.toWithMetric g' x
    let e : TangentSpace I p' ≃L[ℝ] TangentSpace I p :=
      (withMetricTangentEquiv g' p').trans (withMetricTangentEquiv g p).symm
    have hcomp : mfderiv I J (φ ∘ (WithMetric.ofWithMetric : WithMetric g' → M)) p' =
        (mfderiv I J (φ ∘ (WithMetric.ofWithMetric : WithMetric g → M)) p).comp
          (e : TangentSpace I p' →L[ℝ] TangentSpace I p) :=
      ContinuousLinearMap.ext fun v ↦ by
        rw [WithMetric.mfderiv_comp_ofWithMetric, WithMetric.mfderiv_comp_ofWithMetric,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.trans_apply, withMetricTangentEquiv_apply,
          withMetricTangentEquiv_symm_apply]
        exact congrArg (mfderiv I J φ x) (WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric
          (g := g) x (mfderiv I I WithMetric.ofWithMetric p' v)).symm
    have hscale : ∀ u v : TangentSpace I p', ⟪u, v⟫_ℝ = lam x ^ 2 * ⟪e u, e v⟫_ℝ := fun u v ↦ by
      rw [WithMetric.inner_def, WithMetric.inner_def, ContMDiffRiemannianMetric.rescale_inner]
      dsimp only [e, p, p']
      rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
        withMetricTangentEquiv_apply, withMetricTangentEquiv_apply,
        withMetricTangentEquiv_symm_apply, withMetricTangentEquiv_symm_apply,
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g) x,
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g) x]
    have hiff := ContinuousLinearMap.isHorizontallyWeaklyConformalWith_conj_equiv
      (L := mfderiv I J (φ ∘ (WithMetric.ofWithMetric : WithMetric g → M)) p)
      (lam := lam x) e (ContinuousLinearEquiv.refl ℝ _) (hpos x) hscale (fun _ _ ↦ rfl)
    rw [div_self (hpos x).ne', ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_comp,
      ← hcomp] at hiff
    rw [ContinuousLinearMap.isHorizontallyConformalWith_iff,
      ContinuousLinearMap.isHorizontallyConformalWith_iff]
    exact ⟨fun ⟨hw, _⟩ ↦ ⟨hiff.mpr hw, one_pos⟩, fun ⟨hw, _⟩ ↦ ⟨hiff.mp hw, hpos x⟩⟩
  refine and_congr hcont ⟨fun hm p' ↦ ?_, fun hm p ↦ ?_⟩
  · simpa only [Pi.one_apply, WithMetric.toWithMetric_ofWithMetric g' p'] using
      (hpt p'.ofWithMetric).mp (hm (WithMetric.toWithMetric g p'.ofWithMetric))
  · simpa only [Function.comp_apply, WithMetric.toWithMetric_ofWithMetric g p] using
      (hpt p.ofWithMetric).mpr (hm (WithMetric.toWithMetric g' p.ofWithMetric))

/-- **Riemannian-submersion rescaling theorem.** For smooth Riemannian manifolds (`Nontrivial F`,
boundaryless `M`), `IsHorizontallyConformalWith I J φ lam` makes `lam ^ 2` smooth and turns `φ`
into a Riemannian submersion on `WithMetric (g.rescale (fun x ↦ lam x ^ 2) ...)`. -/
theorem IsHorizontallyConformalWith.isRiemannianSubmersion_rescale
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] [Nontrivial F]
    (h : IsHorizontallyConformalWith I J φ lam) :
    IsRiemannianSubmersion I J
      (φ ∘ (WithMetric.ofWithMetric :
        WithMetric ((ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).rescale
            (fun x ↦ lam x ^ 2) h.contMDiff_dilation_sq
            (fun x ↦ sq_pos_of_pos (h.pos x))) → M)) :=
  (isHorizontallyConformalWith_iff_isRiemannianSubmersion_rescale _ h.contMDiff_dilation_sq
    h.pos).mp (isHorizontallyConformalWith_comp_ofWithMetric_iff.mpr h)
end RescaleSubmersion
end ConformalRescaling
end SmoothnessAndSubmersions

/-! ### 7. Domain-authentic `[Nontrivial]` witnesses -/
section Witnesses
private theorem complex_inner_mul_left (w u v : ℂ) : ⟪w * u, w * v⟫_ℝ = ‖w‖ ^ 2 * ⟪u, v⟫_ℝ := by
  have h1 : ‖w * (u + v)‖ ^ 2 = (‖w‖ * ‖u + v‖) ^ 2 := by rw [norm_mul]
  have h2 : ‖w * u‖ ^ 2 = (‖w‖ * ‖u‖) ^ 2 := by rw [norm_mul]
  have h3 : ‖w * v‖ ^ 2 = (‖w‖ * ‖v‖) ^ 2 := by rw [norm_mul]
  rw [mul_add, norm_add_sq_real, mul_pow, norm_add_sq_real] at h1
  rw [mul_pow] at h2 h3; linarith

/-- **Positive witness:** `z ↦ z ^ 2` on `ℂ` has non-constant horizontal dilation `z ↦ 2 * ‖z‖`. -/
theorem isHorizontallyWeaklyConformalWith_complexSq :
    IsHorizontallyWeaklyConformalWith 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun z : ℂ ↦ z ^ 2) (fun z : ℂ ↦ 2 * ‖z‖) := by
  rw [isHorizontallyWeaklyConformalWith_modelSpace_iff]
  have hderiv (z : ℂ) := (hasDerivAt_pow 2 z).hasFDerivAt.restrictScalars ℝ
  refine ⟨fun z ↦ (hderiv z).differentiableAt, fun z ↦ ?_⟩
  rw [(hderiv z).fderiv, ContinuousLinearMap.isHorizontallyWeaklyConformalWith_iff]
  refine ⟨by positivity, fun h0 ↦ ?_, fun hpos ↦ ?_⟩
  · have hz : z = 0 := norm_eq_zero.mp (by linarith [norm_nonneg z])
    exact ContinuousLinearMap.ext fun u ↦ by simp [hz]
  · have hz : (2 : ℂ) * z ≠ 0 := fun hmul ↦ by
      have hn : ‖(2 : ℂ) * z‖ = 0 := by rw [hmul, norm_zero]
      rw [norm_mul, Complex.norm_two] at hn; linarith
    refine ⟨fun y ↦ ⟨((2 : ℂ) * z)⁻¹ * y, ?_⟩, fun u _ v _ ↦ ?_⟩
    · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul]
      rw [mul_comm, mul_inv_cancel_left₀ hz]
    · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul]
      rw [mul_comm u, mul_comm v, complex_inner_mul_left ((2 : ℂ) * z) u v, norm_mul,
        Complex.norm_two]

/-- `z ↦ z ^ 2` on `ℂ` fails `IsHorizontallyConformalWith` for every dilation `lam` at `0`. -/
theorem not_isHorizontallyConformalWith_complexSq (lam : ℂ → ℝ) :
    ¬ IsHorizontallyConformalWith 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z ^ 2) lam := fun h ↦ by
  have : Nontrivial (TangentSpace 𝓘(ℝ, ℂ) ((0 : ℂ) ^ 2)) := inferInstanceAs (Nontrivial ℂ)
  have huniq : lam 0 = 2 * ‖(0 : ℂ)‖ :=
    (h.isHorizontallyWeaklyConformalWith.isHorizontallyWeaklyConformalWith_mfderiv 0).unique
      (isHorizontallyWeaklyConformalWith_complexSq.isHorizontallyWeaklyConformalWith_mfderiv 0)
  have hpos := h.pos 0; simp only [norm_zero, mul_zero] at huniq; linarith

/-- **Positive nontrivial-kernel witness:** `Prod.fst : ℝ × ℝ → ℝ` has horizontal dilation `1`. -/
theorem isHorizontallyConformalWith_fst :
    IsHorizontallyConformalWith (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (@Prod.fst ℝ ℝ) 1 :=
  isHorizontallyConformalWith_one_iff_isRiemannianSubmersion.mpr isRiemannianSubmersion_fst

/-- Planar anisotropic linear map `(x, y) ↦ (2 * x, y)` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarAnisotropicMap : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
    (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

/-- Definitional unfolding of `TauCeti.planarAnisotropicMap`. -/
theorem planarAnisotropicMap_def :
    planarAnisotropicMap = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by rw [planarAnisotropicMap]

/-- Evaluation of `TauCeti.planarAnisotropicMap` on a planar vector. -/
@[simp, grind =] theorem planarAnisotropicMap_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planarAnisotropicMap v = v + ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), v⟫_ℝ •
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by simp [planarAnisotropicMap_def]

/-- **Negative witness:** `planarAnisotropicMap` fails horizontal weak conformality. -/
theorem not_isHorizontallyWeaklyConformal_planarAnisotropicMap :
    ¬ planarAnisotropicMap.IsHorizontallyWeaklyConformal ∧
      ¬ IsHorizontallyWeaklyConformal
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planarAnisotropicMap := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₀_in (v : EuclideanSpace ℝ (Fin 2)) : ⟪e₀, v⟫_ℝ = v 0 := by
    simp [e₀, EuclideanSpace.inner_single_left]
  have hadj : ContinuousLinearMap.adjoint planarAnisotropicMap = planarAnisotropicMap :=
    ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, planarAnisotropicMap_apply,
        planarAnisotropicMap_apply, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_comm e₀ u, real_inner_comm u e₀]; ring
  have hnot_lin : ¬ planarAnisotropicMap.IsHorizontallyWeaklyConformal := fun ⟨lam, h⟩ ↦ by
    have hn0 := h.norm_adjoint e₀; have hn1 := h.norm_adjoint e₁
    rw [hadj, planarAnisotropicMap_apply, he₀_in, show e₀ 0 = 1 by simp [e₀], one_smul,
      ← two_smul ℝ e₀, norm_smul, Real.norm_ofNat, show ‖e₀‖ = 1 by simp [e₀], mul_one] at hn0
    rw [hadj, planarAnisotropicMap_apply, he₀_in, show e₁ 0 = 0 by simp [e₁], zero_smul, add_zero,
      show ‖e₁‖ = 1 by simp [e₁], mul_one] at hn1
    linarith
  refine ⟨hnot_lin, fun ⟨lam, h⟩ ↦ ?_⟩
  have hm := (isHorizontallyWeaklyConformalWith_modelSpace_iff.mp h).2 0
  rw [planarAnisotropicMap.fderiv] at hm; exact hnot_lin ⟨lam 0, hm⟩
end Witnesses
end TauCeti
end
