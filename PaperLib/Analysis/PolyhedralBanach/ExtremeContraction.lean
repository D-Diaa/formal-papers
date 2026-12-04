module

public import PaperLib.Analysis.NormedSpace.Polyhedral
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Extreme Contractions and Operator Norm-Attainment Sets

General theory of operator norm-attainment sets and extreme contractions on seminormed, Banach,
polyhedral, and finite-dimensional Hilbert spaces.

## Main declarations

* `ContinuousLinearMap.normAttainmentSet`, `normAttainmentSet_def`, `mem_normAttainmentSet_iff`,
  `mem_normAttainmentSet_iff_mem_sphere`, `normAttainmentSet_eq_setOf_mem_sphere`,
  `normAttainmentSet_subset_sphere`, `neg_mem_normAttainmentSet_iff`, `normAttainmentSet_neg`,
  `normAttainmentSet_nonempty`, `exists_mem_extremePoints_mem_normAttainmentSet`.
* `ContinuousLinearMap.IsExtremeContraction`, `isExtremeContraction_def`,
  `isExtremeContraction_iff`, `isExtremeContraction_iff_forall_Ioo`,
  `isExtremeContraction_iff_midpoint`, `IsExtremeContraction.norm_le_one`,
  `IsExtremeContraction.norm_eq_one_of_nontrivial`, `IsExtremeContraction.norm_eq_one`,
  `isExtremeContraction_neg_iff`, `isExtremeContraction_zero_punit_left`,
  `norm_zero_punit_left_ne_one`.
* `ContinuousLinearMap.arrowCongrRealₗᵢ`, `arrowCongrRealₗᵢ_apply`,
  `arrowCongrRealₗᵢ_symm_apply`, `isExtremeContraction_arrowCongrRealₗᵢ_iff`.
* `ContinuousLinearMap.opNorm_le_one_of_convexHull`,
  `ContinuousLinearMap.IsExtremeContraction.span_inter_extremePoints_eq_top`.
* `ContinuousLinearMap.isExtremeContraction_iff_forall_norm_eq`,
  `ContinuousLinearMap.isExtremeContraction_iff_isometry`.
* `ContinuousLinearMap.signedPermFin2CLM`, `signedPermFin2CLM_def`, `signedPermFin2CLM_apply`,
  `signedPermFin2CLM_false_true_true`, `signedPermFin2CLM_injective`, `signedPermFin2CLM_norm_map`,
  `signedPermFin2CLM_isExtremeContraction`, `signedPermFin2CLM_finrank_range`,
  `isExtremeContraction_fin2_iff`, `isExtremeContraction_and_finrank_range_eq_two_fin2_iff`,
  `natCard_extremeContractions_rank_two_fin2`.
* `isExtremeContraction_id_fin2`, `not_isExtremeContraction_zero_fin2`,
  `ones_mem_normAttainmentSet_id_fin2`, `zero_notMem_normAttainmentSet_id_fin2`,
  `e1_notMem_normAttainmentSet_proj_zero_fin2`.
-/

public section
open Metric Set
namespace ContinuousLinearMap

section NormAttainmentSet

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The **norm-attainment set** of a continuous linear map $T : X \to Y$, consisting of all unit
vectors $x \in S_X$ satisfying $\|T x\| = \|T\|$. -/
def normAttainmentSet (T : X →L[𝕜] Y) : Set X :=
  {x : X | x ∈ Metric.sphere (0 : X) 1 ∧ ‖T x‖ = ‖T‖}

/-- Definitional equality for `ContinuousLinearMap.normAttainmentSet`. -/
theorem normAttainmentSet_def (T : X →L[𝕜] Y) :
    T.normAttainmentSet = {x : X | x ∈ Metric.sphere (0 : X) 1 ∧ ‖T x‖ = ‖T‖} := by rfl

@[simp, grind =]
theorem mem_normAttainmentSet_iff (T : X →L[𝕜] Y) {x : X} :
    x ∈ T.normAttainmentSet ↔ ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖ := by simp [normAttainmentSet]

theorem mem_normAttainmentSet_iff_mem_sphere (T : X →L[𝕜] Y) {x : X} :
    x ∈ T.normAttainmentSet ↔ x ∈ Metric.sphere (0 : X) 1 ∧ ‖T x‖ = ‖T‖ := by rfl

/-- Set-builder description of `ContinuousLinearMap.normAttainmentSet` via `Metric.sphere`. -/
theorem normAttainmentSet_eq_setOf_mem_sphere (T : X →L[𝕜] Y) :
    T.normAttainmentSet = {x : X | x ∈ Metric.sphere (0 : X) 1 ∧ ‖T x‖ = ‖T‖} := by rfl

/-- The norm-attainment set of a continuous linear map is contained in the unit sphere. -/
theorem normAttainmentSet_subset_sphere (T : X →L[𝕜] Y) :
    T.normAttainmentSet ⊆ Metric.sphere (0 : X) 1 := by intro _ hx; exact hx.1

theorem neg_mem_normAttainmentSet_iff (T : X →L[𝕜] Y) {x : X} :
    -x ∈ T.normAttainmentSet ↔ x ∈ T.normAttainmentSet := by simp

/-- Negating a continuous linear map leaves its norm-attainment set unchanged. -/
theorem normAttainmentSet_neg (T : X →L[𝕜] Y) :
    (-T).normAttainmentSet = T.normAttainmentSet := by ext x; simp

end NormAttainmentSet

section NormAttainmentExistence

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- On a proper nontrivial normed space over `ℝ` or `ℂ`, every continuous linear map attains its
operator norm at some vector on the unit sphere. -/
theorem normAttainmentSet_nonempty [ProperSpace X] [Nontrivial X] (T : X →L[𝕜] Y) :
    T.normAttainmentSet.Nonempty := by
  have hunit : ∀ x : X, x ≠ 0 → ((‖x‖⁻¹ : ℝ) : 𝕜) • x ∈ Metric.sphere (0 : X) 1 := fun x hx ↦ by
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [mem_sphere_zero_iff_norm, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  obtain ⟨u, hu_sph, hu_max⟩ := (isCompact_sphere (0 : X) 1).exists_isMaxOn
    ⟨_, hunit x₀ hx₀⟩ (T.continuous.norm).continuousOn
  refine ⟨u, (mem_normAttainmentSet_iff_mem_sphere T).mpr ⟨hu_sph, le_antisymm
    (by simpa [mem_sphere_zero_iff_norm.mp hu_sph] using T.le_opNorm u)
    (T.opNorm_le_bound (norm_nonneg (T u)) fun x ↦ ?_)⟩⟩
  by_cases hx : x = 0
  · simp [hx]
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hTy : ‖x‖⁻¹ * ‖T x‖ ≤ ‖T u‖ := by
      simpa [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hxn)] using hu_max (hunit x hx)
    simpa [← mul_assoc, mul_inv_cancel₀ hxn.ne', mul_comm] using
      mul_le_mul_of_nonneg_left hTy hxn.le

/-- On a proper nontrivial normed space over `ℝ` or `ℂ` carrying compatible real scalar actions,
every continuous linear map attains its operator norm at an extreme point of the closed unit
ball. -/
theorem exists_mem_extremePoints_mem_normAttainmentSet
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [ProperSpace X] [Nontrivial X]
    [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] (T : X →L[𝕜] Y) :
    ∃ x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ, x ∈ T.normAttainmentSet := by
  obtain ⟨x₀, hx₀⟩ := T.normAttainmentSet_nonempty
  obtain ⟨hx₀_norm, hx₀_att⟩ := (mem_normAttainmentSet_iff T).mp hx₀
  obtain ⟨g, hg_le, hgx₀⟩ := exists_dual_vector'' ℝ (T x₀)
  let l : StrongDual ℝ X := g.comp (T.restrictScalars ℝ)
  have hl_le : ∀ x ∈ Metric.closedBall (0 : X) 1, l x ≤ ‖T‖ := fun x hx ↦
    (Real.le_norm_self (g (T x))).trans <| (g.le_opNorm (T x)).trans <| by
      calc ‖g‖ * ‖T x‖ ≤ 1 * (‖T‖ * ‖x‖) :=
            mul_le_mul hg_le (T.le_opNorm x) (norm_nonneg _) zero_le_one
        _ ≤ ‖T‖ := by
          simpa using mul_le_of_le_one_right (norm_nonneg T) (mem_closedBall_zero_iff.mp hx)
  have hlx₀ : l x₀ = ‖T‖ := by change g (T x₀) = ‖T‖; simpa [hx₀_att] using hgx₀
  let F : Set X := {y ∈ Metric.closedBall (0 : X) 1 | ∀ z ∈ Metric.closedBall (0 : X) 1, l z ≤ l y}
  have hF_exp : IsExposed ℝ (Metric.closedBall (0 : X) 1) F := fun _ ↦ ⟨l, rfl⟩
  have hx₀_ball : x₀ ∈ Metric.closedBall (0 : X) 1 := mem_closedBall_zero_iff.mpr hx₀_norm.le
  obtain ⟨e, he_extF⟩ := (hF_exp.isCompact (isCompact_closedBall (0 : X) 1)).extremePoints_nonempty
    ⟨x₀, hx₀_ball, fun z hz ↦ by rw [hlx₀]; exact hl_le z hz⟩
  have he_ext := hF_exp.isExtreme.extremePoints_subset_extremePoints he_extF
  have he_norm : ‖e‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere he_ext)
  have he_l : l e = ‖T‖ := le_antisymm (hl_le e (extremePoints_subset he_ext))
    (by rw [← hlx₀]; exact (extremePoints_subset he_extF).2 x₀ hx₀_ball)
  refine ⟨e, he_ext, (mem_normAttainmentSet_iff T).mpr ⟨he_norm, le_antisymm
    (by simpa [he_norm] using T.le_opNorm e) <| by
      rw [← he_l]
      exact (Real.le_norm_self (g (T e))).trans <| (g.le_opNorm (T e)).trans <|
        by simpa using mul_le_mul_of_nonneg_right hg_le (norm_nonneg (T e))⟩⟩

end NormAttainmentExistence

/-! ### Extreme contractions -/

section ExtremeContraction

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [SMulCommClass 𝕜 ℝ Y]

/-- A continuous linear map $T : X \to Y$ is an **extreme contraction** if it is a real extreme
point of the closed unit ball of continuous linear maps `X →L[𝕜] Y`. -/
def IsExtremeContraction (T : X →L[𝕜] Y) : Prop :=
  T ∈ (Metric.closedBall (0 : X →L[𝕜] Y) 1).extremePoints ℝ

/-- Definitional equality for `ContinuousLinearMap.IsExtremeContraction`. -/
theorem isExtremeContraction_def (T : X →L[𝕜] Y) :
    T.IsExtremeContraction = (T ∈ (Metric.closedBall (0 : X →L[𝕜] Y) 1).extremePoints ℝ) := by rfl

@[simp, grind =]
theorem isExtremeContraction_iff (T : X →L[𝕜] Y) :
    T.IsExtremeContraction ↔ T ∈ (Metric.closedBall (0 : X →L[𝕜] Y) 1).extremePoints ℝ := by rfl

/-- Strict convex combination characterization of extreme contractions using `t ∈ (0, 1)`. -/
theorem isExtremeContraction_iff_forall_Ioo (T : X →L[𝕜] Y) :
    T.IsExtremeContraction ↔
      ‖T‖ ≤ 1 ∧ ∀ T₁ T₂ : X →L[𝕜] Y, ‖T₁‖ ≤ 1 → ‖T₂‖ ≤ 1 → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (1 - t) • T₁ + t • T₂ = T → T₁ = T ∧ T₂ = T := by
  rw [isExtremeContraction_iff, mem_extremePoints, mem_closedBall_zero_iff]
  refine and_congr_right fun _ ↦ ⟨fun h T₁ T₂ h₁ h₂ t ht hcomb ↦ ?_, fun h T₁ h₁ T₂ h₂ hseg ↦ ?_⟩
  · exact h T₁ (mem_closedBall_zero_iff.mpr h₁) T₂ (mem_closedBall_zero_iff.mpr h₂)
      ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel 1 t, hcomb⟩
  · rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    exact h T₁ T₂ (mem_closedBall_zero_iff.mp h₁) (mem_closedBall_zero_iff.mp h₂)
      b ⟨hb, by linarith⟩ (by rwa [show 1 - b = a by linarith])

/-- Midpoint characterization of extreme contractions: a continuous linear map $T$ is an extreme
contraction if and only if $\|T\| \le 1$ and $T = \frac{1}{2} T_1 + \frac{1}{2} T_2$ with
$\|T_1\|, \|T_2\| \le 1$ forces $T_1 = T$ and $T_2 = T$. -/
theorem isExtremeContraction_iff_midpoint (T : X →L[𝕜] Y) :
    T.IsExtremeContraction ↔
      ‖T‖ ≤ 1 ∧ ∀ T₁ T₂ : X →L[𝕜] Y, ‖T₁‖ ≤ 1 → ‖T₂‖ ≤ 1 →
        (1 / 2 : ℝ) • T₁ + (1 / 2 : ℝ) • T₂ = T → T₁ = T ∧ T₂ = T := by
  rw [isExtremeContraction_iff_forall_Ioo]
  refine and_congr_right fun _ ↦ ⟨fun h T₁ T₂ h₁ h₂ hmid ↦
    h T₁ T₂ h₁ h₂ (1 / 2) ⟨by norm_num, by norm_num⟩
      (by rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]), fun h T₁ T₂ h₁ h₂ t ht hcomb ↦ ?_⟩
  let a : ℝ := 1 - t; let r : ℝ := min a t
  have hr_pos : 0 < r := lt_min (sub_pos.mpr ht.2) ht.1
  have hle_a : r ≤ a := min_le_left a t; have hle_t : r ≤ t := min_le_right a t
  have hball : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 → ‖p • T₁ + q • T₂‖ ≤ 1 :=
    fun p q hp hq hpq ↦ (norm_add_le _ _).trans <| by
      rw [norm_smul_of_nonneg hp, norm_smul_of_nonneg hq]; nlinarith
  have ⟨hU₁_eq, hU₂_eq⟩ := h ((a + r) • T₁ + (t - r) • T₂) ((a - r) • T₁ + (t + r) • T₂)
    (hball _ _ (by linarith) (by linarith) (by simp [a]))
    (hball _ _ (by linarith) (by linarith) (by simp [a])) (by rw [← hcomb]; simp only [a]; module)
  have hdiff : (2 * r) • (T₁ - T₂) = 0 := by
    rw [show (2 * r) • (T₁ - T₂) = ((a + r) • T₁ + (t - r) • T₂) - ((a - r) • T₁ + (t + r) • T₂)
      by module, hU₁_eq, hU₂_eq, sub_self]
  have hT₁₂ : T₁ = T₂ := sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (by positivity))
  have hT₁_eq : T₁ = T := by rw [← hcomb, ← hT₁₂, ← add_smul, sub_add_cancel, one_smul]
  exact ⟨hT₁_eq, hT₁₂.symm.trans hT₁_eq⟩

/-- Every extreme contraction has operator norm at most `1`. -/
theorem IsExtremeContraction.norm_le_one {T : X →L[𝕜] Y} (hT : T.IsExtremeContraction) :
    ‖T‖ ≤ 1 := (isExtremeContraction_iff_midpoint T).mp hT |>.1

/-- In any nontrivial operator space `X →L[𝕜] Y`, every extreme contraction has norm `1`. -/
theorem IsExtremeContraction.norm_eq_one_of_nontrivial [Nontrivial (X →L[𝕜] Y)]
    {T : X →L[𝕜] Y} (hT : T.IsExtremeContraction) : ‖T‖ = 1 := by
  refine le_antisymm hT.norm_le_one (not_lt.mp fun hlt ↦ ?_)
  obtain ⟨S, hS⟩ := exists_ne (0 : X →L[𝕜] Y)
  have hpert : ∀ U : X →L[𝕜] Y, ‖U‖ ≤ 1 - ‖T‖ → U = 0 := fun U hU ↦ by
    have heq := (((isExtremeContraction_iff_midpoint T).mp hT).2 (T + U) (T - U)
      ((norm_add_le T U).trans (by linarith)) ((norm_sub_le T U).trans (by linarith))
      (by module)).1
    simpa using congr_arg (fun A ↦ A - T) heq
  by_cases hSn : ‖S‖ = 0
  · exact hS (hpert S (by linarith))
  · have hSn_pos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hSn)
    have hε_pos : 0 < (1 - ‖T‖) / ‖S‖ := div_pos (sub_pos.mpr hlt) hSn_pos
    exact hS ((smul_eq_zero.mp (hpert (((1 - ‖T‖) / ‖S‖) • S) <| by
      rw [norm_smul_of_nonneg hε_pos.le, div_mul_cancel₀ _ hSn_pos.ne'])).resolve_left hε_pos.ne')

theorem isExtremeContraction_neg_iff (T : X →L[𝕜] Y) :
    (-T).IsExtremeContraction ↔ T.IsExtremeContraction := by
  have hdir : ∀ U : X →L[𝕜] Y, U.IsExtremeContraction → (-U).IsExtremeContraction := fun U hU ↦ by
    rw [isExtremeContraction_iff_midpoint] at hU ⊢
    refine ⟨by simpa using hU.1, fun T₁ T₂ h₁ h₂ hmid ↦ ?_⟩
    have ⟨e₁, e₂⟩ := hU.2 (-T₁) (-T₂) (by simpa) (by simpa)
      (by rw [show (1 / 2 : ℝ) • (-T₁) + (1 / 2 : ℝ) • (-T₂) =
        -((1 / 2 : ℝ) • T₁ + (1 / 2 : ℝ) • T₂) by module, hmid, neg_neg])
    exact ⟨neg_eq_iff_eq_neg.mp e₁, neg_eq_iff_eq_neg.mp e₂⟩
  exact ⟨fun h ↦ neg_neg T ▸ hdir (-T) h, hdir T⟩

end ExtremeContraction

section ExtremeContractionNormOne

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [SMulCommClass 𝕜 ℝ Y]
  [Nontrivial Y]

/-- Between nontrivial normed spaces over `ℝ` or `ℂ`, every extreme contraction has operator norm
equal to `1`. -/
theorem IsExtremeContraction.norm_eq_one {T : X →L[𝕜] Y} (hT : T.IsExtremeContraction) :
    ‖T‖ = 1 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X); obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
  obtain ⟨f, _, hfx₀⟩ := exists_dual_vector 𝕜 x₀ (norm_ne_zero_iff.mpr hx₀)
  have : Nontrivial (X →L[𝕜] Y) := ⟨⟨f.smulRight y₀, 0, fun h ↦ by
    have hv := DFunLike.congr_fun h x₀
    simp only [smulRight_apply, hfx₀, zero_apply] at hv
    exact hy₀ ((smul_eq_zero.mp hv).resolve_left
      (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx₀)))⟩⟩
  exact hT.norm_eq_one_of_nontrivial

end ExtremeContractionNormOne

section ZeroSpaceWitnesses

/-- On the zero normed space `PUnit`, the zero continuous linear map to `ℝ` is an extreme
contraction since the closed unit ball of `PUnit →L[ℝ] ℝ` is `{0}`. -/
theorem isExtremeContraction_zero_punit_left : (0 : PUnit →L[ℝ] ℝ).IsExtremeContraction := by
  rw [isExtremeContraction_iff, mem_extremePoints]
  exact ⟨mem_closedBall_self zero_le_one,
    fun x _ y _ _ ↦ ⟨Subsingleton.elim x 0, Subsingleton.elim y 0⟩⟩

/-- On the zero normed space `PUnit`, the zero continuous linear map to `ℝ` has operator norm
`0 ≠ 1`, witnessing necessity of nontriviality in `IsExtremeContraction.norm_eq_one`. -/
theorem norm_zero_punit_left_ne_one : ‖(0 : PUnit →L[ℝ] ℝ)‖ ≠ 1 := by simp

end ZeroSpaceWitnesses

section ArrowCongrReal

variable {𝕜 X₁ X₂ Y₁ Y₂ : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [SeminormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
  [SeminormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [NormedSpace ℝ Y₁] [IsScalarTower ℝ 𝕜 Y₁]
  [SeminormedAddCommGroup Y₂] [NormedSpace 𝕜 Y₂] [NormedSpace ℝ Y₂] [IsScalarTower ℝ 𝕜 Y₂]

/-- Conjugation by `𝕜`-linear isometric equivalences `eX : X₁ ≃ₗᵢ[𝕜] X₂` and `eY : Y₁ ≃ₗᵢ[𝕜] Y₂`
induces an `ℝ`-linear isometric equivalence `(X₁ →L[𝕜] Y₁) ≃ₗᵢ[ℝ] (X₂ →L[𝕜] Y₂)`. -/
noncomputable def arrowCongrRealₗᵢ (eX : X₁ ≃ₗᵢ[𝕜] X₂) (eY : Y₁ ≃ₗᵢ[𝕜] Y₂) :
    (X₁ →L[𝕜] Y₁) ≃ₗᵢ[ℝ] (X₂ →L[𝕜] Y₂) where
  toFun T := eY.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp eX.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  invFun S := eY.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (S.comp eX.toContinuousLinearEquiv.toContinuousLinearMap)
  map_add' _ _ := by ext x; simp
  map_smul' c T := by
    ext x
    simp only [comp_apply, smul_apply, RingHom.id_apply, LinearIsometryEquiv.coe_coe,
      ContinuousLinearEquiv.coe_coe]
    have h := eY.map_smul (algebraMap ℝ 𝕜 c) (T (eX.symm x))
    rwa [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul] at h
  left_inv _ := by ext x; simp
  right_inv _ := by ext x; simp
  norm_map' T := le_antisymm
    (opNorm_le_bound _ (norm_nonneg T) fun x ↦ by simpa using T.le_opNorm (eX.symm x))
    (T.opNorm_le_bound (norm_nonneg _) fun x ↦ by
      simpa using le_opNorm (eY.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T.comp eX.symm.toContinuousLinearEquiv.toContinuousLinearMap)) (eX x))

@[simp, grind =]
theorem arrowCongrRealₗᵢ_apply (eX : X₁ ≃ₗᵢ[𝕜] X₂) (eY : Y₁ ≃ₗᵢ[𝕜] Y₂)
    (T : X₁ →L[𝕜] Y₁) (x₂ : X₂) : arrowCongrRealₗᵢ eX eY T x₂ = eY (T (eX.symm x₂)) := by rfl

@[simp, grind =]
theorem arrowCongrRealₗᵢ_symm_apply (eX : X₁ ≃ₗᵢ[𝕜] X₂) (eY : Y₁ ≃ₗᵢ[𝕜] Y₂)
    (S : X₂ →L[𝕜] Y₂) (x₁ : X₁) :
    (arrowCongrRealₗᵢ eX eY).symm S x₁ = eY.symm (S (eX x₁)) := by rfl

/-- Conjugation by linear isometric equivalences preserves and reflects extreme contractions. -/
theorem isExtremeContraction_arrowCongrRealₗᵢ_iff (eX : X₁ ≃ₗᵢ[𝕜] X₂) (eY : Y₁ ≃ₗᵢ[𝕜] Y₂)
    (T : X₁ →L[𝕜] Y₁) :
    (arrowCongrRealₗᵢ eX eY T).IsExtremeContraction ↔ T.IsExtremeContraction := by
  let Φ := arrowCongrRealₗᵢ eX eY
  have hball : Φ '' Metric.closedBall (0 : X₁ →L[𝕜] Y₁) 1 =
      Metric.closedBall (0 : X₂ →L[𝕜] Y₂) 1 := by
    ext S; obtain ⟨U, rfl⟩ := Φ.surjective S; simp [Φ.norm_map]
  have hext := image_extremePoints (𝕜 := ℝ) Φ.toLinearEquiv
    (Metric.closedBall (0 : X₁ →L[𝕜] Y₁) 1)
  change Φ '' (Metric.closedBall (0 : X₁ →L[𝕜] Y₁) 1).extremePoints ℝ =
    (Φ '' Metric.closedBall (0 : X₁ →L[𝕜] Y₁) 1).extremePoints ℝ at hext
  rw [hball] at hext; rw [isExtremeContraction_iff, isExtremeContraction_iff, ← hext]
  exact ⟨fun ⟨U, hU, hUT⟩ ↦ Φ.injective hUT ▸ hU, fun hT ↦ ⟨T, hT, rfl⟩⟩

end ArrowCongrReal

/-! ### Sain–Ray–Paul spanning theorem -/

section SainRayPaul

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma exists_strongDual_ne_zero_vanishing_on {M : Submodule ℝ X} (hM : M ≠ ⊤) :
    ∃ f : StrongDual ℝ X, f ≠ 0 ∧ ∀ x ∈ M, f x = 0 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, x₀ ∉ M := by
    by_contra! hall; exact hM (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨f, r, hfr, hrx₀⟩ :=
    geometric_hahn_banach_closed_point M.convex (Submodule.isClosed_of_finiteDimensional M) hx₀
  refine ⟨f, fun h0 ↦ ?_, fun x hx ↦ ?_⟩
  · linarith [show (0 : ℝ) < r by simpa [h0] using hfr 0 M.zero_mem,
      show r < 0 by simpa [h0] using hrx₀]
  · by_contra hne
    have hlt := hfr (((r + 1) / f x) • x) (M.smul_mem _ hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt; linarith

omit [FiniteDimensional ℝ X] in
/-- If `convexHull ℝ E = closedBall (0 : X) 1` and `‖U x‖ ≤ 1` on `E`, then `‖U‖ ≤ 1`. -/
theorem opNorm_le_one_of_convexHull {E : Set X}
    (hball : convexHull ℝ E = Metric.closedBall (0 : X) 1)
    {U : X →L[ℝ] Y} (hU : ∀ x ∈ E, ‖U x‖ ≤ 1) : ‖U‖ ≤ 1 := by
  refine U.opNorm_le_bound zero_le_one fun x ↦ ?_
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hunit : (‖x‖⁻¹ : ℝ) • x ∈ convexHull ℝ E := by
      rw [hball, mem_closedBall_zero_iff, norm_smul_of_nonneg (inv_nonneg.mpr hxn.le),
        inv_mul_cancel₀ hxn.ne']
    have hsub : convexHull ℝ E ⊆ U ⁻¹' Metric.closedBall (0 : Y) 1 :=
      convexHull_min (fun e he ↦ mem_closedBall_zero_iff.mpr (hU e he))
        ((convex_closedBall (0 : Y) 1).linear_preimage U.toLinearMap)
    have hUy : ‖x‖⁻¹ * ‖U x‖ ≤ 1 := by
      simpa [map_smul, norm_smul_of_nonneg (inv_nonneg.mpr hxn.le)] using
        mem_closedBall_zero_iff.mp (hsub hunit)
    simpa [← mul_assoc, mul_inv_cancel₀ hxn.ne'] using mul_le_mul_of_nonneg_left hUy hxn.le

/-- **Sain–Ray–Paul spanning theorem**: if `X` is a finite-dimensional polyhedral real Banach space
and `T : X →L[ℝ] Y` is an extreme contraction, then the norm-attaining extreme points of the closed
unit ball of `X` span `X`. -/
theorem IsExtremeContraction.span_inter_extremePoints_eq_top
    (hX : NormedSpace.IsPolyhedral X) {T : X →L[ℝ] Y} (hT : T.IsExtremeContraction) :
    Submodule.span ℝ (T.normAttainmentSet ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ) = ⊤ := by
  classical
  by_cases hXsub : Subsingleton X
  · exact Subsingleton.elim _ _
  have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hXsub
  let E : Set X := (Metric.closedBall (0 : X) 1).extremePoints ℝ
  have hE_fin : E.Finite := NormedSpace.isPolyhedral_iff.mp hX
  have hball_hull : convexHull ℝ E = Metric.closedBall (0 : X) 1 := by
    rw [← (hE_fin.isClosed_convexHull ℝ).closure_eq]
    exact closure_convexHull_extremePoints (isCompact_closedBall 0 1) (convex_closedBall 0 1)
  have hE_sph : E ⊆ Metric.sphere (0 : X) 1 := extremePoints_closedBall_subset_sphere
  by_cases hYsub : Subsingleton Y
  · have hME : T.normAttainmentSet ∩ E = E := Set.inter_eq_right.mpr fun x hx ↦
      (mem_normAttainmentSet_iff_mem_sphere T).mpr ⟨hE_sph hx, by simp [Subsingleton.elim T 0]⟩
    rw [hME, eq_top_iff]; intro x _
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hunit : (‖x‖⁻¹ : ℝ) • x ∈ convexHull ℝ E := by
        rw [hball_hull, mem_closedBall_zero_iff, norm_smul_of_nonneg (inv_nonneg.mpr hxn.le),
          inv_mul_cancel₀ hxn.ne']
      rw [show x = ‖x‖ • ((‖x‖⁻¹ : ℝ) • x) by rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]]
      exact Submodule.smul_mem _ _
        (convexHull_min Submodule.subset_span (Submodule.span ℝ E).convex hunit)
  have : Nontrivial Y := not_subsingleton_iff_nontrivial.mp hYsub
  have hT_norm : ‖T‖ = 1 := hT.norm_eq_one
  by_contra hne_top
  obtain ⟨f, hf_ne, hf_zero⟩ := exists_strongDual_ne_zero_vanishing_on hne_top
  obtain ⟨w, hw_ne⟩ := exists_ne (0 : Y)
  let E' : Set X := E \ T.normAttainmentSet
  have hE'_fin : E'.Finite := hE_fin.sdiff
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E', δ ≤ 1 - ‖T x‖ := by
    by_cases hE'_ne : hE'_fin.toFinset.Nonempty
    · refine ⟨hE'_fin.toFinset.inf' hE'_ne (fun x ↦ 1 - ‖T x‖),
        (Finset.lt_inf'_iff hE'_ne).mpr fun x hx ↦ ?_, fun x hx ↦
        Finset.inf'_le (fun x ↦ 1 - ‖T x‖) ((Set.Finite.mem_toFinset hE'_fin).mpr hx)⟩
      have hxE' : x ∈ E' := (Set.Finite.mem_toFinset hE'_fin).mp hx
      have hxs : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hE_sph hxE'.1)
      exact sub_pos.mpr (lt_of_le_of_ne (by simpa [hT_norm, hxs] using T.le_opNorm x) fun heq ↦
        hxE'.2 ((mem_normAttainmentSet_iff T).mpr ⟨hxs, heq.trans hT_norm.symm⟩))
    · exact ⟨1, zero_lt_one, fun x hx ↦
        (hE'_ne ⟨x, (Set.Finite.mem_toFinset hE'_fin).mpr hx⟩).elim⟩
  let denom : ℝ := ‖f‖ * ‖w‖ + 1; have hdenom_pos : 0 < denom := by positivity
  let ε : ℝ := δ / denom; have hε_pos : 0 < ε := div_pos hδ_pos hdenom_pos
  let P : X →L[ℝ] Y := f.smulRight w
  have hbound : ∀ s : ℝ, |s| = 1 → ‖T + (s * ε) • P‖ ≤ 1 := fun s hs ↦
    opNorm_le_one_of_convexHull hball_hull fun x hxE ↦ by
      have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hE_sph hxE)
      by_cases hxM : x ∈ T.normAttainmentSet
      · simpa [P, hf_zero x (Submodule.subset_span ⟨hxM, hxE⟩), hT_norm, hx_norm] using
          T.le_opNorm x
      · have hδx : δ ≤ 1 - ‖T x‖ := hδ_le x ⟨hxE, hxM⟩
        have hPx_le : ‖P x‖ ≤ denom := by
          have : ‖P x‖ ≤ ‖f‖ * ‖w‖ := by
            simpa [P, norm_smul, hx_norm] using
              mul_le_mul_of_nonneg_right (f.le_opNorm x) (norm_nonneg w)
          linarith
        calc ‖(T + (s * ε) • P) x‖ ≤ ‖T x‖ + ‖(s * ε) • P x‖ := norm_add_le _ _
          _ = ‖T x‖ + ε * ‖P x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_pos hε_pos]
          _ ≤ ‖T x‖ + ε * denom := by gcongr
          _ = ‖T x‖ + δ := by simp [ε, div_mul_cancel₀ _ hdenom_pos.ne']
          _ ≤ 1 := by linarith
  have hT₁_eq : T + (1 * ε) • P = T := ((isExtremeContraction_iff_midpoint T).mp hT).2
    (T + ((1 : ℝ) * ε) • P) (T + ((-1 : ℝ) * ε) • P)
    (hbound 1 (by norm_num)) (hbound (-1) (by norm_num)) (by module) |>.1
  have hP0 : P = 0 :=
    (smul_eq_zero.mp (by simpa using congr_arg (fun U ↦ U - T) hT₁_eq)).resolve_left hε_pos.ne'
  obtain ⟨x, hfx⟩ : ∃ x : X, f x ≠ 0 := by by_contra! hall; exact hf_ne (by ext x; exact hall x)
  exact hw_ne ((smul_eq_zero.mp (by simpa [P] using DFunLike.congr_fun hP0 x)).resolve_left hfx)

end SainRayPaul

/-! ### Kadison's finite-dimensional Hilbert isometry theorem -/

section KadisonHilbert

private lemma inner_sum_orthog {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (s : Finset ι) {f : ι → H}
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner 𝕜 (f i) (f j) = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  refine (RCLike.ofReal_inj (K := 𝕜)).mp ?_
  rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, sum_inner]; push_cast
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i (fun j hj hji ↦ horth i hi j hj hji.symm)
    (fun hni ↦ (hni hi).elim), inner_self_eq_norm_sq_to_K]

private lemma orthonormalBasis_norm_sq {𝕜 H : Type*} {n : ℕ} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (v : OrthonormalBasis (Fin n) 𝕜 H) (x : H) :
    ‖x‖ ^ 2 = ∑ j : Fin n, ‖inner 𝕜 (v j) x‖ ^ 2 := by
  conv_lhs => rw [← v.sum_repr' x]
  rw [inner_sum_orthog Finset.univ fun i _ j _ hij ↦ by
    rw [inner_smul_left, inner_smul_right, v.orthonormal.2 hij, mul_zero, mul_zero]]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, v.orthonormal.1 j, mul_one]

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [SMulCommClass 𝕜 ℝ H]
  [FiniteDimensional 𝕜 H]

private lemma kadison_basis_norm_eq_one {n : ℕ} {T : H →L[𝕜] H}
    (hT : T.IsExtremeContraction) (v : OrthonormalBasis (Fin n) 𝕜 H)
    (hTv_orth : ∀ i j : Fin n, i ≠ j → inner 𝕜 (T (v i)) (T (v j)) = 0) (i₀ : Fin n) :
    ‖T (v i₀)‖ = 1 := by
  classical
  have : CompleteSpace H := FiniteDimensional.completeSpace 𝕜 H
  have hTv_le : ∀ i : Fin n, ‖T (v i)‖ ≤ 1 := fun i ↦ by
    simpa [v.orthonormal.1 i] using (T.le_opNorm (v i)).trans
      (mul_le_mul_of_nonneg_right hT.norm_le_one (norm_nonneg (v i)))
  refine le_antisymm (hTv_le i₀) (not_lt.mp fun hlt ↦ ?_)
  let F : Finset H := (Finset.univ.erase i₀).image fun j ↦ T (v j)
  let W : Submodule 𝕜 H := Submodule.span 𝕜 (F : Set H)
  have hW_lt : Module.finrank 𝕜 W < n := by
    have h1 : Module.finrank 𝕜 W ≤ F.card := by simpa [W] using finrank_span_le_card (F : Set H)
    refine lt_of_le_of_lt (h1.trans Finset.card_image_le) ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_lt (Fin.pos_iff_nonempty.mpr ⟨i₀⟩) Nat.zero_lt_one
  have hW_orth_ne_bot : Wᗮ ≠ ⊥ := fun hbot ↦ by
    rw [Submodule.orthogonal_eq_bot_iff.mp hbot, finrank_top,
      Module.finrank_eq_card_basis v.toBasis, Fintype.card_fin] at hW_lt
    exact lt_irrefl n hW_lt
  obtain ⟨u₀, hu₀W, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth_ne_bot
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let u : H := ((‖u₀‖⁻¹ : ℝ) : 𝕜) • u₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hu₀_pos),
      inv_mul_cancel₀ hu₀_pos.ne']
  have hu_orth : ∀ j : Fin n, j ≠ i₀ → inner 𝕜 (T (v j)) u = 0 := fun j hj ↦
    Submodule.inner_right_of_mem_orthogonal (K := W) (Submodule.subset_span <| Finset.mem_coe.mpr <|
      Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
      (Wᗮ.smul_mem _ hu₀W)
  let δ : ℝ := 1 - ‖T (v i₀)‖; have hδ_pos : 0 < δ := sub_pos.mpr hlt
  let U : H →L[𝕜] H := (δ : 𝕜) • ((innerSL 𝕜 (v i₀)).smulRight u)
  have hpert_le : ∀ sgn : ℝ, |sgn| = 1 → ‖T + (sgn : 𝕜) • U‖ ≤ 1 := fun sgn hsgn ↦ by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]; let A := T + (sgn : 𝕜) • U; let c : Fin n → 𝕜 := fun j ↦ inner 𝕜 (v j) x
    have hcoeff : ∀ j : Fin n, A (v j) =
        if j = i₀ then T (v i₀) + ((sgn : 𝕜) * (δ : 𝕜)) • u else T (v j) := fun j ↦ by
      by_cases hji : j = i₀
      · subst hji; simp only [A, U, add_apply, smul_apply, smulRight_apply, innerSL_apply_apply,
          ↓reduceIte]
        rw [inner_self_eq_norm_sq_to_K, v.orthonormal.1 j, RCLike.ofReal_one, one_pow, one_smul,
          smul_smul]
      · simp only [A, U, add_apply, smul_apply, smulRight_apply, innerSL_apply_apply, hji,
          ↓reduceIte]
        rw [v.orthonormal.2 (Ne.symm hji), zero_smul, smul_zero, smul_zero, add_zero]
    have hx_exp : A x = ∑ j : Fin n, c j • A (v j) := by
      conv_lhs => rw [← v.sum_repr' x, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul A (c j) (v j)
    have horth_pert : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ∀ j ∈ (Finset.univ : Finset (Fin n)), i ≠ j →
          inner 𝕜 (c i • A (v i)) (c j • A (v j)) = 0 := fun i _ j _ hij ↦ by
      rw [inner_smul_left, inner_smul_right, hcoeff i, hcoeff j]
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀
      · exact (hij (hi.trans hj.symm)).elim
      · simp only [hi, ↓reduceIte, hj, inner_add_left, inner_smul_left]
        rw [hTv_orth i₀ j (Ne.symm hj), ← inner_conj_symm u (T (v j)), hu_orth j hj]; simp
      · simp only [hi, ↓reduceIte, hj, inner_add_right, inner_smul_right]
        rw [hTv_orth i i₀ hi, hu_orth i hi]; simp
      · simp only [hi, ↓reduceIte, hj, hTv_orth i j hij, mul_zero]
    have hvec_le : ∀ j : Fin n, ‖A (v j)‖ ≤ 1 := fun j ↦ by
      rw [hcoeff j]; split_ifs with hji
      · rw [← RCLike.ofReal_mul]
        have hterm : ‖((sgn * δ : ℝ) : 𝕜) • u‖ = δ := by
          rw [norm_smul, RCLike.norm_ofReal, abs_mul, hsgn, one_mul, abs_of_pos hδ_pos,
            hu_norm, mul_one]
        linarith [norm_add_le (T (v i₀)) (((sgn * δ : ℝ) : 𝕜) • u),
          show δ = 1 - ‖T (v i₀)‖ from rfl]
      · exact hTv_le j
    have hsq_le : ‖A x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hx_exp, inner_sum_orthog Finset.univ horth_pert, orthonormalBasis_norm_sq v x]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_smul, mul_pow]
      have hj1 : ‖A (v j)‖ ^ 2 ≤ 1 := by nlinarith [hvec_le j, norm_nonneg (A (v j))]
      calc ‖c j‖ ^ 2 * ‖A (v j)‖ ^ 2 ≤ ‖c j‖ ^ 2 * 1 := by gcongr
        _ = ‖inner 𝕜 (v j) x‖ ^ 2 := by simp [c]
    nlinarith [norm_nonneg (A x), norm_nonneg x]
  have hTU : T + U = T := ((isExtremeContraction_iff_midpoint T).mp hT).2 (T + U) (T - U)
    (by simpa using hpert_le 1 (by norm_num))
    (by simpa [sub_eq_add_neg] using hpert_le (-1) (by norm_num)) (by module) |>.1
  have hv_eq : (δ : 𝕜) • u = 0 := by
    have h := DFunLike.congr_fun (by simpa using congr_arg (fun A ↦ A - T) hTU : U = 0) (v i₀)
    simp only [U, smul_apply, smulRight_apply, innerSL_apply_apply, zero_apply] at h
    rwa [inner_self_eq_norm_sq_to_K, v.orthonormal.1 i₀, RCLike.ofReal_one, one_pow, one_smul] at h
  have hu0 : u = 0 := (smul_eq_zero.mp hv_eq).resolve_left (RCLike.ofReal_ne_zero.mpr hδ_pos.ne')
  rw [hu0, norm_zero] at hu_norm; norm_num at hu_norm

/-- **Kadison's finite-dimensional Hilbert isometry theorem**: on a finite-dimensional Hilbert space
over `ℝ` or `ℂ`, a continuous linear map is an extreme contraction if and only if it preserves the
norm of every vector. -/
theorem isExtremeContraction_iff_forall_norm_eq (T : H →L[𝕜] H) :
    T.IsExtremeContraction ↔ ∀ x : H, ‖T x‖ = ‖x‖ := by
  have : CompleteSpace H := FiniteDimensional.completeSpace 𝕜 H
  constructor
  · intro hT x
    let n : ℕ := Module.finrank 𝕜 H
    let S : H →ₗ[𝕜] H := (T.adjoint.comp T).toLinearMap
    have hS_symm : S.IsSymmetric := fun a b ↦ by
      simp only [S, coe_coe, comp_apply]
      rw [adjoint_inner_left, ← inner_conj_symm a (T.adjoint (T b)),
        adjoint_inner_left, inner_conj_symm]
    let v : OrthonormalBasis (Fin n) 𝕜 H := hS_symm.eigenvectorBasis rfl
    have hTv_orth : ∀ i j : Fin n, i ≠ j → inner 𝕜 (T (v i)) (T (v j)) = 0 := fun i j hij ↦ by
      rw [← adjoint_inner_left, ← comp_apply,
        show (T.adjoint.comp T) (v i) = (hS_symm.eigenvalues rfl i : 𝕜) • v i from
          hS_symm.apply_eigenvectorBasis rfl i,
        inner_smul_left, v.orthonormal.2 hij, mul_zero]
    have hTv_one := kadison_basis_norm_eq_one hT v hTv_orth
    have hTx_sq : ‖T x‖ ^ 2 = ∑ j : Fin n, ‖inner 𝕜 (v j) x‖ ^ 2 := by
      conv_lhs => rw [← v.sum_repr' x, map_sum]
      rw [show ∑ j : Fin n, T (inner 𝕜 (v j) x • v j) = ∑ j : Fin n, inner 𝕜 (v j) x • T (v j) from
          Finset.sum_congr rfl fun j _ ↦ map_smul T _ _,
        inner_sum_orthog Finset.univ fun i _ j _ hij ↦ by
          rw [inner_smul_left, inner_smul_right, hTv_orth i j hij, mul_zero, mul_zero]]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, hTv_one j, mul_one]
    nlinarith [hTx_sq.trans (orthonormalBasis_norm_sq v x).symm, norm_nonneg (T x), norm_nonneg x]
  · intro hiso
    rw [isExtremeContraction_iff_midpoint]
    refine ⟨opNorm_le_bound T zero_le_one fun x ↦ by rw [one_mul, hiso x],
      fun T₁ T₂ h₁ h₂ hmid ↦ ?_⟩
    have h12 : T₁ = T₂ := by
      ext x
      have hx := DFunLike.congr_fun hmid x; simp only [add_apply, smul_apply] at hx
      have hsum_norm : ‖T₁ x + T₂ x‖ = 2 * ‖x‖ := by
        rw [show T₁ x + T₂ x = (2 : ℝ) • T x by rw [← hx]; module,
          norm_smul_of_nonneg (by norm_num), hiso x]
      have hpara := parallelogram_law_with_norm (𝕜 := 𝕜) (T₁ x) (T₂ x)
      have h1x : ‖T₁ x‖ ≤ ‖x‖ := (T₁.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) h₁)
      have h2x : ‖T₂ x‖ ≤ ‖x‖ := (T₂.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) h₂)
      rw [hsum_norm] at hpara
      have hsq0 : ‖T₁ x - T₂ x‖ ^ 2 = 0 := by
        nlinarith [norm_nonneg (T₁ x), norm_nonneg (T₂ x), norm_nonneg (T₁ x - T₂ x)]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    have h1T : T₁ = T := by rw [← hmid, ← h12]; module
    exact ⟨h1T, h12.symm.trans h1T⟩

/-- **Kadison's finite-dimensional Hilbert isometry theorem (`Isometry` form)**: on a
finite-dimensional Hilbert space over `ℝ` or `ℂ`, a continuous linear map is an extreme contraction
if and only if it is an `Isometry`. -/
theorem isExtremeContraction_iff_isometry (T : H →L[𝕜] H) :
    T.IsExtremeContraction ↔ Isometry T := by
  rw [isExtremeContraction_iff_forall_norm_eq, AddMonoidHomClass.isometry_iff_norm]

end KadisonHilbert

/-! ### Signed permutation operators on $\ell_\infty^2(\mathbb{R})$ -/

section SignedPermFin2

/-- Signed coordinate-permutation operator on `Fin 2 → ℝ` ($\ell_\infty^2(\mathbb{R})$) determined
by a coordinate-swap flag `swap` and two row signs `s₀, s₁`. The eight triples `(swap, s₀, s₁)`
enumerate the eight rank-two extreme contractions. -/
def signedPermFin2CLM (swap s₀ s₁ : Bool) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    if i = 0 then
      (if s₀ then (1 : ℝ) else -1) • ContinuousLinearMap.proj (if swap then (1 : Fin 2) else 0)
    else
      (if s₁ then (1 : ℝ) else -1) • ContinuousLinearMap.proj (if swap then (0 : Fin 2) else 1)

/-- Definitional equality for `ContinuousLinearMap.signedPermFin2CLM`. -/
theorem signedPermFin2CLM_def (swap s₀ s₁ : Bool) :
    signedPermFin2CLM swap s₀ s₁ = ContinuousLinearMap.pi fun i ↦
      if i = 0 then
        (if s₀ then (1 : ℝ) else -1) • ContinuousLinearMap.proj (if swap then (1 : Fin 2) else 0)
      else
        (if s₁ then (1 : ℝ) else -1) • ContinuousLinearMap.proj (if swap then (0 : Fin 2) else 1) :=
  by rfl

@[simp, grind =]
theorem signedPermFin2CLM_apply (swap s₀ s₁ : Bool) (x : Fin 2 → ℝ) (i : Fin 2) :
    signedPermFin2CLM swap s₀ s₁ x i =
      if i = 0 then (if s₀ then (1 : ℝ) else -1) * x (if swap then 1 else 0)
      else (if s₁ then (1 : ℝ) else -1) * x (if swap then 0 else 1) := by
  rw [signedPermFin2CLM, pi_apply]; split_ifs <;> rfl

/-- Evaluating `signedPermFin2CLM` at `(false, true, true)` yields the identity operator on
`Fin 2 → ℝ`. -/
theorem signedPermFin2CLM_false_true_true :
    signedPermFin2CLM false true true = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
  ext x i; fin_cases i <;> simp

private def fin2Basis (k : Fin 2) : Fin 2 → ℝ := fun i ↦ if i = k then 1 else 0

/-- Distinct triples `(swap, s₀, s₁)` define distinct operators under `signedPermFin2CLM`. -/
theorem signedPermFin2CLM_injective :
    Function.Injective fun p : Bool × Bool × Bool ↦ signedPermFin2CLM p.1 p.2.1 p.2.2 := by
  intro ⟨b₁, s₁₀, s₁₁⟩ ⟨b₂, s₂₀, s₂₁⟩ heq
  have e00 := congr_fun (DFunLike.congr_fun heq (fin2Basis 0)) 0
  have e01 := congr_fun (DFunLike.congr_fun heq (fin2Basis 0)) 1
  have e10 := congr_fun (DFunLike.congr_fun heq (fin2Basis 1)) 0
  have e11 := congr_fun (DFunLike.congr_fun heq (fin2Basis 1)) 1
  simp only [signedPermFin2CLM_apply, fin2Basis] at e00 e01 e10 e11
  cases b₁ <;> cases b₂
  · rw [show s₁₀ = s₂₀ by cases s₁₀ <;> cases s₂₀ <;> first | rfl | norm_num at e00,
      show s₁₁ = s₂₁ by cases s₁₁ <;> cases s₂₁ <;> first | rfl | norm_num at e11]
  · cases s₁₀ <;> norm_num at e00
  · cases s₂₀ <;> norm_num at e00
  · rw [show s₁₀ = s₂₀ by cases s₁₀ <;> cases s₂₀ <;> first | rfl | norm_num at e10,
      show s₁₁ = s₂₁ by cases s₁₁ <;> cases s₂₁ <;> first | rfl | norm_num at e01]

private lemma norm_fin2_eq_max (y : Fin 2 → ℝ) : ‖y‖ = max |y 0| |y 1| := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))).mpr fun i ↦ ?_
    fin_cases i <;> simp [Real.norm_eq_abs]
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm y 1

/-- Every `signedPermFin2CLM` is a linear isometry on `Fin 2 → ℝ`. -/
theorem signedPermFin2CLM_norm_map (swap s₀ s₁ : Bool) (x : Fin 2 → ℝ) :
    ‖signedPermFin2CLM swap s₀ s₁ x‖ = ‖x‖ := by
  rw [norm_fin2_eq_max, norm_fin2_eq_max]; cases swap <;> cases s₀ <;> cases s₁ <;> simp [max_comm]

private lemma fin2_apply_decomp (T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (x : Fin 2 → ℝ) (i : Fin 2) :
    T x i = T (fin2Basis 0) i * x 0 + T (fin2Basis 1) i * x 1 := by
  have hx : x = x 0 • fin2Basis 0 + x 1 • fin2Basis 1 := by ext k; fin_cases k <;> simp [fin2Basis]
  conv_lhs => rw [hx]
  simp [map_add, map_smul, mul_comm]

private lemma fin2_opNorm_le_one_iff (T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
    ‖T‖ ≤ 1 ↔ ∀ i : Fin 2, |T (fin2Basis 0) i| + |T (fin2Basis 1) i| ≤ 1 := by
  constructor
  · intro hT i
    have hmul : ∀ t : ℝ, t * (if 0 ≤ t then (1 : ℝ) else -1) = |t| := fun t ↦ by
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
    let u : Fin 2 → ℝ := fun k ↦ if 0 ≤ T (fin2Basis k) i then 1 else -1
    have hu_norm : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
      dsimp [u]; split_ifs <;> norm_num
    have hTu : |T u i| ≤ 1 :=
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (T u) i : |T u i| ≤ ‖T u‖).trans <|
        (T.le_opNorm u).trans <| (mul_le_mul hT hu_norm (norm_nonneg u) zero_le_one).trans
          (by norm_num)
    rw [fin2_apply_decomp, hmul, hmul, abs_of_nonneg (by positivity)] at hTu; exact hTu
  · intro hrows
    refine opNorm_le_bound T zero_le_one fun x ↦ ?_
    rw [one_mul]; refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, fin2_apply_decomp]
    have htri := abs_add_le (T (fin2Basis 0) i * x 0) (T (fin2Basis 1) i * x 1)
    rw [abs_mul, abs_mul] at htri
    nlinarith [hrows i, abs_nonneg (T (fin2Basis 0) i), abs_nonneg (T (fin2Basis 1) i),
      show |x 0| ≤ ‖x‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0,
      show |x 1| ≤ ‖x‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1, norm_nonneg x]

private def fin2OfRows (r : Fin 2 → ℝ × ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    (r i).1 • ContinuousLinearMap.proj 0 + (r i).2 • ContinuousLinearMap.proj 1

private lemma fin2OfRows_basis (r : Fin 2 → ℝ × ℝ) (i : Fin 2) :
    fin2OfRows r (fin2Basis 0) i = (r i).1 ∧ fin2OfRows r (fin2Basis 1) i = (r i).2 := by
  simp [fin2OfRows, fin2Basis]

private lemma l1_extreme_pair_eq {a b a₁ b₁ a₂ b₂ : ℝ}
    (h1 : |a₁| + |b₁| ≤ 1) (h2 : |a₂| + |b₂| ≤ 1)
    (hma : (1 / 2 : ℝ) * a₁ + (1 / 2 : ℝ) * a₂ = a)
    (hmb : (1 / 2 : ℝ) * b₁ + (1 / 2 : ℝ) * b₂ = b)
    (hex : (|a| = 1 ∧ b = 0) ∨ (a = 0 ∧ |b| = 1)) :
    a₁ = a ∧ b₁ = b ∧ a₂ = a ∧ b₂ = b := by
  have h1d : ∀ x x₁ y₁ x₂ y₂ : ℝ, |x₁| + |y₁| ≤ 1 → |x₂| + |y₂| ≤ 1 →
      (1 / 2 : ℝ) * x₁ + (1 / 2 : ℝ) * x₂ = x → |x| = 1 →
      x₁ = x ∧ y₁ = 0 ∧ x₂ = x ∧ y₂ = 0 := fun x x₁ y₁ x₂ y₂ k1 k2 km hx ↦ by
    rcases (abs_eq zero_le_one).mp hx with rfl | rfl
    · have e₁ : x₁ = 1 := by linarith [le_abs_self x₁, le_abs_self x₂, abs_nonneg y₁, abs_nonneg y₂]
      have e₂ : x₂ = 1 := by linarith
      simp [e₁, e₂] at k1 k2; exact ⟨e₁, by linarith, e₂, by linarith⟩
    · have e₁ : x₁ = -1 := by linarith [neg_abs_le x₁, neg_abs_le x₂, abs_nonneg y₁, abs_nonneg y₂]
      have e₂ : x₂ = -1 := by linarith
      simp [e₁, e₂] at k1 k2; exact ⟨e₁, by linarith, e₂, by linarith⟩
  rcases hex with ⟨ha, rfl⟩ | ⟨rfl, hb⟩
  · exact h1d a a₁ b₁ a₂ b₂ h1 h2 hma ha
  · obtain ⟨hb1, ha1, hb2, ha2⟩ := h1d b b₁ a₁ b₂ a₂ (by linarith) (by linarith) hmb hb
    exact ⟨ha1, hb1, ha2, hb2⟩

private lemma row_extreme_of_midpoint {a b : ℝ} (hle : |a| + |b| ≤ 1)
    (hmid : ∀ u₁ v₁ u₂ v₂ : ℝ, |u₁| + |v₁| ≤ 1 → |u₂| + |v₂| ≤ 1 →
      (1 / 2 : ℝ) * u₁ + (1 / 2 : ℝ) * u₂ = a →
      (1 / 2 : ℝ) * v₁ + (1 / 2 : ℝ) * v₂ = b → u₁ = a ∧ v₁ = b) :
    (|a| = 1 ∧ b = 0) ∨ (a = 0 ∧ |b| = 1) := by
  have hsum : |a| + |b| = 1 := le_antisymm hle <| not_lt.mp fun hlt ↦ by
    let δ : ℝ := 1 - (|a| + |b|); have hδ : 0 < δ := sub_pos.mpr hlt
    have h2 : |a - δ| ≤ |a| + δ := by
      simpa [sub_eq_add_neg, abs_neg, abs_of_pos hδ] using abs_add_le a (-δ)
    linarith [(hmid (a + δ) b (a - δ) b
      (by linarith [abs_add_le a δ, abs_of_pos hδ]) (by linarith) (by ring) (by ring)).1]
  have hzero : a = 0 ∨ b = 0 := by
    by_contra hne; push Not at hne
    let δ : ℝ := min |a| |b|; have hδ : 0 < δ := lt_min (abs_pos.mpr hne.1) (abs_pos.mpr hne.2)
    have hstep : ∀ x : ℝ, δ ≤ |x| →
        let s : ℝ := if 0 ≤ x then 1 else -1
        |x + δ * s| = |x| + δ ∧ |x - δ * s| = |x| - δ := fun x hx ↦ by
      dsimp only; split_ifs with h
      · rw [abs_of_nonneg h] at hx ⊢
        exact ⟨by rw [mul_one, abs_of_nonneg (by linarith)],
          by rw [mul_one, abs_of_nonneg (by linarith)]⟩
      · rw [abs_of_neg (lt_of_not_ge h)] at hx ⊢
        exact ⟨by rw [mul_neg_one, abs_of_neg (by linarith)]; ring,
          by rw [mul_neg_one, sub_neg_eq_add, abs_of_nonpos (by linarith)]; ring⟩
    let sa : ℝ := if 0 ≤ a then 1 else -1; let sb : ℝ := if 0 ≤ b then 1 else -1
    have hsa := hstep a (min_le_left _ _); have hsb := hstep b (min_le_right _ _)
    have heq := (hmid (a + δ * sa) (b - δ * sb) (a - δ * sa) (b + δ * sb)
      (by linarith [hsa.1, hsb.2]) (by linarith [hsa.2, hsb.1]) (by ring) (by ring)).1
    exact (show sa ≠ 0 by dsimp [sa]; split_ifs <;> norm_num)
      ((mul_eq_zero.mp (by linarith : δ * sa = 0)).resolve_left hδ.ne')
  rcases hzero with rfl | rfl
  · exact Or.inr ⟨rfl, by simpa using hsum⟩
  · exact Or.inl ⟨by simpa using hsum, rfl⟩

/-- Classification of all $16$ extreme contractions on $\ell_\infty^2(\mathbb{R})$: a continuous
linear map $T : (\mathrm{Fin}\;2 \to \mathbb{R}) \to (\mathrm{Fin}\;2 \to \mathbb{R})$ is an extreme
contraction if and only if each output coordinate equals $\pm x_j$ for some coordinate index
$j \in \mathrm{Fin}\;2$. -/
theorem isExtremeContraction_fin2_iff (T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
    T.IsExtremeContraction ↔
      ∀ i : Fin 2, ∃ (j : Fin 2) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ ∀ x, T x i = ε * x j := by
  have hrow_iff : ∀ i : Fin 2,
      ((|T (fin2Basis 0) i| = 1 ∧ T (fin2Basis 1) i = 0) ∨
        (T (fin2Basis 0) i = 0 ∧ |T (fin2Basis 1) i| = 1)) ↔
      ∃ (j : Fin 2) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ ∀ x, T x i = ε * x j := fun i ↦ by
    refine ⟨?_, fun ⟨j, ε, hε, hT⟩ ↦ ?_⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨0, T (fin2Basis 0) i, (abs_eq zero_le_one).mp h0,
          fun x ↦ by rw [fin2_apply_decomp, h1, zero_mul, add_zero]⟩
      · exact ⟨1, T (fin2Basis 1) i, (abs_eq zero_le_one).mp h1,
          fun x ↦ by rw [fin2_apply_decomp, h0, zero_mul, zero_add]⟩
    · have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
      fin_cases j
      · exact Or.inl ⟨by simpa [hT (fin2Basis 0), fin2Basis] using hε_abs,
          by simp [hT (fin2Basis 1), fin2Basis]⟩
      · exact Or.inr ⟨by simp [hT (fin2Basis 0), fin2Basis],
          by simpa [hT (fin2Basis 1), fin2Basis] using hε_abs⟩
  simp_rw [← hrow_iff]; rw [isExtremeContraction_iff_midpoint]
  constructor
  · rintro ⟨hTle, hmid⟩ i
    have hrows := (fin2_opNorm_le_one_iff T).mp hTle
    refine row_extreme_of_midpoint (hrows i) fun u₁ v₁ u₂ v₂ h1 h2 hma hmb ↦ ?_
    let mkR : ℝ → ℝ → Fin 2 → ℝ × ℝ := fun u v k ↦
      if k = i then (u, v) else (T (fin2Basis 0) k, T (fin2Basis 1) k)
    have hle_mk : ∀ u v : ℝ, |u| + |v| ≤ 1 → ‖fin2OfRows (mkR u v)‖ ≤ 1 := fun u v huv ↦
      (fin2_opNorm_le_one_iff _).mpr fun k ↦ by
        rw [(fin2OfRows_basis _ k).1, (fin2OfRows_basis _ k).2]
        dsimp [mkR]; split_ifs <;> [exact huv; exact hrows k]
    have hm : (1 / 2 : ℝ) • fin2OfRows (mkR u₁ v₁) + (1 / 2 : ℝ) • fin2OfRows (mkR u₂ v₂) = T := by
      ext x k
      change (1 / 2 : ℝ) * (fin2OfRows (mkR u₁ v₁) x k) +
        (1 / 2 : ℝ) * (fin2OfRows (mkR u₂ v₂) x k) = T x k
      simp only [fin2OfRows, pi_apply, add_apply, smul_apply, proj_apply, smul_eq_mul]
      rw [fin2_apply_decomp T x k]; dsimp [mkR]; split_ifs with hki
      · subst hki; rw [← hma, ← hmb]; ring
      · ring
    have heq := (hmid _ _ (hle_mk u₁ v₁ h1) (hle_mk u₂ v₂ h2) hm).1
    simpa [fin2OfRows_basis, mkR] using And.intro
      (congr_fun (DFunLike.congr_fun heq (fin2Basis 0)) i)
      (congr_fun (DFunLike.congr_fun heq (fin2Basis 1)) i)
  · intro hex
    refine ⟨(fin2_opNorm_le_one_iff T).mpr fun i ↦ by
        rcases hex i with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1], fun T₁ T₂ h₁ h₂ hm ↦ ?_⟩
    have hpair : ∀ i : Fin 2,
        T₁ (fin2Basis 0) i = T (fin2Basis 0) i ∧ T₁ (fin2Basis 1) i = T (fin2Basis 1) i ∧
        T₂ (fin2Basis 0) i = T (fin2Basis 0) i ∧ T₂ (fin2Basis 1) i = T (fin2Basis 1) i :=
      fun i ↦ l1_extreme_pair_eq
        ((fin2_opNorm_le_one_iff T₁).mp h₁ i) ((fin2_opNorm_le_one_iff T₂).mp h₂ i)
        (by simpa [add_apply, smul_apply] using congr_fun (DFunLike.congr_fun hm (fin2Basis 0)) i)
        (by simpa [add_apply, smul_apply] using congr_fun (DFunLike.congr_fun hm (fin2Basis 1)) i)
        (hex i)
    exact ⟨by ext x i; rw [fin2_apply_decomp T₁, fin2_apply_decomp T, (hpair i).1, (hpair i).2.1],
      by ext x i; rw [fin2_apply_decomp T₂, fin2_apply_decomp T, (hpair i).2.2.1, (hpair i).2.2.2]⟩

/-- Every `signedPermFin2CLM` is an extreme contraction on `Fin 2 → ℝ`. -/
theorem signedPermFin2CLM_isExtremeContraction (swap s₀ s₁ : Bool) :
    (signedPermFin2CLM swap s₀ s₁).IsExtremeContraction := by
  rw [isExtremeContraction_fin2_iff]; intro i; fin_cases i
  · exact ⟨if swap then 1 else 0, if s₀ then 1 else -1, by cases s₀ <;> simp, fun x ↦ by simp⟩
  · exact ⟨if swap then 0 else 1, if s₁ then 1 else -1, by cases s₁ <;> simp, fun x ↦ by simp⟩

/-- Every `signedPermFin2CLM` has range of dimension `2`. -/
theorem signedPermFin2CLM_finrank_range (swap s₀ s₁ : Bool) :
    Module.finrank ℝ (LinearMap.range (signedPermFin2CLM swap s₀ s₁).toLinearMap) = 2 := by
  have hker : LinearMap.ker (signedPermFin2CLM swap s₀ s₁).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun x hx ↦ by
      have hnorm := signedPermFin2CLM_norm_map swap s₀ s₁ x
      rw [coe_coe] at hx; rw [hx, norm_zero] at hnorm; exact norm_eq_zero.mp hnorm.symm
  have hadd := (signedPermFin2CLM swap s₀ s₁).toLinearMap.finrank_range_add_finrank_ker
  rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hadd; exact hadd

/-- Classification of rank-two extreme contractions on $\ell_\infty^2(\mathbb{R})$: a continuous
linear map $T : (\mathrm{Fin}\;2 \to \mathbb{R}) \to (\mathrm{Fin}\;2 \to \mathbb{R})$ is an extreme
contraction of rank $2$ if and only if it is one of the eight signed coordinate-permutation
operators `signedPermFin2CLM swap s₀ s₁`. -/
theorem isExtremeContraction_and_finrank_range_eq_two_fin2_iff
    (T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
    (T.IsExtremeContraction ∧ Module.finrank ℝ (LinearMap.range T.toLinearMap) = 2) ↔
      ∃ swap s₀ s₁ : Bool, T = signedPermFin2CLM swap s₀ s₁ := by
  have hneg_ne : (-1 : ℝ) ≠ 1 := by norm_num
  refine ⟨fun ⟨hT_ext, hT_rk⟩ ↦ ?_, ?_⟩
  · have hker0 : Module.finrank ℝ (LinearMap.ker T.toLinearMap) = 0 := by
      have := T.toLinearMap.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun] at this; omega
    have hT_inj : Function.Injective T :=
      LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
    obtain ⟨j₀, ε₀, hε₀, hr₀⟩ := (isExtremeContraction_fin2_iff T).mp hT_ext 0
    obtain ⟨j₁, ε₁, hε₁, hr₁⟩ := (isExtremeContraction_fin2_iff T).mp hT_ext 1
    have hne : j₀ ≠ j₁ := fun heq ↦ by
      subst heq; let k : Fin 2 := 1 - j₀
      have hkj : k ≠ j₀ := by fin_cases j₀ <;> decide
      have h0 : T (fin2Basis k) = T 0 := by
        rw [map_zero]; ext i; fin_cases i <;> simp [hr₀, hr₁, fin2Basis, hkj.symm]
      have := congr_fun (hT_inj h0) k; norm_num [fin2Basis] at this
    refine ⟨j₀ = 1, decide (ε₀ = 1), decide (ε₁ = 1), ?_⟩
    fin_cases j₀ <;> fin_cases j₁
    · exact (hne rfl).elim
    · ext x i; fin_cases i <;> [rcases hε₀ with rfl | rfl <;> simp [hr₀, hneg_ne];
        rcases hε₁ with rfl | rfl <;> simp [hr₁, hneg_ne]]
    · ext x i; fin_cases i <;> [rcases hε₀ with rfl | rfl <;> simp [hr₀, hneg_ne];
        rcases hε₁ with rfl | rfl <;> simp [hr₁, hneg_ne]]
    · exact (hne rfl).elim
  · rintro ⟨swap, s₀, s₁, rfl⟩
    exact ⟨signedPermFin2CLM_isExtremeContraction swap s₀ s₁,
      signedPermFin2CLM_finrank_range swap s₀ s₁⟩

/-- There are exactly eight extreme contractions of rank `2` on $\ell_\infty^2(\mathbb{R})$. -/
theorem natCard_extremeContractions_rank_two_fin2 :
    Nat.card {T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) |
      T.IsExtremeContraction ∧ Module.finrank ℝ (LinearMap.range T.toLinearMap) = 2} = 8 := by
  let f : Bool × Bool × Bool → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    fun p ↦ signedPermFin2CLM p.1 p.2.1 p.2.2
  have hrange : Set.range f = {T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) |
      T.IsExtremeContraction ∧ Module.finrank ℝ (LinearMap.range T.toLinearMap) = 2} := by
    ext T
    simp only [Set.mem_range, Set.mem_ofPred_eq,
      isExtremeContraction_and_finrank_range_eq_two_fin2_iff, f]
    exact ⟨fun ⟨⟨a, b, c⟩, h⟩ ↦ ⟨a, b, c, h.symm⟩, fun ⟨a, b, c, h⟩ ↦ ⟨⟨a, b, c⟩, h.symm⟩⟩
  rw [← hrange, ← Nat.card_congr (Equiv.ofInjective f signedPermFin2CLM_injective)]; simp

end SignedPermFin2

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive witness for `IsExtremeContraction` on `Fin 2 → ℝ`: the identity operator is an
extreme contraction. -/
theorem isExtremeContraction_id_fin2 :
    (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).IsExtremeContraction := by
  rw [← signedPermFin2CLM_false_true_true]; exact signedPermFin2CLM_isExtremeContraction _ _ _

/-- Negative witness for `IsExtremeContraction` on `Fin 2 → ℝ`: the zero operator is not an
extreme contraction. -/
theorem not_isExtremeContraction_zero_fin2 :
    ¬ (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)).IsExtremeContraction := fun h ↦ by
  have h1 : ‖(0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))‖ = 1 := h.norm_eq_one; simp at h1

/-- Positive witness for `normAttainmentSet`: the all-ones vector attains the norm of the identity
operator on `Fin 2 → ℝ`. -/
theorem ones_mem_normAttainmentSet_id_fin2 :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).normAttainmentSet := by
  have h1 : ‖(fun _ : Fin 2 ↦ (1 : ℝ))‖ = 1 := by rw [norm_fin2_eq_max]; norm_num
  simp [h1]

/-- Negative witness for `normAttainmentSet`: the zero vector does not belong to the norm-attainment
set of the identity operator on `Fin 2 → ℝ`. -/
theorem zero_notMem_normAttainmentSet_id_fin2 :
    (0 : Fin 2 → ℝ) ∉ (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).normAttainmentSet := by simp

/-- Proper-subset witness for `normAttainmentSet`: the second standard basis vector lies on the
unit sphere of `Fin 2 → ℝ` yet does not belong to the norm-attainment set of the first coordinate
projection. -/
theorem e1_notMem_normAttainmentSet_proj_zero_fin2 :
    (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0) ∈ Metric.sphere (0 : Fin 2 → ℝ) 1 ∧
      (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0) ∉
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).normAttainmentSet := by
  have he1 : ‖(fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0)‖ = 1 := by
    rw [norm_fin2_eq_max]; norm_num
  have hproj : ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2))‖ = 1 :=
    le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ by simpa using norm_le_pi_norm x 0) <| by
      have he0 : ‖fin2Basis 0‖ = 1 := by rw [norm_fin2_eq_max]; simp [fin2Basis]
      simpa [he0, fin2Basis] using
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).le_opNorm
          (fin2Basis 0)
  exact ⟨by rw [mem_sphere_zero_iff_norm]; exact he1, by simp [hproj]⟩

end Witnesses

end ContinuousLinearMap
