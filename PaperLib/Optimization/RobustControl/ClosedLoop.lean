module

public import PaperLib.Optimization.RobustControl.InfiniteDimLTI
public import TauCeti.LinearAlgebra.LinearPMap.RestrictScalars

import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Infinite-Dimensional Closed-Loop Feedback Realizations and Semigroup Exponential Stability

Functional-analytic infrastructure for closed-loop feedback interconnections of infinite-dimensional
state-space LTI realizations (`StateSpaceLTI`) and generalized four-block plants
(`GeneralizedPlant`) on `TauCeti.Semigroups.StronglyContinuousSemigroup`:

1. **Product C₀-semigroups** (`prodSemigroup`): diagonal action `t ↦ (S₁ t).prodMap (S₂ t)` on
   `X₁ × X₂`, product generator domain `S₁.domain.prod S₂.domain` and coordinatewise generator
   action, growth-bound inheritance `(max ω₁ ω₂, max M₁ M₂)`, and `isExpStable_prodSemigroup_iff`.
2. **Closed-loop state-space realizations and LFT compatibility** (`closedLoopCoupling`,
   `openLoopDiagOp`, `closedLoopGenerator`, `GeneralizedPlant.closedLoopLTI`,
   `IsClosedLoopExpStable`, `staticStateSpaceLTI`): well-posed feedback elimination, scalar
   restriction compatibility with `+ᵥ`, Laplace/lower-LFT transfer-function identity
   `GeneralizedPlant.closedLoopLTI_transferFun_eq_lowerLFT`, internal semigroup exponential
   stability, and static-feedback reduction `isClosedLoopExpStable_staticStateSpaceLTI_iff`.
3. **Bounded-perturbation closed-loop stability and infinite-dimensional stabilization witnesses**
   (`isClosedLoopExpStable_of_growthBound`, `not_isClosedLoopExpStable_zero_feedback`,
   `isClosedLoopExpStable_neg_smul_feedback`, `closedLoop_stabilization_witness`): Dyson–Phillips
   small-coupling certificate and open-loop-unstable vs proportional-feedback-stabilized witnesses
   on every nontrivial complex Banach space.

## Main declarations

- `prodSemigroup`, `prodSemigroup_domain`, `prodSemigroup_generator_apply`,
  `prodSemigroup_hasGrowthBound`, `isExpStable_prodSemigroup_iff`.
- `GeneralizedPlant.transferP11`, `GeneralizedPlant.transferP12`, `GeneralizedPlant.transferP21`,
  `GeneralizedPlant.transferP22`, `GeneralizedPlant.plantP22_transferFun`.
- `closedLoopMeasMap`, `closedLoopCtrlMap`, `closedLoopCoupling`, `openLoopDiagOp`,
  `closedLoopGenerator`, `closedLoopGenerator_restrictScalars`, `GeneralizedPlant.closedLoopLTI`,
  `GeneralizedPlant.closedLoopLTI_transferFun_eq_lowerLFT`.
- `IsClosedLoopExpStable`, `GeneralizedPlant.IsClosedLoopExpStable`, `staticStateSpaceLTI`,
  `staticClosedLoopCoupling`, `staticClosedLoopGenerator`,
  `isClosedLoopExpStable_staticStateSpaceLTI_iff`.
- `isClosedLoopExpStable_of_growthBound`, `not_isClosedLoopExpStable_zero_feedback`,
  `isClosedLoopExpStable_neg_smul_feedback`, `closedLoop_stabilization_witness`.
-/

@[expose] public section

noncomputable section

open scoped Topology NNReal
open TauCeti.Semigroups (StronglyContinuousSemigroup)

namespace RobustControl

/-! ## Section 1: Product of Strongly Continuous Semigroups -/

section ProductSemigroup

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]

/-- Product C₀-semigroup on `X₁ × X₂` acting coordinatewise by `t ↦ (S₁ t).prodMap (S₂ t)`. -/
def prodSemigroup (S₁ : StronglyContinuousSemigroup X₁)
    (S₂ : StronglyContinuousSemigroup X₂) : StronglyContinuousSemigroup (X₁ × X₂) where
  toFun t := (S₁ t).prodMap (S₂ t)
  map_zero' := by ext x <;> simp
  map_add' s t := by ext x <;> simp [S₁.map_add, S₂.map_add]
  continuousAt_zero' x := (S₁.continuousAt_zero x.1).prodMk_nhds (S₂.continuousAt_zero x.2)

@[simp, grind =] theorem prodSemigroup_apply (S₁ : StronglyContinuousSemigroup X₁)
    (S₂ : StronglyContinuousSemigroup X₂) (t : ℝ≥0) :
    prodSemigroup S₁ S₂ t = (S₁ t).prodMap (S₂ t) := rfl

@[simp, grind =] theorem prodSemigroup_realOperator (S₁ : StronglyContinuousSemigroup X₁)
    (S₂ : StronglyContinuousSemigroup X₂) (t : ℝ) :
    (prodSemigroup S₁ S₂).realOperator t = (S₁.realOperator t).prodMap (S₂.realOperator t) := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def,
    StronglyContinuousSemigroup.realOperator_def, prodSemigroup_apply]

private theorem prodSemigroup_genQuot_eq (S₁ : StronglyContinuousSemigroup X₁)
    (S₂ : StronglyContinuousSemigroup X₂) (t : ℝ) (x : X₁ × X₂) :
    (1 / t) • ((prodSemigroup S₁ S₂).realOperator t x - x) =
      ((1 / t) • (S₁.realOperator t x.1 - x.1), (1 / t) • (S₂.realOperator t x.2 - x.2)) := by
  rw [prodSemigroup_realOperator]; rfl

/-- Membership in the generator domain of `prodSemigroup S₁ S₂` is coordinatewise. -/
@[grind =] theorem mem_prodSemigroup_domain_iff (S₁ : StronglyContinuousSemigroup X₁)
    (S₂ : StronglyContinuousSemigroup X₂) (x : X₁ × X₂) :
    x ∈ (prodSemigroup S₁ S₂).domain ↔ x.1 ∈ S₁.domain ∧ x.2 ∈ S₂.domain := by
  rw [(prodSemigroup S₁ S₂).mem_domain_iff_tendsto, S₁.mem_domain_iff_tendsto,
    S₂.mem_domain_iff_tendsto]
  simp only [prodSemigroup_genQuot_eq]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ ↦ ⟨(y₁, y₂), hy₁.prodMk_nhds hy₂⟩⟩
  rw [Prod.tendsto_iff] at hy; exact ⟨⟨y.1, hy.1⟩, ⟨y.2, hy.2⟩⟩

/-- The generator domain of `prodSemigroup S₁ S₂` is `S₁.domain.prod S₂.domain`. -/
@[simp, grind =] theorem prodSemigroup_domain (S₁ : StronglyContinuousSemigroup X₁)
    (S₂ : StronglyContinuousSemigroup X₂) :
    (prodSemigroup S₁ S₂).domain = S₁.domain.prod S₂.domain := by
  ext x; exact mem_prodSemigroup_domain_iff S₁ S₂ x

/-- Coordinatewise action of `(prodSemigroup S₁ S₂).generator` on `S₁.domain.prod S₂.domain`. -/
theorem prodSemigroup_generator_apply (S₁ : StronglyContinuousSemigroup X₁)
    (S₂ : StronglyContinuousSemigroup X₂) {x : X₁ × X₂}
    (hx₁ : x.1 ∈ S₁.domain) (hx₂ : x.2 ∈ S₂.domain) :
    (prodSemigroup S₁ S₂).generator ⟨x, by
      rw [(prodSemigroup S₁ S₂).generator_domain, mem_prodSemigroup_domain_iff]
      exact ⟨hx₁, hx₂⟩⟩ =
      (S₁.generator ⟨x.1, by rwa [S₁.generator_domain]⟩,
        S₂.generator ⟨x.2, by rwa [S₂.generator_domain]⟩) := by
  apply (prodSemigroup S₁ S₂).generator_eq_of_tendsto
    ((mem_prodSemigroup_domain_iff S₁ S₂ x).mpr ⟨hx₁, hx₂⟩)
  simp only [prodSemigroup_genQuot_eq]
  exact (S₁.generator_tendsto ⟨x.1, hx₁⟩).prodMk_nhds (S₂.generator_tendsto ⟨x.2, hx₂⟩)

@[simp, grind =] theorem prodSemigroup_generator_apply_coe (S₁ : StronglyContinuousSemigroup X₁)
    (S₂ : StronglyContinuousSemigroup X₂) (x : (prodSemigroup S₁ S₂).generator.domain) :
    (prodSemigroup S₁ S₂).generator x =
      (S₁.generator ⟨x.1.1, by
        rw [S₁.generator_domain]
        exact ((mem_prodSemigroup_domain_iff S₁ S₂ x.1).mp
          (by rw [← (prodSemigroup S₁ S₂).generator_domain]; exact x.2)).1⟩,
       S₂.generator ⟨x.1.2, by
        rw [S₂.generator_domain]
        exact ((mem_prodSemigroup_domain_iff S₁ S₂ x.1).mp
          (by rw [← (prodSemigroup S₁ S₂).generator_domain]; exact x.2)).2⟩) := by
  have hx : x.1 ∈ (prodSemigroup S₁ S₂).domain := by
    rw [← (prodSemigroup S₁ S₂).generator_domain]; exact x.2
  obtain ⟨hx₁, hx₂⟩ := (mem_prodSemigroup_domain_iff S₁ S₂ x.1).mp hx
  exact prodSemigroup_generator_apply S₁ S₂ hx₁ hx₂

private theorem norm_prodMap_le (T₁ : X₁ →L[ℝ] X₁) (T₂ : X₂ →L[ℝ] X₂) :
    ‖T₁.prodMap T₂‖ ≤ max ‖T₁‖ ‖T₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg T₁)) fun x ↦ ?_
  rw [Prod.norm_def]
  exact max_le
    ((T₁.le_opNorm x.1).trans <| mul_le_mul (le_max_left _ _) (norm_fst_le x) (norm_nonneg _)
      (le_max_of_le_left (norm_nonneg T₁)))
    ((T₂.le_opNorm x.2).trans <| mul_le_mul (le_max_right _ _) (norm_snd_le x) (norm_nonneg _)
      (le_max_of_le_left (norm_nonneg T₁)))

private theorem le_norm_prodMap_left (T₁ : X₁ →L[ℝ] X₁) (T₂ : X₂ →L[ℝ] X₂) :
    ‖T₁‖ ≤ ‖T₁.prodMap T₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x₁ ↦ ?_
  simpa [Prod.norm_def] using
    (le_max_left ‖T₁ x₁‖ ‖T₂ 0‖).trans ((T₁.prodMap T₂).le_opNorm (x₁, (0 : X₂)))

private theorem le_norm_prodMap_right (T₁ : X₁ →L[ℝ] X₁) (T₂ : X₂ →L[ℝ] X₂) :
    ‖T₂‖ ≤ ‖T₁.prodMap T₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x₂ ↦ ?_
  simpa [Prod.norm_def] using
    (le_max_right ‖T₁ 0‖ ‖T₂ x₂‖).trans ((T₁.prodMap T₂).le_opNorm ((0 : X₁), x₂))

/-- Growth-bound inheritance for `prodSemigroup`: growth bounds `(ω₁, M₁)` and `(ω₂, M₂)` yield
`(max ω₁ ω₂, max M₁ M₂)` on `X₁ × X₂`. -/
theorem prodSemigroup_hasGrowthBound {S₁ : StronglyContinuousSemigroup X₁}
    {S₂ : StronglyContinuousSemigroup X₂} {ω₁ M₁ ω₂ M₂ : ℝ}
    (h₁ : S₁.HasGrowthBound ω₁ M₁) (h₂ : S₂.HasGrowthBound ω₂ M₂) :
    (prodSemigroup S₁ S₂).HasGrowthBound (max ω₁ ω₂) (max M₁ M₂) := by
  have h₁' := h₁.mono (le_max_left ω₁ ω₂) (le_max_left M₁ M₂)
  have h₂' := h₂.mono (le_max_right ω₁ ω₂) (le_max_right M₁ M₂)
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound h₁'.one_le fun t ht ↦ ?_
  rw [prodSemigroup_realOperator]
  exact (norm_prodMap_le _ _).trans (max_le (h₁'.bound t ht) (h₂'.bound t ht))

/-- Exponential stability of a product C₀-semigroup is equivalent to exponential stability of both
factors. -/
@[grind =] theorem isExpStable_prodSemigroup_iff (S₁ : StronglyContinuousSemigroup X₁)
    (S₂ : StronglyContinuousSemigroup X₂) :
    IsExpStable (prodSemigroup S₁ S₂) ↔ IsExpStable S₁ ∧ IsExpStable S₂ := by
  constructor
  · rintro ⟨ω, hω, M, hb⟩
    refine ⟨⟨ω, hω, M, StronglyContinuousSemigroup.hasGrowthBound_of_bound hb.one_le fun t ht ↦ ?_⟩,
      ⟨ω, hω, M, StronglyContinuousSemigroup.hasGrowthBound_of_bound hb.one_le fun t ht ↦ ?_⟩⟩
    · have hbt := hb.bound t ht; rw [prodSemigroup_realOperator] at hbt
      exact (le_norm_prodMap_left _ _).trans hbt
    · have hbt := hb.bound t ht; rw [prodSemigroup_realOperator] at hbt
      exact (le_norm_prodMap_right _ _).trans hbt
  · rintro ⟨⟨ω₁, hω₁, M₁, h₁⟩, ⟨ω₂, hω₂, M₂, h₂⟩⟩
    exact ⟨max ω₁ ω₂, max_lt hω₁ hω₂, max M₁ M₂, prodSemigroup_hasGrowthBound h₁ h₂⟩

end ProductSemigroup

/-! ## Section 2: Closed-Loop Feedback State-Space Realizations and LFT Compatibility -/

namespace GeneralizedPlant

variable {X W U Z Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Exogenous-to-performance block transfer function `P₁₁(s) = C₁ (sI - A)⁻¹ B₁ + D₁₁`. -/
def transferP11 (P : GeneralizedPlant X W U Z Y) (s : ℂ) : W →L[ℂ] Z :=
  P.C₁.comp ((P.A.resolvent s).comp P.B₁) + P.D₁₁

/-- Control-to-performance block transfer function `P₁₂(s) = C₁ (sI - A)⁻¹ B₂ + D₁₂`. -/
def transferP12 (P : GeneralizedPlant X W U Z Y) (s : ℂ) : U →L[ℂ] Z :=
  P.C₁.comp ((P.A.resolvent s).comp P.B₂) + P.D₁₂

/-- Exogenous-to-measurement block transfer function `P₂₁(s) = C₂ (sI - A)⁻¹ B₁ + D₂₁`. -/
def transferP21 (P : GeneralizedPlant X W U Z Y) (s : ℂ) : W →L[ℂ] Y :=
  P.C₂.comp ((P.A.resolvent s).comp P.B₁) + P.D₂₁

/-- Control-to-measurement block transfer function `P₂₂(s) = C₂ (sI - A)⁻¹ B₂ + D₂₂`. -/
def transferP22 (P : GeneralizedPlant X W U Z Y) (s : ℂ) : U →L[ℂ] Y :=
  P.C₂.comp ((P.A.resolvent s).comp P.B₂) + P.D₂₂

@[simp, grind =] theorem plantP22_A (P : GeneralizedPlant X W U Z Y) : P.plantP22.A = P.A := rfl

@[simp, grind =] theorem plantP22_B (P : GeneralizedPlant X W U Z Y) : P.plantP22.B = P.B₂ := rfl

@[simp, grind =] theorem plantP22_C (P : GeneralizedPlant X W U Z Y) : P.plantP22.C = P.C₂ := rfl

@[simp, grind =] theorem plantP22_D (P : GeneralizedPlant X W U Z Y) : P.plantP22.D = P.D₂₂ := rfl

@[simp, grind =] theorem plantP11_transferFun (P : GeneralizedPlant X W U Z Y) (s : ℂ) :
    P.plantP11.transferFun s = P.transferP11 s := rfl

@[simp, grind =] theorem plantP12_transferFun (P : GeneralizedPlant X W U Z Y) (s : ℂ) :
    P.plantP12.transferFun s = P.transferP12 s := rfl

@[simp, grind =] theorem plantP21_transferFun (P : GeneralizedPlant X W U Z Y) (s : ℂ) :
    P.plantP21.transferFun s = P.transferP21 s := rfl

@[simp, grind =] theorem plantP22_transferFun (P : GeneralizedPlant X W U Z Y) (s : ℂ) :
    P.plantP22.transferFun s = P.transferP22 s := rfl

end GeneralizedPlant

section DiagOp

variable {X XK : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup XK] [NormedSpace ℂ XK]

/-- Uncoupled diagonal state operator `(x, x_K) ↦ (A x, A_K x_K)` on `A.domain.prod AK.domain`. -/
def openLoopDiagOp (A : X →ₗ.[ℂ] X) (AK : XK →ₗ.[ℂ] XK) : (X × XK) →ₗ.[ℂ] (X × XK) where
  domain := A.domain.prod AK.domain
  toFun :=
    { toFun p := (A ⟨p.1.1, p.2.1⟩, AK ⟨p.1.2, p.2.2⟩)
      map_add' p q := Prod.ext (A.map_add ⟨p.1.1, p.2.1⟩ ⟨q.1.1, q.2.1⟩)
        (AK.map_add ⟨p.1.2, p.2.2⟩ ⟨q.1.2, q.2.2⟩)
      map_smul' c p := Prod.ext (A.map_smul c ⟨p.1.1, p.2.1⟩)
        (AK.map_smul c ⟨p.1.2, p.2.2⟩) }

@[simp, grind =] theorem openLoopDiagOp_domain (A : X →ₗ.[ℂ] X) (AK : XK →ₗ.[ℂ] XK) :
    (openLoopDiagOp A AK).domain = A.domain.prod AK.domain := rfl

@[simp, grind =] theorem openLoopDiagOp_apply (A : X →ₗ.[ℂ] X) (AK : XK →ₗ.[ℂ] XK)
    (p : (openLoopDiagOp A AK).domain) :
    openLoopDiagOp A AK p = (A ⟨p.1.1, p.2.1⟩, AK ⟨p.1.2, p.2.2⟩) := rfl

/-- When `SG` and `SK` generate `A.restrictScalars ℝ` and `AK.restrictScalars ℝ`, their product
semigroup generates `(openLoopDiagOp A AK).restrictScalars ℝ`. -/
theorem prodSemigroup_generator_eq_openLoopDiagOp_restrictScalars
    {SG : StronglyContinuousSemigroup X} {SK : StronglyContinuousSemigroup XK}
    {A : X →ₗ.[ℂ] X} {AK : XK →ₗ.[ℂ] XK}
    (hSG : SG.generator = A.restrictScalars ℝ) (hSK : SK.generator = AK.restrictScalars ℝ) :
    (prodSemigroup SG SK).generator = (openLoopDiagOp A AK).restrictScalars ℝ := by
  have hdomG : SG.domain = A.domain.restrictScalars ℝ := by
    rw [← SG.generator_domain, hSG, LinearPMap.restrictScalars_domain]
  have hdomK : SK.domain = AK.domain.restrictScalars ℝ := by
    rw [← SK.generator_domain, hSK, LinearPMap.restrictScalars_domain]
  refine LinearPMap.ext ?_ fun p hp₁ hp₂ ↦ ?_
  · ext p
    simp only [StronglyContinuousSemigroup.generator_domain, mem_prodSemigroup_domain_iff, hdomG,
      hdomK, LinearPMap.restrictScalars_domain, Submodule.restrictScalars_mem,
      openLoopDiagOp_domain, Submodule.mem_prod]
  · rw [prodSemigroup_generator_apply_coe, LinearPMap.restrictScalars_apply, openLoopDiagOp_apply]
    have hmem : p ∈ (prodSemigroup SG SK).domain := by
      rwa [← (prodSemigroup SG SK).generator_domain]
    have hmem' : p ∈ A.domain.prod AK.domain := by
      rwa [LinearPMap.restrictScalars_domain, Submodule.restrictScalars_mem,
        openLoopDiagOp_domain] at hp₂
    have hG := LinearPMap.congr_fun hSG
      (by rw [SG.generator_domain]; exact ((mem_prodSemigroup_domain_iff _ _ p).mp hmem).1)
      (by rw [LinearPMap.restrictScalars_domain, Submodule.restrictScalars_mem]; exact hmem'.1)
    have hK := LinearPMap.congr_fun hSK
      (by rw [SK.generator_domain]; exact ((mem_prodSemigroup_domain_iff _ _ p).mp hmem).2)
      (by rw [LinearPMap.restrictScalars_domain, Submodule.restrictScalars_mem]; exact hmem'.2)
    rw [LinearPMap.restrictScalars_apply] at hG hK; exact Prod.ext hG hK

end DiagOp

section FeedbackCoupling

variable {X XK U Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup XK] [NormedSpace ℂ XK] [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Autonomous state-to-measurement feedback operator
`(x, x_K) ↦ (I - D D_K)⁻¹ (C x + D C_K x_K)`. -/
def closedLoopMeasMap (G : StateSpaceLTI X U Y) (K : StateSpaceLTI XK Y U) : (X × XK) →L[ℂ] Y :=
  (Ring.inverse (ContinuousLinearMap.id ℂ Y - G.D.comp K.D)).comp
    (G.C.comp (ContinuousLinearMap.fst ℂ X XK) +
      G.D.comp (K.C.comp (ContinuousLinearMap.snd ℂ X XK)))

@[simp, grind =] theorem closedLoopMeasMap_apply (G : StateSpaceLTI X U Y)
    (K : StateSpaceLTI XK Y U) (p : X × XK) :
    closedLoopMeasMap G K p =
      Ring.inverse (ContinuousLinearMap.id ℂ Y - G.D.comp K.D) (G.C p.1 + G.D (K.C p.2)) := rfl

/-- Autonomous state-to-control feedback operator
`(x, x_K) ↦ C_K x_K + D_K (I - D D_K)⁻¹ (C x + D C_K x_K)`. -/
def closedLoopCtrlMap (G : StateSpaceLTI X U Y) (K : StateSpaceLTI XK Y U) : (X × XK) →L[ℂ] U :=
  K.C.comp (ContinuousLinearMap.snd ℂ X XK) + K.D.comp (closedLoopMeasMap G K)

@[simp, grind =] theorem closedLoopCtrlMap_apply (G : StateSpaceLTI X U Y)
    (K : StateSpaceLTI XK Y U) (p : X × XK) :
    closedLoopCtrlMap G K p = K.C p.2 + K.D (closedLoopMeasMap G K p) := rfl

/-- Bounded closed-loop feedback coupling operator `(x, x_K) ↦ (B u, B_K y)` on `X × XK`, where
`y = (I - D D_K)⁻¹ (C x + D C_K x_K)` and `u = C_K x_K + D_K y`. -/
def closedLoopCoupling (G : StateSpaceLTI X U Y) (K : StateSpaceLTI XK Y U) :
    (X × XK) →L[ℂ] (X × XK) :=
  (G.B.comp (closedLoopCtrlMap G K)).prod (K.B.comp (closedLoopMeasMap G K))

theorem closedLoopCoupling_def (G : StateSpaceLTI X U Y) (K : StateSpaceLTI XK Y U) :
    closedLoopCoupling G K =
      (G.B.comp (closedLoopCtrlMap G K)).prod (K.B.comp (closedLoopMeasMap G K)) := rfl

@[simp, grind =] theorem closedLoopCoupling_apply (G : StateSpaceLTI X U Y)
    (K : StateSpaceLTI XK Y U) (p : X × XK) :
    closedLoopCoupling G K p =
      (G.B (closedLoopCtrlMap G K p), K.B (closedLoopMeasMap G K p)) := rfl

/-- Closed-loop state operator on `G.A.domain.prod K.A.domain` obtained by perturbing
`openLoopDiagOp G.A K.A` by the bounded feedback coupling `closedLoopCoupling G K`. -/
def closedLoopGenerator (G : StateSpaceLTI X U Y) (K : StateSpaceLTI XK Y U) :
    (X × XK) →ₗ.[ℂ] (X × XK) :=
  (closedLoopCoupling G K : (X × XK) →ₗ[ℂ] (X × XK)) +ᵥ openLoopDiagOp G.A K.A

theorem closedLoopGenerator_def (G : StateSpaceLTI X U Y) (K : StateSpaceLTI XK Y U) :
    closedLoopGenerator G K =
      (closedLoopCoupling G K : (X × XK) →ₗ[ℂ] (X × XK)) +ᵥ openLoopDiagOp G.A K.A := rfl

@[simp, grind =] theorem closedLoopGenerator_domain (G : StateSpaceLTI X U Y)
    (K : StateSpaceLTI XK Y U) :
    (closedLoopGenerator G K).domain = G.A.domain.prod K.A.domain := rfl

@[simp, grind =] theorem closedLoopGenerator_apply (G : StateSpaceLTI X U Y)
    (K : StateSpaceLTI XK Y U) (p : (closedLoopGenerator G K).domain) :
    closedLoopGenerator G K p =
      openLoopDiagOp G.A K.A ⟨p.1, p.2⟩ + closedLoopCoupling G K p.1 := add_comm _ _

/-- Restricting scalars of `closedLoopGenerator G K` to `ℝ` decomposes as the bounded perturbation
`+ᵥ` of `(openLoopDiagOp G.A K.A).restrictScalars ℝ` by
`(closedLoopCoupling G K).restrictScalars ℝ`. -/
theorem closedLoopGenerator_restrictScalars (G : StateSpaceLTI X U Y) (K : StateSpaceLTI XK Y U) :
    (closedLoopGenerator G K).restrictScalars ℝ =
      ((closedLoopCoupling G K).restrictScalars ℝ : (X × XK) →ₗ[ℝ] (X × XK)) +ᵥ
        (openLoopDiagOp G.A K.A).restrictScalars ℝ := by
  refine LinearPMap.ext (by simp) fun p hp₁ hp₂ ↦ ?_
  rw [LinearPMap.restrictScalars_apply, LinearPMap.vadd_apply, LinearPMap.restrictScalars_apply]
  rfl

/-- Genuine internal closed-loop exponential stability of `(G, K)`: `I - D ∘ D_K` is invertible on
`Y` and `(closedLoopGenerator G K).restrictScalars ℝ` generates an exponentially stable
C₀-semigroup on `X × XK`. -/
def IsClosedLoopExpStable (G : StateSpaceLTI X U Y) (K : StateSpaceLTI XK Y U) : Prop :=
  IsUnit (ContinuousLinearMap.id ℂ Y - G.D.comp K.D) ∧
    ∃ S : StronglyContinuousSemigroup (X × XK),
      S.generator = (closedLoopGenerator G K).restrictScalars ℝ ∧ IsExpStable S

@[simp, grind =] theorem isClosedLoopExpStable_iff (G : StateSpaceLTI X U Y)
    (K : StateSpaceLTI XK Y U) :
    IsClosedLoopExpStable G K ↔
      IsUnit (ContinuousLinearMap.id ℂ Y - G.D.comp K.D) ∧
        ∃ S : StronglyContinuousSemigroup (X × XK),
          S.generator = (closedLoopGenerator G K).restrictScalars ℝ ∧ IsExpStable S := Iff.rfl

end FeedbackCoupling

namespace GeneralizedPlant

variable {X XK W U Z Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup XK] [NormedSpace ℂ XK]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Closed-loop state-space realization on `X × XK` from exogenous input `w : W` to regulated
output `z : Z` obtained by interconnecting `P` with controller `K` (`u = C_K x_K + D_K y`). -/
def closedLoopLTI (P : GeneralizedPlant X W U Z Y) (K : StateSpaceLTI XK Y U) :
    StateSpaceLTI (X × XK) W Z where
  A := closedLoopGenerator P.plantP22 K
  B := (lowerLFT P.B₁ P.B₂ P.D₂₁ K.D
        (Ring.inverse (ContinuousLinearMap.id ℂ Y - P.D₂₂.comp K.D))).prod
      (K.B.comp ((Ring.inverse (ContinuousLinearMap.id ℂ Y - P.D₂₂.comp K.D)).comp P.D₂₁))
  C := P.C₁.comp (ContinuousLinearMap.fst ℂ X XK) + P.D₁₂.comp (closedLoopCtrlMap P.plantP22 K)
  D := lowerLFT P.D₁₁ P.D₁₂ P.D₂₁ K.D
        (Ring.inverse (ContinuousLinearMap.id ℂ Y - P.D₂₂.comp K.D))

@[simp, grind =] theorem closedLoopLTI_A (P : GeneralizedPlant X W U Z Y)
    (K : StateSpaceLTI XK Y U) : (P.closedLoopLTI K).A = closedLoopGenerator P.plantP22 K := rfl

@[simp, grind =] theorem closedLoopLTI_D (P : GeneralizedPlant X W U Z Y)
    (K : StateSpaceLTI XK Y U) :
    (P.closedLoopLTI K).D = lowerLFT P.D₁₁ P.D₁₂ P.D₂₁ K.D
      (Ring.inverse (ContinuousLinearMap.id ℂ Y - P.D₂₂.comp K.D)) := rfl

/-- **Laplace / lower-LFT transfer-function compatibility**: when `(D₂₂, D_K)` is well-posed, `s`
lies in the resolvent sets of `P.A`, `K.A`, and `(P.closedLoopLTI K).A`, and `(P₂₂(s), K(s))` is
well-posed with inverse `invS`, `(P.closedLoopLTI K).transferFun s = ℱ_ℓ(P(s), K(s))`. -/
theorem closedLoopLTI_transferFun_eq_lowerLFT (P : GeneralizedPlant X W U Z Y)
    (K : StateSpaceLTI XK Y U) {invD invS : Y →L[ℂ] Y}
    (hD : IsWellPosedLFT P.D₂₂ K.D invD) {s : ℂ}
    (hsP : s ∈ P.A.resolventSet) (hsK : s ∈ K.A.resolventSet)
    (hsCL : s ∈ (P.closedLoopLTI K).A.resolventSet)
    (hS : IsWellPosedLFT (P.transferP22 s) (K.transferFun s) invS) :
    (P.closedLoopLTI K).transferFun s =
      lowerLFT (P.transferP11 s) (P.transferP12 s) (P.transferP21 s) (K.transferFun s) invS := by
  have hinv : Ring.inverse (ContinuousLinearMap.id ℂ Y - P.D₂₂.comp K.D) = invD := hD.ringInverse_eq
  ext w
  let p : X × XK := (P.closedLoopLTI K).A.resolvent s ((P.closedLoopLTI K).B w)
  have hp : p ∈ (P.closedLoopLTI K).A.domain := LinearPMap.resolvent_mem_domain hsCL _
  have hstateCL : s • p - (P.closedLoopLTI K).A ⟨p, hp⟩ = (P.closedLoopLTI K).B w :=
    LinearPMap.smul_sub_apply_resolvent hsCL ((P.closedLoopLTI K).B w)
  let y₀ : Y := invD (P.C₂ p.1 + P.D₂₂ (K.C p.2))
  let y : Y := y₀ + invD (P.D₂₁ w)
  let u : U := K.C p.2 + K.D y
  have hmeas : closedLoopMeasMap P.plantP22 K p = y₀ := by
    simp only [closedLoopMeasMap_apply, plantP22_C, plantP22_D, hinv, y₀]
  have hctrl : closedLoopCtrlMap P.plantP22 K p = K.C p.2 + K.D y₀ := by
    rw [closedLoopCtrlMap_apply, hmeas]
  have hu_split : u = closedLoopCtrlMap P.plantP22 K p + K.D (invD (P.D₂₁ w)) := by
    simp only [u, y, hctrl, map_add, add_assoc]
  have hy_eq : y = P.C₂ p.1 + P.D₂₁ w + P.D₂₂ u := by
    have hr := DFunLike.congr_fun hD.2 (P.C₂ p.1 + P.D₂₂ (K.C p.2) + P.D₂₁ w)
    have hy_sum : invD (P.C₂ p.1 + P.D₂₂ (K.C p.2) + P.D₂₁ w) = y := by simp only [y, y₀, map_add]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      hy_sum] at hr
    rw [eq_add_of_sub_eq hr]; simp only [u, map_add]; abel
  have hstateP : s • p.1 - P.A ⟨p.1, hp.1⟩ = P.B₁ w + P.B₂ u := by
    have h1 := congrArg Prod.fst hstateCL
    simp only [closedLoopLTI, closedLoopGenerator_apply, openLoopDiagOp_apply, plantP22_A,
      plantP22_B, closedLoopCoupling_apply, Prod.fst_sub, Prod.fst_add, Prod.smul_fst,
      ContinuousLinearMap.prod_apply, lowerLFT_apply, hinv] at h1
    rw [sub_eq_iff_eq_add] at h1 ⊢; rw [h1, hu_split, map_add]; abel
  have hstateK : s • p.2 - K.A ⟨p.2, hp.2⟩ = K.B y := by
    have h2 := congrArg Prod.snd hstateCL
    simp only [closedLoopLTI, closedLoopGenerator_apply, openLoopDiagOp_apply,
      closedLoopCoupling_apply, Prod.snd_sub, Prod.snd_add, Prod.smul_snd,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, hinv, hmeas] at h2
    rw [sub_eq_iff_eq_add] at h2 ⊢; rw [h2]; simp only [y, map_add]; abel
  have hz_eq : (P.closedLoopLTI K).transferFun s w = P.C₁ p.1 + P.D₁₁ w + P.D₁₂ u := by
    change (P.closedLoopLTI K).C p + (P.closedLoopLTI K).D w = P.C₁ p.1 + P.D₁₁ w + P.D₁₂ u
    simp only [closedLoopLTI, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', lowerLFT_apply, hinv, hu_split, map_add]; abel
  obtain ⟨hz', hy'⟩ := P.laplace_outputs_eq hsP hp.1 hstateP hz_eq hy_eq
  rw [plantP11_transferFun, plantP12_transferFun] at hz'
  rw [plantP21_transferFun, plantP22_transferFun] at hy'
  have hu' : u = K.transferFun s y := K.laplace_output_eq_transferFun hsK hp.2 hstateK rfl
  exact (lowerLFT_elimination_iff (P.transferP11 s) (P.transferP12 s) (P.transferP21 s) hS w _).mp
    ⟨y, u, hz', hy', hu'⟩

/-- Internal closed-loop exponential stability of a generalized plant `P` with controller `K`,
defined via its control-to-measurement channel `P.plantP22`. -/
def IsClosedLoopExpStable (P : GeneralizedPlant X W U Z Y) (K : StateSpaceLTI XK Y U) : Prop :=
  RobustControl.IsClosedLoopExpStable P.plantP22 K

@[simp, grind =] theorem isClosedLoopExpStable_iff (P : GeneralizedPlant X W U Z Y)
    (K : StateSpaceLTI XK Y U) :
    P.IsClosedLoopExpStable K ↔ RobustControl.IsClosedLoopExpStable P.plantP22 K := Iff.rfl

end GeneralizedPlant

section StaticLTI

variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Static controller `K : Y →L[ℂ] U` realized on `PUnit` (`A = 0` on `⊤`, `B = 0`, `C = 0`,
`D = K`). -/
def staticStateSpaceLTI (K : Y →L[ℂ] U) : StateSpaceLTI PUnit Y U := ⟨0, 0, 0, K⟩

@[simp, grind =] theorem staticStateSpaceLTI_A (K : Y →L[ℂ] U) :
    (staticStateSpaceLTI K).A = 0 := rfl

@[simp, grind =] theorem staticStateSpaceLTI_B (K : Y →L[ℂ] U) :
    (staticStateSpaceLTI K).B = 0 := rfl

@[simp, grind =] theorem staticStateSpaceLTI_C (K : Y →L[ℂ] U) :
    (staticStateSpaceLTI K).C = 0 := rfl

@[simp, grind =] theorem staticStateSpaceLTI_D (K : Y →L[ℂ] U) :
    (staticStateSpaceLTI K).D = K := rfl

/-- The transfer function of `staticStateSpaceLTI K` is identically `K` at every `s : ℂ`. -/
@[simp, grind =] theorem staticStateSpaceLTI_transferFun (K : Y →L[ℂ] U) (s : ℂ) :
    (staticStateSpaceLTI K).transferFun s = K := by ext y; simp [staticStateSpaceLTI]

end StaticLTI

section StaticController

variable {X U Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Bounded static output-feedback perturbation `B K (I - D K)⁻¹ C : X →L[ℂ] X` on `X`. -/
def staticClosedLoopCoupling (G : StateSpaceLTI X U Y) (K : Y →L[ℂ] U) : X →L[ℂ] X :=
  G.B.comp (K.comp ((Ring.inverse (ContinuousLinearMap.id ℂ Y - G.D.comp K)).comp G.C))

@[simp, grind =] theorem staticClosedLoopCoupling_apply (G : StateSpaceLTI X U Y)
    (K : Y →L[ℂ] U) (x : X) :
    staticClosedLoopCoupling G K x =
      G.B (K (Ring.inverse (ContinuousLinearMap.id ℂ Y - G.D.comp K) (G.C x))) := rfl

/-- Closed-loop state operator `A + B K (I - D K)⁻¹ C` on `X` under static output feedback `K`. -/
def staticClosedLoopGenerator (G : StateSpaceLTI X U Y) (K : Y →L[ℂ] U) : X →ₗ.[ℂ] X :=
  (staticClosedLoopCoupling G K : X →ₗ[ℂ] X) +ᵥ G.A

@[simp, grind =] theorem staticClosedLoopGenerator_domain (G : StateSpaceLTI X U Y)
    (K : Y →L[ℂ] U) : (staticClosedLoopGenerator G K).domain = G.A.domain := rfl

@[simp, grind =] theorem staticClosedLoopGenerator_apply (G : StateSpaceLTI X U Y)
    (K : Y →L[ℂ] U) (x : (staticClosedLoopGenerator G K).domain) :
    staticClosedLoopGenerator G K x = G.A ⟨x.1, x.2⟩ + staticClosedLoopCoupling G K x.1 :=
  add_comm _ _

theorem staticClosedLoopGenerator_restrictScalars (G : StateSpaceLTI X U Y) (K : Y →L[ℂ] U) :
    (staticClosedLoopGenerator G K).restrictScalars ℝ =
      ((staticClosedLoopCoupling G K).restrictScalars ℝ : X →ₗ[ℝ] X) +ᵥ
        G.A.restrictScalars ℝ := by
  refine LinearPMap.ext (by simp) fun x hx₁ hx₂ ↦ ?_
  rw [LinearPMap.restrictScalars_apply, LinearPMap.vadd_apply, LinearPMap.restrictScalars_apply]
  rfl

private def prodPUnitEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × PUnit) ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.fst ℝ E PUnit)
    ((ContinuousLinearMap.id ℝ E).prod 0) (fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _))
    (fun _ ↦ rfl)

@[simp] private theorem prodPUnitEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E × PUnit) : prodPUnitEquiv E p = p.1 := rfl

@[simp] private theorem prodPUnitEquiv_symm_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : E) : (prodPUnitEquiv E).symm x = (x, 0) := rfl

private theorem norm_similar_prodPUnitEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : StronglyContinuousSemigroup (E × PUnit)) (t : ℝ) :
    ‖(S.similar (prodPUnitEquiv E)).realOperator t‖ = ‖S.realOperator t‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have h := (S.realOperator t).le_opNorm (x, (0 : PUnit))
    rw [StronglyContinuousSemigroup.similar_realOperator_apply]
    exact (norm_fst_le _).trans (by simpa [Prod.norm_def] using h)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p ↦ ?_
    have hp : p = (p.1, 0) := Prod.ext rfl (Subsingleton.elim _ _)
    have hout : S.realOperator t p =
        ((S.similar (prodPUnitEquiv E)).realOperator t p.1, 0) := by
      refine Prod.ext ?_ (Subsingleton.elim _ _)
      rw [StronglyContinuousSemigroup.similar_realOperator_apply]
      exact congrArg (fun q ↦ (S.realOperator t q).1) hp
    rw [hout, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact ((S.similar (prodPUnitEquiv E)).realOperator t).le_opNorm p.1
      |>.trans (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _))

/-- Equivalence reducing internal closed-loop exponential stability with `staticStateSpaceLTI K`
on `X × PUnit` to an exponentially stable C₀-semigroup on `X` alone with generator
`staticClosedLoopGenerator G K`. -/
theorem isClosedLoopExpStable_staticStateSpaceLTI_iff (G : StateSpaceLTI X U Y)
    (K : Y →L[ℂ] U) :
    IsClosedLoopExpStable G (staticStateSpaceLTI K) ↔
      IsUnit (ContinuousLinearMap.id ℂ Y - G.D.comp K) ∧
        ∃ S₀ : StronglyContinuousSemigroup X,
          S₀.generator = (staticClosedLoopGenerator G K).restrictScalars ℝ ∧ IsExpStable S₀ := by
  let e := prodPUnitEquiv X
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨S, hgen, ω, hω, M, hb⟩
    refine ⟨S.similar e, ?_, ω, hω, M,
      StronglyContinuousSemigroup.hasGrowthBound_of_bound hb.one_le fun t ht ↦ ?_⟩
    · refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
      · ext x
        rw [(S.similar e).generator_domain, S.mem_similar_domain_iff, ← S.generator_domain, hgen]
        simp [e]
      · have hxdom : x ∈ (S.similar e).domain := by rwa [← (S.similar e).generator_domain]
        rw [S.similar_generator_apply e hxdom]
        have hval := LinearPMap.congr_fun hgen
          (by rw [S.generator_domain]; exact (S.mem_similar_domain_iff e x).mp hxdom)
          (by
            have hmem := (S.mem_similar_domain_iff e x).mp hxdom
            rwa [← S.generator_domain, hgen] at hmem)
        rw [hval,
          LinearPMap.restrictScalars_apply ℝ (closedLoopGenerator G (staticStateSpaceLTI K)),
          LinearPMap.restrictScalars_apply ℝ (staticClosedLoopGenerator G K),
          closedLoopGenerator_apply G (staticStateSpaceLTI K), openLoopDiagOp_apply,
          staticClosedLoopGenerator_apply G K]
        simp [e]
    · rw [norm_similar_prodPUnitEquiv]; exact hb.bound t ht
  · rintro ⟨S₀, hgen₀, hstab₀⟩
    let S := prodSemigroup S₀ (StronglyContinuousSemigroup.id PUnit)
    have hstabPUnit : IsExpStable (StronglyContinuousSemigroup.id PUnit) := by
      refine ⟨-1, by norm_num, 1,
        StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t _ ↦ ?_⟩
      have h0 : ‖(StronglyContinuousSemigroup.id PUnit).realOperator t‖ = 0 :=
        ContinuousLinearMap.opNorm_subsingleton _
      rw [h0]; positivity
    refine ⟨S, ?_, (isExpStable_prodSemigroup_iff _ _).mpr ⟨hstab₀, hstabPUnit⟩⟩
    refine LinearPMap.ext ?_ fun p hp₁ hp₂ ↦ ?_
    · ext p
      rw [S.generator_domain, mem_prodSemigroup_domain_iff, ← S₀.generator_domain, hgen₀]
      simp
    · rw [prodSemigroup_generator_apply_coe]
      refine Prod.ext ?_ (Subsingleton.elim _ _)
      have hp_dom : p.1 ∈ ((staticClosedLoopGenerator G K).restrictScalars ℝ).domain := by
        rw [LinearPMap.restrictScalars_domain, Submodule.restrictScalars_mem,
          staticClosedLoopGenerator_domain]
        rw [LinearPMap.restrictScalars_domain, Submodule.restrictScalars_mem,
          closedLoopGenerator_domain] at hp₂
        exact hp₂.1
      have hval := LinearPMap.congr_fun hgen₀
        (by
          rw [S₀.generator_domain]
          exact ((mem_prodSemigroup_domain_iff _ _ p).mp (by rwa [← S.generator_domain])).1)
        hp_dom
      rw [hval, LinearPMap.restrictScalars_apply ℝ (staticClosedLoopGenerator G K),
        LinearPMap.restrictScalars_apply ℝ (closedLoopGenerator G (staticStateSpaceLTI K)),
        staticClosedLoopGenerator_apply G K,
        closedLoopGenerator_apply G (staticStateSpaceLTI K), openLoopDiagOp_apply]
      simp

end StaticController

/-! ## Section 3: Bounded-Perturbation Closed-Loop Stability and Infinite-Dimensional Witnesses -/

section PerturbationAndWitnesses

/-- **Small-coupling bounded-perturbation closed-loop stability theorem**: if `I - D ∘ D_K` is
invertible, `SG` and `SK` generate `G.A` and `K.A` with growth bounds `(ωG, MG)` and `(ωK, MK)`,
and `max ωG ωK + max MG MK * ‖(closedLoopCoupling G K).restrictScalars ℝ‖ < 0`, then the
closed-loop interconnection `(G, K)` is internally exponentially stable. -/
theorem isClosedLoopExpStable_of_growthBound {X XK U Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup XK] [NormedSpace ℂ XK] [CompleteSpace XK]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {G : StateSpaceLTI X U Y} {K : StateSpaceLTI XK Y U}
    {SG : StronglyContinuousSemigroup X} {SK : StronglyContinuousSemigroup XK}
    {ωG MG ωK MK : ℝ}
    (hU : IsUnit (ContinuousLinearMap.id ℂ Y - G.D.comp K.D))
    (hSG_gen : SG.generator = G.A.restrictScalars ℝ) (hSG_gb : SG.HasGrowthBound ωG MG)
    (hSK_gen : SK.generator = K.A.restrictScalars ℝ) (hSK_gb : SK.HasGrowthBound ωK MK)
    (hneg : max ωG ωK + max MG MK * ‖(closedLoopCoupling G K).restrictScalars ℝ‖ < 0) :
    IsClosedLoopExpStable G K := by
  have hb₀ := prodSemigroup_hasGrowthBound hSG_gb hSK_gb
  have hgen₀ := prodSemigroup_generator_eq_openLoopDiagOp_restrictScalars hSG_gen hSK_gen
  obtain ⟨S, hS_gen, hS_gb⟩ :=
    (prodSemigroup SG SK).exists_generator_eq_vadd hb₀
      ((closedLoopCoupling G K).restrictScalars ℝ)
  rw [hgen₀, ← closedLoopGenerator_restrictScalars G K] at hS_gen
  exact ⟨hU, S, hS_gen, _, hneg, _, hS_gb⟩

section StabilizationWitness

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- On any nontrivial complex Banach space `X`, the open-loop integrator plant
`⟨0, id, id, 0⟩ : StateSpaceLTI X X X` with zero static feedback is **not** internally
exponentially stable. -/
theorem not_isClosedLoopExpStable_zero_feedback [CompleteSpace X] [Nontrivial X] :
    ¬ IsClosedLoopExpStable
      (⟨0, ContinuousLinearMap.id ℂ X, ContinuousLinearMap.id ℂ X, 0⟩ : StateSpaceLTI X X X)
      (staticStateSpaceLTI 0) := by
  intro h
  obtain ⟨_, S₀, hgen₀, hstab₀⟩ := (isClosedLoopExpStable_staticStateSpaceLTI_iff _ _).mp h
  have hzero : S₀.generator = 0 := by
    refine hgen₀.trans (LinearPMap.ext ?_ fun x _ _ ↦ ?_)
    · simp
    · rw [LinearPMap.restrictScalars_apply, staticClosedLoopGenerator_apply]; simp
  rw [StronglyContinuousSemigroup.eq_id_of_generator_eq_zero hzero] at hstab₀
  exact not_isExpStable_id hstab₀

/-- On any complex normed space `X`, proportional negative feedback `u = -k y` (`0 < k`) internally
exponentially stabilizes `⟨0, id, id, 0⟩ : StateSpaceLTI X X X` via
`(StronglyContinuousSemigroup.id X).expShift k`. -/
theorem isClosedLoopExpStable_neg_smul_feedback {k : ℝ} (hk : 0 < k) :
    IsClosedLoopExpStable
      (⟨0, ContinuousLinearMap.id ℂ X, ContinuousLinearMap.id ℂ X, 0⟩ : StateSpaceLTI X X X)
      (staticStateSpaceLTI ((-k : ℂ) • ContinuousLinearMap.id ℂ X)) := by
  rw [isClosedLoopExpStable_staticStateSpaceLTI_iff]
  have hunit : IsUnit (ContinuousLinearMap.id ℂ X -
      (0 : X →L[ℂ] X).comp ((-k : ℂ) • ContinuousLinearMap.id ℂ X)) := by
    simpa [ContinuousLinearMap.one_def] using (isUnit_one : IsUnit (1 : X →L[ℂ] X))
  refine ⟨hunit, (StronglyContinuousSemigroup.id X).expShift k, ?_, isExpStable_id_expShift hk⟩
  rw [StronglyContinuousSemigroup.generator_expShift,
    StronglyContinuousSemigroup.id_generator_eq_zero]
  refine LinearPMap.ext ?_ fun x _ _ ↦ ?_
  · simp
  · rw [LinearPMap.subScalar_apply, LinearPMap.restrictScalars_apply,
      staticClosedLoopGenerator_apply]
    have hinv1 : Ring.inverse (ContinuousLinearMap.id ℂ X) = ContinuousLinearMap.id ℂ X := by
      simpa only [← ContinuousLinearMap.one_def] using Ring.inverse_one (X →L[ℂ] X)
    simp [hinv1, Complex.coe_smul]

/-- Joint infinite-dimensional stabilization witness on any nontrivial complex Banach space `X`:
the plant `⟨0, id, id, 0⟩` is open-loop exponentially unstable under `K = 0`, yet exponentially
stabilized by every negative proportional feedback `K = -k • id` with `0 < k`. -/
theorem closedLoop_stabilization_witness [CompleteSpace X] [Nontrivial X] {k : ℝ} (hk : 0 < k) :
    ¬ IsClosedLoopExpStable
        (⟨0, ContinuousLinearMap.id ℂ X, ContinuousLinearMap.id ℂ X, 0⟩ : StateSpaceLTI X X X)
        (staticStateSpaceLTI 0) ∧
      IsClosedLoopExpStable
        (⟨0, ContinuousLinearMap.id ℂ X, ContinuousLinearMap.id ℂ X, 0⟩ : StateSpaceLTI X X X)
        (staticStateSpaceLTI ((-k : ℂ) • ContinuousLinearMap.id ℂ X)) :=
  ⟨not_isClosedLoopExpStable_zero_feedback X, isClosedLoopExpStable_neg_smul_feedback X hk⟩

end StabilizationWitness

end PerturbationAndWitnesses

end RobustControl
