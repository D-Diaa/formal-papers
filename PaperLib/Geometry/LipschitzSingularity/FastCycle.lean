module

public import PaperLib.Geometry.LipschitzSingularity.ArcTangency
public import PaperLib.Geometry.LipschitzSingularity.PolarTangentCone
public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Analysis.Complex.Circle

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Fast Cycles, Hornic Neighborhoods, Inner-Metrically-Conical Germs, and Vanishing Rates

In the inner-Lipschitz geometry of singular germs at `0` in a real normed space `E`, the *germ
covering dimension* of `Y ⊆ E` at `0` is
`germCoveringDim Y := ⨅ (ε : ℝ) (_ : 0 < ε), coveringDim (Y ∩ closedBall 0 ε)`, and a subgerm
`Y ⊆ X` is *thin* if `coveringDim (posTangentConeAt Y 0) < germCoveringDim Y`. A subset
`Y ⊆ U ⊆ X` is a *hornic neighborhood* if `(1 : EReal) < hausdorffArcDist X Y (closure U)`. A
*fast cycle* `Y ⊆ X` is a thin subgerm admitting no hornic link-homotopy inside `X` onto a
non-thin subgerm; when its small spherical links are homeomorphic to `Circle`, it is a *fast loop*.

## Main declarations

- `PaperLib.LipschitzSingularity.germCoveringDim`, `PaperLib.LipschitzSingularity.IsThinGerm`,
  `PaperLib.LipschitzSingularity.isThinGerm_inter_closedBall`,
  `PaperLib.LipschitzSingularity.not_isThinGerm_posTangentConeAt_zero`,
  `PaperLib.LipschitzSingularity.not_isThinGerm_radialCone`,
  `PaperLib.LipschitzSingularity.not_isThinGerm_empty`,
  `PaperLib.LipschitzSingularity.IsHornicNeighborhood`,
  `PaperLib.LipschitzSingularity.isHornicNeighborhood_of_isLNE_of_one_lt_outer`,
  `PaperLib.LipschitzSingularity.zeroRadiusLink_closure_eq_of_isHornicNeighborhood`,
  `PaperLib.LipschitzSingularity.posTangentConeAt_closure_eq_of_isHornicNeighborhood`,
  `PaperLib.LipschitzSingularity.isHornicNeighborhood_iff_posTangentConeAt_zero`.
- `PaperLib.LipschitzSingularity.IsLinkHomotopy`,
  `PaperLib.LipschitzSingularity.IsHornicLinkHomotopy`,
  `PaperLib.LipschitzSingularity.IsFastCycle`, `PaperLib.LipschitzSingularity.IsFastLoop`,
  `PaperLib.LipschitzSingularity.HasFastCycleHomotopyType`.
- `PaperLib.LipschitzSingularity.vanishingRate`,
  `PaperLib.LipschitzSingularity.vanishingRate_empty`,
  `PaperLib.LipschitzSingularity.vanishingRate_singleton_zero`,
  `PaperLib.LipschitzSingularity.arcDiam_eq_top_of_eventually_subsingleton_germLink`,
  `PaperLib.LipschitzSingularity.arcDiam_le_vanishingRate_of_exists_nonThin_arc`,
  `PaperLib.LipschitzSingularity.vanishingRate_le_arcDiam_of_forall_subsingleton_germLink`,
  `PaperLib.LipschitzSingularity.vanishingRate_eq_arcDiam_of_forall_subsingleton_germLink`,
  `PaperLib.LipschitzSingularity.IsInnerBiLipschitzArcEquiv`,
  `PaperLib.LipschitzSingularity.IsInnerBiLipschitzArcEquiv.symm`,
  `PaperLib.LipschitzSingularity.hausdorffArcDist_eq_of_innerBiLipschitz`,
  `PaperLib.LipschitzSingularity.vanishingRate_eq_of_innerBiLipschitz`,
  `PaperLib.LipschitzSingularity.not_exists_innerBiLipschitz_of_vanishingRate_ne`,
  `PaperLib.LipschitzSingularity.not_exists_innerBiLipschitz_of_fastCycle_vanishingRate_ne`.
- `PaperLib.LipschitzSingularity.HasLinkContractingFlow`,
  `PaperLib.LipschitzSingularity.polarRadialFlow`,
  `PaperLib.LipschitzSingularity.isLinkHomotopy_polarRadialFlow`,
  `PaperLib.LipschitzSingularity.not_isFastCycle_radialCone`,
  `PaperLib.LipschitzSingularity.IsInnerMetricallyConicalTo`,
  `PaperLib.LipschitzSingularity.IsInnerMetricallyConical`,
  `PaperLib.LipschitzSingularity.not_isFastCycle_of_biLipschitzConeEquiv`,
  `PaperLib.LipschitzSingularity.not_isFastCycle_of_isInnerMetricallyConicalTo`,
  `PaperLib.LipschitzSingularity.not_isFastCycle_of_isInnerMetricallyConical`,
  `PaperLib.LipschitzSingularity.not_isInnerMetricallyConical_of_isFastCycle`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal ENNReal unitInterval

namespace PaperLib.LipschitzSingularity

open _root_.LipschitzSingularity

/-! ### Thin Germs -/
section ThinGerm
variable {E : Type*} [NormedAddCommGroup E]

/-- The *germ covering dimension* of `Y ⊆ E` at `0`, defined in `WithBot ℕ∞` as
`⨅ (ε : ℝ) (_ : 0 < ε), coveringDim (↥(Y ∩ closedBall 0 ε))`. -/
@[expose] noncomputable def germCoveringDim (Y : Set E) : WithBot ℕ∞ :=
  ⨅ (ε : ℝ) (_ : 0 < ε), coveringDim ↥(Y ∩ closedBall 0 ε)

/-- Definitional unfolding of `germCoveringDim`. -/
theorem germCoveringDim_def (Y : Set E) :
    germCoveringDim Y = ⨅ (ε : ℝ) (_ : 0 < ε), coveringDim ↥(Y ∩ closedBall 0 ε) := rfl

private lemma coveringDim_inter_closedBall_le (Y : Set E) (ε : ℝ) :
    coveringDim ↥(Y ∩ closedBall 0 ε) ≤ coveringDim Y :=
  (Set.subtypeInterHomeomorph Y (closedBall 0 ε)).symm.coveringDim_congr.trans_le
    (isClosed_closedBall.preimage continuous_subtype_val).coveringDim_le

/-- Monotonicity of `coveringDim ↥(Y ∩ closedBall 0 ε)` with respect to the radius `ε`. -/
theorem coveringDim_inter_closedBall_mono (Y : Set E) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    coveringDim ↥(Y ∩ closedBall 0 ε₁) ≤ coveringDim ↥(Y ∩ closedBall 0 ε₂) := by
  have hsub : (Y ∩ closedBall 0 ε₂) ∩ closedBall 0 ε₁ = Y ∩ closedBall 0 ε₁ := by
    rw [inter_assoc, inter_eq_right.mpr (closedBall_subset_closedBall hε)]
  exact hsub ▸ coveringDim_inter_closedBall_le (Y ∩ closedBall 0 ε₂) ε₁

/-- For every `ε > 0`, `germCoveringDim Y ≤ coveringDim ↥(Y ∩ closedBall 0 ε)`. -/
theorem germCoveringDim_le_coveringDim_inter (Y : Set E) {ε : ℝ} (hε : 0 < ε) :
    germCoveringDim Y ≤ coveringDim ↥(Y ∩ closedBall 0 ε) :=
  iInf₂_le ε hε

/-- The germ covering dimension at `0` never exceeds the global covering dimension. -/
theorem germCoveringDim_le_coveringDim (Y : Set E) : germCoveringDim Y ≤ coveringDim Y :=
  (germCoveringDim_le_coveringDim_inter Y one_pos).trans (coveringDim_inter_closedBall_le Y 1)

/-- Strict upper-bound characterization for `germCoveringDim`. -/
theorem germCoveringDim_lt_iff {Y : Set E} {d : WithBot ℕ∞} :
    germCoveringDim Y < d ↔ ∃ ε > 0, coveringDim ↥(Y ∩ closedBall 0 ε) < d := by
  refine ⟨fun h ↦ ?_, fun ⟨ε, hε, hlt⟩ ↦ (germCoveringDim_le_coveringDim_inter Y hε).trans_lt hlt⟩
  by_contra hno
  push Not at hno
  exact not_lt_of_ge (le_iInf₂ hno) h

/-- If `germCoveringDim Y < d`, then for any `ε₀ > 0` there is `δ ∈ (0, ε₀]` with
`coveringDim ↥(Y ∩ closedBall 0 δ) < d`. -/
theorem exists_lt_coveringDim_closedBall_of_germCoveringDim_lt {Y : Set E} {d : WithBot ℕ∞}
    (h : germCoveringDim Y < d) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ δ ∈ Ioc (0 : ℝ) ε₀, coveringDim ↥(Y ∩ closedBall 0 δ) < d := by
  obtain ⟨ε, hε, hlt⟩ := germCoveringDim_lt_iff.mp h
  exact ⟨min ε ε₀, ⟨lt_min hε hε₀, min_le_right ε ε₀⟩,
    (coveringDim_inter_closedBall_mono Y (min_le_left ε ε₀)).trans_lt hlt⟩

/-- Restricting `Y` to a closed ball `closedBall 0 ε₀` (`ε₀ > 0`) preserves `germCoveringDim`. -/
@[simp] theorem germCoveringDim_inter_closedBall (Y : Set E) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    germCoveringDim (Y ∩ closedBall 0 ε₀) = germCoveringDim Y := by
  refine le_antisymm (le_iInf₂ fun ε hε ↦ ?_) (le_iInf₂ fun ε hε ↦ ?_)
  · have hδ : 0 < min ε ε₀ := lt_min hε hε₀
    have heq : (Y ∩ closedBall 0 ε₀) ∩ closedBall 0 (min ε ε₀) =
        Y ∩ closedBall 0 (min ε ε₀) := by
      rw [inter_assoc, inter_eq_right.mpr (closedBall_subset_closedBall (min_le_right _ _))]
    exact (germCoveringDim_le_coveringDim_inter _ hδ).trans
      (heq.symm ▸ coveringDim_inter_closedBall_mono Y (min_le_left ε ε₀))
  · have hδ : 0 < min ε ε₀ := lt_min hε hε₀
    have heq : (Y ∩ closedBall 0 ε₀) ∩ closedBall 0 (min ε ε₀) =
        Y ∩ closedBall 0 (min ε ε₀) := by
      rw [inter_assoc, inter_eq_right.mpr (closedBall_subset_closedBall (min_le_right _ _))]
    exact (germCoveringDim_le_coveringDim_inter _ hδ).trans
      (heq ▸ coveringDim_inter_closedBall_mono (Y ∩ closedBall 0 ε₀) (min_le_left ε ε₀))

/-- The empty set has germ covering dimension `⊥`. -/
@[simp] theorem germCoveringDim_empty : germCoveringDim (∅ : Set E) = ⊥ :=
  le_bot_iff.mp <| (germCoveringDim_le_coveringDim (∅ : Set E)).trans
    (coveringDim_of_isEmpty (∅ : Set E)).le

variable [NormedSpace ℝ E]

private lemma coveringDim_cone_inter_closedBall_eq {C : Set E}
    (hC : ∀ c : ℝ, 0 < c → ∀ x ∈ C, c • x ∈ C) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    coveringDim ↥(C ∩ closedBall 0 ε₁) = coveringDim ↥(C ∩ closedBall 0 ε₂) := by
  let a : ℝ := ε₂ / ε₁
  have ha : 0 < a := div_pos hε₂ hε₁
  have hmem₁ {x : E} (hx : x ∈ C ∩ closedBall 0 ε₁) : a • x ∈ C ∩ closedBall 0 ε₂ := by
    refine ⟨hC a ha x hx.1, mem_closedBall_zero_iff.mpr ?_⟩
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    calc a * ‖x‖ ≤ a * ε₁ := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx.2) ha.le
      _ = ε₂ := div_mul_cancel₀ ε₂ hε₁.ne'
  have hmem₂ {y : E} (hy : y ∈ C ∩ closedBall 0 ε₂) : a⁻¹ • y ∈ C ∩ closedBall 0 ε₁ := by
    refine ⟨hC a⁻¹ (inv_pos.mpr ha) y hy.1, mem_closedBall_zero_iff.mpr ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    calc a⁻¹ * ‖y‖ ≤ a⁻¹ * ε₂ :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy.2) (inv_nonneg.mpr ha.le)
      _ = ε₁ := by simp [a, inv_div, div_mul_cancel₀ _ hε₂.ne']
  let e : ↥(C ∩ closedBall 0 ε₁) ≃ₜ ↥(C ∩ closedBall 0 ε₂) :=
    { toFun := fun x ↦ ⟨a • x.1, hmem₁ x.2⟩
      invFun := fun y ↦ ⟨a⁻¹ • y.1, hmem₂ y.2⟩
      left_inv := fun x ↦ Subtype.ext (inv_smul_smul₀ ha.ne' x.1)
      right_inv := fun y ↦ Subtype.ext (smul_inv_smul₀ ha.ne' y.1)
      continuous_toFun :=
        (continuous_const.smul continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuous_const.smul continuous_subtype_val).subtype_mk _ }
  exact e.coveringDim_congr

private lemma germCoveringDim_eq_coveringDim_of_cone {C : Set E}
    (hC : ∀ c : ℝ, 0 < c → ∀ x ∈ C, c • x ∈ C) : germCoveringDim C = coveringDim C := by
  refine le_antisymm (germCoveringDim_le_coveringDim C) (le_iInf₂ fun ε hε ↦ ?_)
  refine coveringDim_le_of_isEmpty_of_forall_nat (fun hbot ↦ ⟨fun x ↦ ?_⟩) fun n hn ↦ ?_
  · have hemp : IsEmpty ↥(C ∩ closedBall 0 ε) := coveringDim_eq_bot_iff.mp hbot
    let c : ℝ := ε / (‖x.1‖ + 1)
    have hc : 0 < c := div_pos hε (by positivity)
    have hnorm : ‖c • x.1‖ ≤ ε := by
      rw [norm_smul, Real.norm_of_nonneg hc.le]
      calc c * ‖x.1‖ = ε * (‖x.1‖ / (‖x.1‖ + 1)) := by dsimp only [c]; ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity : 0 < ‖x.1‖ + 1)).mpr (by linarith)) hε.le
        _ = ε := mul_one ε
    exact hemp.elim ⟨c • x.1, hC c hc x.1 x.2, mem_closedBall_zero_iff.mpr hnorm⟩
  · have hdim_ball : ∀ r : ℝ, 0 < r → HasCoveringDimLT ↥(C ∩ closedBall 0 r) (n + 1) := by
      intro r hr
      refine coveringDim_lt_iff.mp ?_
      rw [coveringDim_cone_inter_closedBall_eq hC hr hε, hn]
      exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n))
    refine hasCoveringDimLT_of_closed_shells
      (continuous_norm.comp continuous_subtype_val) (fun x ↦ norm_nonneg x.1) fun N ↦ ?_
    let S_closed : Set ↥(C ∩ closedBall 0 ((N : ℝ) + 1)) :=
      {y | (N : ℝ) ≤ ‖y.1‖}
    have hS_closed : IsClosed S_closed :=
      isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
    let eN : {x : C | (N : ℝ) ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ (N : ℝ) + 1} ≃ₜ S_closed :=
      { toFun := fun x ↦ ⟨⟨x.1.1, x.1.2, mem_closedBall_zero_iff.mpr x.2.2⟩, x.2.1⟩
        invFun := fun y ↦ ⟨⟨y.1.1, y.1.2.1⟩, y.2, mem_closedBall_zero_iff.mp y.1.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun :=
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
        continuous_invFun :=
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
    exact (eN.hasCoveringDimLT (n + 1)).mpr
      (hS_closed.hasCoveringDimLT (hdim_ball ((N : ℝ) + 1) (by positivity)))

private lemma smul_mem_posTangentConeAt_zero {Y : Set E} {c : ℝ} (hc : 0 < c) {v : E}
    (hv : v ∈ posTangentConeAt Y 0) : c • v ∈ posTangentConeAt Y 0 := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simpa only [smul_zero] using hv
  · have hcv0 : c • v ≠ 0 := smul_ne_zero hc.ne' hv0
    rw [mem_posTangentConeAt_zero_iff_mem_zeroRadiusLink hv0] at hv
    rw [mem_posTangentConeAt_zero_iff_mem_zeroRadiusLink hcv0]
    convert hv using 1
    ext1
    change ‖c • v‖⁻¹ • (c • v) = ‖v‖⁻¹ • v
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul, mul_comm c⁻¹ ‖v‖⁻¹,
      mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- A subset `Y ⊆ E` is a *thin germ* at `0` if
`coveringDim (posTangentConeAt Y 0) < germCoveringDim Y`. -/
@[expose] def IsThinGerm (Y : Set E) : Prop :=
  coveringDim (posTangentConeAt Y 0) < germCoveringDim Y

theorem isThinGerm_def (Y : Set E) :
    IsThinGerm Y = (coveringDim (posTangentConeAt Y 0) < germCoveringDim Y) := rfl

@[grind =] theorem isThinGerm_iff {Y : Set E} :
    IsThinGerm Y ↔ coveringDim (posTangentConeAt Y 0) < germCoveringDim Y := Iff.rfl

/-- Restricting `Y` to a closed ball `closedBall 0 ε₀` (`ε₀ > 0`) preserves `IsThinGerm`. -/
@[simp] theorem isThinGerm_inter_closedBall (Y : Set E) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    IsThinGerm (Y ∩ closedBall 0 ε₀) ↔ IsThinGerm Y := by
  rw [isThinGerm_iff, isThinGerm_iff,
    show posTangentConeAt (Y ∩ closedBall 0 ε₀) 0 = posTangentConeAt Y 0 from
      tangentConeAt_inter_nhds (closedBall_mem_nhds 0 hε₀),
    germCoveringDim_inter_closedBall Y hε₀]

/-- No positive tangent cone at `0` is thin, by idempotence and cone scaling invariance. -/
theorem not_isThinGerm_posTangentConeAt_zero (Y : Set E) : ¬ IsThinGerm (posTangentConeAt Y 0) := by
  rw [isThinGerm_iff, posTangentConeAt_zero_idempotent,
    germCoveringDim_eq_coveringDim_of_cone fun _ hc _ hv ↦ smul_mem_posTangentConeAt_zero hc hv]
  exact lt_irrefl _

/-- The radial cone over any closed subset `L` of the unit sphere is not a thin germ. -/
theorem not_isThinGerm_radialCone {L : Set (sphere (0 : E) 1)} (hL : IsClosed L) :
    ¬ IsThinGerm (radialCone L) := by
  rw [isThinGerm_iff, posTangentConeAt_zero_radialCone hL,
    germCoveringDim_eq_coveringDim_of_cone fun _ hc _ hx ↦ smul_mem_radialCone hc.le hx]
  exact lt_irrefl _

@[simp] theorem not_isThinGerm_empty : ¬ IsThinGerm (∅ : Set E) := by
  rw [isThinGerm_iff, germCoveringDim_empty]; exact not_lt_bot
end ThinGerm

/-! ### Hornic Neighborhoods -/
section HornicNeighborhood
variable {E : Type*} [SeminormedAddCommGroup E]

/-- A subset `U ⊆ E` is a *hornic neighborhood* of `Y` inside `X` if `Y ⊆ U ⊆ X` and
`(1 : EReal) < hausdorffArcDist X Y (closure U)`. -/
@[expose] def IsHornicNeighborhood (X Y U : Set E) : Prop :=
  Y ⊆ U ∧ U ⊆ X ∧ (1 : EReal) < hausdorffArcDist X Y (closure U)

theorem isHornicNeighborhood_def (X Y U : Set E) : IsHornicNeighborhood X Y U =
    (Y ⊆ U ∧ U ⊆ X ∧ (1 : EReal) < hausdorffArcDist X Y (closure U)) :=
  by rw [IsHornicNeighborhood]

@[grind =] theorem isHornicNeighborhood_iff {X Y U : Set E} : IsHornicNeighborhood X Y U ↔
    Y ⊆ U ∧ U ⊆ X ∧ (1 : EReal) < hausdorffArcDist X Y (closure U) :=
  Iff.of_eq (isHornicNeighborhood_def X Y U)

theorem IsHornicNeighborhood.subset_left {X Y U : Set E} (h : IsHornicNeighborhood X Y U) :
    Y ⊆ U := h.1

theorem IsHornicNeighborhood.subset_right {X Y U : Set E} (h : IsHornicNeighborhood X Y U) :
    U ⊆ X := h.2.1

theorem IsHornicNeighborhood.one_lt_hausdorffArcDist {X Y U : Set E}
    (h : IsHornicNeighborhood X Y U) : (1 : EReal) < hausdorffArcDist X Y (closure U) := h.2.2

/-- Enlarging the ambient space `X₁ ⊆ X₂` increases or preserves `hausdorffArcDist`. -/
theorem hausdorffArcDist_mono_ambient {X₁ X₂ : Set E} (hX : X₁ ⊆ X₂) (Y₁ Y₂ : Set E) :
    hausdorffArcDist X₁ Y₁ Y₂ ≤ hausdorffArcDist X₂ Y₁ Y₂ :=
  have h (A B : Set E) : (⨅ (γ₁ : ℝ → E) (_ : IsNormArcIn A γ₁), arcSetTord X₁ γ₁ B) ≤
      ⨅ (γ₁ : ℝ → E) (_ : IsNormArcIn A γ₁), arcSetTord X₂ γ₁ B :=
    iInf₂_mono fun γ₁ _ ↦ iSup₂_mono fun γ₂ _ ↦ innerTord_mono hX γ₁ γ₂
  min_le_min (h Y₁ Y₂) (h Y₂ Y₁)

/-- Monotonicity of `IsHornicNeighborhood` in the ambient space `X`. -/
theorem IsHornicNeighborhood.mono_ambient {X₁ X₂ Y U : Set E} (hX : X₁ ⊆ X₂)
    (h : IsHornicNeighborhood X₁ Y U) : IsHornicNeighborhood X₂ Y U :=
  ⟨h.1, h.2.1.trans hX, h.2.2.trans_le (hausdorffArcDist_mono_ambient hX Y (closure U))⟩

/-- Common hornic neighborhood equivalence between `Y` and `posTangentConeAt Y 0`. -/
theorem isHornicNeighborhood_iff_posTangentConeAt_zero [NormedSpace ℝ E] {X Y U : Set E}
    (hY_sub : Y ∪ posTangentConeAt Y 0 ⊆ U) (hUX : U ⊆ X)
    (hdist : (1 : EReal) < hausdorffArcDist X Y (posTangentConeAt Y 0)) :
    IsHornicNeighborhood X Y U ↔ IsHornicNeighborhood X (posTangentConeAt Y 0) U :=
  ⟨fun h ↦ ⟨subset_union_right.trans hY_sub, hUX,
    (lt_min (by rwa [hausdorffArcDist_comm]) h.one_lt_hausdorffArcDist).trans_le
      (hausdorffArcDist_triangle X (posTangentConeAt Y 0) Y (closure U))⟩,
   fun h ↦ ⟨subset_union_left.trans hY_sub, hUX, (lt_min hdist h.one_lt_hausdorffArcDist).trans_le
      (hausdorffArcDist_triangle X Y (posTangentConeAt Y 0) (closure U))⟩⟩
end HornicNeighborhood

section HornicNeighborhoodNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a Lipschitz normally embedded `X` containing `closure U`, outer hornicity implies
`IsHornicNeighborhood X Y U`. -/
theorem isHornicNeighborhood_of_isLNE_of_one_lt_outer_of_closure_subset {X Y U : Set E}
    (hYU : Y ⊆ U) (hUX : closure U ⊆ X) (hLNE : IsLipschitzNormallyEmbedded X)
    (hout : (1 : EReal) < hausdorffArcDist univ Y (closure U)) : IsHornicNeighborhood X Y U := by
  refine ⟨hYU, subset_closure.trans hUX, hout.trans_eq ?_⟩
  have heq {A B : Set E} (hAX : A ⊆ X) (hBX : B ⊆ X) (γ₁ : ℝ → E) (hγ₁ : IsNormArcIn A γ₁) :
      arcSetTord univ γ₁ B = arcSetTord X γ₁ B := iSup_congr fun γ₂ ↦ iSup_congr fun hγ₂ ↦ by
    rw [innerTord_eq_outerTord_of_isLNE convex_univ.isLipschitzNormallyEmbedded
      (Eventually.of_forall fun _ ↦ mem_univ _) (Eventually.of_forall fun _ ↦ mem_univ _),
      innerTord_eq_outerTord_of_isLNE hLNE (hγ₁.mono hAX).eventually_mem
        (hγ₂.mono hBX).eventually_mem]
  simp only [hausdorffArcDist_def]
  exact congrArg₂ min
    (iInf_congr fun γ₁ ↦ iInf_congr fun hγ₁ ↦ heq (hYU.trans (subset_closure.trans hUX)) hUX γ₁ hγ₁)
    (iInf_congr fun γ₂ ↦ iInf_congr fun hγ₂ ↦ heq hUX (hYU.trans (subset_closure.trans hUX)) γ₂ hγ₂)

/-- On a closed Lipschitz normally embedded `X`, outer hornicity implies `IsHornicNeighborhood`. -/
theorem isHornicNeighborhood_of_isLNE_of_one_lt_outer {X Y U : Set E}
    (hYU : Y ⊆ U) (hUX : U ⊆ X) (hX_closed : IsClosed X) (hLNE : IsLipschitzNormallyEmbedded X)
    (hout : (1 : EReal) < hausdorffArcDist univ Y (closure U)) : IsHornicNeighborhood X Y U :=
  isHornicNeighborhood_of_isLNE_of_one_lt_outer_of_closure_subset hYU
    (hX_closed.closure_subset_iff.mpr hUX) hLNE hout

/-- Unit secant limits `lim_{t → 0⁺} t⁻¹ • γ t` of norm-parametrized arcs in `X` lie in
`zeroRadiusLink X`. -/
theorem mem_zeroRadiusLink_of_isNormArcIn_tendsto {X : Set E} {γ : ℝ → E} {s : E}
    (hγ : IsNormArcIn X γ) (hs : Tendsto (fun t : ℝ ↦ t⁻¹ • γ t) (𝓝[>] 0) (𝓝 s)) :
    ∃ hs_norm : s ∈ sphere (0 : E) 1, (⟨s, hs_norm⟩ : sphere (0 : E) 1) ∈ zeroRadiusLink X := by
  obtain ⟨_, ε, hε, _, hmem⟩ := hγ
  have hnorm_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t⁻¹ • γ t‖ = 1 := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.1.le,
      (hmem t ⟨ht.1.le, ht.2.le⟩).2, inv_mul_cancel₀ ht.1.ne']
  have hs_mem : s ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr
    (tendsto_nhds_unique hs.norm (tendsto_const_nhds.congr' (hnorm_ev.mono fun _ ht ↦ ht.symm)))
  let tseq : ℕ → ℝ := fun n ↦ ε / ((n : ℝ) + 1)
  have ht_pos (n : ℕ) : 0 < tseq n := div_pos hε (by positivity)
  have ht_Icc (n : ℕ) : tseq n ∈ Icc 0 ε :=
    ⟨(ht_pos n).le, div_le_self hε.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have ht0 : Tendsto tseq atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [tseq, div_eq_mul_inv, one_div] using
        (tendsto_const_nhds (x := ε)).mul tendsto_one_div_add_atTop_nhds_zero_nat,
     Eventually.of_forall ht_pos⟩
  let u : ℕ → sphere (0 : E) 1 := fun n ↦ ⟨(tseq n)⁻¹ • γ (tseq n), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (ht_pos n).le,
      (hmem (tseq n) (ht_Icc n)).2, inv_mul_cancel₀ (ht_pos n).ne']⟩
  refine ⟨hs_mem, mem_closure_iff_seq_limit.mpr ⟨fun n ↦ (u n, tseq n), fun n ↦ ⟨⟨?_, fun h0 ↦
    (ht_pos n).ne' <| by
      have hn := (hmem (tseq n) (ht_Icc n)).2
      rw [show polarMap E (u n, tseq n) = γ (tseq n) by
        simp [polarMap_apply, u, smul_inv_smul₀ (ht_pos n).ne']] at h0
      rw [mem_singleton_iff.mp h0, norm_zero] at hn; exact hn.symm⟩, trivial, ht_pos n⟩,
    (tendsto_subtype_rng.mpr (hs.comp ht0)).prodMk_nhds (tendsto_nhds_of_tendsto_nhdsWithin ht0)⟩⟩
  simpa [polarMap_apply, u, smul_inv_smul₀ (ht_pos n).ne'] using (hmem (tseq n) (ht_Icc n)).1

/-- If `1 < outerTord γ₁ γ₂` and `t⁻¹ • γ₁ t → v` along `𝓝[>] 0`, then `t⁻¹ • γ₂ t → v` along
`𝓝[>] 0` as well. -/
theorem tendsto_unit_of_one_lt_outerTord {γ₁ γ₂ : ℝ → E} {v : E}
    (hord : (1 : EReal) < outerTord γ₁ γ₂)
    (h₁ : Tendsto (fun t : ℝ ↦ t⁻¹ • γ₁ t) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • γ₂ t) (𝓝[>] 0) (𝓝 v) := by
  obtain ⟨β, h1β, C, hC⟩ := exists_gt_eventually_le_of_coe_lt_orderAtZero hord
  have hdiff : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • γ₂ t - t⁻¹ • γ₁ t‖) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (g := fun t : ℝ ↦ (C : ℝ) * t ^ (β - 1))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [self_mem_nhdsWithin, hC] with t ht hCt
          rw [edist_comm, edist_dist, dist_eq_norm, ENNReal.ofReal_le_iff_le_toReal (by finiteness),
            ENNReal.toReal_mul, ENNReal.coe_toReal,
            ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le β)] at hCt
          calc ‖t⁻¹ • γ₂ t - t⁻¹ • γ₁ t‖ = t⁻¹ * ‖γ₂ t - γ₁ t‖ := by
                rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg ht.le]
            _ ≤ t⁻¹ * ((C : ℝ) * t ^ β) := mul_le_mul_of_nonneg_left hCt (inv_nonneg.mpr ht.le)
            _ = (C : ℝ) * t ^ (β - 1) := by
                rw [Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv]; ring)
      (by simpa only [Real.zero_rpow (sub_pos.mpr h1β).ne', mul_zero] using
            ((Real.continuousAt_rpow_const 0 (β - 1)
              (Or.inr (sub_pos.mpr h1β).le)).tendsto.mono_left nhdsWithin_le_nhds).const_mul
              (C : ℝ))
  simpa only [add_zero, add_sub_cancel] using h₁.add (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff)

/-- If `IsHornicNeighborhood X Y U` and every unit direction in `zeroRadiusLink (closure U)` is
attained by a norm-parametrized arc in `closure U`, then
`zeroRadiusLink (closure U) = zeroRadiusLink Y`. -/
theorem zeroRadiusLink_closure_eq_of_isHornicNeighborhood {X Y U : Set E}
    (hHorn : IsHornicNeighborhood X Y U)
    (hU_arcs : ∀ v ∈ zeroRadiusLink (closure U), ∃ γ, IsNormArcIn (closure U) γ ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ • γ t) (𝓝[>] 0) (𝓝 (v : E))) :
    zeroRadiusLink (closure U) = zeroRadiusLink Y := by
  refine Subset.antisymm (fun v hv ↦ ?_)
    (zeroRadiusLink_mono (hHorn.subset_left.trans subset_closure))
  obtain ⟨γ, hγU, hγ_tend⟩ := hU_arcs v hv
  obtain ⟨δ, hδ⟩ := lt_iSup_iff.mp
    (hHorn.one_lt_hausdorffArcDist.trans_le ((min_le_right _ _).trans (iInf₂_le γ hγU)))
  obtain ⟨hδY, h1_lt⟩ := lt_iSup_iff.mp hδ
  exact (mem_zeroRadiusLink_of_isNormArcIn_tendsto hδY
    (tendsto_unit_of_one_lt_outerTord (h1_lt.trans_le (innerTord_le_outerTord X γ δ)) hγ_tend)).2

/-- In a proper real normed space, if `IsHornicNeighborhood X Y U` with
`(0 : E) ∈ closure (closure U \ {0})` and every unit direction in `zeroRadiusLink (closure U)` is
attained by a norm-parametrized arc in `closure U`, then
`posTangentConeAt (closure U) 0 = posTangentConeAt Y 0`. -/
theorem posTangentConeAt_closure_eq_of_isHornicNeighborhood [ProperSpace E] {X Y U : Set E}
    (hHorn : IsHornicNeighborhood X Y U) (h0 : (0 : E) ∈ closure (closure U \ {0}))
    (hU_arcs : ∀ v ∈ zeroRadiusLink (closure U), ∃ γ, IsNormArcIn (closure U) γ ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ • γ t) (𝓝[>] 0) (𝓝 (v : E))) :
    posTangentConeAt (closure U) 0 = posTangentConeAt Y 0 := by
  have hlink := zeroRadiusLink_closure_eq_of_isHornicNeighborhood hHorn hU_arcs
  have h0Y : (0 : E) ∈ closure (Y \ {0}) := by
    rwa [zero_mem_closure_sdiff_iff_zeroRadiusLink_nonempty, ← hlink,
      ← zero_mem_closure_sdiff_iff_zeroRadiusLink_nonempty]
  rw [posTangentConeAt_zero_eq_radialCone_zeroRadiusLink h0,
    posTangentConeAt_zero_eq_radialCone_zeroRadiusLink h0Y, hlink]
end HornicNeighborhoodNormed

/-! ### Link-Homotopies, Fast Cycles, Fast Loops, and Fast-Cycle Homotopy Types -/
section FastCycles
variable {E : Type*} [NormedAddCommGroup E]

/-- A *link-homotopy* of `Y` inside `X` is a continuous family on `Y × [0, 1]` starting at `id_Y`,
remaining inside `X`, and preserving small spherical links `germLink Y ε → germLink X ε`. -/
@[expose] def IsLinkHomotopy (X Y : Set E) (Φ : E → unitInterval → E) : Prop :=
  ContinuousOn (Function.uncurry Φ) (Y ×ˢ univ) ∧ (∀ y ∈ Y, Φ y 0 = y) ∧
    (∀ y ∈ Y, ∀ t : unitInterval, Φ y t ∈ X) ∧ ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      ∀ y ∈ germLink Y ε, ∀ t : unitInterval, Φ y t ∈ germLink X ε

theorem isLinkHomotopy_def (X Y : Set E) (Φ : E → unitInterval → E) : IsLinkHomotopy X Y Φ =
    (ContinuousOn (Function.uncurry Φ) (Y ×ˢ univ) ∧ (∀ y ∈ Y, Φ y 0 = y) ∧
      (∀ y ∈ Y, ∀ t : unitInterval, Φ y t ∈ X) ∧ ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        ∀ y ∈ germLink Y ε, ∀ t : unitInterval, Φ y t ∈ germLink X ε) := rfl

@[grind =] theorem isLinkHomotopy_iff {X Y : Set E} {Φ : E → unitInterval → E} :
    IsLinkHomotopy X Y Φ ↔ ContinuousOn (Function.uncurry Φ) (Y ×ˢ univ) ∧
      (∀ y ∈ Y, Φ y 0 = y) ∧ (∀ y ∈ Y, ∀ t : unitInterval, Φ y t ∈ X) ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ y ∈ germLink Y ε,
        ∀ t : unitInterval, Φ y t ∈ germLink X ε := Iff.rfl

/-- Enlarging the ambient space `X₁ ⊆ X₂` preserves `IsLinkHomotopy`. -/
theorem IsLinkHomotopy.mono_ambient {X₁ X₂ Y : Set E} {Φ : E → unitInterval → E}
    (hX : X₁ ⊆ X₂) (h : IsLinkHomotopy X₁ Y Φ) : IsLinkHomotopy X₂ Y Φ :=
  let ⟨hc, h0, hm, ε₀, hε₀, hl⟩ := h
  ⟨hc, h0, fun y hy t ↦ hX (hm y hy t), ε₀, hε₀,
    fun ε hε y hy t ↦ germLink_mono hX ε (hl ε hε y hy t)⟩

/-- A *hornic link-homotopy* of `Y` inside `X` is a link-homotopy `Φ` whose trace on `Y × [0, 1]`
remains inside some hornic neighborhood `U` of `Y` in `X`. -/
@[expose] def IsHornicLinkHomotopy (X Y : Set E) (Φ : E → unitInterval → E) : Prop :=
  IsLinkHomotopy X Y Φ ∧ ∃ U, IsHornicNeighborhood X Y U ∧ ∀ y ∈ Y, ∀ t : unitInterval, Φ y t ∈ U

theorem isHornicLinkHomotopy_def (X Y : Set E) (Φ : E → unitInterval → E) :
    IsHornicLinkHomotopy X Y Φ = (IsLinkHomotopy X Y Φ ∧
      ∃ U, IsHornicNeighborhood X Y U ∧ ∀ y ∈ Y, ∀ t : unitInterval, Φ y t ∈ U) := rfl

@[grind =] theorem isHornicLinkHomotopy_iff {X Y : Set E} {Φ : E → unitInterval → E} :
    IsHornicLinkHomotopy X Y Φ ↔ IsLinkHomotopy X Y Φ ∧ ∃ U, IsHornicNeighborhood X Y U ∧
      ∀ y ∈ Y, ∀ t : unitInterval, Φ y t ∈ U := Iff.rfl

/-- Enlarging the ambient space `X₁ ⊆ X₂` preserves `IsHornicLinkHomotopy`. -/
theorem IsHornicLinkHomotopy.mono_ambient {X₁ X₂ Y : Set E} {Φ : E → unitInterval → E}
    (hX : X₁ ⊆ X₂) (h : IsHornicLinkHomotopy X₁ Y Φ) : IsHornicLinkHomotopy X₂ Y Φ :=
  let ⟨hlink, U, hU, hmem⟩ := h; ⟨hlink.mono_ambient hX, U, hU.mono_ambient hX, hmem⟩

variable [NormedSpace ℝ E]

/-- A subset `Y ⊆ X` is a *fast cycle* in `X` if `Y` is a thin germ inside `X` admitting no
radius `ε₀ > 0` and norm-preserving hornic link-homotopy of `Y ∩ closedBall 0 ε₀` in `X` onto a
non-thin germ `(fun y ↦ Φ y 1) '' (Y ∩ closedBall 0 ε₀)`. -/
@[expose] def IsFastCycle (X Y : Set E) : Prop :=
  IsThinGerm Y ∧ Y ⊆ X ∧
    ¬ ∃ (ε₀ : ℝ) (Φ : E → unitInterval → E), 0 < ε₀ ∧
      IsHornicLinkHomotopy X (Y ∩ closedBall 0 ε₀) Φ ∧
      (∀ y ∈ Y ∩ closedBall 0 ε₀, ∀ t : unitInterval, ‖Φ y t‖ = ‖y‖) ∧
      ¬ IsThinGerm ((fun y ↦ Φ y 1) '' (Y ∩ closedBall 0 ε₀))

theorem isFastCycle_def (X Y : Set E) : IsFastCycle X Y = (IsThinGerm Y ∧ Y ⊆ X ∧
    ¬ ∃ (ε₀ : ℝ) (Φ : E → unitInterval → E), 0 < ε₀ ∧
      IsHornicLinkHomotopy X (Y ∩ closedBall 0 ε₀) Φ ∧
      (∀ y ∈ Y ∩ closedBall 0 ε₀, ∀ t : unitInterval, ‖Φ y t‖ = ‖y‖) ∧
      ¬ IsThinGerm ((fun y ↦ Φ y 1) '' (Y ∩ closedBall 0 ε₀))) := rfl

@[grind =] theorem isFastCycle_iff {X Y : Set E} : IsFastCycle X Y ↔ IsThinGerm Y ∧ Y ⊆ X ∧
    ¬ ∃ (ε₀ : ℝ) (Φ : E → unitInterval → E), 0 < ε₀ ∧
      IsHornicLinkHomotopy X (Y ∩ closedBall 0 ε₀) Φ ∧
      (∀ y ∈ Y ∩ closedBall 0 ε₀, ∀ t : unitInterval, ‖Φ y t‖ = ‖y‖) ∧
      ¬ IsThinGerm ((fun y ↦ Φ y 1) '' (Y ∩ closedBall 0 ε₀)) := Iff.rfl

/-- Ambient antitonicity of fast cycles. -/
theorem IsFastCycle.anti_ambient {X₁ X₂ Y : Set E} (hYX₁ : Y ⊆ X₁) (hX : X₁ ⊆ X₂)
    (h : IsFastCycle X₂ Y) : IsFastCycle X₁ Y :=
  ⟨h.1, hYX₁, fun ⟨ε₀, Φ, hε₀, hΦ, hnorm, hnt⟩ ↦
    h.2.2 ⟨ε₀, Φ, hε₀, hΦ.mono_ambient hX, hnorm, hnt⟩⟩

/-- Obstruction criterion for fast cycles. -/
theorem IsFastCycle.of_no_link_deformation {X Y : Set E} (hthin : IsThinGerm Y) (hYX : Y ⊆ X)
    (hobs : ∀ (ε₀ : ℝ) (Φ : E → unitInterval → E), 0 < ε₀ →
      IsLinkHomotopy X (Y ∩ closedBall 0 ε₀) Φ →
      (∀ y ∈ Y ∩ closedBall 0 ε₀, ∀ t : unitInterval, ‖Φ y t‖ = ‖y‖) →
      IsThinGerm ((fun y ↦ Φ y 1) '' (Y ∩ closedBall 0 ε₀))) : IsFastCycle X Y :=
  ⟨hthin, hYX, fun ⟨ε₀, Φ, hε₀, hΦ, hnorm, hnot⟩ ↦ hnot (hobs ε₀ Φ hε₀ hΦ.1 hnorm)⟩

/-- A *fast loop* in `X` is a fast cycle `Y ⊆ X` whose small spherical links `germLink Y ε` are
homeomorphic to `Circle` for all sufficiently small `ε > 0`. -/
@[expose] def IsFastLoop (X Y : Set E) : Prop :=
  IsFastCycle X Y ∧ ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, Nonempty (germLink Y ε ≃ₜ Circle)

theorem isFastLoop_def (X Y : Set E) : IsFastLoop X Y = (IsFastCycle X Y ∧
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, Nonempty (germLink Y ε ≃ₜ Circle)) := rfl

@[grind =] theorem isFastLoop_iff {X Y : Set E} : IsFastLoop X Y ↔ IsFastCycle X Y ∧
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, Nonempty (germLink Y ε ≃ₜ Circle) := Iff.rfl

/-- Ambient antitonicity of fast loops. -/
theorem IsFastLoop.anti_ambient {X₁ X₂ Y : Set E} (hYX₁ : Y ⊆ X₁) (hX : X₁ ⊆ X₂)
    (h : IsFastLoop X₂ Y) : IsFastLoop X₁ Y := ⟨h.1.anti_ambient hYX₁ hX, h.2⟩

/-- A fast cycle `Y ⊆ X` *has fast-cycle homotopy type `Z`* if there exists a hornic link-homotopy
`Φ` of `Y` in `X` whose time-`1` image has small spherical links homotopy equivalent to `Z`. -/
@[expose] def HasFastCycleHomotopyType (X Y : Set E) (Z : Type*) [TopologicalSpace Z] : Prop :=
  IsFastCycle X Y ∧ ∃ Φ, IsHornicLinkHomotopy X Y Φ ∧ ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀,
    Nonempty (ContinuousMap.HomotopyEquiv (germLink ((fun y ↦ Φ y 1) '' Y) ε) Z)

theorem hasFastCycleHomotopyType_def (X Y : Set E) (Z : Type*) [TopologicalSpace Z] :
    HasFastCycleHomotopyType X Y Z = (IsFastCycle X Y ∧ ∃ Φ, IsHornicLinkHomotopy X Y Φ ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        Nonempty (ContinuousMap.HomotopyEquiv (germLink ((fun y ↦ Φ y 1) '' Y) ε) Z)) := rfl

@[grind =] theorem hasFastCycleHomotopyType_iff {X Y : Set E} {Z : Type*} [TopologicalSpace Z] :
    HasFastCycleHomotopyType X Y Z ↔ IsFastCycle X Y ∧ ∃ Φ, IsHornicLinkHomotopy X Y Φ ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        Nonempty (ContinuousMap.HomotopyEquiv (germLink ((fun y ↦ Φ y 1) '' Y) ε) Z) := Iff.rfl

/-- Post-composition of `HasFastCycleHomotopyType` with a homotopy equivalence `Z₁ ≃ₕ Z₂`. -/
theorem HasFastCycleHomotopyType.trans_homotopyEquiv {X Y : Set E}
    {Z₁ : Type*} [TopologicalSpace Z₁] {Z₂ : Type*} [TopologicalSpace Z₂]
    (h : HasFastCycleHomotopyType X Y Z₁) (e : ContinuousMap.HomotopyEquiv Z₁ Z₂) :
    HasFastCycleHomotopyType X Y Z₂ :=
  let ⟨hfast, Φ, hΦ, ε₀, hε₀, he⟩ := h
  ⟨hfast, Φ, hΦ, ε₀, hε₀, fun ε hε ↦ let ⟨eε⟩ := he ε hε; ⟨eε.trans e⟩⟩
end FastCycles

/-! ### Vanishing Rate of a Subgerm -/
section VanishingRateSeminormed
variable {E : Type*} [SeminormedAddCommGroup E]

private lemma ereal_le_of_forall_real_lt {x y : EReal}
    (h : ∀ α : ℝ, (α : EReal) < x → (α : EReal) ≤ y) : x ≤ y := by
  by_contra hxy; obtain ⟨α, h1, h2⟩ := EReal.exists_between_coe_real (lt_of_not_ge hxy)
  exact not_le_of_gt h1 (h α h2)

/-- For any norm-parametrized arc `γ` on `[0, ε]` (`ε > 0`) in `Y` (`Y ⊆ X`), its trace
`γ '' Icc 0 ε` satisfies `arcDiam X Y ≤ hausdorffArcDist X Y (γ '' Icc 0 ε)`. -/
theorem arcDiam_le_hausdorffArcDist_arc_image {X Y : Set E} (hYX : Y ⊆ X) {γ : ℝ → E}
    {ε : ℝ} (hε : 0 < ε) (hcont : ContinuousOn γ (Icc 0 ε)) (h0 : γ 0 = 0)
    (hmem : ∀ t ∈ Icc 0 ε, γ t ∈ Y ∧ ‖γ t‖ = t) :
    arcDiam X Y ≤ hausdorffArcDist X Y (γ '' Icc 0 ε) := by
  have hγA : IsNormArcIn (γ '' Icc 0 ε) γ :=
    ⟨h0, ε, hε, hcont, fun t ht ↦ ⟨⟨t, ht, rfl⟩, (hmem t ht).2⟩⟩
  have hAY : γ '' Icc 0 ε ⊆ Y := by rintro _ ⟨t, ht, rfl⟩; exact (hmem t ht).1
  refine le_min (le_iInf₂ fun δ hδ ↦ (iInf₂_le δ hδ).trans
    ((iInf₂_le γ (hγA.mono hAY)).trans (le_iSup₂_of_le γ hγA le_rfl)))
    (le_iInf₂ fun δ ⟨_, ε', hε', _, hδmem⟩ ↦ ?_)
  have hδ_eq : δ =ᶠ[𝓝[>] (0 : ℝ)] γ := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε hε')] with t ht
    rcases (hδmem t ⟨ht.1.le, (ht.2.trans_le (min_le_right _ _)).le⟩).1 with ⟨s, hs, hsγ⟩
    rw [← hsγ, ← (hmem s hs).2, hsγ,
      (hδmem t ⟨ht.1.le, (ht.2.trans_le (min_le_right _ _)).le⟩).2]
  have hev : (fun t ↦ innerEDistOn X (δ t) (γ t)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ 0 := by
    filter_upwards [hδ_eq, (hγA.mono (hAY.trans hYX)).eventually_mem] with t hteq htX
    rw [hteq, innerEDistOn_self_of_mem htX]
  refine le_trans ?_ (le_iSup₂_of_le γ (hγA.mono hAY) le_rfl)
  rw [innerTord_def, orderAtZero_congr_eventually hev, orderAtZero_zero]; exact le_top

/-- If `hausdorffArcDist X Y Y' ≤ arcDiam X Y'`, then `hausdorffArcDist X Y Y' ≤ arcDiam X Y`. -/
theorem hausdorffArcDist_le_arcDiam_of_le_arcDiam {X Y Y' : Set E}
    (hY' : hausdorffArcDist X Y Y' ≤ arcDiam X Y') : hausdorffArcDist X Y Y' ≤ arcDiam X Y := by
  refine le_iInf₂ fun δ₁ hδ₁ ↦ le_iInf₂ fun δ₂ hδ₂ ↦ ereal_le_of_forall_real_lt fun α hα ↦ ?_
  have hget (δ : ℝ → E) (hδ : IsNormArcIn Y δ) :
      ∃ γ, IsNormArcIn Y' γ ∧ (α : EReal) < innerTord X δ γ := by
    simpa only [arcSetTord_def, lt_iSup_iff, exists_prop] using
      hα.trans_le ((min_le_left _ _).trans (iInf₂_le δ hδ))
  obtain ⟨γ₁, hγ₁Y', hαγ₁⟩ := hget δ₁ hδ₁; obtain ⟨γ₂, hγ₂Y', hαγ₂⟩ := hget δ₂ hδ₂
  have h12 := hα.le.trans (hY'.trans ((iInf₂_le γ₁ hγ₁Y').trans (iInf₂_le γ₂ hγ₂Y')))
  rw [innerTord_comm X δ₂ γ₂] at hαγ₂
  exact (le_min ((le_min hαγ₁.le h12).trans (innerTord_triangle X δ₁ γ₁ γ₂))
    hαγ₂.le).trans (innerTord_triangle X δ₁ γ₂ δ₂)

/-- If a pivot curve `γ₀` satisfies `hausdorffArcDist X Y Y' ≤ innerTord X δ γ₀` for every
norm-parametrized arc `δ` in `Y`, then `hausdorffArcDist X Y Y' ≤ arcDiam X Y`. -/
theorem hausdorffArcDist_le_arcDiam_of_pivot {X Y Y' : Set E} {γ₀ : ℝ → E}
    (hbound : ∀ δ, IsNormArcIn Y δ → hausdorffArcDist X Y Y' ≤ innerTord X δ γ₀) :
    hausdorffArcDist X Y Y' ≤ arcDiam X Y :=
  le_iInf₂ fun δ₁ hδ₁ ↦ le_iInf₂ fun δ₂ hδ₂ ↦ by
    have h2 := hbound δ₂ hδ₂; rw [innerTord_comm X δ₂ γ₀] at h2
    exact (le_min (hbound δ₁ hδ₁) h2).trans (innerTord_triangle X δ₁ γ₀ δ₂)
end VanishingRateSeminormed

/-- If `Y' ⊆ X` has subsingleton spherical links `germLink Y' r` for all sufficiently small
`r > 0`, then any two norm-parametrized arcs in `Y'` coincide near `0⁺`, so `arcDiam X Y' = ⊤`. -/
theorem arcDiam_eq_top_of_eventually_subsingleton_germLink {E : Type*} [NormedAddCommGroup E]
    {X Y' : Set E} (hY'X : Y' ⊆ X)
    (hsub : ∃ ε > 0, ∀ r ∈ Ioo (0 : ℝ) ε, (germLink Y' r).Subsingleton) :
    arcDiam X Y' = ⊤ := by
  obtain ⟨ε, hε, hlinks⟩ := hsub
  refine eq_top_iff.mpr (le_iInf₂ fun γ₁ ⟨_, ε₁, hε₁, _, hmem₁⟩ ↦
    le_iInf₂ fun γ₂ ⟨_, ε₂, hε₂, _, hmem₂⟩ ↦ ?_)
  have hev : (fun t ↦ innerEDistOn X (γ₁ t) (γ₂ t)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε (lt_min hε₁ hε₂))] with t ht
    have ht₁ : t ∈ Icc 0 ε₁ :=
      ⟨ht.1.le, (ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le⟩
    have ht₂ : t ∈ Icc 0 ε₂ :=
      ⟨ht.1.le, (ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le⟩
    have heq : γ₁ t = γ₂ t :=
      (hlinks t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
        (mem_germLink_iff.mpr (hmem₁ t ht₁)) (mem_germLink_iff.mpr (hmem₂ t ht₂))
    rw [heq, innerEDistOn_self_of_mem (hY'X (hmem₂ t ht₂).1)]
  rw [innerTord_def, orderAtZero_congr_eventually hev, orderAtZero_zero]

section VanishingRate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inner *vanishing rate* of `Y` relative to `X`, defined in `EReal` as the supremum of
`hausdorffArcDist X Y Y'` over all non-thin subsets `Y' ⊆ Y` admitting at least one
norm-parametrized arc. -/
@[expose] noncomputable def vanishingRate (X Y : Set E) : EReal :=
  ⨆ (Y' : Set E) (_ : Y' ⊆ Y) (_ : ¬ IsThinGerm Y') (_ : ∃ γ, IsNormArcIn Y' γ),
    hausdorffArcDist X Y Y'

theorem vanishingRate_def (X Y : Set E) : vanishingRate X Y =
    ⨆ (Y' : Set E) (_ : Y' ⊆ Y) (_ : ¬ IsThinGerm Y') (_ : ∃ γ, IsNormArcIn Y' γ),
      hausdorffArcDist X Y Y' := rfl

theorem hausdorffArcDist_le_vanishingRate {X Y Y' : Set E} (hY' : Y' ⊆ Y)
    (hnt : ¬ IsThinGerm Y') (harc : ∃ γ, IsNormArcIn Y' γ) :
    hausdorffArcDist X Y Y' ≤ vanishingRate X Y :=
  le_iSup₂_of_le Y' hY' (le_iSup₂_of_le hnt harc le_rfl)

@[grind =] theorem vanishingRate_le_iff {X Y : Set E} {b : EReal} :
    vanishingRate X Y ≤ b ↔ ∀ Y', Y' ⊆ Y → ¬ IsThinGerm Y' → (∃ γ, IsNormArcIn Y' γ) →
      hausdorffArcDist X Y Y' ≤ b := by
  simp only [vanishingRate_def, iSup_le_iff]

@[simp] theorem vanishingRate_empty (X : Set E) : vanishingRate X ∅ = ⊥ :=
  le_bot_iff.mp <| vanishingRate_le_iff.mpr fun _ hY' _ ⟨_, _, ε, hε, _, hmem⟩ ↦
    absurd (hY' (hmem ε (right_mem_Icc.mpr hε.le)).1) (notMem_empty _)

@[simp] theorem vanishingRate_singleton_zero (X : Set E) : vanishingRate X {0} = ⊥ :=
  le_bot_iff.mp <| vanishingRate_le_iff.mpr fun _ hY' _ ⟨_, _, ε, hε, _, hmem⟩ ↦ by
    obtain ⟨hm, hn⟩ := hmem ε (right_mem_Icc.mpr hε.le)
    rw [mem_singleton_iff.mp (hY' hm), norm_zero] at hn; exact absurd hn hε.ne

/-- Monotonicity of `vanishingRate` in the ambient space `X`. -/
theorem vanishingRate_mono_ambient {X₁ X₂ : Set E} (hX : X₁ ⊆ X₂) (Y : Set E) :
    vanishingRate X₁ Y ≤ vanishingRate X₂ Y :=
  iSup₂_mono fun Y' _ ↦ iSup₂_mono fun _ _ ↦ hausdorffArcDist_mono_ambient hX Y Y'

/-- If `Y ⊆ X` contains a norm-parametrized arc `γ` on `[0, ε]` (`ε > 0`) with non-thin trace
`γ '' Icc 0 ε`, then `arcDiam X Y ≤ vanishingRate X Y`. -/
theorem arcDiam_le_vanishingRate_of_exists_nonThin_arc {X Y : Set E} (hYX : Y ⊆ X)
    {γ : ℝ → E} {ε : ℝ} (hε : 0 < ε) (hcont : ContinuousOn γ (Icc 0 ε)) (h0 : γ 0 = 0)
    (hmem : ∀ t ∈ Icc 0 ε, γ t ∈ Y ∧ ‖γ t‖ = t) (hnt : ¬ IsThinGerm (γ '' Icc 0 ε)) :
    arcDiam X Y ≤ vanishingRate X Y :=
  (arcDiam_le_hausdorffArcDist_arc_image hYX hε hcont h0 hmem).trans
    (hausdorffArcDist_le_vanishingRate (by rintro _ ⟨t, ht, rfl⟩; exact (hmem t ht).1) hnt
      ⟨γ, h0, ε, hε, hcont, fun t ht ↦ ⟨⟨t, ht, rfl⟩, (hmem t ht).2⟩⟩)

/-- Upper bound `vanishingRate X Y ≤ arcDiam X Y` when every arc-bearing non-thin subgerm
`Y' ⊆ Y` has subsingleton spherical links `germLink Y' r` for all sufficiently small `r > 0`. -/
theorem vanishingRate_le_arcDiam_of_forall_subsingleton_germLink {X Y : Set E} (hYX : Y ⊆ X)
    (hbranch : ∀ Y', Y' ⊆ Y → ¬ IsThinGerm Y' → (∃ γ, IsNormArcIn Y' γ) →
      ∃ ε > 0, ∀ r ∈ Ioo (0 : ℝ) ε, (germLink Y' r).Subsingleton) :
    vanishingRate X Y ≤ arcDiam X Y := by
  rw [vanishingRate_le_iff]
  intro Y' hY' hnt harc
  have hdiam : arcDiam X Y' = ⊤ :=
    arcDiam_eq_top_of_eventually_subsingleton_germLink (hY'.trans hYX) (hbranch Y' hY' hnt harc)
  exact hausdorffArcDist_le_arcDiam_of_le_arcDiam (hdiam ▸ le_top)

/-- Equality `vanishingRate X Y = arcDiam X Y` when `Y ⊆ X` contains a norm-parametrized arc with
non-thin trace and every arc-bearing non-thin subgerm `Y' ⊆ Y` has eventually subsingleton small
spherical links. -/
theorem vanishingRate_eq_arcDiam_of_forall_subsingleton_germLink {X Y : Set E} (hYX : Y ⊆ X)
    {γ : ℝ → E} {ε : ℝ} (hε : 0 < ε) (hcont : ContinuousOn γ (Icc 0 ε)) (h0 : γ 0 = 0)
    (hmem : ∀ t ∈ Icc 0 ε, γ t ∈ Y ∧ ‖γ t‖ = t) (hnt : ¬ IsThinGerm (γ '' Icc 0 ε))
    (hbranch : ∀ Y', Y' ⊆ Y → ¬ IsThinGerm Y' → (∃ γ', IsNormArcIn Y' γ') →
      ∃ δ > 0, ∀ r ∈ Ioo (0 : ℝ) δ, (germLink Y' r).Subsingleton) :
    vanishingRate X Y = arcDiam X Y :=
  le_antisymm (vanishingRate_le_arcDiam_of_forall_subsingleton_germLink hYX hbranch)
    (arcDiam_le_vanishingRate_of_exists_nonThin_arc hYX hε hcont h0 hmem hnt)

private example :
    vanishingRate (Ici (0 : ℝ)) (Ici (0 : ℝ)) = arcDiam (Ici (0 : ℝ)) (Ici (0 : ℝ)) := by
  have hcone : Ici (0 : ℝ) = radialCone ({⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩} :
      Set (sphere (0 : ℝ) 1)) := by
    ext x; rw [mem_Ici, mem_radialCone_iff]
    exact ⟨fun hx ↦ ⟨⟨1, _⟩, rfl, x, hx, by simp⟩, fun ⟨_, hs, r, hr, hx⟩ ↦ by
      rw [mem_singleton_iff.mp hs] at hx; simpa [← hx] using hr⟩
  have heq : (id '' Icc (0 : ℝ) 1) = Ici (0 : ℝ) ∩ closedBall (0 : ℝ) 1 := by
    rw [image_id]
    ext x
    simp only [mem_Icc, mem_inter_iff, mem_Ici, mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, ⟨by linarith, h1⟩⟩, fun ⟨h0, _, h1⟩ ↦ ⟨h0, h1⟩⟩
  refine vanishingRate_eq_arcDiam_of_forall_subsingleton_germLink Subset.rfl one_pos
    continuousOn_id rfl (fun t ht ↦ ⟨ht.1, Real.norm_of_nonneg ht.1⟩) ?_ fun Y' hY' _ _ ↦
      ⟨1, one_pos, fun r _ x hx y hy ↦ ?_⟩
  · rw [heq, isThinGerm_inter_closedBall _ one_pos, hcone]
    exact not_isThinGerm_radialCone isClosed_singleton
  · obtain ⟨hxY', hxn⟩ := mem_germLink_iff.mp hx
    obtain ⟨hyY', hyn⟩ := mem_germLink_iff.mp hy
    have hx0 : 0 ≤ x := hY' hxY'
    have hy0 : 0 ≤ y := hY' hyY'
    rw [Real.norm_of_nonneg hx0] at hxn
    rw [Real.norm_of_nonneg hy0] at hyn
    exact hxn.trans hyn.symm
end VanishingRate

section VanishingRateInvariance

private lemma rpow_le_max_mul_rpow {a b x y β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (hlo : a * y ≤ x) (hhi : x ≤ b * y) :
    x ^ β ≤ max (a ^ β) (b ^ β) * y ^ β := by
  rcases le_total 0 β with hβ | hβ
  · exact (Real.rpow_le_rpow hx.le hhi hβ).trans_eq (Real.mul_rpow hb.le hy.le) |>.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy.le β))
  · exact (Real.rpow_le_rpow_of_nonpos (mul_pos ha hy) hlo hβ).trans_eq
      (Real.mul_rpow ha.le hy.le) |>.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy.le β))

private lemma orderAtZero_comp_of_biLipschitz {f : ℝ → ℝ≥0∞} {s : ℝ → ℝ} {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (hs_cont : ContinuousOn s (Icc 0 ε)) (hs0 : s 0 = 0)
    (hs_bound : ∀ t ∈ Ioc 0 ε, a * t ≤ s t ∧ s t ≤ b * t) :
    orderAtZero (fun t ↦ f (s t)) = orderAtZero f := by
  have hle {g₁ g₂ : ℝ → ℝ≥0∞} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
      (hmono : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r, 0 < r ∧ g₁ t = g₂ r ∧ c * t ≤ r ∧ r ≤ d * t) :
      orderAtZero g₂ ≤ orderAtZero g₁ := ereal_le_of_forall_real_lt fun α hα ↦ by
    obtain ⟨β, hαβ, C, hC⟩ := exists_gt_eventually_le_of_coe_lt_orderAtZero hα
    obtain ⟨δ, hδ, hC_lt⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hC
    refine (EReal.coe_lt_coe_iff.mpr hαβ).le.trans (coe_le_orderAtZero_of_eventually_le
      (C := C * Real.toNNReal (max (c ^ β) (d ^ β))) ?_)
    filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hd), hmono] with t ht ⟨r, hr, hgeq, hlo, hhi⟩
    rw [hgeq]
    refine (hC_lt ⟨hr, hhi.trans_lt ((mul_lt_mul_of_pos_left ht.2 hd).trans_eq
      (mul_div_cancel₀ δ hd.ne'))⟩).trans ?_
    rw [ENNReal.coe_mul, mul_assoc, show (↑(Real.toNNReal (max (c ^ β) (d ^ β))) : ℝ≥0∞) =
      ENNReal.ofReal (max (c ^ β) (d ^ β)) from rfl]
    exact mul_right_mono ((ENNReal.ofReal_le_ofReal (rpow_le_max_mul_rpow hc hd hr ht.1 hlo hhi))
      |>.trans_eq (ENNReal.ofReal_mul (le_max_of_le_left (Real.rpow_nonneg hc.le _))))
  refine le_antisymm (hle (inv_pos.mpr hb) (inv_pos.mpr ha) ?_) (hle ha hb ?_)
  · filter_upwards [Ioo_mem_nhdsGT (mul_pos ha hε)] with u hu
    obtain ⟨t, ht_Icc, hst⟩ := intermediate_value_Icc hε.le hs_cont
      ⟨hs0.symm ▸ hu.1.le, hu.2.le.trans (hs_bound ε ⟨hε, le_rfl⟩).1⟩
    have ht_pos : 0 < t := lt_of_le_of_ne ht_Icc.1 fun ht0 ↦ hu.1.ne (by rwa [← ht0, hs0] at hst)
    obtain ⟨hat, htb⟩ := hs_bound t ⟨ht_pos, ht_Icc.2⟩
    exact ⟨t, ht_pos, congrArg f hst.symm, (inv_mul_le_iff₀ hb).mpr (hst ▸ htb),
      (le_inv_mul_iff₀ ha).mpr (hst ▸ hat)⟩
  · filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    exact ⟨s t, (mul_pos ha ht.1).trans_le (hs_bound t ⟨ht.1, ht.2.le⟩).1, rfl,
      hs_bound t ⟨ht.1, ht.2.le⟩⟩

private lemma innerTord_le_of_innerBiLipschitz_reparam {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {X₁ : Set E} {X₂ : Set F} (e : X₁ ≃ₜ X₂)
    (he0 : ∀ x : X₁, (e x : F) = 0 ↔ (x : E) = 0) {C : ℝ≥0}
    (hbilip : ∀ x y : X₁, innerEDistOn X₂ (e x : F) (e y : F) ≤ (C : ENNReal) * innerEDistOn X₁ x y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hnorm : ∀ x : X₁, a * ‖(x : E)‖ ≤ ‖(e x : F)‖ ∧ ‖(e x : F)‖ ≤ b * ‖(x : E)‖)
    {γ₁ γ₂ : ℝ → E} {γ₁' γ₂' : ℝ → F} (hγ₂ : IsNormArcIn X₁ γ₂) (hγ₁' : IsNormArcIn X₂ γ₁')
    (hreparam₁ : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ huX : γ₁' u ∈ X₂,
      γ₁ ‖(e.symm ⟨γ₁' u, huX⟩ : E)‖ = (e.symm ⟨γ₁' u, huX⟩).1)
    (hreparam₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ htX : γ₂ t ∈ X₁,
      γ₂' ‖(e ⟨γ₂ t, htX⟩ : F)‖ = (e ⟨γ₂ t, htX⟩).1)
    (hlip₂' : ∃ (L : ℝ≥0) (δ : ℝ), 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) δ, ∀ v ∈ Icc (0 : ℝ) δ,
      innerEDistOn X₂ (γ₂' u) (γ₂' v) ≤ (L : ENNReal) * edist u v) :
    innerTord X₁ γ₁ γ₂ ≤ innerTord X₂ γ₁' γ₂' := by
  obtain ⟨hγ₁'0, ε₁', hε₁', hcont₁', hmem₁'⟩ := hγ₁'
  obtain ⟨_, ε₂, hε₂, _, hmem₂⟩ := hγ₂; obtain ⟨L, δ, hδ, hlip⟩ := hlip₂'
  let τ : ℝ → ℝ := fun u ↦ if hu : u ∈ Icc 0 ε₁' then ‖(e.symm ⟨γ₁' u, (hmem₁' u hu).1⟩ : E)‖ else 0
  have hτ_cont : ContinuousOn τ (Icc 0 ε₁') := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (((continuous_subtype_val.comp e.symm.continuous).comp
      ((hcont₁'.comp_continuous continuous_subtype_val fun s ↦ s.2).subtype_mk _)).norm).congr
      fun s ↦ by dsimp only [Set.domRestrict, Function.comp_apply, τ]; rw [dite_eq_left s.2]
  have hτ0 : τ 0 = 0 := by
    have h0m : (0 : ℝ) ∈ Icc 0 ε₁' := left_mem_Icc.mpr hε₁'.le
    have h0L : (0 : F) ∈ X₂ := hγ₁'0 ▸ (hmem₁' 0 h0m).1
    dsimp only [τ]; rw [dite_eq_left h0m, norm_eq_zero,
      show (⟨γ₁' 0, (hmem₁' 0 h0m).1⟩ : X₂) = ⟨0, h0L⟩ from Subtype.ext hγ₁'0]
    exact (he0 (e.symm ⟨0, h0L⟩)).mp (by simp)
  have hτ_bound : ∀ u ∈ Ioc 0 ε₁', b⁻¹ * u ≤ τ u ∧ τ u ≤ a⁻¹ * u := fun u hu ↦ by
    have hu_Icc : u ∈ Icc 0 ε₁' := ⟨hu.1.le, hu.2⟩
    dsimp only [τ]; rw [dite_eq_left hu_Icc]
    have hnm := hnorm (e.symm ⟨γ₁' u, (hmem₁' u hu_Icc).1⟩); rw [e.apply_symm_apply] at hnm
    exact ⟨(inv_mul_le_iff₀ hb).mpr ((hmem₁' u hu_Icc).2.symm.le.trans hnm.2),
      (le_inv_mul_iff₀ ha).mpr (hnm.1.trans_eq (hmem₁' u hu_Icc).2)⟩
  obtain ⟨η₂, hη₂, hrep₂⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hreparam₂
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), innerEDistOn X₂ (γ₁' u) (γ₂' u) ≤
      ((C + L * C : ℝ≥0) : ENNReal) * innerEDistOn X₁ (γ₁ (τ u)) (γ₂ (τ u)) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁' (lt_min (mul_pos ha hε₂)
      (lt_min (mul_pos ha hη₂) (lt_min hδ (div_pos (mul_pos ha hδ) hb))))), hreparam₁] with
      u hu ⟨huX, hrep₁⟩
    have hu_Icc : u ∈ Icc 0 ε₁' := ⟨hu.1.le, (hu.2.trans_le (min_le_left _ _)).le⟩
    have hτu_eq : τ u = ‖(e.symm ⟨γ₁' u, (hmem₁' u hu_Icc).1⟩ : E)‖ := dite_eq_left hu_Icc
    have hτu_bnd := hτ_bound u ⟨hu.1, hu_Icc.2⟩
    have hτu_pos : 0 < τ u := (mul_pos (inv_pos.mpr hb) hu.1).trans_le hτu_bnd.1
    have ht₁X : γ₁ (τ u) ∈ X₁ := by
      rw [hτu_eq, show γ₁ ‖(e.symm ⟨γ₁' u, huX⟩ : E)‖ = (e.symm ⟨γ₁' u, huX⟩).1 from hrep₁]
      exact (e.symm ⟨γ₁' u, huX⟩).2
    have he₁_eq : (e ⟨γ₁ (τ u), ht₁X⟩ : F) = γ₁' u := by
      rw [show (⟨γ₁ (τ u), ht₁X⟩ : X₁) = e.symm ⟨γ₁' u, huX⟩ from
        Subtype.ext ((congrArg γ₁ hτu_eq).trans hrep₁), e.apply_symm_apply]
    obtain ⟨ht₂X, hrep₂_u⟩ := hrep₂ ⟨hτu_pos, hτu_bnd.2.trans_lt ((inv_mul_lt_iff₀ ha).mpr
      (hu.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))⟩
    have hs₂_le_δ : ‖(e ⟨γ₂ (τ u), ht₂X⟩ : F)‖ ≤ δ := by
      have hnm₂ := (hnorm ⟨γ₂ (τ u), ht₂X⟩).2; dsimp only at hnm₂
      rw [(hmem₂ (τ u) ⟨hτu_pos.le, hτu_bnd.2.trans ((inv_mul_le_iff₀ ha).mpr
        (hu.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le)⟩).2] at hnm₂
      calc ‖(e ⟨γ₂ (τ u), ht₂X⟩ : F)‖ ≤ b * τ u := hnm₂
        _ ≤ b * (a⁻¹ * u) := mul_le_mul_of_nonneg_left hτu_bnd.2 hb.le
        _ ≤ b * (a⁻¹ * (a * δ / b)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hu.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_right _ _))))).le (inv_nonneg.mpr ha.le)) hb.le
        _ = δ := by field_simp
    refine (innerEDistOn_triangle X₂ (γ₁' u) (e ⟨γ₂ (τ u), ht₂X⟩ : F) (γ₂' u)).trans ?_
    rw [ENNReal.coe_add, ENNReal.coe_mul, add_mul, mul_assoc]
    refine add_le_add (by rw [← he₁_eq]; exact hbilip ⟨γ₁ (τ u), ht₁X⟩ ⟨γ₂ (τ u), ht₂X⟩) ?_
    rw [← hrep₂_u]
    refine (hlip _ ⟨norm_nonneg _, hs₂_le_δ⟩ u ⟨hu.1.le, (hu.2.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))).le⟩).trans
      (mul_right_mono ?_)
    calc edist ‖(e ⟨γ₂ (τ u), ht₂X⟩ : F)‖ u
        = ENNReal.ofReal |‖(e ⟨γ₂ (τ u), ht₂X⟩ : F)‖ - ‖(e ⟨γ₁ (τ u), ht₁X⟩ : F)‖| := by
          have hnu' : ‖(e ⟨γ₁ (τ u), ht₁X⟩ : F)‖ = u := by rw [he₁_eq, (hmem₁' u hu_Icc).2]
          rw [edist_dist, Real.dist_eq, hnu']
      _ ≤ ENNReal.ofReal ‖(e ⟨γ₂ (τ u), ht₂X⟩ : F) - (e ⟨γ₁ (τ u), ht₁X⟩ : F)‖ :=
          ENNReal.ofReal_le_ofReal (abs_norm_sub_norm_le _ _)
      _ ≤ innerEDistOn X₂ (e ⟨γ₁ (τ u), ht₁X⟩ : F) (e ⟨γ₂ (τ u), ht₂X⟩ : F) := by
          rw [← dist_eq_norm, ← edist_dist, edist_comm]; exact edist_le_innerEDistOn _ _ _
      _ ≤ (C : ENNReal) * innerEDistOn X₁ (γ₁ (τ u)) (γ₂ (τ u)) :=
          hbilip ⟨γ₁ (τ u), ht₁X⟩ ⟨γ₂ (τ u), ht₂X⟩
  rw [innerTord_def, ← orderAtZero_comp_of_biLipschitz (f := fun t ↦ innerEDistOn X₁ (γ₁ t) (γ₂ t))
    (inv_pos.mpr hb) (inv_pos.mpr ha) hε₁' hτ_cont hτ0 hτ_bound]
  exact orderAtZero_le_of_eventually_le_mul hev

/-- Forward inner-Lipschitz pushforward of norm-parametrized arcs along `f : X₁ → X₂`. -/
@[expose] def IsInnerLipschitzArcPush {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (X₁ : Set E) (X₂ : Set F) (f : X₁ → X₂) : Prop :=
  ∀ A : Set E, A ⊆ X₁ → ∀ γ : ℝ → E, IsNormArcIn A γ →
    ∃ γ' : ℝ → F, IsNormArcIn ((fun x : X₁ ↦ (f x : F)) '' (Subtype.val ⁻¹' A)) γ' ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ htX : γ t ∈ X₁, γ' ‖(f ⟨γ t, htX⟩ : F)‖ = (f ⟨γ t, htX⟩).1) ∧
      ∃ (M : ℝ≥0) (δ : ℝ), 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) δ, ∀ v ∈ Icc (0 : ℝ) δ,
        innerEDistOn X₂ (γ' u) (γ' v) ≤ (M : ENNReal) * edist u v

theorem isInnerLipschitzArcPush_def {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (X₁ : Set E) (X₂ : Set F) (f : X₁ → X₂) :
    IsInnerLipschitzArcPush X₁ X₂ f = (∀ A : Set E, A ⊆ X₁ → ∀ γ : ℝ → E, IsNormArcIn A γ →
      ∃ γ' : ℝ → F, IsNormArcIn ((fun x : X₁ ↦ (f x : F)) '' (Subtype.val ⁻¹' A)) γ' ∧
        (∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ htX : γ t ∈ X₁, γ' ‖(f ⟨γ t, htX⟩ : F)‖ = (f ⟨γ t, htX⟩).1) ∧
        ∃ (M : ℝ≥0) (δ : ℝ), 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) δ, ∀ v ∈ Icc (0 : ℝ) δ,
          innerEDistOn X₂ (γ' u) (γ' v) ≤ (M : ENNReal) * edist u v) := rfl

@[grind =] theorem isInnerLipschitzArcPush_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {X₁ : Set E} {X₂ : Set F} {f : X₁ → X₂} :
    IsInnerLipschitzArcPush X₁ X₂ f ↔ ∀ A : Set E, A ⊆ X₁ → ∀ γ : ℝ → E, IsNormArcIn A γ →
      ∃ γ' : ℝ → F, IsNormArcIn ((fun x : X₁ ↦ (f x : F)) '' (Subtype.val ⁻¹' A)) γ' ∧
        (∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ htX : γ t ∈ X₁, γ' ‖(f ⟨γ t, htX⟩ : F)‖ = (f ⟨γ t, htX⟩).1) ∧
        ∃ (M : ℝ≥0) (δ : ℝ), 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) δ, ∀ v ∈ Icc (0 : ℝ) δ,
          innerEDistOn X₂ (γ' u) (γ' v) ≤ (M : ENNReal) * edist u v := Iff.rfl

/-- An inner-bi-Lipschitz equivalence `e : X₁ ≃ₜ X₂` fixing `0` with norm-comparability and
inner-Lipschitz norm-arc reparametrizations in both directions. -/
@[expose] def IsInnerBiLipschitzArcEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {X₁ : Set E} {X₂ : Set F} (e : X₁ ≃ₜ X₂) : Prop :=
  (∀ x : X₁, (e x : F) = 0 ↔ (x : E) = 0) ∧
    (∃ c C : ℝ≥0, 0 < c ∧ 0 < C ∧ ∀ x y : X₁,
      (c : ENNReal) * innerEDistOn X₁ x y ≤ innerEDistOn X₂ (e x) (e y) ∧
        innerEDistOn X₂ (e x) (e y) ≤ (C : ENNReal) * innerEDistOn X₁ x y) ∧
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x : X₁,
      a * ‖(x : E)‖ ≤ ‖(e x : F)‖ ∧ ‖(e x : F)‖ ≤ b * ‖(x : E)‖) ∧
    IsInnerLipschitzArcPush X₁ X₂ e ∧ IsInnerLipschitzArcPush X₂ X₁ e.symm

theorem isInnerBiLipschitzArcEquiv_def {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {X₁ : Set E} {X₂ : Set F} (e : X₁ ≃ₜ X₂) : IsInnerBiLipschitzArcEquiv e =
      ((∀ x : X₁, (e x : F) = 0 ↔ (x : E) = 0) ∧
        (∃ c C : ℝ≥0, 0 < c ∧ 0 < C ∧ ∀ x y : X₁,
          (c : ENNReal) * innerEDistOn X₁ x y ≤ innerEDistOn X₂ (e x) (e y) ∧
            innerEDistOn X₂ (e x) (e y) ≤ (C : ENNReal) * innerEDistOn X₁ x y) ∧
        (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x : X₁,
          a * ‖(x : E)‖ ≤ ‖(e x : F)‖ ∧ ‖(e x : F)‖ ≤ b * ‖(x : E)‖) ∧
        IsInnerLipschitzArcPush X₁ X₂ e ∧ IsInnerLipschitzArcPush X₂ X₁ e.symm) := rfl

@[grind =] theorem isInnerBiLipschitzArcEquiv_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {X₁ : Set E} {X₂ : Set F} {e : X₁ ≃ₜ X₂} :
    IsInnerBiLipschitzArcEquiv e ↔ (∀ x : X₁, (e x : F) = 0 ↔ (x : E) = 0) ∧
      (∃ c C : ℝ≥0, 0 < c ∧ 0 < C ∧ ∀ x y : X₁,
        (c : ENNReal) * innerEDistOn X₁ x y ≤ innerEDistOn X₂ (e x) (e y) ∧
          innerEDistOn X₂ (e x) (e y) ≤ (C : ENNReal) * innerEDistOn X₁ x y) ∧
      (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x : X₁,
        a * ‖(x : E)‖ ≤ ‖(e x : F)‖ ∧ ‖(e x : F)‖ ≤ b * ‖(x : E)‖) ∧
      IsInnerLipschitzArcPush X₁ X₂ e ∧ IsInnerLipschitzArcPush X₂ X₁ e.symm := Iff.rfl

private lemma image_preimage_symm_eq {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {X₁ : Set E} {X₂ : Set F} (e : X₁ ≃ₜ X₂) {A : Set E} (hA : A ⊆ X₁) :
    (fun y : X₂ ↦ (e.symm y : E)) ''
      (Subtype.val ⁻¹' ((fun x : X₁ ↦ (e x : F)) '' (Subtype.val ⁻¹' A))) = A := by
  ext x; refine ⟨?_, fun hx ↦ ⟨e ⟨x, hA hx⟩, ⟨⟨x, hA hx⟩, hx, rfl⟩, by simp⟩⟩
  rintro ⟨y, ⟨x', hx', hy⟩, rfl⟩
  dsimp only; rw [show y = e x' from Subtype.ext hy.symm, e.symm_apply_apply]; exact hx'

/-- Symmetry of `IsInnerBiLipschitzArcEquiv`. -/
theorem IsInnerBiLipschitzArcEquiv.symm {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {X₁ : Set E} {X₂ : Set F} {e : X₁ ≃ₜ X₂}
    (he : IsInnerBiLipschitzArcEquiv e) : IsInnerBiLipschitzArcEquiv e.symm := by
  obtain ⟨he0, ⟨c, C, hc, hC, hbilip⟩, ⟨a, b, ha, hb, hnorm⟩, hpush, hpull⟩ := he
  refine ⟨fun y ↦ by simpa only [e.apply_symm_apply] using (he0 (e.symm y)).symm,
    ⟨C⁻¹, c⁻¹, inv_pos.mpr hC, inv_pos.mpr hc, fun y₁ y₂ ↦ ?_⟩,
    ⟨b⁻¹, a⁻¹, inv_pos.mpr hb, inv_pos.mpr ha, fun y ↦ ?_⟩, hpull, hpush⟩
  · obtain ⟨hb1, hb2⟩ := hbilip (e.symm y₁) (e.symm y₂)
    rw [e.apply_symm_apply, e.apply_symm_apply] at hb1 hb2
    have inv_mul (x : ℝ≥0) (hx : x ≠ 0) : (x⁻¹ : ℝ≥0) * (x : ENNReal) = 1 := by
      rw [ENNReal.coe_inv hx,
        ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hx) ENNReal.coe_ne_top]
    exact ⟨(mul_right_mono hb2).trans_eq (by
        dsimp only; rw [← mul_assoc, inv_mul C hC.ne', one_mul]),
      (le_of_eq (by dsimp only; rw [← mul_assoc, inv_mul c hc.ne', one_mul])).trans
        (mul_right_mono hb1)⟩
  · have hnm := hnorm (e.symm y); rw [e.apply_symm_apply] at hnm
    exact ⟨(inv_mul_le_iff₀ hb).mpr hnm.2, (le_inv_mul_iff₀ ha).mpr hnm.1⟩

private lemma hausdorffArcDist_le_of_innerBiLipschitz {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {X₁ : Set E} {X₂ : Set F} {e : X₁ ≃ₜ X₂}
    (he : IsInnerBiLipschitzArcEquiv e) {A B : Set E} (hA : A ⊆ X₁) (hB : B ⊆ X₁) :
    hausdorffArcDist X₁ A B ≤
      hausdorffArcDist X₂ ((fun x : X₁ ↦ (e x : F)) '' (Subtype.val ⁻¹' A))
        ((fun x : X₁ ↦ (e x : F)) '' (Subtype.val ⁻¹' B)) := by
  obtain ⟨he0, ⟨_, C, _, _, hbilip⟩, ⟨a, b, ha, hb, hnorm⟩, hpush, hpull⟩ := he
  have hdir {U₀ V₀ : Set E} (hUX : U₀ ⊆ X₁) (hVX : V₀ ⊆ X₁) :
      min (⨅ (γ₁ : ℝ → E) (_ : IsNormArcIn U₀ γ₁), arcSetTord X₁ γ₁ V₀)
        (⨅ (γ₂ : ℝ → E) (_ : IsNormArcIn V₀ γ₂), arcSetTord X₁ γ₂ U₀) ≤
        ⨅ (γ₁' : ℝ → F) (_ : IsNormArcIn
          ((fun x : X₁ ↦ (e x : F)) '' (Subtype.val ⁻¹' U₀)) γ₁'),
          arcSetTord X₂ γ₁' ((fun x : X₁ ↦ (e x : F)) '' (Subtype.val ⁻¹' V₀)) := by
    refine le_iInf₂ fun γ₁' hγ₁' ↦ ?_
    have hU'X : (fun x : X₁ ↦ (e x : F)) '' (Subtype.val ⁻¹' U₀) ⊆ X₂ :=
      by rintro _ ⟨x, -, rfl⟩; exact (e x).2
    obtain ⟨γ₁, hγ₁U, hrep₁, _⟩ := hpull _ hU'X γ₁' hγ₁'
    rw [image_preimage_symm_eq e hUX] at hγ₁U
    refine ((min_le_left _ _).trans (iInf₂_le γ₁ hγ₁U)).trans (iSup₂_le fun γ₂ hγ₂ ↦ ?_)
    obtain ⟨γ₂', hγ₂'V', hrep₂, hlip₂'⟩ := hpush V₀ hVX γ₂ hγ₂
    exact (innerTord_le_of_innerBiLipschitz_reparam e he0 (fun x y ↦ (hbilip x y).2)
      ha hb hnorm (hγ₂.mono hVX) (hγ₁'.mono hU'X) hrep₁ hrep₂ hlip₂').trans
      (le_iSup₂_of_le γ₂' hγ₂'V' le_rfl)
  rw [hausdorffArcDist_def]; exact le_min (hdir hA hB) (by rw [min_comm]; exact hdir hB hA)

/-- Inner-bi-Lipschitz invariance of `hausdorffArcDist`. -/
theorem hausdorffArcDist_eq_of_innerBiLipschitz {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {X₁ : Set E} {X₂ : Set F} {e : X₁ ≃ₜ X₂}
    (he : IsInnerBiLipschitzArcEquiv e) {A B : Set E} (hA : A ⊆ X₁) (hB : B ⊆ X₁) :
    hausdorffArcDist X₁ A B =
      hausdorffArcDist X₂ ((fun x : X₁ ↦ (e x : F)) '' (Subtype.val ⁻¹' A))
        ((fun x : X₁ ↦ (e x : F)) '' (Subtype.val ⁻¹' B)) :=
  have hsub (S : Set E) : (fun x : X₁ ↦ (e x : F)) '' (Subtype.val ⁻¹' S) ⊆ X₂ :=
    by rintro _ ⟨x, -, rfl⟩; exact (e x).2
  le_antisymm (hausdorffArcDist_le_of_innerBiLipschitz he hA hB) <| by
    have hs := hausdorffArcDist_le_of_innerBiLipschitz he.symm (hsub A) (hsub B)
    rwa [image_preimage_symm_eq e hA, image_preimage_symm_eq e hB] at hs

/-- Inner-bi-Lipschitz invariance of `vanishingRate`. -/
theorem vanishingRate_eq_of_innerBiLipschitz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X₁ : Set E} {X₂ : Set F} {e : X₁ ≃ₜ X₂}
    (he : IsInnerBiLipschitzArcEquiv e) {Y₁ : Set E} (hY₁ : Y₁ ⊆ X₁)
    (hthin : ∀ A : Set E, A ⊆ Y₁ →
      (IsThinGerm A ↔ IsThinGerm ((fun x : X₁ ↦ (e x : F)) '' (Subtype.val ⁻¹' A)))) :
    vanishingRate X₁ Y₁ =
      vanishingRate X₂ ((fun x : X₁ ↦ (e x : F)) '' (Subtype.val ⁻¹' Y₁)) := by
  have hY₁'X₂ : (fun x : X₁ ↦ (e x : F)) '' (Subtype.val ⁻¹' Y₁) ⊆ X₂ :=
    by rintro _ ⟨x, -, rfl⟩; exact (e x).2
  refine le_antisymm (vanishingRate_le_iff.mpr fun Y' hY' hnt ⟨γ, hγ⟩ ↦ ?_)
    (vanishingRate_le_iff.mpr fun Z' hZ' hnt ⟨γ', hγ'⟩ ↦ ?_)
  · obtain ⟨γ', hγ', _⟩ := he.2.2.2.1 Y' (hY'.trans hY₁) γ hγ
    rw [hausdorffArcDist_eq_of_innerBiLipschitz he hY₁ (hY'.trans hY₁)]
    exact hausdorffArcDist_le_vanishingRate (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hY' hx, rfl⟩)
      (by rwa [← hthin Y' hY']) ⟨γ', hγ'⟩
  · have hA_sub : (fun y : X₂ ↦ (e.symm y : E)) '' (Subtype.val ⁻¹' Z') ⊆ Y₁ := by
      rintro _ ⟨y, hy, rfl⟩; obtain ⟨x, hxY₁, hxy⟩ := hZ' hy
      dsimp only; rw [show y = e x from Subtype.ext hxy.symm, e.symm_apply_apply]; exact hxY₁
    have hp : (fun x : X₁ ↦ (e x : F)) ''
        (Subtype.val ⁻¹' ((fun y : X₂ ↦ (e.symm y : E)) '' (Subtype.val ⁻¹' Z'))) = Z' :=
      image_preimage_symm_eq e.symm (hZ'.trans hY₁'X₂)
    obtain ⟨γ, hγ, _⟩ := he.2.2.2.2 Z' (hZ'.trans hY₁'X₂) γ' hγ'
    have heq := hausdorffArcDist_eq_of_innerBiLipschitz he hY₁ (hA_sub.trans hY₁)
    rw [hp] at heq
    exact heq ▸ hausdorffArcDist_le_vanishingRate hA_sub
      (by rw [hthin _ hA_sub, hp]; exact hnt) ⟨γ, hγ⟩

/-- Non-existence of an inner-bi-Lipschitz equivalence when `vanishingRate`s differ. -/
theorem not_exists_innerBiLipschitz_of_vanishingRate_ne {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {X₁ : Set E} {X₂ : Set F}
    (hne : vanishingRate X₁ X₁ ≠ vanishingRate X₂ X₂) :
    ¬ ∃ (e : X₁ ≃ₜ X₂), IsInnerBiLipschitzArcEquiv e ∧
      (∀ A : Set E, A ⊆ X₁ →
        (IsThinGerm A ↔ IsThinGerm ((fun x : X₁ ↦ (e x : F)) '' (Subtype.val ⁻¹' A)))) := by
  rintro ⟨e, he, hthin⟩
  have himg : (fun x : X₁ ↦ (e x : F)) '' (Subtype.val ⁻¹' X₁) = X₂ :=
    Subset.antisymm (by rintro _ ⟨x, -, rfl⟩; exact (e x).2)
      fun y hy ↦ ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).2, by simp⟩
  have heq := vanishingRate_eq_of_innerBiLipschitz he Subset.rfl hthin
  rw [himg] at heq; exact hne heq

/-- Non-existence of an inner-bi-Lipschitz equivalence when a fast cycle's vanishing rate is not
realized by any fast cycle of `X₂`. -/
theorem not_exists_innerBiLipschitz_of_fastCycle_vanishingRate_ne {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X₁ : Set E} {X₂ : Set F} {Y₁ : Set E} (hY₁ : Y₁ ⊆ X₁)
    (hne : ∀ Y₂ : Set F, IsFastCycle X₂ Y₂ → vanishingRate X₁ Y₁ ≠ vanishingRate X₂ Y₂) :
    ¬ ∃ (e : X₁ ≃ₜ X₂), IsInnerBiLipschitzArcEquiv e ∧
      (∀ A : Set E, A ⊆ Y₁ →
        (IsThinGerm A ↔ IsThinGerm ((fun x : X₁ ↦ (e x : F)) '' (Subtype.val ⁻¹' A)))) ∧
      IsFastCycle X₂ ((fun x : X₁ ↦ (e x : F)) '' (Subtype.val ⁻¹' Y₁)) :=
  fun ⟨e, he, hthin, hfast₂⟩ ↦
    hne _ hfast₂ (vanishingRate_eq_of_innerBiLipschitz (e := e) he hY₁ hthin)
end VanishingRateInvariance

/-! ### Inner-Metrically-Conical Germs and Absence of Fast Cycles -/
section PolarRadialFlow
variable {E : Type*} [NormedAddCommGroup E]

/-- A *link-contracting flow* on `Y ⊆ E` is continuous on `Y × [0, 1]`, equals `id_Y` at `1`, sends
`Y` to `0` at `0`, maps `Y × [0, 1]` into `Y`, and scales norms by `‖ΦY y t‖ = t * ‖y‖`. -/
@[expose] def HasLinkContractingFlow (Y : Set E) (ΦY : E → unitInterval → E) : Prop :=
  ContinuousOn (Function.uncurry ΦY) (Y ×ˢ univ) ∧ (∀ y ∈ Y, ΦY y 1 = y) ∧
    (∀ y ∈ Y, ΦY y 0 = 0) ∧ (∀ y ∈ Y, ∀ t : unitInterval, ΦY y t ∈ Y) ∧
    (∀ y ∈ Y, ∀ t : unitInterval, ‖ΦY y t‖ = (t : ℝ) * ‖y‖)

theorem hasLinkContractingFlow_def (Y : Set E) (ΦY : E → unitInterval → E) :
    HasLinkContractingFlow Y ΦY = (ContinuousOn (Function.uncurry ΦY) (Y ×ˢ univ) ∧
      (∀ y ∈ Y, ΦY y 1 = y) ∧ (∀ y ∈ Y, ΦY y 0 = 0) ∧
      (∀ y ∈ Y, ∀ t : unitInterval, ΦY y t ∈ Y) ∧
      (∀ y ∈ Y, ∀ t : unitInterval, ‖ΦY y t‖ = (t : ℝ) * ‖y‖)) := rfl

@[grind =] theorem hasLinkContractingFlow_iff {Y : Set E} {ΦY : E → unitInterval → E} :
    HasLinkContractingFlow Y ΦY ↔ ContinuousOn (Function.uncurry ΦY) (Y ×ˢ univ) ∧
      (∀ y ∈ Y, ΦY y 1 = y) ∧ (∀ y ∈ Y, ΦY y 0 = 0) ∧
      (∀ y ∈ Y, ∀ t : unitInterval, ΦY y t ∈ Y) ∧
      (∀ y ∈ Y, ∀ t : unitInterval, ‖ΦY y t‖ = (t : ℝ) * ‖y‖) := Iff.rfl

variable [NormedSpace ℝ E]

/-- The *polar radial flow homotopy* associated to `ΦY` and `limMap`: for `s < 1`, it rescales
`ΦY y (1 - s)` by `(1 - s)⁻¹`, and at `s = 1` it evaluates to `limMap y`. -/
@[expose] noncomputable def polarRadialFlow (ΦY : E → unitInterval → E) (limMap : E → E)
    (y : E) (s : unitInterval) : E :=
  if (1 - (s : ℝ)) = 0 then limMap y else (1 - (s : ℝ))⁻¹ • ΦY y (unitInterval.symm s)

theorem polarRadialFlow_def (ΦY : E → unitInterval → E) (limMap : E → E)
    (y : E) (s : unitInterval) : polarRadialFlow ΦY limMap y s =
      if (1 - (s : ℝ)) = 0 then limMap y else (1 - (s : ℝ))⁻¹ • ΦY y (unitInterval.symm s) := rfl

@[simp, grind =] theorem polarRadialFlow_zero (ΦY : E → unitInterval → E) (limMap : E → E) (y : E) :
    polarRadialFlow ΦY limMap y 0 = ΦY y 1 := by simp [polarRadialFlow_def]

@[simp, grind =] theorem polarRadialFlow_one (ΦY : E → unitInterval → E) (limMap : E → E) (y : E) :
    polarRadialFlow ΦY limMap y 1 = limMap y := by simp [polarRadialFlow_def]

/-- For `s < 1`, `polarRadialFlow ΦY limMap y s = (1 - s)⁻¹ • ΦY y (unitInterval.symm s)`. -/
theorem polarRadialFlow_of_lt_one (ΦY : E → unitInterval → E) (limMap : E → E)
    (y : E) {s : unitInterval} (hs : (s : ℝ) < 1) :
    polarRadialFlow ΦY limMap y s = (1 - (s : ℝ))⁻¹ • ΦY y (unitInterval.symm s) := by
  rw [polarRadialFlow_def, ite_eq_right (sub_ne_zero.mpr hs.ne')]

/-- Norm preservation of `polarRadialFlow` on `Y × [0, 1]`. -/
theorem norm_polarRadialFlow {Y : Set E} {ΦY : E → unitInterval → E} {limMap : E → E}
    (hflow : HasLinkContractingFlow Y ΦY) (hnorm_lim : ∀ y ∈ Y, ‖limMap y‖ = ‖y‖)
    {y : E} (hy : y ∈ Y) (s : unitInterval) : ‖polarRadialFlow ΦY limMap y s‖ = ‖y‖ := by
  rw [polarRadialFlow_def]; split_ifs with hs
  · exact hnorm_lim y hy
  · have hpos : 0 < 1 - (s : ℝ) := lt_of_le_of_ne (sub_nonneg.mpr s.2.2) (Ne.symm hs)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le,
      hflow.2.2.2.2 y hy (unitInterval.symm s), unitInterval.coe_symm_eq, inv_mul_cancel_left₀ hs]

/-- Left-hand limit norm preservation for `polarRadialFlow` along `𝓝[<] 1`. -/
theorem norm_limMap_of_hasLinkContractingFlow {Y : Set E} {ΦY : E → unitInterval → E}
    {limMap : E → E} (hflow : HasLinkContractingFlow Y ΦY) {y : E} (hy : y ∈ Y)
    (hlim : Tendsto (fun s : unitInterval ↦ polarRadialFlow ΦY limMap y s)
      (𝓝[<] (1 : unitInterval)) (𝓝 (limMap y))) : ‖limMap y‖ = ‖y‖ := by
  have hev : ∀ᶠ s : unitInterval in 𝓝[<] (1 : unitInterval),
      ‖polarRadialFlow ΦY limMap y s‖ = ‖y‖ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hpos : 0 < 1 - (s : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hs)
    rw [polarRadialFlow_of_lt_one ΦY limMap y (Subtype.coe_lt_coe.mpr hs), norm_smul, norm_inv,
      Real.norm_of_nonneg hpos.le, hflow.2.2.2.2 y hy (unitInterval.symm s),
      unitInterval.coe_symm_eq, inv_mul_cancel_left₀ hpos.ne']
  let seq : ℕ → unitInterval := fun n ↦ ⟨1 - 1 / ((n : ℝ) + 2),
    sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)), sub_le_self 1 (by positivity)⟩
  have hseq_tend : Tendsto seq atTop (𝓝[<] (1 : unitInterval)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_subtype_rng.mpr (by simpa only [sub_zero, Icc.coe_one] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp [Nat.cast_add]; ring_nf)),
     Eventually.of_forall fun n ↦ Subtype.coe_lt_coe.mp (sub_lt_self 1 (by positivity))⟩
  exact tendsto_nhds_unique (hlim.norm.comp hseq_tend)
    (tendsto_const_nhds.congr' ((hseq_tend.eventually hev).mono fun _ hs ↦ hs.symm))

/-- `polarRadialFlow ΦY limMap` is a link-homotopy of `Y` inside `radialCone L`. -/
theorem isLinkHomotopy_polarRadialFlow {L : Set (sphere (0 : E) 1)} {Y : Set E}
    {ΦY : E → unitInterval → E} {limMap : E → E}
    (hYL : Y ⊆ radialCone L) (hflow : HasLinkContractingFlow Y ΦY)
    (hcont : ContinuousOn (Function.uncurry (polarRadialFlow ΦY limMap)) (Y ×ˢ univ))
    (hlimL : limMap '' Y ⊆ radialCone L) (hnorm_lim : ∀ y ∈ Y, ‖limMap y‖ = ‖y‖) :
    IsLinkHomotopy (radialCone L) Y (polarRadialFlow ΦY limMap) :=
  have hmemL (y : E) (hy : y ∈ Y) (s : unitInterval) :
      polarRadialFlow ΦY limMap y s ∈ radialCone L := by
    rw [polarRadialFlow_def]; split_ifs
    · exact hlimL ⟨y, hy, rfl⟩
    · exact smul_mem_radialCone (inv_nonneg.mpr (sub_nonneg.mpr s.2.2))
        (hYL (hflow.2.2.2.1 y hy (unitInterval.symm s)))
  ⟨hcont, fun y hy ↦ by rw [polarRadialFlow_zero, hflow.2.1 y hy], hmemL, 1, one_pos,
    fun _ _ _ hy s ↦ let ⟨hyY, hyn⟩ := mem_germLink_iff.mp hy
      mem_germLink_iff.mpr ⟨hmemL _ hyY s, (norm_polarRadialFlow hflow hnorm_lim hyY s).trans hyn⟩⟩

/-- Absence of fast cycles on `radialCone L` for a bounded subgerm `Y ⊆ closedBall 0 ε₀` (`ε₀ > 0`)
admitting a link-contracting flow whose polar radial flow stays in a hornic neighborhood and
deforms `Y` onto a non-thin germ. -/
theorem not_isFastCycle_radialCone {L : Set (sphere (0 : E) 1)} {Y : Set E}
    {ΦY : E → unitInterval → E} {limMap : E → E} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hY_ball : Y ⊆ closedBall 0 ε₀) (hYL : Y ⊆ radialCone L)
    (hflow : HasLinkContractingFlow Y ΦY)
    (hcont : ContinuousOn (Function.uncurry (polarRadialFlow ΦY limMap)) (Y ×ˢ univ))
    (hlimL : limMap '' Y ⊆ radialCone L) (hnorm_lim : ∀ y ∈ Y, ‖limMap y‖ = ‖y‖)
    (hnonThin : ¬ IsThinGerm (limMap '' Y))
    (hHorn : IsHornicNeighborhood (radialCone L) Y
      (Function.uncurry (polarRadialFlow ΦY limMap) '' (Y ×ˢ univ))) :
    ¬ IsFastCycle (radialCone L) Y := by
  intro hfast
  have hY_eq : Y ∩ closedBall 0 ε₀ = Y := inter_eq_left.mpr hY_ball
  refine hfast.2.2 ⟨ε₀, polarRadialFlow ΦY limMap, hε₀, ?_, ?_, ?_⟩
  · rw [hY_eq]
    exact ⟨isLinkHomotopy_polarRadialFlow hYL hflow hcont hlimL hnorm_lim, _, hHorn,
      fun y hy s ↦ ⟨(y, s), ⟨hy, trivial⟩, rfl⟩⟩
  · rw [hY_eq]; exact fun y hy s ↦ norm_polarRadialFlow hflow hnorm_lim hy s
  · simpa only [hY_eq, polarRadialFlow_one] using hnonThin

/-- Specialization of `not_isFastCycle_radialCone` when `limMap '' Y = posTangentConeAt Y 0` on a
bounded subgerm `Y ⊆ closedBall 0 ε₀` (`ε₀ > 0`). -/
theorem not_isFastCycle_radialCone_of_eq_posTangentConeAt {L : Set (sphere (0 : E) 1)} {Y : Set E}
    {ΦY : E → unitInterval → E} {limMap : E → E} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hY_ball : Y ⊆ closedBall 0 ε₀) (hL_closed : IsClosed L)
    (hLNE : IsLipschitzNormallyEmbedded (radialCone L))
    (hYL : Y ⊆ radialCone L) (hflow : HasLinkContractingFlow Y ΦY)
    (hcont : ContinuousOn (Function.uncurry (polarRadialFlow ΦY limMap)) (Y ×ˢ univ))
    (hnorm_lim : ∀ y ∈ Y, ‖limMap y‖ = ‖y‖) (hlim_eq : limMap '' Y = posTangentConeAt Y 0)
    (hout : (1 : EReal) < hausdorffArcDist univ Y
      (closure (Function.uncurry (polarRadialFlow ΦY limMap) '' (Y ×ˢ univ)))) :
    ¬ IsFastCycle (radialCone L) Y :=
  have hlimL : limMap '' Y ⊆ radialCone L := hlim_eq ▸
    (posTangentConeAt_zero_mono hYL).trans_eq (posTangentConeAt_zero_radialCone hL_closed)
  not_isFastCycle_radialCone hε₀ hY_ball hYL hflow hcont hlimL hnorm_lim
    (hlim_eq.symm ▸ not_isThinGerm_posTangentConeAt_zero Y)
    (isHornicNeighborhood_of_isLNE_of_one_lt_outer
      (fun y hy ↦ ⟨(y, 0), ⟨hy, trivial⟩, by simp [hflow.2.1 y hy]⟩)
      (by rintro _ ⟨⟨y, s⟩, ⟨hy, -⟩, rfl⟩
          exact (isLinkHomotopy_polarRadialFlow hYL hflow hcont hlimL hnorm_lim).2.2.1 y hy s)
      (isClosed_radialCone hL_closed) hLNE hout)
end PolarRadialFlow

section InnerMetricallyConical

/-- A subset `X ⊆ E` is *inner-metrically conical onto `radialCone L`* if `0 ∈ X`, `L` is
nonempty, and there exists a homeomorphism `e : X ≃ₜ radialCone L` fixing `0` that is
bi-Lipschitz with respect to `innerEDistOn X` and `innerEDistOn (radialCone L)`. -/
@[expose] def IsInnerMetricallyConicalTo {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (X : Set E) (L : Set (sphere (0 : F) 1)) : Prop :=
  (0 : E) ∈ X ∧ L.Nonempty ∧
    ∃ (e : X ≃ₜ radialCone L), (∀ x : X, (e x : F) = 0 ↔ (x : E) = 0) ∧
      ∃ c C : ℝ≥0, 0 < c ∧ 0 < C ∧ ∀ x y : X,
        (c : ENNReal) * innerEDistOn X x y ≤ innerEDistOn (radialCone L) (e x) (e y) ∧
          innerEDistOn (radialCone L) (e x) (e y) ≤ (C : ENNReal) * innerEDistOn X x y

theorem isInnerMetricallyConicalTo_def {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (X : Set E) (L : Set (sphere (0 : F) 1)) :
    IsInnerMetricallyConicalTo X L = ((0 : E) ∈ X ∧ L.Nonempty ∧
      ∃ (e : X ≃ₜ radialCone L), (∀ x : X, (e x : F) = 0 ↔ (x : E) = 0) ∧
        ∃ c C : ℝ≥0, 0 < c ∧ 0 < C ∧ ∀ x y : X,
          (c : ENNReal) * innerEDistOn X x y ≤ innerEDistOn (radialCone L) (e x) (e y) ∧
            innerEDistOn (radialCone L) (e x) (e y) ≤ (C : ENNReal) * innerEDistOn X x y) := rfl

@[grind =] theorem isInnerMetricallyConicalTo_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Set E}
    {L : Set (sphere (0 : F) 1)} :
    IsInnerMetricallyConicalTo X L ↔ (0 : E) ∈ X ∧ L.Nonempty ∧
      ∃ (e : X ≃ₜ radialCone L), (∀ x : X, (e x : F) = 0 ↔ (x : E) = 0) ∧
        ∃ c C : ℝ≥0, 0 < c ∧ 0 < C ∧ ∀ x y : X,
          (c : ENNReal) * innerEDistOn X x y ≤ innerEDistOn (radialCone L) (e x) (e y) ∧
            innerEDistOn (radialCone L) (e x) (e y) ≤ (C : ENNReal) * innerEDistOn X x y := Iff.rfl

/-- Every nonempty radial cone `radialCone L` is inner-metrically conical onto itself. -/
theorem isInnerMetricallyConicalTo_radialCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Set (sphere (0 : E) 1)} (hL : L.Nonempty) : IsInnerMetricallyConicalTo (radialCone L) L :=
  ⟨zero_mem_radialCone hL, hL, Homeomorph.refl _, fun _ ↦ Iff.rfl,
    1, 1, one_pos, one_pos, fun _ _ ↦ ⟨by simp, by simp⟩⟩

/-- A subset `X ⊆ E` is *inner-metrically conical* if it is inner-metrically conical onto a closed
radial cone `radialCone L` in some Euclidean space `EuclideanSpace ℝ (Fin N)`. -/
@[expose] def IsInnerMetricallyConical {E : Type*} [NormedAddCommGroup E] (X : Set E) : Prop :=
  ∃ (N : ℕ) (L : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)),
    IsClosed L ∧ IsInnerMetricallyConicalTo X L

theorem isInnerMetricallyConical_def {E : Type*} [NormedAddCommGroup E]
    (X : Set E) : IsInnerMetricallyConical X =
      ∃ (N : ℕ) (L : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)),
        IsClosed L ∧ IsInnerMetricallyConicalTo X L := rfl

@[grind =] theorem isInnerMetricallyConical_iff {E : Type*} [NormedAddCommGroup E]
    {X : Set E} : IsInnerMetricallyConical X ↔
      ∃ (N : ℕ) (L : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)),
        IsClosed L ∧ IsInnerMetricallyConicalTo X L := Iff.rfl

/-- Every nonempty closed radial cone in `EuclideanSpace ℝ (Fin N)` is inner-metrically conical. -/
theorem isInnerMetricallyConical_radialCone {N : ℕ}
    {L : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)}
    (hL_closed : IsClosed L) (hL_ne : L.Nonempty) :
    IsInnerMetricallyConical (radialCone L) :=
  ⟨N, L, hL_closed, isInnerMetricallyConicalTo_radialCone hL_ne⟩

private lemma map_isNormArcIn_homeo {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {X A : Set E} {Z B : Set F} {h0X : (0 : E) ∈ X} {h0Z : (0 : F) ∈ Z} (e : X ≃ₜ Z)
    (he0 : e ⟨0, h0X⟩ = ⟨0, h0Z⟩) (hnorm : ∀ x : X, ‖(e x : F)‖ = ‖(x : E)‖) (hAX : A ⊆ X)
    (hAB : ∀ a (ha : a ∈ A), (e ⟨a, hAX ha⟩).1 ∈ B) {γ : ℝ → E} (hγ : IsNormArcIn A γ) :
    ∃ γ', IsNormArcIn B γ' ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ htX : γ t ∈ X, γ' t = (e ⟨γ t, htX⟩).1 := by
  classical
  obtain ⟨h0, ε, hε, hγcont, hγmem⟩ := hγ
  let γ' : ℝ → F := fun t ↦ if ht : t ∈ Icc 0 ε then (e ⟨γ t, hAX (hγmem t ht).1⟩).1 else 0
  refine ⟨γ', ⟨?_, ε, hε, ?_, fun t ht ↦ ?_⟩, ?_⟩
  · simp only [γ', left_mem_Icc.mpr hε.le, dite_eq_left]
    rw [show (⟨γ 0, hAX (hγmem 0 (left_mem_Icc.mpr hε.le)).1⟩ : X) = ⟨0, h0X⟩ from
      Subtype.ext h0, he0]
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (e.continuous.comp
      ((hγcont.comp_continuous continuous_subtype_val fun s ↦ s.2).subtype_mk _))).congr
        fun s ↦ by dsimp only [Set.domRestrict, Function.comp_apply, γ']; rw [dite_eq_left s.2]
  · simp only [γ', dite_eq_left ht]; exact ⟨hAB _ (hγmem t ht).1, (hnorm _).trans (hγmem t ht).2⟩
  · filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    exact ⟨hAX (hγmem t ⟨ht.1.le, ht.2.le⟩).1, dite_eq_left ⟨ht.1.le, ht.2.le⟩⟩

private lemma closure_image_mem_of_homeo {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [FirstCountableTopology E] {X : Set E} {Z : Set F} (e : X ≃ₜ Z) {U' : Set F} {U : Set E}
    (hUX : U ⊆ X) (hU_eq : ∀ u (hu : u ∈ U), (e ⟨u, hUX hu⟩).1 ∈ U')
    {x : E} (hx : x ∈ closure U) (hxX : x ∈ X) : (e ⟨x, hxX⟩).1 ∈ closure U' := by
  rcases mem_closure_iff_seq_limit.mp hx with ⟨u, huU, hux⟩
  exact mem_closure_of_tendsto ((continuous_subtype_val.comp e.continuous).continuousAt.tendsto.comp
    (tendsto_subtype_rng.mpr (by simpa using hux))) (Eventually.of_forall fun n ↦ hU_eq _ (huU n))

/-- Suppose `X` is closed, `L ⊆ sphere (0 : F) 1` is closed, and `e : X ≃ₜ radialCone L` is a
norm-preserving inner-bi-Lipschitz equivalence fixing `0`. If `Ψ` is a norm-preserving hornic
link-homotopy of the image of `Y ∩ closedBall 0 ε₀` (`ε₀ > 0`, `Y ⊆ X`) inside `radialCone L`
whose time-`1` pullback along `e` is non-thin in `E`, then `¬ IsFastCycle X Y`. -/
theorem not_isFastCycle_of_biLipschitzConeEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X Y : Set E} {L : Set (sphere (0 : F) 1)}
    (hX_closed : IsClosed X) (hL_closed : IsClosed L) (hYX : Y ⊆ X)
    {h0X : (0 : E) ∈ X} {h0L : (0 : F) ∈ radialCone L}
    (e : X ≃ₜ radialCone L) (he0 : e ⟨0, h0X⟩ = ⟨0, h0L⟩)
    (hnorm : ∀ x : X, ‖(e x : F)‖ = ‖(x : E)‖) {c C : ℝ≥0} (hc : 0 < c)
    (hbilip : ∀ x y : X,
      (c : ENNReal) * innerEDistOn X x.1 y.1 ≤ innerEDistOn (radialCone L) (e x).1 (e y).1 ∧
        innerEDistOn (radialCone L) (e x).1 (e y).1 ≤ (C : ENNReal) * innerEDistOn X x.1 y.1)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {Ψ : F → unitInterval → F}
    (hΨ : IsHornicLinkHomotopy (radialCone L)
      (Subtype.val '' (e '' {x : X | x.1 ∈ Y ∩ closedBall 0 ε₀})) Ψ)
    (hΨ_norm : ∀ w ∈ Subtype.val '' (e '' {x : X | x.1 ∈ Y ∩ closedBall 0 ε₀}),
      ∀ t : unitInterval, ‖Ψ w t‖ = ‖w‖)
    (hnonThin : ¬ IsThinGerm (Subtype.val '' (e.symm '' {z : radialCone L |
      z.1 ∈ (fun w ↦ Ψ w 1) ''
        (Subtype.val '' (e '' {x : X | x.1 ∈ Y ∩ closedBall 0 ε₀}))}))) :
    ¬ IsFastCycle X Y := by
  intro hfast; classical
  let Y₀ : Set E := Y ∩ closedBall 0 ε₀
  have hY₀X : Y₀ ⊆ X := inter_subset_left.trans hYX
  let Y' : Set F := Subtype.val '' (e '' {x : X | x.1 ∈ Y₀})
  rcases hΨ with ⟨⟨hΨ_cont, hΨ_zero, hΨ_memL, δ₀, hδ₀, hΨ_link⟩, U',
    ⟨hY'U', hU'L, hU'dist⟩, hΨ_U'⟩
  have hmemY' (y : E) (hy : y ∈ Y₀) : (e ⟨y, hY₀X hy⟩).1 ∈ Y' :=
    ⟨e ⟨y, hY₀X hy⟩, ⟨⟨y, hY₀X hy⟩, hy, rfl⟩, rfl⟩
  let Φ : E → unitInterval → E := fun y t ↦
    if hy : y ∈ Y₀ then (e.symm ⟨Ψ (e ⟨y, hY₀X hy⟩).1 t, hΨ_memL _ (hmemY' y hy) t⟩).1 else y
  have hΦ_eq (y : E) (hy : y ∈ Y₀) (t : unitInterval) :
      Φ y t = (e.symm ⟨Ψ (e ⟨y, hY₀X hy⟩).1 t, hΨ_memL _ (hmemY' y hy) t⟩).1 := dite_eq_left hy
  have hΦ_cont : ContinuousOn (Function.uncurry Φ) (Y₀ ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (e.symm.continuous.comp ((hΨ_cont.comp_continuous
      ((continuous_subtype_val.comp (e.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _))).prodMk
        (continuous_snd.comp continuous_subtype_val))
      fun p ↦ ⟨hmemY' p.1.1 p.2.1, trivial⟩).subtype_mk _))).congr
      fun p ↦ (hΦ_eq p.1.1 p.2.1 p.1.2).symm
  have hnorm_symm (z : radialCone L) : ‖(e.symm z : E)‖ = ‖(z : F)‖ := by
    simpa only [e.apply_symm_apply] using (hnorm (e.symm z)).symm
  let U : Set E := Subtype.val '' (e.symm '' {z : radialCone L | z.1 ∈ U'})
  have hUX : U ⊆ X := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hclU_X : closure U ⊆ X := hX_closed.closure_subset_iff.mpr hUX
  have hclU'_L : closure U' ⊆ radialCone L :=
    (isClosed_radialCone hL_closed).closure_subset_iff.mpr hU'L
  have htord_eq {γ₁ γ₂ : ℝ → E} {γ₁' γ₂' : ℝ → F}
      (hev₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ htX : γ₁ t ∈ X, γ₁' t = (e ⟨γ₁ t, htX⟩).1)
      (hev₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ htX : γ₂ t ∈ X, γ₂' t = (e ⟨γ₂ t, htX⟩).1) :
      innerTord X γ₁ γ₂ = innerTord (radialCone L) γ₁' γ₂' :=
    orderAtZero_eq_of_biLipschitz_eventually (C₁ := c⁻¹) (C₂ := C)
      (by filter_upwards [hev₁, hev₂] with t ⟨h1X, h1eq⟩ ⟨h2X, h2eq⟩
          rw [h1eq, h2eq, ENNReal.coe_inv hc.ne', ← ENNReal.mul_le_iff_le_inv
            (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top]
          exact (hbilip ⟨γ₁ t, h1X⟩ ⟨γ₂ t, h2X⟩).1)
      (by filter_upwards [hev₁, hev₂] with t ⟨h1X, h1eq⟩ ⟨h2X, h2eq⟩
          rw [h1eq, h2eq]; exact (hbilip ⟨γ₁ t, h1X⟩ ⟨γ₂ t, h2X⟩).2)
  have hpull {B : Set F} {A : Set E} (hBL : B ⊆ radialCone L)
      (hBA : ∀ b (hb : b ∈ B), (e.symm ⟨b, hBL hb⟩).1 ∈ A) {γ' : ℝ → F} (hγ' : IsNormArcIn B γ') :
      ∃ γ, IsNormArcIn A γ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∃ htX : γ t ∈ X, γ' t = (e ⟨γ t, htX⟩).1 :=
    let ⟨γ, hγA, hev⟩ := map_isNormArcIn_homeo e.symm (by rw [← he0, e.symm_apply_apply])
      hnorm_symm hBL hBA hγ'
    ⟨γ, hγA, hev.mono fun t ⟨htL, hteq⟩ ↦ ⟨hteq ▸ (e.symm ⟨γ' t, htL⟩).2, by
      rw [show (⟨γ t, hteq ▸ (e.symm ⟨γ' t, htL⟩).2⟩ : X) = e.symm ⟨γ' t, htL⟩ from
        Subtype.ext hteq, e.apply_symm_apply]⟩⟩
  have hdist_ge : hausdorffArcDist (radialCone L) Y' (closure U') ≤
      hausdorffArcDist X Y₀ (closure U) :=
    le_min (le_iInf₂ fun γ₁ hγ₁ ↦ by
        obtain ⟨γ₁', hγ₁'Y', hev₁⟩ := map_isNormArcIn_homeo e he0 hnorm hY₀X hmemY' hγ₁
        refine ((min_le_left _ _).trans (iInf₂_le γ₁' hγ₁'Y')).trans
          (iSup₂_le fun γ₂' hγ₂' ↦ ?_)
        obtain ⟨γ₂, hγ₂U, hev₂⟩ := hpull hclU'_L (fun b hb ↦ closure_image_mem_of_homeo (U' := U)
          e.symm hU'L (fun u hu ↦ ⟨e.symm ⟨u, hU'L hu⟩, ⟨⟨u, hU'L hu⟩, hu, rfl⟩, rfl⟩)
          hb (hclU'_L hb)) hγ₂'
        exact (htord_eq hev₁ hev₂).symm.trans_le (le_iSup₂_of_le γ₂ hγ₂U le_rfl))
      (le_iInf₂ fun γ₂ hγ₂ ↦ by
        obtain ⟨γ₂', hγ₂'U', hev₂⟩ := map_isNormArcIn_homeo e he0 hnorm hclU_X (fun x hx ↦
          closure_image_mem_of_homeo e hUX (fun u ⟨_, ⟨z, hzU', rfl⟩, hval⟩ ↦ by
            rwa [show (⟨u, _⟩ : X) = e.symm z from Subtype.ext hval.symm, e.apply_symm_apply])
            hx (hclU_X hx)) hγ₂
        refine ((min_le_right _ _).trans (iInf₂_le γ₂' hγ₂'U')).trans
          (iSup₂_le fun γ₁' hγ₁' ↦ ?_)
        obtain ⟨γ₁, hγ₁Y, hev₁⟩ := hpull (B := Y') (A := Y₀) (by rintro _ ⟨z, -, rfl⟩; exact z.2)
          (fun b ⟨_, ⟨x, hxY, rfl⟩, hxb⟩ ↦ by
            rw [show (⟨b, _⟩ : radialCone L) = e x from Subtype.ext hxb.symm, e.symm_apply_apply]
            exact hxY) hγ₁'
        exact (htord_eq hev₂ hev₁).symm.trans_le (le_iSup₂_of_le γ₁ hγ₁Y le_rfl))
  have himg_eq : (fun y ↦ Φ y 1) '' Y₀ =
      Subtype.val '' (e.symm '' {z : radialCone L | z.1 ∈ (fun w ↦ Ψ w 1) '' Y'}) := by
    ext x; refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e.symm _, ⟨_, ⟨_, hmemY' y hy, rfl⟩, rfl⟩, (hΦ_eq y hy 1).symm⟩
    · rintro ⟨_, ⟨z, ⟨_, ⟨_, ⟨⟨y, _⟩, hyY, rfl⟩, rfl⟩, hzΨ⟩, rfl⟩, rfl⟩
      exact ⟨y, hyY, by dsimp only; rw [hΦ_eq y hyY 1, show (⟨Ψ (e ⟨y, hY₀X hyY⟩).1 1,
        hΨ_memL _ (hmemY' y hyY) 1⟩ : radialCone L) = z from Subtype.ext hzΨ]⟩
  exact hfast.2.2 ⟨ε₀, Φ, hε₀, ⟨⟨hΦ_cont, fun y hy ↦ by
      rw [hΦ_eq y hy 0, show (⟨Ψ (e ⟨y, hY₀X hy⟩).1 0, hΨ_memL _ (hmemY' y hy) 0⟩ :
        radialCone L) = e ⟨y, hY₀X hy⟩ from Subtype.ext (hΨ_zero _ (hmemY' y hy)),
        e.symm_apply_apply],
      fun y hy t ↦ by rw [hΦ_eq y hy t]; exact (e.symm _).2, δ₀, hδ₀, fun ε hε y hy t ↦ by
        rcases mem_germLink_iff.mp hy with ⟨hyY, hynorm⟩
        refine mem_germLink_iff.mpr ⟨by rw [hΦ_eq y hyY t]; exact (e.symm _).2, ?_⟩
        rw [hΦ_eq y hyY t]; exact (hnorm_symm _).trans (mem_germLink_iff.mp (hΨ_link ε hε _
          (mem_germLink_iff.mpr ⟨hmemY' y hyY, (hnorm ⟨y, hY₀X hyY⟩).trans hynorm⟩) t)).2⟩, U,
      ⟨fun y hy ↦ ⟨e.symm (e ⟨y, hY₀X hy⟩), ⟨e ⟨y, hY₀X hy⟩, hY'U' (hmemY' y hy), rfl⟩, by simp⟩,
        hUX, hU'dist.trans_le hdist_ge⟩, fun y hy t ↦ by
        rw [hΦ_eq y hy t]; exact ⟨e.symm _, ⟨_, hΨ_U' _ (hmemY' y hy) t, rfl⟩, rfl⟩⟩,
    fun y hy t ↦ by
      rw [hΦ_eq y hy t]
      exact (hnorm_symm _).trans ((hΨ_norm _ (hmemY' y hy) t).trans (hnorm ⟨y, hY₀X hy⟩)),
    himg_eq ▸ hnonThin⟩

/-- **Absence of fast cycles on `IsInnerMetricallyConicalTo` germs**. -/
theorem not_isFastCycle_of_isInnerMetricallyConicalTo {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X Y : Set E} {L : Set (sphere (0 : F) 1)}
    (hX_closed : IsClosed X) (hL_closed : IsClosed L) (hYX : Y ⊆ X)
    (hIMC : IsInnerMetricallyConicalTo X L)
    (hcone : ∀ (e : X ≃ₜ radialCone L), IsInnerBiLipschitzArcEquiv e →
      ∃ (ε₀ : ℝ) (U' : Set F) (Φ : E → unitInterval → E), 0 < ε₀ ∧
        IsHornicNeighborhood (radialCone L)
          ((fun x : X ↦ (e x : F)) '' (Subtype.val ⁻¹' (Y ∩ closedBall 0 ε₀))) U' ∧
        IsLinkHomotopy X (Y ∩ closedBall 0 ε₀) Φ ∧
        (∀ y ∈ Y ∩ closedBall 0 ε₀, ∀ t : unitInterval, ‖Φ y t‖ = ‖y‖) ∧
        (∀ y ∈ Y ∩ closedBall 0 ε₀, ∀ t : unitInterval,
          Φ y t ∈ (fun z : radialCone L ↦ (e.symm z : E)) '' (Subtype.val ⁻¹' U')) ∧
        ¬ IsThinGerm ((fun y ↦ Φ y 1) '' (Y ∩ closedBall 0 ε₀)))
    (harc : ∀ (e : X ≃ₜ radialCone L), (∀ x : X, (e x : F) = 0 ↔ (x : E) = 0) →
      (∃ c C : ℝ≥0, 0 < c ∧ 0 < C ∧ ∀ x y : X,
        (c : ENNReal) * innerEDistOn X x y ≤ innerEDistOn (radialCone L) (e x) (e y) ∧
          innerEDistOn (radialCone L) (e x) (e y) ≤ (C : ENNReal) * innerEDistOn X x y) →
      IsInnerBiLipschitzArcEquiv e) : ¬ IsFastCycle X Y := by
  intro hfast; obtain ⟨_, _, e, he0, hbilip⟩ := hIMC
  obtain ⟨ε₀, U', Φ, hε₀, hU', hΦ_link, hΦ_norm, hΦ_U, hnonThin⟩ := hcone e (harc e he0 hbilip)
  have hY₀X : Y ∩ closedBall 0 ε₀ ⊆ X := inter_subset_left.trans hYX
  let U : Set E := (fun z : radialCone L ↦ (e.symm z : E)) '' (Subtype.val ⁻¹' U')
  have hUX : U ⊆ X := by rintro _ ⟨z, -, rfl⟩; exact (e.symm z).2
  have hclU'_L : closure U' ⊆ radialCone L :=
    (isClosed_radialCone hL_closed).closure_subset_iff.mpr hU'.2.1
  have hclU_eq : (fun x : X ↦ (e x : F)) '' (Subtype.val ⁻¹' closure U) = closure U' :=
    Subset.antisymm (by
        rintro _ ⟨x, hxcl, rfl⟩
        exact closure_image_mem_of_homeo e hUX (fun u ⟨z, hzU', hzu⟩ ↦ by
          rwa [(congrArg e (Subtype.ext hzu.symm)).trans (e.apply_symm_apply z)]) hxcl x.2)
      fun b hb ↦ ⟨e.symm ⟨b, hclU'_L hb⟩, closure_image_mem_of_homeo (U' := U) e.symm hU'.2.1
        (fun u hu ↦ ⟨⟨u, hU'.2.1 hu⟩, hu, rfl⟩) hb (hclU'_L hb), by simp⟩
  have hdist_eq := hausdorffArcDist_eq_of_innerBiLipschitz (harc e he0 hbilip) hY₀X
    (hX_closed.closure_subset_iff.mpr hUX)
  rw [hclU_eq] at hdist_eq
  exact hfast.2.2 ⟨ε₀, Φ, hε₀, ⟨hΦ_link, U, ⟨fun y hy ↦ ⟨e ⟨y, hY₀X hy⟩,
    hU'.1 ⟨⟨y, hY₀X hy⟩, hy, rfl⟩, by simp⟩, hUX, hdist_eq ▸ hU'.2.2⟩, hΦ_U⟩, hΦ_norm, hnonThin⟩

/-- **Absence of fast cycles on inner-metrically conical germs**. -/
theorem not_isFastCycle_of_isInnerMetricallyConical {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X Y : Set E} (hX_closed : IsClosed X) (hYX : Y ⊆ X)
    (hIMC : IsInnerMetricallyConical X)
    (hcone : ∀ {N : ℕ} {L : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)},
      IsClosed L → ∀ (e : X ≃ₜ radialCone L), IsInnerBiLipschitzArcEquiv e →
        ∃ (ε₀ : ℝ) (U' : Set (EuclideanSpace ℝ (Fin N))) (Φ : E → unitInterval → E), 0 < ε₀ ∧
          IsHornicNeighborhood (radialCone L)
            ((fun x : X ↦ (e x : EuclideanSpace ℝ (Fin N))) ''
              (Subtype.val ⁻¹' (Y ∩ closedBall 0 ε₀))) U' ∧
          IsLinkHomotopy X (Y ∩ closedBall 0 ε₀) Φ ∧
          (∀ y ∈ Y ∩ closedBall 0 ε₀, ∀ t : unitInterval, ‖Φ y t‖ = ‖y‖) ∧
          (∀ y ∈ Y ∩ closedBall 0 ε₀, ∀ t : unitInterval,
            Φ y t ∈ (fun z : radialCone L ↦ (e.symm z : E)) '' (Subtype.val ⁻¹' U')) ∧
          ¬ IsThinGerm ((fun y ↦ Φ y 1) '' (Y ∩ closedBall 0 ε₀)))
    (harc : ∀ {N : ℕ} {L : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)},
      IsClosed L → ∀ (e : X ≃ₜ radialCone L),
      (∀ x : X, (e x : EuclideanSpace ℝ (Fin N)) = 0 ↔ (x : E) = 0) →
      (∃ c C : ℝ≥0, 0 < c ∧ 0 < C ∧ ∀ x y : X,
        (c : ENNReal) * innerEDistOn X x y ≤ innerEDistOn (radialCone L) (e x) (e y) ∧
          innerEDistOn (radialCone L) (e x) (e y) ≤ (C : ENNReal) * innerEDistOn X x y) →
      IsInnerBiLipschitzArcEquiv e) : ¬ IsFastCycle X Y :=
  let ⟨N, L, hL_closed, hIMC_to⟩ := hIMC
  not_isFastCycle_of_isInnerMetricallyConicalTo (L := L) hX_closed hL_closed hYX hIMC_to
    (hcone (N := N) hL_closed) (harc (N := N) hL_closed)

/-- **Fast-cycle obstruction to inner-metric conicality**: if a closed germ `X` contains a fast
cycle `Y` (under the cone-homotopy transport hypotheses), then `¬ IsInnerMetricallyConical X`. -/
theorem not_isInnerMetricallyConical_of_isFastCycle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X Y : Set E} (hX_closed : IsClosed X) (hfast : IsFastCycle X Y)
    (hcone : ∀ {N : ℕ} {L : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)},
      IsClosed L → ∀ (e : X ≃ₜ radialCone L), IsInnerBiLipschitzArcEquiv e →
        ∃ (ε₀ : ℝ) (U' : Set (EuclideanSpace ℝ (Fin N))) (Φ : E → unitInterval → E), 0 < ε₀ ∧
          IsHornicNeighborhood (radialCone L)
            ((fun x : X ↦ (e x : EuclideanSpace ℝ (Fin N))) ''
              (Subtype.val ⁻¹' (Y ∩ closedBall 0 ε₀))) U' ∧
          IsLinkHomotopy X (Y ∩ closedBall 0 ε₀) Φ ∧
          (∀ y ∈ Y ∩ closedBall 0 ε₀, ∀ t : unitInterval, ‖Φ y t‖ = ‖y‖) ∧
          (∀ y ∈ Y ∩ closedBall 0 ε₀, ∀ t : unitInterval,
            Φ y t ∈ (fun z : radialCone L ↦ (e.symm z : E)) '' (Subtype.val ⁻¹' U')) ∧
          ¬ IsThinGerm ((fun y ↦ Φ y 1) '' (Y ∩ closedBall 0 ε₀)))
    (harc : ∀ {N : ℕ} {L : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)},
      IsClosed L → ∀ (e : X ≃ₜ radialCone L),
      (∀ x : X, (e x : EuclideanSpace ℝ (Fin N)) = 0 ↔ (x : E) = 0) →
      (∃ c C : ℝ≥0, 0 < c ∧ 0 < C ∧ ∀ x y : X,
        (c : ENNReal) * innerEDistOn X x y ≤ innerEDistOn (radialCone L) (e x) (e y) ∧
          innerEDistOn (radialCone L) (e x) (e y) ≤ (C : ENNReal) * innerEDistOn X x y) →
      IsInnerBiLipschitzArcEquiv e) : ¬ IsInnerMetricallyConical X := fun hIMC ↦
  not_isFastCycle_of_isInnerMetricallyConical hX_closed hfast.2.1 hIMC hcone harc hfast
end InnerMetricallyConical

end PaperLib.LipschitzSingularity
