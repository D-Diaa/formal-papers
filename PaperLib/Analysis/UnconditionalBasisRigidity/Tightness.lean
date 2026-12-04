module

public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
public import PaperLib.Analysis.UnconditionalBasisRigidity.Hilbert
public import PaperLib.Analysis.UnconditionalBasisRigidity.ReflexivityBasis

import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Bases.Perturbation.Ambient

/-!
# Subspace Embeddings, Minimality, Total Incomparability, and Basis Tightness

This module develops the Ferenczi–Rosendal (2009) and Ferenczi–Godefroy (2012) subspace embedding
and basis-tightness invariants for Schauder and unconditional Schauder bases in Banach spaces over
`ℝ` or `ℂ`:

1. **Isomorphic embeddings, `j`-embeddings, minimality, total incomparability, and sequence
   equivalence**: `NormedSpace.EmbedsInto`, `NormedSpace.EmbedsWithConstant`,
   `NormedSpace.IsMinimal`, `NormedSpace.TotallyIncomparable`, and
   `NormedSpace.AreEquivalentSeq` (with uniform finite-sum norm characterization
   `NormedSpace.areEquivalentSeq_iff_exists_norm_sum_bounds`).
2. **Closed coordinate subspaces**: `GeneralSchauderBasis.basisSpan` with closedness, monotonicity,
   coordinate-vanishing, and infinite-dimensionality criteria.
3. **Basis tightness invariants**: `UnconditionalSchauderBasis.IsTightBySupport`,
   `UnconditionalSchauderBasis.IsTightIn`, `UnconditionalSchauderBasis.IsTight`,
   `UnconditionalSchauderBasis.IsTightWithConstantsIn`, and
   `UnconditionalSchauderBasis.IsTightWithConstants`.
4. **Structural consequences and classical witnesses**: tight-by-support implies tightness
   (`UnconditionalSchauderBasis.IsTightBySupport.isTight`), tight bases admit no closed
   infinite-dim. minimal subspaces (`UnconditionalSchauderBasis.IsTight.not_isMinimal_submodule`),
   tight unconditional-basis Banach spaces are reflexive
   (`UnconditionalSchauderBasis.IsTight.surjective_inclusionInDoubleDual`), whereas `ℓ^2(ℕ, 𝕜)`,
   `ℓ^1(ℕ, 𝕜)`, and `C₀(ℕ, 𝕜)` are minimal (`lp.isMinimal_two`, `lp.isMinimal_one`,
   `ZeroAtInftyContinuousMap.isMinimal`) and `ℓ^2(ℕ, 𝕜)` fails both tightness and tightness by
   support (`lp.not_isTight_two`, `lp.not_isTightBySupport_two`).

## Main declarations

- `NormedSpace.EmbedsInto`, `NormedSpace.EmbedsWithConstant`,
  `NormedSpace.embedsInto_iff_exists_embedsWithConstant`, `NormedSpace.IsMinimal`,
  `NormedSpace.TotallyIncomparable`, `NormedSpace.AreEquivalentSeq`,
  `NormedSpace.areEquivalentSeq_iff_exists_norm_sum_bounds`
- `GeneralSchauderBasis.basisSpan`, `GeneralSchauderBasis.not_moduleFinite`,
  `GeneralSchauderBasis.not_moduleFinite_basisSpan_of_infinite`
- `UnconditionalSchauderBasis.IsTightBySupport`, `UnconditionalSchauderBasis.IsTightIn`,
  `UnconditionalSchauderBasis.IsTight`, `UnconditionalSchauderBasis.IsTightWithConstantsIn`,
  `UnconditionalSchauderBasis.IsTightWithConstants`,
  `UnconditionalSchauderBasis.IsTightBySupport.isTight`,
  `UnconditionalSchauderBasis.IsTightWithConstants.isTight`,
  `UnconditionalSchauderBasis.IsTight.not_isMinimal_submodule`,
  `UnconditionalSchauderBasis.IsTight.surjective_inclusionInDoubleDual`
- `lp.isMinimal_two`, `lp.isMinimal_one`, `ZeroAtInftyContinuousMap.isMinimal`,
  `lp.not_isTight_two`, `lp.not_isTightBySupport_two`
-/

public section

noncomputable section

open Finset Filter Function Metric Set Topology
open scoped ENNReal NNReal lp ZeroAtInfty

namespace NormedSpace

section EmbeddingsAndMinimality

universe u


private def topCLE (𝕜 Y : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] : (⊤ : Submodule 𝕜 Y) ≃L[𝕜] Y where
  toLinearEquiv := Submodule.topEquiv
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

private def comapSubtypeEquiv {𝕜 Z : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {U V : Submodule 𝕜 Z} (h : U ≤ V) :
    U.comap V.subtype ≃L[𝕜] U where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, h y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk fun y ↦ h y.2).subtype_mk _

private def mapSubtypeEquiv {𝕜 Z : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (U : Submodule 𝕜 Z) (W : Submodule 𝕜 U) :
    W ≃L[𝕜] W.map U.subtype :=
  have hmemU (w : W.map U.subtype) : w.1 ∈ U := by
    obtain ⟨u, _, hu⟩ := w.2
    exact hu ▸ u.2
  have hmemW (w : W.map U.subtype) : (⟨w.1, hmemU w⟩ : U) ∈ W := by
    obtain ⟨u, hu, hwu⟩ := w.2
    exact (Subtype.ext hwu.symm : (⟨w.1, hmemU w⟩ : U) = u) ▸ hu
  { toLinearEquiv :=
      { toFun := fun u ↦ ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
        invFun := fun w ↦ ⟨⟨w.1, hmemU w⟩, hmemW w⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk hmemU).subtype_mk hmemW }

private lemma isClosed_coe_of_equiv_completeSpace {𝕜 Y Z : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {W : Submodule 𝕜 Z} (e : Y ≃L[𝕜] W) :
    IsClosed (W : Set Z) := by
  let u : Y ≃ᵤ W :=
    { toEquiv := e.toLinearEquiv.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  have : CompleteSpace W := u.completeSpace_iff.mp inferInstance
  exact (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

variable (𝕜 Y Z) in
/-- A normed `𝕜`-vector space `Y` **embeds isomorphically** into `Z` if there exists a submodule
`W : Submodule 𝕜 Z` admitting a topological `𝕜`-linear isomorphism `Y ≃L[𝕜] W`. -/
def EmbedsInto : Prop :=
  ∃ W : Submodule 𝕜 Z, Nonempty (Y ≃L[𝕜] W)

/-- Characterization of `EmbedsInto 𝕜 Y Z` via a submodule `W : Submodule 𝕜 Z` and `Y ≃L[𝕜] W`. -/
theorem embedsInto_def :
    EmbedsInto 𝕜 Y Z ↔ ∃ W : Submodule 𝕜 Z, Nonempty (Y ≃L[𝕜] W) := Iff.rfl

variable (𝕜 Y Z) in
/-- A normed `𝕜`-vector space `Y` **embeds with constant `j`** into `Z` if there exist
`T : Y →L[𝕜] Z` and `a, c > 0` with `a * c ≤ j`, `‖T y‖ ≤ a * ‖y‖`, and `‖y‖ ≤ c * ‖T y‖`. -/
def EmbedsWithConstant (j : ℕ) : Prop :=
  ∃ T : Y →L[𝕜] Z, ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ a * c ≤ j ∧
    (∀ y : Y, ‖T y‖ ≤ a * ‖y‖) ∧ (∀ y : Y, ‖y‖ ≤ c * ‖T y‖)

/-- Characterization of `EmbedsWithConstant 𝕜 Y Z j`. -/
theorem embedsWithConstant_def {j : ℕ} :
    EmbedsWithConstant 𝕜 Y Z j ↔
      ∃ T : Y →L[𝕜] Z, ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ a * c ≤ j ∧
        (∀ y : Y, ‖T y‖ ≤ a * ‖y‖) ∧ (∀ y : Y, ‖y‖ ≤ c * ‖T y‖) := Iff.rfl

/-- Every submodule `U : Submodule 𝕜 Z` embeds isomorphically into `Z`. -/
theorem embedsInto_subtype (U : Submodule 𝕜 Z) : EmbedsInto 𝕜 U Z :=
  ⟨U, ⟨ContinuousLinearEquiv.refl 𝕜 U⟩⟩

/-- Every topological `𝕜`-linear isomorphism `e : Y ≃L[𝕜] Z` induces `EmbedsInto 𝕜 Y Z`. -/
theorem embedsInto_of_continuousLinearEquiv (e : Y ≃L[𝕜] Z) : EmbedsInto 𝕜 Y Z :=
  ⟨⊤, ⟨e.trans (topCLE 𝕜 Z).symm⟩⟩

/-- Transitivity of `EmbedsInto`. -/
theorem EmbedsInto.trans (h₁ : EmbedsInto 𝕜 Y Z) (h₂ : EmbedsInto 𝕜 Z W) : EmbedsInto 𝕜 Y W := by
  obtain ⟨U₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨U₂, ⟨e₂⟩⟩ := h₂
  let U₃ : Submodule 𝕜 U₂ := U₁.map (e₂ : Z →ₗ[𝕜] U₂)
  let e₂' : U₁ ≃L[𝕜] U₃ :=
    { toLinearEquiv := e₂.toLinearEquiv.submoduleMap U₁
      continuous_toFun := (e₂.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e₂.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨U₃.map U₂.subtype, ⟨(e₁.trans e₂').trans (mapSubtypeEquiv U₂ U₃)⟩⟩

/-- Left congruence of `EmbedsInto` along a topological `𝕜`-linear isomorphism. -/
theorem EmbedsInto.congr_left (e : Y ≃L[𝕜] Z) : EmbedsInto 𝕜 Y W ↔ EmbedsInto 𝕜 Z W :=
  ⟨fun hYW ↦ (embedsInto_of_continuousLinearEquiv e.symm).trans hYW,
    fun hZW ↦ (embedsInto_of_continuousLinearEquiv e).trans hZW⟩

/-- Right congruence of `EmbedsInto` along a topological `𝕜`-linear isomorphism. -/
theorem EmbedsInto.congr_right (e : Z ≃L[𝕜] W) : EmbedsInto 𝕜 Y Z ↔ EmbedsInto 𝕜 Y W :=
  ⟨fun hYZ ↦ hYZ.trans (embedsInto_of_continuousLinearEquiv e),
    fun hYW ↦ hYW.trans (embedsInto_of_continuousLinearEquiv e.symm)⟩

/-- If `U₁ ≤ U₂` are submodules of `Z`, then `U₁` embeds isomorphically into `U₂`. -/
theorem embedsInto_of_le {U₁ U₂ : Submodule 𝕜 Z} (h : U₁ ≤ U₂) : EmbedsInto 𝕜 U₁ U₂ :=
  ⟨U₁.comap U₂.subtype, ⟨(comapSubtypeEquiv h).symm⟩⟩

/-- Right monotonicity of `EmbedsInto` under submodule inclusion. -/
theorem EmbedsInto.mono_right {U₁ U₂ : Submodule 𝕜 Z} (h : U₁ ≤ U₂) (hY : EmbedsInto 𝕜 Y U₁) :
    EmbedsInto 𝕜 Y U₂ :=
  hY.trans (embedsInto_of_le h)

/-- Left anti-monotonicity of `EmbedsInto` under submodule inclusion. -/
theorem EmbedsInto.mono_left {U₁ U₂ : Submodule 𝕜 Z} (h : U₁ ≤ U₂) (hU : EmbedsInto 𝕜 U₂ Y) :
    EmbedsInto 𝕜 U₁ Y :=
  (embedsInto_of_le h).trans hU

/-- An infinite-dimensional normed space cannot embed isomorphically into a finite-dimensional
normed space. -/
theorem not_embedsInto_of_not_moduleFinite_of_moduleFinite
    (hY : ¬ Module.Finite 𝕜 Y) [Module.Finite 𝕜 Z] : ¬ EmbedsInto 𝕜 Y Z :=
  fun ⟨_, ⟨e⟩⟩ ↦ hY e.symm.toLinearEquiv.finiteDimensional

/-- Monotonicity of `EmbedsWithConstant` in the embedding constant `j ≤ k`. -/
theorem EmbedsWithConstant.mono_nat {j k : ℕ} (hjk : j ≤ k) (h : EmbedsWithConstant 𝕜 Y Z j) :
    EmbedsWithConstant 𝕜 Y Z k :=
  let ⟨T, a, c, ha, hc, hac, hu, hl⟩ := h
  ⟨T, a, c, ha, hc, hac.trans (Nat.cast_le.mpr hjk), hu, hl⟩

/-- Right monotonicity of `EmbedsWithConstant` under submodule inclusion. -/
theorem EmbedsWithConstant.mono_right {U₁ U₂ : Submodule 𝕜 Z} (h : U₁ ≤ U₂) {j : ℕ}
    (hY : EmbedsWithConstant 𝕜 Y U₁ j) : EmbedsWithConstant 𝕜 Y U₂ j :=
  let ⟨T, a, c, ha, hc, hac, hu, hl⟩ := hY
  let incl : U₁ →L[𝕜] U₂ :=
    ⟨Submodule.inclusion h, continuous_subtype_val.subtype_mk fun x ↦ h x.2⟩
  ⟨incl.comp T, a, c, ha, hc, hac, hu, hl⟩

/-- Left anti-monotonicity of `EmbedsWithConstant` under submodule inclusion. -/
theorem EmbedsWithConstant.mono_left {U₁ U₂ : Submodule 𝕜 Z} (h : U₁ ≤ U₂) {j : ℕ}
    (hU : EmbedsWithConstant 𝕜 U₂ Y j) : EmbedsWithConstant 𝕜 U₁ Y j :=
  let ⟨T, a, c, ha, hc, hac, hu, hl⟩ := hU
  let incl : U₁ →L[𝕜] U₂ :=
    ⟨Submodule.inclusion h, continuous_subtype_val.subtype_mk fun x ↦ h x.2⟩
  ⟨T.comp incl, a, c, ha, hc, hac, fun u ↦ hu (incl u), fun u ↦ hl (incl u)⟩

/-- Every `j`-embedding induces an isomorphic embedding `EmbedsInto 𝕜 Y Z`. -/
theorem EmbedsWithConstant.embedsInto {j : ℕ} (h : EmbedsWithConstant 𝕜 Y Z j) :
    EmbedsInto 𝕜 Y Z := by
  obtain ⟨T, _, c, _, _, _, _, hlower⟩ := h
  have hinj : Injective T := fun x y hxy ↦ by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    simpa [map_sub, hxy] using hlower (x - y)
  let U : Submodule 𝕜 Z := LinearMap.range (T : Y →ₗ[𝕜] Z)
  let f : Y →L[𝕜] U := T.codRestrict U fun y ↦ ⟨y, rfl⟩
  let e : Y ≃ₗ[𝕜] U := LinearEquiv.ofBijective f.toLinearMap
    ⟨fun _ _ hxy ↦ hinj (congrArg Subtype.val hxy), fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩⟩
  have he_symm_cont : Continuous e.symm :=
    (e.symm.toLinearMap.mkContinuous c fun z ↦ by
      have hz : f (e.symm z) = z := e.apply_symm_apply z
      have h1 := hlower (e.symm z)
      have h2 : ‖T (e.symm z)‖ = ‖f (e.symm z)‖ := rfl
      rw [hz] at h2
      rwa [h2] at h1).continuous
  exact ⟨U, ⟨{
    toLinearEquiv := e
    continuous_toFun := f.continuous
    continuous_invFun := he_symm_cont }⟩⟩

/-- A normed space `Y` embeds isomorphically into `Z` if and only if it embeds with constant `j`
for some `j : ℕ`. -/
theorem embedsInto_iff_exists_embedsWithConstant :
    EmbedsInto 𝕜 Y Z ↔ ∃ j : ℕ, EmbedsWithConstant 𝕜 Y Z j := by
  refine ⟨fun ⟨U, ⟨e⟩⟩ ↦ ?_, fun ⟨_, hj⟩ ↦ hj.embedsInto⟩
  let T : Y →L[𝕜] Z := U.subtypeL.comp (e : Y →L[𝕜] U)
  let a : ℝ := max ‖(e : Y →L[𝕜] U)‖ 1
  let c : ℝ := max ‖(e.symm : U →L[𝕜] Y)‖ 1
  obtain ⟨j, hj⟩ := exists_nat_ge (a * c)
  refine ⟨j, T, a, c, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), hj, fun y ↦ ?_, fun y ↦ ?_⟩
  · exact ((e : Y →L[𝕜] U).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y))
  · calc ‖y‖ = ‖e.symm (e y)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖(e.symm : U →L[𝕜] Y)‖ * ‖e y‖ := (e.symm : U →L[𝕜] Y).le_opNorm (e y)
      _ ≤ c * ‖T y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg (T y))

/-- A continuous linear map `T : Y →L[𝕜] Z` bounded below by `c > 0` (`‖y‖ ≤ c * ‖T y‖`) induces
`EmbedsInto 𝕜 Y Z`. -/
theorem embedsInto_of_clm_norm_le {T : Y →L[𝕜] Z} {c : ℝ} (hc : 0 < c)
    (h : ∀ y : Y, ‖y‖ ≤ c * ‖T y‖) : EmbedsInto 𝕜 Y Z := by
  let a : ℝ := max ‖T‖ 1
  obtain ⟨j, hj⟩ := exists_nat_ge (a * c)
  have hemb : EmbedsWithConstant 𝕜 Y Z j :=
    ⟨T, a, c, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hc, hj,
      fun y ↦ (T.le_opNorm y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y)),
      h⟩
  exact hemb.embedsInto

variable (𝕜 X) in
/-- A normed `𝕜`-vector space `X` is **minimal** if every closed infinite-dimensional subspace
`W : Submodule 𝕜 X` contains an isomorphic copy of `X` (`EmbedsInto 𝕜 X W`). -/
def IsMinimal : Prop :=
  ∀ W : Submodule 𝕜 X, IsClosed (W : Set X) → ¬ Module.Finite 𝕜 W → EmbedsInto 𝕜 X W

/-- Characterization of `IsMinimal 𝕜 X`. -/
theorem isMinimal_def :
    IsMinimal 𝕜 X ↔
      ∀ W : Submodule 𝕜 X, IsClosed (W : Set X) → ¬ Module.Finite 𝕜 W → EmbedsInto 𝕜 X W :=
  Iff.rfl

/-- Transport of `IsMinimal` along a topological `𝕜`-linear isomorphism `e : Y ≃L[𝕜] Z`. -/
theorem IsMinimal.of_continuousLinearEquiv (hY : IsMinimal 𝕜 Y) (e : Y ≃L[𝕜] Z) :
    IsMinimal 𝕜 Z := by
  intro W hW_closed hW_inf
  let U : Submodule 𝕜 Y := W.comap (e : Y →ₗ[𝕜] Z)
  have hmemU (w : W) : e.symm w.1 ∈ U := by
    change e (e.symm w.1) ∈ W
    rw [e.apply_symm_apply]
    exact w.2
  let eUW : U ≃L[𝕜] W :=
    { toLinearEquiv :=
        { toFun := fun u ↦ ⟨e u.1, u.2⟩
          invFun := fun w ↦ ⟨e.symm w.1, hmemU w⟩
          left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
          right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
          map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add e u₁.1 u₂.1)
          map_smul' := fun c u ↦ Subtype.ext (map_smul e c u.1) }
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk fun u ↦ u.2
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk hmemU }
  exact (EmbedsInto.congr_left e).mp ((EmbedsInto.congr_right eUW).mp
    (hY U (hW_closed.preimage e.continuous) fun _ ↦ hW_inf eUW.toLinearEquiv.finiteDimensional))

/-- Topological `𝕜`-linear isomorphism invariance of `IsMinimal`. -/
theorem isMinimal_congr (e : Y ≃L[𝕜] Z) : IsMinimal 𝕜 Y ↔ IsMinimal 𝕜 Z :=
  ⟨fun hY ↦ hY.of_continuousLinearEquiv e, fun hZ ↦ hZ.of_continuousLinearEquiv e.symm⟩

/-- Every closed submodule of a minimal normed space is minimal. -/
theorem IsMinimal.submodule (hX : IsMinimal 𝕜 X) (U : Submodule 𝕜 X)
    (hU_closed : IsClosed (U : Set X)) : IsMinimal 𝕜 U := by
  intro W hW_closed hW_inf
  let eWW' : W ≃L[𝕜] W.map U.subtype := mapSubtypeEquiv U W
  exact (embedsInto_subtype U).trans ((EmbedsInto.congr_right eWW'.symm).mp
    (hX (W.map U.subtype) (hU_closed.isClosedEmbedding_subtypeVal.isClosedMap (W : Set U) hW_closed)
      fun _ ↦ hW_inf eWW'.symm.toLinearEquiv.finiteDimensional))

/-- If `X` contains an isomorphic copy of a complete infinite-dimensional space `Y` while `X`
does not embed into `Y`, then `X` is not minimal. -/
theorem not_isMinimal_of_embedsInto_not_embedsInto [CompleteSpace Y] (hY_inf : ¬ Module.Finite 𝕜 Y)
    (hemb : EmbedsInto 𝕜 Y X) (hnot : ¬ EmbedsInto 𝕜 X Y) : ¬ IsMinimal 𝕜 X := by
  intro hmin
  obtain ⟨W, ⟨e⟩⟩ := hemb
  exact hnot ((EmbedsInto.congr_right e).mpr
    (hmin W (isClosed_coe_of_equiv_completeSpace e)
      fun _ ↦ hY_inf e.symm.toLinearEquiv.finiteDimensional))

variable (𝕜 Y Z) in
/-- Two normed `𝕜`-vector spaces `Y` and `Z` are **totally incomparable** if no closed
infinite-dimensional subspace `V : Submodule 𝕜 Y` embeds isomorphically into `Z`. -/
def TotallyIncomparable : Prop :=
  ∀ V : Submodule 𝕜 Y, IsClosed (V : Set Y) → ¬ Module.Finite 𝕜 V → ¬ EmbedsInto 𝕜 V Z

/-- Characterization of `TotallyIncomparable 𝕜 Y Z`. -/
theorem totallyIncomparable_def :
    TotallyIncomparable 𝕜 Y Z ↔
      ∀ V : Submodule 𝕜 Y, IsClosed (V : Set Y) → ¬ Module.Finite 𝕜 V → ¬ EmbedsInto 𝕜 V Z :=
  Iff.rfl

/-- Symmetry of `TotallyIncomparable` when the target space `Z` is complete. -/
theorem TotallyIncomparable.symm [CompleteSpace Z] (h : TotallyIncomparable 𝕜 Y Z) :
    TotallyIncomparable 𝕜 Z Y := by
  intro V hV_closed hV_inf ⟨U, ⟨e⟩⟩
  have : CompleteSpace V := hV_closed.completeSpace_coe
  exact h U (isClosed_coe_of_equiv_completeSpace e)
    (fun _ ↦ hV_inf e.symm.toLinearEquiv.finiteDimensional)
    ((EmbedsInto.congr_left e.symm).mpr (embedsInto_subtype V))

/-- Right inheritance of `TotallyIncomparable` along `W ⊑ Z`. -/
theorem TotallyIncomparable.of_embedsInto_right (h : TotallyIncomparable 𝕜 Y Z)
    (hemb : EmbedsInto 𝕜 W Z) : TotallyIncomparable 𝕜 Y W :=
  fun V hV_closed hV_inf hVW ↦ h V hV_closed hV_inf (hVW.trans hemb)

/-- Left inheritance of `TotallyIncomparable` along `W ⊑ Y` when `W` is complete. -/
theorem TotallyIncomparable.of_embedsInto_left [CompleteSpace W] (h : TotallyIncomparable 𝕜 Y Z)
    (hemb : EmbedsInto 𝕜 W Y) : TotallyIncomparable 𝕜 W Z := by
  intro V hV_closed hV_inf hVZ
  have : CompleteSpace V := hV_closed.completeSpace_coe
  obtain ⟨U, ⟨e⟩⟩ := (embedsInto_subtype V).trans hemb
  exact h U (isClosed_coe_of_equiv_completeSpace e)
    (fun _ ↦ hV_inf e.symm.toLinearEquiv.finiteDimensional)
    ((EmbedsInto.congr_left e).mp hVZ)

/-- No infinite-dimensional normed space is totally incomparable with itself. -/
theorem not_totallyIncomparable_self (hY : ¬ Module.Finite 𝕜 Y) :
    ¬ TotallyIncomparable 𝕜 Y Y :=
  fun h ↦ h ⊤ isClosed_univ (fun _ ↦ hY (topCLE 𝕜 Y).toLinearEquiv.finiteDimensional)
    (embedsInto_subtype ⊤)

end EmbeddingsAndMinimality

section UniversePolymorphicHelpers

universe u

/-- Reflexivity of `EmbedsInto`. -/
theorem EmbedsInto.refl {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    EmbedsInto 𝕜 Y Y :=
  ⟨⊤, ⟨(topCLE 𝕜 Y).symm⟩⟩

/-- A Banach space `Y` and a normed space `Z` are totally incomparable if and only if no
infinite-dimensional Banach space `W` (in the universe of `Y`) embeds into both `Y` and `Z`. -/
theorem totallyIncomparable_iff_forall_completeSpace
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] :
    TotallyIncomparable 𝕜 Y Z ↔
      ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W],
        ¬ Module.Finite 𝕜 W → EmbedsInto 𝕜 W Y → ¬ EmbedsInto 𝕜 W Z := by
  refine ⟨fun h W _ _ _ hW_inf ⟨V, ⟨e⟩⟩ hWZ ↦ ?_, fun h V hV_closed hV_inf ↦ ?_⟩
  · exact h V (isClosed_coe_of_equiv_completeSpace e)
      (fun _ ↦ hW_inf e.symm.toLinearEquiv.finiteDimensional)
      ((EmbedsInto.congr_left e).mp hWZ)
  · have : CompleteSpace V := hV_closed.completeSpace_coe
    exact h V hV_inf (embedsInto_subtype V)

end UniversePolymorphicHelpers

section SequenceEquivalence

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

variable (𝕜) in
/-- Two sequences `u : ℕ → Y` and `v : ℕ → Z` are **equivalent** if there exists a topological
`𝕜`-linear isomorphism between their closed linear spans mapping `u n` to `v n` for every
`n : ℕ`. -/
def AreEquivalentSeq (u : ℕ → Y) (v : ℕ → Z) : Prop :=
  ∃ e : (Submodule.span 𝕜 (Set.range u)).topologicalClosure ≃L[𝕜]
      (Submodule.span 𝕜 (Set.range v)).topologicalClosure,
    ∀ n : ℕ, (e ⟨u n, Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_range_self n))⟩ : Z) = v n

/-- Characterization of `AreEquivalentSeq 𝕜 u v`. -/
theorem areEquivalentSeq_def {u : ℕ → Y} {v : ℕ → Z} :
    AreEquivalentSeq 𝕜 u v ↔
      ∃ e : (Submodule.span 𝕜 (Set.range u)).topologicalClosure ≃L[𝕜]
          (Submodule.span 𝕜 (Set.range v)).topologicalClosure,
        ∀ n : ℕ, (e ⟨u n, Submodule.le_topologicalClosure _
          (Submodule.subset_span (Set.mem_range_self n))⟩ : Z) = v n :=
  Iff.rfl

/-- Reflexivity of `AreEquivalentSeq`. -/
@[refl] theorem AreEquivalentSeq.refl (u : ℕ → Y) : AreEquivalentSeq 𝕜 u u :=
  ⟨ContinuousLinearEquiv.refl 𝕜 _, fun _ ↦ rfl⟩

/-- Symmetry of `AreEquivalentSeq`. -/
@[symm] theorem AreEquivalentSeq.symm {u : ℕ → Y} {v : ℕ → Z} (h : AreEquivalentSeq 𝕜 u v) :
    AreEquivalentSeq 𝕜 v u := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun n ↦ ?_⟩
  have hn : e ⟨u n, Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_range_self n))⟩ =
      ⟨v n, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))⟩ :=
    Subtype.ext (he n)
  exact congrArg Subtype.val (e.symm_apply_eq.mpr hn.symm)

/-- Transitivity of `AreEquivalentSeq`. -/
@[trans] theorem AreEquivalentSeq.trans {u : ℕ → Y} {v : ℕ → Z} {w : ℕ → W}
    (h₁ : AreEquivalentSeq 𝕜 u v) (h₂ : AreEquivalentSeq 𝕜 v w) : AreEquivalentSeq 𝕜 u w := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  refine ⟨e₁.trans e₂, fun n ↦ ?_⟩
  have hn : e₁ ⟨u n, Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_range_self n))⟩ =
      ⟨v n, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))⟩ :=
    Subtype.ext (he₁ n)
  change (e₂ (e₁ _) : W) = w n
  rw [hn, he₂ n]

/-- The topological `𝕜`-linear isomorphism between closed linear spans witnessing
`AreEquivalentSeq 𝕜 u v`. -/
def AreEquivalentSeq.continuousLinearEquiv {u : ℕ → Y} {v : ℕ → Z} (h : AreEquivalentSeq 𝕜 u v) :
    (Submodule.span 𝕜 (Set.range u)).topologicalClosure ≃L[𝕜]
      (Submodule.span 𝕜 (Set.range v)).topologicalClosure :=
  h.choose

/-- The witnessing isomorphism `h.continuousLinearEquiv` sends each `u n` to `v n`. -/
theorem AreEquivalentSeq.coe_continuousLinearEquiv_apply {u : ℕ → Y} {v : ℕ → Z}
    (h : AreEquivalentSeq 𝕜 u v) (n : ℕ) :
    (h.continuousLinearEquiv ⟨u n, Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_range_self n))⟩ : Z) = v n :=
  h.choose_spec n

private noncomputable def liftSpanLinearMap {u : ℕ → Y} {v : ℕ → Z} {C : ℝ}
    (hbound : ∀ (A : Finset ℕ) (a : ℕ → 𝕜), ‖∑ i ∈ A, a i • v i‖ ≤ C * ‖∑ i ∈ A, a i • u i‖) :
    Submodule.span 𝕜 (Set.range u) →ₗ[𝕜] Z := by
  classical
  let Su := Submodule.span 𝕜 (Set.range u)
  let Φu : (ℕ →₀ 𝕜) →ₗ[𝕜] Y := Finsupp.linearCombination 𝕜 u
  let Φv : (ℕ →₀ 𝕜) →ₗ[𝕜] Z := Finsupp.linearCombination 𝕜 v
  have hΦu_range : LinearMap.range Φu = Su := Finsupp.range_linearCombination (R := 𝕜) (v := u)
  have hker : LinearMap.ker Φu ≤ LinearMap.ker Φv := fun f hf ↦ by
    have hnorm : ‖Φv f‖ ≤ C * ‖(0 : Y)‖ := by
      calc ‖Φv f‖ ≤ C * ‖Φu f‖ := by
            simpa [Φu, Φv, Finsupp.linearCombination_apply, Finsupp.sum] using hbound f.support f
        _ = C * ‖(0 : Y)‖ := by rw [LinearMap.mem_ker.1 hf]
    rw [norm_zero, mul_zero] at hnorm
    exact LinearMap.mem_ker.2 (norm_le_zero_iff.1 hnorm)
  exact ((LinearMap.ker Φu).liftQ Φv hker).comp
    (Φu.quotKerEquivRange.symm.toLinearMap.comp (LinearEquiv.ofEq Su _ hΦu_range.symm).toLinearMap)

private lemma liftSpanLinearMap_apply {u : ℕ → Y} {v : ℕ → Z} {C : ℝ}
    (hbound : ∀ (A : Finset ℕ) (a : ℕ → 𝕜), ‖∑ i ∈ A, a i • v i‖ ≤ C * ‖∑ i ∈ A, a i • u i‖)
    {x : Submodule.span 𝕜 (Set.range u)} {f : ℕ →₀ 𝕜}
    (hf : Finsupp.linearCombination 𝕜 u f = x) :
    liftSpanLinearMap hbound x = Finsupp.linearCombination 𝕜 v f := by
  classical
  dsimp only [liftSpanLinearMap, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  let Φu : (ℕ →₀ 𝕜) →ₗ[𝕜] Y := Finsupp.linearCombination 𝕜 u
  have hinv : Φu.quotKerEquivRange.symm
      ((LinearEquiv.ofEq _ _ (Finsupp.range_linearCombination (R := 𝕜) (v := u)).symm) x) =
      Submodule.Quotient.mk f := by
    apply Φu.quotKerEquivRange.injective
    ext1
    change Φu.quotKerEquivRange (Φu.quotKerEquivRange.symm _) = Φu f
    rw [LinearEquiv.apply_symm_apply]
    exact hf.symm
  rw [hinv]
  rfl

private noncomputable def clmExtendSpan {u : ℕ → Y} {v : ℕ → Z} [CompleteSpace Z] {C : ℝ}
    (hbound : ∀ (A : Finset ℕ) (a : ℕ → 𝕜), ‖∑ i ∈ A, a i • v i‖ ≤ C * ‖∑ i ∈ A, a i • u i‖) :
    (Submodule.span 𝕜 (Set.range u)).topologicalClosure →L[𝕜]
      (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
  classical
  let Su := Submodule.span 𝕜 (Set.range u)
  let Φu : (ℕ →₀ 𝕜) →ₗ[𝕜] Y := Finsupp.linearCombination 𝕜 u
  let T₀_toFun : Su →ₗ[𝕜] Z := liftSpanLinearMap hbound
  have hT₀_mem (x : Su) : T₀_toFun x ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
    obtain ⟨f, hf⟩ := ((Finsupp.range_linearCombination (R := 𝕜) (v := u)).symm ▸ x.2 :
      (x : Y) ∈ LinearMap.range Φu)
    rw [show T₀_toFun x = Finsupp.linearCombination 𝕜 v f from liftSpanLinearMap_apply hbound hf]
    refine Submodule.le_topologicalClosure _ ?_
    rw [← Finsupp.range_linearCombination (R := 𝕜) (v := v)]
    exact ⟨f, rfl⟩
  let T₀ : Su →ₗ[𝕜] (Submodule.span 𝕜 (Set.range v)).topologicalClosure :=
    LinearMap.codRestrict _ T₀_toFun hT₀_mem
  have hT₀_bound (x : Su) : ‖T₀ x‖ ≤ C * ‖x‖ := by
    obtain ⟨f, hf⟩ := ((Finsupp.range_linearCombination (R := 𝕜) (v := u)).symm ▸ x.2 :
      (x : Y) ∈ LinearMap.range Φu)
    change ‖T₀_toFun x‖ ≤ C * ‖(x : Y)‖
    rw [liftSpanLinearMap_apply hbound hf, ← hf]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hbound f.support f
  let incl : Su →L[𝕜] Su.topologicalClosure :=
    ⟨Submodule.inclusion (Submodule.le_topologicalClosure Su),
      continuous_subtype_val.subtype_mk fun x ↦ Submodule.le_topologicalClosure Su x.2⟩
  exact (T₀.mkContinuous C hT₀_bound).extend incl

private lemma denseRange_inclusion_topologicalClosure (S : Submodule 𝕜 Y) :
    DenseRange (⟨Submodule.inclusion (Submodule.le_topologicalClosure S),
      continuous_subtype_val.subtype_mk fun x ↦ Submodule.le_topologicalClosure S x.2⟩ :
        S →L[𝕜] S.topologicalClosure) := by
  rw [denseRange_iff_closure_range]
  ext ⟨y, hy⟩
  simp only [Set.mem_univ, iff_true, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x, hxS, hxy⟩ := Metric.mem_closure_iff.1 hy ε hε
  exact ⟨⟨x, Submodule.le_topologicalClosure S hxS⟩, ⟨⟨x, hxS⟩, rfl⟩, hxy⟩

private lemma clmExtendSpan_apply {u : ℕ → Y} {v : ℕ → Z} [CompleteSpace Z] {C : ℝ}
    (hbound : ∀ (A : Finset ℕ) (a : ℕ → 𝕜), ‖∑ i ∈ A, a i • v i‖ ≤ C * ‖∑ i ∈ A, a i • u i‖)
    (n : ℕ) :
    (clmExtendSpan hbound
      ⟨u n, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))⟩ :
        Z) = v n := by
  classical
  let Su := Submodule.span 𝕜 (Set.range u)
  let incl : Su →L[𝕜] Su.topologicalClosure :=
    ⟨Submodule.inclusion (Submodule.le_topologicalClosure Su),
      continuous_subtype_val.subtype_mk fun x ↦ Submodule.le_topologicalClosure Su x.2⟩
  have hdense : DenseRange incl := denseRange_inclusion_topologicalClosure Su
  have hunif : IsUniformInducing incl :=
    (AddMonoidHomClass.isometry_of_norm incl fun _ ↦ rfl).isUniformInducing
  let xn : Su := ⟨u n, Submodule.subset_span (Set.mem_range_self n)⟩
  have heq : (⟨u n, Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_range_self n))⟩ : Su.topologicalClosure) = incl xn := rfl
  rw [heq]
  change ((clmExtendSpan hbound (incl xn)) : Z) = v n
  dsimp only [clmExtendSpan]
  rw [ContinuousLinearMap.extend_eq _ hdense hunif xn]
  change liftSpanLinearMap hbound xn = v n
  have hfxn : Finsupp.linearCombination 𝕜 u (Finsupp.single n (1 : 𝕜)) = xn := by simp [xn]
  rw [liftSpanLinearMap_apply hbound hfxn]
  simp [Finsupp.linearCombination_single]

private lemma dense_span_range_topologicalClosure (u : ℕ → Y) :
    Dense (Submodule.span 𝕜 (Set.range fun n ↦ (⟨u n,
      Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))⟩ :
        (Submodule.span 𝕜 (Set.range u)).topologicalClosure)) :
      Set (Submodule.span 𝕜 (Set.range u)).topologicalClosure) := by
  have hy_mem : ∀ y (hy : y ∈ Submodule.span 𝕜 (Set.range u)),
      (⟨y, Submodule.le_topologicalClosure _ hy⟩ :
        (Submodule.span 𝕜 (Set.range u)).topologicalClosure) ∈
      Submodule.span 𝕜 (Set.range fun n ↦ (⟨u n, Submodule.le_topologicalClosure _
        (Submodule.subset_span (Set.mem_range_self n))⟩ :
        (Submodule.span 𝕜 (Set.range u)).topologicalClosure)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨n, rfl⟩ := hz
      exact Submodule.subset_span ⟨n, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul k a _ ha => exact Submodule.smul_mem _ k ha
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  rintro ⟨x, hx⟩
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨y, hySu, hxy⟩ := Metric.mem_closure_iff.1 hx ε hε
  exact ⟨⟨y, Submodule.le_topologicalClosure _ hySu⟩, hy_mem y hySu, hxy⟩

/-- Two sequences in Banach spaces over `𝕜` are equivalent if and only if finite linear
combinations satisfy a uniform two-sided norm sandwich. -/
theorem areEquivalentSeq_iff_exists_norm_sum_bounds [CompleteSpace Y] [CompleteSpace Z]
    {u : ℕ → Y} {v : ℕ → Z} :
    AreEquivalentSeq 𝕜 u v ↔
      ∃ c > 0, ∃ C > 0, ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
        c * ‖∑ i ∈ A, a i • u i‖ ≤ ‖∑ i ∈ A, a i • v i‖ ∧
          ‖∑ i ∈ A, a i • v i‖ ≤ C * ‖∑ i ∈ A, a i • u i‖ := by
  constructor
  · rintro ⟨e, he⟩
    let Su := Submodule.span 𝕜 (Set.range u)
    let Sv := Submodule.span 𝕜 (Set.range v)
    set C := max ‖(e : Su.topologicalClosure →L[𝕜] Sv.topologicalClosure)‖ 1
    set K := max ‖(e.symm : Sv.topologicalClosure →L[𝕜] Su.topologicalClosure)‖ 1
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨K⁻¹, inv_pos.mpr hK, C, hC, fun A a ↦ ?_⟩
    let xA : Su.topologicalClosure :=
      ⟨∑ i ∈ A, a i • u i, Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i)))⟩
    let yA : Sv.topologicalClosure :=
      ⟨∑ i ∈ A, a i • v i, Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i)))⟩
    have hxA : xA = ∑ i ∈ A, a i • (⟨u i, Submodule.le_topologicalClosure _
        (Submodule.subset_span (Set.mem_range_self i))⟩ : Su.topologicalClosure) :=
      Subtype.ext (by simp [xA])
    have hxy : e xA = yA := by
      ext1
      have hcoe_sum (f : ℕ → Sv.topologicalClosure) :
          ((∑ i ∈ A, f i : Sv.topologicalClosure) : Z) = ∑ i ∈ A, (f i : Z) :=
        map_sum Sv.topologicalClosure.subtype f A
      rw [hxA, map_sum, hcoe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Submodule.coe_smul_of_tower, he i]
    constructor
    · rw [inv_mul_le_iff₀ hK]
      calc ‖∑ i ∈ A, a i • u i‖ = ‖xA‖ := rfl
        _ = ‖e.symm yA‖ := by rw [← hxy, e.symm_apply_apply]
        _ ≤ ‖(e.symm : Sv.topologicalClosure →L[𝕜] Su.topologicalClosure)‖ * ‖yA‖ :=
            (e.symm : Sv.topologicalClosure →L[𝕜] Su.topologicalClosure).le_opNorm yA
        _ ≤ K * ‖∑ i ∈ A, a i • v i‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · calc ‖∑ i ∈ A, a i • v i‖ = ‖yA‖ := rfl
        _ = ‖e xA‖ := by rw [← hxy]
        _ ≤ ‖(e : Su.topologicalClosure →L[𝕜] Sv.topologicalClosure)‖ * ‖xA‖ :=
            (e : Su.topologicalClosure →L[𝕜] Sv.topologicalClosure).le_opNorm xA
        _ ≤ C * ‖∑ i ∈ A, a i • u i‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · rintro ⟨c, hc, C, _, hbounds⟩
    have hupp (A : Finset ℕ) (a : ℕ → 𝕜) : ‖∑ i ∈ A, a i • v i‖ ≤ C * ‖∑ i ∈ A, a i • u i‖ :=
      (hbounds A a).2
    have hlow (A : Finset ℕ) (a : ℕ → 𝕜) :
        ‖∑ i ∈ A, a i • u i‖ ≤ c⁻¹ * ‖∑ i ∈ A, a i • v i‖ := by
      rw [← inv_mul_le_iff₀ (inv_pos.mpr hc), inv_inv]
      exact (hbounds A a).1
    let T := clmExtendSpan hupp
    let S := clmExtendSpan hlow
    let Su := Submodule.span 𝕜 (Set.range u)
    let Sv := Submodule.span 𝕜 (Set.range v)
    have hST : S.comp T = ContinuousLinearMap.id 𝕜 Su.topologicalClosure := by
      refine ContinuousLinearMap.ext_on (dense_span_range_topologicalClosure u) ?_
      rintro _ ⟨n, rfl⟩
      ext1
      have hTn : T ⟨u n, _⟩ = ⟨v n, Submodule.le_topologicalClosure _
          (Submodule.subset_span (Set.mem_range_self n))⟩ :=
        Subtype.ext (clmExtendSpan_apply hupp n)
      simp only [ContinuousLinearMap.comp_apply, hTn]
      exact clmExtendSpan_apply hlow n
    have hTS : T.comp S = ContinuousLinearMap.id 𝕜 Sv.topologicalClosure := by
      refine ContinuousLinearMap.ext_on (dense_span_range_topologicalClosure v) ?_
      rintro _ ⟨n, rfl⟩
      ext1
      have hSn : S ⟨v n, _⟩ = ⟨u n, Submodule.le_topologicalClosure _
          (Submodule.subset_span (Set.mem_range_self n))⟩ :=
        Subtype.ext (clmExtendSpan_apply hlow n)
      simp only [ContinuousLinearMap.comp_apply, hSn]
      exact clmExtendSpan_apply hupp n
    exact ⟨ContinuousLinearEquiv.equivOfInverse T S
      (fun x ↦ DFunLike.congr_fun hST x) (fun y ↦ DFunLike.congr_fun hTS y),
      fun n ↦ clmExtendSpan_apply hupp n⟩

end SequenceEquivalence

end NormedSpace

namespace GeneralSchauderBasis

section BasisSpan

variable {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X] {L : SummationFilter β}

/-- The closed linear span `basisSpan b S` of the basis vectors `{b i | i ∈ S}` in `X`. -/
@[expose] def basisSpan (b : GeneralSchauderBasis β 𝕜 X L) (S : Set β) : Submodule 𝕜 X :=
  (Submodule.span 𝕜 (b '' S)).topologicalClosure

/-- Unfolding identity for `GeneralSchauderBasis.basisSpan`. -/
theorem basisSpan_def (b : GeneralSchauderBasis β 𝕜 X L) (S : Set β) :
    b.basisSpan S = (Submodule.span 𝕜 (b '' S)).topologicalClosure := rfl

/-- The coordinate subspace `b.basisSpan S` is closed in `X`. -/
theorem isClosed_basisSpan (b : GeneralSchauderBasis β 𝕜 X L) (S : Set β) :
    IsClosed (b.basisSpan S : Set X) :=
  Submodule.isClosed_topologicalClosure _

/-- Every basis vector `b i` with `i ∈ S` belongs to `b.basisSpan S`. -/
theorem basis_mem_basisSpan (b : GeneralSchauderBasis β 𝕜 X L) {S : Set β} {i : β} (hi : i ∈ S) :
    b i ∈ b.basisSpan S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- Monotonicity of `b.basisSpan` with respect to set inclusion. -/
theorem basisSpan_mono (b : GeneralSchauderBasis β 𝕜 X L) {S T : Set β} (h : S ⊆ T) :
    b.basisSpan S ≤ b.basisSpan T :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (Set.image_mono h))

/-- Every coordinate functional outside `S` vanishes on `b.basisSpan S`. -/
theorem coord_eq_zero_of_mem_basisSpan (b : GeneralSchauderBasis β 𝕜 X L) {S : Set β} {i : β}
    (hi : i ∉ S) {x : X} (hx : x ∈ b.basisSpan S) : b.coord i x = 0 := by
  classical
  have hker : b.basisSpan S ≤ LinearMap.ker (b.coord i).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ (b.coord i).isClosed_ker
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    change b.coord i (b j) = 0
    simp [b.ortho, show j ≠ i from fun h ↦ hi (h ▸ hj)]
  exact hker hx

/-- Any normed space admitting a generalized Schauder basis indexed by an infinite type is
infinite-dimensional. -/
theorem not_moduleFinite [Infinite β] (b : GeneralSchauderBasis β 𝕜 X L) :
    ¬ Module.Finite 𝕜 X :=
  fun _ ↦ Infinite.not_finite b.linearIndependent.finite

/-- For any infinite subset `S ⊆ β`, the coordinate subspace `b.basisSpan S` is
infinite-dimensional. -/
theorem not_moduleFinite_basisSpan_of_infinite (b : GeneralSchauderBasis β 𝕜 X L) {S : Set β}
    (hS : S.Infinite) : ¬ Module.Finite 𝕜 (b.basisSpan S) := by
  have : Infinite S := hS.to_subtype
  let v : S → b.basisSpan S := fun i ↦ ⟨b i.1, b.basis_mem_basisSpan i.2⟩
  have hli : LinearIndependent 𝕜 v :=
    LinearIndependent.of_comp (b.basisSpan S).subtype
      (b.linearIndependent.comp Subtype.val Subtype.val_injective)
  exact fun _ ↦ Infinite.not_finite hli.finite

/-- The closed span `b.basisSpan ∅` of the empty subset is `⊥`. -/
@[simp, grind =] theorem basisSpan_empty [L.NeBot] (b : GeneralSchauderBasis β 𝕜 X L) :
    b.basisSpan ∅ = ⊥ := by
  ext x
  simp only [Submodule.mem_bot]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ (b.basisSpan ∅).zero_mem⟩
  have h0 : HasSum (fun i ↦ b.coord i x • b i) 0 L := by
    have hfun : (fun i ↦ b.coord i x • b i) = fun _ ↦ (0 : X) := by
      ext i
      rw [b.coord_eq_zero_of_mem_basisSpan (Set.notMem_empty i) hx, zero_smul]
    simpa only [hfun] using (hasSum_zero : HasSum (fun _ : β ↦ (0 : X)) 0 L)
  exact (b.expansion x).unique h0

/-- Along `[L.NeBot]`, the closed span `b.basisSpan Set.univ` of all basis vectors is `⊤`. -/
@[simp, grind =] theorem basisSpan_univ [L.NeBot] (b : GeneralSchauderBasis β 𝕜 X L) :
    b.basisSpan Set.univ = ⊤ := by
  ext x
  rw [basisSpan_def, Set.image_univ, eq_true Submodule.mem_top, iff_true,
    ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact b.dense_span x

end BasisSpan

end GeneralSchauderBasis

namespace UnconditionalSchauderBasis

section TightnessDefs

universe u

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- An unconditional Schauder basis `b : UnconditionalSchauderBasis ℕ 𝕜 X` is **tight by support**
if disjointly supported coordinate subspaces `b.basisSpan A` and `b.basisSpan B` are totally
incomparable whenever `Disjoint A B`. -/
def IsTightBySupport (b : UnconditionalSchauderBasis ℕ 𝕜 X) : Prop :=
  ∀ A B : Set ℕ, Disjoint A B →
    NormedSpace.TotallyIncomparable 𝕜 (b.basisSpan A) (b.basisSpan B)

/-- Characterization of `UnconditionalSchauderBasis.IsTightBySupport`. -/
theorem isTightBySupport_def (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    b.IsTightBySupport ↔
      ∀ A B : Set ℕ, Disjoint A B →
        NormedSpace.TotallyIncomparable 𝕜 (b.basisSpan A) (b.basisSpan B) :=
  Iff.rfl

/-- A normed space `Y` is **tight in `X`** relative to `b : UnconditionalSchauderBasis ℕ 𝕜 X` if
there exist successive nonempty finite sets `I 0 < I 1 < I 2 < ⋯` in `ℕ` such that for every
infinite set `J ⊆ ℕ`, `Y` does not embed into `b.basisSpan (⋃ j ∈ J, (I j : Set ℕ))ᶜ`. -/
def IsTightIn (b : UnconditionalSchauderBasis ℕ 𝕜 X) (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] : Prop :=
  ∃ I : ℕ → Finset ℕ,
    (∀ j, (I j).Nonempty ∧ ∀ a ∈ I j, ∀ c ∈ I (j + 1), a < c) ∧
      ∀ J : Set ℕ, J.Infinite →
        ¬ NormedSpace.EmbedsInto 𝕜 Y (b.basisSpan (⋃ j ∈ J, (I j : Set ℕ))ᶜ)

/-- Characterization of `UnconditionalSchauderBasis.IsTightIn`. -/
theorem isTightIn_def (b : UnconditionalSchauderBasis ℕ 𝕜 X) (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    b.IsTightIn Y ↔
      ∃ I : ℕ → Finset ℕ,
        (∀ j, (I j).Nonempty ∧ ∀ a ∈ I j, ∀ c ∈ I (j + 1), a < c) ∧
          ∀ J : Set ℕ, J.Infinite →
            ¬ NormedSpace.EmbedsInto 𝕜 Y (b.basisSpan (⋃ j ∈ J, (I j : Set ℕ))ᶜ) :=
  Iff.rfl

/-- An unconditional Schauder basis `b : UnconditionalSchauderBasis ℕ 𝕜 X` is **tight** if every
infinite-dimensional Banach space `Y` in the universe of `X` is tight in `X` relative to `b`. -/
def IsTight (b : UnconditionalSchauderBasis ℕ 𝕜 X) : Prop :=
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
    ¬ Module.Finite 𝕜 Y → b.IsTightIn Y

/-- Characterization of `UnconditionalSchauderBasis.IsTight`. -/
theorem isTight_def (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    b.IsTight ↔
      ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
        ¬ Module.Finite 𝕜 Y → b.IsTightIn Y :=
  Iff.rfl

/-- A normed space `Y` is **tight with constants in `X`** relative to
`b : UnconditionalSchauderBasis ℕ 𝕜 X` if there exist successive nonempty finite sets
`I 0 < I 1 < I 2 < ⋯` in `ℕ` such that `Y` does not embed with constant `j` into
`b.basisSpan (I j : Set ℕ)ᶜ` for any `j : ℕ`. -/
def IsTightWithConstantsIn (b : UnconditionalSchauderBasis ℕ 𝕜 X) (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] : Prop :=
  ∃ I : ℕ → Finset ℕ,
    (∀ j, (I j).Nonempty ∧ ∀ a ∈ I j, ∀ c ∈ I (j + 1), a < c) ∧
      ∀ j : ℕ, ¬ NormedSpace.EmbedsWithConstant 𝕜 Y (b.basisSpan (I j : Set ℕ)ᶜ) j

/-- Characterization of `UnconditionalSchauderBasis.IsTightWithConstantsIn`. -/
theorem isTightWithConstantsIn_def (b : UnconditionalSchauderBasis ℕ 𝕜 X) (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    b.IsTightWithConstantsIn Y ↔
      ∃ I : ℕ → Finset ℕ,
        (∀ j, (I j).Nonempty ∧ ∀ a ∈ I j, ∀ c ∈ I (j + 1), a < c) ∧
          ∀ j : ℕ, ¬ NormedSpace.EmbedsWithConstant 𝕜 Y (b.basisSpan (I j : Set ℕ)ᶜ) j :=
  Iff.rfl

/-- An unconditional Schauder basis `b : UnconditionalSchauderBasis ℕ 𝕜 X` is **tight with
constants** if every infinite-dimensional Banach space `Y` in the universe of `X` is tight with
constants in `X` relative to `b`. -/
def IsTightWithConstants (b : UnconditionalSchauderBasis ℕ 𝕜 X) : Prop :=
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
    ¬ Module.Finite 𝕜 Y → b.IsTightWithConstantsIn Y

/-- Characterization of `UnconditionalSchauderBasis.IsTightWithConstants`. -/
theorem isTightWithConstants_def (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    b.IsTightWithConstants ↔
      ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
        ¬ Module.Finite 𝕜 Y → b.IsTightWithConstantsIn Y :=
  Iff.rfl

end TightnessDefs

section TightnessAPI

universe u

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Upward transfer of `IsTightIn` along an isomorphic embedding `Y ⊑ Z`. -/
theorem IsTightIn.of_embedsInto {b : UnconditionalSchauderBasis ℕ 𝕜 X} (hY : b.IsTightIn Y)
    (hYZ : NormedSpace.EmbedsInto 𝕜 Y Z) : b.IsTightIn Z :=
  let ⟨I, hI, hno⟩ := hY
  ⟨I, hI, fun J hJ hZ ↦ hno J hJ (hYZ.trans hZ)⟩

/-- Isomorphic invariance of `IsTightIn`. -/
theorem IsTightIn.congr {b : UnconditionalSchauderBasis ℕ 𝕜 X} (e : Y ≃L[𝕜] Z) :
    b.IsTightIn Y ↔ b.IsTightIn Z :=
  ⟨fun hY ↦ hY.of_embedsInto (NormedSpace.embedsInto_of_continuousLinearEquiv e),
    fun hZ ↦ hZ.of_embedsInto (NormedSpace.embedsInto_of_continuousLinearEquiv e.symm)⟩

/-- Any normed space that does not embed into `X` is tight in `X`. -/
theorem isTightIn_of_not_embedsInto (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (h : ¬ NormedSpace.EmbedsInto 𝕜 Y X) : b.IsTightIn Y :=
  ⟨fun j ↦ {j}, fun j ↦ ⟨⟨j, Finset.mem_singleton_self j⟩, fun a ha c hc ↦ by
    rw [Finset.mem_singleton] at ha hc; omega⟩,
    fun _ _ hemb ↦ h (hemb.trans (NormedSpace.embedsInto_subtype _))⟩

/-- A tight Banach space with basis `b` is tight in itself. -/
theorem IsTight.isTightIn_self [CompleteSpace X] {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsTight) : b.IsTightIn X :=
  hb X b.not_moduleFinite

/-- A Banach space `X` with basis `b` is tight if and only if every closed infinite-dimensional
subspace `W : Submodule 𝕜 X` is tight in `X`. -/
theorem isTight_iff_forall_closed_submodule [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    b.IsTight ↔
      ∀ W : Submodule 𝕜 X, IsClosed (W : Set X) → ¬ Module.Finite 𝕜 W → b.IsTightIn W := by
  refine ⟨fun h W hW_closed hW_inf ↦ ?_, fun h Y _ _ _ hY_inf ↦ ?_⟩
  · have : CompleteSpace W := hW_closed.completeSpace_coe
    exact h W hW_inf
  · by_cases hYX : NormedSpace.EmbedsInto 𝕜 Y X
    · obtain ⟨W, ⟨e⟩⟩ := hYX
      exact (IsTightIn.congr e).mpr
        (h W (NormedSpace.isClosed_coe_of_equiv_completeSpace e)
          fun _ ↦ hY_inf e.symm.toLinearEquiv.finiteDimensional)
    · exact b.isTightIn_of_not_embedsInto hYX

private lemma successive_of_lt {I : ℕ → Finset ℕ}
    (hI : ∀ j, (I j).Nonempty ∧ ∀ a ∈ I j, ∀ c ∈ I (j + 1), a < c)
    {j k : ℕ} (hjk : j < k) : ∀ a ∈ I j, ∀ c ∈ I k, a < c := by
  induction hjk with
  | refl => exact (hI j).2
  | @step m hm ih =>
    intro a ha c hc
    obtain ⟨b, hb⟩ := (hI m).1
    exact lt_trans (ih a ha b hb) ((hI m).2 b hb c hc)

private lemma mem_le_of_successive {I : ℕ → Finset ℕ}
    (hI : ∀ j, (I j).Nonempty ∧ ∀ a ∈ I j, ∀ c ∈ I (j + 1), a < c) :
    ∀ j, ∀ x ∈ I j, j ≤ x := fun j ↦ by
  induction j with
  | zero => intro _ _; exact Nat.zero_le _
  | succ k ih =>
    intro x hx
    obtain ⟨a, ha⟩ := (hI k).1
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih a ha) ((hI k).2 a ha x hx))

/-- If `Y` is tight with constants in `X` relative to `b`, then `Y` is tight in `X` relative to
`b`. -/
theorem IsTightWithConstantsIn.isTightIn {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (h : b.IsTightWithConstantsIn Y) : b.IsTightIn Y := by
  obtain ⟨I, hI, hno⟩ := h
  refine ⟨I, hI, fun J hJ hemb ↦ ?_⟩
  obtain ⟨k, hk⟩ := NormedSpace.embedsInto_iff_exists_embedsWithConstant.mp hemb
  obtain ⟨j, hjJ, hkj⟩ := hJ.exists_gt k
  have hsub : (⋃ i ∈ J, (I i : Set ℕ))ᶜ ⊆ (I j : Set ℕ)ᶜ :=
    fun n hn hnIj ↦ hn (Set.mem_biUnion hjJ hnIj)
  exact hno j ((hk.mono_nat hkj.le).mono_right (b.basisSpan_mono hsub))

/-- Any normed space that does not embed into `X` is tight with constants in `X`. -/
theorem isTightWithConstantsIn_of_not_embedsInto (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (h : ¬ NormedSpace.EmbedsInto 𝕜 Y X) : b.IsTightWithConstantsIn Y :=
  ⟨fun j ↦ {j}, fun j ↦ ⟨⟨j, Finset.mem_singleton_self j⟩, fun a ha c hc ↦ by
    rw [Finset.mem_singleton] at ha hc; omega⟩,
    fun _ hemb ↦ h (hemb.embedsInto.trans (NormedSpace.embedsInto_subtype _))⟩

/-- Transport of `IsTightWithConstantsIn` along a topological `𝕜`-linear isomorphism `Y ≃L[𝕜] Z`. -/
theorem IsTightWithConstantsIn.of_continuousLinearEquiv {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (f : Y ≃L[𝕜] Z) (h : b.IsTightWithConstantsIn Y) : b.IsTightWithConstantsIn Z := by
  obtain ⟨I, hI, hno⟩ := h
  let c₁ : ℝ := max ‖(f : Y →L[𝕜] Z)‖ 1
  let c₂ : ℝ := max ‖(f.symm : Z →L[𝕜] Y)‖ 1
  have hc₁ : 0 < c₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc₂ : 0 < c₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨M, hM⟩ := exists_nat_ge (c₁ * c₂)
  let I' : ℕ → Finset ℕ := fun j ↦ I ((M + 1) * (j + 1))
  have hI' (j : ℕ) : (I' j).Nonempty ∧ ∀ a ∈ I' j, ∀ c ∈ I' (j + 1), a < c :=
    ⟨(hI _).1, successive_of_lt hI
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.succ_pos M))⟩
  refine ⟨I', hI', fun j hemb ↦ ?_⟩
  obtain ⟨T, a, c, ha, hc, hac, hupper, hlower⟩ := hemb
  refine hno ((M + 1) * (j + 1)) ⟨T.comp (f : Y →L[𝕜] Z), a * c₁, c * c₂,
    mul_pos ha hc₁, mul_pos hc hc₂, ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · calc (a * c₁) * (c * c₂) = (c₁ * c₂) * (a * c) := by ring
      _ ≤ (M : ℝ) * (j : ℝ) := mul_le_mul hM hac (mul_pos ha hc).le (Nat.cast_nonneg M)
      _ ≤ (((M + 1) * (j + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul (Nat.le_succ M) (Nat.le_succ j)
  · calc ‖T (f u)‖ ≤ a * ‖f u‖ := hupper (f u)
      _ ≤ a * (c₁ * ‖u‖) := mul_le_mul_of_nonneg_left
          (((f : Y →L[𝕜] Z).le_opNorm u).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))) ha.le
      _ = (a * c₁) * ‖u‖ := by ring
  · calc ‖u‖ = ‖f.symm (f u)‖ := by rw [f.symm_apply_apply]
      _ ≤ c₂ * ‖f u‖ := ((f.symm : Z →L[𝕜] Y).le_opNorm (f u)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg (f u)))
      _ ≤ c₂ * (c * ‖T (f u)‖) := mul_le_mul_of_nonneg_left (hlower (f u)) hc₂.le
      _ = (c * c₂) * ‖T (f u)‖ := by ring

/-- Every basis that is tight with constants is tight. -/
theorem IsTightWithConstants.isTight {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsTightWithConstants) : b.IsTight :=
  fun Y _ _ _ hY ↦ (hb Y hY).isTightIn

/-- A Banach space `X` with basis `b` is tight with constants if and only if every closed
infinite-dimensional subspace `W : Submodule 𝕜 X` is tight with constants in `X`. -/
theorem isTightWithConstants_iff_forall_closed_submodule [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    b.IsTightWithConstants ↔
      ∀ W : Submodule 𝕜 X, IsClosed (W : Set X) → ¬ Module.Finite 𝕜 W →
        b.IsTightWithConstantsIn W := by
  refine ⟨fun h W hW_closed hW_inf ↦ ?_, fun h Y _ _ _ hY_inf ↦ ?_⟩
  · have : CompleteSpace W := hW_closed.completeSpace_coe
    exact h W hW_inf
  · by_cases hYX : NormedSpace.EmbedsInto 𝕜 Y X
    · obtain ⟨W, ⟨e⟩⟩ := hYX
      exact (h W (NormedSpace.isClosed_coe_of_equiv_completeSpace e)
          fun _ ↦ hY_inf e.symm.toLinearEquiv.finiteDimensional).of_continuousLinearEquiv
        e.symm
    · exact b.isTightWithConstantsIn_of_not_embedsInto hYX

end TightnessAPI

section StructuralConsequences

universe u

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

private lemma exists_unit_mem_ker_of_not_finite_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {M : Submodule 𝕜 E} (hM_inf : ¬ Module.Finite 𝕜 M) {n : ℕ}
    (f : E →ₗ[𝕜] (Fin n → 𝕜)) :
    ∃ x ∈ M, ‖x‖ = 1 ∧ f x = 0 := by
  let fM : M →ₗ[𝕜] (Fin n → 𝕜) := f.comp M.subtype
  have hker_ne : LinearMap.ker fM ≠ ⊥ := fun hker ↦
    hM_inf (Module.Finite.of_injective fM (LinearMap.ker_eq_bot.1 hker))
  obtain ⟨⟨x, hxM⟩, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hx0' : x ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0'
  refine ⟨((‖x‖ : ℝ) : 𝕜)⁻¹ • x, M.smul_mem _ hxM, ?_, ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ hnx]
  · rw [map_smul, show f x = 0 from LinearMap.mem_ker.1 hx_mem, smul_zero]

omit [CompleteSpace X] in
private lemma gliding_block_step (b : UnconditionalSchauderBasis ℕ 𝕜 X) {M : Submodule 𝕜 X}
    (hM_inf : ¬ Module.Finite 𝕜 M) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (x z : X), n < m ∧ x ∈ M ∧ ‖x‖ = 1 ∧
      z = b.proj (Finset.Ico n m) x ∧ ‖x - z‖ < ε ∧ 1 / 2 ≤ ‖z‖ := by
  let f : X →ₗ[𝕜] (Fin n → 𝕜) :=
    { toFun := fun y i ↦ b.coord i.1 y
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
  obtain ⟨x, hxM, hxnorm, hfx⟩ := exists_unit_mem_ker_of_not_finite_local hM_inf f
  have hx_lt : ∀ i < n, b.coord i x = 0 := fun i hi ↦ congrFun hfx ⟨i, hi⟩
  have htend : Tendsto (fun m : ℕ ↦ b.proj (Finset.range m) x) atTop (𝓝 x) := by
    simpa [GeneralSchauderBasis.proj_apply] using (b.expansion x).tendsto_sum_nat
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.1 htend (min ε (1 / 2)) (lt_min hε (by norm_num))
  let m : ℕ := max (n + 1) m₀
  let z : X := b.proj (Finset.Ico n m) x
  have hz_eq : z = b.proj (Finset.range m) x := by
    simp only [z, GeneralSchauderBasis.proj_apply]
    have hsplit : Finset.range m = Finset.range n ∪ Finset.Ico n m := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range n) (Finset.Ico n m) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
    have hzero : ∑ i ∈ Finset.range n, b.coord i x • b i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hx_lt i (Finset.mem_range.1 hi), zero_smul]
    rw [hsplit, Finset.sum_union hdisj, hzero, zero_add]
  have hdist : ‖x - z‖ < min ε (1 / 2) := by
    rw [hz_eq, norm_sub_rev, ← dist_eq_norm]
    exact hm₀ m (le_max_right _ _)
  exact ⟨m, x, z, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _), hxM, hxnorm, rfl,
    hdist.trans_le (min_le_left _ _),
    by linarith [norm_le_norm_sub_add x z, hdist.le.trans (min_le_right _ _)]⟩

private lemma exists_perturbed_block_of_gap (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {M : Submodule 𝕜 X} (hM_inf : ¬ Module.Finite 𝕜 M)
    (gap : ℕ → ℕ) (hgap : ∀ n, n ≤ gap n) :
    ∃ (a e_end : ℕ → ℕ) (x z : ℕ → X),
      a 0 = gap 0 ∧ (∀ k, a (k + 1) = gap (e_end k)) ∧ (∀ k, a k < e_end k) ∧
      (∀ k, x k ∈ M) ∧ (∀ k, b.proj (Finset.Ico (a k) (e_end k)) (z k) = z k) ∧
      (∀ k, 1 / 2 ≤ ‖z k‖) ∧
      Nonempty ((Submodule.span 𝕜 (Set.range z)).topologicalClosure ≃L[𝕜]
        (Submodule.span 𝕜 (Set.range x)).topologicalClosure) := by
  classical
  have hKpos : 0 < 2 * (b.nnNormProjBound : ℝ) + 1 := by positivity
  let ε : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 3) / (2 * (b.nnNormProjBound : ℝ) + 1)
  let step : ∀ k n : ℕ, { t : ℕ × X × X //
      gap n < t.1 ∧ t.2.1 ∈ M ∧ ‖t.2.1‖ = 1 ∧
      t.2.2 = b.proj (Finset.Ico (gap n) t.1) t.2.1 ∧
      ‖t.2.1 - t.2.2‖ < ε k ∧ 1 / 2 ≤ ‖t.2.2‖ } := fun k n ↦ by
    have hex := gliding_block_step b hM_inf (gap n) (div_pos (by positivity) hKpos : 0 < ε k)
    exact ⟨(hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose),
      hex.choose_spec.choose_spec.choose_spec⟩
  let prev : ℕ → ℕ := Nat.rec 0 fun k p ↦ (step k p).1.1
  let a : ℕ → ℕ := fun k ↦ gap (prev k)
  let e_end : ℕ → ℕ := fun k ↦ (step k (prev k)).1.1
  let x : ℕ → X := fun k ↦ (step k (prev k)).1.2.1
  let z : ℕ → X := fun k ↦ (step k (prev k)).1.2.2
  have hlt : ∀ k, a k < e_end k := fun k ↦ (step k (prev k)).2.1
  have hm_lt : ∀ k, e_end k < e_end (k + 1) := fun k ↦
    lt_of_le_of_lt (hgap (e_end k)) (hlt (k + 1))
  let m : ℕ → ℕ := Nat.rec (a 0) fun k _ ↦ e_end k
  have hm_succ : ∀ k, m k < m (k + 1) := by
    intro k
    cases k with
    | zero => exact hlt 0
    | succ r => exact hm_lt r
  have hsum_single (s : Finset ℕ) {i : ℕ} (hi : i ∈ s) :
      ∑ r ∈ s, b.coord r (b i) • b r = b i := by
    rw [Finset.sum_eq_single i]
    · simp [b.ortho]
    · intro r _ hri; simp [b.ortho, hri]
    · intro hnot; exact (hnot hi).elim
  have hz_proj : ∀ k, b.proj (Finset.Ico (a k) (e_end k)) (z k) = z k := fun k ↦ by
    have hz_eq : z k = b.proj (Finset.Ico (a k) (e_end k)) (x k) := (step k (prev k)).2.2.2.2.1
    rw [hz_eq]
    simp only [GeneralSchauderBasis.proj_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    congr 1
    exact hsum_single _ hi
  have hz_proj_m : ∀ k, b.proj (Finset.Ico (m k) (m (k + 1))) (z k) = z k := by
    intro k
    have hsub : Finset.Ico (a k) (e_end k) ⊆ Finset.Ico (m k) (m (k + 1)) := by
      cases k with
      | zero => exact Finset.Subset.rfl
      | succ r => exact Finset.Ico_subset_Ico (hgap (e_end r)) le_rfl
    have hzk := hz_proj k
    rw [← hzk]
    simp only [GeneralSchauderBasis.proj_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    congr 1
    exact hsum_single _ (hsub hi)
  have hz_ge : ∀ k, 1 / 2 ≤ ‖z k‖ := fun k ↦ (step k (prev k)).2.2.2.2.2.2
  obtain ⟨bz, hbz_coe, hbz_coord⟩ :=
    b.exists_block hm_succ hz_proj_m (by norm_num : (0 : ℝ) < 1 / 2) hz_ge
  let Z : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range z)).topologicalClosure
  have : CompleteSpace Z := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let jZ : Z →ₗᵢ[𝕜] X := Z.subtypeₗᵢ
  have hterm_le (k : ℕ) : ‖bz.coord k‖ * ‖x k - jZ (bz k)‖ ≤ (1 / 2 : ℝ) ^ (k + 3) := by
    rw [show jZ (bz k) = z k from hbz_coe k]
    have hcoord2 : ‖bz.coord k‖ ≤ 2 * b.nnNormProjBound := by
      simpa [show ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 by norm_num] using hbz_coord k
    have hxz : ‖x k - z k‖ < ε k := (step k (prev k)).2.2.2.2.2.1
    calc ‖bz.coord k‖ * ‖x k - z k‖
        ≤ (2 * (b.nnNormProjBound : ℝ) + 1) * ε k :=
          (mul_le_mul hcoord2 hxz.le (norm_nonneg _) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (by linarith) (div_pos (by positivity) hKpos).le)
      _ = (1 / 2 : ℝ) ^ (k + 3) := mul_div_cancel₀ _ hKpos.ne'
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 3)) (1 / 4 : ℝ) := by
    convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)).mul_left
      ((1 / 2 : ℝ) ^ 3) using 1
    · ext k; ring
    · norm_num
  have hs : Summable (fun k ↦ ‖bz.coord k‖ * ‖x k - jZ (bz k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hgeom.summable
  have hθ : (∑' k, ‖bz.coord k‖ * ‖x k - jZ (bz k)‖) < 1 :=
    lt_of_le_of_lt (hs.tsum_le_tsum hterm_le hgeom.summable) (by rw [hgeom.tsum_eq]; norm_num)
  have hx_mem : ∀ k, x k ∈ M := fun k ↦ (step k (prev k)).2.2.1
  exact ⟨a, e_end, x, z, rfl, fun _ ↦ rfl, hlt, hx_mem, hz_proj, hz_ge,
    ⟨bz.ambientSmallPerturbationEquiv jZ x hs hθ⟩⟩

omit [CompleteSpace X] in
private lemma not_moduleFinite_span_of_disjoint_proj
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) {s : ℕ → Finset ℕ} {v : ℕ → X}
    (hdisj : Pairwise fun r k ↦ Disjoint (s r) (s k))
    (hproj : ∀ k, b.proj (s k) (v k) = v k) (hv : ∀ k, v k ≠ 0) :
    ¬ Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
  intro _
  let w : ℕ → (Submodule.span 𝕜 (Set.range v)).topologicalClosure := fun k ↦
    ⟨v k, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self k))⟩
  have hli : LinearIndependent 𝕜 w := by
    rw [linearIndependent_iff']
    intro A c hc k hk
    have hc' : ∑ r ∈ A, c r • v r = 0 := by simpa [w] using congrArg Subtype.val hc
    have hpk := congrArg (b.proj (s k)) hc'
    rw [map_sum, map_zero, Finset.sum_eq_single k] at hpk
    · rw [map_smul, hproj k] at hpk
      exact (smul_eq_zero.1 hpk).resolve_right (hv k)
    · intro r _ hrk
      have hpr0 : b.proj (s k) (v r) = 0 := by
        rw [GeneralSchauderBasis.proj_apply]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [← hproj r, GeneralSchauderBasis.proj_apply, map_sum,
          Finset.sum_eq_zero fun m hm ↦ ?_, zero_smul]
        have hne : m ≠ i := fun h ↦ Finset.disjoint_left.1 (hdisj hrk) hm (h ▸ hi)
        simp [b.ortho, hne.symm]
      rw [map_smul, hpr0, smul_zero]
    · intro hnot; exact (hnot hk).elim
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

/-- **Gowers' criterion**: every tight-by-support unconditional Schauder basis over `ℝ` or `ℂ` is
tight. -/
theorem IsTightBySupport.isTight {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsTightBySupport) : b.IsTight := by
  classical
  rw [b.isTight_iff_forall_closed_submodule]
  intro W hW_closed hW_inf
  obtain ⟨a, e_end, x, z, _, ha_succ, hlt, hx_mem, hz_proj, hz_ge, ⟨eZN⟩⟩ :=
    exists_perturbed_block_of_gap b hW_inf id (fun _ ↦ le_rfl)
  let I : ℕ → Finset ℕ := fun k ↦ Finset.Ico (a k) (e_end k)
  have hI (k : ℕ) : (I k).Nonempty ∧ ∀ r ∈ I k, ∀ s ∈ I (k + 1), r < s :=
    ⟨⟨a k, Finset.mem_Ico.2 ⟨le_rfl, hlt k⟩⟩, fun r hr s hs ↦ by
      rw [Finset.mem_Ico] at hr hs
      have hle : e_end k ≤ a (k + 1) := by rw [ha_succ k]; rfl
      omega⟩
  refine ⟨I, hI, fun J hJ hemb ↦ ?_⟩
  let φ : ℕ → ℕ := Nat.nth (· ∈ J)
  have hφ_mono : StrictMono φ := Nat.nth_strictMono hJ
  have hφ_mem (k : ℕ) : φ k ∈ J := Nat.nth_mem_of_infinite hJ k
  let z' : ℕ → X := z ∘ φ
  let Z' : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range z')).topologicalClosure
  let Z : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range z)).topologicalClosure
  let N : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range x)).topologicalClosure
  have hZ'_le : Z' ≤ Z := Submodule.topologicalClosure_mono
    (Submodule.span_mono (Set.range_comp_subset_range φ z))
  have hN_le : N ≤ W := Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hx_mem k)) hW_closed
  let A : Set ℕ := ⋃ k : ℕ, (I (φ k) : Set ℕ)
  let B : Set ℕ := (⋃ j ∈ J, (I j : Set ℕ))ᶜ
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro n hnA hnB
    obtain ⟨k, hnk⟩ := Set.mem_iUnion.1 hnA
    exact hnB (Set.mem_biUnion (hφ_mem k) hnk)
  have hZ'_le_A : Z' ≤ b.basisSpan A := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (b.isClosed_basisSpan A)
    rintro _ ⟨k, rfl⟩
    change z (φ k) ∈ b.basisSpan A
    rw [← hz_proj (φ k), GeneralSchauderBasis.proj_apply]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (b.basis_mem_basisSpan ?_)
    exact Set.mem_iUnion.2 ⟨k, hi⟩
  have hIφ_disj : Pairwise fun r k ↦ Disjoint (I (φ r)) (I (φ k)) := fun r k hrk ↦ by
    dsimp only
    rw [Finset.disjoint_left]
    intro i hir hik
    rcases lt_or_gt_of_ne hrk with hlt_rk | hgt_rk
    · have := successive_of_lt hI (hφ_mono hlt_rk) i hir _ hik
      omega
    · have := successive_of_lt hI (hφ_mono hgt_rk) _ hik i hir
      omega
  have hZ'_inf : ¬ Module.Finite 𝕜 Z' := not_moduleFinite_span_of_disjoint_proj b hIφ_disj
    (fun k ↦ hz_proj (φ k)) fun k h0 ↦ by
      linarith [hz_ge (φ k), norm_eq_zero.2 (show z (φ k) = 0 from h0)]
  have hemb_W : NormedSpace.EmbedsInto 𝕜 Z' W :=
    ((NormedSpace.embedsInto_of_le hZ'_le).trans
      (NormedSpace.embedsInto_of_continuousLinearEquiv eZN)).trans
      (NormedSpace.embedsInto_of_le hN_le)
  let Z'_in_A : Submodule 𝕜 (b.basisSpan A) := Z'.comap (b.basisSpan A).subtype
  have hZ'_cl_in_A : IsClosed (Z'_in_A : Set (b.basisSpan A)) :=
    (Submodule.isClosed_topologicalClosure _).preimage continuous_subtype_val
  have heZ' : Z'_in_A ≃L[𝕜] Z' := NormedSpace.comapSubtypeEquiv hZ'_le_A
  have hZ'_in_A_inf : ¬ Module.Finite 𝕜 Z'_in_A := fun _ ↦
    hZ'_inf heZ'.toLinearEquiv.finiteDimensional
  have hemb_B : NormedSpace.EmbedsInto 𝕜 Z'_in_A (b.basisSpan B) :=
    (NormedSpace.embedsInto_of_continuousLinearEquiv heZ').trans (hemb_W.trans hemb)
  exact hb A B hdisj Z'_in_A hZ'_cl_in_A hZ'_in_A_inf hemb_B

/-- No closed infinite-dimensional subspace of a Banach space with a tight unconditional Schauder
basis over `ℝ` or `ℂ` is minimal. -/
theorem IsTight.not_isMinimal_submodule {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsTight) {M : Submodule 𝕜 X} (hM_closed : IsClosed (M : Set X))
    (hM_inf : ¬ Module.Finite 𝕜 M) : ¬ NormedSpace.IsMinimal 𝕜 M := by
  classical
  intro hM_min
  have : CompleteSpace M := hM_closed.completeSpace_coe
  obtain ⟨I, hI, hno⟩ := hb M hM_inf
  let gap : ℕ → ℕ := fun n ↦ (I n).max' (hI n).1 + 1
  have hgap (n : ℕ) : n ≤ gap n :=
    Nat.le_succ_of_le (mem_le_of_successive hI n _ (Finset.max'_mem (I n) (hI n).1))
  obtain ⟨a, e_end, x, z, ha0, ha_succ, hlt, hx_mem, hz_proj, hz_ge, ⟨eZN⟩⟩ :=
    exists_perturbed_block_of_gap b hM_inf gap hgap
  let prev_seq : ℕ → ℕ := Nat.rec 0 fun k _ ↦ e_end k
  have hprev_eq (k : ℕ) : a k = gap (prev_seq k) := by
    cases k with
    | zero => exact ha0
    | succ r => exact ha_succ r
  have hprev_lt (k : ℕ) : prev_seq k < prev_seq (k + 1) := by
    cases k with
    | zero =>
      change 0 < e_end 0
      exact lt_of_le_of_lt (hgap 0) (ha0 ▸ hlt 0)
    | succ r =>
      change e_end r < e_end (r + 1)
      exact lt_of_le_of_lt (hgap (e_end r)) (ha_succ r ▸ hlt (r + 1))
  have hprev_mono : StrictMono prev_seq := strictMono_nat_of_lt_succ hprev_lt
  let J : Set ℕ := Set.range prev_seq
  have hJ_inf : J.Infinite := Set.infinite_range_of_injective hprev_mono.injective
  let Z : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range z)).topologicalClosure
  let N : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range x)).topologicalClosure
  have hN_le : N ≤ M := Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hx_mem k)) hM_closed
  have hZ_le : Z ≤ b.basisSpan (⋃ j ∈ J, (I j : Set ℕ))ᶜ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (b.isClosed_basisSpan _)
    rintro _ ⟨k, rfl⟩
    rw [← hz_proj k, GeneralSchauderBasis.proj_apply]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (b.basis_mem_basisSpan ?_)
    rw [Finset.mem_Ico] at hi
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_coe, not_exists, J, Set.mem_range]
    rintro _ ⟨r, rfl⟩ hir
    rcases le_or_gt r k with hrk | hkr
    · have himax : i ≤ (I (prev_seq k)).max' (hI _).1 := by
        rcases eq_or_lt_of_le hrk with rfl | hlt_rk
        · exact Finset.le_max' _ _ hir
        · exact le_of_lt (lt_of_lt_of_le (successive_of_lt hI (hprev_mono hlt_rk) i hir
            _ (Finset.max'_mem (I (prev_seq k)) (hI _).1)) le_rfl)
      have hle_ak : gap (prev_seq k) ≤ i := hprev_eq k ▸ hi.1
      dsimp only [gap] at hle_ak
      omega
    · have hk1_le : prev_seq (k + 1) ≤ prev_seq r :=
        hprev_mono.monotone (Nat.succ_le_of_lt hkr)
      have hle_i : prev_seq r ≤ i := mem_le_of_successive hI _ i hir
      have he_eq : e_end k = prev_seq (k + 1) := rfl
      omega
  have hIco_disj :
      Pairwise fun r k ↦ Disjoint (Finset.Ico (a r) (e_end r)) (Finset.Ico (a k) (e_end k)) :=
    fun r k hrk ↦ by
      dsimp only
      rw [Finset.disjoint_left]
      intro i hir hik
      rw [Finset.mem_Ico] at hir hik
      rcases lt_or_gt_of_ne hrk with hlt_rk | hgt_rk
      · have hk1 : prev_seq (r + 1) ≤ prev_seq k := hprev_mono.monotone (Nat.succ_le_of_lt hlt_rk)
        have hle_ak : prev_seq k ≤ gap (prev_seq k) := hgap (prev_seq k)
        have he_r : e_end r = prev_seq (r + 1) := rfl
        rw [hprev_eq k] at hik
        omega
      · have hr1 : prev_seq (k + 1) ≤ prev_seq r := hprev_mono.monotone (Nat.succ_le_of_lt hgt_rk)
        have hle_ar : prev_seq r ≤ gap (prev_seq r) := hgap (prev_seq r)
        have he_k : e_end k = prev_seq (k + 1) := rfl
        rw [hprev_eq r] at hir
        omega
  have hZ_inf : ¬ Module.Finite 𝕜 Z := not_moduleFinite_span_of_disjoint_proj b hIco_disj hz_proj
    fun k h0 ↦ by linarith [hz_ge k, norm_eq_zero.2 h0]
  let N_in_M : Submodule 𝕜 M := N.comap M.subtype
  have hN_in_M_closed : IsClosed (N_in_M : Set M) :=
    (Submodule.isClosed_topologicalClosure _).preimage continuous_subtype_val
  have heNM : N_in_M ≃L[𝕜] N := NormedSpace.comapSubtypeEquiv hN_le
  have hN_in_M_inf : ¬ Module.Finite 𝕜 N_in_M := fun _ ↦
    hZ_inf (heNM.trans eZN.symm).toLinearEquiv.finiteDimensional
  have hemb_M_Z : NormedSpace.EmbedsInto 𝕜 M Z :=
    (hM_min N_in_M hN_in_M_closed hN_in_M_inf).trans
      (NormedSpace.embedsInto_of_continuousLinearEquiv (heNM.trans eZN.symm))
  exact hno J hJ_inf (hemb_M_Z.trans (NormedSpace.embedsInto_of_le hZ_le))

/-- A Banach space admitting a tight unconditional Schauder basis over `ℝ` or `ℂ` is not
minimal. -/
theorem IsTight.not_isMinimal {b : UnconditionalSchauderBasis ℕ 𝕜 X} (hb : b.IsTight) :
    ¬ NormedSpace.IsMinimal 𝕜 X := fun hmin ↦ by
  let topEquiv : (⊤ : Submodule 𝕜 X) ≃L[𝕜] X := NormedSpace.topCLE 𝕜 X
  have htop_inf : ¬ Module.Finite 𝕜 (⊤ : Submodule 𝕜 X) := fun _ ↦
    b.not_moduleFinite topEquiv.toLinearEquiv.finiteDimensional
  exact hb.not_isMinimal_submodule isClosed_univ htop_inf
    (hmin.of_continuousLinearEquiv topEquiv.symm)

end StructuralConsequences

end UnconditionalSchauderBasis

section WitnessesAndReflexivity

/-- Every closed infinite-dimensional subspace of `ℓ^2(ℕ, 𝕜)` contains a copy of `ℓ^2(ℕ, 𝕜)`:
`ℓ^2(ℕ, 𝕜)` is a minimal Banach space over `ℝ` or `ℂ`. -/
theorem lp.isMinimal_two {𝕜 : Type*} [RCLike 𝕜] : NormedSpace.IsMinimal 𝕜 ℓ^2(ℕ, 𝕜) := by
  intro W hW_closed hW_inf
  obtain ⟨N, hNW, hN_closed, _, bN, hbN⟩ :=
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := 2) ENNReal.ofNat_ne_top
      ).exists_closed_infinite_unconditionalBasis hW_closed hW_inf
  have : CompleteSpace N := hN_closed.completeSpace_coe
  exact (NormedSpace.embedsInto_of_continuousLinearEquiv
    (bN.hilbertCoordEquiv hbN.isSeminormalized).symm).trans (NormedSpace.embedsInto_of_le hNW)

/-- Over `ℝ` or `ℂ`, `ℓ^1(ℕ, 𝕜)` is a minimal Banach space. -/
theorem lp.isMinimal_one {𝕜 : Type*} [RCLike 𝕜] : NormedSpace.IsMinimal 𝕜 ℓ^1(ℕ, 𝕜) := by
  intro W hW_closed hW_inf
  obtain ⟨N, hNW, _, ⟨eN⟩⟩ := lp.exists_closed_equiv_one hW_closed hW_inf
  exact (NormedSpace.embedsInto_of_continuousLinearEquiv eN.symm).trans
    (NormedSpace.embedsInto_of_le hNW)

/-- Over `ℝ` or `ℂ`, `C₀(ℕ, 𝕜)` is a minimal Banach space. -/
theorem ZeroAtInftyContinuousMap.isMinimal {𝕜 : Type*} [RCLike 𝕜] :
    NormedSpace.IsMinimal 𝕜 C₀(ℕ, 𝕜) := by
  intro W hW_closed hW_inf
  obtain ⟨N, hNW, _, ⟨eN⟩⟩ := ZeroAtInftyContinuousMap.exists_closed_equiv_self hW_closed hW_inf
  exact (NormedSpace.embedsInto_of_continuousLinearEquiv eN.symm).trans
    (NormedSpace.embedsInto_of_le hNW)

/-- Sharpness witness: the canonical unconditional basis of `ℓ^2(ℕ, 𝕜)` is not tight. -/
theorem lp.not_isTight_two {𝕜 : Type*} [RCLike 𝕜] :
    ¬ (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := 2) ENNReal.ofNat_ne_top).IsTight :=
  fun ht ↦ ht.not_isMinimal lp.isMinimal_two

/-- Sharpness witness: the canonical unconditional basis of `ℓ^2(ℕ, 𝕜)` is not tight by support. -/
theorem lp.not_isTightBySupport_two {𝕜 : Type*} [RCLike 𝕜] :
    ¬ (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := 2) ENNReal.ofNat_ne_top).IsTightBySupport :=
  fun hs ↦ lp.not_isTight_two hs.isTight

/-- Every Banach space `X` over `ℝ` or `ℂ` admitting a tight unconditional Schauder basis is
reflexive (`Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)`). -/
theorem UnconditionalSchauderBasis.IsTight.surjective_inclusionInDoubleDual
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {b : UnconditionalSchauderBasis ℕ 𝕜 X} (hb : b.IsTight) :
    Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) := by
  refine b.surjective_inclusionInDoubleDual_of_no_zeroAtInfty_no_lp_one
    (fun M hM_closed ↦ ⟨fun eM ↦ ?_⟩) (fun N hN_closed ↦ ⟨fun eN ↦ ?_⟩)
  · have hM_inf : ¬ Module.Finite 𝕜 M := fun _ ↦
      (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).not_moduleFinite
        eM.toLinearEquiv.finiteDimensional
    exact hb.not_isMinimal_submodule hM_closed hM_inf
      (ZeroAtInftyContinuousMap.isMinimal.of_continuousLinearEquiv eM.symm)
  · have hN_inf : ¬ Module.Finite 𝕜 N := fun _ ↦
      (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := 1) ENNReal.one_ne_top).not_moduleFinite
        eN.toLinearEquiv.finiteDimensional
    exact hb.not_isMinimal_submodule hN_closed hN_inf
      (lp.isMinimal_one.of_continuousLinearEquiv eN.symm)

end WitnessesAndReflexivity
