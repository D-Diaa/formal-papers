module

public import PaperLib.Analysis.CStarAlgebra.PureState
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.InnerProductSpace.RankOne

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Irreducible Left-Invertibility, Unitary Equivalence, and Liminal / Type I $C^*$-Algebras

This module develops three foundational results in the representation theory of complex
$C^*$-algebras:

1. **Unitary equivalence of $\ast$-representations (`NonUnitalStarAlgHom.IsUnitarilyEquivalent`,
   `StarAlgHom.IsUnitarilyEquivalent`)**:
   - Intertwining by a Hilbert-space linear isometry equivalence `U : H₁ ≃ₗᵢ[ℂ] H₂`, forming an
     equivalence relation that preserves injectivity of representing operators, topological
     irreducibility, and operator compactness.
2. **Irreducible-representation criterion for left, right, and two-sided invertibility**:
   - `CStarAlgebra.exists_left_inv_iff_forall_irreducible_injective`: in any unital complex
     $C^*$-algebra `A : Type u`, an element `a : A` admits a left inverse `b * a = 1` if and only
     if `π a` is injective on `H` for every `H : Type u` and every irreducible unital
     $\ast$-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)` (proved via spectral permanence of
     `star a * a`, Hahn–Banach state extension, Krein–Milman pure states on the zero-locus face of
     `TauCeti.stateSpace A`, and Segal's pure-state GNS theorem).
   - Companion criteria `CStarAlgebra.exists_right_inv_iff_forall_irreducible_injective_star`,
     `CStarAlgebra.isUnit_iff_forall_irreducible_injective_and_star`, and representative-family
     reduction `CStarAlgebra.exists_left_inv_iff_forall_family_injective`.
3. **Liminal (CCR) and Type I (postliminal) $C^*$-algebras (`CStarAlgebra.IsLiminal`,
   `CStarAlgebra.IsTypeI`)**:
   - `CStarAlgebra.IsLiminal A`: every irreducible $\ast$-representation `π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)`
     has range equal to the compact operators `{T | IsCompactOperator T}`.
   - `CStarAlgebra.IsTypeI A`: every irreducible $\ast$-representation `π` contains all compact
     operators `{T | IsCompactOperator T} ⊆ Set.range π`.
   - Compactness of Hilbert rank-one operators (`InnerProductSpace.isCompactOperator_rankOne`,
     `InnerProductSpace.isCompactOperator_rankOneDivNormSq`), `CStarAlgebra.IsLiminal.isTypeI`,
     `[Nontrivial]` concrete proofs `CStarAlgebra.isLiminal_complex` and
     `CStarAlgebra.isTypeI_complex`, closed two-sided ideal structure of compact preimages
     `CStarAlgebra.compactPreimageSubmodule`, and unitary-inequivalence separation
     `CStarAlgebra.IsTypeI.not_isUnitarilyEquivalent_of_vanish_on_compactPreimage`.

## Main declarations

* `NonUnitalStarAlgHom.IsUnitarilyEquivalent`, `StarAlgHom.IsUnitarilyEquivalent`,
  `NonUnitalStarAlgHom.IsUnitarilyEquivalent.injective_iff`,
  `NonUnitalStarAlgHom.IsUnitarilyEquivalent.isCompactOperator_iff`,
  `NonUnitalStarAlgHom.IsUnitarilyEquivalent.isIrreducible_iff`.
* `CStarAlgebra.exists_left_inv_iff_forall_irreducible_injective`,
  `CStarAlgebra.exists_right_inv_iff_forall_irreducible_injective_star`,
  `CStarAlgebra.isUnit_iff_forall_irreducible_injective_and_star`,
  `CStarAlgebra.exists_left_inv_iff_forall_family_injective`.
* `InnerProductSpace.isCompactOperator_rankOne`,
  `InnerProductSpace.isCompactOperator_rankOneDivNormSq`,
  `CStarAlgebra.IsLiminal`, `CStarAlgebra.IsTypeI`, `CStarAlgebra.IsLiminal.isTypeI`,
  `CStarAlgebra.isLiminal_complex`, `CStarAlgebra.isTypeI_complex`,
  `CStarAlgebra.compactPreimageSubmodule`, `CStarAlgebra.isClosed_compactPreimage`,
  `CStarAlgebra.IsTypeI.not_isUnitarilyEquivalent_of_vanish_on_compactPreimage`.
-/

public section

noncomputable section

open Set Filter WeakDual
open scoped ComplexOrder CStarAlgebra InnerProductSpace Topology

/-! ### 1. Unitary equivalence of Hilbert $\ast$-representations -/

namespace NonUnitalStarAlgHom

section UnitaryEquivalence

variable {A H₁ H₂ H₃ : Type*} [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]

/-- Two $\ast$-representations `π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)` and `π₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)`
are *unitarily equivalent* if there is a linear isometric equivalence `U : H₁ ≃ₗᵢ[ℂ] H₂`
intertwining their actions (`∀ a ξ, U (π₁ a ξ) = π₂ a (U ξ)`). -/
def IsUnitarilyEquivalent (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁))
    (π₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (a : A) (ξ : H₁), U (π₁ a ξ) = π₂ a (U ξ)

@[simp, grind =]
theorem isUnitarilyEquivalent_iff {π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)} :
    π₁.IsUnitarilyEquivalent π₂ ↔
      ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (a : A) (ξ : H₁), U (π₁ a ξ) = π₂ a (U ξ) := by rfl

/-- Reflexivity of unitary equivalence. -/
theorem IsUnitarilyEquivalent.refl (π : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) :
    π.IsUnitarilyEquivalent π :=
  ⟨LinearIsometryEquiv.refl ℂ H₁, fun _ _ ↦ rfl⟩

/-- Symmetry of unitary equivalence. -/
theorem IsUnitarilyEquivalent.symm {π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)} (h : π₁.IsUnitarilyEquivalent π₂) :
    π₂.IsUnitarilyEquivalent π₁ := by
  obtain ⟨U, hU⟩ := h
  refine ⟨U.symm, fun a η ↦ ?_⟩
  have h1 := hU a (U.symm η)
  rw [U.apply_symm_apply] at h1
  exact U.symm_apply_eq.mpr h1.symm

/-- Transitivity of unitary equivalence. -/
theorem IsUnitarilyEquivalent.trans {π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)} {π₃ : A →⋆ₙₐ[ℂ] (H₃ →L[ℂ] H₃)}
    (h₁₂ : π₁.IsUnitarilyEquivalent π₂) (h₂₃ : π₂.IsUnitarilyEquivalent π₃) :
    π₁.IsUnitarilyEquivalent π₃ := by
  obtain ⟨U, hU⟩ := h₁₂
  obtain ⟨V, hV⟩ := h₂₃
  refine ⟨U.trans V, fun a ξ ↦ ?_⟩
  change V (U (π₁ a ξ)) = π₃ a (V (U ξ))
  rw [hU, hV]

private lemma injective_of_isUnitarilyEquivalent
    {π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (heq : π₁.IsUnitarilyEquivalent π₂) {a : A} (hinj : Function.Injective (π₁ a)) :
    Function.Injective (π₂ a) := by
  obtain ⟨U, hU⟩ := heq
  intro η₁ η₂ hη
  have h0 : U (π₁ a (U.symm η₁)) = U (π₁ a (U.symm η₂)) := by
    rw [hU, hU, U.apply_symm_apply, U.apply_symm_apply, hη]
  exact U.symm.injective (hinj (U.injective h0))

/-- Unitarily equivalent representations agree on operator injectivity at every `a : A`. -/
theorem IsUnitarilyEquivalent.injective_iff {π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)} (h : π₁.IsUnitarilyEquivalent π₂) (a : A) :
    Function.Injective (π₁ a) ↔ Function.Injective (π₂ a) :=
  ⟨injective_of_isUnitarilyEquivalent h, injective_of_isUnitarilyEquivalent h.symm⟩

private lemma isCompactOperator_of_isUnitarilyEquivalent
    {π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (heq : π₁.IsUnitarilyEquivalent π₂) {a : A} (hcpt : IsCompactOperator (π₁ a)) :
    IsCompactOperator (π₂ a) := by
  obtain ⟨U, hU⟩ := heq
  have hfun : (π₂ a : H₂ → H₂) =
      (U.toContinuousLinearEquiv : H₁ →L[ℂ] H₂) ∘ (π₁ a : H₁ → H₁) ∘
        (U.symm.toContinuousLinearEquiv : H₂ →L[ℂ] H₁) := by
    ext η
    simp only [Function.comp_apply]
    change π₂ a η = U (π₁ a (U.symm η))
    rw [hU, U.apply_symm_apply]
  rw [hfun]
  exact (hcpt.comp_clm (U.symm.toContinuousLinearEquiv : H₂ →L[ℂ] H₁)).clm_comp
    (U.toContinuousLinearEquiv : H₁ →L[ℂ] H₂)

/-- Unitarily equivalent representations agree on operator compactness at every `a : A`. -/
theorem IsUnitarilyEquivalent.isCompactOperator_iff {π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)} (h : π₁.IsUnitarilyEquivalent π₂) (a : A) :
    IsCompactOperator (π₁ a) ↔ IsCompactOperator (π₂ a) :=
  ⟨isCompactOperator_of_isUnitarilyEquivalent h,
    isCompactOperator_of_isUnitarilyEquivalent h.symm⟩

private lemma isIrreducible_of_isUnitarilyEquivalent
    {π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (heq : π₁.IsUnitarilyEquivalent π₂) (hirr : π₁.IsIrreducible) :
    π₂.IsIrreducible := by
  obtain ⟨U, hU⟩ := heq
  rw [isIrreducible_iff_nontrivial_and_forall_denseRange] at hirr ⊢
  obtain ⟨hnt, hcyc⟩ := hirr
  refine ⟨U.toEquiv.symm.nontrivial, fun η hη v ↦ ?_⟩
  have hξ0 : U.symm η ≠ 0 := fun h0 ↦ hη (by simpa using congrArg U h0)
  have hd := hcyc (U.symm η) hξ0 (U.symm v)
  have himg : (fun a : A ↦ π₂ a η) = U ∘ (fun a : A ↦ π₁ a (U.symm η)) := by
    ext a
    simp only [Function.comp_apply, hU, U.apply_symm_apply]
  rw [himg, Set.range_comp]
  have hmem : v ∈ U '' closure (Set.range fun a : A ↦ π₁ a (U.symm η)) :=
    ⟨U.symm v, hd, U.apply_symm_apply v⟩
  exact image_closure_subset_closure_image U.continuous hmem

/-- Unitarily equivalent representations agree on topological irreducibility. -/
theorem IsUnitarilyEquivalent.isIrreducible_iff {π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)} (h : π₁.IsUnitarilyEquivalent π₂) :
    π₁.IsIrreducible ↔ π₂.IsIrreducible :=
  ⟨isIrreducible_of_isUnitarilyEquivalent h, isIrreducible_of_isUnitarilyEquivalent h.symm⟩

end UnitaryEquivalence

end NonUnitalStarAlgHom

namespace StarAlgHom

section UnitaryEquivalence

variable {A H₁ H₂ : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Unitary equivalence of unital $\ast$-representations `π₁` and `π₂`. -/
def IsUnitarilyEquivalent (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁))
    (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  π₁.toNonUnitalStarAlgHom.IsUnitarilyEquivalent π₂.toNonUnitalStarAlgHom

@[simp, grind =]
theorem isUnitarilyEquivalent_iff {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} :
    π₁.IsUnitarilyEquivalent π₂ ↔
      π₁.toNonUnitalStarAlgHom.IsUnitarilyEquivalent π₂.toNonUnitalStarAlgHom := by rfl

end UnitaryEquivalence

end StarAlgHom

/-! ### 2. Compactness of Hilbert rank-one operators -/

namespace InnerProductSpace

section RankOneCompact

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Every rank-one continuous linear operator `rankOne ℂ y x : E →L[ℂ] F` on a complex inner
product space is a compact operator. -/
theorem isCompactOperator_rankOne (y : F) (x : E) :
    IsCompactOperator (InnerProductSpace.rankOne ℂ y x) := by
  have hfun : (InnerProductSpace.rankOne ℂ y x : E → F) =
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) y) ∘ (innerSL ℂ x) := by
    ext v; simp
  rw [hfun]
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ x)).clm_comp
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) y)

/-- Every normalized rank-one operator `TauCeti.rankOneDivNormSq ℂ y x : E →L[ℂ] F` is compact. -/
theorem isCompactOperator_rankOneDivNormSq (y : F) (x : E) :
    IsCompactOperator (TauCeti.rankOneDivNormSq ℂ y x) := by
  rw [TauCeti.rankOneDivNormSq_def]
  exact (isCompactOperator_rankOne y x).smul _

end RankOneCompact

end InnerProductSpace

/-! ### 3. Irreducible-representation criterion for left / right / two-sided invertibility -/

namespace CStarAlgebra

section IrreducibleInvertibility

universe u
variable {A : Type u} [CStarAlgebra A]

/-- **Irreducible-representation criterion for left invertibility.** In a unital complex
$C^*$-algebra `A : Type u`, an element `a : A` has a left inverse (`∃ b : A, b * a = 1`) if and
only if `π a` is injective on `H` for every complex Hilbert space `H : Type u` and every
irreducible unital $\ast$-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)`. -/
theorem exists_left_inv_iff_forall_irreducible_injective (a : A) :
    (∃ b : A, b * a = 1) ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible → Function.Injective (π a) := by
  refine ⟨fun ⟨b, hba⟩ H _ _ _ π _ v₁ v₂ hv ↦ ?_, fun hall ↦ ?_⟩
  · have hsub : π a (v₁ - v₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hv
    have hba' : π b (π a (v₁ - v₂)) = v₁ - v₂ := by
      calc
        π b (π a (v₁ - v₂)) = (π b * π a) (v₁ - v₂) := by rw [mul_apply_eq_comp]
        _ = π (b * a) (v₁ - v₂) := by rw [map_mul]
        _ = π 1 (v₁ - v₂) := by rw [hba]
        _ = v₁ - v₂ := by simp
    rw [hsub, map_zero] at hba'
    exact sub_eq_zero.mp hba'.symm
  · rcases subsingleton_or_nontrivial A with hsub | hnt
    · exact ⟨0, Subsingleton.elim _ _⟩
    · by_contra hnot
      let _ : PartialOrder A := CStarAlgebra.spectralOrder A
      have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
      let x : A := star a * a
      have hx_nn : 0 ≤ x := star_mul_self_nonneg a
      have _ : IsStarNormal x := hx_nn.isSelfAdjoint.isStarNormal
      have hx_not_unit : ¬ IsUnit x := by
        rintro ⟨u, hu⟩
        refine hnot ⟨↑u⁻¹ * star a, ?_⟩
        rw [mul_assoc, show star a * a = (u : A) from hu.symm, Units.inv_mul]
      have h0_spec : (0 : ℂ) ∈ spectrum ℂ x := by
        rw [spectrum.mem_iff, map_zero, zero_sub]
        intro hneg
        exact hx_not_unit (by simpa using hneg.neg)
      let B := StarAlgebra.elemental ℂ x
      have _ : IsClosed (B : Set A) := StarAlgebra.elemental.isClosed ℂ x
      let xB : B := ⟨x, StarAlgebra.elemental.self_mem ℂ x⟩
      have h0_specB : (0 : ℂ) ∈ spectrum ℂ xB := by
        rwa [StarSubalgebra.spectrum_eq (S := B) (a := xB)]
      obtain ⟨χ, hχx⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp h0_specB
      let gB : B.toSubalgebra.toSubmodule →L[ℂ] ℂ :=
        ⟨(toStrongDual (χ : WeakDual ℂ B)).toLinearMap, (toStrongDual (χ : WeakDual ℂ B)).cont⟩
      have hgB_norm : ‖gB‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦
        ((toStrongDual (χ : WeakDual ℂ B)).le_opNorm y).trans <|
          mul_le_mul_of_nonneg_right
            (by simpa using WeakDual.CharacterSpace.norm_le_norm_one χ) (norm_nonneg _)
      obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq B.toSubalgebra.toSubmodule gB
      have hg1 : g 1 = 1 := (hg_ext ⟨1, B.one_mem⟩).trans (map_one χ)
      have hgnorm1 : ‖g‖ = 1 :=
        le_antisymm (hg_norm.trans_le hgB_norm) (by simpa [hg1] using g.le_opNorm 1)
      let χ_ext : WeakDual ℂ A := StrongDual.toWeakDual g
      have hχ_ext_mem : χ_ext ∈ TauCeti.stateSpace A :=
        TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr
          ⟨by simpa [χ_ext] using hgnorm1, hg1⟩
      have hχ_ext_x : χ_ext x = 0 := (hg_ext xB).trans hχx
      let F : Set (WeakDual ℂ A) := {φ ∈ TauCeti.stateSpace A | φ x = 0}
      have hF_ne : F.Nonempty := ⟨χ_ext, hχ_ext_mem, hχ_ext_x⟩
      have hF_closed : IsClosed F := TauCeti.isClosed_stateSpace.inter <|
        isClosed_eq (eval_continuous x) continuous_const
      have hF_extr : IsExtreme ℝ (TauCeti.stateSpace A) F := by
        refine ⟨sep_subset _ _, fun ψ₁ hψ₁ ψ₂ hψ₂ φ hφF ⟨u, v, hu, hv, _, hcomb⟩ ↦ ?_⟩
        subst hcomb
        have h₁_nn := Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace hψ₁ hx_nn)
        have h₂_nn := Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace hψ₂ hx_nn)
        have hsum_re : u * (ψ₁ x).re + v * (ψ₂ x).re = 0 := by
          have h0 : ((u • ψ₁ + v • ψ₂) x).re = 0 := by rw [hφF.2, Complex.zero_re]
          have hval : (u • ψ₁ + v • ψ₂) x = (u : ℂ) * ψ₁ x + (v : ℂ) * ψ₂ x := by
            simp [Complex.real_smul]
          rw [hval, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h0
          exact h0
        have hre₁ : (ψ₁ x).re = 0 := le_antisymm
          (le_of_not_gt fun hpos ↦ by linarith [mul_pos hu hpos, mul_nonneg hv.le h₂_nn.1])
          h₁_nn.1
        exact ⟨hψ₁, Complex.ext hre₁ h₁_nn.2.symm⟩
      have hF_cpt : IsCompact F :=
        TauCeti.isCompact_stateSpace.of_isClosed_subset hF_closed (sep_subset _ _)
      obtain ⟨φ, hφF⟩ := hF_cpt.extremePoints_nonempty hF_ne
      have hpure : φ ∈ extremePoints ℝ (TauCeti.stateSpace A) :=
        hF_extr.extremePoints_subset_extremePoints hφF
      let ω := TauCeti.stateToPositiveLinearMap φ hpure.1
      have hirr : ω.gnsStarAlgHom.IsIrreducible :=
        (TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible hpure.1).mp hpure
      have hinj := hall ω.GNS ω.gnsStarAlgHom hirr
      have hinner : ⟪ω.gnsStarAlgHom a ω.gnsVector, ω.gnsStarAlgHom a ω.gnsVector⟫_ℂ = 0 := by
        have hval : ⟪ω.gnsVector, ω.gnsStarAlgHom x ω.gnsVector⟫_ℂ = ω x := by
          simp [PositiveLinearMap.gnsStarAlgHom]
        have hadj : ω.gnsStarAlgHom x ω.gnsVector =
            (ω.gnsStarAlgHom a).adjoint (ω.gnsStarAlgHom a ω.gnsVector) := by
          dsimp [x]
          rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp]
        rw [← ContinuousLinearMap.adjoint_inner_right, ← hadj, hval]
        exact hφF.1.2
      have haξ : ω.gnsStarAlgHom a ω.gnsVector = ω.gnsStarAlgHom a 0 := by
        rw [map_zero, inner_self_eq_zero.mp hinner]
      have hξ0 : ω.gnsVector = 0 := hinj haξ
      have hξ_norm : ‖ω.gnsVector‖ = 1 :=
        ω.norm_gnsVector (TauCeti.map_one_of_mem_stateSpace hpure.1)
      rw [hξ0, norm_zero] at hξ_norm
      exact zero_ne_one hξ_norm

/-- **Right-invertibility criterion via irreducible representations.** An element `a : A` has a
right inverse (`∃ b : A, a * b = 1`) iff `π (star a)` is injective in every irreducible unital
$\ast$-representation `π`. -/
theorem exists_right_inv_iff_forall_irreducible_injective_star (a : A) :
    (∃ b : A, a * b = 1) ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible → Function.Injective (π (star a)) := by
  have hstar : (∃ b : A, a * b = 1) ↔ (∃ c : A, c * star a = 1) := by
    refine ⟨fun ⟨b, hab⟩ ↦ ⟨star b, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨star c, ?_⟩⟩
    · simpa [star_mul] using congrArg star hab
    · simpa [star_mul, star_star] using congrArg star hc
  rw [hstar, exists_left_inv_iff_forall_irreducible_injective]

/-- **Two-sided invertibility criterion via irreducible representations.** An element `a : A` is a
unit in `A` iff both `π a` and `π (star a)` are injective in every irreducible unital
$\ast$-representation `π` of `A`. -/
theorem isUnit_iff_forall_irreducible_injective_and_star (a : A) :
    IsUnit a ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible →
        Function.Injective (π a) ∧ Function.Injective (π (star a)) := by
  have hunit : IsUnit a ↔ (∃ b : A, b * a = 1) ∧ (∃ c : A, a * c = 1) := by
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨⟨↑u⁻¹, hu ▸ u.inv_mul⟩, ⟨↑u⁻¹, hu ▸ u.mul_inv⟩⟩, ?_⟩
    rintro ⟨⟨b, hba⟩, ⟨c, hac⟩⟩
    have hbc : b = c := by calc
      b = b * 1 := (mul_one b).symm
      _ = b * (a * c) := by rw [hac]
      _ = (b * a) * c := (mul_assoc b a c).symm
      _ = c := by rw [hba, one_mul]
    subst hbc
    exact ⟨⟨a, b, hac, hba⟩, rfl⟩
  rw [hunit, exists_left_inv_iff_forall_irreducible_injective,
    exists_right_inv_iff_forall_irreducible_injective_star]
  exact ⟨fun ⟨h₁, h₂⟩ H _ _ _ π hirr ↦ ⟨h₁ H π hirr, h₂ H π hirr⟩,
    fun h ↦ ⟨fun H _ _ _ π hirr ↦ (h H π hirr).1, fun H _ _ _ π hirr ↦ (h H π hirr).2⟩⟩

/-- **Representative-family reduction for left invertibility.** Suppose an indexed family
`(K i, σ i)_{i : ι}` of unital $\ast$-representations meets every unitary equivalence class of
irreducible representations of `A`. Then `a : A` is left-invertible iff `σ i a` is injective for
every `i : ι`. -/
theorem exists_left_inv_iff_forall_family_injective {ι : Type*}
    (K : ι → Type*) [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
    [∀ i, CompleteSpace (K i)] (σ : ∀ i, A →⋆ₐ[ℂ] (K i →L[ℂ] K i))
    (hcover : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible → ∃ i : ι, π.IsUnitarilyEquivalent (σ i))
    (a : A) :
    (∃ b : A, b * a = 1) ↔ ∀ i : ι, Function.Injective (σ i a) := by
  refine ⟨fun ⟨b, hba⟩ i v₁ v₂ hv ↦ ?_, fun hfam ↦ ?_⟩
  · have hsub : σ i a (v₁ - v₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hv
    have hba' : σ i b (σ i a (v₁ - v₂)) = v₁ - v₂ := by
      calc
        σ i b (σ i a (v₁ - v₂)) = (σ i b * σ i a) (v₁ - v₂) := by rw [mul_apply_eq_comp]
        _ = σ i (b * a) (v₁ - v₂) := by rw [map_mul]
        _ = σ i 1 (v₁ - v₂) := by rw [hba]
        _ = v₁ - v₂ := by simp
    rw [hsub, map_zero] at hba'
    exact sub_eq_zero.mp hba'.symm
  · rw [exists_left_inv_iff_forall_irreducible_injective]
    intro H _ _ _ π hirr
    obtain ⟨i, hi⟩ := hcover H π hirr
    exact (hi.injective_iff a).mpr (hfam i)

end IrreducibleInvertibility

/-! ### 4. Liminal (CCR) and Type I (postliminal) $C^*$-algebras -/

section LiminalAndTypeI

universe u

/-- A complex $C^*$-algebra `A : Type u` is **liminal** (CCR, Kaplansky) if for every complex
Hilbert space `H : Type u` and every irreducible $\ast$-representation `π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)`,
the image `Set.range π` equals the algebra `{T : H →L[ℂ] H | IsCompactOperator T}` of compact
operators on `H`. -/
def IsLiminal (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible →
    Set.range π = {T : H →L[ℂ] H | IsCompactOperator T}

@[simp, grind =]
theorem isLiminal_iff {A : Type u} [NonUnitalCStarAlgebra A] :
    IsLiminal A ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible →
        Set.range π = {T : H →L[ℂ] H | IsCompactOperator T} := by rfl

/-- A complex $C^*$-algebra `A : Type u` is **of Type I** (postliminal / GCR, Glimm) if for every
complex Hilbert space `H : Type u` and every irreducible $\ast$-representation
`π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)`, every compact operator on `H` belongs to `Set.range π`. -/
def IsTypeI (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible →
    {T : H →L[ℂ] H | IsCompactOperator T} ⊆ Set.range π

@[simp, grind =]
theorem isTypeI_iff {A : Type u} [NonUnitalCStarAlgebra A] :
    IsTypeI A ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible →
        {T : H →L[ℂ] H | IsCompactOperator T} ⊆ Set.range π := by rfl

/-- Every liminal $C^*$-algebra is of Type I. -/
theorem IsLiminal.isTypeI {A : Type u} [NonUnitalCStarAlgebra A] (h : IsLiminal A) :
    IsTypeI A :=
  fun H _ _ _ π hirr ↦ (h H π hirr).symm.subset

/-- The scalar $C^*$-algebra `ℂ` is liminal: every irreducible $\ast$-representation of `ℂ` acts
on a one-dimensional Hilbert space, where both `Set.range π` and the compact operators coincide
with all bounded linear operators. -/
theorem isLiminal_complex : IsLiminal ℂ := by
  intro H _ _ _ π hirr
  rw [NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_forall_denseRange] at hirr
  obtain ⟨hnt, hcyc⟩ := hirr
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : H)
  have hπ1_ne : π 1 ξ₀ ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hrng : (Set.range fun c : ℂ ↦ π c ξ₀) = {0} := by
      ext w; simp only [Set.mem_range, Set.mem_singleton_iff]
      refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hw ↦ ⟨0, by simp [hw]⟩⟩
      have hc' : π (c • (1 : ℂ)) ξ₀ = w := by simpa using hc
      rw [map_smul, smul_apply, h0, smul_zero] at hc'
      exact hc'.symm
    have hmem := hcyc ξ₀ hξ₀ v
    rw [hrng, closure_singleton, Set.mem_singleton_iff] at hmem
    exact hv hmem
  let e : H := π 1 ξ₀
  have hspan_dense : Dense (Submodule.span ℂ {e} : Set H) := by
    intro v
    refine closure_mono ?_ (hcyc ξ₀ hξ₀ v)
    rintro _ ⟨c, rfl⟩
    change π c ξ₀ ∈ (Submodule.span ℂ {e} : Set H)
    have hc : π c ξ₀ = c • e := by
      conv_lhs => rw [show c = c • (1 : ℂ) by simp, map_smul]
      rfl
    rw [hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton e))
  have hspan_closed : IsClosed (Submodule.span ℂ {e} : Set H) :=
    (Submodule.span ℂ {e}).isClosed_of_finiteDimensional
  have hspan_univ : (Submodule.span ℂ {e} : Set H) = Set.univ :=
    hspan_closed.closure_eq ▸ hspan_dense.closure_eq
  have hvec : ∀ v : H, ∃ c : ℂ, v = c • e := fun v ↦ by
    have hv_set : v ∈ (Submodule.span ℂ {e} : Set H) := by
      rw [hspan_univ]
      exact Set.mem_univ v
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_set
    exact ⟨c, rfl⟩
  have hπ1_e : π 1 e = e := by
    change π 1 (π 1 ξ₀) = π 1 ξ₀
    rw [← mul_apply_eq_comp, ← map_mul, one_mul]
  have hπ_eq_smul : ∀ c : ℂ, π c = c • (1 : H →L[ℂ] H) := fun c ↦ by
    ext v
    obtain ⟨d, rfl⟩ := hvec v
    have hc1 : c = c • (1 : ℂ) := by simp
    conv_lhs => rw [hc1]
    rw [map_smul, map_smul, smul_apply, hπ1_e]
    simp [smul_smul, mul_comm]
  ext T
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    have hrank : π c = TauCeti.rankOneDivNormSq ℂ (π c e) e := by
      ext v
      obtain ⟨d, rfl⟩ := hvec v
      rw [map_smul, map_smul, TauCeti.rankOneDivNormSq_apply_self _ hπ1_ne]
    rw [Set.mem_ofPred_eq, hrank]
    exact InnerProductSpace.isCompactOperator_rankOneDivNormSq (π c e) e
  · intro _
    obtain ⟨c, hc⟩ := hvec (T e)
    refine ⟨c, ?_⟩
    rw [hπ_eq_smul c]
    ext v
    obtain ⟨d, rfl⟩ := hvec v
    simp only [smul_apply, one_apply_eq_self, T.map_smul, hc, smul_smul, mul_comm]

/-- The scalar $C^*$-algebra `ℂ` is of Type I. -/
theorem isTypeI_complex : IsTypeI ℂ :=
  isLiminal_complex.isTypeI

/-- For any $\ast$-representation `π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)`, the preimage
`{a : A | IsCompactOperator (π a)}` is a `ℂ`-submodule of `A` closed under two-sided multiplication
in `A`. -/
def compactPreimageSubmodule {A H : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Submodule ℂ A where
  carrier := {a : A | IsCompactOperator (π a)}
  add_mem' {a b} ha hb := by
    change IsCompactOperator (π (a + b))
    rw [map_add]
    exact ha.add hb
  zero_mem' := by
    change IsCompactOperator (π 0)
    rw [map_zero]
    exact isCompactOperator_zero
  smul_mem' c {a} ha := by
    change IsCompactOperator (π (c • a))
    rw [map_smul]
    exact ha.smul c

@[simp, grind =]
theorem mem_compactPreimageSubmodule_iff {A H : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {a : A} :
    a ∈ compactPreimageSubmodule π ↔ IsCompactOperator (π a) := by rfl

/-- Two-sided ideal absorption of `compactPreimageSubmodule π`. -/
theorem mul_mem_compactPreimageSubmodule {A H : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {a b c : A} (hb : b ∈ compactPreimageSubmodule π) :
    a * b * c ∈ compactPreimageSubmodule π := by
  change IsCompactOperator (π (a * b * c))
  have hfun : (π (a * b * c) : H → H) = (π a) ∘ (π b) ∘ (π c) := by
    ext v
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    rfl
  rw [hfun]
  exact (hb.comp_clm (π c)).clm_comp (π a)

/-- Norm-closedness of the compact-operator preimage `{a : A | IsCompactOperator (π a)}`. -/
theorem isClosed_compactPreimage {A H : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    IsClosed {a : A | IsCompactOperator (π a)} := by
  have hcont : Continuous π :=
    continuous_of_linear_of_bound π.map_add (fun c a ↦ π.map_smul c a) (C := 1)
      (fun a ↦ by simpa using NonUnitalStarAlgHom.norm_apply_le π a)
  exact isClosed_setOfPred_isCompactOperator.preimage hcont

/-- **Type I compact-ideal separation.** Let `A` be a Type I $C^*$-algebra and `π` an irreducible
$\ast$-representation of `A` on `H`. If another $\ast$-representation `π'` on `H'` vanishes on all
elements `a ∈ A` for which `π a` is compact, then `π'` is *not* unitarily equivalent to `π`. -/
theorem IsTypeI.not_isUnitarilyEquivalent_of_vanish_on_compactPreimage
    {A : Type u} [NonUnitalCStarAlgebra A] (hI : IsTypeI A)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hirr : π.IsIrreducible)
    {π' : A →⋆ₙₐ[ℂ] (H' →L[ℂ] H')}
    (hvanish : ∀ a : A, IsCompactOperator (π a) → π' a = 0) :
    ¬ π.IsUnitarilyEquivalent π' := by
  rintro ⟨U, hU⟩
  have hnt : Nontrivial H :=
    ((NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_forall_denseRange).mp hirr).1
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  let P : H →L[ℂ] H := TauCeti.rankOneDivNormSq ℂ ξ ξ
  have hPcpt : IsCompactOperator P := InnerProductSpace.isCompactOperator_rankOneDivNormSq ξ ξ
  obtain ⟨a₀, ha₀⟩ := hI H π hirr hPcpt
  have hπ'0 : π' a₀ = 0 := hvanish a₀ (ha₀.symm ▸ hPcpt)
  have hUξ : U ξ = 0 := by
    calc
      U ξ = U (P ξ) := congrArg U (TauCeti.rankOneDivNormSq_apply_self ξ hξ).symm
      _ = U (π a₀ ξ) := by rw [ha₀]
      _ = π' a₀ (U ξ) := hU a₀ ξ
      _ = 0 := by rw [hπ'0]; simp
  exact hξ (U.injective (hUξ.trans (map_zero U).symm))

end LiminalAndTypeI

end CStarAlgebra
