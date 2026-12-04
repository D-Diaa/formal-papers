module

public import PaperLib.Analysis.SubnormalOperator.Basic
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map

/-!
# Semispectral Measures, Norm Equality, and Strong Stability of Subnormal Operators

Semispectral measure theory and strong stability for subnormal operators on complex Hilbert spaces:

- Semispectral measure `IsMinimalNormalExtension.semispectralMeasure` of a minimal normal extension
  `(ι, N)` of `S` (`ι† ∘L E(Δ ∩ σ(N)) ∘L ι`), with `_def`, `_apply`, diagonal-measure evaluation,
  self-adjointness, positivity, empty/univ normalization, and Loewner monotonicity.
- Uniqueness across minimal normal extensions (`IsMinimalNormalExtension.semispectralMeasure_eq`),
  faithfulness (`IsMinimalNormalExtension.semispectralMeasure_eq_zero_iff`), and minimal normal
  extension norm equality (`IsMinimalNormalExtension.norm_eq`: `‖N‖ = ‖S‖`).
- Canonical semispectral measure `IsSubnormal.semispectralMeasure` with extension independence.
- Strong stability (`ContinuousLinearMap.IsStronglyStable`), contraction asymptotics, strong
  stability characterizations (`IsSubnormal.isStronglyStable_tfae`,
  `IsMinimalNormalExtension.isStronglyStable_iff`), and 2D witnesses on `WithLp 2 (ℂ × ℂ)`.

## Main declarations

- `IsMinimalNormalExtension.semispectralMeasure`, `semispectralMeasure_def`,
  `semispectralMeasure_apply`, `inner_semispectralMeasure`, `inner_semispectralMeasure_self`,
  `isSelfAdjoint_semispectralMeasure`, `isPositive_semispectralMeasure`,
  `semispectralMeasure_empty`, `semispectralMeasure_univ`, `semispectralMeasure_congr`,
  `semispectralMeasure_mono`.
- `IsMinimalNormalExtension.semispectralMeasure_eq`,
  `IsMinimalNormalExtension.semispectralMeasure_eq_zero_iff`, `IsMinimalNormalExtension.norm_eq`.
- `IsSubnormal.semispectralMeasure`,
  `IsSubnormal.semispectralMeasure_eq_of_isMinimalNormalExtension`,
  `IsSubnormal.isSelfAdjoint_semispectralMeasure`, `IsSubnormal.isPositive_semispectralMeasure`,
  `IsSubnormal.semispectralMeasure_empty`, `IsSubnormal.semispectralMeasure_univ`,
  `IsSubnormal.semispectralMeasure_mono`.
- `IsStronglyStable`, `isStronglyStable_def`, `isStronglyStable_iff`,
  `IsMinimalNormalExtension.tendsto_norm_pow_sq_of_norm_le_one`,
  `IsSubnormal.tendsto_norm_pow_sq_of_norm_le_one`, `IsSubnormal.isStronglyStable_tfae`,
  `IsMinimalNormalExtension.isStronglyStable_iff`.
- `isSubnormal_reflection2Op`, `not_isStronglyStable_reflection2Op`,
  `isSubnormal_half_reflection2Op`, `isStronglyStable_half_reflection2Op`,
  `not_isSubnormal_shift2Op`.
-/

@[expose] public section

open Filter MeasureTheory TauCeti Topology
open scoped InnerProductSpace ENNReal NNReal

namespace ContinuousLinearMap

universe u v v₁ v₂

/-! ### Section 1: Semispectral Measure of a Minimal Normal Extension -/

section SemispectralMeasure

variable {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}

/-- The *semispectral measure* of a minimal normal extension `(ι, N)` of `S`, mapping each Borel
subset `Δ ⊆ ℂ` to `ι† ∘L E(Δ ∩ σ(N)) ∘L ι : H →L[ℂ] H`, where `E = N.spectralPVM`. -/
noncomputable def IsMinimalNormalExtension.semispectralMeasure
    (hN : S.IsMinimalNormalExtension ι N) (Δ : Set ℂ) (hΔ : MeasurableSet Δ) : H →L[ℂ] H :=
  let _ : IsStarNormal N := hN.isNormalExtension.isStarNormal
  ι.toContinuousLinearMap.adjoint ∘L
    (N.spectralPVM.proj (Subtype.val ⁻¹' Δ) (hΔ.preimage continuous_subtype_val.measurable)) ∘L
    ι.toContinuousLinearMap

/-- Definitional unfolding of `IsMinimalNormalExtension.semispectralMeasure`. -/
theorem IsMinimalNormalExtension.semispectralMeasure_def
    (hN : S.IsMinimalNormalExtension ι N) (Δ : Set ℂ) (hΔ : MeasurableSet Δ) :
    hN.semispectralMeasure Δ hΔ =
      ι.toContinuousLinearMap.adjoint ∘L
        ((@spectralPVM _ _ _ _ N hN.isNormalExtension.isStarNormal).proj
          (Subtype.val ⁻¹' Δ) (hΔ.preimage continuous_subtype_val.measurable)) ∘L
        ι.toContinuousLinearMap := rfl

/-- Application formula for `IsMinimalNormalExtension.semispectralMeasure`. -/
theorem IsMinimalNormalExtension.semispectralMeasure_apply
    (hN : S.IsMinimalNormalExtension ι N) (Δ : Set ℂ) (hΔ : MeasurableSet Δ) (h : H) :
    hN.semispectralMeasure Δ hΔ h =
      ι.toContinuousLinearMap.adjoint
        ((@spectralPVM _ _ _ _ N hN.isNormalExtension.isStarNormal).proj
          (Subtype.val ⁻¹' Δ) (hΔ.preimage continuous_subtype_val.measurable) (ι h)) := rfl

/-- Bilinear pairing identity for `IsMinimalNormalExtension.semispectralMeasure`. -/
theorem IsMinimalNormalExtension.inner_semispectralMeasure
    (hN : S.IsMinimalNormalExtension ι N) (Δ : Set ℂ) (hΔ : MeasurableSet Δ) (h₁ h₂ : H) :
    ⟪h₁, hN.semispectralMeasure Δ hΔ h₂⟫_ℂ =
      ⟪ι h₁, (@spectralPVM _ _ _ _ N hN.isNormalExtension.isStarNormal).proj
        (Subtype.val ⁻¹' Δ) (hΔ.preimage continuous_subtype_val.measurable) (ι h₂)⟫_ℂ := by
  rw [semispectralMeasure_apply, adjoint_inner_right]; rfl

/-- Diagonal matrix elements of `hN.semispectralMeasure` compute the diagonal spectral measures
`N.diagMeasure (ι h)` of the minimal normal extension `N`. -/
theorem IsMinimalNormalExtension.inner_semispectralMeasure_self
    (hN : S.IsMinimalNormalExtension ι N) (Δ : Set ℂ) (hΔ : MeasurableSet Δ) (h : H) :
    ⟪h, hN.semispectralMeasure Δ hΔ h⟫_ℂ =
      (((@diagMeasure _ _ _ _ N hN.isNormalExtension.isStarNormal (ι h))
        (Subtype.val ⁻¹' Δ)).toReal : ℂ) := by
  let _ : IsStarNormal N := hN.isNormalExtension.isStarNormal
  rw [hN.inner_semispectralMeasure, ← N.spectralPVM_diag (ι h)]
  exact N.spectralPVM.inner_proj (Subtype.val ⁻¹' Δ)
    (hΔ.preimage continuous_subtype_val.measurable) (ι h)

/-- Every value `hN.semispectralMeasure Δ hΔ` is self-adjoint. -/
theorem IsMinimalNormalExtension.isSelfAdjoint_semispectralMeasure
    (hN : S.IsMinimalNormalExtension ι N) (Δ : Set ℂ) (hΔ : MeasurableSet Δ) :
    IsSelfAdjoint (hN.semispectralMeasure Δ hΔ) := by
  let _ : IsStarNormal N := hN.isNormalExtension.isStarNormal
  exact (N.spectralPVM.isSelfAdjoint_proj (Subtype.val ⁻¹' Δ)
    (hΔ.preimage continuous_subtype_val.measurable)).adjoint_conj ι.toContinuousLinearMap

/-- Every value `hN.semispectralMeasure Δ hΔ` is a positive operator. -/
theorem IsMinimalNormalExtension.isPositive_semispectralMeasure
    (hN : S.IsMinimalNormalExtension ι N) (Δ : Set ℂ) (hΔ : MeasurableSet Δ) :
    (hN.semispectralMeasure Δ hΔ).IsPositive := by
  let _ : IsStarNormal N := hN.isNormalExtension.isStarNormal
  exact (N.spectralPVM.isPositive_proj (Subtype.val ⁻¹' Δ)
    (hΔ.preimage continuous_subtype_val.measurable)).adjoint_conj ι.toContinuousLinearMap

/-- The semispectral measure of the empty set is `0`. -/
@[simp]
theorem IsMinimalNormalExtension.semispectralMeasure_empty
    (hN : S.IsMinimalNormalExtension ι N) :
    hN.semispectralMeasure ∅ MeasurableSet.empty = 0 := by
  let _ : IsStarNormal N := hN.isNormalExtension.isStarNormal
  rw [semispectralMeasure_def, N.spectralPVM.proj_congr Set.preimage_empty _ MeasurableSet.empty,
    N.spectralPVM.proj_empty, zero_comp, comp_zero]

private lemma adjoint_comp_self_isometry {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (ι : E →ₗᵢ[ℂ] F) :
    ι.toContinuousLinearMap.adjoint ∘L ι.toContinuousLinearMap = 1 := by
  ext x; refine ext_inner_left ℂ fun y ↦ ?_
  rw [comp_apply, adjoint_inner_right]; simp [ι.inner_map_map]

/-- The semispectral measure of `Set.univ` is the identity operator `1`. -/
@[simp]
theorem IsMinimalNormalExtension.semispectralMeasure_univ
    (hN : S.IsMinimalNormalExtension ι N) :
    hN.semispectralMeasure Set.univ MeasurableSet.univ = 1 := by
  let _ : IsStarNormal N := hN.isNormalExtension.isStarNormal
  rw [semispectralMeasure_def, N.spectralPVM.proj_congr Set.preimage_univ _ MeasurableSet.univ,
    N.spectralPVM.proj_univ, ← one_def, one_def, id_comp, adjoint_comp_self_isometry]

/-- Congruence of `IsMinimalNormalExtension.semispectralMeasure` under set equality. -/
theorem IsMinimalNormalExtension.semispectralMeasure_congr
    (hN : S.IsMinimalNormalExtension ι N) {Δ₁ Δ₂ : Set ℂ} (h : Δ₁ = Δ₂)
    (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂) :
    hN.semispectralMeasure Δ₁ hΔ₁ = hN.semispectralMeasure Δ₂ hΔ₂ := by subst h; rfl

/-- Monotonicity of `IsMinimalNormalExtension.semispectralMeasure` in the Loewner order. -/
theorem IsMinimalNormalExtension.semispectralMeasure_mono
    (hN : S.IsMinimalNormalExtension ι N) {Δ₁ Δ₂ : Set ℂ} (h₁₂ : Δ₁ ⊆ Δ₂)
    (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂) :
    hN.semispectralMeasure Δ₁ hΔ₁ ≤ hN.semispectralMeasure Δ₂ hΔ₂ := by
  let _ : IsStarNormal N := hN.isNormalExtension.isStarNormal
  rw [le_def, isPositive_def']
  refine ⟨(hN.isSelfAdjoint_semispectralMeasure Δ₂ hΔ₂).sub
    (hN.isSelfAdjoint_semispectralMeasure Δ₁ hΔ₁), fun h ↦ ?_⟩
  rw [reApplyInnerSelf_apply, sub_apply, inner_sub_left,
    ← inner_conj_symm (hN.semispectralMeasure Δ₂ hΔ₂ h) h,
    ← inner_conj_symm (hN.semispectralMeasure Δ₁ hΔ₁ h) h,
    hN.inner_semispectralMeasure_self, hN.inner_semispectralMeasure_self,
    Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.ofReal_sub,
    RCLike.re_to_complex, Complex.ofReal_re]
  exact sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Set.preimage_mono h₁₂)))

end SemispectralMeasure

/-! ### Section 2: Uniqueness, Faithfulness, and Minimal Normal Extension Norm Equality -/

section UniquenessFaithfulnessNorm

private lemma adjoint_toContinuousLinearMap_equiv {K₁ : Type v₁} {K₂ : Type v₂}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] (U : K₁ ≃ₗᵢ[ℂ] K₂) :
    U.toLinearIsometry.toContinuousLinearMap.adjoint =
      U.symm.toLinearIsometry.toContinuousLinearMap :=
  ((eq_adjoint_iff U.symm.toLinearIsometry.toContinuousLinearMap
    U.toLinearIsometry.toContinuousLinearMap).mpr fun y x ↦ by
      change ⟪U.symm y, x⟫_ℂ = ⟪y, U x⟫_ℂ
      rw [← U.inner_map_map (U.symm y) x, U.apply_symm_apply]).symm

private lemma isometryEquiv_conj_spectralPVM {K₁ : Type v₁} {K₂ : Type v₂}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) {N₁ : K₁ →L[ℂ] K₁} {N₂ : K₂ →L[ℂ] K₂}
    [IsStarNormal N₁] [IsStarNormal N₂] (hUN : ∀ x : K₁, U (N₁ x) = N₂ (U x))
    (Δ : Set ℂ) (hΔ : MeasurableSet Δ) :
    U.toLinearIsometry.toContinuousLinearMap ∘L
      (N₁.spectralPVM.proj (Subtype.val ⁻¹' Δ) (hΔ.preimage continuous_subtype_val.measurable)) ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap =
      N₂.spectralPVM.proj (Subtype.val ⁻¹' Δ) (hΔ.preimage continuous_subtype_val.measurable) := by
  let Uclm : K₁ →L[ℂ] K₂ := U.toLinearIsometry.toContinuousLinearMap
  let Uinv : K₂ →L[ℂ] K₁ := U.symm.toLinearIsometry.toContinuousLinearMap
  have hU_adj : Uclm.adjoint = Uinv := adjoint_toContinuousLinearMap_equiv U
  have hUinv_adj : Uinv.adjoint = Uclm := by rw [← hU_adj, adjoint_adjoint]
  let e : (K₁ →L[ℂ] K₁) ≃⋆ₐ[ℂ] (K₂ →L[ℂ] K₂) :=
    { toFun := fun A ↦ Uclm ∘L A ∘L Uinv, invFun := fun B ↦ Uinv ∘L B ∘L Uclm
      left_inv := fun _ ↦ by ext x; simp [Uclm, Uinv]
      right_inv := fun _ ↦ by ext y; simp [Uclm, Uinv]
      map_mul' := fun _ _ ↦ by ext y; simp [Uclm, Uinv]
      map_add' := fun _ _ ↦ by ext y; simp
      map_smul' := fun _ _ ↦ by ext y; simp
      map_star' := fun _ ↦ by
        simp only [star_eq_adjoint, adjoint_comp, hU_adj, hUinv_adj, comp_assoc] }
  have he_N : e N₁ = N₂ := by ext y; change U (N₁ (U.symm y)) = N₂ y; rw [hUN, U.apply_symm_apply]
  have he_spec : spectrum ℂ N₁ = spectrum ℂ N₂ := by
    have h := AlgEquiv.spectrum_eq e N₁; rw [he_N] at h; exact h.symm
  let hspec : spectrum ℂ N₁ ≃ₜ spectrum ℂ N₂ := Homeomorph.setCongr he_spec
  let hspecC : C(spectrum ℂ N₁, spectrum ℂ N₂) := ⟨hspec, hspec.continuous⟩
  let Q : ProjValMeasure (spectrum ℂ N₂) K₂ :=
    { proj := fun B hB ↦ e (N₁.spectralPVM.proj (hspec ⁻¹' B)
          (hB.preimage hspec.continuous.measurable))
      diag := fun ξ ↦ (N₁.spectralPVM.diag (U.symm ξ)).map hspec
      diag_finite := fun _ ↦ inferInstance
      inner_proj := fun B hB ξ ↦ by
        rw [Measure.map_apply hspec.continuous.measurable hB]
        change ⟪ξ, Uclm (N₁.spectralPVM.proj (hspec ⁻¹' B) _ (Uinv ξ))⟫_ℂ = _
        rw [← adjoint_inner_left, hU_adj]
        exact N₁.spectralPVM.inner_proj (hspec ⁻¹' B) _ (U.symm ξ)
      proj_univ := by
        rw [N₁.spectralPVM.proj_congr Set.preimage_univ _ MeasurableSet.univ,
          N₁.spectralPVM.proj_univ, ← one_def, map_one, one_def]
      proj_inter := fun _ _ _ _ ↦ by rw [← map_mul, N₁.spectralPVM.proj_inter]; rfl }
  have hQ_int : ∀ g : BoundedBorelFunction (spectrum ℂ N₂),
      Q.integral g = e ((N₁.spectralPVM.map hspec hspec.continuous.measurable).integral g) := by
    refine congrFun ((Q.eq_integral_of_continuous ((StarAlgEquiv.isometry e).continuous.comp
      (N₁.spectralPVM.map hspec hspec.continuous.measurable).continuous_integral) fun s ↦ ?_).symm)
    rw [Function.comp_apply, Q.integral_ofSimpleFunc,
      (N₁.spectralPVM.map hspec hspec.continuous.measurable).integral_ofSimpleFunc, map_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [map_smul, ProjValMeasure.map_proj]
  have hQ_eq : Q = N₂.spectralPVM := (N₂.eq_spectralPVM_iff Q).mpr fun f ↦ by
    rw [hQ_int, ProjValMeasure.integral_map]
    have hcomp : BoundedBorelFunction.compStarAlgHom' hspec hspec.continuous.measurable
        (BoundedBorelFunction.ofContinuousMap f) =
        BoundedBorelFunction.ofContinuousMap (f.comp hspecC) := by ext z; simp [hspecC]
    rw [hcomp, N₁.integral_spectralPVM, N₁.borelCalculus_ofContinuousMap]
    let ψ : C(spectrum ℂ N₂, ℂ) →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂) :=
      e.toStarAlgHom.comp ((cfcHom (a := N₁) ‹_›).comp (ContinuousMap.compStarAlgHom' ℂ ℂ hspecC))
    have hψ_eq := cfcHom_eq_of_continuous_of_map_id (a := N₂) ‹_› ψ
      ((StarAlgEquiv.isometry e).continuous.comp
        ((cfcHom_continuous (a := N₁) ‹_›).comp (ContinuousMap.continuous_precomp _)))
      (by
        change e (cfcHom (a := N₁) ‹_›
          ((ContinuousMap.restrict (spectrum ℂ N₂) (ContinuousMap.id ℂ)).comp hspecC)) = N₂
        have hid : (ContinuousMap.restrict (spectrum ℂ N₂) (ContinuousMap.id ℂ)).comp hspecC =
            ContinuousMap.restrict (spectrum ℂ N₁) (ContinuousMap.id ℂ) := by ext z; rfl
        rw [hid, cfcHom_id, he_N])
    exact congrArg (fun φ : C(spectrum ℂ N₂, ℂ) →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂) ↦ φ f) hψ_eq.symm
  have hQproj := congrArg (fun P : ProjValMeasure (spectrum ℂ N₂) K₂ ↦
    P.proj (Subtype.val ⁻¹' Δ) (hΔ.preimage continuous_subtype_val.measurable)) hQ_eq
  dsimp only [Q] at hQproj
  have hpre : hspec ⁻¹' (Subtype.val ⁻¹' Δ) = Subtype.val ⁻¹' Δ := rfl
  rwa [N₁.spectralPVM.proj_congr hpre _ (hΔ.preimage continuous_subtype_val.measurable)] at hQproj

/-- **Uniqueness of the semispectral measure**: for any two minimal normal extensions
`(K₁ : Type v₁, ι₁, N₁)` and `(K₂ : Type v₂, ι₂, N₂)` of `S`, their semispectral measures agree on
every Borel subset `Δ ⊆ ℂ`. -/
theorem IsMinimalNormalExtension.semispectralMeasure_eq
    {H : Type u} {K₁ : Type v₁} {K₂ : Type v₂}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {S : H →L[ℂ] H} {ι₁ : H →ₗᵢ[ℂ] K₁} {N₁ : K₁ →L[ℂ] K₁}
    {ι₂ : H →ₗᵢ[ℂ] K₂} {N₂ : K₂ →L[ℂ] K₂}
    (hN₁ : S.IsMinimalNormalExtension ι₁ N₁) (hN₂ : S.IsMinimalNormalExtension ι₂ N₂)
    (Δ : Set ℂ) (hΔ : MeasurableSet Δ) :
    hN₁.semispectralMeasure Δ hΔ = hN₂.semispectralMeasure Δ hΔ := by
  obtain ⟨U, hUι, hUN⟩ := hN₁.exists_linearIsometryEquiv hN₂
  let _ : IsStarNormal N₁ := hN₁.isNormalExtension.isStarNormal
  let _ : IsStarNormal N₂ := hN₂.isNormalExtension.isStarNormal
  let Uclm : K₁ →L[ℂ] K₂ := U.toLinearIsometry.toContinuousLinearMap
  let Uinv : K₂ →L[ℂ] K₁ := U.symm.toLinearIsometry.toContinuousLinearMap
  have hUinv_U : Uinv ∘L Uclm = 1 := by ext x; simp [Uclm, Uinv]
  have hι₂ : ι₂.toContinuousLinearMap = Uclm ∘L ι₁.toContinuousLinearMap := by
    ext h; exact (hUι h).symm
  have hι₂_adj : ι₂.toContinuousLinearMap.adjoint = ι₁.toContinuousLinearMap.adjoint ∘L Uinv := by
    rw [hι₂, adjoint_comp, adjoint_toContinuousLinearMap_equiv U]
  rw [hN₁.semispectralMeasure_def, hN₂.semispectralMeasure_def,
    ← isometryEquiv_conj_spectralPVM U hUN Δ hΔ, hι₂_adj, hι₂]
  simp only [comp_assoc]
  have hUinv_U' : U.symm.toLinearIsometry.toContinuousLinearMap ∘L Uclm = 1 := hUinv_U
  rw [← comp_assoc Uinv Uclm, hUinv_U, one_def, id_comp,
    ← comp_assoc (U.symm.toLinearIsometry.toContinuousLinearMap) Uclm, hUinv_U', one_def, id_comp]

/-- **Faithfulness of the semispectral measure**: for a minimal normal extension `(ι, N)` of `S`
and a Borel set `Δ ⊆ ℂ`, `hN.semispectralMeasure Δ hΔ = 0` if and only if the spectral
projection `N.spectralPVM.proj (Subtype.val ⁻¹' Δ) _` vanishes. -/
theorem IsMinimalNormalExtension.semispectralMeasure_eq_zero_iff
    {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsMinimalNormalExtension ι N) (Δ : Set ℂ) (hΔ : MeasurableSet Δ) :
    hN.semispectralMeasure Δ hΔ = 0 ↔
      (@spectralPVM _ _ _ _ N hN.isNormalExtension.isStarNormal).proj
        (Subtype.val ⁻¹' Δ) (hΔ.preimage continuous_subtype_val.measurable) = 0 := by
  let _ : IsStarNormal N := hN.isNormalExtension.isStarNormal
  refine ⟨fun h0 ↦ ?_, fun hE ↦ by
    change ι.toContinuousLinearMap.adjoint ∘L
      N.spectralPVM.proj (Subtype.val ⁻¹' Δ) (hΔ.preimage continuous_subtype_val.measurable) ∘L
      ι.toContinuousLinearMap = 0
    rw [hE, zero_comp, comp_zero]⟩
  let B : Set (spectrum ℂ N) := Subtype.val ⁻¹' Δ
  let hB : MeasurableSet B := hΔ.preimage continuous_subtype_val.measurable
  have hE_ι : ∀ h : H, N.spectralPVM.proj B hB (ι h) = 0 := fun h ↦ by
    have hinner : ((‖N.spectralPVM.proj B hB (ι h)‖ ^ 2 : ℝ) : ℂ) =
        ⟪h, hN.semispectralMeasure Δ hΔ h⟫_ℂ := by
      rw [hN.inner_semispectralMeasure, N.spectralPVM.norm_sq_proj_apply,
        ← N.spectralPVM.inner_proj B hB (ι h)]
    rw [h0, zero_apply, inner_zero_right] at hinner
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hinner))
  have hcomm_N : Commute (N.spectralPVM.proj B hB) N :=
    ((N.forall_commute_spectralPVM_proj_iff N).mpr (Commute.refl N) B hB).symm
  have hcomm_adj : Commute (N.spectralPVM.proj B hB) N.adjoint := hN.1.1.commute_star_right hcomm_N
  have hker_le : Submodule.span ℂ
      { ((N.adjoint ^ j * N ^ k) (ι h)) | (j : ℕ) (k : ℕ) (h : H) } ≤
      (N.spectralPVM.proj B hB).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, k, h, rfl⟩
    change N.spectralPVM.proj B hB ((N.adjoint ^ j * N ^ k) (ι h)) = 0
    have hcomm_word : Commute (N.spectralPVM.proj B hB) (N.adjoint ^ j * N ^ k) :=
      (hcomm_adj.pow_right j).mul_right (hcomm_N.pow_right k)
    calc N.spectralPVM.proj B hB ((N.adjoint ^ j * N ^ k) (ι h))
        = ((N.adjoint ^ j * N ^ k) * N.spectralPVM.proj B hB) (ι h) := by
            change (N.spectralPVM.proj B hB * _) (ι h) = _; rw [hcomm_word.eq]
      _ = 0 := by change (N.adjoint ^ j * N ^ k) (N.spectralPVM.proj B hB (ι h)) = 0; simp [hE_ι]
  have htop : (⊤ : Submodule ℂ K) ≤ (N.spectralPVM.proj B hB).ker := by
    rw [← hN.span_adjoint_pow_dense]
    exact Submodule.topologicalClosure_minimal (s := Submodule.span ℂ _)
      (t := (N.spectralPVM.proj B hB).ker) hker_le (N.spectralPVM.proj B hB).isClosed_ker
  ext x; exact LinearMap.mem_ker.mp (htop Submodule.mem_top)

private lemma norm_mem_spectrum_le {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (N : K →L[ℂ] K) {z : ℂ} (hz : z ∈ spectrum ℂ N) : ‖z‖ ≤ ‖N‖ := by
  by_cases hsub : Subsingleton K
  · have h1 : algebraMap ℂ (K →L[ℂ] K) z - N = 1 := Subsingleton.elim _ _
    exact False.elim (hz (spectrum.mem_resolventSet_iff.mpr (h1.symm ▸ isUnit_one)))
  · have : Nontrivial K := not_subsingleton_iff_nontrivial.mp hsub
    exact spectrum.norm_le_norm_of_mem hz

private lemma norm_pow_apply_sq_eq_integral_diagMeasure {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsNormalExtension ι N) (n : ℕ) (h : H) :
    let _ : IsStarNormal N := hN.1
    ‖(S ^ n) h‖ ^ 2 = ∫ z : spectrum ℂ N, ‖(z : ℂ) ^ n‖ ^ 2 ∂(N.diagMeasure (ι h)) := by
  let _ : IsStarNormal N := hN.1
  let fn : C(spectrum ℂ N, ℂ) := ((ContinuousMap.id ℂ).restrict (spectrum ℂ N)) ^ n
  have hcalc : N.borelCalculus (BoundedBorelFunction.ofContinuousMap fn) = N ^ n := by
    rw [N.borelCalculus_ofContinuousMap, map_pow, cfcHom_id]
  have hdiag : ∫ z : spectrum ℂ N, ‖(BoundedBorelFunction.ofContinuousMap fn) z‖ ^ 2
        ∂(N.diagMeasure (ι h)) =
      ∫ z : spectrum ℂ N, ‖(z : ℂ) ^ n‖ ^ 2 ∂(N.diagMeasure (ι h)) := by
    simp only [fn, BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.pow_apply,
      ContinuousMap.restrict_apply, ContinuousMap.id_apply]
  rw [← ι.norm_map, ← hN.pow n h, ← hcalc, N.norm_sq_borelCalculus_apply, hdiag]

/-- **Minimal normal extension norm equality**: for any minimal normal extension `(ι, N)` of `S`,
`‖N‖ = ‖S‖`. -/
theorem IsMinimalNormalExtension.norm_eq
    {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsMinimalNormalExtension ι N) : ‖N‖ = ‖S‖ := by
  refine le_antisymm ?_ hN.1.norm_le
  let _ : IsStarNormal N := hN.1.1
  set r : ℝ := ‖S‖
  set Δ : Set ℂ := (Metric.closedBall (0 : ℂ) r)ᶜ
  have hΔ_open : IsOpen Δ := Metric.isClosed_closedBall.isOpen_compl
  have hΔ : MeasurableSet Δ := hΔ_open.measurableSet
  set B : Set (spectrum ℂ N) := Subtype.val ⁻¹' Δ
  have hB_open : IsOpen B := hΔ_open.preimage continuous_subtype_val
  have hB_null : ∀ h : H, (N.diagMeasure (ι h)) B = 0 := fun h ↦ by
    set μ := N.diagMeasure (ι h)
    let E : ℕ → Set (spectrum ℂ N) := fun m ↦
      { z : spectrum ℂ N | r + 1 / ((m : ℝ) + 1) ≤ ‖(z : ℂ)‖ }
    have hB_eq : B = ⋃ m : ℕ, E m := by
      ext z
      simp only [B, Δ, Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
        not_le, Set.mem_iUnion, Set.mem_ofPred_eq, E]
      refine ⟨fun hz ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hz); exact ⟨m, by linarith⟩
      · linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
    rw [hB_eq]; refine measure_iUnion_null fun m ↦ ?_
    set s : ℝ := r + 1 / ((m : ℝ) + 1)
    have hr0 : 0 ≤ r := norm_nonneg S
    have hs_gt : r < s := lt_add_of_pos_right r (by positivity)
    have hs0 : 0 < s := lt_of_le_of_lt hr0 hs_gt
    have hEm_meas : MeasurableSet (E m) :=
      measurableSet_le measurable_const (continuous_norm.measurable.comp measurable_subtype_coe)
    have hle_real : ∀ n : ℕ, (μ (E m)).toReal ≤ (r / s) ^ (2 * n) * ‖h‖ ^ 2 := fun n ↦ by
      have hint_sq : Integrable (fun z : spectrum ℂ N ↦ ‖(z : ℂ) ^ n‖ ^ 2) μ := by
        refine Integrable.of_bound
          (((continuous_subtype_val.pow n).norm.pow 2).measurable.aestronglyMeasurable)
          (‖N‖ ^ (2 * n)) (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_pow, ← pow_mul, mul_comm n 2]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_mem_spectrum_le N z.2) _
      have hnorm_sq : ∫ z : spectrum ℂ N, ‖(z : ℂ) ^ n‖ ^ 2 ∂μ ≤ r ^ (2 * n) * ‖h‖ ^ 2 := by
        rw [← norm_pow_apply_sq_eq_integral_diagMeasure hN.1 n h]
        calc ‖(S ^ n) h‖ ^ 2 ≤ (‖S ^ n‖ * ‖h‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ((S ^ n).le_opNorm h) 2
          _ ≤ (r ^ n * ‖h‖) ^ 2 := by
              refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_
                (norm_nonneg h)) 2
              rcases n with _ | n
              · simpa using opNorm_le_bound (1 : H →L[ℂ] H) zero_le_one fun _ ↦ by simp
              · exact norm_pow_le' S (Nat.succ_pos n)
          _ = r ^ (2 * n) * ‖h‖ ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm n 2]
      have hset_le : s ^ (2 * n) * (μ (E m)).toReal ≤
          ∫ z : spectrum ℂ N, ‖(z : ℂ) ^ n‖ ^ 2 ∂μ := by
        calc s ^ (2 * n) * (μ (E m)).toReal
            = ∫ _ in E m, s ^ (2 * n) ∂μ := by
                rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
          _ ≤ ∫ z in E m, ‖(z : ℂ) ^ n‖ ^ 2 ∂μ := by
                refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
                  hint_sq.integrableOn hEm_meas fun z hz ↦ ?_
                rw [norm_pow, ← pow_mul, mul_comm n 2]
                exact pow_le_pow_left₀ hs0.le hz (2 * n)
          _ ≤ ∫ z : spectrum ℂ N, ‖(z : ℂ) ^ n‖ ^ 2 ∂μ :=
                setIntegral_le_integral hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
      have hdiv := div_le_div_of_nonneg_right (hset_le.trans hnorm_sq) (pow_nonneg hs0.le (2 * n))
      rwa [mul_div_cancel_left₀ _ (pow_ne_zero (2 * n) hs0.ne'), mul_div_right_comm, ← div_pow]
        at hdiv
    have htend : Tendsto (fun n : ℕ ↦ (r / s) ^ (2 * n) * ‖h‖ ^ 2) atTop (nhds 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ ((r / s) ^ 2) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by
          rw [sq_lt_one_iff_abs_lt_one, abs_of_nonneg (div_nonneg hr0 hs0.le)]
          exact (div_lt_one hs0).mpr hs_gt)
      simpa only [← pow_mul, zero_mul] using hpow.mul_const (‖h‖ ^ 2)
    have htoReal0 : (μ (E m)).toReal = 0 :=
      le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle_real)) ENNReal.toReal_nonneg
    by_contra hne
    exact absurd (ENNReal.toReal_pos hne (measure_ne_top μ (E m))) (by linarith)
  have hF0 : hN.semispectralMeasure Δ hΔ = 0 := eq_of_diagonal _ _ fun h ↦ by
    rw [hN.inner_semispectralMeasure_self, hB_null h, ENNReal.toReal_zero, Complex.ofReal_zero,
      zero_apply, inner_zero_right]
  have hB_empty : B = ∅ :=
    (N.spectralPVM_proj_eq_zero_iff hB_open).mp ((hN.semispectralMeasure_eq_zero_iff Δ hΔ).mp hF0)
  have hspec_le : ∀ z ∈ spectrum ℂ N, ‖z‖ ≤ r := fun z hz ↦ by
    by_contra hnot
    have hzB : (⟨z, hz⟩ : spectrum ℂ N) ∈ B := by
      simpa [B, Δ, Metric.mem_closedBall, dist_zero_right] using hnot
    rw [hB_empty] at hzB; exact hzB
  have hsr_le : spectralRadius ℂ N ≤ (‖S‖₊ : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    exact iSup₂_le fun z hz ↦ ENNReal.coe_le_coe.mpr (by exact_mod_cast hspec_le z hz)
  rw [IsStarNormal.spectralRadius_eq_nnNorm N, ENNReal.coe_le_coe] at hsr_le
  exact_mod_cast hsr_le

end UniquenessFaithfulnessNorm

/-! ### Section 3: Canonical Semispectral Measure on `IsSubnormal` -/

section CanonicalSemispectral

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The canonical semispectral measure of a subnormal operator `S`, evaluated on Borel sets
`Δ ⊆ ℂ` via any minimal normal extension of `S` (independent of the choice by
`IsMinimalNormalExtension.semispectralMeasure_eq`). -/
noncomputable def IsSubnormal.semispectralMeasure {S : H →L[ℂ] H} (hS : S.IsSubnormal)
    (Δ : Set ℂ) (hΔ : MeasurableSet Δ) : H →L[ℂ] H :=
  let h0 := hS.exists_isMinimalNormalExtension
  let h1 := h0.choose_spec; let h2 := h1.choose_spec; let h3 := h2.choose_spec
  let h4 := h3.choose_spec; let h5 := h4.choose_spec
  @IsMinimalNormalExtension.semispectralMeasure H h0.choose _ _ _ h1.choose h2.choose h3.choose
    S h4.choose h5.choose h5.choose_spec Δ hΔ

/-- For every minimal normal extension `(ι, N)` of `S` (in any universe `Type v`), the canonical
semispectral measure `hS.semispectralMeasure Δ hΔ` equals `hN.semispectralMeasure Δ hΔ`. -/
theorem IsSubnormal.semispectralMeasure_eq_of_isMinimalNormalExtension
    {S : H →L[ℂ] H} (hS : S.IsSubnormal) {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsMinimalNormalExtension ι N) (Δ : Set ℂ) (hΔ : MeasurableSet Δ) :
    hS.semispectralMeasure Δ hΔ = hN.semispectralMeasure Δ hΔ := by
  let h0 := hS.exists_isMinimalNormalExtension
  let h1 := h0.choose_spec; let h2 := h1.choose_spec; let h3 := h2.choose_spec
  let h4 := h3.choose_spec; let h5 := h4.choose_spec
  exact @IsMinimalNormalExtension.semispectralMeasure_eq H h0.choose K
    _ _ _ h1.choose h2.choose h3.choose _ _ _ S h4.choose h5.choose ι N h5.choose_spec hN Δ hΔ

/-- Every value `hS.semispectralMeasure Δ hΔ` is self-adjoint. -/
theorem IsSubnormal.isSelfAdjoint_semispectralMeasure {S : H →L[ℂ] H} (hS : S.IsSubnormal)
    (Δ : Set ℂ) (hΔ : MeasurableSet Δ) : IsSelfAdjoint (hS.semispectralMeasure Δ hΔ) := by
  obtain ⟨_, _, _, _, _, _, hmin⟩ := hS.exists_isMinimalNormalExtension
  rw [hS.semispectralMeasure_eq_of_isMinimalNormalExtension hmin]
  exact hmin.isSelfAdjoint_semispectralMeasure Δ hΔ

/-- Every value `hS.semispectralMeasure Δ hΔ` is positive. -/
theorem IsSubnormal.isPositive_semispectralMeasure {S : H →L[ℂ] H} (hS : S.IsSubnormal)
    (Δ : Set ℂ) (hΔ : MeasurableSet Δ) : (hS.semispectralMeasure Δ hΔ).IsPositive := by
  obtain ⟨_, _, _, _, _, _, hmin⟩ := hS.exists_isMinimalNormalExtension
  rw [hS.semispectralMeasure_eq_of_isMinimalNormalExtension hmin]
  exact hmin.isPositive_semispectralMeasure Δ hΔ

/-- The canonical semispectral measure of `∅` is `0`. -/
@[simp]
theorem IsSubnormal.semispectralMeasure_empty {S : H →L[ℂ] H} (hS : S.IsSubnormal) :
    hS.semispectralMeasure ∅ MeasurableSet.empty = 0 := by
  obtain ⟨_, _, _, _, _, _, hmin⟩ := hS.exists_isMinimalNormalExtension
  rw [hS.semispectralMeasure_eq_of_isMinimalNormalExtension hmin]
  exact hmin.semispectralMeasure_empty

/-- The canonical semispectral measure of `Set.univ` is `1`. -/
@[simp]
theorem IsSubnormal.semispectralMeasure_univ {S : H →L[ℂ] H} (hS : S.IsSubnormal) :
    hS.semispectralMeasure Set.univ MeasurableSet.univ = 1 := by
  obtain ⟨_, _, _, _, _, _, hmin⟩ := hS.exists_isMinimalNormalExtension
  rw [hS.semispectralMeasure_eq_of_isMinimalNormalExtension hmin]
  exact hmin.semispectralMeasure_univ

/-- Monotonicity of `IsSubnormal.semispectralMeasure` in the Loewner order. -/
theorem IsSubnormal.semispectralMeasure_mono {S : H →L[ℂ] H} (hS : S.IsSubnormal)
    {Δ₁ Δ₂ : Set ℂ} (h₁₂ : Δ₁ ⊆ Δ₂) (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂) :
    hS.semispectralMeasure Δ₁ hΔ₁ ≤ hS.semispectralMeasure Δ₂ hΔ₂ := by
  obtain ⟨_, _, _, _, _, _, hmin⟩ := hS.exists_isMinimalNormalExtension
  rw [hS.semispectralMeasure_eq_of_isMinimalNormalExtension hmin,
    hS.semispectralMeasure_eq_of_isMinimalNormalExtension hmin]
  exact hmin.semispectralMeasure_mono h₁₂ hΔ₁ hΔ₂

end CanonicalSemispectral

/-! ### Section 4: Strong Stability and Contraction Asymptotics -/

section StronglyStable

variable {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X]

/-- An operator `T : X →L[𝕜] X` is *strongly stable* if `(T ^ n) x → 0` as `n → ∞` for every
`x : X`. -/
def IsStronglyStable (T : X →L[𝕜] X) : Prop :=
  ∀ x : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (nhds 0)

/-- Definitional unfolding of `ContinuousLinearMap.IsStronglyStable`. -/
theorem isStronglyStable_def (T : X →L[𝕜] X) :
    T.IsStronglyStable = (∀ x : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (nhds 0)) := rfl

/-- Characterization of `ContinuousLinearMap.IsStronglyStable`. -/
@[simp, grind =]
theorem isStronglyStable_iff (T : X →L[𝕜] X) :
    T.IsStronglyStable ↔ ∀ x : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (nhds 0) := Iff.rfl

end StronglyStable

section SubnormalStability

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `(ι, N)` is a minimal normal extension of a contraction `S` (`‖S‖ ≤ 1`), then
`‖(S ^ n) h‖ ^ 2 → (⟪h, hN.semispectralMeasure (Metric.sphere 0 1) _ h⟫_ℂ).re` as `n → ∞`. -/
theorem IsMinimalNormalExtension.tendsto_norm_pow_sq_of_norm_le_one {K : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsMinimalNormalExtension ι N) (hS : ‖S‖ ≤ 1) (h : H) :
    Tendsto (fun n : ℕ ↦ ‖(S ^ n) h‖ ^ 2) atTop
      (nhds (⟪h, hN.semispectralMeasure (Metric.sphere (0 : ℂ) 1)
        Metric.isClosed_sphere.measurableSet h⟫_ℂ).re) := by
  let _ : IsStarNormal N := hN.1.1
  set μ := N.diagMeasure (ι h)
  have hN_le : ‖N‖ ≤ 1 := hN.norm_eq.le.trans hS
  simp_rw [norm_pow_apply_sq_eq_integral_diagMeasure hN.1]
  have hlim_ind :
      Tendsto (fun n : ℕ ↦ ∫ z : spectrum ℂ N, ‖(z : ℂ) ^ n‖ ^ 2 ∂μ) atTop
        (nhds (∫ z : spectrum ℂ N,
          (Subtype.val ⁻¹' Metric.sphere (0 : ℂ) 1).indicator (fun _ ↦ (1 : ℝ)) z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((continuous_norm.pow 2).comp
        (continuous_subtype_val.pow n)).measurable.aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun z ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), norm_pow]
      exact pow_le_one₀ (pow_nonneg (norm_nonneg _) n)
        (pow_le_one₀ (norm_nonneg _) ((norm_mem_spectrum_le N z.2).trans hN_le))
    · by_cases hz : (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      · simp only [Set.mem_preimage, hz, Set.indicator_of_mem, norm_pow,
          mem_sphere_zero_iff_norm.mp hz, one_pow]
        exact tendsto_const_nhds
      · have hz_lt : ‖(z : ℂ)‖ < 1 := lt_of_le_of_ne ((norm_mem_spectrum_le N z.2).trans hN_le)
          (fun heq ↦ hz (mem_sphere_zero_iff_norm.mpr heq))
        have hsq_lt : ‖(z : ℂ)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (z : ℂ)]
        simp only [Set.mem_preimage, hz, Set.indicator_of_notMem, not_false_eq_true, norm_pow]
        refine (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hsq_lt).congr fun n ↦ ?_
        rw [← pow_mul, ← pow_mul, mul_comm n 2]
  have hmeas_eq :
      ∫ z : spectrum ℂ N,
          (Subtype.val ⁻¹' Metric.sphere (0 : ℂ) 1).indicator (fun _ ↦ (1 : ℝ)) z ∂μ =
        (⟪h, hN.semispectralMeasure (Metric.sphere (0 : ℂ) 1)
          Metric.isClosed_sphere.measurableSet h⟫_ℂ).re := by
    rw [integral_indicator (Metric.isClosed_sphere.measurableSet.preimage
        continuous_subtype_val.measurable),
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      hN.inner_semispectralMeasure_self, Complex.ofReal_re]
  rwa [hmeas_eq] at hlim_ind

/-- If `S` is a subnormal contraction (`‖S‖ ≤ 1`), then
`‖(S ^ n) h‖ ^ 2 → (⟪h, hS.semispectralMeasure (Metric.sphere 0 1) _ h⟫_ℂ).re` as `n → ∞`. -/
theorem IsSubnormal.tendsto_norm_pow_sq_of_norm_le_one {S : H →L[ℂ] H} (hS : S.IsSubnormal)
    (hnorm : ‖S‖ ≤ 1) (h : H) :
    Tendsto (fun n : ℕ ↦ ‖(S ^ n) h‖ ^ 2) atTop
      (nhds (⟪h, hS.semispectralMeasure (Metric.sphere (0 : ℂ) 1)
        Metric.isClosed_sphere.measurableSet h⟫_ℂ).re) := by
  obtain ⟨K, _, _, _, ι, N, hmin⟩ := hS.exists_isMinimalNormalExtension
  rw [hS.semispectralMeasure_eq_of_isMinimalNormalExtension hmin]
  exact hmin.tendsto_norm_pow_sq_of_norm_le_one hnorm h

private lemma norm_le_one_of_pow_bounded {S : H →L[ℂ] H} (hS : S.IsSubnormal) {C : ℝ}
    (hC : ∀ n : ℕ, ‖S ^ n‖ ≤ C) : ‖S‖ ≤ 1 := by
  by_contra hlt; push Not at hlt
  obtain ⟨n, hnC, hn1⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hlt).eventually_gt_atTop C).and
    (eventually_ge_atTop 1) |>.exists
  linarith [hC n, hS.isNormaloid n hn1]

/-- Characterization of strong stability for subnormal operators: `S` is strongly stable iff it
is power bounded with `F(𝕋) = 0`, iff it is a contraction with `F(𝕋) = 0`. -/
theorem IsSubnormal.isStronglyStable_tfae {S : H →L[ℂ] H} (hS : S.IsSubnormal) :
    [S.IsStronglyStable,
     BddAbove (Set.range fun n : ℕ ↦ ‖S ^ n‖) ∧
       hS.semispectralMeasure (Metric.sphere (0 : ℂ) 1)
         Metric.isClosed_sphere.measurableSet = 0,
     ‖S‖ ≤ 1 ∧
       hS.semispectralMeasure (Metric.sphere (0 : ℂ) 1)
         Metric.isClosed_sphere.measurableSet = 0].TFAE := by
  tfae_have 1 → 2 := fun hst ↦ by
    obtain ⟨C, hC⟩ := banach_steinhaus fun h ↦
      let ⟨C, hC⟩ := (hst h).norm.bddAbove_range; ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
    have hnorm : ‖S‖ ≤ 1 := norm_le_one_of_pow_bounded hS hC
    refine ⟨⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩, eq_of_diagonal _ _ fun h ↦ ?_⟩
    have hre0 : (⟪h, hS.semispectralMeasure (Metric.sphere (0 : ℂ) 1)
        Metric.isClosed_sphere.measurableSet h⟫_ℂ).re = 0 :=
      tendsto_nhds_unique (hS.tendsto_norm_pow_sq_of_norm_le_one hnorm h)
        (by simpa using (hst h).norm.pow 2)
    have hsymm := (hS.isSelfAdjoint_semispectralMeasure (Metric.sphere (0 : ℂ) 1)
      Metric.isClosed_sphere.measurableSet).isSymmetric h h
    have hre_eq : ((⟪h, hS.semispectralMeasure (Metric.sphere (0 : ℂ) 1)
        Metric.isClosed_sphere.measurableSet h⟫_ℂ).re : ℂ) =
        ⟪h, hS.semispectralMeasure (Metric.sphere (0 : ℂ) 1)
          Metric.isClosed_sphere.measurableSet h⟫_ℂ := by
      rw [← Complex.conj_eq_iff_re, inner_conj_symm]; exact hsymm
    rw [← hre_eq, hre0, Complex.ofReal_zero, zero_apply, inner_zero_right]
  tfae_have 2 → 3 := fun ⟨⟨C, hC⟩, hF0⟩ ↦
    ⟨norm_le_one_of_pow_bounded hS fun n ↦ hC ⟨n, rfl⟩, hF0⟩
  tfae_have 3 → 1 := fun ⟨hnorm, hF0⟩ h ↦ by
    have hlim := hS.tendsto_norm_pow_sq_of_norm_le_one hnorm h
    rw [hF0, zero_apply, inner_zero_right, Complex.zero_re] at hlim
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hlim.sqrt)
  tfae_finish

/-- A subnormal operator `S` is strongly stable if and only if its minimal normal extension `N`
is strongly stable. -/
theorem IsMinimalNormalExtension.isStronglyStable_iff {K : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsMinimalNormalExtension ι N) :
    S.IsStronglyStable ↔ N.IsStronglyStable := by
  let _ : IsStarNormal N := hN.1.1
  have hS_sub : S.IsSubnormal := IsSubnormal.of_isNormalExtension hN.1
  have hN_sub : N.IsSubnormal := hN.1.1.isSubnormal
  have hS_tfae := (hS_sub.isStronglyStable_tfae).out 1 3
  have hN_tfae := (hN_sub.isStronglyStable_tfae).out 1 3
  rw [hS_tfae, hN_tfae,
    hS_sub.semispectralMeasure_eq_of_isMinimalNormalExtension hN (Metric.sphere (0 : ℂ) 1)
      Metric.isClosed_sphere.measurableSet,
    hN_sub.semispectralMeasure_eq_of_isMinimalNormalExtension hN.1.1.isMinimalNormalExtension_id
      (Metric.sphere (0 : ℂ) 1) Metric.isClosed_sphere.measurableSet, hN.norm_eq]
  refine and_congr_right fun _ ↦ ?_
  rw [hN.semispectralMeasure_eq_zero_iff (Metric.sphere (0 : ℂ) 1)
    Metric.isClosed_sphere.measurableSet]
  change N.spectralPVM.proj _ _ = 0 ↔
    LinearIsometry.id.toContinuousLinearMap.adjoint ∘L
      N.spectralPVM.proj _ _ ∘L LinearIsometry.id.toContinuousLinearMap = 0
  have hid : (LinearIsometry.id : K →ₗᵢ[ℂ] K).toContinuousLinearMap = 1 := by ext; simp
  rw [hid, adjoint_one, ← mul_def, one_mul, ← mul_def, mul_one, eq_comm]

end SubnormalStability

/-! ### Section 5: Concrete Witnesses on `WithLp 2 (ℂ × ℂ)` -/

section Witnesses

private noncomputable def e1Witness : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, 0)

/-- The 2D reflection `reflection2Op` is subnormal. -/
theorem isSubnormal_reflection2Op : reflection2Op.IsSubnormal :=
  isSymmetryOperator_reflection2Op.1.isStarNormal.isSubnormal

/-- The 2D reflection `reflection2Op` is not strongly stable (`‖(reflection2Op ^ n) e1‖ = 1`). -/
theorem not_isStronglyStable_reflection2Op : ¬ reflection2Op.IsStronglyStable := by
  intro hst
  have hpow : ∀ n : ℕ, (reflection2Op ^ n) e1Witness = e1Witness := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_def, comp_apply, ih]; exact WithLp.ofLp_injective 2 (by simp [e1Witness])
  have heq : e1Witness = 0 := tendsto_nhds_unique tendsto_const_nhds ((hst e1Witness).congr hpow)
  simpa [e1Witness] using congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).1) heq

/-- The damped reflection `(1 / 2 : ℂ) • reflection2Op` is subnormal. -/
theorem isSubnormal_half_reflection2Op : ((1 / 2 : ℂ) • reflection2Op).IsSubnormal := by
  have hN : IsStarNormal ((1 / 2 : ℂ) • reflection2Op) := ⟨by
    have hN0 := isSymmetryOperator_reflection2Op.1.isStarNormal.star_comm_self
    rw [Commute, SemiconjBy, star_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, hN0.eq, smul_smul, smul_smul, mul_comm]⟩
  exact hN.isSubnormal

/-- The damped reflection `(1 / 2 : ℂ) • reflection2Op` is strongly stable. -/
theorem isStronglyStable_half_reflection2Op :
    ((1 / 2 : ℂ) • reflection2Op).IsStronglyStable := by
  intro x
  have hnorm : ‖(1 / 2 : ℂ) • reflection2Op‖ ≤ 1 / 2 := by
    rw [norm_smul]
    have hr_le : ‖reflection2Op‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; simp [reflection2Op_apply]
    calc ‖(1 / 2 : ℂ)‖ * ‖reflection2Op‖ ≤ (1 / 2 : ℝ) * 1 := by gcongr; norm_num
      _ = 1 / 2 := mul_one _
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * ‖x‖) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const ‖x‖
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  rcases n with _ | n
  · simp
  · calc ‖(((1 / 2 : ℂ) • reflection2Op) ^ (n + 1)) x‖
        ≤ ‖((1 / 2 : ℂ) • reflection2Op) ^ (n + 1)‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
      _ ≤ ‖(1 / 2 : ℂ) • reflection2Op‖ ^ (n + 1) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (norm_pow_le' _ (Nat.succ_pos n)) (norm_nonneg x)
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm (n + 1))
            (norm_nonneg x)

/-- The 2D nilpotent shift `shift2Op` is not subnormal (since it is not normaloid). -/
theorem not_isSubnormal_shift2Op : ¬ shift2Op.IsSubnormal :=
  fun h ↦ not_isNormaloid_shift2Op h.isNormaloid

end Witnesses

end ContinuousLinearMap
