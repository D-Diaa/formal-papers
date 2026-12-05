/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.LogarithmicWeight
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Symmetric Bilinear Bundle Pairings and Direct-Image Line Positivity

Hermitian-geometric infrastructure: (1) `oneDimRatio` on `1`-dimensional complex spaces;
(2) symmetric `ℂ`-bilinear bundle pairings with polarization, open nonvanishing loci, and
connection/curvature compatibility; (3) rank-one curvature ratios, factor-of-`2` identity,
and tensor-square Griffiths positivity equivalences; (4) compact-fiber `integralTopForm` and
horizontal-slice Griffiths positivity transfer; (5) Gaussian Hermitian line bundles
`ExpWeightedLine c` on `ℂ` with Chern connection `gaussianChernCov c`, curvature, and witnesses.

## Main declarations

`TauCeti.oneDimRatio`, `TauCeti.oneDimRatio_smul`, `TauCeti.oneDimRatio_eq_triv_div`,
`TauCeti.triv_div_eq_triv_div`, `TauCeti.quadraticBundleMap`, `TauCeti.IsSymmetricBundleBilin`,
`TauCeti.bilin_eq_polar_quadraticBundleMap`, `TauCeti.isOpen_bilin_self_ne_zero`,
`TauCeti.IsCovariantBilinearMap`, `TauCeti.HasCurvatureBilinearCompatibility`,
`TauCeti.IsCovariantBilinearMap.hasCurvatureBilinearCompatibility`, `TauCeti.lineCurvatureRatio`,
`TauCeti.bilinTwistedCurvatureRatio`,
`TauCeti.lineCurvatureRatio_eq_two_mul_bilinTwistedCurvatureRatio`,
`TauCeti.griffithsCurvatureForm_eq_two_mul_bilinTwisted`,
`TauCeti.bilinTwistedCurvatureRatio_im_eq_zero`,
`TauCeti.isGriffithsSemipositiveAt_iff_bilinTwisted_re_nonneg`,
`TauCeti.isGriffithsPositiveAt_iff_bilinTwisted_re_pos`,
`TauCeti.griffithsCurvatureForm_tensorSquare_eq`,
`TauCeti.isGriffithsSemipositiveAt_tensorSquare_iff`,
`TauCeti.isGriffithsPositiveAt_tensorSquare_iff`,
`TauCeti.isGriffithsSemipositiveOn_tensorSquare_iff`,
`TauCeti.isGriffithsSemipositiveAt_of_integralTopForm_le`,
`TauCeti.isGriffithsPositiveAt_of_integralTopForm_le`,
`TauCeti.isGriffithsSemipositiveOn_of_section_lower_bound`,
`TauCeti.isGriffithsPositiveAt_of_section_lower_bound`, `TauCeti.ExpWeightedLine`,
`TauCeti.ExpWeightedLine.gaussianChernCov`,
`TauCeti.ExpWeightedLine.isChernConnection_gaussianChernCov`,
`TauCeti.ExpWeightedLine.curvatureTensor_gaussianChernCov`,
`TauCeti.ExpWeightedLine.griffithsCurvatureForm_gaussianChernCov`,
`TauCeti.ExpWeightedLine.isGriffithsPositiveAt_gaussianChernCov_iff`,
`TauCeti.ExpWeightedLine.isGriffithsSemipositiveAt_gaussianChernCov_iff`,
`TauCeti.ExpWeightedLine.mulPairing`, `TauCeti.ExpWeightedLine.continuous_mulPairing`,
`TauCeti.ExpWeightedLine.isSymmetric_mulPairing`,
`TauCeti.ExpWeightedLine.bilinTwistedCurvatureRatio_gaussianChernCov`,
`TauCeti.ExpWeightedLine.isCovariantBilinearMap_gaussianChernCov`,
`TauCeti.isGriffithsSemipositiveOn_gaussianChernCov_of_le`,
`TauCeti.isGriffithsPositiveAt_gaussianChernCov_of_le`,
`TauCeti.gaussianChernCov_pos_and_neg_witness`.
-/

@[expose] public section
noncomputable section
open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Set TopologicalSpace
open VectorField
open scoped Bundle ComplexConjugate ContDiff InnerProductSpace Manifold Topology
open scoped TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Rank-One Complex Vector Space Scalar Ratio -/

section OneDimRatio
variable {W : Type*} [AddCommGroup W] [Module ℂ W] (hdim : Module.finrank ℂ W = 1)
/-- Intrinsic scalar ratio `w / w₀ ∈ ℂ` in a `1`-dimensional complex vector space `W`. -/
def oneDimRatio (w₀ w : W) : ℂ :=
  (Module.basisUnique (Fin 1) hdim).repr w 0 / (Module.basisUnique (Fin 1) hdim).repr w₀ 0

/-- Definitional formula for `TauCeti.oneDimRatio`. -/
theorem oneDimRatio_def (w₀ w : W) : oneDimRatio hdim w₀ w =
    (Module.basisUnique (Fin 1) hdim).repr w 0 /
      (Module.basisUnique (Fin 1) hdim).repr w₀ 0 := rfl

/-- Defining scalar-multiple property `oneDimRatio hdim w₀ w • w₀ = w` when `w₀ ≠ 0`. -/
theorem oneDimRatio_smul {w₀ : W} (hw₀ : w₀ ≠ 0) (w : W) :
    oneDimRatio hdim w₀ w • w₀ = w := by
  let b := Module.basisUnique (Fin 1) hdim
  have hb₀ : b.repr w₀ 0 ≠ 0 := fun h0 ↦ hw₀ <| b.repr.injective <|
    Finsupp.ext fun i ↦ by fin_cases i; simpa using h0
  exact b.repr.injective <| Finsupp.ext fun i ↦ by
    fin_cases i; simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, oneDimRatio_def]
    exact div_mul_cancel₀ _ hb₀

/-- Uniqueness of `oneDimRatio`: if `w₀ ≠ 0` and `w = c • w₀`, then `oneDimRatio = c`. -/
theorem oneDimRatio_eq_of_smul {w₀ w : W} {c : ℂ} (hw₀ : w₀ ≠ 0) (h : w = c • w₀) :
    oneDimRatio hdim w₀ w = c := sub_eq_zero.mp <| (smul_eq_zero.mp <| by
  rw [sub_smul, oneDimRatio_smul hdim hw₀ w, h, sub_self]).resolve_right hw₀

/-- Characterization `oneDimRatio hdim w₀ w = c ↔ w = c • w₀` for `w₀ ≠ 0`. -/
theorem oneDimRatio_eq_iff {w₀ w : W} (hw₀ : w₀ ≠ 0) (c : ℂ) :
    oneDimRatio hdim w₀ w = c ↔ w = c • w₀ :=
  ⟨fun hc ↦ by rw [← hc, oneDimRatio_smul hdim hw₀ w], oneDimRatio_eq_of_smul hdim hw₀⟩

@[simp, grind =] theorem oneDimRatio_zero_right (w₀ : W) : oneDimRatio hdim w₀ 0 = 0 := by
  simp [oneDimRatio_def]

@[simp, grind =] theorem oneDimRatio_zero_left (w : W) : oneDimRatio hdim 0 w = 0 := by
  simp [oneDimRatio_def]

@[simp] theorem oneDimRatio_self {w₀ : W} (hw₀ : w₀ ≠ 0) : oneDimRatio hdim w₀ w₀ = 1 :=
  oneDimRatio_eq_of_smul hdim hw₀ (one_smul ℂ w₀).symm

@[simp, grind =] theorem oneDimRatio_smul_right (w₀ : W) (c : ℂ) (w : W) :
    oneDimRatio hdim w₀ (c • w) = c * oneDimRatio hdim w₀ w := by
  simp only [oneDimRatio_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

/-- Trivialization independence `oneDimRatio = τ w / τ w₀` for `τ : W ≃ₗ[ℂ] ℂ`. -/
theorem oneDimRatio_eq_triv_div (τ : W ≃ₗ[ℂ] ℂ) (w₀ w : W) :
    oneDimRatio hdim w₀ w = τ w / τ w₀ := by
  by_cases hw₀ : w₀ = 0; · subst hw₀; simp
  have hs := congrArg τ (oneDimRatio_smul hdim hw₀ w); rw [τ.map_smul, smul_eq_mul] at hs
  exact (eq_div_iff fun h0 ↦ hw₀ (τ.map_eq_zero_iff.mp h0)).mpr hs

include hdim in
/-- Any two `ℂ`-linear trivializations `τ₁, τ₂ : W ≃ₗ[ℂ] ℂ` yield the same ratio. -/
theorem triv_div_eq_triv_div (τ₁ τ₂ : W ≃ₗ[ℂ] ℂ) (w₀ w : W) :
    τ₁ w / τ₁ w₀ = τ₂ w / τ₂ w₀ :=
  (oneDimRatio_eq_triv_div hdim τ₁ w₀ w).symm.trans (oneDimRatio_eq_triv_div hdim τ₂ w₀ w)
end OneDimRatio

/-! ### Part 2: Symmetric Bilinear Bundle Pairings & Connection/Curvature Compatibility -/

section BilinearBundleCompatibility
variable {B : Type*} {E F : B → Type*} [∀ t, NormedAddCommGroup (E t)]
  [∀ t, NormedSpace ℂ (E t)] [∀ t, NormedAddCommGroup (F t)] [∀ t, NormedSpace ℂ (F t)]
section FiberwiseBilinear
variable (A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t)
/-- Fiberwise quadratic bundle map `u ↦ A t u u` associated to a `ℂ`-bilinear pairing `A`. -/
def quadraticBundleMap (t : B) (u : E t) : F t := A t u u

/-- Definitional formula for `TauCeti.quadraticBundleMap`. -/
theorem quadraticBundleMap_def (t : B) (u : E t) : quadraticBundleMap A t u = A t u u := rfl

@[simp, grind =] theorem quadraticBundleMap_apply (t : B) (u : E t) :
    quadraticBundleMap A t u = A t u u := rfl

/-- Degree-`2` complex homogeneity of `quadraticBundleMap`. -/
theorem quadraticBundleMap_smul (t : B) (c : ℂ) (u : E t) :
    quadraticBundleMap A t (c • u) = (c ^ 2) • quadraticBundleMap A t u := by
  simp [quadraticBundleMap_apply, sq, mul_smul]

/-- Symmetry predicate `∀ t u v, A t u v = A t v u` for a `ℂ`-bilinear bundle map `A`. -/
def IsSymmetricBundleBilin : Prop := ∀ (t : B) (u v : E t), A t u v = A t v u

/-- Definitional formula for `TauCeti.IsSymmetricBundleBilin`. -/
theorem isSymmetricBundleBilin_def :
    IsSymmetricBundleBilin A = ∀ (t : B) (u v : E t), A t u v = A t v u := rfl

@[simp, grind =] theorem isSymmetricBundleBilin_iff
    {A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t} :
    IsSymmetricBundleBilin A ↔ ∀ (t : B) (u v : E t), A t u v = A t v u := Iff.rfl

/-- Polarization identity `A t u v = (2 : ℂ)⁻¹ • (S(u + v) - S(u) - S(v))`. -/
theorem bilin_eq_polar_quadraticBundleMap {A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t}
    (hsym : IsSymmetricBundleBilin A) (t : B) (u v : E t) :
    A t u v = (2 : ℂ)⁻¹ • (quadraticBundleMap A t (u + v) -
      quadraticBundleMap A t u - quadraticBundleMap A t v) := by
  have h : quadraticBundleMap A t (u + v) - quadraticBundleMap A t u -
      quadraticBundleMap A t v = (2 : ℂ) • A t u v := by
    simp only [quadraticBundleMap_apply, map_add, _root_.add_apply, hsym t v u, two_smul]; abel
  rw [h, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
end FiberwiseBilinear

variable {FE FF : Type*} [TopologicalSpace B] [NormedAddCommGroup FE] [NormedAddCommGroup FF]
  [TopologicalSpace (TotalSpace FE E)] [TopologicalSpace (TotalSpace FF F)]
  [FiberBundle FE E] [FiberBundle FF F]
/-- Openness of `{t ∈ U | A t (Γ t) (Γ t) ≠ 0}` for continuous `A` and `Γ`. -/
theorem isOpen_bilin_self_ne_zero [NormedSpace ℂ FE] [NormedSpace ℂ FF]
    [VectorBundle ℂ FE E] [VectorBundle ℂ FF F] {A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t}
    {U : Set B} (hU : IsOpen U)
    (hA : ContinuousOn (fun t ↦ TotalSpace.mk' (FE →L[ℂ] FE →L[ℂ] FF) t (A t)) U)
    {Γ : ∀ t : B, E t} (hΓ : ContinuousOn (fun t ↦ TotalSpace.mk' FE t (Γ t)) U) :
    IsOpen {t ∈ U | A t (Γ t) (Γ t) ≠ 0} := by
  rw [isOpen_iff_forall_mem_open]; rintro t₀ ⟨ht₀U, hne₀⟩
  let eF := trivializationAt FF F t₀; have ht₀e := mem_baseSet_trivializationAt FF F t₀
  have hsec : ContinuousOn (fun t ↦ TotalSpace.mk' FF t (A t (Γ t) (Γ t))) U :=
    fun t ht ↦ ContinuousWithinAt.clm_bundle_apply₂ (hA t ht) (hΓ t ht) (hΓ t ht)
  have hcoord : ContinuousOn (fun t ↦ (eF ⟨t, A t (Γ t) (Γ t)⟩).2) (U ∩ eF.baseSet) :=
    continuous_snd.comp_continuousOn <| eF.continuousOn_toFun.comp
      (hsec.mono inter_subset_left) fun t ht ↦ by rw [eF.source_eq]; exact ht.2
  refine ⟨(U ∩ eF.baseSet) ∩
      (fun t ↦ (eF ⟨t, A t (Γ t) (Γ t)⟩).2) ⁻¹' {(0 : FF)}ᶜ,
    fun t ⟨⟨htU, hte⟩, htne⟩ ↦ ⟨htU, fun h0 ↦ htne ?_⟩,
    hcoord.isOpen_inter_preimage (hU.inter eF.open_baseSet) isClosed_singleton.isOpen_compl,
    ⟨⟨ht₀U, ht₀e⟩, fun h0 ↦ hne₀ ?_⟩⟩
  · change (eF ⟨t, A t (Γ t) (Γ t)⟩).2 = 0; rw [h0]
    exact (eF.linearEquivAt ℂ t hte).map_zero
  · exact (eF.linearEquivAt ℂ t₀ ht₀e).map_eq_zero_iff.mp h0

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [ChartedSpace EB B]
  [NormedSpace ℝ FE] [NormedSpace ℝ FF]
/-- Leibniz compatibility `∇^F_w (A(u, v)) = A(∇^E_w u, v) + A(u, ∇^E_w v)`. -/
def IsCovariantBilinearMap (covE : CovariantDerivative 𝓘(ℝ, EB) FE E)
    (covF : CovariantDerivative 𝓘(ℝ, EB) FF F)
    (A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t) : Prop :=
  ∀ (u v : ∀ t : B, E t),
    ContMDiff 𝓘(ℝ, EB) (𝓘(ℝ, EB).prod 𝓘(ℝ, FE)) ∞ (T% u) →
    ContMDiff 𝓘(ℝ, EB) (𝓘(ℝ, EB).prod 𝓘(ℝ, FE)) ∞ (T% v) →
    ∀ (t : B) (w : TangentSpace 𝓘(ℝ, EB) t),
      covF (fun y ↦ A y (u y) (v y)) t w = A t (covE u t w) (v t) + A t (u t) (covE v t w)

/-- Definitional formula for `TauCeti.IsCovariantBilinearMap`. -/
theorem isCovariantBilinearMap_def (covE : CovariantDerivative 𝓘(ℝ, EB) FE E)
    (covF : CovariantDerivative 𝓘(ℝ, EB) FF F)
    (A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t) :
    IsCovariantBilinearMap covE covF A = ∀ (u v : ∀ t : B, E t),
      ContMDiff 𝓘(ℝ, EB) (𝓘(ℝ, EB).prod 𝓘(ℝ, FE)) ∞ (T% u) →
      ContMDiff 𝓘(ℝ, EB) (𝓘(ℝ, EB).prod 𝓘(ℝ, FE)) ∞ (T% v) →
      ∀ (t : B) (w : TangentSpace 𝓘(ℝ, EB) t), covF (fun y ↦ A y (u y) (v y)) t w =
        A t (covE u t w) (v t) + A t (u t) (covE v t w) := rfl

@[simp, grind =] theorem isCovariantBilinearMap_iff
    {covE : CovariantDerivative 𝓘(ℝ, EB) FE E} {covF : CovariantDerivative 𝓘(ℝ, EB) FF F}
    {A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t} :
    IsCovariantBilinearMap covE covF A ↔ ∀ (u v : ∀ t : B, E t),
      ContMDiff 𝓘(ℝ, EB) (𝓘(ℝ, EB).prod 𝓘(ℝ, FE)) ∞ (T% u) →
      ContMDiff 𝓘(ℝ, EB) (𝓘(ℝ, EB).prod 𝓘(ℝ, FE)) ∞ (T% v) →
      ∀ (t : B) (w : TangentSpace 𝓘(ℝ, EB) t), covF (fun y ↦ A y (u y) (v y)) t w =
        A t (covE u t w) (v t) + A t (u t) (covE v t w) := Iff.rfl

variable [FiniteDimensional ℝ EB] [T2Space B] [IsManifold 𝓘(ℝ, EB) ∞ B]
  [FiniteDimensional ℝ FE] [FiniteDimensional ℝ FF] [VectorBundle ℝ FE E]
  [ContMDiffVectorBundle ∞ FE E 𝓘(ℝ, EB)] [VectorBundle ℝ FF F]
  [ContMDiffVectorBundle ∞ FF F 𝓘(ℝ, EB)]
/-- Pointwise curvature Leibniz compatibility `R_F(A(ξ, η)) = A(R_E ξ, η) + A(ξ, R_E η)`. -/
def HasCurvatureBilinearCompatibility (covE : CovariantDerivative 𝓘(ℝ, EB) FE E)
    [ContMDiffCovariantDerivative covE ∞] (covF : CovariantDerivative 𝓘(ℝ, EB) FF F)
    [ContMDiffCovariantDerivative covF ∞]
    (A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t) : Prop :=
  ∀ (t : B) (w₁ w₂ : TangentSpace 𝓘(ℝ, EB) t) (ξ η : E t),
    covF.curvatureTensor t w₁ w₂ (A t ξ η) =
      A t (covE.curvatureTensor t w₁ w₂ ξ) η + A t ξ (covE.curvatureTensor t w₁ w₂ η)

/-- Definitional formula for `TauCeti.HasCurvatureBilinearCompatibility`. -/
theorem hasCurvatureBilinearCompatibility_def (covE : CovariantDerivative 𝓘(ℝ, EB) FE E)
    [ContMDiffCovariantDerivative covE ∞] (covF : CovariantDerivative 𝓘(ℝ, EB) FF F)
    [ContMDiffCovariantDerivative covF ∞] (A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t) :
    HasCurvatureBilinearCompatibility covE covF A =
      ∀ (t : B) (w₁ w₂ : TangentSpace 𝓘(ℝ, EB) t) (ξ η : E t),
        covF.curvatureTensor t w₁ w₂ (A t ξ η) =
          A t (covE.curvatureTensor t w₁ w₂ ξ) η +
            A t ξ (covE.curvatureTensor t w₁ w₂ η) := rfl

@[simp, grind =] theorem hasCurvatureBilinearCompatibility_iff
    {covE : CovariantDerivative 𝓘(ℝ, EB) FE E} [ContMDiffCovariantDerivative covE ∞]
    {covF : CovariantDerivative 𝓘(ℝ, EB) FF F} [ContMDiffCovariantDerivative covF ∞]
    {A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t} :
    HasCurvatureBilinearCompatibility covE covF A ↔
      ∀ (t : B) (w₁ w₂ : TangentSpace 𝓘(ℝ, EB) t) (ξ η : E t),
        covF.curvatureTensor t w₁ w₂ (A t ξ η) =
          A t (covE.curvatureTensor t w₁ w₂ ξ) η +
            A t ξ (covE.curvatureTensor t w₁ w₂ η) := Iff.rfl

/-- Connection compatibility implies curvature compatibility along smooth bilinear maps `A`. -/
theorem IsCovariantBilinearMap.hasCurvatureBilinearCompatibility
    {covE : CovariantDerivative 𝓘(ℝ, EB) FE E} [ContMDiffCovariantDerivative covE ∞]
    {covF : CovariantDerivative 𝓘(ℝ, EB) FF F} [ContMDiffCovariantDerivative covF ∞]
    {A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t} (hcov : IsCovariantBilinearMap covE covF A)
    (hAsmooth : ∀ u v : ∀ t : B, E t,
      ContMDiff 𝓘(ℝ, EB) (𝓘(ℝ, EB).prod 𝓘(ℝ, FE)) ∞ (T% u) →
      ContMDiff 𝓘(ℝ, EB) (𝓘(ℝ, EB).prod 𝓘(ℝ, FE)) ∞ (T% v) →
      ContMDiff 𝓘(ℝ, EB) (𝓘(ℝ, EB).prod 𝓘(ℝ, FF)) ∞
        (T% fun y ↦ A y (u y) (v y))) :
    HasCurvatureBilinearCompatibility covE covF A := by
  intro t w₁ w₂ ξ η
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, EB) EB ∞ w₁
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, EB) EB ∞ w₂
  obtain ⟨u, hu, rfl⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, EB) FE ∞ ξ
  obtain ⟨v, hv, rfl⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, EB) FE ∞ η
  have hstep (U V : ∀ y : B, TangentSpace 𝓘(ℝ, EB) y)
      (hV : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EB).tangent ∞ (T% V)) :
      covF (fun y ↦ covF (fun z ↦ A z (u z) (v z)) y (V y)) t (U t) =
        A t (covE (fun y ↦ covE u y (V y)) t (U t)) (v t) +
        A t (covE u t (V t)) (covE v t (U t)) + (A t (covE u t (U t)) (covE v t (V t)) +
          A t (u t) (covE (fun y ↦ covE v y (V y)) t (U t))) := by
    have hVu := covE.contMDiff_apply hV hu; have hVv := covE.contMDiff_apply hV hv
    have heq : (fun y ↦ covF (fun z ↦ A z (u z) (v z)) y (V y)) =
        (fun y ↦ A y (covE u y (V y)) (v y)) + (fun y ↦ A y (u y) (covE v y (V y))) :=
      funext fun y ↦ hcov u v hu hv y (V y)
    rw [heq, congrArg (fun L : TangentSpace 𝓘(ℝ, EB) t →L[ℝ] F t ↦ L (U t))
        (covF.isCovariantDerivativeOnUniv.add ((hAsmooth _ v hVu hv).mdifferentiable (by simp) t)
          ((hAsmooth u _ hu hVv).mdifferentiable (by simp) t)), _root_.add_apply,
      hcov _ v hVu hv t (U t), hcov u _ hu hVv t (U t)]
  rw [covF.curvatureTensor_apply t hX hY (hAsmooth u v hu hv),
    covE.curvatureTensor_apply t hX hY hu, covE.curvatureTensor_apply t hX hY hv,
    curvatureOperator_apply, curvatureOperator_apply, curvatureOperator_apply,
    hstep X Y hY, hstep Y X hX, hcov u v hu hv t (VectorField.mlieBracket 𝓘(ℝ, EB) X Y t)]
  simp only [map_sub, _root_.sub_apply]; abel
end BilinearBundleCompatibility

/-! ### Part 3: Rank-One Curvature Ratios, Factor-of-2 Identity, and Tensor-Square Equivalence -/

section LineCurvatureRatio
variable {EB FF B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace B] [ChartedSpace EB B] [T2Space B] [IsManifold 𝓘(ℝ, EB) ∞ B]
  [NormedAddCommGroup FF] [NormedSpace ℝ FF] [FiniteDimensional ℝ FF] {F : B → Type*}
  [TopologicalSpace (TotalSpace FF F)] [∀ t, NormedAddCommGroup (F t)]
  [∀ t, NormedSpace ℂ (F t)] [FiberBundle FF F] [VectorBundle ℝ FF F]
  [ContMDiffVectorBundle ∞ FF F 𝓘(ℝ, EB)] (hF : ∀ t : B, Module.finrank ℂ (F t) = 1)
/-- Scalar curvature ratio `(i R_F(u, w) ζ) / ζ ∈ ℂ` of a rank-`1` complex bundle `F`. -/
def lineCurvatureRatio (covF : CovariantDerivative 𝓘(ℝ, EB) FF F)
    [ContMDiffCovariantDerivative covF ∞] (t : B) (ζ : F t)
    (u w : TangentSpace 𝓘(ℝ, EB) t) : ℂ :=
  oneDimRatio (hF t) ζ (Complex.I • covF.curvatureTensor t u w ζ)

/-- Definitional formula for `TauCeti.lineCurvatureRatio`. -/
theorem lineCurvatureRatio_def (covF : CovariantDerivative 𝓘(ℝ, EB) FF F)
    [ContMDiffCovariantDerivative covF ∞] (t : B) (ζ : F t)
    (u w : TangentSpace 𝓘(ℝ, EB) t) : lineCurvatureRatio hF covF t ζ u w =
      oneDimRatio (hF t) ζ (Complex.I • covF.curvatureTensor t u w ζ) := rfl
end LineCurvatureRatio

section Ratios
variable {EB FE FF B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB] [TopologicalSpace B] [ChartedSpace EB B] [T2Space B]
  [IsManifold 𝓘(ℝ, EB) ∞ B] [NormedAddCommGroup FE] [NormedSpace ℝ FE]
  [FiniteDimensional ℝ FE] {E : B → Type*} [TopologicalSpace (TotalSpace FE E)]
  [∀ t, NormedAddCommGroup (E t)] [∀ t, NormedSpace ℂ (E t)] [FiberBundle FE E]
  [VectorBundle ℝ FE E] [ContMDiffVectorBundle ∞ FE E 𝓘(ℝ, EB)] {F : B → Type*}
  [∀ t, NormedAddCommGroup (F t)] [∀ t, NormedSpace ℂ (F t)]
  (hF : ∀ t : B, Module.finrank ℂ (F t) = 1)
/-- Bilinear-twisted scalar curvature ratio `A(i R_E(u, w) ξ, ξ) / A(ξ, ξ) ∈ ℂ`. -/
def bilinTwistedCurvatureRatio (covE : CovariantDerivative 𝓘(ℝ, EB) FE E)
    [ContMDiffCovariantDerivative covE ∞] (A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t) (t : B)
    (ξ : E t) (u w : TangentSpace 𝓘(ℝ, EB) t) : ℂ :=
  oneDimRatio (hF t) (A t ξ ξ) (A t (Complex.I • covE.curvatureTensor t u w ξ) ξ)

/-- Definitional formula for `TauCeti.bilinTwistedCurvatureRatio`. -/
theorem bilinTwistedCurvatureRatio_def (covE : CovariantDerivative 𝓘(ℝ, EB) FE E)
    [ContMDiffCovariantDerivative covE ∞] (A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t) (t : B)
    (ξ : E t) (u w : TangentSpace 𝓘(ℝ, EB) t) :
    bilinTwistedCurvatureRatio hF covE A t ξ u w =
      oneDimRatio (hF t) (A t ξ ξ) (A t (Complex.I • covE.curvatureTensor t u w ξ) ξ) := rfl

/-- Defining scalar-multiple property of `bilinTwistedCurvatureRatio` when `A t ξ ξ ≠ 0`. -/
theorem bilinTwistedCurvatureRatio_smul (covE : CovariantDerivative 𝓘(ℝ, EB) FE E)
    [ContMDiffCovariantDerivative covE ∞] (A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t) {t : B}
    {ξ : E t} (hne : A t ξ ξ ≠ 0) (u w : TangentSpace 𝓘(ℝ, EB) t) :
    bilinTwistedCurvatureRatio hF covE A t ξ u w • A t ξ ξ =
      A t (Complex.I • covE.curvatureTensor t u w ξ) ξ := oneDimRatio_smul (hF t) hne _

/-- Characterization `bilinTwistedCurvatureRatio = c` iff `A(i R_E ξ, ξ) = c • A(ξ, ξ)`. -/
theorem bilinTwistedCurvatureRatio_eq_iff (covE : CovariantDerivative 𝓘(ℝ, EB) FE E)
    [ContMDiffCovariantDerivative covE ∞] (A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t) {t : B}
    {ξ : E t} (hne : A t ξ ξ ≠ 0) (u w : TangentSpace 𝓘(ℝ, EB) t) (c : ℂ) :
    bilinTwistedCurvatureRatio hF covE A t ξ u w = c ↔
      A t (Complex.I • covE.curvatureTensor t u w ξ) ξ = c • A t ξ ξ :=
  oneDimRatio_eq_iff (hF t) hne c

/-- **Factor-of-`2` curvature ratio identity** under symmetry and curvature compatibility. -/
theorem lineCurvatureRatio_eq_two_mul_bilinTwistedCurvatureRatio
    [NormedAddCommGroup FF] [NormedSpace ℝ FF] [FiniteDimensional ℝ FF]
    [TopologicalSpace (TotalSpace FF F)] [FiberBundle FF F] [VectorBundle ℝ FF F]
    [ContMDiffVectorBundle ∞ FF F 𝓘(ℝ, EB)]
    {covE : CovariantDerivative 𝓘(ℝ, EB) FE E} [ContMDiffCovariantDerivative covE ∞]
    {covF : CovariantDerivative 𝓘(ℝ, EB) FF F} [ContMDiffCovariantDerivative covF ∞]
    {A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t} (hsym : IsSymmetricBundleBilin A)
    (hcompat : HasCurvatureBilinearCompatibility covE covF A) {t : B} {ξ : E t}
    (hne : A t ξ ξ ≠ 0) (u w : TangentSpace 𝓘(ℝ, EB) t) :
    lineCurvatureRatio hF covF t (A t ξ ξ) u w =
      2 * bilinTwistedCurvatureRatio hF covE A t ξ u w :=
  oneDimRatio_eq_of_smul (hF t) hne <| by
    rw [hcompat t u w ξ ξ, hsym t ξ (covE.curvatureTensor t u w ξ), ← two_smul ℂ,
      smul_comm Complex.I (2 : ℂ), mul_smul, bilinTwistedCurvatureRatio_smul hF covE A hne u w,
      map_smul, _root_.smul_apply]
end Ratios

section HermitianReality
variable {EB FE FF B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace B] [ChartedSpace EB B] [T2Space B] [IsManifold 𝓘(ℝ, EB) ∞ B]
  [NormedAddCommGroup FE] [NormedSpace ℝ FE] [FiniteDimensional ℝ FE]
  [NormedAddCommGroup FF] [NormedSpace ℝ FF] [FiniteDimensional ℝ FF]
  {E : B → Type*} [TopologicalSpace (TotalSpace FE E)] [∀ t, NormedAddCommGroup (E t)]
  [∀ t, NormedSpace ℂ (E t)] [FiberBundle FE E] [VectorBundle ℝ FE E]
  [ContMDiffVectorBundle ∞ FE E 𝓘(ℝ, EB)] {F : B → Type*}
  [TopologicalSpace (TotalSpace FF F)] [∀ t, NormedAddCommGroup (F t)]
  [∀ t, InnerProductSpace ℂ (F t)] [FiberBundle FF F] [VectorBundle ℝ FF F]
  [ContMDiffVectorBundle ∞ FF F 𝓘(ℝ, EB)] (hF : ∀ t : B, Module.finrank ℂ (F t) = 1)
  {covE : CovariantDerivative 𝓘(ℝ, EB) FE E} [ContMDiffCovariantDerivative covE ∞]
  {covF : CovariantDerivative 𝓘(ℝ, EB) FF F} [ContMDiffCovariantDerivative covF ∞]
  {A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t}
/-- Reality of `bilinTwistedCurvatureRatio` when `covF` is Hermitian-compatible. -/
theorem bilinTwistedCurvatureRatio_im_eq_zero [IsContMDiffHermitianBundle 𝓘(ℝ, EB) 2 FF F]
    (hHermF : covF.IsHermitianCompatible) (hsym : IsSymmetricBundleBilin A)
    (hcompat : HasCurvatureBilinearCompatibility covE covF A) {t : B} {ξ : E t}
    (hne : A t ξ ξ ≠ 0) (u w : TangentSpace 𝓘(ℝ, EB) t) :
    (bilinTwistedCurvatureRatio hF covE A t ξ u w).im = 0 := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, EB) EB ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, EB) EB ∞ w
  obtain ⟨σ, hσ, hσt⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, EB) FF ∞ (A t ξ ξ)
  have him0 := hHermF.im_inner_I_smul_curvatureOperator_self hX hY hσ t
  rw [← covF.curvatureTensor_apply t hX hY hσ, hσt,
    ← oneDimRatio_smul (hF t) hne (Complex.I • covF.curvatureTensor t (X t) (Y t) (A t ξ ξ)),
    ← lineCurvatureRatio_def,
    lineCurvatureRatio_eq_two_mul_bilinTwistedCurvatureRatio hF hsym hcompat hne,
    inner_smul_left, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, map_mul, Complex.conj_ofNat] at him0
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, zero_add, add_zero] at him0
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hne)]
end HermitianReality

section GriffithsBilin
variable {EB FE FF B : Type*} [NormedAddCommGroup EB] [NormedSpace ℂ EB]
  [FiniteDimensional ℂ EB] [TopologicalSpace B] [ChartedSpace EB B]
  [T2Space B] [IsManifold 𝓘(ℂ, EB) ∞ B] [NormedAddCommGroup FE] [NormedSpace ℝ FE]
  [FiniteDimensional ℝ FE] [NormedAddCommGroup FF] [NormedSpace ℝ FF] [FiniteDimensional ℝ FF]
  {E : B → Type*} [TopologicalSpace (TotalSpace FE E)] [∀ t, NormedAddCommGroup (E t)]
  [∀ t, NormedSpace ℂ (E t)] [FiberBundle FE E] [VectorBundle ℝ FE E]
  [ContMDiffVectorBundle ∞ FE E 𝓘(ℝ, EB)] {F : B → Type*}
  [TopologicalSpace (TotalSpace FF F)] [∀ t, NormedAddCommGroup (F t)]
  [∀ t, InnerProductSpace ℂ (F t)] [FiberBundle FF F] [VectorBundle ℝ FF F]
  [ContMDiffVectorBundle ∞ FF F 𝓘(ℝ, EB)] (hF : ∀ t : B, Module.finrank ℂ (F t) = 1)
  {covE : CovariantDerivative 𝓘(ℝ, EB) FE E} [ContMDiffCovariantDerivative covE ∞]
  {covF : CovariantDerivative 𝓘(ℝ, EB) FF F} [ContMDiffCovariantDerivative covF ∞]
  {A : ∀ t : B, E t →L[ℂ] E t →L[ℂ] F t}
/-- Griffiths curvature formula relating `covF` on `A t ξ ξ` to `bilinTwistedCurvatureRatio`. -/
theorem griffithsCurvatureForm_eq_two_mul_bilinTwisted (hsym : IsSymmetricBundleBilin A)
    (hcompat : HasCurvatureBilinearCompatibility covE covF A) {t : B} {ξ : E t}
    (hne : A t ξ ξ ≠ 0) (v : TangentSpace 𝓘(ℝ, EB) t) :
    griffithsCurvatureForm covF t v (A t ξ ξ) =
      2 * (bilinTwistedCurvatureRatio hF covE A t ξ v
        (SmoothAlmostComplexStructure.ofComplexManifold EB B t v)).re * ‖A t ξ ξ‖ ^ 2 := by
  have hsmul : Complex.I • covF.curvatureTensor t v
        (SmoothAlmostComplexStructure.ofComplexManifold EB B t v) (A t ξ ξ) =
      (2 * bilinTwistedCurvatureRatio hF covE A t ξ v
        (SmoothAlmostComplexStructure.ofComplexManifold EB B t v)) • A t ξ ξ := by
    rw [← lineCurvatureRatio_eq_two_mul_bilinTwistedCurvatureRatio hF hsym hcompat hne]
    exact (oneDimRatio_smul (hF t) hne _).symm
  rw [griffithsCurvatureForm_def, hsmul, inner_smul_left, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, map_mul, Complex.conj_ofNat]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, sub_zero]

/-- Griffiths semipositivity of `covF` at `t` iff `0 ≤ Re(bilinTwistedCurvatureRatio)`. -/
theorem isGriffithsSemipositiveAt_iff_bilinTwisted_re_nonneg
    [NormedSpace ℂ FF] [VectorBundle ℂ FF F]
    (hcxF : covF.IsComplexConnection) (hsym : IsSymmetricBundleBilin A)
    (hcompat : HasCurvatureBilinearCompatibility covE covF A) {t : B}
    (hnondeg : ∃ ξ₀ : E t, A t ξ₀ ξ₀ ≠ 0) :
    IsGriffithsSemipositiveAt covF t ↔ ∀ (ξ : E t), A t ξ ξ ≠ 0 →
      ∀ (v : TangentSpace 𝓘(ℝ, EB) t), 0 ≤ (bilinTwistedCurvatureRatio hF covE A t ξ v
        (SmoothAlmostComplexStructure.ofComplexManifold EB B t v)).re := by
  refine ⟨fun h ξ hξ v ↦ ?_, fun h v ζ ↦ ?_⟩
  · have hg := h v (A t ξ ξ)
    rw [griffithsCurvatureForm_eq_two_mul_bilinTwisted hF hsym hcompat hξ] at hg
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hξ)]
  · obtain ⟨ξ₀, hξ₀⟩ := hnondeg
    rw [(oneDimRatio_smul (hF t) hξ₀ ζ).symm,
      griffithsCurvatureForm_complex_smul_right covF hcxF t v _ (A t ξ₀ ξ₀),
      griffithsCurvatureForm_eq_two_mul_bilinTwisted hF hsym hcompat hξ₀ v]
    exact mul_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg two_pos.le (h ξ₀ hξ₀ v)) (sq_nonneg _))

/-- Strict Griffiths positivity of `covF` at `t` iff `0 < Re(bilinTwistedCurvatureRatio)`. -/
theorem isGriffithsPositiveAt_iff_bilinTwisted_re_pos
    [NormedSpace ℂ FF] [VectorBundle ℂ FF F]
    (hcxF : covF.IsComplexConnection) (hsym : IsSymmetricBundleBilin A)
    (hcompat : HasCurvatureBilinearCompatibility covE covF A) {t : B}
    (hnondeg : ∃ ξ₀ : E t, A t ξ₀ ξ₀ ≠ 0) :
    IsGriffithsPositiveAt covF t ↔ ∀ (ξ : E t), A t ξ ξ ≠ 0 →
      ∀ (v : TangentSpace 𝓘(ℝ, EB) t), v ≠ 0 →
        0 < (bilinTwistedCurvatureRatio hF covE A t ξ v
          (SmoothAlmostComplexStructure.ofComplexManifold EB B t v)).re := by
  refine ⟨fun h ξ hξ v hv ↦ ?_, fun h v ζ hv hζ ↦ ?_⟩
  · have hg := h v (A t ξ ξ) hv hξ
    rw [griffithsCurvatureForm_eq_two_mul_bilinTwisted hF hsym hcompat hξ] at hg
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hξ)]
  · obtain ⟨ξ₀, hξ₀⟩ := hnondeg; let c := oneDimRatio (hF t) (A t ξ₀ ξ₀) ζ
    have hζeq : ζ = c • A t ξ₀ ξ₀ := (oneDimRatio_smul (hF t) hξ₀ ζ).symm
    have hcne : c ≠ 0 := fun hc0 ↦ hζ (by rw [hζeq, hc0, zero_smul])
    rw [hζeq, griffithsCurvatureForm_complex_smul_right covF hcxF t v c (A t ξ₀ ξ₀),
      griffithsCurvatureForm_eq_two_mul_bilinTwisted hF hsym hcompat hξ₀ v]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hcne))
      (mul_pos (mul_pos two_pos (h ξ₀ hξ₀ v hv)) (sq_pos_of_pos (norm_pos_iff.mpr hξ₀)))
end GriffithsBilin

section TensorSquare
variable {EX FL FL2 𝒳 : Type*} [NormedAddCommGroup EX] [NormedSpace ℂ EX]
  [FiniteDimensional ℂ EX] [TopologicalSpace 𝒳]
  [ChartedSpace EX 𝒳] [T2Space 𝒳] [IsManifold 𝓘(ℂ, EX) ∞ 𝒳] [NormedAddCommGroup FL]
  [NormedSpace ℝ FL] [FiniteDimensional ℝ FL] [NormedAddCommGroup FL2] [NormedSpace ℝ FL2]
  [FiniteDimensional ℝ FL2] {L : 𝒳 → Type*} [TopologicalSpace (TotalSpace FL L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℂ (L x)] [FiberBundle FL L]
  [VectorBundle ℝ FL L] [ContMDiffVectorBundle ∞ FL L 𝓘(ℝ, EX)] {L2 : 𝒳 → Type*}
  [TopologicalSpace (TotalSpace FL2 L2)] [∀ x, NormedAddCommGroup (L2 x)]
  [∀ x, InnerProductSpace ℂ (L2 x)] [FiberBundle FL2 L2] [VectorBundle ℝ FL2 L2]
  [ContMDiffVectorBundle ∞ FL2 L2 𝓘(ℝ, EX)] {covL : CovariantDerivative 𝓘(ℝ, EX) FL L}
  [ContMDiffCovariantDerivative covL ∞] {covL2 : CovariantDerivative 𝓘(ℝ, EX) FL2 L2}
  [ContMDiffCovariantDerivative covL2 ∞] {μ : ∀ x : 𝒳, L x →L[ℂ] L x →L[ℂ] L2 x}
/-- **Tensor-square curvature doubling (`i Θ(L²) = 2 i Θ(L)`).** -/
theorem griffithsCurvatureForm_tensorSquare_eq (hL : ∀ x : 𝒳, Module.finrank ℂ (L x) = 1)
    (hL2 : ∀ x : 𝒳, Module.finrank ℂ (L2 x) = 1) (hsym : IsSymmetricBundleBilin μ)
    (hcompat : HasCurvatureBilinearCompatibility covL covL2 μ) {x : 𝒳} {s : L x}
    (hs : s ≠ 0) (hμs : μ x s s ≠ 0) (v : TangentSpace 𝓘(ℝ, EX) x) :
    ‖s‖ ^ 2 * griffithsCurvatureForm covL2 x v (μ x s s) =
      2 * ‖μ x s s‖ ^ 2 * griffithsCurvatureForm covL x v s := by
  let Jv := SmoothAlmostComplexStructure.ofComplexManifold EX 𝒳 x v
  let c := lineCurvatureRatio hL covL x s v Jv
  have hcs : Complex.I • covL.curvatureTensor x v Jv s = c • s :=
    (oneDimRatio_smul (hL x) hs _).symm
  have ha : bilinTwistedCurvatureRatio hL2 covL μ x s v Jv = c := by
    rw [bilinTwistedCurvatureRatio_eq_iff hL2 covL μ hμs, hcs, (μ x).map_smul, _root_.smul_apply]
  have hLval : griffithsCurvatureForm covL x v s = c.re * ‖s‖ ^ 2 := by
    rw [griffithsCurvatureForm_def,
      show SmoothAlmostComplexStructure.ofComplexManifold EX 𝒳 x v = Jv from rfl, hcs,
      inner_smul_left, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      mul_zero, sub_zero]
  rw [griffithsCurvatureForm_eq_two_mul_bilinTwisted hL2 hsym hcompat hμs v,
    show SmoothAlmostComplexStructure.ofComplexManifold EX 𝒳 x v = Jv from rfl, ha, hLval]; ring

variable [NormedSpace ℂ FL] [VectorBundle ℂ FL L]
  [NormedSpace ℂ FL2] [VectorBundle ℂ FL2 L2]
/-- Pointwise Griffiths semipositivity of `L²` at `x` is equivalent to that of `L` at `x`. -/
theorem isGriffithsSemipositiveAt_tensorSquare_iff (hL : ∀ x : 𝒳, Module.finrank ℂ (L x) = 1)
    (hL2 : ∀ x : 𝒳, Module.finrank ℂ (L2 x) = 1) (hcxL : covL.IsComplexConnection)
    (hcxL2 : covL2.IsComplexConnection) (hsym : IsSymmetricBundleBilin μ)
    (hcompat : HasCurvatureBilinearCompatibility covL covL2 μ)
    {x : 𝒳} (hnondeg : ∃ s : L x, μ x s s ≠ 0) :
    IsGriffithsSemipositiveAt covL2 x ↔ IsGriffithsSemipositiveAt covL x := by
  obtain ⟨s, hμs⟩ := hnondeg; have hs : s ≠ 0 := fun h0 ↦ hμs (by simp [h0])
  have hsn := sq_pos_of_pos (norm_pos_iff.mpr hs)
  have hμn := sq_pos_of_pos (norm_pos_iff.mpr hμs)
  refine ⟨fun h v u ↦ ?_, fun h v ζ ↦ ?_⟩
  · have hts := griffithsCurvatureForm_tensorSquare_eq hL hL2 hsym hcompat hs hμs v
    rw [(oneDimRatio_smul (hL x) hs u).symm, griffithsCurvatureForm_complex_smul_right covL hcxL]
    exact mul_nonneg (sq_nonneg _) (by nlinarith [h v (μ x s s), hts])
  · have hts := griffithsCurvatureForm_tensorSquare_eq hL hL2 hsym hcompat hs hμs v
    rw [(oneDimRatio_smul (hL2 x) hμs ζ).symm,
      griffithsCurvatureForm_complex_smul_right covL2 hcxL2]
    exact mul_nonneg (sq_nonneg _) (by nlinarith [h v s, hts])

/-- Pointwise strict Griffiths positivity of `L²` at `x` is equivalent to that of `L` at `x`. -/
theorem isGriffithsPositiveAt_tensorSquare_iff (hL : ∀ x : 𝒳, Module.finrank ℂ (L x) = 1)
    (hL2 : ∀ x : 𝒳, Module.finrank ℂ (L2 x) = 1) (hcxL : covL.IsComplexConnection)
    (hcxL2 : covL2.IsComplexConnection) (hsym : IsSymmetricBundleBilin μ)
    (hcompat : HasCurvatureBilinearCompatibility covL covL2 μ)
    {x : 𝒳} (hnondeg : ∃ s : L x, μ x s s ≠ 0) :
    IsGriffithsPositiveAt covL2 x ↔ IsGriffithsPositiveAt covL x := by
  obtain ⟨s, hμs⟩ := hnondeg; have hs : s ≠ 0 := fun h0 ↦ hμs (by simp [h0])
  have hsn := sq_pos_of_pos (norm_pos_iff.mpr hs)
  have hμn := sq_pos_of_pos (norm_pos_iff.mpr hμs)
  refine ⟨fun h v u hv hu ↦ ?_, fun h v ζ hv hζ ↦ ?_⟩
  · let a := oneDimRatio (hL x) s u; have hueq : u = a • s := (oneDimRatio_smul (hL x) hs u).symm
    have ha : a ≠ 0 := fun h0 ↦ hu (by rw [hueq, h0, zero_smul])
    have hts := griffithsCurvatureForm_tensorSquare_eq hL hL2 hsym hcompat hs hμs v
    rw [hueq, griffithsCurvatureForm_complex_smul_right covL hcxL x v a s]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr ha)) (by nlinarith [h v (μ x s s) hv hμs, hts])
  · let a := oneDimRatio (hL2 x) (μ x s s) ζ
    have hζeq : ζ = a • μ x s s := (oneDimRatio_smul (hL2 x) hμs ζ).symm
    have ha : a ≠ 0 := fun h0 ↦ hζ (by rw [hζeq, h0, zero_smul])
    have hts := griffithsCurvatureForm_tensorSquare_eq hL hL2 hsym hcompat hs hμs v
    rw [hζeq, griffithsCurvatureForm_complex_smul_right covL2 hcxL2 x v a (μ x s s)]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr ha)) (by nlinarith [h v s hv hs, hts])

/-- Griffiths semipositivity on `S ⊆ 𝒳` is equivalent for `L²` and `L`. -/
theorem isGriffithsSemipositiveOn_tensorSquare_iff (hL : ∀ x : 𝒳, Module.finrank ℂ (L x) = 1)
    (hL2 : ∀ x : 𝒳, Module.finrank ℂ (L2 x) = 1) (hcxL : covL.IsComplexConnection)
    (hcxL2 : covL2.IsComplexConnection) (hsym : IsSymmetricBundleBilin μ)
    (hcompat : HasCurvatureBilinearCompatibility covL covL2 μ)
    {S : Set 𝒳} (hnondeg : ∀ x ∈ S, ∃ s : L x, μ x s s ≠ 0) :
    IsGriffithsSemipositiveOn covL2 S ↔ IsGriffithsSemipositiveOn covL S :=
  ⟨fun h x hx ↦ (isGriffithsSemipositiveAt_tensorSquare_iff hL hL2 hcxL hcxL2 hsym hcompat
      (hnondeg x hx)).mp (h x hx),
    fun h x hx ↦ (isGriffithsSemipositiveAt_tensorSquare_iff hL hL2 hcxL hcxL2 hsym hcompat
      (hnondeg x hx)).mpr (h x hx)⟩
end TensorSquare

/-! ### Part 4: Compact-Fiber Integral & Horizontal-Slice Curvature Positivity Transfer -/

section DirectImagePositivityTransfer
variable {EX FM 𝒳 : Type*} [NormedAddCommGroup EX] [NormedSpace ℂ EX]
  [FiniteDimensional ℂ EX] [TopologicalSpace 𝒳] [ChartedSpace EX 𝒳] [T2Space 𝒳]
  [IsManifold 𝓘(ℂ, EX) ∞ 𝒳] [NormedAddCommGroup FM] [NormedSpace ℝ FM]
  [FiniteDimensional ℝ FM] {M : 𝒳 → Type*} [TopologicalSpace (TotalSpace FM M)]
  [∀ x, NormedAddCommGroup (M x)] [∀ x, InnerProductSpace ℂ (M x)] [FiberBundle FM M]
  [VectorBundle ℝ FM M] [ContMDiffVectorBundle ∞ FM M 𝓘(ℝ, EX)] {EB FF B : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℂ EB] [FiniteDimensional ℂ EB] [TopologicalSpace B]
  [ChartedSpace EB B] [T2Space B] [IsManifold 𝓘(ℂ, EB) ∞ B] [NormedAddCommGroup FF]
  [NormedSpace ℝ FF] [FiniteDimensional ℝ FF] {F : B → Type*}
  [TopologicalSpace (TotalSpace FF F)] [∀ t, NormedAddCommGroup (F t)]
  [∀ t, InnerProductSpace ℂ (F t)] [FiberBundle FF F] [VectorBundle ℝ FF F]
  [ContMDiffVectorBundle ∞ FF F 𝓘(ℝ, EB)] {covM : CovariantDerivative 𝓘(ℝ, EX) FM M}
  [ContMDiffCovariantDerivative covM ∞] {covF : CovariantDerivative 𝓘(ℝ, EB) FF F}
  [ContMDiffCovariantDerivative covF ∞]
/-- **Fiber-integral Griffiths semipositivity transfer** via `integralTopForm_nonneg`. -/
theorem isGriffithsSemipositiveAt_of_integralTopForm_le {t : B} {EY HY Y : Type*}
    [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY] [TopologicalSpace HY]
    {I : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold I 1 Y]
    {k : ℕ} [NeZero k] (o : Manifold.Orientation I Y (Fin k)) (ι : Y → 𝒳)
    (dι : ∀ y : Y, TangentSpace 𝓘(ℝ, EB) t → TangentSpace 𝓘(ℝ, EX) (ι y))
    (s : ∀ y : Y, M (ι y)) (μVol : RoughForm I Y ℝ k)
    (κForm : TangentSpace 𝓘(ℝ, EB) t → RoughForm I Y ℝ k) {a : ℝ} (ha : 0 < a)
    (hμ : ∀ y (c : Module.Basis (Fin k) ℝ (TangentSpace I y)),
      c.orientation = o.orientationAt y → 0 ≤ μVol y c)
    (hκ : ∀ v y (c : Module.Basis (Fin k) ℝ (TangentSpace I y)),
      c.orientation = o.orientationAt y →
        griffithsCurvatureForm covM (ι y) (dι y v) (s y) * μVol y c ≤ κForm v y c)
    (hF : ∀ (v : TangentSpace 𝓘(ℝ, EB) t) (ζ : F t),
      ‖ζ‖ ^ 2 * integralTopForm o (κForm v) ≤ a * griffithsCurvatureForm covF t v ζ)
    (hM : ∀ y : Y, IsGriffithsSemipositiveAt covM (ι y)) :
    IsGriffithsSemipositiveAt covF t := fun v ζ ↦ by
  have hint := integralTopForm_nonneg o fun y c hc ↦
    (mul_nonneg (hM y (dι y v) (s y)) (hμ y c hc)).trans (hκ v y c hc)
  nlinarith [hF v ζ, mul_nonneg (sq_nonneg ‖ζ‖) hint]

/-- **Compact-fiber `integralTopForm` strict Griffiths positivity transfer** via
`integralTopForm_pos`. -/
theorem isGriffithsPositiveAt_of_integralTopForm_le {t : B} {EY HY Y : Type*}
    [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY] [TopologicalSpace HY]
    {I : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold I 1 Y]
    [CompactSpace Y] {k : ℕ} [NeZero k] (o : Manifold.Orientation I Y (Fin k)) (ι : Y → 𝒳)
    (dι : ∀ y : Y, TangentSpace 𝓘(ℝ, EB) t → TangentSpace 𝓘(ℝ, EX) (ι y))
    (hdι : ∀ (y : Y) (v : TangentSpace 𝓘(ℝ, EB) t), v ≠ 0 → dι y v ≠ 0)
    (s : ∀ y : Y, M (ι y)) (μVol : RoughForm I Y ℝ k)
    (κForm : TangentSpace 𝓘(ℝ, EB) t → SmoothForm I Y ℝ k) {a : ℝ} (ha : 0 < a)
    (hμ : ∀ y (c : Module.Basis (Fin k) ℝ (TangentSpace I y)),
      c.orientation = o.orientationAt y → 0 ≤ μVol y c)
    (hpos₀ : ∃ y₀ : Y, s y₀ ≠ 0 ∧
      ∃ c₀ : Module.Basis (Fin k) ℝ (TangentSpace I y₀),
        c₀.orientation = o.orientationAt y₀ ∧ 0 < μVol y₀ c₀)
    (hκ : ∀ v y (c : Module.Basis (Fin k) ℝ (TangentSpace I y)),
      c.orientation = o.orientationAt y →
        griffithsCurvatureForm covM (ι y) (dι y v) (s y) * μVol y c ≤ (κForm v).1 y c)
    (hF : ∀ (v : TangentSpace 𝓘(ℝ, EB) t) (ζ : F t),
      ‖ζ‖ ^ 2 * integralTopForm o (κForm v).1 ≤ a * griffithsCurvatureForm covF t v ζ)
    (hM : ∀ y : Y, IsGriffithsPositiveAt covM (ι y)) :
    IsGriffithsPositiveAt covF t := fun v ζ hv hζ ↦ by
  obtain ⟨y₀, hs₀, c₀, hc₀, hμ₀⟩ := hpos₀
  have h0 : 0 < griffithsCurvatureForm covM (ι y₀) (dι y₀ v) (s y₀) * μVol y₀ c₀ :=
    mul_pos (hM y₀ (dι y₀ v) (s y₀) (hdι y₀ v hv) hs₀) hμ₀
  have hint := integralTopForm_pos o ((κForm v).isSmoothForm.of_le (by simp))
    (IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _) (subset_univ _))
    (fun y c hc ↦ (mul_nonneg ((IsGriffithsPositiveAt.isGriffithsSemipositiveAt covM (hM y))
      (dι y v) (s y)) (hμ y c hc)).trans (hκ v y c hc))
    ⟨y₀, c₀, hc₀, h0.trans_le (hκ v y₀ c₀ hc₀)⟩
  nlinarith [hF v ζ, mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hζ)) hint]

/-- **Horizontal-slice Griffiths semipositivity transfer** along `ι : B → 𝒳`. -/
theorem isGriffithsSemipositiveOn_of_section_lower_bound (ι : B → 𝒳)
    (dι : ∀ t : B, TangentSpace 𝓘(ℝ, EB) t → TangentSpace 𝓘(ℝ, EX) (ι t))
    (s₀ : ∀ t : B, M (ι t)) (hs₀ : ∀ t : B, s₀ t ≠ 0) {a : ℝ} (ha : 0 < a)
    (hbound : ∀ (t : B) (v : TangentSpace 𝓘(ℝ, EB) t) (ζ : F t),
      a * ‖ζ‖ ^ 2 * griffithsCurvatureForm covM (ι t) (dι t v) (s₀ t) ≤
        ‖s₀ t‖ ^ 2 * griffithsCurvatureForm covF t v ζ)
    (hM : IsGriffithsSemipositiveOn covM Set.univ) :
    IsGriffithsSemipositiveOn covF Set.univ := fun t _ v ζ ↦ by
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (hs₀ t)), hbound t v ζ,
    mul_nonneg (mul_nonneg ha.le (sq_nonneg ‖ζ‖)) (hM (ι t) (mem_univ _) (dι t v) (s₀ t))]

/-- **Horizontal-slice strict Griffiths positivity transfer** at a base point `t : B`. -/
theorem isGriffithsPositiveAt_of_section_lower_bound {t : B} (ι : B → 𝒳)
    (dι : TangentSpace 𝓘(ℝ, EB) t → TangentSpace 𝓘(ℝ, EX) (ι t))
    (hdι : ∀ v : TangentSpace 𝓘(ℝ, EB) t, v ≠ 0 → dι v ≠ 0)
    (s₀ : M (ι t)) (hs₀ : s₀ ≠ 0) {a : ℝ} (ha : 0 < a)
    (hbound : ∀ (v : TangentSpace 𝓘(ℝ, EB) t) (ζ : F t),
      a * ‖ζ‖ ^ 2 * griffithsCurvatureForm covM (ι t) (dι v) s₀ ≤
        ‖s₀‖ ^ 2 * griffithsCurvatureForm covF t v ζ)
    (hM : IsGriffithsPositiveAt covM (ι t)) :
    IsGriffithsPositiveAt covF t := fun v ζ hv hζ ↦ by
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hs₀), hbound v ζ,
    mul_pos (mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hζ))) (hM (dι v) s₀ (hdι v hv) hs₀)]
end DirectImagePositivityTransfer

/-! ### Part 5: Gaussian-Weighted Hermitian Line Bundles on `ℂ` & Sharpness Witnesses -/

/-- The trivial holomorphic line bundle over `ℂ` with Gaussian Hermitian fiber metric
`h_c(z)(u, v) = exp (-c * |z|²) * conj u * v`. -/
@[ext] structure ExpWeightedLine (c : ℝ) (z : ℂ) where
  /-- Underlying complex coordinate of a fiber element. -/
  val : ℂ

namespace ExpWeightedLine
instance instAddCommGroup (c : ℝ) (z : ℂ) : AddCommGroup (ExpWeightedLine c z) where
  add u v := ⟨u.1 + v.1⟩; zero := ⟨0⟩; neg u := ⟨-u.1⟩; sub u v := ⟨u.1 - v.1⟩
  nsmul n u := ⟨n • u.1⟩; zsmul n u := ⟨n • u.1⟩
  add_assoc _ _ _ := ExpWeightedLine.ext (add_assoc _ _ _)
  zero_add _ := ExpWeightedLine.ext (zero_add _); add_zero _ := ExpWeightedLine.ext (add_zero _)
  add_comm _ _ := ExpWeightedLine.ext (add_comm _ _)
  neg_add_cancel _ := ExpWeightedLine.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ExpWeightedLine.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ExpWeightedLine.ext (zero_nsmul _)
  nsmul_succ _ _ := ExpWeightedLine.ext (succ_nsmul _ _)
  zsmul_zero' _ := ExpWeightedLine.ext (zero_zsmul _)
  zsmul_succ' _ _ := ExpWeightedLine.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ExpWeightedLine.ext (SubNegMonoid.zsmul_neg' _ _)

instance instModuleComplex (c : ℝ) (z : ℂ) : Module ℂ (ExpWeightedLine c z) where
  smul a u := ⟨a * u.1⟩; one_smul _ := ExpWeightedLine.ext (one_mul _)
  mul_smul _ _ _ := ExpWeightedLine.ext (mul_assoc _ _ _)
  smul_zero _ := ExpWeightedLine.ext (mul_zero _)
  smul_add _ _ _ := ExpWeightedLine.ext (mul_add _ _ _)
  add_smul _ _ _ := ExpWeightedLine.ext (add_mul _ _ _)
  zero_smul _ := ExpWeightedLine.ext (zero_mul _)

instance instModuleReal (c : ℝ) (z : ℂ) : Module ℝ (ExpWeightedLine c z) where
  smul r u := ⟨r • u.1⟩; one_smul _ := ExpWeightedLine.ext (one_mul _)
  mul_smul _ _ _ := ExpWeightedLine.ext (mul_smul _ _ _)
  smul_zero _ := ExpWeightedLine.ext (smul_zero _)
  smul_add _ _ _ := ExpWeightedLine.ext (smul_add _ _ _)
  add_smul _ _ _ := ExpWeightedLine.ext (add_smul _ _ _)
  zero_smul u := ExpWeightedLine.ext (zero_smul ℝ u.1)

instance instIsScalarTower (c : ℝ) (z : ℂ) : IsScalarTower ℝ ℂ (ExpWeightedLine c z) :=
  ⟨fun _ _ _ ↦ ExpWeightedLine.ext (by
    change (_ • _) * _ = _ • (_ * _); simp [Complex.real_smul, mul_assoc])⟩

@[simp, grind =] theorem val_zero (c : ℝ) (z : ℂ) : (0 : ExpWeightedLine c z).val = 0 := rfl

@[simp, grind =] theorem val_add (c : ℝ) (z : ℂ) (u v : ExpWeightedLine c z) :
    (u + v).val = u.val + v.val := rfl

@[simp, grind =] theorem val_sub (c : ℝ) (z : ℂ) (u v : ExpWeightedLine c z) :
    (u - v).val = u.val - v.val := rfl

@[simp, grind =] theorem val_smul (c : ℝ) (z a : ℂ) (u : ExpWeightedLine c z) :
    (a • u).val = a * u.val := rfl

@[simp, grind =] theorem val_real_smul (c : ℝ) (z : ℂ) (r : ℝ) (u : ExpWeightedLine c z) :
    (r • u).val = r • u.val := rfl

/-- Hermitian inner product core `h_c(z)(u, v) = exp (-c * |z|²) * conj u * v`. -/
@[instance_reducible]
def instInnerCore (c : ℝ) (z : ℂ) : InnerProductSpace.Core ℂ (ExpWeightedLine c z) where
  inner u v := ((Real.exp (-c * Complex.normSq z) : ℝ) : ℂ) * (conj u.val * v.val)
  conj_inner_symm u v := by
    simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  re_inner_nonneg u := by
    change 0 ≤ (((Real.exp (-c * Complex.normSq z) : ℝ) : ℂ) * (conj u.val * u.val)).re
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  add_left u v w := by change _ * (conj (u.val + v.val) * w.val) = _; rw [map_add]; ring
  smul_left u v a := by change _ * (conj (a * u.val) * v.val) = _; rw [map_mul]; ring
  definite u hu := ExpWeightedLine.ext <| by
    change ((Real.exp (-c * Complex.normSq z) : ℝ) : ℂ) * (conj u.val * u.val) = 0 at hu
    have hx := Complex.ofReal_ne_zero.mpr (Real.exp_pos (-c * Complex.normSq z)).ne'
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hx) with h0 | h0
    · exact (map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mp h0
    · exact h0

instance instNormedAddCommGroup (c : ℝ) (z : ℂ) : NormedAddCommGroup (ExpWeightedLine c z) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := instInnerCore c z)

instance instInnerProductSpace (c : ℝ) (z : ℂ) : InnerProductSpace ℂ (ExpWeightedLine c z) :=
  InnerProductSpace.ofCore (instInnerCore c z).toCore

instance instNormedSpaceReal (c : ℝ) (z : ℂ) : NormedSpace ℝ (ExpWeightedLine c z) :=
  NormedSpace.restrictScalars ℝ ℂ (ExpWeightedLine c z)

@[simp] theorem inner_eq (c : ℝ) (z : ℂ) (u v : ExpWeightedLine c z) :
    ⟪u, v⟫_ℂ = ((Real.exp (-c * Complex.normSq z) : ℝ) : ℂ) * (conj u.val * v.val) := rfl

@[simp] theorem norm_sq_eq (c : ℝ) (z : ℂ) (u : ExpWeightedLine c z) :
    ‖u‖ ^ 2 = Real.exp (-c * Complex.normSq z) * Complex.normSq u.val := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_eq,
    ← Complex.normSq_eq_conj_mul_self]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Fiberwise `ℂ`-linear equivalence `ExpWeightedLine c z ≃ₗ[ℂ] ℂ`. -/
def valLE (c : ℝ) (z : ℂ) : ExpWeightedLine c z ≃ₗ[ℂ] ℂ :=
  { toFun := val, invFun := mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Fiberwise continuous `ℂ`-linear equivalence `ExpWeightedLine c z ≃L[ℂ] ℂ`. -/
def valCLE (c : ℝ) (z : ℂ) : ExpWeightedLine c z ≃L[ℂ] ℂ :=
  LinearEquiv.toContinuousLinearEquivOfBounds (valLE c z)
    (Real.sqrt (Real.exp (c * Complex.normSq z))) (Real.sqrt (Real.exp (-c * Complex.normSq z)))
    (fun u ↦ ((sq_eq_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp <| by
      rw [show valLE c z u = u.val from rfl, mul_pow, Real.sq_sqrt (Real.exp_pos _).le,
        norm_sq_eq, ← mul_assoc, ← Real.exp_add,
        show c * Complex.normSq z + -c * Complex.normSq z = 0 by ring, Real.exp_zero, one_mul,
        Complex.normSq_eq_norm_sq]).le)
    (fun u ↦ ((sq_eq_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp <| by
      rw [show (valLE c z).symm u = ⟨u⟩ from rfl, norm_sq_eq, mul_pow,
        Real.sq_sqrt (Real.exp_pos _).le]
      exact congrArg (Real.exp (-c * Complex.normSq z) * ·) (Complex.normSq_eq_norm_sq u)).le)

@[simp] theorem valCLE_apply (c : ℝ) (z : ℂ) (u : ExpWeightedLine c z) :
    valCLE c z u = u.val := rfl

@[simp] theorem valCLE_symm_apply (c : ℝ) (z u : ℂ) : (valCLE c z).symm u = ⟨u⟩ := rfl

instance instTotalSpaceTop (c : ℝ) : TopologicalSpace (TotalSpace ℂ (ExpWeightedLine c)) :=
  TopologicalSpace.induced
    (fun p : TotalSpace ℂ (ExpWeightedLine c) ↦ (p.1, p.2.val)) inferInstance

/-- Global identity trivialization of `ExpWeightedLine c`. -/
def triv (c : ℝ) : Trivialization ℂ (π ℂ (ExpWeightedLine c)) where
  toFun p := (p.1, p.2.val); invFun p := ⟨p.1, ⟨p.2⟩⟩; source := univ; target := univ
  map_source' _ _ := mem_univ _; map_target' _ _ := mem_univ _; left_inv' _ _ := rfl
  right_inv' _ _ := rfl; open_source := isOpen_univ; open_target := isOpen_univ
  continuousOn_toFun := continuous_induced_dom.continuousOn
  continuousOn_invFun := (continuous_induced_rng
    (f := fun p : TotalSpace ℂ (ExpWeightedLine c) ↦ (p.1, p.2.val))
    (g := fun p : ℂ × ℂ ↦ (⟨p.1, ⟨p.2⟩⟩ : TotalSpace ℂ (ExpWeightedLine c))) |>.mpr
      continuous_id).continuousOn
  baseSet := univ; open_baseSet := isOpen_univ; source_eq := rfl
  target_eq := univ_prod_univ.symm; proj_toFun _ _ := rfl

instance instFiberBundle (c : ℝ) : FiberBundle ℂ (ExpWeightedLine c) where
  totalSpaceMk_isInducing' z := by
    rw [Topology.isInducing_iff]; let topC : TopologicalSpace ℂ := inferInstance
    have h2 : TopologicalSpace.induced (fun u : ℂ ↦ (z, u)) inferInstance = topC := by
      ext s; simp only [isOpen_induced_iff]
      exact ⟨fun ⟨t, ht, hts⟩ ↦ hts ▸ ht.preimage (continuous_const.prodMk continuous_id),
        fun hs ↦ ⟨univ ×ˢ s, isOpen_univ.prod hs, by ext x; simp⟩⟩
    refine (valCLE c z).toHomeomorph.isInducing.eq_induced.trans ?_
    change TopologicalSpace.induced val topC =
      TopologicalSpace.induced (TotalSpace.mk z) (instTotalSpaceTop c)
    rw [← h2, instTotalSpaceTop, induced_compose, induced_compose]; rfl
  trivializationAtlas' := {triv c}; trivializationAt' _ := triv c
  mem_baseSet_trivializationAt' _ := mem_univ _; trivialization_mem_atlas' _ := mem_singleton _

@[simp] theorem trivializationAt_eq_triv (c : ℝ) (z : ℂ) :
    trivializationAt ℂ (ExpWeightedLine c) z = triv c := rfl

@[simp] theorem triv_apply (c : ℝ) (p : TotalSpace ℂ (ExpWeightedLine c)) :
    triv c p = (p.1, p.2.val) := rfl

@[simp] theorem triv_baseSet (c : ℝ) : (triv c).baseSet = univ := rfl

@[simp] theorem triv_symm_apply (c : ℝ) (z u : ℂ) : (triv c).symm z u = ⟨u⟩ :=
  (triv c).symm_apply (mem_univ z) u

instance instTrivLinearReal (c : ℝ) : (triv c).IsLinear ℝ :=
  ⟨fun _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

instance instTrivLinearComplex (c : ℝ) : (triv c).IsLinear ℂ :=
  ⟨fun _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

private theorem coordChangeL_triv (c : ℝ) (R : Type*) [NontriviallyNormedField R]
    [NormedSpace R ℂ] [∀ z, Module R (ExpWeightedLine c z)] [(triv c).IsLinear R] (x v : ℂ) :
    Trivialization.coordChangeL R (triv c) (triv c) x v = v := by
  rw [(triv c).coordChangeL_apply' (triv c) ⟨mem_univ x, mem_univ x⟩ v]; rfl

private theorem vectorBundle_mk (c : ℝ) (R : Type*) [NontriviallyNormedField R]
    [NormedSpace R ℂ] [∀ z, Module R (ExpWeightedLine c z)] [(triv c).IsLinear R] :
    VectorBundle R ℂ (ExpWeightedLine c) :=
  { trivialization_linear' := fun _ he ↦ by
      obtain rfl := mem_singleton_iff.mp he.out; infer_instance
    continuousOn_coordChange' := fun _ _ he he' ↦ by
      obtain rfl := mem_singleton_iff.mp he.out; obtain rfl := mem_singleton_iff.mp he'.out
      exact (continuousOn_const (c := ContinuousLinearMap.id R ℂ)).congr fun x _ ↦
        ContinuousLinearMap.ext (coordChangeL_triv c R x) }

instance instVectorBundleReal (c : ℝ) : VectorBundle ℝ ℂ (ExpWeightedLine c) :=
  vectorBundle_mk c ℝ

instance instVectorBundleComplex (c : ℝ) : VectorBundle ℂ ℂ (ExpWeightedLine c) :=
  vectorBundle_mk c ℂ

private theorem contMDiffVectorBundle_mk (c : ℝ) (R : Type*) [NontriviallyNormedField R]
    [NormedSpace R ℂ] [∀ z, Module R (ExpWeightedLine c z)] [(triv c).IsLinear R]
    [VectorBundle R ℂ (ExpWeightedLine c)] :
    ContMDiffVectorBundle ∞ ℂ (ExpWeightedLine c) 𝓘(R, ℂ) :=
  { contMDiffOn_coordChangeL := fun _ _ he he' ↦ by
      obtain rfl := mem_singleton_iff.mp he.out; obtain rfl := mem_singleton_iff.mp he'.out
      exact (contMDiffOn_const (c := ContinuousLinearMap.id R ℂ)).congr fun x _ ↦
        ContinuousLinearMap.ext (coordChangeL_triv c R x) }

instance instContMDiffVectorBundleReal (c : ℝ) :
    ContMDiffVectorBundle ∞ ℂ (ExpWeightedLine c) 𝓘(ℝ, ℂ) := contMDiffVectorBundle_mk c ℝ

instance instContMDiffVectorBundleComplex (c : ℝ) :
    ContMDiffVectorBundle ∞ ℂ (ExpWeightedLine c) 𝓘(ℂ, ℂ) := contMDiffVectorBundle_mk c ℂ

@[simp] theorem triv_linearMapAt_real (c : ℝ) (z : ℂ) (u : ExpWeightedLine c z) :
    (triv c).linearMapAt ℝ z u = u.val := by rw [(triv c).coe_linearMapAt_of_mem (mem_univ z)]; rfl

@[simp] theorem triv_linearMapAt_complex (c : ℝ) (z : ℂ) (u : ExpWeightedLine c z) :
    (triv c).linearMapAt ℂ z u = u.val := by rw [(triv c).coe_linearMapAt_of_mem (mem_univ z)]; rfl

@[simp] theorem triv_clmAt_real (c : ℝ) (z : ℂ) (u : ExpWeightedLine c z) :
    (triv c).continuousLinearMapAt ℝ z u = u.val := by
  simp [Trivialization.continuousLinearMapAt_apply]

@[simp] theorem triv_symmL_complex (c : ℝ) (z u : ℂ) :
    (triv c).symmL ℂ z u = (⟨u⟩ : ExpWeightedLine c z) := by
  rw [(triv c).symmL_apply (mem_univ z), triv_symm_apply]

/-- `ExpWeightedLine c` is a smooth (`C^∞`) Hermitian line bundle over `ℂ`. -/
instance instIsContMDiffHermitianBundle (c : ℝ) :
    IsContMDiffHermitianBundle 𝓘(ℝ, ℂ) ∞ ℂ (ExpWeightedLine c) := by
  let innerStd : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v : ℂ ↦ conj u * v) (fun _ _ _ ↦ by simp [add_mul])
      (fun _ _ _ ↦ by simp [Complex.real_smul]; ring) (fun _ _ _ ↦ by simp [mul_add])
      (fun _ _ _ ↦ by simp [Complex.real_smul]; ring)) 1 (by simp)
  let h (z : ℂ) : ExpWeightedLine c z →L[ℝ] ExpWeightedLine c z →L[ℝ] ℂ :=
    (((compL ℝ (ExpWeightedLine c z) ℂ ℂ).flip
      ((valCLE c z).toContinuousLinearMap.restrictScalars ℝ)).comp
      (Real.exp (-c * Complex.normSq z) • innerStd)).comp
      ((valCLE c z).toContinuousLinearMap.restrictScalars ℝ)
  have hw : ContDiff ℝ ∞ (fun z : ℂ ↦ Real.exp (-c * Complex.normSq z)) :=
    Real.contDiff_exp.comp (contDiff_const.mul ((Complex.reCLM.contDiff.mul
      Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)))
  refine ⟨⟨h, fun z ↦ ?_, fun z u v ↦ by simp [h, innerStd, Complex.real_smul]⟩⟩
  rw [contMDiffAt_section_iff]
  have hsm : ContDiff ℝ ∞ (fun z : ℂ ↦ Real.exp (-c * Complex.normSq z) • innerStd) :=
    contDiff_clm_apply_iff.mpr fun u ↦ contDiff_clm_apply_iff.mpr fun v ↦ hw.smul contDiff_const
  exact hsm.contMDiff.contMDiffAt.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun w ↦
    ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
      dsimp only; rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂
        (E₁ := ExpWeightedLine c) (E₂ := ExpWeightedLine c) (E₃ := Bundle.Trivial ℂ ℂ)
        (by simp) (by simp) (by simp)]
      simp [h, innerStd, Complex.real_smul]

/-- Every fiber of `ExpWeightedLine c` has complex dimension `1`. -/
theorem finrank_eq_one (c : ℝ) (z : ℂ) : Module.finrank ℂ (ExpWeightedLine c z) = 1 :=
  (valLE c z).finrank_eq.trans (Module.finrank_self ℂ)

/-- Flat reference connection `d` on `ExpWeightedLine c`. -/
def flatCov (c : ℝ) : CovariantDerivative 𝓘(ℝ, ℂ) ℂ (ExpWeightedLine c) where
  toFun σ z := ((valCLE c z).symm.toContinuousLinearMap.restrictScalars ℝ).comp
    (mvfderiv 𝓘(ℝ, ℂ) (fun y : ℂ ↦ (σ y).val) z)
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hτ _ ↦ by
        simp only [mdifferentiableAt_section, trivializationAt_eq_triv, triv_apply] at hσ hτ
        ext v; exact DFunLike.congr_fun (mvfderiv_add hσ hτ) v
      leibniz := fun hσ hf _ ↦ by
        simp only [mdifferentiableAt_section, trivializationAt_eq_triv, triv_apply] at hσ
        ext v; exact DFunLike.congr_fun (mvfderiv_smul hf hσ) v }

instance instContMDiffFlatCov (c : ℝ) : ContMDiffCovariantDerivative (flatCov c) ∞ where
  contMDiff.contMDiff {σ} hσ := by
    rw [contMDiffOn_univ] at hσ ⊢
    have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (∞ + 1) (fun y : ℂ ↦ (σ y).val) :=
      fun z ↦ by simpa only [contMDiffAt_section_iff, trivializationAt_eq_triv,
        triv_apply] using hσ z
    intro z; rw [contMDiffAt_hom_bundle]; refine ⟨contMDiffAt_id, ?_⟩
    have hm := hf.contMDiff_totalSpaceMk_mvfderiv z; rw [contMDiffAt_hom_bundle] at hm
    exact hm.2.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun w ↦
      ContinuousLinearMap.ext fun v ↦ by
        simp only [inCoordinates, trivializationAt_eq_triv, TangentBundle.symmL_model_space,
          comp_apply, triv_clmAt_real, Trivial.fiberBundle_trivializationAt',
          Trivial.continuousLinearMapAt_trivialization, id_apply, flatCov]; rfl

/-- The `(1, 0)` Chern connection `1`-form `θ_z(ξ)(v) = (-c * conj z * v) * ξ`. -/
def connForm (c : ℝ) (z : ℂ) :
    ExpWeightedLine c z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ExpWeightedLine c z :=
  let core : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (ξ v : ℂ) ↦ (-(c : ℂ) * conj z * v) * ξ)
      (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp [Complex.real_smul]; ring)
      (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp [Complex.real_smul]; ring))
    ‖-(c : ℂ) * conj z‖
    (fun _ _ ↦ by simp [LinearMap.mk₂_apply, mul_comm, mul_left_comm, mul_assoc])
  (((compL ℝ (TangentSpace 𝓘(ℝ, ℂ) z) ℂ (ExpWeightedLine c z))
    ((valCLE c z).symm.toContinuousLinearMap.restrictScalars ℝ)).comp
    (core.flip.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap).flip).comp
    ((valCLE c z).toContinuousLinearMap.restrictScalars ℝ)

@[simp] theorem val_connForm_apply (c : ℝ) (z : ℂ) (ξ : ExpWeightedLine c z)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) : (connForm c z ξ v).val =
      (-(c : ℂ) * conj z * NormedSpace.fromTangentSpace (𝕜 := ℝ) z v) * ξ.val := by
  simp [connForm, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]

/-- **Chern connection `D = d - c · conj z · dz` of `ExpWeightedLine c`.** -/
def gaussianChernCov (c : ℝ) : CovariantDerivative 𝓘(ℝ, ℂ) ℂ (ExpWeightedLine c) :=
  (flatCov c).addOneForm (connForm c)

/-- Definitional formula for `ExpWeightedLine.gaussianChernCov`. -/
theorem gaussianChernCov_def (c : ℝ) :
    gaussianChernCov c = (flatCov c).addOneForm (connForm c) := rfl

@[simp, grind =] theorem gaussianChernCov_apply (c : ℝ) (σ : ∀ z : ℂ, ExpWeightedLine c z)
    (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) : (gaussianChernCov c σ z v).val =
      mvfderiv 𝓘(ℝ, ℂ) (fun y : ℂ ↦ (σ y).val) z v +
        (-(c : ℂ) * conj z * NormedSpace.fromTangentSpace (𝕜 := ℝ) z v) * (σ z).val := by
  simp [gaussianChernCov, flatCov]

instance instContMDiffGaussianChernCov (c : ℝ) :
    ContMDiffCovariantDerivative (gaussianChernCov c) ∞ := by
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩; rw [contMDiffOn_univ] at hσ ⊢
  have hσf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : ℂ ↦ (σ y).val) :=
    fun z ↦ by simpa only [contMDiffAt_section_iff, trivializationAt_eq_triv, triv_apply] using
      (hσ.of_le (m := ∞) (by simp)) z
  have hflat :=
    contMDiffOn_univ.mp <| (instContMDiffFlatCov c).contMDiff.contMDiff hσ.contMDiffOn
  let θL (w : ℂ) : ℂ →L[ℝ] ℂ :=
    (lsmul ℂ ℂ (-(c : ℂ) * conj w * (σ w).val)).restrictScalars ℝ
  have hL : ContDiff ℝ ∞ θL := contDiff_clm_apply_iff.mpr fun v ↦ by
    have heq : (fun z : ℂ ↦ θL z v) =
        fun z : ℂ ↦ (-(c : ℂ) * v) * (conj z * (σ z).val) :=
      funext fun z ↦ by change (-(c : ℂ) * conj z * (σ z).val) * v = _; ring
    exact heq ▸ contDiff_const.mul (Complex.conjCLE.contDiff.mul (contMDiff_iff_contDiff.mp hσf))
  exact hflat.add_section fun z ↦ (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id,
    hL.contMDiff.contMDiffAt.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun w ↦
      ContinuousLinearMap.ext fun v ↦ by
        simp only [inCoordinates, trivializationAt_eq_triv, TangentBundle.symmL_model_space,
          comp_apply, triv_clmAt_real, θL, coe_restrictScalars', lsmul_apply, smul_eq_mul]
        change (connForm c w (σ w) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)).val = _
        rw [val_connForm_apply, ContinuousLinearEquiv.apply_symm_apply]; ring⟩

private lemma fromTangentSpace_J (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    NormedSpace.fromTangentSpace z (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v) =
      Complex.I * NormedSpace.fromTangentSpace z v :=
  (NormedSpace.fromTangentSpace_apply z _).trans
    ((SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) (M := ℂ) z v).trans
      (smul_eq_mul Complex.I (NormedSpace.fromTangentSpace z v)))

/-- `gaussianChernCov c` is the Chern connection of `ExpWeightedLine c`. -/
theorem isChernConnection_gaussianChernCov (c : ℝ) :
    (gaussianChernCov c).IsChernConnection (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ)
      (holomorphicDbar ℂ ℂ (ExpWeightedLine c)) := by
  rw [isChernConnection_iff, isComplexConnection_iff, isHermitianCompatible_iff]
  refine ⟨fun {σ z} hσ ↦ ?_, fun {z σ τ} hσ hτ v ↦ ?_, fun {σ z} _ ↦ ?_⟩
  · simp only [mdifferentiableAt_section, trivializationAt_eq_triv, triv_apply] at hσ
    ext v; simp only [_root_.smul_apply, val_smul, gaussianChernCov_apply, Pi.smul_apply]
    have hI := ((lsmul ℂ ℂ Complex.I).restrictScalars ℝ).mvfderiv_comp_apply hσ v
    change mvfderiv 𝓘(ℝ, ℂ) (fun y : ℂ ↦ Complex.I * (σ y).val) z v =
      Complex.I * mvfderiv 𝓘(ℝ, ℂ) (fun y : ℂ ↦ (σ y).val) z v at hI; rw [hI]; ring
  · simp only [mdifferentiableAt_section, trivializationAt_eq_triv, triv_apply] at hσ hτ
    let vc : ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) z v
    have hns : HasFDerivAt (fun y : ℂ ↦ -c * Complex.normSq y)
        ((-c) • ((z.re • Complex.reCLM + z.re • Complex.reCLM) +
          (z.im • Complex.imCLM + z.im • Complex.imCLM))) z :=
      ((((Complex.reCLM.hasFDerivAt (x := z)).mul (Complex.reCLM.hasFDerivAt (x := z))).add
        ((Complex.imCLM.hasFDerivAt (x := z)).mul
          (Complex.imCLM.hasFDerivAt (x := z)))).const_mul (-c)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [Complex.normSq_apply])
    have hexp := Complex.ofRealCLM.hasFDerivAt.comp z hns.exp
    have hconj := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
      ((mdifferentiableAt_iff_differentiableAt (x := z)).mp hσ).hasFDerivAt
    have hprod : HasFDerivAt (fun y : ℂ ↦
        ((Real.exp (-c * Complex.normSq y) : ℝ) : ℂ) * (conj (σ y).val * (τ y).val)) _ z :=
      hexp.mul (hconj.mul ((mdifferentiableAt_iff_differentiableAt (x := z)).mp hτ).hasFDerivAt)
    have hmv (f : ℂ → ℂ) : mvfderiv 𝓘(ℝ, ℂ) f z v = fderiv ℝ f z vc := by
      rw [mvfderiv_eq_fderiv, comp_apply]; rfl
    have hinner : (fun y : ℂ ↦ inner ℂ (σ y) (τ y)) = fun y ↦
        ((Real.exp (-c * Complex.normSq y) : ℝ) : ℂ) * (conj (σ y).val * (τ y).val) :=
      funext fun y ↦ inner_eq c y (σ y) (τ y)
    rw [hinner, hmv, hprod.fderiv, inner_eq, inner_eq, gaussianChernCov_apply,
      gaussianChernCov_apply, hmv (fun y ↦ (σ y).val), hmv (fun y ↦ (τ y).val),
      show NormedSpace.fromTangentSpace (𝕜 := ℝ) z v = vc from rfl]
    have hc_apply (w : ℂ) : (Complex.conjCLE : ℂ →L[ℝ] ℂ) w = conj w := rfl
    simp only [_root_.add_apply, _root_.smul_apply, comp_apply, Function.comp_apply,
      Complex.ofRealCLM_apply,
      hc_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, map_add, map_mul,
      map_neg, Complex.conj_ofReal, Complex.conj_conj, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_add]
    have h2 : (z.re : ℂ) * vc.re + (z.re : ℂ) * vc.re +
        ((z.im : ℂ) * vc.im + (z.im : ℂ) * vc.im) = z * conj vc + conj z * vc := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
    linear_combination ((Real.exp (-c * Complex.normSq z) : ℝ) : ℂ) *
      (-(c : ℂ)) * (conj (σ z).val * (τ z).val) * h2
  · ext v; let vc : ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) z v
    simp only [SmoothAlmostComplexStructure.zeroOnePart_apply, holomorphicDbar_apply,
      val_real_smul, val_add, val_smul, gaussianChernCov_apply, fromTangentSpace_J z v,
      show NormedSpace.fromTangentSpace (𝕜 := ℝ) z v = vc from rfl,
      trivializationAt_eq_triv, triv_symmL_complex, triv_apply]
    congr 1; linear_combination (-(c : ℂ) * conj z * vc * (σ z).val) * Complex.I_mul_I

/-- Exact curvature tensor formula for `gaussianChernCov c` on `ExpWeightedLine c`. -/
theorem curvatureTensor_gaussianChernCov (c : ℝ) (z : ℂ) (u w : TangentSpace 𝓘(ℝ, ℂ) z)
    (ξ : ExpWeightedLine c z) : ((gaussianChernCov c).curvatureTensor z u w ξ).val =
      (((-2 * c * ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z u).re *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z w).im -
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z w).re *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u).im) : ℝ) : ℂ) *
        Complex.I) * ξ.val := by
  let uc : ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) z u
  let wc : ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) z w
  let mkVF (a : ℂ) : ∀ y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y :=
    fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm a
  let X := mkVF uc; let Y := mkVF wc
  let σ : ∀ y : ℂ, ExpWeightedLine c y := fun _ ↦ ⟨ξ.val⟩
  have hvf (a : ℂ) : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun y ↦ TotalSpace.mk' ℂ y (mkVF a y)) := fun _ ↦ by
    rw [contMDiffAt_section_iff]
    exact (contMDiffAt_const (c := a)).congr_of_eventuallyEq <| Filter.Eventually.of_forall
      fun y ↦ by dsimp only [mkVF]; rw [trivializationAt_model_space_apply]; rfl
  have hσ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun y ↦ TotalSpace.mk' ℂ y (σ y)) := fun _ ↦ by
    simpa only [contMDiffAt_section_iff, trivializationAt_eq_triv, triv_apply] using
      contMDiffAt_const (c := ξ.val)
  have hflat0 (Z : ∀ y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y) (y : ℂ) :
      flatCov c σ y (Z y) = 0 := by
    ext; change mvfderiv 𝓘(ℝ, ℂ) (fun _ : ℂ ↦ ξ.val) y (Z y) = 0; simp [mvfderiv_const]
  have hflat_curv : (flatCov c).curvatureOperator X Y σ z = 0 := by
    rw [curvatureOperator_apply]; simp only [hflat0 Y, hflat0 X, hflat0 _]
    ext; change mvfderiv 𝓘(ℝ, ℂ) (fun _ : ℂ ↦ (0 : ℂ)) z (X z) -
      mvfderiv 𝓘(ℝ, ℂ) (fun _ : ℂ ↦ (0 : ℂ)) z (Y z) - 0 = 0; simp [mvfderiv_const]
  have ht0 (Z : ∀ y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y) :
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (fun y : ℂ ↦ TotalSpace.mk' ℂ y (flatCov c σ y (Z y))) z := by
    simpa only [mdifferentiableAt_section, trivializationAt_eq_triv, triv_apply, hflat0 Z,
      val_zero] using mdifferentiableAt_const (c := (0 : ℂ))
  let k (a : ℂ) : ℂ := -(c : ℂ) * a * ξ.val
  have hA_eq (a : ℂ) : (fun y : ℂ ↦ (connForm c y (σ y) (mkVF a y)).val) =
      fun y : ℂ ↦ k a * conj y := funext fun y ↦ by
    simp only [val_connForm_apply, mkVF, ContinuousLinearEquiv.apply_symm_apply, σ, k]; ring
  have hdA (a : ℂ) : HasFDerivAt (fun y : ℂ ↦ k a * conj y)
      (((lsmul ℂ ℂ (k a)).restrictScalars ℝ).comp Complex.conjCLE.toContinuousLinearMap) z :=
    (((lsmul ℂ ℂ (k a)).restrictScalars ℝ).hasFDerivAt.comp
      z Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hA_d (a : ℂ) : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun y : ℂ ↦ TotalSpace.mk' ℂ y (connForm c y (σ y) (mkVF a y))) z := by
    simpa only [mdifferentiableAt_section, trivializationAt_eq_triv, triv_apply, hA_eq a] using
      (hdA a).differentiableAt.mdifferentiableAt
  have hd (a b : ℂ) : mvfderiv 𝓘(ℝ, ℂ) (fun y ↦ (connForm c y (σ y) (mkVF a y)).val) z
      (mkVF b z) = k a * conj b := by
    rw [hA_eq a, mvfderiv_eq_fderiv, comp_apply, (hdA a).fderiv]; simp [mkVF]
  rw [show ξ = σ z from rfl,
    ← (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm_apply_apply u,
    ← (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm_apply_apply w,
    show (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm uc = X z from rfl,
    show (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm wc = Y z from rfl,
    (gaussianChernCov c).curvatureTensor_apply z (hvf uc) (hvf wc) hσ, gaussianChernCov,
    curvatureOperator_addOneForm (flatCov c) (connForm c) (ht0 X) (ht0 Y) (hA_d uc) (hA_d wc),
    hflat_curv, zero_add, show VectorField.mlieBracket 𝓘(ℝ, ℂ) X Y z = 0 from
      mlieBracket_const_model_space uc wc z, _root_.map_zero, hflat0 Y z, hflat0 X z,
    _root_.map_zero]
  have hd1 : (flatCov c (fun y ↦ connForm c y (σ y) (Y y)) z (X z)).val = k wc * conj uc :=
    hd wc uc
  have hd2 : (flatCov c (fun y ↦ connForm c y (σ y) (X y)) z (Y z)).val = k uc * conj wc :=
    hd uc wc
  simp only [val_add, val_sub, sub_zero, hd1, hd2, val_connForm_apply, X, Y, mkVF,
    ContinuousLinearEquiv.apply_symm_apply, σ, k]
  have hconj : conj uc * wc - conj wc * uc =
      (2 : ℂ) * (uc.re * wc.im - wc.re * uc.im) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  push_cast; linear_combination (-(c : ℂ) * ξ.val) * hconj

private theorem I_smul_curvatureTensor_gaussianChernCov (c : ℝ) (z : ℂ)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) (ξ : ExpWeightedLine c z) :
    Complex.I • (gaussianChernCov c).curvatureTensor z v
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v) ξ =
      ((2 * c * Complex.normSq
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v) : ℝ) : ℂ) • ξ :=
  ExpWeightedLine.ext <| by
    let vc : ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) z v
    have hdet : vc.re * (Complex.I * vc).im - (Complex.I * vc).re * vc.im = Complex.normSq vc := by
      simp [Complex.normSq_apply]
    simp only [val_smul, curvatureTensor_gaussianChernCov, fromTangentSpace_J z v,
      show NormedSpace.fromTangentSpace (𝕜 := ℝ) z v = vc from rfl, hdet,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    linear_combination (-2 * (c : ℂ) * (Complex.normSq vc : ℂ) * ξ.val) * Complex.I_mul_I

/-- Exact Griffiths curvature formula `2 * c * |v|² * ‖ξ‖²` for `gaussianChernCov c`. -/
theorem griffithsCurvatureForm_gaussianChernCov (c : ℝ) (z : ℂ)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) (ξ : ExpWeightedLine c z) :
    griffithsCurvatureForm (gaussianChernCov c) z v ξ =
      2 * c * Complex.normSq (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v) * ‖ξ‖ ^ 2 := by
  rw [griffithsCurvatureForm_def, I_smul_curvatureTensor_gaussianChernCov, inner_smul_left,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.conj_ofReal]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- `gaussianChernCov c` is strictly Griffiths positive at `z` iff `0 < c`. -/
theorem isGriffithsPositiveAt_gaussianChernCov_iff (c : ℝ) (z : ℂ) :
    IsGriffithsPositiveAt (gaussianChernCov c) z ↔ 0 < c := by
  refine ⟨fun h ↦ ?_, fun hc v ξ hv hξ ↦ ?_⟩
  · let v₁ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm 1
    have h1 := h v₁ ⟨1⟩ (fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
        (by simpa [v₁] using congrArg (NormedSpace.fromTangentSpace z) h0))
      (fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (congrArg val h0))
    rw [griffithsCurvatureForm_gaussianChernCov, ContinuousLinearEquiv.apply_symm_apply,
      Complex.normSq_one, norm_sq_eq, Complex.normSq_one, mul_one, mul_one] at h1
    nlinarith [Real.exp_pos (-c * Complex.normSq z)]
  · rw [griffithsCurvatureForm_gaussianChernCov]
    exact mul_pos (mul_pos (mul_pos two_pos hc) (Complex.normSq_pos.mpr fun h0 ↦
      hv ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).map_eq_zero_iff.mp h0)))
      (sq_pos_of_pos (norm_pos_iff.mpr hξ))

/-- `gaussianChernCov c` is Griffiths semipositive at `z` iff `0 ≤ c`. -/
theorem isGriffithsSemipositiveAt_gaussianChernCov_iff (c : ℝ) (z : ℂ) :
    IsGriffithsSemipositiveAt (gaussianChernCov c) z ↔ 0 ≤ c := by
  refine ⟨fun h ↦ ?_, fun hc v ξ ↦ ?_⟩
  · have h1 := h ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm 1) ⟨1⟩
    rw [griffithsCurvatureForm_gaussianChernCov, ContinuousLinearEquiv.apply_symm_apply,
      Complex.normSq_one, norm_sq_eq, Complex.normSq_one, mul_one, mul_one] at h1
    nlinarith [Real.exp_pos (-c * Complex.normSq z)]
  · rw [griffithsCurvatureForm_gaussianChernCov]
    exact mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hc) (Complex.normSq_nonneg _))
      (sq_nonneg _)

/-- Canonical symmetric multiplication pairing `A(u, v) = u * v` on `ExpWeightedLine`. -/
def mulPairing (c₁ c₂ : ℝ) (z : ℂ) :
    ExpWeightedLine c₁ z →L[ℂ] ExpWeightedLine c₁ z →L[ℂ] ExpWeightedLine c₂ z :=
  (((compL ℂ (ExpWeightedLine c₁ z) ℂ (ExpWeightedLine c₂ z))
    (valCLE c₂ z).symm.toContinuousLinearMap).comp
    ((compL ℂ (ExpWeightedLine c₁ z) ℂ ℂ).flip (valCLE c₁ z).toContinuousLinearMap |>.comp
      (ContinuousLinearMap.mul ℂ ℂ))).comp (valCLE c₁ z).toContinuousLinearMap

@[simp, grind =] theorem mulPairing_apply (c₁ c₂ : ℝ) (z : ℂ)
    (u v : ExpWeightedLine c₁ z) : (mulPairing c₁ c₂ z u v).val = u.val * v.val := by
  simp [mulPairing]

/-- Continuity of `mulPairing c₁ c₂` as a section of the bilinear Hom bundle over `ℂ`. -/
theorem continuous_mulPairing (c₁ c₂ : ℝ) :
    Continuous
      (fun z : ℂ ↦ TotalSpace.mk' (ℂ →L[ℂ] ℂ →L[ℂ] ℂ) z (mulPairing c₁ c₂ z)) := by
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_; rw [continuousAt_section]
  exact (continuousAt_const (y := ContinuousLinearMap.mul ℂ ℂ)).congr <|
    Filter.Eventually.of_forall fun w ↦ ContinuousLinearMap.ext fun u ↦
      ContinuousLinearMap.ext fun v ↦ by
        dsimp only; rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂
          (E₁ := ExpWeightedLine c₁) (E₂ := ExpWeightedLine c₁)
          (E₃ := ExpWeightedLine c₂) (by simp) (by simp) (by simp)]; simp

/-- `mulPairing c₁ c₂` is symmetric in its two fiber arguments. -/
theorem isSymmetric_mulPairing (c₁ c₂ : ℝ) : IsSymmetricBundleBilin (mulPairing c₁ c₂) :=
  fun _ _ _ ↦ ExpWeightedLine.ext (by simp [mul_comm])

/-- Exact `bilinTwistedCurvatureRatio` of `gaussianChernCov c₁` under `mulPairing c₁ c₂`. -/
theorem bilinTwistedCurvatureRatio_gaussianChernCov (c₁ c₂ : ℝ) (z : ℂ)
    {ξ : ExpWeightedLine c₁ z} (hξ : ξ.val ≠ 0) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    bilinTwistedCurvatureRatio (finrank_eq_one c₂) (gaussianChernCov c₁)
        (mulPairing c₁ c₂) z ξ v
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v) =
      ((2 * c₁ * Complex.normSq
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v) : ℝ) : ℂ) := by
  have hne : mulPairing c₁ c₂ z ξ ξ ≠ 0 :=
    fun h0 ↦ mul_ne_zero hξ hξ (by simpa using congrArg val h0)
  rw [bilinTwistedCurvatureRatio_eq_iff (finrank_eq_one c₂) (gaussianChernCov c₁)
      (mulPairing c₁ c₂) hne,
    I_smul_curvatureTensor_gaussianChernCov, map_smul, _root_.smul_apply]

/-- `(gaussianChernCov c, gaussianChernCov (2 * c))` satisfies `IsCovariantBilinearMap`. -/
theorem isCovariantBilinearMap_gaussianChernCov (c : ℝ) :
    IsCovariantBilinearMap (gaussianChernCov c) (gaussianChernCov (2 * c))
      (mulPairing c (2 * c)) := by
  intro u v hu hv z w; let wc : ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) z w
  have hd {s : ∀ y : ℂ, ExpWeightedLine c y} (hs : ContMDiff 𝓘(ℝ, ℂ)
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (s y))) :
      DifferentiableAt ℝ (fun y : ℂ ↦ (s y).val) z :=
    (mdifferentiableAt_iff_differentiableAt (x := z)).mp <| by
      simpa only [mdifferentiableAt_section, trivializationAt_eq_triv, triv_apply] using
        hs.mdifferentiable (by simp) z
  have hmv (f : ℂ → ℂ) : mvfderiv 𝓘(ℝ, ℂ) f z w = fderiv ℝ f z wc := by
    rw [mvfderiv_eq_fderiv, comp_apply]; rfl
  ext; simp only [val_add, mulPairing_apply, gaussianChernCov_apply]
  have hprod : HasFDerivAt (fun y : ℂ ↦ (u y).val * (v y).val)
      ((u z).val • fderiv ℝ (fun y ↦ (v y).val) z +
        (v z).val • fderiv ℝ (fun y ↦ (u y).val) z) z :=
    (hd hu).hasFDerivAt.mul (hd hv).hasFDerivAt
  rw [hmv, hmv (fun y ↦ (u y).val), hmv (fun y ↦ (v y).val), hprod.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
end ExpWeightedLine

section GaussianWitnesses
private lemma gaussian_section_lower_bound {a c₁ c₂ : ℝ} (hcle : a * c₁ ≤ c₂)
    (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) (ζ : ExpWeightedLine c₂ z) :
    a * ‖ζ‖ ^ 2 *
        griffithsCurvatureForm (ExpWeightedLine.gaussianChernCov c₁) z v ⟨1⟩ ≤
      ‖(⟨1⟩ : ExpWeightedLine c₁ z)‖ ^ 2 *
        griffithsCurvatureForm (ExpWeightedLine.gaussianChernCov c₂) z v ζ := by
  rw [ExpWeightedLine.griffithsCurvatureForm_gaussianChernCov,
    ExpWeightedLine.griffithsCurvatureForm_gaussianChernCov]
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg two_pos.le
    (Complex.normSq_nonneg (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v))) (sq_nonneg ‖ζ‖))
    (sq_nonneg ‖(⟨1⟩ : ExpWeightedLine c₁ z)‖)]

/-- Gaussian instantiation of horizontal-slice Griffiths semipositivity transfer
(`a * c₁ ≤ c₂`). -/
theorem isGriffithsSemipositiveOn_gaussianChernCov_of_le {a c₁ c₂ : ℝ} (ha : 0 < a)
    (hcle : a * c₁ ≤ c₂)
    (h₁ : IsGriffithsSemipositiveOn (ExpWeightedLine.gaussianChernCov c₁) univ) :
    IsGriffithsSemipositiveOn (ExpWeightedLine.gaussianChernCov c₂) univ :=
  isGriffithsSemipositiveOn_of_section_lower_bound (fun z : ℂ ↦ z) (fun _ v ↦ v)
    (fun _ ↦ ⟨1⟩) (fun _ h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (congrArg ExpWeightedLine.val h0))
    ha (gaussian_section_lower_bound hcle) h₁

/-- Gaussian instantiation of horizontal-slice strict Griffiths positivity transfer. -/
theorem isGriffithsPositiveAt_gaussianChernCov_of_le {a c₁ c₂ : ℝ} (ha : 0 < a)
    (hcle : a * c₁ ≤ c₂) {z : ℂ}
    (h₁ : IsGriffithsPositiveAt (ExpWeightedLine.gaussianChernCov c₁) z) :
    IsGriffithsPositiveAt (ExpWeightedLine.gaussianChernCov c₂) z :=
  isGriffithsPositiveAt_of_section_lower_bound (fun w : ℂ ↦ w) (fun v ↦ v)
    (fun _ hv ↦ hv) ⟨1⟩
    (fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (congrArg ExpWeightedLine.val h0)) ha
    (gaussian_section_lower_bound hcle z) h₁

/-- Non-vacuity and sharpness witness on `ℂ`: `gaussianChernCov 2` is strictly Griffiths positive
at `0`, whereas `gaussianChernCov (-1)` is not even Griffiths semipositive at `0`. -/
theorem gaussianChernCov_pos_and_neg_witness :
    IsGriffithsPositiveAt (ExpWeightedLine.gaussianChernCov 2) 0 ∧
      ¬ IsGriffithsSemipositiveAt (ExpWeightedLine.gaussianChernCov (-1)) 0 :=
  ⟨(ExpWeightedLine.isGriffithsPositiveAt_gaussianChernCov_iff 2 0).mpr (by norm_num),
    fun h ↦ by
      have hneg := (ExpWeightedLine.isGriffithsSemipositiveAt_gaussianChernCov_iff (-1) 0).mp h
      norm_num at hneg⟩
end GaussianWitnesses

end TauCeti
