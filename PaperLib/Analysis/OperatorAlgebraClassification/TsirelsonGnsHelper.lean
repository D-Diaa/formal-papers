module

public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.Adjoin

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic

/-!
# GNS Modular Conjugation and Spectral PVM Helpers for Tsirelson's Problem

This module provides the tracial GNS modular conjugation, the $3 \times 3$ matrix amplification
`Mat3Hilbert` with its modular conjugation and tracial vector, and finite spectral PVM
approximations of self-adjoint operators in a concrete von Neumann algebra via the Borel
functional calculus.

## Main declarations

* `VonNeumannAlgebra.jConj`: antilinear conjugation `T ↦ J ∘ T ∘ J` on bounded operators.
* `VonNeumannAlgebra.isCompletePVMSystem_jConj`: preservation of complete PVM systems under
  antilinear conjugation by an involutive antiunitary `J`.
* `VonNeumannAlgebra.gnsModularConj`: antilinear isometric modular conjugation on `τ.GNS`.
* `VonNeumannAlgebra.gnsModularConj_invol`: involutivity of `gnsModularConj`.
* `VonNeumannAlgebra.Mat3Hilbert`, `VonNeumannAlgebra.mat3LeftCLM`,
  `VonNeumannAlgebra.mat3OffDiag`, `VonNeumannAlgebra.mat3ModularConj`,
  `VonNeumannAlgebra.mat3TraceVector`: $3 \times 3$ matrix amplification space, left matrix
  action, off-diagonal Hermitian lifts, modular conjugation, and normalized tracial vector.
* `VonNeumannAlgebra.mat3_modular_setup`: commutant, modular conjugation, and tracial
  identities for the $3 \times 3$ amplification von Neumann algebra.
* `VonNeumannAlgebra.exists_completePVM_approx`: norm approximation of a self-adjoint operator
  in a concrete von Neumann algebra by a real linear combination of a finite complete PVM.
-/

public section
noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix BigOperators Pointwise
open Filter Topology TauCeti

namespace VonNeumannAlgebra

section ModularAndGNS

/-- Antilinear conjugation `T ↦ J ∘ T ∘ J` on bounded operators. -/
def jConj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (J.toContinuousLinearEquiv.toContinuousLinearMap.comp T).comp
    J.toContinuousLinearEquiv.toContinuousLinearMap

/-- Evaluation formula for antilinear conjugation: `(jConj J T) v = J (T (J v))`. -/
@[simp]
lemma jConj_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) (v : H) : jConj J T v = J (T (J v)) := by rfl

private lemma inner_conj_isometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : H ≃ₗᵢ⋆[ℂ] H) (u v : H) : ⟪J u, J v⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ := by
  have hpol : ∀ a b : H,
      4 * (⟪a, b⟫_ℂ).re = ‖a + b‖ ^ 2 - ‖a - b‖ ^ 2 ∧
      4 * (⟪a, b⟫_ℂ).im = ‖a - Complex.I • b‖ ^ 2 - ‖a + Complex.I • b‖ ^ 2 := by
    intro a b
    have ha := @norm_add_sq ℂ H _ _ _ a b; have hs := @norm_sub_sq ℂ H _ _ _ a b
    have hai := @norm_add_sq ℂ H _ _ _ a (Complex.I • b)
    have hsi := @norm_sub_sq ℂ H _ _ _ a (Complex.I • b)
    simp only [inner_smul_right, norm_smul, Complex.norm_I, one_mul, RCLike.re_to_complex,
      Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub] at ha hs hai hsi
    exact ⟨by linarith, by linarith⟩
  have hL := hpol (J u) (J v); have hR := hpol u v
  have h1 : J u + J v = J (u + v) := (map_add J u v).symm
  have h2 : J u - J v = J (u - v) := (map_sub J u v).symm
  have h3 : J u + Complex.I • J v = J (u - Complex.I • v) := by
    rw [map_sub, map_smulₛₗ]; simp [sub_eq_add_neg]
  have h4 : J u - Complex.I • J v = J (u + Complex.I • v) := by
    rw [map_add, map_smulₛₗ]; simp [sub_eq_add_neg]
  rw [h1, h2, h3, h4, J.norm_map, J.norm_map, J.norm_map, J.norm_map] at hL
  exact Complex.ext (by rw [Complex.conj_re]; linarith [hL.1, hR.1])
    (by rw [Complex.conj_im]; linarith [hL.2, hR.2])

private lemma inner_conj_symm_invol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ v, J (J v) = v) (u v : H) : ⟪J u, v⟫_ℂ = ⟪J v, u⟫_ℂ := by
  conv_lhs => rw [← hJ v]
  rw [inner_conj_isometry, inner_conj_symm]

private lemma jConj_invol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ v, J (J v) = v) (T : H →L[ℂ] H) :
    jConj J (jConj J T) = T := by ext v; simp [jConj_apply, hJ]

private lemma jConj_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ v, J (J v) = v) (S T : H →L[ℂ] H) :
    jConj J (S * T) = jConj J S * jConj J T := by ext v; simp [jConj_apply, hJ]

private lemma jConj_star {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ v, J (J v) = v) (T : H →L[ℂ] H) :
    jConj J (star T) = star (jConj J T) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [jConj_apply, jConj_apply, inner_conj_symm_invol J hJ,
    ContinuousLinearMap.adjoint_inner_right]
  conv_rhs => rw [← hJ u]
  rw [inner_conj_isometry, inner_conj_symm]

/-- Conjugating a complete PVM system by an involutive antilinear isometry `J` yields a
complete PVM system. -/
lemma isCompletePVMSystem_jConj {H X A : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype A]
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ v, J (J v) = v)
    {E : X → A → H →L[ℂ] H} (hE : CStarAlgebra.IsCompletePVMSystem H E) :
    CStarAlgebra.IsCompletePVMSystem H (fun x a ↦ jConj J (E x a)) := by
  rw [CStarAlgebra.isCompletePVMSystem_iff] at hE ⊢
  refine ⟨fun x a ↦ ⟨?_, ?_⟩, fun x a₁ a₂ hne ↦ ?_, fun x ↦ ?_⟩
  · change jConj J (E x a) * jConj J (E x a) = jConj J (E x a)
    rw [← jConj_mul J hJ, (hE.1 x a).isIdempotentElem]
  · change star (jConj J (E x a)) = jConj J (E x a)
    rw [← jConj_star J hJ, (hE.1 x a).isSelfAdjoint.star_eq]
  · rw [← jConj_mul J hJ, hE.2.1 x a₁ a₂ hne]; ext v; simp [jConj_apply]
  · ext v
    have hsum : (∑ a : A, jConj J (E x a)) v = J ((∑ a : A, E x a) (J v)) := by
      simp [jConj_apply, map_sum]
    rw [hsum, hE.2.2 x]; simp [hJ]

private lemma tracial_modular_setup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : Set (H →L[ℂ] H)} (hS_star : star S ⊆ S)
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ v, J (J v) = v) (ξ : H) (hJξ : J ξ = ξ)
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * jConj J B = jConj J B * A)
    (hact : ∀ A ∈ S, (star A) ξ = J (A ξ))
    (hdense : Dense ((fun A : H →L[ℂ] H ↦ A ξ) '' S)) :
    (∀ T ∈ adjoin S, jConj J T ∈ (adjoin S).commutant) ∧
    (∀ T ∈ adjoin S, (star T) ξ = J (T ξ)) ∧
    (∀ T₁ ∈ adjoin S, ∀ T₂ ∈ adjoin S, ⟪ξ, (T₁ * T₂) ξ⟫_ℂ = ⟪ξ, (T₂ * T₁) ξ⟫_ℂ) ∧
    (∀ T₁ ∈ adjoin S, ∀ T₂ ∈ adjoin S,
      ⟪ξ, (T₁ * jConj J T₂) ξ⟫_ℂ = ⟪ξ, (T₁ * star T₂) ξ⟫_ℂ) := by
  have hca : ((adjoin S).commutant : Set (H →L[ℂ] H)) = S.centralizer := by
    rw [coe_commutant_adjoin, Set.union_eq_left.mpr hS_star]
  have hjS : ∀ B ∈ S, jConj J B ∈ (adjoin S).commutant := fun B hB ↦ by
    rw [← SetLike.mem_coe, hca]; exact fun A hA ↦ hcomm A hA B hB
  have hjM : ∀ T ∈ adjoin S, jConj J T ∈ (adjoin S).commutant := fun T hT ↦ by
    rw [← SetLike.mem_coe, hca]; intro B hB
    have hcj := congrArg (jConj J) (mem_commutant_iff.mp (hjS B hB) T hT)
    rw [jConj_mul J hJ, jConj_mul J hJ, jConj_invol J hJ] at hcj; exact hcj.symm
  have hMact : ∀ T ∈ adjoin S, (star T) ξ = J (T ξ) := fun T hT ↦ by
    apply ext_inner_left ℂ
    have hcl : IsClosed {w : H | ⟪w, (star T) ξ⟫_ℂ = ⟪w, J (T ξ)⟫_ℂ} :=
      isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    have hsub : ((fun A : H →L[ℂ] H ↦ A ξ) '' S) ⊆
        {w : H | ⟪w, (star T) ξ⟫_ℂ = ⟪w, J (T ξ)⟫_ℂ} := by
      rintro _ ⟨A, hA, rfl⟩
      have hAs : star A ∈ S := hS_star (Set.mem_star.mpr (by simpa using hA))
      have hA_eq : A ξ = jConj J (star A) ξ := by rw [jConj_apply, hJξ, hact A hA, hJ]
      have hTc := DFunLike.congr_fun (mem_commutant_iff.mp (hjS (star A) hAs) T hT) ξ
      calc ⟪A ξ, (star T) ξ⟫_ℂ = ⟪T (A ξ), ξ⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪jConj J (star A) (T ξ), ξ⟫_ℂ := by
            rw [hA_eq]; change ⟪(T * jConj J (star A)) ξ, ξ⟫_ℂ = _; rw [hTc]; rfl
        _ = ⟪ξ, (star A) (J (T ξ))⟫_ℂ := by rw [jConj_apply, inner_conj_symm_invol J hJ, hJξ]
        _ = ⟪A ξ, J (T ξ)⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact fun w ↦ (closure_minimal hsub hcl (hdense w) : _)
  have htr : ∀ T₁ ∈ adjoin S, ∀ T₂ ∈ adjoin S, ⟪ξ, (T₁ * T₂) ξ⟫_ℂ = ⟪ξ, (T₂ * T₁) ξ⟫_ℂ := by
    intro T₁ hT₁ T₂ hT₂
    calc ⟪ξ, (T₁ * T₂) ξ⟫_ℂ = ⟪(star T₁) ξ, T₂ ξ⟫_ℂ := by
          change ⟪ξ, T₁ (T₂ ξ)⟫_ℂ = _
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪J (T₁ ξ), J ((star T₂) ξ)⟫_ℂ := by rw [hMact T₁ hT₁, hMact T₂ hT₂, hJ]
      _ = ⟪(star T₂) ξ, T₁ ξ⟫_ℂ := by rw [inner_conj_isometry, inner_conj_symm]
      _ = ⟪ξ, (T₂ * T₁) ξ⟫_ℂ := by
          change _ = ⟪ξ, T₂ (T₁ ξ)⟫_ℂ
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  refine ⟨hjM, hMact, htr, fun T₁ _ T₂ hT₂ ↦ ?_⟩
  change ⟪ξ, T₁ (jConj J T₂ ξ)⟫_ℂ = ⟪ξ, T₁ ((star T₂) ξ)⟫_ℂ
  rw [jConj_apply, hJξ, ← hMact T₂ hT₂]

private def preGNSStarHom {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (τ : A →ₚ[ℂ] ℂ) : τ.PreGNS →+ τ.PreGNS where
  toFun x := τ.toPreGNS (star (τ.ofPreGNS x))
  map_zero' := by simp
  map_add' x y := by simp [star_add]

private lemma isometry_preGNSStarHom {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) :
    Isometry (preGNSStarHom τ) := by
  rw [AddMonoidHomClass.isometry_iff_norm]; intro x
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Complex.ofReal_inj]
  simp only [Complex.ofReal_pow, preGNSStarHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    PositiveLinearMap.preGNS_norm_sq, PositiveLinearMap.ofPreGNS_toPreGNS, star_star]
  exact hτ.map_mul_comm _ _

/-- The antilinear isometric modular conjugation on the tracial GNS Hilbert space `τ.GNS`. -/
def gnsModularConj {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) : τ.GNS ≃ₗᵢ⋆[ℂ] τ.GNS :=
  let hpre := isometry_preGNSStarHom τ hτ
  let Jfun := UniformSpace.Completion.map (preGNSStarHom τ)
  have hcont : Continuous Jfun := UniformSpace.Completion.continuous_map
  have hcoe (x : τ.PreGNS) : Jfun (x : τ.GNS) = (preGNSStarHom τ x : τ.GNS) :=
    UniformSpace.Completion.map_coe hpre.uniformContinuous x
  have hadd (x y : τ.GNS) : Jfun (x + y) = Jfun x + Jfun y := by
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq (hcont.comp continuous_add)
        ((hcont.comp continuous_fst).add (hcont.comp continuous_snd))
    | ih x y =>
      rw [← UniformSpace.Completion.coe_add, hcoe, hcoe, hcoe,
        ← UniformSpace.Completion.coe_add, map_add]
  have hsmul (c : ℂ) (x : τ.GNS) : Jfun (c • x) = (starRingEnd ℂ c) • Jfun x := by
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (hcont.comp (continuous_const_smul c))
        ((continuous_const_smul (starRingEnd ℂ c)).comp hcont)
    | ih x =>
      rw [← UniformSpace.Completion.coe_smul, hcoe, hcoe, ← UniformSpace.Completion.coe_smul]
      congr 1; simp [preGNSStarHom, star_smul]
  let Jlin : τ.GNS →ₗ⋆[ℂ] τ.GNS := { toFun := Jfun, map_add' := hadd, map_smul' := hsmul }
  have hinv : Function.Involutive Jlin := fun x ↦ by
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (hcont.comp hcont) continuous_id
    | ih x => simp [Jlin, hcoe, preGNSStarHom]
  have hnorm : ∀ x, ‖Jlin x‖ = ‖x‖ := fun x ↦ by
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (continuous_norm.comp hcont) continuous_norm
    | ih x =>
      change ‖Jfun (x : τ.GNS)‖ = ‖(x : τ.GNS)‖
      rw [hcoe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact (AddMonoidHomClass.isometry_iff_norm (preGNSStarHom τ)).mp hpre x
  { LinearEquiv.ofInvolutive Jlin hinv with norm_map' := hnorm }

private lemma gnsModularConj_toPreGNS {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) (a : A) :
    gnsModularConj τ hτ (τ.toPreGNS a : τ.GNS) = (τ.toPreGNS (star a) : τ.GNS) := by
  have h : gnsModularConj τ hτ (τ.toPreGNS a : τ.GNS) =
      UniformSpace.Completion.map (preGNSStarHom τ) (τ.toPreGNS a : τ.GNS) := rfl
  rw [h, UniformSpace.Completion.map_coe (isometry_preGNSStarHom τ hτ).uniformContinuous]; rfl

/-- The tracial GNS modular conjugation `gnsModularConj τ hτ` is involutive. -/
lemma gnsModularConj_invol {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) (v : τ.GNS) :
    gnsModularConj τ hτ (gnsModularConj τ hτ v) = v := by
  induction v using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq ((gnsModularConj τ hτ).continuous.comp
      (gnsModularConj τ hτ).continuous) continuous_id
  | ih x =>
    have hx : x = τ.toPreGNS (τ.ofPreGNS x) := rfl
    rw [hx, gnsModularConj_toPreGNS, gnsModularConj_toPreGNS, star_star]

private lemma gnsModularConj_setup {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) :
    let M₀ : VonNeumannAlgebra τ.GNS := adjoin (Set.range τ.gnsStarAlgHom)
    let J₀ := gnsModularConj τ hτ
    let ξ₀ := τ.gnsVector
    (∀ T ∈ M₀, jConj J₀ T ∈ M₀.commutant) ∧
    (∀ T ∈ M₀, (star T) ξ₀ = J₀ (T ξ₀)) ∧
    (∀ T₁ ∈ M₀, ∀ T₂ ∈ M₀, ⟪ξ₀, (T₁ * T₂) ξ₀⟫_ℂ = ⟪ξ₀, (T₂ * T₁) ξ₀⟫_ℂ) ∧
    (∀ T₁ ∈ M₀, ∀ T₂ ∈ M₀, ⟪ξ₀, (T₁ * jConj J₀ T₂) ξ₀⟫_ℂ = ⟪ξ₀, (T₁ * star T₂) ξ₀⟫_ℂ) := by
  intro M₀ J₀ ξ₀
  have hJξ : J₀ ξ₀ = ξ₀ := by
    change gnsModularConj τ hτ τ.gnsVector = τ.gnsVector
    rw [PositiveLinearMap.gnsVector_def, gnsModularConj_toPreGNS, star_one]
  have hstar : star (Set.range τ.gnsStarAlgHom) ⊆ Set.range τ.gnsStarAlgHom := by
    intro T hT; rw [Set.mem_star] at hT; obtain ⟨b, hb⟩ := hT
    exact ⟨star b, by rw [map_star, hb, star_star]⟩
  have hgns (x y : A) :
      τ.gnsStarAlgHom x (τ.toPreGNS y : τ.GNS) = (τ.toPreGNS (x * y) : τ.GNS) := by
    change τ.gnsNonUnitalStarAlgHom x (τ.toPreGNS y : τ.GNS) = _
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]; rfl
  have hcomm : ∀ T₁ ∈ Set.range τ.gnsStarAlgHom, ∀ T₂ ∈ Set.range τ.gnsStarAlgHom,
      T₁ * jConj J₀ T₂ = jConj J₀ T₂ * T₁ := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    refine DFunLike.coe_injective (τ.denseRange_toGNS.equalizer
      ((τ.gnsStarAlgHom a * jConj J₀ (τ.gnsStarAlgHom b)).continuous)
      ((jConj J₀ (τ.gnsStarAlgHom b) * τ.gnsStarAlgHom a).continuous) (funext fun c ↦ ?_))
    simp only [Function.comp_apply, PositiveLinearMap.toGNS_apply, mul_apply_eq_comp, jConj_apply]
    dsimp only [J₀]
    rw [gnsModularConj_toPreGNS, hgns, gnsModularConj_toPreGNS, hgns,
      hgns, gnsModularConj_toPreGNS, hgns, gnsModularConj_toPreGNS]
    simp [star_mul, mul_assoc]
  have hact : ∀ T ∈ Set.range τ.gnsStarAlgHom, (star T) ξ₀ = J₀ (T ξ₀) := by
    rintro _ ⟨a, rfl⟩; rw [← map_star]
    change τ.gnsStarAlgHom (star a) τ.gnsVector =
      gnsModularConj τ hτ (τ.gnsStarAlgHom a τ.gnsVector)
    rw [PositiveLinearMap.gnsVector_def, hgns, hgns, mul_one, mul_one, gnsModularConj_toPreGNS]
  have hdense : Dense ((fun T : τ.GNS →L[ℂ] τ.GNS ↦ T ξ₀) '' Set.range τ.gnsStarAlgHom) := by
    have heq : ((fun T : τ.GNS →L[ℂ] τ.GNS ↦ T ξ₀) '' Set.range τ.gnsStarAlgHom) =
        Set.range (fun a : A ↦ τ.gnsStarAlgHom a ξ₀) := by
      ext v; simp [Set.mem_image, Set.mem_range]
    rw [heq]; exact τ.denseRange_gnsStarAlgHom_gnsVector
  exact tracial_modular_setup hstar J₀ (gnsModularConj_invol τ hτ) ξ₀ hJξ hcomm hact hdense

/-- Hilbert space `L^2(M_3(ℂ), tr_3) ⊗ H₀` realized as `PiLp 2` over `Fin 3 × Fin 3`. -/
abbrev Mat3Hilbert (H₀ : Type*) := PiLp 2 (fun _ : Fin 3 × Fin 3 ↦ H₀)

/-- Left multiplication by a `3 × 3` operator matrix on `Mat3Hilbert H₀`. -/
def mat3LeftCLM {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (X : Matrix (Fin 3) (Fin 3) (H₀ →L[ℂ] H₀)) : Mat3Hilbert H₀ →L[ℂ] Mat3Hilbert H₀ :=
  let L : Mat3Hilbert H₀ →ₗ[ℂ] Mat3Hilbert H₀ :=
    { toFun := fun v ↦ WithLp.toLp 2 fun p ↦ ∑ k : Fin 3, X p.1 k (v (k, p.2))
      map_add' := fun u v ↦ by ext p; simp [Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by ext p; simp [Finset.smul_sum] }
  let C : ℝ := 3 * ∑ i : Fin 3, ∑ j : Fin 3, ‖X i j‖
  L.mkContinuous C fun v ↦ by
    have hcoord (p : Fin 3 × Fin 3) : ‖L v p‖ ≤ (∑ i : Fin 3, ∑ k : Fin 3, ‖X i k‖) * ‖v‖ := by
      calc ‖∑ k : Fin 3, X p.1 k (v (k, p.2))‖
          ≤ ∑ k : Fin 3, ‖X p.1 k‖ * ‖v (k, p.2)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (X p.1 k).le_opNorm _)
        _ ≤ ∑ k : Fin 3, ‖X p.1 k‖ * ‖v‖ :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v (k, p.2)) (norm_nonneg _)
        _ = (∑ k : Fin 3, ‖X p.1 k‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ i : Fin 3, ∑ k : Fin 3, ‖X i k‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                (Finset.mem_univ p.1)) (norm_nonneg _)
    have hsq : ‖L v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ p : Fin 3 × Fin 3, ‖L v p‖ ^ 2
          ≤ ∑ _p : Fin 3 × Fin 3, ((∑ i : Fin 3, ∑ k : Fin 3, ‖X i k‖) * ‖v‖) ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord p) 2
        _ = (C * ‖v‖) ^ 2 := by simp [C]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      (norm_nonneg _))).mp hsq

/-- Coordinate evaluation of `mat3LeftCLM X` on `Mat3Hilbert H₀`. -/
lemma mat3LeftCLM_apply {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (X : Matrix (Fin 3) (Fin 3) (H₀ →L[ℂ] H₀)) (v : Mat3Hilbert H₀) (p : Fin 3 × Fin 3) :
    mat3LeftCLM X v p = ∑ k : Fin 3, X p.1 k (v (k, p.2)) := by rfl

/-- Left matrix multiplication `mat3LeftCLM` is additive. -/
lemma mat3LeftCLM_add {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (X Y : Matrix (Fin 3) (Fin 3) (H₀ →L[ℂ] H₀)) :
    mat3LeftCLM (X + Y) = mat3LeftCLM X + mat3LeftCLM Y := by
  ext v p; simp [mat3LeftCLM_apply, Finset.sum_add_distrib]

/-- Left matrix multiplication `mat3LeftCLM` preserves complex scalar multiplication. -/
lemma mat3LeftCLM_smul {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (c : ℂ) (X : Matrix (Fin 3) (Fin 3) (H₀ →L[ℂ] H₀)) :
    mat3LeftCLM (c • X) = c • mat3LeftCLM X := by
  ext v p; simp [mat3LeftCLM_apply, Finset.smul_sum]

/-- Left multiplication by the $3 \times 3$ identity operator matrix is the identity map. -/
lemma mat3LeftCLM_one {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] :
    mat3LeftCLM (1 : Matrix (Fin 3) (Fin 3) (H₀ →L[ℂ] H₀)) = 1 := by
  ext v p; simp only [mat3LeftCLM_apply, Matrix.one_apply, one_apply_eq_self]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro k _ hkp; simp [Ne.symm hkp]
  · simp

/-- Left matrix multiplication `mat3LeftCLM` preserves matrix multiplication. -/
lemma mat3LeftCLM_mul {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (X Y : Matrix (Fin 3) (Fin 3) (H₀ →L[ℂ] H₀)) :
    mat3LeftCLM (X * Y) = mat3LeftCLM X * mat3LeftCLM Y := by
  ext v p
  simp only [mat3LeftCLM_apply, mul_apply_eq_comp, Matrix.mul_apply, FunLike.coe_sum,
    Finset.sum_apply, map_sum]
  rw [Finset.sum_comm]

/-- Left matrix multiplication `mat3LeftCLM` intertwines matrix adjoints with operator
adjoints. -/
lemma mat3LeftCLM_star {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (X : Matrix (Fin 3) (Fin 3) (H₀ →L[ℂ] H₀)) :
    mat3LeftCLM (star X) = star (mat3LeftCLM X) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, mat3LeftCLM_apply, inner_sum, sum_inner]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hs : (star X) k i = star (X i k) := rfl
  rw [hs, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- Symmetrized off-diagonal lift `e_{i j} T + e_{j i} T^*` for `i ≠ j : Fin 3`. -/
def mat3OffDiag {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    (i j : Fin 3) (T : H₀ →L[ℂ] H₀) : Matrix (Fin 3) (Fin 3) (H₀ →L[ℂ] H₀) :=
  Matrix.of fun r s ↦ if r = i ∧ s = j then T else if r = j ∧ s = i then star T else 0

/-- Entrywise evaluation of the symmetrized off-diagonal operator matrix `mat3OffDiag`. -/
lemma mat3OffDiag_apply {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (i j r s : Fin 3) (T : H₀ →L[ℂ] H₀) :
    mat3OffDiag i j T r s =
      if r = i ∧ s = j then T else if r = j ∧ s = i then star T else 0 := by rfl

/-- For distinct indices `i ≠ j`, `mat3LeftCLM (mat3OffDiag i j T)` is self-adjoint. -/
lemma mat3OffDiag_isSelfAdjoint {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] {i j : Fin 3} (hij : i ≠ j) (T : H₀ →L[ℂ] H₀) :
    IsSelfAdjoint (mat3LeftCLM (mat3OffDiag i j T)) := by
  rw [IsSelfAdjoint, ← mat3LeftCLM_star]; congr 1
  refine Matrix.ext fun r s ↦ ?_
  change star (mat3OffDiag i j T s r) = mat3OffDiag i j T r s
  dsimp [mat3OffDiag]
  by_cases h1 : r = i ∧ s = j
  · rcases h1 with ⟨rfl, rfl⟩; simp [hij, Ne.symm hij]
  · by_cases h2 : r = j ∧ s = i
    · rcases h2 with ⟨rfl, rfl⟩; simp [hij, Ne.symm hij]
    · have h1' : ¬ (s = i ∧ r = j) := fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩
      have h2' : ¬ (s = j ∧ r = i) := fun ⟨a, b⟩ ↦ h1 ⟨b, a⟩
      simp [h1, h2, h1', h2']

/-- For distinct indices `i ≠ j`, the operator norm of `mat3LeftCLM (mat3OffDiag i j T)`
is bounded by `‖T‖`. -/
lemma norm_mat3OffDiag_le {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] {i j : Fin 3} (hij : i ≠ j) (T : H₀ →L[ℂ] H₀) :
    ‖mat3LeftCLM (mat3OffDiag i j T)‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
  have hsq' : ‖mat3LeftCLM (mat3OffDiag i j T) v‖ ^ 2 ≤ (‖T‖ * ‖v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have hi_val : mat3LeftCLM (mat3OffDiag i j T) v (i, c) = T (v (j, c)) := by
      rw [mat3LeftCLM_apply, Finset.sum_eq_single j]
      · simp [mat3OffDiag]
      · intro k _ hkj; simp [mat3OffDiag, hkj, hij]
      · simp
    have hj_val : mat3LeftCLM (mat3OffDiag i j T) v (j, c) = (star T) (v (i, c)) := by
      rw [mat3LeftCLM_apply, Finset.sum_eq_single i]
      · simp [mat3OffDiag, Ne.symm hij]
      · intro k _ hki; simp [mat3OffDiag, hki, Ne.symm hij]
      · simp
    have hother (r : Fin 3) (hri : r ≠ i) (hrj : r ≠ j) :
        mat3LeftCLM (mat3OffDiag i j T) v (r, c) = 0 := by
      rw [mat3LeftCLM_apply]; exact Finset.sum_eq_zero fun k _ ↦ by simp [mat3OffDiag, hri, hrj]
    have hlhs : ∑ r : Fin 3, ‖mat3LeftCLM (mat3OffDiag i j T) v (r, c)‖ ^ 2 =
        ‖T (v (j, c))‖ ^ 2 + ‖(star T) (v (i, c))‖ ^ 2 := by
      have hsub : ∑ r : Fin 3, ‖mat3LeftCLM (mat3OffDiag i j T) v (r, c)‖ ^ 2 =
          ∑ r ∈ ({i, j} : Finset (Fin 3)), ‖mat3LeftCLM (mat3OffDiag i j T) v (r, c)‖ ^ 2 := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        rw [hother r hr.1 hr.2]; simp
      rw [hsub, Finset.sum_pair hij, hi_val, hj_val]
    have hrhs : ‖v (j, c)‖ ^ 2 + ‖v (i, c)‖ ^ 2 ≤ ∑ r : Fin 3, ‖v (r, c)‖ ^ 2 := by
      rw [add_comm, ← Finset.sum_pair (f := fun r : Fin 3 ↦ ‖v (r, c)‖ ^ 2) hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hb1 : ‖T (v (j, c))‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖v (j, c)‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
    have hb2 : ‖(star T) (v (i, c))‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖v (i, c)‖ ^ 2 := by
      rw [← norm_star T, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((star T).le_opNorm _) 2
    rw [hlhs]; nlinarith [sq_nonneg ‖T‖]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq'

/-- Antilinear modular conjugation on `Mat3Hilbert H₀`. -/
def mat3ModularConj {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (J₀ : H₀ ≃ₗᵢ⋆[ℂ] H₀) (hJ₀ : ∀ v, J₀ (J₀ v) = v) :
    Mat3Hilbert H₀ ≃ₗᵢ⋆[ℂ] Mat3Hilbert H₀ :=
  let Jfun : Mat3Hilbert H₀ →ₗ⋆[ℂ] Mat3Hilbert H₀ :=
    { toFun := fun v ↦ WithLp.toLp 2 fun p ↦ J₀ (v (p.2, p.1))
      map_add' := fun u v ↦ by ext p; simp
      map_smul' := fun c u ↦ by ext p; exact map_smulₛₗ J₀ c (u (p.2, p.1)) }
  { LinearEquiv.ofInvolutive Jfun (fun v ↦ by ext p; simp [Jfun, hJ₀]) with
    norm_map' := fun v ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
        Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        congrArg (· ^ 2) (J₀.norm_map (v (i, j))) }

/-- The $3 \times 3$ amplified modular conjugation `mat3ModularConj J₀ hJ₀` is involutive. -/
lemma mat3ModularConj_invol {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (J₀ : H₀ ≃ₗᵢ⋆[ℂ] H₀) (hJ₀ : ∀ v, J₀ (J₀ v) = v) (v : Mat3Hilbert H₀) :
    mat3ModularConj J₀ hJ₀ (mat3ModularConj J₀ hJ₀ v) = v := by
  ext p; change J₀ (J₀ (v p)) = v p; exact hJ₀ _

/-- Normalized cyclic-separating tracial vector on `Mat3Hilbert H₀`. -/
def mat3TraceVector {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (ξ₀ : H₀) : Mat3Hilbert H₀ :=
  WithLp.toLp 2 fun p ↦ if p.1 = p.2 then ((Real.sqrt 3)⁻¹ : ℂ) • ξ₀ else 0

/-- If `‖ξ₀‖ = 1`, then the amplified tracial vector `mat3TraceVector ξ₀` has norm `1`. -/
lemma norm_mat3TraceVector {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    {ξ₀ : H₀} (hξ : ‖ξ₀‖ = 1) : ‖mat3TraceVector ξ₀‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  have hrow (i : Fin 3) : ∑ j : Fin 3, ‖mat3TraceVector ξ₀ (i, j)‖ ^ 2 = (3 : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single i]
    · simp only [mat3TraceVector, ↓reduceIte, norm_smul, hξ, mul_one, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · intro j _ hji; simp [mat3TraceVector, Ne.symm hji]
    · simp
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- The expectation of `mat3LeftCLM X` in `mat3TraceVector ξ₀` equals the normalized trace
of the diagonal expectations `⟪ξ₀, X i i ξ₀⟫_ℂ`. -/
lemma inner_mat3TraceVector_mat3LeftCLM {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] (ξ₀ : H₀) (X : Matrix (Fin 3) (Fin 3) (H₀ →L[ℂ] H₀)) :
    ⟪mat3TraceVector ξ₀, mat3LeftCLM X (mat3TraceVector ξ₀)⟫_ℂ =
      (3 : ℂ)⁻¹ * ∑ i : Fin 3, ⟪ξ₀, X i i ξ₀⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have hrow (i : Fin 3) :
      ∑ j : Fin 3, ⟪mat3TraceVector ξ₀ (i, j), mat3LeftCLM X (mat3TraceVector ξ₀) (i, j)⟫_ℂ =
        (3 : ℂ)⁻¹ * ⟪ξ₀, X i i ξ₀⟫_ℂ := by
    rw [Finset.sum_eq_single i]
    · simp only [mat3TraceVector, ↓reduceIte, mat3LeftCLM_apply]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, map_smul, inner_smul_left, inner_smul_right,
          map_inv₀, Complex.conj_ofReal, ← mul_assoc]
        congr 1
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      · intro k _ hki; simp [hki]
      · simp
    · intro j _ hji; simp [mat3TraceVector, Ne.symm hji]
    · simp
  simp_rw [hrow, ← Finset.mul_sum]

/-- Commutant inclusion, modular conjugation, traciality, and opposite-action identities
for the $3 \times 3$ matrix amplification von Neumann algebra generated by `M_3(M₀)`. -/
lemma mat3_modular_setup {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) :
    let H₀ := τ.GNS
    let J₀ := gnsModularConj τ hτ
    let hJ₀ := gnsModularConj_invol τ hτ
    let M₀ : VonNeumannAlgebra H₀ := adjoin (Set.range τ.gnsStarAlgHom)
    let S_N : Set (Mat3Hilbert H₀ →L[ℂ] Mat3Hilbert H₀) :=
      {T | ∃ X : Matrix (Fin 3) (Fin 3) (H₀ →L[ℂ] H₀), (∀ i j, X i j ∈ M₀) ∧ T = mat3LeftCLM X}
    let N : VonNeumannAlgebra (Mat3Hilbert H₀) := adjoin S_N
    let J_N := mat3ModularConj J₀ hJ₀
    let ξ_N := mat3TraceVector τ.gnsVector
    (∀ T ∈ N, jConj J_N T ∈ N.commutant) ∧
    (∀ T ∈ N, (star T) ξ_N = J_N (T ξ_N)) ∧
    (∀ T₁ ∈ N, ∀ T₂ ∈ N, ⟪ξ_N, (T₁ * T₂) ξ_N⟫_ℂ = ⟪ξ_N, (T₂ * T₁) ξ_N⟫_ℂ) ∧
    (∀ T₁ ∈ N, ∀ T₂ ∈ N, ⟪ξ_N, (T₁ * jConj J_N T₂) ξ_N⟫_ℂ = ⟪ξ_N, (T₁ * star T₂) ξ_N⟫_ℂ) := by
  intro H₀ J₀ hJ₀ M₀ S_N N J_N ξ_N
  obtain ⟨hM₀_comm, hM₀_act, _, _⟩ := gnsModularConj_setup τ hτ
  have hJξ₀ : J₀ τ.gnsVector = τ.gnsVector := by
    change gnsModularConj τ hτ τ.gnsVector = τ.gnsVector
    rw [PositiveLinearMap.gnsVector_def, gnsModularConj_toPreGNS, star_one]
  have hJξ : J_N ξ_N = ξ_N := by
    ext ⟨i, j⟩; change J₀ (ξ_N (j, i)) = ξ_N (i, j); dsimp only [ξ_N, mat3TraceVector]
    by_cases hp : i = j
    · subst hp; simp [map_smulₛₗ, hJξ₀]
    · simp [hp, Ne.symm hp]
  have hstar : star S_N ⊆ S_N := by
    intro T hT; rw [Set.mem_star] at hT; obtain ⟨X, hX, hTeq⟩ := hT
    exact ⟨star X, fun i j ↦ star_mem (hX j i), by rw [mat3LeftCLM_star, ← hTeq, star_star]⟩
  have hcomm : ∀ T₁ ∈ S_N, ∀ T₂ ∈ S_N, T₁ * jConj J_N T₂ = jConj J_N T₂ * T₁ := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩; ext v p
    have hL : (mat3LeftCLM X * jConj J_N (mat3LeftCLM Y)) v p =
        ∑ k : Fin 3, ∑ l : Fin 3, (X p.1 k * jConj J₀ (Y p.2 l)) (v (k, l)) := by
      change ∑ k : Fin 3, X p.1 k (J₀ (∑ l : Fin 3, Y p.2 l (J₀ (v (k, l))))) = _
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_sum, map_sum]; rfl
    have hR : (jConj J_N (mat3LeftCLM Y) * mat3LeftCLM X) v p =
        ∑ l : Fin 3, ∑ k : Fin 3, (jConj J₀ (Y p.2 l) * X p.1 k) (v (k, l)) := by
      change J₀ (∑ l : Fin 3, Y p.2 l (J₀ (∑ k : Fin 3, X p.1 k (v (k, l))))) = _
      rw [map_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [map_sum, map_sum, map_sum]; rfl
    rw [hL, hR, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
      DFunLike.congr_fun
        (mem_commutant_iff.mp (hM₀_comm (Y p.2 l) (hY p.2 l)) (X p.1 k) (hX p.1 k)) (v (k, l))
  have hact : ∀ T ∈ S_N, (star T) ξ_N = J_N (T ξ_N) := by
    rintro _ ⟨X, hX, rfl⟩; ext p; rw [← mat3LeftCLM_star]
    change ∑ k : Fin 3, (star (X k p.1)) (ξ_N (k, p.2)) =
      J₀ (∑ k : Fin 3, X p.2 k (ξ_N (k, p.1)))
    rw [Finset.sum_eq_single p.2, Finset.sum_eq_single p.1]
    · simp only [ξ_N, mat3TraceVector, ↓reduceIte, map_smul, map_smulₛₗ, map_inv₀,
        Complex.conj_ofReal]
      congr 1; exact hM₀_act (X p.2 p.1) (hX p.2 p.1)
    · intro k _ hkp; simp [ξ_N, mat3TraceVector, hkp]
    · simp
    · intro k _ hkp; simp [ξ_N, mat3TraceVector, hkp]
    · simp
  have hdense : Dense ((fun T : Mat3Hilbert H₀ →L[ℂ] Mat3Hilbert H₀ ↦ T ξ_N) '' S_N) := by
    rw [Metric.dense_iff]; intro v r hr
    have happrox (p : Fin 3 × Fin 3) :
        ∃ a : A, ‖τ.gnsStarAlgHom a τ.gnsVector - ((Real.sqrt 3 : ℝ) : ℂ) • v p‖ < r / 10 := by
      obtain ⟨_, hw, a, rfl⟩ := Metric.dense_iff.mp τ.denseRange_gnsStarAlgHom_gnsVector
        (((Real.sqrt 3 : ℝ) : ℂ) • v p) (r / 10) (by linarith)
      exact ⟨a, by simpa [Metric.mem_ball, dist_eq_norm] using hw⟩
    choose a ha using happrox
    let X : Matrix (Fin 3) (Fin 3) (H₀ →L[ℂ] H₀) :=
      Matrix.of fun i j ↦ τ.gnsStarAlgHom (a (i, j))
    refine ⟨mat3LeftCLM X ξ_N, ?_,
      ⟨mat3LeftCLM X, ⟨X, fun i j ↦ subset_adjoin _ ⟨_, rfl⟩, rfl⟩, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hentry (p : Fin 3 × Fin 3) : ‖(mat3LeftCLM X ξ_N - v) p‖ < r / 10 := by
      have hcoord : mat3LeftCLM X ξ_N p = ((Real.sqrt 3)⁻¹ : ℂ) • (X p.1 p.2 τ.gnsVector) := by
        rw [mat3LeftCLM_apply, Finset.sum_eq_single p.2]
        · simp [ξ_N, mat3TraceVector]
        · intro k _ hkp; simp [ξ_N, mat3TraceVector, hkp]
        · simp
      have hdiff : (mat3LeftCLM X ξ_N - v) p = ((Real.sqrt 3)⁻¹ : ℂ) •
          (τ.gnsStarAlgHom (a p) τ.gnsVector - ((Real.sqrt 3 : ℝ) : ℂ) • v p) := by
        simp only [PiLp.sub_apply, hcoord, X, Matrix.of_apply, smul_sub, smul_smul,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs3.ne'), one_smul]
      rw [hdiff, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs3]
      have hinv : (Real.sqrt 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
        (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
      exact (mul_le_of_le_one_left (norm_nonneg _) hinv).trans_lt (ha p)
    have hsq : ‖mat3LeftCLM X ξ_N - v‖ ^ 2 < r ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ p : Fin 3 × Fin 3, ‖(mat3LeftCLM X ξ_N - v) p‖ ^ 2
          ≤ ∑ _p : Fin 3 × Fin 3, (r / 10) ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hentry p).le 2
        _ = 9 * (r / 10) ^ 2 := by simp
        _ < r ^ 2 := by nlinarith
    nlinarith [norm_nonneg (mat3LeftCLM X ξ_N - v)]
  exact tracial_modular_setup hstar J_N (mat3ModularConj_invol J₀ hJ₀) ξ_N hJξ hcomm hact hdense

end ModularAndGNS

section SpectralPVM

private lemma exists_completePVM_approx_normal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    {h : H →L[ℂ] H} [IsStarNormal h] (hh_mem : h ∈ M) (hh_sa : IsSelfAdjoint h)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ (E : Fin m → H →L[ℂ] H) (c : Fin m → ℝ),
      (∀ a, E a ∈ M) ∧ CStarAlgebra.IsCompletePVMSystem H (fun _ : Unit ↦ E) ∧
      (∀ a, |c a| ≤ ‖h‖) ∧ ‖h - ∑ a : Fin m, (c a : ℂ) • E a‖ ≤ ‖h‖ / m := by
  classical
  set R : ℝ := ‖h‖
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let t : ℕ → ℝ := fun k ↦ -R + (2 * R * k) / m
  let B : Fin m → Set (spectrum ℂ h) := fun a ↦
    {z | (if a.1 = 0 then True else t a.1 < z.1.re) ∧
         (if a.1 + 1 = m then True else z.1.re ≤ t (a.1 + 1))}
  have hB_meas (a : Fin m) : MeasurableSet (B a) := by
    have hre : Measurable (fun z : spectrum ℂ h ↦ z.1.re) :=
      Complex.continuous_re.measurable.comp continuous_subtype_val.measurable
    dsimp only [B]; rw [Set.ofPred_and]
    refine MeasurableSet.inter ?_ ?_
    · by_cases h0 : a.1 = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]; exact measurableSet_lt measurable_const hre
    · by_cases hm1 : a.1 + 1 = m
      · simp [hm1]
      · simp only [hm1, ↓reduceIte]; exact measurableSet_le hre measurable_const
  let ind : Fin m → BoundedBorelFunction (spectrum ℂ h) :=
    fun a ↦ BoundedBorelFunction.indicator (B a) (hB_meas a) 1
  let E : Fin m → H →L[ℂ] H := fun a ↦ h.borelCalculus (ind a)
  let c : Fin m → ℝ := fun a ↦ (t a.1 + t (a.1 + 1)) / 2
  have hE_eq (a : Fin m) : E a = h.spectralPVM.proj (B a) (hB_meas a) :=
    h.borelCalculus_indicator (hB_meas a)
  have hE_mem (a : Fin m) : E a ∈ M := by
    rw [← M.commutant_commutant, mem_commutant_iff, hE_eq a]; intro y hy
    exact ((h.forall_commute_spectralPVM_proj_iff y).mpr
      (Commute.symm (mem_commutant_iff.mp hy h hh_mem)) (B a) (hB_meas a)).eq
  have ht_mono : Monotone t := fun j k hjk ↦ by
    dsimp [t]; have h1 : 2 * R * (j : ℝ) ≤ 2 * R * (k : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjk) (by positivity)
    linarith [div_le_div_of_nonneg_right h1 hm_pos.le]
  have hB_disj (a₁ a₂ : Fin m) (hne : a₁ ≠ a₂) : Disjoint (B a₁) (B a₂) := by
    rw [Set.disjoint_left]; intro z hz₁ hz₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h1 : z.1.re ≤ t (a₁.1 + 1) := by simpa [show a₁.1 + 1 ≠ m by omega] using hz₁.2
      have h2 : t a₂.1 < z.1.re := by simpa [show a₂.1 ≠ 0 by omega] using hz₂.1
      linarith [ht_mono (show a₁.1 + 1 ≤ a₂.1 by omega)]
    · have h1 : z.1.re ≤ t (a₂.1 + 1) := by simpa [show a₂.1 + 1 ≠ m by omega] using hz₂.2
      have h2 : t a₁.1 < z.1.re := by simpa [show a₁.1 ≠ 0 by omega] using hz₁.1
      linarith [ht_mono (show a₂.1 + 1 ≤ a₁.1 by omega)]
  have hB_cover (z : spectrum ℂ h) : ∃ a : Fin m, z ∈ B a := by
    have hex : ∃ k : ℕ, k < m ∧ (k + 1 = m ∨ z.1.re ≤ t (k + 1)) :=
      ⟨m - 1, by omega, Or.inl (by omega)⟩
    let k := Nat.find hex; have hk := Nat.find_spec hex
    refine ⟨⟨k, hk.1⟩, ?_, ?_⟩
    · by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte]
        have hnot := Nat.find_min hex (show k - 1 < k by omega); push Not at hnot
        have hsub : k - 1 + 1 = k := by omega
        simpa [hsub] using (hnot (by omega)).2
    · by_cases hkm : k + 1 = m
      · simp [hkm]
      · simp only [hkm, ↓reduceIte]; exact hk.2.resolve_left hkm
  have hsum_eval (g : Fin m → BoundedBorelFunction (spectrum ℂ h)) (z : spectrum ℂ h) :
      (∑ a : Fin m, g a) z = ∑ a : Fin m, g a z :=
    map_sum ({ toFun := fun f ↦ f z, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      BoundedBorelFunction (spectrum ℂ h) →+ ℂ) g Finset.univ
  have hind_sum : ∑ a : Fin m, ind a = 1 := by
    ext z; obtain ⟨a₀, ha₀⟩ := hB_cover z
    rw [hsum_eval, Finset.sum_eq_single a₀]
    · simp [ind, ha₀]
    · intro a _ ha
      have hnot : z ∉ B a := fun hza ↦ Set.disjoint_left.mp (hB_disj a a₀ ha) hza ha₀
      simp [ind, hnot]
    · simp
  have hE_pvm : CStarAlgebra.IsCompletePVMSystem H (fun _ : Unit ↦ E) := by
    rw [CStarAlgebra.isCompletePVMSystem_iff]
    refine ⟨fun _ a ↦ ⟨?_, ?_⟩, fun _ a₁ a₂ hne ↦ ?_, fun _ ↦ ?_⟩
    · change E a * E a = E a; rw [hE_eq]; exact h.spectralPVM.proj_idem _ _
    · rw [hE_eq]; exact h.spectralPVM.isSelfAdjoint_proj _ _
    · rw [hE_eq, hE_eq, h.spectralPVM.proj_inter,
        h.spectralPVM.proj_congr (Set.disjoint_iff_inter_eq_empty.mp (hB_disj a₁ a₂ hne))
          ((hB_meas a₁).inter (hB_meas a₂)) MeasurableSet.empty,
        h.spectralPVM.proj_empty]
    · dsimp [E]; rw [← map_sum, hind_sum, map_one]
  have hc_bound (a : Fin m) : |c a| ≤ R := by
    have h0 : -R ≤ t a.1 := by
      dsimp [t]; linarith [div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (norm_nonneg h)) (Nat.cast_nonneg a.1)) hm_pos.le]
    have h1 : t (a.1 + 1) ≤ R := by
      dsimp [t]
      have hmul : 2 * R * ((a.1 + 1 : ℕ) : ℝ) ≤ 2 * R * (m : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a.2) (by positivity)
      linarith [(div_le_iff₀ hm_pos).mpr hmul]
    rw [abs_le]; dsimp [c]; constructor <;> linarith [ht_mono (Nat.le_succ a.1)]
  have hnorm : ‖h - ∑ a : Fin m, (c a : ℂ) • E a‖ ≤ R / m := by
    let fId : BoundedBorelFunction (spectrum ℂ h) :=
      BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ h))
    have hdiff : h - ∑ a : Fin m, (c a : ℂ) • E a =
        h.borelCalculus (fId - ∑ a : Fin m, (c a : ℂ) • ind a) := by
      rw [map_sub, map_sum, h.borelCalculus_restrict_id]
      congr 1; exact Finset.sum_congr rfl fun a _ ↦ (map_smul _ _ _).symm
    rw [hdiff]
    refine h.norm_borelCalculus_le (div_nonneg (norm_nonneg h) hm_pos.le) fun z ↦ ?_
    obtain ⟨a₀, ha₀⟩ := hB_cover z
    have hsum_z : (∑ a : Fin m, (c a : ℂ) • ind a) z = (c a₀ : ℂ) := by
      rw [hsum_eval, Finset.sum_eq_single a₀]
      · rw [BoundedBorelFunction.smul_apply]; simp [ind, ha₀]
      · intro a _ ha
        have hnot : z ∉ B a := fun hza ↦ Set.disjoint_left.mp (hB_disj a a₀ ha) hza ha₀
        rw [BoundedBorelFunction.smul_apply]; simp [ind, hnot]
      · simp
    have hz_eq : z.1 = (z.1.re : ℂ) :=
      Complex.ext rfl (by simp [hh_sa.im_eq_zero_of_mem_spectrum z.2])
    have hz_le : |z.1.re| ≤ R := by
      have hn : ‖z.1‖ ≤ R := IsometricContinuousFunctionalCalculus.norm_spectrum_le h z.2
      rwa [hz_eq, Complex.norm_real, Real.norm_eq_abs] at hn
    have hlo : t a₀.1 ≤ z.1.re := by
      by_cases h0 : a₀.1 = 0
      · simp only [t, h0, Nat.cast_zero, mul_zero, zero_div, add_zero]; exact (abs_le.mp hz_le).1
      · exact le_of_lt (by simpa [h0] using ha₀.1)
    have hhi : z.1.re ≤ t (a₀.1 + 1) := by
      by_cases hm1 : a₀.1 + 1 = m
      · have htm : t (a₀.1 + 1) = R := by dsimp [t]; rw [hm1]; field_simp [hm_pos.ne']; ring
        rw [htm]; exact (abs_le.mp hz_le).2
      · simpa [hm1] using ha₀.2
    have hstep : t (a₀.1 + 1) - t a₀.1 = 2 * (R / m) := by dsimp [t]; push_cast; ring
    have hsub_z : (fId - ∑ a : Fin m, (c a : ℂ) • ind a) z = ((z.1.re - c a₀ : ℝ) : ℂ) := by
      rw [BoundedBorelFunction.sub_apply, hsum_z, BoundedBorelFunction.ofContinuousMap_apply]
      change z.1 - (c a₀ : ℂ) = _; conv_lhs => rw [hz_eq]
      rw [Complex.ofReal_sub]
    rw [hsub_z, Complex.norm_real, Real.norm_eq_abs, abs_le]
    dsimp [c]; constructor <;> linarith
  exact ⟨E, c, hE_mem, hE_pvm, hc_bound, hnorm⟩

/-- Any self-adjoint element `h` of a concrete von Neumann algebra `M` is approximated in norm
within `‖h‖ / m` by a real linear combination of an `m`-outcome complete PVM inside `M`. -/
lemma exists_completePVM_approx {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    {h : H →L[ℂ] H} (hh_mem : h ∈ M) (hh_sa : IsSelfAdjoint h) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (E : Fin m → H →L[ℂ] H) (c : Fin m → ℝ),
      (∀ a, E a ∈ M) ∧ CStarAlgebra.IsCompletePVMSystem H (fun _ : Unit ↦ E) ∧
      (∀ a, |c a| ≤ ‖h‖) ∧ ‖h - ∑ a : Fin m, (c a : ℂ) • E a‖ ≤ ‖h‖ / m :=
  @exists_completePVM_approx_normal H _ _ _ M h hh_sa.isStarNormal hh_mem hh_sa m hm

end SpectralPVM

end VonNeumannAlgebra
