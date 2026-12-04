/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import PaperLib.Geometry.Contact.HopfLift

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Topology

/-!
# Reckziegel's Horizontal Legendrian Lift and Equatorial Lagrangian Witness

Global horizontal Legendrian lifting for simply connected Lagrangian isometric immersions
`φ : M → ℂPⁿ(4)` into `S²ⁿ⁺¹` (both complex and real Euclidean sphere models) preserving the second
fundamental form and mean curvature norms, together with the totally geodesic real-part equatorial
Lagrangian witness `Sⁿ → S²ⁿ⁺¹ → ℂPⁿ(4)`.

## Main declarations

- `TauCeti.ComplexProjectiveSpace.exists_contMDiff_horizontalLift`:
  global smooth horizontal lift of a Lagrangian immersion from a simply connected manifold.
- `TauCeti.ComplexProjectiveSpace.exists_horizontalLegendrianLift`,
  `TauCeti.ComplexProjectiveSpace.exists_horizontalLegendrianLift_real`:
  Reckziegel's horizontal Legendrian isometric lift theorem in the complex and real models of
  `S²ⁿ⁺¹`, preserving `‖B‖`, `∑ ‖B(bᵢ, bⱼ)‖²`, and `‖H‖`.
- `TauCeti.ComplexProjectiveSpace.realEquatorialSphereLift`,
  `TauCeti.ComplexProjectiveSpace.realEquatorialMap`,
  `TauCeti.ComplexProjectiveSpace.isLagrangianImmersion_realEquatorialMap`,
  `TauCeti.ComplexProjectiveSpace.isIsometricImmersion_realEquatorialMap`,
  `TauCeti.ComplexProjectiveSpace.manifoldSecondFundamentalForm_realEquatorialMap`,
  `TauCeti.ComplexProjectiveSpace.immersionMeanCurvature_realEquatorialMap`,
  `TauCeti.ComplexProjectiveSpace.exists_nontrivial_totallyGeodesic_lagrangianImmersion`:
  non-vacuity totally geodesic equatorial witness on `[Nontrivial]` `Sⁿ`.
-/

public section

noncomputable section

open Bundle ComplexConjugate CovariantDerivative Filter Function Manifold Metric Module Set
open PaperLib.Geometry.MinimalSurface
  TauCeti.Manifold Topology
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff InnerProductSpace Manifold Matrix TauCeti TauCeti.ComplexManifold
  Topology

namespace TauCeti.ComplexProjectiveSpace

section GlobalReckziegelLift

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]

private structure IsHorLiftOn {n : ℕ} (φ : M → ComplexProjectiveSpace n)
    (L : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (U : Set M) : Prop where
  isOpen : IsOpen U
  contMDiffOn : ContMDiffOn I_M (𝓡 (2 * n + 1)) ∞ L U
  proj : ∀ y ∈ U, mk n (L y) = φ y
  hor : ∀ y ∈ U, ∀ v : TangentSpace I_M y,
    (complexSphereContactForm n).1 (L y) ![mfderiv I_M (𝓡 (2 * n + 1)) L y v] = 0

private theorem IsHorLiftOn.mono {n : ℕ} {φ : M → ComplexProjectiveSpace n}
    {L : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1} {U V : Set M}
    (hL : IsHorLiftOn I_M φ L U) (hV : IsOpen V) (hVU : V ⊆ U) : IsHorLiftOn I_M φ L V :=
  ⟨hV, hL.contMDiffOn.mono hVU, fun y hy ↦ hL.proj y (hVU hy), fun y hy ↦ hL.hor y (hVU hy)⟩

private theorem IsHorLiftOn.smul {n : ℕ} {φ : M → ComplexProjectiveSpace n}
    {L : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1} {U : Set M}
    (hL : IsHorLiftOn I_M φ L U) (c : sphere (0 : ℂ) 1) :
    IsHorLiftOn I_M φ (fun y ↦ c • L y) U := by
  let S := sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1
  let R := LinearIsometryEquiv.unitSphereEquiv (circleMulEquiv n c)
  have hR_sm : ContMDiff (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) ∞ R :=
    LinearIsometryEquiv.contMDiff_unitSphereEquiv (m := ∞) (n := 2 * n + 1) (k := 2 * n + 1)
      (circleMulEquiv n c)
  have hR_eq : ∀ z, (R z : EuclideanSpace ℂ (Fin (n + 1))) = circleMulEquiv n c z := fun z ↦
    LinearIsometryEquiv.coe_unitSphereEquiv_apply (circleMulEquiv n c) z
  have hfun : (fun y ↦ c • L y) = R ∘ L := funext fun y ↦ Subtype.ext <| by
    rw [Function.comp_apply, Sphere.coe_sphere_smul, hR_eq, circleMulEquiv_apply]
  refine ⟨hL.isOpen, hfun ▸ hR_sm.comp_contMDiffOn hL.contMDiffOn,
    fun y hy ↦ by rw [mk_smul, hL.proj y hy], fun y hy v ↦ ?_⟩
  have haux : ∀ (g₁ g₂ : M → S), g₁ = g₂ →
      (complexSphereContactForm n).1 (g₁ y) ![mfderiv I_M (𝓡 (2 * n + 1)) g₁ y v] =
        (complexSphereContactForm n).1 (g₂ y) ![mfderiv I_M (𝓡 (2 * n + 1)) g₂ y v] := by
    rintro g₁ g₂ rfl; rfl
  rw [haux (fun z ↦ c • L z) (R ∘ L) hfun]
  have hdL := ((hL.contMDiffOn y hy).mdifferentiableWithinAt (by simp)).mdifferentiableAt
    (hL.isOpen.mem_nhds hy)
  rw [Function.comp_apply, mfderiv_comp_apply y ((hR_sm (L y)).mdifferentiableAt (by simp)) hdL,
    complexSphereContactForm_def, SymplecticForm.sphereContactForm_apply,
    complexSphereLinearSymplecticForm_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv
      (n := 2 * n + 1) (k := 2 * n + 1) (circleMulEquiv n c)]
  have hcomm : Complex.I • ((circleMulEquiv n c) (L y : EuclideanSpace ℂ (Fin (n + 1)))) =
      (circleMulEquiv n c) (Complex.I • (L y : EuclideanSpace ℂ (Fin (n + 1)))) := by
    rw [circleMulEquiv_apply, circleMulEquiv_apply, smul_smul, mul_comm, ← smul_smul]
  change 2⁻¹ * inner ℝ (Complex.I • ((circleMulEquiv n c) (L y : EuclideanSpace ℂ (Fin (n + 1)))))
    ((circleMulEquiv n c) _) = 0
  rw [hcomm, (circleMulEquiv n c).inner_map_map]
  simpa only [complexSphereContactForm_def, SymplecticForm.sphereContactForm_apply,
    complexSphereLinearSymplecticForm_apply] using hL.hor y hy v

private theorem real_inner_eq_re_inner_euclidean {n : ℕ}
    (u v : EuclideanSpace ℂ (Fin (n + 1))) : inner ℝ u v = (inner ℂ u v).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ ↦ rfl

private theorem IsHorLiftOn.inner_complex_mvfderiv_eq_zero {n : ℕ}
    {φ : M → ComplexProjectiveSpace n} {L : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    {U : Set M} (hL : IsHorLiftOn I_M φ L U) {y : M} (hy : y ∈ U) (v : TangentSpace I_M y) :
    inner ℂ (L y : EuclideanSpace ℂ (Fin (n + 1)))
      (mvfderiv I_M (fun z ↦ (L z : EuclideanSpace ℂ (Fin (n + 1)))) y v) = 0 := by
  let E := EuclideanSpace ℂ (Fin (n + 1))
  have hdL := ((hL.contMDiffOn y hy).mdifferentiableWithinAt (by simp)).mdifferentiableAt
    (hL.isOpen.mem_nhds hy)
  have hd_coe : mvfderiv I_M (fun z ↦ (L z : E)) y v =
      mvfderiv (𝓡 (2 * n + 1)) (Subtype.val : sphere (0 : E) 1 → E) (L y)
        (mfderiv I_M (𝓡 (2 * n + 1)) L y v) := by
    change mvfderiv I_M (Subtype.val ∘ L) y v = _
    rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp_apply y
      ((contMDiff_coe_sphere (m := 1) (L y)).mdifferentiableAt one_ne_zero) hdL,
      ← mvfderiv_apply_eq_mfderiv_apply]
  rw [hd_coe]
  set W : E := mvfderiv (𝓡 (2 * n + 1)) (Subtype.val : sphere (0 : E) 1 → E) (L y)
    (mfderiv I_M (𝓡 (2 * n + 1)) L y v)
  apply Complex.ext
  · rw [Complex.zero_re]
    exact (real_inner_eq_re_inner_euclidean (L y : E) W).symm.trans
      (inner_coe_mvfderiv_subtypeVal_sphere (L y) (mfderiv I_M (𝓡 (2 * n + 1)) L y v))
  · rw [Complex.zero_im]
    have hhor := hL.hor y hy v
    rw [complexSphereContactForm_def, SymplecticForm.sphereContactForm_apply,
      complexSphereLinearSymplecticForm_apply] at hhor
    have him : inner ℝ (Complex.I • (L y : E)) W = (inner ℂ (L y : E) W).im := by
      rw [real_inner_eq_re_inner_euclidean (Complex.I • (L y : E)) W, inner_smul_left]
      simp [Complex.mul_re]
    change 2⁻¹ * inner ℝ (Complex.I • (L y : E)) W = 0 at hhor
    linarith

variable [IsManifold I_M ∞ M]

private theorem IsHorLiftOn.isOpen_setOf_eq {n : ℕ} {φ : M → ComplexProjectiveSpace n}
    {L₁ L₂ : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1} {U₁ U₂ : Set M}
    (h₁ : IsHorLiftOn I_M φ L₁ U₁) (h₂ : IsHorLiftOn I_M φ L₂ U₂) :
    IsOpen {y | y ∈ U₁ ∧ y ∈ U₂ ∧ L₁ y = L₂ y} := by
  let E := EuclideanSpace ℂ (Fin (n + 1))
  rw [isOpen_iff_mem_nhds]; rintro y ⟨hy₁, hy₂, hyeq⟩
  have hU : IsOpen (U₁ ∩ U₂) := h₁.isOpen.inter h₂.isOpen
  let g : M → ℂ := (fun p : E × E ↦ inner ℂ p.1 p.2) ∘ fun z ↦ ((L₁ z : E), (L₂ z : E))
  have hd₁ : ∀ z ∈ U₁ ∩ U₂, MDifferentiableAt I_M 𝓘(ℝ, E) (fun w ↦ (L₁ w : E)) z := fun z hz ↦
    ((contMDiff_coe_sphere (m := 1) (L₁ z)).mdifferentiableAt one_ne_zero).comp z
      (((h₁.contMDiffOn z hz.1).mdifferentiableWithinAt (by simp)).mdifferentiableAt
        (h₁.isOpen.mem_nhds hz.1))
  have hd₂ : ∀ z ∈ U₁ ∩ U₂, MDifferentiableAt I_M 𝓘(ℝ, E) (fun w ↦ (L₂ w : E)) z := fun z hz ↦
    ((contMDiff_coe_sphere (m := 1) (L₂ z)).mdifferentiableAt one_ne_zero).comp z
      (((h₂.contMDiffOn z hz.2).mdifferentiableWithinAt (by simp)).mdifferentiableAt
        (h₂.isOpen.mem_nhds hz.2))
  have hdg : MDifferentiableOn I_M 𝓘(ℝ, ℂ) g (U₁ ∩ U₂) := fun z hz ↦ by
    have hin : MDifferentiableAt 𝓘(ℝ, E × E) 𝓘(ℝ, ℂ) (fun p : E × E ↦ inner ℂ p.1 p.2)
        ((L₁ z : E), (L₂ z : E)) :=
      (((isBoundedBilinearMap_inner (𝕜 := ℂ) (E := E)).hasFDerivAt
        ((L₁ z : E), (L₂ z : E))).differentiableAt.restrictScalars ℝ).mdifferentiableAt
    exact (hin.comp z ((hd₁ z hz).prodMk_space (hd₂ z hz))).mdifferentiableWithinAt
  have hzero : ∀ z ∈ U₁ ∩ U₂, mfderiv I_M 𝓘(ℝ, ℂ) g z = 0 := fun z hz ↦ by
    obtain ⟨c, hc⟩ :=
      (mk_eq_mk_iff n (L₁ z) (L₂ z)).mp ((h₁.proj z hz.1).trans (h₂.proj z hz.2).symm)
    have hL₁_eq : (L₁ z : E) = (c : ℂ) • (L₂ z : E) := by
      simpa only [Sphere.coe_sphere_smul] using (congrArg Subtype.val hc).symm
    ext v; rw [← mvfderiv_apply_eq_mfderiv_apply]
    change mvfderiv I_M (fun w ↦ inner ℂ (L₁ w : E) (L₂ w : E)) z v = 0
    rw [TauCeti.mvfderiv_inner_apply (𝕜 := ℂ) (hd₁ z hz) (hd₂ z hz)]
    have hterm1 : inner ℂ (mvfderiv I_M (fun w ↦ (L₁ w : E)) z v) (L₂ z : E) = 0 := by
      have hL₂_eq : (L₂ z : E) = ((c⁻¹ : sphere (0 : ℂ) 1) : ℂ) • (L₁ z : E) := by
        rw [hL₁_eq, smul_smul, show ((c⁻¹ : sphere (0 : ℂ) 1) : ℂ) * (c : ℂ) = 1 from
          inv_mul_cancel₀ (ne_zero_of_mem_unit_sphere c), one_smul]
      rw [hL₂_eq, inner_smul_right, ← inner_conj_symm,
        h₁.inner_complex_mvfderiv_eq_zero I_M hz.1 v, map_zero, mul_zero]
    have hterm2 : inner ℂ (L₁ z : E) (mvfderiv I_M (fun w ↦ (L₂ w : E)) z v) = 0 := by
      rw [hL₁_eq, inner_smul_left, h₂.inner_complex_mvfderiv_eq_zero I_M hz.2 v, mul_zero]
    rw [hterm1, hterm2, add_zero]
  have hgy : g y = 1 := by
    change inner ℂ (L₁ y : E) (L₂ y : E) = 1
    rw [hyeq, inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere (L₂ y)]; norm_num
  filter_upwards [hdg.eventuallyEq_const_of_mfderiv_eq_zero hU hzero ⟨hy₁, hy₂⟩,
    hU.mem_nhds ⟨hy₁, hy₂⟩] with z hz hzu
  refine ⟨hzu.1, hzu.2, ?_⟩
  obtain ⟨c, hc⟩ :=
    (mk_eq_mk_iff n (L₁ z) (L₂ z)).mp ((h₁.proj z hzu.1).trans (h₂.proj z hzu.2).symm)
  have hL₁_eq : (L₁ z : E) = (c : ℂ) • (L₂ z : E) := by
    simpa only [Sphere.coe_sphere_smul] using (congrArg Subtype.val hc).symm
  have hgz : inner ℂ (L₁ z : E) (L₂ z : E) = 1 := hz.trans hgy
  rw [hL₁_eq, inner_smul_left, inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere (L₂ z)] at hgz
  have hc_conj : (starRingEnd ℂ) (c : ℂ) = 1 := by simpa using hgz
  have hc1 : (c : ℂ) = 1 := by simpa using congrArg (starRingEnd ℂ) hc_conj
  exact hc.symm.trans (Subtype.ext <| by rw [Sphere.coe_sphere_smul, hc1, one_smul])

variable [FiniteDimensional ℝ E_M] [T2Space M]

private theorem exists_isHorLiftOn {n : ℕ} {φ : M → ComplexProjectiveSpace n}
    (hφ : (isNondegenerate_fubiniStudyKahlerFormFour n).IsLagrangianImmersion I_M φ) (x : M) :
    ∃ L U, x ∈ U ∧ IsHorLiftOn I_M φ L U := by
  let E := EuclideanSpace ℂ (Fin (n + 1))
  obtain ⟨k, hk⟩ := exists_mem_affineOpen (φ x)
  let U : TopologicalSpace.Opens M :=
    ⟨φ ⁻¹' affineOpen k, (isOpen_affineOpen k).preimage hφ.isImmersion.contMDiff.continuous⟩
  have hxU : x ∈ (U : Set M) := hk
  let σ : U → sphere (0 : E) 1 := fun y ↦ affineSphereSection n k (affineChart k (φ y.1))
  have hσ_sm : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ σ := fun y ↦ by
    have hchart : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (affineChart k) (φ y.1) := by
      simpa only [modelWithCornersSelf_restrictScalars] using
        ((contMDiffOn_affineChart k ∞).contMDiffAt
          ((isOpen_affineOpen k).mem_nhds y.2)).restrictScalars ℝ
    exact (contMDiff_affineSphereSection n k).contMDiffAt.comp _
      (hchart.comp y ((hφ.isImmersion.contMDiff y.1).comp y (contMDiff_subtype_val y)))
  have hmkσ : mk n ∘ σ = φ ∘ Subtype.val := funext fun y ↦ by
    simp only [Function.comp_apply, σ, mk_affineSphereSection]
    exact (affineChart k).left_inv (by rw [affineChart_source]; exact y.2)
  let α : SmoothForm I_M U ℝ 1 := SmoothForm.mpullback σ hσ_sm (complexSphereContactForm n)
  have hclosed : mextDeriv (I := I_M) α.1 = 0 := by
    refine (SmoothForm.isClosed_def α).mp ?_
    rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_mpullback,
      ← mpullback_mk_fubiniStudyKahlerFormFour, SmoothForm.mpullback_mpullback]
    have haux : ∀ (f g : U → ComplexProjectiveSpace n) (hf : ContMDiff I_M _ ∞ f)
        (hg : ContMDiff I_M _ ∞ g), f = g →
        SmoothForm.mpullback f hf (fubiniStudyKahlerFormFour n) =
          SmoothForm.mpullback g hg (fubiniStudyKahlerFormFour n) := by
      rintro f g hf hg rfl; rfl
    rw [haux _ _ _ ((hφ.isImmersion.contMDiff).comp contMDiff_subtype_val) hmkσ]
    exact ((isNondegenerate_fubiniStudyKahlerFormFour n).isIsotropicMap_iff_mpullback_eq_zero
      ((hφ.isImmersion.contMDiff).comp contMDiff_subtype_val)).mp
      (hφ.comp_subtype_val U).isIsotropicMap
  obtain ⟨θ, hθ_sm, V, hxV, hθV⟩ := TauCeti.exists_contMDiff_isPrimitiveOn (I := I_M) (r := ⊤)
    (by simp) ((isSmoothForm_def ∞ α.1).mpr α.contMDiff) hclosed ⟨x, hxU⟩
  let phase : ℝ → ℂ := fun t ↦ Complex.exp (((-2 * t : ℝ) : ℂ) * Complex.I)
  have hphase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I (-2 * t)
  have hphase_deriv (t : ℝ) : HasDerivAt phase (Complex.I * (-2 : ℂ) * phase t) t := by
    have hin : HasDerivAt (fun s : ℝ ↦ ((-2 * s : ℝ) : ℂ) * Complex.I)
        (((-2 : ℝ) : ℂ) * Complex.I) t := by
      simpa [id_eq, mul_one] using
        (((hasDerivAt_id t).const_mul (-2 : ℝ)).ofReal_comp).mul_const Complex.I
    simpa only [phase, show Complex.exp (((-2 * t : ℝ) : ℂ) * Complex.I) *
        (((-2 : ℝ) : ℂ) * Complex.I) =
      Complex.I * (-2 : ℂ) * Complex.exp (((-2 * t : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      using hin.cexp
  have hphase_cd : ContDiff ℝ ∞ phase :=
    (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const)).cexp
  have hvec_sm : ContMDiff I_M 𝓘(ℝ, E) ∞ (fun y : U ↦ phase (θ y) • (σ y : E)) := by
    have hbil : ContDiff ℝ ∞ (fun p : ℂ × E ↦ p.1 • p.2) :=
      (ContinuousLinearMap.lsmul ℝ ℂ (E := E)).isBoundedBilinearMap.contDiff
    exact hbil.contMDiff.comp ((hphase_cd.contMDiff.comp hθ_sm).prodMk_space
      ((contMDiff_coe_sphere.of_le le_top).comp hσ_sm))
  have hmem_L (y : U) : phase (θ y) • (σ y : E) ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, hphase_norm, norm_eq_of_mem_sphere (σ y), one_mul]
  let L_U : U → sphere (0 : E) 1 := Set.codRestrict (fun y : U ↦ phase (θ y) • (σ y : E)) _ hmem_L
  have hL_U_sm : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ L_U := hvec_sm.codRestrict_sphere hmem_L
  let L : M → sphere (0 : E) 1 :=
    Subtype.val.extend L_U (fun y ↦ Classical.choose (mk_surjective n (φ y)))
  let W : Set M := Subtype.val '' V
  have hW_open : IsOpen W := U.isOpen.isOpenMap_subtype_val V hθV.isOpen
  refine ⟨L, W, ⟨⟨x, hxU⟩, hxV, rfl⟩, hW_open, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy v ↦ ?_⟩
  · rcases hy with ⟨u, -, rfl⟩
    exact ((hL_U_sm u).extend_subtypeVal _).contMDiffWithinAt
  · rcases hy with ⟨u, -, rfl⟩
    have hLu : L u.1 = L_U u := Subtype.val_injective.extend_apply _ _ u
    rw [hLu]
    let c : sphere (0 : ℂ) 1 := ⟨phase (θ u), by simp [hphase_norm]⟩
    have hce : L_U u = c • σ u := Subtype.ext (by simp [L_U, c, Sphere.coe_sphere_smul])
    rw [hce, mk_smul]; exact congrFun hmkσ u
  · rcases hy with ⟨u, huV, rfl⟩
    have hL_ext (z : U) : L z.1 = L_U z := Subtype.val_injective.extend_apply _ _ z
    let vU : TangentSpace I_M u := (Manifold.tangentSpaceOpenEquiv (I := I_M) u).symm v
    have hv_sub : mfderiv I_M I_M (Subtype.val : U → M) u vU = v := by
      rw [mfderiv_subtype_val]
      exact (Manifold.tangentSpaceOpenEquiv (I := I_M) u).apply_symm_apply v
    have hd_coe : mvfderiv (𝓡 (2 * n + 1)) (Subtype.val : sphere (0 : E) 1 → E) (L u.1)
        (mfderiv I_M (𝓡 (2 * n + 1)) L u.1 v) =
        mvfderiv I_M (fun z : U ↦ (L_U z : E)) u vU := by
      let coeS : sphere (0 : E) 1 → E := Subtype.val
      let subM : U → M := Subtype.val
      have h1 : mvfderiv (𝓡 (2 * n + 1)) coeS (L u.1)
          (mfderiv I_M (𝓡 (2 * n + 1)) L u.1 v) =
          mvfderiv I_M (coeS ∘ L) u.1 v :=
        (mvfderiv_comp_apply u.1
          ((contMDiff_coe_sphere (m := 1) (L u.1)).mdifferentiableAt one_ne_zero)
          (((hL_U_sm u).extend_subtypeVal _).mdifferentiableAt (by simp)) v).symm
      have hsub_diff : MDifferentiableAt I_M I_M subM u :=
        (contMDiff_subtype_val (n := ∞) u).mdifferentiableAt (by simp)
      have hcomp_diff : MDifferentiableAt I_M 𝓘(ℝ, E) (coeS ∘ L) u.1 :=
        ((contMDiff_coe_sphere (m := 1) (L u.1)).mdifferentiableAt one_ne_zero).comp u.1
          (((hL_U_sm u).extend_subtypeVal _).mdifferentiableAt (by simp))
      have hfun_eq : (fun z : U ↦ (L_U z : E)) = (coeS ∘ L) ∘ subM :=
        funext fun z ↦ by rw [Function.comp_apply, Function.comp_apply, hL_ext z]
      have h2 := mvfderiv_comp_apply u hcomp_diff hsub_diff vU
      change mvfderiv I_M ((coeS ∘ L) ∘ subM) u vU =
        mvfderiv I_M (coeS ∘ L) u.1 (mfderiv I_M I_M subM u vU) at h2
      rw [h1, hfun_eq, h2, hv_sub]
    have hprod : mvfderiv I_M (fun z : U ↦ (L_U z : E)) u vU =
        ((Complex.I * (-2 : ℂ) * phase (θ u)) * (mvfderiv I_M θ u vU : ℂ)) • (σ u : E) +
          phase (θ u) • mvfderiv I_M (fun z : U ↦ (σ z : E)) u vU := by
      have hd_f : HasFDerivAt phase (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (Complex.I * (-2 : ℂ) * phase (θ u))) (θ u) := (hphase_deriv (θ u)).hasFDerivAt
      have hd_p : HasMFDerivAt I_M 𝓘(ℝ, ℂ) (fun z : U ↦ phase (θ z)) u
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (Complex.I * (-2 : ℂ) * phase (θ u))).comp (mfderiv I_M 𝓘(ℝ, ℝ) θ u)) :=
        hd_f.hasMFDerivAt.comp u ((hθ_sm u).mdifferentiableAt (by simp)).hasMFDerivAt
      have hd_σ : MDifferentiableAt I_M 𝓘(ℝ, E) (fun z : U ↦ (σ z : E)) u :=
        ((contMDiff_coe_sphere (m := 1) (σ u)).mdifferentiableAt one_ne_zero).comp u
          ((hσ_sm u).mdifferentiableAt (by simp))
      have hsm_fderiv := ((ContinuousLinearMap.lsmul ℝ ℂ (E := E)).isBoundedBilinearMap.hasFDerivAt
        (phase (θ u), (σ u : E)))
      have hpair : HasMFDerivAt I_M 𝓘(ℝ, ℂ × E) (fun z : U ↦ (phase (θ z), (σ z : E))) u
          ((mvfderiv I_M (fun z : U ↦ phase (θ z)) u).prod
            (mvfderiv I_M (fun z : U ↦ (σ z : E)) u)) :=
        hd_p.mdifferentiableAt.hasMFDerivAt.prodMk hd_σ.hasMFDerivAt
      have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt (I := I_M)
        (φ := fun x : ℂ × E ↦ ContinuousLinearMap.lsmul ℝ ℂ x.1 x.2)
        (g := fun z : U ↦ (phase (θ z), (σ z : E))) (x := u)
        hsm_fderiv.differentiableAt hpair.mdifferentiableAt vU
      have hdpv : mvfderiv I_M (fun z : U ↦ phase (θ z)) u vU =
          (Complex.I * (-2 : ℂ) * phase (θ u)) * (mvfderiv I_M θ u vU : ℂ) := by
        have hcomp_p := TauCeti.mvfderiv_comp_apply_of_differentiableAt (I := I_M)
          (φ := phase) (g := θ) (x := u)
          hd_f.differentiableAt ((hθ_sm u).mdifferentiableAt (by simp)) vU
        change mvfderiv I_M (phase ∘ θ) u vU = _ at hcomp_p
        rw [show (fun z : U ↦ phase (θ z)) = phase ∘ θ from rfl, hcomp_p, hd_f.fderiv,
          ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
          Complex.real_smul, mul_comm]
      have hpair_eq : mvfderiv I_M (fun z : U ↦ (phase (θ z), (σ z : E))) u vU =
          (mvfderiv I_M (fun z : U ↦ phase (θ z)) u vU,
            mvfderiv I_M (fun z : U ↦ (σ z : E)) u vU) := by
        rw [mvfderiv_apply_eq_mfderiv_apply, hpair.mfderiv]; rfl
      change mvfderiv I_M ((fun x : ℂ × E ↦ ContinuousLinearMap.lsmul ℝ ℂ x.1 x.2) ∘
        fun z : U ↦ (phase (θ z), (σ z : E))) u vU = _
      rw [hcomp, hsm_fderiv.fderiv, hpair_eq, hdpv]
      simp only [IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.lsmul_apply]
      exact add_comm _ _
    have hθv : mvfderiv I_M θ u vU = α.1 u ![vU] := by
      have hprim := congrArg (fun A ↦ A ![vU]) (hθV.mextDeriv_eq u huV)
      rwa [mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply] at hprim
    have hαv : α.1 u ![vU] = 2⁻¹ * inner ℝ (Complex.I • (σ u : E))
        (mvfderiv I_M (fun z : U ↦ (σ z : E)) u vU) := by
      have h1 : α.1 u ![vU] = (complexSphereContactForm n).1 (σ u)
          ![mfderiv I_M (𝓡 (2 * n + 1)) σ u vU] := by
        rw [SmoothForm.mpullback_apply]; congr 1; ext i; fin_cases i; rfl
      rw [h1, complexSphereContactForm_def, SymplecticForm.sphereContactForm_apply,
        complexSphereLinearSymplecticForm_apply]
      congr 2
      exact (mvfderiv_comp_apply u
        ((contMDiff_coe_sphere (m := 1) (σ u)).mdifferentiableAt one_ne_zero)
        ((hσ_sm u).mdifferentiableAt (by simp)) vU).symm
    rw [complexSphereContactForm_def, SymplecticForm.sphereContactForm_apply,
      complexSphereLinearSymplecticForm_apply, hd_coe, hprod, hL_ext u]
    let c : sphere (0 : ℂ) 1 := ⟨phase (θ u), by simp [hphase_norm]⟩
    have hc_coe : (c : ℂ) = phase (θ u) := rfl
    change 2⁻¹ * inner ℝ (Complex.I • (phase (θ u) • (σ u : E))) _ = 0
    rw [inner_add_right]
    have hterm1 : inner ℝ (Complex.I • (phase (θ u) • (σ u : E)))
        (((Complex.I * (-2 : ℂ) * phase (θ u)) * (mvfderiv I_M θ u vU : ℂ)) • (σ u : E)) =
        -2 * mvfderiv I_M θ u vU := by
      have h1 : Complex.I • (phase (θ u) • (σ u : E)) =
          circleMulEquiv n c (Complex.I • (σ u : E)) := by
        rw [circleMulEquiv_apply, hc_coe, smul_smul, mul_comm, ← smul_smul]
      have h2 : ((Complex.I * (-2 : ℂ) * phase (θ u)) * (mvfderiv I_M θ u vU : ℂ)) • (σ u : E) =
          circleMulEquiv n c ((-2 * mvfderiv I_M θ u vU : ℝ) • (Complex.I • (σ u : E))) := by
        rw [circleMulEquiv_apply, hc_coe, ← Complex.coe_smul, smul_smul, smul_smul]
        congr 1; push_cast; ring
      rw [h1, h2, (circleMulEquiv n c).inner_map_map, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_smul, Complex.norm_I, one_mul,
        norm_eq_of_mem_sphere (σ u), one_pow, mul_one]
    have hterm2 : inner ℝ (Complex.I • (phase (θ u) • (σ u : E)))
        (phase (θ u) • mvfderiv I_M (fun z : U ↦ (σ z : E)) u vU) =
        inner ℝ (Complex.I • (σ u : E)) (mvfderiv I_M (fun z : U ↦ (σ z : E)) u vU) := by
      have h1 : Complex.I • (phase (θ u) • (σ u : E)) =
          circleMulEquiv n c (Complex.I • (σ u : E)) := by
        rw [circleMulEquiv_apply, hc_coe, smul_smul, mul_comm, ← smul_smul]
      have h2 : phase (θ u) • mvfderiv I_M (fun z : U ↦ (σ z : E)) u vU =
          circleMulEquiv n c (mvfderiv I_M (fun z : U ↦ (σ z : E)) u vU) := by
        rw [circleMulEquiv_apply, hc_coe]
      rw [h1, h2, (circleMulEquiv n c).inner_map_map]
    rw [hterm1, hterm2, hθv, hαv]; ring

/-- **Reckziegel's Global Horizontal Lift Existence Theorem.**
Every smooth Lagrangian immersion `φ : M → ℂPⁿ(4)` from a simply connected smooth manifold `M`
admits a global smooth horizontal lift `F : M → S²ⁿ⁺¹` (`mk n ∘ F = φ`, `F^* α = 0`), uniquely
determined by a chosen lift at a basepoint `x₀`. -/
theorem exists_contMDiff_horizontalLift [SimplyConnectedSpace M] {n : ℕ}
    {φ : M → ComplexProjectiveSpace n}
    (hφ : (isNondegenerate_fubiniStudyKahlerFormFour n).IsLagrangianImmersion I_M φ)
    (x₀ : M) (z₀ : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (hz₀ : mk n z₀ = φ x₀) :
    ∃ F : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1,
      F x₀ = z₀ ∧ ContMDiff I_M (𝓡 (2 * n + 1)) ∞ F ∧ mk n ∘ F = φ ∧
        IsHorizontalMap I_M (complexSphereContactForm n).kerDistribution F := by
  let S := sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1
  let P : Type _ := M × S
  let graph (L : M → S) (y : M) : P := (y, L y)
  let tP : TopologicalSpace P :=
    .generateFrom {G | ∃ L U, IsHorLiftOn I_M φ L U ∧ G = graph L '' U}
  have hopen_graph {L : M → S} {U : Set M} (hL : IsHorLiftOn I_M φ L U) :
      IsOpen (graph L '' U) := TopologicalSpace.GenerateOpen.basic _ ⟨L, U, hL, rfl⟩
  have hcont_graph {L : M → S} {U : Set M} (hL : IsHorLiftOn I_M φ L U) :
      ContinuousOn (graph L) U := fun y hy ↦ ContinuousAt.continuousWithinAt <|
    TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr <| by
      rintro _ ⟨L', V, hL', rfl⟩ ⟨w, hwV, hw⟩
      obtain ⟨rfl, hwy⟩ := Prod.mk.inj hw
      filter_upwards [(hL.isOpen_setOf_eq I_M hL').mem_nhds ⟨hy, hwV, hwy.symm⟩] with z hz
      exact ⟨z, hz.2.1, Prod.ext rfl hz.2.2.symm⟩
  let EP : Type _ := {e : P // mk n e.2 = φ e.1}
  let pEP : EP → M := fun e ↦ e.1.1
  let gEP (L : M → S) (U : Set M) (hL : IsHorLiftOn I_M φ L U) : Set EP :=
    Subtype.val ⁻¹' (graph L '' U)
  have hopen_gEP {L : M → S} {U : Set M} (hL : IsHorLiftOn I_M φ L U) : IsOpen (gEP L U hL) :=
    (hopen_graph hL).preimage continuous_subtype_val
  choose L_loc U_loc hxU hL_loc using exists_isHorLiftOn I_M hφ
  have : LocallyPathConnectedSpace H_M := I_M.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H_M M
  have : Nonempty (M → EP) := ⟨fun y ↦ ⟨(y, L_loc y y), (hL_loc y).proj y (hxU y)⟩⟩
  have hcov : IsCoveringMap pEP := by
    let c (i : WithDiscreteTopology (sphere (0 : ℂ) 1)) : sphere (0 : ℂ) 1 :=
      WithTopology.ofTopology i
    let sheet (x : M) (i : WithDiscreteTopology (sphere (0 : ℂ) 1)) : Set EP :=
      gEP (fun y ↦ c i • L_loc x y) (U_loc x) ((hL_loc x).smul I_M (c i))
    refine IsCoveringMap.mk pEP _ (fun x ↦ (hL_loc x).isOpen.trivializationDiscrete (sheet x)
      (U_loc x) (fun i W hWU ↦ ⟨fun hW ↦ ?_, fun hW ↦ ?_⟩) (fun i e₁ h₁ e₂ h₂ hproj ↦ ?_)
      (fun i y hy ↦ ?_) (fun i j hij ↦ ?_) fun e he ↦ ?_) hxU
    · have hsub_eq : pEP ⁻¹' W ∩ sheet x i =
          gEP (fun y ↦ c i • L_loc x y) W (((hL_loc x).smul I_M (c i)).mono I_M hW hWU) := by
        ext ⟨⟨y, z⟩, hz⟩; constructor
        · rintro ⟨hyW, ⟨w, -, hw⟩⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw; exact ⟨w, hyW, rfl⟩
        · rintro ⟨w, hwW, hw⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
          exact ⟨hwW, ⟨w, hWU hwW, rfl⟩⟩
      rw [hsub_eq]; exact hopen_gEP (((hL_loc x).smul I_M (c i)).mono I_M hW hWU)
    · rcases isOpen_induced_iff.mp hW with ⟨T, hT, hTeq⟩
      have hpre : W = U_loc x ∩ (graph (fun y ↦ c i • L_loc x y)) ⁻¹' T := by
        ext y; constructor
        · intro hyW
          have hmem : (⟨(y, c i • L_loc x y), by rw [mk_smul, (hL_loc x).proj y (hWU hyW)]⟩ : EP) ∈
              pEP ⁻¹' W ∩ sheet x i := ⟨hyW, ⟨y, hWU hyW, rfl⟩⟩
          rw [← hTeq] at hmem; exact ⟨hWU hyW, hmem⟩
        · rintro ⟨hyU, hyT⟩
          have hmem : (⟨(y, c i • L_loc x y), by rw [mk_smul, (hL_loc x).proj y hyU]⟩ : EP) ∈
              Subtype.val ⁻¹' T := hyT
          rw [hTeq] at hmem; exact hmem.1
      rw [hpre]
      exact (hcont_graph ((hL_loc x).smul I_M (c i))).isOpen_inter_preimage (hL_loc x).isOpen hT
    · rcases h₁ with ⟨y₁, -, hy₁⟩; rcases h₂ with ⟨y₂, -, hy₂⟩
      obtain ⟨hp₁, hz₁⟩ := Prod.mk.inj hy₁; obtain ⟨hp₂, hz₂⟩ := Prod.mk.inj hy₂
      have hy : y₁ = y₂ := hp₁.trans (hproj.trans hp₂.symm)
      subst hy
      exact Subtype.ext (Prod.ext hproj (hz₁.symm.trans hz₂))
    · exact ⟨⟨(y, c i • L_loc x y), by rw [mk_smul, (hL_loc x).proj y hy]⟩, ⟨y, hy, rfl⟩, rfl⟩
    · refine disjoint_left.mpr fun e he₁ he₂ ↦ ?_
      rcases he₁ with ⟨y₁, -, hy₁⟩; rcases he₂ with ⟨y₂, -, hy₂⟩
      have h₁ : (y₁, c i • L_loc x y₁) = (e.1.1, e.1.2) := hy₁
      have h₂ : (y₂, c j • L_loc x y₂) = (e.1.1, e.1.2) := hy₂
      obtain ⟨hp₁, hz₁⟩ := Prod.mk.inj h₁; obtain ⟨hp₂, hz₂⟩ := Prod.mk.inj h₂
      have hy : y₁ = y₂ := hp₁.trans hp₂.symm; subst hy
      have heq_c : c i = c j := by
        have hcoe : (c i : ℂ) • (L_loc x y₁ : EuclideanSpace ℂ (Fin (n + 1))) =
            (c j : ℂ) • (L_loc x y₁ : EuclideanSpace ℂ (Fin (n + 1))) := by
          simpa only [Sphere.coe_sphere_smul] using congrArg Subtype.val (hz₁.trans hz₂.symm)
        have hsub0 : ((c i : ℂ) - (c j : ℂ)) •
            (L_loc x y₁ : EuclideanSpace ℂ (Fin (n + 1))) = 0 := by rw [sub_smul, hcoe, sub_self]
        exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right
          (ne_zero_of_mem_unit_sphere (L_loc x y₁))))
      exact hij (WithTopology.ofTopology_injective _ heq_c)
    · rcases e with ⟨⟨y, z⟩, hz⟩
      obtain ⟨u, hu⟩ := (mk_eq_mk_iff n z (L_loc x y)).mp (hz.trans ((hL_loc x).proj y he).symm)
      exact mem_iUnion.mpr ⟨WithTopology.toTopology _ u, y, he,
        Prod.ext rfl (by simp only [c, WithTopology.ofTopology_toTopology]; exact hu)⟩
  obtain ⟨s, ⟨hs0, hsp⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id M) x₀ ⟨(x₀, z₀), hz₀⟩ rfl
  let F : M → S := fun y ↦ (s y).1.2
  have hproj_s (y : M) : (s y).1.1 = y := congrFun hsp y
  have hF_loc (x : M) : ∃ c : sphere (0 : ℂ) 1, F =ᶠ[𝓝 x] fun y ↦ c • L_loc x y := by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff n (F x) (L_loc x x)).mp
      (((s x).2.trans (congrArg φ (hproj_s x))).trans ((hL_loc x).proj x (hxU x)).symm)
    have hmem : s x ∈ gEP (fun y ↦ c • L_loc x y) (U_loc x) ((hL_loc x).smul I_M c) :=
      ⟨x, hxU x, Prod.ext (hproj_s x).symm hc⟩
    refine ⟨c, ?_⟩
    filter_upwards [s.continuous.continuousAt.preimage_mem_nhds
      ((hopen_gEP ((hL_loc x).smul I_M c)).mem_nhds hmem)] with y hy
    rcases hy with ⟨w, -, hw⟩; obtain ⟨hw1, hw2⟩ := Prod.mk.inj hw
    have hwy : w = y := hw1.trans (hproj_s y)
    subst hwy; exact hw2.symm
  have hF_sm : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ F := fun x ↦ by
    obtain ⟨c, hc⟩ := hF_loc x
    exact (((((hL_loc x).smul I_M c).contMDiffOn x (hxU x)).contMDiffAt
      ((hL_loc x).isOpen.mem_nhds (hxU x))).congr_of_eventuallyEq hc)
  refine ⟨F, by simp [F, hs0], hF_sm, funext fun y ↦ (s y).2.trans (congrArg φ (hproj_s y)), ?_⟩
  rw [SmoothForm.isHorizontalMap_kerDistribution_iff_mpullback_eq_zero _ hF_sm]
  refine Subtype.ext (funext fun x ↦ ?_)
  obtain ⟨c, hc⟩ := hF_loc x
  rw [SmoothForm.coe_mpullback, hc.mpullback_eq (complexSphereContactForm n).1]
  ext v
  change mpullback I_M (𝓡 (2 * n + 1)) (fun y ↦ c • L_loc x y) (complexSphereContactForm n).1 x v =
    0
  rw [show v = ![v 0] by ext i; fin_cases i; rfl, TauCeti.mpullback_apply,
    show (fun i ↦ mfderiv I_M (𝓡 (2 * n + 1)) (fun y ↦ c • L_loc x y) x (![v 0] i)) =
      ![mfderiv I_M (𝓡 (2 * n + 1)) (fun y ↦ c • L_loc x y) x (v 0)] by
      ext i; fin_cases i; rfl]
  exact ((hL_loc x).smul I_M c).hor x (hxU x) (v 0)

/-- **Reckziegel's Horizontal Legendrian Lift Theorem (`S²ⁿ⁺¹ ⊂ ℂⁿ⁺¹`).** -/
theorem exists_horizontalLegendrianLift [I_M.Boundaryless] [SimplyConnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    {n : ℕ} {φ : M → ComplexProjectiveSpace n}
    (hφ_lag : (isNondegenerate_fubiniStudyKahlerFormFour n).IsLagrangianImmersion I_M φ)
    (hφ_iso : IsIsometricImmersion I_M 𝓘(ℝ, Fin n → ℂ) ∞ φ) :
    ∃ F : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1,
      mk n ∘ F = φ ∧
      IsLegendrianImmersion I_M (complexSphereContactForm n).kerDistribution F ∧
      IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ F ∧
      (∀ x (u v : TangentSpace I_M x),
        inner ℝ (manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) F x u v)
          ((complexSphereSasakianStructure n).ξ (F x)) = 0) ∧
      (∀ x (u v : TangentSpace I_M x),
        mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) (F x)
          (manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) F x u v) =
          tangentSpaceCast 𝓘(ℝ, Fin n → ℂ) (φ x) (mk n (F x))
            (manifoldSecondFundamentalForm I_M 𝓘(ℝ, Fin n → ℂ) φ x u v)) ∧
      (∀ x (u v : TangentSpace I_M x),
        ‖manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) F x u v‖ =
          ‖manifoldSecondFundamentalForm I_M 𝓘(ℝ, Fin n → ℂ) φ x u v‖) ∧
      (∀ x {m : ℕ} (b : Fin m → TangentSpace I_M x),
        ∑ i, ∑ j, ‖manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) F x (b i) (b j)‖ ^ 2 =
          ∑ i, ∑ j, ‖manifoldSecondFundamentalForm I_M 𝓘(ℝ, Fin n → ℂ) φ x (b i) (b j)‖ ^ 2) ∧
      (∀ x, ‖immersionMeanCurvature I_M (𝓡 (2 * n + 1)) F x‖ =
        ‖immersionMeanCurvature I_M 𝓘(ℝ, Fin n → ℂ) φ x‖) := by
  have : Nonempty M := PathConnectedSpace.nonempty
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨z₀, hz₀⟩ := mk_surjective n (φ x₀)
  obtain ⟨F, -, hF_sm, hproj, hhor⟩ := exists_contMDiff_horizontalLift I_M hφ_lag x₀ z₀ hz₀
  cases hproj
  exact ⟨F, rfl, isLegendrianImmersion_of_horizontalLift I_M hφ_lag hF_sm rfl hhor,
    isIsometricImmersion_of_horizontalLift I_M hφ_iso hF_sm rfl hhor,
    inner_manifoldSecondFundamentalForm_ξ_eq_zero I_M hF_sm hhor,
    fun x u v ↦ by
      simpa [tangentSpaceCast] using
        mfderiv_mk_manifoldSecondFundamentalForm_horizontalLift I_M hF_sm hhor x u v,
    norm_manifoldSecondFundamentalForm_horizontalLift_mk I_M hF_sm hhor,
    fun x _ b ↦ sum_norm_sq_manifoldSecondFundamentalForm_horizontalLift_mk I_M hF_sm hhor x b,
    norm_immersionMeanCurvature_horizontalLift_mk I_M hF_sm hhor⟩

section RealReckziegelLift

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private theorem manifoldSecondFundamentalForm_comp_complexToRealSphereIsometry
    [I_M.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    {n : ℕ} {F : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hF_sm : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ F) (x : M) (u v : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) (complexToRealSphereIsometry n ∘ F) x u v =
      mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) (complexToRealSphereIsometry n) (F x)
        (manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) F x u v) := by
  let Φ := complexToRealSphereIsometry n
  have hΦF_sm : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ (Φ ∘ F) := Φ.contMDiff.comp hF_sm
  have hF2 : ContMDiff I_M (𝓡 (2 * n + 1)) 2 F := hF_sm.of_le (by simp)
  have hd (w : TangentSpace I_M x) :
      immersionSecondFundamentalFormDiag I_M (𝓡 (2 * n + 1)) (Φ ∘ F) x w =
        mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) Φ (F x)
          (immersionSecondFundamentalFormDiag I_M (𝓡 (2 * n + 1)) F x w) :=
    immersionSecondFundamentalFormDiag_comp_isometry I_M (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1))
      Φ.isLocalRiemannianIsometry hF2 x w
  refine smul_right_injective (TangentSpace (𝓡 (2 * n + 1)) (Φ (F x))) (two_ne_zero (α := ℝ)) ?_
  dsimp only
  rw [manifoldSecondFundamentalForm_two_smul I_M (𝓡 (2 * n + 1)) ((hΦF_sm x).of_le (by simp)),
    ← map_smul, manifoldSecondFundamentalForm_two_smul I_M (𝓡 (2 * n + 1))
      ((hF_sm x).of_le (by simp)), map_sub, map_sub, hd (u + v), hd u, hd v]

private theorem mfderiv_hopfProjReal_comp_complexToRealSphereIsometry {n : ℕ}
    (z : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (w : TangentSpace (𝓡 (2 * n + 1)) z) :
    mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (hopfProjReal n)
      (complexToRealSphereIsometry n z)
      (mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) (complexToRealSphereIsometry n) z w) =
      tangentSpaceCast 𝓘(ℝ, Fin n → ℂ) (mk n z)
        (hopfProjReal n (complexToRealSphereIsometry n z))
        (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) z w) := by
  let Φ := complexToRealSphereIsometry n
  have h1 : mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (hopfProjReal n) (Φ z)
      (mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) Φ z w) =
      mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (hopfProjReal n ∘ Φ) z w :=
    (mfderiv_comp_apply z ((contMDiff_hopfProjReal n (Φ z)).mdifferentiableAt (by simp))
      (Φ.mdifferentiableAt z) w).symm
  have hfun : hopfProjReal n ∘ (Φ : _ → _) = mk n := funext fun p ↦ by
    rw [Function.comp_apply, hopfProjReal_def, Function.comp_apply, Φ.symm_apply_apply]
  have hcast : ∀ (g₁ g₂ : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ComplexProjectiveSpace n),
      g₁ = g₂ →
      mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) g₁ z w =
        tangentSpaceCast 𝓘(ℝ, Fin n → ℂ) (g₂ z) (g₁ z)
          (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) g₂ z w) := by
    rintro g₁ g₂ rfl; simp [tangentSpaceCast]
  exact h1.trans (hcast (hopfProjReal n ∘ Φ) (mk n) hfun)

/-- **Reckziegel's Horizontal Legendrian Lift Theorem (Real Euclidean Model `S²ⁿ⁺¹ ⊂ ℝ²ⁿ⁺²`).** -/
theorem exists_horizontalLegendrianLift_real [I_M.Boundaryless] [SimplyConnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    {n : ℕ} {φ : M → ComplexProjectiveSpace n}
    (hφ_lag : (isNondegenerate_fubiniStudyKahlerFormFour n).IsLagrangianImmersion I_M φ)
    (hφ_iso : IsIsometricImmersion I_M 𝓘(ℝ, Fin n → ℂ) ∞ φ) :
    ∃ F : M → sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1,
      hopfProjReal n ∘ F = φ ∧
      IsLegendrianImmersion I_M (stdSphereContactForm n).kerDistribution F ∧
      IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ F ∧
      (∀ x (u v : TangentSpace I_M x),
        inner ℝ (manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) F x u v)
          ((Manifold.stdSphereSasakianStructure n).ξ (F x)) = 0) ∧
      (∀ x (u v : TangentSpace I_M x),
        mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (hopfProjReal n) (F x)
          (manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) F x u v) =
          tangentSpaceCast 𝓘(ℝ, Fin n → ℂ) (φ x) (hopfProjReal n (F x))
            (manifoldSecondFundamentalForm I_M 𝓘(ℝ, Fin n → ℂ) φ x u v)) ∧
      (∀ x (u v : TangentSpace I_M x),
        ‖manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) F x u v‖ =
          ‖manifoldSecondFundamentalForm I_M 𝓘(ℝ, Fin n → ℂ) φ x u v‖) ∧
      (∀ x {m : ℕ} (b : Fin m → TangentSpace I_M x),
        ∑ i, ∑ j, ‖manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) F x (b i) (b j)‖ ^ 2 =
          ∑ i, ∑ j, ‖manifoldSecondFundamentalForm I_M 𝓘(ℝ, Fin n → ℂ) φ x (b i) (b j)‖ ^ 2) ∧
      (∀ x, ‖immersionMeanCurvature I_M (𝓡 (2 * n + 1)) F x‖ =
        ‖immersionMeanCurvature I_M 𝓘(ℝ, Fin n → ℂ) φ x‖) := by
  obtain ⟨F, hproj, hleg, hiso, hξ, hdπ, hB, -, hH⟩ :=
    exists_horizontalLegendrianLift I_M hφ_lag hφ_iso
  let Φ := complexToRealSphereIsometry n
  have hF_sm : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ F := hleg.isImmersion.contMDiff
  have hΦF_sm : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ (Φ ∘ F) := Φ.contMDiff.comp hF_sm
  have hΦ_leg : IsLegendrianImmersion I_M (stdSphereContactForm n).kerDistribution (Φ ∘ F) :=
    (isLegendrianImmersion_diffeomorph_comp_iff Φ.toDiffeomorph
      ((isContactForm_complexSphereContactForm n).isContactDistribution_kerDistribution (n := 1))
      ((isContactForm_stdSphereContactForm n).isContactDistribution_kerDistribution (n := 1))
      fun z v ↦ by
        rw [← mpullback_complexToRealSphereIsometry_stdSphereContactForm n,
          SmoothForm.kerDistribution_mpullback]
        rfl).mpr hleg
  have hΦ_iso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ (Φ ∘ F) := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    refine ⟨hΦF_sm, fun x u v ↦ ?_⟩
    have hcu := mfderiv_comp_apply x (Φ.mdifferentiableAt (F x))
      ((hF_sm x).mdifferentiableAt (by simp)) u
    have hcv := mfderiv_comp_apply x (Φ.mdifferentiableAt (F x))
      ((hF_sm x).mdifferentiableAt (by simp)) v
    rw [hcu, hcv, Φ.inner_mfderiv, hiso.inner_mfderiv]
  have hB_eq (x : M) (u v : TangentSpace I_M x) :
      manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) (Φ ∘ F) x u v =
        mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) Φ (F x)
          (manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) F x u v) :=
    manifoldSecondFundamentalForm_comp_complexToRealSphereIsometry I_M hF_sm x u v
  have hnorm_B (x : M) (u v : TangentSpace I_M x) :
      ‖manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) (Φ ∘ F) x u v‖ =
        ‖manifoldSecondFundamentalForm I_M 𝓘(ℝ, Fin n → ℂ) φ x u v‖ := by
    rw [hB_eq, Φ.norm_mfderiv]; exact hB x u v
  refine ⟨Φ ∘ F, funext fun x ↦ by
      rw [Function.comp_apply, Function.comp_apply, hopfProjReal_def, Function.comp_apply,
        Φ.symm_apply_apply]; exact congrFun hproj x,
    hΦ_leg, hΦ_iso, fun x u v ↦ ?_, fun x u v ↦ ?_, hnorm_B,
    fun x _ b ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hnorm_B, ← hB x (b i) (b j)],
    fun x ↦ ?_⟩
  · rw [hB_eq, Function.comp_apply, ← mfderiv_complexToRealSphereIsometry_ξ, Φ.inner_mfderiv]
    exact hξ x u v
  · rw [hB_eq, Function.comp_apply, mfderiv_hopfProjReal_comp_complexToRealSphereIsometry,
      hdπ x u v]
    have hcast_trans : ∀ (p q r : ComplexProjectiveSpace n) (w : TangentSpace 𝓘(ℝ, Fin n → ℂ) p),
        tangentSpaceCast 𝓘(ℝ, Fin n → ℂ) q r (tangentSpaceCast 𝓘(ℝ, Fin n → ℂ) p q w) =
          tangentSpaceCast 𝓘(ℝ, Fin n → ℂ) p r w := by
      intro p q r w; rfl
    exact hcast_trans _ _ _ _
  · rw [immersionMeanCurvature_comp_isometry I_M (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1))
      Φ.isLocalRiemannianIsometry (hF_sm.of_le (by simp)) x, Φ.norm_mfderiv]; exact hH x

end RealReckziegelLift

end GlobalReckziegelLift

/-! ### 5. Real-Part Equatorial Totally Geodesic Lagrangian Witness `Sⁿ → S²ⁿ⁺¹ → ℂPⁿ(4)` -/

section EquatorialWitness

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Isometric real-part embedding `ℝⁿ⁺¹ →ₗᵢ[ℝ] ℂⁿ⁺¹`. -/
def realToComplexEuclidean (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (n + 1)) where
  toLinearMap :=
    { toFun v := WithLp.toLp 2 fun k ↦ (v k : ℂ)
      map_add' u v := by ext k; simp
      map_smul' r v := by ext k; simp [Complex.real_smul] }
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Coordinate formula for `realToComplexEuclidean`. -/
@[simp, grind =]
theorem realToComplexEuclidean_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1)))
    (k : Fin (n + 1)) : realToComplexEuclidean n v k = (v k : ℂ) := by rfl

/-- Real-part equatorial Legendrian sphere lift `Sⁿ → S²ⁿ⁺¹`. -/
def realEquatorialSphereLift (n : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  (realToComplexEuclidean n).unitSphereMap

/-- Ambient coercion of `realEquatorialSphereLift`. -/
@[simp]
theorem coe_realEquatorialSphereLift_apply (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (realEquatorialSphereLift n x : EuclideanSpace ℂ (Fin (n + 1))) =
      realToComplexEuclidean n x :=
  (realToComplexEuclidean n).coe_unitSphereMap_apply x

/-- Real-part equatorial Lagrangian map `Sⁿ → ℂPⁿ(4)`. -/
def realEquatorialMap (n : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ComplexProjectiveSpace n :=
  mk n ∘ realEquatorialSphereLift n

/-- `realEquatorialSphereLift n` is a smooth embedding. -/
theorem isSmoothEmbedding_realEquatorialSphereLift (n : ℕ) :
    IsSmoothEmbedding (𝓡 n) (𝓡 (2 * n + 1)) ∞ (realEquatorialSphereLift n) :=
  (realToComplexEuclidean n).isSmoothEmbedding_unitSphereMap

/-- Ambient differential of `realEquatorialSphereLift n`. -/
theorem mvfderiv_coe_realEquatorialSphereLift (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (v : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 (2 * n + 1))
        (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
          EuclideanSpace ℂ (Fin (n + 1))) (realEquatorialSphereLift n x)
        (mfderiv (𝓡 n) (𝓡 (2 * n + 1)) (realEquatorialSphereLift n) x v) =
      realToComplexEuclidean n
        (mvfderiv (𝓡 n)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) x v) := by
  let E := EuclideanSpace ℂ (Fin (n + 1))
  let F := EuclideanSpace ℝ (Fin (n + 1))
  have hcomp : (Subtype.val : sphere (0 : E) 1 → E) ∘ realEquatorialSphereLift n =
      (realToComplexEuclidean n).toContinuousLinearMap ∘ (Subtype.val : sphere (0 : F) 1 → F) :=
    funext fun y ↦ coe_realEquatorialSphereLift_apply n y
  have hlhs : mvfderiv (𝓡 (2 * n + 1)) (Subtype.val : sphere (0 : E) 1 → E)
      (realEquatorialSphereLift n x)
      (mfderiv (𝓡 n) (𝓡 (2 * n + 1)) (realEquatorialSphereLift n) x v) =
      mvfderiv (𝓡 n) ((Subtype.val : sphere (0 : E) 1 → E) ∘ realEquatorialSphereLift n) x v := by
    rw [mvfderiv_apply_eq_mfderiv_apply (f := (Subtype.val : sphere (0 : E) 1 → E) ∘
        realEquatorialSphereLift n),
      mfderiv_comp_apply x ((contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero)
        (((isSmoothEmbedding_realEquatorialSphereLift n).contMDiff x).mdifferentiableAt (by simp)),
      ← mvfderiv_apply_eq_mfderiv_apply]
  rw [hlhs, hcomp]
  exact (realToComplexEuclidean n).toContinuousLinearMap.mvfderiv_comp_apply
    ((contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero) v

/-- `realEquatorialSphereLift n` is horizontal for `complexSphereContactForm n`. -/
theorem isHorizontalMap_realEquatorialSphereLift (n : ℕ) :
    IsHorizontalMap (𝓡 n) (complexSphereContactForm n).kerDistribution
      (realEquatorialSphereLift n) := by
  rw [SmoothForm.isHorizontalMap_kerDistribution_iff_mpullback_eq_zero _
    (isSmoothEmbedding_realEquatorialSphereLift n).contMDiff]
  ext x v
  rw [show v = ![v 0] by ext i; fin_cases i; rfl, SmoothForm.mpullback_apply,
    show (fun i ↦ mfderiv (𝓡 n) (𝓡 (2 * n + 1)) (realEquatorialSphereLift n) x (![v 0] i)) =
      ![mfderiv (𝓡 n) (𝓡 (2 * n + 1)) (realEquatorialSphereLift n) x (v 0)] by
      ext i; fin_cases i; rfl,
    complexSphereContactForm_def, SymplecticForm.sphereContactForm_apply,
    complexSphereLinearSymplecticForm_apply, coe_realEquatorialSphereLift_apply,
    mvfderiv_coe_realEquatorialSphereLift]
  have hinner : inner ℝ (Complex.I • realToComplexEuclidean n (x : _))
      (realToComplexEuclidean n (mvfderiv (𝓡 n) Subtype.val x (v 0))) = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    change ((mvfderiv (𝓡 n) Subtype.val x (v 0) k : ℂ) *
      star (Complex.I * ((x : EuclideanSpace ℝ (Fin (n + 1))) k : ℂ))).re = 0
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hinner, mul_zero]; rfl

/-- `realEquatorialSphereLift n` is a Legendrian isometric immersion into `S²ⁿ⁺¹`. -/
theorem isLegendrianImmersion_realEquatorialSphereLift (n : ℕ) :
    IsLegendrianImmersion (𝓡 n) (complexSphereContactForm n).kerDistribution
      (realEquatorialSphereLift n) where
  isContactDistribution :=
    (isContactForm_complexSphereContactForm n).isContactDistribution_kerDistribution (n := 1)
  isImmersion := (isSmoothEmbedding_realEquatorialSphereLift n).isImmersion
  isHorizontalMap := isHorizontalMap_realEquatorialSphereLift n
  two_mul_finrank_add_one := by rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

/-- `realEquatorialSphereLift n` is an isometric immersion `Sⁿ → S²ⁿ⁺¹`. -/
theorem isIsometricImmersion_realEquatorialSphereLift (n : ℕ) :
    IsIsometricImmersion (𝓡 n) (𝓡 (2 * n + 1)) ∞ (realEquatorialSphereLift n) := by
  rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨(isSmoothEmbedding_realEquatorialSphereLift n).contMDiff, fun x u v ↦ ?_⟩
  rw [inner_tangentSpace_sphere, inner_tangentSpace_sphere,
    mvfderiv_coe_realEquatorialSphereLift, mvfderiv_coe_realEquatorialSphereLift,
    (realToComplexEuclidean n).inner_map_map]

/-- `realEquatorialMap n : Sⁿ → ℂPⁿ(4)` is a smooth isometric immersion. -/
theorem isIsometricImmersion_realEquatorialMap (n : ℕ) :
    IsIsometricImmersion (𝓡 n) 𝓘(ℝ, Fin n → ℂ) ∞ (realEquatorialMap n) := by
  have hsub := isRiemannianSubmersion_mk n
  have hF := isIsometricImmersion_realEquatorialSphereLift n
  rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨(contMDiff_mk n).comp hF.contMDiff, fun x u v ↦ ?_⟩
  have hcomp (w : TangentSpace (𝓡 n) x) := mfderiv_comp_apply x
    ((contMDiff_mk n _).mdifferentiableAt (by simp))
    ((hF.contMDiff x).mdifferentiableAt (by simp)) w
  have hmem (w : TangentSpace (𝓡 n) x) :
      mfderiv (𝓡 n) (𝓡 (2 * n + 1)) (realEquatorialSphereLift n) x w ∈
        (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) _).kerᗮ := by
    rw [orthogonal_ker_mfderiv_mk_eq_kerDistribution]
    exact (isHorizontalMap_realEquatorialSphereLift n).mfderiv_mem x w
  have hlift (w : TangentSpace (𝓡 n) x) :
      hsub.horizontalLift (realEquatorialSphereLift n x)
          (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℂ) (realEquatorialMap n) x w) =
        mfderiv (𝓡 n) (𝓡 (2 * n + 1)) (realEquatorialSphereLift n) x w :=
    ((hsub.eq_horizontalLift_iff _ _ _).mpr ⟨hmem w, (hcomp w).symm⟩).symm
  have hin := (hsub.horizontalLift (realEquatorialSphereLift n x)).inner_map_map
    (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℂ) (realEquatorialMap n) x u)
    (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℂ) (realEquatorialMap n) x v)
  exact hin.symm.trans (by rw [hlift u, hlift v, hF.inner_mfderiv])

/-- `realEquatorialMap n : Sⁿ → ℂPⁿ(4)` is a Lagrangian immersion. -/
theorem isLagrangianImmersion_realEquatorialMap (n : ℕ) :
    (isNondegenerate_fubiniStudyKahlerFormFour n).IsLagrangianImmersion (𝓡 n)
      (realEquatorialMap n) := by
  have hiso := isIsometricImmersion_realEquatorialMap n
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ, Fin n → ℂ) ∞ (realEquatorialMap n) := hiso.contMDiff
  have himm : IsImmersion (𝓡 n) 𝓘(ℝ, Fin n → ℂ) ∞ (realEquatorialMap n) :=
    hsm.isImmersion_of_injective_mfderiv (by simp) fun x u v huv ↦ by
      have h0 : ‖u - v‖ = 0 := by
        have := hiso.norm_mfderiv x (u - v); rw [map_sub, huv, sub_self, norm_zero] at this
        exact this.symm
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  rw [(isNondegenerate_fubiniStudyKahlerFormFour n).isLagrangianImmersion_iff_mpullback_eq_zero
    himm]
  refine ⟨?_, ?_⟩
  · have hpull := SmoothForm.mpullback_mpullback (realEquatorialSphereLift n) (mk n)
      (isSmoothEmbedding_realEquatorialSphereLift n).contMDiff (contMDiff_mk n)
      (fubiniStudyKahlerFormFour n)
    rw [mpullback_mk_fubiniStudyKahlerFormFour] at hpull
    exact hpull.symm.trans (SmoothForm.mpullback_mextDerivₗ_eq_zero_of_isHorizontalMap
      (isSmoothEmbedding_realEquatorialSphereLift n).contMDiff
      (isHorizontalMap_realEquatorialSphereLift n))
  · rw [finrank_euclideanSpace_fin, finrank_real_of_complex, finrank_pi, Fintype.card_fin]

private def conjComplexEuclidean (n : ℕ) :
    EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (n + 1)) where
  toFun v := WithLp.toLp 2 fun k ↦ star (v k)
  map_add' u v := by ext k; simp
  map_smul' r v := by ext k; simp [Complex.real_smul]
  invFun v := WithLp.toLp 2 fun k ↦ star (v k)
  left_inv v := by ext k; simp
  right_inv v := by ext k; simp
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- `realEquatorialSphereLift n : Sⁿ → S²ⁿ⁺¹` is totally geodesic (`B = 0`). -/
theorem manifoldSecondFundamentalForm_realEquatorialSphereLift (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (u v : TangentSpace (𝓡 n) x) :
    manifoldSecondFundamentalForm (𝓡 n) (𝓡 (2 * n + 1))
      (realEquatorialSphereLift n) x u v = 0 := by
  let Φ := (conjComplexEuclidean n).unitSphereRiemannianIsometry (n := 2 * n + 1) (k := 2 * n + 1)
  have hfix : ∀ y, Φ (realEquatorialSphereLift n y) = realEquatorialSphereLift n y := fun y ↦
    Subtype.ext <| by ext k; simp [Φ, conjComplexEuclidean, realEquatorialSphereLift]
  have hdiag (w : TangentSpace (𝓡 n) x) :
      immersionSecondFundamentalFormDiag (𝓡 n) (𝓡 (2 * n + 1))
        (realEquatorialSphereLift n) x w = 0 := by
    refine immersionSecondFundamentalFormDiag_eq_zero_of_reflection (𝓡 n) (𝓡 (2 * n + 1))
      Φ.isLocalRiemannianIsometry
      ((isSmoothEmbedding_realEquatorialSphereLift n).contMDiff.of_le (by simp)) hfix
      (fun ν hν ↦ ?_) w
    let E := EuclideanSpace ℂ (Fin (n + 1))
    let F := EuclideanSpace ℝ (Fin (n + 1))
    let N : E := mvfderiv (𝓡 (2 * n + 1)) (Subtype.val : sphere (0 : E) 1 → E)
      (realEquatorialSphereLift n x) ν
    have hΦ_d : mvfderiv (𝓡 (2 * n + 1)) (Subtype.val : sphere (0 : E) 1 → E)
        (Φ (realEquatorialSphereLift n x))
        (mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) Φ (realEquatorialSphereLift n x) ν) =
        conjComplexEuclidean n N := by
      have haux : ∀ (f g : sphere (0 : E) 1 → sphere (0 : E) 1), f = g →
          mvfderiv (𝓡 (2 * n + 1)) (Subtype.val : sphere (0 : E) 1 → E) (f _) (mfderiv _ _ f _ ν) =
          mvfderiv (𝓡 (2 * n + 1)) (Subtype.val : sphere (0 : E) 1 → E) (g _) (mfderiv _ _ g _ ν) :=
        by rintro f g rfl; rfl
      rw [haux Φ _ (conjComplexEuclidean n).coe_unitSphereRiemannianIsometry]
      exact LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv
        (n := 2 * n + 1) (k := 2 * n + 1) (conjComplexEuclidean n) _ ν
    have hre_orth : ∀ a : F, inner ℝ a (WithLp.toLp 2 fun j ↦ (N j).re) = 0 := by
      intro a
      let wT : F := a - inner ℝ (x : F) a • (x : F)
      have hwT_orth : inner ℝ wT (x : F) = 0 := by
        rw [real_inner_comm]
        simp [wT, inner_sub_right, real_inner_smul_right, norm_eq_of_mem_sphere x]
      let uT : TangentSpace (𝓡 n) x := (TauCeti.sphereTangentEquiv (n := n) x).symm ⟨wT,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hwT_orth⟩
      have huT_val : mvfderiv (𝓡 n) (Subtype.val : sphere (0 : F) 1 → F) x uT = wT := by
        rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply (n := n),
          LinearIsometryEquiv.apply_symm_apply]
      have h1 : inner ℝ (realToComplexEuclidean n wT) N = 0 := by
        have hor := Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ uT) hν
        rw [inner_tangentSpace_sphere] at hor
        change inner ℝ (mvfderiv (𝓡 (2 * n + 1)) Subtype.val _
          (mfderiv (𝓡 n) (𝓡 (2 * n + 1)) (realEquatorialSphereLift n) x uT)) N = 0 at hor
        rwa [mvfderiv_coe_realEquatorialSphereLift, huT_val] at hor
      have h2 : inner ℝ (realToComplexEuclidean n (x : F)) N = 0 := by
        rw [← coe_realEquatorialSphereLift_apply]
        exact inner_coe_mvfderiv_subtypeVal_sphere (realEquatorialSphereLift n x) ν
      have h3 : inner ℝ (realToComplexEuclidean n a) N = 0 := by
        have hw_eq : a = wT + inner ℝ (x : F) a • (x : F) := by simp [wT]
        rw [hw_eq, map_add, map_smul, inner_add_left, real_inner_smul_left, h1, h2]; ring
      rw [PiLp.inner_apply] at h3
      rw [PiLp.inner_apply]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h3
      change (N j).re * a j = (N j * star (a j : ℂ)).re
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have hconjN : conjComplexEuclidean n N = -N := by
      ext k : 1
      have hre0 : (N k).re = 0 := by
        have h := hre_orth (EuclideanSpace.single k (1 : ℝ))
        rw [EuclideanSpace.inner_single_left (𝕜 := ℝ)] at h
        simpa using h
      apply Complex.ext
      · change (star (N k)).re = (-N k).re; simp [hre0]
      · change (star (N k)).im = (-N k).im; simp
    have hfin : ∀ (p q : sphere (0 : E) 1), p = q →
        ∀ (a : TangentSpace (𝓡 (2 * n + 1)) p) (b : TangentSpace (𝓡 (2 * n + 1)) q),
        mvfderiv (𝓡 (2 * n + 1)) (Subtype.val : sphere (0 : E) 1 → E) p a =
          mvfderiv (𝓡 (2 * n + 1)) (Subtype.val : sphere (0 : E) 1 → E) q b →
        a = tangentSpaceCast (𝓡 (2 * n + 1)) q p b := by
      rintro p q rfl a b hab
      simpa [tangentSpaceCast] using injective_mvfderiv_subtypeVal_sphere p hab
    exact hfin _ _ (hfix x)
      (mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) Φ (realEquatorialSphereLift n x) ν) (-ν)
      (by rw [hΦ_d, hconjN, map_neg])
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  dsimp only
  rw [manifoldSecondFundamentalForm_two_smul (𝓡 n) (𝓡 (2 * n + 1))
      (((isSmoothEmbedding_realEquatorialSphereLift n).contMDiff x).of_le (by simp)),
    hdiag (u + v), hdiag u, hdiag v]; simp

/-- `realEquatorialMap n : Sⁿ → ℂPⁿ(4)` is totally geodesic (`B = 0`). -/
theorem manifoldSecondFundamentalForm_realEquatorialMap (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (u v : TangentSpace (𝓡 n) x) :
    manifoldSecondFundamentalForm (𝓡 n) 𝓘(ℝ, Fin n → ℂ) (realEquatorialMap n) x u v = 0 := by
  have h := manifoldSecondFundamentalForm_horizontalLift_mk (𝓡 n)
    (isSmoothEmbedding_realEquatorialSphereLift n).contMDiff
    (isHorizontalMap_realEquatorialSphereLift n) x u v
  rw [manifoldSecondFundamentalForm_realEquatorialSphereLift] at h
  exact ((isRiemannianSubmersion_mk n).horizontalLift _).injective (h.symm.trans (map_zero _).symm)

/-- `realEquatorialMap n : Sⁿ → ℂPⁿ(4)` is minimal (`H = 0`). -/
theorem immersionMeanCurvature_realEquatorialMap (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    immersionMeanCurvature (𝓡 n) 𝓘(ℝ, Fin n → ℂ) (realEquatorialMap n) x = 0 := by
  have h := immersionMeanCurvature_horizontalLift_mk (𝓡 n)
    (isSmoothEmbedding_realEquatorialSphereLift n).contMDiff
    (isHorizontalMap_realEquatorialSphereLift n) x
  have h0 : immersionMeanCurvature (𝓡 n) (𝓡 (2 * n + 1)) (realEquatorialSphereLift n) x = 0 := by
    rw [immersionMeanCurvature_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [immersionSecondFundamentalFormDiag_def,
      ← manifoldSecondFundamentalForm_self_eq_starProjection_acceleration
        (((isSmoothEmbedding_realEquatorialSphereLift n).contMDiff x).of_le (by simp))]
    exact manifoldSecondFundamentalForm_realEquatorialSphereLift n x _ _
  rw [h0] at h
  exact ((isRiemannianSubmersion_mk n).horizontalLift _).injective (h.symm.trans (map_zero _).symm)

/-- Non-vacuity witness: for every `n : ℕ`, `Sⁿ` is `[Nontrivial]` and `realEquatorialMap n` is a
totally geodesic, minimal, Lagrangian isometric immersion into `ℂPⁿ(4)`. -/
theorem exists_nontrivial_totallyGeodesic_lagrangianImmersion (n : ℕ) :
    Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
    (isNondegenerate_fubiniStudyKahlerFormFour n).IsLagrangianImmersion (𝓡 n)
      (realEquatorialMap n) ∧
    IsIsometricImmersion (𝓡 n) 𝓘(ℝ, Fin n → ℂ) ∞ (realEquatorialMap n) ∧
    (∀ x u v, manifoldSecondFundamentalForm (𝓡 n) 𝓘(ℝ, Fin n → ℂ)
      (realEquatorialMap n) x u v = 0) ∧
    (∀ x, immersionMeanCurvature (𝓡 n) 𝓘(ℝ, Fin n → ℂ) (realEquatorialMap n) x = 0) :=
  ⟨⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩, ⟨-EuclideanSpace.single 0 1, by simp⟩, fun h ↦ by
      have h0 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ (p.1 0)) h
      simp at h0; linarith⟩⟩,
    isLagrangianImmersion_realEquatorialMap n, isIsometricImmersion_realEquatorialMap n,
    manifoldSecondFundamentalForm_realEquatorialMap n,
    immersionMeanCurvature_realEquatorialMap n⟩

end EquatorialWitness

end TauCeti.ComplexProjectiveSpace
