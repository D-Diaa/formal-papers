module

public import TauCeti.Analysis.Distribution.WaveFrontSet.SingularSupport

import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Smooth Local Representations, Singular Support, and Wavefront Projection

Smooth local representations and singular support of complex distributions on open subsets of
finite-dimensional real inner product spaces, complex pairing transfer, smooth local multipliers,
open restriction, Dirac point-mass singular support, and Hörmander's wavefront projection theorem
`Prod.fst '' T.waveFrontSet = T.singularSupport` via spherical cone covers and dual-lattice Fourier
synthesis.

## Main declarations

* `TestFunction.smulLeftOnCLM`, `Distribution.smulLeftOnCLM`: smooth local multipliers on test
  functions `𝓓(Ω, F)` and complex distributions `𝓓'(Ω, ℂ)`.
* `Distribution.HasSmoothRepOn`, `Distribution.IsSmoothNear`, `Distribution.singularSupport`:
  smooth local representations, local smoothness near a point, and singular support.
* `Distribution.HasSmoothRepOn.exists_complexPairing_eq_integral`,
  `Distribution.isOpen_diff_singularSupport`, `Distribution.singularSupport_conj`,
  `Distribution.mem_singularSupport_smulLeftOnCLM_iff`,
  `Distribution.singularSupport_restrictCLM`, `Distribution.singularSupport_ofFun_eq_empty`,
  `Distribution.singularSupport_delta`:
  topological, algebraic, conjugation, multiplier, restriction, and Dirac properties of singular
  support.
* `Distribution.hasSmoothRepOn_of_rapidDecay_localFourier`,
  `Distribution.fst_image_waveFrontSet_subset_singularSupport`,
  `Distribution.fst_image_waveFrontSet`,
  `Distribution.waveFrontSet_eq_empty_iff_singularSupport_eq_empty`,
  `Distribution.singularSupport_ofFun_one_map_subtype_of_ne_top`:
  dual-lattice Fourier synthesis, Hörmander's wavefront projection theorem, and subspace surface
  measure examples.
-/
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set TopologicalSpace TestFunction
open scoped Distributions Topology FourierTransform RealInnerProductSpace ContDiff
  CompactConvergenceCLM

namespace TestFunction
section SmoothMultiplierOn
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Opens E}

/-- Multiplication `φ ↦ g • φ` on `𝓓(Ω, F)` by a function `g : E → 𝕜` smooth on `Ω`. -/
def smulLeftOnCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    {g : E → 𝕜} (hg : ContDiffOn ℝ ∞ g Ω) : 𝓓(Ω, F) →L[𝕜] 𝓓(Ω, F) :=
  TestFunction.limitCLM 𝕜
    (fun φ ↦ ⟨fun x ↦ g x • φ x,
      ((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] F →L[𝕜] F).bilinearRestrictScalars ℝ
        ).contDiff_of_tsupport_subset_right hg φ.contDiff.contDiffOn Ω.isOpen φ.tsupport_subset,
      φ.hasCompactSupport.smul_left, (tsupport_smul_subset_right _ _).trans φ.tsupport_subset⟩)
    (fun K hKΩ ↦
      let hcut := K.isCompact.exists_contDiff_cutoff Ω.isOpen hKΩ
      ofSupportedInCLM 𝕜 hKΩ ∘L ContDiffMapSupportedIn.bilinLeftCLM
        (ContinuousLinearMap.lsmul 𝕜 𝕜).flip (hg.contDiff_smul_of_tsupport_subset Ω.isOpen
          hcut.choose_spec.1.contDiffOn hcut.choose_spec.2.2.2.2))
    (fun K hKΩ f ↦ by
      ext x; change g x • f x = _
      simp only [ContinuousLinearMap.comp_apply, coe_ofSupportedInCLM, coe_ofSupportedIn,
        ContDiffMapSupportedIn.bilinLeftCLM_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.lsmul_apply]
      by_cases hx : x ∈ K
      · rw [interior_subset ((K.isCompact.exists_contDiff_cutoff Ω.isOpen hKΩ).choose_spec.2.2.1
          hx), one_smul]
      · simp [f.zero_on_compl hx])

/-- Pointwise evaluation of `TestFunction.smulLeftOnCLM hg φ` at `x` equals `g x • φ x`. -/
@[simp, grind =] theorem smulLeftOnCLM_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    {g : E → 𝕜} (hg : ContDiffOn ℝ ∞ g Ω) (φ : 𝓓(Ω, F)) (x : E) :
    TestFunction.smulLeftOnCLM hg φ x = g x • φ x := by rfl
end SmoothMultiplierOn
end TestFunction

namespace Distribution
/-! ### Smooth Local Multipliers on Open Domains -/

section SmoothMultiplierOn
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Opens E}

/-- Multiplication `T ↦ g T` of `T : 𝓓'(Ω, ℂ)` by `g : E → ℂ` smooth on `Ω`. -/
def smulLeftOnCLM {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g Ω) : 𝓓'(Ω, ℂ) →L[ℝ] 𝓓'(Ω, ℂ) :=
  (TestFunction.smulLeftOnCLM (𝕜 := ℝ) (F := ℝ) (reCLM.contDiff.comp_contDiffOn hg)
    ).precompCompactConvergenceCLM ℂ +
  (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).postcompCompactConvergenceCLM _ ∘L
    (TestFunction.smulLeftOnCLM (𝕜 := ℝ) (F := ℝ) (imCLM.contDiff.comp_contDiffOn hg)
      ).precompCompactConvergenceCLM ℂ

/-- Complex pairing of `smulLeftOnCLM hg T` against `ψ` equals `T.complexPairing` on `g * ψ`. -/
theorem complexPairing_smulLeftOnCLM {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g Ω) (T : 𝓓'(Ω, ℂ))
    (ψ ψ' : 𝓓(Ω, ℂ)) (hψ' : ∀ x, ψ' x = g x * ψ x) :
    (smulLeftOnCLM hg T).complexPairing ψ = T.complexPairing ψ' := by
  rw [show ψ' = TestFunction.smulLeftOnCLM hg ψ by ext x; exact hψ' x]
  have hre : postcompCLM (𝕜 := ℝ) reCLM (TestFunction.smulLeftOnCLM hg ψ) =
      TestFunction.smulLeftOnCLM (reCLM.contDiff.comp_contDiffOn hg)
        (postcompCLM (𝕜 := ℝ) reCLM ψ) -
      TestFunction.smulLeftOnCLM (imCLM.contDiff.comp_contDiffOn hg)
        (postcompCLM (𝕜 := ℝ) imCLM ψ) := by
    ext x; exact mul_re (g x) (ψ x)
  have him : postcompCLM (𝕜 := ℝ) imCLM (TestFunction.smulLeftOnCLM hg ψ) =
      TestFunction.smulLeftOnCLM (reCLM.contDiff.comp_contDiffOn hg)
        (postcompCLM (𝕜 := ℝ) imCLM ψ) +
      TestFunction.smulLeftOnCLM (imCLM.contDiff.comp_contDiffOn hg)
        (postcompCLM (𝕜 := ℝ) reCLM ψ) := by
    ext x; exact mul_im (g x) (ψ x)
  have happ (φ : 𝓓(Ω, ℝ)) : smulLeftOnCLM hg T φ =
      T (TestFunction.smulLeftOnCLM (reCLM.contDiff.comp_contDiffOn hg) φ) +
        Complex.I * T (TestFunction.smulLeftOnCLM (imCLM.contDiff.comp_contDiffOn hg) φ) := rfl
  simp only [complexPairing_apply, happ, hre, him, map_sub, map_add]
  ring_nf; rw [Complex.I_sq]; ring

/-- Evaluation of `smulLeftOnCLM hg T` on a real test function `φ` via `T.complexPairing`. -/
theorem smulLeftOnCLM_def {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g Ω) (T : 𝓓'(Ω, ℂ))
    (φ : 𝓓(Ω, ℝ)) (ψ : 𝓓(Ω, ℂ)) (hψ : ∀ x, ψ x = g x * φ x) :
    smulLeftOnCLM hg T φ = T.complexPairing ψ := by
  rw [← complexPairing_postcompCLM_ofRealCLM (smulLeftOnCLM hg T) φ]
  exact complexPairing_smulLeftOnCLM hg T _ ψ hψ

/-- When `g : E → ℝ` is globally smooth, `smulLeftOnCLM` agrees with `Distribution.smulLeftCLM`. -/
theorem smulLeftOnCLM_ofReal_eq_smulLeftCLM {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (T : 𝓓'(Ω, ℂ)) :
    smulLeftOnCLM ((ofRealCLM.contDiff.comp hg).contDiffOn) T = smulLeftCLM hg T := by
  ext φ; rw [smulLeftOnCLM_def _ T φ
    (postcompCLM (𝕜 := ℝ) ofRealCLM (TestFunction.smulLeftCLM hg φ)) (fun _ ↦ by simp),
    complexPairing_postcompCLM_ofRealCLM, smulLeftCLM_apply]
end SmoothMultiplierOn

/-! ### Smooth Local Representations and Singular Support -/

section SingularSupport
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- `T : 𝓓'(Ω, ℂ)` **admits a smooth representation** on `U ⊆ E` if some `f : E → ℂ` smooth on `U`
satisfies `T φ = ∫ y, φ y • f y` for all `φ : 𝓓(Ω, ℝ)` with `tsupport φ ⊆ U`. -/
@[expose] def HasSmoothRepOn (T : 𝓓'(Ω, ℂ)) (U : Set E) : Prop :=
  ∃ f : E → ℂ, ContDiffOn ℝ ∞ f U ∧ ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → T φ = ∫ y, φ y • f y

/-- Definitional equation for `Distribution.HasSmoothRepOn`. -/
theorem hasSmoothRepOn_def (T : 𝓓'(Ω, ℂ)) (U : Set E) : T.HasSmoothRepOn U =
    (∃ f : E → ℂ, ContDiffOn ℝ ∞ f U ∧ ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → T φ = ∫ y, φ y • f y) := rfl

/-- Characterization of `T.HasSmoothRepOn U` via a smooth integral representative on `U`. -/
@[grind =] theorem hasSmoothRepOn_iff {T : 𝓓'(Ω, ℂ)} {U : Set E} : T.HasSmoothRepOn U ↔
    ∃ f : E → ℂ, ContDiffOn ℝ ∞ f U ∧ ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → T φ = ∫ y, φ y • f y :=
  Iff.rfl

/-- `T : 𝓓'(Ω, ℂ)` is **smooth near `x : E`** if `x` has an open neighborhood `U ⊆ Ω` on which `T`
admits a smooth representation. -/
@[expose] def IsSmoothNear (T : 𝓓'(Ω, ℂ)) (x : E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ U ⊆ Ω ∧ x ∈ U ∧ T.HasSmoothRepOn U

/-- Definitional equation for `Distribution.IsSmoothNear`. -/
theorem isSmoothNear_def (T : 𝓓'(Ω, ℂ)) (x : E) :
    T.IsSmoothNear x = (∃ U : Set E, IsOpen U ∧ U ⊆ Ω ∧ x ∈ U ∧ T.HasSmoothRepOn U) := rfl

/-- Characterization of `T.IsSmoothNear x` via an open neighborhood `U ⊆ Ω` on which `T` admits a
smooth representation. -/
@[grind =] theorem isSmoothNear_iff {T : 𝓓'(Ω, ℂ)} {x : E} :
    T.IsSmoothNear x ↔ ∃ U : Set E, IsOpen U ∧ U ⊆ Ω ∧ x ∈ U ∧ T.HasSmoothRepOn U := Iff.rfl

/-- Membership in `T.singularSupport` holds iff `x ∈ Ω` and `T` is not smooth near `x`. -/
@[grind =] theorem mem_singularSupport_iff_not_isSmoothNear {T : 𝓓'(Ω, ℂ)} {x : E} :
    x ∈ T.singularSupport ↔ x ∈ Ω ∧ ¬T.IsSmoothNear x := by
  rw [mem_singularSupport_iff]
  refine and_congr_right fun hxΩ ↦ not_congr ⟨fun ⟨U, hUo, hxU, f, hf, hT⟩ ↦
    ⟨U ∩ Ω, hUo.inter Ω.isOpen, inter_subset_right, ⟨hxU, hxΩ⟩, f,
      hf.mono inter_subset_left, fun φ hφ ↦ hT φ (hφ.trans inter_subset_left)⟩,
    fun ⟨U, hUo, _, hxU, f, hf, hT⟩ ↦ ⟨U, hUo, hxU, f, hf, hT⟩⟩

/-- Characterization of `Distribution.singularSupport` via `Distribution.IsSmoothNear`. -/
theorem singularSupport_def (T : 𝓓'(Ω, ℂ)) :
    T.singularSupport = {x | x ∈ Ω ∧ ¬T.IsSmoothNear x} := by
  ext x; exact mem_singularSupport_iff_not_isSmoothNear

/-- Smooth local representations restrict monotonically to subsets `V ⊆ U`. -/
theorem HasSmoothRepOn.mono {T : 𝓓'(Ω, ℂ)} {U V : Set E} (h : T.HasSmoothRepOn U) (hVU : V ⊆ U) :
    T.HasSmoothRepOn V :=
  let ⟨f, hf, hT⟩ := h; ⟨f, hf.mono hVU, fun φ hφ ↦ hT φ (hφ.trans hVU)⟩

/-- **Complex pairing transfer.** A smooth representation of `T` on an open set `U` also represents
`T.complexPairing ψ = ∫ y, ψ y * f y` for every complex test function `ψ` supported in `U`. -/
theorem HasSmoothRepOn.exists_complexPairing_eq_integral {T : 𝓓'(Ω, ℂ)} {U : Set E} (hU : IsOpen U)
    (h : T.HasSmoothRepOn U) :
    ∃ f : E → ℂ, ContDiffOn ℝ ∞ f U ∧
      ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → T.complexPairing ψ = ∫ y, ψ y * f y :=
  let ⟨f, hf, hT⟩ := h
  ⟨f, hf, fun _ hψ ↦
    complexPairing_eq_integral (hf.continuousOn.locallyIntegrableOn hU.measurableSet) hT hψ⟩

/-- Every point `x ∈ Ω` outside the distributional support `dsupport T` is a smooth point of `T`. -/
theorem isSmoothNear_of_notMem_dsupport {T : 𝓓'(Ω, ℂ)} {x : E} (hx : x ∈ Ω)
    (hxT : x ∉ dsupport T) : T.IsSmoothNear x := by
  refine ⟨(Ω : Set E) \ dsupport T, Ω.isOpen.sdiff isClosed_dsupport, sdiff_subset, ⟨hx, hxT⟩,
    0, contDiffOn_const, fun φ hφ ↦ ?_⟩
  rw [map_eq_zero_of_disjoint_dsupport T (disjoint_left.2 fun y hyφ hyT ↦ (hφ hyφ).2 hyT)]; simp

/-- Scalar multiplication by `c : ℂ` preserves smoothness of `T` near `x`. -/
theorem IsSmoothNear.smul {T : 𝓓'(Ω, ℂ)} {x : E} (h : T.IsSmoothNear x) (c : ℂ) :
    (c • T).IsSmoothNear x := by
  obtain ⟨U, hUo, hUΩ, hxU, f, hf, hT⟩ := h
  refine ⟨U, hUo, hUΩ, hxU, fun y ↦ c * f y, hf.const_smul c, fun φ hφ ↦ ?_⟩
  change c * T φ = _; rw [hT φ hφ, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only [Complex.real_smul]; ring)

/-- Complex conjugation preserves smoothness of `T` near `x`. -/
theorem IsSmoothNear.conj {T : 𝓓'(Ω, ℂ)} {x : E} (h : T.IsSmoothNear x) :
    (mapCLM conjCLE.toContinuousLinearMap T).IsSmoothNear x := by
  obtain ⟨U, hUo, hUΩ, hxU, f, hf, hT⟩ := h
  refine ⟨U, hUo, hUΩ, hxU, fun y ↦ conjCLE (f y), conjCLE.contDiff.comp_contDiffOn hf,
    fun φ hφ ↦ ?_⟩
  rw [mapCLM_apply, hT φ hφ, ContinuousLinearEquiv.coe_coe, conjCLE_apply, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [Complex.real_smul])

/-- Complex conjugation preserves the singular support. -/
@[simp] theorem singularSupport_conj (T : 𝓓'(Ω, ℂ)) :
    (mapCLM conjCLE.toContinuousLinearMap T).singularSupport = T.singularSupport := by
  have hsub (S : 𝓓'(Ω, ℂ)) :
      (mapCLM conjCLE.toContinuousLinearMap S).singularSupport ⊆ S.singularSupport := fun _ h ↦ by
    rw [mem_singularSupport_iff_not_isSmoothNear] at h ⊢
    exact ⟨h.1, fun hs ↦ h.2 hs.conj⟩
  exact (hsub T).antisymm <| by
    simpa [mapCLM_conj_mapCLM_conj] using hsub (mapCLM conjCLE.toContinuousLinearMap T)

/-- Addition of distributions preserves smoothness near `x`. -/
theorem IsSmoothNear.add {T S : 𝓓'(Ω, ℂ)} {x : E} (hT : T.IsSmoothNear x)
    (hS : S.IsSmoothNear x) : (T + S).IsSmoothNear x := by
  obtain ⟨U₁, hU₁o, hU₁Ω, hxU₁, f₁, hf₁, hT₁⟩ := hT
  obtain ⟨U₂, hU₂o, _, hxU₂, f₂, hf₂, hS₂⟩ := hS
  let U := U₁ ∩ U₂; have hUo : IsOpen U := hU₁o.inter hU₂o
  refine ⟨U, hUo, inter_subset_left.trans hU₁Ω, ⟨hxU₁, hxU₂⟩, f₁ + f₂,
    (hf₁.mono inter_subset_left).add (hf₂.mono inter_subset_right), fun φ hφ ↦ ?_⟩
  change T φ + S φ = _; rw [hT₁ φ (hφ.trans inter_subset_left), hS₂ φ (hφ.trans inter_subset_right)]
  have hi {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f U) : Integrable (fun y ↦ φ y • f y) :=
    TestFunction.integrable_smul (Ω := ⟨U, hUo⟩) ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
      (hf.continuousOn.locallyIntegrableOn hUo.measurableSet)
  rw [← integral_add (hi (hf₁.mono inter_subset_left)) (hi (hf₂.mono inter_subset_right))]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [Pi.add_apply, smul_add])

/-- Multiplication by `g` smooth on `Ω` preserves smoothness of `T` near `x`. -/
theorem IsSmoothNear.smulLeftOnCLM {T : 𝓓'(Ω, ℂ)} {x : E} (hT : T.IsSmoothNear x)
    {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g Ω) : (smulLeftOnCLM hg T).IsSmoothNear x := by
  obtain ⟨U, hUo, hUΩ, hxU, hrep⟩ := hT
  obtain ⟨f, hf, hf_int⟩ := hrep.exists_complexPairing_eq_integral hUo
  refine ⟨U, hUo, hUΩ, hxU, fun y ↦ g y * f y, (hg.mono hUΩ).mul hf, fun φ hφ ↦ ?_⟩
  let ψ : 𝓓(Ω, ℂ) := TestFunction.smulLeftOnCLM hg (postcompCLM (𝕜 := ℝ) ofRealCLM φ)
  have hψU : tsupport ψ ⊆ U := (closure_mono (s := support (ψ : E → ℂ))
    (t := support (φ : E → ℝ)) fun y hy h0 ↦ hy (by simp [ψ, h0])).trans hφ
  rw [smulLeftOnCLM_def hg T φ ψ (fun _ ↦ rfl), hf_int ψ hψU]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    simp only [ψ, TestFunction.smulLeftOnCLM_apply, postcompCLM_apply, Function.comp_apply,
      ofRealCLM_apply, Complex.real_smul, smul_eq_mul]; ring)

/-- Multiplying `T` by `g` smooth on `Ω` restricts `singularSupport` to
`tsupport g ∩ T.singularSupport`. -/
theorem singularSupport_smulLeftOnCLM_subset (T : 𝓓'(Ω, ℂ)) {g : E → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) :
    (smulLeftOnCLM hg T).singularSupport ⊆ tsupport g ∩ T.singularSupport := by
  intro x hx
  obtain ⟨hxΩ, hns⟩ := mem_singularSupport_iff_not_isSmoothNear.1 hx
  refine ⟨by_contra fun hxnot ↦ hns ⟨(Ω : Set E) \ tsupport g,
    Ω.isOpen.sdiff (isClosed_tsupport g), sdiff_subset, ⟨hxΩ, hxnot⟩, 0, contDiffOn_const,
    fun φ hφ ↦ ?_⟩, mem_singularSupport_iff_not_isSmoothNear.2 ⟨hxΩ,
      fun hs ↦ hns (hs.smulLeftOnCLM hg)⟩⟩
  have h0 : smulLeftOnCLM hg T φ = T.complexPairing 0 := smulLeftOnCLM_def hg T φ 0 fun y ↦ by
    by_cases hy : y ∈ tsupport φ <;>
      [simp [image_eq_zero_of_notMem_tsupport (hφ hy).2];
        simp [image_eq_zero_of_notMem_tsupport hy]]
  simp [h0]

/-- Multiplying by globally smooth `g : E → ℝ` restricts `singularSupport` to
`tsupport g ∩ T.singularSupport`. -/
theorem singularSupport_smulLeftCLM_subset (T : 𝓓'(Ω, ℂ)) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    (smulLeftCLM hg T).singularSupport ⊆ tsupport g ∩ T.singularSupport := by
  rw [← smulLeftOnCLM_ofReal_eq_smulLeftCLM hg T]
  exact (singularSupport_smulLeftOnCLM_subset T (ofRealCLM.contDiff.comp hg).contDiffOn).trans
    (inter_subset_inter_left _ (tsupport_comp_subset (map_zero ofRealCLM) g))

/-- At a point where a smooth complex multiplier `g` does not vanish, `smulLeftOnCLM hg T` is
smooth near `x` iff `T` is smooth near `x`. -/
theorem isSmoothNear_smulLeftOnCLM_iff {T : 𝓓'(Ω, ℂ)} {g : E → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) {x : E} (hgx : g x ≠ 0) :
    (smulLeftOnCLM hg T).IsSmoothNear x ↔ T.IsSmoothNear x := by
  refine ⟨fun ⟨U, hUo, hUΩ, hxU, hrep⟩ ↦ ?_, fun h ↦ h.smulLeftOnCLM hg⟩
  let V : Set E := U ∩ g ⁻¹' ({0}ᶜ : Set ℂ)
  have hVo : IsOpen V :=
    (hg.continuousOn.mono hUΩ).isOpen_inter_preimage hUo isOpen_compl_singleton
  have hVU : V ⊆ U := inter_subset_left
  have hVΩ : V ⊆ Ω := hVU.trans hUΩ
  have hg_inv : ContDiffOn ℝ ∞ (fun y ↦ (g y)⁻¹) V := (hg.mono hVΩ).inv fun _ hy ↦ hy.2
  obtain ⟨f, hf, hf_int⟩ := hrep.exists_complexPairing_eq_integral hUo
  refine ⟨V, hVo, hVΩ, ⟨hxU, hgx⟩, fun y ↦ (g y)⁻¹ * f y,
    hg_inv.mul (hf.mono hVU), fun φ hφV ↦ ?_⟩
  let V' : Opens E := ⟨V, hVo⟩
  let φV : 𝓓(V', ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφV⟩
  let ψV : 𝓓(V', ℂ) :=
    TestFunction.smulLeftOnCLM hg_inv (postcompCLM (𝕜 := ℝ) ofRealCLM φV)
  let ψ : 𝓓(Ω, ℂ) :=
    ⟨ψV, ψV.contDiff, ψV.hasCompactSupport, ψV.tsupport_subset.trans hVΩ⟩
  have hmul (y : E) : (postcompCLM (𝕜 := ℝ) ofRealCLM φ) y = g y * ψ y := by
    by_cases hy : y ∈ V
    · simp [ψ, ψV, φV, mul_inv_cancel_left₀ hy.2]
    · have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hφV h)
      simp [ψ, ψV, φV, h0]
  rw [← complexPairing_postcompCLM_ofRealCLM T φ,
    ← complexPairing_smulLeftOnCLM hg T ψ _ hmul,
    hf_int ψ (ψV.tsupport_subset.trans hVU)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change (g y)⁻¹ * (φ y : ℂ) * f y = (φ y : ℂ) * ((g y)⁻¹ * f y)
  ring

/-- At a point where a smooth complex multiplier `g` does not vanish, `smulLeftOnCLM hg` preserves
membership in the singular support. -/
theorem mem_singularSupport_smulLeftOnCLM_iff {T : 𝓓'(Ω, ℂ)} {g : E → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) {x : E} (hgx : g x ≠ 0) :
    x ∈ (smulLeftOnCLM hg T).singularSupport ↔ x ∈ T.singularSupport := by
  simp only [mem_singularSupport_iff_not_isSmoothNear, isSmoothNear_smulLeftOnCLM_iff hg hgx]

/-- At a point where a globally smooth real multiplier `g` does not vanish, `smulLeftCLM hg`
preserves membership in the singular support. -/
theorem mem_singularSupport_smulLeftCLM_iff {T : 𝓓'(Ω, ℂ)} {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) {x : E} (hgx : g x ≠ 0) :
    x ∈ (smulLeftCLM hg T).singularSupport ↔ x ∈ T.singularSupport := by
  rw [← smulLeftOnCLM_ofReal_eq_smulLeftCLM hg T]
  exact mem_singularSupport_smulLeftOnCLM_iff (ofRealCLM.contDiff.comp hg).contDiffOn
    (by simpa using hgx)

/-- Open restriction `T|_{Ω'}` for `Ω' ≤ Ω` satisfies `singsupp(T|_{Ω'}) = singsupp(T) ∩ Ω'`. -/
theorem singularSupport_restrictCLM {Ω' : Opens E} (h : Ω' ≤ Ω) (T : 𝓓'(Ω, ℂ)) :
    (restrictCLM T : 𝓓'(Ω', ℂ)).singularSupport = T.singularSupport ∩ Ω' := by
  ext x; simp only [mem_singularSupport_iff_not_isSmoothNear, mem_inter_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨hxΩ', hns⟩
    refine ⟨⟨h hxΩ', fun ⟨U, hUo, _, hxU, f, hf, hT⟩ ↦ hns ⟨U ∩ Ω', hUo.inter Ω'.isOpen,
      inter_subset_right, ⟨hxU, hxΩ'⟩, f, hf.mono inter_subset_left, fun φ hφ ↦ ?_⟩⟩, hxΩ'⟩
    rw [restrictCLM_apply, hT _ ((closure_mono fun _ hy ↦ by simpa [h] using hy).trans
      (hφ.trans inter_subset_left))]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [h])
  · rintro ⟨⟨_, hns⟩, hxΩ'⟩
    refine ⟨hxΩ', fun ⟨U, hUo, hUΩ', hxU, f, hf, hT⟩ ↦ hns ⟨U, hUo, hUΩ'.trans h, hxU, f, hf,
      fun φ hφ ↦ ?_⟩⟩
    let φ' : 𝓓(Ω', ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ.trans hUΩ'⟩
    rw [show φ = (TestFunction.monoCLM ℝ φ' : 𝓓(Ω, ℝ)) by ext y; simp [φ', h],
      ← restrictCLM_apply, hT φ' hφ]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [h])
end SingularSupport

/-! ### Hörmander's Wavefront Projection Theorem -/

section WaveFrontProjection
section PhaseHelper
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def negFourierPhase (w : E) : E →L[ℝ] ℂ :=
  (-(2 * Real.pi * Complex.I)) • (ofRealCLM.comp (innerSL ℝ w))

private theorem negFourierPhase_apply (w y : E) :
    negFourierPhase w y = -2 * Real.pi * Complex.I * ⟪y, w⟫ := by
  simp [negFourierPhase, real_inner_comm]

private theorem norm_negFourierPhase_le (w : E) : ‖negFourierPhase w‖ ≤ 2 * Real.pi * ‖w‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by
    rw [negFourierPhase_apply,
      show ‖-2 * (Real.pi : ℂ) * Complex.I * (⟪y, w⟫ : ℂ)‖ = 2 * Real.pi * |⟪y, w⟫| by
        simp [abs_of_pos Real.pi_pos]]
    calc 2 * Real.pi * |⟪y, w⟫| ≤ 2 * Real.pi * (‖w‖ * ‖y‖) := by
          gcongr; exact (abs_real_inner_le_norm y w).trans_eq (mul_comm _ _)
      _ = 2 * Real.pi * ‖w‖ * ‖y‖ := by ring
end PhaseHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- Local smoothness of `T` near `x` implies microlocal smoothness at `(x, ξ)` for every `ξ : E`. -/
theorem IsSmoothNear.isMicrolocallySmoothAt {T : 𝓓'(Ω, ℂ)} {x : E} (h : T.IsSmoothNear x)
    (ξ : E) : T.IsMicrolocallySmoothAt x ξ :=
  let ⟨_, hUo, hUΩ, hxU, _, hf, hT⟩ := h
  isMicrolocallySmoothAt_of_apply_eq_integral hUo hf hT hxU (hUΩ hxU) ξ

/-- Spatial projection of `T.waveFrontSet` lies in `T.singularSupport` without `[Nontrivial E]`. -/
theorem fst_image_waveFrontSet_subset_singularSupport (T : 𝓓'(Ω, ℂ)) :
    Prod.fst '' T.waveFrontSet ⊆ T.singularSupport := by
  rintro x ⟨⟨_, ξ⟩, hp, rfl⟩; obtain ⟨hxΩ, _, hns⟩ := mem_waveFrontSet_iff.1 hp
  exact mem_singularSupport_iff_not_isSmoothNear.2 ⟨hxΩ, fun hs ↦ hns (hs.isMicrolocallySmoothAt ξ)⟩

/-- **Dual-lattice smooth Fourier synthesis.** If `ψ : 𝓓(Ω, ℂ)` equals `1` on `U` and
`T.localFourier ψ` decays faster than every polynomial on `E`, then `T` admits a smooth
representation on `U`. -/
theorem hasSmoothRepOn_of_rapidDecay_localFourier {T : 𝓓'(Ω, ℂ)} {U : Set E}
    (ψ : 𝓓(Ω, ℂ)) (hψ1 : EqOn ψ 1 U)
    (hdecay : ∀ N : ℕ, ∃ B : ℝ,
      ∀ η : E, (1 + ‖η‖) ^ N * ‖T.localFourier ψ η‖ ≤ B) :
    T.HasSmoothRepOn U := by
  let K : Compacts E := ⟨tsupport ψ, ψ.hasCompactSupport⟩
  have hKΩ : (K : Set E) ⊆ Ω := ψ.tsupport_subset
  let ψK : 𝓓_{K}(E, ℂ) :=
    ContDiffMapSupportedIn.of_support_subset ψ.contDiff (subset_tsupport (ψ : E → ℂ))
  obtain ⟨L, _, _, hL⟩ :=
    ZLattice.exists_forall_add_mem_eq_zero_of_isBounded K.isCompact.isBounded
  let Ldual := ZLattice.dual L; let vL : ℂ := (ZLattice.covolume L : ℂ)⁻¹
  let gterm : Ldual → E → ℂ := fun m y ↦
    (vL * T.localFourier ψ (-(m : E))) • cexp (negFourierPhase (m : E) y)
  have hg_smooth (m : Ldual) : ContDiff ℝ ∞ (gterm m) :=
    (negFourierPhase (m : E)).contDiff.cexp.const_smul _
  let r₀ := Module.finrank ℤ Ldual + 1
  choose B hB using hdecay
  have hB_nn (N : ℕ) : 0 ≤ B N := le_trans (by positivity) (hB N 0)
  let vbound : ℕ → Ldual → ℝ := fun k m ↦
    ‖vL‖ * B (k + r₀) * (2 * Real.pi) ^ k * ((1 + ‖(m : E)‖) ^ r₀)⁻¹
  have hv_sum (k : ℕ) : Summable (vbound k) :=
    (ZLattice.summable_one_add_norm_pow_inv Ldual (r := r₀) (by omega)).mul_left _
  have hg_bound (k : ℕ) (m : Ldual) (y : E) :
      ‖iteratedFDeriv ℝ k (gterm m) y‖ ≤ vbound k m := by
    dsimp only [gterm]
    rw [iteratedFDeriv_const_smul_apply'
      (((negFourierPhase (m : E)).contDiff (n := ∞)).cexp.contDiffAt.of_le (mod_cast le_top)),
      norm_smul, norm_mul]
    have hexp_norm : ‖cexp (negFourierPhase (m : E) y)‖ = 1 := by
      rw [negFourierPhase_apply, norm_exp]; simp
    have hderiv_le : ‖iteratedFDeriv ℝ k (fun z ↦ cexp (negFourierPhase (m : E) z)) y‖ ≤
        (2 * Real.pi) ^ k * (1 + ‖(m : E)‖) ^ k :=
      calc ‖iteratedFDeriv ℝ k (fun z ↦ cexp (negFourierPhase (m : E) z)) y‖
          ≤ (2 * Real.pi * ‖(m : E)‖) ^ k := by
            refine ((negFourierPhase (m : E)).norm_iteratedFDeriv_cexp_comp_le k y).trans ?_
            rw [hexp_norm, one_mul]; gcongr; exact norm_negFourierPhase_le (m : E)
        _ ≤ (2 * Real.pi) ^ k * (1 + ‖(m : E)‖) ^ k := by
            rw [mul_pow]; gcongr; linarith [norm_nonneg (m : E)]
    have hF_le : ‖T.localFourier ψ (-(m : E))‖ ≤
        B (k + r₀) * ((1 + ‖(m : E)‖) ^ (k + r₀))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      simpa [norm_neg] using hB (k + r₀) (-(m : E))
    calc ‖vL‖ * ‖T.localFourier ψ (-(m : E))‖ *
          ‖iteratedFDeriv ℝ k (fun z ↦ cexp (negFourierPhase (m : E) z)) y‖
        ≤ (‖vL‖ * (B (k + r₀) * ((1 + ‖(m : E)‖) ^ (k + r₀))⁻¹)) *
            ((2 * Real.pi) ^ k * (1 + ‖(m : E)‖) ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hF_le (norm_nonneg _)) hderiv_le
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (hB_nn _) (by positivity)))
      _ = vbound k m := by
          dsimp only [vbound]; have : 0 < (1 + ‖(m : E)‖) ^ k := by positivity
          rw [pow_add, mul_inv]; field_simp
  have hf_smooth : ContDiff ℝ ∞ (fun y ↦ ∑' m : Ldual, gterm m y) :=
    contDiff_tsum (fun m ↦ (hg_smooth m).of_le (mod_cast le_top))
      (fun k _ ↦ hv_sum k) (fun k m y _ ↦ hg_bound k m y)
  refine ⟨fun y ↦ ∑' m : Ldual, gterm m y, hf_smooth.contDiffOn, fun φ hφU ↦ ?_⟩
  let φℂ : 𝓓(Ω, ℂ) := postcompCLM (𝕜 := ℝ) ofRealCLM φ
  have hφK : support (φℂ : E → ℂ) ⊆ (K : Set E) := fun y hy ↦ by
    have hyU : y ∈ U := hφU (subset_tsupport _ (by simpa [φℂ] using hy))
    exact subset_tsupport (ψ : E → ℂ) (by simp [hψ1 hyU])
  let φK : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset φℂ.contDiff hφK
  have hψK1 : EqOn ψK 1 (support φK) := fun y hy ↦ by
    have hyU : y ∈ U := hφU (subset_tsupport _
      (by simpa [φK, φℂ, ContDiffMapSupportedIn.coe_of_support_subset] using hy))
    simpa [ψK, ContDiffMapSupportedIn.coe_of_support_subset] using hψ1 hyU
  let Λ : 𝓓_{K}(E, ℂ) →L[ℂ] ℂ := T.complexPairing ∘L ofSupportedInCLM ℂ hKΩ
  have hmap := (ContDiffMapSupportedIn.hasSum_fourier_smul_modulate L φK ψK
    (fun z hz ℓ h ↦ Subtype.ext (hL z hz ℓ ℓ.2 h)) hψK1).map Λ Λ.continuous
  have hΛφ : Λ φK = T φ := by
    rw [ContinuousLinearMap.comp_apply, show ofSupportedInCLM ℂ hKΩ φK = φℂ by
      ext y; simp [φK, ContDiffMapSupportedIn.coe_of_support_subset],
      complexPairing_postcompCLM_ofRealCLM]
  have hmap_eq :
      (⇑Λ ∘ fun m : Ldual ↦ ((ZLattice.covolume L : ℂ)⁻¹ * 𝓕 (φK : E → ℂ) m) •
        ψK.modulate m) = fun m : Ldual ↦ ∫ y, φ y • gterm m y := funext fun m ↦ by
    have hF_eq : (φK : E → ℂ) = fun y : E ↦ (φ y : ℂ) := by
      ext y; simp [φK, φℂ, ContDiffMapSupportedIn.coe_of_support_subset]
    have hloc := localFourier_eq_complexPairing_modulate T hKΩ (φ := ψ) (f := ψK)
      (fun y ↦ by simp [ψK, ContDiffMapSupportedIn.coe_of_support_subset]) (-(m : E))
    rw [neg_neg] at hloc
    have h1 : Λ ((vL * 𝓕 (φK : E → ℂ) m) • ψK.modulate m) =
        vL * 𝓕 (fun y : E ↦ (φ y : ℂ)) m * T.localFourier ψ (-(m : E)) := by
      rw [map_smul, smul_eq_mul, hF_eq, ContinuousLinearMap.comp_apply, coe_ofSupportedInCLM,
        ← hloc]
    have hF : 𝓕 (fun y : E ↦ (φ y : ℂ)) m =
        ∫ y : E, (φ y : ℂ) * cexp (negFourierPhase (m : E) y) := by
      rw [Real.fourier_eq]; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, negFourierPhase_apply]
      rw [mul_comm _ (φ y : ℂ)]; congr 2; push_cast; ring
    change Λ ((vL * 𝓕 (φK : E → ℂ) m) • ψK.modulate m) = ∫ y, φ y • gterm m y
    dsimp only [gterm]; rw [h1, hF,
      show vL * (∫ y : E, (φ y : ℂ) * cexp (negFourierPhase (m : E) y)) *
        T.localFourier ψ (-(m : E)) = (vL * T.localFourier ψ (-(m : E))) *
        ∫ y : E, (φ y : ℂ) * cexp (negFourierPhase (m : E) y) by ring, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      simp only [Complex.real_smul, smul_eq_mul]; ring)
  have hint_term (m : Ldual) : Integrable (fun y : E ↦ φ y • gterm m y) :=
    (φ.continuous.smul (hg_smooth m).continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.smul_right
  have hsum_norm : Summable (fun m : Ldual ↦ ∫ y : E, ‖φ y • gterm m y‖) := by
    have hφ_int : Integrable (fun y : E ↦ ‖φ y‖) :=
      φ.continuous.norm.integrable_of_hasCompactSupport φ.hasCompactSupport.norm
    refine ((hv_sum 0).mul_left (∫ y : E, ‖φ y‖)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    calc ∫ y : E, ‖φ y • gterm m y‖
        ≤ ∫ y : E, ‖φ y‖ * vbound 0 m :=
          integral_mono (hint_term m).norm (hφ_int.mul_const _) fun y ↦ by
            rw [norm_smul]; gcongr; simpa [norm_iteratedFDeriv_zero] using hg_bound 0 m y
      _ = (∫ y : E, ‖φ y‖) * vbound 0 m := integral_mul_const _ _
  rw [← hΛφ, ← hmap.tsum_eq, hmap_eq,
    integral_tsum_of_summable_integral_norm hint_term hsum_norm]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  exact ((ContinuousLinearMap.lsmul ℝ ℂ (φ y)).map_tsum <|
    .of_norm_bounded (hv_sum 0) fun m ↦ by
      simpa [norm_iteratedFDeriv_zero] using hg_bound 0 m y).symm

private theorem isSmoothNear_of_all_localFourier_decay {T : 𝓓'(Ω, ℂ)} {U₀ : Set E}
    (hU₀_open : IsOpen U₀) (hU₀_Ω : U₀ ⊆ Ω) {x : E} (hxU₀ : x ∈ U₀)
    (h_all_decay : ∀ χ : 𝓓(Ω, ℂ), tsupport χ ⊆ U₀ → ∀ N : ℕ,
      ∃ B : ℝ, ∀ η : E, (1 + ‖η‖) ^ N * ‖T.localFourier χ η‖ ≤ B) :
    T.IsSmoothNear x := by
  obtain ⟨K₁, hK₁, hxK₁, hK₁U₀⟩ :=
    exists_compact_between isCompact_singleton hU₀_open (singleton_subset_iff.2 hxU₀)
  obtain ⟨K₂, hK₂, hK₁K₂, hK₂U₀⟩ :=
    exists_compact_between hK₁ hU₀_open hK₁U₀
  obtain ⟨χ₀, hχ₀, -, hχ₀1, -, hχ₀s⟩ :=
    hK₁.exists_contDiff_cutoff isOpen_interior hK₁K₂
  let K : Compacts E := ⟨K₂, hK₂⟩
  have hKΩ : (K : Set E) ⊆ Ω := hK₂U₀.trans hU₀_Ω
  have hχ₀c : ContDiff ℝ ∞ fun y ↦ (χ₀ y : ℂ) := ofRealCLM.contDiff.comp hχ₀
  have hχ₀K : support (fun y ↦ (χ₀ y : ℂ)) ⊆ K₂ := fun y hy ↦
    interior_subset (hχ₀s (subset_tsupport _ (by simpa using hy)))
  let χK : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset hχ₀c hχ₀K
  let χ : 𝓓(Ω, ℂ) := ofSupportedIn hKΩ χK
  have hχ_tsupp : tsupport χ ⊆ U₀ :=
    (closure_minimal (fun _ hy ↦ χK.support_subset hy) hK₂.isClosed).trans hK₂U₀
  have hχ1 : EqOn χ 1 (interior K₁) := fun y hy ↦ by
    change χK y = 1
    rw [ContDiffMapSupportedIn.coe_of_support_subset,
      interior_subset (hχ₀1 (interior_subset hy)), ofReal_one]
  exact ⟨interior K₁, isOpen_interior, interior_subset.trans (hK₁U₀.trans hU₀_Ω),
    hxK₁ rfl, hasSmoothRepOn_of_rapidDecay_localFourier χ hχ1 (h_all_decay χ hχ_tsupp)⟩

/-- If `x ∈ Ω` and `(x, ξ) ∉ T.waveFrontSet` for all `ξ`, then `T.IsSmoothNear x`. -/
theorem isSmoothNear_of_forall_notMem_waveFrontSet {T : 𝓓'(Ω, ℂ)} {x : E}
    (hx : x ∈ Ω) (hWF : ∀ ξ : E, (x, ξ) ∉ T.waveFrontSet) : T.IsSmoothNear x := by
  have hsmooth (u : sphere (0 : E) 1) : T.IsMicrolocallySmoothAt x u.1 := by
    have hne : u.1 ≠ 0 := fun h0 ↦ by have := u.2; simp [h0] at this
    exact by_contra fun hns ↦ hWF u.1 (mem_waveFrontSet_iff.2 ⟨hx, hne, hns⟩)
  choose U hU_nhds Γ hΓ_open hΓ_mem hΓ_cone hΓ_decay using fun u ↦ (hsmooth u).exists_nhds_cone
  obtain ⟨s, hs_cov⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover
    (fun u : sphere (0 : E) 1 ↦ Γ u) hΓ_open (fun u hu ↦ mem_iUnion.2 ⟨⟨u, hu⟩, hΓ_mem ⟨u, hu⟩⟩)
  obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := _root_.mem_nhds_iff.1
    (inter_mem ((biInter_finset_mem s).2 fun u _ ↦ hU_nhds u) (Ω.isOpen.mem_nhds hx))
  refine isSmoothNear_of_all_localFourier_decay hU₀_open (hU₀_sub.trans inter_subset_right) hxU₀
    fun χ hχU₀ N ↦ ?_
  choose C hC using fun u : s ↦
    hΓ_decay u χ (hχU₀.trans (hU₀_sub.trans (inter_subset_left.trans (iInter₂_subset u.1 u.2)))) N
  let B₀ : ℝ := ∑ u : s, |C u|
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun u _ ↦ abs_nonneg (C u)
  refine ⟨B₀ + ‖T.localFourier χ 0‖, fun η ↦ ?_⟩
  by_cases hη : η = 0
  · subst hη; simp only [norm_zero, add_zero, one_pow, one_mul]; linarith
  · have hhat : ‖η‖⁻¹ • η ∈ sphere (0 : E) 1 := by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hη)]
    obtain ⟨u, hus, hmem⟩ := mem_iUnion₂.1 (hs_cov hhat)
    have hηΓ : η ∈ Γ u := by
      simpa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hη)] using
        hΓ_cone u ‖η‖ (norm_pos_iff.2 hη) (‖η‖⁻¹ • η) hmem
    have hb := (hC ⟨u, hus⟩ η hηΓ).trans (le_abs_self _)
    have hle : |C ⟨u, hus⟩| ≤ B₀ :=
      Finset.single_le_sum (f := fun j : s ↦ |C j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
    linarith [norm_nonneg (T.localFourier χ 0)]

/-- On any finite-dimensional real inner product space `E`,
`T.waveFrontSet = ∅ ↔ T.singularSupport = ∅`. -/
theorem waveFrontSet_eq_empty_iff_singularSupport_eq_empty (T : 𝓓'(Ω, ℂ)) :
    T.waveFrontSet = ∅ ↔ T.singularSupport = ∅ := by
  rw [← fst_image_waveFrontSet T, image_eq_empty]

/-! ### Examples: Zero-Dimensional Point Masses and Subspace Surface Measures -/

/-- On a subsingleton (zero-dimensional) space `E`, every distribution has empty singular
support. -/
theorem singularSupport_eq_empty_of_subsingleton [Subsingleton E] (T : 𝓓'(Ω, ℂ)) :
    T.singularSupport = ∅ := by
  rw [← waveFrontSet_eq_empty_iff_singularSupport_eq_empty]
  exact eq_empty_iff_forall_notMem.2 fun ⟨_, ξ⟩ h ↦
    (mem_waveFrontSet_iff.1 h).2.1 (Subsingleton.elim ξ 0)

/-- On a subsingleton space `E`, the complex Dirac point mass at `x₀` has empty singular
support. -/
theorem singularSupport_delta_of_subsingleton [Subsingleton E] (x₀ : E) :
    (mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ))).singularSupport = ∅ :=
  singularSupport_eq_empty_of_subsingleton _

/-- The surface measure of the whole space `V = ⊤` has empty singular support. -/
theorem singularSupport_ofFun_one_map_subtype_top :
    (ofFun Ω (1 : E → ℂ)
      (volume.map ((↑) : (⊤ : Submodule ℝ E) → E)) ⊤).singularSupport = ∅ := by
  rw [← fst_image_waveFrontSet, waveFrontSet_ofFun_one_map_subtype]
  have h : (((⊤ : Submodule ℝ E)ᗮ : Submodule ℝ E) : Set E) \ {0} = ∅ := by
    simp [Submodule.top_orthogonal_eq_bot]
  rw [h, prod_empty, image_empty]

/-- For a proper subspace `V ≠ ⊤`, the surface measure along `V` has singular support
`Ω ∩ V`. -/
theorem singularSupport_ofFun_one_map_subtype_of_ne_top {V : Submodule ℝ E} (hV : V ≠ ⊤) :
    (ofFun Ω (1 : E → ℂ) (volume.map ((↑) : V → E)) ⊤).singularSupport =
      (Ω : Set E) ∩ V := by
  rw [← fst_image_waveFrontSet, waveFrontSet_ofFun_one_map_subtype]
  have hbot : Vᗮ ≠ ⊥ := fun h ↦ hV <| by
    rw [← V.orthogonal_orthogonal, h, Submodule.bot_orthogonal_eq_top]
  obtain ⟨ξ, hξV, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  ext x
  simp only [mem_image, mem_prod, mem_inter_iff, Set.mem_sdiff, SetLike.mem_coe, mem_singleton_iff,
    Prod.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨ξ, hx, hξV, hξ0⟩⟩

/-- For a proper subspace `V ≠ ⊤` meeting `Ω`, the wave front set of the surface measure along
`V` is nonempty. -/
theorem waveFrontSet_nonempty_ofFun_one_map_subtype {V : Submodule ℝ E} (hV : V ≠ ⊤)
    (hΩV : ((Ω : Set E) ∩ V).Nonempty) :
    (ofFun Ω (1 : E → ℂ) (volume.map ((↑) : V → E)) ⊤).waveFrontSet.Nonempty := by
  rw [waveFrontSet_ofFun_one_map_subtype]
  have hbot : Vᗮ ≠ ⊥ := fun h ↦ hV <| by
    rw [← V.orthogonal_orthogonal, h, Submodule.bot_orthogonal_eq_top]
  obtain ⟨x, hx⟩ := hΩV
  obtain ⟨ξ, hξV, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  exact ⟨(x, ξ), hx, hξV, hξ0⟩

/-- For a nontrivial proper subspace `V` meeting `Ω`, the wave front set of the surface measure
along `V` is a proper subset of `singsupp ×ˢ {0}ᶜ`. -/
theorem waveFrontSet_ssubset_singularSupport_prod_compl_zero_ofFun_one_map_subtype
    {V : Submodule ℝ E} (hV_pos : 0 < Module.finrank ℝ V) (hV_top : V ≠ ⊤)
    (hΩV : ((Ω : Set E) ∩ V).Nonempty) :
    (ofFun Ω (1 : E → ℂ) (volume.map ((↑) : V → E)) ⊤).waveFrontSet ⊂
      (ofFun Ω (1 : E → ℂ) (volume.map ((↑) : V → E)) ⊤).singularSupport ×ˢ
        ({0}ᶜ : Set E) := by
  rw [waveFrontSet_ofFun_one_map_subtype, singularSupport_ofFun_one_map_subtype_of_ne_top hV_top]
  refine ⟨prod_mono subset_rfl fun _ h ↦ h.2, fun hsub ↦ ?_⟩
  obtain ⟨x, hx⟩ := hΩV
  have hV_ne_bot : V ≠ ⊥ := fun h ↦ by subst h; simp at hV_pos
  obtain ⟨ξ, hξV, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne_bot
  have hmem : (x, ξ) ∈ ((Ω : Set E) ∩ V) ×ˢ ((Vᗮ : Set E) \ {0}) := hsub ⟨hx, hξ0⟩
  exact hξ0 (inner_self_eq_zero.1 (hmem.2.1 ξ hξV))
end WaveFrontProjection
end Distribution
