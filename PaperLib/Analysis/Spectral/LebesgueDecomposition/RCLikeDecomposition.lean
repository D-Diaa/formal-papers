module

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.RCLike
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Three-Way Orthogonal Lebesgue Decomposition and Spectral Parts over `RCLike 𝕜`

For a bounded self-adjoint operator `A : H →L[𝕜] H` on a complete Hilbert space `H` over
`RCLike 𝕜`, this module builds the three-way orthogonal spectral Lebesgue decomposition
`H = ℋ_ac(A) ⊕ ℋ_sc(A) ⊕ ℋ_pp(A)` with reducing restricted self-adjoint parts and an
eigenvector Hilbert basis of `ℋ_pp(A)`, together with the spectral decomposition
`σ_ℝ(A) = closure σ_p(A) ∪ σ_ac(A) ∪ σ_sc(A)`.

## Main declarations

- Three-way orthogonal Lebesgue decomposition (`ContinuousLinearMap`):
  `spectralContinuousSubspace`, `spectralPurePointSubspace`, `spectralACSubspace`,
  `spectralSingularSubspace`, `spectralSCSubspace`, `spectralContProjection`,
  `spectralPPProjection`, `spectralACProjection`, `spectralSCProjection`,
  `spectralACProjection_add_spectralSCProjection`,
  `spectralACProjection_add_spectralSCProjection_add_spectralPPProjection`,
  `spectralACSubspace_sup_spectralSCSubspace`, `sup_spectralSubspaces_eq_top`,
  `isCompl_spectralContinuousSubspace_spectralPurePointSubspace`,
  `isReducing_spectralContinuousSubspace`, `isReducing_spectralPurePointSubspace`,
  `isReducing_spectralACSubspace`, `isReducing_spectralSCSubspace`, `continuousPartOp`,
  `acPartOp`, `scPartOp`, `purePointPartOp`, `acPartOp_diagMeasure_ac`, `scPartOp_diagMeasure_sc`,
  `spectralPurePointSubspace_eq_topologicalClosure_iSup_eigenspace`,
  `exists_hilbertBasis_spectralPurePointSubspace`.
- Spectral parts (`ContinuousLinearMap`): `realPointSpectrum`, `realPointSpectrum_def`,
  `mem_realPointSpectrum_iff`, `purePointPartSpectrum`, `continuousPartSpectrum`, `acPartSpectrum`,
  `scPartSpectrum`, `continuousPartSpectrum_eq_ac_union_sc`,
  `purePointPartSpectrum_eq_closure_realPointSpectrum`,
  `spectrum_restrictScalars_eq_closure_realPointSpectrum_union_continuousPartSpectrum`,
  `spectrum_real_eq_closure_realPointSpectrum_union_continuousPartSpectrum`,
  `continuousPartSpectrum_eq_empty_iff`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

/-! ### Private complexification descending helpers -/

private lemma toLp_ofReal_inj {X : Type*} [Zero X] :
    Function.Injective (fun x : X ↦ WithLp.toLp 2 (TauCeti.Complexification.ofReal x)) :=
  fun _ _ h ↦ by simpa using congrArg (fun w ↦ w.ofLp.re) h

private lemma toLp_ofReal_add {X : Type*} [NormedAddCommGroup X] (x y : X) :
    WithLp.toLp 2 (TauCeti.Complexification.ofReal (x + y)) =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal x) +
        WithLp.toLp 2 (TauCeti.Complexification.ofReal y) := by
  apply WithLp.ofLp_injective 2; ext <;> simp

private lemma continuous_toLp_ofReal (X : Type*) [NormedAddCommGroup X] :
    Continuous (fun x : X ↦ WithLp.toLp 2 (TauCeti.Complexification.ofReal x)) := by
  refine (Isometry.of_dist_eq fun x y ↦ ?_).continuous
  have hsub : WithLp.toLp 2 (TauCeti.Complexification.ofReal x) -
      WithLp.toLp 2 (TauCeti.Complexification.ofReal y) =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal (x - y)) := by
    apply WithLp.ofLp_injective 2; ext <;> simp
  rw [dist_eq_norm, dist_eq_norm, hsub, WithLp.complexification_norm_toLp_ofReal]

private lemma complexify_conj_mem_iff {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (V : Submodule 𝕜 H) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    ∀ (V_ℂ : Submodule ℂ (WithLp 2 (TauCeti.Complexification H))),
      (∀ ψ : H, ψ ∈ V ↔ WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ) ∈ V_ℂ) →
      (∀ z ∈ V_ℂ, WithLp.toLp 2 (TauCeti.Complexification.conj H z.ofLp) ∈ V_ℂ) →
      ∀ z : WithLp 2 (TauCeti.Complexification H),
        z ∈ V_ℂ ↔ z.ofLp.re ∈ V ∧ z.ofLp.im ∈ V := by
  intro _ V_ℂ hmem hconj z
  let ι : H → WithLp 2 (TauCeti.Complexification H) :=
    fun ψ ↦ WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ)
  let c : WithLp 2 (TauCeti.Complexification H) :=
    WithLp.toLp 2 (TauCeti.Complexification.conj H z.ofLp)
  have hre_id : z + c = (2 : ℂ) • ι z.ofLp.re := by
    apply WithLp.ofLp_injective 2; ext <;> simp [c, ι, two_smul]
  have him_id : Complex.I • (c - z) = (2 : ℂ) • ι z.ofLp.im := by
    apply WithLp.ofLp_injective 2; ext <;> simp [c, ι, two_smul]
  refine ⟨fun hz ↦ ⟨(hmem _).2 ?_, (hmem _).2 ?_⟩, fun ⟨hre, him⟩ ↦ ?_⟩
  · have hre := V_ℂ.smul_mem ((2 : ℂ)⁻¹) (V_ℂ.add_mem hz (hconj z hz))
    rw [hre_id, smul_smul] at hre
    simpa [ι] using hre
  · have him := V_ℂ.smul_mem ((2 : ℂ)⁻¹) (V_ℂ.smul_mem Complex.I (V_ℂ.sub_mem (hconj z hz) hz))
    rw [him_id, smul_smul] at him
    simpa [ι] using him
  · have hz_eq : ι z.ofLp.re + Complex.I • ι z.ofLp.im = z := by
      apply WithLp.ofLp_injective 2; ext <;> simp [ι]
    rw [← hz_eq]
    exact V_ℂ.add_mem ((hmem _).1 hre) (V_ℂ.smul_mem Complex.I ((hmem _).1 him))

private lemma isOrtho_of_complexify {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (U V : Submodule 𝕜 H) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    ∀ (U_ℂ V_ℂ : Submodule ℂ (WithLp 2 (TauCeti.Complexification H))),
      (∀ ψ : H, ψ ∈ U ↔ WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ) ∈ U_ℂ) →
      (∀ ψ : H, ψ ∈ V ↔ WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ) ∈ V_ℂ) →
      U_ℂ.IsOrtho V_ℂ → U.IsOrtho V := by
  intro _ U_ℂ V_ℂ hU hV horth
  rw [Submodule.isOrtho_iff_inner_eq]; intro u hu v hv
  have h1 : RCLike.re ⟪u, star ⟪u, v⟫_𝕜 • v⟫_𝕜 = 0 := by
    have hre := congrArg Complex.re
      ((Submodule.isOrtho_iff_inner_eq.1 horth) _ ((hU u).1 hu) _
        ((hV (star ⟪u, v⟫_𝕜 • v)).1 (V.smul_mem (star ⟪u, v⟫_𝕜) hv)))
    simpa [WithLp.complexification_re_inner, real_inner_eq_re_inner 𝕜] using hre
  have h2 : RCLike.re ⟪u, star ⟪u, v⟫_𝕜 • v⟫_𝕜 = ‖⟪u, v⟫_𝕜‖ ^ 2 := by
    rw [inner_smul_right, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [h2, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h1; exact h1

private lemma toLp_ofReal_starProjection {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] :
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    ∀ (V_ℂ : Submodule ℂ (WithLp 2 (TauCeti.Complexification H))) [V_ℂ.HasOrthogonalProjection],
      (∀ ψ : H, ψ ∈ V ↔ WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ) ∈ V_ℂ) →
      (∀ z ∈ V_ℂ, WithLp.toLp 2 (TauCeti.Complexification.conj H z.ofLp) ∈ V_ℂ) →
      ∀ ψ : H, WithLp.toLp 2 (TauCeti.Complexification.ofReal (V.starProjection ψ)) =
        V_ℂ.starProjection (WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ)) := by
  intro _ V_ℂ _ hmem hconj ψ
  symm
  refine V_ℂ.eq_starProjection_of_mem_orthogonal ((hmem _).1 (V.starProjection_apply_mem ψ)) ?_
  rw [Submodule.mem_orthogonal']; intro z hz
  obtain ⟨hzre, hzim⟩ := (complexify_conj_mem_iff V V_ℂ hmem hconj z).1 hz
  have hw := V.sub_starProjection_mem_orthogonal ψ
  have h0 (u : H) (hu : u ∈ V) : ⟪ψ - V.starProjection ψ, u⟫_ℝ = 0 := by
    rw [real_inner_eq_re_inner 𝕜, (Submodule.mem_orthogonal' V _).1 hw u hu, map_zero]
  apply Complex.ext
  · rw [WithLp.complexification_re_inner]; simp [h0 _ hzre]
  · rw [WithLp.complexification_im_inner]; simp [h0 _ hzim]

private lemma isClosed_of_toLp_ofReal_preimage {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (V : Submodule 𝕜 H) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    ∀ (V_ℂ : Submodule ℂ (WithLp 2 (TauCeti.Complexification H))),
      IsClosed (V_ℂ : Set (WithLp 2 (TauCeti.Complexification H))) →
      (∀ ψ : H, ψ ∈ V ↔ WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ) ∈ V_ℂ) →
      IsClosed (V : Set H) := by
  intro _ V_ℂ hcl hmem
  have hpre : (V : Set H) =
      (fun x : H ↦ WithLp.toLp 2 (TauCeti.Complexification.ofReal x)) ⁻¹' (V_ℂ : Set _) := by
    ext ψ; exact SetLike.mem_coe.trans ((hmem ψ).trans SetLike.mem_coe.symm)
  rw [hpre]; exact hcl.preimage (continuous_toLp_ofReal H)

namespace ContinuousLinearMap

/-! ### Three-way orthogonal Lebesgue decomposition -/

section LebesgueDecomposition

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma smul_positiveSingletons {μ : Measure ℝ} {c : ℝ≥0∞} (hc0 : c ≠ 0) :
    Measure.positiveSingletons (c • μ) = Measure.positiveSingletons μ := by
  ext x; simp [Measure.mem_positiveSingletons_iff, smul_apply, smul_eq_mul, mul_eq_zero, hc0]

/-- The spectral continuous subspace `ℋ_c(A)` of vectors whose spectral diagonal measure is
atomless. -/
def spectralContinuousSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) : Submodule 𝕜 H where
  carrier := {ψ : H | ∀ x : ℝ, spectralDiagMeasure A hA ψ {x} = 0}
  zero_mem' x := by simp
  add_mem' {ψ φ} hψ hφ x := by
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    let P := (A.restrictScalars ℝ).complexifyL2.realSpectralPVM
      (isSelfAdjoint_complexifyL2_iff.2 (isSelfAdjoint_restrictScalars_iff.2 hA))
    have hmem : WithLp.toLp 2 (TauCeti.Complexification.ofReal (ψ + φ)) ∈ P.continuousSubspace := by
      rw [toLp_ofReal_add]; exact P.continuousSubspace.add_mem
        ((TauCeti.ProjValMeasure.mem_continuousSubspace_iff P _).2
          fun y ↦ by rw [← spectralDiagMeasure_def]; exact hψ y)
        ((TauCeti.ProjValMeasure.mem_continuousSubspace_iff P _).2
          fun y ↦ by rw [← spectralDiagMeasure_def]; exact hφ y)
    have hres := (TauCeti.ProjValMeasure.mem_continuousSubspace_iff P _).1 hmem x
    rwa [← spectralDiagMeasure_def] at hres
  smul_mem' c {ψ} hψ x := by
    rw [spectralDiagMeasure_smul, smul_apply, smul_eq_mul, hψ x, mul_zero]

/-- Membership characterization for `spectralContinuousSubspace A hA`. -/
theorem mem_spectralContinuousSubspace_iff (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    ψ ∈ spectralContinuousSubspace A hA ↔ ∀ x : ℝ, spectralDiagMeasure A hA ψ {x} = 0 := (Iff.rfl)

/-- The spectral pure-point subspace `ℋ_pp(A)` of vectors whose spectral diagonal measure is
concentrated on its atoms. -/
def spectralPurePointSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) : Submodule 𝕜 H where
  carrier := {ψ : H | spectralDiagMeasure A hA ψ
    (Measure.positiveSingletons (spectralDiagMeasure A hA ψ))ᶜ = 0}
  zero_mem' := by simp
  add_mem' {ψ φ} hψ hφ := by
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    let P := (A.restrictScalars ℝ).complexifyL2.realSpectralPVM
      (isSelfAdjoint_complexifyL2_iff.2 (isSelfAdjoint_restrictScalars_iff.2 hA))
    have hmem : WithLp.toLp 2 (TauCeti.Complexification.ofReal (ψ + φ)) ∈ P.purePointSubspace := by
      rw [toLp_ofReal_add]; exact P.purePointSubspace.add_mem
        ((TauCeti.ProjValMeasure.mem_purePointSubspace_iff P _).2
          (by have h : spectralDiagMeasure A hA ψ _ = 0 := hψ
              rw [spectralDiagMeasure_def] at h; exact h))
        ((TauCeti.ProjValMeasure.mem_purePointSubspace_iff P _).2
          (by have h : spectralDiagMeasure A hA φ _ = 0 := hφ
              rw [spectralDiagMeasure_def] at h; exact h))
    have hres := (TauCeti.ProjValMeasure.mem_purePointSubspace_iff P _).1 hmem
    rw [← spectralDiagMeasure_def] at hres; exact hres
  smul_mem' c {ψ} hψ := by
    by_cases hc : c = 0
    · simp [hc]
    · have hc0 : ‖c‖ₑ ^ 2 ≠ 0 := pow_ne_zero 2 (eNorm_ne_zero.2 hc)
      change spectralDiagMeasure A hA (c • ψ)
        (Measure.positiveSingletons (spectralDiagMeasure A hA (c • ψ)))ᶜ = 0
      rw [spectralDiagMeasure_smul, smul_positiveSingletons hc0, smul_apply, smul_eq_mul,
        hψ, mul_zero]

/-- Membership characterization for `spectralPurePointSubspace A hA`. -/
@[simp] theorem mem_spectralPurePointSubspace_iff (A : H →L[𝕜] H) (hA : IsSelfAdjoint A)
    (ψ : H) :
    ψ ∈ spectralPurePointSubspace A hA ↔
      spectralDiagMeasure A hA ψ (Measure.positiveSingletons (spectralDiagMeasure A hA ψ))ᶜ = 0 :=
  (Iff.rfl)

/-- The spectral absolutely continuous subspace `ℋ_ac(A)` of vectors whose spectral diagonal
measure is absolutely continuous with respect to Lebesgue measure. -/
def spectralACSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) : Submodule 𝕜 H where
  carrier := {ψ : H | spectralDiagMeasure A hA ψ ≪ volume}
  zero_mem' := by simp [Measure.AbsolutelyContinuous.zero]
  add_mem' {ψ φ} hψ hφ := by
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    let P := (A.restrictScalars ℝ).complexifyL2.realSpectralPVM
      (isSelfAdjoint_complexifyL2_iff.2 (isSelfAdjoint_restrictScalars_iff.2 hA))
    have hmem : WithLp.toLp 2 (TauCeti.Complexification.ofReal (ψ + φ)) ∈
        P.absolutelyContinuousSubspace := by
      rw [toLp_ofReal_add]; exact P.absolutelyContinuousSubspace.add_mem
        ((TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff P _).2
          (by have h : spectralDiagMeasure A hA ψ ≪ volume := hψ
              rw [spectralDiagMeasure_def] at h; exact h))
        ((TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff P _).2
          (by have h : spectralDiagMeasure A hA φ ≪ volume := hφ
              rw [spectralDiagMeasure_def] at h; exact h))
    have hres := (TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff P _).1 hmem
    rw [← spectralDiagMeasure_def] at hres; exact hres
  smul_mem' c {ψ} hψ := Measure.AbsolutelyContinuous.mk fun _ _ hvol ↦ by
    rw [spectralDiagMeasure_smul, smul_apply, hψ hvol, smul_zero]

/-- Membership characterization for `spectralACSubspace A hA`. -/
@[simp] theorem mem_spectralACSubspace_iff (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    ψ ∈ spectralACSubspace A hA ↔ spectralDiagMeasure A hA ψ ≪ volume := (Iff.rfl)

/-- The spectral singular subspace of vectors whose spectral diagonal measure is mutually singular
with respect to Lebesgue measure. -/
def spectralSingularSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) : Submodule 𝕜 H where
  carrier := {ψ : H | (spectralDiagMeasure A hA ψ).MutuallySingular volume}
  zero_mem' := by simp
  add_mem' {ψ φ} hψ hφ := by
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    let P := (A.restrictScalars ℝ).complexifyL2.realSpectralPVM
      (isSelfAdjoint_complexifyL2_iff.2 (isSelfAdjoint_restrictScalars_iff.2 hA))
    have hmem : WithLp.toLp 2 (TauCeti.Complexification.ofReal (ψ + φ)) ∈ P.singularSubspace := by
      rw [toLp_ofReal_add]; exact P.singularSubspace.add_mem
        ((TauCeti.ProjValMeasure.mem_singularSubspace_iff P _).2
          (by have h : (spectralDiagMeasure A hA ψ).MutuallySingular volume := hψ
              rw [spectralDiagMeasure_def] at h; exact h))
        ((TauCeti.ProjValMeasure.mem_singularSubspace_iff P _).2
          (by have h : (spectralDiagMeasure A hA φ).MutuallySingular volume := hφ
              rw [spectralDiagMeasure_def] at h; exact h))
    have hres := (TauCeti.ProjValMeasure.mem_singularSubspace_iff P _).1 hmem
    rw [← spectralDiagMeasure_def] at hres; exact hres
  smul_mem' c {ψ} hψ := ⟨hψ.nullSet, hψ.measurableSet_nullSet,
    by rw [spectralDiagMeasure_smul, smul_apply, hψ.measure_nullSet, smul_zero],
    hψ.measure_compl_nullSet⟩

/-- Membership characterization for `spectralSingularSubspace A hA`. -/
@[simp] theorem mem_spectralSingularSubspace_iff (A : H →L[𝕜] H) (hA : IsSelfAdjoint A)
    (ψ : H) :
    ψ ∈ spectralSingularSubspace A hA ↔ (spectralDiagMeasure A hA ψ).MutuallySingular volume :=
  (Iff.rfl)

/-- The spectral singular continuous subspace `ℋ_sc(A) = ℋ_c(A) ⊓ ℋ_s(A)`. -/
def spectralSCSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) : Submodule 𝕜 H :=
  spectralContinuousSubspace A hA ⊓ spectralSingularSubspace A hA

/-- Membership characterization for `spectralSCSubspace A hA`. -/
theorem mem_spectralSCSubspace_iff (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    ψ ∈ spectralSCSubspace A hA ↔
      (∀ x : ℝ, spectralDiagMeasure A hA ψ {x} = 0) ∧
        (spectralDiagMeasure A hA ψ).MutuallySingular volume := (Iff.rfl)

/-- `spectralContinuousSubspace A hA` is closed in `H`. -/
instance isClosed_spectralContinuousSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    IsClosed (spectralContinuousSubspace A hA : Set H) := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  let P := (A.restrictScalars ℝ).complexifyL2.realSpectralPVM
    (isSelfAdjoint_complexifyL2_iff.2 (isSelfAdjoint_restrictScalars_iff.2 hA))
  exact isClosed_of_toLp_ofReal_preimage (spectralContinuousSubspace A hA) P.continuousSubspace
    P.isClosed_continuousSubspace
    (fun _ ↦ by
      rw [mem_spectralContinuousSubspace_iff,
        TauCeti.ProjValMeasure.mem_continuousSubspace_iff, spectralDiagMeasure_def])

/-- `spectralPurePointSubspace A hA` is closed in `H`. -/
instance isClosed_spectralPurePointSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    IsClosed (spectralPurePointSubspace A hA : Set H) := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  let P := (A.restrictScalars ℝ).complexifyL2.realSpectralPVM
    (isSelfAdjoint_complexifyL2_iff.2 (isSelfAdjoint_restrictScalars_iff.2 hA))
  exact isClosed_of_toLp_ofReal_preimage (spectralPurePointSubspace A hA) P.purePointSubspace
    P.isClosed_purePointSubspace
    (fun _ ↦ by
      rw [mem_spectralPurePointSubspace_iff,
        TauCeti.ProjValMeasure.mem_purePointSubspace_iff, spectralDiagMeasure_def])

/-- `spectralACSubspace A hA` is closed in `H`. -/
instance isClosed_spectralACSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    IsClosed (spectralACSubspace A hA : Set H) := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  let P := (A.restrictScalars ℝ).complexifyL2.realSpectralPVM
    (isSelfAdjoint_complexifyL2_iff.2 (isSelfAdjoint_restrictScalars_iff.2 hA))
  exact isClosed_of_toLp_ofReal_preimage (spectralACSubspace A hA) P.absolutelyContinuousSubspace
    P.isClosed_absolutelyContinuousSubspace
    (fun _ ↦ by
      rw [mem_spectralACSubspace_iff,
        TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff, spectralDiagMeasure_def])

/-- `spectralSingularSubspace A hA` is closed in `H`. -/
instance isClosed_spectralSingularSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    IsClosed (spectralSingularSubspace A hA : Set H) := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  let P := (A.restrictScalars ℝ).complexifyL2.realSpectralPVM
    (isSelfAdjoint_complexifyL2_iff.2 (isSelfAdjoint_restrictScalars_iff.2 hA))
  exact isClosed_of_toLp_ofReal_preimage (spectralSingularSubspace A hA) P.singularSubspace
    P.isClosed_singularSubspace
    (fun _ ↦ by
      rw [mem_spectralSingularSubspace_iff,
        TauCeti.ProjValMeasure.mem_singularSubspace_iff, spectralDiagMeasure_def])

/-- `spectralSCSubspace A hA` is closed in `H`. -/
instance isClosed_spectralSCSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    IsClosed (spectralSCSubspace A hA : Set H) :=
  (isClosed_spectralContinuousSubspace A hA).inter (isClosed_spectralSingularSubspace A hA)

/-- Every absolutely continuous vector has atomless spectral diagonal measure. -/
theorem spectralACSubspace_le_spectralContinuousSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    spectralACSubspace A hA ≤ spectralContinuousSubspace A hA :=
  fun _ hψ _ ↦ hψ Real.volume_singleton

/-- `ℋ_ac(A)` and `ℋ_sc(A)` are orthogonal. -/
theorem isOrtho_spectralACSubspace_spectralSCSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    (spectralACSubspace A hA).IsOrtho (spectralSCSubspace A hA) := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  let P := (A.restrictScalars ℝ).complexifyL2.realSpectralPVM
    (isSelfAdjoint_complexifyL2_iff.2 (isSelfAdjoint_restrictScalars_iff.2 hA))
  exact isOrtho_of_complexify (spectralACSubspace A hA) (spectralSCSubspace A hA)
    P.absolutelyContinuousSubspace P.singularContinuousSubspace
    (fun _ ↦ by
      rw [mem_spectralACSubspace_iff,
        TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff, spectralDiagMeasure_def])
    (fun _ ↦ by
      rw [mem_spectralSCSubspace_iff,
        TauCeti.ProjValMeasure.mem_singularContinuousSubspace_iff, spectralDiagMeasure_def])
    P.isOrtho_absolutelyContinuousSubspace_singularContinuousSubspace

/-- `ℋ_ac(A)` and `ℋ_pp(A)` are orthogonal. -/
theorem isOrtho_spectralACSubspace_spectralPurePointSubspace (A : H →L[𝕜] H)
    (hA : IsSelfAdjoint A) :
    (spectralACSubspace A hA).IsOrtho (spectralPurePointSubspace A hA) := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  let P := (A.restrictScalars ℝ).complexifyL2.realSpectralPVM
    (isSelfAdjoint_complexifyL2_iff.2 (isSelfAdjoint_restrictScalars_iff.2 hA))
  exact isOrtho_of_complexify (spectralACSubspace A hA) (spectralPurePointSubspace A hA)
    P.absolutelyContinuousSubspace P.purePointSubspace
    (fun _ ↦ by
      rw [mem_spectralACSubspace_iff,
        TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff, spectralDiagMeasure_def])
    (fun _ ↦ by
      rw [mem_spectralPurePointSubspace_iff,
        TauCeti.ProjValMeasure.mem_purePointSubspace_iff, spectralDiagMeasure_def])
    P.isOrtho_absolutelyContinuousSubspace_purePointSubspace

/-- `ℋ_sc(A)` and `ℋ_pp(A)` are orthogonal. -/
theorem isOrtho_spectralSCSubspace_spectralPurePointSubspace (A : H →L[𝕜] H)
    (hA : IsSelfAdjoint A) :
    (spectralSCSubspace A hA).IsOrtho (spectralPurePointSubspace A hA) := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  let P := (A.restrictScalars ℝ).complexifyL2.realSpectralPVM
    (isSelfAdjoint_complexifyL2_iff.2 (isSelfAdjoint_restrictScalars_iff.2 hA))
  exact isOrtho_of_complexify (spectralSCSubspace A hA) (spectralPurePointSubspace A hA)
    P.singularContinuousSubspace P.purePointSubspace
    (fun _ ↦ by
      rw [mem_spectralSCSubspace_iff,
        TauCeti.ProjValMeasure.mem_singularContinuousSubspace_iff, spectralDiagMeasure_def])
    (fun _ ↦ by
      rw [mem_spectralPurePointSubspace_iff,
        TauCeti.ProjValMeasure.mem_purePointSubspace_iff, spectralDiagMeasure_def])
    P.isOrtho_singularContinuousSubspace_purePointSubspace

/-- Orthogonal projection onto `ℋ_c(A)`. -/
def spectralContProjection (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) : H →L[𝕜] H :=
  have := (isClosed_spectralContinuousSubspace A hA).isComplete.completeSpace_coe
  (spectralContinuousSubspace A hA).starProjection

/-- Orthogonal projection onto `ℋ_pp(A)`. -/
def spectralPPProjection (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) : H →L[𝕜] H :=
  have := (isClosed_spectralPurePointSubspace A hA).isComplete.completeSpace_coe
  (spectralPurePointSubspace A hA).starProjection

/-- Orthogonal projection onto `ℋ_ac(A)`. -/
def spectralACProjection (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) : H →L[𝕜] H :=
  have := (isClosed_spectralACSubspace A hA).isComplete.completeSpace_coe
  (spectralACSubspace A hA).starProjection

/-- Orthogonal projection onto `ℋ_sc(A)`. -/
def spectralSCProjection (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) : H →L[𝕜] H :=
  have := (isClosed_spectralSCSubspace A hA).isComplete.completeSpace_coe
  (spectralSCSubspace A hA).starProjection

private lemma toLp_ofReal_spectralProjections (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) (ψ : H) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    let hA_ℝ := isSelfAdjoint_restrictScalars_iff.2 hA
    let P := (A.restrictScalars ℝ).complexifyL2.realSpectralPVM
      (isSelfAdjoint_complexifyL2_iff.2 hA_ℝ)
    WithLp.toLp 2 (TauCeti.Complexification.ofReal (spectralACProjection A hA ψ)) =
        P.acProjection (WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ)) ∧
      WithLp.toLp 2 (TauCeti.Complexification.ofReal (spectralSCProjection A hA ψ)) =
        P.scProjection (WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ)) ∧
      WithLp.toLp 2 (TauCeti.Complexification.ofReal (spectralPPProjection A hA ψ)) =
        P.ppProjection (WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ)) ∧
      WithLp.toLp 2 (TauCeti.Complexification.ofReal (spectralContProjection A hA ψ)) =
        P.continuousSubspace.starProjection
          (WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ)) := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  have hA_ℝ : IsSelfAdjoint (A.restrictScalars ℝ) := isSelfAdjoint_restrictScalars_iff.2 hA
  let P := (A.restrictScalars ℝ).complexifyL2.realSpectralPVM
    (isSelfAdjoint_complexifyL2_iff.2 hA_ℝ)
  have hconj (z : WithLp 2 (TauCeti.Complexification H)) :
      P.diag (WithLp.toLp 2 (TauCeti.Complexification.conj H z.ofLp)) = P.diag z :=
    realSpectralPVM_diag_conj hA_ℝ z
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [P.acProjection_def]
    exact toLp_ofReal_starProjection (spectralACSubspace A hA) P.absolutelyContinuousSubspace
      (fun _ ↦ by
        rw [mem_spectralACSubspace_iff,
          TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff, spectralDiagMeasure_def])
      (fun z hz ↦ by
        rw [TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff, hconj]
        exact (TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff P z).1 hz) ψ
  · rw [P.scProjection_def]
    exact toLp_ofReal_starProjection (spectralSCSubspace A hA) P.singularContinuousSubspace
      (fun _ ↦ by
        rw [mem_spectralSCSubspace_iff,
          TauCeti.ProjValMeasure.mem_singularContinuousSubspace_iff, spectralDiagMeasure_def])
      (fun z hz ↦ by
        rw [TauCeti.ProjValMeasure.mem_singularContinuousSubspace_iff, hconj]
        exact (TauCeti.ProjValMeasure.mem_singularContinuousSubspace_iff P z).1 hz) ψ
  · rw [P.ppProjection_def]
    exact toLp_ofReal_starProjection (spectralPurePointSubspace A hA) P.purePointSubspace
      (fun _ ↦ by
        rw [mem_spectralPurePointSubspace_iff,
          TauCeti.ProjValMeasure.mem_purePointSubspace_iff, spectralDiagMeasure_def])
      (fun z hz ↦ by
        rw [TauCeti.ProjValMeasure.mem_purePointSubspace_iff, hconj]
        exact (TauCeti.ProjValMeasure.mem_purePointSubspace_iff P z).1 hz) ψ
  · exact toLp_ofReal_starProjection (spectralContinuousSubspace A hA) P.continuousSubspace
      (fun _ ↦ by
        rw [mem_spectralContinuousSubspace_iff,
          TauCeti.ProjValMeasure.mem_continuousSubspace_iff, spectralDiagMeasure_def])
      (fun z hz ↦ by
        rw [TauCeti.ProjValMeasure.mem_continuousSubspace_iff, hconj]
        exact (TauCeti.ProjValMeasure.mem_continuousSubspace_iff P z).1 hz) ψ

/-- `P_ac + P_sc = P_c`. -/
theorem spectralACProjection_add_spectralSCProjection (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    spectralACProjection A hA + spectralSCProjection A hA = spectralContProjection A hA := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H; ext ψ; apply toLp_ofReal_inj; dsimp only
  obtain ⟨h1, h2, _, h4⟩ := toLp_ofReal_spectralProjections A hA ψ
  have hsum := DFunLike.congr_fun
    ((A.restrictScalars ℝ).complexifyL2.realSpectralPVM
      (isSelfAdjoint_complexifyL2_iff.2
        (isSelfAdjoint_restrictScalars_iff.2 hA))).acProjection_add_scProjection
    (WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ))
  change WithLp.toLp 2 (TauCeti.Complexification.ofReal
      (spectralACProjection A hA ψ + spectralSCProjection A hA ψ)) = _
  rw [toLp_ofReal_add, h1, h2, h4]; exact hsum

/-- `P_ac + P_sc + P_pp = Id`. -/
theorem spectralACProjection_add_spectralSCProjection_add_spectralPPProjection
    (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    spectralACProjection A hA + spectralSCProjection A hA + spectralPPProjection A hA =
      ContinuousLinearMap.id 𝕜 H := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H; ext ψ; apply toLp_ofReal_inj; dsimp only
  obtain ⟨h1, h2, h3, _⟩ := toLp_ofReal_spectralProjections A hA ψ
  let P := (A.restrictScalars ℝ).complexifyL2.realSpectralPVM
    (isSelfAdjoint_complexifyL2_iff.2 (isSelfAdjoint_restrictScalars_iff.2 hA))
  have hsum := P.acProjection_apply_add_scProjection_apply_add_ppProjection_apply
    (WithLp.toLp 2 (TauCeti.Complexification.ofReal ψ))
  change WithLp.toLp 2 (TauCeti.Complexification.ofReal
      ((spectralACProjection A hA ψ + spectralSCProjection A hA ψ) +
        spectralPPProjection A hA ψ)) = _
  rw [toLp_ofReal_add, toLp_ofReal_add, h1, h2, h3, hsum]; rfl

/-- `ℋ_ac(A) ⊔ ℋ_sc(A) = ℋ_c(A)`. -/
theorem spectralACSubspace_sup_spectralSCSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    spectralACSubspace A hA ⊔ spectralSCSubspace A hA = spectralContinuousSubspace A hA := by
  have := (isClosed_spectralContinuousSubspace A hA).isComplete.completeSpace_coe
  have := (isClosed_spectralACSubspace A hA).isComplete.completeSpace_coe
  have := (isClosed_spectralSCSubspace A hA).isComplete.completeSpace_coe
  refine le_antisymm (sup_le (spectralACSubspace_le_spectralContinuousSubspace A hA) inf_le_left)
    fun ψ hψ ↦ ?_
  have hcont : spectralContProjection A hA ψ = ψ := Submodule.starProjection_eq_self_iff.2 hψ
  rw [← hcont, ← spectralACProjection_add_spectralSCProjection A hA, add_apply]
  exact Submodule.add_mem_sup (Submodule.starProjection_apply_mem _ ψ)
    (Submodule.starProjection_apply_mem _ ψ)

/-- `ℋ_ac(A) ⊔ ℋ_sc(A) ⊔ ℋ_pp(A) = ⊤`. -/
theorem sup_spectralSubspaces_eq_top (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    spectralACSubspace A hA ⊔ spectralSCSubspace A hA ⊔ spectralPurePointSubspace A hA = ⊤ := by
  have := (isClosed_spectralACSubspace A hA).isComplete.completeSpace_coe
  have := (isClosed_spectralSCSubspace A hA).isComplete.completeSpace_coe
  have := (isClosed_spectralPurePointSubspace A hA).isComplete.completeSpace_coe
  rw [eq_top_iff]; intro ψ _
  have hsum := DFunLike.congr_fun
    (spectralACProjection_add_spectralSCProjection_add_spectralPPProjection A hA) ψ
  rw [ContinuousLinearMap.id_apply] at hsum; rw [← hsum]
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup (Submodule.starProjection_apply_mem _ ψ)
      (Submodule.starProjection_apply_mem _ ψ))
    (Submodule.starProjection_apply_mem _ ψ)

/-- `ℋ_c(A)` and `ℋ_pp(A)` are complementary subspaces of `H`. -/
theorem isCompl_spectralContinuousSubspace_spectralPurePointSubspace (A : H →L[𝕜] H)
    (hA : IsSelfAdjoint A) :
    IsCompl (spectralContinuousSubspace A hA) (spectralPurePointSubspace A hA) := by
  have horth : (spectralContinuousSubspace A hA).IsOrtho (spectralPurePointSubspace A hA) := by
    rw [← spectralACSubspace_sup_spectralSCSubspace A hA]
    exact Submodule.isOrtho_sup_left.2
      ⟨isOrtho_spectralACSubspace_spectralPurePointSubspace A hA,
        isOrtho_spectralSCSubspace_spectralPurePointSubspace A hA⟩
  refine ⟨horth.disjoint, ?_⟩
  rw [codisjoint_iff, ← spectralACSubspace_sup_spectralSCSubspace A hA,
    sup_spectralSubspaces_eq_top A hA]

private lemma spectralDiagMeasure_apply_op_le (A : H →L[𝕜] H) (hA : IsSelfAdjoint A)
    {B : Set ℝ} (hB : MeasurableSet B) (ψ : H) :
    spectralDiagMeasure A hA (A ψ) B ≤ (‖A‖ₑ ^ 2) * spectralDiagMeasure A hA ψ B := by
  calc
    spectralDiagMeasure A hA (A ψ) B = ‖spectralProj A hA B hB (A ψ)‖ₑ ^ 2 :=
      (enorm_sq_spectralProj_apply A hA B hB (A ψ)).symm
    _ = ‖A (spectralProj A hA B hB ψ)‖ₑ ^ 2 := by
      have hc : spectralProj A hA B hB (A ψ) = A (spectralProj A hA B hB ψ) :=
        DFunLike.congr_fun (commute_spectralProj A hA B hB).eq ψ
      rw [hc]
    _ ≤ (‖A‖ₑ * ‖spectralProj A hA B hB ψ‖ₑ) ^ 2 := pow_le_pow_left' (A.le_opENorm _) 2
    _ = (‖A‖ₑ ^ 2) * spectralDiagMeasure A hA ψ B := by
      rw [mul_pow, enorm_sq_spectralProj_apply A hA B hB ψ]

/-- `ℋ_c(A)` reduces `A`. -/
theorem isReducing_spectralContinuousSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    (spectralContinuousSubspace A hA).IsReducing (A : Module.End 𝕜 H) := by
  refine (hA.isSymmetric.isReducing_iff_mem_invtSubmodule _).2 fun ψ hψ x ↦ ?_
  exact le_antisymm ((spectralDiagMeasure_apply_op_le A hA (measurableSet_singleton x) ψ).trans
    (by rw [(mem_spectralContinuousSubspace_iff A hA ψ).1 hψ x, mul_zero])) zero_le

/-- `ℋ_ac(A)` reduces `A`. -/
theorem isReducing_spectralACSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    (spectralACSubspace A hA).IsReducing (A : Module.End 𝕜 H) := by
  refine (hA.isSymmetric.isReducing_iff_mem_invtSubmodule _).2 fun ψ hψ ↦ ?_
  refine Measure.AbsolutelyContinuous.mk fun B hB hvol ↦ le_antisymm ?_ zero_le
  exact (spectralDiagMeasure_apply_op_le A hA hB ψ).trans (by rw [hψ hvol, mul_zero])

/-- `ℋ_sc(A)` reduces `A`. -/
theorem isReducing_spectralSCSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    (spectralSCSubspace A hA).IsReducing (A : Module.End 𝕜 H) := by
  refine (hA.isSymmetric.isReducing_iff_mem_invtSubmodule _).2 fun ψ hψ ↦ ?_
  refine ⟨fun x ↦ (isReducing_spectralContinuousSubspace A hA).mem_invtSubmodule hψ.1 x,
    ⟨hψ.2.nullSet, hψ.2.measurableSet_nullSet, le_antisymm ?_ zero_le, hψ.2.measure_compl_nullSet⟩⟩
  exact (spectralDiagMeasure_apply_op_le A hA hψ.2.measurableSet_nullSet ψ).trans
    (by rw [hψ.2.measure_nullSet, mul_zero])

/-- `ℋ_pp(A)` reduces `A`. -/
theorem isReducing_spectralPurePointSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    (spectralPurePointSubspace A hA).IsReducing (A : Module.End 𝕜 H) := by
  refine (hA.isSymmetric.isReducing_iff_mem_invtSubmodule _).2 fun ψ hψ ↦ ?_
  let D := Measure.positiveSingletons (spectralDiagMeasure A hA ψ)
  have hDc : D.Countable := Measure.countable_positiveSingletons _
  have h0 : spectralDiagMeasure A hA (A ψ) Dᶜ = 0 := le_antisymm
    ((spectralDiagMeasure_apply_op_le A hA hDc.measurableSet.compl ψ).trans
      (by rw [(mem_spectralPurePointSubspace_iff A hA ψ).1 hψ, mul_zero])) zero_le
  have hsub : (Measure.positiveSingletons (spectralDiagMeasure A hA (A ψ)))ᶜ ⊆
      Dᶜ ∪ (D \ Measure.positiveSingletons (spectralDiagMeasure A hA (A ψ))) :=
    fun x hx ↦ by by_cases hxD : x ∈ D <;> [exact Or.inr ⟨hxD, hx⟩; exact Or.inl hxD]
  refine measure_mono_null hsub (measure_union_null h0 ?_)
  have : Countable ↥(D \ Measure.positiveSingletons (spectralDiagMeasure A hA (A ψ))) :=
    (hDc.mono sdiff_subset).to_subtype
  rw [show D \ Measure.positiveSingletons (spectralDiagMeasure A hA (A ψ)) =
      ⋃ x : ↥(D \ Measure.positiveSingletons (spectralDiagMeasure A hA (A ψ))), {(x : ℝ)} by
    ext; simp]
  exact measure_iUnion_null fun x ↦ by simpa using x.2.2

/-- Restriction of `A` to `ℋ_c(A)`. -/
def continuousPartOp (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    spectralContinuousSubspace A hA →L[𝕜] spectralContinuousSubspace A hA :=
  A.restrict (isReducing_spectralContinuousSubspace A hA).mem_invtSubmodule

/-- Restriction of `A` to `ℋ_ac(A)`. -/
def acPartOp (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    spectralACSubspace A hA →L[𝕜] spectralACSubspace A hA :=
  A.restrict (isReducing_spectralACSubspace A hA).mem_invtSubmodule

/-- Restriction of `A` to `ℋ_sc(A)`. -/
def scPartOp (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    spectralSCSubspace A hA →L[𝕜] spectralSCSubspace A hA :=
  A.restrict (isReducing_spectralSCSubspace A hA).mem_invtSubmodule

/-- Restriction of `A` to `ℋ_pp(A)`. -/
def purePointPartOp (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    spectralPurePointSubspace A hA →L[𝕜] spectralPurePointSubspace A hA :=
  A.restrict (isReducing_spectralPurePointSubspace A hA).mem_invtSubmodule

/-- Unfolding formula for `continuousPartOp`. -/
theorem continuousPartOp_def (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    continuousPartOp A hA =
      A.restrict (isReducing_spectralContinuousSubspace A hA).mem_invtSubmodule := (rfl)

/-- Unfolding formula for `acPartOp`. -/
theorem acPartOp_def (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    acPartOp A hA = A.restrict (isReducing_spectralACSubspace A hA).mem_invtSubmodule := (rfl)

/-- Unfolding formula for `scPartOp`. -/
theorem scPartOp_def (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    scPartOp A hA = A.restrict (isReducing_spectralSCSubspace A hA).mem_invtSubmodule := (rfl)

/-- Unfolding formula for `purePointPartOp`. -/
theorem purePointPartOp_def (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    purePointPartOp A hA =
      A.restrict (isReducing_spectralPurePointSubspace A hA).mem_invtSubmodule := (rfl)

/-- `continuousPartOp A hA` is self-adjoint. -/
theorem isSelfAdjoint_continuousPartOp (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    have := (isClosed_spectralContinuousSubspace A hA).isComplete.completeSpace_coe
    IsSelfAdjoint (continuousPartOp A hA) :=
  have := (isClosed_spectralContinuousSubspace A hA).isComplete.completeSpace_coe
  isSelfAdjoint_restrict A hA (isReducing_spectralContinuousSubspace A hA).mem_invtSubmodule

/-- `acPartOp A hA` is self-adjoint. -/
theorem isSelfAdjoint_acPartOp (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    have := (isClosed_spectralACSubspace A hA).isComplete.completeSpace_coe
    IsSelfAdjoint (acPartOp A hA) :=
  have := (isClosed_spectralACSubspace A hA).isComplete.completeSpace_coe
  isSelfAdjoint_restrict A hA (isReducing_spectralACSubspace A hA).mem_invtSubmodule

/-- `scPartOp A hA` is self-adjoint. -/
theorem isSelfAdjoint_scPartOp (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    have := (isClosed_spectralSCSubspace A hA).isComplete.completeSpace_coe
    IsSelfAdjoint (scPartOp A hA) :=
  have := (isClosed_spectralSCSubspace A hA).isComplete.completeSpace_coe
  isSelfAdjoint_restrict A hA (isReducing_spectralSCSubspace A hA).mem_invtSubmodule

/-- `purePointPartOp A hA` is self-adjoint. -/
theorem isSelfAdjoint_purePointPartOp (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    have := (isClosed_spectralPurePointSubspace A hA).isComplete.completeSpace_coe
    IsSelfAdjoint (purePointPartOp A hA) :=
  have := (isClosed_spectralPurePointSubspace A hA).isComplete.completeSpace_coe
  isSelfAdjoint_restrict A hA (isReducing_spectralPurePointSubspace A hA).mem_invtSubmodule

/-- Every vector in `ℋ_ac(A)` has an absolutely continuous spectral measure for `acPartOp A hA`. -/
theorem acPartOp_diagMeasure_ac (A : H →L[𝕜] H) (hA : IsSelfAdjoint A)
    (ψ : spectralACSubspace A hA) :
    have := (isClosed_spectralACSubspace A hA).isComplete.completeSpace_coe
    spectralDiagMeasure (acPartOp A hA) (isSelfAdjoint_acPartOp A hA) ψ ≪ volume := by
  have := (isClosed_spectralACSubspace A hA).isComplete.completeSpace_coe
  have h : spectralDiagMeasure (acPartOp A hA) (isSelfAdjoint_acPartOp A hA) ψ =
      spectralDiagMeasure A hA (ψ : H) :=
    spectralDiagMeasure_restrict A hA (isReducing_spectralACSubspace A hA).mem_invtSubmodule ψ
  rw [h]; exact (mem_spectralACSubspace_iff A hA _).1 ψ.2

/-- Every vector in `ℋ_sc(A)` has a singular continuous spectral measure for `scPartOp A hA`. -/
theorem scPartOp_diagMeasure_sc (A : H →L[𝕜] H) (hA : IsSelfAdjoint A)
    (ψ : spectralSCSubspace A hA) :
    have := (isClosed_spectralSCSubspace A hA).isComplete.completeSpace_coe
    (∀ x : ℝ, spectralDiagMeasure (scPartOp A hA) (isSelfAdjoint_scPartOp A hA) ψ {x} = 0) ∧
      (spectralDiagMeasure (scPartOp A hA) (isSelfAdjoint_scPartOp A hA) ψ).MutuallySingular
        volume := by
  have := (isClosed_spectralSCSubspace A hA).isComplete.completeSpace_coe
  have h : spectralDiagMeasure (scPartOp A hA) (isSelfAdjoint_scPartOp A hA) ψ =
      spectralDiagMeasure A hA (ψ : H) :=
    spectralDiagMeasure_restrict A hA (isReducing_spectralSCSubspace A hA).mem_invtSubmodule ψ
  have hψ := (mem_spectralSCSubspace_iff A hA _).1 ψ.2
  exact ⟨fun x ↦ by rw [h]; exact hψ.1 x, by rw [h]; exact hψ.2⟩

/-- `ℋ_pp(A)` equals the closed linear span of all real eigenspaces of `A`. -/
theorem spectralPurePointSubspace_eq_topologicalClosure_iSup_eigenspace (A : H →L[𝕜] H)
    (hA : IsSelfAdjoint A) :
    spectralPurePointSubspace A hA =
      (⨆ μ : ℝ, Module.End.eigenspace (A : Module.End 𝕜 H) (μ : 𝕜)).topologicalClosure := by
  have horth : (⨆ μ : ℝ, Module.End.eigenspace (A : Module.End 𝕜 H) (μ : 𝕜))ᗮ =
      spectralContinuousSubspace A hA := by
    ext φ; rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf, mem_spectralContinuousSubspace_iff]
    refine forall_congr' fun μ ↦ ?_
    have heig : Module.End.eigenspace (A : Module.End 𝕜 H) (μ : 𝕜) =
        (spectralProj A hA {μ} (measurableSet_singleton μ)).range := by
      rw [← ker_sub_smul_eq_range_spectralProj_singleton A hA μ]; ext x; simp [sub_eq_zero]
    rw [heig, Submodule.mem_orthogonal]
    refine ⟨fun h ↦ ?_, fun h u ⟨ψ, hψ⟩ ↦ ?_⟩
    · have hself := h (spectralProj A hA {μ} (measurableSet_singleton μ) φ) ⟨φ, rfl⟩
      have h1 : ⟪spectralProj A hA {μ} (measurableSet_singleton μ) φ,
          spectralProj A hA {μ} (measurableSet_singleton μ) φ⟫_𝕜 = 0 := by
        calc
          ⟪spectralProj A hA {μ} (measurableSet_singleton μ) φ,
              spectralProj A hA {μ} (measurableSet_singleton μ) φ⟫_𝕜 =
              ⟪(spectralProj A hA {μ} (measurableSet_singleton μ) *
                spectralProj A hA {μ} (measurableSet_singleton μ)) φ, φ⟫_𝕜 :=
            ((isSelfAdjoint_spectralProj A hA {μ} (measurableSet_singleton μ)).isSymmetric _ _).symm
          _ = ⟪spectralProj A hA {μ} (measurableSet_singleton μ) φ, φ⟫_𝕜 := by
            rw [spectralProj_idem]
          _ = 0 := hself
      rw [inner_self_eq_zero] at h1
      rw [← MeasureTheory.measureReal_eq_zero_iff (measure_ne_top _ _),
        ← norm_spectralProj_apply_sq A hA {μ} (measurableSet_singleton μ) φ, h1, norm_zero, sq,
        mul_zero]
    · rw [← hψ, (isSelfAdjoint_spectralProj A hA {μ} (measurableSet_singleton μ)).isSymmetric ψ φ]
      have h0 : ‖spectralProj A hA {μ} (measurableSet_singleton μ) φ‖ ^ 2 = 0 := by
        rw [norm_spectralProj_apply_sq,
          (MeasureTheory.measureReal_eq_zero_iff (measure_ne_top _ _)).2 h]
      rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h0
      change ⟪ψ, spectralProj A hA {μ} (measurableSet_singleton μ) φ⟫_𝕜 = 0
      rw [h0, inner_zero_right]
  have hpp : spectralPurePointSubspace A hA = (spectralContinuousSubspace A hA)ᗮ := by
    have hcomp := isCompl_spectralContinuousSubspace_spectralPurePointSubspace A hA
    have horth' : (spectralContinuousSubspace A hA).IsOrtho (spectralPurePointSubspace A hA) := by
      rw [← spectralACSubspace_sup_spectralSCSubspace A hA]
      exact Submodule.isOrtho_sup_left.2
        ⟨isOrtho_spectralACSubspace_spectralPurePointSubspace A hA,
          isOrtho_spectralSCSubspace_spectralPurePointSubspace A hA⟩
    refine le_antisymm
      (fun x hx y hy ↦ (Submodule.isOrtho_iff_inner_eq.1 horth') y hy x hx)
      fun x hx ↦ ?_
    have hxsup : x ∈ spectralContinuousSubspace A hA ⊔ spectralPurePointSubspace A hA := by
      rw [hcomp.codisjoint.eq_top]; exact Submodule.mem_top
    obtain ⟨c, hc, p, hp, hcp⟩ := Submodule.mem_sup.1 hxsup
    have hc0 : c = 0 := by
      have hperp : ⟪c, x⟫_𝕜 = 0 := (Submodule.mem_orthogonal _ _).1 hx c hc
      have hxp : ⟪c, p⟫_𝕜 = 0 := (Submodule.isOrtho_iff_inner_eq.1 horth') c hc p hp
      rw [← hcp, inner_add_right, hxp, add_zero, inner_self_eq_zero] at hperp; exact hperp
    rw [← hcp, hc0, zero_add]; exact hp
  rw [hpp, ← horth, Submodule.orthogonal_orthogonal_eq_closure]

/-- Existence of a Hilbert basis of `ℋ_pp(A)` consisting of real-eigenvalue eigenvectors of `A`. -/
theorem exists_hilbertBasis_spectralPurePointSubspace (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    ∃ (s : Set (spectralPurePointSubspace A hA))
      (b : HilbertBasis s 𝕜 (spectralPurePointSubspace A hA)) (nu : s → ℝ),
      ⇑b = ((↑) : s → spectralPurePointSubspace A hA) ∧
        ∀ x : s, Module.End.HasEigenvector ((purePointPartOp A hA) : Module.End 𝕜 _)
          (nu x : 𝕜) (x : spectralPurePointSubspace A hA) := by
  have := (isClosed_spectralPurePointSubspace A hA).isComplete.completeSpace_coe
  have hsym := (isSelfAdjoint_purePointPartOp A hA).isSymmetric
  have hspan : (⨆ μ : 𝕜, Module.End.eigenspace
      ((purePointPartOp A hA : Module.End 𝕜 (spectralPurePointSubspace A hA))) μ)ᗮ = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; apply Subtype.ext
    have hx_orth : (x : H) ∈ (⨆ μ : ℝ, Module.End.eigenspace (A : Module.End 𝕜 H) (μ : 𝕜))ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro μ; rw [Submodule.mem_orthogonal]; intro v hv
      have hv_pp : v ∈ spectralPurePointSubspace A hA := by
        rw [spectralPurePointSubspace_eq_topologicalClosure_iSup_eigenspace]
        exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem μ hv)
      have hv_eig : (⟨v, hv_pp⟩ : spectralPurePointSubspace A hA) ∈
          Module.End.eigenspace
            ((purePointPartOp A hA : Module.End 𝕜 (spectralPurePointSubspace A hA))) (μ : 𝕜) := by
        rw [Module.End.mem_eigenspace_iff] at hv ⊢; exact Subtype.ext hv
      exact (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.mem_iSup_of_mem (μ : 𝕜) hv_eig)
    have hcont_mem : (x : H) ∈ spectralContinuousSubspace A hA := by
      have hpp_eq := spectralPurePointSubspace_eq_topologicalClosure_iSup_eigenspace A hA
      have h1 : (x : H) ∈ (spectralPurePointSubspace A hA)ᗮ :=
        (congrArg (fun W : Submodule 𝕜 H ↦ (x : H) ∈ Wᗮ) hpp_eq).mpr
          (by rw [Submodule.orthogonal_closure]; exact hx_orth)
      have hcomp := isCompl_spectralContinuousSubspace_spectralPurePointSubspace A hA
      have hxsup : (x : H) ∈ spectralContinuousSubspace A hA ⊔ spectralPurePointSubspace A hA := by
        rw [hcomp.codisjoint.eq_top]; exact Submodule.mem_top
      obtain ⟨c, hc, p, hp, hcp⟩ := Submodule.mem_sup.1 hxsup
      have hp0 : p = 0 := by
        have hperp : ⟪p, (x : H)⟫_𝕜 = 0 := (Submodule.mem_orthogonal _ _).1 h1 p hp
        have ho : (spectralContinuousSubspace A hA).IsOrtho (spectralPurePointSubspace A hA) := by
          rw [← spectralACSubspace_sup_spectralSCSubspace A hA]
          exact Submodule.isOrtho_sup_left.2
            ⟨isOrtho_spectralACSubspace_spectralPurePointSubspace A hA,
              isOrtho_spectralSCSubspace_spectralPurePointSubspace A hA⟩
        rw [← hcp, inner_add_right, Submodule.isOrtho_iff_inner_eq.1 ho.symm p hp c hc, zero_add,
          inner_self_eq_zero] at hperp
        exact hperp
      rw [← hcp, hp0, add_zero]; exact hc
    exact Submodule.disjoint_def.1
      (isCompl_spectralContinuousSubspace_spectralPurePointSubspace A hA).disjoint (x : H)
      hcont_mem x.2
  obtain ⟨s, b, nu, hb, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector_of_dense_eigenspaces (T := purePointPartOp A hA)
      hsym.orthogonalFamily_eigenspaces hspan
  refine ⟨s, b, fun x ↦ RCLike.re (nu x), hb, fun x ↦ ?_⟩
  have hreal : ((RCLike.re (nu x) : ℝ) : 𝕜) = nu x := by
    rw [← RCLike.conj_eq_iff_re]
    exact hsym.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector (hev x))
  simpa [hreal] using hev x

end LebesgueDecomposition

/-! ### Spectral parts and decompositions -/

section SpectralParts

section PointSpec

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The set of real eigenvalues of `A : H →L[𝕜] H`. -/
def realPointSpectrum (A : H →L[𝕜] H) : Set ℝ :=
  {r : ℝ | Module.End.HasEigenvalue (A : Module.End 𝕜 H) (r : 𝕜)}

/-- Unfolding formula for `realPointSpectrum A`. -/
theorem realPointSpectrum_def (A : H →L[𝕜] H) :
    realPointSpectrum A = {r : ℝ | Module.End.HasEigenvalue (A : Module.End 𝕜 H) (r : 𝕜)} :=
  (rfl)

/-- Membership characterization for `realPointSpectrum A`. -/
@[simp] theorem mem_realPointSpectrum_iff (A : H →L[𝕜] H) (r : ℝ) :
    r ∈ realPointSpectrum A ↔ Module.End.HasEigenvalue (A : Module.End 𝕜 H) (r : 𝕜) := (Iff.rfl)

end PointSpec

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The real spectrum of the pure-point restriction `purePointPartOp A hA`. -/
def purePointPartSpectrum (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) : Set ℝ :=
  let _ := InnerProductSpace.rclikeToReal 𝕜 (spectralPurePointSubspace A hA)
  spectrum ℝ ((purePointPartOp A hA).restrictScalars ℝ)

/-- The real spectrum of the continuous-subspace restriction `continuousPartOp A hA`. -/
def continuousPartSpectrum (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) : Set ℝ :=
  let _ := InnerProductSpace.rclikeToReal 𝕜 (spectralContinuousSubspace A hA)
  spectrum ℝ ((continuousPartOp A hA).restrictScalars ℝ)

/-- The real spectrum of the absolutely continuous restriction `acPartOp A hA`. -/
def acPartSpectrum (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) : Set ℝ :=
  let _ := InnerProductSpace.rclikeToReal 𝕜 (spectralACSubspace A hA)
  spectrum ℝ ((acPartOp A hA).restrictScalars ℝ)

/-- The real spectrum of the singular continuous restriction `scPartOp A hA`. -/
def scPartSpectrum (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) : Set ℝ :=
  let _ := InnerProductSpace.rclikeToReal 𝕜 (spectralSCSubspace A hA)
  spectrum ℝ ((scPartOp A hA).restrictScalars ℝ)

private lemma isUnit_restrictScalars_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] (B : E →L[𝕜] E) :
    IsUnit (B.restrictScalars ℝ) ↔ IsUnit B := by
  constructor
  · rintro ⟨u, hu⟩
    let g : E →L[ℝ] E := (u⁻¹ : (E →L[ℝ] E)ˣ).val
    have hBg (x : E) : B (g x) = x := by
      have := DFunLike.congr_fun (congrArg ContinuousLinearMap.toLinearMap (hu ▸ u.mul_inv)) x
      simpa [g] using this
    have hgB (x : E) : g (B x) = x := by
      have := DFunLike.congr_fun (congrArg ContinuousLinearMap.toLinearMap (hu ▸ u.inv_mul)) x
      simpa [g] using this
    let C : E →L[𝕜] E :=
      { toLinearMap :=
          { toFun := g
            map_add' := g.map_add
            map_smul' c x := by
              have h := congrArg g (show B (g (c • x)) = B (c • g x) by rw [hBg, map_smul, hBg])
              rw [hgB, hgB] at h; exact h }
        cont := g.continuous }
    refine ⟨⟨B, C, ?_, ?_⟩, rfl⟩ <;> ext x <;> [exact hBg x; exact hgB x]
  · rintro ⟨u, hu⟩
    refine ⟨⟨u.val.restrictScalars ℝ, (u⁻¹ : (E →L[𝕜] E)ˣ).val.restrictScalars ℝ, ?_, ?_⟩,
      by simp [hu]⟩ <;> ext x
    · exact congrArg (fun f : E →L[𝕜] E ↦ f x) u.mul_inv
    · exact congrArg (fun f : E →L[𝕜] E ↦ f x) u.inv_mul

private lemma commute_starProjection_of_invt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (B : E →L[𝕜] E) (hB : IsSelfAdjoint B)
    {W : Submodule 𝕜 E} [CompleteSpace W] (hBW : ∀ x ∈ W, B x ∈ W) :
    Commute W.starProjection B :=
  Submodule.isReducing_coe_iff_commute_starProjection.1
    ((hB.isSymmetric.isReducing_iff_mem_invtSubmodule _).2 hBW)

private lemma spectrum_restrictScalars_eq_union_of_isOrtho_sup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (T : E →L[𝕜] E) (hT : IsSelfAdjoint T)
    {U V : Submodule 𝕜 E} [CompleteSpace U] [CompleteSpace V] (horth : U.IsOrtho V)
    (hsup : U ⊔ V = ⊤) (hU : ∀ x ∈ U, T x ∈ U) (hV : ∀ x ∈ V, T x ∈ V) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 E
    let _ := InnerProductSpace.rclikeToReal 𝕜 U
    let _ := InnerProductSpace.rclikeToReal 𝕜 V
    spectrum ℝ (T.restrictScalars ℝ) =
      spectrum ℝ ((T.restrict hU).restrictScalars ℝ) ∪
        spectrum ℝ ((T.restrict hV).restrictScalars ℝ) := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 E
  let _ := InnerProductSpace.rclikeToReal 𝕜 U
  let _ := InnerProductSpace.rclikeToReal 𝕜 V
  refine Set.ext fun r ↦ ?_
  simp only [spectrum.mem_iff, Set.mem_union, ← not_and_or]; refine not_congr ?_
  let B := (r : 𝕜) • ContinuousLinearMap.id 𝕜 E - T
  have hBU : ∀ x ∈ U, B x ∈ U := fun x hx ↦ U.sub_mem (U.smul_mem _ hx) (hU x hx)
  have hBV : ∀ x ∈ V, B x ∈ V := fun x hx ↦ V.sub_mem (V.smul_mem _ hx) (hV x hx)
  have hsubE : algebraMap ℝ (E →L[ℝ] E) r - T.restrictScalars ℝ =
      B.restrictScalars ℝ := by ext; rfl
  have hsubU : algebraMap ℝ (U →L[ℝ] U) r - (T.restrict hU).restrictScalars ℝ =
      (B.restrict hBU).restrictScalars ℝ := by ext; rfl
  have hsubV : algebraMap ℝ (V →L[ℝ] V) r - (T.restrict hV).restrictScalars ℝ =
      (B.restrict hBV).restrictScalars ℝ := by ext; rfl
  rw [hsubE, hsubU, hsubV, isUnit_restrictScalars_iff B,
    isUnit_restrictScalars_iff (B.restrict hBU), isUnit_restrictScalars_iff (B.restrict hBV)]
  have hB : IsSelfAdjoint B := by
    rw [isSelfAdjoint_iff_isSymmetric]; intro u v
    have hTu := hT.isSymmetric u v
    simp only [ContinuousLinearMap.coe_coe] at hTu ⊢
    simp only [B, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, hTu]
  change IsUnit B ↔ IsUnit (B.restrict hBU) ∧ IsUnit (B.restrict hBV)
  constructor
  · rintro ⟨u, hu⟩
    let C := (u⁻¹ : (E →L[𝕜] E)ˣ).val
    have hinvW (W : Submodule 𝕜 E) [CompleteSpace W] (hBW : ∀ x ∈ W, B x ∈ W) :
        ∀ x ∈ W, C x ∈ W := by
      intro x hx
      have hcommC : Commute W.starProjection C := by
        rw [Commute, SemiconjBy]
        calc
          W.starProjection * C = C * B * (W.starProjection * C) := by
            rw [show C * B = 1 from by simp [C, ← hu], one_mul]
          _ = C * (B * W.starProjection) * C := by simp [mul_assoc]
          _ = C * (W.starProjection * B) * C := by
            rw [(commute_starProjection_of_invt B hB hBW).eq]
          _ = C * W.starProjection * (B * C) := by simp [mul_assoc]
          _ = C * W.starProjection := by
            rw [show B * C = 1 from by simp [C, ← hu], mul_one]
      have hc1 : W.starProjection (C x) = C (W.starProjection x) := by
        have h := DFunLike.congr_fun hcommC.eq x
        simpa [mul_apply_eq_comp] using h
      rw [Submodule.starProjection_eq_self_iff.2 hx] at hc1
      rw [← hc1]; exact Submodule.starProjection_apply_mem W (C x)
    refine ⟨⟨⟨B.restrict hBU, C.restrict (hinvW U hBU), ?_, ?_⟩, rfl⟩,
      ⟨⟨B.restrict hBV, C.restrict (hinvW V hBV), ?_, ?_⟩, rfl⟩⟩ <;> ext x
    · exact congrArg (fun f : E →L[𝕜] E ↦ f (x : E))
        (show B * C = 1 from by simp [C, ← hu])
    · exact congrArg (fun f : E →L[𝕜] E ↦ f (x : E))
        (show C * B = 1 from by simp [C, ← hu])
    · exact congrArg (fun f : E →L[𝕜] E ↦ f (x : E))
        (show B * C = 1 from by simp [C, ← hu])
    · exact congrArg (fun f : E →L[𝕜] E ↦ f (x : E))
        (show C * B = 1 from by simp [C, ← hu])
  · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    let C₁ := (u₁⁻¹ : (U →L[𝕜] U)ˣ).val
    let C₂ := (u₂⁻¹ : (V →L[𝕜] V)ˣ).val
    have hV_eq : V = Uᗮ := by
      refine le_antisymm
        (fun v hv ↦ (Submodule.mem_orthogonal _ _).2 fun u hu ↦
          (Submodule.isOrtho_iff_inner_eq.1 horth) u hu v hv)
        fun x hx ↦ ?_
      have hx_sup : x ∈ U ⊔ V := by rw [hsup]; exact Submodule.mem_top
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hx_sup
      have hu0 : u = 0 := by
        have h1 : ⟪u, x⟫_𝕜 = 0 := (Submodule.mem_orthogonal _ _).1 hx u hu
        rw [← huv, inner_add_right, (Submodule.isOrtho_iff_inner_eq.1 horth) u hu v hv, add_zero,
          inner_self_eq_zero] at h1
        exact h1
      rwa [← huv, hu0, zero_add]
    have hsum_p (x : E) : U.starProjection x + V.starProjection x = x := by
      have hpV : V.starProjection = Uᗮ.starProjection := by simp [hV_eq]
      rw [hpV, Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply,
        add_sub_cancel]
    let C : E →L[𝕜] E :=
      (U.subtypeL.comp (C₁.comp U.orthogonalProjectionOnto)) +
        (V.subtypeL.comp (C₂.comp V.orthogonalProjectionOnto))
    have hBC : B * C = 1 := by
      ext x; simp only [mul_apply_eq_comp, comp_apply, add_apply, Submodule.subtypeL_apply, C,
        map_add]
      have h1 : B (C₁ (U.orthogonalProjectionOnto x) : E) = U.starProjection x := by
        simpa only [mul_apply_eq_comp, comp_apply, coe_restrict_apply, one_apply_eq_self,
          Submodule.starProjection_apply] using
          congrArg (fun f : U →L[𝕜] U ↦ (f (U.orthogonalProjectionOnto x) : E))
            (show B.restrict hBU * C₁ = 1 from by simp [C₁, ← hu₁])
      have h2 : B (C₂ (V.orthogonalProjectionOnto x) : E) = V.starProjection x := by
        simpa only [mul_apply_eq_comp, comp_apply, coe_restrict_apply, one_apply_eq_self,
          Submodule.starProjection_apply] using
          congrArg (fun f : V →L[𝕜] V ↦ (f (V.orthogonalProjectionOnto x) : E))
            (show B.restrict hBV * C₂ = 1 from by simp [C₂, ← hu₂])
      rw [h1, h2]; exact hsum_p x
    have hCB : C * B = 1 := by
      ext x; simp only [mul_apply_eq_comp, comp_apply, add_apply, Submodule.subtypeL_apply, C]
      have hcommW (W : Submodule 𝕜 E) [CompleteSpace W] (hBW : ∀ y ∈ W, B y ∈ W) :
          W.orthogonalProjectionOnto (B x) = B.restrict hBW (W.orthogonalProjectionOnto x) := by
        apply Subtype.ext
        rw [← Submodule.starProjection_apply, coe_restrict_apply, ← Submodule.starProjection_apply]
        simpa only [mul_apply_eq_comp, comp_apply] using
          DFunLike.congr_fun (commute_starProjection_of_invt B hB hBW).eq x
      rw [hcommW U hBU, hcommW V hBV]
      have h1 : (C₁ (B.restrict hBU (U.orthogonalProjectionOnto x)) : E) = U.starProjection x := by
        simpa only [mul_apply_eq_comp, comp_apply, one_apply_eq_self,
          Submodule.starProjection_apply] using
          congrArg (fun f : U →L[𝕜] U ↦ (f (U.orthogonalProjectionOnto x) : E))
            (show C₁ * B.restrict hBU = 1 from by simp [C₁, ← hu₁])
      have h2 : (C₂ (B.restrict hBV (V.orthogonalProjectionOnto x)) : E) = V.starProjection x := by
        simpa only [mul_apply_eq_comp, comp_apply, one_apply_eq_self,
          Submodule.starProjection_apply] using
          congrArg (fun f : V →L[𝕜] V ↦ (f (V.orthogonalProjectionOnto x) : E))
            (show C₂ * B.restrict hBV = 1 from by simp [C₂, ← hu₂])
      rw [h1, h2]; exact hsum_p x
    exact ⟨⟨B, C, hBC, hCB⟩, rfl⟩

/-- `σ_cont(A) = σ_ac(A) ∪ σ_sc(A)`. -/
theorem continuousPartSpectrum_eq_ac_union_sc (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    continuousPartSpectrum A hA = acPartSpectrum A hA ∪ scPartSpectrum A hA := by
  have := (isClosed_spectralContinuousSubspace A hA).isComplete.completeSpace_coe
  have := (isClosed_spectralACSubspace A hA).isComplete.completeSpace_coe
  have := (isClosed_spectralSCSubspace A hA).isComplete.completeSpace_coe
  let _ := InnerProductSpace.rclikeToReal 𝕜 (spectralContinuousSubspace A hA)
  let _ := InnerProductSpace.rclikeToReal 𝕜 (spectralACSubspace A hA)
  let _ := InnerProductSpace.rclikeToReal 𝕜 (spectralSCSubspace A hA)
  let U := (spectralACSubspace A hA).comap (spectralContinuousSubspace A hA).subtypeL.toLinearMap
  let V := (spectralSCSubspace A hA).comap (spectralContinuousSubspace A hA).subtypeL.toLinearMap
  have : CompleteSpace U :=
    ((isClosed_spectralACSubspace A hA).preimage
      continuous_subtype_val).isComplete.completeSpace_coe
  have : CompleteSpace V :=
    ((isClosed_spectralSCSubspace A hA).preimage
      continuous_subtype_val).isComplete.completeSpace_coe
  let _ := InnerProductSpace.rclikeToReal 𝕜 U
  let _ := InnerProductSpace.rclikeToReal 𝕜 V
  have horth : U.IsOrtho V := by
    rw [Submodule.isOrtho_iff_inner_eq]; intro u hu v hv
    exact (Submodule.isOrtho_iff_inner_eq.1
      (isOrtho_spectralACSubspace_spectralSCSubspace A hA)) _ hu _ hv
  have hsup : U ⊔ V = ⊤ := by
    rw [eq_top_iff]; rintro ⟨ψ, hψ⟩ _
    have hmem : ψ ∈ spectralACSubspace A hA ⊔ spectralSCSubspace A hA := by
      rw [spectralACSubspace_sup_spectralSCSubspace A hA]; exact hψ
    obtain ⟨a, ha, s, hs, has⟩ := Submodule.mem_sup.1 hmem
    refine Submodule.mem_sup.2 ⟨⟨a, spectralACSubspace_le_spectralContinuousSubspace A hA ha⟩, ha,
      ⟨s, hs.1⟩, hs, Subtype.ext has⟩
  have hU_inv : ∀ x ∈ U, continuousPartOp A hA x ∈ U := fun x hx ↦
    (isReducing_spectralACSubspace A hA).mem_invtSubmodule hx
  have hV_inv : ∀ x ∈ V, continuousPartOp A hA x ∈ V := fun x hx ↦
    (isReducing_spectralSCSubspace A hA).mem_invtSubmodule hx
  have hsplit := spectrum_restrictScalars_eq_union_of_isOrtho_sup (continuousPartOp A hA)
    (isSelfAdjoint_continuousPartOp A hA) horth hsup hU_inv hV_inv
  let eU : U ≃L[ℝ] spectralACSubspace A hA :=
    { toLinearEquiv :=
        { toFun x := ⟨(x : spectralContinuousSubspace A hA).1, x.2⟩
          invFun y := ⟨⟨y.1, spectralACSubspace_le_spectralContinuousSubspace A hA y.2⟩, y.2⟩
          left_inv x := by ext; rfl
          right_inv y := by ext; rfl
          map_add' _ _ := rfl
          map_smul' _ _ := rfl } }
  let eV : V ≃L[ℝ] spectralSCSubspace A hA :=
    { toLinearEquiv :=
        { toFun x := ⟨(x : spectralContinuousSubspace A hA).1, x.2⟩
          invFun y := ⟨⟨y.1, y.2.1⟩, y.2⟩
          left_inv x := by ext; rfl
          right_inv y := by ext; rfl
          map_add' _ _ := rfl
          map_smul' _ _ := rfl } }
  have hspU : spectrum ℝ (((continuousPartOp A hA).restrict hU_inv).restrictScalars ℝ) =
      acPartSpectrum A hA := by
    let Φ := eU.conjContinuousAlgEquiv
    have hconj : Φ (((continuousPartOp A hA).restrict hU_inv).restrictScalars ℝ) =
        (acPartOp A hA).restrictScalars ℝ := by
      apply ContinuousLinearMap.ext; intro y; apply Subtype.ext; rfl
    rw [acPartSpectrum, ← hconj]; exact (AlgEquiv.spectrum_eq Φ _).symm
  have hspV : spectrum ℝ (((continuousPartOp A hA).restrict hV_inv).restrictScalars ℝ) =
      scPartSpectrum A hA := by
    let Φ := eV.conjContinuousAlgEquiv
    have hconj : Φ (((continuousPartOp A hA).restrict hV_inv).restrictScalars ℝ) =
        (scPartOp A hA).restrictScalars ℝ := by
      apply ContinuousLinearMap.ext; intro y; apply Subtype.ext; rfl
    rw [scPartSpectrum, ← hconj]; exact (AlgEquiv.spectrum_eq Φ _).symm
  rw [continuousPartSpectrum, hsplit, hspU, hspV]

/-- `σ_pp(A) = closure (realPointSpectrum A)`. -/
theorem purePointPartSpectrum_eq_closure_realPointSpectrum (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    purePointPartSpectrum A hA = closure (realPointSpectrum A) := by
  have := (isClosed_spectralPurePointSubspace A hA).isComplete.completeSpace_coe
  let _ := InnerProductSpace.rclikeToReal 𝕜 (spectralPurePointSubspace A hA)
  refine le_antisymm ?_ (closure_minimal ?_ (spectrum.isClosed _))
  · intro r hr; by_contra hrn
    obtain ⟨δ, hδ, hdist⟩ := Metric.isOpen_iff.1 (isClosed_closure.isOpen_compl) r hrn
    obtain ⟨s, b, nu, hb, hev⟩ := exists_hilbertBasis_spectralPurePointSubspace A hA
    let B : spectralPurePointSubspace A hA →L[𝕜] spectralPurePointSubspace A hA :=
      (r : 𝕜) • ContinuousLinearMap.id 𝕜 _ - purePointPartOp A hA
    have hpp_sa := isSelfAdjoint_purePointPartOp A hA
    have hB_sa : IsSelfAdjoint B := by
      rw [isSelfAdjoint_iff_isSymmetric]; intro u v
      change ⟪(r : 𝕜) • u - purePointPartOp A hA u, v⟫_𝕜 =
        ⟪u, (r : 𝕜) • v - purePointPartOp A hA v⟫_𝕜
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_ofReal]
      congr 1; exact hpp_sa.isSymmetric u v
    have hcoer : ∀ x : spectralPurePointSubspace A hA,
        ‖x‖ ^ 2 * (⟨δ ^ 2, sq_nonneg δ⟩ : NNReal) ≤ ‖⟪(B * B) x, x⟫_𝕜‖ := by
      intro x
      have hBB : ⟪(B * B) x, x⟫_𝕜 = ((‖B x‖ ^ 2 : ℝ) : 𝕜) := by
        change ⟪B (B x), x⟫_𝕜 = ((‖B x‖ ^ 2 : ℝ) : 𝕜)
        have hsymB := hB_sa.isSymmetric (B x) x
        simp only [ContinuousLinearMap.coe_coe] at hsymB
        rw [hsymB, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
      rw [hBB, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _), ← b.tsum_norm_sq_inner (B x),
        ← b.tsum_norm_sq_inner x, ← tsum_mul_right]
      refine Summable.tsum_le_tsum (fun i ↦ ?_) ((b.summable_norm_sq_inner x).mul_right _)
        (b.summable_norm_sq_inner (B x))
      have hBi : B (b i) = ((r - nu i : ℝ) : 𝕜) • b i := by
        have h1 : purePointPartOp A hA (b i) = (nu i : 𝕜) • b i := by
          simpa [hb] using Module.End.mem_eigenspace_iff.1 (hev i).1
        change (r : 𝕜) • b i - purePointPartOp A hA (b i) = ((r - nu i : ℝ) : 𝕜) • b i
        rw [h1, RCLike.ofReal_sub, sub_smul]
      have hinner : ⟪b i, B x⟫_𝕜 = ((r - nu i : ℝ) : 𝕜) * ⟪b i, x⟫_𝕜 := by
        have hsymB : ⟪B (b i), x⟫_𝕜 = ⟪b i, B x⟫_𝕜 := hB_sa.isSymmetric (b i) x
        rw [← hsymB, hBi, inner_smul_left, RCLike.conj_ofReal]
      rw [hinner, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
      have hnu_mem : nu i ∈ realPointSpectrum A := by
        have h1 : purePointPartOp A hA i = (nu i : 𝕜) • i :=
          Module.End.mem_eigenspace_iff.1 (hev i).1
        rw [purePointPartOp_def] at h1
        have h2 : A (i : H) = (nu i : 𝕜) • (i : H) := congrArg Subtype.val h1
        refine Module.End.hasEigenvalue_of_hasEigenvector (x := (i : H))
          ⟨Module.End.mem_eigenspace_iff.2 h2, fun h0 ↦ ?_⟩
        have hbi0 : b i = 0 := by rw [hb]; exact Subtype.ext h0
        have hnorm := b.orthonormal.1 i
        rw [hbi0, norm_zero] at hnorm; exact zero_ne_one hnorm
      have hδle : δ ≤ |r - nu i| := by
        by_contra hlt; push Not at hlt
        exact hdist (by simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hlt)
          (subset_closure hnu_mem)
      rw [mul_comm (‖⟪b i, x⟫_𝕜‖ ^ 2)]
      have hsq : δ ^ 2 ≤ (r - nu i) ^ 2 := by nlinarith [abs_nonneg (r - nu i), sq_abs (r - nu i)]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hcpos : (0 : NNReal) < ⟨δ ^ 2, sq_nonneg δ⟩ := sq_pos_of_pos hδ
    have hunitBB : IsUnit (B * B) := isUnit_of_forall_le_norm_inner_map (B * B) hcpos hcoer
    have hunitB : IsUnit B := ((Commute.refl B).isUnit_mul_iff.1 hunitBB).1
    have hunit_ℝ : IsUnit (algebraMap ℝ (spectralPurePointSubspace A hA →L[ℝ] _) r -
        (purePointPartOp A hA).restrictScalars ℝ) := by
      have heq : algebraMap ℝ (spectralPurePointSubspace A hA →L[ℝ] _) r -
          (purePointPartOp A hA).restrictScalars ℝ = B.restrictScalars ℝ := by ext; rfl
      rw [heq, isUnit_restrictScalars_iff B]; exact hunitB
    exact hr hunit_ℝ
  · intro r hr
    obtain ⟨v, hv⟩ := hr.exists_hasEigenvector
    have hv_pp : v ∈ spectralPurePointSubspace A hA := by
      rw [spectralPurePointSubspace_eq_topologicalClosure_iSup_eigenspace]
      exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem r hv.1)
    rw [purePointPartSpectrum, spectrum.mem_iff, isUnit_iff_bijective]
    intro hbij; apply hv.2
    have hker : (algebraMap ℝ (spectralPurePointSubspace A hA →L[ℝ]
        spectralPurePointSubspace A hA) r -
        (purePointPartOp A hA).restrictScalars ℝ) ⟨v, hv_pp⟩ = 0 := by
      apply Subtype.ext
      exact sub_eq_zero.2 (Module.End.mem_eigenspace_iff.1 hv.1).symm
    exact congrArg Subtype.val (hbij.1 (hker.trans (map_zero _).symm))

/-- Decomposition `spectrum ℝ (A.restrictScalars ℝ) = closure (realPointSpectrum A) ∪ σ_cont(A)`. -/
theorem spectrum_restrictScalars_eq_closure_realPointSpectrum_union_continuousPartSpectrum
    (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    spectrum ℝ (A.restrictScalars ℝ) =
      closure (realPointSpectrum A) ∪ continuousPartSpectrum A hA := by
  have := (isClosed_spectralContinuousSubspace A hA).isComplete.completeSpace_coe
  have := (isClosed_spectralPurePointSubspace A hA).isComplete.completeSpace_coe
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  let _ := InnerProductSpace.rclikeToReal 𝕜 (spectralContinuousSubspace A hA)
  let _ := InnerProductSpace.rclikeToReal 𝕜 (spectralPurePointSubspace A hA)
  dsimp only
  have hsplit := spectrum_restrictScalars_eq_union_of_isOrtho_sup A hA
    (by
      rw [← spectralACSubspace_sup_spectralSCSubspace A hA]
      exact Submodule.isOrtho_sup_left.2
        ⟨isOrtho_spectralACSubspace_spectralPurePointSubspace A hA,
          isOrtho_spectralSCSubspace_spectralPurePointSubspace A hA⟩)
    (isCompl_spectralContinuousSubspace_spectralPurePointSubspace A hA).codisjoint.eq_top
    (isReducing_spectralContinuousSubspace A hA).mem_invtSubmodule
    (isReducing_spectralPurePointSubspace A hA).mem_invtSubmodule
  change spectrum ℝ (A.restrictScalars ℝ) =
    continuousPartSpectrum A hA ∪ purePointPartSpectrum A hA at hsplit
  rw [hsplit, Set.union_comm, purePointPartSpectrum_eq_closure_realPointSpectrum A hA]

/-- Decomposition `spectrum ℝ A = closure (realPointSpectrum A) ∪ continuousPartSpectrum A hA`. -/
theorem spectrum_real_eq_closure_realPointSpectrum_union_continuousPartSpectrum
    [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] (A : H →L[𝕜] H)
    (hA : IsSelfAdjoint A) :
    spectrum ℝ A = closure (realPointSpectrum A) ∪ continuousPartSpectrum A hA := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 H
  rw [← A.spectrum_restrictScalars]
  exact spectrum_restrictScalars_eq_closure_realPointSpectrum_union_continuousPartSpectrum A hA

/-- `continuousPartSpectrum A hA = ∅` if and only if `ℋ_c(A) = ⊥`. -/
theorem continuousPartSpectrum_eq_empty_iff (A : H →L[𝕜] H) (hA : IsSelfAdjoint A) :
    continuousPartSpectrum A hA = ∅ ↔ spectralContinuousSubspace A hA = ⊥ := by
  have := (isClosed_spectralContinuousSubspace A hA).isComplete.completeSpace_coe
  let _ := InnerProductSpace.rclikeToReal 𝕜 (spectralContinuousSubspace A hA)
  let T_ℝ := (continuousPartOp A hA).restrictScalars ℝ
  have hT_ℝ : IsSelfAdjoint T_ℝ :=
    isSelfAdjoint_restrictScalars_iff.2 (isSelfAdjoint_continuousPartOp A hA)
  rw [continuousPartSpectrum, ← Submodule.subsingleton_iff_eq_bot]
  constructor
  · intro hemp; by_contra hnt
    have : Nontrivial (spectralContinuousSubspace A hA) := not_subsingleton_iff_nontrivial.1 hnt
    have : Nontrivial (WithLp 2 (TauCeti.Complexification (spectralContinuousSubspace A hA))) := by
      obtain ⟨x, y, hxy⟩ := exists_pair_ne (spectralContinuousSubspace A hA)
      refine ⟨⟨WithLp.toLp 2 (TauCeti.Complexification.ofReal x),
        WithLp.toLp 2 (TauCeti.Complexification.ofReal y), fun h ↦ hxy (toLp_ofReal_inj h)⟩⟩
    obtain ⟨w, hw⟩ := spectrum.nonempty T_ℝ.complexifyL2
    have hT_ℂ := isSelfAdjoint_complexifyL2_iff.2 hT_ℝ
    have hw_re : w.re ∈ spectrum ℝ T_ℝ := by
      rw [← spectrum_complexifyL2 hT_ℝ]; exact hT_ℂ.spectrumRestricts.apply_mem hw
    rw [hemp] at hw_re; exact hw_re
  · intro hsub; exact spectrum.of_subsingleton T_ℝ

end SpectralParts

end ContinuousLinearMap
