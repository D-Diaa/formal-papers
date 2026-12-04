module

public import PaperLib.Geometry.Complex.KahlerPotential
public import PaperLib.Geometry.Contact.Submanifold
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Complex.LeviForm
public import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic

import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Geometry.Manifold.Complex.Pseudoconvex.Strong

/-!
# Real $d^c$ Potentials, Kähler Moment Maps, and Contact Zero-Levels

Domain-agnostic complex differential geometry foundations for the real twisted exterior derivative
`d^c φ = dφ ∘ J_M`, its exact `(1,1)`-form `-dd^c φ = 2 i ∂ ∂bar φ`, pointwise identification with
the manifold Levi form, coadjoint-equivariant moment maps for holomorphic Lie group actions
preserving a smooth real potential, and contact structures induced on regular level sets of
strictly plurisubharmonic functions (including `[Nontrivial]` positive and negative witnesses on
`S³ ⊂ ℂ²`).

## Main declarations

- `TauCeti.realDC`, `TauCeti.realDC_def`, `TauCeti.realDC_apply`,
  `TauCeti.degreeOneEquiv_realDC_apply`, `TauCeti.realDC_const`, `TauCeti.realDC_mul`,
  `TauCeti.mpullback_realDC_mul_of_comp_eq_zero`, `TauCeti.mpullback_realDC`.
- `TauCeti.negRealDDBar`, `TauCeti.negRealDDBar_def`, `TauCeti.mextDerivₗ_realDC`,
  `TauCeti.neg_mextDerivₗ_realDC`, `TauCeti.isClosed_negRealDDBar`,
  `TauCeti.invariant_negRealDDBar`, `TauCeti.negRealDDBar_const`, `TauCeti.mpullback_negRealDDBar`.
- `TauCeti.negRealDDBar_eval₂_eq_four_im_manifoldLeviForm`,
  `TauCeti.negRealDDBar_eval₂_ofComplexManifold_eq_four_re_manifoldLeviForm`,
  `TauCeti.isKahler_negRealDDBar_iff`,
  `TauCeti.not_tames_mextDerivₗ_realDC_of_isManifoldStrictlyPlurisubharmonicAt`,
  `TauCeti.isOpen_setOf_isManifoldStrictlyPlurisubharmonicAt`.
- `TauCeti.kahlerPotentialMomentMap`, `TauCeti.kahlerPotentialMomentMap_def`,
  `TauCeti.kahlerPotentialMomentMap_apply`, `TauCeti.mpullback_smul_realDC`,
  `TauCeti.mpullback_smul_negRealDDBar`,
  `TauCeti.isEquivariantMomentMap_kahlerPotentialMomentMap`.
- `TauCeti.crTangentSubspace`, `TauCeti.crTangentSubspace_def`, `TauCeti.mem_crTangentSubspace`,
  `TauCeti.ofComplexManifold_mem_crTangentSubspace`, `TauCeti.crTangentSubspace_eq_inf_map`,
  `TauCeti.not_ker_mfderiv_le_kerDistribution_realDC`,
  `TauCeti.mpullback_realDC_apply_ne_zero_iff`, `TauCeti.isContactForm_mpullback_realDC`,
  `TauCeti.unitSphereThreePotential`, `TauCeti.isContactForm_mpullback_realDC_unitSphereThree`,
  `TauCeti.not_isContactForm_mpullback_realDC_zero_unitSphereThree`.
-/

public section

noncomputable section

open Bundle Manifold Metric Module Set
open scoped ContDiff InnerProductSpace Manifold TauCeti.ComplexManifold Topology

namespace TauCeti

/-! ### 1. Real $d^c$ and exact $(1,1)$-form $-dd^c \varphi$ -/

section RealDC

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SmoothAlmostComplexStructure

/-- The **real twisted exterior derivative** `d^c φ = -2 · realHalfDC E φ`, satisfying
`(d^c φ)_x(v) = dφ_x(J_M v)` pointwise, bundled as an `ℝ`-linear map from smooth real functions
on `M` to smooth real `1`-forms. -/
def realDC : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ 1 :=
  (-2 : ℝ) • realHalfDC E

/-- The **exact real `(1,1)`-form** `-dd^c φ = 2 · realIDelDelBar E φ = -d(d^c φ)`, bundled as
an `ℝ`-linear map from smooth real functions on `M` to smooth real `2`-forms. -/
def negRealDDBar : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ] SmoothTwoForm 𝓘(ℝ, E) M :=
  (2 : ℝ) • realIDelDelBar E

variable {E}

/-- Definitional formula for `TauCeti.realDC`. -/
theorem realDC_def (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    realDC E φ = (-2 : ℝ) • realHalfDC E φ :=
  (rfl)

/-- Definitional formula for `TauCeti.negRealDDBar`. -/
theorem negRealDDBar_def (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    negRealDDBar E φ = (2 : ℝ) • realIDelDelBar E φ :=
  (rfl)

/-- Pointwise evaluation of `realDC`: `(d^c φ)_x(v) = dφ_x(J_M v)`. -/
@[simp, grind =]
theorem realDC_apply (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    (realDC E φ).1 x ![v] = mvfderiv 𝓘(ℝ, E) φ x (ofComplexManifold E M x v) := by
  rw [realDC_def, SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    realHalfDC_apply, smul_eq_mul]
  ring

/-- Cotangent-section evaluation of `realDC`. -/
theorem degreeOneEquiv_realDC_apply (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    SmoothForm.degreeOneEquiv (realDC E φ) x v =
      mvfderiv 𝓘(ℝ, E) φ x (ofComplexManifold E M x v) := by
  rw [SmoothForm.degreeOneEquiv_apply_apply_vec, realDC_apply]

/-- The real twisted exterior derivative of any constant real function vanishes. -/
@[simp, grind =]
theorem realDC_const (c : ℝ) :
    realDC E (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = 0 := by
  rw [realDC_def, realHalfDC_const, smul_zero]

/-- Exterior derivative relation `d(d^c φ) = -(-dd^c φ)`. -/
theorem mextDerivₗ_realDC (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    mextDerivₗ 𝓘(ℝ, E) 1 (realDC E φ) = -negRealDDBar E φ := by
  rw [realDC_def, map_smul, negRealDDBar_def, realIDelDelBar_def, neg_smul]

/-- Negated exterior derivative relation `-d(d^c φ) = -dd^c φ`. -/
theorem neg_mextDerivₗ_realDC (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    -mextDerivₗ 𝓘(ℝ, E) 1 (realDC E φ) = negRealDDBar E φ := by
  rw [mextDerivₗ_realDC, _root_.neg_neg]

/-- For every smooth real function `φ`, `-dd^c φ` is `d`-closed. -/
theorem isClosed_negRealDDBar (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (negRealDDBar E φ).IsClosed := by
  rw [negRealDDBar_def]
  exact (isClosed_realIDelDelBar φ).smul 2

/-- For every smooth real function `φ`, `-dd^c φ` is `J_M`-invariant. -/
theorem invariant_negRealDDBar (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (negRealDDBar E φ).Invariant (ofComplexManifold E M) := by
  rw [negRealDDBar_def]
  exact (invariant_realIDelDelBar φ).smul 2

/-- The exact `(1,1)`-form `-dd^c` of any constant real function vanishes. -/
@[simp, grind =]
theorem negRealDDBar_const (c : ℝ) :
    negRealDDBar E (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = 0 := by
  rw [negRealDDBar_def, realIDelDelBar_const, smul_zero]

/-- **Leibniz rule for `realDC`**: `d^c(φ ψ) = φ d^c ψ + ψ d^c φ`. -/
theorem realDC_mul (φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    realDC E (φ * ψ) =
      SmoothForm.funSMulₗ φ (realDC E ψ) + SmoothForm.funSMulₗ ψ (realDC E φ) := by
  ext x v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, realDC_apply, ContMDiffMap.coe_mul,
    mvfderiv_mul ((φ.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
      ((ψ.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)]
  simp [SmoothForm.coe_funSMulₗ, realDC_apply]

/-- Along any smooth map `ι : N → M` into the zero-level `ψ⁻¹(0)`, pulling back `d^c(φ ψ)`
drops the `ψ d^c φ` term: `ι^*(d^c(φ ψ)) = (φ ∘ ι) · ι^*(d^c ψ)`. -/
theorem mpullback_realDC_mul_of_comp_eq_zero {EN HN N : Type*}
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
    {ι : N → M} (hι : ContMDiff IN 𝓘(ℝ, E) ∞ ι)
    (φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hψ : ∀ y : N, ψ (ι y) = 0) :
    SmoothForm.mpullback ι hι (realDC E (φ * ψ)) =
      SmoothForm.funSMulₗ (φ.comp ⟨ι, hι⟩) (SmoothForm.mpullback ι hι (realDC E ψ)) := by
  rw [realDC_mul, map_add]
  ext y v
  simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    SmoothForm.mpullback_apply, SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
    hψ y, zero_smul, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, add_zero]
  rfl

section HolomorphicPullback

variable {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]

/-- **Holomorphic pullback naturality of `realDC`**: `f^*(d^c φ) = d^c(φ ∘ f)` for any smooth
holomorphic map `f : M → N`. -/
theorem mpullback_realDC {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by simpa using hf.restrictScalars ℝ)
    (φ : C^∞⟮𝓘(ℝ, E'), N; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mpullback f hfR (realDC E' φ) = realDC E (φ.comp ⟨f, hfR⟩) := by
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.mdifferentiable (by simp))
  ext x v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  have hfun : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (![v 0] i)) =
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (v 0)] := by
    ext i; fin_cases i; rfl
  rw [hv, SmoothForm.mpullback_apply, hfun, realDC_apply, realDC_apply]
  have hcomm := (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute (v 0)
  rw [← hcomm]
  have hchain := mvfderiv_comp_apply x ((φ.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
    ((hfR.mdifferentiable (by simp)).mdifferentiableAt) (ofComplexManifold E M x (v 0))
  exact hchain.symm

/-- **Holomorphic pullback naturality of `negRealDDBar`**: `f^*(-dd^c φ) = -dd^c(φ ∘ f)` for any
smooth holomorphic map `f : M → N`. -/
theorem mpullback_negRealDDBar {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by simpa using hf.restrictScalars ℝ)
    (φ : C^∞⟮𝓘(ℝ, E'), N; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mpullback f hfR (negRealDDBar E' φ) = negRealDDBar E (φ.comp ⟨f, hfR⟩) := by
  rw [← neg_mextDerivₗ_realDC, ← neg_mextDerivₗ_realDC, map_neg, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_realDC hf hfR]

end HolomorphicPullback

/-! ### 2. Levi-form bridge and Kähler criterion -/

section LeviBridge

/-- Continuous linear map `L ↦ -(1/2) · ofSubsingleton (L ∘ (I • id))` computing the coordinate
expression of `realHalfDC E φ` without finite-dimensionality. -/
private def halfDCChartMap : (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
  (-(2⁻¹ : ℝ)) •
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ E E ℝ).flip (Complex.I • ContinuousLinearMap.id ℝ E)))

private theorem halfDCChartMap_apply (L : E →L[ℝ] ℝ) (y : Fin 1 → E) :
    halfDCChartMap L y = -(2⁻¹ : ℝ) * L (Complex.I • y 0) := by
  simp only [halfDCChartMap, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rfl

/-- Pointwise identity `(realIDelDelBar E φ).eval₂ x v w = 2 · Im (manifoldLeviForm E φ x v w)`
without assuming finite-dimensionality of `E`. -/
private theorem realIDelDelBar_eval₂_eq_two_im_manifoldLeviForm
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (realIDelDelBar E φ).eval₂ x v w = 2 * (manifoldLeviForm E φ x v w).im := by
  let u : E → ℝ := φ ∘ (chartAt E x).symm
  let z₀ : E := chartAt E x x
  have hu : ContDiffAt ℝ 2 u z₀ :=
    (φ.contMDiff.of_le (by simp) x).contDiffAt_comp_chartAt_symm
  have hin : RoughForm.inChartAt (realHalfDC E φ).1 x =ᶠ[𝓝 z₀]
      fun z ↦ halfDCChartMap (fderiv ℝ u z) := by
    have htarget : (chartAt E x).target ∈ 𝓝 z₀ :=
      (chartAt E x).open_target.mem_nhds (mem_chart_target E x)
    filter_upwards [htarget] with z hz
    ext y
    have hy : y = ![y 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hy, RoughForm.inChartAt_apply, halfDCChartMap_apply]
    simp only [Matrix.cons_val_zero]
    have hsymm_eq : ((extChartAt 𝓘(ℝ, E) x).symm : E → M) = (chartAt E x).symm := by
      funext p; simp [extChartAt]
    have hmf_eq : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (Set.range 𝓘(ℝ, E)) z =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z := by
      rw [hsymm_eq, modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
    let y0 : TangentSpace 𝓘(ℝ, E) z := y 0
    have hfun : (fun i : Fin 1 ↦
        mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (Set.range 𝓘(ℝ, E)) z
          (![y 0] i)) =
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z y0] := by
      ext i; fin_cases i
      exact congrArg (fun L : E →L[ℝ] E ↦ L (y 0)) hmf_eq
    rw [hfun, hsymm_eq, realHalfDC_apply]
    have hdiff_c : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x).symm z := by
      have h1 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (extChartAt 𝓘(ℂ, E) x).symm
          (extChartAt 𝓘(ℂ, E) x).target := contMDiffOn_extChartAt_symm x
      have hz' : z ∈ (extChartAt 𝓘(ℂ, E) x).target := by simpa [extChartAt] using hz
      exact (h1.contMDiffAt ((isOpen_extChartAt_target x).mem_nhds hz')).mdifferentiableAt (by simp)
    have hp := isPseudoholomorphicAt_ofComplexManifold_iff.mpr hdiff_c
    rw [← isPseudoholomorphicWithinAt_univ,
      isPseudoholomorphicWithinAt_iff_isComplexLinearMap] at hp
    obtain ⟨uL, huL, hJL⟩ := hp
    rw [hasMFDerivWithinAt_univ] at huL
    have hdiff_r : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z :=
      huL.mdifferentiableAt
    let Iy0 : TangentSpace 𝓘(ℝ, E) z := Complex.I • y 0
    have hI_comm :
        (ofComplexManifold E M) ((chartAt E x).symm z)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z y0) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z Iy0 := by
      rw [huL.mfderiv]
      have hJ := (isComplexLinearMap_iff_apply _ _ _).mp hJL y0
      rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hJ
      change uL ((ofComplexManifold E E) z y0) =
        (ofComplexManifold E M) ((chartAt E x).symm z) (uL y0) at hJ
      rw [← hJ]
      congr 1
      exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) z (y 0)
    rw [hI_comm]
    have hchain : mvfderiv 𝓘(ℝ, E) φ ((chartAt E x).symm z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z Iy0) =
        fderiv ℝ u z (Complex.I • y 0) := by
      have h1 := mfderiv_comp z (φ.contMDiff.mdifferentiableAt (by simp)) hdiff_r
      have h2 := congrArg (fun L : TangentSpace 𝓘(ℝ, E) z →L[ℝ]
            TangentSpace 𝓘(ℝ, ℝ) (φ ((chartAt E x).symm z)) ↦ L Iy0) h1
      rw [ContinuousLinearMap.comp_apply] at h2
      have h3 := congrArg (NormedSpace.fromTangentSpace (φ ((chartAt E x).symm z))) h2.symm
      rw [mvfderiv_apply_eq_mfderiv_apply]
      refine h3.trans ?_
      rw [mfderiv_eq_fderiv]
      simp only [u, Iy0]
      rfl
    rw [hchain]
  let vE : E := v
  let wE : E := w
  have hval : (realIDelDelBar E φ).eval₂ x v w =
      extDeriv (fun z : E ↦ halfDCChartMap (fderiv ℝ u z)) z₀ ![vE, wE] := by
    rw [SmoothBundleForm.eval₂_apply, coe_realIDelDelBar, ← mextDerivWithin_univ,
      mextDerivWithin_def]
    simp only [extChartAt_coe, preimage_univ, modelWithCornersSelf_coe, range_id,
      inter_univ, extDerivWithin_univ]
    exact congrArg (fun α : E [⋀^Fin 2]→L[ℝ] ℝ ↦ α ![vE, wE]) hin.extDeriv_eq
  rw [hval]
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) z₀ :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hder : HasFDerivAt (fun z ↦ halfDCChartMap (fderiv ℝ u z))
      (halfDCChartMap.comp (fderiv ℝ (fderiv ℝ u) z₀)) z₀ :=
    halfDCChartMap.hasFDerivAt.comp z₀ hfd.hasFDerivAt
  have heval_der (a : Fin 1 → E) :
      fderiv ℝ (fun z ↦ halfDCChartMap (fderiv ℝ u z) a) z₀ =
        (ContinuousAlternatingMap.apply ℝ E ℝ a).comp
          (halfDCChartMap.comp (fderiv ℝ (fderiv ℝ u) z₀)) :=
    ((ContinuousAlternatingMap.apply ℝ E ℝ a).hasFDerivAt.comp z₀ hder).fderiv
  rw [extDeriv_apply hder.differentiableAt]
  change ∑ i : Fin 2, (-1) ^ (i : ℕ) •
      fderiv ℝ (fun z ↦ halfDCChartMap (fderiv ℝ u z) (i.removeNth ![vE, wE])) z₀ (![vE, wE] i) =
    2 * (manifoldLeviForm E φ x vE wE).im
  rw [Fin.sum_univ_two]
  have hrm0 : Fin.removeNth (0 : Fin 2) ![vE, wE] = ![wE] := by
    ext i; fin_cases i; rfl
  have hrm1 : Fin.removeNth (1 : Fin 2) ![vE, wE] = ![vE] := by
    ext i; fin_cases i; rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, heval_der,
    ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hrm0, hrm1]
  rw [halfDCChartMap_apply, halfDCChartMap_apply]
  simp only [Matrix.cons_val_zero]
  have hsymm : fderiv ℝ (fderiv ℝ u) z₀ wE (Complex.I • vE) =
      fderiv ℝ (fderiv ℝ u) z₀ (Complex.I • vE) wE :=
    hu.isSymmSndFDerivAt (by norm_num) wE (Complex.I • vE)
  rw [hsymm, im_manifoldLeviForm_apply, fderiv_fderiv_comp_chartAt_symm,
    fderiv_fderiv_comp_chartAt_symm]
  ring

/-- **Levi-form bridge (imaginary part)**:
`(-dd^c φ)_x(v, w) = 4 · Im (manifoldLeviForm E φ x v w)`. -/
theorem negRealDDBar_eval₂_eq_four_im_manifoldLeviForm
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (negRealDDBar E φ).eval₂ x v w = 4 * (manifoldLeviForm E φ x v w).im := by
  rw [negRealDDBar_def, SmoothForm.eval₂_smul, smul_eq_mul,
    realIDelDelBar_eval₂_eq_two_im_manifoldLeviForm]
  ring

/-- **Levi-form bridge (real part)**:
`(-dd^c φ)_x(v, J_M w) = 4 · Re (manifoldLeviForm E φ x v w)`. -/
theorem negRealDDBar_eval₂_ofComplexManifold_eq_four_re_manifoldLeviForm
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (negRealDDBar E φ).eval₂ x v (ofComplexManifold E M x w) =
      4 * (manifoldLeviForm E φ x v w).re := by
  rw [negRealDDBar_eval₂_eq_four_im_manifoldLeviForm]
  let wE : E := w
  have hJw : (ofComplexManifold E M x w : E) = Complex.I • wE :=
    ofComplexManifold_apply (E := E) (M := M) x wE
  change 4 * (manifoldLeviForm E φ x v (ofComplexManifold E M x w : E)).im =
    4 * (manifoldLeviForm E φ x v wE).re
  rw [hJw, map_smul, smul_eq_mul, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]

/-- **Kähler criterion for exact potentials**: `-dd^c φ` is Kähler on `M` if and only if `φ` is
strictly plurisubharmonic at every point of `M`. -/
theorem isKahler_negRealDDBar_iff (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (negRealDDBar E φ).IsKahler E ↔ ∀ x : M, IsManifoldStrictlyPlurisubharmonicAt E φ x := by
  rw [SmoothTwoForm.isKahler_iff]
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨isClosed_negRealDDBar φ,
    ⟨invariant_negRealDDBar φ, SmoothTwoForm.tames_iff.mpr fun x v hv ↦ ?_⟩⟩⟩
  · rw [isManifoldStrictlyPlurisubharmonicAt_iff]
    intro v hv
    let vT : TangentSpace 𝓘(ℝ, E) x := v
    have htame := SmoothTwoForm.tames_iff.mp h.2.tames x vT hv
    rw [negRealDDBar_eval₂_ofComplexManifold_eq_four_re_manifoldLeviForm] at htame
    linarith
  · rw [negRealDDBar_eval₂_ofComplexManifold_eq_four_re_manifoldLeviForm]
    exact mul_pos (by norm_num) (isManifoldStrictlyPlurisubharmonicAt_iff.mp (h x) v hv)

/-- **Sign sharpness witness**: on a nontrivial complex model space, if `φ` is strictly
plurisubharmonic at a point `x`, then `d(d^c φ)` fails to tame `ofComplexManifold E M`. -/
theorem not_tames_mextDerivₗ_realDC_of_isManifoldStrictlyPlurisubharmonicAt [Nontrivial E]
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {x : M}
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ x) :
    ¬ SmoothTwoForm.Tames (mextDerivₗ 𝓘(ℝ, E) 1 (realDC E φ)) (ofComplexManifold E M) := by
  intro htame
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let vT : TangentSpace 𝓘(ℝ, E) x := v
  have hpos := SmoothTwoForm.tames_iff.mp htame x vT hv
  rw [mextDerivₗ_realDC, SmoothBundleForm.eval₂_neg,
    negRealDDBar_eval₂_ofComplexManifold_eq_four_re_manifoldLeviForm] at hpos
  have hlevi := isManifoldStrictlyPlurisubharmonicAt_iff.mp hφ v hv
  linarith

/-- On a finite-dimensional complex manifold, the locus where a smooth real function is strictly
plurisubharmonic is open. -/
theorem isOpen_setOf_isManifoldStrictlyPlurisubharmonicAt [FiniteDimensional ℂ E]
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsOpen {x : M | IsManifoldStrictlyPlurisubharmonicAt E f x} := by
  let _ : IsManifold 𝓘(ℝ, E) ∞ M :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)
  have hr : (2 : ℕ∞ω) ≤ ∞ := by simp
  obtain ⟨V, hV, htest⟩ :=
    exists_isOpen_chartIteratedFDeriv_mem_iff_isManifoldStronglyPseudoconvexAt
      (E := E) (M := M) hr 0
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  let z₀ : (extChartAt 𝓘(ℝ, E) x₀).target :=
    ⟨extChartAt 𝓘(ℝ, E) x₀ x₀, mem_extChartAt_target x₀⟩
  have hz₀V : ContMDiffMap.chartIteratedFDeriv f x₀ 2 hr z₀ ∈ V := by
    rw [htest f x₀ z₀, (extChartAt 𝓘(ℝ, E) x₀).left_inv (mem_extChartAt_source x₀),
      isManifoldStronglyPseudoconvexAt_zero_iff]
    exact hx₀
  obtain ⟨U, hUopen, hpre⟩ := isOpen_induced_iff.mp
    (hV.preimage (ContMDiffMap.chartIteratedFDeriv f x₀ 2 hr).continuous)
  have hz₀U : extChartAt 𝓘(ℝ, E) x₀ x₀ ∈ U := by
    have hz : z₀ ∈ (ContMDiffMap.chartIteratedFDeriv f x₀ 2 hr) ⁻¹' V := hz₀V
    rwa [← hpre] at hz
  filter_upwards [Filter.inter_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀)
      ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) x₀).preimage_mem_nhds (hUopen.mem_nhds hz₀U))]
    with y hy
  let zy : (extChartAt 𝓘(ℝ, E) x₀).target :=
    ⟨extChartAt 𝓘(ℝ, E) x₀ y, (extChartAt 𝓘(ℝ, E) x₀).map_source hy.1⟩
  have hzyV : ContMDiffMap.chartIteratedFDeriv f x₀ 2 hr zy ∈ V := by
    have hzy : zy ∈ Subtype.val ⁻¹' U := hy.2
    rwa [hpre] at hzy
  have hsp := (htest f x₀ zy).mp hzyV
  rwa [(extChartAt 𝓘(ℝ, E) x₀).left_inv hy.1, isManifoldStronglyPseudoconvexAt_zero_iff] at hsp

end LeviBridge

end RealDC

/-! ### 3. Coadjoint-equivariant moment map for an invariant Kähler potential -/

section ActionPullback

variable {E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [Group G] [MulAction G M]

/-- If `g : G` acts holomorphically on `M` and preserves `φ`, then `g` preserves `d^c φ`. -/
theorem mpullback_smul_realDC {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {g : G}
    (hhol : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x : M ↦ g • x))
    (hholR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : M ↦ g • x) := by
      simpa using hhol.restrictScalars ℝ)
    (hφ : ∀ x : M, φ (g • x) = φ x) :
    SmoothForm.mpullback (fun x : M ↦ g • x) hholR (realDC E φ) = realDC E φ := by
  rw [mpullback_realDC hhol hholR φ]
  congr 1
  ext x
  exact hφ x

/-- If `g : G` acts holomorphically on `M` and preserves `φ`, then `g` preserves `-dd^c φ`. -/
theorem mpullback_smul_negRealDDBar {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {g : G}
    (hhol : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x : M ↦ g • x))
    (hholR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : M ↦ g • x) := by
      simpa using hhol.restrictScalars ℝ)
    (hφ : ∀ x : M, φ (g • x) = φ x) :
    SmoothForm.mpullback (fun x : M ↦ g • x) hholR (negRealDDBar E φ) = negRealDDBar E φ := by
  rw [mpullback_negRealDDBar hhol hholR φ]
  congr 1
  ext x
  exact hφ x

end ActionPullback

section MomentMap

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ EG HG) (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [MulAction G M]

/-- The **Kähler potential moment map** `μ_φ : M → 𝔤*` associated to a smooth real potential `φ`
on a complex manifold `M` with a `G`-action, defined pointwise by
`⟨μ_φ(x), ξ⟩ = (d^c φ)_x(ξ_M(x))`. -/
def kahlerPotentialMomentMap (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    Module.Dual ℝ (GroupLieAlgebra IG G) where
  toFun ξ := (realDC E φ).1 x ![fundamentalVectorField 𝓘(ℝ, E) ξ x]
  map_add' ξ η := by
    rw [fundamentalVectorField_add, Pi.add_apply, ← SmoothForm.degreeOneEquiv_coe_apply,
      ← SmoothForm.degreeOneEquiv_coe_apply, ← SmoothForm.degreeOneEquiv_coe_apply, map_add]
  map_smul' c ξ := by
    rw [fundamentalVectorField_smul, Pi.smul_apply, ← SmoothForm.degreeOneEquiv_coe_apply,
      ← SmoothForm.degreeOneEquiv_coe_apply, map_smul, RingHom.id_apply]

/-- Definitional formula for `TauCeti.kahlerPotentialMomentMap`. -/
theorem kahlerPotentialMomentMap_def (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    ⇑(kahlerPotentialMomentMap E IG G φ x) =
      fun ξ ↦ (realDC E φ).1 x ![fundamentalVectorField 𝓘(ℝ, E) ξ x] :=
  (rfl)

/-- Pointwise evaluation of `TauCeti.kahlerPotentialMomentMap`. -/
@[simp, grind =]
theorem kahlerPotentialMomentMap_apply (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M)
    (ξ : GroupLieAlgebra IG G) :
    kahlerPotentialMomentMap E IG G φ x ξ =
      (realDC E φ).1 x ![fundamentalVectorField 𝓘(ℝ, E) ξ x] :=
  (rfl)

variable {E IG G}

section SmoothAction

variable [LieGroup IG ∞ G] [ContMDiffSMul IG 𝓘(ℝ, E) ∞ G M]

/-- Smoothness of each component `x ↦ ⟨μ_φ(x), ξ⟩` of the Kähler potential moment map. -/
private theorem contMDiff_kahlerPotentialMomentMap_apply (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (ξ : GroupLieAlgebra IG G) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ fun x : M ↦ kahlerPotentialMomentMap E IG G φ x ξ := by
  have h := ContMDiff.clm_bundle_apply (E₂ := Trivial M ℝ)
    (SmoothForm.degreeOneEquiv (realDC E φ)).contMDiff
    (contMDiff_fundamentalVectorField (I := IG) (I' := 𝓘(ℝ, E)) (m := ∞) (n := ∞) (by simp) ξ)
  refine fun x ↦ (contMDiffAt_totalSpace_iff.1 (h x)).2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [Trivial.eq_trivialization _ ℝ, Trivial.trivialization_apply,
    SmoothForm.degreeOneEquiv_apply_apply, ← Matrix.vec_single_eq_const,
    kahlerPotentialMomentMap_apply]

/-- Coadjoint equivariance `μ_φ(g • x) = Ad*_g (μ_φ(x))` under holomorphic `φ`-preserving
actions. -/
private theorem kahlerPotentialMomentMap_smul {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hhol : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x : M ↦ g • x))
    (hφ : ∀ (g : G) (x : M), φ (g • x) = φ x) (g : G) (x : M) :
    kahlerPotentialMomentMap E IG G φ (g • x) =
      Lie.coadjointRepresentation ℝ IG G g (kahlerPotentialMomentMap E IG G φ x) := by
  ext ξ
  rw [kahlerPotentialMomentMap_apply, Lie.coadjointRepresentation_apply,
    kahlerPotentialMomentMap_apply]
  have hholR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y : M ↦ g⁻¹ • y) := by
    simpa using (hhol g⁻¹).restrictScalars ℝ
  have hinv : SmoothForm.mpullback (fun y : M ↦ g⁻¹ • y) hholR (realDC E φ) = realDC E φ :=
    mpullback_smul_realDC (hhol g⁻¹) hholR (hφ g⁻¹)
  have hpt := congrArg
    (fun α : SmoothForm 𝓘(ℝ, E) M ℝ 1 ↦ α.1 (g • x) ![fundamentalVectorField 𝓘(ℝ, E) ξ (g • x)])
    hinv.symm
  have hfun : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : M ↦ g⁻¹ • y) (g • x)
      (![fundamentalVectorField 𝓘(ℝ, E) ξ (g • x)] i)) =
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : M ↦ g⁻¹ • y) (g • x)
        (fundamentalVectorField 𝓘(ℝ, E) ξ (g • x))] := by
    ext i; fin_cases i; rfl
  rw [SmoothForm.mpullback_apply, hfun] at hpt
  rw [hpt, mfderiv_smul_fundamentalVectorField (I := IG) (I' := 𝓘(ℝ, E)) g⁻¹ ξ (g • x),
    inv_smul_smul]

section Equivariant

variable [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G]
  [FiniteDimensional ℝ E] [T2Space M]

local instance lieGroupMinSmoothness : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (I := IG) (G := G) (m := minSmoothness ℝ 3) (n := ∞) (by simp)

/-- **Coadjoint-equivariant moment map for an invariant Kähler potential.** If a Hausdorff Lie
group `G` without boundary (modelled on a complete space) acts smoothly and holomorphically on a
finite-dimensional Hausdorff complex manifold `M` while preserving a smooth real function `φ`,
then `kahlerPotentialMomentMap E IG G φ` is a coadjoint-equivariant moment map for
`negRealDDBar E φ`. -/
theorem isEquivariantMomentMap_kahlerPotentialMomentMap {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hhol : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x : M ↦ g • x))
    (hφ : ∀ (g : G) (x : M), φ (g • x) = φ x) :
    (negRealDDBar E φ).IsEquivariantMomentMap (kahlerPotentialMomentMap E IG G φ) where
  contMDiff := contMDiff_kahlerPotentialMomentMap_apply φ
  isHamiltonianVectorField ξ := by
    set X := fundamentalVectorField 𝓘(ℝ, E) (I := IG) (G := G) (M := M) ξ
    have hX : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
        fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M) :=
      (contMDiff_fundamentalVectorField (I := IG) (I' := 𝓘(ℝ, E)) (m := 1) (n := ∞)
        (by simp) ξ).mdifferentiable one_ne_zero
    have hinv : ∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
        (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := 𝓘(ℝ, E)) g) (realDC E φ) =
        realDC E φ := fun g ↦ mpullback_smul_realDC (hhol g) _ (hφ g)
    have hlie : mlieDerivForm X (realDC E φ).1 = 0 :=
      mlieDerivForm_fundamentalVectorField_eq_zero hinv ξ
    have hcartan := SmoothForm.mlieDerivForm_eq_interior_mextDeriv_add hX (φ := realDC E φ)
    rw [hlie, eq_comm, add_eq_zero_iff_eq_neg'] at hcartan
    have hμ : RoughForm.interior X (realDC E φ).1 =
        RoughForm.ofFunction _ fun y ↦ kahlerPotentialMomentMap E IG G φ y ξ := by
      funext y
      ext v
      rw [RoughForm.interior_apply, Subsingleton.elim v ![], RoughForm.ofFunction_apply,
        kahlerPotentialMomentMap_apply]
    have hneg : (negRealDDBar E φ).1 = -mextDeriv (realDC E φ).1 := by
      have h1 := congrArg Subtype.val (neg_mextDerivₗ_realDC φ)
      simpa only [Submodule.coe_neg, mextDerivₗ_apply] using h1.symm
    rw [SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq,
      InfinitesimalAction.fundamental_apply, ← hμ, hcartan, hneg]
    funext y
    ext v
    simp [RoughForm.interior_apply, X]
  apply_smul := kahlerPotentialMomentMap_smul hhol hφ

end Equivariant

end SmoothAction

end MomentMap

/-! ### 4. CR hyperplane and contact zero-levels of strictly plurisubharmonic functions -/

section PseudoconvexContact

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SmoothAlmostComplexStructure

/-- The **CR tangent subspace** (maximal `J_M`-invariant subspace of `ker dφ_x`) of a smooth real
function `φ` at `x : M`: `ker dφ_x ⊓ ker (d^c φ)_x`. -/
def crTangentSubspace (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  LinearMap.ker (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x).toLinearMap ⊓ (realDC E φ).kerDistribution x

variable {E}

/-- Definitional formula for `TauCeti.crTangentSubspace`. -/
theorem crTangentSubspace_def (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    crTangentSubspace E φ x =
      LinearMap.ker (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x).toLinearMap ⊓ (realDC E φ).kerDistribution x :=
  (rfl)

/-- Elementwise membership criterion for `TauCeti.crTangentSubspace`. -/
@[simp, grind =]
theorem mem_crTangentSubspace {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {x : M}
    {v : TangentSpace 𝓘(ℝ, E) x} :
    v ∈ crTangentSubspace E φ x ↔
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x v = 0 ∧
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x (ofComplexManifold E M x v) = 0 := by
  simp only [crTangentSubspace_def, Submodule.mem_inf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, SmoothForm.mem_kerDistribution, realDC_apply,
    mvfderiv_apply_eq_mfderiv_apply]
  rfl

/-- The CR tangent subspace is invariant under the canonical almost complex structure `J_M`. -/
theorem ofComplexManifold_mem_crTangentSubspace {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {x : M}
    {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ∈ crTangentSubspace E φ x) :
    ofComplexManifold E M x v ∈ crTangentSubspace E φ x := by
  rw [mem_crTangentSubspace] at hv ⊢
  refine ⟨hv.2, ?_⟩
  rw [(ofComplexManifold E M).apply_apply x v, map_neg, hv.1, neg_zero]

/-- Characterization of `crTangentSubspace` as `ker dφ_x ⊓ J_M(ker dφ_x)`. -/
theorem crTangentSubspace_eq_inf_map (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    crTangentSubspace E φ x =
      LinearMap.ker (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x).toLinearMap ⊓
        (LinearMap.ker (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x).toLinearMap).map
          ((ofComplexManifold E M).toEndomorphism x).toLinearMap := by
  ext v
  simp only [mem_crTangentSubspace, Submodule.mem_inf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, Submodule.mem_map]
  refine and_congr_right fun _ ↦ ⟨fun hv ↦ ⟨-(ofComplexManifold E M x v), ?_, ?_⟩, ?_⟩
  · rw [map_neg, hv, neg_zero]
  · rw [map_neg]
    change -(ofComplexManifold E M x (ofComplexManifold E M x v)) = v
    rw [(ofComplexManifold E M).apply_apply x v, _root_.neg_neg]
  · rintro ⟨w, hw, rfl⟩
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x (ofComplexManifold E M x (ofComplexManifold E M x w)) = 0
    rw [(ofComplexManifold E M).apply_apply x w, map_neg, hw, neg_zero]

/-- **Dimension-free transversality of `ker dφ` and `ker d^c φ`**: whenever `dφ_x ≠ 0`,
`ker dφ_x` is not contained in `ker (d^c φ)_x`. -/
theorem not_ker_mfderiv_le_kerDistribution_realDC {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {x : M}
    (hφ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x ≠ 0) :
    ¬ LinearMap.ker (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x).toLinearMap ≤ (realDC E φ).kerDistribution x := by
  intro hle
  have hmvf : mvfderiv 𝓘(ℝ, E) φ x ≠ 0 := fun h0 ↦ hφ (mvfderiv_eq_zero_iff.mp h0)
  have hex : ∃ u : TangentSpace 𝓘(ℝ, E) x, mvfderiv 𝓘(ℝ, E) φ x u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hmvf (ContinuousLinearMap.ext hall)
  obtain ⟨u, hu⟩ := hex
  set a : ℝ := mvfderiv 𝓘(ℝ, E) φ x u
  set b : ℝ := mvfderiv 𝓘(ℝ, E) φ x (ofComplexManifold E M x u)
  let v : TangentSpace 𝓘(ℝ, E) x := b • u - a • ofComplexManifold E M x u
  have hv_ker : v ∈ LinearMap.ker (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    apply (NormedSpace.fromTangentSpace (φ x)).injective
    change mvfderiv 𝓘(ℝ, E) φ x v = 0
    simp only [v, map_sub, map_smul, smul_eq_mul, a, b]
    ring
  have hv_dc : (realDC E φ).1 x ![v] = 0 :=
    SmoothForm.mem_kerDistribution.mp (hle hv_ker)
  rw [realDC_apply] at hv_dc
  have hJv : ofComplexManifold E M x v = b • ofComplexManifold E M x u + a • u := by
    simp only [v, map_sub, map_smul, (ofComplexManifold E M).apply_apply x u, smul_neg,
      sub_neg_eq_add]
  rw [hJv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hv_dc
  have hpos : 0 < b * b + a * a :=
    add_pos_of_nonneg_of_pos (mul_self_nonneg b) (mul_self_pos.mpr hu)
  linarith

section Hypersurface

variable {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]

/-- At any point `s : S` where `im(dι_s) = ker(dφ_(ι s))`, the pulled-back one-form `ι^*(d^c φ)`
is nonzero at `s` if and only if `dφ_(ι s) ≠ 0`. -/
theorem mpullback_realDC_apply_ne_zero_iff {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    {ι : S → M} (hι : ContMDiff IS 𝓘(ℝ, E) ∞ ι) {s : S}
    (hrange : LinearMap.range (mfderiv IS 𝓘(ℝ, E) ι s).toLinearMap =
      LinearMap.ker (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ (ι s)).toLinearMap) :
    (SmoothForm.mpullback ι hι (realDC E φ)).1 s ≠ 0 ↔
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ (ι s) ≠ 0 := by
  constructor
  · intro hne hzero
    refine hne ?_
    ext v
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    have hfun : (fun i : Fin 1 ↦ mfderiv IS 𝓘(ℝ, E) ι s (![v 0] i)) =
        ![mfderiv IS 𝓘(ℝ, E) ι s (v 0)] := by
      ext i; fin_cases i; rfl
    rw [hv, SmoothForm.mpullback_apply, hfun, realDC_apply]
    have hmvf : mvfderiv 𝓘(ℝ, E) φ (ι s) = 0 := mvfderiv_eq_zero_iff.mpr hzero
    simp [hmvf]
  · intro hne hzero
    refine not_ker_mfderiv_le_kerDistribution_realDC hne ?_
    rw [← hrange]
    rintro _ ⟨u, rfl⟩
    rw [SmoothForm.mem_kerDistribution]
    have hpt := congrArg (fun A : TangentSpace IS s [⋀^Fin 1]→L[ℝ] ℝ ↦ A ![u]) hzero
    have hfun : (fun i : Fin 1 ↦ mfderiv IS 𝓘(ℝ, E) ι s (![u] i)) =
        ![mfderiv IS 𝓘(ℝ, E) ι s u] := by
      ext i; fin_cases i; rfl
    rw [SmoothForm.mpullback_apply, hfun] at hpt
    exact hpt

/-- **Contact zero-levels of strictly plurisubharmonic functions.** Let `ι : S → M` be a smooth
immersion whose tangent image at every `s : S` is `ker dφ_(ι s)`, where `dφ_(ι s) ≠ 0` and `φ` is
strictly plurisubharmonic at `ι s`. Then `ι^*(d^c φ)` is a contact form on `S`. -/
theorem isContactForm_mpullback_realDC {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    {ι : S → M} (hι : ContMDiff IS 𝓘(ℝ, E) ∞ ι)
    (hinj : ∀ s, Function.Injective (mfderiv IS 𝓘(ℝ, E) ι s))
    (hrange : ∀ s, LinearMap.range (mfderiv IS 𝓘(ℝ, E) ι s).toLinearMap =
      LinearMap.ker (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ (ι s)).toLinearMap)
    (hne : ∀ s, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ (ι s) ≠ 0)
    (hpsh : ∀ s, IsManifoldStrictlyPlurisubharmonicAt E φ (ι s)) :
    (SmoothForm.mpullback ι hι (realDC E φ)).IsContactForm := by
  rw [SmoothForm.isContactForm_mpullback_iff_of_injective_mfderiv hι hinj]
  intro s
  rw [hrange s]
  refine ⟨not_ker_mfderiv_le_kerDistribution_realDC (hne s), ?_⟩
  rw [← crTangentSubspace_def]
  have hrefl : (((mextDerivₗ 𝓘(ℝ, E) 1 (realDC E φ)).bilinFormAt (ι s)).restrict
      (crTangentSubspace E φ (ι s))).IsRefl :=
    fun u w huw ↦ (SmoothForm.isAlt_bilinFormAt (mextDerivₗ 𝓘(ℝ, E) 1 (realDC E φ)) (ι s)).isRefl
      u.1 w.1 huw
  rw [LinearMap.BilinForm.Nondegenerate, LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl]
  rintro ⟨v, hv⟩ hrad
  apply Subtype.ext
  by_contra hv0
  have hvE : (v : E) ≠ 0 := hv0
  have hJv_mem : ofComplexManifold E M (ι s) v ∈ crTangentSubspace E φ (ι s) :=
    ofComplexManifold_mem_crTangentSubspace hv
  have hzero := hrad ⟨ofComplexManifold E M (ι s) v, hJv_mem⟩
  rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    SmoothForm.bilinFormAt_apply, mextDerivₗ_realDC, SmoothBundleForm.eval₂_neg,
    negRealDDBar_eval₂_ofComplexManifold_eq_four_re_manifoldLeviForm] at hzero
  have hpos := isManifoldStrictlyPlurisubharmonicAt_iff.mp (hpsh s) v hvE
  linarith

end Hypersurface

end PseudoconvexContact

/-! ### 5. Unit $3$-sphere witnesses in $\mathbb{C}^2$ -/

section UnitSphereThreeWitnesses

local instance instFactFinrankC2 : Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 3 + 1) :=
  ⟨by rw [_root_.finrank_real_of_complex (EuclideanSpace ℂ (Fin 2)), finrank_euclideanSpace_fin]⟩

/-- The defining strictly plurisubharmonic potential `z ↦ ‖z‖² - 1` of the unit `3`-sphere
`S³ ⊂ ℂ²` (with `ℂ² = EuclideanSpace ℂ (Fin 2)`). -/
def unitSphereThreePotential :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℂ (Fin 2)), EuclideanSpace ℂ (Fin 2); 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ ‖z‖ ^ 2 - 1, ((contDiff_norm_sq ℝ).sub contDiff_const).contMDiff⟩

/-- Definitional formula for `TauCeti.unitSphereThreePotential`. -/
theorem unitSphereThreePotential_def :
    unitSphereThreePotential =
      ⟨fun z ↦ ‖z‖ ^ 2 - 1, ((contDiff_norm_sq ℝ).sub contDiff_const).contMDiff⟩ :=
  (rfl)

/-- Pointwise evaluation of `TauCeti.unitSphereThreePotential`. -/
@[simp, grind =]
theorem unitSphereThreePotential_apply (z : EuclideanSpace ℂ (Fin 2)) :
    unitSphereThreePotential z = ‖z‖ ^ 2 - 1 :=
  (rfl)

private theorem fderiv_unitSphereThreePotential_apply (z v : EuclideanSpace ℂ (Fin 2)) :
    fderiv ℝ (⇑unitSphereThreePotential) z v = 2 * ⟪z, v⟫_ℝ := by
  have hid : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin 2) ↦ w)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 2))) z := hasFDerivAt_id z
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin 2) ↦ ‖w‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ z).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 2)))) z :=
    hid.norm_sq
  have hsub := hsq.sub (hasFDerivAt_const (1 : ℝ) z)
  have hfn : (⇑unitSphereThreePotential : EuclideanSpace ℂ (Fin 2) → ℝ) =
      (fun w : EuclideanSpace ℂ (Fin 2) ↦ ‖w‖ ^ 2) - fun _ ↦ (1 : ℝ) :=
    funext fun _ ↦ rfl
  rw [hfn, hsub.fderiv]
  simp [two_nsmul, two_mul]

/-- **Positive contact zero-level witness on `S³ ⊂ ℂ²`**: pulling back
`realDC (EuclideanSpace ℂ (Fin 2)) unitSphereThreePotential` to the unit `3`-sphere yields a
contact form on `S³`. -/
theorem isContactForm_mpullback_realDC_unitSphereThree :
    (SmoothForm.mpullback (I := 𝓡 3)
      ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
      (contMDiff_coe_sphere (E := EuclideanSpace ℂ (Fin 2)) (n := 3))
      (realDC (EuclideanSpace ℂ (Fin 2)) unitSphereThreePotential)).IsContactForm := by
  refine isContactForm_mpullback_realDC
    (contMDiff_coe_sphere (E := EuclideanSpace ℂ (Fin 2)) (n := 3)) ?_ ?_ ?_ ?_
  · intro s v w hvw
    apply injective_mvfderiv_subtypeVal_sphere (n := 3) s
    rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply, hvw]
  · intro s
    ext v
    let vE : EuclideanSpace ℂ (Fin 2) := v
    have hmem_range :
        v ∈ LinearMap.range
          (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))
            ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
            s).toLinearMap ↔
          ⟪(s : EuclideanSpace ℂ (Fin 2)), vE⟫_ℝ = 0 := by
      rw [← Submodule.mem_orthogonal_singleton_iff_inner_right,
        ← range_mvfderiv_subtypeVal (n := 3) s]
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
      exact exists_congr fun u ↦ by rw [mvfderiv_apply_eq_mfderiv_apply]; rfl
    have hmem_ker :
        v ∈ LinearMap.ker
          (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) 𝓘(ℝ, ℝ) unitSphereThreePotential
            (s : EuclideanSpace ℂ (Fin 2))).toLinearMap ↔
          ⟪(s : EuclideanSpace ℂ (Fin 2)), vE⟫_ℝ = 0 := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_eq_fderiv]
      change fderiv ℝ (⇑unitSphereThreePotential) (s : EuclideanSpace ℂ (Fin 2)) vE = 0 ↔ _
      rw [fderiv_unitSphereThreePotential_apply, mul_eq_zero,
        or_iff_right (by norm_num : (2 : ℝ) ≠ 0)]
    exact hmem_range.trans hmem_ker.symm
  · intro s h0
    let sT : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) (s : EuclideanSpace ℂ (Fin 2)) :=
      (s : EuclideanSpace ℂ (Fin 2))
    have hev := congrArg (fun L : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))
        (s : EuclideanSpace ℂ (Fin 2)) →L[ℝ]
        TangentSpace 𝓘(ℝ, ℝ) (unitSphereThreePotential (s : EuclideanSpace ℂ (Fin 2))) ↦
      L sT) h0
    rw [mfderiv_eq_fderiv] at hev
    change fderiv ℝ (⇑unitSphereThreePotential)
      (s : EuclideanSpace ℂ (Fin 2)) (s : EuclideanSpace ℂ (Fin 2)) = 0 at hev
    rw [fderiv_unitSphereThreePotential_apply, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere] at hev
    norm_num at hev
  · intro s
    rw [isManifoldStrictlyPlurisubharmonicAt_iff]
    intro v hv
    have hlevi : manifoldLeviForm (EuclideanSpace ℂ (Fin 2)) unitSphereThreePotential
        (s : EuclideanSpace ℂ (Fin 2)) = innerₛₗ ℂ := by
      rw [manifoldLeviForm_eq_leviForm]
      have hsub : (⇑unitSphereThreePotential : EuclideanSpace ℂ (Fin 2) → ℝ) =
          (fun w : EuclideanSpace ℂ (Fin 2) ↦ ‖w‖ ^ 2) + fun _ ↦ (-1 : ℝ) := by
        funext w
        exact sub_eq_add_neg (‖w‖ ^ 2) 1
      rw [hsub, leviForm_add (contDiff_norm_sq ℂ).contDiffAt contDiffAt_const, leviForm_norm_sq]
      have hconst : leviForm (fun _ : EuclideanSpace ℂ (Fin 2) ↦ (-1 : ℝ))
          (s : EuclideanSpace ℂ (Fin 2)) = 0 := by
        ext a b
        apply Complex.ext
        · simp [re_leviForm_apply]
        · simp [im_leviForm_apply]
      rw [hconst, add_zero]
    rw [hlevi, innerₛₗ_apply_apply, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)

/-- **Negative witness on `S³ ⊂ ℂ²`**: pulling back `realDC (EuclideanSpace ℂ (Fin 2)) 0` to the
unit `3`-sphere yields the zero `1`-form, which is not a contact form. -/
theorem not_isContactForm_mpullback_realDC_zero_unitSphereThree :
    ¬ (SmoothForm.mpullback (I := 𝓡 3)
      ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2))
      (contMDiff_coe_sphere (E := EuclideanSpace ℂ (Fin 2)) (n := 3))
      (realDC (EuclideanSpace ℂ (Fin 2))
        (0 : C^∞⟮𝓘(ℝ, EuclideanSpace ℂ (Fin 2)),
          EuclideanSpace ℂ (Fin 2); 𝓘(ℝ, ℝ), ℝ⟯))).IsContactForm := by
  intro hcontact
  let s₀ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := ⟨WithLp.toLp 2 ![(1 : ℂ), 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp⟩
  have hne := hcontact.apply_ne_zero s₀
  rw [map_zero, map_zero] at hne
  exact hne rfl

end UnitSphereThreeWitnesses

end TauCeti

end
