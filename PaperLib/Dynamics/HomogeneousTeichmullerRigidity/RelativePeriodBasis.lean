module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.StratumHomologyDim
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Geometry.Manifold.DeRham.HomologyPeriod

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Differential.IdentityTheorem
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Relative Period Homology Model, Period-Chart Bases, and Generic Rational Independence

Under standard Lean axioms, homological and de Rham foundations connecting holomorphic $1$-forms
and
`Dynamics.TranslationStructure` path periods to finite-dimensional rational relative homology:

1. **Holomorphic $1$-forms as closed smooth real $1$-forms**: converts any holomorphic
   `TauCeti.RiemannSurface.OneForm` into a closed `C^∞` complex-valued `1`-form
   `Dynamics.holomorphicRealOneForm`, proves `C^1`-naturality of `TauCeti.pathClassIntegral`
   (`Dynamics.pathClassIntegral_mpullback_of_mdifferentiable`), and defines
   `Dynamics.translationPathPeriod`, agreeing with `TranslationStructure.pathPeriod` on `C^1` curves
   and invariant under marked `C^1`-diffeomorphisms.
2. **Rational first singular homology**: defines `Dynamics.H₁ℚ`, `Dynamics.loopClassℚ`, the
   coefficient-change homomorphism `Dynamics.intToRatH₁`, and the additive path-class lift
   `Dynamics.liftPathClassℚ`, giving `Dynamics.homologyPeriodHomℚ` and
   `Dynamics.translationHomologyPeriod` together with exactness transfer to `H₁(S₀; ℤ)`.
3. **Algebraic relative homology model `Dynamics.RelHomology S₀ m`**: models
   $H_1(S_0, P_0; \mathbb{Q})$ as $H_1(S_0; \mathbb{Q}) \times \{v \in \mathbb{Q}^m :
   \sum_i v_i = 0\}$ of dimension `abelianPeriodDim g m = 2g + m - 1`, with relative cycle class
   `Dynamics.relClass`, period pairing `Dynamics.relPeriod`, and induced map `Dynamics.relMap`
   under marked continuous maps.
4. **Period-chart basis and generic $\mathbb{Q}$-independence**: any period-chart tuple of curves
   `γ` gives a $\mathbb{Q}$-basis `Dynamics.basis_relClass_of_periodChart` of `RelHomology S₀ m`,
   and Lebesgue-almost every `p : PeriodSpace d` has $\mathbb{Q}$-linearly independent complex
   coordinates (`Dynamics.ae_linearIndependent_periodSpaceToComplex`).
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory Filter MeasureTheory Module Set Topology
open scoped ContDiff Dynamics Manifold

namespace Dynamics

/-! ### 1. Holomorphic $1$-forms as closed smooth real $1$-forms -/

section HolomorphicFormPeriod

variable {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀]

/-- Real-linear covector `TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ` associated to a complex `1`-form `η`. -/
def holomorphicRealCovector (η : TauCeti.RiemannSurface.OneForm S₀) (x : S₀) :
    TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ :=
  ((η x).restrictScalars ℝ).comp <|
    ((tangentSpaceCastModel 𝓘(ℂ) x).symm.toContinuousLinearMap.restrictScalars ℝ).comp
      (tangentSpaceCastModel 𝓘(ℝ, ℂ) x).toContinuousLinearMap

/-- A complex `1`-form `η` regarded as a complex-valued real rough `1`-form on `(S₀, 𝓘(ℝ, ℂ))`. -/
def holomorphicRealOneForm (η : TauCeti.RiemannSurface.OneForm S₀) :
    TauCeti.RoughForm 𝓘(ℝ, ℂ) S₀ ℂ 1 :=
  fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, ℂ) x) ℂ (0 : Fin 1)
    (holomorphicRealCovector η x)

lemma holomorphicRealOneForm_apply (η : TauCeti.RiemannSurface.OneForm S₀) (x : S₀)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, ℂ) x) :
    holomorphicRealOneForm η x v = holomorphicRealCovector η x (v 0) :=
  rfl

/-- Evaluation of `holomorphicRealCovector η` on any tangent vector at a point of `chartAt ℂ x₀`
via its chart derivative. -/
lemma holomorphicRealCovector_eq_coeff_mul_mfderiv [IsManifold 𝓘(ℂ) 1 S₀]
    (η : TauCeti.RiemannSurface.OneForm S₀) (x₀ : S₀) {y : S₀}
    (hy : y ∈ (chartAt ℂ x₀).source) (v : TangentSpace 𝓘(ℝ, ℂ) y) :
    holomorphicRealCovector η y v =
      η.coeff (chartAt ℂ x₀) (chartAt ℂ x₀ y) *
        tangentSpaceCastModel 𝓘(ℝ, ℂ) (chartAt ℂ x₀ y)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x₀) y v) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
  set e := chartAt ℂ x₀
  have hmdC : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e y :=
    mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x₀) hy
  have hmdR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y :=
    mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ x₀) hy
  have hfC : DifferentiableAt ℂ (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) y e) (extChartAt 𝓘(ℂ) y y) :=
    hmdC.2.differentiableAt (by simp)
  have hfR : fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) y e) (extChartAt 𝓘(ℝ, ℂ) y y) =
      (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) y e) (extChartAt 𝓘(ℂ) y y)).restrictScalars ℝ :=
    (hfC.hasFDerivAt.restrictScalars ℝ).fderiv
  have hcoeff := (η.coeff_eq_iff (IsManifold.chart_mem_maximalAtlas x₀) hy).1 rfl
  have hmf : mvfderiv 𝓘(ℂ) e y
      ((tangentSpaceCastModel 𝓘(ℂ) y).symm (tangentSpaceCastModel 𝓘(ℝ, ℂ) y v)) =
      tangentSpaceCastModel 𝓘(ℝ, ℂ) (e y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y v) := by
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L (tangentSpaceCastModel 𝓘(ℝ, ℂ) y v)) hfR
    rw [mvfderiv_apply_eq_mfderiv_apply]
    change tangentSpaceCastModel 𝓘(ℂ) (e y) (mfderiv 𝓘(ℂ) 𝓘(ℂ) e y
      ((tangentSpaceCastModel 𝓘(ℂ) y).symm (tangentSpaceCastModel 𝓘(ℝ, ℂ) y v))) = _
    rw [hmdC.mfderiv, hmdR.mfderiv]
    simp only [ContinuousLinearMap.comp_apply, modelWithCornersSelf_coe, Set.range_id,
      fderivWithin_univ]
    exact h1.symm
  change η y ((tangentSpaceCastModel 𝓘(ℂ) y).symm (tangentSpaceCastModel 𝓘(ℝ, ℂ) y v)) = _
  rw [← hcoeff, smul_apply, smul_eq_mul, hmf]

/-- In `chartAt ℂ x₀`, the trivialization frame evaluates `holomorphicRealCovector η` to
multiplication by the holomorphic coefficient `η.coeff (chartAt ℂ x₀)`. -/
lemma holomorphicRealCovector_symmL [IsManifold 𝓘(ℂ) 1 S₀]
    (η : TauCeti.RiemannSurface.OneForm S₀) (x₀ : S₀) {y : S₀}
    (hy : y ∈ (chartAt ℂ x₀).source) (u : ℂ) :
    let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
    holomorphicRealCovector η y
      ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).symmL ℝ y u) =
      η.coeff (chartAt ℂ x₀) (chartAt ℂ x₀ y) * u := by
  dsimp only
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
  have hyb : y ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet (I := 𝓘(ℝ, ℂ))]
  set v : TangentSpace 𝓘(ℝ, ℂ) y := (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).symmL ℝ y u
  have hmvR : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x₀) y v = u := by
    have htriv : (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).continuousLinearMapAt ℝ y v =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x₀) y v := by
      rw [TangentBundle.continuousLinearMapAt_trivializationAt hy]
      rfl
    rw [← htriv]
    exact (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).continuousLinearMapAt_symmL hyb u
  rw [holomorphicRealCovector_eq_coeff_mul_mfderiv η x₀ hy v]
  exact congrArg (η.coeff (chartAt ℂ x₀) (chartAt ℂ x₀ y) * ·)
    (congrArg (tangentSpaceCastModel 𝓘(ℝ, ℂ) (chartAt ℂ x₀ y)) hmvR)

/-- Coordinate expression of `holomorphicRealOneForm η` in `chartAt ℂ x₀`: multiplication by the
holomorphic coefficient `η.coeff (chartAt ℂ x₀) z`. -/
lemma holomorphicRealOneForm_inChartAt [IsManifold 𝓘(ℂ) 1 S₀]
    (η : TauCeti.RiemannSurface.OneForm S₀) (x₀ : S₀) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x₀).target) (v : Fin 1 → ℂ) :
    (holomorphicRealOneForm η).inChartAt x₀ z v = η.coeff (chartAt ℂ x₀) z * v 0 := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
  set e := chartAt ℂ x₀
  set y := e.symm z
  have hy : y ∈ e.source := e.map_target hz
  have hey : e y = z := e.right_inv hz
  have hmd_e : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y :=
    mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ x₀) hy
  have hmd_symm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm z :=
    mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ x₀) hz
  have hcomp : tangentSpaceCastModel 𝓘(ℝ, ℂ) (e y)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm z (v 0))) = v 0 := by
    have hev : (e ∘ e.symm) =ᶠ[𝓝 z] id := by
      filter_upwards [e.open_target.mem_nhds hz] with w hw
      exact e.right_inv hw
    have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e ∘ e.symm) z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm z) :=
      mfderiv_comp z hmd_e hmd_symm
    have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e ∘ e.symm) z = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id z :=
      hev.mfderiv_eq
    have h4 : ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm z)) (v 0) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id z) (v 0) :=
      congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L (v 0)) (h1.symm.trans h2)
    rw [mfderiv_id] at h4
    exact h4
  rw [TauCeti.RoughForm.inChartAt_apply]
  change holomorphicRealCovector η y
    (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (Set.range 𝓘(ℝ, ℂ)) z (v 0)) = _
  rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ,
    holomorphicRealCovector_eq_coeff_mul_mfderiv η x₀ hy, hcomp, hey]

/-- Every holomorphic `1`-form defines a `C^∞` complex-valued real `1`-form on `(S₀, 𝓘(ℝ, ℂ))`. -/
theorem isSmoothForm_holomorphicRealOneForm [IsManifold 𝓘(ℂ) 1 S₀]
    (η : TauCeti.RiemannSurface.OneForm S₀) (hhol : ∀ x, η.HolomorphicAt x) :
    let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
    TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) ∞ (holomorphicRealOneForm η) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
  rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  have hev : (fun y ↦ holomorphicRealOneForm η y
      ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x).symmL ℝ y ∘ v)) =ᶠ[𝓝 x]
      (fun y ↦ η.coeff (chartAt ℂ x) (chartAt ℂ x y) * v 0) := by
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
    simpa only [holomorphicRealOneForm_apply, Function.comp_apply] using
      holomorphicRealCovector_symmL η x hy (v 0)
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  have hana : AnalyticAt ℂ (η.coeff (chartAt ℂ x)) (chartAt ℂ x x) :=
    (η.holomorphicAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
      (mem_chart_source ℂ x)).mp (hhol x)
  have hcdR : ContDiffAt ℝ ∞ (fun z ↦ η.coeff (chartAt ℂ x) z * v 0) (chartAt ℂ x x) :=
    ((hana.contDiffAt.of_le le_top).restrict_scalars ℝ).mul contDiffAt_const
  have hch : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ x) x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ x)
  exact hcdR.contMDiffAt.comp x hch

/-- Every holomorphic `1`-form is closed (`mextDeriv = 0`) as a real `1`-form on `(S₀, 𝓘(ℝ, ℂ))`. -/
theorem mextDeriv_holomorphicRealOneForm [IsManifold 𝓘(ℂ) 1 S₀]
    (η : TauCeti.RiemannSurface.OneForm S₀) (hhol : ∀ x, η.HolomorphicAt x) :
    let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
    TauCeti.mextDeriv (holomorphicRealOneForm η) = 0 := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
  funext x
  ext w
  rw [TauCeti.mextDeriv_def, modelWithCornersSelf_coe, Set.range_id, extDerivWithin_univ]
  set e := chartAt ℂ x
  set z₀ : ℂ := e x
  have hz₀ : z₀ ∈ e.target := e.map_source (mem_chart_source ℂ x)
  let f : ℂ → ℂ := η.coeff e
  let Llin : ℂ →ₗ[ℝ] (ℂ [⋀^Fin 1]→L[ℝ] ℂ) :=
    { toFun c := ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1)
        (((ContinuousLinearMap.mul ℂ ℂ) c).restrictScalars ℝ)
      map_add' c₁ c₂ := by ext u; simp
      map_smul' r c := by ext u; simp [mul_assoc] }
  let L : ℂ →L[ℝ] (ℂ [⋀^Fin 1]→L[ℝ] ℂ) :=
    Llin.mkContinuous 1 fun c ↦ by
      rw [one_mul]
      refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg c) fun u ↦ ?_
      simp only [Llin, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply, Fin.prod_univ_one]
      change ‖c * u 0‖ ≤ ‖c‖ * ‖u 0‖
      rw [norm_mul]
  let ψ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℂ := L ∘ f
  have hev : (holomorphicRealOneForm η).inChartAt x =ᶠ[𝓝 z₀] ψ := by
    filter_upwards [e.open_target.mem_nhds hz₀] with z hz
    ext u
    simpa [ψ, L, Llin] using holomorphicRealOneForm_inChartAt η x hz u
  have hana : AnalyticAt ℂ f z₀ :=
    (η.holomorphicAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
      (mem_chart_source ℂ x)).mp (hhol x)
  have hfC : DifferentiableAt ℂ f z₀ := hana.differentiableAt
  have hψdiff : DifferentiableAt ℝ ψ z₀ := L.differentiableAt.comp z₀ (hfC.restrictScalars ℝ)
  have hderiv : ∀ u v : ℂ, fderiv ℝ (fun z ↦ ψ z (fun _ ↦ u)) z₀ v = (deriv f z₀ * v) * u := by
    intro u v
    have hfun : (fun z ↦ ψ z (fun _ ↦ u)) = fun z ↦ f z * u := by
      funext z; simp [ψ, L, Llin]
    rw [hfun]
    have hC : HasFDerivAt (fun z ↦ f z * u)
        (((ContinuousLinearMap.mul ℂ ℂ).flip u).comp (fderiv ℂ f z₀)) z₀ :=
      ((ContinuousLinearMap.mul ℂ ℂ).flip u).hasFDerivAt.comp z₀ hfC.hasFDerivAt
    rw [(hC.restrictScalars ℝ).fderiv]
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
      hfC.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have hmain : ∀ u₀ u₁ : ℂ, extDeriv ψ z₀ ![u₀, u₁] = 0 := fun u₀ u₁ ↦ by
    rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hψdiff, hderiv u₁ u₀, hderiv u₀ u₁]
    ring
  let u₀ : ℂ := w 0
  let u₁ : ℂ := w 1
  have hw_eq : (fun i : Fin 2 ↦ (w i : ℂ)) = ![u₀, u₁] := by
    ext i; fin_cases i <;> rfl
  change extDeriv ((holomorphicRealOneForm η).inChartAt x) z₀ (fun i : Fin 2 ↦ (w i : ℂ)) = 0
  rw [hev.extDeriv_eq, hw_eq]
  exact hmain u₀ u₁

/-- Naturality of `TauCeti.pathClassIntegral` under a merely `MDifferentiable` (`C^1`) map `f`,
assuming the pullback form is already known to be `C^1` and closed. -/
theorem pathClassIntegral_mpullback_of_mdifferentiable
    {E H M F E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    [FiniteDimensional ℝ E'] [T2Space M'] [IsManifold I' ∞ M']
    {θ : TauCeti.RoughForm I' M' F 1} {f : M → M'}
    (hf : MDifferentiable I I' f) (hθ : TauCeti.IsSmoothForm I' 1 θ)
    (hclosed : TauCeti.mextDeriv θ = 0)
    (hfθ : TauCeti.IsSmoothForm I 1 (TauCeti.mpullback I I' f θ))
    (hfclosed : TauCeti.mextDeriv (TauCeti.mpullback I I' f θ) = 0)
    {x y : M} (γ : Path.Homotopic.Quotient x y) :
    TauCeti.pathClassIntegral (TauCeti.mpullback I I' f θ) γ =
      TauCeti.pathClassIntegral θ (γ.map ⟨f, hf.continuous⟩) := by
  induction γ with | mk γ =>
  have hp := TauCeti.PrimitiveSpace.isCoveringMap_proj (r := 1) le_rfl hθ hclosed
  obtain ⟨Γ, hΓγ, -⟩ := hp.exists_path_lifts (γ.map hf.continuous).toContinuousMap
    (TauCeti.PrimitiveSpace.graph θ 0 (f x)) (by simp)
  have hΓγ' (t : unitInterval) : TauCeti.PrimitiveSpace.proj θ (Γ t) = f (γ t) := congrFun hΓγ t
  let Λ (t : unitInterval) : TauCeti.PrimitiveSpace (TauCeti.mpullback I I' f θ) :=
    TauCeti.PrimitiveSpace.graph _ (fun _ ↦ TauCeti.PrimitiveSpace.value θ (Γ t)) (γ t)
  have hΛ : Continuous Λ := continuous_iff_continuousAt.mpr fun t₀ ↦ by
    obtain ⟨g, -, U, hxU, hgU, c, hc⟩ :=
      TauCeti.PrimitiveSpace.exists_isPrimitiveOn_eventually_value_eq le_rfl hθ hclosed
        Γ.continuous.continuousAt (t := t₀)
    refine TauCeti.PrimitiveSpace.continuousAt_of_eventually_value_eq
      (by simp only [Λ, TauCeti.PrimitiveSpace.proj_graph]; exact γ.continuous.continuousAt)
      ((hgU.mpullback hf).add_const c)
      (by simpa only [Λ, TauCeti.PrimitiveSpace.proj_graph, mem_preimage, ← hΓγ'] using hxU) ?_
    filter_upwards [hc] with s hs
    simp only [Λ, TauCeti.PrimitiveSpace.value_graph, TauCeti.PrimitiveSpace.proj_graph, hs.2,
      hΓγ', Function.comp_apply]
  rw [TauCeti.pathClassIntegral_mk_eq_sub hfθ hfclosed hΛ
      fun t ↦ TauCeti.PrimitiveSpace.proj_graph (γ t),
    ← Path.Homotopic.Quotient.mk_map,
    TauCeti.pathClassIntegral_mk_eq_sub hθ hclosed Γ.continuous hΓγ']
  simp [Λ]

/-- Path-class integral of a holomorphic `1`-form on a Riemann surface `(S₀, 𝓘(ℂ))`. -/
def holomorphicPathPeriod [T2Space S₀] [IsManifold 𝓘(ℂ) 1 S₀]
    (η : TauCeti.RiemannSurface.OneForm S₀) {x y : S₀} (q : Path.Homotopic.Quotient x y) : ℂ :=
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
  TauCeti.pathClassIntegral (holomorphicRealOneForm η) q

lemma holomorphicPathPeriod_refl [T2Space S₀] [IsManifold 𝓘(ℂ) 1 S₀]
    (η : TauCeti.RiemannSurface.OneForm S₀) (x : S₀) :
    holomorphicPathPeriod η (.refl x) = 0 := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
  exact TauCeti.pathClassIntegral_refl x

lemma holomorphicPathPeriod_trans [T2Space S₀] [IsManifold 𝓘(ℂ) 1 S₀]
    (η : TauCeti.RiemannSurface.OneForm S₀) {x y z : S₀}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    holomorphicPathPeriod η (p.trans q) =
      holomorphicPathPeriod η p + holomorphicPathPeriod η q := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
  exact TauCeti.pathClassIntegral_trans p q

lemma holomorphicPathPeriod_symm [T2Space S₀] [IsManifold 𝓘(ℂ) 1 S₀]
    (η : TauCeti.RiemannSurface.OneForm S₀) {x y : S₀}
    (p : Path.Homotopic.Quotient x y) :
    holomorphicPathPeriod η p.symm = -holomorphicPathPeriod η p := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
  exact TauCeti.pathClassIntegral_symm p

lemma holomorphicPathPeriod_mk_eq_of_apply_eq [T2Space S₀] [IsManifold 𝓘(ℂ) 1 S₀]
    (η : TauCeti.RiemannSurface.OneForm S₀) {x y x' y' : S₀}
    (γ : Path x y) (γ' : Path x' y') (h : ∀ t, γ t = γ' t) :
    holomorphicPathPeriod η (.mk γ) = holomorphicPathPeriod η (.mk γ') := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
  exact TauCeti.pathClassIntegral_mk_eq_of_apply_eq γ γ' h

lemma holomorphicPathPeriod_mk_eq_pathIntegral [T2Space S₀] [IsManifold 𝓘(ℂ) 1 S₀]
    (η : TauCeti.RiemannSurface.OneForm S₀) (hhol : ∀ x, η.HolomorphicAt x)
    {c : ℝ → S₀} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 c) {x y : S₀}
    (γ : Path x y) (hγ : ∀ t : unitInterval, γ t = c t) :
    holomorphicPathPeriod η (.mk γ) =
      TauCeti.pathIntegral (holomorphicRealOneForm η) c 0 1 := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
  have h1 : TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 1 (holomorphicRealOneForm η) :=
    (isSmoothForm_holomorphicRealOneForm η hhol).of_le (by simp)
  have hcl : TauCeti.mextDeriv (holomorphicRealOneForm η) = 0 :=
    mextDeriv_holomorphicRealOneForm η hhol
  exact TauCeti.pathClassIntegral_mk_eq_pathIntegral h1 hcl hc hγ

lemma holomorphicPathPeriod_mpullback {S₁ : Type} [TopologicalSpace S₁] [T2Space S₀] [T2Space S₁]
    [ChartedSpace ℂ S₁] [IsManifold 𝓘(ℂ) 1 S₀] [IsManifold 𝓘(ℂ) 1 S₁]
    (η₁ : TauCeti.RiemannSurface.OneForm S₀) (hhol₁ : ∀ x, η₁.HolomorphicAt x)
    (η₂ : TauCeti.RiemannSurface.OneForm S₁) (hhol₂ : ∀ x, η₂.HolomorphicAt x)
    {f : S₀ → S₁} (hf : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f)
    (hpull : TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (holomorphicRealOneForm η₂) =
      holomorphicRealOneForm η₁)
    {x y : S₀} (q : Path.Homotopic.Quotient x y) :
    holomorphicPathPeriod η₂ (q.map ⟨f, hf.continuous⟩) = holomorphicPathPeriod η₁ q := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₁ := isManifold_real_infty_of_complex_one
  have h1 : TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 1 (holomorphicRealOneForm η₁) :=
    (isSmoothForm_holomorphicRealOneForm η₁ hhol₁).of_le (by simp)
  have hcl1 : TauCeti.mextDeriv (holomorphicRealOneForm η₁) = 0 :=
    mextDeriv_holomorphicRealOneForm η₁ hhol₁
  have h2 : TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 1 (holomorphicRealOneForm η₂) :=
    (isSmoothForm_holomorphicRealOneForm η₂ hhol₂).of_le (by simp)
  have hcl2 : TauCeti.mextDeriv (holomorphicRealOneForm η₂) = 0 :=
    mextDeriv_holomorphicRealOneForm η₂ hhol₂
  have hnat := pathClassIntegral_mpullback_of_mdifferentiable hf h2 hcl2
    (hpull.symm ▸ h1) (hpull.symm ▸ hcl1) q
  rw [hpull] at hnat
  exact hnat.symm

end HolomorphicFormPeriod

section TranslationPeriod

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- Type wrapper equipping `S₀` with the Riemann-surface `ChartedSpace ℂ` structure
`α.complexCharts` of a `TranslationStructure`, avoiding `ChartedSpace` instance diamonds when
working simultaneously with the base smooth structure and multiple translation structures. -/
def ComplexSurface (_α : TranslationStructure S₀ p₀ κ) : Type := S₀

instance instTopologicalSpaceComplexSurface (α : TranslationStructure S₀ p₀ κ) :
    TopologicalSpace (ComplexSurface α) := ‹TopologicalSpace S₀›

instance instT2SpaceComplexSurface (α : TranslationStructure S₀ p₀ κ) :
    T2Space (ComplexSurface α) := ‹T2Space S₀›

instance instCompactSpaceComplexSurface (α : TranslationStructure S₀ p₀ κ) :
    CompactSpace (ComplexSurface α) := ‹CompactSpace S₀›

instance instConnectedSpaceComplexSurface (α : TranslationStructure S₀ p₀ κ) :
    ConnectedSpace (ComplexSurface α) := ‹ConnectedSpace S₀›

instance instPathConnectedSpaceComplexSurface [PathConnectedSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) :
    PathConnectedSpace (ComplexSurface α) := ‹PathConnectedSpace S₀›

instance instMeasurableSpaceComplexSurface [MeasurableSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) :
    MeasurableSpace (ComplexSurface α) := ‹MeasurableSpace S₀›

instance instBorelSpaceComplexSurface [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) :
    BorelSpace (ComplexSurface α) := ‹BorelSpace S₀›

instance instChartedSpaceComplexSurface (α : TranslationStructure S₀ p₀ κ) :
    ChartedSpace ℂ (ComplexSurface α) := α.complexCharts

instance instIsManifoldComplexComplexSurface (α : TranslationStructure S₀ p₀ κ) :
    IsManifold 𝓘(ℂ) 1 (ComplexSurface α) := α.isRiemannSurface

instance instIsManifoldRealComplexSurface (α : TranslationStructure S₀ p₀ κ) :
    IsManifold 𝓘(ℝ, ℂ) ∞ (ComplexSurface α) := isManifold_real_infty_of_complex_one

/-- Identity homeomorphism from `S₀` (with the base smooth structure) to `ComplexSurface α`
(with the complex structure `α.complexCharts`). -/
def toComplexSurface (α : TranslationStructure S₀ p₀ κ) : S₀ ≃ₜ ComplexSurface α :=
  Homeomorph.refl S₀

lemma contMDiff_toComplexSurface (α : TranslationStructure S₀ p₀ κ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (toComplexSurface α) :=
  α.contMDiff_id_toComplex

lemma contMDiff_fromComplexSurface (α : TranslationStructure S₀ p₀ κ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (toComplexSurface α).symm :=
  α.contMDiff_id_fromComplex

/-- The holomorphic `1`-form `α.ω` viewed on `ComplexSurface α`. -/
def TranslationStructure.complexOneForm (α : TranslationStructure S₀ p₀ κ) :
    TauCeti.RiemannSurface.OneForm (ComplexSurface α) := α.ω

lemma TranslationStructure.complexOneForm_holomorphic (α : TranslationStructure S₀ p₀ κ)
    (x : ComplexSurface α) : α.complexOneForm.HolomorphicAt x := α.holomorphic x

/-- Exact identification between `α.complexCovector` on the base manifold and
`holomorphicRealCovector α.complexOneForm` pulled back along `toComplexSurface α`. -/
lemma complexCovector_eq_holomorphicRealCovector (α : TranslationStructure S₀ p₀ κ)
    (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    α.complexCovector x v =
      holomorphicRealCovector α.complexOneForm (toComplexSurface α x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) x v) := rfl

/-- Homotopy-invariant complex path integral of a `TranslationStructure` along any continuous path
class, evaluated on `ComplexSurface α` via `holomorphicPathPeriod`. -/
def translationPathPeriod (α : TranslationStructure S₀ p₀ κ) {x y : S₀}
    (q : Path.Homotopic.Quotient x y) : ℂ :=
  holomorphicPathPeriod α.complexOneForm (q.map (toComplexSurface α : C(S₀, ComplexSurface α)))

lemma translationPathPeriod_refl (α : TranslationStructure S₀ p₀ κ) (x : S₀) :
    translationPathPeriod α (.refl x) = 0 := by
  rw [translationPathPeriod, Path.Homotopic.Quotient.refl, ← Path.Homotopic.Quotient.mk_map,
    Path.map_refl]
  exact holomorphicPathPeriod_refl _ _

lemma translationPathPeriod_trans (α : TranslationStructure S₀ p₀ κ) {x y z : S₀}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    translationPathPeriod α (p.trans q) =
      translationPathPeriod α p + translationPathPeriod α q := by
  obtain ⟨γ₁, rfl⟩ := Quotient.exists_rep p
  obtain ⟨γ₂, rfl⟩ := Quotient.exists_rep q
  change holomorphicPathPeriod α.complexOneForm
      ((Path.Homotopic.Quotient.mk (γ₁.trans γ₂)).map (toComplexSurface α : C(S₀, _))) =
    holomorphicPathPeriod α.complexOneForm
      ((Path.Homotopic.Quotient.mk γ₁).map (toComplexSurface α : C(S₀, _))) +
    holomorphicPathPeriod α.complexOneForm
      ((Path.Homotopic.Quotient.mk γ₂).map (toComplexSurface α : C(S₀, _)))
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
    holomorphicPathPeriod_trans]

lemma translationPathPeriod_symm (α : TranslationStructure S₀ p₀ κ) {x y : S₀}
    (p : Path.Homotopic.Quotient x y) :
    translationPathPeriod α p.symm = -translationPathPeriod α p := by
  obtain ⟨γ, rfl⟩ := Quotient.exists_rep p
  change holomorphicPathPeriod α.complexOneForm
      ((Path.Homotopic.Quotient.mk γ.symm).map (toComplexSurface α : C(S₀, _))) =
    -holomorphicPathPeriod α.complexOneForm
      ((Path.Homotopic.Quotient.mk γ).map (toComplexSurface α : C(S₀, _)))
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map, ← Path.map_symm,
    Path.Homotopic.Quotient.mk_symm, holomorphicPathPeriod_symm]

lemma translationPathPeriod_cast (α : TranslationStructure S₀ p₀ κ) {x y x' y' : S₀}
    (hx : x' = x) (hy : y' = y) (p : Path.Homotopic.Quotient x y) :
    translationPathPeriod α (p.cast hx hy) = translationPathPeriod α p := by
  subst hx hy
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

lemma translationPathPeriod_mk_eq_of_apply_eq (α : TranslationStructure S₀ p₀ κ)
    {x y x' y' : S₀} (γ : Path x y) (γ' : Path x' y') (h : ∀ t, γ t = γ' t) :
    translationPathPeriod α (.mk γ) = translationPathPeriod α (.mk γ') := by
  rw [translationPathPeriod, translationPathPeriod,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
  exact holomorphicPathPeriod_mk_eq_of_apply_eq α.complexOneForm _ _
    fun t ↦ congrArg (toComplexSurface α) (h t)

/-- On any `C^1` curve `γ : ℝ → S₀` (with respect to the base smooth structure),
`translationPathPeriod α` agrees with `TranslationStructure.pathPeriod α γ`. -/
theorem translationPathPeriod_eq_pathPeriod (α : TranslationStructure S₀ p₀ κ)
    {γ : ℝ → S₀} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) {x y : S₀}
    (γp : Path x y) (hγp : ∀ t : unitInterval, γp t = γ t) :
    translationPathPeriod α (.mk γp) = α.pathPeriod γ := by
  have hγ_cpx : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (toComplexSurface α ∘ γ) :=
    (contMDiff_toComplexSurface α).comp hγ
  have hpi := holomorphicPathPeriod_mk_eq_pathIntegral α.complexOneForm
    α.complexOneForm_holomorphic hγ_cpx
    (γp.map (toComplexSurface α).continuous) (fun t ↦ congrArg (toComplexSurface α) (hγp t))
  rw [translationPathPeriod, ← Path.Homotopic.Quotient.mk_map, hpi,
    TauCeti.pathIntegral_def, TranslationStructure.pathPeriod_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [holomorphicRealOneForm_apply, TauCeti.Manifold.curveVelocity_apply]
  have hid_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) (γ t) :=
    ((contMDiff_toComplexSurface α).mdifferentiable one_ne_zero) (γ t)
  have hγ_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t :=
    (hγ.mdifferentiable one_ne_zero) t
  have hcomp : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (toComplexSurface α ∘ γ) t =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) (γ t)).comp (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t) :=
    mfderiv_comp t hid_md hγ_md
  have hcomp_v : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (toComplexSurface α ∘ γ) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) (γ t)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1)) :=
    congrArg (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (toComplexSurface α (γ t)) ↦
      L ((NormedSpace.fromTangentSpace t).symm 1)) hcomp
  rw [hcomp_v, Function.comp_apply, ← complexCovector_eq_holomorphicRealCovector]

/-- Pullback invariance of `translationPathPeriod` under any `C^1` diffeomorphism pulling back
`α₂.realCovector` to `α₁.realCovector`. -/
theorem translationPathPeriod_map_eq_of_diffeo {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α₁.realCovector x v)
    {x y : S₀} (q : Path.Homotopic.Quotient x y) :
    translationPathPeriod α₂ (q.map ⟨f, f.continuous⟩) = translationPathPeriod α₁ q := by
  let f' : ComplexSurface α₁ → ComplexSurface α₂ :=
    (toComplexSurface α₂) ∘ f ∘ (toComplexSurface α₁).symm
  have hf'_cd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f' :=
    (contMDiff_toComplexSurface α₂).comp (f.contMDiff.comp (contMDiff_fromComplexSurface α₁))
  have hf'_md : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f' := hf'_cd.mdifferentiable one_ne_zero
  have hpull : TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f' (holomorphicRealOneForm α₂.complexOneForm) =
      holomorphicRealOneForm α₁.complexOneForm := by
    funext x
    ext w
    rw [TauCeti.mpullback_apply, holomorphicRealOneForm_apply, holomorphicRealOneForm_apply]
    set x₀ : S₀ := (toComplexSurface α₁).symm x
    set v : TangentSpace 𝓘(ℝ, ℂ) x₀ :=
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁).symm x (w 0)
    have hfrom_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁).symm x :=
      ((contMDiff_fromComplexSurface α₁).mdifferentiable one_ne_zero) x
    have hto1_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁) x₀ :=
      ((contMDiff_toComplexSurface α₁).mdifferentiable one_ne_zero) x₀
    have hto2_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₂) (f x₀) :=
      ((contMDiff_toComplexSurface α₂).mdifferentiable one_ne_zero) (f x₀)
    have hf_base_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x₀ :=
      (f.contMDiff.mdifferentiable one_ne_zero) x₀
    have hinv1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁) x₀ v = w 0 := by
      have hcomp_id : (toComplexSurface α₁) ∘ (toComplexSurface α₁).symm = id := by
        ext z; exact (toComplexSurface α₁).apply_symm_apply z
      have h1 := mfderiv_comp (M := ComplexSurface α₁) (M' := S₀) (M'' := ComplexSurface α₁)
        x hto1_md hfrom_md
      rw [hcomp_id, mfderiv_id] at h1
      exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L (w 0)) h1.symm
    have hf_chain : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f' x (w 0) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₂) (f x₀)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x₀ v) := by
      have hfg_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (f ∘ (toComplexSurface α₁).symm) x :=
        MDifferentiableAt.comp (M := ComplexSurface α₁) (M' := S₀) (M'' := S₀)
          x hf_base_md hfrom_md
      have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f' x =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₂) (f x₀)).comp
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ (toComplexSurface α₁).symm) x) :=
        mfderiv_comp (M := ComplexSurface α₁) (M' := S₀) (M'' := ComplexSurface α₂)
          x hto2_md hfg_md
      have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ (toComplexSurface α₁).symm) x =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x₀).comp
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁).symm x) :=
        mfderiv_comp (M := ComplexSurface α₁) (M' := S₀) (M'' := S₀) x hf_base_md hfrom_md
      rw [h1, h2]
      rfl
    have hcov : α₂.complexCovector (f x₀) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x₀ v) =
        α₁.complexCovector x₀ v := by
      apply Complex.ext
      · exact congrFun (hfω x₀ v) 0
      · exact congrFun (hfω x₀ v) 1
    rw [hf_chain]
    change holomorphicRealCovector α₂.complexOneForm (toComplexSurface α₂ (f x₀))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₂) (f x₀)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x₀ v)) =
      holomorphicRealCovector α₁.complexOneForm x (w 0)
    rw [← complexCovector_eq_holomorphicRealCovector α₂, hcov,
      complexCovector_eq_holomorphicRealCovector α₁, hinv1]
    rfl
  have hmap_eq : (q.map ⟨f, f.continuous⟩).map (toComplexSurface α₂ : C(S₀, ComplexSurface α₂)) =
      (q.map (toComplexSurface α₁ : C(S₀, ComplexSurface α₁))).map ⟨f', hf'_md.continuous⟩ := by
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep q
    change ((Path.Homotopic.Quotient.mk γ).map ⟨f, f.continuous⟩).map
        (toComplexSurface α₂ : C(S₀, ComplexSurface α₂)) =
      ((Path.Homotopic.Quotient.mk γ).map (toComplexSurface α₁ : C(S₀, ComplexSurface α₁))).map
        ⟨f', hf'_md.continuous⟩
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
    refine congrArg Path.Homotopic.Quotient.mk ?_
    ext t
    rfl
  rw [translationPathPeriod, translationPathPeriod, hmap_eq]
  exact holomorphicPathPeriod_mpullback α₁.complexOneForm α₁.complexOneForm_holomorphic
    α₂.complexOneForm α₂.complexOneForm_holomorphic hf'_md hpull _

end TranslationPeriod

/-! ### 2. Rational first singular homology and path-class periods -/

section RationalFirstHomology

open TauCeti.HurewiczOne TauCeti.TopCat Simplicial

/-- First rational singular homology `H₁(S₀; ℚ)` of a topological space `S₀`. -/
abbrev H₁ℚ (S₀ : Type) [TopologicalSpace S₀] : Type :=
  ((TauCeti.singularChains ℚ).obj (TopCat.of S₀)).homology 1


/-- Coefficient-change linear map from integral to rational singular `n`-chains. -/
def intToRatChain (X : TopCat.{0}) (n : ℕ) :
    ((TauCeti.singularChains ℤ).obj X).X n →ₗ[ℤ] ((TauCeti.singularChains ℚ).obj X).X n :=
  TauCeti.chainsDesc (k := ℤ) fun s ↦ TauCeti.simplexChain (k := ℚ) s (1 : ℚ)

lemma intToRatChain_simplexChain_one (X : TopCat.{0}) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    intToRatChain X n (TauCeti.simplexChain s (1 : ℤ)) = TauCeti.simplexChain s (1 : ℚ) :=
  TauCeti.chainsDesc_simplexChain_one _ s

lemma intToRatChain_d (X : TopCat.{0}) (n : ℕ)
    (c : ((TauCeti.singularChains ℤ).obj X).X (n + 1)) :
    intToRatChain X n (((TauCeti.singularChains ℤ).obj X).d (n + 1) n c) =
      ((TauCeti.singularChains ℚ).obj X).d (n + 1) n (intToRatChain X (n + 1) c) := by
  have hlin : intToRatChain X n ∘ₗ (((TauCeti.singularChains ℤ).obj X).d (n + 1) n).hom =
      (((TauCeti.singularChains ℚ).obj X).d (n + 1) n).hom.restrictScalars ℤ ∘ₗ
        intToRatChain X (n + 1) := by
    refine TauCeti.singularChains_linearMap_ext fun s ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      TauCeti.singularChains_d_simplexChain, map_sum, map_zsmul, intToRatChain_simplexChain_one]
  exact LinearMap.congr_fun hlin c

/-- Coefficient-change additive homomorphism `H₁(S₀; ℤ) →+ H₁(S₀; ℚ)`. -/
def intToRatH₁ (S₀ : Type) [TopologicalSpace S₀] :
    ((TauCeti.singularChains ℤ).obj (TopCat.of S₀)).homology 1 →+ H₁ℚ S₀ :=
  let X := TopCat.of S₀
  let Kℚ := (TauCeti.singularChains ℚ).obj X
  let W := LinearMap.ker (Kℚ.d 1 0).hom
  let hW := Submodule.exists_isCompl W
  let proj : Kℚ.X 1 →ₗ[ℚ] W := W.projectionOnto hW.choose hW.choose_spec
  let f₁ : ((TauCeti.singularChains ℤ).obj X).X 1 →ₗ[ℤ] H₁ℚ S₀ :=
    ((Kℚ.moduleCatKerHomologyClass
        (by simp : (ComplexShape.down ℕ).next 1 = 0)).comp proj).restrictScalars ℤ ∘ₗ
      intToRatChain X 1
  (H₁.lift f₁ fun y ↦ by
    have hmem : intToRatChain X 1 (((TauCeti.singularChains ℤ).obj X).d 2 1 y) ∈ W := by
      rw [LinearMap.mem_ker, intToRatChain_d X 1 y]
      exact congrArg (fun φ : Kℚ.X 2 →ₗ[ℚ] Kℚ.X 0 ↦ φ (intToRatChain X 2 y))
        (congrArg ModuleCat.Hom.hom (Kℚ.d_comp_d 2 1 0))
    let z : W := ⟨intToRatChain X 1 (((TauCeti.singularChains ℤ).obj X).d 2 1 y), hmem⟩
    have hproj : proj z.1 = z := Submodule.projectionOnto_apply_left hW.choose_spec z
    change Kℚ.moduleCatKerHomologyClass (by simp : (ComplexShape.down ℕ).next 1 = 0) (proj z.1) = 0
    rw [hproj, Kℚ.moduleCatKerHomologyClass_eq_moduleCatHomologyClass]
    exact (Kℚ.moduleCatHomologyClass_eq_zero_iff _ _ _
        (by simp : (ComplexShape.down ℕ).prev 1 = 2) z).mpr
      ⟨intToRatChain X 2 y, (intToRatChain_d X 1 y).symm⟩).comp
      (H₁AddEquivHomology X).symm.toAddMonoidHom

lemma intToRatH₁_H₁AddEquivHomology_mk {S₀ : Type} [TopologicalSpace S₀]
    (c : cycles₁ (TopCat.of S₀)) :
    intToRatH₁ S₀ (H₁AddEquivHomology (TopCat.of S₀) (H₁.mk c)) =
      ((TauCeti.singularChains ℚ).obj (TopCat.of S₀)).moduleCatKerHomologyClass
        (by simp : (ComplexShape.down ℕ).next 1 = 0)
        ⟨intToRatChain (TopCat.of S₀) 1 c.1, by
          change ((TauCeti.singularChains ℚ).obj (TopCat.of S₀)).d 1 0
            (intToRatChain (TopCat.of S₀) 1 c.1) = 0
          rw [← intToRatChain_d (TopCat.of S₀) 0 c.1, mem_cycles₁_iff.1 c.2, map_zero]⟩ := by
  dsimp only [intToRatH₁]
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply,
    H₁.lift_mk]
  let Kℚ := (TauCeti.singularChains ℚ).obj (TopCat.of S₀)
  let W := LinearMap.ker (Kℚ.d 1 0).hom
  have hmem : intToRatChain (TopCat.of S₀) 1 c.1 ∈ W := by
    rw [LinearMap.mem_ker]
    change Kℚ.d 1 0 (intToRatChain (TopCat.of S₀) 1 c.1) = 0
    rw [← intToRatChain_d (TopCat.of S₀) 0 c.1, mem_cycles₁_iff.1 c.2, map_zero]
  have hproj : W.projectionOnto (Submodule.exists_isCompl W).choose
      (Submodule.exists_isCompl W).choose_spec (intToRatChain (TopCat.of S₀) 1 c.1) =
      ⟨intToRatChain (TopCat.of S₀) 1 c.1, hmem⟩ :=
    Submodule.projectionOnto_apply_left (Submodule.exists_isCompl W).choose_spec ⟨_, hmem⟩
  exact congrArg (Kℚ.moduleCatKerHomologyClass (by simp : (ComplexShape.down ℕ).next 1 = 0)) hproj

/-- Rational homology class of a continuous loop `γ : Path x x`. -/
def loopClassℚ {S₀ : Type} [TopologicalSpace S₀] {x : S₀} (γ : Path x x) : H₁ℚ S₀ :=
  intToRatH₁ S₀ (H₁AddEquivHomology (TopCat.of S₀) (loopClass (X := TopCat.of S₀) γ))

lemma loopClassℚ_eq_kerHomologyClass {S₀ : Type} [TopologicalSpace S₀] {x : S₀} (γ : Path x x) :
    loopClassℚ γ =
      ((TauCeti.singularChains ℚ).obj (TopCat.of S₀)).moduleCatKerHomologyClass
        (by simp : (ComplexShape.down ℕ).next 1 = 0)
        ⟨TauCeti.pathChain ℚ γ.toContinuousMap, by
          change ((TauCeti.singularChains ℚ).obj (TopCat.of S₀)).d 1 0
            (TauCeti.pathChain ℚ γ.toContinuousMap) = 0
          rw [TauCeti.singularChains_d_pathChain]
          simp⟩ := by
  rw [loopClassℚ, loopClass_def, intToRatH₁_H₁AddEquivHomology_mk]
  congr 1
  exact Subtype.ext (intToRatChain_simplexChain_one (TopCat.of S₀) _)

@[simp]
lemma loopClassℚ_refl {S₀ : Type} [TopologicalSpace S₀] (x : S₀) :
    loopClassℚ (Path.refl x) = 0 := by
  rw [loopClassℚ, loopClass_refl, map_zero, map_zero]

private lemma loopClassℚ_trans {S₀ : Type} [TopologicalSpace S₀] {x : S₀} (γ δ : Path x x) :
    loopClassℚ (γ.trans δ) = loopClassℚ γ + loopClassℚ δ := by
  rw [loopClassℚ, loopClass_trans, map_add, map_add]; rfl

lemma loopClassℚ_eq_of_homotopic {S₀ : Type} [TopologicalSpace S₀] {x : S₀} {γ γ' : Path x x}
    (h : γ.Homotopic γ') : loopClassℚ γ = loopClassℚ γ' := by
  rw [loopClassℚ, loopClassℚ]
  congr 2
  exact (loopClass_eq_iff (X := TopCat.of S₀) γ γ').2
    (pathChain_sub_mem_boundaries₁_of_homotopy (X := TopCat.of S₀) h.some)

lemma loopClassℚ_symm {S₀ : Type} [TopologicalSpace S₀] {x : S₀} (γ : Path x x) :
    loopClassℚ γ.symm = -loopClassℚ γ := by
  apply eq_neg_of_add_eq_zero_left
  rw [← loopClassℚ_trans, loopClassℚ_eq_of_homotopic (Path.Homotopic.symm_trans γ),
    loopClassℚ_refl]

private lemma loopClassℚ_eq_of_apply_eq {S₀ : Type} [TopologicalSpace S₀] {x y : S₀}
    (γ : Path x x) (γ' : Path y y) (hγ : ∀ t, γ t = γ' t) :
    loopClassℚ γ = loopClassℚ γ' := by
  rw [loopClassℚ, loopClassℚ, loopClass_eq_of_apply_eq (X := TopCat.of S₀) γ γ' hγ]

lemma loopClassℚ_cast {S₀ : Type} [TopologicalSpace S₀] {x x' : S₀} (hx : x' = x)
    (γ : Path x x) : loopClassℚ (γ.cast hx hx) = loopClassℚ γ :=
  loopClassℚ_eq_of_apply_eq _ _ fun _ ↦ rfl

lemma singularHomologyMap_loopClassℚ {S₀ S₁ : Type} [TopologicalSpace S₀] [TopologicalSpace S₁]
    (f : C(S₀, S₁)) {x : S₀} (γ : Path x x) :
    ContinuousMap.singularHomologyMap ℚ 1 f (loopClassℚ γ) =
      loopClassℚ (γ.map f.continuous) := by
  rw [loopClassℚ_eq_kerHomologyClass, loopClassℚ_eq_kerHomologyClass]
  change (HomologicalComplex.homologyMap ((TauCeti.singularChains ℚ).map (TopCat.ofHom f)) 1).hom
      (((TauCeti.singularChains ℚ).obj (TopCat.of S₀)).moduleCatKerHomologyClass
        (by simp : (ComplexShape.down ℕ).next 1 = 0) _) = _
  rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass
    (by simp : (ComplexShape.down ℕ).next 1 = 0)]
  congr 1
  apply Subtype.ext
  exact (TauCeti.singularChains_map_f_pathChain (TopCat.ofHom f) γ.toContinuousMap).trans
    (congrArg (TauCeti.pathChain ℚ) (ContinuousMap.ext fun _ ↦ rfl))

lemma chainsDescℚ_path₁_d {S₀ V : Type} [TopologicalSpace S₀]
    [AddCommGroup V] [Module ℚ V]
    (f : ∀ {y z : S₀}, Path.Homotopic.Quotient y z → V)
    (hf : ∀ {y z w : S₀} (p : Path.Homotopic.Quotient y z) (q : Path.Homotopic.Quotient z w),
      f (p.trans q) = f p + f q)
    (y : ((TauCeti.singularChains ℚ).obj (TopCat.of S₀)).X 2) :
    TauCeti.chainsDesc (k := ℚ) (fun s ↦ f (.mk (path₁ s)))
      (((TauCeti.singularChains ℚ).obj (TopCat.of S₀)).d 2 1 y) = 0 := by
  let X : TopCat.{0} := TopCat.of S₀
  let face : Fin 3 → C(Convexity.StdSimplex ℝ (Fin 2), Convexity.StdSimplex ℝ (Fin 3)) :=
    fun i ↦ ⟨Convexity.StdSimplex.map i.succAbove, Convexity.StdSimplex.continuous_map ℝ _⟩
  let ofI : C(unitInterval, Convexity.StdSimplex ℝ (Fin 2)) :=
    (Convexity.StdSimplex.homeomorphI.symm : C(unitInterval, Convexity.StdSimplex ℝ (Fin 2)))
  let edgePath (i : Fin 3) :
      Path (face i (Convexity.StdSimplex.single 0)) (face i (Convexity.StdSimplex.single 1)) :=
    ⟨(face i).comp ofI, by simp [face, ofI], by simp [face, ofI]⟩
  let imgVal (g : C(Convexity.StdSimplex ℝ (Fin 3), S₀))
      (u v : Convexity.StdSimplex ℝ (Fin 3)) : V :=
    f ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath u v)).map g)
  have hmap_eq : ∀ (g : C(Convexity.StdSimplex ℝ (Fin 3), S₀))
      {u v : Convexity.StdSimplex ℝ (Fin 3)} (γ : Path u v),
      f ((Path.Homotopic.Quotient.mk γ).map g) = imgVal g u v := fun g {u v} γ ↦ by
    dsimp only [imgVal]
    rw [Subsingleton.elim (Path.Homotopic.Quotient.mk γ)
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath u v))]
  have hadd : ∀ (g : C(Convexity.StdSimplex ℝ (Fin 3), S₀))
      (u v w : Convexity.StdSimplex ℝ (Fin 3)),
      imgVal g u v + imgVal g v w = imgVal g u w := fun g u v w ↦ by
    rw [← hmap_eq g ((PathConnectedSpace.somePath u v).trans (PathConnectedSpace.somePath v w))]
    dsimp only [imgVal]
    rw [← hf]
    simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans, Path.map_trans]
  have hδ : ∀ (τ : (TopCat.toSSet.obj X) _⦋2⦌) (i : Fin 3),
      f (.mk (path₁ ((TopCat.toSSet.obj X).δ i τ))) =
        imgVal (X.toSSetObjEquiv _ τ)
          (Convexity.StdSimplex.single (i.succAbove 0))
          (Convexity.StdSimplex.single (i.succAbove 1)) := fun τ i ↦ by
    have hfs : ∀ j : Fin 2, face i (Convexity.StdSimplex.single j) =
        Convexity.StdSimplex.single (i.succAbove j) := fun j ↦
      Convexity.StdSimplex.map_single _ _
    rw [← hfs 0, ← hfs 1, ← hmap_eq _ (edgePath i), ← Path.Homotopic.Quotient.mk_map]
    refine congrArg (fun γ ↦ f (Path.Homotopic.Quotient.mk γ)) ?_
    ext t
    rw [path₁_apply, TopCat.toSSetObjEquiv_δ_apply]
    rfl
  have hlin : TauCeti.chainsDesc (k := ℚ) (fun s ↦ f (.mk (path₁ s))) ∘ₗ
      (((TauCeti.singularChains ℚ).obj X).d 2 1).hom = 0 := by
    refine TauCeti.singularChains_linearMap_ext fun τ ↦ ?_
    rw [LinearMap.comp_apply, TauCeti.singularChains_d_simplexChain (n := 1), Fin.sum_univ_three]
    simp only [map_add, map_zsmul, TauCeti.chainsDesc_simplexChain_one, hδ]
    have h₀₁ : (0 : Fin 3).succAbove 0 = 1 := rfl
    have h₀₂ : (0 : Fin 3).succAbove 1 = 2 := rfl
    have h₁₀ : (1 : Fin 3).succAbove 0 = 0 := rfl
    have h₁₁ : (1 : Fin 3).succAbove 1 = 2 := rfl
    have h₂₀ : (2 : Fin 3).succAbove 0 = 0 := rfl
    have h₂₁ : (2 : Fin 3).succAbove 1 = 1 := rfl
    rw [h₀₁, h₀₂, h₁₀, h₁₁, h₂₀, h₂₁, ← hadd _ (Convexity.StdSimplex.single 0)
      (Convexity.StdSimplex.single 1) (Convexity.StdSimplex.single 2)]
    simp
  exact (LinearMap.congr_fun hlin y).trans (by simp)

/-- Linear map `H₁ℚ S₀ →ₗ[ℚ] V` induced by any additive function `f` on path classes. -/
def liftPathClassℚ {S₀ V : Type} [TopologicalSpace S₀] [AddCommGroup V] [Module ℚ V]
    (f : ∀ {y z : S₀}, Path.Homotopic.Quotient y z → V)
    (hf : ∀ {y z w : S₀} (p : Path.Homotopic.Quotient y z) (q : Path.Homotopic.Quotient z w),
      f (p.trans q) = f p + f q) : H₁ℚ S₀ →ₗ[ℚ] V :=
  let K := (TauCeti.singularChains ℚ).obj (TopCat.of S₀)
  let L : LinearMap.ker (K.d 1 0).hom →ₗ[ℚ] V :=
    (TauCeti.chainsDesc (k := ℚ) (fun s ↦ f (.mk (path₁ s)))).comp
      (LinearMap.ker (K.d 1 0).hom).subtype
  (K.moduleCatKerHomologyClass (by simp : (ComplexShape.down ℕ).next 1 = 0)).liftOfSurjective
    (K.moduleCatKerHomologyClass_surjective (by simp : (ComplexShape.down ℕ).next 1 = 0))
    ⟨L, fun z hz ↦ by
      rw [LinearMap.mem_ker] at hz ⊢
      have hbd : ∃ y : K.X 2, K.d 2 1 y = z.1 := by
        have hzero : K.moduleCatKerHomologyClass
            (by simp : (ComplexShape.down ℕ).next 1 = 0) z = 0 := hz
        rw [K.moduleCatKerHomologyClass_eq_moduleCatHomologyClass] at hzero
        exact (K.moduleCatHomologyClass_eq_zero_iff _ _ _
          (by simp : (ComplexShape.down ℕ).prev 1 = 2) z).mp hzero
      obtain ⟨y, hy⟩ := hbd
      change TauCeti.chainsDesc (k := ℚ) (fun s ↦ f (.mk (path₁ s))) z.1 = 0
      rw [← hy]
      exact chainsDescℚ_path₁_d f hf y⟩

lemma liftPathClassℚ_kerHomologyClass {S₀ V : Type} [TopologicalSpace S₀]
    [AddCommGroup V] [Module ℚ V]
    (f : ∀ {y z : S₀}, Path.Homotopic.Quotient y z → V)
    (hf : ∀ {y z w : S₀} (p : Path.Homotopic.Quotient y z) (q : Path.Homotopic.Quotient z w),
      f (p.trans q) = f p + f q)
    (z : LinearMap.ker (((TauCeti.singularChains ℚ).obj (TopCat.of S₀)).d 1 0).hom) :
    liftPathClassℚ f hf
      (((TauCeti.singularChains ℚ).obj (TopCat.of S₀)).moduleCatKerHomologyClass
        (by simp : (ComplexShape.down ℕ).next 1 = 0) z) =
      TauCeti.chainsDesc (k := ℚ) (fun s ↦ f (.mk (path₁ s))) z.1 := by
  dsimp only [liftPathClassℚ]
  rw [LinearMap.equivOfSurjective_apply]
  rfl

lemma liftPathClassℚ_intToRatH₁ {S₀ V : Type} [TopologicalSpace S₀]
    [AddCommGroup V] [Module ℚ V]
    (f : ∀ {y z : S₀}, Path.Homotopic.Quotient y z → V)
    (hf : ∀ {y z w : S₀} (p : Path.Homotopic.Quotient y z) (q : Path.Homotopic.Quotient z w),
      f (p.trans q) = f p + f q)
    (c : ((TauCeti.singularChains ℤ).obj (TopCat.of S₀)).homology 1) :
    liftPathClassℚ f hf (intToRatH₁ S₀ c) =
      H₁.liftPathClass hf ((H₁AddEquivHomology (TopCat.of S₀)).symm c) := by
  obtain ⟨c', rfl⟩ := (H₁AddEquivHomology (TopCat.of S₀)).surjective c
  obtain ⟨z, rfl⟩ := H₁.mk_surjective c'
  rw [intToRatH₁_H₁AddEquivHomology_mk, liftPathClassℚ_kerHomologyClass,
    AddEquiv.symm_apply_apply, H₁.liftPathClass_mk]
  have hlin : (TauCeti.chainsDesc (k := ℚ) (fun s ↦ f (.mk (path₁ s)))).restrictScalars ℤ ∘ₗ
      intToRatChain (TopCat.of S₀) 1 =
      TauCeti.chainsDesc (k := ℤ) (fun s ↦ f (.mk (path₁ s))) := by
    refine TauCeti.singularChains_linearMap_ext fun s ↦ ?_
    simp [intToRatChain_simplexChain_one]
  exact LinearMap.congr_fun hlin z.1

@[simp]
lemma liftPathClassℚ_loopClassℚ {S₀ V : Type} [TopologicalSpace S₀]
    [AddCommGroup V] [Module ℚ V]
    (f : ∀ {y z : S₀}, Path.Homotopic.Quotient y z → V)
    (hf : ∀ {y z w : S₀} (p : Path.Homotopic.Quotient y z) (q : Path.Homotopic.Quotient z w),
      f (p.trans q) = f p + f q)
    {x : S₀} (γ : Path x x) :
    liftPathClassℚ f hf (loopClassℚ γ) = f (.mk γ) := by
  rw [loopClassℚ, liftPathClassℚ_intToRatH₁, AddEquiv.symm_apply_apply, H₁.liftPathClass_loopClass]

/-- Rational homology period homomorphism `H₁(M; ℚ) →ₗ[ℚ] F` of a closed `1`-form `φ`. -/
def homologyPeriodHomℚ {E H : Type*} {M F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℚ F]
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [CompleteSpace F]
    (φ : TauCeti.RoughForm I M F 1) : H₁ℚ M →ₗ[ℚ] F :=
  liftPathClassℚ (fun q ↦ TauCeti.pathClassIntegral φ q)
    (fun p q ↦ TauCeti.pathClassIntegral_trans p q)

lemma homologyPeriodHomℚ_intToRatH₁ {E H : Type*} {M F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℚ F]
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [CompleteSpace F]
    (φ : TauCeti.RoughForm I M F 1)
    (c : ((TauCeti.singularChains ℤ).obj (TopCat.of M)).homology 1) :
    homologyPeriodHomℚ φ (intToRatH₁ M c) = TauCeti.homologyPeriodHom φ c := by
  obtain ⟨c', rfl⟩ := (H₁AddEquivHomology (TopCat.of M)).surjective c
  obtain ⟨z, rfl⟩ := H₁.mk_surjective c'
  rw [TauCeti.homologyPeriodHom_H₁AddEquivHomology_mk, intToRatH₁_H₁AddEquivHomology_mk,
    homologyPeriodHomℚ, liftPathClassℚ_kerHomologyClass]
  have hlin : (TauCeti.chainsDesc (k := ℚ)
      (fun s ↦ TauCeti.pathClassIntegral φ (.mk (path₁ s)))).restrictScalars ℤ ∘ₗ
      intToRatChain (TopCat.of M) 1 =
      TauCeti.chainsDesc (k := ℤ) (fun s ↦ TauCeti.pathClassIntegral φ (.mk (path₁ s))) := by
    refine TauCeti.singularChains_linearMap_ext fun s ↦ ?_
    simp [intToRatChain_simplexChain_one]
  exact LinearMap.congr_fun hlin z.1

/-- Vanishing of `homologyPeriodHomℚ φ` implies vanishing of `TauCeti.homologyPeriodHom φ` on
`H₁(M; ℤ)` (and hence exactness of `φ`). -/
theorem homologyPeriodHom_eq_zero_of_homologyPeriodHomℚ_eq_zero {E H : Type*} {M F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℚ F]
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [CompleteSpace F]
    {φ : TauCeti.RoughForm I M F 1} (h : homologyPeriodHomℚ φ = 0) :
    TauCeti.homologyPeriodHom φ = 0 := by
  ext c
  rw [← homologyPeriodHomℚ_intToRatH₁ φ c, h, LinearMap.zero_apply, AddMonoidHom.zero_apply]

/-- Rational first-homology period map `H₁(S₀; ℚ) →ₗ[ℚ] ℂ` of a `TranslationStructure`. -/
def translationHomologyPeriod {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀]
    [ConnectedSpace S₀] [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
    {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
    (α : TranslationStructure S₀ p₀ κ) : H₁ℚ S₀ →ₗ[ℚ] ℂ :=
  liftPathClassℚ (fun q ↦ translationPathPeriod α q)
    (fun p q ↦ translationPathPeriod_trans α p q)

@[simp]
lemma translationHomologyPeriod_loopClassℚ {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀]
    [CompactSpace S₀] [ConnectedSpace S₀] [ChartedSpace ℂ S₀]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
    {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
    (α : TranslationStructure S₀ p₀ κ) {x : S₀} (γ : Path x x) :
    translationHomologyPeriod α (loopClassℚ γ) = translationPathPeriod α (.mk γ) :=
  liftPathClassℚ_loopClassℚ _ _ γ

lemma translationHomologyPeriod_singularHomologyMap_of_diffeo {S₀ : Type} [TopologicalSpace S₀]
    [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] [ChartedSpace ℂ S₀]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
    {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
    {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α₁.realCovector x v)
    (c : H₁ℚ S₀) :
    translationHomologyPeriod α₂ (ContinuousMap.singularHomologyMap ℚ 1 ⟨f, f.continuous⟩ c) =
      translationHomologyPeriod α₁ c := by
  set K := (TauCeti.singularChains ℚ).obj (TopCat.of S₀)
  obtain ⟨z, rfl⟩ := K.moduleCatKerHomologyClass_surjective
    (by simp : (ComplexShape.down ℕ).next 1 = 0) c
  change translationHomologyPeriod α₂
      ((HomologicalComplex.homologyMap ((TauCeti.singularChains ℚ).map
        (TopCat.ofHom ⟨f, f.continuous⟩)) 1).hom
        (K.moduleCatKerHomologyClass (by simp : (ComplexShape.down ℕ).next 1 = 0) z)) =
    translationHomologyPeriod α₁
      (K.moduleCatKerHomologyClass (by simp : (ComplexShape.down ℕ).next 1 = 0) z)
  rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass
      (by simp : (ComplexShape.down ℕ).next 1 = 0),
    translationHomologyPeriod, translationHomologyPeriod,
    liftPathClassℚ_kerHomologyClass, liftPathClassℚ_kerHomologyClass]
  have hlin : TauCeti.chainsDesc (k := ℚ) (fun s ↦ translationPathPeriod α₂ (.mk (path₁ s))) ∘ₗ
      (((TauCeti.singularChains ℚ).map (TopCat.ofHom ⟨f, f.continuous⟩)).f 1).hom =
      TauCeti.chainsDesc (k := ℚ) (fun s ↦ translationPathPeriod α₁ (.mk (path₁ s))) := by
    refine TauCeti.singularChains_linearMap_ext fun s ↦ ?_
    rw [LinearMap.comp_apply, TauCeti.singularChains_map_f_simplexChain,
      TauCeti.chainsDesc_simplexChain_one, TauCeti.chainsDesc_simplexChain_one,
      ← translationPathPeriod_map_eq_of_diffeo f hfω (.mk (path₁ s)),
      ← Path.Homotopic.Quotient.mk_map]
    refine translationPathPeriod_mk_eq_of_apply_eq α₂ _ _ fun t ↦ ?_
    conv_lhs => rw [← simplex₁_path₁ s]
    rw [toSSet_map_app_simplex₁, path₁_simplex₁_apply]
    rfl
  exact LinearMap.congr_fun hlin z.1

end RationalFirstHomology

/-! ### 3. Algebraic relative homology model `RelHomology S₀ m` -/

section RelativeHomologyModel

/-- Submodule of zero-sum rational `m`-tuples `{(v : Fin m → ℚ) | ∑ i, v i = 0}`. -/
def ZeroSumSubmodule (m : ℕ) : Submodule ℚ (Fin m → ℚ) :=
  LinearMap.ker (Fintype.linearCombination ℚ (fun _ : Fin m ↦ (1 : ℚ)))

lemma mem_zeroSumSubmodule_iff {m : ℕ} {v : Fin m → ℚ} :
    v ∈ ZeroSumSubmodule m ↔ ∑ i : Fin m, v i = 0 := by
  simp [ZeroSumSubmodule, Fintype.linearCombination_apply]

lemma finrank_zeroSumSubmodule {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank ℚ (ZeroSumSubmodule m) = m - 1 := by
  let L : (Fin m → ℚ) →ₗ[ℚ] ℚ := Fintype.linearCombination ℚ (fun _ : Fin m ↦ (1 : ℚ))
  have hsurj : LinearMap.range L = ⊤ := by
    rw [eq_top_iff]
    intro q _
    refine ⟨Pi.single ⟨0, hm⟩ q, ?_⟩
    simp [L, Fintype.linearCombination_apply]
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  change Module.finrank ℚ (LinearMap.ker L) = m - 1
  omega

/-- Algebraic model of the rational relative homology group `H₁(S₀, P₀; ℚ)` for `m` marked points:
`H₁(S₀; ℚ) × {v : Fin m → ℚ | ∑ i, v i = 0}`. -/
abbrev RelHomology (S₀ : Type) [TopologicalSpace S₀] (m : ℕ) : Type :=
  H₁ℚ S₀ × ZeroSumSubmodule m

theorem finrank_relHomology {S₀ : Type} [TopologicalSpace S₀] {g m : ℕ} (hm : 1 ≤ m)
    (hfin : Module.Finite ℚ (H₁ℚ S₀)) (hdim : Module.finrank ℚ (H₁ℚ S₀) = 2 * g) :
    Module.finrank ℚ (RelHomology S₀ m) = abelianPeriodDim g m ∧
      Module.Finite ℚ (RelHomology S₀ m) := by
  have _ : Module.Finite ℚ (H₁ℚ S₀) := hfin
  refine ⟨?_, inferInstance⟩
  rw [Module.finrank_prod, hdim, finrank_zeroSumSubmodule hm, abelianPeriodDim_def]
  omega

/-- Chosen continuous paths from the first marked point `p₀ ⟨0, hm⟩` to each marked point `p₀ i`. -/
def basePath {S₀ : Type} [TopologicalSpace S₀] [PathConnectedSpace S₀]
    {m : ℕ} (hm : 1 ≤ m) (p₀ : Fin m → S₀) (i : Fin m) : Path (p₀ ⟨0, hm⟩) (p₀ i) :=
  PathConnectedSpace.somePath (p₀ ⟨0, hm⟩) (p₀ i)

/-- Relative homology class of a continuous path `γ : Path (p₀ i) (p₀ j)` between marked points. -/
def relClass {S₀ : Type} [TopologicalSpace S₀] [PathConnectedSpace S₀]
    {m : ℕ} (hm : 1 ≤ m) (p₀ : Fin m → S₀) {i j : Fin m} (γ : Path (p₀ i) (p₀ j)) :
    RelHomology S₀ m :=
  (loopClassℚ ((basePath hm p₀ i).trans (γ.trans (basePath hm p₀ j).symm)),
    ⟨(Pi.single j (1 : ℚ) : Fin m → ℚ) - (Pi.single i (1 : ℚ) : Fin m → ℚ), by
      rw [mem_zeroSumSubmodule_iff]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, sub_self]⟩)

/-- Relative period pairing `RelHomology S₀ m →ₗ[ℚ] ℂ` of a `TranslationStructure`. -/
def relPeriod {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀]
    [ConnectedSpace S₀] [PathConnectedSpace S₀] [ChartedSpace ℂ S₀]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
    {m : ℕ} (hm : 1 ≤ m) (p₀ : Fin m → S₀) {κ : Fin m → ℕ}
    (α : TranslationStructure S₀ p₀ κ) : RelHomology S₀ m →ₗ[ℚ] ℂ where
  toFun z := translationHomologyPeriod α z.1 +
    ∑ k : Fin m, (z.2.1 k : ℂ) * translationPathPeriod α (.mk (basePath hm p₀ k))
  map_add' z₁ z₂ := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add, Pi.add_apply, Rat.cast_add,
      add_mul, Finset.sum_add_distrib]
    ring
  map_smul' q z := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, Rat.cast_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply, Rat.smul_def,
      mul_add]

/-- On `relClass hm p₀ γ`, `relPeriod` recovers `translationPathPeriod α (.mk γ)`. -/
@[simp]
theorem relPeriod_relClass {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀]
    [ConnectedSpace S₀] [PathConnectedSpace S₀] [ChartedSpace ℂ S₀]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
    {m : ℕ} (hm : 1 ≤ m) (p₀ : Fin m → S₀) {κ : Fin m → ℕ}
    (α : TranslationStructure S₀ p₀ κ) {i j : Fin m} (γ : Path (p₀ i) (p₀ j)) :
    relPeriod hm p₀ α (relClass hm p₀ γ) = translationPathPeriod α (.mk γ) := by
  simp only [relPeriod, relClass, LinearMap.coe_mk, AddHom.coe_mk,
    translationHomologyPeriod_loopClassℚ, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, translationPathPeriod_trans, translationPathPeriod_symm,
    Pi.sub_apply, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  have hsum : ∀ k₀ : Fin m, ∑ k : Fin m, (((Pi.single k₀ (1 : ℚ) : Fin m → ℚ) k : ℚ) : ℂ) *
      translationPathPeriod α (.mk (basePath hm p₀ k)) =
      translationPathPeriod α (.mk (basePath hm p₀ k₀)) := by
    intro k₀
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro k _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  rw [hsum j, hsum i]
  ring

/-- Induced `ℚ`-linear endomorphism of `RelHomology S₀ m` associated to a continuous map fixing
every marked point `p₀ i`. -/
def relMap {S₀ : Type} [TopologicalSpace S₀] [PathConnectedSpace S₀]
    {m : ℕ} (hm : 1 ≤ m) (p₀ : Fin m → S₀)
    (f : C(S₀, S₀)) (hf : ∀ i, f (p₀ i) = p₀ i) :
    RelHomology S₀ m →ₗ[ℚ] RelHomology S₀ m where
  toFun z :=
    (ContinuousMap.singularHomologyMap ℚ 1 f z.1 +
      ∑ k : Fin m, z.2.1 k • loopClassℚ
        ((((basePath hm p₀ k).map f.continuous).cast (hf ⟨0, hm⟩).symm (hf k).symm).trans
          (basePath hm p₀ k).symm),
      z.2)
  map_add' z₁ z₂ := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add, Pi.add_apply, add_smul,
        Finset.sum_add_distrib]
      abel
    · rfl
  map_smul' q z := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul, mul_smul, Finset.smul_sum, smul_add, RingHom.id_apply]
    · rfl

/-- Naturality of `relClass` under `relMap`. -/
theorem relMap_relClass {S₀ : Type} [TopologicalSpace S₀] [PathConnectedSpace S₀]
    {m : ℕ} (hm : 1 ≤ m) (p₀ : Fin m → S₀)
    (f : C(S₀, S₀)) (hf : ∀ i, f (p₀ i) = p₀ i) {i j : Fin m} (γ : Path (p₀ i) (p₀ j)) :
    relMap hm p₀ f hf (relClass hm p₀ γ) =
      relClass hm p₀ ((γ.map f.continuous).cast (hf i).symm (hf j).symm) := by
  let δ (k : Fin m) : Path (p₀ ⟨0, hm⟩) (p₀ ⟨0, hm⟩) :=
    (((basePath hm p₀ k).map f.continuous).cast (hf ⟨0, hm⟩).symm (hf k).symm).trans
      (basePath hm p₀ k).symm
  have hsum : ∀ k₀ : Fin m,
      ∑ k : Fin m, (Pi.single k₀ (1 : ℚ) : Fin m → ℚ) k • loopClassℚ (δ k) = loopClassℚ (δ k₀) := by
    intro k₀
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro k _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  ext
  · simp only [relMap, relClass, LinearMap.coe_mk, AddHom.coe_mk,
      singularHomologyMap_loopClassℚ, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    change loopClassℚ (((basePath hm p₀ i).trans (γ.trans (basePath hm p₀ j).symm)).map
        f.continuous) + (∑ k, (Pi.single j (1 : ℚ) : Fin m → ℚ) k • loopClassℚ (δ k) -
          ∑ k, (Pi.single i (1 : ℚ) : Fin m → ℚ) k • loopClassℚ (δ k)) = _
    rw [hsum j, hsum i]
    set L : Path (p₀ ⟨0, hm⟩) (p₀ ⟨0, hm⟩) :=
      (((basePath hm p₀ i).trans (γ.trans (basePath hm p₀ j).symm)).map f.continuous).cast
        (hf ⟨0, hm⟩).symm (hf ⟨0, hm⟩).symm
    have hL : loopClassℚ (((basePath hm p₀ i).trans (γ.trans (basePath hm p₀ j).symm)).map
        f.continuous) = loopClassℚ L := (loopClassℚ_cast _ _).symm
    rw [hL, sub_eq_add_neg, ← loopClassℚ_symm, add_comm (loopClassℚ (δ j)), ← add_assoc,
      add_comm (loopClassℚ L), ← loopClassℚ_trans, ← loopClassℚ_trans]
    apply loopClassℚ_eq_of_homotopic
    have hq : Path.Homotopic.Quotient.mk (((δ i).symm.trans L).trans (δ j)) =
        Path.Homotopic.Quotient.mk
          ((basePath hm p₀ i).trans
            (((γ.map f.continuous).cast (hf i).symm (hf j).symm).trans
              (basePath hm p₀ j).symm)) := by
      have hL_eq : L =
          (((basePath hm p₀ i).map f.continuous).cast (hf ⟨0, hm⟩).symm (hf i).symm).trans
            (((γ.map f.continuous).cast (hf i).symm (hf j).symm).trans
              (((basePath hm p₀ j).map f.continuous).cast (hf ⟨0, hm⟩).symm (hf j).symm).symm) := by
        ext t; simp [L, Path.trans_apply]
      have hrev : ∀ {u v w : S₀} (p : Path.Homotopic.Quotient u v)
          (q : Path.Homotopic.Quotient v w), (p.trans q).symm = q.symm.trans p.symm := by
        intro u v w p q
        have h1 : (p.trans q).symm =
            (p.trans q).symm.trans ((p.trans (q.trans q.symm)).trans p.symm) := by
          rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl,
            Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
        rw [h1]
        have h2 : (p.trans q).symm.trans ((p.trans (q.trans q.symm)).trans p.symm) =
            ((p.trans q).symm.trans (p.trans q)).trans (q.symm.trans p.symm) := by
          simp only [Path.Homotopic.Quotient.trans_assoc]
        rw [h2, Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      rw [hL_eq]
      dsimp only [δ]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      set pi := Path.Homotopic.Quotient.mk
        (((basePath hm p₀ i).map f.continuous).cast (hf ⟨0, hm⟩).symm (hf i).symm)
      set pj := Path.Homotopic.Quotient.mk
        (((basePath hm p₀ j).map f.continuous).cast (hf ⟨0, hm⟩).symm (hf j).symm)
      set bi := Path.Homotopic.Quotient.mk (basePath hm p₀ i)
      set bj := Path.Homotopic.Quotient.mk (basePath hm p₀ j)
      set pg := Path.Homotopic.Quotient.mk
        ((γ.map f.continuous).cast (hf i).symm (hf j).symm)
      have hbi : bi.symm.symm = bi := by
        dsimp only [bi]
        rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
      calc ((pi.trans bi.symm).symm.trans (pi.trans (pg.trans pj.symm))).trans (pj.trans bj.symm)
          = ((bi.trans pi.symm).trans (pi.trans (pg.trans pj.symm))).trans (pj.trans bj.symm) := by
              rw [hrev, hbi]
        _ = bi.trans ((pi.symm.trans pi).trans (pg.trans ((pj.symm.trans pj).trans bj.symm))) := by
              simp only [Path.Homotopic.Quotient.trans_assoc]
        _ = bi.trans (pg.trans bj.symm) := by
              rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
                Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    exact Quotient.exact hq
  · rfl

/-- Naturality of `relPeriod` under a marked `C^1`-diffeomorphism pulling back `α₂` to `α₁`. -/
theorem relPeriod_relMap_of_diffeo {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀]
    [CompactSpace S₀] [ConnectedSpace S₀] [PathConnectedSpace S₀] [ChartedSpace ℂ S₀]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
    {m : ℕ} (hm : 1 ≤ m) (p₀ : Fin m → S₀) {κ : Fin m → ℕ}
    {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hfp : ∀ i, f (p₀ i) = p₀ i)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α₁.realCovector x v)
    (z : RelHomology S₀ m) :
    relPeriod hm p₀ α₂ (relMap hm p₀ ⟨f, f.continuous⟩ hfp z) = relPeriod hm p₀ α₁ z := by
  simp only [relPeriod, relMap, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul,
    translationHomologyPeriod_singularHomologyMap_of_diffeo f hfω,
    translationHomologyPeriod_loopClassℚ, Rat.smul_def]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_add, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    translationPathPeriod_trans, translationPathPeriod_symm, Path.Homotopic.Quotient.mk_cast,
    translationPathPeriod_cast, Path.Homotopic.Quotient.mk_map,
    translationPathPeriod_map_eq_of_diffeo f hfω]
  ring

end RelativeHomologyModel

/-! ### 4. Period-chart basis of `RelHomology` and generic $\mathbb{Q}$-independence -/

section PeriodChartBasisAndRigidity

/-- Any tuple of `C^1` curves `γ : Fin d → (ℝ → S₀)` realizing a period chart `e` on a nonempty
open set `U ⊆ e.source` yields a $\mathbb{Q}$-linearly independent family in `RelHomology S₀ m`. -/
theorem linearIndependent_relClass_of_periodChart {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀]
    [CompactSpace S₀] [ConnectedSpace S₀] [PathConnectedSpace S₀] [ChartedSpace ℂ S₀]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
    {X : Type*} [TopologicalSpace X] {d m : ℕ} (hm : 1 ≤ m) {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
    (e : OpenPartialHomeomorph X (PeriodSpace d)) {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty)
    (hUs : U ⊆ e.source) (β : U → TranslationStructure S₀ p₀ κ)
    (γ : Fin d → (ℝ → S₀)) (i₀ i₁ : Fin d → Fin m)
    (hγ : ∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ j) ∧ γ j 0 = p₀ (i₀ j) ∧ γ j 1 = p₀ (i₁ j))
    (hper : ∀ (y : U) (j : Fin d), periodSpaceToComplex d (e y) j = (β y).pathPeriod (γ j)) :
    LinearIndependent ℚ (fun j : Fin d ↦
      relClass hm p₀ (⟨⟨fun t : unitInterval ↦ γ j t,
        ((hγ j).1.continuous).comp continuous_subtype_val⟩,
        (hγ j).2.1, (hγ j).2.2⟩ : Path (p₀ (i₀ j)) (p₀ (i₁ j)))) := by
  let γp (j : Fin d) : Path (p₀ (i₀ j)) (p₀ (i₁ j)) :=
    ⟨⟨fun t : unitInterval ↦ γ j t, ((hγ j).1.continuous).comp continuous_subtype_val⟩,
      (hγ j).2.1, (hγ j).2.2⟩
  rw [Fintype.linearIndependent_iff]
  intro q hq
  have hre : ∀ y ∈ U, ∑ j : Fin d, (q j : ℝ) * (e y).1 j = 0 := by
    intro y hy
    have h0 := congrArg (relPeriod hm p₀ (β ⟨y, hy⟩)) hq
    rw [map_sum, map_zero] at h0
    have hre0 := congrArg Complex.re h0
    rw [Complex.zero_re, Complex.re_sum] at hre0
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hre0
    rw [map_smul, relPeriod_relClass,
      translationPathPeriod_eq_pathPeriod (β ⟨y, hy⟩) (hγ j).1 (γp j) (fun _ ↦ rfl),
      ← hper ⟨y, hy⟩ j, Rat.smul_def, Complex.mul_re]
    simp
  obtain ⟨x₀, hx₀U⟩ := hUne
  have hopen : IsOpen (e '' U) := e.isOpen_image_of_subset_source hUo hUs
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopen (e x₀) ⟨x₀, hx₀U, rfl⟩
  intro j₀
  let p₁ : PeriodSpace d := ((e x₀).1 + (ε / 2) • Pi.single j₀ (1 : ℝ), (e x₀).2)
  have hp₁ : p₁ ∈ Metric.ball (e x₀) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ ε / 2),
      Pi.norm_single, norm_one, mul_one]
    linarith
  obtain ⟨x₁, hx₁U, hx₁eq⟩ := hball hp₁
  have h0 := hre x₀ hx₀U
  have h1 := hre x₁ hx₁U
  rw [hx₁eq] at h1
  have hsub : (∑ j : Fin d, (q j : ℝ) * p₁.1 j) - (∑ j : Fin d, (q j : ℝ) * (e x₀).1 j) = 0 := by
    linarith
  rw [← Finset.sum_sub_distrib] at hsub
  have hterm : ∑ j : Fin d, ((q j : ℝ) * p₁.1 j - (q j : ℝ) * (e x₀).1 j) =
      (q j₀ : ℝ) * (ε / 2) := by
    rw [Finset.sum_eq_single j₀]
    · simp [p₁]; ring
    · intro j _ hne; simp [p₁, Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  rw [hterm] at hsub
  have hqR : (q j₀ : ℝ) = 0 := (mul_eq_zero.mp hsub).resolve_right (by linarith)
  exact_mod_cast hqR

/-- Any period chart `(e, U, β, γ)` on an admissible genus-`g` Abelian stratum with `m` marked
points produces a `ℚ`-basis of `RelHomology S₀ m`. -/
def periodChartRelBasis {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀]
    [CompactSpace S₀] [ConnectedSpace S₀] [PathConnectedSpace S₀] [ChartedSpace ℂ S₀]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
    {X : Type*} [TopologicalSpace X] {g m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
    (hp₀ : Function.Injective p₀) (hadm : IsAdmissibleAbelianStratum g κ)
    (e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)))
    {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) (hUs : U ⊆ e.source)
    (β : U → TranslationStructure S₀ p₀ κ)
    (γ : Fin (abelianPeriodDim g m) → (ℝ → S₀))
    (i₀ i₁ : Fin (abelianPeriodDim g m) → Fin m)
    (hγ : ∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ j) ∧ γ j 0 = p₀ (i₀ j) ∧ γ j 1 = p₀ (i₁ j))
    (hper : ∀ (y : U) (j : Fin (abelianPeriodDim g m)),
      periodSpaceToComplex (abelianPeriodDim g m) (e y) j = (β y).pathPeriod (γ j)) :
    Basis (Fin (abelianPeriodDim g m)) ℚ (RelHomology S₀ m) := by
  let x₀ : X := hUne.some
  have hx₀U : x₀ ∈ U := hUne.some_mem
  have hH₁ := finrank_singularHomology_one_of_translationStructure hp₀ hadm (β ⟨x₀, hx₀U⟩)
  have hRel := finrank_relHomology hadm.2.1 hH₁.2 hH₁.1
  have _ : Module.Finite ℚ (RelHomology S₀ m) := hRel.2
  have _ : Nonempty (Fin (abelianPeriodDim g m)) :=
    ⟨⟨0, by rw [abelianPeriodDim_def]; have := hadm.1; have := hadm.2.1; omega⟩⟩
  exact basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_relClass_of_periodChart hadm.2.1 e hUo ⟨x₀, hx₀U⟩ hUs β γ i₀ i₁ hγ hper)
    (by rw [Fintype.card_fin, hRel.1])

/-- If two translation structures have the same real part of `relPeriod` on every element of a
`ℚ`-basis of `RelHomology S₀ m`, then their real relative periods agree everywhere. -/
theorem re_relPeriod_eq_of_eq_on_basis {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀]
    [CompactSpace S₀] [ConnectedSpace S₀] [PathConnectedSpace S₀] [ChartedSpace ℂ S₀]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
    {m d : ℕ} (hm : 1 ≤ m) {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
    (b : Basis (Fin d) ℚ (RelHomology S₀ m))
    {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (heq : ∀ j : Fin d, (relPeriod hm p₀ α₁ (b j)).re = (relPeriod hm p₀ α₂ (b j)).re)
    (z : RelHomology S₀ m) :
    (relPeriod hm p₀ α₁ z).re = (relPeriod hm p₀ α₂ z).re := by
  have hz : z = ∑ j : Fin d, b.repr z j • b j := (b.sum_repr z).symm
  rw [hz, map_sum, map_sum, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, Rat.smul_def, Rat.smul_def, Complex.mul_re, Complex.mul_re]
  simp [heq j]

/-- Lebesgue-almost every point `p : PeriodSpace d` has $\mathbb{Q}$-linearly independent complex
period coordinates `periodSpaceToComplex d p : Fin d → ℂ`. -/
theorem ae_linearIndependent_periodSpaceToComplex (d : ℕ) :
    ∀ᵐ p : PeriodSpace d ∂volume, LinearIndependent ℚ (periodSpaceToComplex d p) := by
  have _ : (volume : Measure (PeriodSpace d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let S : (Fin d → ℚ) → Set (PeriodSpace d) := fun q ↦
    {p | ∑ j : Fin d, (q j : ℝ) * p.1 j = 0}
  have hnull : ∀ q : Fin d → ℚ, q ≠ 0 → volume (S q) = 0 := by
    intro q hq
    let L : PeriodSpace d →ₗ[ℝ] ℝ :=
      { toFun p := ∑ j : Fin d, (q j : ℝ) * p.1 j
        map_add' p₁ p₂ := by
          simp only [Prod.fst_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' r p := by
          simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring }
    have hker : S q = (LinearMap.ker L : Set (PeriodSpace d)) := rfl
    have hne : LinearMap.ker L ≠ ⊤ := by
      intro htop
      apply hq
      funext j₀
      have hmem : ((Pi.single j₀ (1 : ℝ), (0 : Fin d → ℝ)) : PeriodSpace d) ∈ LinearMap.ker L := by
        rw [htop]; trivial
      rw [LinearMap.mem_ker] at hmem
      have heval : L (Pi.single j₀ (1 : ℝ), 0) = (q j₀ : ℝ) := by
        change ∑ j : Fin d, (q j : ℝ) * (Pi.single j₀ (1 : ℝ) : Fin d → ℝ) j = (q j₀ : ℝ)
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [heval] at hmem
      exact_mod_cast hmem
    rw [hker]
    exact Measure.addHaar_submodule volume (LinearMap.ker L) hne
  have hsub : {p : PeriodSpace d | ¬ LinearIndependent ℚ (periodSpaceToComplex d p)} ⊆
      ⋃ (q : Fin d → ℚ) (_ : q ≠ 0), S q := by
    intro p hp
    rw [Set.mem_ofPred_eq, Fintype.linearIndependent_iff] at hp
    push Not at hp
    obtain ⟨q, hqsum, j₀, hqj₀⟩ := hp
    refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨fun h0 ↦ hqj₀ (congrFun h0 j₀), ?_⟩⟩
    have hre := congrArg Complex.re hqsum
    rw [Complex.zero_re, Complex.re_sum] at hre
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hre
    rw [Rat.smul_def, Complex.mul_re]
    simp
  rw [Filter.eventually_iff, mem_ae_iff]
  refine measure_mono_null hsub ?_
  exact measure_iUnion_null fun q ↦ measure_iUnion_null fun hq ↦ hnull q hq

/-- Two rational matrices acting identically on a $\mathbb{Q}$-linearly independent complex vector
`p : Fin d → ℂ` must be equal. -/
theorem matrix_eq_of_linearIndependent_period {d : ℕ} {p : Fin d → ℂ}
    (hp : LinearIndependent ℚ p) {M N : Matrix (Fin d) (Fin d) ℚ}
    (h : ∀ j : Fin d, ∑ k : Fin d, (M j k : ℂ) * p k = ∑ k : Fin d, (N j k : ℂ) * p k) :
    M = N := by
  ext j k
  have h0 : ∑ l : Fin d, (M j l - N j l) • p l = 0 := by
    have hsub : (∑ l : Fin d, (M j l : ℂ) * p l) - (∑ l : Fin d, (N j l : ℂ) * p l) = 0 :=
      sub_eq_zero.mpr (h j)
    rw [← Finset.sum_sub_distrib] at hsub
    refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hsub
    rw [Rat.smul_def, Rat.cast_sub, sub_mul]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hp (fun l ↦ M j l - N j l) h0 k)

end PeriodChartBasisAndRigidity

end Dynamics
