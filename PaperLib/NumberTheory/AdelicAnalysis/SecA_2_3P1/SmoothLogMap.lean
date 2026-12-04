module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_3P1.InfiniteUnits
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.Algebra.Subgroup
public import TauCeti.Geometry.Manifold.Algebra.TypeTags
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.Submersion.Basic

import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Smooth Lie Group Structure and Submersion Property of the Archimedean Logarithm

For a number field `K`, the continuous multiplicative splitting
`mixedUnitsEquiv K : (InfiniteAdeleRing K)ˣ ≃ₜ* MixedUnits K` identifies the infinite idele group
`GL₁(𝔸_{K, ∞}) = (InfiniteAdeleRing K)ˣ` with the finite product of real and complex unit groups
`({w // w.IsReal} → ℝˣ) × ({w // w.IsComplex} → ℂˣ)`. Pulling back the product `C^ω` Lie group
structure along `mixedUnitsEquiv K` makes `(InfiniteAdeleRing K)ˣ` a `C^ω` Lie group modelled on
the boundaryless product model `mixedArchModel K`.

With respect to this `C^ω` Lie group structure:
* the exponential section `expSectionFun K : (InfinitePlace K → ℝ) → (InfiniteAdeleRing K)ˣ` is
  `C^ω`;
* the archimedean logarithm map `logMapFun K : (InfiniteAdeleRing K)ˣ → (InfinitePlace K → ℝ)` is a
  proper `C^ω` submersion (its differential splits at every point via the translated exponential
  section `y ↦ g * expSectionFun K y`);
* the kernel `logKer K = ker (logMapMonoidHom K)` is a compact embedded `C^ω` Lie subgroup of
  `(InfiniteAdeleRing K)ˣ`, modelled on `compactLogKernelModel K` and `C^ω`-diffeomorphic as a Lie
  group to
  `CompactLogKernel K = ({w // w.IsReal} → rootsOfUnity 2 ℝ) × ({w // w.IsComplex} → Circle)`.

## Main definitions

* `NumberField.AdelicAnalysis.instLieGroupPi`: finite products of `C^n` Lie groups are `C^n` Lie
  groups modelled on `ModelWithCorners.pi`.
* `NumberField.AdelicAnalysis.mixedArchModel`: boundaryless `C^ω` model with corners for
  `MixedUnits K` and `(InfiniteAdeleRing K)ˣ`.
* `NumberField.AdelicAnalysis.mixedUnitsDiffeomorph`: `C^ω` diffeomorphism
  `(InfiniteAdeleRing K)ˣ ≃ₘ^ω MixedUnits K` underlying `mixedUnitsEquiv K`.
* `NumberField.AdelicAnalysis.compactLogKernelModel`: boundaryless `C^ω` model with corners for
  `CompactLogKernel K` and `logKer K`.
* `NumberField.AdelicAnalysis.logKerConnectedModelMap`: open embedding of the identity component
  torus into `logKer K`.
* `NumberField.AdelicAnalysis.logKerDiffeomorph`: `C^ω` Lie group diffeomorphism
  `logKer K ≃ₘ^ω CompactLogKernel K` underlying `logKerEquiv K`.

## Main results

* `NumberField.AdelicAnalysis.contMDiff_expSectionFun`: `expSectionFun K` is `C^ω`.
* `NumberField.AdelicAnalysis.contMDiff_logMapFun`: `logMapFun K` is `C^ω`.
* `NumberField.AdelicAnalysis.isSubmersion_logMapFun`: `logMapFun K` is a `C^ω` submersion.
* `NumberField.AdelicAnalysis.isProperMap_and_isSubmersion_logMapFun`: `logMapFun K` is a proper
  `C^ω` submersion.
* `NumberField.AdelicAnalysis.isSmoothEmbedding_logKer_subtypeVal`: the inclusion
  `logKer K → (InfiniteAdeleRing K)ˣ` is a `C^ω` embedding.

## References

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §16.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapters 4 and 7.
-/

public section

noncomputable section

open Complex Filter Manifold Metric NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion Set Topology
open scoped ContDiff

namespace NumberField.AdelicAnalysis

section PiLieGroup

/-- A finite product of `C^n` Lie groups is a `C^n` Lie group modelled on the product model. -/
scoped instance instLieGroupPi {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω} {ι : Type*}
    [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {H : ι → Type*} [∀ i, TopologicalSpace (H i)] {I : ∀ i, ModelWithCorners 𝕜 (E i) (H i)}
    {G : ι → Type*} [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H i) (G i)]
    [∀ i, Group (G i)] [∀ i, LieGroup (I i) n (G i)] :
    LieGroup (ModelWithCorners.pi I) n (∀ i, G i) where
  contMDiff_mul := by
    rw [contMDiff_pi_iff]
    intro i
    exact (contMDiff_mul (I := I i) (n := n) (G := G i)).comp
      ((contMDiff_apply.comp contMDiff_fst).prodMk (contMDiff_apply.comp contMDiff_snd))
  contMDiff_inv := by
    rw [contMDiff_pi_iff]
    intro i
    exact (contMDiff_inv (I := I i) (n := n) (G := G i)).comp contMDiff_apply

end PiLieGroup

section RootsOfUnityTwo

private lemma isOpenEmbedding_one_rootsOfUnityTwo :
    IsOpenEmbedding (1 : Multiplicative (EuclideanSpace ℝ (Fin 0)) →* rootsOfUnity 2 ℝ) := by
  have : DiscreteTopology (rootsOfUnity 2 ℝ) := Finite.instDiscreteTopology
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_const
    (fun _ _ _ ↦ Subsingleton.elim _ _) fun _ _ ↦ isOpen_discrete _

private lemma isImmersion_one_rootsOfUnityTwo :
    IsImmersion (𝓡 0) 𝓘(ℝ, ℝ) ω
      fun t : Multiplicative (EuclideanSpace ℝ (Fin 0)) ↦
        (((1 : Multiplicative (EuclideanSpace ℝ (Fin 0)) →* rootsOfUnity 2 ℝ) t :
          rootsOfUnity 2 ℝ) : ℝˣ) := by
  refine (contMDiff_const (c := (1 : ℝˣ))).isImmersion_of_injective_mfderiv
    (by simp) fun x v w _ ↦
      (tangentSpaceCastModel (𝓡 0) x).injective (Subsingleton.elim _ _)

/-- Zero-dimensional `ChartedSpace` structure on `rootsOfUnity 2 ℝ` induced by its trivial open
subgroup. -/
scoped instance instChartedSpaceRootsOfUnityTwoReal :
    ChartedSpace (EuclideanSpace ℝ (Fin 0)) (rootsOfUnity 2 ℝ) :=
  Subgroup.chartedSpaceOfIsOpenEmbedding (rootsOfUnity 2 ℝ)
    (1 : Multiplicative (EuclideanSpace ℝ (Fin 0)) →* rootsOfUnity 2 ℝ)
    (by exact isOpenEmbedding_one_rootsOfUnityTwo)

/-- Zero-dimensional `C^ω` manifold structure on `rootsOfUnity 2 ℝ`. -/
scoped instance instIsManifoldRootsOfUnityTwoReal :
    IsManifold (𝓡 0) ω (rootsOfUnity 2 ℝ) :=
  Subgroup.isManifold_chartedSpaceOfIsOpenEmbedding isOpenEmbedding_one_rootsOfUnityTwo

/-- Zero-dimensional compact `C^ω` Lie group structure on `rootsOfUnity 2 ℝ`. -/
scoped instance instLieGroupRootsOfUnityTwoReal :
    LieGroup (𝓡 0) ω (rootsOfUnity 2 ℝ) :=
  Subgroup.lieGroup_chartedSpaceOfIsOpenEmbedding
    isOpenEmbedding_one_rootsOfUnityTwo isImmersion_one_rootsOfUnityTwo

end RootsOfUnityTwo

section LieGroupStructure

variable (K : Type*) [Field K]

variable {K} in
/-- Charted space structure on `(InfiniteAdeleRing K)ˣ` pulled back from `MixedUnits K`. -/
scoped instance instChartedSpaceInfiniteAdeleUnits [NumberField K] :
    ChartedSpace
      (ModelProd (ModelPi fun _ : {w : InfinitePlace K // w.IsReal} ↦ ℝ)
        (ModelPi fun _ : {w : InfinitePlace K // w.IsComplex} ↦ ℂ))
      (InfiniteAdeleRing K)ˣ :=
  (mixedUnitsEquiv K).toHomeomorph.pullbackChartedSpace

variable [Fintype {w : InfinitePlace K // w.IsReal}]
  [Fintype {w : InfinitePlace K // w.IsComplex}]

/-- The canonical boundaryless `C^ω` model with corners for `MixedUnits K` and
`(InfiniteAdeleRing K)ˣ`. -/
abbrev mixedArchModel :
    ModelWithCorners ℝ (mixedEmbedding.mixedSpace K)
      (ModelProd (ModelPi fun _ : {w : InfinitePlace K // w.IsReal} ↦ ℝ)
        (ModelPi fun _ : {w : InfinitePlace K // w.IsComplex} ↦ ℂ)) :=
  (ModelWithCorners.pi fun _ : {w : InfinitePlace K // w.IsReal} ↦ 𝓘(ℝ, ℝ)).prod
    (ModelWithCorners.pi fun _ : {w : InfinitePlace K // w.IsComplex} ↦ 𝓘(ℝ, ℂ))

variable [NumberField K]

variable {K} in
/-- The `C^ω` manifold structure on `(InfiniteAdeleRing K)ˣ` pulled back from `MixedUnits K`. -/
scoped instance instIsManifoldInfiniteAdeleUnits :
    IsManifold (mixedArchModel K) ω (InfiniteAdeleRing K)ˣ :=
  (mixedUnitsEquiv K).toHomeomorph.pullback_isManifold (mixedArchModel K) ω

variable {K} in
/-- The `C^ω` Lie group structure on `(InfiniteAdeleRing K)ˣ` pulled back from `MixedUnits K`. -/
scoped instance instLieGroupInfiniteAdeleUnits :
    LieGroup (mixedArchModel K) ω (InfiniteAdeleRing K)ˣ :=
  (mixedUnitsEquiv K).lieGroup_pullbackChartedSpace

/-- The `C^ω` diffeomorphism `(InfiniteAdeleRing K)ˣ ≃ₘ^ω MixedUnits K` underlying
`mixedUnitsEquiv K`. -/
def mixedUnitsDiffeomorph :
    (InfiniteAdeleRing K)ˣ ≃ₘ^ω⟮mixedArchModel K, mixedArchModel K⟯ MixedUnits K :=
  (mixedUnitsEquiv K).toHomeomorph.pullbackDiffeomorph (mixedArchModel K) ω

variable {K}

@[simp]
theorem coe_mixedUnitsDiffeomorph (g : (InfiniteAdeleRing K)ˣ) :
    mixedUnitsDiffeomorph K g = mixedUnitsEquiv K g :=
  congrFun ((mixedUnitsEquiv K).toHomeomorph.coe_pullbackDiffeomorph (mixedArchModel K) ω) g

@[simp]
theorem coe_mixedUnitsDiffeomorph_symm (p : MixedUnits K) :
    (mixedUnitsDiffeomorph K).symm p = (mixedUnitsEquiv K).symm p :=
  congrFun ((mixedUnitsEquiv K).toHomeomorph.coe_pullbackDiffeomorph_symm (mixedArchModel K) ω) p

end LieGroupStructure

section Submersion

variable {K : Type*} [Field K] [NumberField K]
  [Fintype {w : InfinitePlace K // w.IsReal}]
  [Fintype {w : InfinitePlace K // w.IsComplex}]

/-- The exponential section `expSectionFun K` is `C^ω` with respect to `mixedArchModel K`. -/
theorem contMDiff_expSectionFun :
    ContMDiff 𝓘(ℝ, InfinitePlace K → ℝ) (mixedArchModel K) ω (expSectionFun K) := by
  have hcomp : ContMDiff 𝓘(ℝ, InfinitePlace K → ℝ) (mixedArchModel K) ω
      (mixedUnitsEquiv K ∘ expSectionFun K) := by
    refine ContMDiff.prodMk ?_ ?_
    · rw [contMDiff_pi_iff]
      intro w
      refine ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_
      have hreal : ContMDiff 𝓘(ℝ, InfinitePlace K → ℝ) 𝓘(ℝ, ℝ) ω
          (fun y : InfinitePlace K → ℝ ↦ Real.exp (y w.1 / w.1.mult)) :=
        Real.contDiff_exp.contMDiff.comp
          ((contDiff_apply ℝ (fun _ : InfinitePlace K ↦ ℝ) w.1).div_const
            (w.1.mult : ℝ)).contMDiff
      refine hreal.congr fun y ↦ ?_
      change ((mixedUnitsEquiv K (expSectionFun K y)).1 w : ℝ) = Real.exp (y w.1 / w.1.mult)
      simp only [mixedUnitsEquiv_apply_fst, infinitePlaceUnit_expSectionFun,
        coe_expRealCompletion, toAdd_ofAdd, extensionEmbeddingOfIsReal_ofReal]
    · rw [contMDiff_pi_iff]
      intro w
      refine ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_
      have hcplx : ContMDiff 𝓘(ℝ, InfinitePlace K → ℝ) 𝓘(ℝ, ℂ) ω
          (fun y : InfinitePlace K → ℝ ↦ ((Real.exp (y w.1 / w.1.mult) : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.contMDiff.comp
          (Real.contDiff_exp.contMDiff.comp
            ((contDiff_apply ℝ (fun _ : InfinitePlace K ↦ ℝ) w.1).div_const
              (w.1.mult : ℝ)).contMDiff)
      refine hcplx.congr fun y ↦ ?_
      change ((mixedUnitsEquiv K (expSectionFun K y)).2 w : ℂ) =
        ((Real.exp (y w.1 / w.1.mult) : ℝ) : ℂ)
      simp only [mixedUnitsEquiv_apply_snd, infinitePlaceUnit_expSectionFun,
        coe_expRealCompletion, toAdd_ofAdd, extensionEmbedding_ofReal]
  have hback := (mixedUnitsDiffeomorph K).symm.contMDiff.comp hcomp
  refine hback.congr fun y ↦ ?_
  simp only [Function.comp_apply, coe_mixedUnitsDiffeomorph_symm,
    ContinuousMulEquiv.symm_apply_apply]

/-- The archimedean logarithm map `L : GL₁(𝔸_{K, ∞}) → ℝ^{S_∞}` is `C^ω`. -/
theorem contMDiff_logMapFun :
    ContMDiff (mixedArchModel K) 𝓘(ℝ, InfinitePlace K → ℝ) ω (logMapFun K) := by
  rw [contMDiff_pi_module_iff]
  intro v
  by_cases hv : v.IsReal
  · have heq : (fun g : (InfiniteAdeleRing K)ˣ ↦ logMapFun K g v) =
        fun g ↦ (2⁻¹ : ℝ) * Real.log (((mixedUnitsEquiv K g).1 ⟨v, hv⟩ : ℝ) ^ 2) :=
      funext fun g ↦ logMapFun_eq_real_log_sq_isReal g hv
    rw [heq]
    have hcoord : ContMDiff (mixedArchModel K) 𝓘(ℝ, ℝ) ω
        (fun g : (InfiniteAdeleRing K)ˣ ↦ ((mixedUnitsEquiv K g).1 ⟨v, hv⟩ : ℝ)) :=
      (Units.contMDiff_val.comp
        ((contMDiff_apply (i := ⟨v, hv⟩)).comp
          (contMDiff_fst.comp (mixedUnitsDiffeomorph K).contMDiff))).congr
        fun g ↦ by simp only [Function.comp_apply, coe_mixedUnitsDiffeomorph]
    have hlog : ContMDiff (mixedArchModel K) 𝓘(ℝ, ℝ) ω
        (fun g : (InfiniteAdeleRing K)ˣ ↦
          Real.log (((mixedUnitsEquiv K g).1 ⟨v, hv⟩ : ℝ) ^ 2)) :=
      (hcoord.pow 2).log fun g ↦ pow_ne_zero 2 ((mixedUnitsEquiv K g).1 ⟨v, hv⟩).ne_zero
    exact contMDiff_const.mul hlog
  · have hvc : v.IsComplex := not_isReal_iff_isComplex.mp hv
    have heq : (fun g : (InfiniteAdeleRing K)ˣ ↦ logMapFun K g v) =
        fun g ↦ Real.log (Complex.normSq ((mixedUnitsEquiv K g).2 ⟨v, hvc⟩ : ℂ)) :=
      funext fun g ↦ logMapFun_eq_log_normSq_isComplex g hvc
    rw [heq]
    have hcoord : ContMDiff (mixedArchModel K) 𝓘(ℝ, ℂ) ω
        (fun g : (InfiniteAdeleRing K)ˣ ↦ ((mixedUnitsEquiv K g).2 ⟨v, hvc⟩ : ℂ)) :=
      (Units.contMDiff_val.comp
        ((contMDiff_apply (i := ⟨v, hvc⟩)).comp
          (contMDiff_snd.comp (mixedUnitsDiffeomorph K).contMDiff))).congr
        fun g ↦ by simp only [Function.comp_apply, coe_mixedUnitsDiffeomorph]
    have hnormSq : ContMDiff (mixedArchModel K) 𝓘(ℝ, ℝ) ω
        (fun g : (InfiniteAdeleRing K)ˣ ↦
          Complex.normSq ((mixedUnitsEquiv K g).2 ⟨v, hvc⟩ : ℂ)) := by
      have hre : ContMDiff (mixedArchModel K) 𝓘(ℝ, ℝ) ω
          (fun g ↦ ((mixedUnitsEquiv K g).2 ⟨v, hvc⟩ : ℂ).re) :=
        Complex.reCLM.contDiff.contMDiff.comp hcoord
      have him : ContMDiff (mixedArchModel K) 𝓘(ℝ, ℝ) ω
          (fun g ↦ ((mixedUnitsEquiv K g).2 ⟨v, hvc⟩ : ℂ).im) :=
        Complex.imCLM.contDiff.contMDiff.comp hcoord
      refine ((hre.pow 2).add (him.pow 2)).congr fun g ↦ ?_
      simp only [Pi.add_apply, Complex.normSq_apply, pow_two]
    exact hnormSq.log fun g ↦
      (Complex.normSq_pos.mpr ((mixedUnitsEquiv K g).2 ⟨v, hvc⟩).ne_zero).ne'

/-- The archimedean logarithm map `L : GL₁(𝔸_{K, ∞}) → ℝ^{S_∞}` is a `C^ω` submersion. -/
theorem isSubmersion_logMapFun :
    IsSubmersion (mixedArchModel K) 𝓘(ℝ, InfinitePlace K → ℝ) ω (logMapFun K) := by
  rw [TauCeti.submersion_iff_split_mfderiv contMDiff_logMapFun le_top]
  intro g
  rw [TauCeti.isDiffSubmersionAt_iff]
  let s : (InfinitePlace K → ℝ) → (InfiniteAdeleRing K)ˣ := fun y ↦ g * expSectionFun K y
  have hs : ContMDiff 𝓘(ℝ, InfinitePlace K → ℝ) (mixedArchModel K) ω s :=
    contMDiff_mul_left.comp contMDiff_expSectionFun
  have hs0 : s 0 = g := by simp [s, expSectionFun_zero]
  have hcomp : logMapFun K ∘ s = fun y ↦ logMapFun K g + y := funext fun y ↦ by
    simp [s, logMapFun_mul, logMapFun_expSectionFun]
  have hid : mfderiv 𝓘(ℝ, InfinitePlace K → ℝ) 𝓘(ℝ, InfinitePlace K → ℝ)
      (fun y : InfinitePlace K → ℝ ↦ logMapFun K g + y) 0 =
      ContinuousLinearMap.id ℝ (InfinitePlace K → ℝ) :=
    ((hasFDerivAt_id (0 : InfinitePlace K → ℝ)).const_add (logMapFun K g)).hasMFDerivAt.mfderiv
  have hchain : (mfderiv (mixedArchModel K) 𝓘(ℝ, InfinitePlace K → ℝ) (logMapFun K) g).comp
      (mfderiv 𝓘(ℝ, InfinitePlace K → ℝ) (mixedArchModel K) s 0) =
      ContinuousLinearMap.id ℝ (InfinitePlace K → ℝ) := by
    have hmc := mfderiv_comp (I := 𝓘(ℝ, InfinitePlace K → ℝ)) (I' := mixedArchModel K)
      (I'' := 𝓘(ℝ, InfinitePlace K → ℝ)) 0
      ((contMDiff_logMapFun _).mdifferentiableAt (by simp))
      ((hs 0).mdifferentiableAt (by simp))
    rw [hs0, hcomp, hid] at hmc
    exact hmc.symm
  exact ⟨mfderiv 𝓘(ℝ, InfinitePlace K → ℝ) (mixedArchModel K) s 0, fun v ↦
    DFunLike.congr_fun hchain v⟩

/-- The archimedean logarithm map `L : GL₁(𝔸_{K, ∞}) → ℝ^{S_∞}` is a proper `C^ω` submersion. -/
theorem isProperMap_and_isSubmersion_logMapFun :
    IsProperMap (logMapFun K) ∧
      IsSubmersion (mixedArchModel K) 𝓘(ℝ, InfinitePlace K → ℝ) ω (logMapFun K) :=
  ⟨isProperMap_logMapFun, isSubmersion_logMapFun⟩

end Submersion

section KernelLieGroup

variable (K : Type*) [Field K]

/-- Open embedding of the connected torus `(1)^{r₁} × U(1)^{r₂}` into `logKer K`. -/
def logKerConnectedModelMap :
    (({w : InfinitePlace K // w.IsReal} → Multiplicative (EuclideanSpace ℝ (Fin 0))) ×
      ({w : InfinitePlace K // w.IsComplex} → Circle)) →* logKer K :=
  (logKerEquiv K).symm.toMonoidHom.comp
    (MonoidHom.prodMap (1 : _ →* ({w : InfinitePlace K // w.IsReal} → rootsOfUnity 2 ℝ))
      (MonoidHom.id _))

private lemma isOpenEmbedding_logKerConnectedModelMap [NumberField K] :
    IsOpenEmbedding (logKerConnectedModelMap K) := by
  have hfun : (logKerConnectedModelMap K : _ → logKer K) =
      (logKerEquiv K).symm ∘
        fun p : ({w : InfinitePlace K // w.IsReal} → Multiplicative (EuclideanSpace ℝ (Fin 0))) ×
            ({w : InfinitePlace K // w.IsComplex} → Circle) ↦
          ((1 : {w : InfinitePlace K // w.IsReal} → rootsOfUnity 2 ℝ), p.2) := by
    funext p
    rfl
  have hs1 : IsOpenEmbedding
      (fun _ : {w : InfinitePlace K // w.IsReal} → Multiplicative (EuclideanSpace ℝ (Fin 0)) ↦
        (1 : {w : InfinitePlace K // w.IsReal} → rootsOfUnity 2 ℝ)) := by
    have : DiscreteTopology ({w : InfinitePlace K // w.IsReal} → rootsOfUnity 2 ℝ) :=
      Finite.instDiscreteTopology
    exact IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_const
      (fun _ _ _ ↦ Subsingleton.elim _ _) fun _ _ ↦ isOpen_discrete _
  rw [hfun]
  exact (logKerEquiv K).symm.toHomeomorph.isOpenEmbedding.comp (hs1.prodMap IsOpenEmbedding.id)

variable {K} in
/-- Charted space structure on `logKer K` obtained by translating its open connected torus
subgroup. -/
instance instChartedSpaceLogKer [NumberField K] :
    ChartedSpace
      (ModelProd (ModelPi fun _ : {w : InfinitePlace K // w.IsReal} ↦ EuclideanSpace ℝ (Fin 0))
        (ModelPi fun _ : {w : InfinitePlace K // w.IsComplex} ↦ EuclideanSpace ℝ (Fin 1)))
      (logKer K) :=
  Subgroup.chartedSpaceOfIsOpenEmbedding (logKer K) (logKerConnectedModelMap K)
    (by exact isOpenEmbedding_logKerConnectedModelMap K)

variable [Fintype {w : InfinitePlace K // w.IsReal}]
  [Fintype {w : InfinitePlace K // w.IsComplex}]

/-- The canonical boundaryless `C^ω` model with corners for `CompactLogKernel K` and
`logKer K`. -/
abbrev compactLogKernelModel :
    ModelWithCorners ℝ
      (({w : InfinitePlace K // w.IsReal} → EuclideanSpace ℝ (Fin 0)) ×
        ({w : InfinitePlace K // w.IsComplex} → EuclideanSpace ℝ (Fin 1)))
      (ModelProd (ModelPi fun _ : {w : InfinitePlace K // w.IsReal} ↦ EuclideanSpace ℝ (Fin 0))
        (ModelPi fun _ : {w : InfinitePlace K // w.IsComplex} ↦ EuclideanSpace ℝ (Fin 1))) :=
  (ModelWithCorners.pi fun _ : {w : InfinitePlace K // w.IsReal} ↦ 𝓡 0).prod
    (ModelWithCorners.pi fun _ : {w : InfinitePlace K // w.IsComplex} ↦ 𝓡 1)

private lemma contMDiff_circleToUnits :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ω (Circle.toUnits : Circle → ℂˣ) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  exact ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val contMDiff_coe_sphere

private lemma injective_mfderiv_circleToUnits (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (Circle.toUnits : Circle → ℂˣ) z) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hi_sphere : ∀ x : Metric.sphere (0 : ℂ) 1,
      Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun y : Metric.sphere (0 : ℂ) 1 ↦ (y : ℂ)) x) := by
    intro x v w h
    apply injective_mvfderiv_subtypeVal_sphere x
    rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
    exact h
  have hi : Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun y : Circle ↦ (y : ℂ)) z) :=
    hi_sphere z
  have hval := mfderiv_comp z
    ((Units.contMDiff_val (R := ℂ) (n := ω) (Circle.toUnits z)).mdifferentiableAt (by simp))
    ((contMDiff_circleToUnits z).mdifferentiableAt (by simp))
  have hcomp_val : (Units.val ∘ Circle.toUnits : Circle → ℂ) = fun y : Circle ↦ (y : ℂ) := rfl
  rw [hcomp_val] at hval
  intro a b hab
  apply hi
  exact (DFunLike.congr_fun hval a).trans
    ((congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Units.val : ℂˣ → ℂ) (Circle.toUnits z)) hab).trans
      (DFunLike.congr_fun hval b).symm)

variable [NumberField K]

private lemma isImmersion_logKerConnectedModelMap :
    IsImmersion (compactLogKernelModel K) (mixedArchModel K) ω
      (fun p ↦ ((logKerConnectedModelMap K p : logKer K) : (InfiniteAdeleRing K)ˣ)) := by
  set φ : (({w : InfinitePlace K // w.IsReal} → Multiplicative (EuclideanSpace ℝ (Fin 0))) ×
      ({w : InfinitePlace K // w.IsComplex} → Circle)) → MixedUnits K :=
    fun p ↦ ((1 : {w : InfinitePlace K // w.IsReal} → ℝˣ), fun w ↦ Circle.toUnits (p.2 w))
  have heq : (mixedUnitsDiffeomorph K) ∘
      (fun p ↦ ((logKerConnectedModelMap K p : logKer K) : (InfiniteAdeleRing K)ˣ)) = φ := by
    funext p
    simp only [Function.comp_apply, coe_mixedUnitsDiffeomorph, φ]
    change mixedUnitsEquiv K ((logKerEquiv K).symm (1, p.2) : (InfiniteAdeleRing K)ˣ) = _
    rw [mixedUnitsEquiv_coe_logKerEquiv_symm]
    rfl
  rw [← TauCeti.isImmersion_diffeomorph_comp_iff (mixedUnitsDiffeomorph K), heq]
  have hsmooth_snd : ContMDiff (compactLogKernelModel K)
      (ModelWithCorners.pi fun _ : {w : InfinitePlace K // w.IsComplex} ↦ 𝓘(ℝ, ℂ)) ω
      (fun p : ({w : InfinitePlace K // w.IsReal} → Multiplicative (EuclideanSpace ℝ (Fin 0))) ×
          ({w : InfinitePlace K // w.IsComplex} → Circle) ↦
        fun w ↦ Circle.toUnits (p.2 w)) :=
    contMDiff_pi_iff.mpr fun _ ↦
      contMDiff_circleToUnits.comp (contMDiff_apply.comp contMDiff_snd)
  have hsmooth_prod : ContMDiff (compactLogKernelModel K) (mixedArchModel K) ω φ :=
    contMDiff_const.prodMk hsmooth_snd
  refine hsmooth_prod.isImmersion_of_injective_mfderiv le_top fun p ↦ ?_
  rw [mfderiv_prodMk mdifferentiableAt_const ((hsmooth_snd p).mdifferentiableAt (by simp))]
  intro v₁ v₂ hv
  refine Prod.ext (Subsingleton.elim _ _) (funext fun w ↦ ?_)
  have hcomp_w := congrArg (fun x ↦ x.2 w) hv
  have hmf_pi := TauCeti.mfderiv_pi (J := compactLogKernelModel K)
    (I := fun _ : {w : InfinitePlace K // w.IsComplex} ↦ 𝓘(ℝ, ℂ))
    (f := fun q : ({w : InfinitePlace K // w.IsReal} →
        Multiplicative (EuclideanSpace ℝ (Fin 0))) ×
        ({w : InfinitePlace K // w.IsComplex} → Circle) ↦ fun w ↦ Circle.toUnits (q.2 w))
    (y := p) fun w' ↦
      ((contMDiff_circleToUnits.comp (contMDiff_apply (i := w') |>.comp contMDiff_snd)) p
        |>.mdifferentiableAt (by simp))
  rw [hmf_pi] at hcomp_w
  change mfderiv (compactLogKernelModel K) 𝓘(ℝ, ℂ) (fun z ↦ Circle.toUnits (z.2 w)) p v₁ =
      mfderiv (compactLogKernelModel K) 𝓘(ℝ, ℂ) (fun z ↦ Circle.toUnits (z.2 w)) p v₂ at hcomp_w
  have hcir : ContMDiff (compactLogKernelModel K) (𝓡 1) ω
      (fun q : ({w : InfinitePlace K // w.IsReal} →
          Multiplicative (EuclideanSpace ℝ (Fin 0))) ×
          ({w : InfinitePlace K // w.IsComplex} → Circle) ↦ q.2 w) :=
    contMDiff_apply.comp contMDiff_snd
  have hchain_w := mfderiv_comp p
    ((contMDiff_circleToUnits (p.2 w)).mdifferentiableAt (by simp))
    ((hcir p).mdifferentiableAt (by simp))
  have hproj := mfderiv_comp
    (I := compactLogKernelModel K)
    (I' := ModelWithCorners.pi fun _ : {w : InfinitePlace K // w.IsComplex} ↦ 𝓡 1)
    (I'' := 𝓡 1) p
    ((contMDiff_apply (n := ω) (i := w) p.2).mdifferentiableAt (by simp))
    ((contMDiff_snd (n := ω) p).mdifferentiableAt (by simp))
  have hproj_apply (v : TangentSpace (compactLogKernelModel K) p) :
      mfderiv (compactLogKernelModel K) (𝓡 1)
        (fun q : ({w : InfinitePlace K // w.IsReal} →
            Multiplicative (EuclideanSpace ℝ (Fin 0))) ×
            ({w : InfinitePlace K // w.IsComplex} → Circle) ↦ q.2 w) p v = v.2 w := by
    have hv := DFunLike.congr_fun hproj v
    rw [TauCeti.mfderiv_apply, mfderiv_snd] at hv
    exact hv
  have h1 := DFunLike.congr_fun hchain_w v₁
  have h2 := DFunLike.congr_fun hchain_w v₂
  have heq_apply : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) Circle.toUnits (p.2 w) (v₁.2 w) =
      mfderiv (𝓡 1) 𝓘(ℝ, ℂ) Circle.toUnits (p.2 w) (v₂.2 w) := by
    rw [ContinuousLinearMap.comp_apply, hproj_apply] at h1 h2
    exact h1.symm.trans (hcomp_w.trans h2)
  exact injective_mfderiv_circleToUnits (p.2 w) heq_apply

variable {K} in
/-- The `C^ω` manifold structure on `logKer K`. -/
instance instIsManifoldLogKer :
    IsManifold (compactLogKernelModel K) ω (logKer K) :=
  Subgroup.isManifold_chartedSpaceOfIsOpenEmbedding
    (isOpenEmbedding_logKerConnectedModelMap K)

variable {K} in
/-- The compact `C^ω` Lie group structure on `logKer K`. -/
instance instLieGroupLogKer :
    LieGroup (compactLogKernelModel K) ω (logKer K) :=
  Subgroup.lieGroup_chartedSpaceOfIsOpenEmbedding
    (isOpenEmbedding_logKerConnectedModelMap K) (isImmersion_logKerConnectedModelMap K)

/-- The kernel `ker L ⊂ GL₁(𝔸_{K, ∞})` is an embedded `C^ω` Lie subgroup. -/
theorem isSmoothEmbedding_logKer_subtypeVal :
    IsSmoothEmbedding (compactLogKernelModel K) (mixedArchModel K) ω
      (Subtype.val : logKer K → (InfiniteAdeleRing K)ˣ) :=
  Subgroup.isSmoothEmbedding_subtypeVal_chartedSpaceOfIsOpenEmbedding
    (isOpenEmbedding_logKerConnectedModelMap K) (isImmersion_logKerConnectedModelMap K)

/-- The `C^ω` Lie group diffeomorphism `logKer K ≃ₘ^ω CompactLogKernel K` agreeing with
`logKerEquiv K`. -/
def logKerDiffeomorph :
    logKer K ≃ₘ^ω⟮compactLogKernelModel K, compactLogKernelModel K⟯ CompactLogKernel K where
  toEquiv := (logKerEquiv K).toEquiv
  contMDiff_toFun := by
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    refine ContMDiff.prodMk ?_ ?_
    · have : DiscreteTopology ({w : InfinitePlace K // w.IsReal} → rootsOfUnity 2 ℝ) :=
        Finite.instDiscreteTopology
      exact ((IsLocallyConstant.iff_continuous _).mpr
        (continuous_fst.comp (logKerEquiv K).continuous)).contMDiff
    · rw [contMDiff_pi_iff]
      intro w
      refine ContMDiff.codRestrict_sphere ?_ _
      have hcoord : ContMDiff (compactLogKernelModel K) 𝓘(ℝ, ℂ) ω
          (fun g : logKer K ↦ ((mixedUnitsEquiv K g.1).2 w : ℂ)) :=
        (Units.contMDiff_val.comp
          ((contMDiff_apply (i := w)).comp (contMDiff_snd.comp
            ((mixedUnitsDiffeomorph K).contMDiff.comp
              (isSmoothEmbedding_logKer_subtypeVal K).contMDiff)))).congr fun g ↦ by
          simp only [Function.comp_apply, coe_mixedUnitsDiffeomorph]
      refine hcoord.congr fun g ↦ ?_
      change ((logKerEquiv K g).2 w : ℂ) = ((mixedUnitsEquiv K g.1).2 w : ℂ)
      exact coe_logKerEquiv_apply_snd g w
  contMDiff_invFun := by
    rw [ContMDiff.iff_comp_isImmersion (isSmoothEmbedding_logKer_subtypeVal K).isImmersion]
    refine ⟨(logKerEquiv K).symm.continuous, ?_⟩
    have hsmooth_prod : ContMDiff (compactLogKernelModel K) (mixedArchModel K) ω
        (fun p : CompactLogKernel K ↦
          (fun w ↦ (p.1 w : ℝˣ), fun w ↦ Circle.toUnits (p.2 w))) := by
      refine ContMDiff.prodMk ?_ ?_
      · have : DiscreteTopology ({w : InfinitePlace K // w.IsReal} → rootsOfUnity 2 ℝ) :=
          Finite.instDiscreteTopology
        exact (contMDiff_of_discreteTopology (f := fun q : {w : InfinitePlace K // w.IsReal} →
          rootsOfUnity 2 ℝ ↦ fun w ↦ (q w : ℝˣ))).comp contMDiff_fst
      · rw [contMDiff_pi_iff]
        intro w
        exact contMDiff_circleToUnits.comp (contMDiff_apply.comp contMDiff_snd)
    refine ((mixedUnitsDiffeomorph K).symm.contMDiff.comp hsmooth_prod).congr fun p ↦ ?_
    apply (mixedUnitsEquiv K).injective
    simp only [Function.comp_apply, coe_mixedUnitsDiffeomorph_symm,
      ContinuousMulEquiv.apply_symm_apply]
    exact mixedUnitsEquiv_coe_logKerEquiv_symm p

variable {K}

@[simp]
theorem coe_logKerDiffeomorph (g : logKer K) :
    logKerDiffeomorph K g = logKerEquiv K g :=
  congrFun (Diffeomorph.coe_toEquiv (logKerDiffeomorph K)).symm g

@[simp]
theorem coe_logKerDiffeomorph_symm (p : CompactLogKernel K) :
    (logKerDiffeomorph K).symm p = (logKerEquiv K).symm p :=
  congrFun (Diffeomorph.toEquiv_coe_symm (logKerDiffeomorph K)).symm p

/-- `logKerDiffeomorph K` is a group isomorphism (agreeing with `logKerEquiv K`). -/
theorem logKerDiffeomorph_mul (g₁ g₂ : logKer K) :
    logKerDiffeomorph K (g₁ * g₂) = logKerDiffeomorph K g₁ * logKerDiffeomorph K g₂ := by
  simp only [coe_logKerDiffeomorph, map_mul]

end KernelLieGroup

end NumberField.AdelicAnalysis
