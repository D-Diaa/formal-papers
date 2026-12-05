module

public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Prod
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Symplectic Geometry and Dirac Brackets on Cotangent Bundles of Spheres

Real-analytic symplectic geometry of `T* S(E)` and `T*(ℝ × S(E))` for an `(n + 1)`-dimensional real
inner product space `E` (`n ≥ 0`), ambient realization in `E × E`, Liouville/symplectic pullbacks,
Dirac and coordinate Poisson brackets, and a symplectic local diffeomorphism criterion.

## Main declarations

- `TauCeti.CotangentBundle.isSmoothForm_liouvilleForm`,
  `TauCeti.CotangentBundle.isSmoothForm_symplecticForm`,
  `TauCeti.CotangentBundle.contMDiff_prodDiffeomorph`,
  `TauCeti.CotangentBundle.contMDiff_prodDiffeomorph_symm`.
- `TauCeti.cotangentSphereToProd`, `TauCeti.cotangentSphereOfVec`,
  `TauCeti.isSmoothEmbedding_cotangentSphereToProd`,
  `TauCeti.mpullback_cotangentSphereToProd_stdLiouvilleForm`,
  `TauCeti.mpullback_cotangentSphereToProd_stdSymplecticForm`.
- `TauCeti.sphereDiracBracket`, `TauCeti.poissonBracket_comp_cotangentSphereToProd`,
  `TauCeti.poissonBracket_spherePosCoord_spherePosCoord`,
  `TauCeti.poissonBracket_spherePosCoord_sphereMomCoord`,
  `TauCeti.poissonBracket_sphereMomCoord_sphereMomCoord`.
- `TauCeti.cotangentRealSphereOfCoords`, `TauCeti.cotangentRealSphereToProd`,
  `TauCeti.isLocalDiffeomorph_and_mpullback_cotangentRealSphereOfCoords`,
  `TauCeti.mpullback_symplecticForm_cotangentRealSphereOfCoords`.
-/

public section
noncomputable section

open Bundle Function Manifold Metric Module Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

/-! ### Real-analytic regularity of cotangent bundles and canonical forms -/

section AnalyticCotangent
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- On a real-analytic manifold, the Liouville one-form of `T*M` is `C^r` (including `r = ω`). -/
theorem CotangentBundle.isSmoothForm_liouvilleForm [IsManifold I ω M] {r : WithTop ℕ∞} :
    IsSmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) r (CotangentBundle.liouvilleForm I M).1 := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ω) (by simp)
  exact IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun z ↦
    contDiff_cotangentLiouvilleForm.contDiffWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin z)
        fun _ hw ↦ CotangentBundle.inChartAt_liouvilleForm z hw)
      (CotangentBundle.inChartAt_liouvilleForm z (mem_extChartAt_target z))

/-- On a real-analytic manifold, the symplectic form of `T*M` is `C^r` (including `r = ω`). -/
theorem CotangentBundle.isSmoothForm_symplecticForm [IsManifold I ω M] {r : WithTop ℕ∞} :
    IsSmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) r (CotangentBundle.symplecticForm I M).1 := by
  have : IsManifold I ∞ M := IsManifold.of_le (n := ω) (by simp)
  let ω₀ : (E × (E →L[ℝ] ℝ)) [⋀^Fin 2]→L[ℝ] ℝ := -extDeriv (cotangentLiouvilleForm (V := E)) 0
  refine IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun z ↦
    (contDiffWithinAt_const (c := ω₀)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin z) fun _ hw ↦ ?_) ?_
  · ext v; rw [CotangentBundle.inChartAt_symplecticForm_apply z hw v,
      ← neg_extDeriv_cotangentLiouvilleForm_apply 0 v]; rfl
  · ext v; rw [CotangentBundle.inChartAt_symplecticForm_apply z (mem_extChartAt_target z) v,
      ← neg_extDeriv_cotangentLiouvilleForm_apply 0 v]; rfl

variable {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- On real-analytic manifolds, `CotangentBundle.prodDiffeomorph` is real-analytic (`C^ω`). -/
theorem CotangentBundle.contMDiff_prodDiffeomorph [IsManifold I ω M] [IsManifold J ω N] :
    ContMDiff ((I.prod J).prod 𝓘(ℝ, E × F →L[ℝ] ℝ))
      ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod (J.prod 𝓘(ℝ, F →L[ℝ] ℝ))) ω
      (CotangentBundle.prodDiffeomorph I J M N) := by
  have hπ : ContMDiff ((I.prod J).prod 𝓘(ℝ, E × F →L[ℝ] ℝ)) (I.prod J) ω
      fun z : CotangentBundle (I.prod J) (M × N) ↦ z.proj := contMDiff_proj _
  refine ContMDiff.prodMk (fun z ↦ ?_) (fun z ↦ ?_)
  · change ContMDiffAt _ _ ω (fun z ↦ (CotangentBundle.prodDiffeomorph I J M N z).1) z
    rw [show (fun z : CotangentBundle (I.prod J) (M × N) ↦
          (CotangentBundle.prodDiffeomorph I J M N z).1) =
        fun z : CotangentBundle (I.prod J) (M × N) ↦ TotalSpace.mk' (E →L[ℝ] ℝ) z.proj.1
          (z.2 ∘L mfderiv I (I.prod J) (fun x : M ↦ (x, z.proj.2)) z.proj.1) from
      funext CotangentBundle.prodDiffeomorph_fst]
    exact CotangentBundle.contMDiffAt_mk_comp_mfderiv_uncurry (Ψ := id) (n := ω) (fun _ ↦ rfl)
      contMDiffAt_id (contMDiff_fst.comp hπ z)
      (contMDiff_snd.prodMk (contMDiff_snd.comp (hπ.comp contMDiff_fst))).contMDiffAt (by simp)
  · change ContMDiffAt _ _ ω (fun z ↦ (CotangentBundle.prodDiffeomorph I J M N z).2) z
    rw [show (fun z : CotangentBundle (I.prod J) (M × N) ↦
          (CotangentBundle.prodDiffeomorph I J M N z).2) =
        fun z : CotangentBundle (I.prod J) (M × N) ↦ TotalSpace.mk' (F →L[ℝ] ℝ) z.proj.2
          (z.2 ∘L mfderiv J (I.prod J) (fun y : N ↦ (z.proj.1, y)) z.proj.2) from
      funext CotangentBundle.prodDiffeomorph_snd]
    exact CotangentBundle.contMDiffAt_mk_comp_mfderiv_uncurry (Ψ := id) (n := ω) (fun _ ↦ rfl)
      contMDiffAt_id (contMDiff_snd.comp hπ z)
      ((contMDiff_fst.comp (hπ.comp contMDiff_fst)).prodMk contMDiff_snd).contMDiffAt (by simp)

/-- On real-analytic manifolds, `(CotangentBundle.prodDiffeomorph).symm` is `C^ω`. -/
theorem CotangentBundle.contMDiff_prodDiffeomorph_symm [IsManifold I ω M] [IsManifold J ω N] :
    ContMDiff ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)))
      ((I.prod J).prod 𝓘(ℝ, E × F →L[ℝ] ℝ)) ω
      (CotangentBundle.prodDiffeomorph I J M N).symm := by
  have hbase : ContMDiff ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod (J.prod 𝓘(ℝ, F →L[ℝ] ℝ))) (I.prod J) ω
      fun w : CotangentBundle I M × CotangentBundle J N ↦ (w.1.proj, w.2.proj) :=
    ((contMDiff_proj _).comp contMDiff_fst).prodMk ((contMDiff_proj _).comp contMDiff_snd)
  rw [show ⇑(CotangentBundle.prodDiffeomorph I J M N).symm = fun w ↦ TotalSpace.mk' (E × F →L[ℝ] ℝ)
      (w.1.proj, w.2.proj) (w.1.2 ∘L mfderiv (I.prod J) I Prod.fst (w.1.proj, w.2.proj) +
        w.2.2 ∘L mfderiv (I.prod J) J Prod.snd (w.1.proj, w.2.proj)) from
    funext fun w ↦ CotangentBundle.ext (CotangentBundle.proj_prodDiffeomorph_symm w) fun v ↦
      CotangentBundle.prodDiffeomorph_symm_snd_apply w v]
  exact ContMDiff.add_sectionAlong
    (CotangentBundle.contMDiff_mk_comp_mfderiv (Ψ := Prod.fst) (n := ω) (fun _ ↦ rfl)
      contMDiff_fst hbase contMDiff_fst (by simp))
    (CotangentBundle.contMDiff_mk_comp_mfderiv (Ψ := Prod.snd) (n := ω) (fun _ ↦ rfl)
      contMDiff_snd hbase contMDiff_snd (by simp))
end AnalyticCotangent

/-! ### Ambient linear phase space: Liouville form, constraints, and Dirac bracket -/

section AmbientPhaseSpace
variable {V : Type*} [NormedAddCommGroup V]

/-- Position constraint `F₁(q, p) = ‖q‖² - 1` defining the unit sphere in `V × V`. -/
def sphereConstraintPos (x : V × V) : ℝ := ‖x.1‖ ^ 2 - 1

@[simp, grind =] theorem sphereConstraintPos_apply (q p : V) :
    sphereConstraintPos (q, p) = ‖q‖ ^ 2 - 1 := (rfl)

variable [InnerProductSpace ℝ V]

variable (V) in
private def stdLiouvilleFormCLM : (V × V) →L[ℝ] ((V × V) [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V × V) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp <|
    ((ContinuousLinearMap.compL ℝ (V × V) V ℝ).flip
      (ContinuousLinearMap.fst ℝ V V)).comp ((innerSL ℝ).comp (ContinuousLinearMap.snd ℝ V V))

variable (V) in
/-- The standard Liouville one-form `λ_(q,p)(δq, δp) = ⟪p, δq⟫_ℝ` on `V × V`. -/
def stdLiouvilleForm : SmoothForm 𝓘(ℝ, V × V) (V × V) ℝ 1 :=
  ⟨fun x ↦ stdLiouvilleFormCLM V x,
    (isSmoothForm_modelSpace_iff.mpr (stdLiouvilleFormCLM V).contDiff).mem_smoothBundleForms⟩

@[simp, grind =] theorem stdLiouvilleForm_apply (x : V × V)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, V × V) x) :
    (stdLiouvilleForm V).1 x v = ⟪x.2, (v 0).1⟫_ℝ := by
  let v' : Fin 1 → V × V := v
  change stdLiouvilleFormCLM V x v' = ⟪x.2, (v' 0).1⟫_ℝ; simp [stdLiouvilleFormCLM]

/-- Minus the exterior derivative of `stdLiouvilleForm V` is `(stdSymplecticForm).constSmooth`. -/
theorem neg_mextDerivₗ_stdLiouvilleForm [FiniteDimensional ℝ V] :
    -mextDerivₗ 𝓘(ℝ, V × V) 1 (stdLiouvilleForm V) = (stdSymplecticForm (V := V)).constSmooth := by
  apply Subtype.ext; funext x; ext v; let v' : Fin 2 → V × V := v
  have hrhs : ((stdSymplecticForm (V := V)).constSmooth).1 x v =
      stdSymplecticForm (V := V) (v' 0) (v' 1) := by
    have h := (stdSymplecticForm (V := V)).constSmooth_apply x (v 0) (v 1)
    rw [SmoothBundleForm.eval₂_apply] at h; convert h using 2; ext i; fin_cases i <;> rfl
  rw [hrhs, NegMemClass.coe_neg, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    mextDerivₗ_apply, mextDeriv_eq_extDeriv]
  change -(extDeriv (⇑(stdLiouvilleFormCLM V)) x v') = stdSymplecticForm (V := V) (v' 0) (v' 1)
  rw [extDeriv_apply (stdLiouvilleFormCLM V).differentiableAt, Fin.sum_univ_two,
    stdSymplecticForm_apply]
  have hfd (w : Fin 1 → V × V) : fderiv ℝ (fun y : V × V ↦ stdLiouvilleFormCLM V y w) x =
      (innerSL ℝ (w 0).1).comp (ContinuousLinearMap.snd ℝ V V) := by
    rw [show (fun y : V × V ↦ stdLiouvilleFormCLM V y w) =
      ⇑((innerSL ℝ (w 0).1).comp (ContinuousLinearMap.snd ℝ V V)) from
        funext fun _ ↦ by simp [stdLiouvilleFormCLM, real_inner_comm], ContinuousLinearMap.fderiv]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, hfd,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    Fin.removeNth]
  change -(⟪(v' 1).1, (v' 0).2⟫_ℝ + -⟪(v' 0).1, (v' 1).2⟫_ℝ) =
    ⟪(v' 0).1, (v' 1).2⟫_ℝ - ⟪(v' 0).2, (v' 1).1⟫_ℝ
  rw [real_inner_comm (v' 1).1 (v' 0).2]; ring

/-- Momentum orthogonality constraint `F₂(q, p) = ⟪q, p⟫_ℝ` defining `T* S(V)` inside `V × V`. -/
def sphereConstraintMom (x : V × V) : ℝ := ⟪x.1, x.2⟫_ℝ

@[simp, grind =] theorem sphereConstraintMom_apply (q p : V) :
    sphereConstraintMom (q, p) = ⟪q, p⟫_ℝ := (rfl)

private theorem hasFDerivAt_sphereConstraintPos (x : V × V) :
    HasFDerivAt sphereConstraintPos ((innerSL ℝ ((2 : ℝ) • x.1)).coprod (innerSL ℝ (0 : V))) x :=
  (((hasStrictFDerivAt_norm_sq x.1).hasFDerivAt.comp x hasFDerivAt_fst).sub_const 1).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp [two_smul])

private theorem hasFDerivAt_sphereConstraintMom (x : V × V) :
    HasFDerivAt sphereConstraintMom ((innerSL ℝ x.2).coprod (innerSL ℝ x.1)) x :=
  ((hasFDerivAt_fst (𝕜 := ℝ) (E := V) (F := V) (p := x)).inner ℝ hasFDerivAt_snd).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [fderivInnerCLM_apply, real_inner_comm x.2 v.1,
      add_comm])

private theorem hasFDerivAt_inner_fst (u : V) (x : V × V) :
    HasFDerivAt (fun y : V × V ↦ ⟪u, y.1⟫_ℝ) ((innerSL ℝ u).coprod (innerSL ℝ (0 : V))) x :=
  ((innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ V V)).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp)

private theorem hasFDerivAt_inner_snd (u : V) (x : V × V) :
    HasFDerivAt (fun y : V × V ↦ ⟪u, y.2⟫_ℝ) ((innerSL ℝ (0 : V)).coprod (innerSL ℝ u)) x :=
  ((innerSL ℝ u).comp (ContinuousLinearMap.snd ℝ V V)).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp)

/-- The standard Poisson bracket of `F₁` and `F₂` is `{F₁, F₂}_{std}(q, p) = 2 ‖q‖²`. -/
theorem stdSymplecticForm_poissonBracket_sphereConstraints [FiniteDimensional ℝ V] (x : V × V) :
    (stdSymplecticForm (V := V)).poissonBracket sphereConstraintPos sphereConstraintMom x =
      2 * ‖x.1‖ ^ 2 := by
  rw [stdSymplecticForm_poissonBracket (hasFDerivAt_sphereConstraintPos x)
      (hasFDerivAt_sphereConstraintMom x),
    inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, inner_zero_left, sub_zero]

/-- The **Dirac bracket** on `V × V` for `F₁(q, p) = ‖q‖² - 1` and `F₂(q, p) = ⟪q, p⟫_ℝ`. -/
def sphereDiracBracket [FiniteDimensional ℝ V] (f g : V × V → ℝ) (x : V × V) : ℝ :=
  (stdSymplecticForm (V := V)).poissonBracket f g x +
    ((stdSymplecticForm (V := V)).poissonBracket f sphereConstraintPos x *
        (stdSymplecticForm (V := V)).poissonBracket sphereConstraintMom g x -
      (stdSymplecticForm (V := V)).poissonBracket f sphereConstraintMom x *
        (stdSymplecticForm (V := V)).poissonBracket sphereConstraintPos g x) / (2 * ‖x.1‖ ^ 2)

theorem sphereDiracBracket_def [FiniteDimensional ℝ V] (f g : V × V → ℝ) (x : V × V) :
    sphereDiracBracket f g x =
      (stdSymplecticForm (V := V)).poissonBracket f g x +
        ((stdSymplecticForm (V := V)).poissonBracket f sphereConstraintPos x *
            (stdSymplecticForm (V := V)).poissonBracket sphereConstraintMom g x -
          (stdSymplecticForm (V := V)).poissonBracket f sphereConstraintMom x *
            (stdSymplecticForm (V := V)).poissonBracket sphereConstraintPos g x) /
          (2 * ‖x.1‖ ^ 2) := (rfl)

/-- Subtraction form `{f, g}_D = {f, g} - ({f, F₁}{g, F₂} - {f, F₂}{g, F₁}) / (2 ‖q‖²)`. -/
theorem sphereDiracBracket_eq_sub [FiniteDimensional ℝ V] (f g : V × V → ℝ) (x : V × V) :
    sphereDiracBracket f g x =
      (stdSymplecticForm (V := V)).poissonBracket f g x -
        ((stdSymplecticForm (V := V)).poissonBracket f sphereConstraintPos x *
            (stdSymplecticForm (V := V)).poissonBracket g sphereConstraintMom x -
          (stdSymplecticForm (V := V)).poissonBracket f sphereConstraintMom x *
            (stdSymplecticForm (V := V)).poissonBracket g sphereConstraintPos x) /
          (2 * ‖x.1‖ ^ 2) := by
  rw [sphereDiracBracket_def, ← SymplecticForm.neg_poissonBracket _ g sphereConstraintMom x,
    ← SymplecticForm.neg_poissonBracket _ g sphereConstraintPos x]; ring
end AmbientPhaseSpace

/-! ### Real-analytic structure, ambient realization, and Dirac brackets on `T* S(E)` -/

section CotangentSphere
private lemma finrank_strongDual_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : finrank ℝ (W →L[ℝ] ℝ) = finrank ℝ W :=
  ((LinearMap.toContinuousLinearMap : (W →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (W →L[ℝ] ℝ)).symm.finrank_eq).trans
    Subspace.dual_finrank_eq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

local macro "SE" : term => `(sphere (0 : E) 1)
local macro "EucN" : term => `(EuclideanSpace ℝ (Fin n))
local macro "I_R" : term => `(ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ))
local macro "I_S" : term => `(ModelWithCorners.prod (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
local macro "I_RS" : term =>
  `(ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 n))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
local macro "CotR" : term => `(CotangentBundle 𝓘(ℝ, ℝ) ℝ)
local macro "CotS" : term => `(CotangentBundle (𝓡 n) (sphere (0 : E) 1))
local macro "CotRS" : term =>
  `(CotangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 n)) (ℝ × sphere (0 : E) 1))
local macro "ωR" : term => `(CotangentBundle.symplecticForm 𝓘(ℝ, ℝ) ℝ)
local macro "ωS" : term => `(CotangentBundle.symplecticForm (𝓡 n) (sphere (0 : E) 1))
local macro "ωRS" : term =>
  `(CotangentBundle.symplecticForm (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 n)) (ℝ × sphere (0 : E) 1))

/-- The cotangent bundle `T* S(E)` is a real-analytic manifold. -/
theorem isManifold_cotangentSphere : IsManifold I_S ω CotS := inferInstance

/-- The canonical symplectic form on `T* S(E)` is real-analytic (`C^ω`). -/
theorem isSmoothForm_symplecticForm_sphere : IsSmoothForm I_S ω ωS.1 :=
  CotangentBundle.isSmoothForm_symplecticForm

/-- The extended cotangent bundle `T*(ℝ × S(E))` is a real-analytic manifold. -/
theorem isManifold_cotangentRealSphere : IsManifold I_RS ω CotRS := inferInstance

/-- The canonical symplectic form on `T*(ℝ × S(E))` is real-analytic (`C^ω`). -/
theorem isSmoothForm_symplecticForm_realSphere : IsSmoothForm I_RS ω ωRS.1 :=
  CotangentBundle.isSmoothForm_symplecticForm

/-- Ambient tangent-orthogonal realization `T* S(E) → E × E` sending `(a, α)` to `((a : E), b)`
where `b ∈ (ℝ ∙ a)ᗮ` is the unique vector satisfying `α v = ⟪b, d(Subtype.val)_a v⟫_ℝ`. -/
def cotangentSphereToProd (z : CotS) : E × E :=
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  ((z.proj : E), ((InnerProductSpace.toDual ℝ (ℝ ∙ (z.proj : E))ᗮ).symm
    (z.2.comp (sphereTangentEquiv z.proj).symm.toContinuousLinearMap) : E))

theorem cotangentSphereToProd_def (z : CotS) :
    cotangentSphereToProd z =
      have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
      ((z.proj : E), ((InnerProductSpace.toDual ℝ (ℝ ∙ (z.proj : E))ᗮ).symm
        (z.2.comp (sphereTangentEquiv z.proj).symm.toContinuousLinearMap) : E)) := (rfl)

@[simp, grind =] theorem cotangentSphereToProd_fst (z : CotS) :
    (cotangentSphereToProd z).1 = (z.proj : E) := (rfl)

theorem norm_cotangentSphereToProd_fst (z : CotS) :
    ‖(cotangentSphereToProd z).1‖ = 1 := norm_eq_of_mem_sphere z.proj

theorem inner_cotangentSphereToProd (z : CotS) :
    ⟪(cotangentSphereToProd z).1, (cotangentSphereToProd z).2⟫_ℝ = 0 := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _)
    ((InnerProductSpace.toDual ℝ (ℝ ∙ (z.proj : E))ᗮ).symm
      (z.2.comp (sphereTangentEquiv z.proj).symm.toContinuousLinearMap)).2

/-- The momentum vector `(cotangentSphereToProd z).2` represents `z.2` via the inner product. -/
theorem inner_cotangentSphereToProd_snd_mvfderiv (z : CotS) (v : TangentSpace (𝓡 n) z.proj) :
    ⟪(cotangentSphereToProd z).2, mvfderiv (𝓡 n) ((↑) : SE → E) z.proj v⟫_ℝ = z.2 v := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  rw [mvfderiv_apply_eq_mfderiv_apply, ← coe_sphereTangentEquiv_apply]
  change ⟪(InnerProductSpace.toDual ℝ (ℝ ∙ (z.proj : E))ᗮ).symm
      (z.2.comp (sphereTangentEquiv z.proj).symm.toContinuousLinearMap),
    sphereTangentEquiv z.proj v⟫_ℝ = z.2 v
  rw [InnerProductSpace.toDual_symm_apply]; simp

/-- Uniqueness characterization of `(cotangentSphereToProd z).2`. -/
theorem cotangentSphereToProd_snd_eq_iff (z : CotS) (b : E) :
    (cotangentSphereToProd z).2 = b ↔ ⟪(z.proj : E), b⟫_ℝ = 0 ∧
      ∀ v : TangentSpace (𝓡 n) z.proj, z.2 v = ⟪b, mvfderiv (𝓡 n) ((↑) : SE → E) z.proj v⟫_ℝ := by
  refine ⟨fun h ↦ h ▸ ⟨inner_cotangentSphereToProd z, fun v ↦
      (inner_cotangentSphereToProd_snd_mvfderiv z v).symm⟩, fun ⟨horth, hpair⟩ ↦ ?_⟩
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  obtain ⟨v, hv⟩ := (sphereTangentEquiv (n := n) z.proj).surjective
    ⟨(cotangentSphereToProd z).2 - b,
      Submodule.sub_mem _
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_cotangentSphereToProd z))
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr horth)⟩
  have h0 : ⟪(cotangentSphereToProd z).2 - b, mvfderiv (𝓡 n) ((↑) : SE → E) z.proj v⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_cotangentSphereToProd_snd_mvfderiv, hpair v, sub_self]
  rw [mvfderiv_apply_eq_mfderiv_apply, ← coe_sphereTangentEquiv_apply, congrArg Subtype.val hv]
    at h0
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- Construct a covector on `S(E)` at `a` from `b : E` via `v ↦ ⟪b, d(Subtype.val)_a v⟫_ℝ`. -/
def cotangentSphereOfVec (a : SE) (b : E) : CotS :=
  TotalSpace.mk' (EucN →L[ℝ] ℝ) a ((innerSL ℝ b).comp (mvfderiv (𝓡 n) ((↑) : SE → E) a))

theorem cotangentSphereOfVec_def (a : SE) (b : E) :
    cotangentSphereOfVec (n := n) a b =
      TotalSpace.mk' (EucN →L[ℝ] ℝ) a ((innerSL ℝ b).comp (mvfderiv (𝓡 n) ((↑) : SE → E) a)) :=
  (rfl)

@[simp, grind =] theorem cotangentSphereOfVec_proj (a : SE) (b : E) :
    (cotangentSphereOfVec (n := n) a b).proj = a := (rfl)

@[simp, grind =] theorem cotangentSphereOfVec_snd_apply (a : SE) (b : E)
    (v : TangentSpace (𝓡 n) a) :
    (cotangentSphereOfVec (n := n) a b).2 v = ⟪b, mvfderiv (𝓡 n) ((↑) : SE → E) a v⟫_ℝ := (rfl)

/-- `cotangentSphereToProd ∘ cotangentSphereOfVec` orthogonally projects `b` onto `a^⊥`. -/
@[simp, grind =] theorem cotangentSphereToProd_cotangentSphereOfVec (a : SE) (b : E) :
    cotangentSphereToProd (cotangentSphereOfVec (n := n) a b) =
      ((a : E), b - ⟪(a : E), b⟫_ℝ • (a : E)) := by
  refine Prod.ext rfl ((cotangentSphereToProd_snd_eq_iff _ _).mpr ⟨?_, fun v ↦ ?_⟩)
  · rw [cotangentSphereOfVec_proj, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere a, one_pow, mul_one, sub_self]
  · let v' : TangentSpace (𝓡 n) a := v
    change (cotangentSphereOfVec (n := n) a b).2 v' =
      ⟪b - ⟪(a : E), b⟫_ℝ • (a : E), mvfderiv (𝓡 n) ((↑) : SE → E) a v'⟫_ℝ
    rw [cotangentSphereOfVec_snd_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      inner_coe_mvfderiv_subtypeVal_sphere a v', mul_zero, sub_zero]

/-- Reconstructing a covector from its ambient representative recovers the original covector. -/
@[simp, grind =] theorem cotangentSphereOfVec_cotangentSphereToProd (z : CotS) :
    cotangentSphereOfVec (n := n) z.proj (cotangentSphereToProd z).2 = z :=
  CotangentBundle.ext rfl fun v ↦ inner_cotangentSphereToProd_snd_mvfderiv z v

/-- The ambient realization `cotangentSphereToProd` is injective. -/
theorem injective_cotangentSphereToProd : Injective (cotangentSphereToProd (E := E) (n := n)) :=
  fun z₁ z₂ h ↦ by
    rw [← cotangentSphereOfVec_cotangentSphereToProd z₁,
      ← cotangentSphereOfVec_cotangentSphereToProd z₂, Subtype.ext (congrArg Prod.fst h),
      congrArg Prod.snd h]

/-- The range of `cotangentSphereToProd` is `{(q, p) ∈ E × E | ‖q‖ = 1 ∧ ⟪q, p⟫_ℝ = 0}`. -/
theorem range_cotangentSphereToProd :
    range (cotangentSphereToProd (E := E) (n := n)) =
      {x : E × E | ‖x.1‖ = 1 ∧ ⟪x.1, x.2⟫_ℝ = 0} := by
  ext ⟨q, p⟩
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ ⟨norm_cotangentSphereToProd_fst z, inner_cotangentSphereToProd z⟩,
    fun ⟨hq, hqp⟩ ↦ ⟨cotangentSphereOfVec (n := n) ⟨q, mem_sphere_zero_iff_norm.mpr hq⟩ p, ?_⟩⟩
  rw [cotangentSphereToProd_cotangentSphereOfVec, hqp, zero_smul, sub_zero]

/-- The ambient covector constructor `(a, b) ↦ cotangentSphereOfVec a b` is `C^ω`. -/
theorem contMDiff_cotangentSphereOfVec :
    ContMDiff ((𝓡 n).prod 𝓘(ℝ, E)) I_S ω
      (Function.uncurry (cotangentSphereOfVec (E := E) (n := n))) := by
  let Ψ : SE × E → CotangentBundle 𝓘(ℝ, E) E := fun p ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (p.1 : E)
    ((innerSL ℝ p.2).comp (NormedSpace.fromTangentSpace (p.1 : E)).toContinuousLinearMap)
  have hΨ : ContMDiff ((𝓡 n).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ω Ψ := fun p ↦ by
    rw [contMDiffAt_hom_bundle]
    refine ⟨(contMDiff_coe_sphere.comp contMDiff_fst).contMDiffAt, ?_⟩
    rw [show (fun q : SE × E ↦ ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) ℝ
        (Trivial E ℝ) (Ψ p).proj (Ψ q).proj (Ψ p).proj (Ψ q).proj (Ψ q).2) = fun q ↦ innerSL ℝ q.2
      from funext fun q ↦ ContinuousLinearMap.ext fun v ↦ by
        simp [Ψ, ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
          Trivial.continuousLinearMapAt_trivialization]; rfl]
    exact ((innerSL ℝ).contDiff.contMDiff.comp contMDiff_snd).contMDiffAt
  rw [show Function.uncurry (cotangentSphereOfVec (E := E) (n := n)) = fun p : SE × E ↦
      TotalSpace.mk' (EucN →L[ℝ] ℝ) p.1 ((Ψ p).2.comp (mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : SE → E) p.1))
    from funext fun ⟨a, b⟩ ↦ CotangentBundle.ext rfl fun v ↦ let v' : TangentSpace (𝓡 n) a := v
      (cotangentSphereOfVec_snd_apply a b v').trans (by rw [mvfderiv_apply_eq_mfderiv_apply]; rfl)]
  exact CotangentBundle.contMDiff_mk_comp_mfderiv (Ψ := Ψ) (g := Prod.fst) (f := ((↑) : SE → E))
    (m := ω) (n := ω) (fun _ ↦ rfl) hΨ contMDiff_fst contMDiff_coe_sphere (by simp)

/-- The ambient realization `cotangentSphereToProd : T* S(E) → E × E` is real-analytic (`C^ω`). -/
theorem contMDiff_cotangentSphereToProd :
    ContMDiff I_S 𝓘(ℝ, E × E) ω (cotangentSphereToProd (E := E) (n := n)) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  refine (contMDiff_coe_sphere.comp (contMDiff_proj _)).prodMk_space fun z₀ ↦ ?_
  set a₀ := z₀.proj; set φ := extChartAt (𝓡 n) a₀; set D := fderiv ℝ (((↑) : SE → E) ∘ φ.symm)
  have hD_cd : ContDiff ℝ ω D :=
    (contDiff_coe_comp_stereographic'_symm (-a₀) (k := ω)).fderiv_right (by simp)
  let adjE : (EucN →L[ℝ] E) ≃L[ℝ] (E →L[ℝ] EucN) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EucN) (F := E)).toContinuousLinearEquiv
  set G : EucN → (EucN →L[ℝ] EucN) := fun q ↦ (adjE (D q)).comp (D q)
  have hG_inv (q : EucN) : (G q).IsInvertible := by
    have hinj : Injective (G q) := (injective_iff_map_eq_zero _).mpr fun u hu ↦ by
      have hadj := ContinuousLinearMap.adjoint_inner_left (D q) u (D q u)
      change ⟪G q u, u⟫_ℝ = ⟪D q u, D q u⟫_ℝ at hadj; rw [hu, inner_zero_left] at hadj
      exact (injective_iff_map_eq_zero (D q)).mp
        (injective_fderiv_coe_comp_stereographic'_symm (-a₀) q) u (inner_self_eq_zero.mp hadj.symm)
    exact ⟨(LinearEquiv.ofBijective (G q).toLinearMap
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, rfl⟩
  let Rinv := (InnerProductSpace.toDual ℝ EucN).symm.toContinuousLinearEquiv
  set w₀ := extChartAt I_S z₀ z₀
  have hinv_cd : ContDiffAt ℝ ω (ContinuousLinearMap.inverse ∘ (G ∘ Prod.fst)) w₀ :=
    ContDiffAt.comp w₀ ((hG_inv w₀.1).contDiffAt_map_inverse (n := ω))
      (((adjE.contDiff.comp hD_cd).clm_comp hD_cd).comp contDiff_fst).contDiffAt
  refine ((((hD_cd.comp contDiff_fst).contDiffAt.clm_apply
      (hinv_cd.clm_apply (Rinv.contDiff.comp contDiff_snd).contDiffAt)).contMDiffAt).comp z₀
      contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I_S) z₀] with z hz
  have ha_src : z.proj ∈ (chartAt EucN a₀).source :=
    (by simpa [extChartAt_source, FiberBundle.chartedSpace_chartAt] using hz : _ ∧ _).1
  set q := φ z.proj
  set p := z.2.comp ((trivializationAt EucN (TangentSpace (𝓡 n)) a₀).symmL ℝ z.proj)
  change (cotangentSphereToProd z).2 =
    (fun qp : EucN × (EucN →L[ℝ] ℝ) ↦ D qp.1 ((G qp.1).inverse (Rinv qp.2))) (extChartAt I_S z₀ z)
  rw [CotangentBundle.extChartAt_apply z₀ z]
  have hq_tgt : q ∈ φ.target := φ.map_source (by simpa [φ, extChartAt_source] using ha_src)
  have hφ_md : MDifferentiableAt 𝓘(ℝ, EucN) (𝓡 n) φ.symm q :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 n) a₀ q hq_tgt).mdifferentiableWithinAt
      one_ne_zero).mdifferentiableAt ((isOpen_extChartAt_target (I := 𝓡 n) a₀).mem_nhds hq_tgt)
  have hD_eq : D q = (mvfderiv (𝓡 n) ((↑) : SE → E) z.proj).comp
      ((trivializationAt EucN (TangentSpace (𝓡 n)) a₀).symmL ℝ z.proj) := by
    have huq : UniqueMDiffWithinAt 𝓘(ℝ, EucN) (range 𝓘(ℝ, EucN)) q := by
      rw [modelWithCornersSelf_coe, range_id]; exact uniqueMDiffWithinAt_univ (I := 𝓘(ℝ, EucN))
    have htriv : mfderiv 𝓘(ℝ, EucN) (𝓡 n) φ.symm q =
        (trivializationAt EucN (TangentSpace (𝓡 n)) a₀).symmL ℝ z.proj := by
      rw [TangentBundle.symmL_trivializationAt (I := 𝓡 n) ha_src,
        mfderivWithin_eq_mfderiv huq hφ_md]
    ext u
    have hc := mvfderiv_comp_apply (I := 𝓘(ℝ, EucN)) (I' := 𝓡 n) q
      ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero (x := φ.symm q)) hφ_md
      ((NormedSpace.fromTangentSpace q).symm u)
    have hfl := DFunLike.congr_fun
      (mvfderiv_eq_fderiv (𝕜 := ℝ) (f := ((↑) : SE → E) ∘ φ.symm) (x := q))
      ((NormedSpace.fromTangentSpace q).symm u)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hfl
    exact hfl.symm.trans <| hc.trans <| by
      rw [htriv, φ.left_inv (by simpa [φ, extChartAt_source] using ha_src)]; rfl
  refine (cotangentSphereToProd_snd_eq_iff z (D q ((G q).inverse (Rinv p)))).mpr ⟨?_, fun v ↦ ?_⟩
  · rw [hD_eq, ContinuousLinearMap.comp_apply]; exact inner_coe_mvfderiv_subtypeVal_sphere z.proj _
  · set u := (trivializationAt EucN (TangentSpace (𝓡 n)) a₀).continuousLinearMapAt ℝ z.proj v
    have hv := Trivialization.symmL_continuousLinearMapAt (R := ℝ)
      (trivializationAt EucN (TangentSpace (𝓡 n)) a₀) ha_src v
    rw [show mvfderiv (𝓡 n) ((↑) : SE → E) z.proj v = D q u by
        rw [hD_eq, ContinuousLinearMap.comp_apply, hv], ← ContinuousLinearMap.adjoint_inner_left]
    change z.2 v = ⟪G q ((G q).inverse (Rinv p)), u⟫_ℝ
    rw [(hG_inv q).self_apply_inverse]
    change z.2 v = ⟪(InnerProductSpace.toDual ℝ EucN).symm p, u⟫_ℝ
    rw [InnerProductSpace.toDual_symm_apply]; exact congrArg z.2 hv.symm

/-- `cotangentSphereToProd : T* S(E) → E × E` is a real-analytic (`C^ω`) smooth embedding. -/
theorem isSmoothEmbedding_cotangentSphereToProd :
    IsSmoothEmbedding I_S 𝓘(ℝ, E × E) ω (cotangentSphereToProd (E := E) (n := n)) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let U : Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let L_open : U × E → CotS := fun x ↦ cotangentSphereOfVec (n := n) ⟨NormedSpace.normalize x.1.1,
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize_eq_one_iff.mpr x.1.2)⟩ x.2
  have hL_cd : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) I_S ω L_open := contMDiff_cotangentSphereOfVec.comp
    ((contMDiff_normalize_sphere.comp contMDiff_fst).prodMk contMDiff_snd)
  let ι₀ : CotS → U × E := fun z ↦
    (⟨(cotangentSphereToProd z).1, ne_zero_of_mem_unit_sphere z.proj⟩, (cotangentSphereToProd z).2)
  have hL_left : LeftInverse L_open ι₀ := fun z ↦ by
    have hpt : (⟨NormedSpace.normalize (ι₀ z).1.1, mem_sphere_zero_iff_norm.mpr
        (NormedSpace.norm_normalize_eq_one_iff.mpr (ι₀ z).1.2)⟩ : SE) = z.proj :=
      Subtype.ext (by simp [ι₀, NormedSpace.normalize, norm_eq_of_mem_sphere z.proj])
    change cotangentSphereOfVec (n := n) _ (cotangentSphereToProd z).2 = z
    rw [hpt]; exact cotangentSphereOfVec_cotangentSphereToProd z
  have hι₀_cd : ContMDiff I_S (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ω ι₀ :=
    (contMDiff_coe_sphere_compl_zero.comp (contMDiff_proj _)).prodMk
      ((ContinuousLinearMap.snd ℝ E E).contDiff.contMDiff.comp contMDiff_cotangentSphereToProd)
  have hι₀_imm := hι₀_cd.isImmersion_of_leftInverse (by simp)
    (fun z ↦ (hL_cd (ι₀ z)).mdifferentiableAt (by simp)) hL_left
  refine ⟨contMDiff_cotangentSphereToProd.isImmersion_of_injective_mfderiv (by simp) fun z ↦ ?_,
    (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id).comp
      (Function.LeftInverse.isEmbedding hL_left hL_cd.continuous hι₀_cd.continuous)⟩
  let eProd : (E × E) ≃ₘ^ω⟮𝓘(ℝ, E).prod 𝓘(ℝ, E), 𝓘(ℝ, E × E)⟯ (E × E) :=
    { toEquiv := Equiv.refl (E × E)
      contMDiff_toFun := contMDiff_prod_modelWithCornersSelf_iff.mpr contMDiff_id
      contMDiff_invFun := (ContinuousLinearMap.fst ℝ E E).contDiff.contMDiff.prodMk
        (ContinuousLinearMap.snd ℝ E E).contDiff.contMDiff }
  have hj_imm : IsImmersion (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × E) ω
      (eProd ∘ Prod.map Subtype.val id) :=
    Diffeomorph.isImmersion_comp eProd (by simp)
      ((IsSmoothEmbedding.of_opens (I := 𝓘(ℝ, E)) (n := ω) U).prodMap
        (IsSmoothEmbedding.id (I := 𝓘(ℝ, E)) (n := ω) (M := E))).isImmersion
  change Injective (mfderiv I_S 𝓘(ℝ, E × E) ((eProd ∘ Prod.map Subtype.val id) ∘ ι₀) z)
  rw [mfderiv_comp z (hj_imm.contMDiff.mdifferentiableAt (by simp))
      (hι₀_cd.mdifferentiableAt (by simp))]
  exact (hj_imm.mfderiv_injective (by simp) (ι₀ z)).comp (hι₀_imm.mfderiv_injective (by simp) z)

/-- `cotangentSphereToProd` pulls `stdLiouvilleForm E` back to `CotangentBundle.liouvilleForm`. -/
theorem mpullback_cotangentSphereToProd_stdLiouvilleForm :
    SmoothForm.mpullback (cotangentSphereToProd (E := E) (n := n))
        (contMDiff_cotangentSphereToProd.of_le le_top) (stdLiouvilleForm E) =
      CotangentBundle.liouvilleForm (𝓡 n) SE := by
  apply Subtype.ext; funext z; ext v
  rw [SmoothForm.mpullback_apply, CotangentBundle.liouvilleForm_apply,
    stdLiouvilleForm_apply (cotangentSphereToProd z)
      (fun i ↦ mfderiv _ _ cotangentSphereToProd z (v i))]
  have h1 := (ContinuousLinearMap.fst ℝ E E).mvfderiv_comp_apply
    ((contMDiff_cotangentSphereToProd z).mdifferentiableAt (by simp)) (v 0)
  have h2 := mvfderiv_comp_apply z ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiff_proj (IB := 𝓡 n) (F := EucN →L[ℝ] ℝ)
      (fun x : SE ↦ TangentSpace (𝓡 n) x →L[ℝ] ℝ) z).mdifferentiableAt one_ne_zero) (v 0)
  rw [show (mfderiv I_S 𝓘(ℝ, E × E) cotangentSphereToProd z (v 0)).1 =
      mvfderiv (𝓡 n) ((↑) : SE → E) z.proj (mfderiv I_S (𝓡 n) TotalSpace.proj z (v 0)) from
    h1.symm.trans h2, inner_cotangentSphereToProd_snd_mvfderiv]

/-- `cotangentSphereToProd` pulls `(stdSymplecticForm (V := E)).constSmooth` back to `ωS`. -/
theorem mpullback_cotangentSphereToProd_stdSymplecticForm [FiniteDimensional ℝ E] :
    SmoothForm.mpullback (cotangentSphereToProd (E := E) (n := n))
        (contMDiff_cotangentSphereToProd.of_le le_top) (stdSymplecticForm (V := E)).constSmooth =
      ωS := by
  rw [← neg_mextDerivₗ_stdLiouvilleForm, map_neg, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_cotangentSphereToProd_stdLiouvilleForm,
    CotangentBundle.symplecticForm_eq_neg_mextDerivₗ]

private theorem eval₂_symplecticForm_sphere [FiniteDimensional ℝ E] (z : CotS)
    (v w : TangentSpace I_S z) :
    (ωS).eval₂ z v w = stdSymplecticForm (V := E) (mvfderiv I_S cotangentSphereToProd z v)
      (mvfderiv I_S cotangentSphereToProd z w) := by
  rw [← mpullback_cotangentSphereToProd_stdSymplecticForm (E := E) (n := n),
    SmoothForm.eval₂_mpullback, SymplecticForm.eval₂_constSmooth_mfderiv_eq]

/-- The tangent image of `cotangentSphereToProd` at `z` is `ker(dF₁) ∩ ker(dF₂)`. -/
theorem range_mvfderiv_cotangentSphereToProd (z : CotS) :
    (mvfderiv I_S (cotangentSphereToProd (E := E) (n := n)) z).range =
      LinearMap.ker (fderiv ℝ sphereConstraintPos (cotangentSphereToProd z)).toLinearMap ⊓
        LinearMap.ker (fderiv ℝ sphereConstraintMom (cotangentSphereToProd z)).toLinearMap := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  set x := cotangentSphereToProd z
  set D := mvfderiv I_S (cotangentSphereToProd (E := E) (n := n)) z
  have hι_md := (contMDiff_cotangentSphereToProd z).mdifferentiableAt (by simp)
  have hle : D.range ≤ LinearMap.ker (fderiv ℝ sphereConstraintPos x).toLinearMap ⊓
      LinearMap.ker (fderiv ℝ sphereConstraintMom x).toLinearMap := by
    rintro _ ⟨v, rfl⟩
    have hc1 := mvfderiv_comp_apply_of_differentiableAt (g := cotangentSphereToProd)
      (hasFDerivAt_sphereConstraintPos x).differentiableAt hι_md v
    rw [show sphereConstraintPos ∘ cotangentSphereToProd (E := E) (n := n) = fun _ ↦ 0 from
      funext fun _ ↦ by simp [sphereConstraintPos], mvfderiv_const, zero_apply] at hc1
    have hc2 := mvfderiv_comp_apply_of_differentiableAt (g := cotangentSphereToProd)
      (hasFDerivAt_sphereConstraintMom x).differentiableAt hι_md v
    rw [show sphereConstraintMom ∘ cotangentSphereToProd (E := E) (n := n) = fun _ ↦ 0 from
      funext inner_cotangentSphereToProd, mvfderiv_const, zero_apply] at hc2
    exact ⟨hc1.symm, hc2.symm⟩
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hinj : Injective D := fun u v huv ↦
    (isSmoothEmbedding_cotangentSphereToProd (E := E) (n := n)).isImmersion.mfderiv_injective
      (by simp) z (congrArg (NormedSpace.fromTangentSpace x).symm huv)
  have hdim_range : finrank ℝ D.range = 2 * n := by
    rw [LinearMap.finrank_range_of_inj hinj]
    change finrank ℝ (EucN × (EucN →L[ℝ] ℝ)) = 2 * n
    rw [Module.finrank_prod, finrank_strongDual_eq, finrank_euclideanSpace_fin]; omega
  let dF : E × E →ₗ[ℝ] ℝ × ℝ :=
    (fderiv ℝ sphereConstraintPos x).toLinearMap.prod (fderiv ℝ sphereConstraintMom x).toLinearMap
  have hsurj : Surjective dF := fun ⟨u, w⟩ ↦ ⟨((u / 2) • x.1, w • x.1), Prod.ext
    (by change fderiv ℝ sphereConstraintPos x ((u / 2) • x.1, w • x.1) = u
        rw [(hasFDerivAt_sphereConstraintPos x).fderiv]; simp [x])
    (by change fderiv ℝ sphereConstraintMom x ((u / 2) • x.1, w • x.1) = w
        have h21 := (real_inner_comm x.1 x.2).trans (inner_cotangentSphereToProd z)
        have h11 : ⟪x.1, x.1⟫_ℝ = 1 :=
          (real_inner_self_eq_norm_sq x.1).trans (by rw [norm_cotangentSphereToProd_fst, one_pow])
        rw [(hasFDerivAt_sphereConstraintMom x).fderiv, ContinuousLinearMap.coprod_apply,
          innerSL_apply_apply, innerSL_apply_apply, inner_smul_right, inner_smul_right, h21, h11]
        ring)⟩
  have hdim_ker : finrank ℝ (LinearMap.ker dF) = 2 * n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker dF
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
      Module.finrank_prod, (Fact.out : finrank ℝ E = n + 1)] at hrn
    omega
  rw [hdim_range, ← LinearMap.ker_prod, hdim_ker]

/-- **Dirac bracket theorem on `T* S(E)`.** For any `f, g : E × E → ℝ` differentiable at
`cotangentSphereToProd z`, `{f ∘ ι, g ∘ ι}_{T* S(E)}(z) = sphereDiracBracket f g (ι z)`. -/
theorem poissonBracket_comp_cotangentSphereToProd [FiniteDimensional ℝ E]
    {f g : E × E → ℝ} {z : CotS} (hf : DifferentiableAt ℝ f (cotangentSphereToProd z))
    (hg : DifferentiableAt ℝ g (cotangentSphereToProd z)) :
    (ωS).poissonBracket (f ∘ cotangentSphereToProd) (g ∘ cotangentSphereToProd) z =
      sphereDiracBracket f g (cotangentSphereToProd z) := by
  set x := cotangentSphereToProd z; let ω₀ := stdSymplecticForm (V := E)
  set D := mvfderiv I_S (cotangentSphereToProd (E := E) (n := n)) z
  have hι_md := (contMDiff_cotangentSphereToProd z).mdifferentiableAt (by simp)
  have hF1F2 : ω₀.poissonBracket sphereConstraintPos sphereConstraintMom x = 2 := by
    rw [stdSymplecticForm_poissonBracket_sphereConstraints, norm_cotangentSphereToProd_fst,
      one_pow, mul_one]
  set α : ℝ := -(ω₀.poissonBracket g sphereConstraintMom x / 2)
  set β : ℝ := ω₀.poissonBracket g sphereConstraintPos x / 2
  set Y : E × E := ω₀.hamiltonianVectorField g x +
    α • ω₀.hamiltonianVectorField sphereConstraintPos x +
    β • ω₀.hamiltonianVectorField sphereConstraintMom x
  have hY_mem : Y ∈ D.range := by
    rw [range_mvfderiv_cotangentSphereToProd z]; refine ⟨?_, ?_⟩
    · change fderiv ℝ sphereConstraintPos x Y = 0
      simp only [Y, map_add, map_smul, smul_eq_mul, ← SymplecticForm.poissonBracket_eq_fderiv,
        SymplecticForm.poissonBracket_self, mul_zero, add_zero, hF1F2, α, β]
      rw [← SymplecticForm.neg_poissonBracket _ g sphereConstraintPos x]; ring
    · change fderiv ℝ sphereConstraintMom x Y = 0
      simp only [Y, map_add, map_smul, smul_eq_mul, ← SymplecticForm.poissonBracket_eq_fderiv,
        SymplecticForm.poissonBracket_self, mul_zero, add_zero, α, β]
      rw [← SymplecticForm.neg_poissonBracket _ sphereConstraintMom sphereConstraintPos x, hF1F2,
        ← SymplecticForm.neg_poissonBracket _ g sphereConstraintMom x]; ring
  obtain ⟨w, hw⟩ := hY_mem; have hw' : D w = Y := hw
  have hnd := (CotangentBundle.isSymplectic_symplecticForm (I := 𝓡 n) (M := SE)).isNondegenerate
  have hw_ham : w = (ωS).hamiltonianVectorField (g ∘ cotangentSphereToProd) z := by
    refine (hnd.isInvertible_flat z).injective (ContinuousLinearMap.ext fun v ↦ ?_)
    have hDv_ker : D v ∈ LinearMap.ker (fderiv ℝ sphereConstraintPos x).toLinearMap ⊓
        LinearMap.ker (fderiv ℝ sphereConstraintMom x).toLinearMap := by
      rw [← range_mvfderiv_cotangentSphereToProd z]; exact LinearMap.mem_range_self _ v
    have hDv1 : fderiv ℝ sphereConstraintPos x (D v) = 0 := hDv_ker.1
    have hDv2 : fderiv ℝ sphereConstraintMom x (D v) = 0 := hDv_ker.2
    rw [SmoothTwoForm.flat_apply, hnd.flat_hamiltonianVectorField,
      eval₂_symplecticForm_sphere z w v, hw']
    change ω₀.toBilinForm Y (D v) = _
    simp only [Y, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    change ω₀ (ω₀.hamiltonianVectorField g x) (D v) +
      α * ω₀ (ω₀.hamiltonianVectorField sphereConstraintPos x) (D v) +
      β * ω₀ (ω₀.hamiltonianVectorField sphereConstraintMom x) (D v) = _
    rw [ω₀.apply_hamiltonianVectorField, ω₀.apply_hamiltonianVectorField,
      ω₀.apply_hamiltonianVectorField, hDv1, hDv2, mul_zero, mul_zero, add_zero, add_zero]
    exact (mvfderiv_comp_apply_of_differentiableAt (g := cotangentSphereToProd) hg hι_md v).symm
  rw [hnd.poissonBracket_eq_mvfderiv, ← hw_ham,
    mvfderiv_comp_apply_of_differentiableAt (g := cotangentSphereToProd) hf hι_md w]
  change fderiv ℝ f x (D w) = _
  rw [hw', sphereDiracBracket_def, norm_cotangentSphereToProd_fst, one_pow, mul_one]
  simp only [Y, map_add, map_smul, smul_eq_mul, ← SymplecticForm.poissonBracket_eq_fderiv, α, β]
  rw [← SymplecticForm.neg_poissonBracket _ sphereConstraintMom g x,
    ← SymplecticForm.neg_poissonBracket _ sphereConstraintPos g x]; ring

/-- Ambient position coordinate `z ↦ ⟪u, (cotangentSphereToProd z).1⟫_ℝ` on `T* S(E)`. -/
def spherePosCoord (u : E) (z : CotS) : ℝ := ⟪u, (cotangentSphereToProd z).1⟫_ℝ

/-- Ambient momentum coordinate `z ↦ ⟪u, (cotangentSphereToProd z).2⟫_ℝ` on `T* S(E)`. -/
def sphereMomCoord (u : E) (z : CotS) : ℝ := ⟪u, (cotangentSphereToProd z).2⟫_ℝ

theorem spherePosCoord_def (u : E) (z : CotS) :
    spherePosCoord u z = ⟪u, (cotangentSphereToProd z).1⟫_ℝ := (rfl)

theorem sphereMomCoord_def (u : E) (z : CotS) :
    sphereMomCoord u z = ⟪u, (cotangentSphereToProd z).2⟫_ℝ := (rfl)

@[simp, grind =] theorem spherePosCoord_cotangentSphereOfVec (u : E) (a : SE) (b : E) :
    spherePosCoord u (cotangentSphereOfVec (n := n) a b) = ⟪u, (a : E)⟫_ℝ := by
  rw [spherePosCoord_def, cotangentSphereToProd_cotangentSphereOfVec]

@[simp, grind =] theorem sphereMomCoord_cotangentSphereOfVec (u : E) (a : SE) (b : E) :
    sphereMomCoord u (cotangentSphereOfVec (n := n) a b) =
      ⟪u, b⟫_ℝ - ⟪(a : E), b⟫_ℝ * ⟪u, (a : E)⟫_ℝ := by
  rw [sphereMomCoord_def, cotangentSphereToProd_cotangentSphereOfVec, inner_sub_right,
    inner_smul_right]

/-- Intrinsic position-position Poisson bracket on `T* S(E)`: `{⟪u, q⟫, ⟪w, q⟫} = 0`. -/
theorem poissonBracket_spherePosCoord_spherePosCoord (u w : E) (z : CotS) :
    (ωS).poissonBracket (spherePosCoord u) (spherePosCoord w) z = 0 := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  set x := cotangentSphereToProd z
  have hu := hasFDerivAt_inner_fst u x; have hw := hasFDerivAt_inner_fst w x
  have h1 := hasFDerivAt_sphereConstraintPos x
  rw [show spherePosCoord u = (fun y : E × E ↦ ⟪u, y.1⟫_ℝ) ∘ cotangentSphereToProd from rfl,
    show spherePosCoord w = (fun y : E × E ↦ ⟪w, y.1⟫_ℝ) ∘ cotangentSphereToProd from rfl,
    poissonBracket_comp_cotangentSphereToProd hu.differentiableAt hw.differentiableAt,
    sphereDiracBracket_def, stdSymplecticForm_poissonBracket hu hw,
    stdSymplecticForm_poissonBracket hu h1, stdSymplecticForm_poissonBracket h1 hw]; simp

/-- Intrinsic position-momentum Poisson bracket: `{⟪u, q⟫, ⟪w, p⟫} = ⟪u, w⟫ - ⟪u, q⟫ ⟪w, q⟫`. -/
theorem poissonBracket_spherePosCoord_sphereMomCoord (u w : E) (z : CotS) :
    (ωS).poissonBracket (spherePosCoord u) (sphereMomCoord w) z =
      ⟪u, w⟫_ℝ - spherePosCoord u z * spherePosCoord w z := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  set x := cotangentSphereToProd z
  have hu := hasFDerivAt_inner_fst u x; have hw := hasFDerivAt_inner_snd w x
  have h1 := hasFDerivAt_sphereConstraintPos x; have h2 := hasFDerivAt_sphereConstraintMom x
  rw [show spherePosCoord u = (fun y : E × E ↦ ⟪u, y.1⟫_ℝ) ∘ cotangentSphereToProd from rfl,
    show sphereMomCoord w = (fun y : E × E ↦ ⟪w, y.2⟫_ℝ) ∘ cotangentSphereToProd from rfl,
    poissonBracket_comp_cotangentSphereToProd hu.differentiableAt hw.differentiableAt,
    sphereDiracBracket_def, norm_cotangentSphereToProd_fst, one_pow, mul_one,
    stdSymplecticForm_poissonBracket hu hw, stdSymplecticForm_poissonBracket hu h1,
    stdSymplecticForm_poissonBracket hu h2, stdSymplecticForm_poissonBracket h1 hw]
  simp only [Function.comp_apply, inner_zero_left, inner_zero_right, sub_zero, zero_mul, zero_sub,
    inner_smul_left, RCLike.conj_to_real, spherePosCoord_def]
  rw [real_inner_comm x.1 w]; ring

/-- Intrinsic momentum-momentum Poisson bracket:
`{⟪u, p⟫, ⟪w, p⟫} = ⟪w, q⟫⟪u, p⟫ - ⟪u, q⟫⟪w, p⟫`. -/
theorem poissonBracket_sphereMomCoord_sphereMomCoord (u w : E) (z : CotS) :
    (ωS).poissonBracket (sphereMomCoord u) (sphereMomCoord w) z =
      spherePosCoord w z * sphereMomCoord u z - spherePosCoord u z * sphereMomCoord w z := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  set x := cotangentSphereToProd z
  have hu := hasFDerivAt_inner_snd u x; have hw := hasFDerivAt_inner_snd w x
  have h1 := hasFDerivAt_sphereConstraintPos x; have h2 := hasFDerivAt_sphereConstraintMom x
  change _ = ⟪w, x.1⟫_ℝ * ⟪u, x.2⟫_ℝ - ⟪u, x.1⟫_ℝ * ⟪w, x.2⟫_ℝ
  rw [show sphereMomCoord u = (fun y : E × E ↦ ⟪u, y.2⟫_ℝ) ∘ cotangentSphereToProd from rfl,
    show sphereMomCoord w = (fun y : E × E ↦ ⟪w, y.2⟫_ℝ) ∘ cotangentSphereToProd from rfl,
    poissonBracket_comp_cotangentSphereToProd hu.differentiableAt hw.differentiableAt,
    sphereDiracBracket_def, norm_cotangentSphereToProd_fst, one_pow, mul_one,
    stdSymplecticForm_poissonBracket hu hw, stdSymplecticForm_poissonBracket hu h1,
    stdSymplecticForm_poissonBracket h2 hw, stdSymplecticForm_poissonBracket hu h2,
    stdSymplecticForm_poissonBracket h1 hw]
  simp only [inner_zero_left, inner_zero_right, sub_zero, zero_sub, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm x.1 w, real_inner_comm x.2 w]; ring

/-! ### Extended cotangent bundle `T*(ℝ × S(E))` and symplectic local diffeomorphism criterion -/

section RealSphere
private lemma covec_apply_eq_mul_symm {x : ℝ} (α : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    α v = (NormedSpace.fromTangentSpace x v) * α ((NormedSpace.fromTangentSpace x).symm 1) := by
  have hv : v = (NormedSpace.fromTangentSpace x v) • (NormedSpace.fromTangentSpace x).symm 1 :=
    (NormedSpace.fromTangentSpace x).injective (by simp)
  conv_lhs => rw [hv, map_smul, smul_eq_mul]

/-- Construct a covector in `T*(ℝ × S(E))` from coordinates `(t, h, a, b)`. -/
def cotangentRealSphereOfCoords (t h : ℝ) (a : SE) (b : E) : CotRS :=
  (CotangentBundle.prodDiffeomorph 𝓘(ℝ, ℝ) (𝓡 n) ℝ SE).symm
    (TotalSpace.mk' (ℝ →L[ℝ] ℝ) t (h • (NormedSpace.fromTangentSpace t).toContinuousLinearMap),
      cotangentSphereOfVec (n := n) a b)

/-- Coordinate embedding `T*(ℝ × S(E)) → ℝ × ℝ × E × E` sending `z` to `(t, h, (a : E), b)`. -/
def cotangentRealSphereToProd (z : CotRS) : ℝ × ℝ × E × E :=
  let p := CotangentBundle.prodDiffeomorph 𝓘(ℝ, ℝ) (𝓡 n) ℝ SE z
  let ab := cotangentSphereToProd p.2
  (p.1.proj, p.1.2 ((NormedSpace.fromTangentSpace p.1.proj).symm 1), ab.1, ab.2)

theorem cotangentRealSphereOfCoords_def (t h : ℝ) (a : SE) (b : E) :
    cotangentRealSphereOfCoords (n := n) t h a b =
      (CotangentBundle.prodDiffeomorph 𝓘(ℝ, ℝ) (𝓡 n) ℝ SE).symm
        (TotalSpace.mk' (ℝ →L[ℝ] ℝ) t (h • (NormedSpace.fromTangentSpace t).toContinuousLinearMap),
          cotangentSphereOfVec (n := n) a b) := (rfl)

theorem cotangentRealSphereToProd_def (z : CotRS) :
    cotangentRealSphereToProd z =
      let p := CotangentBundle.prodDiffeomorph 𝓘(ℝ, ℝ) (𝓡 n) ℝ SE z
      let ab := cotangentSphereToProd p.2
      (p.1.proj, p.1.2 ((NormedSpace.fromTangentSpace p.1.proj).symm 1), ab.1, ab.2) := (rfl)

@[simp, grind =] theorem cotangentRealSphereOfCoords_proj (t h : ℝ) (a : SE) (b : E) :
    (cotangentRealSphereOfCoords (n := n) t h a b).proj = (t, a) := by
  rw [cotangentRealSphereOfCoords_def, CotangentBundle.proj_prodDiffeomorph_symm,
    cotangentSphereOfVec_proj]

@[simp, grind =] theorem cotangentRealSphereToProd_ofCoords (t h : ℝ) (a : SE) (b : E) :
    cotangentRealSphereToProd (cotangentRealSphereOfCoords (n := n) t h a b) =
      (t, h, (a : E), b - ⟪(a : E), b⟫_ℝ • (a : E)) := by
  rw [cotangentRealSphereToProd_def, cotangentRealSphereOfCoords_def]
  dsimp only; rw [Diffeomorph.apply_symm_apply]; simp

@[simp, grind =] theorem cotangentRealSphereOfCoords_toProd (z : CotRS) :
    cotangentRealSphereOfCoords (n := n) (cotangentRealSphereToProd z).1
        (cotangentRealSphereToProd z).2.1 z.proj.2 (cotangentRealSphereToProd z).2.2.2 = z := by
  rw [cotangentRealSphereOfCoords_def, cotangentRealSphereToProd_def]
  set p := CotangentBundle.prodDiffeomorph 𝓘(ℝ, ℝ) (𝓡 n) ℝ SE z
  have h1 : TotalSpace.mk' (ℝ →L[ℝ] ℝ) p.1.proj
      (p.1.2 ((NormedSpace.fromTangentSpace p.1.proj).symm 1) •
        (NormedSpace.fromTangentSpace p.1.proj).toContinuousLinearMap) = p.1 :=
    CotangentBundle.ext rfl fun v ↦ by
      let v' : TangentSpace 𝓘(ℝ, ℝ) p.1.proj := v
      change (p.1.2 ((NormedSpace.fromTangentSpace p.1.proj).symm 1) •
        (NormedSpace.fromTangentSpace p.1.proj).toContinuousLinearMap) v' = p.1.2 v'
      rw [smul_apply, smul_eq_mul, covec_apply_eq_mul_symm p.1.2 v', mul_comm]; rfl
  have h2 : cotangentSphereOfVec (n := n) z.proj.2 (cotangentSphereToProd p.2).2 = p.2 := by
    rw [← CotangentBundle.proj_prodDiffeomorph_snd z]
    exact cotangentSphereOfVec_cotangentSphereToProd p.2
  dsimp only; rw [h1, h2]
  exact (CotangentBundle.prodDiffeomorph 𝓘(ℝ, ℝ) (𝓡 n) ℝ SE).symm_apply_apply z

/-- Time coordinate `t` on `T*(ℝ × S(E))`. -/
def realSphereTimeCoord (z : CotRS) : ℝ := (cotangentRealSphereToProd z).1

/-- Energy coordinate `h` on `T*(ℝ × S(E))`. -/
def realSphereEnergyCoord (z : CotRS) : ℝ := (cotangentRealSphereToProd z).2.1

/-- Ambient sphere position coordinate `⟪u, A⟫_ℝ` on `T*(ℝ × S(E))`. -/
def realSpherePosCoord (u : E) (z : CotRS) : ℝ := ⟪u, (cotangentRealSphereToProd z).2.2.1⟫_ℝ

/-- Ambient sphere momentum coordinate `⟪u, B⟫_ℝ` on `T*(ℝ × S(E))`. -/
def realSphereMomCoord (u : E) (z : CotRS) : ℝ := ⟪u, (cotangentRealSphereToProd z).2.2.2⟫_ℝ

@[simp, grind =] theorem realSphereTimeCoord_ofCoords (t h : ℝ) (a : SE) (b : E) :
    realSphereTimeCoord (cotangentRealSphereOfCoords (n := n) t h a b) = t := by
  simp [realSphereTimeCoord]

@[simp, grind =] theorem realSphereEnergyCoord_ofCoords (t h : ℝ) (a : SE) (b : E) :
    realSphereEnergyCoord (cotangentRealSphereOfCoords (n := n) t h a b) = h := by
  simp [realSphereEnergyCoord]

@[simp, grind =] theorem realSpherePosCoord_ofCoords (u : E) (t h : ℝ) (a : SE) (b : E) :
    realSpherePosCoord u (cotangentRealSphereOfCoords (n := n) t h a b) = ⟪u, (a : E)⟫_ℝ := by
  simp [realSpherePosCoord]

@[simp, grind =] theorem realSphereMomCoord_ofCoords (u : E) (t h : ℝ) (a : SE) (b : E) :
    realSphereMomCoord u (cotangentRealSphereOfCoords (n := n) t h a b) =
      ⟪u, b⟫_ℝ - ⟪(a : E), b⟫_ℝ * ⟪u, (a : E)⟫_ℝ := by
  simp [realSphereMomCoord, inner_sub_right, inner_smul_right]

private theorem cotangentReal_mom_eq_chart (z₀ : CotR) :
    (fun y : CotR ↦ y.2 ((NormedSpace.fromTangentSpace y.proj).symm 1)) =
      (fun w : ℝ × (ℝ →L[ℝ] ℝ) ↦ w.2 (1 : ℝ)) ∘ extChartAt I_R z₀ := by
  funext y; rw [Function.comp_apply, CotangentBundle.extChartAt_apply]
  dsimp only [ContinuousLinearMap.comp_apply]; rw [TangentBundle.symmL_model_space]; rfl

private theorem contMDiff_cotangentRealOfCoords :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I_R ω (fun p : ℝ × ℝ ↦ (TotalSpace.mk' (ℝ →L[ℝ] ℝ) p.1
      (p.2 • (NormedSpace.fromTangentSpace p.1).toContinuousLinearMap) : CotR)) := fun p₀ ↦ by
  rw [contMDiffAt_hom_bundle]
  refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.contMDiffAt, ?_⟩
  rw [show (fun p : ℝ × ℝ ↦ ContinuousLinearMap.inCoordinates ℝ (TangentSpace 𝓘(ℝ, ℝ)) ℝ
      (Trivial ℝ ℝ) p₀.1 p.1 p₀.1 p.1
        (p.2 • (NormedSpace.fromTangentSpace p.1).toContinuousLinearMap)) =
      fun p : ℝ × ℝ ↦ p.2 • ContinuousLinearMap.id ℝ ℝ from
    funext fun p ↦ ContinuousLinearMap.ext fun v ↦ by
      simp [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, TangentBundle.symmL_model_space]; rfl]
  exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff).smul
    (contMDiff_const (c := ContinuousLinearMap.id ℝ ℝ))).contMDiffAt

private theorem contMDiff_cotangentRealToProd :
    ContMDiff I_R 𝓘(ℝ, ℝ × ℝ) ω
      (fun z : CotR ↦ (z.proj, z.2 ((NormedSpace.fromTangentSpace z.proj).symm 1))) := by
  refine (contMDiff_proj _).prodMk_space fun z₀ ↦ ?_
  rw [cotangentReal_mom_eq_chart z₀]
  exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ →L[ℝ] ℝ))).contDiff.contMDiff.contMDiffAt.comp z₀
      contMDiffAt_extChartAt)

/-- The coordinate constructor `(t, h, a, b) ↦ cotangentRealSphereOfCoords t h a b` is `C^ω`. -/
theorem contMDiff_cotangentRealSphereOfCoords :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod ((𝓡 n).prod 𝓘(ℝ, E))) I_RS ω
      (fun p : (ℝ × ℝ) × (SE × E) ↦ cotangentRealSphereOfCoords (n := n) p.1.1 p.1.2 p.2.1 p.2.2) :=
  CotangentBundle.contMDiff_prodDiffeomorph_symm.comp
    ((contMDiff_cotangentRealOfCoords.comp contMDiff_fst).prodMk
      (contMDiff_cotangentSphereOfVec.comp contMDiff_snd))

/-- The inverse coordinate embedding `T*(ℝ × S(E)) → ℝ × ℝ × E × E` is `C^ω`. -/
theorem contMDiff_cotangentRealSphereToProd :
    ContMDiff I_RS 𝓘(ℝ, ℝ × ℝ × E × E) ω (cotangentRealSphereToProd (E := E) (n := n)) := by
  have h1 := (contMDiff_cotangentRealToProd.comp contMDiff_fst).comp
    (CotangentBundle.contMDiff_prodDiffeomorph (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) (M := ℝ) (N := SE))
  have h2 := (contMDiff_cotangentSphereToProd (E := E) (n := n) |>.comp contMDiff_snd).comp
    (CotangentBundle.contMDiff_prodDiffeomorph (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) (M := ℝ) (N := SE))
  exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.comp h1).prodMk_space
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff.comp h1).prodMk_space h2)

private theorem mvfderiv_cotangentReal_mom (z : CotR) (u : TangentSpace I_R z) :
    mvfderiv I_R (fun y : CotR ↦ y.2 ((NormedSpace.fromTangentSpace y.proj).symm 1)) z u =
      (u : ℝ × (ℝ →L[ℝ] ℝ)).2 (1 : ℝ) := by
  let L := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →L[ℝ] ℝ))
  have hlin : (fun w : ℝ × (ℝ →L[ℝ] ℝ) ↦ w.2 (1 : ℝ)) = ⇑L := rfl
  have hc := mvfderiv_comp_apply z (g := ⇑L) (f := extChartAt I_R z)
    ((L.contDiff (n := ω)).contMDiff.mdifferentiableAt (by simp))
    ((contMDiffAt_extChartAt (n := 1)).mdifferentiableAt one_ne_zero) u
  rw [← hlin, ← cotangentReal_mom_eq_chart z] at hc
  rw [hc, hlin, mvfderiv_eq_fderiv_apply, ContinuousLinearMap.fderiv,
    DFunLike.congr_fun (mfderiv_extChartAt_self (I := I_R) (x := z)) u]; rfl

private theorem mvfderiv_cotangentReal_pos (z : CotR) (u : TangentSpace I_R z) :
    mvfderiv I_R (fun y : CotR ↦ y.proj) z u = (u : ℝ × (ℝ →L[ℝ] ℝ)).1 := by
  rw [mvfderiv_apply_eq_mfderiv_apply]
  exact DFunLike.congr_fun (Bundle.mfderiv_proj (IB := 𝓘(ℝ, ℝ)) (F := ℝ →L[ℝ] ℝ)
    (V := fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) z) u

/-- On `T*ℝ`, the canonical symplectic form evaluates as `dt(v) dh(w) - dh(v) dt(w)`. -/
theorem eval₂_symplecticForm_real (z : CotR) (v w : TangentSpace I_R z) :
    (ωR).eval₂ z v w =
      mvfderiv I_R (fun y : CotR ↦ y.proj) z v *
        mvfderiv I_R (fun y : CotR ↦ y.2 ((NormedSpace.fromTangentSpace y.proj).symm 1)) z w -
      mvfderiv I_R (fun y : CotR ↦ y.2 ((NormedSpace.fromTangentSpace y.proj).symm 1)) z v *
        mvfderiv I_R (fun y : CotR ↦ y.proj) z w := by
  let v' : ℝ × (ℝ →L[ℝ] ℝ) := v; let w' : ℝ × (ℝ →L[ℝ] ℝ) := w
  rw [(CotangentBundle.eval₂_symplecticForm z v w).trans
      (strongDualCotangentSymplecticForm_apply v' w'),
    mvfderiv_cotangentReal_mom z v, mvfderiv_cotangentReal_mom z w,
    mvfderiv_cotangentReal_pos z v, mvfderiv_cotangentReal_pos z w]
  have hlin (α : ℝ →L[ℝ] ℝ) (s : ℝ) : α s = s * α (1 : ℝ) := by
    conv_lhs => rw [show s = s • (1 : ℝ) by simp, map_smul, smul_eq_mul]
  change w'.2 v'.1 - v'.2 w'.1 = v'.1 * w'.2 (1 : ℝ) - v'.2 (1 : ℝ) * w'.1
  rw [hlin w'.2 v'.1, hlin v'.2 w'.1]; ring

/-- On `T*ℝ`, the canonical Poisson bracket satisfies `{t, h} = +1`. -/
theorem poissonBracket_cotangentReal_pos_mom (z : CotR) :
    (ωR).poissonBracket (fun y : CotR ↦ y.proj)
      (fun y : CotR ↦ y.2 ((NormedSpace.fromTangentSpace y.proj).symm 1)) z = 1 := by
  have hnd := (CotangentBundle.isSymplectic_symplecticForm (I := 𝓘(ℝ, ℝ)) (M := ℝ)).isNondegenerate
  let Xh : TangentSpace I_R z := ((1 : ℝ), (0 : ℝ →L[ℝ] ℝ))
  have hXh : (ωR).hamiltonianVectorField
      (fun y : CotR ↦ y.2 ((NormedSpace.fromTangentSpace y.proj).symm 1)) z = Xh := by
    refine (hnd.isInvertible_flat z).injective (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [hnd.flat_hamiltonianVectorField, SmoothTwoForm.flat_apply, eval₂_symplecticForm_real,
      mvfderiv_cotangentReal_pos z Xh, mvfderiv_cotangentReal_mom z Xh]
    change _ = (1 : ℝ) * _ - (0 : ℝ) * _; ring
  rw [hnd.poissonBracket_eq_mvfderiv, hXh, mvfderiv_cotangentReal_pos z Xh]

private lemma mdiff_comp_toProd {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : ℝ × ℝ × E × E →L[ℝ] W) :
    MDifferentiable I_RS 𝓘(ℝ, W) (L ∘ cotangentRealSphereToProd (E := E) (n := n)) :=
  ((L.contDiff (n := ω)).contMDiff.comp contMDiff_cotangentRealSphereToProd).mdifferentiable
    (by simp)

/-- On `T*(ℝ × S(E))`, the canonical symplectic form evaluates via ambient coordinates as
`(dt₁ dh₂ - dh₁ dt₂) + (⟪dA₁, dB₂⟫ - ⟪dB₁, dA₂⟫)`. -/
theorem eval₂_symplecticForm_realSphere (z : CotRS) (v w : TangentSpace I_RS z) :
    (ωRS).eval₂ z v w =
      (mvfderiv I_RS realSphereTimeCoord z v * mvfderiv I_RS realSphereEnergyCoord z w -
        mvfderiv I_RS realSphereEnergyCoord z v * mvfderiv I_RS realSphereTimeCoord z w) +
      (⟪mvfderiv I_RS (fun y ↦ (cotangentRealSphereToProd y).2.2.1) z v,
          mvfderiv I_RS (fun y ↦ (cotangentRealSphereToProd y).2.2.2) z w⟫_ℝ -
        ⟪mvfderiv I_RS (fun y ↦ (cotangentRealSphereToProd y).2.2.2) z v,
          mvfderiv I_RS (fun y ↦ (cotangentRealSphereToProd y).2.2.1) z w⟫_ℝ) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let Φ := CotangentBundle.prodDiffeomorph 𝓘(ℝ, ℝ) (𝓡 n) ℝ SE
  have hΦ_md := Φ.mdifferentiable (by simp) z
  have hΦ1_md := (mdifferentiableAt_fst (I := I_R) (I' := I_S) (x := Φ z)).comp z hΦ_md
  have hΦ2_md := (mdifferentiableAt_snd (I := I_R) (I' := I_S) (x := Φ z)).comp z hΦ_md
  have hsplit_form : ωRS =
      SmoothForm.mpullback (Prod.fst ∘ Φ) (contMDiff_fst.comp Φ.contMDiff) ωR +
      SmoothForm.mpullback (Prod.snd ∘ Φ) (contMDiff_snd.comp Φ.contMDiff) ωS :=
    (CotangentBundle.mpullback_prodDiffeomorph_symplecticForm
      (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) (M := ℝ) (N := SE)).symm.trans <|
      (congrArg (SmoothForm.mpullback Φ Φ.contMDiff) (SmoothTwoForm.prod_def _ _)).trans <|
      (map_add (SmoothForm.mpullback Φ Φ.contMDiff)
        (SmoothForm.mpullback Prod.fst contMDiff_fst ωR)
        (SmoothForm.mpullback Prod.snd contMDiff_snd ωS)).trans <|
      congrArg₂ (· + ·)
        (LinearMap.congr_fun
          (SmoothForm.mpullback_comp Φ Prod.fst Φ.contMDiff contMDiff_fst) ωR).symm
        (LinearMap.congr_fun
          (SmoothForm.mpullback_comp Φ Prod.snd Φ.contMDiff contMDiff_snd) ωS).symm
  refine ((congrArg (fun α : SmoothTwoForm I_RS _ ↦ α.eval₂ z v w) hsplit_form).trans <|
    (SmoothBundleForm.eval₂_add _ _ z v w).trans <|
    congrArg₂ (· + ·) (SmoothForm.eval₂_mpullback _ _ _ z v w)
      (SmoothForm.eval₂_mpullback _ _ _ z v w)).trans (congrArg₂ (· + ·) ?_ ?_)
  · have hproj_md := (contMDiff_proj (IB := 𝓘(ℝ, ℝ)) (F := ℝ →L[ℝ] ℝ)
      (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) (Φ z).1).mdifferentiableAt one_ne_zero
    have hmom_md := (((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff (n := ω)).contMDiff.comp
      contMDiff_cotangentRealToProd (Φ z).1).mdifferentiableAt (by simp)
    exact (eval₂_symplecticForm_real ((Prod.fst ∘ Φ) z) _ _).trans <| congrArg₂ (· - ·)
      (congrArg₂ (· * ·) (mvfderiv_comp_apply z hproj_md hΦ1_md v).symm
        (mvfderiv_comp_apply z hmom_md hΦ1_md w).symm)
      (congrArg₂ (· * ·) (mvfderiv_comp_apply z hmom_md hΦ1_md v).symm
        (mvfderiv_comp_apply z hproj_md hΦ1_md w).symm)
  · have hι_md := (contMDiff_cotangentSphereToProd (E := E) (n := n) (Φ z).2).mdifferentiableAt
      (by simp)
    have hcomp_md : MDifferentiableAt I_RS 𝓘(ℝ, E × E) (cotangentSphereToProd ∘ Prod.snd ∘ Φ) z :=
      hι_md.comp z hΦ2_md
    have hfst_c (u : TangentSpace I_RS z) :
        (mvfderiv I_RS (cotangentSphereToProd ∘ Prod.snd ∘ Φ) z u).1 =
          mvfderiv I_RS (fun y ↦ (cotangentRealSphereToProd y).2.2.1) z u :=
      ((ContinuousLinearMap.fst ℝ E E).mvfderiv_comp_apply hcomp_md u).symm.trans
        (congrArg (fun f : CotRS → E ↦ mvfderiv I_RS f z u) (funext fun _ ↦ rfl))
    have hsnd_c (u : TangentSpace I_RS z) :
        (mvfderiv I_RS (cotangentSphereToProd ∘ Prod.snd ∘ Φ) z u).2 =
          mvfderiv I_RS (fun y ↦ (cotangentRealSphereToProd y).2.2.2) z u :=
      ((ContinuousLinearMap.snd ℝ E E).mvfderiv_comp_apply hcomp_md u).symm.trans
        (congrArg (fun f : CotRS → E ↦ mvfderiv I_RS f z u) (funext fun _ ↦ rfl))
    exact (eval₂_symplecticForm_sphere ((Prod.snd ∘ Φ) z) _ _).trans <|
      (congrArg₂ (stdSymplecticForm (V := E))
        (mvfderiv_comp_apply z hι_md hΦ2_md v).symm
        (mvfderiv_comp_apply z hι_md hΦ2_md w).symm).trans <|
      (stdSymplecticForm_apply _ _).trans <| congrArg₂ (· - ·)
        (congrArg₂ (inner ℝ) (hfst_c v) (hsnd_c w)) (congrArg₂ (inner ℝ) (hsnd_c v) (hfst_c w))

private lemma symplecticForm_eq_sum_darboux {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {m : ℕ} (ω₀ : SymplecticForm W) (hdim : finrank ℝ W = 2 * m)
    (ξ η : Fin m → W) (hξξ : ∀ k l, ω₀ (ξ k) (ξ l) = 0) (hηη : ∀ k l, ω₀ (η k) (η l) = 0)
    (hξη : ∀ k l, ω₀ (ξ k) (η l) = if k = l then 1 else 0) (v w : W) :
    ω₀ v w = ∑ k : Fin m, (ω₀ (ξ k) v * ω₀ (η k) w - ω₀ (η k) v * ω₀ (ξ k) w) := by
  have hηξ (k l : Fin m) : ω₀ (η k) (ξ l) = if k = l then -1 else 0 := by
    rw [← ω₀.neg_eq, hξη l k]; by_cases hkl : k = l <;> simp [hkl, eq_comm]
  let L : ((Fin m → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] W :=
    { toFun := fun cd ↦ ∑ k, cd.1 k • ξ k + ∑ k, cd.2 k • η k
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, smul_add, Finset.smul_sum] }
  have hLη (cd) (l : Fin m) : ω₀ (L cd) (η l) = cd.1 l := by simp [L, hξη, hηη]
  have hLξ (cd) (l : Fin m) : ω₀ (L cd) (ξ l) = -cd.2 l := by simp [L, hξξ, hηξ]
  have hL_inj : Injective L := (injective_iff_map_eq_zero _).mpr fun cd hcd ↦ Prod.ext
    (funext fun l ↦ by have h := hLη cd l; rw [hcd] at h; simpa using h.symm)
    (funext fun l ↦ by
      have h := hLξ cd l
      have h0 : ω₀ (L cd) (ξ l) = 0 := by rw [hcd]; exact map_zero (ω₀.toBilinForm.flip (ξ l))
      rw [h0] at h; simpa using neg_eq_zero.mp h.symm)
  have hfin : finrank ℝ ((Fin m → ℝ) × (Fin m → ℝ)) = finrank ℝ W := by
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]; omega
  obtain ⟨cd₁, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hL_inj v
  obtain ⟨cd₂, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hL_inj w
  have hc (cd) (k : Fin m) : ω₀ (η k) (L cd) = -cd.1 k := by rw [← ω₀.neg_eq, hLη]
  have hd (cd) (k : Fin m) : ω₀ (ξ k) (L cd) = cd.2 k := by rw [← ω₀.neg_eq, hLξ, neg_neg]
  calc ω₀ (L cd₁) (L cd₂)
      = ∑ k : Fin m, cd₁.1 k * ω₀ (ξ k) (L cd₂) + ∑ k : Fin m, cd₁.2 k * ω₀ (η k) (L cd₂) := by
        change (ω₀.toBilinForm (∑ k, cd₁.1 k • ξ k + ∑ k, cd₁.2 k • η k)) (L cd₂) = _
        simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul]
    _ = ∑ k : Fin m, (ω₀ (ξ k) (L cd₁) * ω₀ (η k) (L cd₂) -
          ω₀ (η k) (L cd₁) * ω₀ (ξ k) (L cd₂)) := by
        simp only [hc, hd, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

section Criterion
variable {F HU U : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HU] {J : ModelWithCorners ℝ F HU} [TopologicalSpace U] [ChartedSpace HU U]
  [BoundarylessManifold J U] [IsManifold J ∞ U] {r : ℕ∞ω} [IsManifold J r U]

/-- **Symplectic local diffeomorphism criterion into `T*(ℝ × S(E))`.** If `(U, σ)` is a
boundaryless `2(n + 1)`-dimensional symplectic manifold and `C^r` (`1 ≤ r`, including `r = 2, ∞, ω`)
maps `T, H, A, B` satisfy `⟪(A x : E), B x⟫_ℝ = 0` and the canonical `T*(ℝ × S(E))` Poisson
brackets, then `Ψ x := cotangentRealSphereOfCoords (T x) (H x) (A x) (B x)` is a `C^r` local
diffeomorphism pulling `CotangentBundle.symplecticForm` back to `σ`. -/
theorem isLocalDiffeomorph_and_mpullback_cotangentRealSphereOfCoords (hr : 1 ≤ r)
    (hdim : finrank ℝ F = 2 * (n + 1)) {σ : SmoothTwoForm J U} (hσ : σ.IsSymplectic)
    {T H : U → ℝ} {A : U → SE} {B : U → E}
    (hT : ContMDiff J 𝓘(ℝ, ℝ) r T) (hH : ContMDiff J 𝓘(ℝ, ℝ) r H)
    (hA : ContMDiff J (𝓡 n) r A) (hB : ContMDiff J 𝓘(ℝ, E) r B)
    (horth : ∀ x, ⟪(A x : E), B x⟫_ℝ = 0) (hTH : ∀ x, σ.poissonBracket T H x = 1)
    (hTA : ∀ u x, σ.poissonBracket T (fun y ↦ ⟪u, (A y : E)⟫_ℝ) x = 0)
    (hTB : ∀ u x, σ.poissonBracket T (fun y ↦ ⟪u, B y⟫_ℝ) x = 0)
    (hHA : ∀ u x, σ.poissonBracket H (fun y ↦ ⟪u, (A y : E)⟫_ℝ) x = 0)
    (hHB : ∀ u x, σ.poissonBracket H (fun y ↦ ⟪u, B y⟫_ℝ) x = 0)
    (hAA : ∀ u w x, σ.poissonBracket (fun y ↦ ⟪u, (A y : E)⟫_ℝ) (fun y ↦ ⟪w, (A y : E)⟫_ℝ) x = 0)
    (hAB : ∀ u w x, σ.poissonBracket (fun y ↦ ⟪u, (A y : E)⟫_ℝ) (fun y ↦ ⟪w, B y⟫_ℝ) x =
      ⟪u, w⟫_ℝ - ⟪u, (A x : E)⟫_ℝ * ⟪w, (A x : E)⟫_ℝ)
    (hBB : ∀ u w x, σ.poissonBracket (fun y ↦ ⟪u, B y⟫_ℝ) (fun y ↦ ⟪w, B y⟫_ℝ) x =
      ⟪w, (A x : E)⟫_ℝ * ⟪u, B x⟫_ℝ - ⟪u, (A x : E)⟫_ℝ * ⟪w, B x⟫_ℝ) :
    let Ψ : U → CotRS := fun x ↦ cotangentRealSphereOfCoords (n := n) (T x) (H x) (A x) (B x)
    IsLocalDiffeomorph J I_RS r Ψ ∧ mpullback J I_RS Ψ ωRS.1 = σ.1 := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  let Ψ : U → CotRS := fun x ↦ cotangentRealSphereOfCoords (n := n) (T x) (H x) (A x) (B x)
  have hΨ_cd : ContMDiff J I_RS r Ψ :=
    (contMDiff_cotangentRealSphereOfCoords (E := E) (n := n) |>.of_le le_top).comp
      ((hT.prodMk_space hH).prodMk (hA.prodMk hB))
  have hpull (x : U) (v w : TangentSpace J x) :
      (ωRS).eval₂ (Ψ x) (mfderiv J I_RS Ψ x v) (mfderiv J I_RS Ψ x w) = σ.eval₂ x v w := by
    have hΨ_md := (hΨ_cd x).mdifferentiableAt hr0
    let p2 := ContinuousLinearMap.snd ℝ ℝ (ℝ × E × E)
    let p3 := (ContinuousLinearMap.snd ℝ ℝ (E × E)).comp p2
    have hT_eq (u : TangentSpace J x) :
        mvfderiv I_RS realSphereTimeCoord (Ψ x) (mfderiv J I_RS Ψ x u) = mvfderiv J T x u := by
      have hc := (mvfderiv_comp_apply x
        (mdiff_comp_toProd (ContinuousLinearMap.fst ℝ ℝ (ℝ × E × E)) (Ψ x)) hΨ_md u).symm
      rwa [show (ContinuousLinearMap.fst ℝ ℝ (ℝ × E × E) ∘ cotangentRealSphereToProd) ∘ Ψ = T from
        funext fun _ ↦ realSphereTimeCoord_ofCoords ..] at hc
    have hH_eq (u : TangentSpace J x) :
        mvfderiv I_RS realSphereEnergyCoord (Ψ x) (mfderiv J I_RS Ψ x u) = mvfderiv J H x u := by
      have hc := (mvfderiv_comp_apply x
        (mdiff_comp_toProd ((ContinuousLinearMap.fst ℝ ℝ (E × E)).comp p2) (Ψ x)) hΨ_md u).symm
      rwa [show (((ContinuousLinearMap.fst ℝ ℝ (E × E)).comp p2) ∘ cotangentRealSphereToProd) ∘ Ψ =
        H from funext fun _ ↦ realSphereEnergyCoord_ofCoords ..] at hc
    have hA_eq (u : TangentSpace J x) :
        mvfderiv I_RS (fun z ↦ (cotangentRealSphereToProd z).2.2.1) (Ψ x) (mfderiv J I_RS Ψ x u) =
          mvfderiv J (fun y ↦ (A y : E)) x u := by
      have hc := (mvfderiv_comp_apply x
        (mdiff_comp_toProd ((ContinuousLinearMap.fst ℝ E E).comp p3) (Ψ x)) hΨ_md u).symm
      rwa [show (((ContinuousLinearMap.fst ℝ E E).comp p3) ∘ cotangentRealSphereToProd) ∘ Ψ =
        fun y ↦ (A y : E) from funext fun _ ↦ by simp [Ψ, p3, p2]] at hc
    have hB_eq (u : TangentSpace J x) :
        mvfderiv I_RS (fun z ↦ (cotangentRealSphereToProd z).2.2.2) (Ψ x) (mfderiv J I_RS Ψ x u) =
          mvfderiv J B x u := by
      have hc := (mvfderiv_comp_apply x
        (mdiff_comp_toProd ((ContinuousLinearMap.snd ℝ E E).comp p3) (Ψ x)) hΨ_md u).symm
      rwa [show (((ContinuousLinearMap.snd ℝ E E).comp p3) ∘ cotangentRealSphereToProd) ∘ Ψ = B from
        funext fun y ↦ by simp [Ψ, p3, p2, horth y]] at hc
    refine ((eval₂_symplecticForm_realSphere (Ψ x) (mfderiv J I_RS Ψ x v)
        (mfderiv J I_RS Ψ x w)).trans (congrArg₂ (· + ·)
      (congrArg₂ (· - ·) (congrArg₂ (· * ·) (hT_eq v) (hH_eq w))
        (congrArg₂ (· * ·) (hH_eq v) (hT_eq w)))
      (congrArg₂ (· - ·) (congrArg₂ (inner ℝ) (hA_eq v) (hB_eq w))
        (congrArg₂ (inner ℝ) (hB_eq v) (hA_eq w))))).trans ?_
    let e : OrthonormalBasis (Fin n) ℝ (ℝ ∙ (A x : E))ᗮ :=
      OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere (A x))
    have he_orth (i : Fin n) : ⟪(e i : E), (A x : E)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _) (e i).2
    have he_in (i j : Fin n) : ⟪(e i : E), (e j : E)⟫_ℝ = if i = j then 1 else 0 := by
      simpa [orthonormal_iff_ite] using (orthonormal_iff_ite.mp e.orthonormal) i j
    let qFun : Fin (n + 1) → U → ℝ := Fin.cons T (fun i y ↦ ⟪(e i : E), (A y : E)⟫_ℝ)
    let pFun : Fin (n + 1) → U → ℝ := Fin.cons H (fun i y ↦ ⟪(e i : E), B y⟫_ℝ)
    let ωx := hσ.isNondegenerate.symplecticFormAt x
    have : FiniteDimensional ℝ (TangentSpace J x) := inferInstanceAs (FiniteDimensional ℝ F)
    have hω_pb (f g : U → ℝ) :
        ωx (σ.hamiltonianVectorField f x) (σ.hamiltonianVectorField g x) =
          σ.poissonBracket f g x := by
      rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, SmoothTwoForm.poissonBracket_def]
    have hdarb := symplecticForm_eq_sum_darboux ωx hdim
      (fun k ↦ σ.hamiltonianVectorField (qFun k) x) (fun k ↦ σ.hamiltonianVectorField (pFun k) x)
      (fun k l ↦ (hω_pb _ _).trans <| Fin.cases
        (Fin.cases (σ.poissonBracket_self T x) fun j ↦ hTA (e j : E) x)
        (fun i ↦ Fin.cases (by
            simp only [qFun, Fin.cons_zero, Fin.cons_succ]
            rw [← σ.neg_poissonBracket, hTA, neg_zero])
          fun j ↦ hAA (e i : E) (e j : E) x) k l)
      (fun k l ↦ (hω_pb _ _).trans <| Fin.cases
        (Fin.cases (σ.poissonBracket_self H x) fun j ↦ hHB (e j : E) x)
        (fun i ↦ Fin.cases (by
            simp only [pFun, Fin.cons_zero, Fin.cons_succ]
            rw [← σ.neg_poissonBracket, hHB, neg_zero])
          fun j ↦ by
            simp only [pFun, Fin.cons_succ]
            rw [hBB (e i : E) (e j : E) x, he_orth i, he_orth j]; ring) k l)
      (fun k l ↦ (hω_pb _ _).trans <| Fin.cases
        (Fin.cases (by simp [qFun, pFun, hTH x]) fun j ↦ by
          simp only [qFun, pFun, Fin.cons_zero, Fin.cons_succ, ne_comm.mp (Fin.succ_ne_zero j),
            ↓reduceIte]; exact hTB (e j : E) x)
        (fun i ↦ Fin.cases (by simp only [qFun, pFun, Fin.cons_zero, Fin.cons_succ,
            Fin.succ_ne_zero, ↓reduceIte]; rw [← σ.neg_poissonBracket, hHA, neg_zero])
          fun j ↦ by simp only [qFun, pFun, Fin.cons_succ, Fin.succ_inj]
                     rw [hAB (e i : E) (e j : E) x, he_orth i, he_orth j, he_in i j]; ring) k l)
      v w
    simp only [ωx, SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      hσ.isNondegenerate.eval₂_hamiltonianVectorField, Fin.sum_univ_succ, qFun, pFun,
      Fin.cons_zero, Fin.cons_succ] at hdarb
    rw [hdarb]; congr 1
    have hdA_mem (u : TangentSpace J x) :
        mvfderiv J (fun y ↦ (A y : E)) x u ∈ (ℝ ∙ (A x : E))ᗮ := by
      have hc := mvfderiv_comp_apply x
        ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero (x := A x))
        ((hA x).mdifferentiableAt hr0) u
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (hc.symm ▸ inner_coe_mvfderiv_subtypeVal_sphere (A x) _)
    have hparseval (u : TangentSpace J x) (y : E) :
        ⟪mvfderiv J (fun s ↦ (A s : E)) x u, y⟫_ℝ =
          ∑ i : Fin n, ⟪(e i : E), mvfderiv J (fun s ↦ (A s : E)) x u⟫_ℝ * ⟪(e i : E), y⟫_ℝ := by
      have hrepr : mvfderiv J (fun s ↦ (A s : E)) x u =
          ∑ i : Fin n, ⟪(e i : E), mvfderiv J (fun s ↦ (A s : E)) x u⟫_ℝ • (e i : E) := by
        simpa [Submodule.coe_sum, Submodule.coe_smul] using
          (congrArg Subtype.val (e.sum_repr' ⟨_, hdA_mem u⟩)).symm
      conv_lhs => rw [hrepr]
      simp [sum_inner, inner_smul_left]
    have hA_md' := (contMDiff_coe_sphere.comp (hA.of_le le_rfl) x).mdifferentiableAt hr0
    have hB_md' := (hB x).mdifferentiableAt hr0
    refine ((congrArg₂ (· - ·) (hparseval v (mvfderiv J B x w))
        ((real_inner_comm _ _).trans (hparseval w (mvfderiv J B x v)))).trans
      (Finset.sum_sub_distrib _ _).symm).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hAi (u : TangentSpace J x) :
        ⟪(e i : E), mvfderiv J (fun s ↦ (A s : E)) x u⟫_ℝ =
          mvfderiv J (fun y ↦ ⟪(e i : E), (A y : E)⟫_ℝ) x u :=
      ((innerSL ℝ (e i : E)).mvfderiv_comp_apply hA_md' u).symm
    have hBi (u : TangentSpace J x) :
        ⟪(e i : E), mvfderiv J B x u⟫_ℝ =
          mvfderiv J (fun y ↦ ⟪(e i : E), B y⟫_ℝ) x u :=
      ((innerSL ℝ (e i : E)).mvfderiv_comp_apply hB_md' u).symm
    rw [hAi v, hAi w, hBi v, hBi w]; ring
  refine ⟨fun x ↦ ?_, ?_⟩
  · have hinj : Injective (mfderiv J I_RS Ψ x) := (injective_iff_map_eq_zero _).mpr fun v hv ↦
      (SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp hσ.isNondegenerate) x v fun w ↦ by
        rw [← hpull x v w, hv, ← SmoothForm.bilinFormAt_apply, map_zero, LinearMap.zero_apply]
    have hdim_t : finrank ℝ F = finrank ℝ ((ℝ × EucN) × (ℝ × EucN →L[ℝ] ℝ)) := by
      rw [Module.finrank_prod, finrank_strongDual_eq, Module.finrank_prod,
        Module.finrank_self, finrank_euclideanSpace_fin]; omega
    exact isLocalDiffeomorphAt_of_injective_mfderiv (s := univ) hΨ_cd.contMDiffOn isOpen_univ
      (mem_univ x) BoundarylessManifold.isInteriorPoint hr hinj hdim_t
  · funext x; ext v
    have h1 : (fun i : Fin 2 ↦ mfderiv J I_RS Ψ x (v i)) =
        ![mfderiv J I_RS Ψ x (v 0), mfderiv J I_RS Ψ x (v 1)] := by ext i; fin_cases i <;> rfl
    have h2 : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    exact (mpullback_apply (I := J) (I' := I_RS) Ψ ωRS.1 x v).trans <|
      (congrArg (ωRS.1 (Ψ x)) h1).trans <|
      (SmoothBundleForm.eval₂_apply ωRS (Ψ x) _ _).symm.trans <|
      (hpull x (v 0) (v 1)).trans <|
      (SmoothBundleForm.eval₂_apply σ x _ _).trans (congrArg (σ.1 x) h2.symm)

/-- Bundled `SmoothForm.mpullback` form of
`isLocalDiffeomorph_and_mpullback_cotangentRealSphereOfCoords` when `∞ ≤ r` (`r = ∞` or `r = ω`). -/
theorem mpullback_symplecticForm_cotangentRealSphereOfCoords (hr : ∞ ≤ r)
    (hdim : finrank ℝ F = 2 * (n + 1)) {σ : SmoothTwoForm J U} (hσ : σ.IsSymplectic)
    {T H : U → ℝ} {A : U → SE} {B : U → E}
    (hT : ContMDiff J 𝓘(ℝ, ℝ) r T) (hH : ContMDiff J 𝓘(ℝ, ℝ) r H)
    (hA : ContMDiff J (𝓡 n) r A) (hB : ContMDiff J 𝓘(ℝ, E) r B)
    (horth : ∀ x, ⟪(A x : E), B x⟫_ℝ = 0) (hTH : ∀ x, σ.poissonBracket T H x = 1)
    (hTA : ∀ u x, σ.poissonBracket T (fun y ↦ ⟪u, (A y : E)⟫_ℝ) x = 0)
    (hTB : ∀ u x, σ.poissonBracket T (fun y ↦ ⟪u, B y⟫_ℝ) x = 0)
    (hHA : ∀ u x, σ.poissonBracket H (fun y ↦ ⟪u, (A y : E)⟫_ℝ) x = 0)
    (hHB : ∀ u x, σ.poissonBracket H (fun y ↦ ⟪u, B y⟫_ℝ) x = 0)
    (hAA : ∀ u w x, σ.poissonBracket (fun y ↦ ⟪u, (A y : E)⟫_ℝ) (fun y ↦ ⟪w, (A y : E)⟫_ℝ) x = 0)
    (hAB : ∀ u w x, σ.poissonBracket (fun y ↦ ⟪u, (A y : E)⟫_ℝ) (fun y ↦ ⟪w, B y⟫_ℝ) x =
      ⟪u, w⟫_ℝ - ⟪u, (A x : E)⟫_ℝ * ⟪w, (A x : E)⟫_ℝ)
    (hBB : ∀ u w x, σ.poissonBracket (fun y ↦ ⟪u, B y⟫_ℝ) (fun y ↦ ⟪w, B y⟫_ℝ) x =
      ⟪w, (A x : E)⟫_ℝ * ⟪u, B x⟫_ℝ - ⟪u, (A x : E)⟫_ℝ * ⟪w, B x⟫_ℝ) :
    SmoothForm.mpullback (fun x ↦ cotangentRealSphereOfCoords (n := n) (T x) (H x) (A x) (B x))
        ((contMDiff_cotangentRealSphereOfCoords (E := E) (n := n) |>.of_le le_top).comp
          (((hT.of_le hr).prodMk_space (hH.of_le hr)).prodMk ((hA.of_le hr).prodMk (hB.of_le hr))))
        ωRS = σ :=
  Subtype.ext <| (SmoothForm.coe_mpullback ..).trans
    (isLocalDiffeomorph_and_mpullback_cotangentRealSphereOfCoords (le_trans (by simp) hr)
      hdim hσ hT hH hA hB horth hTH hTA hTB hHA hHB hAA hAB hBB).2
end Criterion
end RealSphere
end CotangentSphere

/-! ### Nontrivial witness on `S¹ ⊂ ℝ²` -/

section Witness
attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- Concrete nontrivial witness on `T* S¹` (`E = EuclideanSpace ℝ (Fin 2)`): at position `e₀` and
orthogonal momentum `e₁`, the ambient realization recovers `(e₀, e₁)`, tangential coordinate
brackets are nonzero (`{q₁, p₁} = 1`, `{p₀, p₁} = -1`), and the Dirac bracket strictly modifies
the radial ambient bracket (`{q₀, p₀}_{std} = 1 ≠ 0 = {q₀, p₀}_D`). -/
theorem cotangentSphere_circle_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let e₀ : E₂ := b 0; let e₁ : E₂ := b 1
    let a₀ : sphere (0 : E₂) 1 := ⟨e₀, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 0)⟩
    let z₀ : CotangentBundle (𝓡 1) (sphere (0 : E₂) 1) := cotangentSphereOfVec (n := 1) a₀ e₁
    cotangentSphereToProd z₀ = (e₀, e₁) ∧
      (CotangentBundle.symplecticForm (𝓡 1) (sphere (0 : E₂) 1)).poissonBracket
        (spherePosCoord e₁) (sphereMomCoord e₁) z₀ = 1 ∧
      (CotangentBundle.symplecticForm (𝓡 1) (sphere (0 : E₂) 1)).poissonBracket
        (spherePosCoord e₀) (sphereMomCoord e₀) z₀ = 0 ∧
      (CotangentBundle.symplecticForm (𝓡 1) (sphere (0 : E₂) 1)).poissonBracket
        (sphereMomCoord e₀) (sphereMomCoord e₁) z₀ = -1 ∧
      (stdSymplecticForm (V := E₂)).poissonBracket
        (fun x : E₂ × E₂ ↦ ⟪e₀, x.1⟫_ℝ) (fun x : E₂ × E₂ ↦ ⟪e₀, x.2⟫_ℝ) (e₀, e₁) = 1 ∧
      sphereDiracBracket
        (fun x : E₂ × E₂ ↦ ⟪e₀, x.1⟫_ℝ) (fun x : E₂ × E₂ ↦ ⟪e₀, x.2⟫_ℝ) (e₀, e₁) = 0 := by
  intro E₂ b e₀ e₁ a₀ z₀
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := real_inner_self_eq_norm_sq e₀ ▸ by simp [e₀, b.orthonormal.1 0]
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := real_inner_self_eq_norm_sq e₁ ▸ by simp [e₁, b.orthonormal.1 1]
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  have hz : cotangentSphereToProd z₀ = (e₀, e₁) := by simp [z₀, a₀, h01]
  refine ⟨hz, ?_, ?_, ?_, ?_, ?_⟩
  · rw [poissonBracket_spherePosCoord_sphereMomCoord (E := E₂) (n := 1),
      spherePosCoord_def (E := E₂) (n := 1), hz, h11, h10]; norm_num
  · rw [poissonBracket_spherePosCoord_sphereMomCoord (E := E₂) (n := 1),
      spherePosCoord_def (E := E₂) (n := 1), hz, h00]; norm_num
  · rw [poissonBracket_sphereMomCoord_sphereMomCoord (E := E₂) (n := 1),
      spherePosCoord_def (E := E₂) (n := 1), spherePosCoord_def (E := E₂) (n := 1),
      sphereMomCoord_def (E := E₂) (n := 1), sphereMomCoord_def (E := E₂) (n := 1),
      hz, h00, h11, h01, h10]; norm_num
  · rw [stdSymplecticForm_poissonBracket (hasFDerivAt_inner_fst e₀ (e₀, e₁))
      (hasFDerivAt_inner_snd e₀ (e₀, e₁)), inner_zero_left, sub_zero, h00]
  · rw [← hz, ← poissonBracket_comp_cotangentSphereToProd
      (hasFDerivAt_inner_fst e₀ (cotangentSphereToProd z₀)).differentiableAt
      (hasFDerivAt_inner_snd e₀ (cotangentSphereToProd z₀)).differentiableAt]
    change (CotangentBundle.symplecticForm (𝓡 1) (sphere (0 : E₂) 1)).poissonBracket
      (spherePosCoord e₀) (sphereMomCoord e₀) z₀ = 0
    rw [poissonBracket_spherePosCoord_sphereMomCoord (E := E₂) (n := 1),
      spherePosCoord_def (E := E₂) (n := 1), hz, h00]; norm_num
end Witness

end TauCeti
