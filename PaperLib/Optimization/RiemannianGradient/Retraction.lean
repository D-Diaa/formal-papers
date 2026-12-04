/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.RiemannianGradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

/-!
# First- and Second-Order Retractions on Smooth Riemannian Manifolds

Textbook theory of first- and second-order retractions on finite-dimensional smooth Riemannian
manifolds:

1. **`Optimization.IsRetraction`**: smooth maps `R : ∀ p : M, T_p M → M` with `R p 0 = p` and
   `d(R p)_0 = id_{T_p M}`, with projection and radial velocity API.
2. **`Optimization.IsSecondOrderRetraction`**: retractions whose radial curves `t ↦ R p (t • v)`
   have vanishing Levi-Civita covariant acceleration at `t = 0`.
3. **Exponential retraction**: on a geodesically complete Hausdorff Riemannian manifold,
   `TauCeti.Manifold.riemannianExp` is a second-order retraction.
4. **Second-order Taylor expansion**: for a `C²` function `f` along a second-order retraction,
   first and second derivatives at `0` match `⟪grad f p, v⟫` and `hessian I f p v v`, giving
   the quadratic Taylor expansion up to `o(t²)`.
5. **Euclidean witnesses**: on `EuclideanSpace ℝ (Fin 2)`, `p + v` is second-order while
   `p + v + ‖v‖² e₀` is first-order but not second-order.

## Main declarations

* `Optimization.IsRetraction`, `Optimization.isRetraction_def`, `Optimization.isRetraction_iff`,
  `Optimization.isRetraction_iff_mfderiv`, `Optimization.IsRetraction.of_mfderiv`,
  `Optimization.IsRetraction.contMDiff`, `Optimization.IsRetraction.contMDiff_apply`,
  `Optimization.IsRetraction.apply_zero`, `Optimization.IsRetraction.mfderiv_zero`,
  `Optimization.IsRetraction.curveVelocity_smul_zero`.
* `Optimization.IsSecondOrderRetraction`, `Optimization.isSecondOrderRetraction_def`,
  `Optimization.isSecondOrderRetraction_iff`, `Optimization.IsSecondOrderRetraction.isRetraction`,
  `Optimization.IsSecondOrderRetraction.acceleration_zero`.
* `Optimization.isSecondOrderRetraction_riemannianExp`,
  `Optimization.hasDerivAt_comp_retraction_zero`,
  `Optimization.hasDerivAt_deriv_comp_retraction_zero`,
  `Optimization.taylor_second_order_of_isSecondOrderRetraction`,
  `Optimization.isSecondOrderRetraction_add_euclidean`,
  `Optimization.not_isSecondOrderRetraction_perturbed_euclidean`.
-/

public section

open Asymptotics Bundle CovariantDerivative Filter Manifold Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Optimization

/-! ### 1. First-order retractions -/

section Retraction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth map `R : ∀ p : M, T_p M → M` is a **(first-order) retraction** if `R` is `C^∞` on
the tangent bundle `TM` and at every `p : M` satisfies `R p 0 = p` and `d(R p)_0 = id_{T_p M}`
(stated via the canonical model identification `tangentSpaceCastModel I p` so no Riemannian metric
is required). -/
def IsRetraction (R : ∀ p : M, TangentSpace I p → M) : Prop :=
  ContMDiff I.tangent I ∞ (fun z : TangentBundle I M ↦ R z.proj z.2) ∧
    ∀ p : M, R p 0 = p ∧
      ∀ v : TangentSpace I p,
        mfderiv 𝓘(ℝ, E) I (fun u : E ↦ R p ((tangentSpaceCastModel I p).symm u)) 0
          (tangentSpaceCastModel I p v) = v

/-- Definitional unfolding of `Optimization.IsRetraction`. -/
theorem isRetraction_def (R : ∀ p : M, TangentSpace I p → M) :
    IsRetraction I R =
      (ContMDiff I.tangent I ∞ (fun z : TangentBundle I M ↦ R z.proj z.2) ∧
        ∀ p : M, R p 0 = p ∧
          ∀ v : TangentSpace I p,
            mfderiv 𝓘(ℝ, E) I (fun u : E ↦ R p ((tangentSpaceCastModel I p).symm u)) 0
              (tangentSpaceCastModel I p v) = v) := by
  rw [IsRetraction]

variable {I}

/-- Characterization of `Optimization.IsRetraction`. -/
@[simp, grind =]
theorem isRetraction_iff {R : ∀ p : M, TangentSpace I p → M} :
    IsRetraction I R ↔
      ContMDiff I.tangent I ∞ (fun z : TangentBundle I M ↦ R z.proj z.2) ∧
        ∀ p : M, R p 0 = p ∧
          ∀ v : TangentSpace I p,
            mfderiv 𝓘(ℝ, E) I (fun u : E ↦ R p ((tangentSpaceCastModel I p).symm u)) 0
              (tangentSpaceCastModel I p v) = v := by
  rw [isRetraction_def]

/-- Smoothness of a retraction on the total space of the tangent bundle. -/
theorem IsRetraction.contMDiff {R : ∀ p : M, TangentSpace I p → M} (hR : IsRetraction I R) :
    ContMDiff I.tangent I ∞ (fun z : TangentBundle I M ↦ R z.proj z.2) :=
  (isRetraction_iff.mp hR).1

/-- Centering property `R p 0 = p` of a retraction. -/
theorem IsRetraction.apply_zero {R : ∀ p : M, TangentSpace I p → M} (hR : IsRetraction I R)
    (p : M) : R p 0 = p :=
  ((isRetraction_iff.mp hR).2 p).1

/-- Smoothness of `u ↦ R p ((tangentSpaceCastModel I p).symm u)` at a fixed basepoint `p`. -/
theorem IsRetraction.contMDiff_apply_model {R : ∀ p : M, TangentSpace I p → M}
    (hR : IsRetraction I R) (p : M) :
    ContMDiff 𝓘(ℝ, E) I ∞ (fun u : E ↦ R p ((tangentSpaceCastModel I p).symm u)) := by
  have hinitial : ContMDiff 𝓘(ℝ, E) I.tangent ∞
      (fun u : E ↦ TotalSpace.mk' E p ((tangentSpaceCastModel I p).symm u)) :=
    contMDiff_tangentBundle_mk_constBase (I := I) (M := M) (n := ∞)
      (contMDiff_id (I := 𝓘(ℝ, E))) p
  exact hR.contMDiff.comp hinitial

/-- Model-space local rigidity `d(R p ∘ cast⁻¹)_0 (cast v) = v` of a retraction. -/
theorem IsRetraction.mfderiv_zero_model {R : ∀ p : M, TangentSpace I p → M}
    (hR : IsRetraction I R) (p : M) (v : TangentSpace I p) :
    mfderiv 𝓘(ℝ, E) I (fun u : E ↦ R p ((tangentSpaceCastModel I p).symm u)) 0
      (tangentSpaceCastModel I p v) = v :=
  ((isRetraction_iff.mp hR).2 p).2 v

/-- Along any radial retraction curve `t ↦ R p (t • v)`, the velocity at `t = 0` equals `v`. -/
theorem IsRetraction.curveVelocity_smul_zero {R : ∀ p : M, TangentSpace I p → M}
    (hR : IsRetraction I R) (p : M) (v : TangentSpace I p) :
    curveVelocity I (fun t : ℝ ↦ R p (t • v)) 0 = v := by
  have hfun : (fun t : ℝ ↦ R p (t • v)) =
      (fun u : E ↦ R p ((tangentSpaceCastModel I p).symm u)) ∘
        (fun t : ℝ ↦ t • tangentSpaceCastModel I p v) := by
    funext t; simp [map_smul, ContinuousLinearEquiv.symm_apply_apply]
  have hmd : MDifferentiableAt 𝓘(ℝ, E) I
      (fun u : E ↦ R p ((tangentSpaceCastModel I p).symm u))
      ((0 : ℝ) • tangentSpaceCastModel I p v) := by
    simpa only [zero_smul] using (hR.contMDiff_apply_model p 0).mdifferentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ ↦ t • tangentSpaceCastModel I p v)
      (tangentSpaceCastModel I p v) 0 := by
    simpa only [id_eq, one_smul] using
      (hasDerivAt_id (0 : ℝ)).smul_const (tangentSpaceCastModel I p v)
  rw [hfun]
  have hcongr := DFunLike.congr_fun
    (mfderiv_congr_point (I := 𝓘(ℝ, E)) (I' := I)
      (f := fun u : E ↦ R p ((tangentSpaceCastModel I p).symm u))
      (zero_smul ℝ (tangentSpaceCastModel I p v))) (tangentSpaceCastModel I p v)
  exact (hmd.curveVelocity_comp_mfderiv hline).trans (hcongr.trans (hR.mfderiv_zero_model p v))

section RiemannianTangent

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma contMDiff_apply_of_contMDiff_bundle {R : ∀ p : M, TangentSpace I p → M}
    (hcont : ContMDiff I.tangent I ∞ (fun z : TangentBundle I M ↦ R z.proj z.2)) (p : M) :
    ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (R p) :=
  hcont.comp (contMDiff_tangentBundle_mk_constBase (I := I) (M := M) (n := ∞)
    ((tangentSpaceCastModel I p).toContinuousLinearMap.contMDiff (n := ∞)) p)

omit [IsManifold I ∞ M] in
private lemma mfderiv_comp_tangentSpaceCastModel_symm {R : ∀ p : M, TangentSpace I p → M}
    (hRp : ∀ p : M, ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (R p))
    (p : M) (v : TangentSpace I p) :
    mfderiv 𝓘(ℝ, E) I (fun u : E ↦ R p ((tangentSpaceCastModel I p).symm u)) 0
        (tangentSpaceCastModel I p v) =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (R p) 0 v := by
  have hR_md : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (R p) 0 :=
    (hRp p 0).mdifferentiableAt (by simp)
  have hφ : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I p) (tangentSpaceCastModel I p).symm 0
      (tangentSpaceCastModel I p).symm.toContinuousLinearMap :=
    hasMFDerivAt_iff_hasFDerivAt.2
      (tangentSpaceCastModel I p).symm.toContinuousLinearMap.hasFDerivAt
  have heval := DFunLike.congr_fun
    (hR_md.hasMFDerivAt.comp (0 : E) (by simpa using hφ)).mfderiv (tangentSpaceCastModel I p v)
  change mfderiv 𝓘(ℝ, E) I (fun u : E ↦ R p ((tangentSpaceCastModel I p).symm u)) 0
      (tangentSpaceCastModel I p v) =
    mfderiv 𝓘(ℝ, TangentSpace I p) I (R p) 0
      ((tangentSpaceCastModel I p).symm (tangentSpaceCastModel I p v)) at heval
  rwa [(tangentSpaceCastModel I p).symm_apply_apply] at heval

/-- Smoothness of `R p : T_p M → M` for a retraction at a fixed basepoint `p`. -/
theorem IsRetraction.contMDiff_apply {R : ∀ p : M, TangentSpace I p → M}
    (hR : IsRetraction I R) (p : M) : ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (R p) :=
  contMDiff_apply_of_contMDiff_bundle hR.contMDiff p

/-- Local rigidity `mfderiv 𝓘(ℝ, TangentSpace I p) I (R p) 0 v = v` of a retraction. -/
theorem IsRetraction.mfderiv_zero {R : ∀ p : M, TangentSpace I p → M}
    (hR : IsRetraction I R) (p : M) (v : TangentSpace I p) :
    mfderiv 𝓘(ℝ, TangentSpace I p) I (R p) 0 v = v :=
  (mfderiv_comp_tangentSpaceCastModel_symm hR.contMDiff_apply p v).symm.trans
    (hR.mfderiv_zero_model p v)

/-- Constructor for `Optimization.IsRetraction` from the Riemannian tangent-space differential
`mfderiv 𝓘(ℝ, TangentSpace I p) I (R p) 0 v = v`. -/
theorem IsRetraction.of_mfderiv {R : ∀ p : M, TangentSpace I p → M}
    (hcont : ContMDiff I.tangent I ∞ (fun z : TangentBundle I M ↦ R z.proj z.2))
    (hzero : ∀ p : M, R p 0 = p)
    (hmf : ∀ (p : M) (v : TangentSpace I p),
      mfderiv 𝓘(ℝ, TangentSpace I p) I (R p) 0 v = v) :
    IsRetraction I R :=
  isRetraction_iff.mpr ⟨hcont, fun p ↦ ⟨hzero p, fun v ↦
    (mfderiv_comp_tangentSpaceCastModel_symm
      (contMDiff_apply_of_contMDiff_bundle hcont) p v).trans (hmf p v)⟩⟩

/-- Characterization of `Optimization.IsRetraction` in terms of
`mfderiv 𝓘(ℝ, TangentSpace I p)`. -/
theorem isRetraction_iff_mfderiv {R : ∀ p : M, TangentSpace I p → M} :
    IsRetraction I R ↔
      ContMDiff I.tangent I ∞ (fun z : TangentBundle I M ↦ R z.proj z.2) ∧
        ∀ p : M, R p 0 = p ∧
          ∀ v : TangentSpace I p, mfderiv 𝓘(ℝ, TangentSpace I p) I (R p) 0 v = v :=
  ⟨fun h ↦ ⟨h.contMDiff, fun p ↦ ⟨h.apply_zero p, h.mfderiv_zero p⟩⟩,
   fun ⟨hcont, hpt⟩ ↦ IsRetraction.of_mfderiv hcont (fun p ↦ (hpt p).1) (fun p ↦ (hpt p).2)⟩

end RiemannianTangent

end Retraction

/-! ### 2. Second-order retractions -/

section SecondOrderRetraction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- A retraction `R` is a **second-order retraction** if every radial curve `t ↦ R p (t • v)`
has vanishing Levi-Civita covariant acceleration at `t = 0`. -/
def IsSecondOrderRetraction (R : ∀ p : M, TangentSpace I p → M) : Prop :=
  IsRetraction I R ∧
    ∀ (p : M) (v : TangentSpace I p),
      CovariantDerivative.acceleration (CovariantDerivative.leviCivitaConnection I M)
        (fun t : ℝ ↦ R p (t • v)) 0 = 0

/-- Definitional unfolding of `Optimization.IsSecondOrderRetraction`. -/
theorem isSecondOrderRetraction_def (R : ∀ p : M, TangentSpace I p → M) :
    IsSecondOrderRetraction I R =
      (IsRetraction I R ∧
        ∀ (p : M) (v : TangentSpace I p),
          CovariantDerivative.acceleration (CovariantDerivative.leviCivitaConnection I M)
            (fun t : ℝ ↦ R p (t • v)) 0 = 0) := by
  rw [IsSecondOrderRetraction]

variable {I}

/-- Characterization of `Optimization.IsSecondOrderRetraction`. -/
@[simp, grind =]
theorem isSecondOrderRetraction_iff {R : ∀ p : M, TangentSpace I p → M} :
    IsSecondOrderRetraction I R ↔
      IsRetraction I R ∧
        ∀ (p : M) (v : TangentSpace I p),
          CovariantDerivative.acceleration (CovariantDerivative.leviCivitaConnection I M)
            (fun t : ℝ ↦ R p (t • v)) 0 = 0 := by
  rw [isSecondOrderRetraction_def]

/-- Every second-order retraction is in particular a first-order retraction. -/
theorem IsSecondOrderRetraction.isRetraction {R : ∀ p : M, TangentSpace I p → M}
    (hR : IsSecondOrderRetraction I R) : IsRetraction I R :=
  (isSecondOrderRetraction_iff.mp hR).1

/-- Vanishing of the Levi-Civita covariant acceleration of `t ↦ R p (t • v)` at `t = 0`. -/
theorem IsSecondOrderRetraction.acceleration_zero {R : ∀ p : M, TangentSpace I p → M}
    (hR : IsSecondOrderRetraction I R) (p : M) (v : TangentSpace I p) :
    CovariantDerivative.acceleration (CovariantDerivative.leviCivitaConnection I M)
      (fun t : ℝ ↦ R p (t • v)) 0 = 0 :=
  (isSecondOrderRetraction_iff.mp hR).2 p v

end SecondOrderRetraction

/-! ### 3. The Riemannian exponential map is a second-order retraction -/

section ExponentialRetraction

/-- On a geodesically complete Hausdorff Riemannian manifold, the Riemannian exponential map
`TauCeti.Manifold.riemannianExp I M` is a second-order retraction. -/
theorem isSecondOrderRetraction_riemannianExp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomplete : ∀ p : M, TauCeti.Manifold.expDomain I M p = Set.univ) :
    IsSecondOrderRetraction I (TauCeti.Manifold.riemannianExp I M) := by
  refine isSecondOrderRetraction_iff.mpr ⟨?_, ?_⟩
  · refine IsRetraction.of_mfderiv ?_ riemannianExp_zero mfderiv_riemannianExp_apply_zero
    have hdom : {z : TangentBundle I M | z.2 ∈ expDomain I M z.proj} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun z ↦ by
        rw [Set.mem_ofPred_eq, hcomplete z.proj]; exact mem_univ _
    have hexp := contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M)
    rw [hdom, contMDiffOn_univ] at hexp
    exact hexp
  · intro p v
    let F : ℝ → ℝ → M := fun u t ↦ riemannianExp I M p (t • (v + u • (0 : TangentSpace I p)))
    have hacc := acceleration_radialVariation_eq_zero (I := I) (M := M) (p := p) (v := v)
      (w := 0) (F := F) (fun _ _ ↦ rfl) (u := 0) (t := 0) (by simp [zero_mem_geodesicInterval])
    have hF0 : F 0 = fun t : ℝ ↦ riemannianExp I M p (t • v) := by funext t; simp [F]
    rwa [hF0] at hacc

end ExponentialRetraction

/-! ### 4. Second-order Taylor expansion along a second-order retraction -/

section TaylorExpansion

private lemma eventually_mdifferentiableAt_of_contMDiffAt_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) f y := by
  rcases (contMDiffWithinAt_univ.2 hf).contMDiffOn' le_rfl (by simp) with ⟨u, hu, hxu, hfu⟩
  simp only [Set.insert_eq_of_mem, Set.mem_univ, Set.univ_inter] at hfu
  filter_upwards [hu.mem_nhds hxu] with y hy
  exact ((hfu y hy).mdifferentiableWithinAt (by simp)).mdifferentiableAt (hu.mem_nhds hy)

private lemma contMDiffAt_one_mgradient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    CMDiffAt 1 (T% (mgradient I f)) x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  simpa only [one_add_one_eq_two] using contMDiffAt_mgradient (I := I) (f := f) (x := x) (n := 1)
    (by simpa only [one_add_one_eq_two] using hf)

private lemma mvfderiv_apply_of_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {q p : M} (hpq : q = p) {u : TangentSpace I q} {v : TangentSpace I p}
    (huv : tangentSpaceCast I q p u = v) : mvfderiv I f q u = mvfderiv I f p v := by
  subst hpq; exact congrArg (mvfderiv I f _) huv

private lemma hessian_diag_of_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {q p : M} (hpq : q = p) {u : TangentSpace I q} {v : TangentSpace I p}
    (huv : tangentSpaceCast I q p u = v) : hessian I f q u u = hessian I f p v v := by
  subst hpq; exact congrArg (fun w ↦ hessian I f _ w w) huv

private lemma contMDiff_retraction_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {R : ∀ q : M, TangentSpace I q → M} (hR : IsRetraction I R)
    (p : M) (v : TangentSpace I p) :
    ContMDiff 𝓘(ℝ) I ∞ (fun t : ℝ ↦ R p (t • v)) := by
  have hfun : (fun t : ℝ ↦ R p (t • v)) =
      (fun u : E ↦ R p ((tangentSpaceCastModel I p).symm u)) ∘
        (fun t : ℝ ↦ t • tangentSpaceCastModel I p v) := by
    funext t; simp [map_smul, ContinuousLinearEquiv.symm_apply_apply]
  rw [hfun]
  exact (hR.contMDiff_apply_model p).comp (contMDiff_iff_contDiff.mpr (by fun_prop))

/-- First-order directional derivative along a retraction curve `t ↦ R p (t • v)` at `t = 0`. -/
theorem hasDerivAt_comp_retraction_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {p : M} (hf : MDifferentiableAt I 𝓘(ℝ) f p)
    {R : ∀ q : M, TangentSpace I q → M} (hR : IsRetraction I R) (v : TangentSpace I p) :
    HasDerivAt (fun t : ℝ ↦ f (R p (t • v)))
      (inner ℝ (TauCeti.Manifold.mgradient I f p) v) 0 := by
  let γ : ℝ → M := fun t ↦ R p (t • v)
  have hγ0 : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 :=
    (contMDiff_retraction_smul hR p v 0).mdifferentiableAt (by simp)
  have h0 : γ 0 = p := by simp [γ, hR.apply_zero p]
  have hc := hasDerivAt_comp_curve (by rwa [h0]) (hasMFDerivAt_curveVelocity hγ0)
  have hderiv_eq : mvfderiv I f (γ 0) (curveVelocity I γ 0) = inner ℝ (mgradient I f p) v := by
    rw [mvfderiv_apply_of_eq h0 (hR.curveVelocity_smul_zero p v), ← inner_mgradient]
  rwa [hderiv_eq] at hc

/-- Second-order directional derivative along a second-order retraction curve `t ↦ R p (t • v)`
at `t = 0`. -/
theorem hasDerivAt_deriv_comp_retraction_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {p : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f p)
    {R : ∀ q : M, TangentSpace I q → M} (hR : IsSecondOrderRetraction I R)
    (v : TangentSpace I p) :
    HasDerivAt (deriv (fun t : ℝ ↦ f (R p (t • v)))) (TauCeti.Manifold.hessian I f p v v) 0 := by
  let γ : ℝ → M := fun t ↦ R p (t • v)
  have hγ_smooth : ContMDiff 𝓘(ℝ) I ∞ γ := contMDiff_retraction_smul hR.isRetraction p v
  have hγ_md : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    fun t ↦ (hγ_smooth t).mdifferentiableAt (by simp)
  have h0 : γ 0 = p := by simp [γ, hR.isRetraction.apply_zero p]
  have hderiv_ev :
      deriv (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun r ↦ ⟪mgradient I f (γ r), curveVelocity I γ r⟫_ℝ := by
    have hpre : ∀ᶠ r in 𝓝 (0 : ℝ), MDifferentiableAt I 𝓘(ℝ) f (γ r) :=
      (hγ_smooth 0).continuousAt.tendsto.eventually
        (by simpa only [h0] using eventually_mdifferentiableAt_of_contMDiffAt_two hf)
    filter_upwards [hpre] with r hfr
    rw [(hasDerivAt_comp_curve hfr (hasMFDerivAt_curveVelocity (hγ_md r))).deriv, inner_mgradient]
  have hG : MDiffAt (T% (mgradient I f)) (γ 0) :=
    (contMDiffAt_one_mgradient (by simpa only [h0] using hf)).mdifferentiableAt one_ne_zero
  have hγ_c2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ Set.univ :=
    (hγ_smooth.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contMDiffOn
  have hprod := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve (hγ_md 0)
    (differentiableAt_sectionCoord γ (fun r ↦ mgradient I f (γ r)) (hG.comp 0 (hγ_md 0))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ 0)))
    (differentiableAt_sectionCoord_curveVelocity γ hγ_c2 isOpen_univ (mem_univ 0))
  have hacc : alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) 0 = 0 := by
    rw [← acceleration_def]; exact hR.acceleration_zero p v
  rw [alongCurve_pullback (leviCivitaConnection I M) γ (mgradient I f)
    (hasMFDerivAt_curveVelocity (hγ_md 0)) hG, ← hessian_def, hacc, inner_zero_right, add_zero,
    hessian_diag_of_eq h0 (hR.isRetraction.curveVelocity_smul_zero p v)] at hprod
  exact hprod.congr_of_eventuallyEq hderiv_ev

/-- **Second-order Taylor expansion along a second-order retraction.** For `f` of class `C²`
at `p` and a second-order retraction `R`,
`f (R p (t • v)) = f p + t ⟪grad f p, v⟫ + (t² / 2) Hess f(p)[v, v] + o(t²)` as `t → 0`. -/
theorem taylor_second_order_of_isSecondOrderRetraction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {p : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f p)
    {R : ∀ q : M, TangentSpace I q → M} (hR : IsSecondOrderRetraction I R)
    (v : TangentSpace I p) :
    (fun t : ℝ ↦ f (R p (t • v)) - f p - t * inner ℝ (TauCeti.Manifold.mgradient I f p) v -
      (t ^ 2 / 2) * TauCeti.Manifold.hessian I f p v v) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  let γ : ℝ → M := fun t ↦ R p (t • v)
  have hγ_smooth : ContMDiff 𝓘(ℝ) I ∞ γ := contMDiff_retraction_smul hR.isRetraction p v
  have h0 : γ 0 = p := by simp [γ, hR.isRetraction.apply_zero p]
  have hpre : ∀ᶠ t in 𝓝 (0 : ℝ), MDifferentiableAt I 𝓘(ℝ) f (γ t) :=
    (hγ_smooth 0).continuousAt.tendsto.eventually
      (by simpa only [h0] using eventually_mdifferentiableAt_of_contMDiffAt_two hf)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let s : Set ℝ := Metric.ball 0 ε
  let φ : ℝ → ℝ := fun t ↦
    f (γ t) - f p - t * inner ℝ (mgradient I f p) v - (t ^ 2 / 2) * hessian I f p v v
  let φ' : ℝ → ℝ := fun t ↦
    deriv (f ∘ γ) t - inner ℝ (mgradient I f p) v - t * hessian I f p v v
  have hφ_deriv : ∀ t ∈ s, HasDerivWithinAt φ (φ' t) s t := fun t ht ↦ by
    have hcomp : HasDerivAt (f ∘ γ) (deriv (f ∘ γ) t) t :=
      (hasDerivAt_comp_curve (hball ht) (hasMFDerivAt_curveVelocity
        ((hγ_smooth t).mdifferentiableAt (by simp)))).differentiableAt.hasDerivAt
    have hlin : HasDerivAt (fun r : ℝ ↦ r * inner ℝ (mgradient I f p) v)
        (inner ℝ (mgradient I f p) v) t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const (inner ℝ (mgradient I f p) v)
    have hquad : HasDerivAt (fun r : ℝ ↦ (r ^ 2 / 2) * hessian I f p v v)
        (t * hessian I f p v v) t :=
      (((hasDerivAt_pow 2 t).div_const 2).mul_const (hessian I f p v v)).congr_deriv
        (by rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one]; ring)
    exact (((hcomp.sub_const (f p)).sub hlin).sub hquad).hasDerivWithinAt
  have hd0 : deriv (f ∘ γ) 0 = inner ℝ (mgradient I f p) v :=
    (hasDerivAt_comp_retraction_zero
      (hf.mdifferentiableAt (by norm_num)) hR.isRetraction v).deriv
  have hs_nhds : 𝓝[s] (0 : ℝ) = 𝓝 (0 : ℝ) := nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hε)
  have ho1 : φ' =o[𝓝[s] (0 : ℝ)] (fun t : ℝ ↦ (t - 0) ^ 1) := by
    rw [hs_nhds]
    refine (hasDerivAt_deriv_comp_retraction_zero hf hR v).isLittleO.congr (fun t ↦ ?_)
      (fun _ ↦ by simp)
    dsimp only [φ']
    rw [sub_zero, smul_eq_mul]
    change deriv (f ∘ γ) t - deriv (f ∘ γ) 0 - t * hessian I f p v v = _
    rw [hd0]
  have hpow2 := (convex_ball (0 : ℝ) ε).isLittleO_pow_succ_real
    (Metric.mem_ball_self hε) hφ_deriv ho1
  have hφ0 : φ 0 = 0 := by dsimp only [φ]; rw [h0]; ring
  rw [hs_nhds] at hpow2
  exact hpow2.congr (fun t ↦ by rw [hφ0, sub_zero]) (fun _ ↦ by simp)

end TaylorExpansion

/-! ### 5. Concrete Euclidean witnesses -/

section EuclideanWitnesses

/-- On `EuclideanSpace ℝ (Fin 2)`, the flat vector addition retraction `R p v = p + v` is a
second-order retraction. -/
theorem isSecondOrderRetraction_add_euclidean :
    IsSecondOrderRetraction 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun p v ↦ p + NormedSpace.fromTangentSpace p v) := by
  have hfun : (fun (p : EuclideanSpace ℝ (Fin 2)) v ↦ p + NormedSpace.fromTangentSpace p v) =
      riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    funext fun p ↦ funext fun v ↦ (riemannianExp_model_space p v).symm
  rw [hfun]
  exact isSecondOrderRetraction_riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) expDomain_model_space

/-- On `EuclideanSpace ℝ (Fin 2)`, the quadratic perturbation
`R p v = p + v + ‖v‖² e₀` is a first-order retraction that fails to be second-order. -/
theorem not_isSecondOrderRetraction_perturbed_euclidean :
    IsRetraction 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun p v ↦ p + NormedSpace.fromTangentSpace p v +
          (‖v‖ ^ 2) • EuclideanSpace.single 0 (1 : ℝ)) ∧
      ¬ IsSecondOrderRetraction 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun p v ↦ p + NormedSpace.fromTangentSpace p v +
          (‖v‖ ^ 2) • EuclideanSpace.single 0 (1 : ℝ)) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  let R : ∀ p : E2, TangentSpace 𝓘(ℝ, E2) p → E2 :=
    fun p v ↦ p + NormedSpace.fromTangentSpace p v + (‖v‖ ^ 2) • e₀
  have hR_first : IsRetraction 𝓘(ℝ, E2) R := by
    refine isRetraction_iff.mpr ⟨?_, fun p ↦ ⟨by simp [R], fun v ↦ ?_⟩⟩
    · let g : E2 × E2 → E2 := fun x ↦ x.1 + x.2 + (‖x.2‖ ^ 2) • e₀
      have hg_cd : ContDiff ℝ ∞ g := ((contDiff_fst.add contDiff_snd).add
        (((contDiff_snd.norm_sq ℝ).of_le le_top).smul contDiff_const))
      have hcomp : (fun z : TangentBundle 𝓘(ℝ, E2) E2 ↦ R z.proj z.2) =
          g ∘ (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E2)) := by
        funext z; dsimp only [Function.comp_apply, g, R]
        rw [norm_tangentSpace_vectorSpace]; rfl
      rw [hcomp]; exact hg_cd.contMDiff.comp contMDiff_tangentBundleModelSpaceHomeomorph
    · let g : E2 → E2 := fun u ↦ p + u + (‖u‖ ^ 2) • e₀
      have hg_eq : (fun u : E2 ↦ R p ((tangentSpaceCastModel 𝓘(ℝ, E2) p).symm u)) = g := by
        funext u
        have hnorm : ‖(tangentSpaceCastModel 𝓘(ℝ, E2) p).symm u‖ = ‖u‖ := by
          rw [norm_tangentSpace_vectorSpace]; rfl
        dsimp only [R, g]; rw [hnorm]; rfl
      have h1 : HasFDerivAt (fun u : E2 ↦ p + u) (ContinuousLinearMap.id ℝ E2) 0 :=
        (hasFDerivAt_id (0 : E2)).const_add p
      have h2 : HasFDerivAt (fun u : E2 ↦ (‖u‖ ^ 2) • e₀) (0 : E2 →L[ℝ] E2) 0 := by
        simpa using ((hasStrictFDerivAt_norm_sq (0 : E2)).hasFDerivAt).smul_const e₀
      have hg : HasFDerivAt g (ContinuousLinearMap.id ℝ E2) 0 := by
        simpa only [add_zero] using h1.fun_add h2
      rw [hg_eq, (hasMFDerivAt_iff_hasFDerivAt.2 hg).mfderiv]; rfl
  refine ⟨hR_first, fun hR_second ↦ ?_⟩
  let v₀ : TangentSpace 𝓘(ℝ, E2) (0 : E2) := (NormedSpace.fromTangentSpace (0 : E2)).symm e₀
  let γ : ℝ → E2 := fun t ↦ R 0 (t • v₀)
  have hacc := hR_second.acceleration_zero 0 v₀
  have hγ_md : MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ Set.univ :=
    ((contMDiff_retraction_smul hR_first 0 v₀).mdifferentiable (by simp)).mdifferentiableOn
  rw [← accelerationWithin_univ] at hacc
  have hzero := (accelerationWithin_eq_zero_iff (leviCivitaConnection 𝓘(ℝ, E2) E2) γ hγ_md
    (mem_univ 0)).mp hacc
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
    derivWithin_univ, christoffelMap_leviCivita_model_space, zero_apply, add_zero] at hzero
  have he0_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hγ_eq : γ = fun t : ℝ ↦ (t + t ^ 2) • e₀ := by
    funext t
    have hnorm : ‖t • v₀‖ = |t| := by
      rw [norm_smul, Real.norm_eq_abs, norm_tangentSpace_vectorSpace]; simp [v₀, he0_norm]
    dsimp only [γ, R]
    rw [zero_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, hnorm, sq_abs, ← add_smul]
  have hd1 : deriv γ = fun t : ℝ ↦ (1 + 2 * t) • e₀ := funext fun t ↦ by
    have hscal : HasDerivAt (fun r : ℝ ↦ r + r ^ 2) (1 + ↑(2 : ℕ) * t ^ (2 - 1)) t :=
      (hasDerivAt_id t).fun_add (hasDerivAt_pow 2 t)
    rw [hγ_eq]; exact ((hscal.congr_deriv (by norm_num)).smul_const e₀).deriv
  have hd2 : deriv (deriv γ) 0 = (2 : ℝ) • e₀ := by
    have hscal : HasDerivAt (fun r : ℝ ↦ (1 : ℝ) + 2 * r) (0 + 2 * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    rw [hd1]; exact ((hscal.congr_deriv (by norm_num)).smul_const e₀).deriv
  rw [hd2] at hzero
  have hnorm0 := congrArg norm hzero
  rw [norm_smul, he0_norm] at hnorm0; norm_num at hnorm0

end EuclideanWitnesses

end Optimization

end
