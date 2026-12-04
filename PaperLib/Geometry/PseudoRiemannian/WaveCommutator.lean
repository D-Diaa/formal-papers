module

public import PaperLib.Geometry.PseudoRiemannian.WaveMultiplier

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Pseudo-Riemannian Vector d'Alembertian and Wave Commutation Identities

Exact coordinate-free commutation identities for the scalar d'Alembertian $\Box_g$ with smooth
vector fields on manifolds equipped with a nondegenerate metric
`TauCeti.Manifold.ContMDiffNondegenerateMetric` (arbitrary signature), together with a curved
$2$-dimensional Lorentzian counterexample proving the necessity of the Ricci curvature term:

- `PseudoRiemannian.vecDalembertian`: rough vector d'Alembertian
  $\Box_g X = \mathrm{divEndo}_g(\nabla X)$.
- `PseudoRiemannian.divBilin_deformationTensor`: Bochner--Yano divergence identity
  $(\mathrm{div}_g \pi^X)(v) = g(\Box_g X, v) + \mathrm{Ric}(X, v) + d(\mathrm{div}_g X)(v)$.
- `PseudoRiemannian.dalembertian_comm_ricci`, `PseudoRiemannian.dalembertian_comm_deformation`,
  `PseudoRiemannian.dalembertian_comm_of_ricci_eq_zero`,
  `PseudoRiemannian.dalembertian_comm_of_isKillingField`: exact commutation formulas for
  $[\Box_g, X]$ in both Ricci-curvature and deformation-tensor forms, and Ricci-flat/Killing
  specializations.
- `PseudoRiemannian.conformalMinkowski2Metric`,
  `PseudoRiemannian.isLorentzianMetric_conformalMinkowski2Metric`,
  `PseudoRiemannian.ricciTensor_conformalMinkowski2Metric_zero`,
  `PseudoRiemannian.dalembertian_comm_without_ricci_ne`: a curved $2$-dimensional Lorentzian
  manifold on `EuclideanSpace ℝ (Fin 2)` demonstrating that the Ricci curvature term in the
  commutation identity is essential.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace PseudoRiemannian

/-! ### 6. Rough Vector d'Alembertian and Wave Commutation Formulas -/

section WaveCommutation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **rough vector d'Alembertian** (connection Laplacian on vector fields)
`□_g X = divEndo_g(∇X)`. -/
def vecDalembertian (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  g.divEndo g.leviCivitaConnection (g.leviCivitaConnection X) x

/-- Unfolding lemma for `vecDalembertian`. -/
theorem vecDalembertian_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π x : M, TangentSpace I x) (x : M) :
    vecDalembertian g X x =
      g.divEndo g.leviCivitaConnection (g.leviCivitaConnection X) x := by rfl

private theorem contMDiff_leviCivitaConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {Z : Π x : M, TangentSpace I x} (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (g.leviCivitaConnection Z y)) := by
  have h := (ContMDiffCovariantDerivative.contMDiff
    (cov := g.leviCivitaConnection) (k := (∞ : ℕ∞ω))).contMDiff (σ := Z)
    (by simpa [contMDiffOn_univ] using hZ)
  exact contMDiffOn_univ.mp h

private def metricAdjointCLM (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  ((g x).toBilinForm.metricOp (g.nondegenerate x)
    ((g x).toBilinForm.compRight A.toLinearMap)).toContinuousLinearMap

private theorem apply_metricAdjointCLM_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x) (u v : TangentSpace I x) :
    g x (metricAdjointCLM g x A u) v = g x u (A v) :=
  LinearMap.BilinForm.apply_metricOp_apply (g x).toBilinForm (g.nondegenerate x)
    ((g x).toBilinForm.compRight A.toLinearMap) u v

private theorem eq_metricAdjointCLM_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x) (u w : TangentSpace I x) :
    w = metricAdjointCLM g x A u ↔ ∀ v, g x w v = g x u (A v) := by
  refine ⟨fun h v ↦ h ▸ apply_metricAdjointCLM_apply g x A u v, fun h ↦ ?_⟩
  rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun v ↦ ?_
  change g x (w - metricAdjointCLM g x A u) v = 0
  rw [map_sub, sub_apply, h v, apply_metricAdjointCLM_apply, sub_self]

private theorem contMDiff_metricAdjointCLM [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (A x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (metricAdjointCLM g x (A x))) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (fun x ↦ metricAdjointCLM g x (A x))).2 fun σ hσ ↦ ?_
  have hcovec : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        ((g x (σ x)).comp (A x))) := by
    refine (TauCeti.Manifold.contMDiff_hom_iff (W := Bundle.Trivial M ℝ)
      (fun x ↦ (g x (σ x)).comp (A x))).2 fun τ hτ x ↦
      contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, ?_⟩
    have hpair := (g.contMDiff x).clm_bundle_apply₂ (hσ x) ((hA x).clm_bundle_apply (hτ x))
    simpa [Trivial.eq_trivialization] using (contMDiffAt_totalSpace_iff.mp hpair).2
  refine (g.contMDiff_sharp le_rfl hcovec).congr fun x ↦ ?_
  apply congrArg (TotalSpace.mk' E x)
  refine ((eq_metricAdjointCLM_iff g x (A x) (σ x) _).2 fun v ↦ ?_).symm
  rw [g.apply_sharp_apply]; rfl

private theorem apply_hom_metricAdjointCLM [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (A x)))
    (x : M) (u w z : TangentSpace I x) :
    g x (g.leviCivitaConnection.hom g.leviCivitaConnection
      (fun y ↦ metricAdjointCLM g y (A y)) x u w) z =
      g x w (g.leviCivitaConnection.hom g.leviCivitaConnection A x u z) := by
  have hAd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y' ↦ TangentSpace I y' →L[ℝ] TangentSpace I y') y (A y)) x :=
    (hA x).mdifferentiableAt (by simp)
  have hAsd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y' ↦ TangentSpace I y' →L[ℝ] TangentSpace I y') y (metricAdjointCLM g y (A y))) x :=
    ((contMDiff_metricAdjointCLM g hA) x).mdifferentiableAt (by simp)
  let W := extend E w; let Z := extend E z
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I E w
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E z
  have hfun : (fun y ↦ g y (metricAdjointCLM g y (A y) (W y)) (Z y)) =
      fun y ↦ g y (W y) (A y (Z y)) :=
    funext fun y ↦ apply_metricAdjointCLM_apply g y (A y) (W y) (Z y)
  have hm₁ := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    (hAsd.clm_bundle_apply hW) hZ u
  have hm₂ := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    hW (hAd.clm_bundle_apply hZ) u
  rw [hfun, hm₂] at hm₁
  rw [g.leviCivitaConnection.hom_apply_eq_extend g.leviCivitaConnection hAsd u w,
    g.leviCivitaConnection.hom_apply_eq_extend g.leviCivitaConnection hAd u z]
  simp only [map_sub, sub_apply]
  simp only [W, Z, extend_apply_self] at hm₁
  rw [apply_metricAdjointCLM_apply, ← apply_metricAdjointCLM_apply g x (A x) w]; linarith

private theorem trace_metricAdjointCLM_comp_of_selfAdjoint
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (A P : TangentSpace I x →L[ℝ] TangentSpace I x)
    (hP : ∀ u v, g x (P u) v = g x u (P v)) :
    LinearMap.trace ℝ (TangentSpace I x)
      ((metricAdjointCLM g x A).toLinearMap.comp P.toLinearMap) =
      LinearMap.trace ℝ (TangentSpace I x) (A.toLinearMap.comp P.toLinearMap) := by
  let g₀ := (g x).toBilinForm; let hnd := g.nondegenerate x
  let b := Module.finBasis ℝ (TangentSpace I x); let d := g₀.dualBasis hnd b
  have hcomm : LinearMap.trace ℝ (TangentSpace I x) (A.toLinearMap.comp P.toLinearMap) =
      LinearMap.trace ℝ (TangentSpace I x) (P.toLinearMap.comp A.toLinearMap) :=
    LinearMap.trace_mul_comm ℝ A.toLinearMap P.toLinearMap
  rw [hcomm, ← LinearMap.BilinForm.metricTrace_compLeft g₀ hnd,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis g₀ hnd _ b,
    ← LinearMap.BilinForm.metricTrace_compLeft g₀ hnd,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) hnd _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change g x (metricAdjointCLM g x A (P (d i))) (b i) = g x (P (A (b i))) (d i)
  rw [apply_metricAdjointCLM_apply, hP (d i) (A (b i)), g.apply_comm x (d i)]

private theorem hom_leviCivitaConnection_sub_swap [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.hom g.leviCivitaConnection (g.leviCivitaConnection Z) x u v -
      g.leviCivitaConnection.hom g.leviCivitaConnection (g.leviCivitaConnection Z) x v u =
        g.leviCivitaConnection.curvatureTensor x u v (Z x) := by
  have hP := contMDiff_leviCivitaConnection g hZ
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  rw [g.leviCivitaConnection.curvatureTensor_apply x hU hV hZ,
    g.curvatureOperator_of_leviCivitaConnection_eq hP (fun _ _ ↦ rfl) hU hV x]

/-- **Bochner-Yano divergence identity for the deformation tensor**:
`(div_g π^X)(v) = g(□_g X, v) + Ric(X, v) + d(div X)(v)`. -/
theorem divBilin_deformationTensor [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) (v : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection
        (fun y ↦ (deformationTensor g X y).toContinuousBilinearMap) x v =
      g x (vecDalembertian g X x) v + g.leviCivitaConnection.ricciTensor x (X x) v +
        mvfderiv I (fun y ↦ divVec g.leviCivitaConnection X y) x v := by
  let A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y := g.leviCivitaConnection X
  let Astar : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y :=
    fun y ↦ metricAdjointCLM g y (A y)
  have hA := contMDiff_leviCivitaConnection g hX
  have hAs := contMDiff_metricAdjointCLM g hA
  have hAd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)) x :=
    (hA x).mdifferentiableAt (by simp)
  have hAsd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (Astar y)) x :=
    (hAs x).mdifferentiableAt (by simp)
  have hQdiff := mdifferentiableAt_add_section hAd hAsd
  have hBQ : ∀ y u w, (deformationTensor g X y).toContinuousBilinearMap u w =
      g y ((A + Astar) y u) w := fun y u w ↦ by
    simp only [LinearMap.toContinuousBilinearMap_apply, deformationTensor_apply, Pi.add_apply,
      add_apply, map_add, A, Astar, apply_metricAdjointCLM_apply]
  rw [← g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.apply_divEndo_eq_divBilin
    g hQdiff hBQ v]
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [g.divEndo_eq_sum_dualBasis g.leviCivitaConnection (A + Astar) x b,
    (g.leviCivitaConnection.hom g.leviCivitaConnection).isCovariantDerivativeOnUniv.add hAd hAsd]
  simp only [add_apply, Finset.sum_add_distrib, map_add]
  have hdivA : g x (∑ i, g.leviCivitaConnection.hom g.leviCivitaConnection A x (d i) (b i)) v =
      g x (vecDalembertian g X x) v := by
    rw [vecDalembertian_def, g.divEndo_eq_sum_dualBasis g.leviCivitaConnection A x b]
  have hdivAs : g x (∑ i, g.leviCivitaConnection.hom g.leviCivitaConnection Astar x (d i) (b i)) v =
      g.leviCivitaConnection.ricciTensor x (X x) v +
        mvfderiv I (fun y ↦ divVec g.leviCivitaConnection X y) x v := by
    rw [map_sum, sum_apply]
    have hterm : ∀ i,
        g x (g.leviCivitaConnection.hom g.leviCivitaConnection Astar x (d i) (b i)) v =
          g x (g.leviCivitaConnection.curvatureTensor x (d i) v (X x)) (b i) +
            g x (g.leviCivitaConnection.hom g.leviCivitaConnection A x v (d i)) (b i) := fun i ↦ by
      rw [apply_hom_metricAdjointCLM g hA x (d i) (b i) v]
      have hcurv := hom_leviCivitaConnection_sub_swap g hX x (d i) v
      have heq : g.leviCivitaConnection.hom g.leviCivitaConnection A x (d i) v =
          g.leviCivitaConnection.curvatureTensor x (d i) v (X x) +
            g.leviCivitaConnection.hom g.leviCivitaConnection A x v (d i) := by
        change g.leviCivitaConnection.hom g.leviCivitaConnection (g.leviCivitaConnection X) x
          (d i) v = _; rw [← hcurv]; abel
      rw [heq, map_add, g.apply_comm x (b i), g.apply_comm x (b i)]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hric : ∑ i, g x (g.leviCivitaConnection.curvatureTensor x (d i) v (X x)) (b i) =
        g.leviCivitaConnection.ricciTensor x (X x) v := by
      rw [g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x (X x) v,
        g.ricciTensor_eq_metricTrace g.leviCivitaConnection x v (X x),
        LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]; rfl
    have htr : ∑ i, g x (g.leviCivitaConnection.hom g.leviCivitaConnection A x v (d i)) (b i) =
        mvfderiv I (fun y ↦ divVec g.leviCivitaConnection X y) x v := by
      have hdiv_eq : (fun y ↦ divVec g.leviCivitaConnection X y) =
          fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y).toLinearMap :=
        funext fun y ↦ divVec_def g.leviCivitaConnection X y
      rw [hdiv_eq, CovariantDerivative.mvfderiv_trace_eq_trace_hom g.leviCivitaConnection hAd v,
        ← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
        LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]; rfl
    rw [hric, htr]
  rw [hdivA, hdivAs]; ring

/-- **Exact vector-field commutation formula for the wave operator with Ricci curvature**:
`[□_g, X] φ = 2 tr((∇X) ∘ HessOp_g φ) + g(□_g X, ∇φ) + Ric(X, ∇φ)`. -/
theorem dalembertian_comm_ricci [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    g.dalembertian (fun y ↦ mvfderiv I φ y (X y)) x - mvfderiv I (g.dalembertian φ) x (X x) =
      2 * LinearMap.trace ℝ (TangentSpace I x)
          ((g.leviCivitaConnection X x).toLinearMap.comp (g.hessianOp φ x).toLinearMap) +
        g x (vecDalembertian g X x) (lorentzGrad g φ x) +
        g.leviCivitaConnection.ricciTensor x (X x) (lorentzGrad g φ x) := by
  let G := lorentzGrad g φ
  let P : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y := g.hessianOp φ
  let A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y := g.leviCivitaConnection X
  let Astar : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y :=
    fun y ↦ metricAdjointCLM g y (A y)
  have hG : CMDiff ∞ (T% G) := contMDiff_lorentzGrad g hφ
  have hP := contMDiff_leviCivitaConnection g hG
  have hA := contMDiff_leviCivitaConnection g hX
  have hAs := contMDiff_metricAdjointCLM g hA
  have hPd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (P y)) x :=
    (hP x).mdifferentiableAt (by simp)
  have hAsd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (Astar y)) x :=
    (hAs x).mdifferentiableAt (by simp)
  have hGd : MDiffAt (T% G) x := (hG x).mdifferentiableAt (by simp)
  have hXd : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  let V₁ : Π y : M, TangentSpace I y := fun y ↦ P y (X y)
  let V₂ : Π y : M, TangentSpace I y := fun y ↦ Astar y (G y)
  have hgrad_eq : lorentzGrad g (fun y ↦ mvfderiv I φ y (X y)) = V₁ + V₂ := by
    funext y
    refine ((eq_lorentzGrad_iff g (fun z ↦ mvfderiv I φ z (X z)) y (V₁ y + V₂ y)).2 fun u ↦ ?_).symm
    have hfun : (fun z ↦ mvfderiv I φ z (X z)) = fun z ↦ g z (G z) (X z) :=
      funext fun z ↦ (apply_lorentzGrad_apply g φ z (X z)).symm
    rw [hfun, g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      ((hG y).mdifferentiableAt (by simp)) ((hX y).mdifferentiableAt (by simp)) u,
      map_add, add_apply]
    simp only [V₁, V₂, P, A, Astar, G, g.hessianOp_apply, apply_metricAdjointCLM_apply,
      g.apply_leviCivitaConnection_lorentzGrad_comm hφ y (X y) u, g.apply_comm y (X y)]
  have hdiv1 : divVec g.leviCivitaConnection V₁ x =
      mvfderiv I (g.dalembertian φ) x (X x) +
        g.leviCivitaConnection.ricciTensor x (X x) (G x) +
        LinearMap.trace ℝ (TangentSpace I x) ((A x).toLinearMap.comp (P x).toLinearMap) := by
    let L₁ : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
      (g.leviCivitaConnection.hom g.leviCivitaConnection P x (X x)).toLinearMap
    let L₂ : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
      ((g.leviCivitaConnection.curvatureTensor x).flip (X x)).flip (G x)
    let L₃ : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (P x).toLinearMap.comp (A x).toLinearMap
    have hmap : (g.leviCivitaConnection V₁ x).toLinearMap = L₁ + L₂ + L₃ := by
      ext u
      change g.leviCivitaConnection (fun y ↦ P y (X y)) x u =
        g.leviCivitaConnection.hom g.leviCivitaConnection P x (X x) u +
          g.leviCivitaConnection.curvatureTensor x u (X x) (G x) + P x (A x u)
      have hhom := g.leviCivitaConnection.hom_apply g.leviCivitaConnection hPd hXd u
      have hcurv := hom_leviCivitaConnection_sub_swap g hG x u (X x)
      have hhom' : g.leviCivitaConnection (fun y ↦ P y (X y)) x u =
          g.leviCivitaConnection.hom g.leviCivitaConnection P x u (X x) + P x (A x u) := by
        rw [hhom]; abel
      rw [hhom']
      have hswap : g.leviCivitaConnection.hom g.leviCivitaConnection P x u (X x) =
          g.leviCivitaConnection.hom g.leviCivitaConnection P x (X x) u +
            g.leviCivitaConnection.curvatureTensor x u (X x) (G x) := by
        have hPeq : P = g.leviCivitaConnection G := rfl
        rw [hPeq, ← hcurv]; abel
      rw [hswap]
    rw [divVec_def, hmap, map_add, map_add]
    have htr1 :
        LinearMap.trace ℝ (TangentSpace I x) L₁ = mvfderiv I (g.dalembertian φ) x (X x) := by
      have hbox : g.dalembertian φ =
          fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (P y).toLinearMap :=
        funext fun y ↦ g.dalembertian_eq_trace_hessianOp φ y
      rw [hbox, CovariantDerivative.mvfderiv_trace_eq_trace_hom g.leviCivitaConnection hPd (X x)]
    have htr2 : LinearMap.trace ℝ (TangentSpace I x) L₂ =
        g.leviCivitaConnection.ricciTensor x (X x) (G x) :=
      (g.leviCivitaConnection.ricciTensor_apply x (X x) (G x)).symm
    have htr3 : LinearMap.trace ℝ (TangentSpace I x) L₃ =
        LinearMap.trace ℝ (TangentSpace I x) ((A x).toLinearMap.comp (P x).toLinearMap) :=
      LinearMap.trace_mul_comm ℝ (P x).toLinearMap (A x).toLinearMap
    rw [htr1, htr2, htr3]
  have hdiv2 : divVec g.leviCivitaConnection V₂ x =
      g x (vecDalembertian g X x) (G x) +
        LinearMap.trace ℝ (TangentSpace I x) ((A x).toLinearMap.comp (P x).toLinearMap) := by
    let L₁ : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
      (g.leviCivitaConnection.hom g.leviCivitaConnection Astar x).toLinearMap₁₂.flip (G x)
    let L₂ : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
      (Astar x).toLinearMap.comp (P x).toLinearMap
    have hmap : (g.leviCivitaConnection V₂ x).toLinearMap = L₁ + L₂ := by
      ext u
      change g.leviCivitaConnection (fun y ↦ Astar y (G y)) x u =
        g.leviCivitaConnection.hom g.leviCivitaConnection Astar x u (G x) + Astar x (P x u)
      have hhom := g.leviCivitaConnection.hom_apply g.leviCivitaConnection hAsd hGd u
      have hPu : P x u = g.leviCivitaConnection G x u := rfl
      rw [hhom, hPu]; abel
    rw [divVec_def, hmap, map_add]
    have htr1 : LinearMap.trace ℝ (TangentSpace I x) L₁ = g x (vecDalembertian g X x) (G x) := by
      let b := Module.finBasis ℝ (TangentSpace I x)
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      rw [← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
        LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b,
        vecDalembertian_def, g.divEndo_eq_sum_dualBasis g.leviCivitaConnection A x b,
        g.apply_comm x _ (G x), map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change g x (g.leviCivitaConnection.hom g.leviCivitaConnection Astar x (d i) (G x)) (b i) =
        g x (G x) (g.leviCivitaConnection.hom g.leviCivitaConnection A x (d i) (b i))
      exact apply_hom_metricAdjointCLM g hA x (d i) (G x) (b i)
    have htr2 : LinearMap.trace ℝ (TangentSpace I x) L₂ =
        LinearMap.trace ℝ (TangentSpace I x) ((A x).toLinearMap.comp (P x).toLinearMap) :=
      trace_metricAdjointCLM_comp_of_selfAdjoint g x (A x) (P x)
        (g.apply_leviCivitaConnection_lorentzGrad_comm hφ x)
    rw [htr1, htr2]
  rw [g.dalembertian_def, hgrad_eq,
    divVec_add g.leviCivitaConnection (hPd.clm_bundle_apply hXd) (hAsd.clm_bundle_apply hGd),
    hdiv1, hdiv2]; ring

/-- **Exact deformation-tensor commutation formula for the wave operator**:
`[□_g, X] φ = ⟨π^X, Hess_g φ⟩_g + (div_g π^X)(∇φ) - (1 / 2) d(tr_g π^X)(∇φ)`. -/
theorem dalembertian_comm_deformation [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    g.dalembertian (fun y ↦ mvfderiv I φ y (X y)) x - mvfderiv I (g.dalembertian φ) x (X x) =
      bilinInner g x (deformationTensor g X x) (g.hessian φ x) +
        g.divBilin g.leviCivitaConnection
          (fun y ↦ (deformationTensor g X y).toContinuousBilinearMap) x (lorentzGrad g φ x) -
        (1 / 2 : ℝ) * mvfderiv I
          (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (deformationTensor g X y))
          x (lorentzGrad g φ x) := by
  have htr : (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (deformationTensor g X y)) =
      fun y ↦ (2 : ℝ) * divVec g.leviCivitaConnection X y :=
    funext fun y ↦ metricTrace_deformationTensor g X y
  have hdiv_diff : MDiffAt (fun y ↦ divVec g.leviCivitaConnection X y) x := by
    have hAd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (g.leviCivitaConnection X y)) x :=
      ((contMDiff_leviCivitaConnection g hX) x).mdifferentiableAt (by simp)
    let e := trivializationAt E (TangentSpace I) x
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
    have hnear : (fun y ↦ divVec g.leviCivitaConnection X y) =ᶠ[𝓝 x]
        fun y ↦ ∑ i, e.localFrameCoeff I (Module.finBasis ℝ E) i y
          (g.leviCivitaConnection X y (e.localFrame (Module.finBasis ℝ E) i y)) :=
      Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy ↦ by
        dsimp only
        rw [divVec_def, trace_eq_sum_localFrameCoeff I (Module.finBasis ℝ E) hy]
        simp only [ContinuousLinearMap.coe_coe]
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ hnear
    let fsum : Fin (Module.finrank ℝ E) → M → ℝ := fun i y ↦
      e.localFrameCoeff I (Module.finBasis ℝ E) i y
        (g.leviCivitaConnection X y (e.localFrame (Module.finBasis ℝ E) i y))
    have hsum : MDiffAt (∑ i : Fin (Module.finrank ℝ E), fsum i) x :=
      MDifferentiableAt.sum fun i _ ↦ mdifferentiableAt_localFrameCoeff
        (Module.finBasis ℝ E) hx (hAd.clm_bundle_apply
          ((contMDiffAt_localFrame_of_mem (n := 1) e (Module.finBasis ℝ E) i hx).mdifferentiableAt
            one_ne_zero)) i
    convert hsum using 1
    ext y
    exact (Finset.sum_apply y Finset.univ fsum).symm
  have hderiv : mvfderiv I (fun y ↦ (2 : ℝ) * divVec g.leviCivitaConnection X y) x
      (lorentzGrad g φ x) =
      2 * mvfderiv I (fun y ↦ divVec g.leviCivitaConnection X y) x (lorentzGrad g φ x) := by
    have hm := congr($(mvfderiv_fun_mul (mdifferentiableAt_const (c := (2 : ℝ))) hdiv_diff)
      (lorentzGrad g φ x))
    rw [add_apply, smul_apply, smul_apply, mvfderiv_const, zero_apply, smul_zero, add_zero,
      smul_eq_mul] at hm
    exact hm
  rw [dalembertian_comm_ricci g hφ hX x, bilinInner_deformationTensor_hessian g hφ X x,
    divBilin_deformationTensor g hX x (lorentzGrad g φ x), htr, hderiv]; ring

/-- **Ricci-flat specialization of the wave commutation formula**: when `Ric_x = 0`,
`[□_g, X] φ = 2 tr((∇X) ∘ HessOp_g φ) + g(□_g X, ∇φ)`. -/
theorem dalembertian_comm_of_ricci_eq_zero [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) {x : M}
    (hric : g.leviCivitaConnection.ricciTensor x = 0) :
    g.dalembertian (fun y ↦ mvfderiv I φ y (X y)) x - mvfderiv I (g.dalembertian φ) x (X x) =
      2 * LinearMap.trace ℝ (TangentSpace I x)
          ((g.leviCivitaConnection X x).toLinearMap.comp (g.hessianOp φ x).toLinearMap) +
        g x (vecDalembertian g X x) (lorentzGrad g φ x) := by
  rw [dalembertian_comm_ricci g hφ hX x, hric]; simp

/-- **Killing-field commutation**: every smooth Killing field commutes with the wave operator,
`□_g (X φ) = X (□_g φ)`. -/
theorem dalembertian_comm_of_isKillingField [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X))
    (hK : g.IsKillingField g.leviCivitaConnection X) (x : M) :
    g.dalembertian (fun y ↦ mvfderiv I φ y (X y)) x = mvfderiv I (g.dalembertian φ) x (X x) := by
  have hpi : ∀ y, deformationTensor g X y = 0 :=
    (deformationTensor_eq_zero_iff_isKillingField g X).2 hK
  have hcomm := dalembertian_comm_deformation g hφ hX x
  have hB0 : (fun y ↦ (deformationTensor g X y).toContinuousBilinearMap) =
      fun y ↦ (0 : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) := by
    funext y; ext u v; simp [hpi y]
  have htr0 : (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y)
      (deformationTensor g X y)) = fun _ ↦ (0 : ℝ) := by funext y; simp [hpi y]
  have hdiv0 : g.divBilin g.leviCivitaConnection
      (fun y ↦ (0 : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x
      (lorentzGrad g φ x) = 0 := by
    rw [g.divBilin_eq_sum_dualBasis _ _ x (Module.finBasis ℝ (TangentSpace I x))]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hb0 : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
        MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun _ : M ↦ (0 : ℝ)) x :=
      fun _ _ _ _ ↦ mdifferentiableAt_const
    rw [g.leviCivitaConnection.derivBilinearTensor_apply_eq_extend hb0]; simp [mvfderiv_const]
  rw [hpi x, bilinInner_zero_left, hB0, hdiv0, htr0, mvfderiv_const, zero_apply] at hcomm
  linarith

end WaveCommutation

/-! ### 7. Curved 2D Lorentzian Counterexample (Necessity of the Ricci Term) -/

section CurvedCounterexample

private def minkowskiBilin2CLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

private theorem minkowskiBilin2CLM_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    minkowskiBilin2CLM u v = u 0 * v 0 - u 1 * v 1 := by
  simp only [minkowskiBilin2CLM, sub_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]

private theorem minkowskiBilin2CLM_isSymm : minkowskiBilin2CLM.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, minkowskiBilin2CLM_apply]; ring⟩

private theorem minkowskiBilin2CLM_nondegenerate :
    minkowskiBilin2CLM.toBilinForm.Nondegenerate := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hsep : ∀ u : EuclideanSpace ℝ (Fin 2),
      (∀ v, minkowskiBilin2CLM.toBilinForm u v = 0) → u = 0 := by
    intro u hu; ext i; have hi := hu (b i)
    fin_cases i
    · simpa [b, minkowskiBilin2CLM_apply] using hi
    · exact neg_eq_zero.mp (by simpa [b, minkowskiBilin2CLM_apply] using hi)
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [minkowskiBilin2CLM_isSymm.eq]; exact hv u⟩

private def flatMinkowski2 :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)) :=
  constNondegenerateMetric minkowskiBilin2CLM minkowskiBilin2CLM_isSymm
    minkowskiBilin2CLM_nondegenerate

private theorem isLorentzianMetric_flatMinkowski2 : IsLorentzianMetric 1 flatMinkowski2 := by
  rw [isLorentzianMetric_iff]; intro x
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  let Q₀ : QuadraticForm ℝ (ℝ × ℝ) := Qsq.prod (-Qsq)
  let φ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun p ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun ⟨a, b⟩ ↦ by simp
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp }
  let e : (flatMinkowski2 x).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv := (NormedSpace.fromTangentSpace x).toLinearEquiv.trans φ
      map_app' := fun v ↦ by
        let w : EuclideanSpace ℝ (Fin 2) := NormedSpace.fromTangentSpace x v
        change w 0 * w 0 + -(w 1 * w 1) = flatMinkowski2 x v v
        change w 0 * w 0 + -(w 1 * w 1) = minkowskiBilin2CLM w w
        rw [minkowskiBilin2CLM_apply]; ring }
  have hpd1 : Qsq.PosDef := fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd1).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd1 : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd1).2
    have hsum1 := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd1
    rw [hneg1, Module.finrank_self] at hsum1; omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      QuadraticForm.sigPos_prod, sigPos_neg, hpos1, hneg1]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      QuadraticForm.sigNeg_prod, sigNeg_neg, hpos1, hneg1]

/-- The curved $2$-dimensional conformally flat Lorentzian metric
`g_p = e^{p₀²} (dx₀² - dx₁²)` on `EuclideanSpace ℝ (Fin 2)`. -/
def conformalMinkowski2Metric :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)) where
  toContMDiffSection :=
    { toFun := fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (p 0 ^ 2) • flatMinkowski2 p
      contMDiff_toFun :=
        (Real.contDiff_exp.contMDiff.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contMDiff.pow 2)).smul_section
          flatMinkowski2.contMDiff }
  symm p := ⟨fun u v ↦ by
    change Real.exp (p 0 ^ 2) * flatMinkowski2 p u v = Real.exp (p 0 ^ 2) * flatMinkowski2 p v u
    rw [flatMinkowski2.apply_comm]⟩
  nondegenerate p := by
    have hpos : Real.exp (p 0 ^ 2) ≠ 0 := (Real.exp_pos _).ne'
    have hsep : ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p,
        (∀ v, (Real.exp (p 0 ^ 2) • flatMinkowski2 p).toBilinForm u v = 0) → u = 0 := by
      intro u hu
      exact (flatMinkowski2.nondegenerate p).1 u fun v ↦
        (mul_eq_zero.mp (hu v)).resolve_left hpos
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
      change Real.exp (p 0 ^ 2) * flatMinkowski2 p v u = 0
      rw [flatMinkowski2.apply_comm]; exact hv u⟩

/-- Pointwise coordinate formula for `conformalMinkowski2Metric`:
`g_p(u, v) = e^{p₀²} (u₀ v₀ - u₁ v₁)`. -/
@[simp, grind =] theorem conformalMinkowski2Metric_apply (p : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    conformalMinkowski2Metric p u v =
      Real.exp (p 0 ^ 2) *
        (NormedSpace.fromTangentSpace p u 0 * NormedSpace.fromTangentSpace p v 0 -
          NormedSpace.fromTangentSpace p u 1 * NormedSpace.fromTangentSpace p v 1) := by
  change Real.exp (p 0 ^ 2) *
    minkowskiBilin2CLM (NormedSpace.fromTangentSpace p u) (NormedSpace.fromTangentSpace p v) = _
  rw [minkowskiBilin2CLM_apply]

/-- `conformalMinkowski2Metric` has Lorentzian signature `(1, 1)` (`IsLorentzianMetric 1`). -/
theorem isLorentzianMetric_conformalMinkowski2Metric :
    IsLorentzianMetric 1 conformalMinkowski2Metric := by
  rw [isLorentzianMetric_iff]; intro p
  have hmink := (isLorentzianMetric_iff 1 flatMinkowski2).mp isLorentzianMetric_flatMinkowski2 p
  let c : ℝ := Real.exp (p 0 ^ 2 / 2)
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  have hcsq : c * c = Real.exp (p 0 ^ 2) := by simp only [c, ← Real.exp_add]; congr 1; ring
  let e : (conformalMinkowski2Metric p).toBilinForm.toQuadraticMap.IsometryEquiv
      (flatMinkowski2 p).toBilinForm.toQuadraticMap :=
    { toLinearEquiv :=
        { toFun := fun v ↦ c • v
          invFun := fun v ↦ c⁻¹ • v
          left_inv := fun v ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
          right_inv := fun v ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
          map_add' := fun u v ↦ smul_add c u v
          map_smul' := fun r v ↦ smul_comm c r v }
      map_app' := fun v ↦ by
        change flatMinkowski2 p (c • v) (c • v) = conformalMinkowski2Metric p v v
        rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, hcsq]
        change Real.exp (p 0 ^ 2) *
          minkowskiBilin2CLM (NormedSpace.fromTangentSpace p v)
            (NormedSpace.fromTangentSpace p v) = _
        rw [minkowskiBilin2CLM_apply, conformalMinkowski2Metric_apply] }
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      ← ContMDiffNondegenerateMetric.signature_fst, hmink]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      ← ContMDiffNondegenerateMetric.signature_snd, hmink]

private def conformalMinkowski2Gamma (p : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
  let pr0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
    (NormedSpace.fromTangentSpace p).toContinuousLinearMap
  let pr1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
    (NormedSpace.fromTangentSpace p).toContinuousLinearMap
  let b0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
    (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let b1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
    (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  p 0 • (pr0.smulRight (pr0.smulRight b0 + pr1.smulRight b1) +
    pr1.smulRight (pr1.smulRight b0 + pr0.smulRight b1))

private theorem conformalMinkowski2Gamma_apply (p : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    NormedSpace.fromTangentSpace p (conformalMinkowski2Gamma p v u) =
      (p 0 * (NormedSpace.fromTangentSpace p u 0 * NormedSpace.fromTangentSpace p v 0 +
          NormedSpace.fromTangentSpace p u 1 * NormedSpace.fromTangentSpace p v 1)) •
        EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      (p 0 * (NormedSpace.fromTangentSpace p u 0 * NormedSpace.fromTangentSpace p v 1 +
          NormedSpace.fromTangentSpace p u 1 * NormedSpace.fromTangentSpace p v 0)) •
        EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext i; fin_cases i <;>
    (simp only [conformalMinkowski2Gamma, map_add, map_smul, add_apply,
       smul_apply, ContinuousLinearMap.smulRight_apply,
       ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
       ContinuousLinearEquiv.apply_symm_apply, PiLp.add_apply, PiLp.smul_apply,
       smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.basisFun_apply,
       PiLp.single_apply, Fin.isValue];
     ring)

private def conformalMinkowski2Conn :
    CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2))).addOneForm conformalMinkowski2Gamma

private theorem conformalMinkowski2Conn_apply
    {Y : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hY : DifferentiableAt ℝ (Y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) p)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    NormedSpace.fromTangentSpace p (conformalMinkowski2Conn Y p u) =
      fderiv ℝ (Y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) p
        (NormedSpace.fromTangentSpace p u) +
      (p 0 * (NormedSpace.fromTangentSpace p u 0 * NormedSpace.fromTangentSpace p (Y p) 0 +
          NormedSpace.fromTangentSpace p u 1 * NormedSpace.fromTangentSpace p (Y p) 1)) •
        EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      (p 0 * (NormedSpace.fromTangentSpace p u 0 * NormedSpace.fromTangentSpace p (Y p) 1 +
          NormedSpace.fromTangentSpace p u 1 * NormedSpace.fromTangentSpace p (Y p) 0)) •
        EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  have hflat := leviCivitaConnection_eq_fderiv_model_space hY (NormedSpace.fromTangentSpace p u)
  have hsymm : (tangentSpaceCastModel (𝓡 2) p).symm (NormedSpace.fromTangentSpace p u) = u :=
    (NormedSpace.fromTangentSpace p).symm_apply_apply u
  rw [hsymm] at hflat
  have hflat' : NormedSpace.fromTangentSpace p
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) Y p u) =
      fderiv ℝ (Y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) p
        (NormedSpace.fromTangentSpace p u) := hflat
  change NormedSpace.fromTangentSpace p
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) Y p u + conformalMinkowski2Gamma p (Y p) u) = _
  rw [map_add, hflat', conformalMinkowski2Gamma_apply, add_assoc]

private theorem isLeviCivitaConnection_conformalMinkowski2Conn :
    conformalMinkowski2Metric.IsLeviCivitaConnection conformalMinkowski2Conn := by
  refine ⟨?_, ?_⟩
  · refine conformalMinkowski2Metric.isMetricCompatible_iff.2 fun {p} {X Y Z} _ hY hZ ↦ ?_
    have hY' := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hY
    have hZ' := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hZ
    have hY0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp p hY'.hasFDerivAt
    have hY1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp p hY'.hasFDerivAt
    have hZ0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp p hZ'.hasFDerivAt
    have hZ1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp p hZ'.hasFDerivAt
    have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (y 0 ^ 2))
        ((Real.exp (p 0 ^ 2) * (2 * p 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p := by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2)
          ((2 * p 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p := by
        simpa [mul_comm] using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.pow 2
      have h2 := (Real.hasDerivAt_exp (p 0 ^ 2)).comp_hasFDerivAt p h1
      simpa [Function.comp_def, smul_smul] using h2
    have hprod := hexp.mul ((hY0.mul hZ0).sub (hY1.mul hZ1))
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ conformalMinkowski2Metric y (Y y) (Z y)) =
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (y 0 ^ 2)) *
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ∘
              (Y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) *
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ∘
              (Z : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) -
           (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) ∘
              (Y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) *
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) ∘
              (Z : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))) := by
      funext y; exact conformalMinkowski2Metric_apply y (Y y) (Z y)
    rw [hfun, mvfderiv_eq_fderiv, hprod.fderiv,
      conformalMinkowski2Metric_apply, conformalMinkowski2Metric_apply,
      conformalMinkowski2Conn_apply hY', conformalMinkowski2Conn_apply hZ']
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Function.comp, Pi.mul_apply, Pi.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, NormedSpace.fromTangentSpace_apply, Fin.isValue]
    simp only [ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply]
    norm_num; ring
  · refine (torsion_eq_zero_iff conformalMinkowski2Conn).2 fun {V W} {p} hV hW ↦ ?_
    have hV' := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hV
    have hW' := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hW
    rw [congrFun mlieBracket_eq_lieBracket p]
    refine (NormedSpace.fromTangentSpace p).injective ?_
    rw [map_sub]
    change NormedSpace.fromTangentSpace p (conformalMinkowski2Conn W p (V p)) -
      NormedSpace.fromTangentSpace p (conformalMinkowski2Conn V p (W p)) =
      fderiv ℝ (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) p
        (NormedSpace.fromTangentSpace p (V p)) -
      fderiv ℝ (V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) p
        (NormedSpace.fromTangentSpace p (W p))
    rw [conformalMinkowski2Conn_apply hW', conformalMinkowski2Conn_apply hV']
    ext i; fin_cases i <;>
      (simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
         EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.isValue];
       norm_num; ring)

private theorem leviCivitaConnection_conformalMinkowski2Metric_apply
    {Y : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hY : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent (T% Y) p)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    conformalMinkowski2Metric.leviCivitaConnection Y p u = conformalMinkowski2Conn Y p u :=
  (conformalMinkowski2Metric.isLeviCivitaConnection_leviCivitaConnection.uniqueness
    isLeviCivitaConnection_conformalMinkowski2Conn hY u)

/-- Explicit nonvanishing Ricci curvature at the origin of
`(EuclideanSpace ℝ (Fin 2), conformalMinkowski2Metric)`: `Ric_0(e₁, e₁) = 1`. -/
theorem ricciTensor_conformalMinkowski2Metric_zero :
    let p0 : EuclideanSpace ℝ (Fin 2) := 0
    let e2 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p0 :=
      EuclideanSpace.basisFun (Fin 2) ℝ 1
    conformalMinkowski2Metric.leviCivitaConnection.ricciTensor p0 e2 e2 = 1 := by
  intro p0 e2
  let e1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let E1 : Π p : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
    fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0
  let E2 : Π p : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
    fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hE1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞ (T% E1) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hE2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞ (T% E2) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hR12 : conformalMinkowski2Metric.leviCivitaConnection.curvatureTensor p0 e1 e2 e2 = e1 := by
    rw [conformalMinkowski2Metric.leviCivitaConnection.curvatureTensor_apply p0 hE1 hE2 hE2,
      curvatureOperator_apply]
    have hbr : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) E1 E2 p0 = 0 :=
      mlieBracket_const_model_space (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) p0
    let V22 : Π y : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y :=
      fun y ↦ y 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0
    let V21 : Π y : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y :=
      fun y ↦ y 0 • EuclideanSpace.basisFun (Fin 2) ℝ 1
    have hE1f : ∀ y : EuclideanSpace ℝ (Fin 2),
        NormedSpace.fromTangentSpace y (E1 y) = EuclideanSpace.basisFun (Fin 2) ℝ 0 := fun _ ↦ rfl
    have hE2f : ∀ y : EuclideanSpace ℝ (Fin 2),
        NormedSpace.fromTangentSpace y (E2 y) = EuclideanSpace.basisFun (Fin 2) ℝ 1 := fun _ ↦ rfl
    have hV22f : ∀ y : EuclideanSpace ℝ (Fin 2),
        NormedSpace.fromTangentSpace y (V22 y) = y 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 :=
      fun _ ↦ rfl
    have hV21f : ∀ y : EuclideanSpace ℝ (Fin 2),
        NormedSpace.fromTangentSpace y (V21 y) = y 0 • EuclideanSpace.basisFun (Fin 2) ℝ 1 :=
      fun _ ↦ rfl
    have hdE2 : ∀ y : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ (E2 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) y = 0 :=
      fun y ↦ (hasFDerivAt_const _ y).fderiv
    have h22 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        conformalMinkowski2Metric.leviCivitaConnection E2 y (E2 y)) = V22 := by
      funext y
      rw [leviCivitaConnection_conformalMinkowski2Metric_apply
        ((hE2 y).mdifferentiableAt (by simp))]
      refine (NormedSpace.fromTangentSpace y).injective ?_
      rw [conformalMinkowski2Conn_apply (differentiableAt_const _), hE2f, hV22f, hdE2]
      ext i; fin_cases i <;>
        simp [EuclideanSpace.basisFun_apply]
    have h21 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        conformalMinkowski2Metric.leviCivitaConnection E2 y (E1 y)) = V21 := by
      funext y
      rw [leviCivitaConnection_conformalMinkowski2Metric_apply
        ((hE2 y).mdifferentiableAt (by simp))]
      refine (NormedSpace.fromTangentSpace y).injective ?_
      rw [conformalMinkowski2Conn_apply (differentiableAt_const _), hE1f, hE2f, hV21f, hdE2]
      ext i; fin_cases i <;>
        simp [EuclideanSpace.basisFun_apply]
    have hf1 : HasFDerivAt
        (V22 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.basisFun (Fin 2) ℝ 0)) p0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.smul_const _
    have hf2 : HasFDerivAt
        (V21 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.basisFun (Fin 2) ℝ 1)) p0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.smul_const _
    have hd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent (T% V22) p0 :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hf1.differentiableAt
    have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent (T% V21) p0 :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hf2.differentiableAt
    rw [hbr, h22, h21,
      leviCivitaConnection_conformalMinkowski2Metric_apply hd1,
      leviCivitaConnection_conformalMinkowski2Metric_apply hd2,
      leviCivitaConnection_conformalMinkowski2Metric_apply ((hE2 p0).mdifferentiableAt (by simp))]
    refine (NormedSpace.fromTangentSpace p0).injective ?_
    rw [map_sub, map_sub,
      conformalMinkowski2Conn_apply hf1.differentiableAt,
      conformalMinkowski2Conn_apply hf2.differentiableAt,
      conformalMinkowski2Conn_apply (differentiableAt_const _),
      hf1.fderiv, hf2.fderiv, hdE2, hE1f, hE2f]
    ext i; fin_cases i <;>
      simp [p0, EuclideanSpace.proj, EuclideanSpace.basisFun_apply]
  let b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p0) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
      (NormedSpace.fromTangentSpace p0).symm.toLinearEquiv
  rw [conformalMinkowski2Metric.leviCivitaConnection.ricciTensor_eq_sum p0 b e2 e2,
    Fin.sum_univ_two]
  have hb0 : b 0 = e1 := rfl
  have hb1 : b 1 = e2 := rfl
  rw [hb0, hb1, hR12, ← hb0,
    conformalMinkowski2Metric.leviCivitaConnection.curvatureTensor_self p0 e2]
  simp

/-- **Necessity of the Ricci term in `[□_g, X] φ`**: on the curved $2$-dimensional Lorentzian
manifold `(EuclideanSpace ℝ (Fin 2), conformalMinkowski2Metric)` with `X = ∂_{x₁}` and
`φ(x) = x₁`, omitting the Ricci curvature term from `dalembertian_comm_ricci` yields a strict
inequality at `0`. -/
theorem dalembertian_comm_without_ricci_ne :
    let g := conformalMinkowski2Metric
    let p0 : EuclideanSpace ℝ (Fin 2) := 0
    let X : Π p : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
      fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℝ 1
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 1
    g.dalembertian (fun y ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ y (X y)) p0 -
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (g.dalembertian φ) p0 (X p0) ≠
      2 * LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p0)
          ((g.leviCivitaConnection X p0).toLinearMap.comp (g.hessianOp φ p0).toLinearMap) +
        g p0 (vecDalembertian g X p0) (lorentzGrad g φ p0) := by
  intro g p0 X φ heq
  have hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ φ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contMDiff
  have hX : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞ (T% X) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hcomm := dalembertian_comm_ricci g hφ hX p0
  let e2 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p0 :=
    EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hgrad : lorentzGrad g φ p0 = -e2 := by
    refine ((eq_lorentzGrad_iff g φ p0 (-e2)).2 fun v ↦ ?_).symm
    rw [conformalMinkowski2Metric_apply, mvfderiv_eq_fderiv, map_neg]
    have hp1 : HasFDerivAt φ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    rw [hp1.fderiv]
    have he2 : NormedSpace.fromTangentSpace p0 e2 = EuclideanSpace.basisFun (Fin 2) ℝ 1 := rfl
    rw [he2]
    simp [p0, EuclideanSpace.proj]
  have hric : g.leviCivitaConnection.ricciTensor p0 (X p0) (lorentzGrad g φ p0) = -1 := by
    have hX0 : X p0 = e2 := rfl
    rw [hgrad, hX0, map_neg, neg_inj]
    exact ricciTensor_conformalMinkowski2Metric_zero
  rw [heq, hric] at hcomm; linarith

end CurvedCounterexample

end PseudoRiemannian
