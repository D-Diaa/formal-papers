module

public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
public import Mathlib.LinearAlgebra.Orientation

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# General Bochner Divergence Identity and 2D Div–Curl–Gauss Identities

This file develops the general $n$-dimensional Bochner divergence identity for smooth vector
fields on manifolds equipped with a nondegenerate symmetric metric
`TauCeti.Manifold.ContMDiffNondegenerateMetric`, and specializes it to 2-dimensional Riemannian
(positive-definite) surfaces to obtain the pointwise and integrated 2D div–curl–Gauss identities
(including the dual 1-form formulation via musical sharp).

## Main declarations

- `Riemannian.bochner_divVec`: the general $n$-dimensional Bochner divergence identity
  `div(div(X) X - ∇_X X) = (div X)^2 - tr((∇X)^2) - Ric(X, X)`.
- `Riemannian.IsOrthonormalAt`, `Riemannian.gaussCurvature`,
  `Riemannian.ricciTensor_eq_gaussCurvature_mul`:
  pointwise Gauss curvature on positive-definite 2-manifolds, basis-independence, and the
  2D Ricci identity `Ric(u, v) = K g(u, v)`.
- `Riemannian.covDerivNormSq`, `Riemannian.surfaceCurl`: Hilbert–Schmidt norm squared of `∇X`
  and oriented 2D curl, with basis-independence proofs.
- `Riemannian.div_sq_add_surfaceCurl_sq`,
  `Riemannian.integral_div_sq_add_surfaceCurl_sq_of_hasCompactSupport`:
  pointwise and compact boundaryless integrated 2D Bochner / div–curl–Gauss identities.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold MeasureTheory
open scoped ContDiff Manifold Topology

noncomputable section

namespace Riemannian

local instance instContMDiffCovariantDerivativeSurfaceDivCurl
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    CovariantDerivative.ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-! ### 1. General $n$-Dimensional Bochner Divergence Identity -/

section BochnerND

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem divVec_sub (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {V W : Π x : M, TangentSpace I x} {x : M} (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) :
    TauCeti.Manifold.divVec cov (V - W) x =
      TauCeti.Manifold.divVec cov V x - TauCeti.Manifold.divVec cov W x := by
  rw [TauCeti.Manifold.divVec_def, TauCeti.Manifold.divVec_def, TauCeti.Manifold.divVec_def,
    cov.isCovariantDerivativeOnUniv.sub hV hW]
  simp only [ContinuousLinearMap.toLinearMap_sub, LinearMap.map_sub]

private theorem divVec_smul (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} {V : Π x : M, TangentSpace I x} {x : M}
    (hf : MDiffAt f x) (hV : MDiffAt (T% V) x) :
    TauCeti.Manifold.divVec cov (f • V) x =
      mvfderiv I f x (V x) + f x * TauCeti.Manifold.divVec cov V x := by
  rw [TauCeti.Manifold.divVec_def, TauCeti.Manifold.divVec_def,
    cov.isCovariantDerivativeOnUniv.leibniz hV hf]
  have hclm : ((f x • cov V x + (mvfderiv I f x).smulRight (V x)).toLinearMap) =
      f x • (cov V x).toLinearMap + (mvfderiv I f x).toLinearMap.smulRight (V x) := by
    ext u
    simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply]
  rw [hclm, map_add, map_smul, LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe,
    smul_eq_mul, add_comm]

private theorem contMDiff_leviCivitaConnection
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    {Z : Π x : M, TangentSpace I x} (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (g.leviCivitaConnection Z y)) := by
  rw [← contMDiffOn_univ]
  exact g.isLeviCivitaConnection_leviCivitaConnection.contMDiffOn le_rfl isOpen_univ
    hZ.contMDiffOn

private theorem hom_leviCivitaConnection_sub_swap [T2Space M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.hom g.leviCivitaConnection (g.leviCivitaConnection Z) x u v -
      g.leviCivitaConnection.hom g.leviCivitaConnection (g.leviCivitaConnection Z) x v u =
        g.leviCivitaConnection.curvatureTensor x u v (Z x) := by
  let cov := g.leviCivitaConnection
  have hP := contMDiff_leviCivitaConnection g hZ
  have hPd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (cov Z y)) x :=
    (hP x).mdifferentiableAt (by simp)
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hUd : MDiffAt (T% U) x := (hU x).mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% V) x := (hV x).mdifferentiableAt (by simp)
  have hUV := cov.hom_apply cov hPd hVd (U x)
  have hVU := cov.hom_apply cov hPd hUd (V x)
  have htor : cov V x (U x) - cov U x (V x) = VectorField.mlieBracket I U V x := by
    have h0 := (torsion_eq_zero_iff cov).1
      g.isLeviCivitaConnection_leviCivitaConnection.torsion hUd hVd
    rw [← h0]
  rw [cov.curvatureTensor_apply x hU hV hZ, curvatureOperator_apply, hUV, hVU, ← htor]
  simp only [map_sub]
  abel

/-- **General $n$-dimensional Bochner divergence identity**: for any smooth vector field `X` on a
smooth manifold with nondegenerate metric `g` and Levi-Civita connection `cov`,
`div(div(X) X - ∇_X X) = (div X)^2 - tr((∇X)^2) - Ric(X, X)`. -/
theorem bochner_divVec [T2Space M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    TauCeti.Manifold.divVec g.leviCivitaConnection
        (fun y ↦ TauCeti.Manifold.divVec g.leviCivitaConnection X y • X y -
          g.leviCivitaConnection X y (X y)) x =
      (TauCeti.Manifold.divVec g.leviCivitaConnection X x) ^ 2 -
        LinearMap.trace ℝ (TangentSpace I x)
          ((g.leviCivitaConnection X x).toLinearMap.comp
            (g.leviCivitaConnection X x).toLinearMap) -
        g.leviCivitaConnection.ricciTensor x (X x) (X x) := by
  let cov := g.leviCivitaConnection
  let A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y := cov X
  have hA := contMDiff_leviCivitaConnection g hX
  have hAd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)) x :=
    (hA x).mdifferentiableAt (by simp)
  have hXd : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hdivC : ContMDiff I 𝓘(ℝ) ∞ (TauCeti.Manifold.divVec cov X) :=
    g.contMDiff_divVec (n := ∞) le_rfl hX
  have hdivd : MDiffAt (TauCeti.Manifold.divVec cov X) x :=
    (hdivC x).mdifferentiableAt (by simp)
  have hAX : CMDiff ∞ (T% (fun y ↦ A y (X y))) := fun y ↦ (hA y).clm_bundle_apply (hX y)
  have hAXd : MDiffAt (T% (fun y ↦ A y (X y))) x := (hAX x).mdifferentiableAt (by simp)
  have hsmulXd : MDiffAt (T% (fun y ↦ TauCeti.Manifold.divVec cov X y • X y)) x :=
    ((hdivC.smul_section hX) x).mdifferentiableAt (by simp)
  have hsplit :
      TauCeti.Manifold.divVec cov
          (fun y ↦ TauCeti.Manifold.divVec cov X y • X y - A y (X y)) x =
        mvfderiv I (TauCeti.Manifold.divVec cov X) x (X x) +
          (TauCeti.Manifold.divVec cov X x) ^ 2 -
          TauCeti.Manifold.divVec cov (fun y ↦ A y (X y)) x := by
    have hfun : (fun y ↦ TauCeti.Manifold.divVec cov X y • X y - A y (X y)) =
        (fun y ↦ TauCeti.Manifold.divVec cov X y • X y) - fun y ↦ A y (X y) := rfl
    have hsmul_eq : (fun y ↦ TauCeti.Manifold.divVec cov X y • X y) =
        TauCeti.Manifold.divVec cov X • X := rfl
    rw [hfun, divVec_sub cov hsmulXd hAXd, hsmul_eq,
      divVec_smul cov (f := TauCeti.Manifold.divVec cov X) (V := X) hdivd hXd, sq]
  have htr1 : mvfderiv I (TauCeti.Manifold.divVec cov X) x (X x) =
      LinearMap.trace ℝ (TangentSpace I x) (cov.hom cov A x (X x)).toLinearMap := by
    have hdiv_eq : TauCeti.Manifold.divVec cov X =
        fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y).toLinearMap :=
      funext fun y ↦ TauCeti.Manifold.divVec_def cov X y
    rw [hdiv_eq, CovariantDerivative.mvfderiv_trace_eq_trace_hom cov hAd (X x)]
  let Lhom : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun v ↦ cov.hom cov A x v (X x)
      map_add' := fun u v ↦ by simp only [map_add, add_apply]
      map_smul' := fun r v ↦ by simp only [map_smul, smul_apply, RingHom.id_apply] }
  have hcovAX : (cov (fun y ↦ A y (X y)) x).toLinearMap =
      Lhom + (A x).toLinearMap.comp (A x).toLinearMap := by
    ext v
    simp only [ContinuousLinearMap.coe_coe, LinearMap.add_apply, LinearMap.comp_apply, Lhom,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact (sub_add_cancel (cov (fun y ↦ A y (X y)) x v) (A x (A x v))).symm.trans
      (congrArg (· + A x (A x v)) (cov.hom_apply cov hAd hXd v).symm)
  have htr2 : TauCeti.Manifold.divVec cov (fun y ↦ A y (X y)) x =
      LinearMap.trace ℝ (TangentSpace I x) Lhom +
        LinearMap.trace ℝ (TangentSpace I x) ((A x).toLinearMap.comp (A x).toLinearMap) := by
    rw [TauCeti.Manifold.divVec_def, hcovAX, map_add]
  have hdiff :
      LinearMap.trace ℝ (TangentSpace I x) (cov.hom cov A x (X x)).toLinearMap -
        LinearMap.trace ℝ (TangentSpace I x) Lhom =
        -cov.ricciTensor x (X x) (X x) := by
    rw [← map_sub, cov.ricciTensor_apply]
    have hlin : (cov.hom cov A x (X x)).toLinearMap - Lhom =
        -((cov.curvatureTensor x).flip (X x)).flip (X x) := by
      ext v
      simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe, Lhom, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.neg_apply, LinearMap.flip_apply]
      rw [hom_leviCivitaConnection_sub_swap g hX x (X x) v,
        cov.curvatureTensor_antisymm x (X x) v, LinearMap.neg_apply]
    rw [hlin, map_neg]
  rw [hsplit, htr1, htr2]
  linear_combination hdiff

end BochnerND

/-! ### 2. Positive-Definite 2-Manifolds: Orthonormal Frames, Gauss Curvature, and Curl -/

section Surface2D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A basis `b : Module.Basis (Fin 2) ℝ (TangentSpace I x)` is **`g`-orthonormal at `x`** if
`g x (b i) (b j) = δ_{ij}`. -/
def IsOrthonormalAt (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (b : Module.Basis (Fin 2) ℝ (TangentSpace I x)) : Prop :=
  ∀ i j : Fin 2, g x (b i) (b j) = if i = j then 1 else 0

omit [FiniteDimensional ℝ E] in
theorem isOrthonormalAt_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (b : Module.Basis (Fin 2) ℝ (TangentSpace I x)) :
    IsOrthonormalAt g x b ↔ ∀ i j : Fin 2, g x (b i) (b j) = if i = j then 1 else 0 := by
  rw [IsOrthonormalAt]

omit [FiniteDimensional ℝ E] in
@[simp, grind =] theorem isOrthonormalAt_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (b : Module.Basis (Fin 2) ℝ (TangentSpace I x)) :
    IsOrthonormalAt g x b ↔ ∀ i j : Fin 2, g x (b i) (b j) = if i = j then 1 else 0 := by
  rw [IsOrthonormalAt]

omit [FiniteDimensional ℝ E] in
private theorem isOrthonormalAt_00
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {x : M} {b : Module.Basis (Fin 2) ℝ (TangentSpace I x)}
    (hb : IsOrthonormalAt g x b) : g x (b 0) (b 0) = 1 :=
  (hb 0 0).trans (by simp only [↓reduceIte])

omit [FiniteDimensional ℝ E] in
private theorem isOrthonormalAt_11
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {x : M} {b : Module.Basis (Fin 2) ℝ (TangentSpace I x)}
    (hb : IsOrthonormalAt g x b) : g x (b 1) (b 1) = 1 :=
  (hb 1 1).trans (by simp only [↓reduceIte])

omit [FiniteDimensional ℝ E] in
private theorem isOrthonormalAt_01
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {x : M} {b : Module.Basis (Fin 2) ℝ (TangentSpace I x)}
    (hb : IsOrthonormalAt g x b) : g x (b 0) (b 1) = 0 :=
  (hb 0 1).trans (by simp only [Fin.reduceEq, ↓reduceIte])

omit [FiniteDimensional ℝ E] in
private theorem isOrthonormalAt_10
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {x : M} {b : Module.Basis (Fin 2) ℝ (TangentSpace I x)}
    (hb : IsOrthonormalAt g x b) : g x (b 1) (b 0) = 0 :=
  (hb 1 0).trans (by simp only [Fin.reduceEq, ↓reduceIte])

private theorem norm_sq_inv_sqrt {r : ℝ} (hr : 0 < r) :
    (Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹ * r) = 1 := by
  calc (Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹ * r)
      = (Real.sqrt r)⁻¹ ^ 2 * r := by ring
    _ = r⁻¹ * r := by rw [inv_pow, Real.sq_sqrt hr.le]
    _ = 1 := inv_mul_cancel₀ hr.ne'

/-- Existence of a `g`-orthonormal basis at `x` on any positive-definite 2-manifold. -/
theorem exists_isOrthonormalAt
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 2)
    (hpos : ∀ (x : M) (u : TangentSpace I x), u ≠ 0 → 0 < g x u u) (x : M) :
    ∃ b : Module.Basis (Fin 2) ℝ (TangentSpace I x), IsOrthonormalAt g x b := by
  let e : Module.Basis (Fin 2) ℝ (TangentSpace I x) :=
    Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hdim
  have hg0 : 0 < g x (e 0) (e 0) := hpos x (e 0) (e.ne_zero 0)
  let c₀ : ℝ := (Real.sqrt (g x (e 0) (e 0)))⁻¹
  let v₀ : TangentSpace I x := c₀ • e 0
  have hv00 : g x v₀ v₀ = 1 := by
    simp only [v₀, map_smul, smul_apply, smul_eq_mul, c₀]
    exact norm_sq_inv_sqrt hg0
  let α : ℝ := g x (e 1) v₀
  let u₁ : TangentSpace I x := e 1 - α • v₀
  have hu1_ne : u₁ ≠ 0 := by
    intro hu1
    have he1 : e 1 = (α * c₀) • e 0 := by
      have hsub := sub_eq_zero.mp hu1
      simpa only [v₀, smul_smul] using hsub
    have hcoord := congrArg (fun z ↦ e.repr z 1) he1
    simp only [Module.Basis.repr_self, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_zero, one_ne_zero] at hcoord
  have hg1 : 0 < g x u₁ u₁ := hpos x u₁ hu1_ne
  have hu10 : g x u₁ v₀ = 0 := by
    simp only [u₁, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hv00, mul_one, α,
      sub_self]
  let c₁ : ℝ := (Real.sqrt (g x u₁ u₁))⁻¹
  let v₁ : TangentSpace I x := c₁ • u₁
  have hv11 : g x v₁ v₁ = 1 := by
    simp only [v₁, map_smul, smul_apply, smul_eq_mul, c₁]
    exact norm_sq_inv_sqrt hg1
  have hv10 : g x v₁ v₀ = 0 := by
    simp only [v₁, map_smul, smul_apply, smul_eq_mul, hu10, mul_zero]
  have hv01 : g x v₀ v₁ = 0 := by rw [g.apply_comm x v₀ v₁, hv10]
  let v : Fin 2 → TangentSpace I x := ![v₀, v₁]
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    rw [Fin.sum_univ_two] at hf
    have h0 : f 0 = 0 := by
      have h := congrArg (fun z ↦ g x v₀ z) hf
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul, smul_eq_mul,
        hv00, hv01, mul_one, mul_zero, add_zero, map_zero] at h
      exact h
    have h1 : f 1 = 0 := by
      have h := congrArg (fun z ↦ g x v₁ z) hf
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul, smul_eq_mul,
        hv10, hv11, mul_zero, mul_one, zero_add, map_zero] at h
      exact h
    fin_cases i
    · exact h0
    · exact h1
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) :=
    (hv_li.span_eq_top_of_card_eq_finrank (by simp only [Fintype.card_fin]; exact hdim.symm)).ge
  refine ⟨Module.Basis.mk hv_li hv_span, fun i j ↦ ?_⟩
  rw [Module.Basis.coe_mk]
  fin_cases i <;> fin_cases j
  · exact hv00
  · exact hv01
  · exact hv10
  · exact hv11

/-- Existence of a positively oriented `g`-orthonormal basis at `x` on any oriented
positive-definite 2-manifold. -/
theorem exists_isOrthonormalAt_oriented
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 2)
    (hpos : ∀ (x : M) (u : TangentSpace I x), u ≠ 0 → 0 < g x u u)
    (x : M) (o : Orientation ℝ (TangentSpace I x) (Fin 2)) :
    ∃ b : Module.Basis (Fin 2) ℝ (TangentSpace I x),
      IsOrthonormalAt g x b ∧ b.orientation = o := by
  obtain ⟨b, hb⟩ := exists_isOrthonormalAt g hdim hpos x
  refine ⟨b.adjustToOrientation o, fun i j ↦ ?_, b.orientation_adjustToOrientation o⟩
  rcases b.adjustToOrientation_apply_eq_or_eq_neg o i with hi | hi <;>
    rcases b.adjustToOrientation_apply_eq_or_eq_neg o j with hj | hj
  · rw [hi, hj, hb i j]
  · rw [hi, hj]
    simp only [map_neg, hb i j]
    split_ifs with hij
    · subst hij
      exfalso
      have h2 : (2 : ℝ) • b i = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr (hi.symm.trans hj)
      exact b.ne_zero i ((smul_eq_zero.mp h2).resolve_left (by norm_num))
    · exact neg_zero
  · rw [hi, hj]
    simp only [map_neg, neg_apply, hb i j]
    split_ifs with hij
    · subst hij
      exfalso
      have h2 : (2 : ℝ) • b i = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr (hi.symm.trans hj).symm
      exact b.ne_zero i ((smul_eq_zero.mp h2).resolve_left (by norm_num))
    · exact neg_zero
  · rw [hi, hj]
    simp only [map_neg, neg_apply, neg_neg, hb i j]

omit [FiniteDimensional ℝ E] in
private theorem expand_isOrthonormalAt
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {x : M} {b : Module.Basis (Fin 2) ℝ (TangentSpace I x)}
    (hb : IsOrthonormalAt g x b) (v : TangentSpace I x) :
    v = g x (b 0) v • b 0 + g x (b 1) v • b 1 := by
  have hspan : ∀ w : TangentSpace I x,
      g x (b 0) w = 0 → g x (b 1) w = 0 → w = 0 := by
    intro w hw0 hw1
    refine (g.nondegenerate x).1 w fun z ↦ ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [← b.sum_repr z, Fin.sum_univ_two, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      g.apply_comm x w (b 0), g.apply_comm x w (b 1), hw0, hw1, mul_zero, mul_zero, add_zero]
  refine sub_eq_zero.mp (hspan _ ?_ ?_)
  · simp only [map_sub, map_add, map_smul, smul_eq_mul,
      isOrthonormalAt_00 hb, isOrthonormalAt_01 hb, mul_one, mul_zero, add_zero, sub_self]
  · simp only [map_sub, map_add, map_smul, smul_eq_mul,
      isOrthonormalAt_10 hb, isOrthonormalAt_11 hb, mul_zero, mul_one, zero_add, sub_self]

omit [FiniteDimensional ℝ E] in
private theorem metric_comp_self_eq_of_isOrthonormalAt
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {x : M} {b : Module.Basis (Fin 2) ℝ (TangentSpace I x)}
    (hb : IsOrthonormalAt g x b) (u v : TangentSpace I x) :
    g x u v = g x (b 0) u * g x (b 0) v + g x (b 1) u * g x (b 1) v := by
  have hu := expand_isOrthonormalAt hb u
  have hv := expand_isOrthonormalAt hb v
  conv_lhs => rw [hu, hv]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    isOrthonormalAt_00 hb, isOrthonormalAt_11 hb, isOrthonormalAt_01 hb, isOrthonormalAt_10 hb]
  ring

private theorem orthog_cols_of_rows {a b c d : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) (hcd : c ^ 2 + d ^ 2 = 1) (habcd : a * c + b * d = 0) :
    a ^ 2 + c ^ 2 = 1 ∧ b ^ 2 + d ^ 2 = 1 ∧ a * b + c * d = 0 := by
  have hsum : (a ^ 2 + c ^ 2 - 1) ^ 2 + 2 * (a * b + c * d) ^ 2 + (b ^ 2 + d ^ 2 - 1) ^ 2 =
      0 := by
    calc (a ^ 2 + c ^ 2 - 1) ^ 2 + 2 * (a * b + c * d) ^ 2 + (b ^ 2 + d ^ 2 - 1) ^ 2
        = (a ^ 2 + b ^ 2 - 1) ^ 2 + 2 * (a * c + b * d) ^ 2 + (c ^ 2 + d ^ 2 - 1) ^ 2 := by ring
      _ = 0 := by rw [hab, habcd, hcd]; norm_num
  have h1 : 0 ≤ (a ^ 2 + c ^ 2 - 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 * (a * b + c * d) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have h3 : 0 ≤ (b ^ 2 + d ^ 2 - 1) ^ 2 := sq_nonneg _
  have h1' : (a ^ 2 + c ^ 2 - 1) ^ 2 = 0 := by linarith
  have h2' : 2 * (a * b + c * d) ^ 2 = 0 := by linarith
  have h3' : (b ^ 2 + d ^ 2 - 1) ^ 2 = 0 := by linarith
  refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1'), sub_eq_zero.mp (sq_eq_zero_iff.mp h3'), ?_⟩
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h2').resolve_left (by norm_num))

private theorem eq_one_of_sq_eq_one_of_pos {x : ℝ} (hsq : x ^ 2 = 1) (hpos : 0 < x) : x = 1 := by
  rcases sq_eq_one_iff.mp hsq with rfl | rfl
  · rfl
  · linarith

omit [FiniteDimensional ℝ E] in
private theorem orthonormal_change_relations
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {x : M} {b₁ b₂ : Module.Basis (Fin 2) ℝ (TangentSpace I x)}
    (hb₁ : IsOrthonormalAt g x b₁) (hb₂ : IsOrthonormalAt g x b₂) :
    let a := g x (b₁ 0) (b₂ 0)
    let b := g x (b₁ 1) (b₂ 0)
    let c := g x (b₁ 0) (b₂ 1)
    let d := g x (b₁ 1) (b₂ 1)
    b₂ 0 = a • b₁ 0 + b • b₁ 1 ∧
      b₂ 1 = c • b₁ 0 + d • b₁ 1 ∧
      a ^ 2 + b ^ 2 = 1 ∧ c ^ 2 + d ^ 2 = 1 ∧ a * c + b * d = 0 ∧
      a ^ 2 + c ^ 2 = 1 ∧ b ^ 2 + d ^ 2 = 1 ∧ a * b + c * d = 0 ∧
      (a * d - b * c) ^ 2 = 1 ∧ b₁.det b₂ = a * d - b * c := by
  intro a b c d
  have hb20 : b₂ 0 = a • b₁ 0 + b • b₁ 1 := expand_isOrthonormalAt hb₁ (b₂ 0)
  have hb21 : b₂ 1 = c • b₁ 0 + d • b₁ 1 := expand_isOrthonormalAt hb₁ (b₂ 1)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have h := isOrthonormalAt_00 hb₂
    rw [hb20] at h
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      isOrthonormalAt_00 hb₁, isOrthonormalAt_01 hb₁, isOrthonormalAt_10 hb₁,
      isOrthonormalAt_11 hb₁] at h
    linarith [sq a, sq b]
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    have h := isOrthonormalAt_11 hb₂
    rw [hb21] at h
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      isOrthonormalAt_00 hb₁, isOrthonormalAt_01 hb₁, isOrthonormalAt_10 hb₁,
      isOrthonormalAt_11 hb₁] at h
    linarith [sq c, sq d]
  have habcd : a * c + b * d = 0 := by
    have h := isOrthonormalAt_01 hb₂
    rw [hb20, hb21] at h
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      isOrthonormalAt_00 hb₁, isOrthonormalAt_01 hb₁, isOrthonormalAt_10 hb₁,
      isOrthonormalAt_11 hb₁] at h
    linarith
  have hdet_sq : (a * d - b * c) ^ 2 = 1 := by
    calc (a * d - b * c) ^ 2
        = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * c + b * d) ^ 2 := by ring
      _ = 1 * 1 - 0 ^ 2 := by rw [hab, hcd, habcd]
      _ = 1 := by norm_num
  have hcol : a ^ 2 + c ^ 2 = 1 ∧ b ^ 2 + d ^ 2 = 1 ∧ a * b + c * d = 0 :=
    orthog_cols_of_rows hab hcd habcd
  have hdet : b₁.det b₂ = a * d - b * c := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two,
      Module.Basis.toMatrix_apply, Module.Basis.toMatrix_apply,
      Module.Basis.toMatrix_apply, Module.Basis.toMatrix_apply]
    have hc00 : b₁.repr (b₂ 0) 0 = a := by
      rw [hb20]
      simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul,
        mul_one, mul_zero, add_zero]
    have hc10 : b₁.repr (b₂ 0) 1 = b := by
      rw [hb20]
      simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul,
        mul_zero, mul_one, zero_add]
    have hc01 : b₁.repr (b₂ 1) 0 = c := by
      rw [hb21]
      simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul,
        mul_one, mul_zero, add_zero]
    have hc11 : b₁.repr (b₂ 1) 1 = d := by
      rw [hb21]
      simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul,
        mul_zero, mul_one, zero_add]
    rw [hc00, hc10, hc01, hc11]
    ring
  exact ⟨hb20, hb21, hab, hcd, habcd, hcol.1, hcol.2.1, hcol.2.2, hdet_sq, hdet⟩

/-- **Pointwise Gauss curvature** `K(x)` of a 2-dimensional Riemannian metric `g`, defined as the
sectional curvature `K(b 0, b 1)` in an orthonormal basis `b` at `x`. -/
def gaussCurvature [T2Space M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) : ℝ :=
  by
    classical
    exact if h : ∃ b : Module.Basis (Fin 2) ℝ (TangentSpace I x), IsOrthonormalAt g x b then
      g.sectionalCurvature g.leviCivitaConnection x (h.choose 0) (h.choose 1)
    else 0

theorem gaussCurvature_def [T2Space M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) :
    gaussCurvature g x =
      by
        classical
        exact if h : ∃ b : Module.Basis (Fin 2) ℝ (TangentSpace I x), IsOrthonormalAt g x b then
          g.sectionalCurvature g.leviCivitaConnection x (h.choose 0) (h.choose 1)
        else 0 := by
  rw [gaussCurvature]

/-- **Basis-independence of Gauss curvature**: for any `g`-orthonormal basis `b` at `x`,
`gaussCurvature g x = g.sectionalCurvature g.leviCivitaConnection x (b 0) (b 1)`. -/
theorem gaussCurvature_eq_sectionalCurvature [T2Space M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    {x : M} {b : Module.Basis (Fin 2) ℝ (TangentSpace I x)}
    (hb : IsOrthonormalAt g x b) :
    gaussCurvature g x =
      g.sectionalCurvature g.leviCivitaConnection x (b 0) (b 1) := by
  classical
  have hex : ∃ b' : Module.Basis (Fin 2) ℝ (TangentSpace I x), IsOrthonormalAt g x b' := ⟨b, hb⟩
  rw [gaussCurvature_def, dite_eq_left hex]
  set b₁ := hex.choose
  have hb₁ : IsOrthonormalAt g x b₁ := hex.choose_spec
  obtain ⟨hb20, hb21, -, -, -, -, -, -, hdet_sq, -⟩ := orthonormal_change_relations hb₁ hb
  set p := g x (b₁ 0) (b 0)
  set q := g x (b₁ 1) (b 0)
  set r := g x (b₁ 0) (b 1)
  set s := g x (b₁ 1) (b 1)
  let cov := g.leviCivitaConnection
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  have hdisc1 : g.planeDisc x (b₁ 0) (b₁ 1) = 1 := by
    rw [g.planeDisc_def, isOrthonormalAt_00 hb₁, isOrthonormalAt_11 hb₁, isOrthonormalAt_01 hb₁]
    norm_num
  have hdisc2 : g.planeDisc x (b 0) (b 1) = 1 := by
    rw [hb20, hb21, g.planeDisc_linear_comb, hdet_sq, hdisc1, mul_one]
  rw [g.sectionalCurvature_def, g.sectionalCurvature_def, hdisc1, hdisc2, div_one, div_one]
  have hR_pair : cov.curvatureTensor x (b 0) (b 1) =
      (p * s - q * r) • cov.curvatureTensor x (b₁ 0) (b₁ 1) := by
    ext w
    rw [hb20, hb21]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      cov.curvatureTensor_self, smul_zero, add_zero, zero_add,
      cov.curvatureTensor_antisymm x (b₁ 1) (b₁ 0), LinearMap.neg_apply, smul_neg]
    module
  have hg_self (w : TangentSpace I x) :
      g x (cov.curvatureTensor x (b₁ 0) (b₁ 1) w) w = 0 := by
    have hskew := hcov.apply_curvatureTensor_eq_neg x (b₁ 0) (b₁ 1) w w
    rw [g.apply_comm x w] at hskew
    linarith
  have hg_swap : g x (cov.curvatureTensor x (b₁ 0) (b₁ 1) (b₁ 0)) (b₁ 1) =
      -g x (cov.curvatureTensor x (b₁ 0) (b₁ 1) (b₁ 1)) (b₁ 0) := by
    rw [hcov.apply_curvatureTensor_eq_neg x (b₁ 0) (b₁ 1) (b₁ 0) (b₁ 1),
      g.apply_comm x (b₁ 0)]
  rw [hR_pair, LinearMap.smul_apply, map_smul, smul_apply, smul_eq_mul, hb20, hb21]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hg_self, mul_zero,
    add_zero, zero_add, hg_swap]
  set K₀ := g x (cov.curvatureTensor x (b₁ 0) (b₁ 1) (b₁ 1)) (b₁ 0)
  calc K₀ = 1 * K₀ := (one_mul K₀).symm
    _ = (p * s - q * r) ^ 2 * K₀ := by rw [hdet_sq]
    _ = (p * s - q * r) * (p * (s * K₀) + q * (r * -K₀)) := by ring

/-- **2D Ricci curvature formula**: on a positive-definite 2-manifold,
`Ric(u, v) = K(x) g(u, v)` for all tangent vectors `u, v`. -/
theorem ricciTensor_eq_gaussCurvature_mul [T2Space M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 2)
    (hpos : ∀ (x : M) (u : TangentSpace I x), u ≠ 0 → 0 < g x u u)
    (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u v = gaussCurvature g x * g x u v := by
  obtain ⟨b, hb⟩ := exists_isOrthonormalAt g hdim hpos x
  have hK : gaussCurvature g x =
      g x (g.leviCivitaConnection.curvatureTensor x (b 0) (b 1) (b 1)) (b 0) := by
    rw [gaussCurvature_eq_sectionalCurvature g hb, g.sectionalCurvature_def, g.planeDisc_def,
      isOrthonormalAt_00 hb, isOrthonormalAt_11 hb, isOrthonormalAt_01 hb]
    norm_num
  have hu : u = g x (b 0) u • b 0 + g x (b 1) u • b 1 := expand_isOrthonormalAt hb u
  have hv : v = g x (b 0) v • b 0 + g x (b 1) v • b 1 := expand_isOrthonormalAt hb v
  let cov := g.leviCivitaConnection
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  have hR00 (w : TangentSpace I x) : cov.curvatureTensor x w w = 0 :=
    cov.curvatureTensor_self x w
  have hg_self (a c w : TangentSpace I x) : g x (cov.curvatureTensor x a c w) w = 0 := by
    have hskew := hcov.apply_curvatureTensor_eq_neg x a c w w
    rw [g.apply_comm x w] at hskew
    linarith
  have hg_1001 : g x (cov.curvatureTensor x (b 1) (b 0) (b 0)) (b 1) =
      g x (cov.curvatureTensor x (b 0) (b 1) (b 1)) (b 0) := by
    rw [cov.curvatureTensor_antisymm x (b 1) (b 0), LinearMap.neg_apply, map_neg, neg_apply,
      hcov.apply_curvatureTensor_eq_neg x (b 0) (b 1) (b 0) (b 1), neg_neg, g.apply_comm x (b 0)]
  have hric_sum (w z : TangentSpace I x) :
      cov.ricciTensor x w z =
        g x (cov.curvatureTensor x (b 0) w z) (b 0) +
          g x (cov.curvatureTensor x (b 1) w z) (b 1) := by
    rw [g.ricciTensor_eq_sum_pseudoOrthonormal cov x b (fun _ ↦ 1) (fun _ ↦ one_pow 2) hb,
      Fin.sum_univ_two, one_mul, one_mul]
  have hRic00 : cov.ricciTensor x (b 0) (b 0) = gaussCurvature g x := by
    rw [hric_sum, hR00]
    simp only [LinearMap.zero_apply, map_zero, zero_apply, zero_add, hg_1001]
    exact hK.symm
  have hRic11 : cov.ricciTensor x (b 1) (b 1) = gaussCurvature g x := by
    rw [hric_sum, hR00]
    simp only [LinearMap.zero_apply, map_zero, zero_apply, add_zero]
    exact hK.symm
  have hRic01 : cov.ricciTensor x (b 0) (b 1) = 0 := by
    rw [hric_sum, hR00]
    simp only [LinearMap.zero_apply, map_zero, zero_apply, hg_self, add_zero]
  have hRic10 : cov.ricciTensor x (b 1) (b 0) = 0 := by
    rw [hric_sum, hR00]
    simp only [LinearMap.zero_apply, map_zero, zero_apply, hg_self, add_zero]
  have hg_uv : g x u v = g x (b 0) u * g x (b 0) v + g x (b 1) u * g x (b 1) v :=
    metric_comp_self_eq_of_isOrthonormalAt hb u v
  change cov.ricciTensor x u v = gaussCurvature g x * g x u v
  conv_lhs => rw [hu, hv]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hRic00, hRic11, hRic01, hRic10]
  rw [hg_uv]
  ring

private theorem sum_sq_orthonormal_pair {p q r s x y : ℝ}
    (hp : p ^ 2 + r ^ 2 = 1) (hq : q ^ 2 + s ^ 2 = 1) (hpq : p * q + r * s = 0) :
    (p * x + q * y) ^ 2 + (r * x + s * y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc (p * x + q * y) ^ 2 + (r * x + s * y) ^ 2
      = (p ^ 2 + r ^ 2) * x ^ 2 + 2 * (p * q + r * s) * x * y + (q ^ 2 + s ^ 2) * y ^ 2 := by
        ring
    _ = 1 * x ^ 2 + 2 * 0 * x * y + 1 * y ^ 2 := by rw [hp, hpq, hq]
    _ = x ^ 2 + y ^ 2 := by ring

/-- **Pointwise Hilbert–Schmidt norm squared** `|∇X|^2` of the covariant derivative `∇X` on a
2-dimensional Riemannian manifold. -/
def covDerivNormSq (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  by
    classical
    exact if h : ∃ b : Module.Basis (Fin 2) ℝ (TangentSpace I x), IsOrthonormalAt g x b then
      ∑ i : Fin 2, ∑ j : Fin 2,
        (g x (g.leviCivitaConnection X x (h.choose i)) (h.choose j)) ^ 2
    else 0

theorem covDerivNormSq_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π x : M, TangentSpace I x) (x : M) :
    covDerivNormSq g X x =
      by
        classical
        exact if h : ∃ b : Module.Basis (Fin 2) ℝ (TangentSpace I x), IsOrthonormalAt g x b then
          ∑ i : Fin 2, ∑ j : Fin 2,
            (g x (g.leviCivitaConnection X x (h.choose i)) (h.choose j)) ^ 2
        else 0 := by
  rw [covDerivNormSq]

/-- **Basis-independence of `covDerivNormSq`**: for every `g`-orthonormal basis `b` at `x`,
`covDerivNormSq g X x = ∑ i, ∑ j, (g x (∇_{b i} X) (b j))^2`. -/
theorem covDerivNormSq_eq_sum
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π x : M, TangentSpace I x) {x : M}
    {b : Module.Basis (Fin 2) ℝ (TangentSpace I x)} (hb : IsOrthonormalAt g x b) :
    covDerivNormSq g X x =
      ∑ i : Fin 2, ∑ j : Fin 2, (g x (g.leviCivitaConnection X x (b i)) (b j)) ^ 2 := by
  classical
  have hex : ∃ b' : Module.Basis (Fin 2) ℝ (TangentSpace I x), IsOrthonormalAt g x b' := ⟨b, hb⟩
  rw [covDerivNormSq_def, dite_eq_left hex]
  set b₁ := hex.choose
  have hb₁ : IsOrthonormalAt g x b₁ := hex.choose_spec
  obtain ⟨hb20, hb21, -, -, -, hac, hbd, hab_cd, -, -⟩ :=
    orthonormal_change_relations hb₁ hb
  set p := g x (b₁ 0) (b 0)
  set q := g x (b₁ 1) (b 0)
  set r := g x (b₁ 0) (b 1)
  set s := g x (b₁ 1) (b 1)
  let T : TangentSpace I x → TangentSpace I x → ℝ :=
    fun u v ↦ g x (g.leviCivitaConnection X x u) v
  have hrow (w : TangentSpace I x) :
      T (b 0) w ^ 2 + T (b 1) w ^ 2 = T (b₁ 0) w ^ 2 + T (b₁ 1) w ^ 2 := by
    have h0 : T (b 0) w = p * T (b₁ 0) w + q * T (b₁ 1) w := by
      simp only [T, hb20, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    have h1 : T (b 1) w = r * T (b₁ 0) w + s * T (b₁ 1) w := by
      simp only [T, hb21, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [h0, h1]
    exact sum_sq_orthonormal_pair hac hbd hab_cd
  have hcol (u : TangentSpace I x) :
      T u (b 0) ^ 2 + T u (b 1) ^ 2 = T u (b₁ 0) ^ 2 + T u (b₁ 1) ^ 2 := by
    have h0 : T u (b 0) = p * T u (b₁ 0) + q * T u (b₁ 1) := by
      simp only [T, hb20, map_add, map_smul, smul_eq_mul]
    have h1 : T u (b 1) = r * T u (b₁ 0) + s * T u (b₁ 1) := by
      simp only [T, hb21, map_add, map_smul, smul_eq_mul]
    rw [h0, h1]
    exact sum_sq_orthonormal_pair hac hbd hab_cd
  simp only [Fin.sum_univ_two]
  change (T (b₁ 0) (b₁ 0) ^ 2 + T (b₁ 0) (b₁ 1) ^ 2) +
      (T (b₁ 1) (b₁ 0) ^ 2 + T (b₁ 1) (b₁ 1) ^ 2) =
    (T (b 0) (b 0) ^ 2 + T (b 0) (b 1) ^ 2) +
      (T (b 1) (b 0) ^ 2 + T (b 1) (b 1) ^ 2)
  rw [hcol (b 0), hcol (b 1)]
  calc (T (b₁ 0) (b₁ 0) ^ 2 + T (b₁ 0) (b₁ 1) ^ 2) +
        (T (b₁ 1) (b₁ 0) ^ 2 + T (b₁ 1) (b₁ 1) ^ 2)
      = (T (b₁ 0) (b₁ 0) ^ 2 + T (b₁ 1) (b₁ 0) ^ 2) +
          (T (b₁ 0) (b₁ 1) ^ 2 + T (b₁ 1) (b₁ 1) ^ 2) := by ring
    _ = (T (b 0) (b₁ 0) ^ 2 + T (b 1) (b₁ 0) ^ 2) +
          (T (b 0) (b₁ 1) ^ 2 + T (b 1) (b₁ 1) ^ 2) := by rw [← hrow (b₁ 0), ← hrow (b₁ 1)]
    _ = (T (b 0) (b₁ 0) ^ 2 + T (b 0) (b₁ 1) ^ 2) +
          (T (b 1) (b₁ 0) ^ 2 + T (b 1) (b₁ 1) ^ 2) := by ring

theorem covDerivNormSq_nonneg
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π x : M, TangentSpace I x) (x : M) : 0 ≤ covDerivNormSq g X x := by
  classical
  rw [covDerivNormSq_def]
  split_ifs with hex
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  · exact le_rfl

/-- **Oriented 2D curl** `curl X = g(∇_{e_0} X, e_1) - g(∇_{e_1} X, e_0)` in a positively oriented
`g`-orthonormal basis `(e_0, e_1)` at `x`. -/
def surfaceCurl (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    {x : M} (o : Orientation ℝ (TangentSpace I x) (Fin 2))
    (X : Π y : M, TangentSpace I y) : ℝ :=
  by
    classical
    exact if h : ∃ b : Module.Basis (Fin 2) ℝ (TangentSpace I x),
        IsOrthonormalAt g x b ∧ b.orientation = o then
      g x (g.leviCivitaConnection X x (h.choose 0)) (h.choose 1) -
        g x (g.leviCivitaConnection X x (h.choose 1)) (h.choose 0)
    else 0

theorem surfaceCurl_def (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    {x : M} (o : Orientation ℝ (TangentSpace I x) (Fin 2))
    (X : Π y : M, TangentSpace I y) :
    surfaceCurl g o X =
      by
        classical
        exact if h : ∃ b : Module.Basis (Fin 2) ℝ (TangentSpace I x),
            IsOrthonormalAt g x b ∧ b.orientation = o then
          g x (g.leviCivitaConnection X x (h.choose 0)) (h.choose 1) -
            g x (g.leviCivitaConnection X x (h.choose 1)) (h.choose 0)
        else 0 := by
  rw [surfaceCurl]

/-- **Oriented basis-independence of `surfaceCurl`**: for any positively oriented `g`-orthonormal
basis `b` (`b.orientation = o`), `surfaceCurl g o X =
  g x (∇_{b 0} X) (b 1) - g x (∇_{b 1} X) (b 0)`. -/
theorem surfaceCurl_eq_of_isOrthonormalAt
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    {x : M} {o : Orientation ℝ (TangentSpace I x) (Fin 2)}
    (X : Π y : M, TangentSpace I y)
    {b : Module.Basis (Fin 2) ℝ (TangentSpace I x)}
    (hb : IsOrthonormalAt g x b) (ho : b.orientation = o) :
    surfaceCurl g o X =
      g x (g.leviCivitaConnection X x (b 0)) (b 1) -
        g x (g.leviCivitaConnection X x (b 1)) (b 0) := by
  classical
  have hex : ∃ b' : Module.Basis (Fin 2) ℝ (TangentSpace I x),
      IsOrthonormalAt g x b' ∧ b'.orientation = o := ⟨b, hb, ho⟩
  rw [surfaceCurl_def, dite_eq_left hex]
  set b₁ := hex.choose
  obtain ⟨hb₁, ho₁⟩ := hex.choose_spec
  obtain ⟨hb20, hb21, -, -, -, -, -, -, hdet_sq, hdet⟩ := orthonormal_change_relations hb₁ hb
  have hdet_pos : 0 < b₁.det b :=
    (Module.Basis.orientation_eq_iff_det_pos b₁ b).1 (ho₁.trans ho.symm)
  set p := g x (b₁ 0) (b 0)
  set q := g x (b₁ 1) (b 0)
  set r := g x (b₁ 0) (b 1)
  set s := g x (b₁ 1) (b 1)
  have hdet_pos' : 0 < p * s - q * r := by
    rw [← hdet]
    exact hdet_pos
  have hdet_one : p * s - q * r = 1 := eq_one_of_sq_eq_one_of_pos hdet_sq hdet_pos'
  let T : TangentSpace I x → TangentSpace I x → ℝ :=
    fun u v ↦ g x (g.leviCivitaConnection X x u) v
  have h01 : T (b 0) (b 1) =
      p * r * T (b₁ 0) (b₁ 0) + p * s * T (b₁ 0) (b₁ 1) +
        q * r * T (b₁ 1) (b₁ 0) + q * s * T (b₁ 1) (b₁ 1) := by
    simp only [T, hb20, hb21, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  have h10 : T (b 1) (b 0) =
      r * p * T (b₁ 0) (b₁ 0) + r * q * T (b₁ 0) (b₁ 1) +
        s * p * T (b₁ 1) (b₁ 0) + s * q * T (b₁ 1) (b₁ 1) := by
    simp only [T, hb20, hb21, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  change T (b₁ 0) (b₁ 1) - T (b₁ 1) (b₁ 0) = T (b 0) (b 1) - T (b 1) (b 0)
  rw [h01, h10]
  calc T (b₁ 0) (b₁ 1) - T (b₁ 1) (b₁ 0)
      = 1 * (T (b₁ 0) (b₁ 1) - T (b₁ 1) (b₁ 0)) := (one_mul _).symm
    _ = (p * s - q * r) * (T (b₁ 0) (b₁ 1) - T (b₁ 1) (b₁ 0)) := by rw [hdet_one]
    _ = (p * r * T (b₁ 0) (b₁ 0) + p * s * T (b₁ 0) (b₁ 1) +
          q * r * T (b₁ 1) (b₁ 0) + q * s * T (b₁ 1) (b₁ 1)) -
        (r * p * T (b₁ 0) (b₁ 0) + r * q * T (b₁ 0) (b₁ 1) +
          s * p * T (b₁ 1) (b₁ 0) + s * q * T (b₁ 1) (b₁ 1)) := by ring

/-- Reversing the orientation negates `surfaceCurl`. -/
theorem surfaceCurl_neg_orientation
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 2)
    (hpos : ∀ (x : M) (u : TangentSpace I x), u ≠ 0 → 0 < g x u u)
    {x : M} (o : Orientation ℝ (TangentSpace I x) (Fin 2))
    (X : Π y : M, TangentSpace I y) :
    surfaceCurl g (-o) X = -surfaceCurl g o X := by
  obtain ⟨b, hb, ho⟩ := exists_isOrthonormalAt_oriented g hdim hpos x o
  let w : Fin 2 → Units ℝ := Function.update 1 1 (-1)
  let b' := b.unitsSMul w
  have hb'0 : b' 0 = b 0 := by
    simp only [b', w, Module.Basis.unitsSMul_apply, Function.update_apply, Fin.reduceEq,
      ↓reduceIte, Pi.one_apply, one_smul]
  have hb'1 : b' 1 = -b 1 := by
    simp only [b', w, Module.Basis.unitsSMul_apply, Function.update_self, Units.smul_def,
      Units.val_neg, Units.val_one, neg_one_smul]
  have hb' : IsOrthonormalAt g x b' := by
    intro i j
    fin_cases i <;> fin_cases j
    · change g x (b' 0) (b' 0) = 1
      rw [hb'0, isOrthonormalAt_00 hb]
    · change g x (b' 0) (b' 1) = 0
      rw [hb'0, hb'1, map_neg, isOrthonormalAt_01 hb, neg_zero]
    · change g x (b' 1) (b' 0) = 0
      rw [hb'0, hb'1, map_neg, neg_apply, isOrthonormalAt_10 hb, neg_zero]
    · change g x (b' 1) (b' 1) = 1
      rw [hb'1]
      simp only [map_neg, neg_apply, neg_neg, isOrthonormalAt_11 hb]
  have ho' : b'.orientation = -o := by
    rw [← ho]
    simp only [b', w, Module.Basis.orientation_neg_single]
  rw [surfaceCurl_eq_of_isOrthonormalAt g X hb' ho',
    surfaceCurl_eq_of_isOrthonormalAt g X hb ho, hb'0, hb'1]
  simp only [map_neg, neg_apply]
  ring

/-! ### 3. Pointwise and Integrated 2D Div–Curl–Gauss Identities -/

private theorem div_sq_add_surfaceCurl_sq_eq_covDerivNormSq_add_trace_sq
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 2)
    (hpos : ∀ (x : M) (u : TangentSpace I x), u ≠ 0 → 0 < g x u u)
    {x : M} (o : Orientation ℝ (TangentSpace I x) (Fin 2))
    (X : Π y : M, TangentSpace I y) :
    (TauCeti.Manifold.divVec g.leviCivitaConnection X x) ^ 2 +
        (surfaceCurl g o X) ^ 2 =
      covDerivNormSq g X x +
        ((TauCeti.Manifold.divVec g.leviCivitaConnection X x) ^ 2 -
          LinearMap.trace ℝ (TangentSpace I x)
            ((g.leviCivitaConnection X x).toLinearMap.comp
              (g.leviCivitaConnection X x).toLinearMap)) := by
  obtain ⟨b, hb, ho⟩ := exists_isOrthonormalAt_oriented g hdim hpos x o
  let cov := g.leviCivitaConnection
  have hdiv : TauCeti.Manifold.divVec cov X x =
      g x (cov X x (b 0)) (b 0) + g x (cov X x (b 1)) (b 1) := by
    rw [TauCeti.Manifold.divVec_eq_sum_pseudoOrthonormal cov g X x b (fun _ ↦ 1)
      (fun _ ↦ one_pow 2) hb, Fin.sum_univ_two, one_mul, one_mul]
  have htr2 : LinearMap.trace ℝ (TangentSpace I x)
      ((cov X x).toLinearMap.comp (cov X x).toLinearMap) =
      g x (cov X x (b 0)) (b 0) ^ 2 +
        2 * (g x (cov X x (b 0)) (b 1) * g x (cov X x (b 1)) (b 0)) +
        g x (cov X x (b 1)) (b 1) ^ 2 := by
    rw [← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
      LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x) _ b
        (fun _ ↦ 1) (fun _ ↦ one_pow 2) hb,
      Fin.sum_univ_two]
    simp only [one_mul, LinearMap.BilinForm.compLeft_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.toBilinForm_apply]
    rw [expand_isOrthonormalAt hb (cov X x (b 0)), expand_isOrthonormalAt hb (cov X x (b 1))]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      isOrthonormalAt_00 hb, isOrthonormalAt_11 hb, isOrthonormalAt_01 hb, isOrthonormalAt_10 hb]
    rw [g.apply_comm x (b 0) (cov X x (b 0)), g.apply_comm x (b 1) (cov X x (b 0)),
      g.apply_comm x (b 0) (cov X x (b 1)), g.apply_comm x (b 1) (cov X x (b 1))]
    ring
  rw [covDerivNormSq_eq_sum g X hb, surfaceCurl_eq_of_isOrthonormalAt g X hb ho,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hdiv, htr2]
  ring

/-- **Pointwise 2D div–curl–Gauss identity**: on any oriented positive-definite 2-manifold,
`(div X)^2 + (curl X)^2 = |∇X|^2 + K g(X, X) + div(div(X) X - ∇_X X)`. -/
theorem div_sq_add_surfaceCurl_sq [T2Space M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 2)
    (hpos : ∀ (x : M) (u : TangentSpace I x), u ≠ 0 → 0 < g x u u)
    {x : M} (o : Orientation ℝ (TangentSpace I x) (Fin 2))
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) :
    (TauCeti.Manifold.divVec g.leviCivitaConnection X x) ^ 2 +
        (surfaceCurl g o X) ^ 2 =
      covDerivNormSq g X x + gaussCurvature g x * g x (X x) (X x) +
        TauCeti.Manifold.divVec g.leviCivitaConnection
          (fun y ↦ TauCeti.Manifold.divVec g.leviCivitaConnection X y • X y -
            g.leviCivitaConnection X y (X y)) x := by
  have halg := div_sq_add_surfaceCurl_sq_eq_covDerivNormSq_add_trace_sq g hdim hpos o X
  have hboch := bochner_divVec g hX x
  have hric := ricciTensor_eq_gaussCurvature_mul g hdim hpos x (X x) (X x)
  linear_combination halg - hboch + hric

private theorem continuousOn_finset_sum' {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (U : Set X)
    (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuousOn_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousOn_finset_prod' {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (U : Set X)
    (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuousOn_const
  | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousOn_chartGramMatrix_adjugate
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun x ↦ (g.chartGramMatrix α x).adjugate i j)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  have hexp : (fun x ↦ (g.chartGramMatrix α x).adjugate i j) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ k, ((g.chartGramMatrix α x).updateRow j (Pi.single i 1)) (σ k) k := by
    funext x
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul]
  rw [hexp]
  refine continuousOn_finset_sum' _ _ _ fun σ _ ↦
    continuousOn_const.mul (continuousOn_finset_prod' _ _ _ fun k _ ↦ ?_)
  by_cases hrow : σ k = j
  · simp only [Matrix.updateRow_apply, hrow, ↓reduceIte]
    exact continuousOn_const
  · simp only [Matrix.updateRow_apply, hrow, ↓reduceIte]
    exact (g.contMDiffOn_chartGramMatrix_entry α (σ k) k).continuousOn

private theorem continuousOn_metricTrace
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (α : M) (B : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (hB : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun x ↦ B x (Riemannian.Tensor.chartLocalFrame (I := I) α i x)
        (Riemannian.Tensor.chartLocalFrame (I := I) α j x))
        (trivializationAt E (TangentSpace I) α).baseSet) :
    ContinuousOn (fun x ↦ (g x).toBilinForm.metricTrace (g.nondegenerate x) (B x))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  have hform : ∀ x ∈ (trivializationAt E (TangentSpace I) α).baseSet,
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (B x) =
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          (g.chartGramMatrix α x).det⁻¹ * (g.chartGramMatrix α x).adjugate j i *
            B x (Riemannian.Tensor.chartLocalFrame (I := I) α i x)
              (Riemannian.Tensor.chartLocalFrame (I := I) α j x) := by
    intro x hx
    let bx := (trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hx
    have hbx : ∀ k, bx k = Riemannian.Tensor.chartLocalFrame (I := I) α k x := fun k ↦
      (Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source α
        (TangentBundle.trivializationAt_baseSet (I := I) α ▸ hx) k).symm
    let G := g.chartGramMatrix α x
    let d : Fin (Module.finrank ℝ E) → TangentSpace I x :=
      fun i ↦ ∑ j, (G.det⁻¹ * G.adjugate j i) • bx j
    have hd : ∀ k i, (g x).toBilinForm (bx k) (d i) = if k = i then 1 else 0 := by
      intro k i
      simp only [ContinuousLinearMap.toBilinForm_apply, d, map_sum, map_smul, smul_eq_mul, hbx]
      have hsum : (∑ j, G.det⁻¹ * G.adjugate j i *
          g x (Riemannian.Tensor.chartLocalFrame (I := I) α k x)
            (Riemannian.Tensor.chartLocalFrame (I := I) α j x)) =
          G.det⁻¹ * (G * G.adjugate) k i := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [G]
        rw [g.chartGramMatrix_apply]
        ring
      rw [hsum, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        inv_mul_cancel_left₀ (g.chartGramMatrix_det_ne_zero α hx)]
    rw [LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm x) (g.nondegenerate x)
      (B x) bx d hd]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [d, map_sum, map_smul, smul_eq_mul, hbx]
    rfl
  refine (continuousOn_finset_sum' _ _ _ fun i _ ↦
    continuousOn_finset_sum' _ _ _ fun j _ ↦ ?_).congr hform
  exact (((g.contMDiffOn_chartGramMatrix_det α).continuousOn.inv₀
    (fun x hx ↦ g.chartGramMatrix_det_ne_zero α hx)).mul
    (continuousOn_chartGramMatrix_adjugate g α j i)).mul (hB i j)

private theorem continuous_metricTrace
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (B : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (hB : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun x ↦ B x (Riemannian.Tensor.chartLocalFrame (I := I) α i x)
        (Riemannian.Tensor.chartLocalFrame (I := I) α j x))
        (trivializationAt E (TangentSpace I) α).baseSet) :
    Continuous (fun x ↦ (g x).toBilinForm.metricTrace (g.nondegenerate x) (B x)) := by
  rw [continuous_iff_continuousAt]
  intro α
  exact (continuousOn_metricTrace g α B (hB α)).continuousAt
    ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α))

private def covNormSqBilin
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π x : M, TangentSpace I x) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ g x (g.leviCivitaConnection X x u) (g.leviCivitaConnection X x v))
    (fun u₁ u₂ v ↦ by simp only [map_add, add_apply])
    (fun c u v ↦ by simp only [map_smul, smul_apply])
    (fun u v₁ v₂ ↦ by simp only [map_add])
    (fun c u v ↦ by simp only [map_smul])

private theorem continuous_covDerivNormSq
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 2)
    (hpos : ∀ (x : M) (u : TangentSpace I x), u ≠ 0 → 0 < g x u u)
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) :
    Continuous (covDerivNormSq g X) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) le_rfl
  have heq : covDerivNormSq g X =
      fun x ↦ (g x).toBilinForm.metricTrace (g.nondegenerate x) (covNormSqBilin g X x) := by
    funext x
    obtain ⟨b, hb⟩ := exists_isOrthonormalAt g hdim hpos x
    rw [covDerivNormSq_eq_sum g X hb,
      LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x) _ b
        (fun _ ↦ 1) (fun _ ↦ one_pow 2) hb]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [one_mul, covNormSqBilin, LinearMap.mk₂_apply, Fin.sum_univ_two]
    rw [metric_comp_self_eq_of_isOrthonormalAt hb
      (g.leviCivitaConnection X x (b i)) (g.leviCivitaConnection X x (b i)),
      g.apply_comm x (b 0) _, g.apply_comm x (b 1) _]
    simp only [sq]
  rw [heq]
  refine continuous_metricTrace g (covNormSqBilin g X) fun α i j x hx ↦ ?_
  have hU := (trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx
  have hi :=
    (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := (∞ : ℕ∞ω)) α i).contMDiffAt hU
  have hj :=
    (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := (∞ : ℕ∞ω)) α j).contMDiffAt hU
  have hcovX := contMDiff_leviCivitaConnection g hX x
  have h1 := hcovX.clm_bundle_apply hi
  have h2 := hcovX.clm_bundle_apply hj
  have h := ((g.contMDiff x).clm_bundle_apply h1).clm_bundle_apply h2
  have hc : ContinuousWithinAt
      (fun y ↦ g y
        (g.leviCivitaConnection X y (Riemannian.Tensor.chartLocalFrame (I := I) α i y))
        (g.leviCivitaConnection X y (Riemannian.Tensor.chartLocalFrame (I := I) α j y)))
      (trivializationAt E (TangentSpace I) α).baseSet x :=
    (contMDiffAt_totalSpace_iff.1 h).2.continuousAt.continuousWithinAt
  simpa only [covNormSqBilin, LinearMap.mk₂_apply] using hc

private theorem continuous_gaussCurvature [T2Space M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 2)
    (hpos : ∀ (x : M) (u : TangentSpace I x), u ≠ 0 → 0 < g x u u) :
    Continuous (gaussCurvature g) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) le_rfl
  have heq : gaussCurvature g =
      fun x ↦ (1 / 2 : ℝ) *
        (g x).toBilinForm.metricTrace (g.nondegenerate x)
          (g.leviCivitaConnection.ricciTensor x) := by
    funext x
    obtain ⟨b, hb⟩ := exists_isOrthonormalAt g hdim hpos x
    have hsc := g.scalarCurvature_eq_sum_pseudoOrthonormal g.leviCivitaConnection x b
      (fun _ ↦ 1) (fun _ ↦ one_pow 2) hb
    rw [g.scalarCurvature_def, Fin.sum_univ_two, one_mul, one_mul,
      ricciTensor_eq_gaussCurvature_mul g hdim hpos x (b 0) (b 0),
      ricciTensor_eq_gaussCurvature_mul g hdim hpos x (b 1) (b 1),
      isOrthonormalAt_00 hb, isOrthonormalAt_11 hb] at hsc
    linarith
  rw [heq]
  refine continuous_const.mul
    (continuous_metricTrace g g.leviCivitaConnection.ricciTensor fun α i j ↦ ?_)
  rw [TangentBundle.trivializationAt_baseSet (I := I) α]
  exact (g.leviCivitaConnection.contMDiffOn_ricciTensor_chartLocalFrame α i j).continuousOn

private theorem leviCivitaConnection_eq_zero_of_notMem_tsupport
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X))
    {y : M} (hy : y ∉ tsupport (α := E) X) :
    g.leviCivitaConnection X y = 0 := by
  classical
  have hX0 : X y = 0 := image_eq_zero_of_notMem_tsupport (α := E) hy
  let U := (tsupport (α := E) X)ᶜ
  have hU : IsOpen U := (isClosed_tsupport (α := E) X).isOpen_compl
  let f : M → ℝ := fun z ↦ if z ∈ U then 0 else 1
  have hfX : f • X = X := by
    funext z
    by_cases hz : z ∈ U
    · have hXz : X z = 0 := image_eq_zero_of_notMem_tsupport (α := E) hz
      simp only [Pi.smul_apply', f, hz, ↓reduceIte, zero_smul, hXz]
    · simp only [Pi.smul_apply', f, hz, ↓reduceIte, one_smul]
  have hf0 : f =ᶠ[𝓝 y] (0 : M → ℝ) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hy) fun z hz ↦ by
      simp only [f, hz, ↓reduceIte, Pi.zero_apply]
  have hfd : MDiffAt f y :=
    (mdifferentiableAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hf0
  have hXd : MDiffAt (T% X) y := (hX y).mdifferentiableAt (by simp)
  rw [← hfX]
  have hleib := g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hXd hfd
  have hyU : y ∈ U := hy
  have hfy : f y = 0 := by simp only [f, hyU, ↓reduceIte]
  simp only [hleib, hfy, zero_smul, hX0, ContinuousLinearMap.smulRight_zero, add_zero]

private theorem covDerivNormSq_eq_zero_of_cov_eq_zero
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π y : M, TangentSpace I y) {y : M}
    (hy : g.leviCivitaConnection X y = 0) :
    covDerivNormSq g X y = 0 := by
  classical
  rw [covDerivNormSq_def]
  split_ifs with h
  · simp only [hy, zero_apply, map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
  · rfl

/-- **Integrated 2D Bochner / div–curl–Gauss identity** for compactly supported smooth vector
fields on a boundaryless oriented 2-manifold:
`∫ (|∇X|^2 + K g(X, X)) dV = ∫ ((div X)^2 + (curl X)^2) dV`. -/
theorem integral_div_sq_add_surfaceCurl_sq_of_hasCompactSupport
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 2)
    (hpos : ∀ (x : M) (u : TangentSpace I x), u ≠ 0 → 0 < g x u u)
    (o : Π x : M, Orientation ℝ (TangentSpace I x) (Fin 2))
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X))
    (hc : HasCompactSupport (β := E) X) :
    ∫ x, (covDerivNormSq g X x + gaussCurvature g x * g x (X x) (X x)) ∂g.volume =
      ∫ x, ((TauCeti.Manifold.divVec g.leviCivitaConnection X x) ^ 2 +
        (surfaceCurl g (o x) X) ^ 2) ∂g.volume := by
  let cov := g.leviCivitaConnection
  let W : Π y : M, TangentSpace I y := fun y ↦ TauCeti.Manifold.divVec cov X y • X y - cov X y (X y)
  have hdivC : ContMDiff I 𝓘(ℝ) ∞ (TauCeti.Manifold.divVec cov X) :=
    g.contMDiff_divVec (n := ∞) le_rfl hX
  have hcovX : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (cov X y)) :=
    contMDiff_leviCivitaConnection g hX
  have hW : CMDiff ∞ (T% W) := fun y ↦
    ((hdivC.smul_section hX) y).sub_section ((hcovX y).clm_bundle_apply (hX y))
  have hWc : HasCompactSupport (β := E) W := by
    refine hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun y hy ↦ ?_)
      (isClosed_tsupport (α := E) X))
    by_contra hnot
    have hX0 : X y = 0 := image_eq_zero_of_notMem_tsupport (α := E) hnot
    apply hy
    dsimp [W]
    rw [hX0, smul_zero, map_zero, sub_zero]
    rfl
  have hpt : ∀ x, (covDerivNormSq g X x + gaussCurvature g x * g x (X x) (X x)) +
      TauCeti.Manifold.divVec cov W x =
      (TauCeti.Manifold.divVec cov X x) ^ 2 + (surfaceCurl g (o x) X) ^ 2 := fun x ↦
    (div_sq_add_surfaceCurl_sq g hdim hpos (o x) hX).symm
  have hintW : Integrable (TauCeti.Manifold.divVec cov W) g.volume :=
    g.integrable_divVec (hW.of_le (WithTop.coe_le_coe.mpr le_top)) hWc
  have hgXX : Continuous (fun x ↦ g x (X x) (X x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (contMDiffAt_totalSpace_iff.1 (((g.contMDiff x).clm_bundle_apply (hX x)).clm_bundle_apply
      (hX x))).2.continuousAt
  have hcont : Continuous
      (fun x ↦ covDerivNormSq g X x + gaussCurvature g x * g x (X x) (X x)) :=
    (continuous_covDerivNormSq g hdim hpos hX).add
      ((continuous_gaussCurvature g hdim hpos).mul hgXX)
  have hsupp : HasCompactSupport
      (fun x ↦ covDerivNormSq g X x + gaussCurvature g x * g x (X x) (X x)) := by
    refine hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun y hy ↦ ?_)
      (isClosed_tsupport (α := E) X))
    by_contra hnot
    have hX0 : X y = 0 := image_eq_zero_of_notMem_tsupport (α := E) hnot
    have hcov0 : g.leviCivitaConnection X y = 0 :=
      leviCivitaConnection_eq_zero_of_notMem_tsupport g hX hnot
    have hnorm0 : covDerivNormSq g X y = 0 :=
      covDerivNormSq_eq_zero_of_cov_eq_zero g X hcov0
    apply hy
    dsimp only
    rw [hnorm0, hX0, map_zero, mul_zero, add_zero]
  have hint_lhs : Integrable
      (fun x ↦ covDerivNormSq g X x + gaussCurvature g x * g x (X x) (X x)) g.volume :=
    hcont.integrable_of_hasCompactSupport hsupp
  have hsum :
      ∫ x, ((covDerivNormSq g X x + gaussCurvature g x * g x (X x) (X x)) +
        TauCeti.Manifold.divVec cov W x) ∂g.volume =
      ∫ x, (covDerivNormSq g X x + gaussCurvature g x * g x (X x) (X x)) ∂g.volume +
        ∫ x, TauCeti.Manifold.divVec cov W x ∂g.volume :=
    MeasureTheory.integral_add hint_lhs hintW
  have hzero : ∫ x, TauCeti.Manifold.divVec cov W x ∂g.volume = 0 :=
    g.integral_divVec_eq_zero (hW.of_le (WithTop.coe_le_coe.mpr le_top)) hWc
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)] at hsum
  rw [hzero, add_zero] at hsum
  exact hsum.symm

end Surface2D

end Riemannian

end
