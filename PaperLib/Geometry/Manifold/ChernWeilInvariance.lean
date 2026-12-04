/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.ChernWeilPontryagin
import PaperLib.Geometry.Manifold.ChernWeilCartan
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Chern–Weil Closedness, Transgression, and Connection-Independence

This module proves the core theorems of Chern–Weil theory for power-sum curvature forms on the
tangent bundle of a Hausdorff smooth manifold `M` modeled on a finite-dimensional real normed space
`E`: closedness of every power-sum form `tr(Ω^r)`, an explicit global smooth `(2r - 1)`-form
transgressing between two smooth tangent connections via exact Lagrange polynomial quadrature, and
connection-independence of the power-sum Chern–Weil de Rham cohomology classes.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ChernWeil.chernWeilPowerClass`: the de Rham cohomology class of `tr(Ω^r)`.
* `ChernWeil.affineConnection`: the smooth affine homotopy `(1 - t) • D₀ + t • D₁` between two
  smooth tangent connections.
* `ChernWeil.chernWeilTransgressionForm`: explicit global smooth `(2r - 1)`-form transgressing
  between `tr(Ω₁^r)` and `tr(Ω₀^r)` via exact Lagrange polynomial quadrature on `[0, 1]`.

## Main results

* `ChernWeil.chernWeilPowerForm_mem_closedForms`: every power-sum Chern–Weil form is closed.
* `ChernWeil.mextDerivₗ_chernWeilTransgressionForm`: explicit transgression identity
  `d T_r(D₀, D₁) = tr(Ω₁^r) - tr(Ω₀^r)` for `r ≥ 1`.
* `ChernWeil.chernWeilPowerForm_sub_mem_exactForms`: `tr(Ω₁^r) - tr(Ω₀^r)` is exact for all `r`.
* `ChernWeil.chernWeilPowerClass_eq`: connection-independence of `chernWeilPowerClass D r`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace ChernWeil

/-! ### Conjugation, chart Cartan equation, and closedness of power-sum forms -/

section PowerClosedAndTransgression

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private def endMul (V : Type*) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] :
    (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f ↦ LinearMap.toContinuousLinearMap
        { toFun := fun g ↦ f * g
          map_add' := fun _ _ ↦ mul_add f _ _
          map_smul' := fun c _ ↦ mul_smul_comm c f _ }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [add_mul]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp }

private theorem endMul_continuous (V : Type*) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] :
    Continuous (Function.uncurry fun f g : V →L[ℝ] V ↦ endMul V f g) := by
  let b := Module.finBasis ℝ (V →L[ℝ] V)
  have hfun : (Function.uncurry fun f g : V →L[ℝ] V ↦ endMul V f g) =
      fun p : (V →L[ℝ] V) × (V →L[ℝ] V) ↦
        ∑ i, ∑ j, (b.coord i p.1 * b.coord j p.2) • endMul V (b i) (b j) := by
    funext p
    change endMul V p.1 p.2 = _
    conv_lhs => rw [← b.sum_repr p.1, ← b.sum_repr p.2]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Basis.coord_apply, mul_comm]
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → (V →L[ℝ] V) × (V →L[ℝ] V) → (V →L[ℝ] V)),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun p ↦ ∑ i ∈ s, f i p) := by
    intro ι s f hf
    classical
    induction s using Finset.induction with
    | empty =>
      simpa using
        (continuous_const : Continuous (fun _ : (V →L[ℝ] V) × (V →L[ℝ] V) ↦ (0 : V →L[ℝ] V)))
    | insert a s ha ih =>
      have hfn : (fun p ↦ ∑ i ∈ insert a s, f i p) = fun p ↦ f a p + ∑ i ∈ s, f i p :=
        funext fun p ↦ Finset.sum_insert ha
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  rw [hfun]
  refine hsum Finset.univ _ fun i _ ↦ hsum Finset.univ _ fun j _ ↦ ?_
  have hi : Continuous (fun p : (V →L[ℝ] V) × (V →L[ℝ] V) ↦ b.coord i p.1) :=
    (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp continuous_fst
  have hj : Continuous (fun p : (V →L[ℝ] V) × (V →L[ℝ] V) ↦ b.coord j p.2) :=
    (LinearMap.continuous_of_finiteDimensional (b.coord j)).comp continuous_snd
  exact (hi.mul hj).smul continuous_const

private def endWedge {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    {k l : ℕ} (φ : V [⋀^Fin k]→L[ℝ] (V →L[ℝ] V)) (ψ : V [⋀^Fin l]→L[ℝ] (V →L[ℝ] V)) :
    V [⋀^Fin (k + l)]→L[ℝ] (V →L[ℝ] V) :=
  ContinuousAlternatingMap.pairedWedge (endMul V) (endMul_continuous V) φ ψ

private def conjEnd {F₁ F₂ : Type*} [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
    [IsTopologicalAddGroup F₁] [ContinuousSMul ℝ F₁]
    [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
    [IsTopologicalAddGroup F₂] [ContinuousSMul ℝ F₂] [T2Space F₂] [FiniteDimensional ℝ F₂]
    (e : F₁ ≃L[ℝ] F₂) : (F₂ →L[ℝ] F₂) →L[ℝ] (F₁ →L[ℝ] F₁) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦ e.symm.toContinuousLinearMap.comp (T.comp e.toContinuousLinearMap)
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp }

private def conjAlt {F₁ F₂ : Type*} [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
    [IsTopologicalAddGroup F₁] [ContinuousSMul ℝ F₁]
    [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
    [IsTopologicalAddGroup F₂] [ContinuousSMul ℝ F₂] [T2Space F₂] [FiniteDimensional ℝ F₂]
    {k : ℕ} (e : F₁ ≃L[ℝ] F₂) (φ : F₂ [⋀^Fin k]→L[ℝ] (F₂ →L[ℝ] F₂)) :
    F₁ [⋀^Fin k]→L[ℝ] (F₁ →L[ℝ] F₁) :=
  (conjEnd e).compContinuousAlternatingMap (φ.compContinuousLinearMap e.toContinuousLinearMap)

private theorem conjAlt_apply {F₁ F₂ : Type*} [AddCommGroup F₁] [Module ℝ F₁]
    [TopologicalSpace F₁] [IsTopologicalAddGroup F₁] [ContinuousSMul ℝ F₁]
    [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
    [IsTopologicalAddGroup F₂] [ContinuousSMul ℝ F₂] [T2Space F₂] [FiniteDimensional ℝ F₂]
    {k : ℕ} (e : F₁ ≃L[ℝ] F₂) (φ : F₂ [⋀^Fin k]→L[ℝ] (F₂ →L[ℝ] F₂)) (v : Fin k → F₁) :
    conjAlt e φ v =
      e.symm.toContinuousLinearMap.comp ((φ (e ∘ v)).comp e.toContinuousLinearMap) := rfl

omit [FiniteDimensional ℝ E] in
private theorem conjAlt_endWedge {F₂ : Type*} [AddCommGroup F₂] [Module ℝ F₂]
    [TopologicalSpace F₂] [IsTopologicalAddGroup F₂] [ContinuousSMul ℝ F₂] [T2Space F₂]
    [FiniteDimensional ℝ F₂] {k l : ℕ} (e : E ≃L[ℝ] F₂)
    (φ : F₂ [⋀^Fin k]→L[ℝ] (F₂ →L[ℝ] F₂)) (ψ : F₂ [⋀^Fin l]→L[ℝ] (F₂ →L[ℝ] F₂)) :
    conjAlt e (endWedge φ ψ) = (conjAlt e φ).wedgeMul (conjAlt e ψ) := by
  refine ContinuousAlternatingMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [conjAlt_apply, ContinuousAlternatingMap.wedgeMul_def, endWedge,
    ContinuousAlternatingMap.pairedWedge_apply, ContinuousAlternatingMap.pairedWedge_apply]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearEquiv.coe_coe, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul]
  congr 1
  simp [endMul, conjAlt_apply]; rfl

private theorem conjAlt_wedgeMulPow {F₂ : Type*} [AddCommGroup F₂] [Module ℝ F₂]
    [TopologicalSpace F₂] [IsTopologicalAddGroup F₂] [ContinuousSMul ℝ F₂] [T2Space F₂]
    [FiniteDimensional ℝ F₂] (e : E ≃L[ℝ] F₂)
    (Ω : F₂ [⋀^Fin 2]→L[ℝ] (F₂ →L[ℝ] F₂)) (r : ℕ) :
    conjAlt e (wedgeMulPow Ω r) = algWedgePow (conjAlt e Ω) r := by
  rw [algWedgePow_eq_wedgeMulPow]
  refine ContinuousAlternatingMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [conjAlt_apply, wedgeMulPow_apply_eq_sum, wedgeMulPow_apply_eq_sum]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearEquiv.coe_coe, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  have hcomp : ∀ (k : ℕ) (u : Fin (2 * k) → E) (w' : E),
      e.symm (compEndList Ω k (e ∘ u) (e w')) = compEndList (conjAlt e Ω) k u w' := by
    intro k
    induction k with
    | zero => intro u w'; simp [compEndList_zero]
    | succ k ih =>
      intro u w'
      rw [compEndList_succ, compEndList_succ]
      change e.symm (compEndList Ω k (e ∘ fun i ↦ u (Fin.castAdd 2 i))
        (Ω ![e (u ⟨2 * k, by omega⟩), e (u ⟨2 * k + 1, by omega⟩)] (e w'))) =
        compEndList (conjAlt e Ω) k (fun i ↦ u (Fin.castAdd 2 i))
          (conjAlt e Ω ![u ⟨2 * k, by omega⟩, u ⟨2 * k + 1, by omega⟩] w')
      have harg : Ω ![e (u ⟨2 * k, by omega⟩), e (u ⟨2 * k + 1, by omega⟩)] (e w') =
          e (conjAlt e Ω ![u ⟨2 * k, by omega⟩, u ⟨2 * k + 1, by omega⟩] w') := by
        rw [conjAlt_apply]
        have hv : (e ∘ ![u ⟨2 * k, by omega⟩, u ⟨2 * k + 1, by omega⟩]) =
            ![e (u ⟨2 * k, by omega⟩), e (u ⟨2 * k + 1, by omega⟩)] := by
          ext i; fin_cases i <;> rfl
        simp [hv]
      rw [harg, ih]
  have hperm : (e ∘ v) ∘ σ = e ∘ (v ∘ σ) := rfl
  rw [hperm, hcomp]

private theorem clmTrace_conjAlt {F₂ : Type*} [AddCommGroup F₂] [Module ℝ F₂]
    [TopologicalSpace F₂] [IsTopologicalAddGroup F₂] [ContinuousSMul ℝ F₂] [T2Space F₂]
    [FiniteDimensional ℝ F₂] {k : ℕ} (e : E ≃L[ℝ] F₂)
    (φ : F₂ [⋀^Fin k]→L[ℝ] (F₂ →L[ℝ] F₂)) (v : Fin k → E) :
    clmTrace E (conjAlt e φ v) = clmTrace F₂ (φ (e ∘ v)) := by
  rw [clmTrace_apply, clmTrace_apply, conjAlt_apply]
  change LinearMap.trace ℝ E
    (e.symm.toLinearEquiv.toLinearMap.comp
      ((φ (e ∘ v)).toLinearMap.comp e.toLinearEquiv.toLinearMap)) = _
  simpa [LinearEquiv.conj_apply, LinearMap.comp_assoc] using
    LinearMap.trace_conj' (φ (e ∘ v)).toLinearMap e.symm.toLinearEquiv

private def toOneFormCLM : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] (E →L[ℝ] E)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E (E →L[ℝ] E) (0 : Fin 1) T.flip
      map_add' := fun _ _ ↦ ContinuousAlternatingMap.ext fun _ ↦
        ContinuousLinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ContinuousAlternatingMap.ext fun _ ↦
        ContinuousLinearMap.ext fun _ ↦ rfl }

private def chartConnForm (D : SmoothTangentConnection I M) (x₀ : M) :
    E → E [⋀^Fin 1]→L[ℝ] (E →L[ℝ] E) :=
  fun z ↦ toOneFormCLM (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
    (D.conn.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
    ((extChartAt I x₀).symm z))

private def chartCurvForm (D : SmoothTangentConnection I M) (x₀ : M) :
    E → E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E) :=
  fun z ↦ extDerivWithin (chartConnForm D x₀) (range I) z +
    (chartConnForm D x₀ z).wedgeMul (chartConnForm D x₀ z)

private theorem contMDiffOn_christoffelMap_smooth (D : SmoothTangentConnection I M) (x₀ : M) :
    CMDiff[(trivializationAt E (TangentSpace I) x₀).baseSet] ∞
      (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
        (D.conn.isCovariantDerivativeOn (s :=
          (trivializationAt E (TangentSpace I) x₀).baseSet))) := by
  have : D.conn.ContMDiffCovariantDerivative ∞ := D.smooth
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : IsManifold I (∞ + 1 + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffCovariantDerivativeOn E ∞ D.conn.toFun
      (trivializationAt E (TangentSpace I) x₀).baseSet :=
    D.conn.contMDiffCovariantDerivativeOn_of_isOpen
      (trivializationAt E (TangentSpace I) x₀).open_baseSet
  exact TauCeti.Manifold.contMDiffOn_christoffelMap (Module.finBasis ℝ E)
    (D.conn.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x₀).baseSet))

private theorem contDiffWithinAt_chartConnForm (D : SmoothTangentConnection I M) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    ContDiffWithinAt ℝ ∞ (chartConnForm D x₀) (range I) z := by
  have hx : (extChartAt I x₀).symm z ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
      (extChartAt I x₀).map_target hz
  have hΓ_at := (contMDiffOn_christoffelMap_smooth D x₀ _ hx).contMDiffAt
    ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hx)
  have hcomp := (hΓ_at.comp_contMDiffWithinAt z
    (contMDiffWithinAt_extChartAt_symm_range x₀ hz)).contDiffWithinAt
  exact toOneFormCLM.contDiff.contDiffAt.comp_contDiffWithinAt z hcomp

private theorem chartCurvForm_eq_conjAlt (D : SmoothTangentConnection I M) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    let x := (extChartAt I x₀).symm z
    let hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
        (extChartAt I x₀).map_target hz
    have : T2Space (TangentSpace I x) := FiberBundle.t2Space E (TangentSpace I) x
    have : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    chartCurvForm D x₀ z =
      conjAlt ((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x hx).symm
        (curvTwoFormAt D x) := by
  intro x hx _ _
  have : D.conn.ContMDiffCovariantDerivative ∞ := D.smooth
  let e := trivializationAt E (TangentSpace I) x₀
  let b := Module.finBasis ℝ E
  let Γ := TauCeti.Manifold.christoffelMap b (D.conn.isCovariantDerivativeOn (s := e.baseSet))
  have hxs : x ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have hsu : UniqueDiffWithinAt ℝ (range I) z :=
    I.uniqueDiffOn z (extChartAt_target_subset_range x₀ hz)
  have hη_d := (contDiffWithinAt_chartConnForm D x₀ hz).differentiableWithinAt (by simp)
  have hΓ_s := (contMDiffOn_christoffelMap_smooth D x₀ x hx).contMDiffAt
    (e.open_baseSet.mem_nhds hx)
  have hfderiv (a : E) :
      fderivWithin ℝ (Γ ∘ (extChartAt I x₀).symm) (range I) z a = mvfderiv I Γ x (e.symm x a) := by
    have hcomp := mvfderiv_comp_mfderivWithin_of_eq (hΓ_s.mdifferentiableAt (by simp))
      (mdifferentiableWithinAt_extChartAt_symm hz) hsu.uniqueMDiffWithinAt
      (rfl : (extChartAt I x₀).symm z = x)
    have hsrc : x ∈ (chartAt H x₀).source := by simpa only [extChartAt_source] using hxs
    have hmf : mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z = e.symmL ℝ x := by
      rw [TangentBundle.symmL_trivializationAt hsrc, (extChartAt I x₀).right_inv hz]
    have hfd : fderivWithin ℝ (Γ ∘ (extChartAt I x₀).symm) (range I) z a =
        mvfderivWithin 𝓘(ℝ, E) (Γ ∘ (extChartAt I x₀).symm) (range I) z a := by
      rw [mvfderivWithin, mfderivWithin_eq_fderivWithin]; rfl
    have hcomp_a := congrArg (fun f : TangentSpace 𝓘(ℝ, E) z →L[ℝ] (E →L[ℝ] E →L[ℝ] E) ↦ f a) hcomp
    rw [hfd, hcomp_a]
    change mvfderiv I Γ x ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z) a) =
      mvfderiv I Γ x (e.symm x a)
    rw [hmf]
    change mvfderiv I Γ x ((e.symmL ℝ x) a) = mvfderiv I Γ x (e.symm x a)
    rw [e.symmL_apply hx]
  refine ContinuousAlternatingMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]; set a := v 0; set c := v 1
  have hdη : extDerivWithin (chartConnForm D x₀) (range I) z ![a, c] w =
      mvfderiv I Γ x (e.symm x a) w c - mvfderiv I Γ x (e.symm x c) w a := by
    rw [extDerivWithin_apply hη_d hsu ![a, c], Fin.sum_univ_two]
    have hrm0 : Fin.removeNth 0 ![a, c] = ![c] := by ext i; fin_cases i; rfl
    have hrm1 : Fin.removeNth 1 ![a, c] = ![a] := by ext i; fin_cases i; rfl
    simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, hrm0, Fin.val_one, pow_one,
      neg_smul, Matrix.cons_val_one, Matrix.cons_val_fin_one, hrm1, ← sub_eq_add_neg]
    have heval (u d : E) :
        fderivWithin ℝ (fun y ↦ chartConnForm D x₀ y ![u]) (range I) z d w =
          mvfderiv I Γ x (e.symm x d) w u := by
      let ev := (ContinuousAlternatingMap.apply ℝ E (E →L[ℝ] E) ![u]).comp toOneFormCLM
      have hfd1 : HasFDerivWithinAt (Γ ∘ (extChartAt I x₀).symm)
          (fderivWithin ℝ (Γ ∘ (extChartAt I x₀).symm) (range I) z) (range I) z :=
        ((hΓ_s.comp_contMDiffWithinAt z
          (contMDiffWithinAt_extChartAt_symm_range x₀ hz)).contDiffWithinAt.differentiableWithinAt
            (by simp)).hasFDerivWithinAt
      change fderivWithin ℝ (ev ∘ (Γ ∘ (extChartAt I x₀).symm)) (range I) z d w = _
      rw [(ev.hasFDerivAt.comp_hasFDerivWithinAt z hfd1).fderivWithin hsu,
        ContinuousLinearMap.comp_apply, hfderiv d]; rfl
    rw [sub_apply, heval c a, heval a c]
  have hwedge : ((chartConnForm D x₀ z).wedgeMul (chartConnForm D x₀ z)) ![a, c] w =
      Γ x (Γ x w c) a - Γ x (Γ x w a) c := by
    rw [ContinuousAlternatingMap.wedgeMul_def, ContinuousAlternatingMap.pairedWedge_apply_one_one]
    rfl
  have hcurv := D.conn.curvatureTensor_symm_trivializationAt b x₀ hxs a c w
  have hconj : conjAlt (e.continuousLinearEquivAt ℝ x hx).symm (curvTwoFormAt D x) ![a, c] w =
      e.continuousLinearMapAt ℝ x (D.conn.curvatureTensor x (e.symm x a) (e.symm x c) (e.symm x w))
        := by
    rw [conjAlt_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hvec : ((e.continuousLinearEquivAt ℝ x hx).symm ∘ ![a, c]) =
      ![e.symm x a, e.symm x c] := by
      ext i; fin_cases i <;> exact congrFun (e.continuousLinearEquivAt_symm_apply ℝ x hx) _
    have hsym_w := congrFun (e.continuousLinearEquivAt_symm_apply ℝ x hx) w
    rw [hvec, curvTwoFormAt_apply]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_symm,
      Matrix.cons_val_zero, Matrix.cons_val_one, hsym_w]
    rw [congrFun (e.continuousLinearEquivAt_apply ℝ x hx) _,
      ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hx, D.conn.curvatureTensorCLM_apply]
  have hcs (y : E) : e.continuousLinearMapAt ℝ x (e.symm x y) = y := by
    rw [← e.symmL_apply (R := ℝ) hx, e.continuousLinearMapAt_symmL hx]
  rw [chartCurvForm, ContinuousAlternatingMap.add_apply, add_apply,
    hdη, hwedge, hconj, hcurv, hcs]
  abel

private theorem chernWeilPowerForm_apply_eq_clmTrace (D : SmoothTangentConnection I M) (r : ℕ)
    (x : M) (v : Fin (2 * r) → TangentSpace I x) :
    have : T2Space (TangentSpace I x) := FiberBundle.t2Space E (TangentSpace I) x
    have : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    (chernWeilPowerForm D r).1 x v =
      clmTrace (TangentSpace I x) (wedgeMulPow (curvTwoFormAt D x) r v) := by
  intro _ _
  rw [wedgeMulPow_apply_eq_sum, map_smul, map_sum, smul_eq_mul, chernWeilPowerForm_apply]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_smul, smul_eq_mul, clmTrace_apply, compEndList_curvTwoFormAt_toLinearMap, compCurv_def]

private theorem chernWeilPowerForm_inChartAt (D : SmoothTangentConnection I M) (r : ℕ) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    RoughForm.inChartAt (chernWeilPowerForm D r).1 x₀ z =
      (clmTrace E).compContinuousAlternatingMap (algWedgePow (chartCurvForm D x₀ z) r) := by
  let x := (extChartAt I x₀).symm z
  let e := trivializationAt E (TangentSpace I) x₀
  have hxs : x ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have hx : x ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using hxs
  have : T2Space (TangentSpace I x) := FiberBundle.t2Space E (TangentSpace I) x
  have : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [RoughForm.inChartAt_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply, chartCurvForm_eq_conjAlt D x₀ hz, ← conjAlt_wedgeMulPow, clmTrace_conjAlt,
    ← chernWeilPowerForm_apply_eq_clmTrace]
  congr 1; funext i
  have hsrc : x ∈ (chartAt H x₀).source := by simpa only [extChartAt_source] using hxs
  have hmf : mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z = e.symmL ℝ x := by
    rw [TangentBundle.symmL_trivializationAt hsrc, (extChartAt I x₀).right_inv hz]
  rw [hmf]
  change (e.symmL ℝ x) (v i) = (e.continuousLinearEquivAt ℝ x hx).symm (v i)
  rw [e.symmL_apply hx]
  exact (congrFun (e.continuousLinearEquivAt_symm_apply ℝ x hx) (v i)).symm

/-- **Chern–Weil closedness**: every power-sum Chern–Weil form `tr(Ω^r)` is closed. -/
theorem chernWeilPowerForm_mem_closedForms (D : SmoothTangentConnection I M) (r : ℕ) :
    chernWeilPowerForm D r ∈ closedForms I M (2 * r) := by
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero]
  refine Subtype.ext (funext fun x₀ ↦ ?_)
  rw [← RoughForm.inChartAt_chart_eq_iff (mem_extChartAt_source x₀)]
  have hz := mem_extChartAt_target (I := I) x₀
  have hz_r := extChartAt_target_subset_range x₀ hz
  have hev : RoughForm.inChartAt (chernWeilPowerForm D r).1 x₀ =ᶠ[𝓝[range I] (extChartAt I x₀ x₀)]
      fun z ↦ (clmTrace E).compContinuousAlternatingMap (algWedgePow (chartCurvForm D x₀ z) r) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x₀] with z hzt
    exact chernWeilPowerForm_inChartAt D r x₀ hzt
  have h0 : RoughForm.inChartAt (0 : SmoothForm I M ℝ (2 * r + 1)).1 x₀ (extChartAt I x₀ x₀) = 0 :=
    ContinuousAlternatingMap.ext fun _ ↦ by simp
  rw [h0, mextDerivₗ_apply,
    ((chernWeilPowerForm D r).isSmoothForm.of_le (by simp)).inChartAt_mextDeriv_eq x₀ hz]
  have hfd : extDerivWithin (RoughForm.inChartAt (chernWeilPowerForm D r).1 x₀) (range I)
      (extChartAt I x₀ x₀) = extDerivWithin (fun z ↦
        (clmTrace E).compContinuousAlternatingMap (algWedgePow (chartCurvForm D x₀ z) r))
      (range I) (extChartAt I x₀ x₀) := by
    dsimp only [extDerivWithin]
    rw [hev.fderivWithin_eq (chernWeilPowerForm_inChartAt D r x₀ hz)]
  rw [hfd]
  exact extDerivWithin_tr_algWedgePow_eq_zero (clmTrace E) clmTrace_mul_comm I.uniqueDiffOn hz_r
    (I.range_subset_closure_interior hz_r) (contDiffWithinAt_chartConnForm D x₀ hz) r

/-- The de Rham cohomology class of the `r`-th power-sum Chern–Weil form `tr(Ω^r)`. -/
def chernWeilPowerClass (D : SmoothTangentConnection I M) (r : ℕ) :
    deRhamCohomology I M (2 * r) :=
  deRhamCohomology.mk I (2 * r) ⟨chernWeilPowerForm D r, chernWeilPowerForm_mem_closedForms D r⟩

/-! ### Affine homotopy, polynomial quadrature transgression, and connection-independence -/

/-- The smooth affine path `(1 - t) • D₀ + t • D₁` connecting two smooth tangent connections. -/
def affineConnection (D₀ D₁ : SmoothTangentConnection I M) (t : ℝ) :
    SmoothTangentConnection I M where
  conn := D₁.conn.affineCombination D₀.conn (fun _ ↦ t)
  smooth := CovariantDerivative.ContMDiffCovariantDerivative.affineCombination
    D₁.conn D₀.conn contMDiff_const D₁.smooth D₀.smooth

omit [T2Space M] in
/-- Evaluating the affine path `affineConnection D₀ D₁` at `t = 0` recovers `D₀`. -/
@[simp]
theorem affineConnection_zero (D₀ D₁ : SmoothTangentConnection I M) :
    affineConnection D₀ D₁ 0 = D₀ := by
  cases D₀ with
  | mk c s =>
    dsimp only [affineConnection]
    congr 1; ext σ y w
    simp [CovariantDerivative.affineCombination]

omit [T2Space M] in
/-- Evaluating the affine path `affineConnection D₀ D₁` at `t = 1` recovers `D₁`. -/
@[simp]
theorem affineConnection_one (D₀ D₁ : SmoothTangentConnection I M) :
    affineConnection D₀ D₁ 1 = D₁ := by
  cases D₁ with
  | mk c s =>
    dsimp only [affineConnection]
    congr 1; ext σ y w
    simp [CovariantDerivative.affineCombination]

private def diffOneFormAt (D₀ D₁ : SmoothTangentConnection I M) (x : M) :
    TangentSpace I x [⋀^Fin 1]→L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x) :=
  have : T2Space (TangentSpace I x) := FiberBundle.t2Space E (TangentSpace I) x
  have : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x)
    (TangentSpace I x →L[ℝ] TangentSpace I x) (0 : Fin 1)
    (LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ LinearMap.toContinuousLinearMap
          { toFun := fun w ↦ D₁.conn.difference D₀.conn x w u
            map_add' := fun _ _ ↦ by simp
            map_smul' := fun _ _ ↦ by simp }
        map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp })

omit [T2Space M] in
private theorem chartConnForm_affineConnection (D₀ D₁ : SmoothTangentConnection I M) (t : ℝ)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    chartConnForm (affineConnection D₀ D₁ t) x₀ z =
      chartConnForm D₀ x₀ z + t • (chartConnForm D₁ x₀ z - chartConnForm D₀ x₀ z) := by
  let e := trivializationAt E (TangentSpace I) x₀
  let x := (extChartAt I x₀).symm z
  have hx : x ∈ e.baseSet := by
    simpa only [e, x, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
      (extChartAt I x₀).map_target hz
  refine ContinuousAlternatingMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_
  have h1 := TauCeti.Manifold.covariantDerivative_symm_apply_symm (Module.finBasis ℝ E)
    ((affineConnection D₀ D₁ t).conn.isCovariantDerivativeOn (s := e.baseSet)) hx w (u 0)
  have h0 := TauCeti.Manifold.covariantDerivative_symm_apply_symm (Module.finBasis ℝ E)
    (D₀.conn.isCovariantDerivativeOn (s := e.baseSet)) hx w (u 0)
  have h2 := TauCeti.Manifold.covariantDerivative_symm_apply_symm (Module.finBasis ℝ E)
    (D₁.conn.isCovariantDerivativeOn (s := e.baseSet)) hx w (u 0)
  have hcomb : e.symmL ℝ x (chartConnForm (affineConnection D₀ D₁ t) x₀ z u w) =
      e.symmL ℝ x (t • chartConnForm D₁ x₀ z u w + (1 - t) • chartConnForm D₀ x₀ z u w) := by
    rw [map_add, map_smul, map_smul, e.symmL_apply hx, e.symmL_apply hx, e.symmL_apply hx]
    change e.symm x (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
        ((affineConnection D₀ D₁ t).conn.isCovariantDerivativeOn (s := e.baseSet)) x w (u 0)) =
      t • e.symm x (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
        (D₁.conn.isCovariantDerivativeOn (s := e.baseSet)) x w (u 0)) +
      (1 - t) • e.symm x (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
        (D₀.conn.isCovariantDerivativeOn (s := e.baseSet)) x w (u 0))
    rw [← h1, ← h2, ← h0]; rfl
  have hinj := congrArg (e.continuousLinearMapAt ℝ x) hcomb
  simp only [e.continuousLinearMapAt_symmL hx] at hinj
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply, add_apply, smul_apply, sub_apply]
  rw [hinj, sub_smul, one_smul, smul_sub]; abel

omit [T2Space M] in
private theorem chartDiff_eq_conjAlt (D₀ D₁ : SmoothTangentConnection I M) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    let x := (extChartAt I x₀).symm z
    let hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
        (extChartAt I x₀).map_target hz
    have : T2Space (TangentSpace I x) := FiberBundle.t2Space E (TangentSpace I) x
    have : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    chartConnForm D₁ x₀ z - chartConnForm D₀ x₀ z =
      conjAlt ((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x hx).symm
        (diffOneFormAt D₀ D₁ x) := by
  intro x hx _ _
  let e := trivializationAt E (TangentSpace I) x₀
  refine ContinuousAlternatingMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_
  have hmd : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (fun y ↦ e.symm y w)) x := by
    have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    have hsym : ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)) 1
        e.toOpenPartialHomeomorph.symm e.target := e.contMDiffOn_symm
    have hmem : (x, w) ∈ e.target := e.mk_mem_target.mpr hx
    have hcd : ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
        (fun y ↦ e.toOpenPartialHomeomorph.symm (y, w)) x :=
      (hsym _ hmem).contMDiffAt (e.open_target.mem_nhds hmem) |>.comp x
        (contMDiffAt_id.prodMk contMDiffAt_const)
    have hev : (fun y ↦ TotalSpace.mk' E y (e.symm y w)) =ᶠ[𝓝 x]
        fun y ↦ e.toOpenPartialHomeomorph.symm (y, w) := by
      filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
      exact e.mk_symm hy w
    exact (hcd.congr_of_eventuallyEq hev).mdifferentiableAt one_ne_zero
  have hdiff := D₁.conn.difference_apply D₀.conn hmd
  have h0 := TauCeti.Manifold.covariantDerivative_symm_apply_symm (Module.finBasis ℝ E)
    (D₀.conn.isCovariantDerivativeOn (s := e.baseSet)) hx w (u 0)
  have h1 := TauCeti.Manifold.covariantDerivative_symm_apply_symm (Module.finBasis ℝ E)
    (D₁.conn.isCovariantDerivativeOn (s := e.baseSet)) hx w (u 0)
  have happ : D₁.conn.difference D₀.conn x (e.symm x w) (e.symm x (u 0)) =
      e.symmL ℝ x (chartConnForm D₁ x₀ z u w - chartConnForm D₀ x₀ z u w) := by
    rw [hdiff, sub_apply, h1, h0, map_sub, e.symmL_apply hx, e.symmL_apply hx]; rfl
  rw [conjAlt_apply, ContinuousAlternatingMap.sub_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hsym_w := congrFun (e.continuousLinearEquivAt_symm_apply ℝ x hx) w
  have hsym_u := congrFun (e.continuousLinearEquivAt_symm_apply ℝ x hx) (u 0)
  have happ_e : (diffOneFormAt D₀ D₁ x
      (((e.continuousLinearEquivAt ℝ x hx).symm : E →L[ℝ] TangentSpace I x) ∘ u))
      (((e.continuousLinearEquivAt ℝ x hx).symm : E →L[ℝ] TangentSpace I x) w) =
      e.symmL ℝ x (chartConnForm D₁ x₀ z u w - chartConnForm D₀ x₀ z u w) := by
    change D₁.conn.difference D₀.conn x
      (((e.continuousLinearEquivAt ℝ x hx).symm : E →L[ℝ] TangentSpace I x) w)
      (((e.continuousLinearEquivAt ℝ x hx).symm : E →L[ℝ] TangentSpace I x) (u 0)) = _
    simp only [ContinuousLinearEquiv.coe_coe, hsym_w, hsym_u]
    exact happ
  change chartConnForm D₁ x₀ z u w - chartConnForm D₀ x₀ z u w =
    (e.continuousLinearEquivAt ℝ x hx)
      ((diffOneFormAt D₀ D₁ x
        (((e.continuousLinearEquivAt ℝ x hx).symm : E →L[ℝ] TangentSpace I x) ∘ u))
        (((e.continuousLinearEquivAt ℝ x hx).symm : E →L[ℝ] TangentSpace I x) w))
  rw [happ_e, congrFun (e.continuousLinearEquivAt_apply ℝ x hx) _,
    ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hx, e.continuousLinearMapAt_symmL hx]

private def transgressionSliceRough (D₀ D₁ : SmoothTangentConnection I M) (t : ℝ) (m : ℕ) :
    RoughForm I M ℝ (2 * m + 1) :=
  fun x ↦
    have : T2Space (TangentSpace I x) := FiberBundle.t2Space E (TangentSpace I) x
    have : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    (clmTrace (TangentSpace I x)).compContinuousAlternatingMap
      (endWedge (wedgeMulPow (curvTwoFormAt (affineConnection D₀ D₁ t) x) m)
        (diffOneFormAt D₀ D₁ x))

private theorem transgressionSliceRough_inChartAt (D₀ D₁ : SmoothTangentConnection I M)
    (t : ℝ) (m : ℕ) (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    (transgressionSliceRough D₀ D₁ t m).inChartAt x₀ z =
      (clmTrace E).compContinuousAlternatingMap
        ((algWedgePow (chartCurvForm (affineConnection D₀ D₁ t) x₀ z) m).wedgeMul
          (chartConnForm D₁ x₀ z - chartConnForm D₀ x₀ z)) := by
  let x := (extChartAt I x₀).symm z
  let e := trivializationAt E (TangentSpace I) x₀
  have hxs : x ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have hx : x ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using hxs
  have : T2Space (TangentSpace I x) := FiberBundle.t2Space E (TangentSpace I) x
  have : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [RoughForm.inChartAt_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply, chartCurvForm_eq_conjAlt (affineConnection D₀ D₁ t) x₀ hz,
    chartDiff_eq_conjAlt D₀ D₁ x₀ hz, ← conjAlt_wedgeMulPow, ← conjAlt_endWedge, clmTrace_conjAlt]
  simp only [transgressionSliceRough, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply]
  congr 2; funext i
  have hsrc : x ∈ (chartAt H x₀).source := by simpa only [extChartAt_source] using hxs
  have hmf : mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z = e.symmL ℝ x := by
    rw [TangentBundle.symmL_trivializationAt hsrc, (extChartAt I x₀).right_inv hz]
  rw [hmf]
  change (e.symmL ℝ x) (v i) = (e.continuousLinearEquivAt ℝ x hx).symm (v i)
  rw [e.symmL_apply hx]
  exact (congrFun (e.continuousLinearEquivAt_symm_apply ℝ x hx) (v i)).symm

private def transgressionSlice (D₀ D₁ : SmoothTangentConnection I M) (t : ℝ) (m : ℕ) :
    SmoothForm I M ℝ (2 * m + 1) :=
  ⟨transgressionSliceRough D₀ D₁ t m, by
    refine IsSmoothForm.mem_smoothBundleForms (isSmoothForm_def ∞ _ |>.mpr fun x₀ ↦ ?_)
    refine contMDiffAt_form_of_contDiffWithinAt_inChartAt_self ?_
    have hz := mem_extChartAt_target (I := I) x₀
    have hz_r := extChartAt_target_subset_range x₀ hz
    have hηt := contDiffWithinAt_chartConnForm (affineConnection D₀ D₁ t) x₀ hz
    have hα := (contDiffWithinAt_chartConnForm D₁ x₀ hz).sub
      (contDiffWithinAt_chartConnForm D₀ x₀ hz)
    have hΩt : ContDiffWithinAt ℝ ∞ (chartCurvForm (affineConnection D₀ D₁ t) x₀)
        (range I) (extChartAt I x₀ x₀) :=
      (contDiffWithinAt_extDerivWithin I.uniqueDiffOn hz_r hηt).add
        (contDiffWithinAt_wedgeMul hηt hηt)
    have hprod := contDiffWithinAt_wedgeMul (contDiffWithinAt_algWedgePow hΩt m) hα
    have htr := (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E (E →L[ℝ] E) ℝ
      (Fin (2 * m + 1)) (clmTrace E)).contDiff.contDiffAt.comp_contDiffWithinAt _ hprod
    refine htr.congr_of_eventuallyEq ?_ (transgressionSliceRough_inChartAt D₀ D₁ t m x₀ hz)
    filter_upwards [extChartAt_target_mem_nhdsWithin x₀] with z hzt
    exact transgressionSliceRough_inChartAt D₀ D₁ t m x₀ hzt⟩

/-- The explicit global smooth `(2r - 1)`-form transgressing between `tr(Ω₁^r)` and `tr(Ω₀^r)`
via exact Lagrange polynomial quadrature on `[0, 1]`. -/
def chernWeilTransgressionForm (D₀ D₁ : SmoothTangentConnection I M) (r : ℕ) :
    SmoothForm I M ℝ (2 * r - 1) :=
  match r with
  | 0 => 0
  | m + 1 =>
    ∑ i : Fin (2 * m + 1),
      (lagrangeWeight (2 * m) i * (m + 1 : ℝ)) •
        castSmoothForm (by omega) (transgressionSlice D₀ D₁ (i : ℝ) m)

/-- The degree-zero Chern–Weil transgression form is zero. -/
@[simp]
theorem chernWeilTransgressionForm_zero (D₀ D₁ : SmoothTangentConnection I M) :
    chernWeilTransgressionForm D₀ D₁ 0 = 0 := by
  rfl

/-- **Chern–Weil transgression identity**: for `r ≥ 1`, the exterior derivative of
`chernWeilTransgressionForm D₀ D₁ r` equals `chernWeilPowerForm D₁ r - chernWeilPowerForm D₀ r`. -/
theorem mextDerivₗ_chernWeilTransgressionForm (D₀ D₁ : SmoothTangentConnection I M)
    {r : ℕ} (hr : 1 ≤ r) :
    castSmoothForm (by omega) (mextDerivₗ I (2 * r - 1) (chernWeilTransgressionForm D₀ D₁ r)) =
      chernWeilPowerForm D₁ r - chernWeilPowerForm D₀ r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  refine Subtype.ext (funext fun x₀ ↦ ?_)
  rw [← RoughForm.inChartAt_chart_eq_iff (mem_extChartAt_source x₀)]
  have hz := mem_extChartAt_target (I := I) x₀
  have hz_r := extChartAt_target_subset_range x₀ hz
  have hsu := I.uniqueDiffOn _ hz_r
  have hopen := extChartAt_target_mem_nhdsWithin (I := I) x₀
  let η₀ := chartConnForm D₀ x₀
  let α : E → E [⋀^Fin 1]→L[ℝ] (E →L[ℝ] E) :=
    fun z ↦ chartConnForm D₁ x₀ z - chartConnForm D₀ x₀ z
  have hη₀ := contDiffWithinAt_chartConnForm D₀ x₀ hz
  have hα := (contDiffWithinAt_chartConnForm D₁ x₀ hz).sub hη₀
  let Ω₀ := chartCurvForm D₀ x₀ (extChartAt I x₀ x₀)
  let B : E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E) :=
    extDerivWithin α (range I) (extChartAt I x₀ x₀) +
      (η₀ (extChartAt I x₀ x₀)).wedgeMul (α (extChartAt I x₀ x₀)) +
      (α (extChartAt I x₀ x₀)).wedgeMul (η₀ (extChartAt I x₀ x₀))
  let C : E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E) :=
    (α (extChartAt I x₀ x₀)).wedgeMul (α (extChartAt I x₀ x₀))
  have hΩt_eq (t : ℝ) :
      chartCurvForm (affineConnection D₀ D₁ t) x₀ (extChartAt I x₀ x₀) =
        Ω₀ + t • B + (t ^ 2) • C := by
    have hev : chartConnForm (affineConnection D₀ D₁ t) x₀ =ᶠ[𝓝[range I] (extChartAt I x₀ x₀)]
        fun z ↦ η₀ z + t • α z := by
      filter_upwards [hopen] with z hzt
      exact chartConnForm_affineConnection D₀ D₁ t x₀ hzt
    have hd_eq : extDerivWithin (chartConnForm (affineConnection D₀ D₁ t) x₀) (range I)
        (extChartAt I x₀ x₀) = extDerivWithin η₀ (range I) (extChartAt I x₀ x₀) +
          t • extDerivWithin α (range I) (extChartAt I x₀ x₀) := by
      have h1 : extDerivWithin (chartConnForm (affineConnection D₀ D₁ t) x₀) (range I)
          (extChartAt I x₀ x₀) = extDerivWithin (η₀ + t • α) (range I) (extChartAt I x₀ x₀) := by
        dsimp only [extDerivWithin]
        rw [hev.fderivWithin_eq (chartConnForm_affineConnection D₀ D₁ t x₀ hz)]; rfl
      rw [h1, extDerivWithin_add hsu (hη₀.differentiableWithinAt (by simp))
        ((hα.differentiableWithinAt (by simp)).const_smul t), extDerivWithin_smul t α hsu]
    rw [chartCurvForm, hd_eq, chartConnForm_affineConnection D₀ D₁ t x₀ hz]
    simp only [Ω₀, chartCurvForm, B, C, ContinuousAlternatingMap.wedgeMul_add_left,
      ContinuousAlternatingMap.wedgeMul_add_right, ContinuousAlternatingMap.wedgeMul_smul_left,
      ContinuousAlternatingMap.wedgeMul_smul_right, smul_add, smul_smul, sq]; abel
  have hΩdot_eq (t : ℝ) :
      extDerivWithin α (range I) (extChartAt I x₀ x₀) +
        (chartConnForm (affineConnection D₀ D₁ t) x₀ (extChartAt I x₀ x₀)).wedgeMul
          (α (extChartAt I x₀ x₀)) +
        (α (extChartAt I x₀ x₀)).wedgeMul
          (chartConnForm (affineConnection D₀ D₁ t) x₀ (extChartAt I x₀ x₀)) =
        B + (2 * t) • C := by
    rw [chartConnForm_affineConnection D₀ D₁ t x₀ hz]
    simp only [B, C, ContinuousAlternatingMap.wedgeMul_add_left,
      ContinuousAlternatingMap.wedgeMul_add_right, ContinuousAlternatingMap.wedgeMul_smul_left,
      ContinuousAlternatingMap.wedgeMul_smul_right, two_mul, add_smul]; abel
  have hslice_deriv (t : ℝ) (v : Fin (2 * (m + 1)) → E) :
      RoughForm.inChartAt (mextDerivₗ I (2 * m + 1) (transgressionSlice D₀ D₁ t m)).1 x₀
        (extChartAt I x₀ x₀) v =
        clmTrace E ((algWedgePow (Ω₀ + t • B + (t ^ 2) • C) m).wedgeMul (B + (2 * t) • C) v) := by
    rw [mextDerivₗ_apply,
      ((transgressionSlice D₀ D₁ t m).isSmoothForm.of_le (by simp)).inChartAt_mextDeriv_eq x₀ hz]
    have hev : RoughForm.inChartAt (transgressionSlice D₀ D₁ t m).1 x₀ =ᶠ[𝓝[range I]
        (extChartAt I x₀ x₀)] fun z ↦ (clmTrace E).compContinuousAlternatingMap
          ((algWedgePow (chartCurvForm (affineConnection D₀ D₁ t) x₀ z) m).wedgeMul (α z)) := by
      filter_upwards [hopen] with z hzt
      exact transgressionSliceRough_inChartAt D₀ D₁ t m x₀ hzt
    have hfd : extDerivWithin (RoughForm.inChartAt (transgressionSlice D₀ D₁ t m).1 x₀) (range I)
        (extChartAt I x₀ x₀) = extDerivWithin (fun z ↦ (clmTrace E).compContinuousAlternatingMap
          ((algWedgePow (chartCurvForm (affineConnection D₀ D₁ t) x₀ z) m).wedgeMul (α z)))
          (range I) (extChartAt I x₀ x₀) := by
      dsimp only [extDerivWithin]
      rw [hev.fderivWithin_eq (transgressionSliceRough_inChartAt D₀ D₁ t m x₀ hz)]
    rw [hfd]
    have h := extDerivWithin_tr_algWedgePow_wedgeMul (clmTrace E) clmTrace_mul_comm I.uniqueDiffOn
      hz_r (I.range_subset_closure_interior hz_r)
      (contDiffWithinAt_chartConnForm (affineConnection D₀ D₁ t) x₀ hz) hα m v
    change (extDerivWithin (fun z ↦ (clmTrace E).compContinuousAlternatingMap
        ((algWedgePow (chartCurvForm (affineConnection D₀ D₁ t) x₀ z) m).wedgeMul (α z)))
        (range I) (extChartAt I x₀ x₀)) v =
      clmTrace E ((algWedgePow (chartCurvForm (affineConnection D₀ D₁ t) x₀ (extChartAt I x₀ x₀))
        m).wedgeMul
        (extDerivWithin α (range I) (extChartAt I x₀ x₀) +
          (chartConnForm (affineConnection D₀ D₁ t) x₀ (extChartAt I x₀ x₀)).wedgeMul
            (α (extChartAt I x₀ x₀)) +
          (α (extChartAt I x₀ x₀)).wedgeMul
            (chartConnForm (affineConnection D₀ D₁ t) x₀ (extChartAt I x₀ x₀))) v) at h
    rwa [hΩt_eq t, hΩdot_eq t] at h
  have hcast_sum {k l : ℕ} (h : k = l) (s : Finset (Fin (2 * m + 1)))
      (f : Fin (2 * m + 1) → SmoothForm I M ℝ k) :
      castSmoothForm h (∑ i ∈ s, f i) = ∑ i ∈ s, castSmoothForm h (f i) := by
    induction s using Finset.induction with
    | empty => simp [castSmoothForm_zero]
    | insert a s ha ih => simp [Finset.sum_insert ha, castSmoothForm_add, ih]
  have hlhs_lin : castSmoothForm (by omega : 2 * (m + 1) - 1 + 1 = 2 * (m + 1))
        (mextDerivₗ I (2 * (m + 1) - 1) (chernWeilTransgressionForm D₀ D₁ (m + 1))) =
      ∑ i : Fin (2 * m + 1), (lagrangeWeight (2 * m) i * (m + 1 : ℝ)) •
        castSmoothForm (by omega : 2 * m + 1 + 1 = 2 * (m + 1))
          (mextDerivₗ I (2 * m + 1) (transgressionSlice D₀ D₁ (i : ℝ) m)) := by
    simp only [chernWeilTransgressionForm, map_sum, map_smul, hcast_sum, castSmoothForm_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mextDerivₗ_castSmoothForm (by omega), castSmoothForm_castSmoothForm]
  rw [hlhs_lin]
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hinchart_sum : RoughForm.inChartAt
      (∑ i : Fin (2 * m + 1), (lagrangeWeight (2 * m) i * (m + 1 : ℝ)) •
        castSmoothForm (by omega : 2 * m + 1 + 1 = 2 * (m + 1))
          (mextDerivₗ I (2 * m + 1) (transgressionSlice D₀ D₁ (i : ℝ) m))).1 x₀
      (extChartAt I x₀ x₀) v =
      ∑ i : Fin (2 * m + 1), lagrangeWeight (2 * m) i * ((m + 1 : ℝ) *
        clmTrace E ((algWedgePow (Ω₀ + (i : ℝ) • B + ((i : ℝ) ^ 2) • C) m).wedgeMul
          (B + (2 * (i : ℝ)) • C) v)) := by
    rw [RoughForm.inChartAt_apply]
    have hsum : ∀ (s : Finset (Fin (2 * m + 1)))
        (f : Fin (2 * m + 1) → SmoothForm I M ℝ (2 * (m + 1)))
        (u : Fin (2 * (m + 1)) → TangentSpace I ((extChartAt I x₀).symm (extChartAt I x₀ x₀))),
        (∑ i ∈ s, f i).1 _ u = ∑ i ∈ s, (f i).1 _ u := fun s f u ↦ by
      induction s using Finset.induction with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        simp only [ZeroMemClass.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero]
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add,
          Pi.add_apply, ContinuousAlternatingMap.add_apply, ihs]
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      castSmoothForm_apply, ← hslice_deriv (i : ℝ) v, RoughForm.inChartAt_apply, mul_assoc]
    rfl
  have hinchart_rhs : RoughForm.inChartAt
      (chernWeilPowerForm D₁ (m + 1) - chernWeilPowerForm D₀ (m + 1)).1 x₀
      (extChartAt I x₀ x₀) v =
      clmTrace E (algWedgePow (Ω₀ + (1 : ℝ) • B + ((1 : ℝ) ^ 2) • C) (m + 1) v) -
        clmTrace E (algWedgePow (Ω₀ + (0 : ℝ) • B + ((0 : ℝ) ^ 2) • C) (m + 1) v) := by
    have hsub : RoughForm.inChartAt (chernWeilPowerForm D₁ (m + 1) -
        chernWeilPowerForm D₀ (m + 1)).1 x₀ (extChartAt I x₀ x₀) v =
        RoughForm.inChartAt (chernWeilPowerForm D₁ (m + 1)).1 x₀ (extChartAt I x₀ x₀) v -
          RoughForm.inChartAt (chernWeilPowerForm D₀ (m + 1)).1 x₀ (extChartAt I x₀ x₀) v := by
      simp [RoughForm.inChartAt_apply]
    rw [hsub, chernWeilPowerForm_inChartAt D₁ (m + 1) x₀ hz,
      chernWeilPowerForm_inChartAt D₀ (m + 1) x₀ hz]
    simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]
    have hΩ1 : chartCurvForm D₁ x₀ (extChartAt I x₀ x₀) = Ω₀ + (1 : ℝ) • B + ((1 : ℝ) ^ 2) • C := by
      rw [← hΩt_eq 1, affineConnection_one]
    rw [hΩ1]; simp [Ω₀]
  rw [hinchart_sum, hinchart_rhs]
  exact (tr_algWedgePow_sub_eq_sum_lagrangeWeight (clmTrace E) clmTrace_mul_comm Ω₀ B
    (α (extChartAt I x₀ x₀)) m v).symm

/-- For any two smooth tangent connections `D₀, D₁` and every degree `r`, the difference
`chernWeilPowerForm D₁ r - chernWeilPowerForm D₀ r` is exact. -/
theorem chernWeilPowerForm_sub_mem_exactForms (D₀ D₁ : SmoothTangentConnection I M) (r : ℕ) :
    chernWeilPowerForm D₁ r - chernWeilPowerForm D₀ r ∈ exactForms I M (2 * r) := by
  cases r with
  | zero =>
    rw [chernWeilPowerForm_zero, chernWeilPowerForm_zero, sub_self]
    exact Submodule.zero_mem _
  | succ m =>
    rw [← mextDerivₗ_chernWeilTransgressionForm D₀ D₁ (Nat.succ_le_succ (Nat.zero_le m))]
    refine castSmoothForm_mem_exactForms (by omega) ?_
    rw [exactForms_succ]; exact LinearMap.mem_range_self _ _

/-- **Chern–Weil connection-independence**: the de Rham cohomology class `chernWeilPowerClass D r`
does not depend on the choice of smooth tangent connection `D`. -/
theorem chernWeilPowerClass_eq (D₀ D₁ : SmoothTangentConnection I M) (r : ℕ) :
    chernWeilPowerClass D₀ r = chernWeilPowerClass D₁ r := by
  rw [chernWeilPowerClass, chernWeilPowerClass, eq_comm, ← sub_eq_zero, ← map_sub,
    deRhamCohomology.mk_eq_zero_iff]
  exact chernWeilPowerForm_sub_mem_exactForms D₀ D₁ r

end PowerClosedAndTransgression

end ChernWeil
