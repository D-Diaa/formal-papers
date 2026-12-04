/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.CliffordCurvature
public import PaperLib.Geometry.IndexTheory.SpinAlgebra
public import PaperLib.Geometry.IndexTheory.SpinDirectSum

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Clifford Leibniz Correction on Chiral Spinor Bundles

Corrects any smooth `ℂ`-linear covariant derivative `cov` on `Spos ×ᵇ Sneg` commuting with
`spinChirality` to a smooth `ℂ`-linear covariant derivative `cliffordLeibnizConnection` satisfying
the covariant Clifford Leibniz rule while preserving the spinor curvature tensor.

## Main declarations

- `TauCeti.cliffordCorr`, `TauCeti.contMDiff_cliffordCorr`: smooth `End_ℂ`-valued 1-form solving
  the Clifford Leibniz defect.
- `TauCeti.cliffordLeibnizConnection`: `cov.addOneForm (cliffordCorr hD cov hC)`.
- `TauCeti.cliffordLeibnizConnection_leibniz`: covariant Clifford Leibniz rule.
- `TauCeti.cliffordLeibnizConnection_curvatureTensor`: preservation of untwisted spin curvature.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Finset Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

open TauCeti

namespace IndexTheory

section CliffordLeibnizCorrection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]
  {Dpos :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}

private theorem id_mul_clm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : V →L[ℂ] V) : ContinuousLinearMap.id ℂ V * T = T :=
  ContinuousLinearMap.id_comp T

/-- Orthonormal basis of `TangentSpace I x` indexed by `Fin (4 * (k + 1))`. -/
def stdTangentBasisSpin (o : Manifold.Orientation I M (Fin (4 * (k + 1)))) (x : M) :
    OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x) :=
  (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
    (finCongr (by rw [TauCeti.finrank_tangentSpace, ← o.card_eq, Fintype.card_fin]))

/-- Real-linear version of the chiral Clifford multiplication map at `x`. -/
def chiralCliffordR (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M) :
    TangentSpace I x →L[ℝ] ((Spos ×ᵇ Sneg) x →L[ℝ] (Spos ×ᵇ Sneg) x) :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let f : TangentSpace I x →ₗ[ℝ] ((Spos ×ᵇ Sneg) x →L[ℝ] (Spos ×ᵇ Sneg) x) :=
    { toFun := fun v ↦ (chiralClifford hD x v).restrictScalars ℝ
      map_add' := fun u v ↦ ContinuousLinearMap.ext fun s ↦ by
        change chiralClifford hD x (u + v) s = chiralClifford hD x u s + chiralClifford hD x v s
        rw [map_add, add_apply]
      map_smul' := fun r v ↦ ContinuousLinearMap.ext fun s ↦ by
        change chiralClifford hD x (r • v) s = r • chiralClifford hD x v s
        rw [map_smul, smul_apply] }
  f.toContinuousLinearMap

theorem contMDiff_chiralCliffordR (hD : IsChiralSpinDiracPair o Dpos Dneg) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg)))) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg)))
        (E := fun y ↦
          TangentSpace I y →L[ℝ] ((Spos ×ᵇ Sneg) y →L[ℝ] (Spos ×ᵇ Sneg) y))
        x (chiralCliffordR hD x)) := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : ∀ x, ContinuousAdd ((Spos ×ᵇ Sneg) x) := fun _ ↦ inferInstance
  let _ : ∀ x, ContinuousSMul ℝ ((Spos ×ᵇ Sneg) x) := fun _ ↦ inferInstance
  let _ : ∀ x, ContinuousAdd ((Spos ×ᵇ Sneg) x →L[ℝ] (Spos ×ᵇ Sneg) x) :=
    fun _ ↦ ⟨continuous_add⟩
  let _ : ∀ x, ContinuousSMul ℝ ((Spos ×ᵇ Sneg) x →L[ℝ] (Spos ×ᵇ Sneg) x) :=
    fun _ ↦ ⟨continuous_smul⟩
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace I)
    (W := fun y ↦ (Spos ×ᵇ Sneg) y →L[ℝ] (Spos ×ᵇ Sneg) y)
    (chiralCliffordR hD)).2 fun Y hY ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := Spos ×ᵇ Sneg) (W := Spos ×ᵇ Sneg)
    (fun y ↦ chiralCliffordR hD y (Y y))).2 fun σ hσ x ↦ ?_
  exact (contMDiffAt_chiralClifford_apply hD (hY x) (hσ x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ rfl)

/-- Covariant derivative of `chiralCliffordR` measuring failure of the Clifford Leibniz rule. -/
def cliffordDefectR (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg)) :
    Π x : M, TangentSpace I x →L[ℝ]
      (TangentSpace I x →L[ℝ] ((Spos ×ᵇ Sneg) x →L[ℝ] (Spos ×ᵇ Sneg) x)) :=
  ((leviCivitaConnection I M).hom (cov.hom cov)) (chiralCliffordR hD)

theorem cliffordDefectR_apply (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    {σ : Π y : M, (Spos ×ᵇ Sneg) y}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)))
    (x : M) (u : TangentSpace I x) :
    cliffordDefectR hD cov x u (Y x) (σ x) =
      cov (fun y ↦ chiralClifford hD y (Y y) (σ y)) x u -
        chiralClifford hD x (Y x) (cov σ x u) -
        chiralClifford hD x ((leviCivitaConnection I M) Y x u) (σ x) := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  have h1 := CovariantDerivative.hom_apply (leviCivitaConnection I M) (cov.hom cov)
    (A := chiralCliffordR hD) (s := Y) (x := x)
    ((contMDiff_chiralCliffordR hD).mdifferentiableAt (by simp))
    ((hY x).mdifferentiableAt (by simp)) u
  have h2 := CovariantDerivative.hom_apply cov cov
    (A := fun y ↦ chiralCliffordR hD y (Y y)) (s := σ) (x := x)
    (((contMDiff_chiralCliffordR hD x).clm_bundle_apply (hY x)).mdifferentiableAt (by simp))
    ((hσ x).mdifferentiableAt (by simp)) u
  have h1s := congrArg (fun T ↦ T (σ x)) h1
  change cliffordDefectR hD cov x u (Y x) (σ x) = _ at h1s
  rw [h1s]
  simp only [sub_apply, h2]
  rfl

private theorem contMDiff_cliffordDefectR (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    [ContMDiffCovariantDerivative cov ∞]
    [∀ x, ContinuousAdd ((Spos ×ᵇ Sneg) x →L[ℝ] (Spos ×ᵇ Sneg) x)]
    [∀ x, ContinuousSMul ℝ ((Spos ×ᵇ Sneg) x →L[ℝ] (Spos ×ᵇ Sneg) x)] :
    ContMDiff I
      (I.prod 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg))))) ∞
      (fun x ↦ TotalSpace.mk'
        (E →L[ℝ] (E →L[ℝ] ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg))))
        (E := fun y ↦ TangentSpace I y →L[ℝ]
          (TangentSpace I y →L[ℝ] ((Spos ×ᵇ Sneg) y →L[ℝ] (Spos ×ᵇ Sneg) y)))
        x (cliffordDefectR hD cov x)) := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : ∀ x, ContinuousAdd ((Spos ×ᵇ Sneg) x) := fun _ ↦ inferInstance
  let _ : ∀ x, ContinuousSMul ℝ ((Spos ×ᵇ Sneg) x) := fun _ ↦ inferInstance
  let _ : ∀ x, ContinuousAdd
      (TangentSpace I x →L[ℝ] ((Spos ×ᵇ Sneg) x →L[ℝ] (Spos ×ᵇ Sneg) x)) :=
    fun _ ↦ ⟨continuous_add⟩
  let _ : ∀ x, ContinuousSMul ℝ
      (TangentSpace I x →L[ℝ] ((Spos ×ᵇ Sneg) x →L[ℝ] (Spos ×ᵇ Sneg) x)) :=
    fun _ ↦ ⟨continuous_smul⟩
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace I)
    (W := fun y ↦ TangentSpace I y →L[ℝ] ((Spos ×ᵇ Sneg) y →L[ℝ] (Spos ×ᵇ Sneg) y))
    (cliffordDefectR hD cov)).2 fun U hU ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace I)
    (W := fun y ↦ (Spos ×ᵇ Sneg) y →L[ℝ] (Spos ×ᵇ Sneg) y)
    (fun y ↦ cliffordDefectR hD cov y (U y))).2 fun Y hY ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := Spos ×ᵇ Sneg) (W := Spos ×ᵇ Sneg)
    (fun y ↦ cliffordDefectR hD cov y (U y) (Y y))).2 fun σ hσ x ↦ ?_
  have hYσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
        (chiralClifford hD y (Y y) (σ y))) :=
    fun y ↦ contMDiffAt_chiralClifford_apply hD (hY y) (hσ y)
  have h1 : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
        (cov (fun z ↦ chiralClifford hD z (Y z) (σ z)) y (U y))) x :=
    cov.contMDiff_apply hU hYσ x
  have hcovσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (cov σ y (U y))) :=
    cov.contMDiff_apply hU hσ
  have h2 : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
        (chiralClifford hD y (Y y) (cov σ y (U y)))) x :=
    contMDiffAt_chiralClifford_apply hD (hY x) (hcovσ x)
  have hlc : CMDiff ∞ (T% (fun y ↦ (leviCivitaConnection I M) Y y (U y))) :=
    (leviCivitaConnection I M).contMDiff_apply hU hY
  have h3 : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
        (chiralClifford hD y ((leviCivitaConnection I M) Y y (U y)) (σ y))) x :=
    contMDiffAt_chiralClifford_apply hD (hlc x) (hσ x)
  exact ((h1.sub_section h2).sub_section h3).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by
      dsimp only
      congr 1
      simp only [Pi.sub_apply]
      exact cliffordDefectR_apply hD cov hY hσ y (U y))

theorem cliffordDefectR_complex (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ c • σ y) x v = c • cov σ x v)
    (x : M) (u v : TangentSpace I x) (c : ℂ) (s : (Spos ×ᵇ Sneg) x) :
    cliffordDefectR hD cov x u v (c • s) = c • cliffordDefectR hD cov x u v s := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ :=
    FiberBundle.exists_contMDiff_section_eq I (Fpos × Fneg) (V := Spos ×ᵇ Sneg) ∞ s
  have hσc : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (c • σ y)) :=
    fun y ↦ contMDiffAt_real_complex_section contMDiffAt_const (hσ y)
  have hYcσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
        (chiralClifford hD y (Y y) (σ y))) :=
    fun y ↦ contMDiffAt_chiralClifford_apply hD (hY y) (hσ y)
  rw [cliffordDefectR_apply hD cov hY hσc x u, cliffordDefectR_apply hD cov hY hσ x u]
  have hcomm : (fun y ↦ chiralClifford hD y (Y y) (c • σ y)) =
      fun y ↦ c • chiralClifford hD y (Y y) (σ y) :=
    funext fun y ↦ (chiralClifford hD y (Y y)).map_smul c (σ y)
  rw [hcomm, hC c _ hYcσ x u, hC c σ hσ x u, (chiralClifford hD x (Y x)).map_smul,
    (chiralClifford hD x ((leviCivitaConnection I M) Y x u)).map_smul]
  simp only [smul_sub]

/-- Complex-linear Clifford defect endomorphism at `(x, u)` as a function of the tangent
direction `v`. -/
def cliffordDefect (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ c • σ y) x v = c • cov σ x v)
    (x : M) (u : TangentSpace I x) :
    TangentSpace I x →ₗ[ℝ] ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) where
  toFun v :=
    { toFun := fun s ↦ cliffordDefectR hD cov x u v s
      map_add' := fun s₁ s₂ ↦ map_add (cliffordDefectR hD cov x u v) s₁ s₂
      map_smul' := fun c s ↦ cliffordDefectR_complex hD cov hC x u v c s
      cont := (cliffordDefectR hD cov x u v).continuous }
  map_add' v₁ v₂ := ContinuousLinearMap.ext fun s ↦ by
    change cliffordDefectR hD cov x u (v₁ + v₂) s =
      cliffordDefectR hD cov x u v₁ s + cliffordDefectR hD cov x u v₂ s
    rw [map_add, add_apply]
  map_smul' r v := ContinuousLinearMap.ext fun s ↦ by
    change cliffordDefectR hD cov x u (r • v) s = r • cliffordDefectR hD cov x u v s
    rw [map_smul, smul_apply]

private theorem cliffordDefect_odd (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ c • σ y) x v = c • cov σ x v)
    (hχ : ∀ (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ spinChirality hD y (σ y)) x v = spinChirality hD x (cov σ x v))
    (x : M) (u v : TangentSpace I x) :
    (spinChirality hD x).comp (cliffordDefect hD cov hC x u v) =
      -((cliffordDefect hD cov hC x u v).comp (spinChirality hD x)) := by
  refine ContinuousLinearMap.ext fun s ↦ ?_
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ :=
    FiberBundle.exists_contMDiff_section_eq I (Fpos × Fneg) (V := Spos ×ᵇ Sneg) ∞ s
  have hσχ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
        (spinChirality hD y (σ y))) := fun y ↦ by
    have hsp := (Bundle.contMDiffAt_totalSpace_prod_iff
      (f := fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z (σ z))).1 (hσ y)
    refine (Bundle.contMDiffAt_totalSpace_prod_iff (f := fun z ↦ TotalSpace.mk' (Fpos × Fneg)
      (E := Spos ×ᵇ Sneg) z (spinChirality hD z (σ z)))).2 ⟨?_, ?_⟩
    · exact hsp.1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; congr 1
        have hsq : σ z = ((σ z).1, (σ z).2) := Prod.mk.eta.symm
        rw [hsq, spinChirality_apply])
    · exact (hsp.2.neg_section).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; congr 1
        have hsq : σ z = ((σ z).1, (σ z).2) := Prod.mk.eta.symm
        rw [hsq, spinChirality_apply]; rfl)
  have hYcσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
        (chiralClifford hD y (Y y) (σ y))) :=
    fun y ↦ contMDiffAt_chiralClifford_apply hD (hY y) (hσ y)
  change spinChirality hD x (cliffordDefectR hD cov x u (Y x) (σ x)) =
    -(cliffordDefectR hD cov x u (Y x) (spinChirality hD x (σ x)))
  rw [cliffordDefectR_apply hD cov hY hσ x u, cliffordDefectR_apply hD cov hY hσχ x u]
  have hcomm : (fun y ↦ chiralClifford hD y (Y y) (spinChirality hD y (σ y))) =
      fun y ↦ -(spinChirality hD y (chiralClifford hD y (Y y) (σ y))) := by
    funext y
    exact DFunLike.congr_fun (chiralClifford_comp_spinChirality hD y (Y y)) (σ y)
  have hcov_neg : cov (fun y ↦ -(spinChirality hD y (chiralClifford hD y (Y y) (σ y)))) x u =
      -(cov (fun y ↦ spinChirality hD y (chiralClifford hD y (Y y) (σ y))) x u) := by
    have hsp := (Bundle.contMDiffAt_totalSpace_prod_iff
      (f := fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z
        (chiralClifford hD z (Y z) (σ z)))).1 (hYcσ x)
    have hmd :=
      ((Bundle.contMDiffAt_totalSpace_prod_iff
        (f := fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z
          (spinChirality hD z (chiralClifford hD z (Y z) (σ z))))).2
        ⟨hsp.1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
            dsimp only; congr 1
            have hsq : chiralClifford hD z (Y z) (σ z) =
                ((chiralClifford hD z (Y z) (σ z)).1, (chiralClifford hD z (Y z) (σ z)).2) :=
              Prod.mk.eta.symm
            rw [hsq, spinChirality_apply]),
         hsp.2.neg_section.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
            dsimp only; congr 1
            have hsq : chiralClifford hD z (Y z) (σ z) =
                ((chiralClifford hD z (Y z) (σ z)).1, (chiralClifford hD z (Y z) (σ z)).2) :=
              Prod.mk.eta.symm
            rw [hsq, spinChirality_apply]; rfl)⟩).mdifferentiableAt
        (by simp)
    have h1 := cov.isCovariantDerivativeOnUniv.leibniz hmd
      (mdifferentiableAt_const (c := (-1 : ℝ))) (mem_univ x)
    have h1u := congrFun (congrArg DFunLike.coe h1) u
    have hfun_neg : ((fun _ : M ↦ (-1 : ℝ)) •
        fun y ↦ spinChirality hD y (chiralClifford hD y (Y y) (σ y))) =
        fun y ↦ -(spinChirality hD y (chiralClifford hD y (Y y) (σ y))) :=
      funext fun y ↦ neg_one_smul ℝ _
    rw [hfun_neg] at h1u
    simpa only [Pi.smul_apply, neg_one_smul, add_apply, mvfderiv_const,
      ContinuousLinearMap.smulRight_apply, neg_apply, zero_apply, zero_smul, add_zero] using h1u
  have hanti1 := DFunLike.congr_fun (chiralClifford_comp_spinChirality hD x (Y x)) (cov σ x u)
  have hanti2 := DFunLike.congr_fun
    (chiralClifford_comp_spinChirality hD x ((leviCivitaConnection I M) Y x u)) (σ x)
  rw [hcomm, hcov_neg, hχ _ hYcσ x u, hχ _ hσ x u]
  simp only [ContinuousLinearMap.comp_apply, neg_apply] at hanti1 hanti2
  rw [hanti1, hanti2, map_sub, map_sub]
  abel

private theorem cliffordDefect_anti (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ c • σ y) x v = c • cov σ x v)
    (x : M) (u v : TangentSpace I x) :
    cliffordDefect hD cov hC x u v * chiralClifford hD x v +
        chiralClifford hD x v * cliffordDefect hD cov hC x u v = 0 := by
  refine ContinuousLinearMap.ext fun s ↦ ?_
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ :=
    FiberBundle.exists_contMDiff_section_eq I (Fpos × Fneg) (V := Spos ×ᵇ Sneg) ∞ s
  have hYσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
        (chiralClifford hD y (Y y) (σ y))) :=
    fun y ↦ contMDiffAt_chiralClifford_apply hD (hY y) (hσ y)
  have hsq_eq : (fun y ↦ chiralClifford hD y (Y y) (chiralClifford hD y (Y y) (σ y))) =
      (fun y ↦ -(‖Y y‖ ^ 2 : ℝ)) • σ := by
    funext y
    change chiralClifford hD y (Y y) (chiralClifford hD y (Y y) (σ y)) = -(‖Y y‖ ^ 2) • σ y
    have h1 := DFunLike.congr_fun (chiralClifford_comp_self hD y (Y y)) (σ y)
    simpa only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply] using h1
  have hYY : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ⟪Y y, Y y⟫_ℝ) := fun y ↦
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun z : M ↦ TangentSpace I z)
      (hY y) (hY y)
  have hnorm_cd : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ -(‖Y y‖ ^ 2 : ℝ)) := by
    refine hYY.neg.congr fun y ↦ ?_
    simp
  have hleib := cov.isCovariantDerivativeOnUniv.leibniz
    ((hσ x).mdifferentiableAt (by simp))
    (hnorm_cd.mdifferentiableAt (by simp)) (mem_univ x)
  have hleib_pt := congrFun (congrArg DFunLike.coe hleib) u
  have hmv : mvfderiv I (fun y ↦ -(‖Y y‖ ^ 2 : ℝ)) x u =
      -(2 * ⟪(leviCivitaConnection I M) Y x u, Y x⟫_ℝ) := by
    have hlc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      (fun _ ↦ u) ((hY x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
    have hinner : (fun y ↦ -(‖Y y‖ ^ 2 : ℝ)) = fun y ↦ -⟪Y y, Y y⟫_ℝ := by
      funext y; simp
    rw [hinner, mvfderiv_fun_neg, neg_apply, hlc]
    dsimp only
    rw [real_inner_comm (Y x) ((leviCivitaConnection I M) Y x u)]
    ring
  rw [← hsq_eq] at hleib_pt
  have hcov_sq : cov (fun y ↦ chiralClifford hD y (Y y) (chiralClifford hD y (Y y) (σ y))) x u =
      -(‖Y x‖ ^ 2) • cov σ x u -
        (2 * ⟪(leviCivitaConnection I M) Y x u, Y x⟫_ℝ) • σ x := by
    rw [hleib_pt]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, hmv, neg_smul, neg_apply, sub_eq_add_neg]
  have hd1 := cliffordDefectR_apply hD cov hY hYσ x u
  have hd2 := cliffordDefectR_apply hD cov hY hσ x u
  have hc_sq_cov : chiralClifford hD x (Y x) (chiralClifford hD x (Y x) (cov σ x u)) =
      -(‖Y x‖ ^ 2) • cov σ x u := by
    have h1 := DFunLike.congr_fun (chiralClifford_comp_self hD x (Y x)) (cov σ x u)
    simpa [neg_smul] using h1
  have hanti_lc := DFunLike.congr_fun
    (chiralClifford_anticomm hD x ((leviCivitaConnection I M) Y x u) (Y x)) (σ x)
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply] at hanti_lc
  change cliffordDefectR hD cov x u (Y x) (chiralClifford hD x (Y x) (σ x)) +
    chiralClifford hD x (Y x) (cliffordDefectR hD cov x u (Y x) (σ x)) = 0
  rw [hd1, hd2, map_sub, map_sub]
  calc
    (cov (fun y ↦ chiralClifford hD y (Y y) (chiralClifford hD y (Y y) (σ y))) x u -
        chiralClifford hD x (Y x) (cov (fun y ↦ chiralClifford hD y (Y y) (σ y)) x u) -
        chiralClifford hD x ((leviCivitaConnection I M) Y x u) (chiralClifford hD x (Y x) (σ x))) +
      (chiralClifford hD x (Y x) (cov (fun y ↦ chiralClifford hD y (Y y) (σ y)) x u) -
        chiralClifford hD x (Y x) (chiralClifford hD x (Y x) (cov σ x u)) -
        chiralClifford hD x (Y x)
          (chiralClifford hD x ((leviCivitaConnection I M) Y x u) (σ x)))
      = (cov (fun y ↦ chiralClifford hD y (Y y) (chiralClifford hD y (Y y) (σ y))) x u -
          chiralClifford hD x (Y x) (chiralClifford hD x (Y x) (cov σ x u))) -
          (chiralClifford hD x ((leviCivitaConnection I M) Y x u)
              (chiralClifford hD x (Y x) (σ x)) +
            chiralClifford hD x (Y x)
              (chiralClifford hD x ((leviCivitaConnection I M) Y x u) (σ x))) := by abel
    _ = -((2 * ⟪(leviCivitaConnection I M) Y x u, Y x⟫_ℝ) • σ x) -
          (-(2 * ⟪(leviCivitaConnection I M) Y x u, Y x⟫_ℝ)) • σ x := by
          rw [hcov_sq, hc_sq_cov, hanti_lc]; simp [sub_eq_add_neg]
    _ = 0 := by simp [neg_smul]

private def casimirAeval (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (p : Polynomial ℝ) (T : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :
    (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x :=
  let _ : NormedAddCommGroup ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℂ ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    ContinuousLinearMap.toNormedSpace
  Polynomial.aeval ((cliffordCasimir hD x).restrictScalars ℝ) p T

/-- Lie-algebraic correction potential canceling the Clifford defect of `cov`. -/
def cliffordPotential (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ c • σ y) x v = c • cov σ x v)
    (x : M) (u : TangentSpace I x) :
    (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x :=
  cliffordDerivationPotential hD x (stdTangentBasisSpin o x) (cliffordDefect hD cov hC x u)

theorem cliffordPotential_props (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ c • σ y) x v = c • cov σ x v)
    (hχ : ∀ (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ spinChirality hD y (σ y)) x v = spinChirality hD x (cov σ x v))
    (x : M) (u : TangentSpace I x) :
    (spinChirality hD x).comp (cliffordPotential hD cov hC x u) =
        (cliffordPotential hD cov hC x u).comp (spinChirality hD x) ∧
      LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
        (cliffordPotential hD cov hC x u).toLinearMap = 0 ∧
      ∀ v : TangentSpace I x,
        cliffordPotential hD cov hC x u * chiralClifford hD x v -
          chiralClifford hD x v * cliffordPotential hD cov hC x u =
          cliffordDefect hD cov hC x u v :=
  clifford_inner_derivation hD x (stdTangentBasisSpin o x) (cliffordDefect hD cov hC x u)
    (cliffordDefect_odd hD cov hC hχ x u) (cliffordDefect_anti hD cov hC x u)

private lemma cliffordPotential_add (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ c • σ y) x v = c • cov σ x v)
    (x : M) (u₁ u₂ : TangentSpace I x) :
    cliffordPotential hD cov hC x (u₁ + u₂) =
      cliffordPotential hD cov hC x u₁ + cliffordPotential hD cov hC x u₂ := by
  let e := stdTangentBasisSpin o x
  let M_op : TangentSpace I x → (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x := fun u ↦
    -∑ a : Fin (4 * (k + 1)),
      (cliffordDefect hD cov hC x u (e a)).comp (chiralClifford hD x (e a))
  have hM : M_op (u₁ + u₂) = M_op u₁ + M_op u₂ := by
    simp only [M_op]
    rw [← neg_add]; congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← ContinuousLinearMap.add_comp]
    congr 1
    refine ContinuousLinearMap.ext fun s ↦ ?_
    change cliffordDefectR hD cov x (u₁ + u₂) (e a) s =
      cliffordDefectR hD cov x u₁ (e a) s + cliffordDefectR hD cov x u₂ (e a) s
    rw [map_add, add_apply, add_apply]
  have hlin : casimirAeval hD x (derivationPolyn k) (M_op u₁ + M_op u₂) =
      casimirAeval hD x (derivationPolyn k) (M_op u₁) +
        casimirAeval hD x (derivationPolyn k) (M_op u₂) := by
    let _ : NormedAddCommGroup ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let _ : NormedSpace ℂ ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
      ContinuousLinearMap.toNormedSpace
    exact map_add
      (Polynomial.aeval ((cliffordCasimir hD x).restrictScalars ℝ) (derivationPolyn k))
      (M_op u₁) (M_op u₂)
  dsimp only [cliffordPotential, casimirAeval]
  rw [cliffordDerivationPotential_def, cliffordDerivationPotential_def,
    cliffordDerivationPotential_def]
  change casimirAeval hD x (derivationPolyn k) (M_op (u₁ + u₂)) =
    casimirAeval hD x (derivationPolyn k) (M_op u₁) +
      casimirAeval hD x (derivationPolyn k) (M_op u₂)
  rw [hM, hlin]

private lemma cliffordPotential_smul (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ c • σ y) x v = c • cov σ x v)
    (x : M) (r : ℝ) (u : TangentSpace I x) :
    cliffordPotential hD cov hC x (r • u) =
      r • cliffordPotential hD cov hC x u := by
  let e := stdTangentBasisSpin o x
  let M_op : TangentSpace I x → (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x := fun w ↦
    -∑ a : Fin (4 * (k + 1)),
      (cliffordDefect hD cov hC x w (e a)).comp (chiralClifford hD x (e a))
  have hM : M_op (r • u) = r • M_op u := by
    simp only [M_op]
    rw [smul_neg]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← ContinuousLinearMap.smul_comp]
    congr 1
    refine ContinuousLinearMap.ext fun s ↦ ?_
    change cliffordDefectR hD cov x (r • u) (e a) s = r • cliffordDefectR hD cov x u (e a) s
    rw [map_smul, smul_apply, smul_apply]
  have hlin : casimirAeval hD x (derivationPolyn k) (r • M_op u) =
      r • casimirAeval hD x (derivationPolyn k) (M_op u) := by
    let _ : NormedAddCommGroup ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let _ : NormedSpace ℂ ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
      ContinuousLinearMap.toNormedSpace
    exact map_smul
      (Polynomial.aeval ((cliffordCasimir hD x).restrictScalars ℝ) (derivationPolyn k))
      r (M_op u)
  dsimp only [cliffordPotential, casimirAeval]
  rw [cliffordDerivationPotential_def, cliffordDerivationPotential_def]
  change casimirAeval hD x (derivationPolyn k) (M_op (r • u)) =
    r • casimirAeval hD x (derivationPolyn k) (M_op u)
  rw [hM, hlin]

private lemma contMDiffOn_casimirAeval (hD : IsChiralSpinDiracPair o Dpos Dneg)
    {U : Set M} (_hU : IsOpen U)
    (e : Fin (4 * (k + 1)) → Π y : M, TangentSpace I y)
    (he_cd : ∀ a y, y ∈ U → ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (T% (e a)) y)
    (b : ∀ y ∈ U, OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I y))
    (hb_coe : ∀ y (hy : y ∈ U) a, b y hy a = e a y)
    (p : Polynomial ℝ)
    (T : Π y : M, (Spos ×ᵇ Sneg) y →L[ℂ] (Spos ×ᵇ Sneg) y)
    (hT : ∀ {V : Set M}, IsOpen V → V ⊆ U → ∀ {σ : Π y : M, (Spos ×ᵇ Sneg) y},
      (∀ y ∈ V, ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z (σ z)) y) →
      ∀ y ∈ V, ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z (T z (σ z))) y)
    {V : Set M} (hV : IsOpen V) (hVU : V ⊆ U)
    {σ : Π y : M, (Spos ×ᵇ Sneg) y}
    (hσ : ∀ y ∈ V, ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z (σ z)) y)
    (y : M) (hy : y ∈ V) :
    ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z
        (casimirAeval hD z p (T z) (σ z))) y := by
  have hcas : ∀ (S : Π z : M, (Spos ×ᵇ Sneg) z →L[ℂ] (Spos ×ᵇ Sneg) z),
      (∀ {W : Set M}, IsOpen W → W ⊆ U → ∀ {τ : Π z : M, (Spos ×ᵇ Sneg) z},
        (∀ z ∈ W, ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun w ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) w (τ w)) z) →
        ∀ z ∈ W, ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun w ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) w (S w (τ w))) z) →
      ∀ {W : Set M}, IsOpen W → W ⊆ U → ∀ {τ : Π z : M, (Spos ×ᵇ Sneg) z},
        (∀ z ∈ W, ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun w ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) w (τ w)) z) →
        ∀ z ∈ W, ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun w ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) w
            (cliffordCasimir hD w (S w) (τ w))) z := by
    intro S hS W hW hWU τ hτ z hz
    have hsum_cd : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun w ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) w
          (∑ a : Fin (4 * (k + 1)),
            chiralClifford hD w (e a w) (S w (chiralClifford hD w (e a w) (τ w))))) z := by
      refine ContMDiffAt.sum_section fun a _ ↦ ?_
      have hc1 : ∀ w ∈ W, ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun q ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) q
            (chiralClifford hD q (e a q) (τ q))) w := fun w hw ↦
        contMDiffAt_chiralClifford_apply hD (he_cd a w (hWU hw)) (hτ w hw)
      have hc2 : ∀ w ∈ W, ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun q ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) q
            (S q (chiralClifford hD q (e a q) (τ q)))) w :=
        hS hW hWU hc1
      exact contMDiffAt_chiralClifford_apply hD (he_cd a z (hWU hz)) (hc2 z hz)
    refine hsum_cd.congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds hz] with w hw
    have hceq : cliffordCasimir hD w (S w) (τ w) =
        ∑ a : Fin (4 * (k + 1)),
          chiralClifford hD w (e a w) (S w (chiralClifford hD w (e a w) (τ w))) := by
      rw [cliffordCasimir_eq_sum hD w (b w (hWU hw)) (S w)]
      simp only [sum_apply, ContinuousLinearMap.comp_apply, hb_coe w (hWU hw)]
    rw [hceq]
  revert V hV hVU σ hσ y hy
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro V hV hVU σ hσ y hy
    have hadd := (ihp hV hVU hσ y hy).add_section (ihq hV hVU hσ y hy)
    refine hadd.congr_of_eventuallyEq ?_
    filter_upwards with w
    congr 1
    let _ : NormedAddCommGroup ((Spos ×ᵇ Sneg) w →L[ℂ] (Spos ×ᵇ Sneg) w) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let _ : NormedSpace ℂ ((Spos ×ᵇ Sneg) w →L[ℂ] (Spos ×ᵇ Sneg) w) :=
      ContinuousLinearMap.toNormedSpace
    change Polynomial.aeval ((cliffordCasimir hD w).restrictScalars ℝ) (p + q) (T w) (σ w) = _
    rw [map_add, add_apply]
    rfl
  | monomial n a =>
    intro V hV hVU σ hσ y hy
    have hpow : ∀ m, ∀ {W : Set M}, IsOpen W → W ⊆ U →
        ∀ {τ : Π z : M, (Spos ×ᵇ Sneg) z},
        (∀ z ∈ W, ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun w ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) w (τ w)) z) →
        ∀ z ∈ W, ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun w ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) w
            ((let _ : NormedAddCommGroup ((Spos ×ᵇ Sneg) w →L[ℂ] (Spos ×ᵇ Sneg) w) :=
                ContinuousLinearMap.toNormedAddCommGroup
              let _ : NormedSpace ℂ ((Spos ×ᵇ Sneg) w →L[ℂ] (Spos ×ᵇ Sneg) w) :=
                ContinuousLinearMap.toNormedSpace
              ((((cliffordCasimir hD w).restrictScalars ℝ) ^ m) (T w))) (τ w))) z := by
      intro m
      induction m with
      | zero =>
        intro W hW hWU τ hτ z hz
        have htr := hT hW hWU hτ z hz
        refine htr.congr_of_eventuallyEq ?_
        filter_upwards with w
        congr 1
      | succ m ihm =>
        intro W hW hWU τ hτ z hz
        have hc := hcas (fun w ↦
          let _ : NormedAddCommGroup ((Spos ×ᵇ Sneg) w →L[ℂ] (Spos ×ᵇ Sneg) w) :=
            ContinuousLinearMap.toNormedAddCommGroup
          let _ : NormedSpace ℂ ((Spos ×ᵇ Sneg) w →L[ℂ] (Spos ×ᵇ Sneg) w) :=
            ContinuousLinearMap.toNormedSpace
          (((cliffordCasimir hD w).restrictScalars ℝ) ^ m) (T w)) (ihm) hW hWU hτ z hz
        refine hc.congr_of_eventuallyEq ?_
        filter_upwards with w
        congr 1
        let _ : NormedAddCommGroup ((Spos ×ᵇ Sneg) w →L[ℂ] (Spos ×ᵇ Sneg) w) :=
          ContinuousLinearMap.toNormedAddCommGroup
        let _ : NormedSpace ℂ ((Spos ×ᵇ Sneg) w →L[ℂ] (Spos ×ᵇ Sneg) w) :=
          ContinuousLinearMap.toNormedSpace
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        rfl
    have hsm := (contMDiffAt_const (c := a)).smul_section (hpow n hV hVU hσ y hy)
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards with w
    congr 1
    let _ : NormedAddCommGroup ((Spos ×ᵇ Sneg) w →L[ℂ] (Spos ×ᵇ Sneg) w) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let _ : NormedSpace ℂ ((Spos ×ᵇ Sneg) w →L[ℂ] (Spos ×ᵇ Sneg) w) :=
      ContinuousLinearMap.toNormedSpace
    dsimp only [casimirAeval]
    change Polynomial.aeval ((cliffordCasimir hD w).restrictScalars ℝ)
      (Polynomial.monomial n a) (T w) (σ w) = _
    rw [Polynomial.aeval_monomial, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, smul_apply]
    rfl

/-- Smooth endomorphism-valued 1-form correcting `cov` to satisfy the Clifford Leibniz rule. -/
def cliffordCorr (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ c • σ y) x v = c • cov σ x v)
    (x : M) :
    (Spos ×ᵇ Sneg) x →L[ℝ] TangentSpace I x →L[ℝ] (Spos ×ᵇ Sneg) x :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ : FiniteDimensional ℝ ((Spos ×ᵇ Sneg) x) :=
    VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
  let f : (Spos ×ᵇ Sneg) x →ₗ[ℝ] TangentSpace I x →L[ℝ] (Spos ×ᵇ Sneg) x :=
    { toFun := fun s ↦ LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ -(cliffordPotential hD cov hC x u s)
          map_add' := fun u₁ u₂ ↦ by rw [cliffordPotential_add, add_apply, neg_add]
          map_smul' := fun r u ↦ by
            rw [cliffordPotential_smul, smul_apply, smul_neg, RingHom.id_apply] }
      map_add' := fun s₁ s₂ ↦ ContinuousLinearMap.ext fun u ↦ by
        change -(cliffordPotential hD cov hC x u (s₁ + s₂)) =
          -(cliffordPotential hD cov hC x u s₁) + -(cliffordPotential hD cov hC x u s₂)
        rw [map_add, neg_add]
      map_smul' := fun r s ↦ ContinuousLinearMap.ext fun u ↦ by
        change -(cliffordPotential hD cov hC x u (r • s)) =
          r • (-(cliffordPotential hD cov hC x u s))
        rw [(cliffordPotential hD cov hC x u).map_smul_of_tower, smul_neg] }
  f.toContinuousLinearMap

@[simp]
theorem cliffordCorr_apply (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ c • σ y) x v = c • cov σ x v)
    (x : M) (s : (Spos ×ᵇ Sneg) x) (u : TangentSpace I x) :
    cliffordCorr hD cov hC x s u = -(cliffordPotential hD cov hC x u s) := rfl

theorem contMDiff_cliffordCorr (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    [ContMDiffCovariantDerivative cov ∞]
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ c • σ y) x v = c • cov σ x v) :
    ContMDiff I (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] E →L[ℝ] (Fpos × Fneg))) ∞
      (fun x ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] E →L[ℝ] (Fpos × Fneg))
        (E := fun y ↦
          (Spos ×ᵇ Sneg) y →L[ℝ] TangentSpace I y →L[ℝ] (Spos ×ᵇ Sneg) y)
        x (cliffordCorr hD cov hC x)) := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : ∀ x, ContinuousAdd ((Spos ×ᵇ Sneg) x) := fun _ ↦ inferInstance
  let _ : ∀ x, ContinuousSMul ℝ ((Spos ×ᵇ Sneg) x) := fun _ ↦ inferInstance
  let _ : ∀ x, ContinuousAdd (TangentSpace I x →L[ℝ] (Spos ×ᵇ Sneg) x) :=
    fun _ ↦ ⟨continuous_add⟩
  let _ : ∀ x, ContinuousSMul ℝ (TangentSpace I x →L[ℝ] (Spos ×ᵇ Sneg) x) :=
    fun _ ↦ ⟨continuous_smul⟩
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := Spos ×ᵇ Sneg)
    (W := fun y ↦ TangentSpace I y →L[ℝ] (Spos ×ᵇ Sneg) y)
    (cliffordCorr hD cov hC)).2 fun σ hσ ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace I) (W := Spos ×ᵇ Sneg)
    (fun y ↦ cliffordCorr hD cov hC y (σ y))).2 fun X hX x₀ ↦ ?_
  obtain ⟨U, hU, hx₀U, e, heFr, heOn⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (n := ∞) (F := E)
      (V := fun y : M ↦ TangentSpace I y) x₀
  let idx : Fin (4 * (k + 1)) ≃ Fin (finrank ℝ E) :=
    (finCongr (by rw [← o.card_eq, Fintype.card_fin])).symm
  let e' : Fin (4 * (k + 1)) → Π y : M, TangentSpace I y := fun a y ↦ e (idx a) y
  have he'_cd : ∀ a y, y ∈ U → ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (T% (e' a)) y :=
    fun a y hy ↦ (heFr.contMDiffOn (idx a) y hy).contMDiffAt (hU.mem_nhds hy)
  have he'_on : ∀ y ∈ U, Orthonormal ℝ (fun a ↦ e' a y) := fun y hy ↦
    (heOn y hy).comp idx idx.injective
  let b : ∀ y ∈ U, OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I y) := fun y hy ↦
    have he_b : ⇑((heFr.toBasisAt hy).reindex idx.symm) = fun a ↦ e' a y :=
      funext fun a ↦ by simp [heFr.toBasisAt_coe, e']
    ((heFr.toBasisAt hy).reindex idx.symm).toOrthonormalBasis (he_b ▸ he'_on y hy)
  have hb_coe : ∀ y (hy : y ∈ U) a, b y hy a = e' a y := fun y hy a ↦ by
    simp [b, Module.Basis.coe_toOrthonormalBasis, heFr.toBasisAt_coe, e']
  let M_op : Π y : M, (Spos ×ᵇ Sneg) y →L[ℂ] (Spos ×ᵇ Sneg) y := fun y ↦
    -∑ a : Fin (4 * (k + 1)),
      (cliffordDefect hD cov hC y (X y) (e' a y)).comp (chiralClifford hD y (e' a y))
  have hM_cd : ∀ {V : Set M}, IsOpen V → V ⊆ U → ∀ {τ : Π y : M, (Spos ×ᵇ Sneg) y},
      (∀ y ∈ V, ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z (τ z)) y) →
      ∀ y ∈ V, ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z (M_op z (τ z))) y := by
    intro V hV hVU τ hτ y hy
    have hsum_cd : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z
          (∑ a : Fin (4 * (k + 1)),
            cliffordDefectR hD cov z (X z) (e' a z) (chiralClifford hD z (e' a z) (τ z)))) y := by
      refine ContMDiffAt.sum_section fun a _ ↦ ?_
      let _ : ∀ z, ContinuousAdd ((Spos ×ᵇ Sneg) z →L[ℝ] (Spos ×ᵇ Sneg) z) :=
        fun _ ↦ ⟨continuous_add⟩
      let _ : ∀ z, ContinuousSMul ℝ ((Spos ×ᵇ Sneg) z →L[ℝ] (Spos ×ᵇ Sneg) z) :=
        fun _ ↦ ⟨continuous_smul⟩
      have hcτ : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z
            (chiralClifford hD z (e' a z) (τ z))) y :=
        contMDiffAt_chiralClifford_apply hD (he'_cd a y (hVU hy)) (hτ y hy)
      exact ((((contMDiff_cliffordDefectR hD cov y).clm_bundle_apply
        (hX y)).clm_bundle_apply (he'_cd a y (hVU hy))).clm_bundle_apply hcτ)
    have hneg_cd := hsum_cd.neg_section
    refine hneg_cd.congr_of_eventuallyEq ?_
    filter_upwards with z
    congr 1
    simp only [M_op, neg_apply, sum_apply, ContinuousLinearMap.comp_apply]
    rfl
  have hcas := contMDiffOn_casimirAeval hD hU e' he'_cd b hb_coe (derivationPolyn k)
    M_op hM_cd hU Subset.rfl (fun y _ ↦ hσ y) x₀ hx₀U
  have hneg := hcas.neg_section
  refine hneg.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx₀U] with y hy
  congr 1
  have heq_pot : casimirAeval hD y (derivationPolyn k) (M_op y) =
      cliffordPotential hD cov hC y (X y) := by
    have h := cliffordDerivationPotential_eq hD y (b y hy) (stdTangentBasisSpin o y)
      (cliffordDefect hD cov hC y (X y))
    dsimp only [cliffordPotential, casimirAeval]
    rw [cliffordDerivationPotential_def] at h
    rw [← h]
    congr 1
    simp [M_op, hb_coe y hy]
  change -(cliffordPotential hD cov hC y (X y) (σ y)) =
    -(casimirAeval hD y (derivationPolyn k) (M_op y) (σ y))
  rw [heq_pot]

/-- Covariant derivative corrected by `cliffordCorr` so that it satisfies the Clifford
Leibniz rule. -/
def cliffordLeibnizConnection (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ c • σ y) x v = c • cov σ x v) :
    CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg) :=
  cov.addOneForm (cliffordCorr hD cov hC)

theorem cliffordLeibnizConnection_contMDiff (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    [ContMDiffCovariantDerivative cov ∞]
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ c • σ y) x v = c • cov σ x v) :
    ContMDiffCovariantDerivative (cliffordLeibnizConnection hD cov hC) ∞ :=
  contMDiffCovariantDerivative_addOneForm cov (cliffordCorr hD cov hC)
    (contMDiff_cliffordCorr hD cov hC)

theorem cliffordLeibnizConnection_complex_smul (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ c • σ y) x v = c • cov σ x v)
    (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)))
    (x : M) (v : TangentSpace I x) :
    cliffordLeibnizConnection hD cov hC (fun y ↦ c • σ y) x v =
      c • cliffordLeibnizConnection hD cov hC σ x v := by
  change cov (fun y ↦ c • σ y) x v + cliffordCorr hD cov hC x (c • σ x) v =
    c • (cov σ x v + cliffordCorr hD cov hC x (σ x) v)
  rw [hC c σ hσ x v, cliffordCorr_apply, cliffordCorr_apply,
    (cliffordPotential hD cov hC x v).map_smul, smul_add, smul_neg]

theorem cliffordLeibnizConnection_comm_chirality (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ c • σ y) x v = c • cov σ x v)
    (hχ : ∀ (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ spinChirality hD y (σ y)) x v = spinChirality hD x (cov σ x v))
    (σ : Π y : M, (Spos ×ᵇ Sneg) y)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)))
    (x : M) (v : TangentSpace I x) :
    cliffordLeibnizConnection hD cov hC (fun y ↦ spinChirality hD y (σ y)) x v =
      spinChirality hD x (cliffordLeibnizConnection hD cov hC σ x v) := by
  change cov (fun y ↦ spinChirality hD y (σ y)) x v +
      cliffordCorr hD cov hC x (spinChirality hD x (σ x)) v =
    spinChirality hD x (cov σ x v + cliffordCorr hD cov hC x (σ x) v)
  rw [hχ σ hσ x v, cliffordCorr_apply, cliffordCorr_apply, map_add, map_neg]
  have hc := DFunLike.congr_fun (cliffordPotential_props hD cov hC hχ x v).1 (σ x)
  simp only [ContinuousLinearMap.comp_apply] at hc
  rw [hc]

theorem cliffordLeibnizConnection_leibniz (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ c • σ y) x v = c • cov σ x v)
    (hχ : ∀ (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ spinChirality hD y (σ y)) x v = spinChirality hD x (cov σ x v))
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    {σ : Π y : M, (Spos ×ᵇ Sneg) y}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)))
    (x : M) (u : TangentSpace I x) :
    cliffordLeibnizConnection hD cov hC (fun y ↦ chiralClifford hD y (Y y) (σ y)) x u =
      chiralClifford hD x ((leviCivitaConnection I M) Y x u) (σ x) +
        chiralClifford hD x (Y x) (cliffordLeibnizConnection hD cov hC σ x u) := by
  change cov (fun y ↦ chiralClifford hD y (Y y) (σ y)) x u +
      cliffordCorr hD cov hC x (chiralClifford hD x (Y x) (σ x)) u =
    chiralClifford hD x ((leviCivitaConnection I M) Y x u) (σ x) +
      chiralClifford hD x (Y x) (cov σ x u + cliffordCorr hD cov hC x (σ x) u)
  have hdef := cliffordDefectR_apply hD cov hY hσ x u
  have hcomm := DFunLike.congr_fun ((cliffordPotential_props hD cov hC hχ x u).2.2 (Y x)) (σ x)
  change (cliffordPotential hD cov hC x u (chiralClifford hD x (Y x) (σ x)) -
      chiralClifford hD x (Y x) (cliffordPotential hD cov hC x u (σ x))) =
    cliffordDefectR hD cov x u (Y x) (σ x) at hcomm
  rw [hdef] at hcomm
  rw [cliffordCorr_apply, cliffordCorr_apply, map_add, map_neg]
  have hs : cov (fun y ↦ chiralClifford hD y (Y y) (σ y)) x u -
        cliffordPotential hD cov hC x u (chiralClifford hD x (Y x) (σ x)) =
      chiralClifford hD x ((leviCivitaConnection I M) Y x u) (σ x) +
        (chiralClifford hD x (Y x) (cov σ x u) -
          chiralClifford hD x (Y x) (cliffordPotential hD cov hC x u (σ x))) := by
    have h2 : cov (fun y ↦ chiralClifford hD y (Y y) (σ y)) x u =
        cliffordPotential hD cov hC x u (chiralClifford hD x (Y x) (σ x)) -
        chiralClifford hD x (Y x) (cliffordPotential hD cov hC x u (σ x)) +
        chiralClifford hD x ((leviCivitaConnection I M) Y x u) (σ x) +
        chiralClifford hD x (Y x) (cov σ x u) :=
      eq_add_of_sub_eq (eq_add_of_sub_eq hcomm.symm)
    rw [h2]
    abel
  simpa only [sub_eq_add_neg] using hs

theorem cliffordLeibnizConnection_leibnizOn (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ c • σ y) x v = c • cov σ x v)
    (hχ : ∀ (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ x v, cov (fun y ↦ spinChirality hD y (σ y)) x v = spinChirality hD x (cov σ x v))
    (W : Set M) (hW : IsOpen W)
    (Y : Π y : M, TangentSpace I y) (σ : Π y : M, (Spos ×ᵇ Sneg) y)
    (hY : CMDiff[W] ∞ (fun y ↦ (TotalSpace.mk' E y (Y y) : TangentBundle I M)))
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) W)
    (x : M) (hx : x ∈ W) (u : TangentSpace I x) :
    cliffordLeibnizConnection hD cov hC (fun y ↦ chiralClifford hD y (Y y) (σ y)) x u =
      chiralClifford hD x ((leviCivitaConnection I M) Y x u) (σ x) +
        chiralClifford hD x (Y x) (cliffordLeibnizConnection hD cov hC σ x u) := by
  let cov₁ := cliffordLeibnizConnection hD cov hC
  obtain ⟨ρ, hρsupp, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (hW.mem_nhds hx)).mem_iff.mp
      (hW.mem_nhds hx)
  let _ : DecidablePred (· ∈ W) := fun y ↦ Classical.propDecidable (y ∈ W)
  let Y' : Π y : M, TangentSpace I y := fun y ↦ if y ∈ W then ρ y • Y y else 0
  let σ' : Π y : M, (Spos ×ᵇ Sneg) y := fun y ↦ if y ∈ W then ρ y • σ y else 0
  have hY' : CMDiff ∞ (T% Y') := by
    have hg := ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hW hρsupp hY
    refine hg.congr fun y ↦ congrArg (TotalSpace.mk' E y) ?_
    by_cases hy : y ∈ W
    · simp [Y', hy]
    · have hρ0 : ρ y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hρsupp h))
      simp [Y', hy, hρ0]
  have hσ' : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ' y)) := by
    have hg := ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hW hρsupp hσ
    refine hg.congr fun y ↦ congrArg (TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y) ?_
    by_cases hy : y ∈ W
    · simp [σ', hy]
    · have hρ0 : ρ y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hρsupp h))
      simp [σ', hy, hρ0]
  have hnear : ∀ᶠ y in 𝓝 x, ρ y = 1 ∧ y ∈ W := ρ.eventuallyEq_one.and (hW.mem_nhds hx)
  have hY_ev : ∀ᶠ y in 𝓝 x, Y y = Y' y := hnear.mono fun y ⟨hρy, hyW⟩ ↦ by
    simp only [Y', hyW, ↓reduceIte, hρy, one_smul]
  have hσ_ev : ∀ᶠ y in 𝓝 x, σ y = σ' y := hnear.mono fun y ⟨hρy, hyW⟩ ↦ by
    simp only [σ', hyW, ↓reduceIte, hρy, one_smul]
  have hcYσ_ev : ∀ᶠ y in 𝓝 x, chiralClifford hD y (Y y) (σ y) =
      chiralClifford hD y (Y' y) (σ' y) :=
    hnear.mono fun y ⟨hρy, hyW⟩ ↦ by
      simp only [Y', σ', hyW, ↓reduceIte, hρy, one_smul]
  have hY_md : MDiffAt (T% Y) x :=
    ((hY x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hσ_md : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) x :=
    ((hσ x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcYσ_md : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
        (chiralClifford hD y (Y y) (σ y))) x :=
    (contMDiffAt_chiralClifford_apply hD ((hY x hx).contMDiffAt (hW.mem_nhds hx))
      ((hσ x hx).contMDiffAt (hW.mem_nhds hx))).mdifferentiableAt (by simp)
  have h1 := congrFun (congrArg DFunLike.coe
    (cov₁.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hcYσ_md
      ((contMDiffAt_chiralClifford_apply hD (hY' x) (hσ' x)).mdifferentiableAt (by simp))
      Filter.univ_mem hcYσ_ev)) u
  have h2 := congrFun (congrArg DFunLike.coe
    ((leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hY_md
      ((hY' x).mdifferentiableAt (by simp)) Filter.univ_mem hY_ev)) u
  have h3 := congrFun (congrArg DFunLike.coe
    (cov₁.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ_md
      ((hσ' x).mdifferentiableAt (by simp)) Filter.univ_mem hσ_ev)) u
  have hYx : Y x = Y' x := hY_ev.self_of_nhds
  have hσx : σ x = σ' x := hσ_ev.self_of_nhds
  dsimp only [cov₁] at h1 h3 ⊢
  rw [h1, h2, h3, hYx, hσx]
  exact cliffordLeibnizConnection_leibniz hD cov hC hχ hY' hσ' x u

private theorem prodCovariantDerivative_curvatureTensor_comm_chiralClifford
    (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (covPos : CovariantDerivative I Fpos Spos)
    (covNeg : CovariantDerivative I Fneg Sneg)
    [ContMDiffCovariantDerivative covPos ∞]
    [ContMDiffCovariantDerivative covNeg ∞]
    (hRpos : ∀ (x : M) (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
      (u v : TangentSpace I x),
      covPos.curvatureTensor x u v =
        (1 / 4 : ℝ) • ∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
          ⟪(leviCivitaConnection I M).curvatureTensor x u v (e a), e b⟫_ℝ •
            (tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x
                BoundarylessManifold.isInteriorPoint (e a)).comp
              (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x
                BoundarylessManifold.isInteriorPoint (e b)))
    (hRneg : ∀ (x : M) (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
      (u v : TangentSpace I x),
      covNeg.curvatureTensor x u v =
        (1 / 4 : ℝ) • ∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
          ⟪(leviCivitaConnection I M).curvatureTensor x u v (e a), e b⟫_ℝ •
            (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x
                BoundarylessManifold.isInteriorPoint (e a)).comp
              (tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x
                BoundarylessManifold.isInteriorPoint (e b)))
    (x : M) (u v w : TangentSpace I x) (s : (Spos ×ᵇ Sneg) x) :
    (prodCovariantDerivative covPos covNeg).curvatureTensor x u v (chiralClifford hD x w s) -
        chiralClifford hD x w ((prodCovariantDerivative covPos covNeg).curvatureTensor x u v s) =
      chiralClifford hD x ((leviCivitaConnection I M).curvatureTensor x u v w) s := by
  let e := stdTangentBasisSpin o x
  let R := (leviCivitaConnection I M).curvatureTensor x u v
  have hcurv := fun t ↦
    prodCovariantDerivative_curvatureTensor_spin hD covPos covNeg hRpos hRneg x e u v t
  have hcomm_pair (a b : Fin (4 * (k + 1))) :
      (chiralClifford hD x (e a)).comp (chiralClifford hD x (e b)) * chiralClifford hD x w -
        chiralClifford hD x w * (chiralClifford hD x (e a)).comp (chiralClifford hD x (e b)) =
      (2 * ⟪e a, w⟫_ℝ) • chiralClifford hD x (e b) -
        (2 * ⟪e b, w⟫_ℝ) • chiralClifford hD x (e a) := by
    have hbw := chiralClifford_anticomm hD x (e b) w
    have haw := chiralClifford_anticomm hD x (e a) w
    have hbw' : (chiralClifford hD x (e b)).comp (chiralClifford hD x w) =
        -((chiralClifford hD x w).comp (chiralClifford hD x (e b))) +
          (-(2 * ⟪e b, w⟫_ℝ)) • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) :=
      eq_neg_add_of_add_eq (by rw [add_comm]; exact hbw)
    have haw' : (chiralClifford hD x (e a)).comp (chiralClifford hD x w) =
        -((chiralClifford hD x w).comp (chiralClifford hD x (e a))) +
          (-(2 * ⟪e a, w⟫_ℝ)) • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) :=
      eq_neg_add_of_add_eq (by rw [add_comm]; exact haw)
    refine ContinuousLinearMap.ext fun t ↦ ?_
    change chiralClifford hD x (e a) (chiralClifford hD x (e b) (chiralClifford hD x w t)) -
      chiralClifford hD x w (chiralClifford hD x (e a) (chiralClifford hD x (e b) t)) =
      (2 * ⟪e a, w⟫_ℝ) • chiralClifford hD x (e b) t -
        (2 * ⟪e b, w⟫_ℝ) • chiralClifford hD x (e a) t
    have h1 := DFunLike.congr_fun hbw' t
    have h2 := DFunLike.congr_fun haw' (chiralClifford hD x (e b) t)
    simp only [ContinuousLinearMap.comp_apply, add_apply, neg_apply, smul_apply,
      ContinuousLinearMap.id_apply] at h1 h2
    rw [h1, map_add, map_neg, ContinuousLinearMap.map_smul_of_tower, h2]
    simp only [neg_add, neg_neg, neg_smul]
    abel
  have hskew : ∀ a b : Fin (4 * (k + 1)),
      ⟪R (e a), e b⟫_ℝ = -⟪e a, R (e b)⟫_ℝ := fun a b ↦
    (isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg x u v (e a) (e b)
  have hsum_lhs :
      (prodCovariantDerivative covPos covNeg).curvatureTensor x u v (chiralClifford hD x w s) -
        chiralClifford hD x w ((prodCovariantDerivative covPos covNeg).curvatureTensor x u v s) =
      ((1 / 4 : ℝ) • ∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
        ⟪R (e a), e b⟫_ℝ •
          ((2 * ⟪e a, w⟫_ℝ) • chiralClifford hD x (e b) -
            (2 * ⟪e b, w⟫_ℝ) • chiralClifford hD x (e a))) s := by
    rw [hcurv (chiralClifford hD x w s), hcurv s]
    simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.map_smul_of_tower, map_sum, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hc := DFunLike.congr_fun (hcomm_pair a b) s
    simpa only [sub_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      smul_apply] using congrArg (⟪R (e a), e b⟫_ℝ • ·) hc
  rw [hsum_lhs]
  have ht1 : (∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
      ⟪R (e a), e b⟫_ℝ • ((2 * ⟪e a, w⟫_ℝ) • chiralClifford hD x (e b))) =
      (2 : ℝ) • chiralClifford hD x (R w) := by
    rw [Finset.sum_comm]
    have hrow : ∀ b : Fin (4 * (k + 1)),
        (∑ a : Fin (4 * (k + 1)),
          ⟪R (e a), e b⟫_ℝ • ((2 * ⟪e a, w⟫_ℝ) • chiralClifford hD x (e b))) =
        (2 : ℝ) • (⟪R w, e b⟫_ℝ • chiralClifford hD x (e b)) := fun b ↦ by
      simp_rw [smul_smul, ← Finset.sum_smul]
      congr 1
      have hparse : ∑ a : Fin (4 * (k + 1)), ⟪R (e a), e b⟫_ℝ * (2 * ⟪e a, w⟫_ℝ) =
          2 * (-⟪w, R (e b)⟫_ℝ) := by
        calc ∑ a, ⟪R (e a), e b⟫_ℝ * (2 * ⟪e a, w⟫_ℝ)
            = 2 * ∑ a, -(⟪e a, w⟫_ℝ * ⟪e a, R (e b)⟫_ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [hskew a b]; ring
          _ = 2 * -∑ a, ⟪e a, w⟫_ℝ * ⟪e a, R (e b)⟫_ℝ := by
                rw [Finset.sum_neg_distrib]
          _ = 2 * -⟪w, R (e b)⟫_ℝ := by
                have hp := e.sum_inner_mul_inner w (R (e b))
                simp_rw [real_inner_comm (e _) w] at hp
                rw [hp]
      rw [hparse]
      have hsw : -⟪w, R (e b)⟫_ℝ = ⟪R w, e b⟫_ℝ :=
        ((isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg
          x u v w (e b)).symm
      rw [hsw]
    simp_rw [hrow, ← Finset.smul_sum]
    congr 1
    have hrepr : R w = ∑ b : Fin (4 * (k + 1)), ⟪R w, e b⟫_ℝ • e b := by
      conv_lhs => rw [← e.sum_repr (R w)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [e.repr_apply_apply, real_inner_comm]
    conv_rhs => rw [hrepr]
    rw [map_sum]
    simp_rw [ContinuousLinearMap.map_smul_of_tower]
  have ht2 : (∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
      ⟪R (e a), e b⟫_ℝ • ((2 * ⟪e b, w⟫_ℝ) • chiralClifford hD x (e a))) =
      -((2 : ℝ) • chiralClifford hD x (R w)) := by
    have hrow : ∀ a : Fin (4 * (k + 1)),
        (∑ b : Fin (4 * (k + 1)),
          ⟪R (e a), e b⟫_ℝ • ((2 * ⟪e b, w⟫_ℝ) • chiralClifford hD x (e a))) =
        -((2 : ℝ) • (⟪R w, e a⟫_ℝ • chiralClifford hD x (e a))) := fun a ↦ by
      simp_rw [smul_smul, ← Finset.sum_smul]
      rw [← neg_smul]
      congr 1
      have hparse : ∑ b : Fin (4 * (k + 1)), ⟪R (e a), e b⟫_ℝ * (2 * ⟪e b, w⟫_ℝ) =
          -(2 * ⟪R w, e a⟫_ℝ) := by
        calc ∑ b, ⟪R (e a), e b⟫_ℝ * (2 * ⟪e b, w⟫_ℝ)
            = 2 * ∑ b, ⟪R (e a), e b⟫_ℝ * ⟪e b, w⟫_ℝ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ ↦ by ring
          _ = 2 * ⟪R (e a), w⟫_ℝ := by rw [e.sum_inner_mul_inner]
          _ = -(2 * ⟪R w, e a⟫_ℝ) := by
                dsimp only [R]
                rw [(isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg
                  x u v (e a) w,
                  real_inner_comm (e a) (((leviCivitaConnection I M).curvatureTensor x u v) w)]
                ring
      rw [hparse]
    simp_rw [hrow, Finset.sum_neg_distrib, ← Finset.smul_sum]
    congr 2
    have hrepr : R w = ∑ a : Fin (4 * (k + 1)), ⟪R w, e a⟫_ℝ • e a := by
      conv_lhs => rw [← e.sum_repr (R w)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [e.repr_apply_apply, real_inner_comm]
    conv_rhs => rw [hrepr]
    rw [map_sum]
    simp_rw [ContinuousLinearMap.map_smul_of_tower]
  have hsplit : (∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
      ⟪R (e a), e b⟫_ℝ •
        ((2 * ⟪e a, w⟫_ℝ) • chiralClifford hD x (e b) -
          (2 * ⟪e b, w⟫_ℝ) • chiralClifford hD x (e a))) =
      (4 : ℝ) • chiralClifford hD x (R w) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ht1, ht2, sub_neg_eq_add]
    rw [← add_smul]
    norm_num
  rw [hsplit, smul_smul]
  norm_num
  rfl

private theorem trace_clm_comp_comm {W : Type*} [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [Module.Finite ℂ W] (P Q : W →L[ℂ] W) :
    LinearMap.trace ℂ W (P.comp Q).toLinearMap =
      LinearMap.trace ℂ W (Q.comp P).toLinearMap := by
  change LinearMap.trace ℂ W (P.toLinearMap ∘ₗ Q.toLinearMap) =
    LinearMap.trace ℂ W (Q.toLinearMap ∘ₗ P.toLinearMap)
  exact LinearMap.trace_comp_comm' Q.toLinearMap P.toLinearMap

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem curvatureTensor_addOneForm_trace_zero
    (cov₀ : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    [ContMDiffCovariantDerivative cov₀ ∞]
    (hC₀ : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ y w, cov₀ (fun z ↦ c • σ z) y w = c • cov₀ σ y w)
    (A : Π y : M, (Spos ×ᵇ Sneg) y →L[ℝ] TangentSpace I y →L[ℝ] (Spos ×ᵇ Sneg) y)
    (hA_sm : ContMDiff I (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] E →L[ℝ] (Fpos × Fneg))) ∞
      (fun x ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] E →L[ℝ] (Fpos × Fneg))
        (E := fun y ↦
          (Spos ×ᵇ Sneg) y →L[ℝ] TangentSpace I y →L[ℝ] (Spos ×ᵇ Sneg) y)
        x (A x)))
    (T : Π y : M, TangentSpace I y → (Spos ×ᵇ Sneg) y →L[ℂ] (Spos ×ᵇ Sneg) y)
    (hAT : ∀ y s v, A y s v = T y v s)
    (hT_tr : ∀ y v, ∀ [FiniteDimensional ℂ ((Spos ×ᵇ Sneg) y)],
      LinearMap.trace ℂ ((Spos ×ᵇ Sneg) y) (T y v).toLinearMap = 0)
    (x : M) (u v : TangentSpace I x)
    (Δ : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x)
    (hΔ : ∀ s, Δ s = (let _ : ContMDiffCovariantDerivative (cov₀.addOneForm A) ∞ :=
        contMDiffCovariantDerivative_addOneForm cov₀ A hA_sm
      (cov₀.addOneForm A).curvatureTensor x u v s - cov₀.curvatureTensor x u v s)) :
    let _ : FiniteDimensional ℂ ((Spos ×ᵇ Sneg) x) :=
      VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
    LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) Δ.toLinearMap = 0 := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : FiniteDimensional ℝ ((Spos ×ᵇ Sneg) x) :=
    VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
  let _ : FiniteDimensional ℂ ((Spos ×ᵇ Sneg) x) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
  let _ : ContMDiffCovariantDerivative (cov₀.addOneForm A) ∞ :=
    contMDiffCovariantDerivative_addOneForm cov₀ A hA_sm
  obtain ⟨X, hX, hu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  subst hu hv
  let T_Y : Π y : M, (Spos ×ᵇ Sneg) y →L[ℂ] (Spos ×ᵇ Sneg) y := fun y ↦ T y (Y y)
  let T_X : Π y : M, (Spos ×ᵇ Sneg) y →L[ℂ] (Spos ×ᵇ Sneg) y := fun y ↦ T y (X y)
  let T_br : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x :=
    T x (VectorField.mlieBracket I X Y x)
  have hT_Y_sm : ContMDiff I (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] (Fpos × Fneg))) ∞
      (fun y ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg))
        (E := fun z ↦ (Spos ×ᵇ Sneg) z →L[ℝ] (Spos ×ᵇ Sneg) z)
        y ((T_Y y).restrictScalars ℝ)) := by
    let _ : ∀ z, ContinuousAdd ((Spos ×ᵇ Sneg) z) := fun _ ↦ inferInstance
    let _ : ∀ z, ContinuousSMul ℝ ((Spos ×ᵇ Sneg) z) := fun _ ↦ inferInstance
    refine (TauCeti.Manifold.contMDiff_hom_iff (V := Spos ×ᵇ Sneg) (W := Spos ×ᵇ Sneg)
      (fun y ↦ (T_Y y).restrictScalars ℝ)).2 fun σ hσ y ↦ ?_
    exact (((hA_sm y).clm_bundle_apply (hσ y)).clm_bundle_apply
      (hY y)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
        congrArg (TotalSpace.mk' (Fpos × Fneg) z) (hAT z (σ z) (Y z)).symm)
  have hT_X_sm : ContMDiff I (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] (Fpos × Fneg))) ∞
      (fun y ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg))
        (E := fun z ↦ (Spos ×ᵇ Sneg) z →L[ℝ] (Spos ×ᵇ Sneg) z)
        y ((T_X y).restrictScalars ℝ)) := by
    let _ : ∀ z, ContinuousAdd ((Spos ×ᵇ Sneg) z) := fun _ ↦ inferInstance
    let _ : ∀ z, ContinuousSMul ℝ ((Spos ×ᵇ Sneg) z) := fun _ ↦ inferInstance
    refine (TauCeti.Manifold.contMDiff_hom_iff (V := Spos ×ᵇ Sneg) (W := Spos ×ᵇ Sneg)
      (fun y ↦ (T_X y).restrictScalars ℝ)).2 fun σ hσ y ↦ ?_
    exact (((hA_sm y).clm_bundle_apply (hσ y)).clm_bundle_apply
      (hX y)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
        congrArg (TotalSpace.mk' (Fpos × Fneg) z) (hAT z (σ z) (X z)).symm)
  have hT_Y_tr : ∀ y : M, ∀ [FiniteDimensional ℂ ((Spos ×ᵇ Sneg) y)],
      LinearMap.trace ℂ ((Spos ×ᵇ Sneg) y) (T_Y y).toLinearMap = 0 := fun y _ ↦
    hT_tr y (Y y)
  have hT_X_tr : ∀ y : M, ∀ [FiniteDimensional ℂ ((Spos ×ᵇ Sneg) y)],
      LinearMap.trace ℂ ((Spos ×ᵇ Sneg) y) (T_X y).toLinearMap = 0 := fun y _ ↦
    hT_tr y (X y)
  have hT_br_tr : LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) T_br.toLinearMap = 0 :=
    hT_tr x (VectorField.mlieBracket I X Y x)
  have hhom_C (S : Π y : M, (Spos ×ᵇ Sneg) y →L[ℂ] (Spos ×ᵇ Sneg) y)
      (hS : ContMDiff I (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] (Fpos × Fneg))) ∞
        (fun y ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg))
          (E := fun z ↦ (Spos ×ᵇ Sneg) z →L[ℝ] (Spos ×ᵇ Sneg) z)
          y ((S y).restrictScalars ℝ)))
      (w : TangentSpace I x) :
      ∀ c : ℂ, ∀ s : (Spos ×ᵇ Sneg) x,
        cov₀.hom cov₀ (fun y ↦ (S y).restrictScalars ℝ) x w (c • s) =
          c • cov₀.hom cov₀ (fun y ↦ (S y).restrictScalars ℝ) x w s := fun c s ↦ by
    obtain ⟨σ, hσ, rfl⟩ :=
      FiberBundle.exists_contMDiff_section_eq I (Fpos × Fneg) (V := Spos ×ᵇ Sneg) ∞ s
    have hσc : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (c • σ y)) :=
      fun y ↦ contMDiffAt_real_complex_section contMDiffAt_const (hσ y)
    rw [cov₀.hom_apply cov₀ ((hS x).mdifferentiableAt (by simp))
        ((hσc x).mdifferentiableAt (by simp)) w,
      cov₀.hom_apply cov₀ ((hS x).mdifferentiableAt (by simp))
        ((hσ x).mdifferentiableAt (by simp)) w]
    have hS_sm : (fun y ↦ (S y).restrictScalars ℝ (c • σ y)) = fun y ↦ c • S y (σ y) :=
      funext fun y ↦ (S y).map_smul c (σ y)
    have hSσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (S y (σ y))) := fun y ↦
      ((hS y).clm_bundle_apply (hσ y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    change cov₀ (fun y ↦ (S y).restrictScalars ℝ (c • σ y)) x w -
        S x (cov₀ (fun y ↦ c • σ y) x w) =
      c • (cov₀ (fun y ↦ (S y).restrictScalars ℝ (σ y)) x w - S x (cov₀ σ x w))
    rw [hS_sm, hC₀ c _ hSσ x w, hC₀ c σ hσ x w, (S x).map_smul, smul_sub]
    rfl
  let B₁ : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x :=
    LinearMap.toContinuousLinearMap
      { toFun := fun s ↦ cov₀.hom cov₀ (fun y ↦ (T_Y y).restrictScalars ℝ) x (X x) s
        map_add' := fun s₁ s₂ ↦ map_add _ s₁ s₂
        map_smul' := fun c s ↦ hhom_C T_Y hT_Y_sm (X x) c s }
  let B₂ : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x :=
    LinearMap.toContinuousLinearMap
      { toFun := fun s ↦ cov₀.hom cov₀ (fun y ↦ (T_X y).restrictScalars ℝ) x (Y x) s
        map_add' := fun s₁ s₂ ↦ map_add _ s₁ s₂
        map_smul' := fun c s ↦ hhom_C T_X hT_X_sm (Y x) c s }
  have hB₁_tr : LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) B₁.toLinearMap = 0 :=
    trace_hom_complex_eq_zero cov₀ (fun c σ y w hσ ↦ hC₀ c σ hσ y w) hT_Y_sm hT_Y_tr
      x (X x) B₁ (fun _ ↦ rfl)
  have hB₂_tr : LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) B₂.toLinearMap = 0 :=
    trace_hom_complex_eq_zero cov₀ (fun c σ y w hσ ↦ hC₀ c σ hσ y w) hT_X_sm hT_X_tr
      x (Y x) B₂ (fun _ ↦ rfl)
  have hΔ_eq : Δ = B₁ - B₂ - T_br + ((T_X x).comp (T_Y x) - (T_Y x).comp (T_X x)) := by
    refine ContinuousLinearMap.ext fun s ↦ ?_
    obtain ⟨σ, hσ, rfl⟩ :=
      FiberBundle.exists_contMDiff_section_eq I (Fpos × Fneg) (V := Spos ×ᵇ Sneg) ∞ s
    rw [hΔ (σ x)]
    dsimp only
    rw [(cov₀.addOneForm A).curvatureTensor_apply x hX hY hσ,
      cov₀.curvatureTensor_apply x hX hY hσ]
    have hXσ : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (cov₀ σ y (X y))) x :=
      ((cov₀.contMDiff_apply hX hσ) x).mdifferentiableAt (by simp)
    have hYσ : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (cov₀ σ y (Y y))) x :=
      ((cov₀.contMDiff_apply hY hσ) x).mdifferentiableAt (by simp)
    have hAX : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (A y (σ y) (X y))) x :=
      (((hA_sm x).clm_bundle_apply (hσ x)).clm_bundle_apply (hX x)).mdifferentiableAt (by simp)
    have hAY : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (A y (σ y) (Y y))) x :=
      (((hA_sm x).clm_bundle_apply (hσ x)).clm_bundle_apply (hY x)).mdifferentiableAt (by simp)
    have hadd := CovariantDerivative.curvatureOperator_addOneForm cov₀ A hXσ hYσ hAX hAY
    rw [hadd]
    have hB₁_s : B₁ (σ x) =
        cov₀ (fun y ↦ A y (σ y) (Y y)) x (X x) - A x (cov₀ σ x (X x)) (Y x) := by
      change cov₀.hom cov₀ (fun y ↦ (T_Y y).restrictScalars ℝ) x (X x) (σ x) = _
      rw [cov₀.hom_apply cov₀ ((hT_Y_sm x).mdifferentiableAt (by simp))
        ((hσ x).mdifferentiableAt (by simp)) (X x)]
      have hfun : (fun y ↦ (T_Y y).restrictScalars ℝ (σ y)) = fun y ↦ A y (σ y) (Y y) :=
        funext fun y ↦ (hAT y (σ y) (Y y)).symm
      rw [hfun]
      change cov₀ (fun y ↦ A y (σ y) (Y y)) x (X x) -
          (T x (Y x)) (cov₀ σ x (X x)) = _
      rw [← hAT x (cov₀ σ x (X x)) (Y x)]
    have hB₂_s : B₂ (σ x) =
        cov₀ (fun y ↦ A y (σ y) (X y)) x (Y x) - A x (cov₀ σ x (Y x)) (X x) := by
      change cov₀.hom cov₀ (fun y ↦ (T_X y).restrictScalars ℝ) x (Y x) (σ x) = _
      rw [cov₀.hom_apply cov₀ ((hT_X_sm x).mdifferentiableAt (by simp))
        ((hσ x).mdifferentiableAt (by simp)) (Y x)]
      have hfun : (fun y ↦ (T_X y).restrictScalars ℝ (σ y)) = fun y ↦ A y (σ y) (X y) :=
        funext fun y ↦ (hAT y (σ y) (X y)).symm
      rw [hfun]
      change cov₀ (fun y ↦ A y (σ y) (X y)) x (Y x) -
          (T x (X x)) (cov₀ σ x (Y x)) = _
      rw [← hAT x (cov₀ σ x (Y x)) (X x)]
    have hbr_s : T_br (σ x) = A x (σ x) (VectorField.mlieBracket I X Y x) :=
      (hAT x (σ x) (VectorField.mlieBracket I X Y x)).symm
    have hcomm_s : ((T_X x).comp (T_Y x) - (T_Y x).comp (T_X x)) (σ x) =
        A x (A x (σ x) (Y x)) (X x) - A x (A x (σ x) (X x)) (Y x) := by
      change T_X x (T_Y x (σ x)) - T_Y x (T_X x (σ x)) = _
      rw [← hAT x (σ x) (Y x), ← hAT x (A x (σ x) (Y x)) (X x),
        ← hAT x (σ x) (X x), ← hAT x (A x (σ x) (X x)) (Y x)]
    simp only [add_apply, sub_apply, hB₁_s, hB₂_s, hbr_s, hcomm_s]
    abel
  have htr_comm := trace_clm_comp_comm (T_X x) (T_Y x)
  rw [hΔ_eq, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_sub,
    map_add, map_sub, map_sub, map_sub, hB₁_tr, hB₂_tr, hT_br_tr, htr_comm]
  simp

theorem cliffordLeibnizConnection_curvatureTensor (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (covPos : CovariantDerivative I Fpos Spos)
    (covNeg : CovariantDerivative I Fneg Sneg)
    [ContMDiffCovariantDerivative covPos ∞]
    [ContMDiffCovariantDerivative covNeg ∞]
    (hCpos : ∀ (c : ℂ) (σ : Cₛ^∞⟮I; Fpos, Spos⟯) (x : M) (v : TangentSpace I x),
      covPos (fun y ↦ (c • σ) y) x v = c • covPos (fun y ↦ σ y) x v)
    (hCneg : ∀ (c : ℂ) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯) (x : M) (v : TangentSpace I x),
      covNeg (fun y ↦ (c • φ) y) x v = c • covNeg (fun y ↦ φ y) x v)
    (hRpos : ∀ (x : M) (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
      (u v : TangentSpace I x),
      covPos.curvatureTensor x u v =
        (1 / 4 : ℝ) • ∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
          ⟪(leviCivitaConnection I M).curvatureTensor x u v (e a), e b⟫_ℝ •
            (tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x
                BoundarylessManifold.isInteriorPoint (e a)).comp
              (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x
                BoundarylessManifold.isInteriorPoint (e b)))
    (hRneg : ∀ (x : M) (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
      (u v : TangentSpace I x),
      covNeg.curvatureTensor x u v =
        (1 / 4 : ℝ) • ∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
          ⟪(leviCivitaConnection I M).curvatureTensor x u v (e a), e b⟫_ℝ •
            (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x
                BoundarylessManifold.isInteriorPoint (e a)).comp
              (tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x
                BoundarylessManifold.isInteriorPoint (e b)))
    (x : M) (u v : TangentSpace I x) :
    let _ : ContMDiffCovariantDerivative
        (cliffordLeibnizConnection hD (prodCovariantDerivative covPos covNeg)
          (fun c σ hσ y w ↦
            prodCovariantDerivative_complex_smul covPos covNeg hCpos hCneg c σ hσ y w)) ∞ :=
      cliffordLeibnizConnection_contMDiff hD (prodCovariantDerivative covPos covNeg) _
    (cliffordLeibnizConnection hD (prodCovariantDerivative covPos covNeg)
      (fun c σ hσ y w ↦
        prodCovariantDerivative_complex_smul covPos covNeg
          hCpos hCneg c σ hσ y w)).curvatureTensor x u v =
      (prodCovariantDerivative covPos covNeg).curvatureTensor x u v := by
  dsimp only
  let hC₀ : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ y w, prodCovariantDerivative covPos covNeg (fun z ↦ c • σ z) y w =
        c • prodCovariantDerivative covPos covNeg σ y w :=
    fun c σ hσ y w ↦
      prodCovariantDerivative_complex_smul covPos covNeg hCpos hCneg c σ hσ y w
  let cov₀ := prodCovariantDerivative covPos covNeg
  have hχ₀ : ∀ (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ y w, cov₀ (fun z ↦ spinChirality hD z (σ z)) y w =
        spinChirality hD y (cov₀ σ y w) :=
    fun σ hσ y w ↦ prodCovariantDerivative_comm_chirality hD covPos covNeg σ hσ y w
  let cov₁ := cliffordLeibnizConnection hD cov₀ hC₀
  let _ : ContMDiffCovariantDerivative cov₁ ∞ :=
    cliffordLeibnizConnection_contMDiff hD cov₀ hC₀
  have hC₁ : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y) (y : M) (w : TangentSpace I y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z (σ z)) →
      cov₁ (fun z ↦ c • σ z) y w = c • cov₁ σ y w :=
    fun c σ y w hσ ↦ cliffordLeibnizConnection_complex_smul hD cov₀ hC₀ c σ hσ y w
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : FiniteDimensional ℝ ((Spos ×ᵇ Sneg) x) :=
    VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
  let _ : FiniteDimensional ℂ ((Spos ×ᵇ Sneg) x) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
  let Δ : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x :=
    LinearMap.toContinuousLinearMap
      { toFun := fun s ↦ cov₁.curvatureTensor x u v s - cov₀.curvatureTensor x u v s
        map_add' := fun s₁ s₂ ↦ by simp only [map_add]; abel
        map_smul' := fun c s ↦ by
          change cov₁.curvatureTensor x u v (c • s) - cov₀.curvatureTensor x u v (c • s) =
            c • (cov₁.curvatureTensor x u v s - cov₀.curvatureTensor x u v s)
          rw [curvatureTensor_complex_smul cov₁ hC₁ x u v c s,
            curvatureTensor_complex_smul cov₀
              (fun c σ y w hσ ↦ hC₀ c σ hσ y w) x u v c s,
            smul_sub] }
  have hΔ_comm : ∀ w : TangentSpace I x,
      Δ * chiralClifford hD x w = chiralClifford hD x w * Δ := fun w ↦ by
    refine ContinuousLinearMap.ext fun s ↦ ?_
    apply sub_eq_zero.mp
    let cR : ∀ y : M, TangentSpace I y →ₗ[ℝ] Module.End ℝ ((Spos ×ᵇ Sneg) y) :=
      fun y ↦
      { toFun := fun v ↦ (chiralClifford hD y v).toLinearMap.restrictScalars ℝ
        map_add' := fun v₁ v₂ ↦ LinearMap.ext fun t ↦ by
          change chiralClifford hD y (v₁ + v₂) t =
            chiralClifford hD y v₁ t + chiralClifford hD y v₂ t
          rw [map_add, add_apply]
        map_smul' := fun r v ↦ LinearMap.ext fun t ↦ by
          change chiralClifford hD y (r • v) t = r • chiralClifford hD y v t
          rw [map_smul, smul_apply] }
    have hc_sm : ∀ (W : Set M), IsOpen W → ∀ (Y : Π y, TangentSpace I y)
        (σ : Π y, (Spos ×ᵇ Sneg) y),
        CMDiff[W] ∞ (fun y ↦ (TotalSpace.mk' E y (Y y) : TangentBundle I M)) →
        ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) W →
        ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
            (cR y (Y y) (σ y))) W :=
      fun W hW Y σ hY hσ y hy ↦
        (contMDiffAt_chiralClifford_apply hD ((hY y hy).contMDiffAt (hW.mem_nhds hy))
          ((hσ y hy).contMDiffAt (hW.mem_nhds hy))).contMDiffWithinAt
    have hc_leib : ∀ (W : Set M), IsOpen W → ∀ (Y : Π y, TangentSpace I y)
        (σ : Π y, (Spos ×ᵇ Sneg) y),
        CMDiff[W] ∞ (fun y ↦ (TotalSpace.mk' E y (Y y) : TangentBundle I M)) →
        ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) W →
        ∀ y ∈ W, ∀ U : TangentSpace I y,
          cov₁ (fun z ↦ cR z (Y z) (σ z)) y U =
            cR y (leviCivitaConnection I M Y y U) (σ y) + cR y (Y y) (cov₁ σ y U) :=
      fun W hW Y σ hY hσ y hy U ↦
        cliffordLeibnizConnection_leibnizOn hD cov₀ hC₀ hχ₀ W hW Y σ hY hσ y hy U
    have h1 := curvatureTensor_clifford_commutator cov₁ cR hc_sm hc_leib x u v w s
    have h1' : cov₁.curvatureTensor x u v (chiralClifford hD x w s) -
        chiralClifford hD x w (cov₁.curvatureTensor x u v s) =
        chiralClifford hD x ((leviCivitaConnection I M).curvatureTensor x u v w) s := h1
    have h2' : cov₀.curvatureTensor x u v (chiralClifford hD x w s) -
        chiralClifford hD x w (cov₀.curvatureTensor x u v s) =
        chiralClifford hD x ((leviCivitaConnection I M).curvatureTensor x u v w) s :=
      prodCovariantDerivative_curvatureTensor_comm_chiralClifford
        hD covPos covNeg hRpos hRneg x u v w s
    change (cov₁.curvatureTensor x u v (chiralClifford hD x w s) -
        cov₀.curvatureTensor x u v (chiralClifford hD x w s)) -
      chiralClifford hD x w (cov₁.curvatureTensor x u v s - cov₀.curvatureTensor x u v s) = 0
    rw [map_sub]
    calc
      (cov₁.curvatureTensor x u v (chiralClifford hD x w s) -
          cov₀.curvatureTensor x u v (chiralClifford hD x w s)) -
        (chiralClifford hD x w (cov₁.curvatureTensor x u v s) -
          chiralClifford hD x w (cov₀.curvatureTensor x u v s))
        = (cov₁.curvatureTensor x u v (chiralClifford hD x w s) -
            chiralClifford hD x w (cov₁.curvatureTensor x u v s)) -
          (cov₀.curvatureTensor x u v (chiralClifford hD x w s) -
            chiralClifford hD x w (cov₀.curvatureTensor x u v s)) := by abel
      _ = chiralClifford hD x ((leviCivitaConnection I M).curvatureTensor x u v w) s -
          chiralClifford hD x ((leviCivitaConnection I M).curvatureTensor x u v w) s := by
          rw [h1', h2']
      _ = 0 := sub_self _
  have hΔ_tr : LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) Δ.toLinearMap = 0 :=
    curvatureTensor_addOneForm_trace_zero cov₀ hC₀ (cliffordCorr hD cov₀ hC₀)
      (contMDiff_cliffordCorr hD cov₀ hC₀)
      (fun y w ↦ -(cliffordPotential hD cov₀ hC₀ y w))
      (fun y s w ↦ cliffordCorr_apply hD cov₀ hC₀ y s w)
      (fun y w _ ↦ by
        rw [ContinuousLinearMap.toLinearMap_neg, map_neg,
          (cliffordPotential_props hD cov₀ hC₀ hχ₀ y w).2.1, neg_zero])
      x u v Δ (fun _ ↦ rfl)
  have hschur := eq_smul_id_of_comm_chiralClifford hD x hΔ_comm
  rw [hΔ_tr, mul_zero, zero_smul] at hschur
  refine LinearMap.ext fun s ↦ ?_
  have h0 : Δ s = 0 := by rw [hschur]; rfl
  exact sub_eq_zero.mp h0

end CliffordLeibnizCorrection

end IndexTheory
