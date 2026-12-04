/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.CliffordFiltration
public import PaperLib.Geometry.IndexTheory.SpinDirac
public import PaperLib.Geometry.IndexTheory.SpinTrace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import
  TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Spinor Bundle Metric, Clifford Connection, and Lichnerowicz–Weitzenböck Formula

Develops the general Clifford–Dirac **Lichnerowicz–Weitzenböck formula**
`D² σ = ∇*∇ σ + (R_scal / 4) • σ` and local Weitzenböck product rule on an arbitrary smooth
Riemannian manifold `(M, g)` in any finite dimension (without compactness or measurability
hypotheses), and specializes them to the direct-sum chiral spinor bundle `SpinSpace P` with its
smooth Clifford-skew Riemannian metric `(P.metricPos ⊕ P.metricNeg)` and metric-compatible
`ℂ`-linear spin Clifford connection `spinCov P S`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.Geometry.IndexTheory.SpinSpace`, `spinProdInner`, `spinSpaceMetric`, `spinClifford`,
  `spinCliffordℝ`, `spinGrading`, `spinCliffordMask`, `trace_spinGrading_comp_spinCliffordMask`:
  chiral spinor bundle, metric, Clifford representation, `ℤ/2`-grading, and Berezin supertrace.
- `PaperLib.Geometry.IndexTheory.spinCov`, `isMetricCompatible_spinCov`,
  `spinCov_leibniz_spinClifford`, `spinCov_curvatureTensor`, `spinCov_curvatureTensor_eq_sum`:
  metric-compatible spin Clifford connection and untwisted spinor curvature tensor.
- `PaperLib.Geometry.IndexTheory.lichnerowicz_quartic_eq_scalar_of_clifford`,
  `cliffordDiracFun`, `cliffordLaplacianFun`, `cliffordLaplacianFun_eq_roughLaplacian_add`,
  `cliffordLaplacianFun_smul_on`:
  general-dimension Clifford–Dirac operator, Lichnerowicz–Weitzenböck identity, and local product
  rule on arbitrary smooth Riemannian vector bundles.
- `PaperLib.Geometry.IndexTheory.spinDiracFun`, `spinLaplacianFun`,
  `spinLaplacianFun_eq_roughLaplacian_add`, `spinLaplacianFun_smul_on`:
  geometric chiral Spin Dirac specialization on `SpinSpace P`.

## References

- A. Lichnerowicz (1963), *Spineurs harmoniques*, C. R. Acad. Sci. Paris **257**, 7–9.
- M. F. Atiyah and I. M. Singer (1968), *The index of elliptic operators: III*, Ann. of Math.
  **87**, 546–604. DOI: `10.2307/1970717`.
- M. Atiyah, R. Bott, and V. K. Patodi (1973), *On the heat equation and the index theorem*,
  Invent. Math. **19**, 279–330. DOI: `10.1007/bf01425417`.
- N. Hitchin (1974), *Harmonic spinors*, Adv. Math. **14**, 1–55.
  DOI: `10.1016/0001-8708(74)90021-8`.
- E. Getzler (1986), *A short proof of the local Atiyah–Singer index theorem*, Topology **25**,
  111–117. DOI: `10.1016/0040-9383(86)90008-x`.
- N. Berline, E. Getzler, and M. Vergne (1992), *Heat Kernels and Dirac Operators*, Springer.
  DOI: `10.1007/978-3-642-58088-8`.
- T. Friedrich (2000), *Dirac Operators in Riemannian Geometry*, American Mathematical Society.
  DOI: `10.1090/gsm/025`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Finset Module Set TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

open TauCeti IndexTheory

namespace PaperLib.Geometry.IndexTheory

/-! ### 1. `SpinSpace P`, Riemannian metric, Clifford action, and `ℤ/2`-grading -/

section SpinSpaceBundle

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
  {Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
    Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
    Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

/-- Total chiral spinor bundle `Spos ⊕ Sneg` endowed with the Clifford-skew Riemannian metric
induced by `P : SpinHermitianPair hD`. -/
@[expose] def SpinSpace (_P : SpinHermitianPair hD) (x : M) : Type _ :=
  (Spos ×ᵇ Sneg) x

section SpinSpaceInstances

variable (P : SpinHermitianPair hD)

instance instAddCommGroupSpinSpace (x : M) : AddCommGroup (SpinSpace P x) :=
  inferInstanceAs (AddCommGroup ((Spos ×ᵇ Sneg) x))

instance instModuleRealSpinSpace (x : M) : Module ℝ (SpinSpace P x) :=
  inferInstanceAs (Module ℝ ((Spos ×ᵇ Sneg) x))

instance instModuleComplexSpinSpace (x : M) : Module ℂ (SpinSpace P x) :=
  inferInstanceAs (Module ℂ ((Spos ×ᵇ Sneg) x))

instance instIsScalarTowerRealComplexSpinSpace (x : M) :
    IsScalarTower ℝ ℂ (SpinSpace P x) :=
  inferInstanceAs (IsScalarTower ℝ ℂ ((Spos ×ᵇ Sneg) x))

instance instTopologicalSpaceSpinSpace (x : M) : TopologicalSpace (SpinSpace P x) :=
  inferInstanceAs (TopologicalSpace ((Spos ×ᵇ Sneg) x))

instance instIsTopologicalAddGroupSpinSpace (x : M) :
    IsTopologicalAddGroup (SpinSpace P x) :=
  inferInstanceAs (IsTopologicalAddGroup ((Spos ×ᵇ Sneg) x))

instance instContinuousConstSMulRealSpinSpace (x : M) :
    ContinuousConstSMul ℝ (SpinSpace P x) :=
  inferInstanceAs (ContinuousConstSMul ℝ ((Spos ×ᵇ Sneg) x))

instance instContinuousSMulRealSpinSpace (x : M) : ContinuousSMul ℝ (SpinSpace P x) :=
  inferInstanceAs (ContinuousSMul ℝ ((Spos ×ᵇ Sneg) x))

instance instContinuousSMulComplexSpinSpace (x : M) : ContinuousSMul ℂ (SpinSpace P x) :=
  inferInstanceAs (ContinuousSMul ℂ ((Spos ×ᵇ Sneg) x))

instance instT2SpaceSpinSpace (x : M) : T2Space (SpinSpace P x) :=
  inferInstanceAs (T2Space ((Spos ×ᵇ Sneg) x))

instance instTopologicalSpaceTotalSpaceSpinSpace :
    TopologicalSpace (TotalSpace (Fpos × Fneg) (SpinSpace P)) :=
  inferInstanceAs (TopologicalSpace (TotalSpace (Fpos × Fneg) (Spos ×ᵇ Sneg)))

instance instFiberBundleSpinSpace : FiberBundle (Fpos × Fneg) (SpinSpace P) :=
  let fb := (inferInstance : FiberBundle (Fpos × Fneg) (Spos ×ᵇ Sneg))
  { totalSpaceMk_isInducing' := fun x ↦ ⟨(fb.totalSpaceMk_isInducing' x).eq_induced⟩
    trivializationAtlas' := fb.trivializationAtlas'
    trivializationAt' := fb.trivializationAt'
    mem_baseSet_trivializationAt' := fb.mem_baseSet_trivializationAt'
    trivialization_mem_atlas' := fb.trivialization_mem_atlas' }

instance instVectorBundleRealSpinSpace : VectorBundle ℝ (Fpos × Fneg) (SpinSpace P) :=
  let vb := (inferInstance : VectorBundle ℝ (Fpos × Fneg) (Spos ×ᵇ Sneg))
  { trivialization_linear' := vb.trivialization_linear'
    continuousOn_coordChange' := vb.continuousOn_coordChange' }

instance instVectorBundleComplexSpinSpace : VectorBundle ℂ (Fpos × Fneg) (SpinSpace P) :=
  let vb := (inferInstance : VectorBundle ℂ (Fpos × Fneg) (Spos ×ᵇ Sneg))
  { trivialization_linear' := vb.trivialization_linear'
    continuousOn_coordChange' := vb.continuousOn_coordChange' }

instance instContMDiffVectorBundleSpinSpace :
    ContMDiffVectorBundle ∞ (Fpos × Fneg) (SpinSpace P) I :=
  let cb := (inferInstance : ContMDiffVectorBundle ∞ (Fpos × Fneg) (Spos ×ᵇ Sneg) I)
  { contMDiffOn_coordChangeL := cb.contMDiffOn_coordChangeL }

end SpinSpaceInstances

/-- Real fiberwise inner product on `SpinSpace P x = Spos x × Sneg x`. -/
@[expose] def spinProdInner (P : SpinHermitianPair hD) (x : M) :
    SpinSpace P x →L[ℝ] SpinSpace P x →L[ℝ] ℝ :=
  ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.fst ℝ (Spos x) (Sneg x))).comp
      ((P.metricPos.inner x).comp (ContinuousLinearMap.fst ℝ (Spos x) (Sneg x)))) +
    ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.snd ℝ (Spos x) (Sneg x))).comp
      ((P.metricNeg.inner x).comp (ContinuousLinearMap.snd ℝ (Spos x) (Sneg x))))

@[simp]
theorem spinProdInner_apply (P : SpinHermitianPair hD) (x : M)
    (s t : SpinSpace P x) :
    spinProdInner P x s t = P.metricPos.inner x s.1 t.1 + P.metricNeg.inner x s.2 t.2 :=
  rfl

theorem spinProdInner_nonneg (P : SpinHermitianPair hD) (x : M) (s : SpinSpace P x) :
    0 ≤ spinProdInner P x s s := by
  have h1 : 0 ≤ P.metricPos.inner x s.1 s.1 := by
    by_cases hs : s.1 = 0
    · simp [hs]
    · exact (P.metricPos.pos x s.1 hs).le
  have h2 : 0 ≤ P.metricNeg.inner x s.2 s.2 := by
    by_cases hs : s.2 = 0
    · simp [hs]
    · exact (P.metricNeg.pos x s.2 hs).le
  exact add_nonneg h1 h2

theorem spinProdInner_pos (P : SpinHermitianPair hD) (x : M) (s : SpinSpace P x)
    (hs : s ≠ 0) : 0 < spinProdInner P x s s := by
  by_cases h1 : s.1 = 0
  · by_cases h2 : s.2 = 0
    · exact False.elim (hs (Prod.ext h1 h2))
    · simp only [spinProdInner_apply, h1, map_zero, zero_add]
      exact P.metricNeg.pos x s.2 h2
  · have h2 : 0 ≤ P.metricNeg.inner x s.2 s.2 := by
      by_cases h : s.2 = 0
      · simp [h]
      · exact (P.metricNeg.pos x s.2 h).le
    exact add_pos_of_pos_of_nonneg (P.metricPos.pos x s.1 h1) h2

theorem spinProdInner_isVonNBounded (P : SpinHermitianPair hD) (x : M) :
    Bornology.IsVonNBounded ℝ {v : SpinSpace P x | spinProdInner P x v v < 1} := by
  intro U hU
  change U ∈ 𝓝 ((0 : Spos x), (0 : Sneg x)) at hU
  obtain ⟨U₁, hU₁, U₂, hU₂, hUsub⟩ := mem_nhds_prod_iff.mp hU
  filter_upwards [P.metricPos.isVonNBounded x hU₁, P.metricNeg.isVonNBounded x hU₂] with
    c hc₁ hc₂
  intro v hv
  have h1nn : 0 ≤ P.metricPos.inner x v.1 v.1 := by
    by_cases h : v.1 = 0
    · simp [h]
    · exact (P.metricPos.pos x v.1 h).le
  have h2nn : 0 ≤ P.metricNeg.inner x v.2 v.2 := by
    by_cases h : v.2 = 0
    · simp [h]
    · exact (P.metricNeg.pos x v.2 h).le
  have hv₁ : P.metricPos.inner x v.1 v.1 < 1 := by
    have hlt : spinProdInner P x v v < 1 := hv
    rw [spinProdInner_apply] at hlt
    linarith
  have hv₂ : P.metricNeg.inner x v.2 v.2 < 1 := by
    have hlt : spinProdInner P x v v < 1 := hv
    rw [spinProdInner_apply] at hlt
    linarith
  obtain ⟨u₁, hu₁, hcu₁⟩ := Set.mem_smul_set.mp (hc₁ hv₁)
  obtain ⟨u₂, hu₂, hcu₂⟩ := Set.mem_smul_set.mp (hc₂ hv₂)
  refine Set.mem_smul_set.mpr ⟨(u₁, u₂), hUsub ⟨hu₁, hu₂⟩, ?_⟩
  exact Prod.ext hcu₁ hcu₂

theorem contMDiff_spinProdInner (P : SpinHermitianPair hD) :
    ContMDiff I (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] (Fpos × Fneg) →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg) →L[ℝ] ℝ)
        (E := fun z ↦ SpinSpace P z →L[ℝ] SpinSpace P z →L[ℝ] ℝ)
        y (spinProdInner P y)) := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : ∀ x, ContinuousAdd (SpinSpace P x →L[ℝ] ℝ) := fun _ ↦ inferInstance
  let _ : ∀ x, ContinuousSMul ℝ (SpinSpace P x →L[ℝ] ℝ) := fun _ ↦ inferInstance
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := SpinSpace P)
    (W := fun z ↦ SpinSpace P z →L[ℝ] ℝ) (spinProdInner P)).2 fun u hu ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := SpinSpace P) (W := Bundle.Trivial M ℝ)
    (fun y ↦ (spinProdInner P y (u y) :
      SpinSpace P y →L[ℝ] Bundle.Trivial M ℝ y))).2 fun w hw x ↦ ?_
  have hu' := (Bundle.contMDiffAt_totalSpace_prod_iff (f := fun y ↦ TotalSpace.mk' (Fpos × Fneg)
    (E := Spos ×ᵇ Sneg) y (u y))).1 (hu x)
  have hw' := (Bundle.contMDiffAt_totalSpace_prod_iff (f := fun y ↦ TotalSpace.mk' (Fpos × Fneg)
    (E := Spos ×ᵇ Sneg) y (w y))).1 (hw x)
  have h1 := ((P.metricPos.contMDiff x).clm_bundle_apply hu'.1).clm_bundle_apply hw'.1
  have h2 := ((P.metricNeg.contMDiff x).clm_bundle_apply hu'.2).clm_bundle_apply hw'.2
  exact h1.add_section h2

/-- Smooth Riemannian metric on `SpinSpace P` given by `P.metricPos ⊕ P.metricNeg`. -/
@[expose] def spinSpaceMetric (P : SpinHermitianPair hD) :
    ContMDiffRiemannianMetric I ∞ (Fpos × Fneg) (SpinSpace P) where
  inner := spinProdInner P
  symm x s t := by simp only [spinProdInner_apply, P.metricPos.symm, P.metricNeg.symm]
  pos := spinProdInner_pos P
  isVonNBounded := spinProdInner_isVonNBounded P
  contMDiff := contMDiff_spinProdInner P

instance instRiemannianBundleSpinSpace (P : SpinHermitianPair hD) :
    RiemannianBundle (SpinSpace P) :=
  ⟨(spinSpaceMetric P).toRiemannianMetric⟩

instance instIsContMDiffRiemannianBundleSpinSpace (P : SpinHermitianPair hD) :
    IsContMDiffRiemannianBundle I ∞ (Fpos × Fneg) (SpinSpace P) :=
  ⟨(spinSpaceMetric P).inner, (spinSpaceMetric P).contMDiff, fun _ _ _ ↦ rfl⟩

instance instIsContinuousRiemannianBundleSpinSpace (P : SpinHermitianPair hD) :
    IsContinuousRiemannianBundle (Fpos × Fneg) (SpinSpace P) :=
  ⟨(spinSpaceMetric P).inner, (spinSpaceMetric P).contMDiff.continuous, fun _ _ _ ↦ rfl⟩

@[simp]
theorem spinSpace_inner_eq (P : SpinHermitianPair hD) (x : M) (s t : SpinSpace P x) :
    ⟪s, t⟫_ℝ = P.metricPos.inner x s.1 t.1 + P.metricNeg.inner x s.2 t.2 :=
  rfl

theorem finrank_spinSpace (P : SpinHermitianPair hD) (x : M) :
    Module.finrank ℂ (SpinSpace P x) = 2 ^ (2 * (k + 1)) :=
  finrank_spinTotal_fiber hD x

/-- Fiberwise equivalence between `SpinSpace P x` and `(Spos ×ᵇ Sneg) x`. -/
@[expose] def spinToProdEquiv (P : SpinHermitianPair hD) (x : M) :
    SpinSpace P x ≃ₗ[ℂ] (Spos ×ᵇ Sneg) x :=
  LinearEquiv.refl ℂ ((Spos ×ᵇ Sneg) x)

/-- Odd chiral Clifford action on `SpinSpace P x`. -/
@[expose] def spinClifford (P : SpinHermitianPair hD) (x : M) :
    TangentSpace I x →L[ℝ] (SpinSpace P x →L[ℂ] SpinSpace P x) :=
  chiralClifford hD x

@[simp]
theorem spinClifford_apply (P : SpinHermitianPair hD) (x : M) (v : TangentSpace I x)
    (s : SpinSpace P x) :
    spinClifford P x v s = chiralClifford hD x v s :=
  rfl

/-- `ℝ`-linear Clifford action of `TangentSpace I x` on `SpinSpace P x`. -/
@[expose] def spinCliffordℝ (P : SpinHermitianPair hD) (x : M) :
    TangentSpace I x →ₗ[ℝ] Module.End ℝ (SpinSpace P x) where
  toFun v := (spinClifford P x v).toLinearMap.restrictScalars ℝ
  map_add' u v := by ext s; simp [map_add]
  map_smul' c v := by ext s; simp [map_smul]

@[simp]
theorem spinCliffordℝ_apply (P : SpinHermitianPair hD) (x : M) (v : TangentSpace I x)
    (s : SpinSpace P x) :
    spinCliffordℝ P x v s = spinClifford P x v s :=
  rfl

theorem isCliffordAction_spinClifford (P : SpinHermitianPair hD) (x : M) :
    IsCliffordAction (spinCliffordℝ P x) := by
  rw [isCliffordAction_def]
  intro u v
  ext s
  let s' : (Spos ×ᵇ Sneg) x := s
  have hc := congrArg (fun T : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x ↦ T s')
    (chiralClifford_anticomm hD x u v)
  rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, ← neg_mul] at hc
  change chiralClifford hD x u (chiralClifford hD x v s') +
      chiralClifford hD x v (chiralClifford hD x u s') =
    (-2 * ⟪u, v⟫_ℝ) • s'
  exact hc

theorem spinClifford_skew (P : SpinHermitianPair hD) (x : M) (v : TangentSpace I x)
    (s t : SpinSpace P x) :
    ⟪spinClifford P x v s, t⟫_ℝ = -⟪s, spinClifford P x v t⟫_ℝ := by
  let s' : Spos x × Sneg x := s
  let t' : Spos x × Sneg x := t
  have h1 := P.inner_sigmaPos_eq_neg x v t'.1 s'.2
  rw [P.metricNeg.symm x (sigmaPosCLM hD x v t'.1) s'.2,
    P.metricPos.symm x t'.1 (sigmaNegCLM hD x v s'.2)] at h1
  have h2 := P.inner_sigmaPos_eq_neg x v s'.1 t'.2
  change P.metricPos.inner x (chiralClifford hD x v (s'.1, s'.2)).1 t'.1 +
      P.metricNeg.inner x (chiralClifford hD x v (s'.1, s'.2)).2 t'.2 =
    -(P.metricPos.inner x s'.1 (chiralClifford hD x v (t'.1, t'.2)).1 +
      P.metricNeg.inner x s'.2 (chiralClifford hD x v (t'.1, t'.2)).2)
  rw [chiralClifford_apply, chiralClifford_apply]
  dsimp only
  linarith [h1, h2]

theorem spinClifford_comp_self (P : SpinHermitianPair hD) (x : M) (v : TangentSpace I x) :
    (spinClifford P x v).comp (spinClifford P x v) =
      (-‖v‖ ^ 2) • ContinuousLinearMap.id ℂ (SpinSpace P x) :=
  chiralClifford_comp_self hD x v

theorem spinClifford_anticomm (P : SpinHermitianPair hD) (x : M) (u v : TangentSpace I x) :
    spinClifford P x u * spinClifford P x v + spinClifford P x v * spinClifford P x u =
      (-2 * ⟪u, v⟫_ℝ) • ContinuousLinearMap.id ℂ (SpinSpace P x) := by
  ext s
  let s' : (Spos ×ᵇ Sneg) x := s
  have hc := congrArg (fun T : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x ↦ T s')
    (chiralClifford_anticomm hD x u v)
  rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, ← neg_mul] at hc
  change chiralClifford hD x u (chiralClifford hD x v s') +
      chiralClifford hD x v (chiralClifford hD x u s') =
    (-2 * ⟪u, v⟫_ℝ) • s'
  exact hc

theorem contMDiffAt_spinClifford_apply (P : SpinHermitianPair hD) {x : M}
    {v : Π y : M, TangentSpace I y} {s : Π y : M, SpinSpace P y}
    (hv : CMDiffAt ∞ (T% v) x)
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (s y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (spinClifford P y (v y) (s y)))
      x :=
  contMDiffAt_chiralClifford_apply hD hv hs

theorem contMDiffOn_spinClifford_apply (P : SpinHermitianPair hD) {W : Set M} (hW : IsOpen W)
    {v : Π y : M, TangentSpace I y} {s : Π y : M, SpinSpace P y}
    (hv : CMDiff[W] ∞ (T% v))
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (s y)) W) :
    ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (spinClifford P y (v y) (s y)))
      W := by
  intro y hy
  exact (contMDiffAt_spinClifford_apply P (hv.contMDiffAt (hW.mem_nhds hy))
    (hs.contMDiffAt (hW.mem_nhds hy))).contMDiffWithinAt

/-- The `ℤ/2`-grading involution `(ψ, φ) ↦ (ψ, -φ)` on `SpinSpace P x`. -/
@[expose] def spinGrading (P : SpinHermitianPair hD) (x : M) : SpinSpace P x →L[ℂ] SpinSpace P x :=
  spinChirality hD x

@[simp]
theorem spinGrading_apply (P : SpinHermitianPair hD) (x : M) (ψ : Spos x) (φ : Sneg x) :
    spinGrading P x (ψ, φ) = (ψ, -φ) :=
  spinChirality_apply hD x ψ φ

theorem spinGrading_comp_self (P : SpinHermitianPair hD) (x : M) :
    (spinGrading P x).comp (spinGrading P x) = ContinuousLinearMap.id ℂ (SpinSpace P x) :=
  spinChirality_comp_self hD x

theorem spinGrading_comp_spinClifford (P : SpinHermitianPair hD) (x : M) (v : TangentSpace I x) :
    (spinGrading P x).comp (spinClifford P x v) =
      -((spinClifford P x v).comp (spinGrading P x)) :=
  spinChirality_comp_chiralClifford hD x v

theorem spinGrading_adjoint (P : SpinHermitianPair hD) (x : M) (s t : SpinSpace P x) :
    ⟪spinGrading P x s, t⟫_ℝ = ⟪s, spinGrading P x t⟫_ℝ := by
  let s' : Spos x × Sneg x := s
  let t' : Spos x × Sneg x := t
  change P.metricPos.inner x (spinGrading P x (s'.1, s'.2)).1 t'.1 +
      P.metricNeg.inner x (spinGrading P x (s'.1, s'.2)).2 t'.2 =
    P.metricPos.inner x s'.1 (spinGrading P x (t'.1, t'.2)).1 +
      P.metricNeg.inner x s'.2 (spinGrading P x (t'.1, t'.2)).2
  rw [spinGrading_apply, spinGrading_apply]
  dsimp only
  rw [map_neg, neg_apply, map_neg]

/-- Clifford mask product on `SpinSpace P x` for a frame `e` and boolean mask `f`. -/
@[expose] def spinCliffordMask (P : SpinHermitianPair hD) (x : M) {m : ℕ}
    (e : Fin m → TangentSpace I x) (f : Fin m → Bool) :
    SpinSpace P x →L[ℂ] SpinSpace P x :=
  chiralCliffordMask hD x e f

theorem spinCliffordMask_def (P : SpinHermitianPair hD) (x : M) {m : ℕ}
    (e : Fin m → TangentSpace I x) (f : Fin m → Bool) :
    spinCliffordMask P x e f = chiralCliffordMask hD x e f :=
  rfl

theorem trace_spinGrading_comp_spinCliffordMask (P : SpinHermitianPair hD) (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (hvol : riemannianVolumeForm o x e = 1) (f : Fin (4 * (k + 1)) → Bool) :
    LinearMap.trace ℂ (SpinSpace P x)
        ((spinGrading P x).comp (spinCliffordMask P x e f)).toLinearMap =
      if f = fun _ ↦ true then (-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * (k + 1)) else 0 :=
  trace_spinChirality_comp_chiralCliffordMask hD x e hvol f

/-! ### 2. Metric-compatible spin Clifford connection `spinCov` -/

/-- Direct-sum covariant derivative `(S.covPos, S.covNeg)` on `SpinSpace P`. -/
@[expose] def spinCov (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P) :
    CovariantDerivative I (Fpos × Fneg) (SpinSpace P) :=
  prodCovariantDerivative S.covPos S.covNeg

@[simp]
theorem spinCov_apply (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (σ : Π y : M, SpinSpace P y) (x : M) (v : TangentSpace I x) :
    spinCov P S σ x v = (S.covPos (fun y ↦ (σ y).1) x v, S.covNeg (fun y ↦ (σ y).2) x v) :=
  prodCovariantDerivative_apply S.covPos S.covNeg σ x v

instance instContMDiffCovariantDerivativeSpinCov (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) : (spinCov P S).ContMDiffCovariantDerivative ∞ := by
  let _ : S.covPos.ContMDiffCovariantDerivative ∞ := S.contMDiffPos
  let _ : S.covNeg.ContMDiffCovariantDerivative ∞ := S.contMDiffNeg
  exact instContMDiffCovariantDerivative_prod S.covPos S.covNeg

theorem isMetricCompatible_spinCov (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) : (spinCov P S).IsMetricCompatible := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x X σ τ _hX hσ hτ
  change MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
    (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) x at hσ
  change MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
    (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (τ y)) x at hτ
  have hσ1 := mdiffAt_prod_fst hσ
  have hσ2 := mdiffAt_prod_snd hσ
  have hτ1 := mdiffAt_prod_fst hτ
  have hτ2 := mdiffAt_prod_snd hτ
  have hm1 := S.metricPos hσ1 hτ1 (X x)
  have hm2 := S.metricNeg hσ2 hτ2 (X x)
  have hmd1 : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ P.metricPos.inner y (σ y).1 (τ y).1) x := by
    let _ : ∀ z, ContinuousAdd (Spos z →L[ℝ] ℝ) := fun _ ↦ inferInstance
    let _ : ∀ z, ContinuousSMul ℝ (Spos z →L[ℝ] ℝ) := fun _ ↦ inferInstance
    have hB : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos →L[ℝ] Fpos →L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (Fpos →L[ℝ] Fpos →L[ℝ] ℝ)
          (E := fun z ↦ Spos z →L[ℝ] Spos z →L[ℝ] ℝ) y (P.metricPos.inner y)) x :=
      (P.metricPos.contMDiff x).mdifferentiableAt (by simp)
    simpa only [mdifferentiableAt_section, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using
      (hB.clm_bundle_apply hσ1).clm_bundle_apply hτ1
  have hmd2 : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ P.metricNeg.inner y (σ y).2 (τ y).2) x := by
    let _ : ∀ z, ContinuousAdd (Sneg z →L[ℝ] ℝ) := fun _ ↦ inferInstance
    let _ : ∀ z, ContinuousSMul ℝ (Sneg z →L[ℝ] ℝ) := fun _ ↦ inferInstance
    have hB : MDifferentiableAt I (I.prod 𝓘(ℝ, Fneg →L[ℝ] Fneg →L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (Fneg →L[ℝ] Fneg →L[ℝ] ℝ)
          (E := fun z ↦ Sneg z →L[ℝ] Sneg z →L[ℝ] ℝ) y (P.metricNeg.inner y)) x :=
      (P.metricNeg.contMDiff x).mdifferentiableAt (by simp)
    simpa only [mdifferentiableAt_section, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using
      (hB.clm_bundle_apply hσ2).clm_bundle_apply hτ2
  have heq : (fun y ↦ ⟪σ y, τ y⟫_ℝ) =
      (fun y ↦ P.metricPos.inner y (σ y).1 (τ y).1) +
        (fun y ↦ P.metricNeg.inner y (σ y).2 (τ y).2) := by
    funext y
    exact spinSpace_inner_eq P y (σ y) (τ y)
  have hadd := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (X x))
    (mvfderiv_fun_add hmd1 hmd2)
  rw [heq]
  erw [hadd]
  rw [add_apply, hm1, hm2]
  dsimp only
  rw [spinSpace_inner_eq, spinSpace_inner_eq, spinCov_apply, spinCov_apply]
  dsimp only
  ring

theorem spinCov_complex_smul (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (c : ℂ) {σ : Π y : M, SpinSpace P y}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σ y)))
    (x : M) (v : TangentSpace I x) :
    spinCov P S (fun y ↦ c • σ y) x v = c • spinCov P S σ x v :=
  prodCovariantDerivative_complex_smul S.covPos S.covNeg S.complexPos S.complexNeg c σ hσ x v

theorem spinCov_comm_spinGrading (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {σ : Π y : M, SpinSpace P y}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σ y)))
    (x : M) (v : TangentSpace I x) :
    spinCov P S (fun y ↦ spinGrading P y (σ y)) x v = spinGrading P x (spinCov P S σ x v) :=
  prodCovariantDerivative_comm_chirality hD S.covPos S.covNeg σ hσ x v

theorem spinCov_leibniz_spinClifford (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {Y : Π y : M, TangentSpace I y} {σ : Π y : M, SpinSpace P y}
    (hY : CMDiff ∞ (T% Y))
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σ y)))
    (x : M) (u : TangentSpace I x) :
    spinCov P S (fun y ↦ spinClifford P y (Y y) (σ y)) x u =
      spinClifford P x (leviCivitaConnection I M Y x u) (σ x) +
        spinClifford P x (Y x) (spinCov P S σ x u) := by
  have hσp : ContMDiff I (I.prod 𝓘(ℝ, Fpos)) ∞
      (fun y ↦ TotalSpace.mk' Fpos y (σ y).1) := fun y ↦
    ((Bundle.contMDiffAt_totalSpace_prod_iff (f := fun z ↦ TotalSpace.mk' (Fpos × Fneg)
      (E := Spos ×ᵇ Sneg) z (σ z))).1 (hσ y)).1
  have hσn : ContMDiff I (I.prod 𝓘(ℝ, Fneg)) ∞
      (fun y ↦ TotalSpace.mk' Fneg y (σ y).2) := fun y ↦
    ((Bundle.contMDiffAt_totalSpace_prod_iff (f := fun z ↦ TotalSpace.mk' (Fpos × Fneg)
      (E := Spos ×ᵇ Sneg) z (σ z))).1 (hσ y)).2
  have hl1 := S.leibnizNeg hY hσn x u
  have hl2 := S.leibnizPos hY hσp x u
  have hf1 : (fun y ↦ (spinClifford P y (Y y) (σ y)).1) =
      fun y ↦ sigmaNegCLM hD y (Y y) (σ y).2 := funext fun y ↦ by
    let sy : Spos y × Sneg y := σ y
    change (chiralClifford hD y (Y y) (sy.1, sy.2)).1 = sigmaNegCLM hD y (Y y) sy.2
    rw [chiralClifford_apply]
  have hf2 : (fun y ↦ (spinClifford P y (Y y) (σ y)).2) =
      fun y ↦ sigmaPosCLM hD y (Y y) (σ y).1 := funext fun y ↦ by
    let sy : Spos y × Sneg y := σ y
    change (chiralClifford hD y (Y y) (sy.1, sy.2)).2 = sigmaPosCLM hD y (Y y) sy.1
    rw [chiralClifford_apply]
  let s0 : Spos x × Sneg x := σ x
  let d0 : Spos x × Sneg x := spinCov P S σ x u
  have hd1 : d0.1 = S.covPos (fun y ↦ (σ y).1) x u :=
    congrArg Prod.fst (spinCov_apply P S σ x u)
  have hd2 : d0.2 = S.covNeg (fun y ↦ (σ y).2) x u :=
    congrArg Prod.snd (spinCov_apply P S σ x u)
  rw [spinCov_apply]
  refine Prod.ext ?_ ?_
  · rw [hf1, hl1]
    change sigmaNegCLM hD x (leviCivitaConnection I M Y x u) s0.2 +
        sigmaNegCLM hD x (Y x) (S.covNeg (fun y ↦ (σ y).2) x u) =
      (chiralClifford hD x (leviCivitaConnection I M Y x u) (s0.1, s0.2) +
        chiralClifford hD x (Y x) (d0.1, d0.2)).1
    rw [Prod.fst_add, chiralClifford_apply, chiralClifford_apply, hd2]
  · rw [hf2, hl2]
    change sigmaPosCLM hD x (leviCivitaConnection I M Y x u) s0.1 +
        sigmaPosCLM hD x (Y x) (S.covPos (fun y ↦ (σ y).1) x u) =
      (chiralClifford hD x (leviCivitaConnection I M Y x u) (s0.1, s0.2) +
        chiralClifford hD x (Y x) (d0.1, d0.2)).2
    rw [Prod.snd_add, chiralClifford_apply, chiralClifford_apply, hd1]

theorem spinCov_curvatureTensor (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (x : M) (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    (spinCov P S).curvatureTensor x u v =
      (1 / 4 : ℝ) • ∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
        ⟪(leviCivitaConnection I M).curvatureTensor x u v (e a), e b⟫_ℝ •
          ((spinCliffordℝ P x (e a)).comp (spinCliffordℝ P x (e b))) := by
  let _ : S.covPos.ContMDiffCovariantDerivative ∞ := S.contMDiffPos
  let _ : S.covNeg.ContMDiffCovariantDerivative ∞ := S.contMDiffNeg
  refine LinearMap.ext fun s ↦ ?_
  let s' : (Spos ×ᵇ Sneg) x := s
  have hspin := prodCovariantDerivative_curvatureTensor_spin hD S.covPos S.covNeg
    S.curvaturePos S.curvatureNeg x e u v s'
  change (prodCovariantDerivative S.covPos S.covNeg).curvatureTensor x u v s' = _
  rw [hspin, smul_apply]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    spinCliffordℝ_apply, spinClifford_apply]
  rfl

theorem spinCov_curvatureTensor_eq_sum (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    (spinCov P S).curvatureTensor x u v =
      (1 / 4 : ℝ) • ∑ i : ι, ∑ j : ι,
        ⟪(leviCivitaConnection I M).curvatureTensor x u v (b i), b j⟫_ℝ •
          ((spinCliffordℝ P x (b i)).comp (spinCliffordℝ P x (b j))) := by
  have hdimE : Module.finrank ℝ (TangentSpace I x) = 4 * (k + 1) :=
    (o.fact_finrank_tangentSpace x).out
  have hcard : Fintype.card ι = 4 * (k + 1) := by
    rw [← Module.finrank_eq_card_basis b.toBasis, hdimE]
  let eqv : ι ≃ Fin (4 * (k + 1)) := Fintype.equivFinOfCardEq hcard
  let e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x) := b.reindex eqv
  rw [spinCov_curvatureTensor P S x e u v]
  congr 1
  have hb_eq :
      (∑ a : Fin (4 * (k + 1)), ∑ d : Fin (4 * (k + 1)),
          ⟪(leviCivitaConnection I M).curvatureTensor x u v (e a), e d⟫_ℝ •
            ((spinCliffordℝ P x (e a)).comp (spinCliffordℝ P x (e d)))) =
        ∑ i : ι, ∑ j : ι,
          ⟪(leviCivitaConnection I M).curvatureTensor x u v (b i), b j⟫_ℝ •
            ((spinCliffordℝ P x (b i)).comp (spinCliffordℝ P x (b j))) := by
    refine Fintype.sum_equiv eqv.symm _ _ fun a ↦ ?_
    refine Fintype.sum_equiv eqv.symm _ _ fun d ↦ ?_
    simp [e, OrthonormalBasis.reindex_apply]
  exact hb_eq

end SpinSpaceBundle

/-! ### 3. General-dimension Clifford–Dirac operator and Lichnerowicz–Weitzenböck formula -/

section GeneralCliffordDirac

/-- Algebraic Lichnerowicz quartic identity for any Clifford representation
`c i * c j + c j * c i = -2 δ_{ij} • 1`. -/
theorem lichnerowicz_quartic_eq_scalar_of_clifford {n : ℕ} {W : Type*}
    [AddCommGroup W] [Module ℝ W] (c : Fin n → Module.End ℝ W)
    (hc : ∀ i j : Fin n, c i * c j + c j * c i = (if i = j then (-2 : ℝ) else 0) • 1)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hskew1 : ∀ i j p q, R i j p q = -R j i p q)
    (hpair : ∀ i j p q, R i j p q = R p q i j)
    (hbianchi : ∀ i j p q, R i j p q + R j p i q + R p i j q = 0) :
    -(1 / 8 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        R i j p q • (c i * c j * c p * c q) =
      ((1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, R i j i j) • (1 : Module.End ℝ W) := by
  have hc_sq : ∀ i : Fin n, c i * c i = -(1 : Module.End ℝ W) := fun i ↦ by
    have h := hc i i
    simp only [↓reduceIte] at h
    rw [← two_smul ℝ] at h
    exact smul_right_injective (M := Module.End ℝ W) (by norm_num : (2 : ℝ) ≠ 0)
      (by dsimp only; rw [h]; module)
  have hc_anti : ∀ {i j : Fin n}, i ≠ j → c i * c j = -(c j * c i) := fun {i j} hij ↦ by
    have h := hc i j
    simp only [hij, ↓reduceIte, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hdiag1 : ∀ i p q, R i i p q = 0 := fun i p q ↦ by linarith [hskew1 i i p q]
  have htriple : ∀ q : Fin n,
      (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, R i j p q • (c i * c j * c p)) =
        (2 : ℝ) • ∑ j : Fin n, (∑ i : Fin n, R i j i q) • c j := by
    intro q
    have hcyclic : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
        if i ≠ j ∧ j ≠ p ∧ p ≠ i then R i j p q • (c i * c j * c p) else 0) = 0 := by
      have hperm : ∀ G : Fin n → Fin n → Fin n → ℝ,
          (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
            if i ≠ j ∧ j ≠ p ∧ p ≠ i then G i j p • (c i * c j * c p) else 0) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
            if i ≠ j ∧ j ≠ p ∧ p ≠ i then G j p i • (c i * c j * c p) else 0 := fun G ↦ by
        conv_lhs => arg 2; ext i; rw [sum_comm]
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun p _ ↦ ?_
        by_cases h : i ≠ j ∧ j ≠ p ∧ p ≠ i
        · have h' : j ≠ p ∧ p ≠ i ∧ i ≠ j := ⟨h.2.1, h.2.2, h.1⟩
          rw [ite_eq_left h', ite_eq_left h]
          congr 1
          rw [mul_assoc, hc_anti h.2.2, mul_neg, ← mul_assoc, hc_anti h.1.symm, neg_mul, neg_neg]
        · have h' : ¬(j ≠ p ∧ p ≠ i ∧ i ≠ j) := fun ⟨a, b, d⟩ ↦ h ⟨d, a, b⟩
          rw [ite_eq_right h', ite_eq_right h]
      have hperm1 := hperm (fun i j p ↦ R i j p q)
      have hperm2 := hperm1.trans (hperm (fun i j p ↦ R j p i q))
      have h3 : (3 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
          if i ≠ j ∧ j ≠ p ∧ p ≠ i then R i j p q • (c i * c j * c p) else 0) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
            if i ≠ j ∧ j ≠ p ∧ p ≠ i then
              (R i j p q + R j p i q + R p i j q) • (c i * c j * c p) else 0 := by
        have hthree : ∀ x : Module.End ℝ W, (3 : ℝ) • x = x + x + x := fun x ↦ by module
        rw [hthree]
        conv_lhs => arg 1; arg 2; rw [hperm1]
        conv_lhs => arg 2; rw [hperm2]
        simp_rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> simp [add_smul]
      have hz : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
          if i ≠ j ∧ j ≠ p ∧ p ≠ i then
            (R i j p q + R j p i q + R p i j q) • (c i * c j * c p) else 0) = 0 :=
        sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ sum_eq_zero fun p _ ↦ by
          split_ifs <;> simp [hbianchi i j p q]
      rw [hz] at h3
      exact smul_right_injective _ (by norm_num : (3 : ℝ) ≠ 0) (by simpa using h3)
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, R i j p q • (c i * c j * c p)) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
          if i ≠ j ∧ j ≠ p ∧ p ≠ i then R i j p q • (c i * c j * c p) else 0) +
        (∑ i : Fin n, ∑ j : Fin n, R i j i q • (c i * c j * c i)) +
        (∑ i : Fin n, ∑ j : Fin n, R i j j q • (c i * c j * c j)) := by
      have hterm : ∀ i j : Fin n,
          (∑ p : Fin n, R i j p q • (c i * c j * c p)) =
            (∑ p : Fin n,
              if i ≠ j ∧ j ≠ p ∧ p ≠ i then R i j p q • (c i * c j * c p) else 0) +
            R i j i q • (c i * c j * c i) + R i j j q • (c i * c j * c j) := fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simp [hdiag1]
        · rw [← sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n ↦ p ≠ i ∧ p ≠ j)]
          have h1 : (∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ p ≠ i ∧ p ≠ j),
              R i j p q • (c i * c j * c p)) =
              ∑ p : Fin n,
                if i ≠ j ∧ j ≠ p ∧ p ≠ i then R i j p q • (c i * c j * c p) else 0 := by
            rw [sum_filter]
            refine sum_congr rfl fun p _ ↦ ?_
            by_cases hp : p ≠ i ∧ p ≠ j
            · have : i ≠ j ∧ j ≠ p ∧ p ≠ i := ⟨hij, hp.2.symm, hp.1⟩
              simp [hp, this]
            · have : ¬(i ≠ j ∧ j ≠ p ∧ p ≠ i) := fun ⟨_, a, b⟩ ↦ hp ⟨b, a.symm⟩
              simp [hp, this]
          have h2 : Finset.univ.filter (fun p : Fin n ↦ ¬(p ≠ i ∧ p ≠ j)) = {i, j} := by
            ext p; simp; tauto
          rw [h1, h2, sum_pair hij, add_assoc]
      simp_rw [hterm, sum_add_distrib]
    rw [hsplit, hcyclic, zero_add]
    have hterm1 : (∑ i : Fin n, ∑ j : Fin n, R i j i q • (c i * c j * c i)) =
        ∑ j : Fin n, (∑ i : Fin n, R i j i q) • c j := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [sum_smul]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [hdiag1]
      · rw [mul_assoc, hc_anti (Ne.symm hij), mul_neg, ← mul_assoc, hc_sq,
          neg_mul, one_mul, neg_neg]
    have hterm2 : (∑ i : Fin n, ∑ j : Fin n, R i j j q • (c i * c j * c j)) =
        ∑ j : Fin n, (∑ i : Fin n, R i j i q) • c j :=
      sum_congr rfl fun j _ ↦ by
        rw [sum_smul]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [mul_assoc, hc_sq, mul_neg, mul_one, hskew1 j i i q, neg_smul, smul_neg, neg_neg]
    rw [hterm1, hterm2, two_smul]
  have hfull : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      R i j p q • (c i * c j * c p * c q)) =
      -(2 : ℝ) • ((∑ i : Fin n, ∑ j : Fin n, R i j i j) • (1 : Module.End ℝ W)) := by
    have hreord : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        R i j p q • (c i * c j * c p * c q)) =
        ∑ q : Fin n, (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
          R i j p q • (c i * c j * c p)) * c q := by
      simp_rw [sum_mul, smul_mul_assoc]
      calc ∑ i, ∑ j, ∑ p, ∑ q, R i j p q • (c i * c j * c p * c q)
          = ∑ i, ∑ j, ∑ q, ∑ p, R i j p q • (c i * c j * c p * c q) :=
              sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm
        _ = ∑ i, ∑ q, ∑ j, ∑ p, R i j p q • (c i * c j * c p * c q) :=
              sum_congr rfl fun _ _ ↦ sum_comm
        _ = ∑ q, ∑ i, ∑ j, ∑ p, R i j p q • (c i * c j * c p * c q) := sum_comm
    rw [hreord]
    simp_rw [htriple, smul_mul_assoc, sum_mul, smul_mul_assoc, ← smul_sum]
    have hsym_sum :
        (∑ q : Fin n, ∑ j : Fin n, (∑ i : Fin n, R i j i q) • (c j * c q)) =
        -((∑ i : Fin n, ∑ j : Fin n, R i j i j) • (1 : Module.End ℝ W)) := by
      have h2 : (2 : ℝ) • (∑ q : Fin n, ∑ j : Fin n,
            (∑ i : Fin n, R i j i q) • (c j * c q)) =
          ∑ q : Fin n, ∑ j : Fin n,
            (∑ i : Fin n, R i j i q) • (c j * c q + c q * c j) := by
        rw [two_smul]
        conv_lhs =>
          arg 2; rw [sum_comm]
          arg 2; ext q; arg 2; ext j
          rw [show (∑ i : Fin n, R i q i j) = ∑ i : Fin n, R i j i q from
            sum_congr rfl fun i _ ↦ (hpair i j i q).symm]
        simp_rw [← sum_add_distrib, ← smul_add]
      have hrhs : (∑ q : Fin n, ∑ j : Fin n,
            (∑ i : Fin n, R i j i q) • (c j * c q + c q * c j)) =
          (-2 : ℝ) • ((∑ i : Fin n, ∑ j : Fin n, R i j i j) • (1 : Module.End ℝ W)) := by
        simp_rw [hc]
        have hcollapse : ∀ q : Fin n,
            (∑ j : Fin n, (∑ i : Fin n, R i j i q) •
              ((if j = q then (-2 : ℝ) else 0) • (1 : Module.End ℝ W))) =
            (-2 : ℝ) • ((∑ i : Fin n, R i q i q) • (1 : Module.End ℝ W)) := fun q ↦ by
          rw [sum_eq_single q]
          · simp [smul_smul, mul_comm]
          · intro j _ hj; simp [hj]
          · intro h; exact False.elim (h (mem_univ _))
        simp_rw [hcollapse, ← smul_sum, ← sum_smul]
        congr 2; exact sum_comm
      rw [hrhs] at h2
      apply smul_right_injective (M := Module.End ℝ W) (r := (2 : ℝ)) two_ne_zero
      dsimp only; rw [h2, smul_neg, neg_smul]
    rw [hsym_sum, smul_neg, neg_smul]
  rw [hfull, smul_smul, smul_smul]; congr 1; ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V]

/-- General Clifford–Dirac operator `∑ a, c x (e a) (cov σ x (e a))` on an arbitrary smooth
vector bundle `(F, V)` over a Riemannian manifold `(M, g)` of any finite dimension. -/
@[expose] def cliffordDiracFun (cov : CovariantDerivative I F V)
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] Module.End ℝ (V x))
    (σ : Π y : M, V y) (x : M) : V x :=
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ a, c x (e a) (cov σ x (e a))

private def cliffordDiracBilinAt (cov : CovariantDerivative I F V)
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] Module.End ℝ (V x))
    (σ : Π y : M, V y) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] V x where
  toFun u :=
    { toFun := fun v ↦ c x u (cov σ x v)
      map_add' := fun v₁ v₂ ↦ by rw [map_add, map_add]
      map_smul' := fun r v ↦ by rw [map_smul, map_smul]; rfl }
  map_add' u₁ u₂ := by ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    map_add]
  map_smul' r u := by ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    map_smul, RingHom.id_apply]

theorem cliffordDiracFun_eq_sum (cov : CovariantDerivative I F V)
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] Module.End ℝ (V x))
    (σ : Π y : M, V y) {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cliffordDiracFun cov c σ x = ∑ a : ι, c x (b a) (cov σ x (b a)) := by
  let n := Module.finrank ℝ (TangentSpace I x)
  have hcard : Fintype.card ι = n := (Module.finrank_eq_card_basis b.toBasis).symm
  let eqv : ι ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let b' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x) := b.reindex eqv
  have hsum := OrthonormalBasis.sum_bilin_eq
    (stdOrthonormalBasis ℝ (TangentSpace I x)) b' (cliffordDiracBilinAt cov c σ x)
  refine hsum.trans (Fintype.sum_equiv eqv.symm _ _ fun a ↦ ?_)
  simp [cliffordDiracBilinAt, b', OrthonormalBasis.reindex_apply]

theorem cliffordDiracFun_congr_of_eventuallyEq (cov : CovariantDerivative I F V)
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] Module.End ℝ (V x))
    {σ₁ σ₂ : Π y : M, V y} {x : M}
    (hσ₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ₁ y)) x)
    (hσ₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ₂ y)) x)
    (h : ∀ᶠ y in 𝓝 x, σ₁ y = σ₂ y) :
    cliffordDiracFun cov c σ₁ x = cliffordDiracFun cov c σ₂ x := by
  have hcov := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ₁ hσ₂ Filter.univ_mem h
  simp only [cliffordDiracFun, hcov]

/-- Squared Clifford–Dirac Laplacian `D² σ = cliffordDiracFun cov c (cliffordDiracFun cov c σ)`. -/
@[expose] def cliffordLaplacianFun (cov : CovariantDerivative I F V)
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] Module.End ℝ (V x))
    (σ : Π y : M, V y) (x : M) : V x :=
  cliffordDiracFun cov c (cliffordDiracFun cov c σ) x

theorem cliffordLaplacianFun_def (cov : CovariantDerivative I F V)
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] Module.End ℝ (V x))
    (σ : Π y : M, V y) (x : M) :
    cliffordLaplacianFun cov c σ x = cliffordDiracFun cov c (cliffordDiracFun cov c σ) x :=
  rfl

variable [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [VectorBundle ℝ F V]

theorem contMDiffOn_cliffordDiracFun (cov : CovariantDerivative I F V)
    [cov.ContMDiffCovariantDerivative ∞]
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] Module.End ℝ (V x))
    (hc_smooth : ∀ {x₀ : M} {v : Π y : M, TangentSpace I y} {s : Π y : M, V y},
      CMDiffAt ∞ (T% v) x₀ →
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (s y)) x₀ →
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (c y (v y) (s y))) x₀)
    {W : Set M} (hW : IsOpen W) {σ : Π y : M, V y}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (σ y)) W) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F y (cliffordDiracFun cov c σ y)) W := by
  intro x₀ hx₀
  obtain ⟨U, hU_open, hx₀U, u, hu_frame, hu_orth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x) x₀
  let V' := W ∩ U
  have hV_open : IsOpen V' := hW.inter hU_open
  have hx₀V : x₀ ∈ V' := ⟨hx₀, hx₀U⟩
  have hcov_on : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z)
        y (cov σ y)) V' :=
    (contMDiffCovariantDerivativeOn_of_isOpen cov hV_open).contMDiff
      (hσ.mono Set.inter_subset_left)
  have hsum_cd : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F y
        (∑ a : Fin (Module.finrank ℝ E), c y (u a y) (cov σ y (u a y)))) V' := by
    refine ContMDiffOn.sum_section fun a _ y hy ↦ ?_
    have hu_at : CMDiffAt ∞ (T% (u a)) y := hu_frame.contMDiffAt hU_open hy.2 a
    have hcov_at : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
        (fun z ↦ TotalSpace.mk' F z (cov σ z (u a z))) y :=
      (hcov_on.contMDiffAt (hV_open.mem_nhds hy)).clm_bundle_apply hu_at
    exact (hc_smooth hu_at hcov_at).contMDiffWithinAt
  have heq : ∀ y ∈ V',
      TotalSpace.mk' F y (cliffordDiracFun cov c σ y) =
        TotalSpace.mk' F y
          (∑ a : Fin (Module.finrank ℝ E), c y (u a y) (cov σ y (u a y))) := fun y hy ↦ by
    congr 1
    let b := OrthonormalBasis.mk (hu_orth y hy.2) (hu_frame.generating hy.2)
    rw [cliffordDiracFun_eq_sum cov c σ b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hb : b a = u a y :=
      congrFun (OrthonormalBasis.coe_mk (hu_orth y hy.2) (hu_frame.generating hy.2)) a
    rw [hb]
  exact ((hsum_cd.congr heq).contMDiffAt (hV_open.mem_nhds hx₀V)).contMDiffWithinAt

theorem contMDiff_cliffordDiracFun (cov : CovariantDerivative I F V)
    [cov.ContMDiffCovariantDerivative ∞]
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] Module.End ℝ (V x))
    (hc_smooth : ∀ {x₀ : M} {v : Π y : M, TangentSpace I y} {s : Π y : M, V y},
      CMDiffAt ∞ (T% v) x₀ →
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (s y)) x₀ →
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (c y (v y) (s y))) x₀)
    {σ : Π y : M, V y}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (σ y))) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F y (cliffordDiracFun cov c σ y)) :=
  contMDiffOn_univ.mp (contMDiffOn_cliffordDiracFun cov c hc_smooth isOpen_univ hσ.contMDiffOn)

theorem cliffordLaplacianFun_congr_of_eventuallyEq (cov : CovariantDerivative I F V)
    [cov.ContMDiffCovariantDerivative ∞]
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] Module.End ℝ (V x))
    (hc_smooth : ∀ {x₀ : M} {v : Π y : M, TangentSpace I y} {s : Π y : M, V y},
      CMDiffAt ∞ (T% v) x₀ →
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (s y)) x₀ →
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (c y (v y) (s y))) x₀)
    {σ₁ σ₂ : Π y : M, V y} {U : Set M} (hU : IsOpen U)
    (hσ₁ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (σ₁ y)) U)
    (hσ₂ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (σ₂ y)) U)
    {x : M} (hx : x ∈ U) (h : ∀ y ∈ U, σ₁ y = σ₂ y) :
    cliffordLaplacianFun cov c σ₁ x = cliffordLaplacianFun cov c σ₂ x := by
  have hev : ∀ᶠ y in 𝓝 x, cliffordDiracFun cov c σ₁ y = cliffordDiracFun cov c σ₂ y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hevy : ∀ᶠ z in 𝓝 y, σ₁ z = σ₂ z := Filter.eventually_of_mem (hU.mem_nhds hy) h
    exact cliffordDiracFun_congr_of_eventuallyEq cov c
      ((hσ₁.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
      ((hσ₂.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)) hevy
  have hd1 : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F y (cliffordDiracFun cov c σ₁ y)) x :=
    ((contMDiffOn_cliffordDiracFun cov c hc_smooth hU hσ₁).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F y (cliffordDiracFun cov c σ₂ y)) x :=
    ((contMDiffOn_cliffordDiracFun cov c hc_smooth hU hσ₂).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  exact cliffordDiracFun_congr_of_eventuallyEq cov c hd1 hd2 hev

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem exists_local_cutoff_general {U : Set M} (hU : IsOpen U) {σ : Π y : M, V y}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (σ y)) U)
    {x : M} (hx : x ∈ U) :
    ∃ τ : Π y : M, V y,
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (τ y)) ∧
      ∀ᶠ y in 𝓝 x, τ y = σ y := by
  obtain ⟨ρ, -, hρ_supp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp (hU.mem_nhds hx)
  refine ⟨fun y ↦ ρ y • σ y, fun y ↦ ?_, ρ.eventuallyEq_one.mono fun y hy ↦ by simp [hy]⟩
  by_cases hy : y ∈ U
  · exact ρ.contMDiff.contMDiffAt.smul_section (hσ.contMDiffAt (hU.mem_nhds hy))
  · have hnot : y ∉ tsupport (ρ : M → ℝ) := fun h ↦ hy (hρ_supp h)
    have hzero : ∀ᶠ z in 𝓝 y, TotalSpace.mk' F (E := V) z (ρ z • σ z) =
        TotalSpace.mk' F (E := V) z 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
    exact (contMDiffAt_zeroSection _ _).congr_of_eventuallyEq hzero

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]

/-- **General Lichnerowicz–Weitzenböck formula**: on any smooth Riemannian manifold `(M, g)` of
arbitrary finite dimension, for any smooth bundle `(F, V)` with smooth connection `cov` and smooth
Clifford action `c` satisfying the covariant Leibniz rule and untwisted spinor curvature formula,
`(cliffordDiracFun cov c)² σ x = cov.roughLaplacian lc σ x + ((1 / 4) * R_scal x) • σ x`. -/
theorem cliffordLaplacianFun_eq_roughLaplacian_add
    (cov : CovariantDerivative I F V) [cov.ContMDiffCovariantDerivative ∞]
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] Module.End ℝ (V x))
    (hc_cliff : ∀ x : M, IsCliffordAction (c x))
    (hc_smooth : ∀ {x₀ : M} {v : Π y : M, TangentSpace I y} {s : Π y : M, V y},
      CMDiffAt ∞ (T% v) x₀ →
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (s y)) x₀ →
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (c y (v y) (s y))) x₀)
    (hc_leibniz : ∀ {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y},
      CMDiff ∞ (T% Y) →
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (s y)) →
      ∀ (y : M) (u : TangentSpace I y),
        cov (fun z ↦ c z (Y z) (s z)) y u =
          c y (leviCivitaConnection I M Y y u) (s y) + c y (Y y) (cov s y u))
    (hcurv : ∀ (y : M) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y))
      (u v : TangentSpace I y),
      cov.curvatureTensor y u v =
        (1 / 4 : ℝ) • ∑ a : Fin (Module.finrank ℝ E), ∑ d : Fin (Module.finrank ℝ E),
          ⟪(leviCivitaConnection I M).curvatureTensor y u v (b a), b d⟫_ℝ •
            (c y (b a) * c y (b d)))
    {σ : Π y : M, V y}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (σ y))) (x : M) :
    cliffordLaplacianFun cov c σ x =
      cov.roughLaplacian (leviCivitaConnection I M) σ x +
        ((1 / 4 : ℝ) * (leviCivitaConnection I M).scalarCurvature x) • σ x := by
  let lc := leviCivitaConnection I M
  let n := Module.finrank ℝ E
  obtain ⟨U, hU_open, hxU, Floc, hF_frame, hF_orth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (n := ∞) (F := E)
      (V := fun y : M ↦ TangentSpace I y) x
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk (hF_orth x hxU) (hF_frame.generating hxU)
  have hb_apply : ∀ i : Fin n, b i = Floc i x := fun i ↦
    congrFun (OrthonormalBasis.coe_mk (hF_orth x hxU) (hF_frame.generating hxU)) i
  obtain ⟨ρ, -, hρ_supp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp (hU_open.mem_nhds hxU)
  let Fg : Fin n → Π y : M, TangentSpace I y := fun i y ↦ ρ y • Floc i y
  have hFg_cd : ∀ i, CMDiff ∞ (T% (Fg i)) := fun i y ↦ by
    by_cases hy : y ∈ U
    · exact ρ.contMDiff.contMDiffAt.smul_section (hF_frame.contMDiffAt hU_open hy i)
    · have hnot : y ∉ tsupport (ρ : M → ℝ) := fun h ↦ hy (hρ_supp h)
      have hzero : ∀ᶠ z in 𝓝 y, TotalSpace.mk' E (E := TangentSpace I) z (Fg i z) =
          TotalSpace.mk' E (E := TangentSpace I) z 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with z hz
        simp [Fg, image_eq_zero_of_notMem_tsupport hz]
      exact (contMDiffAt_zeroSection _ _).congr_of_eventuallyEq hzero
  have hFg_eq : ∀ i, Fg i =ᶠ[𝓝 x] Floc i := fun i ↦
    ρ.eventuallyEq_one.mono fun y hy ↦ by dsimp only [Fg]; rw [show ρ y = 1 from hy, one_smul]
  have hFg_x : ∀ i, Fg i x = b i := fun i ↦ by rw [hb_apply, (hFg_eq i).self_of_nhds]
  have hcov_dirac : ∀ i : Fin n,
      cov (cliffordDiracFun cov c σ) x (b i) =
        ∑ j : Fin n, c x (b j) (cov.secondCovariantDerivative lc σ x (b i) (b j)) := fun i ↦ by
    let Dloc : Π y : M, V y := fun y ↦ ∑ j : Fin n, c y (Fg j y) (cov σ y (Fg j y))
    have hDloc_fun : Dloc = ∑ j : Fin n, fun y ↦ c y (Fg j y) (cov σ y (Fg j y)) :=
      funext fun y ↦ by simp [Dloc]
    have hterm_cd : ∀ j, ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun y ↦ TotalSpace.mk' F y (cov σ y (Fg j y))) := fun j ↦
      cov.contMDiff_apply (hFg_cd j) hσ
    have hDloc_eq : ∀ᶠ y in 𝓝 x, cliffordDiracFun cov c σ y = Dloc y := by
      filter_upwards [hU_open.mem_nhds hxU, ρ.eventuallyEq_one] with y hyU hρy
      let byF := OrthonormalBasis.mk (hF_orth y hyU) (hF_frame.generating hyU)
      rw [cliffordDiracFun_eq_sum cov c σ byF]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hby : byF j = Floc j y :=
        congrFun (OrthonormalBasis.coe_mk (hF_orth y hyU) (hF_frame.generating hyU)) j
      simp [Fg, hρy, hby]
    have hDloc_cd : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun y ↦ TotalSpace.mk' F y (Dloc y)) := fun y ↦
      ContMDiffAt.sum_section fun j _ ↦ hc_smooth (hFg_cd j y) (hterm_cd j y)
    have hD_md : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y ↦ TotalSpace.mk' F y (cliffordDiracFun cov c σ y)) x :=
      ((contMDiff_cliffordDiracFun cov c hc_smooth hσ) x).mdifferentiableAt (by simp)
    have hcov_eq := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hD_md ((hDloc_cd x).mdifferentiableAt (by simp)) Filter.univ_mem hDloc_eq
    have hcov_sum := TauCeti.Manifold.covariantDerivative_sum
      (s := (Finset.univ : Finset (Fin n))) cov.isCovariantDerivativeOnUniv (Set.mem_univ x)
      fun j _ ↦ (hc_smooth (hFg_cd j x) (hterm_cd j x)).mdifferentiableAt (by simp)
    rw [hcov_eq, hDloc_fun, hcov_sum, sum_apply]
    have hleib_term : ∀ j : Fin n,
        cov (fun y ↦ c y (Fg j y) (cov σ y (Fg j y))) x (b i) =
          c x (lc (Fg j) x (b i)) (cov σ x (b j)) +
            c x (b j) (cov (fun y ↦ cov σ y (Fg j y)) x (b i)) := fun j ↦ by
      rw [hc_leibniz (hFg_cd j) (hterm_cd j) x (b i), hFg_x j]
    have h2cov : ∀ j : Fin n,
        cov (fun y ↦ cov σ y (Fg j y)) x (b i) =
          cov.secondCovariantDerivative lc σ x (b i) (b j) + cov σ x (lc (Fg j) x (b i)) :=
      fun j ↦ by
        have hsec := cov.secondCovariantDerivative_apply lc hσ x (hFg_cd j) (b i)
        rw [hFg_x j] at hsec; exact eq_add_of_sub_eq hsec.symm
    simp_rw [hleib_term, Finset.sum_add_distrib, h2cov, map_add, Finset.sum_add_distrib]
    have hcancel :
        (∑ j : Fin n, c x (lc (Fg j) x (b i)) (cov σ x (b j))) +
          ∑ j : Fin n, c x (b j) (cov σ x (lc (Fg j) x (b i))) = 0 := by
      let ωc : Fin n → Fin n → ℝ := fun p j ↦ ⟪lc (Fg j) x (b i), b p⟫_ℝ
      have hω_skew : ∀ p j, ωc p j + ωc j p = 0 := fun p j ↦ by
        have hmc := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
          (FiberBundle.extend E (b i))
          ((hFg_cd j x).mdifferentiableAt (by simp)) ((hFg_cd p x).mdifferentiableAt (by simp))
        have hconst : (fun y ↦ ⟪Fg j y, Fg p y⟫_ℝ) =ᶠ[𝓝 x]
            fun _ ↦ if j = p then (1 : ℝ) else 0 := by
          filter_upwards [hU_open.mem_nhds hxU, ρ.eventuallyEq_one] with y hyU hρy
          dsimp only [Fg]; simp only [hρy, Pi.one_apply, one_smul]
          exact orthonormal_iff_ite.mp (hF_orth y hyU) j p
        dsimp only at hmc
        rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply,
          FiberBundle.extend_apply_self, hFg_x j, hFg_x p] at hmc
        rw [show ⟪b j, lc (Fg p) x (b i)⟫_ℝ = ⟪lc (Fg p) x (b i), b j⟫_ℝ from
          real_inner_comm _ _] at hmc
        exact hmc.symm
      have hdecomp : ∀ j, lc (Fg j) x (b i) = ∑ p, ωc p j • b p := fun j ↦ by
        have h := (b.sum_repr (lc (Fg j) x (b i))).symm
        simp only [OrthonormalBasis.repr_apply_apply] at h
        exact h.trans (Finset.sum_congr rfl fun p _ ↦ by rw [real_inner_comm])
      have hT1 : (∑ j, c x (lc (Fg j) x (b i)) (cov σ x (b j))) =
          ∑ j, ∑ p, ωc p j • c x (b p) (cov σ x (b j)) := Finset.sum_congr rfl fun j _ ↦ by
        rw [hdecomp j, map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, LinearMap.smul_apply]
      have hT2 : (∑ j, c x (b j) (cov σ x (lc (Fg j) x (b i)))) =
          ∑ j, ∑ p, ωc p j • c x (b j) (cov σ x (b p)) := Finset.sum_congr rfl fun j _ ↦ by
        rw [hdecomp j, map_sum, map_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, map_smul]
      rw [hT1, hT2, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j p ↦ ωc p j • c x (b p) (cov σ x (b j))), ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun p _ ↦ by
        rw [← add_smul, add_comm (ωc j p), hω_skew p j, zero_smul]
    calc (∑ j, c x (lc (Fg j) x (b i)) (cov σ x (b j))) +
          ((∑ j, c x (b j) (cov.secondCovariantDerivative lc σ x (b i) (b j))) +
            ∑ j, c x (b j) (cov σ x (lc (Fg j) x (b i))))
        = (∑ j, c x (b j) (cov.secondCovariantDerivative lc σ x (b i) (b j))) +
            ((∑ j, c x (lc (Fg j) x (b i)) (cov σ x (b j))) +
              ∑ j, c x (b j) (cov σ x (lc (Fg j) x (b i)))) := by abel
      _ = _ := by rw [hcancel, add_zero]
  let cB : Fin n → Module.End ℝ (V x) := fun i ↦ c x (b i)
  have hD2 : cliffordLaplacianFun cov c σ x =
      ∑ i : Fin n, ∑ j : Fin n,
        (cB i * cB j) (cov.secondCovariantDerivative lc σ x (b i) (b j)) := by
    rw [cliffordLaplacianFun, cliffordDiracFun_eq_sum cov c (cliffordDiracFun cov c σ) b]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcov_dirac i, map_sum]; rfl
  have hc_rel : ∀ i j : Fin n,
      cB i * cB j + cB j * cB i = (if i = j then (-2 : ℝ) else 0) • 1 := fun i j ↦ by
    have h := (isCliffordAction_def (c x)).mp (hc_cliff x) (b i) (b j)
    simpa [cB, orthonormal_iff_ite.mp b.orthonormal i j] using h
  have hsplit : (∑ i, ∑ j,
        (cB i * cB j) (cov.secondCovariantDerivative lc σ x (b i) (b j))) =
      cov.roughLaplacian lc σ x +
        (1 / 2 : ℝ) • ∑ i, ∑ j, (cB i * cB j)
          (cov.secondCovariantDerivative lc σ x (b i) (b j) -
            cov.secondCovariantDerivative lc σ x (b j) (b i)) := by
    have hdouble : (2 : ℝ) • (∑ i, ∑ j,
          (cB i * cB j) (cov.secondCovariantDerivative lc σ x (b i) (b j))) =
        (2 : ℝ) • cov.roughLaplacian lc σ x +
          ∑ i, ∑ j, (cB i * cB j)
            (cov.secondCovariantDerivative lc σ x (b i) (b j) -
              cov.secondCovariantDerivative lc σ x (b j) (b i)) := by
      have hsym : (∑ i, ∑ j,
            (cB i * cB j + cB j * cB i) (cov.secondCovariantDerivative lc σ x (b i) (b j))) =
          (2 : ℝ) • cov.roughLaplacian lc σ x := by
        simp_rw [hc_rel, LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply]
        have hcol : ∀ i, (∑ j, (if i = j then (-2 : ℝ) else 0) •
              cov.secondCovariantDerivative lc σ x (b i) (b j)) =
            (-2 : ℝ) • cov.secondCovariantDerivative lc σ x (b i) (b i) := fun i ↦ by
          rw [sum_eq_single i]
          · simp
          · intro j _ hij; simp [hij.symm]
          · intro h; exact False.elim (h (mem_univ i))
        simp_rw [hcol, ← smul_sum, cov.roughLaplacian_eq_sum lc σ x b, smul_neg, neg_smul]
      rw [← hsym, two_smul]
      have hswap : (∑ i, ∑ j,
            (cB j * cB i) (cov.secondCovariantDerivative lc σ x (b i) (b j))) =
          ∑ i, ∑ j, (cB i * cB j) (cov.secondCovariantDerivative lc σ x (b j) (b i)) := sum_comm
      simp_rw [LinearMap.add_apply, map_sub, sum_add_distrib, sum_sub_distrib, hswap]; abel
    apply smul_right_injective (M := V x) (r := (2 : ℝ)) two_ne_zero
    dsimp only; rw [smul_add, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
    exact hdouble
  have htor0 : lc.torsion = 0 := (isLeviCivitaConnection_leviCivitaConnection I).torsion
  have htor : lc.IsTorsionFree := (isTorsionFree_iff_torsion_eq_zero lc).2 htor0
  let R : Fin n → Fin n → Fin n → Fin n → ℝ :=
    fun i j p q ↦ ⟪lc.curvatureTensor x (b i) (b j) (b p), b q⟫_ℝ
  have hmcLC := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hR_skew1 : ∀ i j p q, R i j p q = -R j i p q := fun i j p q ↦ by
    simpa only [R, riemannCurvatureTensor_apply] using
      lc.riemannCurvatureTensor_antisymm_first x (b i) (b j) (b p) (b q)
  have hR_pair : ∀ i j p q, R i j p q = R p q i j := fun i j p q ↦ by
    have h := IsMetricCompatible.riemannCurvatureTensor_swap_pairs (cov := lc) hmcLC htor0 x
      (b i) (b j) (b q) (b p)
    have h1 := lc.riemannCurvatureTensor_antisymm_first x (b q) (b p) (b i) (b j)
    have h2 := IsMetricCompatible.riemannCurvatureTensor_antisymm_last (cov := lc) hmcLC x
      (b p) (b q) (b i) (b j)
    have h3 := IsMetricCompatible.riemannCurvatureTensor_antisymm_last (cov := lc) hmcLC x
      (b i) (b j) (b q) (b p)
    simp only [R, riemannCurvatureTensor_apply] at h h1 h2 h3 ⊢; linarith
  have hR_bianchi : ∀ i j p q, R i j p q + R j p i q + R p i j q = 0 := fun i j p q ↦ by
    have h := lc.riemannCurvatureTensor_cyclic_eq_zero htor0 x (b i) (b j) (b p) (b q)
    simpa only [R, riemannCurvatureTensor_apply] using h
  have hlich := congrArg (fun T : Module.End ℝ (V x) ↦ T (σ x))
    (lichnerowicz_quartic_eq_scalar_of_clifford cB hc_rel R hR_skew1 hR_pair hR_bianchi)
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Module.End.one_eq_id,
    LinearMap.id_apply] at hlich
  have hscal : -(∑ i, ∑ j, R i j i j) = lc.scalarCurvature x := by
    rw [lc.scalarCurvature_eq_sum_riemannCurvatureTensor x b, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hanti := lc.riemannCurvatureTensor_antisymm_first x (b i) (b j) (b i) (b j)
    simpa only [R, riemannCurvatureTensor_apply] using neg_eq_iff_eq_neg.mpr hanti
  have hcurv_sum :
      (1 / 2 : ℝ) • ∑ i, ∑ j, (cB i * cB j)
          (cov.secondCovariantDerivative lc σ x (b i) (b j) -
            cov.secondCovariantDerivative lc σ x (b j) (b i)) =
        ((1 / 4 : ℝ) * lc.scalarCurvature x) • σ x := by
    have hricci : ∀ i j,
        cov.secondCovariantDerivative lc σ x (b i) (b j) -
          cov.secondCovariantDerivative lc σ x (b j) (b i) =
          (1 / 4 : ℝ) • ∑ p, ∑ q, R i j p q • (cB p * cB q) (σ x) := fun i j ↦ by
      rw [cov.secondCovariantDerivative_sub_swap_of_isTorsionFree lc htor hσ x,
        hcurv x b (b i) (b j)]
      simp only [R, cB, lc, LinearMap.smul_apply, LinearMap.sum_apply]; rfl
    simp_rw [hricci, map_smul, map_sum, map_smul, ← smul_sum, smul_smul]
    rw [show (1 / 2 : ℝ) * (1 / 4 : ℝ) = 1 / 8 by norm_num]
    have hmul4 :
        (∑ i, ∑ j, ∑ p, ∑ q, R i j p q • (cB i * cB j) ((cB p * cB q) (σ x))) =
          ∑ i, ∑ j, ∑ p, ∑ q, R i j p q • (cB i * cB j * cB p * cB q) (σ x) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]
    rw [hmul4]
    have hneg := congrArg (fun u : V x ↦ -u) hlich
    rw [← neg_smul, neg_neg] at hneg
    rw [hneg, ← neg_smul, ← mul_neg, hscal]
  rw [hD2]
  change (∑ i, ∑ j, (cB i * cB j) (cov.secondCovariantDerivative lc σ x (b i) (b j))) = _
  rw [hsplit, hcurv_sum]

/-- General local Weitzenböck product rule on an open set `U` in arbitrary finite dimension:
`D²(f • σ) x = f x • D² σ x - 2 • ∇_{grad f} σ - (Δ_LB f x) • σ x`. -/
theorem cliffordLaplacianFun_smul_on
    (cov : CovariantDerivative I F V) [cov.ContMDiffCovariantDerivative ∞]
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] Module.End ℝ (V x))
    (hc_cliff : ∀ x : M, IsCliffordAction (c x))
    (hc_smooth : ∀ {x₀ : M} {v : Π y : M, TangentSpace I y} {s : Π y : M, V y},
      CMDiffAt ∞ (T% v) x₀ →
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (s y)) x₀ →
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (c y (v y) (s y))) x₀)
    (hc_leibniz : ∀ {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y},
      CMDiff ∞ (T% Y) →
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (s y)) →
      ∀ (y : M) (u : TangentSpace I y),
        cov (fun z ↦ c z (Y z) (s z)) y u =
          c y (leviCivitaConnection I M Y y u) (s y) + c y (Y y) (cov s y u))
    (hcurv : ∀ (y : M) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y))
      (u v : TangentSpace I y),
      cov.curvatureTensor y u v =
        (1 / 4 : ℝ) • ∑ a : Fin (Module.finrank ℝ E), ∑ d : Fin (Module.finrank ℝ E),
          ⟪(leviCivitaConnection I M).curvatureTensor y u v (b a), b d⟫_ℝ •
            (c y (b a) * c y (b d)))
    {U : Set M} (hU : IsOpen U) {f : M → ℝ} {σ : Π y : M, V y}
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U)
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (σ y)) U)
    {x : M} (hx : x ∈ U) :
    cliffordLaplacianFun cov c (fun y ↦ f y • σ y) x =
      f x • cliffordLaplacianFun cov c σ x -
        (2 : ℝ) • cov σ x (TauCeti.Manifold.mgradient I f x) -
        TauCeti.Manifold.laplaceBeltrami I f x • σ x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨ρ, -, hρ_supp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp (hU.mem_nhds hx)
  let fg : M → ℝ := fun y ↦ ρ y * f y
  have hfg_cd : ContMDiff I 𝓘(ℝ) ∞ fg := fun y ↦ by
    by_cases hy : y ∈ U
    · exact ρ.contMDiff.contMDiffAt.mul (hf.contMDiffAt (hU.mem_nhds hy))
    · have hnot : y ∉ tsupport (ρ : M → ℝ) := fun h ↦ hy (hρ_supp h)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with z hz
      simp [fg, image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨τ, hτ_cd, hτ_eq⟩ := exists_local_cutoff_general hU hσ hx
  have hfg_eq : fg =ᶠ[𝓝 x] f := ρ.eventuallyEq_one.mono fun y hy ↦ by simp [fg, hy]
  have hτ_at : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (τ y)) x :=
    (hτ_cd x).mdifferentiableAt (by simp)
  have hσ_at : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x :=
    (hσ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hf_prod_cd : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (f y • σ y)) U :=
    hf.smul_section hσ
  have hfgτ_cd : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y ((fg • τ) y)) :=
    hfg_cd.smul_section hτ_cd
  have hev_prod : ∀ᶠ y in 𝓝 x, (fg • τ) y = f y • σ y :=
    hfg_eq.and hτ_eq |>.mono fun y ⟨h1, h2⟩ ↦ by simp [h1, h2]
  obtain ⟨V', hV_sub, hV_open, hxV⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hx) hev_prod)
  have hlap_prod :
      cliffordLaplacianFun cov c (fun y ↦ f y • σ y) x =
        cliffordLaplacianFun cov c (fg • τ) x :=
    cliffordLaplacianFun_congr_of_eventuallyEq cov c hc_smooth hV_open
      (hf_prod_cd.mono (hV_sub.trans Set.inter_subset_left)) hfgτ_cd.contMDiffOn hxV
      fun _ hy ↦ (hV_sub hy).2.symm
  obtain ⟨W, hW_sub, hW_open, hxW⟩ := mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hx) hτ_eq)
  have hlap_τ : cliffordLaplacianFun cov c τ x = cliffordLaplacianFun cov c σ x :=
    cliffordLaplacianFun_congr_of_eventuallyEq cov c hc_smooth hW_open hτ_cd.contMDiffOn
      (hσ.mono (hW_sub.trans Set.inter_subset_left)) hxW fun _ hy ↦ (hW_sub hy).2
  have hcov_eq : cov τ x = cov σ x :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hτ_at hσ_at Filter.univ_mem hτ_eq
  have hgrad_eq : TauCeti.Manifold.mgradient I fg x = TauCeti.Manifold.mgradient I f x := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient, hfg_eq.mvfderiv_eq]
  have hlb_eq : TauCeti.Manifold.laplaceBeltrami I fg x =
      TauCeti.Manifold.laplaceBeltrami I f x := by
    obtain ⟨O, hO_sub, hO_open, hxO⟩ := mem_nhds_iff.mp hfg_eq
    have hgrad_ev : (fun y ↦ TauCeti.Manifold.mgradient I fg y) =ᶠ[𝓝 x]
        fun y ↦ TauCeti.Manifold.mgradient I f y := Filter.eventually_of_mem (hO_open.mem_nhds hxO)
      fun y hy ↦ @ext_inner_right ℝ (TangentSpace I y) _ _ _ _ _ fun _ ↦ by
        have heq_y : fg =ᶠ[𝓝 y] f := Filter.eventually_of_mem (hO_open.mem_nhds hy) hO_sub
        rw [TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient, heq_y.mvfderiv_eq]
    have hgrad_fg : MDiffAt (T% (TauCeti.Manifold.mgradient I fg)) x := by
      let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
      exact (TauCeti.Manifold.contMDiff_mgradient (n := (1 : ℕ∞ω))
        (hfg_cd.of_le (by simp)) x).mdifferentiableAt (by simp)
    have hgrad_f : MDiffAt (T% (TauCeti.Manifold.mgradient I f)) x :=
      hgrad_fg.congr_of_eventuallyEq
        (hgrad_ev.mono fun y hy ↦ congrArg (TotalSpace.mk' E y) hy.symm)
    rw [TauCeti.Manifold.laplaceBeltrami_def, TauCeti.Manifold.laplaceBeltrami_def,
      TauCeti.Manifold.divergence_def, TauCeti.Manifold.divergence_def,
      (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hgrad_fg hgrad_f Filter.univ_mem hgrad_ev]
  rw [hlap_prod,
    cliffordLaplacianFun_eq_roughLaplacian_add cov c hc_cliff hc_smooth hc_leibniz hcurv
      hfgτ_cd x,
    cov.roughLaplacian_smul hfg_cd hτ_cd x, ← hlap_τ,
    cliffordLaplacianFun_eq_roughLaplacian_add cov c hc_cliff hc_smooth hc_leibniz hcurv
      hτ_cd x,
    hcov_eq, hgrad_eq, hlb_eq, hfg_eq.self_of_nhds, hτ_eq.self_of_nhds, hev_prod.self_of_nhds]
  rw [smul_add, smul_comm (f x)]
  abel

end GeneralCliffordDirac

/-! ### 4. Geometric Spin Dirac operator `spinDiracFun`, `spinLaplacianFun`, and Lichnerowicz -/

section Lichnerowicz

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
  {Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
    Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
    Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

/-- Total geometric Spin Dirac operator `∑ a, c(e_a) ∇_{e_a} σ` on `SpinSpace P`. -/
@[expose] def spinDiracFun (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (σ : Π y : M, SpinSpace P y) (x : M) : SpinSpace P x :=
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ a, spinClifford P x (e a) (spinCov P S σ x (e a))

private theorem spinDiracFun_eq_cliffordDiracFun (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) (σ : Π y : M, SpinSpace P y) (x : M) :
    spinDiracFun P S σ x =
      cliffordDiracFun (spinCov P S) (fun y ↦ spinCliffordℝ P y) σ x :=
  rfl

theorem spinDiracFun_eq_sum (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (σ : Π y : M, SpinSpace P y) {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    spinDiracFun P S σ x = ∑ a : ι, spinClifford P x (b a) (spinCov P S σ x (b a)) :=
  cliffordDiracFun_eq_sum (spinCov P S) (fun y ↦ spinCliffordℝ P y) σ b

theorem spinDiracFun_apply_prod (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (σ : Π y : M, SpinSpace P y) (x : M) :
    spinDiracFun P S σ x =
      (geomDiracNegFun P S (fun y ↦ (σ y).2) x, geomDiracPosFun P S (fun y ↦ (σ y).1) x) := by
  simp only [spinDiracFun, geomDiracNegFun_def, geomDiracPosFun_def]
  have hterm : ∀ a,
      spinClifford P x (stdOrthonormalBasis ℝ (TangentSpace I x) a)
        (spinCov P S σ x (stdOrthonormalBasis ℝ (TangentSpace I x) a)) =
      (sigmaNegCLM hD x (stdOrthonormalBasis ℝ (TangentSpace I x) a)
          (S.covNeg (fun y ↦ (σ y).2) x (stdOrthonormalBasis ℝ (TangentSpace I x) a)),
        sigmaPosCLM hD x (stdOrthonormalBasis ℝ (TangentSpace I x) a)
          (S.covPos (fun y ↦ (σ y).1) x (stdOrthonormalBasis ℝ (TangentSpace I x) a))) :=
    fun a ↦ by rw [spinClifford_apply, spinCov_apply, chiralClifford_apply]
  have hsum :
      (∑ a, spinClifford P x (stdOrthonormalBasis ℝ (TangentSpace I x) a)
        (spinCov P S σ x (stdOrthonormalBasis ℝ (TangentSpace I x) a))) =
      ∑ a, (sigmaNegCLM hD x (stdOrthonormalBasis ℝ (TangentSpace I x) a)
          (S.covNeg (fun y ↦ (σ y).2) x (stdOrthonormalBasis ℝ (TangentSpace I x) a)),
        sigmaPosCLM hD x (stdOrthonormalBasis ℝ (TangentSpace I x) a)
          (S.covPos (fun y ↦ (σ y).1) x (stdOrthonormalBasis ℝ (TangentSpace I x) a))) :=
    Finset.sum_congr rfl fun a _ ↦ hterm a
  rw [hsum]
  exact Prod.ext Prod.fst_sum Prod.snd_sum

theorem contMDiffOn_spinDiracFun (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {W : Set M} (hW : IsOpen W) {σ : Π y : M, SpinSpace P y}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σ y)) W) :
    ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (spinDiracFun P S σ y)) W := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  exact contMDiffOn_cliffordDiracFun (spinCov P S) (fun y ↦ spinCliffordℝ P y)
    (fun hv hs ↦ contMDiffAt_spinClifford_apply P hv hs) hW hσ

theorem contMDiff_spinDiracFun (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {σ : Π y : M, SpinSpace P y}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σ y))) :
    ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (spinDiracFun P S σ y)) :=
  contMDiffOn_univ.mp (contMDiffOn_spinDiracFun P S isOpen_univ hσ.contMDiffOn)

theorem spinDiracFun_congr_of_eventuallyEq (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {σ₁ σ₂ : Π y : M, SpinSpace P y} {x : M}
    (hσ₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σ₁ y)) x)
    (hσ₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σ₂ y)) x)
    (h : ∀ᶠ y in 𝓝 x, σ₁ y = σ₂ y) :
    spinDiracFun P S σ₁ x = spinDiracFun P S σ₂ x :=
  cliffordDiracFun_congr_of_eventuallyEq (spinCov P S) (fun y ↦ spinCliffordℝ P y) hσ₁ hσ₂ h

/-- Spin Dirac Laplacian `D² σ = spinDiracFun (spinDiracFun σ)` on `SpinSpace P`. -/
@[expose] def spinLaplacianFun (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (σ : Π y : M, SpinSpace P y) (x : M) : SpinSpace P x :=
  spinDiracFun P S (spinDiracFun P S σ) x

theorem spinLaplacianFun_def (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (σ : Π y : M, SpinSpace P y) (x : M) :
    spinLaplacianFun P S σ x = spinDiracFun P S (spinDiracFun P S σ) x :=
  rfl

theorem spinLaplacianFun_apply_prod (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (σ : Π y : M, SpinSpace P y) (x : M) :
    spinLaplacianFun P S σ x =
      (geomDiracNegFun P S (geomDiracPosFun P S (fun y ↦ (σ y).1)) x,
        geomDiracPosFun P S (geomDiracNegFun P S (fun y ↦ (σ y).2)) x) := by
  rw [spinLaplacianFun_def, spinDiracFun_apply_prod]
  have hf1 : (fun y ↦ (spinDiracFun P S σ y).1) = geomDiracNegFun P S (fun y ↦ (σ y).2) :=
    funext fun y ↦ congrArg Prod.fst (spinDiracFun_apply_prod P S σ y)
  have hf2 : (fun y ↦ (spinDiracFun P S σ y).2) = geomDiracPosFun P S (fun y ↦ (σ y).1) :=
    funext fun y ↦ congrArg Prod.snd (spinDiracFun_apply_prod P S σ y)
  rw [hf1, hf2]

theorem spinLaplacianFun_congr_of_eventuallyEq (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {σ₁ σ₂ : Π y : M, SpinSpace P y} {U : Set M}
    (hU : IsOpen U)
    (hσ₁ : ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σ₁ y)) U)
    (hσ₂ : ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σ₂ y)) U)
    {x : M} (hx : x ∈ U) (h : ∀ y ∈ U, σ₁ y = σ₂ y) :
    spinLaplacianFun P S σ₁ x = spinLaplacianFun P S σ₂ x := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  exact cliffordLaplacianFun_congr_of_eventuallyEq (spinCov P S) (fun y ↦ spinCliffordℝ P y)
    (fun hv hs ↦ contMDiffAt_spinClifford_apply P hv hs) hU hσ₁ hσ₂ hx h

/-- **Lichnerowicz–Weitzenböck formula for the untwisted geometric Spin Dirac operator**:
for every smooth section `σ : Π y, SpinSpace P y`,
`(spinDiracFun P S)² σ x = ∇*∇ σ x + ((1 / 4) * R_scal x) • σ x`. -/
theorem spinLaplacianFun_eq_roughLaplacian_add (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {σ : Π y : M, SpinSpace P y}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σ y))) (x : M) :
    spinLaplacianFun P S σ x =
      (spinCov P S).roughLaplacian (leviCivitaConnection I M) σ x +
        ((1 / 4 : ℝ) * (leviCivitaConnection I M).scalarCurvature x) • σ x := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  exact cliffordLaplacianFun_eq_roughLaplacian_add (spinCov P S) (fun y ↦ spinCliffordℝ P y)
    (fun y ↦ isCliffordAction_spinClifford P y)
    (fun hv hs ↦ contMDiffAt_spinClifford_apply P hv hs)
    (fun hY hs y u ↦ spinCov_leibniz_spinClifford P S hY hs y u)
    (fun y b u v ↦ spinCov_curvatureTensor_eq_sum P S y b u v) hσ x

/-- Local Weitzenböck product rule on an open set `U`:
`D²(f • σ) x = f x • D² σ x - 2 • ∇_{grad f} σ - (Δ_LB f x) • σ x`. -/
theorem spinLaplacianFun_smul_on (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {U : Set M} (hU : IsOpen U) {f : M → ℝ} {σ : Π y : M, SpinSpace P y}
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U)
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σ y)) U)
    {x : M} (hx : x ∈ U) :
    spinLaplacianFun P S (fun y ↦ f y • σ y) x =
      f x • spinLaplacianFun P S σ x -
        (2 : ℝ) • spinCov P S σ x (TauCeti.Manifold.mgradient I f x) -
        TauCeti.Manifold.laplaceBeltrami I f x • σ x := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  exact cliffordLaplacianFun_smul_on (spinCov P S) (fun y ↦ spinCliffordℝ P y)
    (fun y ↦ isCliffordAction_spinClifford P y)
    (fun hv hs ↦ contMDiffAt_spinClifford_apply P hv hs)
    (fun hY hs y u ↦ spinCov_leibniz_spinClifford P S hY hs y u)
    (fun y b u v ↦ spinCov_curvatureTensor_eq_sum P S y b u v) hU hf hσ hx

end Lichnerowicz

end PaperLib.Geometry.IndexTheory
