/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinLeibniz
public import TauCeti.Topology.Algebra.Module.BilinearForm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Metric-Compatible Clifford Connections on Chiral Spinor Bundles

Given an untwisted chiral Spin Dirac pair `(Dpos, Dneg)` and a Clifford-skew smooth Hermitian
metric pair `P : SpinHermitianPair hD`, constructs smooth `ℂ`-linear covariant derivatives
`(covPos, covNeg)` on `(Spos, Sneg)` that:

1. are compatible with `(P.metricPos, P.metricNeg)` (and hence with the Hermitian metrics);
2. satisfy the covariant Clifford Leibniz rule with respect to the Levi-Civita connection and
   `(σ⁺, σ⁻)`; and
3. have curvature tensor equal to the untwisted Levi-Civita spinor curvature.

## Main declarations

- `TauCeti.SpinCliffordConnection`: bundled data of metric-compatible Clifford-Leibniz spin
  connections `(covPos, covNeg)` with untwisted Levi-Civita spinor curvature.
- `TauCeti.exists_spinCliffordConnection`: existence of `SpinCliffordConnection hD P` from
  `HasUntwistedSpinCurvature Dpos Dneg`.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Finset Module Set TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

open TauCeti

namespace IndexTheory

/-! ### 1. Direct-sum real metric on `Spos ×ᵇ Sneg` and its defect tensor -/

section SpinClifford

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
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}

/-- The direct-sum smooth real bilinear metric `P.metricPos ⊕ P.metricNeg` on
`Spos ×ᵇ Sneg`. -/
private def prodMetric {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (y : M) :
    (Spos ×ᵇ Sneg) y →L[ℝ] (Spos ×ᵇ Sneg) y →L[ℝ] ℝ :=
  ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.fst ℝ (Spos y) (Sneg y))).comp
      ((P.metricPos.inner y).comp (ContinuousLinearMap.fst ℝ (Spos y) (Sneg y)))) +
    ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.snd ℝ (Spos y) (Sneg y))).comp
      ((P.metricNeg.inner y).comp (ContinuousLinearMap.snd ℝ (Spos y) (Sneg y))))

@[simp]
private theorem prodMetric_apply {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (y : M) (s t : (Spos ×ᵇ Sneg) y) :
    prodMetric P y s t = P.metricPos.inner y s.1 t.1 + P.metricNeg.inner y s.2 t.2 := by
  rfl

private theorem prodMetric_symm {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (y : M) (s t : (Spos ×ᵇ Sneg) y) :
    prodMetric P y s t = prodMetric P y t s := by
  simp only [prodMetric_apply, P.metricPos.symm, P.metricNeg.symm]

private theorem prodMetric_pos {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (y : M) (s : (Spos ×ᵇ Sneg) y) (hs : s ≠ 0) :
    0 < prodMetric P y s s := by
  by_cases h1 : s.1 = 0
  · by_cases h2 : s.2 = 0
    · exact False.elim (hs (Prod.ext h1 h2))
    · simp only [prodMetric_apply, h1, map_zero, zero_add]
      exact P.metricNeg.pos y s.2 h2
  · have h2 : 0 ≤ P.metricNeg.inner y s.2 s.2 := by
      by_cases h : s.2 = 0
      · simp [h]
      · exact (P.metricNeg.pos y s.2 h).le
    exact add_pos_of_pos_of_nonneg (P.metricPos.pos y s.1 h1) h2

private theorem prodMetric_smul_I {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (y : M) (s t : (Spos ×ᵇ Sneg) y) :
    prodMetric P y (Complex.I • s) (Complex.I • t) = prodMetric P y s t := by
  simp only [prodMetric_apply, Prod.smul_fst, Prod.smul_snd, P.inner_smul_I_pos,
    P.inner_smul_I_neg]

private theorem prodMetric_chiralClifford_skew {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (y : M) (v : TangentSpace I y) (s t : (Spos ×ᵇ Sneg) y) :
    prodMetric P y (chiralClifford hD y v s) t =
      -prodMetric P y s (chiralClifford hD y v t) := by
  rcases s with ⟨s1, s2⟩
  rcases t with ⟨t1, t2⟩
  rw [prodMetric_apply, prodMetric_apply, chiralClifford_apply, chiralClifford_apply]
  have h1 := P.inner_sigmaPos_eq_neg y v t1 s2
  rw [P.metricNeg.symm y (sigmaPosCLM hD y v t1) s2,
    P.metricPos.symm y t1 (sigmaNegCLM hD y v s2)] at h1
  have h2 := P.inner_sigmaPos_eq_neg y v s1 t2
  linarith [h1, h2]

private theorem contMDiff_prodMetric {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) :
    ContMDiff I (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] (Fpos × Fneg) →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg) →L[ℝ] ℝ)
        (E := fun z ↦ (Spos ×ᵇ Sneg) z →L[ℝ] (Spos ×ᵇ Sneg) z →L[ℝ] ℝ)
        y (prodMetric P y)) := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : ∀ x, ContinuousAdd ((Spos ×ᵇ Sneg) x →L[ℝ] ℝ) := fun _ ↦ inferInstance
  let _ : ∀ x, ContinuousSMul ℝ ((Spos ×ᵇ Sneg) x →L[ℝ] ℝ) := fun _ ↦ inferInstance
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := Spos ×ᵇ Sneg)
    (W := fun z ↦ (Spos ×ᵇ Sneg) z →L[ℝ] ℝ) (prodMetric P)).2 fun u hu ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := Spos ×ᵇ Sneg) (W := Bundle.Trivial M ℝ)
    (fun y ↦ (prodMetric P y (u y) :
      (Spos ×ᵇ Sneg) y →L[ℝ] Bundle.Trivial M ℝ y))).2 fun w hw x ↦ ?_
  have hu' := (Bundle.contMDiffAt_totalSpace_prod_iff (f := fun y ↦ TotalSpace.mk' (Fpos × Fneg)
    (E := Spos ×ᵇ Sneg) y (u y))).1 (hu x)
  have hw' := (Bundle.contMDiffAt_totalSpace_prod_iff (f := fun y ↦ TotalSpace.mk' (Fpos × Fneg)
    (E := Spos ×ᵇ Sneg) y (w y))).1 (hw x)
  have h1 := ((P.metricPos.contMDiff x).clm_bundle_apply hu'.1).clm_bundle_apply hw'.1
  have h2 := ((P.metricNeg.contMDiff x).clm_bundle_apply hu'.2).clm_bundle_apply hw'.2
  exact h1.add_section h2

private theorem mdiffAt_prodMetric_eval {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) {σ τ : Π y : M, (Spos ×ᵇ Sneg) y} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) x)
    (hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (τ y)) x) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ prodMetric P y (σ y) (τ y)) x := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : ∀ z, ContinuousAdd ((Spos ×ᵇ Sneg) z →L[ℝ] ℝ) := fun _ ↦ inferInstance
  let _ : ∀ z, ContinuousSMul ℝ ((Spos ×ᵇ Sneg) z →L[ℝ] ℝ) := fun _ ↦ inferInstance
  have hB :
      MDifferentiableAt I (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] (Fpos × Fneg) →L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg) →L[ℝ] ℝ)
          (E := fun z ↦ (Spos ×ᵇ Sneg) z →L[ℝ] (Spos ×ᵇ Sneg) z →L[ℝ] ℝ)
          y (prodMetric P y)) x :=
    (contMDiff_prodMetric P x).mdifferentiableAt (by simp)
  have hev := (hB.clm_bundle_apply hσ).clm_bundle_apply hτ
  simpa only [mdifferentiableAt_section, Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.trivialization_apply] using hev

private def prodMetricDefectAux {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (σ τ : Π y : M, (Spos ×ᵇ Sneg) y) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  d% (fun y ↦ prodMetric P y (σ y) (τ y)) x -
    (prodMetric P x (τ x)).comp (cov σ x) -
    (prodMetric P x (σ x)).comp (cov τ x)

private theorem prodMetricDefectAux_apply {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (σ τ : Π y : M, (Spos ×ᵇ Sneg) y) {x : M} (u : TangentSpace I x) :
    prodMetricDefectAux P cov σ τ x u =
      mvfderiv I (fun y ↦ prodMetric P y (σ y) (τ y)) x u -
        prodMetric P x (cov σ x u) (τ x) - prodMetric P x (σ x) (cov τ x u) := by
  simp only [prodMetricDefectAux, sub_apply, ContinuousLinearMap.comp_apply,
    prodMetric_symm P x (τ x)]

private theorem tensorial_prodMetricDefectAux₁ {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (τ : Π y : M, (Spos ×ᵇ Sneg) y) {x : M}
    (hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (τ y)) x) :
    TensorialAt I (Fpos × Fneg) (prodMetricDefectAux P cov · τ x) x where
  smul {f σ} hf hσ := by
    ext u
    have hfx : (f • σ) x = f x • σ x := rfl
    have hsm : (fun y ↦ prodMetric P y ((f • σ) y) (τ y)) =
        fun y ↦ f y * prodMetric P y (σ y) (τ y) := by
      ext y
      change prodMetric P y (f y • σ y) (τ y) = f y * prodMetric P y (σ y) (τ y)
      rw [(prodMetric P y).map_smul, smul_apply, smul_eq_mul]
    rw [prodMetricDefectAux_apply, hsm, hfx,
      mvfderiv_fun_mul hf (mdiffAt_prodMetric_eval P hσ hτ),
      cov.isCovariantDerivativeOnUniv.leibniz hσ hf (Set.mem_univ x)]
    simp only [prodMetricDefectAux_apply, add_apply, smul_apply, map_add, map_smul,
      smul_eq_mul, ContinuousLinearMap.smulRight_apply]
    ring
  add {σ σ'} hσ hσ' := by
    ext u
    have hadd : (fun y ↦ prodMetric P y ((σ + σ') y) (τ y)) =
        fun y ↦ prodMetric P y (σ y) (τ y) + prodMetric P y (σ' y) (τ y) := by
      ext y; rw [Pi.add_apply, (prodMetric P y).map_add, add_apply]
    rw [prodMetricDefectAux_apply, hadd,
      mvfderiv_fun_add (mdiffAt_prodMetric_eval P hσ hτ) (mdiffAt_prodMetric_eval P hσ' hτ),
      cov.isCovariantDerivativeOnUniv.add hσ hσ' (Set.mem_univ x)]
    simp only [prodMetricDefectAux_apply, Pi.add_apply, add_apply, map_add]
    abel

private theorem tensorial_prodMetricDefectAux₂ {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (σ : Π y : M, (Spos ×ᵇ Sneg) y) {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) x) :
    TensorialAt I (Fpos × Fneg) (prodMetricDefectAux P cov σ · x) x where
  smul {f τ} hf hτ := by
    ext u
    have hfx : (f • τ) x = f x • τ x := rfl
    have hsm : (fun y ↦ prodMetric P y (σ y) ((f • τ) y)) =
        fun y ↦ f y * prodMetric P y (σ y) (τ y) := by
      ext y
      change prodMetric P y (σ y) (f y • τ y) = f y * prodMetric P y (σ y) (τ y)
      rw [(prodMetric P y (σ y)).map_smul, smul_eq_mul]
    rw [prodMetricDefectAux_apply, hsm, hfx,
      mvfderiv_fun_mul hf (mdiffAt_prodMetric_eval P hσ hτ),
      cov.isCovariantDerivativeOnUniv.leibniz hτ hf (Set.mem_univ x)]
    simp only [prodMetricDefectAux_apply, add_apply, smul_apply, map_add, map_smul,
      smul_eq_mul, ContinuousLinearMap.smulRight_apply]
    ring
  add {τ τ'} hτ hτ' := by
    ext u
    have hadd : (fun y ↦ prodMetric P y (σ y) ((τ + τ') y)) =
        fun y ↦ prodMetric P y (σ y) (τ y) + prodMetric P y (σ y) (τ' y) := by
      ext y; rw [Pi.add_apply, (prodMetric P y (σ y)).map_add]
    rw [prodMetricDefectAux_apply, hadd,
      mvfderiv_fun_add (mdiffAt_prodMetric_eval P hσ hτ) (mdiffAt_prodMetric_eval P hσ hτ'),
      cov.isCovariantDerivativeOnUniv.add hτ hτ' (Set.mem_univ x)]
    simp only [prodMetricDefectAux_apply, Pi.add_apply, add_apply, map_add]
    abel

/-- Tensorial defect `(s, t, u) ↦ u (G(s, t)) - G(∇_u s, t) - G(s, ∇_u t)` for
`prodMetric P`. -/
private def prodMetricDefect {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (x : M) :
    (Spos ×ᵇ Sneg) x →L[ℝ] (Spos ×ᵇ Sneg) x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  TensorialAt.mkHom₂ (I := I) (F := Fpos × Fneg) (F' := Fpos × Fneg)
    (prodMetricDefectAux P cov · · x) x
    (fun τ hτ ↦ tensorial_prodMetricDefectAux₁ P cov τ hτ)
    (fun σ hσ ↦ tensorial_prodMetricDefectAux₂ P cov σ hσ)

private theorem prodMetricDefect_apply {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    {σ τ : Π y : M, (Spos ×ᵇ Sneg) y} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) x)
    (hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (τ y)) x)
    (u : TangentSpace I x) :
    prodMetricDefect P cov x (σ x) (τ x) u =
      mvfderiv I (fun y ↦ prodMetric P y (σ y) (τ y)) x u -
        prodMetric P x (cov σ x u) (τ x) - prodMetric P x (σ x) (cov τ x u) := by
  dsimp only [prodMetricDefect]
  rw [TensorialAt.mkHom₂_apply _ _ hσ hτ, prodMetricDefectAux_apply]

private theorem prodMetricDefect_symm {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (x : M) (s t : (Spos ×ᵇ Sneg) x) (u : TangentSpace I x) :
    prodMetricDefect P cov x s t u = prodMetricDefect P cov x t s u := by
  obtain ⟨σ, hσ, rfl⟩ :=
    FiberBundle.exists_contMDiff_section_eq I (Fpos × Fneg) (V := Spos ×ᵇ Sneg) ∞ s
  obtain ⟨τ, hτ, rfl⟩ :=
    FiberBundle.exists_contMDiff_section_eq I (Fpos × Fneg) (V := Spos ×ᵇ Sneg) ∞ t
  rw [prodMetricDefect_apply P cov ((hσ x).mdifferentiableAt (by simp))
      ((hτ x).mdifferentiableAt (by simp)) u,
    prodMetricDefect_apply P cov ((hτ x).mdifferentiableAt (by simp))
      ((hσ x).mdifferentiableAt (by simp)) u]
  have hfun : (fun y ↦ prodMetric P y (σ y) (τ y)) = fun y ↦ prodMetric P y (τ y) (σ y) :=
    funext fun y ↦ prodMetric_symm P y (σ y) (τ y)
  rw [hfun, prodMetric_symm P x (cov τ x u) (σ x), prodMetric_symm P x (τ x) (cov σ x u)]
  ring

private theorem prodMetricDefect_smul_I_skew {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ y w, cov (fun z ↦ c • σ z) y w = c • cov σ y w)
    (x : M) (s t : (Spos ×ᵇ Sneg) x) (u : TangentSpace I x) :
    prodMetricDefect P cov x (Complex.I • s) t u =
      -prodMetricDefect P cov x s (Complex.I • t) u := by
  have hinv : ∀ a b : (Spos ×ᵇ Sneg) x,
      prodMetricDefect P cov x (Complex.I • a) (Complex.I • b) u =
        prodMetricDefect P cov x a b u := fun a b ↦ by
    obtain ⟨σ, hσ, rfl⟩ :=
      FiberBundle.exists_contMDiff_section_eq I (Fpos × Fneg) (V := Spos ×ᵇ Sneg) ∞ a
    obtain ⟨τ, hτ, rfl⟩ :=
      FiberBundle.exists_contMDiff_section_eq I (Fpos × Fneg) (V := Spos ×ᵇ Sneg) ∞ b
    have hIσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (Complex.I • σ y)) :=
      fun y ↦ (contMDiffAt_const (c := Complex.I)).smul_totalSpace (hσ y)
    have hIτ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (Complex.I • τ y)) :=
      fun y ↦ (contMDiffAt_const (c := Complex.I)).smul_totalSpace (hτ y)
    rw [prodMetricDefect_apply P cov ((hIσ x).mdifferentiableAt (by simp))
        ((hIτ x).mdifferentiableAt (by simp)) u,
      prodMetricDefect_apply P cov ((hσ x).mdifferentiableAt (by simp))
        ((hτ x).mdifferentiableAt (by simp)) u]
    have hfun : (fun y ↦ prodMetric P y (Complex.I • σ y) (Complex.I • τ y)) =
        fun y ↦ prodMetric P y (σ y) (τ y) :=
      funext fun y ↦ prodMetric_smul_I P y (σ y) (τ y)
    rw [hfun, hC Complex.I σ hσ x u, hC Complex.I τ hτ x u,
      prodMetric_smul_I, prodMetric_smul_I]
  calc prodMetricDefect P cov x (Complex.I • s) t u
      = prodMetricDefect P cov x (Complex.I • s) (Complex.I • (-(Complex.I • t))) u :=
          congrArg (fun z ↦ prodMetricDefect P cov x (Complex.I • s) z u) (by
            rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg])
    _ = prodMetricDefect P cov x s (-(Complex.I • t)) u :=
          hinv s (-(Complex.I • t))
    _ = -prodMetricDefect P cov x s (Complex.I • t) u := by
          rw [map_neg, neg_apply]

private theorem prodMetricDefect_chiralClifford_skew {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hleib : ∀ {Y : Π y : M, TangentSpace I y}, CMDiff ∞ (T% Y) →
      ∀ {σ : Π y : M, (Spos ×ᵇ Sneg) y},
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ (y : M) (w : TangentSpace I y),
      cov (fun z ↦ chiralClifford hD z (Y z) (σ z)) y w =
        chiralClifford hD y ((leviCivitaConnection I M) Y y w) (σ y) +
          chiralClifford hD y (Y y) (cov σ y w))
    (x : M) (w : TangentSpace I x) (s t : (Spos ×ᵇ Sneg) x) (u : TangentSpace I x) :
    prodMetricDefect P cov x (chiralClifford hD x w s) t u =
      -prodMetricDefect P cov x s (chiralClifford hD x w t) u := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  obtain ⟨σ, hσ, rfl⟩ :=
    FiberBundle.exists_contMDiff_section_eq I (Fpos × Fneg) (V := Spos ×ᵇ Sneg) ∞ s
  obtain ⟨τ, hτ, rfl⟩ :=
    FiberBundle.exists_contMDiff_section_eq I (Fpos × Fneg) (V := Spos ×ᵇ Sneg) ∞ t
  have hcσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
        (chiralClifford hD y (Y y) (σ y))) :=
    fun y ↦ contMDiffAt_chiralClifford_apply hD (hY y) (hσ y)
  have hcτ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
        (chiralClifford hD y (Y y) (τ y))) :=
    fun y ↦ contMDiffAt_chiralClifford_apply hD (hY y) (hτ y)
  have hzero : (fun y ↦ prodMetric P y (chiralClifford hD y (Y y) (σ y)) (τ y)) =
      fun y ↦ -(prodMetric P y (σ y) (chiralClifford hD y (Y y) (τ y))) :=
    funext fun y ↦ prodMetric_chiralClifford_skew P y (Y y) (σ y) (τ y)
  rw [← add_eq_zero_iff_eq_neg,
    prodMetricDefect_apply P cov ((hcσ x).mdifferentiableAt (by simp))
      ((hτ x).mdifferentiableAt (by simp)) u,
    prodMetricDefect_apply P cov ((hσ x).mdifferentiableAt (by simp))
      ((hcτ x).mdifferentiableAt (by simp)) u,
    hzero, mvfderiv_fun_neg, neg_apply, hleib hY hσ x u, hleib hY hτ x u]
  simp only [(prodMetric P x).map_add, (prodMetric P x _).map_add, add_apply,
    prodMetric_chiralClifford_skew P x]
  ring

/-! ### 2. Metric compatibility correction 1-form and Schur reduction -/

private def metricCorrRhs {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (x : M) (s : (Spos ×ᵇ Sneg) x) (u : TangentSpace I x) :
    (Spos ×ᵇ Sneg) x →L[ℝ] ℝ :=
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : FiniteDimensional ℝ ((Spos ×ᵇ Sneg) x) :=
    VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
  let f : (Spos ×ᵇ Sneg) x →ₗ[ℝ] ℝ :=
    { toFun := fun t ↦ (1 / 2 : ℝ) * prodMetricDefect P cov x s t u
      map_add' := fun t₁ t₂ ↦ by simp only [map_add, add_apply, mul_add]
      map_smul' := fun r t ↦ by
        simp only [map_smul, smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  f.toContinuousLinearMap

private def metricCorr {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (x : M) :
    (Spos ×ᵇ Sneg) x →L[ℝ] TangentSpace I x →L[ℝ] (Spos ×ᵇ Sneg) x :=
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ : FiniteDimensional ℝ ((Spos ×ᵇ Sneg) x) :=
    VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
  let g : (Spos ×ᵇ Sneg) x →ₗ[ℝ] TangentSpace I x →L[ℝ] (Spos ×ᵇ Sneg) x :=
    { toFun := fun s ↦
        let h : TangentSpace I x →ₗ[ℝ] (Spos ×ᵇ Sneg) x :=
          { toFun := fun u ↦ (prodMetric P x).inverse (metricCorrRhs P cov x s u)
            map_add' := fun u₁ u₂ ↦ by
              have hrhs : metricCorrRhs P cov x s (u₁ + u₂) =
                  metricCorrRhs P cov x s u₁ + metricCorrRhs P cov x s u₂ :=
                ContinuousLinearMap.ext fun t ↦ by
                  change (1 / 2 : ℝ) * prodMetricDefect P cov x s t (u₁ + u₂) =
                    (1 / 2 : ℝ) * prodMetricDefect P cov x s t u₁ +
                      (1 / 2 : ℝ) * prodMetricDefect P cov x s t u₂
                  rw [map_add, mul_add]
              rw [hrhs, map_add]
            map_smul' := fun r u ↦ by
              have hrhs : metricCorrRhs P cov x s (r • u) =
                  r • metricCorrRhs P cov x s u :=
                ContinuousLinearMap.ext fun t ↦ by
                  change (1 / 2 : ℝ) * prodMetricDefect P cov x s t (r • u) =
                    r * ((1 / 2 : ℝ) * prodMetricDefect P cov x s t u)
                  rw [map_smul, smul_eq_mul]; ring
              rw [hrhs, map_smul, RingHom.id_apply] }
        h.toContinuousLinearMap
      map_add' := fun s₁ s₂ ↦ ContinuousLinearMap.ext fun u ↦ by
        have hrhs : metricCorrRhs P cov x (s₁ + s₂) u =
            metricCorrRhs P cov x s₁ u + metricCorrRhs P cov x s₂ u :=
          ContinuousLinearMap.ext fun t ↦ by
            change (1 / 2 : ℝ) * prodMetricDefect P cov x (s₁ + s₂) t u =
              (1 / 2 : ℝ) * prodMetricDefect P cov x s₁ t u +
                (1 / 2 : ℝ) * prodMetricDefect P cov x s₂ t u
            rw [map_add, add_apply, add_apply, mul_add]
        change (prodMetric P x).inverse (metricCorrRhs P cov x (s₁ + s₂) u) =
          (prodMetric P x).inverse (metricCorrRhs P cov x s₁ u) +
            (prodMetric P x).inverse (metricCorrRhs P cov x s₂ u)
        rw [hrhs, map_add]
      map_smul' := fun r s ↦ ContinuousLinearMap.ext fun u ↦ by
        have hrhs : metricCorrRhs P cov x (r • s) u = r • metricCorrRhs P cov x s u :=
          ContinuousLinearMap.ext fun t ↦ by
            change (1 / 2 : ℝ) * prodMetricDefect P cov x (r • s) t u =
              r * ((1 / 2 : ℝ) * prodMetricDefect P cov x s t u)
            rw [map_smul, smul_apply, smul_apply, smul_eq_mul]; ring
        change (prodMetric P x).inverse (metricCorrRhs P cov x (r • s) u) =
          r • (prodMetric P x).inverse (metricCorrRhs P cov x s u)
        rw [hrhs, map_smul] }
  g.toContinuousLinearMap

private theorem prodMetric_metricCorr {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (x : M) (s t : (Spos ×ᵇ Sneg) x) (u : TangentSpace I x) :
    prodMetric P x (metricCorr P cov x s u) t = (1 / 2 : ℝ) * prodMetricDefect P cov x s t u := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : FiniteDimensional ℝ ((Spos ×ᵇ Sneg) x) :=
    VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
  have hinv : (prodMetric P x).IsInvertible :=
    ContinuousLinearMap.isInvertible_of_pos (prodMetric_pos P x)
  exact congrArg (fun φ : (Spos ×ᵇ Sneg) x →L[ℝ] ℝ ↦ φ t)
    (hinv.self_apply_inverse (metricCorrRhs P cov x s u))

private theorem contMDiff_metricCorr {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    [ContMDiffCovariantDerivative cov ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] E →L[ℝ] (Fpos × Fneg))) ∞
      (fun x ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] E →L[ℝ] (Fpos × Fneg))
        (E := fun y ↦
          (Spos ×ᵇ Sneg) y →L[ℝ] TangentSpace I y →L[ℝ] (Spos ×ᵇ Sneg) y)
        x (metricCorr P cov x)) := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : ∀ x, ContinuousAdd ((Spos ×ᵇ Sneg) x) := fun _ ↦ inferInstance
  let _ : ∀ x, ContinuousSMul ℝ ((Spos ×ᵇ Sneg) x) := fun _ ↦ inferInstance
  let _ : ∀ x, ContinuousAdd (TangentSpace I x →L[ℝ] (Spos ×ᵇ Sneg) x) :=
    fun _ ↦ ⟨continuous_add⟩
  let _ : ∀ x, ContinuousSMul ℝ (TangentSpace I x →L[ℝ] (Spos ×ᵇ Sneg) x) :=
    fun _ ↦ ⟨continuous_smul⟩
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := Spos ×ᵇ Sneg)
    (W := fun y ↦ TangentSpace I y →L[ℝ] (Spos ×ᵇ Sneg) y)
    (metricCorr P cov)).2 fun σ hσ ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace I) (W := Spos ×ᵇ Sneg)
    (fun y ↦ metricCorr P cov y (σ y))).2 fun X hX ↦ ?_
  have hrhs_cd : ContMDiff I (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] ℝ)
        (E := fun z ↦ (Spos ×ᵇ Sneg) z →L[ℝ] ℝ)
        y (metricCorrRhs P cov y (σ y) (X y))) := by
    refine (TauCeti.Manifold.contMDiff_hom_iff (V := Spos ×ᵇ Sneg) (W := Bundle.Trivial M ℝ)
      (fun y ↦ (metricCorrRhs P cov y (σ y) (X y) :
        (Spos ×ᵇ Sneg) y →L[ℝ] Bundle.Trivial M ℝ y))).2 fun τ hτ y ↦ ?_
    have hf :
        ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z ↦ prodMetric P z (σ z) (τ z)) := fun z ↦ by
      have hev :=
        ((contMDiff_prodMetric P z).clm_bundle_apply (hσ z)).clm_bundle_apply (hτ z)
      simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using hev
    have hdf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun z ↦ mvfderiv I (fun w ↦ prodMetric P w (σ w) (τ w)) z (X z)) y := by
      have hdiff :=
        (hf.contMDiff_totalSpaceMk_mvfderiv (I := I) (n := ∞) y).clm_bundle_apply (hX y)
      simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using hdiff
    have hc1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun z ↦ prodMetric P z (cov σ z (X z)) (τ z)) y := by
      have h := ((contMDiff_prodMetric P y).clm_bundle_apply
        (cov.contMDiff_apply hX hσ y)).clm_bundle_apply (hτ y)
      simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using h
    have hc2 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun z ↦ prodMetric P z (σ z) (cov τ z (X z))) y := by
      have h := ((contMDiff_prodMetric P y).clm_bundle_apply (hσ y)).clm_bundle_apply
        (cov.contMDiff_apply hX hτ y)
      simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using h
    have hcomb : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun z ↦ (1 / 2 : ℝ) *
          (mvfderiv I (fun w ↦ prodMetric P w (σ w) (τ w)) z (X z) -
            prodMetric P z (cov σ z (X z)) (τ z) - prodMetric P z (σ z) (cov τ z (X z)))) y :=
      (contMDiffAt_const (c := (1 / 2 : ℝ))).mul ((hdf.sub hc1).sub hc2)
    have hsec : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun z ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) z ((1 / 2 : ℝ) *
          (mvfderiv I (fun w ↦ prodMetric P w (σ w) (τ w)) z (X z) -
            prodMetric P z (cov σ z (X z)) (τ z) -
            prodMetric P z (σ z) (cov τ z (X z))))) y := by
      simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using hcomb
    refine hsec.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ congrArg
      (TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) z) ?_)
    have hdef := prodMetricDefect_apply P cov ((hσ z).mdifferentiableAt (by simp))
      ((hτ z).mdifferentiableAt (by simp)) (X z)
    exact congrArg ((1 / 2 : ℝ) * ·) hdef
  have hinv_cd : ContMDiff I
      (I.prod 𝓘(ℝ, ((Fpos × Fneg) →L[ℝ] ℝ) →L[ℝ] (Fpos × Fneg))) ∞
      (fun y ↦ TotalSpace.mk' (((Fpos × Fneg) →L[ℝ] ℝ) →L[ℝ] (Fpos × Fneg))
        (E := fun z ↦ ((Spos ×ᵇ Sneg) z →L[ℝ] ℝ) →L[ℝ] (Spos ×ᵇ Sneg) z)
        y (prodMetric P y).inverse) :=
    (contMDiff_prodMetric P).clm_bundle_inverse fun y ↦
      let _ : FiniteDimensional ℝ ((Spos ×ᵇ Sneg) y) :=
        VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (Spos ×ᵇ Sneg) y
      ContinuousLinearMap.isInvertible_of_pos (prodMetric_pos P y)
  intro x
  exact (hinv_cd x).clm_bundle_apply (hrhs_cd x)

private theorem metricCorr_complex_smul {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ y w, cov (fun z ↦ c • σ z) y w = c • cov σ y w)
    (x : M) (c : ℂ) (s : (Spos ×ᵇ Sneg) x) (u : TangentSpace I x) :
    metricCorr P cov x (c • s) u = c • metricCorr P cov x s u := by
  have hI : metricCorr P cov x (Complex.I • s) u = Complex.I • metricCorr P cov x s u := by
    by_contra hne
    have hpos := prodMetric_pos P x _ (sub_ne_zero.mpr hne)
    have hpd : ∀ t, prodMetric P x (metricCorr P cov x (Complex.I • s) u -
        Complex.I • metricCorr P cov x s u) t = 0 := fun t ↦ by
      rw [map_sub, sub_apply, prodMetric_metricCorr]
      have h2 : prodMetric P x (Complex.I • metricCorr P cov x s u) t =
          -prodMetric P x (metricCorr P cov x s u) (Complex.I • t) := by
        have h := prodMetric_smul_I P x (metricCorr P cov x s u) (-(Complex.I • t))
        rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, map_neg] at h
        exact eq_neg_of_add_eq_zero_left (by linarith)
      rw [h2, prodMetric_metricCorr, prodMetricDefect_smul_I_skew P cov hC x s t u]
      ring
    linarith [hpd (metricCorr P cov x (Complex.I • s) u - Complex.I • metricCorr P cov x s u)]
  have hdec : ∀ v : (Spos ×ᵇ Sneg) x,
      c • v = c.re • v + c.im • (Complex.I • v) := fun v ↦ by
    calc c • v = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • v := by rw [Complex.re_add_im]
      _ = (c.re : ℂ) • v + ((c.im : ℂ) * Complex.I) • v := add_smul _ _ _
      _ = c.re • v + c.im • (Complex.I • v) := by
        rw [← smul_smul]; rfl
  rw [hdec s, hdec (metricCorr P cov x s u), map_add, add_apply, map_smul, smul_apply,
    map_smul, smul_apply, hI]

private def metricCorrLin {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ y w, cov (fun z ↦ c • σ z) y w = c • cov σ y w)
    (x : M) (u : TangentSpace I x) : (Spos ×ᵇ Sneg) x →ₗ[ℂ] (Spos ×ᵇ Sneg) x where
  toFun s := metricCorr P cov x s u
  map_add' s₁ s₂ := by simp only [map_add, add_apply]
  map_smul' c s := metricCorr_complex_smul P cov hC x c s u

private def metricCorrScalar {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ y w, cov (fun z ↦ c • σ z) y w = c • cov σ y w)
    (x : M) (u : TangentSpace I x) : ℝ :=
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : FiniteDimensional ℂ ((Spos ×ᵇ Sneg) x) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
  ((2 : ℂ) ^ (-(2 * (k + 1) : ℤ)) *
    LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) (metricCorrLin P cov hC x u)).re

private lemma exists_nonzero_spinPos_prod {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (x : M) : ∃ s₀ : (Spos ×ᵇ Sneg) x, s₀ ≠ 0 := by
  let _ : FiniteDimensional ℂ (Spos x) := VectorBundle.finiteDimensional ℂ Fpos Spos x
  have hfin : 0 < Module.finrank ℂ (Spos x) := by
    rw [finrank_spinPos_fiber hD x]
    positivity
  have hnt : Nontrivial (Spos x) := Module.finrank_pos_iff.mp hfin
  obtain ⟨ψ₀, hψ₀⟩ := exists_ne (0 : Spos x)
  exact ⟨(ψ₀, 0), by simp [hψ₀]⟩

private theorem metricCorr_eq_real_smul {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ y w, cov (fun z ↦ c • σ z) y w = c • cov σ y w)
    (hleib : ∀ {Y : Π y : M, TangentSpace I y}, CMDiff ∞ (T% Y) →
      ∀ {σ : Π y : M, (Spos ×ᵇ Sneg) y},
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ (y : M) (w : TangentSpace I y),
      cov (fun z ↦ chiralClifford hD z (Y z) (σ z)) y w =
        chiralClifford hD y ((leviCivitaConnection I M) Y y w) (σ y) +
          chiralClifford hD y (Y y) (cov σ y w))
    (x : M) (s : (Spos ×ᵇ Sneg) x) (u : TangentSpace I x) :
    metricCorr P cov x s u = metricCorrScalar P cov hC x u • s := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : FiniteDimensional ℂ ((Spos ×ᵇ Sneg) x) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
  let Tlin := metricCorrLin P cov hC x u
  let Tclm : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x := Tlin.toContinuousLinearMap
  have hcomm : ∀ w : TangentSpace I x,
      Tclm * chiralClifford hD x w = chiralClifford hD x w * Tclm := fun w ↦ by
    refine ContinuousLinearMap.ext fun t ↦ ?_
    change metricCorr P cov x (chiralClifford hD x w t) u =
      chiralClifford hD x w (metricCorr P cov x t u)
    rw [← sub_eq_zero]
    by_contra hne
    have hpos := prodMetric_pos P x _ hne
    have hpd : ∀ z, prodMetric P x (metricCorr P cov x (chiralClifford hD x w t) u -
        chiralClifford hD x w (metricCorr P cov x t u)) z = 0 := fun z ↦ by
      rw [map_sub, sub_apply, prodMetric_metricCorr, prodMetric_chiralClifford_skew,
        prodMetric_metricCorr, prodMetricDefect_chiralClifford_skew P cov hleib x w t z u]
      ring
    linarith [hpd (metricCorr P cov x (chiralClifford hD x w t) u -
      chiralClifford hD x w (metricCorr P cov x t u))]
  have hschur := eq_smul_id_of_comm_chiralClifford hD x hcomm
  set μ : ℂ :=
    (2 : ℂ) ^ (-(2 * (k + 1) : ℤ)) * LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) Tlin
  have hμ_im : μ.im = 0 := by
    obtain ⟨s₀, hs₀⟩ := exists_nonzero_spinPos_prod (Fpos := Fpos) (Spos := Spos)
      (Fneg := Fneg) (Sneg := Sneg) (hD := hD) x
    have hself : prodMetric P x (metricCorr P cov x s₀ u) (Complex.I • s₀) =
        prodMetric P x s₀ (metricCorr P cov x (Complex.I • s₀) u) := by
      rw [prodMetric_metricCorr, prodMetric_symm, prodMetric_metricCorr,
        prodMetricDefect_symm P cov x (Complex.I • s₀) s₀ u]
    have hTs₀ : metricCorr P cov x s₀ u = μ • s₀ := by
      have h := ContinuousLinearMap.ext_iff.mp hschur s₀
      change metricCorr P cov x s₀ u =
        (μ • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x)) s₀ at h
      rwa [smul_apply, ContinuousLinearMap.id_apply] at h
    have hTIs₀ : metricCorr P cov x (Complex.I • s₀) u = μ • (Complex.I • s₀) := by
      have h := ContinuousLinearMap.ext_iff.mp hschur (Complex.I • s₀)
      change metricCorr P cov x (Complex.I • s₀) u =
        (μ • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x)) (Complex.I • s₀) at h
      rwa [smul_apply, ContinuousLinearMap.id_apply] at h
    rw [hTs₀, hTIs₀] at hself
    have hdec1 : μ • s₀ = μ.re • s₀ + μ.im • (Complex.I • s₀) := by
      calc μ • s₀
          = ((μ.re : ℂ) + (μ.im : ℂ) * Complex.I) • s₀ := by rw [Complex.re_add_im]
        _ = (μ.re : ℂ) • s₀ + ((μ.im : ℂ) * Complex.I) • s₀ := add_smul _ _ _
        _ = μ.re • s₀ + μ.im • (Complex.I • s₀) := by
          rw [← smul_smul]; rfl
    have hdec2 :
        μ • (Complex.I • s₀) = μ.re • (Complex.I • s₀) + μ.im • (-s₀) := by
      calc μ • (Complex.I • s₀)
          = ((μ.re : ℂ) + (μ.im : ℂ) * Complex.I) • (Complex.I • s₀) := by
              rw [Complex.re_add_im]
        _ = (μ.re : ℂ) • (Complex.I • s₀) +
              ((μ.im : ℂ) * Complex.I) • (Complex.I • s₀) := add_smul _ _ _
        _ = μ.re • (Complex.I • s₀) + μ.im • (-s₀) := by
          rw [← smul_smul, smul_smul Complex.I, Complex.I_mul_I, neg_one_smul]; rfl
    have hL : prodMetric P x (μ • s₀) (Complex.I • s₀) =
        μ.re * prodMetric P x s₀ (Complex.I • s₀) + μ.im * prodMetric P x s₀ s₀ := by
      rw [hdec1, (prodMetric P x).map_add, add_apply]
      rw [(prodMetric P x).map_smul, smul_apply, (prodMetric P x).map_smul, smul_apply,
        smul_eq_mul, smul_eq_mul, prodMetric_smul_I]
    have hR : prodMetric P x s₀ (μ • (Complex.I • s₀)) =
        μ.re * prodMetric P x s₀ (Complex.I • s₀) - μ.im * prodMetric P x s₀ s₀ := by
      rw [hdec2, (prodMetric P x s₀).map_add]
      rw [(prodMetric P x s₀).map_smul, smul_eq_mul, (prodMetric P x s₀).map_smul,
        smul_eq_mul, map_neg]
      ring
    rw [hL, hR] at hself
    have hg : 0 < prodMetric P x s₀ s₀ := prodMetric_pos P x s₀ hs₀
    nlinarith
  have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [hμ_im])
  have hTs : Tclm s = (μ • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x)) s :=
    ContinuousLinearMap.ext_iff.mp hschur s
  change metricCorr P cov x s u = (μ • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x)) s at hTs
  rw [hTs, smul_apply, ContinuousLinearMap.id_apply, hμ_eq]
  exact Complex.coe_smul μ.re s

private theorem contMDiffAt_metricCorrScalar {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    [ContMDiffCovariantDerivative cov ∞]
    (hC : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ y w, cov (fun z ↦ c • σ z) y w = c • cov σ y w)
    (hleib : ∀ {Y : Π y : M, TangentSpace I y}, CMDiff ∞ (T% Y) →
      ∀ {σ : Π y : M, (Spos ×ᵇ Sneg) y},
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ (y : M) (w : TangentSpace I y),
      cov (fun z ↦ chiralClifford hD z (Y z) (σ z)) y w =
        chiralClifford hD y ((leviCivitaConnection I M) Y y w) (σ y) +
          chiralClifford hD y (Y y) (cov σ y w))
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (x : M) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ metricCorrScalar P cov hC y (X y)) x := by
  obtain ⟨s₀, hs₀⟩ := exists_nonzero_spinPos_prod (Fpos := Fpos) (Spos := Spos)
    (Fneg := Fneg) (Sneg := Sneg) (hD := hD) x
  obtain ⟨σ, hσ, hσx⟩ :=
    FiberBundle.exists_contMDiff_section_eq I (Fpos × Fneg) (V := Spos ×ᵇ Sneg) ∞ s₀
  have hden_cd : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ prodMetric P y (σ y) (σ y)) x := by
    have h := ((contMDiff_prodMetric P x).clm_bundle_apply (hσ x)).clm_bundle_apply (hσ x)
    simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using h
  have hnum_cd : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ prodMetric P y (metricCorr P cov y (σ y) (X y)) (σ y)) x := by
    have hmc : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
          (metricCorr P cov y (σ y) (X y))) x :=
      ((contMDiff_metricCorr P cov x).clm_bundle_apply (hσ x)).clm_bundle_apply (hX x)
    have h := ((contMDiff_prodMetric P x).clm_bundle_apply hmc).clm_bundle_apply (hσ x)
    simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using h
  have hden0 : prodMetric P x (σ x) (σ x) ≠ 0 := by
    rw [hσx]; exact (prodMetric_pos P x s₀ hs₀).ne'
  have hquot : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ prodMetric P y (metricCorr P cov y (σ y) (X y)) (σ y) /
        prodMetric P y (σ y) (σ y)) x :=
    hnum_cd.div₀ hden_cd hden0
  have hnear : ∀ᶠ y in 𝓝 x, prodMetric P y (σ y) (σ y) ≠ 0 :=
    (hden_cd.continuousAt.eventually_ne hden0)
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [hnear] with y hy
  rw [metricCorr_eq_real_smul P cov hC hleib y (σ y) (X y), map_smul, smul_apply, smul_eq_mul,
    mul_div_cancel_right₀ _ hy]

/-! ### 3. Corrected metric-compatible connection and curvature preservation -/

private theorem prodMetric_compatible_addOneForm {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (cov : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    {σ τ : Π y : M, (Spos ×ᵇ Sneg) y} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) x)
    (hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (τ y)) x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ prodMetric P y (σ y) (τ y)) x u =
      prodMetric P x (cov.addOneForm (metricCorr P cov) σ x u) (τ x) +
        prodMetric P x (σ x) (cov.addOneForm (metricCorr P cov) τ x u) := by
  change mvfderiv I (fun y ↦ prodMetric P y (σ y) (τ y)) x u =
    prodMetric P x (cov σ x u + metricCorr P cov x (σ x) u) (τ x) +
      prodMetric P x (σ x) (cov τ x u + metricCorr P cov x (τ x) u)
  rw [map_add, add_apply, map_add, prodMetric_symm P x (σ x) (metricCorr P cov x (τ x) u),
    prodMetric_metricCorr, prodMetric_metricCorr, prodMetricDefect_symm P cov x (τ x) (σ x) u,
    prodMetricDefect_apply P cov hσ hτ u]
  ring

private theorem curvatureTensor_skew_of_prodMetric_compatible
    {hD : IsChiralSpinDiracPair o Dpos Dneg} (P : SpinHermitianPair hD)
    (cov₂ : CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg))
    [ContMDiffCovariantDerivative cov₂ ∞]
    (hm : ∀ {σ τ : Π y : M, (Spos ×ᵇ Sneg) y} {x : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) x →
      MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (τ y)) x →
      ∀ u : TangentSpace I x,
      mvfderiv I (fun y ↦ prodMetric P y (σ y) (τ y)) x u =
        prodMetric P x (cov₂ σ x u) (τ x) + prodMetric P x (σ x) (cov₂ τ x u))
    (x : M) (u v : TangentSpace I x) (s : (Spos ×ᵇ Sneg) x) :
    prodMetric P x (cov₂.curvatureTensor x u v s) s = 0 := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ :=
    FiberBundle.exists_contMDiff_section_eq I (Fpos × Fneg) (V := Spos ×ᵇ Sneg) ∞ s
  let f : M → ℝ := fun y ↦ prodMetric P y (σ y) (σ y)
  have hf_cd : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := fun y ↦ by
    have h := ((contMDiff_prodMetric P y).clm_bundle_apply (hσ y)).clm_bundle_apply (hσ y)
    simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using h
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hcomm := _root_.mvfderiv_mlieBracket (hf_cd x) (by simp)
    ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
  have h1st : ∀ (Z : Π y : M, TangentSpace I y) (y : M),
      mvfderiv I f y (Z y) = 2 * prodMetric P y (cov₂ σ y (Z y)) (σ y) := fun Z y ↦ by
    have h := hm ((hσ y).mdifferentiableAt (by simp)) ((hσ y).mdifferentiableAt (by simp)) (Z y)
    rw [prodMetric_symm P y (σ y) (cov₂ σ y (Z y))] at h
    linarith
  have h2nd : ∀ (U V : Π y : M, TangentSpace I y),
      CMDiff ∞ (T% V) →
      mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x (U x) =
        2 * prodMetric P x (cov₂ (fun y ↦ cov₂ σ y (V y)) x (U x)) (σ x) +
          2 * prodMetric P x (cov₂ σ x (V x)) (cov₂ σ x (U x)) := fun U V hV ↦ by
    have heq : (fun y ↦ mvfderiv I f y (V y)) =
        fun y ↦ 2 * prodMetric P y (cov₂ σ y (V y)) (σ y) := funext fun y ↦ h1st V y
    rw [heq, mvfderiv_fun_mul (mdifferentiableAt_const (c := (2 : ℝ)))
      (mdiffAt_prodMetric_eval P
        ((cov₂.contMDiff_apply hV hσ x).mdifferentiableAt (by simp))
        ((hσ x).mdifferentiableAt (by simp)))]
    rw [add_apply, smul_apply, smul_apply, mvfderiv_const,
      zero_apply, smul_zero, add_zero, smul_eq_mul, hm
      ((cov₂.contMDiff_apply hV hσ x).mdifferentiableAt (by simp))
      ((hσ x).mdifferentiableAt (by simp)) (U x)]
    ring
  rw [h2nd X Y hY, h2nd Y X hX, h1st (VectorField.mlieBracket I X Y) x] at hcomm
  rw [prodMetric_symm P x (cov₂ σ x (Y x)) (cov₂ σ x (X x))] at hcomm
  rw [cov₂.curvatureTensor_apply x hX hY hσ, curvatureOperator_apply, map_sub, sub_apply,
    map_sub, sub_apply]
  linarith

private theorem prodCovariantDerivative_curvatureTensor_skew
    {hD : IsChiralSpinDiracPair o Dpos Dneg} (P : SpinHermitianPair hD)
    (covPos : CovariantDerivative I Fpos Spos) (covNeg : CovariantDerivative I Fneg Sneg)
    [ContMDiffCovariantDerivative covPos ∞] [ContMDiffCovariantDerivative covNeg ∞]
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
    (x : M) (u v : TangentSpace I x) (s : (Spos ×ᵇ Sneg) x) :
    prodMetric P x ((prodCovariantDerivative covPos covNeg).curvatureTensor x u v s) s = 0 := by
  let e := stdTangentBasisSpin o x
  let R := (leviCivitaConnection I M).curvatureTensor x u v
  have hcurv := prodCovariantDerivative_curvatureTensor_spin hD covPos covNeg hRpos hRneg x e u v s
  rw [hcurv, smul_apply, map_smul, smul_apply, smul_eq_mul, sum_apply]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sum, map_smul, smul_eq_mul]
  have hskew_sum :
      (∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
        ⟪R (e a), e b⟫_ℝ * prodMetric P x (chiralClifford hD x (e a)
          (chiralClifford hD x (e b) s)) s) =
      -(∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
        ⟪R (e a), e b⟫_ℝ * prodMetric P x (chiralClifford hD x (e a)
          (chiralClifford hD x (e b) s)) s) := by
    conv_rhs => rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hRc : ⟪R (e b), e a⟫_ℝ = -⟪R (e a), e b⟫_ℝ := by
        dsimp only [R]
        rw [(isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg x u v
          (e b) (e a), real_inner_comm (e b)]
      have hskew_pair : ∀ w (t z : (Spos ×ᵇ Sneg) x),
          prodMetric P x (chiralClifford hD x w t) z =
            -prodMetric P x t (chiralClifford hD x w z) := fun w t z ↦ by
        have h := prodMetric_chiralClifford_skew P x w t z
        linarith
      have hG : prodMetric P x (chiralClifford hD x (e b) (chiralClifford hD x (e a) s)) s =
          prodMetric P x (chiralClifford hD x (e a) (chiralClifford hD x (e b) s)) s := by
        calc prodMetric P x (chiralClifford hD x (e b) (chiralClifford hD x (e a) s)) s
            = -prodMetric P x (chiralClifford hD x (e a) s) (chiralClifford hD x (e b) s) :=
                hskew_pair (e b) (chiralClifford hD x (e a) s) s
          _ = prodMetric P x s (chiralClifford hD x (e a) (chiralClifford hD x (e b) s)) := by
                rw [hskew_pair (e a) s (chiralClifford hD x (e b) s), neg_neg]
          _ = prodMetric P x (chiralClifford hD x (e a) (chiralClifford hD x (e b) s)) s :=
                prodMetric_symm P x _ _
      rw [hRc, hG]
      ring
  have hS0 : (∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
      ⟪R (e a), e b⟫_ℝ * prodMetric P x (chiralClifford hD x (e a)
        (chiralClifford hD x (e b) s)) s) = 0 := by linarith
  rw [hS0, mul_zero]

private theorem cov₂_curvatureTensor_eq {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD)
    (covPos : CovariantDerivative I Fpos Spos) (covNeg : CovariantDerivative I Fneg Sneg)
    [ContMDiffCovariantDerivative covPos ∞] [ContMDiffCovariantDerivative covNeg ∞]
    (hCpos : ∀ (c : ℂ) (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) (x : M) (v : TangentSpace I x),
      covPos (fun y ↦ (c • ψ) y) x v = c • covPos (fun y ↦ ψ y) x v)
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
    let hC₀ : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
        ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
        ∀ y w, prodCovariantDerivative covPos covNeg (fun z ↦ c • σ z) y w =
          c • prodCovariantDerivative covPos covNeg σ y w :=
      fun c σ hσ y w ↦
        prodCovariantDerivative_complex_smul covPos covNeg hCpos hCneg c σ hσ y w
    let cov₁ := cliffordLeibnizConnection hD (prodCovariantDerivative covPos covNeg) hC₀
    let cov₂ := cov₁.addOneForm (metricCorr P cov₁)
    let _ : ContMDiffCovariantDerivative cov₁ ∞ :=
      cliffordLeibnizConnection_contMDiff hD (prodCovariantDerivative covPos covNeg) hC₀
    let _ : ContMDiffCovariantDerivative cov₂ ∞ :=
      contMDiffCovariantDerivative_addOneForm cov₁ (metricCorr P cov₁)
        (contMDiff_metricCorr P cov₁)
    cov₂.curvatureTensor x u v =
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
  have hC₁ : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ y w, cov₁ (fun z ↦ c • σ z) y w = c • cov₁ σ y w :=
    fun c σ hσ y w ↦ cliffordLeibnizConnection_complex_smul hD cov₀ hC₀ c σ hσ y w
  have hleib₁ : ∀ {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
      {σ : Π y : M, (Spos ×ᵇ Sneg) y}
      (hσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)))
      (y : M) (w : TangentSpace I y),
      cov₁ (fun z ↦ chiralClifford hD z (Y z) (σ z)) y w =
        chiralClifford hD y ((leviCivitaConnection I M) Y y w) (σ y) +
          chiralClifford hD y (Y y) (cov₁ σ y w) :=
    fun {Y} hY {σ} hσ y w ↦ cliffordLeibnizConnection_leibniz hD cov₀ hC₀ hχ₀ hY hσ y w
  let cov₂ := cov₁.addOneForm (metricCorr P cov₁)
  let _ : ContMDiffCovariantDerivative cov₂ ∞ :=
    contMDiffCovariantDerivative_addOneForm cov₁ (metricCorr P cov₁)
      (contMDiff_metricCorr P cov₁)
  have hR₁ := cliffordLeibnizConnection_curvatureTensor hD covPos covNeg hCpos hCneg hRpos hRneg
    x u v
  rw [← hR₁]
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  let fX : M → ℝ := fun y ↦ metricCorrScalar P cov₁ hC₁ y (X y)
  let fY : M → ℝ := fun y ↦ metricCorrScalar P cov₁ hC₁ y (Y y)
  have hfX_cd : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ fX x :=
    contMDiffAt_metricCorrScalar P cov₁ hC₁ hleib₁ hX x
  have hfY_cd : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ fY x :=
    contMDiffAt_metricCorrScalar P cov₁ hC₁ hleib₁ hY x
  let r : ℝ := mvfderiv I fY x (X x) - mvfderiv I fX x (Y x) -
    metricCorrScalar P cov₁ hC₁ x (VectorField.mlieBracket I X Y x)
  have hdiff_s : ∀ s : (Spos ×ᵇ Sneg) x,
      cov₂.curvatureTensor x (X x) (Y x) s -
        cov₁.curvatureTensor x (X x) (Y x) s = r • s := by
    intro s
    obtain ⟨σ, hσ, hσx⟩ :=
      FiberBundle.exists_contMDiff_section_eq I (Fpos × Fneg) (V := Spos ×ᵇ Sneg) ∞ s
    rw [← hσx, cov₂.curvatureTensor_apply x hX hY hσ,
      cov₁.curvatureTensor_apply x hX hY hσ]
    have hXσ : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (cov₁ σ y (X y))) x :=
      ((cov₁.contMDiff_apply hX hσ) x).mdifferentiableAt (by simp)
    have hYσ : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (cov₁ σ y (Y y))) x :=
      ((cov₁.contMDiff_apply hY hσ) x).mdifferentiableAt (by simp)
    have hAX : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
          (metricCorr P cov₁ y (σ y) (X y))) x :=
      (((contMDiff_metricCorr P cov₁ x).clm_bundle_apply (hσ x)).clm_bundle_apply
        (hX x)).mdifferentiableAt (by simp)
    have hAY : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
          (metricCorr P cov₁ y (σ y) (Y y))) x :=
      (((contMDiff_metricCorr P cov₁ x).clm_bundle_apply (hσ x)).clm_bundle_apply
        (hY x)).mdifferentiableAt (by simp)
    rw [CovariantDerivative.curvatureOperator_addOneForm cov₁ (metricCorr P cov₁)
      hXσ hYσ hAX hAY]
    have hfunY : (fun y ↦ metricCorr P cov₁ y (σ y) (Y y)) = fun y ↦ fY y • σ y :=
      funext fun y ↦ metricCorr_eq_real_smul P cov₁ hC₁ hleib₁ y (σ y) (Y y)
    have hfunX : (fun y ↦ metricCorr P cov₁ y (σ y) (X y)) = fun y ↦ fX y • σ y :=
      funext fun y ↦ metricCorr_eq_real_smul P cov₁ hC₁ hleib₁ y (σ y) (X y)
    have hAY' : cov₁ (fun y ↦ metricCorr P cov₁ y (σ y) (Y y)) x (X x) =
        fY x • cov₁ σ x (X x) + mvfderiv I fY x (X x) • σ x := by
      rw [hfunY]
      have hleibY := cov₁.isCovariantDerivativeOnUniv.leibniz
        ((hσ x).mdifferentiableAt (by simp)) (hfY_cd.mdifferentiableAt (by simp)) (Set.mem_univ x)
      change cov₁ (fY • σ) x (X x) = _
      simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using
        congrArg (fun φ : TangentSpace I x →L[ℝ] (Spos ×ᵇ Sneg) x ↦ φ (X x)) hleibY
    have hAX' : cov₁ (fun y ↦ metricCorr P cov₁ y (σ y) (X y)) x (Y x) =
        fX x • cov₁ σ x (Y x) + mvfderiv I fX x (Y x) • σ x := by
      rw [hfunX]
      have hleibX := cov₁.isCovariantDerivativeOnUniv.leibniz
        ((hσ x).mdifferentiableAt (by simp)) (hfX_cd.mdifferentiableAt (by simp)) (Set.mem_univ x)
      change cov₁ (fX • σ) x (Y x) = _
      simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using
        congrArg (fun φ : TangentSpace I x →L[ℝ] (Spos ×ᵇ Sneg) x ↦ φ (Y x)) hleibX
    rw [hAY', hAX']
    simp only [metricCorr_eq_real_smul P cov₁ hC₁ hleib₁ x]
    change _ = (mvfderiv I fY x (X x) - mvfderiv I fX x (Y x) -
        metricCorrScalar P cov₁ hC₁ x (VectorField.mlieBracket I X Y x)) • σ x
    rw [smul_comm (metricCorrScalar P cov₁ hC₁ x (X x))
      (metricCorrScalar P cov₁ hC₁ x (Y x)) (σ x)]
    simp only [sub_smul]
    abel
  have hr0 : r = 0 := by
    obtain ⟨s₀, hs₀⟩ := exists_nonzero_spinPos_prod (hD := hD) x
    have hs1 : prodMetric P x (cov₂.curvatureTensor x (X x) (Y x) s₀) s₀ = 0 :=
      curvatureTensor_skew_of_prodMetric_compatible P cov₂
        (fun hσ hτ w ↦ prodMetric_compatible_addOneForm P cov₁ hσ hτ w) x (X x) (Y x) s₀
    have hs2 : prodMetric P x (cov₁.curvatureTensor x (X x) (Y x) s₀) s₀ = 0 := by
      rw [hR₁]
      exact prodCovariantDerivative_curvatureTensor_skew P covPos covNeg hRpos hRneg x
        (X x) (Y x) s₀
    have heq := congrArg (fun t ↦ prodMetric P x t s₀) (hdiff_s s₀)
    rw [map_sub, sub_apply, hs1, hs2, sub_zero, map_smul, smul_apply, smul_eq_mul] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_right (prodMetric_pos P x s₀ hs₀).ne'
  refine LinearMap.ext fun s ↦ ?_
  have h := hdiff_s s
  rw [hr0, zero_smul] at h
  exact sub_eq_zero.mp h

/-! ### 4. Bundled spin Clifford connection and existence -/

/-- A pair `(covPos, covNeg)` of smooth `ℂ`-linear covariant derivatives on `(Spos, Sneg)`
compatible with the Clifford-skew Hermitian metrics `P`, satisfying the covariant Clifford
Leibniz rule wrt the Levi-Civita connection, and having the untwisted spinor curvature. -/
structure SpinCliffordConnection (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (P : SpinHermitianPair hD) where
  /-- Smooth `ℂ`-linear covariant derivative on the positive spinor bundle `Spos`. -/
  covPos : CovariantDerivative I Fpos Spos
  /-- Smooth `ℂ`-linear covariant derivative on the negative spinor bundle `Sneg`. -/
  covNeg : CovariantDerivative I Fneg Sneg
  contMDiffPos : covPos.ContMDiffCovariantDerivative ∞
  contMDiffNeg : covNeg.ContMDiffCovariantDerivative ∞
  complexPos : ∀ (c : ℂ) (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) (x : M) (v : TangentSpace I x),
    covPos (fun y ↦ (c • ψ) y) x v = c • covPos (fun y ↦ ψ y) x v
  complexNeg : ∀ (c : ℂ) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯) (x : M) (v : TangentSpace I x),
    covNeg (fun y ↦ (c • φ) y) x v = c • covNeg (fun y ↦ φ y) x v
  metricPos : ∀ {x : M} {ψ₁ ψ₂ : Π y : M, Spos y},
    MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos)) (fun y ↦ TotalSpace.mk' Fpos y (ψ₁ y)) x →
    MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos)) (fun y ↦ TotalSpace.mk' Fpos y (ψ₂ y)) x →
    ∀ v : TangentSpace I x,
    mvfderiv I (fun y ↦ P.metricPos.inner y (ψ₁ y) (ψ₂ y)) x v =
      P.metricPos.inner x (covPos ψ₁ x v) (ψ₂ x) +
        P.metricPos.inner x (ψ₁ x) (covPos ψ₂ x v)
  metricNeg : ∀ {x : M} {φ₁ φ₂ : Π y : M, Sneg y},
    MDifferentiableAt I (I.prod 𝓘(ℝ, Fneg)) (fun y ↦ TotalSpace.mk' Fneg y (φ₁ y)) x →
    MDifferentiableAt I (I.prod 𝓘(ℝ, Fneg)) (fun y ↦ TotalSpace.mk' Fneg y (φ₂ y)) x →
    ∀ v : TangentSpace I x,
    mvfderiv I (fun y ↦ P.metricNeg.inner y (φ₁ y) (φ₂ y)) x v =
      P.metricNeg.inner x (covNeg φ₁ x v) (φ₂ x) +
        P.metricNeg.inner x (φ₁ x) (covNeg φ₂ x v)
  leibnizPos : ∀ {Y : Π y : M, TangentSpace I y} {ψ : Π y : M, Spos y},
    ContMDiff I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (Y y)) →
    ContMDiff I (I.prod 𝓘(ℝ, Fpos)) ∞ (fun y ↦ TotalSpace.mk' Fpos y (ψ y)) →
    ∀ (x : M) (u : TangentSpace I x),
    covNeg (fun y ↦ sigmaPosCLM hD y (Y y) (ψ y)) x u =
      sigmaPosCLM hD x ((leviCivitaConnection I M) Y x u) (ψ x) +
        sigmaPosCLM hD x (Y x) (covPos ψ x u)
  leibnizNeg : ∀ {Y : Π y : M, TangentSpace I y} {φ : Π y : M, Sneg y},
    ContMDiff I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (Y y)) →
    ContMDiff I (I.prod 𝓘(ℝ, Fneg)) ∞ (fun y ↦ TotalSpace.mk' Fneg y (φ y)) →
    ∀ (x : M) (u : TangentSpace I x),
    covPos (fun y ↦ sigmaNegCLM hD y (Y y) (φ y)) x u =
      sigmaNegCLM hD x ((leviCivitaConnection I M) Y x u) (φ x) +
        sigmaNegCLM hD x (Y x) (covNeg φ x u)
  curvaturePos : ∀ [covPos.ContMDiffCovariantDerivative ∞] (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x)) (u v : TangentSpace I x),
    covPos.curvatureTensor x u v =
      (1 / 4 : ℝ) • ∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
        ⟪(leviCivitaConnection I M).curvatureTensor x u v (e a), e b⟫_ℝ •
          (tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x
              BoundarylessManifold.isInteriorPoint (e a)).comp
            (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x
              BoundarylessManifold.isInteriorPoint (e b))
  curvatureNeg : ∀ [covNeg.ContMDiffCovariantDerivative ∞] (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x)) (u v : TangentSpace I x),
    covNeg.curvatureTensor x u v =
      (1 / 4 : ℝ) • ∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
        ⟪(leviCivitaConnection I M).curvatureTensor x u v (e a), e b⟫_ℝ •
          (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x
              BoundarylessManifold.isInteriorPoint (e a)).comp
            (tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x
              BoundarylessManifold.isInteriorPoint (e b))

/-- Given an untwisted chiral Spin Dirac pair `hD` and Hermitian pair `P`, constructs a metric-
compatible Clifford-Leibniz spin connection pair with untwisted Levi-Civita spin curvature. -/
theorem exists_spinCliffordConnection (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (P : SpinHermitianPair hD) : Nonempty (SpinCliffordConnection hD P) := by
  have hD_unfold := (isChiralSpinDiracPair_def o Dpos Dneg).mp hD
  have hUntwist := (hasUntwistedSpinCurvature_def Dpos Dneg).mp hD_unfold.2.2.2.2.2.2.2.2.2
  obtain ⟨covPos₀, covNeg₀, _, _, hCpos₀, hCneg₀, hRpos₀, hRneg₀⟩ := hUntwist
  let cov₀ := prodCovariantDerivative covPos₀ covNeg₀
  have hC₀ : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ y w, cov₀ (fun z ↦ c • σ z) y w = c • cov₀ σ y w :=
    fun c σ hσ y w ↦
      prodCovariantDerivative_complex_smul covPos₀ covNeg₀ hCpos₀ hCneg₀ c σ hσ y w
  have hχ₀ : ∀ (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ y w, cov₀ (fun z ↦ spinChirality hD z (σ z)) y w =
        spinChirality hD y (cov₀ σ y w) :=
    fun σ hσ y w ↦ prodCovariantDerivative_comm_chirality hD covPos₀ covNeg₀ σ hσ y w
  let cov₁ := cliffordLeibnizConnection hD cov₀ hC₀
  let _ : ContMDiffCovariantDerivative cov₁ ∞ :=
    cliffordLeibnizConnection_contMDiff hD cov₀ hC₀
  have hC₁ : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ y w, cov₁ (fun z ↦ c • σ z) y w = c • cov₁ σ y w :=
    fun c σ hσ y w ↦ cliffordLeibnizConnection_complex_smul hD cov₀ hC₀ c σ hσ y w
  have hχ₁ : ∀ (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ y w, cov₁ (fun z ↦ spinChirality hD z (σ z)) y w =
        spinChirality hD y (cov₁ σ y w) :=
    fun σ hσ y w ↦ cliffordLeibnizConnection_comm_chirality hD cov₀ hC₀ hχ₀ σ hσ y w
  have hleib₁ : ∀ {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
      {σ : Π y : M, (Spos ×ᵇ Sneg) y}
      (hσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)))
      (y : M) (w : TangentSpace I y),
      cov₁ (fun z ↦ chiralClifford hD z (Y z) (σ z)) y w =
        chiralClifford hD y ((leviCivitaConnection I M) Y y w) (σ y) +
          chiralClifford hD y (Y y) (cov₁ σ y w) :=
    fun {Y} hY {σ} hσ y w ↦ cliffordLeibnizConnection_leibniz hD cov₀ hC₀ hχ₀ hY hσ y w
  let cov₂ := cov₁.addOneForm (metricCorr P cov₁)
  let _ : ContMDiffCovariantDerivative cov₂ ∞ :=
    contMDiffCovariantDerivative_addOneForm cov₁ (metricCorr P cov₁)
      (contMDiff_metricCorr P cov₁)
  have hcov₂_eq :
      ∀ (σ : Π y : M, (Spos ×ᵇ Sneg) y) (x : M) (u : TangentSpace I x),
      cov₂ σ x u = cov₁ σ x u + metricCorrScalar P cov₁ hC₁ x u • σ x := fun σ x u ↦ by
    change cov₁ σ x u + metricCorr P cov₁ x (σ x) u = _
    rw [metricCorr_eq_real_smul P cov₁ hC₁ hleib₁]
  have hC₂ : ∀ (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ y w, cov₂ (fun z ↦ c • σ z) y w = c • cov₂ σ y w := fun c σ hσ y w ↦ by
    rw [hcov₂_eq, hcov₂_eq, hC₁ c σ hσ y w, smul_add,
      smul_comm c (metricCorrScalar P cov₁ hC₁ y w)]
  have hχ₂ : ∀ (σ : Π y : M, (Spos ×ᵇ Sneg) y),
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) →
      ∀ y w, cov₂ (fun z ↦ spinChirality hD z (σ z)) y w =
        spinChirality hD y (cov₂ σ y w) := fun σ hσ y w ↦ by
    rw [hcov₂_eq, hcov₂_eq, hχ₁ σ hσ y w, map_add, ContinuousLinearMap.map_smul_of_tower]
  have hleib₂ : ∀ {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
      {σ : Π y : M, (Spos ×ᵇ Sneg) y}
      (hσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)))
      (y : M) (w : TangentSpace I y),
      cov₂ (fun z ↦ chiralClifford hD z (Y z) (σ z)) y w =
        chiralClifford hD y ((leviCivitaConnection I M) Y y w) (σ y) +
          chiralClifford hD y (Y y) (cov₂ σ y w) := fun {Y} hY {σ} hσ y w ↦ by
    rw [hcov₂_eq, hcov₂_eq, hleib₁ hY hσ y w, map_add,
      ContinuousLinearMap.map_smul_of_tower (chiralClifford hD y (Y y))]
    abel
  have hfst_md : ∀ {ψ : Π y : M, Spos y} {x : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos)) (fun y ↦ TotalSpace.mk' Fpos y (ψ y)) x →
      MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (ψ y, (0 : Sneg y))) x :=
    fun {ψ x} hψ ↦ by
      have h0 : MDifferentiableAt I (I.prod 𝓘(ℝ, Fneg))
          (fun y ↦ TotalSpace.mk' Fneg (E := Sneg) y (0 : Sneg y)) x :=
        (contMDiffAt_zeroSection _ _ :
          ContMDiffAt I (I.prod 𝓘(ℝ, Fneg)) ∞ (zeroSection Fneg Sneg) x).mdifferentiableAt
          (by simp)
      rw [mdifferentiableAt_section] at hψ h0 ⊢
      refine (hψ.prodMk_space h0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hsnd_md : ∀ {φ : Π y : M, Sneg y} {x : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, Fneg)) (fun y ↦ TotalSpace.mk' Fneg y (φ y)) x →
      MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y ((0 : Spos y), φ y)) x :=
    fun {φ x} hφ ↦ by
      have h0 : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos))
          (fun y ↦ TotalSpace.mk' Fpos (E := Spos) y (0 : Spos y)) x :=
        (contMDiffAt_zeroSection _ _ :
          ContMDiffAt I (I.prod 𝓘(ℝ, Fpos)) ∞ (zeroSection Fpos Spos) x).mdifferentiableAt
          (by simp)
      rw [mdifferentiableAt_section] at hφ h0 ⊢
      refine (h0.prodMk_space hφ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hfst_cd : ∀ {ψ : Π y : M, Spos y},
      ContMDiff I (I.prod 𝓘(ℝ, Fpos)) ∞ (fun y ↦ TotalSpace.mk' Fpos y (ψ y)) →
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (ψ y, (0 : Sneg y))) :=
    fun {ψ} hψ y ↦ (Bundle.contMDiffAt_totalSpace_prod_iff
      (f := fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z (ψ z, 0))).2
      ⟨hψ y, contMDiffAt_zeroSection _ _⟩
  have hsnd_cd : ∀ {φ : Π y : M, Sneg y},
      ContMDiff I (I.prod 𝓘(ℝ, Fneg)) ∞ (fun y ↦ TotalSpace.mk' Fneg y (φ y)) →
      ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y ((0 : Spos y), φ y)) :=
    fun {φ} hφ y ↦ (Bundle.contMDiffAt_totalSpace_prod_iff
      (f := fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z (0, φ z))).2
      ⟨contMDiffAt_zeroSection _ _, hφ y⟩
  let covPos' : CovariantDerivative I Fpos Spos :=
    { toFun := fun ψ x ↦ (ContinuousLinearMap.fst ℝ (Spos x) (Sneg x)).comp
        (cov₂ (fun y ↦ ((ψ y, (0 : Sneg y)) : (Spos ×ᵇ Sneg) y)) x)
      isCovariantDerivativeOnUniv := {
        add := fun {ψ ψ' x} hψ hψ' hx ↦ by
          have h := cov₂.isCovariantDerivativeOnUniv.add (hfst_md hψ) (hfst_md hψ') hx
          have hfun : (fun y ↦ (((ψ + ψ') y, (0 : Sneg y)) : (Spos ×ᵇ Sneg) y)) =
              (fun y ↦ (ψ y, (0 : Sneg y))) + fun y ↦ (ψ' y, (0 : Sneg y)) := by
            ext y <;> simp
          refine ContinuousLinearMap.ext fun v ↦ ?_
          change (cov₂ (fun y ↦ ((ψ + ψ') y, (0 : Sneg y))) x v).1 =
            (cov₂ (fun y ↦ (ψ y, (0 : Sneg y))) x v).1 +
              (cov₂ (fun y ↦ (ψ' y, (0 : Sneg y))) x v).1
          rw [hfun, h, add_apply, Prod.fst_add]
        leibniz := fun {ψ g x} hψ hg hx ↦ by
          have h := cov₂.isCovariantDerivativeOnUniv.leibniz (hfst_md hψ) hg hx
          have hfun : (fun y ↦ (((g • ψ) y, (0 : Sneg y)) : (Spos ×ᵇ Sneg) y)) =
              g • fun y ↦ (ψ y, (0 : Sneg y)) := by
            ext y <;> simp
          refine ContinuousLinearMap.ext fun v ↦ ?_
          change (cov₂ (fun y ↦ ((g • ψ) y, (0 : Sneg y))) x v).1 =
            ((g x • cov₂ (fun y ↦ (ψ y, (0 : Sneg y))) x +
              (mvfderiv I g x).smulRight (ψ x, (0 : Sneg x))) v).1
          rw [hfun, h] } }
  let covNeg' : CovariantDerivative I Fneg Sneg :=
    { toFun := fun φ x ↦ (ContinuousLinearMap.snd ℝ (Spos x) (Sneg x)).comp
        (cov₂ (fun y ↦ (((0 : Spos y), φ y) : (Spos ×ᵇ Sneg) y)) x)
      isCovariantDerivativeOnUniv := {
        add := fun {φ φ' x} hφ hφ' hx ↦ by
          have h := cov₂.isCovariantDerivativeOnUniv.add (hsnd_md hφ) (hsnd_md hφ') hx
          have hfun : (fun y ↦ (((0 : Spos y), (φ + φ') y) : (Spos ×ᵇ Sneg) y)) =
              (fun y ↦ ((0 : Spos y), φ y)) + fun y ↦ ((0 : Spos y), φ' y) := by
            ext y <;> simp
          refine ContinuousLinearMap.ext fun v ↦ ?_
          change (cov₂ (fun y ↦ ((0 : Spos y), (φ + φ') y)) x v).2 =
            (cov₂ (fun y ↦ ((0 : Spos y), φ y)) x v).2 +
              (cov₂ (fun y ↦ ((0 : Spos y), φ' y)) x v).2
          rw [hfun, h, add_apply, Prod.snd_add]
        leibniz := fun {φ g x} hφ hg hx ↦ by
          have h := cov₂.isCovariantDerivativeOnUniv.leibniz (hsnd_md hφ) hg hx
          have hfun : (fun y ↦ (((0 : Spos y), (g • φ) y) : (Spos ×ᵇ Sneg) y)) =
              g • fun y ↦ ((0 : Spos y), φ y) := by
            ext y <;> simp
          refine ContinuousLinearMap.ext fun v ↦ ?_
          change (cov₂ (fun y ↦ ((0 : Spos y), (g • φ) y)) x v).2 =
            ((g x • cov₂ (fun y ↦ ((0 : Spos y), φ y)) x +
              (mvfderiv I g x).smulRight ((0 : Spos x), φ x)) v).2
          rw [hfun, h] } }
  have hcmPos' : ContMDiffCovariantDerivative covPos' ∞ := ⟨⟨fun {ψ} hψ ↦ by
    rw [contMDiffOn_univ] at hψ ⊢
    let _ : ∀ x, ContinuousAdd (Spos x) := fun _ ↦ inferInstance
    let _ : ∀ x, ContinuousSMul ℝ (Spos x) := fun _ ↦ inferInstance
    refine (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace I) (W := Spos)
      (fun x ↦ covPos' ψ x)).2 fun X hX x ↦ ?_
    exact ((Bundle.contMDiffAt_totalSpace_prod_iff
      (f := fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
        (cov₂ (fun z ↦ (ψ z, (0 : Sneg z))) y (X y)))).1
      (cov₂.contMDiff_apply hX (hfst_cd hψ) x)).1⟩⟩
  have hcmNeg' : ContMDiffCovariantDerivative covNeg' ∞ := ⟨⟨fun {φ} hφ ↦ by
    rw [contMDiffOn_univ] at hφ ⊢
    let _ : ∀ x, ContinuousAdd (Sneg x) := fun _ ↦ inferInstance
    let _ : ∀ x, ContinuousSMul ℝ (Sneg x) := fun _ ↦ inferInstance
    refine (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace I) (W := Sneg)
      (fun x ↦ covNeg' φ x)).2 fun X hX x ↦ ?_
    exact ((Bundle.contMDiffAt_totalSpace_prod_iff
      (f := fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
        (cov₂ (fun z ↦ ((0 : Spos z), φ z)) y (X y)))).1
      (cov₂.contMDiff_apply hX (hsnd_cd hφ) x)).2⟩⟩
  have hsplit_pos : ∀ {ψ : Π y : M, Spos y},
      ContMDiff I (I.prod 𝓘(ℝ, Fpos)) ∞ (fun y ↦ TotalSpace.mk' Fpos y (ψ y)) →
      ∀ (x : M) (u : TangentSpace I x),
      cov₂ (fun y ↦ ((ψ y, (0 : Sneg y)) : (Spos ×ᵇ Sneg) y)) x u =
        (covPos' ψ x u, 0) := by
    intro ψ hψ x u
    have hc := hχ₂ (fun y ↦ (ψ y, (0 : Sneg y))) (hfst_cd hψ) x u
    have hfix : (fun y ↦ spinChirality hD y (ψ y, (0 : Sneg y))) =
        fun y ↦ (ψ y, (0 : Sneg y)) := funext fun y ↦ by rw [spinChirality_apply, neg_zero]
    rw [hfix, ← Prod.mk.eta (p := cov₂ (fun y ↦ (ψ y, (0 : Sneg y))) x u),
      spinChirality_apply] at hc
    have h2 : (cov₂ (fun y ↦ (ψ y, (0 : Sneg y))) x u).2 =
        -(cov₂ (fun y ↦ (ψ y, (0 : Sneg y))) x u).2 := congrArg Prod.snd hc
    exact Prod.ext rfl (by
      have hsum : (2 : ℝ) • (cov₂ (fun y ↦ (ψ y, (0 : Sneg y))) x u).2 = 0 := by
        rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h2
      simpa using congrArg ((1 / 2 : ℝ) • ·) hsum)
  have hsplit_neg : ∀ {φ : Π y : M, Sneg y},
      ContMDiff I (I.prod 𝓘(ℝ, Fneg)) ∞ (fun y ↦ TotalSpace.mk' Fneg y (φ y)) →
      ∀ (x : M) (u : TangentSpace I x),
      cov₂ (fun y ↦ (((0 : Spos y), φ y) : (Spos ×ᵇ Sneg) y)) x u =
        (0, covNeg' φ x u) := by
    intro φ hφ x u
    have hc := hχ₂ (fun y ↦ ((0 : Spos y), φ y)) (hsnd_cd hφ) x u
    have hfix : (fun y ↦ spinChirality hD y ((0 : Spos y), φ y)) =
        fun y ↦ ((-1 : ℂ) • (((0 : Spos y), φ y) : (Spos ×ᵇ Sneg) y)) :=
      funext fun y ↦ by
        rw [spinChirality_apply, neg_one_smul]
        exact Prod.ext neg_zero.symm rfl
    rw [hfix, hC₂ (-1 : ℂ) (fun y ↦ ((0 : Spos y), φ y)) (hsnd_cd hφ) x u, neg_one_smul,
      ← Prod.mk.eta (p := cov₂ (fun y ↦ ((0 : Spos y), φ y)) x u),
      spinChirality_apply] at hc
    have h1 : -(cov₂ (fun y ↦ ((0 : Spos y), φ y)) x u).1 =
        (cov₂ (fun y ↦ ((0 : Spos y), φ y)) x u).1 := congrArg Prod.fst hc
    exact Prod.ext (by
      have hsum : (2 : ℝ) • (cov₂ (fun y ↦ ((0 : Spos y), φ y)) x u).1 = 0 := by
        rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h1.symm
      simpa using congrArg ((1 / 2 : ℝ) • ·) hsum) rfl
  refine ⟨{
    covPos := covPos'
    covNeg := covNeg'
    contMDiffPos := hcmPos'
    contMDiffNeg := hcmNeg'
    complexPos := fun c ψ x v ↦ by
      have hc := hC₂ c (fun y ↦ (ψ y, (0 : Sneg y))) (hfst_cd ψ.contMDiff) x v
      have hfun : (fun y ↦ c • ((ψ y, (0 : Sneg y)) : (Spos ×ᵇ Sneg) y)) =
          fun y ↦ (((c • ψ) y, (0 : Sneg y)) : (Spos ×ᵇ Sneg) y) :=
        funext fun y ↦ Prod.ext rfl (by simp)
      rw [hfun] at hc
      exact congrArg Prod.fst hc
    complexNeg := fun c φ x v ↦ by
      have hc := hC₂ c (fun y ↦ ((0 : Spos y), φ y)) (hsnd_cd φ.contMDiff) x v
      have hfun : (fun y ↦ c • (((0 : Spos y), φ y) : (Spos ×ᵇ Sneg) y)) =
          fun y ↦ (((0 : Spos y), (c • φ) y) : (Spos ×ᵇ Sneg) y) :=
        funext fun y ↦ Prod.ext (by simp) rfl
      rw [hfun] at hc
      exact congrArg Prod.snd hc
    metricPos := fun {x ψ₁ ψ₂} hψ₁ hψ₂ v ↦ by
      have hm := prodMetric_compatible_addOneForm P cov₁ (hfst_md hψ₁) (hfst_md hψ₂) v
      have hfun : (fun y ↦ prodMetric P y (ψ₁ y, (0 : Sneg y)) (ψ₂ y, (0 : Sneg y))) =
          fun y ↦ P.metricPos.inner y (ψ₁ y) (ψ₂ y) := funext fun y ↦ by
        simp [prodMetric_apply]
      rw [hfun] at hm
      simp only [prodMetric_apply, map_zero, zero_apply, add_zero] at hm
      exact hm
    metricNeg := fun {x φ₁ φ₂} hφ₁ hφ₂ v ↦ by
      have hm := prodMetric_compatible_addOneForm P cov₁ (hsnd_md hφ₁) (hsnd_md hφ₂) v
      have hfun : (fun y ↦ prodMetric P y ((0 : Spos y), φ₁ y) ((0 : Spos y), φ₂ y)) =
          fun y ↦ P.metricNeg.inner y (φ₁ y) (φ₂ y) := funext fun y ↦ by
        simp [prodMetric_apply]
      rw [hfun] at hm
      simp only [prodMetric_apply, map_zero, zero_apply, zero_add] at hm
      exact hm
    leibnizPos := fun {Y ψ} hY hψ x u ↦ by
      have hl := hleib₂ hY (hfst_cd hψ) x u
      have hfun : (fun y ↦ chiralClifford hD y (Y y) (ψ y, (0 : Sneg y))) =
          fun y ↦ ((0 : Spos y), sigmaPosCLM hD y (Y y) (ψ y)) :=
        funext fun y ↦ by rw [chiralClifford_apply, map_zero]
      rw [hfun, hsplit_pos hψ x u, chiralClifford_apply, map_zero] at hl
      have hl' := congrArg Prod.snd hl
      simp only [Prod.snd_add, chiralClifford_apply, map_zero] at hl'
      exact hl'
    leibnizNeg := fun {Y φ} hY hφ x u ↦ by
      have hl := hleib₂ hY (hsnd_cd hφ) x u
      have hfun : (fun y ↦ chiralClifford hD y (Y y) ((0 : Spos y), φ y)) =
          fun y ↦ (sigmaNegCLM hD y (Y y) (φ y), (0 : Sneg y)) :=
        funext fun y ↦ by rw [chiralClifford_apply, map_zero]
      rw [hfun, hsplit_neg hφ x u, chiralClifford_apply, map_zero] at hl
      have hl' := congrArg Prod.fst hl
      simp only [Prod.fst_add, chiralClifford_apply, map_zero] at hl'
      exact hl'
    curvaturePos := fun x e u v ↦ by
      refine LinearMap.ext fun ψ ↦ ?_
      obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
      obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
      obtain ⟨ψs, hψs, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I Fpos ∞ ψ
      have hR₂ := cov₂_curvatureTensor_eq P covPos₀ covNeg₀ hCpos₀ hCneg₀ hRpos₀ hRneg₀
        x (X x) (Y x)
      have hpair_apply := congrArg Prod.fst (LinearMap.congr_fun hR₂ (ψs x, 0))
      rw [prodCovariantDerivative_curvatureTensor covPos₀ covNeg₀ x (X x) (Y x) (ψs x) 0,
        hRpos₀ x e (X x) (Y x)] at hpair_apply
      have hcov₂_pos : (cov₂.curvatureTensor x (X x) (Y x) (ψs x, 0)).1 =
          covPos'.curvatureTensor x (X x) (Y x) (ψs x) := by
        rw [cov₂.curvatureTensor_apply x hX hY (hfst_cd hψs),
          covPos'.curvatureTensor_apply x hX hY hψs, curvatureOperator_apply,
          curvatureOperator_apply]
        have hXeq : (fun y ↦ cov₂ (fun z ↦ (ψs z, (0 : Sneg z))) y (X y)) =
            fun y ↦ (covPos' ψs y (X y), 0) :=
          funext fun y ↦ hsplit_pos hψs y (X y)
        have hYeq : (fun y ↦ cov₂ (fun z ↦ (ψs z, (0 : Sneg z))) y (Y y)) =
            fun y ↦ (covPos' ψs y (Y y), 0) :=
          funext fun y ↦ hsplit_pos hψs y (Y y)
        rw [hXeq, hYeq, hsplit_pos (covPos'.contMDiff_apply hY hψs) x (X x),
          hsplit_pos (covPos'.contMDiff_apply hX hψs) x (Y x),
          hsplit_pos hψs x (VectorField.mlieBracket I X Y x)]
        simp
      rwa [hcov₂_pos] at hpair_apply
    curvatureNeg := fun x e u v ↦ by
      refine LinearMap.ext fun φ ↦ ?_
      obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
      obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
      obtain ⟨φs, hφs, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I Fneg ∞ φ
      have hR₂ := cov₂_curvatureTensor_eq P covPos₀ covNeg₀ hCpos₀ hCneg₀ hRpos₀ hRneg₀
        x (X x) (Y x)
      have hpair_apply := congrArg Prod.snd (LinearMap.congr_fun hR₂ (0, φs x))
      rw [prodCovariantDerivative_curvatureTensor covPos₀ covNeg₀ x (X x) (Y x) 0 (φs x),
        hRneg₀ x e (X x) (Y x)] at hpair_apply
      have hcov₂_neg : (cov₂.curvatureTensor x (X x) (Y x) (0, φs x)).2 =
          covNeg'.curvatureTensor x (X x) (Y x) (φs x) := by
        rw [cov₂.curvatureTensor_apply x hX hY (hsnd_cd hφs),
          covNeg'.curvatureTensor_apply x hX hY hφs, curvatureOperator_apply,
          curvatureOperator_apply]
        have hXeq : (fun y ↦ cov₂ (fun z ↦ ((0 : Spos z), φs z)) y (X y)) =
            fun y ↦ (0, covNeg' φs y (X y)) :=
          funext fun y ↦ hsplit_neg hφs y (X y)
        have hYeq : (fun y ↦ cov₂ (fun z ↦ ((0 : Spos z), φs z)) y (Y y)) =
            fun y ↦ (0, covNeg' φs y (Y y)) :=
          funext fun y ↦ hsplit_neg hφs y (Y y)
        rw [hXeq, hYeq, hsplit_neg (covNeg'.contMDiff_apply hY hφs) x (X x),
          hsplit_neg (covNeg'.contMDiff_apply hX hφs) x (Y x),
          hsplit_neg hφs x (VectorField.mlieBracket I X Y x)]
        simp
      rwa [hcov₂_neg] at hpair_apply }⟩

end SpinClifford

end IndexTheory
