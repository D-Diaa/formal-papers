/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinConnection
public import PaperLib.Geometry.IndexTheory.EllipticRegularity

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Geometric Chiral Spin Dirac Operators

Constructs the canonical metric-compatible geometric chiral Spin Dirac operators
`geomDiracPos P S` and `geomDiracNeg P S` from a Clifford-skew Hermitian pair
`P : SpinHermitianPair hD` and spin Clifford connection `S : SpinCliffordConnection hD P`,
and proves:

1. Orthonormal-basis independence and global `C^∞` smoothness on sections;
2. `ℂ`-linearity and membership in `differentialOperators ... 1`;
3. Exact principal symbol identification with `sigmaPosCLM hD` and `sigmaNegCLM hD`,
   hence ellipticity (`IsEllipticDifferentialOperator`);
4. Exact `L²` formal adjointness with respect to both `(P.metricPos, P.metricNeg)` and
   `(P.hermPos, P.hermNeg)` via `TauCeti.Manifold.integral_divergence_eq_zero`.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Finset MeasureTheory Module Set
  TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

open TauCeti

namespace IndexTheory

section GeomDiracDefs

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
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

/-- Pointwise evaluation of the geometric positive Dirac operator `∑ a, σ⁺(e_a) (∇_{e_a} ψ)`. -/
def geomDiracPosFun (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (ψ : Π y : M, Spos y) (x : M) : Sneg x :=
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ a, sigmaPosCLM hD x (e a) (S.covPos ψ x (e a))

/-- Pointwise evaluation of the geometric negative Dirac operator `∑ a, σ⁻(e_a) (∇_{e_a} φ)`. -/
def geomDiracNegFun (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (φ : Π y : M, Sneg y) (x : M) : Spos x :=
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ a, sigmaNegCLM hD x (e a) (S.covNeg φ x (e a))

theorem geomDiracPosFun_def (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (ψ : Π y : M, Spos y) (x : M) :
    geomDiracPosFun P S ψ x =
      ∑ a, sigmaPosCLM hD x (stdOrthonormalBasis ℝ (TangentSpace I x) a)
        (S.covPos ψ x (stdOrthonormalBasis ℝ (TangentSpace I x) a)) :=
  rfl

theorem geomDiracNegFun_def (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (φ : Π y : M, Sneg y) (x : M) :
    geomDiracNegFun P S φ x =
      ∑ a, sigmaNegCLM hD x (stdOrthonormalBasis ℝ (TangentSpace I x) a)
        (S.covNeg φ x (stdOrthonormalBasis ℝ (TangentSpace I x) a)) :=
  rfl

private def bilinPosAt (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (ψ : Π y : M, Spos y) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] Sneg x where
  toFun u :=
    { toFun := fun v ↦ sigmaPosCLM hD x u (S.covPos ψ x v)
      map_add' := fun v₁ v₂ ↦ by rw [map_add, map_add]
      map_smul' := fun r v ↦ by
        rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul_of_tower]
        rfl }
  map_add' u₁ u₂ := by ext v; simp [map_add]
  map_smul' r u := by ext v; simp [map_smul]

private def bilinNegAt (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (φ : Π y : M, Sneg y) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] Spos x where
  toFun u :=
    { toFun := fun v ↦ sigmaNegCLM hD x u (S.covNeg φ x v)
      map_add' := fun v₁ v₂ ↦ by rw [map_add, map_add]
      map_smul' := fun r v ↦ by
        rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul_of_tower]
        rfl }
  map_add' u₁ u₂ := by ext v; simp [map_add]
  map_smul' r u := by ext v; simp [map_smul]

theorem geomDiracPosFun_eq_sum (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (ψ : Π y : M, Spos y) {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    geomDiracPosFun P S ψ x = ∑ a : ι, sigmaPosCLM hD x (b a) (S.covPos ψ x (b a)) := by
  let n := Module.finrank ℝ (TangentSpace I x)
  have hcard : Fintype.card ι = n := (Module.finrank_eq_card_basis b.toBasis).symm
  let eqv : ι ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let b' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x) := b.reindex eqv
  have hsum := OrthonormalBasis.sum_bilin_eq
    (stdOrthonormalBasis ℝ (TangentSpace I x)) b' (bilinPosAt P S ψ x)
  have hcongr : ∑ a : Fin n, bilinPosAt P S ψ x (b' a) (b' a) =
      ∑ a : ι, sigmaPosCLM hD x (b a) (S.covPos ψ x (b a)) := by
    refine Fintype.sum_equiv eqv.symm _ _ fun a ↦ ?_
    simp [bilinPosAt, b', OrthonormalBasis.reindex_apply]
  exact hsum.trans hcongr

theorem geomDiracNegFun_eq_sum (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (φ : Π y : M, Sneg y) {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    geomDiracNegFun P S φ x = ∑ a : ι, sigmaNegCLM hD x (b a) (S.covNeg φ x (b a)) := by
  let n := Module.finrank ℝ (TangentSpace I x)
  have hcard : Fintype.card ι = n := (Module.finrank_eq_card_basis b.toBasis).symm
  let eqv : ι ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let b' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x) := b.reindex eqv
  have hsum := OrthonormalBasis.sum_bilin_eq
    (stdOrthonormalBasis ℝ (TangentSpace I x)) b' (bilinNegAt P S φ x)
  have hcongr : ∑ a : Fin n, bilinNegAt P S φ x (b' a) (b' a) =
      ∑ a : ι, sigmaNegCLM hD x (b a) (S.covNeg φ x (b a)) := by
    refine Fintype.sum_equiv eqv.symm _ _ fun a ↦ ?_
    simp [bilinNegAt, b', OrthonormalBasis.reindex_apply]
  exact hsum.trans hcongr

private theorem contMDiffAt_sigmaPosCLM_apply (hD : IsChiralSpinDiracPair o Dpos Dneg)
    {x : M} {v : Π y : M, TangentSpace I y} {s : Π y : M, Spos y}
    (hv : ContMDiffAt I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (v y)) x)
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos)) ∞ (fun y ↦ TotalSpace.mk' Fpos y (s y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, Fneg)) ∞
      (fun y ↦ TotalSpace.mk' Fneg y (sigmaPosCLM hD y (v y) (s y))) x :=
  (contMDiffAt_tangentPrincipalSymbolCLM_apply Dpos hv hs).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ congrArg (TotalSpace.mk' Fneg (E := Sneg) y) (by
      rw [sigmaPosCLM_apply, tangentPrincipalSymbolCLM_apply]))

private theorem contMDiffAt_sigmaNegCLM_apply (hD : IsChiralSpinDiracPair o Dpos Dneg)
    {x : M} {v : Π y : M, TangentSpace I y} {s : Π y : M, Sneg y}
    (hv : ContMDiffAt I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (v y)) x)
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, Fneg)) ∞ (fun y ↦ TotalSpace.mk' Fneg y (s y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, Fpos)) ∞
      (fun y ↦ TotalSpace.mk' Fpos y (sigmaNegCLM hD y (v y) (s y))) x :=
  (contMDiffAt_tangentPrincipalSymbolCLM_apply Dneg hv hs).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ congrArg (TotalSpace.mk' Fpos (E := Spos) y) (by
      rw [sigmaNegCLM_apply, tangentPrincipalSymbolCLM_apply]))

theorem contMDiff_geomDiracPosFun (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, Fneg)) ∞
      (fun y ↦ TotalSpace.mk' Fneg y (geomDiracPosFun P S ψ y)) := by
  intro x₀
  obtain ⟨U, hU_open, hx₀U, u, hu_frame, hu_orth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x) x₀
  let _ : S.covPos.ContMDiffCovariantDerivative ∞ := S.contMDiffPos
  have hcov : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Fpos)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] Fpos)
        (E := fun z ↦ TangentSpace I z →L[ℝ] Spos z) y (S.covPos ψ y)) :=
    contMDiffOn_univ.mp (S.contMDiffPos.contMDiff.contMDiff ψ.contMDiff.contMDiffOn)
  have hsum_cd : ContMDiffOn I (I.prod 𝓘(ℝ, Fneg)) ∞
      (fun y ↦ TotalSpace.mk' Fneg y
        (∑ a : Fin (Module.finrank ℝ E),
          sigmaPosCLM hD y (u a y) (S.covPos ψ y (u a y)))) U := by
    refine ContMDiffOn.sum_section fun a _ y hy ↦ ?_
    have hu_at : CMDiffAt ∞ (T% (u a)) y := hu_frame.contMDiffAt hU_open hy a
    have hcov_at : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos)) ∞
        (fun z ↦ TotalSpace.mk' Fpos z (S.covPos ψ z (u a z))) y :=
      (hcov y).clm_bundle_apply hu_at
    have hsig := contMDiffAt_sigmaPosCLM_apply hD hu_at hcov_at
    exact hsig.contMDiffWithinAt
  have heq : ∀ y ∈ U,
      TotalSpace.mk' Fneg y (geomDiracPosFun P S ψ y) =
        TotalSpace.mk' Fneg y
          (∑ a : Fin (Module.finrank ℝ E),
            sigmaPosCLM hD y (u a y) (S.covPos ψ y (u a y))) := fun y hy ↦ by
    congr 1
    let b := OrthonormalBasis.mk (hu_orth y hy) (hu_frame.generating hy)
    rw [geomDiracPosFun_eq_sum P S ψ b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hb : b a = u a y :=
      congrFun (OrthonormalBasis.coe_mk (hu_orth y hy) (hu_frame.generating hy)) a
    rw [hb]
  exact (hsum_cd.congr heq).contMDiffAt (hU_open.mem_nhds hx₀U)

theorem contMDiff_geomDiracNegFun (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, Fpos)) ∞
      (fun y ↦ TotalSpace.mk' Fpos y (geomDiracNegFun P S φ y)) := by
  intro x₀
  obtain ⟨U, hU_open, hx₀U, u, hu_frame, hu_orth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x) x₀
  let _ : S.covNeg.ContMDiffCovariantDerivative ∞ := S.contMDiffNeg
  have hcov : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] Fneg)
        (E := fun z ↦ TangentSpace I z →L[ℝ] Sneg z) y (S.covNeg φ y)) :=
    contMDiffOn_univ.mp (S.contMDiffNeg.contMDiff.contMDiff φ.contMDiff.contMDiffOn)
  have hsum_cd : ContMDiffOn I (I.prod 𝓘(ℝ, Fpos)) ∞
      (fun y ↦ TotalSpace.mk' Fpos y
        (∑ a : Fin (Module.finrank ℝ E),
          sigmaNegCLM hD y (u a y) (S.covNeg φ y (u a y)))) U := by
    refine ContMDiffOn.sum_section fun a _ y hy ↦ ?_
    have hu_at : CMDiffAt ∞ (T% (u a)) y := hu_frame.contMDiffAt hU_open hy a
    have hcov_at : ContMDiffAt I (I.prod 𝓘(ℝ, Fneg)) ∞
        (fun z ↦ TotalSpace.mk' Fneg z (S.covNeg φ z (u a z))) y :=
      (hcov y).clm_bundle_apply hu_at
    have hsig := contMDiffAt_sigmaNegCLM_apply hD hu_at hcov_at
    exact hsig.contMDiffWithinAt
  have heq : ∀ y ∈ U,
      TotalSpace.mk' Fpos y (geomDiracNegFun P S φ y) =
        TotalSpace.mk' Fpos y
          (∑ a : Fin (Module.finrank ℝ E),
            sigmaNegCLM hD y (u a y) (S.covNeg φ y (u a y))) := fun y hy ↦ by
    congr 1
    let b := OrthonormalBasis.mk (hu_orth y hy) (hu_frame.generating hy)
    rw [geomDiracNegFun_eq_sum P S φ b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hb : b a = u a y :=
      congrFun (OrthonormalBasis.coe_mk (hu_orth y hy) (hu_frame.generating hy)) a
    rw [hb]
  exact (hsum_cd.congr heq).contMDiffAt (hU_open.mem_nhds hx₀U)

/-- The geometric chiral Spin Dirac operator `D⁺` as an `ℝ`-linear map on smooth sections. -/
def geomDiracPosLinear (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P) :
    Cₛ^∞⟮I; Fpos, Spos⟯ →ₗ[ℝ] Cₛ^∞⟮I; Fneg, Sneg⟯ where
  toFun ψ := ⟨geomDiracPosFun P S ψ, contMDiff_geomDiracPosFun P S ψ⟩
  map_add' ψ₁ ψ₂ := by
    ext x
    change geomDiracPosFun P S (⇑(ψ₁ + ψ₂)) x =
      geomDiracPosFun P S (⇑ψ₁) x + geomDiracPosFun P S (⇑ψ₂) x
    simp only [geomDiracPosFun, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hadd := S.covPos.isCovariantDerivativeOnUniv.add
      ((ψ₁.contMDiff x).mdifferentiableAt (by simp))
      ((ψ₂.contMDiff x).mdifferentiableAt (by simp)) (Set.mem_univ x)
    have hcoe : (⇑(ψ₁ + ψ₂) : Π y, Spos y) = (⇑ψ₁ + ⇑ψ₂ : Π y, Spos y) := rfl
    change sigmaPosCLM hD x _ (S.covPos (⇑(ψ₁ + ψ₂)) x _) =
      sigmaPosCLM hD x _ (S.covPos (⇑ψ₁) x _) + sigmaPosCLM hD x _ (S.covPos (⇑ψ₂) x _)
    rw [hcoe, hadd, add_apply, map_add]
  map_smul' r ψ := by
    ext x
    change geomDiracPosFun P S (⇑(r • ψ)) x = r • geomDiracPosFun P S (⇑ψ) x
    simp only [geomDiracPosFun, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsm := S.covPos.isCovariantDerivativeOnUniv.leibniz
      ((ψ.contMDiff x).mdifferentiableAt (by simp))
      (mdifferentiableAt_const (I := I) (x := x) (c := r)) (Set.mem_univ x)
    have hcoe : (⇑(r • ψ) : Π y, Spos y) = (fun _ : M ↦ r) • (⇑ψ : Π y, Spos y) := by
      rw [ContMDiffSection.coe_smul]
      rfl
    change sigmaPosCLM hD x _ (S.covPos (⇑(r • ψ)) x _) =
      r • sigmaPosCLM hD x _ (S.covPos (⇑ψ) x _)
    rw [hcoe, hsm, add_apply, smul_apply, mvfderiv_const, ContinuousLinearMap.smulRight_apply,
      zero_apply, zero_smul, add_zero, ContinuousLinearMap.map_smul_of_tower]

/-- The geometric chiral Spin Dirac operator `D⁻` as an `ℝ`-linear map on smooth sections. -/
def geomDiracNegLinear (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P) :
    Cₛ^∞⟮I; Fneg, Sneg⟯ →ₗ[ℝ] Cₛ^∞⟮I; Fpos, Spos⟯ where
  toFun φ := ⟨geomDiracNegFun P S φ, contMDiff_geomDiracNegFun P S φ⟩
  map_add' φ₁ φ₂ := by
    ext x
    change geomDiracNegFun P S (⇑(φ₁ + φ₂)) x =
      geomDiracNegFun P S (⇑φ₁) x + geomDiracNegFun P S (⇑φ₂) x
    simp only [geomDiracNegFun, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hadd := S.covNeg.isCovariantDerivativeOnUniv.add
      ((φ₁.contMDiff x).mdifferentiableAt (by simp))
      ((φ₂.contMDiff x).mdifferentiableAt (by simp)) (Set.mem_univ x)
    have hcoe : (⇑(φ₁ + φ₂) : Π y, Sneg y) = (⇑φ₁ + ⇑φ₂ : Π y, Sneg y) := rfl
    change sigmaNegCLM hD x _ (S.covNeg (⇑(φ₁ + φ₂)) x _) =
      sigmaNegCLM hD x _ (S.covNeg (⇑φ₁) x _) + sigmaNegCLM hD x _ (S.covNeg (⇑φ₂) x _)
    rw [hcoe, hadd, add_apply, map_add]
  map_smul' r φ := by
    ext x
    change geomDiracNegFun P S (⇑(r • φ)) x = r • geomDiracNegFun P S (⇑φ) x
    simp only [geomDiracNegFun, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsm := S.covNeg.isCovariantDerivativeOnUniv.leibniz
      ((φ.contMDiff x).mdifferentiableAt (by simp))
      (mdifferentiableAt_const (I := I) (x := x) (c := r)) (Set.mem_univ x)
    have hcoe : (⇑(r • φ) : Π y, Sneg y) = (fun _ : M ↦ r) • (⇑φ : Π y, Sneg y) := by
      rw [ContMDiffSection.coe_smul]
      rfl
    change sigmaNegCLM hD x _ (S.covNeg (⇑(r • φ)) x _) =
      r • sigmaNegCLM hD x _ (S.covNeg (⇑φ) x _)
    rw [hcoe, hsm, add_apply, smul_apply, mvfderiv_const, ContinuousLinearMap.smulRight_apply,
      zero_apply, zero_smul, add_zero, ContinuousLinearMap.map_smul_of_tower]

private theorem geomDiracPosLinear_leibniz (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) (f : C^∞⟮I, M; ℝ⟯) (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) (x : M) :
    geomDiracPosLinear P S (f • ψ) x - f x • geomDiracPosLinear P S ψ x =
      sigmaPosCLM hD x (mgradient I f x) (ψ x) := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  change geomDiracPosFun P S (⇑(f • ψ)) x - f x • geomDiracPosFun P S (⇑ψ) x = _
  have hterm : ∀ a,
      sigmaPosCLM hD x (e a) (S.covPos (⇑(f • ψ)) x (e a)) -
        f x • sigmaPosCLM hD x (e a) (S.covPos (⇑ψ) x (e a)) =
      mvfderiv I f x (e a) • sigmaPosCLM hD x (e a) (ψ x) := fun a ↦ by
    have hleib := S.covPos.covariantDerivative_smul_section_apply
      ((f.contMDiff x).mdifferentiableAt (by simp))
      ((ψ.contMDiff x).mdifferentiableAt (by simp)) (e a)
    have hcoe : (⇑(f • ψ) : Π y, Spos y) = (⇑f : M → ℝ) • (⇑ψ : Π y, Spos y) :=
      funext fun y ↦ ContMDiffSection.smul_apply f ψ y
    rw [hcoe, hleib, map_add, ContinuousLinearMap.map_smul_of_tower,
      ContinuousLinearMap.map_smul_of_tower]
    simp only [add_sub_cancel_left]
  have hsum : geomDiracPosFun P S (⇑(f • ψ)) x - f x • geomDiracPosFun P S (⇑ψ) x =
      ∑ a, (mvfderiv I f x (e a)) • sigmaPosCLM hD x (e a) (ψ x) := by
    simp only [geomDiracPosFun, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ hterm a
  rw [hsum]
  have hgrad : mgradient I f x = ∑ a, (mvfderiv I f x (e a)) • e a := by
    conv_lhs => rw [← e.sum_repr (mgradient I f x)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [OrthonormalBasis.repr_apply_apply, real_inner_comm, inner_mgradient]
  conv_rhs => rw [hgrad, sigmaPosCLM_apply, map_sum]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sigmaPosCLM_apply]

private theorem geomDiracNegLinear_leibniz (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) (f : C^∞⟮I, M; ℝ⟯) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯) (x : M) :
    geomDiracNegLinear P S (f • φ) x - f x • geomDiracNegLinear P S φ x =
      sigmaNegCLM hD x (mgradient I f x) (φ x) := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  change geomDiracNegFun P S (⇑(f • φ)) x - f x • geomDiracNegFun P S (⇑φ) x = _
  have hterm : ∀ a,
      sigmaNegCLM hD x (e a) (S.covNeg (⇑(f • φ)) x (e a)) -
        f x • sigmaNegCLM hD x (e a) (S.covNeg (⇑φ) x (e a)) =
      mvfderiv I f x (e a) • sigmaNegCLM hD x (e a) (φ x) := fun a ↦ by
    have hleib := S.covNeg.covariantDerivative_smul_section_apply
      ((f.contMDiff x).mdifferentiableAt (by simp))
      ((φ.contMDiff x).mdifferentiableAt (by simp)) (e a)
    have hcoe : (⇑(f • φ) : Π y, Sneg y) = (⇑f : M → ℝ) • (⇑φ : Π y, Sneg y) :=
      funext fun y ↦ ContMDiffSection.smul_apply f φ y
    rw [hcoe, hleib, map_add, ContinuousLinearMap.map_smul_of_tower,
      ContinuousLinearMap.map_smul_of_tower]
    simp only [add_sub_cancel_left]
  have hsum : geomDiracNegFun P S (⇑(f • φ)) x - f x • geomDiracNegFun P S (⇑φ) x =
      ∑ a, (mvfderiv I f x (e a)) • sigmaNegCLM hD x (e a) (φ x) := by
    simp only [geomDiracNegFun, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ hterm a
  rw [hsum]
  have hgrad : mgradient I f x = ∑ a, (mvfderiv I f x (e a)) • e a := by
    conv_lhs => rw [← e.sum_repr (mgradient I f x)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [OrthonormalBasis.repr_apply_apply, real_inner_comm, inner_mgradient]
  conv_rhs => rw [hgrad, sigmaNegCLM_apply, map_sum]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sigmaNegCLM_apply]

/-- The positive geometric Dirac operator packaged in `differentialOperators ... 1`. -/
def geomDiracPos (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P) :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1 :=
  ⟨geomDiracPosLinear P S, (mem_differentialOperators_succ_iff ..).2 fun f ↦
    (mem_differentialOperators_zero_iff ..).2 fun g ψ ↦ by
      ext x
      have hc (u : Cₛ^∞⟮I; Fpos, Spos⟯) :
          smulCommutator ℝ f (geomDiracPosLinear P S) u x =
            sigmaPosCLM hD x (mgradient I f x) (u x) := by
        rw [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
          ContMDiffSection.smul_apply]
        exact geomDiracPosLinear_leibniz P S f u x
      rw [hc (g • ψ), ContMDiffSection.smul_apply, ContMDiffSection.smul_apply, hc ψ]
      exact ContinuousLinearMap.map_smul_of_tower
        (sigmaPosCLM hD x (mgradient I f x)) (g x) (ψ x)⟩

/-- The negative geometric Dirac operator packaged in `differentialOperators ... 1`. -/
def geomDiracNeg (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P) :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1 :=
  ⟨geomDiracNegLinear P S, (mem_differentialOperators_succ_iff ..).2 fun f ↦
    (mem_differentialOperators_zero_iff ..).2 fun g φ ↦ by
      ext x
      have hc (u : Cₛ^∞⟮I; Fneg, Sneg⟯) :
          smulCommutator ℝ f (geomDiracNegLinear P S) u x =
            sigmaNegCLM hD x (mgradient I f x) (u x) := by
        rw [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
          ContMDiffSection.smul_apply]
        exact geomDiracNegLinear_leibniz P S f u x
      rw [hc (g • φ), ContMDiffSection.smul_apply, ContMDiffSection.smul_apply, hc φ]
      exact ContinuousLinearMap.map_smul_of_tower
        (sigmaNegCLM hD x (mgradient I f x)) (g x) (φ x)⟩

theorem geomDiracPos_apply (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) (x : M) :
    (geomDiracPos P S).1 ψ x = geomDiracPosFun P S ψ x := rfl

theorem geomDiracNeg_apply (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (φ : Cₛ^∞⟮I; Fneg, Sneg⟯) (x : M) :
    (geomDiracNeg P S).1 φ x = geomDiracNegFun P S φ x := rfl

theorem geomDiracPos_complex_smul (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (c : ℂ) (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) :
    (geomDiracPos P S).1 (c • ψ) = c • (geomDiracPos P S).1 ψ := by
  ext x
  change geomDiracPosFun P S (⇑(c • ψ)) x = c • geomDiracPosFun P S (⇑ψ) x
  rw [geomDiracPosFun, geomDiracPosFun, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show (⇑(c • ψ) : Π y, Spos y) = fun y ↦ (c • ψ) y from rfl, S.complexPos c ψ x _, map_smul]

theorem geomDiracNeg_complex_smul (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (c : ℂ) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯) :
    (geomDiracNeg P S).1 (c • φ) = c • (geomDiracNeg P S).1 φ := by
  ext x
  change geomDiracNegFun P S (⇑(c • φ)) x = c • geomDiracNegFun P S (⇑φ) x
  rw [geomDiracNegFun, geomDiracNegFun, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show (⇑(c • φ) : Π y, Sneg y) = fun y ↦ (c • φ) y from rfl, S.complexNeg c φ x _, map_smul]

/-- The positive geometric Dirac operator as a `ℂ`-linear map. -/
def geomDiracPosCLinear (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P) :
    Cₛ^∞⟮I; Fpos, Spos⟯ →ₗ[ℂ] Cₛ^∞⟮I; Fneg, Sneg⟯ where
  toFun := (geomDiracPos P S).1
  map_add' := map_add (geomDiracPos P S).1
  map_smul' := geomDiracPos_complex_smul P S

/-- The negative geometric Dirac operator as a `ℂ`-linear map. -/
def geomDiracNegCLinear (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P) :
    Cₛ^∞⟮I; Fneg, Sneg⟯ →ₗ[ℂ] Cₛ^∞⟮I; Fpos, Spos⟯ where
  toFun := (geomDiracNeg P S).1
  map_add' := map_add (geomDiracNeg P S).1
  map_smul' := geomDiracNeg_complex_smul P S

@[simp]
theorem geomDiracPosLinear_apply (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) (x : M) :
    geomDiracPosLinear P S ψ x = geomDiracPosFun P S ψ x :=
  rfl

@[simp]
theorem geomDiracNegLinear_apply (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (φ : Cₛ^∞⟮I; Fneg, Sneg⟯) (x : M) :
    geomDiracNegLinear P S φ x = geomDiracNegFun P S φ x :=
  rfl

@[simp]
theorem geomDiracPosCLinear_apply (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) :
    geomDiracPosCLinear P S ψ = (geomDiracPos P S).1 ψ :=
  rfl

@[simp]
theorem geomDiracNegCLinear_apply (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (φ : Cₛ^∞⟮I; Fneg, Sneg⟯) :
    geomDiracNegCLinear P S φ = (geomDiracNeg P S).1 φ :=
  rfl

end GeomDiracDefs

section GeomDiracSymbolAndEllipticity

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
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

theorem tangentPrincipalSymbol_geomDiracPos (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) (x : M) (hx : I.IsInteriorPoint x)
    (v : TangentSpace I x) :
    tangentPrincipalSymbol I Fpos Spos Fneg Sneg (geomDiracPos P S) x hx v =
      tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x hx v := by
  refine LinearMap.ext fun ψ₀ ↦ ?_
  obtain ⟨ψf, hψcd, hψ₀⟩ := FiberBundle.exists_contMDiff_section_eq I Fpos ∞ ψ₀
  let ψ : Cₛ^∞⟮I; Fpos, Spos⟯ := ⟨ψf, hψcd⟩
  let ξ : TangentSpace I x →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (TangentSpace I x) v
  obtain ⟨f₀, hf₀⟩ := (smoothVanishingIdeal I x).toCotangent_surjective
    ((smoothCotangentEquiv hx).symm ξ)
  have h1 := smoothCotangentEquiv_toCotangent hx f₀
  rw [hf₀, LinearEquiv.apply_symm_apply] at h1
  have hmv_eq : mvfderiv I (f₀.1 : M → ℝ) x = ξ := h1.symm
  have hmf_eq : mfderiv I 𝓘(ℝ, ℝ) f₀.1 x = ξ := ContinuousLinearMap.ext fun w ↦
    (mvfderiv_apply_eq_mfderiv_apply (I := I) f₀.1 x w).symm.trans (DFunLike.congr_fun hmv_eq w)
  have hgrad_eq : mgradient I f₀.1 x = v :=
    (eq_mgradient_iff.2 fun w ↦ by rw [hmv_eq]; rfl).symm
  have hf₀x : f₀.1 x = 0 := mem_smoothVanishingIdeal_iff.1 f₀.2
  have hs := bundlePrincipalSymbol_one_mfderiv I Fpos Spos Fneg Sneg
    (geomDiracPos P S) x hx f₀.1 hf₀x ψ
  rw [tangentPrincipalSymbol_def]
  change bundlePrincipalSymbol I Fpos Spos Fneg Sneg (geomDiracPos P S) x hx ξ ψ₀ = _
  rw [← hψ₀, ← hmf_eq]
  change bundlePrincipalSymbol I Fpos Spos Fneg Sneg (geomDiracPos P S) x hx
      (mfderiv I 𝓘(ℝ, ℝ) f₀.1 x) (ψ x) =
    tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x hx v (ψ x)
  rw [hs, ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply]
  change (geomDiracPosLinear P S (f₀.1 • ψ) x - f₀.1 x • geomDiracPosLinear P S ψ x) = _
  rw [geomDiracPosLinear_leibniz P S f₀.1 ψ x, hgrad_eq, sigmaPosCLM_apply]

theorem tangentPrincipalSymbol_geomDiracNeg (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) (x : M) (hx : I.IsInteriorPoint x)
    (v : TangentSpace I x) :
    tangentPrincipalSymbol I Fneg Sneg Fpos Spos (geomDiracNeg P S) x hx v =
      tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x hx v := by
  refine LinearMap.ext fun φ₀ ↦ ?_
  obtain ⟨φf, hφcd, hφ₀⟩ := FiberBundle.exists_contMDiff_section_eq I Fneg ∞ φ₀
  let φ : Cₛ^∞⟮I; Fneg, Sneg⟯ := ⟨φf, hφcd⟩
  let ξ : TangentSpace I x →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (TangentSpace I x) v
  obtain ⟨f₀, hf₀⟩ := (smoothVanishingIdeal I x).toCotangent_surjective
    ((smoothCotangentEquiv hx).symm ξ)
  have h1 := smoothCotangentEquiv_toCotangent hx f₀
  rw [hf₀, LinearEquiv.apply_symm_apply] at h1
  have hmv_eq : mvfderiv I (f₀.1 : M → ℝ) x = ξ := h1.symm
  have hmf_eq : mfderiv I 𝓘(ℝ, ℝ) f₀.1 x = ξ := ContinuousLinearMap.ext fun w ↦
    (mvfderiv_apply_eq_mfderiv_apply (I := I) f₀.1 x w).symm.trans (DFunLike.congr_fun hmv_eq w)
  have hgrad_eq : mgradient I f₀.1 x = v :=
    (eq_mgradient_iff.2 fun w ↦ by rw [hmv_eq]; rfl).symm
  have hf₀x : f₀.1 x = 0 := mem_smoothVanishingIdeal_iff.1 f₀.2
  have hs := bundlePrincipalSymbol_one_mfderiv I Fneg Sneg Fpos Spos
    (geomDiracNeg P S) x hx f₀.1 hf₀x φ
  rw [tangentPrincipalSymbol_def]
  change bundlePrincipalSymbol I Fneg Sneg Fpos Spos (geomDiracNeg P S) x hx ξ φ₀ = _
  rw [← hφ₀, ← hmf_eq]
  change bundlePrincipalSymbol I Fneg Sneg Fpos Spos (geomDiracNeg P S) x hx
      (mfderiv I 𝓘(ℝ, ℝ) f₀.1 x) (φ x) =
    tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x hx v (φ x)
  rw [hs, ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply]
  change (geomDiracNegLinear P S (f₀.1 • φ) x - f₀.1 x • geomDiracNegLinear P S φ x) = _
  rw [geomDiracNegLinear_leibniz P S f₀.1 φ x, hgrad_eq, sigmaNegCLM_apply]

theorem isElliptic_geomDiracPos (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) :
    IsEllipticDifferentialOperator (geomDiracPos P S) :=
  (isEllipticDifferentialOperator_iff (geomDiracPos P S)).2 fun x hx ξ hξ ↦ by
    let v := (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm ξ
    have hv_eq : InnerProductSpace.toDual ℝ (TangentSpace I x) v = ξ :=
      (InnerProductSpace.toDual ℝ (TangentSpace I x)).apply_symm_apply ξ
    have hpos := (isEllipticDifferentialOperator_iff Dpos).1 hD.isElliptic_pos x hx ξ hξ
    have heq : bundlePrincipalSymbol I Fpos Spos Fneg Sneg (geomDiracPos P S) x hx ξ =
        bundlePrincipalSymbol I Fpos Spos Fneg Sneg Dpos x hx ξ := by
      rw [← hv_eq, ← tangentPrincipalSymbol_def, ← tangentPrincipalSymbol_def]
      exact tangentPrincipalSymbol_geomDiracPos P S x hx v
    rwa [heq]

theorem isElliptic_geomDiracNeg (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) :
    IsEllipticDifferentialOperator (geomDiracNeg P S) :=
  (isEllipticDifferentialOperator_iff (geomDiracNeg P S)).2 fun x hx ξ hξ ↦ by
    let v := (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm ξ
    have hv_eq : InnerProductSpace.toDual ℝ (TangentSpace I x) v = ξ :=
      (InnerProductSpace.toDual ℝ (TangentSpace I x)).apply_symm_apply ξ
    have hneg := (isEllipticDifferentialOperator_iff Dneg).1 hD.isElliptic_neg x hx ξ hξ
    have heq : bundlePrincipalSymbol I Fneg Sneg Fpos Spos (geomDiracNeg P S) x hx ξ =
        bundlePrincipalSymbol I Fneg Sneg Fpos Spos Dneg x hx ξ := by
      rw [← hv_eq, ← tangentPrincipalSymbol_def, ← tangentPrincipalSymbol_def]
      exact tangentPrincipalSymbol_geomDiracNeg P S x hx v
    rwa [heq]

end GeomDiracSymbolAndEllipticity

section GeomDiracAdjoint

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
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

private noncomputable def adjointFluxField (P : SpinHermitianPair hD)
    (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯) (x : M) : TangentSpace I x :=
  let L : TangentSpace I x →L[ℝ] Spos x :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ sigmaNegCLM hD x v (φ x)
        map_add' := fun u v ↦ by simp [map_add]
        map_smul' := fun r v ↦ by simp [map_smul] }
  let ξ : TangentSpace I x →L[ℝ] ℝ := (P.metricPos.inner x (ψ x)).comp L
  (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm ξ

private theorem inner_adjointFluxField (P : SpinHermitianPair hD)
    (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯) (x : M) (v : TangentSpace I x) :
    ⟪adjointFluxField P ψ φ x, v⟫_ℝ =
      P.metricPos.inner x (ψ x) (sigmaNegCLM hD x v (φ x)) := by
  change (InnerProductSpace.toDual ℝ (TangentSpace I x) (adjointFluxField P ψ φ x)) v = _
  simp [adjointFluxField]

private theorem contMDiff_adjointFluxField (P : SpinHermitianPair hD)
    (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯) :
    ContMDiff I I.tangent ∞
      (fun y ↦ TotalSpace.mk' E (E := fun z ↦ TangentSpace I z) y
        (adjointFluxField P ψ φ y)) := by
  intro x₀
  obtain ⟨U, hU_open, hx₀U, u, hu_frame, hu_orth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x) x₀
  have hsum_cd : ContMDiffOn I I.tangent ∞
      (fun y ↦ TotalSpace.mk' E (E := fun z ↦ TangentSpace I z) y
        (∑ a : Fin (Module.finrank ℝ E),
          P.metricPos.inner y (ψ y) (sigmaNegCLM hD y (u a y) (φ y)) • u a y)) U := by
    refine ContMDiffOn.sum_section fun a _ y hy ↦ ?_
    have hu_at : CMDiffAt ∞ (T% (u a)) y := hu_frame.contMDiffAt hU_open hy a
    have hsig :
        ContMDiffAt I (I.prod 𝓘(ℝ, Fpos)) ∞
          (fun z ↦ TotalSpace.mk' Fpos z (sigmaNegCLM hD z (u a z) (φ z))) y :=
      contMDiffAt_sigmaNegCLM_apply hD hu_at (φ.contMDiff y)
    have hcoeff : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun z ↦ P.metricPos.inner z (ψ z) (sigmaNegCLM hD z (u a z) (φ z))) y := by
      have hev :=
        ((P.metricPos.contMDiff y).clm_bundle_apply (ψ.contMDiff y)).clm_bundle_apply hsig
      simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using hev
    exact (hcoeff.smul_section hu_at).contMDiffWithinAt
  have heq : ∀ y ∈ U,
      TotalSpace.mk' E (E := fun z ↦ TangentSpace I z) y (adjointFluxField P ψ φ y) =
        TotalSpace.mk' E (E := fun z ↦ TangentSpace I z) y
          (∑ a : Fin (Module.finrank ℝ E),
            P.metricPos.inner y (ψ y) (sigmaNegCLM hD y (u a y) (φ y)) • u a y) :=
    fun y hy ↦ by
      congr 1
      let b := OrthonormalBasis.mk (hu_orth y hy) (hu_frame.generating hy)
      conv_lhs => rw [← b.sum_repr (adjointFluxField P ψ φ y)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hb : b a = u a y := by
        simpa only [b] using congrFun (OrthonormalBasis.coe_mk (hu_orth y hy)
          (hu_frame.generating hy)) a
      rw [OrthonormalBasis.repr_apply_apply, real_inner_comm, hb, inner_adjointFluxField]
  exact (hsum_cd.congr heq).contMDiffAt (hU_open.mem_nhds hx₀U)

private theorem divergence_adjointFluxField (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯)
    (x : M) :
    divergence I (adjointFluxField P ψ φ) x =
      P.metricPos.inner x (ψ x) (geomDiracNegFun P S φ x) -
        P.metricNeg.inner x (geomDiracPosFun P S ψ x) (φ x) := by
  obtain ⟨U, hU_open, hxU, u, hu_frame, hu_orth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (n := ∞) (F := E)
      (V := fun y : M ↦ TangentSpace I y) x
  obtain ⟨ρ, -, hρ_supp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp (hU_open.mem_nhds hxU)
  let ug : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y := fun a y ↦ ρ y • u a y
  have hug_cd : ∀ a, ContMDiff I I.tangent ∞ (T% (ug a)) := fun a y ↦ by
    by_cases hy : y ∈ U
    · have hu_at : CMDiffAt ∞ (T% (u a)) y := hu_frame.contMDiffAt hU_open hy a
      exact (ρ.contMDiff.contMDiffAt.smul_section hu_at)
    · have hzero :
          ∀ᶠ z in 𝓝 y, TotalSpace.mk' E (E := fun w ↦ TangentSpace I w) z (ug a z) =
            TotalSpace.mk' E (E := fun w ↦ TangentSpace I w) z 0 := by
        have hnot : y ∉ tsupport (ρ : M → ℝ) := fun h ↦ hy (hρ_supp h)
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with z hz
        simp [ug, image_eq_zero_of_notMem_tsupport hz]
      exact (contMDiffAt_zeroSection _ _).congr_of_eventuallyEq hzero
  have h1_nhds : ∀ᶠ y in 𝓝 x, ρ y = 1 := ρ.eventuallyEq_one
  have hug_eq_nhds : ∀ a, ∀ᶠ y in 𝓝 x, ug a y = u a y := fun a ↦
    h1_nhds.mono fun y hy ↦ by simp [ug, hy]
  have hug_x : ∀ a, ug a x = u a x := fun a ↦ (hug_eq_nhds a).self_of_nhds
  let b := OrthonormalBasis.mk (hu_orth x hxU) (hu_frame.generating hxU)
  rw [divergence_eq_sum_inner I (adjointFluxField P ψ φ) x b]
  have hmcLC := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hX_md : MDiffAt (T% (adjointFluxField P ψ φ)) x :=
    (contMDiff_adjointFluxField P ψ φ x).mdifferentiableAt (by simp)
  have hterm : ∀ a : Fin (Module.finrank ℝ E),
      ⟪(leviCivitaConnection I M) (adjointFluxField P ψ φ) x (b a), b a⟫_ℝ =
        P.metricPos.inner x (ψ x) (sigmaNegCLM hD x (b a) (S.covNeg φ x (b a))) -
          P.metricNeg.inner x (sigmaPosCLM hD x (b a) (S.covPos ψ x (b a))) (φ x) := by
    intro a
    have hub_eq : b a = ug a x := by
      have hb : b a = u a x := by
        simpa only [b] using congrFun (OrthonormalBasis.coe_mk (hu_orth x hxU)
          (hu_frame.generating hxU)) a
      rw [hb, hug_x a]
    have hga_md : MDiffAt (T% (ug a)) x := (hug_cd a x).mdifferentiableAt (by simp)
    have hm1 := hmcLC.mvfderiv_inner_eq (ug a) hX_md hga_md
    have hcoeff_eq : (fun y ↦ ⟪adjointFluxField P ψ φ y, ug a y⟫_ℝ) =
        fun y ↦ P.metricPos.inner y (ψ y) (sigmaNegCLM hD y (ug a y) (φ y)) := funext fun y ↦
      inner_adjointFluxField P ψ φ y (ug a y)
    rw [hcoeff_eq] at hm1
    have hsig_cd : ContMDiff I (I.prod 𝓘(ℝ, Fpos)) ∞
        (fun y ↦ TotalSpace.mk' Fpos y (sigmaNegCLM hD y (ug a y) (φ y))) := fun y ↦
      contMDiffAt_sigmaNegCLM_apply hD ((hug_cd a) y) (φ.contMDiff y)
    have hsig_md : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos))
        (fun y ↦ TotalSpace.mk' Fpos y (sigmaNegCLM hD y (ug a y) (φ y))) x :=
      (hsig_cd x).mdifferentiableAt (by simp)
    have hψ_md : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos))
        (fun y ↦ TotalSpace.mk' Fpos y (ψ y)) x :=
      (ψ.contMDiff x).mdifferentiableAt (by simp)
    have hm2 := S.metricPos hψ_md hsig_md (ug a x)
    have hleib := S.leibnizNeg (hug_cd a) φ.contMDiff x (ug a x)
    have hcancel :
        P.metricPos.inner x (ψ x) (sigmaNegCLM hD x ((leviCivitaConnection I M) (ug a) x (ug a x))
          (φ x)) =
          ⟪adjointFluxField P ψ φ x, (leviCivitaConnection I M) (ug a) x (ug a x)⟫_ℝ :=
      (inner_adjointFluxField P ψ φ x ((leviCivitaConnection I M) (ug a) x (ug a x))).symm
    have hskew :
        P.metricPos.inner x (S.covPos ψ x (ug a x)) (sigmaNegCLM hD x (ug a x) (φ x)) =
          -P.metricNeg.inner x (sigmaPosCLM hD x (ug a x) (S.covPos ψ x (ug a x))) (φ x) := by
      have h := P.inner_sigmaPos_eq_neg x (ug a x) (S.covPos ψ x (ug a x)) (φ x)
      linarith
    rw [hleib, map_add, hcancel, hskew] at hm2
    have h12 := hm1.symm.trans hm2
    rw [hub_eq]
    linarith [h12]
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [← map_sum (P.metricPos.inner x (ψ x)), ← geomDiracNegFun_eq_sum P S φ b]
  congr 1
  rw [geomDiracPosFun_eq_sum P S ψ b, map_sum (P.metricNeg.inner x),
    FunLike.coe_sum, Finset.sum_apply]

theorem integral_metricNeg_geomDiracPos_eq_metricPos_geomDiracNeg [I.Boundaryless]
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯) :
    ∫ x, P.metricNeg.inner x ((geomDiracPos P S).1 ψ x) (φ x) ∂riemannianVolume I M =
      ∫ x, P.metricPos.inner x (ψ x) ((geomDiracNeg P S).1 φ x) ∂riemannianVolume I M := by
  let X := adjointFluxField P ψ φ
  have hdiv0 : ∫ x, divergence I X x ∂riemannianVolume I M = 0 :=
    integral_divergence_eq_zero ((contMDiff_adjointFluxField P ψ φ).of_le (by simp))
      (HasCompactSupport.of_compactSpace _)
  have hdiv_eq : (fun x ↦ divergence I X x) =
      fun x ↦ P.metricPos.inner x (ψ x) ((geomDiracNeg P S).1 φ x) -
        P.metricNeg.inner x ((geomDiracPos P S).1 ψ x) (φ x) := funext fun x ↦ by
    rw [divergence_adjointFluxField P S ψ φ x, geomDiracNeg_apply, geomDiracPos_apply]
  have hcd_L : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x ↦ P.metricPos.inner x (ψ x) ((geomDiracNeg P S).1 φ x)) := fun x ↦ by
    have hev := ((P.metricPos.contMDiff x).clm_bundle_apply (ψ.contMDiff x)).clm_bundle_apply
      (((geomDiracNeg P S).1 φ).contMDiff x)
    simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using hev
  have hcd_R : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x ↦ P.metricNeg.inner x ((geomDiracPos P S).1 ψ x) (φ x)) := fun x ↦ by
    have hev := ((P.metricNeg.contMDiff x).clm_bundle_apply
      (((geomDiracPos P S).1 ψ).contMDiff x)).clm_bundle_apply (φ.contMDiff x)
    simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using hev
  have hfin : IsFiniteMeasure (riemannianVolume I M) := ⟨isCompact_univ.measure_lt_top⟩
  have hint_L : Integrable (fun x ↦ P.metricPos.inner x (ψ x) ((geomDiracNeg P S).1 φ x))
      (riemannianVolume I M) :=
    hcd_L.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_R : Integrable (fun x ↦ P.metricNeg.inner x ((geomDiracPos P S).1 ψ x) (φ x))
      (riemannianVolume I M) :=
    hcd_R.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hdiv_eq, integral_sub hint_L hint_R] at hdiv0
  linarith

/-- Exposed Hermitian pairing on `Spos x` induced by `P.metricPos`. -/
def spinHermPos (P : SpinHermitianPair hD) (x : M) (ψ₁ ψ₂ : Spos x) : ℂ :=
  (P.metricPos.inner x ψ₁ ψ₂ : ℂ) +
    Complex.I * (P.metricPos.inner x (Complex.I • ψ₁) ψ₂ : ℂ)

theorem spinHermPos_def (P : SpinHermitianPair hD) (x : M) (ψ₁ ψ₂ : Spos x) :
    spinHermPos P x ψ₁ ψ₂ =
      (P.metricPos.inner x ψ₁ ψ₂ : ℂ) +
        Complex.I * (P.metricPos.inner x (Complex.I • ψ₁) ψ₂ : ℂ) :=
  rfl

@[simp]
theorem spinHermPos_zero_left (P : SpinHermitianPair hD) (x : M) (ψ₂ : Spos x) :
    spinHermPos P x 0 ψ₂ = 0 := by
  simp [spinHermPos_def]

@[simp]
theorem spinHermPos_zero_right (P : SpinHermitianPair hD) (x : M) (ψ₁ : Spos x) :
    spinHermPos P x ψ₁ 0 = 0 := by
  simp [spinHermPos_def]

/-- Exposed Hermitian pairing on `Sneg x` induced by `P.metricNeg`. -/
def spinHermNeg (P : SpinHermitianPair hD) (x : M) (φ₁ φ₂ : Sneg x) : ℂ :=
  (P.metricNeg.inner x φ₁ φ₂ : ℂ) +
    Complex.I * (P.metricNeg.inner x (Complex.I • φ₁) φ₂ : ℂ)

theorem spinHermNeg_def (P : SpinHermitianPair hD) (x : M) (φ₁ φ₂ : Sneg x) :
    spinHermNeg P x φ₁ φ₂ =
      (P.metricNeg.inner x φ₁ φ₂ : ℂ) +
        Complex.I * (P.metricNeg.inner x (Complex.I • φ₁) φ₂ : ℂ) :=
  rfl

@[simp]
theorem spinHermNeg_zero_left (P : SpinHermitianPair hD) (x : M) (φ₂ : Sneg x) :
    spinHermNeg P x 0 φ₂ = 0 := by
  simp [spinHermNeg_def]

@[simp]
theorem spinHermNeg_zero_right (P : SpinHermitianPair hD) (x : M) (φ₁ : Sneg x) :
    spinHermNeg P x φ₁ 0 = 0 := by
  simp [spinHermNeg_def]

theorem integral_hermNeg_geomDiracPos_eq_hermPos_geomDiracNeg [I.Boundaryless]
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯) :
    ∫ x, spinHermNeg P x ((geomDiracPos P S).1 ψ x) (φ x) ∂riemannianVolume I M =
      ∫ x, spinHermPos P x (ψ x) ((geomDiracNeg P S).1 φ x) ∂riemannianVolume I M := by
  have hre := integral_metricNeg_geomDiracPos_eq_metricPos_geomDiracNeg P S ψ φ
  have him := integral_metricNeg_geomDiracPos_eq_metricPos_geomDiracNeg P S (Complex.I • ψ) φ
  rw [geomDiracPos_complex_smul P S Complex.I ψ] at him
  change ∫ x, P.metricNeg.inner x (Complex.I • (geomDiracPos P S).1 ψ x) (φ x)
        ∂riemannianVolume I M =
      ∫ x, P.metricPos.inner x (Complex.I • ψ x) ((geomDiracNeg P S).1 φ x)
        ∂riemannianVolume I M at him
  have hcd_L : ContMDiff I 𝓘(ℝ, ℂ) ∞
      (fun x ↦ spinHermNeg P x ((geomDiracPos P S).1 ψ x) (φ x)) := fun x ↦ by
    have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y ↦ P.metricNeg.inner y ((geomDiracPos P S).1 ψ y) (φ y)) x := by
      have hev := ((P.metricNeg.contMDiff x).clm_bundle_apply
        (((geomDiracPos P S).1 ψ).contMDiff x)).clm_bundle_apply (φ.contMDiff x)
      simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using hev
    have h2 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y ↦ P.metricNeg.inner y (Complex.I • (geomDiracPos P S).1 ψ y) (φ y)) x := by
      have hev := ((P.metricNeg.contMDiff x).clm_bundle_apply
        ((contMDiffAt_const (c := Complex.I)).smul_totalSpace
          (((geomDiracPos P S).1 ψ).contMDiff x))).clm_bundle_apply (φ.contMDiff x)
      simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using hev
    exact (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x h1).add
      ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).contDiff.contMDiff.contMDiffAt.comp x
        (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x h2))
  have hcd_R : ContMDiff I 𝓘(ℝ, ℂ) ∞
      (fun x ↦ spinHermPos P x (ψ x) ((geomDiracNeg P S).1 φ x)) := fun x ↦ by
    have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y ↦ P.metricPos.inner y (ψ y) ((geomDiracNeg P S).1 φ y)) x := by
      have hev := ((P.metricPos.contMDiff x).clm_bundle_apply (ψ.contMDiff x)).clm_bundle_apply
        (((geomDiracNeg P S).1 φ).contMDiff x)
      simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using hev
    have h2 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y ↦ P.metricPos.inner y (Complex.I • ψ y) ((geomDiracNeg P S).1 φ y)) x := by
      have hev := ((P.metricPos.contMDiff x).clm_bundle_apply
        ((contMDiffAt_const (c := Complex.I)).smul_totalSpace
          (ψ.contMDiff x))).clm_bundle_apply (((geomDiracNeg P S).1 φ).contMDiff x)
      simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using hev
    exact (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x h1).add
      ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).contDiff.contMDiff.contMDiffAt.comp x
        (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x h2))
  have hfin : IsFiniteMeasure (riemannianVolume I M) := ⟨isCompact_univ.measure_lt_top⟩
  have hint_L : Integrable (fun x ↦ spinHermNeg P x ((geomDiracPos P S).1 ψ x) (φ x))
      (riemannianVolume I M) :=
    hcd_L.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_R : Integrable (fun x ↦ spinHermPos P x (ψ x) ((geomDiracNeg P S).1 φ x))
      (riemannianVolume I M) :=
    hcd_R.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_L,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_R]
    simpa only [Complex.reCLM_apply, spinHermNeg, spinHermPos, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero,
      sub_self, add_zero] using hre
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_L,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_R]
    simpa only [Complex.imCLM_apply, spinHermNeg, spinHermPos, Complex.add_im, Complex.ofReal_im,
      zero_add, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul,
      one_mul, add_zero] using him

end GeomDiracAdjoint

end IndexTheory
