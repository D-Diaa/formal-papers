module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# Kadomtsev–Petviashvili Equation, Hirota Bilinear Form, and Rational Lump Solitons

This module formalizes the two-dimensional Kadomtsev–Petviashvili (KP-I and KP-II) nonlinear
evolution equation
$$\partial_\xi\left(\partial_\tau \phi + 6 \phi \partial_\xi \phi + \partial_\xi^3 \phi\right)
  - \sigma \partial_\chi^2 \phi = 0,$$
the Cole–Hopf / Hirota logarithmic transformation $\phi = 2 \partial_\xi^2(\ln f)$, the Hirota
self-bilinear form $(D_\xi D_\tau + D_\xi^4 - \sigma D_\chi^2)(f \cdot f) = 0$, and Ma's family
of rational quadratic lump soliton solutions to the KP-I equation ($\sigma = 1$).

## Main declarations

- `KadomtsevPetviashvili.partialXi`, `KadomtsevPetviashvili.partialChi`,
  `KadomtsevPetviashvili.partialTau`: coordinate partial derivatives on `(ξ, χ, τ) ∈ ℝ³`.
- `KadomtsevPetviashvili.kpResidual`, `KadomtsevPetviashvili.IsKpSolution`: classical KP-I
  (`σ = 1`) and KP-II (`σ = -1`) differential operator and solution predicate.
- `KadomtsevPetviashvili.hirotaSelfBilinear`, `KadomtsevPetviashvili.coleHopfPotential`,
  `KadomtsevPetviashvili.coleHopfPotential_eq_two_partialXi_log`,
  `KadomtsevPetviashvili.kpResidual_coleHopfPotential`: Hirota self-bilinear form and exact
  Cole–Hopf reduction theorem.
- `KadomtsevPetviashvili.LumpParams`, `KadomtsevPetviashvili.lumpG`,
  `KadomtsevPetviashvili.lumpH`, `KadomtsevPetviashvili.lumpTau`,
  `KadomtsevPetviashvili.lumpSolution`: quadratic tau-function and rational lump soliton ansatz.
- `KadomtsevPetviashvili.lumpTau_pos`, `KadomtsevPetviashvili.contDiff_lumpSolution`,
  `KadomtsevPetviashvili.hirotaSelfBilinear_lumpTau`,
  `KadomtsevPetviashvili.kpResidual_lumpSolution`,
  `KadomtsevPetviashvili.lumpSolution_center`,
  `KadomtsevPetviashvili.tendsto_lumpSolution_zero`: positivity, global smoothness, Hirota
  bilinear identity, exact KP-I lump soliton theorem, peak amplitude formula, and spatial
  localization in all planar directions.
-/

public section

namespace KadomtsevPetviashvili

/-! ### Coordinate Partial Derivatives and KP / Hirota Operators -/

/-- First partial derivative with respect to the longitudinal coordinate `ξ`. -/
@[expose] noncomputable def partialXi (φ : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ) : ℝ :=
  deriv (fun s ↦ φ s χ τ) ξ

/-- First partial derivative with respect to the transverse coordinate `χ`. -/
@[expose] noncomputable def partialChi (φ : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ) : ℝ :=
  deriv (fun y ↦ φ ξ y τ) χ

/-- First partial derivative with respect to the slow time coordinate `τ`. -/
@[expose] noncomputable def partialTau (φ : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ) : ℝ :=
  deriv (fun t ↦ φ ξ χ t) τ

/-- Unapplied definitional equation for `partialXi`. -/
theorem partialXi_def (φ : ℝ → ℝ → ℝ → ℝ) :
    partialXi φ = fun ξ χ τ ↦ deriv (fun s ↦ φ s χ τ) ξ := rfl

/-- Unapplied definitional equation for `partialChi`. -/
theorem partialChi_def (φ : ℝ → ℝ → ℝ → ℝ) :
    partialChi φ = fun ξ χ τ ↦ deriv (fun y ↦ φ ξ y τ) χ := rfl

/-- Unapplied definitional equation for `partialTau`. -/
theorem partialTau_def (φ : ℝ → ℝ → ℝ → ℝ) :
    partialTau φ = fun ξ χ τ ↦ deriv (fun t ↦ φ ξ χ t) τ := rfl

/-- Pointwise evaluation of `partialXi`. -/
@[simp] theorem partialXi_apply (φ : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ) :
    partialXi φ ξ χ τ = deriv (fun s ↦ φ s χ τ) ξ := rfl

/-- Pointwise evaluation of `partialChi`. -/
@[simp] theorem partialChi_apply (φ : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ) :
    partialChi φ ξ χ τ = deriv (fun y ↦ φ ξ y τ) χ := rfl

/-- Pointwise evaluation of `partialTau`. -/
@[simp] theorem partialTau_apply (φ : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ) :
    partialTau φ ξ χ τ = deriv (fun t ↦ φ ξ χ t) τ := rfl

/-- Classical Kadomtsev–Petviashvili differential residual
`∂_ξ(∂_τ φ + 6 φ ∂_ξ φ + ∂_ξ³ φ) - σ ∂_χ² φ`, where `σ = 1` gives KP-I and `σ = -1` gives KP-II. -/
@[expose] noncomputable def kpResidual (σ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ) : ℝ :=
  partialXi (fun s y t ↦
    partialTau φ s y t + 6 * φ s y t * partialXi φ s y t +
      partialXi (partialXi (partialXi φ)) s y t) ξ χ τ -
    σ * partialChi (partialChi φ) ξ χ τ

/-- Unapplied definitional equation for `kpResidual`. -/
theorem kpResidual_def (σ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ) :
    kpResidual σ φ = fun ξ χ τ ↦
      partialXi (fun s y t ↦
        partialTau φ s y t + 6 * φ s y t * partialXi φ s y t +
          partialXi (partialXi (partialXi φ)) s y t) ξ χ τ -
        σ * partialChi (partialChi φ) ξ χ τ := rfl

/-- Pointwise evaluation of `kpResidual`. -/
@[simp] theorem kpResidual_apply (σ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ) :
    kpResidual σ φ ξ χ τ =
      partialXi (fun s y t ↦
        partialTau φ s y t + 6 * φ s y t * partialXi φ s y t +
          partialXi (partialXi (partialXi φ)) s y t) ξ χ τ -
        σ * partialChi (partialChi φ) ξ χ τ := rfl

/-- Predicate asserting that `φ : ℝ → ℝ → ℝ → ℝ` solves the Kadomtsev–Petviashvili equation with
dispersion sign `σ` everywhere on `ℝ³`. -/
def IsKpSolution (σ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ξ χ τ : ℝ, kpResidual σ φ ξ χ τ = 0

/-- Unfolding lemma for `IsKpSolution`. -/
@[simp] theorem isKpSolution_iff (σ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ) :
    IsKpSolution σ φ ↔ ∀ ξ χ τ : ℝ, kpResidual σ φ ξ χ τ = 0 := Iff.rfl

/-- Hirota self-bilinear form `(D_ξ D_τ + D_ξ⁴ - σ D_χ²)(f · f)` evaluated at `(ξ, χ, τ)`. -/
@[expose] noncomputable def hirotaSelfBilinear (σ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ) : ℝ :=
  2 * ((partialXi (partialTau f) ξ χ τ * f ξ χ τ -
      partialXi f ξ χ τ * partialTau f ξ χ τ) +
    (partialXi (partialXi (partialXi (partialXi f))) ξ χ τ * f ξ χ τ -
      4 * partialXi (partialXi (partialXi f)) ξ χ τ * partialXi f ξ χ τ +
      3 * (partialXi (partialXi f) ξ χ τ) ^ 2) -
    σ * (partialChi (partialChi f) ξ χ τ * f ξ χ τ -
      (partialChi f ξ χ τ) ^ 2))

/-- Unapplied definitional equation for `hirotaSelfBilinear`. -/
theorem hirotaSelfBilinear_def (σ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    hirotaSelfBilinear σ f = fun ξ χ τ ↦
      2 * ((partialXi (partialTau f) ξ χ τ * f ξ χ τ -
          partialXi f ξ χ τ * partialTau f ξ χ τ) +
        (partialXi (partialXi (partialXi (partialXi f))) ξ χ τ * f ξ χ τ -
          4 * partialXi (partialXi (partialXi f)) ξ χ τ * partialXi f ξ χ τ +
          3 * (partialXi (partialXi f) ξ χ τ) ^ 2) -
        σ * (partialChi (partialChi f) ξ χ τ * f ξ χ τ -
          (partialChi f ξ χ τ) ^ 2)) := rfl

/-- Rational Cole–Hopf / Hirota potential `2 (f_{ξξ} f - f_ξ²) / f²`. -/
@[expose] noncomputable def coleHopfPotential (f : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ) : ℝ :=
  2 * ((partialXi (partialXi f) ξ χ τ * f ξ χ τ - (partialXi f ξ χ τ) ^ 2) /
    (f ξ χ τ) ^ 2)

/-- Unapplied definitional equation for `coleHopfPotential`. -/
theorem coleHopfPotential_def (f : ℝ → ℝ → ℝ → ℝ) :
    coleHopfPotential f = fun ξ χ τ ↦
      2 * ((partialXi (partialXi f) ξ χ τ * f ξ χ τ - (partialXi f ξ χ τ) ^ 2) /
        (f ξ χ τ) ^ 2) := rfl

/-- Pointwise evaluation of `coleHopfPotential`. -/
@[simp] theorem coleHopfPotential_apply (f : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ) :
    coleHopfPotential f ξ χ τ =
      2 * ((partialXi (partialXi f) ξ χ τ * f ξ χ τ - (partialXi f ξ χ τ) ^ 2) /
        (f ξ χ τ) ^ 2) := rfl

/-! ### Smoothness and Cole–Hopf Reduction Helpers -/

private abbrev IsSmooth3 (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)

private lemma deriv_fun_congr {g₁ g₂ : ℝ → ℝ} (h : ∀ x, g₁ x = g₂ x) (x : ℝ) :
    deriv g₁ x = deriv g₂ x :=
  congrArg (fun g ↦ deriv g x) (funext h)

private lemma hasDerivAt_lineXi (s y t : ℝ) :
    HasDerivAt (fun r ↦ (r, y, t)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) s :=
  HasFDerivAtFilter.prodMk (hasDerivAt_id s)
    (HasFDerivAtFilter.prodMk (hasDerivAt_const s y) (hasDerivAt_const s t))

private lemma hasDerivAt_lineChi (s y t : ℝ) :
    HasDerivAt (fun r ↦ (s, r, t)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) y :=
  HasFDerivAtFilter.prodMk (hasDerivAt_const y s)
    (HasFDerivAtFilter.prodMk (hasDerivAt_id y) (hasDerivAt_const y t))

private lemma hasDerivAt_lineTau (s y t : ℝ) :
    HasDerivAt (fun r ↦ (s, y, r)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) t :=
  HasFDerivAtFilter.prodMk (hasDerivAt_const t s)
    (HasFDerivAtFilter.prodMk (hasDerivAt_const t y) (hasDerivAt_id t))

private lemma partialXi_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (s y t : ℝ) :
    partialXi f s y t =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (s, y, t) (1, 0, 0) := by
  let F : ℝ × ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2.1 q.2.2
  have hdiff : DifferentiableAt ℝ F (s, y, t) := hf.differentiable (by decide) (s, y, t)
  have hline : HasDerivAt (F ∘ fun r ↦ (r, y, t)) (fderiv ℝ F (s, y, t) (1, 0, 0)) s :=
    hdiff.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_lineXi s y t)
  exact hline.deriv

private lemma partialChi_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (s y t : ℝ) :
    partialChi f s y t =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (s, y, t) (0, 1, 0) := by
  let F : ℝ × ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2.1 q.2.2
  have hdiff : DifferentiableAt ℝ F (s, y, t) := hf.differentiable (by decide) (s, y, t)
  have hline : HasDerivAt (F ∘ fun r ↦ (s, r, t)) (fderiv ℝ F (s, y, t) (0, 1, 0)) y :=
    hdiff.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_lineChi s y t)
  exact hline.deriv

private lemma partialTau_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (s y t : ℝ) :
    partialTau f s y t =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (s, y, t) (0, 0, 1) := by
  let F : ℝ × ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2.1 q.2.2
  have hdiff : DifferentiableAt ℝ F (s, y, t) := hf.differentiable (by decide) (s, y, t)
  have hline : HasDerivAt (F ∘ fun r ↦ (s, y, r)) (fderiv ℝ F (s, y, t) (0, 0, 1)) t :=
    hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_lineTau s y t)
  exact hline.deriv

private lemma isSmooth3_partialXi {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) :
    IsSmooth3 (partialXi f) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ partialXi f p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p (1, 0, 0) :=
    funext fun p ↦ partialXi_eq_fderiv hf p.1 p.2.1 p.2.2
  rw [IsSmooth3, heq]
  exact (hf.fderiv_right le_top).clm_apply contDiff_const

private lemma isSmooth3_partialChi {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) :
    IsSmooth3 (partialChi f) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ partialChi f p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p (0, 1, 0) :=
    funext fun p ↦ partialChi_eq_fderiv hf p.1 p.2.1 p.2.2
  rw [IsSmooth3, heq]
  exact (hf.fderiv_right le_top).clm_apply contDiff_const

private lemma isSmooth3_partialTau {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) :
    IsSmooth3 (partialTau f) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ partialTau f p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p (0, 0, 1) :=
    funext fun p ↦ partialTau_eq_fderiv hf p.1 p.2.1 p.2.2
  rw [IsSmooth3, heq]
  exact (hf.fderiv_right le_top).clm_apply contDiff_const

private lemma hasDerivAt_xi {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (ξ χ τ : ℝ) :
    HasDerivAt (fun s ↦ g s χ τ) (partialXi g ξ χ τ) ξ := by
  have h1 : DifferentiableAt ℝ (fun s ↦ g s χ τ) ξ :=
    (hg.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable
      (by decide) ξ
  exact h1.hasDerivAt

private lemma hasDerivAt_chi {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (ξ χ τ : ℝ) :
    HasDerivAt (fun y ↦ g ξ y τ) (partialChi g ξ χ τ) χ := by
  have h1 : DifferentiableAt ℝ (fun y ↦ g ξ y τ) χ :=
    (hg.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
      (by decide) χ
  exact h1.hasDerivAt

private lemma hasDerivAt_tau {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (ξ χ τ : ℝ) :
    HasDerivAt (fun t ↦ g ξ χ t) (partialTau g ξ χ τ) τ := by
  have h1 : DifferentiableAt ℝ (fun t ↦ g ξ χ t) τ :=
    (hg.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
      (by decide) τ
  exact h1.hasDerivAt

private lemma fderiv_apply_const_eval {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ ⊤ F)
    (p v w : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ F q v) p w = fderiv ℝ (fderiv ℝ F) p w v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right le_top).differentiable WithTop.top_ne_zero p
  have hclm := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v p)).fderiv
  simpa using congrFun (congrArg DFunLike.coe hclm) w

private lemma partialXi_partialTau_comm {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (ξ χ τ : ℝ) :
    partialXi (partialTau f) ξ χ τ = partialTau (partialXi f) ξ χ τ := by
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ f p.1 p.2.1 p.2.2
  have hF : ContDiff ℝ ⊤ F := hf
  have hsymm : fderiv ℝ (fderiv ℝ F) (ξ, χ, τ) (0, 0, 1) (1, 0, 0) =
      fderiv ℝ (fderiv ℝ F) (ξ, χ, τ) (1, 0, 0) (0, 0, 1) :=
    hF.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  have hL : partialXi (partialTau f) ξ χ τ =
      fderiv ℝ (fderiv ℝ F) (ξ, χ, τ) (1, 0, 0) (0, 0, 1) := by
    rw [partialXi_eq_fderiv (isSmooth3_partialTau hf)]
    have hcongr : (fun q : ℝ × ℝ × ℝ ↦ partialTau f q.1 q.2.1 q.2.2) =
        (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ F q (0, 0, 1)) :=
      funext fun q ↦ partialTau_eq_fderiv hf q.1 q.2.1 q.2.2
    rw [hcongr, fderiv_apply_const_eval hF]
  have hR : partialTau (partialXi f) ξ χ τ =
      fderiv ℝ (fderiv ℝ F) (ξ, χ, τ) (0, 0, 1) (1, 0, 0) := by
    rw [partialTau_eq_fderiv (isSmooth3_partialXi hf)]
    have hcongr : (fun q : ℝ × ℝ × ℝ ↦ partialXi f q.1 q.2.1 q.2.2) =
        (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ F q (1, 0, 0)) :=
      funext fun q ↦ partialXi_eq_fderiv hf q.1 q.2.1 q.2.2
    rw [hcongr, fderiv_apply_const_eval hF]
  rw [hL, hR, hsymm]

private lemma partialXi_partialChi_comm {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (ξ χ τ : ℝ) :
    partialXi (partialChi f) ξ χ τ = partialChi (partialXi f) ξ χ τ := by
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ f p.1 p.2.1 p.2.2
  have hF : ContDiff ℝ ⊤ F := hf
  have hsymm : fderiv ℝ (fderiv ℝ F) (ξ, χ, τ) (0, 1, 0) (1, 0, 0) =
      fderiv ℝ (fderiv ℝ F) (ξ, χ, τ) (1, 0, 0) (0, 1, 0) :=
    hF.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  have hL : partialXi (partialChi f) ξ χ τ =
      fderiv ℝ (fderiv ℝ F) (ξ, χ, τ) (1, 0, 0) (0, 1, 0) := by
    rw [partialXi_eq_fderiv (isSmooth3_partialChi hf)]
    have hcongr : (fun q : ℝ × ℝ × ℝ ↦ partialChi f q.1 q.2.1 q.2.2) =
        (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ F q (0, 1, 0)) :=
      funext fun q ↦ partialChi_eq_fderiv hf q.1 q.2.1 q.2.2
    rw [hcongr, fderiv_apply_const_eval hF]
  have hR : partialChi (partialXi f) ξ χ τ =
      fderiv ℝ (fderiv ℝ F) (ξ, χ, τ) (0, 1, 0) (1, 0, 0) := by
    rw [partialChi_eq_fderiv (isSmooth3_partialXi hf)]
    have hcongr : (fun q : ℝ × ℝ × ℝ ↦ partialXi f q.1 q.2.1 q.2.2) =
        (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ F q (1, 0, 0)) :=
      funext fun q ↦ partialXi_eq_fderiv hf q.1 q.2.1 q.2.2
    rw [hcongr, fderiv_apply_const_eval hF]
  rw [hL, hR, hsymm]

/-- For a smooth positive function `f`, `coleHopfPotential f` coincides with `2 ∂_ξ² (ln f)`. -/
theorem coleHopfPotential_eq_two_partialXi_log {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hpos : ∀ ξ χ τ : ℝ, 0 < f ξ χ τ) (ξ χ τ : ℝ) :
    coleHopfPotential f ξ χ τ =
      2 * partialXi (partialXi (fun s y t ↦ Real.log (f s y t))) ξ χ τ := by
  have hf1 : IsSmooth3 (partialXi f) := isSmooth3_partialXi hf
  have hlog : ∀ s : ℝ, partialXi (fun u y t ↦ Real.log (f u y t)) s χ τ =
      partialXi f s χ τ / f s χ τ := by
    intro s
    have hd : HasDerivAt (fun u ↦ Real.log (f u χ τ))
        (partialXi f s χ τ / f s χ τ) s := by
      simpa [div_eq_mul_inv, mul_comm] using
        ((hasDerivAt_xi hf s χ τ).log (hpos s χ τ).ne')
    exact hd.deriv
  have hq : HasDerivAt (fun s ↦ partialXi f s χ τ / f s χ τ)
      ((partialXi (partialXi f) ξ χ τ * f ξ χ τ -
          partialXi f ξ χ τ * partialXi f ξ χ τ) / (f ξ χ τ) ^ 2) ξ :=
    (hasDerivAt_xi hf1 ξ χ τ).div (hasDerivAt_xi hf ξ χ τ) (hpos ξ χ τ).ne'
  have hcongr : partialXi (partialXi (fun s y t ↦ Real.log (f s y t))) ξ χ τ =
      deriv (fun s ↦ partialXi f s χ τ / f s χ τ) ξ :=
    deriv_fun_congr hlog ξ
  rw [coleHopfPotential_apply, hcongr, hq.deriv]
  ring

private lemma hasDerivAt_fun_pow {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) (n : ℕ) :
    HasDerivAt (fun u ↦ g u ^ n) (n * g x ^ (n - 1) * g') x :=
  hg.pow n

private lemma hasDerivAt_fun_add {g h : ℝ → ℝ} {g' h' x : ℝ}
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun u ↦ g u + h u) (g' + h') x :=
  hg.add hh

private lemma hasDerivAt_fun_sub {g h : ℝ → ℝ} {g' h' x : ℝ}
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun u ↦ g u - h u) (g' - h') x :=
  hg.sub hh

private lemma hasDerivAt_fun_mul {g h : ℝ → ℝ} {g' h' x : ℝ}
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun u ↦ g u * h u) (g' * h x + g x * h') x :=
  hg.mul hh

private lemma hasDerivAt_fun_div {g h : ℝ → ℝ} {g' h' x : ℝ}
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) (hx : h x ≠ 0) :
    HasDerivAt (fun u ↦ g u / h u) ((g' * h x - g x * h') / h x ^ 2) x :=
  hg.div hh hx

private lemma hasDerivAt_fun_const_mul {g : ℝ → ℝ} {g' x : ℝ} (c : ℝ)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun u ↦ c * g u) (c * g') x :=
  hg.const_mul c

/-- Cole–Hopf reduction identity: for any smooth positive function `f`, the KP residual of
`φ = coleHopfPotential f` equals `∂_ξ² (hirotaSelfBilinear σ f / f²)`. -/
theorem kpResidual_coleHopfPotential (σ : ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hpos : ∀ ξ χ τ : ℝ, 0 < f ξ χ τ) (ξ χ τ : ℝ) :
    kpResidual σ (coleHopfPotential f) ξ χ τ =
      partialXi (partialXi (fun s y t ↦
        hirotaSelfBilinear σ f s y t / (f s y t) ^ 2)) ξ χ τ := by
  have hf_x := isSmooth3_partialXi hf
  have hf_xx := isSmooth3_partialXi hf_x
  have hf_xxx := isSmooth3_partialXi hf_xx
  have hf_xxxx := isSmooth3_partialXi hf_xxx
  have hf_xxxxx := isSmooth3_partialXi hf_xxxx
  have hf_c := isSmooth3_partialChi hf
  have hf_cc := isSmooth3_partialChi hf_c
  have hf_t := isSmooth3_partialTau hf
  have hf_xt := isSmooth3_partialXi hf_t
  have hne : ∀ s y t : ℝ, f s y t ≠ 0 := fun s y t ↦ (hpos s y t).ne'
  have hsq_ne : ∀ s y t : ℝ, (f s y t) ^ 2 ≠ 0 := fun s y t ↦ pow_ne_zero 2 (hne s y t)
  have h_phi_x : ∀ s y t : ℝ, partialXi (coleHopfPotential f) s y t =
      2 * ((partialXi (partialXi (partialXi f)) s y t * (f s y t) ^ 2 -
        3 * partialXi (partialXi f) s y t * partialXi f s y t * f s y t +
        2 * (partialXi f s y t) ^ 3) / (f s y t) ^ 3) := by
    intro s y t
    have hnum := hasDerivAt_fun_sub
      (hasDerivAt_fun_mul (hasDerivAt_xi hf_xx s y t) (hasDerivAt_xi hf s y t))
      (hasDerivAt_fun_pow (hasDerivAt_xi hf_x s y t) 2)
    have hden := hasDerivAt_fun_pow (hasDerivAt_xi hf s y t) 2
    have hq := hasDerivAt_fun_const_mul 2 (hasDerivAt_fun_div hnum hden (hsq_ne s y t))
    rw [partialXi_apply, coleHopfPotential_def, hq.deriv]
    have hf0 := hne s y t
    field_simp
    ring
  have h_phi_xx : ∀ s y t : ℝ, partialXi (partialXi (coleHopfPotential f)) s y t =
      2 * ((partialXi (partialXi (partialXi (partialXi f))) s y t * (f s y t) ^ 3 -
        (4 * partialXi (partialXi (partialXi f)) s y t * partialXi f s y t +
          3 * (partialXi (partialXi f) s y t) ^ 2) * (f s y t) ^ 2 +
        12 * partialXi (partialXi f) s y t * (partialXi f s y t) ^ 2 * f s y t -
        6 * (partialXi f s y t) ^ 4) / (f s y t) ^ 4) := by
    intro s y t
    have hsq := hasDerivAt_fun_pow (hasDerivAt_xi hf s y t) 2
    have hcube := hasDerivAt_fun_pow (hasDerivAt_xi hf_x s y t) 3
    have hnum := hasDerivAt_fun_add
      (hasDerivAt_fun_sub
        (hasDerivAt_fun_mul (hasDerivAt_xi hf_xxx s y t) hsq)
        (hasDerivAt_fun_mul
          (hasDerivAt_fun_mul (hasDerivAt_fun_const_mul 3 (hasDerivAt_xi hf_xx s y t))
            (hasDerivAt_xi hf_x s y t))
          (hasDerivAt_xi hf s y t)))
      (hasDerivAt_fun_const_mul 2 hcube)
    have hden := hasDerivAt_fun_pow (hasDerivAt_xi hf s y t) 3
    have hq := hasDerivAt_fun_const_mul 2
      (hasDerivAt_fun_div hnum hden (pow_ne_zero 3 (hne s y t)))
    have hcongr : partialXi (partialXi (coleHopfPotential f)) s y t =
        deriv (fun u ↦ 2 * ((partialXi (partialXi (partialXi f)) u y t * (f u y t) ^ 2 -
          3 * partialXi (partialXi f) u y t * partialXi f u y t * f u y t +
          2 * (partialXi f u y t) ^ 3) / (f u y t) ^ 3)) s :=
      deriv_fun_congr (fun u ↦ h_phi_x u y t) s
    rw [hcongr, hq.deriv]
    have hf0 := hne s y t
    field_simp
    ring
  have h_phi_t : ∀ s y t : ℝ, partialTau (coleHopfPotential f) s y t =
      2 * (((partialTau (partialXi (partialXi f)) s y t * f s y t +
        partialXi (partialXi f) s y t * partialTau f s y t -
        2 * partialXi f s y t * partialTau (partialXi f) s y t) * (f s y t) ^ 2 -
        (partialXi (partialXi f) s y t * f s y t - (partialXi f s y t) ^ 2) *
          (2 * f s y t * partialTau f s y t)) / ((f s y t) ^ 2) ^ 2) := by
    intro s y t
    have hp2 := hasDerivAt_fun_pow (hasDerivAt_tau hf_x s y t) 2
    have hnum := hasDerivAt_fun_sub
      (hasDerivAt_fun_mul (hasDerivAt_tau hf_xx s y t) (hasDerivAt_tau hf s y t)) hp2
    have hden := hasDerivAt_fun_pow (hasDerivAt_tau hf s y t) 2
    rw [partialTau_apply, coleHopfPotential_def,
      (hasDerivAt_fun_const_mul 2 (hasDerivAt_fun_div hnum hden (hsq_ne s y t))).deriv]
    have hf0 := hne s y t
    field_simp
    ring
  have h_inner : ∀ s y t : ℝ,
      partialTau (coleHopfPotential f) s y t +
        6 * coleHopfPotential f s y t * partialXi (coleHopfPotential f) s y t +
        partialXi (partialXi (partialXi (coleHopfPotential f))) s y t =
      partialXi (fun u w r ↦
        2 * (((partialXi (partialTau f) u w r * f u w r -
          partialXi f u w r * partialTau f u w r) +
          (partialXi (partialXi (partialXi (partialXi f))) u w r * f u w r -
            4 * partialXi (partialXi (partialXi f)) u w r * partialXi f u w r +
            3 * (partialXi (partialXi f) u w r) ^ 2)) / (f u w r) ^ 2)) s y t := by
    intro s y t
    have h_phi_xxx : partialXi (partialXi (partialXi (coleHopfPotential f))) s y t =
        deriv (fun u ↦ 2 * ((partialXi (partialXi (partialXi (partialXi f))) u y t * (f u y t) ^ 3 -
          (4 * partialXi (partialXi (partialXi f)) u y t * partialXi f u y t +
            3 * (partialXi (partialXi f) u y t) ^ 2) * (f u y t) ^ 2 +
          12 * partialXi (partialXi f) u y t * (partialXi f u y t) ^ 2 * f u y t -
          6 * (partialXi f u y t) ^ 4) / (f u y t) ^ 4)) s :=
      deriv_fun_congr (fun u ↦ h_phi_xx u y t) s
    have hf2 := hasDerivAt_fun_pow (hasDerivAt_xi hf s y t) 2
    have hf3 := hasDerivAt_fun_pow (hasDerivAt_xi hf s y t) 3
    have hf4 := hasDerivAt_fun_pow (hasDerivAt_xi hf s y t) 4
    have hfx2 := hasDerivAt_fun_pow (hasDerivAt_xi hf_x s y t) 2
    have hfx4 := hasDerivAt_fun_pow (hasDerivAt_xi hf_x s y t) 4
    have hfxx2 := hasDerivAt_fun_pow (hasDerivAt_xi hf_xx s y t) 2
    have hA := hasDerivAt_fun_mul (hasDerivAt_xi hf_xxxx s y t) hf3
    have hB := hasDerivAt_fun_mul
      (hasDerivAt_fun_add
        (hasDerivAt_fun_mul (hasDerivAt_fun_const_mul 4 (hasDerivAt_xi hf_xxx s y t))
          (hasDerivAt_xi hf_x s y t))
        (hasDerivAt_fun_const_mul 3 hfxx2))
      hf2
    have hC := hasDerivAt_fun_mul
      (hasDerivAt_fun_mul (hasDerivAt_fun_const_mul 12 (hasDerivAt_xi hf_xx s y t)) hfx2)
      (hasDerivAt_xi hf s y t)
    have hd_xxx := hasDerivAt_fun_const_mul 2
      (hasDerivAt_fun_div
        (hasDerivAt_fun_sub (hasDerivAt_fun_add (hasDerivAt_fun_sub hA hB) hC)
          (hasDerivAt_fun_const_mul 6 hfx4))
        hf4 (pow_ne_zero 4 (hne s y t)))
    have h1 := hasDerivAt_fun_sub
      (hasDerivAt_fun_mul (hasDerivAt_xi hf_xt s y t) (hasDerivAt_xi hf s y t))
      (hasDerivAt_fun_mul (hasDerivAt_xi hf_x s y t) (hasDerivAt_xi hf_t s y t))
    have h2 := hasDerivAt_fun_add
      (hasDerivAt_fun_sub
        (hasDerivAt_fun_mul (hasDerivAt_xi hf_xxxx s y t) (hasDerivAt_xi hf s y t))
        (hasDerivAt_fun_mul (hasDerivAt_fun_const_mul 4 (hasDerivAt_xi hf_xxx s y t))
          (hasDerivAt_xi hf_x s y t)))
      (hasDerivAt_fun_const_mul 3 hfxx2)
    have hR := hasDerivAt_fun_const_mul 2
      (hasDerivAt_fun_div (hasDerivAt_fun_add h1 h2) hf2 (hsq_ne s y t))
    rw [h_phi_t, coleHopfPotential_apply, h_phi_x, h_phi_xxx, hd_xxx.deriv]
    rw [show partialXi (fun u w r ↦
        2 * (((partialXi (partialTau f) u w r * f u w r -
          partialXi f u w r * partialTau f u w r) +
          (partialXi (partialXi (partialXi (partialXi f))) u w r * f u w r -
            4 * partialXi (partialXi (partialXi f)) u w r * partialXi f u w r +
            3 * (partialXi (partialXi f) u w r) ^ 2)) / (f u w r) ^ 2)) s y t =
      deriv (fun u ↦
        2 * (((partialXi (partialTau f) u y t * f u y t -
          partialXi f u y t * partialTau f u y t) +
          (partialXi (partialXi (partialXi (partialXi f))) u y t * f u y t -
            4 * partialXi (partialXi (partialXi f)) u y t * partialXi f u y t +
            3 * (partialXi (partialXi f) u y t) ^ 2)) / (f u y t) ^ 2)) s from rfl, hR.deriv]
    have hc1 : partialTau (partialXi f) s y t = partialXi (partialTau f) s y t :=
      (partialXi_partialTau_comm hf s y t).symm
    have hc2 : partialTau (partialXi (partialXi f)) s y t =
        partialXi (partialXi (partialTau f)) s y t := by
      rw [← partialXi_partialTau_comm hf_x s y t]
      exact deriv_fun_congr (fun u ↦ (partialXi_partialTau_comm hf u y t).symm) s
    rw [hc1, hc2]
    simp only [Nat.cast_ofNat]
    have hf0 := hne s y t
    field_simp
    ring
  have h_chi_eq : ∀ s y t : ℝ, partialChi (partialChi (coleHopfPotential f)) s y t =
      partialXi (partialXi (fun u w r ↦
        2 * ((partialChi (partialChi f) u w r * f u w r -
          (partialChi f u w r) ^ 2) / (f u w r) ^ 2))) s y t := by
    intro s y t
    let L : ℝ → ℝ → ℝ → ℝ := fun u w r ↦ Real.log (f u w r)
    have hL : IsSmooth3 L := hf.log (fun p ↦ hne p.1 p.2.1 p.2.2)
    have h_chichi_L : ∀ u w r : ℝ,
        2 * ((partialChi (partialChi f) u w r * f u w r -
          (partialChi f u w r) ^ 2) / (f u w r) ^ 2) =
        2 * partialChi (partialChi L) u w r := by
      intro u w r
      have hcL : ∀ z : ℝ, partialChi L u z r = partialChi f u z r / f u z r := by
        intro z
        simpa [L, div_eq_mul_inv, mul_comm] using
          ((hasDerivAt_chi hf u z r).log (hne u z r)).deriv
      have hq : HasDerivAt (fun z ↦ partialChi f u z r / f u z r)
          ((partialChi (partialChi f) u w r * f u w r -
            partialChi f u w r * partialChi f u w r) / (f u w r) ^ 2) w :=
        (hasDerivAt_chi hf_c u w r).div (hasDerivAt_chi hf u w r) (hne u w r)
      have hcongr : partialChi (partialChi L) u w r =
          deriv (fun z ↦ partialChi f u z r / f u z r) w :=
        deriv_fun_congr hcL w
      rw [hcongr, hq.deriv]
      ring
    have h_lhs : partialChi (partialChi (coleHopfPotential f)) s y t =
        2 * partialChi (partialChi (partialXi (partialXi L))) s y t := by
      have h1 : ∀ u w r : ℝ, coleHopfPotential f u w r = 2 * partialXi (partialXi L) u w r :=
        fun u w r ↦ coleHopfPotential_eq_two_partialXi_log hf hpos u w r
      have h2 : ∀ w : ℝ, partialChi (coleHopfPotential f) s w t =
          2 * partialChi (partialXi (partialXi L)) s w t := by
        intro w
        have hd :=
          (hasDerivAt_chi (isSmooth3_partialXi (isSmooth3_partialXi hL)) s w t).differentiableAt
        rw [partialChi_apply, deriv_fun_congr (fun z ↦ h1 s z t), deriv_const_mul 2 hd]
        rfl
      have hd :=
        (hasDerivAt_chi
          (isSmooth3_partialChi (isSmooth3_partialXi (isSmooth3_partialXi hL)))
          s y t).differentiableAt
      rw [partialChi_apply, deriv_fun_congr h2, deriv_const_mul 2 hd]
      rfl
    have h_rhs : partialXi (partialXi (fun u w r ↦
        2 * ((partialChi (partialChi f) u w r * f u w r -
          (partialChi f u w r) ^ 2) / (f u w r) ^ 2))) s y t =
        2 * partialXi (partialXi (partialChi (partialChi L))) s y t := by
      have h2 : ∀ u : ℝ, partialXi (fun a b c ↦
          2 * ((partialChi (partialChi f) a b c * f a b c -
            (partialChi f a b c) ^ 2) / (f a b c) ^ 2)) u y t =
          2 * partialXi (partialChi (partialChi L)) u y t := by
        intro u
        have hd :=
          (hasDerivAt_xi (isSmooth3_partialChi (isSmooth3_partialChi hL)) u y t).differentiableAt
        rw [partialXi_apply, deriv_fun_congr (fun a ↦ h_chichi_L a y t), deriv_const_mul 2 hd]
        rfl
      have hd :=
        (hasDerivAt_xi
          (isSmooth3_partialXi (isSmooth3_partialChi (isSmooth3_partialChi hL)))
          s y t).differentiableAt
      rw [partialXi_apply, deriv_fun_congr h2, deriv_const_mul 2 hd]
      rfl
    rw [h_lhs, h_rhs]
    congr 1
    have hL_x := isSmooth3_partialXi hL
    have hL_c := isSmooth3_partialChi hL
    have hL_xc := isSmooth3_partialXi hL_c
    have hstep1 : ∀ u w r : ℝ,
        partialChi (partialXi (partialXi L)) u w r =
        partialXi (partialXi (partialChi L)) u w r := by
      intro u w r
      rw [← partialXi_partialChi_comm hL_x u w r]
      exact deriv_fun_congr (fun a ↦ (partialXi_partialChi_comm hL a w r).symm) u
    have hstep2 : partialChi (partialChi (partialXi (partialXi L))) s y t =
        partialChi (partialXi (partialXi (partialChi L))) s y t :=
      deriv_fun_congr (fun w ↦ hstep1 s w t) y
    rw [hstep2, ← partialXi_partialChi_comm hL_xc s y t]
    exact deriv_fun_congr (fun u ↦ (partialXi_partialChi_comm hL_c u y t).symm) s
  rw [kpResidual_apply]
  have h1 : partialXi (fun s y t ↦
      partialTau (coleHopfPotential f) s y t +
        6 * coleHopfPotential f s y t * partialXi (coleHopfPotential f) s y t +
        partialXi (partialXi (partialXi (coleHopfPotential f))) s y t) ξ χ τ =
      partialXi (partialXi (fun u w r ↦
        2 * (((partialXi (partialTau f) u w r * f u w r -
          partialXi f u w r * partialTau f u w r) +
          (partialXi (partialXi (partialXi (partialXi f))) u w r * f u w r -
            4 * partialXi (partialXi (partialXi f)) u w r * partialXi f u w r +
            3 * (partialXi (partialXi f) u w r) ^ 2)) / (f u w r) ^ 2))) ξ χ τ :=
    deriv_fun_congr (fun s ↦ h_inner s χ τ) ξ
  rw [h1, h_chi_eq]
  let A : ℝ → ℝ → ℝ → ℝ := fun u w r ↦
    2 * (((partialXi (partialTau f) u w r * f u w r -
      partialXi f u w r * partialTau f u w r) +
      (partialXi (partialXi (partialXi (partialXi f))) u w r * f u w r -
        4 * partialXi (partialXi (partialXi f)) u w r * partialXi f u w r +
        3 * (partialXi (partialXi f) u w r) ^ 2)) / (f u w r) ^ 2)
  let B : ℝ → ℝ → ℝ → ℝ := fun u w r ↦
    2 * ((partialChi (partialChi f) u w r * f u w r -
      (partialChi f u w r) ^ 2) / (f u w r) ^ 2)
  have hA_sm : IsSmooth3 A := by
    have hnum : IsSmooth3 (fun u w r ↦
        (partialXi (partialTau f) u w r * f u w r -
          partialXi f u w r * partialTau f u w r) +
          (partialXi (partialXi (partialXi (partialXi f))) u w r * f u w r -
            4 * partialXi (partialXi (partialXi f)) u w r * partialXi f u w r +
            3 * (partialXi (partialXi f) u w r) ^ 2)) :=
      ((hf_xt.mul hf).sub (hf_x.mul hf_t)).add
        (((hf_xxxx.mul hf).sub ((contDiff_const.mul hf_xxx).mul hf_x)).add
          (contDiff_const.mul (hf_xx.pow 2)))
    exact contDiff_const.mul (ContDiff.div hnum (hf.pow 2) (fun p ↦ hsq_ne p.1 p.2.1 p.2.2))
  have hB_sm : IsSmooth3 B := by
    have hnum : IsSmooth3 (fun u w r ↦
        partialChi (partialChi f) u w r * f u w r - (partialChi f u w r) ^ 2) :=
      (hf_cc.mul hf).sub (hf_c.pow 2)
    exact contDiff_const.mul (ContDiff.div hnum (hf.pow 2) (fun p ↦ hsq_ne p.1 p.2.1 p.2.2))
  have hsplit : ∀ u w r : ℝ,
      hirotaSelfBilinear σ f u w r / (f u w r) ^ 2 = A u w r - σ * B u w r := by
    intro u w r
    simp only [hirotaSelfBilinear, A, B]
    have hf0 := hne u w r
    field_simp
  have hxi1 : ∀ s : ℝ,
      partialXi (fun u w r ↦ hirotaSelfBilinear σ f u w r / (f u w r) ^ 2) s χ τ =
      partialXi A s χ τ - σ * partialXi B s χ τ := by
    intro s
    rw [partialXi_apply, deriv_fun_congr (fun u ↦ hsplit u χ τ)]
    have hd := (hasDerivAt_xi hA_sm s χ τ).sub ((hasDerivAt_xi hB_sm s χ τ).const_mul σ)
    exact hd.deriv
  change partialXi (partialXi A) ξ χ τ - σ * partialXi (partialXi B) ξ χ τ =
    deriv (fun s ↦ partialXi (fun u w r ↦ hirotaSelfBilinear σ f u w r / (f u w r) ^ 2) s χ τ) ξ
  rw [deriv_fun_congr hxi1]
  have hd2 := (hasDerivAt_xi (isSmooth3_partialXi hA_sm) ξ χ τ).sub
    ((hasDerivAt_xi (isSmooth3_partialXi hB_sm) ξ χ τ).const_mul σ)
  exact hd2.deriv.symm

/-! ### Ma's Rational Quadratic Lump Solitons for KP-I -/

/-- Free real parameters `(d₁, d₂, d₄, d₅, d₆, d₈)` generating a non-degenerate quadratic lump
soliton of the KP-I equation (`σ = 1`) via the determinant condition `d₁ d₆ - d₂ d₅ ≠ 0`. -/
@[ext]
structure LumpParams where
  /-- First longitudinal wave parameter `d₁`. -/
  d₁ : ℝ
  /-- First transverse wave parameter `d₂`. -/
  d₂ : ℝ
  /-- First phase shift `d₄`. -/
  d₄ : ℝ
  /-- Second longitudinal wave parameter `d₅`. -/
  d₅ : ℝ
  /-- Second transverse wave parameter `d₆`. -/
  d₆ : ℝ
  /-- Second phase shift `d₈`. -/
  d₈ : ℝ
  /-- Non-degeneracy determinant condition `Δ = d₁ d₆ - d₂ d₅ ≠ 0`. -/
  detNonzero : d₁ * d₆ - d₂ * d₅ ≠ 0

namespace LumpParams

/-- Determinant `Δ = d₁ d₆ - d₂ d₅`. -/
def det (p : LumpParams) : ℝ := p.d₁ * p.d₆ - p.d₂ * p.d₅

theorem det_ne_zero (p : LumpParams) : p.det ≠ 0 := p.detNonzero

/-- Sum of squares `d₁² + d₅²`, strictly positive whenever `Δ ≠ 0`. -/
def normSq (p : LumpParams) : ℝ := p.d₁ ^ 2 + p.d₅ ^ 2

theorem normSq_pos (p : LumpParams) : 0 < p.normSq := by
  have hne : p.d₁ ≠ 0 ∨ p.d₅ ≠ 0 := by
    by_contra h
    push Not at h
    apply p.detNonzero
    simp [h.1, h.2]
  rcases hne with h1 | h5
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h5)

theorem normSq_ne_zero (p : LumpParams) : p.normSq ≠ 0 := p.normSq_pos.ne'

/-- Derived velocity parameter `d₃ = (d₁ d₂² - d₁ d₆² + 2 d₂ d₅ d₆) / (d₁² + d₅²)`. -/
noncomputable def d₃ (p : LumpParams) : ℝ :=
  (p.d₁ * p.d₂ ^ 2 - p.d₁ * p.d₆ ^ 2 + 2 * p.d₂ * p.d₅ * p.d₆) / p.normSq

/-- Derived velocity parameter `d₇ = (2 d₁ d₂ d₆ - d₂² d₅ + d₅ d₆²) / (d₁² + d₅²)`. -/
noncomputable def d₇ (p : LumpParams) : ℝ :=
  (2 * p.d₁ * p.d₂ * p.d₆ - p.d₂ ^ 2 * p.d₅ + p.d₅ * p.d₆ ^ 2) / p.normSq

/-- Derived strictly positive offset `d₉ = 3 (d₁² + d₅²)³ / (d₁ d₆ - d₂ d₅)²`. -/
noncomputable def d₉ (p : LumpParams) : ℝ :=
  3 * p.normSq ^ 3 / p.det ^ 2

theorem d₉_pos (p : LumpParams) : 0 < p.d₉ :=
  div_pos (mul_pos (by norm_num) (pow_pos p.normSq_pos 3)) (sq_pos_of_ne_zero p.det_ne_zero)

end LumpParams

/-- First linear phase coordinate `g(ξ, χ, τ) = d₁ ξ + d₂ χ + d₃ τ + d₄`. -/
noncomputable def lumpG (p : LumpParams) (ξ χ τ : ℝ) : ℝ :=
  p.d₁ * ξ + p.d₂ * χ + p.d₃ * τ + p.d₄

/-- Second linear phase coordinate `h(ξ, χ, τ) = d₅ ξ + d₆ χ + d₇ τ + d₈`. -/
noncomputable def lumpH (p : LumpParams) (ξ χ τ : ℝ) : ℝ :=
  p.d₅ * ξ + p.d₆ * χ + p.d₇ * τ + p.d₈

/-- Quadratic Hirota tau-function `f(ξ, χ, τ) = g(ξ, χ, τ)² + h(ξ, χ, τ)² + d₉`. -/
noncomputable def lumpTau (p : LumpParams) (ξ χ τ : ℝ) : ℝ :=
  (lumpG p ξ χ τ) ^ 2 + (lumpH p ξ χ τ) ^ 2 + p.d₉

/-- Rational lump soliton solution `φ(ξ, χ, τ) = (4 (d₁² + d₅²) f - 8 (d₁ g + d₅ h)²) / f²`
of the standard KP-I equation (`σ = 1`). -/
noncomputable def lumpSolution (p : LumpParams) (ξ χ τ : ℝ) : ℝ :=
  (4 * p.normSq * lumpTau p ξ χ τ -
    8 * (p.d₁ * lumpG p ξ χ τ + p.d₅ * lumpH p ξ χ τ) ^ 2) /
    (lumpTau p ξ χ τ) ^ 2

/-- Strict positivity `0 < lumpTau p ξ χ τ` everywhere on `ℝ³`. -/
theorem lumpTau_pos (p : LumpParams) (ξ χ τ : ℝ) : 0 < lumpTau p ξ χ τ := by
  unfold lumpTau
  linarith [sq_nonneg (lumpG p ξ χ τ), sq_nonneg (lumpH p ξ χ τ), p.d₉_pos]

/-- `lumpTau p` is globally smooth (`C^∞`) on `ℝ³`. -/
theorem contDiff_lumpTau (p : LumpParams) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ lumpTau p q.1 q.2.1 q.2.2) := by
  have hg : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ lumpG p q.1 q.2.1 q.2.2) :=
    (((contDiff_const.mul contDiff_fst).add
      (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).add
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).add contDiff_const
  have hh : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ lumpH p q.1 q.2.1 q.2.2) :=
    (((contDiff_const.mul contDiff_fst).add
      (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).add
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).add contDiff_const
  exact ((hg.pow 2).add (hh.pow 2)).add contDiff_const

/-- `lumpSolution p` is globally smooth (`C^∞`) everywhere on `ℝ³`. -/
theorem contDiff_lumpSolution (p : LumpParams) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ lumpSolution p q.1 q.2.1 q.2.2) := by
  have hg : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ lumpG p q.1 q.2.1 q.2.2) :=
    (((contDiff_const.mul contDiff_fst).add
      (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).add
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).add contDiff_const
  have hh : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ lumpH p q.1 q.2.1 q.2.2) :=
    (((contDiff_const.mul contDiff_fst).add
      (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).add
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).add contDiff_const
  have hnum : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦
      4 * p.normSq * lumpTau p q.1 q.2.1 q.2.2 -
      8 * (p.d₁ * lumpG p q.1 q.2.1 q.2.2 + p.d₅ * lumpH p q.1 q.2.1 q.2.2) ^ 2) :=
    (contDiff_const.mul (contDiff_lumpTau p)).sub
      (contDiff_const.mul (((contDiff_const.mul hg).add (contDiff_const.mul hh)).pow 2))
  exact hnum.div ((contDiff_lumpTau p).pow 2)
    (fun q ↦ pow_ne_zero 2 (lumpTau_pos p q.1 q.2.1 q.2.2).ne')

/-! ### Exact Partial Derivatives of `lumpTau` -/

private lemma hasDerivAt_lumpG_xi (p : LumpParams) (ξ χ τ : ℝ) :
    HasDerivAt (fun s ↦ lumpG p s χ τ) p.d₁ ξ := by
  simpa [lumpG] using
    ((((hasDerivAt_id ξ).const_mul p.d₁).add_const (p.d₂ * χ)).add_const
      (p.d₃ * τ)).add_const p.d₄

private lemma hasDerivAt_lumpH_xi (p : LumpParams) (ξ χ τ : ℝ) :
    HasDerivAt (fun s ↦ lumpH p s χ τ) p.d₅ ξ := by
  simpa [lumpH] using
    ((((hasDerivAt_id ξ).const_mul p.d₅).add_const (p.d₆ * χ)).add_const
      (p.d₇ * τ)).add_const p.d₈

private lemma partialXi_lumpTau (p : LumpParams) (ξ χ τ : ℝ) :
    partialXi (lumpTau p) ξ χ τ =
      2 * (p.d₁ * lumpG p ξ χ τ + p.d₅ * lumpH p ξ χ τ) := by
  have hg2 : HasDerivAt (fun s ↦ (lumpG p s χ τ) ^ 2) (2 * lumpG p ξ χ τ * p.d₁) ξ := by
    convert (hasDerivAt_lumpG_xi p ξ χ τ).pow 2 using 1
    ring
  have hh2 : HasDerivAt (fun s ↦ (lumpH p s χ τ) ^ 2) (2 * lumpH p ξ χ τ * p.d₅) ξ := by
    convert (hasDerivAt_lumpH_xi p ξ χ τ).pow 2 using 1
    ring
  have hf : HasDerivAt (fun s ↦ lumpTau p s χ τ)
      (2 * lumpG p ξ χ τ * p.d₁ + 2 * lumpH p ξ χ τ * p.d₅) ξ := by
    simpa [lumpTau] using (hg2.add hh2).add_const p.d₉
  rw [partialXi_apply, hf.deriv]
  ring

private lemma partialXi2_lumpTau (p : LumpParams) (ξ χ τ : ℝ) :
    partialXi (partialXi (lumpTau p)) ξ χ τ = 2 * p.normSq := by
  have hd : HasDerivAt (fun s ↦ 2 * (p.d₁ * lumpG p s χ τ + p.d₅ * lumpH p s χ τ))
      (2 * (p.d₁ * p.d₁ + p.d₅ * p.d₅)) ξ :=
    (((hasDerivAt_lumpG_xi p ξ χ τ).const_mul p.d₁).add
      ((hasDerivAt_lumpH_xi p ξ χ τ).const_mul p.d₅)).const_mul 2
  rw [partialXi_apply, deriv_fun_congr (fun s ↦ partialXi_lumpTau p s χ τ) ξ, hd.deriv]
  unfold LumpParams.normSq
  ring

private lemma partialXi3_lumpTau (p : LumpParams) (ξ χ τ : ℝ) :
    partialXi (partialXi (partialXi (lumpTau p))) ξ χ τ = 0 := by
  rw [partialXi_apply, deriv_fun_congr (fun s ↦ partialXi2_lumpTau p s χ τ) ξ, deriv_const]

private lemma partialXi4_lumpTau (p : LumpParams) (ξ χ τ : ℝ) :
    partialXi (partialXi (partialXi (partialXi (lumpTau p)))) ξ χ τ = 0 := by
  rw [partialXi_apply, deriv_fun_congr (fun s ↦ partialXi3_lumpTau p s χ τ) ξ, deriv_const]

private lemma partialChi_lumpTau (p : LumpParams) (ξ χ τ : ℝ) :
    partialChi (lumpTau p) ξ χ τ =
      2 * (p.d₂ * lumpG p ξ χ τ + p.d₆ * lumpH p ξ χ τ) := by
  have hg : HasDerivAt (fun y ↦ lumpG p ξ y τ) p.d₂ χ := by
    have h0 : HasDerivAt (fun y ↦ p.d₁ * ξ + p.d₂ * y + p.d₃ * τ + p.d₄)
        (0 + p.d₂ * 1 + 0 + 0) χ :=
      (((hasDerivAt_const χ (p.d₁ * ξ)).add ((hasDerivAt_id χ).const_mul p.d₂)).add
        (hasDerivAt_const χ (p.d₃ * τ))).add (hasDerivAt_const χ p.d₄)
    simpa [lumpG] using h0
  have hh : HasDerivAt (fun y ↦ lumpH p ξ y τ) p.d₆ χ := by
    have h0 : HasDerivAt (fun y ↦ p.d₅ * ξ + p.d₆ * y + p.d₇ * τ + p.d₈)
        (0 + p.d₆ * 1 + 0 + 0) χ :=
      (((hasDerivAt_const χ (p.d₅ * ξ)).add ((hasDerivAt_id χ).const_mul p.d₆)).add
        (hasDerivAt_const χ (p.d₇ * τ))).add (hasDerivAt_const χ p.d₈)
    simpa [lumpH] using h0
  have hg2 : HasDerivAt (fun y ↦ (lumpG p ξ y τ) ^ 2) (2 * lumpG p ξ χ τ * p.d₂) χ := by
    convert hg.pow 2 using 1
    ring
  have hh2 : HasDerivAt (fun y ↦ (lumpH p ξ y τ) ^ 2) (2 * lumpH p ξ χ τ * p.d₆) χ := by
    convert hh.pow 2 using 1
    ring
  have hf : HasDerivAt (fun y ↦ lumpTau p ξ y τ)
      (2 * lumpG p ξ χ τ * p.d₂ + 2 * lumpH p ξ χ τ * p.d₆) χ := by
    simpa [lumpTau] using (hg2.add hh2).add_const p.d₉
  rw [partialChi_apply, hf.deriv]
  ring

private lemma partialChi2_lumpTau (p : LumpParams) (ξ χ τ : ℝ) :
    partialChi (partialChi (lumpTau p)) ξ χ τ = 2 * (p.d₂ ^ 2 + p.d₆ ^ 2) := by
  have hg : HasDerivAt (fun y ↦ lumpG p ξ y τ) p.d₂ χ := by
    have h0 : HasDerivAt (fun y ↦ p.d₁ * ξ + p.d₂ * y + p.d₃ * τ + p.d₄)
        (0 + p.d₂ * 1 + 0 + 0) χ :=
      (((hasDerivAt_const χ (p.d₁ * ξ)).add ((hasDerivAt_id χ).const_mul p.d₂)).add
        (hasDerivAt_const χ (p.d₃ * τ))).add (hasDerivAt_const χ p.d₄)
    simpa [lumpG] using h0
  have hh : HasDerivAt (fun y ↦ lumpH p ξ y τ) p.d₆ χ := by
    have h0 : HasDerivAt (fun y ↦ p.d₅ * ξ + p.d₆ * y + p.d₇ * τ + p.d₈)
        (0 + p.d₆ * 1 + 0 + 0) χ :=
      (((hasDerivAt_const χ (p.d₅ * ξ)).add ((hasDerivAt_id χ).const_mul p.d₆)).add
        (hasDerivAt_const χ (p.d₇ * τ))).add (hasDerivAt_const χ p.d₈)
    simpa [lumpH] using h0
  have hd : HasDerivAt (fun y ↦ 2 * (p.d₂ * lumpG p ξ y τ + p.d₆ * lumpH p ξ y τ))
      (2 * (p.d₂ * p.d₂ + p.d₆ * p.d₆)) χ :=
    ((hg.const_mul p.d₂).add (hh.const_mul p.d₆)).const_mul 2
  rw [partialChi_apply, deriv_fun_congr (fun y ↦ partialChi_lumpTau p ξ y τ) χ, hd.deriv]
  ring

private lemma partialTau_lumpTau (p : LumpParams) (ξ χ τ : ℝ) :
    partialTau (lumpTau p) ξ χ τ =
      2 * (p.d₃ * lumpG p ξ χ τ + p.d₇ * lumpH p ξ χ τ) := by
  have hg : HasDerivAt (fun t ↦ lumpG p ξ χ t) p.d₃ τ := by
    have h0 : HasDerivAt (fun t ↦ p.d₁ * ξ + p.d₂ * χ + p.d₃ * t + p.d₄)
        (0 + 0 + p.d₃ * 1 + 0) τ :=
      (((hasDerivAt_const τ (p.d₁ * ξ)).add (hasDerivAt_const τ (p.d₂ * χ))).add
        ((hasDerivAt_id τ).const_mul p.d₃)).add (hasDerivAt_const τ p.d₄)
    simpa [lumpG] using h0
  have hh : HasDerivAt (fun t ↦ lumpH p ξ χ t) p.d₇ τ := by
    have h0 : HasDerivAt (fun t ↦ p.d₅ * ξ + p.d₆ * χ + p.d₇ * t + p.d₈)
        (0 + 0 + p.d₇ * 1 + 0) τ :=
      (((hasDerivAt_const τ (p.d₅ * ξ)).add (hasDerivAt_const τ (p.d₆ * χ))).add
        ((hasDerivAt_id τ).const_mul p.d₇)).add (hasDerivAt_const τ p.d₈)
    simpa [lumpH] using h0
  have hg2 : HasDerivAt (fun t ↦ (lumpG p ξ χ t) ^ 2) (2 * lumpG p ξ χ τ * p.d₃) τ := by
    convert hg.pow 2 using 1
    ring
  have hh2 : HasDerivAt (fun t ↦ (lumpH p ξ χ t) ^ 2) (2 * lumpH p ξ χ τ * p.d₇) τ := by
    convert hh.pow 2 using 1
    ring
  have hf : HasDerivAt (fun t ↦ lumpTau p ξ χ t)
      (2 * lumpG p ξ χ τ * p.d₃ + 2 * lumpH p ξ χ τ * p.d₇) τ := by
    simpa [lumpTau] using (hg2.add hh2).add_const p.d₉
  rw [partialTau_apply, hf.deriv]
  ring

private lemma partialXi_partialTau_lumpTau (p : LumpParams) (ξ χ τ : ℝ) :
    partialXi (partialTau (lumpTau p)) ξ χ τ = 2 * (p.d₁ * p.d₃ + p.d₅ * p.d₇) := by
  have hd : HasDerivAt (fun s ↦ 2 * (p.d₃ * lumpG p s χ τ + p.d₇ * lumpH p s χ τ))
      (2 * (p.d₃ * p.d₁ + p.d₇ * p.d₅)) ξ :=
    (((hasDerivAt_lumpG_xi p ξ χ τ).const_mul p.d₃).add
      ((hasDerivAt_lumpH_xi p ξ χ τ).const_mul p.d₇)).const_mul 2
  rw [partialXi_apply, deriv_fun_congr (fun s ↦ partialTau_lumpTau p s χ τ) ξ, hd.deriv]
  ring

/-- `coleHopfPotential (lumpTau p)` coincides everywhere with `lumpSolution p`. -/
theorem coleHopfPotential_lumpTau (p : LumpParams) (ξ χ τ : ℝ) :
    coleHopfPotential (lumpTau p) ξ χ τ = lumpSolution p ξ χ τ := by
  rw [coleHopfPotential_apply, partialXi2_lumpTau, partialXi_lumpTau, lumpSolution]
  ring

/-- `lumpTau p` satisfies the KP-I Hirota self-bilinear equation
`(D_ξ D_τ + D_ξ⁴ - D_χ²)(f · f) = 0` identically on `ℝ³`. -/
theorem hirotaSelfBilinear_lumpTau (p : LumpParams) (ξ χ τ : ℝ) :
    hirotaSelfBilinear 1 (lumpTau p) ξ χ τ = 0 := by
  rw [hirotaSelfBilinear, partialXi_partialTau_lumpTau, partialXi_lumpTau, partialTau_lumpTau,
    partialXi4_lumpTau, partialXi3_lumpTau, partialXi2_lumpTau, partialChi2_lumpTau,
    partialChi_lumpTau, lumpTau]
  have hns : p.normSq ≠ 0 := p.normSq_ne_zero
  have hdet : p.det ≠ 0 := p.det_ne_zero
  unfold LumpParams.d₃ LumpParams.d₇ LumpParams.d₉ LumpParams.normSq LumpParams.det at *
  field_simp
  ring

/-- Main lump soliton theorem: for every `p : LumpParams`, `lumpSolution p` is an exact smooth
classical solution of the KP-I equation (`kpResidual 1 (lumpSolution p) ξ χ τ = 0`). -/
theorem kpResidual_lumpSolution (p : LumpParams) (ξ χ τ : ℝ) :
    kpResidual 1 (lumpSolution p) ξ χ τ = 0 := by
  have hcongr : kpResidual 1 (lumpSolution p) ξ χ τ =
      kpResidual 1 (coleHopfPotential (lumpTau p)) ξ χ τ := by
    simp only [kpResidual_apply, partialXi_apply, partialChi_apply, partialTau_apply]
    have hc : ∀ s y t : ℝ, lumpSolution p s y t = coleHopfPotential (lumpTau p) s y t :=
      fun s y t ↦ (coleHopfPotential_lumpTau p s y t).symm
    simp_rw [hc]
  rw [hcongr, kpResidual_coleHopfPotential 1 (contDiff_lumpTau p) (lumpTau_pos p) ξ χ τ]
  have hz : ∀ s y t : ℝ, hirotaSelfBilinear 1 (lumpTau p) s y t / (lumpTau p s y t) ^ 2 = 0 := by
    intro s y t
    rw [hirotaSelfBilinear_lumpTau, zero_div]
  rw [partialXi_apply, deriv_fun_congr (fun s ↦ by
    rw [partialXi_apply, deriv_fun_congr (fun u ↦ hz u χ τ) s, deriv_const]) ξ, deriv_const]

/-- Exact value of `lumpSolution p` at its moving center `g(ξ, χ, τ) = 0, h(ξ, χ, τ) = 0`. -/
theorem lumpSolution_center (p : LumpParams) {ξ χ τ : ℝ}
    (hg : lumpG p ξ χ τ = 0) (hh : lumpH p ξ χ τ = 0) :
    lumpSolution p ξ χ τ = 4 * p.det ^ 2 / (3 * p.normSq ^ 2) := by
  have hf : lumpTau p ξ χ τ = p.d₉ := by
    simp [lumpTau, hg, hh]
  rw [lumpSolution, hf, hg, hh]
  have hns : p.normSq ≠ 0 := p.normSq_ne_zero
  have hdet : p.det ≠ 0 := p.det_ne_zero
  unfold LumpParams.d₉
  field_simp
  ring

/-- Spatial localization in all planar directions: for every fixed time `τ`, `lumpSolution p ξ χ τ`
vanishes as `ξ² + χ² → ∞` (specifically `‖(ξ, χ)‖ → ∞`). -/
theorem tendsto_lumpSolution_zero (p : LumpParams) (τ : ℝ) :
    Filter.Tendsto (fun q : ℝ × ℝ ↦ lumpSolution p q.1 q.2 τ)
      (Filter.cocompact (ℝ × ℝ)) (nhds 0) := by
  have hbound : ∀ ξ χ : ℝ, |lumpSolution p ξ χ τ| ≤ 4 * p.normSq / lumpTau p ξ χ τ := by
    intro ξ χ
    have hf : 0 < lumpTau p ξ χ τ := lumpTau_pos p ξ χ τ
    have hcs : (p.d₁ * lumpG p ξ χ τ + p.d₅ * lumpH p ξ χ τ) ^ 2 ≤
        p.normSq * ((lumpG p ξ χ τ) ^ 2 + (lumpH p ξ χ τ) ^ 2) := by
      unfold LumpParams.normSq
      nlinarith [sq_nonneg (p.d₁ * lumpH p ξ χ τ - p.d₅ * lumpG p ξ χ τ)]
    have hle_f : (lumpG p ξ χ τ) ^ 2 + (lumpH p ξ χ τ) ^ 2 ≤ lumpTau p ξ χ τ := by
      unfold lumpTau
      linarith [p.d₉_pos]
    have hnum_upper :
        4 * p.normSq * lumpTau p ξ χ τ -
          8 * (p.d₁ * lumpG p ξ χ τ + p.d₅ * lumpH p ξ χ τ) ^ 2 ≤
        4 * p.normSq * lumpTau p ξ χ τ := by
      linarith [sq_nonneg (p.d₁ * lumpG p ξ χ τ + p.d₅ * lumpH p ξ χ τ)]
    have hnum_lower :
        -(4 * p.normSq * lumpTau p ξ χ τ) ≤
        4 * p.normSq * lumpTau p ξ χ τ -
          8 * (p.d₁ * lumpG p ξ χ τ + p.d₅ * lumpH p ξ χ τ) ^ 2 := by
      have h1 : (p.d₁ * lumpG p ξ χ τ + p.d₅ * lumpH p ξ χ τ) ^ 2 ≤ p.normSq * lumpTau p ξ χ τ :=
        hcs.trans (mul_le_mul_of_nonneg_left hle_f p.normSq_pos.le)
      linarith
    have habs :
        |4 * p.normSq * lumpTau p ξ χ τ -
          8 * (p.d₁ * lumpG p ξ χ τ + p.d₅ * lumpH p ξ χ τ) ^ 2| ≤
        4 * p.normSq * lumpTau p ξ χ τ :=
      abs_le.mpr ⟨hnum_lower, hnum_upper⟩
    rw [lumpSolution, abs_div, abs_of_pos (sq_pos_of_pos hf),
      div_le_div_iff₀ (sq_pos_of_pos hf) hf]
    nlinarith [hf]
  have hcoerc : Filter.Tendsto (fun q : ℝ × ℝ ↦ lumpTau p q.1 q.2 τ)
      (Filter.cocompact (ℝ × ℝ)) Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    let c₀ : ℝ := max 0 M
    let K : ℝ := (|p.d₁| + |p.d₂| + |p.d₅| + |p.d₆|) / |p.det|
    have hdet_pos : 0 < |p.det| := abs_pos.mpr p.det_ne_zero
    let R : ℝ := K * (Real.sqrt c₀ + |p.d₃ * τ + p.d₄| + |p.d₇ * τ + p.d₈|) + 1
    rw [Filter.hasBasis_cocompact.eventually_iff]
    refine ⟨Metric.closedBall (0 : ℝ × ℝ) R, isCompact_closedBall _ _, fun q hq ↦ ?_⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hq
    push Not at hq
    let g₀ : ℝ := lumpG p q.1 q.2 τ
    let h₀ : ℝ := lumpH p q.1 q.2 τ
    have hlin1 : p.d₁ * q.1 + p.d₂ * q.2 = g₀ - (p.d₃ * τ + p.d₄) := by
      simp [g₀, lumpG]
    have hlin2 : p.d₅ * q.1 + p.d₆ * q.2 = h₀ - (p.d₇ * τ + p.d₈) := by
      simp [h₀, lumpH]
    have hsolve1 : p.det * q.1 =
        p.d₆ * (g₀ - (p.d₃ * τ + p.d₄)) - p.d₂ * (h₀ - (p.d₇ * τ + p.d₈)) := by
      rw [← hlin1, ← hlin2]
      unfold LumpParams.det
      ring
    have hsolve2 : p.det * q.2 =
        p.d₁ * (h₀ - (p.d₇ * τ + p.d₈)) - p.d₅ * (g₀ - (p.d₃ * τ + p.d₄)) := by
      rw [← hlin1, ← hlin2]
      unfold LumpParams.det
      ring
    by_cases hgh : c₀ ≤ g₀ ^ 2 + h₀ ^ 2
    · unfold lumpTau
      linarith [le_max_right 0 M, p.d₉_pos]
    · push Not at hgh
      have hg_abs : |g₀| ≤ Real.sqrt c₀ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg h₀])
      have hh_abs : |h₀| ≤ Real.sqrt c₀ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg g₀])
      have hA_bound : |g₀ - (p.d₃ * τ + p.d₄)| ≤ Real.sqrt c₀ + |p.d₃ * τ + p.d₄| := by
        linarith [abs_sub g₀ (p.d₃ * τ + p.d₄)]
      have hB_bound : |h₀ - (p.d₇ * τ + p.d₈)| ≤ Real.sqrt c₀ + |p.d₇ * τ + p.d₈| := by
        linarith [abs_sub h₀ (p.d₇ * τ + p.d₈)]
      have hq1_bound : |q.1| ≤ R := by
        have h1 : |p.det| * |q.1| ≤
            (|p.d₁| + |p.d₂| + |p.d₅| + |p.d₆|) *
              (Real.sqrt c₀ + |p.d₃ * τ + p.d₄| + |p.d₇ * τ + p.d₈|) := by
          calc |p.det| * |q.1|
              = |p.det * q.1| := (abs_mul _ _).symm
            _ = |p.d₆ * (g₀ - (p.d₃ * τ + p.d₄)) - p.d₂ * (h₀ - (p.d₇ * τ + p.d₈))| := by
                rw [hsolve1]
            _ ≤ |p.d₆| * |g₀ - (p.d₃ * τ + p.d₄)| + |p.d₂| * |h₀ - (p.d₇ * τ + p.d₈)| := by
                simpa [abs_mul] using
                  abs_sub (p.d₆ * (g₀ - (p.d₃ * τ + p.d₄))) (p.d₂ * (h₀ - (p.d₇ * τ + p.d₈)))
            _ ≤ (|p.d₁| + |p.d₂| + |p.d₅| + |p.d₆|) *
                  (Real.sqrt c₀ + |p.d₃ * τ + p.d₄| + |p.d₇ * τ + p.d₈|) := by
                nlinarith [abs_nonneg p.d₁, abs_nonneg p.d₂, abs_nonneg p.d₅, abs_nonneg p.d₆,
                  Real.sqrt_nonneg c₀, abs_nonneg (p.d₃ * τ + p.d₄), abs_nonneg (p.d₇ * τ + p.d₈)]
        have h2 : |q.1| ≤ K * (Real.sqrt c₀ + |p.d₃ * τ + p.d₄| + |p.d₇ * τ + p.d₈|) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hdet_pos]
          linarith [mul_comm |p.det| |q.1|]
        linarith
      have hq2_bound : |q.2| ≤ R := by
        have h1 : |p.det| * |q.2| ≤
            (|p.d₁| + |p.d₂| + |p.d₅| + |p.d₆|) *
              (Real.sqrt c₀ + |p.d₃ * τ + p.d₄| + |p.d₇ * τ + p.d₈|) := by
          calc |p.det| * |q.2|
              = |p.det * q.2| := (abs_mul _ _).symm
            _ = |p.d₁ * (h₀ - (p.d₇ * τ + p.d₈)) - p.d₅ * (g₀ - (p.d₃ * τ + p.d₄))| := by
                rw [hsolve2]
            _ ≤ |p.d₁| * |h₀ - (p.d₇ * τ + p.d₈)| + |p.d₅| * |g₀ - (p.d₃ * τ + p.d₄)| := by
                simpa [abs_mul] using
                  abs_sub (p.d₁ * (h₀ - (p.d₇ * τ + p.d₈))) (p.d₅ * (g₀ - (p.d₃ * τ + p.d₄)))
            _ ≤ (|p.d₁| + |p.d₂| + |p.d₅| + |p.d₆|) *
                  (Real.sqrt c₀ + |p.d₃ * τ + p.d₄| + |p.d₇ * τ + p.d₈|) := by
                nlinarith [abs_nonneg p.d₁, abs_nonneg p.d₂, abs_nonneg p.d₅, abs_nonneg p.d₆,
                  Real.sqrt_nonneg c₀, abs_nonneg (p.d₃ * τ + p.d₄), abs_nonneg (p.d₇ * τ + p.d₈)]
        have h2 : |q.2| ≤ K * (Real.sqrt c₀ + |p.d₃ * τ + p.d₄| + |p.d₇ * τ + p.d₈|) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hdet_pos]
          linarith [mul_comm |p.det| |q.2|]
        linarith
      exfalso
      rcases lt_or_ge R ‖q.1‖ with hlt1 | hle1
      · exact not_lt_of_ge hq1_bound (by simpa [Real.norm_eq_abs] using hlt1)
      · exact not_lt_of_ge hq2_bound (by simpa [Real.norm_eq_abs] using hq hle1)
  have hdiv : Filter.Tendsto (fun q : ℝ × ℝ ↦ (4 * p.normSq) / lumpTau p q.1 q.2 τ)
      (Filter.cocompact (ℝ × ℝ)) (nhds 0) :=
    tendsto_const_nhds.div_atTop hcoerc
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hdiv
  simpa [Real.norm_eq_abs] using hbound q.1 q.2

end KadomtsevPetviashvili
