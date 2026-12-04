/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.ChoquetCapacity
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.Truncation

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Capacity Decompositions and Renormalized $p$-Laplace Solutions

Relative Sobolev $p$-capacity diffuse and concentrated measures (`IsPCapDiffuseOn`,
`IsPCapConcentratedOn`), distributional divergence representations (`HasDivergenceRepOn`),
nonnegative and signed capacity decompositions (`IsCapacityDecomp`, `IsSignedCapacityDecomp`)
with uniqueness of diffuse and singular restrictions, narrow convergence (`TendstoNarrowOn`),
weak Dirichlet gradients (`HasWeakDirichletGrad`), and Dal Maso–Murat–Orsina–Prignet signed and
nonnegative renormalized $p$-Laplace solutions (`IsSignedRenormalizedPLaplaceSol`,
`IsRenormalizedPLaplaceSol`) with quasi-everywhere invariance and decomposition independence.

## Main declarations

* `TauCeti.PDE.IsPCapDiffuseOn`, `TauCeti.PDE.isPCapDiffuseOn_iff`,
  `TauCeti.PDE.isPCapDiffuseOn_zero`, `TauCeti.PDE.isPCapDiffuseOn_add`,
  `TauCeti.PDE.isPCapDiffuseOn_withDensity`, `TauCeti.PDE.isPCapDiffuseOn_restrict`,
  `TauCeti.PDE.isPCapDiffuseOn_volume_of_isBounded`.
* `TauCeti.PDE.IsPCapConcentratedOn`, `TauCeti.PDE.isPCapConcentratedOn_iff`,
  `TauCeti.PDE.isPCapConcentratedOn_zero`, `TauCeti.PDE.isPCapConcentratedOn_add`,
  `TauCeti.PDE.isPCapConcentratedOn_sum`, `TauCeti.PDE.not_isPCapConcentratedOn_volume_ball`.
* `TauCeti.PDE.HasDivergenceRepOn`, `TauCeti.PDE.hasDivergenceRepOn_iff`,
  `TauCeti.PDE.IsCapacityDecomp`, `TauCeti.PDE.isCapacityDecomp_iff`,
  `TauCeti.PDE.IsCapacityDecomp.μ0_restrict_eq`, `TauCeti.PDE.IsCapacityDecomp.μs_restrict_eq`,
  `TauCeti.PDE.isCapacityDecomp_zero`, `TauCeti.PDE.IsCapacityDecomp.addDensity`,
  `TauCeti.PDE.IsSignedCapacityDecomp`, `TauCeti.PDE.isSignedCapacityDecomp_iff`,
  `TauCeti.PDE.IsCapacityDecomp.toSigned`.
* `TauCeti.PDE.TendstoNarrowOn`, `TauCeti.PDE.tendstoNarrowOn_iff`,
  `TauCeti.PDE.tendstoNarrowOn_const`, `TauCeti.PDE.HasWeakDirichletGrad`,
  `TauCeti.PDE.hasWeakDirichletGrad_iff`, `TauCeti.PDE.hasWeakDirichletGrad_zero`,
  `TauCeti.PDE.not_hasWeakDirichletGrad_const_one`.
* `TauCeti.PDE.IsSignedRenormalizedPLaplaceSol`, `TauCeti.PDE.IsRenormalizedPLaplaceSol`,
  `TauCeti.PDE.isRenormalizedPLaplaceSol_iff`,
  `TauCeti.PDE.isRenormalizedPLaplaceSol_congr_restrict`,
  `TauCeti.PDE.isSignedRenormalizedPLaplaceSol_congr_qe`,
  `TauCeti.PDE.isRenormalizedPLaplaceSol_congr_qe`,
  `TauCeti.PDE.isSignedRenormalizedPLaplaceSol_of_decomp`,
  `TauCeti.PDE.isRenormalizedPLaplaceSol_zero`,
  `TauCeti.PDE.not_isRenormalizedPLaplaceSol_const_one`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### Capacity-Diffuse Measures, Decompositions, and Renormalized $p$-Laplace Solutions -/

section CapacityDecomp

variable {N : ℕ}

/-- A Borel measure $\mu$ is $p$-capacity diffuse on $\Omega$ if it vanishes on every measurable
$E \subseteq \Omega$ with zero Choquet outer relative Sobolev $p$-capacity in
`Opens.interior Ω`. -/
def IsPCapDiffuseOn (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ E : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet E → E ⊆ Ω →
    MeasureTheory.relSobolevOuterCapacity volume p E (Opens.interior Ω) = 0 → μ E = 0

/-- A Borel measure $\mu$ is $p$-capacity concentrated on $\Omega$ if it is supported inside a
measurable subset $E \subseteq \Omega$ of zero Choquet outer relative Sobolev $p$-capacity. -/
def IsPCapConcentratedOn (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∃ E : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet E ∧ E ⊆ Ω ∧
    MeasureTheory.relSobolevOuterCapacity volume p E (Opens.interior Ω) = 0 ∧ μ (Ω \ E) = 0

/-- Distributional divergence representation $\mu_0 = f - \mathrm{div}\,g$ on $\Omega$ with
$f \in L^1(\Omega)$ and $g \in L^{p/(p-1)}(\Omega; \mathbb{R}^N)$. -/
def HasDivergenceRepOn (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : Prop :=
  IntegrableOn f Ω volume ∧ MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ∧
  ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, φ x ∂μ₀ = (∫ x in Ω, f x * φ x ∂volume) + ∫ x in Ω, (fderiv ℝ φ x) (g x) ∂volume

/-- Nonnegative capacity decomposition $\mu|_\Omega = \mu_0|_\Omega + \mu_s|_\Omega$ with finite
diffuse $\mu_0 = f - \mathrm{div}\,g$ and finite $p$-capacity concentrated $\mu_s$. -/
def IsCapacityDecomp (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : Prop :=
  μ.restrict Ω = μ₀.restrict Ω + μs.restrict Ω ∧ IsFiniteMeasure (μ₀.restrict Ω) ∧
  IsFiniteMeasure (μs.restrict Ω) ∧ IsPCapDiffuseOn p Ω μ₀ ∧ HasDivergenceRepOn p Ω μ₀ f g ∧
  IsPCapConcentratedOn p Ω μs

/-- Signed capacity decomposition $\mu = (\mu_0^+ - \mu_0^-) + (\mu_s^+ - \mu_s^-)$ on $\Omega$
with $\mu_0^+ - \mu_0^- = f - \mathrm{div}\,g$ and mutually singular $\mu_s^\pm$. -/
def IsSignedCapacityDecomp (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : Prop :=
  IsFiniteMeasure (μ₀Pos.restrict Ω) ∧ IsFiniteMeasure (μ₀Neg.restrict Ω) ∧
  IsFiniteMeasure (μsPos.restrict Ω) ∧ IsFiniteMeasure (μsNeg.restrict Ω) ∧
  IsPCapDiffuseOn p Ω μ₀Pos ∧ IsPCapDiffuseOn p Ω μ₀Neg ∧
  IsPCapConcentratedOn p Ω μsPos ∧ IsPCapConcentratedOn p Ω μsNeg ∧
  Measure.MutuallySingular (μsPos.restrict Ω) (μsNeg.restrict Ω) ∧
  IntegrableOn f Ω volume ∧ MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ∧
  ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, φ x ∂μ₀Pos) - (∫ x in Ω, φ x ∂μ₀Neg) =
      (∫ x in Ω, f x * φ x ∂volume) + ∫ x in Ω, (fderiv ℝ φ x) (g x) ∂volume

/-- Narrow convergence of Borel measures on $\Omega$ against bounded continuous functions. -/
def TendstoNarrowOn {ι : Type*} (Ω : Set (EuclideanSpace ℝ (Fin N))) (l : Filter ι)
    (μSeq : ι → Measure (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Continuous ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
    Tendsto (fun i ↦ ∫ x in Ω, ψ x ∂(μSeq i)) l (𝓝 (∫ x in Ω, ψ x ∂μ))

/-- Canonical $W_0^{1,p}(\Omega)$ cap-quasi-continuous representative characterization. -/
def HasWeakDirichletGrad (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (w : EuclideanSpace ℝ (Fin N) → ℝ)
    (gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : Prop :=
  (∀ x ∈ Ωᶜ, w x = 0) ∧ MemLp w (ENNReal.ofReal p) (volume.restrict Ω) ∧
  MemLp gw (ENNReal.ofReal p) (volume.restrict Ω) ∧
  (∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    ∀ v : EuclideanSpace ℝ (Fin N),
      ∫ x, w x * (fderiv ℝ ψ x) v ∂volume = -∫ x, ⟪gw x, v⟫_ℝ * ψ x ∂volume) ∧
  ∃ φSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ,
    (∀ j, ContDiff ℝ 1 (φSeq j) ∧ HasCompactSupport (φSeq j) ∧ tsupport (φSeq j) ⊆ Ω) ∧
    Tendsto (fun j ↦ eLpNorm (fun x ↦ φSeq j x - w x) (ENNReal.ofReal p) (volume.restrict Ω))
      atTop (𝓝 0) ∧
    Tendsto (fun j ↦ eLpNorm (fun x ↦ gradient (φSeq j) x - gw x) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0) ∧
    ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), IsFiniteMeasure (ν.restrict Ω) →
      IsPCapDiffuseOn p Ω ν → ∀ᵐ x ∂(ν.restrict Ω), Tendsto (fun j ↦ φSeq j x) atTop (𝓝 (w x))

/-- Dal Maso–Murat–Orsina–Prignet signed renormalized solution of
$-\Delta_p u = (\mu_0^+ - \mu_0^-) + (\mu_s^+ - \mu_s^-)$ in $\Omega$ with $u = 0$ on
$\partial\Omega$. -/
@[expose] def IsSignedRenormalizedPLaplaceSol (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → EReal) : Prop :=
  Measurable u ∧ IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g ∧
  (∀ x ∈ Ωᶜ, u x = 0) ∧ (∀ᵐ x ∂(volume.restrict Ω), u x ≠ ⊥ ∧ u x ≠ ⊤) ∧
  ∃ (gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (lamPos lamNeg : ℝ → Measure (EuclideanSpace ℝ (Fin N))),
    AEStronglyMeasurable gradU (volume.restrict Ω) ∧
    (∀ k : ℝ, 0 < k →
      HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k (u x)) (gradTrunc k) ∧
      gradTrunc k =ᵐ[volume.restrict Ω]
        fun x ↦ if ((-k : ℝ) : EReal) ≤ u x ∧ u x ≤ (k : EReal) then gradU x else 0) ∧
    (∀ r : ℝ, 1 < r → r < (N : ℝ) / ((N : ℝ) - 1) →
      MemLp (fun x ↦ pLaplaceVec p (gradU x)) (ENNReal.ofReal r) (volume.restrict Ω)) ∧
    (∀ k : ℝ, 0 < k →
      IsFiniteMeasure ((lamPos k).restrict Ω) ∧ IsFiniteMeasure ((lamNeg k).restrict Ω) ∧
      IsPCapDiffuseOn p Ω (lamPos k) ∧ IsPCapDiffuseOn p Ω (lamNeg k) ∧
      (lamPos k) {x | x ∈ Ω ∧ u x = (k : EReal)}ᶜ = 0 ∧
      (lamNeg k) {x | x ∈ Ω ∧ u x = ((-k : ℝ) : EReal)}ᶜ = 0) ∧
    TendstoNarrowOn Ω atTop lamPos μsPos ∧ TendstoNarrowOn Ω atTop lamNeg μsNeg ∧
    ∀ k : ℝ, 0 < k → ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasWeakDirichletGrad p Ω φ gradPhi → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
      (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)},
          ⟪pLaplaceVec p (gradU x), gradPhi x⟫_ℝ ∂volume) -
        (∫ x in Ω, φ x ∂(lamPos k)) + (∫ x in Ω, φ x ∂(lamNeg k)) =
      (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}, φ x ∂μ₀Pos) -
        (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}, φ x ∂μ₀Neg)

/-- Dal Maso–Murat–Orsina–Prignet renormalized solution of $-\Delta_p u = \mu$ in $\Omega$ with
$u = 0$ on $\partial\Omega$ for a nonnegative Borel measure $\mu$. -/
def IsRenormalizedPLaplaceSol (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N) → EReal) : Prop :=
  ∃ (μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
    IsCapacityDecomp p Ω μ μ₀ μs f g ∧ IsSignedRenormalizedPLaplaceSol p Ω μ₀ 0 μs 0 f g u

variable {p : ℝ} {Ω S : Set (EuclideanSpace ℝ (Fin N))}
  {μ μ₁ μ₂ μ₀ μs μ₀' μs' μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
  {f f' h w : EuclideanSpace ℝ (Fin N) → ℝ}
  {g g' gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {u u₁ u₂ : EuclideanSpace ℝ (Fin N) → EReal}

/-- Characterization of $p$-capacity diffuseness of a Borel measure on $\Omega$. -/
@[grind =] theorem isPCapDiffuseOn_iff : IsPCapDiffuseOn p Ω μ ↔
    ∀ E, MeasurableSet E → E ⊆ Ω →
      MeasureTheory.relSobolevOuterCapacity volume p E (Opens.interior Ω) = 0 → μ E = 0 := by rfl

/-- Characterization of $p$-capacity concentration of a Borel measure on $\Omega$. -/
@[grind =] theorem isPCapConcentratedOn_iff : IsPCapConcentratedOn p Ω μ ↔
    ∃ E, MeasurableSet E ∧ E ⊆ Ω ∧
      MeasureTheory.relSobolevOuterCapacity volume p E (Opens.interior Ω) = 0 ∧
      μ (Ω \ E) = 0 := by rfl

/-- Characterization of the distributional divergence representation
$\mu_0 = f - \mathrm{div}\,g$ on $\Omega$. -/
@[grind =] theorem hasDivergenceRepOn_iff : HasDivergenceRepOn p Ω μ₀ f g ↔
    IntegrableOn f Ω volume ∧ MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ∧
    ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, φ x ∂μ₀ = (∫ x in Ω, f x * φ x ∂volume) + ∫ x in Ω, (fderiv ℝ φ x) (g x) ∂volume :=
  by rfl

/-- Characterization of a nonnegative capacity decomposition on $\Omega$. -/
@[grind =] theorem isCapacityDecomp_iff : IsCapacityDecomp p Ω μ μ₀ μs f g ↔
    μ.restrict Ω = μ₀.restrict Ω + μs.restrict Ω ∧ IsFiniteMeasure (μ₀.restrict Ω) ∧
    IsFiniteMeasure (μs.restrict Ω) ∧ IsPCapDiffuseOn p Ω μ₀ ∧ HasDivergenceRepOn p Ω μ₀ f g ∧
    IsPCapConcentratedOn p Ω μs := by rfl

/-- Characterization of a signed capacity decomposition on $\Omega$. -/
@[grind =] theorem isSignedCapacityDecomp_iff :
    IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g ↔
      IsFiniteMeasure (μ₀Pos.restrict Ω) ∧ IsFiniteMeasure (μ₀Neg.restrict Ω) ∧
      IsFiniteMeasure (μsPos.restrict Ω) ∧ IsFiniteMeasure (μsNeg.restrict Ω) ∧
      IsPCapDiffuseOn p Ω μ₀Pos ∧ IsPCapDiffuseOn p Ω μ₀Neg ∧
      IsPCapConcentratedOn p Ω μsPos ∧ IsPCapConcentratedOn p Ω μsNeg ∧
      Measure.MutuallySingular (μsPos.restrict Ω) (μsNeg.restrict Ω) ∧
      IntegrableOn f Ω volume ∧ MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ∧
      ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ x in Ω, φ x ∂μ₀Pos) - (∫ x in Ω, φ x ∂μ₀Neg) =
          (∫ x in Ω, f x * φ x ∂volume) + ∫ x in Ω, (fderiv ℝ φ x) (g x) ∂volume := by rfl

/-- Characterization of narrow convergence of Borel measures on $\Omega$. -/
@[grind =] theorem tendstoNarrowOn_iff {ι : Type*} {l : Filter ι}
    {μSeq : ι → Measure (EuclideanSpace ℝ (Fin N))} : TendstoNarrowOn Ω l μSeq μ ↔
    ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Continuous ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun i ↦ ∫ x in Ω, ψ x ∂(μSeq i)) l (𝓝 (∫ x in Ω, ψ x ∂μ)) := by rfl

/-- Characterization of the weak Dirichlet gradient predicate on $\Omega$. -/
@[grind =] theorem hasWeakDirichletGrad_iff : HasWeakDirichletGrad p Ω w gw ↔
    (∀ x ∈ Ωᶜ, w x = 0) ∧ MemLp w (ENNReal.ofReal p) (volume.restrict Ω) ∧
    MemLp gw (ENNReal.ofReal p) (volume.restrict Ω) ∧
    (∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∀ v : EuclideanSpace ℝ (Fin N),
        ∫ x, w x * (fderiv ℝ ψ x) v ∂volume = -∫ x, ⟪gw x, v⟫_ℝ * ψ x ∂volume) ∧
    ∃ φSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ,
      (∀ j, ContDiff ℝ 1 (φSeq j) ∧ HasCompactSupport (φSeq j) ∧ tsupport (φSeq j) ⊆ Ω) ∧
      Tendsto (fun j ↦ eLpNorm (fun x ↦ φSeq j x - w x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (𝓝 0) ∧
      Tendsto (fun j ↦ eLpNorm (fun x ↦ gradient (φSeq j) x - gw x) (ENNReal.ofReal p)
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), IsFiniteMeasure (ν.restrict Ω) →
        IsPCapDiffuseOn p Ω ν →
        ∀ᵐ x ∂(ν.restrict Ω), Tendsto (fun j ↦ φSeq j x) atTop (𝓝 (w x)) := by rfl

/-- Characterization of nonnegative renormalized $p$-Laplace solutions via capacity
decompositions. -/
@[grind =] theorem isRenormalizedPLaplaceSol_iff : IsRenormalizedPLaplaceSol p Ω μ u ↔
    ∃ μ₀ μs f g, IsCapacityDecomp p Ω μ μ₀ μs f g ∧
      IsSignedRenormalizedPLaplaceSol p Ω μ₀ 0 μs 0 f g u := by rfl

/-- The zero measure is $p$-capacity diffuse on every set $\Omega$. -/
@[simp] theorem isPCapDiffuseOn_zero (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    IsPCapDiffuseOn p Ω 0 := fun _ _ _ _ ↦ rfl

/-- Sum of two $p$-capacity diffuse measures on $\Omega$ is $p$-capacity diffuse. -/
theorem isPCapDiffuseOn_add (h₁ : IsPCapDiffuseOn p Ω μ₁) (h₂ : IsPCapDiffuseOn p Ω μ₂) :
    IsPCapDiffuseOn p Ω (μ₁ + μ₂) := fun E hEm hEΩ hcap ↦ by
  rw [add_apply, h₁ E hEm hEΩ hcap, h₂ E hEm hEΩ hcap, add_zero]

/-- Density weighting preserves $p$-capacity diffuseness on $\Omega$. -/
theorem isPCapDiffuseOn_withDensity (hμ : IsPCapDiffuseOn p Ω μ)
    (w : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) : IsPCapDiffuseOn p Ω (μ.withDensity w) :=
  fun E hEm hEΩ hcap ↦ by
    rw [withDensity_apply _ hEm, setLIntegral_measure_zero E w (hμ E hEm hEΩ hcap)]

/-- Restriction preserves $p$-capacity diffuseness on $\Omega$. -/
theorem isPCapDiffuseOn_restrict (hμ : IsPCapDiffuseOn p Ω μ) :
    IsPCapDiffuseOn p Ω (μ.restrict S) := fun E hEm hEΩ hcap ↦
  nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le S E).trans_eq (hμ E hEm hEΩ hcap))

/-- On a bounded set $\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$, $p \ge 1$), Lebesgue measure is
$p$-capacity diffuse via the ball $p$-Poincaré outer-capacity inequality. -/
theorem isPCapDiffuseOn_volume_of_isBounded [NeZero N] (hp : 1 ≤ p) (hΩ : Bornology.IsBounded Ω) :
    IsPCapDiffuseOn p Ω volume := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    intro E _ _ hcap
    obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
    have hsub : ((Opens.interior Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (max R 0 + 1) :=
      interior_subset.trans <| hR.trans <|
        Metric.closedBall_subset_ball (by linarith [le_max_left R 0])
    have hle := MeasureTheory.volume_le_mul_relSobolevOuterCapacity_of_subset_ball
      (by positivity) hsub hp E
    rw [hcap, mul_zero] at hle; exact nonpos_iff_eq_zero.mp hle

/-- For $p > 0$, the zero measure is $p$-capacity concentrated on every set $\Omega$. -/
theorem isPCapConcentratedOn_zero (hp : 0 < p) (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    IsPCapConcentratedOn p Ω 0 :=
  ⟨∅, MeasurableSet.empty, empty_subset Ω,
    MeasureTheory.relSobolevOuterCapacity_empty volume hp _, rfl⟩

/-- For $p > 0$, the sum of two $p$-capacity concentrated measures on $\Omega$ is concentrated. -/
theorem isPCapConcentratedOn_add (hp : 0 < p) (h₁ : IsPCapConcentratedOn p Ω μ₁)
    (h₂ : IsPCapConcentratedOn p Ω μ₂) : IsPCapConcentratedOn p Ω (μ₁ + μ₂) := by
  rcases h₁ with ⟨E₁, hE₁m, hE₁Ω, hE₁c, hμ₁⟩
  rcases h₂ with ⟨E₂, hE₂m, hE₂Ω, hE₂c, hμ₂⟩
  refine ⟨E₁ ∪ E₂, hE₁m.union hE₂m, union_subset hE₁Ω hE₂Ω,
    MeasureTheory.relSobolevOuterCapacity_union_eq_zero volume hp hE₁c hE₂c, ?_⟩
  rw [add_apply, measure_mono_null (sdiff_subset_sdiff_right subset_union_left) hμ₁,
    measure_mono_null (sdiff_subset_sdiff_right subset_union_right) hμ₂, add_zero]

/-- For $p > 0$, any countable sum of $p$-capacity concentrated measures on $\Omega$ is
$p$-capacity concentrated on $\Omega$. -/
theorem isPCapConcentratedOn_sum (hp : 0 < p)
    {μSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    (hμ : ∀ n, IsPCapConcentratedOn p Ω (μSeq n)) :
    IsPCapConcentratedOn p Ω (Measure.sum μSeq) := by
  choose E hEm hEΩ hEc hnull using hμ
  exact ⟨⋃ n, E n, MeasurableSet.iUnion hEm, iUnion_subset hEΩ,
    MeasureTheory.relSobolevOuterCapacity_iUnion_eq_zero volume hp hEc,
    Measure.sum_apply_eq_zero.mpr fun n ↦
      measure_mono_null (sdiff_subset_sdiff_right (subset_iUnion E n)) (hnull n)⟩

/-- For $N \ge 1$ and $p \ge 1$, Lebesgue measure is not $p$-capacity concentrated on the unit
ball $B_1(0) \subseteq \mathbb{R}^N$. -/
theorem not_isPCapConcentratedOn_volume_ball [NeZero N] (hp : 1 ≤ p) :
    ¬ IsPCapConcentratedOn p (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) volume := by
  rintro ⟨E, hEm, hEsub, hEcap, hnull⟩
  have hvolE : volume E = 0 :=
    isPCapDiffuseOn_volume_of_isBounded hp Metric.isBounded_ball E hEm hEsub hEcap
  have hvolB : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) = 0 := by
    rw [← measure_inter_add_sdiff (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) hEm,
      inter_eq_right.mpr hEsub, hvolE, hnull, zero_add]
  exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin N)) one_pos).ne' hvolB

private lemma isCapacityDecomp_restrict_eq_pair (hp : 0 < p)
    (h₁ : IsCapacityDecomp p Ω μ μ₀ μs f g) (h₂ : IsCapacityDecomp p Ω μ μ₀' μs' f' g') :
    μ₀.restrict Ω = μ₀'.restrict Ω ∧ μs.restrict Ω = μs'.restrict Ω := by
  rcases h₁.2.2.2.2.2 with ⟨E₁, hE₁m, hE₁Ω, hE₁c, hμs₁⟩
  rcases h₂.2.2.2.2.2 with ⟨E₂, hE₂m, hE₂Ω, hE₂c, hμs₂⟩
  set E := E₁ ∪ E₂
  have hEm : MeasurableSet E := hE₁m.union hE₂m
  have hEc := MeasureTheory.relSobolevOuterCapacity_union_eq_zero volume hp hE₁c hE₂c
  have hμ0E : μ₀ E = 0 := h₁.2.2.2.1 E hEm (union_subset hE₁Ω hE₂Ω) hEc
  have hμ0'E : μ₀' E = 0 := h₂.2.2.2.1 E hEm (union_subset hE₁Ω hE₂Ω) hEc
  have hμsE : μs (Ω \ E) = 0 := measure_mono_null (sdiff_subset_sdiff_right subset_union_left) hμs₁
  have hμs'E : μs' (Ω \ E) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_right subset_union_right) hμs₂
  refine ⟨Measure.ext fun A hAm ↦ ?_, Measure.ext fun A hAm ↦ ?_⟩
  · have hs : ∀ ν : Measure _, ν E = 0 → (ν.restrict Ω) A = ν ((A \ E) ∩ Ω) := fun ν hνE ↦ by
      rw [Measure.restrict_apply hAm, ← measure_inter_add_sdiff (A ∩ Ω) hEm,
        measure_mono_null inter_subset_right hνE, zero_add]
      congr 1; ext x; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
    rw [hs μ₀ hμ0E, hs μ₀' hμ0'E]
    have hμeq := congrArg (fun ν : Measure _ ↦ ν (A \ E)) (h₁.1.symm.trans h₂.1)
    simp only [add_apply, Measure.restrict_apply (hAm.diff hEm)] at hμeq
    have hsub : (A \ E) ∩ Ω ⊆ Ω \ E := fun _ hx ↦ ⟨hx.2, hx.1.2⟩
    rwa [measure_mono_null hsub hμsE, measure_mono_null hsub hμs'E, add_zero, add_zero] at hμeq
  · have hs : ∀ ν : Measure _, ν (Ω \ E) = 0 → (ν.restrict Ω) A = ν ((A ∩ E) ∩ Ω) := fun ν hν ↦ by
      have hsub' : (A ∩ Ω) \ E ⊆ Ω \ E := fun _ hx ↦ ⟨hx.1.2, hx.2⟩
      rw [Measure.restrict_apply hAm, ← measure_inter_add_sdiff (A ∩ Ω) hEm,
        measure_mono_null hsub' hν, add_zero]
      congr 1; ext x; simp only [mem_inter_iff]; tauto
    rw [hs μs hμsE, hs μs' hμs'E]
    have hμeq := congrArg (fun ν : Measure _ ↦ ν (A ∩ E)) (h₁.1.symm.trans h₂.1)
    simp only [add_apply, Measure.restrict_apply (hAm.inter hEm)] at hμeq
    have hsub : (A ∩ E) ∩ Ω ⊆ E := fun _ hx ↦ hx.1.2
    rwa [measure_mono_null hsub hμ0E, measure_mono_null hsub hμ0'E, zero_add, zero_add] at hμeq

/-- Uniqueness of the diffuse part $\mu_0|_\Omega$ across capacity decompositions ($p > 0$). -/
theorem IsCapacityDecomp.μ0_restrict_eq (hp : 0 < p) (h₁ : IsCapacityDecomp p Ω μ μ₀ μs f g)
    (h₂ : IsCapacityDecomp p Ω μ μ₀' μs' f' g') : μ₀.restrict Ω = μ₀'.restrict Ω :=
  (isCapacityDecomp_restrict_eq_pair hp h₁ h₂).1

/-- Uniqueness of the singular part $\mu_s|_\Omega$ across capacity decompositions ($p > 0$). -/
theorem IsCapacityDecomp.μs_restrict_eq (hp : 0 < p) (h₁ : IsCapacityDecomp p Ω μ μ₀ μs f g)
    (h₂ : IsCapacityDecomp p Ω μ μ₀' μs' f' g') : μs.restrict Ω = μs'.restrict Ω :=
  (isCapacityDecomp_restrict_eq_pair hp h₁ h₂).2

/-- The trivial capacity decomposition of the zero measure ($p > 0$). -/
theorem isCapacityDecomp_zero (hp : 0 < p) (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    IsCapacityDecomp p Ω 0 0 0 0 0 :=
  ⟨by simp, by rw [Measure.restrict_zero]; infer_instance,
    by rw [Measure.restrict_zero]; infer_instance, isPCapDiffuseOn_zero p Ω,
    ⟨integrableOn_zero, MemLp.zero, fun _ _ _ _ ↦ by simp⟩, isPCapConcentratedOn_zero hp Ω⟩

/-- Adding a nonnegative $L^1(\Omega)$ density $h$ shifts $\mu_0$ and $f$ while preserving
$\mu_s$ and $g$. -/
theorem IsCapacityDecomp.addDensity [NeZero N] (hp : 1 ≤ p) (hΩm : MeasurableSet Ω)
    (hΩb : Bornology.IsBounded Ω) (hd : IsCapacityDecomp p Ω μ μ₀ μs f g)
    (hh_int : IntegrableOn h Ω volume) (hh_nn : 0 ≤ᵐ[volume.restrict Ω] h) :
    IsCapacityDecomp p Ω (μ + (volume.withDensity fun x ↦ ENNReal.ofReal (h x)).restrict Ω)
      (μ₀ + (volume.withDensity fun x ↦ ENNReal.ofReal (h x)).restrict Ω) μs (f + h) g := by
  set νh := (volume.withDensity fun x ↦ ENNReal.ofReal (h x)).restrict Ω
  have hνh_fin : IsFiniteMeasure νh := ⟨by
    rw [Measure.restrict_apply_univ, withDensity_apply _ hΩm]
    exact (ofReal_integral_eq_lintegral_ofReal hh_int hh_nn).symm.trans_lt ENNReal.ofReal_lt_top⟩
  have hνh_r : νh.restrict Ω = νh := by
    dsimp only [νh]; rw [Measure.restrict_restrict hΩm, inter_self]
  have : IsFiniteMeasure (μ₀.restrict Ω) := hd.2.1
  have hfin_sum : IsFiniteMeasure ((μ₀ + νh).restrict Ω) := by
    rw [Measure.restrict_add, hνh_r]; infer_instance
  refine ⟨by rw [Measure.restrict_add, Measure.restrict_add, hd.1, add_right_comm], hfin_sum,
    hd.2.2.1, isPCapDiffuseOn_add hd.2.2.2.1 (isPCapDiffuseOn_restrict
      (isPCapDiffuseOn_withDensity (isPCapDiffuseOn_volume_of_isBounded hp hΩb) _)),
    ⟨hd.2.2.2.2.1.1.add hh_int, hd.2.2.2.2.1.2.1, fun φ hφ_cd hφ_supp hφ_tsub ↦ ?_⟩, hd.2.2.2.2.2⟩
  obtain ⟨M, hM⟩ := hφ_supp.exists_bound_of_continuous hφ_cd.continuous
  have hφ_μ0 : IntegrableOn φ Ω μ₀ :=
    Integrable.of_bound hφ_cd.continuous.aestronglyMeasurable M (Eventually.of_forall hM)
  have hφ_νh : IntegrableOn φ Ω νh := by
    have : IsFiniteMeasure (νh.restrict Ω) := hνh_r.symm ▸ hνh_fin
    exact Integrable.of_bound hφ_cd.continuous.aestronglyMeasurable M (Eventually.of_forall hM)
  have hmul_int : ∀ {k : EuclideanSpace ℝ (Fin N) → ℝ}, IntegrableOn k Ω volume →
      IntegrableOn (fun x ↦ k x * φ x) Ω volume := fun hk ↦
    (hk.norm.const_mul (max M 0)).mono'
      (hk.aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable.restrict)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left M 0)) (abs_nonneg _))
  have hνh_eval : ∫ x in Ω, φ x ∂νh = ∫ x in Ω, h x * φ x ∂volume := by
    rw [hνh_r]; dsimp only [νh]
    rw [restrict_withDensity hΩm, integral_withDensity_eq_integral_toReal_smul₀
      hh_int.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (hh_nn.mono fun x hx ↦ ?_)
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal hx]
  rw [Measure.restrict_add, integral_add_measure hφ_μ0 hφ_νh,
    hd.2.2.2.2.1.2.2 φ hφ_cd hφ_supp hφ_tsub, hνh_eval]
  have hsum : ∫ x in Ω, (f + h) x * φ x ∂volume =
      (∫ x in Ω, f x * φ x ∂volume) + ∫ x in Ω, h x * φ x ∂volume := by
    simpa [Pi.add_apply, add_mul] using integral_add (hmul_int hd.2.2.2.2.1.1) (hmul_int hh_int)
  linarith

/-- Embedding of a nonnegative capacity decomposition into a signed decomposition ($p > 0$). -/
theorem IsCapacityDecomp.toSigned (hp : 0 < p) (hd : IsCapacityDecomp p Ω μ μ₀ μs f g) :
    IsSignedCapacityDecomp p Ω μ₀ 0 μs 0 f g :=
  ⟨hd.2.1, by rw [Measure.restrict_zero]; infer_instance, hd.2.2.1,
    by rw [Measure.restrict_zero]; infer_instance, hd.2.2.2.1, isPCapDiffuseOn_zero p Ω,
    hd.2.2.2.2.2, isPCapConcentratedOn_zero hp Ω,
    by rw [Measure.restrict_zero]; exact Measure.MutuallySingular.zero_right,
    hd.2.2.2.2.1.1, hd.2.2.2.2.1.2.1, fun φ hφ_cd hφ_supp hφ_tsub ↦ by
      simpa using hd.2.2.2.2.1.2.2 φ hφ_cd hφ_supp hφ_tsub⟩

/-- Constant measure families converge narrowly on $\Omega$. -/
@[simp] theorem tendstoNarrowOn_const {ι : Type*} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (l : Filter ι) (μ : Measure (EuclideanSpace ℝ (Fin N))) : TendstoNarrowOn Ω l (fun _ ↦ μ) μ :=
  fun _ _ _ ↦ tendsto_const_nhds

/-- The zero function has zero weak Dirichlet gradient on every $\Omega$. -/
@[simp] theorem hasWeakDirichletGrad_zero (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    HasWeakDirichletGrad p Ω 0 0 :=
  ⟨fun _ _ ↦ rfl, MemLp.zero, MemLp.zero, fun _ _ _ _ ↦ by simp,
    fun _ ↦ 0, fun _ ↦ ⟨contDiff_const, HasCompactSupport.zero, by simp⟩,
    by simp, by simp [gradient], fun _ _ _ ↦ Eventually.of_forall fun _ ↦ tendsto_const_nhds⟩

/-- For $N \ge 1$, the constant function $1$ does not admit a weak Dirichlet gradient on the unit
ball $B_1(0) \subseteq \mathbb{R}^N$. -/
theorem not_hasWeakDirichletGrad_const_one [NeZero N] (p : ℝ)
    (gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    ¬ HasWeakDirichletGrad p (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) (fun _ ↦ 1) gw := by
  intro hw
  let x₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1
  have hx₀ : x₀ ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ := by simp [x₀]
  exact one_ne_zero (hw.1 x₀ hx₀)

/-- Invariance of `IsRenormalizedPLaplaceSol` under measures agreeing on $\Omega$. -/
theorem isRenormalizedPLaplaceSol_congr_restrict (hμ : μ₁.restrict Ω = μ₂.restrict Ω) :
    IsRenormalizedPLaplaceSol p Ω μ₁ u ↔ IsRenormalizedPLaplaceSol p Ω μ₂ u := by
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ ?_
  rw [isCapacityDecomp_iff, isCapacityDecomp_iff, hμ]

private lemma levelSublevel_ae_eq_of_ae_eq (hΩm : MeasurableSet Ω)
    {ν : Measure (EuclideanSpace ℝ (Fin N))} (hae : u₁ =ᵐ[ν.restrict Ω] u₂) {a b : EReal} :
    {y | y ∈ Ω ∧ a < u₁ y ∧ u₁ y < b} =ᵐ[ν] {y | y ∈ Ω ∧ a < u₂ y ∧ u₂ y < b} := by
  have hnull : ν ({y | u₁ y ≠ u₂ y} ∩ Ω) = 0 := Measure.restrict_apply' hΩm ▸ ae_iff.mp hae
  rw [ae_eq_set]
  exact ⟨measure_mono_null (t := {y | u₁ y ≠ u₂ y} ∩ Ω)
      (fun _ hy ↦ ⟨fun heq ↦ hy.2 ⟨hy.1.1, heq ▸ hy.1.2⟩, hy.1.1⟩) hnull,
    measure_mono_null (t := {y | u₁ y ≠ u₂ y} ∩ Ω)
      (fun _ hy ↦ ⟨fun heq ↦ hy.2 ⟨hy.1.1, heq.symm ▸ hy.1.2⟩, hy.1.1⟩) hnull⟩

/-- Quasi-everywhere invariance of `IsSignedRenormalizedPLaplaceSol` on bounded measurable $\Omega$
($N \ge 1$, $p \ge 1$). -/
theorem isSignedRenormalizedPLaplaceSol_congr_qe [NeZero N] (hp : 1 ≤ p) (hΩm : MeasurableSet Ω)
    (hΩb : Bornology.IsBounded Ω) (hu₂_meas : Measurable u₂) (hu₂_compl : ∀ x ∈ Ωᶜ, u₂ x = 0)
    (hqe : ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), IsFiniteMeasure (ν.restrict Ω) →
      IsPCapDiffuseOn p Ω ν → u₁ =ᵐ[ν.restrict Ω] u₂)
    (hsol : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u₁) :
    IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u₂ := by
  rcases hsol with ⟨_, hd, hu₁_compl, hu₁_fin, gradU, gradTrunc, lamPos, lamNeg, hgradU_m,
    htrunc, hflux, hlam, hnarPos, hnarNeg, hweak⟩
  have hae_vol : u₁ =ᵐ[volume.restrict Ω] u₂ :=
    hqe volume ⟨by simpa using hΩb.measure_lt_top⟩ (isPCapDiffuseOn_volume_of_isBounded hp hΩb)
  have hae_tΩ (k : ℝ) : (fun x ↦ symmTruncEReal k (u₁ x)) =ᵐ[volume.restrict Ω]
      fun x ↦ symmTruncEReal k (u₂ x) := hae_vol.mono fun _ hx ↦ congrArg (symmTruncEReal k) hx
  have hae_tg (k : ℝ) : (fun x ↦ symmTruncEReal k (u₁ x)) =ᵐ[volume]
      fun x ↦ symmTruncEReal k (u₂ x) := by
    have hnull : volume ({x | u₁ x ≠ u₂ x} ∩ Ω) = 0 :=
      Measure.restrict_apply' hΩm ▸ ae_iff.mp hae_vol
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hnull)
    have hne : u₁ x ≠ u₂ x := fun heq ↦ hx (congrArg (symmTruncEReal k) heq)
    exact ⟨hne, by_contra fun hxΩ ↦ hne (by rw [hu₁_compl x hxΩ, hu₂_compl x hxΩ])⟩
  refine ⟨hu₂_meas, hd, hu₂_compl, (hu₁_fin.and hae_vol).mono fun _ ⟨hf, heq⟩ ↦ heq ▸ hf,
    gradU, gradTrunc, lamPos, lamNeg, hgradU_m, fun k hk ↦ ?_, hflux, fun k hk ↦ ?_,
    hnarPos, hnarNeg, fun k hk φ gradPhi hφ hφ_bdd ↦ ?_⟩
  · rcases htrunc k hk with ⟨⟨_, hlp_u, hlp_g, hibp, φSeq, hSeq, hl_φ, hl_g, hae_c⟩, hge⟩
    refine ⟨⟨fun x hx ↦ by simp [hu₂_compl x hx, symmTruncEReal_zero_right hk.le],
      hlp_u.ae_eq (hae_tΩ k), hlp_g, fun ψ hψ_cd hψ_supp v ↦ ?_, φSeq, hSeq,
      hl_φ.congr fun j ↦ eLpNorm_congr_ae ((hae_tΩ k).mono fun _ hx ↦ congrArg (φSeq j _ - ·) hx),
      hl_g, fun ν hν_f hν_d ↦ ((hae_c ν hν_f hν_d).and (hqe ν hν_f hν_d)).mono
        fun _ ⟨hc, hq⟩ ↦ by simpa [hq] using hc⟩, ?_⟩
    · rw [← hibp ψ hψ_cd hψ_supp v]
      exact integral_congr_ae ((hae_tg k).symm.mono fun x hx ↦ congrArg (· * (fderiv ℝ ψ x) v) hx)
    · filter_upwards [hge, hae_vol] with x hx heq
      rw [hx, heq]
  · rcases hlam k hk with ⟨hfin_p, hfin_n, hdiff_p, hdiff_n, hconc_p, hconc_n⟩
    have hconc : ∀ (ν : Measure (EuclideanSpace ℝ (Fin N))) (c : EReal),
        IsFiniteMeasure (ν.restrict Ω) → IsPCapDiffuseOn p Ω ν →
        ν {x | x ∈ Ω ∧ u₁ x = c}ᶜ = 0 → ν {x | x ∈ Ω ∧ u₂ x = c}ᶜ = 0 :=
      fun ν c hfin hdiff hc ↦ by
        have hnull : ν ({x | u₁ x ≠ u₂ x} ∩ Ω) = 0 :=
          Measure.restrict_apply' hΩm ▸ ae_iff.mp (hqe ν hfin hdiff)
        refine nonpos_iff_eq_zero.mp ((measure_mono (t := {x | x ∈ Ω ∧ u₁ x = c}ᶜ ∪
            ({x | u₁ x ≠ u₂ x} ∩ Ω)) fun x hx ↦ ?_).trans
          ((measure_union_le _ _).trans_eq (by rw [hc, hnull, add_zero])))
        by_cases hx1 : x ∈ Ω ∧ u₁ x = c
        · exact Or.inr ⟨fun heq ↦ hx ⟨hx1.1, heq ▸ hx1.2⟩, hx1.1⟩
        · exact Or.inl hx1
    exact ⟨hfin_p, hfin_n, hdiff_p, hdiff_n,
      hconc (lamPos k) k hfin_p hdiff_p hconc_p, hconc (lamNeg k) (-k : ℝ) hfin_n hdiff_n hconc_n⟩
  · rw [← setIntegral_congr_set (levelSublevel_ae_eq_of_ae_eq hΩm hae_vol),
      ← setIntegral_congr_set (levelSublevel_ae_eq_of_ae_eq hΩm (hqe μ₀Pos hd.1 hd.2.2.2.2.1)),
      ← setIntegral_congr_set (levelSublevel_ae_eq_of_ae_eq hΩm (hqe μ₀Neg hd.2.1 hd.2.2.2.2.2.1))]
    exact hweak k hk φ gradPhi hφ hφ_bdd

/-- Quasi-everywhere invariance of `IsRenormalizedPLaplaceSol` on bounded measurable $\Omega$
($N \ge 1$, $p \ge 1$). -/
theorem isRenormalizedPLaplaceSol_congr_qe [NeZero N] (hp : 1 ≤ p) (hΩm : MeasurableSet Ω)
    (hΩb : Bornology.IsBounded Ω) (hu₂_meas : Measurable u₂) (hu₂_compl : ∀ x ∈ Ωᶜ, u₂ x = 0)
    (hqe : ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), IsFiniteMeasure (ν.restrict Ω) →
      IsPCapDiffuseOn p Ω ν → u₁ =ᵐ[ν.restrict Ω] u₂) (hsol : IsRenormalizedPLaplaceSol p Ω μ u₁) :
    IsRenormalizedPLaplaceSol p Ω μ u₂ :=
  let ⟨μ₀, μs, f, g, hd, hvs⟩ := hsol
  ⟨μ₀, μs, f, g, hd,
    isSignedRenormalizedPLaplaceSol_congr_qe hp hΩm hΩb hu₂_meas hu₂_compl hqe hvs⟩

/-- Decomposition independence: any renormalized solution for $\mu$ is a signed renormalized
solution for every valid capacity decomposition of $\mu$ ($p > 0$). -/
theorem isSignedRenormalizedPLaplaceSol_of_decomp (hp : 0 < p) (hΩm : MeasurableSet Ω)
    (hd : IsCapacityDecomp p Ω μ μ₀ μs f g) (hu : IsRenormalizedPLaplaceSol p Ω μ u) :
    IsSignedRenormalizedPLaplaceSol p Ω μ₀ 0 μs 0 f g u := by
  rcases hu with ⟨μ₀', μs', f', g', hd', hu_meas, _, hu_compl, hu_fin, gradU, gradTrunc,
    lamPos, lamNeg, hgradU_m, htrunc, hflux, hlam, hnarPos, hnarNeg, hweak⟩
  have hμ0_eq : μ₀'.restrict Ω = μ₀.restrict Ω := hd'.μ0_restrict_eq hp hd
  have hμs_eq : μs'.restrict Ω = μs.restrict Ω := hd'.μs_restrict_eq hp hd
  refine ⟨hu_meas, hd.toSigned hp, hu_compl, hu_fin, gradU, gradTrunc, lamPos, lamNeg, hgradU_m,
    htrunc, hflux, hlam, fun ψ hψ_c hψ_b ↦ ?_, hnarNeg, fun k hk φ gradPhi hφ hφ_b ↦ ?_⟩
  · exact (show ∫ x in Ω, ψ x ∂μs' = ∫ x in Ω, ψ x ∂μs by rw [hμs_eq]) ▸ hnarPos ψ hψ_c hψ_b
  · have hwk := hweak k hk φ gradPhi hφ hφ_b
    set Ak := {y : EuclideanSpace ℝ (Fin N) | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}
    have hAk_m : MeasurableSet Ak := hΩm.inter ((measurableSet_lt measurable_const hu_meas).inter
      (measurableSet_lt hu_meas measurable_const))
    have hAk_eq : μ₀'.restrict Ak = μ₀.restrict Ak := by
      rw [← inter_eq_self_of_subset_left (s := Ak) (t := Ω) (fun _ hy ↦ hy.1),
        ← Measure.restrict_restrict hAk_m, hμ0_eq, Measure.restrict_restrict hAk_m]
    rwa [show ∫ x in Ak, φ x ∂μ₀' = ∫ x in Ak, φ x ∂μ₀ by rw [hAk_eq]] at hwk

/-- Zero is a renormalized $p$-Laplace solution for the zero measure on any $\Omega$ ($p > 0$). -/
theorem isRenormalizedPLaplaceSol_zero (hp : 0 < p) (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    IsRenormalizedPLaplaceSol p Ω 0 0 :=
  ⟨0, 0, 0, 0, isCapacityDecomp_zero hp Ω, measurable_const,
    (isCapacityDecomp_zero hp Ω).toSigned hp, fun _ _ ↦ rfl,
    Eventually.of_forall fun _ ↦ ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩,
    0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, aestronglyMeasurable_zero,
    fun k hk ↦ ⟨by
      simpa only [Pi.zero_apply, symmTruncEReal_zero_right hk.le, ← Pi.zero_def] using
        hasWeakDirichletGrad_zero p Ω,
      Eventually.of_forall fun _ ↦ by simp⟩,
    fun _ _ _ ↦ by simp [pLaplaceVec_zero],
    fun _ _ ↦ ⟨by rw [Measure.restrict_zero]; infer_instance,
      by rw [Measure.restrict_zero]; infer_instance,
      isPCapDiffuseOn_zero p Ω, isPCapDiffuseOn_zero p Ω, rfl, rfl⟩,
    tendstoNarrowOn_const Ω atTop 0, tendstoNarrowOn_const Ω atTop 0,
    fun _ _ _ _ _ _ ↦ by simp [pLaplaceVec_zero]⟩

/-- For $N \ge 1$, the constant function $1$ is not a renormalized $p$-Laplace solution on the
unit ball $B_1(0) \subseteq \mathbb{R}^N$ for any Borel measure $\mu$. -/
theorem not_isRenormalizedPLaplaceSol_const_one [NeZero N] (p : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) :
    ¬ IsRenormalizedPLaplaceSol p (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) μ
      (fun _ ↦ 1) := by
  rintro ⟨_, _, _, _, _, _, _, hcompl, _⟩
  let x₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1
  have hx₀ : x₀ ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ := by simp [x₀]
  exact one_ne_zero (hcompl x₀ hx₀)

end CapacityDecomp

end TauCeti.PDE
