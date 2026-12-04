/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedDeformation.LebesgueDecomposition
public import PaperLib.Analysis.CalculusOfVariations.SubquadraticMuElliptic
public import PaperLib.Meta.Megatheorem
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import Mathlib.Tactic.Push

/-!
# Excess-Decay Partial Regularity and `BMO_loc` Sobolev Regularity on `BD(Ω)`

This module establishes the Euclidean ball Lipschitz-domain bridge, records the two foundational
variational regularity pillars on `BD(Ω)` for autonomous convex linear-growth symmetric-gradient
functionals, derives their almost-everywhere `C^{1, α}` and `BD`-minimizer corollaries, and proves
base-case and hypothesis-sharpness witnesses (under standard Lean axioms):

1. **Euclidean open balls are Lipschitz domains
   (`PaperLib.MeasureTheory.isLipschitzDomain_euclideanBall`)**: splitting
   `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) isometrically into
   `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))` transports `TauCeti.isLipschitzDomainWith_ball`
   across `Set.isLipschitzDomainWith_image_iff`, proving under standard Lean axioms that every open
   Euclidean ball `Metric.ball c r` (`0 < r`) satisfies
   `Set.IsLipschitzDomain (EuclideanSpace ℝ (Fin (n - 1)))`.
2. **Anzellotti–Giaquinta–Gmeineder `BD` excess-decay partial regularity
   (`PaperLib.MeasureTheory.anzellotti_giaquinta_gmeineder_bd_excess_regularity`)** and its
   `@[megatheorem_corollary]` almost-everywhere consequences
   (`PaperLib.MeasureTheory.ae_exists_ball_holderC1_of_isBDSymmMinimizer`,
   `PaperLib.MeasureTheory.ae_exists_ball_holderC1_of_isBDSymmMinimizer_isMuElliptic`): at every
   interior point `x ∈ Ω` of a bounded Lipschitz domain where a `BD`-minimizer `u` of a `C²` convex
   linear-growth strain functional has zero excess relative to `z : SymmMat n` and `D²f(z)` is
   strictly positive definite on `SymmMat n`, `u` agrees a.e. on an open ball `B(x, r) ⊆ Ω` with a
   differentiable representative whose Fréchet derivative is `α`-Hölder continuous for every
   `0 < α < 1`.
3. **Gmeineder–Kristensen `BMO_loc` higher Sobolev regularity on `BD`
   (`PaperLib.MeasureTheory.gmeineder_kristensen_bd_bmo_sobolev_regularity`)** and its
   `@[megatheorem_corollary]` `IsBDSymmMinimizer` reformulation
   (`PaperLib.MeasureTheory.gmeineder_kristensen_bd_bmo_sobolev_regularity_isBDSymmMinimizer`): in
   dimension `n ≥ 2`, there exist dimensional thresholds `1 < μ_n < 2` and `1 < p` such that every
   generalized minimizer `u ∈ GM(𝔉; u₀) ∩ BMO_loc(Ω; ℝⁿ)` of a `C²` convex linear-growth
   `μ`-elliptic integrand with `μ ≤ μ_n` belongs to `W^{1, p}_loc(Ω; ℝⁿ)`.
4. **Standard Lean axioms linear base case and sharpness counterexamples
   (`PaperLib.MeasureTheory.linear_bd_regularity_and_sobolev_unitBall`,
   `PaperLib.MeasureTheory.exists_isBDSymmMinimizer_zeroExcess_not_holderC1_without_posDefHessian`,
   `PaperLib.MeasureTheory.exists_isBDSymmMinimizer_nowhere_differentiable_without_posDefHessian`,
   `PaperLib.MeasureTheory.exists_memBD_memBMOLoc_not_memW1pLoc_planar_unitBall`)**: every
   continuous linear map `x ↦ A₀ x` on the unit ball satisfies all regularity hypotheses and
   conclusions simultaneously; dropping `IsPosDefSymmHessianAt` allows both a `C^{1, 1/2}`
   `BD`-minimizer with zero excess at `0` failing `C^{1, 3/4}` regularity on every ball around `0`
   and a `(1 / 2)`-Lipschitz `LD(Ω)` `BD`-minimizer admitting no differentiable a.e. representative
   on any open ball in `Ω`; and dropping variational minimality allows a planar step field in
   `BD(B(0, 1)) ∩ BMO_loc(B(0, 1))` lying outside `W^{1, p}_loc` for all `p ≥ 1`.

## Main results

* `PaperLib.MeasureTheory.isLipschitzDomain_euclideanBall`
* `PaperLib.MeasureTheory.anzellotti_giaquinta_gmeineder_bd_excess_regularity`
* `PaperLib.MeasureTheory.ae_exists_ball_holderC1_of_isBDSymmMinimizer`
* `PaperLib.MeasureTheory.ae_exists_ball_holderC1_of_isBDSymmMinimizer_isMuElliptic`
* `PaperLib.MeasureTheory.gmeineder_kristensen_bd_bmo_sobolev_regularity`
* `PaperLib.MeasureTheory.gmeineder_kristensen_bd_bmo_sobolev_regularity_isBDSymmMinimizer`
* `PaperLib.MeasureTheory.linear_bd_regularity_and_sobolev_unitBall`
* `PaperLib.MeasureTheory.exists_isBDSymmMinimizer_zeroExcess_not_holderC1_without_posDefHessian`
* `PaperLib.MeasureTheory.exists_isBDSymmMinimizer_nowhere_differentiable_without_posDefHessian`
* `PaperLib.MeasureTheory.exists_memBD_memBMOLoc_not_memW1pLoc_planar_unitBall`

## References

* F. Gmeineder, *"Partial regularity for symmetric quasiconvex functionals on BD"*, J. Math. Pures
  Appl. (9) **145** (2021), 83–129, DOI `10.1016/j.matpur.2020.09.005`, Theorem 1.1 (`BD` result).
* G. Anzellotti and M. Giaquinta, *"Convex functionals and partial regularity"*, Arch. Ration. Mech.
  Anal. **102** (1988), 243–272, Theorem 4.2 (full-gradient `BV` prototype extended to `BD`).
* F. Gmeineder and J. Kristensen, *"Sobolev regularity for convex functionals on BD"*, Calc. Var.
  Partial Differential Equations **58** (2019), Art. 56, Theorem 1.1.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Section 1: Lipschitz-Domain Property of Euclidean Balls (Standard Lean Axioms) -/

section EuclideanBallLipschitz

/-- Isometrically splits `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) into its `0`-th coordinate and the
remaining `n - 1` coordinates inside `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))`. -/
private def euclideanSplitFirstLIE {n : ℕ} (hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) where
  toFun x := WithLp.toLp 2
    (x ⟨0, hn⟩, WithLp.toLp 2 (fun i : Fin (n - 1) ↦ x ⟨i.1 + 1, by omega⟩))
  map_add' x y := by
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
    ext i; simp
  map_smul' c x := by
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
    ext i; simp
  invFun p := WithLp.toLp 2 (fun k : Fin n ↦
    if hk : k.1 = 0 then (WithLp.ofLp p).1 else (WithLp.ofLp p).2 ⟨k.1 - 1, by omega⟩)
  left_inv x := by
    ext k
    dsimp only
    split_ifs with hk
    · exact congrArg x (Fin.ext hk.symm)
    · exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv p := by
    refine WithLp.ofLp_injective 2 (Prod.ext (by simp) ?_)
    ext i
    simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
  norm_map' x := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (by omega)
    rw [← e.sum_comp (fun k ↦ ‖x k‖ ^ 2), Fin.sum_univ_succ]
    rfl

/-- **Euclidean open balls are Lipschitz domains.** For every dimension `n ≥ 1`, center
`c : EuclideanSpace ℝ (Fin n)`, and radius `r > 0`, the open ball `Metric.ball c r` is a Lipschitz
domain modeled on `EuclideanSpace ℝ (Fin (n - 1))`. -/
theorem isLipschitzDomain_euclideanBall {n : ℕ} (hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (Metric.ball c r : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (n - 1))) := by
  let g : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
    (euclideanSplitFirstLIE hn).toAffineIsometryEquiv
  have himg : g '' (Metric.ball c r : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball (g c) r :=
    g.toIsometryEquiv.image_ball c r
  have hball : (Metric.ball (g c) r).IsLipschitzDomainWith 1 :=
    isLipschitzDomainWith_ball (g c) hr zero_lt_one
  rw [← himg] at hball
  have hat := ((Set.isLipschitzDomainWith_image_iff g).1 hball).2
  exact Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.2 fun x hx ↦
    ⟨1, hat x hx⟩

end EuclideanBallLipschitz

/-! ### Section 2: Anzellotti–Giaquinta–Gmeineder `BD` Excess-Decay Partial Regularity -/

/-- **Anzellotti–Giaquinta–Gmeineder `BD` excess-decay partial regularity.** Let `Ω ⊆ ℝⁿ` (`n ≥ 1`)
be a bounded Lipschitz domain, `f : SymmMat n → ℝ` a `C²` globally convex integrand with two-sided
linear growth, `u₀ ∈ LD(Ω)` a Dirichlet boundary datum, and `u` a `BD`-minimizer of
`relaxedSymmMatFunctional f Ω u₀`. If `x ∈ Ω` is an interior point at which `u` has zero `BD` strain
excess relative to `z : SymmMat n` (`HasZeroBDExcessAt Ω u x z`) and `D²f(z)` is strictly positive
definite on `SymmMat n` (`IsPosDefSymmHessianAt f z`), then there exist an open ball
`Metric.ball x r ⊆ Ω` (`r > 0`) and a representative `v : ℝⁿ → ℝⁿ` agreeing Lebesgue-a.e. with `u`
on `Metric.ball x r` such that `v` is differentiable on `Metric.ball x r` and `fderiv ℝ v` is
`α`-Hölder continuous on `Metric.ball x r` for every `0 < α < 1`.

*References*: F. Gmeineder, *"Partial regularity for symmetric quasiconvex functionals on BD"*,
J. Math. Pures Appl. (9) **145** (2021), 83–129, DOI `10.1016/j.matpur.2020.09.005`, Theorem 1.1
(primary `BD` excess-decay partial regularity result; extending the full-gradient `BV` convex
excess-decay theorem of G. Anzellotti and M. Giaquinta, *"Convex functionals and partial
regularity"*, Arch. Ration. Mech. Anal. **102** (1988), 243–272, Theorem 4.2). -/
megatheorem anzellotti_giaquinta_gmeineder_bd_excess_regularity
    {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lip : (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (n - 1))))
    {f : SymmMat n → ℝ} {c₁ c₂ : ℝ}
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lg : HasLinearGrowth f c₁ c₂)
    {u₀ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu₀ : MemLD volume Ω u₀)
    (hu_min : IsBDSymmMinimizer f Ω u₀ u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    {z : SymmMat n}
    (hexcess : HasZeroBDExcessAt Ω u x z)
    (hpd : IsPosDefSymmHessianAt f z) :
    ∃ r > 0, Metric.ball x r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        u =ᵐ[volume.restrict (Metric.ball x r)] v ∧
        DifferentiableOn ℝ v (Metric.ball x r) ∧
        ∀ α : ℝ≥0, 0 < α → α < 1 →
          ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ v) (Metric.ball x r)

/-- **Almost-everywhere `C^{1, α}` partial regularity of `BD`-minimizers under a.e.
positive-definite Hessians.** Combining `TauCeti.ae_hasZeroBDExcessAt` with
`PaperLib.MeasureTheory.anzellotti_giaquinta_gmeineder_bd_excess_regularity`, whenever
`D²f(E^{ac} u(x))` is positive definite for Lebesgue-a.e. `x ∈ Ω`, a `BD`-minimizer `u` admits
local `C^{1, α}` representatives around Lebesgue-almost every `x ∈ Ω`. -/
@[megatheorem_corollary]
theorem ae_exists_ball_holderC1_of_isBDSymmMinimizer
    {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lip : (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (n - 1))))
    {f : SymmMat n → ℝ} {c₁ c₂ : ℝ}
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lg : HasLinearGrowth f c₁ c₂)
    {u₀ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu₀ : MemLD volume Ω u₀)
    (hu_min : IsBDSymmMinimizer f Ω u₀ u)
    (hpos : ∀ᵐ x ∂volume.restrict Ω,
      IsPosDefSymmHessianAt f (MeasureTheory.symmDerivDensity Ω u x)) :
    ∀ᵐ x ∂volume.restrict Ω,
      ∃ r > 0, Metric.ball x r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
        ∃ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          u =ᵐ[volume.restrict (Metric.ball x r)] v ∧
          DifferentiableOn ℝ v (Metric.ball x r) ∧
          ∀ α : ℝ≥0, 0 < α → α < 1 →
            ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ v) (Metric.ball x r) := by
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, ae_hasZeroBDExcessAt hn Ω u, hpos]
    with x hx hexcess hpd
  exact anzellotti_giaquinta_gmeineder_bd_excess_regularity hn hΩ_bdd hΩ_lip
    hf_c2 hf_conv hf_lg hu₀ hu_min hx hexcess hpd

/-- **Almost-everywhere `C^{1, α}` partial regularity for `μ`-elliptic linear-growth integrands on
`BD(Ω)`.** Every `μ`-elliptic integrand is automatically `C²`, globally convex, and has strictly
positive-definite Hessian at every matrix in `SymmMat n`, so every `BD`-minimizer is locally
`C^{1, α}` around Lebesgue-almost every point of `Ω`. -/
@[megatheorem_corollary]
theorem ae_exists_ball_holderC1_of_isBDSymmMinimizer_isMuElliptic
    {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lip : (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (n - 1))))
    {f : SymmMat n → ℝ} {c₁ c₂ μ : ℝ}
    (hf_mu : IsMuElliptic f μ)
    (hf_lg : HasLinearGrowth f c₁ c₂)
    {u₀ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu₀ : MemLD volume Ω u₀)
    (hu_min : IsBDSymmMinimizer f Ω u₀ u) :
    ∀ᵐ x ∂volume.restrict Ω,
      ∃ r > 0, Metric.ball x r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
        ∃ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          u =ᵐ[volume.restrict (Metric.ball x r)] v ∧
          DifferentiableOn ℝ v (Metric.ball x r) ∧
          ∀ α : ℝ≥0, 0 < α → α < 1 →
            ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ v) (Metric.ball x r) := by
  have hpos : ∀ z : SymmMat n, IsPosDefSymmHessianAt f z := hf_mu.isPosDefSymmHessianAt
  obtain ⟨_, _, hwith⟩ := hf_mu
  exact ae_exists_ball_holderC1_of_isBDSymmMinimizer hn hΩ_bdd hΩ_lip hwith.contDiff
    hwith.convexOn hf_lg hu₀ hu_min (Eventually.of_forall fun x ↦ hpos _)

/-! ### Section 3: Gmeineder–Kristensen `BMO_loc` Higher Sobolev Regularity on `BD(Ω)` -/

/-- **Gmeineder–Kristensen `BMO_loc` higher Sobolev regularity on `BD(Ω)`.** For every dimension
`n ≥ 2`, there exist dimensional constants `μ_n ∈ (1, 2)` and `p > 1` such that on every bounded
Lipschitz domain `Ω ⊆ ℝⁿ`, for every `C²` globally convex linear-growth `μ`-elliptic integrand
`f : SymmMat n → ℝ` with `μ ≤ μ_n` and every Dirichlet datum `u₀ ∈ LD(Ω)`, every generalized
minimizer `u ∈ generalizedSymmMinima f Ω u₀` belonging to `BMO_loc(Ω; ℝⁿ)` lies in the local
Sobolev space `W^{1, p}_loc(Ω; ℝⁿ)`.

*References*: F. Gmeineder and J. Kristensen, *"Sobolev regularity for convex functionals on BD"*,
Calc. Var. Partial Differential Equations **58** (2019), Art. 56, Theorem 1.1. -/
megatheorem gmeineder_kristensen_bd_bmo_sobolev_regularity
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ μ_n p : ℝ, 1 < μ_n ∧ μ_n < 2 ∧ 1 < p ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin n))),
        Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
          (EuclideanSpace ℝ (Fin (n - 1))) →
        ∀ {f : SymmMat n → ℝ} {c₁ c₂ μ : ℝ},
          ContDiff ℝ 2 f →
          ConvexOn ℝ Set.univ f →
          HasLinearGrowth f c₁ c₂ →
          IsMuElliptic f μ →
          μ ≤ μ_n →
        ∀ {u₀ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
          MemLD volume Ω u₀ →
          u ∈ generalizedSymmMinima f Ω u₀ →
          MemBMOLoc volume Ω u →
          MemW1pLoc volume Ω (ENNReal.ofReal p) u

/-- **Gmeineder–Kristensen `BMO_loc` Sobolev regularity for `IsBDSymmMinimizer`.** Rewrites
`PaperLib.MeasureTheory.gmeineder_kristensen_bd_bmo_sobolev_regularity` in terms of
`TauCeti.IsBDSymmMinimizer` via `TauCeti.isBDSymmMinimizer_iff_mem_generalizedSymmMinima`. -/
@[megatheorem_corollary]
theorem gmeineder_kristensen_bd_bmo_sobolev_regularity_isBDSymmMinimizer
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ μ_n p : ℝ, 1 < μ_n ∧ μ_n < 2 ∧ 1 < p ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin n))),
        Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
          (EuclideanSpace ℝ (Fin (n - 1))) →
        ∀ {f : SymmMat n → ℝ} {c₁ c₂ μ : ℝ},
          ContDiff ℝ 2 f →
          ConvexOn ℝ Set.univ f →
          HasLinearGrowth f c₁ c₂ →
          IsMuElliptic f μ →
          μ ≤ μ_n →
        ∀ {u₀ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
          MemLD volume Ω u₀ →
          IsBDSymmMinimizer f Ω u₀ u →
          MemBMOLoc volume Ω u →
          MemW1pLoc volume Ω (ENNReal.ofReal p) u := by
  obtain ⟨μ_n, p, hμ1, hμ2, hp, hreg⟩ :=
    gmeineder_kristensen_bd_bmo_sobolev_regularity hn
  exact ⟨μ_n, p, hμ1, hμ2, hp,
    fun Ω hΩ_bdd hΩ_lip {f c₁ c₂ μ} hf_c2 hf_conv hf_lg hf_mu hμ_le {u₀ u} hu₀ hu_min hbmo ↦
      hreg Ω hΩ_bdd hΩ_lip hf_c2 hf_conv hf_lg hf_mu hμ_le hu₀
        ((isBDSymmMinimizer_iff_mem_generalizedSymmMinima f hu₀).1 hu_min) hbmo⟩

/-! ### Section 4: Base Case and Hypothesis-Sharpness Counterexamples (under standard Lean axioms)
-/

section BaseCaseAndSharpness

/-! #### 4(a): Linear maps on the open unit ball -/

private lemma hasWeakSymmGradOn_and_memLD_linear_unitBall {n : ℕ}
    (A₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    HasWeakSymmGradOn volume ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ (fun x ↦ A₀ x)
        (fun _ ↦ TauCeti.PDE.symmPartOp A₀) ∧
      MemLD volume ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ (fun x ↦ A₀ x) := by
  set Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hweak : HasWeakSymmGradOn volume Ω (fun x ↦ A₀ x) (fun _ ↦ TauCeti.PDE.symmPartOp A₀) := by
    have h1 := hasWeakSymmGradOn_of_contDiffOn (μ := volume) (Ω := Ω)
      (A₀.contDiff.contDiffOn (n := 1))
    rwa [show (fun x ↦ TauCeti.PDE.symmPartOp (fderiv ℝ (A₀ : _ → _) x)) =
      fun _ ↦ TauCeti.PDE.symmPartOp A₀ from funext fun x ↦ by rw [A₀.fderiv]] at h1
  exact ⟨hweak, memLD_iff.2 ⟨(A₀.continuous.continuousOn.integrableOn_compact
    (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall,
    _, integrableOn_const (hs := measure_ball_lt_top.ne), hweak⟩⟩

private lemma memBMOLoc_of_continuous_on_unitBall {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hu : Continuous u)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖u x‖ ≤ M) :
    MemBMOLoc volume ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u := by
  set B := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
  set Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨B, Metric.isOpen_ball⟩
  let ub : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := B.indicator u
  have hub_lp : MemLp ub ∞ volume := memLp_top_of_bound
    (hu.aestronglyMeasurable.indicator measurableSet_ball) M
    (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ B
      · simpa [ub, hx] using hM x hx
      · simpa [ub, hx] using hM0)
  have hub_bmo : MemBMO ub volume := hub_lp.memBMO
  refine (memBMOLoc_iff volume Ω u).2 ⟨hu.locallyIntegrable.locallyIntegrableOn Ω, fun K _ hKΩ ↦ ?_⟩
  refine (?_ : bmoOnSeminorm volume K u ≤ bmoSeminorm ub volume).trans_lt hub_bmo.bmoSeminorm_lt_top
  rw [bmoOnSeminorm_def]
  refine iSup_le fun c ↦ iSup_le fun r ↦ iSup_le fun hcr ↦ ?_
  have hsub : Metric.ball c r ⊆ B := hcr.trans hKΩ
  have havg : (⨍ z in Metric.ball c r, u z ∂volume) = ⨍ z in Metric.ball c r, ub z ∂volume :=
    setAverage_congr_fun measurableSet_ball
      (Eventually.of_forall fun z hz ↦ (Set.indicator_of_mem (hsub hz) u).symm)
  have hlavg : (⨍⁻ y in Metric.ball c r, ‖u y - ⨍ z in Metric.ball c r, u z ∂volume‖ₑ ∂volume) =
      ⨍⁻ y in Metric.ball c r, ‖ub y - ⨍ z in Metric.ball c r, ub z ∂volume‖ₑ ∂volume := by
    rw [havg]
    exact setLAverage_congr_fun measurableSet_ball fun y hy ↦ by
      change ‖u y - _‖ₑ = ‖B.indicator u y - _‖ₑ
      rw [Set.indicator_of_mem (hsub hy)]
  rw [hlavg]
  exact setLAverage_enorm_sub_setAverage_le_bmoSeminorm ub volume c r

/-- **Simultaneous verification of all `BD` regularity hypotheses and conclusions on linear
maps.** On the open unit ball `Ω = B(0, 1) ⊆ ℝⁿ` (`n ≥ 2`), for every subquadratic exponent
`μ ∈ (1, 2)` and continuous linear operator `A₀ : ℝⁿ →L[ℝ] ℝⁿ`, the model `μ`-elliptic integrand
`f = modelMuEllipticIntegrand μ` and linear field `u(x) = A₀ x` satisfy all domain, integrand,
minimality, `BMO_loc`, interior zero-excess, `C^{1, α}`, and `W^{1, p}_loc` properties under
standard Lean axioms. -/
theorem linear_bd_regularity_and_sobolev_unitBall
    {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} (hμ1 : 1 < μ) (hμ2 : μ < 2)
    (A₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let f : SymmMat n → ℝ := modelMuEllipticIntegrand μ
    let u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ A₀ x
    Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
        (EuclideanSpace ℝ (Fin (n - 1))) ∧
      ContDiff ℝ 2 f ∧
      ConvexOn ℝ Set.univ f ∧
      HasLinearGrowth f (1 / 2) 1 ∧
      IsMuElliptic f μ ∧
      MemLD volume Ω u ∧
      IsBDSymmMinimizer f Ω u u ∧
      u ∈ generalizedSymmMinima f Ω u ∧
      MemBMOLoc volume Ω u ∧
      (∀ x ∈ Ω,
        HasZeroBDExcessAt Ω u x (symmPartToSymmMat n A₀) ∧
          IsPosDefSymmHessianAt f (symmPartToSymmMat n A₀) ∧
          ∃ r > 0, Metric.ball x r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
            DifferentiableOn ℝ u (Metric.ball x r) ∧
            ∀ α : ℝ≥0, 0 < α → α < 1 →
              HolderOnWith 0 α (fderiv ℝ u) (Metric.ball x r)) ∧
      (∀ p : ℝ, 1 ≤ p → MemW1pLoc volume Ω (ENNReal.ofReal p) u) := by
  dsimp only
  set Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  set f : SymmMat n → ℝ := modelMuEllipticIntegrand μ
  set u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ A₀ x
  have hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) := Metric.isBounded_ball
  have hΩ_lip : (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (n - 1))) :=
    isLipschitzDomain_euclideanBall (Nat.one_le_of_lt hn) 0 zero_lt_one
  have hf_c2 : ContDiff ℝ 2 f := (contDiff_modelMuEllipticIntegrand μ).of_le (by simp)
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_modelMuEllipticIntegrand hμ1
  have hf_lg : HasLinearGrowth f (1 / 2) 1 := hasLinearGrowth_modelMuEllipticIntegrand hμ1
  have hf_mu : IsMuElliptic f μ :=
    (isMuEllipticWith_modelMuEllipticIntegrand_of_le_two hμ1 hμ2.le).isMuElliptic
  obtain ⟨hu_weak, hu_LD⟩ := hasWeakSymmGradOn_and_memLD_linear_unitBall A₀
  have hu_min : IsBDSymmMinimizer f Ω u u := isBDSymmMinimizer_linear hΩ_bdd A₀ hf_conv hf_lg
  have hu_gm : u ∈ generalizedSymmMinima f Ω u :=
    linear_mem_generalizedSymmMinima hΩ_bdd A₀ hf_conv hf_lg
  have hu_bmo : MemBMOLoc volume Ω u :=
    memBMOLoc_of_continuous_on_unitBall A₀.continuous (norm_nonneg A₀) fun x hx ↦ by
      have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
      exact (A₀.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg A₀) hx1.le)
  have hS_A₀ : symmPartToSymmMat n (TauCeti.PDE.symmPartOp A₀) = symmPartToSymmMat n A₀ := by
    ext ⟨i, j⟩
    rw [symmPartToSymmMat_apply, symmPartOp_of_adjoint_eq (adjoint_symmPartOp A₀),
      symmPartToSymmMat_apply]
  have hdens_ae : MeasureTheory.symmDerivDensity Ω u =ᵐ[volume.restrict Ω]
      fun _ ↦ symmPartToSymmMat n A₀ := by
    filter_upwards [MeasureTheory.symmDerivDensity_ae_eq_of_memLD hu_LD,
      weakSymmGrad_ae_eq hu_weak] with y hy₁ hy₂
    rw [hy₁, hy₂, hS_A₀]
  have hsing_zero : MeasureTheory.symmDerivSingularVar Ω u = 0 :=
    MeasureTheory.symmDerivSingularVar_eq_zero_of_memLD hu_LD
  have hfd : fderiv ℝ u = fun _ ↦ A₀ := funext fun _ ↦ A₀.fderiv
  have hint_pt : ∀ x ∈ Ω,
      HasZeroBDExcessAt Ω u x (symmPartToSymmMat n A₀) ∧
        IsPosDefSymmHessianAt f (symmPartToSymmMat n A₀) ∧
        ∃ r > 0, Metric.ball x r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
          DifferentiableOn ℝ u (Metric.ball x r) ∧
          ∀ α : ℝ≥0, 0 < α → α < 1 →
            HolderOnWith 0 α (fderiv ℝ u) (Metric.ball x r) := by
    intro x hx
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
    have hexcess : HasZeroBDExcessAt Ω u x (symmPartToSymmMat n A₀) := by
      rw [hasZeroBDExcessAt_iff, hsing_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr] with R hR
      have hsub : Metric.ball x R ⊆ Ω := (Metric.ball_subset_ball hR.2.le).trans hrΩ
      have hae_ball := ae_restrict_of_ae_restrict_of_subset hsub hdens_ae
      have hlavg : (⨍⁻ y in Metric.ball x R,
          ENNReal.ofReal ‖MeasureTheory.symmDerivDensity Ω u y - symmPartToSymmMat n A₀‖
            ∂volume) = 0 := by
        rw [setLAverage_eq, lintegral_congr_ae (g := fun _ ↦ (0 : ℝ≥0∞))
          (hae_ball.mono fun y hy ↦ by rw [hy, sub_self, norm_zero, ENNReal.ofReal_zero]),
          lintegral_zero, ENNReal.zero_div]
      rw [hlavg]
      simp
    exact ⟨hexcess, hf_mu.isPosDefSymmHessianAt _, r, hr, hrΩ,
      A₀.differentiable.differentiableOn, fun α _ _ ↦ by
        rw [hfd]; exact HolderWith.const.holderOnWith _⟩
  have hw1p : ∀ p : ℝ, 1 ≤ p → MemW1pLoc volume Ω (ENNReal.ofReal p) u := fun p _ ↦ by
    have hu_fderiv : HasWeakFDerivOn volume Ω u (fun _ ↦ A₀) := by
      have h1 := hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := Ω) (u := u)
        (hfd.symm ▸ locallyIntegrableOn_const A₀) (fun y _ ↦ A₀.differentiableAt)
      rwa [hfd] at h1
    refine (memW1pLoc_iff volume Ω (ENNReal.ofReal p) u).2 ⟨fun _ ↦ A₀, hu_fderiv,
      fun K hK hKΩ ↦ ?_⟩
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    have htop : MemLp u ∞ (volume.restrict K) := memLp_top_of_bound
      A₀.continuous.aestronglyMeasurable ‖A₀‖
      ((ae_restrict_mem hK.measurableSet).mono fun y hy ↦ by
        have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := hKΩ hy
        have hy1 : ‖y‖ < 1 := by simpa [Metric.mem_ball] using hy_ball
        exact (A₀.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg A₀) hy1.le))
    exact ⟨htop.mono_exponent le_top, memLp_const A₀⟩
  exact ⟨hΩ_bdd, hΩ_lip, hf_c2, hf_conv, hf_lg, hf_mu, hu_LD, hu_min, hu_gm, hu_bmo, hint_pt, hw1p⟩

/-! #### 4(b): Sharpness of `IsPosDefSymmHessianAt` for `C^{1, α}` partial regularity -/

/-- Glues `0` on `(-∞, 0]` with a differentiable function `G` on `(0, ∞)` satisfying `G 0 = 0` and
right derivative `0` at `0`. -/
private lemma hasDerivAt_ite_nonpos {G G' : ℝ → ℝ} (hG0 : G 0 = 0)
    (hG : ∀ s > 0, HasDerivAt G (G' s) s) (hG_at0 : HasDerivWithinAt G 0 (Ici 0) 0) :
    ∀ s : ℝ, HasDerivAt (fun t ↦ if t ≤ 0 then 0 else G t)
      (if s ≤ 0 then 0 else G' s) s := by
  intro s
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · simp only [hs.le, ↓reduceIte]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with t ht
    simp [ht.le]
  · simp only [le_refl, ↓reduceIte]
    have hleft : HasDerivWithinAt (fun t : ℝ ↦ if t ≤ 0 then 0 else G t) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)).congr (fun t ht ↦ by simp [mem_Iic.1 ht])
        (by simp)
    have hright : HasDerivWithinAt (fun t : ℝ ↦ if t ≤ 0 then 0 else G t) 0 (Ici 0) 0 :=
      hG_at0.congr (fun t ht ↦ by
        rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | hpos
        · simp [hG0]
        · simp [hpos.not_ge]) (by simp [hG0])
    have hunion := hleft.union hright
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · simp only [hs.not_ge, ↓reduceIte]
    refine (hG s hs).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with t ht
    simp [not_le.2 ht]

/-- One-sided `C²` ramp `s ↦ if s ≤ 0 then 0 else s - arctan s`. -/
private def arctanRamp (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else s - Real.arctan s

private def arctanRampDeriv1 (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else s ^ 2 / (1 + s ^ 2)

private def arctanRampDeriv2 (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else 2 * s / (1 + s ^ 2) ^ 2

private lemma hasDerivAt_arctanRamp (s : ℝ) :
    HasDerivAt arctanRamp (arctanRampDeriv1 s) s := by
  have hG : ∀ t : ℝ, HasDerivAt (fun x ↦ x - Real.arctan x) (t ^ 2 / (1 + t ^ 2)) t := fun t ↦ by
    have h := (hasDerivAt_id' t).sub (Real.hasDerivAt_arctan t)
    convert h using 1
    have hden : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    rw [one_sub_div hden]; ring
  exact hasDerivAt_ite_nonpos (by simp) (fun t _ ↦ hG t)
    (by simpa using (hG 0).hasDerivWithinAt (s := Ici 0)) s

private lemma hasDerivAt_arctanRampDeriv1 (s : ℝ) :
    HasDerivAt arctanRampDeriv1 (arctanRampDeriv2 s) s := by
  have hG : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2 / (1 + x ^ 2))
      (2 * t / (1 + t ^ 2) ^ 2) t := fun t ↦ by
    have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (0 + 2 * t) t :=
      (hasDerivAt_const t (1 : ℝ)).add hnum
    have hne : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    convert hnum.div hden hne using 1
    ring
  exact hasDerivAt_ite_nonpos (by simp) (fun t _ ↦ hG t)
    (by simpa using (hG 0).hasDerivWithinAt (s := Ici 0)) s

open scoped ContDiff in
private lemma contDiff_two_arctanRamp : ContDiff ℝ 2 arctanRamp := by
  have hd1 : deriv arctanRamp = arctanRampDeriv1 :=
    funext fun s ↦ (hasDerivAt_arctanRamp s).deriv
  have hd2 : deriv arctanRampDeriv1 = arctanRampDeriv2 :=
    funext fun s ↦ (hasDerivAt_arctanRampDeriv1 s).deriv
  have hcont2 : Continuous arctanRampDeriv2 :=
    continuous_if_le continuous_id continuous_const
      (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).continuousOn
      ((continuous_const.mul continuous_id).div
        ((continuous_const.add (continuous_pow 2)).pow 2)
        fun x ↦ ne_of_gt (by positivity : (0 : ℝ) < (1 + x ^ 2) ^ 2)).continuousOn
      (fun x hx ↦ by rw [hx]; norm_num)
  have hc1 : ContDiff ℝ 1 arctanRampDeriv1 :=
    contDiff_one_iff_deriv.2 ⟨fun s ↦ (hasDerivAt_arctanRampDeriv1 s).differentiableAt,
      hd2 ▸ hcont2⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun s ↦ (hasDerivAt_arctanRamp s).differentiableAt, by simp, hd1 ▸ hc1⟩

private lemma convexOn_arctanRamp : ConvexOn ℝ Set.univ arctanRamp := by
  have hdiff : Differentiable ℝ arctanRamp := fun s ↦ (hasDerivAt_arctanRamp s).differentiableAt
  have hd1 : deriv arctanRamp = arctanRampDeriv1 :=
    funext fun s ↦ (hasDerivAt_arctanRamp s).deriv
  have hd2_nonneg : ∀ s : ℝ, 0 ≤ deriv arctanRampDeriv1 s := fun s ↦ by
    rw [(hasDerivAt_arctanRampDeriv1 s).deriv]
    unfold arctanRampDeriv2
    split_ifs with hs
    · exact le_rfl
    · have hpos : 0 < s := not_le.1 hs
      positivity
  have hmono : Monotone arctanRampDeriv1 :=
    monotone_of_deriv_nonneg (fun s ↦ (hasDerivAt_arctanRampDeriv1 s).differentiableAt) hd2_nonneg
  exact Monotone.convexOn_univ_of_deriv hdiff (hd1.symm ▸ hmono)

/-- Flat-zone radial integrand profile `r ↦ if r ≤ 1 then 0 else (r - 1) - arctan (r - 1)`. -/
private def flatArctanRad (r : ℝ) : ℝ :=
  if r ≤ 1 then 0 else (r - 1) - Real.arctan (r - 1)

private lemma flatArctanRad_abs_eq (t : ℝ) :
    flatArctanRad |t| = arctanRamp (t - 1) + arctanRamp (-t - 1) := by
  unfold flatArctanRad arctanRamp
  split_ifs with h1 h2 h3 h3 h2 h3 h3
  · ring
  · exfalso; linarith [abs_le.1 h1]
  · exfalso; linarith [abs_le.1 h1]
  · exfalso; linarith
  · exfalso; exact h1 (abs_le.2 ⟨by linarith, by linarith⟩)
  · rw [abs_of_neg (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring
  · exfalso; linarith

private lemma flatArctanRad_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ flatArctanRad r := by
  have heq : flatArctanRad |r| = flatArctanRad r := by rw [abs_of_nonneg hr]
  rw [← heq, flatArctanRad_abs_eq]
  have hnn : ∀ s : ℝ, 0 ≤ arctanRamp s := fun s ↦ by
    have hd : ∀ x : ℝ, 0 ≤ deriv arctanRamp x := fun x ↦ by
      rw [(hasDerivAt_arctanRamp x).deriv]
      unfold arctanRampDeriv1
      split_ifs <;> positivity
    have hm := monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_arctanRamp x).differentiableAt) hd
    rcases le_or_gt s 0 with hs | hs
    · simp [arctanRamp, hs]
    · simpa [arctanRamp] using hm hs.le
  exact add_nonneg (hnn _) (hnn _)

/-- Linear isometry equivalence `SymmMat 1 ≃ₗᵢ[ℝ] ℝ` given by reading the `(0, 0)` matrix entry. -/
private def symmMatOneLIE : SymmMat 1 ≃ₗᵢ[ℝ] ℝ where
  toFun Z := (Z : EuclideanSpace ℝ (Fin 1 × Fin 1)) (0, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := ⟨WithLp.toLp 2 (fun _ ↦ t), mem_symmMat_iff.2 fun _ _ ↦ rfl⟩
  left_inv Z := Subtype.ext <| PiLp.ext fun ⟨i, j⟩ ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  right_inv _ := rfl
  norm_map' Z := by
    change ‖(Z : EuclideanSpace ℝ (Fin 1 × Fin 1)) (0, 0)‖ =
      ‖(Z : EuclideanSpace ℝ (Fin 1 × Fin 1))‖
    rw [← sq_eq_sq₀ (by positivity) (by positivity), PiLp.norm_sq_eq_of_L2,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]

/-- Flat-zone 1D integrand `Z ↦ 3 + flatArctanRad ‖Z‖` on `SymmMat 1`. -/
private def flatZoneIntegrand (Z : SymmMat 1) : ℝ :=
  3 + flatArctanRad ‖Z‖

private lemma flatZoneIntegrand_props :
    ContDiff ℝ 2 flatZoneIntegrand ∧
      ConvexOn ℝ Set.univ flatZoneIntegrand ∧
      HasLinearGrowth flatZoneIntegrand 1 4 ∧
      (∀ Z : SymmMat 1, 3 ≤ flatZoneIntegrand Z) ∧
      (∀ Z : SymmMat 1, ‖Z‖ ≤ 1 → flatZoneIntegrand Z = 3) ∧
      (∀ Z : SymmMat 1, ‖Z‖ < 1 → ¬ IsPosDefSymmHessianAt flatZoneIntegrand Z) := by
  let φ : ℝ → ℝ := fun t ↦ 3 + arctanRamp (t - 1) + arctanRamp (-t - 1)
  have hf_eq : flatZoneIntegrand = φ ∘ symmMatOneLIE := by
    funext Z
    simp only [flatZoneIntegrand, φ, Function.comp_apply, ← symmMatOneLIE.norm_map Z,
      Real.norm_eq_abs, flatArctanRad_abs_eq, add_assoc]
  have hφ_c2 : ContDiff ℝ 2 φ :=
    (contDiff_const.add (contDiff_two_arctanRamp.comp (contDiff_id.sub contDiff_const))).add
      (contDiff_two_arctanRamp.comp (contDiff_id.neg.sub contDiff_const))
  have hf_c2 : ContDiff ℝ 2 flatZoneIntegrand :=
    hf_eq ▸ hφ_c2.comp symmMatOneLIE.toContinuousLinearEquiv.contDiff
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    have hc1 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ arctanRamp (t - 1)) :=
      ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
        have heq : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by
          calc a * x + b * y - 1 = a * x + b * y - (a + b) := by rw [hab]
            _ = a * (x - 1) + b * (y - 1) := by ring
        have hxy := convexOn_arctanRamp.2 (mem_univ (x - 1)) (mem_univ (y - 1)) ha hb hab
        simpa only [smul_eq_mul, heq] using hxy⟩
    have hc2 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ arctanRamp (-t - 1)) :=
      ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
        have heq : -(a * x + b * y) - 1 = a * (-x - 1) + b * (-y - 1) := by
          calc -(a * x + b * y) - 1 = -(a * x + b * y) - (a + b) := by rw [hab]
            _ = a * (-x - 1) + b * (-y - 1) := by ring
        have hxy := convexOn_arctanRamp.2 (mem_univ (-x - 1)) (mem_univ (-y - 1)) ha hb hab
        simpa only [smul_eq_mul, heq] using hxy⟩
    exact ((convexOn_const (3 : ℝ) convex_univ).add hc1).add hc2
  have hf_conv : ConvexOn ℝ Set.univ flatZoneIntegrand :=
    hf_eq ▸ hφ_conv.comp_linearMap symmMatOneLIE.toLinearMap
  have hf_lg : HasLinearGrowth flatZoneIntegrand 1 4 := by
    refine ⟨zero_lt_one, by norm_num, fun Z ↦ ?_⟩
    set r := ‖Z‖
    have hr : 0 ≤ r := norm_nonneg Z
    simp only [flatZoneIntegrand, flatArctanRad]
    split_ifs with hr1
    · exact ⟨by linarith, by linarith⟩
    · have hs : 0 < r - 1 := sub_pos.2 (not_le.1 hr1)
      have hat_pos : 0 < Real.arctan (r - 1) := Real.arctan_pos.2 hs
      have hat_le : Real.arctan (r - 1) ≤ 2 :=
        (Real.arctan_lt_pi_div_two (r - 1)).le.trans (by linarith [Real.pi_le_four])
      exact ⟨by linarith, by linarith⟩
  have hf_ge_three : ∀ Z : SymmMat 1, 3 ≤ flatZoneIntegrand Z := fun Z ↦ by
    dsimp only [flatZoneIntegrand]
    linarith [flatArctanRad_nonneg (norm_nonneg Z)]
  have hf_eq_three : ∀ Z : SymmMat 1, ‖Z‖ ≤ 1 → flatZoneIntegrand Z = 3 := fun Z hZ ↦ by
    have hZ' : ‖(Z : EuclideanSpace ℝ (Fin 1 × Fin 1))‖ ≤ 1 := hZ
    dsimp only [flatZoneIntegrand, flatArctanRad]
    simp [hZ']
  have hnot_pd : ∀ Z : SymmMat 1, ‖Z‖ < 1 → ¬ IsPosDefSymmHessianAt flatZoneIntegrand Z := by
    intro Z₀ hZ₀
    rw [isPosDefSymmHessianAt_iff]
    push Not
    let A : SymmMat 1 := symmMatOneLIE.symm 1
    have hA : A ≠ 0 := by
      intro h0; have := congrArg symmMatOneLIE h0; simp [A] at this
    have hZ₀_mem : Z₀ ∈ Metric.ball (0 : SymmMat 1) 1 := by simpa [Metric.mem_ball] using hZ₀
    have hfd1_ball : ∀ Z ∈ Metric.ball (0 : SymmMat 1) 1, fderiv ℝ flatZoneIntegrand Z = 0 := by
      intro Z hZ
      have hloc : flatZoneIntegrand =ᶠ[𝓝 Z] fun _ ↦ (3 : ℝ) :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hZ) fun W hW ↦ by
          rw [Metric.mem_ball, dist_zero_right] at hW
          exact hf_eq_three W hW.le
      rw [hloc.fderiv_eq, fderiv_const_apply]
    have hfd1_ev : fderiv ℝ flatZoneIntegrand =ᶠ[𝓝 Z₀] fun _ ↦ (0 : SymmMat 1 →L[ℝ] ℝ) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hZ₀_mem) hfd1_ball
    have hfd2 : fderiv ℝ (fderiv ℝ flatZoneIntegrand) Z₀ = 0 := by
      rw [hfd1_ev.fderiv_eq, fderiv_const_apply]
    exact ⟨A, hA, by simp [hfd2]⟩
  exact ⟨hf_c2, hf_conv, hf_lg, hf_ge_three, hf_eq_three, hnot_pd⟩

private lemma isBDSymmMinimizer_flatZoneIntegrand_of_ae_norm_le_one
    {u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hu_LD : MemLD volume ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u)
    (hnorm_le : ∀ᵐ x ∂volume.restrict
        (⟨Metric.ball 0 1, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 1))),
      ‖symmPartToSymmMat 1
        (weakSymmGrad volume ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u x)‖ ≤ 1) :
    IsBDSymmMinimizer flatZoneIntegrand ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u u := by
  set Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  obtain ⟨_, hf_conv, hf_lg, hf_ge_three, hf_eq_three, _⟩ := flatZoneIntegrand_props
  have hu_f_eq : symmMatFunctional flatZoneIntegrand Ω u =
      3 * Measure.real volume (Ω : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [symmMatFunctional_def]
    have hae : (fun x ↦ flatZoneIntegrand
          (symmPartToSymmMat 1 (weakSymmGrad volume Ω u x))) =ᵐ[volume.restrict Ω]
        fun _ ↦ (3 : ℝ) :=
      hnorm_le.mono fun _ hx ↦ hf_eq_three _ hx
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_comm]
  have hu_le_dir : ∀ w ∈ dirichletSymmClass Ω u,
      symmMatFunctional flatZoneIntegrand Ω u ≤ symmMatFunctional flatZoneIntegrand Ω w := by
    intro w hw
    have hw_LD := memLD_of_mem_dirichletSymmClass hu_LD hw
    have hw_S := (symmPartToSymmMat 1).integrable_comp (integrableOn_weakSymmGrad hw_LD)
    have hw_f_int : IntegrableOn
        (fun x ↦ flatZoneIntegrand (symmPartToSymmMat 1 (weakSymmGrad volume Ω w x))) Ω volume := by
      refine (((integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).add
          hw_S.norm).const_mul 4).mono'
        ((hf_lg.continuous_of_convexOn hf_conv).comp_aestronglyMeasurable hw_S.aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_lg.nonneg _)]
      exact hf_lg.upper_bound _
    rw [hu_f_eq, symmMatFunctional_def]
    have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (3 : ℝ)) Ω volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using
      integral_mono hconst_int hw_f_int fun _ ↦ hf_ge_three _
  have hu_gm : u ∈ generalizedSymmMinima flatZoneIntegrand Ω u := by
    have hinf : (⨅ w ∈ dirichletSymmClass Ω u,
          ENNReal.ofReal (symmMatFunctional flatZoneIntegrand Ω w)) =
        ENNReal.ofReal (symmMatFunctional flatZoneIntegrand Ω u) :=
      le_antisymm (iInf₂_le u (self_mem_dirichletSymmClass Ω u))
        (le_iInf₂ fun w hw ↦ ENNReal.ofReal_le_ofReal (hu_le_dir w hw))
    exact mem_generalizedSymmMinima_iff.2 ⟨hu_LD.memBD, fun _ ↦ u,
      fun _ ↦ self_mem_dirichletSymmClass Ω u, by simp,
      by rw [hinf]; exact tendsto_const_nhds⟩
  exact (isBDSymmMinimizer_iff_mem_generalizedSymmMinima flatZoneIntegrand hu_LD).2 hu_gm

/-- One-sided `C¹` power `t ↦ if t ≤ 0 then 0 else t ^ (3 / 2)` used to build `|t| ^ (3 / 2)`. -/
private def rpowThreeHalvesPos (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t ^ ((3 : ℝ) / 2)

private def rpowThreeHalvesPosDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else ((3 : ℝ) / 2) * t ^ ((1 : ℝ) / 2)

private lemma hasDerivAt_rpowThreeHalvesPos (t : ℝ) :
    HasDerivAt rpowThreeHalvesPos (rpowThreeHalvesPosDeriv t) t := by
  have hall : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ ((3 : ℝ) / 2))
      (((3 : ℝ) / 2) * s ^ ((1 : ℝ) / 2)) s := fun s ↦ by
    have h := Real.hasDerivAt_rpow_const (x := s) (p := (3 : ℝ) / 2) (Or.inr (by norm_num))
    convert h using 1
    norm_num
  have hat0 : HasDerivWithinAt (fun x : ℝ ↦ x ^ ((3 : ℝ) / 2)) 0 (Ici 0) 0 := by
    simpa using (hall 0).hasDerivWithinAt (s := Ici 0)
  exact hasDerivAt_ite_nonpos (by norm_num) (fun s _ ↦ hall s) hat0 t

private lemma contDiff_one_rpowThreeHalvesPos : ContDiff ℝ 1 rpowThreeHalvesPos := by
  have hd : deriv rpowThreeHalvesPos = rpowThreeHalvesPosDeriv :=
    funext fun t ↦ (hasDerivAt_rpowThreeHalvesPos t).deriv
  have hcont : Continuous rpowThreeHalvesPosDeriv :=
    continuous_if_le continuous_id continuous_const
      (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).continuousOn
      (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).continuousOn
      (fun x hx ↦ by rw [hx]; norm_num)
  exact contDiff_one_iff_deriv.2
    ⟨fun t ↦ (hasDerivAt_rpowThreeHalvesPos t).differentiableAt, hd ▸ hcont⟩

private lemma abs_rpow_three_halves_eq (t : ℝ) :
    |t| ^ ((3 : ℝ) / 2) = rpowThreeHalvesPos t + rpowThreeHalvesPos (-t) := by
  unfold rpowThreeHalvesPos
  split_ifs with h1 h2 h2
  · have ht0 : t = 0 := by linarith
    subst ht0; norm_num
  · have ht_neg : t < 0 := lt_of_le_of_ne h1 (by intro h0; subst h0; exact h2 (by norm_num))
    rw [abs_of_neg ht_neg, zero_add]
  · rw [abs_of_pos (not_le.1 h1), add_zero]
  · exfalso; linarith

/-- Fractional `C^{1, 1/2}` displacement field `x ↦ ((1 / 4) * |x 0| ^ (3 / 2)) • e₀` on `ℝ¹`. -/
private def cuspDisplacement (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  ((1 / 4 : ℝ) * |x 0| ^ ((3 : ℝ) / 2)) • EuclideanSpace.single 0 1

private def cuspDisplacementDerivScalar (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (rpowThreeHalvesPosDeriv t - rpowThreeHalvesPosDeriv (-t))

private lemma cuspDisplacementDerivScalar_abs (t : ℝ) :
    |cuspDisplacementDerivScalar t| = (3 / 8 : ℝ) * |t| ^ ((1 : ℝ) / 2) := by
  unfold cuspDisplacementDerivScalar rpowThreeHalvesPosDeriv
  split_ifs with h1 h2 h2
  · have ht0 : t = 0 := by linarith
    subst ht0; norm_num
  · have ht_neg : t < 0 := lt_of_le_of_ne h1 (by intro h0; subst h0; exact h2 (by norm_num))
    have hnn : 0 ≤ (3 / 8 : ℝ) * (-t) ^ ((1 : ℝ) / 2) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
    rw [abs_of_neg ht_neg, show (1 / 4 : ℝ) * (0 - 3 / 2 * (-t) ^ ((1 : ℝ) / 2)) =
      -((3 / 8 : ℝ) * (-t) ^ ((1 : ℝ) / 2)) by ring, abs_neg, abs_of_nonneg hnn]
  · have ht_pos : 0 < t := not_le.1 h1
    have hnn : 0 ≤ (3 / 8 : ℝ) * t ^ ((1 : ℝ) / 2) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg ht_pos.le _)
    rw [abs_of_pos ht_pos, show (1 / 4 : ℝ) * (3 / 2 * t ^ ((1 : ℝ) / 2) - 0) =
      (3 / 8 : ℝ) * t ^ ((1 : ℝ) / 2) by ring, abs_of_nonneg hnn]
  · exfalso; linarith

private lemma contDiff_and_fderiv_cuspDisplacement :
    ContDiff ℝ 1 cuspDisplacement ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        fderiv ℝ cuspDisplacement x =
          cuspDisplacementDerivScalar (x 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        ‖symmPartToSymmMat 1 (TauCeti.PDE.symmPartOp (fderiv ℝ cuspDisplacement x))‖ =
          (3 / 8 : ℝ) * |x 0| ^ ((1 : ℝ) / 2)) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let h : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * |t| ^ ((3 : ℝ) / 2)
  have hh_eq : h = fun t ↦ (1 / 4 : ℝ) * (rpowThreeHalvesPos t + rpowThreeHalvesPos (-t)) :=
    funext fun t ↦ by dsimp only [h]; rw [abs_rpow_three_halves_eq]
  have hh_c1 : ContDiff ℝ 1 h := by
    rw [hh_eq]
    exact contDiff_const.mul
      (contDiff_one_rpowThreeHalvesPos.add (contDiff_one_rpowThreeHalvesPos.comp contDiff_neg))
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (cuspDisplacementDerivScalar t) t := fun t ↦ by
    rw [hh_eq]
    have h1 := hasDerivAt_rpowThreeHalvesPos t
    have h2 := (hasDerivAt_rpowThreeHalvesPos (-t)).comp t (hasDerivAt_neg t)
    have hsum := (h1.add h2).const_mul (1 / 4 : ℝ)
    rwa [show (1 / 4 : ℝ) * (rpowThreeHalvesPosDeriv t + rpowThreeHalvesPosDeriv (-t) * -1) =
      cuspDisplacementDerivScalar t by unfold cuspDisplacementDerivScalar; ring] at hsum
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let span₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := ContinuousLinearMap.toSpanSingleton ℝ e₀
  have hu_eq : cuspDisplacement = fun x ↦ span₀ (h (proj₀ x)) := rfl
  have hu_c1 : ContDiff ℝ 1 cuspDisplacement := by
    rw [hu_eq]; exact span₀.contDiff.comp (hh_c1.comp proj₀.contDiff)
  have hfd : ∀ x : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ cuspDisplacement x =
        cuspDisplacementDerivScalar (x 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
    fun x ↦ by
      have hd : HasFDerivAt cuspDisplacement
          ((span₀.comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (cuspDisplacementDerivScalar (proj₀ x)))).comp proj₀) x := by
        rw [hu_eq]
        exact span₀.hasFDerivAt.comp x
          (((hh_deriv (proj₀ x)).hasFDerivAt).comp x proj₀.hasFDerivAt)
      rw [hd.fderiv]
      ext v i
      rw [Subsingleton.elim i 0]
      change v 0 * cuspDisplacementDerivScalar (x 0) * e₀ 0 =
        cuspDisplacementDerivScalar (x 0) * v 0
      have he₀0 : e₀ 0 = 1 := by simp [e₀]
      rw [he₀0]; ring
  have hS_id : ‖symmPartToSymmMat 1 (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))‖ = 1 := by
    rw [← symmMatOneLIE.norm_map, Real.norm_eq_abs]
    have hval : symmMatOneLIE
        (symmPartToSymmMat 1 (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) = 1 := by
      change (symmPartToSymmMat 1
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))).1 (0, 0) = 1
      rw [symmPartToSymmMat_apply, TauCeti.PDE.inner_symmPartOp]
      simp; norm_num
    rw [hval, abs_one]
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖symmPartToSymmMat 1 (TauCeti.PDE.symmPartOp (fderiv ℝ cuspDisplacement x))‖ =
        (3 / 8 : ℝ) * |x 0| ^ ((1 : ℝ) / 2) := fun x ↦ by
    have hidem : symmPartToSymmMat 1 (TauCeti.PDE.symmPartOp (fderiv ℝ cuspDisplacement x)) =
        symmPartToSymmMat 1 (fderiv ℝ cuspDisplacement x) := by
      ext ⟨i, j⟩
      rw [symmPartToSymmMat_apply, symmPartOp_of_adjoint_eq (adjoint_symmPartOp _),
        symmPartToSymmMat_apply]
    rw [hidem, hfd x, map_smul, norm_smul, Real.norm_eq_abs, hS_id, mul_one,
      cuspDisplacementDerivScalar_abs]
  exact ⟨hu_c1, hfd, hnorm⟩

/-- **Sharpness of `IsPosDefSymmHessianAt` in
`anzellotti_giaquinta_gmeineder_bd_excess_regularity`.** On the one-dimensional unit ball
`Ω = B(0, 1) ⊆ ℝ¹`, there exist a `C²` globally convex integrand `f : SymmMat 1 → ℝ` with linear
growth (`c₁ = 1`, `c₂ = 4`) and a `C¹` field `u ∈ LD(Ω)` such that `u` is a `BD`-minimizer of
`relaxedSymmMatFunctional f Ω u` with zero `BD` excess at `(x, z) = (0, 0)`, `D²f(0)` vanishes
(`¬ IsPosDefSymmHessianAt f 0`), and `u` admits no differentiable a.e. representative with
`(3 / 4)`-Hölder derivative on any ball `B(0, r) ⊆ Ω`. -/
theorem exists_isBDSymmMinimizer_zeroExcess_not_holderC1_without_posDefHessian :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ (f : SymmMat 1 → ℝ) (u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin 1))).IsLipschitzDomain (EuclideanSpace ℝ (Fin 0)) ∧
      ContDiff ℝ 2 f ∧
      ConvexOn ℝ Set.univ f ∧
      HasLinearGrowth f 1 4 ∧
      MemLD volume Ω u ∧
      IsBDSymmMinimizer f Ω u u ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω ∧
      HasZeroBDExcessAt Ω u 0 0 ∧
      ¬ IsPosDefSymmHessianAt f 0 ∧
      ¬ ∃ r > 0, Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r ⊆
          (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
        ∃ v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
          u =ᵐ[volume.restrict (Metric.ball 0 r)] v ∧
          DifferentiableOn ℝ v (Metric.ball 0 r) ∧
          ∃ C : ℝ≥0, HolderOnWith C (3 / 4 : ℝ≥0) (fderiv ℝ v) (Metric.ball 0 r) := by
  dsimp only
  set Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  obtain ⟨hf_c2, hf_conv, hf_lg, _, _, hnot_pd⟩ := flatZoneIntegrand_props
  obtain ⟨hu_c1, hu_fderiv, hnorm_symm_u⟩ := contDiff_and_fderiv_cuspDisplacement
  have hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) := Metric.isBounded_ball
  have hΩ_lip : (Ω : Set (EuclideanSpace ℝ (Fin 1))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin 0)) := isLipschitzDomain_euclideanBall le_rfl 0 zero_lt_one
  have hu_weak : HasWeakSymmGradOn volume Ω cuspDisplacement
      (fun x ↦ TauCeti.PDE.symmPartOp (fderiv ℝ cuspDisplacement x)) :=
    hasWeakSymmGradOn_of_contDiffOn (μ := volume) (Ω := Ω) hu_c1.contDiffOn
  have hu_int : IntegrableOn cuspDisplacement Ω volume :=
    (hu_c1.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hGu_cont : Continuous (fun x ↦ TauCeti.PDE.symmPartOp (fderiv ℝ cuspDisplacement x)) :=
    TauCeti.PDE.continuous_symmPartOp.comp (hu_c1.continuous_fderiv one_ne_zero)
  have hGu_int : IntegrableOn (fun x ↦ TauCeti.PDE.symmPartOp (fderiv ℝ cuspDisplacement x))
      Ω volume :=
    (hGu_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hu_LD : MemLD volume Ω cuspDisplacement := memLD_iff.2 ⟨hu_int, _, hGu_int, hu_weak⟩
  have hu_ae_wsg := weakSymmGrad_ae_eq hu_weak
  have hu_norm_le : ∀ᵐ x ∂volume.restrict Ω,
      ‖symmPartToSymmMat 1 (weakSymmGrad volume Ω cuspDisplacement x)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hu_ae_wsg] with x hx hxw
    rw [hxw, hnorm_symm_u x]
    have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := hx
    have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx_ball
    have hx1 : |x 0| ≤ 1 := (Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x 0).trans hlt.le
    have hrp : |x 0| ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one (abs_nonneg _) hx1 (by norm_num)
    linarith
  have hu_min : IsBDSymmMinimizer flatZoneIntegrand Ω cuspDisplacement cuspDisplacement :=
    isBDSymmMinimizer_flatZoneIntegrand_of_ae_norm_le_one hu_LD hu_norm_le
  -- Zero excess at `(0, 0)`
  have hexcess : HasZeroBDExcessAt Ω cuspDisplacement 0 0 := by
    rw [hasZeroBDExcessAt_iff, MeasureTheory.symmDerivSingularVar_eq_zero_of_memLD hu_LD]
    have hdens_ae : MeasureTheory.symmDerivDensity Ω cuspDisplacement =ᵐ[volume.restrict Ω]
        fun x ↦ symmPartToSymmMat 1 (TauCeti.PDE.symmPartOp (fderiv ℝ cuspDisplacement x)) := by
      filter_upwards [MeasureTheory.symmDerivDensity_ae_eq_of_memLD hu_LD, hu_ae_wsg]
        with x hx₁ hx₂
      rw [hx₁, hx₂]
    have hup : Tendsto (fun R : ℝ ↦ ENNReal.ofReal ((3 / 8 : ℝ) * R ^ ((1 : ℝ) / 2)))
        (𝓝[>] 0) (𝓝 0) := by
      have hr : Tendsto (fun R : ℝ ↦ (3 / 8 : ℝ) * R ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
        have h0 := (Real.continuousAt_rpow_const (0 : ℝ) ((1 : ℝ) / 2)
          (Or.inr (by norm_num))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        rw [Real.zero_rpow (by norm_num)] at h0
        simpa using h0.const_mul (3 / 8 : ℝ)
      simpa using ENNReal.tendsto_ofReal hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with R hR
    set BR : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R
    have hsing0 : (0 : Measure (EuclideanSpace ℝ (Fin 1))) BR / volume BR = 0 := by simp
    rw [hsing0, add_zero]
    have hsub : BR ⊆ Ω := Metric.ball_subset_ball hR.2.le
    have hae_ball := ae_restrict_of_ae_restrict_of_subset hsub hdens_ae
    have hpt : ∀ᵐ y ∂volume.restrict BR,
        ENNReal.ofReal ‖MeasureTheory.symmDerivDensity Ω cuspDisplacement y - 0‖ ≤
          ENNReal.ofReal ((3 / 8 : ℝ) * R ^ ((1 : ℝ) / 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_ball, hae_ball] with y hy hy_eq
      rw [sub_zero, hy_eq, hnorm_symm_u y]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have hlt : ‖y‖ < R := by simpa [BR, Metric.mem_ball] using hy
      have hyR : |y 0| ≤ R := (Real.norm_eq_abs (y 0) ▸ PiLp.norm_apply_le y 0).trans hlt.le
      exact Real.rpow_le_rpow (abs_nonneg _) hyR (by norm_num)
    have hvol_pos : volume BR ≠ 0 := (Metric.measure_ball_pos volume 0 hR.1).ne'
    have hvol_lt : volume BR ≠ ∞ := measure_ball_lt_top.ne
    rw [setLAverage_eq]
    calc (∫⁻ y in BR,
          ENNReal.ofReal ‖MeasureTheory.symmDerivDensity Ω cuspDisplacement y - 0‖ ∂volume) /
            volume BR
        ≤ (∫⁻ _ in BR, ENNReal.ofReal ((3 / 8 : ℝ) * R ^ ((1 : ℝ) / 2)) ∂volume) / volume BR :=
          ENNReal.div_le_div_right (lintegral_mono_ae hpt) _
      _ = ENNReal.ofReal ((3 / 8 : ℝ) * R ^ ((1 : ℝ) / 2)) := by
          rw [setLIntegral_const, ENNReal.mul_div_cancel_right hvol_pos hvol_lt]
  -- Failure of `C^{1, 3/4}` regularity on every ball around `0`
  have hnot_holder : ¬ ∃ r > 0, Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      ∃ v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        cuspDisplacement =ᵐ[volume.restrict (Metric.ball 0 r)] v ∧
        DifferentiableOn ℝ v (Metric.ball 0 r) ∧
        ∃ C : ℝ≥0, HolderOnWith C (3 / 4 : ℝ≥0) (fderiv ℝ v) (Metric.ball 0 r) := by
    rintro ⟨r, hr, _, v, huv, hv_diff, C, hhold⟩
    set B := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r
    have heq_on : EqOn cuspDisplacement v B :=
      Measure.eqOn_open_of_ae_eq huv Metric.isOpen_ball hu_c1.continuous.continuousOn
        hv_diff.continuousOn
    have hfd_eq : ∀ y ∈ B, fderiv ℝ v y = fderiv ℝ cuspDisplacement y := fun y hy ↦
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy) heq_on).symm.fderiv_eq
    let δ : ℝ := (1 / (4 * ((C : ℝ) + 1))) ^ 4
    have hδ_pos : 0 < δ := by positivity
    let t : ℝ := min (r / 2) δ
    have ht_pos : 0 < t := lt_min (half_pos hr) hδ_pos
    have ht_lt_r : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have ht_le_δ : t ≤ δ := min_le_right _ _
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let yt : EuclideanSpace ℝ (Fin 1) := t • e₀
    have hyt_norm : ‖yt‖ = t := by simp [yt, e₀, norm_smul, abs_of_pos ht_pos]
    have hyt_mem : yt ∈ B := by simpa [B, Metric.mem_ball, hyt_norm] using ht_lt_r
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ B := Metric.mem_ball_self hr
    have hdist_le := hhold.dist_le hyt_mem h0_mem
    rw [hfd_eq yt hyt_mem, hfd_eq 0 h0_mem] at hdist_le
    have hfd0 : fderiv ℝ cuspDisplacement 0 = 0 := by
      ext v i
      simp [hu_fderiv 0, cuspDisplacementDerivScalar, rpowThreeHalvesPosDeriv]
    have hlow : (3 / 8 : ℝ) * t ^ ((1 : ℝ) / 2) ≤
        dist (fderiv ℝ cuspDisplacement yt) (fderiv ℝ cuspDisplacement 0) := by
      rw [hfd0, dist_zero_right]
      have heval : ‖fderiv ℝ cuspDisplacement yt e₀‖ ≤ ‖fderiv ℝ cuspDisplacement yt‖ := by
        simpa [e₀] using (fderiv ℝ cuspDisplacement yt).le_opNorm e₀
      have hval : ‖fderiv ℝ cuspDisplacement yt e₀‖ = (3 / 8 : ℝ) * t ^ ((1 : ℝ) / 2) := by
        have hyt0 : yt 0 = t := by simp [yt, e₀]
        have happ : fderiv ℝ cuspDisplacement yt e₀ = cuspDisplacementDerivScalar t • e₀ := by
          rw [hu_fderiv yt, hyt0]; simp
        rw [happ, norm_smul, Real.norm_eq_abs, cuspDisplacementDerivScalar_abs t,
          abs_of_pos ht_pos]
        simp [e₀]
      rwa [hval] at heval
    have hdist_yt : dist yt 0 = t := by rw [dist_zero_right, hyt_norm]
    have hcoe : ((3 / 4 : ℝ≥0) : ℝ) = (3 : ℝ) / 4 := by norm_num
    rw [hdist_yt, hcoe] at hdist_le
    have hcomb : (3 / 8 : ℝ) * t ^ ((1 : ℝ) / 2) ≤ (C : ℝ) * t ^ ((3 : ℝ) / 4) :=
      hlow.trans hdist_le
    have hsplit : t ^ ((3 : ℝ) / 4) = t ^ ((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    have ht12_pos : 0 < t ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos ht_pos _
    have hdiv : (3 / 8 : ℝ) ≤ (C : ℝ) * t ^ ((1 : ℝ) / 4) := by
      refine le_of_mul_le_mul_right ?_ ht12_pos
      calc (3 / 8 : ℝ) * t ^ ((1 : ℝ) / 2)
          ≤ (C : ℝ) * t ^ ((3 : ℝ) / 4) := hcomb
        _ = ((C : ℝ) * t ^ ((1 : ℝ) / 4)) * t ^ ((1 : ℝ) / 2) := by rw [hsplit]; ring
    have ht14_le : t ^ ((1 : ℝ) / 4) ≤ 1 / (4 * ((C : ℝ) + 1)) := by
      have hbase : 0 ≤ 1 / (4 * ((C : ℝ) + 1)) := by positivity
      calc t ^ ((1 : ℝ) / 4)
          ≤ δ ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow ht_pos.le ht_le_δ (by norm_num)
        _ = ((1 / (4 * ((C : ℝ) + 1))) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
            simp only [δ]; rw [← Real.rpow_natCast]; norm_num
        _ = 1 / (4 * ((C : ℝ) + 1)) := by
            rw [← Real.rpow_mul hbase]; norm_num
    have hup : (C : ℝ) * t ^ ((1 : ℝ) / 4) ≤ 1 / 4 := by
      have hC_nn : 0 ≤ (C : ℝ) := C.coe_nonneg
      have hden_pos : 0 < 4 * ((C : ℝ) + 1) := by positivity
      calc (C : ℝ) * t ^ ((1 : ℝ) / 4)
          ≤ (C : ℝ) * (1 / (4 * ((C : ℝ) + 1))) := mul_le_mul_of_nonneg_left ht14_le hC_nn
        _ = (C : ℝ) / (4 * ((C : ℝ) + 1)) := mul_one_div _ _
        _ ≤ 1 / 4 := by rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
    linarith
  exact ⟨flatZoneIntegrand, cuspDisplacement, hΩ_bdd, hΩ_lip, hf_c2, hf_conv, hf_lg, hu_LD,
    hu_min, Metric.mem_ball_self zero_lt_one, hexcess, hnot_pd 0 (by simp), hnot_holder⟩

private noncomputable def denseRatSeq (k : ℕ) : ℝ :=
  ((Classical.choose (exists_surjective_nat ℚ) k : ℚ) : ℝ)

private lemma denseRange_denseRatSeq : DenseRange denseRatSeq := by
  have hsurj := Classical.choose_spec (exists_surjective_nat ℚ)
  have heq : denseRatSeq = ((↑) : ℚ → ℝ) ∘ Classical.choose (exists_surjective_nat ℚ) := rfl
  rw [DenseRange, heq, Set.range_comp, hsurj.range_eq, Set.image_univ]
  exact Rat.denseRange_cast

private def shiftedAbsTerm (c t : ℝ) : ℝ := |t - c| - |c|

private lemma abs_shiftedAbsTerm_sub_le (c t₁ t₂ : ℝ) :
    |shiftedAbsTerm c t₁ - shiftedAbsTerm c t₂| ≤ |t₁ - t₂| := by
  dsimp only [shiftedAbsTerm]
  rw [show (|t₁ - c| - |c|) - (|t₂ - c| - |c|) = |t₁ - c| - |t₂ - c| by ring, abs_le]
  have h1 := abs_sub_abs_le_abs_sub (t₁ - c) (t₂ - c)
  have h2 := abs_sub_abs_le_abs_sub (t₂ - c) (t₁ - c)
  rw [show (t₁ - c) - (t₂ - c) = t₁ - t₂ by ring] at h1
  rw [show (t₂ - c) - (t₁ - c) = t₂ - t₁ by ring, abs_sub_comm t₂ t₁] at h2
  exact ⟨by linarith, h1⟩

private lemma abs_shiftedAbsTerm_le (c t : ℝ) : |shiftedAbsTerm c t| ≤ |t| := by
  simpa [shiftedAbsTerm] using abs_shiftedAbsTerm_sub_le c t 0

private lemma shiftedAbsTerm_symmDiff_nonneg (c t h : ℝ) :
    0 ≤ shiftedAbsTerm c (t + h) + shiftedAbsTerm c (t - h) - 2 * shiftedAbsTerm c t := by
  dsimp only [shiftedAbsTerm]
  have htri : 2 * |t - c| ≤ |(t + h) - c| + |(t - h) - c| := by
    calc 2 * |t - c| = |((t + h) - c) + ((t - h) - c)| := by
          rw [show ((t + h) - c) + ((t - h) - c) = 2 * (t - c) by ring, abs_mul]; norm_num
      _ ≤ |(t + h) - c| + |(t - h) - c| := abs_add_le _ _
  linarith

private lemma shiftedAbsTerm_symmDiff_self {h : ℝ} (hh : 0 ≤ h) (c : ℝ) :
    shiftedAbsTerm c (c + h) + shiftedAbsTerm c (c - h) - 2 * shiftedAbsTerm c c = 2 * h := by
  simp [shiftedAbsTerm, abs_of_nonneg hh]; ring

private lemma hasSum_creaseWeight : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) (1 / 2) := by
  have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) = fun k ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k :=
    funext fun k ↦ by rw [pow_add]; ring
  rw [heq]
  exact ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4)).trans_eq
    (by norm_num)

private lemma summable_creaseWeight : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) :=
  hasSum_creaseWeight.summable

private lemma tsum_creaseWeight : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2)) = 1 / 2 :=
  hasSum_creaseWeight.tsum_eq

private noncomputable def denseCreaseScalar (t : ℝ) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) * shiftedAbsTerm (denseRatSeq k) t

private lemma summable_denseCreaseTerm (t : ℝ) :
    Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) * shiftedAbsTerm (denseRatSeq k) t) :=
  Summable.of_norm_bounded (summable_creaseWeight.mul_right |t|) fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_shiftedAbsTerm_le _ _) (by positivity)

private lemma lipschitzWith_denseCreaseScalar : LipschitzWith (1 / 2 : ℝ≥0) denseCreaseScalar := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcoe, Real.dist_eq, Real.dist_eq]
  let dTerm : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2) *
    (shiftedAbsTerm (denseRatSeq k) t₁ - shiftedAbsTerm (denseRatSeq k) t₂)
  have hbound : ∀ k, ‖dTerm k‖ ≤ (1 / 2 : ℝ) ^ (k + 2) * |t₁ - t₂| := fun k ↦ by
    dsimp only [dTerm]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_shiftedAbsTerm_sub_le _ _ _) (by positivity)
  have hsum_norm : Summable (fun k ↦ ‖dTerm k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
      (summable_creaseWeight.mul_right |t₁ - t₂|)
  have hsub : denseCreaseScalar t₁ - denseCreaseScalar t₂ = ∑' k : ℕ, dTerm k := by
    rw [denseCreaseScalar, denseCreaseScalar,
      ← (summable_denseCreaseTerm t₁).tsum_sub (summable_denseCreaseTerm t₂)]
    congr 1; ext k; dsimp only [dTerm]; ring
  rw [hsub, ← Real.norm_eq_abs]
  calc ‖∑' k : ℕ, dTerm k‖ ≤ ∑' k : ℕ, ‖dTerm k‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) * |t₁ - t₂| :=
        hsum_norm.tsum_le_tsum hbound (summable_creaseWeight.mul_right |t₁ - t₂|)
    _ = (1 / 2) * |t₁ - t₂| := by rw [tsum_mul_right, tsum_creaseWeight]

private lemma not_differentiableAt_denseCreaseScalar (m : ℕ) :
    ¬ DifferentiableAt ℝ denseCreaseScalar (denseRatSeq m) := by
  intro hdiff
  set c := denseRatSeq m
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hdiff.hasDerivAt
  have hpos : Tendsto (fun h : ℝ ↦ h⁻¹ * (denseCreaseScalar (c + h) - denseCreaseScalar c))
      (𝓝[>] 0) (𝓝 (deriv denseCreaseScalar c)) := by
    simpa only [smul_eq_mul] using hslope.mono_left (nhdsGT_le_nhdsNE 0)
  have hneg0 : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hneg_map : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hneg0,
      Eventually.mono self_mem_nhdsWithin fun _ (hh : 0 < _) ↦ neg_ne_zero.2 hh.ne'⟩
  have hneg : Tendsto (fun h : ℝ ↦ (-h)⁻¹ * (denseCreaseScalar (c + -h) - denseCreaseScalar c))
      (𝓝[>] 0) (𝓝 (deriv denseCreaseScalar c)) := by
    simpa only [Function.comp_def, smul_eq_mul] using hslope.comp hneg_map
  let symmQuot : ℝ → ℝ := fun h ↦
    h⁻¹ * (denseCreaseScalar (c + h) + denseCreaseScalar (c - h) - 2 * denseCreaseScalar c)
  have hdiff_zero : Tendsto symmQuot (𝓝[>] 0) (𝓝 0) := by
    have hsub := hpos.sub hneg; rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    dsimp only [symmQuot]
    rw [show c + -h = c - h from (sub_eq_add_neg c h).symm]
    field_simp [hh.ne']; ring
  have hlow : ∀ᶠ h : ℝ in 𝓝[>] 0, 2 * (1 / 2 : ℝ) ^ (m + 2) ≤ symmQuot h := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    let g : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2) *
      (shiftedAbsTerm (denseRatSeq k) (c + h) + shiftedAbsTerm (denseRatSeq k) (c - h) -
        2 * shiftedAbsTerm (denseRatSeq k) c)
    have hg_sum : Summable g :=
      (((summable_denseCreaseTerm (c + h)).add (summable_denseCreaseTerm (c - h))).sub
        ((summable_denseCreaseTerm c).mul_left 2)).congr fun k ↦ by dsimp only [g]; ring
    have hg_eq : denseCreaseScalar (c + h) + denseCreaseScalar (c - h) - 2 * denseCreaseScalar c =
        ∑' k : ℕ, g k := by
      have h1 := (summable_denseCreaseTerm (c + h)).tsum_add (summable_denseCreaseTerm (c - h))
      have h2 := ((summable_denseCreaseTerm (c + h)).add
        (summable_denseCreaseTerm (c - h))).tsum_sub ((summable_denseCreaseTerm c).mul_left 2)
      rw [denseCreaseScalar, denseCreaseScalar, denseCreaseScalar, ← tsum_mul_left, ← h1, ← h2]
      congr 1; ext k; dsimp only [g]; ring
    have hle_m : g m ≤ ∑' k : ℕ, g k := hg_sum.le_tsum m fun k _ ↦
      mul_nonneg (by positivity) (shiftedAbsTerm_symmDiff_nonneg _ _ _)
    have hgm : g m = 2 * (1 / 2 : ℝ) ^ (m + 2) * h := by
      dsimp only [g]; rw [shiftedAbsTerm_symmDiff_self hh.le c]; ring
    dsimp only [symmQuot]; rw [hg_eq]
    calc 2 * (1 / 2 : ℝ) ^ (m + 2)
        = h⁻¹ * g m := by rw [hgm]; field_simp [hh.ne']
      _ ≤ h⁻¹ * ∑' k : ℕ, g k := mul_le_mul_of_nonneg_left hle_m (inv_nonneg.2 hh.le)
  have hle_zero : 2 * (1 / 2 : ℝ) ^ (m + 2) ≤ 0 := ge_of_tendsto hdiff_zero hlow
  have hpos_m : 0 < 2 * (1 / 2 : ℝ) ^ (m + 2) := by positivity
  linarith

private noncomputable def denseCreaseDisplacement
    (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  denseCreaseScalar (x 0) • EuclideanSpace.single 0 1

private lemma lipschitzWith_denseCreaseDisplacement :
    LipschitzWith (1 / 2 : ℝ≥0) denseCreaseDisplacement := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcoe, dist_eq_norm, dist_eq_norm]
  dsimp only [denseCreaseDisplacement]
  rw [← sub_smul, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, ← Real.dist_eq]
  calc dist (denseCreaseScalar (x 0)) (denseCreaseScalar (y 0))
      ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist (x 0) (y 0) :=
        lipschitzWith_denseCreaseScalar.dist_le_mul (x 0) (y 0)
    _ = (1 / 2) * ‖(x - y) 0‖ := by rw [hcoe, Real.dist_eq, ← Real.norm_eq_abs]; rfl
    _ ≤ (1 / 2) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) 0) (by norm_num)

/-- **Nowhere-regular `BD`-minimizer sharpness witness under standard Lean axioms.** On `Ω = B(0, 1)
  ⊆ ℝ¹`, there
exist a `C²` globally convex integrand `f : SymmMat 1 → ℝ` with linear growth (`c₁ = 1`, `c₂ = 4`)
and a `(1 / 2)`-Lipschitz field `u ∈ LD(Ω)` such that `u` is a `BD`-minimizer of
`relaxedSymmMatFunctional f Ω u`, `D²f(E^{ac} u(x))` vanishes (`¬ IsPosDefSymmHessianAt f ...`) for
Lebesgue-a.e. `x ∈ Ω`, and on every open ball `B(x, r) ⊆ Ω`, `u` admits no differentiable a.e.
representative. -/
theorem exists_isBDSymmMinimizer_nowhere_differentiable_without_posDefHessian :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ (f : SymmMat 1 → ℝ) (u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin 1))).IsLipschitzDomain (EuclideanSpace ℝ (Fin 0)) ∧
      ContDiff ℝ 2 f ∧ ConvexOn ℝ Set.univ f ∧ HasLinearGrowth f 1 4 ∧
      MemLD volume Ω u ∧ IsBDSymmMinimizer f Ω u u ∧
      (∀ᵐ x ∂volume.restrict Ω,
        ¬ IsPosDefSymmHessianAt f (MeasureTheory.symmDerivDensity Ω u x)) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), ∀ r > 0,
        Metric.ball x r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 1))) →
        ∀ v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
          u =ᵐ[volume.restrict (Metric.ball x r)] v →
          ¬ DifferentiableOn ℝ v (Metric.ball x r)) := by
  dsimp only
  set Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  set Ω₂ : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
  obtain ⟨hf_c2, hf_conv, hf_lg, _, _, hnot_pd⟩ := flatZoneIntegrand_props
  have hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) := Metric.isBounded_ball
  have hΩ_lip : (Ω : Set (EuclideanSpace ℝ (Fin 1))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin 0)) := isLipschitzDomain_euclideanBall le_rfl 0 zero_lt_one
  have hlip := lipschitzWith_denseCreaseDisplacement
  have hloc₂ : LocallyLipschitzOn Ω₂ denseCreaseDisplacement :=
    fun _ _ ↦ ⟨1 / 2, Set.univ, univ_mem, hlip.lipschitzOnWith⟩
  have hweak₂ : HasWeakFDerivOn volume Ω₂ denseCreaseDisplacement
      (fderiv ℝ denseCreaseDisplacement) := hloc₂.hasWeakFDerivOn_fderiv
  have hweak : HasWeakSymmGradOn volume Ω denseCreaseDisplacement
      (fun x ↦ TauCeti.PDE.symmPartOp (fderiv ℝ denseCreaseDisplacement x)) :=
    (hweak₂.mono (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2))).hasWeakSymmGradOn
  have hu_int : IntegrableOn denseCreaseDisplacement Ω volume :=
    (hlip.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hfd_int : IntegrableOn (fderiv ℝ denseCreaseDisplacement) Ω volume :=
    (hweak₂.locallyIntegrableOn_deriv.integrableOn_compact_subset
      (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hGu_int : IntegrableOn
      (fun x ↦ TauCeti.PDE.symmPartOp (fderiv ℝ denseCreaseDisplacement x)) Ω volume :=
    (hfd_int.norm.const_mul √(Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ)).mono'
      (TauCeti.PDE.continuous_symmPartOp.comp_aestronglyMeasurable hfd_int.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦
        (opNorm_le_hsNorm _).trans
          ((hsNorm_symmPartOp_le _).trans (hsNorm_le_sqrt_finrank_mul_opNorm _)))
  have hu_LD : MemLD volume Ω denseCreaseDisplacement :=
    memLD_iff.2 ⟨hu_int, _, hGu_int, hweak⟩
  have hnorm_pt : ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖symmPartToSymmMat 1 (TauCeti.PDE.symmPartOp (fderiv ℝ denseCreaseDisplacement x))‖ ≤
        1 / 2 := fun x ↦ by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
    calc ‖symmPartToSymmMat 1 (TauCeti.PDE.symmPartOp (fderiv ℝ denseCreaseDisplacement x))‖
        = hsNorm (TauCeti.PDE.symmPartOp
            (TauCeti.PDE.symmPartOp (fderiv ℝ denseCreaseDisplacement x))) :=
          norm_symmPartToSymmMat 1 _
      _ ≤ hsNorm (TauCeti.PDE.symmPartOp (fderiv ℝ denseCreaseDisplacement x)) :=
          hsNorm_symmPartOp_le _
      _ ≤ hsNorm (fderiv ℝ denseCreaseDisplacement x) := hsNorm_symmPartOp_le _
      _ ≤ √(Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) *
            ‖fderiv ℝ denseCreaseDisplacement x‖ := hsNorm_le_sqrt_finrank_mul_opNorm _
      _ = ‖fderiv ℝ denseCreaseDisplacement x‖ := by rw [hfin]; simp
      _ ≤ 1 / 2 := by simpa using norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)
  have hae_half : ∀ᵐ x ∂volume.restrict Ω,
      ‖symmPartToSymmMat 1 (weakSymmGrad volume Ω denseCreaseDisplacement x)‖ ≤ 1 / 2 := by
    filter_upwards [weakSymmGrad_ae_eq hweak] with x hx; rw [hx]; exact hnorm_pt x
  have hu_min : IsBDSymmMinimizer flatZoneIntegrand Ω
      denseCreaseDisplacement denseCreaseDisplacement :=
    isBDSymmMinimizer_flatZoneIntegrand_of_ae_norm_le_one hu_LD
      (hae_half.mono fun _ hx ↦ hx.trans (by norm_num))
  have hae_not_pd : ∀ᵐ x ∂volume.restrict Ω,
      ¬ IsPosDefSymmHessianAt flatZoneIntegrand
        (MeasureTheory.symmDerivDensity Ω denseCreaseDisplacement x) := by
    filter_upwards [MeasureTheory.symmDerivDensity_ae_eq_of_memLD hu_LD, hae_half] with x hx₁ hx₂
    rw [hx₁]; exact hnot_pd _ (hx₂.trans_lt (by norm_num))
  refine ⟨flatZoneIntegrand, denseCreaseDisplacement, hΩ_bdd, hΩ_lip, hf_c2, hf_conv, hf_lg, hu_LD,
    hu_min, hae_not_pd, fun x _ r hr _ v huv hv_diff ↦ ?_⟩
  have heq_on : EqOn denseCreaseDisplacement v (Metric.ball x r) :=
    Measure.eqOn_open_of_ae_eq huv Metric.isOpen_ball hlip.continuous.continuousOn
      hv_diff.continuousOn
  obtain ⟨m, hm⟩ := denseRange_denseRatSeq.exists_mem_open Metric.isOpen_ball
    ⟨x 0, Metric.mem_ball_self hr⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let ym : EuclideanSpace ℝ (Fin 1) := denseRatSeq m • e₀
  have hym_mem : ym ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm,
      EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    simp only [ym, e₀, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul,
      mul_one]
    simpa [Metric.mem_ball, Real.dist_eq] using hm
  have hv_at : DifferentiableAt ℝ v ym :=
    hv_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hym_mem)
  have hu_at : DifferentiableAt ℝ denseCreaseDisplacement ym :=
    hv_at.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hym_mem) heq_on)
  let emb : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := ContinuousLinearMap.toSpanSingleton ℝ e₀
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ proj (denseCreaseDisplacement (emb t)))
      (denseRatSeq m) := by
    have hemb : emb (denseRatSeq m) = ym := by simp [emb, ym]
    exact proj.differentiableAt.comp (denseRatSeq m)
      ((hemb ▸ hu_at).comp (denseRatSeq m) emb.differentiableAt)
  have hfun : (fun t : ℝ ↦ proj (denseCreaseDisplacement (emb t))) = denseCreaseScalar :=
    funext fun t ↦ by simp [proj, emb, denseCreaseDisplacement, e₀]
  exact not_differentiableAt_denseCreaseScalar m (hfun ▸ hcomp)

/-! #### 4(c): Sharpness of variational minimality in `BMO_loc` Sobolev regularity -/

/-- **Sharpness of variational minimality in `gmeineder_kristensen_bd_bmo_sobolev_regularity`.**
On the planar unit ball `Ω = B(0, 1) ⊆ ℝ²`, the discontinuous shear/jump field
`u(x) = (if 0 ≤ x 0 then 1 else 0) • e₀` belongs to both `BD(Ω)` and `BMO_loc(Ω; ℝ²)` yet fails to
belong to `W^{1, p}_loc(Ω; ℝ²)` for every `p ≥ 1`. -/
theorem exists_memBD_memBMOLoc_not_memW1pLoc_planar_unitBall :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      TauCeti.MemBD volume Ω u ∧
      MemBMOLoc volume Ω u ∧
      ∀ p : ℝ, 1 ≤ p → ¬ MemW1pLoc volume Ω (ENNReal.ofReal p) u := by
  dsimp only
  set Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ (if 0 ≤ x 0 then (1 : ℝ) else 0) • e₀
  have hu_ind : u = S.indicator (fun _ ↦ e₀) := by
    funext x; by_cases hx : 0 ≤ x 0 <;> simp [u, S, hx]
  -- 1. `TauCeti.MemBD volume Ω u` via `BV ⊆ BD` and half-space perimeter
  have hS_compl : S = {y : EuclideanSpace ℝ (Fin 2) | ⟪y, e₀⟫_ℝ < ⟪(0 : _), e₀⟫_ℝ}ᶜ := by
    ext y
    simp [S, e₀, EuclideanSpace.inner_single_right]
  have hχ_bv : MemBV volume Ω (S.indicator 1) := by
    have hint : IntegrableOn (S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) Ω volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).indicator hS_meas
    have htv : totalVariationOn volume Ω (S.indicator 1) < ∞ := by
      rw [← perimeter_def, hS_compl, perimeter_compl,
        perimeter_ball_setOf_inner_lt he₀_norm 0 zero_lt_one]
      exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top
    exact memBV_iff.2 ⟨hint, htv⟩
  have hu_BD : TauCeti.MemBD volume Ω u := by
    refine (memBD_of_forall_memBV fun i ↦ ?_).1
    set bi := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2)) i
    have hcoord : (fun x ↦ ⟪u x, bi⟫_ℝ) = ⟪e₀, bi⟫_ℝ • S.indicator 1 := by
      funext x
      by_cases hx : 0 ≤ x 0 <;> simp [u, S, hx]
    rw [hcoord]
    exact hχ_bv.smul _
  -- 2. `MemBMOLoc volume Ω u` via `L^∞(ℝ²) ⊆ BMO(ℝ²) ⊆ BMO_loc(Ω)`
  have hu_lp : MemLp u ∞ volume := by
    rw [hu_ind]
    exact memLp_top_of_bound (aestronglyMeasurable_const.indicator hS_meas) 1
      (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ S <;> simp [hx, he₀_norm])
  have hu_BMOLoc : MemBMOLoc volume Ω u := memBMOLoc_of_memBMO hu_lp.memBMO
  -- 3. `¬ MemW1pLoc volume Ω (ENNReal.ofReal p) u` for all `p ≥ 1`
  have hu_not_w1p : ∀ p : ℝ, 1 ≤ p → ¬ MemW1pLoc volume Ω (ENNReal.ofReal p) u := by
    intro p hp hw1p
    obtain ⟨U, hU, _⟩ :=
      (memW1pLoc_iff volume Ω 1 u).1 (hw1p.mono_exponent (ENNReal.one_le_ofReal.2 hp))
    let Ωp : Opens (EuclideanSpace ℝ (Fin 2)) :=
      Ω ⊓ ⟨{x | 0 < x 0}, isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous⟩
    let Ωn : Opens (EuclideanSpace ℝ (Fin 2)) :=
      Ω ⊓ ⟨{x | x 0 < 0}, isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const⟩
    have hconst_p : HasWeakFDerivOn volume Ωp (fun _ ↦ e₀) 0 :=
      hasWeakFDerivOn_iff.2 fun v ↦ by
        simpa using hasWeakLineDerivOn_const (μ := volume) (Ω := Ωp) (v := v) e₀
    have hUp_zero : HasWeakFDerivOn volume Ωp u 0 := hconst_p.congr_ae <|
      (ae_restrict_iff' Ωp.isOpen.measurableSet).2 <| Eventually.of_forall fun x hx ↦ by
        have hpos : 0 ≤ x 0 := (show 0 < x 0 from hx.2).le
        simp [u, hpos]
    have hUn_zero : HasWeakFDerivOn volume Ωn u 0 :=
      (hasWeakFDerivOn_zero (μ := volume)).congr_ae <|
        (ae_restrict_iff' Ωn.isOpen.measurableSet).2 <| Eventually.of_forall fun x hx ↦ by
          have hneg : ¬ 0 ≤ x 0 := not_le.2 (show x 0 < 0 from hx.2)
          simp [u, hneg]
    have hUp := (ae_restrict_iff' Ωp.isOpen.measurableSet).1 ((hU.mono inf_le_left).ae_eq hUp_zero)
    have hUn := (ae_restrict_iff' Ωn.isOpen.measurableSet).1 ((hU.mono inf_le_left).ae_eq hUn_zero)
    let K0 : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      LinearMap.ker (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
    have hK0_ne_top : K0 ≠ ⊤ := by
      intro htop
      have hmem : e₀ ∈ K0 := htop ▸ Submodule.mem_top
      have : e₀ 0 = 0 := hmem
      simp [e₀] at this
    have hnull : volume {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = 0 :=
      Measure.addHaar_submodule volume K0 hK0_ne_top
    have hU0 : U =ᵐ[volume.restrict Ω] 0 := by
      refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
      filter_upwards [hUp, hUn, measure_eq_zero_iff_ae_notMem.1 hnull] with x hxp hxn hx0 hxΩ
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · exact hxn ⟨hxΩ, hlt⟩
      · exact hxp ⟨hxΩ, hgt⟩
    obtain ⟨g, hg_c1, hug, hdg⟩ :=
      (hU.congr_ae_deriv hU0).exists_contDiffOn_one_ae_eq continuousOn_const
    have hg_const : ∀ x ∈ (Ω : Set _), g x = g 0 := fun x hx ↦
      (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).is_const_of_fderivWithin_eq_zero
        (hg_c1.differentiableOn one_ne_zero)
        (fun y hy ↦ by
          simpa using (hdg y hy).hasFDerivWithinAt.fderivWithin
            (Metric.isOpen_ball.uniqueDiffWithinAt hy))
        hx (Metric.mem_ball_self zero_lt_one)
    have hB_sub : ∀ s : ℝ, |s| = 1 / 2 → Metric.ball (s • e₀) (1 / 4) ⊆ Ω := fun s hs x hx ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      change x ∈ Metric.ball 0 1
      rw [Metric.mem_ball, dist_zero_right]
      have hc : ‖s • e₀‖ = 1 / 2 := by rw [norm_smul, Real.norm_eq_abs, hs, he₀_norm, mul_one]
      calc ‖x‖ = ‖(x - s • e₀) + s • e₀‖ := by abel_nf
        _ ≤ ‖x - s • e₀‖ + ‖s • e₀‖ := norm_add_le _ _
        _ < 1 := by linarith
    let cPos : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
    let cNeg : EuclideanSpace ℝ (Fin 2) := (-1 / 2 : ℝ) • e₀
    have hBPos_sub : Metric.ball cPos (1 / 4) ⊆ Ω := hB_sub (1 / 2) (by norm_num)
    have hBNeg_sub : Metric.ball cNeg (1 / 4) ⊆ Ω := hB_sub (-1 / 2) (by norm_num)
    obtain ⟨xPos, hxPos_mem, hxPos_eq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (Metric.measure_ball_pos volume cPos (by norm_num)).ne'
      (ae_restrict_of_ae_restrict_of_subset hBPos_sub hug)
    obtain ⟨xNeg, hxNeg_mem, hxNeg_eq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (Metric.measure_ball_pos volume cNeg (by norm_num)).ne'
      (ae_restrict_of_ae_restrict_of_subset hBNeg_sub hug)
    have hxPos_pos : 0 ≤ xPos 0 := by
      have h1 : |xPos 0 - 1 / 2| ≤ ‖xPos - cPos‖ := by
        simpa [cPos, e₀] using PiLp.norm_apply_le (xPos - cPos) 0
      have h2 : ‖xPos - cPos‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hxPos_mem
      linarith [abs_le.1 (h1.trans h2.le)]
    have hxNeg_neg : ¬ 0 ≤ xNeg 0 := by
      have h1 : |xNeg 0 - (-1 / 2)| ≤ ‖xNeg - cNeg‖ := by
        simpa [cNeg, e₀] using PiLp.norm_apply_le (xNeg - cNeg) 0
      have h2 : ‖xNeg - cNeg‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hxNeg_mem
      linarith [abs_le.1 (h1.trans h2.le)]
    have hg0_e₀ : g 0 = e₀ := by
      rw [← hg_const xPos (hBPos_sub hxPos_mem), ← hxPos_eq]
      simp [u, hxPos_pos]
    have hg0_zero : g 0 = 0 := by
      rw [← hg_const xNeg (hBNeg_sub hxNeg_mem), ← hxNeg_eq]
      simp [u, hxNeg_neg]
    have he₀_zero : e₀ = 0 := hg0_e₀.symm.trans hg0_zero
    have : (1 : ℝ) = 0 := by
      simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) he₀_zero
    norm_num at this
  exact ⟨u, hu_BD, hu_BMOLoc, hu_not_w1p⟩

end BaseCaseAndSharpness

end PaperLib.MeasureTheory

end
