/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import PaperLib.Probability.Diffusion.FellerDiffusion

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Topology.ContinuousMap.Weierstrass
import PaperLib.Probability.Diffusion.LocalNeumannLift
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Martingale.Basic

/-!
# Uniqueness of Reflected Brownian Path-Law Families via Screened Neumann Resolvent

This module proves uniqueness of reflected Brownian continuous-path law families on (possibly
unbounded) open Euclidean domains $\Omega \subseteq \mathbb{R}^d$ with uniformly $C^{2,\alpha}$
defining-function boundaries ($\alpha \in (0, 1)$) by combining the compact-ball $C^2_c$ screened
Neumann test-function pairs of `PaperLib.Probability.Diffusion.LocalNeumannLift` with
exponentially damped optional stopping, Weierstrass Laplace-transform injectivity, smooth
convolution approximation, and Markov finite-dimensional marginal induction.

## Main definitions

* `PaperLib.ProbabilityTheory.IsNeumannSubmartingaleFamily`: Stroock–Varadhan Neumann
  submartingale continuous-path law family predicate on $\Omega \subseteq \mathbb{R}^d$.

## Main results

* `PaperLib.ProbabilityTheory.isNeumannSubmartingaleFamily_iff`: logical characterization of
  `IsNeumannSubmartingaleFamily`.
* `PaperLib.ProbabilityTheory.submartingale_exp_damped`: exponential damping transfers the Dynkin
  submartingale property for $\psi \in C^2(\mathbb{R}^d)$ with bounded $\psi$ and $\Delta\psi$ to
  $N_t^\psi(\omega) = e^{-\lambda t}\psi(\omega_t) - \psi(\omega_0) -
  \int_0^t e^{-\lambda s}(\frac{1}{2}\Delta\psi(\omega_s) - \lambda\psi(\omega_s))\,\mathrm{d}s$.
* `PaperLib.ProbabilityTheory.integral_stopped_submartingale_nonneg`: nonnegativity of the stopped
  expectation $\mathbb{E}[N_\sigma] \ge 0$ for continuous submartingales with $N_0 = 0$ at bounded
  stopping times $\sigma \le T$.
* `PaperLib.ProbabilityTheory.laplace_integral_eq_of_isNeumannSubmartingaleFamily`: screened
  Neumann resolvent identification of the Laplace transform
  $\int_0^\infty e^{-\lambda s} \mathbb{E}_{P_z}[g(\omega_s)]\,\mathrm{d}s = u_{\mathrm{cl}}(z)$
  for $g \in C^\infty_c(\mathbb{R}^d)$.
* `PaperLib.ProbabilityTheory.eq_of_laplace_integral_eq`: injectivity of the Laplace transform on
  bounded continuous functions $\mathbb{R}_{\ge 0} \to \mathbb{R}$.
* `PaperLib.ProbabilityTheory.eval_map_eq_of_isNeumannSubmartingaleFamily`: equality of one-time
  marginals $(P_1(z)) \circ \mathrm{eval}_t^{-1} = (P_2(z)) \circ \mathrm{eval}_t^{-1}$.
* `PaperLib.ProbabilityTheory.isNeumannSubmartingaleFamily_unique`: global uniqueness $P_1 = P_2$
  of Neumann submartingale path-law families on uniformly $C^{2,\alpha}$ defining-function domains.

## References

* D. W. Stroock and S. R. S. Varadhan, *Diffusion processes with boundary conditions*, Comm. Pure
  Appl. Math. **24** (1971), 147–225.
* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, John Wiley &
  Sons, New York, 1986, ISBN 978-0-471-08186-9.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  doi:10.1007/978-3-030-61871-1.

## Tags

reflected Brownian motion, Neumann submartingale problem, optional stopping, Laplace transform,
path-law uniqueness
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open _root_.ProbabilityTheory TauCeti TauCeti.PDE
open scoped BoundedContinuousFunction Convolution ENNReal
open scoped Gradient InnerProductSpace Laplacian NNReal Polynomial

namespace PaperLib.ProbabilityTheory

/-! ### 1. Neumann Submartingale Family Predicate -/

section Predicate

/-- Stroock–Varadhan Neumann submartingale continuous-path law family predicate on
`Ω ⊆ EuclideanSpace ℝ (Fin d)`. -/
@[expose] def IsNeumannSubmartingaleFamily {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (P : EuclideanSpace ℝ (Fin d) → Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : Prop :=
  IsMarkovPathLawFamily P ∧
    (∀ z, z ∉ closure Ω → P z = constPathLaw z) ∧
    (∀ z ∈ closure Ω, ∀ᵐ ω ∂P z, ∀ t : ℝ≥0, ω t ∈ closure Ω) ∧
    (∀ f : BoundedContinuousFunction C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ℝ,
      ContinuousOn (fun z ↦ ∫ ω, f ω ∂P z) (closure Ω)) ∧
    ∀ z ∈ closure Ω, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 2 φ →
      (∃ M₀, ∀ x, |φ x| ≤ M₀) →
      (∃ M₂, ∀ x, |Δ φ x| ≤ M₂) →
      (∀ q ∈ frontier Ω, 0 ≤ ⟪gradient φ q, inwardUnitNormal Ω q⟫_ℝ) →
      Submartingale
        (fun (t : ℝ≥0) (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦
          φ (ω t) - φ (ω 0) -
            (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ φ (ω (Real.toNNReal s)))
        (pathFiltration (EuclideanSpace ℝ (Fin d))) (P z)

/-- Logical characterization of `PaperLib.ProbabilityTheory.IsNeumannSubmartingaleFamily`. -/
theorem isNeumannSubmartingaleFamily_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (P : EuclideanSpace ℝ (Fin d) → Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    IsNeumannSubmartingaleFamily Ω P ↔
      IsMarkovPathLawFamily P ∧
        (∀ z, z ∉ closure Ω → P z = constPathLaw z) ∧
        (∀ z ∈ closure Ω, ∀ᵐ ω ∂P z, ∀ t : ℝ≥0, ω t ∈ closure Ω) ∧
        (∀ f : BoundedContinuousFunction C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ℝ,
          ContinuousOn (fun z ↦ ∫ ω, f ω ∂P z) (closure Ω)) ∧
        ∀ z ∈ closure Ω, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ 2 φ →
          (∃ M₀, ∀ x, |φ x| ≤ M₀) →
          (∃ M₂, ∀ x, |Δ φ x| ≤ M₂) →
          (∀ q ∈ frontier Ω, 0 ≤ ⟪gradient φ q, inwardUnitNormal Ω q⟫_ℝ) →
          Submartingale
            (fun (t : ℝ≥0) (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦
              φ (ω t) - φ (ω 0) -
                (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ φ (ω (Real.toNNReal s)))
            (pathFiltration (EuclideanSpace ℝ (Fin d))) (P z) := Iff.rfl

end Predicate

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 2. Exponentially Damped Submartingales and Continuous-Time Optional Stopping -/

section DampedSubmartingaleAndStopping

private lemma damped_increment_eq {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h)
    (lam : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (Real.exp (-lam * b) * f b - f 0 -
        ∫ s in (0 : ℝ)..b, Real.exp (-lam * s) * (h s - lam * f s)) -
      (Real.exp (-lam * a) * f a - f 0 -
        ∫ s in (0 : ℝ)..a, Real.exp (-lam * s) * (h s - lam * f s)) =
      Real.exp (-lam * b) * ((f b - f 0 - ∫ s in (0 : ℝ)..b, h s) -
          (f a - f 0 - ∫ s in (0 : ℝ)..a, h s)) +
        ∫ s in a..b, lam * Real.exp (-lam * s) *
          ((f s - f 0 - ∫ u in (0 : ℝ)..s, h u) -
            (f a - f 0 - ∫ u in (0 : ℝ)..a, h u)) := by
  let G : ℝ → ℝ := fun s ↦ ∫ u in a..s, h u
  have hG_deriv : ∀ s, HasDerivAt G (h s) s := fun s ↦
    (hh.integral_hasStrictDerivAt a s).hasDerivAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun s ↦ (hG_deriv s).continuousAt
  have hexp_deriv : ∀ s, HasDerivAt (fun r ↦ Real.exp (-lam * r)) (-lam * Real.exp (-lam * s)) s :=
    fun s ↦ by
      simpa [mul_comm] using (((hasDerivAt_id s).const_mul (-lam)).exp)
  have hexp_int : ∫ s in a..b, lam * Real.exp (-lam * s) =
      Real.exp (-lam * a) - Real.exp (-lam * b) := by
    have hd : ∀ s ∈ uIcc a b,
        HasDerivAt (fun r ↦ -Real.exp (-lam * r)) (lam * Real.exp (-lam * s)) s := fun s _ ↦ by
      have h1 := (hexp_deriv s).neg
      rw [show (-fun r ↦ Real.exp (-lam * r)) = fun r ↦ -Real.exp (-lam * r) from rfl,
        show -(-lam * Real.exp (-lam * s)) = lam * Real.exp (-lam * s) by ring] at h1
      exact h1
    have hi : IntervalIntegrable (fun s ↦ lam * Real.exp (-lam * s)) volume a b :=
      (by fun_prop : Continuous fun s ↦ lam * Real.exp (-lam * s)).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; ring
  have hprod_int : ∫ s in a..b, (-lam * Real.exp (-lam * s) * G s + Real.exp (-lam * s) * h s) =
      Real.exp (-lam * b) * G b := by
    have hd : ∀ s ∈ uIcc a b, HasDerivAt (fun r ↦ Real.exp (-lam * r) * G r)
        (-lam * Real.exp (-lam * s) * G s + Real.exp (-lam * s) * h s) s :=
      fun s _ ↦ (hexp_deriv s).mul (hG_deriv s)
    have hi : IntervalIntegrable
        (fun s ↦ -lam * Real.exp (-lam * s) * G s + Real.exp (-lam * s) * h s) volume a b :=
      (by fun_prop : Continuous fun s ↦
        -lam * Real.exp (-lam * s) * G s + Real.exp (-lam * s) * h s).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    simp [G]
  have hadj_h : ∀ s, (∫ u in (0 : ℝ)..s, h u) - (∫ u in (0 : ℝ)..a, h u) = G s := fun s ↦ by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hh.intervalIntegrable (μ := volume) 0 a) (hh.intervalIntegrable (μ := volume) a s)
    change (∫ u in (0 : ℝ)..s, h u) - (∫ u in (0 : ℝ)..a, h u) = ∫ u in a..s, h u
    linarith
  have hadj_d : (∫ s in (0 : ℝ)..b, Real.exp (-lam * s) * (h s - lam * f s)) -
      (∫ s in (0 : ℝ)..a, Real.exp (-lam * s) * (h s - lam * f s)) =
      ∫ s in a..b, Real.exp (-lam * s) * (h s - lam * f s) := by
    have hc : Continuous (fun s ↦ Real.exp (-lam * s) * (h s - lam * f s)) := by fun_prop
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 a) (hc.intervalIntegrable (μ := volume) a b)
    linarith
  have h1 : IntervalIntegrable (fun s ↦ lam * Real.exp (-lam * s) * f s) volume a b :=
    (by fun_prop : Continuous fun s ↦ lam * Real.exp (-lam * s) * f s).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun s ↦ lam * Real.exp (-lam * s) * f a) volume a b :=
    (by fun_prop : Continuous fun s ↦ lam * Real.exp (-lam * s) * f a).intervalIntegrable a b
  have h3 : IntervalIntegrable (fun s ↦ lam * Real.exp (-lam * s) * G s) volume a b :=
    (by fun_prop : Continuous fun s ↦ lam * Real.exp (-lam * s) * G s).intervalIntegrable a b
  have h4 : IntervalIntegrable (fun s ↦ Real.exp (-lam * s) * h s) volume a b :=
    (by fun_prop : Continuous fun s ↦ Real.exp (-lam * s) * h s).intervalIntegrable a b
  have hrew_rhs : (∫ s in a..b, lam * Real.exp (-lam * s) *
        ((f s - f 0 - ∫ u in (0 : ℝ)..s, h u) - (f a - f 0 - ∫ u in (0 : ℝ)..a, h u))) =
      (∫ s in a..b, lam * Real.exp (-lam * s) * f s) -
        (Real.exp (-lam * a) - Real.exp (-lam * b)) * f a -
        (∫ s in a..b, lam * Real.exp (-lam * s) * G s) := by
    have hcongr : (fun s ↦ lam * Real.exp (-lam * s) *
        ((f s - f 0 - ∫ u in (0 : ℝ)..s, h u) - (f a - f 0 - ∫ u in (0 : ℝ)..a, h u))) =
        fun s ↦ (lam * Real.exp (-lam * s) * f s - lam * Real.exp (-lam * s) * f a) -
          lam * Real.exp (-lam * s) * G s := by
      ext s; rw [show (f s - f 0 - ∫ u in (0 : ℝ)..s, h u) - (f a - f 0 - ∫ u in (0 : ℝ)..a, h u) =
        f s - f a - ((∫ u in (0 : ℝ)..s, h u) - ∫ u in (0 : ℝ)..a, h u) by ring, hadj_h s]; ring
    rw [hcongr, intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_mul_const, hexp_int]
  have hrew_lhs : (∫ s in a..b, Real.exp (-lam * s) * (h s - lam * f s)) =
      (∫ s in a..b, Real.exp (-lam * s) * h s) -
        (∫ s in a..b, lam * Real.exp (-lam * s) * f s) := by
    have hcongr : (fun s ↦ Real.exp (-lam * s) * (h s - lam * f s)) =
        fun s ↦ Real.exp (-lam * s) * h s - lam * Real.exp (-lam * s) * f s := by ext s; ring
    rw [hcongr, intervalIntegral.integral_sub h4 h1]
  have hprod_eq : ∫ s in a..b, Real.exp (-lam * s) * h s =
      Real.exp (-lam * b) * G b + ∫ s in a..b, lam * Real.exp (-lam * s) * G s := by
    have hcongr : (fun s ↦ -lam * Real.exp (-lam * s) * G s + Real.exp (-lam * s) * h s) =
        fun s ↦ Real.exp (-lam * s) * h s - lam * Real.exp (-lam * s) * G s := by ext s; ring
    have hsplit : (∫ s in a..b, (-lam * Real.exp (-lam * s) * G s + Real.exp (-lam * s) * h s)) =
        (∫ s in a..b, Real.exp (-lam * s) * h s) -
          (∫ s in a..b, lam * Real.exp (-lam * s) * G s) := by
      rw [hcongr, intervalIntegral.integral_sub h4 h3]
    linarith [hprod_int, hsplit]
  have hGb : (f b - f 0 - ∫ s in (0 : ℝ)..b, h s) - (f a - f 0 - ∫ s in (0 : ℝ)..a, h s) =
      f b - f a - G b := by
    linarith [hadj_h b]
  have _ := hab
  have hlhs_sub : (Real.exp (-lam * b) * f b - f 0 -
        ∫ s in (0 : ℝ)..b, Real.exp (-lam * s) * (h s - lam * f s)) -
      (Real.exp (-lam * a) * f a - f 0 -
        ∫ s in (0 : ℝ)..a, Real.exp (-lam * s) * (h s - lam * f s)) =
      Real.exp (-lam * b) * f b - Real.exp (-lam * a) * f a -
        ∫ s in a..b, Real.exp (-lam * s) * (h s - lam * f s) := by linarith [hadj_d]
  rw [hlhs_sub, hrew_lhs, hprod_eq, hGb, hrew_rhs]; ring

/-- **Exponentially damped Dynkin submartingale theorem**: if `ψ ∈ C^2(ℝ^d)` has bounded `ψ` and
`Δ ψ`, `0 < lam`, and the Dynkin compensated process of `ψ` is a `pathFiltration`-submartingale
under a finite measure `μ` on `C(ℝ≥0, ℝ^d)`, then the exponentially damped process
`t ↦ e^{-lam t} ψ(ω t) - ψ(ω 0) - ∫_0^t e^{-lam s} ((1/2) Δψ(ω s) - lam ψ(ω s)) ds`
is also a `pathFiltration`-submartingale under `μ`. -/
theorem submartingale_exp_damped {d : ℕ} {μ : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] {lam : ℝ} (hlam : 0 < lam) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hM₀ : ∃ M₀, ∀ x, |ψ x| ≤ M₀) (hM₂ : ∃ M₂, ∀ x, |Δ ψ x| ≤ M₂)
    (hsub : Submartingale
      (fun (t : ℝ≥0) (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦
        ψ (ω t) - ψ (ω 0) -
          (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ ψ (ω (Real.toNNReal s)))
      (pathFiltration (EuclideanSpace ℝ (Fin d))) μ) :
    Submartingale
      (fun (t : ℝ≥0) (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦
        Real.exp (-lam * (t : ℝ)) * ψ (ω t) - ψ (ω 0) -
          ∫ s in (0 : ℝ)..(t : ℝ),
            Real.exp (-lam * s) *
              ((1 / 2 : ℝ) * Δ ψ (ω (Real.toNNReal s)) - lam * ψ (ω (Real.toNNReal s))))
      (pathFiltration (EuclideanSpace ℝ (Fin d))) μ := by
  obtain ⟨M₀_raw, hM₀_raw⟩ := hM₀; obtain ⟨M₂_raw, hM₂_raw⟩ := hM₂
  let B₀ : ℝ := max 0 M₀_raw; let B₂ : ℝ := max 0 M₂_raw
  have hB₀_nn : 0 ≤ B₀ := le_max_left 0 M₀_raw
  have hB₂_nn : 0 ≤ B₂ := le_max_left 0 M₂_raw
  have hψ_bd : ∀ x, |ψ x| ≤ B₀ := fun x ↦ (hM₀_raw x).trans (le_max_right 0 M₀_raw)
  have hΔ_bd : ∀ x, |Δ ψ x| ≤ B₂ := fun x ↦ (hM₂_raw x).trans (le_max_right 0 M₂_raw)
  have hψ_cont : Continuous ψ := hψ.continuous
  have hΔ_cont : Continuous (Δ ψ) := hψ.continuous_laplacian
  let Mproc : ℝ≥0 → C(ℝ≥0, Euc d) → ℝ := fun t ω ↦
    ψ (ω t) - ψ (ω 0) - (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ ψ (ω s.toNNReal)
  let Nproc : ℝ≥0 → C(ℝ≥0, Euc d) → ℝ := fun t ω ↦
    Real.exp (-lam * (t : ℝ)) * ψ (ω t) - ψ (ω 0) -
      ∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-lam * s) * ((1 / 2 : ℝ) * Δ ψ (ω s.toNNReal) - lam * ψ (ω s.toNNReal))
  have hc_toNNReal : Continuous Real.toNNReal := by fun_prop
  have hN_meas_borel (t : ℝ≥0) : Measurable (Nproc t) := by
    have h1 : Measurable (fun ω : C(ℝ≥0, Euc d) ↦ Real.exp (-lam * (t : ℝ)) * ψ (ω t) - ψ (ω 0)) :=
      ((continuous_const.mul (hψ_cont.comp (continuous_eval_const t))).sub
        (hψ_cont.comp (continuous_eval_const 0))).measurable
    have h2 : Measurable (fun ω : C(ℝ≥0, Euc d) ↦ ∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-lam * s) * ((1 / 2 : ℝ) * Δ ψ (ω s.toNNReal) - lam * ψ (ω s.toNNReal))) := by
      refine measurable_intervalIntegral_zero
        (H := fun (ω : C(ℝ≥0, Euc d)) (s : ℝ) ↦ Real.exp (-lam * s) *
          ((1 / 2 : ℝ) * Δ ψ (ω s.toNNReal) - lam * ψ (ω s.toNNReal)))
        measurable_const (fun _ ↦ NNReal.coe_nonneg t) ?_
      have hc : Continuous (fun p : C(ℝ≥0, Euc d) × ℝ ↦ Real.exp (-lam * p.2) *
          ((1 / 2 : ℝ) * Δ ψ (p.1 p.2.toNNReal) - lam * ψ (p.1 p.2.toNNReal))) := by
        have hev : Continuous (fun p : C(ℝ≥0, Euc d) × ℝ ↦ p.1 p.2.toNNReal) :=
          continuous_eval.comp (continuous_fst.prodMk (hc_toNNReal.comp continuous_snd))
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
          ((continuous_const.mul (hΔ_cont.comp hev)).sub (continuous_const.mul (hψ_cont.comp hev)))
      exact hc.measurable
    exact h1.sub h2
  have hN_stop (t : ℝ≥0) (ω : C(ℝ≥0, Euc d)) : Nproc t (pathStop t ω) = Nproc t ω := by
    dsimp only [Nproc]
    rw [pathStop_apply, min_self, pathStop_apply, min_eq_left zero_le]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
    have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
    rw [pathStop_apply, min_eq_left hst]
  have hN_adp : StronglyAdapted (pathFiltration (Euc d)) Nproc := fun t ↦ by
    rw [show Nproc t = Nproc t ∘ pathStop t from funext fun ω ↦ (hN_stop t ω).symm]
    exact ((hN_meas_borel t).comp (measurable_pathStop_pathFiltration t)).stronglyMeasurable
  have hN_bdd (t : ℝ≥0) (ω : C(ℝ≥0, Euc d)) :
      |Nproc t ω| ≤ B₀ + B₀ + (t : ℝ) * ((1 / 2 : ℝ) * B₂ + lam * B₀) := by
    dsimp only [Nproc]
    have hexp_le : Real.exp (-lam * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg t])
    have ht1 : |Real.exp (-lam * (t : ℝ)) * ψ (ω t)| ≤ B₀ := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul hexp_le (hψ_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul B₀)
    have ht3 : |∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-lam * s) *
        ((1 / 2 : ℝ) * Δ ψ (ω s.toNNReal) - lam * ψ (ω s.toNNReal))| ≤
        (t : ℝ) * ((1 / 2 : ℝ) * B₂ + lam * B₀) := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (1 / 2 : ℝ) * B₂ + lam * B₀) fun s hs ↦ ?_).trans_eq ?_
      · rw [uIoc_of_le (NNReal.coe_nonneg t)] at hs
        have hs_exp : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hsub_bd : |(1 / 2 : ℝ) * Δ ψ (ω s.toNNReal) - lam * ψ (ω s.toNNReal)| ≤
            (1 / 2 : ℝ) * B₂ + lam * B₀ := by
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            exact mul_le_mul_of_nonneg_left (hΔ_bd _) (by norm_num)
          · rw [abs_mul, abs_of_pos hlam]
            exact mul_le_mul_of_nonneg_left (hψ_bd _) hlam.le
        exact (mul_le_mul hs_exp hsub_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg t), mul_comm]
    calc |Real.exp (-lam * (t : ℝ)) * ψ (ω t) - ψ (ω 0) - _|
        ≤ |Real.exp (-lam * (t : ℝ)) * ψ (ω t) - ψ (ω 0)| + _ := abs_sub _ _
      _ ≤ (|Real.exp (-lam * (t : ℝ)) * ψ (ω t)| + |ψ (ω 0)|) + _ :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ B₀ + B₀ + (t : ℝ) * ((1 / 2 : ℝ) * B₂ + lam * B₀) :=
          add_le_add (add_le_add ht1 (hψ_bd _)) ht3
  have hN_int (t : ℝ≥0) : Integrable (Nproc t) μ :=
    Integrable.mono' (integrable_const _) (hN_meas_borel t).aestronglyMeasurable
      (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hN_bdd t ω))
  refine submartingale_of_setIntegral_le hN_adp hN_int fun a b hab A hA ↦ ?_
  have hA_m : MeasurableSet A := (pathFiltration (Euc d)).le a A hA
  rw [← sub_nonneg, ← integral_sub (hN_int b).integrableOn (hN_int a).integrableOn]
  have hpt (ω : C(ℝ≥0, Euc d)) : Nproc b ω - Nproc a ω =
      Real.exp (-lam * (b : ℝ)) * (Mproc b ω - Mproc a ω) +
        ∫ s in (a : ℝ)..(b : ℝ), lam * Real.exp (-lam * s) *
          (Mproc s.toNNReal ω - Mproc a ω) := by
    let f : ℝ → ℝ := fun s ↦ ψ (ω s.toNNReal)
    let h : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * Δ ψ (ω s.toNNReal)
    have hf : Continuous f := hψ_cont.comp (ω.continuous.comp hc_toNNReal)
    have hh : Continuous h := continuous_const.mul
      (hΔ_cont.comp (ω.continuous.comp hc_toNNReal))
    have hM_eq (r : ℝ≥0) : Mproc r ω = f (r : ℝ) - f 0 - ∫ u in (0 : ℝ)..(r : ℝ), h u := by
      dsimp only [Mproc, f, h]
      rw [Real.toNNReal_coe, Real.toNNReal_zero, ← intervalIntegral.integral_const_mul]
    have hN_eq (r : ℝ≥0) : Nproc r ω = Real.exp (-lam * (r : ℝ)) * f (r : ℝ) - f 0 -
        ∫ s in (0 : ℝ)..(r : ℝ), Real.exp (-lam * s) * (h s - lam * f s) := by
      dsimp only [Nproc, f, h]; rw [Real.toNNReal_coe, Real.toNNReal_zero]
    rw [hN_eq b, hN_eq a, damped_increment_eq hf hh lam (NNReal.coe_le_coe.mpr hab),
      hM_eq b, hM_eq a]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (NNReal.coe_le_coe.mpr hab)] at hs
    have hs0 : 0 ≤ s := (NNReal.coe_nonneg a).trans hs.1
    rw [hM_eq s.toNNReal, Real.coe_toNNReal s hs0]
  simp_rw [hpt]
  have hM_bd (r : ℝ≥0) (ω : C(ℝ≥0, Euc d)) : |Mproc r ω| ≤ 2 * B₀ + (1 / 2 : ℝ) * (r : ℝ) * B₂ := by
    dsimp only [Mproc]
    have hi : |(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(r : ℝ), Δ ψ (ω s.toNNReal)| ≤
        (1 / 2 : ℝ) * (r : ℝ) * B₂ := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.norm_eq_abs]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := B₂)
        (f := fun s ↦ Δ ψ (ω s.toNNReal)) (a := (0 : ℝ)) (b := (r : ℝ))
        fun s _ ↦ (Real.norm_eq_abs _).trans_le (hΔ_bd (ω s.toNNReal))
      rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg r)] at h1
      nlinarith
    calc |ψ (ω r) - ψ (ω 0) - _| ≤ (|ψ (ω r)| + |ψ (ω 0)|) + _ :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ 2 * B₀ + (1 / 2 : ℝ) * (r : ℝ) * B₂ := by linarith [hψ_bd (ω r), hψ_bd (ω 0), hi]
  let K : ℝ × C(ℝ≥0, Euc d) → ℝ := fun p ↦
    lam * Real.exp (-lam * p.1) * (Mproc p.1.toNNReal p.2 - Mproc a p.2)
  have hK_meas : Measurable K := by
    have hev_s : Measurable (fun p : ℝ × C(ℝ≥0, Euc d) ↦ p.2 p.1.toNNReal) :=
      (continuous_eval.comp (continuous_snd.prodMk (hc_toNNReal.comp continuous_fst))).measurable
    have hprim_m : Measurable
        (Function.uncurry fun (p : ℝ × C(ℝ≥0, Euc d)) (u : ℝ) ↦ Δ ψ (p.2 u.toNNReal)) :=
      (hΔ_cont.comp (continuous_eval.comp
        ((continuous_snd.comp continuous_fst).prodMk
          (hc_toNNReal.comp continuous_snd)))).measurable
    have hint_s : Measurable (fun p : ℝ × C(ℝ≥0, Euc d) ↦
        ∫ u in (0 : ℝ)..(p.1.toNNReal : ℝ), Δ ψ (p.2 u.toNNReal)) :=
      measurable_intervalIntegral_zero
        (NNReal.continuous_coe.comp (hc_toNNReal.comp continuous_fst)).measurable
        (fun p ↦ NNReal.coe_nonneg _) hprim_m
    have hint_a : Measurable (fun p : ℝ × C(ℝ≥0, Euc d) ↦
        ∫ u in (0 : ℝ)..(a : ℝ), Δ ψ (p.2 u.toNNReal)) :=
      measurable_intervalIntegral_zero measurable_const (fun _ ↦ NNReal.coe_nonneg a) hprim_m
    have hMs : Measurable (fun p : ℝ × C(ℝ≥0, Euc d) ↦ Mproc p.1.toNNReal p.2) :=
      (((hψ_cont.measurable.comp hev_s).sub
        (hψ_cont.measurable.comp ((ContinuousMap.measurable_eval 0).comp measurable_snd))).sub
        (measurable_const.mul hint_s))
    have hMa : Measurable (fun p : ℝ × C(ℝ≥0, Euc d) ↦ Mproc a p.2) :=
      (((hψ_cont.measurable.comp ((ContinuousMap.measurable_eval a).comp measurable_snd)).sub
        (hψ_cont.measurable.comp ((ContinuousMap.measurable_eval 0).comp measurable_snd))).sub
        (measurable_const.mul hint_a))
    exact ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).measurable).mul
        (hMs.sub hMa)
  let ν : Measure ℝ := volume.restrict (Ioc (a : ℝ) (b : ℝ))
  let μA : Measure C(ℝ≥0, Euc d) := μ.restrict A
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hK_prod_int : Integrable K (ν.prod μA) := by
    let C_K : ℝ := lam * (4 * B₀ + (b : ℝ) * B₂)
    have hdom : IntegrableOn (fun _ : ℝ × C(ℝ≥0, Euc d) ↦ C_K) (Ioc (a : ℝ) (b : ℝ) ×ˢ A)
        (volume.prod μ) := by
      change Integrable _ ((volume.prod μ).restrict _)
      rw [← Measure.prod_restrict]
      exact integrable_const C_K
    rw [show ν.prod μA = (volume.prod μ).restrict (Ioc (a : ℝ) (b : ℝ) ×ˢ A) from
      Measure.prod_restrict _ _]
    refine Integrable.mono' hdom hK_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hA_m)] with p hp
    have hs0 : 0 ≤ p.1 := (NNReal.coe_nonneg a).trans hp.1.1.le
    have hexp1 : Real.exp (-lam * p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsb : (p.1.toNNReal : ℝ) ≤ (b : ℝ) := by rw [Real.coe_toNNReal p.1 hs0]; exact hp.1.2
    have hab_r : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab
    have hM1 := hM_bd p.1.toNNReal p.2
    have hM2 := hM_bd a p.2
    have hdiff : |Mproc p.1.toNNReal p.2 - Mproc a p.2| ≤ 4 * B₀ + (b : ℝ) * B₂ :=
      (abs_sub _ _).trans (by nlinarith)
    dsimp only [K]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hlam,
      abs_of_pos (Real.exp_pos _)]
    calc lam * Real.exp (-lam * p.1) * |Mproc p.1.toNNReal p.2 - Mproc a p.2|
        ≤ lam * 1 * (4 * B₀ + (b : ℝ) * B₂) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp1 hlam.le) hdiff (abs_nonneg _) (by positivity)
      _ = C_K := by ring
  have hint_first : Integrable (fun ω ↦ Real.exp (-lam * (b : ℝ)) * (Mproc b ω - Mproc a ω)) μA :=
    ((hsub.integrable b).integrableOn.sub (hsub.integrable a).integrableOn).const_mul _
  have hint_second : Integrable
      (fun ω ↦ ∫ s in (a : ℝ)..(b : ℝ), lam * Real.exp (-lam * s) *
        (Mproc s.toNNReal ω - Mproc a ω)) μA := by
    have heq : (fun ω ↦ ∫ s in (a : ℝ)..(b : ℝ), lam * Real.exp (-lam * s) *
        (Mproc s.toNNReal ω - Mproc a ω)) = fun ω ↦ ∫ s, K (s, ω) ∂ν := by
      ext ω; exact intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)
    rw [heq]; exact hK_prod_int.integral_prod_right
  rw [integral_add hint_first hint_second]
  refine add_nonneg ?_ ?_
  · rw [integral_const_mul, integral_sub (hsub.integrable b).integrableOn
      (hsub.integrable a).integrableOn]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hsub.setIntegral_le hab hA))
  · have heq : (∫ ω, (∫ s in (a : ℝ)..(b : ℝ), lam * Real.exp (-lam * s) *
        (Mproc s.toNNReal ω - Mproc a ω)) ∂μA) = ∫ ω, (∫ s, K (s, ω) ∂ν) ∂μA := by
      congr 1 with ω; exact intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)
    rw [heq, ← integral_prod_symm K hK_prod_int, integral_prod K hK_prod_int]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    have has : a ≤ s.toNNReal := (Real.le_toNNReal_iff_coe_le ((NNReal.coe_nonneg a).trans
      hs.1.le)).mpr hs.1.le
    dsimp only [K, μA]
    rw [integral_const_mul, integral_sub (hsub.integrable s.toNNReal).integrableOn
      (hsub.integrable a).integrableOn]
    exact mul_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le)
      (sub_nonneg.mpr (hsub.setIntegral_le has hA))

/-- **Continuous-time optional stopping inequality for bounded continuous submartingales**:
if `N : ℝ≥0 → Ω → ℝ` is a submartingale with respect to `ℱ` under a finite measure `μ` satisfying
`N 0 = 0`, continuous sample paths `t ↦ N t ω`, and `|N t ω| ≤ C` on `t ≤ T + 1`, then
`0 ≤ ∫ ω, N (σ ω) ω ∂μ` for every `ℱ`-stopping time `σ : Ω → ℝ≥0` bounded by `T`. -/
theorem integral_stopped_submartingale_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {N : ℝ≥0 → Ω → ℝ} (hN : Submartingale N ℱ μ) (hN0 : ∀ ω, N 0 ω = 0)
    (hN_cont : ∀ ω, Continuous (fun t ↦ N t ω)) {T C : ℝ≥0}
    (hN_bdd : ∀ t ≤ T + 1, ∀ ω, |N t ω| ≤ (C : ℝ))
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (hσ_le : ∀ ω, σ ω ≤ T) : 0 ≤ ∫ ω, N (σ ω) ω ∂μ := by
  let grid (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hmono (n : ℕ) : Monotone (grid n) := fun i j hij ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
  let κ (n : ℕ) (ω : Ω) : ℕ := ⌈σ ω * (2 : ℝ≥0) ^ n⌉₊
  have hκ_st (n : ℕ) :
      IsStoppingTime (ℱ.comp (hmono n)) (fun ω ↦ WithTop.some (κ n ω)) := fun k ↦ by
    change MeasurableSet[(ℱ.comp (hmono n)) k]
      {ω : Ω | WithTop.some (κ n ω) ≤ WithTop.some k}
    have heq : {ω : Ω | WithTop.some (κ n ω) ≤ WithTop.some k} =
        {ω : Ω | (fun w ↦ (σ w : WithTop ℝ≥0)) ω ≤ (grid n k : WithTop ℝ≥0)} := by
      ext ω; simp only [mem_ofPred_eq, κ, grid]
      rw [WithTop.coe_le_coe, WithTop.coe_le_coe, Nat.ceil_le, le_div_iff₀ (by positivity)]
    rw [Filtration.comp_apply, heq]; exact hσ (grid n k)
  have hκ_bdd (n : ℕ) (ω : Ω) :
      WithTop.some (κ n ω) ≤ WithTop.some ⌈T * (2 : ℝ≥0) ^ n⌉₊ :=
    WithTop.coe_le_coe.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_right (hσ_le ω) (by positivity)))
  have hstep_nonneg (n : ℕ) : 0 ≤ ∫ ω, N (grid n (κ n ω)) ω ∂μ := by
    have hdisc : Submartingale (fun k ↦ N (grid n k)) (ℱ.comp (hmono n)) μ := hN.comp (hmono n)
    have h0_st : IsStoppingTime (ℱ.comp (hmono n)) (fun _ : Ω ↦ WithTop.some (0 : ℕ)) :=
      isStoppingTime_const (ℱ.comp (hmono n)) 0
    have hmono_exp := hdisc.expected_stoppedValue_mono h0_st (hκ_st n)
      (fun _ ↦ WithTop.coe_le_coe.mpr (Nat.zero_le _)) (hκ_bdd n)
    have h0_eq : ∫ ω, stoppedValue (fun k ↦ N (grid n k))
        (fun _ ↦ WithTop.some (0 : ℕ)) ω ∂μ = 0 := by
      simp [stoppedValue, grid, hN0]
    have hκ_eq : (fun ω ↦ stoppedValue (fun k ↦ N (grid n k))
        (fun w ↦ WithTop.some (κ n w)) ω) = fun ω ↦ N (grid n (κ n ω)) ω := rfl
    rw [h0_eq, hκ_eq] at hmono_exp
    exact hmono_exp
  have hmeas_n (n : ℕ) : AEStronglyMeasurable (fun ω ↦ N (grid n (κ n ω)) ω) μ := by
    have hdisc : Submartingale (fun k ↦ N (grid n k)) (ℱ.comp (hmono n)) μ := hN.comp (hmono n)
    exact (hdisc.integrable_stoppedValue (hκ_st n) (hκ_bdd n)).aestronglyMeasurable
  have hgrid_lt (n : ℕ) (ω : Ω) : grid n (κ n ω) < σ ω + ((2 : ℝ≥0) ^ n)⁻¹ := by
    dsimp only [grid, κ]
    rw [div_lt_iff₀ (by positivity), add_mul, inv_mul_cancel₀ (by positivity)]
    exact Nat.ceil_lt_add_one (by positivity)
  have hgrid_le (n : ℕ) (ω : Ω) : grid n (κ n ω) ≤ T + 1 :=
    (hgrid_lt n ω).le.trans (add_le_add (hσ_le ω)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))))
  have htend_grid (ω : Ω) : Tendsto (fun n ↦ grid n (κ n ω)) atTop (𝓝 (σ ω)) := by
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ NNReal.coe_le_coe.mpr ((le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)))
      (fun n ↦ (NNReal.coe_lt_coe.mpr (hgrid_lt n ω)).le)
    simpa [inv_pow] using (tendsto_const_nhds (x := (σ ω : ℝ))).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
  have hlim : Tendsto (fun n ↦ ∫ ω, N (grid n (κ n ω)) ω ∂μ) atTop (𝓝 (∫ ω, N (σ ω) ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (C : ℝ)) hmeas_n (integrable_const _)
      (fun n ↦ .of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hN_bdd _ (hgrid_le n ω) ω))
      (.of_forall fun ω ↦ (hN_cont ω).tendsto (σ ω) |>.comp (htend_grid ω))
  exact ge_of_tendsto' hlim hstep_nonneg

end DampedSubmartingaleAndStopping

/-! ### 3. Screened Neumann Resolvent Laplace-Transform Identification -/

section ResolventIdentification

private lemma norm_eval_le_of_le_clamped_firstHittingTime {d : ℕ} {R : ℝ} {T : ℝ≥0}
    {ω : C(ℝ≥0, Euc d)} (h0 : ‖ω 0‖ < R) {s : ℝ≥0}
    (hs : s ≤ clampedStopTime T (firstHittingTime {x : Euc d | R ≤ ‖x‖}) ω) :
    ‖ω s‖ ≤ R := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs_pos
  · exact h0.le
  · let r (n : ℕ) : ℝ≥0 := s * ((n : ℝ≥0) / ((n : ℝ≥0) + 1))
    have hr_lt (n : ℕ) : r n < s := by
      dsimp only [r]
      have hdiv : (n : ℝ≥0) / ((n : ℝ≥0) + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (lt_add_one _)
      simpa using mul_lt_mul_of_pos_left hdiv hs_pos
    have hr_norm (n : ℕ) : ‖ω (r n)‖ ≤ R := by
      have hlt_cl : r n < clampedStopTime T (firstHittingTime {x : Euc d | R ≤ ‖x‖}) ω :=
        (hr_lt n).trans_le hs
      have hfin : min (T : ℝ≥0∞) (firstHittingTime {x : Euc d | R ≤ ‖x‖} ω) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
      have hcoe_lt : ((r n : ℝ≥0) : ℝ≥0∞) < firstHittingTime {x : Euc d | R ≤ ‖x‖} ω := by
        calc ((r n : ℝ≥0) : ℝ≥0∞)
            < (clampedStopTime T (firstHittingTime {x : Euc d | R ≤ ‖x‖}) ω : ℝ≥0∞) :=
              ENNReal.coe_lt_coe.mpr hlt_cl
          _ = min (T : ℝ≥0∞) (firstHittingTime {x : Euc d | R ≤ ‖x‖} ω) :=
              ENNReal.coe_toNNReal hfin
          _ ≤ firstHittingTime {x : Euc d | R ≤ ‖x‖} ω := min_le_right _ _
      have hnot := not_mem_of_lt_firstHittingTime hcoe_lt
      rw [mem_ofPred_eq, not_le] at hnot; exact hnot.le
    have hr_tend : Tendsto r atTop (𝓝 s) := by
      rw [← NNReal.tendsto_coe]
      have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have hrew : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
            fun n : ℕ ↦ 1 - (((n : ℝ) + 1))⁻¹ := by
          ext n; have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          field_simp [hpos.ne']; ring
        rw [hrew]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
              (tendsto_const_nhds (x := (1 : ℝ)))))
      simpa [r] using (tendsto_const_nhds (x := (s : ℝ))).mul hdiv
    exact le_of_tendsto ((continuous_norm.comp ω.continuous).tendsto s |>.comp hr_tend)
      (Eventually.of_forall hr_norm)

/-- **Screened Neumann resolvent Laplace identity**: on a uniformly $C^{2,\alpha}$
defining-function domain $\Omega \subseteq \mathbb{R}^d$ ($\alpha \in (0, 1)$), for $\lambda > 0$
and $g \in C^\infty_c(\mathbb{R}^d)$ bounded by $M_g \ge 0$, there exists a continuous closure
representative $u_{\mathrm{cl}}$ on $\overline{\Omega}$ bounded by $M_g / \lambda$ such that for
every Neumann submartingale path-law family $P$ on $\Omega$ and every $z \in \overline{\Omega}$,
$\int_0^\infty e^{-\lambda s} (\int g(\omega(s))\,\mathrm{d}P_z(\omega))\,\mathrm{d}s =
u_{\mathrm{cl}}(z)$. -/
theorem laplace_integral_eq_of_isNeumannSubmartingaleFamily {d : ℕ} {α r₀ M : ℝ}
    (lam Mg : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hα : 0 < α ∧ α < 1) (hlam : 0 < lam)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_cpt : HasCompactSupport g) (hMg : 0 ≤ Mg) (hg_bd : ∀ x, |g x| ≤ Mg) :
    ∃ u_cl : EuclideanSpace ℝ (Fin d) → ℝ,
      ContinuousOn u_cl (closure Ω) ∧ (∀ x ∈ closure Ω, |u_cl x| ≤ Mg / lam) ∧
      ∀ {P : EuclideanSpace ℝ (Fin d) → Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))},
        IsNeumannSubmartingaleFamily Ω P →
        ∀ z ∈ closure Ω,
          ∫ s in Set.Ioi (0 : ℝ),
            Real.exp (-lam * s) * (∫ ω, g (ω (Real.toNNReal s)) ∂P z) = u_cl z := by
  obtain ⟨u_cl, hucl_cont, hucl_bd, hpair⟩ :=
    exists_screenedNeumann_testPair hΩ hα hlam hg_cd hg_cpt hMg hg_bd
  refine ⟨u_cl, hucl_cont, hucl_bd, fun {P} hP z hz ↦ ?_⟩
  have : IsProbabilityMeasure (P z) := hP.1.isProbabilityMeasure z
  have hz0_ae : ∀ᵐ ω ∂P z, ω 0 = z := hP.1.ae_eval_zero_eq z
  have hcl_ae : ∀ᵐ ω ∂P z, ∀ t : ℝ≥0, ω t ∈ closure Ω := hP.2.2.1 z hz
  have hg_cont : Continuous g := hg_cd.continuous
  have hc_toNNReal : Continuous Real.toNNReal := by fun_prop
  have hH_meas : Measurable (fun p : C(ℝ≥0, Euc d) × ℝ ↦
      Real.exp (-lam * p.2) * g (p.1 p.2.toNNReal)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
      (hg_cont.comp (continuous_eval.comp
        (continuous_fst.prodMk (hc_toNNReal.comp continuous_snd))))).measurable
  have hT_bound (T : ℝ≥0) :
      |(∫ ω, (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-lam * s) * g (ω s.toNNReal)) ∂P z) - u_cl z| ≤
        (Mg / lam) * Real.exp (-lam * (T : ℝ)) := by
    let Rseq (n : ℕ) : ℝ := ‖z‖ + 2 + (n : ℝ)
    let Fseq (n : ℕ) : Set (Euc d) := {x | Rseq n ≤ ‖x‖}
    have hF_closed (n : ℕ) : IsClosed (Fseq n) := isClosed_le continuous_const continuous_norm
    let σ (n : ℕ) : C(ℝ≥0, Euc d) → ℝ≥0 := clampedStopTime T (firstHittingTime (Fseq n))
    have hσ_meas (n : ℕ) : Measurable (σ n) :=
      measurable_clampedStopTime (measurable_firstHittingTime (hF_closed n)) T
    have hσ_le (n : ℕ) (ω : C(ℝ≥0, Euc d)) : σ n ω ≤ T := clampedStopTime_le T _ ω
    have hG_norm (t : ℝ≥0) (ht : t ≤ T) (ω : C(ℝ≥0, Euc d)) :
        ‖∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-lam * s) * g (ω s.toNNReal)‖ ≤ (T : ℝ) * Mg := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Mg) fun s hs ↦ ?_).trans ?_
      · rw [uIoc_of_le (NNReal.coe_nonneg t)] at hs
        have hexp1 : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul hexp1 (hg_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul Mg)
      · rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg t), mul_comm]
        exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) hMg
    have hR_step (n : ℕ) :
        |(∫ ω, (∫ s in (0 : ℝ)..(σ n ω : ℝ), Real.exp (-lam * s) * g (ω s.toNNReal)) ∂P z) -
          u_cl z| ≤ (Mg / lam) * ∫ ω, Real.exp (-lam * (σ n ω : ℝ)) ∂P z := by
      have hR_pos : 0 < Rseq n := by dsimp only [Rseq]; positivity
      have hz_lt_R : ‖z‖ < Rseq n := by dsimp only [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) n]
      obtain ⟨ψp, ψn, hψp_cd, hψp_cpt, hψn_cd, hψn_cpt, hψp_bc, hψn_bc, hψ_in⟩ :=
        hpair (Rseq n) hR_pos
      let N_of (ψ : Euc d → ℝ) (t : ℝ≥0) (ω : C(ℝ≥0, Euc d)) : ℝ :=
        Real.exp (-lam * (t : ℝ)) * ψ (ω t) - ψ (ω 0) -
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-lam * s) *
            ((1 / 2 : ℝ) * Δ ψ (ω s.toNNReal) - lam * ψ (ω s.toNNReal))
      have hdamped (ψ : Euc d → ℝ) (hψ_cd : ContDiff ℝ 2 ψ) (hψ_cpt : HasCompactSupport ψ)
          (hψ_bc : ∀ q ∈ frontier Ω, 0 ≤ ⟪gradient ψ q, inwardUnitNormal Ω q⟫_ℝ) :
          (0 ≤ ∫ ω, N_of ψ (σ n ω) ω ∂P z) ∧ Integrable (fun ω ↦ N_of ψ (σ n ω) ω) (P z) := by
        obtain ⟨M₀, hM₀⟩ := hψ_cpt.exists_bound_of_continuous hψ_cd.continuous
        obtain ⟨M₂, hM₂⟩ := hψ_cpt.laplacian.exists_bound_of_continuous hψ_cd.continuous_laplacian
        have hM₀_abs : ∀ x, |ψ x| ≤ M₀ := fun x ↦ by simpa [Real.norm_eq_abs] using hM₀ x
        have hM₂_abs : ∀ x, |Δ ψ x| ≤ M₂ := fun x ↦ by simpa [Real.norm_eq_abs] using hM₂ x
        let B₀ : ℝ := max 0 M₀; let B₂ : ℝ := max 0 M₂
        have hB₀ : 0 ≤ B₀ := le_max_left 0 M₀; have hB₂ : 0 ≤ B₂ := le_max_left 0 M₂
        let C_nn : ℝ≥0 := ⟨B₀ + B₀ + ((T + 1 : ℝ≥0) : ℝ) * ((1 / 2 : ℝ) * B₂ + lam * B₀),
          by positivity⟩
        have hbd (t : ℝ≥0) (ht : t ≤ T + 1) (ω : C(ℝ≥0, Euc d)) :
            |N_of ψ t ω| ≤ (C_nn : ℝ) := by
          have hexp1 : Real.exp (-lam * (t : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg t])
          have h1 : |Real.exp (-lam * (t : ℝ)) * ψ (ω t)| ≤ B₀ := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact (mul_le_mul hexp1 ((hM₀_abs _).trans (le_max_right 0 M₀))
              (abs_nonneg _) zero_le_one).trans_eq (one_mul B₀)
          have h2 : |∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-lam * s) *
              ((1 / 2 : ℝ) * Δ ψ (ω s.toNNReal) - lam * ψ (ω s.toNNReal))| ≤
              ((T + 1 : ℝ≥0) : ℝ) * ((1 / 2 : ℝ) * B₂ + lam * B₀) := by
            rw [← Real.norm_eq_abs]
            refine (intervalIntegral.norm_integral_le_of_norm_le_const
              (C := (1 / 2 : ℝ) * B₂ + lam * B₀) fun s hs ↦ ?_).trans ?_
            · rw [uIoc_of_le (NNReal.coe_nonneg t)] at hs
              have hs_exp : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hbd_in : |(1 / 2 : ℝ) * Δ ψ (ω s.toNNReal) - lam * ψ (ω s.toNNReal)| ≤
                  (1 / 2 : ℝ) * B₂ + lam * B₀ :=
                (abs_sub _ _).trans (add_le_add
                  (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
                      exact mul_le_mul_of_nonneg_left
                        ((hM₂_abs _).trans (le_max_right 0 M₂)) (by norm_num))
                  (by rw [abs_mul, abs_of_pos hlam]
                      exact mul_le_mul_of_nonneg_left
                        ((hM₀_abs _).trans (le_max_right 0 M₀)) hlam.le))
              exact (mul_le_mul hs_exp hbd_in (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            · rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg t), mul_comm]
              exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) (by positivity)
          exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
            (add_le_add (add_le_add h1 ((hM₀_abs _).trans (le_max_right 0 M₀))) h2)
        refine ⟨?_, ?_⟩
        · have hsub_N := submartingale_exp_damped hlam hψ_cd ⟨M₀, hM₀_abs⟩ ⟨M₂, hM₂_abs⟩
            (hP.2.2.2.2 z hz ψ hψ_cd ⟨M₀, hM₀_abs⟩ ⟨M₂, hM₂_abs⟩ hψ_bc)
          refine integral_stopped_submartingale_nonneg hsub_N (fun ω ↦ by simp)
            (fun ω ↦ ?_) hbd (isStoppingTime_clamped_firstHittingTime (hF_closed n) T) (hσ_le n)
          have hc_int : Continuous (fun s : ℝ ↦ Real.exp (-lam * s) *
              ((1 / 2 : ℝ) * Δ ψ (ω s.toNNReal) - lam * ψ (ω s.toNNReal))) :=
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              ((continuous_const.mul (hψ_cd.continuous_laplacian.comp
                (ω.continuous.comp hc_toNNReal))).sub
                (continuous_const.mul (hψ_cd.continuous.comp (ω.continuous.comp hc_toNNReal))))
          have hc_prim : Continuous (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, Real.exp (-lam * s) *
              ((1 / 2 : ℝ) * Δ ψ (ω s.toNNReal) - lam * ψ (ω s.toNNReal))) :=
            continuous_iff_continuousAt.mpr fun r ↦
              (hc_int.integral_hasStrictDerivAt 0 r).hasDerivAt.continuousAt
          exact (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
            (hψ_cd.continuous.comp ω.continuous)).sub continuous_const).sub
              (hc_prim.comp NNReal.continuous_coe)
        · have hm1 : Measurable (fun ω : C(ℝ≥0, Euc d) ↦
              Real.exp (-lam * (σ n ω : ℝ)) * ψ (ω (σ n ω)) - ψ (ω 0)) :=
            (((Real.continuous_exp.comp
              (continuous_const.mul NNReal.continuous_coe)).measurable.comp (hσ_meas n)).mul
              (hψ_cd.continuous.measurable.comp
                (continuous_eval.measurable.comp (measurable_id.prodMk (hσ_meas n))))).sub
              (hψ_cd.continuous.measurable.comp (ContinuousMap.measurable_eval 0))
          have hm2 := measurable_intervalIntegral_zero
            (H := fun (ω : C(ℝ≥0, Euc d)) (s : ℝ) ↦ Real.exp (-lam * s) *
              ((1 / 2 : ℝ) * Δ ψ (ω s.toNNReal) - lam * ψ (ω s.toNNReal)))
            (NNReal.continuous_coe.measurable.comp (hσ_meas n)) (fun ω ↦ NNReal.coe_nonneg (σ n ω))
            (((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
              ((continuous_const.mul (hψ_cd.continuous_laplacian.comp
                (continuous_eval.comp (continuous_fst.prodMk
                  (hc_toNNReal.comp continuous_snd))))).sub
                (continuous_const.mul (hψ_cd.continuous.comp
                  (continuous_eval.comp (continuous_fst.prodMk
                    (hc_toNNReal.comp continuous_snd))))))).measurable)
          exact Integrable.mono' (integrable_const (C_nn : ℝ)) (hm1.sub hm2).aestronglyMeasurable
            (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le
              (hbd (σ n ω) ((hσ_le n ω).trans le_self_add) ω))
      obtain ⟨hp_nn, hp_int⟩ := hdamped ψp hψp_cd hψp_cpt hψp_bc
      obtain ⟨hn_nn, hn_int⟩ := hdamped ψn hψn_cd hψn_cpt hψn_bc
      let Gint (ω : C(ℝ≥0, Euc d)) : ℝ :=
        ∫ s in (0 : ℝ)..(σ n ω : ℝ), Real.exp (-lam * s) * g (ω s.toNNReal)
      have hGint_int : Integrable Gint (P z) :=
        Integrable.mono' (integrable_const ((T : ℝ) * Mg))
          (measurable_intervalIntegral_zero
            (H := fun (ω : C(ℝ≥0, Euc d)) (s : ℝ) ↦ Real.exp (-lam * s) * g (ω s.toNNReal))
            (NNReal.continuous_coe.measurable.comp (hσ_meas n))
            (fun ω ↦ NNReal.coe_nonneg (σ n ω)) hH_meas).aestronglyMeasurable
          (.of_forall fun ω ↦ hG_norm (σ n ω) (hσ_le n ω) ω)
      have hexp_int : Integrable (fun ω ↦ Real.exp (-lam * (σ n ω : ℝ))) (P z) :=
        Integrable.mono' (integrable_const (1 : ℝ))
          ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
            (hσ_meas n)).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg (σ n ω)]))
      have hae_bounds : ∀ᵐ ω ∂P z,
          (N_of ψp (σ n ω) ω ≤ (Mg / lam) * Real.exp (-lam * (σ n ω : ℝ)) - u_cl z + Gint ω) ∧
          (N_of ψn (σ n ω) ω ≤ (Mg / lam) * Real.exp (-lam * (σ n ω : ℝ)) + u_cl z - Gint ω) := by
        filter_upwards [hz0_ae, hcl_ae] with ω hω0 hω_cl
        have hmem_s : ∀ s ≤ σ n ω, ω s ∈ closure Ω ∩ closedBall 0 (Rseq n) := fun s hs ↦
          ⟨hω_cl s, mem_closedBall_zero_iff.mpr
            (norm_eval_le_of_le_clamped_firstHittingTime (by rw [hω0]; exact hz_lt_R) hs)⟩
        obtain ⟨hp0, hn0, -, -⟩ := hψ_in (ω 0) (hmem_s 0 zero_le)
        obtain ⟨hp_st, hn_st, -, -⟩ := hψ_in (ω (σ n ω)) (hmem_s (σ n ω) le_rfl)
        have hu_bd : |u_cl (ω (σ n ω))| ≤ Mg / lam := hucl_bd _ (hω_cl (σ n ω))
        have hint_p : (∫ s in (0 : ℝ)..(σ n ω : ℝ), Real.exp (-lam * s) *
            ((1 / 2 : ℝ) * Δ ψp (ω s.toNNReal) - lam * ψp (ω s.toNNReal))) = -Gint ω := by
          dsimp only [Gint]; rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le (NNReal.coe_nonneg _)] at hs
          obtain ⟨-, -, hpde_p, -⟩ :=
            hψ_in (ω s.toNNReal) (hmem_s s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2))
          rw [hpde_p]; ring
        have hint_n : (∫ s in (0 : ℝ)..(σ n ω : ℝ), Real.exp (-lam * s) *
            ((1 / 2 : ℝ) * Δ ψn (ω s.toNNReal) - lam * ψn (ω s.toNNReal))) = Gint ω := by
          dsimp only [Gint]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le (NNReal.coe_nonneg _)] at hs
          obtain ⟨-, -, -, hpde_n⟩ :=
            hψ_in (ω s.toNNReal) (hmem_s s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2))
          rw [hpde_n]
        dsimp only [N_of]
        rw [hp0, hn0, hp_st, hn_st, hω0, hint_p, hint_n]
        have hexp_pos : 0 < Real.exp (-lam * (σ n ω : ℝ)) := Real.exp_pos _
        rcases abs_le.mp hu_bd with ⟨hu_lo, hu_hi⟩
        exact ⟨by nlinarith, by nlinarith⟩
      have hexp_cm : Integrable (fun ω ↦ (Mg / lam) * Real.exp (-lam * (σ n ω : ℝ))) (P z) :=
        hexp_int.const_mul (Mg / lam)
      have hu_int : Integrable (fun _ : C(ℝ≥0, Euc d) ↦ u_cl z) (P z) := integrable_const (u_cl z)
      have hsub_int :
          Integrable (fun ω ↦ (Mg / lam) * Real.exp (-lam * (σ n ω : ℝ)) - u_cl z) (P z) :=
        hexp_cm.sub hu_int
      have hadd_int :
          Integrable (fun ω ↦ (Mg / lam) * Real.exp (-lam * (σ n ω : ℝ)) + u_cl z) (P z) :=
        hexp_cm.add hu_int
      have hub_p : 0 ≤ ∫ ω,
          ((Mg / lam) * Real.exp (-lam * (σ n ω : ℝ)) - u_cl z + Gint ω) ∂P z :=
        hp_nn.trans (integral_mono_ae hp_int (hsub_int.add hGint_int)
          (hae_bounds.mono fun _ h ↦ h.1))
      have hub_n : 0 ≤ ∫ ω,
          ((Mg / lam) * Real.exp (-lam * (σ n ω : ℝ)) + u_cl z - Gint ω) ∂P z :=
        hn_nn.trans (integral_mono_ae hn_int (hadd_int.sub hGint_int)
          (hae_bounds.mono fun _ h ↦ h.2))
      rw [integral_add hsub_int hGint_int, integral_sub hexp_cm hu_int,
        integral_const_mul, integral_const, probReal_univ, one_smul] at hub_p
      rw [integral_sub hadd_int hGint_int, integral_add hexp_cm hu_int,
        integral_const_mul, integral_const, probReal_univ, one_smul] at hub_n
      dsimp only [Gint] at hub_p hub_n
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hσ_ev (ω : C(ℝ≥0, Euc d)) : ∀ᶠ n in atTop, σ n ω = T := by
      obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image
        (continuous_norm.comp ω.continuous)).bddAbove
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt B
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have hBR : B < Rseq n := by
        dsimp only [Rseq]
        linarith [norm_nonneg z, (Nat.cast_le (α := ℝ)).mpr hn]
      have hnot_le : ¬ firstHittingTime (Fseq n) ω ≤ (T : ℝ≥0∞) := by
        rw [firstHittingTime_le_iff (hF_closed n)]
        rintro ⟨s, hsT, hsF⟩
        have hs_le : ‖ω s‖ ≤ B := hB ⟨s, ⟨zero_le, hsT⟩, rfl⟩
        rw [mem_ofPred_eq] at hsF; linarith
      have hmin : min (T : ℝ≥0∞) (firstHittingTime (Fseq n) ω) = (T : ℝ≥0∞) :=
        min_eq_left (not_le.mp hnot_le).le
      dsimp only [σ]; rw [clampedStopTime_apply, hmin, ENNReal.toNNReal_coe]
    have htend_lhs : Tendsto (fun n ↦ |(∫ ω, (∫ s in (0 : ℝ)..(σ n ω : ℝ),
        Real.exp (-lam * s) * g (ω s.toNNReal)) ∂P z) - u_cl z|) atTop
        (𝓝 (|(∫ ω, (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-lam * s) * g (ω s.toNNReal)) ∂P z) -
          u_cl z|)) := by
      refine (Tendsto.sub_const ?_ (u_cl z)).abs
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ (T : ℝ) * Mg)
        (fun n ↦ (measurable_intervalIntegral_zero
          (H := fun (ω : C(ℝ≥0, Euc d)) (s : ℝ) ↦ Real.exp (-lam * s) * g (ω s.toNNReal))
          (NNReal.continuous_coe.measurable.comp (hσ_meas n))
          (fun ω ↦ NNReal.coe_nonneg (σ n ω)) hH_meas).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ .of_forall fun ω ↦ hG_norm (σ n ω) (hσ_le n ω) ω)
        (.of_forall fun ω ↦ tendsto_nhds_of_eventually_eq ((hσ_ev ω).mono fun n hn ↦ by rw [hn]))
    have htend_rhs : Tendsto (fun n ↦ (Mg / lam) * ∫ ω, Real.exp (-lam * (σ n ω : ℝ)) ∂P z) atTop
        (𝓝 ((Mg / lam) * Real.exp (-lam * (T : ℝ)))) := by
      have hc_eq : (Mg / lam) * Real.exp (-lam * (T : ℝ)) =
          (Mg / lam) * ∫ _ : C(ℝ≥0, Euc d), Real.exp (-lam * (T : ℝ)) ∂P z := by
        rw [integral_const, probReal_univ, one_smul]
      rw [hc_eq]; refine Tendsto.const_mul (Mg / lam) ?_
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ ((Real.continuous_exp.comp
          (continuous_const.mul NNReal.continuous_coe)).measurable.comp
          (hσ_meas n)).aestronglyMeasurable)
        (integrable_const _)
        (fun n ↦ .of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg (σ n ω)]))
        (.of_forall fun ω ↦ tendsto_nhds_of_eventually_eq ((hσ_ev ω).mono fun n hn ↦ by rw [hn]))
    exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hR_step)
  let F_lap (s : ℝ) : ℝ := Real.exp (-lam * s) * ∫ ω, g (ω s.toNNReal) ∂P z
  have hF_meas : Measurable F_lap := by
    have hint_m : Measurable (fun s : ℝ ↦ ∫ ω, g (ω s.toNNReal) ∂P z) := by
      have hm := measurable_integral_pathLaw hP.1
        (F := fun p : ℝ × Euc d × C(ℝ≥0, Euc d) ↦ g (p.2.2 p.1.toNNReal))
        (hg_cont.measurable.comp (continuous_eval.measurable.comp
          (measurable_snd.snd.prodMk (hc_toNNReal.measurable.comp measurable_fst))))
      exact hm.comp (measurable_id.prodMk measurable_const)
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul hint_m
  have hF_int_Ioi : IntegrableOn F_lap (Ioi (0 : ℝ)) volume := by
    have hdom : IntegrableOn (fun s : ℝ ↦ Mg * Real.exp (-lam * s)) (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul Mg
    refine Integrable.mono' hdom hF_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    dsimp only [F_lap]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C := Mg)
      (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hg_bd _))).trans_eq (by simp)
  have hfubini (m : ℕ) :
      (∫ ω, (∫ s in (0 : ℝ)..(m : ℝ), Real.exp (-lam * s) * g (ω s.toNNReal)) ∂P z) =
        ∫ s in Ioc (0 : ℝ) (m : ℝ), F_lap s := by
    let νm : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (m : ℝ))
    have : IsFiniteMeasure νm := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    let K : ℝ × C(ℝ≥0, Euc d) → ℝ := fun p ↦ Real.exp (-lam * p.1) * g (p.2 p.1.toNNReal)
    have hK_meas : Measurable K :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        (hg_cont.comp (continuous_eval.comp
          (continuous_snd.prodMk (hc_toNNReal.comp continuous_fst))))).measurable
    have hK_int : Integrable K (νm.prod (P z)) := by
      have hprod_eq : νm.prod (P z) =
          (volume.prod (P z)).restrict (Ioc (0 : ℝ) (m : ℝ) ×ˢ univ) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hprod_eq]
      have hdom : IntegrableOn (fun _ : ℝ × C(ℝ≥0, Euc d) ↦ Mg) (Ioc (0 : ℝ) (m : ℝ) ×ˢ univ)
          (volume.prod (P z)) := by
        change Integrable _ ((volume.prod (P z)).restrict _)
        rw [← Measure.prod_restrict, Measure.restrict_univ]; exact integrable_const Mg
      refine Integrable.mono' hdom hK_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
      dsimp only [K]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-lam * p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hp.1.1.le])
      exact (mul_le_mul hexp1 (hg_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul Mg)
    calc (∫ ω, (∫ s in (0 : ℝ)..(m : ℝ), Real.exp (-lam * s) * g (ω s.toNNReal)) ∂P z)
        = ∫ ω, (∫ s, K (s, ω) ∂νm) ∂P z := by
          congr 1 with ω; exact intervalIntegral.integral_of_le (Nat.cast_nonneg m)
      _ = ∫ s, (∫ ω, K (s, ω) ∂P z) ∂νm :=
          (integral_prod_symm K hK_int).symm.trans (integral_prod K hK_int)
      _ = ∫ s in Ioc (0 : ℝ) (m : ℝ), F_lap s := by
          dsimp only [νm, K, F_lap]; simp_rw [integral_const_mul]
  have htend_Ioc : Tendsto (fun m : ℕ ↦ ∫ s in Ioc (0 : ℝ) (m : ℝ), F_lap s) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), F_lap s)) := by
    have heq (m : ℕ) : ∫ s in Ioc (0 : ℝ) (m : ℝ), F_lap s =
        ∫ s in Ioi (0 : ℝ), (Ioc (0 : ℝ) (m : ℝ)).indicator F_lap s := by
      rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right Ioc_subset_Ioi_self]
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖F_lap s‖)
      (fun m ↦ (hF_meas.indicator measurableSet_Ioc).aestronglyMeasurable)
      hF_int_Ioi.norm
      (fun m ↦ .of_forall fun s ↦ norm_indicator_le_norm_self F_lap s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge s
    exact tendsto_nhds_of_eventually_eq ((eventually_ge_atTop m₀).mono fun m hm ↦ by
      have hsm : s ∈ Ioc (0 : ℝ) (m : ℝ) := ⟨hs, hm₀.trans ((Nat.cast_le (α := ℝ)).mpr hm)⟩
      exact indicator_of_mem hsm F_lap)
  have htend_zero : Tendsto (fun m : ℕ ↦ (Mg / lam) * Real.exp (-lam * (m : ℝ))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = (Mg / lam) * 0 by ring]
    refine Tendsto.const_mul (Mg / lam) (Real.tendsto_exp_atBot.comp ?_)
    have hpos_tend : Tendsto (fun m : ℕ ↦ lam * (m : ℝ)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hlam).mpr tendsto_natCast_atTop_atTop
    exact (tendsto_neg_atTop_atBot.comp hpos_tend).congr fun m ↦ by
      dsimp only [Function.comp_apply]; ring
  have htend_sub : Tendsto (fun m : ℕ ↦ (∫ s in Ioc (0 : ℝ) (m : ℝ), F_lap s) - u_cl z) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (fun m ↦ ?_) htend_zero
    rw [Real.norm_eq_abs, ← hfubini m]
    simpa using hT_bound (m : ℝ≥0)
  have htend_val : Tendsto (fun m : ℕ ↦ ∫ s in Ioc (0 : ℝ) (m : ℝ), F_lap s) atTop (𝓝 (u_cl z)) :=
    by simpa using htend_sub.add_const (u_cl z)
  exact tendsto_nhds_unique htend_Ioc htend_val

end ResolventIdentification

/-! ### 4. Laplace Transform Injectivity and Global Path-Law Uniqueness -/

section LaplaceInjectivityAndUniqueness

/-- **Injectivity of the Laplace transform on bounded continuous functions**: if
`F₁, F₂ : ℝ≥0 → ℝ` are continuous, globally bounded, and satisfy
`∫_{s > 0} e^{-lam s} F₁(s) ds = ∫_{s > 0} e^{-lam s} F₂(s) ds` for every `lam > 0`, then
`F₁ = F₂`. -/
theorem eq_of_laplace_integral_eq {F₁ F₂ : ℝ≥0 → ℝ} (hF₁_cont : Continuous F₁)
    (hF₂_cont : Continuous F₂) (hF₁_bdd : ∃ M₁, ∀ t, |F₁ t| ≤ M₁)
    (hF₂_bdd : ∃ M₂, ∀ t, |F₂ t| ≤ M₂)
    (hlap : ∀ lam : ℝ, 0 < lam →
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-lam * s) * F₁ (Real.toNNReal s) =
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-lam * s) * F₂ (Real.toNNReal s)) :
    F₁ = F₂ := by
  obtain ⟨M₁_r, hM₁_r⟩ := hF₁_bdd; obtain ⟨M₂_r, hM₂_r⟩ := hF₂_bdd
  let B : ℝ := max 0 M₁_r + max 0 M₂_r
  have hB_nn : 0 ≤ B := add_nonneg (le_max_left 0 M₁_r) (le_max_left 0 M₂_r)
  let D : ℝ≥0 → ℝ := fun t ↦ F₁ t - F₂ t
  have hD_cont : Continuous D := hF₁_cont.sub hF₂_cont
  have hD_bd : ∀ t, |D t| ≤ B := fun t ↦ (abs_sub _ _).trans (add_le_add
    ((hM₁_r t).trans (le_max_right 0 M₁_r)) ((hM₂_r t).trans (le_max_right 0 M₂_r)))
  let H : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else u * D (-Real.log u).toNNReal
  have hH_bd_abs : ∀ u, |H u| ≤ B * |u| := fun u ↦ by
    dsimp only [H]; split_ifs with hu
    · rw [abs_zero]; exact mul_nonneg hB_nn (abs_nonneg u)
    · push Not at hu
      rw [abs_mul, abs_of_pos hu, mul_comm]
      exact mul_le_mul_of_nonneg_right (hD_bd _) hu.le
  have hc_toNNReal : Continuous Real.toNNReal := by fun_prop
  have hH_cont : Continuous H := by
    rw [continuous_iff_continuousAt]; intro u
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) u).congr
        (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun v hv ↦ by simp [H, hv.le])
    · rw [ContinuousAt, show H 0 = 0 by simp [H]]
      refine squeeze_zero_norm (fun v ↦ (Real.norm_eq_abs _).trans_le (hH_bd_abs v)) ?_
      have ht0 : Tendsto (fun v : ℝ ↦ B * |v|) (𝓝 0) (𝓝 (B * |0|)) :=
        (continuous_const.mul continuous_abs).tendsto 0
      simpa using ht0
    · have hc_pos : ContinuousAt (fun v : ℝ ↦ v * D (-Real.log v).toNNReal) u :=
        continuousAt_id.mul ((hD_cont.comp hc_toNNReal).continuousAt.comp
          (Real.continuousAt_log hgt.ne').neg)
      exact hc_pos.congr (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun v hv ↦ by
        have hnot : ¬ v ≤ 0 := not_le.mpr hv; simp [H, hnot])
  have hmom_zero (k : ℕ) : ∫ u in (0 : ℝ)..1, u ^ k * H u = 0 := by
    let φ : ℝ → ℝ := fun s ↦ Real.exp (-s)
    have hφ_img : φ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
      ext u; simp only [mem_image, mem_Ioi, mem_Ioo, φ]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨Real.exp_pos (-s), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩
      · rintro ⟨hu0, hu1⟩
        exact ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), by simp [Real.exp_log hu0]⟩
    have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := fun s₁ _ s₂ _ heq ↦
      neg_injective (Real.exp_injective heq)
    have hφ_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-Real.exp (-s)) (Ioi (0 : ℝ)) s :=
      fun s _ ↦ (by simpa [φ] using ((hasDerivAt_id s).neg).exp :
        HasDerivAt φ (-Real.exp (-s)) s).hasDerivWithinAt
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← hφ_img,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj]
    have hcongr : EqOn (fun s ↦ |-Real.exp (-s)| • ((φ s) ^ k * H (φ s)))
        (fun s ↦ Real.exp (-((k : ℝ) + 2) * s) * F₁ s.toNNReal -
          Real.exp (-((k : ℝ) + 2) * s) * F₂ s.toNNReal) (Ioi (0 : ℝ)) := fun s _ ↦ by
      have hpos : ¬ Real.exp (-s) ≤ 0 := not_le.mpr (Real.exp_pos (-s))
      dsimp only [φ, H, D]; simp only [hpos, ↓reduceIte]
      rw [abs_neg, abs_of_pos (Real.exp_pos (-s)),
        Real.log_exp, neg_neg, smul_eq_mul, ← Real.exp_nat_mul]
      have hexp_eq : Real.exp (-s) * (Real.exp ((k : ℝ) * -s) * Real.exp (-s)) =
          Real.exp (-((k : ℝ) + 2) * s) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-s) * (Real.exp ((k : ℝ) * -s) * (Real.exp (-s) * (F₁ s.toNNReal -
            F₂ s.toNNReal)))
          = (Real.exp (-s) * (Real.exp ((k : ℝ) * -s) * Real.exp (-s))) *
              (F₁ s.toNNReal - F₂ s.toNNReal) := by ring
        _ = Real.exp (-((k : ℝ) + 2) * s) * F₁ s.toNNReal -
              Real.exp (-((k : ℝ) + 2) * s) * F₂ s.toNNReal := by rw [hexp_eq]; ring
    have hlam_k : 0 < (k : ℝ) + 2 := by positivity
    have hint_F (F : ℝ≥0 → ℝ) (hFc : Continuous F) (M_F : ℝ) (hFb : ∀ t, |F t| ≤ M_F) :
        IntegrableOn (fun s : ℝ ↦ Real.exp (-((k : ℝ) + 2) * s) * F s.toNNReal)
          (Ioi (0 : ℝ)) volume := by
      have hdom := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam_k) 0).const_mul (max 0 M_F)
      refine Integrable.mono' hdom
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (hFc.comp hc_toNNReal)).measurable.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hFb _).trans (le_max_right 0 M_F)) (Real.exp_pos _).le
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_sub (hint_F F₁ hF₁_cont M₁_r hM₁_r) (hint_F F₂ hF₂_cont M₂_r hM₂_r),
      hlap ((k : ℝ) + 2) hlam_k, sub_self]
  have hpoly_zero (p : ℝ[X]) : ∫ u in (0 : ℝ)..1, p.eval u * H u = 0 := by
    have hsum_zero : ∀ m : ℕ,
        ∫ u in (0 : ℝ)..1, (∑ i ∈ Finset.range m, p.coeff i * (u ^ i * H u)) = 0 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have h1 : IntervalIntegrable
            (fun u ↦ ∑ i ∈ Finset.range m, p.coeff i * (u ^ i * H u)) volume 0 1 :=
          (by fun_prop : Continuous fun u ↦
            ∑ i ∈ Finset.range m, p.coeff i * (u ^ i * H u)).intervalIntegrable 0 1
        have h2 : IntervalIntegrable (fun u ↦ p.coeff m * (u ^ m * H u)) volume 0 1 :=
          (by fun_prop : Continuous fun u ↦ p.coeff m * (u ^ m * H u)).intervalIntegrable 0 1
        simp only [Finset.sum_range_succ]
        rw [intervalIntegral.integral_add h1 h2, ih, zero_add,
          intervalIntegral.integral_const_mul, hmom_zero m, mul_zero]
    have hrew : (fun u : ℝ ↦ p.eval u * H u) =
        fun u ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (u ^ i * H u) := by
      ext u; rw [p.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew, hsum_zero (p.natDegree + 1)]
  have hsq_zero : ∫ u in (0 : ℝ)..1, (H u) ^ 2 = 0 := by
    refine le_antisymm ?_ (intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ sq_nonneg (H u))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let M_H : ℝ := B + 1
    have hMH_pos : 0 < M_H := by positivity
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 H hH_cont.continuousOn
      (ε / M_H) (div_pos hε hMH_pos)
    have hsub_eq : (∫ u in (0 : ℝ)..1, (H u) ^ 2) =
        ∫ u in (0 : ℝ)..1, (H u - p.eval u) * H u := by
      have h1 : IntervalIntegrable (fun u ↦ (H u) ^ 2) volume 0 1 :=
        (hH_cont.pow 2).intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun u ↦ p.eval u * H u) volume 0 1 :=
        (p.continuous.mul hH_cont).intervalIntegrable 0 1
      have hcongr : (fun u ↦ (H u - p.eval u) * H u) = fun u ↦ (H u) ^ 2 - p.eval u * H u := by
        ext u; ring
      rw [hcongr, intervalIntegral.integral_sub h1 h2, hpoly_zero p, sub_zero]
    rw [hsub_eq]
    refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ?_)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun u hu ↦ ?_).trans_eq
      (by simp)
    rw [uIoc_of_le zero_le_one] at hu
    have hu_Icc : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have hp_u : |H u - p.eval u| ≤ ε / M_H := by
      rw [abs_sub_comm]; exact (hp u hu_Icc).le
    have hH_u : |H u| ≤ M_H := by
      calc |H u| ≤ B * |u| := hH_bd_abs u
        _ ≤ B * 1 := mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hu.1.le]; exact hu.2) hB_nn
        _ ≤ B + 1 := by linarith
    rw [Real.norm_eq_abs, abs_mul]
    calc |H u - p.eval u| * |H u| ≤ (ε / M_H) * M_H :=
          mul_le_mul hp_u hH_u (abs_nonneg _) (by positivity)
      _ = ε := div_mul_cancel₀ ε hMH_pos.ne'
  have hH_zero_on : ∀ u ∈ Icc (0 : ℝ) 1, H u = 0 := by
    intro u hu; by_contra hne
    have hpos : 0 < (H u) ^ 2 := sq_pos_of_ne_zero hne
    have hopen : IsOpen {v : ℝ | (H u) ^ 2 / 2 < (H v) ^ 2} :=
      isOpen_lt continuous_const (hH_cont.pow 2)
    have hu_mem : u ∈ {v : ℝ | (H u) ^ 2 / 2 < (H v) ^ 2} := by
      change (H u) ^ 2 / 2 < (H u) ^ 2; linarith
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen u hu_mem
    let a : ℝ := max 0 (u - δ / 2)
    let b : ℝ := min 1 (u + δ / 2)
    have hab_lt : a < b :=
      lt_min (max_lt zero_lt_one (by linarith [hu.2])) (max_lt (by linarith [hu.1]) (by linarith))
    have ha0 : 0 ≤ a := le_max_left _ _; have hb1 : b ≤ 1 := min_le_left _ _
    have hlow : ∀ v ∈ Icc a b, (H u) ^ 2 / 2 ≤ (H v) ^ 2 := fun v hv ↦ by
      have hv_ball : v ∈ ball u δ := by
        rw [mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hv.1, le_max_right 0 (u - δ / 2)],
          by linarith [hv.2, min_le_right 1 (u + δ / 2)]⟩
      exact (hball hv_ball).le
    have hint_ge : (b - a) * ((H u) ^ 2 / 2) ≤ ∫ v in (0 : ℝ)..1, (H v) ^ 2 := by
      have hsq_ci : Continuous (fun v ↦ (H v) ^ 2) := hH_cont.pow 2
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hsq_ci.intervalIntegrable (μ := volume) 0 a)
        (hsq_ci.intervalIntegrable (μ := volume) a 1)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hsq_ci.intervalIntegrable (μ := volume) a b)
        (hsq_ci.intervalIntegrable (μ := volume) b 1)
      have hnn1 : 0 ≤ ∫ v in (0 : ℝ)..a, (H v) ^ 2 :=
        intervalIntegral.integral_nonneg ha0 fun v _ ↦ sq_nonneg (H v)
      have hnn2 : 0 ≤ ∫ v in b..1, (H v) ^ 2 :=
        intervalIntegral.integral_nonneg hb1 fun v _ ↦ sq_nonneg (H v)
      have hmid : (b - a) * ((H u) ^ 2 / 2) ≤ ∫ v in a..b, (H v) ^ 2 := by
        have hconst : (b - a) * ((H u) ^ 2 / 2) = ∫ _ in a..b, (H u) ^ 2 / 2 := by simp; ring
        rw [hconst]
        exact intervalIntegral.integral_mono_on hab_lt.le
          (intervalIntegrable_const (μ := volume))
          (hsq_ci.intervalIntegrable (μ := volume) a b) hlow
      linarith
    have hpos_prod : 0 < (b - a) * ((H u) ^ 2 / 2) := mul_pos (sub_pos.mpr hab_lt) (by positivity)
    linarith
  ext t
  let u : ℝ := Real.exp (-(t : ℝ))
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_le1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [NNReal.coe_nonneg t])
  have h0 := hH_zero_on u ⟨hu_pos.le, hu_le1⟩
  have hnot_le : ¬ u ≤ 0 := not_le.mpr hu_pos
  dsimp only [H] at h0
  simp only [hnot_le, ↓reduceIte] at h0
  rw [show -Real.log u = (t : ℝ) by dsimp only [u]; simp, Real.toNNReal_coe] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hu_pos.ne')

private lemma exists_smooth_cpt_uniform_approx {d : ℕ} {f : Euc d → ℝ}
    (hf_cont : Continuous f) (hf_cpt : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ ∀ x, |g x - f x| ≤ ε := by
  have hf_uc : UniformContinuous f := hf_cpt.uniformContinuous_of_continuous hf_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hf_uc ε hε
  let h : ℝ := δ / 2
  have hh_pos : 0 < h := half_pos hδ_pos
  let β : ContDiffBump (0 : Euc d) :=
    { rIn := h / 2, rOut := h, rIn_pos := half_pos hh_pos, rIn_lt_rOut := half_lt_self hh_pos }
  let κ : Euc d → ℝ := β.normed volume
  let g : Euc d → ℝ := κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hκ_cd : ContDiff ℝ (⊤ : ℕ∞) κ := β.contDiff_normed
  have hκ_cpt : HasCompactSupport κ := β.hasCompactSupport_normed
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    hκ_cpt.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hκ_cd
      (hf_cont.locallyIntegrable (μ := volume))
  have hg_cpt : HasCompactSupport g :=
    hκ_cpt.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf_cpt
  refine ⟨g, hg_cd, hg_cpt, fun x ↦ ?_⟩
  have hκ_int : Integrable κ volume := hκ_cd.continuous.integrable_of_hasCompactSupport hκ_cpt
  have hprod_int : Integrable (fun w : Euc d ↦ κ w * f (x - w)) volume :=
    (hκ_cd.continuous.mul (hf_cont.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport hκ_cpt.mul_right
  have hsub_eq : g x - f x = ∫ w : Euc d, κ w * (f (x - w) - f x) := by
    have hf_eq : f x = ∫ w : Euc d, κ w * f x := by
      rw [integral_mul_const, β.integral_normed, one_mul]
    calc g x - f x
        = (∫ w : Euc d, κ w * f (x - w)) - (∫ w : Euc d, κ w * f x) := by
          rw [← hf_eq]; rfl
      _ = ∫ w : Euc d, (κ w * f (x - w) - κ w * f x) :=
          (integral_sub hprod_int (hκ_int.mul_const (f x))).symm
      _ = ∫ w : Euc d, κ w * (f (x - w) - f x) :=
          integral_congr_ae (Eventually.of_forall fun w ↦ (mul_sub (κ w) (f (x - w)) (f x)).symm)
  rw [hsub_eq, ← Real.norm_eq_abs]
  calc ‖∫ w : Euc d, κ w * (f (x - w) - f x)‖
      ≤ ∫ w : Euc d, κ w * ε := by
        refine norm_integral_le_of_norm_le (hκ_int.mul_const ε) (Eventually.of_forall fun w ↦ ?_)
        by_cases hw : w ∈ tsupport κ
        · have hw_norm : ‖w‖ ≤ h := by
            have hm := hw; rw [show κ = β.normed volume from rfl, β.tsupport_normed_eq] at hm
            rwa [mem_closedBall_zero_iff] at hm
          have hdist_lt : dist (x - w) x < δ := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            exact hw_norm.trans_lt (half_lt_self hδ_pos)
          have hf_lt : |f (x - w) - f x| ≤ ε := by
            simpa [Real.dist_eq] using (hδ hdist_lt).le
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (β.nonneg_normed w)]
          exact mul_le_mul_of_nonneg_left hf_lt (β.nonneg_normed w)
        · rw [image_eq_zero_of_notMem_tsupport hw, zero_mul, zero_mul, norm_zero]
    _ = ε := by rw [integral_mul_const, β.integral_normed, one_mul]

/-- **One-time marginal uniqueness**: on a uniformly $C^{2,\alpha}$ defining-function domain
$\Omega \subseteq \mathbb{R}^d$ ($\alpha \in (0, 1)$), any two Neumann submartingale path-law
families $P_1, P_2$ have identical one-time evaluation marginals
$(P_1(z)).\mathrm{map}(\omega \mapsto \omega(t)) =
(P_2(z)).\mathrm{map}(\omega \mapsto \omega(t))$ for all $z \in \mathbb{R}^d$ and
$t \in \mathbb{R}_{\ge 0}$. -/
theorem eval_map_eq_of_isNeumannSubmartingaleFamily {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω)
    (hα : 0 < α ∧ α < 1)
    {P₁ P₂ : EuclideanSpace ℝ (Fin d) → Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hP₁ : IsNeumannSubmartingaleFamily Ω P₁) (hP₂ : IsNeumannSubmartingaleFamily Ω P₂)
    (z : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    (P₁ z).map (fun ω ↦ ω t) = (P₂ z).map (fun ω ↦ ω t) := by
  by_cases hz : z ∈ closure Ω
  · have : IsProbabilityMeasure (P₁ z) := hP₁.1.isProbabilityMeasure z
    have : IsProbabilityMeasure (P₂ z) := hP₂.1.isProbabilityMeasure z
    have hev_m : Measurable (fun ω : C(ℝ≥0, Euc d) ↦ ω t) := ContinuousMap.measurable_eval t
    have : IsProbabilityMeasure ((P₁ z).map (fun ω ↦ ω t)) :=
      ⟨by rw [Measure.map_apply hev_m .univ, preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure ((P₂ z).map (fun ω ↦ ω t)) :=
      ⟨by rw [Measure.map_apply hev_m .univ, preimage_univ, measure_univ]⟩
    have hsmooth_eq : ∀ g : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
        ∫ ω, g (ω t) ∂P₁ z = ∫ ω, g (ω t) ∂P₂ z := by
      intro g hg_cd hg_cpt
      obtain ⟨Mg_r, hMg_r⟩ := hg_cpt.exists_bound_of_continuous hg_cd.continuous
      let Mg : ℝ := max 0 Mg_r
      have hMg_nn : 0 ≤ Mg := le_max_left 0 Mg_r
      have hg_bd : ∀ x, |g x| ≤ Mg := fun x ↦ by
        have hx : |g x| ≤ Mg_r := by simpa [Real.norm_eq_abs] using hMg_r x
        exact hx.trans (le_max_right 0 Mg_r)
      let F₁ : ℝ≥0 → ℝ := fun s ↦ ∫ ω, g (ω s) ∂P₁ z
      let F₂ : ℝ≥0 → ℝ := fun s ↦ ∫ ω, g (ω s) ∂P₂ z
      have hF_cont (Q : Euc d → Measure C(ℝ≥0, Euc d)) (hQ : IsNeumannSubmartingaleFamily Ω Q) :
          Continuous (fun s : ℝ≥0 ↦ ∫ ω, g (ω s) ∂Q z) := by
        have : IsProbabilityMeasure (Q z) := hQ.1.isProbabilityMeasure z
        rw [continuous_iff_seqContinuous]; intro sseq s₀ hsseq
        exact tendsto_integral_of_dominated_convergence (fun _ ↦ Mg)
          (fun n ↦ (hg_cd.continuous.measurable.comp
            (ContinuousMap.measurable_eval (sseq n))).aestronglyMeasurable)
          (integrable_const Mg)
          (fun n ↦ .of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hg_bd _))
          (.of_forall fun ω ↦ (hg_cd.continuous.comp ω.continuous).tendsto s₀ |>.comp hsseq)
      have hF_bd (Q : Euc d → Measure C(ℝ≥0, Euc d)) (hQ : IsNeumannSubmartingaleFamily Ω Q)
          (s : ℝ≥0) : |∫ ω, g (ω s) ∂Q z| ≤ Mg := by
        have : IsProbabilityMeasure (Q z) := hQ.1.isProbabilityMeasure z
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (C := Mg)
          (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hg_bd _))).trans_eq (by simp)
      have hlap_eq : ∀ lam : ℝ, 0 < lam →
          ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * F₁ s.toNNReal =
            ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * F₂ s.toNNReal := by
        intro lam hlam
        obtain ⟨u_cl, -, -, hu_eq⟩ := laplace_integral_eq_of_isNeumannSubmartingaleFamily
          lam Mg hΩ hα hlam hg_cd hg_cpt hMg_nn hg_bd
        exact (hu_eq hP₁ z hz).trans (hu_eq hP₂ z hz).symm
      exact congrFun (eq_of_laplace_integral_eq (hF_cont P₁ hP₁) (hF_cont P₂ hP₂)
        ⟨Mg, hF_bd P₁ hP₁⟩ ⟨Mg, hF_bd P₂ hP₂⟩ hlap_eq) t
    have hcpt_eq : ∀ f_c : Euc d → ℝ, Continuous f_c → HasCompactSupport f_c →
        ∫ ω, f_c (ω t) ∂P₁ z = ∫ ω, f_c (ω t) ∂P₂ z := by
      intro f_c hfc_cont hfc_cpt
      obtain ⟨Mfc, hMfc⟩ := hfc_cpt.exists_bound_of_continuous hfc_cont
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨g, hg_cd, hg_cpt, hgf⟩ := exists_smooth_cpt_uniform_approx hfc_cont hfc_cpt
        (half_pos hε)
      obtain ⟨Mg, hMg⟩ := hg_cpt.exists_bound_of_continuous hg_cd.continuous
      have hfc_int (Q : Measure C(ℝ≥0, Euc d)) [IsProbabilityMeasure Q] :
          Integrable (fun ω ↦ f_c (ω t)) Q :=
        Integrable.mono' (integrable_const Mfc)
          (hfc_cont.measurable.comp hev_m).aestronglyMeasurable
          (.of_forall fun ω ↦ hMfc (ω t))
      have hg_int (Q : Measure C(ℝ≥0, Euc d)) [IsProbabilityMeasure Q] :
          Integrable (fun ω ↦ g (ω t)) Q :=
        Integrable.mono' (integrable_const Mg)
          (hg_cd.continuous.measurable.comp hev_m).aestronglyMeasurable
          (.of_forall fun ω ↦ hMg (ω t))
      have hdiff_Q (Q : Measure C(ℝ≥0, Euc d)) [IsProbabilityMeasure Q] :
          |(∫ ω, g (ω t) ∂Q) - (∫ ω, f_c (ω t) ∂Q)| ≤ ε / 2 := by
        rw [← integral_sub (hg_int Q) (hfc_int Q), ← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (C := ε / 2)
          (.of_forall fun ω : C(ℝ≥0, Euc d) ↦
            (Real.norm_eq_abs _).trans_le (hgf (ω t)))).trans_eq (by simp)
      have heq_g := hsmooth_eq g hg_cd hg_cpt
      have hd1 := abs_le.mp (hdiff_Q (P₁ z)); have hd2 := abs_le.mp (hdiff_Q (P₂ z))
      dsimp only [Euc] at heq_g hd1 hd2 ⊢
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hd1.1, hd1.2, hd2.1, hd2.2, heq_g],
        by linarith [hd1.1, hd1.2, hd2.1, hd2.2, heq_g]⟩
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    rw [integral_map hev_m.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_map hev_m.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    let χ (k : ℕ) : ContDiffBump (0 : Euc d) :=
      { rIn := (k : ℝ) + 1, rOut := (k : ℝ) + 2, rIn_pos := by positivity,
        rIn_lt_rOut := by linarith }
    let fk (k : ℕ) (x : Euc d) : ℝ := χ k x * f x
    have hfk_eq (k : ℕ) : ∫ ω, fk k (ω t) ∂P₁ z = ∫ ω, fk k (ω t) ∂P₂ z :=
      hcpt_eq (fk k) (((χ k).contDiff (n := (⊤ : ℕ∞))).continuous.mul f.continuous)
        (χ k).hasCompactSupport.mul_right
    have htend_fk (Q : Measure C(ℝ≥0, Euc d)) [IsProbabilityMeasure Q] :
        Tendsto (fun k : ℕ ↦ ∫ ω, fk k (ω t) ∂Q) atTop (𝓝 (∫ ω, f (ω t) ∂Q)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun k ↦ ((((χ k).contDiff (n := (⊤ : ℕ∞))).continuous.mul f.continuous).measurable.comp
          hev_m).aestronglyMeasurable)
        (integrable_const ‖f‖) (fun k ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
      · dsimp only [fk]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (χ k).nonneg]
        exact (mul_le_mul (χ k).le_one (f.norm_coe_le_norm (ω t)) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul ‖f‖)
      · obtain ⟨k₀, hk₀⟩ := exists_nat_ge ‖ω t‖
        refine tendsto_nhds_of_eventually_eq ((eventually_ge_atTop k₀).mono fun k hk ↦ ?_)
        dsimp only [fk]
        have hmem : ω t ∈ closedBall (0 : Euc d) ((k : ℝ) + 1) := by
          rw [mem_closedBall_zero_iff]
          linarith [hk₀, (Nat.cast_le (α := ℝ)).mpr hk]
        rw [(χ k).one_of_mem_closedBall hmem, one_mul]
    exact tendsto_nhds_unique (htend_fk (P₁ z)) (by simpa only [← hfk_eq] using htend_fk (P₂ z))
  · rw [hP₁.2.1 z hz, hP₂.2.1 z hz]

/-- **Global uniqueness of Neumann submartingale path-law families**: on any open Euclidean domain
$\Omega \subseteq \mathbb{R}^d$ satisfying the uniform $C^{2,\alpha}$ defining-function boundary
condition (`HasCkHolderDefiningBoundary 2 α r₀ M Ω` with $\alpha \in (0, 1)$), any two Neumann
submartingale continuous-path law families $P_1$ and $P_2$ on $\Omega$ coincide identically:
$P_1 = P_2$. -/
theorem isNeumannSubmartingaleFamily_unique {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω)
    (hα : 0 < α ∧ α < 1)
    {P₁ P₂ : EuclideanSpace ℝ (Fin d) → Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hP₁ : IsNeumannSubmartingaleFamily Ω P₁) (hP₂ : IsNeumannSubmartingaleFamily Ω P₂) :
    P₁ = P₂ := by
  have hfdd : ∀ (n : ℕ) (I : Finset ℝ≥0), I.card = n → ∀ z : Euc d,
      (P₁ z).map (ContinuousMap.evalFinset I) = (P₂ z).map (ContinuousMap.evalFinset I) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro I hcard z
      have : IsProbabilityMeasure (P₁ z) := hP₁.1.isProbabilityMeasure z
      have : IsProbabilityMeasure (P₂ z) := hP₂.1.isProbabilityMeasure z
      have heval_m : Measurable (ContinuousMap.evalFinset I : C(ℝ≥0, Euc d) → (I → Euc d)) :=
        ContinuousMap.measurable_evalFinset I
      have hprob₁ : IsProbabilityMeasure ((P₁ z).map (ContinuousMap.evalFinset I)) :=
        ⟨by rw [Measure.map_apply heval_m .univ, preimage_univ, measure_univ]⟩
      have hprob₂ : IsProbabilityMeasure ((P₂ z).map (ContinuousMap.evalFinset I)) :=
        ⟨by rw [Measure.map_apply heval_m .univ, preimage_univ, measure_univ]⟩
      rcases I.eq_empty_or_nonempty with rfl | hI
      · refine Measure.ext fun S hS ↦ ?_
        rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
        · simp
        · have huniv : S = univ := eq_univ_of_forall fun y' ↦ by
            have heq : y' = y := funext fun i ↦ Finset.notMem_empty i.1 i.2 |>.elim
            rwa [heq]
          rw [huniv, @measure_univ _ _ _ hprob₁, @measure_univ _ _ _ hprob₂]
      · let s : ℝ≥0 := I.min' hI
        have hsI : s ∈ I := Finset.min'_mem I hI
        let J : Finset ℝ≥0 := I.erase s
        let K : Finset ℝ≥0 := J.image (· - s)
        have hK_lt : K.card < n := by
          rw [← hcard]
          exact Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem hsI)
        have hK_eq : ∀ x : Euc d,
            (P₁ x).map (ContinuousMap.evalFinset K) = (P₂ x).map (ContinuousMap.evalFinset K) :=
          ih K.card hK_lt K rfl
        refine ext_of_generate_finite
          (Set.pi univ '' Set.pi univ fun _ : I ↦ {B : Set (Euc d) | MeasurableSet B})
          generateFrom_pi.symm isPiSystem_pi (fun R hR ↦ ?_)
          (by rw [@measure_univ _ _ _ hprob₁, @measure_univ _ _ _ hprob₂])
        rcases hR with ⟨A, hA_mem, rfl⟩
        have hA_m : ∀ i : I, MeasurableSet (A i) := fun i ↦ hA_mem i (mem_univ i)
        have hpi_m : MeasurableSet (Set.pi univ A) := MeasurableSet.univ_pi hA_m
        let indSet (S : Set (Euc d)) (x : Euc d) : ℝ := S.indicator (fun _ ↦ (1 : ℝ)) x
        have hind_m {S : Set (Euc d)} (hS : MeasurableSet S) : Measurable (indSet S) :=
          measurable_const.indicator hS
        have hind_bd (S : Set (Euc d)) (x : Euc d) : |indSet S x| ≤ 1 := by
          dsimp only [indSet]; by_cases hx : x ∈ S <;> simp [hx]
        let G : C(ℝ≥0, Euc d) → ℝ := fun w ↦ indSet (A ⟨s, hsI⟩) (w s)
        have hG_m : Measurable G := (hind_m (hA_m ⟨s, hsI⟩)).comp (ContinuousMap.measurable_eval s)
        have hG_bd : ∀ w, |G w| ≤ 1 := fun w ↦ hind_bd _ _
        let φK : (K → Euc d) → ℝ := fun y ↦
          ∏ j : J, indSet (A ⟨j.1, Finset.mem_of_mem_erase j.2⟩)
            (y ⟨j.1 - s, Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩⟩)
        have hφK_m : Measurable φK := Finset.univ.measurable_prod fun j _ ↦
          (hind_m (hA_m ⟨j.1, Finset.mem_of_mem_erase j.2⟩)).comp (measurable_pi_apply _)
        have hφK_bd : ∀ y, |φK y| ≤ 1 := fun y ↦ by
          dsimp only [φK]; rw [Finset.abs_prod]
          calc ∏ j : J, |indSet (A ⟨j.1, Finset.mem_of_mem_erase j.2⟩)
                (y ⟨j.1 - s, Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩⟩)|
              ≤ ∏ _j : J, (1 : ℝ) := by gcongr with j _; exact hind_bd _ _
            _ = 1 := Finset.prod_const_one
        let H : C(ℝ≥0, Euc d) → ℝ := φK ∘ ContinuousMap.evalFinset K
        have hH_m : Measurable H := hφK_m.comp (ContinuousMap.measurable_evalFinset K)
        have hH_bd : ∀ w, |H w| ≤ 1 := fun w ↦ hφK_bd _
        have hprod_ind (ω : C(ℝ≥0, Euc d)) :
            (ContinuousMap.evalFinset I ⁻¹' Set.pi univ A).indicator (1 : C(ℝ≥0, Euc d) → ℝ) ω =
              G (pathStop s ω) * H (pathShift s ω) := by
          have hG_ev : G (pathStop s ω) = indSet (A ⟨s, hsI⟩) (ω s) := by
            dsimp only [G]; rw [pathStop_apply, min_self]
          have hH_ev : H (pathShift s ω) =
              ∏ j : J, indSet (A ⟨j.1, Finset.mem_of_mem_erase j.2⟩) (ω j.1) := by
            dsimp only [H, φK, Function.comp_apply]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hsj : s ≤ j.1 := Finset.min'_le I j.1 (Finset.mem_of_mem_erase j.2)
            rw [ContinuousMap.evalFinset_apply, pathShift_apply, tsub_add_cancel_of_le hsj]
          rw [hG_ev, hH_ev]
          by_cases hmem : ω ∈ ContinuousMap.evalFinset I ⁻¹' Set.pi univ A
          · rw [indicator_of_mem hmem, Pi.one_apply]
            have hall : ∀ i : I, ω i.1 ∈ A i := fun i ↦ by
              simpa only [ContinuousMap.evalFinset_apply] using hmem i (mem_univ i)
            have h1 : indSet (A ⟨s, hsI⟩) (ω s) = 1 := indicator_of_mem (hall ⟨s, hsI⟩) _
            have h2 : ∀ j : J, indSet (A ⟨j.1, Finset.mem_of_mem_erase j.2⟩) (ω j.1) = 1 :=
              fun j ↦ indicator_of_mem (hall ⟨j.1, Finset.mem_of_mem_erase j.2⟩) _
            rw [h1, Finset.prod_eq_one fun j _ ↦ h2 j, mul_one]
          · rw [indicator_of_notMem hmem]
            simp only [mem_preimage, mem_univ_pi, ContinuousMap.evalFinset_apply, not_forall]
              at hmem
            obtain ⟨i, hi_not⟩ := hmem
            by_cases his : i.1 = s
            · have hi_eq : i = ⟨s, hsI⟩ := Subtype.ext his
              rw [hi_eq] at hi_not
              rw [show indSet (A ⟨s, hsI⟩) (ω s) = 0 from indicator_of_notMem hi_not _, zero_mul]
            · have hj_mem : i.1 ∈ J := Finset.mem_erase.mpr ⟨his, i.2⟩
              have hp0 : (∏ j : J, indSet (A ⟨j.1, Finset.mem_of_mem_erase j.2⟩) (ω j.1)) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ (⟨i.1, hj_mem⟩ : J))
                  (by simpa only [Subtype.eta] using indicator_of_notMem hi_not _)
              rw [hp0, mul_zero]
        have htail_eq (x : Euc d) : ∫ ω', H ω' ∂P₁ x = ∫ ω', H ω' ∂P₂ x := by
          dsimp only [H, Function.comp_apply]
          rw [← integral_map (ContinuousMap.measurable_evalFinset K).aemeasurable
              hφK_m.aestronglyMeasurable,
            ← integral_map (ContinuousMap.measurable_evalFinset K).aemeasurable
              hφK_m.aestronglyMeasurable,
            hK_eq x]
        let ψ₁ : Euc d → ℝ := fun x ↦ ∫ ω', H ω' ∂P₁ x
        have hψ₁_m : Measurable ψ₁ := by
          have hm := measurable_integral_pathLaw hP₁.1
            (F := fun p : Unit × Euc d × C(ℝ≥0, Euc d) ↦ H p.2.2)
            (hH_m.comp measurable_snd.snd)
          exact hm.comp ((measurable_const (a := ())).prodMk measurable_id)
        have hrect_int_eq :
            ∫ ω, (ContinuousMap.evalFinset I ⁻¹' Set.pi univ A).indicator
                (1 : C(ℝ≥0, Euc d) → ℝ) ω ∂P₁ z =
              ∫ ω, (ContinuousMap.evalFinset I ⁻¹' Set.pi univ A).indicator
                (1 : C(ℝ≥0, Euc d) → ℝ) ω ∂P₂ z := by
          simp_rw [hprod_ind]
          rw [hP₁.1.markov_integral s z hG_m hH_m hG_bd hH_bd,
            hP₂.1.markov_integral s z hG_m hH_m hG_bd hH_bd]
          have hcongr₂ : (fun ω : C(ℝ≥0, Euc d) ↦ G (pathStop s ω) * ∫ ω', H ω' ∂P₂ (ω s)) =
              fun ω ↦ indSet (A ⟨s, hsI⟩) (ω s) * ψ₁ (ω s) := by
            ext ω; dsimp only [G, ψ₁]; rw [pathStop_apply, min_self, htail_eq (ω s)]
          have hcongr₁ : (fun ω : C(ℝ≥0, Euc d) ↦ G (pathStop s ω) * ∫ ω', H ω' ∂P₁ (ω s)) =
              fun ω ↦ indSet (A ⟨s, hsI⟩) (ω s) * ψ₁ (ω s) := by
            ext ω; dsimp only [G, ψ₁]; rw [pathStop_apply, min_self]
          rw [hcongr₁, hcongr₂]
          let Φs : Euc d → ℝ := fun x ↦ indSet (A ⟨s, hsI⟩) x * ψ₁ x
          have hΦs_m : Measurable Φs := (hind_m (hA_m ⟨s, hsI⟩)).mul hψ₁_m
          change ∫ ω, Φs (ω s) ∂P₁ z = ∫ ω, Φs (ω s) ∂P₂ z
          rw [← integral_map (ContinuousMap.measurable_eval s).aemeasurable
              hΦs_m.aestronglyMeasurable,
            ← integral_map (ContinuousMap.measurable_eval s).aemeasurable
              hΦs_m.aestronglyMeasurable,
            eval_map_eq_of_isNeumannSubmartingaleFamily hΩ hα hP₁ hP₂ z s]
        have hprob_of_int (Q : Measure C(ℝ≥0, Euc d)) [IsProbabilityMeasure Q] :
            (Q.map (ContinuousMap.evalFinset I)) (Set.pi univ A) =
              ENNReal.ofReal (∫ ω, (ContinuousMap.evalFinset I ⁻¹' Set.pi univ A).indicator
                (1 : C(ℝ≥0, Euc d) → ℝ) ω ∂Q) := by
          rw [Measure.map_apply heval_m hpi_m,
            integral_indicator_one (hpi_m.preimage heval_m), Measure.real_def,
            ENNReal.ofReal_toReal (measure_ne_top Q _)]
        rw [hprob_of_int (P₁ z), hprob_of_int (P₂ z), hrect_int_eq]
  ext z : 1
  have : IsProbabilityMeasure (P₁ z) := hP₁.1.isProbabilityMeasure z
  exact Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦ hfdd I.card I rfl z

end LaplaceInjectivityAndUniqueness

end

end PaperLib.ProbabilityTheory
