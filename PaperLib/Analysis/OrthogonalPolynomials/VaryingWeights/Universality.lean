module

public import PaperLib.Analysis.OrthogonalPolynomials.VaryingWeights.DiscreteCoulomb
public import PaperLib.Analysis.OrthogonalPolynomials.VaryingWeights.Equilibrium
public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.RandomMatrixUniversality.BulkCorrelation
public import PaperLib.Probability.RandomMatrixUniversality.DysonAiryEdge
public import Mathlib.Analysis.Analytic.Basic

import PaperLib.Analysis.Complex.LogarithmicPotential.SpecialMeasures
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Varying-Weight Orthogonal Polynomial Universality: Bulk, Soft Edge, and Discrete Coulomb

This module establishes canonical universality interfaces and supporting potential-theoretic and
kernel calculus for continuous varying exponential orthogonal polynomial ensembles
$w_n(x) = \mathrm{e}^{-n V(x)}$ on $\mathbb{R}$ and discrete varying orthogonal polynomial /
Coulomb-gas ensembles on quantized node lattices $\Lambda_N(\rho) \subset (0, 1)$:

1. **Regular constrained Coulomb equilibria, external-field density uniqueness, and the discrete
   sine kernel** (proved under standard Lean axioms): the Baik--Kriecherbauer--McLaughlin--Miller
   finite-band regularity predicate
   (`PaperLib.MeasureTheory.IsRegularConstrainedCoulombEquilibrium`), compact support and global
   uniqueness of continuous external-field equilibrium densities
   (`PaperLib.MeasureTheory.hasCompactSupport_of_isExternalFieldEquilibrium_withDensity`,
   `PaperLib.MeasureTheory.eq_of_isExternalFieldEquilibrium_withDensity`), the discrete varying
   Coulomb weight (`PaperLib.Polynomial.discreteCoulombVaryingWeight`), and the $\beta$-rescaled
   discrete sine kernel (`PaperLib.Polynomial.discreteSineKernel`) with diagonal, off-diagonal,
   symmetry, joint continuity, and uniform bound properties.
2. **Canonical published universality megatheorems**:
   * `PaperLib.Polynomial.levinLubinsky_bulk_universality`: continuous equilibrium density
     existence, compact-bulk diagonal density convergence, global $O(n)$ diagonal
     Christoffel--Darboux bound, and locally uniform bulk Dyson sine-kernel universality for $C^2$
     admissible confining potentials (Levin--Lubinsky 2008; Totik 2000; Saff--Totik 1997;
     Deift--Kriecherbauer--McLaughlin 1998).
   * `PaperLib.Polynomial.deiftZhou_softEdge_universality`: single-interval support $(x^-, x^+)$,
     right square-root edge asymptotics $\kappa_V(x) / \sqrt{x^+ - x} \to C_{\mathrm{edge}} > 0$,
     locally uniform soft-edge Airy-kernel universality at scale
     $((\pi C_{\mathrm{edge}})^{2/3} n^{2/3})^{-1}$, and uniform bulk-sqrt / right-exponential
     diagonal Airy barrier for real-analytic strictly convex admissible potentials
     (Deift--Kriecherbauer--McLaughlin--Venakides--Zhou 1999).
   * `PaperLib.VaryingWeights.baikKriecherbauerMcLaughlinMiller_discreteCoulomb_uniform_bulk`:
     uniform $O(n^{-1})$ microscopic discrete sine-kernel universality over closed unsaturated band
     subintervals $[a, b] \subset (0, 1)$ on quantized midpoint node lattices in the proportional
     regime $n_k = \beta N_k$ (Baik--Kriecherbauer--McLaughlin--Miller 2007), yielding uniform band
     diagonal convergence and single-point bulk universality as `@[megatheorem_corollary]` theorems.
3. **Ergonomic interfaces, pointwise corollaries, and unconditional witnesses**:
   `@[megatheorem_corollary]` equilibrium-density selector and pointwise bulk/edge limits, paired
   with an unconditional Gaussian $V(x) = x^2 / 2$ bulk-and-edge universality witness and an
   explicit aliasing / contraction-failure sharpness counterexample on $s\mathbb{Z}$ at
   $\beta = 4/5$, $s = 6/5$ proved strictly under standard Lean axioms.

## Main declarations

* `PaperLib.MeasureTheory.IsRegularConstrainedCoulombEquilibrium`,
  `PaperLib.MeasureTheory.isRegularConstrainedCoulombEquilibrium_strict_variational`,
  `PaperLib.MeasureTheory.not_isRegularConstrainedCoulombEquilibrium_of_critical_void_or_saturated`,
  `PaperLib.MeasureTheory.hasCompactSupport_of_isExternalFieldEquilibrium_withDensity`,
  `PaperLib.MeasureTheory.eq_of_isExternalFieldEquilibrium_withDensity`.
* `PaperLib.Polynomial.discreteCoulombVaryingWeight`, `PaperLib.Polynomial.discreteSineKernel`,
  `PaperLib.Polynomial.discreteSineKernel_self`, `PaperLib.Polynomial.discreteSineKernel_of_ne`,
  `PaperLib.Polynomial.discreteSineKernel_symm`,
  `PaperLib.Polynomial.continuous_uncurry_discreteSineKernel`,
  `PaperLib.Polynomial.abs_discreteSineKernel_le`.
* `PaperLib.Polynomial.levinLubinsky_bulk_universality`,
  `PaperLib.Polynomial.deiftZhou_softEdge_universality`,
  `PaperLib.VaryingWeights.baikKriecherbauerMcLaughlinMiller_discreteCoulomb_uniform_bulk`.
* `PaperLib.Polynomial.baikKriecherbauerMcLaughlinMiller_discreteCoulomb_diag`,
  `PaperLib.Polynomial.baikKriecherbauerMcLaughlinMiller_discreteCoulomb_universality`,
  `PaperLib.Polynomial.varyingExpEquilibriumDensity`,
  `PaperLib.Polynomial.varyingExpEquilibriumDensity_spec`,
  `PaperLib.Polynomial.varyingExpEquilibriumDensity_half_sq`,
  `PaperLib.Polynomial.tendsto_varyingExpKernel_bulk_sineKernel`,
  `PaperLib.Polynomial.exists_rescaled_varyingExpKernel_diag_le`,
  `PaperLib.Polynomial.tendsto_varyingExpKernel_softEdge_airyKernel`,
  `PaperLib.Polynomial.tendsto_discreteCoulombKernel_diag_at_nodeSeq`.
* `PaperLib.Polynomial.gaussian_half_sq_bulk_and_softEdge_universality`,
  `PaperLib.Polynomial.discreteSineKernel_unmultiplied_aliasing_counterexample`.

## References

* J. Baik, T. Kriecherbauer, K. T.-R. McLaughlin, and P. D. Miller (2007),
  *Discrete Orthogonal Polynomials: Asymptotics and Applications*, Annals of Mathematics Studies
  Vol. 164, Princeton University Press, Section 2.1 and Chapter 7 (Theorem 7.1, Lemmas 7.12--7.13,
  pp. 185--188), DOI `10.1515/9781400837137`, ISBN `9781400837137`.
* P. Deift, T. Kriecherbauer, and K. T.-R. McLaughlin (1998), *New Results on the Equilibrium
  Measure for Logarithmic Potentials in the Presence of an External Field*, J. Approx. Theory
  **95**, 388--475, DOI `10.1006/jath.1997.3229`.
* P. Deift, T. Kriecherbauer, K. T.-R. McLaughlin, S. Venakides, and X. Zhou (1999),
  *Uniform asymptotics for polynomials orthogonal with respect to varying exponential weights and
  applications to universality questions in random matrix theory*, Comm. Pure Appl. Math.
  **52**(11), 1335--1425, DOI `10.1002/(sici)1097-0312(199911)52:11<1335::aid-cpa1>3.0.co;2-1`;
  and *Strong asymptotics of orthogonal polynomials with respect to exponential weights*,
  Comm. Pure Appl. Math. **52**(12), 1491--1552.
* E. Levin and D. S. Lubinsky (2008), *Universality limits in the bulk for varying measures*,
  Adv. Math. **219**(3), 743--779, DOI `10.1016/j.aim.2008.06.010`.
* E. B. Saff and V. Totik (1997), *Logarithmic Potentials with External Fields*, Springer,
  DOI `10.1007/978-3-662-03329-6`.
* V. Totik (2000), *Asymptotics for Christoffel functions with varying weights*,
  Adv. in Appl. Math. **25**(4), 322--351, DOI `10.1006/aama.2000.0698`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Topology

/-! ### Part 1: Regular Constrained Equilibria, Density Uniqueness, and Discrete Sine Kernel -/

namespace PaperLib.MeasureTheory

/-- **Regular $(\beta, \rho)$-constrained Coulomb equilibrium density** on $[0, 1]$
(Baik, Kriecherbauer, McLaughlin, and Miller 2007, Section 2.1, Definition 2.4 & Assumption 2.5):
$\kappa_V : \mathbb{R} \to \mathbb{R}$ is continuous on $[0, 1]$, vanishes outside $[0, 1]$,
satisfies $0 \le \kappa_V(x) \le \rho(x) / \beta$ on $[0, 1]$, defines an admissible global
minimizer $\mathrm{d}\mu_V = \kappa_V(x)\,\mathrm{d}x$ of `constrainedCoulombEnergy β V ρ`, and
admits a finite partition $0 = a_0 < a_1 < \dots < a_m = 1$ into open void, saturated, and
real-analytic band intervals whose band closures lie strictly inside $(0, 1)$, satisfy strict
variational inequalities in void/saturated intervals (including at the boundary endpoints $0$ and
$1$), forbid consecutive intervals of the same type (excluding birth-of-a-cut, birth-of-a-hole,
and touching-band singularities), and exhibit square-root vanishing or saturation at every band
endpoint. -/
def IsRegularConstrainedCoulombEquilibrium (β : ℝ) (V ρ κ_V : ℝ → ℝ) : Prop :=
  ContinuousOn κ_V (Set.Icc 0 1) ∧
    (∀ x ∉ Set.Icc (0 : ℝ) 1, κ_V x = 0) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ κ_V x ∧ κ_V x ≤ ρ x / β) ∧
    IsConstrainedCoulombAdmissible β ρ
      (MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)) ∧
    (∀ μ : Measure ℝ, IsConstrainedCoulombAdmissible β ρ μ →
      constrainedCoulombEnergy β V ρ
        (MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)) ≤
        constrainedCoulombEnergy β V ρ μ) ∧
    ∃ m : ℕ, 1 ≤ m ∧ ∃ (a : Fin (m + 1) → ℝ) (ℓ : ℝ),
      StrictMono a ∧ a 0 = 0 ∧ a (Fin.last m) = 1 ∧
      (∀ i : Fin m,
        let I_i := Set.Ioo (a i.castSucc) (a i.succ)
        let μ_V := MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)
        ((∀ x ∈ I_i, κ_V x = 0) ∧
          ∀ x ∈ I_i, ℓ < 2 * logPotential μ_V (x : ℂ) +
            β⁻¹ * (V x - logPotential (quantizedNodeMeasure ρ) (x : ℂ))) ∨
        ((∀ x ∈ I_i, κ_V x = ρ x / β) ∧
          ∀ x ∈ I_i, 2 * logPotential μ_V (x : ℂ) +
            β⁻¹ * (V x - logPotential (quantizedNodeMeasure ρ) (x : ℂ)) < ℓ) ∨
        ((∀ x ∈ I_i, 0 < κ_V x ∧ κ_V x < ρ x / β) ∧
          AnalyticOnNhd ℝ κ_V I_i ∧
          ∀ x ∈ I_i, 2 * logPotential μ_V (x : ℂ) +
            β⁻¹ * (V x - logPotential (quantizedNodeMeasure ρ) (x : ℂ)) = ℓ)) ∧
      (∀ i : Fin m,
        (∃ x ∈ Set.Ioo (a i.castSucc) (a i.succ), 0 < κ_V x ∧ κ_V x < ρ x / β) →
          0 < a i.castSucc ∧ a i.succ < 1) ∧
      (∀ i : Fin m,
        (∀ x ∈ Set.Ioo (a i.castSucc) (a i.succ), 0 < κ_V x ∧ κ_V x < ρ x / β) →
          let p := a i.castSucc
          let q := a i.succ
          ((κ_V p = 0 ∧ ∃ c > (0 : ℝ),
              Filter.Tendsto (fun x ↦ κ_V x / Real.sqrt (x - p))
                (nhdsWithin p (Set.Ioi p)) (nhds c)) ∨
            (κ_V p = ρ p / β ∧ ∃ c > (0 : ℝ),
              Filter.Tendsto (fun x ↦ (ρ x / β - κ_V x) / Real.sqrt (x - p))
                (nhdsWithin p (Set.Ioi p)) (nhds c))) ∧
          ((κ_V q = 0 ∧ ∃ c > (0 : ℝ),
              Filter.Tendsto (fun x ↦ κ_V x / Real.sqrt (q - x))
                (nhdsWithin q (Set.Iio q)) (nhds c)) ∨
            (κ_V q = ρ q / β ∧ ∃ c > (0 : ℝ),
              Filter.Tendsto (fun x ↦ (ρ x / β - κ_V x) / Real.sqrt (q - x))
                (nhdsWithin q (Set.Iio q)) (nhds c)))) ∧
      (∀ i j : Fin m, i.val + 1 = j.val →
        let I_i := Set.Ioo (a i.castSucc) (a i.succ)
        let I_j := Set.Ioo (a j.castSucc) (a j.succ)
        ¬ ((∀ x ∈ I_i, κ_V x = 0) ∧ (∀ x ∈ I_j, κ_V x = 0)) ∧
        ¬ ((∀ x ∈ I_i, κ_V x = ρ x / β) ∧ (∀ x ∈ I_j, κ_V x = ρ x / β)) ∧
        ¬ ((∀ x ∈ I_i, 0 < κ_V x ∧ κ_V x < ρ x / β) ∧
          (∀ x ∈ I_j, 0 < κ_V x ∧ κ_V x < ρ x / β))) ∧
      (∀ i : Fin m,
        let I_i := Set.Ioo (a i.castSucc) (a i.succ)
        let μ_V := MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)
        let Φ : ℝ → ℝ := fun x ↦ 2 * logPotential μ_V (x : ℂ) +
          β⁻¹ * (V x - logPotential (quantizedNodeMeasure ρ) (x : ℂ))
        (a i.castSucc = 0 →
          ((∀ x ∈ I_i, κ_V x = 0) → ℓ < Φ 0) ∧
          ((∀ x ∈ I_i, κ_V x = ρ x / β) → Φ 0 < ℓ)) ∧
        (a i.succ = 1 →
          ((∀ x ∈ I_i, κ_V x = 0) → ℓ < Φ 1) ∧
          ((∀ x ∈ I_i, κ_V x = ρ x / β) → Φ 1 < ℓ)))

/-- Definitional expansion of `PaperLib.MeasureTheory.IsRegularConstrainedCoulombEquilibrium`. -/
theorem isRegularConstrainedCoulombEquilibrium_def (β : ℝ) (V ρ κ_V : ℝ → ℝ) :
    IsRegularConstrainedCoulombEquilibrium β V ρ κ_V ↔
      ContinuousOn κ_V (Set.Icc 0 1) ∧
        (∀ x ∉ Set.Icc (0 : ℝ) 1, κ_V x = 0) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ κ_V x ∧ κ_V x ≤ ρ x / β) ∧
        IsConstrainedCoulombAdmissible β ρ
          (MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)) ∧
        (∀ μ : Measure ℝ, IsConstrainedCoulombAdmissible β ρ μ →
          constrainedCoulombEnergy β V ρ
            (MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)) ≤
            constrainedCoulombEnergy β V ρ μ) ∧
        ∃ m : ℕ, 1 ≤ m ∧ ∃ (a : Fin (m + 1) → ℝ) (ℓ : ℝ),
          StrictMono a ∧ a 0 = 0 ∧ a (Fin.last m) = 1 ∧
          (∀ i : Fin m,
            let I_i := Set.Ioo (a i.castSucc) (a i.succ)
            let μ_V := MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)
            ((∀ x ∈ I_i, κ_V x = 0) ∧
              ∀ x ∈ I_i, ℓ < 2 * logPotential μ_V (x : ℂ) +
                β⁻¹ * (V x - logPotential (quantizedNodeMeasure ρ) (x : ℂ))) ∨
            ((∀ x ∈ I_i, κ_V x = ρ x / β) ∧
              ∀ x ∈ I_i, 2 * logPotential μ_V (x : ℂ) +
                β⁻¹ * (V x - logPotential (quantizedNodeMeasure ρ) (x : ℂ)) < ℓ) ∨
            ((∀ x ∈ I_i, 0 < κ_V x ∧ κ_V x < ρ x / β) ∧
              AnalyticOnNhd ℝ κ_V I_i ∧
              ∀ x ∈ I_i, 2 * logPotential μ_V (x : ℂ) +
                β⁻¹ * (V x - logPotential (quantizedNodeMeasure ρ) (x : ℂ)) = ℓ)) ∧
          (∀ i : Fin m,
            (∃ x ∈ Set.Ioo (a i.castSucc) (a i.succ), 0 < κ_V x ∧ κ_V x < ρ x / β) →
              0 < a i.castSucc ∧ a i.succ < 1) ∧
          (∀ i : Fin m,
            (∀ x ∈ Set.Ioo (a i.castSucc) (a i.succ), 0 < κ_V x ∧ κ_V x < ρ x / β) →
              let p := a i.castSucc
              let q := a i.succ
              ((κ_V p = 0 ∧ ∃ c > (0 : ℝ),
                  Filter.Tendsto (fun x ↦ κ_V x / Real.sqrt (x - p))
                    (nhdsWithin p (Set.Ioi p)) (nhds c)) ∨
                (κ_V p = ρ p / β ∧ ∃ c > (0 : ℝ),
                  Filter.Tendsto (fun x ↦ (ρ x / β - κ_V x) / Real.sqrt (x - p))
                    (nhdsWithin p (Set.Ioi p)) (nhds c))) ∧
              ((κ_V q = 0 ∧ ∃ c > (0 : ℝ),
                  Filter.Tendsto (fun x ↦ κ_V x / Real.sqrt (q - x))
                    (nhdsWithin q (Set.Iio q)) (nhds c)) ∨
                (κ_V q = ρ q / β ∧ ∃ c > (0 : ℝ),
                  Filter.Tendsto (fun x ↦ (ρ x / β - κ_V x) / Real.sqrt (q - x))
                    (nhdsWithin q (Set.Iio q)) (nhds c)))) ∧
          (∀ i j : Fin m, i.val + 1 = j.val →
            let I_i := Set.Ioo (a i.castSucc) (a i.succ)
            let I_j := Set.Ioo (a j.castSucc) (a j.succ)
            ¬ ((∀ x ∈ I_i, κ_V x = 0) ∧ (∀ x ∈ I_j, κ_V x = 0)) ∧
            ¬ ((∀ x ∈ I_i, κ_V x = ρ x / β) ∧ (∀ x ∈ I_j, κ_V x = ρ x / β)) ∧
            ¬ ((∀ x ∈ I_i, 0 < κ_V x ∧ κ_V x < ρ x / β) ∧
              (∀ x ∈ I_j, 0 < κ_V x ∧ κ_V x < ρ x / β))) ∧
          (∀ i : Fin m,
            let I_i := Set.Ioo (a i.castSucc) (a i.succ)
            let μ_V := MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)
            let Φ : ℝ → ℝ := fun x ↦ 2 * logPotential μ_V (x : ℂ) +
              β⁻¹ * (V x - logPotential (quantizedNodeMeasure ρ) (x : ℂ))
            (a i.castSucc = 0 →
              ((∀ x ∈ I_i, κ_V x = 0) → ℓ < Φ 0) ∧
              ((∀ x ∈ I_i, κ_V x = ρ x / β) → Φ 0 < ℓ)) ∧
            (a i.succ = 1 →
              ((∀ x ∈ I_i, κ_V x = 0) → ℓ < Φ 1) ∧
              ((∀ x ∈ I_i, κ_V x = ρ x / β) → Φ 1 < ℓ))) := Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.IsRegularConstrainedCoulombEquilibrium`. -/
theorem isRegularConstrainedCoulombEquilibrium_iff (β : ℝ) (V ρ κ_V : ℝ → ℝ) :
    IsRegularConstrainedCoulombEquilibrium β V ρ κ_V ↔
      ContinuousOn κ_V (Set.Icc 0 1) ∧
        (∀ x ∉ Set.Icc (0 : ℝ) 1, κ_V x = 0) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ κ_V x ∧ κ_V x ≤ ρ x / β) ∧
        IsConstrainedCoulombAdmissible β ρ
          (MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)) ∧
        (∀ μ : Measure ℝ, IsConstrainedCoulombAdmissible β ρ μ →
          constrainedCoulombEnergy β V ρ
            (MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)) ≤
            constrainedCoulombEnergy β V ρ μ) ∧
        ∃ m : ℕ, 1 ≤ m ∧ ∃ (a : Fin (m + 1) → ℝ) (ℓ : ℝ),
          StrictMono a ∧ a 0 = 0 ∧ a (Fin.last m) = 1 ∧
          (∀ i : Fin m,
            let I_i := Set.Ioo (a i.castSucc) (a i.succ)
            let μ_V := MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)
            ((∀ x ∈ I_i, κ_V x = 0) ∧
              ∀ x ∈ I_i, ℓ < 2 * logPotential μ_V (x : ℂ) +
                β⁻¹ * (V x - logPotential (quantizedNodeMeasure ρ) (x : ℂ))) ∨
            ((∀ x ∈ I_i, κ_V x = ρ x / β) ∧
              ∀ x ∈ I_i, 2 * logPotential μ_V (x : ℂ) +
                β⁻¹ * (V x - logPotential (quantizedNodeMeasure ρ) (x : ℂ)) < ℓ) ∨
            ((∀ x ∈ I_i, 0 < κ_V x ∧ κ_V x < ρ x / β) ∧
              AnalyticOnNhd ℝ κ_V I_i ∧
              ∀ x ∈ I_i, 2 * logPotential μ_V (x : ℂ) +
                β⁻¹ * (V x - logPotential (quantizedNodeMeasure ρ) (x : ℂ)) = ℓ)) ∧
          (∀ i : Fin m,
            (∃ x ∈ Set.Ioo (a i.castSucc) (a i.succ), 0 < κ_V x ∧ κ_V x < ρ x / β) →
              0 < a i.castSucc ∧ a i.succ < 1) ∧
          (∀ i : Fin m,
            (∀ x ∈ Set.Ioo (a i.castSucc) (a i.succ), 0 < κ_V x ∧ κ_V x < ρ x / β) →
              let p := a i.castSucc
              let q := a i.succ
              ((κ_V p = 0 ∧ ∃ c > (0 : ℝ),
                  Filter.Tendsto (fun x ↦ κ_V x / Real.sqrt (x - p))
                    (nhdsWithin p (Set.Ioi p)) (nhds c)) ∨
                (κ_V p = ρ p / β ∧ ∃ c > (0 : ℝ),
                  Filter.Tendsto (fun x ↦ (ρ x / β - κ_V x) / Real.sqrt (x - p))
                    (nhdsWithin p (Set.Ioi p)) (nhds c))) ∧
              ((κ_V q = 0 ∧ ∃ c > (0 : ℝ),
                  Filter.Tendsto (fun x ↦ κ_V x / Real.sqrt (q - x))
                    (nhdsWithin q (Set.Iio q)) (nhds c)) ∨
                (κ_V q = ρ q / β ∧ ∃ c > (0 : ℝ),
                  Filter.Tendsto (fun x ↦ (ρ x / β - κ_V x) / Real.sqrt (q - x))
                    (nhdsWithin q (Set.Iio q)) (nhds c)))) ∧
          (∀ i j : Fin m, i.val + 1 = j.val →
            let I_i := Set.Ioo (a i.castSucc) (a i.succ)
            let I_j := Set.Ioo (a j.castSucc) (a j.succ)
            ¬ ((∀ x ∈ I_i, κ_V x = 0) ∧ (∀ x ∈ I_j, κ_V x = 0)) ∧
            ¬ ((∀ x ∈ I_i, κ_V x = ρ x / β) ∧ (∀ x ∈ I_j, κ_V x = ρ x / β)) ∧
            ¬ ((∀ x ∈ I_i, 0 < κ_V x ∧ κ_V x < ρ x / β) ∧
              (∀ x ∈ I_j, 0 < κ_V x ∧ κ_V x < ρ x / β))) ∧
          (∀ i : Fin m,
            let I_i := Set.Ioo (a i.castSucc) (a i.succ)
            let μ_V := MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)
            let Φ : ℝ → ℝ := fun x ↦ 2 * logPotential μ_V (x : ℂ) +
              β⁻¹ * (V x - logPotential (quantizedNodeMeasure ρ) (x : ℂ))
            (a i.castSucc = 0 →
              ((∀ x ∈ I_i, κ_V x = 0) → ℓ < Φ 0) ∧
              ((∀ x ∈ I_i, κ_V x = ρ x / β) → Φ 0 < ℓ)) ∧
            (a i.succ = 1 →
              ((∀ x ∈ I_i, κ_V x = 0) → ℓ < Φ 1) ∧
              ((∀ x ∈ I_i, κ_V x = ρ x / β) → Φ 1 < ℓ))) := Iff.rfl

/-- **Strict variational inequalities on the full void and saturated relative interiors** (proved
under standard Lean axioms): every regular $(\beta, \rho)$-constrained Coulomb equilibrium density
admits a variational constant $\ell \in \mathbb{R}$ such that the effective potential
$\Phi(x) = 2 U^{\mu_V}(x) + \beta^{-1}(V(x) - U^{\nu_\rho}(x))$ satisfies $\Phi(x) > \ell$ on the
entire relative interior in $[0, 1]$ of $\{y \in [0, 1] \mid \kappa_V(y) = 0\}$, $\Phi(x) < \ell$
on the entire relative interior in $[0, 1]$ of $\{y \in [0, 1] \mid \kappa_V(y) = \rho(y)/\beta\}$,
and $\Phi(x) = \ell$ at every unsaturated band point $x \in [0, 1]$. -/
theorem isRegularConstrainedCoulombEquilibrium_strict_variational
    {β : ℝ} {V ρ κ_V : ℝ → ℝ}
    (hρ : IsQuantizedNodeDensity ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hreg : IsRegularConstrainedCoulombEquilibrium β V ρ κ_V) :
    let μ_V := MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)
    let Φ : ℝ → ℝ := fun x ↦ 2 * logPotential μ_V (x : ℂ) +
      β⁻¹ * (V x - logPotential (quantizedNodeMeasure ρ) (x : ℂ))
    ∃ ℓ : ℝ,
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        (∃ δ > (0 : ℝ), ∀ y ∈ Set.Icc (0 : ℝ) 1, |y - x| < δ → κ_V y = 0) →
        ℓ < Φ x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        (∃ δ > (0 : ℝ), ∀ y ∈ Set.Icc (0 : ℝ) 1, |y - x| < δ → κ_V y = ρ y / β) →
        Φ x < ℓ) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < κ_V x → κ_V x < ρ x / β → Φ x = ℓ) := by
  dsimp only
  obtain ⟨hcont, _, _, _, _, m, hm, a, ℓ, hmono, ha0, ham, hpart, hband_int, _, hnonadj, hend⟩ :=
    hreg
  have hI_sub : ∀ i : Fin m, Set.Ioo (a i.castSucc) (a i.succ) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun i y hy ↦ ⟨ha0 ▸ (hmono.monotone (Fin.zero_le _)).trans hy.1.le,
      hy.2.le.trans ((hmono.monotone (Fin.le_last _)).trans ham.le)⟩
  have hI_lt : ∀ i : Fin m, a i.castSucc < a i.succ := fun i ↦ hmono i.castSucc_lt_succ
  have hvoid_of_mem : ∀ i : Fin m, (∃ y ∈ Set.Ioo (a i.castSucc) (a i.succ), κ_V y = 0) →
      (∀ z ∈ Set.Ioo (a i.castSucc) (a i.succ), κ_V z = 0) ∧
        ∀ z ∈ Set.Ioo (a i.castSucc) (a i.succ),
          ℓ < 2 * logPotential (volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)) (z : ℂ) +
            β⁻¹ * (V z - logPotential (quantizedNodeMeasure ρ) (z : ℂ)) := by
    intro i ⟨y, hy, hy0⟩
    have hρy : 0 < ρ y / β := div_pos (hρ.2.1 y (hI_sub i hy)) hβ.1
    rcases hpart i with hV | hS | hB
    · exact hV
    · linarith [hS.1 y hy]
    · linarith [(hB.1 y hy).1]
  have hsat_of_mem : ∀ i : Fin m, (∃ y ∈ Set.Ioo (a i.castSucc) (a i.succ), κ_V y = ρ y / β) →
      (∀ z ∈ Set.Ioo (a i.castSucc) (a i.succ), κ_V z = ρ z / β) ∧
        ∀ z ∈ Set.Ioo (a i.castSucc) (a i.succ),
          2 * logPotential (volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)) (z : ℂ) +
            β⁻¹ * (V z - logPotential (quantizedNodeMeasure ρ) (z : ℂ)) < ℓ := by
    intro i ⟨y, hy, hyS⟩
    have hρy : 0 < ρ y / β := div_pos (hρ.2.1 y (hI_sub i hy)) hβ.1
    rcases hpart i with hV | hS | hB
    · linarith [hV.1 y hy]
    · exact hS
    · linarith [(hB.1 y hy).2]
  have hband_of_mem : ∀ i : Fin m,
      (∃ y ∈ Set.Ioo (a i.castSucc) (a i.succ), 0 < κ_V y ∧ κ_V y < ρ y / β) →
      (∀ z ∈ Set.Ioo (a i.castSucc) (a i.succ), 0 < κ_V z ∧ κ_V z < ρ z / β) ∧
        AnalyticOnNhd ℝ κ_V (Set.Ioo (a i.castSucc) (a i.succ)) ∧
        ∀ z ∈ Set.Ioo (a i.castSucc) (a i.succ),
          2 * logPotential (volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)) (z : ℂ) +
            β⁻¹ * (V z - logPotential (quantizedNodeMeasure ρ) (z : ℂ)) = ℓ := by
    intro i ⟨y, hy, hy1, hy2⟩
    rcases hpart i with hV | hS | hB
    · linarith [hV.1 y hy]
    · linarith [hS.1 y hy]
    · exact hB
  have hloc : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      x = 0 ∨ x = 1 ∨ (∃ i : Fin m, x ∈ Set.Ioo (a i.castSucc) (a i.succ)) ∨
        (∃ i j : Fin m, i.val + 1 = j.val ∧ x = a i.succ ∧ a i.succ = a j.castSucc) := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    by_cases hx1 : x = 1
    · exact Or.inr (Or.inl hx1)
    have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hx_lt1 : x < 1 := lt_of_le_of_ne hx.2 hx1
    let S : Finset (Fin (m + 1)) := Finset.univ.filter fun k ↦ a k ≤ x
    have h0S : (0 : Fin (m + 1)) ∈ S := by simp [S, ha0, hx.1]
    let k : Fin (m + 1) := S.max' ⟨0, h0S⟩
    have hk_mem : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hak_le : a k ≤ x := (Finset.mem_filter.mp hk_mem).2
    have hk_lt : k.val < m := by
      by_contra hge
      have hkeq : k = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hkeq, ham] at hak_le
      linarith
    let j : Fin m := ⟨k.val, hk_lt⟩
    have hj_cast : j.castSucc = k := Fin.ext rfl
    have hlt_succ : x < a j.succ := by
      by_contra hle
      push Not at hle
      have hsucc_mem : j.succ ∈ S := by simp [S, hle]
      have hle_max : j.succ ≤ k := Finset.le_max' S j.succ hsucc_mem
      have hval : j.succ.val ≤ k.val := hle_max
      simp only [Fin.val_succ, j] at hval
      omega
    rcases lt_or_eq_of_le (hj_cast ▸ hak_le : a j.castSucc ≤ x) with hlt | heq
    · exact Or.inr (Or.inr (Or.inl ⟨j, hlt, hlt_succ⟩))
    · have hk_pos : 0 < k.val := by
        by_contra h0
        have hk0 : k = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        rw [hj_cast, hk0, ha0] at heq
        linarith
      let i : Fin m := ⟨k.val - 1, by omega⟩
      have hij : i.val + 1 = j.val := by dsimp only [i, j]; omega
      have hisucc : i.succ = j.castSucc :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc, i, j]; omega)
      exact Or.inr (Or.inr (Or.inr ⟨i, j, hij, by rw [hisucc, heq], by rw [hisucc]⟩))
  let i₀ : Fin m := ⟨0, hm⟩
  have hi₀_cast : a i₀.castSucc = 0 := ha0
  let iLast : Fin m := ⟨m - 1, by omega⟩
  have hiLast_succ : a iLast.succ = 1 := by
    have : iLast.succ = Fin.last m :=
      Fin.ext (by simp only [Fin.val_succ, Fin.val_last, iLast]; omega)
    rw [this, ham]
  refine ⟨ℓ, ?_, ?_, ?_⟩
  · intro x hx ⟨δ, hδ, hzero⟩
    rcases hloc x hx with rfl | rfl | ⟨i, hi⟩ | ⟨i, j, hij, hx_eq, hshared⟩
    · let y : ℝ := min (δ / 2) (a i₀.succ / 2)
      have hy_mem : y ∈ Set.Ioo (a i₀.castSucc) (a i₀.succ) := by
        rw [hi₀_cast]
        have hpos : 0 < a i₀.succ := hi₀_cast ▸ hI_lt i₀
        exact ⟨lt_min (half_pos hδ) (half_pos hpos),
          (min_le_right _ _).trans_lt (half_lt_self hpos)⟩
      have hy_zero : κ_V y = 0 := hzero y (hI_sub i₀ hy_mem) (by
        rw [sub_zero, abs_of_pos (hi₀_cast ▸ hy_mem.1)]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ))
      exact ((hend i₀).1 hi₀_cast).1 (hvoid_of_mem i₀ ⟨y, hy_mem, hy_zero⟩).1
    · let y : ℝ := max (1 - δ / 2) ((a iLast.castSucc + 1) / 2)
      have hlt : a iLast.castSucc < 1 := hiLast_succ ▸ hI_lt iLast
      have hy_mem : y ∈ Set.Ioo (a iLast.castSucc) (a iLast.succ) := by
        rw [hiLast_succ]
        exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
          max_lt (by linarith) (by linarith)⟩
      have hy_zero : κ_V y = 0 := hzero y (hI_sub iLast hy_mem) (by
        rw [abs_lt]
        exact ⟨by linarith [le_max_left (1 - δ / 2) ((a iLast.castSucc + 1) / 2)],
          by linarith [hiLast_succ ▸ hy_mem.2]⟩)
      exact ((hend iLast).2 hiLast_succ).1 (hvoid_of_mem iLast ⟨y, hy_mem, hy_zero⟩).1
    · exact (hvoid_of_mem i ⟨x, hi, hzero x hx (by simp [hδ])⟩).2 x hi
    · let y₁ : ℝ := max (x - δ / 2) ((a i.castSucc + a i.succ) / 2)
      have hy₁_mem : y₁ ∈ Set.Ioo (a i.castSucc) (a i.succ) := by
        have hlt := hI_lt i
        exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
          max_lt (by linarith [hx_eq]) (by linarith)⟩
      have hy₁_zero : κ_V y₁ = 0 := hzero y₁ (hI_sub i hy₁_mem) (by
        rw [abs_lt]
        exact ⟨by linarith [le_max_left (x - δ / 2) ((a i.castSucc + a i.succ) / 2)],
          by linarith [hy₁_mem.2, hx_eq]⟩)
      let y₂ : ℝ := min (x + δ / 2) ((a j.castSucc + a j.succ) / 2)
      have hy₂_mem : y₂ ∈ Set.Ioo (a j.castSucc) (a j.succ) := by
        have hlt := hI_lt j
        exact ⟨lt_min (by linarith [hx_eq, hshared]) (by linarith),
          lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      have hy₂_zero : κ_V y₂ = 0 := hzero y₂ (hI_sub j hy₂_mem) (by
        rw [abs_lt]
        exact ⟨by linarith [hy₂_mem.1, hx_eq, hshared],
          by linarith [min_le_left (x + δ / 2) ((a j.castSucc + a j.succ) / 2)]⟩)
      exact absurd ⟨(hvoid_of_mem i ⟨y₁, hy₁_mem, hy₁_zero⟩).1,
        (hvoid_of_mem j ⟨y₂, hy₂_mem, hy₂_zero⟩).1⟩ (hnonadj i j hij).1
  · intro x hx ⟨δ, hδ, hsat⟩
    rcases hloc x hx with rfl | rfl | ⟨i, hi⟩ | ⟨i, j, hij, hx_eq, hshared⟩
    · let y : ℝ := min (δ / 2) (a i₀.succ / 2)
      have hy_mem : y ∈ Set.Ioo (a i₀.castSucc) (a i₀.succ) := by
        rw [hi₀_cast]
        have hpos : 0 < a i₀.succ := hi₀_cast ▸ hI_lt i₀
        exact ⟨lt_min (half_pos hδ) (half_pos hpos),
          (min_le_right _ _).trans_lt (half_lt_self hpos)⟩
      have hy_sat : κ_V y = ρ y / β := hsat y (hI_sub i₀ hy_mem) (by
        rw [sub_zero, abs_of_pos (hi₀_cast ▸ hy_mem.1)]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ))
      exact ((hend i₀).1 hi₀_cast).2 (hsat_of_mem i₀ ⟨y, hy_mem, hy_sat⟩).1
    · let y : ℝ := max (1 - δ / 2) ((a iLast.castSucc + 1) / 2)
      have hlt : a iLast.castSucc < 1 := hiLast_succ ▸ hI_lt iLast
      have hy_mem : y ∈ Set.Ioo (a iLast.castSucc) (a iLast.succ) := by
        rw [hiLast_succ]
        exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
          max_lt (by linarith) (by linarith)⟩
      have hy_sat : κ_V y = ρ y / β := hsat y (hI_sub iLast hy_mem) (by
        rw [abs_lt]
        exact ⟨by linarith [le_max_left (1 - δ / 2) ((a iLast.castSucc + 1) / 2)],
          by linarith [hiLast_succ ▸ hy_mem.2]⟩)
      exact ((hend iLast).2 hiLast_succ).2 (hsat_of_mem iLast ⟨y, hy_mem, hy_sat⟩).1
    · exact (hsat_of_mem i ⟨x, hi, hsat x hx (by simp [hδ])⟩).2 x hi
    · let y₁ : ℝ := max (x - δ / 2) ((a i.castSucc + a i.succ) / 2)
      have hy₁_mem : y₁ ∈ Set.Ioo (a i.castSucc) (a i.succ) := by
        have hlt := hI_lt i
        exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
          max_lt (by linarith [hx_eq]) (by linarith)⟩
      have hy₁_sat : κ_V y₁ = ρ y₁ / β := hsat y₁ (hI_sub i hy₁_mem) (by
        rw [abs_lt]
        exact ⟨by linarith [le_max_left (x - δ / 2) ((a i.castSucc + a i.succ) / 2)],
          by linarith [hy₁_mem.2, hx_eq]⟩)
      let y₂ : ℝ := min (x + δ / 2) ((a j.castSucc + a j.succ) / 2)
      have hy₂_mem : y₂ ∈ Set.Ioo (a j.castSucc) (a j.succ) := by
        have hlt := hI_lt j
        exact ⟨lt_min (by linarith [hx_eq, hshared]) (by linarith),
          lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      have hy₂_sat : κ_V y₂ = ρ y₂ / β := hsat y₂ (hI_sub j hy₂_mem) (by
        rw [abs_lt]
        exact ⟨by linarith [hy₂_mem.1, hx_eq, hshared],
          by linarith [min_le_left (x + δ / 2) ((a j.castSucc + a j.succ) / 2)]⟩)
      exact absurd ⟨(hsat_of_mem i ⟨y₁, hy₁_mem, hy₁_sat⟩).1,
        (hsat_of_mem j ⟨y₂, hy₂_mem, hy₂_sat⟩).1⟩ (hnonadj i j hij).2.1
  · intro x hx hκ_pos hκ_lt
    have hev : ∀ᶠ y in nhdsWithin x (Set.Icc (0 : ℝ) 1), 0 < κ_V y ∧ κ_V y < ρ y / β := by
      have h1 : ∀ᶠ y in nhdsWithin x (Set.Icc (0 : ℝ) 1), 0 < κ_V y :=
        (hcont x hx).eventually (isOpen_Ioi.mem_nhds hκ_pos)
      have h2 : ∀ᶠ y in nhdsWithin x (Set.Icc (0 : ℝ) 1), κ_V y - ρ y / β < 0 :=
        ((hcont x hx).sub ((hρ.1 x hx).div_const β)).eventually
          (isOpen_Iio.mem_nhds (sub_neg.mpr hκ_lt))
      filter_upwards [h1, h2] with y hy1 hy2 using ⟨hy1, sub_neg.mp hy2⟩
    obtain ⟨δ, hδ, hband_ball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    have hband_nbhd : ∀ y ∈ Set.Icc (0 : ℝ) 1, |y - x| < δ → 0 < κ_V y ∧ κ_V y < ρ y / β :=
      fun y hy hd ↦ hband_ball ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hd, hy⟩
    rcases hloc x hx with rfl | rfl | ⟨i, hi⟩ | ⟨i, j, hij, hx_eq, hshared⟩
    · let y : ℝ := min (δ / 2) (a i₀.succ / 2)
      have hy_mem : y ∈ Set.Ioo (a i₀.castSucc) (a i₀.succ) := by
        rw [hi₀_cast]
        have hpos : 0 < a i₀.succ := hi₀_cast ▸ hI_lt i₀
        exact ⟨lt_min (half_pos hδ) (half_pos hpos),
          (min_le_right _ _).trans_lt (half_lt_self hpos)⟩
      have hy_b := hband_nbhd y (hI_sub i₀ hy_mem) (by
        rw [sub_zero, abs_of_pos (hi₀_cast ▸ hy_mem.1)]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ))
      linarith [(hband_int i₀ ⟨y, hy_mem, hy_b⟩).1, hi₀_cast]
    · let y : ℝ := max (1 - δ / 2) ((a iLast.castSucc + 1) / 2)
      have hlt : a iLast.castSucc < 1 := hiLast_succ ▸ hI_lt iLast
      have hy_mem : y ∈ Set.Ioo (a iLast.castSucc) (a iLast.succ) := by
        rw [hiLast_succ]
        exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
          max_lt (by linarith) (by linarith)⟩
      have hy_b := hband_nbhd y (hI_sub iLast hy_mem) (by
        rw [abs_lt]
        exact ⟨by linarith [le_max_left (1 - δ / 2) ((a iLast.castSucc + 1) / 2)],
          by linarith [hiLast_succ ▸ hy_mem.2]⟩)
      linarith [(hband_int iLast ⟨y, hy_mem, hy_b⟩).2, hiLast_succ]
    · exact (hband_of_mem i ⟨x, hi, hκ_pos, hκ_lt⟩).2.2 x hi
    · let y₁ : ℝ := max (x - δ / 2) ((a i.castSucc + a i.succ) / 2)
      have hy₁_mem : y₁ ∈ Set.Ioo (a i.castSucc) (a i.succ) := by
        have hlt := hI_lt i
        exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
          max_lt (by linarith [hx_eq]) (by linarith)⟩
      have hy₁_b := hband_nbhd y₁ (hI_sub i hy₁_mem) (by
        rw [abs_lt]
        exact ⟨by linarith [le_max_left (x - δ / 2) ((a i.castSucc + a i.succ) / 2)],
          by linarith [hy₁_mem.2, hx_eq]⟩)
      let y₂ : ℝ := min (x + δ / 2) ((a j.castSucc + a j.succ) / 2)
      have hy₂_mem : y₂ ∈ Set.Ioo (a j.castSucc) (a j.succ) := by
        have hlt := hI_lt j
        exact ⟨lt_min (by linarith [hx_eq, hshared]) (by linarith),
          lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      have hy₂_b := hband_nbhd y₂ (hI_sub j hy₂_mem) (by
        rw [abs_lt]
        exact ⟨by linarith [hy₂_mem.1, hx_eq, hshared],
          by linarith [min_le_left (x + δ / 2) ((a j.castSucc + a j.succ) / 2)]⟩)
      exact absurd ⟨(hband_of_mem i ⟨y₁, hy₁_mem, hy₁_b⟩).1,
        (hband_of_mem j ⟨y₂, hy₂_mem, hy₂_b⟩).1⟩ (hnonadj i j hij).2.2

/-- **Exclusion of birth-of-a-cut and birth-of-a-hole critical points** (proved under standard Lean
axioms): if $\kappa_V$ has an unsaturated band point $x_{\mathrm{band}} \in [0, 1]$ and a point
$x_0 \in [0, 1]$ with $\Phi(x_0) = \Phi(x_{\mathrm{band}})$ lying in the relative interior in
$[0, 1]$ of either $\{y \in [0, 1] \mid \kappa_V(y) = 0\}$ (birth of a cut) or
$\{y \in [0, 1] \mid \kappa_V(y) = \rho(y)/\beta\}$ (birth of a hole), then $\kappa_V$ cannot
satisfy `IsRegularConstrainedCoulombEquilibrium`. -/
theorem not_isRegularConstrainedCoulombEquilibrium_of_critical_void_or_saturated
    {β : ℝ} {V ρ κ_V : ℝ → ℝ}
    (hρ : IsQuantizedNodeDensity ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {x_band x₀ : ℝ} (hx_band : x_band ∈ Set.Icc (0 : ℝ) 1)
    (hband_pos : 0 < κ_V x_band) (hband_lt : κ_V x_band < ρ x_band / β)
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hcrit :
      (∃ δ > (0 : ℝ), ∀ y ∈ Set.Icc (0 : ℝ) 1, |y - x₀| < δ → κ_V y = 0) ∨
      (∃ δ > (0 : ℝ), ∀ y ∈ Set.Icc (0 : ℝ) 1, |y - x₀| < δ → κ_V y = ρ y / β))
    (hΦ_eq :
      let μ_V := MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)
      2 * logPotential μ_V (x₀ : ℂ) +
        β⁻¹ * (V x₀ - logPotential (quantizedNodeMeasure ρ) (x₀ : ℂ)) =
      2 * logPotential μ_V (x_band : ℂ) +
        β⁻¹ * (V x_band - logPotential (quantizedNodeMeasure ρ) (x_band : ℂ))) :
    ¬ IsRegularConstrainedCoulombEquilibrium β V ρ κ_V := by
  intro hreg
  obtain ⟨ℓ, hvoid, hsat, hband⟩ :=
    isRegularConstrainedCoulombEquilibrium_strict_variational hρ hβ hreg
  have hℓ : 2 * logPotential (volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)) (x_band : ℂ) +
      β⁻¹ * (V x_band - logPotential (quantizedNodeMeasure ρ) (x_band : ℂ)) = ℓ :=
    hband x_band hx_band hband_pos hband_lt
  rcases hcrit with hV | hS
  · linarith [hvoid x₀ hx₀ hV, hΦ_eq, hℓ]
  · linarith [hsat x₀ hx₀ hS, hΦ_eq, hℓ]

/-- Every continuous nonnegative Lebesgue density `κ_V` whose weighted measure
`volume.withDensity (ENNReal.ofReal ∘ κ_V)` satisfies `IsExternalFieldEquilibrium V` has compact
topological support (`HasCompactSupport κ_V`). -/
theorem hasCompactSupport_of_isExternalFieldEquilibrium_withDensity {V κ_V : ℝ → ℝ}
    (hκ_cont : Continuous κ_V) (hκ_nn : ∀ x : ℝ, 0 ≤ κ_V x)
    (hκ_eq : IsExternalFieldEquilibrium V (volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x))) :
    HasCompactSupport κ_V := by
  obtain ⟨R, hsupp⟩ := hκ_eq.2.1
  refine HasCompactSupport.intro (K := Icc (-R) R) isCompact_Icc fun x hx ↦ ?_
  by_contra hne
  have hpos : 0 < κ_V x := lt_of_le_of_ne (hκ_nn x) (Ne.symm hne)
  let U : Set ℝ := (Icc (-R) R)ᶜ ∩ {y : ℝ | κ_V x / 2 < κ_V y}
  have hU_open : IsOpen U :=
    isClosed_Icc.isOpen_compl.inter (isOpen_lt continuous_const hκ_cont)
  have hU_vol : 0 < volume U := hU_open.measure_pos volume ⟨x, hx, half_lt_self hpos⟩
  have hμU_zero : (volume.withDensity fun y ↦ ENNReal.ofReal (κ_V y)) U = 0 :=
    measure_mono_null inter_subset_left hsupp
  rw [withDensity_apply _ hU_open.measurableSet] at hμU_zero
  have hle : ∫⁻ _y in U, ENNReal.ofReal (κ_V x / 2) ∂volume ≤
      ∫⁻ y in U, ENNReal.ofReal (κ_V y) ∂volume :=
    setLIntegral_mono' hU_open.measurableSet fun y hy ↦ ENNReal.ofReal_le_ofReal hy.2.le
  rw [setLIntegral_const, hμU_zero, nonpos_iff_eq_zero] at hle
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr (half_pos hpos)).ne' hU_vol.ne' hle

private lemma map_div_le_smul_uniformMeasure_of_bdd {κ : ℝ → ℝ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M)
    (hsupp : ∀ x : ℝ, x ∉ Icc (-R) R → κ x = 0) (hbdd : ∀ x : ℝ, κ x ≤ M) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (κ x)).map (fun x : ℝ ↦ x / R) ≤
      (((2 * R * M).toNNReal : ℝ≥0∞)) • uniformMeasure (-1 : ℝ) 1 := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.map_apply (by fun_prop) hs, withDensity_apply _ (hs.preimage (by fun_prop)),
    uniformMeasure_neg_one_one_eq_smul_Icc, smul_apply, smul_apply, Measure.restrict_apply hs]
  have hle_pt : ∀ x : ℝ,
      ((fun y : ℝ ↦ y / R) ⁻¹' s).indicator (fun y ↦ ENNReal.ofReal (κ y)) x ≤
        ENNReal.ofReal M * ((fun y : ℝ ↦ R⁻¹ * y) ⁻¹' (s ∩ Icc (-1 : ℝ) 1)).indicator 1 x :=
    fun x ↦ by
      by_cases hx_s : x / R ∈ s
      · by_cases hxR : x ∈ Icc (-R) R
        · have hmem : x ∈ (fun y : ℝ ↦ R⁻¹ * y) ⁻¹' (s ∩ Icc (-1 : ℝ) 1) := by
            change R⁻¹ * x ∈ s ∩ Icc (-1 : ℝ) 1
            rw [show R⁻¹ * x = x / R by ring]
            exact ⟨hx_s, (le_div_iff₀ hR).mpr (by linarith [hxR.1]),
              (div_le_iff₀ hR).mpr (by linarith [hxR.2])⟩
          have hxs' : x ∈ (fun y : ℝ ↦ y / R) ⁻¹' s := hx_s
          rw [indicator_of_mem hxs', indicator_of_mem hmem, Pi.one_apply, mul_one]
          exact ENNReal.ofReal_le_ofReal (hbdd x)
        · simp [Set.mem_preimage, hx_s, hsupp x hxR]
      · simp [Set.mem_preimage, hx_s]
  have hmeas_pre : MeasurableSet ((fun y : ℝ ↦ R⁻¹ * y) ⁻¹' (s ∩ Icc (-1 : ℝ) 1)) :=
    (hs.inter measurableSet_Icc).preimage (by fun_prop)
  rw [← lintegral_indicator (hs.preimage (by fun_prop))]
  calc ∫⁻ x, ((fun y : ℝ ↦ y / R) ⁻¹' s).indicator (fun y ↦ ENNReal.ofReal (κ y)) x ∂volume
      ≤ ∫⁻ x, ENNReal.ofReal M *
          ((fun y : ℝ ↦ R⁻¹ * y) ⁻¹' (s ∩ Icc (-1 : ℝ) 1)).indicator 1 x ∂volume :=
        lintegral_mono hle_pt
    _ = ENNReal.ofReal M * volume ((fun y : ℝ ↦ R⁻¹ * y) ⁻¹' (s ∩ Icc (-1 : ℝ) 1)) := by
        rw [lintegral_const_mul _ (measurable_one.indicator hmeas_pre),
          lintegral_indicator_one hmeas_pre]
    _ = ENNReal.ofReal M * (ENNReal.ofReal R * volume (s ∩ Icc (-1 : ℝ) 1)) := by
        rw [Real.volume_preimage_mul_left (inv_ne_zero hR.ne'), inv_inv, abs_of_pos hR]
    _ = (((2 * R * M).toNNReal : ℝ≥0∞)) • ((2 : ℝ≥0∞)⁻¹ • volume (s ∩ Icc (-1 : ℝ) 1)) := by
        simp only [smul_eq_mul]
        rw [← mul_assoc, ← mul_assoc]; congr 1
        have hcoe : (((2 * R * M).toNNReal : ℝ≥0∞)) = ENNReal.ofReal (2 * R * M) := rfl
        have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.ofReal_inv_of_pos two_pos]
        rw [hcoe, h2inv, ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma le_of_withDensity_ofReal_eq {κ₁ κ₂ : ℝ → ℝ}
    (hκ₁_cont : Continuous κ₁) (hκ₂_cont : Continuous κ₂) (hκ₂_nn : ∀ x : ℝ, 0 ≤ κ₂ x)
    (heq : volume.withDensity (fun x ↦ ENNReal.ofReal (κ₁ x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (κ₂ x))) :
    ∀ x : ℝ, κ₁ x ≤ κ₂ x := by
  intro x
  by_contra hlt
  push Not at hlt
  let δ : ℝ := (κ₁ x - κ₂ x) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let U : Set ℝ :=
    {y : ℝ | κ₁ x - δ < κ₁ y ∧ κ₂ y < κ₂ x + δ} ∩ Ioo (x - 1) (x + 1)
  have hU_open : IsOpen U :=
    ((isOpen_lt continuous_const hκ₁_cont).inter
      (isOpen_lt hκ₂_cont continuous_const)).inter isOpen_Ioo
  have hx_mem : x ∈ U := ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x, hx_mem⟩
  have hU_fin : volume U < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (by simp [Real.volume_Ioo])
  have hle₂ : ∫⁻ y in U, ENNReal.ofReal (κ₂ y) ∂volume ≤
      ENNReal.ofReal (κ₂ x + δ) * volume U := by
    calc ∫⁻ y in U, ENNReal.ofReal (κ₂ y) ∂volume
        ≤ ∫⁻ _y in U, ENNReal.ofReal (κ₂ x + δ) ∂volume :=
          setLIntegral_mono' hU_open.measurableSet fun y hy ↦ ENNReal.ofReal_le_ofReal hy.1.2.le
      _ = ENNReal.ofReal (κ₂ x + δ) * volume U := setLIntegral_const U _
  have hge₁ : ENNReal.ofReal (κ₁ x - δ) * volume U ≤
      ∫⁻ y in U, ENNReal.ofReal (κ₁ y) ∂volume := by
    calc ENNReal.ofReal (κ₁ x - δ) * volume U
        = ∫⁻ _y in U, ENNReal.ofReal (κ₁ x - δ) ∂volume := (setLIntegral_const U _).symm
      _ ≤ ∫⁻ y in U, ENNReal.ofReal (κ₁ y) ∂volume :=
          setLIntegral_mono' hU_open.measurableSet fun y hy ↦ ENNReal.ofReal_le_ofReal hy.1.1.le
  have hstrict : ENNReal.ofReal (κ₂ x + δ) * volume U <
      ENNReal.ofReal (κ₁ x - δ) * volume U := by
    rw [mul_comm _ (volume U), mul_comm _ (volume U)]
    exact ENNReal.mul_lt_mul_right hU_pos.ne' hU_fin.ne
      ((ENNReal.ofReal_lt_ofReal_iff (by dsimp only [δ]; linarith [hκ₂_nn x])).mpr
        (by dsimp only [δ]; linarith))
  have hmeas_eq := congrArg (fun μ : Measure ℝ ↦ μ U) heq
  rw [withDensity_apply _ hU_open.measurableSet,
    withDensity_apply _ hU_open.measurableSet] at hmeas_eq
  exact (lt_of_le_of_lt hle₂ (lt_of_lt_of_le hstrict hge₁)).ne hmeas_eq.symm

/-- **Uniqueness of continuous external-field equilibrium densities**: if `V` is continuous and
`κ₁, κ₂ : ℝ → ℝ` are continuous nonnegative densities whose Lebesgue weighted measures both
satisfy `IsExternalFieldEquilibrium V`, then `κ₁ = κ₂`. -/
theorem eq_of_isExternalFieldEquilibrium_withDensity {V κ₁ κ₂ : ℝ → ℝ} (hV : Continuous V)
    (hκ₁_cont : Continuous κ₁) (hκ₂_cont : Continuous κ₂)
    (hκ₁_nn : ∀ x : ℝ, 0 ≤ κ₁ x) (hκ₂_nn : ∀ x : ℝ, 0 ≤ κ₂ x)
    (heq₁ : IsExternalFieldEquilibrium V (volume.withDensity fun x ↦ ENNReal.ofReal (κ₁ x)))
    (heq₂ : IsExternalFieldEquilibrium V (volume.withDensity fun x ↦ ENNReal.ofReal (κ₂ x))) :
    κ₁ = κ₂ := by
  have hcs₁ := hasCompactSupport_of_isExternalFieldEquilibrium_withDensity hκ₁_cont hκ₁_nn heq₁
  have hcs₂ := hasCompactSupport_of_isExternalFieldEquilibrium_withDensity hκ₂_cont hκ₂_nn heq₂
  obtain ⟨R₁, hR₁⟩ := hcs₁.isCompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨R₂, hR₂⟩ := hcs₂.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max (max R₁ R₂) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hzero₁ : ∀ x : ℝ, x ∉ Icc (-R) R → κ₁ x = 0 := fun x hx ↦ by
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : ℝ) R₁ := hR₁ (subset_tsupport κ₁ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact hx (abs_le.mp (hmem.trans ((le_max_left R₁ R₂).trans (le_max_left _ 1))))
  have hzero₂ : ∀ x : ℝ, x ∉ Icc (-R) R → κ₂ x = 0 := fun x hx ↦ by
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : ℝ) R₂ := hR₂ (subset_tsupport κ₂ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact hx (abs_le.mp (hmem.trans ((le_max_right R₁ R₂).trans (le_max_left _ 1))))
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) hκ₁_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) hκ₂_cont.continuousOn
  let B₁ : ℝ := max M₁ 0
  let B₂ : ℝ := max M₂ 0
  have hb₁ : ∀ x : ℝ, κ₁ x ≤ B₁ := fun x ↦ by
    by_cases hx : x ∈ Icc (-R) R
    · have := hM₁ x hx; rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ 0))
    · rw [hzero₁ x hx]; exact le_max_right _ 0
  have hb₂ : ∀ x : ℝ, κ₂ x ≤ B₂ := fun x ↦ by
    by_cases hx : x ∈ Icc (-R) R
    · have := hM₂ x hx; rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ 0))
    · rw [hzero₂ x hx]; exact le_max_right _ 0
  have hμ_eq := eq_of_isExternalFieldEquilibrium hV hR_pos heq₁ heq₂
    (map_div_le_smul_uniformMeasure_of_bdd hR_pos (le_max_right _ 0) hzero₁ hb₁)
    (map_div_le_smul_uniformMeasure_of_bdd hR_pos (le_max_right _ 0) hzero₂ hb₂)
  ext x
  exact le_antisymm (le_of_withDensity_ofReal_eq hκ₁_cont hκ₂_cont hκ₂_nn hμ_eq x)
    (le_of_withDensity_ofReal_eq hκ₂_cont hκ₁_cont hκ₁_nn hμ_eq.symm x)

end PaperLib.MeasureTheory

namespace PaperLib.Polynomial

/-- **Discrete Coulomb varying weight**
$w_N(x) = \exp(-N (V(x) - U^{\nu_\rho}(x)) - \mathrm{Re}\,\eta(x))$ associated with an
external potential $V$, quantized node density $\rho$ on $[0, 1]$, and microscopic holomorphic
perturbation $\eta : \mathbb{C} \to \mathbb{C}$ (Baik, Kriecherbauer, McLaughlin, and Miller 2007,
Section 2.1, eq. (2.2)). -/
def discreteCoulombVaryingWeight (V ρ : ℝ → ℝ) (η : ℂ → ℂ) (N : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(N : ℝ) * (V x - MeasureTheory.logPotential (MeasureTheory.quantizedNodeMeasure ρ)
    (x : ℂ)) - (η (x : ℂ)).re)

/-- Unapplied definitional expansion of `PaperLib.Polynomial.discreteCoulombVaryingWeight`. -/
theorem discreteCoulombVaryingWeight_def (V ρ : ℝ → ℝ) (η : ℂ → ℂ) (N : ℕ) :
    discreteCoulombVaryingWeight V ρ η N = fun x ↦
      Real.exp (-(N : ℝ) * (V x -
        MeasureTheory.logPotential (MeasureTheory.quantizedNodeMeasure ρ) (x : ℂ)) -
        (η (x : ℂ)).re) := (rfl)

/-- Pointwise evaluation of `PaperLib.Polynomial.discreteCoulombVaryingWeight`. -/
@[simp, grind =]
theorem discreteCoulombVaryingWeight_apply (V ρ : ℝ → ℝ) (η : ℂ → ℂ) (N : ℕ) (x : ℝ) :
    discreteCoulombVaryingWeight V ρ η N x =
      Real.exp (-(N : ℝ) * (V x -
        MeasureTheory.logPotential (MeasureTheory.quantizedNodeMeasure ρ) (x : ℂ)) -
        (η (x : ℂ)).re) := (rfl)

/-- Strict positivity of `PaperLib.Polynomial.discreteCoulombVaryingWeight`. -/
theorem discreteCoulombVaryingWeight_pos (V ρ : ℝ → ℝ) (η : ℂ → ℂ) (N : ℕ) (x : ℝ) :
    0 < discreteCoulombVaryingWeight V ρ η N x :=
  Real.exp_pos _

/-- Nonnegativity of `PaperLib.Polynomial.discreteCoulombVaryingWeight`. -/
theorem discreteCoulombVaryingWeight_nonneg (V ρ : ℝ → ℝ) (η : ℂ → ℂ) (N : ℕ) (x : ℝ) :
    0 ≤ discreteCoulombVaryingWeight V ρ η N x :=
  (discreteCoulombVaryingWeight_pos V ρ η N x).le

/-- **Discrete bulk sine kernel**
$K_{\mathrm{dsin}}^{(\beta, \kappa_*, \rho_*)}(u, v) = (\beta \kappa_* / \rho_*)\,
\mathrm{sinc}(\pi \beta (u - v))$ governing microscopic bulk correlations of discrete
orthogonal polynomial ensembles at filling fraction $\beta \in (0, 1)$, equilibrium density
$\kappa_* = \kappa_V(x^*)$, and node density $\rho_* = \rho(x^*)$ under the coordinate rescaling
$x = x^* + \beta u / (\kappa_* n)$ (Baik, Kriecherbauer, McLaughlin, and Miller 2007,
Lemma 7.13). -/
def discreteSineKernel (β κStar ρStar u v : ℝ) : ℝ :=
  (β * κStar / ρStar) * Real.sinc (Real.pi * β * (u - v))

/-- Definitional expansion of `PaperLib.Polynomial.discreteSineKernel`. -/
theorem discreteSineKernel_def (β κStar ρStar u v : ℝ) :
    discreteSineKernel β κStar ρStar u v =
      (β * κStar / ρStar) * Real.sinc (Real.pi * β * (u - v)) := (rfl)

/-- On the diagonal $u = v$, `discreteSineKernel` evaluates to the local node-occupation density
$\beta \kappa_* / \rho_*$. -/
@[simp, grind =]
theorem discreteSineKernel_self (β κStar ρStar u : ℝ) :
    discreteSineKernel β κStar ρStar u u = β * κStar / ρStar := by
  simp [discreteSineKernel_def]

/-- Off-diagonal quotient formula for `discreteSineKernel` when $\beta \ne 0$ and $u \ne v$. -/
theorem discreteSineKernel_of_ne {β : ℝ} (hβ : β ≠ 0) (κStar ρStar : ℝ) {u v : ℝ} (huv : u ≠ v) :
    discreteSineKernel β κStar ρStar u v =
      (β * κStar / ρStar) * Real.sin (Real.pi * β * (u - v)) / (Real.pi * β * (u - v)) := by
  have harg : Real.pi * β * (u - v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Real.pi_ne_zero hβ) (sub_ne_zero.mpr huv)
  rw [discreteSineKernel_def, Real.sinc_of_ne_zero harg]; ring

/-- Symmetry of `discreteSineKernel` in $(u, v)$. -/
theorem discreteSineKernel_symm (β κStar ρStar u v : ℝ) :
    discreteSineKernel β κStar ρStar u v = discreteSineKernel β κStar ρStar v u := by
  rw [discreteSineKernel_def, discreteSineKernel_def, ← Real.sinc_neg]
  congr 2; ring

/-- Joint continuity of $(u, v) \mapsto \text{discreteSineKernel }\beta\;\kappa_*\;\rho_*\;u\;v$
on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem continuous_uncurry_discreteSineKernel (β κStar ρStar : ℝ) :
    Continuous (Function.uncurry (discreteSineKernel β κStar ρStar)) := by
  have hfun : Function.uncurry (discreteSineKernel β κStar ρStar) =
      fun p : ℝ × ℝ ↦ (β * κStar / ρStar) * Real.sinc (Real.pi * β * (p.1 - p.2)) := by
    ext ⟨u, v⟩; exact discreteSineKernel_def β κStar ρStar u v
  rw [hfun]
  exact continuous_const.mul
    (Real.continuous_sinc.comp (continuous_const.mul (continuous_fst.sub continuous_snd)))

/-- Uniform pointwise bound $|\text{discreteSineKernel}| \le |\beta \kappa_* / \rho_*|$. -/
theorem abs_discreteSineKernel_le (β κStar ρStar u v : ℝ) :
    |discreteSineKernel β κStar ρStar u v| ≤ |β * κStar / ρStar| := by
  rw [discreteSineKernel_def, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)

/-! ### Part 2: Canonical Published Universality Megatheorems -/

/-- **Levin--Lubinsky / Totik bulk universality and diagonal Christoffel--Darboux asymptotics**
for continuous varying exponential weights $w_n(x) = \mathrm{e}^{-n V(x)}$ under $C^2$ admissible
confining potentials: there exists a continuous nonnegative density $\kappa_V : \mathbb{R} \to
\mathbb{R}$ whose weighted Lebesgue measure satisfies
`MeasureTheory.IsExternalFieldEquilibrium V`, such that
$(n + 1)^{-1} \mathsf{k}_{n+1}(x, x) \to \kappa_V(x)$ uniformly on compact subsets of
$\{x \mid \kappa_V(x) > 0\}$, the global diagonal Christoffel--Darboux bound
$\mathsf{k}_n(x, x) \le C_{\mathrm{diag}} n$ holds for all $n \ge 1$ and $x \in \mathbb{R}$, and
around every bulk point $\kappa_V(x^*) > 0$ the rescaled kernel converges locally uniformly on
$\mathbb{R} \times \mathbb{R}$ to `ProbabilityTheory.sineKernel`.

Published references: E. Levin and D. S. Lubinsky (2008), *Adv. Math.* **219**(3), 743--779,
Theorem 1.1 & Lemma 3.3; V. Totik (2000), *Adv. in Appl. Math.* **25**(4), 322--351, Theorem 1.1;
E. B. Saff and V. Totik (1997), *Logarithmic Potentials with External Fields*, Springer, Theorems
I.1.3 & III.2.1; P. Deift, T. Kriecherbauer, and K. T.-R. McLaughlin (1998), *J. Approx. Theory*
**95**, 388--475, Theorem 1.34. -/
megatheorem levinLubinsky_bulk_universality {V : ℝ → ℝ}
    (hV_adm : IsAdmissibleConfiningPotential V) (hV_c2 : ContDiff ℝ 2 V) :
    ∃ κ_V : ℝ → ℝ,
      Continuous κ_V ∧
      (∀ x : ℝ, 0 ≤ κ_V x) ∧
      MeasureTheory.IsExternalFieldEquilibrium V
        (MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)) ∧
      (∀ {K : Set ℝ}, IsCompact K → (∀ x ∈ K, 0 < κ_V x) →
        TendstoUniformlyOn
          (fun (n : ℕ) (x : ℝ) ↦ ((n + 1 : ℝ))⁻¹ * varyingExpKernel V (n + 1) x x)
          κ_V Filter.atTop K) ∧
      (∃ C_diag > (0 : ℝ), ∀ (n : ℕ), 1 ≤ n → ∀ x : ℝ,
        varyingExpKernel V n x x ≤ C_diag * (n : ℝ)) ∧
      (∀ {xStar : ℝ}, 0 < κ_V xStar → ∀ {K : Set (ℝ × ℝ)}, IsCompact K →
        TendstoUniformlyOn
          (fun (n : ℕ) (p : ℝ × ℝ) ↦
            (κ_V xStar * (n + 1 : ℝ))⁻¹ *
              varyingExpKernel V (n + 1)
                (xStar + p.1 / (κ_V xStar * (n + 1 : ℝ)))
                (xStar + p.2 / (κ_V xStar * (n + 1 : ℝ))))
          (Function.uncurry ProbabilityTheory.sineKernel) Filter.atTop K)

/-- **Deift--Zhou nonlinear steepest-descent soft-edge Airy universality** for real-analytic
strictly convex admissible confining potentials $V$: the continuous external-field equilibrium
density $\kappa_V$ is supported on a single bounded open interval $(x^-, x^+)$, exhibits exact
square-root vanishing $\kappa_V(x) / \sqrt{x^+ - x} \to C_{\mathrm{edge}} > 0$ as $x \to (x^+)^-$,
satisfies locally uniform soft-edge convergence of the rescaled Christoffel--Darboux kernel at
scale $((\pi C_{\mathrm{edge}})^{2/3} (n + 1)^{2/3})^{-1}$ to $\mathrm{Re}\,K_{\mathrm{Ai}}$,
and obeys a uniform global diagonal Airy barrier with $\sqrt{|u| + 1}$ bulk growth for $u < 0$ and
$\mathrm{e}^{-\alpha u}$ exponential decay for $u \ge 0$.

Published references: P. Deift, T. Kriecherbauer, K. T.-R. McLaughlin, S. Venakides, and X. Zhou
(1999), *Comm. Pure Appl. Math.* **52**(11), 1335--1425, Theorems 1.1 & 1.4, and **52**(12),
1491--1552, Theorem 1.1; P. Deift, T. Kriecherbauer, and K. T.-R. McLaughlin (1998), *J. Approx.
Theory* **95**, 388--475, Lemma 4.3. -/
megatheorem deiftZhou_softEdge_universality {V κ_V : ℝ → ℝ}
    (hV_adm : IsAdmissibleConfiningPotential V) (hV_anal : AnalyticOnNhd ℝ V Set.univ)
    (hV_conv : StrictConvexOn ℝ Set.univ V) (hκ_cont : Continuous κ_V)
    (hκ_nn : ∀ x : ℝ, 0 ≤ κ_V x)
    (hκ_eq : MeasureTheory.IsExternalFieldEquilibrium V
      (MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x))) :
    ∃ xMinus xPlus C_edge : ℝ,
      xMinus < xPlus ∧
      0 < C_edge ∧
      ({x : ℝ | 0 < κ_V x} = Set.Ioo xMinus xPlus) ∧
      Filter.Tendsto (fun x : ℝ ↦ κ_V x / Real.sqrt (xPlus - x))
        (nhdsWithin xPlus (Set.Iio xPlus)) (nhds C_edge) ∧
      (∀ {K : Set (ℝ × ℝ)}, IsCompact K →
        TendstoUniformlyOn
          (fun (n : ℕ) (p : ℝ × ℝ) ↦
            (((Real.pi * C_edge) ^ ((2 : ℝ) / 3)) * ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)))⁻¹ *
              varyingExpKernel V (n + 1)
                (xPlus + p.1 / (((Real.pi * C_edge) ^ ((2 : ℝ) / 3)) *
                  ((n + 1 : ℝ) ^ ((2 : ℝ) / 3))))
                (xPlus + p.2 / (((Real.pi * C_edge) ^ ((2 : ℝ) / 3)) *
                  ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)))))
          (fun p : ℝ × ℝ ↦ (ProbabilityTheory.airyKernel (p.1 : ℂ) (p.2 : ℂ)).re)
          Filter.atTop K) ∧
      (∃ C_bound > (0 : ℝ), ∃ α > (0 : ℝ), ∀ (n : ℕ), 1 ≤ n → ∀ u : ℝ,
        (((Real.pi * C_edge) ^ ((2 : ℝ) / 3)) * ((n : ℝ) ^ ((2 : ℝ) / 3)))⁻¹ *
          varyingExpKernel V n
            (xPlus + u / (((Real.pi * C_edge) ^ ((2 : ℝ) / 3)) * ((n : ℝ) ^ ((2 : ℝ) / 3))))
            (xPlus + u / (((Real.pi * C_edge) ^ ((2 : ℝ) / 3)) * ((n : ℝ) ^ ((2 : ℝ) / 3)))) ≤
          if u < 0 then C_bound * Real.sqrt (|u| + 1) else C_bound * Real.exp (-α * u))

end PaperLib.Polynomial

namespace PaperLib.VaryingWeights

/-- **Baik--Kriecherbauer--McLaughlin--Miller uniform discrete Coulomb bulk universality** on
midpoint-quantized node sets $\Lambda_k = \Lambda_{N_k}(\rho) \subset (0, 1)$ in the proportional
scaling regime $n_k = \beta N_k$ with $\beta \in (0, 1)$, holomorphic external potential $V$,
uniformly bounded real-on-$[0, 1]$ holomorphic perturbations $\eta_N$ on an open neighborhood
$G \supset [0, 1]$, and regular $(\beta, \rho)$-constrained equilibrium density $\kappa_V$: on
every closed subinterval $[a, b] \subset (0, 1)$ of an unsaturated band
($0 < \kappa_V(x) < \rho(x) / \beta$) and every compact $F \subset \mathbb{R}$, there exists
$C_F > 0$ such that eventually for all $x^* \in [a, b]$ and all $u, v \in F$ whose rescaled points
$x^* + \beta u / (\kappa_V(x^*) n_k)$ and $x^* + \beta v / (\kappa_V(x^*) n_k)$ lie in
$\Lambda_k$, the discrete Coulomb kernel approximates
`PaperLib.Polynomial.discreteSineKernel β (κ_V xStar) (ρ xStar) u v` within $C_F / n_k$.

Published reference: J. Baik, T. Kriecherbauer, K. T.-R. McLaughlin, and P. D. Miller (2007),
*Discrete Orthogonal Polynomials: Asymptotics and Applications*, Annals of Mathematics Studies
Vol. 164, Princeton University Press, Section 2.1 and Chapter 7 (Theorem 7.1, Lemmas 7.12--7.13,
pp. 185--188), DOI `10.1515/9781400837137`, ISBN `9781400837137`. -/
megatheorem baikKriecherbauerMcLaughlinMiller_discreteCoulomb_uniform_bulk
    {ρ V κ_V : ℝ → ℝ} {β : ℝ}
    (hρ : MeasureTheory.IsQuantizedNodeDensity ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {G : Set ℂ} {V_ext : ℂ → ℂ} {η : ℕ → ℂ → ℂ}
    (hG_open : IsOpen G) (hG_sub : (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc 0 1 ⊆ G)
    (hV_holo : DifferentiableOn ℂ V_ext G)
    (hV_real : ∀ x ∈ Set.Icc (0 : ℝ) 1, V_ext (x : ℂ) = (V x : ℂ))
    (hη_holo : ∀ N : ℕ, DifferentiableOn ℂ (η N) G)
    (hη_real : ∀ (N : ℕ), ∀ x ∈ Set.Icc (0 : ℝ) 1, (η N (x : ℂ)).im = 0)
    (hη_bdd : ∃ C_η : ℝ, ∀ᶠ N in Filter.atTop, ∀ z ∈ G, ‖η N z‖ ≤ C_η)
    (hreg : PaperLib.MeasureTheory.IsRegularConstrainedCoulombEquilibrium β V ρ κ_V)
    {nSeq NSeq : ℕ → ℕ} {ΛSeq : ℕ → Finset ℝ}
    (hN_lim : Filter.Tendsto NSeq Filter.atTop Filter.atTop)
    (hn_pos : ∀ k : ℕ, 1 ≤ nSeq k)
    (hn_ratio : ∀ k : ℕ, (nSeq k : ℝ) = β * (NSeq k : ℝ))
    (hΛ : ∀ k x, x ∈ ΛSeq k ↔ ∃ j < NSeq k, MeasureTheory.IsMidpointQuantizedNode ρ (NSeq k) j x) :
    ∀ {a b : ℝ}, 0 < a → a ≤ b → b < 1 →
      (∀ x ∈ Set.Icc a b, 0 < κ_V x ∧ κ_V x < ρ x / β) →
      ∀ {F : Set ℝ}, IsCompact F →
        ∃ C_F > (0 : ℝ), ∀ᶠ k in Filter.atTop,
          ∀ xStar ∈ Set.Icc a b, ∀ u ∈ F, ∀ v ∈ F,
            xStar + β * u / (κ_V xStar * (nSeq k : ℝ)) ∈ ΛSeq k →
            xStar + β * v / (κ_V xStar * (nSeq k : ℝ)) ∈ ΛSeq k →
            |Polynomial.discreteCoulombKernel (ΛSeq k)
                (PaperLib.Polynomial.discreteCoulombVaryingWeight V ρ (η (NSeq k)) (NSeq k))
                (nSeq k)
                (xStar + β * u / (κ_V xStar * (nSeq k : ℝ)))
                (xStar + β * v / (κ_V xStar * (nSeq k : ℝ))) -
              PaperLib.Polynomial.discreteSineKernel β (κ_V xStar) (ρ xStar) u v| ≤
              C_F / (nSeq k : ℝ)

end PaperLib.VaryingWeights

namespace PaperLib.Polynomial

/-! ### Part 3: Ergonomic Interfaces and Pointwise Corollaries (`@[megatheorem_corollary]`) -/

private lemma mem_quantizedNodeFinset_iff_exists_midpoint {ρ : ℝ → ℝ}
    (hρ : MeasureTheory.IsQuantizedNodeDensity ρ) (N : ℕ) (x : ℝ) :
    x ∈ MeasureTheory.quantizedNodeFinset ρ N ↔
      ∃ j < N, MeasureTheory.IsMidpointQuantizedNode ρ N j x := by
  rw [MeasureTheory.quantizedNodeFinset_def, Finset.mem_image]
  exact ⟨fun ⟨j, _, hx⟩ ↦
      ⟨j.1, j.2, hx ▸ MeasureTheory.isMidpointQuantizedNode_quantizedNode hρ j.2⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, Finset.mem_univ _,
      ((MeasureTheory.isMidpointQuantizedNode_iff_eq_quantizedNode hρ hj).mp hx).symm⟩⟩

/-- **Baik--Kriecherbauer--McLaughlin--Miller discrete Coulomb band diagonal convergence**
(BKMM 2007, Section 2.1 and Lemma 7.12, p. 185): corollary of
`PaperLib.VaryingWeights.baikKriecherbauerMcLaughlinMiller_discreteCoulomb_uniform_bulk` at
$F = \{0\}$ and $x^* = x \in \Lambda_{N_k}(\rho) \cap [a, b]$. -/
@[megatheorem_corollary]
theorem baikKriecherbauerMcLaughlinMiller_discreteCoulomb_diag
    {ρ V κ_V : ℝ → ℝ} {β : ℝ}
    (hρ : MeasureTheory.IsQuantizedNodeDensity ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {G : Set ℂ} {V_ext : ℂ → ℂ} {η : ℕ → ℂ → ℂ}
    (hG_open : IsOpen G) (hG_sub : (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc 0 1 ⊆ G)
    (hV_holo : DifferentiableOn ℂ V_ext G)
    (hV_real : ∀ x ∈ Set.Icc (0 : ℝ) 1, V_ext (x : ℂ) = (V x : ℂ))
    (hη_holo : ∀ N : ℕ, DifferentiableOn ℂ (η N) G)
    (hη_real : ∀ (N : ℕ), ∀ x ∈ Set.Icc (0 : ℝ) 1, (η N (x : ℂ)).im = 0)
    (hη_bdd : ∃ C_η : ℝ, ∀ᶠ N in Filter.atTop, ∀ z ∈ G, ‖η N z‖ ≤ C_η)
    (hreg : PaperLib.MeasureTheory.IsRegularConstrainedCoulombEquilibrium β V ρ κ_V)
    {nSeq NSeq : ℕ → ℕ}
    (hN_lim : Filter.Tendsto NSeq Filter.atTop Filter.atTop)
    (hn_pos : ∀ k : ℕ, 1 ≤ nSeq k)
    (hn_ratio : ∀ k : ℕ, (nSeq k : ℝ) = β * (NSeq k : ℝ)) :
    ∀ {a b : ℝ}, 0 < a → a ≤ b → b < 1 →
      (∀ x ∈ Set.Icc a b, 0 < κ_V x ∧ κ_V x < ρ x / β) →
      ∀ {ε : ℝ}, 0 < ε → ∀ᶠ k in Filter.atTop,
        ∀ x ∈ MeasureTheory.quantizedNodeFinset ρ (NSeq k), x ∈ Set.Icc a b →
          |discreteCoulombKernel (MeasureTheory.quantizedNodeFinset ρ (NSeq k))
              (discreteCoulombVaryingWeight V ρ (η (NSeq k)) (NSeq k)) (nSeq k) x x -
            β * κ_V x / ρ x| < ε := by
  intro a b ha hab hb hband ε hε
  obtain ⟨C_F, _, hev⟩ :=
    PaperLib.VaryingWeights.baikKriecherbauerMcLaughlinMiller_discreteCoulomb_uniform_bulk
      hρ hβ hG_open hG_sub hV_holo hV_real hη_holo hη_real hη_bdd hreg hN_lim hn_pos hn_ratio
      (fun k x ↦ mem_quantizedNodeFinset_iff_exists_midpoint hρ (NSeq k) x)
      ha hab hb hband (isCompact_singleton : IsCompact ({(0 : ℝ)} : Set ℝ))
  have hn_lim : Filter.Tendsto (fun k ↦ (nSeq k : ℝ)) Filter.atTop Filter.atTop :=
    (Filter.Tendsto.const_mul_atTop hβ.1 (tendsto_natCast_atTop_atTop.comp hN_lim)).congr
      fun k ↦ (hn_ratio k).symm
  have hsmall : ∀ᶠ k in Filter.atTop, C_F / (nSeq k : ℝ) < ε := by
    filter_upwards [hn_lim.eventually_gt_atTop (C_F / ε)] with k hk
    have hn_rpos : (0 : ℝ) < (nSeq k : ℝ) := by have := hn_pos k; positivity
    rw [div_lt_iff₀ hn_rpos]
    exact ((div_lt_iff₀ hε).mp hk).trans_eq (mul_comm _ ε)
  filter_upwards [hev, hsmall] with k hk_u hk_s x hx_mem hx_Icc
  have hbound := hk_u x hx_Icc 0 rfl 0 rfl (by simpa using hx_mem) (by simpa using hx_mem)
  simp only [mul_zero, zero_div, add_zero, discreteSineKernel_self] at hbound
  exact hbound.trans_lt hk_s

/-- **Baik--Kriecherbauer--McLaughlin--Miller discrete orthogonal polynomial / Coulomb-gas bulk
universality** (BKMM 2007, Section 2.1 and Lemma 7.13, p. 187): corollary of
`PaperLib.VaryingWeights.baikKriecherbauerMcLaughlinMiller_discreteCoulomb_uniform_bulk` on
the singleton band subinterval $[x^*, x^*] \subset (0, 1)$. -/
@[megatheorem_corollary]
theorem baikKriecherbauerMcLaughlinMiller_discreteCoulomb_universality
    {ρ V κ_V : ℝ → ℝ} {β : ℝ}
    (hρ : MeasureTheory.IsQuantizedNodeDensity ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {G : Set ℂ} {V_ext : ℂ → ℂ} {η : ℕ → ℂ → ℂ}
    (hG_open : IsOpen G) (hG_sub : (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc 0 1 ⊆ G)
    (hV_holo : DifferentiableOn ℂ V_ext G)
    (hV_real : ∀ x ∈ Set.Icc (0 : ℝ) 1, V_ext (x : ℂ) = (V x : ℂ))
    (hη_holo : ∀ N : ℕ, DifferentiableOn ℂ (η N) G)
    (hη_real : ∀ (N : ℕ), ∀ x ∈ Set.Icc (0 : ℝ) 1, (η N (x : ℂ)).im = 0)
    (hη_bdd : ∃ C_η : ℝ, ∀ᶠ N in Filter.atTop, ∀ z ∈ G, ‖η N z‖ ≤ C_η)
    (hreg : PaperLib.MeasureTheory.IsRegularConstrainedCoulombEquilibrium β V ρ κ_V)
    {nSeq NSeq : ℕ → ℕ}
    (hN_lim : Filter.Tendsto NSeq Filter.atTop Filter.atTop)
    (hn_pos : ∀ k : ℕ, 1 ≤ nSeq k)
    (hn_ratio : ∀ k : ℕ, (nSeq k : ℝ) = β * (NSeq k : ℝ)) :
    ∀ {xStar : ℝ}, xStar ∈ Set.Ioo (0 : ℝ) 1 →
      0 < κ_V xStar → κ_V xStar < ρ xStar / β →
      ∀ {F : Set ℝ}, IsCompact F →
        ∃ C_F > (0 : ℝ), ∀ᶠ k in Filter.atTop, ∀ u ∈ F, ∀ v ∈ F,
          xStar + β * u / (κ_V xStar * (nSeq k : ℝ)) ∈
            MeasureTheory.quantizedNodeFinset ρ (NSeq k) →
          xStar + β * v / (κ_V xStar * (nSeq k : ℝ)) ∈
            MeasureTheory.quantizedNodeFinset ρ (NSeq k) →
          |discreteCoulombKernel (MeasureTheory.quantizedNodeFinset ρ (NSeq k))
              (discreteCoulombVaryingWeight V ρ (η (NSeq k)) (NSeq k)) (nSeq k)
              (xStar + β * u / (κ_V xStar * (nSeq k : ℝ)))
              (xStar + β * v / (κ_V xStar * (nSeq k : ℝ))) -
            discreteSineKernel β (κ_V xStar) (ρ xStar) u v| ≤ C_F / (nSeq k : ℝ) := by
  intro xStar hxStar hκ_pos hκ_sat F hF
  obtain ⟨C_F, hC_pos, hev⟩ :=
    PaperLib.VaryingWeights.baikKriecherbauerMcLaughlinMiller_discreteCoulomb_uniform_bulk
      hρ hβ hG_open hG_sub hV_holo hV_real hη_holo hη_real hη_bdd hreg hN_lim hn_pos hn_ratio
      (fun k x ↦ mem_quantizedNodeFinset_iff_exists_midpoint hρ (NSeq k) x)
      hxStar.1 le_rfl hxStar.2
      (fun x hx ↦ by
        have hxeq : x = xStar := le_antisymm hx.2 hx.1
        subst hxeq; exact ⟨hκ_pos, hκ_sat⟩)
      hF
  refine ⟨C_F, hC_pos, ?_⟩
  filter_upwards [hev] with k hk u hu v hv hxu hxv
  exact hk xStar ⟨le_rfl, le_rfl⟩ u hu v hv hxu hxv

/-- Canonical continuous external-field equilibrium density $\kappa_V : \mathbb{R} \to \mathbb{R}$
associated with a $C^2$ admissible confining potential $V$ via `levinLubinsky_bulk_universality`,
totalized to `0` outside that regularity class. -/
@[megatheorem_corollary]
def varyingExpEquilibriumDensity (V : ℝ → ℝ) : ℝ → ℝ :=
  @dite _ (IsAdmissibleConfiningPotential V ∧ ContDiff ℝ 2 V) (Classical.propDecidable _)
    (fun h ↦ (levinLubinsky_bulk_universality h.1 h.2).choose)
    (fun _ ↦ 0)

/-- Specification of `varyingExpEquilibriumDensity V` for $C^2$ admissible confining potentials
$V$, combining continuity, nonnegativity, compact topological support,
`IsExternalFieldEquilibrium V`, uniqueness among continuous nonnegative equilibrium densities,
compact-bulk diagonal convergence, global $O(n)$ diagonal boundedness, and locally uniform bulk
Dyson sine-kernel convergence. -/
@[megatheorem_corollary]
theorem varyingExpEquilibriumDensity_spec {V : ℝ → ℝ}
    (hV_adm : IsAdmissibleConfiningPotential V) (hV_c2 : ContDiff ℝ 2 V) :
    let κ_V := varyingExpEquilibriumDensity V
    Continuous κ_V ∧
    (∀ x : ℝ, 0 ≤ κ_V x) ∧
    HasCompactSupport κ_V ∧
    MeasureTheory.IsExternalFieldEquilibrium V
      (MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)) ∧
    (∀ κ' : ℝ → ℝ, Continuous κ' → (∀ x : ℝ, 0 ≤ κ' x) →
      MeasureTheory.IsExternalFieldEquilibrium V
        (MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ' x)) → κ' = κ_V) ∧
    (∀ {K : Set ℝ}, IsCompact K → (∀ x ∈ K, 0 < κ_V x) →
      TendstoUniformlyOn
        (fun (n : ℕ) (x : ℝ) ↦ ((n + 1 : ℝ))⁻¹ * varyingExpKernel V (n + 1) x x)
        κ_V Filter.atTop K) ∧
    (∃ C_diag > (0 : ℝ), ∀ (n : ℕ), 1 ≤ n → ∀ x : ℝ,
      varyingExpKernel V n x x ≤ C_diag * (n : ℝ)) ∧
    (∀ {xStar : ℝ}, 0 < κ_V xStar → ∀ {K : Set (ℝ × ℝ)}, IsCompact K →
      TendstoUniformlyOn
        (fun (n : ℕ) (p : ℝ × ℝ) ↦
          (κ_V xStar * (n + 1 : ℝ))⁻¹ *
            varyingExpKernel V (n + 1)
              (xStar + p.1 / (κ_V xStar * (n + 1 : ℝ)))
              (xStar + p.2 / (κ_V xStar * (n + 1 : ℝ))))
        (Function.uncurry ProbabilityTheory.sineKernel) Filter.atTop K) := by
  classical
  have hcond : IsAdmissibleConfiningPotential V ∧ ContDiff ℝ 2 V := ⟨hV_adm, hV_c2⟩
  have heq_def : varyingExpEquilibriumDensity V =
      (levinLubinsky_bulk_universality hV_adm hV_c2).choose := by
    simp only [varyingExpEquilibriumDensity, hcond, and_self, ↓reduceDIte]
  dsimp only
  rw [heq_def]
  obtain ⟨hcont, hnn, heq, hdiag_lim, hdiag_bdd, hsine⟩ :=
    (levinLubinsky_bulk_universality hV_adm hV_c2).choose_spec
  refine ⟨hcont, hnn,
    PaperLib.MeasureTheory.hasCompactSupport_of_isExternalFieldEquilibrium_withDensity
      hcont hnn heq,
    heq, fun κ' hκ'_cont hκ'_nn hκ'_eq ↦
      PaperLib.MeasureTheory.eq_of_isExternalFieldEquilibrium_withDensity hV_adm.continuous
        hκ'_cont hcont hκ'_nn hnn hκ'_eq heq,
    hdiag_lim, hdiag_bdd, hsine⟩

/-- For the Gaussian confining potential $V(x) = x^2 / 2$, `varyingExpEquilibriumDensity` equals
Wigner's standard semicircle density `ProbabilityTheory.stdSemicircleDensity`. -/
@[megatheorem_corollary]
theorem varyingExpEquilibriumDensity_half_sq :
    varyingExpEquilibriumDensity (fun x : ℝ ↦ x ^ 2 / 2) = stdSemicircleDensity := by
  have hspec := varyingExpEquilibriumDensity_spec
    isAdmissibleConfiningPotential_half_sq.2.2.2
    (isAdmissibleConfiningPotential_half_sq.1.of_le le_top)
  refine (hspec.2.2.2.2.1 stdSemicircleDensity continuous_stdSemicircleDensity
    stdSemicircleDensity_nonneg ?_).symm
  rw [← semicircleReal_zero_one_eq_withDensity]
  exact isExternalFieldEquilibrium_half_sq_semicircle

/-- Pointwise bulk Dyson sine-kernel limit at any continuous equilibrium density $\kappa_V$
around a bulk point $\kappa_V(x^*) > 0$. -/
@[megatheorem_corollary]
theorem tendsto_varyingExpKernel_bulk_sineKernel {V κ_V : ℝ → ℝ}
    (hV_adm : IsAdmissibleConfiningPotential V) (hV_c2 : ContDiff ℝ 2 V)
    (hκ_cont : Continuous κ_V) (hκ_nn : ∀ x : ℝ, 0 ≤ κ_V x)
    (hκ_eq : MeasureTheory.IsExternalFieldEquilibrium V
      (MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x)))
    {xStar : ℝ} (hx : 0 < κ_V xStar) (u v : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (κ_V xStar * (n + 1 : ℝ))⁻¹ *
          varyingExpKernel V (n + 1)
            (xStar + u / (κ_V xStar * (n + 1 : ℝ)))
            (xStar + v / (κ_V xStar * (n + 1 : ℝ))))
      Filter.atTop (nhds (ProbabilityTheory.sineKernel u v)) := by
  have hspec := varyingExpEquilibriumDensity_spec hV_adm hV_c2
  have hκ_id : κ_V = varyingExpEquilibriumDensity V :=
    hspec.2.2.2.2.1 κ_V hκ_cont hκ_nn hκ_eq
  subst hκ_id
  have hunif := hspec.2.2.2.2.2.2.2 hx (isCompact_singleton : IsCompact {(u, v)})
  exact tendstoUniformlyOn_singleton_iff_tendsto.mp hunif

/-- Uniform rescaled diagonal Christoffel--Darboux bound around any bulk point
$\kappa_V(x^*) > 0$: there exists $M > 0$ such that
$(\kappa_V(x^*) n)^{-1} \mathsf{k}_n(x^* + u / (\kappa_V(x^*) n),
x^* + u / (\kappa_V(x^*) n)) \le M$ for all $n \ge 1$ and all $u \in \mathbb{R}$. -/
@[megatheorem_corollary]
theorem exists_rescaled_varyingExpKernel_diag_le {V κ_V : ℝ → ℝ}
    (hV_adm : IsAdmissibleConfiningPotential V) (hV_c2 : ContDiff ℝ 2 V)
    {xStar : ℝ} (hx : 0 < κ_V xStar) :
    ∃ M > (0 : ℝ), ∀ (n : ℕ), 1 ≤ n → ∀ u : ℝ,
      (κ_V xStar * (n : ℝ))⁻¹ *
        varyingExpKernel V n
          (xStar + u / (κ_V xStar * (n : ℝ)))
          (xStar + u / (κ_V xStar * (n : ℝ))) ≤ M := by
  obtain ⟨_, _, _, _, _, ⟨C_diag, hC_pos, hC_bdd⟩, _⟩ :=
    levinLubinsky_bulk_universality hV_adm hV_c2
  refine ⟨C_diag / κ_V xStar, div_pos hC_pos hx, fun n hn u ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hprod_pos : 0 < κ_V xStar * (n : ℝ) := mul_pos hx hn_pos
  calc (κ_V xStar * (n : ℝ))⁻¹ *
        varyingExpKernel V n
          (xStar + u / (κ_V xStar * (n : ℝ)))
          (xStar + u / (κ_V xStar * (n : ℝ)))
      ≤ (κ_V xStar * (n : ℝ))⁻¹ * (C_diag * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (hC_bdd n hn _) (inv_nonneg.mpr hprod_pos.le)
    _ = C_diag / κ_V xStar := by field_simp [hx.ne', hn_pos.ne']

/-- Pointwise soft-edge Airy-kernel limit for real-analytic strictly convex admissible confining
potentials $V$: there exist $x^- < x^+$ and $C_{\mathrm{edge}} > 0$ witnessing single-interval
support $(x^-, x^+)$, square-root edge vanishing, and pointwise convergence at every
$(u, v) \in \mathbb{R}^2$ to $\mathrm{Re}\,K_{\mathrm{Ai}}(u, v)$. -/
@[megatheorem_corollary]
theorem tendsto_varyingExpKernel_softEdge_airyKernel {V κ_V : ℝ → ℝ}
    (hV_adm : IsAdmissibleConfiningPotential V) (hV_anal : AnalyticOnNhd ℝ V Set.univ)
    (hV_conv : StrictConvexOn ℝ Set.univ V) (hκ_cont : Continuous κ_V)
    (hκ_nn : ∀ x : ℝ, 0 ≤ κ_V x)
    (hκ_eq : MeasureTheory.IsExternalFieldEquilibrium V
      (MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (κ_V x))) :
    ∃ xMinus xPlus C_edge : ℝ,
      xMinus < xPlus ∧
      0 < C_edge ∧
      ({x : ℝ | 0 < κ_V x} = Set.Ioo xMinus xPlus) ∧
      Filter.Tendsto (fun x : ℝ ↦ κ_V x / Real.sqrt (xPlus - x))
        (nhdsWithin xPlus (Set.Iio xPlus)) (nhds C_edge) ∧
      (∀ u v : ℝ,
        Filter.Tendsto
          (fun n : ℕ ↦
            (((Real.pi * C_edge) ^ ((2 : ℝ) / 3)) * ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)))⁻¹ *
              varyingExpKernel V (n + 1)
                (xPlus + u / (((Real.pi * C_edge) ^ ((2 : ℝ) / 3)) *
                  ((n + 1 : ℝ) ^ ((2 : ℝ) / 3))))
                (xPlus + v / (((Real.pi * C_edge) ^ ((2 : ℝ) / 3)) *
                  ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)))))
          Filter.atTop (nhds ((ProbabilityTheory.airyKernel (u : ℂ) (v : ℂ)).re))) := by
  obtain ⟨xMinus, xPlus, C_edge, hlt, hC, hsupp, hedge, hunif, _⟩ :=
    deiftZhou_softEdge_universality hV_adm hV_anal hV_conv hκ_cont hκ_nn hκ_eq
  exact ⟨xMinus, xPlus, C_edge, hlt, hC, hsupp, hedge, fun u v ↦
    tendstoUniformlyOn_singleton_iff_tendsto.mp
      (hunif (isCompact_singleton : IsCompact {(u, v)}))⟩

/-- Diagonal discrete Coulomb kernel convergence along any sequence of quantized nodes
$x_k \in \Lambda_{N_k}(\rho)$ converging to an unsaturated bulk point $x^* \in (0, 1)$. -/
@[megatheorem_corollary]
theorem tendsto_discreteCoulombKernel_diag_at_nodeSeq
    {ρ V κ_V : ℝ → ℝ} {β : ℝ}
    (hρ : MeasureTheory.IsQuantizedNodeDensity ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {G : Set ℂ} {V_ext : ℂ → ℂ} {η : ℕ → ℂ → ℂ}
    (hG_open : IsOpen G) (hG_sub : (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc 0 1 ⊆ G)
    (hV_holo : DifferentiableOn ℂ V_ext G)
    (hV_real : ∀ x ∈ Set.Icc (0 : ℝ) 1, V_ext (x : ℂ) = (V x : ℂ))
    (hη_holo : ∀ N : ℕ, DifferentiableOn ℂ (η N) G)
    (hη_real : ∀ (N : ℕ), ∀ x ∈ Set.Icc (0 : ℝ) 1, (η N (x : ℂ)).im = 0)
    (hη_bdd : ∃ C_η : ℝ, ∀ᶠ N in Filter.atTop, ∀ z ∈ G, ‖η N z‖ ≤ C_η)
    (hreg : PaperLib.MeasureTheory.IsRegularConstrainedCoulombEquilibrium β V ρ κ_V)
    {nSeq NSeq : ℕ → ℕ}
    (hN_lim : Filter.Tendsto NSeq Filter.atTop Filter.atTop)
    (hn_pos : ∀ k : ℕ, 1 ≤ nSeq k)
    (hn_ratio : ∀ k : ℕ, (nSeq k : ℝ) = β * (NSeq k : ℝ))
    {xStar : ℝ} (hxStar : xStar ∈ Set.Ioo (0 : ℝ) 1)
    (hκ_pos : 0 < κ_V xStar) (hκ_sat : κ_V xStar < ρ xStar / β)
    {xSeq : ℕ → ℝ} (hx_mem : ∀ᶠ k in Filter.atTop, xSeq k ∈
      MeasureTheory.quantizedNodeFinset ρ (NSeq k))
    (hx_lim : Filter.Tendsto xSeq Filter.atTop (nhds xStar)) :
    Filter.Tendsto
      (fun k : ℕ ↦ discreteCoulombKernel (MeasureTheory.quantizedNodeFinset ρ (NSeq k))
        (discreteCoulombVaryingWeight V ρ (η (NSeq k)) (NSeq k)) (nSeq k) (xSeq k) (xSeq k))
      Filter.atTop (nhds (discreteSineKernel β (κ_V xStar) (ρ xStar) 0 0)) := by
  have hκ_cont_at : ContinuousAt κ_V xStar :=
    hreg.1.continuousAt (Icc_mem_nhds hxStar.1 hxStar.2)
  have hρ_cont_at : ContinuousAt ρ xStar :=
    hρ.1.continuousAt (Icc_mem_nhds hxStar.1 hxStar.2)
  have hρ_pos : 0 < ρ xStar := hρ.2.1 xStar (Ioo_subset_Icc_self hxStar)
  have hband_nhds : ∀ᶠ x in nhds xStar, 0 < κ_V x ∧ κ_V x < ρ x / β := by
    have h1 : ∀ᶠ x in nhds xStar, 0 < κ_V x :=
      hκ_cont_at.eventually (isOpen_Ioi.mem_nhds hκ_pos)
    have h2 : ∀ᶠ x in nhds xStar, κ_V x - ρ x / β < 0 :=
      (hκ_cont_at.sub (hρ_cont_at.div_const β)).eventually
        (isOpen_Iio.mem_nhds (sub_neg.mpr hκ_sat))
    filter_upwards [h1, h2] with x hx1 hx2 using ⟨hx1, sub_neg.mp hx2⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.eventually_nhds_iff_ball.mp hband_nhds
  let δ : ℝ := min (δ₀ / 2) (min (xStar / 2) ((1 - xStar) / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos)
    (lt_min (half_pos hxStar.1) (half_pos (sub_pos.mpr hxStar.2)))
  let a : ℝ := xStar - δ
  let b : ℝ := xStar + δ
  have ha_pos : 0 < a := by
    have : δ ≤ xStar / 2 := ( min_le_right _ _ ).trans (min_le_left _ _)
    dsimp only [a]; linarith [hxStar.1]
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hb_lt : b < 1 := by
    have : δ ≤ (1 - xStar) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [b]; linarith [hxStar.2]
  have hIcc_band : ∀ x ∈ Set.Icc a b, 0 < κ_V x ∧ κ_V x < ρ x / β := fun x hx ↦ by
    apply hδ₀_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
    exact ⟨by dsimp only [a] at hx; linarith [hx.1], by dsimp only [b] at hx; linarith [hx.2]⟩
  have hquot_cont : ContinuousAt (fun x : ℝ ↦ β * κ_V x / ρ x) xStar :=
    (continuousAt_const.mul hκ_cont_at).div hρ_cont_at hρ_pos.ne'
  rw [discreteSineKernel_self, Metric.tendsto_nhds]
  intro ε hε
  have hev_unif := baikKriecherbauerMcLaughlinMiller_discreteCoulomb_diag
    hρ hβ hG_open hG_sub hV_holo hV_real hη_holo hη_real hη_bdd hreg hN_lim hn_pos hn_ratio
    ha_pos hab hb_lt hIcc_band (half_pos hε)
  have hev_in_Icc : ∀ᶠ k in Filter.atTop, xSeq k ∈ Set.Icc a b :=
    hx_lim.eventually (Icc_mem_nhds (by dsimp only [a]; linarith) (by dsimp only [b]; linarith))
  have hev_quot : ∀ᶠ k in Filter.atTop,
      |β * κ_V (xSeq k) / ρ (xSeq k) - β * κ_V xStar / ρ xStar| < ε / 2 := by
    have ht := (Metric.tendsto_nhds.mp (hquot_cont.tendsto.comp hx_lim)) (ε / 2) (half_pos hε)
    simpa [Real.dist_eq] using ht
  filter_upwards [hev_unif, hx_mem, hev_in_Icc, hev_quot] with k hk_u hk_m hk_i hk_q
  rw [Real.dist_eq]
  linarith [abs_sub_le (discreteCoulombKernel (MeasureTheory.quantizedNodeFinset ρ (NSeq k))
      (discreteCoulombVaryingWeight V ρ (η (NSeq k)) (NSeq k)) (nSeq k) (xSeq k) (xSeq k))
    (β * κ_V (xSeq k) / ρ (xSeq k)) (β * κ_V xStar / ρ xStar), hk_u (xSeq k) hk_m hk_i]

/-! ### Part 4: Unconditional Base Cases and Sharpness Counterexamples (Standard Lean Axioms) -/

/-- **Unconditional Gaussian $V(x) = x^2 / 2$ bulk and soft-edge universality witness** (proved
strictly under standard Lean axioms without any megatheorem): $V(x) = x^2 / 2$ satisfies every
regularity hypothesis of `levinLubinsky_bulk_universality` and `deiftZhou_softEdge_universality`
with continuous equilibrium density `stdSemicircleDensity`, single-interval support $(-2, 2)$,
right-edge constant $C_{\mathrm{edge}} = \pi^{-1}$ (so $(\pi C_{\mathrm{edge}})^{2/3} = 1$),
locally uniform bulk Dyson sine-kernel convergence, and pointwise soft-edge Airy-kernel
convergence. -/
theorem gaussian_half_sq_bulk_and_softEdge_universality :
    IsAdmissibleConfiningPotential (fun x : ℝ ↦ x ^ 2 / 2) ∧
    ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2 / 2) ∧
    AnalyticOnNhd ℝ (fun x : ℝ ↦ x ^ 2 / 2) Set.univ ∧
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2 / 2) ∧
    Continuous stdSemicircleDensity ∧
    (∀ x : ℝ, 0 ≤ stdSemicircleDensity x) ∧
    MeasureTheory.IsExternalFieldEquilibrium (fun x : ℝ ↦ x ^ 2 / 2)
      (MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (stdSemicircleDensity x)) ∧
    ({x : ℝ | 0 < stdSemicircleDensity x} = Set.Ioo (-2 : ℝ) 2) ∧
    Filter.Tendsto (fun x : ℝ ↦ stdSemicircleDensity x / Real.sqrt (2 - x))
      (nhdsWithin (2 : ℝ) (Set.Iio 2)) (nhds (Real.pi⁻¹)) ∧
    (∀ {xStar : ℝ}, 0 < stdSemicircleDensity xStar → ∀ {K : Set (ℝ × ℝ)}, IsCompact K →
      TendstoUniformlyOn
        (fun (n : ℕ) (p : ℝ × ℝ) ↦
          (stdSemicircleDensity xStar * ((n + 1 : ℕ) : ℝ))⁻¹ *
            varyingExpKernel (fun x : ℝ ↦ x ^ 2 / 2) (n + 1)
              (xStar + p.1 / (stdSemicircleDensity xStar * ((n + 1 : ℕ) : ℝ)))
              (xStar + p.2 / (stdSemicircleDensity xStar * ((n + 1 : ℕ) : ℝ))))
        (Function.uncurry ProbabilityTheory.sineKernel) Filter.atTop K) ∧
    (∀ u v : ℝ,
      Filter.Tendsto
        (fun n : ℕ ↦
          (((Real.pi * Real.pi⁻¹) ^ ((2 : ℝ) / 3)) * (((n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)))⁻¹ *
            varyingExpKernel (fun x : ℝ ↦ x ^ 2 / 2) (n + 1)
              (2 + u / (((Real.pi * Real.pi⁻¹) ^ ((2 : ℝ) / 3)) *
                (((n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3))))
              (2 + v / (((Real.pi * Real.pi⁻¹) ^ ((2 : ℝ) / 3)) *
                (((n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)))))
        Filter.atTop (nhds ((ProbabilityTheory.airyKernel (u : ℂ) (v : ℂ)).re))) := by
  refine ⟨isAdmissibleConfiningPotential_half_sq.2.2.2,
    isAdmissibleConfiningPotential_half_sq.1.of_le le_top,
    isAdmissibleConfiningPotential_half_sq.2.1,
    isAdmissibleConfiningPotential_half_sq.2.2.1,
    continuous_stdSemicircleDensity,
    stdSemicircleDensity_nonneg,
    by rw [← semicircleReal_zero_one_eq_withDensity]
       exact isExternalFieldEquilibrium_half_sq_semicircle,
    by ext x; exact stdSemicircleDensity_pos_iff,
    tendsto_stdSemicircleDensity_div_sqrt_two_sub,
    fun {xStar} hx {K} hK ↦ ?_,
    fun u v ↦ ?_⟩
  · have hunif :=
      tendstoUniformlyOn_varyingExpKernel_half_sq_sineKernel
        (stdSemicircleDensity_pos_iff.mp hx) hK
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif ε hε)
    exact eventually_atTop.mpr ⟨N₀, fun n hn p hp ↦ hN₀ (n + 1) (by omega) p hp⟩
  · have hscale : (Real.pi * Real.pi⁻¹) ^ ((2 : ℝ) / 3) = 1 := by
      rw [mul_inv_cancel₀ Real.pi_ne_zero, Real.one_rpow]
    simp only [hscale, one_mul]
    exact (tendsto_varyingExpKernel_half_sq_airyKernel u v).comp (tendsto_add_atTop_nat 1)

/-- **Aliasing / $\ell^2$-contraction-failure sharpness counterexample** for omitting the $\beta$
frequency factor inside `discreteSineKernel` (proved strictly under standard Lean axioms): at
filling fraction $\beta = 4 / 5 \in (0, 1)$ and unsaturated density ratio
$s = \kappa_* / \rho_* = 6 / 5 \in (0, 1 / \beta)$ (so $0 < \beta s = 24 / 25 < 1$), any limit of
symmetric $\ell^2$-projection kernels on the rescaled lattice $s \mathbb{Z}$ must have quadratic
forms in $[0, 1]$ on unit vectors; in particular, for the unit vector
$\psi = (\mathbf{1}_0 - \mathbf{1}_s) / \sqrt{2}$ supported on $\{0, s\} \subset s \mathbb{Z}$,
the Rayleigh quotient is $\frac{1}{2}(K(0, 0) - K(0, s) - K(s, 0) + K(s, s))$. Omitting $\beta$
inside $\mathrm{sinc}$ yields $K_{\mathrm{bad}}(u, v) = (\beta s)\,\mathrm{sinc}(\pi (u - v))$,
whose Rayleigh quotient on $\{0, s\}$ strictly exceeds $1$ ($> 53 / 50 > 1$, violating
determinantal contraction!), whereas the true kernel `discreteSineKernel (4 / 5) (6 / 5) 1`
satisfies $0 \le \frac{1}{2}(K(0, 0) - K(0, s) - K(s, 0) + K(s, s)) < 1$. -/
theorem discreteSineKernel_unmultiplied_aliasing_counterexample :
    let β : ℝ := 4 / 5
    let s : ℝ := 6 / 5
    let K_bad : ℝ → ℝ → ℝ := fun u v ↦ (β * s) * Real.sinc (Real.pi * (u - v))
    let K : ℝ → ℝ → ℝ := discreteSineKernel β s 1
    0 < β ∧ β < 1 ∧ 0 < β * s ∧ β * s < 1 ∧
      1 < (1 / 2 : ℝ) * (K_bad 0 0 - K_bad 0 s - K_bad s 0 + K_bad s s) ∧
      0 ≤ (1 / 2 : ℝ) * (K 0 0 - K 0 s - K s 0 + K s s) ∧
      (1 / 2 : ℝ) * (K 0 0 - K 0 s - K s 0 + K s s) < 1 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have harg0 : Real.pi * ((0 : ℝ) - 6 / 5) = -(6 * Real.pi / 5) := by ring
    have harg1 : Real.pi * ((6 / 5 : ℝ) - 0) = 6 * Real.pi / 5 := by ring
    simp only [sub_self, mul_zero, Real.sinc_zero, harg0, Real.sinc_neg, harg1]
    have hpos : 0 < 6 * Real.pi / 5 := by positivity
    have hsin_eq : Real.sin (6 * Real.pi / 5) = -Real.sin (Real.pi / 5) := by
      rw [show 6 * Real.pi / 5 = Real.pi / 5 + Real.pi by ring, Real.sin_add_pi]
    rw [Real.sinc_of_ne_zero hpos.ne', hsin_eq, neg_div]
    have hsin_gt : (1 / 2 : ℝ) < Real.sin (Real.pi / 5) := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hdiv_gt : (5 / 48 : ℝ) < Real.sin (Real.pi / 5) / (6 * Real.pi / 5) := by
      rw [lt_div_iff₀ hpos]
      linarith [Real.pi_lt_four]
    linarith
  · have harg0 : Real.pi * (4 / 5 : ℝ) * ((0 : ℝ) - 6 / 5) = -(24 * Real.pi / 25) := by ring
    have harg1 : Real.pi * (4 / 5 : ℝ) * ((6 / 5 : ℝ) - 0) = 24 * Real.pi / 25 := by ring
    simp only [discreteSineKernel_def, sub_self, mul_zero, Real.sinc_zero, harg0, Real.sinc_neg,
      harg1]
    have hsinc_le : Real.sinc (24 * Real.pi / 25) ≤ 1 :=
      (abs_le.mp (Real.abs_sinc_le_one _)).2
    linarith
  · have harg0 : Real.pi * (4 / 5 : ℝ) * ((0 : ℝ) - 6 / 5) = -(24 * Real.pi / 25) := by ring
    have harg1 : Real.pi * (4 / 5 : ℝ) * ((6 / 5 : ℝ) - 0) = 24 * Real.pi / 25 := by ring
    simp only [discreteSineKernel_def, sub_self, mul_zero, Real.sinc_zero, harg0, Real.sinc_neg,
      harg1]
    have hsinc_pos : 0 < Real.sinc (24 * Real.pi / 25) := by
      refine Real.sinc_pos ?_
      rw [abs_of_pos (by positivity : 0 < 24 * Real.pi / 25)]
      linarith [Real.pi_pos]
    linarith

private theorem discreteCoulombKernel_two_node_base {w : ℝ → ℝ}
    (hw_pos : 0 < w (1 / 4 : ℝ)) (hw_sym : w (3 / 4 : ℝ) = w (1 / 4 : ℝ)) :
    let Λ := MeasureTheory.quantizedNodeFinset (fun _ : ℝ ↦ (1 : ℝ)) 2
    (1 / 4 : ℝ) ∈ Λ ∧ (3 / 4 : ℝ) ∈ Λ ∧
      discreteCoulombKernel Λ w 1 (1 / 4 : ℝ) (1 / 4 : ℝ) =
        discreteSineKernel (1 / 2) 1 1 0 0 := by
  have hΛ : MeasureTheory.quantizedNodeFinset (fun _ : ℝ ↦ (1 : ℝ)) 2 =
      {(1 / 4 : ℝ), (3 / 4 : ℝ)} := by
    ext x
    simp only [MeasureTheory.quantizedNodeFinset_def, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · left; rw [MeasureTheory.quantizedNode_const_one (by decide : (0 : ℕ) < 2)]; norm_num
      · right; rw [MeasureTheory.quantizedNode_const_one (by decide : (1 : ℕ) < 2)]; norm_num
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by decide⟩, by rw [MeasureTheory.quantizedNode_const_one (by decide)]; norm_num⟩
      · exact ⟨⟨1, by decide⟩, by rw [MeasureTheory.quantizedNode_const_one (by decide)]; norm_num⟩
  refine ⟨by rw [hΛ]; simp, by rw [hΛ]; simp, ?_⟩
  rw [hΛ, discreteCoulombKernel_def, ite_eq_left_iff.mpr (fun h ↦ (h ⟨by simp, by simp⟩).elim),
    Finset.sum_range_one, discreteGramSchmidtMonicPoly_zero, eval_one, one_mul,
    discreteGramSchmidtNormSq_eq, discreteGramSchmidtMonicPoly_zero,
    Finset.sum_pair (by norm_num : (1 / 4 : ℝ) ≠ 3 / 4)]
  simp only [eval_one, one_pow, one_mul, hw_sym, Real.sqrt_mul_self hw_pos.le,
    discreteSineKernel_self]
  field_simp [hw_pos.ne']; ring

private theorem not_isRegularConstrainedCoulombEquilibrium_const_half_one :
    ¬ PaperLib.MeasureTheory.IsRegularConstrainedCoulombEquilibrium (1 / 2 : ℝ) (fun _ ↦ (0 : ℝ))
        (fun _ ↦ (1 : ℝ)) (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) := by
  rintro ⟨_, _, _, _, _, m, hm, a, _, hmono, ha0, ham, _, hband_int, _, _, _⟩
  let i₀ : Fin m := ⟨0, hm⟩
  have ha_pos : 0 < a i₀.succ := ha0 ▸ hmono i₀.castSucc_lt_succ
  have ha_le1 : a i₀.succ ≤ 1 := (hmono.monotone (Fin.le_last _)).trans ham.le
  have hy_mem : a i₀.succ / 2 ∈ Set.Ioo (a i₀.castSucc) (a i₀.succ) :=
    ⟨by rw [show a i₀.castSucc = 0 from ha0]; positivity, half_lt_self ha_pos⟩
  have hy_Icc : a i₀.succ / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hband := hband_int i₀ ⟨a i₀.succ / 2, hy_mem, by rw [Set.indicator_of_mem hy_Icc]; norm_num⟩
  linarith [hband.1, show a i₀.castSucc = 0 from ha0]

end PaperLib.Polynomial

end
