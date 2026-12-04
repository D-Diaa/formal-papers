module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Ordered

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.ODE.SecondOrder

/-!
# Half-Line Stationary McKean–KPP ODE: Energy, Comparison, and Root Structure

This module formalizes the analytical foundations for one-dimensional half-line stationary
McKean–KPP equations,
$$0 = \frac{1}{2} u''(x) + \lambda \bigl(G(u(x)) - u(x)\bigr) \qquad (x \ge 0),$$
corresponding:

1. **Classical half-line stationary solutions (`IsHalfLineStationarySol` and
   `IsBundledHalfLineStationarySol`)**: `ContDiffOn ℝ 2` regularity on `[0, ∞)` with the stationary
   McKean–KPP equation, `EqOn` congruence, interior derivative identifications on `(0, ∞)`, and the
   bundled `C(Ici (0 : ℝ), ℝ)` interface.
2. **Newtonian potential, energy conservation, and elliptic comparison**: `mckppPotential`,
   `energy_const_of_isHalfLineStationarySol`, `absurd_of_deriv_deriv_le_neg_const`,
   `deriv_nonneg_of_deriv_deriv_nonpos`, `monotoneOn_of_deriv_deriv_nonpos`, second-order
   Grönwall uniqueness `eq_const_of_val_eq_and_deriv_eq_zero`, and maximum-principle comparison
   `elliptic_comparison_Icc`.
3. **Critical binary closed form (`binaryExplicitSol`)**:
   $$u_{\mathrm{bin},\lambda}(x) = 1 - \frac{1}{(\sqrt{\lambda/6}\, x + 1)^2}$$
   for $G(s) = (1 + s^2)/2$ and $\lambda \ge 0$, proving its boundary value, range in $[0, 1)$,
   half-line ODE verification, and far-field limit $1$ when $\lambda > 0$.
4. **Probabilistic polynomial generating functions (`IsProbabilisticGenPoly`)**:
   convexity of $s \mapsto G(s) - s$ on $[0, 1]$, existence and characterization of the least
   fixed point $q \in [0, 1]$, strict antitonicity of $s \mapsto G(s) - s$ on $[0, q]$ when $q > 0$,
   local Lipschitz bounds around roots, potential monotonicity, and the $q = 0$ uniqueness theorem
   `eqOn_zero_of_q_zero`.

## Main declarations

* `PaperLib.ProbabilityTheory.IsHalfLineStationarySol`,
  `PaperLib.ProbabilityTheory.isHalfLineStationarySol_def`,
  `PaperLib.ProbabilityTheory.isHalfLineStationarySol_iff`,
  `PaperLib.ProbabilityTheory.IsHalfLineStationarySol.congr_on`,
  `PaperLib.ProbabilityTheory.IsBundledHalfLineStationarySol`,
  `PaperLib.ProbabilityTheory.isBundledHalfLineStationarySol_def`,
  `PaperLib.ProbabilityTheory.isBundledHalfLineStationarySol_iff`.
* `PaperLib.ProbabilityTheory.mckppPotential`,
  `PaperLib.ProbabilityTheory.energy_const_of_isHalfLineStationarySol`,
  `PaperLib.ProbabilityTheory.absurd_of_deriv_deriv_le_neg_const`,
  `PaperLib.ProbabilityTheory.deriv_nonneg_of_deriv_deriv_nonpos`,
  `PaperLib.ProbabilityTheory.monotoneOn_of_deriv_deriv_nonpos`,
  `PaperLib.ProbabilityTheory.eq_const_of_val_eq_and_deriv_eq_zero`,
  `PaperLib.ProbabilityTheory.elliptic_comparison_Icc`.
* `PaperLib.ProbabilityTheory.binaryExplicitSol`,
  `PaperLib.ProbabilityTheory.binaryExplicitSol_zero`,
  `PaperLib.ProbabilityTheory.binaryExplicitSol_mem_Icc`,
  `PaperLib.ProbabilityTheory.isHalfLineStationarySol_binaryExplicitSol`,
  `PaperLib.ProbabilityTheory.tendsto_binaryExplicitSol_atTop`.
* `PaperLib.ProbabilityTheory.IsProbabilisticGenPoly`,
  `PaperLib.ProbabilityTheory.isProbabilisticGenPoly_def`,
  `PaperLib.ProbabilityTheory.isProbabilisticGenPoly_iff`,
  `PaperLib.ProbabilityTheory.IsProbabilisticGenPoly.sum_coeff_eq_eval_one`,
  `PaperLib.ProbabilityTheory.IsProbabilisticGenPoly.convexOn_eval_sub`,
  `PaperLib.ProbabilityTheory.IsProbabilisticGenPoly.exists_isLeast_fixedPoint`,
  `PaperLib.ProbabilityTheory.IsProbabilisticGenPoly.strictAntiOn_eval_sub`,
  `PaperLib.ProbabilityTheory.IsProbabilisticGenPoly.polynomial_lipschitz_around_root`,
  `PaperLib.ProbabilityTheory.mckppPotential_eval_sub_strictMonoOn_Icc`,
  `PaperLib.ProbabilityTheory.mckppPotential_eval_sub_nonpos_Icc_of_q_zero`,
  `PaperLib.ProbabilityTheory.eqOn_zero_of_q_zero`.
-/

public section

noncomputable section

open Filter Polynomial Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Classical Half-Line Stationary McKean–KPP Solutions and Interior Derivatives -/

section StationarySolution

/-- Classical half-line stationary solution predicate for `0 = (1/2) u'' + lam * (G(u) - u)` on
`[0, ∞)` with `ContDiffOn ℝ 2` regularity. -/
def IsHalfLineStationarySol (lam : ℝ) (G : ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Ici 0) ∧
    ∀ x ∈ Ici 0, 0 = (1 / 2 : ℝ) * iteratedDerivWithin 2 u (Ici 0) x + lam * (G (u x) - u x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsHalfLineStationarySol`. -/
theorem isHalfLineStationarySol_def (lam : ℝ) (G : ℝ → ℝ) (u : ℝ → ℝ) :
    IsHalfLineStationarySol lam G u ↔
      ContDiffOn ℝ 2 u (Ici 0) ∧
        ∀ x ∈ Ici 0,
          0 = (1 / 2 : ℝ) * iteratedDerivWithin 2 u (Ici 0) x + lam * (G (u x) - u x) :=
  Iff.rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsHalfLineStationarySol`. -/
@[grind =]
theorem isHalfLineStationarySol_iff (lam : ℝ) (G : ℝ → ℝ) (u : ℝ → ℝ) :
    IsHalfLineStationarySol lam G u ↔
      ContDiffOn ℝ 2 u (Ici 0) ∧
        ∀ x ∈ Ici 0,
          0 = (1 / 2 : ℝ) * iteratedDerivWithin 2 u (Ici 0) x + lam * (G (u x) - u x) :=
  Iff.rfl

/-- Invariance of `PaperLib.ProbabilityTheory.IsHalfLineStationarySol` under agreement on
`[0, ∞)`. -/
theorem IsHalfLineStationarySol.congr_on {lam : ℝ} {G u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsHalfLineStationarySol lam G u₁) (hEq : EqOn u₁ u₂ (Ici 0)) :
    IsHalfLineStationarySol lam G u₂ := by
  refine ⟨hu₁.1.congr fun x hx ↦ (hEq hx).symm, fun x hx ↦ ?_⟩
  have h2 : iteratedDerivWithin 2 u₂ (Ici 0) x = iteratedDerivWithin 2 u₁ (Ici 0) x :=
    iteratedDerivWithin_congr hEq.symm hx
  rw [h2, ← hEq hx]
  exact hu₁.2 x hx

/-- Any function with `ContDiffOn ℝ 2 u (Ici 0)` is continuous on `[0, ∞)`. -/
theorem continuousOn_of_contDiffOn_two_Ici {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Ici 0)) :
    ContinuousOn u (Ici 0) :=
  hu.continuousOn

/-- For `ContDiffOn ℝ 2 u (Ici 0)`, the within-set derivative on `[0, ∞)` is continuous on
`[0, ∞)`. -/
theorem continuousOn_derivWithin_of_contDiffOn_two_Ici {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Ici 0)) : ContinuousOn (derivWithin u (Ici 0)) (Ici 0) :=
  hu.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)

/-- For `ContDiffOn ℝ 2 u (Ici 0)` and `x > 0`, `u` is `C^2` in a neighborhood of `x`. -/
theorem contDiffAt_two_of_contDiffOn_two_Ici {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Ici 0))
    {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 u x :=
  (hu x hx.le).contDiffAt (Ici_mem_nhds hx)

/-- At every interior point `x > 0`, `derivWithin u (Ici 0) x = deriv u x`. -/
theorem derivWithin_Ici_eq_deriv {u : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    derivWithin u (Ici 0) x = deriv u x :=
  derivWithin_of_mem_nhds (Ici_mem_nhds hx)

/-- At every interior point `x > 0`, `iteratedDerivWithin 2 u (Ici 0) x = deriv (deriv u) x`. -/
theorem iteratedDerivWithin_two_Ici_eq_deriv_deriv {u : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    iteratedDerivWithin 2 u (Ici 0) x = deriv (deriv u) x := by
  have hmem : Ioi (0 : ℝ) ∈ 𝓝 x := Ioi_mem_nhds hx
  have h1 : iteratedDerivWithin 2 u (Ici 0) x = iteratedDerivWithin 2 u (Ioi 0) x := by
    rw [iteratedDerivWithin, iteratedDerivWithin]
    have hset : Ici (0 : ℝ) =ᶠ[𝓝 x] Ioi (0 : ℝ) := by
      filter_upwards [hmem] with y hy
      exact ⟨fun _ ↦ hy, fun _ ↦ hy.le⟩
    rw [iteratedFDerivWithin_congr_set hset 2]
  rw [h1, iteratedDerivWithin_of_isOpen isOpen_Ioi hx, iteratedDeriv_succ, iteratedDeriv_one]

/-- Bundled `C(Ici (0 : ℝ), ℝ)` version of
`PaperLib.ProbabilityTheory.IsHalfLineStationarySol`. -/
def IsBundledHalfLineStationarySol (lam : ℝ) (G : ℝ → ℝ) (u : C(Ici (0 : ℝ), ℝ)) : Prop :=
  IsHalfLineStationarySol lam G (fun x ↦ u ⟨max 0 x, le_max_left 0 x⟩)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsBundledHalfLineStationarySol`. -/
theorem isBundledHalfLineStationarySol_def (lam : ℝ) (G : ℝ → ℝ) (u : C(Ici (0 : ℝ), ℝ)) :
    IsBundledHalfLineStationarySol lam G u ↔
      IsHalfLineStationarySol lam G (fun x ↦ u ⟨max 0 x, le_max_left 0 x⟩) :=
  Iff.rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsBundledHalfLineStationarySol`. -/
@[simp, grind =]
theorem isBundledHalfLineStationarySol_iff (lam : ℝ) (G : ℝ → ℝ) (u : C(Ici (0 : ℝ), ℝ)) :
    IsBundledHalfLineStationarySol lam G u ↔
      IsHalfLineStationarySol lam G (fun x ↦ u ⟨max 0 x, le_max_left 0 x⟩) :=
  Iff.rfl

/-- Equivalence between `IsBundledHalfLineStationarySol` and `IsHalfLineStationarySol` for a
function continuous on `[0, ∞)`. -/
theorem isBundledHalfLineStationarySol_mk_iff {lam : ℝ} {G : ℝ → ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) :
    IsBundledHalfLineStationarySol lam G ⟨(Ici (0 : ℝ)).domRestrict u, hu.domRestrict⟩ ↔
      IsHalfLineStationarySol lam G u := by
  constructor
  · intro h
    refine h.congr_on fun x hx ↦ ?_
    simp [Set.domRestrict_apply, max_eq_right (mem_Ici.mp hx)]
  · intro h
    refine h.congr_on fun x hx ↦ ?_
    simp [Set.domRestrict_apply, max_eq_right (mem_Ici.mp hx)]

private noncomputable def toBundledIci {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) :
    C(Ici (0 : ℝ), ℝ) :=
  ⟨(Ici (0 : ℝ)).domRestrict u, hu.domRestrict⟩

private lemma toBundledIci_apply {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    {x : ℝ} (hx : 0 ≤ x) : toBundledIci hu ⟨x, hx⟩ = u x :=
  rfl

private lemma isHalfLineStationarySol_ext_eqOn {lam : ℝ} {G : ℝ → ℝ} {u v : ℝ → ℝ}
    (hu : IsHalfLineStationarySol lam G u) (hv : IsHalfLineStationarySol lam G v) :
    EqOn (fun x ↦ toBundledIci (continuousOn_of_contDiffOn_two_Ici hu.1) ⟨max 0 x, le_max_left 0 x⟩)
      (fun x ↦ toBundledIci (continuousOn_of_contDiffOn_two_Ici hv.1) ⟨max 0 x, le_max_left 0 x⟩)
      (Ici 0) → EqOn u v (Ici 0) := by
  intro hEq x hx
  have h := hEq hx
  dsimp only at h
  rw [toBundledIci_apply, toBundledIci_apply] at h
  simpa [max_eq_right (mem_Ici.mp hx)] using h

/-- Interior ODE equality `deriv (deriv u) x = -2 * lam * (G (u x) - u x)` for `x > 0`. -/
theorem deriv_deriv_eq_of_isHalfLineStationarySol {lam : ℝ} {G u : ℝ → ℝ}
    (hu : IsHalfLineStationarySol lam G u) {x : ℝ} (hx : 0 < x) :
    deriv (deriv u) x = -2 * lam * (G (u x) - u x) := by
  have h := hu.2 x hx.le
  rw [iteratedDerivWithin_two_Ici_eq_deriv_deriv hx] at h
  linarith

/-- On `(0, ∞)`, `u` has `HasDerivAt` with derivative `deriv u x`, and `deriv u` has
`HasDerivAt` with derivative `deriv (deriv u) x`. -/
theorem hasDerivAt_of_contDiffOn_two_Ici {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Ici 0))
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x := by
  have hcd := contDiffAt_two_of_contDiffOn_two_Ici hu hx
  have hd1 : DifferentiableAt ℝ u x := hcd.differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (deriv u) x :=
    (hcd.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact ⟨hd1.hasDerivAt, hd2.hasDerivAt⟩

/-- On `[0, b]`, `u` has `HasDerivWithinAt` with derivative `derivWithin u (Ici 0) x`, and
`derivWithin u (Ici 0)` has `HasDerivWithinAt` with `iteratedDerivWithin 2 u (Ici 0) x`. -/
private lemma hasDerivWithinAt_Icc_of_contDiffOn_two_Ici {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) :
    (∀ s ∈ Icc a b, HasDerivWithinAt u (derivWithin u (Ici 0) s) (Icc a b) s) ∧
      (∀ s ∈ Icc a b,
        HasDerivWithinAt (derivWithin u (Ici 0))
          (iteratedDerivWithin 2 u (Ici 0) s) (Icc a b) s) := by
  have hs_sub : Icc a b ⊆ Ici (0 : ℝ) := fun s hs ↦ ha.trans hs.1
  have hd1 : DifferentiableOn ℝ u (Ici 0) := hu.differentiableOn (by norm_num)
  have hd2 : DifferentiableOn ℝ (derivWithin u (Ici 0)) (Ici 0) :=
    (hu.derivWithin (uniqueDiffOn_Ici 0) (m := 1) (by norm_num)).differentiableOn (by norm_num)
  refine ⟨fun s hs ↦ (hd1 s (hs_sub hs)).hasDerivWithinAt.mono hs_sub, fun s hs ↦ ?_⟩
  have h2 := (hd2 s (hs_sub hs)).hasDerivWithinAt.mono hs_sub
  rw [iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one]
  exact h2

end StationarySolution

/-! ### 2. Potential, Energy Conservation, and Elliptic Comparison -/

section EnergyAndComparison

/-- The McKean–KPP Newtonian potential `V(s) = 2 * lam * ∫ r in 0..s, g r`. -/
def mckppPotential (lam : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * lam * ∫ r in (0 : ℝ)..s, g r

/-- Definitional expansion of `PaperLib.ProbabilityTheory.mckppPotential`. -/
theorem mckppPotential_def (lam : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    mckppPotential lam g s = 2 * lam * ∫ r in (0 : ℝ)..s, g r := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.mckppPotential` at `0`. -/
@[simp, grind =]
theorem mckppPotential_zero (lam : ℝ) (g : ℝ → ℝ) : mckppPotential lam g 0 = 0 := by
  simp [mckppPotential, intervalIntegral.integral_same]

/-- Derivative of `PaperLib.ProbabilityTheory.mckppPotential` when `g` is continuous. -/
theorem hasDerivAt_mckppPotential (lam : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (s : ℝ) :
    HasDerivAt (mckppPotential lam g) (2 * lam * g s) s := by
  have hint : IntervalIntegrable g MeasureTheory.volume 0 s := hg.intervalIntegrable 0 s
  have hFTC := intervalIntegral.integral_hasDerivAt_right hint
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  exact hFTC.const_mul (2 * lam)

/-- Conservation of Newtonian energy `E(x) = (1/2) (u'(x))^2 + V(u x)` on `[0, ∞)`. -/
theorem energy_const_of_isHalfLineStationarySol {lam : ℝ} {G u : ℝ → ℝ}
    (hG : Continuous G) (hu : IsHalfLineStationarySol lam G u) :
    ∃ E₀ : ℝ,
      ((1 / 2 : ℝ) * (derivWithin u (Ici 0) 0) ^ 2 +
        mckppPotential lam (fun s ↦ G s - s) (u 0) = E₀) ∧
      (∀ x ∈ Ici (0 : ℝ),
        (1 / 2 : ℝ) * (derivWithin u (Ici 0) x) ^ 2 +
          mckppPotential lam (fun s ↦ G s - s) (u x) = E₀) ∧
      (∀ x ∈ Ioi (0 : ℝ),
        (1 / 2 : ℝ) * (deriv u x) ^ 2 +
          mckppPotential lam (fun s ↦ G s - s) (u x) = E₀) := by
  let g : ℝ → ℝ := fun s ↦ G s - s
  have hg : Continuous g := hG.sub continuous_id
  let E : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (derivWithin u (Ici 0) x) ^ 2 + mckppPotential lam g (u x)
  have hE_Ioi : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt E 0 x := by
    intro x (hx : 0 < x)
    obtain ⟨hdu, hddu⟩ := hasDerivAt_of_contDiffOn_two_Ici hu.1 hx
    have hV : HasDerivAt (fun t ↦ mckppPotential lam g (u t))
        ((2 * lam * g (u x)) * deriv u x) x :=
      (hasDerivAt_mckppPotential lam hg (u x)).comp x hdu
    have heq_nhds : derivWithin u (Ici 0) =ᶠ[𝓝 x] deriv u := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact derivWithin_Ici_eq_deriv hy
    have hdu'_within : HasDerivAt (derivWithin u (Ici 0)) (deriv (deriv u) x) x :=
      hddu.congr_of_eventuallyEq heq_nhds
    have hkin : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * (derivWithin u (Ici 0) t) ^ 2)
        ((1 / 2 : ℝ) * (2 * derivWithin u (Ici 0) x * deriv (deriv u) x)) x := by
      convert (hdu'_within.pow 2).const_mul (1 / 2 : ℝ) using 1
      ring
    have hsum := hkin.add hV
    have h0 : (1 / 2 : ℝ) * (2 * derivWithin u (Ici 0) x * deriv (deriv u) x) +
        (2 * lam * g (u x)) * deriv u x = 0 := by
      rw [derivWithin_Ici_eq_deriv hx, deriv_deriv_eq_of_isHalfLineStationarySol hu hx]
      simp only [g]
      ring
    convert hsum using 1
    exact h0.symm
  have hE_cont : ContinuousOn E (Ici 0) := by
    have h1 := (continuousOn_derivWithin_of_contDiffOn_two_Ici hu.1).pow 2
    have h2 : Continuous (mckppPotential lam g) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_mckppPotential lam hg s).continuousAt
    exact (continuousOn_const.mul h1).add
      (h2.comp_continuousOn (continuousOn_of_contDiffOn_two_Ici hu.1))
  have hE_const : ∀ x ∈ Ici (0 : ℝ), E x = E 0 := by
    intro x hx
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
    · rfl
    · have hc : ContinuousOn E (Icc 0 x) := hE_cont.mono Icc_subset_Ici_self
      have hd : DifferentiableOn ℝ E (Ioo 0 x) := fun t ht ↦
        (hE_Ioi t ht.1).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc_mem, hderiv⟩ := exists_deriv_eq_slope E hx_pos hc hd
      have h0 : deriv E c = 0 := (hE_Ioi c hc_mem.1).deriv
      rw [h0] at hderiv
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hderiv.symm).resolve_right
        (sub_pos.mpr hx_pos).ne')
  refine ⟨E 0, rfl, hE_const, fun x hx ↦ ?_⟩
  rw [← derivWithin_Ici_eq_deriv hx]
  exact hE_const x hx.le

/-- If `u''(x) ≤ -c < 0` on `(0, ∞)`, then `0 ≤ u` on `[0, ∞)` is impossible. -/
theorem absurd_of_deriv_deriv_le_neg_const {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Ici 0))
    (hu_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ u x) {c : ℝ} (hc : 0 < c)
    (hdd : ∀ x ∈ Ioi (0 : ℝ), deriv (deriv u) x ≤ -c) : False := by
  have hu_cont : ContinuousOn u (Ici 0) := continuousOn_of_contDiffOn_two_Ici hu
  have hu'_cont : ContinuousOn (derivWithin u (Ici 0)) (Ici 0) :=
    continuousOn_derivWithin_of_contDiffOn_two_Ici hu
  have h1 : ∀ x ≥ (1 : ℝ), deriv u x ≤ deriv u 1 - c * (x - 1) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx1
    · linarith
    · have hc' : ContinuousOn (deriv u) (Icc 1 x) := by
        refine (hu'_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr zero_le_one))).congr ?_
        intro y hy
        exact (derivWithin_Ici_eq_deriv (lt_of_lt_of_le zero_lt_one hy.1)).symm
      have hd' : DifferentiableOn ℝ (deriv u) (Ioo 1 x) := fun y hy ↦
        (hasDerivAt_of_contDiffOn_two_Ici hu
          (zero_lt_one.trans hy.1)).2.differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (deriv u) hx1 hc' hd'
      have hle := hdd ξ (zero_lt_one.trans hξ.1)
      rw [hslope, div_le_iff₀ (sub_pos.mpr hx1)] at hle
      linarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ, 1 ≤ N ∧ deriv u N ≤ -1 := by
    refine ⟨max 1 (1 + (deriv u 1 + 1) / c), le_max_left _ _, ?_⟩
    have hle := h1 (max 1 (1 + (deriv u 1 + 1) / c)) (le_max_left _ _)
    have hge : 1 + (deriv u 1 + 1) / c ≤ max 1 (1 + (deriv u 1 + 1) / c) := le_max_right _ _
    have hmul : c * (1 + (deriv u 1 + 1) / c - 1) ≤
        c * (max 1 (1 + (deriv u 1 + 1) / c) - 1) := by
      gcongr
    have hcalc : c * (1 + (deriv u 1 + 1) / c - 1) = deriv u 1 + 1 := by
      field_simp [hc.ne']
      ring
    linarith
  have h_anti : ∀ x ≥ N, deriv u x ≤ -1 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hxN
    · exact hN.2
    · have hle : deriv u x - deriv u N ≤ 0 := by
        have hsub : Icc N x ⊆ Ici (0 : ℝ) := fun y hy ↦ zero_le_one.trans (hN.1.trans hy.1)
        have hc' : ContinuousOn (deriv u) (Icc N x) := by
          refine (hu'_cont.mono hsub).congr fun y hy ↦ ?_
          exact (derivWithin_Ici_eq_deriv (zero_lt_one.trans_le (hN.1.trans hy.1))).symm
        have hd' : DifferentiableOn ℝ (deriv u) (Ioo N x) := fun y hy ↦
          (hasDerivAt_of_contDiffOn_two_Ici hu
            (zero_lt_one.trans (hN.1.trans_lt hy.1))).2.differentiableAt.differentiableWithinAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (deriv u) hxN hc' hd'
        have hdd_ξ := hdd ξ (zero_lt_one.trans (hN.1.trans_lt hξ.1))
        rw [hslope, div_le_iff₀ (sub_pos.mpr hxN)] at hdd_ξ
        nlinarith [sub_pos.mpr hxN]
      linarith
  let M : ℝ := N + u N + 1
  have hMN : N < M := by linarith [hu_nonneg N (zero_le_one.trans hN.1)]
  have hcM : ContinuousOn u (Icc N M) :=
    hu_cont.mono (fun y hy ↦ zero_le_one.trans (hN.1.trans hy.1))
  have hdM : DifferentiableOn ℝ u (Ioo N M) := fun y hy ↦
    (hasDerivAt_of_contDiffOn_two_Ici hu
      (zero_lt_one.trans (hN.1.trans_lt hy.1))).1.differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u hMN hcM hdM
  have hle := h_anti ξ hξ.1.le
  rw [hslope, div_le_iff₀ (sub_pos.mpr hMN)] at hle
  have huM := hu_nonneg M (zero_le_one.trans (hN.1.trans hMN.le))
  linarith

/-- If `u'' ≤ 0` on `(0, ∞)` and `0 ≤ u` on `[0, ∞)`, then `deriv u x ≥ 0` for all `x > 0`
(hence `u` is monotone on `[0, ∞)`). -/
theorem deriv_nonneg_of_deriv_deriv_nonpos {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Ici 0))
    (hu_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ u x)
    (hdd : ∀ x ∈ Ioi (0 : ℝ), deriv (deriv u) x ≤ 0) :
    ∀ x ∈ Ioi (0 : ℝ), 0 ≤ deriv u x := by
  have hu_cont : ContinuousOn u (Ici 0) := continuousOn_of_contDiffOn_two_Ici hu
  have hu'_cont : ContinuousOn (derivWithin u (Ici 0)) (Ici 0) :=
    continuousOn_derivWithin_of_contDiffOn_two_Ici hu
  by_contra hneg
  push Not at hneg
  obtain ⟨x₀, hx₀, hux₀⟩ := hneg
  have h_le : ∀ x ≥ x₀, deriv u x ≤ deriv u x₀ := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hxx₀
    · exact le_rfl
    · have hsub : Icc x₀ x ⊆ Ici (0 : ℝ) := fun y hy ↦ hx₀.le.trans hy.1
      have hc' : ContinuousOn (deriv u) (Icc x₀ x) := by
        refine (hu'_cont.mono hsub).congr fun y hy ↦ ?_
        exact (derivWithin_Ici_eq_deriv (hx₀.trans_le hy.1)).symm
      have hd' : DifferentiableOn ℝ (deriv u) (Ioo x₀ x) := fun y hy ↦
        (hasDerivAt_of_contDiffOn_two_Ici hu
          (hx₀.trans hy.1)).2.differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (deriv u) hxx₀ hc' hd'
      have hdd_ξ := hdd ξ (hx₀.trans hξ.1)
      rw [hslope, div_le_iff₀ (sub_pos.mpr hxx₀)] at hdd_ξ
      nlinarith [sub_pos.mpr hxx₀]
  let c := -deriv u x₀
  have hc : 0 < c := by linarith
  let M : ℝ := x₀ + (u x₀ + 1) / c
  have hx₀M : x₀ < M := by
    have hpos : 0 < (u x₀ + 1) / c := div_pos (by linarith [hu_nonneg x₀ hx₀.le]) hc
    linarith
  have hcM : ContinuousOn u (Icc x₀ M) := hu_cont.mono fun y hy ↦ hx₀.le.trans hy.1
  have hdM : DifferentiableOn ℝ u (Ioo x₀ M) := fun y hy ↦
    (hasDerivAt_of_contDiffOn_two_Ici hu (hx₀.trans hy.1)).1.differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u hx₀M hcM hdM
  have hle := h_le ξ hξ.1.le
  rw [hslope, div_le_iff₀ (sub_pos.mpr hx₀M)] at hle
  have hcalc : deriv u x₀ * (M - x₀) = -(u x₀ + 1) := by
    have hne : deriv u x₀ ≠ 0 := by linarith
    dsimp [M, c]
    field_simp [hne]
    ring
  have huM := hu_nonneg M (hx₀.le.trans hx₀M.le)
  linarith

/-- If `u'' ≤ 0` on `(0, ∞)` and `0 ≤ u` on `[0, ∞)`, then `u` is monotone on `[0, ∞)`. -/
theorem monotoneOn_of_deriv_deriv_nonpos {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Ici 0))
    (hu_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ u x)
    (hdd : ∀ x ∈ Ioi (0 : ℝ), deriv (deriv u) x ≤ 0) :
    MonotoneOn u (Ici 0) := by
  have h1 := deriv_nonneg_of_deriv_deriv_nonpos hu hu_nonneg hdd
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_of_contDiffOn_two_Ici hu) ?_ ?_
  · rw [interior_Ici]
    intro x hx
    exact (hasDerivAt_of_contDiffOn_two_Ici hu hx).1.differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact h1

/-- Second-order Grönwall uniqueness for `u - r` on `[0, ∞)` from an arbitrary point `x₁ ≥ 0`
where `u x₁ = r` and `derivWithin u (Ici 0) x₁ = 0`, provided `g` is Lipschitz on `u '' [a, b]`
and `g r = 0`. -/
theorem eq_const_of_val_eq_and_deriv_eq_zero {lam : ℝ} {G u : ℝ → ℝ}
    (hu : IsHalfLineStationarySol lam G u) (r : ℝ)
    (hL : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc a b, |2 * lam * (G (u s) - u s)| ≤ C * |u s - r|)
    {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (hval : u x₁ = r) (hder : derivWithin u (Ici 0) x₁ = 0) :
    ∀ x ∈ Ici (0 : ℝ), u x = r := by
  intro x hx
  let a := min x₁ x
  let b := max x₁ x
  have ha : 0 ≤ a := le_min hx₁ (mem_Ici.mp hx)
  have hab : a ≤ b := min_le_max
  obtain ⟨C, _, hC⟩ := hL a b ha hab
  obtain ⟨hy, hv⟩ := hasDerivWithinAt_Icc_of_contDiffOn_two_Ici hu.1 ha
  let y : ℝ → ℝ := fun s ↦ u s - r
  let v : ℝ → ℝ := fun s ↦ derivWithin u (Ici 0) s
  let v' : ℝ → ℝ := fun s ↦ iteratedDerivWithin 2 u (Ici 0) s
  have hy' : ∀ s ∈ Icc a b, HasDerivWithinAt y (v s) (Icc a b) s := fun s hs ↦
    (hy s hs).sub_const r
  have hv' : ∀ s ∈ Icc a b, HasDerivWithinAt v (v' s) (Icc a b) s := hv
  have hbound : ∀ s ∈ Icc a b, ‖(v s, v' s)‖ ≤ max 1 C * ‖(y s, v s)‖ + 0 := by
    intro s hs
    simp only [Prod.norm_def, add_zero]
    apply max_le
    · exact (le_max_right _ _).trans
        (le_mul_of_one_le_left (le_max_of_le_left (norm_nonneg _)) (le_max_left _ _))
    · have hs0 : 0 ≤ s := ha.trans hs.1
      have hode : v' s = -2 * lam * (G (u s) - u s) := by
        have h := hu.2 s hs0
        dsimp [v']
        linarith
      have hns : ‖v' s‖ ≤ C * ‖y s‖ := by
        have habs : |-2 * lam * (G (u s) - u s)| = |2 * lam * (G (u s) - u s)| := by
          rw [show -2 * lam * (G (u s) - u s) = -(2 * lam * (G (u s) - u s)) by ring, abs_neg]
        rw [hode, Real.norm_eq_abs, habs]
        simpa [y, Real.norm_eq_abs] using hC s hs
      exact hns.trans
        ((mul_le_mul_of_nonneg_right (le_max_right 1 C) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _)
            (zero_le_one.trans (le_max_left 1 C))))
  have hx₁_mem : x₁ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hx_mem : x ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hinit : ‖(y x₁, v x₁)‖ ≤ 0 := by
    simp [Prod.norm_def, y, v, hval, hder]
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (E := ℝ × ℝ)
    (f := fun s ↦ (y s, v s)) (f' := fun s ↦ (v s, v' s))
    hx₁_mem (fun s hs ↦ (hy' s hs).prodMk (hv' s hs)) hinit hbound x hx_mem
  simp only [Prod.norm_def, Real.norm_eq_abs, gronwallBound, zero_mul, zero_div, zero_add,
    ite_self, max_le_iff] at hgr
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hgr.1)

/-- Elliptic comparison on `[0, q]` for two classical half-line solutions with values in `[0, q]`
and asymptotic limit `q` as `x → +∞`, assuming `s ↦ G s - s` is strictly antitone on `[0, q]`. -/
theorem elliptic_comparison_Icc {lam q : ℝ} (hlam : 0 < lam) {G w₁ w₂ : ℝ → ℝ}
    (hanti : StrictAntiOn (fun s ↦ G s - s) (Icc 0 q))
    (hw₁ : IsHalfLineStationarySol lam G w₁) (hw₂ : IsHalfLineStationarySol lam G w₂)
    (hw₁_mem : ∀ x ∈ Ici (0 : ℝ), w₁ x ∈ Icc 0 q)
    (hw₂_mem : ∀ x ∈ Ici (0 : ℝ), w₂ x ∈ Icc 0 q)
    (h0 : w₁ 0 ≤ w₂ 0)
    (htend₁ : Tendsto w₁ atTop (𝓝 q)) (htend₂ : Tendsto w₂ atTop (𝓝 q)) :
    ∀ x ∈ Ici (0 : ℝ), w₁ x ≤ w₂ x := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x₀, hx₀, hx₀_lt⟩ := hnot
  let d : ℝ → ℝ := fun x ↦ w₁ x - w₂ x
  have hd_cont : ContinuousOn d (Ici 0) :=
    (continuousOn_of_contDiffOn_two_Ici hw₁.1).sub (continuousOn_of_contDiffOn_two_Ici hw₂.1)
  have hd_pos : 0 < d x₀ := sub_pos.mpr hx₀_lt
  have hd_tend : Tendsto d atTop (𝓝 0) := by
    simpa [d] using htend₁.sub htend₂
  obtain ⟨R, hR_pos, hR_le⟩ : ∃ R > x₀, ∀ x ≥ R, d x ≤ d x₀ / 2 := by
    have hev : ∀ᶠ x in atTop, d x < d x₀ / 2 := hd_tend.eventually (gt_mem_nhds (by linarith))
    rw [eventually_atTop] at hev
    obtain ⟨R₀, hR₀⟩ := hev
    refine ⟨max (x₀ + 1) R₀, by linarith [le_max_left (x₀ + 1) R₀], fun x hx ↦ ?_⟩
    exact (hR₀ x ((le_max_right (x₀ + 1) R₀).trans hx)).le
  have hR_nonneg : 0 ≤ R := (mem_Ici.mp hx₀).trans hR_pos.le
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hR_nonneg⟩
    (hd_cont.mono Icc_subset_Ici_self)
  have hx₀_Icc : x₀ ∈ Icc 0 R := ⟨mem_Ici.mp hx₀, hR_pos.le⟩
  have hdx₁_ge : d x₀ ≤ d x₁ := hx₁_max hx₀_Icc
  have hdx₁_pos : 0 < d x₁ := lt_of_lt_of_le hd_pos hdx₁_ge
  have hx₁_pos : 0 < x₁ := by
    by_contra hx₁_le
    have hx₁_eq : x₁ = 0 := le_antisymm (not_lt.mp hx₁_le) hx₁_mem.1
    rw [hx₁_eq] at hdx₁_pos
    linarith [sub_nonpos.mpr h0]
  have hx₁_lt_R : x₁ < R := by
    by_contra hx₁_ge
    have hx₁_eq : x₁ = R := le_antisymm hx₁_mem.2 (not_lt.mp hx₁_ge)
    have h1 := hR_le x₁ hx₁_eq.ge
    linarith [hd_pos, hdx₁_ge, h1]
  have hmax_loc : IsLocalMax d x₁ :=
    hx₁_max.isLocalMax (Icc_mem_nhds hx₁_pos hx₁_lt_R)
  have hd_cd : ContDiffAt ℝ 2 d x₁ :=
    (contDiffAt_two_of_contDiffOn_two_Ici hw₁.1 hx₁_pos).sub
      (contDiffAt_two_of_contDiffOn_two_Ici hw₂.1 hx₁_pos)
  have hdd_nonpos : deriv (deriv d) x₁ ≤ 0 :=
    TauCeti.deriv_deriv_nonpos_of_isLocalMax hd_cd.continuousAt hmax_loc
  have hdd_eq : deriv (deriv d) x₁ = deriv (deriv w₁) x₁ - deriv (deriv w₂) x₁ := by
    obtain ⟨_, hw₁_2⟩ := hasDerivAt_of_contDiffOn_two_Ici hw₁.1 hx₁_pos
    obtain ⟨_, hw₂_2⟩ := hasDerivAt_of_contDiffOn_two_Ici hw₂.1 hx₁_pos
    have hnhds : deriv d =ᶠ[𝓝 x₁] fun y ↦ deriv w₁ y - deriv w₂ y := by
      filter_upwards [Ioi_mem_nhds hx₁_pos] with y hy
      obtain ⟨hy1, _⟩ := hasDerivAt_of_contDiffOn_two_Ici hw₁.1 hy
      obtain ⟨hy2, _⟩ := hasDerivAt_of_contDiffOn_two_Ici hw₂.1 hy
      exact (hy1.sub hy2).deriv
    rw [hnhds.deriv_eq]
    exact (hw₁_2.sub hw₂_2).deriv
  have hode₁ := deriv_deriv_eq_of_isHalfLineStationarySol hw₁ hx₁_pos
  have hode₂ := deriv_deriv_eq_of_isHalfLineStationarySol hw₂ hx₁_pos
  have hlt_w : w₂ x₁ < w₁ x₁ := sub_pos.mp hdx₁_pos
  have hanti_w : G (w₁ x₁) - w₁ x₁ < G (w₂ x₁) - w₂ x₁ :=
    hanti (hw₂_mem x₁ hx₁_pos.le) (hw₁_mem x₁ hx₁_pos.le) hlt_w
  rw [hdd_eq, hode₁, hode₂] at hdd_nonpos
  nlinarith

end EnergyAndComparison

/-! ### 3. Critical Binary Explicit Profile -/

section CriticalBinary

/-- Explicit critical binary stationary McKean–KPP solution
`u(x) = 1 - 1 / (Real.sqrt (lam / 6) * x + 1)^2` on `[0, ∞)`. -/
def binaryExplicitSol (lam x : ℝ) : ℝ :=
  1 - 1 / (Real.sqrt (lam / 6) * x + 1) ^ 2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.binaryExplicitSol`. -/
theorem binaryExplicitSol_def (lam x : ℝ) :
    binaryExplicitSol lam x = 1 - 1 / (Real.sqrt (lam / 6) * x + 1) ^ 2 := by
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.binaryExplicitSol` at `0`. -/
@[simp, grind =]
theorem binaryExplicitSol_zero (lam : ℝ) : binaryExplicitSol lam 0 = 0 := by
  simp [binaryExplicitSol]

private lemma binaryDenom_ge_one {lam x : ℝ} (hx : 0 ≤ x) :
    1 ≤ Real.sqrt (lam / 6) * x + 1 := by
  have hmul : 0 ≤ Real.sqrt (lam / 6) * x := mul_nonneg (Real.sqrt_nonneg _) hx
  linarith

/-- Range containment `binaryExplicitSol lam x ∈ [0, 1]` for all `x ≥ 0`. -/
theorem binaryExplicitSol_mem_Icc (lam : ℝ) {x : ℝ} (hx : x ∈ Ici 0) :
    binaryExplicitSol lam x ∈ Icc 0 1 := by
  have hge : 1 ≤ Real.sqrt (lam / 6) * x + 1 := binaryDenom_ge_one (mem_Ici.mp hx)
  have hsq : 1 ≤ (Real.sqrt (lam / 6) * x + 1) ^ 2 := by nlinarith
  have hinv_le : 1 / (Real.sqrt (lam / 6) * x + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
  have hinv_pos : 0 < 1 / (Real.sqrt (lam / 6) * x + 1) ^ 2 := by positivity
  exact ⟨by dsimp [binaryExplicitSol]; linarith, by dsimp [binaryExplicitSol]; linarith⟩

/-- Strict interior bounds `0 < binaryExplicitSol lam x < 1` for `0 < lam` and `0 < x`. -/
theorem binaryExplicitSol_pos_and_lt_one {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    0 < binaryExplicitSol lam x ∧ binaryExplicitSol lam x < 1 := by
  have hsq_pos : 0 < Real.sqrt (lam / 6) := Real.sqrt_pos.mpr (by positivity)
  have hgt : 1 < Real.sqrt (lam / 6) * x + 1 := by nlinarith
  have hsq : 1 < (Real.sqrt (lam / 6) * x + 1) ^ 2 := by nlinarith
  have hinv_lt : 1 / (Real.sqrt (lam / 6) * x + 1) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hsq
  have hinv_pos : 0 < 1 / (Real.sqrt (lam / 6) * x + 1) ^ 2 := by positivity
  exact ⟨by dsimp [binaryExplicitSol]; linarith, by dsimp [binaryExplicitSol]; linarith⟩

/-- Far-field limit `binaryExplicitSol lam x → 1` as `x → +∞` when `0 < lam`. -/
theorem tendsto_binaryExplicitSol_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (binaryExplicitSol lam) atTop (𝓝 1) := by
  have hsq_pos : 0 < Real.sqrt (lam / 6) := Real.sqrt_pos.mpr (by positivity)
  have hlin : Tendsto (fun x ↦ Real.sqrt (lam / 6) * x + 1) atTop atTop :=
    (tendsto_id.const_mul_atTop hsq_pos).atTop_add tendsto_const_nhds
  have hpow : Tendsto (fun x ↦ (Real.sqrt (lam / 6) * x + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
  have hdiv : Tendsto (fun x ↦ 1 / (Real.sqrt (lam / 6) * x + 1) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  change Tendsto (fun x ↦ 1 - 1 / (Real.sqrt (lam / 6) * x + 1) ^ 2) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv

/-- Smoothness and explicit first/second derivatives of `binaryExplicitSol` on `[0, ∞)`. -/
private lemma binaryExplicitSol_contDiffOn_and_deriv2 (lam : ℝ) :
    ContDiffOn ℝ 2 (binaryExplicitSol lam) (Ici 0) ∧
      ∀ x ∈ Ici (0 : ℝ),
        iteratedDerivWithin 2 (binaryExplicitSol lam) (Ici 0) x =
          -6 * (Real.sqrt (lam / 6)) ^ 2 / (Real.sqrt (lam / 6) * x + 1) ^ 4 := by
  let a := Real.sqrt (lam / 6)
  let ψ : ℝ → ℝ := fun x ↦ a * x + 1
  have hψ_cd : ContDiffOn ℝ 2 ψ (Ici 0) :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
  have hψ_ne : ∀ x ∈ Ici (0 : ℝ), ψ x ^ 2 ≠ 0 := fun x hx ↦
    pow_ne_zero 2 (by linarith [binaryDenom_ge_one (lam := lam) (mem_Ici.mp hx)])
  have hcd : ContDiffOn ℝ 2 (binaryExplicitSol lam) (Ici 0) := by
    refine contDiffOn_const.sub (contDiffOn_const.div (hψ_cd.pow 2) hψ_ne)
  refine ⟨hcd, fun x hx ↦ ?_⟩
  let g₁ : ℝ → ℝ := fun t ↦ 2 * a / (a * t + 1) ^ 3
  let g₂ : ℝ → ℝ := fun t ↦ -6 * a ^ 2 / (a * t + 1) ^ 4
  have hg₁ : ∀ y ∈ Ici (0 : ℝ), HasDerivWithinAt (binaryExplicitSol lam) (g₁ y) (Ici 0) y := by
    intro y hy
    have hψ_pos : 0 < a * y + 1 := by linarith [binaryDenom_ge_one (lam := lam) (mem_Ici.mp hy)]
    have hψ_d : HasDerivWithinAt (fun t ↦ a * t + 1) a (Ici 0) y := by
      simpa using (((hasDerivAt_id y).const_mul a).add_const 1).hasDerivWithinAt (s := Ici 0)
    have hpow := HasDerivWithinAt.pow hψ_d 2
    have hdiv := HasDerivWithinAt.div (hasDerivWithinAt_const y (Ici 0) (1 : ℝ)) hpow
      (pow_ne_zero 2 hψ_pos.ne')
    have hsub := HasDerivWithinAt.sub (hasDerivWithinAt_const y (Ici 0) (1 : ℝ)) hdiv
    refine hsub.congr_deriv ?_
    dsimp [g₁]
    field_simp [hψ_pos.ne']
    ring
  have hdw₁ : EqOn (derivWithin (binaryExplicitSol lam) (Ici 0)) g₁ (Ici 0) := fun y hy ↦
    (hg₁ y hy).derivWithin ((uniqueDiffOn_Ici 0) y hy)
  have hg₂ : HasDerivWithinAt g₁ (g₂ x) (Ici 0) x := by
    have hψ_pos : 0 < a * x + 1 := by linarith [binaryDenom_ge_one (lam := lam) (mem_Ici.mp hx)]
    have hψ_d : HasDerivWithinAt (fun t ↦ a * t + 1) a (Ici 0) x := by
      simpa using (((hasDerivAt_id x).const_mul a).add_const 1).hasDerivWithinAt (s := Ici 0)
    have hpow := HasDerivWithinAt.pow hψ_d 3
    have hdiv := HasDerivWithinAt.div (hasDerivWithinAt_const x (Ici 0) (2 * a)) hpow
      (pow_ne_zero 3 hψ_pos.ne')
    refine hdiv.congr_deriv ?_
    dsimp [g₂]
    field_simp [hψ_pos.ne']
    ring
  have h2 : iteratedDerivWithin 2 (binaryExplicitSol lam) (Ici 0) x = g₂ x := by
    rw [iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one]
    rw [derivWithin_congr hdw₁ (hdw₁ hx)]
    exact hg₂.derivWithin ((uniqueDiffOn_Ici 0) x hx)
  exact h2

/-- `binaryExplicitSol lam` solves the half-line stationary McKean–KPP ODE for
`G(s) = (1 + s ^ 2) / 2` whenever `0 ≤ lam`. -/
theorem isHalfLineStationarySol_binaryExplicitSol {lam : ℝ} (hlam : 0 ≤ lam) :
    IsHalfLineStationarySol lam (fun s ↦ (1 + s ^ 2) / 2) (binaryExplicitSol lam) := by
  obtain ⟨hcd, h2⟩ := binaryExplicitSol_contDiffOn_and_deriv2 lam
  refine ⟨hcd, fun x hx ↦ ?_⟩
  rw [h2 x hx, Real.sq_sqrt (by positivity)]
  have hden : 0 < Real.sqrt (lam / 6) * x + 1 := by
    linarith [binaryDenom_ge_one (lam := lam) (mem_Ici.mp hx)]
  dsimp [binaryExplicitSol]
  field_simp [hden.ne']
  ring

/-- Equivalent quadratic-excess form of the ODE for `binaryExplicitSol lam`. -/
theorem isHalfLineStationarySol_binaryExplicitSol_sub_sq {lam : ℝ} (hlam : 0 ≤ lam) :
    ContDiffOn ℝ 2 (binaryExplicitSol lam) (Ici 0) ∧
      ∀ x ∈ Ici (0 : ℝ),
        0 = (1 / 2 : ℝ) * iteratedDerivWithin 2 (binaryExplicitSol lam) (Ici 0) x +
          lam * ((binaryExplicitSol lam x - 1) ^ 2 / 2) := by
  have h := isHalfLineStationarySol_binaryExplicitSol hlam
  refine ⟨h.1, fun x hx ↦ ?_⟩
  have hEq := h.2 x hx
  have halg : (1 + binaryExplicitSol lam x ^ 2) / 2 - binaryExplicitSol lam x =
      (binaryExplicitSol lam x - 1) ^ 2 / 2 := by ring
  simpa only [halg] using hEq

end CriticalBinary

/-! ### 4. Probabilistic Polynomial Generating Functions and Root Structure -/

section ProbabilisticGenPoly

/-- A polynomial `G : Polynomial ℝ` is a probabilistic generating function if all coefficients are
non-negative and `G.eval 1 = 1`. -/
def IsProbabilisticGenPoly (G : Polynomial ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ G.coeff n) ∧ G.eval 1 = 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsProbabilisticGenPoly`. -/
theorem isProbabilisticGenPoly_def (G : Polynomial ℝ) :
    IsProbabilisticGenPoly G ↔ (∀ n : ℕ, 0 ≤ G.coeff n) ∧ G.eval 1 = 1 :=
  Iff.rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsProbabilisticGenPoly`. -/
@[grind =]
theorem isProbabilisticGenPoly_iff (G : Polynomial ℝ) :
    IsProbabilisticGenPoly G ↔ (∀ n : ℕ, 0 ≤ G.coeff n) ∧ G.eval 1 = 1 :=
  Iff.rfl

namespace IsProbabilisticGenPoly

/-- Sum of coefficients equals `G.eval 1`. -/
theorem sum_coeff_eq_eval_one (G : Polynomial ℝ) :
    G.sum (fun _ a ↦ a) = G.eval 1 := by
  rw [Polynomial.eval_eq_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp

private lemma eval_nonneg {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ G.eval s := by
  rw [Polynomial.eval_eq_sum]
  exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (hG.1 n) (pow_nonneg hs n)

private lemma eval_le_one {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : G.eval s ≤ 1 := by
  rw [← hG.2, Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  simp only [one_pow, mul_one]
  exact mul_le_of_le_one_right (hG.1 n) (pow_le_one₀ hs0 hs1)

private lemma monotoneOn_eval {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G) :
    MonotoneOn (fun s ↦ G.eval s) (Ici 0) := by
  intro x hx y _ hxy
  simp only [Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum fun n _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mem_Ici.mp hx) hxy n) (hG.1 n)

/-- Convexity of `s ↦ G.eval s - s` on `[0, ∞)` for a probabilistic generating polynomial `G`. -/
theorem convexOn_eval_sub {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G) :
    ConvexOn ℝ (Ici 0) (fun s ↦ G.eval s - s) := by
  have hsum : ∀ S : Finset ℕ, ConvexOn ℝ (Ici (0 : ℝ)) (fun s ↦ ∑ n ∈ S, G.coeff n * s ^ n) := by
    intro S
    classical
    refine Finset.induction_on S ?_ ?_
    · simpa using convexOn_const (0 : ℝ) (convex_Ici 0)
    · intro n S hn ih
      have hterm : ConvexOn ℝ (Ici (0 : ℝ)) (fun s ↦ G.coeff n * s ^ n) :=
        (convexOn_pow n).smul (hG.1 n)
      convert hterm.add ih using 1
      ext s
      simp [Finset.sum_insert hn]
  have heq : EqOn (fun s ↦ ∑ n ∈ G.support, G.coeff n * s ^ n) (fun s ↦ G.eval s) (Ici 0) := by
    intro s _
    dsimp only
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  exact ((hsum G.support).congr heq).sub (concaveOn_id (convex_Ici 0))

/-- Existence of a unique least fixed point `q ∈ [0, 1]` of `G.eval s = s`. -/
theorem exists_isLeast_fixedPoint {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G) :
    ∃ q : ℝ, IsLeast {s ∈ Icc 0 1 | G.eval s = s} q := by
  let S : Set ℝ := {s ∈ Icc 0 1 | G.eval s = s}
  have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, hG.2⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_eq (Polynomial.continuous G) continuous_id)
  exact ⟨sInf S, hS_closed.isLeast_csInf hS_ne hS_bdd⟩

/-- Characterization `q = 0 ↔ G.eval 0 = 0` for the least fixed point `q ∈ [0, 1]`. -/
theorem least_fixedPoint_eq_zero_iff {G : Polynomial ℝ} {q : ℝ}
    (hq : IsLeast {s ∈ Icc 0 1 | G.eval s = s} q) :
    q = 0 ↔ G.eval 0 = 0 := by
  constructor
  · intro h0
    rw [← h0]
    exact hq.1.2
  · intro h0
    exact le_antisymm (hq.2 ⟨⟨le_rfl, zero_le_one⟩, h0⟩) hq.1.1.1

/-- For a subcritical or critical probabilistic polynomial `G ≠ X` (`G'(1) ≤ 1`), the least fixed
point in `[0, 1]` is `q = 1`. -/
theorem least_fixedPoint_eq_one_of_deriv_le_one {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G)
    (hder : G.derivative.eval 1 ≤ 1) (hX : G ≠ Polynomial.X) {q : ℝ}
    (hq : IsLeast {s ∈ Icc 0 1 | G.eval s = s} q) : q = 1 := by
  have hq_le : q ≤ 1 := hq.1.1.2
  by_contra hlt
  have hq_lt : q < 1 := lt_of_le_of_ne hq_le hlt
  have hle_on : ∀ s ∈ Ico q 1, G.eval s ≤ s := by
    intro s hs
    have hc := (convexOn_eval_sub hG).2 hq.1.1.1 zero_le_one
    let a := (1 - s) / (1 - q)
    let b := (s - q) / (1 - q)
    have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hs.2.le) h1q.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hs.1) h1q.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      field_simp [h1q.ne']
      ring
    have hpt : a * q + b * 1 = s := by
      dsimp [a, b]
      field_simp [h1q.ne']
      ring
    have hcv := hc ha hb hab
    simp only [smul_eq_mul, hq.1.2, hG.2, sub_self, mul_zero, add_zero] at hcv
    rw [hpt] at hcv
    linarith
  have hge_deriv : 1 ≤ G.derivative.eval 1 := by
    have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), (1 : ℝ) ≤ (G.eval 1 - G.eval s) / (1 - s) := by
      filter_upwards [Ioo_mem_nhdsLT hq_lt] with s hs
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      rw [le_div_iff₀ h1s, hG.2]
      linarith [hle_on s ⟨hs.1.le, hs.2⟩]
    have hslope : Tendsto (fun s ↦ (G.eval 1 - G.eval s) / (1 - s)) (𝓝[<] 1)
        (𝓝 (G.derivative.eval 1)) := by
      have hdiv := ((G.hasDerivAt 1).tendsto_slope).mono_left (nhdsLT_le_nhdsNE 1)
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
      have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs.ne
      have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs.ne.symm
      simp only [slope_def_field]
      field_simp [hs1, h1s]
      ring
    exact ge_of_tendsto hslope hev
  have hder_eq : G.derivative.eval 1 = 1 := le_antisymm hder hge_deriv
  have hge2_zero : ∀ n ≥ 2, G.coeff n = 0 := by
    let φ : ℕ → ℝ := fun n ↦ q ^ n - 1 - (n : ℝ) * (q - 1)
    have hsum_q : ∑ n ∈ Finset.range (G.natDegree + 1), G.coeff n * q ^ n = q := by
      rw [← Polynomial.eval_eq_sum_range, hq.1.2]
    have hsum_1 : ∑ n ∈ Finset.range (G.natDegree + 1), G.coeff n = 1 := by
      rw [← hG.2, Polynomial.eval_eq_sum_range]
      simp
    have hdeg_d : G.derivative.natDegree < G.natDegree + 1 :=
      Nat.lt_succ_of_le ((Polynomial.natDegree_derivative_le G).trans (Nat.sub_le _ _))
    have hsum_d : ∑ n ∈ Finset.range (G.natDegree + 1), G.coeff n * (n : ℝ) = 1 := by
      have hd1 : G.derivative.eval 1 =
          ∑ x ∈ Finset.range (G.natDegree + 1), G.coeff (x + 1) * ((x : ℝ) + 1) := by
        rw [Polynomial.eval_eq_sum_range' hdeg_d]
        simp [Polynomial.coeff_derivative]
      have hd2 : ∑ n ∈ Finset.range (G.natDegree + 2), G.coeff n * (n : ℝ) =
          ∑ x ∈ Finset.range (G.natDegree + 1), G.coeff (x + 1) * ((x : ℝ) + 1) := by
        rw [Finset.sum_range_succ']
        simp
      have hd3 : ∑ n ∈ Finset.range (G.natDegree + 2), G.coeff n * (n : ℝ) =
          ∑ n ∈ Finset.range (G.natDegree + 1), G.coeff n * (n : ℝ) := by
        rw [Finset.sum_range_succ, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]
        simp
      linarith [hder_eq, hd1, hd2, hd3]
    have hsum_φ : ∑ n ∈ Finset.range (G.natDegree + 1), G.coeff n * φ n = 0 := by
      have hrew : ∀ n : ℕ, G.coeff n * φ n =
          G.coeff n * q ^ n - G.coeff n - (G.coeff n * (n : ℝ)) * (q - 1) := fun n ↦ by
        dsimp [φ]
        ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hsum_q, hsum_1, hsum_d]
      ring
    have hφ_id : ∀ n : ℕ, φ n = (1 - q) * ((n : ℝ) - ∑ k ∈ Finset.range n, q ^ k) := fun n ↦ by
      dsimp [φ]
      linarith [geom_sum_mul_neg q n]
    have hφ_nonneg : ∀ n : ℕ, 0 ≤ φ n := fun n ↦ by
      rw [hφ_id]
      have hle : ∑ k ∈ Finset.range n, q ^ k ≤ (n : ℝ) := by
        have h1 : ∑ k ∈ Finset.range n, q ^ k ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hq.1.1.1 hq.1.1.2
        simpa using h1
      exact mul_nonneg (sub_nonneg.mpr hq.1.1.2) (sub_nonneg.mpr hle)
    have hφ_pos : ∀ n ≥ 2, 0 < φ n := by
      intro n hn2
      rcases n with _ | _ | m
      · omega
      · omega
      · rw [hφ_id]
        have hsplit2 : ∑ k ∈ Finset.range (m + 2), q ^ k =
            1 + q + ∑ k ∈ Finset.range m, q ^ (k + 2) := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [pow_zero]
          ring
        have hm_le : ∑ k ∈ Finset.range m, q ^ (k + 2) ≤ (m : ℝ) := by
          have h1 : ∑ k ∈ Finset.range m, q ^ (k + 2) ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hq.1.1.1 hq.1.1.2
          simpa using h1
        have hlt_m2 : ∑ k ∈ Finset.range (m + 2), q ^ k < ((m + 2 : ℕ) : ℝ) := by
          push_cast
          linarith [hq_lt, hsplit2, hm_le]
        exact mul_pos (sub_pos.mpr hq_lt) (sub_pos.mpr hlt_m2)
    intro n hn2
    by_cases hn_deg : G.natDegree < n
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt hn_deg
    · have hn_mem : n ∈ Finset.range (G.natDegree + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hn_deg))
      have hterm_nn : ∀ k ∈ Finset.range (G.natDegree + 1), 0 ≤ G.coeff k * φ k := fun k _ ↦
        mul_nonneg (hG.1 k) (hφ_nonneg k)
      have h0_term : G.coeff n * φ n = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_φ n hn_mem
      exact (mul_eq_zero.mp h0_term).resolve_right (hφ_pos n hn2).ne'
  have hG_eq : G = Polynomial.X := by
    ext n
    rcases lt_trichotomy n 1 with hn0 | rfl | hn2
    · obtain rfl : n = 0 := Nat.lt_one_iff.mp hn0
      have h0 : G.coeff 0 = 0 := by
        have hdeg2 : G.natDegree < 2 := by
          refine Nat.lt_succ_of_le ?_
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro m hm
          exact hge2_zero m (by omega)
        have hdeg1 : (derivative G).natDegree < 1 := by
          refine Nat.lt_succ_of_le ?_
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro m hm
          rw [Polynomial.coeff_derivative]
          have := hge2_zero (m + 1) (by omega)
          simp [this]
        have h1 : G.coeff 0 + G.coeff 1 = G.eval 1 := by
          rw [Polynomial.eval_eq_sum_range' hdeg2]
          simp [Finset.sum_range_succ]
        have hder1 : G.coeff 1 = G.derivative.eval 1 := by
          rw [Polynomial.eval_eq_sum_range' hdeg1]
          simp [Polynomial.coeff_derivative]
        linarith [hG.2, hder_eq]
      simp [h0]
    · have hdeg1 : (derivative G).natDegree < 1 := by
        refine Nat.lt_succ_of_le ?_
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro m hm
        rw [Polynomial.coeff_derivative]
        have := hge2_zero (m + 1) (by omega)
        simp [this]
      have hder1 : G.coeff 1 = G.derivative.eval 1 := by
        rw [Polynomial.eval_eq_sum_range' hdeg1]
        simp [Polynomial.coeff_derivative]
      simp [hder1, hder_eq]
    · rw [Polynomial.coeff_X_of_ne_one (by omega), hge2_zero n hn2]
  exact hX hG_eq

/-- Positivity `0 < G.eval s - s` on `[0, q)` and strict antitonicity on `[0, q]` when `0 < q`. -/
theorem eval_sub_pos_and_strictAntiOn {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G)
    {q : ℝ} (hq : IsLeast {s ∈ Icc 0 1 | G.eval s = s} q) (hq_pos : 0 < q) :
    (∀ s ∈ Ico 0 q, 0 < G.eval s - s) ∧ StrictAntiOn (fun s ↦ G.eval s - s) (Icc 0 q) := by
  have hpos : ∀ s ∈ Ico 0 q, 0 < G.eval s - s := by
    intro s hs
    by_contra hle
    push Not at hle
    have h0s : 0 ≤ G.eval 0 - 0 := by simpa using eval_nonneg hG le_rfl
    have hcont : ContinuousOn (fun r ↦ G.eval r - r) (Icc 0 s) :=
      ((Polynomial.continuous G).sub continuous_id).continuousOn
    have hmem : (0 : ℝ) ∈ Icc (G.eval s - s) (G.eval 0 - 0) := ⟨hle, h0s⟩
    obtain ⟨r, hr, hr_eq⟩ := intermediate_value_Icc' hs.1 hcont hmem
    have hr_Icc : r ∈ Icc 0 1 := ⟨hr.1, hr.2.trans (hs.2.le.trans hq.1.1.2)⟩
    have hr_mem : r ∈ {s ∈ Icc 0 1 | G.eval s = s} := ⟨hr_Icc, sub_eq_zero.mp hr_eq⟩
    have hqr := hq.2 hr_mem
    linarith [hr.2, hs.2]
  refine ⟨hpos, fun s₁ hs₁ s₂ hs₂ h12 ↦ ?_⟩
  rcases eq_or_lt_of_le hs₂.2 with rfl | hs₂_lt
  · dsimp only
    rw [hq.1.2, sub_self]
    exact hpos s₁ ⟨hs₁.1, h12⟩
  · have hq_sub : 0 < q - s₁ := sub_pos.mpr (h12.trans hs₂_lt)
    let θ := (s₂ - s₁) / (q - s₁)
    have hθ_pos : 0 < θ := div_pos (sub_pos.mpr h12) hq_sub
    have hθ_lt : θ < 1 := (div_lt_one hq_sub).mpr (by linarith)
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
    have hcv := (convexOn_eval_sub hG).2 hs₁.1 hq.1.1.1 h1θ_pos.le hθ_pos.le (by ring)
    have hpt : (1 - θ) • s₁ + θ • q = s₂ := by
      simp only [smul_eq_mul]
      dsimp [θ]
      field_simp [hq_sub.ne']
      ring
    dsimp only at hcv ⊢
    rw [hpt, hq.1.2, sub_self, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hcv
    have hg1_pos : 0 < G.eval s₁ - s₁ := hpos s₁ ⟨hs₁.1, h12.trans hs₂_lt⟩
    have hlt : (1 - θ) * (G.eval s₁ - s₁) < G.eval s₁ - s₁ := by nlinarith
    exact hcv.trans_lt hlt

/-- Strict antitonicity of `s ↦ G.eval s - s` on `[0, q]` when `0 < q`. -/
theorem strictAntiOn_eval_sub {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G)
    {q : ℝ} (hq : IsLeast {s ∈ Icc 0 1 | G.eval s = s} q) (hq_pos : 0 < q) :
    StrictAntiOn (fun s ↦ G.eval s - s) (Icc 0 q) :=
  (eval_sub_pos_and_strictAntiOn hG hq hq_pos).2

/-- When `q = 0` and `G ≠ X`, `G.eval s - s < 0` on `(0, 1)`. -/
private lemma eval_sub_neg_Ioo_of_q_zero {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G)
    (h0 : G.eval 0 = 0) (hX : G ≠ Polynomial.X) :
    ∀ s ∈ Ioo 0 1, G.eval s - s < 0 := by
  have hc0 : G.coeff 0 = 0 := by
    have h0' := h0
    rw [Polynomial.eval_eq_sum_range] at h0'
    simpa [Finset.sum_range_succ'] using h0'
  have hsum_eq : ∑ n ∈ G.support, G.coeff n = 1 := by
    have := sum_coeff_eq_eval_one G
    rw [Polynomial.sum_def, hG.2] at this
    exact this
  have hc1_lt : G.coeff 1 < 1 := by
    by_contra hge
    push Not at hge
    have hc1_le : G.coeff 1 ≤ 1 := by
      by_cases h1 : (1 : ℕ) ∈ G.support
      · exact (Finset.single_le_sum (fun n _ ↦ hG.1 n) h1).trans hsum_eq.le
      · rw [Polynomial.notMem_support_iff.mp h1] at hge
        linarith
    have hc1_eq : G.coeff 1 = 1 := le_antisymm hc1_le hge
    have hrest : ∀ n ≠ 1, G.coeff n = 0 := by
      intro n hn
      by_cases hmem : n ∈ G.support
      · have hle : G.coeff n + G.coeff 1 ≤ ∑ k ∈ G.support, G.coeff k := by
          have h1mem : (1 : ℕ) ∈ G.support := Polynomial.mem_support_iff.mpr (by linarith)
          have hsub : ({n, 1} : Finset ℕ) ⊆ G.support := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> assumption
          have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hG.1 k
          simpa [Finset.sum_pair hn] using this
        linarith [hG.1 n]
      · exact Polynomial.notMem_support_iff.mp hmem
    have hGX : G = Polynomial.X := by
      ext n
      rcases eq_or_ne n 1 with rfl | hn
      · simp [hc1_eq]
      · simp [Polynomial.coeff_X_of_ne_one hn, hrest n hn]
    exact hX hGX
  intro s hs
  have hs_pos : 0 < s := hs.1
  have hs_lt : s < 1 := hs.2
  have hs_pow_le : ∀ n : ℕ, 1 ≤ n → s ^ n ≤ s := fun n hn ↦ by
    calc s ^ n ≤ s ^ 1 := pow_le_pow_of_le_one hs_pos.le hs_lt.le hn
      _ = s := pow_one s
  have hex_ge2 : ∃ n ≥ 2, 0 < G.coeff n := by
    by_contra hno
    push Not at hno
    have hvan : ∀ n ≥ 2, G.coeff n = 0 := fun n hn ↦
      le_antisymm (hno n hn) (hG.1 n)
    have hsum2 : ∑ n ∈ G.support, G.coeff n = G.coeff 0 + G.coeff 1 := by
      have hsub : G.support ⊆ Finset.range 2 := by
        intro k hk
        rw [Finset.mem_range]
        by_contra hk2
        exact Polynomial.mem_support_iff.mp hk (hvan k (by omega))
      rw [Finset.sum_subset hsub (fun k _ hk ↦ Polynomial.notMem_support_iff.mp hk)]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
    linarith [hc0, hc1_lt, hsum_eq]
  obtain ⟨k, hk2, hk_pos⟩ := hex_ge2
  have hsk_lt : s ^ k < s := by
    calc s ^ k ≤ s ^ 2 := pow_le_pow_of_le_one hs_pos.le hs_lt.le hk2
      _ = s * s := sq s
      _ < s * 1 := mul_lt_mul_of_pos_left hs_lt hs_pos
      _ = s := mul_one s
  have hle_sum : G.eval s = ∑ n ∈ G.support, G.coeff n * s ^ n := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hk_mem : k ∈ G.support := Polynomial.mem_support_iff.mpr hk_pos.ne'
  have hlt_sum : ∑ n ∈ G.support, G.coeff n * s ^ n < ∑ n ∈ G.support, G.coeff n * s := by
    refine Finset.sum_lt_sum ?_ ⟨k, hk_mem, mul_lt_mul_of_pos_left hsk_lt hk_pos⟩
    intro n _
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hc0]
    · exact mul_le_mul_of_nonneg_left (hs_pow_le n (Nat.pos_of_ne_zero hn0)) (hG.1 n)
  have hsum_s : ∑ n ∈ G.support, G.coeff n * s = s := by
    rw [← Finset.sum_mul, hsum_eq, one_mul]
  linarith

/-- Lipschitz bound on `Icc (u a) (u b)` for `2 * lam * (G.eval s - s)` around a root `r`. -/
theorem polynomial_lipschitz_around_root {lam : ℝ} (hlam : 0 < lam) {G : Polynomial ℝ}
    {r : ℝ} (hr : G.eval r = r) {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc a b, |2 * lam * (G.eval (u s) - u s)| ≤ C * |u s - r| := by
  intro a b ha _
  have hu_comp : IsCompact (u '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn (hu.mono fun s hs ↦ ha.trans hs.1)
  have hR_bdd : BddAbove (u '' Icc a b) := hu_comp.bddAbove
  have hR_bdd_low : BddBelow (u '' Icc a b) := hu_comp.bddBelow
  let m := min r (sInf (u '' Icc a b))
  let M := max r (sSup (u '' Icc a b))
  let g' : ℝ → ℝ := fun x ↦ G.derivative.eval x - 1
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := m) (b := M)).exists_bound_of_continuousOn
    ((Polynomial.continuous G.derivative).sub continuous_const).continuousOn
  let L : ℝ := max K 0
  have hL : 0 ≤ L := le_max_right K 0
  refine ⟨2 * lam * L, mul_nonneg (by positivity) hL, fun s hs ↦ ?_⟩
  have hus_mem : u s ∈ Icc m M := by
    have hinf : sInf (u '' Icc a b) ≤ u s := csInf_le hR_bdd_low ⟨s, hs, rfl⟩
    have hsup : u s ≤ sSup (u '' Icc a b) := le_csSup hR_bdd ⟨s, hs, rfl⟩
    exact ⟨(min_le_right _ _).trans hinf, hsup.trans (le_max_right _ _)⟩
  have hr_mem : r ∈ Icc m M := ⟨min_le_left _ _, le_max_left _ _⟩
  let g : ℝ → ℝ := fun x ↦ G.eval x - x
  have hdiff : ∀ x ∈ Icc m M, DifferentiableAt ℝ g x := fun x _ ↦
    (G.differentiableAt).sub differentiableAt_id
  have hbound : ∀ x ∈ Icc m M, ‖deriv g x‖ ≤ L := fun x hx ↦ by
    have hd : deriv g x = g' x := ((G.hasDerivAt x).sub (hasDerivAt_id x)).deriv
    rw [hd, Real.norm_eq_abs]
    exact (hK x hx).trans (le_max_left K 0)
  have hlip := (convex_Icc m M).norm_image_sub_le_of_norm_deriv_le hdiff hbound hr_mem hus_mem
  have hgr0 : g r = 0 := sub_eq_zero.mpr hr
  rw [hgr0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hlip
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * lam)]
  have hmul := mul_le_mul_of_nonneg_left hlip (by positivity : 0 ≤ 2 * lam)
  linarith [mul_assoc (2 * lam) L |u s - r|]

end IsProbabilisticGenPoly

end ProbabilisticGenPoly

/-! ### 5. Potential Monotonicity and Zero-Extinction Uniqueness -/

section MasterPolynomialTheorems

/-- Strict monotonicity of the Newtonian potential `mckppPotential lam (fun s ↦ G.eval s - s)`
on `[0, q]` when `0 < q` is the least fixed point of `G` in `[0, 1]`. -/
theorem mckppPotential_eval_sub_strictMonoOn_Icc {lam q : ℝ} (hlam : 0 < lam)
    {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G)
    (hq : IsLeast {s ∈ Icc 0 1 | G.eval s = s} q) (hq_pos : 0 < q) :
    StrictMonoOn (mckppPotential lam (fun s ↦ G.eval s - s)) (Icc 0 q) := by
  have hpos := (IsProbabilisticGenPoly.eval_sub_pos_and_strictAntiOn hG hq hq_pos).1
  have hg_cont : Continuous (fun s ↦ G.eval s - s) := (Polynomial.continuous G).sub continuous_id
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 q) ?_ ?_
  · refine (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_mckppPotential lam hg_cont s).continuousAt).continuousOn
  · rw [interior_Icc]
    intro s hs
    rw [(hasDerivAt_mckppPotential lam hg_cont s).deriv]
    exact mul_pos (by positivity) (hpos s ⟨hs.1.le, hs.2⟩)

/-- Nonpositivity of `mckppPotential lam (fun r ↦ G.eval r - r)` on `[0, 1]` when `q = 0`
(`G.eval 0 = 0`) and `G ≠ Polynomial.X`. -/
theorem mckppPotential_eval_sub_nonpos_Icc_of_q_zero {lam : ℝ} (hlam : 0 < lam)
    {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G) (h0 : G.eval 0 = 0)
    (hX : G ≠ Polynomial.X) :
    ∀ s ∈ Icc (0 : ℝ) 1, mckppPotential lam (fun r ↦ G.eval r - r) s ≤ 0 := by
  have hneg := IsProbabilisticGenPoly.eval_sub_neg_Ioo_of_q_zero hG h0 hX
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [mckppPotential_zero]
  · have hint_le : (∫ r in (0 : ℝ)..s, (G.eval r - r)) ≤ 0 := by
      rw [intervalIntegral.integral_of_le hs_pos.le]
      refine MeasureTheory.setIntegral_nonpos measurableSet_Ioc fun r hr ↦ ?_
      rcases eq_or_lt_of_le (hr.2.trans hs.2) with rfl | hr_lt
      · rw [hG.2, sub_self]
      · exact (hneg r ⟨hr.1, hr_lt⟩).le
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hint_le

/-- When `G.eval 0 = 0` (`q = 0`), every `[0, 1]`-valued half-line stationary solution vanishing
at `0` vanishes identically on `[0, ∞)`. -/
theorem eqOn_zero_of_q_zero {lam : ℝ} (hlam : 0 < lam) {G : Polynomial ℝ}
    (hG : IsProbabilisticGenPoly G) (h0 : G.eval 0 = 0) {u : ℝ → ℝ}
    (hu : IsHalfLineStationarySol lam (fun s ↦ G.eval s) u)
    (hu0 : u 0 = 0) (hu_mem : ∀ x ∈ Ici (0 : ℝ), u x ∈ Icc 0 1) :
    EqOn u 0 (Ici 0) := by
  by_cases hX : G = Polynomial.X
  · subst hX
    have hu_deriv : ∀ x ∈ Ioi (0 : ℝ), deriv (deriv u) x = 0 := fun x hx ↦ by
      rw [deriv_deriv_eq_of_isHalfLineStationarySol hu hx]
      simp
    have hcd1 : ContinuousOn (derivWithin u (Ici 0)) (Ici 0) :=
      continuousOn_derivWithin_of_contDiffOn_two_Ici hu.1
    have hconst_d : ∀ x ∈ Ici (0 : ℝ), derivWithin u (Ici 0) x = derivWithin u (Ici 0) 0 := by
      intro x hx
      rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
      · rfl
      · have hcd_x : ContinuousOn (derivWithin u (Ici 0)) (Icc 0 x) :=
          hcd1.mono Icc_subset_Ici_self
        have hd_x : DifferentiableOn ℝ (derivWithin u (Ici 0)) (Ioo 0 x) := fun y hy ↦ by
          have hnhds : derivWithin u (Ici 0) =ᶠ[𝓝 y] deriv u := by
            filter_upwards [Ioi_mem_nhds hy.1] with z hz
            exact derivWithin_Ici_eq_deriv hz
          exact ((hasDerivAt_of_contDiffOn_two_Ici hu.1 hy.1).2.congr_of_eventuallyEq
            hnhds).differentiableAt.differentiableWithinAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (derivWithin u (Ici 0)) hx_pos hcd_x hd_x
        have hnhds : derivWithin u (Ici 0) =ᶠ[𝓝 ξ] deriv u := by
          filter_upwards [Ioi_mem_nhds hξ.1] with z hz
          exact derivWithin_Ici_eq_deriv hz
        have h0_ξ : deriv (derivWithin u (Ici 0)) ξ = 0 := by
          rw [hnhds.deriv_eq]
          exact hu_deriv ξ hξ.1
        rw [h0_ξ] at hslope
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right
          (sub_pos.mpr hx_pos).ne')
    let c := derivWithin u (Ici 0) 0
    have hu_lin : ∀ x ∈ Ici (0 : ℝ), u x = c * x := by
      intro x hx
      rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
      · simp [hu0]
      · have hcd_x : ContinuousOn u (Icc 0 x) :=
          (continuousOn_of_contDiffOn_two_Ici hu.1).mono Icc_subset_Ici_self
        have hd_x : DifferentiableOn ℝ u (Ioo 0 x) := fun y hy ↦
          (hasDerivAt_of_contDiffOn_two_Ici hu.1 hy.1).1.differentiableAt.differentiableWithinAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u hx_pos hcd_x hd_x
        have hd_ξ : deriv u ξ = c := by
          rw [← derivWithin_Ici_eq_deriv hξ.1]
          exact hconst_d ξ hξ.1.le
        rw [hd_ξ, eq_div_iff (sub_pos.mpr hx_pos).ne'] at hslope
        linarith [hu0]
    have hc0 : c = 0 := by
      by_contra hc_ne
      rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
      · have h := (hu_mem 1 (by norm_num)).1
        rw [hu_lin 1 (by norm_num)] at h
        linarith
      · let x := 2 / c
        have hx_pos : 0 < x := div_pos zero_lt_two hc_pos
        have h := (hu_mem x hx_pos.le).2
        rw [hu_lin x hx_pos.le] at h
        have hmul : c * (2 / c) = 2 := by field_simp [hc_pos.ne']
        linarith
    intro x hx
    rw [hu_lin x hx, hc0, zero_mul]
    rfl
  · obtain ⟨E₀, hE0, _, hEx⟩ := energy_const_of_isHalfLineStationarySol (Polynomial.continuous G) hu
    rw [hu0, mckppPotential_zero, add_zero] at hE0
    have hE0_nonneg : 0 ≤ E₀ := by rw [← hE0]; positivity
    rcases eq_or_lt_of_le hE0_nonneg with hE_zero | hE_pos
    · have hder0 : derivWithin u (Ici 0) 0 = 0 := by
        have hsq : (derivWithin u (Ici 0) 0) ^ 2 = 0 := by linarith [hE0, hE_zero]
        exact sq_eq_zero_iff.mp hsq
      have hconst := eq_const_of_val_eq_and_deriv_eq_zero hu 0
        (IsProbabilisticGenPoly.polynomial_lipschitz_around_root hlam h0
          (continuousOn_of_contDiffOn_two_Ici hu.1))
        le_rfl hu0 hder0
      intro x hx
      exact hconst x hx
    · exfalso
      let δ := Real.sqrt (2 * E₀)
      have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
      have hsq_ge : ∀ x ∈ Ioi (0 : ℝ), δ ^ 2 ≤ (deriv u x) ^ 2 := by
        intro x hx
        have hV := mckppPotential_eval_sub_nonpos_Icc_of_q_zero hlam hG h0 hX (u x) (hu_mem x hx.le)
        have hEx_x := hEx x hx
        rw [Real.sq_sqrt (by positivity)]
        linarith
      have hne0 : ∀ x ∈ Ioi (0 : ℝ), deriv u x ≠ 0 := fun x hx h0_eq ↦ by
        have := hsq_ge x hx
        rw [h0_eq, zero_pow two_ne_zero] at this
        nlinarith [sq_pos_of_pos hδ]
      have hd_cont : ContinuousOn (deriv u) (Ioi 0) :=
        (continuousOn_derivWithin_of_contDiffOn_two_Ici hu.1).mono Ioi_subset_Ici_self |>.congr
          fun x hx ↦ (derivWithin_Ici_eq_deriv hx).symm
      have hsign : (∀ x ∈ Ioi (0 : ℝ), δ ≤ deriv u x) ∨
          (∀ x ∈ Ioi (0 : ℝ), deriv u x ≤ -δ) := by
        rcases lt_or_gt_of_ne (hne0 1 zero_lt_one) with h1_neg | h1_pos
        · right
          intro x hx
          have hneg : deriv u x < 0 := by
            by_contra hx_ge
            push Not at hx_ge
            have hx_pos : 0 < deriv u x := lt_of_le_of_ne hx_ge (hne0 x hx).symm
            have hconn : IsPreconnected (Icc (min 1 x) (max 1 x)) := isPreconnected_Icc
            have hsub : Icc (min 1 x) (max 1 x) ⊆ Ioi (0 : ℝ) := fun y hy ↦
              (lt_min zero_lt_one hx).trans_le hy.1
            have h0_mem : (0 : ℝ) ∈ Icc (deriv u (min 1 x)) (deriv u (max 1 x)) ∨
                (0 : ℝ) ∈ Icc (deriv u (max 1 x)) (deriv u (min 1 x)) := by
              rcases le_total 1 x with h1x | hx1
              · left; simp only [min_eq_left h1x, max_eq_right h1x]; exact ⟨h1_neg.le, hx_pos.le⟩
              · right; simp only [min_eq_right hx1, max_eq_left hx1]; exact ⟨h1_neg.le, hx_pos.le⟩
            obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Icc (min 1 x) (max 1 x), deriv u z = 0 := by
              rcases h0_mem with h | h
              · exact hconn.intermediate_value (left_mem_Icc.mpr min_le_max)
                  (right_mem_Icc.mpr min_le_max) (hd_cont.mono hsub) h
              · exact hconn.intermediate_value (right_mem_Icc.mpr min_le_max)
                  (left_mem_Icc.mpr min_le_max) (hd_cont.mono hsub) h
            exact hne0 z (hsub hz) hz0
          have hsq := hsq_ge x hx
          nlinarith
        · left
          intro x hx
          have hpos : 0 < deriv u x := by
            by_contra hx_le
            push Not at hx_le
            have hx_neg : deriv u x < 0 := lt_of_le_of_ne hx_le (hne0 x hx)
            have hconn : IsPreconnected (Icc (min 1 x) (max 1 x)) := isPreconnected_Icc
            have hsub : Icc (min 1 x) (max 1 x) ⊆ Ioi (0 : ℝ) := fun y hy ↦
              (lt_min zero_lt_one hx).trans_le hy.1
            have h0_mem : (0 : ℝ) ∈ Icc (deriv u (min 1 x)) (deriv u (max 1 x)) ∨
                (0 : ℝ) ∈ Icc (deriv u (max 1 x)) (deriv u (min 1 x)) := by
              rcases le_total 1 x with h1x | hx1
              · right; simp only [min_eq_left h1x, max_eq_right h1x]; exact ⟨hx_neg.le, h1_pos.le⟩
              · left; simp only [min_eq_right hx1, max_eq_left hx1]; exact ⟨hx_neg.le, h1_pos.le⟩
            obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Icc (min 1 x) (max 1 x), deriv u z = 0 := by
              rcases h0_mem with h | h
              · exact hconn.intermediate_value (left_mem_Icc.mpr min_le_max)
                  (right_mem_Icc.mpr min_le_max) (hd_cont.mono hsub) h
              · exact hconn.intermediate_value (right_mem_Icc.mpr min_le_max)
                  (left_mem_Icc.mpr min_le_max) (hd_cont.mono hsub) h
            exact hne0 z (hsub hz) hz0
          have hsq := hsq_ge x hx
          nlinarith
      let M : ℝ := 2 / δ
      have hM_pos : 0 < M := div_pos zero_lt_two hδ
      have hcM : ContinuousOn u (Icc 0 M) :=
        (continuousOn_of_contDiffOn_two_Ici hu.1).mono Icc_subset_Ici_self
      have hdM : DifferentiableOn ℝ u (Ioo 0 M) := fun y hy ↦
        (hasDerivAt_of_contDiffOn_two_Ici hu.1 hy.1).1.differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u hM_pos hcM hdM
      have huM_mem := hu_mem M hM_pos.le
      rw [hu0, sub_zero, sub_zero] at hslope
      have hmul : deriv u ξ * M = u M := by
        rw [hslope, div_mul_cancel₀ _ hM_pos.ne']
      have hδM : δ * M = 2 := by dsimp [M]; field_simp [hδ.ne']
      rcases hsign with hpos_sign | hneg_sign
      · have hle : 2 ≤ u M := by
          calc (2 : ℝ) = δ * M := hδM.symm
            _ ≤ deriv u ξ * M := mul_le_mul_of_nonneg_right (hpos_sign ξ hξ.1) hM_pos.le
            _ = u M := hmul
        linarith [huM_mem.2]
      · have hle : u M ≤ -2 := by
          calc u M = deriv u ξ * M := hmul.symm
            _ ≤ (-δ) * M := mul_le_mul_of_nonneg_right (hneg_sign ξ hξ.1) hM_pos.le
            _ = -2 := by linarith
        linarith [huM_mem.1]

end MasterPolynomialTheorems

end PaperLib.ProbabilityTheory
