module

public import PaperLib.Analysis.Fourier.AlgebraicDualRigidity.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.Analysis.Contour.Cycle.Circle
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Basic
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Basic

/-!
# Algebraic Complex Plane and Contour Residue Interoperability Bridge

This module bridges the countable discrete subfield `AlgebraicPlane` ($\overline{\mathbb{Q}}
\subset \mathbb{C}$) with meromorphic contour residues and piecewise-$C^1$ closed curves and
cycles. Every result is proved under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.DiscResidueTorusFourInterop.algebraicResidueSubring`: the subring of
  $\mathbb{C}$ formed by the range of `AlgebraicPlane.toComplex`.
* `PaperLib.Analysis.DiscResidueTorusFourInterop.IsAlgebraicResidueAt`: predicate asserting that
  `TauCeti.Contour.residue f z₀` lies in `algebraicResidueSubring`.
* `PaperLib.Analysis.DiscResidueTorusFourInterop.algebraicAffineCurve`: affine action
  $z \mapsto a z + c$ ($a, c \in \overline{\mathbb{Q}}$) on piecewise-$C^1$ closed curves.
* `PaperLib.Analysis.DiscResidueTorusFourInterop.algebraicTranslateCurve`: translation action
  $z \mapsto c + z$ ($c \in \overline{\mathbb{Q}}$) on piecewise-$C^1$ closed curves.

## Main results

* `PaperLib.Analysis.DiscResidueTorusFourInterop.IsAlgebraicResidueAt.add`, `.sub`, `.neg`,
  `.const_alg_mul`, `.sum`, `.mul_analytic_left`, `.simplePole_mul_shifted`: closure of algebraic
  residues under subring operations and shifted products of simple poles.
* `PaperLib.Analysis.DiscResidueTorusFourInterop.algebraicPlane_simplePole_residue_eval`,
  `algebraicPlane_simplePole_sum_residue_eval`,
  `algebraicPlane_ratFunc_simplePole_residue_eval`,
  `algebraicPlane_simplePole_residues_eq_subring`: exact residue formulas for algebraic simple
  poles and algebraic rational functions, identifying the set of simple-pole residues with
  `algebraicResidueSubring`.
* `PaperLib.Analysis.DiscResidueTorusFourInterop.piecewiseC1ClosedCurve_algebraicTranslate_trace`,
  `piecewiseC1ClosedCurve_algebraicAffine_trace`, `integral_algebraicAffineCurve`,
  `integral_algebraicTranslateCurve`, `windingNumber_algebraicTranslateCurve`,
  `windingNumber_algebraicAffineCurve`, `algebraicTranslateCurve_circleCurve`: trace, contour
  integral, and winding-number equivariance for algebraic translations and affine maps.
* `PaperLib.Analysis.DiscResidueTorusFourInterop.circleCycle_algebraicPole_residue_eval`: exact
  evaluation of cycle integrals of algebraic rational functions around algebraic-centered circles.

## References

* Walter Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, ISBN `0-07-100276-6`.
* John B. Conway, *Functions of One Complex Variable I*, Springer-Verlag, 1978,
  DOI: `10.1007/978-1-4612-6313-5`.
* Serge Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, Springer, 2002,
  DOI: `10.1007/978-1-4613-0041-0`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace PaperLib.Analysis.DiscResidueTorusFourInterop

/-! ### 1. Algebraic Residue Subring and Predicate -/

/-- The subring of `ℂ` consisting of all values of the canonical embedding
`AlgebraicPlane.toComplex`. -/
def algebraicResidueSubring : Subring ℂ :=
  AlgebraicPlane.toComplex.range

/-- Definitional characterization of `algebraicResidueSubring`. -/
theorem algebraicResidueSubring_def :
    algebraicResidueSubring = AlgebraicPlane.toComplex.range := by
  rfl

/-- A complex number lies in `algebraicResidueSubring` if and only if it is the coercion of an
element of `AlgebraicPlane`. -/
theorem mem_algebraicResidueSubring_iff {z : ℂ} :
    z ∈ algebraicResidueSubring ↔ ∃ a : AlgebraicPlane, (a : ℂ) = z := by
  rfl

/-- Every element of `AlgebraicPlane` coerces into `algebraicResidueSubring`. -/
theorem coe_mem_algebraicResidueSubring (a : AlgebraicPlane) :
    (a : ℂ) ∈ algebraicResidueSubring := by
  exact ⟨a, rfl⟩

/-- A function `f : ℂ → ℂ` has an algebraic residue at `z₀` if `TauCeti.Contour.residue f z₀`
belongs to `algebraicResidueSubring`. -/
def IsAlgebraicResidueAt (f : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  TauCeti.Contour.residue f z₀ ∈ algebraicResidueSubring

/-- Definitional unfolding of `IsAlgebraicResidueAt`. -/
theorem isAlgebraicResidueAt_def (f : ℂ → ℂ) (z₀ : ℂ) :
    IsAlgebraicResidueAt f z₀ ↔ TauCeti.Contour.residue f z₀ ∈ algebraicResidueSubring := by
  rfl

/-- Existential characterization of `IsAlgebraicResidueAt`. -/
theorem isAlgebraicResidueAt_iff {f : ℂ → ℂ} {z₀ : ℂ} :
    IsAlgebraicResidueAt f z₀ ↔ ∃ a : AlgebraicPlane, TauCeti.Contour.residue f z₀ = (a : ℂ) := by
  rw [isAlgebraicResidueAt_def, mem_algebraicResidueSubring_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩

/-- Any function analytic at `z₀` has zero (hence algebraic) residue at `z₀`. -/
theorem isAlgebraicResidueAt_of_analyticAt {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) :
    IsAlgebraicResidueAt f z₀ := by
  rw [isAlgebraicResidueAt_def, TauCeti.Contour.residue_eq_zero_of_analyticAt hf]
  exact algebraicResidueSubring.zero_mem

/-- The zero function has an algebraic residue at every point. -/
@[simp]
theorem isAlgebraicResidueAt_zero (z₀ : ℂ) : IsAlgebraicResidueAt (0 : ℂ → ℂ) z₀ :=
  isAlgebraicResidueAt_of_analyticAt analyticAt_const

/-- Any function that is not meromorphic at `z₀` has zero (hence algebraic) residue at `z₀`. -/
theorem isAlgebraicResidueAt_of_not_meromorphicAt {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : ¬ MeromorphicAt f z₀) : IsAlgebraicResidueAt f z₀ := by
  rw [isAlgebraicResidueAt_def, TauCeti.Contour.residue_of_not_meromorphicAt hf]
  exact algebraicResidueSubring.zero_mem

/-- Having an algebraic residue at `z₀` depends only on the germ of the function on `𝓝[≠] z₀`. -/
theorem isAlgebraicResidueAt_congr_nhdsNE {f g : ℂ → ℂ} {z₀ : ℂ}
    (hfg : f =ᶠ[𝓝[≠] z₀] g) :
    IsAlgebraicResidueAt f z₀ ↔ IsAlgebraicResidueAt g z₀ := by
  rw [isAlgebraicResidueAt_def, isAlgebraicResidueAt_def,
    TauCeti.Contour.residue_congr_nhdsNE hfg]

/-- Algebraic residues of meromorphic germs are closed under addition. -/
theorem IsAlgebraicResidueAt.add {f g : ℂ → ℂ} {z₀ : ℂ}
    (hf : MeromorphicAt f z₀) (hg : MeromorphicAt g z₀)
    (haf : IsAlgebraicResidueAt f z₀) (hag : IsAlgebraicResidueAt g z₀) :
    IsAlgebraicResidueAt (f + g) z₀ := by
  rw [isAlgebraicResidueAt_def, TauCeti.Contour.residue_add hf hg]
  exact algebraicResidueSubring.add_mem haf hag

/-- Algebraic residues of meromorphic germs are closed under subtraction. -/
theorem IsAlgebraicResidueAt.sub {f g : ℂ → ℂ} {z₀ : ℂ}
    (hf : MeromorphicAt f z₀) (hg : MeromorphicAt g z₀)
    (haf : IsAlgebraicResidueAt f z₀) (hag : IsAlgebraicResidueAt g z₀) :
    IsAlgebraicResidueAt (f - g) z₀ := by
  rw [isAlgebraicResidueAt_def, TauCeti.Contour.residue_sub hf hg]
  exact algebraicResidueSubring.sub_mem haf hag

/-- Algebraic residues are closed under negation. -/
theorem IsAlgebraicResidueAt.neg {f : ℂ → ℂ} {z₀ : ℂ} (haf : IsAlgebraicResidueAt f z₀) :
    IsAlgebraicResidueAt (-f) z₀ := by
  have hneg : TauCeti.Contour.residue (-f) z₀ = -TauCeti.Contour.residue f z₀ := by
    have hfn : (-f) = fun z ↦ (-1 : ℂ) * f z := by ext z; simp
    rw [hfn, TauCeti.Contour.residue_const_mul]
    ring
  rw [isAlgebraicResidueAt_def, hneg]
  exact algebraicResidueSubring.neg_mem haf

/-- Algebraic residues are closed under multiplication by constants from `AlgebraicPlane`. -/
theorem IsAlgebraicResidueAt.const_alg_mul (c : AlgebraicPlane) {f : ℂ → ℂ} {z₀ : ℂ}
    (haf : IsAlgebraicResidueAt f z₀) :
    IsAlgebraicResidueAt (fun z ↦ (c : ℂ) * f z) z₀ := by
  rw [isAlgebraicResidueAt_def, TauCeti.Contour.residue_const_mul]
  exact algebraicResidueSubring.mul_mem (coe_mem_algebraicResidueSubring c) haf

/-- Algebraic residues of meromorphic germs are closed under finite sums. -/
theorem IsAlgebraicResidueAt.sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z₀ : ℂ}
    (hf : ∀ i ∈ s, MeromorphicAt (f i) z₀) (ha : ∀ i ∈ s, IsAlgebraicResidueAt (f i) z₀) :
    IsAlgebraicResidueAt (∑ i ∈ s, f i) z₀ := by
  rw [isAlgebraicResidueAt_def, TauCeti.Contour.residue_sum s hf]
  exact algebraicResidueSubring.sum_mem ha

/-- Multiplying a meromorphic function of order at least `-1` on the left by a function analytic at
`z₀` scales its residue by `g z₀`. -/
theorem residue_mul_analytic_left {f g : ℂ → ℂ} {z₀ : ℂ}
    (hf : MeromorphicAt f z₀) (hord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀)
    (hg : AnalyticAt ℂ g z₀) :
    TauCeti.Contour.residue (fun z ↦ g z * f z) z₀ = g z₀ * TauCeti.Contour.residue f z₀ := by
  have hfg : MeromorphicAt (fun z ↦ g z * f z) z₀ := hg.meromorphicAt.mul hf
  have hlim_f : Tendsto (fun z ↦ (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 (TauCeti.Contour.residue f z₀)) :=
    TauCeti.Contour.tendsto_sub_mul_nhds_residue hf hord
  have hlim_g : Tendsto g (𝓝[≠] z₀) (𝓝 (g z₀)) :=
    hg.continuousAt.continuousWithinAt
  have hlim : Tendsto (fun z ↦ (z - z₀) * (g z * f z)) (𝓝[≠] z₀)
      (𝓝 (g z₀ * TauCeti.Contour.residue f z₀)) := by
    refine (hlim_g.mul hlim_f).congr (fun z ↦ ?_)
    ring
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul hfg hlim

/-- Left multiplication by an analytic germ with algebraic value at `z₀` preserves algebraic
residues for meromorphic germs with at most a simple pole. -/
theorem IsAlgebraicResidueAt.mul_analytic_left {f g : ℂ → ℂ} {z₀ : ℂ}
    (hf : MeromorphicAt f z₀) (hord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀)
    (hg : AnalyticAt ℂ g z₀) (hgz : g z₀ ∈ algebraicResidueSubring)
    (haf : IsAlgebraicResidueAt f z₀) :
    IsAlgebraicResidueAt (fun z ↦ g z * f z) z₀ := by
  rw [isAlgebraicResidueAt_def, residue_mul_analytic_left hf hord hg]
  exact algebraicResidueSubring.mul_mem hgz haf

/-- For two meromorphic functions with at most simple poles at `z₀`, the residue of the shifted
product `z ↦ (z - z₀) * f z * g z` equals the product of their residues. -/
theorem residue_simplePole_mul_shifted {f g : ℂ → ℂ} {z₀ : ℂ}
    (hf : MeromorphicAt f z₀) (hordf : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀)
    (hg : MeromorphicAt g z₀) (hordg : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g z₀) :
    TauCeti.Contour.residue (fun z ↦ (z - z₀) * f z * g z) z₀ =
      TauCeti.Contour.residue f z₀ * TauCeti.Contour.residue g z₀ := by
  have hsub : AnalyticAt ℂ (fun z ↦ z - z₀) z₀ := analyticAt_id.sub analyticAt_const
  have hmero : MeromorphicAt (fun z ↦ (z - z₀) * f z * g z) z₀ :=
    (hsub.meromorphicAt.mul hf).mul hg
  have hlim_f := TauCeti.Contour.tendsto_sub_mul_nhds_residue hf hordf
  have hlim_g := TauCeti.Contour.tendsto_sub_mul_nhds_residue hg hordg
  have hlim : Tendsto (fun z ↦ (z - z₀) * ((z - z₀) * f z * g z)) (𝓝[≠] z₀)
      (𝓝 (TauCeti.Contour.residue f z₀ * TauCeti.Contour.residue g z₀)) := by
    refine (hlim_f.mul hlim_g).congr (fun z ↦ ?_)
    ring
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero hlim

/-- Algebraic residues are closed under shifted products of meromorphic germs with at most simple
poles. -/
theorem IsAlgebraicResidueAt.simplePole_mul_shifted {f g : ℂ → ℂ} {z₀ : ℂ}
    (hf : MeromorphicAt f z₀) (hordf : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀)
    (hg : MeromorphicAt g z₀) (hordg : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g z₀)
    (haf : IsAlgebraicResidueAt f z₀) (hag : IsAlgebraicResidueAt g z₀) :
    IsAlgebraicResidueAt (fun z ↦ (z - z₀) * f z * g z) z₀ := by
  rw [isAlgebraicResidueAt_def, residue_simplePole_mul_shifted hf hordf hg hordg]
  exact algebraicResidueSubring.mul_mem haf hag

/-! ### 2. Simple Poles and Algebraic Rational Functions -/

private theorem meromorphicAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i ∈ s, MeromorphicAt (f i) z₀) :
    MeromorphicAt (∑ i ∈ s, f i) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (analyticAt_const (𝕜 := ℂ) (v := (0 : ℂ))).meromorphicAt
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem polynomial_analyticAt (p : Polynomial ℂ) (z₀ : ℂ) :
    AnalyticAt ℂ (fun z ↦ p.eval z) z₀ :=
  p.differentiable.differentiableOn.analyticAt Filter.univ_mem

/-- Exact residue evaluation for a simple pole at an algebraic point with algebraic principal part
coefficient and an analytic remainder. -/
theorem algebraicPlane_simplePole_residue_eval (c z₀ : AlgebraicPlane) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g (z₀ : ℂ)) :
    TauCeti.Contour.residue (fun z ↦ (c : ℂ) * (z - (z₀ : ℂ))⁻¹ + g z) (z₀ : ℂ) = (c : ℂ) := by
  have hpole : MeromorphicAt (fun z ↦ (c : ℂ) * (z - (z₀ : ℂ))⁻¹) (z₀ : ℂ) :=
    (analyticAt_const.meromorphicAt).mul (TauCeti.Contour.meromorphicAt_sub_inv (z₀ : ℂ))
  have hadd : (fun z ↦ (c : ℂ) * (z - (z₀ : ℂ))⁻¹ + g z) =
      (fun z ↦ (c : ℂ) * (z - (z₀ : ℂ))⁻¹) + g := rfl
  rw [hadd, TauCeti.Contour.residue_add hpole hg.meromorphicAt,
    TauCeti.Contour.residue_const_mul_sub_inv,
    TauCeti.Contour.residue_eq_zero_of_analyticAt hg, add_zero]

/-- Residue evaluation at a designated pole `z₀ ∈ s` for a finite partial-fraction sum over
distinct algebraic poles `s : Finset AlgebraicPlane` plus an analytic remainder. -/
theorem algebraicPlane_simplePole_sum_residue_eval (s : Finset AlgebraicPlane)
    (c : AlgebraicPlane → AlgebraicPlane) {z₀ : AlgebraicPlane} (hz₀ : z₀ ∈ s) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g (z₀ : ℂ)) :
    TauCeti.Contour.residue
        (fun z ↦ (∑ a ∈ s, (c a : ℂ) * (z - (a : ℂ))⁻¹) + g z) (z₀ : ℂ) =
      (c z₀ : ℂ) := by
  have hterm_mero : ∀ a ∈ s, MeromorphicAt (fun z ↦ (c a : ℂ) * (z - (a : ℂ))⁻¹) (z₀ : ℂ) := by
    intro a _
    by_cases ha : a = z₀
    · subst ha
      exact (analyticAt_const.meromorphicAt).mul (TauCeti.Contour.meromorphicAt_sub_inv (a : ℂ))
    · have hne : (z₀ : ℂ) ≠ (a : ℂ) := fun h ↦ ha (AlgebraicPlane.coe_injective h).symm
      exact (TauCeti.Contour.analyticAt_const_mul_sub_inv (Or.inr hne)).meromorphicAt
  have hsum_fn : (fun z ↦ ∑ a ∈ s, (c a : ℂ) * (z - (a : ℂ))⁻¹) =
      ∑ a ∈ s, (fun z ↦ (c a : ℂ) * (z - (a : ℂ))⁻¹) := by
    ext z
    simp
  have hsum_mero : MeromorphicAt (fun z ↦ ∑ a ∈ s, (c a : ℂ) * (z - (a : ℂ))⁻¹) (z₀ : ℂ) := by
    rw [hsum_fn]
    exact meromorphicAt_finset_sum s _ (z₀ : ℂ) hterm_mero
  have hadd : (fun z ↦ (∑ a ∈ s, (c a : ℂ) * (z - (a : ℂ))⁻¹) + g z) =
      (fun z ↦ ∑ a ∈ s, (c a : ℂ) * (z - (a : ℂ))⁻¹) + g := rfl
  rw [hadd, TauCeti.Contour.residue_add hsum_mero hg.meromorphicAt,
    TauCeti.Contour.residue_eq_zero_of_analyticAt hg, add_zero, hsum_fn,
    TauCeti.Contour.residue_sum s hterm_mero, Finset.sum_eq_single z₀]
  · exact TauCeti.Contour.residue_const_mul_sub_inv (c z₀ : ℂ) (z₀ : ℂ)
  · intro a _ ha
    have hne : (z₀ : ℂ) ≠ (a : ℂ) := fun h ↦ ha (AlgebraicPlane.coe_injective h).symm
    exact TauCeti.Contour.residue_eq_zero_of_analyticAt
      (TauCeti.Contour.analyticAt_const_mul_sub_inv (Or.inr hne))
  · intro hnot
    exact absurd hz₀ hnot

/-- Exact residue of an algebraic rational function `p / q` at a simple algebraic zero `z₀` of `q`,
showing the residue equals the algebraic quotient `(p(z₀) / q'(z₀) : ℂ)`. -/
theorem algebraicPlane_ratFunc_simplePole_residue_eval
    (p q : Polynomial AlgebraicPlane) (z₀ : AlgebraicPlane)
    (hq0 : q.eval z₀ = 0) (hq' : q.derivative.eval z₀ ≠ 0) :
    TauCeti.Contour.residue
        (fun z ↦ (p.map AlgebraicPlane.toComplex).eval z /
          (q.map AlgebraicPlane.toComplex).eval z) (z₀ : ℂ) =
      ((p.eval z₀ / q.derivative.eval z₀ : AlgebraicPlane) : ℂ) := by
  have hp : AnalyticAt ℂ (fun z ↦ (p.map AlgebraicPlane.toComplex).eval z) (z₀ : ℂ) :=
    polynomial_analyticAt (p.map AlgebraicPlane.toComplex) (z₀ : ℂ)
  have hq : AnalyticAt ℂ (fun z ↦ (q.map AlgebraicPlane.toComplex).eval z) (z₀ : ℂ) :=
    polynomial_analyticAt (q.map AlgebraicPlane.toComplex) (z₀ : ℂ)
  have hq_eval : (q.map AlgebraicPlane.toComplex).eval (z₀ : ℂ) = 0 := by
    rw [← AlgebraicPlane.toComplex_apply, Polynomial.eval_map_apply, hq0, map_zero]
  have hq_deriv : deriv (fun z ↦ (q.map AlgebraicPlane.toComplex).eval z) (z₀ : ℂ) =
      ((q.derivative.eval z₀ : AlgebraicPlane) : ℂ) := by
    rw [((q.map AlgebraicPlane.toComplex).hasDerivAt (z₀ : ℂ)).deriv, Polynomial.derivative_map,
      ← AlgebraicPlane.toComplex_apply, Polynomial.eval_map_apply, AlgebraicPlane.toComplex_apply]
  have hq_deriv_ne : deriv (fun z ↦ (q.map AlgebraicPlane.toComplex).eval z) (z₀ : ℂ) ≠ 0 := by
    rw [hq_deriv]
    intro hzero
    exact hq' (AlgebraicPlane.coe_injective (by simpa using hzero))
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hp hq hq_eval hq_deriv_ne, hq_deriv,
    ← AlgebraicPlane.toComplex_apply, Polynomial.eval_map_apply, AlgebraicPlane.toComplex_apply,
    AlgebraicPlane.coe_div]

/-- Every simple-pole residue of an algebraic rational function lies in `algebraicResidueSubring`.
-/
theorem algebraicPlane_ratFunc_isAlgebraicResidueAt
    (p q : Polynomial AlgebraicPlane) (z₀ : AlgebraicPlane)
    (hq0 : q.eval z₀ = 0) (hq' : q.derivative.eval z₀ ≠ 0) :
    IsAlgebraicResidueAt
      (fun z ↦ (p.map AlgebraicPlane.toComplex).eval z /
        (q.map AlgebraicPlane.toComplex).eval z) (z₀ : ℂ) := by
  rw [isAlgebraicResidueAt_def, algebraicPlane_ratFunc_simplePole_residue_eval p q z₀ hq0 hq']
  exact coe_mem_algebraicResidueSubring _

/-- The set of all simple-pole residues of algebraic rational functions over `AlgebraicPlane` is
precisely the underlying set of `algebraicResidueSubring`. -/
theorem algebraicPlane_simplePole_residues_eq_subring :
    { r : ℂ | ∃ (p q : Polynomial AlgebraicPlane) (z₀ : AlgebraicPlane),
        q.eval z₀ = 0 ∧ q.derivative.eval z₀ ≠ 0 ∧
        TauCeti.Contour.residue
          (fun z ↦ (p.map AlgebraicPlane.toComplex).eval z /
            (q.map AlgebraicPlane.toComplex).eval z) (z₀ : ℂ) = r } =
      (algebraicResidueSubring : Set ℂ) := by
  ext r
  constructor
  · rintro ⟨p, q, z₀, hq0, hq', rfl⟩
    exact algebraicPlane_ratFunc_isAlgebraicResidueAt p q z₀ hq0 hq'
  · intro hr
    obtain ⟨a, rfl⟩ := mem_algebraicResidueSubring_iff.mp hr
    refine ⟨Polynomial.C a, Polynomial.X, 0, by simp, by simp, ?_⟩
    rw [algebraicPlane_ratFunc_simplePole_residue_eval]
    · simp
    · simp
    · simp

/-! ### 3. Algebraic Affine and Translation Action on Piecewise-`C¹` Closed Curves -/

private theorem isPiecewiseC1On_algebraicAffine (a c : AlgebraicPlane)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    TauCeti.IsPiecewiseC1On (fun t ↦ (a : ℂ) * γ t + (c : ℂ)) γ.a γ.b := by
  have hmul : TauCeti.IsPiecewiseC1On (fun t ↦ (a : ℂ) * γ t) γ.a γ.b := by
    simpa [smul_eq_mul] using γ.isPiecewiseC1On.const_smul (a : ℂ)
  have hconst : TauCeti.IsPiecewiseC1On (fun _ : ℝ ↦ (c : ℂ)) γ.a γ.b :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const
  exact hmul.add hconst

private theorem isPiecewiseC1On_algebraicTranslate (c : AlgebraicPlane)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    TauCeti.IsPiecewiseC1On (fun t ↦ (c : ℂ) + γ t) γ.a γ.b := by
  have hconst : TauCeti.IsPiecewiseC1On (fun _ : ℝ ↦ (c : ℂ)) γ.a γ.b :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const
  exact hconst.add γ.isPiecewiseC1On

/-- Apply the algebraic affine map `z ↦ (a : ℂ) * z + (c : ℂ)` to a piecewise-`C¹` closed curve. -/
def algebraicAffineCurve (a c : AlgebraicPlane) (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    TauCeti.Contour.PiecewiseC1ClosedCurve :=
  TauCeti.Contour.PiecewiseC1ClosedCurve.of
    (fun t ↦ (a : ℂ) * γ t + (c : ℂ))
    (isPiecewiseC1On_algebraicAffine a c γ)
    (by simp [γ.source_eq_target])

/-- Translate a piecewise-`C¹` closed curve by an element `c : AlgebraicPlane` via
`z ↦ (c : ℂ) + z`. -/
def algebraicTranslateCurve (c : AlgebraicPlane) (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    TauCeti.Contour.PiecewiseC1ClosedCurve :=
  TauCeti.Contour.PiecewiseC1ClosedCurve.of
    (fun t ↦ (c : ℂ) + γ t)
    (isPiecewiseC1On_algebraicTranslate c γ)
    (by simp [γ.source_eq_target])

/-- Initial parameter of `algebraicAffineCurve`. -/
@[simp]
theorem algebraicAffineCurve_a (a c : AlgebraicPlane)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    (algebraicAffineCurve a c γ).a = γ.a :=
  TauCeti.Contour.PiecewiseC1ClosedCurve.of_a _ _ _

/-- Terminal parameter of `algebraicAffineCurve`. -/
@[simp]
theorem algebraicAffineCurve_b (a c : AlgebraicPlane)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    (algebraicAffineCurve a c γ).b = γ.b :=
  TauCeti.Contour.PiecewiseC1ClosedCurve.of_b _ _ _

/-- Pointwise evaluation of `algebraicAffineCurve` on its parameter interval. -/
@[simp]
theorem algebraicAffineCurve_apply (a c : AlgebraicPlane)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) {t : ℝ} (ht : t ∈ Set.uIcc γ.a γ.b) :
    algebraicAffineCurve a c γ t = (a : ℂ) * γ t + (c : ℂ) :=
  TauCeti.Contour.PiecewiseC1ClosedCurve.of_apply _ _ _ ht

private theorem piecewiseC1ClosedCurve_ext {γ₁ γ₂ : TauCeti.Contour.PiecewiseC1ClosedCurve}
    (ha : γ₁.a = γ₂.a) (hb : γ₁.b = γ₂.b)
    (hfun : ∀ t ∈ Set.uIcc γ₁.a γ₁.b, γ₁ t = γ₂ t) : γ₁ = γ₂ := by
  rcases γ₁ with ⟨a₁, b₁, f₁, h₁, hc₁⟩
  rcases γ₂ with ⟨a₂, b₂, f₂, h₂, hc₂⟩
  dsimp at ha hb
  subst ha hb
  congr 1
  funext t
  have ht := hfun t.1 t.2
  simpa [TauCeti.Contour.PiecewiseC1ClosedCurve.coe_apply] using ht

/-- The identity affine map `(1, 0)` fixes every piecewise-`C¹` closed curve. -/
@[simp]
theorem algebraicAffineCurve_one_zero (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    algebraicAffineCurve 1 0 γ = γ := by
  refine piecewiseC1ClosedCurve_ext (by simp) (by simp) fun t ht ↦ ?_
  have ht' : t ∈ Set.uIcc γ.a γ.b := by simpa using ht
  rw [algebraicAffineCurve_apply 1 0 γ ht', AlgebraicPlane.coe_one, AlgebraicPlane.coe_zero,
    one_mul, add_zero]

/-- Composition of two algebraic affine curve transformations corresponds to affine-group
multiplication. -/
theorem algebraicAffineCurve_comp (a₁ c₁ a₂ c₂ : AlgebraicPlane)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    algebraicAffineCurve a₁ c₁ (algebraicAffineCurve a₂ c₂ γ) =
      algebraicAffineCurve (a₁ * a₂) (a₁ * c₂ + c₁) γ := by
  refine piecewiseC1ClosedCurve_ext (by simp) (by simp) fun t ht ↦ ?_
  have ht' : t ∈ Set.uIcc γ.a γ.b := by simpa using ht
  rw [algebraicAffineCurve_apply a₁ c₁ (algebraicAffineCurve a₂ c₂ γ) (by simpa using ht'),
    algebraicAffineCurve_apply a₂ c₂ γ ht',
    algebraicAffineCurve_apply (a₁ * a₂) (a₁ * c₂ + c₁) γ ht']
  push_cast
  ring

/-- Initial parameter of `algebraicTranslateCurve`. -/
@[simp]
theorem algebraicTranslateCurve_a (c : AlgebraicPlane)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    (algebraicTranslateCurve c γ).a = γ.a :=
  TauCeti.Contour.PiecewiseC1ClosedCurve.of_a _ _ _

/-- Terminal parameter of `algebraicTranslateCurve`. -/
@[simp]
theorem algebraicTranslateCurve_b (c : AlgebraicPlane)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    (algebraicTranslateCurve c γ).b = γ.b :=
  TauCeti.Contour.PiecewiseC1ClosedCurve.of_b _ _ _

/-- Pointwise evaluation of `algebraicTranslateCurve` on its parameter interval. -/
@[simp]
theorem algebraicTranslateCurve_apply (c : AlgebraicPlane)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) {t : ℝ} (ht : t ∈ Set.uIcc γ.a γ.b) :
    algebraicTranslateCurve c γ t = (c : ℂ) + γ t :=
  TauCeti.Contour.PiecewiseC1ClosedCurve.of_apply _ _ _ ht

/-- Algebraic translation coincides with the unit-scale algebraic affine transformation. -/
theorem algebraicTranslateCurve_eq_affine (c : AlgebraicPlane)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    algebraicTranslateCurve c γ = algebraicAffineCurve 1 c γ := by
  refine piecewiseC1ClosedCurve_ext (by simp) (by simp) fun t ht ↦ ?_
  have ht' : t ∈ Set.uIcc γ.a γ.b := by simpa using ht
  rw [algebraicTranslateCurve_apply c γ ht', algebraicAffineCurve_apply 1 c γ ht',
    AlgebraicPlane.coe_one, one_mul, add_comm]

/-- Translating a piecewise-`C¹` closed curve by `0` leaves it unchanged. -/
@[simp]
theorem algebraicTranslateCurve_zero (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    algebraicTranslateCurve 0 γ = γ := by
  rw [algebraicTranslateCurve_eq_affine, algebraicAffineCurve_one_zero]

/-- Successive algebraic translations compose additively. -/
theorem algebraicTranslateCurve_add (c₁ c₂ : AlgebraicPlane)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    algebraicTranslateCurve c₁ (algebraicTranslateCurve c₂ γ) =
      algebraicTranslateCurve (c₁ + c₂) γ := by
  rw [algebraicTranslateCurve_eq_affine, algebraicTranslateCurve_eq_affine,
    algebraicAffineCurve_comp, algebraicTranslateCurve_eq_affine, one_mul, one_mul, add_comm]

/-- The trace of a single-generator cycle under algebraic translation is the translated trace. -/
theorem piecewiseC1ClosedCurve_algebraicTranslate_trace (c : AlgebraicPlane)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    TauCeti.Contour.Cycle.trace (FreeAbelianGroup.of (algebraicTranslateCurve c γ)) =
      (fun z : ℂ ↦ (c : ℂ) + z) '' TauCeti.Contour.Cycle.trace (FreeAbelianGroup.of γ) := by
  rw [algebraicTranslateCurve, TauCeti.Contour.Cycle.trace_of_raw,
    TauCeti.Contour.Cycle.trace_of, ← Set.image_comp]
  rfl

/-- The trace of a single-generator cycle under an algebraic affine map is the affine image of the
trace. -/
theorem piecewiseC1ClosedCurve_algebraicAffine_trace (a c : AlgebraicPlane)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    TauCeti.Contour.Cycle.trace (FreeAbelianGroup.of (algebraicAffineCurve a c γ)) =
      (fun z : ℂ ↦ (a : ℂ) * z + (c : ℂ)) ''
        TauCeti.Contour.Cycle.trace (FreeAbelianGroup.of γ) := by
  rw [algebraicAffineCurve, TauCeti.Contour.Cycle.trace_of_raw,
    TauCeti.Contour.Cycle.trace_of, ← Set.image_comp]
  rfl

/-- Membership in the trace of an algebraically translated curve reduces to shifted membership in
the original trace. -/
theorem mem_trace_algebraicTranslateCurve_iff (c : AlgebraicPlane)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) (z : ℂ) :
    z ∈ TauCeti.Contour.Cycle.trace (FreeAbelianGroup.of (algebraicTranslateCurve c γ)) ↔
      z - (c : ℂ) ∈ TauCeti.Contour.Cycle.trace (FreeAbelianGroup.of γ) := by
  rw [piecewiseC1ClosedCurve_algebraicTranslate_trace]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro hz
    exact ⟨z - (c : ℂ), hz, by ring⟩

/-- Containment of an algebraically translated curve in a domain `Ω` is equivalent to containment of
the original curve in the translated preimage of `Ω`. -/
theorem algebraicTranslateCurve_isIn_iff (c : AlgebraicPlane)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) (Ω : Set ℂ) :
    TauCeti.Contour.Cycle.IsIn (FreeAbelianGroup.of (algebraicTranslateCurve c γ)) Ω ↔
      TauCeti.Contour.Cycle.IsIn (FreeAbelianGroup.of γ) ((fun z : ℂ ↦ (c : ℂ) + z) ⁻¹' Ω) := by
  rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.isIn_iff,
    piecewiseC1ClosedCurve_algebraicTranslate_trace, Set.image_subset_iff]

/-! ### 4. Contour Integrals, Winding Numbers, and Algebraic Circle Cycles -/

/-- Integrating any vector-valued function along `algebraicAffineCurve a c γ` pulls back to `γ`
with the algebraic scaling factor `(a : ℂ)`. -/
theorem integral_algebraicAffineCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a c : AlgebraicPlane) (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) (f : ℂ → E) :
    TauCeti.Contour.Cycle.integral f (FreeAbelianGroup.of (algebraicAffineCurve a c γ)) =
      (a : ℂ) • TauCeti.Contour.Cycle.integral (fun z ↦ f ((a : ℂ) * z + (c : ℂ)))
        (FreeAbelianGroup.of γ) := by
  rw [algebraicAffineCurve, TauCeti.Contour.Cycle.integral_of_raw,
    TauCeti.Contour.Cycle.integral_of, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [deriv_add_const, deriv_const_mul_field', mul_smul]

/-- Integrating any vector-valued function along `algebraicTranslateCurve c γ` equals integrating
the translated function along `γ`. -/
theorem integral_algebraicTranslateCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : AlgebraicPlane) (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) (f : ℂ → E) :
    TauCeti.Contour.Cycle.integral f (FreeAbelianGroup.of (algebraicTranslateCurve c γ)) =
      TauCeti.Contour.Cycle.integral (fun z ↦ f ((c : ℂ) + z)) (FreeAbelianGroup.of γ) := by
  rw [algebraicTranslateCurve_eq_affine, integral_algebraicAffineCurve, AlgebraicPlane.coe_one,
    one_smul]
  have hfn : (fun z : ℂ ↦ f ((1 : ℂ) * z + (c : ℂ))) = (fun z : ℂ ↦ f ((c : ℂ) + z)) := by
    ext z
    rw [one_mul, add_comm]
  rw [hfn]

/-- Algebraic translation shifts winding numbers equivariantly at every point `z₀ : ℂ`. -/
theorem windingNumber_algebraicTranslateCurve (c : AlgebraicPlane)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) (z₀ : ℂ) :
    TauCeti.Contour.Cycle.windingNumber z₀ (FreeAbelianGroup.of (algebraicTranslateCurve c γ)) =
      TauCeti.Contour.Cycle.windingNumber (z₀ - (c : ℂ)) (FreeAbelianGroup.of γ) := by
  rw [algebraicTranslateCurve, TauCeti.Contour.Cycle.windingNumber_of_raw,
    TauCeti.Contour.Cycle.windingNumber_of, TauCeti.Contour.windingNumber_eq_cauchyPVAt,
    TauCeti.Contour.windingNumber_eq_cauchyPVAt]
  congr 1
  have htr := TauCeti.Contour.cauchyPVAt_translate (γ := γ) (a := γ.a) (b := γ.b)
    (f := fun z : ℂ ↦ (z - (z₀ - (c : ℂ)))⁻¹) (z₀ := z₀ - (c : ℂ)) (c : ℂ)
  have hcurve : (fun t ↦ (c : ℂ) + γ t) = (fun t ↦ γ t + (c : ℂ)) := by
    ext t
    ring
  have hfun : (fun z : ℂ ↦ (z - (c : ℂ) - (z₀ - (c : ℂ)))⁻¹) = (fun z : ℂ ↦ (z - z₀)⁻¹) := by
    ext z
    ring_nf
  have hpt : z₀ - (c : ℂ) + (c : ℂ) = z₀ := sub_add_cancel z₀ (c : ℂ)
  rw [hfun, hpt] at htr
  rw [hcurve, htr]

/-- Any non-degenerate algebraic affine transformation (`a ≠ 0`) preserves winding numbers under the
corresponding inverse affine pullback of the basepoint. -/
theorem windingNumber_algebraicAffineCurve {a : AlgebraicPlane} (ha : a ≠ 0) (c : AlgebraicPlane)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) (z₀ : ℂ) :
    TauCeti.Contour.Cycle.windingNumber z₀ (FreeAbelianGroup.of (algebraicAffineCurve a c γ)) =
      TauCeti.Contour.Cycle.windingNumber ((a : ℂ)⁻¹ * (z₀ - (c : ℂ)))
        (FreeAbelianGroup.of γ) := by
  have haC : (a : ℂ) ≠ 0 := fun h ↦ ha (AlgebraicPlane.coe_injective (by simpa using h))
  rw [algebraicAffineCurve, TauCeti.Contour.Cycle.windingNumber_of_raw,
    TauCeti.Contour.Cycle.windingNumber_of, TauCeti.Contour.windingNumber_eq_cauchyPVAt,
    TauCeti.Contour.windingNumber_eq_cauchyPVAt]
  congr 1
  have htr := TauCeti.Contour.cauchyPVAt_translate
    (γ := fun t ↦ (a : ℂ) * γ t) (a := γ.a) (b := γ.b)
    (f := fun z : ℂ ↦ (z - (z₀ - (c : ℂ)))⁻¹) (z₀ := z₀ - (c : ℂ)) (c : ℂ)
  have hfun₁ : (fun z : ℂ ↦ (z - (c : ℂ) - (z₀ - (c : ℂ)))⁻¹) = (fun z : ℂ ↦ (z - z₀)⁻¹) := by
    ext z
    ring_nf
  have hpt₁ : z₀ - (c : ℂ) + (c : ℂ) = z₀ := sub_add_cancel z₀ (c : ℂ)
  rw [hfun₁, hpt₁] at htr
  rw [htr]
  have hsc := TauCeti.Contour.cauchyPVAt_const_mul_curve
    (γ := γ) (a := γ.a) (b := γ.b)
    (f := fun z : ℂ ↦ (z - (a : ℂ)⁻¹ * (z₀ - (c : ℂ)))⁻¹)
    (z₀ := (a : ℂ)⁻¹ * (z₀ - (c : ℂ))) haC
  have hfun₂ : (fun z : ℂ ↦ (a : ℂ)⁻¹ * ((a : ℂ)⁻¹ * z - (a : ℂ)⁻¹ * (z₀ - (c : ℂ)))⁻¹) =
      (fun z : ℂ ↦ (z - (z₀ - (c : ℂ)))⁻¹) := by
    ext z
    rw [← mul_sub, mul_inv, inv_inv, mul_left_comm, mul_inv_cancel_left₀ haC]
  have hpt₂ : (a : ℂ) * ((a : ℂ)⁻¹ * (z₀ - (c : ℂ))) = z₀ - (c : ℂ) :=
    mul_inv_cancel_left₀ haC _
  rw [hfun₂, hpt₂] at hsc
  exact hsc

/-- Translating a bundled circle curve by `c : AlgebraicPlane` shifts its center by `(c : ℂ)`. -/
theorem algebraicTranslateCurve_circleCurve (c : AlgebraicPlane) (z₀ : ℂ) (R : ℝ) :
    algebraicTranslateCurve c (TauCeti.Contour.circleCurve z₀ R) =
      TauCeti.Contour.circleCurve ((c : ℂ) + z₀) R := by
  refine piecewiseC1ClosedCurve_ext (by simp) (by simp) fun t ht ↦ ?_
  have ht' : t ∈ Set.uIcc (0 : ℝ) (2 * π) := by simpa using ht
  rw [algebraicTranslateCurve_apply c (TauCeti.Contour.circleCurve z₀ R) (by simpa using ht'),
    TauCeti.Contour.circleCurve_apply ht', TauCeti.Contour.circleCurve_apply ht',
    circleMap, circleMap]
  ring

private theorem trace_of_circleCurve (c : ℂ) (R : ℝ) :
    TauCeti.Contour.Cycle.trace (FreeAbelianGroup.of (TauCeti.Contour.circleCurve c R)) =
      Metric.sphere c |R| := by
  rw [TauCeti.Contour.Cycle.trace_of]
  set g : ℝ → ℂ := fun t ↦ TauCeti.Contour.circleCurve c R t
  change g '' Set.uIcc (TauCeti.Contour.circleCurve c R).a (TauCeti.Contour.circleCurve c R).b =
    Metric.sphere c |R|
  rw [TauCeti.Contour.circleCurve_a, TauCeti.Contour.circleCurve_b]
  have himg : g '' Set.uIcc 0 (2 * π) = circleMap c R '' Set.uIcc 0 (2 * π) :=
    Set.image_congr fun t ht ↦ TauCeti.Contour.circleCurve_apply ht
  rw [himg, Complex.image_circleMap_uIcc]

private theorem integral_of_circleCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (c : ℂ) (R : ℝ) :
    TauCeti.Contour.Cycle.integral f (FreeAbelianGroup.of (TauCeti.Contour.circleCurve c R)) =
      TauCeti.Contour.Cycle.integral f (TauCeti.Contour.circleCycle c R) := by
  rw [TauCeti.Contour.Cycle.integral_of, TauCeti.Contour.Cycle.integral_circleCycle,
    circleIntegral]
  set g : ℝ → E := fun t ↦ deriv (TauCeti.Contour.circleCurve c R) t •
    f (TauCeti.Contour.circleCurve c R t)
  change (∫ t in (TauCeti.Contour.circleCurve c R).a..(TauCeti.Contour.circleCurve c R).b, g t) =
    ∫ t in (0 : ℝ)..(2 * π), deriv (circleMap c R) t • f (circleMap c R t)
  rw [TauCeti.Contour.circleCurve_a, TauCeti.Contour.circleCurve_b]
  refine intervalIntegral.integral_congr_ae ?_
  have hopen : IsOpen (Set.uIoo (0 : ℝ) (2 * π)) := isOpen_Ioo
  have hmem : ∀ t ∈ Set.uIoo (0 : ℝ) (2 * π),
      TauCeti.Contour.circleCurve c R =ᶠ[𝓝 t] circleMap c R := fun t ht ↦ by
    filter_upwards [hopen.mem_nhds ht] with s hs
    exact TauCeti.Contour.circleCurve_apply (Set.uIoo_subset_uIcc_self hs)
  have hne_end : ∀ᵐ t : ℝ ∂volume, t ≠ 2 * π := by
    rw [ae_iff]
    simp
  filter_upwards [hne_end] with t hne ht_uIoc
  have ht_uIcc : t ∈ Set.uIcc (0 : ℝ) (2 * π) := Set.uIoc_subset_uIcc ht_uIoc
  have ht_uIoo : t ∈ Set.uIoo (0 : ℝ) (2 * π) := by
    rw [Set.uIoc_of_le (by positivity)] at ht_uIoc
    rw [Set.uIoo_of_le (by positivity)]
    exact ⟨ht_uIoc.1, lt_of_le_of_ne ht_uIoc.2 hne⟩
  dsimp [g]
  rw [(hmem t ht_uIoo).deriv_eq, TauCeti.Contour.circleCurve_apply ht_uIcc]

/-- Integrating an algebraic rational function `p / q` around an algebraic-centered circle
`circleCycle (z₀ : ℂ) R` enclosing `z₀` as the unique root of `q` yields `2πi` times the algebraic
simple-pole residue `p(z₀) / q'(z₀)`. -/
theorem circleCycle_algebraicPole_residue_eval
    (p q : Polynomial AlgebraicPlane) (z₀ : AlgebraicPlane) {R : ℝ} (hR : 0 < R)
    (hq0 : q.eval z₀ = 0) (hq' : q.derivative.eval z₀ ≠ 0)
    (hno : ∀ w ∈ Metric.closedBall (z₀ : ℂ) R, w ≠ (z₀ : ℂ) →
      (q.map AlgebraicPlane.toComplex).eval w ≠ 0) :
    TauCeti.Contour.Cycle.integral
        (fun z ↦ (p.map AlgebraicPlane.toComplex).eval z /
          (q.map AlgebraicPlane.toComplex).eval z)
        (TauCeti.Contour.circleCycle (z₀ : ℂ) R) =
      2 * (Real.pi : ℂ) * Complex.I *
        ((p.eval z₀ / q.derivative.eval z₀ : AlgebraicPlane) : ℂ) := by
  set pC : Polynomial ℂ := p.map AlgebraicPlane.toComplex
  set qC : Polynomial ℂ := q.map AlgebraicPlane.toComplex
  set f : ℂ → ℂ := fun z ↦ pC.eval z / qC.eval z
  have hqC_ne : qC ≠ 0 := by
    intro hzero
    have hderiv_zero : qC.derivative.eval (z₀ : ℂ) = 0 := by simp [hzero]
    rw [show qC.derivative = q.derivative.map AlgebraicPlane.toComplex from
      Polynomial.derivative_map q AlgebraicPlane.toComplex,
      ← AlgebraicPlane.toComplex_apply, Polynomial.eval_map_apply,
      AlgebraicPlane.toComplex_apply] at hderiv_zero
    exact hq' (AlgebraicPlane.coe_injective (by simpa using hderiv_zero))
  set otherRoots : Finset ℂ := qC.roots.toFinset.erase (z₀ : ℂ)
  have hother_dist : ∀ w ∈ otherRoots, R < dist w (z₀ : ℂ) := by
    intro w hw
    have hw_ne : w ≠ (z₀ : ℂ) := (Finset.mem_erase.mp hw).1
    have hw_root : qC.eval w = 0 := by
      have hw_mem := Multiset.mem_toFinset.mp (Finset.mem_erase.mp hw).2
      exact (Polynomial.mem_roots hqC_ne).mp hw_mem
    by_contra hle
    exact hno w (Metric.mem_closedBall.mpr (not_lt.mp hle)) hw_ne hw_root
  set δ : ℝ :=
    if hne : otherRoots.Nonempty then
      (otherRoots.inf' hne (fun w ↦ dist w (z₀ : ℂ)) - R) / 2
    else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with hne
    · have hlt : R < otherRoots.inf' hne (fun w ↦ dist w (z₀ : ℂ)) :=
        (Finset.lt_inf'_iff hne).mpr hother_dist
      linarith
    · norm_num
  have hno_ball : ∀ w ∈ Metric.ball (z₀ : ℂ) (R + δ), w ≠ (z₀ : ℂ) → qC.eval w ≠ 0 := by
    intro w hw hw_ne hroot
    have hw_other : w ∈ otherRoots :=
      Finset.mem_erase.mpr ⟨hw_ne,
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqC_ne).mpr hroot)⟩
    have hne : otherRoots.Nonempty := ⟨w, hw_other⟩
    have hinf_le : otherRoots.inf' hne (fun u ↦ dist u (z₀ : ℂ)) ≤ dist w (z₀ : ℂ) :=
      Finset.inf'_le _ hw_other
    have hδ_eq : δ = (otherRoots.inf' hne (fun u ↦ dist u (z₀ : ℂ)) - R) / 2 := by
      simp [δ, hne]
    have hdist_lt : dist w (z₀ : ℂ) < R + δ := Metric.mem_ball.mp hw
    linarith
  have hU_open : IsOpen (Metric.ball (z₀ : ℂ) (R + δ)) := Metric.isOpen_ball
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (z₀ : ℂ) (R + δ) \ ({(z₀ : ℂ)} : Finset ℂ)) := by
    intro w hw
    have hw_ball : w ∈ Metric.ball (z₀ : ℂ) (R + δ) := hw.1
    have hw_ne : w ≠ (z₀ : ℂ) := by
      simpa using hw.2
    exact (pC.differentiableAt.div qC.differentiableAt
      (hno_ball w hw_ball hw_ne)).differentiableWithinAt
  have hmero : ∀ s ∈ ({(z₀ : ℂ)} : Finset ℂ), s ∈ Metric.ball (z₀ : ℂ) (R + δ) →
      MeromorphicAt f s := by
    intro s hs _
    have hs_eq : s = (z₀ : ℂ) := Finset.mem_singleton.mp hs
    subst hs_eq
    exact (polynomial_analyticAt pC (z₀ : ℂ)).meromorphicAt.div
      (polynomial_analyticAt qC (z₀ : ℂ)).meromorphicAt
  have hCU : TauCeti.Contour.Cycle.IsIn (TauCeti.Contour.circleCycle (z₀ : ℂ) R)
      (Metric.ball (z₀ : ℂ) (R + δ)) := by
    rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hR]
    intro w hw
    rw [Metric.mem_sphere] at hw
    rw [Metric.mem_ball, hw]
    linarith
  have hoff : ∀ s ∈ ({(z₀ : ℂ)} : Finset ℂ),
      s ∉ TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle (z₀ : ℂ) R) := by
    intro s hs
    have hs_eq : s = (z₀ : ℂ) := Finset.mem_singleton.mp hs
    subst hs_eq
    rw [TauCeti.Contour.Cycle.trace_circleCycle, Metric.mem_sphere, dist_self, abs_of_pos hR]
    exact ne_of_lt hR
  have hnull : TauCeti.Contour.Cycle.IsNullHomologous (TauCeti.Contour.circleCycle (z₀ : ℂ) R)
      (Metric.ball (z₀ : ℂ) (R + δ)) := by
    rw [TauCeti.Contour.Cycle.isNullHomologous_iff]
    intro w hw
    have hge : R + δ ≤ dist w (z₀ : ℂ) := not_lt.mp (by simpa [Metric.mem_ball] using hw)
    exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le (by linarith)
  have hres := TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous
    (f := f) (S := {(z₀ : ℂ)}) hU_open hf_diff hmero hCU hoff hnull
  rw [Finset.sum_singleton,
    TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hR),
    one_mul] at hres
  rw [hres, algebraicPlane_ratFunc_simplePole_residue_eval p q z₀ hq0 hq']

/-! ### 5. Non-Degenerate Algebraic Residue and Contour Witness -/

/-- Concrete non-degenerate witness pairing the algebraic rational function
`(X + √2) / (X^2 + 1)` at the simple pole `i ∈ AlgebraicPlane` with the algebraically translated
circle `algebraicTranslateCurve AlgebraicPlane.I (circleCurve 0 (1 / 2))`: the residue is
nonzero and algebraic, the translated trace is `Metric.sphere Complex.I (1 / 2)`, and the cycle
integral equals `2πi` times the algebraic residue. -/
private theorem algebraicPlane_simplePole_residue_witness :
    let p : Polynomial AlgebraicPlane := Polynomial.X + Polynomial.C AlgebraicPlane.sqrtTwo
    let q : Polynomial AlgebraicPlane := Polynomial.X ^ 2 + 1
    let r : AlgebraicPlane := (AlgebraicPlane.I + AlgebraicPlane.sqrtTwo) / (2 * AlgebraicPlane.I)
    let γ : TauCeti.Contour.PiecewiseC1ClosedCurve :=
      algebraicTranslateCurve AlgebraicPlane.I (TauCeti.Contour.circleCurve 0 (1 / 2))
    let f : ℂ → ℂ := fun z ↦
      (p.map AlgebraicPlane.toComplex).eval z / (q.map AlgebraicPlane.toComplex).eval z
    TauCeti.Contour.residue f (AlgebraicPlane.I : ℂ) = (r : ℂ) ∧
      (r : ℂ) ≠ 0 ∧
      IsAlgebraicResidueAt f (AlgebraicPlane.I : ℂ) ∧
      TauCeti.Contour.Cycle.trace (FreeAbelianGroup.of γ) = Metric.sphere Complex.I (1 / 2) ∧
      TauCeti.Contour.Cycle.integral f (FreeAbelianGroup.of γ) =
        2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) := by
  intro p q r γ f
  have hq0 : q.eval AlgebraicPlane.I = 0 := by
    simp [q]
  have hqderiv : q.derivative = 2 * Polynomial.X := by
    simp [q, Polynomial.derivative_pow, map_ofNat]
  have hq' : q.derivative.eval AlgebraicPlane.I ≠ 0 := by
    rw [hqderiv]
    intro hzero
    have hval : ((2 * AlgebraicPlane.I : AlgebraicPlane) : ℂ) = 0 := by
      simpa using congrArg AlgebraicPlane.val hzero
    have h2 : ((2 : AlgebraicPlane) : ℂ) = (2 : ℂ) := by norm_cast
    rw [AlgebraicPlane.coe_mul, h2, AlgebraicPlane.coe_I] at hval
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero hval
  have hp_eval : p.eval AlgebraicPlane.I = AlgebraicPlane.I + AlgebraicPlane.sqrtTwo := by
    simp [p]
  have hqd_eval : q.derivative.eval AlgebraicPlane.I = 2 * AlgebraicPlane.I := by
    simp [hqderiv]
  have hres_eq : TauCeti.Contour.residue f (AlgebraicPlane.I : ℂ) = (r : ℂ) := by
    simpa [f, r, hp_eval, hqd_eval] using
      algebraicPlane_ratFunc_simplePole_residue_eval p q AlgebraicPlane.I hq0 hq'
  have hr_ne : (r : ℂ) ≠ 0 := by
    have hnum_ne : ((AlgebraicPlane.I + AlgebraicPlane.sqrtTwo : AlgebraicPlane) : ℂ) ≠ 0 := by
      intro hzero
      have him := congrArg Complex.im hzero
      simp at him
    have hden_ne : ((2 * AlgebraicPlane.I : AlgebraicPlane) : ℂ) ≠ 0 := by
      have h2 : ((2 : AlgebraicPlane) : ℂ) = (2 : ℂ) := by norm_cast
      rw [AlgebraicPlane.coe_mul, h2, AlgebraicPlane.coe_I]
      exact mul_ne_zero (by norm_num) Complex.I_ne_zero
    simpa [r] using div_ne_zero hnum_ne hden_ne
  have halg : IsAlgebraicResidueAt f (AlgebraicPlane.I : ℂ) :=
    algebraicPlane_ratFunc_isAlgebraicResidueAt p q AlgebraicPlane.I hq0 hq'
  have hγ_eq : γ = TauCeti.Contour.circleCurve (AlgebraicPlane.I : ℂ) (1 / 2) := by
    simpa [γ] using algebraicTranslateCurve_circleCurve AlgebraicPlane.I 0 (1 / 2)
  have htrace : TauCeti.Contour.Cycle.trace (FreeAbelianGroup.of γ) =
      Metric.sphere Complex.I (1 / 2) := by
    rw [hγ_eq, trace_of_circleCurve, AlgebraicPlane.coe_I]
    norm_num
  have hno : ∀ w ∈ Metric.closedBall (AlgebraicPlane.I : ℂ) (1 / 2),
      w ≠ (AlgebraicPlane.I : ℂ) → (q.map AlgebraicPlane.toComplex).eval w ≠ 0 := by
    intro w hw hw_ne hroot
    have hw_sq : w ^ 2 + 1 = 0 := by
      simpa [q] using hroot
    have hfac : (w - Complex.I) * (w + Complex.I) = 0 := by
      calc
        (w - Complex.I) * (w + Complex.I) = w ^ 2 - Complex.I ^ 2 := by ring
        _ = w ^ 2 + 1 := by rw [Complex.I_sq]; ring
        _ = 0 := hw_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hw_ne (sub_eq_zero.mp h1)
    · have hw_negI : w = -Complex.I := eq_neg_of_add_eq_zero_left h2
      have hdist : dist w Complex.I ≤ 1 / 2 := by
        simpa [Metric.mem_closedBall] using hw
      rw [hw_negI, Complex.dist_eq] at hdist
      have hnorm : ‖-Complex.I - Complex.I‖ = 2 := by
        have hsub : -Complex.I - Complex.I = (-2 : ℂ) * Complex.I := by ring
        rw [hsub, norm_mul, Complex.norm_I, mul_one]
        norm_num
      linarith
  have hint : TauCeti.Contour.Cycle.integral f (FreeAbelianGroup.of γ) =
      2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) := by
    rw [hγ_eq, integral_of_circleCurve]
    simpa [f, r, hp_eval, hqd_eval] using
      circleCycle_algebraicPole_residue_eval p q AlgebraicPlane.I (by norm_num : (0 : ℝ) < 1 / 2)
        hq0 hq' hno
  exact ⟨hres_eq, hr_ne, halg, htrace, hint⟩

end PaperLib.Analysis.DiscResidueTorusFourInterop

end

end
