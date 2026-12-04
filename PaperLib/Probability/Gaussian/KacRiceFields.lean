/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.KacRiceOneDim.FirstMoment

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Multidimensional Gaussian Random Fields, Yaglom Increments, and Kac–Rice Density

Foundational formalization under standard Lean axioms of multidimensional Gaussian random fields on
`EuclideanSpace ℝ (Fin d)`, Yaglom stationary-increment random fields and structure functions
(variograms), critical-point counting functionals, and the multidimensional first-moment Kac–Rice
density:

1. **Multidimensional Gaussian random fields**: `PaperLib.ProbabilityTheory.IsGaussianRandomField`
   on `EuclideanSpace ℝ (Fin d)`, finite-marginal and linear-combination characterizations
   (`PaperLib.ProbabilityTheory.isGaussianRandomField_iff_fin`,
   `PaperLib.ProbabilityTheory.isGaussianRandomField_iff_linearComb`), coordinate-projection and
   affine stability, scaling/shift/drift/sum invariance, and covariance identities on
   `ProbabilityTheory.covariance` (`cov[f s, f t; P]`): mean-zero product expectation, positive
   semidefiniteness, and inner-product realizations under `stdGaussian`.
2. **Yaglom stationary-increment random fields**:
   `PaperLib.ProbabilityTheory.HasStationaryIncrements` with structure function (variogram) `γ` on
   a probability space with `L²` increments, establishing `γ 0 = 0`, parity `γ (-u) = γ u`,
   nonnegativity `0 ≤ γ u`, the stationary covariance representation `γ u = 2 * (C 0 - C u)`, the
   linear Gaussian increment realization with `γ u = ‖u‖ ^ 2`, and sharp failure under
   non-constant deterministic drift or non-square-integrable increments.
3. **Critical-point set and multidimensional Kac–Rice density**:
   `PaperLib.ProbabilityTheory.criticalPointSet`, `PaperLib.ProbabilityTheory.criticalPointCount`
   via `Set.ncard`, exact critical-point evaluations for `x ↦ ‖x‖ ^ 2`, the multidimensional
   Kac–Rice critical-point density `PaperLib.ProbabilityTheory.multidimKacRiceDensity`, and exact
   one-dimensional specialization matching `ProbabilityTheory.kacRiceDensity1`.

## Main definitions

* `PaperLib.ProbabilityTheory.IsGaussianRandomField`: predicate for a real-valued random field on
  `EuclideanSpace ℝ (Fin d)` to have Gaussian finite-dimensional marginals.
* `PaperLib.ProbabilityTheory.HasStationaryIncrements`: Yaglom stationary-increment random field
  with structure function `γ`.
* `PaperLib.ProbabilityTheory.criticalPointSet`: set `{x ∈ B | fderiv ℝ f x = 0}` of critical
  points of `f` in `B`.
* `PaperLib.ProbabilityTheory.criticalPointCount`: cardinality `Set.ncard (criticalPointSet f B)`.
* `PaperLib.ProbabilityTheory.multidimKacRiceDensity`: multidimensional first-moment Kac–Rice
  critical-point density `(2π)^(-d/2) (det covGrad)^(-1/2) * condAbsDetHess`.

## Main results

* `PaperLib.ProbabilityTheory.isGaussianRandomField_iff_isGaussianProcess`,
  `PaperLib.ProbabilityTheory.isGaussianRandomField_iff_fin`,
  `PaperLib.ProbabilityTheory.isGaussianRandomField_iff_linearComb`: finite-marginal and
  linear-combination characterizations of Gaussian random fields.
* `PaperLib.ProbabilityTheory.IsGaussianRandomField.congr`,
  `PaperLib.ProbabilityTheory.IsGaussianRandomField.comp_map`,
  `PaperLib.ProbabilityTheory.IsGaussianRandomField.comp_continuousLinearMap`,
  `PaperLib.ProbabilityTheory.IsGaussianRandomField.restrict_coord`,
  `PaperLib.ProbabilityTheory.IsGaussianRandomField.smul`,
  `PaperLib.ProbabilityTheory.IsGaussianRandomField.mul_deterministic`,
  `PaperLib.ProbabilityTheory.IsGaussianRandomField.neg`,
  `PaperLib.ProbabilityTheory.IsGaussianRandomField.shift`,
  `PaperLib.ProbabilityTheory.IsGaussianRandomField.incrementField`,
  `PaperLib.ProbabilityTheory.isGaussianRandomField_deterministic`,
  `PaperLib.ProbabilityTheory.isGaussianRandomField_zero`,
  `PaperLib.ProbabilityTheory.IsGaussianRandomField.add_deterministic`,
  `PaperLib.ProbabilityTheory.IsGaussianRandomField.add_of_indep`,
  `PaperLib.ProbabilityTheory.IsGaussianRandomField.add_of_jointlyGaussian`,
  `PaperLib.ProbabilityTheory.isGaussianRandomField_inner_stdGaussian`: permanence and
  inner-product realizations of Gaussian random fields.
* `PaperLib.ProbabilityTheory.covariance_eq_integral_mul_of_mean_zero`,
  `PaperLib.ProbabilityTheory.covariance_posSemidef`,
  `PaperLib.ProbabilityTheory.covariance_inner_stdGaussian`: covariance identities and positive
  semidefiniteness for random fields.
* `PaperLib.ProbabilityTheory.yaglomStructure_zero`,
  `PaperLib.ProbabilityTheory.yaglomStructure_neg`,
  `PaperLib.ProbabilityTheory.yaglomStructure_nonneg`,
  `PaperLib.ProbabilityTheory.hasStationaryIncrements_smul`,
  `PaperLib.ProbabilityTheory.hasStationaryIncrements_add_const`,
  `PaperLib.ProbabilityTheory.hasStationaryIncrements_comp_linear`,
  `PaperLib.ProbabilityTheory.HasStationaryIncrements.integral_eq`,
  `PaperLib.ProbabilityTheory.yaglomStructure_eq_of_stationary`,
  `PaperLib.ProbabilityTheory.hasStationaryIncrements_inner_stdGaussian`,
  `PaperLib.ProbabilityTheory.not_hasStationaryIncrements_add_deterministic`,
  `PaperLib.ProbabilityTheory.not_integrable_exp_sq_gaussianReal`,
  `PaperLib.ProbabilityTheory.not_hasStationaryIncrements_mul_exp_sq_gaussianReal`: Yaglom
  structure-function identities, permanence, stationary covariance representation, and sharpness
  obstructions.
* `PaperLib.ProbabilityTheory.criticalPointCount_empty`,
  `PaperLib.ProbabilityTheory.criticalPointCount_mono`,
  `PaperLib.ProbabilityTheory.criticalPointCount_eq_zero_of_ne`,
  `PaperLib.ProbabilityTheory.criticalPointCount_eq_one_of_unique`,
  `PaperLib.ProbabilityTheory.criticalPointSet_norm_sq_of_mem`,
  `PaperLib.ProbabilityTheory.criticalPointSet_norm_sq_of_notMem`,
  `PaperLib.ProbabilityTheory.criticalPointCount_norm_sq_of_mem`,
  `PaperLib.ProbabilityTheory.criticalPointCount_norm_sq_of_notMem`,
  `PaperLib.ProbabilityTheory.multidimKacRiceDensity_nonneg`,
  `PaperLib.ProbabilityTheory.multidimKacRiceDensity_pos`,
  `PaperLib.ProbabilityTheory.multidimKacRiceDensity_one_eq_kacRiceDensity1`,
  `PaperLib.ProbabilityTheory.multidimKacRiceDensity_one_eq_kacRiceDensity1_of_closedForm`:
  critical-point counting laws and exact 1D specialization of the multidimensional Kac–Rice
  density.

## References

* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021], 3rd ed., Probability
  Theory and Stochastic Modelling **99**, Springer Nature Switzerland, 2021,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.
* [M. Talagrand, *Upper and lower bounds for stochastic processes*][talagrand2014], Springer,
  Heidelberg, 2014, ISBN 978-3-642-54074-5, MR3184689.
* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics,
  Springer New York, 2007.
* J.-M. Azaïs and M. Wschebor, *Level Sets and Extrema of Random Processes and Fields*, John Wiley
  & Sons, 2009.
* A. M. Yaglom, *Correlation Theory of Stationary and Related Random Functions, Volume I: Basic
  Results*, Springer-Verlag New York, 1987.

## Tags

Gaussian random field, Yaglom increments, variogram, structure function, critical point,
Kac-Rice density
-/

public section

noncomputable section

open MeasureTheory _root_.ProbabilityTheory Filter Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Matrix

namespace PaperLib.ProbabilityTheory

/-! ### Multidimensional Gaussian Random Fields -/

section GaussianRandomField

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
  {f g : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {P : Measure Ω}

/-- A real-valued random field `f : EuclideanSpace ℝ (Fin d) → Ω → ℝ` on `(Ω, mΩ, P)` is a
**Gaussian random field** if every finite-dimensional marginal distribution is Gaussian,
equivalently `IsGaussianProcess f P`. -/
@[expose]
def IsGaussianRandomField {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsGaussianProcess f P

/-- Equivalence characterizing `IsGaussianRandomField` as `IsGaussianProcess`. -/
theorem isGaussianRandomField_iff_isGaussianProcess :
    IsGaussianRandomField f P ↔ IsGaussianProcess f P :=
  Iff.rfl

/-- Extract `IsGaussianProcess f P` from `IsGaussianRandomField f P`. -/
theorem IsGaussianRandomField.isGaussianProcess (hf : IsGaussianRandomField f P) :
    IsGaussianProcess f P :=
  hf

/-- Construct `IsGaussianRandomField f P` from `IsGaussianProcess f P`. -/
theorem IsGaussianProcess.isGaussianRandomField (hf : IsGaussianProcess f P) :
    IsGaussianRandomField f P :=
  hf

/-- Every Gaussian random field is defined on a probability space. -/
theorem IsGaussianRandomField.isProbabilityMeasure (hf : IsGaussianRandomField f P) :
    IsProbabilityMeasure P :=
  hf.isGaussianProcess.isProbabilityMeasure

/-- Pointwise `AEMeasurable` property of a Gaussian random field. -/
theorem IsGaussianRandomField.aemeasurable (hf : IsGaussianRandomField f P)
    (x : EuclideanSpace ℝ (Fin d)) : AEMeasurable (f x) P :=
  hf.isGaussianProcess.aemeasurable x

/-- Every single-point marginal `f x` of a Gaussian random field has a Gaussian law. -/
theorem IsGaussianRandomField.hasGaussianLaw_eval (hf : IsGaussianRandomField f P)
    (x : EuclideanSpace ℝ (Fin d)) : HasGaussianLaw (f x) P :=
  hf.isGaussianProcess.hasGaussianLaw_eval x

/-- Every single-point marginal `f x` of a Gaussian random field is square-integrable. -/
theorem IsGaussianRandomField.memLp_two (hf : IsGaussianRandomField f P)
    (x : EuclideanSpace ℝ (Fin d)) : MemLp (f x) 2 P :=
  (hf.hasGaussianLaw_eval x).memLp_two

/-- Every single-point marginal `f x` of a Gaussian random field is Bochner integrable. -/
theorem IsGaussianRandomField.integrable (hf : IsGaussianRandomField f P)
    (x : EuclideanSpace ℝ (Fin d)) : Integrable (f x) P :=
  (hf.hasGaussianLaw_eval x).integrable

/-- Every `n`-tuple `(f(x₁), …, f(xₙ))` of a Gaussian random field has a Gaussian law on
`Fin n → ℝ`. -/
theorem IsGaussianRandomField.hasGaussianLaw_fin (hf : IsGaussianRandomField f P) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    HasGaussianLaw (fun ω (i : Fin n) ↦ f (x i) ω) P := by
  let U : Finset (Fin n) := Finset.univ
  let L : (U → ℝ) →L[ℝ] Fin n → ℝ :=
    { toFun := fun v (i : Fin n) ↦ v ⟨i, Finset.mem_univ i⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp := (hf.isGaussianProcess.comp_right x).hasGaussianLaw U
  exact hcomp.map L

/-- Every finite real linear combination `∑ i, c i * f (x i) ω` of a Gaussian random field
has a one-dimensional Gaussian law. -/
theorem IsGaussianRandomField.hasGaussianLaw_linearComb (hf : IsGaussianRandomField f P) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℝ) :
    HasGaussianLaw (fun ω ↦ ∑ i : Fin n, c i * f (x i) ω) P := by
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ i : Fin n, c i * v i
      map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
  exact (hf.hasGaussianLaw_fin x).map L

/-- A random field is Gaussian if and only if all `Fin n`-indexed finite-dimensional marginals
have Gaussian laws. -/
theorem isGaussianRandomField_iff_fin :
    IsGaussianRandomField f P ↔
      ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
        HasGaussianLaw (fun ω (i : Fin n) ↦ f (x i) ω) P where
  mp hf _ x := hf.hasGaussianLaw_fin x
  mpr h := by
    rw [isGaussianRandomField_iff_isGaussianProcess]
    refine ⟨fun I ↦ ?_⟩
    let e := I.equivFin
    let L : (Fin I.card → ℝ) →L[ℝ] I → ℝ :=
      { toFun := fun v s ↦ v (e s)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hfin := h I.card (fun i ↦ (e.symm i).1)
    have hcomp : (fun ω ↦ I.restrict (f · ω)) = L ∘ (fun ω i ↦ f (e.symm i).1 ω) := by
      ext ω s
      simp [L, e]
    rw [hcomp]
    exact hfin.map L

/-- Characterization of Gaussian random fields via one-dimensional finite linear combinations:
`f` is a Gaussian random field iff every `f x` is `AEMeasurable` and every finite linear
combination `∑ i, c i * f (x i) ω` has a Gaussian law. -/
theorem isGaussianRandomField_iff_linearComb :
    IsGaussianRandomField f P ↔
      (∀ x, AEMeasurable (f x) P) ∧
        ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℝ),
          HasGaussianLaw (fun ω ↦ ∑ i : Fin n, c i * f (x i) ω) P where
  mp hf := ⟨fun x ↦ hf.aemeasurable x, fun _ x c ↦ hf.hasGaussianLaw_linearComb x c⟩
  mpr h := by
    rcases h with ⟨haem, hlin⟩
    have : IsProbabilityMeasure P := (hlin 0 Fin.elim0 Fin.elim0).isProbabilityMeasure
    rw [isGaussianRandomField_iff_isGaussianProcess]
    refine ⟨fun I ↦ ?_⟩
    have ha : AEMeasurable (fun ω ↦ I.restrict (f · ω)) P :=
      AEMeasurable.of_eval fun s ↦ haem s.1
    refine (hasGaussianLaw_iff_charFunDual_map_eq ha).2 fun L ↦ ?_
    let e := I.equivFin
    let x : Fin I.card → EuclideanSpace ℝ (Fin d) := fun i ↦ (e.symm i).1
    let c : Fin I.card → ℝ := fun i ↦ L (Pi.single (e.symm i) 1)
    have hcomp : L ∘ (fun ω ↦ I.restrict (f · ω)) = fun ω ↦ ∑ i : Fin I.card, c i * f (x i) ω := by
      ext ω
      simp only [Function.comp_apply]
      have hv : (I.restrict (f · ω)) = ∑ s : I, (f s.1 ω) • (Pi.single s (1 : ℝ)) := by
        ext t
        simp [Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      simp only [map_smul, smul_eq_mul]
      refine Fintype.sum_equiv e _ _ fun s ↦ ?_
      simp [x, c, mul_comm]
    have hmap : Measure.map (L ∘ (fun ω ↦ I.restrict (f · ω))) P =
        Measure.map L (Measure.map (fun ω ↦ I.restrict (f · ω)) P) :=
      (AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable ha).symm
    have hL := (hlin I.card x c).charFunDual_map_eq (ContinuousLinearMap.id ℝ ℝ)
    rw [← hcomp, hmap, charFunDual_map, ContinuousLinearMap.id_comp] at hL
    exact hL

/-- Modification invariance: if `f x =ᵐ[P] g x` for every `x`, then `g` is a Gaussian random
field whenever `f` is. -/
theorem IsGaussianRandomField.congr (hf : IsGaussianRandomField f P)
    (hfg : ∀ x, f x =ᵐ[P] g x) : IsGaussianRandomField g P :=
  IsGaussianProcess.isGaussianRandomField (hf.isGaussianProcess.congr hfg)

/-- Pullback along any index map `φ : EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)`
preserves Gaussianity. -/
theorem IsGaussianRandomField.comp_map {d' : ℕ} (hf : IsGaussianRandomField f P)
    (φ : EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)) :
    IsGaussianRandomField (fun y ω ↦ f (φ y) ω) P :=
  IsGaussianProcess.isGaussianRandomField (hf.isGaussianProcess.comp_right φ)

/-- Restriction along any continuous linear operator
`A : EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d)` preserves Gaussianity. -/
theorem IsGaussianRandomField.comp_continuousLinearMap {d' : ℕ}
    (hf : IsGaussianRandomField f P)
    (A : EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsGaussianRandomField (fun y ω ↦ f (A y) ω) P :=
  hf.comp_map A

/-- Coordinate-projection / lower-dimensional slice stability: restricting a `d`-dimensional
Gaussian random field to the first `d'` coordinates at basepoint `z` yields a
`d'`-dimensional Gaussian random field. -/
theorem IsGaussianRandomField.restrict_coord {d' : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) (hf : IsGaussianRandomField f P) :
    IsGaussianRandomField
      (fun (y : EuclideanSpace ℝ (Fin d')) ω ↦
        f (z + WithLp.toLp 2 fun j : Fin d ↦ if h : j.1 < d' then y.ofLp ⟨j.1, h⟩ else 0) ω)
      P :=
  hf.comp_map _

/-- Global scalar multiplication preserves Gaussian random fields. -/
theorem IsGaussianRandomField.smul (c : ℝ) (hf : IsGaussianRandomField f P) :
    IsGaussianRandomField (fun x ω ↦ c * f x ω) P :=
  IsGaussianProcess.isGaussianRandomField (hf.isGaussianProcess.smul (fun _ ↦ c))

/-- Pointwise multiplication by a deterministic spatial weight `a` preserves Gaussianity. -/
theorem IsGaussianRandomField.mul_deterministic (a : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : IsGaussianRandomField f P) :
    IsGaussianRandomField (fun x ω ↦ a x * f x ω) P :=
  IsGaussianProcess.isGaussianRandomField (hf.isGaussianProcess.smul a)

/-- Negation preserves Gaussian random fields. -/
theorem IsGaussianRandomField.neg (hf : IsGaussianRandomField f P) :
    IsGaussianRandomField (fun x ω ↦ -f x ω) P := by
  simpa using hf.smul (-1)

/-- Spatial translation `x ↦ f (x + h)` preserves Gaussian random fields. -/
theorem IsGaussianRandomField.shift (h : EuclideanSpace ℝ (Fin d))
    (hf : IsGaussianRandomField f P) :
    IsGaussianRandomField (fun x ω ↦ f (x + h) ω) P :=
  hf.comp_map (fun x ↦ x + h)

/-- The increment field `x ↦ f (x₀ + x) - f x₀` of a Gaussian random field is Gaussian. -/
theorem IsGaussianRandomField.incrementField (x₀ : EuclideanSpace ℝ (Fin d))
    (hf : IsGaussianRandomField f P) :
    IsGaussianRandomField (fun x ω ↦ f (x₀ + x) ω - f x₀ ω) P :=
  IsGaussianProcess.isGaussianRandomField (hf.isGaussianProcess.shift x₀)

/-- Any deterministic field `m : EuclideanSpace ℝ (Fin d) → ℝ` on a probability space is a
Gaussian random field (with degenerate Dirac finite-dimensional marginals). -/
theorem isGaussianRandomField_deterministic [IsProbabilityMeasure P]
    (m : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsGaussianRandomField (fun x _ ↦ m x) P := by
  rw [isGaussianRandomField_iff_isGaussianProcess]
  refine ⟨fun I ↦ ⟨aemeasurable_const, ?_⟩⟩
  have hmap : P.map (fun _ : Ω ↦ I.restrict m) = Measure.dirac (I.restrict m) := by
    rw [Measure.map_const, measure_univ, one_smul]
  rw [hmap]
  infer_instance

/-- The identically zero field on a probability space is a Gaussian random field. -/
theorem isGaussianRandomField_zero [IsProbabilityMeasure P] :
    IsGaussianRandomField (fun (_ : EuclideanSpace ℝ (Fin d)) (_ : Ω) ↦ (0 : ℝ)) P :=
  isGaussianRandomField_deterministic 0

/-- Adding a deterministic drift `m : EuclideanSpace ℝ (Fin d) → ℝ` preserves Gaussian random
fields. -/
theorem IsGaussianRandomField.add_deterministic (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : IsGaussianRandomField f P) :
    IsGaussianRandomField (fun x ω ↦ f x ω + m x) P := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  rw [isGaussianRandomField_iff_isGaussianProcess]
  refine ⟨fun I ↦ ?_⟩
  have hX : HasGaussianLaw (fun ω ↦ I.restrict (f · ω)) P := hf.isGaussianProcess.hasGaussianLaw I
  have hY : HasGaussianLaw (fun _ : Ω ↦ I.restrict m) P :=
    (isGaussianRandomField_deterministic m (P := P)).isGaussianProcess.hasGaussianLaw I
  have hind : (fun ω ↦ I.restrict (f · ω)) ⟂ᵢ[P] (fun _ : Ω ↦ I.restrict m) :=
    indepFun_const_right (fun ω ↦ I.restrict (f · ω)) (I.restrict m)
  exact (hind.hasGaussianLaw hX hY).add

/-- The sum of two independent Gaussian random fields is a Gaussian random field. -/
theorem IsGaussianRandomField.add_of_indep (hf : IsGaussianRandomField f P)
    (hg : IsGaussianRandomField g P)
    (hind : ∀ I : Finset (EuclideanSpace ℝ (Fin d)),
      (fun ω ↦ I.restrict (f · ω)) ⟂ᵢ[P] (fun ω ↦ I.restrict (g · ω))) :
    IsGaussianRandomField (fun x ω ↦ f x ω + g x ω) P := by
  rw [isGaussianRandomField_iff_isGaussianProcess]
  refine ⟨fun I ↦ ?_⟩
  have hX := hf.isGaussianProcess.hasGaussianLaw I
  have hY := hg.isGaussianProcess.hasGaussianLaw I
  exact ((hind I).hasGaussianLaw hX hY).add

/-- The sum of two jointly Gaussian random fields is a Gaussian random field. -/
theorem IsGaussianRandomField.add_of_jointlyGaussian
    (hfg : IsGaussianProcess
      (fun (p : Bool × EuclideanSpace ℝ (Fin d)) ω ↦ bif p.1 then f p.2 ω else g p.2 ω) P) :
    IsGaussianRandomField (fun x ω ↦ f x ω + g x ω) P := by
  classical
  refine IsGaussianProcess.isGaussianRandomField
    (hfg.of_isGaussianProcess fun x ↦ ⟨{(true, x), (false, x)},
      { toFun := fun v ↦ v ⟨(true, x), by simp⟩ + v ⟨(false, x), by simp⟩
        map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; ring
        map_smul' := fun _ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
      fun ω ↦ by simp⟩)

/-- For any finite-dimensional real inner product space `E` and map
`φ : EuclideanSpace ℝ (Fin d) → E`, the linear field `f x ω = ⟪φ x, ω⟫` under `stdGaussian E`
is a Gaussian random field. -/
theorem isGaussianRandomField_inner_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (φ : EuclideanSpace ℝ (Fin d) → E) :
    IsGaussianRandomField (fun x ω ↦ ⟪φ x, ω⟫) (stdGaussian E) := by
  rw [isGaussianRandomField_iff_isGaussianProcess]
  refine ⟨fun I ↦ IsGaussian.hasGaussianLaw_id.map
    (ContinuousLinearMap.pi fun x : I ↦ innerSL ℝ (φ x.1))⟩

end GaussianRandomField

/-! ### Covariance Kernel of a Random Field -/

section FieldCovariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- For a mean-zero random field, `cov[f s, f t; P] = ∫ ω, f s ω * f t ω ∂P`. -/
theorem covariance_eq_integral_mul_of_mean_zero {P : Measure Ω}
    {f : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hmean : ∀ x, ∫ ω, f x ω ∂P = 0)
    (s t : EuclideanSpace ℝ (Fin d)) :
    cov[f s, f t; P] = ∫ ω, f s ω * f t ω ∂P := by
  simp [covariance, hmean]

/-- Positive semidefiniteness of `ProbabilityTheory.covariance` for any `L²` random field on a
finite-measure space: `0 ≤ ∑ i, ∑ j, c i * c j * cov[f (x i), f (x j); P]`. -/
theorem covariance_posSemidef {P : Measure Ω} [IsFiniteMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hf : ∀ x, MemLp (f x) 2 P) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * cov[f (x i), f (x j); P] := by
  have hmem : ∀ i : Fin n, MemLp (fun ω ↦ c i * f (x i) ω) 2 P :=
    fun i ↦ (hf (x i)).const_mul (c i)
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * cov[f (x i), f (x j); P]) =
        Var[fun ω ↦ ∑ i : Fin n, c i * f (x i) ω; P] := by
    rw [variance_fun_sum hmem]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]
  rw [hsum]
  exact variance_nonneg _ _

/-- Exact covariance kernel of the canonical inner-product Gaussian field `f x ω = ⟪φ x, ω⟫`
under `stdGaussian E`: `cov[fun ω ↦ ⟪φ s, ω⟫, fun ω ↦ ⟪φ t, ω⟫; stdGaussian E] = ⟪φ s, φ t⟫`. -/
theorem covariance_inner_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (φ : EuclideanSpace ℝ (Fin d) → E) (s t : EuclideanSpace ℝ (Fin d)) :
    cov[fun ω ↦ ⟪φ s, ω⟫, fun ω ↦ ⟪φ t, ω⟫; stdGaussian E] = ⟪φ s, φ t⟫ := by
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id (φ s) (φ t),
    covarianceBilin_stdGaussian, innerSL_apply_apply ℝ]

end FieldCovariance

/-! ### Yaglom Stationary-Increment Random Fields and Structure Function -/

section StationaryIncrements

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
  {P : Measure Ω} {f : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
  {γ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- A random field `f : EuclideanSpace ℝ (Fin d) → Ω → ℝ` has **Yaglom stationary increments**
with structure function (variogram) `γ : EuclideanSpace ℝ (Fin d) → ℝ` under `P` if `P` is a
probability measure, every increment `f(t) - f(s)` belongs to `L²(P)`, has zero mean, and has
second moment `𝔼[(f(t) - f(s))²] = γ(t - s)`. -/
structure HasStationaryIncrements {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (P : Measure Ω) (f : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (γ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- The underlying measure `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Every increment `f(t) - f(s)` is square-integrable under `P`. -/
  memLp_sub : ∀ s t : EuclideanSpace ℝ (Fin d), MemLp (fun ω ↦ f t ω - f s ω) 2 P
  /-- Increments have zero expectation: `𝔼[f(t) - f(s)] = 0`. -/
  mean_sub : ∀ s t : EuclideanSpace ℝ (Fin d), ∫ ω, (f t ω - f s ω) ∂P = 0
  /-- Second moments of increments depend only on the lag `t - s`:
  `𝔼[(f(t) - f(s))²] = γ(t - s)`. -/
  sq_sub : ∀ s t : EuclideanSpace ℝ (Fin d), ∫ ω, (f t ω - f s ω) ^ 2 ∂P = γ (t - s)

/-- Yaglom's zero-lag identity: the structure function vanishes at `0`, i.e. `γ 0 = 0`. -/
theorem yaglomStructure_zero (h : HasStationaryIncrements P f γ) : γ 0 = 0 := by
  have h0 := h.sq_sub 0 0
  simpa using h0.symm

/-- Yaglom's parity identity: the structure function is even, i.e. `γ (-u) = γ u`. -/
theorem yaglomStructure_neg (h : HasStationaryIncrements P f γ)
    (u : EuclideanSpace ℝ (Fin d)) : γ (-u) = γ u := by
  have h1 := h.sq_sub u 0
  have h2 := h.sq_sub 0 u
  simp only [zero_sub, sub_zero] at h1 h2
  rw [← h1, ← h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  ring

/-- Yaglom's nonnegativity property: `0 ≤ γ u` for every lag `u`. -/
theorem yaglomStructure_nonneg (h : HasStationaryIncrements P f γ)
    (u : EuclideanSpace ℝ (Fin d)) : 0 ≤ γ u := by
  have h1 := h.sq_sub 0 u
  simp only [sub_zero] at h1
  rw [← h1]
  exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Global scalar multiplication scales the Yaglom structure function by `c ^ 2`. -/
theorem hasStationaryIncrements_smul (h : HasStationaryIncrements P f γ) (c : ℝ) :
    HasStationaryIncrements P (fun x ω ↦ c * f x ω) (fun u ↦ c ^ 2 * γ u) where
  isProbabilityMeasure := h.isProbabilityMeasure
  memLp_sub s t := by
    have heq : (fun ω ↦ c * f t ω - c * f s ω) = fun ω ↦ c * (f t ω - f s ω) := by
      ext ω; ring
    rw [heq]
    exact (h.memLp_sub s t).const_mul c
  mean_sub s t := by
    have heq : (fun ω ↦ c * f t ω - c * f s ω) = fun ω ↦ c * (f t ω - f s ω) := by
      ext ω; ring
    rw [heq, integral_const_mul, h.mean_sub s t, mul_zero]
  sq_sub s t := by
    have heq : (fun ω ↦ (c * f t ω - c * f s ω) ^ 2) = fun ω ↦ c ^ 2 * (f t ω - f s ω) ^ 2 := by
      ext ω; ring
    rw [heq, integral_const_mul, h.sq_sub s t]

/-- Adding a spatially constant square-integrable random variable `a : Ω → ℝ` leaves increments
and the Yaglom structure function unchanged. -/
theorem hasStationaryIncrements_add_const (h : HasStationaryIncrements P f γ)
    {a : Ω → ℝ} (ha : MemLp a 2 P) :
    HasStationaryIncrements P (fun x ω ↦ f x ω + a ω) γ where
  isProbabilityMeasure := h.isProbabilityMeasure
  memLp_sub s t := by
    have heq : (fun ω ↦ (f t ω + a ω) - (f s ω + a ω)) =
        fun ω ↦ (f t ω - f s ω) + (a ω - a ω) := by
      ext ω; ring
    rw [heq]
    exact (h.memLp_sub s t).add (ha.sub ha)
  mean_sub s t := by
    simpa [add_sub_add_right_eq_sub] using h.mean_sub s t
  sq_sub s t := by
    simpa [add_sub_add_right_eq_sub] using h.sq_sub s t

/-- Pulling back a stationary-increment field along a linear map `A` yields a
stationary-increment field with structure function `γ ∘ A`. -/
theorem hasStationaryIncrements_comp_linear {d' : ℕ}
    (h : HasStationaryIncrements P f γ)
    (A : EuclideanSpace ℝ (Fin d') →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    HasStationaryIncrements P (fun y ω ↦ f (A y) ω) (fun u ↦ γ (A u)) where
  isProbabilityMeasure := h.isProbabilityMeasure
  memLp_sub s t := h.memLp_sub (A s) (A t)
  mean_sub s t := h.mean_sub (A s) (A t)
  sq_sub s t := by
    rw [h.sq_sub (A s) (A t), map_sub]

/-- Every integrable Yaglom stationary-increment field has spatially constant expectation. -/
theorem HasStationaryIncrements.integral_eq (h : HasStationaryIncrements P f γ)
    {s t : EuclideanSpace ℝ (Fin d)} (hs : Integrable (f s) P) (ht : Integrable (f t) P) :
    ∫ ω, f t ω ∂P = ∫ ω, f s ω ∂P := by
  have h0 := h.mean_sub s t
  rwa [integral_sub ht hs, sub_eq_zero] at h0

/-- Yaglom's representation of the structure function for second-order stationary fields:
if `f` has stationary increments `γ` and stationary covariance `cov[f s, f t; P] = C (t - s)`,
then `γ u = 2 * (C 0 - C u)`. -/
theorem yaglomStructure_eq_of_stationary
    {C : EuclideanSpace ℝ (Fin d) → ℝ}
    (hinc : HasStationaryIncrements P f γ)
    (hf_mem : ∀ x, MemLp (f x) 2 P)
    (hstat : ∀ s t, cov[f s, f t; P] = C (t - s))
    (u : EuclideanSpace ℝ (Fin d)) :
    γ u = 2 * (C 0 - C u) := by
  have : IsProbabilityMeasure P := hinc.isProbabilityMeasure
  have hcov_sq : γ u = cov[fun ω ↦ f u ω - f 0 ω, fun ω ↦ f u ω - f 0 ω; P] := by
    rw [covariance, hinc.mean_sub 0 u]
    simpa [sub_zero, sq] using (hinc.sq_sub 0 u).symm
  rw [hcov_sq, covariance_fun_sub_fun_sub (hf_mem u) (hf_mem 0) (hf_mem u) (hf_mem 0),
    covariance_comm (f u) (f 0), hstat u u, hstat 0 u, hstat 0 0]
  simp only [sub_self, sub_zero]
  ring

/-- Canonical linear Gaussian random field `f x ω = ⟪x, ω⟫` on `EuclideanSpace ℝ (Fin d)`
under `stdGaussian (EuclideanSpace ℝ (Fin d))`: it has Yaglom stationary increments with
isotropic quadratic structure function `γ u = ‖u‖ ^ 2`. -/
theorem hasStationaryIncrements_inner_stdGaussian (d : ℕ) :
    HasStationaryIncrements (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (fun x ω ↦ ⟪x, ω⟫) (fun u ↦ ‖u‖ ^ 2) where
  isProbabilityMeasure := inferInstance
  memLp_sub s t := by
    have heq : (fun ω : EuclideanSpace ℝ (Fin d) ↦ ⟪t, ω⟫ - ⟪s, ω⟫) = fun ω ↦ ⟪t - s, ω⟫ := by
      ext ω; rw [inner_sub_left]
    rw [heq]
    exact IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (innerSL ℝ (t - s)) 2 (by simp)
  mean_sub s t := by
    have heq : (fun ω : EuclideanSpace ℝ (Fin d) ↦ ⟪t, ω⟫ - ⟪s, ω⟫) = fun ω ↦ ⟪t - s, ω⟫ := by
      ext ω; rw [inner_sub_left]
    rw [heq]
    exact integral_strongDual_stdGaussian (innerSL ℝ (t - s))
  sq_sub s t := by
    have heq : (fun ω : EuclideanSpace ℝ (Fin d) ↦ (⟪t, ω⟫ - ⟪s, ω⟫) ^ 2) =
        fun ω ↦ ⟪t - s, ω⟫ * ⟪t - s, ω⟫ := by
      ext ω; rw [inner_sub_left, sq]
    rw [heq]
    have hmean : ∀ y : EuclideanSpace ℝ (Fin d),
        ∫ ω, ⟪y, ω⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 :=
      fun y ↦ integral_strongDual_stdGaussian (innerSL ℝ y)
    have hcov := covariance_inner_stdGaussian (d := d) id (t - s) (t - s)
    dsimp only [id_eq] at hcov
    rw [covariance_eq_integral_mul_of_mean_zero hmean (t - s) (t - s)] at hcov
    simpa [real_inner_self_eq_norm_sq] using hcov

/-- Adding a non-constant deterministic drift `m` (with `m s ≠ m t`) to an integrable
stationary-increment field destroys `HasStationaryIncrements`. -/
theorem not_hasStationaryIncrements_add_deterministic
    (hinc : HasStationaryIncrements P f γ) (hf_int : ∀ x, Integrable (f x) P)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {s t : EuclideanSpace ℝ (Fin d)} (hm : m s ≠ m t) :
    ¬ ∃ γ' : EuclideanSpace ℝ (Fin d) → ℝ,
      HasStationaryIncrements P (fun x ω ↦ f x ω + m x) γ' := by
  rintro ⟨γ', h'⟩
  have : IsProbabilityMeasure P := h'.isProbabilityMeasure
  have hmean_orig : ∫ ω, f t ω ∂P = ∫ ω, f s ω ∂P :=
    hinc.integral_eq (hf_int s) (hf_int t)
  have hmean_drift : ∫ ω, (f t ω + m t) ∂P = ∫ ω, (f s ω + m s) ∂P :=
    h'.integral_eq ((hf_int s).add (integrable_const _)) ((hf_int t).add (integrable_const _))
  rw [integral_add (hf_int t) (integrable_const _),
    integral_add (hf_int s) (integrable_const _), integral_const, integral_const,
    probReal_univ, one_smul, one_smul, hmean_orig] at hmean_drift
  exact hm (add_left_cancel hmean_drift).symm

/-- The function `ω ↦ Real.exp (ω ^ 2)` is not integrable under `gaussianReal 0 1`. -/
theorem not_integrable_exp_sq_gaussianReal :
    ¬ Integrable (fun ω : ℝ ↦ Real.exp (ω ^ 2)) (gaussianReal 0 1) := by
  intro hint
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
    at hint
  have hge : ∀ ω : ℝ,
      (Real.sqrt (2 * Real.pi))⁻¹ ≤ gaussianPDFReal 0 1 ω • Real.exp (ω ^ 2) := by
    intro ω
    simp only [smul_eq_mul, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, mul_assoc,
      ← Real.exp_add]
    refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
    have hsq : -(ω ^ 2) / 2 + ω ^ 2 = ω ^ 2 / 2 := by ring
    rw [hsq]
    positivity
  exact TauCeti.MeasureTheory.not_integrable_of_eventually_le_atTop
    (by positivity) (Filter.Eventually.of_forall hge) hint

/-- Under `P = gaussianReal 0 1`, the field `f x ω = x.ofLp 0 * Real.exp (ω ^ 2)` fails the
`L²` increment requirement and hence admits no stationary-increment structure function. -/
theorem not_hasStationaryIncrements_mul_exp_sq_gaussianReal (d : ℕ) :
    ¬ ∃ γ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
      HasStationaryIncrements (gaussianReal 0 1)
        (fun x (ω : ℝ) ↦ x.ofLp 0 * Real.exp (ω ^ 2)) γ := by
  rintro ⟨γ, hinc⟩
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  have hint' := (hinc.memLp_sub 0 e₀).integrable one_le_two
  have heq : (fun ω : ℝ ↦
      e₀.ofLp 0 * Real.exp (ω ^ 2) - (0 : EuclideanSpace ℝ (Fin (d + 1))).ofLp 0 *
        Real.exp (ω ^ 2)) = fun ω : ℝ ↦ Real.exp (ω ^ 2) := by
    ext ω
    simp [e₀]
  rw [heq] at hint'
  exact not_integrable_exp_sq_gaussianReal hint'

end StationaryIncrements

/-! ### Critical-Point Set and Multidimensional First-Moment Kac–Rice Density -/

section CriticalPointsAndDensity

variable {d : ℕ}

/-- The set of critical points of a real-valued function `f : EuclideanSpace ℝ (Fin d) → ℝ`
lying in `B : Set (EuclideanSpace ℝ (Fin d))`, defined as `{x ∈ B | fderiv ℝ f x = 0}`. -/
@[expose]
def criticalPointSet {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ B | fderiv ℝ f x = 0}

/-- Unfolding equation for `criticalPointSet`. -/
theorem criticalPointSet_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) :
    criticalPointSet f B = {x ∈ B | fderiv ℝ f x = 0} := rfl

/-- Membership characterization for `criticalPointSet`. -/
@[simp]
theorem mem_criticalPointSet_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ criticalPointSet f B ↔ x ∈ B ∧ fderiv ℝ f x = 0 := Iff.rfl

/-- The critical-point set over `∅` is empty. -/
@[simp]
theorem criticalPointSet_empty (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    criticalPointSet f ∅ = ∅ := by
  ext x; simp

/-- Monotonicity of `criticalPointSet` with respect to domain inclusion. -/
@[gcongr]
theorem criticalPointSet_mono {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {B₁ B₂ : Set (EuclideanSpace ℝ (Fin d))} (h : B₁ ⊆ B₂) :
    criticalPointSet f B₁ ⊆ criticalPointSet f B₂ :=
  fun _ hx ↦ ⟨h hx.1, hx.2⟩

/-- `criticalPointSet f B` is always a subset of `B`. -/
theorem criticalPointSet_subset (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) :
    criticalPointSet f B ⊆ B :=
  fun _ hx ↦ hx.1

/-- The cardinality `Set.ncard (criticalPointSet f B)` of critical points of `f` in `B`. -/
@[expose]
def criticalPointCount {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) : ℕ :=
  Set.ncard (criticalPointSet f B)

/-- Unfolding equation for `criticalPointCount`. -/
theorem criticalPointCount_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) :
    criticalPointCount f B = Set.ncard (criticalPointSet f B) := rfl

/-- The critical-point count over `∅` is `0`. -/
@[simp]
theorem criticalPointCount_empty (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    criticalPointCount f ∅ = 0 := by
  rw [criticalPointCount_def, criticalPointSet_empty, Set.ncard_empty]

/-- Monotonicity of `criticalPointCount` when the larger critical-point set is finite. -/
@[gcongr]
theorem criticalPointCount_mono {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {B₁ B₂ : Set (EuclideanSpace ℝ (Fin d))} (h : B₁ ⊆ B₂)
    (hfin : (criticalPointSet f B₂).Finite) :
    criticalPointCount f B₁ ≤ criticalPointCount f B₂ :=
  Set.ncard_le_ncard (criticalPointSet_mono h) hfin

/-- If `f` has no critical points in `B`, then `criticalPointCount f B = 0`. -/
theorem criticalPointCount_eq_zero_of_ne {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hne : ∀ x ∈ B, fderiv ℝ f x ≠ 0) :
    criticalPointCount f B = 0 := by
  have hemp : criticalPointSet f B = ∅ := by
    ext x
    simp only [mem_criticalPointSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact hne x
  rw [criticalPointCount_def, hemp, Set.ncard_empty]

/-- If `x₀` is the unique critical point of `f` in `B`, then `criticalPointCount f B = 1`. -/
theorem criticalPointCount_eq_one_of_unique {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ criticalPointSet f B) (huniq : ∀ x ∈ criticalPointSet f B, x = x₀) :
    criticalPointCount f B = 1 := by
  have hsing : criticalPointSet f B = {x₀} := by
    ext x
    exact ⟨fun hx ↦ Set.mem_singleton_iff.2 (huniq x hx),
      fun hx ↦ Set.mem_singleton_iff.1 hx ▸ hx₀⟩
  rw [criticalPointCount_def, hsing, Set.ncard_singleton]

private lemma fderiv_norm_sq_euclidean (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖t‖ ^ 2) x = (2 : ℕ) • innerSL ℝ x := by
  have hd : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖t‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ x) x := by
    simpa using (hasFDerivAt_id x).norm_sq
  exact hd.fderiv

/-- On `EuclideanSpace ℝ (Fin d)`, the Fréchet derivative of `t ↦ ‖t‖ ^ 2` vanishes at `x`
if and only if `x = 0`. -/
theorem fderiv_norm_sq_eq_zero_iff (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖t‖ ^ 2) x = 0 ↔ x = 0 := by
  rw [fderiv_norm_sq_euclidean]
  refine ⟨fun h0 ↦ ?_, fun hx ↦ by subst hx; simp⟩
  have hinner := DFunLike.congr_fun h0 x
  rw [smul_apply, zero_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    nsmul_eq_mul, Nat.cast_ofNat] at hinner
  rcases mul_eq_zero.1 hinner with h2 | hsq
  · norm_num at h2
  · exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)

/-- The critical-point set of `x ↦ ‖x‖ ^ 2` in `B` is `{0}` whenever `0 ∈ B`. -/
theorem criticalPointSet_norm_sq_of_mem {B : Set (EuclideanSpace ℝ (Fin d))} (h0 : 0 ∈ B) :
    criticalPointSet (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) B = {0} := by
  ext x
  simp only [mem_criticalPointSet_iff, fderiv_norm_sq_eq_zero_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, by rintro rfl; exact ⟨h0, rfl⟩⟩

/-- The critical-point set of `x ↦ ‖x‖ ^ 2` in `B` is empty whenever `0 ∉ B`. -/
theorem criticalPointSet_norm_sq_of_notMem {B : Set (EuclideanSpace ℝ (Fin d))} (h0 : 0 ∉ B) :
    criticalPointSet (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) B = ∅ := by
  ext x
  simp only [mem_criticalPointSet_iff, fderiv_norm_sq_eq_zero_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hxB hx0
  exact h0 (hx0 ▸ hxB)

/-- The critical-point count of `x ↦ ‖x‖ ^ 2` in `B` equals `1` whenever `0 ∈ B`. -/
theorem criticalPointCount_norm_sq_of_mem {B : Set (EuclideanSpace ℝ (Fin d))} (h0 : 0 ∈ B) :
    criticalPointCount (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) B = 1 := by
  rw [criticalPointCount_def, criticalPointSet_norm_sq_of_mem h0, Set.ncard_singleton]

/-- The critical-point count of `x ↦ ‖x‖ ^ 2` in `B` equals `0` whenever `0 ∉ B`. -/
theorem criticalPointCount_norm_sq_of_notMem {B : Set (EuclideanSpace ℝ (Fin d))} (h0 : 0 ∉ B) :
    criticalPointCount (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) B = 0 := by
  rw [criticalPointCount_def, criticalPointSet_norm_sq_of_notMem h0, Set.ncard_empty]

/-- The multidimensional first-moment Kac–Rice critical-point density
`ρ_d = (2π)^{-d/2} (det covGrad)^{-1/2} · condAbsDetHess`, where `covGrad` is the `d × d`
gradient covariance matrix and `condAbsDetHess` is the conditional expectation of `|det ∇²f(x)|`
given `∇f(x) = 0`. -/
@[expose]
def multidimKacRiceDensity (d : ℕ) (covGrad : Matrix (Fin d) (Fin d) ℝ)
    (condAbsDetHess : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sqrt covGrad.det)⁻¹ * condAbsDetHess

/-- Unfolding equation for `multidimKacRiceDensity`. -/
theorem multidimKacRiceDensity_def (d : ℕ) (covGrad : Matrix (Fin d) (Fin d) ℝ)
    (condAbsDetHess : ℝ) :
    multidimKacRiceDensity d covGrad condAbsDetHess =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sqrt covGrad.det)⁻¹ * condAbsDetHess := rfl

/-- Nonnegativity of `multidimKacRiceDensity` whenever `0 ≤ condAbsDetHess`. -/
theorem multidimKacRiceDensity_nonneg (d : ℕ) (covGrad : Matrix (Fin d) (Fin d) ℝ)
    {condAbsDetHess : ℝ} (hcond : 0 ≤ condAbsDetHess) :
    0 ≤ multidimKacRiceDensity d covGrad condAbsDetHess := by
  rw [multidimKacRiceDensity_def]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (inv_nonneg.2 (Real.sqrt_nonneg _))) hcond

/-- Strict positivity of `multidimKacRiceDensity` when `0 < covGrad.det` and
`0 < condAbsDetHess`. -/
theorem multidimKacRiceDensity_pos (d : ℕ) {covGrad : Matrix (Fin d) (Fin d) ℝ}
    {condAbsDetHess : ℝ} (hdet : 0 < covGrad.det) (hcond : 0 < condAbsDetHess) :
    0 < multidimKacRiceDensity d covGrad condAbsDetHess := by
  rw [multidimKacRiceDensity_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (inv_pos.2 (Real.sqrt_pos.2 hdet))) hcond

/-- Exact one-dimensional specialization (`d = 1`) of `multidimKacRiceDensity` to
`ProbabilityTheory.kacRiceDensity1`: for a 1D covariance kernel `r` at `s` with `0 < r s s`
and `0 < (kacCovPair r s).det`, taking the `1 × 1` covariance `covGrad = Matrix.of fun _ _ ↦ r s s`
and conditional folded-normal expectation recovers `kacRiceDensity1 r s` identically. -/
theorem multidimKacRiceDensity_one_eq_kacRiceDensity1 {r : ℝ → ℝ → ℝ} {s : ℝ}
    (hr : 0 < r s s) (hdet : 0 < (kacCovPair r s).det) :
    multidimKacRiceDensity 1 (Matrix.of fun (_ _ : Fin 1) ↦ r s s)
      ((√(2 * Real.pi * kacCondVar r s))⁻¹ *
        ∫ y : ℝ, |y| * Real.exp (-(y ^ 2) / (2 * kacCondVar r s))) =
      kacRiceDensity1 r s := by
  have hdet1 : (Matrix.of fun (_ _ : Fin 1) ↦ r s s).det = r s s := by
    rw [Matrix.det_fin_one]; rfl
  have hrpow : (2 * Real.pi) ^ (-(1 : ℕ) / (2 : ℝ)) = (√(2 * Real.pi))⁻¹ := by
    rw [Nat.cast_one, neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  have hsqrt_prod :
      √(2 * Real.pi) * √(r s s) * √(2 * Real.pi * kacCondVar r s) =
        2 * Real.pi * √((kacCovPair r s).det) := by
    rw [kacCondVar_eq_det_div hr.ne',
      Real.sqrt_mul (by positivity) ((kacCovPair r s).det / r s s),
      Real.sqrt_div hdet.le]
    have hsr : √(r s s) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
    have h1 :
        √(2 * Real.pi) * √(r s s) * (√(2 * Real.pi) * (√((kacCovPair r s).det) / √(r s s))) =
          (√(2 * Real.pi) * √(2 * Real.pi)) * √((kacCovPair r s).det) := by
      field_simp [hsr]
    rw [h1, Real.mul_self_sqrt (by positivity)]
  rw [multidimKacRiceDensity_def, kacRiceDensity1_def, hdet1, hrpow]
  have hinv :
      (√(2 * Real.pi))⁻¹ * (√(r s s))⁻¹ * (√(2 * Real.pi * kacCondVar r s))⁻¹ =
        (2 * Real.pi * √((kacCovPair r s).det))⁻¹ := by
    rw [← mul_inv, ← mul_inv, hsqrt_prod]
  calc
    (√(2 * Real.pi))⁻¹ * (√(r s s))⁻¹ *
        ((√(2 * Real.pi * kacCondVar r s))⁻¹ *
          ∫ y : ℝ, |y| * Real.exp (-(y ^ 2) / (2 * kacCondVar r s)))
      = ((√(2 * Real.pi))⁻¹ * (√(r s s))⁻¹ * (√(2 * Real.pi * kacCondVar r s))⁻¹) *
          ∫ y : ℝ, |y| * Real.exp (-(y ^ 2) / (2 * kacCondVar r s)) := by ring
    _ = (2 * Real.pi * √((kacCovPair r s).det))⁻¹ *
          ∫ y : ℝ, |y| * Real.exp (-(y ^ 2) / (2 * kacCondVar r s)) := by rw [hinv]

/-- Closed-form one-dimensional specialization of `multidimKacRiceDensity` using the folded-normal
expectation `√(2 * kacCondVar r s / Real.pi)`. -/
theorem multidimKacRiceDensity_one_eq_kacRiceDensity1_of_closedForm {r : ℝ → ℝ → ℝ} {s : ℝ}
    (hr : 0 < r s s) (hdet : 0 < (kacCovPair r s).det) :
    multidimKacRiceDensity 1 (Matrix.of fun (_ _ : Fin 1) ↦ r s s)
      (√(2 * kacCondVar r s / Real.pi)) =
      kacRiceDensity1 r s := by
  have hdet1 : (Matrix.of fun (_ _ : Fin 1) ↦ r s s).det = r s s := by
    rw [Matrix.det_fin_one]; rfl
  have hrpow : (2 * Real.pi) ^ (-(1 : ℕ) / (2 : ℝ)) = (√(2 * Real.pi))⁻¹ := by
    rw [Nat.cast_one, neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  rw [multidimKacRiceDensity_def, hdet1, hrpow, kacRiceDensity1_eq hr hdet,
    kacCondVar_eq_det_div hr.ne']
  have hs2 : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul zero_le_two Real.pi
  have hsnum : √(2 * ((kacCovPair r s).det / r s s) / Real.pi) =
      √2 * √((kacCovPair r s).det) / (√(r s s) * √Real.pi) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_div hdet.le]
    ring
  rw [hs2, hsnum]
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hsr : √(r s s) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  calc
    (√2 * √Real.pi)⁻¹ * (√(r s s))⁻¹ *
        (√2 * √((kacCovPair r s).det) / (√(r s s) * √Real.pi))
      = √((kacCovPair r s).det) / ((√Real.pi * √Real.pi) * (√(r s s) * √(r s s))) := by
        field_simp [h2, hpi, hsr]
    _ = √((kacCovPair r s).det) / (Real.pi * r s s) := by
        rw [Real.mul_self_sqrt Real.pi_pos.le, Real.mul_self_sqrt hr.le]

end CriticalPointsAndDensity

/-! ### Non-Degenerate Positive and Negative Benchmark Examples -/

section Examples

-- Non-vacuity check: in dimension `d = 2`, `f x ω = ⟪x, ω⟫` under `stdGaussian` is a
-- nontrivial Gaussian random field with Yaglom stationary increments `γ u = ‖u‖ ^ 2`.
example :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (f : EuclideanSpace ℝ (Fin 2) → Ω → ℝ) (γ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsProbabilityMeasure P ∧ IsGaussianRandomField f P ∧
        HasStationaryIncrements P f γ ∧ γ ≠ 0 ∧
        0 < cov[f (EuclideanSpace.single 0 1), f (EuclideanSpace.single 0 1); P] := by
  let Ω := EuclideanSpace ℝ (Fin 2)
  let P : Measure Ω := stdGaussian Ω
  let f : EuclideanSpace ℝ (Fin 2) → Ω → ℝ := fun x ω ↦ ⟪x, ω⟫
  let γ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ ‖u‖ ^ 2
  refine ⟨Ω, inferInstance, inferInstance, P, f, γ, inferInstance,
    isGaussianRandomField_inner_stdGaussian id,
    hasStationaryIncrements_inner_stdGaussian 2, ?_, ?_⟩
  · intro h0
    have heval := congrFun h0 (EuclideanSpace.single 0 (1 : ℝ))
    simp [γ] at heval
  · have hcov := covariance_inner_stdGaussian (d := 2) id
      (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 0 (1 : ℝ))
    dsimp only [id_eq] at hcov
    rw [hcov]
    simp

-- Positive benchmark for `criticalPointSet`, `criticalPointCount`, and `multidimKacRiceDensity`
-- on `EuclideanSpace ℝ (Fin 2)` for `f x = ‖x‖ ^ 2` inside `Metric.closedBall 0 1`.
example :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    criticalPointSet f B = {0} ∧ criticalPointCount f B = 1 ∧
      0 < multidimKacRiceDensity 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) 4 :=
  ⟨criticalPointSet_norm_sq_of_mem (Metric.mem_closedBall_self zero_le_one),
    criticalPointCount_norm_sq_of_mem (Metric.mem_closedBall_self zero_le_one),
    multidimKacRiceDensity_pos 2 (by simp) (by norm_num)⟩

-- Sharpness check: adding deterministic quadratic drift `‖x‖ ^ 2` preserves Gaussianity while
-- destroying `HasStationaryIncrements`.
example :
    let Ω := EuclideanSpace ℝ (Fin 2)
    let P : Measure Ω := stdGaussian Ω
    let f : EuclideanSpace ℝ (Fin 2) → Ω → ℝ := fun x ω ↦ ⟪x, ω⟫ + ‖x‖ ^ 2
    IsProbabilityMeasure P ∧ IsGaussianRandomField f P ∧
      ¬ ∃ γ : EuclideanSpace ℝ (Fin 2) → ℝ, HasStationaryIncrements P f γ := by
  let Ω := EuclideanSpace ℝ (Fin 2)
  let P : Measure Ω := stdGaussian Ω
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hm : (‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ≠ ‖e₀‖ ^ 2 := by simp [e₀]
  refine ⟨inferInstance,
    (isGaussianRandomField_inner_stdGaussian id).add_deterministic (fun x ↦ ‖x‖ ^ 2),
    not_hasStationaryIncrements_add_deterministic (hasStationaryIncrements_inner_stdGaussian 2)
      (fun x ↦ (isGaussianRandomField_inner_stdGaussian id).integrable x) hm⟩

-- Sharpness check: `L²` increment integrability cannot be omitted from `HasStationaryIncrements`.
example :
    let P : Measure ℝ := gaussianReal 0 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x ω ↦ x.ofLp 0 * Real.exp (ω ^ 2)
    IsProbabilityMeasure P ∧
      ¬ ∃ γ : EuclideanSpace ℝ (Fin 1) → ℝ, HasStationaryIncrements P f γ :=
  ⟨inferInstance, not_hasStationaryIncrements_mul_exp_sq_gaussianReal 0⟩

-- Localization check: on a ball excluding `0`, `x ↦ ‖x‖ ^ 2` has zero critical points locally
-- even though its global critical-point count is `1`.
example :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (EuclideanSpace.single 0 (3 : ℝ)) 1
    criticalPointSet f B = ∅ ∧ criticalPointCount f B = 0 ∧
      criticalPointCount f Set.univ = 1 := by
  have hnot : (0 : EuclideanSpace ℝ (Fin 2)) ∉
      Metric.closedBall (EuclideanSpace.single 0 (3 : ℝ)) 1 := by
    intro hmem
    have hdist := Metric.mem_closedBall.1 hmem
    simp [dist_zero_left] at hdist
  exact ⟨criticalPointSet_norm_sq_of_notMem hnot,
    criticalPointCount_norm_sq_of_notMem hnot,
    criticalPointCount_norm_sq_of_mem (Set.mem_univ 0)⟩

end Examples

end PaperLib.ProbabilityTheory

end
