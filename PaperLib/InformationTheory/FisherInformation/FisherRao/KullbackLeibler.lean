module

public import PaperLib.InformationTheory.FisherInformation.FisherRao.Simplex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Kullback–Leibler Divergence and Fisher–Rao Gradients on the Open Simplex

This module develops the Kullback–Leibler divergence
`PaperLib.InformationTheory.PositiveSimplex.klDivSimplex`, Shannon entropy
`PaperLib.InformationTheory.PositiveSimplex.shannonEntropySimplex`, and cross-entropy
`PaperLib.InformationTheory.PositiveSimplex.crossEntropySimplex` on the open probability simplex
`PaperLib.InformationTheory.PositiveSimplex X` over a nonempty finite sample space `X`.

It bridges `klDivSimplex` to Mathlib's measure-theoretic relative entropy `InformationTheory.klDiv`
via `TauCeti.klDiv_eq_ofReal_sum_log_singleton`, proves Gibbs' non-negativity and definiteness
inequalities, establishes the data processing inequality under surjective pushforwards
`PaperLib.InformationTheory.PositiveSimplex.pushforward`, proves real analyticity and computes the
exact ambient and submanifold Fisher–Rao gradients and stationarity criteria in both arguments.

## Main definitions

* `PaperLib.InformationTheory.PositiveSimplex.klDivSimplex`: the Kullback–Leibler divergence
  `∑ x, q x * Real.log (q x / p x)`.
* `PaperLib.InformationTheory.PositiveSimplex.shannonEntropySimplex`: the Shannon entropy
  `-∑ x, q x * Real.log (q x)`.
* `PaperLib.InformationTheory.PositiveSimplex.crossEntropySimplex`: the cross-entropy
  `-∑ x, q x * Real.log (p x)`.
* `PaperLib.InformationTheory.PositiveSimplex.pushforward`: marginalization / pushforward of a
  strictly positive distribution along a surjection `f : X → Y`.

## Main results

* `PaperLib.InformationTheory.PositiveSimplex.klDivSimplex_eq_crossEntropy_sub_shannonEntropy`:
  cross-entropy decomposition `D(q ‖ p) = H(q, p) - H(q)`.
* `PaperLib.InformationTheory.PositiveSimplex.ofReal_klDivSimplex_eq_klDiv`: measure-theoretic
  bridge `ENNReal.ofReal (klDivSimplex q p) = klDiv q.toMeasure p.toMeasure`.
* `PaperLib.InformationTheory.PositiveSimplex.klDivSimplex_nonneg`,
  `PaperLib.InformationTheory.PositiveSimplex.klDivSimplex_eq_zero_iff`,
  `PaperLib.InformationTheory.PositiveSimplex.shannonEntropySimplex_nonneg`: Gibbs' inequality, zero
  characterization, and non-negativity of Shannon entropy.
* `PaperLib.InformationTheory.PositiveSimplex.klDivSimplex_pushforward_le`: data processing
  inequality under surjective coarse-grainings.
* `PaperLib.InformationTheory.PositiveSimplex.contMDiff_klDivSimplex_right`,
  `PaperLib.InformationTheory.PositiveSimplex.contMDiff_klDivSimplex_left`,
  `PaperLib.InformationTheory.PositiveSimplex.mvfderiv_klDivSimplex_right`,
  `PaperLib.InformationTheory.PositiveSimplex.mvfderiv_klDivSimplex_left`,
  `PaperLib.InformationTheory.PositiveSimplex.mgradient_klDivSimplex_right`,
  `PaperLib.InformationTheory.PositiveSimplex.mgradient_klDivSimplex_left`: real analyticity,
  directional derivatives, and exact ambient Fisher–Rao gradients in both arguments.
* `PaperLib.InformationTheory.PositiveSimplex.modelGradient_klDivSimplex_right`,
  `PaperLib.InformationTheory.PositiveSimplex.modelGradient_klDivSimplex_right_eq_zero_iff`,
  `PaperLib.InformationTheory.PositiveSimplex.modelGradient_klDivSimplex_left`,
  `PaperLib.InformationTheory.PositiveSimplex.modelGradient_klDivSimplex_left_eq_zero_iff`:
  intrinsic submanifold Fisher–Rao gradients and first-order stationarity characterizations.

## References

* S. Kullback and R. A. Leibler, *On Information and Sufficiency*, Ann. Math. Statist. 22 (1951),
  79–86 (DOI: 10.1214/aoms/1177729694).
* S. Amari and H. Nagaoka, *Methods of Information Geometry*, Translations of Mathematical
  Monographs, vol. 191, American Mathematical Society, 2007 (DOI: 10.1090/mmono/191).
* S. Amari, *Information Geometry and Its Applications*, Applied Mathematical Sciences, vol. 194,
  Springer, 2016 (DOI: 10.1007/978-4-431-55978-8).
* N. Ay, J. Jost, H. V. Lê, and L. J. Schwachhöfer, *Information Geometry*, Ergebnisse der
  Mathematik und ihrer Grenzgebiete, vol. 64, Springer, 2017 (DOI: 10.1007/978-3-319-56478-4).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience, 2006
  (DOI: 10.1002/047174882x, ISBN: 978-0-471-24195-9).
-/

public section

open Bundle Function Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

namespace PaperLib.InformationTheory.PositiveSimplex

variable {X : Type*} [Fintype X] [Nonempty X]

/-! ### Kullback–Leibler divergence, Shannon entropy, and cross-entropy -/

section DivergenceDefs

/-- The Kullback–Leibler divergence (relative entropy) `∑ x, q x * Real.log (q x / p x)` of `q`
with respect to `p` on `PositiveSimplex X`. -/
@[expose] def klDivSimplex (q p : PositiveSimplex X) : ℝ :=
  ∑ x : X, q x * Real.log (q x / p x)

/-- Definition of `klDivSimplex` as a finite sum over `X`. -/
theorem klDivSimplex_def (q p : PositiveSimplex X) :
    klDivSimplex q p = ∑ x : X, q x * Real.log (q x / p x) :=
  rfl

/-- The Shannon entropy `-∑ x, q x * Real.log (q x)` of `q : PositiveSimplex X`. -/
@[expose] def shannonEntropySimplex (q : PositiveSimplex X) : ℝ :=
  -∑ x : X, q x * Real.log (q x)

/-- Definition of `shannonEntropySimplex` as a negated finite sum over `X`. -/
theorem shannonEntropySimplex_def (q : PositiveSimplex X) :
    shannonEntropySimplex q = -∑ x : X, q x * Real.log (q x) :=
  rfl

/-- The cross-entropy `-∑ x, q x * Real.log (p x)` of `q` relative to `p` on
`PositiveSimplex X`. -/
@[expose] def crossEntropySimplex (q p : PositiveSimplex X) : ℝ :=
  -∑ x : X, q x * Real.log (p x)

/-- Definition of `crossEntropySimplex` as a negated finite sum over `X`. -/
theorem crossEntropySimplex_def (q p : PositiveSimplex X) :
    crossEntropySimplex q p = -∑ x : X, q x * Real.log (p x) :=
  rfl

/-- Cross-entropy decomposition
`klDivSimplex q p = crossEntropySimplex q p - shannonEntropySimplex q`. -/
theorem klDivSimplex_eq_crossEntropy_sub_shannonEntropy (q p : PositiveSimplex X) :
    klDivSimplex q p = crossEntropySimplex q p - shannonEntropySimplex q := by
  rw [klDivSimplex_def, crossEntropySimplex_def, shannonEntropySimplex_def]
  have hterm : (∑ x : X, q x * Real.log (q x / p x)) =
      ∑ x : X, (q x * Real.log (q x) - q x * Real.log (p x)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.log_div (q.pos x).ne' (p.pos x).ne', mul_sub]
  rw [hterm, Finset.sum_sub_distrib]
  ring

end DivergenceDefs

/-! ### Measure bridge and Gibbs' inequality -/

section GibbsBridge

private instance instIsProbabilityMeasureToMeasure [MeasurableSpace X] (p : PositiveSimplex X) :
    IsProbabilityMeasure p.toMeasure :=
  PMF.toMeasure.isProbabilityMeasure p.toPMF

private theorem toMeasure_singleton [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PositiveSimplex X) (x : X) :
    p.toMeasure {x} = ENNReal.ofReal (p x) :=
  (p.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x)).trans (p.toPMF_apply x)

private theorem toMeasure_real_singleton [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PositiveSimplex X) (x : X) :
    p.toMeasure.real {x} = p x := by
  rw [Measure.real, toMeasure_singleton, ENNReal.toReal_ofReal (p.pos x).le]

/-- Bridge between `klDivSimplex` on `PositiveSimplex X` and Mathlib's measure-theoretic
`InformationTheory.klDiv` on `q.toMeasure` and `p.toMeasure`. -/
theorem ofReal_klDivSimplex_eq_klDiv [MeasurableSpace X] [MeasurableSingletonClass X]
    (q p : PositiveSimplex X) :
    ENNReal.ofReal (klDivSimplex q p) =
      _root_.InformationTheory.klDiv q.toMeasure p.toMeasure := by
  have hp_ne : ∀ x : X, p.toMeasure {x} ≠ 0 := fun x ↦ by
    rw [toMeasure_singleton]
    exact (ENNReal.ofReal_pos.2 (p.pos x)).ne'
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hp_ne]
  have hp_univ : p.toMeasure.real Set.univ = 1 := by
    simp [Measure.real]
  have hq_univ : q.toMeasure.real Set.univ = 1 := by
    simp [Measure.real]
  rw [hp_univ, hq_univ, add_sub_cancel_right]
  congr 1
  rw [klDivSimplex_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toMeasure_real_singleton, toMeasure_real_singleton]

/-- Gibbs' inequality: `klDivSimplex q p` is nonnegative for all `q, p : PositiveSimplex X`. -/
theorem klDivSimplex_nonneg (q p : PositiveSimplex X) : 0 ≤ klDivSimplex q p := by
  have hpoint : ∀ x : X, q x - p x ≤ q x * Real.log (q x / p x) := fun x ↦ by
    have hlog : 1 - (q x / p x)⁻¹ ≤ Real.log (q x / p x) :=
      Real.one_sub_inv_le_log_of_pos (div_pos (q.pos x) (p.pos x))
    have hmul := mul_le_mul_of_nonneg_left hlog (q.pos x).le
    have hid : q x * (1 - (q x / p x)⁻¹) = q x - p x := by
      have hq : q x ≠ 0 := (q.pos x).ne'
      field_simp
    rwa [hid] at hmul
  have hsum : ∑ x : X, (q x - p x) ≤ ∑ x : X, q x * Real.log (q x / p x) :=
    Finset.sum_le_sum fun x _ ↦ hpoint x
  rw [Finset.sum_sub_distrib, q.sum_eq_one, p.sum_eq_one, sub_self, ← klDivSimplex_def] at hsum
  exact hsum

/-- The Kullback–Leibler divergence of a distribution with itself vanishes. -/
@[simp]
theorem klDivSimplex_self (p : PositiveSimplex X) : klDivSimplex p p = 0 := by
  simp [klDivSimplex_def, div_self (p.pos _).ne']

/-- Definiteness of `klDivSimplex`: `klDivSimplex q p = 0` if and only if `q = p`. -/
@[simp]
theorem klDivSimplex_eq_zero_iff (q p : PositiveSimplex X) : klDivSimplex q p = 0 ↔ q = p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ klDivSimplex_self p⟩
  have hnonneg : ∀ x ∈ (Finset.univ : Finset X),
      0 ≤ q x * Real.log (q x / p x) - (q x - p x) := fun x _ ↦ by
    have hlog : 1 - (q x / p x)⁻¹ ≤ Real.log (q x / p x) :=
      Real.one_sub_inv_le_log_of_pos (div_pos (q.pos x) (p.pos x))
    have hmul := mul_le_mul_of_nonneg_left hlog (q.pos x).le
    have hq : q x ≠ 0 := (q.pos x).ne'
    have hid : q x * (1 - (q x / p x)⁻¹) = q x - p x := by field_simp
    linarith
  have hsum_zero : ∑ x ∈ (Finset.univ : Finset X),
      (q x * Real.log (q x / p x) - (q x - p x)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← klDivSimplex_def, h, q.sum_eq_one,
      p.sum_eq_one, sub_self, sub_zero]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum_zero
  ext x
  by_contra hne
  have hratio_ne : p x / q x ≠ 1 := by
    intro hr
    exact hne ((div_eq_one_iff_eq (q.pos x).ne').1 hr).symm
  have hlt : Real.log (p x / q x) < p x / q x - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos (p.pos x) (q.pos x)) hratio_ne
  have hmul_lt := mul_lt_mul_of_pos_left hlt (q.pos x)
  have hq : q x ≠ 0 := (q.pos x).ne'
  have hp : p x ≠ 0 := (p.pos x).ne'
  have hlog_inv : Real.log (p x / q x) = -Real.log (q x / p x) := by
    rw [← inv_div (q x) (p x), Real.log_inv]
  have hid : q x * (p x / q x - 1) = p x - q x := by field_simp
  rw [hlog_inv, hid] at hmul_lt
  have hmem := hzero x (Finset.mem_univ x)
  linarith

/-- Shannon entropy is bounded above by cross-entropy: `H(q) ≤ H(q, p)`. -/
theorem shannonEntropySimplex_le_crossEntropySimplex (q p : PositiveSimplex X) :
    shannonEntropySimplex q ≤ crossEntropySimplex q p :=
  sub_nonneg.1 (klDivSimplex_eq_crossEntropy_sub_shannonEntropy q p ▸ klDivSimplex_nonneg q p)

/-- The sum `∑ x, q x * Real.log (q x)` is nonpositive on `PositiveSimplex X`. -/
theorem sum_mul_log_nonpos (q : PositiveSimplex X) : ∑ x : X, q x * Real.log (q x) ≤ 0 := by
  refine Finset.sum_nonpos fun x _ ↦ ?_
  have hle : q x ≤ 1 := by
    have hsingle := Finset.single_le_sum (f := fun y : X ↦ q y)
      (fun y _ ↦ (q.pos y).le) (Finset.mem_univ x)
    rwa [q.sum_eq_one] at hsingle
  exact mul_nonpos_of_nonneg_of_nonpos (q.pos x).le (Real.log_nonpos (q.pos x).le hle)

/-- Shannon entropy is nonnegative on `PositiveSimplex X`. -/
theorem shannonEntropySimplex_nonneg (q : PositiveSimplex X) : 0 ≤ shannonEntropySimplex q :=
  neg_nonneg.2 (sum_mul_log_nonpos q)

end GibbsBridge

/-! ### Pushforward marginalization and data processing -/

section Pushforward

/-- Pushforward (marginalization) of `p : PositiveSimplex X` along a surjection `f : X → Y`,
summing probabilities over each fiber `f ⁻¹' {y}`. -/
@[expose] def pushforward {Y : Type*} [Fintype Y] [Nonempty Y]
    (f : X → Y) (hf : Function.Surjective f) (p : PositiveSimplex X) : PositiveSimplex Y :=
  let _ := Classical.decEq Y
  mk (fun y ↦ ∑ x with f x = y, p x)
    (fun y ↦ by
      obtain ⟨x₀, rfl⟩ := hf y
      have hx₀ : x₀ ∈ Finset.univ.filter (fun x ↦ f x = f x₀) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ x₀, rfl⟩
      exact lt_of_lt_of_le (p.pos x₀)
        (Finset.single_le_sum (fun x _ ↦ (p.pos x).le) hx₀))
    (by
      rw [Finset.sum_fiberwise]
      exact p.sum_eq_one)

/-- Coordinate evaluation of a pushforward distribution on `PositiveSimplex Y`. -/
@[simp]
theorem pushforward_apply {Y : Type*} [Fintype Y] [Nonempty Y]
    (f : X → Y) (hf : Function.Surjective f) (p : PositiveSimplex X) (y : Y) :
    let _ := Classical.decEq Y
    pushforward f hf p y = ∑ x with f x = y, p x := by
  intro _
  rw [pushforward, coe_mk]

/-- The measure associated to `pushforward f hf p` is the pushforward measure
`p.toMeasure.map f`. -/
theorem toMeasure_pushforward {Y : Type*} [Fintype Y] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (f : X → Y) (hf : Function.Surjective f) (p : PositiveSimplex X) :
    (pushforward f hf p).toMeasure = p.toMeasure.map f := by
  classical
  have hpmf : (pushforward f hf p).toPMF = p.toPMF.map f := by
    ext y
    rw [toPMF_apply, pushforward_apply, PMF.map_apply, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (p.pos x).le), Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [toPMF_apply, @eq_comm Y y (f x)]
  have hf_meas : Measurable f := fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet
  exact (congrArg PMF.toMeasure hpmf).trans (PMF.toMeasure_map f p.toPMF hf_meas).symm

/-- Data processing inequality on `PositiveSimplex`: coarse-graining by a surjection `f : X → Y`
cannot increase Kullback–Leibler divergence. -/
theorem klDivSimplex_pushforward_le {Y : Type*} [Fintype Y] [Nonempty Y]
    (f : X → Y) (hf : Function.Surjective f) (q p : PositiveSimplex X) :
    klDivSimplex (pushforward f hf q) (pushforward f hf p) ≤ klDivSimplex q p := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have hf_meas : Measurable f := fun _ _ ↦ trivial
  have hle : ENNReal.ofReal (klDivSimplex (pushforward f hf q) (pushforward f hf p)) ≤
      ENNReal.ofReal (klDivSimplex q p) := by
    rw [ofReal_klDivSimplex_eq_klDiv, ofReal_klDivSimplex_eq_klDiv,
      toMeasure_pushforward f hf q, toMeasure_pushforward f hf p]
    exact _root_.InformationTheory.klDiv_map_le q.toMeasure p.toMeasure hf_meas
  exact (ENNReal.ofReal_le_ofReal_iff (klDivSimplex_nonneg q p)).1 hle

end Pushforward

/-! ### Smoothness, differentials, and Fisher–Rao gradients -/

section SmoothnessAndGradients

private theorem contMDiffAt_klTerm_right (q p : PositiveSimplex X) (x : X) :
    ContMDiffAt (simplexModel X) 𝓘(ℝ) ω
      (fun p' : PositiveSimplex X ↦ q x * Real.log (q x / p' x)) p := by
  have hdiv : ContDiffAt ℝ ω (fun t : ℝ ↦ q x / t) (p x) :=
    contDiffAt_const.div contDiffAt_id (p.pos x).ne'
  have hscalar : ContDiffAt ℝ ω (fun t : ℝ ↦ q x * Real.log (q x / t)) (p x) :=
    (contDiffAt_const (c := q x)).mul (hdiv.log (div_pos (q.pos x) (p.pos x)).ne')
  exact ContMDiffAt.comp (g := fun t : ℝ ↦ q x * Real.log (q x / t))
    (f := fun p' : PositiveSimplex X ↦ p' x) p hscalar.contMDiffAt (contMDiff_apply x p)

private theorem contMDiffAt_klTerm_left (q p : PositiveSimplex X) (x : X) :
    ContMDiffAt (simplexModel X) 𝓘(ℝ) ω
      (fun q' : PositiveSimplex X ↦ q' x * Real.log (q' x / p x)) q := by
  have hdiv : ContDiffAt ℝ ω (fun t : ℝ ↦ t / p x) (q x) :=
    contDiffAt_id.div_const (p x)
  have hscalar : ContDiffAt ℝ ω (fun t : ℝ ↦ t * Real.log (t / p x)) (q x) :=
    contDiffAt_id.mul (hdiv.log (div_pos (q.pos x) (p.pos x)).ne')
  exact hscalar.contMDiffAt.comp q (contMDiff_apply x q)

/-- With the first argument `q` fixed, `p ↦ klDivSimplex q p` is real analytic on
`PositiveSimplex X`. -/
theorem contMDiff_klDivSimplex_right (q : PositiveSimplex X) :
    ContMDiff (simplexModel X) 𝓘(ℝ) ω (fun p : PositiveSimplex X ↦ klDivSimplex q p) := by
  simpa only [klDivSimplex_def] using
    ContMDiff.sum fun x _ p ↦ contMDiffAt_klTerm_right q p x

/-- With the second argument `p` fixed, `q ↦ klDivSimplex q p` is real analytic on
`PositiveSimplex X`. -/
theorem contMDiff_klDivSimplex_left (p : PositiveSimplex X) :
    ContMDiff (simplexModel X) 𝓘(ℝ) ω (fun q : PositiveSimplex X ↦ klDivSimplex q p) := by
  simpa only [klDivSimplex_def] using
    ContMDiff.sum fun x _ q ↦ contMDiffAt_klTerm_left q p x

/-- Directional derivative of `p' ↦ klDivSimplex q p'` at `p` along `A`. -/
theorem mvfderiv_klDivSimplex_right (q p : PositiveSimplex X)
    (A : TangentSpace (simplexModel X) p) :
    mvfderiv (simplexModel X) (fun p' ↦ klDivSimplex q p') p A =
      -∑ x : X, (q x / p x) * A.1 x := by
  have hterm_md : ∀ x ∈ (Finset.univ : Finset X),
      MDifferentiableAt (simplexModel X) 𝓘(ℝ)
        (fun p' : PositiveSimplex X ↦ q x * Real.log (q x / p' x)) p :=
    fun x _ ↦ (contMDiffAt_klTerm_right q p x).mdifferentiableAt (by simp)
  have hfun : (fun p' : PositiveSimplex X ↦ klDivSimplex q p') =
      fun p' : PositiveSimplex X ↦ ∑ x : X, q x * Real.log (q x / p' x) := rfl
  rw [hfun, TauCeti.mvfderiv_fun_sum hterm_md, sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  let φ : ℝ → ℝ := fun t ↦ q x * Real.log (q x / t)
  have hdiv : HasDerivAt (fun t : ℝ ↦ q x / t) (-(q x) / (p x) ^ 2) (p x) := by
    convert (hasDerivAt_inv (p.pos x).ne').const_mul (q x) using 1
    · ext t
      rw [div_eq_mul_inv]
    · ring
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (q x / t))
      ((-(q x) / (p x) ^ 2) / (q x / p x)) (p x) :=
    hdiv.log (div_pos (q.pos x) (p.pos x)).ne'
  have hφ : HasDerivAt φ (-(q x / p x)) (p x) := by
    have hcomp := hlog.const_mul (q x)
    have hq : q x ≠ 0 := (q.pos x).ne'
    have hp : p x ≠ 0 := (p.pos x).ne'
    have hcoef : q x * ((-(q x) / (p x) ^ 2) / (q x / p x)) = -(q x / p x) := by
      field_simp
    rwa [hcoef] at hcomp
  have hcoord_md : MDifferentiableAt (simplexModel X) 𝓘(ℝ)
      (fun p' : PositiveSimplex X ↦ p' x) p :=
    (contMDiff_apply x p).mdifferentiableAt (by simp)
  have hcomp_eq : (fun p' : PositiveSimplex X ↦ q x * Real.log (q x / p' x)) =
      φ ∘ (fun p' : PositiveSimplex X ↦ p' x) := rfl
  rw [hcomp_eq, TauCeti.mvfderiv_scalar_comp hcoord_md hφ.differentiableAt, hφ.deriv,
    smul_apply, smul_eq_mul, mvfderiv_apply_eq_mfderiv_apply, mfderiv_apply p x A, neg_mul]

/-- Directional derivative of `q' ↦ klDivSimplex q' p` at `q` along `B`. -/
theorem mvfderiv_klDivSimplex_left (q p : PositiveSimplex X)
    (B : TangentSpace (simplexModel X) q) :
    mvfderiv (simplexModel X) (fun q' ↦ klDivSimplex q' p) q B =
      ∑ x : X, Real.log (q x / p x) * B.1 x := by
  have hterm_md : ∀ x ∈ (Finset.univ : Finset X),
      MDifferentiableAt (simplexModel X) 𝓘(ℝ)
        (fun q' : PositiveSimplex X ↦ q' x * Real.log (q' x / p x)) q :=
    fun x _ ↦ (contMDiffAt_klTerm_left q p x).mdifferentiableAt (by simp)
  have hfun : (fun q' : PositiveSimplex X ↦ klDivSimplex q' p) =
      fun q' : PositiveSimplex X ↦ ∑ x : X, q' x * Real.log (q' x / p x) := rfl
  rw [hfun, TauCeti.mvfderiv_fun_sum hterm_md, sum_apply]
  have hterm_eq : ∀ x : X,
      mvfderiv (simplexModel X) (fun q' : PositiveSimplex X ↦ q' x * Real.log (q' x / p x)) q B =
        Real.log (q x / p x) * B.1 x + B.1 x := by
    intro x
    let ψ : ℝ → ℝ := fun t ↦ t * Real.log (t / p x)
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / p x) (1 / p x) (q x) :=
      (hasDerivAt_id (q x)).div_const (p x)
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t / p x))
        ((1 / p x) / (q x / p x)) (q x) :=
      hdiv.log (div_pos (q.pos x) (p.pos x)).ne'
    have hψ : HasDerivAt ψ (Real.log (q x / p x) + 1) (q x) := by
      have hmul : HasDerivAt ψ
          (1 * Real.log (q x / p x) + q x * ((1 / p x) / (q x / p x))) (q x) := by
        convert (hasDerivAt_id (q x)).mul hlog using 1 <;> rfl
      have hq : q x ≠ 0 := (q.pos x).ne'
      have hp : p x ≠ 0 := (p.pos x).ne'
      have hcoef : 1 * Real.log (q x / p x) + q x * ((1 / p x) / (q x / p x)) =
          Real.log (q x / p x) + 1 := by
        field_simp
      rwa [hcoef] at hmul
    have hcoord_md : MDifferentiableAt (simplexModel X) 𝓘(ℝ)
        (fun q' : PositiveSimplex X ↦ q' x) q :=
      (contMDiff_apply x q).mdifferentiableAt (by simp)
    have hcomp_eq : (fun q' : PositiveSimplex X ↦ q' x * Real.log (q' x / p x)) =
        ψ ∘ (fun q' : PositiveSimplex X ↦ q' x) := rfl
    rw [hcomp_eq, TauCeti.mvfderiv_scalar_comp hcoord_md hψ.differentiableAt, hψ.deriv,
      smul_apply, smul_eq_mul, mvfderiv_apply_eq_mfderiv_apply, mfderiv_apply q x B,
      add_mul, one_mul]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm_eq x, Finset.sum_add_distrib, B.2, add_zero]

/-- The ambient Fisher–Rao gradient of `p' ↦ klDivSimplex q p'` at `p` is `p - q`. -/
theorem mgradient_klDivSimplex_right (q p : PositiveSimplex X) :
    (TauCeti.Manifold.mgradient (simplexModel X) (fun p' ↦ klDivSimplex q p') p).1 =
      fun x : X ↦ p x - q x := by
  let V : TangentSpace (simplexModel X) p :=
    simplexTangentMk (fun x : X ↦ p x - q x) (by
      simp only [Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self])
  have hgrad : V = TauCeti.Manifold.mgradient (simplexModel X) (fun p' ↦ klDivSimplex q p') p := by
    rw [TauCeti.Manifold.eq_mgradient_iff]
    intro A
    rw [inner_def, mvfderiv_klDivSimplex_right]
    have hterm : ∀ x : X, V.1 x * A.1 x / p x = A.1 x - (q x / p x) * A.1 x := fun x ↦ by
      have hp : p x ≠ 0 := (p.pos x).ne'
      change (p x - q x) * A.1 x / p x = A.1 x - (q x / p x) * A.1 x
      field_simp
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_sub_distrib, A.2, zero_sub]
  exact congrArg Subtype.val hgrad.symm

/-- Pointwise evaluation of the ambient Fisher–Rao gradient of `p' ↦ klDivSimplex q p'`. -/
@[simp]
theorem mgradient_klDivSimplex_right_apply (q p : PositiveSimplex X) (x : X) :
    (TauCeti.Manifold.mgradient (simplexModel X) (fun p' ↦ klDivSimplex q p') p).1 x =
      p x - q x :=
  congrFun (mgradient_klDivSimplex_right q p) x

/-- The ambient Fisher–Rao gradient of `q' ↦ klDivSimplex q' p` at `q` has coordinates
`q x * (Real.log (q x / p x) - klDivSimplex q p)`. -/
theorem mgradient_klDivSimplex_left (q p : PositiveSimplex X) :
    (TauCeti.Manifold.mgradient (simplexModel X) (fun q' ↦ klDivSimplex q' p) q).1 =
      fun x : X ↦ q x * (Real.log (q x / p x) - klDivSimplex q p) := by
  let W : TangentSpace (simplexModel X) q :=
    simplexTangentMk (fun x : X ↦ q x * (Real.log (q x / p x) - klDivSimplex q p)) (by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, q.sum_eq_one,
        one_mul, ← klDivSimplex_def, sub_self])
  have hgrad : W = TauCeti.Manifold.mgradient (simplexModel X) (fun q' ↦ klDivSimplex q' p) q := by
    rw [TauCeti.Manifold.eq_mgradient_iff]
    intro B
    rw [inner_def, mvfderiv_klDivSimplex_left]
    have hterm : ∀ x : X,
        W.1 x * B.1 x / q x = Real.log (q x / p x) * B.1 x - klDivSimplex q p * B.1 x := by
      intro x
      have hq : q x ≠ 0 := (q.pos x).ne'
      change q x * (Real.log (q x / p x) - klDivSimplex q p) * B.1 x / q x =
        Real.log (q x / p x) * B.1 x - klDivSimplex q p * B.1 x
      field_simp
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_sub_distrib, ← Finset.mul_sum, B.2,
      mul_zero, sub_zero]
  exact congrArg Subtype.val hgrad.symm

/-- Pointwise evaluation of the ambient Fisher–Rao gradient of `q' ↦ klDivSimplex q' p`. -/
@[simp]
theorem mgradient_klDivSimplex_left_apply (q p : PositiveSimplex X) (x : X) :
    (TauCeti.Manifold.mgradient (simplexModel X) (fun q' ↦ klDivSimplex q' p) q).1 x =
      q x * (Real.log (q x / p x) - klDivSimplex q p) :=
  congrFun (mgradient_klDivSimplex_left q p) x

end SmoothnessAndGradients

/-! ### Submanifold Kullback–Leibler gradients and stationarity -/

section SubmanifoldGradients

private theorem modelProj_eq_zero_iff (M : Set (PositiveSimplex X)) (p : PositiveSimplex X)
    (v : TangentSpace (simplexModel X) p) :
    modelProj M p v = 0 ↔ v ∈ (modelTangent M p)ᗮ :=
  Submodule.orthogonalProjectionOnto_eq_zero_iff

/-- Near a nonsingular point `p ∈ M`, the restriction of `p' ↦ klDivSimplex q p'` to `M` is
differentiable in the submanifold sense. -/
theorem differentiableAtModel_klDivSimplex_right {M : Set (PositiveSimplex X)}
    (q : PositiveSimplex X) {p : PositiveSimplex X} (hM : IsNonsingularAt M p) :
    DifferentiableAtModel M (fun p' : M ↦ klDivSimplex q p'.1) p :=
  differentiableAtModel_restrict hM ((contMDiff_klDivSimplex_right q).mdifferentiableAt (by simp))

/-- The intrinsic submanifold Fisher–Rao gradient of `p' ↦ klDivSimplex q p'` on `M` at `p` is the
Fisher–Rao orthogonal projection of `p - q` onto `modelTangent M p`. -/
theorem modelGradient_klDivSimplex_right {M : Set (PositiveSimplex X)}
    (q : PositiveSimplex X) {p : PositiveSimplex X} (hM : IsNonsingularAt M p) :
    modelGradient M (fun p' : M ↦ klDivSimplex q p'.1) p =
      (modelProj M p (simplexTangentMk (fun x : X ↦ p x - q x) (by
        simp only [Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self])) :
        TangentSpace (simplexModel X) p) := by
  rw [modelGradient_restrict_eq_modelProj hM
    ((contMDiff_klDivSimplex_right q).mdifferentiableAt (by simp))]
  congr 2
  exact Subtype.ext (mgradient_klDivSimplex_right q p)

/-- First-order stationarity for minimizing `p' ↦ klDivSimplex q p'` over a nonsingular
submanifold `M`: the submanifold gradient vanishes at `p` if and only if `(q / p)` is orthogonal
to every tangent vector `V ∈ modelTangent M p`. -/
theorem modelGradient_klDivSimplex_right_eq_zero_iff {M : Set (PositiveSimplex X)}
    (q : PositiveSimplex X) {p : PositiveSimplex X} (hM : IsNonsingularAt M p) :
    modelGradient M (fun p' : M ↦ klDivSimplex q p'.1) p = 0 ↔
      ∀ V ∈ modelTangent M p, ∑ x : X, (q x / p x) * V.1 x = 0 := by
  rw [modelGradient_restrict_eq_modelProj hM
    ((contMDiff_klDivSimplex_right q).mdifferentiableAt (by simp)),
    Submodule.coe_eq_zero, modelProj_eq_zero_iff, (modelTangent M p).mem_orthogonal]
  refine forall₂_congr fun V _ ↦ ?_
  rw [real_inner_comm, TauCeti.Manifold.inner_mgradient, mvfderiv_klDivSimplex_right, neg_eq_zero]

/-- Near a nonsingular point `q ∈ M`, the restriction of `q' ↦ klDivSimplex q' p` to `M` is
differentiable in the submanifold sense. -/
theorem differentiableAtModel_klDivSimplex_left {M : Set (PositiveSimplex X)}
    {q : PositiveSimplex X} (p : PositiveSimplex X) (hM : IsNonsingularAt M q) :
    DifferentiableAtModel M (fun q' : M ↦ klDivSimplex q'.1 p) q :=
  differentiableAtModel_restrict hM ((contMDiff_klDivSimplex_left p).mdifferentiableAt (by simp))

/-- The intrinsic submanifold Fisher–Rao gradient of `q' ↦ klDivSimplex q' p` on `M` at `q` is the
Fisher–Rao orthogonal projection of `x ↦ q x * (Real.log (q x / p x) - klDivSimplex q p)` onto
`modelTangent M q`. -/
theorem modelGradient_klDivSimplex_left {M : Set (PositiveSimplex X)}
    {q : PositiveSimplex X} (p : PositiveSimplex X) (hM : IsNonsingularAt M q) :
    modelGradient M (fun q' : M ↦ klDivSimplex q'.1 p) q =
      (modelProj M q (simplexTangentMk
        (fun x : X ↦ q x * (Real.log (q x / p x) - klDivSimplex q p)) (by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, q.sum_eq_one,
            one_mul, ← klDivSimplex_def, sub_self])) :
        TangentSpace (simplexModel X) q) := by
  rw [modelGradient_restrict_eq_modelProj hM
    ((contMDiff_klDivSimplex_left p).mdifferentiableAt (by simp))]
  congr 2
  exact Subtype.ext (mgradient_klDivSimplex_left q p)

/-- First-order stationarity for minimizing `q' ↦ klDivSimplex q' p` over a nonsingular
submanifold `M`: the submanifold gradient vanishes at `q` if and only if
`x ↦ Real.log (q x / p x)` is orthogonal to every tangent vector `V ∈ modelTangent M q`. -/
theorem modelGradient_klDivSimplex_left_eq_zero_iff {M : Set (PositiveSimplex X)}
    {q : PositiveSimplex X} (p : PositiveSimplex X) (hM : IsNonsingularAt M q) :
    modelGradient M (fun q' : M ↦ klDivSimplex q'.1 p) q = 0 ↔
      ∀ V ∈ modelTangent M q, ∑ x : X, Real.log (q x / p x) * V.1 x = 0 := by
  rw [modelGradient_restrict_eq_modelProj hM
    ((contMDiff_klDivSimplex_left p).mdifferentiableAt (by simp)),
    Submodule.coe_eq_zero, modelProj_eq_zero_iff, (modelTangent M q).mem_orthogonal]
  refine forall₂_congr fun V _ ↦ ?_
  rw [real_inner_comm, TauCeti.Manifold.inner_mgradient, mvfderiv_klDivSimplex_left]

end SubmanifoldGradients

/-! ### Benchmark witnesses on `Bool` -/

section Witnesses

/- On `Bool`, comparing `q = (1/3, 2/3)` against `uniform Bool = (1/2, 1/2)` witnesses strict
positivity of `klDivSimplex`, its exact logarithmic evaluation, and its exact right and left
Fisher–Rao gradients. -/
example :
    let q : PositiveSimplex Bool :=
      mk (fun b : Bool ↦ if b then (1 / 3 : ℝ) else 2 / 3)
        (fun b ↦ by cases b <;> norm_num) (by simp; norm_num)
    0 < klDivSimplex q (uniform Bool) ∧
      klDivSimplex q (uniform Bool) =
        (1 / 3 : ℝ) * Real.log (2 / 3) + (2 / 3 : ℝ) * Real.log (4 / 3) ∧
      (TauCeti.Manifold.mgradient (simplexModel Bool)
        (fun p' ↦ klDivSimplex q p') (uniform Bool)).1 true = 1 / 6 ∧
      (TauCeti.Manifold.mgradient (simplexModel Bool)
        (fun p' ↦ klDivSimplex q p') (uniform Bool)).1 false = -(1 / 6) ∧
      (TauCeti.Manifold.mgradient (simplexModel Bool)
        (fun q' ↦ klDivSimplex q' (uniform Bool)) q).1 true =
        (1 / 3 : ℝ) * (Real.log (2 / 3) - klDivSimplex q (uniform Bool)) ∧
      (TauCeti.Manifold.mgradient (simplexModel Bool)
        (fun q' ↦ klDivSimplex q' (uniform Bool)) q).1 false =
        (2 / 3 : ℝ) * (Real.log (4 / 3) - klDivSimplex q (uniform Bool)) := by
  let q : PositiveSimplex Bool :=
    mk (fun b : Bool ↦ if b then (1 / 3 : ℝ) else 2 / 3)
      (fun b ↦ by cases b <;> norm_num) (by simp; norm_num)
  have hval : klDivSimplex q (uniform Bool) =
      (1 / 3 : ℝ) * Real.log (2 / 3) + (2 / 3 : ℝ) * Real.log (4 / 3) := by
    rw [klDivSimplex_def, Fintype.sum_bool]
    simp only [q, coe_mk, coe_uniform, ↓reduceIte, Bool.false_eq_true, Fintype.card_bool,
      Nat.cast_ofNat]
    norm_num
  have hpos : 0 < klDivSimplex q (uniform Bool) := by
    refine lt_of_le_of_ne (klDivSimplex_nonneg q (uniform Bool)) ?_
    intro hzero
    have hq_eq : q = uniform Bool := (klDivSimplex_eq_zero_iff q (uniform Bool)).1 hzero.symm
    have htrue := congrArg (fun r : PositiveSimplex Bool ↦ r true) hq_eq
    simp [q] at htrue
  refine ⟨hpos, hval, ?_, ?_, ?_, ?_⟩
  · rw [mgradient_klDivSimplex_right_apply]
    simp only [coe_uniform, coe_mk, ↓reduceIte, Fintype.card_bool, Nat.cast_ofNat]
    norm_num
  · rw [mgradient_klDivSimplex_right_apply]
    simp only [coe_uniform, coe_mk, Bool.false_eq_true, ↓reduceIte, Fintype.card_bool,
      Nat.cast_ofNat]
    norm_num
  · rw [mgradient_klDivSimplex_left_apply]
    simp only [coe_mk, coe_uniform, ↓reduceIte, Fintype.card_bool, Nat.cast_ofNat]
    norm_num
  · rw [mgradient_klDivSimplex_left_apply]
    simp only [coe_mk, coe_uniform, Bool.false_eq_true, ↓reduceIte, Fintype.card_bool,
      Nat.cast_ofNat]
    norm_num

end Witnesses

end PaperLib.InformationTheory.PositiveSimplex
