/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.NeuralNetwork.TwoLayerNet
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Open Robustness Conjectures and Empirical Rademacher Correlation Bounds for Two-Layer Networks

Canonical `Prop` formulations for the robustness theory of two-layer neural networks, with all
supporting definitions, probability instances, and correlation-set bounds established
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Sample product laws**:
   - `PaperLib.NeuralNetwork.sphericalRademacherDataMeasure` (`d ≥ 1`): i.i.d. pairs `(xᵢ, yᵢ)`
     with uniform unit-sphere covariates on `EuclideanSpace ℝ (Fin d)` and independent Rademacher
     labels (`TauCeti.Probability.rademacherMeasure`).
   - `PaperLib.NeuralNetwork.gaussianRademacherDataMeasure`: i.i.d. pairs `(xᵢ, yᵢ)` with scaled
     standard Gaussian `N(0, I_d / d)` covariates and independent Rademacher labels.
2. **Bubeck–Li–Nagaraj Conjecture (`PaperLib.NeuralNetwork.BubeckLiNagarajConjecture`)**:
   Introduced by Bubeck, Li, and Nagaraj (2020/2021, Conjecture 1) and generalized via spherical
   and Gaussian isoperimetry by Bubeck and Sellke (2022): there exist universal constants `c > 0`
   and `C > 0` such that for any Lipschitz activation `ψ : ℝ → ℝ`, width `m ≥ 1`, confidence
   `δ ∈ (0, 1)`, and sample size `n ≥ C log(2 / δ)`, with probability at least `1 - δ`, every
   width-`m` two-layer network interpolating the `n` sample points has Lipschitz constant at least
   `c √(n / m)` on the unit sphere (`d ≥ 3`) and on the closed ball of radius `2` (`d ≥ 2`).
3. **Empirical Rademacher correlation sets and bounds for clipped canonical ReLU networks**:
   Parameterized empirical correlation set
   `PaperLib.NeuralNetwork.clippedCanonicalReLUCorrelationSet` over clipped threshold-truncated
   sphere-canonical ReLU networks of width `m₀ ≤ m` subject to sphere Lipschitz bound `L`,
   uniform sphere bound `M`, hinge-coefficient bound `B`, and threshold cutoff `tStar`, together
   with `0`-membership, upper-boundedness by `∑ i, |y i|`, supremum bounds, and the general
   high-probability Rademacher expectation bound predicate
   `PaperLib.NeuralNetwork.SphericalCanonicalReLURademacherBound`.

## Main definitions

* `PaperLib.NeuralNetwork.sphericalRademacherDataMeasure`: i.i.d. uniform unit-sphere covariate
  and Rademacher label product measure on
  `Fin n → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ`.
* `PaperLib.NeuralNetwork.gaussianRademacherDataMeasure`: i.i.d. `N(0, I_d / d)` Gaussian covariate
  and Rademacher label product measure on `Fin n → EuclideanSpace ℝ (Fin d) × ℝ`.
* `PaperLib.NeuralNetwork.BubeckLiNagarajConjecture`: canonical open-conjecture predicate for
  Bubeck–Li–Nagaraj (2020/2021), Conjecture 1.
* `PaperLib.NeuralNetwork.clippedCanonicalReLUCorrelationSet`: parameterized empirical Rademacher
  correlation set over clipped, threshold-truncated sphere-canonical ReLU networks.
* `PaperLib.NeuralNetwork.SphericalCanonicalReLURademacherBound`: parameterized high-probability
  Rademacher expectation bound over `clippedCanonicalReLUCorrelationSet`.

## Main results

* `PaperLib.NeuralNetwork.sphericalRademacherDataMeasure_def`,
  `PaperLib.NeuralNetwork.sphericalRademacherDataMeasure_pi`,
  `PaperLib.NeuralNetwork.isProbabilityMeasure_sphericalRademacherDataMeasure`,
  `PaperLib.NeuralNetwork.gaussianRademacherDataMeasure_def`,
  `PaperLib.NeuralNetwork.gaussianRademacherDataMeasure_pi`,
  `PaperLib.NeuralNetwork.isProbabilityMeasure_gaussianRademacherDataMeasure`: definitional
  unfoldings, product-cylinder evaluations, and probability-measure instances for the sample laws.
* `PaperLib.NeuralNetwork.bubeckLiNagarajConjecture_def`,
  `PaperLib.NeuralNetwork.bubeckLiNagarajConjecture_iff`: unfolding and equivalence
  characterizations of `PaperLib.NeuralNetwork.BubeckLiNagarajConjecture`.
* `PaperLib.NeuralNetwork.clippedCanonicalReLUCorrelationSet_def`,
  `PaperLib.NeuralNetwork.zero_mem_clippedCanonicalReLUCorrelationSet`,
  `PaperLib.NeuralNetwork.abs_le_sum_abs_of_mem_clippedCanonicalReLUCorrelationSet`,
  `PaperLib.NeuralNetwork.bddAbove_clippedCanonicalReLUCorrelationSet`,
  `PaperLib.NeuralNetwork.sSup_clippedCanonicalReLUCorrelationSet_nonneg`,
  `PaperLib.NeuralNetwork.sSup_clippedCanonicalReLUCorrelationSet_le`: unfolding, nonemptiness,
  pointwise absolute bound, upper-boundedness, and supremum bounds for
  `PaperLib.NeuralNetwork.clippedCanonicalReLUCorrelationSet`.
* `PaperLib.NeuralNetwork.sphericalCanonicalReLURademacherBound_def`,
  `PaperLib.NeuralNetwork.sphericalCanonicalReLURademacherBound_iff`: unfolding and equivalence
  characterizations of `PaperLib.NeuralNetwork.SphericalCanonicalReLURademacherBound`.

## References

* S. Bubeck, Y. Li, and D. Nagaraj, *A law of robustness for two-layers neural networks*,
  `arXiv:2009.14444`, `doi:10.48550/arxiv.2009.14444` (2020).
* S. Bubeck and M. Sellke, *A Universal Law of Robustness via Isoperimetry*,
  J. ACM (2022), `doi:10.1145/3578580`.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer, 1991,
  `doi:10.1007/978-3-642-20212-4`.

## Tags

neural network, robustness, Lipschitz constant, Rademacher complexity, open conjecture
-/

open MeasureTheory Metric ProbabilityTheory Real Set TauCeti.Probability
open NeuralNetwork
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace

namespace PaperLib.NeuralNetwork

/-! ### 1. Sample Product Measures -/

section SampleMeasures

/-- Canonical i.i.d. sample measure of `n` independent pairs `(xᵢ, yᵢ)` where `xᵢ` is uniform
on the unit sphere of `EuclideanSpace ℝ (Fin d)` and `yᵢ` is an independent Rademacher sign. -/
@[expose] public noncomputable def sphericalRademacherDataMeasure (d n : ℕ) :
    Measure (Fin n → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ) :=
  Measure.pi fun _ : Fin n ↦
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod TauCeti.Probability.rademacherMeasure

/-- Definitional unfolding of `sphericalRademacherDataMeasure`. -/
public theorem sphericalRademacherDataMeasure_def (d n : ℕ) :
    sphericalRademacherDataMeasure d n =
      Measure.pi fun _ : Fin n ↦
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
          TauCeti.Probability.rademacherMeasure :=
  rfl

/-- Product-cylinder evaluation of `sphericalRademacherDataMeasure`. -/
@[simp]
public theorem sphericalRademacherDataMeasure_pi (d n : ℕ)
    (s : Fin n → Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ)) :
    sphericalRademacherDataMeasure d n (Set.univ.pi s) =
      ∏ i : Fin n, ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
        TauCeti.Probability.rademacherMeasure) (s i) := by
  rw [sphericalRademacherDataMeasure_def, Measure.pi_pi]

/-- For every positive dimension `d`, `sphericalRademacherDataMeasure d n` is a probability
measure. -/
public instance isProbabilityMeasure_sphericalRademacherDataMeasure (d n : ℕ) [NeZero d] :
    IsProbabilityMeasure (sphericalRademacherDataMeasure d n) := by
  rw [sphericalRademacherDataMeasure_def]
  infer_instance

/-- Canonical i.i.d. sample measure of `n` independent pairs `(xᵢ, yᵢ)` where `xᵢ ~ N(0, I_d / d)`
on `EuclideanSpace ℝ (Fin d)` and `yᵢ` is an independent Rademacher sign. -/
@[expose] public noncomputable def gaussianRademacherDataMeasure (d n : ℕ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
  Measure.pi fun _ : Fin n ↦
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (fun x ↦ (1 / Real.sqrt d) • x)).prod TauCeti.Probability.rademacherMeasure

/-- Definitional unfolding of `gaussianRademacherDataMeasure`. -/
public theorem gaussianRademacherDataMeasure_def (d n : ℕ) :
    gaussianRademacherDataMeasure d n =
      Measure.pi fun _ : Fin n ↦
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).map
          (fun x ↦ (1 / Real.sqrt d) • x)).prod TauCeti.Probability.rademacherMeasure :=
  rfl

/-- Product-cylinder evaluation of `gaussianRademacherDataMeasure`. -/
@[simp]
public theorem gaussianRademacherDataMeasure_pi (d n : ℕ)
    (s : Fin n → Set (EuclideanSpace ℝ (Fin d) × ℝ)) :
    gaussianRademacherDataMeasure d n (Set.univ.pi s) =
      ∏ i : Fin n, (((stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun x ↦ (1 / Real.sqrt d) • x)).prod
        TauCeti.Probability.rademacherMeasure) (s i) := by
  rw [gaussianRademacherDataMeasure_def, Measure.pi_pi]

/-- For every `d` and `n`, `gaussianRademacherDataMeasure d n` is a probability measure. -/
public instance isProbabilityMeasure_gaussianRademacherDataMeasure (d n : ℕ) :
    IsProbabilityMeasure (gaussianRademacherDataMeasure d n) := by
  rw [gaussianRademacherDataMeasure_def]
  have hmap : IsProbabilityMeasure
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ (1 / Real.sqrt d) • x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  infer_instance

end SampleMeasures

/-! ### 2. Bubeck–Li–Nagaraj Universal Law of Robustness Conjecture -/

section BubeckLiNagaraj

/-- **Bubeck–Li–Nagaraj Conjecture** (Bubeck, Li, and Nagaraj 2020/2021, Conjecture 1;
Bubeck and Sellke 2022): there exist absolute constants `c > 0` and `C > 0` such that for every
Lipschitz activation `ψ : ℝ → ℝ`, every width `m ≥ 1`, every confidence `δ ∈ (0, 1)`, and every
sample size `n ≥ C log(2 / δ)`, with probability at least `1 - δ` under both the uniform
unit-sphere Rademacher model (`d ≥ 3`, Lipschitz constant on `sphere 0 1`) and the
`N(0, I_d / d)` Gaussian Rademacher model (`d ≥ 2`, Lipschitz constant on `closedBall 0 2`),
every width-`m` two-layer network fitting all `n` points has Lipschitz constant at least
`c √(n / m)`. -/
@[expose] public def BubeckLiNagarajConjecture : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ ψ : ℝ → ℝ, (∃ K : ℝ≥0, LipschitzWith K ψ) →
    ∀ m : ℕ, 1 ≤ m →
    ∀ δ : ℝ, δ ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ n : ℕ, C * Real.log (2 / δ) ≤ (n : ℝ) →
      (∀ d : ℕ, 3 ≤ d →
        ENNReal.ofReal (1 - δ) ≤ (sphericalRademacherDataMeasure d n)
          {sample : Fin n → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ |
            ∀ net : TwoLayerNet (EuclideanSpace ℝ (Fin d)) m,
              (∀ i : Fin n, net.evalFn ψ (sample i).1.1 = (sample i).2) →
              ENNReal.ofReal (c * Real.sqrt ((n : ℝ) / (m : ℝ))) ≤
                eLipOn (sphere 0 1) (net.evalFn ψ)}) ∧
      (∀ d : ℕ, 2 ≤ d →
        ENNReal.ofReal (1 - δ) ≤ (gaussianRademacherDataMeasure d n)
          {sample : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
            ∀ net : TwoLayerNet (EuclideanSpace ℝ (Fin d)) m,
              (∀ i : Fin n, net.evalFn ψ (sample i).1 = (sample i).2) →
              ENNReal.ofReal (c * Real.sqrt ((n : ℝ) / (m : ℝ))) ≤
                eLipOn (closedBall 0 2) (net.evalFn ψ)})

/-- Definitional unfolding of `BubeckLiNagarajConjecture`. -/
public theorem bubeckLiNagarajConjecture_def :
    BubeckLiNagarajConjecture =
      (∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ ψ : ℝ → ℝ, (∃ K : ℝ≥0, LipschitzWith K ψ) →
        ∀ m : ℕ, 1 ≤ m →
        ∀ δ : ℝ, δ ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ n : ℕ, C * Real.log (2 / δ) ≤ (n : ℝ) →
          (∀ d : ℕ, 3 ≤ d →
            ENNReal.ofReal (1 - δ) ≤ (sphericalRademacherDataMeasure d n)
              {sample : Fin n → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ |
                ∀ net : TwoLayerNet (EuclideanSpace ℝ (Fin d)) m,
                  (∀ i : Fin n, net.evalFn ψ (sample i).1.1 = (sample i).2) →
                  ENNReal.ofReal (c * Real.sqrt ((n : ℝ) / (m : ℝ))) ≤
                    eLipOn (sphere 0 1) (net.evalFn ψ)}) ∧
          (∀ d : ℕ, 2 ≤ d →
            ENNReal.ofReal (1 - δ) ≤ (gaussianRademacherDataMeasure d n)
              {sample : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
                ∀ net : TwoLayerNet (EuclideanSpace ℝ (Fin d)) m,
                  (∀ i : Fin n, net.evalFn ψ (sample i).1 = (sample i).2) →
                  ENNReal.ofReal (c * Real.sqrt ((n : ℝ) / (m : ℝ))) ≤
                    eLipOn (closedBall 0 2) (net.evalFn ψ)})) :=
  rfl

/-- Logical equivalence unfolding `BubeckLiNagarajConjecture`. -/
@[grind =]
public theorem bubeckLiNagarajConjecture_iff :
    BubeckLiNagarajConjecture ↔
      (∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ ψ : ℝ → ℝ, (∃ K : ℝ≥0, LipschitzWith K ψ) →
        ∀ m : ℕ, 1 ≤ m →
        ∀ δ : ℝ, δ ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ n : ℕ, C * Real.log (2 / δ) ≤ (n : ℝ) →
          (∀ d : ℕ, 3 ≤ d →
            ENNReal.ofReal (1 - δ) ≤ (sphericalRademacherDataMeasure d n)
              {sample : Fin n → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ |
                ∀ net : TwoLayerNet (EuclideanSpace ℝ (Fin d)) m,
                  (∀ i : Fin n, net.evalFn ψ (sample i).1.1 = (sample i).2) →
                  ENNReal.ofReal (c * Real.sqrt ((n : ℝ) / (m : ℝ))) ≤
                    eLipOn (sphere 0 1) (net.evalFn ψ)}) ∧
          (∀ d : ℕ, 2 ≤ d →
            ENNReal.ofReal (1 - δ) ≤ (gaussianRademacherDataMeasure d n)
              {sample : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
                ∀ net : TwoLayerNet (EuclideanSpace ℝ (Fin d)) m,
                  (∀ i : Fin n, net.evalFn ψ (sample i).1 = (sample i).2) →
                  ENNReal.ofReal (c * Real.sqrt ((n : ℝ) / (m : ℝ))) ≤
                    eLipOn (closedBall 0 2) (net.evalFn ψ)})) :=
  Iff.rfl

end BubeckLiNagaraj

/-! ### 3. Empirical Rademacher Correlation Sets and Bounds for Canonical ReLU Networks -/

section CanonicalReLURademacher

/-- Empirical correlation set over clipped, threshold-truncated sphere-canonical ReLU networks of
width `m₀ ≤ m` on `EuclideanSpace ℝ (Fin d)`, subject to sphere Lipschitz bound `L`, uniform
sphere bound `M`, hinge-coefficient bound `B`, and threshold cutoff `tStar`. -/
@[expose] public def clippedCanonicalReLUCorrelationSet (d m n : ℕ) (L M B tStar : ℝ)
    (x : Fin n → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (y : Fin n → ℝ) : Set ℝ :=
  {S : ℝ | ∃ (m₀ : ℕ) (_ : m₀ ≤ m)
    (net : CanonicalReLUNet (EuclideanSpace ℝ (Fin d)) m₀),
    net.IsSphereCanonical ∧
    eLipOn (sphere 0 1) net.evalFn ≤ ENNReal.ofReal L ∧
    (∀ z ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, |net.evalFn z| ≤ M) ∧
    (∀ j : Fin m₀, |net.coeff j| * Real.sqrt (1 - net.threshold j ^ 2) ≤ B) ∧
    S = ∑ i : Fin n, y i * clipReal (⟪net.skipWeight, (x i).1⟫_ℝ + net.skipBias +
      ∑ j : Fin m₀, if net.threshold j ≤ tStar then
        net.coeff j * relu (⟪net.unitDir j, (x i).1⟫_ℝ - net.threshold j)
      else 0)}

/-- Definitional unfolding of `clippedCanonicalReLUCorrelationSet`. -/
public theorem clippedCanonicalReLUCorrelationSet_def (d m n : ℕ) (L M B tStar : ℝ)
    (x : Fin n → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (y : Fin n → ℝ) :
    clippedCanonicalReLUCorrelationSet d m n L M B tStar x y =
      {S : ℝ | ∃ (m₀ : ℕ) (_ : m₀ ≤ m)
        (net : CanonicalReLUNet (EuclideanSpace ℝ (Fin d)) m₀),
        net.IsSphereCanonical ∧
        eLipOn (sphere 0 1) net.evalFn ≤ ENNReal.ofReal L ∧
        (∀ z ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, |net.evalFn z| ≤ M) ∧
        (∀ j : Fin m₀, |net.coeff j| * Real.sqrt (1 - net.threshold j ^ 2) ≤ B) ∧
        S = ∑ i : Fin n, y i * clipReal (⟪net.skipWeight, (x i).1⟫_ℝ + net.skipBias +
          ∑ j : Fin m₀, if net.threshold j ≤ tStar then
            net.coeff j * relu (⟪net.unitDir j, (x i).1⟫_ℝ - net.threshold j)
          else 0)} :=
  rfl

/-- Nonemptiness witness for `clippedCanonicalReLUCorrelationSet`: the zero-width canonical
network produces correlation `0` whenever `0 ≤ M`. -/
public theorem zero_mem_clippedCanonicalReLUCorrelationSet {d m n : ℕ}
    (L : ℝ) {M : ℝ} (hM : 0 ≤ M) (B tStar : ℝ)
    (x : Fin n → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (y : Fin n → ℝ) :
    (0 : ℝ) ∈ clippedCanonicalReLUCorrelationSet d m n L M B tStar x y := by
  refine ⟨0, Nat.zero_le m, ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩, fun j ↦ j.elim0, ?_,
    fun z _ ↦ ?_, fun j ↦ j.elim0, ?_⟩
  · have hfn : (⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩ :
        CanonicalReLUNet (EuclideanSpace ℝ (Fin d)) 0).evalFn = fun _ ↦ (0 : ℝ) := by
      ext z
      simp only [CanonicalReLUNet.evalFn_apply, inner_zero_left, add_zero, Finset.univ_eq_empty,
        Finset.sum_empty]
    rw [hfn, eLipOn_const]
    exact bot_le
  · simp only [CanonicalReLUNet.evalFn_apply, inner_zero_left, add_zero, Finset.univ_eq_empty,
      Finset.sum_empty, abs_zero]
    exact hM
  · simp only [inner_zero_left, add_zero, Finset.univ_eq_empty, Finset.sum_empty, clipReal_zero,
      mul_zero, Finset.sum_const_zero]

/-- Every empirical correlation in `clippedCanonicalReLUCorrelationSet` has absolute value at most
`∑ i : Fin n, |y i|`. -/
public theorem abs_le_sum_abs_of_mem_clippedCanonicalReLUCorrelationSet {d m n : ℕ}
    {L M B tStar : ℝ} {x : Fin n → sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {y : Fin n → ℝ}
    {S : ℝ} (hS : S ∈ clippedCanonicalReLUCorrelationSet d m n L M B tStar x y) :
    |S| ≤ ∑ i : Fin n, |y i| := by
  rcases hS with ⟨m₀, _, net, _, _, _, _, rfl⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_clipReal_le_one _)

/-- Upper-boundedness of `clippedCanonicalReLUCorrelationSet` by `∑ i : Fin n, |y i|`. -/
public theorem bddAbove_clippedCanonicalReLUCorrelationSet {d m n : ℕ}
    (L M B tStar : ℝ) (x : Fin n → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (y : Fin n → ℝ) :
    BddAbove (clippedCanonicalReLUCorrelationSet d m n L M B tStar x y) := by
  refine ⟨∑ i : Fin n, |y i|, fun S hS ↦ ?_⟩
  exact (le_abs_self S).trans (abs_le_sum_abs_of_mem_clippedCanonicalReLUCorrelationSet hS)

/-- Nonnegativity of the supremum empirical correlation
`sSup (clippedCanonicalReLUCorrelationSet ...)` whenever `0 ≤ M`. -/
public theorem sSup_clippedCanonicalReLUCorrelationSet_nonneg {d m n : ℕ}
    (L : ℝ) {M : ℝ} (hM : 0 ≤ M) (B tStar : ℝ)
    (x : Fin n → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (y : Fin n → ℝ) :
    0 ≤ sSup (clippedCanonicalReLUCorrelationSet d m n L M B tStar x y) :=
  le_csSup (bddAbove_clippedCanonicalReLUCorrelationSet L M B tStar x y)
    (zero_mem_clippedCanonicalReLUCorrelationSet L hM B tStar x y)

/-- Explicit upper bound `sSup (clippedCanonicalReLUCorrelationSet ...) ≤ ∑ i : Fin n, |y i|`
whenever `0 ≤ M`. -/
public theorem sSup_clippedCanonicalReLUCorrelationSet_le {d m n : ℕ}
    (L : ℝ) {M : ℝ} (hM : 0 ≤ M) (B tStar : ℝ)
    (x : Fin n → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (y : Fin n → ℝ) :
    sSup (clippedCanonicalReLUCorrelationSet d m n L M B tStar x y) ≤ ∑ i : Fin n, |y i| :=
  csSup_le ⟨0, zero_mem_clippedCanonicalReLUCorrelationSet L hM B tStar x y⟩
    fun S hS ↦ (le_abs_self S).trans (abs_le_sum_abs_of_mem_clippedCanonicalReLUCorrelationSet hS)

/-- Parameterized high-probability Rademacher expectation bound for clipped, threshold-truncated
sphere-canonical ReLU networks: with probability at least `1 - δ` over `n` i.i.d. uniform
unit-sphere covariates `(x₁, ..., xₙ)`, the Rademacher average of the supremum empirical
correlation over `clippedCanonicalReLUCorrelationSet d m n L M B tStar x y` is at most `τ`. -/
@[expose] public def SphericalCanonicalReLURademacherBound (d m n : ℕ)
    (L M B tStar δ τ : ℝ) : Prop :=
  ENNReal.ofReal (1 - δ) ≤
    (Measure.pi fun _ : Fin n ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
      {x : Fin n → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        (∫ y : Fin n → ℝ,
          sSup (clippedCanonicalReLUCorrelationSet d m n L M B tStar x y)
          ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) ≤ τ}

/-- Definitional unfolding of `SphericalCanonicalReLURademacherBound`. -/
public theorem sphericalCanonicalReLURademacherBound_def (d m n : ℕ) (L M B tStar δ τ : ℝ) :
    SphericalCanonicalReLURademacherBound d m n L M B tStar δ τ =
      (ENNReal.ofReal (1 - δ) ≤
        (Measure.pi fun _ : Fin n ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
          {x : Fin n → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            (∫ y : Fin n → ℝ,
              sSup (clippedCanonicalReLUCorrelationSet d m n L M B tStar x y)
              ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) ≤ τ}) :=
  rfl

/-- Logical equivalence unfolding `SphericalCanonicalReLURademacherBound`. -/
@[grind =]
public theorem sphericalCanonicalReLURademacherBound_iff (d m n : ℕ) (L M B tStar δ τ : ℝ) :
    SphericalCanonicalReLURademacherBound d m n L M B tStar δ τ ↔
      ENNReal.ofReal (1 - δ) ≤
        (Measure.pi fun _ : Fin n ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
          {x : Fin n → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            (∫ y : Fin n → ℝ,
              sSup (clippedCanonicalReLUCorrelationSet d m n L M B tStar x y)
              ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) ≤ τ} :=
  Iff.rfl

end CanonicalReLURademacher

end PaperLib.NeuralNetwork
