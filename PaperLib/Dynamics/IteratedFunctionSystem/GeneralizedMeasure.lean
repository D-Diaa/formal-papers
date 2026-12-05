module

public import PaperLib.Dynamics.IteratedFunctionSystem.GeneralizedAttractor
public import PaperLib.Topology.FixedPoint.PresicContraction
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Generalized Hutchinson–Markov Operators and Self-Similar Measures on Wasserstein Spaces

Extending Hutchinson's unary Markov transfer operator to $m$-ary contractions
$\phi_j : (\mathrm{Fin}\,m \to X) \to X$ replaces single-measure pushforwards $(\phi_j)_* \mu$ by
pushforwards $(\phi_j)_*(\bigotimes_{i=0}^{m-1} \mu_i)$ of $m$-fold product measures
(Mihail–Miculescu 2009; Strobin 2020). Combining Prešić's multi-step contraction theorem on the
first Wasserstein space `TauCeti.WassersteinSpace 1 X` with Kantorovich–Rubinstein duality and
coordinatewise Fubini decompositions yields existence, uniqueness, $m$-step convergence, and exact
topological support identification for generalized Hutchinson measures.

## Main declarations

- `Dynamics.IsWeightedGIFSContraction`, `Dynamics.IsProbabilityWeights`,
  `Dynamics.IsWeightedGIFSContraction.lipschitzWith_sum`,
  `Dynamics.IsWeightedGIFSContraction.isHyperbolicGIFSWith`: coordinatewise weighted $m$-ary GIFS
  contractions and strictly positive simplex probability weights.
- `Dynamics.gifsMarkovMeasure`, `Dynamics.isProbabilityMeasure_gifsMarkovMeasure`,
  `Dynamics.gifsMarkovProbOp`, `Dynamics.integral_gifsMarkovMeasure`,
  `Dynamics.integral_gifsMarkovMeasure_boundedContinuousFunction`,
  `Dynamics.integral_gifsMarkovMeasure_continuousMap`,
  `Dynamics.integral_gifsMarkovMeasure_of_lipschitzWith`: measure-level and probability-measure
  generalized $m$-ary Markov operators and Bochner integral duality identities.
- `Dynamics.hasFiniteMoment_one_pi`, `Dynamics.hasFiniteMoment_one_gifsMarkovMeasure`,
  `Dynamics.gifsMarkovOp`, `Dynamics.dist_gifsMarkovOp_le`,
  `Dynamics.isPresicContraction_gifsMarkovOp`,
  `Dynamics.contractingWith_presicDiag_gifsMarkovOp`, `Dynamics.dist_gifsMarkovOp_cases_le`,
  `Dynamics.dist_gifsMarkovOp_ite_zero_le`: preservation of finite first moments and the
  coordinatewise $W_1$ contraction inequality on `TauCeti.WassersteinSpace 1 X`.
- `Dynamics.gifsHutchinsonMeasure`, `Dynamics.gifsMarkovOp_const_gifsHutchinsonMeasure`,
  `Dynamics.existsUnique_fixedPoint_gifsMarkovOp`, `Dynamics.tendsto_presicSeq_gifsMarkovOp`,
  `Dynamics.support_gifsHutchinsonMeasure_eq_attractor`,
  `Dynamics.gifsMarkovSliceFixedPoint`,
  `Dynamics.measure_compl_eq_zero_of_gifsMarkovOp_ite_zero_eq`,
  `Dynamics.support_subset_of_gifsMarkovOp_ite_zero_eq`: existence, uniqueness, $m$-step
  convergence, topological support identity $\mathrm{supp}(\mu_{\mathcal{S}}) = A_{\mathcal{S}}$,
  and closed-set support preservation for head-versus-tail slice operators.
- `Dynamics.quarterBinaryWeights`, `Dynamics.uniformBinaryProbWeights`,
  `Dynamics.isWeightedGIFSContraction_halfBinaryGIFS`,
  `Dynamics.support_gifsHutchinsonMeasure_halfBinaryGIFS`,
  `Dynamics.infiniteFirstMomentMeasure`, `Dynamics.infiniteFirstMomentProb`,
  `Dynamics.not_hasFiniteMoment_one_infiniteFirstMomentMeasure`,
  `Dynamics.wassersteinEDist_one_infiniteFirstMomentMeasure_dirac_zero`: concrete binary positive
  and infinite-first-moment sharpness examples on $\mathbb{R}$.
-/

@[expose] public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

section WassersteinDirac

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The Dirac delta mass at $x_0 \in X$ bundled as an element of `TauCeti.WassersteinSpace p X`. -/
noncomputable def TauCeti.WassersteinSpace.dirac (p : ℝ≥0∞) (x₀ : X) : WassersteinSpace p X :=
  WassersteinSpace.mk (diracProba x₀) (hasFiniteMoment_dirac p x₀)

lemma TauCeti.WassersteinSpace.dirac_def (p : ℝ≥0∞) (x₀ : X) :
    WassersteinSpace.dirac p x₀ =
      WassersteinSpace.mk (diracProba x₀) (hasFiniteMoment_dirac p x₀) := rfl

@[simp, grind =]
lemma TauCeti.WassersteinSpace.toProbabilityMeasure_dirac (p : ℝ≥0∞) (x₀ : X) :
    ((WassersteinSpace.dirac p x₀ : WassersteinSpace p X) : ProbabilityMeasure X) =
      diracProba x₀ :=
  WassersteinSpace.coe_mk _ _

/-- Over a nonempty topological space whose open sets are measurable, `TauCeti.WassersteinSpace p X`
is nonempty, inhabited by the Dirac mass at any point. -/
instance TauCeti.WassersteinSpace.instNonempty [Nonempty X] {p : ℝ≥0∞} :
    Nonempty (WassersteinSpace p X) :=
  let ⟨x₀⟩ := ‹Nonempty X›
  ⟨WassersteinSpace.dirac p x₀⟩

end WassersteinDirac

namespace Dynamics

/-! ### Part 1: Coordinatewise weighted GIFS contractions and simplex probability weights -/

section WeightedContractions

variable {ι X : Type*} [PseudoMetricSpace X] {m : ℕ} {a : Fin m → ℝ} {ϕ : ι → (Fin m → X) → X}

/-- An $m$-ary family $\phi : \iota \to (\mathrm{Fin}\,m \to X) \to X$ on a pseudometric space $X$
is a *weighted coordinatewise GIFS contraction* with weights $a : \mathrm{Fin}\,m \to \mathbb{R}$
if $a_i \ge 0$ for all $i$, $\sum_{i=0}^{m-1} a_i < 1$, and
$d(\phi_j(x), \phi_j(y)) \le \sum_{i=0}^{m-1} a_i\, d(x_i, y_i)$ for all $j \in \iota$ and
$x, y : \mathrm{Fin}\,m \to X$. -/
def IsWeightedGIFSContraction (a : Fin m → ℝ) (ϕ : ι → (Fin m → X) → X) : Prop :=
  (∀ i, 0 ≤ a i) ∧ (∑ i, a i < 1) ∧
    ∀ (j : ι) (x y : Fin m → X), dist (ϕ j x) (ϕ j y) ≤ ∑ i : Fin m, a i * dist (x i) (y i)

lemma isWeightedGIFSContraction_def (a : Fin m → ℝ) (ϕ : ι → (Fin m → X) → X) :
    IsWeightedGIFSContraction a ϕ =
      ((∀ i, 0 ≤ a i) ∧ (∑ i, a i < 1) ∧
        ∀ (j : ι) (x y : Fin m → X), dist (ϕ j x) (ϕ j y) ≤ ∑ i : Fin m, a i * dist (x i) (y i)) :=
  rfl

lemma isWeightedGIFSContraction_iff :
    IsWeightedGIFSContraction a ϕ ↔
      (∀ i, 0 ≤ a i) ∧ (∑ i, a i < 1) ∧
        ∀ (j : ι) (x y : Fin m → X), dist (ϕ j x) (ϕ j y) ≤ ∑ i : Fin m, a i * dist (x i) (y i) :=
  Iff.rfl

lemma IsWeightedGIFSContraction.nonneg (h : IsWeightedGIFSContraction a ϕ) (i : Fin m) :
    0 ≤ a i := h.1 i

/-- The total contraction weight $\sum_{i=0}^{m-1} a_i$ of a weighted coordinatewise GIFS
contraction is nonnegative. -/
theorem IsWeightedGIFSContraction.sum_nonneg (h : IsWeightedGIFSContraction a ϕ) :
    0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ ↦ h.nonneg i

lemma IsWeightedGIFSContraction.sum_lt_one (h : IsWeightedGIFSContraction a ϕ) :
    ∑ i, a i < 1 := h.2.1

/-- Each individual coordinate weight $a_i$ is strictly less than $1$. -/
theorem IsWeightedGIFSContraction.lt_one (h : IsWeightedGIFSContraction a ϕ) (i : Fin m) :
    a i < 1 :=
  (Finset.single_le_sum (fun k _ ↦ h.nonneg k) (Finset.mem_univ i)).trans_lt h.sum_lt_one

lemma IsWeightedGIFSContraction.dist_le (h : IsWeightedGIFSContraction a ϕ)
    (j : ι) (x y : Fin m → X) :
    dist (ϕ j x) (ϕ j y) ≤ ∑ i : Fin m, a i * dist (x i) (y i) := h.2.2 j x y

/-- Every branch $\phi_j$ of a weighted coordinatewise GIFS contraction is
$(\sum_{i=0}^{m-1} a_i)$-Lipschitz with respect to the supremum pseudometric on
$\mathrm{Fin}\,m \to X$. -/
theorem IsWeightedGIFSContraction.lipschitzWith_sum (h : IsWeightedGIFSContraction a ϕ) (j : ι) :
    LipschitzWith ⟨∑ i, a i, h.sum_nonneg⟩ (ϕ j) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  calc dist (ϕ j x) (ϕ j y)
      ≤ ∑ i : Fin m, a i * dist (x i) (y i) := h.dist_le j x y
    _ ≤ ∑ i : Fin m, a i * dist x y := by
        gcongr with i; exacts [h.nonneg i, dist_le_pi_dist x y i]
    _ = (∑ i : Fin m, a i) * dist x y := (Finset.sum_mul _ _ _).symm

/-- Every weighted coordinatewise GIFS contraction is a hyperbolic GIFS with contraction factor
$\sum_{i=0}^{m-1} a_i < 1$. -/
theorem IsWeightedGIFSContraction.isHyperbolicGIFSWith (h : IsWeightedGIFSContraction a ϕ) :
    IsHyperbolicGIFSWith ⟨∑ i, a i, h.sum_nonneg⟩ ϕ :=
  ⟨Subtype.mk_lt_mk.mpr h.sum_lt_one, h.lipschitzWith_sum⟩

/-- Every weighted coordinatewise GIFS contraction is a hyperbolic GIFS. -/
theorem IsWeightedGIFSContraction.isHyperbolicGIFS (h : IsWeightedGIFSContraction a ϕ) :
    IsHyperbolicGIFS ϕ := h.isHyperbolicGIFSWith.isHyperbolicGIFS

/-- Every branch $\phi_j$ of a weighted coordinatewise GIFS contraction is continuous on
$\mathrm{Fin}\,m \to X$. -/
theorem IsWeightedGIFSContraction.continuous (h : IsWeightedGIFSContraction a ϕ) (j : ι) :
    Continuous (ϕ j) := (h.lipschitzWith_sum j).continuous

/-- Every branch $\phi_j$ of a weighted coordinatewise GIFS contraction is an $m$-step Prešić
contraction on $X$ with weight vector $a$. -/
theorem IsWeightedGIFSContraction.isPresicContraction (h : IsWeightedGIFSContraction a ϕ) (j : ι) :
    IsPresicContraction a (ϕ j) :=
  ⟨h.nonneg, h.sum_lt_one, fun x ↦ h.dist_le j (fun i ↦ x i.castSucc) (fun i ↦ x i.succ)⟩

/-- In the unary case $m = 1$, `Dynamics.liftUnaryIFS w` satisfies `IsWeightedGIFSContraction` with
weight $r \in \mathbb{R}_{\ge 0}$ if and only if $w$ satisfies `IsHyperbolicIFSWith r w`. -/
theorem isWeightedGIFSContraction_liftUnaryIFS_iff {r : ℝ≥0} {w : ι → X → X} :
    IsWeightedGIFSContraction (fun _ : Fin 1 ↦ (r : ℝ)) (liftUnaryIFS w) ↔
      IsHyperbolicIFSWith r w := by
  rw [isWeightedGIFSContraction_iff, isHyperbolicIFSWith_iff]
  refine ⟨fun ⟨_, hlt, hdist⟩ ↦ ⟨by exact_mod_cast (by simpa using hlt : (r : ℝ) < 1), fun j ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [liftUnaryIFS_apply] using hdist j (fun _ ↦ x) (fun _ ↦ y)⟩, fun ⟨hlt, hlip⟩ ↦ ?_⟩
  refine ⟨fun _ ↦ r.coe_nonneg, by simpa using (show (r : ℝ) < 1 by exact_mod_cast hlt),
    fun j x y ↦ by simpa [liftUnaryIFS_apply] using (hlip j).dist_le_mul (x 0) (y 0)⟩

end WeightedContractions

section ProbabilityWeights

variable {ι : Type*} [Fintype ι] {q : ι → ℝ}

/-- A family of real weights $q : \iota \to \mathbb{R}$ over a finite index type $\iota$ is a
system of *strictly positive simplex probability weights* if $q_j > 0$ for all $j \in \iota$ and
$\sum_{j \in \iota} q_j = 1$. -/
def IsProbabilityWeights (q : ι → ℝ) : Prop := (∀ j, 0 < q j) ∧ ∑ j, q j = 1

lemma isProbabilityWeights_def (q : ι → ℝ) :
    IsProbabilityWeights q = ((∀ j, 0 < q j) ∧ ∑ j, q j = 1) := rfl

lemma isProbabilityWeights_iff : IsProbabilityWeights q ↔ (∀ j, 0 < q j) ∧ ∑ j, q j = 1 := Iff.rfl

lemma IsProbabilityWeights.pos (hq : IsProbabilityWeights q) (j : ι) : 0 < q j := hq.1 j

lemma IsProbabilityWeights.nonneg (hq : IsProbabilityWeights q) (j : ι) : 0 ≤ q j := (hq.pos j).le

lemma IsProbabilityWeights.sum_eq_one (hq : IsProbabilityWeights q) : ∑ j, q j = 1 := hq.2

/-- Every probability weight $q_j$ is at most $1$. -/
theorem IsProbabilityWeights.le_one (hq : IsProbabilityWeights q) (j : ι) : q j ≤ 1 :=
  (Finset.single_le_sum (fun k _ ↦ hq.nonneg k) (Finset.mem_univ j)).trans_eq hq.sum_eq_one

/-- Any finite index type carrying probability weights summing to $1$ is nonempty. -/
theorem IsProbabilityWeights.nonempty (hq : IsProbabilityWeights q) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : ∑ j : ι, q j = 0 := by simp
  linarith [hq.sum_eq_one]

/-- The extended nonnegative real weights `ENNReal.ofReal (q j)` sum to $1$. -/
theorem IsProbabilityWeights.sum_ofReal_eq_one (hq : IsProbabilityWeights q) :
    ∑ j : ι, ENNReal.ofReal (q j) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hq.nonneg j), hq.sum_eq_one, ENNReal.ofReal_one]

end ProbabilityWeights

/-! ### Part 2: Generalized $m$-ary Markov operator and $W_1$ contraction inequality -/

section MeasurableMarkovOp

variable {ι X : Type*} [MeasurableSpace X] [Fintype ι] {m : ℕ}

/-- Measure-level generalized $m$-ary Markov operator
$M_{\phi, q}(\mu) = \sum_{j \in \iota} \mathrm{ofReal}(q_j) \cdot (\phi_j)_*(\bigotimes_i \mu_i)$.
-/
noncomputable def gifsMarkovMeasure (ϕ : ι → (Fin m → X) → X) (q : ι → ℝ)
    (μ : Fin m → Measure X) : Measure X :=
  ∑ j : ι, ENNReal.ofReal (q j) • (Measure.pi μ).map (ϕ j)

lemma gifsMarkovMeasure_def (ϕ : ι → (Fin m → X) → X) (q : ι → ℝ) (μ : Fin m → Measure X) :
    gifsMarkovMeasure ϕ q μ = ∑ j : ι, ENNReal.ofReal (q j) • (Measure.pi μ).map (ϕ j) := rfl

/-- Evaluation of `Dynamics.gifsMarkovMeasure` on a measurable set $s \subseteq X$ when every
branch $\phi_j$ is measurable. -/
theorem gifsMarkovMeasure_apply_of_measurable {ϕ : ι → (Fin m → X) → X}
    (hϕ : ∀ j, Measurable (ϕ j)) (q : ι → ℝ) (μ : Fin m → Measure X) {s : Set X}
    (hs : MeasurableSet s) :
    gifsMarkovMeasure ϕ q μ s = ∑ j : ι, ENNReal.ofReal (q j) * (Measure.pi μ) (ϕ j ⁻¹' s) := by
  simp [gifsMarkovMeasure_def, Measure.map_apply (hϕ _) hs]

/-- If $f : X \to \mathbb{R}$ is integrable with respect to $(\phi_j)_*(\bigotimes_i \mu_i)$ for
every $j \in \iota$, then $f$ is integrable with respect to `gifsMarkovMeasure ϕ q μ`. -/
theorem integrable_gifsMarkovMeasure {ϕ : ι → (Fin m → X) → X} (q : ι → ℝ)
    {μ : Fin m → Measure X} {f : X → ℝ}
    (hf : ∀ j, Integrable f ((Measure.pi μ).map (ϕ j))) :
    Integrable f (gifsMarkovMeasure ϕ q μ) := by
  rw [gifsMarkovMeasure_def]
  exact integrable_finsetSum_measure.mpr fun j _ ↦ (hf j).smul_measure ENNReal.ofReal_ne_top

/-- **Bochner Integral Duality Identity**: for nonnegative weights $q_j \ge 0$, measurable branches
$\phi_j$, and any $f : X \to \mathbb{R}$ integrable against every pushforward
$(\phi_j)_*(\bigotimes_i \mu_i)$,
$\int_X f\, \mathrm{d}M_{\phi, q}(\mu) = \sum_{j \in \iota} q_j \int_{X^m} (f \circ \phi_j)\,
\mathrm{d}(\bigotimes_i \mu_i)$. -/
theorem integral_gifsMarkovMeasure {ϕ : ι → (Fin m → X) → X} (hϕ : ∀ j, Measurable (ϕ j))
    {q : ι → ℝ} (hq : ∀ j, 0 ≤ q j) {μ : Fin m → Measure X} {f : X → ℝ}
    (hf : ∀ j, Integrable f ((Measure.pi μ).map (ϕ j))) :
    ∫ x, f x ∂(gifsMarkovMeasure ϕ q μ) =
      ∑ j : ι, q j * ∫ z, f (ϕ j z) ∂(Measure.pi μ) := by
  rw [gifsMarkovMeasure_def,
    integral_finsetSum_measure (fun j _ ↦ (hf j).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hq j),
    integral_map (hϕ j).aemeasurable (hf j).aestronglyMeasurable]

end MeasurableMarkovOp

section TopologicalMarkovOp

variable {ι X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [Fintype ι] {m : ℕ} {ϕ : ι → (Fin m → X) → X} {q : ι → ℝ}

/-- On a second-countable Borel space $X$, if every $\phi_j$ is continuous, $q$ is a system of
probability weights, and each $\mu_i$ is a probability measure, then `gifsMarkovMeasure ϕ q μ` is a
probability measure. -/
theorem isProbabilityMeasure_gifsMarkovMeasure (hϕ : ∀ j, Continuous (ϕ j))
    (hq : IsProbabilityWeights q) (μ : Fin m → Measure X) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (gifsMarkovMeasure ϕ q μ) := by
  refine ⟨?_⟩
  rw [gifsMarkovMeasure_apply_of_measurable (fun j ↦ (hϕ j).measurable) q μ MeasurableSet.univ]
  simp [measure_univ, hq.sum_ofReal_eq_one]

/-- Generalized $m$-ary Markov operator $M_{\mathcal{S}}^{\mathrm{prob}} : (\mathrm{Fin}\,m \to
\mathcal{P}(X)) \to \mathcal{P}(X)$ on `MeasureTheory.ProbabilityMeasure X`. -/
noncomputable def gifsMarkovProbOp (hϕ : ∀ j, Continuous (ϕ j)) (hq : IsProbabilityWeights q)
    (μ : Fin m → ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨gifsMarkovMeasure ϕ q (fun i ↦ (μ i : Measure X)),
    isProbabilityMeasure_gifsMarkovMeasure hϕ hq (fun i ↦ (μ i : Measure X))⟩

lemma gifsMarkovProbOp_def (hϕ : ∀ j, Continuous (ϕ j)) (hq : IsProbabilityWeights q)
    (μ : Fin m → ProbabilityMeasure X) :
    gifsMarkovProbOp hϕ hq μ =
      ⟨gifsMarkovMeasure ϕ q (fun i ↦ (μ i : Measure X)),
        isProbabilityMeasure_gifsMarkovMeasure hϕ hq (fun i ↦ (μ i : Measure X))⟩ := rfl

@[simp, grind =]
lemma coe_gifsMarkovProbOp (hϕ : ∀ j, Continuous (ϕ j)) (hq : IsProbabilityWeights q)
    (μ : Fin m → ProbabilityMeasure X) :
    ((gifsMarkovProbOp hϕ hq μ : ProbabilityMeasure X) : Measure X) =
      gifsMarkovMeasure ϕ q (fun i ↦ (μ i : Measure X)) := rfl

omit [SecondCountableTopology X] [BorelSpace X] [Fintype ι] in
/-- Every bounded continuous function $f : X \to_b \mathbb{R}$ is integrable against each branch
pushforward $(\phi_j)_*(\bigotimes_i \mu_i)$ of finite measures $\mu_i$. -/
theorem integrable_map_pi_boundedContinuousFunction [OpensMeasurableSpace X]
    (ϕ : ι → (Fin m → X) → X) (μ : Fin m → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (f : X →ᵇ ℝ) (j : ι) : Integrable f ((Measure.pi μ).map (ϕ j)) := by
  have : IsFiniteMeasure ((Measure.pi μ).map (ϕ j)) := Measure.isFiniteMeasure_map _ _
  exact f.integrable _

/-- Integral duality identity for bounded continuous test functions $f : X \to_b \mathbb{R}$. -/
theorem integral_gifsMarkovMeasure_boundedContinuousFunction (hϕ : ∀ j, Continuous (ϕ j))
    (hq : ∀ j, 0 ≤ q j) (μ : Fin m → Measure X) [∀ i, IsFiniteMeasure (μ i)] (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(gifsMarkovMeasure ϕ q μ) = ∑ j : ι, q j * ∫ z, f (ϕ j z) ∂(Measure.pi μ) :=
  integral_gifsMarkovMeasure (fun j ↦ (hϕ j).measurable) hq
    (integrable_map_pi_boundedContinuousFunction ϕ μ f)

omit [SecondCountableTopology X] [BorelSpace X] [Fintype ι] in
/-- On a compact space $X$ with measurable open sets, every continuous function
$f \in C(X, \mathbb{R})$ is integrable against $(\phi_j)_*(\bigotimes_i \mu_i)$ for finite $\mu_i$.
-/
theorem integrable_map_pi_continuousMap [CompactSpace X] [OpensMeasurableSpace X]
    (ϕ : ι → (Fin m → X) → X) (μ : Fin m → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (f : C(X, ℝ)) (j : ι) : Integrable f ((Measure.pi μ).map (ϕ j)) := by
  have : IsFiniteMeasure ((Measure.pi μ).map (ϕ j)) := Measure.isFiniteMeasure_map _ _
  exact f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Integral duality identity for continuous test functions $f \in C(X, \mathbb{R})$ on a compact
space $X$. -/
theorem integral_gifsMarkovMeasure_continuousMap [CompactSpace X] (hϕ : ∀ j, Continuous (ϕ j))
    (hq : ∀ j, 0 ≤ q j) (μ : Fin m → Measure X) [∀ i, IsFiniteMeasure (μ i)] (f : C(X, ℝ)) :
    ∫ x, f x ∂(gifsMarkovMeasure ϕ q μ) = ∑ j : ι, q j * ∫ z, f (ϕ j z) ∂(Measure.pi μ) :=
  integral_gifsMarkovMeasure (fun j ↦ (hϕ j).measurable) hq
    (integrable_map_pi_continuousMap ϕ μ f)

/-- Null-complement persistence for `Dynamics.gifsMarkovMeasure`: if $\mu_i(S_i^c) = 0$ for Borel
sets $S_i \subseteq X$ and every continuous $\phi_j$ maps $\prod_i S_i$ into a Borel set
$T \subseteq X$, then $M_{\phi, q}(\mu)(T^c) = 0$. -/
theorem gifsMarkovMeasure_compl_eq_zero (hϕ : ∀ j, Continuous (ϕ j)) {S : Fin m → Set X}
    (hS : ∀ i, MeasurableSet (S i)) {T : Set X} (hT : MeasurableSet T)
    {μ : Fin m → Measure X} [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, μ i (S i)ᶜ = 0)
    (hmaps : ∀ j : ι, MapsTo (ϕ j) (Set.pi Set.univ S) T) :
    gifsMarkovMeasure ϕ q μ Tᶜ = 0 := by
  have hpi_compl : (Measure.pi μ) (Set.pi Set.univ S)ᶜ = 0 := by
    have hsub : (Set.pi Set.univ S)ᶜ ⊆ ⋃ i : Fin m, (fun z : Fin m → X ↦ z i) ⁻¹' (S i)ᶜ := by
      intro z hz; simp only [mem_compl_iff, mem_univ_pi, not_forall] at hz
      exact let ⟨i, hi⟩ := hz; mem_iUnion.mpr ⟨i, hi⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    rw [← Measure.map_apply (measurable_pi_apply i) (hS i).compl,
      (MeasureTheory.measurePreserving_eval μ i).map_eq, hμ i]
  rw [gifsMarkovMeasure_apply_of_measurable (fun j ↦ (hϕ j).measurable) q μ hT.compl]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj0 : (Measure.pi μ) (ϕ j ⁻¹' Tᶜ) = 0 :=
    measure_mono_null (show ϕ j ⁻¹' Tᶜ ⊆ (Set.pi Set.univ S)ᶜ from
      fun z hz hmem ↦ hz (hmaps j hmem)) hpi_compl
  rw [hj0, mul_zero]

end TopologicalMarkovOp

section PseudoMetricMarkovOp

variable {ι X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {m : ℕ}

/-- If $\mu_0, \dots, \mu_{m-1}$ are Borel probability measures with finite first moment on a
second-countable pseudometric space $X$, then $\bigotimes_{i=0}^{m-1} \mu_i$ has finite first moment
with respect to the supremum pseudometric on $\mathrm{Fin}\,m \to X$. -/
theorem hasFiniteMoment_one_pi (μ : Fin m → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, HasFiniteMoment 1 (μ i)) : HasFiniteMoment 1 (Measure.pi μ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine hasFiniteMoment_def.mpr ⟨Fin.elim0, ?_⟩
    have hzero : (fun z : Fin 0 → X ↦ edist Fin.elim0 z) = fun _ ↦ 0 := by
      ext z; simp [Subsingleton.elim z Fin.elim0]
    rw [hzero]; exact MemLp.zero
  · obtain ⟨x₀, _⟩ := hasFiniteMoment_def.mp (hμ ⟨0, hm⟩)
    refine hasFiniteMoment_def.mpr
      ⟨fun _ ↦ x₀, memLp_dist_iff_memLp_edist.mp (memLp_one_iff_integrable.mpr ?_)⟩
    have coord_int : ∀ i : Fin m, Integrable (fun z : Fin m → X ↦ dist (z i) x₀) (Measure.pi μ) :=
      fun i ↦ (MeasureTheory.measurePreserving_eval μ i).integrable_comp_of_integrable
        (memLp_one_iff_integrable.mp (memLp_dist_iff_memLp_edist.mpr
          ((hμ i).memLp measurable_edist_right.aestronglyMeasurable)))
    refine (integrable_finsetSum' Finset.univ fun i _ ↦ coord_int i).mono'
      (continuous_id.dist continuous_const).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    simp only [Real.norm_eq_abs, Finset.sum_apply, abs_of_nonneg dist_nonneg]
    rw [dist_pi_le_iff (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)]
    exact fun i ↦ Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_univ i)

/-- Pushing $\bigotimes_i \mu_i$ forward by a Lipschitz map $\psi : (\mathrm{Fin}\,m \to X) \to X$
preserves finite first moment. -/
theorem hasFiniteMoment_one_map_pi_of_lipschitzWith (μ : Fin m → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, HasFiniteMoment 1 (μ i))
    {L : ℝ≥0} {ψ : (Fin m → X) → X} (hψ : LipschitzWith L ψ) :
    HasFiniteMoment 1 ((Measure.pi μ).map ψ) :=
  (hasFiniteMoment_one_pi μ hμ).map (fun _ ↦ measurable_edist_right) hψ.continuous.measurable hψ

/-- Every Lipschitz function $f : X \to \mathbb{R}$ is integrable against $(\phi_j)_*(\bigotimes_i
\mu_i)$ when each $\mu_i$ is a probability measure with finite first moment and $\phi_j$ is
Lipschitz. -/
theorem integrable_map_pi_of_lipschitzWith {L : ι → ℝ≥0} {ϕ : ι → (Fin m → X) → X}
    (hϕ : ∀ j, LipschitzWith (L j) (ϕ j)) (μ : Fin m → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, HasFiniteMoment 1 (μ i))
    {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f) (j : ι) :
    Integrable f ((Measure.pi μ).map (ϕ j)) := by
  have : IsProbabilityMeasure ((Measure.pi μ).map (ϕ j)) :=
    (Measure.isProbabilityMeasure_map_iff (hϕ j).continuous.measurable.aemeasurable).mpr
      inferInstance
  exact (hasFiniteMoment_one_map_pi_of_lipschitzWith μ hμ (hϕ j)).integrable_of_lipschitzWith hf

/-- Integral duality identity for Lipschitz test functions $f : X \to \mathbb{R}$ when each $\mu_i$
is a probability measure with finite first moment and each branch $\phi_j$ is Lipschitz. -/
theorem integral_gifsMarkovMeasure_of_lipschitzWith [Fintype ι] {L : ι → ℝ≥0}
    {ϕ : ι → (Fin m → X) → X} (hϕ : ∀ j, LipschitzWith (L j) (ϕ j)) {q : ι → ℝ}
    (hq : ∀ j, 0 ≤ q j) (μ : Fin m → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, HasFiniteMoment 1 (μ i)) {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f) :
    ∫ x, f x ∂(gifsMarkovMeasure ϕ q μ) = ∑ j : ι, q j * ∫ z, f (ϕ j z) ∂(Measure.pi μ) :=
  integral_gifsMarkovMeasure (fun j ↦ (hϕ j).continuous.measurable) hq
    (integrable_map_pi_of_lipschitzWith hϕ μ hμ hf)

omit [SecondCountableTopology X] [BorelSpace X] in
private lemma hasFiniteMoment_finset_sum [OpensMeasurableSpace X] {s : Finset ι} (hs : s.Nonempty)
    {ν : ι → Measure X} [∀ j, IsFiniteMeasure (ν j)] (hν : ∀ j ∈ s, HasFiniteMoment 1 (ν j)) :
    HasFiniteMoment 1 (∑ j ∈ s, ν j) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simpa using hν j (Finset.mem_singleton_self j)
  | cons j t _ _ ih =>
    rw [Finset.sum_cons]
    have : IsFiniteMeasure (∑ k ∈ t, ν k) := inferInstance
    exact (hν j (Finset.mem_cons_self j t)).add_measure
      (ih fun k hk ↦ hν k (Finset.mem_cons_of_mem hk))

variable [Fintype ι] {a : Fin m → ℝ} {ϕ : ι → (Fin m → X) → X} {q : ι → ℝ}

/-- Under `IsWeightedGIFSContraction a ϕ` and `IsProbabilityWeights q`, `gifsMarkovMeasure ϕ q μ`
preserves `TauCeti.HasFiniteMoment 1` whenever every $\mu_i$ is a probability measure with finite
first moment. -/
theorem hasFiniteMoment_one_gifsMarkovMeasure (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) (μ : Fin m → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, HasFiniteMoment 1 (μ i)) : HasFiniteMoment 1 (gifsMarkovMeasure ϕ q μ) := by
  have := hq.nonempty
  have : ∀ j : ι, IsProbabilityMeasure ((Measure.pi μ).map (ϕ j)) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (hϕ.continuous j).measurable.aemeasurable).mpr
      inferInstance
  have : ∀ j : ι, IsFiniteMeasure (ENNReal.ofReal (q j) • (Measure.pi μ).map (ϕ j)) := fun _ ↦
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [gifsMarkovMeasure_def]
  exact hasFiniteMoment_finset_sum Finset.univ_nonempty fun j _ ↦
    (hasFiniteMoment_one_map_pi_of_lipschitzWith μ hμ (hϕ.lipschitzWith_sum j)).smul_measure
      ENNReal.ofReal_ne_top

/-- Generalized $m$-ary Markov operator
$M_{\mathcal{S}} : (\mathrm{Fin}\,m \to \mathcal{P}_1(X)) \to \mathcal{P}_1(X)$ on
`TauCeti.WassersteinSpace 1 X`. -/
noncomputable def gifsMarkovOp (hϕ : IsWeightedGIFSContraction a ϕ) (hq : IsProbabilityWeights q)
    (μ : Fin m → WassersteinSpace 1 X) : WassersteinSpace 1 X :=
  WassersteinSpace.mk (gifsMarkovProbOp hϕ.continuous hq fun i ↦ (μ i : ProbabilityMeasure X))
    (by
      rw [coe_gifsMarkovProbOp]
      exact hasFiniteMoment_one_gifsMarkovMeasure hϕ hq _ fun i ↦ (μ i).hasFiniteMoment)

lemma gifsMarkovOp_def (hϕ : IsWeightedGIFSContraction a ϕ) (hq : IsProbabilityWeights q)
    (μ : Fin m → WassersteinSpace 1 X) :
    gifsMarkovOp hϕ hq μ =
      WassersteinSpace.mk (gifsMarkovProbOp hϕ.continuous hq fun i ↦ (μ i : ProbabilityMeasure X))
        (by
          rw [coe_gifsMarkovProbOp]
          exact hasFiniteMoment_one_gifsMarkovMeasure hϕ hq _ fun i ↦ (μ i).hasFiniteMoment) := rfl

@[simp, grind =]
lemma toProbabilityMeasure_gifsMarkovOp (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) (μ : Fin m → WassersteinSpace 1 X) :
    ((gifsMarkovOp hϕ hq μ : WassersteinSpace 1 X) : ProbabilityMeasure X) =
      gifsMarkovProbOp hϕ.continuous hq (fun i ↦ (μ i : ProbabilityMeasure X)) :=
  WassersteinSpace.coe_mk _ _

lemma coe_toMeasure_gifsMarkovOp (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) (μ : Fin m → WassersteinSpace 1 X) :
    (((gifsMarkovOp hϕ hq μ : WassersteinSpace 1 X) : ProbabilityMeasure X) : Measure X) =
      gifsMarkovMeasure ϕ q (fun i ↦ ((μ i : ProbabilityMeasure X) : Measure X)) := by
  rw [toProbabilityMeasure_gifsMarkovOp, coe_gifsMarkovProbOp]

/-- Expectation identity for `Dynamics.gifsMarkovOp` against any Lipschitz test function
$f : X \to \mathbb{R}$. -/
theorem integral_gifsMarkovOp_of_lipschitzWith (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) (μ : Fin m → WassersteinSpace 1 X) {K : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith K f) :
    ∫ x, f x ∂(((gifsMarkovOp hϕ hq μ : WassersteinSpace 1 X) : ProbabilityMeasure X) : Measure X) =
      ∑ j : ι, q j * ∫ z, f (ϕ j z)
        ∂(Measure.pi fun i ↦ ((μ i : ProbabilityMeasure X) : Measure X)) := by
  rw [coe_toMeasure_gifsMarkovOp]
  exact integral_gifsMarkovMeasure_of_lipschitzWith hϕ.lipschitzWith_sum hq.nonneg _
    (fun i ↦ (μ i).hasFiniteMoment) hf

end PseudoMetricMarkovOp

section StandardBorelContraction

variable {ι X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [StandardBorelSpace X] [Fintype ι] {m : ℕ}
  {a : Fin m → ℝ} {ϕ : ι → (Fin m → X) → X} {q : ι → ℝ}

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
  [Fintype ι] in
private lemma lipschitzWith_one_finCons {r : ℕ} (x : X) :
    LipschitzWith 1 (fun y : Fin r → X ↦ Fin.cons (α := fun _ ↦ X) x y) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  exact fun i ↦ Fin.cases (by simp) (fun j ↦ by simpa using dist_le_pi_dist y₁ y₂ j) i

omit [Fintype ι] in
private lemma integral_sub_integral_le_mul_dist_wasserstein {c : ℝ} (hc : 0 ≤ c) {h : X → ℝ}
    (hh : ∀ x₁ x₂ : X, |h x₁ - h x₂| ≤ c * dist x₁ x₂) (μ ν : WassersteinSpace 1 X) :
    ∫ x, h x ∂((μ : ProbabilityMeasure X) : Measure X) -
      ∫ x, h x ∂((ν : ProbabilityMeasure X) : Measure X) ≤ c * dist μ ν := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rcases isEmpty_or_nonempty X with hX | hne
    · exact False.elim ((WassersteinSpace.isEmpty_of_isEmpty (X := X) (p := 1)).false μ)
    · obtain ⟨x₀⟩ := hne
      have hconst : h = fun _ ↦ h x₀ := funext fun x ↦ sub_eq_zero.mp <| abs_nonpos_iff.mp <| by
        simpa using hh x x₀
      rw [hconst, zero_mul]; simp
  · let g : X → ℝ := fun x ↦ c⁻¹ * h x
    have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hc_pos)]
      exact (mul_le_mul_of_nonneg_left (hh x₁ x₂) (inv_pos.mpr hc_pos).le).trans_eq
        (inv_mul_cancel_left₀ hc_pos.ne' _)
    have hdual := ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip
      (μ.hasFiniteMoment.integrable_of_lipschitzWith hg_lip)
      (ν.hasFiniteMoment.integrable_of_lipschitzWith hg_lip)
    rw [← WassersteinSpace.edist_def, edist_dist] at hdual
    have hg_bound : ∫ x, g x ∂((μ : ProbabilityMeasure X) : Measure X) -
        ∫ x, g x ∂((ν : ProbabilityMeasure X) : Measure X) ≤ dist μ ν := by
      by_cases hneg : ∫ x, g x ∂((μ : ProbabilityMeasure X) : Measure X) -
          ∫ x, g x ∂((ν : ProbabilityMeasure X) : Measure X) ≤ 0
      · exact hneg.trans dist_nonneg
      · exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hdual
    have hmul (ρ : Measure X) : ∫ x, h x ∂ρ = c * ∫ x, g x ∂ρ := by
      have hh_eq : h = fun x ↦ c * g x := funext fun x ↦ (mul_inv_cancel_left₀ hc_pos.ne' _).symm
      conv_lhs => rw [hh_eq]
      exact integral_const_mul c g
    rw [hmul, hmul, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hg_bound hc_pos.le

omit [PseudoMetricSpace X] [SecondCountableTopology X] [BorelSpace X] [StandardBorelSpace X]
  [Fintype ι] in
private lemma integral_pi_succ_eq {r : ℕ} (ρ : Fin (r + 1) → Measure X) [∀ i, SigmaFinite (ρ i)]
    {g : (Fin (r + 1) → X) → ℝ} :
    ∫ z, g z ∂(Measure.pi ρ) =
      ∫ p : X × (Fin r → X), g (Fin.cons p.1 p.2)
        ∂((ρ 0).prod (Measure.pi fun i : Fin r ↦ ρ i.succ)) := by
  have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove ρ 0).symm
  have hsucc : (fun j : Fin r ↦ ρ (Fin.succAbove 0 j)) = fun i : Fin r ↦ ρ i.succ := by ext j; simp
  have heq : (fun p : X × (Fin r → X) ↦ g (Fin.cons p.1 p.2)) =
      g ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ X) 0).symm := by
    ext ⟨x, y⟩; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  rw [← hsucc, heq]
  exact (hmp.integral_comp' g).symm

omit [Fintype ι] in
/-- **Product Expectation Coordinatewise Contraction Bound**: for nonnegative weights
$a : \mathrm{Fin}\,m \to \mathbb{R}$, any Lipschitz function $g : (\mathrm{Fin}\,m \to X) \to
\mathbb{R}$ satisfying $|g(x) - g(y)| \le \sum_{i=0}^{m-1} a_i\, d(x_i, y_i)$, and any tuples
$\mu, \nu : \mathrm{Fin}\,m \to \mathcal{P}_1(X)$,
$\int g\, \mathrm{d}(\bigotimes_i \mu_i) - \int g\, \mathrm{d}(\bigotimes_i \nu_i) \le
\sum_{i=0}^{m-1} a_i\, W_1(\mu_i, \nu_i)$. -/
theorem integral_pi_sub_integral_pi_le (ha : ∀ i, 0 ≤ a i) {K : ℝ≥0} {g : (Fin m → X) → ℝ}
    (hg_lip : LipschitzWith K g)
    (hg : ∀ x y : Fin m → X, |g x - g y| ≤ ∑ i : Fin m, a i * dist (x i) (y i))
    (μ ν : Fin m → WassersteinSpace 1 X) :
    ∫ z, g z ∂(Measure.pi fun i ↦ ((μ i : ProbabilityMeasure X) : Measure X)) -
      ∫ z, g z ∂(Measure.pi fun i ↦ ((ν i : ProbabilityMeasure X) : Measure X)) ≤
        ∑ i : Fin m, a i * dist (μ i) (ν i) := by
  induction m with
  | zero =>
    have hpi : (fun i : Fin 0 ↦ ((μ i : ProbabilityMeasure X) : Measure X)) =
        fun i : Fin 0 ↦ ((ν i : ProbabilityMeasure X) : Measure X) := Subsingleton.elim _ _
    simp [hpi]
  | succ r ih =>
    let w : Fin (r + 1) → WassersteinSpace 1 X := Fin.cases (ν 0) (fun i ↦ μ i.succ)
    let μ' : Fin (r + 1) → Measure X := fun i ↦ ((μ i : ProbabilityMeasure X) : Measure X)
    let w' : Fin (r + 1) → Measure X := fun i ↦ ((w i : ProbabilityMeasure X) : Measure X)
    let ν' : Fin (r + 1) → Measure X := fun i ↦ ((ν i : ProbabilityMeasure X) : Measure X)
    have int_pi (ρ : Fin (r + 1) → WassersteinSpace 1 X) :
        Integrable (fun p : X × (Fin r → X) ↦ g (Fin.cons p.1 p.2))
          ((((ρ 0 : ProbabilityMeasure X) : Measure X)).prod
            (Measure.pi fun i : Fin r ↦ ((ρ i.succ : ProbabilityMeasure X) : Measure X))) := by
      let ρ' : Fin (r + 1) → Measure X := fun i ↦ ((ρ i : ProbabilityMeasure X) : Measure X)
      have hg_int : Integrable g (Measure.pi ρ') :=
        (hasFiniteMoment_one_pi ρ' fun i ↦ (ρ i).hasFiniteMoment).integrable_of_lipschitzWith hg_lip
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove ρ' 0).symm
      have hsucc : (fun j : Fin r ↦ ρ' (Fin.succAbove 0 j)) = fun i : Fin r ↦ ρ' i.succ := by
        ext j; simp
      have heq : (fun p : X × (Fin r → X) ↦ g (Fin.cons p.1 p.2)) =
          g ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ X) 0).symm := by
        ext ⟨x, y⟩; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      rw [← hsucc, heq]
      exact hmp.integrable_comp_of_integrable hg_int
    have hμ_int := int_pi μ
    have hw_int : Integrable (fun p : X × (Fin r → X) ↦ g (Fin.cons p.1 p.2))
        ((ν' 0).prod (Measure.pi fun i : Fin r ↦ μ' i.succ)) := by
      simpa [w, w', μ', ν'] using int_pi w
    have hν_int := int_pi ν
    have hw0 : w' 0 = ν' 0 := rfl
    have hws : (fun i : Fin r ↦ w' i.succ) = fun i : Fin r ↦ μ' i.succ := rfl
    have hhead : ∫ z, g z ∂(Measure.pi μ') - ∫ z, g z ∂(Measure.pi w') ≤
        a 0 * dist (μ 0) (ν 0) := by
      rw [integral_pi_succ_eq μ', integral_pi_succ_eq w', hw0, hws, integral_prod_symm _ hμ_int,
        integral_prod_symm _ hw_int, ← integral_sub hμ_int.integral_prod_right
          hw_int.integral_prod_right]
      refine (integral_mono (hμ_int.integral_prod_right.sub hw_int.integral_prod_right)
        (integrable_const _) fun y ↦ integral_sub_integral_le_mul_dist_wasserstein (ha 0)
          (fun x₁ x₂ ↦ (hg (Fin.cons x₁ y) (Fin.cons x₂ y)).trans
            (by rw [Fin.sum_univ_succ]; simp)) (μ 0) (ν 0)).trans_eq (by simp)
    have htail : ∫ z, g z ∂(Measure.pi w') - ∫ z, g z ∂(Measure.pi ν') ≤
        ∑ i : Fin r, a i.succ * dist (μ i.succ) (ν i.succ) := by
      rw [integral_pi_succ_eq w', integral_pi_succ_eq ν', hw0, hws, integral_prod _ hw_int,
        integral_prod _ hν_int, ← integral_sub hw_int.integral_prod_left hν_int.integral_prod_left]
      refine (integral_mono (hw_int.integral_prod_left.sub hν_int.integral_prod_left)
        (integrable_const (∑ i : Fin r, a i.succ * dist (μ i.succ) (ν i.succ)))
        fun x ↦ ?_).trans_eq (by simp)
      have hg_cons : LipschitzWith K (fun y : Fin r → X ↦ g (Fin.cons x y)) := by
        simpa only [mul_one, Function.comp_def] using hg_lip.comp (lipschitzWith_one_finCons x)
      exact ih (fun i ↦ ha i.succ) hg_cons
        (fun y₁ y₂ ↦ (hg (Fin.cons x y₁) (Fin.cons x y₂)).trans (by rw [Fin.sum_univ_succ]; simp))
        (fun i ↦ μ i.succ) (fun i ↦ ν i.succ)
    rw [Fin.sum_univ_succ]; linarith

/-- **Fundamental Coordinatewise $W_1$ Contraction Inequality**: on any second-countable standard
Borel pseudometric space $X$ (in particular, any Polish metric space), for all
$\mu, \nu : \mathrm{Fin}\,m \to \mathcal{P}_1(X)$,
$W_1(M_{\mathcal{S}}(\mu), M_{\mathcal{S}}(\nu)) \le \sum_{i=0}^{m-1} a_i\, W_1(\mu_i, \nu_i)$. -/
theorem dist_gifsMarkovOp_le (hϕ : IsWeightedGIFSContraction a ϕ) (hq : IsProbabilityWeights q)
    (μ ν : Fin m → WassersteinSpace 1 X) :
    dist (gifsMarkovOp hϕ hq μ) (gifsMarkovOp hϕ hq ν) ≤ ∑ i : Fin m, a i * dist (μ i) (ν i) := by
  let R : ℝ := ∑ i : Fin m, a i * dist (μ i) (ν i)
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hϕ.nonneg i) dist_nonneg
  rw [WassersteinSpace.dist_def]
  have hed : wassersteinEDist 1
      (((gifsMarkovOp hϕ hq μ : WassersteinSpace 1 X) : ProbabilityMeasure X) : Measure X)
      (((gifsMarkovOp hϕ hq ν : WassersteinSpace 1 X) : ProbabilityMeasure X) : Measure X) ≤
        ENNReal.ofReal R := by
    rw [wassersteinEDist_one_eq_iSup (gifsMarkovOp hϕ hq μ).hasFiniteMoment
      (gifsMarkovOp hϕ hq ν).hasFiniteMoment]
    refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
    rw [integral_gifsMarkovOp_of_lipschitzWith hϕ hq μ hf,
      integral_gifsMarkovOp_of_lipschitzWith hϕ hq ν hf, ← Finset.sum_sub_distrib]
    calc ∑ j : ι, (q j * ∫ z, f (ϕ j z)
            ∂(Measure.pi fun i ↦ ((μ i : ProbabilityMeasure X) : Measure X)) -
          q j * ∫ z, f (ϕ j z)
            ∂(Measure.pi fun i ↦ ((ν i : ProbabilityMeasure X) : Measure X)))
        = ∑ j : ι, q j * (∫ z, f (ϕ j z)
            ∂(Measure.pi fun i ↦ ((μ i : ProbabilityMeasure X) : Measure X)) -
          ∫ z, f (ϕ j z)
            ∂(Measure.pi fun i ↦ ((ν i : ProbabilityMeasure X) : Measure X))) :=
          Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
      _ ≤ ∑ j : ι, q j * R := by
          gcongr with j
          · exact hq.nonneg j
          · refine integral_pi_sub_integral_pi_le hϕ.nonneg
              (hf.comp (hϕ.lipschitzWith_sum j)) (fun x y ↦ ?_) μ ν
            calc |f (ϕ j x) - f (ϕ j y)|
                = dist (f (ϕ j x)) (f (ϕ j y)) := (Real.dist_eq _ _).symm
              _ ≤ (1 : ℝ≥0) * dist (ϕ j x) (ϕ j y) := hf.dist_le_mul _ _
              _ ≤ ∑ i : Fin m, a i * dist (x i) (y i) := by simpa using hϕ.dist_le j x y
      _ = R := by rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]
  simpa only [ENNReal.toReal_ofReal hR] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hed

/-- `Dynamics.gifsMarkovOp` is an $m$-step Prešić contraction on `TauCeti.WassersteinSpace 1 X` with
weight vector $a$. -/
theorem isPresicContraction_gifsMarkovOp (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) : IsPresicContraction a (gifsMarkovOp hϕ hq) :=
  ⟨hϕ.nonneg, hϕ.sum_lt_one,
    fun μ ↦ dist_gifsMarkovOp_le hϕ hq (fun i ↦ μ i.castSucc) (fun i ↦ μ i.succ)⟩

/-- `Dynamics.gifsMarkovOp` is $(\sum_{i=0}^{m-1} a_i)$-Lipschitz with respect to the supremum
pseudometric on $\mathrm{Fin}\,m \to \mathcal{P}_1(X)$. -/
theorem lipschitzWith_gifsMarkovOp (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) :
    LipschitzWith ⟨∑ i, a i, hϕ.sum_nonneg⟩ (gifsMarkovOp hϕ hq) := by
  refine LipschitzWith.of_dist_le_mul fun μ ν ↦ ?_
  calc dist (gifsMarkovOp hϕ hq μ) (gifsMarkovOp hϕ hq ν)
      ≤ ∑ i : Fin m, a i * dist (μ i) (ν i) := dist_gifsMarkovOp_le hϕ hq μ ν
    _ ≤ ∑ i : Fin m, a i * dist μ ν := by
        gcongr with i; exacts [hϕ.nonneg i, dist_le_pi_dist μ ν i]
    _ = (∑ i : Fin m, a i) * dist μ ν := (Finset.sum_mul _ _ _).symm

/-- Continuity of `Dynamics.gifsMarkovOp` on $\mathrm{Fin}\,m \to \mathcal{P}_1(X)$. -/
theorem continuous_gifsMarkovOp (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) : Continuous (gifsMarkovOp hϕ hq) :=
  (lipschitzWith_gifsMarkovOp hϕ hq).continuous

/-- Head-versus-tail slice $W_1$ contraction bound for $m = r + 1$ using `Fin.cases`. -/
theorem dist_gifsMarkovOp_cases_le {r : ℕ} {a : Fin (r + 1) → ℝ}
    {ϕ : ι → (Fin (r + 1) → X) → X} (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) (μ₁ μ₂ ν₁ ν₂ : WassersteinSpace 1 X) :
    dist (gifsMarkovOp hϕ hq (Fin.cases μ₁ (fun _ ↦ ν₁)))
      (gifsMarkovOp hϕ hq (Fin.cases μ₂ (fun _ ↦ ν₂))) ≤
        a 0 * dist μ₁ μ₂ + (∑ i : Fin r, a i.succ) * dist ν₁ ν₂ := by
  refine (dist_gifsMarkovOp_le hϕ hq _ _).trans_eq ?_
  rw [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_zero, Finset.sum_mul]; simp

/-- Head-versus-tail slice $W_1$ contraction bound for general $m \ge 1$ (`[NeZero m]`) using
`fun i : Fin m ↦ if i = 0 then μ else ν`. -/
theorem dist_gifsMarkovOp_ite_zero_le [NeZero m] (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) (μ₁ μ₂ ν₁ ν₂ : WassersteinSpace 1 X) :
    dist (gifsMarkovOp hϕ hq (fun i : Fin m ↦ if i = 0 then μ₁ else ν₁))
      (gifsMarkovOp hϕ hq (fun i : Fin m ↦ if i = 0 then μ₂ else ν₂)) ≤
        a 0 * dist μ₁ μ₂ + (∑ i ∈ Finset.univ.erase 0, a i) * dist ν₁ ν₂ := by
  refine (dist_gifsMarkovOp_le hϕ hq _ _).trans_eq ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m)), Finset.sum_mul]
  simp only [↓reduceIte]
  refine congr_arg (a 0 * dist μ₁ μ₂ + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  simp [Finset.ne_of_mem_erase hi]

omit [Fintype ι] in
/-- For any closed subset $A \subseteq X$, the set of laws $\mu \in \mathcal{P}_1(X)$ assigning zero
mass to $A^c$ is closed in `TauCeti.WassersteinSpace 1 X`. -/
theorem isClosed_setOf_measure_compl_eq_zero {A : Set X} (hA : IsClosed A) :
    IsClosed {μ : WassersteinSpace 1 X | ((μ : ProbabilityMeasure X) : Measure X) Aᶜ = 0} := by
  have hlsc_prob : LowerSemicontinuous (fun ν : ProbabilityMeasure X ↦ (ν : Measure X) Aᶜ) := by
    have heq : (fun ν : ProbabilityMeasure X ↦ (ν : Measure X) Aᶜ) =
        fun ν : ProbabilityMeasure X ↦ ∫⁻ x, Aᶜ.indicator (1 : X → ℝ≥0∞) x ∂(ν : Measure X) :=
      funext fun _ ↦ (lintegral_indicator_one hA.isOpen_compl.measurableSet).symm
    rw [heq]
    exact lowerSemicontinuous_lintegral_probabilityMeasure
      (hA.isOpen_compl.lowerSemicontinuous_indicator zero_le_one)
  have hset : {μ : WassersteinSpace 1 X | ((μ : ProbabilityMeasure X) : Measure X) Aᶜ = 0} =
      {μ : WassersteinSpace 1 X | ((μ : ProbabilityMeasure X) : Measure X) Aᶜ ≤ 0} := by
    ext μ; exact nonpos_iff_eq_zero.symm
  rw [hset]
  exact (hlsc_prob.comp WassersteinSpace.continuous_toProbabilityMeasure).isClosed_preimage 0

end StandardBorelContraction

/-! ### Part 3: Generalized Hutchinson measure theorem, support identity, and slice invariance -/

section HutchinsonMeasureAndSupport

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [Fintype ι] {m : ℕ}
  {a : Fin m → ℝ} {ϕ : ι → (Fin m → X) → X} {q : ι → ℝ}

omit [Nonempty X] in
/-- The diagonal Markov operator `presicDiag (gifsMarkovOp hϕ hq)` is a Banach contraction on
`TauCeti.WassersteinSpace 1 X` with factor $\sum_{i=0}^{m-1} a_i < 1$. -/
theorem contractingWith_presicDiag_gifsMarkovOp (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) :
    ContractingWith ⟨∑ i, a i, hϕ.sum_nonneg⟩ (presicDiag (gifsMarkovOp hϕ hq)) :=
  PaperLib.IsPresicContraction.contractingWith_presicDiag
    (isPresicContraction_gifsMarkovOp hϕ hq)

omit [Nonempty X] in
/-- For every fixed $\nu \in \mathcal{P}_1(X)$ and $m \ge 1$, the head-slice operator
$\mu \mapsto M_{\mathcal{S}}(\mu, \nu, \dots, \nu)$ is a Banach contraction on
`TauCeti.WassersteinSpace 1 X` with factor $a_0 < 1$. -/
theorem contractingWith_gifsMarkovOp_ite_zero [NeZero m] (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) (ν : WassersteinSpace 1 X) :
    ContractingWith ⟨a 0, hϕ.nonneg 0⟩
      (fun μ ↦ gifsMarkovOp hϕ hq (fun i : Fin m ↦ if i = 0 then μ else ν)) := by
  refine ⟨Subtype.mk_lt_mk.mpr (hϕ.lt_one 0), LipschitzWith.of_dist_le_mul fun μ₁ μ₂ ↦ ?_⟩
  refine (dist_gifsMarkovOp_ite_zero_le hϕ hq μ₁ μ₂ ν ν).trans ?_
  simp only [dist_self, mul_zero, add_zero]
  exact le_rfl

/-- The unique generalized Hutchinson (invariant) measure $\mu_{\mathcal{S}} \in \mathcal{P}_1(X)$
of a weighted coordinatewise GIFS contraction $\phi$ with probability weights $q$ on a nonempty
complete separable metric space $X$. -/
noncomputable def gifsHutchinsonMeasure (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) : WassersteinSpace 1 X :=
  PaperLib.IsPresicContraction.fixedPoint (isPresicContraction_gifsMarkovOp hϕ hq)

lemma gifsHutchinsonMeasure_def (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) :
    gifsHutchinsonMeasure hϕ hq =
      PaperLib.IsPresicContraction.fixedPoint (isPresicContraction_gifsMarkovOp hϕ hq) := rfl

/-- `Dynamics.gifsHutchinsonMeasure` is a Prešić fixed point of `Dynamics.gifsMarkovOp`. -/
theorem isPresicFixedPoint_gifsHutchinsonMeasure (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) :
    IsPresicFixedPoint (gifsMarkovOp hϕ hq) (gifsHutchinsonMeasure hϕ hq) :=
  PaperLib.IsPresicContraction.isPresicFixedPoint_fixedPoint
    (isPresicContraction_gifsMarkovOp hϕ hq)

/-- Self-similarity equation $M_{\mathcal{S}}(\mu_{\mathcal{S}}, \dots, \mu_{\mathcal{S}}) =
\mu_{\mathcal{S}}$ for `Dynamics.gifsHutchinsonMeasure`. -/
@[simp, grind =]
theorem gifsMarkovOp_const_gifsHutchinsonMeasure (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) :
    gifsMarkovOp hϕ hq (fun _ ↦ gifsHutchinsonMeasure hϕ hq) = gifsHutchinsonMeasure hϕ hq :=
  isPresicFixedPoint_iff.mp (isPresicFixedPoint_gifsHutchinsonMeasure hϕ hq)

/-- Every fixed point $\mu$ of $M_{\mathcal{S}}(\mu, \dots, \mu) = \mu$ equals
`Dynamics.gifsHutchinsonMeasure hϕ hq`. -/
theorem eq_gifsHutchinsonMeasure_of_gifsMarkovOp_const_eq (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) {μ : WassersteinSpace 1 X}
    (hμ : gifsMarkovOp hϕ hq (fun _ ↦ μ) = μ) : μ = gifsHutchinsonMeasure hϕ hq :=
  PaperLib.IsPresicContraction.fixedPoint_unique
    (isPresicContraction_gifsMarkovOp hϕ hq) (isPresicFixedPoint_iff.mpr hμ)

/-- **Mihail–Miculescu / Strobin Generalized Hutchinson Measure Theorem (Existence and
Uniqueness)**: there exists a unique $\mu \in \mathcal{P}_1(X)$ satisfying
$M_{\mathcal{S}}(\mu, \dots, \mu) = \mu$. -/
theorem existsUnique_fixedPoint_gifsMarkovOp (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) :
    ∃! μ : WassersteinSpace 1 X, gifsMarkovOp hϕ hq (fun _ ↦ μ) = μ :=
  ⟨gifsHutchinsonMeasure hϕ hq, gifsMarkovOp_const_gifsHutchinsonMeasure hϕ hq,
    fun _ hμ ↦ eq_gifsHutchinsonMeasure_of_gifsMarkovOp_const_eq hϕ hq hμ⟩

/-- Diagonal Picard iterates of `presicDiag (gifsMarkovOp hϕ hq)` converge in $W_1$ to
`Dynamics.gifsHutchinsonMeasure hϕ hq` from any initial $\mu_0 \in \mathcal{P}_1(X)$. -/
theorem tendsto_iterate_presicDiag_gifsMarkovOp (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) (μ₀ : WassersteinSpace 1 X) :
    Tendsto (fun k ↦ (presicDiag (gifsMarkovOp hϕ hq))^[k] μ₀) atTop
      (𝓝 (gifsHutchinsonMeasure hϕ hq)) :=
  PaperLib.IsPresicContraction.tendsto_iterate_presicDiag
    (isPresicContraction_gifsMarkovOp hϕ hq) μ₀

/-- **Multi-Step Prešić Convergence**: for $m \ge 1$ and any initial tuple
$\mathrm{init} : \mathrm{Fin}\,m \to \mathcal{P}_1(X)$, the $m$-step sequence `presicSeq` of
`Dynamics.gifsMarkovOp` converges in $W_1$ to `Dynamics.gifsHutchinsonMeasure`. -/
theorem tendsto_presicSeq_gifsMarkovOp [NeZero m] (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) (init : Fin m → WassersteinSpace 1 X) :
    Tendsto (presicSeq (gifsMarkovOp hϕ hq) init) atTop (𝓝 (gifsHutchinsonMeasure hϕ hq)) :=
  PaperLib.IsPresicContraction.tendsto_presicSeq
    (isPresicContraction_gifsMarkovOp hϕ hq) init

/-- Weak convergence in `MeasureTheory.ProbabilityMeasure X` of the multi-step sequence `presicSeq`
of `Dynamics.gifsMarkovOp` to `Dynamics.gifsHutchinsonMeasure`. -/
theorem tendsto_toProbabilityMeasure_presicSeq_gifsMarkovOp [NeZero m]
    (hϕ : IsWeightedGIFSContraction a ϕ) (hq : IsProbabilityWeights q)
    (init : Fin m → WassersteinSpace 1 X) :
    Tendsto (fun n ↦ WassersteinSpace.toProbabilityMeasure (presicSeq (gifsMarkovOp hϕ hq) init n))
      atTop (𝓝 (gifsHutchinsonMeasure hϕ hq : ProbabilityMeasure X)) :=
  (WassersteinSpace.continuous_toProbabilityMeasure.tendsto _).comp
    (tendsto_presicSeq_gifsMarkovOp hϕ hq init)

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Fintype ι] in
/-- Closed forward-invariant set containment for the GIFS attractor: if $S \subseteq X$ is nonempty
and closed and $f_j(S^m) \subseteq S$ for every $j \in \iota$, then
`TopologicalSpace.NonemptyCompacts.multiStepAttractor hf` is contained in $S$. -/
theorem multiStepAttractor_subset_of_mapsTo [Finite ι] [Nonempty ι] {f : ι → (Fin m → X) → X}
    (hf : ∀ j : ι, IsGenMatkowskiContraction (f j)) {S : Set X} (hS_closed : IsClosed S)
    (hS_ne : S.Nonempty) (hmaps : ∀ j : ι, MapsTo (f j) (Set.pi Set.univ fun _ : Fin m ↦ S) S) :
    (NonemptyCompacts.multiStepAttractor hf : Set X) ⊆ S := by
  obtain ⟨x₀, hx₀⟩ := hS_ne
  let K₀ : NonemptyCompacts X := {x₀}
  let F := presicDiag (NonemptyCompacts.multiStepHutchinsonOp f (fun j ↦ (hf j).continuous))
  have hiter : ∀ k : ℕ, (F^[k] K₀ : Set X) ⊆ S := fun k ↦ by
    induction k with
    | zero => simpa [K₀] using hx₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']; dsimp only [F]
      rw [presicDiag_apply, NonemptyCompacts.coe_multiStepHutchinsonOp]
      exact iUnion_subset fun j ↦ (image_mono (Set.pi_mono fun _ _ ↦ ih)).trans
        (hmaps j).image_subset
  intro x hx
  rw [Metric.mem_iff_infEDist_zero_of_closed hS_closed]
  have htend : Tendsto (fun k ↦ edist (F^[k] K₀) (NonemptyCompacts.multiStepAttractor hf))
      atTop (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.mp
      (NonemptyCompacts.tendsto_iterate_presicDiag_multiStepHutchinsonOp hf K₀)
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ ?_) zero_le
  rw [NonemptyCompacts.edist_eq, Metric.hausdorffEDist_comm]
  exact (Metric.infEDist_anti (hiter k)).trans (Metric.infEDist_le_hausdorffEDist_of_mem hx)

omit [Nonempty X] [Fintype ι] in
private lemma measure_compl_eq_zero_of_contractingWith {K : ℝ≥0}
    {Φ : WassersteinSpace 1 X → WassersteinSpace 1 X} (hΦ : ContractingWith K Φ)
    {μ : WassersteinSpace 1 X} (hμ : Φ μ = μ) {A : Set X} (hA : IsClosed A) (hA_ne : A.Nonempty)
    (hinv : ∀ ρ : WassersteinSpace 1 X, ((ρ : ProbabilityMeasure X) : Measure X) Aᶜ = 0 →
      ((Φ ρ : ProbabilityMeasure X) : Measure X) Aᶜ = 0) :
    ((μ : ProbabilityMeasure X) : Measure X) Aᶜ = 0 := by
  let C : Set (WassersteinSpace 1 X) := {ρ | ((ρ : ProbabilityMeasure X) : Measure X) Aᶜ = 0}
  obtain ⟨a₀, ha₀⟩ := hA_ne
  let ρ₀ := WassersteinSpace.dirac 1 a₀
  let _ : Nonempty (WassersteinSpace 1 X) := ⟨ρ₀⟩
  have hρ₀ : ρ₀ ∈ C := by
    change ((WassersteinSpace.dirac 1 a₀ : ProbabilityMeasure X) : Measure X) Aᶜ = 0
    rw [WassersteinSpace.toProbabilityMeasure_dirac,
      diracProba_toMeasure_apply' a₀ hA.isOpen_compl.measurableSet]
    exact Set.indicator_of_notMem (not_notMem.mpr ha₀) _
  have hiter : ∀ k : ℕ, Φ^[k] ρ₀ ∈ C := fun k ↦ by
    induction k with
    | zero => exact hρ₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
  rw [hΦ.fixedPoint_unique hμ]
  exact (isClosed_setOf_measure_compl_eq_zero hA).mem_of_tendsto (hΦ.tendsto_iterate_fixedPoint ρ₀)
    (Eventually.of_forall hiter)

/-- `Dynamics.gifsHutchinsonMeasure` assigns zero mass to the complement of the GIFS attractor
$A_{\mathcal{S}}$. -/
theorem measure_compl_attractor_gifsHutchinsonMeasure (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) :
    have := hq.nonempty
    (((gifsHutchinsonMeasure hϕ hq : WassersteinSpace 1 X) : ProbabilityMeasure X) : Measure X)
      (NonemptyCompacts.multiStepAttractor
        hϕ.isHyperbolicGIFSWith.isGenMatkowskiContraction : Set X)ᶜ = 0 := by
  have := hq.nonempty
  let A := NonemptyCompacts.multiStepAttractor hϕ.isHyperbolicGIFSWith.isGenMatkowskiContraction
  refine measure_compl_eq_zero_of_contractingWith (contractingWith_presicDiag_gifsMarkovOp hϕ hq)
    (gifsMarkovOp_const_gifsHutchinsonMeasure hϕ hq) A.isCompact.isClosed A.nonempty fun ρ hρ ↦ ?_
  rw [presicDiag_apply, coe_toMeasure_gifsMarkovOp]
  refine gifsMarkovMeasure_compl_eq_zero hϕ.continuous
    (fun _ ↦ A.isCompact.isClosed.measurableSet) A.isCompact.isClosed.measurableSet
    (fun _ ↦ hρ) fun j _ hz ↦ ?_
  rw [← NonemptyCompacts.iUnion_image_pi_multiStepAttractor
    hϕ.isHyperbolicGIFSWith.isGenMatkowskiContraction]
  exact mem_iUnion.mpr ⟨j, mem_image_of_mem (ϕ j) hz⟩

/-- The topological support of `Dynamics.gifsHutchinsonMeasure` is contained in the GIFS attractor
$A_{\mathcal{S}}$. -/
theorem support_gifsHutchinsonMeasure_subset_attractor (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) :
    have := hq.nonempty
    (((gifsHutchinsonMeasure hϕ hq : WassersteinSpace 1 X) : ProbabilityMeasure X) :
      Measure X).support ⊆
      (NonemptyCompacts.multiStepAttractor
        hϕ.isHyperbolicGIFSWith.isGenMatkowskiContraction : Set X) := by
  have := hq.nonempty
  exact Measure.support_subset_of_isClosed
    (NonemptyCompacts.multiStepAttractor
      hϕ.isHyperbolicGIFSWith.isGenMatkowskiContraction).isCompact.isClosed
    (measure_compl_attractor_gifsHutchinsonMeasure hϕ hq)

/-- Every branch $\phi_j$ maps the $m$-fold Cartesian power of $\mathrm{supp}(\mu_{\mathcal{S}})$
into $\mathrm{supp}(\mu_{\mathcal{S}})$. -/
theorem mapsTo_support_gifsHutchinsonMeasure (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) (j : ι) :
    MapsTo (ϕ j)
      (Set.pi Set.univ fun _ : Fin m ↦
        (((gifsHutchinsonMeasure hϕ hq : WassersteinSpace 1 X) : ProbabilityMeasure X) :
          Measure X).support)
      (((gifsHutchinsonMeasure hϕ hq : WassersteinSpace 1 X) : ProbabilityMeasure X) :
        Measure X).support := by
  set μS : Measure X :=
    (((gifsHutchinsonMeasure hϕ hq : WassersteinSpace 1 X) : ProbabilityMeasure X) : Measure X)
  intro x hx
  rw [(nhds_basis_opens (ϕ j x)).mem_measureSupport]
  rintro U ⟨hxU, hU_open⟩
  obtain ⟨I, V, hV_open, hIV⟩ := isOpen_pi_iff.mp (hU_open.preimage (hϕ.continuous j)) x hxU
  let W : Fin m → Set X := fun i ↦ if i ∈ I then V i else Set.univ
  have hW_pos : ∀ i : Fin m, 0 < μS (W i) := fun i ↦ by
    by_cases hi : i ∈ I
    · simp only [W, hi, ↓reduceIte]
      exact ((nhds_basis_opens (x i)).mem_measureSupport.mp (hx i trivial)) (V i)
        ⟨(hV_open i hi).2, (hV_open i hi).1⟩
    · simp [W, hi]
  have hW_sub : Set.pi Set.univ W ⊆ ϕ j ⁻¹' U :=
    Subset.trans (show Set.pi Set.univ W ⊆ Set.pi (I : Set (Fin m)) V from
      fun z hz i hi ↦ by
        have hi' : i ∈ I := hi
        simpa only [W, hi', ↓reduceIte] using hz i trivial) hIV
  have hprod_pos : 0 < (Measure.pi fun _ : Fin m ↦ μS) (Set.pi Set.univ W) := by
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hW_pos i).ne')
  have hpre_pos : 0 < (Measure.pi fun _ : Fin m ↦ μS) (ϕ j ⁻¹' U) :=
    hprod_pos.trans_le (measure_mono hW_sub)
  have hfp : μS = gifsMarkovMeasure ϕ q (fun _ ↦ μS) := by
    have h1 := congr_arg (fun ν : WassersteinSpace 1 X ↦ ((ν : ProbabilityMeasure X) : Measure X))
      (gifsMarkovOp_const_gifsHutchinsonMeasure hϕ hq)
    rw [coe_toMeasure_gifsMarkovOp] at h1
    exact h1.symm
  calc 0 < ENNReal.ofReal (q j) * (Measure.pi fun _ : Fin m ↦ μS) (ϕ j ⁻¹' U) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hq.pos j)).ne' hpre_pos.ne'
    _ ≤ ∑ k : ι, ENNReal.ofReal (q k) * (Measure.pi fun _ : Fin m ↦ μS) (ϕ k ⁻¹' U) :=
          Finset.single_le_sum
            (f := fun k : ι ↦ ENNReal.ofReal (q k) * (Measure.pi fun _ : Fin m ↦ μS) (ϕ k ⁻¹' U))
            (fun _ _ ↦ bot_le) (Finset.mem_univ j)
    _ = gifsMarkovMeasure ϕ q (fun _ ↦ μS) U :=
          (gifsMarkovMeasure_apply_of_measurable (fun k ↦ (hϕ.continuous k).measurable) q _
            hU_open.measurableSet).symm
    _ = μS U := by rw [← hfp]

/-- **Topological Support Identity** (Mihail–Miculescu / Strobin): the topological support of the
generalized Hutchinson measure $\mu_{\mathcal{S}}$ coincides with the generalized compact attractor
$A_{\mathcal{S}}$. -/
theorem support_gifsHutchinsonMeasure_eq_attractor (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) :
    have := hq.nonempty
    (((gifsHutchinsonMeasure hϕ hq : ProbabilityMeasure X) : Measure X)).support =
      (NonemptyCompacts.multiStepAttractor
        (fun j ↦ hϕ.isHyperbolicGIFSWith.isGenMatkowskiContraction j) : Set X) := by
  have := hq.nonempty
  refine Subset.antisymm (support_gifsHutchinsonMeasure_subset_attractor hϕ hq) ?_
  exact multiStepAttractor_subset_of_mapsTo hϕ.isHyperbolicGIFSWith.isGenMatkowskiContraction
    Measure.isClosed_support (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _))
    (mapsTo_support_gifsHutchinsonMeasure hϕ hq)

/-- The topological support of `Dynamics.gifsHutchinsonMeasure` is compact. -/
theorem isCompact_support_gifsHutchinsonMeasure (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) :
    IsCompact (((gifsHutchinsonMeasure hϕ hq : ProbabilityMeasure X) : Measure X)).support := by
  have := hq.nonempty
  rw [support_gifsHutchinsonMeasure_eq_attractor hϕ hq]
  exact (NonemptyCompacts.multiStepAttractor
    hϕ.isHyperbolicGIFSWith.isGenMatkowskiContraction).isCompact

end HutchinsonMeasureAndSupport

section SliceSupport

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [Fintype ι] {m : ℕ} [NeZero m]
  {a : Fin m → ℝ} {ϕ : ι → (Fin m → X) → X} {q : ι → ℝ}

/-- Existence and uniqueness of the fixed point of the head-slice operator
$\mu \mapsto M_{\mathcal{S}}(\mu, \nu, \dots, \nu)$ on `TauCeti.WassersteinSpace 1 X` for $m \ge 1$.
-/
theorem existsUnique_fixedPoint_gifsMarkovOp_ite_zero
    (hϕ : IsWeightedGIFSContraction a ϕ) (hq : IsProbabilityWeights q)
    (ν : WassersteinSpace 1 X) :
    ∃! μ : WassersteinSpace 1 X,
      gifsMarkovOp hϕ hq (fun i : Fin m ↦ if i = 0 then μ else ν) = μ :=
  let _ : Nonempty (WassersteinSpace 1 X) := ⟨ν⟩
  let hc := contractingWith_gifsMarkovOp_ite_zero hϕ hq ν
  ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt, fun _ hμ ↦ hc.fixedPoint_unique hμ⟩

/-- Unique fixed point $\mu_* \in \mathcal{P}_1(X)$ of the head-slice operator
$\mu \mapsto M_{\mathcal{S}}(\mu, \nu, \dots, \nu)$ for $m \ge 1$. -/
noncomputable def gifsMarkovSliceFixedPoint (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) (ν : WassersteinSpace 1 X) : WassersteinSpace 1 X :=
  let _ : Nonempty (WassersteinSpace 1 X) := ⟨ν⟩
  (contractingWith_gifsMarkovOp_ite_zero hϕ hq ν).fixedPoint _

lemma gifsMarkovSliceFixedPoint_def (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) (ν : WassersteinSpace 1 X) :
    let _ : Nonempty (WassersteinSpace 1 X) := ⟨ν⟩
    gifsMarkovSliceFixedPoint hϕ hq ν =
      (contractingWith_gifsMarkovOp_ite_zero hϕ hq ν).fixedPoint _ := rfl

lemma gifsMarkovOp_ite_zero_gifsMarkovSliceFixedPoint
    (hϕ : IsWeightedGIFSContraction a ϕ) (hq : IsProbabilityWeights q)
    (ν : WassersteinSpace 1 X) :
    gifsMarkovOp hϕ hq (fun i : Fin m ↦
      if i = 0 then gifsMarkovSliceFixedPoint hϕ hq ν else ν) =
        gifsMarkovSliceFixedPoint hϕ hq ν :=
  let _ : Nonempty (WassersteinSpace 1 X) := ⟨ν⟩
  (contractingWith_gifsMarkovOp_ite_zero hϕ hq ν).fixedPoint_isFixedPt

lemma eq_gifsMarkovSliceFixedPoint (hϕ : IsWeightedGIFSContraction a ϕ)
    (hq : IsProbabilityWeights q) {ν μ : WassersteinSpace 1 X}
    (hμ : gifsMarkovOp hϕ hq (fun i : Fin m ↦ if i = 0 then μ else ν) = μ) :
    μ = gifsMarkovSliceFixedPoint hϕ hq ν :=
  let _ : Nonempty (WassersteinSpace 1 X) := ⟨ν⟩
  (contractingWith_gifsMarkovOp_ite_zero hϕ hq ν).fixedPoint_unique hμ

/-- **Slice Operator Support Preservation (Null-Complement Form)**: if $A \subseteq X$ is nonempty
and closed, $B \subseteq X$ is closed with $\nu(B^c) = 0$, and every $\phi_j$ maps
$\{z : \mathrm{Fin}\,m \to X \mid z_0 \in A \wedge \forall i \ne 0,\, z_i \in B\}$ into $A$, then
any fixed point $\mu$ of $\mu \mapsto M_{\mathcal{S}}(\mu, \nu, \dots, \nu)$ satisfies
$\mu(A^c) = 0$. -/
theorem measure_compl_eq_zero_of_gifsMarkovOp_ite_zero_eq
    (hϕ : IsWeightedGIFSContraction a ϕ) (hq : IsProbabilityWeights q)
    {ν μ : WassersteinSpace 1 X}
    (hμ : gifsMarkovOp hϕ hq (fun i : Fin m ↦ if i = 0 then μ else ν) = μ)
    {A B : Set X} (hA : IsClosed A) (hA_ne : A.Nonempty) (hB : IsClosed B)
    (hν : ((ν : ProbabilityMeasure X) : Measure X) Bᶜ = 0)
    (hmaps : ∀ j : ι,
      MapsTo (ϕ j) {z : Fin m → X | z 0 ∈ A ∧ ∀ i : Fin m, i ≠ 0 → z i ∈ B} A) :
    ((μ : ProbabilityMeasure X) : Measure X) Aᶜ = 0 := by
  let S : Fin m → Set X := fun i ↦ if i = 0 then A else B
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦ by
    dsimp [S]; split_ifs; exacts [hA.measurableSet, hB.measurableSet]
  have hmaps_S : ∀ j : ι, MapsTo (ϕ j) (Set.pi Set.univ S) A := fun j z hz ↦
    hmaps j ⟨by simpa [S] using hz 0 trivial, fun i hi ↦ by simpa [S, hi] using hz i trivial⟩
  refine measure_compl_eq_zero_of_contractingWith (contractingWith_gifsMarkovOp_ite_zero hϕ hq ν)
    hμ hA hA_ne fun ρ hρ ↦ ?_
  rw [coe_toMeasure_gifsMarkovOp]
  refine gifsMarkovMeasure_compl_eq_zero hϕ.continuous hS_meas hA.measurableSet (fun i ↦ ?_) hmaps_S
  by_cases hi : i = 0
  · subst hi; simpa [S] using hρ
  · simpa [S, hi] using hν

/-- **Slice Operator Support Preservation (Support Inclusion Form)**: under the hypotheses of
`Dynamics.measure_compl_eq_zero_of_gifsMarkovOp_ite_zero_eq`, $\mathrm{supp}(\mu) \subseteq A$. -/
theorem support_subset_of_gifsMarkovOp_ite_zero_eq
    (hϕ : IsWeightedGIFSContraction a ϕ) (hq : IsProbabilityWeights q)
    {ν μ : WassersteinSpace 1 X}
    (hμ : gifsMarkovOp hϕ hq (fun i : Fin m ↦ if i = 0 then μ else ν) = μ)
    {A B : Set X} (hA : IsClosed A) (hA_ne : A.Nonempty) (hB : IsClosed B)
    (hν : ((ν : ProbabilityMeasure X) : Measure X) Bᶜ = 0)
    (hmaps : ∀ j : ι,
      MapsTo (ϕ j) {z : Fin m → X | z 0 ∈ A ∧ ∀ i : Fin m, i ≠ 0 → z i ∈ B} A) :
    (((μ : ProbabilityMeasure X) : Measure X)).support ⊆ A :=
  Measure.support_subset_of_isClosed hA
    (measure_compl_eq_zero_of_gifsMarkovOp_ite_zero_eq hϕ hq hμ hA hA_ne hB hν hmaps)

end SliceSupport

/-! ### Part 4: Binary positive and infinite-first-moment sharpness witnesses on $\mathbb{R}$ -/

section RealWitnesses

/-- Binary contraction weight vector $a = (1/4, 1/4)$ on $\mathrm{Fin}\,2$ with sum $1/2 < 1$. -/
noncomputable def quarterBinaryWeights : Fin 2 → ℝ := ![1 / 4, 1 / 4]

lemma quarterBinaryWeights_def : quarterBinaryWeights = ![1 / 4, 1 / 4] := rfl

@[simp, grind =] lemma quarterBinaryWeights_zero : quarterBinaryWeights 0 = 1 / 4 := rfl

@[simp, grind =] lemma quarterBinaryWeights_one : quarterBinaryWeights 1 = 1 / 4 := rfl

/-- Uniform binary probability weight vector $q = (1/2, 1/2)$ on $\mathrm{Fin}\,2$. -/
noncomputable def uniformBinaryProbWeights : Fin 2 → ℝ := ![1 / 2, 1 / 2]

lemma uniformBinaryProbWeights_def : uniformBinaryProbWeights = ![1 / 2, 1 / 2] := rfl

@[simp, grind =] lemma uniformBinaryProbWeights_zero : uniformBinaryProbWeights 0 = 1 / 2 := rfl

@[simp, grind =] lemma uniformBinaryProbWeights_one : uniformBinaryProbWeights 1 = 1 / 2 := rfl

/-- Positive witness: `Dynamics.halfBinaryGIFS` ($\phi_0(x) = (x_0 + x_1)/4$,
$\phi_1(x) = (x_0 + x_1)/4 + 1/2$) satisfies `IsWeightedGIFSContraction` on $\mathbb{R}$ with
weights $(1/4, 1/4)$. -/
theorem isWeightedGIFSContraction_halfBinaryGIFS :
    IsWeightedGIFSContraction quarterBinaryWeights halfBinaryGIFS := by
  rw [isWeightedGIFSContraction_iff]
  refine ⟨fun i ↦ by fin_cases i <;> simp, by rw [Fin.sum_univ_two]; norm_num, fun j x y ↦ ?_⟩
  rw [Fin.sum_univ_two]
  simp only [halfBinaryGIFS_apply, quarterBinaryWeights_zero, quarterBinaryWeights_one,
    Real.dist_eq]
  calc |(1 / 4 : ℝ) * (x 0 + x 1) + (j : ℝ) / 2 - ((1 / 4 : ℝ) * (y 0 + y 1) + (j : ℝ) / 2)|
      = |(1 / 4 : ℝ) * (x 0 - y 0) + (1 / 4 : ℝ) * (x 1 - y 1)| := by ring_nf
    _ ≤ |(1 / 4 : ℝ) * (x 0 - y 0)| + |(1 / 4 : ℝ) * (x 1 - y 1)| := abs_add_le _ _
    _ = 1 / 4 * |x 0 - y 0| + 1 / 4 * |x 1 - y 1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]

/-- `Dynamics.uniformBinaryProbWeights` satisfies `IsProbabilityWeights` on $\mathrm{Fin}\,2$. -/
theorem isProbabilityWeights_uniformBinaryProbWeights :
    IsProbabilityWeights uniformBinaryProbWeights := by
  rw [isProbabilityWeights_iff, Fin.sum_univ_two]
  exact ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num⟩

/-- The compact GIFS attractor of `Dynamics.halfBinaryGIFS` on $\mathbb{R}$ is the unit interval
$[0, 1]$. -/
theorem multiStepAttractor_halfBinaryGIFS_eq_unitIcc :
    (NonemptyCompacts.multiStepAttractor
      isWeightedGIFSContraction_halfBinaryGIFS.isHyperbolicGIFSWith.isGenMatkowskiContraction :
        Set ℝ) = Set.Icc 0 1 := by
  have hdiag : diagUnionMap halfBinaryGIFS (Set.Icc (0 : ℝ) 1) = Set.Icc 0 1 := by
    ext t; simp only [mem_diagUnionMap_iff, halfBinaryGIFS_apply, mem_Icc]
    refine ⟨?_, fun ⟨ht0, ht1⟩ ↦ ?_⟩
    · rintro ⟨j, z, hz, rfl⟩
      have h0 := hz 0; have h1 := hz 1
      fin_cases j <;> simp <;> constructor <;> linarith
    · by_cases hhalf : t ≤ 1 / 2
      · exact ⟨0, fun _ ↦ 2 * t, fun _ ↦ ⟨by linarith, by linarith⟩, by simp; ring⟩
      · exact ⟨1, fun _ ↦ 2 * t - 1, fun _ ↦ ⟨by linarith, by linarith⟩, by simp; ring⟩
  exact (congr_arg SetLike.coe (eq_multiStepAttractor_of_diagUnionMap_eq
    isWeightedGIFSContraction_halfBinaryGIFS.isHyperbolicGIFSWith.isGenMatkowskiContraction
    (A := ⟨⟨Set.Icc 0 1, isCompact_Icc⟩, ⟨0, by simp⟩⟩) hdiag)).symm

/-- For the binary affine GIFS `Dynamics.halfBinaryGIFS` with uniform weights $(1/2, 1/2)$, the
topological support of `Dynamics.gifsHutchinsonMeasure` is the full unit interval $[0, 1]$. -/
theorem support_gifsHutchinsonMeasure_halfBinaryGIFS :
    (((gifsHutchinsonMeasure isWeightedGIFSContraction_halfBinaryGIFS
      isProbabilityWeights_uniformBinaryProbWeights : ProbabilityMeasure ℝ) : Measure ℝ)).support =
        Set.Icc 0 1 := by
  rw [support_gifsHutchinsonMeasure_eq_attractor]
  exact multiStepAttractor_halfBinaryGIFS_eq_unitIcc

/-- Infinite-first-moment Borel probability measure
$\mu_\infty = \sum_{n=0}^{\infty} 2^{-(n+1)} \delta_{4^{n+1}}$ on $\mathbb{R}$. -/
noncomputable def infiniteFirstMomentMeasure : Measure ℝ :=
  Measure.sum (fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac ((4 : ℝ) ^ (n + 1)))

lemma infiniteFirstMomentMeasure_def :
    infiniteFirstMomentMeasure =
      Measure.sum (fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac ((4 : ℝ) ^ (n + 1))) :=
  rfl

/-- `Dynamics.infiniteFirstMomentMeasure` is a Borel probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_infiniteFirstMomentMeasure :
    IsProbabilityMeasure infiniteFirstMomentMeasure := by
  refine ⟨?_⟩
  rw [infiniteFirstMomentMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : (fun n : ℕ ↦
      (((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac ((4 : ℝ) ^ (n + 1))) Set.univ) =
        fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n := by ext n; simp [pow_succ']
  rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    inv_inv, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- `Dynamics.infiniteFirstMomentMeasure` bundled as a `MeasureTheory.ProbabilityMeasure ℝ`. -/
noncomputable def infiniteFirstMomentProb : ProbabilityMeasure ℝ :=
  ⟨infiniteFirstMomentMeasure, isProbabilityMeasure_infiniteFirstMomentMeasure⟩

lemma infiniteFirstMomentProb_def :
    infiniteFirstMomentProb =
      ⟨infiniteFirstMomentMeasure, isProbabilityMeasure_infiniteFirstMomentMeasure⟩ := rfl

@[simp, grind =]
lemma coe_infiniteFirstMomentProb :
    (infiniteFirstMomentProb : Measure ℝ) = infiniteFirstMomentMeasure := rfl

private lemma tsum_ge_one_eq_top {f : ℕ → ℝ≥0∞} (hf : ∀ n, 1 ≤ f n) : ∑' n : ℕ, f n = ∞ := by
  by_contra hne
  obtain ⟨N, hN⟩ := exists_nat_gt (∑' n : ℕ, f n).toReal
  have hle : (N : ℝ≥0∞) ≤ ∑' n : ℕ, f n :=
    calc (N : ℝ≥0∞)
        = ∑ _n ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ n ∈ Finset.range N, f n := Finset.sum_le_sum fun n _ ↦ hf n
      _ ≤ ∑' n : ℕ, f n :=
          (CompleteLattice.summable (f := f)).sum_le_tsum (Finset.range N) fun _ _ ↦ bot_le
  linarith [show (N : ℝ) ≤ (∑' n : ℕ, f n).toReal by simpa using ENNReal.toReal_mono hne hle]

/-- The first moment $\int_{\mathbb{R}} d_{\mathrm{e}}(0, y)\, \mathrm{d}\mu_\infty(y)$ of
`Dynamics.infiniteFirstMomentMeasure` about $0$ is $\infty$. -/
theorem lintegral_edist_zero_infiniteFirstMomentMeasure :
    ∫⁻ y : ℝ, edist (0 : ℝ) y ∂infiniteFirstMomentMeasure = ∞ := by
  rw [infiniteFirstMomentMeasure_def, lintegral_sum_measure]
  refine tsum_ge_one_eq_top fun n ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ measurable_edist_right, edist_dist,
    Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ (n + 1)),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4)]
  have h4 : ENNReal.ofReal (4 : ℝ) = (2 : ℝ≥0∞) * 2 := by norm_num
  have hhalf : (1 / 2 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by simp
  rw [h4, hhalf, mul_pow, ← ENNReal.inv_pow, ← mul_assoc,
    ENNReal.inv_mul_cancel (pow_ne_zero (n + 1) two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    one_mul]
  exact one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2)

/-- Sharpness witness: `Dynamics.infiniteFirstMomentMeasure` is a genuine Borel probability measure
on the complete metric space $\mathbb{R}$ that fails `TauCeti.HasFiniteMoment 1`. -/
theorem not_hasFiniteMoment_one_infiniteFirstMomentMeasure :
    ¬ HasFiniteMoment 1 infiniteFirstMomentMeasure := by
  have := isProbabilityMeasure_infiniteFirstMomentMeasure
  rw [hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top (0 : ℝ)
    infiniteFirstMomentMeasure, ENNReal.toReal_one]
  simp only [ENNReal.rpow_one, not_ne_iff]
  exact lintegral_edist_zero_infiniteFirstMomentMeasure

/-- Sharpness witness: the $1$-Wasserstein distance between `Dynamics.infiniteFirstMomentMeasure`
and $\delta_0$ on $\mathbb{R}$ is $\infty$. -/
theorem wassersteinEDist_one_infiniteFirstMomentMeasure_dirac_zero :
    wassersteinEDist 1 infiniteFirstMomentMeasure (Measure.dirac 0) = ∞ := by
  have := isProbabilityMeasure_infiniteFirstMomentMeasure
  rw [wassersteinEDist_comm measurable_edist]
  by_contra hne
  exact not_hasFiniteMoment_one_infiniteFirstMomentMeasure
    ((hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist (0 : ℝ)
      infiniteFirstMomentMeasure).mpr hne)

/-- Applying the binary Markov operator of `Dynamics.halfBinaryGIFS` to $(\mu_\infty, \mu_\infty)$
produces a probability measure whose first moment is still infinite, confirming that restricting to
`TauCeti.WassersteinSpace 1 X` is essential on unbounded spaces. -/
theorem not_hasFiniteMoment_one_gifsMarkovMeasure_infiniteFirstMomentMeasure :
    ¬ HasFiniteMoment 1
      (gifsMarkovMeasure halfBinaryGIFS uniformBinaryProbWeights
        (fun _ : Fin 2 ↦ infiniteFirstMomentMeasure)) := by
  have := isProbabilityMeasure_infiniteFirstMomentMeasure
  have := isProbabilityMeasure_gifsMarkovMeasure
    isWeightedGIFSContraction_halfBinaryGIFS.continuous
    isProbabilityWeights_uniformBinaryProbWeights
    (fun _ : Fin 2 ↦ infiniteFirstMomentMeasure)
  rw [hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top (0 : ℝ),
    ENNReal.toReal_one]
  simp only [ENNReal.rpow_one, not_ne_iff]
  have hae_nonneg : ∀ᵐ y : ℝ ∂infiniteFirstMomentMeasure, 0 ≤ y := by
    have hset : {y : ℝ | ¬ 0 ≤ y} = (Set.Ici (0 : ℝ))ᶜ := rfl
    rw [ae_iff, hset, infiniteFirstMomentMeasure_def,
      Measure.sum_apply _ isClosed_Ici.isOpen_compl.measurableSet]
    refine tsum_eq_zero_iff.mpr fun n ↦ ?_
    have hmem : (4 : ℝ) ^ (n + 1) ∈ Set.Ici (0 : ℝ) := le_of_lt (by positivity)
    rw [smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ isClosed_Ici.isOpen_compl.measurableSet,
      Set.indicator_of_notMem (not_notMem.mpr hmem), mul_zero]
  have hpi_nonneg : ∀ᵐ z : Fin 2 → ℝ ∂(Measure.pi fun _ : Fin 2 ↦ infiniteFirstMomentMeasure),
      0 ≤ z 0 ∧ 0 ≤ z 1 :=
    ((MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ infiniteFirstMomentMeasure)
        0).quasiMeasurePreserving.ae hae_nonneg).and
      ((MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ infiniteFirstMomentMeasure)
        1).quasiMeasurePreserving.ae hae_nonneg)
  have h0_top : ∫⁻ y : ℝ, edist (0 : ℝ) y
      ∂((Measure.pi fun _ : Fin 2 ↦ infiniteFirstMomentMeasure).map (halfBinaryGIFS 0)) = ∞ := by
    rw [lintegral_map measurable_edist_right (isWeightedGIFSContraction_halfBinaryGIFS.continuous
      0).measurable]
    have hpoint : ∀ᵐ z : Fin 2 → ℝ ∂(Measure.pi fun _ : Fin 2 ↦ infiniteFirstMomentMeasure),
        (4 : ℝ≥0∞)⁻¹ * edist (0 : ℝ) (z 0) ≤ edist (0 : ℝ) (halfBinaryGIFS 0 z) := by
      filter_upwards [hpi_nonneg] with z ⟨hz0, hz1⟩
      have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4 : ℝ) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
      rw [h4, edist_dist, edist_dist, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [halfBinaryGIFS_apply, Fin.val_zero, CharP.cast_eq_zero, zero_div, add_zero,
        Real.dist_eq, zero_sub, abs_neg]
      rw [abs_of_nonneg hz0, abs_of_nonneg (by positivity)]; linarith
    have hge := lintegral_mono_ae hpoint
    rw [lintegral_const_mul _ (measurable_const.edist (measurable_pi_apply 0)),
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ infiniteFirstMomentMeasure)
        0).lintegral_comp measurable_edist_right,
      lintegral_edist_zero_infiniteFirstMomentMeasure,
      ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)] at hge
    exact top_unique hge
  have hle_measure : ENNReal.ofReal (uniformBinaryProbWeights 0) •
      ((Measure.pi fun _ : Fin 2 ↦ infiniteFirstMomentMeasure).map (halfBinaryGIFS 0)) ≤
        gifsMarkovMeasure halfBinaryGIFS uniformBinaryProbWeights
          (fun _ : Fin 2 ↦ infiniteFirstMomentMeasure) := by
    rw [gifsMarkovMeasure_def]
    exact Finset.single_le_sum
      (f := fun j : Fin 2 ↦ ENNReal.ofReal (uniformBinaryProbWeights j) •
        ((Measure.pi fun _ : Fin 2 ↦ infiniteFirstMomentMeasure).map (halfBinaryGIFS j)))
      (fun _ _ ↦ bot_le) (Finset.mem_univ (0 : Fin 2))
  refine top_unique ?_
  calc ∞ = ENNReal.ofReal (1 / 2 : ℝ) * ∞ := by
          rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne']
    _ = ∫⁻ y : ℝ, edist (0 : ℝ) y
          ∂(ENNReal.ofReal (uniformBinaryProbWeights 0) •
            ((Measure.pi fun _ : Fin 2 ↦ infiniteFirstMomentMeasure).map (halfBinaryGIFS 0))) := by
          rw [lintegral_smul_measure, uniformBinaryProbWeights_zero, h0_top, smul_eq_mul]
    _ ≤ ∫⁻ y : ℝ, edist (0 : ℝ) y
          ∂(gifsMarkovMeasure halfBinaryGIFS uniformBinaryProbWeights
            (fun _ : Fin 2 ↦ infiniteFirstMomentMeasure)) := lintegral_mono' hle_measure le_rfl

end RealWitnesses

end Dynamics
