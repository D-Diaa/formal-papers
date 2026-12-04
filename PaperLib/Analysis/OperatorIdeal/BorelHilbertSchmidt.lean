/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Strong Borel Measurability of Hilbert–Schmidt Operators and Weighted Enlargements

This module develops two foundational tools for stochastic analysis and operator ideals on real
Hilbert spaces:

1. **Strong Borel measurability for operator-valued and Hilbert–Schmidt-valued maps:**
   - `OperatorIdeal.IsStronglyBorelOp` (`∀ k : K, Measurable (fun x ↦ f x k)`) and
     `OperatorIdeal.IsStronglyBorelHS` (pointwise Hilbert–Schmidt plus strong Borel measurability),
     closed under algebraic operations, measurable precomposition, continuous maps, and
     left/right operator composition.
   - Measurability of the Hilbert–Schmidt energy `x ↦ (f x).hilbertSchmidtEnergy b`, the
     Hilbert–Schmidt norm `x ↦ (f x).hilbertSchmidtNorm`, and the Hilbert–Schmidt inner product
     `x ↦ (f x).hilbertSchmidtInner (g x)` whenever `K` admits a countable `HilbertBasis`.
   - Block-diagonal operator construction `OperatorIdeal.diagCLM` on `WithLp 2 (K₁ × K₂)` into
     `WithLp 2 (E₁ × E₂)`, proving the Hilbert–Schmidt characterization, Pythagorean norm identity
     `‖diag(T₁, T₂)‖_HS² = ‖T₁‖_HS² + ‖T₂‖_HS²`, and preservation of strong Borel measurability.
2. **Weighted Hilbert–Schmidt enlargement spaces:**
   - Given a separable real Hilbert space `U` with a countable orthonormal basis
     `e : HilbertBasis ℕ ℝ U` and square-summable weights `w : ℕ → ℝ`, the weighted embedding
     `OperatorIdeal.weightedEnlargementCLM : U →L[ℝ] WeightedSeqSpace` sending
     `u ↦ (k ↦ w k * ⟪u, e k⟫_ℝ)` is Hilbert–Schmidt with
     `‖J‖_HS² = ∑' k, (w k) ^ 2`, and is injective with dense range whenever `∀ k, w k ≠ 0`.
   - The canonical harmonic specialization `OperatorIdeal.harmonicEnlargementCLM` with weights
     `w k = ((k : ℝ) + 1)⁻¹`, together with non-degenerate positive and negative witnesses on
     `ℓ²(ℕ, ℝ)` showing why a Hilbert–Schmidt enlargement is necessary in infinite dimensions.

## Main declarations

- `OperatorIdeal.IsStronglyBorelOp`, `OperatorIdeal.IsStronglyBorelHS`: strong Borel measurability
  predicates for bounded and Hilbert–Schmidt operator-valued maps.
- `OperatorIdeal.IsStronglyBorelOp.measurable_hilbertSchmidtEnergy`,
  `OperatorIdeal.IsStronglyBorelOp.measurable_hilbertSchmidtNorm`,
  `OperatorIdeal.IsStronglyBorelHS.measurable_tsum_inner`,
  `OperatorIdeal.IsStronglyBorelHS.measurable_hilbertSchmidtInner`: measurability of Hilbert–Schmidt
  energies, norms, and inner products.
- `OperatorIdeal.diagCLM`, `OperatorIdeal.isHilbertSchmidt_diagCLM_iff`,
  `OperatorIdeal.hilbertSchmidtNorm_sq_diagCLM`, `OperatorIdeal.IsStronglyBorelHS.diagCLM`:
  block-diagonal Hilbert–Schmidt operators and strong Borel measurability.
- `OperatorIdeal.WeightedSeqSpace`, `OperatorIdeal.weightedEnlargementCLM`,
  `OperatorIdeal.injective_weightedEnlargementCLM`,
  `OperatorIdeal.denseRange_weightedEnlargementCLM`,
  `OperatorIdeal.isHilbertSchmidt_weightedEnlargementCLM`,
  `OperatorIdeal.hilbertSchmidtNorm_sq_weightedEnlargementCLM`,
  `OperatorIdeal.harmonicEnlargementCLM`: weighted and harmonic Hilbert–Schmidt enlargements.
- `OperatorIdeal.witness_harmonicEnlargement_seqSpace`,
  `OperatorIdeal.not_isHilbertSchmidt_id_seqSpace`,
  `OperatorIdeal.witness_diagCLM_harmonicEnlargement`,
  `OperatorIdeal.witness_isStronglyBorelHS_rankOne`: non-degenerate positive and negative
  witnesses.
-/

open scoped InnerProductSpace ENNReal Topology
open Filter

public section

namespace OperatorIdeal

/-! ### Strong Borel measurability for operator-valued maps -/

section StronglyBorel

variable {X Y K K' E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup K'] [NormedSpace ℝ K']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]

/-- An operator-valued map $f : X \to \mathcal{L}(K, E)$ is **strongly Borel measurable** if for
every vector $k \in K$, the evaluation map $x \mapsto f(x)(k)$ is measurable from $X$ to $E$. -/
def IsStronglyBorelOp (f : X → (K →L[ℝ] E)) : Prop :=
  ∀ k : K, Measurable fun x ↦ f x k

/-- Definitional unfolding of `OperatorIdeal.IsStronglyBorelOp`. -/
theorem isStronglyBorelOp_def (f : X → (K →L[ℝ] E)) :
    IsStronglyBorelOp f = (∀ k : K, Measurable fun x ↦ f x k) := by
  rfl

/-- Characterization of `OperatorIdeal.IsStronglyBorelOp`. -/
@[simp, grind =]
theorem isStronglyBorelOp_iff (f : X → (K →L[ℝ] E)) :
    IsStronglyBorelOp f ↔ ∀ k : K, Measurable fun x ↦ f x k := by
  rfl

/-- Evaluating a strongly Borel measurable operator-valued map at any vector $k \in K$ yields a
measurable function. -/
theorem IsStronglyBorelOp.measurable_apply {f : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelOp f) (k : K) :
    Measurable fun x ↦ f x k :=
  hf k

/-- Every constant operator-valued map is strongly Borel measurable. -/
theorem IsStronglyBorelOp.const (T : K →L[ℝ] E) :
    IsStronglyBorelOp (fun _ : X ↦ T) :=
  fun _ ↦ measurable_const

/-- The zero operator-valued map is strongly Borel measurable. -/
theorem IsStronglyBorelOp.zero :
    IsStronglyBorelOp (0 : X → (K →L[ℝ] E)) :=
  fun _ ↦ measurable_const

/-- The pointwise sum of two strongly Borel measurable operator-valued maps is strongly Borel
measurable. -/
theorem IsStronglyBorelOp.add [MeasurableAdd₂ E] {f g : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelOp f) (hg : IsStronglyBorelOp g) :
    IsStronglyBorelOp fun x ↦ f x + g x :=
  fun k ↦ (hf k).add (hg k)

/-- The pointwise difference of two strongly Borel measurable operator-valued maps is strongly
Borel measurable. -/
theorem IsStronglyBorelOp.sub [MeasurableSub₂ E] {f g : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelOp f) (hg : IsStronglyBorelOp g) :
    IsStronglyBorelOp fun x ↦ f x - g x :=
  fun k ↦ (hf k).sub (hg k)

/-- The pointwise negation of a strongly Borel measurable operator-valued map is strongly Borel
measurable. -/
theorem IsStronglyBorelOp.neg [MeasurableNeg E] {f : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelOp f) :
    IsStronglyBorelOp fun x ↦ -f x :=
  fun k ↦ (hf k).neg

/-- Scaling a strongly Borel measurable operator-valued map by a constant real scalar preserves
strong Borel measurability. -/
theorem IsStronglyBorelOp.smul [MeasurableConstSMul ℝ E] (c : ℝ) {f : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelOp f) :
    IsStronglyBorelOp fun x ↦ c • f x :=
  fun k ↦ (hf k).const_smul c

/-- Pointwise multiplication of a strongly Borel measurable operator-valued map by a measurable
real-valued function preserves strong Borel measurability. -/
theorem IsStronglyBorelOp.smul_fun [MeasurableSMul₂ ℝ E] {c : X → ℝ} (hc : Measurable c)
    {f : X → (K →L[ℝ] E)} (hf : IsStronglyBorelOp f) :
    IsStronglyBorelOp fun x ↦ c x • f x :=
  fun k ↦ hc.smul (hf k)

/-- Precomposing a strongly Borel measurable operator-valued map with a measurable map preserves
strong Borel measurability. -/
theorem IsStronglyBorelOp.comp_measurable {f : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelOp f) {φ : Y → X} (hφ : Measurable φ) :
    IsStronglyBorelOp fun y ↦ f (φ y) :=
  fun k ↦ (hf k).comp hφ

/-- Every continuous operator-valued map from a topological space with open sets measurable into
$\mathcal{L}(K, E)$ is strongly Borel measurable. -/
theorem IsStronglyBorelOp.of_continuous [TopologicalSpace X] [OpensMeasurableSpace X]
    [BorelSpace E] {f : X → (K →L[ℝ] E)} (hf : Continuous f) :
    IsStronglyBorelOp f :=
  fun k ↦ ((ContinuousLinearMap.apply ℝ E k).continuous.comp hf).measurable

/-- Post-composition with a fixed bounded linear operator preserves strong Borel measurability. -/
theorem IsStronglyBorelOp.comp_left [OpensMeasurableSpace E] [BorelSpace F]
    (A : E →L[ℝ] F) {f : X → (K →L[ℝ] E)} (hf : IsStronglyBorelOp f) :
    IsStronglyBorelOp fun x ↦ A ∘L f x :=
  fun k ↦ A.continuous.measurable.comp (hf k)

/-- Pre-composition with a fixed bounded linear operator preserves strong Borel measurability. -/
theorem IsStronglyBorelOp.comp_right {f : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelOp f) (B : K' →L[ℝ] K) :
    IsStronglyBorelOp fun x ↦ f x ∘L B :=
  fun k' ↦ hf (B k')

end StronglyBorel

/-! ### Strong Borel measurability for Hilbert–Schmidt operator-valued maps -/

section StronglyBorelHS

variable {X Y K E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- An operator-valued map $f : X \to \mathcal{L}(K, E)$ is **strongly Borel Hilbert–Schmidt**
if $f(x)$ is Hilbert–Schmidt for every $x \in X$ and $x \mapsto f(x)(k)$ is measurable for every
$k \in K$. -/
def IsStronglyBorelHS (f : X → (K →L[ℝ] E)) : Prop :=
  (∀ x, (f x).IsHilbertSchmidt) ∧ ∀ k : K, Measurable fun x ↦ f x k

/-- Definitional unfolding of `OperatorIdeal.IsStronglyBorelHS`. -/
theorem isStronglyBorelHS_def (f : X → (K →L[ℝ] E)) :
    IsStronglyBorelHS f =
      ((∀ x, (f x).IsHilbertSchmidt) ∧ ∀ k : K, Measurable fun x ↦ f x k) := by
  rfl

/-- Characterization of `OperatorIdeal.IsStronglyBorelHS`. -/
@[simp, grind =]
theorem isStronglyBorelHS_iff (f : X → (K →L[ℝ] E)) :
    IsStronglyBorelHS f ↔
      (∀ x, (f x).IsHilbertSchmidt) ∧ ∀ k : K, Measurable fun x ↦ f x k := by
  rfl

/-- Pointwise Hilbert–Schmidt property of a strongly Borel Hilbert–Schmidt map. -/
theorem IsStronglyBorelHS.isHilbertSchmidt {f : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelHS f) (x : X) :
    (f x).IsHilbertSchmidt :=
  hf.1 x

/-- Every strongly Borel Hilbert–Schmidt map is strongly Borel measurable as an operator-valued
map. -/
theorem IsStronglyBorelHS.isStronglyBorelOp {f : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelHS f) :
    IsStronglyBorelOp f :=
  hf.2

/-- Evaluating a strongly Borel Hilbert–Schmidt map at any $k \in K$ gives a measurable map. -/
theorem IsStronglyBorelHS.measurable_apply {f : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelHS f) (k : K) :
    Measurable fun x ↦ f x k :=
  hf.2 k

/-- Every constant Hilbert–Schmidt operator-valued map is strongly Borel Hilbert–Schmidt. -/
theorem IsStronglyBorelHS.const {T : K →L[ℝ] E} (hT : T.IsHilbertSchmidt) :
    IsStronglyBorelHS (fun _ : X ↦ T) :=
  ⟨fun _ ↦ hT, IsStronglyBorelOp.const T⟩

/-- The zero operator-valued map is strongly Borel Hilbert–Schmidt. -/
theorem IsStronglyBorelHS.zero :
    IsStronglyBorelHS (0 : X → (K →L[ℝ] E)) :=
  ⟨fun _ ↦ ContinuousLinearMap.isHilbertSchmidt_zero, IsStronglyBorelOp.zero⟩

/-- The pointwise sum of two strongly Borel Hilbert–Schmidt maps is strongly Borel
Hilbert–Schmidt. -/
theorem IsStronglyBorelHS.add [MeasurableAdd₂ E] {f g : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelHS f) (hg : IsStronglyBorelHS g) :
    IsStronglyBorelHS fun x ↦ f x + g x :=
  ⟨fun x ↦ (hf.1 x).add (hg.1 x), hf.isStronglyBorelOp.add hg.isStronglyBorelOp⟩

/-- The pointwise difference of two strongly Borel Hilbert–Schmidt maps is strongly Borel
Hilbert–Schmidt. -/
theorem IsStronglyBorelHS.sub [MeasurableSub₂ E] {f g : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelHS f) (hg : IsStronglyBorelHS g) :
    IsStronglyBorelHS fun x ↦ f x - g x :=
  ⟨fun x ↦ (hf.1 x).sub (hg.1 x), hf.isStronglyBorelOp.sub hg.isStronglyBorelOp⟩

/-- The pointwise negation of a strongly Borel Hilbert–Schmidt map is strongly Borel
Hilbert–Schmidt. -/
theorem IsStronglyBorelHS.neg [MeasurableNeg E] {f : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelHS f) :
    IsStronglyBorelHS fun x ↦ -f x :=
  ⟨fun x ↦ (hf.1 x).neg, hf.isStronglyBorelOp.neg⟩

/-- Constant scalar multiplication preserves the strongly Borel Hilbert–Schmidt property. -/
theorem IsStronglyBorelHS.smul [MeasurableConstSMul ℝ E] (c : ℝ) {f : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelHS f) :
    IsStronglyBorelHS fun x ↦ c • f x :=
  ⟨fun x ↦ (hf.1 x).smul c, hf.isStronglyBorelOp.smul c⟩

/-- Pointwise multiplication by a measurable scalar function preserves the strongly Borel
Hilbert–Schmidt property. -/
theorem IsStronglyBorelHS.smul_fun [MeasurableSMul₂ ℝ E] {c : X → ℝ} (hc : Measurable c)
    {f : X → (K →L[ℝ] E)} (hf : IsStronglyBorelHS f) :
    IsStronglyBorelHS fun x ↦ c x • f x :=
  ⟨fun x ↦ (hf.1 x).smul (c x), hf.isStronglyBorelOp.smul_fun hc⟩

/-- Precomposition with a measurable map preserves the strongly Borel Hilbert–Schmidt property. -/
theorem IsStronglyBorelHS.comp_measurable {f : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelHS f) {φ : Y → X} (hφ : Measurable φ) :
    IsStronglyBorelHS fun y ↦ f (φ y) :=
  ⟨fun y ↦ hf.1 (φ y), hf.isStronglyBorelOp.comp_measurable hφ⟩

/-! ### Measurability of Hilbert–Schmidt energy, norm, and inner product -/

omit [CompleteSpace K] in
/-- If $K$ has a countable Hilbert basis $b$ and $f : X \to \mathcal{L}(K, E)$ is strongly Borel
measurable, then the extended Hilbert–Schmidt energy $x \mapsto \sum_i \|f(x)(b_i)\|_e^2$ is
measurable. -/
theorem IsStronglyBorelOp.measurable_hilbertSchmidtEnergy {ι : Type*} [Countable ι]
    [OpensMeasurableSpace E] (b : HilbertBasis ι ℝ K) {f : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelOp f) :
    Measurable fun x ↦ (f x).hilbertSchmidtEnergy b := by
  simp_rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  exact Measurable.tsum fun i ↦ ((hf (b i)).eNorm).pow_const 2

/-- If $K$ has a countable Hilbert basis $b$, $E$ is complete, and $f : X \to \mathcal{L}(K, E)$
is strongly Borel measurable, then the Hilbert–Schmidt norm $x \mapsto \|f(x)\|_{\mathrm{HS}}$ is
measurable. -/
theorem IsStronglyBorelOp.measurable_hilbertSchmidtNorm {ι : Type*} [Countable ι]
    [CompleteSpace E] [OpensMeasurableSpace E] (b : HilbertBasis ι ℝ K) {f : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelOp f) :
    Measurable fun x ↦ (f x).hilbertSchmidtNorm := by
  simp_rw [ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ b]
  exact Real.continuous_sqrt.measurable.comp
    (hf.measurable_hilbertSchmidtEnergy b).ennreal_toReal

/-- Dot-notation specialization of `IsStronglyBorelOp.measurable_hilbertSchmidtEnergy` for
strongly Borel Hilbert–Schmidt maps. -/
theorem IsStronglyBorelHS.measurable_hilbertSchmidtEnergy {ι : Type*} [Countable ι]
    [OpensMeasurableSpace E] (b : HilbertBasis ι ℝ K) {f : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelHS f) :
    Measurable fun x ↦ (f x).hilbertSchmidtEnergy b :=
  hf.isStronglyBorelOp.measurable_hilbertSchmidtEnergy b

/-- Dot-notation specialization of `IsStronglyBorelOp.measurable_hilbertSchmidtNorm` for
strongly Borel Hilbert–Schmidt maps. -/
theorem IsStronglyBorelHS.measurable_hilbertSchmidtNorm {ι : Type*} [Countable ι]
    [CompleteSpace E] [OpensMeasurableSpace E] (b : HilbertBasis ι ℝ K) {f : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelHS f) :
    Measurable fun x ↦ (f x).hilbertSchmidtNorm :=
  hf.isStronglyBorelOp.measurable_hilbertSchmidtNorm b

omit [CompleteSpace K] in
/-- Every finite partial sum $\sum_{k \in s} \langle f(x)(b_k), g(x)(b_k) \rangle$ of two strongly
Borel operator-valued maps into a second-countable Hilbert space is measurable. -/
theorem IsStronglyBorelOp.measurable_finset_sum_inner {ι : Type*}
    [OpensMeasurableSpace E] [SecondCountableTopology E]
    (b : HilbertBasis ι ℝ K) (s : Finset ι) {f g : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelOp f) (hg : IsStronglyBorelOp g) :
    Measurable fun x ↦ ∑ k ∈ s, ⟪f x (b k), g x (b k)⟫_ℝ :=
  Finset.measurable_sum s fun k _ ↦ (hf (b k)).inner (hg (b k))

/-- For two strongly Borel Hilbert–Schmidt maps $f, g : X \to \mathcal{L}(K, E)$ on a Hilbert
space $K$ with countable Hilbert basis $b$ into a complete second-countable Hilbert space $E$,
the series $x \mapsto \sum_k \langle f(x)(b_k), g(x)(b_k) \rangle$ is measurable. -/
theorem IsStronglyBorelHS.measurable_tsum_inner {ι : Type*} [Countable ι]
    [CompleteSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (b : HilbertBasis ι ℝ K) {f g : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelHS f) (hg : IsStronglyBorelHS g) :
    Measurable fun x ↦ ∑' k, ⟪f x (b k), g x (b k)⟫_ℝ := by
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset ι))
    (fun s ↦ hf.isStronglyBorelOp.measurable_finset_sum_inner b s hg.isStronglyBorelOp) ?_
  rw [tendsto_pi_nhds]
  intro x
  exact ((hf.1 x).summable_inner_apply (hg.1 x) b).hasSum

/-- For two strongly Borel Hilbert–Schmidt maps $f, g : X \to \mathcal{L}(K, E)$ on a Hilbert
space $K$ with countable Hilbert basis $b$ into a complete second-countable Hilbert space $E$,
the canonical Hilbert–Schmidt inner product $x \mapsto \langle f(x), g(x) \rangle_{\mathrm{HS}}$
is measurable. -/
theorem IsStronglyBorelHS.measurable_hilbertSchmidtInner {ι : Type*} [Countable ι]
    [CompleteSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (b : HilbertBasis ι ℝ K) {f g : X → (K →L[ℝ] E)}
    (hf : IsStronglyBorelHS f) (hg : IsStronglyBorelHS g) :
    Measurable fun x ↦ (f x).hilbertSchmidtInner (g x) := by
  have heq : (fun x ↦ (f x).hilbertSchmidtInner (g x)) =
      fun x ↦ ∑' k, ⟪f x (b k), g x (b k)⟫_ℝ := by
    ext x
    exact ContinuousLinearMap.hilbertSchmidtInner_eq_tsum (hf.1 x) (hg.1 x) b
  rw [heq]
  exact hf.measurable_tsum_inner b hg

end StronglyBorelHS

/-! ### Block-diagonal product operators on $\ell^2$ direct sums -/

section DiagCLM

variable {K₁ K₂ E₁ E₂ : Type*}
  [NormedAddCommGroup K₁] [InnerProductSpace ℝ K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℝ K₂]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- The block-diagonal bounded linear operator $\mathrm{diag}(T_1, T_2)$ acting on the Hilbert
direct sum $K_1 \oplus_2 K_2$ into $E_1 \oplus_2 E_2$ by $(k_1, k_2) \mapsto (T_1 k_1, T_2 k_2)$.
-/
def diagCLM (T₁ : K₁ →L[ℝ] E₁) (T₂ : K₂ →L[ℝ] E₂) :
    WithLp 2 (K₁ × K₂) →L[ℝ] WithLp 2 (E₁ × E₂) :=
  T₁.withLpProdMap 2 T₂

/-- Definitional unfolding of `OperatorIdeal.diagCLM`. -/
theorem diagCLM_def (T₁ : K₁ →L[ℝ] E₁) (T₂ : K₂ →L[ℝ] E₂) :
    diagCLM T₁ T₂ = T₁.withLpProdMap 2 T₂ := by
  rfl

/-- Evaluation formula for `OperatorIdeal.diagCLM`. -/
@[simp, grind =]
theorem diagCLM_apply (T₁ : K₁ →L[ℝ] E₁) (T₂ : K₂ →L[ℝ] E₂) (x : WithLp 2 (K₁ × K₂)) :
    diagCLM T₁ T₂ x = WithLp.toLp 2 (T₁ x.fst, T₂ x.snd) :=
  ContinuousLinearMap.withLpProdMap_apply T₁ T₂ x

private lemma norm_toLp_fst_zero (a : E₁) :
    ‖WithLp.toLp 2 (a, (0 : E₂))‖ = ‖a‖ := by
  have hsq : ‖WithLp.toLp 2 (a, (0 : E₂))‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_toLp_zero_snd (b : E₂) :
    ‖WithLp.toLp 2 ((0 : E₁), b)‖ = ‖b‖ := by
  have hsq : ‖WithLp.toLp 2 ((0 : E₁), b)‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma enorm_toLp_fst_zero (a : E₁) :
    ‖WithLp.toLp 2 (a, (0 : E₂))‖ₑ = ‖a‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_toLp_fst_zero]

private lemma enorm_toLp_zero_snd (b : E₂) :
    ‖WithLp.toLp 2 ((0 : E₁), b)‖ₑ = ‖b‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_toLp_zero_snd]

private noncomputable def prodHilbertBasis [CompleteSpace K₁] [CompleteSpace K₂]
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℝ K₁) (b₂ : HilbertBasis ι₂ ℝ K₂) :
    HilbertBasis (ι₁ ⊕ ι₂) ℝ (WithLp 2 (K₁ × K₂)) := by
  classical
  let v : ι₁ ⊕ ι₂ → WithLp 2 (K₁ × K₂) :=
    Sum.elim (fun i ↦ WithLp.toLp 2 (b₁ i, (0 : K₂)))
      (fun j ↦ WithLp.toLp 2 ((0 : K₁), b₂ j))
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro (i₁ | j₁) (i₂ | j₂)
    · simp only [v, Sum.elim_inl, WithLp.prod_inner_apply, inner_zero_right, add_zero,
        Sum.inl.injEq]
      exact (orthonormal_iff_ite.mp b₁.orthonormal) i₁ i₂
    · simp [v, WithLp.prod_inner_apply]
    · simp [v, WithLp.prod_inner_apply]
    · simp only [v, Sum.elim_inr, WithLp.prod_inner_apply, inner_zero_right, zero_add,
        Sum.inr.injEq]
      exact (orthonormal_iff_ite.mp b₂.orthonormal) j₁ j₂
  refine HilbertBasis.mkOfOrthogonalEqBot horth ?_
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hfst : x.fst = 0 := by
    apply b₁.repr.injective
    ext i
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
    have hmem : v (Sum.inl i) ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.subset_span ⟨Sum.inl i, rfl⟩
    have horth_i := Submodule.inner_right_of_mem_orthogonal hmem hx
    simpa [v, WithLp.prod_inner_apply] using horth_i
  have hsnd : x.snd = 0 := by
    apply b₂.repr.injective
    ext j
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
    have hmem : v (Sum.inr j) ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.subset_span ⟨Sum.inr j, rfl⟩
    have horth_j := Submodule.inner_right_of_mem_orthogonal hmem hx
    simpa [v, WithLp.prod_inner_apply] using horth_j
  apply WithLp.ofLp_injective 2
  ext
  · exact hfst
  · exact hsnd

private lemma prodHilbertBasis_inl [CompleteSpace K₁] [CompleteSpace K₂]
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℝ K₁) (b₂ : HilbertBasis ι₂ ℝ K₂) (i : ι₁) :
    prodHilbertBasis b₁ b₂ (Sum.inl i) = WithLp.toLp 2 (b₁ i, (0 : K₂)) := by
  simp [prodHilbertBasis]

private lemma prodHilbertBasis_inr [CompleteSpace K₁] [CompleteSpace K₂]
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℝ K₁) (b₂ : HilbertBasis ι₂ ℝ K₂) (j : ι₂) :
    prodHilbertBasis b₁ b₂ (Sum.inr j) = WithLp.toLp 2 ((0 : K₁), b₂ j) := by
  simp [prodHilbertBasis]

private lemma ennreal_tsum_sum {ι₁ ι₂ : Type*} (f : ι₁ ⊕ ι₂ → ℝ≥0∞) :
    (∑' p : ι₁ ⊕ ι₂, f p) = (∑' i : ι₁, f (Sum.inl i)) + ∑' j : ι₂, f (Sum.inr j) := by
  let f₁ : ι₁ ⊕ ι₂ → ℝ≥0∞ := Sum.elim (fun i ↦ f (Sum.inl i)) (fun _ ↦ 0)
  let f₂ : ι₁ ⊕ ι₂ → ℝ≥0∞ := Sum.elim (fun _ ↦ 0) (fun j ↦ f (Sum.inr j))
  have hadd : f = fun p ↦ f₁ p + f₂ p := by
    ext (i | j) <;> simp [f₁, f₂]
  have h1 : (∑' i : ι₁, f (Sum.inl i)) = ∑' p : ι₁ ⊕ ι₂, f₁ p := by
    have heq : (fun i : ι₁ ↦ f (Sum.inl i)) = fun i : ι₁ ↦ f₁ (Sum.inl i) := rfl
    rw [heq]
    refine Function.Injective.tsum_eq (f := f₁) Sum.inl_injective ?_
    rintro (i | j) hne
    · exact ⟨i, rfl⟩
    · exact False.elim (hne rfl)
  have h2 : (∑' j : ι₂, f (Sum.inr j)) = ∑' p : ι₁ ⊕ ι₂, f₂ p := by
    have heq : (fun j : ι₂ ↦ f (Sum.inr j)) = fun j : ι₂ ↦ f₂ (Sum.inr j) := rfl
    rw [heq]
    refine Function.Injective.tsum_eq (f := f₂) Sum.inr_injective ?_
    rintro (i | j) hne
    · exact False.elim (hne rfl)
    · exact ⟨j, rfl⟩
  rw [h1, h2, ← tsum_add, ← hadd]

private lemma hilbertSchmidtEnergy_diagCLM_aux [CompleteSpace K₁] [CompleteSpace K₂]
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℝ K₁) (b₂ : HilbertBasis ι₂ ℝ K₂)
    (T₁ : K₁ →L[ℝ] E₁) (T₂ : K₂ →L[ℝ] E₂) :
    (diagCLM T₁ T₂).hilbertSchmidtEnergy (prodHilbertBasis b₁ b₂) =
      T₁.hilbertSchmidtEnergy b₁ + T₂.hilbertSchmidtEnergy b₂ := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, ContinuousLinearMap.hilbertSchmidtEnergy_def,
    ContinuousLinearMap.hilbertSchmidtEnergy_def, ennreal_tsum_sum]
  congr 1
  · refine tsum_congr fun i ↦ ?_
    rw [prodHilbertBasis_inl, diagCLM_apply]
    simp [enorm_toLp_fst_zero]
  · refine tsum_congr fun j ↦ ?_
    rw [prodHilbertBasis_inr, diagCLM_apply]
    simp [enorm_toLp_zero_snd]

/-- A block-diagonal operator $\mathrm{diag}(T_1, T_2)$ between complete real Hilbert spaces is
Hilbert–Schmidt if and only if both diagonal blocks $T_1$ and $T_2$ are Hilbert–Schmidt. -/
theorem isHilbertSchmidt_diagCLM_iff [CompleteSpace K₁] [CompleteSpace K₂]
    [CompleteSpace E₁] [CompleteSpace E₂]
    (T₁ : K₁ →L[ℝ] E₁) (T₂ : K₂ →L[ℝ] E₂) :
    (diagCLM T₁ T₂).IsHilbertSchmidt ↔ T₁.IsHilbertSchmidt ∧ T₂.IsHilbertSchmidt := by
  let b₁ := (exists_hilbertBasis ℝ K₁).choose_spec.choose
  let b₂ := (exists_hilbertBasis ℝ K₂).choose_spec.choose
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _
      (prodHilbertBasis b₁ b₂),
    hilbertSchmidtEnergy_diagCLM_aux b₁ b₂ T₁ T₂,
    ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top T₁ b₁,
    ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top T₂ b₂,
    ENNReal.add_ne_top]

/-- The block-diagonal operator $\mathrm{diag}(T_1, T_2)$ of two Hilbert–Schmidt operators is
Hilbert–Schmidt. -/
theorem isHilbertSchmidt_diagCLM [CompleteSpace K₁] [CompleteSpace K₂]
    [CompleteSpace E₁] [CompleteSpace E₂]
    {T₁ : K₁ →L[ℝ] E₁} {T₂ : K₂ →L[ℝ] E₂}
    (h₁ : T₁.IsHilbertSchmidt) (h₂ : T₂.IsHilbertSchmidt) :
    (diagCLM T₁ T₂).IsHilbertSchmidt :=
  (isHilbertSchmidt_diagCLM_iff T₁ T₂).mpr ⟨h₁, h₂⟩

/-- Pythagorean identity for the squared Hilbert–Schmidt norm of a block-diagonal operator:
$\|\mathrm{diag}(T_1, T_2)\|_{\mathrm{HS}}^2 = \|T_1\|_{\mathrm{HS}}^2 +
\|T_2\|_{\mathrm{HS}}^2$. -/
theorem hilbertSchmidtNorm_sq_diagCLM [CompleteSpace K₁] [CompleteSpace K₂]
    [CompleteSpace E₁] [CompleteSpace E₂]
    {T₁ : K₁ →L[ℝ] E₁} {T₂ : K₂ →L[ℝ] E₂}
    (h₁ : T₁.IsHilbertSchmidt) (h₂ : T₂.IsHilbertSchmidt) :
    (diagCLM T₁ T₂).hilbertSchmidtNorm ^ 2 =
      T₁.hilbertSchmidtNorm ^ 2 + T₂.hilbertSchmidtNorm ^ 2 := by
  let b₁ := (exists_hilbertBasis ℝ K₁).choose_spec.choose
  let b₂ := (exists_hilbertBasis ℝ K₂).choose_spec.choose
  rw [(diagCLM T₁ T₂).sq_hilbertSchmidtNorm (prodHilbertBasis b₁ b₂),
    T₁.sq_hilbertSchmidtNorm b₁, T₂.sq_hilbertSchmidtNorm b₂,
    hilbertSchmidtEnergy_diagCLM_aux b₁ b₂ T₁ T₂,
    ENNReal.toReal_add (h₁.hilbertSchmidtEnergy_ne_top b₁) (h₂.hilbertSchmidtEnergy_ne_top b₂)]

/-- Strong Borel measurability is preserved by forming the block-diagonal operator on a product
measurable space $X_1 \times X_2$. -/
theorem IsStronglyBorelOp.diagCLM {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [MeasurableSpace E₂] [BorelSpace E₂]
    [SecondCountableTopologyEither E₁ E₂]
    [MeasurableSpace (WithLp 2 (E₁ × E₂))] [BorelSpace (WithLp 2 (E₁ × E₂))]
    {f₁ : X₁ → (K₁ →L[ℝ] E₁)} {f₂ : X₂ → (K₂ →L[ℝ] E₂)}
    (hf₁ : IsStronglyBorelOp f₁) (hf₂ : IsStronglyBorelOp f₂) :
    IsStronglyBorelOp fun p : X₁ × X₂ ↦ OperatorIdeal.diagCLM (f₁ p.1) (f₂ p.2) := by
  intro x
  have hpair : Measurable fun p : X₁ × X₂ ↦ (f₁ p.1 x.fst, f₂ p.2 x.snd) :=
    ((hf₁ x.fst).comp measurable_fst).prodMk ((hf₂ x.snd).comp measurable_snd)
  have hcont : Continuous (WithLp.toLp 2 : E₁ × E₂ → WithLp 2 (E₁ × E₂)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.continuous
  simpa only [diagCLM_apply, Function.comp_def] using hcont.measurable.comp hpair

/-- Strong Borel measurability is preserved by forming the block-diagonal operator of two maps
defined on the same measurable space $X$. -/
theorem IsStronglyBorelOp.diagCLM_same {X : Type*} [MeasurableSpace X]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [MeasurableSpace E₂] [BorelSpace E₂]
    [SecondCountableTopologyEither E₁ E₂]
    [MeasurableSpace (WithLp 2 (E₁ × E₂))] [BorelSpace (WithLp 2 (E₁ × E₂))]
    {f₁ : X → (K₁ →L[ℝ] E₁)} {f₂ : X → (K₂ →L[ℝ] E₂)}
    (hf₁ : IsStronglyBorelOp f₁) (hf₂ : IsStronglyBorelOp f₂) :
    IsStronglyBorelOp fun x : X ↦ OperatorIdeal.diagCLM (f₁ x) (f₂ x) :=
  (hf₁.diagCLM hf₂).comp_measurable (measurable_id.prodMk measurable_id)

/-- The strongly Borel Hilbert–Schmidt property is preserved by forming the block-diagonal
operator on a product measurable space $X_1 \times X_2$. -/
theorem IsStronglyBorelHS.diagCLM {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [CompleteSpace K₁] [CompleteSpace K₂] [CompleteSpace E₁] [CompleteSpace E₂]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [MeasurableSpace E₂] [BorelSpace E₂]
    [SecondCountableTopologyEither E₁ E₂]
    [MeasurableSpace (WithLp 2 (E₁ × E₂))] [BorelSpace (WithLp 2 (E₁ × E₂))]
    {f₁ : X₁ → (K₁ →L[ℝ] E₁)} {f₂ : X₂ → (K₂ →L[ℝ] E₂)}
    (hf₁ : IsStronglyBorelHS f₁) (hf₂ : IsStronglyBorelHS f₂) :
    IsStronglyBorelHS fun p : X₁ × X₂ ↦ OperatorIdeal.diagCLM (f₁ p.1) (f₂ p.2) :=
  ⟨fun p ↦ isHilbertSchmidt_diagCLM (hf₁.1 p.1) (hf₂.1 p.2),
    hf₁.isStronglyBorelOp.diagCLM hf₂.isStronglyBorelOp⟩

/-- The strongly Borel Hilbert–Schmidt property is preserved by forming the block-diagonal
operator of two maps on the same measurable space $X$. -/
theorem IsStronglyBorelHS.diagCLM_same {X : Type*} [MeasurableSpace X]
    [CompleteSpace K₁] [CompleteSpace K₂] [CompleteSpace E₁] [CompleteSpace E₂]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [MeasurableSpace E₂] [BorelSpace E₂]
    [SecondCountableTopologyEither E₁ E₂]
    [MeasurableSpace (WithLp 2 (E₁ × E₂))] [BorelSpace (WithLp 2 (E₁ × E₂))]
    {f₁ : X → (K₁ →L[ℝ] E₁)} {f₂ : X → (K₂ →L[ℝ] E₂)}
    (hf₁ : IsStronglyBorelHS f₁) (hf₂ : IsStronglyBorelHS f₂) :
    IsStronglyBorelHS fun x : X ↦ OperatorIdeal.diagCLM (f₁ x) (f₂ x) :=
  (hf₁.diagCLM hf₂).comp_measurable (measurable_id.prodMk measurable_id)

end DiagCLM

/-! ### Weighted Hilbert–Schmidt enlargement space $U_0 \supset U$ -/

section WeightedEnlargement

/-- The real Hilbert sequence space $\ell^2(\mathbb{N}, \mathbb{R})$ serving as the canonical
weighted Hilbert–Schmidt enlargement target space $U_0$. -/
abbrev WeightedSeqSpace : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The canonical standard orthonormal basis $\{e_k\}_{k \in \mathbb{N}}$ of
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def stdSeqHilbertBasis : HilbertBasis ℕ ℝ WeightedSeqSpace :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ WeightedSeqSpace)

/-- Definitional unfolding of `OperatorIdeal.stdSeqHilbertBasis`. -/
theorem stdSeqHilbertBasis_def :
    stdSeqHilbertBasis =
      HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ WeightedSeqSpace) := by
  rfl

/-- Evaluation of `OperatorIdeal.stdSeqHilbertBasis` at index $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem stdSeqHilbertBasis_apply (k : ℕ) :
    stdSeqHilbertBasis k = lp.single 2 k (1 : ℝ) := by
  rw [← stdSeqHilbertBasis.repr_symm_single]
  rfl

private lemma memℓp_top_of_summable_sq {w : ℕ → ℝ} (hw_sq : Summable fun k ↦ (w k) ^ 2) :
    Memℓp w ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨√(∑' k, (w k) ^ 2), ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  have hle : (w k) ^ 2 ≤ ∑' j, (w j) ^ 2 :=
    hw_sq.le_tsum k fun j _ ↦ sq_nonneg (w j)
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Given a countable Hilbert basis $e : \mathbb{N} \to U$ and square-summable weights
$w : \mathbb{N} \to \mathbb{R}$, the **weighted Hilbert–Schmidt enlargement embedding**
$J : U \to_L \ell^2(\mathbb{N}, \mathbb{R})$ maps $u \in U$ to the sequence
$k \mapsto w_k \langle u, e_k \rangle_U$. -/
noncomputable def weightedEnlargementCLM (e : HilbertBasis ℕ ℝ U) (w : ℕ → ℝ)
    (hw_sq : Summable fun k ↦ (w k) ^ 2) :
    U →L[ℝ] WeightedSeqSpace :=
  (lp.diagonalCLM (p := 2) (⟨w, memℓp_top_of_summable_sq hw_sq⟩ : lp (fun _ : ℕ ↦ ℝ) ∞)).comp
    e.repr.toContinuousLinearEquiv.toContinuousLinearMap

/-- Coordinate evaluation of `OperatorIdeal.weightedEnlargementCLM`. -/
@[simp, grind =]
theorem weightedEnlargementCLM_apply (e : HilbertBasis ℕ ℝ U) (w : ℕ → ℝ)
    (hw_sq : Summable fun k ↦ (w k) ^ 2) (u : U) (k : ℕ) :
    weightedEnlargementCLM e w hw_sq u k = w k * ⟪u, e k⟫_ℝ := by
  have h : weightedEnlargementCLM e w hw_sq u =
      lp.diagonalCLM (p := 2) (⟨w, memℓp_top_of_summable_sq hw_sq⟩ : lp (fun _ : ℕ ↦ ℝ) ∞)
        (e.repr u) :=
    rfl
  rw [h, lp.diagonalCLM_apply, HilbertBasis.repr_apply_apply, real_inner_comm]

/-- Functional characterization of `OperatorIdeal.weightedEnlargementCLM` as a sequence map. -/
theorem weightedEnlargementCLM_def (e : HilbertBasis ℕ ℝ U) (w : ℕ → ℝ)
    (hw_sq : Summable fun k ↦ (w k) ^ 2) (u : U) :
    (weightedEnlargementCLM e w hw_sq u : ℕ → ℝ) = fun k ↦ w k * ⟪u, e k⟫_ℝ :=
  funext fun k ↦ weightedEnlargementCLM_apply e w hw_sq u k

/-- Action of `OperatorIdeal.weightedEnlargementCLM` on the $k$-th basis vector $e_k$. -/
@[simp]
theorem weightedEnlargementCLM_basis_apply (e : HilbertBasis ℕ ℝ U) (w : ℕ → ℝ)
    (hw_sq : Summable fun k ↦ (w k) ^ 2) (k : ℕ) :
    weightedEnlargementCLM e w hw_sq (e k) = lp.single 2 k (w k) := by
  ext j
  rw [weightedEnlargementCLM_apply, lp.single_apply, Pi.single_apply,
    (orthonormal_iff_ite.mp e.orthonormal) k j]
  by_cases h : j = k
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- The norm of `weightedEnlargementCLM e w hw_sq (e k)` equals $|w_k|$. -/
theorem weightedEnlargementCLM_basis (e : HilbertBasis ℕ ℝ U) (w : ℕ → ℝ)
    (hw_sq : Summable fun k ↦ (w k) ^ 2) (k : ℕ) :
    ‖weightedEnlargementCLM e w hw_sq (e k)‖ = |w k| := by
  rw [weightedEnlargementCLM_basis_apply, lp.norm_single (by norm_num), Real.norm_eq_abs]

/-- If every weight $w_k$ is nonzero, then `OperatorIdeal.weightedEnlargementCLM` is injective. -/
theorem injective_weightedEnlargementCLM (e : HilbertBasis ℕ ℝ U) (w : ℕ → ℝ)
    (hw_sq : Summable fun k ↦ (w k) ^ 2) (hw : ∀ k, w k ≠ 0) :
    Function.Injective (weightedEnlargementCLM e w hw_sq) := by
  intro u v huv
  apply e.repr.injective
  ext k
  have hk := congrArg (fun x : WeightedSeqSpace ↦ x k) huv
  simp only [weightedEnlargementCLM_apply] at hk
  have hinner : ⟪u, e k⟫_ℝ = ⟪v, e k⟫_ℝ := mul_left_cancel₀ (hw k) hk
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, real_inner_comm u (e k),
    real_inner_comm v (e k), hinner]

/-- If every weight $w_k$ is nonzero, then `OperatorIdeal.weightedEnlargementCLM` has dense range
in $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem denseRange_weightedEnlargementCLM (e : HilbertBasis ℕ ℝ U) (w : ℕ → ℝ)
    (hw_sq : Summable fun k ↦ (w k) ^ 2) (hw : ∀ k, w k ≠ 0) :
    DenseRange (weightedEnlargementCLM e w hw_sq) := by
  rw [DenseRange, dense_iff_closure_eq, ← Set.univ_subset_iff]
  have hrange : Set.range stdSeqHilbertBasis ⊆
      (LinearMap.range (weightedEnlargementCLM e w hw_sq).toLinearMap : Set WeightedSeqSpace) := by
    rintro _ ⟨k, rfl⟩
    refine ⟨(w k)⁻¹ • e k, ?_⟩
    change weightedEnlargementCLM e w hw_sq ((w k)⁻¹ • e k) = stdSeqHilbertBasis k
    rw [map_smul, weightedEnlargementCLM_basis_apply, stdSeqHilbertBasis_apply, ← lp.single_smul,
      smul_eq_mul, inv_mul_cancel₀ (hw k)]
  have hspan : Submodule.span ℝ (Set.range stdSeqHilbertBasis) ≤
      LinearMap.range (weightedEnlargementCLM e w hw_sq).toLinearMap :=
    Submodule.span_le.mpr hrange
  have hclos : (⊤ : Submodule ℝ WeightedSeqSpace) ≤
      (LinearMap.range (weightedEnlargementCLM e w hw_sq).toLinearMap).topologicalClosure := by
    rw [← stdSeqHilbertBasis.dense_span]
    exact Submodule.topologicalClosure_mono hspan
  intro x _
  exact hclos trivial

/-- Every weighted enlargement embedding with square-summable weights is a Hilbert–Schmidt
operator. -/
theorem isHilbertSchmidt_weightedEnlargementCLM [CompleteSpace U] (e : HilbertBasis ℕ ℝ U)
    (w : ℕ → ℝ) (hw_sq : Summable fun k ↦ (w k) ^ 2) :
    (weightedEnlargementCLM e w hw_sq).IsHilbertSchmidt := by
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ e,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have heq : (fun k : ℕ ↦ ‖weightedEnlargementCLM e w hw_sq (e k)‖ₑ ^ 2) =
      fun k : ℕ ↦ ENNReal.ofReal ((w k) ^ 2) := by
    ext k
    rw [← ofReal_norm, weightedEnlargementCLM_basis, ← ENNReal.ofReal_pow (abs_nonneg _),
      sq_abs]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ sq_nonneg (w k)) hw_sq]
  exact ENNReal.ofReal_ne_top

/-- The squared Hilbert–Schmidt norm of `OperatorIdeal.weightedEnlargementCLM` equals
$\sum_{k=0}^\infty w_k^2$. -/
theorem hilbertSchmidtNorm_sq_weightedEnlargementCLM [CompleteSpace U] (e : HilbertBasis ℕ ℝ U)
    (w : ℕ → ℝ) (hw_sq : Summable fun k ↦ (w k) ^ 2) :
    (weightedEnlargementCLM e w hw_sq).hilbertSchmidtNorm ^ 2 = ∑' k : ℕ, (w k) ^ 2 := by
  rw [← (isHilbertSchmidt_weightedEnlargementCLM e w hw_sq).tsum_norm_sq_apply e]
  refine tsum_congr fun k ↦ ?_
  rw [weightedEnlargementCLM_basis, sq_abs]

/-! ### Canonical harmonic-weight Hilbert–Schmidt enlargement -/

/-- The canonical harmonic weight sequence $w_k = (k + 1)^{-1}$ for $k \in \mathbb{N}$. -/
noncomputable def harmonicWeight (k : ℕ) : ℝ :=
  ((k : ℝ) + 1)⁻¹

/-- Definitional unfolding of `OperatorIdeal.harmonicWeight`. -/
theorem harmonicWeight_def :
    harmonicWeight = fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ := by
  rfl

/-- Evaluation formula for `OperatorIdeal.harmonicWeight`. -/
@[simp, grind =]
theorem harmonicWeight_apply (k : ℕ) :
    harmonicWeight k = ((k : ℝ) + 1)⁻¹ := by
  rfl

/-- Every harmonic weight $(k + 1)^{-1}$ is strictly positive. -/
theorem harmonicWeight_pos (k : ℕ) : 0 < harmonicWeight k := by
  rw [harmonicWeight_apply]
  positivity

/-- Every harmonic weight $(k + 1)^{-1}$ is nonzero. -/
theorem harmonicWeight_ne_zero (k : ℕ) : harmonicWeight k ≠ 0 :=
  (harmonicWeight_pos k).ne'

/-- The squared harmonic weights $\sum_{k=0}^\infty (k + 1)^{-2}$ are summable. -/
theorem summable_harmonicWeight_sq :
    Summable fun k : ℕ ↦ (harmonicWeight k) ^ 2 := by
  have hbase : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hshift : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    (summable_nat_add_iff 1).mpr hbase
  refine hshift.congr fun k ↦ ?_
  rw [harmonicWeight_apply, Nat.cast_add, Nat.cast_one, inv_pow]

/-- The canonical harmonic-weight Hilbert–Schmidt enlargement embedding
$J_{\mathrm{harm}} : U \to_L \ell^2(\mathbb{N}, \mathbb{R})$ sending
$u \mapsto (k \mapsto (k + 1)^{-1} \langle u, e_k \rangle_U)$. -/
noncomputable def harmonicEnlargementCLM (e : HilbertBasis ℕ ℝ U) :
    U →L[ℝ] WeightedSeqSpace :=
  weightedEnlargementCLM e harmonicWeight summable_harmonicWeight_sq

/-- Definitional unfolding of `OperatorIdeal.harmonicEnlargementCLM`. -/
theorem harmonicEnlargementCLM_def (e : HilbertBasis ℕ ℝ U) :
    harmonicEnlargementCLM e =
      weightedEnlargementCLM e harmonicWeight summable_harmonicWeight_sq := by
  rfl

/-- Coordinate evaluation of `OperatorIdeal.harmonicEnlargementCLM`. -/
@[simp, grind =]
theorem harmonicEnlargementCLM_apply (e : HilbertBasis ℕ ℝ U) (u : U) (k : ℕ) :
    harmonicEnlargementCLM e u k = ((k : ℝ) + 1)⁻¹ * ⟪u, e k⟫_ℝ := by
  rw [harmonicEnlargementCLM_def, weightedEnlargementCLM_apply, harmonicWeight_apply]

/-- The canonical harmonic enlargement embedding is injective. -/
theorem injective_harmonicEnlargementCLM (e : HilbertBasis ℕ ℝ U) :
    Function.Injective (harmonicEnlargementCLM e) :=
  injective_weightedEnlargementCLM e harmonicWeight summable_harmonicWeight_sq
    harmonicWeight_ne_zero

/-- The canonical harmonic enlargement embedding has dense range in
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem denseRange_harmonicEnlargementCLM (e : HilbertBasis ℕ ℝ U) :
    DenseRange (harmonicEnlargementCLM e) :=
  denseRange_weightedEnlargementCLM e harmonicWeight summable_harmonicWeight_sq
    harmonicWeight_ne_zero

/-- The canonical harmonic enlargement embedding is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_harmonicEnlargementCLM [CompleteSpace U] (e : HilbertBasis ℕ ℝ U) :
    (harmonicEnlargementCLM e).IsHilbertSchmidt :=
  isHilbertSchmidt_weightedEnlargementCLM e harmonicWeight summable_harmonicWeight_sq

/-- The squared Hilbert–Schmidt norm of `OperatorIdeal.harmonicEnlargementCLM` equals
$\sum_{k=0}^\infty (k + 1)^{-2}$. -/
theorem hilbertSchmidtNorm_sq_harmonicEnlargementCLM [CompleteSpace U] (e : HilbertBasis ℕ ℝ U) :
    (harmonicEnlargementCLM e).hilbertSchmidtNorm ^ 2 =
      ∑' k : ℕ, ((k : ℝ) + 1)⁻¹ ^ 2 := by
  rw [harmonicEnlargementCLM_def, hilbertSchmidtNorm_sq_weightedEnlargementCLM]
  rfl

/-- The canonical harmonic enlargement embedding has strictly positive Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNorm_harmonicEnlargementCLM_pos [CompleteSpace U] (e : HilbertBasis ℕ ℝ U) :
    0 < (harmonicEnlargementCLM e).hilbertSchmidtNorm := by
  have hsq : 1 ≤ (harmonicEnlargementCLM e).hilbertSchmidtNorm ^ 2 := by
    rw [hilbertSchmidtNorm_sq_harmonicEnlargementCLM]
    have h0 : (((0 : ℕ) : ℝ) + 1)⁻¹ ^ 2 ≤ ∑' k : ℕ, ((k : ℝ) + 1)⁻¹ ^ 2 :=
      summable_harmonicWeight_sq.le_tsum 0 fun k _ ↦ sq_nonneg _
    simpa using h0
  have hpos_sq : 0 < (harmonicEnlargementCLM e).hilbertSchmidtNorm ^ 2 :=
    lt_of_lt_of_le zero_lt_one hsq
  by_contra hle
  push Not at hle
  have hzero : (harmonicEnlargementCLM e).hilbertSchmidtNorm = 0 :=
    le_antisymm hle (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
  rw [hzero, sq, mul_zero] at hpos_sq
  exact lt_irrefl 0 hpos_sq

end WeightedEnlargement

/-! ### Non-degenerate positive and negative witnesses -/

section Witnesses

/-- Non-degenerate positive witness on $U = \ell^2(\mathbb{N}, \mathbb{R})$: the harmonic
enlargement embedding is injective, has dense range, is Hilbert–Schmidt, and has strictly
positive Hilbert–Schmidt norm. -/
theorem witness_harmonicEnlargement_seqSpace :
    Function.Injective (harmonicEnlargementCLM stdSeqHilbertBasis) ∧
      DenseRange (harmonicEnlargementCLM stdSeqHilbertBasis) ∧
      (harmonicEnlargementCLM stdSeqHilbertBasis).IsHilbertSchmidt ∧
      0 < (harmonicEnlargementCLM stdSeqHilbertBasis).hilbertSchmidtNorm :=
  ⟨injective_harmonicEnlargementCLM stdSeqHilbertBasis,
    denseRange_harmonicEnlargementCLM stdSeqHilbertBasis,
    isHilbertSchmidt_harmonicEnlargementCLM stdSeqHilbertBasis,
    hilbertSchmidtNorm_harmonicEnlargementCLM_pos stdSeqHilbertBasis⟩

/-- Negative witness on $U = \ell^2(\mathbb{N}, \mathbb{R})$: the identity operator on an
infinite-dimensional separable Hilbert space is **not** Hilbert–Schmidt, motivating the passage
to a Hilbert–Schmidt enlargement $U \hookrightarrow U_0$. -/
theorem not_isHilbertSchmidt_id_seqSpace :
    ¬ (ContinuousLinearMap.id ℝ WeightedSeqSpace).IsHilbertSchmidt := by
  intro h
  have hsum : Summable fun k : ℕ ↦ ‖stdSeqHilbertBasis k‖ ^ 2 := by
    simpa using h.summable_norm_sq_apply stdSeqHilbertBasis
  have hconst : Summable fun _ : ℕ ↦ (1 : ℝ) := by
    refine hsum.congr fun k ↦ ?_
    rw [stdSeqHilbertBasis.orthonormal.1 k, one_pow]
  have htend : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    hconst.tendsto_atTop_zero
  have hne : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  exact one_ne_zero hne

/-- Non-degenerate block-diagonal Hilbert–Schmidt witness on $\ell^2(\mathbb{N}, \mathbb{R})
\oplus_2 \ell^2(\mathbb{N}, \mathbb{R})$: the diagonal pair of harmonic enlargements is
Hilbert–Schmidt with squared Hilbert–Schmidt norm equal to twice the Basel series. -/
theorem witness_diagCLM_harmonicEnlargement :
    (diagCLM (harmonicEnlargementCLM stdSeqHilbertBasis)
        (harmonicEnlargementCLM stdSeqHilbertBasis)).IsHilbertSchmidt ∧
      (diagCLM (harmonicEnlargementCLM stdSeqHilbertBasis)
        (harmonicEnlargementCLM stdSeqHilbertBasis)).hilbertSchmidtNorm ^ 2 =
        2 * ∑' k : ℕ, ((k : ℝ) + 1)⁻¹ ^ 2 := by
  have hH := isHilbertSchmidt_harmonicEnlargementCLM stdSeqHilbertBasis
  refine ⟨isHilbertSchmidt_diagCLM hH hH, ?_⟩
  rw [hilbertSchmidtNorm_sq_diagCLM hH hH, hilbertSchmidtNorm_sq_harmonicEnlargementCLM, two_mul]

private lemma hilbertSchmidtEnergy_innerSL_basis0 :
    (innerSL ℝ (stdSeqHilbertBasis 0)).hilbertSchmidtEnergy stdSeqHilbertBasis = 1 := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hite : (fun k : ℕ ↦ ‖innerSL ℝ (stdSeqHilbertBasis 0) (stdSeqHilbertBasis k)‖ₑ ^ 2) =
      fun k : ℕ ↦ if k = 0 then (1 : ℝ≥0∞) else 0 := by
    ext k
    simp only [innerSL_apply_apply]
    rw [(orthonormal_iff_ite.mp stdSeqHilbertBasis.orthonormal) 0 k]
    by_cases hk : k = 0
    · subst hk
      simp
    · simp [hk, Ne.symm hk]
  rw [hite, tsum_ite_eq]

/-- Non-degenerate strong Borel Hilbert–Schmidt witness on $\mathbb{R}$ taking values in
$\mathcal{L}(\ell^2(\mathbb{N}, \mathbb{R}), \mathbb{R})$: the scalar family
$t \mapsto t \cdot \langle e_0, \cdot \rangle$ is strongly Borel Hilbert–Schmidt with
Hilbert–Schmidt norm $1$ at $t = 1$. -/
theorem witness_isStronglyBorelHS_rankOne :
    IsStronglyBorelHS (fun t : ℝ ↦ t • (innerSL ℝ (stdSeqHilbertBasis 0))) ∧
      ((1 : ℝ) • (innerSL ℝ (stdSeqHilbertBasis 0))).hilbertSchmidtNorm = 1 := by
  have h0 : (innerSL ℝ (stdSeqHilbertBasis 0)).IsHilbertSchmidt := by
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ stdSeqHilbertBasis,
      hilbertSchmidtEnergy_innerSL_basis0]
    exact ENNReal.one_ne_top
  refine ⟨(IsStronglyBorelHS.const h0).smul_fun measurable_id, ?_⟩
  rw [one_smul, (innerSL ℝ (stdSeqHilbertBasis 0)).hilbertSchmidtNorm_eq_sqrt stdSeqHilbertBasis,
    hilbertSchmidtEnergy_innerSL_basis0]
  simp

end Witnesses

end OperatorIdeal

end
