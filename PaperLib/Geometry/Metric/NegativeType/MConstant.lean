module

public import PaperLib.Geometry.Metric.NegativeType.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral

import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# The $M$-Constant, Wolf's Linear System, and Maximal Signed Measures

This module develops the variational $M$-constant $M(X)$ of Alexander--Stolarsky and Nickolas--Wolf,
Wolf's linear-system characterization on finite metric spaces of $1$-negative type, the
Nickolas--Wolf potential characterization of maximal signed measures, Wolf's invertibility criterion
for strict $1$-negative type, and the standard Lean axioms $K_{2,3}$ counterexample:

1. **Core definitions and compact potential theory**: `Metric.potential` ($d_\mu(x)$),
   `Metric.energyIntegral` ($I(\mu)$), `Metric.totalMassOneSet` ($F_1(X)$),
   `Metric.IsFiniteMConstant`, `Metric.mConstant` ($M(X) \in \mathrm{EReal}$),
   `Metric.finiteMConstant`, `Metric.IsMaximalMeasure`, Lipschitz continuity of
   `Metric.potential`, `[Nonempty X]` lower bound $0 \le M(X)$, guarded bridges between
   `Metric.mConstant` and `Metric.finiteMConstant`, and the compact signed-measure integral
   equivalence for $p$-negative type (`Metric.isPNegativeType_iff_signedMeasure_integral_nonpos`).
2. **Permanence, finite identification, and positivity**: isometric monotonicity
   (`Isometry.mConstant_le`), linear isomorphism `Metric.discreteSignedMeasure` identifying
   `SignedMeasure X` with `X → ℝ` on finite metric spaces, matrix representations via
   `MagnitudeHomology.distanceMatrix X`, vanishing on singletons, and uniform-measure
   positivity on finite spaces with $|X| \ge 2$.
3. **Wolf's linear system, maximal measures, and strict $1$-negative type**: existence and
   nonnegativity of solutions $D b = \mathbf{1}$, characterization of finiteness by
   $\langle b, \mathbf{1}\rangle > 0$, existence and constant-potential characterization of maximal
   measures, Wolf's criterion $\mathrm{IsUnit}(D) \land \langle D^{-1}\mathbf{1}, \mathbf{1}\rangle
   > 0$ for strict $1$-negative type, and the five-point $K_{2,3}$ subspace of $(\mathrm{Fin}\, 3
   \to \mathbb{R}, \|\cdot\|_\infty)$ witnessing failure of $1$-negative type despite
   $\mathrm{IsUnit}(D)$ and $\langle D^{-1}\mathbf{1}, \mathbf{1}\rangle = 1 > 0$.

## Main declarations

* `Metric.potential`, `Metric.energyIntegral`, `Metric.totalMassOneSet`,
  `Metric.IsFiniteMConstant`, `Metric.mConstant`, `Metric.finiteMConstant`,
  `Metric.IsMaximalMeasure`, `Metric.continuous_potential`, `Metric.zero_le_mConstant`,
  `Metric.isFiniteMConstant_iff_mConstant_lt_top`,
  `Metric.IsFiniteMConstant.mConstant_eq_coe_finiteMConstant`,
  `Metric.IsMaximalMeasure.isFiniteMConstant`, `Metric.isMaximalMeasure_iff_eq_finiteMConstant`,
  `Metric.isPNegativeType_iff_signedMeasure_integral_nonpos`.
* `Isometry.mConstant_le`, `Metric.IsFiniteMConstant.of_isometry`,
  `Metric.finiteMConstant_le_of_isometry`, `IsometryEquiv.mConstant_eq`,
  `Metric.mConstant_subtype_le`, `Metric.discreteSignedMeasure`,
  `Metric.potential_eq_mulVec`, `Metric.energyIntegral_eq_dotProduct_mulVec`,
  `Metric.subsingleton_mConstant`, `Metric.two_le_card_uniform_energy_bounds`,
  `Metric.mConstant_pos_of_two_le_card`,
  `Metric.IsFiniteMConstant.finiteMConstant_pos_of_two_le_card`.
* `Metric.dotProduct_one_eq_zero_of_distanceMatrix_mulVec_eq_zero`,
  `Metric.exists_distanceMatrix_mulVec_eq_one`,
  `Metric.nonneg_dotProduct_one_of_distanceMatrix_mulVec_eq_one`,
  `Metric.dotProduct_one_eq_of_distanceMatrix_mulVec_eq_one`,
  `Metric.isFiniteMConstant_iff_dotProduct_one_pos_of_mulVec_eq_one`,
  `Metric.mConstant_eq_top_of_distanceMatrix_mulVec_eq_one`,
  `Metric.isMaximalMeasure_of_distanceMatrix_mulVec_eq_one`,
  `Metric.finiteMConstant_eq_inv_of_distanceMatrix_mulVec_eq_one`.
* `Metric.IsFiniteMConstant.exists_isMaximalMeasure`,
  `Metric.IsMaximalMeasure.potential_eq_finiteMConstant`,
  `Metric.isMaximalMeasure_of_potential_eq_const`.
* `Metric.isStrictPNegativeType_one_iff_isUnit_and_dotProduct_ne_zero`,
  `Metric.isStrictPNegativeType_one_iff_isUnit_and_dotProduct_pos`,
  `Metric.IsStrictPNegativeType.isUnit_distanceMatrix`,
  `Metric.IsStrictPNegativeType.isFiniteMConstant`,
  `Metric.IsStrictPNegativeType.finiteMConstant_eq_inv`.
* `Metric.k23Set`, `Metric.isUnit_distanceMatrix_k23Set`,
  `Metric.dotProduct_inv_distanceMatrix_k23Set`, `Metric.not_isPNegativeType_k23Set_one`.
-/

public section

open Matrix MeasureTheory PaperLib
open scoped RealInnerProductSpace

namespace Metric

/-! ### Core Definitions and Compact Potential Theory -/

section CoreDefinitions

/-- The **potential function** of a signed Borel measure $\mu$ on a pseudo-metric space $X$,
given by $d_\mu(x) = \int_X \mathrm{dist}(x, y)\, d\mu(y)$. -/
noncomputable def potential {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : SignedMeasure X) (x : X) : ℝ :=
  ∫ᵛ y, dist x y ∂[ContinuousLinearMap.mul ℝ ℝ; μ]

/-- Definitional unfolding of `Metric.potential`. -/
theorem potential_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : SignedMeasure X) (x : X) :
    potential μ x = ∫ᵛ y, dist x y ∂[ContinuousLinearMap.mul ℝ ℝ; μ] := by rfl

/-- The **energy integral** of a signed Borel measure $\mu$ on a pseudo-metric space $X$,
given by $I(\mu) = \int_X d_\mu(x)\, d\mu(x)$. -/
noncomputable def energyIntegral {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : SignedMeasure X) : ℝ :=
  ∫ᵛ x, potential μ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ]

/-- Definitional unfolding of `Metric.energyIntegral`. -/
theorem energyIntegral_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : SignedMeasure X) :
    energyIntegral μ = ∫ᵛ x, potential μ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] := by rfl

/-- The affine hyperplane $F_1(X) = \{\mu \in \mathcal{M}(X) \mid \mu(X) = 1\}$ of signed
measures of total mass $1$. -/
def totalMassOneSet (X : Type*) [MeasurableSpace X] : Set (SignedMeasure X) :=
  {μ | μ Set.univ = 1}

/-- Definitional unfolding of `Metric.totalMassOneSet`. -/
theorem totalMassOneSet_def (X : Type*) [MeasurableSpace X] :
    totalMassOneSet X = {μ : SignedMeasure X | μ Set.univ = 1} := by rfl

/-- Membership characterization for `Metric.totalMassOneSet`. -/
@[simp, grind =]
theorem mem_totalMassOneSet {X : Type*} [MeasurableSpace X] {μ : SignedMeasure X} :
    μ ∈ totalMassOneSet X ↔ μ Set.univ = 1 := by rfl

/-- Predicate stating that the variational energy $I(\mu)$ is bounded above over signed measures
of total mass $1$. -/
def IsFiniteMConstant (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X] : Prop :=
  BddAbove (energyIntegral '' totalMassOneSet X)

/-- Definitional unfolding of `Metric.IsFiniteMConstant`. -/
theorem isFiniteMConstant_def (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X] :
    IsFiniteMConstant X = BddAbove (energyIntegral '' totalMassOneSet X) := by rfl

/-- Characterization of `Metric.IsFiniteMConstant`. -/
@[simp, grind =]
theorem isFiniteMConstant_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] :
    IsFiniteMConstant X ↔ BddAbove (energyIntegral '' totalMassOneSet X) := by rfl

/-- The extended-real **$M$-constant** $M(X) = \sup_{\mu \in F_1(X)} I(\mu) \in \mathrm{EReal}$. -/
noncomputable def mConstant (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X] : EReal :=
  sSup ((fun μ ↦ (energyIntegral μ : EReal)) '' totalMassOneSet X)

/-- Definitional unfolding of `Metric.mConstant`. -/
theorem mConstant_def (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X] :
    mConstant X = sSup ((fun μ ↦ (energyIntegral μ : EReal)) '' totalMassOneSet X) := by rfl

/-- The real-valued **$M$-constant** $\sup_{\mu \in F_1(X)} I(\mu) \in \mathbb{R}$, guarded in
theorems by `Metric.IsFiniteMConstant X` and `[Nonempty X]`. -/
noncomputable def finiteMConstant (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X] : ℝ :=
  sSup (energyIntegral '' totalMassOneSet X)

/-- Definitional unfolding of `Metric.finiteMConstant`. -/
theorem finiteMConstant_def (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X] :
    finiteMConstant X = sSup (energyIntegral '' totalMassOneSet X) := by rfl

/-- A signed measure $\mu$ is a **maximal measure** on $X$ if $\mu \in F_1(X)$ and its energy
equals $M(X)$ in $\mathrm{EReal}$ (which automatically forces $M(X) < \infty$). -/
def IsMaximalMeasure (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : SignedMeasure X) : Prop :=
  μ ∈ totalMassOneSet X ∧ (energyIntegral μ : EReal) = mConstant X

/-- Definitional unfolding of `Metric.IsMaximalMeasure`. -/
theorem isMaximalMeasure_def (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : SignedMeasure X) :
    IsMaximalMeasure X μ =
      (μ ∈ totalMassOneSet X ∧ (energyIntegral μ : EReal) = mConstant X) := by rfl

/-- Characterization of `Metric.IsMaximalMeasure`. -/
@[simp, grind =]
theorem isMaximalMeasure_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : SignedMeasure X} :
    IsMaximalMeasure X μ ↔ μ ∈ totalMassOneSet X ∧ (energyIntegral μ : EReal) = mConstant X := by
  rfl

private lemma integrable_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν] {f : X → ℝ}
    (hf : Continuous f) : Integrable f ν := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · exact Integrable.of_finite
  · obtain ⟨x₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.norm.continuousOn
    exact Integrable.of_bound hf.aestronglyMeasurable ‖f x₀‖
      (Filter.Eventually.of_forall fun x ↦ hmax (Set.mem_univ x))

private lemma signedIntegrable_of_continuous_compact {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : SignedMeasure X) {f : X → ℝ}
    (hf : Continuous f) : μ.Integrable f :=
  integrable_of_continuous_compact μ.variation hf

/-- On a compact Borel pseudo-metric space, the potential `Metric.potential μ` of any signed
measure $\mu$ is Lipschitz with constant equal to the total variation $|\mu|(X)$. -/
theorem abs_potential_sub_le {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : SignedMeasure X) (x₁ x₂ : X) :
    |potential μ x₁ - potential μ x₂| ≤ μ.variation.real Set.univ * dist x₁ x₂ := by
  let j := μ.toJordanDecomposition
  have hcont (x : X) : Continuous (fun y : X ↦ dist x y) := continuous_const.dist continuous_id
  have hp (x : X) := integrable_of_continuous_compact j.posPart (hcont x)
  have hn (x : X) := integrable_of_continuous_compact j.negPart (hcont x)
  rw [potential_def, potential_def,
    VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ
      (signedIntegrable_of_continuous_compact μ (hcont x₁)),
    VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ
      (signedIntegrable_of_continuous_compact μ (hcont x₂)),
    show (∫ y, dist x₁ y ∂j.posPart - ∫ y, dist x₁ y ∂j.negPart) -
        (∫ y, dist x₂ y ∂j.posPart - ∫ y, dist x₂ y ∂j.negPart) =
      (∫ y, (dist x₁ y - dist x₂ y) ∂j.posPart) -
        (∫ y, (dist x₁ y - dist x₂ y) ∂j.negPart) by
      rw [integral_sub (hp x₁) (hp x₂), integral_sub (hn x₁) (hn x₂)]; ring]
  have hbd (ν : Measure X) [IsFiniteMeasure ν] :
      |∫ y, (dist x₁ y - dist x₂ y) ∂ν| ≤ ν.real Set.univ * dist x₁ x₂ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := dist x₁ x₂)
      (Filter.Eventually.of_forall fun y ↦ ?_)).trans_eq (mul_comm _ _)
    rw [Real.norm_eq_abs]; exact abs_dist_sub_le x₁ x₂ y
  have hvar : μ.variation.real Set.univ = j.posPart.real Set.univ + j.negPart.real Set.univ := by
    have hv : μ.variation = j.posPart + j.negPart :=
      (SignedMeasure.totalVariation_eq_variation μ).symm
    rw [hv, Measure.real_def, add_apply, ENNReal.toReal_add (measure_ne_top j.posPart Set.univ)
      (measure_ne_top j.negPart Set.univ)]
    rfl
  calc
    |(∫ y, (dist x₁ y - dist x₂ y) ∂j.posPart) - (∫ y, (dist x₁ y - dist x₂ y) ∂j.negPart)|
      ≤ |∫ y, (dist x₁ y - dist x₂ y) ∂j.posPart| +
          |∫ y, (dist x₁ y - dist x₂ y) ∂j.negPart| := abs_sub _ _
    _ ≤ j.posPart.real Set.univ * dist x₁ x₂ + j.negPart.real Set.univ * dist x₁ x₂ :=
        add_le_add (hbd j.posPart) (hbd j.negPart)
    _ = μ.variation.real Set.univ * dist x₁ x₂ := by rw [hvar, add_mul]

/-- On a compact Borel pseudo-metric space, the potential `Metric.potential μ` of any signed
measure $\mu$ is Lipschitz continuous. -/
theorem lipschitzWith_potential {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : SignedMeasure X) :
    LipschitzWith (μ.variation.real Set.univ).toNNReal (potential μ) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal (μ.variation.real Set.univ) ENNReal.toReal_nonneg]
  exact abs_potential_sub_le μ x₁ x₂

/-- On a compact Borel pseudo-metric space, the potential `Metric.potential μ` of any signed
measure $\mu$ is continuous. -/
theorem continuous_potential {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : SignedMeasure X) : Continuous (potential μ) :=
  (lipschitzWith_potential μ).continuous

/-- Any Dirac unit measure `VectorMeasure.dirac x₀ 1` lies in `Metric.totalMassOneSet X`. -/
theorem dirac_mem_totalMassOneSet {X : Type*} [MeasurableSpace X] (x₀ : X) :
    VectorMeasure.dirac x₀ (1 : ℝ) ∈ totalMassOneSet X := by
  rw [mem_totalMassOneSet, VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ x₀)]

/-- Potential of a weighted Dirac measure on a pseudo-metric Borel space. -/
@[simp]
theorem potential_dirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (x₀ : X) (c : ℝ) (x : X) :
    potential (VectorMeasure.dirac x₀ c) x = c * dist x x₀ := by
  rw [potential_def, VectorMeasure.integral_dirac' (f := fun y ↦ dist x y)
    (continuous_const.dist continuous_id).measurable.stronglyMeasurable]
  simp [ContinuousLinearMap.mul_apply', mul_comm]

/-- Energy integral of any Dirac measure vanishes on a pseudo-metric Borel space. -/
@[simp]
theorem energyIntegral_dirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (x₀ : X) (c : ℝ) :
    energyIntegral (VectorMeasure.dirac x₀ c) = 0 := by
  rw [energyIntegral_def]
  have hm : StronglyMeasurable (potential (VectorMeasure.dirac x₀ c)) := by
    rw [show potential (VectorMeasure.dirac x₀ c) = fun x ↦ c * dist x x₀ from
      funext (potential_dirac x₀ c)]
    exact (continuous_const.mul (continuous_id.dist continuous_const)).measurable.stronglyMeasurable
  rw [VectorMeasure.integral_dirac' hm]
  simp [potential_dirac, dist_self]

/-- Every element of `Metric.totalMassOneSet X` has energy bounded above by `Metric.mConstant X`. -/
theorem le_mConstant_of_mem {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : SignedMeasure X} (hμ : μ ∈ totalMassOneSet X) :
    (energyIntegral μ : EReal) ≤ mConstant X :=
  le_sSup ⟨μ, hμ, rfl⟩

/-- On any nonempty Borel pseudo-metric space, $0 \le M(X)$ (witnessed by a Dirac point mass). -/
theorem zero_le_mConstant (X : Type*) [PseudoMetricSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] :
    0 ≤ mConstant X := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hle := le_mConstant_of_mem (dirac_mem_totalMassOneSet x₀)
  rwa [energyIntegral_dirac, EReal.coe_zero] at hle

/-- Every element of `Metric.totalMassOneSet X` has `energyIntegral μ ≤ finiteMConstant X` when
`Metric.IsFiniteMConstant X` holds. -/
theorem IsFiniteMConstant.energyIntegral_le_finiteMConstant {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (hfin : IsFiniteMConstant X) {μ : SignedMeasure X}
    (hμ : μ ∈ totalMassOneSet X) :
    energyIntegral μ ≤ finiteMConstant X :=
  le_csSup (isFiniteMConstant_iff.mp hfin) ⟨μ, hμ, rfl⟩

/-- When `X` is nonempty and `Metric.IsFiniteMConstant X` holds,
`Metric.mConstant X = (Metric.finiteMConstant X : EReal)`. -/
theorem IsFiniteMConstant.mConstant_eq_coe_finiteMConstant {X : Type*} [PseudoMetricSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] (hfin : IsFiniteMConstant X) :
    mConstant X = (finiteMConstant X : EReal) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hne : (energyIntegral '' totalMassOneSet X).Nonempty :=
    ⟨energyIntegral (VectorMeasure.dirac x₀ 1), VectorMeasure.dirac x₀ 1,
      dirac_mem_totalMassOneSet x₀, rfl⟩
  refine le_antisymm (sSup_le fun _ ⟨μ, hμ, hy⟩ ↦
      hy ▸ EReal.coe_le_coe_iff.mpr (hfin.energyIntegral_le_finiteMConstant hμ)) ?_
  obtain ⟨M, hM⟩ := isFiniteMConstant_iff.mp hfin
  have hm_le : mConstant X ≤ M :=
    sSup_le fun _ ⟨μ, hμ, hy⟩ ↦ hy ▸ EReal.coe_le_coe_iff.mpr (hM ⟨μ, hμ, rfl⟩)
  have hm_lt_top : mConstant X < ⊤ := hm_le.trans_lt (EReal.coe_lt_top M)
  have hm_ne_bot : mConstant X ≠ ⊥ := (EReal.bot_lt_zero.trans_le (zero_le_mConstant X)).ne'
  rw [← EReal.coe_toReal hm_lt_top.ne hm_ne_bot, EReal.coe_le_coe_iff]
  refine csSup_le hne fun _ ⟨μ, hμ, hy⟩ ↦ ?_
  have hle : (energyIntegral μ : EReal) ≤ mConstant X := le_mConstant_of_mem hμ
  rw [← EReal.coe_toReal hm_lt_top.ne hm_ne_bot, EReal.coe_le_coe_iff] at hle
  exact hy ▸ hle

/-- On a nonempty Borel pseudo-metric space, `Metric.IsFiniteMConstant X` holds if and only if
`Metric.mConstant X < ⊤`. -/
theorem isFiniteMConstant_iff_mConstant_lt_top (X : Type*) [PseudoMetricSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] :
    IsFiniteMConstant X ↔ mConstant X < ⊤ := by
  refine ⟨fun hfin ↦ hfin.mConstant_eq_coe_finiteMConstant ▸ EReal.coe_lt_top _, fun hlt ↦ ?_⟩
  have hm_ne_bot : mConstant X ≠ ⊥ := (EReal.bot_lt_zero.trans_le (zero_le_mConstant X)).ne'
  refine isFiniteMConstant_iff.mpr ⟨(mConstant X).toReal, fun _ ⟨μ, hμ, hy⟩ ↦ ?_⟩
  have hle : (energyIntegral μ : EReal) ≤ mConstant X := le_mConstant_of_mem hμ
  rw [← EReal.coe_toReal hlt.ne hm_ne_bot, EReal.coe_le_coe_iff] at hle
  exact hy ▸ hle

/-- On a nonempty Borel pseudo-metric space with finite $M$-constant,
$0 \le \mathrm{finiteMConstant}\, X$. -/
theorem IsFiniteMConstant.zero_le_finiteMConstant {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (hfin : IsFiniteMConstant X) :
    0 ≤ finiteMConstant X := by
  rw [← EReal.coe_nonneg, ← hfin.mConstant_eq_coe_finiteMConstant]
  exact zero_le_mConstant X

/-- Any maximal measure automatically implies `Metric.IsFiniteMConstant X`. -/
theorem IsMaximalMeasure.isFiniteMConstant {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : SignedMeasure X} (hμ : IsMaximalMeasure X μ) :
    IsFiniteMConstant X := by
  obtain ⟨_, heq⟩ := isMaximalMeasure_iff.mp hμ
  refine isFiniteMConstant_iff.mpr ⟨energyIntegral μ, fun _ ⟨ν, hν, hy⟩ ↦ ?_⟩
  rw [← EReal.coe_le_coe_iff, ← hy, heq]
  exact le_mConstant_of_mem hν

/-- A maximal measure attains `energyIntegral μ = finiteMConstant X`. -/
theorem IsMaximalMeasure.energyIntegral_eq_finiteMConstant {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : SignedMeasure X} (hμ : IsMaximalMeasure X μ) :
    energyIntegral μ = finiteMConstant X := by
  obtain ⟨hmem, heq⟩ := isMaximalMeasure_iff.mp hμ
  refine le_antisymm (hμ.isFiniteMConstant.energyIntegral_le_finiteMConstant hmem)
    (csSup_le ⟨energyIntegral μ, μ, hmem, rfl⟩ fun _ ⟨ν, hν, hy⟩ ↦ ?_)
  rw [← EReal.coe_le_coe_iff, ← hy, heq]
  exact le_mConstant_of_mem hν

/-- Under `Metric.IsFiniteMConstant X` and `[Nonempty X]`, maximal measures are characterized by
`μ ∈ Metric.totalMassOneSet X` and `energyIntegral μ = finiteMConstant X`. -/
theorem isMaximalMeasure_iff_eq_finiteMConstant {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (hfin : IsFiniteMConstant X) {μ : SignedMeasure X} :
    IsMaximalMeasure X μ ↔ μ ∈ totalMassOneSet X ∧ energyIntegral μ = finiteMConstant X := by
  rw [isMaximalMeasure_iff, hfin.mConstant_eq_coe_finiteMConstant, EReal.coe_eq_coe_iff]

private lemma continuous_dist_rpow {X : Type*} [PseudoMetricSpace X] {p : ℝ} (hp : 0 < p) :
    Continuous (fun q : X × X ↦ dist q.1 q.2 ^ p) :=
  (continuous_fst.dist continuous_snd).rpow continuous_const fun _ ↦ Or.inr hp

private lemma continuous_dist_rpow_right {X : Type*} [PseudoMetricSpace X] {p : ℝ} (hp : 0 ≤ p)
    (x : X) : Continuous (fun y : X ↦ dist x y ^ p) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simpa only [Real.rpow_zero] using continuous_const
  · exact (continuous_dist_rpow hp_pos).comp (continuous_const.prodMk continuous_id)

private lemma continuous_dist_rpow_left {X : Type*} [PseudoMetricSpace X] {p : ℝ} (hp : 0 ≤ p)
    (y : X) : Continuous (fun x : X ↦ dist x y ^ p) := by
  simpa only [dist_comm] using continuous_dist_rpow_right hp y

private lemma integrable_dist_rpow_compact {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : SignedMeasure X) {p : ℝ} (hp : 0 ≤ p) (x : X) :
    μ.Integrable (fun y ↦ dist x y ^ p) :=
  signedIntegrable_of_continuous_compact μ (continuous_dist_rpow_right hp x)

private lemma continuous_setIntegral_dist_rpow {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : SignedMeasure X) {p : ℝ} (hp : 0 < p) (s : Set X) :
    Continuous (fun x ↦ ∫ᵛ y in s, dist x y ^ p ∂[ContinuousLinearMap.mul ℝ ℝ; μ]) := by
  rcases isEmpty_or_nonempty X with _ | hne
  · exact continuous_iff_continuousAt.mpr fun x ↦ isEmptyElim x
  · obtain ⟨q₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn
      (⟨(Classical.choice hne, Classical.choice hne), Set.mem_univ _⟩ :
        (Set.univ : Set (X × X)).Nonempty)
      (continuous_dist_rpow hp).continuousOn
    refine VectorMeasure.continuous_of_dominated
      (fun x ↦
        (continuous_dist_rpow_right hp.le x).measurable.stronglyMeasurable.aestronglyMeasurable)
      (fun x ↦ Filter.Eventually.of_forall fun y ↦ ?_) (integrable_const (dist q₀.1 q₀.2 ^ p))
      (Filter.Eventually.of_forall fun y ↦ continuous_dist_rpow_left hp.le y)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
    exact hmax (Set.mem_univ (x, y))

private lemma norm_setIntegral_mul_le {X : Type*} [MeasurableSpace X] (μ : SignedMeasure X)
    {s : Set X} {f : X → ℝ} {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ x ∈ s, ‖f x‖ ≤ C) :
    ‖∫ᵛ x in s, f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ]‖ ≤ C * μ.variation.real s := by
  have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ by
        simp [ContinuousLinearMap.mul_apply']
  calc
    ‖∫ᵛ x in s, f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ]‖
      ≤ C * ‖ContinuousLinearMap.mul ℝ ℝ‖ * μ.variation.real s :=
        VectorMeasure.norm_setIntegral_le_of_norm_le_const hbd
    _ ≤ C * 1 * μ.variation.real s := by gcongr
    _ = C * μ.variation.real s := by rw [mul_one]

private lemma exists_measurable_ball_partition {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (z : Fin m → X) (E : Fin m → Set X),
      (∀ i, MeasurableSet (E i)) ∧ (Pairwise fun i j ↦ Disjoint (E i) (E j)) ∧
      (⋃ i, E i) = Set.univ ∧ ∀ i, E i ⊆ Metric.ball (z i) δ := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z : X ↦ Metric.ball z δ)
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩)
  let e : Fin t.card ≃ t := (Finset.equivFin t).symm
  let z : Fin t.card → X := fun i ↦ (e i).1
  let E : Fin t.card → Set X := fun i ↦
    Metric.ball (z i) δ \ ⋃ j ∈ Finset.univ.filter (· < i), Metric.ball (z j) δ
  have hEm : ∀ i, MeasurableSet (E i) := fun i ↦
    measurableSet_ball.diff (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_ball)
  have hEd : Pairwise fun i j ↦ Disjoint (E i) (E j) := fun i j hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hxj.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩) hxi.1)
      · exact hxi.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩) hxj.1)
  have hEu : (⋃ i, E i) = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨y, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    let sIdx : Finset (Fin t.card) := Finset.univ.filter fun i ↦ x ∈ Metric.ball (z i) δ
    have hsne : sIdx.Nonempty :=
      ⟨e.symm ⟨y, hy.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [z] using hy.2⟩⟩
    let i₀ := sIdx.min' hsne
    refine Set.mem_iUnion.mpr ⟨i₀, (Finset.mem_filter.mp (sIdx.min'_mem hsne)).2, fun hx ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
    exact (Finset.min'_le sIdx j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩)).not_gt
      (Finset.mem_filter.mp hj).2
  exact ⟨t.card, z, E, hEm, hEd, hEu, fun i x hx ↦ hx.1⟩

private lemma signedMeasure_integral_nonpos_of_pos {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} (hp : 0 < p)
    (hX : IsPNegativeType X p) {μ : SignedMeasure X} (hμ : μ Set.univ = 0) :
    ∫ᵛ x, (∫ᵛ y, dist x y ^ p ∂[ContinuousLinearMap.mul ℝ ℝ; μ])
      ∂[ContinuousLinearMap.mul ℝ ℝ; μ] ≤ 0 := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let M : ℝ := μ.variation.real Set.univ
  let η : ℝ := ε / (M + 1) ^ 2
  have hden_pos : 0 < (M + 1) ^ 2 := by positivity
  have hη_pos : 0 < η := div_pos hε hden_pos
  have huc : UniformContinuous (fun q : X × X ↦ dist q.1 q.2 ^ p) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_dist_rpow hp)
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc η hη_pos
  obtain ⟨m, z, E, hEm, hEd, hEu, hEb⟩ := exists_measurable_ball_partition (X := X) hδ
  have hsum_μ : ∑ i : Fin m, μ (E i) = 0 := by
    have hconst : (∑ i : Fin m, ∫ᵛ _ in E i, (1 : ℝ) ∂[B; μ]) =
        ∫ᵛ _ in Set.univ, (1 : ℝ) ∂[B; μ] := by
      rw [← hEu]
      exact (VectorMeasure.setIntegral_iUnion_fintype hEm hEd fun i ↦
        (signedIntegrable_of_continuous_compact μ continuous_const).integrableOn).symm
    simpa [VectorMeasure.setIntegral_const, VectorMeasure.setIntegral_univ, B,
      ContinuousLinearMap.mul_apply', hμ] using hconst
  have hsum_var : ∑ i : Fin m, μ.variation.real (E i) = M := by
    simp only [M, Measure.real_def]
    rw [← hEu, measure_iUnion hEd hEm, tsum_fintype,
      ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _]
  have houter : (∫ᵛ x, (∫ᵛ y, dist x y ^ p ∂[B; μ]) ∂[B; μ]) =
      ∑ i : Fin m, ∑ j : Fin m, ∫ᵛ x in E i, (∫ᵛ y in E j, dist x y ^ p ∂[B; μ]) ∂[B; μ] := by
    have hcont_univ : Continuous (fun x ↦ ∫ᵛ y, dist x y ^ p ∂[B; μ]) := by
      simpa only [VectorMeasure.setIntegral_univ] using
        continuous_setIntegral_dist_rpow μ hp Set.univ
    rw [← VectorMeasure.setIntegral_univ, ← hEu, VectorMeasure.setIntegral_iUnion_fintype hEm hEd
      fun i ↦ (signedIntegrable_of_continuous_compact μ hcont_univ).integrableOn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner_fn (x : X) :
        (∫ᵛ y, dist x y ^ p ∂[B; μ]) = ∑ j : Fin m, ∫ᵛ y in E j, dist x y ^ p ∂[B; μ] := by
      rw [← VectorMeasure.setIntegral_univ, ← hEu, VectorMeasure.setIntegral_iUnion_fintype hEm hEd
        fun j ↦ (integrable_dist_rpow_compact μ hp.le x).integrableOn]
    simp_rw [hinner_fn]
    exact VectorMeasure.integral_finsetSum Finset.univ fun j _ ↦
      signedIntegrable_of_continuous_compact _ (continuous_setIntegral_dist_rpow μ hp (E j))
  have hterm (i j : Fin m) :
      (∫ᵛ x in E i, (∫ᵛ y in E j, dist x y ^ p ∂[B; μ]) ∂[B; μ]) -
          μ (E i) * μ (E j) * dist (z i) (z j) ^ p ≤
        η * μ.variation.real (E i) * μ.variation.real (E j) := by
    let c : ℝ := dist (z i) (z j) ^ p
    have hsub_y (x : X) : (∫ᵛ y in E j, (dist x y ^ p - c) ∂[B; μ]) =
        (∫ᵛ y in E j, dist x y ^ p ∂[B; μ]) - c * μ (E j) := by
      change (∫ᵛ y in E j, ((fun y : X ↦ dist x y ^ p) - fun _ : X ↦ c) y ∂[B; μ]) = _
      rw [VectorMeasure.integral_sub (integrable_dist_rpow_compact μ hp.le x).integrableOn
        (signedIntegrable_of_continuous_compact μ continuous_const).integrableOn,
        VectorMeasure.setIntegral_const]
      simp [B]
    have hdiff : (∫ᵛ x in E i, (∫ᵛ y in E j, dist x y ^ p ∂[B; μ]) ∂[B; μ]) -
          μ (E i) * μ (E j) * c =
        ∫ᵛ x in E i, (∫ᵛ y in E j, (dist x y ^ p - c) ∂[B; μ]) ∂[B; μ] := by
      simp_rw [hsub_y]
      change _ = ∫ᵛ x in E i,
        ((fun x : X ↦ ∫ᵛ y in E j, dist x y ^ p ∂[B; μ]) - fun _ : X ↦ c * μ (E j)) x ∂[B; μ]
      rw [VectorMeasure.integral_sub (signedIntegrable_of_continuous_compact _
          (continuous_setIntegral_dist_rpow μ hp (E j))).integrableOn
        (signedIntegrable_of_continuous_compact _ continuous_const).integrableOn,
        VectorMeasure.setIntegral_const]
      simp only [B, ContinuousLinearMap.mul_apply']; ring
    have hbd_x : ∀ x ∈ E i,
        ‖∫ᵛ y in E j, (dist x y ^ p - c) ∂[B; μ]‖ ≤ η * μ.variation.real (E j) := fun x hx ↦
      norm_setIntegral_mul_le μ hη_pos.le fun y hy ↦ by
        have hdist : dist (x, y) (z i, z j) < δ := by
          rw [Prod.dist_eq]
          exact max_lt (Metric.mem_ball.mp (hEb i hx)) (Metric.mem_ball.mp (hEb j hy))
        simpa [Real.norm_eq_abs, Real.dist_eq, c] using (hδ_uc hdist).le
    rw [hdiff]
    refine (le_abs_self _).trans ((norm_setIntegral_mul_le μ
      (mul_nonneg hη_pos.le ENNReal.toReal_nonneg) hbd_x).trans_eq
      (by simp only [Measure.real_def]; ring))
  have herr_sum : (∑ i : Fin m, ∑ j : Fin m,
      η * μ.variation.real (E i) * μ.variation.real (E j)) ≤ ε := by
    have hfac : (∑ i : Fin m, ∑ j : Fin m, η * μ.variation.real (E i) * μ.variation.real (E j)) =
        η * (∑ i : Fin m, μ.variation.real (E i)) ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    rw [hfac, hsum_var]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM (by linarith) 2) hη_pos.le).trans_eq
      (div_mul_cancel₀ ε hden_pos.ne')
  rw [houter]
  have hdisc := hX.sum_nonpos z hsum_μ
  have hle : (∑ i : Fin m, ∑ j : Fin m,
      ∫ᵛ x in E i, (∫ᵛ y in E j, dist x y ^ p ∂[B; μ]) ∂[B; μ]) ≤
      (∑ i : Fin m, ∑ j : Fin m, μ (E i) * μ (E j) * dist (z i) (z j) ^ p) +
        ∑ i : Fin m, ∑ j : Fin m, η * μ.variation.real (E i) * μ.variation.real (E j) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by linarith [hterm i j]
  linarith

private lemma finset_sum_nonpos_of_signedMeasure_integral_nonpos {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ μ : SignedMeasure X, μ Set.univ = 0 →
      ∫ᵛ x, (∫ᵛ y, dist x y ^ p ∂[ContinuousLinearMap.mul ℝ ℝ; μ])
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ] ≤ 0)
    (s : Finset X) {ξ : X → ℝ} (hξ : ∑ x ∈ s, ξ x = 0) :
    ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * dist x y ^ p ≤ 0 := by
  classical
  let B := ContinuousLinearMap.mul ℝ ℝ
  let μ : SignedMeasure X := ∑ x ∈ s, ξ x • VectorMeasure.dirac x 1
  have hμ_univ : μ Set.univ = 0 := by
    simpa only [μ, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul,
      VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ _), mul_one] using hξ
  have hinner (x : X) : (∫ᵛ y, dist x y ^ p ∂[B; μ]) = ∑ y ∈ s, ξ y * dist x y ^ p := by
    rw [VectorMeasure.integral_finsetSum_vectorMeasure fun y _ ↦
      integrable_dist_rpow_compact _ hp x]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_dirac'
      (continuous_dist_rpow_right hp x).measurable.stronglyMeasurable]
    simp [B]
  have hcont_outer : Continuous (fun x : X ↦ ∑ y ∈ s, ξ y * dist x y ^ p) :=
    continuous_finsetSum s fun y _ ↦ continuous_const.mul (continuous_dist_rpow_left hp y)
  have houter : (∫ᵛ x, (∫ᵛ y, dist x y ^ p ∂[B; μ]) ∂[B; μ]) =
      ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * dist x y ^ p := by
    simp_rw [hinner]
    rw [VectorMeasure.integral_finsetSum_vectorMeasure fun x _ ↦
      signedIntegrable_of_continuous_compact _ hcont_outer]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [VectorMeasure.integral_smul_vectorMeasure,
      VectorMeasure.integral_dirac' hcont_outer.measurable.stronglyMeasurable]
    simp [B, Finset.mul_sum, mul_assoc]
  rw [← houter]
  exact h μ hμ_univ

/-- **Compact signed-measure integral characterization** of $p$-negative type: on a compact
Borel pseudo-metric space with $p \ge 0$, $X$ has $p$-negative type if and only if
$\int_X \int_X \mathrm{dist}(x, y)^p\, d\mu(y)\, d\mu(x) \le 0$ for every signed Borel measure
$\mu$ with $\mu(X) = 0$. -/
theorem isPNegativeType_iff_signedMeasure_integral_nonpos {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} (hp : 0 ≤ p) :
    IsPNegativeType X p ↔
      ∀ μ : SignedMeasure X, μ Set.univ = 0 →
        ∫ᵛ x, (∫ᵛ y, dist x y ^ p ∂[ContinuousLinearMap.mul ℝ ℝ; μ])
          ∂[ContinuousLinearMap.mul ℝ ℝ; μ] ≤ 0 := by
  refine ⟨fun hX μ hμ ↦ ?_, fun h ↦ isPNegativeType_iff_finset.mpr ⟨hp, fun s ξ hξ ↦ ?_⟩⟩
  · rcases hp.eq_or_lt with rfl | hp_pos
    · have hzero : (fun x : X ↦ ∫ᵛ y, dist x y ^ (0 : ℝ) ∂[ContinuousLinearMap.mul ℝ ℝ; μ]) =
          fun _ ↦ 0 := funext fun _ ↦ by
        simp only [Real.rpow_zero, VectorMeasure.integral_const, ContinuousLinearMap.mul_apply',
          hμ, mul_zero]
      rw [hzero, VectorMeasure.integral_zero]
    · exact signedMeasure_integral_nonpos_of_pos hp_pos hX hμ
  · exact finset_sum_nonpos_of_signedMeasure_integral_nonpos hp h s hξ

end CoreDefinitions

/-! ### Isometric Monotonicity, Finite Identification, and Positivity -/

section PermanenceAndFinite

private lemma isFiniteMConstant_of_isEmpty (X : Type*) [PseudoMetricSpace X] [IsEmpty X]
    [MeasurableSpace X] : IsFiniteMConstant X :=
  isFiniteMConstant_iff.mpr ⟨0, fun _ ⟨μ, hμ, _⟩ ↦ absurd (mem_totalMassOneSet.mp hμ)
    (by rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), VectorMeasure.empty]; exact zero_ne_one)⟩

private lemma potential_map_of_isometry {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Isometry f) (μ : SignedMeasure X) (x : X) :
    potential (μ.map f) (f x) = potential μ x := by
  rw [potential_def, potential_def]
  have hcont : Continuous (fun y : Y ↦ dist (f x) y) := continuous_const.dist continuous_id
  rw [VectorMeasure.integral_map hf.continuous.measurable
    hcont.measurable.stronglyMeasurable.aestronglyMeasurable
    (signedIntegrable_of_continuous_compact μ (hcont.comp hf.continuous))]
  exact VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ hf.dist_eq x y)

/-- **Isometric monotonicity of the $M$-constant**: if $f : X \to Y$ is an isometry between
compact Borel pseudo-metric spaces, then $M(X) \le M(Y)$. -/
theorem _root_.Isometry.mConstant_le {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [PseudoMetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : X → Y} (hf : Isometry f) :
    mConstant X ≤ mConstant Y := by
  refine sSup_le ?_
  rintro _ ⟨μ, hμ, rfl⟩
  have hmem : μ.map f ∈ totalMassOneSet Y := by
    rw [mem_totalMassOneSet, VectorMeasure.map_apply _ hf.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ]
    exact mem_totalMassOneSet.mp hμ
  have henergy : energyIntegral (μ.map f) = energyIntegral μ := by
    rw [energyIntegral_def, energyIntegral_def]
    have hcont : Continuous (potential (μ.map f)) := continuous_potential (μ.map f)
    rw [VectorMeasure.integral_map hf.continuous.measurable
      hcont.measurable.stronglyMeasurable.aestronglyMeasurable
      (signedIntegrable_of_continuous_compact μ (hcont.comp hf.continuous))]
    exact VectorMeasure.integral_congr_ae
      (Filter.Eventually.of_forall fun x ↦ potential_map_of_isometry hf μ x)
  change (energyIntegral μ : EReal) ≤ mConstant Y
  rw [← henergy]
  exact le_mConstant_of_mem hmem

/-- Finiteness of the $M$-constant pulls back along an isometry between compact Borel
pseudo-metric spaces. -/
theorem IsFiniteMConstant.of_isometry {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [PseudoMetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (hY : IsFiniteMConstant Y) {f : X → Y} (hf : Isometry f) :
    IsFiniteMConstant X := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact isFiniteMConstant_of_isEmpty X
  · have hNE_Y : Nonempty Y := ⟨f (Classical.arbitrary X)⟩
    rw [isFiniteMConstant_iff_mConstant_lt_top] at hY ⊢
    exact hf.mConstant_le.trans_lt hY

/-- Monotonicity of `Metric.finiteMConstant` along an isometry when the target has finite
$M$-constant. -/
theorem finiteMConstant_le_of_isometry {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hf : Isometry f) (hY : IsFiniteMConstant Y) :
    finiteMConstant X ≤ finiteMConstant Y := by
  have hNE_Y : Nonempty Y := ⟨f (Classical.arbitrary X)⟩
  have hX : IsFiniteMConstant X := hY.of_isometry hf
  rw [← EReal.coe_le_coe_iff, ← hX.mConstant_eq_coe_finiteMConstant,
    ← hY.mConstant_eq_coe_finiteMConstant]
  exact hf.mConstant_le

/-- Invariance of `Metric.mConstant` under isometric equivalences of compact Borel pseudo-metric
spaces. -/
theorem _root_.IsometryEquiv.mConstant_eq {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [PseudoMetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (e : X ≃ᵢ Y) :
    mConstant X = mConstant Y :=
  le_antisymm e.isometry.mConstant_le e.symm.isometry.mConstant_le

/-- Subspace monotonicity $M(s) \le M(Y)$ for any compact subset $s$ of a compact Borel
pseudo-metric space $Y$. -/
theorem mConstant_subtype_le {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (s : Set Y) [CompactSpace s] :
    mConstant s ≤ mConstant Y :=
  isometry_subtype_coe.mConstant_le

section FiniteSpace

variable {X : Type*} [MetricSpace X] [Fintype X] [MeasurableSpace X] [BorelSpace X]

/-- Linear isomorphism identifying weight vectors `v : X → ℝ` with signed Borel measures
`SignedMeasure X` on a finite metric space, via $v \mapsto \sum_{x \in X} v(x)\, \delta_x$ and
$\mu \mapsto (x \mapsto \mu(\{x\}))$. -/
noncomputable def discreteSignedMeasure : (X → ℝ) ≃ₗ[ℝ] SignedMeasure X where
  toFun v := ∑ x : X, v x • VectorMeasure.dirac x 1
  map_add' v w := by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]
  invFun μ x := μ {x}
  left_inv v := by
    classical
    ext y
    simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single y]
    · simp [VectorMeasure.dirac_apply_of_mem (MeasurableSet.singleton y) (Set.mem_singleton y)]
    · intro x _ hxy
      rw [VectorMeasure.dirac_apply_of_notMem (by simp [hxy]), mul_zero]
    · intro hy; exact False.elim (hy (Finset.mem_univ y))
  right_inv μ := by
    classical
    ext s hs
    simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul]
    have hterm (x : X) :
        μ {x} * VectorMeasure.dirac x (1 : ℝ) s = if x ∈ s then μ {x} else 0 := by
      by_cases hx : x ∈ s
      · simp [VectorMeasure.dirac_apply_of_mem hs hx, hx]
      · simp [VectorMeasure.dirac_apply_of_notMem hx, hx]
    simp_rw [hterm, ← Finset.sum_filter]
    have hunion : (⋃ x ∈ Finset.univ.filter (· ∈ s), ({x} : Set X)) = s := by ext y; simp
    have hsum : ∀ t : Finset X, μ (⋃ x ∈ t, ({x} : Set X)) = ∑ x ∈ t, μ {x} := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha, VectorMeasure.of_union, ih]
        · rw [Set.disjoint_iff]
          rintro z ⟨rfl, hz⟩
          simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hz
          rcases hz with ⟨i, hi, rfl⟩
          exact ha hi
        · exact MeasurableSet.singleton a
        · exact Finset.measurableSet_biUnion t fun x _ ↦ MeasurableSet.singleton x
    rw [← hsum (Finset.univ.filter (· ∈ s)), hunion]

/-- Definitional evaluation of `Metric.discreteSignedMeasure`. -/
theorem discreteSignedMeasure_apply (v : X → ℝ) :
    discreteSignedMeasure v = ∑ x : X, v x • VectorMeasure.dirac x 1 := by rfl

/-- Evaluation of `Metric.discreteSignedMeasure.symm`. -/
@[simp, grind =]
theorem discreteSignedMeasure_symm_apply (μ : SignedMeasure X) (x : X) :
    discreteSignedMeasure.symm μ x = μ {x} := by rfl

/-- Total mass of `Metric.discreteSignedMeasure v` on `Set.univ`. -/
@[simp, grind =]
theorem discreteSignedMeasure_univ (v : X → ℝ) :
    discreteSignedMeasure v Set.univ = ∑ x : X, v x := by
  simp only [discreteSignedMeasure_apply, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
    smul_eq_mul, VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ _), mul_one]

/-- Membership in `Metric.totalMassOneSet X` for `Metric.discreteSignedMeasure v`. -/
theorem discreteSignedMeasure_mem_totalMassOneSet_iff (v : X → ℝ) :
    discreteSignedMeasure v ∈ totalMassOneSet X ↔ ∑ x : X, v x = 1 := by
  rw [mem_totalMassOneSet, discreteSignedMeasure_univ]

/-- Potential of `Metric.discreteSignedMeasure v` as a finite sum. -/
theorem potential_discreteSignedMeasure (v : X → ℝ) (x : X) :
    potential (discreteSignedMeasure v) x = ∑ y : X, v y * dist x y := by
  rw [potential_def, discreteSignedMeasure_apply, VectorMeasure.integral_finsetSum_vectorMeasure]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul, VectorMeasure.integral_dirac,
      ContinuousLinearMap.mul_apply', mul_one]
  · intro y _
    exact signedIntegrable_of_continuous_compact _ (continuous_const.dist continuous_id)

/-- Energy integral of `Metric.discreteSignedMeasure v` as a finite double sum. -/
theorem energyIntegral_discreteSignedMeasure (v : X → ℝ) :
    energyIntegral (discreteSignedMeasure v) = ∑ x : X, ∑ y : X, v x * v y * dist x y := by
  rw [energyIntegral_def, discreteSignedMeasure_apply,
    VectorMeasure.integral_finsetSum_vectorMeasure]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul, VectorMeasure.integral_dirac,
      ContinuousLinearMap.mul_apply', mul_one, ← discreteSignedMeasure_apply,
      potential_discreteSignedMeasure, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  · intro x _
    exact signedIntegrable_of_continuous_compact _
      (continuous_potential (discreteSignedMeasure v))

/-- Matrix representation of the potential on a finite metric space:
`potential μ x = (MagnitudeHomology.distanceMatrix X *ᵥ discreteSignedMeasure.symm μ) x`. -/
theorem potential_eq_mulVec (μ : SignedMeasure X) (x : X) :
    potential μ x =
      (MagnitudeHomology.distanceMatrix X *ᵥ discreteSignedMeasure.symm μ) x := by
  have hμ : discreteSignedMeasure (discreteSignedMeasure.symm μ) = μ :=
    discreteSignedMeasure.apply_symm_apply μ
  conv_lhs => rw [← hμ, potential_discreteSignedMeasure]
  simp only [Matrix.mulVec, dotProduct, MagnitudeHomology.distanceMatrix_apply,
    discreteSignedMeasure_symm_apply]
  exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _

/-- Matrix representation of the energy integral on a finite metric space:
`energyIntegral μ = v ⬝ᵥ (D *ᵥ v)` where `v = discreteSignedMeasure.symm μ`. -/
theorem energyIntegral_eq_dotProduct_mulVec (μ : SignedMeasure X) :
    energyIntegral μ =
      discreteSignedMeasure.symm μ ⬝ᵥ
        (MagnitudeHomology.distanceMatrix X *ᵥ discreteSignedMeasure.symm μ) := by
  have hμ := discreteSignedMeasure.apply_symm_apply μ
  conv_lhs => rw [← hμ, energyIntegral_discreteSignedMeasure]
  simp only [dotProduct, Matrix.mulVec, MagnitudeHomology.distanceMatrix_apply,
    discreteSignedMeasure_symm_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private lemma dotProduct_one_symm_of_mem {μ : SignedMeasure X} (hμ : μ ∈ totalMassOneSet X) :
    discreteSignedMeasure.symm μ ⬝ᵥ 1 = 1 := by
  have hsum : ∑ x : X, discreteSignedMeasure.symm μ x = 1 := by
    rw [← discreteSignedMeasure_mem_totalMassOneSet_iff, discreteSignedMeasure.apply_symm_apply μ]
    exact hμ
  simpa [dotProduct] using hsum

end FiniteSpace

/-- On a nonempty subsingleton pseudo-metric space, every energy integral vanishes, so
`Metric.IsFiniteMConstant X`, `Metric.finiteMConstant X = 0`, and `Metric.mConstant X = 0`. -/
theorem subsingleton_mConstant {X : Type*} [PseudoMetricSpace X] [Subsingleton X] [Nonempty X]
    [MeasurableSpace X] :
    IsFiniteMConstant X ∧ finiteMConstant X = 0 ∧ mConstant X = 0 := by
  have henergy (μ : SignedMeasure X) : energyIntegral μ = 0 := by
    have hpot : potential μ = fun _ ↦ 0 := funext fun x ↦ by
      rw [potential_def, show (fun y : X ↦ dist x y) = fun _ ↦ (0 : ℝ) from
        funext fun y ↦ by simp [Subsingleton.elim x y], VectorMeasure.integral_zero]
    rw [energyIntegral_def, hpot, VectorMeasure.integral_zero]
  have hfin : IsFiniteMConstant X :=
    isFiniteMConstant_iff.mpr ⟨0, fun _ ⟨μ, _, hy⟩ ↦ by rw [← hy, henergy μ]⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hmem : VectorMeasure.dirac x₀ (1 : ℝ) ∈ totalMassOneSet X := dirac_mem_totalMassOneSet x₀
  have hfinite : finiteMConstant X = 0 := le_antisymm
    (csSup_le ⟨0, _, hmem, henergy _⟩ fun _ ⟨μ, _, hy⟩ ↦ by rw [← hy, henergy μ])
    (by simpa [henergy] using hfin.energyIntegral_le_finiteMConstant hmem)
  have hm : mConstant X = 0 := le_antisymm
    (sSup_le fun _ ⟨μ, _, hy⟩ ↦ hy ▸ le_of_eq (by dsimp only; rw [henergy μ, EReal.coe_zero]))
    (by simpa [henergy] using le_mConstant_of_mem hmem)
  exact ⟨hfin, hfinite, hm⟩

/-- On a finite metric space with $|X| \ge 2$ and pairwise distinct distance lower bound $d_0$,
the uniform measure $\mu_0 = \frac{1}{|X|} \mathbf{1}$ gives
$\frac{m-1}{m} d_0 \le \frac{1}{m^2}\langle D\mathbf{1}, \mathbf{1}\rangle \le M(X)$. -/
theorem two_le_card_uniform_energy_bounds {X : Type*} [MetricSpace X] [Fintype X]
    [MeasurableSpace X] [BorelSpace X] (hcard : 2 ≤ Fintype.card X) {d₀ : ℝ}
    (hd₀ : ∀ x y : X, x ≠ y → d₀ ≤ dist x y) :
    (((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ)) * d₀ ≤
        (1 / (Fintype.card X : ℝ) ^ 2) *
          ((1 : X → ℝ) ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ 1)) ∧
      ((((1 / (Fintype.card X : ℝ) ^ 2) *
          ((1 : X → ℝ) ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ 1)) : ℝ) : EReal)) ≤
        mConstant X := by
  classical
  let m : ℝ := Fintype.card X
  have hm_ne : m ≠ 0 := by positivity
  let v₀ : X → ℝ := fun _ ↦ m⁻¹
  have hmem : discreteSignedMeasure v₀ ∈ totalMassOneSet X :=
    (discreteSignedMeasure_mem_totalMassOneSet_iff v₀).mpr (by simp [v₀, m, mul_inv_cancel₀ hm_ne])
  have henergy : energyIntegral (discreteSignedMeasure v₀) =
      (1 / m ^ 2) * ((1 : X → ℝ) ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ 1)) := by
    rw [energyIntegral_discreteSignedMeasure]
    simp only [v₀, dotProduct, Matrix.mulVec, MagnitudeHomology.distanceMatrix_apply, Pi.one_apply,
      one_mul, mul_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hoff : (∑ x : X, ∑ y ∈ Finset.univ.erase x, dist x y) =
      (1 : X → ℝ) ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ 1) := by
    simp only [dotProduct, Matrix.mulVec, MagnitudeHomology.distanceMatrix_apply, Pi.one_apply,
      one_mul, mul_one]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun y ↦ dist x y) (Finset.mem_univ x), dist_self,
        zero_add]
  have hrow (x : X) : (m - 1) * d₀ ≤ ∑ y ∈ Finset.univ.erase x, dist x y := by
    have hle := Finset.sum_le_sum fun y (hy : y ∈ Finset.univ.erase x) ↦
      hd₀ x y (Finset.ne_of_mem_erase hy).symm
    rwa [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at hle
  have hsum_lb : m * (m - 1) * d₀ ≤
      (1 : X → ℝ) ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ 1) := by
    rw [← hoff]
    exact (show m * (m - 1) * d₀ = ∑ _x : X, (m - 1) * d₀ by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]).trans_le
        (Finset.sum_le_sum fun x _ ↦ hrow x)
  have hbound : ((m - 1) / m) * d₀ ≤
      (1 / m ^ 2) * ((1 : X → ℝ) ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ 1)) := by
    rw [show ((m - 1) / m) * d₀ = (1 / m ^ 2) * (m * (m - 1) * d₀) by field_simp [hm_ne]]
    exact mul_le_mul_of_nonneg_left hsum_lb (by positivity)
  exact ⟨hbound, henergy ▸ le_mConstant_of_mem hmem⟩

private lemma exists_pos_min_dist_of_two_le_card {X : Type*} [MetricSpace X] [Fintype X]
    (hcard : 2 ≤ Fintype.card X) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ x y : X, x ≠ y → d₀ ≤ dist x y := by
  classical
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
  have hne : (Finset.univ.offDiag : Finset (X × X)).Nonempty :=
    ⟨(x, y), Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩⟩
  refine ⟨Finset.univ.offDiag.inf' hne fun p ↦ dist p.1 p.2, ?_, fun a b hab ↦ ?_⟩
  · rw [Finset.lt_inf'_iff]; exact fun p hp ↦ dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2
  · exact Finset.inf'_le (s := Finset.univ.offDiag) (b := (a, b)) (fun p : X × X ↦ dist p.1 p.2)
      (Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩)

/-- Every finite metric space with $|X| \ge 2$ satisfies $0 < M(X)$. -/
theorem mConstant_pos_of_two_le_card {X : Type*} [MetricSpace X] [Fintype X] [MeasurableSpace X]
    [BorelSpace X] (hcard : 2 ≤ Fintype.card X) :
    0 < mConstant X := by
  obtain ⟨d₀, hd₀_pos, hd₀⟩ := exists_pos_min_dist_of_two_le_card hcard
  obtain ⟨h1, h2⟩ := two_le_card_uniform_energy_bounds hcard hd₀
  have hm_pos : (0 : ℝ) < Fintype.card X := by positivity
  have hm1_pos : (0 : ℝ) < (Fintype.card X : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (by omega : 1 < Fintype.card X))
  exact (EReal.coe_pos.mpr ((by positivity :
    0 < (((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ)) * d₀).trans_le h1)).trans_le h2

/-- Every finite metric space with $|X| \ge 2$ and finite $M$-constant satisfies
$0 < \mathrm{finiteMConstant}\, X$. -/
theorem IsFiniteMConstant.finiteMConstant_pos_of_two_le_card {X : Type*} [MetricSpace X]
    [Fintype X] [MeasurableSpace X] [BorelSpace X] (hfin : IsFiniteMConstant X)
    (hcard : 2 ≤ Fintype.card X) :
    0 < finiteMConstant X := by
  have hNE : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  rw [← EReal.coe_pos, ← hfin.mConstant_eq_coe_finiteMConstant]
  exact mConstant_pos_of_two_le_card hcard

end PermanenceAndFinite

/-! ### Wolf's Linear System, Maximal Measures, and Strict $1$-Negative Type -/

section WolfAndMaximal

private lemma distanceMatrix_isSymm {X : Type*} [PseudoMetricSpace X] :
    (MagnitudeHomology.distanceMatrix X).IsSymm :=
  Matrix.ext fun x y ↦ by simp [MagnitudeHomology.distanceMatrix_apply, dist_comm]

private lemma uniform_dotProduct_mulVec_pos {X : Type*} [MetricSpace X] [Fintype X]
    (hcard : 2 ≤ Fintype.card X) :
    let μ₀ : X → ℝ := fun _ ↦ (Fintype.card X : ℝ)⁻¹
    0 < μ₀ ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ μ₀) ∧ μ₀ ⬝ᵥ 1 = 1 := by
  let m : ℝ := Fintype.card X
  have hm_ne : m ≠ 0 := by positivity
  let μ₀ : X → ℝ := fun _ ↦ m⁻¹
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
  have hterm_pos : 0 < μ₀ x * (dist x y * μ₀ y) :=
    mul_pos (by positivity) (mul_pos (dist_pos.mpr hxy) (by positivity))
  refine ⟨?_, by simp [dotProduct, m, mul_inv_cancel₀ hm_ne]⟩
  simp only [dotProduct, Matrix.mulVec, MagnitudeHomology.distanceMatrix_apply, Finset.mul_sum]
  exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    ⟨x, Finset.mem_univ x, Finset.sum_pos' (fun _ _ ↦ by positivity)
      ⟨y, Finset.mem_univ y, hterm_pos⟩⟩

private lemma dotProduct_mulVec_comm {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (u v : X → ℝ) :
    u ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ v) =
      v ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, distanceMatrix_isSymm.eq,
    dotProduct_comm]

/-- For a finite metric space of $1$-negative type with $|X| \ge 2$, the kernel of
$D = \mathrm{distanceMatrix}\, X$ is contained in $\mathbf{1}^\perp$. -/
theorem dotProduct_one_eq_zero_of_distanceMatrix_mulVec_eq_zero {X : Type*} [MetricSpace X]
    [Fintype X] (hcard : 2 ≤ Fintype.card X) (hX : IsPNegativeType X 1) {u : X → ℝ}
    (hu : MagnitudeHomology.distanceMatrix X *ᵥ u = 0) :
    u ⬝ᵥ 1 = 0 := by
  by_contra hne
  let μ₀ : X → ℝ := fun _ ↦ (Fintype.card X : ℝ)⁻¹
  obtain ⟨hμ₀_pos, hμ₀_one⟩ := uniform_dotProduct_mulVec_pos hcard
  let ξ : X → ℝ := (u ⬝ᵥ 1)⁻¹ • u
  have hξ_one : ξ ⬝ᵥ 1 = 1 := by simp [ξ, smul_dotProduct, inv_mul_cancel₀ hne]
  have hDξ : MagnitudeHomology.distanceMatrix X *ᵥ ξ = 0 := by simp [ξ, Matrix.mulVec_smul, hu]
  let η : X → ℝ := μ₀ - ξ
  have hη_one : η ⬝ᵥ 1 = 0 := by rw [sub_dotProduct, hμ₀_one, hξ_one, sub_self]
  have hnonpos := (isPNegativeType_one_iff_dotProduct_mulVec_nonpos.mp hX) η hη_one
  have hquad : η ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ η) =
      μ₀ ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ μ₀) := by
    simp only [η, sub_dotProduct, Matrix.mulVec_sub, hDξ, sub_zero]
    rw [dotProduct_mulVec_comm ξ μ₀, hDξ, dotProduct_zero, sub_zero]
  linarith

/-- On a finite metric space of $1$-negative type with $|X| \ge 2$, there exists
$b : X \to \mathbb{R}$ solving $D b = \mathbf{1}$. -/
theorem exists_distanceMatrix_mulVec_eq_one {X : Type*} [MetricSpace X] [Fintype X]
    (hcard : 2 ≤ Fintype.card X) (hX : IsPNegativeType X 1) :
    ∃ b : X → ℝ, MagnitudeHomology.distanceMatrix X *ᵥ b = 1 := by
  classical
  let D := MagnitudeHomology.distanceMatrix X
  have hsymm : D.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr distanceMatrix_isSymm
  have := FiniteDimensional.completeSpace ℝ (LinearMap.range D.toEuclideanLin)
  have hrange : LinearMap.range D.toEuclideanLin = (LinearMap.ker D.toEuclideanLin)ᗮ := by
    rw [← hsymm.orthogonal_range, Submodule.orthogonal_orthogonal]
  let v₁ : EuclideanSpace ℝ X := WithLp.toLp 2 (1 : X → ℝ)
  have hv₁ : v₁ ∈ (LinearMap.ker D.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    have hu_mul : D *ᵥ u.ofLp = 0 := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congrArg WithLp.ofLp (LinearMap.mem_ker.mp hu)
    simpa [v₁, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using
      dotProduct_one_eq_zero_of_distanceMatrix_mulVec_eq_zero hcard hX hu_mul
  obtain ⟨b₀, hb₀⟩ := LinearMap.mem_range.mp (hrange ▸ hv₁)
  exact ⟨b₀.ofLp, by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, v₁] using congrArg WithLp.ofLp hb₀⟩

private lemma wolf_b_ineq {X : Type*} [PseudoMetricSpace X] [Fintype X] (hX : IsPNegativeType X 1)
    {b : X → ℝ} (hb : MagnitudeHomology.distanceMatrix X *ᵥ b = 1) {v : X → ℝ}
    (hv : v ⬝ᵥ 1 = 1) :
    0 ≥ -(b ⬝ᵥ 1) * (1 - (b ⬝ᵥ 1) * (v ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ v))) := by
  let η : X → ℝ := b - (b ⬝ᵥ 1) • v
  have hnonpos := (isPNegativeType_one_iff_dotProduct_mulVec_nonpos.mp hX) η
    (by simp [η, sub_dotProduct, smul_dotProduct, hv])
  have h1 : b ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ b) = b ⬝ᵥ 1 := by rw [hb]
  have h2 : v ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ b) = 1 := by rw [hb, hv]
  have h3 : b ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ v) = 1 := by
    rw [dotProduct_mulVec_comm, hb, hv]
  have hquad : η ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ η) =
      -(b ⬝ᵥ 1) * (1 - (b ⬝ᵥ 1) * (v ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ v))) := by
    simp only [η, sub_dotProduct, smul_dotProduct, Matrix.mulVec_sub, Matrix.mulVec_smul,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, h1, h2, h3]
    ring
  linarith

/-- Any solution $b$ of $D b = \mathbf{1}$ on a finite metric space of $1$-negative type with
$|X| \ge 2$ satisfies $0 \le \langle b, \mathbf{1}\rangle$. -/
theorem nonneg_dotProduct_one_of_distanceMatrix_mulVec_eq_one {X : Type*} [MetricSpace X]
    [Fintype X] (hcard : 2 ≤ Fintype.card X) (hX : IsPNegativeType X 1) {b : X → ℝ}
    (hb : MagnitudeHomology.distanceMatrix X *ᵥ b = 1) :
    0 ≤ b ⬝ᵥ 1 := by
  by_contra hlt; push Not at hlt
  let μ₀ : X → ℝ := fun _ ↦ (Fintype.card X : ℝ)⁻¹
  obtain ⟨hμ₀_pos, hμ₀_one⟩ := uniform_dotProduct_mulVec_pos hcard
  have hineq := wolf_b_ineq hX hb hμ₀_one
  have hmul : (b ⬝ᵥ 1) * (μ₀ ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ μ₀)) < 0 :=
    mul_neg_of_neg_of_pos hlt hμ₀_pos
  linarith [mul_pos (neg_pos.mpr hlt) (by linarith : 0 < 1 - (b ⬝ᵥ 1) *
    (μ₀ ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ μ₀)))]

/-- The scalar $\langle b, \mathbf{1}\rangle$ is independent of the choice of solution $b$ to
$D b = \mathbf{1}$. -/
theorem dotProduct_one_eq_of_distanceMatrix_mulVec_eq_one {X : Type*} [MetricSpace X] [Fintype X]
    (hcard : 2 ≤ Fintype.card X) (hX : IsPNegativeType X 1)
    {b b' : X → ℝ} (hb : MagnitudeHomology.distanceMatrix X *ᵥ b = 1)
    (hb' : MagnitudeHomology.distanceMatrix X *ᵥ b' = 1) :
    b ⬝ᵥ 1 = b' ⬝ᵥ 1 := by
  have hzero := dotProduct_one_eq_zero_of_distanceMatrix_mulVec_eq_zero hcard hX
    (u := b - b') (by rw [Matrix.mulVec_sub, hb, hb', sub_self])
  rwa [sub_dotProduct, sub_eq_zero] at hzero

/-- When $b$ solves $D b = \mathbf{1}$ and $\langle b, \mathbf{1}\rangle = 0$, the $M$-constant
equals $\top$. -/
theorem mConstant_eq_top_of_distanceMatrix_mulVec_eq_one {X : Type*} [MetricSpace X] [Fintype X]
    [MeasurableSpace X] [BorelSpace X] (hcard : 2 ≤ Fintype.card X)
    {b : X → ℝ} (hb : MagnitudeHomology.distanceMatrix X *ᵥ b = 1) (hb0 : b ⬝ᵥ 1 = 0) :
    mConstant X = ⊤ := by
  let μ₀ : X → ℝ := fun _ ↦ (Fintype.card X : ℝ)⁻¹
  have hμ₀_one : μ₀ ⬝ᵥ 1 = 1 := (uniform_dotProduct_mulVec_pos hcard).2
  have hle_all (C : ℝ) : (C : EReal) ≤ mConstant X := by
    let t : ℝ := (C - μ₀ ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ μ₀)) / 2
    let v : X → ℝ := μ₀ + t • b
    have hmem : discreteSignedMeasure v ∈ totalMassOneSet X :=
      (discreteSignedMeasure_mem_totalMassOneSet_iff v).mpr (by
        have hdot : v ⬝ᵥ 1 = 1 := by simp [v, add_dotProduct, smul_dotProduct, hμ₀_one, hb0]
        simpa [dotProduct] using hdot)
    have henergy : energyIntegral (discreteSignedMeasure v) = C := by
      rw [energyIntegral_eq_dotProduct_mulVec, discreteSignedMeasure.symm_apply_apply]
      have h1 : b ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ μ₀) = 1 := by
        rw [dotProduct_mulVec_comm, hb, hμ₀_one]
      simp only [v, add_dotProduct, smul_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
        dotProduct_add, dotProduct_smul, smul_eq_mul, hb, hμ₀_one, hb0, h1, t]
      ring
    exact henergy ▸ le_mConstant_of_mem hmem
  cases hm : mConstant X with
  | bot => exact absurd (hm ▸ hle_all 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe r =>
    exact absurd (EReal.coe_le_coe_iff.mp (hm ▸ hle_all (r + 1))) (by linarith)
  | top => rfl

private lemma wolf_energy_le_inv {X : Type*} [MetricSpace X] [Fintype X] [MeasurableSpace X]
    [BorelSpace X] (hX : IsPNegativeType X 1) {b : X → ℝ}
    (hb : MagnitudeHomology.distanceMatrix X *ᵥ b = 1) (hbpos : 0 < b ⬝ᵥ 1)
    {μ : SignedMeasure X} (hμ : μ ∈ totalMassOneSet X) :
    energyIntegral μ ≤ (b ⬝ᵥ 1)⁻¹ := by
  have hineq := wolf_b_ineq hX hb (dotProduct_one_symm_of_mem hμ)
  rw [← energyIntegral_eq_dotProduct_mulVec μ] at hineq
  by_contra hlt; push Not at hlt
  have hprod1 : 1 < (b ⬝ᵥ 1) * energyIntegral μ := by
    simpa [mul_inv_cancel₀ hbpos.ne'] using mul_lt_mul_of_pos_left hlt hbpos
  have hprod2 : 0 < -(b ⬝ᵥ 1) * (1 - (b ⬝ᵥ 1) * energyIntegral μ) :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr hbpos) (sub_neg.mpr hprod1)
  linarith

/-- Wolf's finiteness equivalence: for any solution $b$ of $D b = \mathbf{1}$ on a finite metric
space of $1$-negative type with $|X| \ge 2$, $M(X) < \infty$ if and only if
$0 < \langle b, \mathbf{1}\rangle$. -/
theorem isFiniteMConstant_iff_dotProduct_one_pos_of_mulVec_eq_one {X : Type*} [MetricSpace X]
    [Fintype X] [MeasurableSpace X] [BorelSpace X] (hcard : 2 ≤ Fintype.card X)
    (hX : IsPNegativeType X 1) {b : X → ℝ}
    (hb : MagnitudeHomology.distanceMatrix X *ᵥ b = 1) :
    IsFiniteMConstant X ↔ 0 < b ⬝ᵥ 1 := by
  have hNE : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun hfin ↦ lt_of_le_of_ne (nonneg_dotProduct_one_of_distanceMatrix_mulVec_eq_one
    hcard hX hb) fun hzero ↦ ?_,
    fun hpos ↦ isFiniteMConstant_iff.mpr ⟨(b ⬝ᵥ 1)⁻¹, fun _ ⟨μ, hμ, hy⟩ ↦
      hy ▸ wolf_energy_le_inv hX hb hpos hμ⟩⟩
  have hlt := (isFiniteMConstant_iff_mConstant_lt_top X).mp hfin
  rw [mConstant_eq_top_of_distanceMatrix_mulVec_eq_one hcard hb hzero.symm] at hlt
  exact (lt_irrefl (⊤ : EReal)) hlt

/-- Explicit maximal measure $\mu_* = \langle b, \mathbf{1}\rangle^{-1} b$ when $D b = \mathbf{1}$
and $\langle b, \mathbf{1}\rangle > 0$. -/
theorem isMaximalMeasure_of_distanceMatrix_mulVec_eq_one {X : Type*} [MetricSpace X] [Fintype X]
    [MeasurableSpace X] [BorelSpace X] (hcard : 2 ≤ Fintype.card X) (hX : IsPNegativeType X 1)
    {b : X → ℝ} (hb : MagnitudeHomology.distanceMatrix X *ᵥ b = 1) (hbpos : 0 < b ⬝ᵥ 1) :
    IsMaximalMeasure X (discreteSignedMeasure ((b ⬝ᵥ 1)⁻¹ • b)) := by
  have hNE : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hfin : IsFiniteMConstant X :=
    (isFiniteMConstant_iff_dotProduct_one_pos_of_mulVec_eq_one hcard hX hb).mpr hbpos
  let vstar : X → ℝ := (b ⬝ᵥ 1)⁻¹ • b
  have hmem : discreteSignedMeasure vstar ∈ totalMassOneSet X :=
    (discreteSignedMeasure_mem_totalMassOneSet_iff vstar).mpr (by
      have : vstar ⬝ᵥ 1 = 1 := by simp [vstar, smul_dotProduct, inv_mul_cancel₀ hbpos.ne']
      simpa [dotProduct] using this)
  have henergy : energyIntegral (discreteSignedMeasure vstar) = (b ⬝ᵥ 1)⁻¹ := by
    rw [energyIntegral_eq_dotProduct_mulVec, discreteSignedMeasure.symm_apply_apply]
    simp only [vstar, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hb]
    rw [dotProduct_comm]; field_simp [hbpos.ne']
  refine (isMaximalMeasure_iff_eq_finiteMConstant hfin).mpr
    ⟨hmem, le_antisymm (hfin.energyIntegral_le_finiteMConstant hmem) ?_⟩
  rw [henergy]
  exact csSup_le ⟨_, _, hmem, rfl⟩ fun _ ⟨μ, hμ, hy⟩ ↦ hy ▸ wolf_energy_le_inv hX hb hbpos hμ

/-- Explicit formula $\mathrm{finiteMConstant}\, X = \langle b, \mathbf{1}\rangle^{-1}$ when
$D b = \mathbf{1}$ and $\langle b, \mathbf{1}\rangle > 0$. -/
theorem finiteMConstant_eq_inv_of_distanceMatrix_mulVec_eq_one {X : Type*} [MetricSpace X]
    [Fintype X] [MeasurableSpace X] [BorelSpace X] (hcard : 2 ≤ Fintype.card X)
    (hX : IsPNegativeType X 1) {b : X → ℝ}
    (hb : MagnitudeHomology.distanceMatrix X *ᵥ b = 1) (hbpos : 0 < b ⬝ᵥ 1) :
    finiteMConstant X = (b ⬝ᵥ 1)⁻¹ := by
  have hmax := isMaximalMeasure_of_distanceMatrix_mulVec_eq_one hcard hX hb hbpos
  rw [← hmax.energyIntegral_eq_finiteMConstant, energyIntegral_eq_dotProduct_mulVec,
    discreteSignedMeasure.symm_apply_apply]
  simp only [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hb]
  rw [dotProduct_comm]; field_simp [hbpos.ne']

private lemma eq_zero_of_forall_two_mul_add_sq_mul_nonpos (a b : ℝ)
    (h : ∀ t : ℝ, 2 * t * a + t ^ 2 * b ≤ 0) : a = 0 := by
  have hden : 0 < |b| + 1 := by positivity
  have ht := h (a / (|b| + 1))
  have hrew : 2 * (a / (|b| + 1)) * a + (a / (|b| + 1)) ^ 2 * b =
      (a ^ 2 / (|b| + 1) ^ 2) * (2 * |b| + 2 + b) := by field_simp [hden.ne']
  rw [hrew] at ht
  have hpos : 2 ≤ 2 * |b| + 2 + b := by linarith [neg_abs_le b, abs_nonneg b]
  have ha2 : a ^ 2 / (|b| + 1) ^ 2 = 0 := by
    nlinarith [div_nonneg (sq_nonneg a) (sq_nonneg (|b| + 1))]
  exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp ha2).resolve_right (pow_ne_zero 2 hden.ne'))

private lemma mulVec_eq_const_of_dotProduct_orthogonal {X : Type*} [Fintype X] [Nonempty X]
    {v : X → ℝ} (h : ∀ ξ : X → ℝ, ξ ⬝ᵥ 1 = 0 → v ⬝ᵥ ξ = 0) :
    ∃ C : ℝ, v = C • 1 := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨v x₀, funext fun x ↦ ?_⟩
  let ξ : X → ℝ := fun y ↦ (if y = x then 1 else 0) - (if y = x₀ then 1 else 0)
  have hdot := h ξ (by simp [ξ, dotProduct, Finset.sum_sub_distrib])
  simp only [ξ, dotProduct, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdot
  simpa [sub_eq_zero] using hdot

section MaxMeasures

variable {X : Type*} [MetricSpace X] [Finite X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]

/-- On a nonempty finite metric space of $1$-negative type with finite $M$-constant, a maximal
signed measure exists. -/
theorem IsFiniteMConstant.exists_isMaximalMeasure (hX : IsPNegativeType X 1)
    (hfin : IsFiniteMConstant X) :
    ∃ μ : SignedMeasure X, IsMaximalMeasure X μ := by
  have hft : Fintype X := Fintype.ofFinite X
  rcases Nat.lt_or_ge (Fintype.card X) 2 with hlt | hcard
  · have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨VectorMeasure.dirac x₀ 1, dirac_mem_totalMassOneSet x₀, ?_⟩
    rw [energyIntegral_dirac, (subsingleton_mConstant (X := X)).2.2, EReal.coe_zero]
  · obtain ⟨b, hb⟩ := exists_distanceMatrix_mulVec_eq_one hcard hX
    have hbpos := (isFiniteMConstant_iff_dotProduct_one_pos_of_mulVec_eq_one hcard hX hb).mp hfin
    exact ⟨_, isMaximalMeasure_of_distanceMatrix_mulVec_eq_one hcard hX hb hbpos⟩

/-- Every maximal signed measure on a nonempty finite metric space has constant potential equal to
`Metric.finiteMConstant X` (with finiteness of $M(X)$ following automatically from
`Metric.IsMaximalMeasure.isFiniteMConstant`). -/
theorem IsMaximalMeasure.potential_eq_finiteMConstant {μ : SignedMeasure X}
    (hμ : IsMaximalMeasure X μ) (x : X) :
    potential μ x = finiteMConstant X := by
  have hft : Fintype X := Fintype.ofFinite X
  have hfin : IsFiniteMConstant X := hμ.isFiniteMConstant
  let v : X → ℝ := discreteSignedMeasure.symm μ
  have hv_one : v ⬝ᵥ 1 = 1 := dotProduct_one_symm_of_mem (isMaximalMeasure_iff.mp hμ).1
  have hv_energy : v ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ v) = finiteMConstant X := by
    rw [← energyIntegral_eq_dotProduct_mulVec μ, hμ.energyIntegral_eq_finiteMConstant]
  have hvar (ξ : X → ℝ) (hξ : ξ ⬝ᵥ 1 = 0) :
      (MagnitudeHomology.distanceMatrix X *ᵥ v) ⬝ᵥ ξ = 0 := by
    refine eq_zero_of_forall_two_mul_add_sq_mul_nonpos _
      (ξ ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ ξ)) fun t ↦ ?_
    let w : X → ℝ := v + t • ξ
    have hmem : discreteSignedMeasure w ∈ totalMassOneSet X :=
      (discreteSignedMeasure_mem_totalMassOneSet_iff w).mpr (by
        have : w ⬝ᵥ 1 = 1 := by simp [w, add_dotProduct, smul_dotProduct, hv_one, hξ]
        simpa [dotProduct] using this)
    have hle := hfin.energyIntegral_le_finiteMConstant hmem
    rw [energyIntegral_eq_dotProduct_mulVec, discreteSignedMeasure.symm_apply_apply] at hle
    have hcomm : v ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ ξ) =
        ξ ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ v) := dotProduct_mulVec_comm v ξ
    simp only [w, add_dotProduct, smul_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hcomm, hv_energy] at hle
    ring_nf at hle
    rw [dotProduct_comm ξ (MagnitudeHomology.distanceMatrix X *ᵥ v)] at hle
    linarith
  obtain ⟨C, hC⟩ := mulVec_eq_const_of_dotProduct_orthogonal hvar
  have hC_eq : C = finiteMConstant X := by
    rwa [hC, dotProduct_smul, smul_eq_mul, hv_one, mul_one] at hv_energy
  rw [potential_eq_mulVec μ x, hC, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hC_eq]

/-- **Nickolas--Wolf converse**: if a signed measure $\mu \in F_1(X)$ on a nonempty finite metric
space of $1$-negative type has constant potential $d_\mu \equiv C$, then $\mu$ is maximal,
`Metric.IsFiniteMConstant X` holds, and `Metric.finiteMConstant X = C`. -/
theorem isMaximalMeasure_of_potential_eq_const (hX : IsPNegativeType X 1)
    {μ : SignedMeasure X} (hμ : μ ∈ totalMassOneSet X) {C : ℝ}
    (hpot : ∀ x : X, potential μ x = C) :
    IsMaximalMeasure X μ ∧ IsFiniteMConstant X ∧ finiteMConstant X = C := by
  have hft : Fintype X := Fintype.ofFinite X
  let v : X → ℝ := discreteSignedMeasure.symm μ
  have hv_one : v ⬝ᵥ 1 = 1 := dotProduct_one_symm_of_mem hμ
  have hDv : MagnitudeHomology.distanceMatrix X *ᵥ v = C • 1 := by
    ext x; rw [← potential_eq_mulVec μ x, hpot x]; simp
  have hμ_energy : energyIntegral μ = C := by
    rw [energyIntegral_eq_dotProduct_mulVec μ, hDv, dotProduct_smul, smul_eq_mul, hv_one, mul_one]
  have hle_all : ∀ ν ∈ totalMassOneSet X, energyIntegral ν ≤ C := by
    intro ν hν
    let w : X → ℝ := discreteSignedMeasure.symm ν
    have hw_one : w ⬝ᵥ 1 = 1 := dotProduct_one_symm_of_mem hν
    have hnonpos := (isPNegativeType_one_iff_dotProduct_mulVec_nonpos.mp hX) (w - v)
      (by simp [sub_dotProduct, hw_one, hv_one])
    have hcomm : w ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ v) = C := by
      rw [hDv, dotProduct_smul, smul_eq_mul, hw_one, mul_one]
    have hcomm2 : v ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ w) = C := by
      rw [dotProduct_mulVec_comm, hcomm]
    have hv_energy : v ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ v) = C := by
      rw [← energyIntegral_eq_dotProduct_mulVec μ, hμ_energy]
    simp only [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, hcomm, hcomm2,
      hv_energy] at hnonpos
    rw [energyIntegral_eq_dotProduct_mulVec ν]; linarith
  have hfin : IsFiniteMConstant X :=
    isFiniteMConstant_iff.mpr ⟨C, fun _ ⟨ν, hν, hy⟩ ↦ hy ▸ hle_all ν hν⟩
  have hfinite : finiteMConstant X = C :=
    le_antisymm (csSup_le ⟨energyIntegral μ, μ, hμ, rfl⟩ fun _ ⟨ν, hν, hy⟩ ↦ hy ▸ hle_all ν hν)
      (by rw [← hμ_energy]; exact hfin.energyIntegral_le_finiteMConstant hμ)
  exact ⟨(isMaximalMeasure_iff_eq_finiteMConstant hfin).mpr ⟨hμ, by rw [hμ_energy, hfinite]⟩,
    hfin, hfinite⟩

end MaxMeasures

section StrictCriterion

/-- **Wolf's criterion for strict $1$-negative type** (nonzero form): a finite metric space $X$
of $1$-negative type with $|X| \ge 2$ has strict $1$-negative type if and only if
$D = \mathrm{distanceMatrix}\, X$ is a unit and
$\langle D^{-1}\mathbf{1}, \mathbf{1}\rangle \ne 0$. -/
theorem isStrictPNegativeType_one_iff_isUnit_and_dotProduct_ne_zero {X : Type*} [MetricSpace X]
    [Fintype X] [DecidableEq X] (hcard : 2 ≤ Fintype.card X)
    (hX : IsPNegativeType X 1) :
    IsStrictPNegativeType X 1 ↔
      IsUnit (MagnitudeHomology.distanceMatrix X) ∧
        ((MagnitudeHomology.distanceMatrix X)⁻¹ *ᵥ 1) ⬝ᵥ 1 ≠ 0 := by
  let D := MagnitudeHomology.distanceMatrix X
  refine ⟨fun hstrict ↦ ?_, fun ⟨hunit, hne⟩ ↦ ?_⟩
  · have hunit : IsUnit D := Matrix.mulVec_injective_iff_isUnit.mp fun u₁ u₂ hu ↦ by
      have hsub : D *ᵥ (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub, hu, sub_self]
      have hu_one := dotProduct_one_eq_zero_of_distanceMatrix_mulVec_eq_zero hcard hX hsub
      exact sub_eq_zero.mp ((isStrictPNegativeType_one_iff_dotProduct_mulVec.mp hstrict).2 _
        hu_one (by simp [D, hsub]))
    have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hunit
    let b : X → ℝ := D⁻¹ *ᵥ 1
    have hb : D *ᵥ b = 1 := by
      dsimp only [b]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hne : b ⬝ᵥ 1 ≠ 0 := fun hz ↦ by
      have hb0 := (isStrictPNegativeType_one_iff_dotProduct_mulVec.mp hstrict).2 b hz
        (by rw [hb, hz])
      rw [hb0, Matrix.mulVec_zero] at hb
      obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
      have := congrFun hb x₀; simp at this
    exact ⟨hunit, hne⟩
  · have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hunit
    have hNE : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    refine isStrictPNegativeType_one_iff_dotProduct_mulVec.mpr ⟨hX, fun ξ hξ hquad ↦ ?_⟩
    have horth (η : X → ℝ) (hη : η ⬝ᵥ 1 = 0) : (D *ᵥ ξ) ⬝ᵥ η = 0 := by
      refine eq_zero_of_forall_two_mul_add_sq_mul_nonpos _ (η ⬝ᵥ (D *ᵥ η)) fun t ↦ ?_
      have hnonpos := (isPNegativeType_one_iff_dotProduct_mulVec_nonpos.mp hX) (ξ + t • η)
        (by simp [add_dotProduct, smul_dotProduct, hξ, hη])
      have hexp : (ξ + t • η) ⬝ᵥ (D *ᵥ (ξ + t • η)) =
          2 * t * ((D *ᵥ ξ) ⬝ᵥ η) + t ^ 2 * (η ⬝ᵥ (D *ᵥ η)) := by
        have hc1 : η ⬝ᵥ (D *ᵥ ξ) = (D *ᵥ ξ) ⬝ᵥ η := dotProduct_comm _ _
        have hc2 : ξ ⬝ᵥ (D *ᵥ η) = (D *ᵥ ξ) ⬝ᵥ η := by rw [dotProduct_mulVec_comm, dotProduct_comm]
        rw [add_dotProduct, smul_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
          dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, hquad, hc1, hc2]
        ring
      linarith
    obtain ⟨c, hc⟩ := mulVec_eq_const_of_dotProduct_orthogonal horth
    have hξ_eq : ξ = c • (D⁻¹ *ᵥ 1) := by
      calc
        ξ = (D⁻¹ * D) *ᵥ ξ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        _ = D⁻¹ *ᵥ (c • 1) := by rw [← Matrix.mulVec_mulVec, hc]
        _ = c • (D⁻¹ *ᵥ 1) := Matrix.mulVec_smul D⁻¹ c 1
    have hc0 : c * ((D⁻¹ *ᵥ 1) ⬝ᵥ 1) = 0 := by simpa [hξ_eq, smul_dotProduct] using hξ
    rcases mul_eq_zero.mp hc0 with rfl | hbad
    · simp [hξ_eq]
    · exact False.elim (hne hbad)

private lemma distanceMatrix_mulVec_inv_one {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] (hunit : IsUnit (MagnitudeHomology.distanceMatrix X)) :
    MagnitudeHomology.distanceMatrix X *ᵥ ((MagnitudeHomology.distanceMatrix X)⁻¹ *ᵥ 1) = 1 := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- **Wolf's criterion for strict $1$-negative type** (positivity form): under $1$-negative type
and $|X| \ge 2$, strict $1$-negative type holds if and only if $D$ is a unit and
$0 < \langle D^{-1}\mathbf{1}, \mathbf{1}\rangle$. -/
theorem isStrictPNegativeType_one_iff_isUnit_and_dotProduct_pos {X : Type*} [MetricSpace X]
    [Fintype X] [DecidableEq X] (hcard : 2 ≤ Fintype.card X)
    (hX : IsPNegativeType X 1) :
    IsStrictPNegativeType X 1 ↔
      IsUnit (MagnitudeHomology.distanceMatrix X) ∧
        0 < ((MagnitudeHomology.distanceMatrix X)⁻¹ *ᵥ 1) ⬝ᵥ 1 := by
  rw [isStrictPNegativeType_one_iff_isUnit_and_dotProduct_ne_zero hcard hX]
  exact and_congr_right fun hunit ↦ ⟨fun hne ↦ lt_of_le_of_ne
    (nonneg_dotProduct_one_of_distanceMatrix_mulVec_eq_one hcard hX
      (distanceMatrix_mulVec_inv_one hunit)) hne.symm, fun hpos ↦ hpos.ne'⟩

/-- On a finite metric space of strict $1$-negative type with $|X| \ge 2$, the distance matrix is
invertible. -/
theorem IsStrictPNegativeType.isUnit_distanceMatrix {X : Type*} [MetricSpace X] [Fintype X]
    [DecidableEq X] (hcard : 2 ≤ Fintype.card X) (hstrict : IsStrictPNegativeType X 1) :
    IsUnit (MagnitudeHomology.distanceMatrix X) :=
  ((isStrictPNegativeType_one_iff_isUnit_and_dotProduct_ne_zero hcard
    hstrict.isPNegativeType).mp hstrict).1

/-- Every finite metric space of strict $1$-negative type has finite $M$-constant. -/
theorem IsStrictPNegativeType.isFiniteMConstant {X : Type*} [MetricSpace X] [Finite X]
    [MeasurableSpace X] [BorelSpace X] (hstrict : IsStrictPNegativeType X 1) :
    IsFiniteMConstant X := by
  classical
  have hft : Fintype X := Fintype.ofFinite X
  rcases Nat.lt_or_ge (Fintype.card X) 2 with hlt | hcard
  · rcases isEmpty_or_nonempty X with _ | _
    · exact isFiniteMConstant_of_isEmpty X
    · have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact (subsingleton_mConstant (X := X)).1
  · obtain ⟨hunit, hpos⟩ :=
      (isStrictPNegativeType_one_iff_isUnit_and_dotProduct_pos hcard hstrict.isPNegativeType).mp
        hstrict
    exact (isFiniteMConstant_iff_dotProduct_one_pos_of_mulVec_eq_one hcard hstrict.isPNegativeType
      (distanceMatrix_mulVec_inv_one hunit)).mpr hpos

/-- Explicit formula
$\mathrm{finiteMConstant}\, X = \langle D^{-1}\mathbf{1}, \mathbf{1}\rangle^{-1}$
for a finite metric space of strict $1$-negative type with $|X| \ge 2$. -/
theorem IsStrictPNegativeType.finiteMConstant_eq_inv {X : Type*} [MetricSpace X] [Fintype X]
    [DecidableEq X] [MeasurableSpace X] [BorelSpace X] (hcard : 2 ≤ Fintype.card X)
    (hstrict : IsStrictPNegativeType X 1) :
    finiteMConstant X = (((MagnitudeHomology.distanceMatrix X)⁻¹ *ᵥ 1) ⬝ᵥ 1)⁻¹ := by
  obtain ⟨hunit, hpos⟩ :=
    (isStrictPNegativeType_one_iff_isUnit_and_dotProduct_pos hcard hstrict.isPNegativeType).mp
      hstrict
  exact finiteMConstant_eq_inv_of_distanceMatrix_mulVec_eq_one hcard hstrict.isPNegativeType
    (distanceMatrix_mulVec_inv_one hunit) hpos

end StrictCriterion

end WolfAndMaximal

/-! ### Sharpness Witness (under standard Lean axioms): $K_{2,3} \subseteq (\mathrm{Fin}\, 3 \to
  \mathbb{R},
\|\cdot\|_\infty)$ -/

section K23Witness

/-- Five-point realization of the complete bipartite graph $K_{2,3}$ with its graph metric inside
$(\mathrm{Fin}\, 3 \to \mathbb{R}, \|\cdot\|_\infty)$, with $2$-part `{![0, 0, 0], ![2, 0, 0]}` and
$3$-part `{![1, 1, 1], ![1, 1, -1], ![1, -1, 1]}`. -/
def k23Set : Set (Fin 3 → ℝ) :=
  {![0, 0, 0], ![2, 0, 0], ![1, 1, 1], ![1, 1, -1], ![1, -1, 1]}

/-- Definitional unfolding of `Metric.k23Set`. -/
theorem k23Set_def :
    k23Set = {![0, 0, 0], ![2, 0, 0], ![1, 1, 1], ![1, 1, -1], ![1, -1, 1]} := by rfl

/-- Membership characterization for `Metric.k23Set`. -/
@[simp, grind =]
theorem mem_k23Set (p : Fin 3 → ℝ) :
    p ∈ k23Set ↔
      p = ![0, 0, 0] ∨ p = ![2, 0, 0] ∨ p = ![1, 1, 1] ∨ p = ![1, 1, -1] ∨ p = ![1, -1, 1] := by
  rfl

/-- Finiteness of `Metric.k23Set`. -/
instance : Finite k23Set :=
  (Set.finite_singleton _).insert _ |>.insert _ |>.insert _ |>.insert _

/-- `Fintype` instance on `Metric.k23Set`. -/
noncomputable instance : Fintype k23Set := Fintype.ofFinite k23Set

private lemma pi_fin3_dist_eq (x y : Fin 3 → ℝ) :
    dist x y = max |x 0 - y 0| (max |x 1 - y 1| |x 2 - y 2|) := by
  refine le_antisymm ((dist_pi_le_iff (by positivity)).mpr fun i ↦ ?_)
    (max_le (dist_le_pi_dist x y 0) (max_le (dist_le_pi_dist x y 1) (dist_le_pi_dist x y 2)))
  fin_cases i <;> [exact le_max_left _ _; exact (le_max_left _ _).trans (le_max_right _ _);
    exact (le_max_right _ _).trans (le_max_right _ _)]

private def k23Pts : Fin 5 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![2, 0, 0], ![1, 1, 1], ![1, 1, -1], ![1, -1, 1]]

private def k23Vec (i : Fin 5) : k23Set :=
  ⟨k23Pts i, by fin_cases i <;> simp [k23Pts]⟩

private noncomputable def k23Equiv : Fin 5 ≃ k23Set :=
  Equiv.ofBijective k23Vec
    ⟨fun i j hij ↦ by
      have hc := congrArg (fun p : k23Set ↦ (p.1 0, p.1 1, p.1 2)) hij
      fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [k23Vec, k23Pts] at hc; norm_num at hc),
     fun ⟨p, hp⟩ ↦ by
      rcases (mem_k23Set p).mp hp with rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]⟩

private lemma k23_sum_eq (f : k23Set → ℝ) :
    ∑ p : k23Set, f p =
      f (k23Vec 0) + f (k23Vec 1) + f (k23Vec 2) + f (k23Vec 3) + f (k23Vec 4) := by
  rw [← k23Equiv.sum_comp f, Fin.sum_univ_five]; rfl

private lemma k23_dist_table (i j : Fin 5) :
    dist (k23Vec i) (k23Vec j) =
      ![![0, 2, 1, 1, 1], ![2, 0, 1, 1, 1], ![1, 1, 0, 2, 2],
        ![1, 1, 2, 0, 2], ![1, 1, 2, 2, 0]] i j := by
  fin_cases i <;> fin_cases j <;> rw [Subtype.dist_eq, pi_fin3_dist_eq] <;>
    norm_num [k23Vec, k23Pts]

/-- The distance matrix of `Metric.k23Set` is invertible (`IsUnit`), demonstrating that
invertibility alone does not force $1$-negative type. -/
theorem isUnit_distanceMatrix_k23Set [DecidableEq k23Set] :
    IsUnit (MagnitudeHomology.distanceMatrix k23Set) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun u₁ u₂ hu ↦ ?_
  have hsub : MagnitudeHomology.distanceMatrix k23Set *ᵥ (u₁ - u₂) = 0 := by
    rw [Matrix.mulVec_sub, hu, sub_self]
  let u : k23Set → ℝ := u₁ - u₂
  have hrow (i : Fin 5) : ∑ q : k23Set, dist (k23Vec i) q * u q = 0 := by
    simpa [Matrix.mulVec, dotProduct, MagnitudeHomology.distanceMatrix_apply, u] using
      congrFun hsub (k23Vec i)
  have r0 := hrow 0; have r1 := hrow 1; have r2 := hrow 2; have r3 := hrow 3; have r4 := hrow 4
  simp only [k23_sum_eq, k23_dist_table] at r0 r1 r2 r3 r4
  norm_num at r0 r1 r2 r3 r4
  have h0 : u (k23Vec 0) = 0 := by linarith
  have h1 : u (k23Vec 1) = 0 := by linarith
  have h2 : u (k23Vec 2) = 0 := by linarith
  have h3 : u (k23Vec 3) = 0 := by linarith
  have h4 : u (k23Vec 4) = 0 := by linarith
  ext p
  obtain ⟨i, rfl⟩ := k23Equiv.surjective p
  exact sub_eq_zero.mp (by fin_cases i <;> [exact h0; exact h1; exact h2; exact h3; exact h4])

/-- On `Metric.k23Set`, the inverse-distance row sum satisfies
$\mathbf{1} \cdot (D^{-1} \mathbf{1}) = (D^{-1} \mathbf{1}) \cdot \mathbf{1} = 1 > 0$. -/
theorem dotProduct_inv_distanceMatrix_k23Set [DecidableEq k23Set] :
    (1 : k23Set → ℝ) ⬝ᵥ ((MagnitudeHomology.distanceMatrix k23Set)⁻¹ *ᵥ 1) = 1 ∧
      ((MagnitudeHomology.distanceMatrix k23Set)⁻¹ *ᵥ 1) ⬝ᵥ 1 = 1 := by
  let b : k23Set → ℝ := fun p ↦ ![1 / 2, 1 / 2, 0, 0, 0] (k23Equiv.symm p)
  have hb_eval (i : Fin 5) : b (k23Vec i) = ![1 / 2, 1 / 2, 0, 0, 0] i := by
    simp [b, show k23Vec i = k23Equiv i from rfl]
  have hb_sol : MagnitudeHomology.distanceMatrix k23Set *ᵥ b = 1 := by
    ext p; obtain ⟨i, rfl⟩ := k23Equiv.surjective p
    change (MagnitudeHomology.distanceMatrix k23Set *ᵥ b) (k23Vec i) = 1
    simp only [Matrix.mulVec, dotProduct, MagnitudeHomology.distanceMatrix_apply, k23_sum_eq,
      k23_dist_table, hb_eval]
    fin_cases i <;> norm_num
  have hdet : IsUnit (MagnitudeHomology.distanceMatrix k23Set).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp isUnit_distanceMatrix_k23Set
  have hinv : (MagnitudeHomology.distanceMatrix k23Set)⁻¹ *ᵥ 1 = b := by
    rw [← hb_sol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hdot : b ⬝ᵥ 1 = 1 := by
    simp only [dotProduct, k23_sum_eq, hb_eval, Pi.one_apply, mul_one]; norm_num
  exact hinv ▸ ⟨by rw [dotProduct_comm, hdot], hdot⟩

/-- Despite having invertible distance matrix with $\langle D^{-1}\mathbf{1}, \mathbf{1}\rangle
= 1 > 0$, `Metric.k23Set` does **not** have $1$-negative type (witnessed by weights
$(1/2, 1/2, -1/3, -1/3, -1/3)$, giving quadratic form $1/3 > 0$). -/
theorem not_isPNegativeType_k23Set_one : ¬ IsPNegativeType k23Set 1 := by
  intro h
  let ξ : k23Set → ℝ := fun p ↦ ![1 / 2, 1 / 2, -1 / 3, -1 / 3, -1 / 3] (k23Equiv.symm p)
  have hξ_eval (i : Fin 5) : ξ (k23Vec i) = ![1 / 2, 1 / 2, -1 / 3, -1 / 3, -1 / 3] i := by
    simp [ξ, show k23Vec i = k23Equiv i from rfl]
  have hξ : ξ ⬝ᵥ 1 = 0 := by
    simp only [dotProduct, k23_sum_eq, hξ_eval, Pi.one_apply, mul_one]; norm_num
  have hnonpos := (isPNegativeType_one_iff_dotProduct_mulVec_nonpos.mp h) ξ hξ
  have hquad : ξ ⬝ᵥ (MagnitudeHomology.distanceMatrix k23Set *ᵥ ξ) = 1 / 3 := by
    simp only [dotProduct, Matrix.mulVec, MagnitudeHomology.distanceMatrix_apply, k23_sum_eq,
      k23_dist_table, hξ_eval]; norm_num
  linarith

end K23Witness

end Metric
