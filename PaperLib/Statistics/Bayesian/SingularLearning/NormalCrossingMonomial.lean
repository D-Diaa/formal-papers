module

public import PaperLib.Statistics.Bayesian.SingularLearning.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Normal-Crossing Monomial RLCTs and Watanabe Order Dominance

This module establishes the general `d`-dimensional weighted normal-crossing monomial formula for
Watanabe's local learning coefficient (real log canonical threshold, RLCT) and multiplicity, along
with the Watanabe lexicographic order and finite-sum / finite-union asymptotic dominance principles
used to aggregate local normal-crossing charts across compact covers:

1. **Monomial RLCT and multiplicity (`monomialRatio`, `monomialRLCT`, `monomialMultiplicity`)**:
   for a finite index type `ι` and exponent vectors `a, b : ι → ℕ`, the canonical exponent ratio
   `monomialRatio a b i = (b i + 1) / a i`, its minimum `monomialRLCT a b` over `{i | a i ≠ 0}`
   (and `0` if `a = 0`), and the attaining multiplicity `monomialMultiplicity a b`, together with
   invariance under coordinate relabelings `e : κ ≃ ι`.
2. **General `d`-dimensional normal-crossing monomial theorem
   (`hasWeightedLocalRLCTAt_abs_monomial`)**: for any `[Fintype ι]` and `a, b : ι → ℕ` with
   `∃ i, a i ≠ 0`, the monomial `u ↦ ∏ i, |u i| ^ a i` with weight `u ↦ ∏ i, |u i| ^ b i` has
   weighted local RLCT `(monomialRLCT a b, monomialMultiplicity a b)` at `0`. The proof reduces
   the `L∞`-ball integral by orthant symmetry and coordinatewise logarithmic substitution
   `u_i = r * exp(-s_i / a_i)` to a product of exponential tails, evaluates the attaining block
   exactly via the Erlang tail identity, and integrates the strictly slower coordinates.
3. **Normal-crossing unit corollaries (`hasLocalRLCTAt_abs_monomial`,
   `hasWeightedLocalRLCTAt_normalCrossing`)**: unweighted monomials and general normal-crossing
   products with nonvanishing continuous units `|η u|` and `|η' u|` near `0`.
4. **Watanabe lexicographic order and finite-union dominance (`watanabeLT`, `watanabeLE`,
   `watanabe_sum_bounds`, `weightedSublevelVolume_biUnion_bounds`,
   `hasWeightedLocalRLCTAt_of_finiteUnion_sublevelVolume`)**: strict and weak linear-order
   properties of `(lam₁, m₁) ≺ (lam₂, m₂) ↔ lam₁ < lam₂ ∨ (lam₁ = lam₂ ∧ m₂ < m₁)`, finite-sum
   asymptotic dominance, and local RLCT extraction from finite (almost-everywhere) covers.
5. **Non-vacuity and sharpness witnesses**: concrete verified calculations on `Fin 3 → ℝ` with
   mixed exponents `a = ![1, 2, 2], b = ![0, 0, 0]` giving `(1 / 2, 2)` and on `Fin 2 → ℝ` with
   nontrivial Jacobian weight `a = ![2, 1], b = ![2, 0]` giving `(1, 1)`, paired with negative
   uniqueness witnesses.

## Main declarations

- `PaperLib.ProbabilityTheory.monomialRatio`, `PaperLib.ProbabilityTheory.monomialRLCT`,
  `PaperLib.ProbabilityTheory.monomialMultiplicity`.
- `PaperLib.ProbabilityTheory.hasWeightedLocalRLCTAt_abs_monomial`,
  `PaperLib.ProbabilityTheory.hasLocalRLCTAt_abs_monomial`,
  `PaperLib.ProbabilityTheory.hasWeightedLocalRLCTAt_normalCrossing`.
- `PaperLib.ProbabilityTheory.watanabeLT`, `PaperLib.ProbabilityTheory.watanabeLE`,
  `PaperLib.ProbabilityTheory.exists_watanabeLE_min`,
  `PaperLib.ProbabilityTheory.eventually_rpow_neg_log_pow_le_of_watanabeLE`,
  `PaperLib.ProbabilityTheory.watanabe_sum_bounds`,
  `PaperLib.ProbabilityTheory.weightedSublevelVolume_congr_ae`,
  `PaperLib.ProbabilityTheory.weightedSublevelVolume_biUnion_bounds`,
  `PaperLib.ProbabilityTheory.hasWeightedLocalRLCTAt_of_finiteUnion_sublevelVolume`.
- `PaperLib.ProbabilityTheory.exists_hasWeightedLocalRLCTAt_abs_monomial_fin3`,
  `PaperLib.ProbabilityTheory.exists_hasWeightedLocalRLCTAt_abs_monomial_weighted_fin2`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Monomial RLCT and multiplicity -/

section MonomialCombinatorics

/-- Coordinate exponent ratio `((b i : ℝ) + 1) / (a i : ℝ)` associated to a normal-crossing
monomial `∏ i, |u i| ^ a i` with Jacobian weight `∏ i, |u i| ^ b i`. -/
noncomputable def monomialRatio {ι : Type*} (a b : ι → ℕ) (i : ι) : ℝ :=
  ((b i : ℝ) + 1) / (a i : ℝ)

/-- Definitional unfolding of `monomialRatio`. -/
lemma monomialRatio_def {ι : Type*} (a b : ι → ℕ) (i : ι) :
    monomialRatio a b i = ((b i : ℝ) + 1) / (a i : ℝ) := by rfl

/-- `monomialRatio` is always nonnegative. -/
theorem monomialRatio_nonneg {ι : Type*} (a b : ι → ℕ) (i : ι) :
    0 ≤ monomialRatio a b i := by
  rw [monomialRatio_def]; positivity

/-- `monomialRatio a b i` is strictly positive whenever `a i ≠ 0`. -/
theorem monomialRatio_pos {ι : Type*} {a b : ι → ℕ} {i : ι} (hi : a i ≠ 0) :
    0 < monomialRatio a b i := by
  rw [monomialRatio_def]
  have ha : (0 : ℝ) < (a i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)
  positivity

/-- Coordinate relabeling equivariance of `monomialRatio`. -/
@[simp, grind =]
theorem monomialRatio_comp_equiv {ι κ : Type*} (a b : ι → ℕ) (e : κ ≃ ι) (j : κ) :
    monomialRatio (a ∘ e) (b ∘ e) j = monomialRatio a b (e j) := by rfl

/-- The real log canonical threshold of a normal-crossing monomial `∏ i, |u i| ^ a i` with weight
`∏ i, |u i| ^ b i`: the minimum of `((b i : ℝ) + 1) / (a i : ℝ)` over `{i : ι | a i ≠ 0}`, or `0`
if all `a i = 0`. -/
noncomputable def monomialRLCT {ι : Type*} [Fintype ι] (a b : ι → ℕ) : ℝ :=
  if h : (Finset.univ.filter fun i : ι ↦ a i ≠ 0).Nonempty then
    (Finset.univ.filter fun i : ι ↦ a i ≠ 0).inf' h (monomialRatio a b)
  else 0

/-- Definitional unfolding of `monomialRLCT`. -/
lemma monomialRLCT_def {ι : Type*} [Fintype ι] (a b : ι → ℕ) :
    monomialRLCT a b =
      if h : (Finset.univ.filter fun i : ι ↦ a i ≠ 0).Nonempty then
        (Finset.univ.filter fun i : ι ↦ a i ≠ 0).inf' h (monomialRatio a b)
      else 0 := by rfl

/-- If every exponent `a i` vanishes, then `monomialRLCT a b = 0`. -/
theorem monomialRLCT_eq_zero_of_forall_eq_zero {ι : Type*} [Fintype ι] {a b : ι → ℕ}
    (ha : ∀ i : ι, a i = 0) :
    monomialRLCT a b = 0 := by
  rw [monomialRLCT_def]
  exact dite_eq_right_iff.mpr fun ⟨i, hi⟩ ↦ absurd (ha i) (Finset.mem_filter.mp hi).2

/-- `monomialRLCT a b` is always nonnegative. -/
theorem monomialRLCT_nonneg {ι : Type*} [Fintype ι] (a b : ι → ℕ) :
    0 ≤ monomialRLCT a b := by
  rw [monomialRLCT_def]
  split_ifs with h
  · exact Finset.le_inf' h _ fun i _ ↦ monomialRatio_nonneg a b i
  · exact le_rfl

/-- `monomialRLCT a b` is bounded above by `monomialRatio a b i` for every `i` with `a i ≠ 0`. -/
theorem monomialRLCT_le {ι : Type*} [Fintype ι] {a b : ι → ℕ} {i : ι} (hi : a i ≠ 0) :
    monomialRLCT a b ≤ monomialRatio a b i := by
  have hmem : i ∈ Finset.univ.filter fun j : ι ↦ a j ≠ 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hne : (Finset.univ.filter fun j : ι ↦ a j ≠ 0).Nonempty := ⟨i, hmem⟩
  rw [monomialRLCT_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.inf'_le (monomialRatio a b) hmem

/-- Lower-bound criterion for `monomialRLCT a b` when at least one exponent `a i` is nonzero. -/
theorem le_monomialRLCT {ι : Type*} [Fintype ι] {a b : ι → ℕ} (ha : ∃ i : ι, a i ≠ 0)
    {c : ℝ} (hc : ∀ i : ι, a i ≠ 0 → c ≤ monomialRatio a b i) :
    c ≤ monomialRLCT a b := by
  rcases ha with ⟨i₀, hi₀⟩
  have hne : (Finset.univ.filter fun i : ι ↦ a i ≠ 0).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  rw [monomialRLCT_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_inf' hne _ fun i hi ↦ hc i (Finset.mem_filter.mp hi).2

/-- When `∃ i, a i ≠ 0`, `monomialRLCT a b` is attained at some index `i` with `a i ≠ 0`. -/
theorem exists_eq_monomialRLCT {ι : Type*} [Fintype ι] {a b : ι → ℕ} (ha : ∃ i : ι, a i ≠ 0) :
    ∃ i : ι, a i ≠ 0 ∧ monomialRatio a b i = monomialRLCT a b := by
  rcases ha with ⟨i₀, hi₀⟩
  have hne : (Finset.univ.filter fun i : ι ↦ a i ≠ 0).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hne (monomialRatio a b)
  refine ⟨i, (Finset.mem_filter.mp hi).2, ?_⟩
  rw [monomialRLCT_def, dite_eq_left_of_eq_true (eq_true hne), ← heq]

/-- `monomialRLCT a b` is strictly positive whenever `∃ i, a i ≠ 0`. -/
theorem monomialRLCT_pos {ι : Type*} [Fintype ι] {a b : ι → ℕ} (ha : ∃ i : ι, a i ≠ 0) :
    0 < monomialRLCT a b := by
  obtain ⟨i, hi, heq⟩ := exists_eq_monomialRLCT ha
  exact heq ▸ monomialRatio_pos hi

/-- Coordinate relabeling invariance of `monomialRLCT`. -/
theorem monomialRLCT_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℕ) (e : κ ≃ ι) :
    monomialRLCT (a ∘ e) (b ∘ e) = monomialRLCT a b := by
  by_cases ha : ∃ i : ι, a i ≠ 0
  · rcases ha with ⟨i₀, hi₀⟩
    have ha' : ∃ j : κ, (a ∘ e) j ≠ 0 := ⟨e.symm i₀, by simpa using hi₀⟩
    refine le_antisymm (le_monomialRLCT ⟨i₀, hi₀⟩ fun i hi ↦ ?_)
      (le_monomialRLCT ha' fun j hj ↦ monomialRLCT_le (a := a) (b := b) (i := e j) hj)
    simpa using monomialRLCT_le (a := a ∘ e) (b := b ∘ e) (i := e.symm i) (by simpa using hi)
  · push Not at ha
    rw [monomialRLCT_eq_zero_of_forall_eq_zero ha,
      monomialRLCT_eq_zero_of_forall_eq_zero (a := a ∘ e) (b := b ∘ e) fun j ↦ ha (e j)]

/-- The multiplicity of a normal-crossing monomial `∏ i, |u i| ^ a i` with weight
`∏ i, |u i| ^ b i`: the number of coordinates `i : ι` with `a i ≠ 0` attaining `monomialRLCT a b`.
-/
noncomputable def monomialMultiplicity {ι : Type*} [Fintype ι] (a b : ι → ℕ) : ℕ :=
  Nat.card {i : ι // a i ≠ 0 ∧ monomialRatio a b i = monomialRLCT a b}

/-- Definitional unfolding of `monomialMultiplicity`. -/
lemma monomialMultiplicity_def {ι : Type*} [Fintype ι] (a b : ι → ℕ) :
    monomialMultiplicity a b =
      Nat.card {i : ι // a i ≠ 0 ∧ monomialRatio a b i = monomialRLCT a b} := by rfl

/-- Characterization of `monomialMultiplicity` as a filtered `Finset` cardinality. -/
lemma monomialMultiplicity_eq_card_filter {ι : Type*} [Fintype ι] (a b : ι → ℕ)
    [DecidablePred fun i : ι ↦ a i ≠ 0 ∧ monomialRatio a b i = monomialRLCT a b] :
    monomialMultiplicity a b =
      (Finset.univ.filter fun i : ι ↦ a i ≠ 0 ∧ monomialRatio a b i = monomialRLCT a b).card := by
  rw [monomialMultiplicity_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `monomialMultiplicity a b` is strictly positive whenever `∃ i, a i ≠ 0`. -/
theorem monomialMultiplicity_pos {ι : Type*} [Fintype ι] {a b : ι → ℕ} (ha : ∃ i : ι, a i ≠ 0) :
    0 < monomialMultiplicity a b := by
  obtain ⟨i, hi, heq⟩ := exists_eq_monomialRLCT ha
  rw [monomialMultiplicity_def]
  have : Nonempty {j : ι // a j ≠ 0 ∧ monomialRatio a b j = monomialRLCT a b} := ⟨⟨i, hi, heq⟩⟩
  exact Nat.card_pos

/-- `monomialMultiplicity a b` never exceeds the ambient dimension `Fintype.card ι`. -/
theorem monomialMultiplicity_le_card {ι : Type*} [Fintype ι] (a b : ι → ℕ) :
    monomialMultiplicity a b ≤ Fintype.card ι := by
  classical
  rw [monomialMultiplicity_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Coordinate relabeling invariance of `monomialMultiplicity`. -/
theorem monomialMultiplicity_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℕ) (e : κ ≃ ι) :
    monomialMultiplicity (a ∘ e) (b ∘ e) = monomialMultiplicity a b := by
  rw [monomialMultiplicity_def, monomialMultiplicity_def]
  refine Nat.card_congr (Equiv.subtypeEquiv e fun j ↦ ?_)
  simp only [Function.comp_apply, monomialRatio_comp_equiv, monomialRLCT_comp_equiv]

end MonomialCombinatorics

/-! ### Exponential measure, Erlang tail, and normal-crossing monomial RLCT -/

section NormalCrossingMonomialProof

/-- Unnormalized exponential measure `exp(-α * s) ds` on `(0, ∞)`. -/
private noncomputable def unnormExpMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun s ↦ ENNReal.ofReal (Real.exp (-α * s))

private lemma lintegral_Ioi_exp_neg_mul {α : ℝ} (hα : 0 < α) (x : ℝ) :
    ∫⁻ s in Ioi x, ENNReal.ofReal (Real.exp (-α * s)) =
      ENNReal.ofReal (Real.exp (-α * x) / α) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) x)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_exp_mul_Ioi (neg_lt_zero.mpr hα) x]
  congr 1; ring

private lemma unnormExpMeasure_Ioi {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) :
    unnormExpMeasure α (Ioi x) = ENNReal.ofReal (Real.exp (-α * x) / α) := by
  rw [unnormExpMeasure, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hx,
    lintegral_Ioi_exp_neg_mul hα x]

private lemma unnormExpMeasure_univ {α : ℝ} (hα : 0 < α) :
    unnormExpMeasure α Set.univ = ENNReal.ofReal (1 / α) := by
  rw [unnormExpMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_Ioi_exp_neg_mul hα 0]
  simp

private lemma isFiniteMeasure_unnormExpMeasure {α : ℝ} (hα : 0 < α) :
    IsFiniteMeasure (unnormExpMeasure α) :=
  ⟨by rw [unnormExpMeasure_univ hα]; exact ENNReal.ofReal_lt_top⟩

private lemma lintegral_exp_unnormExpMeasure {α β : ℝ} (hαβ : α < β) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (α * s)) ∂unnormExpMeasure β =
      ENNReal.ofReal (1 / (β - α)) := by
  have hm₁ : Measurable fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-β * s)) := by fun_prop
  have hm₂ : Measurable fun s : ℝ ↦ ENNReal.ofReal (Real.exp (α * s)) := by fun_prop
  rw [unnormExpMeasure, lintegral_withDensity_eq_lintegral_mul _ hm₁ hm₂]
  have hmul : ∀ s : ℝ,
      ENNReal.ofReal (Real.exp (-β * s)) * ENNReal.ofReal (Real.exp (α * s)) =
        ENNReal.ofReal (Real.exp (-(β - α) * s)) := fun s ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  simp_rw [Pi.mul_apply, hmul]
  simpa using lintegral_Ioi_exp_neg_mul (sub_pos.mpr hαβ) 0

private lemma pi_unnormExpMeasure_univ {ι : Type*} [Fintype ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    Measure.pi (fun i ↦ unnormExpMeasure (α i)) Set.univ = ENNReal.ofReal (∏ i, 1 / α i) := by
  have : ∀ i, IsFiniteMeasure (unnormExpMeasure (α i)) := fun i ↦
    isFiniteMeasure_unnormExpMeasure (hα i)
  rw [Measure.pi_univ]
  simp_rw [unnormExpMeasure_univ (hα _)]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (one_div_pos.mpr (hα i)).le]

private lemma pi_unnormExpMeasure_ae_pos {ι : Type*} [Fintype ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    ∀ᵐ s ∂Measure.pi (fun i ↦ unnormExpMeasure (α i)), ∀ i : ι, 0 < s i := by
  have : ∀ i, IsFiniteMeasure (unnormExpMeasure (α i)) := fun i ↦
    isFiniteMeasure_unnormExpMeasure (hα i)
  set μ := Measure.pi (fun i ↦ unnormExpMeasure (α i))
  have hpos_eq : μ (Set.univ.pi fun _ : ι ↦ Ioi (0 : ℝ)) = μ Set.univ := by
    rw [Measure.pi_pi, pi_unnormExpMeasure_univ hα]
    simp_rw [unnormExpMeasure_Ioi (hα _) le_rfl, mul_zero, Real.exp_zero]
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (one_div_pos.mpr (hα i)).le]
  have hnull : μ (Set.univ.pi fun _ : ι ↦ Ioi (0 : ℝ))ᶜ = 0 := by
    rw [measure_compl (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) (measure_ne_top μ _),
      hpos_eq, tsub_self]
  filter_upwards [mem_ae_iff.mpr hnull] with s hs i
  exact hs i (Set.mem_univ i)

private lemma pi_unnormExpMeasure_sum_gt_of_nonpos {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) {x : ℝ} (hx : x ≤ 0) :
    Measure.pi (fun i ↦ unnormExpMeasure (α i)) {s : ι → ℝ | x < ∑ i, s i} =
      ENNReal.ofReal (∏ i, 1 / α i) := by
  have : ∀ i, IsFiniteMeasure (unnormExpMeasure (α i)) := fun i ↦
    isFiniteMeasure_unnormExpMeasure (hα i)
  set μ := Measure.pi (fun i ↦ unnormExpMeasure (α i))
  have hsub : Set.univ.pi (fun _ : ι ↦ Ioi (0 : ℝ)) ⊆ {s : ι → ℝ | x < ∑ i, s i} := fun s hs ↦
    hx.trans_lt (Finset.sum_pos (fun i _ ↦ hs i (Set.mem_univ i)) Finset.univ_nonempty)
  have hpos_eq : μ (Set.univ.pi fun _ : ι ↦ Ioi (0 : ℝ)) = ENNReal.ofReal (∏ i, 1 / α i) := by
    rw [Measure.pi_pi]
    simp_rw [unnormExpMeasure_Ioi (hα _) le_rfl, mul_zero, Real.exp_zero]
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (one_div_pos.mpr (hα i)).le]
  exact le_antisymm ((measure_mono (subset_univ _)).trans_eq (pi_unnormExpMeasure_univ hα))
    (hpos_eq ▸ measure_mono hsub)

/-- Exact Erlang tail formula for the `m`-fold unnormalized exponential product measure. -/
private lemma pi_unnormExpMeasure_sum_gt {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx : 0 ≤ x) :
    Measure.pi (fun _ : Fin m ↦ unnormExpMeasure lam) {s : Fin m → ℝ | x < ∑ i : Fin m, s i} =
      ENNReal.ofReal ((1 / lam) ^ m * Real.exp (-lam * x) *
        ∑ k ∈ Finset.range m, (lam * x) ^ k / (Nat.factorial k : ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction n generalizing x with
  | zero =>
    let e := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
    have hmp := measurePreserving_piUnique (fun _ : Fin 1 ↦ unnormExpMeasure lam)
    have hpre : e ⁻¹' Ioi x = {s : Fin 1 → ℝ | x < ∑ i : Fin 1, s i} := by
      ext s; simp [e, MeasurableEquiv.piUnique]
    rw [← hpre, hmp.measure_preimage_emb e.measurableEmbedding, unnormExpMeasure_Ioi hlam hx]
    congr 1; simp [div_eq_mul_inv, mul_comm]
  | succ n ih =>
    have : IsFiniteMeasure (unnormExpMeasure lam) := isFiniteMeasure_unnormExpMeasure hlam
    set μ := unnormExpMeasure lam
    set μn := Measure.pi (fun _ : Fin (n + 1) ↦ μ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ μ) 0
    set E : Set (ℝ × (Fin (n + 1) → ℝ)) := {p | x < p.1 + ∑ j : Fin (n + 1), p.2 j}
    have hE_meas : MeasurableSet E :=
      (isOpen_lt continuous_const (by fun_prop : Continuous fun p : ℝ × (Fin (n + 1) → ℝ) ↦
        p.1 + ∑ j : Fin (n + 1), p.2 j)).measurableSet
    have hpre : e ⁻¹' E = {s : Fin (n + 2) → ℝ | x < ∑ i : Fin (n + 2), s i} := by
      ext s
      simp only [E, mem_preimage, mem_ofPred_eq, e, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.sum_univ_succ]
      rfl
    rw [← hpre, hmp.measure_preimage_emb e.measurableEmbedding, Measure.prod_apply hE_meas]
    have hslice : ∀ t : ℝ, Prod.mk t ⁻¹' E = {v : Fin (n + 1) → ℝ | x - t < ∑ j, v j} := by
      intro t; ext v; simp [E, sub_lt_iff_lt_add']
    simp_rw [hslice]
    have hg_meas : Measurable (fun t : ℝ ↦ μn {v : Fin (n + 1) → ℝ | x - t < ∑ j, v j}) := by
      simpa [hslice] using measurable_measure_prodMk_left (ν := μn) hE_meas
    have hdens_meas : Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-lam * t)) := by fun_prop
    change ∫⁻ t, μn {v : Fin (n + 1) → ℝ | x - t < ∑ j, v j} ∂unnormExpMeasure lam = _
    rw [unnormExpMeasure, lintegral_withDensity_eq_lintegral_mul _ hdens_meas hg_meas]
    simp_rw [Pi.mul_apply]
    have hdisj : Disjoint (Ioc 0 x) (Ioi x) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ lt_irrefl _ (h₂.trans_le h₁.2)
    rw [(Ioc_union_Ioi_eq_Ioi hx).symm, lintegral_union measurableSet_Ioi hdisj]
    have hhi : ∫⁻ t in Ioi x,
        ENNReal.ofReal (Real.exp (-lam * t)) * μn {v : Fin (n + 1) → ℝ | x - t < ∑ j, v j} =
        ENNReal.ofReal ((1 / lam) ^ (n + 2) * Real.exp (-lam * x)) := by
      have hcongr : ∀ t ∈ Ioi x,
          ENNReal.ofReal (Real.exp (-lam * t)) * μn {v : Fin (n + 1) → ℝ | x - t < ∑ j, v j} =
            ENNReal.ofReal ((1 / lam) ^ (n + 1)) * ENNReal.ofReal (Real.exp (-lam * t)) :=
        fun t ht ↦ by
          rw [pi_unnormExpMeasure_sum_gt_of_nonpos (fun _ ↦ hlam) (sub_nonpos.mpr ht.le),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_exp_neg_mul hlam x,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hlo : ∫⁻ t in Ioc 0 x,
        ENNReal.ofReal (Real.exp (-lam * t)) * μn {v : Fin (n + 1) → ℝ | x - t < ∑ j, v j} =
        ENNReal.ofReal ((1 / lam) ^ (n + 2) * Real.exp (-lam * x) *
          ∑ k ∈ Finset.range (n + 1), (lam * x) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
      let P : ℝ → ℝ := fun t ↦
        ∑ k ∈ Finset.range (n + 1), (lam ^ k / (Nat.factorial k : ℝ)) * (x - t) ^ k
      have hcongr : ∀ t ∈ Ioc 0 x,
          ENNReal.ofReal (Real.exp (-lam * t)) * μn {v : Fin (n + 1) → ℝ | x - t < ∑ j, v j} =
            ENNReal.ofReal ((1 / lam) ^ (n + 1) * Real.exp (-lam * x)) * ENNReal.ofReal (P t) := by
        intro t ht
        rw [ih (sub_nonneg.mpr ht.2), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hexp : Real.exp (-lam * t) * Real.exp (-lam * (x - t)) = Real.exp (-lam * x) := by
          rw [← Real.exp_add]; congr 1; ring
        have hP : ∑ k ∈ Finset.range (n + 1), (lam * (x - t)) ^ k / (Nat.factorial k : ℝ) =
            P t := Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, mul_div_right_comm]
        rw [hP]
        calc Real.exp (-lam * t) * ((1 / lam) ^ (n + 1) * Real.exp (-lam * (x - t)) * P t)
            = (1 / lam) ^ (n + 1) * (Real.exp (-lam * t) * Real.exp (-lam * (x - t))) * P t := by
              ring
          _ = (1 / lam) ^ (n + 1) * Real.exp (-lam * x) * P t := by rw [hexp]
      rw [setLIntegral_congr_fun measurableSet_Ioc hcongr,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hP_int : IntegrableOn P (Ioc 0 x) volume :=
        ((by fun_prop : Continuous P).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      have hP_nn : ∀ᵐ t ∂volume.restrict (Ioc 0 x), 0 ≤ P t :=
        (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦
          Finset.sum_nonneg fun k _ ↦ by have : 0 ≤ x - t := sub_nonneg.mpr ht.2; positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal hP_int hP_nn,
        ← intervalIntegral.integral_of_le hx]
      have hInt : ∫ t in (0 : ℝ)..x, P t =
          ∑ k ∈ Finset.range (n + 1),
            (lam ^ k / (Nat.factorial k : ℝ)) * (x ^ (k + 1) / (k + 1 : ℝ)) := by
        dsimp [P]
        rw [intervalIntegral.integral_finsetSum fun k _ ↦
          (by fun_prop : Continuous fun t : ℝ ↦
            (lam ^ k / (Nat.factorial k : ℝ)) * (x - t) ^ k).intervalIntegrable 0 x]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ k) x, sub_self, sub_zero,
          integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
      rw [hInt, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [hfac, mul_pow, one_div_pow, one_div_pow]; field_simp [hlam.ne', hfk, hk1]; ring
    rw [hlo, hhi, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hsum : ∑ k ∈ Finset.range (n + 2), (lam * x) ^ k / (Nat.factorial k : ℝ) =
        1 + ∑ k ∈ Finset.range (n + 1),
          (lam * x) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    rw [hsum]; ring

/-- Unified upper bound for the `m`-fold exponential tail valid for all `x ≤ T` (including
`x ≤ 0`) whenever `1 ≤ T`. -/
private lemma pi_unnormExpMeasure_sum_gt_le {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 < lam)
    {T : ℝ} (hT : 1 ≤ T) (x : ℝ) (hxT : x ≤ T) :
    Measure.pi (fun _ : Fin m ↦ unnormExpMeasure lam) {s : Fin m → ℝ | x < ∑ i : Fin m, s i} ≤
      ENNReal.ofReal (((1 / lam) ^ m *
        ∑ k ∈ Finset.range m, lam ^ k / (Nat.factorial k : ℝ)) *
          (T ^ (m - 1) * Real.exp (-lam * x))) := by
  set S := ∑ k ∈ Finset.range m, lam ^ k / (Nat.factorial k : ℝ)
  have hS_ge : 1 ≤ S := by
    have hle := Finset.single_le_sum (f := fun k ↦ lam ^ k / (Nat.factorial k : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 0 < m))
    simpa using hle
  by_cases hx0 : 0 ≤ x
  · rw [pi_unnormExpMeasure_sum_gt hm hlam hx0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpoly : ∑ k ∈ Finset.range m, (lam * x) ^ k / (Nat.factorial k : ℝ) ≤
        S * T ^ (m - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkm : k ≤ m - 1 := by have := Finset.mem_range.mp hk; omega
      have hxk : x ^ k ≤ T ^ (m - 1) :=
        (pow_le_pow_left₀ hx0 hxT k).trans (pow_le_pow_right₀ hT hkm)
      rw [mul_pow, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hxk (by positivity)
    calc (1 / lam) ^ m * Real.exp (-lam * x) *
          ∑ k ∈ Finset.range m, (lam * x) ^ k / (Nat.factorial k : ℝ)
        ≤ (1 / lam) ^ m * Real.exp (-lam * x) * (S * T ^ (m - 1)) :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = (1 / lam) ^ m * S * (T ^ (m - 1) * Real.exp (-lam * x)) := by ring
  · push Not at hx0
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    rw [pi_unnormExpMeasure_sum_gt_of_nonpos (fun _ ↦ hlam) hx0.le,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ S * (T ^ (m - 1) * Real.exp (-lam * x)) :=
      one_le_mul_of_one_le_of_one_le hS_ge (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT)
        (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hlam.le) hx0.le)))
    calc (1 / lam) ^ m = (1 / lam) ^ m * 1 := (mul_one _).symm
      _ ≤ (1 / lam) ^ m * (S * (T ^ (m - 1) * Real.exp (-lam * x))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / lam) ^ m * S * (T ^ (m - 1) * Real.exp (-lam * x)) := by ring

/-- Lower bound for the `m`-fold exponential tail from its top degree term `k = m - 1`. -/
private lemma pi_unnormExpMeasure_sum_gt_ge {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 < lam)
    {T : ℝ} (hT : 0 ≤ T) :
    ENNReal.ofReal ((1 / (lam * (Nat.factorial (m - 1) : ℝ))) *
      (T ^ (m - 1) * Real.exp (-lam * T))) ≤
      Measure.pi (fun _ : Fin m ↦ unnormExpMeasure lam) {s : Fin m → ℝ | T < ∑ i : Fin m, s i} := by
  rw [pi_unnormExpMeasure_sum_gt hm hlam hT]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsingle : (lam * T) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ) ≤
      ∑ k ∈ Finset.range m, (lam * T) ^ k / (Nat.factorial k : ℝ) :=
    Finset.single_le_sum (f := fun k ↦ (lam * T) ^ k / (Nat.factorial k : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
  calc (1 / (lam * (Nat.factorial (m - 1) : ℝ))) * (T ^ (m - 1) * Real.exp (-lam * T))
      = (1 / lam) ^ m * Real.exp (-lam * T) *
          ((lam * T) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)) := by
        have hpow : (1 / lam) ^ m = (1 / lam) ^ (m - 1) * (1 / lam) := by
          rw [← pow_succ, Nat.sub_add_cancel hm]
        have hfac : (Nat.factorial (m - 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hpow, mul_pow, one_div_pow]
        field_simp [hlam.ne', hfac]
    _ ≤ (1 / lam) ^ m * Real.exp (-lam * T) *
          ∑ k ∈ Finset.range m, (lam * T) ^ k / (Nat.factorial k : ℝ) :=
        mul_le_mul_of_nonneg_left hsingle (by positivity)

/-- One-dimensional logarithmic change of variables `u = r * exp(-s / a)` pushing the scaled
exponential measure onto `u ^ b du` on `(0, r)`. -/
private lemma map_expChange_unnormExpMeasure {r : ℝ} (hr : 0 < r) {a : ℕ} (ha : a ≠ 0) (b : ℕ) :
    Measure.map (fun s : ℝ ↦ r * Real.exp (-s / (a : ℝ)))
      (ENNReal.ofReal (r ^ (b + 1) / (a : ℝ)) • unnormExpMeasure (((b : ℝ) + 1) / (a : ℝ))) =
    (volume.restrict (Ioo 0 r)).withDensity fun u ↦ ENNReal.ofReal (u ^ b) := by
  set aR : ℝ := (a : ℝ)
  have ha_pos : 0 < aR := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  set φ : ℝ → ℝ := fun s ↦ r * Real.exp (-s / aR)
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioo 0 r := by
    ext u
    simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hneg : -s / aR < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hs) ha_pos
      exact ⟨mul_pos hr (Real.exp_pos _),
        (mul_lt_iff_lt_one_right hr).mpr (Real.exp_lt_one_iff.mpr hneg)⟩
    · rintro ⟨hu0, hur⟩
      refine ⟨-aR * Real.log (u / r),
        mul_pos_of_neg_of_neg (neg_lt_zero.mpr ha_pos)
          (Real.log_neg (div_pos hu0 hr) ((div_lt_one hr).mpr hur)), ?_⟩
      have hdiv : -(-aR * Real.log (u / r)) / aR = Real.log (u / r) := by field_simp [ha_pos.ne']
      rw [hdiv, Real.exp_log (div_pos hu0 hr), mul_div_cancel₀ u hr.ne']
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := fun s₁ _ s₂ _ h ↦ by
    have h2 : -s₁ / aR = -s₂ / aR := Real.exp_injective (mul_left_cancel₀ hr.ne' h)
    linarith [(div_left_inj₀ ha_pos.ne').mp h2]
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (-(r / aR) * Real.exp (-s / aR)) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t / aR) (-1 / aR) s := (hasDerivAt_id s).neg.div_const aR
    have h2 : HasDerivAt φ (r * (Real.exp (-s / aR) * (-1 / aR))) s := h1.exp.const_mul r
    convert h2 using 1; ring
  ext E hE
  rw [Measure.map_apply hφ_cont.measurable hE, smul_apply, smul_eq_mul,
    unnormExpMeasure, withDensity_apply _ (hE.preimage hφ_cont.measurable),
    ← lintegral_indicator (hE.preimage hφ_cont.measurable),
    withDensity_apply _ hE, ← lintegral_indicator hE, ← hφ_img,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun s _ ↦ (hφ_deriv s).hasDerivWithinAt) hφ_inj,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  by_cases hs : φ s ∈ E
  · have hs' : s ∈ φ ⁻¹' E := hs
    simp only [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
    have habs : |-(r / aR) * Real.exp (-s / aR)| = (r / aR) * Real.exp (-s / aR) := by
      rw [abs_mul, abs_neg, abs_of_pos (div_pos hr ha_pos), abs_of_pos (Real.exp_pos _)]
    rw [habs, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [φ]
    rw [mul_pow, ← Real.exp_nat_mul]
    have hexp : Real.exp (-s / aR) * Real.exp ((b : ℝ) * (-s / aR)) =
        Real.exp (-(((b : ℝ) + 1) / aR) * s) := by rw [← Real.exp_add]; congr 1; ring
    calc r ^ (b + 1) / aR * Real.exp (-(((b : ℝ) + 1) / aR) * s)
        = (r / aR) * r ^ b * (Real.exp (-s / aR) * Real.exp ((b : ℝ) * (-s / aR))) := by
          rw [hexp, pow_succ]; ring
      _ = r / aR * Real.exp (-s / aR) * (r ^ b * Real.exp ((b : ℝ) * (-s / aR))) := by ring
  · have hs' : s ∉ φ ⁻¹' E := hs
    simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']

private lemma pi_smul_measure {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ⊤)
    (μ : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)] :
    Measure.pi (fun i ↦ c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  have : ∀ i, IsFiniteMeasure (c i • μ i) := fun i ↦
    ⟨by simp [ENNReal.mul_lt_top (hc i).lt_top (measure_lt_top (μ i) Set.univ)]⟩
  refine Measure.pi_eq (μ := fun i ↦ c i • μ i) fun s _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib]

/-- Sign-symmetry reduction of the weighted sublevel volume on `Metric.ball 0 r` to the positive
orthant `(0, r)^ι`. -/
private lemma weightedSublevelVolume_ball_eq_pos_orthant {ι : Type*} [Fintype ι]
    (a b : ι → ℕ) {r : ℝ} (hr : 0 < r) (ε : ℝ) :
    weightedSublevelVolume (fun u : ι → ℝ ↦ ∏ i : ι, |u i| ^ a i)
      (fun u : ι → ℝ ↦ ∏ i : ι, |u i| ^ b i) (Metric.ball 0 r) ε =
      (2 : ℝ≥0∞) ^ Fintype.card ι *
        ∫⁻ u in {u ∈ Set.univ.pi (fun _ : ι ↦ Ioo 0 r) | ∏ i : ι, |u i| ^ a i < ε},
          ENNReal.ofReal (∏ i : ι, |u i| ^ b i) := by
  classical
  set K : (ι → ℝ) → ℝ := fun u ↦ ∏ i : ι, |u i| ^ a i
  set w : (ι → ℝ) → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (∏ i : ι, |u i| ^ b i)
  set Spos : Set (ι → ℝ) := {u ∈ Set.univ.pi (fun _ : ι ↦ Ioo 0 r) | K u < ε}
  have hSpos_meas : MeasurableSet Spos :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).inter
      (isOpen_lt (by fun_prop : Continuous K) continuous_const).measurableSet
  let φ : (ι → Bool) → (ι → ℝ) ≃ᵐ (ι → ℝ) := fun σ ↦
    MeasurableEquiv.piCongrRight fun i ↦
      if σ i then MeasurableEquiv.refl ℝ else MeasurableEquiv.neg ℝ
  have hφ_apply : ∀ σ u i, φ σ u i = if σ i then u i else -(u i) := fun σ u i ↦ by
    change (if σ i then MeasurableEquiv.refl ℝ else MeasurableEquiv.neg ℝ) (u i) =
      if σ i then u i else -(u i)
    split_ifs <;> rfl
  have hφ_abs : ∀ σ u i, |φ σ u i| = |u i| := fun σ u i ↦ by
    rw [hφ_apply]; split_ifs <;> simp
  have hφ_mp : ∀ σ, MeasurePreserving (φ σ) volume volume := fun σ ↦ by
    have h1 := measurePreserving_pi (fun _ : ι ↦ (volume : Measure ℝ))
      (fun _ : ι ↦ (volume : Measure ℝ)) (f := fun i ↦ if σ i then (id : ℝ → ℝ) else Neg.neg)
      fun i ↦ by split_ifs; exacts [MeasurePreserving.id volume, Measure.measurePreserving_neg _]
    convert h1 using 1
    funext u i; rw [hφ_apply]; split_ifs <;> rfl
  let Q : (ι → Bool) → Set (ι → ℝ) := fun σ ↦ (φ σ) ⁻¹' Spos
  have hQ_disj : Pairwise fun σ₁ σ₂ ↦ Disjoint (Q σ₁) (Q σ₂) := fun σ₁ σ₂ hne ↦ by
    dsimp only
    rw [Set.disjoint_left]; intro u hu₁ hu₂
    have hex : ∃ i, σ₁ i ≠ σ₂ i := by by_contra h; push Not at h; exact hne (funext h)
    rcases hex with ⟨i, hi⟩
    have h1 := hu₁.1 i (Set.mem_univ i); have h2 := hu₂.1 i (Set.mem_univ i)
    rw [hφ_apply] at h1 h2
    cases hσ₁ : σ₁ i <;> cases hσ₂ : σ₂ i
    · exact hi (hσ₁.trans hσ₂.symm)
    · simp only [hσ₁, hσ₂, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at h1 h2; linarith
    · simp only [hσ₁, hσ₂, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at h1 h2; linarith
    · exact hi (hσ₁.trans hσ₂.symm)
  have hQ_eq : ∀ σ, ∫⁻ u in Q σ, w u = ∫⁻ u in Spos, w u := fun σ ↦ by
    have hw : ∀ u, w (φ σ u) = w u := fun u ↦ by simp only [w, hφ_abs]
    simpa [Q, hw] using
      (hφ_mp σ).setLIntegral_comp_preimage_emb (φ σ).measurableEmbedding w Spos
  have hnull : volume (⋃ i : ι, {u : ι → ℝ | u i = 0}) = 0 :=
    measure_iUnion_null fun i ↦ Measure.pi_hyperplane (fun _ : ι ↦ (volume : Measure ℝ)) i 0
  have hae : {u ∈ Metric.ball (0 : ι → ℝ) r | K u < ε} =ᵐ[volume] ⋃ σ : ι → Bool, Q σ := by
    have hdiff : {u ∈ Metric.ball (0 : ι → ℝ) r | K u < ε} \ ⋃ σ : ι → Bool, Q σ ⊆
        ⋃ i : ι, {u : ι → ℝ | u i = 0} := by
      rintro u ⟨⟨huB, huK⟩, huQ⟩
      by_contra hnz
      simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnz
      let σ : ι → Bool := fun i ↦ decide (0 < u i)
      refine huQ (mem_iUnion.mpr ⟨σ, fun i _ ↦ ?_, by simpa only [K, hφ_abs] using huK⟩)
      rw [hφ_apply]
      have hlt : |u i| < r := by
        simpa [Real.dist_eq] using (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp huB) i
      by_cases hpos : 0 < u i
      · simp only [σ, decide_eq_true hpos, ↓reduceIte, mem_Ioo]
        exact ⟨hpos, (abs_lt.mp hlt).2⟩
      · simp only [σ, decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte, mem_Ioo]
        exact ⟨neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) (hnz i)), neg_lt.mpr (abs_lt.mp hlt).1⟩
    have hsub : (⋃ σ : ι → Bool, Q σ) ⊆ {u ∈ Metric.ball (0 : ι → ℝ) r | K u < ε} := by
      rintro u hu
      rcases mem_iUnion.mp hu with ⟨σ, huP, huK⟩
      refine ⟨Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr fun i ↦ ?_),
        by simpa only [K, hφ_abs] using huK⟩
      have hi := huP i (Set.mem_univ i)
      simpa [Real.dist_eq, ← hφ_abs σ u i, abs_of_pos hi.1] using hi.2
    rw [ae_eq_set]
    exact ⟨measure_mono_null hdiff hnull, by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩
  have hQ_meas : ∀ σ, MeasurableSet (Q σ) := fun σ ↦ hSpos_meas.preimage (φ σ).measurable
  rw [weightedSublevelVolume_def]
  change ∫⁻ u in {u ∈ Metric.ball (0 : ι → ℝ) r | K u < ε}, w u =
    (2 : ℝ≥0∞) ^ Fintype.card ι * ∫⁻ u in Spos, w u
  rw [Measure.restrict_congr_set hae, lintegral_iUnion hQ_meas hQ_disj]
  simp_rw [hQ_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

/-- Exact formula reducing the positive-orthant weighted sublevel integral to a product of
unnormalized exponential measures over the active coordinates `{i : ι // a i ≠ 0}`. -/
private lemma pos_orthant_lintegral_eq_pi_exp {ι : Type*} [Fintype ι]
    (a b : ι → ℕ) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ u in {u ∈ Set.univ.pi (fun _ : ι ↦ Ioo 0 r) | ∏ i : ι, |u i| ^ a i < ε},
        ENNReal.ofReal (∏ i : ι, |u i| ^ b i) =
      ENNReal.ofReal ((∏ i : {i : ι // ¬ a i ≠ 0}, r ^ (b i.1 + 1) / ((b i.1 : ℝ) + 1)) *
        (∏ i : {i : ι // a i ≠ 0}, r ^ (b i.1 + 1) / (a i.1 : ℝ))) *
      Measure.pi (fun i : {i : ι // a i ≠ 0} ↦ unnormExpMeasure (monomialRatio a b i.1))
        {s : {i : ι // a i ≠ 0} → ℝ |
          -Real.log ((∏ i : {i : ι // a i ≠ 0}, r ^ a i.1)⁻¹ * ε) < ∑ i, s i} := by
  set P : Set (ι → ℝ) := Set.univ.pi fun _ : ι ↦ Ioo 0 r
  set S : Set (ι → ℝ) := {u : ι → ℝ | ∏ i : ι, |u i| ^ a i < ε}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt (by fun_prop : Continuous fun u : ι → ℝ ↦ ∏ i : ι, |u i| ^ a i)
      continuous_const).measurableSet
  set ν : ι → Measure ℝ := fun i ↦
    (volume.restrict (Ioo 0 r)).withDensity fun u ↦ ENNReal.ofReal (u ^ b i)
  have hν_univ : ∀ i, ν i Set.univ = ENNReal.ofReal (r ^ (b i + 1) / ((b i : ℝ) + 1)) := fun i ↦ by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (((continuous_pow (b i)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦
          pow_nonneg hu.1.le _)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  have : ∀ i, IsFiniteMeasure (ν i) := fun i ↦ ⟨by rw [hν_univ i]; exact ENNReal.ofReal_lt_top⟩
  have hpi_ν : Measure.pi ν =
      (volume.restrict P).withDensity fun u ↦ ∏ i : ι, ENNReal.ofReal (u i ^ b i) := by
    rw [show (volume : Measure (ι → ℝ)) = Measure.pi fun _ : ι ↦ (volume : Measure ℝ) from rfl,
      Measure.restrict_pi_pi]
    exact TauCeti.pi_withDensity (fun _ ↦ volume.restrict (Ioo 0 r)) fun i ↦ by fun_prop
  have hlhs : ∫⁻ u in {u ∈ P | ∏ i : ι, |u i| ^ a i < ε},
        ENNReal.ofReal (∏ i : ι, |u i| ^ b i) = Measure.pi ν S := by
    rw [hpi_ν, withDensity_apply _ hS_meas, Measure.restrict_restrict hS_meas, Set.inter_comm]
    refine setLIntegral_congr_fun ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).inter hS_meas)
      fun u hu ↦ ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hu.1 i (Set.mem_univ i)).1.le]
  rw [hlhs]
  set A := {i : ι // a i ≠ 0}
  set Z := {i : ι // ¬ a i ≠ 0}
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun i : ι ↦ a i ≠ 0)
  have hmp_e := measurePreserving_piEquivPiSubtypeProd ν (fun i : ι ↦ a i ≠ 0)
  set SA : Set (A → ℝ) := {u : A → ℝ | ∏ i : A, |u i| ^ a i.1 < ε}
  have hSA_meas : MeasurableSet SA :=
    (isOpen_lt (by fun_prop : Continuous fun u : A → ℝ ↦ ∏ i : A, |u i| ^ a i.1)
      continuous_const).measurableSet
  have hpre_e : e ⁻¹' (SA ×ˢ Set.univ) = S := by
    ext u
    simp only [e, SA, S, mem_preimage, mem_prod, mem_univ, and_true, mem_ofPred_eq,
      MeasurableEquiv.piEquivPiSubtypeProd_apply]
    have hprod : ∏ i : ι, |u i| ^ a i = ∏ i : A, |u i.1| ^ a i.1 := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : ι ↦ a i ≠ 0) fun i ↦ |u i| ^ a i]
      have h1 : ∏ i : Z, |u i.1| ^ a i.1 = 1 :=
        Finset.prod_eq_one fun i _ ↦ by simp [not_not.mp i.2]
      rw [h1, mul_one]
    exact hprod ▸ Iff.rfl
  rw [← hpre_e, hmp_e.measure_preimage_emb e.measurableEmbedding, Measure.prod_prod]
  have hZ : Measure.pi (fun i : Z ↦ ν i.1) Set.univ =
      ENNReal.ofReal (∏ i : Z, r ^ (b i.1 + 1) / ((b i.1 : ℝ) + 1)) := by
    rw [Measure.pi_univ]
    simp_rw [hν_univ]
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity]
  rw [hZ, mul_comm]
  have : ∀ i : A, IsFiniteMeasure (unnormExpMeasure (monomialRatio a b i.1)) := fun i ↦
    isFiniteMeasure_unnormExpMeasure (monomialRatio_pos i.2)
  set cA : A → ℝ := fun i ↦ r ^ (b i.1 + 1) / (a i.1 : ℝ)
  have hcA_pos : ∀ i : A, 0 < cA i := fun i ↦ by
    have ha : (0 : ℝ) < (a i.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero i.2)
    positivity
  set Φ : (A → ℝ) → (A → ℝ) := fun s i ↦ r * Real.exp (-s i / (a i.1 : ℝ))
  have hΦ_meas : Measurable Φ := by fun_prop
  have hmap_A : Measure.pi (fun i : A ↦ ν i.1) =
      ENNReal.ofReal (∏ i : A, cA i) •
        Measure.map Φ (Measure.pi fun i : A ↦ unnormExpMeasure (monomialRatio a b i.1)) := by
    have hcoord : ∀ i : A, ν i.1 =
        Measure.map (fun s : ℝ ↦ r * Real.exp (-s / (a i.1 : ℝ)))
          (ENNReal.ofReal (cA i) • unnormExpMeasure (monomialRatio a b i.1)) := fun i ↦
      (map_expChange_unnormExpMeasure hr i.2 (b i.1)).symm
    have hsf : ∀ i : A, SigmaFinite (Measure.map (fun s : ℝ ↦ r * Real.exp (-s / (a i.1 : ℝ)))
        (ENNReal.ofReal (cA i) • unnormExpMeasure (monomialRatio a b i.1))) := fun i ↦ by
      rw [← hcoord i]; infer_instance
    have hmap := Measure.pi_map_pi
      (μ := fun i : A ↦ ENNReal.ofReal (cA i) • unnormExpMeasure (monomialRatio a b i.1))
      (f := fun i : A ↦ fun s : ℝ ↦ r * Real.exp (-s / (a i.1 : ℝ)))
      fun i ↦ (by fun_prop : Measurable fun s : ℝ ↦ r * Real.exp (-s / (a i.1 : ℝ))).aemeasurable
    calc Measure.pi (fun i : A ↦ ν i.1)
        = Measure.pi (fun i : A ↦ Measure.map (fun s : ℝ ↦ r * Real.exp (-s / (a i.1 : ℝ)))
            (ENNReal.ofReal (cA i) • unnormExpMeasure (monomialRatio a b i.1))) := by
          congr 1; funext i; exact hcoord i
      _ = Measure.map Φ (Measure.pi fun i : A ↦
            ENNReal.ofReal (cA i) • unnormExpMeasure (monomialRatio a b i.1)) := hmap.symm
      _ = Measure.map Φ ((∏ i : A, ENNReal.ofReal (cA i)) •
            Measure.pi fun i : A ↦ unnormExpMeasure (monomialRatio a b i.1)) := by
          rw [pi_smul_measure _ (fun _ ↦ ENNReal.ofReal_ne_top)]
      _ = ENNReal.ofReal (∏ i : A, cA i) •
            Measure.map Φ (Measure.pi fun i : A ↦ unnormExpMeasure (monomialRatio a b i.1)) := by
          rw [Measure.map_smul _ hΦ_meas.aemeasurable,
            ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hcA_pos i).le]
  rw [hmap_A, smul_apply, smul_eq_mul, Measure.map_apply hΦ_meas hSA_meas, ← mul_assoc,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ by positivity)]
  congr 1
  have hR_pos : 0 < ∏ i : A, r ^ a i.1 := Finset.prod_pos fun i _ ↦ pow_pos hr _
  have hpre_Φ : Φ ⁻¹' SA =
      {s : A → ℝ | -Real.log ((∏ i : A, r ^ a i.1)⁻¹ * ε) < ∑ i : A, s i} := by
    ext s
    simp only [Φ, SA, mem_preimage, mem_ofPred_eq]
    have hprod : ∏ i : A, |r * Real.exp (-s i / (a i.1 : ℝ))| ^ a i.1 =
        (∏ i : A, r ^ a i.1) * Real.exp (-∑ i : A, s i) := by
      have hterm : ∀ i : A,
          |r * Real.exp (-s i / (a i.1 : ℝ))| ^ a i.1 = r ^ a i.1 * Real.exp (-s i) := fun i ↦ by
        rw [abs_of_pos (mul_pos hr (Real.exp_pos _)), mul_pow, ← Real.exp_nat_mul]
        congr 2; have ha : (a i.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.2; field_simp [ha]
      simp_rw [hterm, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
    rw [hprod, ← lt_inv_mul_iff₀ hR_pos, ← Real.lt_log_iff_exp_lt (mul_pos (inv_pos.mpr hR_pos) hε),
      neg_lt]
  rw [hpre_Φ]

/-- Two-sided Erlang-dominated tail bounds for a product of unnormalized exponential measures
split into minimum-rate block `M` (`|M| = m ≥ 1`) and strictly faster-decaying block `R`. -/
private lemma pi_unnormExpMeasure_mixed_tail_bounds {A : Type*} [Fintype A]
    {rate : A → ℝ} {lam : ℝ} {m : ℕ} [DecidablePred fun i : A ↦ rate i = lam] (hlam : 0 < lam)
    (hle : ∀ i : A, lam ≤ rate i) (hatt : ∃ i : A, rate i = lam)
    (hm : Fintype.card {i : A // rate i = lam} = m)
    {T : ℝ} (hT : 1 ≤ T) :
    ENNReal.ofReal ((1 / (lam * (Nat.factorial (m - 1) : ℝ))) *
        (∏ j : {i : A // ¬ rate i = lam}, 1 / rate j.1) * (T ^ (m - 1) * Real.exp (-lam * T))) ≤
      Measure.pi (fun i : A ↦ unnormExpMeasure (rate i)) {s : A → ℝ | T < ∑ i : A, s i} ∧
    Measure.pi (fun i : A ↦ unnormExpMeasure (rate i)) {s : A → ℝ | T < ∑ i : A, s i} ≤
      ENNReal.ofReal (((1 / lam) ^ m *
        (∑ k ∈ Finset.range m, lam ^ k / (Nat.factorial k : ℝ))) *
        (∏ j : {i : A // ¬ rate i = lam}, 1 / (rate j.1 - lam)) *
          (T ^ (m - 1) * Real.exp (-lam * T))) := by
  subst hm
  set M := {i : A // rate i = lam}
  set R := {i : A // ¬ rate i = lam}
  set m : ℕ := Fintype.card M
  have hm_pos : 1 ≤ m := by
    rcases hatt with ⟨i₀, hi₀⟩
    have : Nonempty M := ⟨⟨i₀, hi₀⟩⟩
    exact Fintype.card_pos
  have hrate_pos : ∀ i : A, 0 < rate i := fun i ↦ hlam.trans_le (hle i)
  have hR_gt : ∀ j : R, lam < rate j.1 := fun j ↦ lt_of_le_of_ne (hle j.1) (Ne.symm j.2)
  have : ∀ i : A, IsFiniteMeasure (unnormExpMeasure (rate i)) := fun i ↦
    isFiniteMeasure_unnormExpMeasure (hrate_pos i)
  have : IsFiniteMeasure (unnormExpMeasure lam) := isFiniteMeasure_unnormExpMeasure hlam
  set μA := Measure.pi fun i : A ↦ unnormExpMeasure (rate i)
  set μM := Measure.pi fun _ : M ↦ unnormExpMeasure lam
  set μR := Measure.pi fun j : R ↦ unnormExpMeasure (rate j.1)
  set μFin := Measure.pi fun _ : Fin m ↦ unnormExpMeasure lam
  let eAR := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : A ↦ ℝ) (fun i : A ↦ rate i = lam)
  have hmp_AR : MeasurePreserving eAR μA (μM.prod μR) := by
    have h1 := measurePreserving_piEquivPiSubtypeProd
      (fun i : A ↦ unnormExpMeasure (rate i)) (fun i : A ↦ rate i = lam)
    have hμM : (Measure.pi fun i : M ↦ unnormExpMeasure (rate i.1)) = μM := by
      congr 1; funext i; rw [i.2]
    rwa [hμM] at h1
  set E : Set ((M → ℝ) × (R → ℝ)) := {p | T < (∑ i : M, p.1 i) + ∑ j : R, p.2 j}
  have hE_meas : MeasurableSet E :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun p : (M → ℝ) × (R → ℝ) ↦
      (∑ i : M, p.1 i) + ∑ j : R, p.2 j)).measurableSet
  have hpre_AR : eAR ⁻¹' E = {s : A → ℝ | T < ∑ i : A, s i} := by
    ext s
    change T < (∑ i : M, s i.1) + (∑ j : R, s j.1) ↔ T < ∑ i : A, s i
    rw [Fintype.sum_subtype_add_sum_subtype (fun i : A ↦ rate i = lam)]
  rw [← hpre_AR, hmp_AR.measure_preimage_emb eAR.measurableEmbedding,
    Measure.prod_apply_symm hE_meas]
  let eM : M ≃ Fin m := Fintype.equivFin M
  have hslice_eq : ∀ sR : R → ℝ,
      μM ((Prod.mk · sR) ⁻¹' E) =
        μFin {v : Fin m → ℝ | T - ∑ j : R, sR j < ∑ k : Fin m, v k} := fun sR ↦ by
    let φM := MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) eM
    have hmpM := measurePreserving_piCongrLeft (fun _ : Fin m ↦ unnormExpMeasure lam) eM
    have hpreM : φM ⁻¹' {v : Fin m → ℝ | T - ∑ j : R, sR j < ∑ k : Fin m, v k} =
        (Prod.mk · sR) ⁻¹' E := by
      ext sM
      simp only [φM, E, mem_preimage, mem_ofPred_eq, sub_lt_iff_lt_add,
        MeasurableEquiv.coe_piCongrLeft]
      have hsum : ∑ k : Fin m, Equiv.piCongrLeft (fun _ : Fin m ↦ ℝ) eM sM k = ∑ i : M, sM i := by
        rw [← eM.sum_comp]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Equiv.piCongrLeft]
      rw [hsum]
    rw [← hpreM, hmpM.measure_preimage_emb φM.measurableEmbedding]
  simp_rw [hslice_eq]
  have hae_R : ∀ᵐ sR ∂μR, ∀ j : R, 0 < sR j := pi_unnormExpMeasure_ae_pos fun j ↦ hrate_pos j.1
  constructor
  · have hlow_ae : ∀ᵐ sR ∂μR,
        ENNReal.ofReal ((1 / (lam * (Nat.factorial (m - 1) : ℝ))) *
          (T ^ (m - 1) * Real.exp (-lam * T))) ≤
        μFin {v : Fin m → ℝ | T - ∑ j : R, sR j < ∑ k : Fin m, v k} := by
      filter_upwards [hae_R] with sR hsR
      have hsum_nn : 0 ≤ ∑ j : R, sR j := Finset.sum_nonneg fun j _ ↦ (hsR j).le
      exact (pi_unnormExpMeasure_sum_gt_ge hm_pos hlam (zero_le_one.trans hT)).trans
        (measure_mono fun v hv ↦ (sub_le_self T hsum_nn).trans_lt hv)
    calc ENNReal.ofReal ((1 / (lam * (Nat.factorial (m - 1) : ℝ))) *
            (∏ j : R, 1 / rate j.1) * (T ^ (m - 1) * Real.exp (-lam * T)))
        = ENNReal.ofReal ((1 / (lam * (Nat.factorial (m - 1) : ℝ))) *
            (T ^ (m - 1) * Real.exp (-lam * T))) * μR Set.univ := by
          dsimp only [μR]
          rw [pi_unnormExpMeasure_univ (α := fun j : R ↦ rate j.1) fun j ↦ hrate_pos j.1,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ = ∫⁻ _ : R → ℝ, ENNReal.ofReal ((1 / (lam * (Nat.factorial (m - 1) : ℝ))) *
            (T ^ (m - 1) * Real.exp (-lam * T))) ∂μR := by simp
      _ ≤ ∫⁻ sR, μFin {v : Fin m → ℝ | T - ∑ j : R, sR j < ∑ k : Fin m, v k} ∂μR :=
          lintegral_mono_ae hlow_ae
  · set C₀ : ℝ := (1 / lam) ^ m * ∑ k ∈ Finset.range m, lam ^ k / (Nat.factorial k : ℝ)
    have hhi_ae : ∀ᵐ sR ∂μR,
        μFin {v : Fin m → ℝ | T - ∑ j : R, sR j < ∑ k : Fin m, v k} ≤
          ENNReal.ofReal (C₀ * (T ^ (m - 1) * Real.exp (-lam * T))) *
            ∏ j : R, ENNReal.ofReal (Real.exp (lam * sR j)) := by
      filter_upwards [hae_R] with sR hsR
      have hsum_nn : 0 ≤ ∑ j : R, sR j := Finset.sum_nonneg fun j _ ↦ (hsR j).le
      refine (pi_unnormExpMeasure_sum_gt_le hm_pos hlam hT _ (sub_le_self T hsum_nn)).trans_eq ?_
      rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ (Real.exp_pos _).le),
        ← Real.exp_sum, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hexp : Real.exp (-lam * (T - ∑ j : R, sR j)) =
          Real.exp (-lam * T) * Real.exp (∑ j : R, lam * sR j) := by
        rw [← Real.exp_add, ← Finset.mul_sum]; congr 1; ring
      rw [hexp]; ring
    have hprod_int : ∫⁻ sR, (∏ j : R, ENNReal.ofReal (Real.exp (lam * sR j))) ∂μR =
        ENNReal.ofReal (∏ j : R, 1 / (rate j.1 - lam)) := by
      dsimp only [μR]
      rw [TauCeti.lintegral_fintype_prod_eq_prod
        (f := fun (_ : R) (s : ℝ) ↦ ENNReal.ofReal (Real.exp (lam * s)))
        (fun j : R ↦ unnormExpMeasure (rate j.1)) fun _ ↦ by fun_prop]
      simp_rw [lintegral_exp_unnormExpMeasure (hR_gt _)]
      rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (one_div_pos.mpr (sub_pos.mpr (hR_gt j))).le]
    calc ∫⁻ sR, μFin {v : Fin m → ℝ | T - ∑ j : R, sR j < ∑ k : Fin m, v k} ∂μR
        ≤ ∫⁻ sR, ENNReal.ofReal (C₀ * (T ^ (m - 1) * Real.exp (-lam * T))) *
            ∏ j : R, ENNReal.ofReal (Real.exp (lam * sR j)) ∂μR := lintegral_mono_ae hhi_ae
      _ = ENNReal.ofReal (C₀ * (T ^ (m - 1) * Real.exp (-lam * T))) *
            ∫⁻ sR, (∏ j : R, ENNReal.ofReal (Real.exp (lam * sR j))) ∂μR :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (C₀ * (∏ j : R, 1 / (rate j.1 - lam)) *
            (T ^ (m - 1) * Real.exp (-lam * T))) := by
          rw [hprod_int, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- General `d`-dimensional weighted normal-crossing monomial RLCT theorem: for any finite index
type `ι` and exponent vectors `a, b : ι → ℕ` with `∃ i, a i ≠ 0`, the monomial
`u ↦ ∏ i, |u i| ^ a i` with Jacobian weight `u ↦ ∏ i, |u i| ^ b i` has weighted local learning
coefficient `monomialRLCT a b` and multiplicity `monomialMultiplicity a b` at `0`. -/
theorem hasWeightedLocalRLCTAt_abs_monomial {ι : Type*} [Fintype ι]
    (a b : ι → ℕ) (ha : ∃ i, a i ≠ 0) :
    HasWeightedLocalRLCTAt (fun u : ι → ℝ ↦ ∏ i : ι, |u i| ^ a i)
      (fun u : ι → ℝ ↦ ∏ i : ι, |u i| ^ b i)
      0 (monomialRLCT a b) (monomialMultiplicity a b) := by
  set lam : ℝ := monomialRLCT a b
  set m : ℕ := monomialMultiplicity a b
  have hlam_pos : 0 < lam := monomialRLCT_pos ha
  have hm_pos : 1 ≤ m := monomialMultiplicity_pos ha
  refine hasWeightedLocalRLCTAt_of_ball hlam_pos.le hm_pos one_pos fun r hr _ ↦ ?_
  let A := {i : ι // a i ≠ 0}
  let Z := {i : ι // ¬ a i ≠ 0}
  let rate : A → ℝ := fun i ↦ monomialRatio a b i.1
  let _ : DecidablePred fun i : A ↦ rate i = lam := Classical.decPred _
  let M := {i : A // rate i = lam}
  let R := {i : A // ¬ rate i = lam}
  have hM_card : Fintype.card M = m := by
    rw [← Nat.card_eq_fintype_card, show m = monomialMultiplicity a b from rfl,
      monomialMultiplicity_def]
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hatt : ∃ i : A, rate i = lam := by
    obtain ⟨i, hi, heq⟩ := exists_eq_monomialRLCT ha
    exact ⟨⟨i, hi⟩, heq⟩
  have hle_rate : ∀ i : A, lam ≤ rate i := fun i ↦ monomialRLCT_le i.2
  have hR_gt : ∀ j : R, lam < rate j.1 := fun j ↦ lt_of_le_of_ne (hle_rate j.1) (Ne.symm j.2)
  let Cr : ℝ := (2 : ℝ) ^ Fintype.card ι *
    ((∏ i : Z, r ^ (b i.1 + 1) / ((b i.1 : ℝ) + 1)) *
      (∏ i : A, r ^ (b i.1 + 1) / (a i.1 : ℝ)))
  have hZ_pos : 0 < ∏ i : Z, r ^ (b i.1 + 1) / ((b i.1 : ℝ) + 1) :=
    Finset.prod_pos fun i _ ↦ div_pos (pow_pos hr _) (Nat.cast_add_one_pos _)
  have hA_pos : 0 < ∏ i : A, r ^ (b i.1 + 1) / (a i.1 : ℝ) :=
    Finset.prod_pos fun i _ ↦
      div_pos (pow_pos hr _) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero i.2))
  have hCr_pos : 0 < Cr := mul_pos (pow_pos two_pos _) (mul_pos hZ_pos hA_pos)
  let Rprod : ℝ := ∏ i : A, r ^ a i.1
  have hRprod_pos : 0 < Rprod := Finset.prod_pos fun i _ ↦ pow_pos hr _
  let k₁ : ℝ := (1 / (lam * (Nat.factorial (m - 1) : ℝ))) * (∏ j : R, 1 / rate j.1)
  let k₂ : ℝ := ((1 / lam) ^ m *
    (∑ k ∈ Finset.range m, lam ^ k / (Nat.factorial k : ℝ))) *
    (∏ j : R, 1 / (rate j.1 - lam))
  have hk₁_pos : 0 < k₁ := by
    have hfac : (0 : ℝ) < (Nat.factorial (m - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hprod : 0 < ∏ j : R, 1 / rate j.1 :=
      Finset.prod_pos fun j _ ↦ one_div_pos.mpr (monomialRatio_pos j.1.2)
    exact mul_pos (one_div_pos.mpr (mul_pos hlam_pos hfac)) hprod
  have hk₂_pos : 0 < k₂ := by
    have hsum_pos : 0 < ∑ k ∈ Finset.range m, lam ^ k / (Nat.factorial k : ℝ) :=
      Finset.sum_pos (fun k _ ↦
        div_pos (pow_pos hlam_pos k) (Nat.cast_pos.mpr (Nat.factorial_pos k)))
        (Finset.nonempty_range_iff.mpr (by omega))
    have hprod : 0 < ∏ j : R, 1 / (rate j.1 - lam) :=
      Finset.prod_pos fun j _ ↦ one_div_pos.mpr (sub_pos.mpr (hR_gt j))
    exact mul_pos (mul_pos (pow_pos (one_div_pos.mpr hlam_pos) m) hsum_pos) hprod
  let c₁ : ℝ := Cr * k₁
  let c₂ : ℝ := Cr * k₂
  have hc₁_pos : 0 < c₁ := mul_pos hCr_pos hk₁_pos
  have hc₂_pos : 0 < c₂ := mul_pos hCr_pos hk₂_pos
  have hRinv_pos : 0 < (Rprod⁻¹) ^ lam := Real.rpow_pos_of_pos (inv_pos.mpr hRprod_pos) lam
  refine ⟨c₁ * ((Rprod⁻¹) ^ lam / 2), c₂ * (2 * (Rprod⁻¹) ^ lam),
    mul_pos hc₁_pos (half_pos hRinv_pos), mul_pos hc₂_pos (mul_pos two_pos hRinv_pos), ?_⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < Rprod * Real.exp (-1) :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (mul_pos hRprod_pos (Real.exp_pos _)))
  have hsc := eventually_rescale_rpow_neg_log_pow (lam := lam) (inv_pos.mpr hRprod_pos) (m - 1)
  filter_upwards [self_mem_nhdsWithin, hsmall, hsc] with ε (hε : (0 : ℝ) < ε) hε_small ⟨hscl, hsch⟩
  let y : ℝ := Rprod⁻¹ * ε
  have hy_pos : 0 < y := mul_pos (inv_pos.mpr hRprod_pos) hε
  have hT_ge : 1 ≤ -Real.log y := by
    have hlog_lt : Real.log y < -1 :=
      (Real.log_lt_iff_lt_exp hy_pos).mpr ((inv_mul_lt_iff₀ hRprod_pos).mpr hε_small)
    linarith
  have hvol_eq : weightedSublevelVolume (fun u : ι → ℝ ↦ ∏ i : ι, |u i| ^ a i)
      (fun u : ι → ℝ ↦ ∏ i : ι, |u i| ^ b i) (Metric.ball 0 r) ε =
      ENNReal.ofReal Cr *
        Measure.pi (fun i : A ↦ unnormExpMeasure (rate i))
          {s : A → ℝ | -Real.log y < ∑ i, s i} := by
    rw [weightedSublevelVolume_ball_eq_pos_orthant a b hr ε,
      pos_orthant_lintegral_eq_pi_exp a b hr hε, ← mul_assoc]
    congr 1
    have h2pow : ((2 : ℝ≥0∞) ^ Fintype.card ι) = ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [h2pow, ← ENNReal.ofReal_mul (pow_nonneg (by norm_num) _)]
  have hexp_y : (-Real.log y) ^ (m - 1) * Real.exp (-lam * (-Real.log y)) =
      y ^ lam * (-Real.log y) ^ (m - 1) := by
    rw [Real.rpow_def_of_pos hy_pos, mul_comm]
    congr 2; ring
  have ⟨hlow, hhi⟩ :=
    pi_unnormExpMeasure_mixed_tail_bounds hlam_pos hle_rate hatt hM_card hT_ge
  rw [hvol_eq]
  constructor
  · calc ENNReal.ofReal (c₁ * ((Rprod⁻¹) ^ lam / 2) * (ε ^ lam * (-Real.log ε) ^ (m - 1)))
        = ENNReal.ofReal (c₁ * (((Rprod⁻¹) ^ lam / 2) * (ε ^ lam * (-Real.log ε) ^ (m - 1)))) := by
          rw [mul_assoc]
      _ ≤ ENNReal.ofReal (c₁ * (y ^ lam * (-Real.log y) ^ (m - 1))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hscl hc₁_pos.le)
      _ = ENNReal.ofReal Cr * ENNReal.ofReal (k₁ *
            ((-Real.log y) ^ (m - 1) * Real.exp (-lam * (-Real.log y)))) := by
          rw [← ENNReal.ofReal_mul hCr_pos.le, hexp_y, mul_assoc]
      _ ≤ ENNReal.ofReal Cr *
            Measure.pi (fun i : A ↦ unnormExpMeasure (rate i))
              {s : A → ℝ | -Real.log y < ∑ i, s i} :=
          mul_le_mul_right hlow _
  · calc ENNReal.ofReal Cr *
            Measure.pi (fun i : A ↦ unnormExpMeasure (rate i))
              {s : A → ℝ | -Real.log y < ∑ i, s i}
        ≤ ENNReal.ofReal Cr * ENNReal.ofReal (k₂ *
            ((-Real.log y) ^ (m - 1) * Real.exp (-lam * (-Real.log y)))) :=
          mul_le_mul_right hhi _
      _ = ENNReal.ofReal (c₂ * (y ^ lam * (-Real.log y) ^ (m - 1))) := by
          rw [← ENNReal.ofReal_mul hCr_pos.le, hexp_y, ← mul_assoc Cr k₂]
      _ ≤ ENNReal.ofReal (c₂ * (2 * (Rprod⁻¹) ^ lam * (ε ^ lam * (-Real.log ε) ^ (m - 1)))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsch hc₂_pos.le)
      _ = ENNReal.ofReal (c₂ * (2 * (Rprod⁻¹) ^ lam) * (ε ^ lam * (-Real.log ε) ^ (m - 1))) := by
          rw [← mul_assoc c₂]

/-- Unweighted `d`-dimensional normal-crossing monomial RLCT theorem (`b = 0`). -/
theorem hasLocalRLCTAt_abs_monomial {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (ha : ∃ i, a i ≠ 0) :
    HasLocalRLCTAt (fun u : ι → ℝ ↦ ∏ i : ι, |u i| ^ a i)
      0 (monomialRLCT a 0) (monomialMultiplicity a 0) := by
  rw [hasLocalRLCTAt_def]
  simpa using hasWeightedLocalRLCTAt_abs_monomial a 0 ha

/-- Weighted local RLCT of a normal-crossing product with continuous nonvanishing units `η, η'`
near `0`. -/
theorem hasWeightedLocalRLCTAt_normalCrossing {ι : Type*} [Fintype ι]
    {f w : (ι → ℝ) → ℝ} (a b : ι → ℕ) (ha : ∃ i, a i ≠ 0) {η η' : (ι → ℝ) → ℝ}
    (hf : f =ᶠ[𝓝 0] fun u : ι → ℝ ↦ |η u| * ∏ i : ι, |u i| ^ a i)
    (hw : w =ᶠ[𝓝 0] fun u : ι → ℝ ↦ |η' u| * ∏ i : ι, |u i| ^ b i)
    (hη_cont : ContinuousAt η 0) (hη_ne : η 0 ≠ 0)
    (hη'_cont : ContinuousAt η' 0) (hη'_ne : η' 0 ≠ 0) :
    HasWeightedLocalRLCTAt f w 0 (monomialRLCT a b) (monomialMultiplicity a b) := by
  have hf_eq : LocalAsympEquivAt f (fun u : ι → ℝ ↦ ∏ i : ι, |u i| ^ a i) 0 :=
    (localAsympEquivAt_of_eventuallyEq hf).trans
      (localAsympEquivAt_mul_left_of_continuousAt_pos (continuous_abs.continuousAt.comp hη_cont)
        (abs_pos.mpr hη_ne) (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by
          positivity))
  have hw_eq : LocalAsympEquivAt w (fun u : ι → ℝ ↦ ∏ i : ι, |u i| ^ b i) 0 :=
    (localAsympEquivAt_of_eventuallyEq hw).trans
      (localAsympEquivAt_mul_left_of_continuousAt_pos (continuous_abs.continuousAt.comp hη'_cont)
        (abs_pos.mpr hη'_ne) (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by
          positivity))
  exact (hasWeightedLocalRLCTAt_abs_monomial a b ha).congr_asympEquiv hf_eq hw_eq

end NormalCrossingMonomialProof

/-! ### Watanabe lexicographic order and finite-sum / finite-union dominance -/

section WatanabeOrder

/-- Strict Watanabe lexicographic order on RLCT-multiplicity pairs `(lam, m) ∈ ℝ × ℕ`:
`p ≺ q` means `p.1 < q.1` or (`p.1 = q.1` and `q.2 < p.2`), so that Watanabe-smaller pairs
asymptotically dominate `ε ^ lam * (-log ε) ^ (m - 1)` as `ε → 0⁺`. -/
def watanabeLT (p q : ℝ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ q.2 < p.2)

/-- Definitional unfolding of `watanabeLT`. -/
lemma watanabeLT_def (p q : ℝ × ℕ) :
    watanabeLT p q = (p.1 < q.1 ∨ (p.1 = q.1 ∧ q.2 < p.2)) := by rfl

/-- Characterization of `watanabeLT`. -/
@[simp, grind =]
theorem watanabeLT_iff {p q : ℝ × ℕ} :
    watanabeLT p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ q.2 < p.2) := Iff.rfl

/-- `watanabeLT` is irreflexive. -/
theorem watanabeLT_irrefl (p : ℝ × ℕ) : ¬ watanabeLT p p := by
  simp [watanabeLT_iff]

/-- `watanabeLT` is asymmetric. -/
theorem watanabeLT_asymm {p q : ℝ × ℕ} (h : watanabeLT p q) : ¬ watanabeLT q p := by
  rcases h with hlt | ⟨heq, hm⟩
  · rintro (hlt' | ⟨heq', _⟩) <;> linarith
  · rintro (hlt' | ⟨_, hm'⟩)
    · linarith
    · omega

/-- `watanabeLT` is transitive. -/
theorem watanabeLT_trans {p q r : ℝ × ℕ} (h₁ : watanabeLT p q) (h₂ : watanabeLT q r) :
    watanabeLT p r := by
  rcases h₁ with hlt₁ | ⟨heq₁, hm₁⟩ <;> rcases h₂ with hlt₂ | ⟨heq₂, hm₂⟩
  · exact Or.inl (hlt₁.trans hlt₂)
  · exact Or.inl (heq₂ ▸ hlt₁)
  · exact Or.inl (heq₁.symm ▸ hlt₂)
  · exact Or.inr ⟨heq₁.trans heq₂, hm₂.trans hm₁⟩

/-- Trichotomy of `watanabeLT` on `ℝ × ℕ`. -/
theorem watanabeLT_trichotomous (p q : ℝ × ℕ) :
    watanabeLT p q ∨ p = q ∨ watanabeLT q p := by
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy p.2 q.2 with hm | hmeq | hmgt
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hm⟩))
    · exact Or.inr (Or.inl (Prod.ext heq hmeq))
    · exact Or.inl (Or.inr ⟨heq, hmgt⟩)
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Weak Watanabe lexicographic order on `ℝ × ℕ`: `watanabeLE p q` iff `p = q` or `watanabeLT p q`.
-/
def watanabeLE (p q : ℝ × ℕ) : Prop :=
  p = q ∨ watanabeLT p q

/-- Definitional unfolding of `watanabeLE`. -/
lemma watanabeLE_def (p q : ℝ × ℕ) :
    watanabeLE p q = (p = q ∨ watanabeLT p q) := by rfl

/-- Componentwise characterization of `watanabeLE`. -/
@[simp, grind =]
theorem watanabeLE_iff {p q : ℝ × ℕ} :
    watanabeLE p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ q.2 ≤ p.2) := by
  constructor
  · rintro (rfl | hlt | ⟨heq, hm⟩)
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hm.le⟩
  · rintro (hlt | ⟨heq, hm⟩)
    · exact Or.inr (Or.inl hlt)
    · rcases eq_or_lt_of_le hm with hmeq | hmlt
      · exact Or.inl (Prod.ext heq hmeq.symm)
      · exact Or.inr (Or.inr ⟨heq, hmlt⟩)

/-- `watanabeLE` is reflexive. -/
theorem watanabeLE_refl (p : ℝ × ℕ) : watanabeLE p p := Or.inl rfl

/-- `watanabeLE` is antisymmetric. -/
theorem watanabeLE_antisymm {p q : ℝ × ℕ} (h₁ : watanabeLE p q) (h₂ : watanabeLE q p) :
    p = q := by
  rcases h₁ with rfl | hlt₁
  · rfl
  · rcases h₂ with rfl | hlt₂
    · rfl
    · exact absurd hlt₂ (watanabeLT_asymm hlt₁)

/-- `watanabeLE` is transitive. -/
theorem watanabeLE_trans {p q r : ℝ × ℕ} (h₁ : watanabeLE p q) (h₂ : watanabeLE q r) :
    watanabeLE p r := by
  rcases h₁ with rfl | hlt₁
  · exact h₂
  · rcases h₂ with rfl | hlt₂
    · exact Or.inr hlt₁
    · exact Or.inr (watanabeLT_trans hlt₁ hlt₂)

/-- `watanabeLE` is total on `ℝ × ℕ`. -/
theorem watanabeLE_total (p q : ℝ × ℕ) : watanabeLE p q ∨ watanabeLE q p := by
  rcases watanabeLT_trichotomous p q with h | rfl | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr h)

/-- Relation between strict and weak Watanabe orders. -/
theorem watanabeLT_iff_le_not_le {p q : ℝ × ℕ} :
    watanabeLT p q ↔ watanabeLE p q ∧ ¬ watanabeLE q p := by
  constructor
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro (rfl | h')
    · exact watanabeLT_irrefl _ h
    · exact watanabeLT_asymm h h'
  · rintro ⟨rfl | h, hnot⟩
    · exact absurd (watanabeLE_refl _) hnot
    · exact h

/-- Every nonempty finite indexed family in `ℝ × ℕ` attains a `watanabeLE`-minimum. -/
theorem exists_watanabeLE_min {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ × ℕ) :
    ∃ i ∈ s, ∀ j ∈ s, watanabeLE (f i) (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Finset.mem_singleton_self a, fun j hj ↦ by
        rw [Finset.mem_singleton.mp hj]; exact watanabeLE_refl _⟩
    · obtain ⟨i, hi, hmin⟩ := ih ht
      rcases watanabeLE_total (f a) (f i) with hle | hle
      · refine ⟨a, Finset.mem_insert_self a t, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjt
        · exact watanabeLE_refl _
        · exact watanabeLE_trans hle (hmin j hjt)
      · refine ⟨i, Finset.mem_insert_of_mem hi, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjt
        · exact hle
        · exact hmin j hjt

/-- Asymptotic dominance along the Watanabe order: if `watanabeLE p q`, then
`ε ^ q.1 * (-log ε) ^ (q.2 - 1) ≤ ε ^ p.1 * (-log ε) ^ (p.2 - 1)` eventually as `ε → 0⁺`. -/
theorem eventually_rpow_neg_log_pow_le_of_watanabeLE {p q : ℝ × ℕ} (h : watanabeLE p q) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ε ^ q.1 * (-Real.log ε) ^ (q.2 - 1) ≤ ε ^ p.1 * (-Real.log ε) ^ (p.2 - 1) := by
  have hge1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (1 : ℝ) ≤ -Real.log ε :=
    (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually
      (Filter.eventually_ge_atTop 1)
  rcases watanabeLE_iff.mp h with hlt | ⟨heq, hm⟩
  · have hle1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ^ (q.1 - p.1) * (-Real.log ε) ^ (q.2 - 1) ≤ 1 :=
      ((tendsto_rpow_mul_neg_log_pow_nhdsGT_zero (sub_pos.mpr hlt) (q.2 - 1)).eventually
        (Iio_mem_nhds one_pos)).mono fun _ hx ↦ hx.le
    filter_upwards [self_mem_nhdsWithin, hge1, hle1] with ε (hε : (0 : ℝ) < ε) hlog h1
    have hrpow_pos : 0 < ε ^ p.1 := Real.rpow_pos_of_pos hε p.1
    calc ε ^ q.1 * (-Real.log ε) ^ (q.2 - 1)
        = ε ^ p.1 * (ε ^ (q.1 - p.1) * (-Real.log ε) ^ (q.2 - 1)) := by
          rw [← mul_assoc, ← Real.rpow_add hε, add_sub_cancel]
      _ ≤ ε ^ p.1 * 1 := mul_le_mul_of_nonneg_left h1 hrpow_pos.le
      _ ≤ ε ^ p.1 * (-Real.log ε) ^ (p.2 - 1) :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hlog) hrpow_pos.le
  · filter_upwards [self_mem_nhdsWithin, hge1] with ε (hε : (0 : ℝ) < ε) hlog
    rw [heq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (Nat.sub_le_sub_right hm 1))
      (Real.rpow_pos_of_pos hε q.1).le

/-- Finite-sum asymptotic dominance: if each term `V j ε` (`j ∈ s`) has two-sided order
`Θ(ε ^ (p j).1 * (-log ε) ^ ((p j).2 - 1))` as `ε → 0⁺`, and `(lam, m)` is the Watanabe-minimal
pair among `{p j | j ∈ s}`, then `∑ j ∈ s, V j ε` has exact two-sided order
`Θ(ε ^ lam * (-log ε) ^ (m - 1))`. -/
theorem watanabe_sum_bounds {α : Type*} (s : Finset α) (V : α → ℝ → ℝ≥0∞)
    (p : α → ℝ × ℕ) {lam : ℝ} {m : ℕ}
    (hmin_mem : ∃ j₀ ∈ s, p j₀ = (lam, m))
    (hmin_le : ∀ j ∈ s, watanabeLE (lam, m) (p j))
    (hV : ∀ j ∈ s, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal (c * (ε ^ (p j).1 * (-Real.log ε) ^ ((p j).2 - 1))) ≤ V j ε ∧
        V j ε ≤ ENNReal.ofReal (C * (ε ^ (p j).1 * (-Real.log ε) ^ ((p j).2 - 1)))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal (c * (ε ^ lam * (-Real.log ε) ^ (m - 1))) ≤ ∑ j ∈ s, V j ε ∧
        ∑ j ∈ s, V j ε ≤ ENNReal.ofReal (C * (ε ^ lam * (-Real.log ε) ^ (m - 1))) := by
  classical
  rcases hmin_mem with ⟨j₀, hj₀, hp₀⟩
  rcases hV j₀ hj₀ with ⟨c₀, _, hc₀, _, hV₀⟩
  have hchoice : ∀ j : α, ∃ C : ℝ, 0 < C ∧ (j ∈ s →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        V j ε ≤ ENNReal.ofReal (C * (ε ^ (p j).1 * (-Real.log ε) ^ ((p j).2 - 1)))) := fun j ↦ by
    by_cases hj : j ∈ s
    · rcases hV j hj with ⟨_, C, _, hC, hVj⟩; exact ⟨C, hC, fun _ ↦ hVj.mono fun _ h ↦ h.2⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hj⟩
  choose C hC_pos hC_ev using hchoice
  have hall_hi : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ j ∈ s,
      V j ε ≤ ENNReal.ofReal (C j * (ε ^ lam * (-Real.log ε) ^ (m - 1))) := by
    rw [Filter.eventually_all_finset]
    intro j hj
    filter_upwards [hC_ev j hj, eventually_rpow_neg_log_pow_le_of_watanabeLE (hmin_le j hj)] with
      ε hVj hdom
    exact hVj.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdom (hC_pos j).le))
  have hlt1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)
  refine ⟨c₀, ∑ j ∈ s, C j, hc₀, Finset.sum_pos (fun j _ ↦ hC_pos j) ⟨j₀, hj₀⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hlt1, hV₀, hall_hi] with
    ε (hε0 : (0 : ℝ) < ε) hε1 hlow hhi
  have hscale_nn : 0 ≤ ε ^ lam * (-Real.log ε) ^ (m - 1) :=
    (rpow_mul_neg_log_pow_pos hε0 hε1).le
  constructor
  · have hlow' : ENNReal.ofReal (c₀ * (ε ^ lam * (-Real.log ε) ^ (m - 1))) ≤ V j₀ ε := by
      simpa [hp₀] using hlow.1
    exact hlow'.trans (Finset.single_le_sum (f := fun j ↦ V j ε) (fun _ _ ↦ zero_le) hj₀)
  · calc ∑ j ∈ s, V j ε
        ≤ ∑ j ∈ s, ENNReal.ofReal (C j * (ε ^ lam * (-Real.log ε) ^ (m - 1))) :=
          Finset.sum_le_sum hhi
      _ = ENNReal.ofReal (∑ j ∈ s, C j * (ε ^ lam * (-Real.log ε) ^ (m - 1))) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hC_pos j).le hscale_nn).symm
      _ = ENNReal.ofReal ((∑ j ∈ s, C j) * (ε ^ lam * (-Real.log ε) ^ (m - 1))) := by
          rw [Finset.sum_mul]

/-- Almost-everywhere equal domains have identical weighted sublevel volumes. -/
theorem weightedSublevelVolume_congr_ae {ι : Type*} [Fintype ι]
    {K w : (ι → ℝ) → ℝ} {U V : Set (ι → ℝ)} (hUV : U =ᵐ[volume] V) (ε : ℝ) :
    weightedSublevelVolume K w U ε = weightedSublevelVolume K w V ε := by
  rw [weightedSublevelVolume_def, weightedSublevelVolume_def]
  have hsub : {x ∈ U | K x < ε} =ᵐ[volume] {x ∈ V | K x < ε} := by
    rw [ae_eq_set] at hUV ⊢
    refine ⟨measure_mono_null (fun x hx ↦ ?_) hUV.1, measure_mono_null (fun x hx ↦ ?_) hUV.2⟩
    · exact ⟨hx.1.1, fun hxV ↦ hx.2 ⟨hxV, hx.1.2⟩⟩
    · exact ⟨hx.1.1, fun hxU ↦ hx.2 ⟨hxU, hx.1.2⟩⟩
  rw [Measure.restrict_congr_set hsub]

private lemma weightedSublevelVolume_biUnion_le {ι α : Type*} [Fintype ι]
    (K w : (ι → ℝ) → ℝ) (s : Finset α) (U : α → Set (ι → ℝ)) (ε : ℝ) :
    weightedSublevelVolume K w (⋃ j ∈ s, U j) ε ≤
      ∑ j ∈ s, weightedSublevelVolume K w (U j) ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedSublevelVolume_def]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hun : {x ∈ ⋃ j ∈ insert a t, U j | K x < ε} =
        {x ∈ U a | K x < ε} ∪ {x ∈ ⋃ j ∈ t, U j | K x < ε} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_insert, mem_union]
      constructor
      · rintro ⟨⟨j, rfl | hjt, hxj⟩, hxK⟩
        · exact Or.inl ⟨hxj, hxK⟩
        · exact Or.inr ⟨⟨j, hjt, hxj⟩, hxK⟩
      · rintro (⟨hxa, hxK⟩ | ⟨⟨j, hjt, hxj⟩, hxK⟩)
        · exact ⟨⟨a, Or.inl rfl, hxa⟩, hxK⟩
        · exact ⟨⟨j, Or.inr hjt, hxj⟩, hxK⟩
    rw [weightedSublevelVolume_def, hun]
    refine (lintegral_union_le _ _ _).trans ?_
    rw [← weightedSublevelVolume_def, ← weightedSublevelVolume_def]
    exact add_le_add le_rfl ih

/-- Two-sided sublevel volume bounds on a finite union `⋃ j ∈ s, U j` from two-sided bounds on
each piece `U j`. -/
theorem weightedSublevelVolume_biUnion_bounds {ι α : Type*} [Fintype ι]
    {K w : (ι → ℝ) → ℝ} (s : Finset α) (U : α → Set (ι → ℝ))
    (p : α → ℝ × ℕ) {lam : ℝ} {m : ℕ}
    (hmin_mem : ∃ j₀ ∈ s, p j₀ = (lam, m))
    (hmin_le : ∀ j ∈ s, watanabeLE (lam, m) (p j))
    (hU : ∀ j ∈ s, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal (c * (ε ^ (p j).1 * (-Real.log ε) ^ ((p j).2 - 1))) ≤
          weightedSublevelVolume K w (U j) ε ∧
        weightedSublevelVolume K w (U j) ε ≤
          ENNReal.ofReal (C * (ε ^ (p j).1 * (-Real.log ε) ^ ((p j).2 - 1)))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal (c * (ε ^ lam * (-Real.log ε) ^ (m - 1))) ≤
          weightedSublevelVolume K w (⋃ j ∈ s, U j) ε ∧
        weightedSublevelVolume K w (⋃ j ∈ s, U j) ε ≤
          ENNReal.ofReal (C * (ε ^ lam * (-Real.log ε) ^ (m - 1))) := by
  classical
  rcases hmin_mem with ⟨j₀, hj₀, hp₀⟩
  rcases hU j₀ hj₀ with ⟨c₀, _, hc₀, _, hU₀⟩
  rcases watanabe_sum_bounds s (fun j ε ↦ weightedSublevelVolume K w (U j) ε) p
    ⟨j₀, hj₀, hp₀⟩ hmin_le hU with ⟨_, C, _, hC, hsum⟩
  refine ⟨c₀, C, hc₀, hC, ?_⟩
  filter_upwards [hU₀, hsum] with ε hlow hhi
  constructor
  · have hlow' : ENNReal.ofReal (c₀ * (ε ^ lam * (-Real.log ε) ^ (m - 1))) ≤
        weightedSublevelVolume K w (U j₀) ε := by simpa [hp₀] using hlow.1
    exact hlow'.trans (weightedSublevelVolume_mono_set (Set.subset_biUnion_of_mem hj₀) ε)
  · exact (weightedSublevelVolume_biUnion_le K w s U ε).trans hhi.2

/-- Local RLCT criterion from finite (almost-everywhere) covers of small `L∞`-balls around `x₀`:
if on every ball `Metric.ball x₀ r` (`0 < r ≤ r₀`), the ball agrees almost everywhere with a
finite union `⋃ j ∈ s, U j` whose pieces have weighted sublevel volume asymptotics governed by a
Watanabe-minimal pair `(lam, m)`, then `HasWeightedLocalRLCTAt K w x₀ lam m`. -/
theorem hasWeightedLocalRLCTAt_of_finiteUnion_sublevelVolume {ι α : Type*} [Fintype ι]
    {K w : (ι → ℝ) → ℝ} {x₀ : ι → ℝ} {lam : ℝ} {m : ℕ}
    (hlam : 0 ≤ lam) (hm : 1 ≤ m) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcover : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ (s : Finset α) (U : α → Set (ι → ℝ)) (p : α → ℝ × ℕ),
        (⋃ j ∈ s, U j) =ᵐ[volume] Metric.ball x₀ r ∧
        (∃ j₀ ∈ s, p j₀ = (lam, m)) ∧
        (∀ j ∈ s, watanabeLE (lam, m) (p j)) ∧
        (∀ j ∈ s, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
            ENNReal.ofReal (c * (ε ^ (p j).1 * (-Real.log ε) ^ ((p j).2 - 1))) ≤
              weightedSublevelVolume K w (U j) ε ∧
            weightedSublevelVolume K w (U j) ε ≤
              ENNReal.ofReal (C * (ε ^ (p j).1 * (-Real.log ε) ^ ((p j).2 - 1))))) :
    HasWeightedLocalRLCTAt K w x₀ lam m := by
  refine hasWeightedLocalRLCTAt_of_ball hlam hm hr₀ fun r hr hrr₀ ↦ ?_
  rcases hcover r hr hrr₀ with ⟨s, U, p, hae, hmin_mem, hmin_le, hU⟩
  rcases weightedSublevelVolume_biUnion_bounds s U p hmin_mem hmin_le hU with ⟨c, C, hc, hC, hb⟩
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [hb] with ε hε
  rwa [weightedSublevelVolume_congr_ae hae ε] at hε

end WatanabeOrder

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete mixed-exponent witness on `Fin 3 → ℝ`: `a = ![1, 2, 2]` with trivial weight
`b = ![0, 0, 0]` has weighted local RLCT `(1 / 2, 2)` at `0`, and does not have `(1 / 2, 1)`. -/
theorem exists_hasWeightedLocalRLCTAt_abs_monomial_fin3 :
    HasWeightedLocalRLCTAt
        (fun u : Fin 3 → ℝ ↦ ∏ i : Fin 3, |u i| ^ (![1, 2, 2] i))
        (fun u : Fin 3 → ℝ ↦ ∏ i : Fin 3, |u i| ^ (![0, 0, 0] i)) 0 (1 / 2) 2 ∧
      ¬ HasWeightedLocalRLCTAt
        (fun u : Fin 3 → ℝ ↦ ∏ i : Fin 3, |u i| ^ (![1, 2, 2] i))
        (fun u : Fin 3 → ℝ ↦ ∏ i : Fin 3, |u i| ^ (![0, 0, 0] i)) 0 (1 / 2) 1 := by
  classical
  let a : Fin 3 → ℕ := ![1, 2, 2]
  let b : Fin 3 → ℕ := ![0, 0, 0]
  have ha : ∃ i : Fin 3, a i ≠ 0 := ⟨0, by decide⟩
  have hrlct : monomialRLCT a b = 1 / 2 := by
    refine le_antisymm ?_ (le_monomialRLCT ha fun i _ ↦ ?_)
    · simpa [a, b, monomialRatio_def] using
        monomialRLCT_le (a := a) (b := b) (i := (1 : Fin 3)) (by decide)
    · fin_cases i <;> norm_num [a, b, monomialRatio_def]
  have hmult : monomialMultiplicity a b = 2 := by
    rw [monomialMultiplicity_eq_card_filter]
    have hset : (Finset.univ.filter fun i : Fin 3 ↦
        a i ≠ 0 ∧ monomialRatio a b i = monomialRLCT a b) = {(1 : Fin 3), 2} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hrlct, monomialRatio_def]
      fin_cases i <;> norm_num [a, b]
    rw [hset]; decide
  have hmain := hasWeightedLocalRLCTAt_abs_monomial a b ha
  rw [hrlct, hmult] at hmain
  refine ⟨hmain, fun hbad ↦ ?_⟩
  have := (hmain.unique hbad).2; omega

/-- Concrete weighted witness on `Fin 2 → ℝ` with nontrivial Jacobian exponent:
`a = ![2, 1]` and `b = ![2, 0]` have coordinate ratios `3 / 2` and `1`, giving weighted local RLCT
`(1, 1)` at `0`, and excluding `(3 / 2, 1)` and `(1, 2)`. -/
theorem exists_hasWeightedLocalRLCTAt_abs_monomial_weighted_fin2 :
    HasWeightedLocalRLCTAt
        (fun u : Fin 2 → ℝ ↦ ∏ i : Fin 2, |u i| ^ (![2, 1] i))
        (fun u : Fin 2 → ℝ ↦ ∏ i : Fin 2, |u i| ^ (![2, 0] i)) 0 1 1 ∧
      ¬ HasWeightedLocalRLCTAt
        (fun u : Fin 2 → ℝ ↦ ∏ i : Fin 2, |u i| ^ (![2, 1] i))
        (fun u : Fin 2 → ℝ ↦ ∏ i : Fin 2, |u i| ^ (![2, 0] i)) 0 (3 / 2) 1 ∧
      ¬ HasWeightedLocalRLCTAt
        (fun u : Fin 2 → ℝ ↦ ∏ i : Fin 2, |u i| ^ (![2, 1] i))
        (fun u : Fin 2 → ℝ ↦ ∏ i : Fin 2, |u i| ^ (![2, 0] i)) 0 1 2 := by
  classical
  let a : Fin 2 → ℕ := ![2, 1]
  let b : Fin 2 → ℕ := ![2, 0]
  have ha : ∃ i : Fin 2, a i ≠ 0 := ⟨0, by decide⟩
  have hrlct : monomialRLCT a b = 1 := by
    refine le_antisymm ?_ (le_monomialRLCT ha fun i _ ↦ ?_)
    · simpa [a, b, monomialRatio_def] using
        monomialRLCT_le (a := a) (b := b) (i := (1 : Fin 2)) (by decide)
    · fin_cases i <;> norm_num [a, b, monomialRatio_def]
  have hmult : monomialMultiplicity a b = 1 := by
    rw [monomialMultiplicity_eq_card_filter]
    have hset : (Finset.univ.filter fun i : Fin 2 ↦
        a i ≠ 0 ∧ monomialRatio a b i = monomialRLCT a b) = {(1 : Fin 2)} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hrlct,
        monomialRatio_def]
      fin_cases i <;> norm_num [a, b]
    rw [hset]; decide
  have hmain := hasWeightedLocalRLCTAt_abs_monomial a b ha
  rw [hrlct, hmult] at hmain
  refine ⟨hmain, fun hbad₁ ↦ ?_, fun hbad₂ ↦ ?_⟩
  · have := (hmain.unique hbad₁).1; norm_num at this
  · have := (hmain.unique hbad₂).2; omega

end Witnesses

end PaperLib.ProbabilityTheory
