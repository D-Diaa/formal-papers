module

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import PaperLib.Statistics.InferentialModel.Possibility
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

/-!
# Possibilistic Credal Sets, No-Sure-Loss Coherence, and Probability-to-Possibility Transforms

This module develops the imprecise-probabilistic and decision-theoretic calculus of possibility
contours and induced capacities on general measurable spaces:

1. **Conjugate necessity measures**: `ProbabilityTheory.conjugateNecessity`
   ($\mathrm{Nec}_\pi(A) = 1 - \Pi(A^c)$), monotonicity, binary intersection minitivity, dominance
   $\mathrm{Nec}_\pi(A) \le \Pi(A)$ under a possibility contour, and lower bounds (with exact
   attainment criteria) on strong and weak upper $\alpha$-cuts.
2. **Possibilistic credal sets and universal non-emptiness**:
   `ProbabilityTheory.possibilisticCredalSet`, conjugate lower-probability duality, convexity under
   measure mixtures, Dirac membership at contour maximizers, and `(possibilisticCredalSet
   π).Nonempty ↔ IsPossibilityContour π` proved without measurability or attainment assumptions via
   a telescoping countable Dirac mixture.
3. **Alpha-cut credal characterizations and Walley no-sure-loss coherence**:
   equivalence of credal membership with strong-cut and weak-cut confidence bounds for measurable
   contours, and existence of nonnegative and strictly positive outcomes for finite indicator
   portfolios (`ProbabilityTheory.portfolioNetPayoff`).
4. **Probability-to-possibility transform and Gaussian possibility contours**:
   `ProbabilityTheory.probToPossTransform`, self-membership, contour normality, comonotone credal
   minimality, a univariate Gaussian counterexample without comonotonicity, and
   `ProbabilityTheory.gaussianPossibilityContour` with its central chi-squared survival formula.

## Main declarations

- `ProbabilityTheory.conjugateNecessity`, `ProbabilityTheory.conjugateNecessity_inter`,
  `ProbabilityTheory.conjugateNecessity_le_possibilityMeasure`,
  `ProbabilityTheory.one_sub_le_conjugateNecessity_strongCut`,
  `ProbabilityTheory.one_sub_le_conjugateNecessity_weakCut`.
- `ProbabilityTheory.possibilisticCredalSet`, `ProbabilityTheory.convex_possibilisticCredalSet`,
  `ProbabilityTheory.dirac_mem_possibilisticCredalSet`,
  `ProbabilityTheory.nonempty_possibilisticCredalSet_iff_isPossibilityContour`,
  `ProbabilityTheory.mem_possibilisticCredalSet_iff_strongCut`,
  `ProbabilityTheory.mem_possibilisticCredalSet_iff_weakCut`.
- `ProbabilityTheory.portfolioNetPayoff`,
  `ProbabilityTheory.exists_nonneg_netPayoff_of_isPossibilityContour`,
  `ProbabilityTheory.exists_pos_netPayoff_of_isPossibilityContour`.
- `ProbabilityTheory.probToPossTransform`, `ProbabilityTheory.gaussianPossibilityContour`,
  `ProbabilityTheory.self_mem_possibilisticCredalSet_probToPossTransform`,
  `ProbabilityTheory.possibilisticCredalSet_probToPossTransform_subset`,
  `ProbabilityTheory.not_forall_possibilisticCredalSet_probToPossTransform_subset_gaussian`,
  `ProbabilityTheory.gaussianPossibilityContour_eq_one_sub_cdf_chiSquared`.
-/

public section
noncomputable section
namespace ProbabilityTheory
open Filter MeasureTheory Set
open scoped ENNReal Topology RealInnerProductSpace

/-! ### 1. Conjugate Necessity Measure and Level-Cut Bounds -/

section NecessityMeasure
variable {Θ : Type*}

/-- The conjugate necessity measure $\mathrm{Nec}_\pi(A) = 1 - \Pi(A^c)$ induced by a contour
$\pi : \Theta \to \mathbb{R}$ via `ProbabilityTheory.possibilityMeasure`. -/
def conjugateNecessity (π : Θ → ℝ) (A : Set Θ) : ℝ := 1 - possibilityMeasure π Aᶜ

lemma conjugateNecessity_def (π : Θ → ℝ) (A : Set Θ) :
    conjugateNecessity π A = 1 - possibilityMeasure π Aᶜ := by rfl

@[simp, grind =] lemma conjugateNecessity_apply (π : Θ → ℝ) (A : Set Θ) :
    conjugateNecessity π A = 1 - possibilityMeasure π Aᶜ := by rfl

lemma conjugateNecessity_compl (π : Θ → ℝ) (A : Set Θ) :
    conjugateNecessity π Aᶜ = 1 - possibilityMeasure π A := by simp

/-- The necessity measure of the full space equals $1$. -/
theorem conjugateNecessity_univ (π : Θ → ℝ) : conjugateNecessity π univ = 1 := by simp

/-- Under a possibility contour, the necessity measure of the empty set vanishes. -/
theorem conjugateNecessity_empty {π : Θ → ℝ} (h : IsPossibilityContour π) :
    conjugateNecessity π ∅ = 0 := by
  rw [conjugateNecessity_apply, compl_empty, possibilityMeasure_univ h, sub_self]

lemma conjugateNecessity_nonneg {π : Θ → ℝ} (hle : ∀ θ : Θ, π θ ≤ 1) (A : Set Θ) :
    0 ≤ conjugateNecessity π A := sub_nonneg.mpr (possibilityMeasure_le_one hle Aᶜ)

lemma conjugateNecessity_le_one {π : Θ → ℝ} (hnn : ∀ θ : Θ, 0 ≤ π θ) (A : Set Θ) :
    conjugateNecessity π A ≤ 1 := by
  rw [conjugateNecessity_apply]; linarith [possibilityMeasure_nonneg hnn Aᶜ]

/-- Inclusion monotonicity of `conjugateNecessity` for nonnegative contours bounded above on
$A^c$. -/
theorem conjugateNecessity_mono {π : Θ → ℝ} (hnn : ∀ θ : Θ, 0 ≤ π θ) {A B : Set Θ}
    (hAB : A ⊆ B) (hbdd : BddAbove (π '' Aᶜ)) : conjugateNecessity π A ≤ conjugateNecessity π B :=
  sub_le_sub_left (possibilityMeasure_mono hnn (compl_subset_compl.mpr hAB) hbdd) 1

/-- Binary minitivity of `conjugateNecessity` on $A \cap B$. -/
theorem conjugateNecessity_inter {π : Θ → ℝ} (hnn : ∀ θ : Θ, 0 ≤ π θ) {A B : Set Θ}
    (hbdd : BddAbove (π '' (Aᶜ ∪ Bᶜ))) :
    conjugateNecessity π (A ∩ B) = min (conjugateNecessity π A) (conjugateNecessity π B) := by
  rw [conjugateNecessity_apply, compl_inter, possibilityMeasure_union hnn hbdd,
    conjugateNecessity_apply, conjugateNecessity_apply]
  rcases le_total (possibilityMeasure π Aᶜ) (possibilityMeasure π Bᶜ) with hle | hle
  · rw [max_eq_right hle, min_eq_right (sub_le_sub_left hle 1)]
  · rw [max_eq_left hle, min_eq_left (sub_le_sub_left hle 1)]

/-- Under a possibility contour, the necessity measure never exceeds the possibility measure. -/
theorem conjugateNecessity_le_possibilityMeasure {π : Θ → ℝ} (h : IsPossibilityContour π)
    (A : Set Θ) : conjugateNecessity π A ≤ possibilityMeasure π A := by
  rw [conjugateNecessity_apply]; linarith [one_le_possibilityMeasure_add_compl h A]

/-- Pointwise contour monotonicity of `possibilityMeasure` when the dominating contour is
bounded. -/
theorem possibilityMeasure_mono_contour {π₁ π₂ : Θ → ℝ} (hle : ∀ θ : Θ, π₁ θ ≤ π₂ θ)
    (hbdd : BddAbove (Set.range π₂)) (A : Set Θ) :
    possibilityMeasure π₁ A ≤ possibilityMeasure π₂ A := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  · rw [possibilityMeasure_def]; refine csSup_le (hAne.image π₁) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact (hle θ).trans (apply_le_possibilityMeasure (bddAbove_image_of_bddAbove_range hbdd A) hθ)

/-- Strong upper $\alpha$-cut necessity lower bound for $\alpha \ge 0$. -/
theorem one_sub_le_conjugateNecessity_strongCut (π : Θ → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ conjugateNecessity π {θ : Θ | α < π θ} := by
  have hcompl : ({θ : Θ | α < π θ})ᶜ = {θ : Θ | π θ ≤ α} := by ext θ; simp
  rw [conjugateNecessity_apply, hcompl]
  suffices possibilityMeasure π {θ : Θ | π θ ≤ α} ≤ α by linarith
  rw [possibilityMeasure_def]; exact Real.sSup_le (by rintro _ ⟨θ, hθ, rfl⟩; exact hθ) hα

/-- Exact strong-cut necessity evaluation when $\sup\{\pi(\theta) \mid \pi(\theta) \le \alpha\} =
\alpha$. -/
theorem conjugateNecessity_strongCut_eq_one_sub {π : Θ → ℝ} {α : ℝ}
    (hsup : sSup (π '' {θ : Θ | π θ ≤ α}) = α) :
    conjugateNecessity π {θ : Θ | α < π θ} = 1 - α := by
  have hcompl : ({θ : Θ | α < π θ})ᶜ = {θ : Θ | π θ ≤ α} := by ext θ; simp
  rw [conjugateNecessity_apply, hcompl, possibilityMeasure_def, hsup]

/-- Weak upper $\alpha$-cut necessity lower bound for $\alpha \ge 0$. -/
theorem one_sub_le_conjugateNecessity_weakCut (π : Θ → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ conjugateNecessity π {θ : Θ | α ≤ π θ} := by
  have hcompl : ({θ : Θ | α ≤ π θ})ᶜ = {θ : Θ | π θ < α} := by ext θ; simp
  rw [conjugateNecessity_apply, hcompl]
  suffices possibilityMeasure π {θ : Θ | π θ < α} ≤ α by linarith
  rw [possibilityMeasure_def]; exact Real.sSup_le (by rintro _ ⟨θ, hθ, rfl⟩; exact le_of_lt hθ) hα

/-- Exact weak-cut necessity evaluation when $\sup\{\pi(\theta) \mid \pi(\theta) < \alpha\} =
\alpha$. -/
theorem conjugateNecessity_weakCut_eq_one_sub {π : Θ → ℝ} {α : ℝ}
    (hsup : sSup (π '' {θ : Θ | π θ < α}) = α) :
    conjugateNecessity π {θ : Θ | α ≤ π θ} = 1 - α := by
  have hcompl : ({θ : Θ | α ≤ π θ})ᶜ = {θ : Θ | π θ < α} := by ext θ; simp
  rw [conjugateNecessity_apply, hcompl, possibilityMeasure_def, hsup]

end NecessityMeasure

/-! ### 2. Possibilistic Credal Sets and Universal Non-Emptiness -/

section CredalSet
variable {Θ : Type*} [MeasurableSpace Θ]

/-- The possibilistic credal set $\mathcal{C}(\pi)$ consisting of all probability measures $Q$ on
$\Theta$ dominated on measurable events by `possibilityMeasure π`. -/
def possibilisticCredalSet (π : Θ → ℝ) : Set (Measure Θ) :=
  {Q : Measure Θ | IsProbabilityMeasure Q ∧
    ∀ H : Set Θ, MeasurableSet H → Q.real H ≤ possibilityMeasure π H}

lemma possibilisticCredalSet_def (π : Θ → ℝ) :
    possibilisticCredalSet π = {Q : Measure Θ | IsProbabilityMeasure Q ∧
      ∀ H : Set Θ, MeasurableSet H → Q.real H ≤ possibilityMeasure π H} := by rfl

@[simp, grind =] lemma mem_possibilisticCredalSet_iff {π : Θ → ℝ} {Q : Measure Θ} :
    Q ∈ possibilisticCredalSet π ↔ IsProbabilityMeasure Q ∧
      ∀ H : Set Θ, MeasurableSet H → Q.real H ≤ possibilityMeasure π H := by rfl

/-- Lower-probability characterization of `possibilisticCredalSet` via `conjugateNecessity π`. -/
theorem mem_possibilisticCredalSet_iff_conjugateNecessity {π : Θ → ℝ} {Q : Measure Θ} :
    Q ∈ possibilisticCredalSet π ↔ IsProbabilityMeasure Q ∧
      ∀ H : Set Θ, MeasurableSet H → conjugateNecessity π H ≤ Q.real H := by
  rw [mem_possibilisticCredalSet_iff]
  refine and_congr_right fun hQ ↦ ⟨fun hupper H hH ↦ ?_, fun hlower H hH ↦ ?_⟩
  · have hcompl := hupper Hᶜ hH.compl
    rw [probReal_compl_eq_one_sub hH] at hcompl; rw [conjugateNecessity_apply]; linarith
  · have hcompl := hlower Hᶜ hH.compl
    rw [probReal_compl_eq_one_sub hH, conjugateNecessity_compl] at hcompl; linarith

/-- Monotonicity of `possibilisticCredalSet` with respect to pointwise contour dominance. -/
theorem possibilisticCredalSet_mono {π₁ π₂ : Θ → ℝ} (hle : ∀ θ : Θ, π₁ θ ≤ π₂ θ)
    (hbdd : BddAbove (Set.range π₂)) : possibilisticCredalSet π₁ ⊆ possibilisticCredalSet π₂ :=
  fun _ ⟨hQ, hdom⟩ ↦ ⟨hQ, fun H hH ↦ (hdom H hH).trans (possibilityMeasure_mono_contour hle hbdd H)⟩

/-- Convexity of `possibilisticCredalSet` under convex combinations of measures. -/
theorem convex_possibilisticCredalSet {π : Θ → ℝ} {Q₁ Q₂ : Measure Θ}
    (hQ₁ : Q₁ ∈ possibilisticCredalSet π) (hQ₂ : Q₂ ∈ possibilisticCredalSet π)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂ ∈ possibilisticCredalSet π := by
  obtain ⟨hprob₁, hdom₁⟩ := hQ₁; obtain ⟨hprob₂, hdom₂⟩ := hQ₂
  let Q : Measure Θ := ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂
  have hprob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
  refine ⟨hprob, fun H hH ↦ ?_⟩
  have h₁ : ENNReal.ofReal a * Q₁ H ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q₁ H)
  have h₂ : ENNReal.ofReal b * Q₂ H ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q₂ H)
  have hreal : Q.real H = a * Q₁.real H + b * Q₂.real H := by
    simp only [Q, measureReal_def, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  rw [hreal]
  calc a * Q₁.real H + b * Q₂.real H
      ≤ a * possibilityMeasure π H + b * possibilityMeasure π H :=
        add_le_add (mul_le_mul_of_nonneg_left (hdom₁ H hH) ha)
          (mul_le_mul_of_nonneg_left (hdom₂ H hH) hb)
    _ = possibilityMeasure π H := by rw [← add_mul, hab, one_mul]

/-- Any point $\theta_0$ attaining $\pi(\theta_0) = 1$ on a $[0, 1]$-valued contour induces a Dirac
measure inside `possibilisticCredalSet π`. -/
theorem dirac_mem_possibilisticCredalSet {π : Θ → ℝ} {θ₀ : Θ} (h1 : π θ₀ = 1)
    (h01 : ∀ θ : Θ, 0 ≤ π θ ∧ π θ ≤ 1) : Measure.dirac θ₀ ∈ possibilisticCredalSet π := by
  refine ⟨inferInstance, fun H hH ↦ ?_⟩
  rw [measureReal_def, Measure.dirac_apply' θ₀ hH]
  by_cases hθ₀ : θ₀ ∈ H
  · rw [indicator_of_mem hθ₀, Pi.one_apply, ENNReal.toReal_one, ← h1]
    exact apply_le_possibilityMeasure ⟨1, by rintro _ ⟨θ, _, rfl⟩; exact (h01 θ).2⟩ hθ₀
  · rw [indicator_of_notMem hθ₀, ENNReal.toReal_zero]
    exact possibilityMeasure_nonneg (fun θ ↦ (h01 θ).1) H

private lemma telescoping_weight_sum :
    ∀ N : ℕ, (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) =
      1 - 1 / ((N : ℝ) + 1)
  | 0 => by simp
  | N + 1 => by rw [Finset.sum_range_succ, telescoping_weight_sum N]; push_cast; ring

private lemma hasSum_telescoping_weight :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · simp_rw [telescoping_weight_sum]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  · exact fun n ↦ sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

/-- **Universal Credal Non-Emptiness Characterization**: for any measurable space $\Theta$ and any
function $\pi : \Theta \to [0, 1]$ (with no measurability or supremum-attainment assumption on
$\pi$), `possibilisticCredalSet π` is nonempty if and only if `IsPossibilityContour π`. -/
theorem nonempty_possibilisticCredalSet_iff_isPossibilityContour {π : Θ → ℝ}
    (h01 : ∀ θ : Θ, 0 ≤ π θ ∧ π θ ≤ 1) :
    (possibilisticCredalSet π).Nonempty ↔ IsPossibilityContour π := by
  refine ⟨?_, fun hπ ↦ ?_⟩
  · rintro ⟨Q, hQ, hdom⟩
    have huniv : (1 : ℝ) ≤ possibilityMeasure π univ := by
      simpa [probReal_univ] using hdom univ MeasurableSet.univ
    have hle1 : possibilityMeasure π univ ≤ 1 := possibilityMeasure_le_one (fun θ ↦ (h01 θ).2) univ
    exact ⟨h01, by simpa [possibilityMeasure_def, image_univ] using le_antisymm hle1 huniv⟩
  · have hne : Nonempty Θ := hπ.nonempty
    have hex : ∀ n : ℕ, ∃ θ : Θ, 1 - 1 / ((n : ℝ) + 2) < π θ := fun n ↦ by
      have hlt : 1 - 1 / ((n : ℝ) + 2) < sSup (Set.range π) := by
        rw [hπ.sSup_eq_one]; have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      obtain ⟨_, ⟨θ, rfl⟩, hθ⟩ := (lt_csSup_iff hπ.bddAbove (Set.range_nonempty π)).mp hlt
      exact ⟨θ, hθ⟩
    choose θSeq hθSeq using hex
    let w : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)
    have hw_nn : ∀ n : ℕ, 0 ≤ w n := fun n ↦
      sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hw_sum : HasSum w 1 := hasSum_telescoping_weight
    let Q : Measure Θ := Measure.sum fun n : ℕ ↦ ENNReal.ofReal (w n) • Measure.dirac (θSeq n)
    have hQ_prob : IsProbabilityMeasure Q := ⟨by
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum.summable, hw_sum.tsum_eq,
        ENNReal.ofReal_one]⟩
    refine ⟨Q, hQ_prob, fun H hH ↦ ?_⟩
    classical
    let u : ℕ → ℝ := fun n ↦ if θSeq n ∈ H then w n else 0
    have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ by dsimp [u]; split_ifs <;> [exact hw_nn n; exact le_rfl]
    have hu_le : ∀ n, u n ≤ w n := fun n ↦ by dsimp [u]; split_ifs <;> [exact le_rfl; exact hw_nn n]
    have hu_sum : Summable u := Summable.of_nonneg_of_le hu_nn hu_le hw_sum.summable
    have hQ_eval : Q.real H = ∑' n : ℕ, u n := by
      rw [measureReal_def, Measure.sum_apply _ hH]
      have hterm : (fun n : ℕ ↦ (ENNReal.ofReal (w n) • Measure.dirac (θSeq n)) H) =
          fun n : ℕ ↦ ENNReal.ofReal (u n) := by
        ext n; rw [smul_apply, Measure.dirac_apply' _ hH, smul_eq_mul]
        by_cases hn : θSeq n ∈ H <;> simp [u, hn]
      rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg hu_nn hu_sum,
        ENNReal.toReal_ofReal (tsum_nonneg hu_nn)]
    rw [hQ_eval]
    let idx : Set ℕ := {n : ℕ | θSeq n ∈ H}
    rcases idx.eq_empty_or_nonempty with hidx_empty | hidx_ne
    · have hu0 : ∀ n, u n = 0 := fun n ↦ by
        have hn : θSeq n ∉ H := fun hm ↦ (hidx_empty ▸ hm : n ∈ (∅ : Set ℕ))
        simp [u, hn]
      simp_rw [hu0, tsum_zero]; exact possibilityMeasure_nonneg hπ.nonneg H
    · by_cases hbdd_idx : BddAbove idx
      · let N : ℕ := sSup idx
        have hN_mem : N ∈ idx := Nat.sSup_mem hidx_ne hbdd_idx
        have hvanish : ∀ n ∉ Finset.range (N + 1), u n = 0 := fun n hn ↦ by
          have hgt : N < n := by simpa [Finset.mem_range] using hn
          have hnot : θSeq n ∉ H := fun hm ↦ not_le_of_gt hgt (le_csSup hbdd_idx hm)
          simp [u, hnot]
        calc ∑' n : ℕ, u n = ∑ n ∈ Finset.range (N + 1), u n := tsum_eq_sum hvanish
          _ ≤ ∑ n ∈ Finset.range (N + 1), w n := Finset.sum_le_sum fun n _ ↦ hu_le n
          _ = 1 - 1 / ((N : ℝ) + 2) := by
              simpa [w, add_assoc, one_add_one_eq_two] using telescoping_weight_sum (N + 1)
          _ ≤ π (θSeq N) := le_of_lt (hθSeq N)
          _ ≤ possibilityMeasure π H :=
              apply_le_possibilityMeasure (bddAbove_image_of_bddAbove_range hπ.bddAbove H) hN_mem
      · have hsup1 : 1 ≤ possibilityMeasure π H := by
          refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
          obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
          obtain ⟨n, hn_mem, hMn⟩ := not_bddAbove_iff.mp hbdd_idx M
          have hinv_lt : 1 / ((n : ℝ) + 2) < ε := by
            have hposM : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hlt_n : 1 / ε < (n : ℝ) + 2 :=
              hM.trans (by exact_mod_cast (by omega : M < n + 2))
            exact (div_lt_iff₀ hposM).mpr (((div_lt_iff₀ hε).mp hlt_n).trans_eq (mul_comm _ _))
          have h2 : π (θSeq n) ≤ possibilityMeasure π H :=
            apply_le_possibilityMeasure (bddAbove_image_of_bddAbove_range hπ.bddAbove H) hn_mem
          linarith [hθSeq n]
        calc ∑' n : ℕ, u n ≤ ∑' n : ℕ, w n := Summable.tsum_le_tsum hu_le hu_sum hw_sum.summable
          _ = 1 := hw_sum.tsum_eq
          _ ≤ possibilityMeasure π H := hsup1

end CredalSet

/-! ### 3. Couso–Montes–Gil Alpha-Cut Characterizations and Walley No-Sure-Loss -/

section AlphaCutAndNoSureLoss

/-- **Strong Alpha-Cut Characterization of Possibilistic Credal Sets**: for any probability measure
$Q$ and measurable $[0, 1]$-valued contour $\pi$, $Q \in \mathcal{C}(\pi)$ if and only if
$1 - \alpha \le Q^{\mathrm{r}}(\{\theta \mid \alpha < \pi(\theta)\})$ for every
$\alpha \in [0, 1]$. -/
theorem mem_possibilisticCredalSet_iff_strongCut {Θ : Type*} [MeasurableSpace Θ]
    {π : Θ → ℝ} (hπ : Measurable π) (h01 : ∀ θ : Θ, 0 ≤ π θ ∧ π θ ≤ 1)
    {Q : Measure Θ} [IsProbabilityMeasure Q] :
    Q ∈ possibilisticCredalSet π ↔
      ∀ α ∈ Icc (0 : ℝ) 1, 1 - α ≤ Q.real {θ : Θ | α < π θ} := by
  refine ⟨fun hQ α hα ↦ ?_, fun hcut ↦ ⟨inferInstance, fun H hH ↦ ?_⟩⟩
  · have hm : MeasurableSet {θ : Θ | α < π θ} := measurableSet_Ioi.preimage hπ
    exact (one_sub_le_conjugateNecessity_strongCut π hα.1).trans
      ((mem_possibilisticCredalSet_iff_conjugateNecessity.mp hQ).2 _ hm)
  · let β : ℝ := possibilityMeasure π H
    have hβ : β ∈ Icc (0 : ℝ) 1 :=
      ⟨possibilityMeasure_nonneg (fun θ ↦ (h01 θ).1) H,
        possibilityMeasure_le_one (fun θ ↦ (h01 θ).2) H⟩
    have hsub : {θ : Θ | β < π θ} ⊆ Hᶜ := fun θ hθ hmem ↦
      not_lt_of_ge
        (apply_le_possibilityMeasure ⟨1, by rintro _ ⟨ϑ, _, rfl⟩; exact (h01 ϑ).2⟩ hmem) hθ
    have hle : 1 - β ≤ Q.real Hᶜ := (hcut β hβ).trans (measureReal_mono hsub)
    rw [probReal_compl_eq_one_sub hH] at hle; linarith

/-- **Weak Alpha-Cut Characterization of Possibilistic Credal Sets**: for any probability measure
$Q$ and measurable $[0, 1]$-valued contour $\pi$, $Q \in \mathcal{C}(\pi)$ if and only if
$1 - \alpha \le Q^{\mathrm{r}}(\{\theta \mid \alpha \le \pi(\theta)\})$ for every
$\alpha \in [0, 1]$. -/
theorem mem_possibilisticCredalSet_iff_weakCut {Θ : Type*} [MeasurableSpace Θ]
    {π : Θ → ℝ} (hπ : Measurable π) (h01 : ∀ θ : Θ, 0 ≤ π θ ∧ π θ ≤ 1)
    {Q : Measure Θ} [IsProbabilityMeasure Q] :
    Q ∈ possibilisticCredalSet π ↔
      ∀ α ∈ Icc (0 : ℝ) 1, 1 - α ≤ Q.real {θ : Θ | α ≤ π θ} := by
  rw [mem_possibilisticCredalSet_iff_strongCut hπ h01]
  refine ⟨fun hstrong α hα ↦ (hstrong α hα).trans
    (measureReal_mono fun _ hlt ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hlt))),
    fun hweak α hα ↦ ?_⟩
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · simp [measureReal_nonneg]
  · let β : ℕ → ℝ := fun n ↦ α + (1 - α) / ((n : ℝ) + 2)
    have hβ_mem : ∀ n : ℕ, β n ∈ Icc (0 : ℝ) 1 := fun n ↦ by
      have hpos : 0 < (1 - α) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
      have hle : (1 - α) / ((n : ℝ) + 2) ≤ 1 - α := div_le_self (by linarith) (by linarith)
      exact ⟨by linarith [hα.1], by linarith⟩
    let E : ℕ → Set Θ := fun n ↦ {θ : Θ | β n ≤ π θ}
    have hE_mono : Monotone E := fun m n hmn θ hθ ↦ by
      have hpos_m : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hle_mn : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by gcongr
      have hle : β n ≤ β m := add_le_add le_rfl
        (div_le_div_of_nonneg_left (sub_nonneg.mpr hα1.le) hpos_m hle_mn)
      exact mem_ofPred_eq.mpr (hle.trans (mem_ofPred_eq.mp hθ))
    have hE_union : (⋃ n : ℕ, E n) = {θ : Θ | α < π θ} := by
      ext θ; simp only [mem_iUnion, mem_ofPred_eq, E, β]
      refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hlt ↦ ?_⟩
      · have hpos : 0 < (1 - α) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        linarith
      · obtain ⟨n, hn⟩ := exists_nat_gt ((1 - α) / (π θ - α))
        have hpos_diff : 0 < π θ - α := sub_pos.mpr hlt
        have hpos_den : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hn' : (1 - α) / (π θ - α) < (n : ℝ) + 2 := hn.trans (by linarith)
        have hdiv : (1 - α) / ((n : ℝ) + 2) < π θ - α :=
          (div_lt_iff₀ hpos_den).mpr (((div_lt_iff₀ hpos_diff).mp hn').trans_eq (mul_comm _ _))
        exact ⟨n, by linarith⟩
    have hlim_Q : Tendsto (fun n ↦ Q.real (E n)) atTop (𝓝 (Q.real {θ : Θ | α < π θ})) := by
      rw [← hE_union]; simp only [measureReal_def]
      exact (ENNReal.tendsto_toReal (measure_ne_top Q _)).comp
        (tendsto_measure_iUnion_atTop hE_mono)
    have hlim_lhs : Tendsto (fun n : ℕ ↦ 1 - β n) atTop (𝓝 (1 - α)) := by
      have hzero : Tendsto (fun n : ℕ ↦ (1 - α) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 - α) * (1 / (((n + 1 : ℕ) : ℝ) + 1))) atTop
            (𝓝 ((1 - α) * 0)) :=
          tendsto_const_nhds.mul
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
        simpa [div_eq_mul_inv, add_assoc, one_add_one_eq_two] using h1
      have heq : (fun n : ℕ ↦ 1 - β n) = fun n : ℕ ↦ (1 - α) - (1 - α) / ((n : ℝ) + 2) := by
        ext n; dsimp [β]; ring
      rw [heq]; simpa using tendsto_const_nhds.sub hzero
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_Q
      (Eventually.of_forall fun n ↦ hweak (β n) (hβ_mem n))

/-- The net payoff at $\theta \in \Theta$ of a finite portfolio buying stake `lam i` of indicator
gamble $\mathbf{1}_{A_i}$ at price `buyPrice i` for $i \in s$ and selling stake `mu j` of indicator
gamble $\mathbf{1}_{B_j}$ at price `sellPrice j` for $j \in t$. -/
def portfolioNetPayoff {Θ ι κ : Type*} (s : Finset ι) (A : ι → Set Θ) (lam buyPrice : ι → ℝ)
    (t : Finset κ) (B : κ → Set Θ) (mu sellPrice : κ → ℝ) (θ : Θ) : ℝ :=
  (∑ i ∈ s, lam i * ((A i).indicator (1 : Θ → ℝ) θ - buyPrice i)) +
    ∑ j ∈ t, mu j * (sellPrice j - (B j).indicator (1 : Θ → ℝ) θ)

lemma portfolioNetPayoff_def {Θ ι κ : Type*} (s : Finset ι) (A : ι → Set Θ)
    (lam buyPrice : ι → ℝ) (t : Finset κ) (B : κ → Set Θ) (mu sellPrice : κ → ℝ) (θ : Θ) :
    portfolioNetPayoff s A lam buyPrice t B mu sellPrice θ =
      (∑ i ∈ s, lam i * ((A i).indicator (1 : Θ → ℝ) θ - buyPrice i)) +
        ∑ j ∈ t, mu j * (sellPrice j - (B j).indicator (1 : Θ → ℝ) θ) := by rfl

@[simp, grind =]
lemma portfolioNetPayoff_apply {Θ ι κ : Type*} (s : Finset ι) (A : ι → Set Θ)
    (lam buyPrice : ι → ℝ) (t : Finset κ) (B : κ → Set Θ) (mu sellPrice : κ → ℝ) (θ : Θ) :
    portfolioNetPayoff s A lam buyPrice t B mu sellPrice θ =
      (∑ i ∈ s, lam i * ((A i).indicator (1 : Θ → ℝ) θ - buyPrice i)) +
        ∑ j ∈ t, mu j * (sellPrice j - (B j).indicator (1 : Θ → ℝ) θ) := by rfl

private lemma integrable_and_integral_finset_sum {Θ ι : Type*} [MeasurableSpace Θ] (Q : Measure Θ)
    (s : Finset ι) (g : ι → Θ → ℝ) (hg : ∀ i ∈ s, Integrable (g i) Q) :
    Integrable (fun θ ↦ ∑ i ∈ s, g i θ) Q ∧
      (∫ θ, (∑ i ∈ s, g i θ) ∂Q) = ∑ i ∈ s, ∫ θ, g i θ ∂Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    have ha_int : Integrable (g a) Q := hg a (Finset.mem_insert_self a s')
    obtain ⟨hs_int, hs_eq⟩ := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have hfun : (fun θ ↦ ∑ i ∈ insert a s', g i θ) = fun θ ↦ g a θ + ∑ i ∈ s', g i θ := by
      ext θ; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, ← hs_eq]
    exact ⟨ha_int.add hs_int, integral_add ha_int hs_int⟩

private lemma integral_portfolioNetPayoff_top {Θ ι κ : Type*}
    (Q : @Measure Θ ⊤) [hQ : @IsProbabilityMeasure Θ ⊤ Q]
    (s : Finset ι) (A : ι → Set Θ) (lam buyPrice : ι → ℝ)
    (t : Finset κ) (B : κ → Set Θ) (mu sellPrice : κ → ℝ) :
    (let _ : MeasurableSpace Θ := ⊤
     Integrable (portfolioNetPayoff s A lam buyPrice t B mu sellPrice) Q ∧
       ∫ θ, portfolioNetPayoff s A lam buyPrice t B mu sellPrice θ ∂Q =
         (∑ i ∈ s, lam i * (Q.real (A i) - buyPrice i)) +
           ∑ j ∈ t, mu j * (sellPrice j - Q.real (B j))) := by
  let _ : MeasurableSpace Θ := ⊤
  have hmeas : ∀ E : Set Θ, MeasurableSet E := fun _ ↦ trivial
  have hind_int : ∀ E : Set Θ, Integrable (E.indicator (1 : Θ → ℝ)) Q :=
    fun E ↦ (integrable_const (1 : ℝ)).indicator (hmeas E)
  have hind_eq : ∀ E : Set Θ, ∫ θ, E.indicator (1 : Θ → ℝ) θ ∂Q = Q.real E := fun E ↦ by
    rw [integral_indicator (hmeas E)]; simp
  obtain ⟨hb_int, hb_eq⟩ := integrable_and_integral_finset_sum Q s
    (fun i θ ↦ lam i * ((A i).indicator (1 : Θ → ℝ) θ - buyPrice i))
    (fun i _ ↦ ((hind_int (A i)).sub (integrable_const _)).const_mul (lam i))
  obtain ⟨hs_int, hs_eq⟩ := integrable_and_integral_finset_sum Q t
    (fun j θ ↦ mu j * (sellPrice j - (B j).indicator (1 : Θ → ℝ) θ))
    (fun j _ ↦ ((integrable_const _).sub (hind_int (B j))).const_mul (mu j))
  refine ⟨hb_int.add hs_int, ?_⟩
  simp only [portfolioNetPayoff_def]
  rw [integral_add hb_int hs_int, hb_eq, hs_eq]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_sub (hind_int (A i)) (integrable_const _),
      hind_eq (A i), integral_const, probReal_univ, smul_eq_mul, one_mul]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_sub (integrable_const _) (hind_int (B j)),
      hind_eq (B j), integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Walley No-Sure-Loss Theorem for Possibility Contours**: under any possibility contour
$\pi : \Theta \to [0, 1]$, every finite portfolio buying indicator gambles at prices at most
`conjugateNecessity π (A i)` and selling indicator gambles at prices at least
`possibilityMeasure π (B j)` achieves a nonnegative net payoff at some state $\theta \in \Theta$. -/
theorem exists_nonneg_netPayoff_of_isPossibilityContour {Θ ι κ : Type*} {π : Θ → ℝ}
    (hπ : IsPossibilityContour π) (s : Finset ι) (A : ι → Set Θ) (lam buyPrice : ι → ℝ)
    (hlam : ∀ i ∈ s, 0 ≤ lam i) (hbuy : ∀ i ∈ s, buyPrice i ≤ conjugateNecessity π (A i))
    (t : Finset κ) (B : κ → Set Θ) (mu sellPrice : κ → ℝ)
    (hmu : ∀ j ∈ t, 0 ≤ mu j) (hsell : ∀ j ∈ t, possibilityMeasure π (B j) ≤ sellPrice j) :
    ∃ θ : Θ, 0 ≤ portfolioNetPayoff s A lam buyPrice t B mu sellPrice θ := by
  let _ : MeasurableSpace Θ := ⊤
  obtain ⟨Q, hQ_mem⟩ := (nonempty_possibilisticCredalSet_iff_isPossibilityContour hπ.1).mpr hπ
  have hQ_prob : IsProbabilityMeasure Q := hQ_mem.1
  have hQ_upper : ∀ E : Set Θ, Q.real E ≤ possibilityMeasure π E :=
    fun E ↦ hQ_mem.2 E (trivial : MeasurableSet E)
  have hQ_lower : ∀ E : Set Θ, conjugateNecessity π E ≤ Q.real E := fun E ↦
    (mem_possibilisticCredalSet_iff_conjugateNecessity.mp hQ_mem).2 E (trivial : MeasurableSet E)
  obtain ⟨hint, heval⟩ := integral_portfolioNetPayoff_top Q s A lam buyPrice t B mu sellPrice
  have hint_nn : 0 ≤ ∫ θ, portfolioNetPayoff s A lam buyPrice t B mu sellPrice θ ∂Q := by
    rw [heval]
    exact add_nonneg (Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hlam i hi) (sub_nonneg.mpr ((hbuy i hi).trans (hQ_lower (A i)))))
      (Finset.sum_nonneg fun j hj ↦
        mul_nonneg (hmu j hj) (sub_nonneg.mpr ((hQ_upper (B j)).trans (hsell j hj))))
  by_contra hneg; push Not at hneg
  have hpos_neg : 0 < ∫ θ, -portfolioNetPayoff s A lam buyPrice t B mu sellPrice θ ∂Q := by
    rw [integral_pos_iff_support_of_nonneg (fun θ ↦ (neg_pos.mpr (hneg θ)).le) hint.neg]
    have hsupp : Function.support
        (fun θ ↦ -portfolioNetPayoff s A lam buyPrice t B mu sellPrice θ) = univ :=
      eq_univ_of_forall fun θ ↦ (neg_pos.mpr (hneg θ)).ne'
    rw [hsupp, measure_univ]; exact zero_lt_one
  rw [integral_neg] at hpos_neg; linarith

/-- **Strict Margin No-Sure-Loss Theorem**: if a possibility contour prices indicator gambles with a
strict margin $\varepsilon > 0$ on a portfolio with strictly positive total stake, there exists
$\theta \in \Theta$ where `portfolioNetPayoff` is strictly positive. -/
theorem exists_pos_netPayoff_of_isPossibilityContour {Θ ι κ : Type*} {π : Θ → ℝ}
    (hπ : IsPossibilityContour π) (s : Finset ι) (A : ι → Set Θ) (lam buyPrice : ι → ℝ)
    (hlam : ∀ i ∈ s, 0 ≤ lam i) {ε : ℝ} (hε : 0 < ε)
    (hbuy : ∀ i ∈ s, buyPrice i ≤ conjugateNecessity π (A i) - ε)
    (t : Finset κ) (B : κ → Set Θ) (mu sellPrice : κ → ℝ) (hmu : ∀ j ∈ t, 0 ≤ mu j)
    (hsell : ∀ j ∈ t, possibilityMeasure π (B j) + ε ≤ sellPrice j)
    (hstake : 0 < (∑ i ∈ s, lam i) + ∑ j ∈ t, mu j) :
    ∃ θ : Θ, 0 < portfolioNetPayoff s A lam buyPrice t B mu sellPrice θ := by
  let _ : MeasurableSpace Θ := ⊤
  obtain ⟨Q, hQ_mem⟩ := (nonempty_possibilisticCredalSet_iff_isPossibilityContour hπ.1).mpr hπ
  have hQ_prob : IsProbabilityMeasure Q := hQ_mem.1
  have hQ_upper : ∀ E : Set Θ, Q.real E ≤ possibilityMeasure π E :=
    fun E ↦ hQ_mem.2 E (trivial : MeasurableSet E)
  have hQ_lower : ∀ E : Set Θ, conjugateNecessity π E ≤ Q.real E := fun E ↦
    (mem_possibilisticCredalSet_iff_conjugateNecessity.mp hQ_mem).2 E (trivial : MeasurableSet E)
  obtain ⟨hint, heval⟩ := integral_portfolioNetPayoff_top Q s A lam buyPrice t B mu sellPrice
  have hint_pos : 0 < ∫ θ, portfolioNetPayoff s A lam buyPrice t B mu sellPrice θ ∂Q := by
    rw [heval]
    have h₁ : (∑ i ∈ s, lam i * ε) ≤ ∑ i ∈ s, lam i * (Q.real (A i) - buyPrice i) :=
      Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (by linarith [hbuy i hi, hQ_lower (A i)]) (hlam i hi)
    have h₂ : (∑ j ∈ t, mu j * ε) ≤ ∑ j ∈ t, mu j * (sellPrice j - Q.real (B j)) :=
      Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (by linarith [hsell j hj, hQ_upper (B j)]) (hmu j hj)
    have hpos : 0 < (∑ i ∈ s, lam i * ε) + ∑ j ∈ t, mu j * ε := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]; exact mul_pos hstake hε
    linarith
  by_contra hle; push Not at hle
  have hint_le : ∫ θ, portfolioNetPayoff s A lam buyPrice t B mu sellPrice θ ∂Q ≤ 0 := by
    simpa using integral_mono hint (integrable_const (0 : ℝ)) hle
  linarith

end AlphaCutAndNoSureLoss

/-! ### 4. Probability-to-Possibility Transform and Gaussian Possibility Contours -/

section ProbToPossAndGaussian

/-- The probability-to-possibility transform contour
$\pi_{P, f}(z) = P^{\mathrm{r}}(\{w \mid f(w) \le f(z)\})$ associated with a measure $P$ and
ordinate/ranking function $f : Z \to \mathbb{R}$. -/
def probToPossTransform {Z : Type*} [MeasurableSpace Z] (P : Measure Z) (f : Z → ℝ) (z : Z) : ℝ :=
  P.real {w : Z | f w ≤ f z}

lemma probToPossTransform_def {Z : Type*} [MeasurableSpace Z] (P : Measure Z) (f : Z → ℝ) (z : Z) :
    probToPossTransform P f z = P.real {w : Z | f w ≤ f z} := by rfl

@[simp, grind =] lemma probToPossTransform_apply {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    (f : Z → ℝ) (z : Z) : probToPossTransform P f z = P.real {w : Z | f w ≤ f z} := by rfl

lemma probToPossTransform_nonneg {Z : Type*} [MeasurableSpace Z] (P : Measure Z) (f : Z → ℝ)
    (z : Z) : 0 ≤ probToPossTransform P f z := measureReal_nonneg

lemma probToPossTransform_le_one {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] (f : Z → ℝ) (z : Z) :
    probToPossTransform P f z ≤ 1 := measureReal_le_one

/-- Pushforward `cdf` representation of `probToPossTransform` for a.e. measurable $f$. -/
theorem probToPossTransform_eq_cdf_map {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {f : Z → ℝ} (hf : AEMeasurable f P) (z : Z) :
    probToPossTransform P f z = cdf (P.map f) (f z) := by
  simpa [probToPossTransform_apply, Set.preimage, Set.mem_Iic] using
    (Measure.cdf_map P f hf (f z)).symm

/-- Measurability of `probToPossTransform P f` for probability measure $P$ and measurable $f$. -/
theorem measurable_probToPossTransform {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {f : Z → ℝ} (hf : Measurable f) :
    Measurable (probToPossTransform P f) := by
  rw [funext (probToPossTransform_eq_cdf_map P hf.aemeasurable)]
  exact (monotone_cdf (P.map f)).measurable.comp hf

/-- **Self-Containment of the Probability-to-Possibility Transform**: for any probability measure
$P$ and measurable ranking function $f : Z \to \mathbb{R}$,
`P ∈ possibilisticCredalSet (probToPossTransform P f)`. -/
theorem self_mem_possibilisticCredalSet_probToPossTransform {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {f : Z → ℝ} (hf : Measurable f) :
    P ∈ possibilisticCredalSet (probToPossTransform P f) := by
  have hmeas : Measurable (probToPossTransform P f) := measurable_probToPossTransform P hf
  have h01 : ∀ z : Z, 0 ≤ probToPossTransform P f z ∧ probToPossTransform P f z ≤ 1 :=
    fun z ↦ ⟨probToPossTransform_nonneg P f z, probToPossTransform_le_one P f z⟩
  rw [mem_possibilisticCredalSet_iff_strongCut hmeas h01]; intro α hα
  have hm_sub : MeasurableSet {z : Z | probToPossTransform P f z ≤ α} :=
    measurableSet_Iic.preimage hmeas
  have hcompl : {z : Z | α < probToPossTransform P f z} =
      ({z : Z | probToPossTransform P f z ≤ α})ᶜ := by ext z; simp
  rw [hcompl, probReal_compl_eq_one_sub hm_sub]
  have hsub_le : P.real {z : Z | probToPossTransform P f z ≤ α} ≤ α :=
    measureReal_sublevel_score_le P hf.aemeasurable hα.1
  linarith

/-- For every probability measure $P$ and measurable $f : Z \to \mathbb{R}$,
`probToPossTransform P f` is automatically a possibility contour, even without supremum
attainment. -/
theorem isPossibilityContour_probToPossTransform {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {f : Z → ℝ} (hf : Measurable f) :
    IsPossibilityContour (probToPossTransform P f) :=
  (nonempty_possibilisticCredalSet_iff_isPossibilityContour
    (fun z ↦ ⟨probToPossTransform_nonneg P f z, probToPossTransform_le_one P f z⟩)).mp
    ⟨P, self_mem_possibilisticCredalSet_probToPossTransform P hf⟩

/-- **Comonotone Contour Minimality**: if $f : Z \to \mathbb{R}$ is measurable, $\pi'$ is comonotone
with $f$, and $P \in \mathcal{C}(\pi')$, then `probToPossTransform P f` is dominated by $\pi'$. -/
theorem probToPossTransform_le_of_comonotone_credal {Z : Type*} [MeasurableSpace Z]
    {P : Measure Z} {f : Z → ℝ} (hf : Measurable f) {π' : Z → ℝ}
    (hcomo : ∀ w z : Z, f w ≤ f z → π' w ≤ π' z) (hP : P ∈ possibilisticCredalSet π') :
    ∀ z : Z, probToPossTransform P f z ≤ π' z := fun z ↦ by
  refine (hP.2 _ (measurableSet_Iic.preimage hf)).trans ?_
  rw [possibilityMeasure_def]
  refine csSup_le ⟨π' z, z, mem_ofPred_eq.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩; exact hcomo w z (mem_ofPred_eq.mp hw)

/-- **Comonotone Credal Minimality**: among bounded contours $\pi'$ comonotone with $f$ containing
$P$ in their credal set, `probToPossTransform P f` induces the smallest credal set. -/
theorem possibilisticCredalSet_probToPossTransform_subset {Z : Type*} [MeasurableSpace Z]
    {P : Measure Z} {f : Z → ℝ} (hf : Measurable f) {π' : Z → ℝ} (hbdd : BddAbove (Set.range π'))
    (hcomo : ∀ w z : Z, f w ≤ f z → π' w ≤ π' z) (hP : P ∈ possibilisticCredalSet π') :
    possibilisticCredalSet (probToPossTransform P f) ⊆ possibilisticCredalSet π' :=
  possibilisticCredalSet_mono (probToPossTransform_le_of_comonotone_credal hf hcomo hP) hbdd

/-- **Sharpness of Comonotonicity in Credal Minimality**: on $Z = \mathbb{R}$ with
$P = \mathcal{N}(0, 1)$, Lebesgue density $f = \phi_{0, 1}$, and contour $\pi'(z) = \Phi(z)$,
$\pi'$ is a possibility contour with $P \in \mathcal{C}(\pi')$, yet
$\delta_0 \in \mathcal{C}(\pi_{P, f}) \setminus \mathcal{C}(\pi')$. -/
theorem not_forall_possibilisticCredalSet_probToPossTransform_subset_gaussian :
    let P : Measure ℝ := gaussianReal 0 1
    let f : ℝ → ℝ := gaussianPDFReal 0 1
    let π' : ℝ → ℝ := cdf P
    P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      IsPossibilityContour π' ∧ P ∈ possibilisticCredalSet π' ∧
      Measure.dirac (0 : ℝ) ∈ possibilisticCredalSet (probToPossTransform P f) ∧
      Measure.dirac (0 : ℝ) ∉ possibilisticCredalSet π' ∧
      ¬ (possibilisticCredalSet (probToPossTransform P f) ⊆ possibilisticCredalSet π') := by
  intro P f π'
  have hdens : P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
    simpa [P, f, gaussianPDF_def] using gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hπ'_eq : π' = probToPossTransform P id := by
    ext z; simp [π', probToPossTransform_apply, cdf_eq_real, Set.Iic]
  have hπ'_contour : IsPossibilityContour π' :=
    hπ'_eq ▸ isPossibilityContour_probToPossTransform P measurable_id
  have hP_mem : P ∈ possibilisticCredalSet π' :=
    hπ'_eq ▸ self_mem_possibilisticCredalSet_probToPossTransform P measurable_id
  have hf_max : ∀ w : ℝ, f w ≤ f 0 := fun w ↦ by
    simp only [f, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [sq_nonneg w]))
      (by positivity)
  have hcontour_zero : probToPossTransform P f 0 = 1 := by
    have huniv : {w | f w ≤ f 0} = univ := eq_univ_of_forall fun w ↦ mem_ofPred_eq.mpr (hf_max w)
    rw [probToPossTransform_apply, huniv, probReal_univ]
  have hdirac_in : Measure.dirac (0 : ℝ) ∈ possibilisticCredalSet (probToPossTransform P f) :=
    dirac_mem_possibilisticCredalSet hcontour_zero
      (fun z ↦ ⟨probToPossTransform_nonneg P f z, probToPossTransform_le_one P f z⟩)
  have hdirac_not_in : Measure.dirac (0 : ℝ) ∉ possibilisticCredalSet π' := fun hmem ↦ by
    have hle := hmem.2 (Iic 0) measurableSet_Iic
    have hdirac_one : (Measure.dirac (0 : ℝ)).real (Iic (0 : ℝ)) = 1 := by simp [measureReal_def]
    have hposs_le : possibilityMeasure π' (Iic (0 : ℝ)) ≤ cdf P 0 := by
      rw [possibilityMeasure_def]; refine csSup_le ⟨π' 0, 0, mem_Iic.mpr le_rfl, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩; exact monotone_cdf P hz
    have hIoi_ne : P (Ioi (0 : ℝ)) ≠ 0 := fun h0 ↦ by
      have hvol0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0; simp at hvol0
    have hIoi_pos : 0 < P.real (Ioi (0 : ℝ)) := ENNReal.toReal_pos hIoi_ne (measure_ne_top P _)
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at hIoi_pos; linarith
  exact ⟨hdens, hπ'_contour, hP_mem, hdirac_in, hdirac_not_in,
    fun hsub ↦ hdirac_not_in (hsub hdirac_in)⟩

/-- The multivariate Gaussian possibility contour on `EuclideanSpace ℝ ι` defined as the
probability-to-possibility transform of `multivariateGaussian m S` with respect to
`TauCeti.Probability.multivariateGaussianPDFReal m S`. -/
def gaussianPossibilityContour {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  probToPossTransform (multivariateGaussian m S)
    (TauCeti.Probability.multivariateGaussianPDFReal m S) y

lemma gaussianPossibilityContour_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    gaussianPossibilityContour m S y = probToPossTransform (multivariateGaussian m S)
      (TauCeti.Probability.multivariateGaussianPDFReal m S) y := by rfl

@[simp, grind =] lemma gaussianPossibilityContour_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    gaussianPossibilityContour m S y = (multivariateGaussian m S).real {w : EuclideanSpace ℝ ι |
      TauCeti.Probability.multivariateGaussianPDFReal m S w ≤
        TauCeti.Probability.multivariateGaussianPDFReal m S y} := by rfl

/-- `gaussianPossibilityContour m S` is a possibility contour for all parameters $m$ and $S$. -/
theorem isPossibilityContour_gaussianPossibilityContour {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    IsPossibilityContour (gaussianPossibilityContour m S) :=
  isPossibilityContour_probToPossTransform (multivariateGaussian m S)
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S)

/-- At the mean $y = m$ under positive-definite covariance $S$, `gaussianPossibilityContour m S m`
equals $1$. -/
theorem gaussianPossibilityContour_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    gaussianPossibilityContour m S m = 1 := by
  have huniv : {w : EuclideanSpace ℝ ι | TauCeti.Probability.multivariateGaussianPDFReal m S w ≤
      TauCeti.Probability.multivariateGaussianPDFReal m S m} = univ := by
    refine eq_univ_of_forall fun w ↦ mem_ofPred_eq.mpr ?_
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
    have hc : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
      have := hS.det_pos; positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc
    have hmah : 0 ≤ ⟪w - m, S⁻¹.toEuclideanLin (w - m)⟫ := by
      simpa [mahalanobisForm_def] using mahalanobisForm_nonneg hS (w - m)
    simp only [sub_self, map_zero, inner_zero_left, neg_zero, zero_div]; linarith
  rw [gaussianPossibilityContour_apply, huniv, probReal_univ]

/-- **Closed-Form Chi-Squared Formula for the Multivariate Gaussian Possibility Contour**: on a
nonempty finite index type $\iota$ with positive-definite covariance $S$,
`gaussianPossibilityContour m S y = 1 - cdf (chiSquaredMeasure |ι|) (mahalanobisForm S (y - m))`. -/
theorem gaussianPossibilityContour_eq_one_sub_cdf_chiSquared {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ ι) :
    gaussianPossibilityContour m S y =
      1 - cdf (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι))
        (mahalanobisForm S (y - m)) := by
  have hc_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    have := hS.det_pos; positivity
  let q : EuclideanSpace ℝ ι → ℝ := fun w ↦ mahalanobisForm S (w - m)
  have hset : {w : EuclideanSpace ℝ ι | TauCeti.Probability.multivariateGaussianPDFReal m S w ≤
      TauCeti.Probability.multivariateGaussianPDFReal m S y} =
      q ⁻¹' Ici (mahalanobisForm S (y - m)) := by
    ext w; simp only [q, mem_ofPred_eq, mem_preimage, mem_Ici,
      TauCeti.Probability.multivariateGaussianPDFReal_def, mahalanobisForm_def]
    rw [mul_le_mul_iff_right₀ hc_pos, Real.exp_le_exp]; constructor <;> intro h <;> linarith
  have hshift : (multivariateGaussian m S).map (fun w : EuclideanSpace ℝ ι ↦ w - m) =
      multivariateGaussian 0 S := by
    simpa [sub_eq_add_neg] using
      TauCeti.Probability.map_affine_multivariateGaussian m hS.posSemidef (1 : Matrix ι ι ℝ) (-m)
  have hmeas_mah : Measurable (mahalanobisForm S) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS)]; fun_prop
  have hmeas_sub : Measurable (fun w : EuclideanSpace ℝ ι ↦ w - m) := by fun_prop
  have hmeas_q : Measurable q := hmeas_mah.comp hmeas_sub
  have hlaw : (multivariateGaussian m S).map q =
      TauCeti.Probability.chiSquaredMeasure (Fintype.card ι) := by
    change (multivariateGaussian m S).map (mahalanobisForm S ∘ fun w ↦ w - m) = _
    rw [← Measure.map_map hmeas_mah hmeas_sub, hshift,
      map_mahalanobisForm_multivariateGaussian_zero hS]
  rw [gaussianPossibilityContour_apply, hset,
    ← map_measureReal_apply hmeas_q measurableSet_Ici, hlaw]
  let d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let μ : Measure ℝ := TauCeti.Probability.chiSquaredMeasure d
  have hμ_prob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hd_pos.le
  have hμ_null : NullSingletonClass μ :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hd_pos
  let t : ℝ := mahalanobisForm S (y - m)
  have hIci_eq : μ.real (Ici t) = μ.real (Ioi t) := measureReal_congr Ioi_ae_eq_Ici.symm
  change μ.real (Ici t) = 1 - cdf μ t
  rw [hIci_eq, Measure.measureReal_Ioi_eq_one_sub_cdf]

end ProbToPossAndGaussian
end ProbabilityTheory
end
