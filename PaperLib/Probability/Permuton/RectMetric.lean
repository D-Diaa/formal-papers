module

public import PaperLib.Probability.Permuton.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Rectangular Norm and Metric on Permutons

The **rectangular norm** (or **rectangle norm**) of a finite signed Borel measure $\mu$ on
$\mathbb{R} \times \mathbb{R}$ is
\[
  \lVert \mu \rVert_{\square}
  := \sup_{a, b, c, d \in \mathbb{R}} \bigl|\mu\bigl([a, b] \times [c, d]\bigr)\bigr|,
\]
inducing the **rectangular distance** $d_{\square}(\mu, \nu) := \lVert \mu - \nu \rVert_{\square}$
on `MeasureTheory.SignedMeasure (ℝ × ℝ)` and on the canonical permuton space
`ProbabilityTheory.Permuton`.

Because every permuton is concentrated on $[0, 1]^2$ with atomless uniform marginals, the
rectangular distance $d_{\square}$ on `ProbabilityTheory.Permuton` metrizes the topology of weak
convergence `Permuton.instTopologicalSpace` (via Portmanteau's theorem on null-frontier rectangles
and uniform grid approximation combined with weak compactness of `Permuton`), is attained at some
closed rectangle $[a, b] \times [c, d] \subseteq [0, 1]^2$, satisfies
$d_{\square}(\mu, \nu) \le 1 / 2$ for all permutons $\mu, \nu$, and gives `Permuton` exact
diameter $1 / 2$ attained between `Permuton.id` and `Permuton.antiId`.

## Main declarations

* `ProbabilityTheory.rectNorm`, `ProbabilityTheory.rectDist`, `ProbabilityTheory.rectNorm_def`,
  `ProbabilityTheory.rectDist_def`: rectangular norm and distance on
  `SignedMeasure (ℝ × ℝ)`, with nonnegativity, symmetry, homogeneity, triangle inequality,
  definiteness `ProbabilityTheory.rectNorm_eq_zero_iff` via Jordan decomposition and $\pi$-$\lambda$
  uniqueness, and convex-combination bounds `ProbabilityTheory.rectDist_sum_le` and
  `ProbabilityTheory.rectDist_sum_lt`.
* `ProbabilityTheory.Permuton.toSignedMeasure`, `ProbabilityTheory.Permuton.toSignedMeasure_def`,
  `ProbabilityTheory.Permuton.toSignedMeasure_injective`,
  `ProbabilityTheory.Permuton.toSignedMeasure_apply`,
  `ProbabilityTheory.Permuton.toSignedMeasure_mix`: embedding of `ProbabilityTheory.Permuton` into
  `SignedMeasure (ℝ × ℝ)` and linearity under convex mixtures.
* `ProbabilityTheory.Permuton.measure_vertical_line`,
  `ProbabilityTheory.Permuton.measure_horizontal_line`,
  `ProbabilityTheory.Permuton.measure_frontier_Icc_prod_Icc`,
  `ProbabilityTheory.Permuton.abs_measureReal_Icc_sub_le`: nullity of axis-parallel lines and
  rectangle frontiers, and $1$-Lipschitz continuity in rectangle endpoints.
* `ProbabilityTheory.Permuton.instMetricSpace`, `ProbabilityTheory.Permuton.dist_def`,
  `ProbabilityTheory.Permuton.abs_measureReal_sub_le_dist`,
  `ProbabilityTheory.Permuton.dist_le_of_forall_Icc`,
  `ProbabilityTheory.Permuton.exists_Icc_eq_dist`: `MetricSpace Permuton` instance whose
  underlying topology equals `Permuton.instTopologicalSpace`, rectangle bounds, and attainment of
  `dist μ ν` on `[0, 1] × [0, 1]`.
* `ProbabilityTheory.Permuton.dist_mix_le`, `ProbabilityTheory.Permuton.dist_mix_lt`,
  `ProbabilityTheory.Permuton.dist_le_half`, `ProbabilityTheory.Permuton.dist_id_antiId`,
  `ProbabilityTheory.Permuton.diam_univ`: convex mixture distance bounds, the sharp $1 / 2$
  pairwise bound, exact distance $1 / 2$ between `Permuton.id` and `Permuton.antiId`, and
  diameter $1 / 2$ of `Permuton`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Measure Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Rectangular Norm and Distance on Signed Measures -/

private def rectENorm (μ : SignedMeasure (ℝ × ℝ)) : ℝ≥0∞ :=
  ⨆ a : ℝ, ⨆ b : ℝ, ⨆ c : ℝ, ⨆ d : ℝ, ‖μ (Icc a b ×ˢ Icc c d)‖ₑ

private theorem rectENorm_ne_top (μ : SignedMeasure (ℝ × ℝ)) : rectENorm μ ≠ ⊤ := by
  refine ne_top_of_le_ne_top (measure_ne_top μ.totalVariation Set.univ) ?_
  refine iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun c ↦ iSup_le fun d ↦ ?_
  exact (SignedMeasure.eNorm_le_totalVariation μ _).trans (measure_mono (Set.subset_univ _))

/-- The rectangular norm `‖μ‖_□` of a finite signed Borel measure `μ` on `ℝ × ℝ`, defined as the
supremum of `|μ (Icc a b ×ˢ Icc c d)|` over all `a, b, c, d : ℝ`. -/
def rectNorm (μ : SignedMeasure (ℝ × ℝ)) : ℝ :=
  ENNReal.toReal (⨆ a : ℝ, ⨆ b : ℝ, ⨆ c : ℝ, ⨆ d : ℝ, ‖μ (Icc a b ×ˢ Icc c d)‖ₑ)

/-- The rectangular distance `rectDist μ ν := rectNorm (μ - ν)` between two finite signed Borel
measures on `ℝ × ℝ`. -/
def rectDist (μ ν : SignedMeasure (ℝ × ℝ)) : ℝ :=
  rectNorm (μ - ν)

/-- Definitional unfolding of `ProbabilityTheory.rectNorm`. -/
theorem rectNorm_def (μ : SignedMeasure (ℝ × ℝ)) :
    rectNorm μ =
      ENNReal.toReal (⨆ a : ℝ, ⨆ b : ℝ, ⨆ c : ℝ, ⨆ d : ℝ, ‖μ (Icc a b ×ˢ Icc c d)‖ₑ) := by
  rfl

/-- Definitional unfolding of `ProbabilityTheory.rectDist`. -/
theorem rectDist_def (μ ν : SignedMeasure (ℝ × ℝ)) :
    rectDist μ ν = rectNorm (μ - ν) := by
  rfl

/-- The rectangular norm of a signed measure is nonnegative. -/
theorem rectNorm_nonneg (μ : SignedMeasure (ℝ × ℝ)) : 0 ≤ rectNorm μ :=
  ENNReal.toReal_nonneg

/-- The rectangular distance between two signed measures is nonnegative. -/
theorem rectDist_nonneg (μ ν : SignedMeasure (ℝ × ℝ)) : 0 ≤ rectDist μ ν :=
  rectNorm_nonneg (μ - ν)

/-- The rectangular norm of the zero signed measure is `0`. -/
@[simp]
theorem rectNorm_zero : rectNorm (0 : SignedMeasure (ℝ × ℝ)) = 0 := by
  simp [rectNorm_def]

/-- The rectangular distance from a signed measure to itself is `0`. -/
@[simp]
theorem rectDist_self (μ : SignedMeasure (ℝ × ℝ)) : rectDist μ μ = 0 := by
  rw [rectDist_def, sub_self, rectNorm_zero]

/-- For any `a, b, c, d : ℝ`, `|μ (Icc a b ×ˢ Icc c d)| ≤ rectNorm μ`. -/
theorem abs_apply_Icc_le_rectNorm (μ : SignedMeasure (ℝ × ℝ)) (a b c d : ℝ) :
    |μ (Icc a b ×ˢ Icc c d)| ≤ rectNorm μ := by
  have hle : ‖μ (Icc a b ×ˢ Icc c d)‖ₑ ≤ rectENorm μ :=
    le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le c <| le_iSup_of_le d le_rfl
  have hreal := ENNReal.toReal_mono (rectENorm_ne_top μ) hle
  simpa [rectNorm_def, rectENorm, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _)] using hreal

/-- If `0 ≤ r` and `|μ (Icc a b ×ˢ Icc c d)| ≤ r` for all `a ≤ b` and `c ≤ d` in `ℝ`, then
`rectNorm μ ≤ r`. -/
theorem rectNorm_le_of_forall_Icc {μ : SignedMeasure (ℝ × ℝ)} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a b c d : ℝ, a ≤ b → c ≤ d → |μ (Icc a b ×ˢ Icc c d)| ≤ r) :
    rectNorm μ ≤ r := by
  have hle : rectENorm μ ≤ ENNReal.ofReal r := by
    refine iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun c ↦ iSup_le fun d ↦ ?_
    by_cases hab : a ≤ b
    · by_cases hcd : c ≤ d
      · rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (h a b c d hab hcd)
      · have hce : Icc c d = ∅ := Set.Icc_eq_empty hcd
        simp [hce]
    · have hae : Icc a b = ∅ := Set.Icc_eq_empty hab
      simp [hae]
  rw [rectNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hr)

/-- Negating a signed measure preserves its rectangular norm. -/
@[simp]
theorem rectNorm_neg (μ : SignedMeasure (ℝ × ℝ)) : rectNorm (-μ) = rectNorm μ := by
  simp only [rectNorm_def, _root_.neg_apply, eNorm_neg]

/-- The rectangular distance is symmetric: `rectDist μ ν = rectDist ν μ`. -/
theorem rectDist_comm (μ ν : SignedMeasure (ℝ × ℝ)) : rectDist μ ν = rectDist ν μ := by
  rw [rectDist_def, rectDist_def, ← neg_sub ν μ, rectNorm_neg]

/-- Scaling a signed measure by `c : ℝ` scales its rectangular norm by `|c|`. -/
theorem rectNorm_smul (c : ℝ) (μ : SignedMeasure (ℝ × ℝ)) :
    rectNorm (c • μ) = |c| * rectNorm μ := by
  have hen : rectENorm (c • μ) = ‖c‖ₑ * rectENorm μ := by
    simp only [rectENorm, smul_apply, smul_eq_mul, eNorm_mul, ENNReal.mul_iSup]
  rw [rectNorm_def, rectNorm_def]
  change (rectENorm (c • μ)).toReal = |c| * (rectENorm μ).toReal
  rw [hen, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Subadditivity of the rectangular norm: `rectNorm (μ + ν) ≤ rectNorm μ + rectNorm ν`. -/
theorem rectNorm_add_le (μ ν : SignedMeasure (ℝ × ℝ)) :
    rectNorm (μ + ν) ≤ rectNorm μ + rectNorm ν := by
  refine rectNorm_le_of_forall_Icc (add_nonneg (rectNorm_nonneg μ) (rectNorm_nonneg ν))
    fun a b c d _ _ ↦ ?_
  rw [add_apply]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_apply_Icc_le_rectNorm μ a b c d) (abs_apply_Icc_le_rectNorm ν a b c d))

/-- Triangle inequality for the rectangular distance on signed measures. -/
theorem rectDist_triangle (μ ν ξ : SignedMeasure (ℝ × ℝ)) :
    rectDist μ ξ ≤ rectDist μ ν + rectDist ν ξ := by
  rw [rectDist_def, rectDist_def, rectDist_def, ← sub_add_sub_cancel μ ν ξ]
  exact rectNorm_add_le (μ - ν) (ν - ξ)

/-- Definiteness of `rectNorm`: a signed measure on `ℝ × ℝ` has rectangular norm `0` if and only
if it is the zero signed measure. -/
theorem rectNorm_eq_zero_iff (μ : SignedMeasure (ℝ × ℝ)) :
    rectNorm μ = 0 ↔ μ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rectNorm_zero⟩
  have hen : rectENorm μ = 0 := by
    rw [rectNorm_def, ENNReal.toReal_eq_zero_iff] at h
    rcases h with hen0 | hentop
    · exact hen0
    · exact absurd hentop (rectENorm_ne_top μ)
  have hIcc : ∀ a b c d : ℝ, μ (Icc a b ×ˢ Icc c d) = 0 := by
    intro a b c d
    have hle : ‖μ (Icc a b ×ˢ Icc c d)‖ₑ ≤ rectENorm μ :=
      le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le c <| le_iSup_of_le d le_rfl
    exact eNorm_eq_zero.mp (le_antisymm (hle.trans_eq hen) bot_le)
  set j := μ.toJordanDecomposition
  have hIcc_eq : ∀ a b c d : ℝ,
      j.posPart (Icc a b ×ˢ Icc c d) = j.negPart (Icc a b ×ˢ Icc c d) := by
    intro a b c d
    have hm : MeasurableSet (Icc a b ×ˢ Icc c d) := measurableSet_Icc.prod measurableSet_Icc
    have hsub : j.posPart.real (Icc a b ×ˢ Icc c d) - j.negPart.real (Icc a b ×ˢ Icc c d) = 0 := by
      rw [← μ.apply_eq_posPart_real_sub_negPart_real hm]
      exact hIcc a b c d
    exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (sub_eq_zero.mp hsub)
  have hpos_neg : j.posPart = j.negPart := by
    have hgen : MeasurableSpace.generateFrom (Set.range (Iic : ℝ → Set ℝ)) =
        (inferInstance : MeasurableSpace ℝ) :=
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)).symm
    have hspan : IsCountablySpanning (Set.range (Iic : ℝ → Set ℝ)) :=
      ⟨fun n : ℕ ↦ Iic (n : ℝ), fun n ↦ mem_range_self (n : ℝ), by
        ext x
        simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
        exact exists_nat_ge x⟩
    have hprod : MeasurableSpace.generateFrom
        (Set.image2 (· ×ˢ ·) (Set.range (Iic : ℝ → Set ℝ)) (Set.range (Iic : ℝ → Set ℝ))) =
        (inferInstance : MeasurableSpace (ℝ × ℝ)) :=
      generateFrom_eq_prod hgen hgen hspan hspan
    have hpi : IsPiSystem
        (Set.image2 (· ×ˢ ·) (Set.range (Iic : ℝ → Set ℝ)) (Set.range (Iic : ℝ → Set ℝ))) := by
      refine IsPiSystem.prod ?_ ?_ <;>
        · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
          exact ⟨x ⊓ y, Set.Iic_inter_Iic.symm⟩
    refine MeasureTheory.ext_of_generate_finite _ hprod.symm hpi ?_ ?_
    · rintro _ ⟨_, ⟨b, rfl⟩, _, ⟨d, rfl⟩, rfl⟩
      let S : ℕ → Set (ℝ × ℝ) := fun n ↦ Icc (b - n) b ×ˢ Icc (d - n) d
      have hS_mono : Monotone S := fun m n hmn ↦ by
        have hle : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
        exact Set.prod_mono (Icc_subset_Icc (by linarith) le_rfl)
          (Icc_subset_Icc (by linarith) le_rfl)
      have hS_eq : Iic b ×ˢ Iic d = ⋃ n : ℕ, S n := by
        ext ⟨x, y⟩
        simp only [S, mem_prod, mem_Iic, mem_iUnion, mem_Icc]
        constructor
        · rintro ⟨hxb, hyd⟩
          obtain ⟨n₁, hn₁⟩ := exists_nat_ge (b - x)
          obtain ⟨n₂, hn₂⟩ := exists_nat_ge (d - y)
          refine ⟨max n₁ n₂, ⟨?_, hxb⟩, ⟨?_, hyd⟩⟩
          · have h1 : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_left _ _)
            linarith
          · have h2 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
            linarith
        · rintro ⟨n, ⟨_, hxb⟩, ⟨_, hyd⟩⟩
          exact ⟨hxb, hyd⟩
      change j.posPart (Iic b ×ˢ Iic d) = j.negPart (Iic b ×ˢ Iic d)
      rw [hS_eq, hS_mono.measure_iUnion, hS_mono.measure_iUnion]
      exact iSup_congr fun n ↦ hIcc_eq (b - n) b (d - n) d
    · let U : ℕ → Set (ℝ × ℝ) := fun n ↦ Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n
      have hU_mono : Monotone U := fun m n hmn ↦ by
        have hle : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
        exact Set.prod_mono (Icc_subset_Icc (by linarith) hle)
          (Icc_subset_Icc (by linarith) hle)
      have hU_eq : (Set.univ : Set (ℝ × ℝ)) = ⋃ n : ℕ, U n := by
        ext ⟨x, y⟩
        simp only [U, mem_univ, mem_iUnion, mem_prod, mem_Icc, true_iff]
        obtain ⟨n, hn⟩ := exists_nat_ge (max |x| |y|)
        have hx : |x| ≤ n := (le_max_left _ _).trans hn
        have hy : |y| ≤ n := (le_max_right _ _).trans hn
        rw [abs_le] at hx hy
        exact ⟨n, hx, hy⟩
      rw [hU_eq, hU_mono.measure_iUnion, hU_mono.measure_iUnion]
      exact iSup_congr fun n ↦ hIcc_eq (-(n : ℝ)) n (-(n : ℝ)) n
  have hsm : j.posPart.toSignedMeasure = j.negPart.toSignedMeasure := by
    rw [Measure.toSignedMeasure_eq_toSignedMeasure_iff]
    exact hpos_neg
  rw [← μ.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure, hsm,
    sub_self]

/-- Definiteness of `rectDist`: two signed measures on `ℝ × ℝ` have rectangular distance `0` if
and only if they are equal. -/
theorem rectDist_eq_zero_iff (μ ν : SignedMeasure (ℝ × ℝ)) :
    rectDist μ ν = 0 ↔ μ = ν := by
  rw [rectDist_def, rectNorm_eq_zero_iff, sub_eq_zero]

private theorem rectNorm_finset_sum_le {ι : Type*} (s : Finset ι)
    (μ : ι → SignedMeasure (ℝ × ℝ)) :
    rectNorm (∑ i ∈ s, μ i) ≤ ∑ i ∈ s, rectNorm (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rectNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Convexity of the rectangular distance under finite nonnegative linear combinations:
`rectDist (∑ i ∈ s, α i • μ i) (∑ i ∈ s, α i • ν i) ≤ ∑ i ∈ s, α i * rectDist (μ i) (ν i)`. -/
theorem rectDist_sum_le {ι : Type*} (s : Finset ι) (α : ι → ℝ) (hα : ∀ i ∈ s, 0 ≤ α i)
    (μ ν : ι → SignedMeasure (ℝ × ℝ)) :
    rectDist (∑ i ∈ s, α i • μ i) (∑ i ∈ s, α i • ν i) ≤
      ∑ i ∈ s, α i * rectDist (μ i) (ν i) := by
  rw [rectDist_def, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc rectNorm (∑ i ∈ s, α i • (μ i - ν i))
      ≤ ∑ i ∈ s, rectNorm (α i • (μ i - ν i)) := rectNorm_finset_sum_le s _
    _ = ∑ i ∈ s, α i * rectDist (μ i) (ν i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [rectNorm_smul, abs_of_nonneg (hα i hi), rectDist_def]

/-- Strict convexity of the rectangular distance under finite convex combinations: if `α i ≥ 0`
on `s` with `∑ i ∈ s, α i = 1` and `rectDist (μ i) (ν i) < ε` for every `i ∈ s`, then
`rectDist (∑ i ∈ s, α i • μ i) (∑ i ∈ s, α i • ν i) < ε`. -/
theorem rectDist_sum_lt {ι : Type*} (s : Finset ι) (α : ι → ℝ) (hα : ∀ i ∈ s, 0 ≤ α i)
    (hsum : ∑ i ∈ s, α i = 1) (μ ν : ι → SignedMeasure (ℝ × ℝ)) {ε : ℝ}
    (hlt : ∀ i ∈ s, rectDist (μ i) (ν i) < ε) :
    rectDist (∑ i ∈ s, α i • μ i) (∑ i ∈ s, α i • ν i) < ε := by
  have hpos : ∃ i₀ ∈ s, 0 < α i₀ := by
    by_contra hno
    push Not at hno
    have hzero : ∑ i ∈ s, α i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ le_antisymm (hno i hi) (hα i hi)
    linarith
  obtain ⟨i₀, hi₀, hi₀_pos⟩ := hpos
  have hsum_lt : ∑ i ∈ s, α i * rectDist (μ i) (ν i) < ∑ i ∈ s, α i * ε :=
    Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (hlt i hi).le (hα i hi))
      ⟨i₀, hi₀, mul_lt_mul_of_pos_left (hlt i₀ hi₀) hi₀_pos⟩
  calc rectDist (∑ i ∈ s, α i • μ i) (∑ i ∈ s, α i • ν i)
      ≤ ∑ i ∈ s, α i * rectDist (μ i) (ν i) := rectDist_sum_le s α hα μ ν
    _ < ∑ i ∈ s, α i * ε := hsum_lt
    _ = ε := by rw [← Finset.sum_mul, hsum, one_mul]

/-! ### 2. Signed-Measure Embedding and Line Nullity on `Permuton` -/

namespace Permuton

/-- View a permuton `μ` as a finite signed Borel measure `μ.toMeasure.toSignedMeasure` on
`ℝ × ℝ`. -/
def toSignedMeasure (μ : Permuton) : SignedMeasure (ℝ × ℝ) :=
  μ.toMeasure.toSignedMeasure

/-- Definitional unfolding of `Permuton.toSignedMeasure`. -/
theorem toSignedMeasure_def (μ : Permuton) :
    μ.toSignedMeasure = μ.toMeasure.toSignedMeasure := by
  rfl

/-- `Permuton.toSignedMeasure` is injective. -/
theorem toSignedMeasure_injective : Function.Injective toSignedMeasure := by
  intro μ ν h
  rw [toSignedMeasure_def, toSignedMeasure_def, Measure.toSignedMeasure_eq_toSignedMeasure_iff] at h
  exact Permuton.ext h

/-- Evaluating `μ.toSignedMeasure` on a measurable set `s` gives `μ.toMeasure.real s`. -/
@[simp]
theorem toSignedMeasure_apply (μ : Permuton) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    μ.toSignedMeasure s = μ.toMeasure.real s :=
  Measure.toSignedMeasure_apply_measurable hs

/-- Converting a convex mixture `Permuton.mix t μ₁ μ₂` to a signed measure distributes over the
convex combination. -/
theorem toSignedMeasure_mix (t : unitInterval) (μ₁ μ₂ : Permuton) :
    (mix t μ₁ μ₂).toSignedMeasure =
      (1 - (t : ℝ)) • μ₁.toSignedMeasure + (t : ℝ) • μ₂.toSignedMeasure := by
  ext s hs
  rw [toSignedMeasure_apply _ hs, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul, toSignedMeasure_apply _ hs, toSignedMeasure_apply _ hs,
    measureReal_def, toMeasure_mix, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg t),
    ENNReal.toReal_ofReal (unitInterval.nonneg t), measureReal_def, measureReal_def]

/-- Every vertical line `{x} ×ˢ Set.univ` has permuton measure zero. -/
@[simp]
theorem measure_vertical_line (μ : Permuton) (x : ℝ) :
    μ.toMeasure ({x} ×ˢ Set.univ) = 0 := by
  have hpre : ({x} ×ˢ Set.univ : Set (ℝ × ℝ)) = Prod.fst ⁻¹' {x} := by
    ext p; simp
  rw [hpre, ← Measure.map_apply measurable_fst (MeasurableSet.singleton x)]
  change μ.toMeasure.fst {x} = 0
  rw [μ.fst_toMeasure]
  exact measure_singleton x

/-- Every horizontal line `Set.univ ×ˢ {y}` has permuton measure zero. -/
@[simp]
theorem measure_horizontal_line (μ : Permuton) (y : ℝ) :
    μ.toMeasure (Set.univ ×ˢ {y}) = 0 := by
  have hpre : (Set.univ ×ˢ {y} : Set (ℝ × ℝ)) = Prod.snd ⁻¹' {y} := by
    ext p; simp
  rw [hpre, ← Measure.map_apply measurable_snd (MeasurableSet.singleton y)]
  change μ.toMeasure.snd {y} = 0
  rw [μ.snd_toMeasure]
  exact measure_singleton y

/-- The topological frontier of any closed rectangle `Icc a b ×ˢ Icc c d` in `ℝ × ℝ` has
permuton measure zero. -/
theorem measure_frontier_Icc_prod_Icc (μ : Permuton) (a b c d : ℝ) :
    μ.toMeasure (frontier (Icc a b ×ˢ Icc c d)) = 0 := by
  set S : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
  have hfr : frontier S = S \ interior S := (isClosed_Icc.prod isClosed_Icc).frontier_eq
  have hint : Ioo a b ×ˢ Ioo c d ⊆ interior S :=
    interior_maximal (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      (isOpen_Ioo.prod isOpen_Ioo)
  have hsub : frontier S ⊆
      ({a} ×ˢ Set.univ) ∪ ({b} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {c}) ∪ (Set.univ ×ˢ {d}) := by
    rintro ⟨x, y⟩ hxy
    rw [hfr] at hxy
    rcases hxy with ⟨⟨⟨hax, hxb⟩, ⟨hcy, hyd⟩⟩, hnot_int⟩
    have hnot_oo : ¬ ((a < x ∧ x < b) ∧ (c < y ∧ y < d)) := fun h ↦ hnot_int (hint h)
    rcases eq_or_lt_of_le hax with rfl | hax'
    · exact Or.inl (Or.inl (Or.inl ⟨rfl, trivial⟩))
    · rcases eq_or_lt_of_le hxb with rfl | hxb'
      · exact Or.inl (Or.inl (Or.inr ⟨rfl, trivial⟩))
      · rcases eq_or_lt_of_le hcy with rfl | hcy'
        · exact Or.inl (Or.inr ⟨trivial, rfl⟩)
        · rcases eq_or_lt_of_le hyd with rfl | hyd'
          · exact Or.inr ⟨trivial, rfl⟩
          · exact absurd ⟨⟨hax', hxb'⟩, ⟨hcy', hyd'⟩⟩ hnot_oo
  refine measure_mono_null hsub ?_
  simp only [measure_union_null_iff, μ.measure_vertical_line, μ.measure_horizontal_line, and_self]

private theorem measure_Icc_prod_univ_le (μ : Permuton) (u v : ℝ) :
    μ.toMeasure (Icc u v ×ˢ Set.univ) ≤ ENNReal.ofReal |u - v| := by
  have hpre : (Icc u v ×ˢ Set.univ : Set (ℝ × ℝ)) = Prod.fst ⁻¹' Icc u v := by
    ext p; simp
  rw [hpre, ← Measure.map_apply measurable_fst measurableSet_Icc]
  change μ.toMeasure.fst (Icc u v) ≤ ENNReal.ofReal |u - v|
  rw [μ.fst_toMeasure, unitUniformMeasure_def]
  refine (Measure.restrict_le_self _).trans ?_
  rw [Real.volume_Icc, ← neg_sub u v]
  exact ENNReal.ofReal_le_ofReal (neg_le_abs _)

private theorem measure_univ_prod_Icc_le (μ : Permuton) (u v : ℝ) :
    μ.toMeasure (Set.univ ×ˢ Icc u v) ≤ ENNReal.ofReal |u - v| := by
  have hpre : (Set.univ ×ˢ Icc u v : Set (ℝ × ℝ)) = Prod.snd ⁻¹' Icc u v := by
    ext p; simp
  rw [hpre, ← Measure.map_apply measurable_snd measurableSet_Icc]
  change μ.toMeasure.snd (Icc u v) ≤ ENNReal.ofReal |u - v|
  rw [μ.snd_toMeasure, unitUniformMeasure_def]
  refine (Measure.restrict_le_self _).trans ?_
  rw [Real.volume_Icc, ← neg_sub u v]
  exact ENNReal.ofReal_le_ofReal (neg_le_abs _)

private theorem measureReal_Icc_sub_le (μ : Permuton) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    μ.toMeasure.real (Icc a₁ b₁ ×ˢ Icc c₁ d₁) - μ.toMeasure.real (Icc a₂ b₂ ×ˢ Icc c₂ d₂) ≤
      |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂| := by
  have hsdiff : (Icc a₁ b₁ ×ˢ Icc c₁ d₁) \ (Icc a₂ b₂ ×ˢ Icc c₂ d₂) ⊆
      ((Icc a₁ a₂ ×ˢ Set.univ) ∪ (Icc b₂ b₁ ×ˢ Set.univ)) ∪
        ((Set.univ ×ˢ Icc c₁ c₂) ∪ (Set.univ ×ˢ Icc d₂ d₁)) := by
    rintro ⟨x, y⟩ ⟨⟨⟨hxa, hxb⟩, ⟨hyc, hyd⟩⟩, hnot⟩
    by_cases hx : x ∈ Icc a₂ b₂
    · have hy : y ∉ Icc c₂ d₂ := fun hy ↦ hnot ⟨hx, hy⟩
      refine Or.inr ?_
      by_cases hyc2 : c₂ ≤ y
      · have hyd2 : d₂ < y := lt_of_not_ge fun h ↦ hy ⟨hyc2, h⟩
        exact Or.inr ⟨trivial, hyd2.le, hyd⟩
      · exact Or.inl ⟨trivial, hyc, (lt_of_not_ge hyc2).le⟩
    · refine Or.inl ?_
      by_cases hxa2 : a₂ ≤ x
      · have hxb2 : b₂ < x := lt_of_not_ge fun h ↦ hx ⟨hxa2, h⟩
        exact Or.inr ⟨⟨hxb2.le, hxb⟩, trivial⟩
      · exact Or.inl ⟨⟨hxa, (lt_of_not_ge hxa2).le⟩, trivial⟩
  have hrect : μ.toMeasure ((Icc a₁ b₁ ×ˢ Icc c₁ d₁) \ (Icc a₂ b₂ ×ˢ Icc c₂ d₂)) ≤
      ENNReal.ofReal (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂|) := by
    calc μ.toMeasure ((Icc a₁ b₁ ×ˢ Icc c₁ d₁) \ (Icc a₂ b₂ ×ˢ Icc c₂ d₂))
        ≤ μ.toMeasure (((Icc a₁ a₂ ×ˢ Set.univ) ∪ (Icc b₂ b₁ ×ˢ Set.univ)) ∪
            ((Set.univ ×ˢ Icc c₁ c₂) ∪ (Set.univ ×ˢ Icc d₂ d₁))) :=
          measure_mono hsdiff
      _ ≤ μ.toMeasure ((Icc a₁ a₂ ×ˢ Set.univ) ∪ (Icc b₂ b₁ ×ˢ Set.univ)) +
            μ.toMeasure ((Set.univ ×ˢ Icc c₁ c₂) ∪ (Set.univ ×ˢ Icc d₂ d₁)) :=
          measure_union_le _ _
      _ ≤ (μ.toMeasure (Icc a₁ a₂ ×ˢ Set.univ) + μ.toMeasure (Icc b₂ b₁ ×ˢ Set.univ)) +
            (μ.toMeasure (Set.univ ×ˢ Icc c₁ c₂) + μ.toMeasure (Set.univ ×ˢ Icc d₂ d₁)) :=
          add_le_add (measure_union_le _ _) (measure_union_le _ _)
      _ ≤ (ENNReal.ofReal |a₁ - a₂| + ENNReal.ofReal |b₂ - b₁|) +
            (ENNReal.ofReal |c₁ - c₂| + ENNReal.ofReal |d₂ - d₁|) :=
          add_le_add
            (add_le_add (μ.measure_Icc_prod_univ_le a₁ a₂) (μ.measure_Icc_prod_univ_le b₂ b₁))
            (add_le_add (μ.measure_univ_prod_Icc_le c₁ c₂) (μ.measure_univ_prod_Icc_le d₂ d₁))
      _ = ENNReal.ofReal (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂|) := by
          rw [abs_sub_comm b₂ b₁, abs_sub_comm d₂ d₁,
            ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
            ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  have hsub : μ.toMeasure.real (Icc a₁ b₁ ×ˢ Icc c₁ d₁) ≤
      μ.toMeasure.real (Icc a₂ b₂ ×ˢ Icc c₂ d₂) +
        μ.toMeasure.real ((Icc a₁ b₁ ×ˢ Icc c₁ d₁) \ (Icc a₂ b₂ ×ˢ Icc c₂ d₂)) := by
    calc μ.toMeasure.real (Icc a₁ b₁ ×ˢ Icc c₁ d₁)
        ≤ μ.toMeasure.real ((Icc a₂ b₂ ×ˢ Icc c₂ d₂) ∪
            ((Icc a₁ b₁ ×ˢ Icc c₁ d₁) \ (Icc a₂ b₂ ×ˢ Icc c₂ d₂))) :=
          measureReal_mono (fun p hp ↦ by
            by_cases hp2 : p ∈ Icc a₂ b₂ ×ˢ Icc c₂ d₂
            · exact Or.inl hp2
            · exact Or.inr ⟨hp, hp2⟩) (measure_ne_top _ _)
      _ ≤ μ.toMeasure.real (Icc a₂ b₂ ×ˢ Icc c₂ d₂) +
            μ.toMeasure.real ((Icc a₁ b₁ ×ˢ Icc c₁ d₁) \ (Icc a₂ b₂ ×ˢ Icc c₂ d₂)) :=
          measureReal_union_le _ _
  have hnonneg : 0 ≤ |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂| := by positivity
  have hreal : μ.toMeasure.real ((Icc a₁ b₁ ×ˢ Icc c₁ d₁) \ (Icc a₂ b₂ ×ˢ Icc c₂ d₂)) ≤
      |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂| := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hrect).trans_eq (ENNReal.toReal_ofReal hnonneg)
  linarith

/-- For any permuton `μ`, the rectangle measure `μ.toMeasure.real (Icc a b ×ˢ Icc c d)` is
$1$-Lipschitz in each of the four interval endpoints `a, b, c, d : ℝ`. -/
theorem abs_measureReal_Icc_sub_le (μ : Permuton) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    |μ.toMeasure.real (Icc a₁ b₁ ×ˢ Icc c₁ d₁) - μ.toMeasure.real (Icc a₂ b₂ ×ˢ Icc c₂ d₂)| ≤
      |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂| := by
  refine abs_sub_le_iff.mpr ⟨μ.measureReal_Icc_sub_le a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂, ?_⟩
  have h := μ.measureReal_Icc_sub_le a₂ b₂ c₂ d₂ a₁ b₁ c₁ d₁
  rwa [abs_sub_comm a₂ a₁, abs_sub_comm b₂ b₁, abs_sub_comm c₂ c₁, abs_sub_comm d₂ d₁] at h

/-! ### 3. Metric Space Structure Compatible with the Weak Topology -/

private theorem measureReal_Icc_eq_clamp (μ : Permuton) (a b c d : ℝ) :
    μ.toMeasure.real (Icc a b ×ˢ Icc c d) =
      μ.toMeasure.real (Icc (max a 0) (min b 1) ×ˢ Icc (max c 0) (min d 1)) := by
  refine measureReal_congr ?_
  filter_upwards [μ.ae_mem_Icc] with p ⟨⟨hp10, hp11⟩, ⟨hp20, hp21⟩⟩
  simp only [mem_prod, mem_Icc, max_le_iff, le_min_iff]
  exact ⟨fun ⟨⟨hax, hxb⟩, ⟨hcy, hyd⟩⟩ ↦ ⟨⟨⟨hax, hp10⟩, ⟨hxb, hp11⟩⟩,
      ⟨⟨hcy, hp20⟩, ⟨hyd, hp21⟩⟩⟩,
    fun ⟨⟨⟨hax, _⟩, ⟨hxb, _⟩⟩, ⟨⟨hcy, _⟩, ⟨hyd, _⟩⟩⟩ ↦ ⟨⟨hax, hxb⟩, ⟨hcy, hyd⟩⟩⟩

private theorem grid_approx_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (M : ℕ) (hM : 0 < M) :
    ∃ k ∈ Finset.range (M + 1), |x - (k : ℝ) / M| ≤ 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set k : ℕ := Nat.floor (x * M)
  have hk_le : k ≤ M := by
    rw [← Nat.floor_natCast (R := ℝ) M]
    exact Nat.floor_mono (mul_le_of_le_one_left hM_pos.le hx1)
  refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), ?_⟩
  have hk1 : (k : ℝ) ≤ x * M := Nat.floor_le (mul_nonneg hx0 hM_pos.le)
  have hk2 : x * M < (k : ℝ) + 1 := Nat.lt_floor_add_one (x * M)
  have hlo : (k : ℝ) / M ≤ x := (div_le_iff₀ hM_pos).mpr hk1
  have hhi : x < ((k : ℝ) + 1) / M := (lt_div_iff₀ hM_pos).mpr hk2
  rw [abs_sub_le_iff]
  constructor
  · have hsum : ((k : ℝ) + 1) / M = (k : ℝ) / M + 1 / (M : ℝ) := by ring
    linarith
  · have hnonneg : 0 ≤ 1 / (M : ℝ) := by positivity
    linarith

private theorem tendsto_rectDist_of_tendsto {ι : Type*} {F : Filter ι} {μs : ι → Permuton}
    {μ : Permuton} (h : Tendsto μs F (𝓝 μ)) :
    Tendsto (fun i ↦ rectDist (μs i).toSignedMeasure μ.toSignedMeasure) F (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (9 / ε)
  set M : ℕ := N + 1
  have hM_pos_nat : 0 < M := Nat.succ_pos N
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos_nat
  have h9M : (9 : ℝ) / M < ε := by
    rw [div_lt_iff₀ hM_pos]
    have hN1 : (9 : ℝ) / ε < M := hN.trans (by exact_mod_cast Nat.lt_succ_self N)
    linarith [(div_lt_iff₀ hε).mp hN1]
  let g : ℕ → ℝ := fun k ↦ (k : ℝ) / M
  let G : Finset ℕ := Finset.range (M + 1)
  let Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (G ×ˢ G) ×ˢ (G ×ˢ G)
  have hprob : Tendsto (fun i ↦ (μs i).toProbMeasure) F (𝓝 μ.toProbMeasure) :=
    (Permuton.isClosedEmbedding_toProbMeasure.continuous.tendsto μ).comp h
  have hpoint : ∀ q ∈ Q, ∀ᶠ i in F,
      |(μs i).toMeasure.real (Icc (g q.1.1) (g q.1.2) ×ˢ Icc (g q.2.1) (g q.2.2)) -
        μ.toMeasure.real (Icc (g q.1.1) (g q.1.2) ×ˢ Icc (g q.2.1) (g q.2.2))| < 1 / M := by
    intro q _
    set E := Icc (g q.1.1) (g q.1.2) ×ˢ Icc (g q.2.1) (g q.2.2)
    have hfr : (μ.toProbMeasure : Measure (ℝ × ℝ)) (frontier E) = 0 := by
      rw [μ.toMeasure_toProbMeasure]
      exact μ.measure_frontier_Icc_prod_Icc (g q.1.1) (g q.1.2) (g q.2.1) (g q.2.2)
    have ht_meas : Tendsto (fun i ↦ (μs i).toMeasure E) F (𝓝 (μ.toMeasure E)) := by
      simpa only [toMeasure_toProbMeasure] using
        ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hprob hfr
    have ht_real : Tendsto (fun i ↦ (μs i).toMeasure.real E) F (𝓝 (μ.toMeasure.real E)) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ.toMeasure E)).comp ht_meas
    simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp ht_real (1 / M) (one_div_pos.mpr hM_pos)
  have hall : ∀ᶠ i in F, ∀ q ∈ Q,
      |(μs i).toMeasure.real (Icc (g q.1.1) (g q.1.2) ×ˢ Icc (g q.2.1) (g q.2.2)) -
        μ.toMeasure.real (Icc (g q.1.1) (g q.1.2) ×ˢ Icc (g q.2.1) (g q.2.2))| < 1 / M :=
    (Filter.eventually_all_finset Q).mpr hpoint
  filter_upwards [hall] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (rectDist_nonneg _ _)]
  refine lt_of_le_of_lt
    (rectNorm_le_of_forall_Icc (by positivity) fun a b c d _ _ ↦ ?_) h9M
  rw [_root_.sub_apply, toSignedMeasure_apply _ (measurableSet_Icc.prod measurableSet_Icc),
    toSignedMeasure_apply _ (measurableSet_Icc.prod measurableSet_Icc),
    (μs i).measureReal_Icc_eq_clamp a b c d, μ.measureReal_Icc_eq_clamp a b c d]
  set a' := max a 0
  set b' := min b 1
  set c' := max c 0
  set d' := min d 1
  by_cases hab' : a' ≤ b'
  · by_cases hcd' : c' ≤ d'
    · have ha'0 : 0 ≤ a' := le_max_right a 0
      have hc'0 : 0 ≤ c' := le_max_right c 0
      obtain ⟨k₁, hk₁, ha_err⟩ := grid_approx_unit ha'0 (hab'.trans (min_le_right b 1))
        M hM_pos_nat
      obtain ⟨k₂, hk₂, hb_err⟩ := grid_approx_unit (ha'0.trans hab') (min_le_right b 1)
        M hM_pos_nat
      obtain ⟨k₃, hk₃, hc_err⟩ := grid_approx_unit hc'0 (hcd'.trans (min_le_right d 1))
        M hM_pos_nat
      obtain ⟨k₄, hk₄, hd_err⟩ := grid_approx_unit (hc'0.trans hcd') (min_le_right d 1)
        M hM_pos_nat
      have hq_mem : ((k₁, k₂), (k₃, k₄)) ∈ Q :=
        Finset.mk_mem_product (Finset.mk_mem_product hk₁ hk₂) (Finset.mk_mem_product hk₃ hk₄)
      have hgrid := hi ((k₁, k₂), (k₃, k₄)) hq_mem
      have hlip1 := (μs i).abs_measureReal_Icc_sub_le a' b' c' d' (g k₁) (g k₂) (g k₃) (g k₄)
      have hlip2 := μ.abs_measureReal_Icc_sub_le (g k₁) (g k₂) (g k₃) (g k₄) a' b' c' d'
      rw [abs_sub_comm (g k₁) a', abs_sub_comm (g k₂) b', abs_sub_comm (g k₃) c',
        abs_sub_comm (g k₄) d'] at hlip2
      dsimp only [g] at hlip1 hlip2 hgrid
      set x₁ := (μs i).toMeasure.real (Icc a' b' ×ˢ Icc c' d')
      set x₂ := (μs i).toMeasure.real (Icc ((k₁ : ℝ) / M) ((k₂ : ℝ) / M) ×ˢ
        Icc ((k₃ : ℝ) / M) ((k₄ : ℝ) / M))
      set y₁ := μ.toMeasure.real (Icc ((k₁ : ℝ) / M) ((k₂ : ℝ) / M) ×ˢ
        Icc ((k₃ : ℝ) / M) ((k₄ : ℝ) / M))
      set y₂ := μ.toMeasure.real (Icc a' b' ×ˢ Icc c' d')
      have htri : |x₁ - y₂| ≤ |x₁ - x₂| + |x₂ - y₁| + |y₁ - y₂| := by
        calc |x₁ - y₂| = |(x₁ - x₂) + ((x₂ - y₁) + (y₁ - y₂))| := by ring_nf
          _ ≤ |x₁ - x₂| + |(x₂ - y₁) + (y₁ - y₂)| := abs_add_le _ _
          _ ≤ |x₁ - x₂| + (|x₂ - y₁| + |y₁ - y₂|) := add_le_add le_rfl (abs_add_le _ _)
          _ = |x₁ - x₂| + |x₂ - y₁| + |y₁ - y₂| := by ring
      have h9eq : (1 / (M : ℝ) + 1 / M + 1 / M + 1 / M) + 1 / M +
          (1 / (M : ℝ) + 1 / M + 1 / M + 1 / M) = 9 / M := by ring
      linarith
    · have hzero : (μs i).toMeasure.real (Icc a' b' ×ˢ Icc c' d') -
          μ.toMeasure.real (Icc a' b' ×ˢ Icc c' d') = 0 := by
        simp [Set.Icc_eq_empty hcd']
      rw [hzero, abs_zero]
      positivity
  · have hzero : (μs i).toMeasure.real (Icc a' b' ×ˢ Icc c' d') -
        μ.toMeasure.real (Icc a' b' ×ˢ Icc c' d') = 0 := by
      simp [Set.Icc_eq_empty hab']
    rw [hzero, abs_zero]
    positivity

/-- Equip `Permuton` with the rectangular metric
`dist μ ν := rectDist μ.toSignedMeasure ν.toSignedMeasure`, compatible with the weak topology
`Permuton.instTopologicalSpace`. -/
noncomputable instance instMetricSpace : MetricSpace Permuton :=
  MetricSpace.replaceTopology
    { dist := fun μ ν ↦ rectDist μ.toSignedMeasure ν.toSignedMeasure
      dist_self := fun μ ↦ rectDist_self μ.toSignedMeasure
      dist_comm := fun μ ν ↦ rectDist_comm μ.toSignedMeasure ν.toSignedMeasure
      dist_triangle := fun μ ν ξ ↦
        rectDist_triangle μ.toSignedMeasure ν.toSignedMeasure ξ.toSignedMeasure
      eq_of_dist_eq_zero := fun h ↦
        toSignedMeasure_injective ((rectDist_eq_zero_iff _ _).mp h) }
    (by
      let m : MetricSpace Permuton :=
        { dist := fun μ ν ↦ rectDist μ.toSignedMeasure ν.toSignedMeasure
          dist_self := fun μ ↦ rectDist_self μ.toSignedMeasure
          dist_comm := fun μ ν ↦ rectDist_comm μ.toSignedMeasure ν.toSignedMeasure
          dist_triangle := fun μ ν ξ ↦
            rectDist_triangle μ.toSignedMeasure ν.toSignedMeasure ξ.toSignedMeasure
          eq_of_dist_eq_zero := fun h ↦
            toSignedMeasure_injective ((rectDist_eq_zero_iff _ _).mp h) }
      have hcont :
          @Continuous Permuton Permuton Permuton.instTopologicalSpace
            m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace (fun x : Permuton ↦ x) := by
        rw [@continuous_iff_continuousAt Permuton Permuton Permuton.instTopologicalSpace
          m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace]
        intro μ
        change Tendsto (fun x : Permuton ↦ x) (@nhds Permuton Permuton.instTopologicalSpace μ)
          (@nhds Permuton m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace μ)
        rw [@Metric.tendsto_nhds Permuton Permuton m.toPseudoMetricSpace]
        intro ε hε
        have ht := tendsto_rectDist_of_tendsto
          (F := @nhds Permuton Permuton.instTopologicalSpace μ)
          (@tendsto_id Permuton (@nhds Permuton Permuton.instTopologicalSpace μ))
        filter_upwards [ht (Metric.ball_mem_nhds 0 hε)] with ν hν
        change rectDist ν.toSignedMeasure μ.toSignedMeasure < ε
        simpa [Real.dist_eq, abs_of_nonneg (rectDist_nonneg _ _)] using hν
      have ht2 : @T2Space Permuton m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
        let _ := m.toPseudoMetricSpace.toPseudoEMetricSpace
        infer_instance
      let h := @Continuous.homeoOfEquivCompactToT2 Permuton Permuton
        Permuton.instTopologicalSpace
        m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        Permuton.instCompactSpace ht2 (Equiv.refl Permuton) hcont
      refine (TopologicalSpace.ext (funext fun U ↦ propext ?_)).symm
      have himg : (⇑h '' U) = U := by
        have hcoe : (h : Permuton → Permuton) = (fun x ↦ x) := rfl
        rw [hcoe, Set.image_id']
      have hopen := @Homeomorph.isOpen_image Permuton Permuton
        Permuton.instTopologicalSpace
        m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace h U
      rwa [himg] at hopen)

/-- Definitional unfolding of `dist` on `ProbabilityTheory.Permuton`. -/
theorem dist_def (μ ν : Permuton) :
    dist μ ν = rectDist μ.toSignedMeasure ν.toSignedMeasure := by
  rfl

/-- For any two permutons `μ` and `ν` and any `a, b, c, d : ℝ`, the difference of their measures on
`Icc a b ×ˢ Icc c d` is bounded in absolute value by `dist μ ν`. -/
theorem abs_measureReal_sub_le_dist (μ ν : Permuton) (a b c d : ℝ) :
    |μ.toMeasure.real (Icc a b ×ˢ Icc c d) - ν.toMeasure.real (Icc a b ×ˢ Icc c d)| ≤ dist μ ν := by
  have h := abs_apply_Icc_le_rectNorm (μ.toSignedMeasure - ν.toSignedMeasure) a b c d
  simpa only [_root_.sub_apply, toSignedMeasure_apply _ (measurableSet_Icc.prod measurableSet_Icc),
    ← rectDist_def, ← dist_def] using h

/-- If `0 ≤ r` and
`|μ.toMeasure.real (Icc a b ×ˢ Icc c d) - ν.toMeasure.real (Icc a b ×ˢ Icc c d)| ≤ r`
for all `0 ≤ a ≤ b ≤ 1` and `0 ≤ c ≤ d ≤ 1`, then `dist μ ν ≤ r`. -/
theorem dist_le_of_forall_Icc {μ ν : Permuton} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a b c d : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ c → c ≤ d → d ≤ 1 →
      |μ.toMeasure.real (Icc a b ×ˢ Icc c d) - ν.toMeasure.real (Icc a b ×ˢ Icc c d)| ≤ r) :
    dist μ ν ≤ r := by
  rw [dist_def, rectDist_def]
  refine rectNorm_le_of_forall_Icc hr fun a b c d _ _ ↦ ?_
  rw [_root_.sub_apply, toSignedMeasure_apply _ (measurableSet_Icc.prod measurableSet_Icc),
    toSignedMeasure_apply _ (measurableSet_Icc.prod measurableSet_Icc),
    μ.measureReal_Icc_eq_clamp a b c d, ν.measureReal_Icc_eq_clamp a b c d]
  set a' := max a 0
  set b' := min b 1
  set c' := max c 0
  set d' := min d 1
  by_cases hab' : a' ≤ b'
  · by_cases hcd' : c' ≤ d'
    · exact h a' b' c' d' (le_max_right a 0) hab' (min_le_right b 1)
        (le_max_right c 0) hcd' (min_le_right d 1)
    · have hce : Icc c' d' = ∅ := Set.Icc_eq_empty hcd'
      simpa [hce] using hr
  · have hae : Icc a' b' = ∅ := Set.Icc_eq_empty hab'
    simpa [hae] using hr

/-- For any two permutons `μ` and `ν`, the rectangular distance `dist μ ν` is attained at some
closed axis-aligned rectangle `Icc a b ×ˢ Icc c d` with `0 ≤ a ≤ b ≤ 1` and `0 ≤ c ≤ d ≤ 1`. -/
theorem exists_Icc_eq_dist (μ ν : Permuton) :
    ∃ a b c d : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 ∧
      |μ.toMeasure.real (Icc a b ×ˢ Icc c d) -
        ν.toMeasure.real (Icc a b ×ˢ Icc c d)| = dist μ ν := by
  let K : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    { p | (0 ≤ p.1.1 ∧ p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ 1) ∧
          (0 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ 1) }
  have hK_ne : K.Nonempty :=
    ⟨((0, 0), (0, 0)), ⟨⟨le_rfl, le_rfl, zero_le_one⟩, ⟨le_rfl, le_rfl, zero_le_one⟩⟩⟩
  have hK_sub : K ⊆ ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨ha0, hab, hb1⟩, ⟨hc0, hcd, hd1⟩⟩
    exact ⟨⟨⟨ha0, hab.trans hb1⟩, ⟨ha0.trans hab, hb1⟩⟩,
      ⟨⟨hc0, hcd.trans hd1⟩, ⟨hc0.trans hcd, hd1⟩⟩⟩
  have hK_closed : IsClosed K := by
    have h1 : IsClosed { p : (ℝ × ℝ) × (ℝ × ℝ) | 0 ≤ p.1.1 } :=
      isClosed_le continuous_const (continuous_fst.comp continuous_fst)
    have h2 : IsClosed { p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 ≤ p.1.2 } :=
      isClosed_le (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
    have h3 : IsClosed { p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.2 ≤ 1 } :=
      isClosed_le (continuous_snd.comp continuous_fst) continuous_const
    have h4 : IsClosed { p : (ℝ × ℝ) × (ℝ × ℝ) | 0 ≤ p.2.1 } :=
      isClosed_le continuous_const (continuous_fst.comp continuous_snd)
    have h5 : IsClosed { p : (ℝ × ℝ) × (ℝ × ℝ) | p.2.1 ≤ p.2.2 } :=
      isClosed_le (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
    have h6 : IsClosed { p : (ℝ × ℝ) × (ℝ × ℝ) | p.2.2 ≤ 1 } :=
      isClosed_le (continuous_snd.comp continuous_snd) continuous_const
    exact (h1.inter (h2.inter h3)).inter (h4.inter (h5.inter h6))
  have hK_compact : IsCompact K :=
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
      hK_closed hK_sub
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    |μ.toMeasure.real (Icc p.1.1 p.1.2 ×ˢ Icc p.2.1 p.2.2) -
      ν.toMeasure.real (Icc p.1.1 p.1.2 ×ˢ Icc p.2.1 p.2.2)|
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro p ε hε
    refine ⟨ε / 8, by positivity, fun q hq ↦ ?_⟩
    have h1 : dist q.1 p.1 < ε / 8 := (le_max_left _ _).trans_lt hq
    have h2 : dist q.2 p.2 < ε / 8 := (le_max_right _ _).trans_lt hq
    have h11 : |q.1.1 - p.1.1| < ε / 8 := (le_max_left _ _).trans_lt h1
    have h12 : |q.1.2 - p.1.2| < ε / 8 := (le_max_right _ _).trans_lt h1
    have h21 : |q.2.1 - p.2.1| < ε / 8 := (le_max_left _ _).trans_lt h2
    have h22 : |q.2.2 - p.2.2| < ε / 8 := (le_max_right _ _).trans_lt h2
    have hμ := μ.abs_measureReal_Icc_sub_le q.1.1 q.1.2 q.2.1 q.2.2 p.1.1 p.1.2 p.2.1 p.2.2
    have hν := ν.abs_measureReal_Icc_sub_le q.1.1 q.1.2 q.2.1 q.2.2 p.1.1 p.1.2 p.2.1 p.2.2
    rw [Real.dist_eq]
    calc |f q - f p|
        ≤ |(μ.toMeasure.real (Icc q.1.1 q.1.2 ×ˢ Icc q.2.1 q.2.2) -
              ν.toMeasure.real (Icc q.1.1 q.1.2 ×ˢ Icc q.2.1 q.2.2)) -
            (μ.toMeasure.real (Icc p.1.1 p.1.2 ×ˢ Icc p.2.1 p.2.2) -
              ν.toMeasure.real (Icc p.1.1 p.1.2 ×ˢ Icc p.2.1 p.2.2))| :=
          abs_abs_sub_abs_le_abs_sub _ _
      _ = |(μ.toMeasure.real (Icc q.1.1 q.1.2 ×ˢ Icc q.2.1 q.2.2) -
              μ.toMeasure.real (Icc p.1.1 p.1.2 ×ˢ Icc p.2.1 p.2.2)) -
            (ν.toMeasure.real (Icc q.1.1 q.1.2 ×ˢ Icc q.2.1 q.2.2) -
              ν.toMeasure.real (Icc p.1.1 p.1.2 ×ˢ Icc p.2.1 p.2.2))| := by
          ring_nf
      _ ≤ |μ.toMeasure.real (Icc q.1.1 q.1.2 ×ˢ Icc q.2.1 q.2.2) -
              μ.toMeasure.real (Icc p.1.1 p.1.2 ×ˢ Icc p.2.1 p.2.2)| +
            |ν.toMeasure.real (Icc q.1.1 q.1.2 ×ˢ Icc q.2.1 q.2.2) -
              ν.toMeasure.real (Icc p.1.1 p.1.2 ×ˢ Icc p.2.1 p.2.2)| :=
          abs_sub _ _
      _ < ε := by linarith
  obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨ha0, hab, hb1⟩, ⟨hc0, hcd, hd1⟩⟩, hmax⟩ :=
    hK_compact.exists_isMaxOn hK_ne hf_cont.continuousOn
  refine ⟨a, b, c, d, ha0, hab, hb1, hc0, hcd, hd1,
    le_antisymm (abs_measureReal_sub_le_dist μ ν a b c d) ?_⟩
  refine dist_le_of_forall_Icc (abs_nonneg _)
    fun a' b' c' d' ha'0 ha'b' hb'1 hc'0 hc'd' hd'1 ↦ ?_
  have hmem : (((a', b'), (c', d')) : (ℝ × ℝ) × (ℝ × ℝ)) ∈ K :=
    ⟨⟨ha'0, ha'b', hb'1⟩, ⟨hc'0, hc'd', hd'1⟩⟩
  exact hmax hmem

/-! ### 4. Convexity and Diameter of Permuton Space -/

/-- Convexity of the rectangular distance under binary convex mixtures `Permuton.mix`. -/
theorem dist_mix_le (t : unitInterval) (μ₁ μ₂ ν₁ ν₂ : Permuton) :
    dist (mix t μ₁ μ₂) (mix t ν₁ ν₂) ≤ (1 - (t : ℝ)) * dist μ₁ ν₁ + (t : ℝ) * dist μ₂ ν₂ := by
  rw [dist_def, dist_def, dist_def, toSignedMeasure_mix, toSignedMeasure_mix]
  have hsub :
      ((1 - (t : ℝ)) • μ₁.toSignedMeasure + (t : ℝ) • μ₂.toSignedMeasure) -
        ((1 - (t : ℝ)) • ν₁.toSignedMeasure + (t : ℝ) • ν₂.toSignedMeasure) =
      (1 - (t : ℝ)) • (μ₁.toSignedMeasure - ν₁.toSignedMeasure) +
        (t : ℝ) • (μ₂.toSignedMeasure - ν₂.toSignedMeasure) := by
    module
  rw [rectDist_def, hsub]
  refine (rectNorm_add_le _ _).trans ?_
  rw [rectNorm_smul, rectNorm_smul, abs_of_nonneg (unitInterval.one_sub_nonneg t),
    abs_of_nonneg (unitInterval.nonneg t), rectDist_def, rectDist_def]

/-- Strict convexity of the rectangular distance under binary convex mixtures `Permuton.mix`. -/
theorem dist_mix_lt (t : unitInterval) (μ₁ μ₂ ν₁ ν₂ : Permuton) {ε : ℝ}
    (h₁ : dist μ₁ ν₁ < ε) (h₂ : dist μ₂ ν₂ < ε) :
    dist (mix t μ₁ μ₂) (mix t ν₁ ν₂) < ε := by
  have h1_nonneg : 0 ≤ 1 - (t : ℝ) := unitInterval.one_sub_nonneg t
  have h2_nonneg : 0 ≤ (t : ℝ) := unitInterval.nonneg t
  have hsum_lt : (1 - (t : ℝ)) * dist μ₁ ν₁ + (t : ℝ) * dist μ₂ ν₂ <
      (1 - (t : ℝ)) * ε + (t : ℝ) * ε := by
    rcases eq_or_lt_of_le h2_nonneg with ht0 | ht_pos
    · rw [← ht0, zero_mul, zero_mul, add_zero, add_zero]
      exact mul_lt_mul_of_pos_left h₁ (by linarith)
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁.le h1_nonneg)
        (mul_lt_mul_of_pos_left h₂ ht_pos)
  calc dist (mix t μ₁ μ₂) (mix t ν₁ ν₂)
      ≤ (1 - (t : ℝ)) * dist μ₁ ν₁ + (t : ℝ) * dist μ₂ ν₂ := dist_mix_le t μ₁ μ₂ ν₁ ν₂
    _ < (1 - (t : ℝ)) * ε + (t : ℝ) * ε := hsum_lt
    _ = ε := by ring

private theorem measureReal_prod_sub_compl_prod (η : Permuton) {A B : Set (ℝ × ℝ)}
    {A₀ B₀ : Set ℝ} (hA_eq : A = A₀ ×ˢ Set.univ) (hB_eq : B = Set.univ ×ˢ B₀)
    (hA₀ : MeasurableSet A₀) (hB₀ : MeasurableSet B₀) :
    η.toMeasure.real (A₀ ×ˢ B₀) - η.toMeasure.real (A₀ᶜ ×ˢ B₀ᶜ) =
      η.toMeasure.real A - η.toMeasure.real Bᶜ := by
  have hdisj1 : Disjoint (A₀ ×ˢ B₀) (A₀ ×ˢ B₀ᶜ) :=
    disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hunion1 : (A₀ ×ˢ B₀) ∪ (A₀ ×ˢ B₀ᶜ) = A := by
    rw [hA_eq]; ext ⟨x, y⟩; simp only [mem_union, mem_prod, mem_compl_iff, mem_univ]; tauto
  have hsum1 : η.toMeasure.real (A₀ ×ˢ B₀) + η.toMeasure.real (A₀ ×ˢ B₀ᶜ) = η.toMeasure.real A := by
    rw [← measureReal_union hdisj1 (hA₀.prod hB₀.compl), hunion1]
  have hdisj2 : Disjoint (A₀ ×ˢ B₀ᶜ) (A₀ᶜ ×ˢ B₀ᶜ) :=
    disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1
  have hunion2 : (A₀ ×ˢ B₀ᶜ) ∪ (A₀ᶜ ×ˢ B₀ᶜ) = Bᶜ := by
    rw [hB_eq]; ext ⟨x, y⟩; simp only [mem_union, mem_prod, mem_compl_iff, mem_univ]; tauto
  have hsum2 : η.toMeasure.real (A₀ ×ˢ B₀ᶜ) + η.toMeasure.real (A₀ᶜ ×ˢ B₀ᶜ) =
      η.toMeasure.real Bᶜ := by
    rw [← measureReal_union hdisj2 (hA₀.compl.prod hB₀.compl), hunion2]
  linarith

private theorem measureReal_prod_add_compl_prod_le_one (η : Permuton) {A₀ B₀ : Set ℝ}
    (hA₀ : MeasurableSet A₀) (hB₀ : MeasurableSet B₀) :
    η.toMeasure.real (A₀ ×ˢ B₀) + η.toMeasure.real (A₀ᶜ ×ˢ B₀ᶜ) ≤ 1 := by
  have hdisj : Disjoint (A₀ ×ˢ B₀) (A₀ᶜ ×ˢ B₀ᶜ) :=
    disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1
  rw [← measureReal_union hdisj (hA₀.compl.prod hB₀.compl)]
  exact MeasureTheory.measureReal_le_one

private theorem measureReal_fst_prod_univ_eq (μ ν : Permuton) {A₀ : Set ℝ}
    (hA₀ : MeasurableSet A₀) :
    μ.toMeasure.real (A₀ ×ˢ Set.univ) = ν.toMeasure.real (A₀ ×ˢ Set.univ) := by
  have hpre : (A₀ ×ˢ Set.univ : Set (ℝ × ℝ)) = Prod.fst ⁻¹' A₀ := by ext p; simp
  rw [hpre, Measure.real, Measure.real, ← Measure.map_apply measurable_fst hA₀,
    ← Measure.map_apply measurable_fst hA₀]
  change (μ.toMeasure.fst A₀).toReal = (ν.toMeasure.fst A₀).toReal
  rw [μ.fst_toMeasure, ν.fst_toMeasure]

private theorem measureReal_compl_univ_prod_eq (μ ν : Permuton) {B₀ : Set ℝ}
    (hB₀ : MeasurableSet B₀) :
    μ.toMeasure.real (Set.univ ×ˢ B₀)ᶜ = ν.toMeasure.real (Set.univ ×ˢ B₀)ᶜ := by
  have hpre : ((Set.univ ×ˢ B₀ : Set (ℝ × ℝ))ᶜ) = Prod.snd ⁻¹' B₀ᶜ := by
    ext p; simp
  rw [hpre, Measure.real, Measure.real, ← Measure.map_apply measurable_snd hB₀.compl,
    ← Measure.map_apply measurable_snd hB₀.compl]
  change (μ.toMeasure.snd B₀ᶜ).toReal = (ν.toMeasure.snd B₀ᶜ).toReal
  rw [μ.snd_toMeasure, ν.snd_toMeasure]

/-- Every pair of permutons `μ, ν` satisfies `dist μ ν ≤ 1 / 2`. -/
theorem dist_le_half (μ ν : Permuton) : dist μ ν ≤ 1 / 2 := by
  refine dist_le_of_forall_Icc (by norm_num) fun a b c d _ _ _ _ _ _ ↦ ?_
  set A₀ := Icc a b
  set B₀ := Icc c d
  have hA₀ : MeasurableSet A₀ := measurableSet_Icc
  have hB₀ : MeasurableSet B₀ := measurableSet_Icc
  have hμ_diff := measureReal_prod_sub_compl_prod μ (rfl : A₀ ×ˢ Set.univ = _)
    (rfl : Set.univ ×ˢ B₀ = _) hA₀ hB₀
  have hν_diff := measureReal_prod_sub_compl_prod ν (rfl : A₀ ×ˢ Set.univ = _)
    (rfl : Set.univ ×ˢ B₀ = _) hA₀ hB₀
  have hmarg1 := measureReal_fst_prod_univ_eq μ ν hA₀
  have hmarg2 := measureReal_compl_univ_prod_eq μ ν hB₀
  have hμ_sum := measureReal_prod_add_compl_prod_le_one μ hA₀ hB₀
  have hν_sum := measureReal_prod_add_compl_prod_le_one ν hA₀ hB₀
  have hμ1 : 0 ≤ μ.toMeasure.real (A₀ ×ˢ B₀) := measureReal_nonneg
  have hν1 : 0 ≤ ν.toMeasure.real (A₀ ×ˢ B₀) := measureReal_nonneg
  have hμ2 : 0 ≤ μ.toMeasure.real (A₀ᶜ ×ˢ B₀ᶜ) := measureReal_nonneg
  have hν2 : 0 ≤ ν.toMeasure.real (A₀ᶜ ×ˢ B₀ᶜ) := measureReal_nonneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The rectangular distance between the identity permuton `Permuton.id` and the anti-identity
permuton `Permuton.antiId` equals `1 / 2`. -/
theorem dist_id_antiId : dist Permuton.id Permuton.antiId = 1 / 2 := by
  refine le_antisymm (dist_le_half Permuton.id Permuton.antiId) ?_
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hid : Permuton.id.toMeasure.real S = 1 / 2 := by
    rw [Measure.real, Permuton.id_def,
      Measure.map_apply (by fun_prop : Measurable (fun u : ℝ ↦ (u, u))) hS]
    have hpre : ((fun u : ℝ ↦ (u, u)) ⁻¹' S) = Icc (0 : ℝ) (1 / 2) := by
      ext u; simp [S]
    rw [hpre, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Icc_subset_Icc le_rfl (by norm_num)),
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
  have hanti : Permuton.antiId.toMeasure.real S = 0 := by
    rw [Measure.real, Permuton.antiId_def,
      Measure.map_apply (by fun_prop : Measurable (fun u : ℝ ↦ (u, 1 - u))) hS]
    have hpre : ((fun u : ℝ ↦ (u, 1 - u)) ⁻¹' S) = {(1 / 2 : ℝ)} := by
      ext u
      simp only [mem_preimage, S, mem_prod, mem_Icc, mem_singleton_iff]
      exact ⟨fun ⟨⟨_, hu1⟩, ⟨hu2, _⟩⟩ ↦ by linarith,
        fun hu ↦ by rw [hu]; norm_num⟩
    rw [hpre, measure_singleton, ENNReal.toReal_zero]
  have h := abs_measureReal_sub_le_dist Permuton.id Permuton.antiId 0 (1 / 2) 0 (1 / 2)
  rw [hid, hanti] at h
  norm_num at h
  exact h

/-- The diameter of the full space `Set.univ : Set Permuton` under the rectangular metric is
`1 / 2`. -/
theorem diam_univ : Metric.diam (Set.univ : Set Permuton) = 1 / 2 := by
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le (by norm_num) fun μ _ ν _ ↦ dist_le_half μ ν) ?_
  have hbdd : Bornology.IsBounded (Set.univ : Set Permuton) :=
    Metric.isBounded_iff.mpr ⟨1, fun μ _ ν _ ↦ (dist_le_half μ ν).trans (by norm_num)⟩
  have h := Metric.dist_le_diam_of_mem hbdd (Set.mem_univ Permuton.id)
    (Set.mem_univ Permuton.antiId)
  rwa [dist_id_antiId] at h

end Permuton

end ProbabilityTheory
