module

public import PaperLib.Probability.Permuton.Basic
public import PaperLib.Probability.Permuton.Empirical
public import PaperLib.Probability.Permuton.OrderFunction
public import PaperLib.Probability.Permuton.PatternDensity

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.MeasureTheory.Measure.Real
/-!
# Permuton Cut Distance, Pattern-Density Determinacy, and Equivalence of Topologies

Develops the **rectangle cut distance** `Permuton.cutDist` on `Permuton` and the equivalence of
weak convergence, cut-distance convergence, and convergence of all finite pattern densities
`Permuton.patternDensity` (from `PaperLib.Probability.Permuton.PatternDensity`) on `Permuton`
under standard Lean axioms (Hoppen, Kohayakawa, Moreira, Ráth, and Sampaio, 2013, Lemma 5.3),
plus quantitative Lipschitz stability of `Permuton.ofMeasurePreserving` under uniform
perturbations.

## Main declarations

* `ProbabilityTheory.Permuton.cutDist`, `ProbabilityTheory.Permuton.cutDist_eq_zero_iff`,
  `ProbabilityTheory.Permuton.abs_sklarCopula_sub_le_cutDist`,
  `ProbabilityTheory.Permuton.cutDist_le_four_mul_sSup_sklarCopula`: copula uniform bounds.
* `ProbabilityTheory.Permuton.continuous_cutDist`,
  `ProbabilityTheory.Permuton.tendsto_iff_cutDist_tendsto`,
  `ProbabilityTheory.Permuton.abs_patternDensity_sub_le_grid`,
  `ProbabilityTheory.Permuton.eq_of_forall_patternDensity_eq`,
  `ProbabilityTheory.Permuton.tendsto_iff_forall_patternDensity_tendsto`: topology equivalence.
* `ProbabilityTheory.Permuton.cutDist_ofMeasurePreserving_le`,
  `ProbabilityTheory.Permuton.tendsto_ofMeasurePreserving_of_tendstoUniformlyOn`: graph stability.
-/
public section
noncomputable section
open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal
namespace ProbabilityTheory
namespace Permuton
/-! ### 1. Rectangle Cut Distance and Copula Comparison -/

private lemma mul_mem_Icc_zero_one {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : a * b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

private lemma abs_sub_le_one_of_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

private lemma measureReal_mem_Icc (μ : Permuton) (s : Set (ℝ × ℝ)) :
    μ.toMeasure.real s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (subset_univ s)).trans_eq probReal_univ⟩

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [hsum, Finset.sum_insert hat, integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_sum_finset t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private def cutDistSet (μ ν : Permuton) : Set ℝ :=
  { r : ℝ | ∃ x₁ x₂ y₁ y₂ : ℝ, 0 ≤ x₁ ∧ x₁ ≤ x₂ ∧ x₂ ≤ 1 ∧ 0 ≤ y₁ ∧ y₁ ≤ y₂ ∧ y₂ ≤ 1 ∧
      r = |μ.toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) -
            ν.toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂)| }

private lemma cutDistSet_nonempty (μ ν : Permuton) : (cutDistSet μ ν).Nonempty :=
  ⟨_, 0, 0, 0, 0, le_rfl, le_rfl, zero_le_one, le_rfl, le_rfl, zero_le_one, rfl⟩

private lemma cutDistSet_bddAbove (μ ν : Permuton) : BddAbove (cutDistSet μ ν) :=
  ⟨1, fun _ ⟨_, _, _, _, _, _, _, _, _, _, hr⟩ ↦
    hr ▸ abs_sub_le_one_of_mem_Icc (measureReal_mem_Icc μ _) (measureReal_mem_Icc ν _)⟩

/-- The **rectangle cut distance** `Permuton.cutDist μ ν` between two permutons, defined as the
supremum of `|μ(R) - ν(R)|` over all closed subrectangles
`R = [x₁, x₂] × [y₁, y₂] ⊆ [0, 1] × [0, 1]`. -/
def cutDist (μ ν : Permuton) : ℝ :=
  sSup { r : ℝ | ∃ x₁ x₂ y₁ y₂ : ℝ,
      0 ≤ x₁ ∧ x₁ ≤ x₂ ∧ x₂ ≤ 1 ∧ 0 ≤ y₁ ∧ y₁ ≤ y₂ ∧ y₂ ≤ 1 ∧
      r = |μ.toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) -
            ν.toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂)| }

/-- Definitional unfolding of `Permuton.cutDist`. -/
theorem cutDist_def (μ ν : Permuton) :
    cutDist μ ν =
      sSup { r : ℝ | ∃ x₁ x₂ y₁ y₂ : ℝ,
          0 ≤ x₁ ∧ x₁ ≤ x₂ ∧ x₂ ≤ 1 ∧ 0 ≤ y₁ ∧ y₁ ≤ y₂ ∧ y₂ ≤ 1 ∧
          r = |μ.toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) -
                ν.toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂)| } := by rfl

/-- Every closed subrectangle `[x₁, x₂] × [y₁, y₂] ⊆ [0, 1]²` has mass difference bounded by
`cutDist μ ν`. -/
theorem abs_measureReal_Icc_prod_Icc_sub_le_cutDist (μ ν : Permuton) {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hx₂ : x₂ ≤ 1)
    (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) (hy₂ : y₂ ≤ 1) :
    |μ.toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) -
      ν.toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂)| ≤ cutDist μ ν :=
  le_csSup (cutDistSet_bddAbove μ ν) ⟨x₁, x₂, y₁, y₂, hx₁, hx, hx₂, hy₁, hy, hy₂, rfl⟩

/-- Least-upper-bound characterization of `cutDist μ ν ≤ c`. -/
theorem cutDist_le_iff {μ ν : Permuton} {c : ℝ} :
    cutDist μ ν ≤ c ↔
      ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ 1 → 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 1 →
        |μ.toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) -
          ν.toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂)| ≤ c :=
  ⟨fun h _ _ _ _ hx₁ hx hx₂ hy₁ hy hy₂ ↦
      (abs_measureReal_Icc_prod_Icc_sub_le_cutDist μ ν hx₁ hx hx₂ hy₁ hy hy₂).trans h,
    fun h ↦ csSup_le (cutDistSet_nonempty μ ν)
      fun _ ⟨_, _, _, _, hx₁, hx, hx₂, hy₁, hy, hy₂, hr⟩ ↦ hr ▸ h hx₁ hx hx₂ hy₁ hy hy₂⟩

/-- Rectangle cut distance is nonnegative. -/
theorem cutDist_nonneg (μ ν : Permuton) : 0 ≤ cutDist μ ν :=
  (abs_nonneg _).trans
    (abs_measureReal_Icc_prod_Icc_sub_le_cutDist μ ν le_rfl le_rfl zero_le_one
      le_rfl le_rfl zero_le_one)

/-- Rectangle cut distance from a permuton to itself is `0`. -/
@[simp, grind =]
theorem cutDist_self (μ : Permuton) : cutDist μ μ = 0 :=
  le_antisymm (cutDist_le_iff.mpr fun _ _ _ _ _ _ _ _ _ _ ↦ by simp) (cutDist_nonneg μ μ)

/-- Rectangle cut distance is symmetric. -/
theorem cutDist_comm (μ ν : Permuton) : cutDist μ ν = cutDist ν μ := by
  refine le_antisymm (cutDist_le_iff.mpr ?_) (cutDist_le_iff.mpr ?_) <;>
    intro x₁ x₂ y₁ y₂ hx₁ hx hx₂ hy₁ hy hy₂ <;> rw [abs_sub_comm]
  · exact abs_measureReal_Icc_prod_Icc_sub_le_cutDist ν μ hx₁ hx hx₂ hy₁ hy hy₂
  · exact abs_measureReal_Icc_prod_Icc_sub_le_cutDist μ ν hx₁ hx hx₂ hy₁ hy hy₂

/-- Triangle inequality for rectangle cut distance. -/
theorem cutDist_triangle (μ ν ρ : Permuton) : cutDist μ ρ ≤ cutDist μ ν + cutDist ν ρ :=
  cutDist_le_iff.mpr fun _ _ _ _ hx₁ hx hx₂ hy₁ hy hy₂ ↦
    (abs_sub_le _ (ν.toMeasure.real _) _).trans
      (add_le_add (abs_measureReal_Icc_prod_Icc_sub_le_cutDist μ ν hx₁ hx hx₂ hy₁ hy hy₂)
        (abs_measureReal_Icc_prod_Icc_sub_le_cutDist ν ρ hx₁ hx hx₂ hy₁ hy hy₂))

/-- Rectangle cut distance is at most `1`. -/
theorem cutDist_le_one (μ ν : Permuton) : cutDist μ ν ≤ 1 :=
  cutDist_le_iff.mpr fun _ _ _ _ _ _ _ _ _ _ ↦
    abs_sub_le_one_of_mem_Icc (measureReal_mem_Icc μ _) (measureReal_mem_Icc ν _)

private lemma ae_fst_ne (μ : Permuton) (a : ℝ) : ∀ᵐ p ∂μ.toMeasure, p.1 ≠ a := by
  rw [ae_iff]
  have hpre : Prod.fst ⁻¹' ({a} : Set ℝ) = {p : ℝ × ℝ | ¬ p.1 ≠ a} := by ext ⟨x, y⟩; simp
  rw [← hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton a),
    μ.isPermuton.isCoupling.measurePreserving_fst.map_eq, measure_singleton]

private lemma ae_snd_ne (μ : Permuton) (b : ℝ) : ∀ᵐ p ∂μ.toMeasure, p.2 ≠ b := by
  rw [ae_iff]
  have hpre : Prod.snd ⁻¹' ({b} : Set ℝ) = {p : ℝ × ℝ | ¬ p.2 ≠ b} := by ext ⟨x, y⟩; simp
  rw [← hpre, ← Measure.map_apply measurable_snd (measurableSet_singleton b),
    μ.isPermuton.isCoupling.measurePreserving_snd.map_eq, measure_singleton]

/-- Inclusion-exclusion formula expressing the `μ`-mass of any closed subrectangle
`[x₁, x₂] × [y₁, y₂] ⊆ [0, 1]²` as `(sklarCopula μ.toMeasure).rectVol`. -/
theorem measureReal_Icc_prod_Icc_eq_rectVol (μ : Permuton) {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hx₂ : x₂ ≤ 1)
    (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) (hy₂ : y₂ ≤ 1) :
    μ.toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) =
      (sklarCopula μ.toMeasure).rectVol
        ⟨x₁, hx₁, hx.trans hx₂⟩ ⟨x₂, hx₁.trans hx, hx₂⟩
        ⟨y₁, hy₁, hy.trans hy₂⟩ ⟨y₂, hy₁.trans hy, hy₂⟩ := by
  have hae : (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂ : Set (ℝ × ℝ)) =ᵐ[μ.toMeasure]
      Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₂ := by
    by_cases hxeq : x₁ = x₂
    · subst hxeq; rw [Set.Ioc_self, Set.empty_prod]
      filter_upwards [ae_fst_ne μ x₁] with p hp
      exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ absurd (le_antisymm h2 h1) hp, False.elim⟩
    · by_cases hyeq : y₁ = y₂
      · subst hyeq; rw [Set.Ioc_self, Set.prod_empty]
        filter_upwards [ae_snd_ne μ y₁] with p hp
        exact ⟨fun ⟨_, ⟨h1, h2⟩⟩ ↦ absurd (le_antisymm h2 h1) hp, False.elim⟩
      · filter_upwards [ae_fst_ne μ x₁, ae_snd_ne μ y₁] with p hpx hpy
        simp only [mem_prod, mem_Icc, mem_Ioc]
        exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦
            ⟨⟨lt_of_le_of_ne h1 hpx.symm, h2⟩, ⟨lt_of_le_of_ne h3 hpy.symm, h4⟩⟩,
          fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h1.le, h2⟩, ⟨h3.le, h4⟩⟩⟩
  have hsdiff_x : Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₂ =
      (Set.Iic x₂ ×ˢ Set.Ioc y₁ y₂) \ (Set.Iic x₁ ×ˢ Set.Ioc y₁ y₂) := by
    ext ⟨a, b⟩; simp only [mem_prod, mem_Ioc, Set.mem_sdiff, mem_Iic]
    exact ⟨fun ⟨⟨h1, h2⟩, hb⟩ ↦ ⟨⟨h2, hb⟩, fun ⟨h3, _⟩ ↦ h1.not_ge h3⟩,
      fun ⟨⟨h2, hb⟩, hn⟩ ↦ ⟨⟨lt_of_not_ge fun h3 ↦ hn ⟨h3, hb⟩, h2⟩, hb⟩⟩
  have hsdiff_y : ∀ x : ℝ, Set.Iic x ×ˢ Set.Ioc y₁ y₂ =
      (Set.Iic x ×ˢ Set.Iic y₂) \ (Set.Iic x ×ˢ Set.Iic y₁) := fun x ↦ by
    ext ⟨a, b⟩; simp only [mem_prod, mem_Iic, mem_Ioc, Set.mem_sdiff]
    exact ⟨fun ⟨ha, h1, h2⟩ ↦ ⟨⟨ha, h2⟩, fun ⟨_, h3⟩ ↦ h1.not_ge h3⟩,
      fun ⟨⟨ha, h2⟩, hn⟩ ↦ ⟨ha, lt_of_not_ge fun h3 ↦ hn ⟨ha, h3⟩, h2⟩⟩
  rw [measureReal_congr hae, hsdiff_x,
    measureReal_sdiff (Set.prod_mono (Set.Iic_subset_Iic.mpr hx) Subset.rfl)
      (measurableSet_Iic.prod measurableSet_Ioc),
    hsdiff_y x₂, hsdiff_y x₁,
    measureReal_sdiff (Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.mpr hy))
      (measurableSet_Iic.prod measurableSet_Iic),
    measureReal_sdiff (Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.mpr hy))
      (measurableSet_Iic.prod measurableSet_Iic)]
  simp only [← jointCdf_def, jointCdf_toMeasure, ofCopula_symm_apply]
  rw [Copula.cdf_of_mem_Icc _ ⟨hx₁.trans hx, hx₂⟩ ⟨hy₁.trans hy, hy₂⟩,
    Copula.cdf_of_mem_Icc _ ⟨hx₁.trans hx, hx₂⟩ ⟨hy₁, hy.trans hy₂⟩,
    Copula.cdf_of_mem_Icc _ ⟨hx₁, hx.trans hx₂⟩ ⟨hy₁.trans hy, hy₂⟩,
    Copula.cdf_of_mem_Icc _ ⟨hx₁, hx.trans hx₂⟩ ⟨hy₁, hy.trans hy₂⟩, Copula.rectVol_def]
  ring

/-- On anchored rectangles `[0, u] × [0, v]`, `μ.toMeasure.real` coincides with `sklarCopula`. -/
theorem measureReal_Icc_zero_prod_Icc_zero_eq_sklarCopula (μ : Permuton) (u v : unitInterval) :
    μ.toMeasure.real (Set.Icc 0 (u : ℝ) ×ˢ Set.Icc 0 (v : ℝ)) =
      (sklarCopula μ.toMeasure) u v := by
  have hae : (Set.Icc 0 (u : ℝ) ×ˢ Set.Icc 0 (v : ℝ) : Set (ℝ × ℝ)) =ᵐ[μ.toMeasure]
      Set.Iic (u : ℝ) ×ˢ Set.Iic (v : ℝ) := by
    filter_upwards [μ.ae_mem_Icc] with p hp
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.2, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hp.1.1, h1⟩, ⟨hp.2.1, h2⟩⟩⟩
  rw [measureReal_congr hae, ← jointCdf_def, jointCdf_toMeasure, ofCopula_symm_apply,
    Copula.cdf_coe]

/-- Pointwise copula differences are bounded above by `cutDist μ ν`. -/
theorem abs_sklarCopula_sub_le_cutDist (μ ν : Permuton) (u v : unitInterval) :
    |(sklarCopula μ.toMeasure) u v - (sklarCopula ν.toMeasure) u v| ≤ cutDist μ ν := by
  rw [← measureReal_Icc_zero_prod_Icc_zero_eq_sklarCopula μ u v,
    ← measureReal_Icc_zero_prod_Icc_zero_eq_sklarCopula ν u v]
  exact abs_measureReal_Icc_prod_Icc_sub_le_cutDist μ ν le_rfl (unitInterval.nonneg u)
    (unitInterval.le_one u) le_rfl (unitInterval.nonneg v) (unitInterval.le_one v)

/-- Any uniform bound `M` on `|C_μ(u, v) - C_ν(u, v)|` over `unitInterval²` yields
`cutDist μ ν ≤ 4 * M` via inclusion-exclusion. -/
theorem cutDist_le_four_mul_of_forall_sklarCopula_le (μ ν : Permuton) {M : ℝ}
    (h : ∀ u v : unitInterval,
      |(sklarCopula μ.toMeasure) u v - (sklarCopula ν.toMeasure) u v| ≤ M) :
    cutDist μ ν ≤ 4 * M := by
  refine cutDist_le_iff.mpr fun x₁ x₂ y₁ y₂ hx₁ hx hx₂ hy₁ hy hy₂ ↦ ?_
  rw [measureReal_Icc_prod_Icc_eq_rectVol μ hx₁ hx hx₂ hy₁ hy hy₂,
    measureReal_Icc_prod_Icc_eq_rectVol ν hx₁ hx hx₂ hy₁ hy hy₂,
    Copula.rectVol_def, Copula.rectVol_def]
  have h1 := abs_le.mp (h ⟨x₂, hx₁.trans hx, hx₂⟩ ⟨y₂, hy₁.trans hy, hy₂⟩)
  have h2 := abs_le.mp (h ⟨x₂, hx₁.trans hx, hx₂⟩ ⟨y₁, hy₁, hy.trans hy₂⟩)
  have h3 := abs_le.mp (h ⟨x₁, hx₁, hx.trans hx₂⟩ ⟨y₂, hy₁.trans hy, hy₂⟩)
  have h4 := abs_le.mp (h ⟨x₁, hx₁, hx.trans hx₂⟩ ⟨y₁, hy₁, hy.trans hy₂⟩)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Comparison between `cutDist` and the uniform copula distance:
`cutDist μ ν ≤ 4 * ‖C_μ - C_ν‖_∞`. -/
theorem cutDist_le_four_mul_sSup_sklarCopula (μ ν : Permuton) :
    cutDist μ ν ≤
      4 * sSup { r : ℝ | ∃ u v : unitInterval,
        r = |(sklarCopula μ.toMeasure) u v - (sklarCopula ν.toMeasure) u v| } := by
  have hbdd : BddAbove { r : ℝ | ∃ u v : unitInterval,
      r = |(sklarCopula μ.toMeasure) u v - (sklarCopula ν.toMeasure) u v| } :=
    ⟨1, fun _ ⟨u, v, h⟩ ↦ h ▸ abs_sub_le_one_of_mem_Icc
      ((sklarCopula μ.toMeasure).mem_Icc u v) ((sklarCopula ν.toMeasure).mem_Icc u v)⟩
  exact cutDist_le_four_mul_of_forall_sklarCopula_le μ ν fun u v ↦ le_csSup hbdd ⟨u, v, rfl⟩

/-- Separation: `cutDist μ ν = 0` if and only if `μ = ν`. -/
@[simp, grind =]
theorem cutDist_eq_zero_iff {μ ν : Permuton} : cutDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cutDist_self μ⟩
  apply ofCopula.symm.injective
  rw [ofCopula_symm_apply, ofCopula_symm_apply]
  ext u v
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((abs_sklarCopula_sub_le_cutDist μ ν u v).trans_eq h))

/-- Quantitative distinctness witness: `1 / 2 ≤ cutDist Permuton.id Permuton.antiId`. -/
theorem half_le_cutDist_id_antiId : (1 / 2 : ℝ) ≤ cutDist Permuton.id Permuton.antiId := by
  let u : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hid : sklarCopula Permuton.id.toMeasure = Copula.frechetUpper := by
    rw [← ofCopula_symm_apply, ← ofCopula_frechetUpper, Equiv.symm_apply_apply]
  have hanti : sklarCopula Permuton.antiId.toMeasure = Copula.frechetLower := by
    rw [← ofCopula_symm_apply, ← ofCopula_frechetLower, Equiv.symm_apply_apply]
  have h := abs_sklarCopula_sub_le_cutDist Permuton.id Permuton.antiId u u
  rw [hid, hanti, Copula.frechetUpper_apply, Copula.frechetLower_apply] at h
  norm_num [u] at h
  exact h

/-- Strict positivity witness: `0 < cutDist Permuton.id Permuton.antiId`. -/
theorem cutDist_id_antiId_pos : 0 < cutDist Permuton.id Permuton.antiId :=
  lt_of_lt_of_le (by norm_num) half_le_cutDist_id_antiId

/-! ### 2. Equivalence of Weak, Cut-Distance, and Pattern-Density Convergence -/

private lemma tendsto_iff_forall_continuous_tendsto {X ι α : Type*} [TopologicalSpace X]
    [CompactSpace X] {Y : α → Type*} [∀ a, TopologicalSpace (Y a)]
    [∀ a, T2Space (Y a)] {F : ∀ a, X → Y a} {x₀ : X} (hcont : ∀ a, Continuous (F a))
    (hsep : ∀ ν : X, (∀ a, F a ν = F a x₀) → ν = x₀) {l : Filter ι} {x : ι → X} :
    Tendsto x l (𝓝 x₀) ↔ ∀ a, Tendsto (fun i ↦ F a (x i)) l (𝓝 (F a x₀)) := by
  refine ⟨fun h a ↦ (hcont a).continuousAt.tendsto.comp h, fun h ↦ ?_⟩
  rw [tendsto_nhds]
  intro U hU hx₀
  by_contra hnot
  have hfreq : ∃ᶠ y in Filter.map x l, y ∈ Uᶜ := fun hev ↦
    hnot (by filter_upwards [hev] with i hi; exact not_not.mp hi)
  obtain ⟨ν, hνU, hcl⟩ := hU.isClosed_compl.isCompact.exists_clusterPt_of_frequently hfreq
  have : NeBot (𝓝 ν ⊓ Filter.map x l) := hcl
  have heq : ∀ a, F a ν = F a x₀ := fun a ↦
    tendsto_nhds_unique ((hcont a).continuousAt.tendsto.mono_left inf_le_left)
      ((Filter.tendsto_map'_iff.mpr (h a)).mono_left inf_le_right)
  exact hνU (hsep ν heq ▸ hx₀)

private def rampFun (a ε t : ℝ) : ℝ :=
  (Set.projIcc 0 1 zero_le_one ((a + ε - t) / ε) : ℝ)

private lemma continuous_rampFun (a ε : ℝ) : Continuous (rampFun a ε) :=
  continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))

private lemma rampFun_mem_Icc (a ε t : ℝ) : rampFun a ε t ∈ Set.Icc (0 : ℝ) 1 :=
  (Set.projIcc 0 1 zero_le_one ((a + ε - t) / ε)).2

private lemma rampFun_eq_one_of_le {a ε t : ℝ} (hε : 0 < ε) (ht : t ≤ a) :
    rampFun a ε t = 1 := by
  unfold rampFun; rw [Set.projIcc_of_right_le zero_le_one ((le_div_iff₀ hε).mpr (by linarith))]

private lemma rampFun_eq_zero_of_ge {a ε t : ℝ} (hε : 0 < ε) (ht : a + ε ≤ t) :
    rampFun a ε t = 0 := by
  unfold rampFun
  rw [Set.projIcc_of_le_left zero_le_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]

private lemma measureReal_unitUniformMeasure_Icc_le {a b : ℝ} (hab : a ≤ b) :
    unitUniformMeasure.real (Set.Icc a b) ≤ b - a := by
  rw [unitUniformMeasure_def, measureReal_def, Measure.restrict_apply measurableSet_Icc]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono inter_subset_left).trans_eq Real.volume_Icc)).trans_eq
    (ENNReal.toReal_ofReal (sub_nonneg.mpr hab))

/-- Pointwise evaluation `(sklarCopula μ.toMeasure) u v` is continuous on `Permuton` with respect
to the weak topology. -/
theorem continuous_sklarCopula_apply (u v : unitInterval) :
    Continuous (fun μ : Permuton ↦ (sklarCopula μ.toMeasure) u v) := by
  rw [continuous_iff_continuousAt]
  intro μ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro δ hδ
  let ε : ℝ := δ / 6
  have hε : 0 < ε := by positivity
  have hε_eq : ε = δ / 6 := rfl
  let fHi : (ℝ × ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun p : ℝ × ℝ ↦ rampFun u ε p.1 * rampFun v ε p.2,
        (continuous_rampFun u ε |>.comp continuous_fst).mul
          (continuous_rampFun v ε |>.comp continuous_snd)⟩ 1
      (fun p q ↦ by
        simpa [Real.dist_eq] using abs_sub_le_one_of_mem_Icc
          (mul_mem_Icc_zero_one (rampFun_mem_Icc u ε p.1) (rampFun_mem_Icc v ε p.2))
          (mul_mem_Icc_zero_one (rampFun_mem_Icc u ε q.1) (rampFun_mem_Icc v ε q.2)))
  let fLo : (ℝ × ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun p : ℝ × ℝ ↦ rampFun ((u : ℝ) - ε) ε p.1 * rampFun ((v : ℝ) - ε) ε p.2,
        (continuous_rampFun ((u : ℝ) - ε) ε |>.comp continuous_fst).mul
          (continuous_rampFun ((v : ℝ) - ε) ε |>.comp continuous_snd)⟩ 1
      (fun p q ↦ by
        simpa [Real.dist_eq] using abs_sub_le_one_of_mem_Icc
          (mul_mem_Icc_zero_one (rampFun_mem_Icc _ ε p.1) (rampFun_mem_Icc _ ε p.2))
          (mul_mem_Icc_zero_one (rampFun_mem_Icc _ ε q.1) (rampFun_mem_Icc _ ε q.2)))
  have hfHi_int : ∀ ξ : Permuton, Integrable (fun p ↦ fHi p) ξ.toMeasure :=
    fun ξ ↦ fHi.integrable (μ := ξ.toMeasure)
  have hfLo_int : ∀ ξ : Permuton, Integrable (fun p ↦ fLo p) ξ.toMeasure :=
    fun ξ ↦ fLo.integrable (μ := ξ.toMeasure)
  have h_sandwich : ∀ ν : Permuton,
      ∫ p, fLo p ∂ν.toMeasure ≤ (sklarCopula ν.toMeasure) u v ∧
      (sklarCopula ν.toMeasure) u v ≤ ∫ p, fHi p ∂ν.toMeasure := fun ν ↦ by
    have hCop : (sklarCopula ν.toMeasure) u v =
        ν.toMeasure.real (Set.Iic (u : ℝ) ×ˢ Set.Iic (v : ℝ)) := by
      rw [← jointCdf_def, jointCdf_toMeasure, ofCopula_symm_apply, Copula.cdf_coe]
    rw [hCop, ← integral_indicator_one (measurableSet_Iic.prod measurableSet_Iic)]
    have hint_ind : Integrable
        ((Set.Iic (u : ℝ) ×ˢ Set.Iic (v : ℝ)).indicator (1 : (ℝ × ℝ) → ℝ)) ν.toMeasure :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_Iic.prod measurableSet_Iic)
    refine ⟨integral_mono (hfLo_int ν) hint_ind fun p ↦ ?_,
      integral_mono hint_ind (hfHi_int ν) fun p ↦ ?_⟩
    · by_cases hp : p ∈ Set.Iic (u : ℝ) ×ˢ Set.Iic (v : ℝ)
      · rw [Set.indicator_of_mem hp, Pi.one_apply]
        exact (mul_mem_Icc_zero_one (rampFun_mem_Icc _ ε p.1) (rampFun_mem_Icc _ ε p.2)).2
      · rw [Set.indicator_of_notMem hp]
        simp only [mem_prod, mem_Iic, not_and_or, not_le] at hp
        rcases hp with hpu | hpv
        · change rampFun ((u : ℝ) - ε) ε p.1 * rampFun ((v : ℝ) - ε) ε p.2 ≤ 0
          rw [rampFun_eq_zero_of_ge hε (by linarith), zero_mul]
        · change rampFun ((u : ℝ) - ε) ε p.1 * rampFun ((v : ℝ) - ε) ε p.2 ≤ 0
          rw [rampFun_eq_zero_of_ge (a := (v : ℝ) - ε) hε (by linarith), mul_zero]
    · by_cases hp : p ∈ Set.Iic (u : ℝ) ×ˢ Set.Iic (v : ℝ)
      · rw [Set.indicator_of_mem hp, Pi.one_apply]
        change 1 ≤ rampFun u ε p.1 * rampFun v ε p.2
        rw [rampFun_eq_one_of_le hε hp.1, rampFun_eq_one_of_le hε hp.2, mul_one]
      · rw [Set.indicator_of_notMem hp]
        exact (mul_mem_Icc_zero_one (rampFun_mem_Icc u ε p.1) (rampFun_mem_Icc v ε p.2)).1
  have hgap : ∫ p, fHi p ∂μ₀.toMeasure - ∫ p, fLo p ∂μ₀.toMeasure ≤ 4 * ε := by
    rw [← integral_sub (hfHi_int μ₀) (hfLo_int μ₀)]
    let Sx : Set (ℝ × ℝ) := Set.Icc ((u : ℝ) - ε) ((u : ℝ) + ε) ×ˢ Set.univ
    let Sy : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc ((v : ℝ) - ε) ((v : ℝ) + ε)
    have hint_Sx : Integrable (Sx.indicator (fun _ ↦ (1 : ℝ))) μ₀.toMeasure :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_Icc.prod MeasurableSet.univ)
    have hint_Sy : Integrable (Sy.indicator (fun _ ↦ (1 : ℝ))) μ₀.toMeasure :=
      (integrable_const (1 : ℝ)).indicator (MeasurableSet.univ.prod measurableSet_Icc)
    have hpt : ∀ p : ℝ × ℝ, fHi p - fLo p ≤
        Sx.indicator (fun _ ↦ (1 : ℝ)) p + Sy.indicator (fun _ ↦ (1 : ℝ)) p := fun p ↦ by
      have hhi : fHi p ≤ 1 :=
        (mul_mem_Icc_zero_one (rampFun_mem_Icc u ε p.1) (rampFun_mem_Icc v ε p.2)).2
      have hlo : 0 ≤ fLo p :=
        (mul_mem_Icc_zero_one (rampFun_mem_Icc _ ε p.1) (rampFun_mem_Icc _ ε p.2)).1
      by_cases hx : p.1 ∈ Set.Icc ((u : ℝ) - ε) ((u : ℝ) + ε)
      · have h1 : Sx.indicator (fun _ ↦ (1 : ℝ)) p = 1 :=
          Set.indicator_of_mem (⟨hx, trivial⟩ : p ∈ Sx) _
        have h2 : 0 ≤ Sy.indicator (fun _ ↦ (1 : ℝ)) p :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p
        linarith
      · by_cases hy : p.2 ∈ Set.Icc ((v : ℝ) - ε) ((v : ℝ) + ε)
        · have h1 : Sy.indicator (fun _ ↦ (1 : ℝ)) p = 1 :=
            Set.indicator_of_mem (⟨trivial, hy⟩ : p ∈ Sy) _
          have h2 : 0 ≤ Sx.indicator (fun _ ↦ (1 : ℝ)) p :=
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p
          linarith
        · have hsame : ∀ (a t : ℝ), t ∉ Set.Icc (a - ε) (a + ε) →
              rampFun a ε t = rampFun (a - ε) ε t := fun a t ht ↦ by
            simp only [mem_Icc, not_and_or, not_le] at ht
            rcases ht with hlt | hgt
            · rw [rampFun_eq_one_of_le hε (by linarith), rampFun_eq_one_of_le hε hlt.le]
            · rw [rampFun_eq_zero_of_ge hε hgt.le, rampFun_eq_zero_of_ge hε (by linarith)]
          have heq : fHi p - fLo p = 0 := by
            change rampFun u ε p.1 * rampFun v ε p.2 -
              rampFun ((u : ℝ) - ε) ε p.1 * rampFun ((v : ℝ) - ε) ε p.2 = 0
            rw [hsame u p.1 hx, hsame v p.2 hy, sub_self]
          rw [heq]
          exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p)
    have hx_m : μ₀.toMeasure.real Sx ≤ 2 * ε := by
      have hpre : Prod.fst ⁻¹' Set.Icc ((u : ℝ) - ε) ((u : ℝ) + ε) = Sx := by
        ext ⟨a, b⟩; simp [Sx]
      rw [← hpre, ← map_measureReal_apply measurable_fst measurableSet_Icc,
        μ₀.isPermuton.isCoupling.measurePreserving_fst.map_eq]
      exact (measureReal_unitUniformMeasure_Icc_le (by linarith)).trans_eq (by ring)
    have hy_m : μ₀.toMeasure.real Sy ≤ 2 * ε := by
      have hpre : Prod.snd ⁻¹' Set.Icc ((v : ℝ) - ε) ((v : ℝ) + ε) = Sy := by
        ext ⟨a, b⟩; simp [Sy]
      rw [← hpre, ← map_measureReal_apply measurable_snd measurableSet_Icc,
        μ₀.isPermuton.isCoupling.measurePreserving_snd.map_eq]
      exact (measureReal_unitUniformMeasure_Icc_le (by linarith)).trans_eq (by ring)
    have hint_le : ∫ p, (fHi p - fLo p) ∂μ₀.toMeasure ≤
        ∫ p, (Sx.indicator (fun _ ↦ (1 : ℝ)) p + Sy.indicator (fun _ ↦ (1 : ℝ)) p)
          ∂μ₀.toMeasure := integral_mono ((hfHi_int μ₀).sub (hfLo_int μ₀))
            (hint_Sx.add hint_Sy) hpt
    rw [integral_add hint_Sx hint_Sy,
      integral_indicator_const _ (measurableSet_Icc.prod MeasurableSet.univ),
      integral_indicator_const _ (MeasurableSet.univ.prod measurableSet_Icc),
      smul_eq_mul, mul_one, smul_eq_mul, mul_one] at hint_le
    linarith
  have hcont_hi := (tendsto_iff_forall_integral_tendsto.mp (tendsto_id (x := 𝓝 μ₀))) fHi
  have hcont_lo := (tendsto_iff_forall_integral_tendsto.mp (tendsto_id (x := 𝓝 μ₀))) fLo
  filter_upwards [Metric.tendsto_nhds.mp hcont_hi ε hε,
    Metric.tendsto_nhds.mp hcont_lo ε hε] with ν hhi hlo
  dsimp only [id_eq] at hhi hlo
  rw [Real.dist_eq] at hhi hlo ⊢
  have h1 := abs_lt.mp hhi
  have h2 := abs_lt.mp hlo
  have hsν := h_sandwich ν
  have hs0 := h_sandwich μ₀
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_cutDist_zero_of_tendsto {ι : Type*} {l : Filter ι} {μ : ι → Permuton}
    {μ₀ : Permuton} (h : Tendsto μ l (𝓝 μ₀)) :
    Tendsto (fun i ↦ cutDist (μ i) μ₀) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (24 / δ)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos N₀)
  have hN_inv : (N : ℝ)⁻¹ < δ / 24 := by
    have hgt : 24 / δ < (N : ℝ) := hN₀.trans (by exact_mod_cast Nat.lt_succ_self N₀)
    rw [div_lt_iff₀ hδ] at hgt; rw [inv_lt_iff_one_lt_mul₀ hN_pos]; linarith
  let gridPt : Fin (N + 1) → unitInterval := fun a ↦
    ⟨(a : ℝ) / N, div_nonneg (Nat.cast_nonneg _) hN_pos.le,
      (div_le_one hN_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ a.isLt)⟩
  have hev_grid : ∀ᶠ i in l, ∀ a b : Fin (N + 1),
      |(sklarCopula (μ i).toMeasure) (gridPt a) (gridPt b) -
        (sklarCopula μ₀.toMeasure) (gridPt a) (gridPt b)| < δ / 24 :=
    Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦ by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp
        ((continuous_sklarCopula_apply (gridPt a) (gridPt b)).continuousAt.tendsto.comp h)
        (δ / 24) (by positivity)
  filter_upwards [hev_grid] with i hi
  have hnear : ∀ u : unitInterval, ∃ a : Fin (N + 1), |(u : ℝ) - (gridPt a : ℝ)| ≤ (N : ℝ)⁻¹ :=
    fun u ↦ by
      have h0 : 0 ≤ (N : ℝ) * (u : ℝ) := mul_nonneg hN_pos.le (unitInterval.nonneg u)
      have h1 : (N : ℝ) * (u : ℝ) ≤ N := mul_le_of_le_one_right hN_pos.le (unitInterval.le_one u)
      refine ⟨⟨⌊(N : ℝ) * (u : ℝ)⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le h1)⟩, ?_⟩
      have hlo := Nat.floor_le h0
      have hhi := Nat.lt_floor_add_one ((N : ℝ) * (u : ℝ))
      change |(u : ℝ) - (⌊(N : ℝ) * (u : ℝ)⌋₊ : ℝ) / N| ≤ (N : ℝ)⁻¹
      rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hN_pos).mpr (by linarith))),
        inv_eq_one_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]
      linarith
  have hcop_le : ∀ u v : unitInterval,
      |(sklarCopula (μ i).toMeasure) u v - (sklarCopula μ₀.toMeasure) u v| ≤ 5 * (δ / 24) := by
    intro u v
    obtain ⟨a, ha⟩ := hnear u; obtain ⟨b, hb⟩ := hnear v
    have hlip1 := (sklarCopula (μ i).toMeasure).abs_sub_le (gridPt a) u (gridPt b) v
    have hlip2 := (sklarCopula μ₀.toMeasure).abs_sub_le (gridPt a) u (gridPt b) v
    have h_ab := abs_sub_le ((sklarCopula (μ i).toMeasure) u v)
      ((sklarCopula (μ i).toMeasure) (gridPt a) (gridPt b)) ((sklarCopula μ₀.toMeasure) u v)
    have h_bc := abs_sub_le ((sklarCopula (μ i).toMeasure) (gridPt a) (gridPt b))
      ((sklarCopula μ₀.toMeasure) (gridPt a) (gridPt b)) ((sklarCopula μ₀.toMeasure) u v)
    rw [abs_sub_comm ((sklarCopula μ₀.toMeasure) (gridPt a) (gridPt b))] at h_bc
    linarith [(hi a b).le]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cutDist_nonneg _ _)]
  linarith [cutDist_le_four_mul_of_forall_sklarCopula_le (μ i) μ₀ hcop_le]

/-- Joint continuity of `Permuton.cutDist` with respect to the weak topology on
`Permuton × Permuton`. -/
theorem continuous_cutDist : Continuous (fun p : Permuton × Permuton ↦ cutDist p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨μ₀, ν₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp
      (tendsto_cutDist_zero_of_tendsto (l := 𝓝 (μ₀, ν₀)) continuous_fst.continuousAt)
      (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp
      (tendsto_cutDist_zero_of_tendsto (l := 𝓝 (μ₀, ν₀)) continuous_snd.continuousAt)
      (ε / 2) (half_pos hε)] with p hp1 hp2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cutDist_nonneg _ _)] at hp1 hp2
  rw [Real.dist_eq, abs_lt]
  have ht1 := cutDist_triangle p.1 μ₀ p.2
  have ht2 := cutDist_triangle μ₀ ν₀ p.2; rw [cutDist_comm ν₀ p.2] at ht2
  have ht3 := cutDist_triangle μ₀ p.1 ν₀; rw [cutDist_comm μ₀ p.1] at ht3
  have ht4 := cutDist_triangle p.1 p.2 ν₀
  exact ⟨by linarith, by linarith⟩

/-- **Equivalence of Weak and Cut-Distance Convergence**: a net of permutons converges weakly to
`μ₀` if and only if its rectangle cut distance to `μ₀` tends to `0`. -/
theorem tendsto_iff_cutDist_tendsto {ι : Type*} {l : Filter ι} {μ : ι → Permuton}
    {μ₀ : Permuton} :
    Tendsto μ l (𝓝 μ₀) ↔ Tendsto (fun i ↦ cutDist (μ i) μ₀) l (𝓝 0) := by
  have hcont : ∀ _ : Unit, Continuous (fun ν : Permuton ↦ cutDist ν μ₀) := fun _ ↦
    continuous_cutDist.comp (continuous_id.prodMk continuous_const)
  have hsep : ∀ ν : Permuton, (∀ _ : Unit, cutDist ν μ₀ = cutDist μ₀ μ₀) → ν = μ₀ :=
    fun ν h ↦ cutDist_eq_zero_iff.mp ((h ()).trans (cutDist_self μ₀))
  rw [tendsto_iff_forall_continuous_tendsto (F := fun _ : Unit ↦ fun ν ↦ cutDist ν μ₀) hcont hsep]
  simp [cutDist_self]

/-! ### 3. Pattern-Density Grid Bound and Determinacy -/

private lemma prod_mem_Icc_zero_one : ∀ {k : ℕ} (b : Fin k → ℝ),
    (∀ r, b r ∈ Set.Icc (0 : ℝ) 1) → (∏ r : Fin k, b r) ∈ Set.Icc (0 : ℝ) 1
  | 0, _, _ => by simp
  | _ + 1, b, hb => by
      rw [Fin.prod_univ_succ]
      exact mul_mem_Icc_zero_one (hb 0) (prod_mem_Icc_zero_one _ fun i ↦ hb i.succ)

private lemma abs_prod_sub_prod_le :
    ∀ {k : ℕ} (a b : Fin k → ℝ),
      (∀ r, a r ∈ Set.Icc (0 : ℝ) 1) → (∀ r, b r ∈ Set.Icc (0 : ℝ) 1) →
        |∏ r : Fin k, a r - ∏ r : Fin k, b r| ≤ ∑ r : Fin k, |a r - b r|
  | 0, _, _, _, _ => by simp
  | k + 1, a, b, ha, hb => by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
      have hpb := prod_mem_Icc_zero_one (fun i : Fin k ↦ b i.succ) fun i ↦ hb i.succ
      have hsplit : a 0 * ∏ i : Fin k, a i.succ - b 0 * ∏ i : Fin k, b i.succ =
          (a 0 - b 0) * (∏ i : Fin k, b i.succ) +
            a 0 * ((∏ i : Fin k, a i.succ) - ∏ i : Fin k, b i.succ) := by ring
      rw [hsplit]
      calc |(a 0 - b 0) * (∏ i : Fin k, b i.succ) +
              a 0 * ((∏ i : Fin k, a i.succ) - ∏ i : Fin k, b i.succ)|
          ≤ |a 0 - b 0| * (∏ i : Fin k, b i.succ) +
              a 0 * |(∏ i : Fin k, a i.succ) - ∏ i : Fin k, b i.succ| := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_of_nonneg hpb.1, abs_mul, abs_of_nonneg (ha 0).1]
        _ ≤ |a 0 - b 0| * 1 + 1 * ∑ i : Fin k, |a i.succ - b i.succ| :=
              add_le_add (mul_le_mul_of_nonneg_left hpb.2 (abs_nonneg _))
                (mul_le_mul (ha 0).2
                  (abs_prod_sub_prod_le _ _ (fun i ↦ ha i.succ) (fun i ↦ hb i.succ))
                  (abs_nonneg _) zero_le_one)
        _ = |a 0 - b 0| + ∑ i : Fin k, |a i.succ - b i.succ| := by ring

private def openGridCell (M : ℕ) (i j : Fin M) : Set (ℝ × ℝ) :=
  Set.Ioo ((i : ℝ) / M) (((i : ℝ) + 1) / M) ×ˢ Set.Ioo ((j : ℝ) / M) (((j : ℝ) + 1) / M)

private lemma disjoint_Ioo_grid {M : ℕ} (hM : 0 < M) {i j : Fin M} (hij : i ≠ j) :
    Disjoint (Set.Ioo ((i : ℝ) / M) (((i : ℝ) + 1) / M))
      (Set.Ioo ((j : ℝ) / M) (((j : ℝ) + 1) / M)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [Set.disjoint_left]; intro t ht1 ht2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · linarith [ht1.2, ht2.1, div_le_div_of_nonneg_right (a := (i : ℝ) + 1) (b := (j : ℝ))
      (by exact_mod_cast Nat.succ_le_of_lt hlt) hM_pos.le]
  · linarith [ht2.2, ht1.1, div_le_div_of_nonneg_right (a := (j : ℝ) + 1) (b := (i : ℝ))
      (by exact_mod_cast Nat.succ_le_of_lt hlt) hM_pos.le]

private lemma disjoint_openGridCell {M : ℕ} (hM : 0 < M) {p q : Fin M × Fin M} (hpq : p ≠ q) :
    Disjoint (openGridCell M p.1 p.2) (openGridCell M q.1 q.2) := by
  rcases ne_or_eq p.1 q.1 with h1 | h1
  · exact Set.disjoint_left.mpr fun _ ha hb ↦
      Set.disjoint_left.mp (disjoint_Ioo_grid hM h1) ha.1 hb.1
  · exact Set.disjoint_left.mpr fun _ ha hb ↦
      Set.disjoint_left.mp (disjoint_Ioo_grid hM fun h2 ↦ hpq (Prod.ext h1 h2)) ha.2 hb.2

private lemma ae_mem_iUnion_Ioo_grid {M : ℕ} (hM : 0 < M) :
    ∀ᵐ t ∂unitUniformMeasure, t ∈ ⋃ i : Fin M, Set.Ioo ((i : ℝ) / M) (((i : ℝ) + 1) / M) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hall_grid : ∀ᵐ t ∂unitUniformMeasure, ∀ m ∈ Finset.range (M + 1), t ≠ (m : ℝ) / M :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun m _ ↦ by
      rw [ae_iff]
      have hset : {t : ℝ | ¬ t ≠ (m : ℝ) / M} = {(m : ℝ) / M} := by ext t; simp
      rw [hset, measure_singleton]
  filter_upwards [ae_mem_Ioo_unitUniformMeasure, hall_grid] with t ht hne
  have h0 : 0 ≤ t * (M : ℝ) := mul_nonneg ht.1.le hM_pos.le
  have hk_lt : ⌊t * (M : ℝ)⌋₊ < M := (Nat.floor_lt h0).mpr (mul_lt_of_lt_one_left hM_pos ht.2)
  exact mem_iUnion.mpr ⟨⟨⌊t * (M : ℝ)⌋₊, hk_lt⟩,
    lt_of_le_of_ne ((div_le_iff₀ hM_pos).mpr (Nat.floor_le h0))
      (hne _ (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk_lt))).symm,
    (lt_div_iff₀ hM_pos).mpr (Nat.lt_floor_add_one _)⟩

private lemma abs_measureReal_openGridCell_sub_le_cutDist (μ ν : Permuton) {M : ℕ} (hM : 0 < M)
    (i j : Fin M) :
    |μ.toMeasure.real (openGridCell M i j) - ν.toMeasure.real (openGridCell M i j)| ≤
      cutDist μ ν := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have heq : ∀ ξ : Permuton,
      ξ.toMeasure.real (openGridCell M i j) = ξ.toMeasure.real (empiricalCell M i j) := fun ξ ↦ by
    refine measureReal_congr ?_; rw [empiricalCell_def]
    filter_upwards [ae_fst_ne ξ ((i : ℝ) / M), ae_fst_ne ξ (((i : ℝ) + 1) / M),
      ae_snd_ne ξ ((j : ℝ) / M), ae_snd_ne ξ (((j : ℝ) + 1) / M)] with p hx1 hx2 hy1 hy2
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨lt_of_le_of_ne h1 hx1.symm, lt_of_le_of_ne h2 hx2⟩,
        ⟨lt_of_le_of_ne h3 hy1.symm, lt_of_le_of_ne h4 hy2⟩⟩⟩
  rw [heq μ, heq ν, empiricalCell_def]
  exact abs_measureReal_Icc_prod_Icc_sub_le_cutDist μ ν
    (div_nonneg (Nat.cast_nonneg _) hM_pos.le)
    (div_le_div_of_nonneg_right (by linarith) hM_pos.le)
    ((div_le_one hM_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt))
    (div_nonneg (Nat.cast_nonneg _) hM_pos.le)
    (div_le_div_of_nonneg_right (by linarith) hM_pos.le)
    ((div_le_one hM_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt))

private def IsOffDiagGrid {k M : ℕ} (I : Fin k → Fin M × Fin M) : Prop :=
  Function.Injective (fun r ↦ (I r).1) ∧ Function.Injective (fun r ↦ (I r).2)

private lemma grid_coord_lt_iff {M : ℕ} (hM : 0 < M) {i j : Fin M} {x y : ℝ}
    (hx : x ∈ Set.Ioo ((i : ℝ) / M) (((i : ℝ) + 1) / M))
    (hy : y ∈ Set.Ioo ((j : ℝ) / M) (((j : ℝ) + 1) / M)) (hij : i = j → x = y) :
    x < y ↔ i < j := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨fun hlt ↦ by_contra fun hge ↦ ?_, fun hlt ↦ ?_⟩
  · rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · exact hlt.ne (hij heq.symm)
    · linarith [hx.1, hy.2, div_le_div_of_nonneg_right (a := (j : ℝ) + 1) (b := (i : ℝ))
        (by exact_mod_cast Nat.succ_le_of_lt hgt) hM_pos.le]
  · linarith [hx.2, hy.1, div_le_div_of_nonneg_right (a := (i : ℝ) + 1) (b := (j : ℝ))
      (by exact_mod_cast Nat.succ_le_of_lt hlt) hM_pos.le]

private lemma inducedPatternPerm_eq_on_offDiag_openCube {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    {I : Fin k → Fin M × Fin M} (hI : IsOffDiagGrid I) {z : Fin k → ℝ × ℝ}
    (hz : ∀ r : Fin k, z r ∈ openGridCell M (I r).1 (I r).2) :
    inducedPatternPerm hk z =
      inducedPatternPerm hk (fun r : Fin k ↦ (((I r).1 : ℝ), ((I r).2 : ℝ))) := by
  let g : Fin k → ℝ × ℝ := fun r ↦ (((I r).1 : ℝ), ((I r).2 : ℝ))
  have hg_dist : IsDistinctCoords g := (isDistinctCoords_def g).mpr
    ⟨fun _ _ hrs ↦ hI.1 (Fin.ext (Nat.cast_injective hrs)),
      fun _ _ hrs ↦ hI.2 (Fin.ext (Nat.cast_injective hrs))⟩
  have hlt_x : ∀ r s : Fin k, (z r).1 < (z s).1 ↔ (I r).1 < (I s).1 := fun r s ↦
    grid_coord_lt_iff hM (hz r).1 (hz s).1 fun h ↦ congrArg (fun t ↦ (z t).1) (hI.1 h)
  have hlt_y : ∀ r s : Fin k, (z r).2 < (z s).2 ↔ (I r).2 < (I s).2 := fun r s ↦
    grid_coord_lt_iff hM (hz r).2 (hz s).2 fun h ↦ congrArg (fun t ↦ (z t).2) (hI.2 h)
  have hz_dist : IsDistinctCoords z := (isDistinctCoords_def z).mpr
    ⟨fun r s hrs ↦ by_contra fun hne ↦ by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne fun h ↦ hne (hI.1 h)) with h | h
        · exact ((hlt_x r s).mpr h).ne hrs
        · exact ((hlt_x s r).mpr h).ne hrs.symm,
      fun r s hrs ↦ by_contra fun hne ↦ by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne fun h ↦ hne (hI.2 h)) with h | h
        · exact ((hlt_y r s).mpr h).ne hrs
        · exact ((hlt_y s r).mpr h).ne hrs.symm⟩
  obtain ⟨τ, hτ_mono, hiso⟩ := (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hg_dist
    (size_inducedPatternPerm hk g)).mp rfl
  refine (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hz_dist
    (size_inducedPatternPerm hk g)).mpr ⟨τ, fun a b hab ↦ ?_, fun a b ↦ ?_⟩
  · exact (hlt_x (τ a) (τ b)).mpr (Fin.lt_def.mpr (Nat.cast_lt.mp (hτ_mono hab)))
  · exact (hiso a b).trans (Nat.cast_lt (α := ℝ) |>.trans (hlt_y (τ a) (τ b)).symm)

private lemma map_coord_pi_eval (ν : Permuton) (coord : ℝ × ℝ → ℝ) (hc : Measurable coord)
    (hu : Measure.map coord ν.toMeasure = unitUniformMeasure) {k : ℕ} (t : Fin k) :
    (Measure.pi fun _ : Fin k ↦ ν.toMeasure).map (fun z ↦ coord (z t)) = unitUniformMeasure := by
  change (Measure.pi fun _ : Fin k ↦ ν.toMeasure).map (coord ∘ Function.eval t) =
    unitUniformMeasure
  rw [← Measure.map_map hc (measurable_pi_apply t), (measurePreserving_eval _ t).map_eq, hu]

private lemma pair_grid_collision_le (ν : Permuton) (coord : ℝ × ℝ → ℝ) (hc : Measurable coord)
    (hu : Measure.map coord ν.toMeasure = unitUniformMeasure) {k M : ℕ} (hM : 0 < M)
    (r s : Fin k) :
    (Measure.pi fun _ : Fin k ↦ ν.toMeasure).real
      (if r = s then ∅ else
        ⋃ m : Fin M, {z | coord (z r) ∈ Set.Ioo ((m : ℝ) / M) (((m : ℝ) + 1) / M) ∧
          coord (z s) ∈ Set.Ioo ((m : ℝ) / M) (((m : ℝ) + 1) / M)}) ≤ (M : ℝ)⁻¹ := by
  let P := Measure.pi fun _ : Fin k ↦ ν.toMeasure
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  split_ifs with hrs
  · rw [measureReal_empty]; positivity
  · have hind := (iIndepFun_pi (μ := fun _ : Fin k ↦ ν.toMeasure)
      (fun _ ↦ hc.aemeasurable)).indepFun hrs
    have hm_c : ∀ t : Fin k, Measurable (fun z : Fin k → ℝ × ℝ ↦ coord (z t)) := fun t ↦
      hc.comp (measurable_pi_apply t)
    have hmap : P.map (fun z ↦ (coord (z r), coord (z s))) =
        unitUniformMeasure.prod unitUniformMeasure := by
      have h1 := hind.map_prod_eq_prod_map_map (hm_c r).aemeasurable (hm_c s).aemeasurable
      change P.map (fun z ↦ (coord (z r), coord (z s))) =
        (P.map fun z ↦ coord (z r)).prod (P.map fun z ↦ coord (z s)) at h1
      rw [h1, map_coord_pi_eval ν coord hc hu r, map_coord_pi_eval ν coord hc hu s]
    let E (m : Fin M) : Set (Fin k → ℝ × ℝ) :=
      {z | coord (z r) ∈ Set.Ioo ((m : ℝ) / M) (((m : ℝ) + 1) / M) ∧
        coord (z s) ∈ Set.Ioo ((m : ℝ) / M) (((m : ℝ) + 1) / M)}
    have hcell : ∀ m : Fin M, P.real (E m) = (M : ℝ)⁻¹ * (M : ℝ)⁻¹ := fun m ↦ by
      let J := Set.Ioo ((m : ℝ) / M) (((m : ℝ) + 1) / M)
      change P.real ((fun z ↦ (coord (z r), coord (z s))) ⁻¹' (J ×ˢ J)) = _
      rw [← map_measureReal_apply ((hm_c r).prodMk (hm_c s))
        (measurableSet_Ioo.prod measurableSet_Ioo), hmap, measureReal_def, Measure.prod_prod,
        ENNReal.toReal_mul]
      have hJ : (unitUniformMeasure J).toReal = (M : ℝ)⁻¹ := by
        rw [unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ioo,
          Set.inter_eq_left.mpr (Set.Ioo_subset_Icc_self.trans
            (Set.Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) hM_pos.le)
              ((div_le_one hM_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt m.isLt)))),
          Real.volume_Ioo, ENNReal.toReal_ofReal
            (sub_nonneg.mpr (div_le_div_of_nonneg_right (by linarith) hM_pos.le))]
        field_simp [hM_pos.ne']; ring
      rw [hJ]
    calc P.real (⋃ m : Fin M, E m)
        ≤ ∑ m : Fin M, P.real (E m) := measureReal_iUnion_fintype_le E
      _ = ∑ _ : Fin M, (M : ℝ)⁻¹ * (M : ℝ)⁻¹ := Finset.sum_congr rfl fun m _ ↦ hcell m
      _ = (M : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hM_pos.ne']

/-- Quantitative Lipschitz grid bound relating `|μ.patternDensity π - ν.patternDensity π|` to
`cutDist μ ν` at grid resolution `M ≥ 1`. -/
theorem abs_patternDensity_sub_le_grid (π : PatternPerm) (μ ν : Permuton) {M : ℕ} (hM : 1 ≤ M) :
    |μ.patternDensity π - ν.patternDensity π| ≤
      4 * (π.size : ℝ) ^ 2 / M + (((M * M) ^ π.size : ℕ) : ℝ) * π.size * cutDist μ ν := by
  classical
  let k := π.size; have hk : 0 < k := π.size_pos; have hM_pos : 0 < M := hM
  let E : Set (Fin k → ℝ × ℝ) := inducedPatternPerm hk ⁻¹' {π}
  have hE_meas : MeasurableSet E := (measurable_inducedPatternPerm hk) (measurableSet_singleton π)
  let cube (I : Fin k → Fin M × Fin M) : Set (Fin k → ℝ × ℝ) :=
    Set.univ.pi fun r ↦ openGridCell M (I r).1 (I r).2
  have hcube_meas : ∀ I, MeasurableSet (cube I) := fun _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo.prod measurableSet_Ioo
  have hcube_disj : Pairwise fun I J : Fin k → Fin M × Fin M ↦ Disjoint (cube I) (cube J) :=
    fun _ _ hIJ ↦ Set.disjoint_left.mpr fun _ hzI hzJ ↦
      let ⟨r, hr⟩ := Function.ne_iff.mp hIJ
      Set.disjoint_left.mp (disjoint_openGridCell hM_pos hr) (hzI r trivial) (hzJ r trivial)
  have hdecomp : ∀ ξ : Permuton,
      ξ.patternDensity π = ∑ I : Fin k → Fin M × Fin M,
        (Measure.pi fun _ : Fin k ↦ ξ.toMeasure).real (E ∩ cube I) := fun ξ ↦ by
    let P := Measure.pi fun _ : Fin k ↦ ξ.toMeasure
    have hae_coord : ∀ r : Fin k, ∀ᵐ z ∂P, z r ∈ ⋃ p : Fin M × Fin M, openGridCell M p.1 p.2 := by
      intro r
      have hx : ∀ᵐ z ∂P, (z r).1 ∈ ⋃ i : Fin M, Set.Ioo ((i : ℝ) / M) (((i : ℝ) + 1) / M) :=
        (ae_map_iff (measurable_fst.comp (measurable_pi_apply r)).aemeasurable
          (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)).mp
          ((map_coord_pi_eval ξ Prod.fst measurable_fst
            ξ.isPermuton.isCoupling.measurePreserving_fst.map_eq r).symm ▸
            ae_mem_iUnion_Ioo_grid hM_pos)
      have hy : ∀ᵐ z ∂P, (z r).2 ∈ ⋃ j : Fin M, Set.Ioo ((j : ℝ) / M) (((j : ℝ) + 1) / M) :=
        (ae_map_iff (measurable_snd.comp (measurable_pi_apply r)).aemeasurable
          (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)).mp
          ((map_coord_pi_eval ξ Prod.snd measurable_snd
            ξ.isPermuton.isCoupling.measurePreserving_snd.map_eq r).symm ▸
            ae_mem_iUnion_Ioo_grid hM_pos)
      filter_upwards [hx, hy] with z hzx hzy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hzx; obtain ⟨j, hj⟩ := mem_iUnion.mp hzy
      exact mem_iUnion.mpr ⟨(i, j), hi, hj⟩
    have hae_E : E =ᵐ[P] ⋃ I ∈ (Finset.univ : Finset (Fin k → Fin M × Fin M)), E ∩ cube I := by
      filter_upwards [ae_all_iff.mpr hae_coord] with z hz
      let I₀ : Fin k → Fin M × Fin M := fun r ↦ (mem_iUnion.mp (hz r)).choose
      refine ⟨fun hE ↦ mem_iUnion₂.mpr ⟨I₀, Finset.mem_univ I₀, hE,
        fun r _ ↦ (mem_iUnion.mp (hz r)).choose_spec⟩, fun h ↦ ?_⟩
      obtain ⟨_, _, hE, _⟩ := mem_iUnion₂.mp h; exact hE
    rw [patternDensity_def, sampledPermLaw_def, map_measureReal_apply
      (measurable_inducedPatternPerm hk) (measurableSet_singleton π)]
    change P.real E = _
    rw [measureReal_congr hae_E, measureReal_biUnion_finset
      (fun _ _ _ _ hIJ ↦ (hcube_disj hIJ).mono inter_subset_right inter_subset_right)
      (fun I _ ↦ hE_meas.inter (hcube_meas I))]
  rw [hdecomp μ, hdecomp ν, ← Finset.sum_sub_distrib]
  let Pμ := Measure.pi fun _ : Fin k ↦ μ.toMeasure
  let Pν := Measure.pi fun _ : Fin k ↦ ν.toMeasure
  let good := (Finset.univ : Finset (Fin k → Fin M × Fin M)).filter IsOffDiagGrid
  let bad := (Finset.univ : Finset (Fin k → Fin M × Fin M)).filter (fun I ↦ ¬ IsOffDiagGrid I)
  have huniv : (Finset.univ : Finset (Fin k → Fin M × Fin M)) = good ∪ bad := by
    ext I; simp [good, bad, em]
  rw [huniv, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
  have hgood_term : ∀ I ∈ good,
      |Pμ.real (E ∩ cube I) - Pν.real (E ∩ cube I)| ≤ (k : ℝ) * cutDist μ ν := by
    intro I hI
    have hI_off : IsOffDiagGrid I := (Finset.mem_filter.mp hI).2
    by_cases hrep : inducedPatternPerm hk (fun r : Fin k ↦ (((I r).1 : ℝ), ((I r).2 : ℝ))) = π
    · have hsubE : cube I ⊆ E := fun z hz ↦
        (inducedPatternPerm_eq_on_offDiag_openCube hk hM_pos hI_off
          fun r ↦ hz r trivial).trans hrep
      rw [Set.inter_eq_right.mpr hsubE]
      have hpi : ∀ ξ : Permuton,
          (Measure.pi fun _ : Fin k ↦ ξ.toMeasure).real (cube I) =
            ∏ r : Fin k, ξ.toMeasure.real (openGridCell M (I r).1 (I r).2) := fun ξ ↦ by
        rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]; rfl
      rw [hpi μ, hpi ν]
      exact (abs_prod_sub_prod_le _ _ (fun _ ↦ measureReal_mem_Icc μ _)
        (fun _ ↦ measureReal_mem_Icc ν _)).trans
        ((Finset.sum_le_sum fun r _ ↦
          abs_measureReal_openGridCell_sub_le_cutDist μ ν hM_pos (I r).1 (I r).2).trans_eq
          (by simp))
    · have hempty : E ∩ cube I = ∅ := Set.eq_empty_of_forall_notMem fun z ⟨hzE, hzC⟩ ↦
        hrep ((inducedPatternPerm_eq_on_offDiag_openCube hk hM_pos hI_off
          fun r ↦ hzC r trivial).symm.trans hzE)
      rw [hempty, measureReal_empty, measureReal_empty, sub_self, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg k) (cutDist_nonneg μ ν)
  have hgood_sum : |∑ I ∈ good, (Pμ.real (E ∩ cube I) - Pν.real (E ∩ cube I))| ≤
      (((M * M) ^ k : ℕ) : ℝ) * k * cutDist μ ν := by
    calc |∑ I ∈ good, (Pμ.real (E ∩ cube I) - Pν.real (E ∩ cube I))|
        ≤ ∑ I ∈ good, |Pμ.real (E ∩ cube I) - Pν.real (E ∩ cube I)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ good, (k : ℝ) * cutDist μ ν := Finset.sum_le_sum hgood_term
      _ = (good.card : ℝ) * ((k : ℝ) * cutDist μ ν) := by simp
      _ ≤ ((Fintype.card (Fin k → Fin M × Fin M) : ℕ) : ℝ) * ((k : ℝ) * cutDist μ ν) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast good.card_le_univ)
            (mul_nonneg (Nat.cast_nonneg k) (cutDist_nonneg μ ν))
      _ = (((M * M) ^ k : ℕ) : ℝ) * k * cutDist μ ν := by
          simp [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, mul_assoc]
  have hbad_one : ∀ ξ : Permuton, ∑ I ∈ bad,
      (Measure.pi fun _ : Fin k ↦ ξ.toMeasure).real (E ∩ cube I) ≤ 2 * (k : ℝ) ^ 2 / M := by
    intro ξ
    let P := Measure.pi fun _ : Fin k ↦ ξ.toMeasure
    let badC (coord : ℝ × ℝ → ℝ) (r s : Fin k) : Set (Fin k → ℝ × ℝ) :=
      if r = s then ∅ else
        ⋃ m : Fin M, {z | coord (z r) ∈ Set.Ioo ((m : ℝ) / M) (((m : ℝ) + 1) / M) ∧
          coord (z s) ∈ Set.Ioo ((m : ℝ) / M) (((m : ℝ) + 1) / M)}
    have hcov : (⋃ I ∈ bad, cube I) ⊆
        (⋃ r : Fin k, ⋃ s : Fin k, badC Prod.fst r s) ∪
          (⋃ r : Fin k, ⋃ s : Fin k, badC Prod.snd r s) := by
      intro z hz
      obtain ⟨I, hIb, hzI⟩ := mem_iUnion₂.mp hz
      have hnot := (Finset.mem_filter.mp hIb).2
      rw [IsOffDiagGrid, not_and_or] at hnot
      rcases hnot with h1 | h2
      · simp only [Function.Injective, not_forall] at h1
        obtain ⟨r, s, heq, hne⟩ := h1
        exact Or.inl (mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨s, by
          simp only [badC, hne, ↓reduceIte, mem_iUnion]
          exact ⟨(I r).1, (hzI r trivial).1, heq ▸ (hzI s trivial).1⟩⟩⟩)
      · simp only [Function.Injective, not_forall] at h2
        obtain ⟨r, s, heq, hne⟩ := h2
        exact Or.inr (mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨s, by
          simp only [badC, hne, ↓reduceIte, mem_iUnion]
          exact ⟨(I r).2, (hzI r trivial).2, heq ▸ (hzI s trivial).2⟩⟩⟩)
    calc ∑ I ∈ bad, P.real (E ∩ cube I)
        ≤ ∑ I ∈ bad, P.real (cube I) :=
          Finset.sum_le_sum fun _ _ ↦ measureReal_mono inter_subset_right
      _ = P.real (⋃ I ∈ bad, cube I) :=
          (measureReal_biUnion_finset (fun _ _ _ _ hIJ ↦ hcube_disj hIJ)
            (fun I _ ↦ hcube_meas I)).symm
      _ ≤ (∑ r : Fin k, ∑ s : Fin k, P.real (badC Prod.fst r s)) +
            (∑ r : Fin k, ∑ s : Fin k, P.real (badC Prod.snd r s)) :=
          (measureReal_mono hcov).trans ((measureReal_union_le _ _).trans (add_le_add
            ((measureReal_iUnion_fintype_le _).trans
              (Finset.sum_le_sum fun _ _ ↦ measureReal_iUnion_fintype_le _))
            ((measureReal_iUnion_fintype_le _).trans
              (Finset.sum_le_sum fun _ _ ↦ measureReal_iUnion_fintype_le _))))
      _ ≤ (∑ _ : Fin k, ∑ _ : Fin k, (M : ℝ)⁻¹) + (∑ _ : Fin k, ∑ _ : Fin k, (M : ℝ)⁻¹) :=
          add_le_add
            (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦
              pair_grid_collision_le ξ Prod.fst measurable_fst
                ξ.isPermuton.isCoupling.measurePreserving_fst.map_eq hM_pos r s)
            (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦
              pair_grid_collision_le ξ Prod.snd measurable_snd
                ξ.isPermuton.isCoupling.measurePreserving_snd.map_eq hM_pos r s)
      _ = 2 * (k : ℝ) ^ 2 / M := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hbad_sum : |∑ I ∈ bad, (Pμ.real (E ∩ cube I) - Pν.real (E ∩ cube I))| ≤
      4 * (k : ℝ) ^ 2 / M := by
    have hle := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun I (_ : I ∈ bad) ↦ (abs_sub (Pμ.real (E ∩ cube I))
        (Pν.real (E ∩ cube I))).trans (by
          rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg])).trans_eq
        Finset.sum_add_distrib)
    have h4 : 2 * (k : ℝ) ^ 2 / M + 2 * (k : ℝ) ^ 2 / M = 4 * (k : ℝ) ^ 2 / M := by ring
    linarith [hbad_one μ, hbad_one ν]
  linarith [abs_add_le (∑ I ∈ good, (Pμ.real (E ∩ cube I) - Pν.real (E ∩ cube I)))
    (∑ I ∈ bad, (Pμ.real (E ∩ cube I) - Pν.real (E ∩ cube I)))]

private def rankWeight (n : ℕ) (u v : ℝ) (π : PatternPerm) : ℝ :=
  ((Finset.univ.filter fun i : Fin π.size ↦
      i.val < ⌊((n + 1 : ℕ) : ℝ) * u⌋₊ ∧ (π.perm i).val < ⌊((n + 1 : ℕ) : ℝ) * v⌋₊).card : ℝ) /
    ((n + 1 : ℕ) : ℝ)

private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ a, p a ↔ q (e a)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card :=
  Finset.card_bij (fun a _ ↦ e a)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h a).mp (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ he ↦ e.injective he)
    (fun b hb ↦ ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (h _).mpr (by simpa using (Finset.mem_filter.mp hb).2)⟩, e.apply_symm_apply b⟩)

private lemma card_fin_lt_eq_val {m : ℕ} (i : Fin m) :
    (Finset.univ.filter fun j : Fin m ↦ j < i).card = i.val := by
  have heq : (Finset.univ.filter fun j : Fin m ↦ j < i) = Finset.Iio i := by ext j; simp
  rw [heq, Fin.card_Iio]

private lemma measurable_card_lt_fun {α : Type*} [MeasurableSpace α] {m : ℕ}
    {f : Fin m → α → ℝ} {g : α → ℝ} (hf : ∀ s, Measurable (f s)) (hg : Measurable g) :
    Measurable (fun a : α ↦ (Finset.univ.filter fun s : Fin m ↦ f s a < g a).card) := by
  classical
  have hfn : (fun a : α ↦ (Finset.univ.filter fun s : Fin m ↦ f s a < g a).card) =
      fun a ↦ ∑ s : Fin m, if f s a < g a then (1 : ℕ) else 0 := by ext a; rw [Finset.card_filter]
  rw [hfn]
  exact Finset.measurable_sum Finset.univ fun s _ ↦
    Measurable.ite (measurableSet_lt (hf s) hg) measurable_const measurable_const

private lemma sum_rankWeight_patternDensity_eq (μ : Permuton) (n : ℕ) (u v : ℝ) :
    ∑ π ∈ PatternPerm.permsOfSize (n + 1), rankWeight n u v π * μ.patternDensity π =
      (Measure.pi fun _ : Fin (n + 1) ↦ μ.toMeasure).real
        {z | (Finset.univ.filter fun j : Fin n ↦ (z j.succ).1 < (z 0).1).card <
              ⌊((n + 1 : ℕ) : ℝ) * u⌋₊ ∧
            (Finset.univ.filter fun j : Fin n ↦ (z j.succ).2 < (z 0).2).card <
              ⌊((n + 1 : ℕ) : ℝ) * v⌋₊} := by
  classical
  let m := n + 1; have hm : 0 < m := Nat.succ_pos n
  let a := ⌊((m : ℕ) : ℝ) * u⌋₊; let b := ⌊((m : ℕ) : ℝ) * v⌋₊
  let P := Measure.pi fun _ : Fin m ↦ μ.toMeasure
  let E (r : Fin m) : Set (Fin m → ℝ × ℝ) :=
    {z | (Finset.univ.filter fun s : Fin m ↦ (z s).1 < (z r).1).card < a ∧
         (Finset.univ.filter fun s : Fin m ↦ (z s).2 < (z r).2).card < b}
  have hE_meas : ∀ r : Fin m, MeasurableSet (E r) := fun r ↦
    ((measurable_card_lt_fun (fun s ↦ measurable_fst.comp (measurable_pi_apply s))
        (measurable_fst.comp (measurable_pi_apply r))) measurableSet_Iio).inter
      ((measurable_card_lt_fun (fun s ↦ measurable_snd.comp (measurable_pi_apply s))
        (measurable_snd.comp (measurable_pi_apply r))) measurableSet_Iio)
  have hsum_int : ∑ π ∈ PatternPerm.permsOfSize m, rankWeight n u v π * μ.patternDensity π =
      ∫ z, rankWeight n u v (inducedPatternPerm hm z) ∂P := by
    have hpart : (fun z ↦ rankWeight n u v (inducedPatternPerm hm z)) =
        fun z ↦ ∑ π ∈ PatternPerm.permsOfSize m,
          (inducedPatternPerm hm ⁻¹' {π}).indicator (fun _ ↦ rankWeight n u v π) z := by
      ext z
      rw [Finset.sum_eq_single (inducedPatternPerm hm z)]
      · simp
      · intro π _ hne
        exact (Set.indicator_of_notMem (fun h ↦ hne (mem_singleton_iff.mp h).symm)
          (fun _ ↦ rankWeight n u v π) : _ = (0 : ℝ))
      · exact fun h ↦ absurd (PatternPerm.mem_permsOfSize.mpr (size_inducedPatternPerm hm z)) h
    rw [hpart, integral_sum_finset _ fun π _ ↦ (integrable_const _).indicator
      ((measurable_inducedPatternPerm hm) (measurableSet_singleton π))]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    have hsz : π.size = m := PatternPerm.mem_permsOfSize.mp hπ
    have hlaw : ∀ (k : ℕ) (hk : 0 < k), π.size = k →
        (μ.sampledPermLaw π.size π.size_pos).real {π} = (μ.sampledPermLaw k hk).real {π} := by
      rintro _ _ rfl; rfl
    rw [integral_indicator_const _
      ((measurable_inducedPatternPerm hm) (measurableSet_singleton π)),
      smul_eq_mul, mul_comm, patternDensity_def, hlaw m hm hsz, sampledPermLaw_def,
      map_measureReal_apply (measurable_inducedPatternPerm hm) (measurableSet_singleton π)]
  have hae_rank : (fun z ↦ rankWeight n u v (inducedPatternPerm hm z)) =ᵐ[P]
      fun z ↦ (∑ r : Fin m, (E r).indicator (fun _ ↦ (1 : ℝ)) z) / ((m : ℕ) : ℝ) := by
    filter_upwards [ae_isDistinctCoords μ m] with z hz
    let π := inducedPatternPerm hm z
    have hsz : π.size = m := size_inducedPatternPerm hm z
    obtain ⟨τ, hτ_mono, hiso⟩ :=
      (inducedPatternPerm_eq_iff_of_isDistinctCoords hm hz hsz).mp rfl
    have hrank_x : ∀ j : Fin m,
        (Finset.univ.filter fun s : Fin m ↦ (z s).1 < (z (τ j)).1).card = j.val := fun j ↦
      (card_filter_equiv τ.symm _ (fun q ↦ q < j) fun s ↦ by
        rw [← hτ_mono.lt_iff_lt, τ.apply_symm_apply]).trans (card_fin_lt_eq_val j)
    have hrank_y : ∀ j : Fin m,
        (Finset.univ.filter fun s : Fin m ↦ (z s).2 < (z (τ j)).2).card =
          (π.perm (j.cast hsz.symm)).val := fun j ↦
      (card_filter_equiv (τ.symm.trans ((Fin.castOrderIso hsz.symm).toEquiv.trans π.perm)) _
        (fun q ↦ q < π.perm (j.cast hsz.symm)) fun s ↦ by
          have h1 := (hiso (τ.symm s) j).symm; dsimp only at h1
          rwa [τ.apply_symm_apply] at h1).trans (card_fin_lt_eq_val _)
    have hcard_eq :
        (Finset.univ.filter fun i : Fin π.size ↦ i.val < a ∧ (π.perm i).val < b).card =
          (Finset.univ.filter fun r : Fin m ↦ z ∈ E r).card :=
      card_filter_equiv ((Fin.castOrderIso hsz).toEquiv.trans τ) _ (fun r ↦ z ∈ E r) fun i ↦ by
        change i.val < a ∧ (π.perm i).val < b ↔ z ∈ E (τ (i.cast hsz))
        simp only [E, Set.mem_ofPred_eq, hrank_x (i.cast hsz), hrank_y (i.cast hsz),
          Fin.val_cast, Fin.cast_cast, Fin.cast_refl, id_eq]
    change ((Finset.univ.filter fun i : Fin π.size ↦ i.val < a ∧ (π.perm i).val < b).card : ℝ) /
        ((m : ℕ) : ℝ) = (∑ r : Fin m, (E r).indicator (fun _ ↦ (1 : ℝ)) z) / ((m : ℕ) : ℝ)
    rw [hcard_eq]; congr 1; rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by by_cases hzr : z ∈ E r <;> simp [hzr]
  have hsymm : ∀ r : Fin m, P.real (E r) = P.real (E 0) := fun r ↦ by
    let sw := Equiv.swap (0 : Fin m) r
    let esw := MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ × ℝ) sw
    have hpres := measurePreserving_piCongrLeft (fun _ : Fin m ↦ μ.toMeasure) sw
    have hev : ∀ (z : Fin m → ℝ × ℝ) (s : Fin m), esw z s = z (sw.symm s) := fun z s ↦ by
      change Equiv.piCongrLeft (fun _ : Fin m ↦ ℝ × ℝ) sw z s = z (sw.symm s)
      simpa [Equiv.apply_symm_apply] using
        Equiv.piCongrLeft_apply_apply (fun _ : Fin m ↦ ℝ × ℝ) sw z (sw.symm s)
    have hpre : esw ⁻¹' E r = E 0 := by
      ext z; simp only [mem_preimage, E, Set.mem_ofPred_eq]
      have hr0 : esw z r = z 0 := by rw [hev z r, Equiv.symm_swap, Equiv.swap_apply_right]
      have hc : ∀ coord : ℝ × ℝ → ℝ,
          (Finset.univ.filter fun s : Fin m ↦ coord (esw z s) < coord (z 0)).card =
            (Finset.univ.filter fun s : Fin m ↦ coord (z s) < coord (z 0)).card := fun coord ↦
        card_filter_equiv sw.symm _ _ fun s ↦ by rw [hev z s]
      rw [hr0, hc Prod.fst, hc Prod.snd]
    rw [measureReal_def, ← hpres.measure_preimage (hE_meas r).nullMeasurableSet, hpre,
      ← measureReal_def]
  rw [hsum_int, integral_congr_ae hae_rank, integral_div,
    integral_sum_finset _ fun r _ ↦ (integrable_const (1 : ℝ)).indicator (hE_meas r)]
  have hind_r : ∀ r : Fin m, ∫ z, (E r).indicator (fun _ ↦ (1 : ℝ)) z ∂P = P.real (E 0) :=
    fun r ↦ by rw [integral_indicator_const _ (hE_meas r), smul_eq_mul, mul_one, hsymm r]
  simp_rw [hind_r]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  have hdrop : ∀ (z : Fin m → ℝ × ℝ) (coord : ℝ × ℝ → ℝ),
      (Finset.univ.filter fun s : Fin m ↦ coord (z s) < coord (z 0)).card =
        (Finset.univ.filter fun j : Fin n ↦ coord (z j.succ) < coord (z 0)).card := fun z coord ↦
    Finset.card_bij (fun s hs ↦ s.pred fun h0 ↦ lt_irrefl _ (h0 ▸ (Finset.mem_filter.mp hs).2))
      (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Fin.succ_pred]; exact (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ _ _ h ↦ by have := congrArg Fin.succ h; rwa [Fin.succ_pred, Fin.succ_pred] at this)
      (fun j hj ↦ ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hj).2⟩, Fin.pred_succ j⟩)
  congr 1; ext z
  change (Finset.univ.filter fun s : Fin m ↦ (z s).1 < (z 0).1).card < a ∧
      (Finset.univ.filter fun s : Fin m ↦ (z s).2 < (z 0).2).card < b ↔
    (Finset.univ.filter fun j : Fin n ↦ (z j.succ).1 < (z 0).1).card < a ∧
      (Finset.univ.filter fun j : Fin n ↦ (z j.succ).2 < (z 0).2).card < b
  rw [hdrop z Prod.fst, hdrop z Prod.snd]

private lemma chebyshev_empirical_lt (μ : Permuton) (coord : ℝ × ℝ → ℝ)
    (hcoord_meas : Measurable coord)
    (hcoord_unif : Measure.map coord μ.toMeasure = unitUniformMeasure)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ μ.toMeasure).real
      {w : Fin n → ℝ × ℝ |
        δ ≤ |((Finset.univ.filter fun j : Fin n ↦ coord (w j) < x).card : ℝ) - (n : ℝ) * x|} ≤
      (n : ℝ) / δ ^ 2 := by
  classical
  let Pn := Measure.pi fun _ : Fin n ↦ μ.toMeasure
  let Y (j : Fin n) (w : Fin n → ℝ × ℝ) : ℝ := (if coord (w j) < x then (1 : ℝ) else 0) - x
  have hY_meas : ∀ j : Fin n, Measurable (Y j) := fun j ↦
    (Measurable.ite (measurableSet_lt (hcoord_meas.comp (measurable_pi_apply j)) measurable_const)
      measurable_const measurable_const).sub measurable_const
  have hY_bdd : ∀ (j : Fin n) (w : Fin n → ℝ × ℝ), |Y j w| ≤ 1 := fun j w ↦ by
    dsimp only [Y]
    split_ifs <;> exact abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  have hY_mean : ∀ j : Fin n, ∫ w, Y j w ∂Pn = 0 := fun j ↦ by
    let φ : (Fin n → ℝ × ℝ) → ℝ := fun w ↦ coord (w j)
    have hφ : Measurable φ := hcoord_meas.comp (measurable_pi_apply j)
    have hind_eq : (fun w ↦ if coord (w j) < x then (1 : ℝ) else 0) =
        (φ ⁻¹' Set.Iio x).indicator (fun _ ↦ (1 : ℝ)) := by
      ext w; by_cases h : coord (w j) < x <;> simp [φ, h]
    have hm_pre : MeasurableSet (φ ⁻¹' Set.Iio x) := hφ measurableSet_Iio
    have hint1 : Integrable (fun w ↦ if coord (w j) < x then (1 : ℝ) else 0) Pn := by
      rw [hind_eq]; exact (integrable_const (1 : ℝ)).indicator hm_pre
    change (∫ w, ((if coord (w j) < x then (1 : ℝ) else 0) - x) ∂Pn) = 0
    rw [integral_sub hint1 (integrable_const x), integral_const, probReal_univ, one_smul, hind_eq,
      integral_indicator_const _ hm_pre, smul_eq_mul, mul_one,
      ← map_measureReal_apply hφ measurableSet_Iio,
      map_coord_pi_eval μ coord hcoord_meas hcoord_unif j,
      measureReal_congr (Iio_ae_eq_Iic (μ := unitUniformMeasure) (a := x)),
      measureReal_Iic_unitUniformMeasure_of_mem_Icc hx, sub_self]
  have hprod_int : ∀ j k : Fin n, Integrable (fun w ↦ Y j w * Y k w) Pn := fun j k ↦
    Integrable.of_bound ((hY_meas j).mul (hY_meas k)).aestronglyMeasurable 1
      (Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_mem_Icc_zero_one ⟨abs_nonneg _, hY_bdd j w⟩ ⟨abs_nonneg _, hY_bdd k w⟩).2)
  have hprod_le : ∀ j k : Fin n, ∫ w, Y j w * Y k w ∂Pn ≤ if j = k then 1 else 0 := fun j k ↦ by
    split_ifs with hjk
    · subst hjk
      calc ∫ w, Y j w * Y j w ∂Pn
          ≤ ∫ _, (1 : ℝ) ∂Pn := integral_mono (hprod_int j j) (integrable_const 1) fun w ↦ by
            have := (mul_mem_Icc_zero_one ⟨abs_nonneg _, hY_bdd j w⟩ ⟨abs_nonneg _, hY_bdd j w⟩).2
            rwa [← abs_mul, abs_mul_self] at this
        _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    · have hg_m : Measurable (fun p : ℝ × ℝ ↦ (if coord p < x then (1 : ℝ) else 0) - x) :=
        (Measurable.ite (measurableSet_lt hcoord_meas measurable_const)
          measurable_const measurable_const).sub measurable_const
      have hind := (iIndepFun_pi (μ := fun _ : Fin n ↦ μ.toMeasure)
        (fun _ ↦ hg_m.aemeasurable)).indepFun hjk
      have heq := hind.integral_fun_mul_eq_mul_integral
        (hY_meas j).aestronglyMeasurable (hY_meas k).aestronglyMeasurable
      change ∫ w, Y j w * Y k w ∂Pn = (∫ w, Y j w ∂Pn) * (∫ w, Y k w ∂Pn) at heq
      rw [heq, hY_mean j, zero_mul]
  let S (w : Fin n → ℝ × ℝ) : ℝ := ∑ j : Fin n, Y j w
  have hS_eq : ∀ w : Fin n → ℝ × ℝ,
      ((Finset.univ.filter fun j : Fin n ↦ coord (w j) < x).card : ℝ) - (n : ℝ) * x = S w := by
    intro w; dsimp only [S, Y]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.card_filter, Nat.cast_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hexp : (fun w ↦ S w ^ 2) = fun w ↦ ∑ j : Fin n, ∑ k : Fin n, Y j w * Y k w := by
    ext w; dsimp only [S]; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hS2_int : Integrable (fun w ↦ S w ^ 2) Pn := by
    rw [hexp]
    exact integrable_sum_finset _ fun j _ ↦ integrable_sum_finset _ fun k _ ↦ hprod_int j k
  have hS2_le : ∫ w, S w ^ 2 ∂Pn ≤ n := by
    rw [hexp, integral_sum_finset _ fun j _ ↦ integrable_sum_finset _ fun k _ ↦ hprod_int j k]
    calc ∑ j : Fin n, ∫ w, (∑ k : Fin n, Y j w * Y k w) ∂Pn
        = ∑ j : Fin n, ∑ k : Fin n, ∫ w, Y j w * Y k w ∂Pn :=
          Finset.sum_congr rfl fun j _ ↦ integral_sum_finset _ fun k _ ↦ hprod_int j k
      _ ≤ ∑ j : Fin n, ∑ k : Fin n, if j = k then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hprod_le j k
      _ = n := by simp
  let A : Set (Fin n → ℝ × ℝ) := {w | δ ≤ |S w|}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun j _ ↦ hY_meas j))
  have hmarkov : δ ^ 2 * Pn.real A ≤ ∫ w, S w ^ 2 ∂Pn := by
    calc δ ^ 2 * Pn.real A
        = ∫ w, A.indicator (fun _ ↦ δ ^ 2) w ∂Pn := by
          rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_comm]
      _ ≤ ∫ w, S w ^ 2 ∂Pn :=
          integral_mono ((integrable_const (δ ^ 2)).indicator hA_meas) hS2_int fun w ↦ by
            by_cases hw : w ∈ A
            · rw [Set.indicator_of_mem hw]
              exact (pow_le_pow_left₀ hδ.le hw 2).trans_eq (sq_abs _)
            · rw [Set.indicator_of_notMem hw]; positivity
  have hset : {w : Fin n → ℝ × ℝ | δ ≤
      |((Finset.univ.filter fun j : Fin n ↦ coord (w j) < x).card : ℝ) - (n : ℝ) * x|} = A := by
    ext w; simp only [Set.mem_ofPred_eq, A, hS_eq]
  rw [hset]
  exact (le_div_iff₀ (pow_pos hδ 2)).mpr (by linarith)

private lemma tendsto_sum_rankWeight_patternDensity (μ : Permuton) (u v : ℝ) :
    Tendsto (fun n : ℕ ↦ ∑ π ∈ PatternPerm.permsOfSize (n + 1),
        rankWeight n u v π * μ.patternDensity π)
      atTop (𝓝 (jointCdf μ.toMeasure u v)) := by
  classical
  let S_set (n : ℕ) : Set ((ℝ × ℝ) × (Fin n → ℝ × ℝ)) :=
    {q | (Finset.univ.filter fun j : Fin n ↦ (q.2 j).1 < q.1.1).card <
          ⌊((n + 1 : ℕ) : ℝ) * u⌋₊ ∧
         (Finset.univ.filter fun j : Fin n ↦ (q.2 j).2 < q.1.2).card <
          ⌊((n + 1 : ℕ) : ℝ) * v⌋₊}
  have hS_meas : ∀ n : ℕ, MeasurableSet (S_set n) := fun n ↦
    ((measurable_card_lt_fun
        (fun j ↦ measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))
        (measurable_fst.comp measurable_fst)) measurableSet_Iio).inter
      ((measurable_card_lt_fun
        (fun j ↦ measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))
        (measurable_snd.comp measurable_fst)) measurableSet_Iio)
  let sliceProb (n : ℕ) (p : ℝ × ℝ) : ℝ :=
    (Measure.pi fun _ : Fin n ↦ μ.toMeasure).real (Prod.mk p ⁻¹' S_set n)
  have hslice_meas : ∀ n : ℕ, Measurable (sliceProb n) := fun n ↦
    ENNReal.measurable_toReal.comp
      (measurable_measure_prodMk_left (ν := Measure.pi fun _ : Fin n ↦ μ.toMeasure) (hS_meas n))
  have hrep : ∀ n : ℕ, ∑ π ∈ PatternPerm.permsOfSize (n + 1),
      rankWeight n u v π * μ.patternDensity π = ∫ p, sliceProb n p ∂μ.toMeasure := fun n ↦ by
    rw [sum_rankWeight_patternDensity_eq]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ × ℝ) 0
    have he_pres := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ.toMeasure) 0
    have hpre : e ⁻¹' S_set n =
        {z | (Finset.univ.filter fun j : Fin n ↦ (z j.succ).1 < (z 0).1).card <
              ⌊((n + 1 : ℕ) : ℝ) * u⌋₊ ∧
            (Finset.univ.filter fun j : Fin n ↦ (z j.succ).2 < (z 0).2).card <
              ⌊((n + 1 : ℕ) : ℝ) * v⌋₊} := rfl
    rw [← hpre, measureReal_def, he_pres.measure_preimage (hS_meas n).nullMeasurableSet,
      Measure.prod_apply (hS_meas n)]
    have hslice_int : Integrable (sliceProb n) μ.toMeasure :=
      Integrable.of_bound (hslice_meas n).aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
    have hofReal := ofReal_integral_eq_lintegral_ofReal hslice_int
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    have hlin : (∫⁻ p, ENNReal.ofReal (sliceProb n p) ∂μ.toMeasure) =
        ∫⁻ p, (Measure.pi fun _ : Fin n ↦ μ.toMeasure) (Prod.mk p ⁻¹' S_set n) ∂μ.toMeasure :=
      lintegral_congr fun _ ↦ ofReal_measureReal
    rw [← hlin, ← hofReal, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  have hdev : ∀ (coord : ℝ × ℝ → ℝ), Measurable coord →
      Measure.map coord μ.toMeasure = unitUniformMeasure →
      ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → ∀ {η : ℝ}, 0 < η →
      Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ.toMeasure).real
        {w | (n : ℝ) * η ≤ |((Finset.univ.filter fun j : Fin n ↦ coord (w j) < x).card : ℝ) -
          (n : ℝ) * x|}) atTop (𝓝 0) := by
    intro coord hc hu x hx η hη
    have h0 : Tendsto (fun n : ℕ ↦ 1 / (η ^ 2 * (n : ℝ))) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := 1 / η ^ 2)).div_atTop tendsto_natCast_atTop_atTop).congr
        fun n ↦ by ring
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h0
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (chebyshev_empirical_lt μ coord hc hu hx n (mul_pos hn_pos hη)).trans_eq
      (by field_simp [hn_pos.ne', hη.ne'])
  have h1d : ∀ (coord : ℝ × ℝ → ℝ) (hc : Measurable coord)
      (hu : Measure.map coord μ.toMeasure = unitUniformMeasure) {x t : ℝ}
      (hx : x ∈ Set.Ioo (0 : ℝ) 1),
      (x < t → Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ.toMeasure).real
        {w | ¬ (Finset.univ.filter fun j : Fin n ↦ coord (w j) < x).card <
          ⌊((n + 1 : ℕ) : ℝ) * t⌋₊}) atTop (𝓝 0)) ∧
      (t < x → Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ.toMeasure).real
        {w | (Finset.univ.filter fun j : Fin n ↦ coord (w j) < x).card <
          ⌊((n + 1 : ℕ) : ℝ) * t⌋₊}) atTop (𝓝 0)) := by
    intro coord hc hu x t hx
    have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    refine ⟨fun hxt ↦ ?_, fun htx ↦ ?_⟩
    · let η : ℝ := (t - x) / 2; have hη : 0 < η := by dsimp [η]; linarith
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((1 - t) / η)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        (hdev coord hc hu hx_Icc hη)
      filter_upwards [Filter.eventually_ge_atTop N₁] with n hn
      have hgt : 1 - t < (n : ℝ) * η :=
        (div_lt_iff₀ hη).mp (hN₁.trans_le (by exact_mod_cast hn))
      refine measureReal_mono fun w hw ↦ ?_
      have hge : (⌊((n + 1 : ℕ) : ℝ) * t⌋₊ : ℝ) ≤
          ((Finset.univ.filter fun j : Fin n ↦ coord (w j) < x).card : ℝ) :=
        by exact_mod_cast not_lt.mp hw
      have hfl : ((n : ℝ) + 1) * t < (⌊((n + 1 : ℕ) : ℝ) * t⌋₊ : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * t)
        have hp : (((n + 1 : ℕ) : ℝ) * t) = ((n : ℝ) + 1) * t := by push_cast; ring
        linarith
      change (n : ℝ) * η ≤
        |((Finset.univ.filter fun j : Fin n ↦ coord (w j) < x).card : ℝ) - (n : ℝ) * x|
      exact (by dsimp [η] at hgt ⊢; linarith : (n : ℝ) * η ≤ _).trans (le_abs_self _)
    · rcases le_or_gt t 0 with ht0 | ht0
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        have hfl : ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ = 0 :=
          Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (n + 1)) ht0)
        have hemp : {w : Fin n → ℝ × ℝ |
            (Finset.univ.filter fun j : Fin n ↦ coord (w j) < x).card <
              ⌊((n + 1 : ℕ) : ℝ) * t⌋₊} = ∅ := by
          ext w; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, hfl, Nat.not_lt_zero]
        rw [hemp, measureReal_empty]
      · let η : ℝ := (x - t) / 2; have hη : 0 < η := by dsimp [η]; linarith
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt (t / η)
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
          (hdev coord hc hu hx_Icc hη)
        filter_upwards [Filter.eventually_ge_atTop N₁] with n hn
        have hgt : t < (n : ℝ) * η :=
          (div_lt_iff₀ hη).mp (hN₁.trans_le (by exact_mod_cast hn))
        refine measureReal_mono fun w hw ↦ ?_
        have hlt_c : ((Finset.univ.filter fun j : Fin n ↦ coord (w j) < x).card : ℝ) <
            (⌊((n + 1 : ℕ) : ℝ) * t⌋₊ : ℝ) := by exact_mod_cast hw
        have hfl : (⌊((n + 1 : ℕ) : ℝ) * t⌋₊ : ℝ) ≤ ((n : ℝ) + 1) * t := by
          have := Nat.floor_le (a := ((n + 1 : ℕ) : ℝ) * t) (by positivity)
          have hp : (((n + 1 : ℕ) : ℝ) * t) = ((n : ℝ) + 1) * t := by push_cast; ring
          linarith
        have hd : (n : ℝ) * η ≤ (n : ℝ) * x -
            ((Finset.univ.filter fun j : Fin n ↦ coord (w j) < x).card : ℝ) := by
          dsimp [η] at hgt ⊢; linarith
        have habs := neg_le_abs
          (((Finset.univ.filter fun j : Fin n ↦ coord (w j) < x).card : ℝ) - (n : ℝ) * x)
        change (n : ℝ) * η ≤
          |((Finset.univ.filter fun j : Fin n ↦ coord (w j) < x).card : ℝ) - (n : ℝ) * x|
        linarith
  have hae_lim : ∀ᵐ p ∂μ.toMeasure, Tendsto (fun n ↦ sliceProb n p) atTop
      (𝓝 ((Set.Iic u ×ˢ Set.Iic v).indicator (1 : (ℝ × ℝ) → ℝ) p)) := by
    filter_upwards [μ.ae_mem_Ioo, ae_fst_ne μ u, ae_snd_ne μ v] with p hp hpu hpv
    have hx := h1d (t := u) Prod.fst measurable_fst
      μ.isPermuton.isCoupling.measurePreserving_fst.map_eq hp.1
    have hy := h1d (t := v) Prod.snd measurable_snd
      μ.isPermuton.isCoupling.measurePreserving_snd.map_eq hp.2
    by_cases hmem : p ∈ Set.Iic u ×ˢ Set.Iic v
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      have hbad := (hx.1 (lt_of_le_of_ne hmem.1 hpu)).add (hy.1 (lt_of_le_of_ne hmem.2 hpv))
      rw [add_zero] at hbad
      have h1 : Tendsto (fun n : ℕ ↦ 1 - sliceProb n p) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sub_nonneg.mpr
          ((measureReal_mono (subset_univ _)).trans_eq probReal_univ))
          (fun n ↦ by
            let Pn := Measure.pi fun _ : Fin n ↦ μ.toMeasure
            let Ax : Set (Fin n → ℝ × ℝ) := {w | (Finset.univ.filter fun j : Fin n ↦
              (w j).1 < p.1).card < ⌊((n + 1 : ℕ) : ℝ) * u⌋₊}
            let Ay : Set (Fin n → ℝ × ℝ) := {w | (Finset.univ.filter fun j : Fin n ↦
              (w j).2 < p.2).card < ⌊((n + 1 : ℕ) : ℝ) * v⌋₊}
            have huniv : (1 : ℝ) ≤ Pn.real (Ax ∩ Ay) + Pn.real (Axᶜ ∪ Ayᶜ) := by
              have h0 : (1 : ℝ) = Pn.real ((Ax ∩ Ay) ∪ (Ax ∩ Ay)ᶜ) := by
                rw [Set.union_compl_self, probReal_univ]
              exact h0.trans_le (Set.compl_inter Ax Ay ▸ measureReal_union_le _ _)
            have hcompl := measureReal_union_le (μ := Pn) Axᶜ Ayᶜ
            change 1 - Pn.real (Ax ∩ Ay) ≤ Pn.real Axᶜ + Pn.real Ayᶜ; linarith) hbad
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    · rw [Set.indicator_of_notMem hmem]
      simp only [mem_prod, mem_Iic, not_and_or, not_le] at hmem
      rcases hmem with hup | hvp
      · exact squeeze_zero (fun _ ↦ measureReal_nonneg)
          (fun _ ↦ measureReal_mono fun _ hw ↦ hw.1) (hx.2 hup)
      · exact squeeze_zero (fun _ ↦ measureReal_nonneg)
          (fun _ ↦ measureReal_mono fun _ hw ↦ hw.2) (hy.2 hvp)
  simp_rw [hrep]
  rw [jointCdf_def, ← integral_indicator_one (measurableSet_Iic.prod measurableSet_Iic)]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (hslice_meas n).aestronglyMeasurable) (integrable_const 1)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ) hae_lim

/-- **Pattern-Density Determinacy of Permutons**: two permutons with the same finite pattern
densities are equal. -/
theorem eq_of_forall_patternDensity_eq {μ ν : Permuton}
    (h : ∀ π : PatternPerm, μ.patternDensity π = ν.patternDensity π) : μ = ν := by
  refine Permuton.ext (eq_of_jointCdf_eq fun u v ↦ ?_)
  have heq : (fun n : ℕ ↦ ∑ π ∈ PatternPerm.permsOfSize (n + 1),
        rankWeight n u v π * μ.patternDensity π) =
      (fun n : ℕ ↦ ∑ π ∈ PatternPerm.permsOfSize (n + 1),
        rankWeight n u v π * ν.patternDensity π) := by ext n; simp_rw [h]
  exact tendsto_nhds_unique (tendsto_sum_rankWeight_patternDensity μ u v)
    (heq ▸ tendsto_sum_rankWeight_patternDensity ν u v)

/-- **Equivalence of Weak and Pattern-Density Convergence**: a net of permutons converges weakly
to `μ₀` if and only if all finite pattern densities converge to those of `μ₀`. -/
theorem tendsto_iff_forall_patternDensity_tendsto {ι : Type*} {l : Filter ι} {μ : ι → Permuton}
    {μ₀ : Permuton} :
    Tendsto μ l (𝓝 μ₀) ↔
      ∀ π : PatternPerm, Tendsto (fun i ↦ (μ i).patternDensity π) l (𝓝 (μ₀.patternDensity π)) :=
  tendsto_iff_forall_continuous_tendsto continuous_patternDensity
    fun _ h ↦ eq_of_forall_patternDensity_eq h

/-- Cut-distance convergence is equivalent to convergence of all finite pattern densities. -/
theorem cutDist_tendsto_iff_forall_patternDensity_tendsto {ι : Type*} {l : Filter ι}
    {μ : ι → Permuton} {μ₀ : Permuton} :
    Tendsto (fun i ↦ cutDist (μ i) μ₀) l (𝓝 0) ↔
      ∀ π : PatternPerm, Tendsto (fun i ↦ (μ i).patternDensity π) l (𝓝 (μ₀.patternDensity π)) :=
  tendsto_iff_cutDist_tendsto.symm.trans tendsto_iff_forall_patternDensity_tendsto

/-! ### 4. Uniform Convergence of Measure-Preserving Graph Maps -/

/-- Quantitative stability of graph permutons: if two `unitUniformMeasure`-preserving maps `f, g`
satisfy `|f x - g x| ≤ ε` on `[0, 1]` with `0 ≤ ε`, then their graph permutons have cut distance
at most `2 * ε`. -/
theorem cutDist_ofMeasurePreserving_le {f g : ℝ → ℝ} {ε : ℝ}
    (hf : MeasurePreserving f unitUniformMeasure unitUniformMeasure)
    (hg : MeasurePreserving g unitUniformMeasure unitUniformMeasure)
    (hε : 0 ≤ ε) (hfg : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - g x| ≤ ε) :
    cutDist (ofMeasurePreserving f hf) (ofMeasurePreserving g hg) ≤ 2 * ε := by
  have one_side : ∀ {φ ψ : ℝ → ℝ}
      (hφ : MeasurePreserving φ unitUniformMeasure unitUniformMeasure)
      (hψ : MeasurePreserving ψ unitUniformMeasure unitUniformMeasure),
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |φ x - ψ x| ≤ ε) →
      ∀ (x₁ x₂ y₁ y₂ : ℝ), 0 ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ 1 →
        (ofMeasurePreserving φ hφ).toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) -
          (ofMeasurePreserving ψ hψ).toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) ≤ 2 * ε := by
    intro φ ψ hφ hψ hclose x₁ x₂ y₁ y₂ hx₁ _ hx₂
    let R := Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂
    have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
    have hmφ : Measurable (fun x : ℝ ↦ (x, φ x)) := measurable_id.prodMk hφ.measurable
    have hmψ : Measurable (fun x : ℝ ↦ (x, ψ x)) := measurable_id.prodMk hψ.measurable
    rw [toMeasure_ofMeasurePreserving, toMeasure_ofMeasurePreserving, graphMeasure_def,
      graphMeasure_def, map_measureReal_apply hmφ hR_meas, map_measureReal_apply hmψ hR_meas]
    let Aφ : Set ℝ := (fun x ↦ (x, φ x)) ⁻¹' R
    let Aψ : Set ℝ := (fun x ↦ (x, ψ x)) ⁻¹' R
    let B : Set ℝ := Set.Icc (y₁ - ε) y₁ ∪ Set.Icc y₂ (y₂ + ε)
    have hcov : Aφ ⊆ Aψ ∪ ψ ⁻¹' B := fun x hxA ↦ by
      have hd := abs_le.mp (hclose x ⟨hx₁.trans hxA.1.1, hxA.1.2.trans hx₂⟩)
      by_cases hxψ : ψ x ∈ Set.Icc y₁ y₂
      · exact Or.inl ⟨hxA.1, hxψ⟩
      · simp only [mem_Icc, not_and_or, not_le] at hxψ
        rcases hxψ with hlt | hgt
        · exact Or.inr (Or.inl ⟨by linarith [hxA.2.1], hlt.le⟩)
        · exact Or.inr (Or.inr ⟨hgt.le, by linarith [hxA.2.2]⟩)
    have hle1 := (measureReal_mono (μ := unitUniformMeasure) hcov).trans
      (measureReal_union_le Aψ (ψ ⁻¹' B))
    have hmp_B : unitUniformMeasure.real (ψ ⁻¹' B) = unitUniformMeasure.real B := by
      rw [← map_measureReal_apply hψ.measurable (measurableSet_Icc.union measurableSet_Icc),
        hψ.map_eq]
    have hB_le : unitUniformMeasure.real B ≤ 2 * ε :=
      (measureReal_union_le _ _).trans ((add_le_add
        (measureReal_unitUniformMeasure_Icc_le (by linarith [hε]))
        (measureReal_unitUniformMeasure_Icc_le (by linarith [hε]))).trans_eq (by ring))
    linarith
  refine cutDist_le_iff.mpr fun x₁ x₂ y₁ y₂ hx₁ hx hx₂ _ _ _ ↦ ?_
  have hba := one_side hg hf (fun x hx01 ↦ by rw [abs_sub_comm]; exact hfg x hx01)
    x₁ x₂ y₁ y₂ hx₁ hx hx₂
  have hab := one_side hf hg hfg x₁ x₂ y₁ y₂ hx₁ hx hx₂
  exact abs_le.mpr ⟨by linarith, hab⟩

/-- Uniform convergence on `[0, 1]` of `unitUniformMeasure`-preserving maps implies weak
convergence of their induced graph permutons. -/
theorem tendsto_ofMeasurePreserving_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {f : ι → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (hf : ∀ i, MeasurePreserving (f i) unitUniformMeasure unitUniformMeasure)
    (hf₀ : MeasurePreserving f₀ unitUniformMeasure unitUniformMeasure)
    (hunif : TendstoUniformlyOn f f₀ l (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun i ↦ ofMeasurePreserving (f i) (hf i)) l (𝓝 (ofMeasurePreserving f₀ hf₀)) := by
  rw [tendsto_iff_cutDist_tendsto, Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  filter_upwards [hunif (ε / 3) (by positivity)] with i hi
  have hcut := cutDist_ofMeasurePreserving_le (ε := ε / 3) (hf i) hf₀ (by positivity)
    fun x hx ↦ by have hlt := hi x hx; rw [Real.dist_eq, abs_sub_comm] at hlt; exact hlt.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cutDist_nonneg _ _)]
  linarith

end Permuton

end ProbabilityTheory
