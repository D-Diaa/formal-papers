module

public import PaperLib.Probability.BrownianMotion.BridgeSupremum
public import PaperLib.Statistics.GoodnessOfFit.RankedProbabilityScore
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two-Sample Kolmogorov–Smirnov Statistic and Survival Distribution

Finite-sample two-sample Kolmogorov–Smirnov supremum statistic `Statistics.ksTwoSampleStat`,
its pseudometric, monotone-transformation invariance, and finite-support attainment properties,
exact bridges to `ProbabilityTheory.empiricalCdfOfFintype` and
`ProbabilityTheory.kolmogorovSmirnovDist`, together with the Kolmogorov survival function
`Statistics.kolmogorovSurvival` defined via `1 - ProbabilityTheory.kolmogorovSmirnovCdf`, two-sample
$p$-values, asymptotic critical values, and concrete witnesses on `Fin 2` and `Fin 3`.

## Main declarations

- `Statistics.ksTwoSampleStat`, `Statistics.bddAbove_range_abs_empiricalCdf_sub`,
  `Statistics.abs_empiricalCdf_sub_le_ksTwoSampleStat`, `Statistics.ksTwoSampleStat_nonneg`,
  `Statistics.ksTwoSampleStat_le_one`, `Statistics.ksTwoSampleStat_self`,
  `Statistics.ksTwoSampleStat_comm`, `Statistics.ksTwoSampleStat_triangle`: two-sample
  Kolmogorov–Smirnov supremum statistic over `Statistics.empiricalCdf`, unit-interval bounds, and
  pseudometric axioms.
- `Statistics.empiricalCdf_univ_eq_empiricalCdfOfFintype`,
  `Statistics.ksTwoSampleStat_univ_eq_kolmogorovSmirnovDist`: exact bridges on nonempty finite
  index types to `ProbabilityTheory.empiricalCdfOfFintype` and
  `ProbabilityTheory.kolmogorovSmirnovDist` of `TauCeti.Probability.empiricalMeasureOfFintype`.
- `Statistics.ksTwoSampleStat_comp_strictMono`,
  `Statistics.exists_mem_image_union_ksTwoSampleStat_eq`, `Statistics.ksTwoSampleStat_map_equiv`,
  `Statistics.ksTwoSampleStat_comp_equiv`, `Statistics.ksTwoSampleStat_eq_zero_iff`,
  `Statistics.ksTwoSampleStat_eq_one_of_lt`: invariance under strictly increasing transformations
  and sample bijections, attainment on the finite union of sample values, zero characterization,
  and strict separation attainment.
- `Statistics.kolmogorovSurvivalTerm`, `Statistics.kolmogorovSurvival`,
  `Statistics.kolmogorovSurvival_of_nonpos`, `Statistics.kolmogorovSurvival_zero`,
  `Statistics.kolmogorovSurvival_of_pos`, `Statistics.summable_abs_kolmogorovSurvivalTerm`,
  `Statistics.summable_kolmogorovSurvivalTerm`, `Statistics.kolmogorovSurvival_nonneg`,
  `Statistics.kolmogorovSurvival_le_one`, `Statistics.kolmogorovSurvival_pos`,
  `Statistics.kolmogorovSurvival_lt_two_mul_exp`, `Statistics.kolmogorovSurvival_le_two_mul_exp`,
  `Statistics.continuous_kolmogorovSurvival`, `Statistics.antitone_kolmogorovSurvival`,
  `Statistics.tendsto_kolmogorovSurvival_atTop`: Kolmogorov survival distribution
  $Q(z) = 1 - K_{\mathrm{CDF}}(z)$, alternating-series representation and bounds
  $0 \le Q(z) \le \min(1, 2 e^{-2z^2})$ for $z \ge 0$, continuity, antitonicity, and vanishing at
  $+\infty$.
- `Statistics.ksTwoSamplePValue`, `Statistics.ksTwoSamplePValue_eq_one_of_nonpos`,
  `Statistics.ksTwoSamplePValue_zero`, `Statistics.ksTwoSamplePValue_nonneg`,
  `Statistics.ksTwoSamplePValue_le_one`, `Statistics.ksTwoSamplePValue_le_two_mul_exp`,
  `Statistics.ksCriticalValue`, `Statistics.ksCriticalValue_nonneg`,
  `Statistics.ksCriticalValue_pos`, `Statistics.two_mul_exp_neg_two_mul_ksCriticalValue_sq`,
  `Statistics.ksTwoSamplePValue_ksCriticalValue_le`: two-sample asymptotic $p$-value, critical
  value threshold, exact exponential inversion identity, and asymptotic level calibration bound.
- `Statistics.ksTwoSampleStat_fin2_witnesses`, `Statistics.ksTwoSampleStat_fin3_witnesses`,
  `Statistics.ksCriticalValue_fin2_fin3_witness`: concrete numerical witnesses on `Fin 2` and
  `Fin 3` attaining exact values `1`, `1 / 2`, and `0`, together with critical-value calibration.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Statistics

/-! ### Two-Sample Kolmogorov–Smirnov Statistic -/

section TwoSampleStat

variable {ι₁ ι₂ ι₃ : Type*}

/-- Two-sample Kolmogorov–Smirnov supremum statistic
$\sup_{t \in \mathbb{R}} |\hat{F}_{s_1, x}(t) - \hat{F}_{s_2, y}(t)|$ comparing the empirical
cumulative distribution functions of two finite real samples. -/
noncomputable def ksTwoSampleStat (s₁ : Finset ι₁) (x : ι₁ → ℝ)
    (s₂ : Finset ι₂) (y : ι₂ → ℝ) : ℝ :=
  ⨆ t : ℝ, |empiricalCdf s₁ x t - empiricalCdf s₂ y t|

/-- Definitional unfolding of `Statistics.ksTwoSampleStat`. -/
lemma ksTwoSampleStat_def (s₁ : Finset ι₁) (x : ι₁ → ℝ) (s₂ : Finset ι₂) (y : ι₂ → ℝ) :
    ksTwoSampleStat s₁ x s₂ y = ⨆ t : ℝ, |empiricalCdf s₁ x t - empiricalCdf s₂ y t| := rfl

/-- The pointwise differences `|empiricalCdf s₁ x t - empiricalCdf s₂ y t|` are bounded above
by `1`. -/
lemma bddAbove_range_abs_empiricalCdf_sub (s₁ : Finset ι₁) (x : ι₁ → ℝ)
    (s₂ : Finset ι₂) (y : ι₂ → ℝ) :
    BddAbove (Set.range fun t : ℝ ↦ |empiricalCdf s₁ x t - empiricalCdf s₂ y t|) := by
  refine ⟨1, Set.forall_mem_range.mpr fun t ↦ ?_⟩
  have h10 := empiricalCdf_nonneg s₁ x t
  have h11 := empiricalCdf_le_one s₁ x t
  have h20 := empiricalCdf_nonneg s₂ y t
  have h21 := empiricalCdf_le_one s₂ y t
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every pointwise empirical CDF difference is bounded above by `Statistics.ksTwoSampleStat`. -/
theorem abs_empiricalCdf_sub_le_ksTwoSampleStat (s₁ : Finset ι₁) (x : ι₁ → ℝ)
    (s₂ : Finset ι₂) (y : ι₂ → ℝ) (t : ℝ) :
    |empiricalCdf s₁ x t - empiricalCdf s₂ y t| ≤ ksTwoSampleStat s₁ x s₂ y := by
  rw [ksTwoSampleStat_def]
  exact le_ciSup (bddAbove_range_abs_empiricalCdf_sub s₁ x s₂ y) t

/-- Nonnegativity of `Statistics.ksTwoSampleStat`. -/
lemma ksTwoSampleStat_nonneg (s₁ : Finset ι₁) (x : ι₁ → ℝ)
    (s₂ : Finset ι₂) (y : ι₂ → ℝ) :
    0 ≤ ksTwoSampleStat s₁ x s₂ y :=
  (abs_nonneg _).trans (abs_empiricalCdf_sub_le_ksTwoSampleStat s₁ x s₂ y 0)

/-- Unit upper bound `Statistics.ksTwoSampleStat s₁ x s₂ y ≤ 1`. -/
theorem ksTwoSampleStat_le_one (s₁ : Finset ι₁) (x : ι₁ → ℝ)
    (s₂ : Finset ι₂) (y : ι₂ → ℝ) :
    ksTwoSampleStat s₁ x s₂ y ≤ 1 := by
  rw [ksTwoSampleStat_def]
  refine ciSup_le fun t ↦ ?_
  have h10 := empiricalCdf_nonneg s₁ x t
  have h11 := empiricalCdf_le_one s₁ x t
  have h20 := empiricalCdf_nonneg s₂ y t
  have h21 := empiricalCdf_le_one s₂ y t
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Reflexivity: `Statistics.ksTwoSampleStat s x s x = 0`. -/
@[simp, grind =]
theorem ksTwoSampleStat_self (s : Finset ι₁) (x : ι₁ → ℝ) :
    ksTwoSampleStat s x s x = 0 := by
  simp [ksTwoSampleStat_def]

/-- Empty-sample reduction: `Statistics.ksTwoSampleStat ∅ x ∅ y = 0`. -/
@[simp, grind =]
lemma ksTwoSampleStat_empty_empty (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    ksTwoSampleStat (∅ : Finset ι₁) x (∅ : Finset ι₂) y = 0 := by
  simp [ksTwoSampleStat_def]

/-- Symmetry of `Statistics.ksTwoSampleStat`. -/
theorem ksTwoSampleStat_comm (s₁ : Finset ι₁) (x : ι₁ → ℝ)
    (s₂ : Finset ι₂) (y : ι₂ → ℝ) :
    ksTwoSampleStat s₁ x s₂ y = ksTwoSampleStat s₂ y s₁ x := by
  simp only [ksTwoSampleStat_def, abs_sub_comm]

/-- Triangle inequality for `Statistics.ksTwoSampleStat`. -/
theorem ksTwoSampleStat_triangle (s₁ : Finset ι₁) (x : ι₁ → ℝ)
    (s₂ : Finset ι₂) (y : ι₂ → ℝ) (s₃ : Finset ι₃) (z : ι₃ → ℝ) :
    ksTwoSampleStat s₁ x s₃ z ≤ ksTwoSampleStat s₁ x s₂ y + ksTwoSampleStat s₂ y s₃ z := by
  rw [ksTwoSampleStat_def]
  refine ciSup_le fun t ↦ ?_
  calc
    |empiricalCdf s₁ x t - empiricalCdf s₃ z t|
        ≤ |empiricalCdf s₁ x t - empiricalCdf s₂ y t| +
            |empiricalCdf s₂ y t - empiricalCdf s₃ z t| := abs_sub_le _ _ _
    _ ≤ ksTwoSampleStat s₁ x s₂ y + ksTwoSampleStat s₂ y s₃ z :=
        add_le_add (abs_empiricalCdf_sub_le_ksTwoSampleStat s₁ x s₂ y t)
          (abs_empiricalCdf_sub_le_ksTwoSampleStat s₂ y s₃ z t)

/-- On any nonempty finite index type, `Statistics.empiricalCdf Finset.univ x t` agrees with
`ProbabilityTheory.empiricalCdfOfFintype x t`. -/
theorem empiricalCdf_univ_eq_empiricalCdfOfFintype {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (t : ℝ) :
    empiricalCdf Finset.univ x t = ProbabilityTheory.empiricalCdfOfFintype x t := by
  rw [empiricalCdf_eq_sum_ite, Finset.card_univ, ProbabilityTheory.empiricalCdfOfFintype_apply,
    div_eq_inv_mul]
  congr 1

/-- On nonempty finite sample types, `Statistics.ksTwoSampleStat Finset.univ x Finset.univ y`
equals `ProbabilityTheory.kolmogorovSmirnovDist` between the corresponding empirical measures. -/
theorem ksTwoSampleStat_univ_eq_kolmogorovSmirnovDist [Fintype ι₁] [Nonempty ι₁]
    [Fintype ι₂] [Nonempty ι₂] (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    ksTwoSampleStat Finset.univ x Finset.univ y =
      ProbabilityTheory.kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : MeasureTheory.Measure ℝ)
        (TauCeti.Probability.empiricalMeasureOfFintype y : MeasureTheory.Measure ℝ) := by
  rw [ksTwoSampleStat_def, ProbabilityTheory.kolmogorovSmirnovDist_def]
  change sSup (Set.range fun t : ℝ ↦
      |empiricalCdf Finset.univ x t - empiricalCdf Finset.univ y t|) = _
  congr 2
  ext t
  rw [empiricalCdf_univ_eq_empiricalCdfOfFintype, empiricalCdf_univ_eq_empiricalCdfOfFintype,
    ProbabilityTheory.empiricalCdfOfFintype_def, ProbabilityTheory.empiricalCdfOfFintype_def]

private lemma exists_le_iff_strictMono_le {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (U : Finset ℝ) (t : ℝ) :
    ∃ u : ℝ, ∀ r ∈ U, φ r ≤ t ↔ r ≤ u := by
  by_cases hA : (U.filter fun r ↦ φ r ≤ t).Nonempty
  · refine ⟨(U.filter fun r ↦ φ r ≤ t).max' hA, fun r hr ↦ ⟨fun hφr ↦ ?_, fun hru ↦ ?_⟩⟩
    · exact Finset.le_max' _ r (Finset.mem_filter.mpr ⟨hr, hφr⟩)
    · have hmem : (U.filter fun r ↦ φ r ≤ t).max' hA ∈ U.filter fun r ↦ φ r ≤ t :=
        Finset.max'_mem _ hA
      exact (hφ.monotone hru).trans (Finset.mem_filter.mp hmem).2
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hA
    by_cases hU : U.Nonempty
    · refine ⟨U.min' hU - 1, fun r hr ↦ ⟨fun hφr ↦ False.elim (hA hr hφr), fun hru ↦ ?_⟩⟩
      have hmin : U.min' hU ≤ r := Finset.min'_le U r hr
      linarith
    · have hU' : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      exact ⟨0, fun r hr ↦ by simp [hU'] at hr⟩

/-- Order-preserving transformation invariance: composing both samples with a strictly increasing
function `φ : ℝ → ℝ` leaves `Statistics.ksTwoSampleStat` unchanged. -/
theorem ksTwoSampleStat_comp_strictMono (s₁ : Finset ι₁) (x : ι₁ → ℝ)
    (s₂ : Finset ι₂) (y : ι₂ → ℝ) {φ : ℝ → ℝ} (hφ : StrictMono φ) :
    ksTwoSampleStat s₁ (φ ∘ x) s₂ (φ ∘ y) = ksTwoSampleStat s₁ x s₂ y := by
  refine le_antisymm ?_ ?_
  · rw [ksTwoSampleStat_def]
    refine ciSup_le fun t ↦ ?_
    obtain ⟨u, hu⟩ := exists_le_iff_strictMono_le hφ (s₁.image x ∪ s₂.image y) t
    have h1 : empiricalCdf s₁ (φ ∘ x) t = empiricalCdf s₁ x u := by
      rw [empiricalCdf_def, empiricalCdf_def]
      congr 3
      exact Finset.filter_congr fun i hi ↦
        hu (x i) (Finset.mem_union_left _ (Finset.mem_image_of_mem x hi))
    have h2 : empiricalCdf s₂ (φ ∘ y) t = empiricalCdf s₂ y u := by
      rw [empiricalCdf_def, empiricalCdf_def]
      congr 3
      exact Finset.filter_congr fun j hj ↦
        hu (y j) (Finset.mem_union_right _ (Finset.mem_image_of_mem y hj))
    rw [h1, h2]
    exact abs_empiricalCdf_sub_le_ksTwoSampleStat s₁ x s₂ y u
  · rw [ksTwoSampleStat_def]
    refine ciSup_le fun u ↦ ?_
    have h1 : empiricalCdf s₁ x u = empiricalCdf s₁ (φ ∘ x) (φ u) := by
      rw [empiricalCdf_def, empiricalCdf_def]
      congr 3
      exact Finset.filter_congr fun i _ ↦ hφ.le_iff_le.symm
    have h2 : empiricalCdf s₂ y u = empiricalCdf s₂ (φ ∘ y) (φ u) := by
      rw [empiricalCdf_def, empiricalCdf_def]
      congr 3
      exact Finset.filter_congr fun j _ ↦ hφ.le_iff_le.symm
    rw [h1, h2]
    exact abs_empiricalCdf_sub_le_ksTwoSampleStat s₁ (φ ∘ x) s₂ (φ ∘ y) (φ u)

/-- Finite attainment: whenever at least one sample is nonempty, `Statistics.ksTwoSampleStat`
attains its supremum at some observed value in `s₁.image x ∪ s₂.image y`. -/
theorem exists_mem_image_union_ksTwoSampleStat_eq {s₁ : Finset ι₁} {s₂ : Finset ι₂}
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (h : s₁.Nonempty ∨ s₂.Nonempty) :
    ∃ t ∈ s₁.image x ∪ s₂.image y,
      ksTwoSampleStat s₁ x s₂ y = |empiricalCdf s₁ x t - empiricalCdf s₂ y t| := by
  set U : Finset ℝ := s₁.image x ∪ s₂.image y
  have hU : U.Nonempty := by
    rcases h with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact ⟨x i, Finset.mem_union_left _ (Finset.mem_image_of_mem x hi)⟩
    · exact ⟨y j, Finset.mem_union_right _ (Finset.mem_image_of_mem y hj)⟩
  obtain ⟨t₀, ht₀U, ht₀max⟩ :=
    Finset.exists_max_image U (fun t ↦ |empiricalCdf s₁ x t - empiricalCdf s₂ y t|) hU
  refine ⟨t₀, ht₀U, le_antisymm ?_ (abs_empiricalCdf_sub_le_ksTwoSampleStat s₁ x s₂ y t₀)⟩
  rw [ksTwoSampleStat_def]
  refine ciSup_le fun t ↦ ?_
  by_cases hA : (U.filter fun r ↦ r ≤ t).Nonempty
  · set u : ℝ := (U.filter fun r ↦ r ≤ t).max' hA
    have huA : u ∈ U.filter fun r ↦ r ≤ t := Finset.max'_mem _ hA
    have huU : u ∈ U := (Finset.mem_filter.mp huA).1
    have hut : u ≤ t := (Finset.mem_filter.mp huA).2
    have hiff : ∀ r ∈ U, r ≤ t ↔ r ≤ u := fun r hr ↦
      ⟨fun hrt ↦ Finset.le_max' _ r (Finset.mem_filter.mpr ⟨hr, hrt⟩), fun hru ↦ hru.trans hut⟩
    have h1 : empiricalCdf s₁ x t = empiricalCdf s₁ x u := by
      rw [empiricalCdf_def, empiricalCdf_def]
      congr 3
      exact Finset.filter_congr fun i hi ↦
        hiff (x i) (Finset.mem_union_left _ (Finset.mem_image_of_mem x hi))
    have h2 : empiricalCdf s₂ y t = empiricalCdf s₂ y u := by
      rw [empiricalCdf_def, empiricalCdf_def]
      congr 3
      exact Finset.filter_congr fun j hj ↦
        hiff (y j) (Finset.mem_union_right _ (Finset.mem_image_of_mem y hj))
    rw [h1, h2]
    exact ht₀max u huU
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hA
    have h1 : empiricalCdf s₁ x t = 0 := empiricalCdf_eq_zero_of_lt fun i hi ↦
      lt_of_not_ge (hA (Finset.mem_union_left _ (Finset.mem_image_of_mem x hi)))
    have h2 : empiricalCdf s₂ y t = 0 := empiricalCdf_eq_zero_of_lt fun j hj ↦
      lt_of_not_ge (hA (Finset.mem_union_right _ (Finset.mem_image_of_mem y hj)))
    rw [h1, h2, sub_zero, abs_zero]
    exact abs_nonneg _

/-- Reindexing sample sets along embeddings preserves `Statistics.ksTwoSampleStat`. -/
theorem ksTwoSampleStat_map_equiv {ι₁' ι₂' : Type*} (e₁ : ι₁' ≃ ι₁) (e₂ : ι₂' ≃ ι₂)
    (s₁ : Finset ι₁') (x : ι₁ → ℝ) (s₂ : Finset ι₂') (y : ι₂ → ℝ) :
    ksTwoSampleStat (s₁.map e₁.toEmbedding) x (s₂.map e₂.toEmbedding) y =
      ksTwoSampleStat s₁ (x ∘ e₁) s₂ (y ∘ e₂) := by
  have h1 : ∀ t, empiricalCdf (s₁.map e₁.toEmbedding) x t = empiricalCdf s₁ (x ∘ e₁) t := fun t ↦ by
    rw [empiricalCdf_def, empiricalCdf_def, Finset.card_map]
    congr 2
    rw [Finset.filter_map, Finset.card_map]
    rfl
  have h2 : ∀ t, empiricalCdf (s₂.map e₂.toEmbedding) y t = empiricalCdf s₂ (y ∘ e₂) t := fun t ↦ by
    rw [empiricalCdf_def, empiricalCdf_def, Finset.card_map]
    congr 2
    rw [Finset.filter_map, Finset.card_map]
    rfl
  simp only [ksTwoSampleStat_def, h1, h2]

/-- Permutation invariance: reindexing finite sample index types along bijections preserves
`Statistics.ksTwoSampleStat` on `Finset.univ`. -/
theorem ksTwoSampleStat_comp_equiv {ι₁' ι₂' : Type*}
    [Fintype ι₁] [Fintype ι₁'] [Fintype ι₂] [Fintype ι₂']
    (e₁ : ι₁' ≃ ι₁) (e₂ : ι₂' ≃ ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    ksTwoSampleStat Finset.univ (x ∘ e₁) Finset.univ (y ∘ e₂) =
      ksTwoSampleStat Finset.univ x Finset.univ y := by
  have h1 : (Finset.univ : Finset ι₁').map e₁.toEmbedding = Finset.univ := by
    ext i
    simp
  have h2 : (Finset.univ : Finset ι₂').map e₂.toEmbedding = Finset.univ := by
    ext j
    simp
  rw [← ksTwoSampleStat_map_equiv e₁ e₂ Finset.univ x Finset.univ y, h1, h2]

/-- Vanishing characterization: `Statistics.ksTwoSampleStat s₁ x s₂ y = 0` if and only if
the two empirical CDFs agree at every threshold `t : ℝ`. -/
theorem ksTwoSampleStat_eq_zero_iff (s₁ : Finset ι₁) (x : ι₁ → ℝ)
    (s₂ : Finset ι₂) (y : ι₂ → ℝ) :
    ksTwoSampleStat s₁ x s₂ y = 0 ↔ ∀ t : ℝ, empiricalCdf s₁ x t = empiricalCdf s₂ y t := by
  constructor
  · intro h t
    have hle := (abs_empiricalCdf_sub_le_ksTwoSampleStat s₁ x s₂ y t).trans_eq h
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  · intro h
    simp [ksTwoSampleStat_def, h]

/-- Complete sample separation: if `s₁` is nonempty and every value in `s₁` is strictly
smaller than every value in `s₂`, then `Statistics.ksTwoSampleStat s₁ x s₂ y = 1`. -/
theorem ksTwoSampleStat_eq_one_of_lt {s₁ : Finset ι₁} {s₂ : Finset ι₂}
    (hs₁ : s₁.Nonempty) {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hlt : ∀ i ∈ s₁, ∀ j ∈ s₂, x i < y j) :
    ksTwoSampleStat s₁ x s₂ y = 1 := by
  refine le_antisymm (ksTwoSampleStat_le_one s₁ x s₂ y) ?_
  set t₀ := (s₁.image x).max' (hs₁.image x)
  have ht₀mem : t₀ ∈ s₁.image x := Finset.max'_mem _ (hs₁.image x)
  obtain ⟨i₀, hi₀, hi₀eq⟩ := Finset.mem_image.mp ht₀mem
  have hx_le : ∀ i ∈ s₁, x i ≤ t₀ := fun i hi ↦
    Finset.le_max' _ (x i) (Finset.mem_image_of_mem x hi)
  have ht₀_lt : ∀ j ∈ s₂, t₀ < y j := fun j hj ↦ hi₀eq ▸ hlt i₀ hi₀ j hj
  have h1 : empiricalCdf s₁ x t₀ = 1 := empiricalCdf_eq_one_of_le hs₁ hx_le
  have h2 : empiricalCdf s₂ y t₀ = 0 := empiricalCdf_eq_zero_of_lt ht₀_lt
  calc
    (1 : ℝ) = |empiricalCdf s₁ x t₀ - empiricalCdf s₂ y t₀| := by rw [h1, h2]; norm_num
    _ ≤ ksTwoSampleStat s₁ x s₂ y := abs_empiricalCdf_sub_le_ksTwoSampleStat s₁ x s₂ y t₀

end TwoSampleStat

/-! ### Kolmogorov Survival Distribution and Two-Sample $p$-Value -/

section SurvivalSeries

/-- The `k`-th alternating term $(-1)^k \exp(-2(k+1)^2 z^2)$ of the Kolmogorov survival
series for `0 < z`. -/
noncomputable def kolmogorovSurvivalTerm (z : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * Real.exp (-2 * ((k + 1 : ℕ) : ℝ) ^ 2 * z ^ 2)

/-- Definitional unfolding of `Statistics.kolmogorovSurvivalTerm`. -/
lemma kolmogorovSurvivalTerm_def (z : ℝ) (k : ℕ) :
    kolmogorovSurvivalTerm z k =
      (-1 : ℝ) ^ k * Real.exp (-2 * ((k + 1 : ℕ) : ℝ) ^ 2 * z ^ 2) := rfl

/-- The Kolmogorov survival function $Q(z) = 1 - K_{\mathrm{CDF}}(z)$, equal to $1$ for
$z \le 0$ and $2 \sum_{k=0}^{\infty} (-1)^k \exp(-2(k+1)^2 z^2)$ for $z > 0$, governing the
asymptotic null distribution of the Kolmogorov–Smirnov statistic. -/
noncomputable def kolmogorovSurvival (z : ℝ) : ℝ :=
  1 - ProbabilityTheory.kolmogorovSmirnovCdf z

/-- Definitional unfolding of `Statistics.kolmogorovSurvival`. -/
lemma kolmogorovSurvival_def (z : ℝ) :
    kolmogorovSurvival z = 1 - ProbabilityTheory.kolmogorovSmirnovCdf z := rfl

/-- For `z ≤ 0`, `Statistics.kolmogorovSurvival z = 1`. -/
@[simp, grind =]
theorem kolmogorovSurvival_of_nonpos {z : ℝ} (hz : z ≤ 0) : kolmogorovSurvival z = 1 := by
  rw [kolmogorovSurvival_def, ProbabilityTheory.kolmogorovSmirnovCdf_of_nonpos hz, sub_zero]

/-- At `z = 0`, `Statistics.kolmogorovSurvival 0 = 1`. -/
theorem kolmogorovSurvival_zero : kolmogorovSurvival 0 = 1 :=
  kolmogorovSurvival_of_nonpos le_rfl

private lemma abs_kolmogorovSurvivalTerm (z : ℝ) (k : ℕ) :
    |kolmogorovSurvivalTerm z k| = Real.exp (-2 * ((k + 1 : ℕ) : ℝ) ^ 2 * z ^ 2) := by
  rw [kolmogorovSurvivalTerm_def, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (Real.exp_pos _)]

private lemma abs_kolmogorovSurvivalTerm_le_pow (z : ℝ) (k : ℕ) :
    |kolmogorovSurvivalTerm z k| ≤ (Real.exp (-2 * z ^ 2)) ^ (k + 1) := by
  rw [abs_kolmogorovSurvivalTerm, ← Real.exp_nat_mul, Real.exp_le_exp]
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hsq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  nlinarith

/-- Absolute summability of `Statistics.kolmogorovSurvivalTerm z` for every `0 < z`. -/
theorem summable_abs_kolmogorovSurvivalTerm {z : ℝ} (hz : 0 < z) :
    Summable fun k : ℕ ↦ |kolmogorovSurvivalTerm z k| := by
  have hr0 : 0 ≤ Real.exp (-2 * z ^ 2) := Real.exp_nonneg _
  have hr1 : Real.exp (-2 * z ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hgeom : Summable fun k : ℕ ↦ (Real.exp (-2 * z ^ 2)) ^ (k + 1) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (abs_kolmogorovSurvivalTerm_le_pow z) hgeom

/-- Summability of `Statistics.kolmogorovSurvivalTerm z` for every `0 < z`. -/
theorem summable_kolmogorovSurvivalTerm {z : ℝ} (hz : 0 < z) :
    Summable (kolmogorovSurvivalTerm z) :=
  (summable_abs_kolmogorovSurvivalTerm hz).of_abs

/-- Alternating-series representation: for `0 < z`,
`Statistics.kolmogorovSurvival z = 2 * ∑' k : ℕ, kolmogorovSurvivalTerm z k`. -/
theorem kolmogorovSurvival_of_pos {z : ℝ} (hz : 0 < z) :
    kolmogorovSurvival z = 2 * ∑' k : ℕ, kolmogorovSurvivalTerm z k := by
  rw [kolmogorovSurvival_def, ProbabilityTheory.kolmogorovSmirnovCdf_eq_one_add_two_tsum hz]
  have hneg : (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * z ^ 2)) =
      fun k : ℕ ↦ -kolmogorovSurvivalTerm z k := by
    ext k
    rw [kolmogorovSurvivalTerm_def, pow_succ]
    push_cast
    ring
  rw [hneg, tsum_neg]
  ring

/-- Nonnegativity of `Statistics.kolmogorovSurvival z` for every `z : ℝ`. -/
theorem kolmogorovSurvival_nonneg (z : ℝ) : 0 ≤ kolmogorovSurvival z := by
  rw [kolmogorovSurvival_def]
  linarith [ProbabilityTheory.kolmogorovSmirnovCdf_le_one z]

/-- Unit upper bound `Statistics.kolmogorovSurvival z ≤ 1` for every `z : ℝ`. -/
theorem kolmogorovSurvival_le_one (z : ℝ) : kolmogorovSurvival z ≤ 1 := by
  rw [kolmogorovSurvival_def]
  linarith [ProbabilityTheory.kolmogorovSmirnovCdf_nonneg z]

/-- Strict positivity of `Statistics.kolmogorovSurvival z` for every `z : ℝ`. -/
theorem kolmogorovSurvival_pos (z : ℝ) : 0 < kolmogorovSurvival z := by
  rcases le_or_gt z 0 with hz | hz
  · rw [kolmogorovSurvival_of_nonpos hz]; norm_num
  · rw [kolmogorovSurvival_def]
    linarith [ProbabilityTheory.kolmogorovSmirnovCdf_lt_one_of_pos hz]

/-- Strict leading-term Gaussian tail upper bound
`kolmogorovSurvival z < 2 * Real.exp (-2 * z ^ 2)` for `0 < z`. -/
theorem kolmogorovSurvival_lt_two_mul_exp {z : ℝ} (hz : 0 < z) :
    kolmogorovSurvival z < 2 * Real.exp (-2 * z ^ 2) := by
  rw [kolmogorovSurvival_def]
  linarith [ProbabilityTheory.kolmogorovSmirnovCdf_gt_one_sub_two_exp hz]

/-- Leading-term Gaussian tail upper bound `kolmogorovSurvival z ≤ 2 * Real.exp (-2 * z ^ 2)`
for `0 ≤ z`. -/
theorem kolmogorovSurvival_le_two_mul_exp {z : ℝ} (hz : 0 ≤ z) :
    kolmogorovSurvival z ≤ 2 * Real.exp (-2 * z ^ 2) := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · simp
  · exact (kolmogorovSurvival_lt_two_mul_exp hz_pos).le

/-- Global continuity of `Statistics.kolmogorovSurvival` on `ℝ`. -/
theorem continuous_kolmogorovSurvival : Continuous kolmogorovSurvival :=
  continuous_const.sub ProbabilityTheory.continuous_kolmogorovSmirnovCdf

/-- Antitonicity of `Statistics.kolmogorovSurvival` on `ℝ`. -/
theorem antitone_kolmogorovSurvival : Antitone kolmogorovSurvival := fun _ _ hxy ↦
  sub_le_sub_left (ProbabilityTheory.monotone_kolmogorovSmirnovCdf hxy) 1

/-- Asymptotic tail vanishing: `kolmogorovSurvival z → 0` as `z → +∞`. -/
theorem tendsto_kolmogorovSurvival_atTop :
    Tendsto kolmogorovSurvival atTop (𝓝 0) := by
  change Tendsto (fun z ↦ 1 - ProbabilityTheory.kolmogorovSmirnovCdf z) atTop (𝓝 0)
  simpa using
    (tendsto_const_nhds (x := (1 : ℝ))).sub ProbabilityTheory.tendsto_kolmogorovSmirnovCdf_atTop

/-- Asymptotic two-sample Kolmogorov–Smirnov $p$-value
$Q\bigl(\sqrt{\frac{n_1 n_2}{n_1 + n_2}} D\bigr)$ for sample sizes `n₁`, `n₂` and observed
Kolmogorov–Smirnov statistic `D`. -/
noncomputable def ksTwoSamplePValue (n₁ n₂ : ℕ) (D : ℝ) : ℝ :=
  kolmogorovSurvival (Real.sqrt ((n₁ * n₂ : ℝ) / (n₁ + n₂)) * D)

/-- Definitional unfolding of `Statistics.ksTwoSamplePValue`. -/
lemma ksTwoSamplePValue_def (n₁ n₂ : ℕ) (D : ℝ) :
    ksTwoSamplePValue n₁ n₂ D =
      kolmogorovSurvival (Real.sqrt ((n₁ * n₂ : ℝ) / (n₁ + n₂)) * D) := rfl

/-- When `D ≤ 0`, `Statistics.ksTwoSamplePValue n₁ n₂ D = 1`. -/
theorem ksTwoSamplePValue_eq_one_of_nonpos (n₁ n₂ : ℕ) {D : ℝ} (hD : D ≤ 0) :
    ksTwoSamplePValue n₁ n₂ D = 1 := by
  rw [ksTwoSamplePValue_def]
  exact kolmogorovSurvival_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hD)

/-- At `D = 0`, `Statistics.ksTwoSamplePValue n₁ n₂ 0 = 1`. -/
@[simp, grind =]
theorem ksTwoSamplePValue_zero (n₁ n₂ : ℕ) : ksTwoSamplePValue n₁ n₂ 0 = 1 :=
  ksTwoSamplePValue_eq_one_of_nonpos n₁ n₂ le_rfl

/-- Nonnegativity of `Statistics.ksTwoSamplePValue`. -/
theorem ksTwoSamplePValue_nonneg (n₁ n₂ : ℕ) (D : ℝ) : 0 ≤ ksTwoSamplePValue n₁ n₂ D :=
  kolmogorovSurvival_nonneg _

/-- Unit upper bound `Statistics.ksTwoSamplePValue n₁ n₂ D ≤ 1`. -/
theorem ksTwoSamplePValue_le_one (n₁ n₂ : ℕ) (D : ℝ) : ksTwoSamplePValue n₁ n₂ D ≤ 1 :=
  kolmogorovSurvival_le_one _

/-- Leading-term Gaussian tail upper bound
`ksTwoSamplePValue n₁ n₂ D ≤ 2 * Real.exp (-2 * ((n₁ * n₂ : ℝ) / (n₁ + n₂)) * D ^ 2)`
for all `0 ≤ D`. -/
theorem ksTwoSamplePValue_le_two_mul_exp (n₁ n₂ : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ksTwoSamplePValue n₁ n₂ D ≤
      2 * Real.exp (-2 * ((n₁ * n₂ : ℝ) / (n₁ + n₂)) * D ^ 2) := by
  rw [ksTwoSamplePValue_def]
  set z : ℝ := Real.sqrt ((n₁ * n₂ : ℝ) / (n₁ + n₂)) * D
  have hz : 0 ≤ z := mul_nonneg (Real.sqrt_nonneg _) hD
  have hle := kolmogorovSurvival_le_two_mul_exp hz
  have hzsq : z ^ 2 = ((n₁ * n₂ : ℝ) / (n₁ + n₂)) * D ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hzsq] at hle
  simpa [mul_assoc] using hle

/-- Asymptotic two-sample Kolmogorov–Smirnov critical value
$\sqrt{-\frac{1}{2} \ln(\alpha / 2)} \sqrt{\frac{n_1 + n_2}{n_1 n_2}}$ at significance level
`α` and sample sizes `n₁`, `n₂`. -/
noncomputable def ksCriticalValue (α : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  Real.sqrt (-(1 / 2 : ℝ) * Real.log (α / 2)) * Real.sqrt ((n₁ + n₂ : ℝ) / (n₁ * n₂))

/-- Definitional unfolding of `Statistics.ksCriticalValue`. -/
lemma ksCriticalValue_def (α : ℝ) (n₁ n₂ : ℕ) :
    ksCriticalValue α n₁ n₂ =
      Real.sqrt (-(1 / 2 : ℝ) * Real.log (α / 2)) *
        Real.sqrt ((n₁ + n₂ : ℝ) / (n₁ * n₂)) := rfl

/-- Nonnegativity of `Statistics.ksCriticalValue`. -/
theorem ksCriticalValue_nonneg (α : ℝ) (n₁ n₂ : ℕ) : 0 ≤ ksCriticalValue α n₁ n₂ := by
  rw [ksCriticalValue_def]
  positivity

/-- Strict positivity of `Statistics.ksCriticalValue α n₁ n₂` for `0 < α < 2` and
positive sample sizes `0 < n₁, n₂`. -/
theorem ksCriticalValue_pos {α : ℝ} {n₁ n₂ : ℕ}
    (hα0 : 0 < α) (hα2 : α < 2) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    0 < ksCriticalValue α n₁ n₂ := by
  rw [ksCriticalValue_def]
  have hlog : Real.log (α / 2) < 0 := Real.log_neg (by positivity) (by linarith)
  have harg1 : 0 < -(1 / 2 : ℝ) * Real.log (α / 2) := by nlinarith
  have hn1r : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn2r : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  positivity

/-- Exact exponential inversion identity: substituting `ksCriticalValue α n₁ n₂` into the
leading-term Kolmogorov survival approximation recovers `α` whenever `0 < α ≤ 2` and
`0 < n₁, n₂`. -/
theorem two_mul_exp_neg_two_mul_ksCriticalValue_sq {α : ℝ} {n₁ n₂ : ℕ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    2 * Real.exp (-2 * (Real.sqrt ((n₁ * n₂ : ℝ) / (n₁ + n₂)) *
      ksCriticalValue α n₁ n₂) ^ 2) = α := by
  have hlog : Real.log (α / 2) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
  have harg1 : 0 ≤ -(1 / 2 : ℝ) * Real.log (α / 2) := by nlinarith
  have hn1r : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn2r : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have harg2 : 0 ≤ (n₁ * n₂ : ℝ) / (n₁ + n₂) := by positivity
  have harg3 : 0 ≤ (n₁ + n₂ : ℝ) / (n₁ * n₂) := by positivity
  have hsq : (Real.sqrt ((n₁ * n₂ : ℝ) / (n₁ + n₂)) * ksCriticalValue α n₁ n₂) ^ 2 =
      -(1 / 2 : ℝ) * Real.log (α / 2) := by
    rw [ksCriticalValue_def]
    calc
      (Real.sqrt ((n₁ * n₂ : ℝ) / (n₁ + n₂)) *
          (Real.sqrt (-(1 / 2 : ℝ) * Real.log (α / 2)) *
            Real.sqrt ((n₁ + n₂ : ℝ) / (n₁ * n₂)))) ^ 2
          = (Real.sqrt ((n₁ * n₂ : ℝ) / (n₁ + n₂))) ^ 2 *
              (Real.sqrt ((n₁ + n₂ : ℝ) / (n₁ * n₂))) ^ 2 *
              (Real.sqrt (-(1 / 2 : ℝ) * Real.log (α / 2))) ^ 2 := by ring
      _ = ((n₁ * n₂ : ℝ) / (n₁ + n₂)) * ((n₁ + n₂ : ℝ) / (n₁ * n₂)) *
            (-(1 / 2 : ℝ) * Real.log (α / 2)) := by
          rw [Real.sq_sqrt harg2, Real.sq_sqrt harg3, Real.sq_sqrt harg1]
      _ = -(1 / 2 : ℝ) * Real.log (α / 2) := by
          have hne1 : (n₁ : ℝ) ≠ 0 := hn1r.ne'
          have hne2 : (n₂ : ℝ) ≠ 0 := hn2r.ne'
          have hne12 : (n₁ : ℝ) + n₂ ≠ 0 := by positivity
          field_simp
  rw [hsq, show -2 * (-(1 / 2 : ℝ) * Real.log (α / 2)) = Real.log (α / 2) by ring,
    Real.exp_log (by positivity)]
  ring

/-- Asymptotic level calibration: for `0 < α < 2` and positive sample sizes `n₁, n₂`,
evaluating `Statistics.ksTwoSamplePValue` at `Statistics.ksCriticalValue α n₁ n₂` is bounded
above by `α`. -/
theorem ksTwoSamplePValue_ksCriticalValue_le {α : ℝ} {n₁ n₂ : ℕ}
    (hα0 : 0 < α) (hα2 : α < 2) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    ksTwoSamplePValue n₁ n₂ (ksCriticalValue α n₁ n₂) ≤ α := by
  have hz : 0 ≤ Real.sqrt ((n₁ * n₂ : ℝ) / (n₁ + n₂)) * ksCriticalValue α n₁ n₂ :=
    mul_nonneg (Real.sqrt_nonneg _) (ksCriticalValue_nonneg α n₁ n₂)
  rw [ksTwoSamplePValue_def]
  exact (kolmogorovSurvival_le_two_mul_exp hz).trans_eq
    (two_mul_exp_neg_two_mul_ksCriticalValue_sq hα0 hα2.le hn₁ hn₂)

end SurvivalSeries

/-! ### Concrete Witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

private lemma empiricalCdf_fin2 (a b t : ℝ) :
    empiricalCdf Finset.univ (![a, b] : Fin 2 → ℝ) t =
      ((if a ≤ t then (1 : ℝ) else 0) + (if b ≤ t then 1 else 0)) / 2 := by
  have hcard : (Finset.univ (α := Fin 2)).card = 2 := Finset.card_fin 2
  rw [empiricalCdf_eq_sum_ite, hcard, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  rfl

private lemma empiricalCdf_fin3 (a b c t : ℝ) :
    empiricalCdf Finset.univ (![a, b, c] : Fin 3 → ℝ) t =
      ((if a ≤ t then (1 : ℝ) else 0) + (if b ≤ t then 1 else 0) +
        (if c ≤ t then 1 else 0)) / 3 := by
  have hcard : (Finset.univ (α := Fin 3)).card = 3 := Finset.card_fin 3
  rw [empiricalCdf_eq_sum_ite, hcard, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  rfl

/-- Concrete two-sample Kolmogorov–Smirnov witnesses on `Fin 2` attaining exact values `1`
(separated samples), `1 / 2` (interleaved samples), and `0` (reordered identical samples). -/
theorem ksTwoSampleStat_fin2_witnesses :
    ksTwoSampleStat Finset.univ (![0, 1] : Fin 2 → ℝ) Finset.univ (![2, 3] : Fin 2 → ℝ) = 1 ∧
    ksTwoSampleStat Finset.univ (![0, 2] : Fin 2 → ℝ) Finset.univ (![1, 3] : Fin 2 → ℝ) =
      1 / 2 ∧
    ksTwoSampleStat Finset.univ (![0, 1] : Fin 2 → ℝ) Finset.univ (![1, 0] : Fin 2 → ℝ) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · refine le_antisymm (ksTwoSampleStat_le_one _ _ _ _) ?_
    have h0 := abs_empiricalCdf_sub_le_ksTwoSampleStat
      Finset.univ (![0, 1] : Fin 2 → ℝ) Finset.univ (![2, 3] : Fin 2 → ℝ) 1
    rw [empiricalCdf_fin2, empiricalCdf_fin2] at h0
    norm_num at h0
    exact h0
  · refine le_antisymm ?_ ?_
    · obtain ⟨t, ht, heq⟩ := exists_mem_image_union_ksTwoSampleStat_eq
        (![0, 2] : Fin 2 → ℝ) (![1, 3] : Fin 2 → ℝ) (Or.inl Finset.univ_nonempty)
      rw [heq]
      rcases Finset.mem_union.mp ht with htx | hty
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp htx
        fin_cases i <;> rw [empiricalCdf_fin2, empiricalCdf_fin2] <;> norm_num
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hty
        fin_cases j <;> rw [empiricalCdf_fin2, empiricalCdf_fin2] <;> norm_num
    · have h0 := abs_empiricalCdf_sub_le_ksTwoSampleStat
        Finset.univ (![0, 2] : Fin 2 → ℝ) Finset.univ (![1, 3] : Fin 2 → ℝ) 0
      rw [empiricalCdf_fin2, empiricalCdf_fin2] at h0
      norm_num at h0
      exact h0
  · rw [ksTwoSampleStat_eq_zero_iff]
    intro t
    rw [empiricalCdf_fin2, empiricalCdf_fin2]
    ring

/-- Concrete two-sample Kolmogorov–Smirnov witnesses on `Fin 3` (and `Fin 2 × Fin 3`) attaining
exact values `1`, `1 / 2`, `1 / 3`, and `0`. -/
theorem ksTwoSampleStat_fin3_witnesses :
    ksTwoSampleStat Finset.univ (![0, 1, 2] : Fin 3 → ℝ)
      Finset.univ (![3, 4, 5] : Fin 3 → ℝ) = 1 ∧
    ksTwoSampleStat Finset.univ (![0, 3] : Fin 2 → ℝ)
      Finset.univ (![1, 2, 4] : Fin 3 → ℝ) = 1 / 2 ∧
    ksTwoSampleStat Finset.univ (![0, 2, 4] : Fin 3 → ℝ)
      Finset.univ (![1, 3, 5] : Fin 3 → ℝ) = 1 / 3 ∧
    ksTwoSampleStat Finset.univ (![0, 1, 2] : Fin 3 → ℝ)
      Finset.univ (![2, 1, 0] : Fin 3 → ℝ) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_antisymm (ksTwoSampleStat_le_one _ _ _ _) ?_
    have h0 := abs_empiricalCdf_sub_le_ksTwoSampleStat
      Finset.univ (![0, 1, 2] : Fin 3 → ℝ) Finset.univ (![3, 4, 5] : Fin 3 → ℝ) 2
    rw [empiricalCdf_fin3, empiricalCdf_fin3] at h0
    norm_num at h0
    exact h0
  · refine le_antisymm ?_ ?_
    · obtain ⟨t, ht, heq⟩ := exists_mem_image_union_ksTwoSampleStat_eq
        (![0, 3] : Fin 2 → ℝ) (![1, 2, 4] : Fin 3 → ℝ) (Or.inl Finset.univ_nonempty)
      rw [heq]
      rcases Finset.mem_union.mp ht with htx | hty
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp htx
        fin_cases i <;> rw [empiricalCdf_fin2, empiricalCdf_fin3] <;> norm_num
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hty
        fin_cases j <;> rw [empiricalCdf_fin2, empiricalCdf_fin3] <;> norm_num
    · have h0 := abs_empiricalCdf_sub_le_ksTwoSampleStat
        Finset.univ (![0, 3] : Fin 2 → ℝ) Finset.univ (![1, 2, 4] : Fin 3 → ℝ) 0
      rw [empiricalCdf_fin2, empiricalCdf_fin3] at h0
      norm_num at h0
      exact h0
  · refine le_antisymm ?_ ?_
    · obtain ⟨t, ht, heq⟩ := exists_mem_image_union_ksTwoSampleStat_eq
        (![0, 2, 4] : Fin 3 → ℝ) (![1, 3, 5] : Fin 3 → ℝ) (Or.inl Finset.univ_nonempty)
      rw [heq]
      rcases Finset.mem_union.mp ht with htx | hty
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp htx
        fin_cases i <;> rw [empiricalCdf_fin3, empiricalCdf_fin3] <;> norm_num
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hty
        fin_cases j <;> rw [empiricalCdf_fin3, empiricalCdf_fin3] <;> norm_num
    · have h0 := abs_empiricalCdf_sub_le_ksTwoSampleStat
        Finset.univ (![0, 2, 4] : Fin 3 → ℝ) Finset.univ (![1, 3, 5] : Fin 3 → ℝ) 0
      rw [empiricalCdf_fin3, empiricalCdf_fin3] at h0
      norm_num at h0
      exact h0
  · rw [ksTwoSampleStat_eq_zero_iff]
    intro t
    rw [empiricalCdf_fin3, empiricalCdf_fin3]
    ring

/-- Concrete critical-value and asymptotic $p$-value witness for sample sizes `(2, 3)` at
significance level `α = 2 * Real.exp (-2)`. -/
theorem ksCriticalValue_fin2_fin3_witness :
    let α : ℝ := 2 * Real.exp (-2)
    ksCriticalValue α 2 3 = Real.sqrt (5 / 6) ∧
      ksTwoSamplePValue 2 3 (Real.sqrt (5 / 6)) ≤ α := by
  intro α
  have hcrit : ksCriticalValue α 2 3 = Real.sqrt (5 / 6) := by
    rw [ksCriticalValue_def, show α / 2 = Real.exp (-2) by simp [α], Real.log_exp]
    norm_num
  refine ⟨hcrit, ?_⟩
  rw [← hcrit]
  have hα0 : 0 < α := by positivity
  have hα2 : α < 2 := by
    have hexp : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact ksTwoSamplePValue_ksCriticalValue_le hα0 hα2 (by norm_num) (by norm_num)

end Witnesses

end Statistics
