module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Stratified Resampling and Discrete Weight Relative-Entropy Diagnostics

Reusable foundations for discrete importance-weight diagnostics via relative entropy against uniform
weights (`PaperLib.ProbabilityTheory.weightRelEntropy`) and one-dimensional stratified resampling
on `Fin J` (`PaperLib.ProbabilityTheory.stratifiedPoint`,
`PaperLib.ProbabilityTheory.cumWeightLower`, `PaperLib.ProbabilityTheory.cumWeightUpper`,
`PaperLib.ProbabilityTheory.stratifiedCount`, `PaperLib.ProbabilityTheory.stratifiedCountClosed`,
and `PaperLib.ProbabilityTheory.stratifiedJitterMeasure`),
following Douc–Cappé (2005) and Hol–Schön–Gustafsson (2006).

## Main declarations

All declarations live in `namespace PaperLib.ProbabilityTheory`:

- `weightRelEntropy`: discrete Kullback–Leibler divergence of a weight vector on
  a finite type against the uniform distribution, with `0 * log 0 = 0`.
- `ofReal_weightRelEntropy_eq_klDiv`: exact identification of
  `ENNReal.ofReal (weightRelEntropy w)` with `InformationTheory.klDiv` between atomic Dirac
  measures.
- `weightRelEntropy_nonneg`, `weightRelEntropy_eq_zero_iff`,
  `weightRelEntropy_le_log_card`, `weightRelEntropy_single_one`,
  `weightRelEntropy_eq_log_card_iff`: sharp relative-entropy sandwich bounds and
  endpoint rigidity characterizations for `ProbabilityTheory.IsProbDist`.
- `stratifiedPoint`, `cumWeightLower`, `cumWeightUpper`: stratified grid points
  `((k : ℝ) + u k) / J` and half-open cumulative weight intervals partitioning `[0, 1)`.
- `stratifiedCount`, `stratifiedCountClosed`, `sum_stratifiedCount`,
  `stratifiedCount_uniform`, `abs_stratifiedCount_sub_mul_lt_two`: offspring multiplicity counts,
  deterministic particle conservation, exact preservation of uniform weights, integer trapping
  bounds, and `< 2` discrepancy.
- `stratifiedJitterMeasure`, `stratifiedCountClosed_ae_eq_stratifiedCount`,
  `integral_stratifiedCount`, `integral_stratified_empirical_mean`: product uniform jitter law on
  `[0, 1)^J`, almost-everywhere agreement of half-open and closed interval counts, and exact
  unbiasedness of offspring counts and resampled empirical expectations.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory Set ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Discrete weight relative entropy against uniform weights -/

section WeightRelEntropy

variable {ι : Type*}

/-- Discrete Kullback–Leibler divergence of a finite weight vector $w : \iota \to \mathbb{R}$
relative to uniform weights $1 / |\iota|$, defined by $\sum_j w_j \log(|\iota| w_j)$ with the
convention $0 \log 0 = 0$. -/
noncomputable def weightRelEntropy [Fintype ι] (w : ι → ℝ) : ℝ :=
  ∑ j : ι, w j * Real.log (Fintype.card ι * w j)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.weightRelEntropy`. -/
lemma weightRelEntropy_def [Fintype ι] :
    (weightRelEntropy (ι := ι)) = fun w ↦ ∑ j : ι, w j * Real.log (Fintype.card ι * w j) :=
  by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.weightRelEntropy`. -/
@[simp, grind =]
lemma weightRelEntropy_apply [Fintype ι] (w : ι → ℝ) :
    weightRelEntropy w = ∑ j : ι, w j * Real.log (Fintype.card ι * w j) :=
  by rfl

/-- `PaperLib.ProbabilityTheory.weightRelEntropy` is invariant under precomposition by an
equivalence of finite index types. -/
theorem weightRelEntropy_comp_equiv {ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (w : ι → ℝ) :
    weightRelEntropy (w ∘ e) = weightRelEntropy w := by
  simp only [weightRelEntropy_apply, Function.comp_apply, Fintype.card_congr e]
  exact e.sum_comp fun j ↦ w j * Real.log (Fintype.card ι * w j)

/-- The uniform weight vector $j \mapsto 1 / |\iota|$ has relative entropy $0$ on any finite type
$\iota$. -/
theorem weightRelEntropy_uniform [Fintype ι] :
    weightRelEntropy (fun _ : ι ↦ (1 : ℝ) / Fintype.card ι) = 0 := by
  rw [weightRelEntropy_apply]
  cases isEmpty_or_nonempty ι with
  | inl h =>
    simp
  | inr h =>
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hcard]

/-- On any finite type $\iota$, a Dirac point mass `Pi.single j₀ 1` attains relative entropy
$\log |\iota|$. -/
theorem weightRelEntropy_single_one [Fintype ι] [DecidableEq ι] (j₀ : ι) :
    weightRelEntropy (Pi.single j₀ (1 : ℝ)) = Real.log (Fintype.card ι) := by
  rw [weightRelEntropy_apply, Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hj
    exact absurd (Finset.mem_univ j₀) hj

/-- Decomposition of `PaperLib.ProbabilityTheory.weightRelEntropy w` for a finite probability
distribution $w$ as $\log |\iota| - \sum_j (-w_j \log w_j)$. -/
theorem weightRelEntropy_eq_log_card_sub_negMulLog [Fintype ι] {w : ι → ℝ} (hw : IsProbDist w) :
    weightRelEntropy w = Real.log (Fintype.card ι) - ∑ j : ι, Real.negMulLog (w j) := by
  have : Nonempty ι := hw.nonempty
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [weightRelEntropy_apply]
  have hterm : ∀ j : ι, w j * Real.log (Fintype.card ι * w j) =
      w j * Real.log (Fintype.card ι) - Real.negMulLog (w j) := fun j ↦ by
    rcases (hw.nonneg j).eq_or_lt with hj0 | hjpos
    · simp [← hj0, Real.negMulLog]
    · rw [Real.log_mul hcard.ne' hjpos.ne', Real.negMulLog]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.sum_eq_one, one_mul]

private lemma sum_smul_dirac_apply_singleton [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (c : ι → ℝ≥0∞) (x : ι) :
    (∑ j : ι, c j • Measure.dirac j) {x} = c x := by
  classical
  rw [← Measure.sum_fintype, Measure.sum_apply _ (measurableSet_singleton x), tsum_fintype]
  have hterm : ∀ j : ι, (c j • Measure.dirac j) {x} = if j = x then c j else 0 := fun j ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton x)]
    by_cases hj : j = x
    · subst hj; simp
    · simp [hj]
  simp_rw [hterm]
  simp

private lemma isFiniteMeasure_sum_dirac [Fintype ι] [MeasurableSpace ι] (c : ι → ℝ≥0∞)
    (hc : ∀ j, c j ≠ ∞) :
    IsFiniteMeasure (∑ j : ι, c j • Measure.dirac j) := by
  refine ⟨?_⟩
  rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.sum_lt_top.mpr fun j _ ↦ lt_top_iff_ne_top.mpr (hc j)

private lemma dirac_sum_ac_and_integral_llr [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {w : ι → ℝ} (hw : IsProbDist w) :
    let μ : Measure ι := ∑ j : ι, ENNReal.ofReal (w j) • Measure.dirac j
    let ν : Measure ι := ∑ j : ι, ENNReal.ofReal (1 / (Fintype.card ι : ℝ)) • Measure.dirac j
    IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧ μ ≪ ν ∧
      Integrable (MeasureTheory.llr μ ν) μ ∧
      ∫ x, MeasureTheory.llr μ ν x ∂μ + ν.real Set.univ - μ.real Set.univ =
        weightRelEntropy w := by
  intro μ ν
  have : Nonempty ι := hw.nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_sum_dirac _ fun _ ↦ ENNReal.ofReal_ne_top
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_sum_dirac _ fun _ ↦ ENNReal.ofReal_ne_top
  have hν_pos : ∀ x : ι, ν {x} ≠ 0 := fun x ↦ by
    rw [sum_smul_dirac_apply_singleton]
    exact (ENNReal.ofReal_pos.mpr (div_pos one_pos hcard_pos)).ne'
  have hac : μ ≪ ν := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hν_pos
  have hint : Integrable (MeasureTheory.llr μ ν) μ := Integrable.of_finite
  refine ⟨hμ_fin, hν_fin, hac, hint, ?_⟩
  have hμ_univ : μ.real Set.univ = 1 := by
    rw [Measure.real]
    dsimp only [μ]
    rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw.nonneg j), hw.sum_eq_one,
      ENNReal.ofReal_one, ENNReal.toReal_one]
  have hν_univ : ν.real Set.univ = 1 := by
    rw [Measure.real]
    dsimp only [ν]
    rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg zero_le_one hcard_pos.le),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne',
      ENNReal.ofReal_one, ENNReal.toReal_one]
  rw [hμ_univ, hν_univ, add_sub_cancel_right]
  rw [integral_fintype hint]
  simp only [smul_eq_mul, weightRelEntropy_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hμj : μ.real {j} = w j := by
    rw [Measure.real, sum_smul_dirac_apply_singleton, ENNReal.toReal_ofReal (hw.nonneg j)]
  have hνj : ν.real {j} = 1 / (Fintype.card ι : ℝ) := by
    rw [Measure.real, sum_smul_dirac_apply_singleton,
      ENNReal.toReal_ofReal (div_nonneg zero_le_one hcard_pos.le)]
  rw [Measure.llr_eq_log_real_div_real_singleton μ ν j (hν_pos j) (measure_ne_top ν _),
    hμj, hνj, one_div, div_inv_eq_mul, mul_comm (w j) (Fintype.card ι : ℝ)]

/-- Bridge to `InformationTheory.klDiv`: for any finite probability distribution `w` on a
measurable singleton space `ι`, `ENNReal.ofReal (weightRelEntropy w)` equals the Kullback–Leibler
divergence between the atomic probability measure $\sum_j w_j \delta_j$ and the uniform atomic
measure $\sum_j |\iota|^{-1} \delta_j$. -/
theorem ofReal_weightRelEntropy_eq_klDiv [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {w : ι → ℝ} (hw : IsProbDist w) :
    ENNReal.ofReal (weightRelEntropy w) =
      InformationTheory.klDiv
        (∑ j : ι, ENNReal.ofReal (w j) • Measure.dirac j)
        (∑ j : ι, ENNReal.ofReal (1 / (Fintype.card ι : ℝ)) • Measure.dirac j) := by
  obtain ⟨_, _, hac, hint, hid⟩ := dirac_sum_ac_and_integral_llr hw
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hint, hid]

/-- **Gibbs' nonnegativity inequality**: for every finite probability distribution `w`,
`0 ≤ weightRelEntropy w`. -/
theorem weightRelEntropy_nonneg [Fintype ι] {w : ι → ℝ} (hw : IsProbDist w) :
    0 ≤ weightRelEntropy w := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  obtain ⟨hμ_fin, hν_fin, hac, hint, hid⟩ := dirac_sum_ac_and_integral_llr hw
  rw [← hid]
  exact InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac hint

/-- **Uniformity rigidity**: for a finite probability distribution `w`, `weightRelEntropy w = 0`
if and only if `w` is the uniform distribution $j \mapsto 1 / |\iota|$. -/
theorem weightRelEntropy_eq_zero_iff [Fintype ι] {w : ι → ℝ} (hw : IsProbDist w) :
    weightRelEntropy w = 0 ↔ ∀ j : ι, w j = 1 / (Fintype.card ι : ℝ) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  obtain ⟨hμ_fin, hν_fin, hac, hint, hid⟩ := dirac_sum_ac_and_integral_llr hw
  have hkl := InformationTheory.klDiv_of_ac_of_integrable hac hint
  rw [hid] at hkl
  have hnn : 0 ≤ weightRelEntropy w := weightRelEntropy_nonneg hw
  have hcard_pos : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := hw.nonempty
    exact Nat.cast_pos.mpr Fintype.card_pos
  calc
    weightRelEntropy w = 0
        ↔ ENNReal.ofReal (weightRelEntropy w) = 0 := by
          rw [ENNReal.ofReal_eq_zero]
          exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h hnn⟩
    _ ↔ InformationTheory.klDiv
          (∑ j : ι, ENNReal.ofReal (w j) • Measure.dirac j)
          (∑ j : ι, ENNReal.ofReal (1 / (Fintype.card ι : ℝ)) • Measure.dirac j) = 0 := by
          rw [hkl]
    _ ↔ (∑ j : ι, ENNReal.ofReal (w j) • Measure.dirac j) =
          (∑ j : ι, ENNReal.ofReal (1 / (Fintype.card ι : ℝ)) • Measure.dirac j) :=
          InformationTheory.klDiv_eq_zero_iff
    _ ↔ ∀ j : ι, w j = 1 / (Fintype.card ι : ℝ) := by
          refine ⟨fun heq j ↦ ?_, fun hunif ↦ ?_⟩
          · have hsing := congrArg (fun m : Measure ι ↦ m {j}) heq
            simp only [sum_smul_dirac_apply_singleton] at hsing
            have := congrArg ENNReal.toReal hsing
            rwa [ENNReal.toReal_ofReal (hw.nonneg j),
              ENNReal.toReal_ofReal (div_nonneg zero_le_one hcard_pos.le)] at this
          · simp_rw [hunif]

/-- **Maximum relative-entropy bound**: for every finite probability distribution `w`,
`weightRelEntropy w ≤ Real.log (Fintype.card ι)`. -/
theorem weightRelEntropy_le_log_card [Fintype ι] {w : ι → ℝ} (hw : IsProbDist w) :
    weightRelEntropy w ≤ Real.log (Fintype.card ι) := by
  rw [weightRelEntropy_eq_log_card_sub_negMulLog hw]
  have hsum_nn : 0 ≤ ∑ j : ι, Real.negMulLog (w j) :=
    Finset.sum_nonneg fun j _ ↦ Real.negMulLog_nonneg (hw.nonneg j) (hw.le_one j)
  linarith

/-- **Dirac vertex rigidity**: for a finite probability distribution `w`, `weightRelEntropy w`
attains the upper bound `Real.log (Fintype.card ι)` if and only if `w = Pi.single j₀ 1` for some
$j_0 \in \iota$. -/
theorem weightRelEntropy_eq_log_card_iff [Fintype ι] [DecidableEq ι] {w : ι → ℝ}
    (hw : IsProbDist w) :
    weightRelEntropy w = Real.log (Fintype.card ι) ↔ ∃ j₀ : ι, w = Pi.single j₀ 1 := by
  refine ⟨fun heq ↦ ?_, fun ⟨j₀, hj₀⟩ ↦ hj₀ ▸ weightRelEntropy_single_one j₀⟩
  rw [weightRelEntropy_eq_log_card_sub_negMulLog hw] at heq
  have hsum_zero : ∑ j : ι, Real.negMulLog (w j) = 0 := by linarith
  have hterm_zero : ∀ j : ι, Real.negMulLog (w j) = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Real.negMulLog_nonneg (hw.nonneg i) (hw.le_one i)).mp hsum_zero j (Finset.mem_univ j)
  obtain ⟨j₀, hj₀_pos⟩ := hw.exists_pos
  have hj₀_one : w j₀ = 1 := by
    have hlog := hterm_zero j₀
    rw [Real.negMulLog, neg_mul, neg_eq_zero, mul_eq_zero, Real.log_eq_zero] at hlog
    rcases hlog with h0 | (h0 | h1 | hn1)
    · exact absurd h0 hj₀_pos.ne'
    · exact absurd h0 hj₀_pos.ne'
    · exact h1
    · linarith
  refine ⟨j₀, funext fun j ↦ ?_⟩
  rcases eq_or_ne j j₀ with rfl | hne
  · simp [hj₀_one]
  · rw [Pi.single_eq_of_ne hne]
    have hle : w j₀ + w j ≤ 1 := by
      rw [← hw.sum_eq_one]
      exact Finset.add_le_sum (fun i _ ↦ hw.nonneg i) (Finset.mem_univ j₀) (Finset.mem_univ j)
        hne.symm
    linarith [hw.nonneg j]

end WeightRelEntropy

/-! ### 2. Stratified grid points and cumulative weight partitions -/

section StratifiedPartition

/-- The $k$-th stratified grid point $u_k = (k + \tilde{u}_k) / J \in [k/J, (k+1)/J)$ for
$0$-indexed $k \in \mathrm{Fin}\,J$ and jitter vector $\tilde{u} : \mathrm{Fin}\,J \to \mathbb{R}$.
-/
noncomputable def stratifiedPoint {J : ℕ} (u : Fin J → ℝ) (k : Fin J) : ℝ :=
  ((k.1 : ℝ) + u k) / J

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.stratifiedPoint`. -/
lemma stratifiedPoint_def {J : ℕ} (u : Fin J → ℝ) :
    stratifiedPoint u = fun k : Fin J ↦ ((k.1 : ℝ) + u k) / J :=
  by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.stratifiedPoint`. -/
@[simp, grind =]
lemma stratifiedPoint_apply {J : ℕ} (u : Fin J → ℝ) (k : Fin J) :
    stratifiedPoint u k = ((k.1 : ℝ) + u k) / J :=
  by rfl

/-- When $\tilde{u}_k \in [0, 1)$, the $k$-th stratified grid point lies in the $k$-th stratum
subinterval $[k / J, (k + 1) / J)$. -/
theorem stratifiedPoint_mem_Ico_subinterval {J : ℕ} {u : Fin J → ℝ} {k : Fin J}
    (hu : u k ∈ Set.Ico (0 : ℝ) 1) :
    stratifiedPoint u k ∈ Set.Ico ((k.1 : ℝ) / J) (((k.1 : ℝ) + 1) / J) := by
  have hJ : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.2)
  rw [stratifiedPoint_apply, Set.mem_Ico]
  refine ⟨div_le_div_of_nonneg_right (by linarith [hu.1]) hJ.le,
    div_lt_div_of_pos_right (by linarith [hu.2]) hJ⟩

/-- When $\tilde{u}_k \in [0, 1)$, the $k$-th stratified grid point lies in $[0, 1)$. -/
theorem stratifiedPoint_mem_Ico {J : ℕ} {u : Fin J → ℝ} {k : Fin J}
    (hu : u k ∈ Set.Ico (0 : ℝ) 1) :
    stratifiedPoint u k ∈ Set.Ico (0 : ℝ) 1 := by
  have hJ : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.2)
  have hsub := stratifiedPoint_mem_Ico_subinterval hu
  refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hJ.le) hsub.1, ?_⟩
  have hk1 : ((k.1 : ℝ) + 1) ≤ J := by exact_mod_cast k.2
  exact lt_of_lt_of_le hsub.2 ((div_le_one hJ).mpr hk1)

/-- When $\tilde{u}_k \in [0, 1)$ for all $k \in \mathrm{Fin}\,J$, the stratified grid points are
strictly increasing. -/
theorem strictMono_stratifiedPoint {J : ℕ} {u : Fin J → ℝ}
    (hu : ∀ k : Fin J, u k ∈ Set.Ico (0 : ℝ) 1) :
    StrictMono (stratifiedPoint u) := by
  intro k₁ k₂ hlt
  have hJ : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k₂.2)
  have h1 := (stratifiedPoint_mem_Ico_subinterval (hu k₁)).2
  have h2 := (stratifiedPoint_mem_Ico_subinterval (hu k₂)).1
  have hk : (k₁.1 : ℝ) + 1 ≤ k₂.1 := by exact_mod_cast Nat.succ_le_of_lt hlt
  exact lt_of_lt_of_le h1 (le_trans (div_le_div_of_nonneg_right hk hJ.le) h2)

/-- Lower cumulative weight endpoint $C_{\mathrm{lo}}(w, j) = \sum_{i < j} w_i$. -/
def cumWeightLower {J : ℕ} (w : Fin J → ℝ) (j : Fin J) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin J ↦ i < j), w i

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.cumWeightLower`. -/
lemma cumWeightLower_def {J : ℕ} (w : Fin J → ℝ) :
    cumWeightLower w = fun j : Fin J ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin J ↦ i < j), w i :=
  by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.cumWeightLower`. -/
@[simp, grind =]
lemma cumWeightLower_apply {J : ℕ} (w : Fin J → ℝ) (j : Fin J) :
    cumWeightLower w j = ∑ i ∈ Finset.univ.filter (fun i : Fin J ↦ i < j), w i :=
  by rfl

/-- Upper cumulative weight endpoint $C_{\mathrm{hi}}(w, j) = \sum_{i \le j} w_i$. -/
def cumWeightUpper {J : ℕ} (w : Fin J → ℝ) (j : Fin J) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin J ↦ i ≤ j), w i

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.cumWeightUpper`. -/
lemma cumWeightUpper_def {J : ℕ} (w : Fin J → ℝ) :
    cumWeightUpper w = fun j : Fin J ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin J ↦ i ≤ j), w i :=
  by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.cumWeightUpper`. -/
@[simp, grind =]
lemma cumWeightUpper_apply {J : ℕ} (w : Fin J → ℝ) (j : Fin J) :
    cumWeightUpper w j = ∑ i ∈ Finset.univ.filter (fun i : Fin J ↦ i ≤ j), w i :=
  by rfl

/-- At $j = 0$, the lower cumulative weight vanishes. -/
theorem cumWeightLower_zero {J : ℕ} [NeZero J] (w : Fin J → ℝ) :
    cumWeightLower w 0 = 0 := by
  have hfilt : Finset.univ.filter (fun i : Fin J ↦ i < 0) = ∅ := by
    ext i
    simp
  rw [cumWeightLower_apply, hfilt, Finset.sum_empty]

/-- Upper cumulative weight equals lower cumulative weight plus the $j$-th weight:
$C_{\mathrm{hi}}(w, j) = C_{\mathrm{lo}}(w, j) + w_j$. -/
theorem cumWeightUpper_eq_add {J : ℕ} (w : Fin J → ℝ) (j : Fin J) :
    cumWeightUpper w j = cumWeightLower w j + w j := by
  have hfilt : Finset.univ.filter (fun i : Fin J ↦ i ≤ j) =
      insert j (Finset.univ.filter (fun i : Fin J ↦ i < j)) := by
    ext i
    simp [le_iff_eq_or_lt]
  have hnot : j ∉ Finset.univ.filter (fun i : Fin J ↦ i < j) := by simp
  rw [cumWeightUpper_apply, hfilt, Finset.sum_insert hnot, cumWeightLower_apply, add_comm]

/-- Successor identity on `Fin (J + 1)`: $C_{\mathrm{lo}}(w, j.\mathrm{succ}) =
C_{\mathrm{hi}}(w, j.\mathrm{castSucc})$. -/
theorem cumWeightLower_succ {J : ℕ} (w : Fin (J + 1) → ℝ) (j : Fin J) :
    cumWeightLower w j.succ = cumWeightUpper w j.castSucc := by
  rw [cumWeightLower_apply, cumWeightUpper_apply]
  have hfilt : Finset.univ.filter (fun i : Fin (J + 1) ↦ i < j.succ) =
      Finset.univ.filter (fun i : Fin (J + 1) ↦ i ≤ j.castSucc) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def,
      Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
  rw [hfilt]

/-- At the last index `Fin.last J`, the upper cumulative weight of a probability distribution
equals $1$. -/
theorem cumWeightUpper_last {J : ℕ} {w : Fin (J + 1) → ℝ} (hw : IsProbDist w) :
    cumWeightUpper w (Fin.last J) = 1 := by
  have hfilt : Finset.univ.filter (fun i : Fin (J + 1) ↦ i ≤ Fin.last J) = Finset.univ := by
    ext i
    simp [Fin.le_last]
  rw [cumWeightUpper_apply, hfilt, hw.sum_eq_one]

/-- On `Fin J` with `[NeZero J]`, the upper cumulative weight at the maximum index `Fin.rev 0`
equals $1$. -/
theorem cumWeightUpper_rev_zero {J : ℕ} [NeZero J] {w : Fin J → ℝ} (hw : IsProbDist w) :
    cumWeightUpper w (Fin.rev 0) = 1 := by
  have hfilt : Finset.univ.filter (fun i : Fin J ↦ i ≤ Fin.rev 0) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def, Fin.val_rev,
      Fin.val_zero]
    exact Nat.le_pred_of_lt i.2
  rw [cumWeightUpper_apply, hfilt, hw.sum_eq_one]

/-- When all weights are nonnegative, lower cumulative weights are nonnegative. -/
theorem cumWeightLower_nonneg {J : ℕ} {w : Fin J → ℝ} (hw : ∀ i : Fin J, 0 ≤ w i) (j : Fin J) :
    0 ≤ cumWeightLower w j :=
  Finset.sum_nonneg fun i _ ↦ hw i

/-- For a probability distribution on `Fin J`, every upper cumulative weight is at most $1$. -/
theorem cumWeightUpper_le_one {J : ℕ} {w : Fin J → ℝ} (hw : IsProbDist w) (j : Fin J) :
    cumWeightUpper w j ≤ 1 := by
  rw [cumWeightUpper_apply, ← hw.sum_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ hw.nonneg i

/-- Monotonicity across strata: when all weights are nonnegative and $j_1 < j_2$,
$C_{\mathrm{hi}}(w, j_1) \le C_{\mathrm{lo}}(w, j_2)$. -/
theorem cumWeightUpper_le_cumWeightLower {J : ℕ} {w : Fin J → ℝ} (hw : ∀ i : Fin J, 0 ≤ w i)
    {j₁ j₂ : Fin J} (hj : j₁ < j₂) :
    cumWeightUpper w j₁ ≤ cumWeightLower w j₂ := by
  rw [cumWeightUpper_apply, cumWeightLower_apply]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun i _ _ ↦ hw i)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_of_le_of_lt hi hj

/-- For a probability distribution on `Fin J`, distinct strata have pairwise disjoint half-open
cumulative weight intervals $[C_{\mathrm{lo}}(w, j), C_{\mathrm{hi}}(w, j))$. -/
theorem disjoint_Ico_cumWeight {J : ℕ} {w : Fin J → ℝ} (hw : IsProbDist w) {j₁ j₂ : Fin J}
    (hj : j₁ ≠ j₂) :
    Disjoint
      (Set.Ico (cumWeightLower w j₁) (cumWeightUpper w j₁))
      (Set.Ico (cumWeightLower w j₂) (cumWeightUpper w j₂)) := by
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · rw [Set.Ico_disjoint_Ico]
    exact min_le_of_left_le (le_max_of_le_right (cumWeightUpper_le_cumWeightLower hw.nonneg hlt))
  · rw [Set.Ico_disjoint_Ico]
    exact min_le_of_right_le (le_max_of_le_left (cumWeightUpper_le_cumWeightLower hw.nonneg hgt))

/-- For a probability distribution on `Fin J`, every point $x \in [0, 1)$ belongs to a unique
half-open cumulative weight interval $[C_{\mathrm{lo}}(w, j), C_{\mathrm{hi}}(w, j))$. -/
theorem existsUnique_mem_Ico_cumWeight {J : ℕ} {w : Fin J → ℝ} (hw : IsProbDist w) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∃! j : Fin J, x ∈ Set.Ico (cumWeightLower w j) (cumWeightUpper w j) := by
  have : Nonempty (Fin J) := hw.nonempty
  have hJ : 0 < J := Fin.pos (Classical.arbitrary (Fin J))
  let S : Finset (Fin J) := Finset.univ.filter fun j : Fin J ↦ x < cumWeightUpper w j
  have hj_last : (⟨J - 1, Nat.sub_lt hJ one_pos⟩ : Fin J) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hlast : cumWeightUpper w ⟨J - 1, Nat.sub_lt hJ one_pos⟩ = 1 := by
      have hfilt : Finset.univ.filter (fun i : Fin J ↦ i ≤ ⟨J - 1, Nat.sub_lt hJ one_pos⟩) =
          Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
        exact Nat.le_pred_of_lt i.2
      rw [cumWeightUpper_apply, hfilt, hw.sum_eq_one]
    rw [hlast]
    exact hx.2
  let j₀ : Fin J := S.min' ⟨_, hj_last⟩
  have hj₀_mem : j₀ ∈ S := S.min'_mem _
  have hx_lt : x < cumWeightUpper w j₀ := (Finset.mem_filter.mp hj₀_mem).2
  have hx_ge : cumWeightLower w j₀ ≤ x := by
    by_cases hj₀_zero : j₀.1 = 0
    · have hj₀_eq : j₀ = ⟨0, hJ⟩ := Fin.ext hj₀_zero
      have hfilt : Finset.univ.filter (fun i : Fin J ↦ i < j₀) = ∅ := by
        ext i
        simp [hj₀_eq, Fin.lt_def]
      rw [cumWeightLower_apply, hfilt, Finset.sum_empty]
      exact hx.1
    · have hj₀_pos : 0 < j₀.1 := Nat.pos_of_ne_zero hj₀_zero
      let jPrev : Fin J := ⟨j₀.1 - 1, lt_trans (Nat.sub_lt hj₀_pos one_pos) j₀.2⟩
      have hjPrev_lt : jPrev < j₀ := by
        simp only [Fin.lt_def, jPrev]
        exact Nat.sub_lt hj₀_pos one_pos
      have hjPrev_notMem : jPrev ∉ S := fun hmem ↦
        not_lt_of_ge (S.min'_le jPrev hmem) hjPrev_lt
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjPrev_notMem
      have hfilt_eq : Finset.univ.filter (fun i : Fin J ↦ i < j₀) =
          Finset.univ.filter (fun i : Fin J ↦ i ≤ jPrev) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, jPrev]
        omega
      rw [cumWeightLower_apply, hfilt_eq, ← cumWeightUpper_apply]
      exact hjPrev_notMem
  refine ⟨j₀, ⟨hx_ge, hx_lt⟩, fun j hj ↦ ?_⟩
  by_contra hne
  exact (disjoint_Ico_cumWeight hw hne).notMem_of_mem_left hj ⟨hx_ge, hx_lt⟩

/-- For a probability distribution on `Fin J`, the half-open cumulative weight intervals
$[C_{\mathrm{lo}}(w, j), C_{\mathrm{hi}}(w, j))$ cover and partition $[0, 1)$. -/
theorem iUnion_Ico_cumWeight_eq_Ico_zero_one {J : ℕ} {w : Fin J → ℝ} (hw : IsProbDist w) :
    (⋃ j : Fin J, Set.Ico (cumWeightLower w j) (cumWeightUpper w j)) = Set.Ico (0 : ℝ) 1 := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
    exact ⟨le_trans (cumWeightLower_nonneg hw.nonneg j) hxj.1,
      lt_of_lt_of_le hxj.2 (cumWeightUpper_le_one hw j)⟩
  · obtain ⟨j, hj, _⟩ := existsUnique_mem_Ico_cumWeight hw hx
    exact Set.mem_iUnion.mpr ⟨j, hj⟩

end StratifiedPartition

/-! ### 3. Stratified offspring counts, conservation, and trapping bounds -/

section StratifiedCount

/-- Offspring multiplicity count $N_j(w, \tilde{u})$ for stratum $j \in \mathrm{Fin}\,J$, counting
stratified points $u_k$ falling in the half-open cumulative interval
$[C_{\mathrm{lo}}(w, j), C_{\mathrm{hi}}(w, j))$. -/
noncomputable def stratifiedCount {J : ℕ} (w u : Fin J → ℝ) (j : Fin J) : ℕ := by
  classical
  exact (Finset.univ.filter fun k : Fin J ↦
    stratifiedPoint u k ∈ Set.Ico (cumWeightLower w j) (cumWeightUpper w j)).card

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.stratifiedCount`. -/
lemma stratifiedCount_def {J : ℕ} (w u : Fin J → ℝ) :
    stratifiedCount w u = fun j : Fin J ↦ by
      classical
      exact (Finset.univ.filter fun k : Fin J ↦
        stratifiedPoint u k ∈ Set.Ico (cumWeightLower w j) (cumWeightUpper w j)).card :=
  by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.stratifiedCount`. -/
@[simp, grind =]
lemma stratifiedCount_apply {J : ℕ} (w u : Fin J → ℝ) (j : Fin J) :
    stratifiedCount w u j = by
      classical
      exact (Finset.univ.filter fun k : Fin J ↦
        stratifiedPoint u k ∈ Set.Ico (cumWeightLower w j) (cumWeightUpper w j)).card :=
  by rfl

/-- Closed-interval variant $N_j^{\mathrm{cl}}(w, \tilde{u})$ of the offspring count using
$[C_{\mathrm{lo}}(w, j), C_{\mathrm{hi}}(w, j)]$. -/
noncomputable def stratifiedCountClosed {J : ℕ} (w u : Fin J → ℝ) (j : Fin J) : ℕ := by
  classical
  exact (Finset.univ.filter fun k : Fin J ↦
    stratifiedPoint u k ∈ Set.Icc (cumWeightLower w j) (cumWeightUpper w j)).card

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.stratifiedCountClosed`. -/
lemma stratifiedCountClosed_def {J : ℕ} (w u : Fin J → ℝ) :
    stratifiedCountClosed w u = fun j : Fin J ↦ by
      classical
      exact (Finset.univ.filter fun k : Fin J ↦
        stratifiedPoint u k ∈ Set.Icc (cumWeightLower w j) (cumWeightUpper w j)).card :=
  by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.stratifiedCountClosed`. -/
@[simp, grind =]
lemma stratifiedCountClosed_apply {J : ℕ} (w u : Fin J → ℝ) (j : Fin J) :
    stratifiedCountClosed w u j = by
      classical
      exact (Finset.univ.filter fun k : Fin J ↦
        stratifiedPoint u k ∈ Set.Icc (cumWeightLower w j) (cumWeightUpper w j)).card :=
  by rfl

/-- Half-open offspring counts are pointwise bounded by closed-interval counts. -/
theorem stratifiedCount_le_stratifiedCountClosed {J : ℕ} (w u : Fin J → ℝ) (j : Fin J) :
    stratifiedCount w u j ≤ stratifiedCountClosed w u j := by
  classical
  rw [stratifiedCount_apply, stratifiedCountClosed_apply]
  refine Finset.card_le_card fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact Set.Ico_subset_Icc_self hk

/-- Real-valued representation of `PaperLib.ProbabilityTheory.stratifiedCount` as a sum of indicator
functions. -/
theorem stratifiedCount_eq_sum_indicator {J : ℕ} (w u : Fin J → ℝ) (j : Fin J) :
    (stratifiedCount w u j : ℝ) =
      ∑ k : Fin J,
        (Set.Ico (cumWeightLower w j) (cumWeightUpper w j)).indicator (fun _ ↦ (1 : ℝ))
          (stratifiedPoint u k) := by
  classical
  rw [stratifiedCount_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rw [Set.indicator_of_mem hk, Nat.cast_one]
  · rw [Set.indicator_of_notMem hk, Nat.cast_zero]

/-- Any particle with nonpositive weight $w_j \le 0$ receives zero offspring under
`PaperLib.ProbabilityTheory.stratifiedCount`. -/
theorem stratifiedCount_eq_zero_of_nonpos {J : ℕ} {w : Fin J → ℝ} {j : Fin J} (hwj : w j ≤ 0)
    (u : Fin J → ℝ) :
    stratifiedCount w u j = 0 := by
  classical
  rw [stratifiedCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hk
  rw [cumWeightUpper_eq_add] at hk
  linarith [hk.1, hk.2]

/-- Every offspring count is bounded above by the particle count $J$. -/
theorem stratifiedCount_le_card {J : ℕ} (w u : Fin J → ℝ) (j : Fin J) :
    stratifiedCount w u j ≤ J := by
  classical
  rw [stratifiedCount_apply]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin J)

/-- **Total particle conservation**: for any finite probability distribution `w` and jitter vector
`u` with coordinates in $[0, 1)$, the stratified offspring counts sum to $J$. -/
theorem sum_stratifiedCount {J : ℕ} {w u : Fin J → ℝ} (hw : IsProbDist w)
    (hu : ∀ k : Fin J, u k ∈ Set.Ico (0 : ℝ) 1) :
    ∑ j : Fin J, stratifiedCount w u j = J := by
  classical
  let S : Fin J → Finset (Fin J) := fun j ↦
    Finset.univ.filter fun k : Fin J ↦
      stratifiedPoint u k ∈ Set.Ico (cumWeightLower w j) (cumWeightUpper w j)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin J))) S :=
      fun j₁ _ j₂ _ hne ↦ by
    change Disjoint (S j₁) (S j₂)
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    exact (disjoint_Ico_cumWeight hw hne).notMem_of_mem_left hk₁ hk₂
  have hcover : Finset.univ.biUnion S = Finset.univ := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter, iff_true]
    obtain ⟨j, hj, _⟩ := existsUnique_mem_Ico_cumWeight hw (stratifiedPoint_mem_Ico (hu k))
    exact ⟨j, hj⟩
  have hsum : ∑ j : Fin J, (S j).card = (Finset.univ.biUnion S).card :=
    (Finset.card_biUnion hdisj).symm
  rw [hcover, Finset.card_univ, Fintype.card_fin] at hsum
  simpa only [stratifiedCount_apply] using hsum

/-- **Zero-noise preservation of uniform weights**: for any jitter vector with coordinates in
$[0, 1)$, stratified resampling of uniform weights $1 / J$ gives offspring count $1$ for every
particle. -/
theorem stratifiedCount_uniform {J : ℕ} {u : Fin J → ℝ}
    (hu : ∀ k : Fin J, u k ∈ Set.Ico (0 : ℝ) 1) (j : Fin J) :
    stratifiedCount (fun _ : Fin J ↦ (1 : ℝ) / J) u j = 1 := by
  classical
  have hJ : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2)
  have hlo : cumWeightLower (fun _ : Fin J ↦ (1 : ℝ) / J) j = (j.1 : ℝ) / J := by
    rw [cumWeightLower_apply, Finset.sum_const, nsmul_eq_mul]
    have hfilt : Finset.univ.filter (fun i : Fin J ↦ i < j) = Finset.Iio j := by
      ext i
      simp
    rw [hfilt, Fin.card_Iio]
    ring
  have hhi : cumWeightUpper (fun _ : Fin J ↦ (1 : ℝ) / J) j = ((j.1 : ℝ) + 1) / J := by
    rw [cumWeightUpper_eq_add, hlo, add_div]
  have hfilt : (Finset.univ.filter fun k : Fin J ↦
      stratifiedPoint u k ∈
        Set.Ico (cumWeightLower (fun _ : Fin J ↦ (1 : ℝ) / J) j)
          (cumWeightUpper (fun _ : Fin J ↦ (1 : ℝ) / J) j)) = {j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hlo, hhi]
    refine ⟨fun hk ↦ ?_, fun hkj ↦ hkj ▸ stratifiedPoint_mem_Ico_subinterval (hu k)⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub := stratifiedPoint_mem_Ico_subinterval (hu k)
      have hcast : (k.1 : ℝ) + 1 ≤ j.1 := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hle : ((k.1 : ℝ) + 1) / J ≤ (j.1 : ℝ) / J :=
        div_le_div_of_nonneg_right hcast hJ.le
      linarith [hsub.2, hk.1]
    · have hsub := stratifiedPoint_mem_Ico_subinterval (hu k)
      have hcast : (j.1 : ℝ) + 1 ≤ k.1 := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hle : ((j.1 : ℝ) + 1) / J ≤ (k.1 : ℝ) / J :=
        div_le_div_of_nonneg_right hcast hJ.le
      linarith [hsub.1, hk.2]
  rw [stratifiedCount_apply, hfilt, Finset.card_singleton]

/-- **Interior stratum lower bound**: for a finite probability distribution `w` and jitter vector
in $[0, 1)^J$, the number of offspring of particle $j$ is at least
$\lfloor J C_{\mathrm{hi}}(w, j) \rfloor - \lceil J C_{\mathrm{lo}}(w, j) \rceil$. -/
theorem floor_sub_ceil_le_stratifiedCount {J : ℕ} {w u : Fin J → ℝ} (hw : IsProbDist w)
    (hu : ∀ k : Fin J, u k ∈ Set.Ico (0 : ℝ) 1) (j : Fin J) :
    ⌊(J : ℝ) * cumWeightUpper w j⌋₊ - ⌈(J : ℝ) * cumWeightLower w j⌉₊ ≤
      stratifiedCount w u j := by
  classical
  have hJ : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2)
  set mLo : ℕ := ⌈(J : ℝ) * cumWeightLower w j⌉₊
  set mHi : ℕ := ⌊(J : ℝ) * cumWeightUpper w j⌋₊
  have hmHi_le : mHi ≤ J := by
    rw [← Nat.cast_le (α := ℝ)]
    exact (Nat.floor_le (mul_nonneg hJ.le (le_trans (cumWeightLower_nonneg hw.nonneg j)
      (by linarith [cumWeightUpper_eq_add w j, hw.nonneg j])))).trans
      (mul_le_of_le_one_right hJ.le (cumWeightUpper_le_one hw j))
  let T : Finset (Fin J) := Finset.univ.filter fun k : Fin J ↦ mLo ≤ k.1 ∧ k.1 < mHi
  have hT_sub : T ⊆ Finset.univ.filter (fun k : Fin J ↦
      stratifiedPoint u k ∈ Set.Ico (cumWeightLower w j) (cumWeightUpper w j)) := by
    intro k hk
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hsub := stratifiedPoint_mem_Ico_subinterval (hu k)
    have hk_lo : (J : ℝ) * cumWeightLower w j ≤ k.1 :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hk.1)
    have hk_hi : (k.1 : ℝ) + 1 ≤ (J : ℝ) * cumWeightUpper w j := by
      have hk1 : k.1 + 1 ≤ mHi := Nat.succ_le_of_lt hk.2
      have hk1_real : ((k.1 : ℝ) + 1) ≤ mHi := by exact_mod_cast hk1
      exact le_trans hk1_real (Nat.floor_le (mul_nonneg hJ.le
        (le_trans (cumWeightLower_nonneg hw.nonneg j)
          (by linarith [cumWeightUpper_eq_add w j, hw.nonneg j]))))
    refine ⟨le_trans ((le_div_iff₀' hJ).mpr hk_lo) hsub.1,
      lt_of_lt_of_le hsub.2 ((div_le_iff₀' hJ).mpr hk_hi)⟩
  have hT_card : mHi - mLo ≤ T.card := by
    rw [← Nat.card_Ico mLo mHi]
    let f : ℕ → Fin J := fun n ↦ if hn : n < J then ⟨n, hn⟩ else j
    have hf_eq : ∀ n (hn : n < J), f n = ⟨n, hn⟩ := fun n hn ↦ dite_eq_left hn
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro n hn
      simp only [Finset.coe_Ico, Set.mem_Ico] at hn
      have hnJ : n < J := lt_of_lt_of_le hn.2 hmHi_le
      simp only [T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hf_eq n hnJ]
      exact hn
    · intro a ha b hb hab
      simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
      have haJ : a < J := lt_of_lt_of_le ha.2 hmHi_le
      have hbJ : b < J := lt_of_lt_of_le hb.2 hmHi_le
      rw [hf_eq a haJ, hf_eq b hbJ, Fin.mk.injEq] at hab
      exact hab
  rw [stratifiedCount_apply]
  exact hT_card.trans (Finset.card_le_card hT_sub)

/-- **Exterior stratum upper bound**: when all weights are nonnegative and the jitter vector lies
in $[0, 1)^J$, the number of offspring of particle $j$ is at most
$\lceil J C_{\mathrm{hi}}(w, j) \rceil - \lfloor J C_{\mathrm{lo}}(w, j) \rfloor$. -/
theorem stratifiedCount_le_ceil_sub_floor {J : ℕ} {w u : Fin J → ℝ} (hw : ∀ i : Fin J, 0 ≤ w i)
    (hu : ∀ k : Fin J, u k ∈ Set.Ico (0 : ℝ) 1) (j : Fin J) :
    stratifiedCount w u j ≤
      ⌈(J : ℝ) * cumWeightUpper w j⌉₊ - ⌊(J : ℝ) * cumWeightLower w j⌋₊ := by
  classical
  have hJ : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2)
  set mLo : ℕ := ⌊(J : ℝ) * cumWeightLower w j⌋₊
  set mHi : ℕ := ⌈(J : ℝ) * cumWeightUpper w j⌉₊
  rw [stratifiedCount_apply, ← Nat.card_Ico mLo mHi]
  refine Finset.card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ h ↦ Fin.ext h)
  intro k hk
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  have hsub := stratifiedPoint_mem_Ico_subinterval (hu k)
  have hlo_lt : (J : ℝ) * cumWeightLower w j < (k.1 : ℝ) + 1 :=
    (lt_div_iff₀' hJ).mp (lt_of_le_of_lt hk.1 hsub.2)
  have hhi_lt : (k.1 : ℝ) < (J : ℝ) * cumWeightUpper w j :=
    (div_lt_iff₀' hJ).mp (lt_of_le_of_lt hsub.1 hk.2)
  have hk_ge : mLo ≤ k.1 := by
    by_contra hlt
    push Not at hlt
    have hk1 : k.1 + 1 ≤ mLo := Nat.succ_le_of_lt hlt
    have hk1_r : (k.1 : ℝ) + 1 ≤ (mLo : ℝ) := by exact_mod_cast hk1
    have hfl : (mLo : ℝ) ≤ (J : ℝ) * cumWeightLower w j :=
      Nat.floor_le (mul_nonneg hJ.le (cumWeightLower_nonneg hw j))
    linarith
  have hk_lt : k.1 < mHi := by
    by_contra hge
    push Not at hge
    have hce : (J : ℝ) * cumWeightUpper w j ≤ (mHi : ℝ) := Nat.le_ceil _
    have hge_r : (mHi : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hge
    linarith
  simp only [Finset.coe_Ico, Set.mem_Ico]
  exact ⟨hk_ge, hk_lt⟩

/-- **Stratum trapping bound**: for any finite probability distribution `w` and jitter vector in
$[0, 1)^J$, the offspring count satisfies $|N_j(w, \tilde{u}) - J w_j| < 2$. -/
theorem abs_stratifiedCount_sub_mul_lt_two {J : ℕ} {w u : Fin J → ℝ} (hw : IsProbDist w)
    (hu : ∀ k : Fin J, u k ∈ Set.Ico (0 : ℝ) 1) (j : Fin J) :
    |(stratifiedCount w u j : ℝ) - (J : ℝ) * w j| < 2 := by
  have hJ : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2)
  have hlo_nn : 0 ≤ (J : ℝ) * cumWeightLower w j :=
    mul_nonneg hJ.le (cumWeightLower_nonneg hw.nonneg j)
  have hhi_nn : 0 ≤ (J : ℝ) * cumWeightUpper w j := by
    rw [cumWeightUpper_eq_add]
    exact mul_nonneg hJ.le (add_nonneg (cumWeightLower_nonneg hw.nonneg j) (hw.nonneg j))
  have hw_diff : (J : ℝ) * w j = (J : ℝ) * cumWeightUpper w j - (J : ℝ) * cumWeightLower w j := by
    rw [cumWeightUpper_eq_add]; ring
  rw [abs_sub_lt_iff]
  refine ⟨?_, ?_⟩
  · have hupp := stratifiedCount_le_ceil_sub_floor hw.nonneg hu j
    have hupp_r : (stratifiedCount w u j : ℝ) ≤
        ((⌈(J : ℝ) * cumWeightUpper w j⌉₊ - ⌊(J : ℝ) * cumWeightLower w j⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast hupp
    have hle_diff :
        ((⌈(J : ℝ) * cumWeightUpper w j⌉₊ - ⌊(J : ℝ) * cumWeightLower w j⌋₊ : ℕ) : ℝ) ≤
          max 0 ((⌈(J : ℝ) * cumWeightUpper w j⌉₊ : ℝ) -
            (⌊(J : ℝ) * cumWeightLower w j⌋₊ : ℝ)) := by
      by_cases hcmp : ⌊(J : ℝ) * cumWeightLower w j⌋₊ ≤ ⌈(J : ℝ) * cumWeightUpper w j⌉₊
      · rw [Nat.cast_sub hcmp]
        exact le_max_right _ _
      · have hzero : ⌈(J : ℝ) * cumWeightUpper w j⌉₊ - ⌊(J : ℝ) * cumWeightLower w j⌋₊ = 0 :=
          Nat.sub_eq_zero_of_le (le_of_not_ge hcmp)
        rw [hzero, Nat.cast_zero]
        exact le_max_left _ _
    have hceil_lt : (⌈(J : ℝ) * cumWeightUpper w j⌉₊ : ℝ) < (J : ℝ) * cumWeightUpper w j + 1 :=
      Nat.ceil_lt_add_one hhi_nn
    have hfloor_gt : (J : ℝ) * cumWeightLower w j - 1 < (⌊(J : ℝ) * cumWeightLower w j⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((J : ℝ) * cumWeightLower w j)]
    have hw_nn : 0 ≤ (J : ℝ) * w j := mul_nonneg hJ.le (hw.nonneg j)
    have hbound : max 0 ((⌈(J : ℝ) * cumWeightUpper w j⌉₊ : ℝ) -
        (⌊(J : ℝ) * cumWeightLower w j⌋₊ : ℝ)) < (J : ℝ) * w j + 2 :=
      max_lt (by linarith) (by linarith)
    linarith [hupp_r.trans hle_diff]
  · have hlow := floor_sub_ceil_le_stratifiedCount hw hu j
    have hlow_r :
        ((⌊(J : ℝ) * cumWeightUpper w j⌋₊ - ⌈(J : ℝ) * cumWeightLower w j⌉₊ : ℕ) : ℝ) ≤
          (stratifiedCount w u j : ℝ) := by
      exact_mod_cast hlow
    have hge_diff :
        (⌊(J : ℝ) * cumWeightUpper w j⌋₊ : ℝ) - (⌈(J : ℝ) * cumWeightLower w j⌉₊ : ℝ) ≤
          ((⌊(J : ℝ) * cumWeightUpper w j⌋₊ - ⌈(J : ℝ) * cumWeightLower w j⌉₊ : ℕ) : ℝ) := by
      by_cases hcmp : ⌈(J : ℝ) * cumWeightLower w j⌉₊ ≤ ⌊(J : ℝ) * cumWeightUpper w j⌋₊
      · rw [Nat.cast_sub hcmp]
      · have hzero : ⌊(J : ℝ) * cumWeightUpper w j⌋₊ - ⌈(J : ℝ) * cumWeightLower w j⌉₊ = 0 :=
          Nat.sub_eq_zero_of_le (le_of_not_ge hcmp)
        rw [hzero, Nat.cast_zero]
        have hlt : (⌊(J : ℝ) * cumWeightUpper w j⌋₊ : ℝ) <
            (⌈(J : ℝ) * cumWeightLower w j⌉₊ : ℝ) := by
          exact_mod_cast lt_of_not_ge hcmp
        linarith
    have hfloor_gt : (J : ℝ) * cumWeightUpper w j - 1 < (⌊(J : ℝ) * cumWeightUpper w j⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((J : ℝ) * cumWeightUpper w j)]
    have hceil_lt : (⌈(J : ℝ) * cumWeightLower w j⌉₊ : ℝ) < (J : ℝ) * cumWeightLower w j + 1 :=
      Nat.ceil_lt_add_one hlo_nn
    linarith [hge_diff.trans hlow_r]

end StratifiedCount

/-! ### 4. Product uniform jitter measure, a.e. boundary agreement, and unbiasedness -/

section StratifiedUnbiasedness

/-- Product uniform probability measure on $[0, 1)^J \subseteq (\mathrm{Fin}\,J \to \mathbb{R})$
modeling independent $U(0, 1)$ stratified jitter variables. -/
noncomputable def stratifiedJitterMeasure (J : ℕ) : Measure (Fin J → ℝ) :=
  Measure.pi (fun _ : Fin J ↦ volume.restrict (Set.Ico (0 : ℝ) 1))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.stratifiedJitterMeasure`. -/
lemma stratifiedJitterMeasure_def (J : ℕ) :
    stratifiedJitterMeasure J =
      Measure.pi (fun _ : Fin J ↦ volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  by rfl

private lemma isProbabilityMeasure_restrict_Ico_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  ⟨by simp⟩

/-- Equivalence with the product of Lebesgue restrictions to `(0, 1]`. -/
theorem stratifiedJitterMeasure_eq_pi_Ioc (J : ℕ) :
    stratifiedJitterMeasure J =
      Measure.pi (fun _ : Fin J ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  rw [stratifiedJitterMeasure_def]
  congr 1
  funext _
  exact Measure.restrict_congr_set Ico_ae_eq_Ioc

/-- `PaperLib.ProbabilityTheory.stratifiedJitterMeasure J` is a probability measure for every
$J$. -/
instance instIsProbabilityMeasureStratifiedJitterMeasure (J : ℕ) :
    IsProbabilityMeasure (stratifiedJitterMeasure J) := by
  have _ : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    isProbabilityMeasure_restrict_Ico_zero_one
  rw [stratifiedJitterMeasure_def]
  infer_instance

/-- Under `PaperLib.ProbabilityTheory.stratifiedJitterMeasure J`, almost every jitter vector lies in
$[0, 1)^J$. -/
theorem ae_mem_Ico_stratifiedJitterMeasure (J : ℕ) :
    ∀ᵐ u ∂(stratifiedJitterMeasure J), ∀ k : Fin J, u k ∈ Set.Ico (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro k
  have hcoord : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), x ∈ Set.Ico (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ico
  exact Measure.tendsto_eval_ae_ae.eventually hcoord

/-- For fixed `w` and `j`, the offspring count `u ↦ (stratifiedCount w u j : ℝ)` is Borel
measurable. -/
theorem measurable_stratifiedCount {J : ℕ} (w : Fin J → ℝ) (j : Fin J) :
    Measurable (fun u : Fin J → ℝ ↦ (stratifiedCount w u j : ℝ)) := by
  have hsum : (fun u : Fin J → ℝ ↦ (stratifiedCount w u j : ℝ)) =
      fun u ↦ ∑ k : Fin J,
        (Set.Ico (cumWeightLower w j) (cumWeightUpper w j)).indicator (fun _ ↦ (1 : ℝ))
          (stratifiedPoint u k) :=
    funext fun u ↦ stratifiedCount_eq_sum_indicator w u j
  rw [hsum]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hpt : Measurable (fun u : Fin J → ℝ ↦ stratifiedPoint u k) := by
    simp_rw [stratifiedPoint_apply]
    exact (measurable_const.add (measurable_pi_apply k)).div_const _
  exact (measurable_const.indicator measurableSet_Ico).comp hpt

/-- For fixed `w` and `j`, the closed-interval offspring count
`u ↦ (stratifiedCountClosed w u j : ℝ)` is Borel measurable. -/
theorem measurable_stratifiedCountClosed {J : ℕ} (w : Fin J → ℝ) (j : Fin J) :
    Measurable (fun u : Fin J → ℝ ↦ (stratifiedCountClosed w u j : ℝ)) := by
  classical
  have hsum : (fun u : Fin J → ℝ ↦ (stratifiedCountClosed w u j : ℝ)) =
      fun u ↦ ∑ k : Fin J,
        (Set.Icc (cumWeightLower w j) (cumWeightUpper w j)).indicator (fun _ ↦ (1 : ℝ))
          (stratifiedPoint u k) := by
    funext u
    rw [stratifiedCountClosed_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rw [Set.indicator_of_mem hk, Nat.cast_one]
    · rw [Set.indicator_of_notMem hk, Nat.cast_zero]
  rw [hsum]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hpt : Measurable (fun u : Fin J → ℝ ↦ stratifiedPoint u k) := by
    simp_rw [stratifiedPoint_apply]
    exact (measurable_const.add (measurable_pi_apply k)).div_const _
  exact (measurable_const.indicator measurableSet_Icc).comp hpt

/-- For fixed `w` and `j`, `u ↦ (stratifiedCount w u j : ℝ)` is integrable with respect to
`PaperLib.ProbabilityTheory.stratifiedJitterMeasure J`. -/
theorem integrable_stratifiedCount {J : ℕ} (w : Fin J → ℝ) (j : Fin J) :
    Integrable (fun u : Fin J → ℝ ↦ (stratifiedCount w u j : ℝ)) (stratifiedJitterMeasure J) :=
  Integrable.of_bound (measurable_stratifiedCount w j).aestronglyMeasurable J
    (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast stratifiedCount_le_card w u j)

/-- Half-open and closed-interval stratified offspring counts agree almost everywhere under
`PaperLib.ProbabilityTheory.stratifiedJitterMeasure J`, because hitting any cumulative endpoint has
Lebesgue measure zero. -/
theorem stratifiedCountClosed_ae_eq_stratifiedCount {J : ℕ} (w : Fin J → ℝ) :
    ∀ᵐ u ∂(stratifiedJitterMeasure J),
      ∀ j : Fin J, stratifiedCountClosed w u j = stratifiedCount w u j := by
  classical
  have _ : NullSingletonClass (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨fun x ↦ le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le⟩
  have hJ : ∀ k : Fin J, (J : ℝ) ≠ 0 := fun k ↦
    (Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.2)).ne'
  have hae : ∀ᵐ u ∂(stratifiedJitterMeasure J),
      ∀ j k : Fin J, stratifiedPoint u k ≠ cumWeightUpper w j := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro k
    have hne := Measure.ae_eval_ne (μ := fun _ : Fin J ↦ volume.restrict (Set.Ico (0 : ℝ) 1))
      k ((J : ℝ) * cumWeightUpper w j - k.1)
    filter_upwards [hne] with u hu heq
    apply hu
    have hpt : ((k.1 : ℝ) + u k) / J = cumWeightUpper w j := heq
    have hmul := (div_eq_iff (hJ k)).mp hpt
    linarith
  filter_upwards [hae] with u hu j
  by_cases hwj : cumWeightLower w j ≤ cumWeightUpper w j
  · have hfilt : (Finset.univ.filter fun k : Fin J ↦
        stratifiedPoint u k ∈ Set.Icc (cumWeightLower w j) (cumWeightUpper w j)) =
        (Finset.univ.filter fun k : Fin J ↦
          stratifiedPoint u k ∈ Set.Ico (cumWeightLower w j) (cumWeightUpper w j)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc, Set.mem_Ico]
      exact ⟨fun ⟨hle1, hle2⟩ ↦ ⟨hle1, lt_of_le_of_ne hle2 (hu j k)⟩,
        fun ⟨hle1, hlt2⟩ ↦ ⟨hle1, hlt2.le⟩⟩
    rw [stratifiedCountClosed_apply, stratifiedCount_apply, hfilt]
  · have hfilt_cc : (Finset.univ.filter fun k : Fin J ↦
        stratifiedPoint u k ∈ Set.Icc (cumWeightLower w j) (cumWeightUpper w j)) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        Set.mem_Icc]
      intro ⟨h1, h2⟩
      exact hwj (h1.trans h2)
    have hfilt_co : (Finset.univ.filter fun k : Fin J ↦
        stratifiedPoint u k ∈ Set.Ico (cumWeightLower w j) (cumWeightUpper w j)) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        Set.mem_Ico]
      intro ⟨h1, h2⟩
      exact hwj (h1.trans h2.le)
    rw [stratifiedCountClosed_apply, stratifiedCount_apply, hfilt_cc, hfilt_co]

/-- **Exact expectation unbiasedness of offspring counts (Douc–Cappé 2005)**: for any finite
probability distribution `w` on `Fin J`, the expected stratified offspring count of particle $j$
under `PaperLib.ProbabilityTheory.stratifiedJitterMeasure J` equals $J w_j$. -/
theorem integral_stratifiedCount {J : ℕ} {w : Fin J → ℝ} (hw : IsProbDist w) (j : Fin J) :
    ∫ u, (stratifiedCount w u j : ℝ) ∂(stratifiedJitterMeasure J) = (J : ℝ) * w j := by
  have _ : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    isProbabilityMeasure_restrict_Ico_zero_one
  have hJ : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2)
  let Ij : Set ℝ := Set.Ico (cumWeightLower w j) (cumWeightUpper w j)
  have hsum : (fun u : Fin J → ℝ ↦ (stratifiedCount w u j : ℝ)) =
      fun u ↦ ∑ k : Fin J, Ij.indicator (fun _ ↦ (1 : ℝ)) (stratifiedPoint u k) :=
    funext fun u ↦ stratifiedCount_eq_sum_indicator w u j
  have hterm_int : ∀ k : Fin J, Integrable
      (fun u : Fin J → ℝ ↦ Ij.indicator (fun _ ↦ (1 : ℝ)) (stratifiedPoint u k))
      (stratifiedJitterMeasure J) := fun k ↦ by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun u ↦ ?_)
    · have hpt : Measurable (fun u : Fin J → ℝ ↦ stratifiedPoint u k) := by
        simp_rw [stratifiedPoint_apply]
        exact (measurable_const.add (measurable_pi_apply k)).div_const _
      exact ((measurable_const.indicator measurableSet_Ico).comp hpt).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      by_cases hmem : stratifiedPoint u k ∈ Ij
      · rw [Set.indicator_of_mem hmem, abs_one]
      · rw [Set.indicator_of_notMem hmem, abs_zero]; exact zero_le_one
  rw [hsum, integral_finsetSum _ fun k _ ↦ hterm_int k]
  have hcoord : ∀ k : Fin J,
      ∫ u : Fin J → ℝ, Ij.indicator (fun _ ↦ (1 : ℝ)) (stratifiedPoint u k)
        ∂(stratifiedJitterMeasure J) =
      (J : ℝ) * volume.real (Ij ∩ Set.Ico ((k.1 : ℝ) / J) (((k.1 : ℝ) + 1) / J)) := by
    intro k
    let φ : ℝ → ℝ := fun t ↦ ((k.1 : ℝ) + t) / J
    have hmp : MeasurePreserving (Function.eval k) (stratifiedJitterMeasure J)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
      rw [stratifiedJitterMeasure_def]
      exact measurePreserving_eval (fun _ : Fin J ↦ volume.restrict (Set.Ico (0 : ℝ) 1)) k
    have hcomp :
        (∫ u : Fin J → ℝ, Ij.indicator (fun _ ↦ (1 : ℝ)) (stratifiedPoint u k)
          ∂(stratifiedJitterMeasure J)) =
        ∫ t : ℝ, Ij.indicator (fun _ ↦ (1 : ℝ)) (φ t) ∂(volume.restrict (Set.Ico (0 : ℝ) 1)) := by
      have hφ_sm : AEStronglyMeasurable (fun t : ℝ ↦ Ij.indicator (fun _ ↦ (1 : ℝ)) (φ t))
          (Measure.map (fun u : Fin J → ℝ ↦ u k) (stratifiedJitterMeasure J)) := by
        change AEStronglyMeasurable (fun t : ℝ ↦ Ij.indicator (fun _ ↦ (1 : ℝ)) (φ t))
          ((stratifiedJitterMeasure J).map (Function.eval k))
        rw [hmp.map_eq]
        have hφ : Measurable φ := (measurable_const.add measurable_id).div_const _
        exact ((measurable_const.indicator measurableSet_Ico).comp hφ).aestronglyMeasurable
      have him := MeasureTheory.integral_map (μ := stratifiedJitterMeasure J)
        (φ := fun u : Fin J → ℝ ↦ u k) (measurable_pi_apply k).aemeasurable hφ_sm
      change ∫ y, Ij.indicator (fun _ ↦ (1 : ℝ)) (φ y)
          ∂((stratifiedJitterMeasure J).map (Function.eval k)) =
        ∫ u, Ij.indicator (fun _ ↦ (1 : ℝ)) (φ (u k)) ∂(stratifiedJitterMeasure J) at him
      rw [hmp.map_eq] at him
      simpa only [stratifiedPoint_apply, φ] using him.symm
    rw [hcomp]
    have hind : (fun t : ℝ ↦ Ij.indicator (fun _ ↦ (1 : ℝ)) (φ t)) =
        (φ ⁻¹' Ij).indicator (1 : ℝ → ℝ) := by
      funext t
      by_cases ht : φ t ∈ Ij <;> simp [ht]
    have hφ_meas : Measurable φ := (measurable_const.add measurable_id).div_const _
    rw [hind, integral_indicator_one (hφ_meas measurableSet_Ico),
      Measure.real, Measure.restrict_apply (hφ_meas measurableSet_Ico)]
    have hpre : φ ⁻¹' Ij ∩ Set.Ico (0 : ℝ) 1 =
        φ ⁻¹' (Ij ∩ Set.Ico ((k.1 : ℝ) / J) (((k.1 : ℝ) + 1) / J)) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, φ]
      refine ⟨fun ⟨htI, ht0, ht1⟩ ↦ ⟨htI, ?_⟩, fun ⟨htI, htlo, hthi⟩ ↦ ⟨htI, ?_⟩⟩
      · exact ⟨div_le_div_of_nonneg_right (by linarith) hJ.le,
          div_lt_div_of_pos_right (by linarith) hJ⟩
      · exact ⟨by linarith [(div_le_div_iff_of_pos_right hJ).mp htlo],
          by linarith [(div_lt_div_iff_of_pos_right hJ).mp hthi]⟩
    rw [hpre]
    let A : Set ℝ := Ij ∩ Set.Ico ((k.1 : ℝ) / J) (((k.1 : ℝ) + 1) / J)
    have hpre_eq : φ ⁻¹' A =
        (fun t : ℝ ↦ (k.1 : ℝ) + t) ⁻¹' ((fun x : ℝ ↦ x * (J : ℝ)⁻¹) ⁻¹' A) := by
      ext t
      simp [φ, div_eq_mul_inv]
    rw [hpre_eq, measure_preimage_add, Real.volume_preimage_mul_right (inv_ne_zero hJ.ne'),
      inv_inv, abs_of_pos hJ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hJ.le]
    rfl
  simp_rw [hcoord, ← Finset.mul_sum]
  congr 1
  let B : Fin J → Set ℝ := fun k ↦ Ij ∩ Set.Ico ((k.1 : ℝ) / J) (((k.1 : ℝ) + 1) / J)
  have hB_meas : ∀ k : Fin J, MeasurableSet (B k) := fun _ ↦
    measurableSet_Ico.inter measurableSet_Ico
  have hB_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin J))) B :=
      fun k₁ _ k₂ _ hne ↦ by
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : (k₁.1 : ℝ) + 1 ≤ k₂.1 := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hle : ((k₁.1 : ℝ) + 1) / J ≤ (k₂.1 : ℝ) / J :=
        div_le_div_of_nonneg_right hk hJ.le
      linarith [hx₁.2.2, hx₂.2.1]
    · have hk : (k₂.1 : ℝ) + 1 ≤ k₁.1 := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hle : ((k₂.1 : ℝ) + 1) / J ≤ (k₁.1 : ℝ) / J :=
        div_le_div_of_nonneg_right hk hJ.le
      linarith [hx₂.2.2, hx₁.2.1]
  have hB_fin : ∀ k : Fin J, volume (B k) ≠ ∞ := fun k ↦ by
    refine ne_top_of_le_ne_top (b := volume (Set.Ico ((k.1 : ℝ) / J) (((k.1 : ℝ) + 1) / J)))
      (by simp) (measure_mono Set.inter_subset_right)
  have hsum_B : ∑ k : Fin J, volume.real (B k) = volume.real (⋃ k ∈ Finset.univ, B k) :=
    (measureReal_biUnion_finset hB_disj (fun k _ ↦ hB_meas k) (fun k _ ↦ hB_fin k)).symm
  have hB_union : (⋃ k ∈ Finset.univ, B k) = Ij := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, B, Set.mem_inter_iff]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    have hx01 : x ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨le_trans (cumWeightLower_nonneg hw.nonneg j) hx.1,
        lt_of_lt_of_le hx.2 (cumWeightUpper_le_one hw j)⟩
    have hxj : (J : ℝ) * x ∈ Set.Ico (0 : ℝ) J :=
      ⟨mul_nonneg hJ.le hx01.1, (mul_lt_iff_lt_one_right hJ).mpr hx01.2⟩
    let kNat : ℕ := ⌊(J : ℝ) * x⌋₊
    have hk_lt : kNat < J := by
      rw [← Nat.cast_lt (α := ℝ)]
      exact lt_of_le_of_lt (Nat.floor_le hxj.1) hxj.2
    refine ⟨⟨kNat, hk_lt⟩, hx, ?_⟩
    have hlo : (kNat : ℝ) ≤ (J : ℝ) * x := Nat.floor_le hxj.1
    have hhi : (J : ℝ) * x < (kNat : ℝ) + 1 := Nat.lt_floor_add_one _
    exact ⟨(div_le_iff₀' hJ).mpr hlo, (lt_div_iff₀' hJ).mpr hhi⟩
  rw [hsum_B, hB_union]
  have hle_wu : cumWeightLower w j ≤ cumWeightUpper w j := by
    rw [cumWeightUpper_eq_add]
    exact le_add_of_nonneg_right (hw.nonneg j)
  rw [Real.volume_real_Ico_of_le hle_wu, cumWeightUpper_eq_add, add_sub_cancel_left]

/-- Exact expectation unbiasedness also holds for the closed-interval offspring counts
`PaperLib.ProbabilityTheory.stratifiedCountClosed`. -/
theorem integral_stratifiedCountClosed {J : ℕ} {w : Fin J → ℝ} (hw : IsProbDist w) (j : Fin J) :
    ∫ u, (stratifiedCountClosed w u j : ℝ) ∂(stratifiedJitterMeasure J) = (J : ℝ) * w j := by
  have hae : (fun u : Fin J → ℝ ↦ (stratifiedCountClosed w u j : ℝ)) =ᵐ[stratifiedJitterMeasure J]
      fun u ↦ (stratifiedCount w u j : ℝ) := by
    filter_upwards [stratifiedCountClosed_ae_eq_stratifiedCount w] with u hu
    rw [hu j]
  rw [integral_congr_ae hae, integral_stratifiedCount hw j]

/-- **Unbiasedness of resampled empirical expectation**: for any finite probability distribution
`w` on `Fin J`, observable `f : α → ℝ`, and particle positions `X : Fin J → α`, the
equally-weighted post-resampling estimator has exact expectation $\sum_j w_j f(X_j)$ under
`PaperLib.ProbabilityTheory.stratifiedJitterMeasure J`. -/
theorem integral_stratified_empirical_mean {α : Type*} {J : ℕ} {w : Fin J → ℝ} (hw : IsProbDist w)
    (X : Fin J → α) (f : α → ℝ) :
    ∫ u, ((1 / (J : ℝ)) * ∑ j : Fin J, (stratifiedCount w u j : ℝ) * f (X j))
        ∂(stratifiedJitterMeasure J) =
      ∑ j : Fin J, w j * f (X j) := by
  have : Nonempty (Fin J) := hw.nonempty
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos (Classical.arbitrary (Fin J))).ne'
  rw [integral_const_mul,
    integral_finsetSum _ fun j _ ↦ (integrable_stratifiedCount w j).mul_const _]
  simp_rw [integral_mul_const, integral_stratifiedCount hw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, one_div_mul_cancel hJ, one_mul]

end StratifiedUnbiasedness

/-! ### 5. Concrete `Fin 3` benchmark witnesses -/

section StratifiedWitnesses

private noncomputable def finThreeHalfZero : Fin 3 → ℝ :=
  ![(1 / 2 : ℝ), 1 / 2, 0]

/-- The weight vector $(1/2, 1/2, 0)$ on `Fin 3` is a probability distribution. -/
theorem isProbDist_finThreeHalfZero : IsProbDist ![1 / 2, 1 / 2, 0] := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ ?_, by norm_num [Fin.sum_univ_three]⟩
  fin_cases i <;> norm_num

/-- On $(1/2, 1/2, 0)$ over `Fin 3`, the zero weight contributes $0 \log 0 = 0$ and
`weightRelEntropy` equals $\log(3/2)$. -/
theorem weightRelEntropy_finThreeHalfZero :
    weightRelEntropy (![(1 / 2 : ℝ), 1 / 2, 0]) = Real.log (3 / 2) := by
  rw [weightRelEntropy_apply, Fin.sum_univ_three]
  norm_num
  ring

/-- The distribution $(1/2, 1/2, 0)$ on `Fin 3` has strictly positive relative entropy against the
uniform weights. -/
theorem weightRelEntropy_finThreeHalfZero_pos :
    0 < weightRelEntropy (![(1 / 2 : ℝ), 1 / 2, 0]) := by
  rw [weightRelEntropy_finThreeHalfZero]
  exact Real.log_pos (by norm_num)

/-- The distribution $(1/2, 1/2, 0)$ on `Fin 3` has relative entropy strictly below $\log 3$. -/
theorem weightRelEntropy_finThreeHalfZero_lt_log_three :
    weightRelEntropy (![(1 / 2 : ℝ), 1 / 2, 0]) < Real.log 3 := by
  rw [weightRelEntropy_finThreeHalfZero]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Negative witness on `Fin 3`: the sub-probability vector $(1/6, 1/6, 1/6)$ fails
`IsProbDist`. -/
theorem not_isProbDist_finThreeSixth :
    ¬ IsProbDist (fun _ : Fin 3 ↦ (1 / 6 : ℝ)) := by
  rw [isProbDist_iff]
  intro h
  have := h.2
  norm_num [Fin.sum_univ_three] at this

/-- Negative witness for Gibbs' inequality outside the simplex: $(1/6, 1/6, 1/6)$ has strictly
negative `weightRelEntropy`. -/
theorem weightRelEntropy_finThreeSixth_neg :
    weightRelEntropy (fun _ : Fin 3 ↦ (1 / 6 : ℝ)) < 0 := by
  rw [weightRelEntropy_apply, Fin.sum_univ_three]
  norm_num
  have hlog : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

private lemma cumWeight_finThreeHalfZero :
    cumWeightLower (![(1 / 2 : ℝ), 1 / 2, 0]) 0 = 0 ∧
      cumWeightUpper (![(1 / 2 : ℝ), 1 / 2, 0]) 0 = 1 / 2 ∧
      cumWeightLower (![(1 / 2 : ℝ), 1 / 2, 0]) 1 = 1 / 2 ∧
      cumWeightUpper (![(1 / 2 : ℝ), 1 / 2, 0]) 1 = 1 ∧
      cumWeightLower (![(1 / 2 : ℝ), 1 / 2, 0]) 2 = 1 ∧
      cumWeightUpper (![(1 / 2 : ℝ), 1 / 2, 0]) 2 = 1 := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cumWeightUpper_eq_add, cumWeightLower_zero]; norm_num
  · rw [cumWeightLower_apply]
    have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ i < 1) = {0} := by decide
    rw [hfilt]; norm_num
  · rw [cumWeightUpper_eq_add]
    have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ i < 1) = {0} := by decide
    rw [cumWeightLower_apply, hfilt]; norm_num
  · rw [cumWeightLower_apply]
    have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ i < 2) = {0, 1} := by decide
    rw [hfilt, Finset.sum_pair (by decide)]; norm_num
  · exact cumWeightUpper_last (J := 2) isProbDist_finThreeHalfZero

/-- Concrete offspring count evaluation on `Fin 3` for weights $(1/2, 1/2, 0)$ and jitter
$(1/4, 1/4, 1/2)$: counts equal $(2, 1, 0)$. -/
theorem stratifiedCount_finThree_uOne :
    stratifiedCount (![(1 / 2 : ℝ), 1 / 2, 0]) (![(1 / 4 : ℝ), 1 / 4, 1 / 2]) 0 = 2 ∧
      stratifiedCount (![(1 / 2 : ℝ), 1 / 2, 0]) (![(1 / 4 : ℝ), 1 / 4, 1 / 2]) 1 = 1 ∧
      stratifiedCount (![(1 / 2 : ℝ), 1 / 2, 0]) (![(1 / 4 : ℝ), 1 / 4, 1 / 2]) 2 = 0 := by
  classical
  obtain ⟨h0l, h0u, h1l, h1u, h2l, h2u⟩ := cumWeight_finThreeHalfZero
  refine ⟨?_, ?_, ?_⟩
  · have hfilt : (Finset.univ.filter fun k : Fin 3 ↦
        stratifiedPoint (![(1 / 4 : ℝ), 1 / 4, 1 / 2]) k ∈ Set.Ico 0 (1 / 2)) = {0, 1} := by
      ext k; fin_cases k <;> simp [stratifiedPoint_apply] <;> norm_num
    rw [stratifiedCount_apply, h0l, h0u, hfilt, Finset.card_pair (by decide)]
  · have hfilt : (Finset.univ.filter fun k : Fin 3 ↦
        stratifiedPoint (![(1 / 4 : ℝ), 1 / 4, 1 / 2]) k ∈ Set.Ico (1 / 2) 1) = {2} := by
      ext k; fin_cases k <;> simp [stratifiedPoint_apply] <;> norm_num
    rw [stratifiedCount_apply, h1l, h1u, hfilt, Finset.card_singleton]
  · exact stratifiedCount_eq_zero_of_nonpos (j := 2) (by norm_num) _

/-- Concrete offspring count evaluation on `Fin 3` for weights $(1/2, 1/2, 0)$ and jitter
$(1/4, 3/4, 1/2)$: counts equal $(1, 2, 0)$. -/
theorem stratifiedCount_finThree_uTwo :
    stratifiedCount (![(1 / 2 : ℝ), 1 / 2, 0]) (![(1 / 4 : ℝ), 3 / 4, 1 / 2]) 0 = 1 ∧
      stratifiedCount (![(1 / 2 : ℝ), 1 / 2, 0]) (![(1 / 4 : ℝ), 3 / 4, 1 / 2]) 1 = 2 ∧
      stratifiedCount (![(1 / 2 : ℝ), 1 / 2, 0]) (![(1 / 4 : ℝ), 3 / 4, 1 / 2]) 2 = 0 := by
  classical
  obtain ⟨h0l, h0u, h1l, h1u, h2l, h2u⟩ := cumWeight_finThreeHalfZero
  refine ⟨?_, ?_, ?_⟩
  · have hfilt : (Finset.univ.filter fun k : Fin 3 ↦
        stratifiedPoint (![(1 / 4 : ℝ), 3 / 4, 1 / 2]) k ∈ Set.Ico 0 (1 / 2)) = {0} := by
      ext k; fin_cases k <;> simp [stratifiedPoint_apply] <;> norm_num
    rw [stratifiedCount_apply, h0l, h0u, hfilt, Finset.card_singleton]
  · have hfilt : (Finset.univ.filter fun k : Fin 3 ↦
        stratifiedPoint (![(1 / 4 : ℝ), 3 / 4, 1 / 2]) k ∈ Set.Ico (1 / 2) 1) = {1, 2} := by
      ext k; fin_cases k <;> simp [stratifiedPoint_apply] <;> norm_num
    rw [stratifiedCount_apply, h1l, h1u, hfilt, Finset.card_pair (by decide)]
  · exact stratifiedCount_eq_zero_of_nonpos (j := 2) (by norm_num) _

/-- Negative witness for particle conservation when jitter coordinates lie outside $[0, 1)$:
at `u = (3, 3, 3)`, all offspring counts vanish and their sum is $0 \ne 3$. -/
theorem sum_stratifiedCount_finThree_outside :
    ∑ j : Fin 3, stratifiedCount (![(1 / 2 : ℝ), 1 / 2, 0]) (fun _ : Fin 3 ↦ (3 : ℝ)) j = 0 := by
  classical
  obtain ⟨h0l, h0u, h1l, h1u, h2l, h2u⟩ := cumWeight_finThreeHalfZero
  rw [Fin.sum_univ_three]
  have h0 : stratifiedCount (![(1 / 2 : ℝ), 1 / 2, 0]) (fun _ : Fin 3 ↦ (3 : ℝ)) 0 = 0 := by
    rw [stratifiedCount_apply, h0l, h0u, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hk
    have hpt : (1 : ℝ) ≤ ((k.1 : ℝ) + 3) / 3 := by
      rw [le_div_iff₀ (by norm_num)]
      have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg k.1
      linarith
    have hlt : ((k.1 : ℝ) + 3) / 3 < 1 / 2 := hk.2
    linarith
  have h1 : stratifiedCount (![(1 / 2 : ℝ), 1 / 2, 0]) (fun _ : Fin 3 ↦ (3 : ℝ)) 1 = 0 := by
    rw [stratifiedCount_apply, h1l, h1u, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hk
    have hpt : (1 : ℝ) ≤ ((k.1 : ℝ) + 3) / 3 := by
      rw [le_div_iff₀ (by norm_num)]
      have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg k.1
      linarith
    have hlt : ((k.1 : ℝ) + 3) / 3 < 1 := hk.2
    linarith
  have h2 : stratifiedCount (![(1 / 2 : ℝ), 1 / 2, 0]) (fun _ : Fin 3 ↦ (3 : ℝ)) 2 = 0 :=
    stratifiedCount_eq_zero_of_nonpos (j := 2) (by norm_num) _
  rw [h0, h1, h2]

/-- Boundary separation witness on `Fin 3`: at $\tilde{u} = (1/2, 1/2, 1/2)$, the second
stratified point hits the cumulative boundary $1/2$, making `stratifiedCount` strictly smaller than
`stratifiedCountClosed` at stratum $0$. -/
theorem stratifiedCount_lt_stratifiedCountClosed_finThree_boundary :
    stratifiedCount (![(1 / 2 : ℝ), 1 / 2, 0]) (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) 0 = 1 ∧
      stratifiedCountClosed (![(1 / 2 : ℝ), 1 / 2, 0]) (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) 0 = 2 := by
  classical
  obtain ⟨h0l, h0u, _⟩ := cumWeight_finThreeHalfZero
  refine ⟨?_, ?_⟩
  · have hfilt : (Finset.univ.filter fun k : Fin 3 ↦
        stratifiedPoint (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) k ∈ Set.Ico 0 (1 / 2)) = {0} := by
      ext k; fin_cases k <;> simp [stratifiedPoint_apply] <;> norm_num
    rw [stratifiedCount_apply, h0l, h0u, hfilt, Finset.card_singleton]
  · have hfilt : (Finset.univ.filter fun k : Fin 3 ↦
        stratifiedPoint (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) k ∈ Set.Icc 0 (1 / 2)) = {0, 1} := by
      ext k; fin_cases k <;> simp [stratifiedPoint_apply] <;> norm_num
    rw [stratifiedCountClosed_apply, h0l, h0u, hfilt, Finset.card_pair (by decide)]

end StratifiedWitnesses

end PaperLib.ProbabilityTheory
