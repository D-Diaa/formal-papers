/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Cdf

import PaperLib.Probability.Independence.BorelCantelli
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Quantile

/-!
# Monotone and Masked Order-Statistic Cutpoints

Monotone and missing-data-masked order-statistic cutpoints on real sequences and their almost-sure
CDF convergence theory under pairwise independence, all proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.maskedCutpoint`: maximal observed `z i` over `i < n` (`r i = false`)
  satisfying `y i ≤ x` or attaining the observed sample minimum of `y` (defaulting to `0` when all
  indices `i < n` are masked).
- `PaperLib.ProbabilityTheory.monotoneCutpoint`: unmasked specialization of
  `PaperLib.ProbabilityTheory.maskedCutpoint` with `r _ = false`.

## Main results

- `PaperLib.ProbabilityTheory.maskedCutpoint_eq_sSup_of_exists_le`,
  `PaperLib.ProbabilityTheory.monotoneCutpoint_eq_sSup_of_exists_le`,
  `PaperLib.ProbabilityTheory.maskedCutpoint_mono_nat`,
  `PaperLib.ProbabilityTheory.monotone_maskedCutpoint`,
  `PaperLib.ProbabilityTheory.measurable_maskedCutpoint_fun`,
  `PaperLib.ProbabilityTheory.measurable_maskedCutpoint`,
  `PaperLib.ProbabilityTheory.measurable_monotoneCutpoint_fun`,
  `PaperLib.ProbabilityTheory.measurable_monotoneCutpoint`: sublevel supremum reductions, pointwise
  bounds, horizon and threshold monotonicity, and Borel measurability.
- `PaperLib.ProbabilityTheory.tendsto_cdf_maskedCutpoint_ae_of_pos`,
  `PaperLib.ProbabilityTheory.tendsto_cdf_maskedCutpoint_ae_of_strictMono`,
  `PaperLib.ProbabilityTheory.tendsto_cdf_monotoneCutpoint_ae_of_pos`,
  `PaperLib.ProbabilityTheory.tendsto_cdf_monotoneCutpoint_ae_of_strictMono`: almost-sure
  convergence of `cdf μ (cutpoint Z (h ∘ Z) n x)` to `cdf (μ.map h) x` under pairwise
  independence and an atomless marginal law.
- `PaperLib.ProbabilityTheory.tendsto_cdf_monotoneCutpoint_gaussianReal_indicator_ae`,
  `PaperLib.ProbabilityTheory.exists_monotone_cutpoint_bottom_atom_ne`: explicit Gaussian
  bottom-atom sharpness witness showing positivity of `cdf (μ.map h) x` cannot be dropped for
  non-strictly monotone `h`.
- `PaperLib.ProbabilityTheory.measure_Ioc_inter_false_pos_of_absolutelyContinuous`,
  `PaperLib.ProbabilityTheory.absolutelyContinuous_map_restrict_of_condIndepFun`,
  `PaperLib.ProbabilityTheory.absolutelyContinuous_map_restrict_of_condIndepFun_condDistrib`,
  `PaperLib.ProbabilityTheory.tendsto_cdf_maskedCutpoint_ae_of_mar_pos`,
  `PaperLib.ProbabilityTheory.tendsto_cdf_maskedCutpoint_ae_of_mar_strictMono`: Missing-At-Random
  (MAR) conditional-independence bridges delivering observed-interval positivity and cutpoint
  convergence.

## References

- D. B. Rubin, *Inference and missing data*, Biometrika **63** (1976), 581–592,
  `doi:10.1093/biomet/63.3.581`.
- R. J. A. Little and D. B. Rubin, *Statistical Analysis with Missing Data*, John Wiley & Sons,
  2002, `doi:10.1002/9781119013563`.
- H. A. David and H. N. Nagaraja, *Order Statistics*, John Wiley & Sons, 2003,
  `doi:10.1002/0471722162`.

## Tags

order statistics, cutpoint, missing at random, Borel–Cantelli, cumulative distribution function
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### Cutpoint definitions and elementary properties -/

section CutpointBasic

/-- Masked order-statistic cutpoint at horizon `n` and threshold `x` for sequences `z`, `y` and
Boolean missingness mask `r` (`false` marks observed samples). -/
noncomputable def maskedCutpoint (z y : ℕ → ℝ) (r : ℕ → Bool) (n : ℕ) (x : ℝ) : ℝ :=
  sSup (z '' {i : ℕ | i < n ∧ r i = false ∧ (y i ≤ x ∨ ∀ k < n, r k = false → y i ≤ y k)})

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.maskedCutpoint`. -/
theorem maskedCutpoint_def (z y : ℕ → ℝ) (r : ℕ → Bool) (n : ℕ) (x : ℝ) :
    maskedCutpoint z y r n x = sSup (z '' {i : ℕ | i < n ∧ r i = false ∧
      (y i ≤ x ∨ ∀ k < n, r k = false → y i ≤ y k)}) := by rfl

/-- Unmasked monotone order-statistic cutpoint at horizon `n` and threshold `x`. -/
noncomputable def monotoneCutpoint (z y : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  maskedCutpoint z y (fun _ ↦ false) n x

/-- Relation between `PaperLib.ProbabilityTheory.monotoneCutpoint` and
`PaperLib.ProbabilityTheory.maskedCutpoint`. -/
theorem monotoneCutpoint_eq_maskedCutpoint (z y : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    monotoneCutpoint z y n x = maskedCutpoint z y (fun _ ↦ false) n x := by rfl

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.monotoneCutpoint`. -/
theorem monotoneCutpoint_def (z y : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    monotoneCutpoint z y n x =
      sSup (z '' {i : ℕ | i < n ∧ (y i ≤ x ∨ ∀ k < n, y i ≤ y k)}) := by
  simp [monotoneCutpoint_eq_maskedCutpoint, maskedCutpoint_def]

/-- At horizon `0`, `maskedCutpoint` vanishes. -/
@[simp] theorem maskedCutpoint_zero (z y : ℕ → ℝ) (r : ℕ → Bool) (x : ℝ) :
    maskedCutpoint z y r 0 x = 0 := by simp [maskedCutpoint_def]

/-- At horizon `0`, `monotoneCutpoint` vanishes. -/
@[simp] theorem monotoneCutpoint_zero (z y : ℕ → ℝ) (x : ℝ) :
    monotoneCutpoint z y 0 x = 0 := by simp [monotoneCutpoint_eq_maskedCutpoint]

/-- If every index `i < n` is masked (`r i = true`), then `maskedCutpoint` vanishes. -/
theorem maskedCutpoint_eq_zero_of_forall_true (z y : ℕ → ℝ) {r : ℕ → Bool} {n : ℕ}
    (hr : ∀ i < n, r i = true) (x : ℝ) : maskedCutpoint z y r n x = 0 := by
  rw [maskedCutpoint_def, show {i : ℕ | i < n ∧ r i = false ∧
      (y i ≤ x ∨ ∀ k < n, r k = false → y i ≤ y k)} = ∅ by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hi hf ↦ (Bool.false_ne_true (hf.symm.trans (hr i hi))).elim,
    Set.image_empty, Real.sSup_empty]

private lemma cutpointSet_eq_sublevel_of_exists {y : ℕ → ℝ} {r : ℕ → Bool} {n : ℕ} {x : ℝ}
    (hex : ∃ i < n, r i = false ∧ y i ≤ x) :
    {i : ℕ | i < n ∧ r i = false ∧ (y i ≤ x ∨ ∀ k < n, r k = false → y i ≤ y k)} =
      {i : ℕ | i < n ∧ r i = false ∧ y i ≤ x} := by
  ext i
  refine ⟨fun ⟨hi, hr, h⟩ ↦ ⟨hi, hr, h.elim id fun hmin ↦
    let ⟨i₀, hi₀, hr₀, hy₀⟩ := hex; (hmin i₀ hi₀ hr₀).trans hy₀⟩,
    fun ⟨hi, hr, h⟩ ↦ ⟨hi, hr, Or.inl h⟩⟩

private lemma cutpointSet_nonempty_of_exists_false (y : ℕ → ℝ) {r : ℕ → Bool} {n : ℕ} (x : ℝ)
    (hex : ∃ i < n, r i = false) :
    {i : ℕ | i < n ∧ r i = false ∧ (y i ≤ x ∨ ∀ k < n, r k = false → y i ≤ y k)}.Nonempty := by
  classical
  rcases hex with ⟨i, hi, hri⟩
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image ((Finset.range n).filter fun j ↦ r j = false) y
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hri⟩⟩
  rw [Finset.mem_filter, Finset.mem_range] at hi₀
  exact ⟨i₀, hi₀.1, hi₀.2, Or.inr fun k hk hrk ↦
    hmin k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hrk⟩)⟩

private lemma cutpointSet_finite (y : ℕ → ℝ) (r : ℕ → Bool) (n : ℕ) (x : ℝ) :
    {i : ℕ | i < n ∧ r i = false ∧ (y i ≤ x ∨ ∀ k < n, r k = false → y i ≤ y k)}.Finite :=
  (Set.finite_lt_nat n).subset fun _ hi ↦ hi.1

/-- Sublevel supremum representation of `maskedCutpoint` when `∃ i < n, r i = false ∧ y i ≤ x`.
-/
theorem maskedCutpoint_eq_sSup_of_exists_le (z y : ℕ → ℝ) (r : ℕ → Bool) {n : ℕ} {x : ℝ}
    (hex : ∃ i < n, r i = false ∧ y i ≤ x) :
    maskedCutpoint z y r n x = sSup (z '' {i : ℕ | i < n ∧ r i = false ∧ y i ≤ x}) := by
  rw [maskedCutpoint_def, cutpointSet_eq_sublevel_of_exists hex]

/-- Sublevel supremum representation of `monotoneCutpoint` when `∃ i < n, y i ≤ x`. -/
theorem monotoneCutpoint_eq_sSup_of_exists_le (z y : ℕ → ℝ) {n : ℕ} {x : ℝ}
    (hex : ∃ i < n, y i ≤ x) :
    monotoneCutpoint z y n x = sSup (z '' {i : ℕ | i < n ∧ y i ≤ x}) := by
  rcases hex with ⟨i, hi, hy⟩
  rw [monotoneCutpoint_eq_maskedCutpoint,
    maskedCutpoint_eq_sSup_of_exists_le z y (fun _ ↦ false) ⟨i, hi, rfl, hy⟩]; simp

/-- Lower bound: every observed index `i < n` with `y i ≤ x` satisfies `z i ≤ maskedCutpoint`. -/
theorem le_maskedCutpoint_of_le {z y : ℕ → ℝ} {r : ℕ → Bool} {n i : ℕ} {x : ℝ}
    (hi : i < n) (hr : r i = false) (hy : y i ≤ x) : z i ≤ maskedCutpoint z y r n x := by
  rw [maskedCutpoint_def]
  exact le_csSup ((cutpointSet_finite y r n x).image z).bddAbove ⟨i, ⟨hi, hr, Or.inl hy⟩, rfl⟩

/-- Lower bound: every index `i < n` with `y i ≤ x` satisfies `z i ≤ monotoneCutpoint`. -/
theorem le_monotoneCutpoint_of_le {z y : ℕ → ℝ} {n i : ℕ} {x : ℝ} (hi : i < n) (hy : y i ≤ x) :
    z i ≤ monotoneCutpoint z y n x := le_maskedCutpoint_of_le hi rfl hy

/-- Upper bound for `maskedCutpoint` when all observed indices `i < n` with `y i ≤ x` satisfy
`z i ≤ c` and at least one such index exists. -/
theorem maskedCutpoint_le_of_exists_le {z y : ℕ → ℝ} {r : ℕ → Bool} {n : ℕ} {x c : ℝ}
    (hex : ∃ i < n, r i = false ∧ y i ≤ x) (hle : ∀ i < n, r i = false → y i ≤ x → z i ≤ c) :
    maskedCutpoint z y r n x ≤ c := by
  rw [maskedCutpoint_eq_sSup_of_exists_le z y r hex]; rcases hex with ⟨i₀, hi₀, hr₀, hy₀⟩
  exact csSup_le ⟨z i₀, i₀, ⟨hi₀, hr₀, hy₀⟩, rfl⟩ fun _ ⟨i, ⟨hi, hr, hy⟩, hEq⟩ ↦
    hEq ▸ hle i hi hr hy

/-- Upper bound for `monotoneCutpoint` when `∃ i < n, y i ≤ x` and all such indices have
`z i ≤ c`. -/
theorem monotoneCutpoint_le_of_exists_le {z y : ℕ → ℝ} {n : ℕ} {x c : ℝ}
    (hex : ∃ i < n, y i ≤ x) (hle : ∀ i < n, y i ≤ x → z i ≤ c) :
    monotoneCutpoint z y n x ≤ c :=
  let ⟨i, hi, hy⟩ := hex
  maskedCutpoint_le_of_exists_le ⟨i, hi, rfl, hy⟩ fun j hj _ ↦ hle j hj

/-- Sample-size monotonicity of `maskedCutpoint` when `{i < m | r i = false ∧ y i ≤ x}` is
nonempty. -/
theorem maskedCutpoint_mono_nat {z y : ℕ → ℝ} {r : ℕ → Bool} {m n : ℕ} {x : ℝ}
    (hmn : m ≤ n) (hex : ∃ i < m, r i = false ∧ y i ≤ x) :
    maskedCutpoint z y r m x ≤ maskedCutpoint z y r n x :=
  maskedCutpoint_le_of_exists_le hex fun i hi hri hyi ↦
    le_maskedCutpoint_of_le (i := i) (lt_of_lt_of_le hi hmn) hri hyi

/-- Sample-size monotonicity for `monotoneCutpoint` when `{i < m | y i ≤ x}` is nonempty. -/
theorem monotoneCutpoint_mono_nat {z y : ℕ → ℝ} {m n : ℕ} {x : ℝ}
    (hmn : m ≤ n) (hex : ∃ i < m, y i ≤ x) :
    monotoneCutpoint z y m x ≤ monotoneCutpoint z y n x :=
  let ⟨i, hi, hy⟩ := hex; maskedCutpoint_mono_nat hmn ⟨i, hi, rfl, hy⟩

/-- Threshold monotonicity: `x ↦ maskedCutpoint z y r n x` is monotone nondecreasing on `ℝ`. -/
theorem monotone_maskedCutpoint (z y : ℕ → ℝ) (r : ℕ → Bool) (n : ℕ) :
    Monotone (maskedCutpoint z y r n) := by
  intro x₁ x₂ hx; by_cases hex : ∃ i < n, r i = false
  · rw [maskedCutpoint_def, maskedCutpoint_def]
    exact csSup_le_csSup ((cutpointSet_finite y r n x₂).image z).bddAbove
      ((cutpointSet_nonempty_of_exists_false y x₁ hex).image z) fun _ ⟨i, ⟨hi, hr, hcd⟩, hEq⟩ ↦
      ⟨i, ⟨hi, hr, hcd.elim (fun hy ↦ Or.inl (hy.trans hx)) Or.inr⟩, hEq⟩
  · push Not at hex; simp [maskedCutpoint_eq_zero_of_forall_true z y fun i hi ↦
      Bool.eq_true_of_not_eq_false (hex i hi)]

/-- Threshold monotonicity: `x ↦ monotoneCutpoint z y n x` is monotone nondecreasing on `ℝ`. -/
theorem monotone_monotoneCutpoint (z y : ℕ → ℝ) (n : ℕ) :
    Monotone (monotoneCutpoint z y n) := monotone_maskedCutpoint z y (fun _ ↦ false) n

/-- Borel measurability of `maskedCutpoint` on an arbitrary measurable space `(Ω, mΩ)`. -/
@[fun_prop]
theorem measurable_maskedCutpoint_fun {Ω : Type*} [MeasurableSpace Ω]
    {Z Y : ℕ → Ω → ℝ} {R : ℕ → Ω → Bool} {n : ℕ} (hZ : ∀ i < n, Measurable (Z i))
    (hY : ∀ i < n, Measurable (Y i)) (hR : ∀ i < n, Measurable (R i)) (x : ℝ) :
    Measurable fun ω ↦
      maskedCutpoint (fun i ↦ Z i ω) (fun i ↦ Y i ω) (fun i ↦ R i ω) n x := by
  classical
  refine measurable_of_Iic fun c ↦ ?_
  -- Step 1: Express the active-index predicate `cond i ω` as a finite Boolean combination.
  let cond (i : ℕ) (ω : Ω) : Prop :=
    R i ω = false ∧ (Y i ω ≤ x ∨ ∀ k ∈ Finset.range n, R k ω = false → Y i ω ≤ Y k ω)
  have hcond : ∀ i ∈ Finset.range n, MeasurableSet {ω | cond i ω} := fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    have hset : {ω | ∀ k ∈ Finset.range n, R k ω = false → Y i ω ≤ Y k ω} =
        ⋂ k ∈ Finset.range n, ({ω | R k ω = false}ᶜ ∪ {ω | Y i ω ≤ Y k ω}) := by
      ext ω; simp [imp_iff_not_or]
    exact ((measurableSet_singleton false).preimage (hR i hi')).inter
      ((measurableSet_Iic.preimage (hY i hi')).union <| hset ▸ Finset.measurableSet_biInter _
        fun k hk ↦ ((measurableSet_singleton false).preimage
          (hR k (Finset.mem_range.mp hk))).compl.union
          (measurableSet_le (hY i hi') (hY k (Finset.mem_range.mp hk))))
  -- Step 2: Decompose the `≤ c` sublevel preimage into empty-mask and observed-mask events.
  let E_empty : Set Ω := ⋂ i ∈ Finset.range n, {ω | R i ω = true}
  let E_obs : Set Ω := ⋃ i ∈ Finset.range n, {ω | R i ω = false}
  let E_le : Set Ω := ⋂ i ∈ Finset.range n, ({ω | cond i ω}ᶜ ∪ {ω | Z i ω ≤ c})
  have hpre : ((fun ω ↦ maskedCutpoint (fun i ↦ Z i ω) (fun i ↦ Y i ω)
        (fun i ↦ R i ω) n x) ⁻¹' Iic c) = (if 0 ≤ c then E_empty else ∅) ∪ (E_obs ∩ E_le) := by
    ext ω; by_cases hex : ∃ i < n, R i ω = false
    · rcases hex with ⟨i₀, hi₀, hri₀⟩
      have hobs : ω ∈ E_obs := Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_range.mpr hi₀, hri₀⟩
      have hnot : ω ∉ E_empty := fun h ↦ Bool.false_ne_true
        (hri₀.symm.trans (Set.mem_iInter₂.mp h i₀ (Finset.mem_range.mpr hi₀)))
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff,
        show ω ∉ (if 0 ≤ c then E_empty else ∅) by split_ifs <;> simp [hnot],
        false_or, hobs, true_and]
      rw [maskedCutpoint_def, csSup_le_iff
        ((cutpointSet_finite (fun i ↦ Y i ω) (fun i ↦ R i ω) n x).image _).bddAbove
        ((cutpointSet_nonempty_of_exists_false (fun i ↦ Y i ω) x ⟨i₀, hi₀, hri₀⟩).image _)]
      simp only [E_le, Set.mem_iInter, Finset.mem_range, Set.mem_union, Set.mem_compl_iff,
        Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp]
      refine ⟨fun h i hi ↦ if hci : cond i ω then Or.inr (h (Z i ω) i hi hci.1
          (hci.2.imp id fun hm k hk ↦ hm k (Finset.mem_range.mpr hk)) rfl) else Or.inl hci,
        fun h _ i hi hr hcd hEq ↦ hEq ▸ (h i hi).elim (fun hnc ↦ False.elim
          (hnc ⟨hr, hcd.imp id fun hm k hk ↦ hm k (Finset.mem_range.mp hk)⟩)) id⟩
    · push Not at hex
      have htrue : ∀ i < n, R i ω = true := fun i hi ↦ Bool.eq_true_of_not_eq_false (hex i hi)
      have hno : ω ∉ E_obs := fun h ↦ let ⟨i, hi, hri⟩ := Set.mem_iUnion₂.mp h
        Bool.false_ne_true (hri.symm.trans (htrue i (Finset.mem_range.mp hi)))
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, hno, false_and,
        or_false, maskedCutpoint_eq_zero_of_forall_true (fun i ↦ Z i ω) (fun i ↦ Y i ω) htrue x]
      by_cases hc : 0 ≤ c
      · simp only [hc, ↓reduceIte, E_empty, Set.mem_iInter, Finset.mem_range,
          Set.mem_ofPred_eq, true_iff]
        exact htrue
      · simp [hc]
  -- Step 3: Conclude measurability from the finite Boolean decomposition.
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact Finset.measurableSet_biInter _ fun i hi ↦
        (measurableSet_singleton true).preimage (hR i (Finset.mem_range.mp hi))
    · exact MeasurableSet.empty
  · exact (Finset.measurableSet_biUnion _ fun i hi ↦
        (measurableSet_singleton false).preimage (hR i (Finset.mem_range.mp hi))).inter
      (Finset.measurableSet_biInter _ fun i hi ↦
        (hcond i hi).compl.union (measurableSet_Iic.preimage (hZ i (Finset.mem_range.mp hi))))

/-- Joint Borel measurability of `(z, y) ↦ maskedCutpoint z y r n x` on `(ℕ → ℝ) × (ℕ → ℝ)`. -/
@[fun_prop]
theorem measurable_maskedCutpoint (r : ℕ → Bool) (n : ℕ) (x : ℝ) :
    Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ maskedCutpoint p.1 p.2 r n x :=
  measurable_maskedCutpoint_fun (fun i _ ↦ (measurable_pi_apply i).comp measurable_fst)
    (fun i _ ↦ (measurable_pi_apply i).comp measurable_snd) (fun _ _ ↦ measurable_const) x

/-- Borel measurability of `monotoneCutpoint` on an arbitrary measurable space `(Ω, mΩ)`. -/
@[fun_prop]
theorem measurable_monotoneCutpoint_fun {Ω : Type*} [MeasurableSpace Ω]
    {Z Y : ℕ → Ω → ℝ} {n : ℕ} (hZ : ∀ i < n, Measurable (Z i)) (hY : ∀ i < n, Measurable (Y i))
    (x : ℝ) : Measurable fun ω ↦ monotoneCutpoint (fun i ↦ Z i ω) (fun i ↦ Y i ω) n x :=
  measurable_maskedCutpoint_fun hZ hY (fun _ _ ↦ measurable_const) x

/-- Joint Borel measurability of `(z, y) ↦ monotoneCutpoint z y n x` on `(ℕ → ℝ) × (ℕ → ℝ)`. -/
@[fun_prop]
theorem measurable_monotoneCutpoint (n : ℕ) (x : ℝ) :
    Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ monotoneCutpoint p.1 p.2 n x :=
  measurable_maskedCutpoint (fun _ ↦ false) n x

end CutpointBasic

/-! ### Pairwise Borel–Cantelli hitting and masked cutpoint convergence -/

section MaskedConvergence

private lemma ae_exists_mem_of_pairwise_indepFun {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → β}
    (hX : ∀ i, Measurable (X i)) (hident : ∀ i, P.map (X i) = P.map (X 0))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    {S : Set β} (hS : MeasurableSet S) (hpos : 0 < P (X 0 ⁻¹' S)) :
    ∀ᵐ ω ∂P, ∃ i : ℕ, X i ω ∈ S := by
  let E : ℕ → Set Ω := fun i ↦ X i ⁻¹' S
  have hE : ∀ i, MeasurableSet (E i) := fun i ↦ hS.preimage (hX i)
  have hlim := measure_limsup_eq_one_of_pairwise_indepSet hE
    (fun _ _ hij ↦ ((IndepFun_iff_Indep _ _ P).mp (hindep hij)).indepSet_of_measurableSet
      ⟨S, hS, rfl⟩ ⟨S, hS, rfl⟩) (by
    have hPE : ∀ i, P (E i) = P (E 0) := fun i ↦ by
      rw [show E i = X i ⁻¹' S from rfl, ← Measure.map_apply (hX i) hS, hident i,
        Measure.map_apply (hX 0) hS]
    simp_rw [hPE]; exact ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne')
  have hlim_meas : MeasurableSet (limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]; simp only [iInf_eq_iInter, iSup_eq_iUnion]
    exact MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hE _
  filter_upwards [ae_iff.mpr <| by
    change P (limsup E atTop)ᶜ = 0
    rw [measure_compl hlim_meas (measure_ne_top _ _), hlim, measure_univ, tsub_self]] with ω hω
  exact let ⟨i, _, hi⟩ := Filter.frequently_atTop.mp (Filter.mem_limsup_iff_frequently_mem.mp hω) 0
    ⟨i, hi⟩

private lemma ae_exists_Ioc_false {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ₁ : Measure ℝ} {Z₁ : ℕ → Ω → ℝ} {R : ℕ → Ω → Bool}
    (hZ : ∀ i, Measurable (Z₁ i)) (hR : ∀ i, Measurable (R i))
    (hident : ∀ i, P.map (fun ω ↦ (Z₁ i ω, R i ω)) = P.map (fun ω ↦ (Z₁ 0 ω, R 0 ω)))
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (Z₁ i ω, R i ω)) (fun ω ↦ (Z₁ j ω, R j ω)) P)
    (hobs : ∀ a b : ℝ, a < b → 0 < cdf μ₁ b - cdf μ₁ a →
      0 < P {ω | a < Z₁ 0 ω ∧ Z₁ 0 ω ≤ b ∧ R 0 ω = false})
    {a b : ℝ} (hab : a < b) (hdiff : 0 < cdf μ₁ b - cdf μ₁ a) :
    ∀ᵐ ω ∂P, ∃ i : ℕ, Z₁ i ω ∈ Ioc a b ∧ R i ω = false := by
  simpa [Set.mem_prod, Set.mem_singleton_iff] using
    ae_exists_mem_of_pairwise_indepFun (fun i ↦ (hZ i).prodMk (hR i)) hident hindep
      (measurableSet_Ioc.prod (measurableSet_singleton false))
      (by rw [show ((fun ω ↦ (Z₁ 0 ω, R 0 ω)) ⁻¹' (Ioc a b ×ˢ ({false} : Set Bool))) =
            {ω | a < Z₁ 0 ω ∧ Z₁ 0 ω ≤ b ∧ R 0 ω = false} by ext ω; simp [and_assoc]]
          exact hobs a b hab hdiff)

private lemma quantile_lt_quantile_of_lt (μ₁ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [NullSingletonClass μ₁] {u₁ u₂ : ℝ} (h0 : 0 < u₁) (h12 : u₁ < u₂) (h1 : u₂ < 1) :
    μ₁.quantile u₁ < μ₁.quantile u₂ ∧ 0 < cdf μ₁ (μ₁.quantile u₂) - cdf μ₁ (μ₁.quantile u₁) := by
  have hc1 := Measure.cdf_quantile_of_noAtoms μ₁ h0 (h12.trans h1)
  have hc2 := Measure.cdf_quantile_of_noAtoms μ₁ (h0.trans h12) h1
  refine ⟨lt_of_not_ge fun hle ↦ ?_, by rw [hc1, hc2]; linarith⟩
  have hcdf := (monotone_cdf μ₁) hle; rw [hc1, hc2] at hcdf; linarith

private lemma cdf_sSup_sublevel_eq {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [NullSingletonClass μ₁] {h : ℝ → ℝ} (hh : Monotone h) {x : ℝ}
    (hA_ne : ({z : ℝ | h z ≤ x}).Nonempty) (hbdd : BddAbove {z : ℝ | h z ≤ x}) :
    Iio (sSup {z : ℝ | h z ≤ x}) ⊆ {z : ℝ | h z ≤ x} ∧
      cdf μ₁ (sSup {z : ℝ | h z ≤ x}) = cdf (μ₁.map h) x := by
  let A : Set ℝ := {z : ℝ | h z ≤ x}; let s : ℝ := sSup A
  have hIio : Iio s ⊆ A := fun _ hw ↦
    let ⟨_, ha, hwa⟩ := exists_lt_of_lt_csSup hA_ne hw; (hh hwa.le).trans ha
  have hmeas_eq : μ₁ (Iic s) = μ₁ A := le_antisymm (by
    calc μ₁ (Iic s) = μ₁ (Iio s ∪ {s}) := by
            rw [show Iio s ∪ {s} = Iic s by ext w; simp [le_iff_lt_or_eq]]
      _ ≤ μ₁ (Iio s) + μ₁ {s} := measure_union_le _ _
      _ = μ₁ (Iio s) := by simp [measure_singleton]
      _ ≤ μ₁ A := measure_mono hIio) (measure_mono fun _ hw ↦ le_csSup hbdd hw)
  refine ⟨hIio, ?_⟩
  rw [cdf_eq_real, measureReal_def, hmeas_eq, ← measureReal_def]
  exact (Measure.cdf_map μ₁ h hh.measurable.aemeasurable x).symm

/-- Almost-sure convergence of `cdf μ₁ (maskedCutpoint Z₁ (h ∘ Z₁) R n x)` to `cdf (μ₁.map h) x`
for pairwise independent identically distributed masked pairs `(Z₁ i, R i)` with atomless marginal
law `μ₁`, monotone `h`, threshold `0 < cdf (μ₁.map h) x`, and strict positivity on observed
intervals `Ioc a b` of positive `μ₁`-measure. -/
theorem tendsto_cdf_maskedCutpoint_ae_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁] [NullSingletonClass μ₁]
    {Z₁ : ℕ → Ω → ℝ} {R : ℕ → Ω → Bool} (hZ : ∀ i, Measurable (Z₁ i)) (hR : ∀ i, Measurable (R i))
    (hident : ∀ i, P.map (fun ω ↦ (Z₁ i ω, R i ω)) = P.map (fun ω ↦ (Z₁ 0 ω, R 0 ω)))
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (Z₁ i ω, R i ω)) (fun ω ↦ (Z₁ j ω, R j ω)) P)
    (hobs : ∀ a b : ℝ, a < b → 0 < cdf μ₁ b - cdf μ₁ a →
      0 < P {ω | a < Z₁ 0 ω ∧ Z₁ 0 ω ≤ b ∧ R 0 ω = false}) {h : ℝ → ℝ} (hh : Monotone h)
    {x : ℝ} (hx : 0 < cdf (μ₁.map h) x) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ cdf μ₁
      (maskedCutpoint (fun i ↦ Z₁ i ω) (fun i ↦ h (Z₁ i ω)) (fun i ↦ R i ω) n x))
      atTop (𝓝 (cdf (μ₁.map h) x)) := by
  -- Step 1: Build quantile neighborhoods `(a k, b k]` inside `{z | h z ≤ x}` approaching `F`.
  let F : ℝ := cdf (μ₁.map h) x; have hF_le : F ≤ 1 := cdf_le_one _ _
  let A : Set ℝ := {z : ℝ | h z ≤ x}
  have hA_cdf : μ₁.real A = F := (Measure.cdf_map μ₁ h hh.measurable.aemeasurable x).symm
  have h_upper : ∀ k : ℕ, ∃ a b : ℝ, a < b ∧ 0 < cdf μ₁ b - cdf μ₁ a ∧
      ∀ z ∈ Ioc a b, h z ≤ x ∧ F - 1 / ((k : ℝ) + 1) < cdf μ₁ z := fun k ↦ by
    let tk : ℝ := F - 1 / ((k : ℝ) + 1)
    let u₁ : ℝ := (max 0 tk + F) / 2; let u₂ : ℝ := (max 0 tk + 3 * F) / 4
    have hm : max 0 tk < F := max_lt hx (sub_lt_self F (by positivity))
    have hu1 : 0 < u₁ := by dsimp [u₁]; linarith [le_max_left 0 tk]
    have hu12 : u₁ < u₂ := by dsimp [u₁, u₂]; linarith
    have hu2 : u₂ < F := by dsimp [u₂]; linarith
    obtain ⟨hab, hdiff⟩ := quantile_lt_quantile_of_lt μ₁ hu1 hu12 (hu2.trans_le hF_le)
    refine ⟨μ₁.quantile u₁, μ₁.quantile u₂, hab, hdiff, fun z hz ↦ ⟨?_, ?_⟩⟩
    · by_cases hbdd : BddAbove A
      · rcases cdf_sSup_sublevel_eq (μ₁ := μ₁) hh ((Set.nonempty_iff_ne_empty (s := A)).mpr
            fun he ↦ by linarith [show F = 0 by rw [← hA_cdf, he, measureReal_empty]]) hbdd with
          ⟨hIio, hcdf_s⟩
        exact hIio (lt_of_le_of_lt hz.2 <| lt_of_not_ge fun hle ↦ by
          have hcdf := (monotone_cdf μ₁) hle
          rw [Measure.cdf_quantile_of_noAtoms μ₁ (hu1.trans hu12) (hu2.trans_le hF_le),
            hcdf_s] at hcdf; linarith)
      · rw [not_bddAbove_iff] at hbdd; rcases hbdd z with ⟨a, ha, hza⟩; exact (hh hza.le).trans ha
    · exact lt_of_lt_of_le (by dsimp [u₁]; linarith [le_max_right 0 tk])
        ((Measure.cdf_quantile_of_noAtoms μ₁ hu1
          (hu12.trans (hu2.trans_le hF_le))).symm.trans_le ((monotone_cdf μ₁) hz.1.le))
  -- Step 2: Intersect the Borel–Cantelli hitting events across all `k : ℕ`.
  choose a b hab hdiff hsub using h_upper
  filter_upwards [ae_all_iff.mpr fun k ↦
    ae_exists_Ioc_false hZ hR hident hindep hobs (hab k) (hdiff k)] with ω hω
  rcases hω 0 with ⟨i₀, hi₀_mem, hi₀_r⟩
  -- Step 3: Sandwich `cdf μ₁ (maskedCutpoint ...)` between `F - (k + 1)⁻¹` and `F`.
  have hup : ∀ n > i₀, cdf μ₁ (maskedCutpoint (fun i ↦ Z₁ i ω) (fun i ↦ h (Z₁ i ω))
      (fun i ↦ R i ω) n x) ≤ F := fun n hn ↦ by
    by_cases hbdd : BddAbove A
    · rcases cdf_sSup_sublevel_eq (μ₁ := μ₁) hh ⟨Z₁ i₀ ω, (hsub 0 _ hi₀_mem).1⟩ hbdd with
        ⟨_, hcdf_s⟩
      exact ((monotone_cdf μ₁) (maskedCutpoint_le_of_exists_le
        ⟨i₀, hn, hi₀_r, (hsub 0 _ hi₀_mem).1⟩ fun _ _ _ hih ↦ le_csSup hbdd hih)).trans_eq hcdf_s
    · have hA_univ : A = Set.univ := Set.eq_univ_iff_forall.mpr fun w ↦
        let ⟨z, hz, hwz⟩ := not_bddAbove_iff.mp hbdd w; (hh hwz.le).trans hz
      rw [show F = 1 by rw [← hA_cdf, hA_univ, measureReal_def, measure_univ, ENNReal.toReal_one]]
      exact cdf_le_one μ₁ _
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; rcases hω k with ⟨i_k, hik_mem, hik_r⟩
  refine ⟨max i₀ i_k + 1, fun n hn ↦ ?_⟩
  have := hup n (lt_of_le_of_lt (le_max_left i₀ i_k) hn)
  have := lt_of_lt_of_le (hsub k (Z₁ i_k ω) hik_mem).2 ((monotone_cdf μ₁)
    (le_maskedCutpoint_of_le (z := fun i ↦ Z₁ i ω) (y := fun i ↦ h (Z₁ i ω))
      (r := fun i ↦ R i ω) (lt_of_le_of_lt (le_max_right i₀ i_k) hn) hik_r
      (hsub k _ hik_mem).1))
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Global almost-sure convergence of `cdf μ₁ (maskedCutpoint Z₁ (h ∘ Z₁) R n x)` to
`cdf (μ₁.map h) x` at every `x : ℝ` when `h` is strictly monotone. -/
theorem tendsto_cdf_maskedCutpoint_ae_of_strictMono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁] [NullSingletonClass μ₁]
    {Z₁ : ℕ → Ω → ℝ} {R : ℕ → Ω → Bool} (hZ : ∀ i, Measurable (Z₁ i)) (hR : ∀ i, Measurable (R i))
    (hmapZ : P.map (Z₁ 0) = μ₁)
    (hident : ∀ i, P.map (fun ω ↦ (Z₁ i ω, R i ω)) = P.map (fun ω ↦ (Z₁ 0 ω, R 0 ω)))
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (Z₁ i ω, R i ω)) (fun ω ↦ (Z₁ j ω, R j ω)) P)
    (hobs : ∀ a b : ℝ, a < b → 0 < cdf μ₁ b - cdf μ₁ a →
      0 < P {ω | a < Z₁ 0 ω ∧ Z₁ 0 ω ≤ b ∧ R 0 ω = false}) {h : ℝ → ℝ} (hh : StrictMono h)
    (x : ℝ) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ cdf μ₁
      (maskedCutpoint (fun i ↦ Z₁ i ω) (fun i ↦ h (Z₁ i ω)) (fun i ↦ R i ω) n x))
      atTop (𝓝 (cdf (μ₁.map h) x)) := by
  rcases eq_or_lt_of_le (cdf_nonneg (μ₁.map h) x) with h0 | hpos
  · -- Step 1: In the zero-mass regime `cdf (μ₁.map h) x = 0`, all `h (Z₁ i ω) > x` a.s.
    have hae_gt : ∀ᵐ ω ∂P, ∀ i : ℕ, x < h (Z₁ i ω) := ae_all_iff.mpr fun i ↦ ae_iff.mpr <| by
      have hmapZi : P.map (Z₁ i) = μ₁ := by
        rw [← hmapZ, show Z₁ i = Prod.fst ∘ fun ω ↦ (Z₁ i ω, R i ω) from rfl,
          show Z₁ 0 = Prod.fst ∘ fun ω ↦ (Z₁ 0 ω, R 0 ω) from rfl,
          ← Measure.map_map measurable_fst ((hZ i).prodMk (hR i)),
          ← Measure.map_map measurable_fst ((hZ 0).prodMk (hR 0)), hident i]
      simp only [not_lt]; change P (Z₁ i ⁻¹' (h ⁻¹' Iic x)) = 0
      rw [← Measure.map_apply (hZ i) (measurableSet_Iic.preimage hh.monotone.measurable), hmapZi,
        ← Measure.map_apply hh.monotone.measurable measurableSet_Iic, ← measureReal_eq_zero_iff,
        ← cdf_eq_real]
      exact h0.symm
    -- Step 2: Hit arbitrarily small quantile intervals `(a k, b k]` with `cdf μ₁ (b k) → 0`.
    have h_int : ∀ k : ℕ, ∃ a b : ℝ, a < b ∧ 0 < cdf μ₁ b - cdf μ₁ a ∧
        cdf μ₁ b = 1 / ((k : ℝ) + 3) := fun k ↦ by
      obtain ⟨hab, hdiff⟩ := quantile_lt_quantile_of_lt μ₁ (u₁ := 1 / ((k : ℝ) + 4))
        (u₂ := 1 / ((k : ℝ) + 3)) (by positivity) (by gcongr; linarith)
        (by rw [div_lt_one (by positivity)]; linarith)
      exact ⟨_, _, hab, hdiff, Measure.cdf_quantile_of_noAtoms μ₁ (by positivity)
        (by rw [div_lt_one (by positivity)]; linarith)⟩
    choose a b hab hdiff hcdfb using h_int
    filter_upwards [hae_gt, ae_all_iff.mpr fun k ↦
      ae_exists_Ioc_false hZ hR hident hindep hobs (hab k) (hdiff k)] with ω hgt hhit
    -- Step 3: Strict monotonicity transfers the sample-minimum fallback bound `Z₁ i ≤ Z₁ jk`.
    rw [← h0, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; rcases hhit k with ⟨jk, hjk_mem, hjk_r⟩
    refine ⟨jk + 1, fun n hn ↦ ?_⟩
    have hcut_le :
        maskedCutpoint (fun i ↦ Z₁ i ω) (fun i ↦ h (Z₁ i ω)) (fun i ↦ R i ω) n x ≤ Z₁ jk ω := by
      rw [maskedCutpoint_def]
      refine csSup_le ((cutpointSet_nonempty_of_exists_false (fun i ↦ h (Z₁ i ω)) x
        (r := fun i ↦ R i ω) ⟨jk, hn, hjk_r⟩).image _) fun _ ⟨i, ⟨_, _, hcd⟩, hEq⟩ ↦ hEq ▸
        hcd.elim (fun hle ↦ False.elim ((not_le_of_gt (hgt i)) hle))
          fun hmin ↦ hh.le_iff_le.mp (hmin jk hn hjk_r)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (cdf_nonneg _ _)]
    calc cdf μ₁ (maskedCutpoint (fun i ↦ Z₁ i ω) (fun i ↦ h (Z₁ i ω)) (fun i ↦ R i ω) n x)
        ≤ cdf μ₁ (Z₁ jk ω) := (monotone_cdf μ₁) hcut_le
      _ ≤ cdf μ₁ (b k) := (monotone_cdf μ₁) hjk_mem.2
      _ = 1 / ((k : ℝ) + 3) := hcdfb k
      _ ≤ 1 / ((k : ℝ) + 1) := by gcongr; linarith
      _ < ε := hk
  · exact tendsto_cdf_maskedCutpoint_ae_of_pos hZ hR hident hindep hobs hh.monotone hpos

end MaskedConvergence

/-! ### Unmasked convergence and Gaussian bottom-atom sharpness -/

section UnmaskedConvergence

private lemma unmasked_pair_ident {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {Z : ℕ → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) (hmap : ∀ i, P.map (Z i) = μ) :
    ∀ i, P.map (fun ω ↦ (Z i ω, false)) = P.map (fun ω ↦ (Z 0 ω, false)) := fun i ↦ by
  have hm : Measurable (fun z : ℝ ↦ (z, false)) := measurable_id.prodMk measurable_const
  rw [show (fun ω ↦ (Z i ω, false)) = (fun z ↦ (z, false)) ∘ Z i from rfl,
    show (fun ω ↦ (Z 0 ω, false)) = (fun z ↦ (z, false)) ∘ Z 0 from rfl,
    ← Measure.map_map hm (hZ i), ← Measure.map_map hm (hZ 0), hmap i, hmap 0]

private lemma unmasked_obs_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {Z : ℕ → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) (hmap : ∀ i, P.map (Z i) = μ)
    [IsProbabilityMeasure μ] : ∀ a b : ℝ, a < b → 0 < cdf μ b - cdf μ a →
      0 < P {ω | a < Z 0 ω ∧ Z 0 ω ≤ b ∧ false = false} := fun a b _ hdiff ↦ by
  rw [show {ω | a < Z 0 ω ∧ Z 0 ω ≤ b ∧ false = false} = Z 0 ⁻¹' Ioc a b by ext ω; simp,
    ← Measure.map_apply (hZ 0) measurableSet_Ioc, hmap 0]
  exact (Measure.measure_Ioc_pos_iff_cdf_lt μ).mpr (sub_pos.mp hdiff)

/-- Almost-sure convergence of `cdf μ (monotoneCutpoint Z (h ∘ Z) n x)` to `cdf (μ.map h) x`
for pairwise independent identically distributed real observations `Z i` with atomless law `μ`,
monotone transformation `h`, and threshold `x` satisfying `0 < cdf (μ.map h) x`. -/
theorem tendsto_cdf_monotoneCutpoint_ae_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {Z : ℕ → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) (hmap : ∀ i, P.map (Z i) = μ)
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P) {h : ℝ → ℝ} (hh : Monotone h)
    {x : ℝ} (hx : 0 < cdf (μ.map h) x) : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      cdf μ (monotoneCutpoint (fun i ↦ Z i ω) (fun i ↦ h (Z i ω)) n x))
      atTop (𝓝 (cdf (μ.map h) x)) := by
  simpa [monotoneCutpoint_eq_maskedCutpoint] using tendsto_cdf_maskedCutpoint_ae_of_pos hZ
    (fun _ ↦ measurable_const) (unmasked_pair_ident hZ hmap) (fun _ _ hij ↦
      (hindep hij).comp (measurable_id.prodMk measurable_const)
        (measurable_id.prodMk measurable_const)) (unmasked_obs_pos hZ hmap) hh hx

/-- Global almost-sure convergence of `cdf μ (monotoneCutpoint Z (h ∘ Z) n x)` to
`cdf (μ.map h) x` for all `x : ℝ` when `h` is strictly monotone. -/
theorem tendsto_cdf_monotoneCutpoint_ae_of_strictMono {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {Z : ℕ → Ω → ℝ} (hZ : ∀ i, Measurable (Z i))
    (hmap : ∀ i, P.map (Z i) = μ) (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    {h : ℝ → ℝ} (hh : StrictMono h) (x : ℝ) : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      cdf μ (monotoneCutpoint (fun i ↦ Z i ω) (fun i ↦ h (Z i ω)) n x))
      atTop (𝓝 (cdf (μ.map h) x)) := by
  simpa [monotoneCutpoint_eq_maskedCutpoint] using tendsto_cdf_maskedCutpoint_ae_of_strictMono hZ
    (fun _ ↦ measurable_const) (hmap 0) (unmasked_pair_ident hZ hmap) (fun _ _ hij ↦
      (hindep hij).comp (measurable_id.prodMk measurable_const)
        (measurable_id.prodMk measurable_const)) (unmasked_obs_pos hZ hmap) hh x

/-- Explicit Gaussian bottom-atom witness: for `μ = gaussianReal 0 1`,
`h z := if 0 < z then 1 else 0`, and `x = -1`, `cdf (μ.map h) (-1) = 0`, whereas
`cdf μ (monotoneCutpoint ω (h ∘ ω) n (-1))` converges almost surely to `1 / 2` under
`Measure.infinitePi`. -/
theorem tendsto_cdf_monotoneCutpoint_gaussianReal_indicator_ae :
    let μ := gaussianReal 0 1; let h : ℝ → ℝ := fun z ↦ if 0 < z then 1 else 0
    cdf (μ.map h) (-1) = 0 ∧ ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n ↦ cdf μ (monotoneCutpoint ω (fun i ↦ h (ω i)) n (-1)))
        atTop (𝓝 (1 / 2 : ℝ)) := by
  intro μ h
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have h_nonneg : ∀ z : ℝ, 0 ≤ h z := fun z ↦ by dsimp [h]; split_ifs <;> norm_num
  refine ⟨by rw [Measure.cdf_map μ h (Measurable.ite measurableSet_Ioi measurable_const
      measurable_const).aemeasurable (-1), show h ⁻¹' Iic (-1) = ∅ by
      ext z; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [h_nonneg z], measureReal_empty], ?_⟩
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hae_hit : ∀ k : ℕ, ∀ᵐ ω ∂P, ∃ i : ℕ, ω i ∈ Ioc (-(1 / ((k : ℝ) + 1))) 0 := fun k ↦
    ae_exists_mem_of_pairwise_indepFun measurable_pi_apply
      (fun i ↦ by rw [Measure.infinitePi_map_eval (fun _ ↦ μ) i,
        Measure.infinitePi_map_eval (fun _ ↦ μ) 0])
      (fun _ _ hij ↦ (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ μ)).indepFun hij)
      measurableSet_Ioc <| by
        rw [← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioc,
          Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0]
        have hvol : 0 < volume (Ioc (-(1 / ((k : ℝ) + 1))) 0) := by
          rw [Real.volume_Ioc, ENNReal.ofReal_pos, sub_neg_eq_add, zero_add]; positivity
        by_contra h0; exact hvol.ne'
          ((gaussianReal_absolutelyContinuous' 0 one_ne_zero) (le_zero_iff.mp (not_lt.mp h0)))
  filter_upwards [ae_all_iff.mpr hae_hit] with ω hω
  rw [← TauCeti.Probability.cdf_gaussianReal_self 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  refine ((Measure.continuous_cdf_of_noAtoms μ).continuousAt.tendsto).comp ?_
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  rcases hω 0 with ⟨i₀, hi₀⟩; rcases hω k with ⟨i_k, hik⟩
  have h0_val : h (ω i₀) = 0 := ite_eq_right_iff.mpr fun hp ↦ False.elim ((not_lt.mpr hi₀.2) hp)
  have hk_val : h (ω i_k) = 0 := ite_eq_right_iff.mpr fun hp ↦ False.elim ((not_lt.mpr hik.2) hp)
  refine ⟨max i₀ i_k + 1, fun n hn ↦ ?_⟩
  have hcut_le : monotoneCutpoint ω (fun i ↦ h (ω i)) n (-1) ≤ 0 := by
    rw [monotoneCutpoint_eq_maskedCutpoint, maskedCutpoint_def]
    refine csSup_le ((cutpointSet_nonempty_of_exists_false (fun i ↦ h (ω i)) (-1)
      (r := fun _ ↦ false) ⟨i₀, lt_of_le_of_lt (le_max_left i₀ i_k) hn, rfl⟩).image ω)
      fun _ ⟨i, ⟨_, _, hcd⟩, hEq⟩ ↦ hEq ▸ hcd.elim
      (fun _ ↦ False.elim (by linarith [h_nonneg (ω i)])) fun hmin ↦ le_of_not_gt fun hp ↦ by
      have hi_le := hmin i₀ (lt_of_le_of_lt (le_max_left i₀ i_k) hn) rfl
      have : h (ω i) = 1 := ite_eq_left_iff.mpr fun hnp ↦ False.elim (hnp hp)
      linarith [h0_val]
  have hcut_ge : -(1 / ((k : ℝ) + 1)) < monotoneCutpoint ω (fun i ↦ h (ω i)) n (-1) :=
    hik.1.trans_le <| by
      rw [monotoneCutpoint_eq_maskedCutpoint, maskedCutpoint_def]
      exact le_csSup ((cutpointSet_finite (fun i ↦ h (ω i)) (fun _ ↦ false) n (-1)).image
        ω).bddAbove ⟨i_k, ⟨lt_of_le_of_lt (le_max_right i₀ i_k) hn, rfl,
        Or.inr fun j _ _ ↦ hk_val ▸ h_nonneg (ω j)⟩, rfl⟩
  rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Sharpness witness: there exist an atomless probability measure `μ`, a monotone function
`h : ℝ → ℝ`, and a point `x : ℝ` with `cdf (μ.map h) x = 0` such that the unmasked cutpoint CDF
converges almost surely under `Measure.infinitePi` to `1 / 2 ≠ cdf (μ.map h) x`. -/
theorem exists_monotone_cutpoint_bottom_atom_ne :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : NullSingletonClass μ)
      (h : ℝ → ℝ) (x : ℝ), Monotone h ∧ cdf (μ.map h) x = 0 ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
        Tendsto (fun n ↦ cdf μ (monotoneCutpoint ω (fun i ↦ h (ω i)) n x))
          atTop (𝓝 (1 / 2 : ℝ)) ∧ (1 / 2 : ℝ) ≠ cdf (μ.map h) x := by
  let μ := gaussianReal 0 1; let h : ℝ → ℝ := fun z ↦ if 0 < z then 1 else 0
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  rcases tendsto_cdf_monotoneCutpoint_gaussianReal_indicator_ae with ⟨hcdf0, hae⟩
  refine ⟨μ, inferInstance, inferInstance, h, -1, fun _ _ hab ↦ by
    dsimp [h]; split_ifs <;> linarith, hcdf0, ?_⟩
  filter_upwards [hae] with ω hω; exact ⟨hω, by rw [hcdf0]; norm_num⟩

end UnmaskedConvergence

/-! ### Missing-At-Random (MAR) conditional-independence bridges -/

section MarBridges

/-- Bridge from absolute continuity `μ₁ ≪ (P.restrict {ω | R ω = false}).map Z₁` to strict
positivity on observed half-open intervals `(a, b]` whenever `cdf μ₁ a < cdf μ₁ b`. -/
theorem measure_Ioc_inter_false_pos_of_absolutelyContinuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁] {Z₁ : Ω → ℝ} {R : Ω → Bool}
    (hZ₁ : Measurable Z₁) (hac : μ₁ ≪ (P.restrict {ω | R ω = false}).map Z₁)
    {a b : ℝ} (hdiff : 0 < cdf μ₁ b - cdf μ₁ a) :
    0 < P {ω | a < Z₁ ω ∧ Z₁ ω ≤ b ∧ R ω = false} := by
  have hIoc_pos := (Measure.measure_Ioc_pos_iff_cdf_lt μ₁).mpr (sub_pos.mp hdiff)
  rw [show {ω | a < Z₁ ω ∧ Z₁ ω ≤ b ∧ R ω = false} = Z₁ ⁻¹' Ioc a b ∩ {ω | R ω = false} by
      ext ω; simp [Set.mem_Ioc, and_assoc],
    ← Measure.restrict_apply (measurableSet_Ioc.preimage hZ₁),
    ← Measure.map_apply hZ₁ measurableSet_Ioc]
  exact lt_of_not_ge fun h0 ↦ hIoc_pos.ne' (hac (le_zero_iff.mp h0))

/-- MAR conditional-independence bridge: if `Z₁` and `R` are conditionally independent given an
auxiliary variable `Z₂` (`Z₁ ⟂ᵢ[Z₂, hZ₂; P] R`) and `P(R = false | Z₂) > 0` almost everywhere,
then `P.map Z₁ ≪ (P.restrict {ω | R ω = false}).map Z₁`. -/
theorem absolutelyContinuous_map_restrict_of_condIndepFun {Ω β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P]
    {Z₁ : Ω → ℝ} {Z₂ : Ω → β} {R : Ω → Bool} (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (hR : Measurable R) (hmar : Z₁ ⟂ᵢ[Z₂, hZ₂; P] R)
    (hpos : ∀ᵐ ω ∂P, 0 < (P⟦R ⁻¹' {false} | MeasurableSpace.comap Z₂ inferInstance⟧) ω) :
    P.map Z₁ ≪ (P.restrict {ω | R ω = false}).map Z₁ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
  have hinter0 : P (Z₁ ⁻¹' s ∩ R ⁻¹' {false}) = 0 := by
    have hmap := Measure.map_apply hZ₁ hs (μ := P.restrict {ω | R ω = false})
    rw [Measure.restrict_apply (hs.preimage hZ₁)] at hmap
    simpa [Set.preimage, Set.mem_singleton_iff] using hmap.symm.trans hzero
  have hcond_eq := (condIndepFun_iff_condExp_inter_preimage_eq_mul hZ₁ hR).mp hmar s {false} hs
    (measurableSet_singleton false)
  have hnn (A : Set Ω) : 0 ≤ᵐ[P] P⟦A | MeasurableSpace.comap Z₂ inferInstance⟧ :=
    condExp_nonneg (Eventually.of_forall fun ω ↦
      Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) ω)
  have h1 := hnn (Z₁ ⁻¹' s); have h2 := hnn (R ⁻¹' {false})
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (by
    filter_upwards [h1, h2] with ω a b; exact mul_nonneg a b)
    (integrable_condExp.congr hcond_eq)).mp (by
    rw [← integral_congr_ae hcond_eq, integral_condExp_indicator hZ₂
      ((hs.preimage hZ₁).inter ((measurableSet_singleton false).preimage hR)),
      measureReal_def, hinter0, ENNReal.toReal_zero])
  rw [Measure.map_apply hZ₁ hs, ← measureReal_eq_zero_iff,
    ← integral_condExp_indicator hZ₂ (hs.preimage hZ₁), integral_congr_ae (by
    filter_upwards [hae0, hpos] with ω hω hp; exact (mul_eq_zero.mp hω).resolve_right hp.ne')]
  simp only [integral_zero]

/-- MAR conditional-independence bridge stated in terms of `condDistrib R Z₂ P`. -/
theorem absolutelyContinuous_map_restrict_of_condIndepFun_condDistrib {Ω β : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    [IsFiniteMeasure P] {Z₁ : Ω → ℝ} {Z₂ : Ω → β} {R : Ω → Bool} (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (hR : Measurable R) (hmar : Z₁ ⟂ᵢ[Z₂, hZ₂; P] R)
    (hpos : ∀ᵐ z ∂(P.map Z₂), 0 < condDistrib R Z₂ P z {false}) :
    P.map Z₁ ≪ (P.restrict {ω | R ω = false}).map Z₁ := by
  refine absolutelyContinuous_map_restrict_of_condIndepFun hZ₁ hZ₂ hR hmar ?_
  filter_upwards [ae_of_ae_map hZ₂.aemeasurable hpos,
    condDistrib_ae_eq_condExp (μ := P) hZ₂ hR (measurableSet_singleton false)] with ω h1 h2
  rw [← h2]; exact ENNReal.toReal_pos h1.ne' (measure_ne_top _ _)

/-- MAR masked cutpoint convergence at thresholds `x` with `0 < cdf (μ₁.map h) x`. -/
theorem tendsto_cdf_maskedCutpoint_ae_of_mar_pos {Ω β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁] [NullSingletonClass μ₁] {Z₁ : ℕ → Ω → ℝ}
    {Z₂ : Ω → β} {R : ℕ → Ω → Bool} (hZ₁ : ∀ i, Measurable (Z₁ i)) (hZ₂ : Measurable Z₂)
    (hR : ∀ i, Measurable (R i)) (hmapZ : P.map (Z₁ 0) = μ₁)
    (hident : ∀ i, P.map (fun ω ↦ (Z₁ i ω, R i ω)) = P.map (fun ω ↦ (Z₁ 0 ω, R 0 ω)))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Z₁ i ω, R i ω)) (fun ω ↦ (Z₁ j ω, R j ω)) P)
    (hmar : Z₁ 0 ⟂ᵢ[Z₂, hZ₂; P] R 0)
    (hpos : ∀ᵐ ω ∂P, 0 < (P⟦R 0 ⁻¹' {false} | MeasurableSpace.comap Z₂ inferInstance⟧) ω)
    {h : ℝ → ℝ} (hh : Monotone h) {x : ℝ} (hx : 0 < cdf (μ₁.map h) x) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ cdf μ₁
        (maskedCutpoint (fun i ↦ Z₁ i ω) (fun i ↦ h (Z₁ i ω)) (fun i ↦ R i ω) n x))
      atTop (𝓝 (cdf (μ₁.map h) x)) :=
  tendsto_cdf_maskedCutpoint_ae_of_pos hZ₁ hR hident hindep (fun _ _ _ hdiff ↦
    measure_Ioc_inter_false_pos_of_absolutelyContinuous (hZ₁ 0)
      (hmapZ ▸ absolutelyContinuous_map_restrict_of_condIndepFun (hZ₁ 0) hZ₂ (hR 0) hmar hpos)
      hdiff) hh hx

/-- Global MAR masked cutpoint convergence at all thresholds `x : ℝ` when `h` is strictly
monotone. -/
theorem tendsto_cdf_maskedCutpoint_ae_of_mar_strictMono {Ω β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁] [NullSingletonClass μ₁] {Z₁ : ℕ → Ω → ℝ}
    {Z₂ : Ω → β} {R : ℕ → Ω → Bool} (hZ₁ : ∀ i, Measurable (Z₁ i)) (hZ₂ : Measurable Z₂)
    (hR : ∀ i, Measurable (R i)) (hmapZ : P.map (Z₁ 0) = μ₁)
    (hident : ∀ i, P.map (fun ω ↦ (Z₁ i ω, R i ω)) = P.map (fun ω ↦ (Z₁ 0 ω, R 0 ω)))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Z₁ i ω, R i ω)) (fun ω ↦ (Z₁ j ω, R j ω)) P)
    (hmar : Z₁ 0 ⟂ᵢ[Z₂, hZ₂; P] R 0)
    (hpos : ∀ᵐ ω ∂P, 0 < (P⟦R 0 ⁻¹' {false} | MeasurableSpace.comap Z₂ inferInstance⟧) ω)
    {h : ℝ → ℝ} (hh : StrictMono h) (x : ℝ) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ cdf μ₁
      (maskedCutpoint (fun i ↦ Z₁ i ω) (fun i ↦ h (Z₁ i ω)) (fun i ↦ R i ω) n x))
      atTop (𝓝 (cdf (μ₁.map h) x)) :=
  tendsto_cdf_maskedCutpoint_ae_of_strictMono hZ₁ hR hmapZ hident hindep (fun _ _ _ hdiff ↦
    measure_Ioc_inter_false_pos_of_absolutelyContinuous (hZ₁ 0)
      (hmapZ ▸ absolutelyContinuous_map_restrict_of_condIndepFun (hZ₁ 0) hZ₂ (hR 0) hmar hpos)
      hdiff) hh x

end MarBridges

end PaperLib.ProbabilityTheory
