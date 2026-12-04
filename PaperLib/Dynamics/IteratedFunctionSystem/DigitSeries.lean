module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.SequenceSpace.AchievementSet.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Card

/-!
# Digit-Series Self-Similar Sets and Multigeometric Achievement Sets

Metric, algebraic, and combinatorial theory of digit-series self-similar sets
$E(D, q) = \left\{\sum_{i=0}^\infty \sigma_i q^{i+1} : \sigma_i \in D\right\}$ and multigeometric
achievement sets on $\mathbb{R}$:

1. **Digit-series self-similar sets and finite partial-sum sets (`PaperLib.Dynamics`)**:
   `PaperLib.Dynamics.digitSeriesSet`, `PaperLib.Dynamics.finiteDigitSumSet`, left and right
   recursive partial-sum decompositions (`PaperLib.Dynamics.finiteDigitSumSet_succ`,
   `PaperLib.Dynamics.finiteDigitSumSet_succ_right`), and self-similar decomposition
   (`PaperLib.Dynamics.digitSeriesSet_eq_finiteDigitSumSet_add_scale`).
2. **Compactness, equivariance, and cardinality bounds (`PaperLib.Dynamics`)**:
   `PaperLib.Dynamics.isCompact_digitSeriesSet`, `PaperLib.Dynamics.nonempty_digitSeriesSet`,
   `PaperLib.Dynamics.vadd_digitSeriesSet`, `PaperLib.Dynamics.smul_digitSeriesSet`, and
   `PaperLib.Dynamics.card_finiteDigitSumSet_le`.
3. **Multigeometric achievement sets and residue-system Lebesgue measure (`PaperLib.Dynamics`)**:
   `PaperLib.Dynamics.achievementSet_multigeometric_eq_digitSeriesSet`, positive Lebesgue measure
   for integer digit sets containing a complete residue system modulo $n$
   (`PaperLib.Dynamics.one_le_volume_digitSeriesSet_of_completeResidue`,
   `PaperLib.Dynamics.volume_digitSeriesSet_pos_of_completeResidue`), and existence of a
   nonstandard coprime multigeometric digit set with positive Lebesgue measure
   (`PaperLib.Dynamics.exists_nonstandard_multigeometric_digitSeriesSet_pos_volume`).

## Main declarations

- `PaperLib.Dynamics.digitSeriesSet`, `PaperLib.Dynamics.digitSeriesSet_def`,
  `PaperLib.Dynamics.mem_digitSeriesSet_iff`, `PaperLib.Dynamics.finiteDigitSumSet`,
  `PaperLib.Dynamics.finiteDigitSumSet_def`, `PaperLib.Dynamics.mem_finiteDigitSumSet_iff`,
  `PaperLib.Dynamics.finiteDigitSumSet_zero`, `PaperLib.Dynamics.finiteDigitSumSet_succ`,
  `PaperLib.Dynamics.finiteDigitSumSet_succ_right`,
  `PaperLib.Dynamics.digitSeriesSet_eq_finiteDigitSumSet_add_scale`
- `PaperLib.Dynamics.isCompact_digitSeriesSet`, `PaperLib.Dynamics.nonempty_digitSeriesSet`,
  `PaperLib.Dynamics.vadd_digitSeriesSet`, `PaperLib.Dynamics.smul_digitSeriesSet`,
  `PaperLib.Dynamics.card_finiteDigitSumSet_le`
- `PaperLib.Dynamics.achievementSet_multigeometric_eq_digitSeriesSet`,
  `PaperLib.Dynamics.one_le_volume_digitSeriesSet_of_completeResidue`,
  `PaperLib.Dynamics.volume_digitSeriesSet_pos_of_completeResidue`,
  `PaperLib.Dynamics.exists_nonstandard_multigeometric_digitSeriesSet_pos_volume`

## Source correspondence

- `ifs_ds:sec:overview`: module overview
- `ifs_ds:def:digit-series-set`: `PaperLib.Dynamics.digitSeriesSet`,
  `PaperLib.Dynamics.finiteDigitSumSet`, and recursive partial-sum identities
- `ifs_ds:thm:self-similar-compact`:
  `PaperLib.Dynamics.digitSeriesSet_eq_finiteDigitSumSet_add_scale`,
  `PaperLib.Dynamics.isCompact_digitSeriesSet`, `PaperLib.Dynamics.nonempty_digitSeriesSet`,
  `PaperLib.Dynamics.vadd_digitSeriesSet`, `PaperLib.Dynamics.smul_digitSeriesSet`,
  `PaperLib.Dynamics.card_finiteDigitSumSet_le`
- `ifs_ds:thm:multigeometric`: `PaperLib.Dynamics.achievementSet_multigeometric_eq_digitSeriesSet`
- `ifs_ds:thm:complete-residue-measure`:
  `PaperLib.Dynamics.one_le_volume_digitSeriesSet_of_completeResidue`,
  `PaperLib.Dynamics.volume_digitSeriesSet_pos_of_completeResidue`
- `ifs_ds:thm:nonstandard-multigeometric`:
  `PaperLib.Dynamics.exists_nonstandard_multigeometric_digitSeriesSet_pos_volume`
-/

public section

open scoped Pointwise Topology

namespace PaperLib.Dynamics

section DigitSeries

/-- The digit-series self-similar set $E(D, q)$ consisting of all convergent series
$\sum_{i=0}^\infty \sigma_i q^{i+1}$ with digits $\sigma_i \in D$. -/
@[expose] def digitSeriesSet (D : Set ℝ) (q : ℝ) : Set ℝ :=
  {x | ∃ σ : ℕ → D, HasSum (fun i ↦ (σ i : ℝ) * q ^ (i + 1)) x}

/-- Definitional unfolding of `PaperLib.Dynamics.digitSeriesSet`. -/
lemma digitSeriesSet_def (D : Set ℝ) (q : ℝ) :
    digitSeriesSet D q = {x | ∃ σ : ℕ → D, HasSum (fun i ↦ (σ i : ℝ) * q ^ (i + 1)) x} :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.digitSeriesSet`. -/
@[grind =]
lemma mem_digitSeriesSet_iff (D : Set ℝ) (q x : ℝ) :
    x ∈ digitSeriesSet D q ↔ ∃ σ : ℕ → D, HasSum (fun i ↦ (σ i : ℝ) * q ^ (i + 1)) x :=
  Iff.rfl

/-- The finite $n$-digit partial-sum set $F_n(D, q)$ consisting of all sums
$\sum_{i=0}^{n-1} \sigma_i q^{i+1}$ with $\sigma_i \in D$. -/
@[expose] def finiteDigitSumSet (D : Set ℝ) (q : ℝ) (n : ℕ) : Set ℝ :=
  {x | ∃ σ : Fin n → D, ∑ i : Fin n, (σ i : ℝ) * q ^ ((i : ℕ) + 1) = x}

/-- Definitional unfolding of `PaperLib.Dynamics.finiteDigitSumSet`. -/
lemma finiteDigitSumSet_def (D : Set ℝ) (q : ℝ) (n : ℕ) :
    finiteDigitSumSet D q n =
      {x | ∃ σ : Fin n → D, ∑ i : Fin n, (σ i : ℝ) * q ^ ((i : ℕ) + 1) = x} :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.finiteDigitSumSet`. -/
@[grind =]
lemma mem_finiteDigitSumSet_iff (D : Set ℝ) (q : ℝ) (n : ℕ) (x : ℝ) :
    x ∈ finiteDigitSumSet D q n ↔
      ∃ σ : Fin n → D, ∑ i : Fin n, (σ i : ℝ) * q ^ ((i : ℕ) + 1) = x :=
  Iff.rfl

/-- The `0`-digit partial sum set `PaperLib.Dynamics.finiteDigitSumSet D q 0` is `{0}`. -/
@[simp]
theorem finiteDigitSumSet_zero (D : Set ℝ) (q : ℝ) :
    finiteDigitSumSet D q 0 = {0} := by
  ext x
  simp only [mem_finiteDigitSumSet_iff, Finset.univ_eq_empty, Finset.sum_empty,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨fun i ↦ Fin.elim0 i, h.symm⟩⟩

/-- Recursive decomposition of `PaperLib.Dynamics.finiteDigitSumSet D q (n + 1)` from the left. -/
theorem finiteDigitSumSet_succ (D : Set ℝ) (q : ℝ) (n : ℕ) :
    finiteDigitSumSet D q (n + 1) =
      ((fun d : ℝ ↦ d * q) '' D) + (fun y ↦ q * y) '' finiteDigitSumSet D q n := by
  ext x
  simp only [mem_finiteDigitSumSet_iff, Set.mem_add, Set.mem_image]
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨(σ 0 : ℝ) * q, ⟨σ 0, (σ 0).2, rfl⟩,
      q * ∑ j : Fin n, (σ j.succ : ℝ) * q ^ ((j : ℕ) + 1),
      ⟨∑ j : Fin n, (σ j.succ : ℝ) * q ^ ((j : ℕ) + 1), ⟨fun j ↦ σ j.succ, rfl⟩, rfl⟩, ?_⟩
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, zero_add, pow_one, Fin.val_succ]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  · rintro ⟨_, ⟨d, hd, rfl⟩, _, ⟨_, ⟨σ', rfl⟩, rfl⟩, rfl⟩
    refine ⟨Fin.cons ⟨d, hd⟩ σ', ?_⟩
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.cons_zero, Fin.val_zero, zero_add, pow_one, Fin.cons_succ, Fin.val_succ]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Recursive decomposition of `PaperLib.Dynamics.finiteDigitSumSet D q (n + 1)` from the right.
-/
theorem finiteDigitSumSet_succ_right (D : Set ℝ) (q : ℝ) (n : ℕ) :
    finiteDigitSumSet D q (n + 1) =
      finiteDigitSumSet D q n + ((fun d : ℝ ↦ d * q ^ (n + 1)) '' D) := by
  ext x
  simp only [mem_finiteDigitSumSet_iff, Set.mem_add, Set.mem_image]
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨∑ j : Fin n, (σ j.castSucc : ℝ) * q ^ ((j : ℕ) + 1), ⟨fun j ↦ σ j.castSucc, rfl⟩,
      (σ (Fin.last n) : ℝ) * q ^ (n + 1), ⟨σ (Fin.last n), (σ (Fin.last n)).2, rfl⟩, ?_⟩
    rw [Fin.sum_univ_castSucc]; simp
  · rintro ⟨_, ⟨σ', rfl⟩, _, ⟨d, hd, rfl⟩, rfl⟩
    refine ⟨Fin.snoc σ' ⟨d, hd⟩, ?_⟩
    rw [Fin.sum_univ_castSucc]; simp

private lemma exists_abs_bound_of_isBounded {D : Set ℝ} (hD : Bornology.IsBounded D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ d ∈ D, |d| ≤ M := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hD
  refine ⟨max C 0, le_max_right _ _, fun d hd ↦ ?_⟩
  have hd' : dist d 0 ≤ C := Metric.mem_closedBall.mp (hC hd)
  rw [Real.dist_eq, sub_zero] at hd'
  exact hd'.trans (le_max_left _ _)

private lemma summable_digitSeries_real_of_isBounded {D : Set ℝ} (hD : Bornology.IsBounded D)
    {q : ℝ} (hq : |q| < 1) {σ : ℕ → ℝ} (hσD : ∀ i, σ i ∈ D) :
    Summable (fun i ↦ σ i * q ^ (i + 1)) := by
  obtain ⟨M, _, hM⟩ := exists_abs_bound_of_isBounded hD
  refine Summable.of_norm_bounded
    ((summable_geometric_of_abs_lt_one (by rwa [abs_abs])).mul_left (M * |q|)) fun i ↦ ?_
  calc ‖σ i * q ^ (i + 1)‖ = |σ i| * (|q| * |q| ^ i) := by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ']
    _ ≤ M * (|q| * |q| ^ i) := by gcongr; exact hM (σ i) (hσD i)
    _ = (M * |q|) * |q| ^ i := by ring

private lemma summable_digitSeries {D : Set ℝ} (hD_fin : D.Finite) {q : ℝ} (hq : |q| < 1)
    (σ : ℕ → D) :
    Summable (fun i ↦ (σ i : ℝ) * q ^ (i + 1)) :=
  summable_digitSeries_real_of_isBounded hD_fin.isBounded hq fun i ↦ (σ i).2

/-- Self-similar decomposition $E(D, q) = F_n(D, q) + q^n E(D, q)$ for any digit set
$D \subseteq \mathbb{R}$, ratio $q \in \mathbb{R}$, and $n \in \mathbb{N}$. -/
theorem digitSeriesSet_eq_finiteDigitSumSet_add_scale (D : Set ℝ) (q : ℝ) (n : ℕ) :
    digitSeriesSet D q =
      finiteDigitSumSet D q n + (fun y ↦ q ^ n * y) '' digitSeriesSet D q := by
  ext x
  simp only [mem_digitSeriesSet_iff, mem_finiteDigitSumSet_iff, Set.mem_add, Set.mem_image]
  constructor
  · rintro ⟨σ, hσ⟩
    by_cases hqn : q ^ n = 0
    · have hq0 : q = 0 := by
        by_contra h
        exact pow_ne_zero n h hqn
      have hzero : (fun i : ℕ ↦ (σ i : ℝ) * q ^ (i + 1)) = fun _ ↦ 0 :=
        funext fun i ↦ by simp [hq0]
      have hx0 : x = 0 := by
        rw [hzero] at hσ
        exact hσ.unique hasSum_zero
      refine ⟨0, ⟨fun i ↦ σ i, by simp [hq0]⟩, 0, ⟨0, ⟨σ, by rwa [← hx0]⟩, by simp [hqn]⟩, ?_⟩
      simp [hx0]
    · have htail : HasSum (fun k ↦ (σ (k + n) : ℝ) * q ^ (k + n + 1))
          (x - ∑ i ∈ Finset.range n, (σ i : ℝ) * q ^ (i + 1)) :=
        (hasSum_nat_add_iff' n).mpr hσ
      have htail' : HasSum (fun k ↦ (σ (k + n) : ℝ) * q ^ (k + 1))
          ((q ^ n)⁻¹ * (x - ∑ i ∈ Finset.range n, (σ i : ℝ) * q ^ (i + 1))) := by
        refine (htail.mul_left (q ^ n)⁻¹).congr_fun fun k ↦ ?_
        rw [show k + n + 1 = n + (k + 1) by omega, pow_add q n (k + 1)]
        field_simp [hqn]
      have hfin : ∑ i ∈ Finset.range n, (σ i : ℝ) * q ^ (i + 1) =
          ∑ i : Fin n, (σ i : ℝ) * q ^ ((i : ℕ) + 1) := by rw [← Fin.sum_univ_eq_sum_range]
      refine ⟨∑ i : Fin n, (σ i : ℝ) * q ^ ((i : ℕ) + 1), ⟨fun i ↦ σ i, rfl⟩,
        q ^ n * ((q ^ n)⁻¹ * (x - ∑ i ∈ Finset.range n, (σ i : ℝ) * q ^ (i + 1))),
        ⟨(q ^ n)⁻¹ * (x - ∑ i ∈ Finset.range n, (σ i : ℝ) * q ^ (i + 1)),
          ⟨fun k ↦ σ (k + n), htail'⟩, rfl⟩, ?_⟩
      rw [← hfin, mul_inv_cancel_left₀ hqn, add_sub_cancel]
  · rintro ⟨_, ⟨σ₀, rfl⟩, _, ⟨y, ⟨σ₁, hσ₁⟩, rfl⟩, rfl⟩
    obtain ⟨σ, hσdef⟩ : ∃ σ : ℕ → D,
        σ = fun i ↦ if hi : i < n then σ₀ ⟨i, hi⟩ else σ₁ (i - n) := ⟨_, rfl⟩
    refine ⟨σ, ?_⟩
    have hfin : ∑ i ∈ Finset.range n, (σ i : ℝ) * q ^ (i + 1) =
        ∑ i : Fin n, (σ₀ i : ℝ) * q ^ ((i : ℕ) + 1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [hσdef, i.isLt]
    have htail : HasSum (fun k ↦ (σ (k + n) : ℝ) * q ^ (k + n + 1)) (q ^ n * y) := by
      refine (hσ₁.mul_left (q ^ n)).congr_fun fun k ↦ ?_
      have hnk : ¬ k + n < n := by omega
      simp only [hσdef, hnk, ↓reduceDIte, Nat.add_sub_cancel]
      rw [show k + n + 1 = n + (k + 1) by omega, pow_add]; ring
    rw [← hasSum_nat_add_iff' n]
    simpa [hfin] using htail

/-- Compactness of `PaperLib.Dynamics.digitSeriesSet D q` when `D` is compact and `|q| < 1`. -/
theorem isCompact_digitSeriesSet {D : Set ℝ} (hD : IsCompact D) {q : ℝ} (hq : |q| < 1) :
    IsCompact (digitSeriesSet D q) := by
  by_cases hD_ne : D.Nonempty
  · obtain ⟨M, _, hM⟩ := exists_abs_bound_of_isBounded hD.isBounded
    let clampM : ℝ → ℝ := fun t ↦ max (-M) (min M t)
    have hclamp_cont : Continuous clampM :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_eq : ∀ d ∈ D, clampM d = d := fun d hd ↦ by
      have habs := abs_le.mp (hM d hd)
      simp [clampM, min_eq_right habs.2, max_eq_right habs.1]
    let Φ : (ℕ → ℝ) → ℝ := fun σ ↦ ∑' i, clampM (σ i) * q ^ (i + 1)
    have hΦ_cont : Continuous Φ := by
      refine continuous_tsum (fun i ↦ (hclamp_cont.comp (continuous_apply i)).mul continuous_const)
        ((summable_geometric_of_abs_lt_one (by rwa [abs_abs])).mul_left (M * |q|)) fun i σ ↦ ?_
      calc ‖clampM (σ i) * q ^ (i + 1)‖ = |clampM (σ i)| * (|q| * |q| ^ i) := by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ']
        _ ≤ M * (|q| * |q| ^ i) := by
            gcongr; exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        _ = (M * |q|) * |q| ^ i := by ring
    have heq : digitSeriesSet D q = Φ '' (Set.univ.pi fun _ : ℕ ↦ D) := by
      ext x
      simp only [mem_digitSeriesSet_iff, Set.mem_image, Set.mem_univ_pi]
      constructor
      · rintro ⟨σ, hσ⟩
        refine ⟨fun i ↦ (σ i : ℝ), fun i ↦ (σ i).2, ?_⟩
        dsimp only [Φ]
        have hcongr : (fun i ↦ clampM (σ i : ℝ) * q ^ (i + 1)) =
            fun i ↦ (σ i : ℝ) * q ^ (i + 1) :=
          funext fun i ↦ by rw [hclamp_eq (σ i) (σ i).2]
        rw [hcongr, hσ.tsum_eq]
      · rintro ⟨σ, hσD, rfl⟩
        refine ⟨fun i ↦ ⟨σ i, hσD i⟩, ?_⟩
        have hcongr : (fun i ↦ (σ i : ℝ) * q ^ (i + 1)) =
            fun i ↦ clampM (σ i) * q ^ (i + 1) :=
          funext fun i ↦ by rw [hclamp_eq (σ i) (hσD i)]
        rw [hcongr]
        exact ((summable_digitSeries_real_of_isBounded hD.isBounded hq hσD).congr fun i ↦ by
          rw [hclamp_eq (σ i) (hσD i)]).hasSum
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ hD).image hΦ_cont
  · rw [Set.not_nonempty_iff_eq_empty] at hD_ne; subst hD_ne
    have hempty : digitSeriesSet ∅ q = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨σ, _⟩ ↦ (σ 0).2
    rw [hempty]; exact isCompact_empty

/-- Nonemptiness of `PaperLib.Dynamics.digitSeriesSet D q` for nonempty `D` and `|q| < 1`. -/
theorem nonempty_digitSeriesSet {D : Set ℝ} (hD_ne : D.Nonempty)
    {q : ℝ} (hq : |q| < 1) :
    (digitSeriesSet D q).Nonempty := by
  obtain ⟨d₀, hd₀⟩ := hD_ne
  refine ⟨d₀ * q / (1 - q), fun _ ↦ ⟨d₀, hd₀⟩, ?_⟩
  have h1 := (hasSum_geometric_of_abs_lt_one hq).mul_left (d₀ * q)
  rw [show d₀ * q * (1 - q)⁻¹ = d₀ * q / (1 - q) by ring] at h1
  exact h1.congr_fun fun i ↦ by rw [pow_succ']; ring

/-- Translation equivariance: $E(D + \{x\}, q) = \frac{q x}{1 - q} + E(D, q)$ for $|q| < 1$. -/
theorem vadd_digitSeriesSet (D : Set ℝ) {q : ℝ} (hq : |q| < 1) (x : ℝ) :
    digitSeriesSet ((x +ᵥ ·) '' D) q =
      ((q * x / (1 - q)) +ᵥ ·) '' digitSeriesSet D q := by
  have hgeom : HasSum (fun i : ℕ ↦ x * q ^ (i + 1)) (q * x / (1 - q)) := by
    have h1 := (hasSum_geometric_of_abs_lt_one hq).mul_left (q * x)
    rw [show q * x * (1 - q)⁻¹ = q * x / (1 - q) by ring] at h1
    exact h1.congr_fun fun i ↦ by rw [pow_succ']; ring
  ext y
  simp only [mem_digitSeriesSet_iff, Set.mem_image, vadd_eq_add]
  constructor
  · rintro ⟨σ, hσ⟩
    have hmem : ∀ i, (σ i : ℝ) - x ∈ D := fun i ↦ by
      obtain ⟨d, hd, hdx⟩ := (σ i).2; change x + d = (σ i : ℝ) at hdx
      have : (σ i : ℝ) - x = d := by linarith
      rwa [this]
    refine ⟨y - q * x / (1 - q), ⟨fun i ↦ ⟨(σ i : ℝ) - x, hmem i⟩,
      (hσ.sub hgeom).congr_fun fun i ↦ by ring⟩, by ring⟩
  · rintro ⟨z, ⟨σ', hσ'⟩, rfl⟩
    refine ⟨fun i ↦ ⟨x + (σ' i : ℝ), ⟨σ' i, (σ' i).2, rfl⟩⟩,
      (hgeom.add hσ').congr_fun fun i ↦ by ring⟩

/-- Scaling equivariance: $E(c \cdot D, q) = c \cdot E(D, q)$ for nonzero `c : ℝ`. -/
theorem smul_digitSeriesSet (D : Set ℝ) (q : ℝ) {c : ℝ} (hc : c ≠ 0) :
    digitSeriesSet ((c * ·) '' D) q = (c * ·) '' digitSeriesSet D q := by
  ext y
  simp only [mem_digitSeriesSet_iff, Set.mem_image]
  constructor
  · rintro ⟨σ, hσ⟩
    have hmem : ∀ i, (σ i : ℝ) / c ∈ D := fun i ↦ by
      obtain ⟨d, hd, hdc⟩ := (σ i).2
      have : (σ i : ℝ) / c = d := by rw [← hdc]; exact mul_div_cancel_left₀ d hc
      rwa [this]
    refine ⟨y / c, ⟨fun i ↦ ⟨(σ i : ℝ) / c, hmem i⟩,
      (hσ.div_const c).congr_fun fun i ↦ by ring⟩, mul_div_cancel₀ y hc⟩
  · rintro ⟨z, ⟨σ', hσ'⟩, rfl⟩
    refine ⟨fun i ↦ ⟨c * (σ' i : ℝ), ⟨σ' i, (σ' i).2, rfl⟩⟩,
      (hσ'.mul_left c).congr_fun fun i ↦ by ring⟩

/-- Cardinality upper bound $|F_n(D, q)| \le |D|^n$ for finite `D`. -/
theorem card_finiteDigitSumSet_le {D : Set ℝ} (hD : D.Finite) (q : ℝ) (n : ℕ) :
    (finiteDigitSumSet D q n).ncard ≤ D.ncard ^ n := by
  have : Finite D := hD
  let f : (Fin n → D) → ℝ := fun σ ↦ ∑ i : Fin n, (σ i : ℝ) * q ^ ((i : ℕ) + 1)
  have hrange : finiteDigitSumSet D q n = f '' Set.univ := by
    ext x
    simp [f, mem_finiteDigitSumSet_iff]
  rw [hrange]
  calc (f '' Set.univ).ncard ≤ (Set.univ : Set (Fin n → D)).ncard := Set.ncard_image_le
    _ = Nat.card (Fin n → D) := Set.ncard_univ _
    _ = Nat.card D ^ n := Nat.card_fun.trans (by simp)
    _ = D.ncard ^ n := by rw [Nat.card_coe_set_eq]

private def natProdFinEquiv {m : ℕ} (hm : 0 < m) : ℕ × Fin m ≃ ℕ where
  toFun ki := ki.1 * m + ki.2
  invFun n := (n / m, ⟨n % m, Nat.mod_lt n hm⟩)
  left_inv := fun ⟨k, i⟩ ↦ by
    ext
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt i.isLt, zero_add]
    · dsimp only [Fin.ext_iff]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  right_inv n := Nat.div_add_mod' n m

private lemma natProdFinEquiv_div_mod {m : ℕ} (hm : 0 < m) (k : ℕ) (i : Fin m) :
    natProdFinEquiv hm (k, i) / m = k ∧ natProdFinEquiv hm (k, i) % m = i := by
  simp only [natProdFinEquiv, Equiv.coe_fn_mk]
  exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt i.isLt, zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]⟩

/-- Identification of multigeometric achievement sets with digit-series self-similar sets:
$A(p_1, \dots, p_m; q) = E(D, q)$ where $D = \{\sum_{i=1}^m \varepsilon_i p_i :
\varepsilon \in \{0, 1\}^m\}$. -/
theorem achievementSet_multigeometric_eq_digitSeriesSet {m : ℕ} (hm : 0 < m)
    (p : Fin m → ℝ) {q : ℝ} (hq : |q| < 1) :
    PaperLib.Real.achievementSet
        (fun n : ℕ ↦ p ⟨n % m, Nat.mod_lt n hm⟩ * q ^ (n / m + 1)) =
      digitSeriesSet
        (Set.range fun ε : Fin m → Bool ↦ ∑ i : Fin m, if ε i then p i else 0) q := by
  classical
  let D := Set.range fun ε : Fin m → Bool ↦ ∑ i : Fin m, if ε i then p i else 0
  have hD_fin : D.Finite := Set.finite_range _
  let x : ℕ → ℝ := fun n ↦ p ⟨n % m, Nat.mod_lt n hm⟩ * q ^ (n / m + 1)
  let e := natProdFinEquiv hm
  have hx_norm_sum : Summable (fun n : ℕ ↦ ‖x n‖) := by
    let M := ∑ i : Fin m, |p i|
    have hM_bound : ∀ i : Fin m, |p i| ≤ M := fun i ↦
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (p j)) (Finset.mem_univ i)
    have hblock : ∀ k : ℕ, ∑ i : Fin m, ‖x (e (k, i))‖ ≤ (m : ℝ) * M * |q| ^ (k + 1) := fun k ↦ by
      calc ∑ i : Fin m, ‖x (e (k, i))‖
          = ∑ i : Fin m, |p i| * |q| ^ (k + 1) := Finset.sum_congr rfl fun i _ ↦ by
            obtain ⟨hdiv, hmod⟩ := natProdFinEquiv_div_mod hm k i
            dsimp only [x, e]; simp only [Real.norm_eq_abs, abs_mul, abs_pow, hmod, hdiv]
        _ ≤ ∑ _i : Fin m, M * |q| ^ (k + 1) :=
            Finset.sum_le_sum fun i _ ↦ by gcongr; exact hM_bound i
        _ = (m : ℝ) * M * |q| ^ (k + 1) := by simp [mul_assoc]
    have hgeom : Summable (fun k : ℕ ↦ ((m : ℝ) * M * |q|) * |q| ^ k) :=
      (summable_geometric_of_abs_lt_one (by rwa [abs_abs])).mul_left ((m : ℝ) * M * |q|)
    have hblock_sum : Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖x (e (k, i))‖) :=
      Summable.of_nonneg_of_le (fun k ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (fun k ↦ (hblock k).trans_eq (by rw [pow_succ']; ring)) hgeom
    rw [← e.summable_iff]
    exact (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun k ↦ (hasSum_fintype _).summable, hblock_sum.congr fun k ↦ (tsum_fintype _).symm⟩
  ext y
  simp only [PaperLib.Real.mem_achievementSet_iff, PaperLib.Real.achievementMap_def,
    mem_digitSeriesSet_iff]
  constructor
  · rintro ⟨b, rfl⟩
    let σ : ℕ → D := fun k ↦
      ⟨∑ i : Fin m, if b (e (k, i)) then p i else 0, ⟨fun i ↦ b (e (k, i)), rfl⟩⟩
    have hprod_sum : Summable (fun ki : ℕ × Fin m ↦ if b (e ki) then x (e ki) else 0) :=
      (e.summable_iff (f := fun n ↦ if b n then x n else 0)).mpr
        (Summable.of_norm_bounded hx_norm_sum fun n ↦ by cases b n <;> simp)
    refine ⟨σ, ?_⟩
    have htsum_eq : (∑' n : ℕ, if b n then x n else 0) =
        ∑' k : ℕ, (σ k : ℝ) * q ^ (k + 1) := by
      rw [← e.tsum_eq (fun n ↦ if b n then x n else 0), hprod_sum.tsum_prod]
      refine tsum_congr fun k ↦ ?_
      rw [tsum_fintype, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨hdiv, hmod⟩ := natProdFinEquiv_div_mod hm k i
      dsimp only [σ, x, e]
      by_cases hbi : b (natProdFinEquiv hm (k, i)) = true <;> simp [hbi, hmod, hdiv]
    rw [htsum_eq]; exact (summable_digitSeries hD_fin hq σ).hasSum
  · rintro ⟨σ, hσ⟩
    choose ε hε using fun k : ℕ ↦ (σ k).2
    let b : ℕ → Bool := fun n ↦ ε (n / m) ⟨n % m, Nat.mod_lt n hm⟩
    have hprod_sum : Summable (fun ki : ℕ × Fin m ↦ if b (e ki) then x (e ki) else 0) :=
      (e.summable_iff (f := fun n ↦ if b n then x n else 0)).mpr
        (Summable.of_norm_bounded hx_norm_sum fun n ↦ by cases b n <;> simp)
    refine ⟨b, ?_⟩
    rw [← e.tsum_eq (fun n ↦ if b n then x n else 0), hprod_sum.tsum_prod, ← hσ.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_fintype, ← hε k, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨hdiv, hmod⟩ := natProdFinEquiv_div_mod hm k i
    dsimp only [x, b, e]; simp only [hdiv, hmod]
    by_cases hki : ε k i = true <;> simp [hki]

private lemma exists_int_digitSum_mod_pow {n : ℕ} (hn : 2 ≤ n) {D : Set ℤ}
    (hres : ∀ r : Fin n, ∃ d ∈ D, d % (n : ℤ) = (r : ℤ)) :
    ∀ (r : ℕ) (m : ℤ), ∃ (σ : Fin r → D) (z : ℤ),
      ∑ i : Fin r, (σ i : ℤ) * (n : ℤ) ^ (i : ℕ) = m + z * (n : ℤ) ^ r := by
  intro r
  induction r with
  | zero =>
    intro m
    exact ⟨Fin.elim0, -m, by simp⟩
  | succ r ih =>
    intro m
    have hn_pos : (0 : ℤ) < (n : ℤ) := by positivity
    have hrem_nn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (ne_of_gt hn_pos)
    have hrem_lt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m hn_pos
    let rem : Fin n := ⟨(m % (n : ℤ)).toNat, by omega⟩
    obtain ⟨d₀, hd₀, hd₀_mod⟩ := hres rem
    have hd₀_eq : d₀ % (n : ℤ) = m % (n : ℤ) := by
      rw [hd₀_mod]
      dsimp only [rem]
      omega
    have hdvd : (n : ℤ) ∣ (m - d₀) := by
      refine ⟨m / (n : ℤ) - d₀ / (n : ℤ), ?_⟩
      have hm_div := Int.emod_add_mul_ediv m (n : ℤ)
      have hd_div := Int.emod_add_mul_ediv d₀ (n : ℤ)
      linarith
    obtain ⟨m', hm'⟩ := hdvd
    obtain ⟨σ', z, hσ'⟩ := ih m'
    refine ⟨Fin.cons ⟨d₀, hd₀⟩ σ', z, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ]
    have hsum : ∑ x : Fin r, (σ' x : ℤ) * (n : ℤ) ^ ((x : ℕ) + 1) =
        (n : ℤ) * ∑ x : Fin r, (σ' x : ℤ) * (n : ℤ) ^ (x : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ]; ring
    rw [hsum, hσ']
    have hm_eq : m = d₀ + (n : ℤ) * m' := by linarith
    rw [hm_eq, pow_succ]
    ring

private lemma exists_finiteDigitSum_sub_int {n : ℕ} (hn : 2 ≤ n) {D : Set ℤ}
    (hres : ∀ r : Fin n, ∃ d ∈ D, d % (n : ℤ) = (r : ℤ)) (r : ℕ) (m : ℤ) :
    ∃ s ∈ finiteDigitSumSet ((Int.cast : ℤ → ℝ) '' D) (1 / (n : ℝ)) r,
      ∃ z : ℤ, s - (z : ℝ) = (m : ℝ) / (n : ℝ) ^ r := by
  obtain ⟨σ, z, hσ⟩ := exists_int_digitSum_mod_pow hn hres r m
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  let τ : Fin r → ((Int.cast : ℤ → ℝ) '' D) := fun i ↦
    ⟨((σ i.rev : ℤ) : ℝ), ⟨σ i.rev, (σ i.rev).2, rfl⟩⟩
  refine ⟨∑ i : Fin r, (τ i : ℝ) * (1 / (n : ℝ)) ^ ((i : ℕ) + 1), ⟨τ, rfl⟩, z, ?_⟩
  have hpow : ∀ i : Fin r, (1 / (n : ℝ)) ^ ((i : ℕ) + 1) =
      (n : ℝ) ^ (i.rev : ℕ) / (n : ℝ) ^ r := fun i ↦ by
    have hsum_idx : (i.rev : ℕ) + ((i : ℕ) + 1) = r := by
      simp only [Fin.val_rev]; omega
    have hpow_r : (n : ℝ) ^ r = (n : ℝ) ^ (i.rev : ℕ) * (n : ℝ) ^ ((i : ℕ) + 1) := by
      rw [← pow_add, hsum_idx]
    rw [one_div, inv_pow, eq_div_iff (pow_ne_zero r hn_ne), hpow_r]
    field_simp [pow_ne_zero _ hn_ne]
  have hrew : ∑ i : Fin r, (τ i : ℝ) * (1 / (n : ℝ)) ^ ((i : ℕ) + 1) =
      (∑ j : Fin r, ((σ j : ℤ) : ℝ) * (n : ℝ) ^ (j : ℕ)) / (n : ℝ) ^ r := by
    calc ∑ i : Fin r, (τ i : ℝ) * (1 / (n : ℝ)) ^ ((i : ℕ) + 1)
        = ∑ i : Fin r, ((σ i.rev : ℤ) : ℝ) * ((n : ℝ) ^ (i.rev : ℕ) / (n : ℝ) ^ r) :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [τ, hpow i]
      _ = (∑ i : Fin r, ((σ i.rev : ℤ) : ℝ) * (n : ℝ) ^ (i.rev : ℕ)) / (n : ℝ) ^ r := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ j : Fin r, ((σ j : ℤ) : ℝ) * (n : ℝ) ^ (j : ℕ)) / (n : ℝ) ^ r := by
          congr 1
          exact Equiv.sum_comp Fin.revPerm (fun j : Fin r ↦ ((σ j : ℤ) : ℝ) * (n : ℝ) ^ (j : ℕ))
  have hcast : (∑ j : Fin r, ((σ j : ℤ) : ℝ) * (n : ℝ) ^ (j : ℕ)) =
      (m : ℝ) + (z : ℝ) * (n : ℝ) ^ r := by
    have := congrArg (Int.cast : ℤ → ℝ) hσ
    push_cast at this
    exact this
  rw [hrew, hcast, add_div, mul_div_cancel_right₀ _ (pow_ne_zero r hn_ne), add_sub_cancel_right]

private lemma exists_int_translate_mem_digitSeriesSet_of_completeResidue {n : ℕ} (hn : 2 ≤ n)
    {D : Set ℤ} (hD_fin : D.Finite)
    (hres : ∀ r : Fin n, ∃ d ∈ D, d % (n : ℤ) = (r : ℤ)) (x : ℝ) :
    ∃ z : ℤ, x + (z : ℝ) ∈ digitSeriesSet ((Int.cast : ℤ → ℝ) '' D) (1 / (n : ℝ)) := by
  let D' : Set ℝ := (Int.cast : ℤ → ℝ) '' D
  let q : ℝ := 1 / (n : ℝ)
  have hq : |q| < 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_pos (by positivity : 0 < q)]
    dsimp only [q]
    rw [div_lt_one (by linarith)]
    linarith
  have hE_comp : IsCompact (digitSeriesSet D' q) :=
    isCompact_digitSeriesSet (hD_fin.image _).isCompact hq
  obtain ⟨d₀, hd₀, _⟩ := hres ⟨0, by omega⟩
  obtain ⟨y₀, hy₀⟩ := nonempty_digitSeriesSet (D := D') ⟨(d₀ : ℝ), ⟨d₀, hd₀, rfl⟩⟩ hq
  have happrox : ∀ r : ℕ, ∃ e ∈ digitSeriesSet D' q, ∃ z : ℤ,
      e - (z : ℝ) = ((⌊x * (n : ℝ) ^ r⌋ : ℤ) : ℝ) / (n : ℝ) ^ r + q ^ r * y₀ := fun r ↦ by
    obtain ⟨s, hs, z, hsz⟩ := exists_finiteDigitSum_sub_int hn hres r ⌊x * (n : ℝ) ^ r⌋
    refine ⟨s + q ^ r * y₀, ?_, z, ?_⟩
    · rw [digitSeriesSet_eq_finiteDigitSumSet_add_scale D' q r]
      exact ⟨s, hs, q ^ r * y₀, ⟨y₀, hy₀, rfl⟩, rfl⟩
    · linarith
  choose e he z hze using happrox
  obtain ⟨e₀, he₀, φ, hφ_mono, hφ_tend⟩ := hE_comp.tendsto_subseq he
  have hdiff_tend : Filter.Tendsto (fun r : ℕ ↦ e r - (z r : ℝ)) Filter.atTop (nhds x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hq_tend : Filter.Tendsto (fun r : ℕ ↦ (1 + |y₀|) * q ^ r) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun r : ℕ ↦ q ^ r) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq
      simpa using h0.const_mul (1 + |y₀|)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hq_tend) ε hε
    refine ⟨N, fun r hr ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ r := by positivity
    have hfl1 : x * (n : ℝ) ^ r - 1 < (⌊x * (n : ℝ) ^ r⌋ : ℝ) := Int.sub_one_lt_floor _
    have hfl2 : (⌊x * (n : ℝ) ^ r⌋ : ℝ) ≤ x * (n : ℝ) ^ r := Int.floor_le _
    have hfl_abs : |((⌊x * (n : ℝ) ^ r⌋ : ℤ) : ℝ) / (n : ℝ) ^ r - x| ≤ q ^ r := by
      have h1 : -q ^ r ≤ ((⌊x * (n : ℝ) ^ r⌋ : ℤ) : ℝ) / (n : ℝ) ^ r - x := by
        dsimp only [q]
        rw [one_div, inv_pow, le_sub_iff_add_le, le_div_iff₀ hn_pos]
        have hcalc : (-((n : ℝ) ^ r)⁻¹ + x) * (n : ℝ) ^ r = x * (n : ℝ) ^ r - 1 := by
          field_simp [ne_of_gt hn_pos]; ring
        linarith
      have h2 : ((⌊x * (n : ℝ) ^ r⌋ : ℤ) : ℝ) / (n : ℝ) ^ r - x ≤ q ^ r := by
        have : ((⌊x * (n : ℝ) ^ r⌋ : ℤ) : ℝ) / (n : ℝ) ^ r ≤ x :=
          (div_le_iff₀ hn_pos).mpr hfl2
        have hq_nn : 0 ≤ q ^ r := by positivity
        linarith
      exact abs_le.mpr ⟨h1, h2⟩
    have hq_nn : 0 ≤ q ^ r := by positivity
    have hbound : dist (e r - (z r : ℝ)) x ≤ (1 + |y₀|) * q ^ r := by
      rw [Real.dist_eq, hze r]
      calc |((⌊x * (n : ℝ) ^ r⌋ : ℤ) : ℝ) / (n : ℝ) ^ r + q ^ r * y₀ - x|
          = |(((⌊x * (n : ℝ) ^ r⌋ : ℤ) : ℝ) / (n : ℝ) ^ r - x) + q ^ r * y₀| := by ring_nf
        _ ≤ |((⌊x * (n : ℝ) ^ r⌋ : ℤ) : ℝ) / (n : ℝ) ^ r - x| + |q ^ r * y₀| := abs_add_le _ _
        _ ≤ q ^ r + q ^ r * |y₀| := by
            rw [abs_mul, abs_of_nonneg hq_nn]; linarith
        _ = (1 + |y₀|) * q ^ r := by ring
    have hN_lt := hN r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN_lt
    exact hbound.trans_lt hN_lt
  have hz_tend : Filter.Tendsto (fun k : ℕ ↦ (z (φ k) : ℝ)) Filter.atTop (nhds (e₀ - x)) := by
    have hsub := hφ_tend.sub (hdiff_tend.comp hφ_mono.tendsto_atTop)
    refine hsub.congr fun k ↦ ?_
    simp only [Function.comp_apply]
    ring
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hz_tend) (1 / 2) (by norm_num)
  have hz_const : ∀ k ≥ K, z (φ k) = z (φ K) := fun k hk ↦ by
    have h1 := hK k hk
    have h2 := hK K le_rfl
    rw [Real.dist_eq] at h1 h2
    have hdiff : |(z (φ k) : ℝ) - (z (φ K) : ℝ)| < 1 := by
      calc |(z (φ k) : ℝ) - (z (φ K) : ℝ)|
          = |((z (φ k) : ℝ) - (e₀ - x)) - ((z (φ K) : ℝ) - (e₀ - x))| := by ring_nf
        _ ≤ |(z (φ k) : ℝ) - (e₀ - x)| + |(z (φ K) : ℝ) - (e₀ - x)| := abs_sub _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
        _ = 1 := by norm_num
    have hdiff_int : |(z (φ k) - z (φ K) : ℤ)| < 1 := by exact_mod_cast hdiff
    have ⟨hl, hr⟩ := abs_lt.mp hdiff_int
    omega
  have hz_lim : (z (φ K) : ℝ) = e₀ - x := by
    have hconst_tend : Filter.Tendsto (fun k : ℕ ↦ (z (φ k) : ℝ)) Filter.atTop
        (nhds (z (φ K) : ℝ)) :=
      tendsto_atTop_of_eventually_const fun k hk ↦ by rw [hz_const k hk]
    exact tendsto_nhds_unique hconst_tend hz_tend
  refine ⟨z (φ K), ?_⟩
  have : x + (z (φ K) : ℝ) = e₀ := by linarith
  rwa [this]

/-- Lower bound $1 \le \lambda(E(D, 1/n))$ for any finite integer digit set $D \subseteq \mathbb{Z}$
containing a complete residue system modulo $n \ge 2$. -/
theorem one_le_volume_digitSeriesSet_of_completeResidue {n : ℕ} (hn : 2 ≤ n)
    {D : Set ℤ} (hD_fin : D.Finite)
    (hres : ∀ r : Fin n, ∃ d ∈ D, d % (n : ℤ) = (r : ℤ)) :
    1 ≤ MeasureTheory.volume (digitSeriesSet ((Int.cast : ℤ → ℝ) '' D) (1 / (n : ℝ))) := by
  let E : Set ℝ := digitSeriesSet ((Int.cast : ℤ → ℝ) '' D) (1 / (n : ℝ))
  have hcover : Set.Ico (0 : ℝ) 1 ⊆
      ⋃ z : ℤ, (fun y ↦ y + (z : ℝ)) ⁻¹' (E ∩ Set.Ico (z : ℝ) ((z : ℝ) + 1)) := by
    intro x hx
    obtain ⟨z, hz⟩ := exists_int_translate_mem_digitSeriesSet_of_completeResidue hn hD_fin hres x
    refine Set.mem_iUnion.mpr ⟨z, hz, ?_, ?_⟩
    · linarith [hx.1]
    · linarith [hx.2]
  have hdisj :
      Pairwise (Function.onFun Disjoint fun z : ℤ ↦ E ∩ Set.Ico (z : ℝ) ((z : ℝ) + 1)) := by
    intro z₁ z₂ hne
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
    have h1 : (z₁ : ℝ) < (z₂ : ℝ) + 1 := lt_of_le_of_lt hy₁.2.1 hy₂.2.2
    have h2 : (z₂ : ℝ) < (z₁ : ℝ) + 1 := lt_of_le_of_lt hy₂.2.1 hy₁.2.2
    have h1' : z₁ < z₂ + 1 := by exact_mod_cast h1
    have h2' : z₂ < z₁ + 1 := by exact_mod_cast h2
    omega
  have hq : |1 / (n : ℝ)| < 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ)), div_lt_one (by linarith)]
    linarith
  have hE_meas : MeasurableSet E :=
    (isCompact_digitSeriesSet (hD_fin.image _).isCompact hq).measurableSet
  calc (1 : ENNReal) = MeasureTheory.volume (Set.Ico (0 : ℝ) 1) := by
        rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
    _ ≤ MeasureTheory.volume
          (⋃ z : ℤ, (fun y ↦ y + (z : ℝ)) ⁻¹' (E ∩ Set.Ico (z : ℝ) ((z : ℝ) + 1))) :=
        MeasureTheory.measure_mono hcover
    _ ≤ ∑' z : ℤ, MeasureTheory.volume
          ((fun y ↦ y + (z : ℝ)) ⁻¹' (E ∩ Set.Ico (z : ℝ) ((z : ℝ) + 1))) :=
        MeasureTheory.measure_iUnion_le _
    _ = ∑' z : ℤ, MeasureTheory.volume (E ∩ Set.Ico (z : ℝ) ((z : ℝ) + 1)) :=
        tsum_congr fun z ↦ MeasureTheory.measure_preimage_add_right _ _ _
    _ = MeasureTheory.volume (⋃ z : ℤ, E ∩ Set.Ico (z : ℝ) ((z : ℝ) + 1)) :=
        (MeasureTheory.measure_iUnion hdisj fun z ↦ hE_meas.inter measurableSet_Ico).symm
    _ ≤ MeasureTheory.volume E :=
        MeasureTheory.measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)

/-- Positive Lebesgue measure $\lambda(E(D, 1/n)) > 0$ for any finite integer digit set
$D \subseteq \mathbb{Z}$ containing a complete residue system modulo $n \ge 2$. -/
theorem volume_digitSeriesSet_pos_of_completeResidue {n : ℕ} (hn : 2 ≤ n)
    {D : Set ℤ} (hD_fin : D.Finite)
    (hres : ∀ r : Fin n, ∃ d ∈ D, d % (n : ℤ) = (r : ℤ)) :
    0 < MeasureTheory.volume (digitSeriesSet ((Int.cast : ℤ → ℝ) '' D) (1 / (n : ℝ))) :=
  lt_of_lt_of_le zero_lt_one (one_le_volume_digitSeriesSet_of_completeResidue hn hD_fin hres)

private lemma nonstandard_digit_decomp (d : ℤ)
    (hd : d ∈ ({0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13} : Set ℤ)) :
    ∃ a b c₁ c₂ : Bool,
      (d : ℝ) = (if a then 3 else 0) + (if b then 2 else 0) +
        (if c₁ then 4 else 0) + (if c₂ then 4 else 0) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨false, false, false, false, by norm_num⟩
  · exact ⟨false, true, false, false, by norm_num⟩
  · exact ⟨true, false, false, false, by norm_num⟩
  · exact ⟨false, false, true, false, by norm_num⟩
  · exact ⟨true, true, false, false, by norm_num⟩
  · exact ⟨false, true, true, false, by norm_num⟩
  · exact ⟨true, false, true, false, by norm_num⟩
  · exact ⟨false, false, true, true, by norm_num⟩
  · exact ⟨true, true, true, false, by norm_num⟩
  · exact ⟨false, true, true, true, by norm_num⟩
  · exact ⟨true, false, true, true, by norm_num⟩
  · exact ⟨true, true, true, true, by norm_num⟩

/-- Existence of a nonstandard coprime multigeometric digit set with positive Lebesgue measure:
for $m = 4$, $n = 12$, and $k = (1, 8, 16, 16)$, we have $\gcd(k) = 1$, $12 \nmid k_i$,
$|D| = 12$, and $\lambda(E(D, 1/12)) > 0$, yet $D$ misses residue classes modulo $12$ (for instance
$2 \bmod 12$). In particular, positive Lebesgue measure of $E(D, 1/n)$ with $|D| = n$ and
$\gcd(k) = 1$ does not imply that $D$ contains a complete residue system modulo $n$. -/
theorem exists_nonstandard_multigeometric_digitSeriesSet_pos_volume :
    ∃ (m n : ℕ) (k : Fin m → ℕ),
      1 ≤ m ∧ 2 ≤ n ∧ (∀ i, 0 < k i) ∧ (∀ i, ¬ (n ∣ k i)) ∧
      Finset.univ.gcd k = 1 ∧
      let D : Set ℝ :=
        Set.range fun ε : Fin m → Bool ↦ ∑ i : Fin m, if ε i then (k i : ℝ) else 0
      D.ncard = n ∧ 0 < MeasureTheory.volume (digitSeriesSet D (1 / (n : ℝ))) ∧
      ∃ r : Fin n, ∀ ε : Fin m → Bool,
        (∑ i : Fin m, if ε i then k i else 0) % n ≠ (r : ℕ) := by
  let k : Fin 4 → ℕ := ![1, 8, 16, 16]
  let D : Set ℝ := Set.range fun ε : Fin 4 → Bool ↦ ∑ i : Fin 4, if ε i then (k i : ℝ) else 0
  refine ⟨4, 12, k, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · exact Nat.eq_one_of_dvd_one (Finset.gcd_dvd (Finset.mem_univ (0 : Fin 4)))
  · let Dnat : Finset ℕ := {0, 1, 8, 9, 16, 17, 24, 25, 32, 33, 40, 41}
    have hD_eq : D = (Nat.cast : ℕ → ℝ) '' (Dnat : Set ℕ) := by
      ext x
      simp only [D, Set.mem_range, Set.mem_image, Finset.mem_coe, Dnat, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨ε, rfl⟩
        refine ⟨∑ i : Fin 4, if ε i then k i else 0, ?_, ?_⟩
        · simp only [Fin.sum_univ_four, k, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> cases ε 3 <;> decide
        · push_cast; exact Finset.sum_congr rfl fun i _ ↦ by cases ε i <;> simp
      · rintro ⟨m, hm, rfl⟩
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨![false, false, false, false], by simp [Fin.sum_univ_four, k]⟩
        · exact ⟨![true, false, false, false], by simp [Fin.sum_univ_four, k]⟩
        · exact ⟨![false, true, false, false], by simp [Fin.sum_univ_four, k]⟩
        · exact ⟨![true, true, false, false], by simp [Fin.sum_univ_four, k]; norm_num⟩
        · exact ⟨![false, false, true, false], by simp [Fin.sum_univ_four, k]⟩
        · exact ⟨![true, false, true, false], by simp [Fin.sum_univ_four, k]; norm_num⟩
        · exact ⟨![false, true, true, false], by simp [Fin.sum_univ_four, k]; norm_num⟩
        · exact ⟨![true, true, true, false], by simp [Fin.sum_univ_four, k]; norm_num⟩
        · exact ⟨![false, false, true, true], by simp [Fin.sum_univ_four, k]; norm_num⟩
        · exact ⟨![true, false, true, true], by simp [Fin.sum_univ_four, k]; norm_num⟩
        · exact ⟨![false, true, true, true], by simp [Fin.sum_univ_four, k]; norm_num⟩
        · exact ⟨![true, true, true, true], by simp [Fin.sum_univ_four, k]; norm_num⟩
    change D.ncard = 12
    rw [hD_eq, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset]
    decide
  · let D' : Set ℤ := {0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13}
    have hD'_fin : D'.Finite := Set.toFinite _
    have hD'_res : ∀ r : Fin 12, ∃ d ∈ D', d % (12 : ℤ) = (r : ℤ) := fun r ↦ by
      fin_cases r
      · exact ⟨0, by simp [D'], by decide⟩
      · exact ⟨13, by simp [D'], by decide⟩
      · exact ⟨2, by simp [D'], by decide⟩
      · exact ⟨3, by simp [D'], by decide⟩
      · exact ⟨4, by simp [D'], by decide⟩
      · exact ⟨5, by simp [D'], by decide⟩
      · exact ⟨6, by simp [D'], by decide⟩
      · exact ⟨7, by simp [D'], by decide⟩
      · exact ⟨8, by simp [D'], by decide⟩
      · exact ⟨9, by simp [D'], by decide⟩
      · exact ⟨10, by simp [D'], by decide⟩
      · exact ⟨11, by simp [D'], by decide⟩
    have hvol_D' : 1 ≤ MeasureTheory.volume
        (digitSeriesSet ((Int.cast : ℤ → ℝ) '' D') (1 / (12 : ℝ))) :=
      one_le_volume_digitSeriesSet_of_completeResidue (n := 12) (by omega) hD'_fin hD'_res
    have hsub : digitSeriesSet ((Int.cast : ℤ → ℝ) '' D') (1 / (12 : ℝ)) ⊆
        (fun y : ℝ ↦ (3 : ℝ)⁻¹ * y) ⁻¹' digitSeriesSet D (1 / (12 : ℝ)) := by
      intro x hx
      rw [mem_digitSeriesSet_iff] at hx
      rw [Set.mem_preimage, mem_digitSeriesSet_iff]
      obtain ⟨τ, hτ⟩ := hx
      have hdecomp : ∀ i : ℕ, ∃ a b c₁ c₂ : Bool,
          (τ i : ℝ) = (if a then 3 else 0) + (if b then 2 else 0) +
            (if c₁ then 4 else 0) + (if c₂ then 4 else 0) := fun i ↦ by
        obtain ⟨d, hd, hdeq⟩ := (τ i).2
        rw [← hdeq]
        exact nonstandard_digit_decomp d hd
      choose a b c₁ c₂ hτeq using hdecomp
      let b' : ℕ → Bool := fun i ↦ match i with | 0 => false | j + 1 => b j
      let c₁' : ℕ → Bool := fun i ↦ match i with | 0 => false | j + 1 => c₁ j
      let c₂' : ℕ → Bool := fun i ↦ match i with | 0 => false | j + 1 => c₂ j
      let σ_mem : ∀ i : ℕ,
          (if a i then (1 : ℝ) else 0) + (if b' i then 8 else 0) +
            (if c₁' i then 16 else 0) + (if c₂' i then 16 else 0) ∈ D := fun i ↦ by
        refine ⟨![a i, b' i, c₁' i, c₂' i], ?_⟩
        simp only [Fin.sum_univ_four, k, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num
      let σ : ℕ → D := fun i ↦ ⟨_, σ_mem i⟩
      have hq12 : |(1 / (12 : ℝ))| < 1 := by norm_num
      have hsum_bool : ∀ (f : ℕ → Bool) (C : ℝ),
          Summable (fun i : ℕ ↦ (if f i then C else 0) * (1 / (12 : ℝ)) ^ (i + 1)) := fun f C ↦ by
        refine Summable.of_norm_bounded
          ((summable_geometric_of_abs_lt_one (by rwa [abs_abs])).mul_left (|C| * (1 / 12)))
          fun i ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 1 / 12),
          pow_succ']
        have hfc : |if f i then C else 0| ≤ |C| := by cases f i <;> simp
        calc |if f i then C else 0| * (1 / 12 * (1 / 12) ^ i)
            ≤ |C| * (1 / 12 * (1 / 12) ^ i) := by gcongr
          _ = |C| * (1 / 12) * (1 / 12) ^ i := by ring
      have ha_sum := (hsum_bool a 3).hasSum
      have hb_sum := (hsum_bool b 2).hasSum
      have hc₁_sum := (hsum_bool c₁ 4).hasSum
      have hc₂_sum := (hsum_bool c₂ 4).hasSum
      have hx_eq : x = (∑' i, (if a i then (3 : ℝ) else 0) * (1 / 12) ^ (i + 1)) +
          (∑' i, (if b i then (2 : ℝ) else 0) * (1 / 12) ^ (i + 1)) +
          (∑' i, (if c₁ i then (4 : ℝ) else 0) * (1 / 12) ^ (i + 1)) +
          (∑' i, (if c₂ i then (4 : ℝ) else 0) * (1 / 12) ^ (i + 1)) := by
        have htot : HasSum (fun i : ℕ ↦ (τ i : ℝ) * (1 / 12) ^ (i + 1)) _ :=
          (((ha_sum.add hb_sum).add hc₁_sum).add hc₂_sum).congr_fun fun i ↦ by
            rw [hτeq i]; ring
        exact hτ.unique htot
      have hshift_b : HasSum (fun i : ℕ ↦ (if b' i then (24 : ℝ) else 0) * (1 / 12) ^ (i + 1))
          (∑' i, (if b i then (2 : ℝ) else 0) * (1 / 12) ^ (i + 1)) := by
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, b', Bool.false_eq_true, ↓reduceIte, zero_mul, sub_zero]
        refine hb_sum.congr_fun fun j ↦ ?_
        split_ifs <;> (rw [pow_succ]; ring)
      have hshift_c₁ : HasSum (fun i : ℕ ↦ (if c₁' i then (48 : ℝ) else 0) * (1 / 12) ^ (i + 1))
          (∑' i, (if c₁ i then (4 : ℝ) else 0) * (1 / 12) ^ (i + 1)) := by
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, c₁', Bool.false_eq_true, ↓reduceIte, zero_mul, sub_zero]
        refine hc₁_sum.congr_fun fun j ↦ ?_
        split_ifs <;> (rw [pow_succ]; ring)
      have hshift_c₂ : HasSum (fun i : ℕ ↦ (if c₂' i then (48 : ℝ) else 0) * (1 / 12) ^ (i + 1))
          (∑' i, (if c₂ i then (4 : ℝ) else 0) * (1 / 12) ^ (i + 1)) := by
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, c₂', Bool.false_eq_true, ↓reduceIte, zero_mul, sub_zero]
        refine hc₂_sum.congr_fun fun j ↦ ?_
        split_ifs <;> (rw [pow_succ]; ring)
      have h3σ : HasSum (fun i : ℕ ↦ 3 * ((σ i : ℝ) * (1 / 12) ^ (i + 1))) x := by
        rw [hx_eq]
        refine (((ha_sum.add hshift_b).add hshift_c₁).add hshift_c₂).congr_fun fun i ↦ ?_
        dsimp only [σ]
        split_ifs <;> ring
      refine ⟨σ, ?_⟩
      refine (h3σ.mul_left (3 : ℝ)⁻¹).congr_fun fun i ↦ ?_
      ring
    have hvol_le : (1 : ENNReal) ≤
        MeasureTheory.volume
          ((fun y : ℝ ↦ (3 : ℝ)⁻¹ * y) ⁻¹' digitSeriesSet D (1 / (12 : ℝ))) :=
      hvol_D'.trans (MeasureTheory.measure_mono hsub)
    rw [Real.volume_preimage_mul_left (by norm_num : (3 : ℝ)⁻¹ ≠ 0)] at hvol_le
    refine pos_iff_ne_zero.mpr fun hzero ↦ ?_
    change MeasureTheory.volume (digitSeriesSet D (1 / (12 : ℝ))) = 0 at hzero
    rw [hzero, mul_zero] at hvol_le
    exact not_lt_of_ge hvol_le zero_lt_one
  · refine ⟨⟨2, by omega⟩, fun ε ↦ ?_⟩
    simp only [Fin.sum_univ_four, k, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> cases ε 3 <;> decide

end DigitSeries

end PaperLib.Dynamics
