module

public import PaperLib.Combinatorics.SetFamily.ManickamMiklosSinghi
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Hypergeometric.Sampling

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Mean $k$-Subset Sums and the Aydinian–Blinovsky Conjecture

This module develops the probabilistic finite-population $k$-subset-sum model on top of the
canonical Manickam–Miklós–Singhi carriers in
`PaperLib.Combinatorics.SetFamily.ManickamMiklosSinghi`, states the open Aydinian–Blinovsky
conjecture, constructs the extremal two-value zero-mean populations `Finset.extremalZeroMeanPop`,
and proves unconditional base-case and sharpness results:

1. **Uniform $k$-subset-sum probability**: `Finset.kSubsetSumNonnegProb` (defined directly from
   `Finset.nonnegSumPowersetCard`) and `Finset.kSubsetSumProb` (single-value mass), together with
   the canonical measure bridge `Finset.uniformOn_kSubset_real_sum_nonneg` linking to
   `ProbabilityTheory.uniformOn` and equivalence invariance
   `Finset.kSubsetSumNonnegProb_map_equiv`.
2. **Probabilistic MMS bridge and Aydinian–Blinovsky conjecture**: equivalences
   `Finset.manickamMiklosSinghiAt_iff_kSubsetSumNonnegProb` and
   `Finset.manickamMiklosSinghiConjecture_iff_kSubsetSumNonnegProb` bridging canonical
   `Finset.ManickamMiklosSinghiAt` and `Finset.ManickamMiklosSinghiConjecture` to
   `Finset.kSubsetSumNonnegProb`, the open predicates `Finset.AydinianBlinovskyConjectureAt` and
   `Finset.AydinianBlinovskyConjecture`, and the conditional hypergeometric tail reduction
   `Finset.manickamMiklosSinghiAt_of_aydinianBlinovsky`.
3. **Extremal two-value zero-mean populations $P_i$**: `Finset.extremalZeroMeanPop` (having `i`
   entries equal to `1 / i` and `n - i` entries equal to `-1 / (n - i)`), zero-mean and
   non-triviality identities, exact hypergeometric law bridge
   `Finset.kSubsetSumNonnegProb_extremalZeroMeanPop`, and $P_1$ equality attainment `k / n`.
4. **Unconditional base case and threshold sharpness**: the probabilistic $k = 1$ bound
   `Finset.kSubsetSumNonnegProb_one_ge_inv`, the exact formula for $P_{3k-2}$ at $n = 3k + 1$
   showing equality with $k / n$ at $k \in \{1, 2\}$ and strict inequality `< k / n` for all
   $k \ge 3$, and the sharpness family `Finset.not_manickamMiklosSinghiAt_three_mul_add_one`
   refuting `Finset.ManickamMiklosSinghiAt (3 * k + 1) k` for every $k \ge 3$.

## Main declarations

- `Finset.kSubsetSumProb`, `Finset.kSubsetSumNonnegProb`,
  `Finset.uniformOn_kSubset_real_sum_nonneg`, `Finset.kSubsetSumNonnegProb_map_equiv`.
- `Finset.manickamMiklosSinghiAt_iff_kSubsetSumNonnegProb`,
  `Finset.manickamMiklosSinghiConjecture_iff_kSubsetSumNonnegProb`.
- `Finset.AydinianBlinovskyConjectureAt`, `Finset.AydinianBlinovskyConjecture`,
  `Finset.aydinianBlinovskyConjectureAt_iff_min'`,
  `Finset.manickamMiklosSinghiAt_of_aydinianBlinovsky`.
- `Finset.extremalZeroMeanPop`, `Finset.sum_extremalZeroMeanPop`,
  `Finset.sum_abs_extremalZeroMeanPop`, `Finset.sum_subset_extremalZeroMeanPop_eq`,
  `Finset.kSubsetSumNonnegProb_extremalZeroMeanPop`,
  `Finset.kSubsetSumNonnegProb_extremalZeroMeanPop_one`.
- `Finset.kSubsetSumNonnegProb_one_ge_inv`,
  `Finset.kSubsetSumNonnegProb_extremalZeroMeanPop_three_mul_sub_two`,
  `Finset.kSubsetSumNonnegProb_extremalZeroMeanPop_eq_at_one`,
  `Finset.kSubsetSumNonnegProb_extremalZeroMeanPop_eq_at_two`,
  `Finset.kSubsetSumNonnegProb_extremalZeroMeanPop_lt_of_three_le`,
  `Finset.not_manickamMiklosSinghiAt_three_mul_add_one`.
-/

public section

open scoped BigOperators ENNReal Finset
open MeasureTheory ProbabilityTheory

namespace Finset

/-! ### 1. Uniform $k$-subset sums, MMS bridge, and Aydinian–Blinovsky conjecture -/

section SubsetSumProb

/-- Point mass $\mathbb{P}(X_P = s)$ when sampling `k` elements uniformly without replacement
from `x : α → ℝ`. -/
noncomputable def kSubsetSumProb {α : Type*} [Fintype α] (k : ℕ) (x : α → ℝ) (s : ℝ) : ℝ := by
  classical
  exact (#((Finset.univ.powersetCard k).filter fun F ↦ ∑ a ∈ F, x a = s) : ℝ) /
    ((Fintype.card α).choose k : ℝ)

/-- Definitional unfolding of `Finset.kSubsetSumProb`. -/
theorem kSubsetSumProb_def {α : Type*} [Fintype α] (k : ℕ) (x : α → ℝ) (s : ℝ) :
    kSubsetSumProb k x s =
      by
        classical
        exact (#((Finset.univ.powersetCard k).filter fun F ↦ ∑ a ∈ F, x a = s) : ℝ) /
          ((Fintype.card α).choose k : ℝ) := by
  rfl

/-- Nonnegative-tail probability $\mathbb{P}(X_P \ge 0)$ when sampling `k` elements uniformly
without replacement from `x : α → ℝ`, expressed directly via `Finset.nonnegSumPowersetCard`. -/
noncomputable def kSubsetSumNonnegProb {α : Type*} [Fintype α] (k : ℕ) (x : α → ℝ) : ℝ :=
  (#(nonnegSumPowersetCard k x) : ℝ) / ((Fintype.card α).choose k : ℝ)

/-- Definitional unfolding of `Finset.kSubsetSumNonnegProb`. -/
theorem kSubsetSumNonnegProb_def {α : Type*} [Fintype α] (k : ℕ) (x : α → ℝ) :
    kSubsetSumNonnegProb k x =
      (#(nonnegSumPowersetCard k x) : ℝ) / ((Fintype.card α).choose k : ℝ) := by
  rfl

/-- Bridge between Mathlib's `ProbabilityTheory.uniformOn` on $k$-subsets and
`Finset.kSubsetSumNonnegProb`. -/
theorem uniformOn_kSubset_real_sum_nonneg {α : Type*} [Fintype α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    (k : ℕ) (x : α → ℝ) :
    (uniformOn ((Finset.univ : Finset α).powersetCard k : Set (Finset α))).real
        {F : Finset α | 0 ≤ ∑ a ∈ F, x a} = kSubsetSumNonnegProb k x := by
  classical
  let s : Finset (Finset α) := Finset.univ.powersetCard k
  let t : Finset (Finset α) := nonnegSumPowersetCard k x
  have hinter :
      (s : Set (Finset α)) ∩ {F : Finset α | 0 ≤ ∑ a ∈ F, x a} = (t : Set (Finset α)) := by
    ext F
    simp [s, t, mem_nonnegSumPowersetCard, Finset.mem_powersetCard]
  rw [Measure.real, ← uniformOn_inter_self s.finite_toSet, hinter, uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (nonnegSumPowersetCard_subset_powersetCard k x),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Finset.card_powersetCard, Finset.card_univ, kSubsetSumNonnegProb_def]

/-- Equivalence invariance of `Finset.kSubsetSumNonnegProb`. -/
theorem kSubsetSumNonnegProb_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (k : ℕ) (y : β → ℝ) :
    kSubsetSumNonnegProb k (y ∘ e) = kSubsetSumNonnegProb k y := by
  rw [kSubsetSumNonnegProb_def, kSubsetSumNonnegProb_def, Fintype.card_congr e,
    card_nonnegSumPowersetCard_comp_equiv]

end SubsetSumProb

section Conjectures

private lemma choose_pred_mul_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n - 1).choose (k - 1) * n = k * n.choose k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ n - 1 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial hkn
  rw [show (n - 1) - (k - 1) = n - k by omega] at h1
  have hfn : n.factorial = n * (n - 1).factorial := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.factorial_succ]
    simp
  have hfk : k.factorial = k * (k - 1).factorial := by
    rw [← Nat.sub_add_cancel hk, Nat.factorial_succ]
    simp
  have hmul : ((n - 1).choose (k - 1) * n) * ((k - 1).factorial * (n - k).factorial) =
      (k * n.choose k) * ((k - 1).factorial * (n - k).factorial) := by
    calc ((n - 1).choose (k - 1) * n) * ((k - 1).factorial * (n - k).factorial)
        = ((n - 1).choose (k - 1) * (k - 1).factorial * (n - k).factorial) * n := by ring
      _ = (n - 1).factorial * n := by rw [h1]
      _ = n.factorial := by rw [hfn]; ring
      _ = n.choose k * k.factorial * (n - k).factorial := by rw [← h2]
      _ = (k * n.choose k) * ((k - 1).factorial * (n - k).factorial) := by
          rw [hfk]; ring
  exact Nat.mul_right_cancel
    (mul_pos (Nat.factorial_pos (k - 1)) (Nat.factorial_pos (n - k))) hmul

/-- Probabilistic characterization of canonical `Finset.ManickamMiklosSinghiAt n k`: for
`1 ≤ k ≤ n`, the count bound `(n - 1).choose (k - 1) ≤ #(nonnegSumPowersetCard k x)` is equivalent
to `(k : ℝ) / n ≤ kSubsetSumNonnegProb k x`. -/
theorem manickamMiklosSinghiAt_iff_kSubsetSumNonnegProb {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ManickamMiklosSinghiAt n k ↔
      ∀ x : Fin n → ℝ, ∑ i, x i = 0 → (k : ℝ) / n ≤ kSubsetSumNonnegProb k x := by
  rw [manickamMiklosSinghiAt_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [kSubsetSumNonnegProb_def, Fintype.card_fin]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hidR : ((n - 1).choose (k - 1) : ℝ) * n = (k : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast choose_pred_mul_eq hk hkn
  rw [div_le_div_iff₀ hn_pos hch_pos, ← hidR, mul_le_mul_iff_left₀ hn_pos, Nat.cast_le]

/-- Probabilistic characterization of canonical `Finset.ManickamMiklosSinghiConjecture`: for all
`1 ≤ k` and `4 * k ≤ n`, every zero-mean `x : Fin n → ℝ` satisfies
`(k : ℝ) / n ≤ kSubsetSumNonnegProb k x`. -/
theorem manickamMiklosSinghiConjecture_iff_kSubsetSumNonnegProb :
    ManickamMiklosSinghiConjecture ↔
      ∀ ⦃n k : ℕ⦄, 1 ≤ k → 4 * k ≤ n →
        ∀ x : Fin n → ℝ, ∑ i, x i = 0 → (k : ℝ) / n ≤ kSubsetSumNonnegProb k x := by
  rw [manickamMiklosSinghiConjecture_iff]
  refine ⟨fun h n k hk h4k ↦
      (manickamMiklosSinghiAt_iff_kSubsetSumNonnegProb hk (by omega)).mp (h (by omega) hk h4k),
    fun h n k _ hk h4k ↦
      (manickamMiklosSinghiAt_iff_kSubsetSumNonnegProb hk (by omega)).mpr (h hk h4k)⟩

/-- The Aydinian–Blinovsky conjecture at fixed parameters `(n, k)`: for `2 ≤ n` and `1 ≤ k < n`,
every zero-mean real population of length `n` has $\mathbb{P}(X_P \ge 0)$ bounded below by
$\min_{i \in [n - 1]} \mathbb{P}(H_i \ge i k / n)$ where
$H_i \sim \mathrm{Hyp}(n, i, k)$. -/
def AydinianBlinovskyConjectureAt (n k : ℕ) : Prop :=
  2 ≤ n → 1 ≤ k → k < n →
    ∀ x : Fin n → ℝ, ∑ i, x i = 0 →
      ∃ i ∈ Finset.Ico 1 n,
        (TauCeti.Probability.hypergeometricMeasure n i k).real
          {m : ℕ | (i * k : ℝ) / n ≤ m} ≤ kSubsetSumNonnegProb k x

/-- Definitional unfolding of `Finset.AydinianBlinovskyConjectureAt`. -/
theorem aydinianBlinovskyConjectureAt_def (n k : ℕ) :
    AydinianBlinovskyConjectureAt n k =
      (2 ≤ n → 1 ≤ k → k < n →
        ∀ x : Fin n → ℝ, ∑ i, x i = 0 →
          ∃ i ∈ Finset.Ico 1 n,
            (TauCeti.Probability.hypergeometricMeasure n i k).real
              {m : ℕ | (i * k : ℝ) / n ≤ m} ≤ kSubsetSumNonnegProb k x) := by
  rfl

/-- Characterization of `Finset.AydinianBlinovskyConjectureAt` in terms of `Finset.min'` over
`Finset.Ico 1 n`. -/
theorem aydinianBlinovskyConjectureAt_iff_min' (n k : ℕ) :
    AydinianBlinovskyConjectureAt n k ↔
      ∀ (hn : 2 ≤ n), 1 ≤ k → k < n →
        ∀ x : Fin n → ℝ, ∑ i, x i = 0 →
          ((Finset.Ico 1 n).image fun i ↦
              (TauCeti.Probability.hypergeometricMeasure n i k).real
                {m : ℕ | (i * k : ℝ) / n ≤ m}).min'
            (Finset.Nonempty.image ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn⟩⟩ _) ≤
            kSubsetSumNonnegProb k x := by
  refine ⟨fun h hn hk hkn x hx ↦ ?_, fun h hn hk hkn x hx ↦ ?_⟩
  · obtain ⟨i, hi, hle⟩ := h hn hk hkn x hx
    exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)).trans hle
  · have hmem := Finset.min'_mem _
      (Finset.Nonempty.image ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn⟩⟩
        fun i ↦ (TauCeti.Probability.hypergeometricMeasure n i k).real
          {m : ℕ | (i * k : ℝ) / n ≤ m})
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
    exact ⟨i, hi, heq.symm ▸ h hn hk hkn x hx⟩

/-- The global Aydinian–Blinovsky conjecture across all `(n, k)`. -/
def AydinianBlinovskyConjecture : Prop :=
  ∀ n k : ℕ, AydinianBlinovskyConjectureAt n k

/-- Definitional unfolding of `Finset.AydinianBlinovskyConjecture`. -/
theorem aydinianBlinovskyConjecture_def :
    AydinianBlinovskyConjecture = ∀ n k : ℕ, AydinianBlinovskyConjectureAt n k := by
  rfl

end Conjectures

/-! ### 2. Extremal zero-mean populations $P_i$ and hypergeometric bridge -/

section ExtremalPopulations

/-- The extremal two-value zero-mean population $P_i$ of length `n` consisting of `i` copies of
`1 / i` followed by `n - i` copies of `-1 / (n - i)`. -/
noncomputable def extremalZeroMeanPop (n i : ℕ) : Fin n → ℝ :=
  fun r ↦ if r.val < i then (1 : ℝ) / i else -(1 : ℝ) / (n - i : ℕ)

/-- Definitional unfolding of `Finset.extremalZeroMeanPop`. -/
theorem extremalZeroMeanPop_def (n i : ℕ) :
    extremalZeroMeanPop n i =
      fun r : Fin n ↦ if r.val < i then (1 : ℝ) / i else -(1 : ℝ) / (n - i : ℕ) := by
  rfl

/-- Pointwise evaluation of `Finset.extremalZeroMeanPop`. -/
@[simp]
theorem extremalZeroMeanPop_apply (n i : ℕ) (r : Fin n) :
    extremalZeroMeanPop n i r =
      if r.val < i then (1 : ℝ) / i else -(1 : ℝ) / (n - i : ℕ) := by
  rfl

private lemma card_filter_val_lt (n i : ℕ) (hin : i ≤ n) :
    #(Finset.univ.filter fun r : Fin n ↦ r.val < i) = i := by
  have him : (Finset.univ.filter fun r : Fin n ↦ r.val < i).image Fin.val = Finset.range i := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨r, hr, hx⟩ ↦ hx ▸ hr, fun hx ↦ ⟨⟨x, hx.trans_le hin⟩, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]

private lemma card_filter_not_val_lt (n i : ℕ) (hin : i ≤ n) :
    #(Finset.univ.filter fun r : Fin n ↦ ¬ r.val < i) = n - i := by
  have hdisj : Disjoint (Finset.univ.filter fun r : Fin n ↦ r.val < i)
      (Finset.univ.filter fun r : Fin n ↦ ¬ r.val < i) := by
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    rw [Finset.mem_filter] at hr₁ hr₂
    exact hr₂.2 hr₁.2
  have huniv : Finset.univ.filter (fun r : Fin n ↦ r.val < i) ∪
      Finset.univ.filter (fun r : Fin n ↦ ¬ r.val < i) = Finset.univ := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hr : r.val < i <;> simp [hr]
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [huniv, Finset.card_univ, Fintype.card_fin, card_filter_val_lt n i hin] at hsum
  omega

/-- For `1 ≤ i < n`, `Finset.extremalZeroMeanPop n i` has zero total sum. -/
theorem sum_extremalZeroMeanPop {n i : ℕ} (hi₁ : 1 ≤ i) (hin : i < n) :
    ∑ r : Fin n, extremalZeroMeanPop n i r = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun r : Fin n ↦ r.val < i)]
  have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < i), extremalZeroMeanPop n i r =
      1 := by
    have hconst : ∀ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < i),
        extremalZeroMeanPop n i r = (1 : ℝ) / i := fun r hr ↦ by
      rw [Finset.mem_filter] at hr
      simp [hr.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_val_lt n i hin.le,
      nsmul_eq_mul, mul_one_div, div_self (Nat.cast_ne_zero.mpr (by omega))]
  have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬ r.val < i), extremalZeroMeanPop n i r =
      -1 := by
    have hconst : ∀ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬ r.val < i),
        extremalZeroMeanPop n i r = -(1 : ℝ) / (n - i : ℕ) := fun r hr ↦ by
      rw [Finset.mem_filter] at hr
      simp [hr.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_not_val_lt n i hin.le,
      nsmul_eq_mul, mul_div_assoc', mul_neg_one, neg_div,
      div_self (Nat.cast_ne_zero.mpr (by omega))]
  linarith

/-- For `1 ≤ i < n`, `Finset.extremalZeroMeanPop n i` is nontrivial (`∑ |x_r| = 2 > 0`). -/
theorem sum_abs_extremalZeroMeanPop {n i : ℕ} (hi₁ : 1 ≤ i) (hin : i < n) :
    ∑ r : Fin n, |extremalZeroMeanPop n i r| = 2 := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun r : Fin n ↦ r.val < i)]
  have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < i),
      |extremalZeroMeanPop n i r| = 1 := by
    have hconst : ∀ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < i),
        |extremalZeroMeanPop n i r| = (1 : ℝ) / i := fun r hr ↦ by
      rw [Finset.mem_filter] at hr
      simp [hr.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_val_lt n i hin.le,
      nsmul_eq_mul, mul_one_div, div_self (Nat.cast_ne_zero.mpr (by omega))]
  have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬ r.val < i),
      |extremalZeroMeanPop n i r| = 1 := by
    have hconst : ∀ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬ r.val < i),
        |extremalZeroMeanPop n i r| = (1 : ℝ) / (n - i : ℕ) := fun r hr ↦ by
      rw [Finset.mem_filter] at hr
      simp only [extremalZeroMeanPop_apply, hr.2, ↓reduceIte, neg_div, abs_neg]
      exact abs_of_nonneg (by positivity)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_not_val_lt n i hin.le,
      nsmul_eq_mul, mul_one_div, div_self (Nat.cast_ne_zero.mpr (by omega))]
  linarith

/-- Exact algebraic formula for the subset sum of `Finset.extremalZeroMeanPop n i` over `F` in
terms of `j = #(F.filter (·.val < i))`:
$\sum_{r \in F} (P_i)_r = \frac{n}{i (n - i)} (j - \frac{i |F|}{n})$. -/
theorem sum_subset_extremalZeroMeanPop_eq {n i : ℕ} (hi₁ : 1 ≤ i) (hin : i < n)
    (F : Finset (Fin n)) :
    ∑ r ∈ F, extremalZeroMeanPop n i r =
      (n : ℝ) / ((i : ℝ) * ((n - i : ℕ) : ℝ)) *
        ((#(F.filter fun r : Fin n ↦ r.val < i) : ℝ) - (i : ℝ) * (#F : ℝ) / n) := by
  let A : Finset (Fin n) := F.filter fun r ↦ r.val < i
  let B : Finset (Fin n) := F.filter fun r ↦ ¬ r.val < i
  have hpart : F = A ∪ B := by
    ext r
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    by_cases hr : r.val < i <;> simp [hr]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro r hr₁ hr₂
    exact (Finset.mem_filter.mp hr₂).2 (Finset.mem_filter.mp hr₁).2
  have hcard : #A + #B = #F := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hpart]
  have hsum_A : ∑ r ∈ A, extremalZeroMeanPop n i r = (#A : ℝ) / i := by
    have hconst : ∀ r ∈ A, extremalZeroMeanPop n i r = (1 : ℝ) / i := fun r hr ↦ by
      simp [(Finset.mem_filter.mp hr).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hsum_B : ∑ r ∈ B, extremalZeroMeanPop n i r = -((#B : ℝ) / ((n - i : ℕ) : ℝ)) := by
    have hconst : ∀ r ∈ B, extremalZeroMeanPop n i r = -(1 : ℝ) / ((n - i : ℕ) : ℝ) := fun r hr ↦ by
      simp [(Finset.mem_filter.mp hr).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_div_assoc',
      mul_neg_one, neg_div]
  have hsplit :
      ∑ r ∈ F, extremalZeroMeanPop n i r = (#A : ℝ) / i - (#B : ℝ) / ((n - i : ℕ) : ℝ) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj, hsum_A, hsum_B, sub_eq_add_neg]
  rw [hsplit]
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hni_ne : ((n - i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB_eq : (#B : ℝ) = (#F : ℝ) - #A := by
    have : (#A : ℝ) + (#B : ℝ) = (#F : ℝ) := by exact_mod_cast hcard
    linarith
  have hni_cast : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := by rw [Nat.cast_sub hin.le]
  rw [hB_eq]
  field_simp [hi_ne, hni_ne, hn_ne]
  rw [hni_cast]
  ring

/-- Hypergeometric bridge for `Finset.extremalZeroMeanPop n i`: for `1 ≤ i < n`,
$\mathbb{P}(X_{P_i} \ge 0) = \mathbb{P}(H_i \ge i k / n)$ where
$H_i \sim \mathrm{Hyp}(n, i, k)$. -/
theorem kSubsetSumNonnegProb_extremalZeroMeanPop {n i k : ℕ} (hi₁ : 1 ≤ i) (hin : i < n) :
    kSubsetSumNonnegProb k (extremalZeroMeanPop n i) =
      (TauCeti.Probability.hypergeometricMeasure n i k).real
        {m : ℕ | (i * k : ℝ) / n ≤ m} := by
  let _ : MeasurableSpace (Finset (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Finset (Fin n)) := ⟨fun _ ↦ trivial⟩
  let A : Finset (Fin n) := Finset.univ.filter fun r ↦ r.val < i
  have hA_card : #A = i := card_filter_val_lt n i hin.le
  have hlaw : (uniformOn ((Finset.univ : Finset (Fin n)).powersetCard k : Set (Finset (Fin n)))).map
      (fun F ↦ #(F ∩ A)) = TauCeti.Probability.hypergeometricMeasure n i k := by
    have h := Finset.map_card_inter_uniformOn_powersetCard
      (Finset.univ : Finset (Fin n)) A k
    simpa [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hA_card] using h
  have hmeas_nat : MeasurableSet {m : ℕ | (i * k : ℝ) / n ≤ m} := MeasurableSet.of_discrete
  have hae : AEMeasurable (fun F : Finset (Fin n) ↦ #(F ∩ A))
      (uniformOn ((Finset.univ : Finset (Fin n)).powersetCard k : Set (Finset (Fin n)))) :=
    Finset.aemeasurable_uniformOn_finset _ _
  rw [← uniformOn_kSubset_real_sum_nonneg k (extremalZeroMeanPop n i), ← hlaw,
    Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hae hmeas_nat]
  conv_lhs =>
    rw [← uniformOn_inter_self ((Finset.univ : Finset (Fin n)).powersetCard k).finite_toSet]
  conv_rhs =>
    rw [← uniformOn_inter_self ((Finset.univ : Finset (Fin n)).powersetCard k).finite_toSet]
  congr 1
  congr 1
  ext F
  simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, Set.mem_preimage, Set.mem_ofPred_eq]
  refine and_congr_right fun hFk ↦ ?_
  have hfac : 0 < (n : ℝ) / ((i : ℝ) * ((n - i : ℕ) : ℝ)) := by
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi₁
    have hni_pos : (0 : ℝ) < (n - i : ℕ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    positivity
  have hFA : F.filter (fun r : Fin n ↦ r.val < i) = F ∩ A := by
    ext r; simp [A]
  rw [sum_subset_extremalZeroMeanPop_eq hi₁ hin F, hFA, hFk, mul_nonneg_iff_of_pos_left hfac,
    sub_nonneg]

/-- Exact equality attainment for $P_1$: $\mathbb{P}(X_{P_1} \ge 0) = k / n$ whenever
`2 ≤ n` and `1 ≤ k < n`. -/
theorem kSubsetSumNonnegProb_extremalZeroMeanPop_one {n k : ℕ}
    (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hkn : k < n) :
    kSubsetSumNonnegProb k (extremalZeroMeanPop n 1) = (k : ℝ) / n := by
  rw [kSubsetSumNonnegProb_extremalZeroMeanPop (n := n) (i := 1) (k := k) le_rfl (by omega)]
  have hsum := TauCeti.Probability.hypergeometricMeasure_eq_sum_dirac (N := n) (K := 1) (n := k)
    (by omega)
  have hmeas_nat : MeasurableSet {m : ℕ | ((1 : ℕ) * k : ℝ) / n ≤ m} := MeasurableSet.of_discrete
  rw [Measure.real, hsum, _root_.sum_apply]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      (TauCeti.Probability.hypergeometricWeight n 1 k m • Measure.dirac m)
        {m : ℕ | ((1 : ℕ) * k : ℝ) / n ≤ m} =
      if m = 1 then TauCeti.Probability.hypergeometricWeight n 1 k 1 else 0 := fun m hm ↦ by
    rw [smul_apply, smul_eq_mul]
    by_cases hm1 : m = 1
    · subst hm1
      have hle : ((1 : ℕ) * k : ℝ) / n ≤ (1 : ℕ) := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        simp only [Nat.cast_one, one_mul]
        rw [div_le_one hn_pos]
        exact_mod_cast hkn.le
      rw [ite_eq_left rfl, Measure.dirac_apply' _ hmeas_nat,
        Set.indicator_of_mem hle, Pi.one_apply, mul_one]
    · rw [ite_eq_right hm1]
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hnot : ¬ ((1 : ℕ) * k : ℝ) / n ≤ (0 : ℕ) := by
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk₁
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          simp only [Nat.cast_one, one_mul, Nat.cast_zero, not_le]
          exact div_pos hk_pos hn_pos
        rw [Measure.dirac_apply' _ hmeas_nat, Set.indicator_of_notMem hnot, mul_zero]
      · have hw0 : TauCeti.Probability.hypergeometricWeight n 1 k m = 0 := by
          by_contra hne
          have hsupp := (TauCeti.Probability.hypergeometricWeight_ne_zero_iff n 1 k m).mp hne
          omega
        rw [hw0, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (k + 1)) 1,
    ite_eq_left (Finset.mem_range.mpr (by omega)),
    TauCeti.Probability.hypergeometricWeight_of_le hk₁, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.choose_self, Nat.cast_one, one_mul]
  have hch_ne : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hkn.le)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hidR : ((n - 1).choose (k - 1) : ℝ) * n = (k : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast choose_pred_mul_eq hk₁ hkn.le
  rw [div_eq_div_iff hch_ne hn_ne]
  exact hidR

/-- Conditional reduction: if `Finset.AydinianBlinovskyConjectureAt n k` holds (`1 ≤ k < n`) and
every hypergeometric tail `Pr(H_i ≥ i k / n)` (`1 ≤ i < n`) is at least `k / n`, then canonical
`Finset.ManickamMiklosSinghiAt n k` holds. -/
theorem manickamMiklosSinghiAt_of_aydinianBlinovsky {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n)
    (hAB : AydinianBlinovskyConjectureAt n k)
    (htail : ∀ i ∈ Finset.Ico 1 n, (k : ℝ) / n ≤
      (TauCeti.Probability.hypergeometricMeasure n i k).real {m : ℕ | (i * k : ℝ) / n ≤ m}) :
    ManickamMiklosSinghiAt n k := by
  rw [manickamMiklosSinghiAt_iff_kSubsetSumNonnegProb hk hkn.le]
  intro x hx
  obtain ⟨i, hi, hle⟩ := hAB (by omega) hk hkn x hx
  exact (htail i hi).trans hle

end ExtremalPopulations

/-! ### 3. Unconditional $k = 1$ base case, $P_{3k-2}$ analysis, and sharpness -/

section BaseCaseAndSharpness

/-- Unconditional $k = 1$ base case: for every `n ≥ 1` and every zero-mean `x : Fin n → ℝ`,
$\mathbb{P}(X_P \ge 0) \ge 1 / n$. -/
theorem kSubsetSumNonnegProb_one_ge_inv {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → ℝ) (hx : ∑ i, x i = 0) : (1 : ℝ) / n ≤ kSubsetSumNonnegProb 1 x := by
  simpa using (manickamMiklosSinghiAt_iff_kSubsetSumNonnegProb le_rfl hn).mp
    (manickamMiklosSinghiAt_one_right hn) x hx

private lemma choose_three_mul_sub_two_mul_eq (k : ℕ) (hk : 1 ≤ k) :
    (3 * k - 2).choose k * ((3 * k + 1) * (3 * k) * (3 * k - 1)) =
      (3 * k + 1).choose k * ((2 * k + 1) * (2 * k) * (2 * k - 1)) := by
  have hk1 : k ≤ 3 * k - 2 := by omega
  have hk2 : k ≤ 3 * k + 1 := by omega
  have hfac1 := Nat.choose_mul_factorial_mul_factorial hk1
  have hfac2 := Nat.choose_mul_factorial_mul_factorial hk2
  have hsub1 : 3 * k - 2 - k = 2 * k - 2 := by omega
  have hsub2 : 3 * k + 1 - k = 2 * k + 1 := by omega
  rw [hsub1] at hfac1
  rw [hsub2] at hfac2
  have hfact_top : (3 * k + 1).factorial =
      (3 * k + 1) * (3 * k) * (3 * k - 1) * (3 * k - 2).factorial := by
    have h1 : 3 * k + 1 = (3 * k - 2 + 2) + 1 := by omega
    have h2 : 3 * k = (3 * k - 2 + 1) + 1 := by omega
    have h3 : 3 * k - 1 = (3 * k - 2) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, ← h2, h2, Nat.factorial_succ, ← h3, h3,
      Nat.factorial_succ]
    have hc1 : (3 * k - 2 + 2) + 1 = 3 * k + 1 := by omega
    have hc2 : (3 * k - 2 + 1) + 1 = 3 * k := by omega
    have hc3 : (3 * k - 2) + 1 = 3 * k - 1 := by omega
    rw [hc1, hc2, hc3]
    ring
  have hfact_bot : (2 * k + 1).factorial =
      (2 * k + 1) * (2 * k) * (2 * k - 1) * (2 * k - 2).factorial := by
    have h1 : 2 * k + 1 = (2 * k - 2 + 2) + 1 := by omega
    have h2 : 2 * k = (2 * k - 2 + 1) + 1 := by omega
    have h3 : 2 * k - 1 = (2 * k - 2) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, ← h2, h2, Nat.factorial_succ, ← h3, h3,
      Nat.factorial_succ]
    have hc1 : (2 * k - 2 + 2) + 1 = 2 * k + 1 := by omega
    have hc2 : (2 * k - 2 + 1) + 1 = 2 * k := by omega
    have hc3 : (2 * k - 2) + 1 = 2 * k - 1 := by omega
    rw [hc1, hc2, hc3]
    ring
  have hmul : (3 * k - 2).choose k * ((3 * k + 1) * (3 * k) * (3 * k - 1)) *
        (k.factorial * (2 * k + 1).factorial) =
      (3 * k + 1).choose k * ((2 * k + 1) * (2 * k) * (2 * k - 1)) *
        (k.factorial * (2 * k + 1).factorial) := by
    calc (3 * k - 2).choose k * ((3 * k + 1) * (3 * k) * (3 * k - 1)) *
          (k.factorial * (2 * k + 1).factorial)
        = ((3 * k - 2).choose k * k.factorial * (2 * k - 2).factorial) *
            ((3 * k + 1) * (3 * k) * (3 * k - 1)) *
            ((2 * k + 1) * (2 * k) * (2 * k - 1)) := by rw [hfact_bot]; ring
      _ = (3 * k - 2).factorial * ((3 * k + 1) * (3 * k) * (3 * k - 1)) *
            ((2 * k + 1) * (2 * k) * (2 * k - 1)) := by rw [hfac1]
      _ = (3 * k + 1).factorial * ((2 * k + 1) * (2 * k) * (2 * k - 1)) := by
            rw [hfact_top]; ring
      _ = (3 * k + 1).choose k * ((2 * k + 1) * (2 * k) * (2 * k - 1)) *
            (k.factorial * (2 * k + 1).factorial) := by rw [← hfac2]; ring
  exact Nat.mul_right_cancel (mul_pos (Nat.factorial_pos k) (Nat.factorial_pos _)) hmul

/-- Exact closed form for $\mathbb{P}(X_{P_{3k-2}} \ge 0)$ when `n = 3 * k + 1` (`1 ≤ k`):
$\mathbb{P}(X_{P_{3k-2}} \ge 0) = \frac{(2k + 1)(2k)(2k - 1)}{(3k + 1)(3k)(3k - 1)}$. -/
theorem kSubsetSumNonnegProb_extremalZeroMeanPop_three_mul_sub_two {k : ℕ} (hk : 1 ≤ k) :
    kSubsetSumNonnegProb k (extremalZeroMeanPop (3 * k + 1) (3 * k - 2)) =
      (((2 * k + 1 : ℕ) : ℝ) * (2 * k : ℕ) * (2 * k - 1 : ℕ)) /
        (((3 * k + 1 : ℕ) : ℝ) * (3 * k : ℕ) * (3 * k - 1 : ℕ)) := by
  have hi₁ : 1 ≤ 3 * k - 2 := by omega
  have hin : 3 * k - 2 < 3 * k + 1 := by omega
  rw [kSubsetSumNonnegProb_extremalZeroMeanPop hi₁ hin]
  have hsum := TauCeti.Probability.hypergeometricMeasure_eq_sum_dirac
    (N := 3 * k + 1) (K := 3 * k - 2) (n := k) hin.le
  have hmeas_nat : MeasurableSet {m : ℕ | ((3 * k - 2 : ℕ) * k : ℝ) / (3 * k + 1 : ℕ) ≤ m} :=
    MeasurableSet.of_discrete
  rw [Measure.real, hsum, _root_.sum_apply]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      (TauCeti.Probability.hypergeometricWeight (3 * k + 1) (3 * k - 2) k m •
        Measure.dirac m) {m : ℕ | ((3 * k - 2 : ℕ) * k : ℝ) / (3 * k + 1 : ℕ) ≤ m} =
      if m = k then TauCeti.Probability.hypergeometricWeight (3 * k + 1) (3 * k - 2) k k else 0 :=
    fun m hm ↦ by
      rw [smul_apply, smul_eq_mul]
      have hmk : m ≤ k := Finset.mem_range_succ_iff.mp hm
      by_cases hmeq : m = k
      · subst m
        have hle : ((3 * k - 2 : ℕ) * k : ℝ) / (3 * k + 1 : ℕ) ≤ (k : ℕ) := by
          have hn_pos : (0 : ℝ) < (3 * k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_iff₀ hn_pos]
          have hnat : (3 * k - 2) * k ≤ k * (3 * k + 1) := by
            calc (3 * k - 2) * k ≤ (3 * k + 1) * k := Nat.mul_le_mul_right k (by omega)
              _ = k * (3 * k + 1) := mul_comm _ _
          exact_mod_cast hnat
        rw [ite_eq_left rfl, Measure.dirac_apply' _ hmeas_nat,
          Set.indicator_of_mem hle, Pi.one_apply, mul_one]
      · rw [ite_eq_right hmeq]
        have hlt : m < k := lt_of_le_of_ne hmk hmeq
        have hnot : ¬ ((3 * k - 2 : ℕ) * k : ℝ) / (3 * k + 1 : ℕ) ≤ (m : ℕ) := by
          have hn_pos : (0 : ℝ) < (3 * k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_iff₀ hn_pos, not_le]
          have hm_le : m ≤ k - 1 := by omega
          have hnat : m * (3 * k + 1) < (3 * k - 2) * k := by
            calc m * (3 * k + 1) ≤ (k - 1) * (3 * k + 1) := Nat.mul_le_mul_right _ hm_le
              _ < (3 * k - 2) * k := by
                  zify [hk, (by omega : 2 ≤ 3 * k)]
                  nlinarith
          exact_mod_cast hnat
        rw [Measure.dirac_apply' _ hmeas_nat, Set.indicator_of_notMem hnot, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (k + 1)) k,
    ite_eq_left (Finset.mem_range.mpr (by omega)),
    TauCeti.Probability.hypergeometricWeight_of_le le_rfl, Nat.sub_self, Nat.choose_zero_right,
    Nat.cast_one, mul_one, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hch_ne : ((3 * k + 1).choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
  have hden_ne : (((3 * k + 1 : ℕ) : ℝ) * (3 * k : ℕ) * (3 * k - 1 : ℕ)) ≠ 0 := by
    have : (0 : ℝ) < ((3 * k + 1 : ℕ) : ℝ) * (3 * k : ℕ) * (3 * k - 1 : ℕ) := by
      have h1 : (0 : ℝ) < (3 * k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have h2 : (0 : ℝ) < (3 * k : ℕ) := Nat.cast_pos.mpr (by omega)
      have h3 : (0 : ℝ) < (3 * k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      positivity
    exact this.ne'
  rw [div_eq_div_iff hch_ne hden_ne, mul_comm (((2 * k + 1 : ℕ) : ℝ) * _ * _)]
  exact_mod_cast choose_three_mul_sub_two_mul_eq k hk

/-- At `k = 1` (`n = 4`), $P_{3k-2} = P_1$ attains exact equality
$\mathbb{P}(X_{P_1} \ge 0) = 1 / 4$. -/
theorem kSubsetSumNonnegProb_extremalZeroMeanPop_eq_at_one :
    kSubsetSumNonnegProb 1 (extremalZeroMeanPop (3 * 1 + 1) (3 * 1 - 2)) = (1 : ℝ) / 4 ∧
      kSubsetSumNonnegProb 1 (extremalZeroMeanPop (3 * 1 + 1) (3 * 1 - 2)) =
        kSubsetSumNonnegProb 1 (extremalZeroMeanPop 4 1) := by
  refine ⟨?_, rfl⟩
  simpa using kSubsetSumNonnegProb_extremalZeroMeanPop_one (n := 4) (k := 1)
    (by omega) le_rfl (by omega)

/-- At `k = 2` (`n = 7`), $P_{3k-2} = P_4$ attains exact equality
$\mathbb{P}(X_{P_4} \ge 0) = 2 / 7 = \mathbb{P}(X_{P_1} \ge 0)$. -/
theorem kSubsetSumNonnegProb_extremalZeroMeanPop_eq_at_two :
    kSubsetSumNonnegProb 2 (extremalZeroMeanPop 7 4) = (2 : ℝ) / 7 ∧
      kSubsetSumNonnegProb 2 (extremalZeroMeanPop 7 4) =
        kSubsetSumNonnegProb 2 (extremalZeroMeanPop 7 1) := by
  have h1 := kSubsetSumNonnegProb_extremalZeroMeanPop_one (n := 7) (k := 2)
    (by omega) (by omega) (by omega)
  have h2 := kSubsetSumNonnegProb_extremalZeroMeanPop_three_mul_sub_two (k := 2) (by omega)
  norm_num at h1 h2
  exact ⟨h2, by linarith⟩

/-- For every `k ≥ 3` (`n = 3 * k + 1`), $P_{3k-2}$ satisfies the strict inequality
$\mathbb{P}(X_{P_{3k-2}} \ge 0) < k / n = \mathbb{P}(X_{P_1} \ge 0)$. -/
theorem kSubsetSumNonnegProb_extremalZeroMeanPop_lt_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    kSubsetSumNonnegProb k (extremalZeroMeanPop (3 * k + 1) (3 * k - 2)) <
      kSubsetSumNonnegProb k (extremalZeroMeanPop (3 * k + 1) 1) := by
  rw [kSubsetSumNonnegProb_extremalZeroMeanPop_three_mul_sub_two (by omega),
    kSubsetSumNonnegProb_extremalZeroMeanPop_one (by omega) (by omega) (by omega)]
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hc2 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc3 : ((3 * k - 1 : ℕ) : ℝ) = 3 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc2, hc3]
  push_cast
  have hden1 : (0 : ℝ) < ((3 * (k : ℝ) + 1) * (3 * (k : ℝ)) * (3 * (k : ℝ) - 1)) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hden2 : (0 : ℝ) < 3 * (k : ℝ) + 1 := by linarith
  rw [div_lt_div_iff₀ hden1 hden2]
  nlinarith

/-- Sharpness family below the $n \ge 4k$ threshold: for every `k ≥ 3`, canonical
`Finset.ManickamMiklosSinghiAt (3 * k + 1) k` fails, witnessed by the zero-mean two-value
population `Finset.extremalZeroMeanPop (3 * k + 1) (3 * k - 2)`. -/
theorem not_manickamMiklosSinghiAt_three_mul_add_one {k : ℕ} (hk : 3 ≤ k) :
    ¬ ManickamMiklosSinghiAt (3 * k + 1) k := by
  rw [manickamMiklosSinghiAt_iff_kSubsetSumNonnegProb (by omega) (by omega)]
  push Not
  refine ⟨extremalZeroMeanPop (3 * k + 1) (3 * k - 2),
    sum_extremalZeroMeanPop (by omega) (by omega), ?_⟩
  have hlt := kSubsetSumNonnegProb_extremalZeroMeanPop_lt_of_three_le hk
  rw [kSubsetSumNonnegProb_extremalZeroMeanPop_one (by omega) (by omega) (by omega)] at hlt
  exact hlt

end BaseCaseAndSharpness

end Finset
