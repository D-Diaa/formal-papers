module

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.AlgorithmicRandomness.Schnorr

import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
import Mathlib.Analysis.PSeries
import Mathlib.Computability.Primrec.List

/-!
# Borel Normality of Martin-Löf Random Sequences

This module defines finite-word occurrence counts `Computability.wordOccurCount` on binary words
and base-`2` Borel normality `Computability.IsBorelNormal` on binary Cantor space `ℕ → Bool`, and
proves under standard Lean axioms that every Martin-Löf random (equivalently prefix-complexity
random) binary sequence is Borel normal (`Computability.IsMartinLofRandom.isBorelNormal`).

The proof uses an elementary finite-sum fourth-moment bound over disjoint `|w|`-bit blocks on
`Computability.stringsOfLength`, Markov's inequality, and the Solovay cylinder-series criterion
`Computability.finite_prefixWord_of_rePred_tsum_ne_top`, requiring no measure-theoretic
independence machinery.

## Main declarations

- `Computability.wordOccurCount`: count of starting positions of a finite binary word `w` inside
  a finite binary string `s`, with bounds, concatenation inequalities, prefix monotonicity, and
  primitive recursiveness (`Computability.primrec₂_wordOccurCount`).
- `Computability.IsBorelNormal`: base-`2` Borel normality of `X : ℕ → Bool`, requiring asymptotic
  frequency `2⁻¹ ^ w.length` for every nonempty binary word `w`.
- `Computability.IsMartinLofRandom.isBorelNormal`,
  `Computability.IsPrefixComplexRandom.isBorelNormal`: every Martin-Löf random (equivalently
  prefix-complexity random) binary sequence is Borel normal.
- `Computability.ae_isBorelNormal`, `Computability.exists_isBorelNormal`,
  `Computability.not_isBorelNormal_const`: fair-coin almost-sure Borel normality (Borel's normal
  number theorem on Cantor space), existence, and non-normality of constant sequences.
-/

public section

namespace Computability

open scoped ENNReal

/-! ### Finite-word occurrence counts -/

/-- Number of starting indices `i < s.length` at which the binary word `w` occurs contiguously
inside `s` (i.e., `i + w.length ≤ s.length` and `(s.drop i).take w.length = w`). -/
def wordOccurCount (w s : List Bool) : ℕ :=
  ((List.range s.length).filter (fun i ↦
    decide (i + w.length ≤ s.length ∧ (s.drop i).take w.length = w))).length

/-- Definitional expansion of `wordOccurCount`. -/
lemma wordOccurCount_def (w s : List Bool) :
    wordOccurCount w s =
      ((List.range s.length).filter (fun i ↦
        decide (i + w.length ≤ s.length ∧ (s.drop i).take w.length = w))).length := by
  rfl

private def wordOccurFinset (w s : List Bool) : Finset ℕ :=
  (Finset.range s.length).filter fun i ↦ i + w.length ≤ s.length ∧ (s.drop i).take w.length = w

private lemma wordOccurCount_eq_card (w s : List Bool) :
    wordOccurCount w s = (wordOccurFinset w s).card := by
  rw [wordOccurCount_def, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1; ext i; simp [wordOccurFinset]

/-- The occurrence count of any word `w` in `s` is at most `s.length`. -/
theorem wordOccurCount_le_length (w s : List Bool) : wordOccurCount w s ≤ s.length := by
  rw [wordOccurCount_def]; exact (List.length_filter_le _ _).trans (by simp)

/-- No occurrences occur in the empty string `[]`. -/
@[simp]
theorem wordOccurCount_nil_right (w : List Bool) : wordOccurCount w [] = 0 := by
  simp [wordOccurCount_def]

/-- Concatenating two strings preserves all occurrences inside each factor. -/
theorem wordOccurCount_append_ge (w a b : List Bool) :
    wordOccurCount w a + wordOccurCount w b ≤ wordOccurCount w (a ++ b) := by
  rw [wordOccurCount_eq_card, wordOccurCount_eq_card, wordOccurCount_eq_card]
  let f : ℕ ↪ ℕ := ⟨(a.length + ·), add_right_injective _⟩
  have hdisj : Disjoint (wordOccurFinset w a) ((wordOccurFinset w b).map f) := by
    rw [Finset.disjoint_left]
    intro i hi hmap
    simp only [wordOccurFinset, Finset.mem_filter, Finset.mem_range] at hi
    rcases Finset.mem_map.mp hmap with ⟨j, _, rfl⟩
    simp only [f, Function.Embedding.coeFn_mk] at hi; omega
  have hsubA : wordOccurFinset w a ⊆ wordOccurFinset w (a ++ b) := by
    intro i hi
    simp only [wordOccurFinset, Finset.mem_filter, Finset.mem_range, List.length_append] at hi ⊢
    refine ⟨by omega, by omega, ?_⟩
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)]
    exact hi.2.2
  have hsubB : (wordOccurFinset w b).map f ⊆ wordOccurFinset w (a ++ b) := by
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
    simp only [wordOccurFinset, Finset.mem_filter, Finset.mem_range, List.length_append, f,
      Function.Embedding.coeFn_mk] at hj ⊢
    refine ⟨by omega, by omega, ?_⟩
    rw [← List.drop_drop, List.drop_left]; exact hj.2.2
  calc (wordOccurFinset w a).card + (wordOccurFinset w b).card
      = (wordOccurFinset w a ∪ (wordOccurFinset w b).map f).card := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
    _ ≤ (wordOccurFinset w (a ++ b)).card := Finset.card_le_card (Finset.union_subset hsubA hsubB)

/-- Concatenation creates at most `w.length` additional boundary occurrences of `w`. -/
theorem wordOccurCount_append_le (w a b : List Bool) :
    wordOccurCount w (a ++ b) ≤ wordOccurCount w a + wordOccurCount w b + w.length := by
  rw [wordOccurCount_eq_card, wordOccurCount_eq_card, wordOccurCount_eq_card]
  let f : ℕ ↪ ℕ := ⟨(a.length + ·), add_right_injective _⟩
  let B := Finset.Ico (a.length - w.length) a.length
  have hsub : wordOccurFinset w (a ++ b) ⊆
      wordOccurFinset w a ∪ (wordOccurFinset w b).map f ∪ B := by
    intro i hi
    simp only [wordOccurFinset, Finset.mem_filter, Finset.mem_range, List.length_append] at hi
    by_cases hia : a.length ≤ i
    · refine Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨i - a.length, ?_, by simp [f]; omega⟩))
      simp only [wordOccurFinset, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, ?_⟩
      have hEq : i = a.length + (i - a.length) := by omega
      have hdrop : (a ++ b).drop i = b.drop (i - a.length) := by
        conv_lhs => rw [hEq]
        rw [← List.drop_drop, List.drop_left]
      rw [← hdrop]; exact hi.2.2
    · by_cases hfit : i + w.length ≤ a.length
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        simp only [wordOccurFinset, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, hfit, ?_⟩
        rw [← List.take_append_of_le_length (l₂ := b) (by simp; omega),
          ← List.drop_append_of_le_length (by omega)]
        exact hi.2.2
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  calc (wordOccurFinset w (a ++ b)).card
      ≤ (wordOccurFinset w a ∪ (wordOccurFinset w b).map f ∪ B).card := Finset.card_le_card hsub
    _ ≤ (wordOccurFinset w a).card + ((wordOccurFinset w b).map f).card + B.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ (wordOccurFinset w a).card + (wordOccurFinset w b).card + w.length := by
        rw [Finset.card_map]; simp only [B, Nat.card_Ico]; omega

private def wordOccurCountPrefix (ws : List Bool × List Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    wordOccurCountPrefix ws k +
      if k + ws.1.length ≤ ws.2.length ∧ (ws.2.drop k).take ws.1.length = ws.1 then 1 else 0

private lemma wordOccurCountPrefix_eq (w s : List Bool) (k : ℕ) :
    wordOccurCountPrefix (w, s) k =
      ((List.range k).filter (fun i ↦
        decide (i + w.length ≤ s.length ∧ (s.drop i).take w.length = w))).length := by
  induction k with
  | zero => simp [wordOccurCountPrefix]
  | succ k ih =>
    rw [wordOccurCountPrefix, ih, List.range_succ, List.filter_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil]; split_ifs <;> simp_all

/-- The word occurrence counter `wordOccurCount` is primitive recursive. -/
theorem primrec₂_wordOccurCount : Primrec₂ wordOccurCount := by
  have hstep : Primrec₂ (fun (ws : List Bool × List Bool) (p : ℕ × ℕ) ↦
      p.2 + if p.1 + ws.1.length ≤ ws.2.length ∧ (ws.2.drop p.1).take ws.1.length = ws.1
        then 1 else 0) := by
    have hcond : PrimrecPred (fun p : (List Bool × List Bool) × (ℕ × ℕ) ↦
        p.2.1 + p.1.1.length ≤ p.1.2.length ∧
          (p.1.2.drop p.2.1).take p.1.1.length = p.1.1) :=
      PrimrecPred.and
        (Primrec.nat_le.comp
          (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.eq.comp
          (Primrec.list_take.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.list_drop.comp (Primrec.fst.comp Primrec.snd)
              (Primrec.snd.comp Primrec.fst)))
          (Primrec.fst.comp Primrec.fst))
    exact Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.ite hcond (Primrec.const 1) (Primrec.const 0))
  have haux : Primrec₂ wordOccurCountPrefix := by
    refine (Primrec.nat_rec (Primrec.const 0) hstep).of_eq fun ws n ↦ ?_
    induction n with
    | zero => rfl
    | succ n ih => simp [wordOccurCountPrefix, ih]
  refine (haux.comp Primrec.id (Primrec.list_length.comp Primrec.snd)).of_eq fun ⟨w, s⟩ ↦ ?_
  simp only [id_eq, wordOccurCountPrefix_eq, wordOccurCount_def]

/-- Occurrence counts are monotone with respect to taking longer prefixes of `s`. -/
theorem wordOccurCount_take_mono (w s : List Bool) {m n : ℕ} (h : m ≤ n) :
    wordOccurCount w (s.take m) ≤ wordOccurCount w (s.take n) := by
  have hsplit : s.take n = s.take m ++ (s.drop m).take (n - m) := by
    conv_lhs => rw [← Nat.add_sub_of_le h, List.take_add]
  rw [hsplit]
  exact le_trans (Nat.le_add_right _ _) (wordOccurCount_append_ge w _ _)

/-! ### Borel normality on binary Cantor space -/

/-- A binary sequence `X : ℕ → Bool` is *Borel normal* (in base `2`) if every nonempty finite
binary word `w` occurs in the length-`n` prefix `prefixWord X n` with asymptotic frequency
`2⁻¹ ^ w.length` as `n → ∞`. -/
def IsBorelNormal (X : ℕ → Bool) : Prop :=
  ∀ w : List Bool, w ≠ [] →
    Filter.Tendsto
      (fun n : ℕ ↦ (wordOccurCount w (prefixWord X n) : ℝ) / (n : ℝ))
      Filter.atTop (nhds ((2 : ℝ)⁻¹ ^ w.length))

/-- Definitional expansion of `IsBorelNormal`. -/
lemma isBorelNormal_def (X : ℕ → Bool) :
    IsBorelNormal X =
      (∀ w : List Bool, w ≠ [] →
        Filter.Tendsto
          (fun n : ℕ ↦ (wordOccurCount w (prefixWord X n) : ℝ) / (n : ℝ))
          Filter.atTop (nhds ((2 : ℝ)⁻¹ ^ w.length))) := by
  rfl

/-- Characterization of `IsBorelNormal` in terms of asymptotic word frequencies. -/
@[simp]
lemma isBorelNormal_iff {X : ℕ → Bool} :
    IsBorelNormal X ↔
      ∀ w : List Bool, w ≠ [] →
        Filter.Tendsto
          (fun n : ℕ ↦ (wordOccurCount w (prefixWord X n) : ℝ) / (n : ℝ))
          Filter.atTop (nhds ((2 : ℝ)⁻¹ ^ w.length)) := by
  rfl

/-! ### Elementary fourth-moment bound on disjoint blocks -/

private def blockOccurCount (w : List Bool) (r : ℕ) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | m + 1, σ =>
    blockOccurCount w r m σ +
      if (σ.drop (m * w.length + r)).take w.length = w then 1 else 0

private lemma blockOccurCount_eq_card (w : List Bool) (r m : ℕ) (σ : List Bool) :
    blockOccurCount w r m σ =
      ((Finset.range m).filter (fun j ↦ (σ.drop (j * w.length + r)).take w.length = w)).card := by
  induction m with
  | zero => simp [blockOccurCount]
  | succ m ih =>
    rw [blockOccurCount, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs <;> simp

private lemma blockOccurCount_succ_append (w : List Bool) (r m : ℕ)
    {σ τ : List Bool} (hσ : σ.length = m * w.length + r) (hτ : τ.length = w.length) :
    blockOccurCount w r (m + 1) (σ ++ τ) =
      blockOccurCount w r m σ + if τ = w then 1 else 0 := by
  have hprev : blockOccurCount w r m (σ ++ τ) = blockOccurCount w r m σ := by
    rw [blockOccurCount_eq_card, blockOccurCount_eq_card]
    congr 1; refine Finset.filter_congr fun j hj ↦ ?_
    have hmul : j * w.length + w.length ≤ m * w.length := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right w.length (Finset.mem_range.mp hj)
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)]
  rw [blockOccurCount, hprev, ← hσ, List.drop_left, ← hτ, List.take_length]

private lemma sum_stringsOfLength_add {M : Type*} [AddCommMonoid M]
    (a b : ℕ) (f : List Bool → M) :
    ∑ ρ ∈ stringsOfLength (a + b), f ρ =
      ∑ σ ∈ stringsOfLength a, ∑ τ ∈ stringsOfLength b, f (σ ++ τ) := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ ↦ p.1 ++ p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp; simp only [Finset.mem_product, mem_stringsOfLength] at hp ⊢
    rw [List.length_append, hp.1, hp.2]
  · intro p₁ hp₁ p₂ hp₂ heq; simp only [Finset.mem_product, mem_stringsOfLength] at hp₁ hp₂
    have hinj := List.append_inj heq (hp₁.1.trans hp₂.1.symm)
    exact Prod.ext hinj.1 hinj.2
  · intro ρ hρ; rw [mem_stringsOfLength] at hρ
    refine ⟨(ρ.take a, ρ.drop a), ?_, List.take_append_drop a ρ⟩
    simp only [Finset.mem_product, mem_stringsOfLength, List.length_take, List.length_drop, hρ]
    omega

private noncomputable def centeredBlockSum (w : List Bool) (r m : ℕ) (σ : List Bool) : ℝ :=
  (blockOccurCount w r m σ : ℝ) - (m : ℝ) * (2 : ℝ)⁻¹ ^ w.length

private noncomputable def centeredBlockBit (w τ : List Bool) : ℝ :=
  (if τ = w then (1 : ℝ) else 0) - (2 : ℝ)⁻¹ ^ w.length

private lemma sum_stringsOfLength_succ_block (w : List Bool) (r m : ℕ) (f : ℝ → ℝ) :
    ∑ ρ ∈ stringsOfLength ((m + 1) * w.length + r), f (centeredBlockSum w r (m + 1) ρ) =
      ∑ σ ∈ stringsOfLength (m * w.length + r),
        ∑ τ ∈ stringsOfLength w.length, f (centeredBlockSum w r m σ + centeredBlockBit w τ) := by
  rw [show (m + 1) * w.length + r = (m * w.length + r) + w.length by ring,
    sum_stringsOfLength_add]
  refine Finset.sum_congr rfl fun σ hσ ↦ Finset.sum_congr rfl fun τ hτ ↦ ?_
  congr 1
  simp only [centeredBlockSum, centeredBlockBit,
    blockOccurCount_succ_append w r m (mem_stringsOfLength.mp hσ) (mem_stringsOfLength.mp hτ),
    Nat.cast_add, Nat.cast_one]
  split_ifs <;> push_cast <;> ring

private lemma sum_centeredBlockBit (w : List Bool) :
    ∑ τ ∈ stringsOfLength w.length, centeredBlockBit w τ = 0 := by
  simp only [centeredBlockBit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    card_stringsOfLength, Nat.cast_pow, Nat.cast_ofNat]
  have hw : w ∈ stringsOfLength w.length := mem_stringsOfLength.mpr rfl
  rw [Finset.sum_ite_eq' (stringsOfLength w.length) w (fun _ ↦ (1 : ℝ)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hw h),
    inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), sub_self]

private lemma sum_centeredBlockBit_pow_le (w : List Bool) (k : ℕ) :
    ∑ τ ∈ stringsOfLength w.length, (centeredBlockBit w τ) ^ k ≤ (2 : ℝ) ^ w.length := by
  calc ∑ τ ∈ stringsOfLength w.length, (centeredBlockBit w τ) ^ k
      ≤ ∑ _τ ∈ stringsOfLength w.length, (1 : ℝ) := by
        refine Finset.sum_le_sum fun τ _ ↦ ?_
        have hp0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ w.length := by positivity
        have hp1 : (2 : ℝ)⁻¹ ^ w.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have habs : |centeredBlockBit w τ| ≤ 1 := by
          rw [abs_le, centeredBlockBit]; split_ifs <;> constructor <;> linarith
        exact (le_abs_self _).trans
          (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) habs)
    _ = (2 : ℝ) ^ w.length := by simp [card_stringsOfLength]

private lemma sum_centeredBlockSum (w : List Bool) (r m : ℕ) :
    ∑ σ ∈ stringsOfLength (m * w.length + r), centeredBlockSum w r m σ = 0 := by
  induction m with
  | zero => simp [centeredBlockSum, blockOccurCount]
  | succ m ih =>
    have hstep := sum_stringsOfLength_succ_block w r m id
    dsimp only [id] at hstep
    rw [hstep]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_centeredBlockBit,
      add_zero, ← Finset.mul_sum, ih, mul_zero]

private lemma sum_centeredBlockSum_sq_le (w : List Bool) (r m : ℕ) :
    ∑ σ ∈ stringsOfLength (m * w.length + r), (centeredBlockSum w r m σ) ^ 2 ≤
      (m : ℝ) * (2 : ℝ) ^ (m * w.length + r) := by
  induction m with
  | zero => simp [centeredBlockSum, blockOccurCount]
  | succ m ih =>
    rw [sum_stringsOfLength_succ_block w r m (· ^ 2)]
    have hexp : ∀ a b : ℝ, (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := fun _ _ ↦ by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      sum_centeredBlockBit, mul_zero, add_zero, card_stringsOfLength, Nat.cast_pow,
      Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ ((m + 1) * w.length + r) =
        (2 : ℝ) ^ (m * w.length + r) * (2 : ℝ) ^ w.length := by
      rw [show (m + 1) * w.length + r = (m * w.length + r) + w.length by ring, pow_add]
    rw [hpow]
    have h1 := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ w.length)
    have h2 := mul_le_mul_of_nonneg_left (sum_centeredBlockBit_pow_le w 2)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m * w.length + r))
    push_cast; linarith

private lemma sum_centeredBlockSum_pow_four_le (w : List Bool) (r m : ℕ) :
    ∑ σ ∈ stringsOfLength (m * w.length + r), (centeredBlockSum w r m σ) ^ 4 ≤
      3 * (m : ℝ) ^ 2 * (2 : ℝ) ^ (m * w.length + r) := by
  induction m with
  | zero => simp [centeredBlockSum, blockOccurCount]
  | succ m ih =>
    rw [sum_stringsOfLength_succ_block w r m (· ^ 4)]
    have hexp : ∀ a b : ℝ, (a + b) ^ 4 =
        a ^ 4 + 4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 + b ^ 4 := fun _ _ ↦ by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_stringsOfLength,
      Nat.cast_pow, Nat.cast_ofNat]
    have hT2 : ∑ σ ∈ stringsOfLength (m * w.length + r), ∑ τ ∈ stringsOfLength w.length,
        4 * (centeredBlockSum w r m σ) ^ 3 * centeredBlockBit w τ = 0 := by
      simp [← Finset.mul_sum, sum_centeredBlockBit]
    have hT4 : ∑ σ ∈ stringsOfLength (m * w.length + r), ∑ τ ∈ stringsOfLength w.length,
        4 * centeredBlockSum w r m σ * (centeredBlockBit w τ) ^ 3 = 0 := by
      have hfac : ∑ σ ∈ stringsOfLength (m * w.length + r), ∑ τ ∈ stringsOfLength w.length,
          4 * centeredBlockSum w r m σ * (centeredBlockBit w τ) ^ 3 =
          4 * (∑ σ ∈ stringsOfLength (m * w.length + r), centeredBlockSum w r m σ) *
            ∑ τ ∈ stringsOfLength w.length, (centeredBlockBit w τ) ^ 3 := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      rw [hfac, sum_centeredBlockSum, mul_zero, zero_mul]
    have hT3 : ∑ σ ∈ stringsOfLength (m * w.length + r), ∑ τ ∈ stringsOfLength w.length,
        6 * (centeredBlockSum w r m σ) ^ 2 * (centeredBlockBit w τ) ^ 2 =
        6 * (∑ σ ∈ stringsOfLength (m * w.length + r), (centeredBlockSum w r m σ) ^ 2) *
          ∑ τ ∈ stringsOfLength w.length, (centeredBlockBit w τ) ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    have hpow : (2 : ℝ) ^ ((m + 1) * w.length + r) =
        (2 : ℝ) ^ (m * w.length + r) * (2 : ℝ) ^ w.length := by
      rw [show (m + 1) * w.length + r = (m * w.length + r) + w.length by ring, pow_add]
    rw [hT2, hT4, hT3, add_zero, add_zero, ← Finset.mul_sum, hpow]
    have hB1 := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ w.length)
    have hB3 := mul_le_mul (sum_centeredBlockSum_sq_le w r m) (sum_centeredBlockBit_pow_le w 2)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    have hB5 := mul_le_mul_of_nonneg_left (sum_centeredBlockBit_pow_le w 4)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m * w.length + r))
    have h2prod : (0 : ℝ) ≤ (2 : ℝ) ^ (m * w.length + r) * (2 : ℝ) ^ w.length := by positivity
    push_cast; nlinarith

/-! ### Solovay test for block frequency deviations -/

private abbrev blockBadPred (w : List Bool) (r q : ℕ) (σ : List Bool) : Prop :=
  let d := w.length
  let m := (σ.length - r) / d
  1 ≤ m ∧ σ.length = m * d + r ∧
    (q * m + m * 2 ^ d ≤ q * 2 ^ d * blockOccurCount w r m σ ∨
      q * 2 ^ d * blockOccurCount w r m σ + m * 2 ^ d ≤ q * m)

private lemma blockBadPred_iff_abs {w : List Bool} (hw : w ≠ []) (r q m : ℕ) {σ : List Bool}
    (hm : 1 ≤ m) (hσ : σ.length = m * w.length + r) :
    blockBadPred w r q σ ↔ (m : ℝ) ≤ (q : ℝ) * |centeredBlockSum w r m σ| := by
  have hdiv : (σ.length - r) / w.length = m := by
    rw [hσ, Nat.add_sub_cancel, Nat.mul_div_cancel _ (List.length_pos_iff.mpr hw)]
  dsimp only [blockBadPred]; rw [hdiv, hσ]; simp only [hm, true_and]
  have hBpos : (0 : ℝ) < (2 : ℝ) ^ w.length := by positivity
  have hBinv : (2 : ℝ) ^ w.length * (2 : ℝ)⁻¹ ^ w.length = 1 := by
    rw [inv_pow, mul_inv_cancel₀ hBpos.ne']
  have hscaled : (2 : ℝ) ^ w.length * ((q : ℝ) * |centeredBlockSum w r m σ|) =
      |(q * 2 ^ w.length * blockOccurCount w r m σ : ℝ) - (q * m : ℝ)| := by
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ w.length * (q : ℝ) := by positivity
    calc (2 : ℝ) ^ w.length * ((q : ℝ) * |centeredBlockSum w r m σ|)
        = |(2 : ℝ) ^ w.length * (q : ℝ)| * |centeredBlockSum w r m σ| := by
            rw [abs_of_nonneg hnonneg]; ring
      _ = |(2 : ℝ) ^ w.length * (q : ℝ) * centeredBlockSum w r m σ| := (abs_mul _ _).symm
      _ = |(q * 2 ^ w.length * blockOccurCount w r m σ : ℝ) - (q * m : ℝ)| := by
            congr 1; simp only [centeredBlockSum]
            calc (2 : ℝ) ^ w.length * (q : ℝ) *
                    ((blockOccurCount w r m σ : ℝ) - (m : ℝ) * (2 : ℝ)⁻¹ ^ w.length)
                = (q : ℝ) * (2 : ℝ) ^ w.length * (blockOccurCount w r m σ : ℝ) -
                    (q : ℝ) * (m : ℝ) * ((2 : ℝ) ^ w.length * (2 : ℝ)⁻¹ ^ w.length) := by ring
              _ = (q * 2 ^ w.length * blockOccurCount w r m σ : ℝ) - (q * m : ℝ) := by
                    rw [hBinv]; ring
  constructor
  · intro h
    have hmul : (m : ℝ) * (2 : ℝ) ^ w.length ≤
        (2 : ℝ) ^ w.length * ((q : ℝ) * |centeredBlockSum w r m σ|) := by
      rw [hscaled]
      rcases h with h1 | h2
      · have : (q * m : ℝ) + (m * 2 ^ w.length : ℝ) ≤
            (q * 2 ^ w.length * blockOccurCount w r m σ : ℝ) := by exact_mod_cast h1
        exact le_trans (by linarith) (le_abs_self _)
      · have : (q * 2 ^ w.length * blockOccurCount w r m σ : ℝ) +
            (m * 2 ^ w.length : ℝ) ≤ (q * m : ℝ) := by exact_mod_cast h2
        exact le_trans (by linarith) (neg_le_abs _)
    nlinarith
  · intro h
    have hmul : (m : ℝ) * (2 : ℝ) ^ w.length ≤
        |(q * 2 ^ w.length * blockOccurCount w r m σ : ℝ) - (q * m : ℝ)| := by
      rw [← hscaled]; nlinarith
    rcases le_abs.mp hmul with h1 | h2
    · left; exact_mod_cast (show ((q * m + m * 2 ^ w.length : ℕ) : ℝ) ≤
        ((q * 2 ^ w.length * blockOccurCount w r m σ : ℕ) : ℝ) by push_cast; linarith)
    · right; exact_mod_cast
        (show ((q * 2 ^ w.length * blockOccurCount w r m σ + m * 2 ^ w.length : ℕ) : ℝ) ≤
          ((q * m : ℕ) : ℝ) by push_cast; linarith)

private lemma primrec₂_blockOccurCount (w : List Bool) (r : ℕ) :
    Primrec₂ (fun σ m ↦ blockOccurCount w r m σ) := by
  have hstep : Primrec₂ (fun (σ : List Bool) (p : ℕ × ℕ) ↦
      p.2 + if (σ.drop (p.1 * w.length + r)).take w.length = w then 1 else 0) := by
    have hcond : PrimrecPred (fun p : List Bool × (ℕ × ℕ) ↦
        (p.1.drop (p.2.1 * w.length + r)).take w.length = w) :=
      Primrec.eq.comp
        (Primrec.list_take.comp (Primrec.const w.length)
          (Primrec.list_drop.comp
            (Primrec.nat_add.comp
              (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.const w.length))
              (Primrec.const r))
            Primrec.fst))
        (Primrec.const w)
    exact Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.ite hcond (Primrec.const 1) (Primrec.const 0))
  refine (Primrec.nat_rec (Primrec.const 0) hstep).of_eq fun σ n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [blockOccurCount, ih]

private lemma rePred_blockBadPred (w : List Bool) (r q : ℕ) :
    REPred (blockBadPred w r q) := by
  have hm : Primrec (fun σ : List Bool ↦ (σ.length - r) / w.length) :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const r))
      (Primrec.const w.length)
  have hqm := Primrec.nat_mul.comp (Primrec.const q) hm
  have hmB := Primrec.nat_mul.comp hm (Primrec.const (2 ^ w.length))
  have hqBc := Primrec.nat_mul.comp (Primrec.const (q * 2 ^ w.length))
    ((primrec₂_blockOccurCount w r).comp Primrec.id hm)
  have hpred : PrimrecPred (blockBadPred w r q) :=
    (Primrec.nat_le.comp (Primrec.const 1) hm).and
      ((Primrec.eq.comp Primrec.list_length
          (Primrec.nat_add.comp (Primrec.nat_mul.comp hm (Primrec.const w.length))
            (Primrec.const r))).and
        ((Primrec.nat_le.comp (Primrec.nat_add.comp hqm hmB) hqBc).or
          (Primrec.nat_le.comp (Primrec.nat_add.comp hqBc hmB) hqm)))
  rcases hpred with ⟨inst, hprim⟩
  exact ComputablePred.to_re ⟨inst, hprim.to_comp⟩

private lemma badFinset_weight_le {w : List Bool} (hw : w ≠ []) (r q m : ℕ) (hm : 1 ≤ m) :
    ∑ σ ∈ (stringsOfLength (m * w.length + r)).filter (blockBadPred w r q),
        (2 : ℝ≥0∞)⁻¹ ^ σ.length ≤
      ENNReal.ofReal (3 * (q : ℝ) ^ 4 / (m : ℝ) ^ 2) := by
  let F := (stringsOfLength (m * w.length + r)).filter (blockBadPred w r q)
  have hreal : (F.card : ℝ) * (2 : ℝ)⁻¹ ^ (m * w.length + r) ≤
      3 * (q : ℝ) ^ 4 / (m : ℝ) ^ 2 := by
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmarkov : (F.card : ℝ) * (m : ℝ) ^ 4 ≤
        (q : ℝ) ^ 4 * (3 * (m : ℝ) ^ 2 * (2 : ℝ) ^ (m * w.length + r)) := by
      calc (F.card : ℝ) * (m : ℝ) ^ 4 = ∑ _σ ∈ F, (m : ℝ) ^ 4 := by simp
        _ ≤ ∑ σ ∈ F, (q : ℝ) ^ 4 * (centeredBlockSum w r m σ) ^ 4 := by
            refine Finset.sum_le_sum fun σ hσ ↦ ?_
            simp only [F, Finset.mem_filter, mem_stringsOfLength] at hσ
            have hpow := pow_le_pow_left₀ hmpos.le
              ((blockBadPred_iff_abs hw r q m hm hσ.1).mp hσ.2) 4
            rw [mul_pow, show |centeredBlockSum w r m σ| ^ 4 =
                (centeredBlockSum w r m σ) ^ 4 by
              rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]] at hpow
            exact hpow
        _ ≤ ∑ σ ∈ stringsOfLength (m * w.length + r),
              (q : ℝ) ^ 4 * (centeredBlockSum w r m σ) ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ by positivity
        _ ≤ (q : ℝ) ^ 4 * (3 * (m : ℝ) ^ 2 * (2 : ℝ) ^ (m * w.length + r)) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_centeredBlockSum_pow_four_le w r m)
              (by positivity)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m * w.length + r) := by positivity
    rw [inv_pow, le_div_iff₀ (by positivity)]
    have hdiv : (F.card : ℝ) * ((2 : ℝ) ^ (m * w.length + r))⁻¹ * (m : ℝ) ^ 2 *
        (2 : ℝ) ^ (m * w.length + r) * (m : ℝ) ^ 2 = (F.card : ℝ) * (m : ℝ) ^ 4 := by field_simp
    nlinarith [mul_pos h2pos (pow_pos hmpos 2)]
  have hsum_eq : ∑ σ ∈ F, (2 : ℝ≥0∞)⁻¹ ^ σ.length =
      ENNReal.ofReal ((F.card : ℝ) * (2 : ℝ)⁻¹ ^ (m * w.length + r)) := by
    rw [Finset.sum_congr rfl fun σ hσ ↦ by
        rw [(mem_stringsOfLength.mp (Finset.mem_filter.mp hσ).1)],
      Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hsum_eq]; exact ENNReal.ofReal_le_ofReal hreal

private lemma tsum_blockBadPred_ne_top {w : List Bool} (hw : w ≠ []) (r q : ℕ) :
    (∑' σ : {σ : List Bool | blockBadPred w r q σ}, (2 : ℝ≥0∞)⁻¹ ^ σ.1.length) ≠ ⊤ := by
  classical
  let g : ℕ → ℝ := fun m ↦ 3 * (q : ℝ) ^ 4 / (m : ℝ) ^ 2
  have hg_sum : Summable g := by
    simpa [g, div_eq_mul_inv] using
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (3 * (q : ℝ) ^ 4)
  have htsum_ne_top : (∑' m : ℕ, ENNReal.ofReal (g m)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hg_sum]
    exact ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top htsum_ne_top ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun T ↦ ?_
  have hd : 0 < w.length := List.length_pos_iff.mpr hw
  let M : ℕ := T.sup (fun σ ↦ (σ.1.length - r) / w.length) + 1
  let F : ℕ → Finset (List Bool) :=
    fun m ↦ (stringsOfLength (m * w.length + r)).filter (blockBadPred w r q)
  have hsub : T.image Subtype.val ⊆ (Finset.Ico 1 M).biUnion F := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨x, hxT, rfl⟩
    have hbad := x.2; simp only [blockBadPred] at hbad
    refine Finset.mem_biUnion.mpr ⟨(x.1.length - r) / w.length, Finset.mem_Ico.mpr
      ⟨hbad.1, Nat.lt_succ_of_le (Finset.le_sup
        (f := fun y : {σ | blockBadPred w r q σ} ↦ (y.1.length - r) / w.length) hxT)⟩,
      Finset.mem_filter.mpr ⟨mem_stringsOfLength.mpr hbad.2.1, x.2⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 M : Set ℕ) F := by
    intro m₁ _ m₂ _ hne
    change Disjoint (F m₁) (F m₂); rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [F, Finset.mem_filter, mem_stringsOfLength] at h1 h2
    exact hne (Nat.eq_of_mul_eq_mul_right hd (by omega))
  calc ∑ x ∈ T, (2 : ℝ≥0∞)⁻¹ ^ x.1.length
      = ∑ σ ∈ T.image Subtype.val, (2 : ℝ≥0∞)⁻¹ ^ σ.length := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    _ ≤ ∑ m ∈ Finset.Ico 1 M, ∑ σ ∈ F m, (2 : ℝ≥0∞)⁻¹ ^ σ.length :=
        (Finset.sum_le_sum_of_subset hsub).trans_eq (Finset.sum_biUnion hdisj)
    _ ≤ ∑ m ∈ Finset.Ico 1 M, ENNReal.ofReal (g m) :=
        Finset.sum_le_sum fun m hm ↦ badFinset_weight_le hw r q m (Finset.mem_Ico.mp hm).1
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (g m) := sum_le_tsum _

/-! ### From disjoint block frequencies to full word frequencies -/

private abbrev wordOccursAt (X : ℕ → Bool) (w : List Bool) (i : ℕ) : Prop :=
  ((prefixWord X (i + w.length)).drop i).take w.length = w

private lemma take_drop_prefixWord_eq (X : ℕ → Bool) (i d n : ℕ) (h : i + d ≤ n) :
    ((prefixWord X n).drop i).take d = ((prefixWord X (i + d)).drop i).take d := by
  rw [← take_prefixWord X h, List.drop_take, Nat.add_sub_cancel_left, List.take_take, min_self]

private lemma wordOccurCount_prefixWord_eq (X : ℕ → Bool) {w : List Bool} (hw : w ≠ [])
    {n : ℕ} (hn : w.length ≤ n) :
    wordOccurCount w (prefixWord X n) =
      ((Finset.range (n + 1 - w.length)).filter (wordOccursAt X w)).card := by
  have hd : 0 < w.length := List.length_pos_iff.mpr hw
  rw [wordOccurCount_eq_card]; congr 1; ext i
  simp only [wordOccurFinset, Finset.mem_filter, Finset.mem_range, length_prefixWord]
  constructor
  · rintro ⟨_, hfit, hmatch⟩
    refine ⟨by omega, ?_⟩
    rw [wordOccursAt, ← take_drop_prefixWord_eq X i w.length n hfit]
    exact hmatch
  · rintro ⟨hi, hmatch⟩
    have hfit : i + w.length ≤ n := by omega
    exact ⟨by omega, hfit, by rw [take_drop_prefixWord_eq X i w.length n hfit]; exact hmatch⟩

private lemma blockOccurCount_prefixWord_eq (X : ℕ → Bool) (w : List Bool) (r k : ℕ) :
    blockOccurCount w r k (prefixWord X (k * w.length + r)) =
      ((Finset.range k).filter (fun j ↦ wordOccursAt X w (j * w.length + r))).card := by
  rw [blockOccurCount_eq_card]; congr 1
  refine Finset.filter_congr fun j hj ↦ ?_
  have hmul : j * w.length + w.length ≤ k * w.length := by
    simpa [Nat.add_mul] using Nat.mul_le_mul_right w.length (Finset.mem_range.mp hj)
  rw [wordOccursAt, take_drop_prefixWord_eq X (j * w.length + r) w.length _ (by omega)]

private lemma card_filter_range_mul_eq_sum_blocks (X : ℕ → Bool) {w : List Bool} (hw : w ≠ [])
    (k : ℕ) :
    ((Finset.range (k * w.length)).filter (wordOccursAt X w)).card =
      ∑ r ∈ Finset.range w.length,
        blockOccurCount w r k (prefixWord X (k * w.length + r)) := by
  have hd : 0 < w.length := List.length_pos_iff.mpr hw
  let piece : ℕ → Finset ℕ := fun r ↦
    ((Finset.range k).filter (fun j ↦ wordOccursAt X w (j * w.length + r))).image
      (fun j ↦ j * w.length + r)
  have hEq : (Finset.range (k * w.length)).filter (wordOccursAt X w) =
      (Finset.range w.length).biUnion piece := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, piece, Finset.mem_image]
    constructor
    · rintro ⟨hi, hocc⟩
      have heq : i / w.length * w.length + i % w.length = i := by
        rw [mul_comm]; exact Nat.div_add_mod i w.length
      exact ⟨i % w.length, Nat.mod_lt _ hd, i / w.length,
        ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi), by rwa [heq]⟩, heq⟩
    · rintro ⟨r, hr, j, ⟨hj, hocc⟩, rfl⟩
      have hmul : j * w.length + w.length ≤ k * w.length := by
        simpa [Nat.add_mul] using Nat.mul_le_mul_right w.length hj
      exact ⟨by omega, hocc⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range w.length : Set ℕ) piece := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (piece r₁) (piece r₂)
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    rw [Finset.disjoint_left]
    intro i h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j₂, _, heq⟩
    have hmod := congrArg (· % w.length) heq
    simp [Nat.add_mod, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
    exact hne hmod.symm
  rw [hEq, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [blockOccurCount_prefixWord_eq, Finset.card_image_of_injective]
  intro j₁ j₂ heq; dsimp only at heq
  exact Nat.eq_of_mul_eq_mul_right hd (by omega)

private lemma tendsto_blockOccurCount_div {X : ℕ → Bool} (hX : IsMartinLofRandom X)
    {w : List Bool} (hw : w ≠ []) (r : ℕ) :
    Filter.Tendsto
      (fun m : ℕ ↦
        (blockOccurCount w r m (prefixWord X (m * w.length + r)) : ℝ) / (m : ℝ))
      Filter.atTop (nhds ((2 : ℝ)⁻¹ ^ w.length)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := (finite_prefixWord_of_rePred_tsum_ne_top
    (rePred_blockBadPred w r (q + 1)) (tsum_blockBadPred_ne_top hw r (q + 1)) hX).bddAbove
  refine ⟨max 1 (N + 1), fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hmN : N < m := lt_of_lt_of_le (Nat.lt_succ_self N) (le_trans (le_max_right _ _) hm)
  have hgt : N < m * w.length + r := by
    have : m ≤ m * w.length := Nat.le_mul_of_pos_right m (List.length_pos_iff.mpr hw)
    omega
  have hnotbad : ¬ blockBadPred w r (q + 1) (prefixWord X (m * w.length + r)) := fun hmem ↦ by
    have := hN hmem; omega
  have hlt : ((q + 1 : ℕ) : ℝ) *
      |centeredBlockSum w r m (prefixWord X (m * w.length + r))| < (m : ℝ) := by
    by_contra hge; push Not at hge
    exact hnotbad ((blockBadPred_iff_abs hw r (q + 1) m hm1 (length_prefixWord X _)).mpr hge)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq, show (blockOccurCount w r m (prefixWord X (m * w.length + r)) : ℝ) / (m : ℝ) -
      (2 : ℝ)⁻¹ ^ w.length =
      centeredBlockSum w r m (prefixWord X (m * w.length + r)) / (m : ℝ) by
    simp only [centeredBlockSum]; field_simp, abs_div, abs_of_pos hmpos]
  calc |centeredBlockSum w r m (prefixWord X (m * w.length + r))| / (m : ℝ)
      < 1 / ((q + 1 : ℕ) : ℝ) := by rw [div_lt_div_iff₀ hmpos (by positivity)]; linarith
    _ < ε := by simpa [Nat.cast_add, Nat.cast_one] using hq

private lemma tendsto_nat_div_over_self {d : ℕ} (hd : 0 < d) :
    Filter.Tendsto (fun n : ℕ ↦ ((n / d : ℕ) : ℝ) / (n : ℝ)) Filter.atTop
      (nhds (1 / (d : ℝ))) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlow : Filter.Tendsto (fun n : ℕ ↦ 1 / (d : ℝ) - 1 / (n : ℝ)) Filter.atTop
      (nhds (1 / (d : ℝ))) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv : n < (n / d + 1) * d := by
      have := Nat.div_add_mod n d; have := Nat.mod_lt n hd; nlinarith
    have hdivR : (n : ℝ) ≤ ((n / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by
      have : (n : ℝ) < (((n / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast hdiv
      push_cast at this; linarith
    rw [div_sub_div _ _ hdpos.ne' hnpos.ne', div_le_div_iff₀ (mul_pos hdpos hnpos) hnpos]
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdivR : ((n / d : ℕ) : ℝ) * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n d
    rw [div_le_div_iff₀ hnpos hdpos]; linarith

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun k : ℕ ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Main theorems -/

/-- Every Martin-Löf random binary sequence is Borel normal in base `2`. -/
theorem IsMartinLofRandom.isBorelNormal {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    IsBorelNormal X := by
  classical
  intro w hw
  set d := w.length
  have hd : 0 < d := List.length_pos_iff.mpr hw
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let B : ℕ → ℕ := fun k ↦
    ∑ r ∈ Finset.range d, blockOccurCount w r k (prefixWord X (k * d + r))
  have hB_div_k : Filter.Tendsto (fun k : ℕ ↦ (B k : ℝ) / (k : ℝ)) Filter.atTop
      (nhds ((d : ℝ) * (2 : ℝ)⁻¹ ^ d)) := by
    have hsum := tendsto_finset_sum_real (Finset.range d)
      fun r _ ↦ tendsto_blockOccurCount_div hX hw r
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    exact hsum.congr fun k ↦ by simp only [B, Nat.cast_sum, Finset.sum_div]; rfl
  have hdiv_atTop : Filter.Tendsto (fun n : ℕ ↦ n / d) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun k ↦ ⟨k * d, fun n hn ↦ (Nat.le_div_iff_mul_le hd).mpr hn⟩
  have hB_over_n : Filter.Tendsto (fun n : ℕ ↦ (B (n / d) : ℝ) / (n : ℝ)) Filter.atTop
      (nhds ((2 : ℝ)⁻¹ ^ d)) := by
    have hmul := (hB_div_k.comp hdiv_atTop).mul (tendsto_nat_div_over_self hd)
    rw [show (d : ℝ) * (2 : ℝ)⁻¹ ^ d * (1 / (d : ℝ)) = (2 : ℝ)⁻¹ ^ d by field_simp] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop d] with n hn
    have hkpos : (0 : ℝ) < ((n / d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.div_pos hn hd)
    simp only [Function.comp_apply]; field_simp
  have hlow : Filter.Tendsto (fun n : ℕ ↦ (B (n / d) : ℝ) / (n : ℝ) - (d : ℝ) / (n : ℝ))
      Filter.atTop (nhds ((2 : ℝ)⁻¹ ^ d)) := by
    have hdz : Filter.Tendsto (fun n : ℕ ↦ (d : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (d : ℝ)
    simpa using hB_over_n.sub hdz
  have hrange_le : ∀ n : ℕ, d ≤ n → n + 1 - d ≤ n / d * d ∧ n / d * d - (n + 1 - d) ≤ d := by
    intro n hn
    have hdm := Nat.div_add_mod n d; rw [mul_comm] at hdm
    have hmod := Nat.mod_lt n hd; have hle := Nat.div_mul_le_self n d
    omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hB_over_n ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop d] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hle, hdiff⟩ := hrange_le n hn
    have hcard_le : B (n / d) ≤ wordOccurCount w (prefixWord X n) + d := by
      rw [wordOccurCount_prefixWord_eq X hw hn]
      change ∑ r ∈ Finset.range d, blockOccurCount w r (n / d) (prefixWord X (n / d * d + r)) ≤ _
      rw [← card_filter_range_mul_eq_sum_blocks X hw (n / d)]
      have hsub : (Finset.range (n / d * d)).filter (wordOccursAt X w) ⊆
          (Finset.range (n + 1 - d)).filter (wordOccursAt X w) ∪
            (Finset.range (n / d * d) \ Finset.range (n + 1 - d)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_sdiff] at hi ⊢
        by_cases hlt : i < n + 1 - d
        · exact Or.inl ⟨hlt, hi.2⟩
        · exact Or.inr ⟨hi.1, hlt⟩
      calc ((Finset.range (n / d * d)).filter (wordOccursAt X w)).card
          ≤ ((Finset.range (n + 1 - d)).filter (wordOccursAt X w)).card +
              (Finset.range (n / d * d) \ Finset.range (n + 1 - d)).card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        _ ≤ ((Finset.range (n + 1 - d)).filter (wordOccursAt X w)).card + d := by
            gcongr
            rw [Finset.card_sdiff_of_subset (Finset.range_mono hle), Finset.card_range,
              Finset.card_range]
            exact hdiff
    have hcardR : (B (n / d) : ℝ) ≤ (wordOccurCount w (prefixWord X n) : ℝ) + (d : ℝ) := by
      exact_mod_cast hcard_le
    rw [← sub_div, div_le_div_iff_of_pos_right hnpos]; linarith
  · filter_upwards [Filter.eventually_ge_atTop d] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcard_le : wordOccurCount w (prefixWord X n) ≤ B (n / d) := by
      rw [wordOccurCount_prefixWord_eq X hw hn]
      change _ ≤ ∑ r ∈ Finset.range d, blockOccurCount w r (n / d) (prefixWord X (n / d * d + r))
      rw [← card_filter_range_mul_eq_sum_blocks X hw (n / d)]
      exact Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.range_mono (hrange_le n hn).1))
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hnpos.le

/-- Every prefix-complexity random binary sequence is Borel normal in base `2`. -/
theorem IsPrefixComplexRandom.isBorelNormal {X : ℕ → Bool} (hX : IsPrefixComplexRandom X) :
    IsBorelNormal X :=
  hX.isMartinLofRandom.isBorelNormal

/-- Fair-coin almost every binary sequence `X : ℕ → Bool` is Borel normal in base `2`. -/
theorem ae_isBorelNormal : ∀ᵐ X ∂fairCoinMeasure, IsBorelNormal X :=
  ae_isMartinLofRandom.mono fun _ hX ↦ hX.isBorelNormal

/-- Existence witness: there exists a base-`2` Borel normal sequence `X : ℕ → Bool`. -/
theorem exists_isBorelNormal : ∃ X : ℕ → Bool, IsBorelNormal X :=
  let ⟨X, hX⟩ := exists_isMartinLofRandom
  ⟨X, hX.isBorelNormal⟩

/-- Non-tautology witness: no constant binary sequence is Borel normal. -/
theorem not_isBorelNormal_const (b : Bool) : ¬ IsBorelNormal (fun _ : ℕ ↦ b) := by
  intro hnorm
  have hlim := hnorm [!b] (List.cons_ne_nil _ _)
  have hzero : ∀ n : ℕ, wordOccurCount [!b] (prefixWord (fun _ : ℕ ↦ b) n) = 0 := by
    intro n
    rw [wordOccurCount_eq_card, wordOccurFinset, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro i hi
    simp only [Finset.mem_range, length_prefixWord] at hi
    rintro ⟨_, hmatch⟩
    have hget := congrArg (fun l : List Bool ↦ l[0]?) hmatch
    simp only [List.length_singleton] at hget
    have hilt : i < (prefixWord (fun _ : ℕ ↦ b) n).length := by rw [length_prefixWord]; exact hi
    rw [List.getElem?_take_of_lt (by norm_num : 0 < 1), List.getElem?_drop, add_zero,
      List.getElem?_eq_getElem hilt, getElem_prefixWord] at hget
    simp at hget
  have hconst : Filter.Tendsto
      (fun n : ℕ ↦ (wordOccurCount [!b] (prefixWord (fun _ : ℕ ↦ b) n) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    simp only [hzero, Nat.cast_zero, zero_div]; exact tendsto_const_nhds
  have heq : (0 : ℝ) = (2 : ℝ)⁻¹ ^ [!b].length := tendsto_nhds_unique hconst hlim
  norm_num at heq

end Computability
