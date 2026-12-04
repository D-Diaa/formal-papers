module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Weighted Nested-Indicator $L^2$ and $L^4$ Maximal Inequalities

Reusable maximal inequalities for centered sums of nested indicator processes:

1. **Definitions and algebraic increment identity**:
   - `ProbabilityTheory.nestedIndicatorSum`:
     `∑ i, v i * (1_{V i ≤ t} - P.real {V i ≤ t})`.
   - `ProbabilityTheory.nestedIndicatorIncSum`:
     `∑ i, v i * (1_{l < V i ≤ t} - P.real {l < V i ≤ t})`.
   - `ProbabilityTheory.nestedIndicatorSum_sub_eq_incSum`:
     `nestedIndicatorSum P V v t ω - nestedIndicatorSum P V v l ω =
     nestedIndicatorIncSum P V v l t ω` for `l ≤ t`.
2. **Weighted nested-indicator $L^2$ maximal inequalities**:
   - `ProbabilityTheory.integral_sq_iSup_nestedIndicator_le` and increment / reversed-time
     variants (`ProbabilityTheory.integral_sq_iSup_nestedIndicatorInc_le`,
     `ProbabilityTheory.integral_sq_iSup_nestedIndicatorRev_le`) bounding
     `∫ (⨆ t ∈ Icc l r, |∑ i, v i * (1_{l < V_i ≤ t} - P(l < V_i ≤ t))|)^2` by
     `16 * ∑ i, (v i)^2 * P(l < V_i ≤ r)` via ghost-sample Jensen, Rademacher symmetrization,
     and discrete sorted Doob $L^2$.
3. **Weighted nested-indicator $L^4$ maximal inequality**:
   - `ProbabilityTheory.integral_pow_four_iSup_nestedIndicatorInc_le` bounding the fourth moment of
     the same supremum by `160 * ((∑ i, w i^2 * p i)^2 + ∑ i, w i^4 * p i)` via Rademacher
     fourth-moment expansion and discrete Doob $L^4$.

## Main declarations

- `ProbabilityTheory.nestedIndicatorSum`, `ProbabilityTheory.nestedIndicatorIncSum`
- `ProbabilityTheory.nestedIndicatorSum_sub_eq_incSum`
- `ProbabilityTheory.integral_sq_iSup_nestedIndicator_le`,
  `ProbabilityTheory.integral_sq_iSup_nestedIndicatorInc_le`,
  `ProbabilityTheory.integral_sq_iSup_nestedIndicatorRev_le`,
  `ProbabilityTheory.integral_pow_four_iSup_nestedIndicatorInc_le`
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Nested-Indicator Sums and Maximal Inequalities -/

section NestedIndicatorsMaximal

/-- Weighted nested-indicator centered sum `∑ i, v i * (1_{V i ≤ t} - P.real {V i ≤ t})`. -/
def nestedIndicatorSum {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : Fin m → Ω → ℝ≥0∞) (v : Fin m → ℝ) (t : ℝ≥0∞) (ω : Ω) : ℝ :=
  ∑ i : Fin m, v i * ((if V i ω ≤ t then (1 : ℝ) else 0) - P.real {ω' | V i ω' ≤ t})

/-- Definitional unfolding of `nestedIndicatorSum`. -/
theorem nestedIndicatorSum_def {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : Fin m → Ω → ℝ≥0∞) (v : Fin m → ℝ) (t : ℝ≥0∞) (ω : Ω) :
    nestedIndicatorSum P V v t ω =
      ∑ i : Fin m,
        v i * ((if V i ω ≤ t then (1 : ℝ) else 0) - P.real {ω' | V i ω' ≤ t}) := by
  rfl

/-- Weighted nested-indicator increment sum on `(l, t]`:
`∑ i, v i * (1_{l < V i ≤ t} - P.real {l < V i ≤ t})`. -/
def nestedIndicatorIncSum {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : Fin m → Ω → ℝ≥0∞) (v : Fin m → ℝ) (l t : ℝ≥0∞) (ω : Ω) : ℝ :=
  ∑ i : Fin m, v i *
    ((if l < V i ω ∧ V i ω ≤ t then (1 : ℝ) else 0) -
      P.real {ω' | l < V i ω' ∧ V i ω' ≤ t})

/-- Definitional unfolding of `nestedIndicatorIncSum`. -/
theorem nestedIndicatorIncSum_def {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : Fin m → Ω → ℝ≥0∞) (v : Fin m → ℝ) (l t : ℝ≥0∞) (ω : Ω) :
    nestedIndicatorIncSum P V v l t ω =
      ∑ i : Fin m, v i * ((if l < V i ω ∧ V i ω ≤ t then (1 : ℝ) else 0) -
        P.real {ω' | l < V i ω' ∧ V i ω' ≤ t}) := by
  rfl

/-- Algebraically, `nestedIndicatorSum P V v t ω - nestedIndicatorSum P V v l ω =
nestedIndicatorIncSum P V v l t ω` whenever `l ≤ t` and `V i` are measurable. -/
theorem nestedIndicatorSum_sub_eq_incSum {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {V : Fin m → Ω → ℝ≥0∞}
    (hV : ∀ i, Measurable (V i)) (v : Fin m → ℝ) {l t : ℝ≥0∞}
    (hlt : l ≤ t) (ω : Ω) :
    nestedIndicatorSum P V v t ω - nestedIndicatorSum P V v l ω =
      nestedIndicatorIncSum P V v l t ω := by
  rw [nestedIndicatorSum_def, nestedIndicatorSum_def, nestedIndicatorIncSum_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hind : (if V i ω ≤ t then (1 : ℝ) else 0) - (if V i ω ≤ l then (1 : ℝ) else 0) =
      if l < V i ω ∧ V i ω ≤ t then (1 : ℝ) else 0 := by
    by_cases h1 : V i ω ≤ l
    · have h2 : V i ω ≤ t := h1.trans hlt
      simp [h1, h2, not_lt.mpr h1]
    · have hlt' : l < V i ω := lt_of_not_ge h1
      by_cases h2 : V i ω ≤ t <;> simp [h1, h2, hlt']
  have hprob : P.real {ω' | V i ω' ≤ t} - P.real {ω' | V i ω' ≤ l} =
      P.real {ω' | l < V i ω' ∧ V i ω' ≤ t} := by
    have hsub : {ω' | V i ω' ≤ l} ⊆ {ω' | V i ω' ≤ t} := fun ω' h ↦ le_trans h hlt
    have hsdiff :
        {ω' | V i ω' ≤ t} \ {ω' | V i ω' ≤ l} = {ω' | l < V i ω' ∧ V i ω' ≤ t} := by
      ext ω'; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le]; tauto
    rw [← hsdiff, measureReal_sdiff hsub (measurableSet_le (hV i) measurable_const)]
  rw [← mul_sub]; congr 1; linarith

private lemma rademacher_doob_gain_nonneg {k : ℕ} (a : Fin k → ℝ) (p : ℕ)
    {j : ℕ} (hjk : j < k) :
    let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
    let X : ℕ → (Fin k → Bool) → ℝ := fun m ε ↦
      |∑ i : Fin k, if (i : ℕ) < m then sgn (ε i) * a i else 0|
    0 ≤ ∑ ε : Fin k → Bool,
      partialSups (fun m ↦ X m ε) j ^ p * (X (j + 1) ε - X j ε) := by
  intro sgn X
  let idx : Fin k := ⟨j, hjk⟩
  let flip : (Fin k → Bool) → (Fin k → Bool) := fun ε ↦ Function.update ε idx (!(ε idx))
  have hflip_inv : Function.Involutive flip := fun ε ↦ by
    ext i; by_cases hi : i = idx
    · subst hi; simp [flip]
    · simp [flip, hi]
  have hX_eq (ε : Fin k → Bool) {m : ℕ} (hmj : m ≤ j) : X m (flip ε) = X m ε := by
    dsimp only [X]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases him : (i : ℕ) < m
    · have hne : i ≠ idx := fun h ↦ by subst h; simp [idx] at him; omega
      simp [him, flip, hne]
    · simp [him]
  have hM_flip (ε : Fin k → Bool) :
      partialSups (fun m ↦ X m (flip ε)) j = partialSups (fun m ↦ X m ε) j := by
    simp only [partialSups_apply]
    exact Finset.sup'_congr (by simp) rfl fun m hm ↦ hX_eq ε (Finset.mem_Iic.mp hm)
  have hX_avg (ε : Fin k → Bool) : 2 * X j ε ≤ X (j + 1) ε + X (j + 1) (flip ε) := by
    let S : ℝ := ∑ i : Fin k, if (i : ℕ) < j then sgn (ε i) * a i else 0
    have hstep (η : Fin k → Bool) (hagree : ∀ i ≠ idx, η i = ε i) :
        X (j + 1) η = |S + sgn (η idx) * a idx| := by
      dsimp only [X, S]; congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
      have h1 : (idx : ℕ) < j + 1 := by simp [idx]
      have h0 : ¬ ((idx : ℕ) < j) := by simp [idx]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_right_of_eq_false _ _ (eq_false h0), zero_add, add_comm]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ idx := (Finset.mem_erase.mp hi).1
      have hne' : (i : ℕ) ≠ j := fun h ↦ hne (Fin.ext h)
      have hiff : ((i : ℕ) < j + 1) ↔ ((i : ℕ) < j) := by omega
      simp [hiff, hagree i hne]
    have hneg : sgn (flip ε idx) = -sgn (ε idx) := by
      simp only [flip, Function.update_self, sgn]; cases ε idx <;> simp
    rw [hstep ε (fun _ _ ↦ rfl), hstep (flip ε) (fun i hi ↦ Function.update_of_ne hi _ _),
      hneg, neg_mul, ← sub_eq_add_neg]
    have htri := abs_add_le (S + sgn (ε idx) * a idx) (S - sgn (ε idx) * a idx)
    have h2S : S + sgn (ε idx) * a idx + (S - sgn (ε idx) * a idx) = 2 * S := by ring
    rw [h2S, abs_mul, abs_of_pos zero_lt_two] at htri
    exact htri
  have hsum_flip :
      ∑ ε : Fin k → Bool, partialSups (fun m ↦ X m ε) j ^ p * (X (j + 1) ε - X j ε) =
      ∑ ε : Fin k → Bool, partialSups (fun m ↦ X m (flip ε)) j ^ p *
        (X (j + 1) (flip ε) - X j (flip ε)) :=
    (Equiv.sum_comp (hflip_inv.toPerm flip) _).symm
  have h2sum : 0 ≤ ∑ ε : Fin k → Bool,
      (partialSups (fun m ↦ X m ε) j ^ p * (X (j + 1) ε - X j ε) +
        partialSups (fun m ↦ X m (flip ε)) j ^ p * (X (j + 1) (flip ε) - X j (flip ε))) :=
    Finset.sum_nonneg fun ε _ ↦ by
      rw [hM_flip ε, hX_eq ε le_rfl]
      have hM_nn : 0 ≤ partialSups (fun m ↦ X m ε) j :=
        (abs_nonneg _).trans (le_partialSups_of_le (fun m ↦ X m ε) (Nat.zero_le j))
      nlinarith [pow_nonneg hM_nn p, hX_avg ε]
  rw [Finset.sum_add_distrib] at h2sum
  linarith

private lemma rademacher_sum_sq_and_pow_four (k : ℕ) (a : Fin k → ℝ) :
    (∑ ε : Fin k → Bool, (∑ i : Fin k, (if ε i then (1 : ℝ) else -1) * a i) ^ 2 =
      (2 : ℝ) ^ k * ∑ i : Fin k, a i ^ 2) ∧
    (∑ ε : Fin k → Bool, (∑ i : Fin k, (if ε i then (1 : ℝ) else -1) * a i) ^ 4 ≤
      3 * (2 : ℝ) ^ k * (∑ i : Fin k, a i ^ 2) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let a' : Fin k → ℝ := fun i ↦ a i.succ
    obtain ⟨ih2, ih4⟩ := ih a'
    let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun ε ↦ (ε 0, fun i ↦ ε i.succ)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl
        right_inv := fun ε ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i }
    have hsplit (f : ℝ → ℝ) :
        ∑ ε : Fin (k + 1) → Bool,
            f (∑ i : Fin (k + 1), (if ε i then (1 : ℝ) else -1) * a i) =
          ∑ ε' : Fin k → Bool,
            (f (a 0 + ∑ i : Fin k, (if ε' i then (1 : ℝ) else -1) * a' i) +
             f (-a 0 + ∑ i : Fin k, (if ε' i then (1 : ℝ) else -1) * a' i)) := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun ε' _ ↦ ?_
      rw [Fintype.sum_bool]
      simp [e, Fin.sum_univ_succ, a']
    have hsum_sq : ∑ i : Fin (k + 1), a i ^ 2 = a 0 ^ 2 + ∑ i : Fin k, a' i ^ 2 :=
      Fin.sum_univ_succ _
    refine ⟨?_, ?_⟩
    · rw [hsplit (· ^ 2)]
      have hpt (ε' : Fin k → Bool) :
          (a 0 + ∑ i : Fin k, (if ε' i then (1 : ℝ) else -1) * a' i) ^ 2 +
          (-a 0 + ∑ i : Fin k, (if ε' i then (1 : ℝ) else -1) * a' i) ^ 2 =
          2 * a 0 ^ 2 + 2 * (∑ i : Fin k, (if ε' i then (1 : ℝ) else -1) * a' i) ^ 2 := by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        ← Finset.mul_sum, ih2, hsum_sq, pow_succ]
      ring
    · rw [hsplit (· ^ 4)]
      have hpt (ε' : Fin k → Bool) :
          (a 0 + ∑ i : Fin k, (if ε' i then (1 : ℝ) else -1) * a' i) ^ 4 +
          (-a 0 + ∑ i : Fin k, (if ε' i then (1 : ℝ) else -1) * a' i) ^ 4 =
          2 * a 0 ^ 4 +
          12 * a 0 ^ 2 * (∑ i : Fin k, (if ε' i then (1 : ℝ) else -1) * a' i) ^ 2 +
          2 * (∑ i : Fin k, (if ε' i then (1 : ℝ) else -1) * a' i) ^ 4 := by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        ← Finset.mul_sum, ih2, hsum_sq]
      have h2k : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := pow_succ 2 k
      have ha4 : a 0 ^ 4 = (a 0 ^ 2) ^ 2 := by ring
      rw [h2k, ha4]
      nlinarith [ih4, pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k, sq_nonneg (a 0 ^ 2)]

private lemma rademacher_doob_l2_fin {k : ℕ} (a : Fin k → ℝ) :
    (∑ ε : Fin k → Bool,
      ((Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
        (fun j ↦
          |∑ i : Fin k, if (i : ℕ) < j then (if ε i then (1 : ℝ) else -1) * a i else 0|)) ^ 2)
      ≤ 4 * (2 : ℝ) ^ k * ∑ i : Fin k, a i ^ 2 := by
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : ℕ → (Fin k → Bool) → ℝ := fun j ε ↦
    |∑ i : Fin k, if (i : ℕ) < j then sgn (ε i) * a i else 0|
  have hpath (ε : Fin k → Bool) :
      partialSups (fun j ↦ X j ε) k ^ 2 ≤ 4 * X k ε ^ 2 -
        4 * ∑ j ∈ Finset.range k,
          partialSups (fun m ↦ X m ε) j * (X (j + 1) ε - X j ε) := by
    have h (n : ℕ) : partialSups (fun j ↦ X j ε) n ^ 2 ≤
        2 * X n ε * partialSups (fun j ↦ X j ε) n -
        2 * ∑ j ∈ Finset.range n,
          partialSups (fun m ↦ X m ε) j * (X (j + 1) ε - X j ε) := by
      induction n with
      | zero => simp; nlinarith [sq_nonneg (X 0 ε)]
      | succ n ih =>
        rw [Finset.sum_range_succ,
          show partialSups (fun j ↦ X j ε) (n + 1) =
              partialSups (fun j ↦ X j ε) n ⊔ X (n + 1) ε from partialSups_succ _ n]
        rcases le_total (X (n + 1) ε) (partialSups (fun j ↦ X j ε) n) with hle | hle
        · rw [sup_eq_left.mpr hle]; nlinarith
        · rw [sup_eq_right.mpr hle]
          nlinarith [sq_nonneg (X (n + 1) ε - partialSups (fun j ↦ X j ε) n)]
    nlinarith [h k, sq_nonneg (partialSups (fun j ↦ X j ε) k - 2 * X k ε)]
  have hterm_sq : ∑ ε : Fin k → Bool, X k ε ^ 2 = (2 : ℝ) ^ k * ∑ i : Fin k, a i ^ 2 := by
    have hXk (ε : Fin k → Bool) : X k ε ^ 2 = (∑ i : Fin k, sgn (ε i) * a i) ^ 2 := by
      dsimp only [X]; rw [sq_abs]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    simpa only [hXk] using (rademacher_sum_sq_and_pow_four k a).1
  have hsup_eq (ε : Fin k → Bool) :
      (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
        (fun j ↦ |∑ i : Fin k, if (i : ℕ) < j then sgn (ε i) * a i else 0|) =
      partialSups (fun j ↦ X j ε) k := by
    rw [partialSups_apply]
    exact Finset.sup'_congr Finset.nonempty_range_add_one
      (by ext j; simp only [Finset.mem_range, Finset.mem_Iic]; omega) fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl fun ε _ ↦ by rw [hsup_eq ε]]
  have hgain : 0 ≤ ∑ j ∈ Finset.range k,
      ∑ ε : Fin k → Bool, partialSups (fun m ↦ X m ε) j * (X (j + 1) ε - X j ε) :=
    Finset.sum_nonneg fun j hj ↦ by
      simpa only [pow_one] using rademacher_doob_gain_nonneg a 1 (Finset.mem_range.mp hj)
  calc ∑ ε : Fin k → Bool, partialSups (fun j ↦ X j ε) k ^ 2
      ≤ ∑ ε : Fin k → Bool, (4 * X k ε ^ 2 - 4 * ∑ j ∈ Finset.range k,
          partialSups (fun m ↦ X m ε) j * (X (j + 1) ε - X j ε)) :=
        Finset.sum_le_sum fun ε _ ↦ hpath ε
    _ = 4 * ∑ ε : Fin k → Bool, X k ε ^ 2 - 4 * ∑ j ∈ Finset.range k,
          ∑ ε : Fin k → Bool, partialSups (fun m ↦ X m ε) j * (X (j + 1) ε - X j ε) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4 * (2 : ℝ) ^ k * ∑ i : Fin k, a i ^ 2 := by rw [hterm_sq]; linarith

private lemma rademacher_doob_l4_fin {k : ℕ} (a : Fin k → ℝ) :
    (∑ ε : Fin k → Bool,
      ((Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
        (fun j ↦
          |∑ i : Fin k, if (i : ℕ) < j then (if ε i then (1 : ℝ) else -1) * a i else 0|)) ^ 4)
      ≤ 3 * (4 / 3 : ℝ) ^ 4 * (2 : ℝ) ^ k * (∑ i : Fin k, a i ^ 2) ^ 2 := by
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : ℕ → (Fin k → Bool) → ℝ := fun j ε ↦
    |∑ i : Fin k, if (i : ℕ) < j then sgn (ε i) * a i else 0|
  have hpath (ε : Fin k → Bool) :
      partialSups (fun j ↦ X j ε) k ^ 4 ≤
        (4 / 3 : ℝ) * (X k ε * partialSups (fun j ↦ X j ε) k ^ 3) -
        (4 / 3 : ℝ) * ∑ j ∈ Finset.range k,
          partialSups (fun m ↦ X m ε) j ^ 3 * (X (j + 1) ε - X j ε) := by
    have h (n : ℕ) : 3 * partialSups (fun j ↦ X j ε) n ^ 4 ≤
        4 * X n ε * partialSups (fun j ↦ X j ε) n ^ 3 -
        4 * ∑ j ∈ Finset.range n,
          partialSups (fun m ↦ X m ε) j ^ 3 * (X (j + 1) ε - X j ε) := by
      induction n with
      | zero => simp; nlinarith [pow_nonneg (abs_nonneg (∑ i : Fin k,
          if (i : ℕ) < 0 then sgn (ε i) * a i else 0)) 4]
      | succ n ih =>
        rw [Finset.sum_range_succ,
          show partialSups (fun j ↦ X j ε) (n + 1) =
              partialSups (fun j ↦ X j ε) n ⊔ X (n + 1) ε from partialSups_succ _ n]
        have hMn_nn : 0 ≤ partialSups (fun j ↦ X j ε) n :=
          (abs_nonneg _).trans (le_partialSups_of_le (fun j ↦ X j ε) (Nat.zero_le n))
        rcases le_total (X (n + 1) ε) (partialSups (fun j ↦ X j ε) n) with hle | hle
        · rw [sup_eq_left.mpr hle]; linarith
        · rw [sup_eq_right.mpr hle]
          have hpoly : 0 ≤ (X (n + 1) ε - partialSups (fun j ↦ X j ε) n) ^ 2 *
              (X (n + 1) ε ^ 2 + 2 * X (n + 1) ε * partialSups (fun j ↦ X j ε) n +
                3 * partialSups (fun j ↦ X j ε) n ^ 2) :=
            mul_nonneg (sq_nonneg _) (by nlinarith [abs_nonneg (∑ i : Fin k,
              if (i : ℕ) < n + 1 then sgn (ε i) * a i else 0)])
          linarith
    linarith [h k]
  have hgain : 0 ≤ ∑ j ∈ Finset.range k,
      ∑ ε : Fin k → Bool, partialSups (fun m ↦ X m ε) j ^ 3 * (X (j + 1) ε - X j ε) :=
    Finset.sum_nonneg fun j hj ↦ rademacher_doob_gain_nonneg a 3 (Finset.mem_range.mp hj)
  have hdoob_step : ∑ ε : Fin k → Bool, partialSups (fun j ↦ X j ε) k ^ 4 ≤
      (4 / 3 : ℝ) * ∑ ε : Fin k → Bool, X k ε * partialSups (fun j ↦ X j ε) k ^ 3 := by
    calc ∑ ε : Fin k → Bool, partialSups (fun j ↦ X j ε) k ^ 4
        ≤ ∑ ε : Fin k → Bool,
            ((4 / 3 : ℝ) * (X k ε * partialSups (fun j ↦ X j ε) k ^ 3) -
              (4 / 3 : ℝ) * ∑ j ∈ Finset.range k,
                partialSups (fun m ↦ X m ε) j ^ 3 * (X (j + 1) ε - X j ε)) :=
          Finset.sum_le_sum fun ε _ ↦ hpath ε
      _ = (4 / 3 : ℝ) * ∑ ε : Fin k → Bool, X k ε * partialSups (fun j ↦ X j ε) k ^ 3 -
            (4 / 3 : ℝ) * ∑ j ∈ Finset.range k, ∑ ε : Fin k → Bool,
              partialSups (fun m ↦ X m ε) j ^ 3 * (X (j + 1) ε - X j ε) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (4 / 3 : ℝ) * ∑ ε : Fin k → Bool, X k ε * partialSups (fun j ↦ X j ε) k ^ 3 := by
          linarith
  have hdoob_l4 : ∑ ε : Fin k → Bool, partialSups (fun j ↦ X j ε) k ^ 4 ≤
      (4 / 3 : ℝ) ^ 4 * ∑ ε : Fin k → Bool, X k ε ^ 4 := by
    have h1 :
        (4 / 3 : ℝ) * ∑ ε : Fin k → Bool, X k ε * partialSups (fun j ↦ X j ε) k ^ 3 ≤
        (1 / 4 : ℝ) * (4 / 3 : ℝ) ^ 4 * ∑ ε : Fin k → Bool, X k ε ^ 4 +
        (3 / 4 : ℝ) * ∑ ε : Fin k → Bool, partialSups (fun j ↦ X j ε) k ^ 4 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ε _ ↦ ?_
      have hx : 0 ≤ X k ε := abs_nonneg _
      have hy : 0 ≤ partialSups (fun j ↦ X j ε) k :=
        (abs_nonneg _).trans (le_partialSups_of_le (fun j ↦ X j ε) (Nat.zero_le k))
      have hpoly : 0 ≤ ((4 / 3 : ℝ) * X k ε - partialSups (fun j ↦ X j ε) k) ^ 2 *
          (((4 / 3 : ℝ) * X k ε) ^ 2 +
            2 * ((4 / 3 : ℝ) * X k ε) * partialSups (fun j ↦ X j ε) k +
            3 * partialSups (fun j ↦ X j ε) k ^ 2) := mul_nonneg (sq_nonneg _) (by positivity)
      linarith
    linarith
  have hrad4 :
      ∑ ε : Fin k → Bool, X k ε ^ 4 ≤ 3 * (2 : ℝ) ^ k * (∑ i : Fin k, a i ^ 2) ^ 2 := by
    have hXk4 (ε : Fin k → Bool) : X k ε ^ 4 = (∑ i : Fin k, sgn (ε i) * a i) ^ 4 := by
      dsimp only [X]; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    simpa only [hXk4] using (rademacher_sum_sq_and_pow_four k a).2
  have hsup_eq (ε : Fin k → Bool) :
      (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
        (fun j ↦ |∑ i : Fin k, if (i : ℕ) < j then sgn (ε i) * a i else 0|) =
      partialSups (fun j ↦ X j ε) k := by
    rw [partialSups_apply]
    exact Finset.sup'_congr Finset.nonempty_range_add_one
      (by ext j; simp only [Finset.mem_range, Finset.mem_Iic]; omega) fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl fun ε _ ↦ by rw [hsup_eq ε]]
  exact hdoob_l4.trans ((mul_le_mul_of_nonneg_left hrad4 (by positivity)).trans_eq (by ring))

private lemma fin_downward_closed_iff_lt_card {m : ℕ} {S : Finset (Fin m)}
    (hdown : ∀ k₁ k₂ : Fin m, (k₁ : ℕ) ≤ (k₂ : ℕ) → k₂ ∈ S → k₁ ∈ S) (k : Fin m) :
    k ∈ S ↔ (k : ℕ) < #S := by
  constructor
  · intro hk; by_contra hge
    have hsub : Finset.Iic k ⊆ S :=
      fun r hr ↦ hdown r k (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hr)) hk
    have := Finset.card_le_card hsub; rw [Fin.card_Iic] at this; omega
  · intro hkj; by_contra hkS
    have hsub : S ⊆ Finset.Iio k := fun r hr ↦ Finset.mem_Iio.mpr (Fin.lt_def.mpr (by
      by_contra hge; exact hkS (hdown k r (Nat.le_of_not_lt hge) hr)))
    have := Finset.card_le_card hsub; rw [Fin.card_Iio] at this; omega

/-- Helper predicate for forward (`rev = false`: `l < u ∧ u ≤ t`) or reversed (`rev = true`:
`t < u ∧ u ≤ r`) nested indicator windows on `[l, r]`. -/
private def winPred (rev : Bool) (l r t u : ℝ≥0∞) : Prop :=
  if rev then t < u ∧ u ≤ r else l < u ∧ u ≤ t

private instance (rev : Bool) (l r t u : ℝ≥0∞) : Decidable (winPred rev l r t u) := by
  dsimp only [winPred]; infer_instance

private lemma rademacher_iSup_nested_pow {m : ℕ} (rev : Bool) (x : Fin m → ℝ≥0∞)
    (v : Fin m → ℝ) (l r : ℝ≥0∞) (p : ℕ) :
    ∃ σ : Equiv.Perm (Fin m),
      let a : Fin m → ℝ :=
        fun k ↦ v (σ k) * (if l < x (σ k) ∧ x (σ k) ≤ r then (1 : ℝ) else 0)
      (∑ ε : Fin m → Bool,
        (⨆ t ∈ Set.Icc l r,
          |∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * v i *
            (if winPred rev l r t (x i) then (1 : ℝ) else 0)|) ^ p) ≤
      ∑ ε : Fin m → Bool,
        ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
          (fun j ↦ |∑ k : Fin m,
            if (k : ℕ) < j then (if ε k then (1 : ℝ) else -1) * a k else 0|)) ^ p := by
  let σ : Equiv.Perm (Fin m) := if rev then Fin.revPerm.trans (Tuple.sort x) else Tuple.sort x
  refine ⟨σ, ?_⟩
  let a : Fin m → ℝ :=
    fun k ↦ v (σ k) * (if l < x (σ k) ∧ x (σ k) ≤ r then (1 : ℝ) else 0)
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let M : (Fin m → Bool) → ℝ := fun ε ↦
    (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
      (fun j ↦ |∑ k : Fin m, if (k : ℕ) < j then sgn (ε (σ k)) * a k else 0|)
  have hpt (ε : Fin m → Bool) :
      (⨆ t ∈ Set.Icc l r,
        |∑ i : Fin m, sgn (ε i) * v i *
          (if winPred rev l r t (x i) then (1 : ℝ) else 0)|) ≤ M ε := by
    have hM_nn : 0 ≤ M ε := (abs_nonneg _).trans
      (Finset.le_sup'
        (f := fun j ↦ |∑ k : Fin m, if (k : ℕ) < j then sgn (ε (σ k)) * a k else 0|)
        (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
    refine ciSup_le fun t ↦ ?_
    by_cases ht : t ∈ Set.Icc l r
    · rw [ciSup_pos ht]
      let S : Finset (Fin m) :=
        Finset.univ.filter (fun k ↦ if rev then t < x (σ k) else x (σ k) ≤ t)
      have hS_down : ∀ k₁ k₂ : Fin m, (k₁ : ℕ) ≤ (k₂ : ℕ) → k₂ ∈ S → k₁ ∈ S := by
        intro k₁ k₂ h12 hk2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk2 ⊢
        cases rev
        · simp only [Bool.false_eq_true, ↓reduceIte] at hk2 ⊢
          have hσ : σ = Tuple.sort x := by simp [σ]
          rw [hσ] at hk2 ⊢; exact (Tuple.monotone_sort x h12).trans hk2
        · simp only [↓reduceIte] at hk2 ⊢
          have hσ : σ = Fin.revPerm.trans (Tuple.sort x) := by simp [σ]
          rw [hσ] at hk2 ⊢
          have hrev_le : (Fin.rev k₂ : ℕ) ≤ (Fin.rev k₁ : ℕ) := by
            simp [Fin.val_rev]; omega
          exact lt_of_lt_of_le hk2 (Tuple.monotone_sort x hrev_le)
      let j : ℕ := #S
      have hj_mem : j ∈ Finset.range (m + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le
          ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m)))
      have hS_eq := fin_downward_closed_iff_lt_card hS_down
      have hsum_eq :
          ∑ i : Fin m, sgn (ε i) * v i * (if winPred rev l r t (x i) then (1 : ℝ) else 0) =
          ∑ k : Fin m, if (k : ℕ) < j then sgn (ε (σ k)) * a k else 0 := by
        rw [← Equiv.sum_comp σ]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hmem : (if rev then t < x (σ k) else x (σ k) ≤ t) ↔ (k : ℕ) < j := by
          rw [← hS_eq k]; simp [S]
        dsimp only [a, winPred]
        cases rev
        · simp only [Bool.false_eq_true, ↓reduceIte] at hmem ⊢
          by_cases hkt : x (σ k) ≤ t
          · have hkj := hmem.mp hkt
            have hkr := hkt.trans ht.2
            by_cases hlk : l < x (σ k) <;> simp [hkt, hkr, hkj, hlk]
          · have hkj : ¬ ((k : ℕ) < j) := fun h ↦ hkt (hmem.mpr h)
            simp [hkt, hkj]
        · simp only [↓reduceIte] at hmem ⊢
          by_cases htk : t < x (σ k)
          · have hkj := hmem.mp htk
            have hlk := lt_of_le_of_lt ht.1 htk
            by_cases hkr : x (σ k) ≤ r <;> simp [htk, hkr, hkj, hlk]
          · have hkj : ¬ ((k : ℕ) < j) := fun h ↦ htk (hmem.mpr h)
            simp [htk, hkj]
      rw [hsum_eq]
      exact Finset.le_sup' (f := fun j' ↦
        |∑ k : Fin m, if (k : ℕ) < j' then sgn (ε (σ k)) * a k else 0|) hj_mem
    · rw [ciSup_neg ht, Real.sSup_empty]; exact hM_nn
  have hreidx : ∑ ε : Fin m → Bool, M ε ^ p =
      ∑ ε : Fin m → Bool,
        ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
          (fun j ↦ |∑ k : Fin m, if (k : ℕ) < j then sgn (ε k) * a k else 0|)) ^ p := by
    let e : (Fin m → Bool) ≃ (Fin m → Bool) := Equiv.piCongrLeft' (fun _ ↦ Bool) σ.symm
    have hcomp (ε : Fin m → Bool) :
        M ε = (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
          (fun j ↦ |∑ k : Fin m, if (k : ℕ) < j then sgn (e ε k) * a k else 0|) := by
      dsimp only [M, e, Equiv.piCongrLeft', Equiv.coe_fn_mk]; simp
    simp_rw [hcomp]
    exact Equiv.sum_comp e fun ε' : Fin m → Bool ↦
      ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
        (fun j ↦ |∑ k : Fin m, if (k : ℕ) < j then sgn (ε' k) * a k else 0|)) ^ p
  change ∑ ε : Fin m → Bool,
      (⨆ t ∈ Set.Icc l r,
        |∑ i : Fin m, sgn (ε i) * v i *
          (if winPred rev l r t (x i) then (1 : ℝ) else 0)|) ^ p ≤ _
  rw [← hreidx]
  refine Finset.sum_le_sum fun ε _ ↦ pow_le_pow_left₀ ?_ (hpt ε) p
  by_cases hlr : l ≤ r
  · refine le_ciSup_of_le ?_ l (by rw [ciSup_pos ⟨le_rfl, hlr⟩]; exact abs_nonneg _)
    refine ⟨∑ i : Fin m, |v i|, ?_⟩
    rintro y ⟨t, rfl⟩; dsimp only
    by_cases ht : t ∈ Set.Icc l r
    · rw [ciSup_pos ht]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_mul]
      have hs : |sgn (ε i)| = 1 := by dsimp only [sgn]; cases ε i <;> simp
      rw [hs, one_mul]; split_ifs <;> simp
    · rw [ciSup_neg ht, Real.sSup_empty]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · simp [Set.Icc_eq_empty hlr]

private lemma iSup_Icc_winPred_eq_sup' {m : ℕ} (rev : Bool)
    (x y : Fin m → ℝ≥0∞) (v : Fin m → ℝ) (l r : ℝ≥0∞) (hlr : l ≤ r) :
    (⨆ t ∈ Set.Icc l r,
      |∑ i : Fin m, v i * ((if winPred rev l r t (x i) then (1 : ℝ) else 0) -
        (if winPred rev l r t (y i) then (1 : ℝ) else 0))|) =
    ((Finset.univ.image (fun i : Fin m ↦ max l (min r (x i))) ∪
      Finset.univ.image (fun i : Fin m ↦ max l (min r (y i))) ∪ {l}).sup' (by simp) fun t ↦
      |∑ i : Fin m, v i * ((if winPred rev l r t (x i) then (1 : ℝ) else 0) -
        (if winPred rev l r t (y i) then (1 : ℝ) else 0))|) := by
  let F : ℝ≥0∞ → ℝ := fun t ↦
    |∑ i : Fin m, v i * ((if winPred rev l r t (x i) then (1 : ℝ) else 0) -
      (if winPred rev l r t (y i) then (1 : ℝ) else 0))|
  let K : Finset ℝ≥0∞ :=
    Finset.univ.image (fun i : Fin m ↦ max l (min r (x i))) ∪
    Finset.univ.image (fun i : Fin m ↦ max l (min r (y i))) ∪ {l}
  have hKne : K.Nonempty := by simp [K]
  have hKsub : ∀ t ∈ K, t ∈ Set.Icc l r := fun t ht ↦ by
    simp only [K, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at ht
    rcases ht with (⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl
    · exact ⟨le_max_left _ _, max_le hlr (min_le_left _ _)⟩
    · exact ⟨le_max_left _ _, max_le hlr (min_le_left _ _)⟩
    · exact ⟨le_rfl, hlr⟩
  have hbdd : BddAbove (Set.range fun t : ℝ≥0∞ ↦ ⨆ (_ : t ∈ Set.Icc l r), F t) := by
    refine ⟨∑ i : Fin m, 2 * |v i|, ?_⟩
    rintro z ⟨t, rfl⟩; dsimp only
    by_cases ht : t ∈ Set.Icc l r
    · rw [ciSup_pos ht]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      have : |(if winPred rev l r t (x i) then (1 : ℝ) else 0) -
          (if winPred rev l r t (y i) then (1 : ℝ) else 0)| ≤ 2 := by split_ifs <;> norm_num
      nlinarith [abs_nonneg (v i)]
    · rw [ciSup_neg ht, Real.sSup_empty]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
  change (⨆ t ∈ Set.Icc l r, F t) = K.sup' hKne F
  refine le_antisymm ?_ (Finset.sup'_le hKne _ fun t ht ↦
    le_ciSup_of_le hbdd t (by rw [ciSup_pos (hKsub t ht)]))
  refine ciSup_le fun t ↦ ?_
  by_cases ht : t ∈ Set.Icc l r
  · rw [ciSup_pos ht]
    let Kt := K.filter (fun u ↦ u ≤ t)
    have hKt_ne : Kt.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨by simp [K], ht.1⟩⟩
    let t' := Kt.max' hKt_ne
    have ht'_mem : t' ∈ K := (Finset.mem_filter.mp (Finset.max'_mem Kt hKt_ne)).1
    have ht'_le : t' ≤ t := (Finset.mem_filter.mp (Finset.max'_mem Kt hKt_ne)).2
    have hiff (u : ℝ≥0∞) (huK : max l (min r u) ∈ K) :
        winPred rev l r t u ↔ winPred rev l r t' u := by
      dsimp only [winPred]; cases rev
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun ⟨hlu, hut⟩ ↦ ⟨hlu, ?_⟩,
          fun ⟨hlu, hut'⟩ ↦ ⟨hlu, hut'.trans ht'_le⟩⟩
        have heq : max l (min r u) = u := by rw [min_eq_right (hut.trans ht.2), max_eq_right hlu.le]
        exact Finset.le_max' Kt u (Finset.mem_filter.mpr ⟨heq ▸ huK, hut⟩)
      · simp only [↓reduceIte]
        refine ⟨fun ⟨htu, hur⟩ ↦ ⟨lt_of_le_of_lt ht'_le htu, hur⟩,
          fun ⟨ht'u, hur⟩ ↦ ⟨?_, hur⟩⟩
        by_contra hnot
        have hut : u ≤ t := le_of_not_gt hnot
        have hlu : l ≤ u := (hKsub t' ht'_mem).1.trans ht'u.le
        have heq : max l (min r u) = u := by rw [min_eq_right hur, max_eq_right hlu]
        exact absurd (Finset.le_max' Kt u (Finset.mem_filter.mpr ⟨heq ▸ huK, hut⟩))
          (not_le_of_gt ht'u)
    have hF_eq : F t = F t' := by
      dsimp only [F]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hx := hiff (x i) (by simp [K])
      have hy := hiff (y i) (by simp [K])
      simp [hx, hy]
    rw [hF_eq]; exact Finset.le_sup' F ht'_mem
  · rw [ciSup_neg ht, Real.sSup_empty]
    exact (abs_nonneg _).trans (Finset.le_sup' F (by simp [K] : l ∈ K))

private lemma measurable_iSup_Icc_winPred_diff {m : ℕ} (rev : Bool) (v : Fin m → ℝ)
    (l r : ℝ≥0∞) :
    Measurable fun p : (Fin m → ℝ≥0∞) × (Fin m → ℝ≥0∞) ↦
      ⨆ t ∈ Set.Icc l r,
        |∑ i : Fin m, v i * ((if winPred rev l r t (p.1 i) then (1 : ℝ) else 0) -
          (if winPred rev l r t (p.2 i) then (1 : ℝ) else 0))| := by
  by_cases hlr : l ≤ r
  · let tfn : (Fin m ⊕ Fin m ⊕ Unit) → (Fin m → ℝ≥0∞) × (Fin m → ℝ≥0∞) → ℝ≥0∞ :=
      fun tag p ↦ match tag with
      | Sum.inl i => max l (min r (p.1 i))
      | Sum.inr (Sum.inl i) => max l (min r (p.2 i))
      | Sum.inr (Sum.inr ()) => l
    let G : (Fin m ⊕ Fin m ⊕ Unit) → (Fin m → ℝ≥0∞) × (Fin m → ℝ≥0∞) → ℝ :=
      fun tag p ↦
        |∑ i : Fin m, v i * ((if winPred rev l r (tfn tag p) (p.1 i) then (1 : ℝ) else 0) -
          (if winPred rev l r (tfn tag p) (p.2 i) then (1 : ℝ) else 0))|
    have hne : (Finset.univ : Finset (Fin m ⊕ Fin m ⊕ Unit)).Nonempty :=
      ⟨Sum.inr (Sum.inr ()), Finset.mem_univ _⟩
    have heq : (fun p : (Fin m → ℝ≥0∞) × (Fin m → ℝ≥0∞) ↦
        ⨆ t ∈ Set.Icc l r,
          |∑ i : Fin m, v i * ((if winPred rev l r t (p.1 i) then (1 : ℝ) else 0) -
            (if winPred rev l r t (p.2 i) then (1 : ℝ) else 0))|) =
        Finset.univ.sup' hne G := by
      ext ⟨x, y⟩
      rw [iSup_Icc_winPred_eq_sup' rev x y v l r hlr, Finset.sup'_apply]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun t ht ↦ ?_
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton] at ht
        rcases ht with (⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl
        · exact Finset.le_sup' (f := fun tag ↦ G tag (x, y)) (Finset.mem_univ (Sum.inl i))
        · exact Finset.le_sup' (f := fun tag ↦ G tag (x, y))
            (Finset.mem_univ (Sum.inr (Sum.inl i)))
        · exact Finset.le_sup' (f := fun tag ↦ G tag (x, y))
            (Finset.mem_univ (Sum.inr (Sum.inr ())))
      · refine Finset.sup'_le _ _ fun tag _ ↦ ?_
        let F0 : ℝ≥0∞ → ℝ := fun t ↦
          |∑ i : Fin m, v i * ((if winPred rev l r t (x i) then (1 : ℝ) else 0) -
            (if winPred rev l r t (y i) then (1 : ℝ) else 0))|
        rcases tag with i | (i | u)
        · exact Finset.le_sup' (f := F0) (by simp [tfn])
        · exact Finset.le_sup' (f := F0) (by simp [tfn])
        · cases u; exact Finset.le_sup' (f := F0) (by simp [tfn])
    rw [heq]
    refine Finset.measurable_sup' hne fun tag _ ↦ ?_
    have ht_meas : Measurable (tfn tag) := by
      rcases tag with i | (i | u)
      · exact measurable_const.max
          (measurable_const.min ((measurable_pi_apply i).comp measurable_fst))
      · exact measurable_const.max
          (measurable_const.min ((measurable_pi_apply i).comp measurable_snd))
      · cases u; exact measurable_const
    have hmeas_ind {g : (Fin m → ℝ≥0∞) × (Fin m → ℝ≥0∞) → ℝ≥0∞}
        (hg : Measurable g) :
        Measurable fun p ↦ if winPred rev l r (tfn tag p) (g p) then (1 : ℝ) else 0 := by
      dsimp only [winPred]; cases rev
      · exact measurable_const.ite
          ((measurableSet_lt measurable_const hg).inter (measurableSet_le hg ht_meas))
          measurable_const
      · exact measurable_const.ite
          ((measurableSet_lt ht_meas hg).inter (measurableSet_le hg measurable_const))
          measurable_const
    refine continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul ?_)
    exact (hmeas_ind ((measurable_pi_apply i).comp measurable_fst)).sub
      (hmeas_ind ((measurable_pi_apply i).comp measurable_snd))
  · simp [Set.Icc_eq_empty hlr]

private lemma measurable_iSup_Icc_winPred {m : ℕ} (rev : Bool) (v : Fin m → ℝ)
    (l r : ℝ≥0∞) :
    Measurable fun x : Fin m → ℝ≥0∞ ↦
      ⨆ t ∈ Set.Icc l r,
        |∑ i : Fin m, v i * (if winPred rev l r t (x i) then (1 : ℝ) else 0)| := by
  have h := (measurable_iSup_Icc_winPred_diff rev v l r).comp
    (measurable_id.prodMk (measurable_const (a := fun _ : Fin m ↦ (0 : ℝ≥0∞))))
  have heq : ((fun p : (Fin m → ℝ≥0∞) × (Fin m → ℝ≥0∞) ↦ ⨆ t ∈ Set.Icc l r,
        |∑ i : Fin m, v i * ((if winPred rev l r t (p.1 i) then (1 : ℝ) else 0) -
          (if winPred rev l r t (p.2 i) then (1 : ℝ) else 0))|) ∘
      fun x : Fin m → ℝ≥0∞ ↦ (x, fun _ ↦ (0 : ℝ≥0∞))) =
      fun x ↦ ⨆ t ∈ Set.Icc l r,
        |∑ i : Fin m, v i * (if winPred rev l r t (x i) then (1 : ℝ) else 0)| := by
    ext x; dsimp only [Function.comp_apply]
    refine iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h0 : ¬ winPred rev l r t (0 : ℝ≥0∞) := by dsimp only [winPred]; cases rev <;> simp
    simp [h0]
  rwa [← heq]

private lemma iSup_Icc_abs_nonneg_and_le {f : ℝ≥0∞ → ℝ} {l r : ℝ≥0∞} {C : ℝ}
    (hC : 0 ≤ C) (hB : ∀ t ∈ Set.Icc l r, |f t| ≤ C) :
    0 ≤ (⨆ t ∈ Set.Icc l r, |f t|) ∧ (⨆ t ∈ Set.Icc l r, |f t|) ≤ C := by
  have hbdd : BddAbove (Set.range fun t : ℝ≥0∞ ↦ ⨆ (_ : t ∈ Set.Icc l r), |f t|) := by
    refine ⟨C, ?_⟩; rintro z ⟨t, rfl⟩; dsimp only
    by_cases ht : t ∈ Set.Icc l r
    · rw [ciSup_pos ht]; exact hB t ht
    · rw [ciSup_neg ht, Real.sSup_empty]; exact hC
  refine ⟨?_, ciSup_le fun t ↦ ?_⟩
  · by_cases hlr : l ≤ r
    · exact le_ciSup_of_le hbdd l (by rw [ciSup_pos ⟨le_rfl, hlr⟩]; exact abs_nonneg _)
    · simp [Set.Icc_eq_empty hlr]
  · by_cases ht : t ∈ Set.Icc l r
    · rw [ciSup_pos ht]; exact hB t ht
    · rw [ciSup_neg ht, Real.sSup_empty]; exact hC

private lemma isProbabilityMeasure_map_coord {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Fin m → Ω → ℝ≥0∞}
    (hV : ∀ i, Measurable (V i)) (i : Fin m) :
    IsProbabilityMeasure (P.map (V i)) :=
  ⟨by rw [Measure.map_apply (hV i) MeasurableSet.univ]; exact measure_univ⟩

private lemma nested_symm_master {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Fin m → Ω → ℝ≥0∞}
    (hV : ∀ i, Measurable (V i)) (hind : iIndepFun V P) (rev : Bool) (v : Fin m → ℝ)
    (l r : ℝ≥0∞) {p : ℕ} (hp : 1 ≤ p) {F : Ω → ℝ} (hF_nn : ∀ ω, 0 ≤ F ω)
    (hF_le : ∀ ω, F ω ≤ ⨆ t ∈ Set.Icc l r,
      |∑ i : Fin m, v i * ((if winPred rev l r t (V i ω) then (1 : ℝ) else 0) -
        P.real {ω' | winPred rev l r t (V i ω')})|) :
    ∫ ω, F ω ^ p ∂P ≤
      (2 : ℝ) ^ p * ((2 : ℝ) ^ m)⁻¹ * ∫ x : Fin m → ℝ≥0∞,
        (∑ ε : Fin m → Bool,
          (⨆ t ∈ Set.Icc l r,
            |∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * v i *
              (if winPred rev l r t (x i) then (1 : ℝ) else 0)|) ^ p)
        ∂(Measure.pi fun i ↦ P.map (V i)) := by
  let μ : Fin m → Measure ℝ≥0∞ := fun i ↦ P.map (V i)
  have : ∀ i, IsProbabilityMeasure (μ i) := isProbabilityMeasure_map_coord hV
  let ν : Measure (Fin m → ℝ≥0∞) := Measure.pi μ
  have : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _
  let φ : Ω → (Fin m → ℝ≥0∞) := fun ω i ↦ V i ω
  have hφ_meas : Measurable φ := Measurable.of_eval hV
  have hmap : P.map φ = ν :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hV i).aemeasurable).mp hind
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let H : (Fin m → Bool) → (Fin m → ℝ≥0∞) × (Fin m → ℝ≥0∞) → ℝ := fun ε q ↦
    ⨆ t ∈ Set.Icc l r,
      |∑ i : Fin m, sgn (ε i) * v i *
        ((if winPred rev l r t (q.1 i) then (1 : ℝ) else 0) -
          (if winPred rev l r t (q.2 i) then (1 : ℝ) else 0))|
  let K : (Fin m → Bool) → (Fin m → ℝ≥0∞) → ℝ := fun ε x ↦
    ⨆ t ∈ Set.Icc l r,
      |∑ i : Fin m, sgn (ε i) * v i * (if winPred rev l r t (x i) then (1 : ℝ) else 0)|
  let C : ℝ := ∑ i : Fin m, 2 * |v i|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hH_meas (ε : Fin m → Bool) : Measurable (H ε) :=
    measurable_iSup_Icc_winPred_diff rev (fun i ↦ sgn (ε i) * v i) l r
  have hK_meas (ε : Fin m → Bool) : Measurable (K ε) :=
    measurable_iSup_Icc_winPred rev (fun i ↦ sgn (ε i) * v i) l r
  have hH_pt (ε : Fin m → Bool) (q : (Fin m → ℝ≥0∞) × (Fin m → ℝ≥0∞))
      (t : ℝ≥0∞) :
      |∑ i : Fin m, sgn (ε i) * v i * ((if winPred rev l r t (q.1 i) then (1 : ℝ) else 0) -
        (if winPred rev l r t (q.2 i) then (1 : ℝ) else 0))| ≤ C :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul, abs_mul]
      have hs : |sgn (ε i)| = 1 := by dsimp only [sgn]; cases ε i <;> simp
      have hd : |(if winPred rev l r t (q.1 i) then (1 : ℝ) else 0) -
          (if winPred rev l r t (q.2 i) then (1 : ℝ) else 0)| ≤ 2 := by split_ifs <;> norm_num
      rw [hs, one_mul]; nlinarith [abs_nonneg (v i)])
  have hK_pt (ε : Fin m → Bool) (x : Fin m → ℝ≥0∞) (t : ℝ≥0∞) :
      |∑ i : Fin m, sgn (ε i) * v i *
        (if winPred rev l r t (x i) then (1 : ℝ) else 0)| ≤ C :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul, abs_mul]
      have hs : |sgn (ε i)| = 1 := by dsimp only [sgn]; cases ε i <;> simp
      rw [hs, one_mul]; split_ifs
      · rw [abs_one, mul_one]; linarith [abs_nonneg (v i)]
      · simp [abs_nonneg])
  have hH_nb (ε : Fin m → Bool) (q : (Fin m → ℝ≥0∞) × (Fin m → ℝ≥0∞)) :
      0 ≤ H ε q ∧ H ε q ≤ C :=
    iSup_Icc_abs_nonneg_and_le hC_nn fun t _ ↦ hH_pt ε q t
  have hK_nb (ε : Fin m → Bool) (x : Fin m → ℝ≥0∞) : 0 ≤ K ε x ∧ K ε x ≤ C :=
    iSup_Icc_abs_nonneg_and_le hC_nn fun t _ ↦ hK_pt ε x t
  have hH_int (ε : Fin m → Bool) : Integrable (fun q ↦ H ε q ^ p) (ν.prod ν) :=
    Integrable.of_bound ((hH_meas ε).pow_const p).aestronglyMeasurable
      (C ^ p) (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hH_nb ε q).1 p)]
        exact pow_le_pow_left₀ (hH_nb ε q).1 (hH_nb ε q).2 p)
  have hK_int (ε : Fin m → Bool) : Integrable (fun x ↦ K ε x ^ p) ν :=
    Integrable.of_bound ((hK_meas ε).pow_const p).aestronglyMeasurable
      (C ^ p) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hK_nb ε x).1 p)]
        exact pow_le_pow_left₀ (hK_nb ε x).1 (hK_nb ε x).2 p)
  let ε₀ : Fin m → Bool := fun _ ↦ true
  have hstep1 : ∫ ω, F ω ^ p ∂P ≤ ∫ q, H ε₀ q ^ p ∂(ν.prod ν) := by
    have hH1 (x : Fin m → ℝ≥0∞) : Integrable (fun y ↦ H ε₀ (x, y)) ν :=
      Integrable.of_bound
        ((hH_meas ε₀).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        C (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hH_nb ε₀ (x, y)).1]; exact (hH_nb ε₀ _).2)
    have hHp (x : Fin m → ℝ≥0∞) : Integrable (fun y ↦ H ε₀ (x, y) ^ p) ν :=
      Integrable.of_bound
        (((hH_meas ε₀).comp
          (measurable_const.prodMk measurable_id)).pow_const p).aestronglyMeasurable
        (C ^ p) (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hH_nb ε₀ (x, y)).1 p)]
          exact pow_le_pow_left₀ (hH_nb ε₀ _).1 (hH_nb ε₀ _).2 p)
    have hpt (ω : Ω) : F ω ^ p ≤ ∫ y, H ε₀ (φ ω, y) ^ p ∂ν := by
      have hF_int : F ω ≤ ∫ y, H ε₀ (φ ω, y) ∂ν :=
        (hF_le ω).trans <| ciSup_le fun t ↦ by
        by_cases ht : t ∈ Set.Icc l r
        · rw [ciSup_pos ht]
          have hS_meas : MeasurableSet {u : ℝ≥0∞ | winPred rev l r t u} := by
            dsimp only [winPred]; cases rev
            · exact (measurableSet_Ioc : MeasurableSet (Set.Ioc l t))
            · exact (measurableSet_Ioc : MeasurableSet (Set.Ioc t r))
          have hmean (i : Fin m) :
              ∫ y, (if winPred rev l r t (y i) then (1 : ℝ) else 0) ∂ν =
                P.real {ω' | winPred rev l r t (V i ω')} := by
            let g : ℝ≥0∞ → ℝ :=
              ({u | winPred rev l r t u}).indicator (1 : ℝ≥0∞ → ℝ)
            have h1 :
                (fun y : Fin m → ℝ≥0∞ ↦
                  if winPred rev l r t (y i) then (1 : ℝ) else 0) =
                  fun y ↦ g (y i) := by ext y; simp [g, Set.indicator]
            have hmp := (measurePreserving_eval μ i).map_eq
            rw [h1, ← integral_map (measurable_pi_apply i).aemeasurable
              (by rw [hmp]; exact (measurable_const.indicator hS_meas).aestronglyMeasurable), hmp,
              integral_indicator_one hS_meas]
            simp only [μ, Measure.real, Measure.map_apply (hV i) hS_meas]; rfl
          have hind_int (i : Fin m) : Integrable (fun y : Fin m → ℝ≥0∞ ↦
              if winPred rev l r t (y i) then (1 : ℝ) else 0) ν :=
            Integrable.of_bound ((measurable_const.ite (hS_meas.preimage (measurable_pi_apply i))
              measurable_const).aestronglyMeasurable) 1
              (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
          have hterm_int (i : Fin m) : Integrable (fun y : Fin m → ℝ≥0∞ ↦
              v i * ((if winPred rev l r t (φ ω i) then (1 : ℝ) else 0) -
                (if winPred rev l r t (y i) then (1 : ℝ) else 0))) ν :=
            ((integrable_const _).sub (hind_int i)).const_mul (v i)
          have hsum_eq :
              ∑ i : Fin m, v i * ((if winPred rev l r t (V i ω) then (1 : ℝ) else 0) -
                P.real {ω' | winPred rev l r t (V i ω')}) =
              ∫ y, (∑ i : Fin m, v i * ((if winPred rev l r t (φ ω i) then (1 : ℝ) else 0) -
                (if winPred rev l r t (y i) then (1 : ℝ) else 0))) ∂ν := by
            rw [integral_finsetSum _ fun i _ ↦ hterm_int i]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_const_mul, integral_sub (integrable_const _) (hind_int i), integral_const,
              probReal_univ, one_smul, hmean i]
          rw [hsum_eq]
          refine abs_integral_le_integral_abs.trans (integral_mono
            ((integrable_finsetSum _ fun i _ ↦ hterm_int i).abs) (hH1 (φ ω)) fun y ↦ ?_)
          refine le_ciSup_of_le ⟨C, ?_⟩ t (by rw [ciSup_pos ht]; simp [ε₀, sgn])
          rintro z ⟨s, rfl⟩; dsimp only
          by_cases hs : s ∈ Set.Icc l r
          · rw [ciSup_pos hs]; exact hH_pt ε₀ (φ ω, y) s
          · rw [ciSup_neg hs, Real.sSup_empty]; exact hC_nn
        · rw [ciSup_neg ht, Real.sSup_empty]
          exact integral_nonneg fun y ↦ (hH_nb ε₀ (φ ω, y)).1
      exact (pow_le_pow_left₀ (hF_nn ω) hF_int p).trans
        (ConvexOn.map_integral_le (convexOn_pow p) (continuous_pow p).continuousOn isClosed_Ici
          (.of_forall fun y ↦ (hH_nb ε₀ (φ ω, y)).1) (hH1 (φ ω)) (hHp (φ ω)))
    have hrhs_P : Integrable (fun ω ↦ ∫ y, H ε₀ (φ ω, y) ^ p ∂ν) P := by
      have h1 : Integrable (fun x ↦ ∫ y, H ε₀ (x, y) ^ p ∂ν) (P.map φ) := by
        rw [hmap]; exact (hH_int ε₀).integral_prod_left
      exact h1.comp_measurable hφ_meas
    have hle : ∫ ω, F ω ^ p ∂P ≤ ∫ ω, (∫ y, H ε₀ (φ ω, y) ^ p ∂ν) ∂P := by
      by_cases hFi : Integrable (fun ω ↦ F ω ^ p) P
      · exact integral_mono hFi hrhs_P hpt
      · rw [integral_undef hFi]
        exact integral_nonneg fun ω ↦
          integral_nonneg fun y ↦ pow_nonneg (hH_nb ε₀ (φ ω, y)).1 p
    refine hle.trans_eq ?_
    rw [integral_prod _ (hH_int ε₀)]
    have hmap_int : ∫ ω, (∫ y, H ε₀ (φ ω, y) ^ p ∂ν) ∂P =
        ∫ x, (∫ y, H ε₀ (x, y) ^ p ∂ν) ∂(P.map φ) :=
      (integral_map hφ_meas.aemeasurable
        ((hH_int ε₀).integral_prod_left.aestronglyMeasurable.mono_ac (by rw [hmap]))).symm
    rw [hmap_int, hmap]
  have hswap_eq (ε : Fin m → Bool) :
      ∫ q, H ε₀ q ^ p ∂(ν.prod ν) = ∫ q, H ε q ^ p ∂(ν.prod ν) := by
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ≥0∞ ℝ≥0∞ (Fin m)
    let sw : (Fin m → ℝ≥0∞ × ℝ≥0∞) ≃ᵐ (Fin m → ℝ≥0∞ × ℝ≥0∞) :=
      MeasurableEquiv.piCongrRight fun i ↦
        if ε i then MeasurableEquiv.refl _ else MeasurableEquiv.prodComm
    have he_mp : MeasurePreserving e (Measure.pi fun i ↦ (μ i).prod (μ i)) (ν.prod ν) :=
      measurePreserving_arrowProdEquivProdArrow ℝ≥0∞ ℝ≥0∞ (Fin m) μ μ
    have hsw_mp : MeasurePreserving sw (Measure.pi fun i ↦ (μ i).prod (μ i))
        (Measure.pi fun i ↦ (μ i).prod (μ i)) := by
      refine ⟨sw.measurable, ?_⟩
      symm; refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply sw.measurable (MeasurableSet.univ_pi hs)]
      have hpre : sw ⁻¹' Set.univ.pi s = Set.univ.pi (fun i ↦
          if ε i then s i else Prod.swap ⁻¹' s i) := by
        ext f; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
        refine forall_congr' fun i ↦ ?_; dsimp only [sw]
        cases h : ε i <;> simp [MeasurableEquiv.piCongrRight, MeasurableEquiv.prodComm, h]
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases ε i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (Measure.measurePreserving_swap (μ := μ i) (ν := μ i)).measure_preimage
          (hs i).nullMeasurableSet
      · simp
    let swapEquiv :
        ((Fin m → ℝ≥0∞) × (Fin m → ℝ≥0∞)) ≃ᵐ ((Fin m → ℝ≥0∞) × (Fin m → ℝ≥0∞)) :=
      (e.symm.trans sw).trans e
    have hmp : MeasurePreserving swapEquiv (ν.prod ν) (ν.prod ν) :=
      he_mp.comp (hsw_mp.comp he_mp.symm)
    rw [← hmp.integral_comp' (g := fun q ↦ H ε₀ q ^ p)]
    congr 1; ext q; congr 1
    refine iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsw_i (i : Fin m) :
        sw (e.symm q) i = if ε i then (q.1 i, q.2 i) else (q.2 i, q.1 i) := by
      change (if ε i then MeasurableEquiv.refl _ else MeasurableEquiv.prodComm) (q.1 i, q.2 i) = _
      cases ε i <;> rfl
    have hq1 : (swapEquiv q).1 i = if ε i then q.1 i else q.2 i := by
      change (sw (e.symm q) i).1 = _; rw [hsw_i i]; cases ε i <;> rfl
    have hq2 : (swapEquiv q).2 i = if ε i then q.2 i else q.1 i := by
      change (sw (e.symm q) i).2 = _; rw [hsw_i i]; cases ε i <;> rfl
    rw [hq1, hq2]; dsimp only [ε₀, sgn]; cases ε i <;> simp; ring
  have hH_le_K (ε : Fin m → Bool) :
      ∫ q, H ε q ^ p ∂(ν.prod ν) ≤ (2 : ℝ) ^ p * ∫ x, K ε x ^ p ∂ν := by
    have hpow2 : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1) * 2 := by
      cases p with | zero => omega | succ k => simp [pow_succ]
    have hpt (q : (Fin m → ℝ≥0∞) × (Fin m → ℝ≥0∞)) :
        H ε q ^ p ≤ (2 : ℝ) ^ (p - 1) * (K ε q.1 ^ p + K ε q.2 ^ p) := by
      have htri : H ε q ≤ K ε q.1 + K ε q.2 := ciSup_le fun t ↦ by
        by_cases ht : t ∈ Set.Icc l r
        · rw [ciSup_pos ht]
          have hsub : ∑ i : Fin m, sgn (ε i) * v i *
                ((if winPred rev l r t (q.1 i) then (1 : ℝ) else 0) -
                  (if winPred rev l r t (q.2 i) then (1 : ℝ) else 0)) =
              (∑ i : Fin m,
                sgn (ε i) * v i * (if winPred rev l r t (q.1 i) then (1 : ℝ) else 0)) -
              (∑ i : Fin m,
                sgn (ε i) * v i * (if winPred rev l r t (q.2 i) then (1 : ℝ) else 0)) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsub]
          have hle (x : Fin m → ℝ≥0∞) : |∑ i : Fin m, sgn (ε i) * v i *
              (if winPred rev l r t (x i) then (1 : ℝ) else 0)| ≤ K ε x := by
            refine le_ciSup_of_le ⟨C, ?_⟩ t (by rw [ciSup_pos ht])
            rintro z ⟨s, rfl⟩; dsimp only
            by_cases hs : s ∈ Set.Icc l r
            · rw [ciSup_pos hs]; exact hK_pt ε x s
            · rw [ciSup_neg hs, Real.sSup_empty]; exact hC_nn
          linarith [abs_sub (∑ i : Fin m, sgn (ε i) * v i *
              (if winPred rev l r t (q.1 i) then (1 : ℝ) else 0))
            (∑ i : Fin m, sgn (ε i) * v i *
              (if winPred rev l r t (q.2 i) then (1 : ℝ) else 0)), hle q.1, hle q.2]
        · rw [ciSup_neg ht, Real.sSup_empty]; linarith [(hK_nb ε q.1).1, (hK_nb ε q.2).1]
      have hconv := (convexOn_pow p).2 (hK_nb ε q.1).1 (hK_nb ε q.2).1
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      calc H ε q ^ p ≤ (K ε q.1 + K ε q.2) ^ p := pow_le_pow_left₀ (hH_nb ε q).1 htri p
        _ = (2 : ℝ) ^ p * (1 / 2 * K ε q.1 + 1 / 2 * K ε q.2) ^ p := by
            rw [← mul_pow]; congr 1; ring
        _ ≤ (2 : ℝ) ^ p * (1 / 2 * K ε q.1 ^ p + 1 / 2 * K ε q.2 ^ p) :=
            mul_le_mul_of_nonneg_left hconv (by positivity)
        _ = (2 : ℝ) ^ (p - 1) * (K ε q.1 ^ p + K ε q.2 ^ p) := by rw [hpow2]; ring
    have hfst :
        Integrable (fun q : (Fin m → ℝ≥0∞) × (Fin m → ℝ≥0∞) ↦ K ε q.1 ^ p) (ν.prod ν) :=
      (hK_int ε).comp_fst ν
    have hsnd :
        Integrable (fun q : (Fin m → ℝ≥0∞) × (Fin m → ℝ≥0∞) ↦ K ε q.2 ^ p) (ν.prod ν) :=
      (hK_int ε).comp_snd ν
    calc ∫ q, H ε q ^ p ∂(ν.prod ν)
        ≤ ∫ q, (2 : ℝ) ^ (p - 1) * (K ε q.1 ^ p + K ε q.2 ^ p) ∂(ν.prod ν) :=
          integral_mono (hH_int ε) ((hfst.add hsnd).const_mul _) hpt
      _ = (2 : ℝ) ^ (p - 1) *
            (∫ q, K ε q.1 ^ p ∂(ν.prod ν) + ∫ q, K ε q.2 ^ p ∂(ν.prod ν)) := by
          rw [integral_const_mul, integral_add hfst hsnd]
      _ = (2 : ℝ) ^ p * ∫ x, K ε x ^ p ∂ν := by
          have hf1 : ∫ q, K ε q.1 ^ p ∂(ν.prod ν) = ∫ x, K ε x ^ p ∂ν := by
            rw [integral_prod _ hfst]; simp [integral_const, probReal_univ]
          have hs1 : ∫ q, K ε q.2 ^ p ∂(ν.prod ν) = ∫ x, K ε x ^ p ∂ν := by
            rw [integral_prod _ hsnd]; simp [integral_const, probReal_univ]
          rw [hf1, hs1, hpow2]; ring
  have havg : ∫ q, H ε₀ q ^ p ∂(ν.prod ν) =
      ((2 : ℝ) ^ m)⁻¹ * ∑ ε : Fin m → Bool, ∫ q, H ε q ^ p ∂(ν.prod ν) := by
    have hsum : ∑ ε : Fin m → Bool, ∫ q, H ε q ^ p ∂(ν.prod ν) =
        (2 : ℝ) ^ m * ∫ q, H ε₀ q ^ p ∂(ν.prod ν) := by
      simp_rw [← hswap_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hsum, inv_mul_cancel_left₀ (by positivity)]
  calc ∫ ω, F ω ^ p ∂P ≤ ∫ q, H ε₀ q ^ p ∂(ν.prod ν) := hstep1
    _ = ((2 : ℝ) ^ m)⁻¹ * ∑ ε : Fin m → Bool, ∫ q, H ε q ^ p ∂(ν.prod ν) := havg
    _ ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ ε : Fin m → Bool, ((2 : ℝ) ^ p * ∫ x, K ε x ^ p ∂ν) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hH_le_K ε) (by positivity)
    _ = (2 : ℝ) ^ p * ((2 : ℝ) ^ m)⁻¹ *
          ∑ ε : Fin m → Bool, ∫ x, K ε x ^ p ∂ν := by
        rw [← Finset.mul_sum]; ring
    _ = (2 : ℝ) ^ p * ((2 : ℝ) ^ m)⁻¹ *
          ∫ x, (∑ ε : Fin m → Bool, K ε x ^ p) ∂ν := by
        rw [integral_finsetSum _ fun ε _ ↦ hK_int ε]

private lemma integrable_rademacher_iSup_pow {m : ℕ} (rev : Bool) (v : Fin m → ℝ)
    (l r : ℝ≥0∞) (p : ℕ) (ν : Measure (Fin m → ℝ≥0∞)) [IsProbabilityMeasure ν] :
    Integrable (fun x : Fin m → ℝ≥0∞ ↦ ∑ ε : Fin m → Bool,
      (⨆ t ∈ Set.Icc l r, |∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * v i *
        (if winPred rev l r t (x i) then (1 : ℝ) else 0)|) ^ p) ν := by
  refine integrable_finsetSum _ fun ε _ ↦ Integrable.of_bound
    ((measurable_iSup_Icc_winPred rev (fun i ↦ (if ε i then (1 : ℝ) else -1) * v i)
      l r).pow_const p).aestronglyMeasurable ((∑ i : Fin m, |v i|) ^ p) (.of_forall fun x ↦ ?_)
  have hnb := iSup_Icc_abs_nonneg_and_le (l := l) (r := r) (C := ∑ i : Fin m, |v i|)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (f := fun t ↦ ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * v i *
      (if winPred rev l r t (x i) then (1 : ℝ) else 0)) fun t _ ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_mul]; cases ε i <;> split_ifs <;> simp
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnb.1 p)]
  exact pow_le_pow_left₀ hnb.1 hnb.2 p

private lemma integral_sq_iSup_winPred_le {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Fin m → Ω → ℝ≥0∞}
    (hV : ∀ i, Measurable (V i)) (hind : iIndepFun V P) (rev : Bool) (v : Fin m → ℝ)
    (l r : ℝ≥0∞) {F : Ω → ℝ} (hF_nn : ∀ ω, 0 ≤ F ω)
    (hF_le : ∀ ω, F ω ≤ ⨆ t ∈ Set.Icc l r,
      |∑ i : Fin m, v i * ((if winPred rev l r t (V i ω) then (1 : ℝ) else 0) -
        P.real {ω' | winPred rev l r t (V i ω')})|) :
    ∫ ω, F ω ^ 2 ∂P ≤
      16 * ∑ i : Fin m, v i ^ 2 * P.real {ω | l < V i ω ∧ V i ω ≤ r} := by
  let μ : Fin m → Measure ℝ≥0∞ := fun i ↦ P.map (V i)
  have : ∀ i, IsProbabilityMeasure (μ i) := isProbabilityMeasure_map_coord hV
  let ν : Measure (Fin m → ℝ≥0∞) := Measure.pi μ
  have : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _
  have hpt (x : Fin m → ℝ≥0∞) :
      (∑ ε : Fin m → Bool,
        (⨆ t ∈ Set.Icc l r,
          |∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * v i *
            (if winPred rev l r t (x i) then (1 : ℝ) else 0)|) ^ 2) ≤
      4 * (2 : ℝ) ^ m *
        ∑ i : Fin m, v i ^ 2 * (if l < x i ∧ x i ≤ r then (1 : ℝ) else 0) := by
    obtain ⟨σ, hσ⟩ := rademacher_iSup_nested_pow rev x v l r 2
    refine hσ.trans ((rademacher_doob_l2_fin _).trans_eq ?_)
    congr 1
    rw [← Equiv.sum_comp σ (fun i ↦ v i ^ 2 * if l < x i ∧ x i ≤ r then (1 : ℝ) else 0)]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  have hind_int (i : Fin m) : Integrable (fun x : Fin m → ℝ≥0∞ ↦
      v i ^ 2 * (if l < x i ∧ x i ≤ r then (1 : ℝ) else 0)) ν :=
    Integrable.of_bound ((measurable_const.mul (measurable_const.ite
      ((measurableSet_Ioc (a := l) (b := r)).preimage (measurable_pi_apply i))
      measurable_const)).aestronglyMeasurable) (v i ^ 2)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; split_ifs <;> simp [abs_of_nonneg (sq_nonneg (v i)), sq_nonneg])
  have hmean (i : Fin m) :
      ∫ x, v i ^ 2 * (if l < x i ∧ x i ≤ r then (1 : ℝ) else 0) ∂ν =
        v i ^ 2 * P.real {ω | l < V i ω ∧ V i ω ≤ r} := by
    rw [integral_const_mul]; congr 1
    let g : ℝ≥0∞ → ℝ := (Set.Ioc l r).indicator (1 : ℝ≥0∞ → ℝ)
    have h1 : (fun x : Fin m → ℝ≥0∞ ↦ if l < x i ∧ x i ≤ r then (1 : ℝ) else 0) =
        fun x ↦ g (x i) := by ext x; simp [g, Set.indicator, Set.mem_Ioc]
    have hmp := (measurePreserving_eval μ i).map_eq
    rw [h1, ← integral_map (measurable_pi_apply i).aemeasurable
      (by rw [hmp]; exact (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable),
      hmp, integral_indicator_one measurableSet_Ioc]
    simp only [μ, Measure.real, Measure.map_apply (hV i) measurableSet_Ioc]; rfl
  have h2m_ne : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  calc ∫ ω, F ω ^ 2 ∂P
      ≤ (2 : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ * ∫ x, (∑ ε : Fin m → Bool,
          (⨆ t ∈ Set.Icc l r, |∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * v i *
            (if winPred rev l r t (x i) then (1 : ℝ) else 0)|) ^ 2) ∂ν :=
        nested_symm_master hV hind rev v l r one_le_two hF_nn hF_le
    _ ≤ (2 : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ * ∫ x, (4 * (2 : ℝ) ^ m *
          ∑ i : Fin m, v i ^ 2 * (if l < x i ∧ x i ≤ r then (1 : ℝ) else 0)) ∂ν :=
        mul_le_mul_of_nonneg_left (integral_mono (integrable_rademacher_iSup_pow rev v l r 2 ν)
          ((integrable_finsetSum _ fun i _ ↦ hind_int i).const_mul _) hpt) (by positivity)
    _ = 16 * ∑ i : Fin m, v i ^ 2 * P.real {ω | l < V i ω ∧ V i ω ≤ r} := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hind_int i]
        simp_rw [hmean]
        have hc : (2 : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ * (4 * (2 : ℝ) ^ m) = 16 := by
          field_simp [h2m_ne]; ring
        rw [← mul_assoc, hc]

private lemma abs_nested_centered_le {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (v : Fin m → ℝ) (q : Fin m → Ω → Prop)
    [∀ i ω, Decidable (q i ω)] (ω : Ω) :
    |∑ i : Fin m, v i * ((if q i ω then (1 : ℝ) else 0) - P.real {ω' | q i ω'})| ≤
      ∑ i : Fin m, 2 * |v i| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul]
    have hp1 : P.real {ω' | q i ω'} ≤ 1 := by simp
    have hp0 : 0 ≤ P.real {ω' | q i ω'} := measureReal_nonneg
    have : |(if q i ω then (1 : ℝ) else 0) - P.real {ω' | q i ω'}| ≤ 2 := by
      rw [abs_le]; split_ifs <;> constructor <;> linarith
    nlinarith [abs_nonneg (v i)])

/-- **Weighted nested-indicator increment $L^2$ maximal inequality**: for independent crossing
times `V : Fin m → Ω → ℝ≥0∞` and deterministic weights `v : Fin m → ℝ`,
`∫ ω, (⨆ t ∈ Icc l r, |nestedIndicatorIncSum P V v l t ω|) ^ 2 ∂P ≤
  16 * ∑ i, v i ^ 2 * P.real {ω | l < V i ω ∧ V i ω ≤ r}`. -/
theorem integral_sq_iSup_nestedIndicatorInc_le {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Fin m → Ω → ℝ≥0∞}
    (hV : ∀ i, Measurable (V i)) (hind : iIndepFun V P) (v : Fin m → ℝ) (l r : ℝ≥0∞) :
    ∫ ω, (⨆ t ∈ Set.Icc l r, |nestedIndicatorIncSum P V v l t ω|) ^ 2 ∂P ≤
      16 * ∑ i : Fin m, v i ^ 2 * P.real {ω | l < V i ω ∧ V i ω ≤ r} :=
  integral_sq_iSup_winPred_le hV hind false v l r
    (fun ω ↦ (iSup_Icc_abs_nonneg_and_le (C := ∑ i : Fin m, 2 * |v i|)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
      fun t _ ↦ abs_nested_centered_le v (fun i ω' ↦ l < V i ω' ∧ V i ω' ≤ t) ω).1)
    (fun ω ↦ le_of_eq (iSup_congr fun t ↦ iSup_congr fun _ ↦ by
      simp [nestedIndicatorIncSum_def, winPred]))

/-- **Weighted nested-indicator $L^2$ maximal inequality**: for independent crossing times
`V : Fin m → Ω → ℝ≥0∞` and deterministic weights `v : Fin m → ℝ`,
`∫ ω, (⨆ t ∈ Icc 0 r, |nestedIndicatorSum P V v t ω|) ^ 2 ∂P ≤
  16 * ∑ i, v i ^ 2 * P.real {ω | V i ω ≤ r}`. -/
theorem integral_sq_iSup_nestedIndicator_le {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Fin m → Ω → ℝ≥0∞}
    (hV : ∀ i, Measurable (V i)) (hind : iIndepFun V P) (v : Fin m → ℝ) (r : ℝ≥0∞) :
    ∫ ω, (⨆ t ∈ Set.Icc (0 : ℝ≥0∞) r, |nestedIndicatorSum P V v t ω|) ^ 2 ∂P ≤
      16 * ∑ i : Fin m, v i ^ 2 * P.real {ω | V i ω ≤ r} := by
  let f : ℝ≥0∞ → ℝ≥0∞ := fun u ↦ 2 - (1 + u)⁻¹
  have hf_meas : Measurable f :=
    measurable_const.sub (measurable_inv.comp (measurable_id.const_add (1 : ℝ≥0∞)))
  have hf_pos (u : ℝ≥0∞) : 0 < f u :=
    tsub_pos_of_lt (lt_of_le_of_lt (ENNReal.inv_le_one.mpr le_self_add) (by norm_num))
  have hf_strict : StrictMono f := fun a b hab ↦ by
    have hinv : (1 + b)⁻¹ < (1 + a)⁻¹ :=
      ENNReal.inv_lt_inv.mpr (ENNReal.add_lt_add_left (by simp) hab)
    have hle : (1 + a)⁻¹ ≤ 2 := (ENNReal.inv_le_one.mpr le_self_add).trans (by norm_num)
    have hinv_toReal : ((1 + b)⁻¹).toReal < ((1 + a)⁻¹).toReal :=
      ENNReal.toReal_strict_mono (ne_top_of_le_ne_top (by norm_num) hle) hinv
    have hfa_ne : f a ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) tsub_le_self
    have hfb_ne : f b ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) tsub_le_self
    rw [← ENNReal.toReal_lt_toReal hfa_ne hfb_ne]
    dsimp only [f]
    rw [ENNReal.toReal_sub_of_le hle (by norm_num),
      ENNReal.toReal_sub_of_le (hinv.le.trans hle) (by norm_num)]
    linarith
  have hf_iff (u t : ℝ≥0∞) : (0 < f u ∧ f u ≤ f t) ↔ u ≤ t :=
    ⟨fun h ↦ hf_strict.le_iff_le.mp h.2, fun h ↦ ⟨hf_pos u, hf_strict.monotone h⟩⟩
  have hind' : iIndepFun (fun i ω ↦ f (V i ω)) P := hind.comp (fun _ ↦ f) (fun _ ↦ hf_meas)
  have hbound := integral_sq_iSup_winPred_le (fun i ↦ hf_meas.comp (hV i)) hind' false v 0 (f r)
    (F := fun ω ↦ ⨆ t ∈ Set.Icc (0 : ℝ≥0∞) r, |nestedIndicatorSum P V v t ω|)
    (fun ω ↦ (iSup_Icc_abs_nonneg_and_le (C := ∑ i : Fin m, 2 * |v i|)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
      fun t _ ↦ abs_nested_centered_le v (fun i ω' ↦ V i ω' ≤ t) ω).1)
    (fun ω ↦ ciSup_le fun t ↦ by
      have hbdd :
          BddAbove (Set.range fun s : ℝ≥0∞ ↦ ⨆ (_ : s ∈ Set.Icc (0 : ℝ≥0∞) (f r)),
          |∑ i : Fin m, v i * ((if winPred false 0 (f r) s (f (V i ω)) then (1 : ℝ) else 0) -
            P.real {ω' | winPred false 0 (f r) s (f (V i ω'))})|) := by
        refine ⟨∑ i : Fin m, 2 * |v i|, ?_⟩; rintro z ⟨s, rfl⟩; dsimp only
        by_cases hs : s ∈ Set.Icc (0 : ℝ≥0∞) (f r)
        · rw [ciSup_pos hs]
          exact abs_nested_centered_le v (fun i ω' ↦ winPred false 0 (f r) s (f (V i ω'))) ω
        · rw [ciSup_neg hs, Real.sSup_empty]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
      by_cases ht : t ∈ Set.Icc (0 : ℝ≥0∞) r
      · rw [ciSup_pos ht]; refine le_ciSup_of_le hbdd (f t) ?_
        rw [ciSup_pos ⟨zero_le, hf_strict.monotone ht.2⟩]
        exact le_of_eq (by
          simp only [nestedIndicatorSum_def, winPred, Bool.false_eq_true, ↓reduceIte,
            Function.comp_apply, hf_iff])
      · rw [ciSup_neg ht, Real.sSup_empty]
        exact le_ciSup_of_le hbdd 0 (by rw [ciSup_pos ⟨le_rfl, zero_le⟩]; exact abs_nonneg _))
  simpa only [Function.comp_apply, hf_iff] using hbound

/-- **Reversed-time weighted nested-indicator $L^2$ maximal inequality**: for independent
crossing times `V : Fin m → Ω → ℝ≥0∞`, weights `v : Fin m → ℝ`, and `a ≤ b`,
`∫ ω, (⨆ t ∈ Icc a b, |nestedIndicatorSum P V v b ω - nestedIndicatorSum P V v t ω|) ^ 2 ∂P
  ≤ 16 * ∑ i, v i ^ 2 * P.real {ω | a < V i ω ∧ V i ω ≤ b}`. -/
theorem integral_sq_iSup_nestedIndicatorRev_le {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Fin m → Ω → ℝ≥0∞}
    (hV : ∀ i, Measurable (V i)) (hind : iIndepFun V P) (v : Fin m → ℝ) (a b : ℝ≥0∞) :
    ∫ ω, (⨆ t ∈ Set.Icc a b,
        |nestedIndicatorSum P V v b ω - nestedIndicatorSum P V v t ω|) ^ 2 ∂P ≤
      16 * ∑ i : Fin m, v i ^ 2 * P.real {ω | a < V i ω ∧ V i ω ≤ b} :=
  integral_sq_iSup_winPred_le hV hind true v a b
    (fun ω ↦ (iSup_Icc_abs_nonneg_and_le (C := ∑ i : Fin m, 2 * |v i|)
      (Finset.sum_nonneg fun _ _ ↦ by positivity) fun t ht ↦ by
        rw [nestedIndicatorSum_sub_eq_incSum hV v ht.2, nestedIndicatorIncSum_def]
        exact abs_nested_centered_le v (fun i ω' ↦ t < V i ω' ∧ V i ω' ≤ b) ω).1)
    (fun ω ↦ le_of_eq (iSup_congr fun t ↦ iSup_congr fun ht ↦ by
      rw [nestedIndicatorSum_sub_eq_incSum hV v ht.2, nestedIndicatorIncSum_def]; simp [winPred]))

/-- **Weighted nested-indicator $L^4$ maximal inequality**: for independent crossing times
`V : Fin m → Ω → ℝ≥0∞`, deterministic weights `w : Fin m → ℝ`,
`p_i = P.real {l < V i ≤ r}`, and `V_sum = ∑ i, w i ^ 2 * p_i`,
`∫ ω, (⨆ t ∈ Icc l r, |nestedIndicatorIncSum P V w l t ω|) ^ 4 ∂P ≤
  160 * (V_sum ^ 2 + ∑ i, w i ^ 4 * p_i)`. -/
theorem integral_pow_four_iSup_nestedIndicatorInc_le {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Fin m → Ω → ℝ≥0∞}
    (hV : ∀ i, Measurable (V i)) (hind : iIndepFun V P) (w : Fin m → ℝ) (l r : ℝ≥0∞) :
    ∫ ω, (⨆ t ∈ Set.Icc l r, |nestedIndicatorIncSum P V w l t ω|) ^ 4 ∂P ≤
      160 * ((∑ i : Fin m, w i ^ 2 * P.real {ω | l < V i ω ∧ V i ω ≤ r}) ^ 2 +
        ∑ i : Fin m, w i ^ 4 * P.real {ω | l < V i ω ∧ V i ω ≤ r}) := by
  let μ : Fin m → Measure ℝ≥0∞ := fun i ↦ P.map (V i)
  have : ∀ i, IsProbabilityMeasure (μ i) := isProbabilityMeasure_map_coord hV
  let ν : Measure (Fin m → ℝ≥0∞) := Measure.pi μ
  have : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _
  let S : (Fin m → ℝ≥0∞) → ℝ := fun x ↦
    ∑ i : Fin m, w i ^ 2 * (if l < x i ∧ x i ≤ r then (1 : ℝ) else 0)
  have hpt (x : Fin m → ℝ≥0∞) :
      (∑ ε : Fin m → Bool,
        (⨆ t ∈ Set.Icc l r,
          |∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * w i *
            (if winPred false l r t (x i) then (1 : ℝ) else 0)|) ^ 4) ≤
      3 * (4 / 3 : ℝ) ^ 4 * (2 : ℝ) ^ m * S x ^ 2 := by
    obtain ⟨σ, hσ⟩ := rademacher_iSup_nested_pow false x w l r 4
    refine hσ.trans ((rademacher_doob_l4_fin _).trans_eq ?_)
    congr 2; dsimp only [S]
    rw [← Equiv.sum_comp σ (fun i ↦ w i ^ 2 * if l < x i ∧ x i ≤ r then (1 : ℝ) else 0)]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  let I : Fin m → ℝ≥0∞ → ℝ := fun i u ↦ if l < u ∧ u ≤ r then 1 else 0
  have hI_meas (i : Fin m) : Measurable (I i) :=
    measurable_const.ite (measurableSet_Ioc (a := l) (b := r)) measurable_const
  have hI_mean (i : Fin m) :
      ∫ x, I i (x i) ∂ν = P.real {ω | l < V i ω ∧ V i ω ≤ r} := by
    let g : ℝ≥0∞ → ℝ := (Set.Ioc l r).indicator (1 : ℝ≥0∞ → ℝ)
    have h1 : (fun x : Fin m → ℝ≥0∞ ↦ I i (x i)) = fun x ↦ g (x i) := by
      ext x; simp [I, g, Set.indicator, Set.mem_Ioc]
    have hmp := (measurePreserving_eval μ i).map_eq
    rw [h1, ← integral_map (measurable_pi_apply i).aemeasurable
      (by rw [hmp]; exact (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable),
      hmp, integral_indicator_one measurableSet_Ioc]
    simp only [μ, Measure.real, Measure.map_apply (hV i) measurableSet_Ioc]; rfl
  have hpair_int (i j : Fin m) : Integrable (fun x : Fin m → ℝ≥0∞ ↦
      (w i ^ 2 * I i (x i)) * (w j ^ 2 * I j (x j))) ν :=
    Integrable.of_bound ((((measurable_const.mul ((hI_meas i).comp (measurable_pi_apply i))).mul
      (measurable_const.mul ((hI_meas j).comp (measurable_pi_apply j)))).aestronglyMeasurable))
      (w i ^ 2 * w j ^ 2) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [I]; split_ifs <;> positivity)]
        dsimp only [I]; split_ifs <;> nlinarith [sq_nonneg (w i), sq_nonneg (w j)])
  have hS2_eq : (fun x ↦ S x ^ 2) = fun x ↦ ∑ i : Fin m, ∑ j : Fin m,
      (w i ^ 2 * I i (x i)) * (w j ^ 2 * I j (x j)) := by
    ext x; dsimp only [S, I]; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hS2_int : Integrable (fun x ↦ S x ^ 2) ν := by
    rw [hS2_eq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hpair_int i j
  have hS2_eval : ∫ x, S x ^ 2 ∂ν ≤
      (∑ i : Fin m, w i ^ 2 * P.real {ω | l < V i ω ∧ V i ω ≤ r}) ^ 2 +
        ∑ i : Fin m, w i ^ 4 * P.real {ω | l < V i ω ∧ V i ω ≤ r} := by
    rw [hS2_eq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hpair_int i j]
    simp_rw [integral_finsetSum _ fun j _ ↦ hpair_int _ j]
    have hterm (i j : Fin m) :
        ∫ x, (w i ^ 2 * I i (x i)) * (w j ^ 2 * I j (x j)) ∂ν ≤
          (w i ^ 2 * P.real {ω | l < V i ω ∧ V i ω ≤ r}) *
            (w j ^ 2 * P.real {ω | l < V j ω ∧ V j ω ≤ r}) +
          if i = j then w i ^ 4 * P.real {ω | l < V i ω ∧ V i ω ≤ r} else 0 := by
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        have hsq :
            (fun x : Fin m → ℝ≥0∞ ↦ (w i ^ 2 * I i (x i)) * (w i ^ 2 * I i (x i))) =
              fun x ↦ w i ^ 4 * I i (x i) := by ext x; dsimp only [I]; split_ifs <;> ring
        rw [hsq, integral_const_mul, hI_mean i]
        nlinarith [sq_nonneg (w i ^ 2 * P.real {ω | l < V i ω ∧ V i ω ≤ r})]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hij), add_zero]
        have hind_pi : IndepFun (fun x : Fin m → ℝ≥0∞ ↦ w i ^ 2 * I i (x i))
            (fun x : Fin m → ℝ≥0∞ ↦ w j ^ 2 * I j (x j)) ν :=
          ((iIndepFun_pi fun k ↦ aemeasurable_id).indepFun hij).comp
            (measurable_const.mul (hI_meas i)) (measurable_const.mul (hI_meas j))
        rw [hind_pi.integral_fun_mul_eq_mul_integral
            ((measurable_const.mul ((hI_meas i).comp
              (measurable_pi_apply i))).aestronglyMeasurable)
            ((measurable_const.mul ((hI_meas j).comp
              (measurable_pi_apply j))).aestronglyMeasurable),
          integral_const_mul, integral_const_mul, hI_mean i, hI_mean j]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j).trans_eq ?_
    simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      sq, Finset.sum_mul, Finset.mul_sum]
  have h2m_ne : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  have hconst_le :
      (2 : ℝ) ^ 4 * ((2 : ℝ) ^ m)⁻¹ * (3 * (4 / 3 : ℝ) ^ 4 * (2 : ℝ) ^ m) ≤ 160 := by
    have h4096 :
        (2 : ℝ) ^ 4 * ((2 : ℝ) ^ m)⁻¹ * (3 * (4 / 3 : ℝ) ^ 4 * (2 : ℝ) ^ m) = 4096 / 27 := by
      field_simp [h2m_ne]; norm_num
    rw [h4096]; norm_num
  calc ∫ ω, (⨆ t ∈ Set.Icc l r, |nestedIndicatorIncSum P V w l t ω|) ^ 4 ∂P
      ≤ (2 : ℝ) ^ 4 * ((2 : ℝ) ^ m)⁻¹ * ∫ x, (∑ ε : Fin m → Bool,
          (⨆ t ∈ Set.Icc l r, |∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * w i *
            (if winPred false l r t (x i) then (1 : ℝ) else 0)|) ^ 4) ∂ν :=
        nested_symm_master hV hind false w l r (by norm_num : 1 ≤ 4)
          (fun ω ↦ (iSup_Icc_abs_nonneg_and_le (C := ∑ i : Fin m, 2 * |w i|)
            (Finset.sum_nonneg fun _ _ ↦ by positivity)
            fun t _ ↦
              abs_nested_centered_le w (fun i ω' ↦ l < V i ω' ∧ V i ω' ≤ t) ω).1)
          (fun ω ↦ le_of_eq (iSup_congr fun t ↦ iSup_congr fun _ ↦ by
            simp [nestedIndicatorIncSum_def, winPred]))
    _ ≤ (2 : ℝ) ^ 4 * ((2 : ℝ) ^ m)⁻¹ *
          ∫ x, (3 * (4 / 3 : ℝ) ^ 4 * (2 : ℝ) ^ m * S x ^ 2) ∂ν :=
        mul_le_mul_of_nonneg_left (integral_mono (integrable_rademacher_iSup_pow false w l r 4 ν)
          (hS2_int.const_mul _) hpt) (by positivity)
    _ = ((2 : ℝ) ^ 4 * ((2 : ℝ) ^ m)⁻¹ * (3 * (4 / 3 : ℝ) ^ 4 * (2 : ℝ) ^ m)) *
          ∫ x, S x ^ 2 ∂ν := by rw [integral_const_mul]; ring
    _ ≤ 160 * ∫ x, S x ^ 2 ∂ν :=
        mul_le_mul_of_nonneg_right hconst_le (integral_nonneg fun x ↦ sq_nonneg _)
    _ ≤ 160 * ((∑ i : Fin m, w i ^ 2 * P.real {ω | l < V i ω ∧ V i ω ≤ r}) ^ 2 +
          ∑ i : Fin m, w i ^ 4 * P.real {ω | l < V i ω ∧ V i ω ≤ r}) :=
        mul_le_mul_of_nonneg_left hS2_eval (by norm_num)

end NestedIndicatorsMaximal

/-! ### 2. Nontrivial Witness -/

section Witness

/-- Active `[Nontrivial]` witness for the weighted nested-indicator $L^2$ and $L^4$ maximal
inequalities on the uniform discrete product probability space `Fin 2 → Bool`. -/
theorem exists_nontrivial_nestedIndicators_witness :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (V : Fin 2 → (Fin 2 → Bool) → ℝ≥0∞) (v : Fin 2 → ℝ),
      (∀ i, Measurable (V i)) ∧ iIndepFun V P ∧
      (∫ ω, (⨆ t ∈ Set.Icc (0 : ℝ≥0∞) 2, |nestedIndicatorSum P V v t ω|) ^ 2 ∂P ≤
        16 * ∑ i : Fin 2, v i ^ 2 * P.real {ω | V i ω ≤ 2}) ∧
      (∫ ω, (⨆ t ∈ Set.Icc (0 : ℝ≥0∞) 2,
          |nestedIndicatorIncSum P V v 0 t ω|) ^ 4 ∂P ≤
        160 * ((∑ i : Fin 2, v i ^ 2 * P.real {ω | 0 < V i ω ∧ V i ω ≤ 2}) ^ 2 +
          ∑ i : Fin 2, v i ^ 4 * P.real {ω | 0 < V i ω ∧ V i ω ≤ 2})) := by
  let μ0 : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have : IsProbabilityMeasure μ0 := ⟨by
    simp only [μ0, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  let P : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ μ0)
  let V : Fin 2 → (Fin 2 → Bool) → ℝ≥0∞ := fun i ω ↦ if ω i then 1 else 2
  let v : Fin 2 → ℝ := fun _ ↦ 1
  have hV : ∀ i, Measurable (V i) := fun _ ↦ Measurable.of_discrete
  have hind : iIndepFun V P := by
    classical
    exact (iIndepFun_pi (μ := fun _ : Fin 2 ↦ μ0) (fun _ ↦ aemeasurable_id)).comp
      (fun (_ : Fin 2) (b : Bool) ↦ if b then (1 : ℝ≥0∞) else 2) (fun _ ↦ Measurable.of_discrete)
  exact ⟨P, inferInstance, V, v, hV, hind,
    integral_sq_iSup_nestedIndicator_le hV hind v 2,
    integral_pow_four_iSup_nestedIndicatorInc_le hV hind v 0 2⟩

end Witness

end ProbabilityTheory
