/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Lattice.MetricLattice.Valuation
public import Mathlib.Algebra.Order.Module.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Birkhoff's Decomposition Theorem for Valuations of Bounded Variation

This module develops bounded-variation valuations on bounded lattices and proves Birkhoff's
lattice-ordered vector space theorem (Jordan/Riesz decomposition for valuations):

1. **Chain variation and bounded variation (`PaperLib.Order.chainVariation`,
   `PaperLib.Order.chainPosVariation`, `PaperLib.Order.IsBoundedChain`,
   `PaperLib.Order.HasBoundedVariation`)**: total and positive variations along finite monotone
   chains, with closure under monotonicity, addition, negation, subtraction, and scalar
   multiplication, plus boundedness of positive variations on arbitrary intervals.
2. **Positive part of a valuation (`PaperLib.Order.intervalPosVariation`,
   `PaperLib.Order.valuationPosPart`)**: interval additivity
   (`intervalPosVariation u a b = intervalPosVariation u a x + ...`), lattice-transpose invariance
   (`intervalPosVariation u (a ⊓ b) a = ...`), monotonicity and least-upper-bound properties
   (`monotone_valuationPosPart`, `sub_monotone_valuationPosPart`,
   `valuationPosPart_le_of_monotone`), and the valuation identity
   `PaperLib.Order.IsValuation.valuationPosPart`.
3. **The lattice-ordered vector space `PaperLib.Order.BoundedVariationValuation`**: normalized
   valuations of bounded variation (`v ⊥ = 0`) equipped with `FunLike`, `AddCommGroup`,
   `Module ℝ`, `PartialOrder` (`u ≤ v ↔ Monotone (v - u)`), `IsOrderedAddMonoid`,
   `IsOrderedModule ℝ`, and `Lattice` instances, together with the Jordan decomposition
   `u = u.posPart - (-u).posPart` with `u.posPart ⊓ (-u).posPart = 0`.
4. **Examples and counterexamples**: an explicit non-monotone valuation on `Bool × Bool` with
   computed positive part `v ⊔ 0`, an unbounded-variation normalized valuation on
   `Set.Icc (0 : ℝ) 1`, and a bounded-variation monotone function on `Bool × Bool` that is not a
   valuation.

## Main declarations

- `PaperLib.Order.chainVariation`, `PaperLib.Order.chainPosVariation`,
  `PaperLib.Order.IsBoundedChain`, `PaperLib.Order.HasBoundedVariation`.
- `PaperLib.Order.intervalPosVariation`, `PaperLib.Order.valuationPosPart`,
  `PaperLib.Order.valuationPosPart_bot`, `PaperLib.Order.valuationPosPart_nonneg`,
  `PaperLib.Order.monotone_valuationPosPart`, `PaperLib.Order.sub_monotone_valuationPosPart`,
  `PaperLib.Order.valuationPosPart_le_of_monotone`, `PaperLib.Order.IsValuation.valuationPosPart`,
  `PaperLib.Order.HasBoundedVariation.valuationPosPart`.
- `PaperLib.Order.BoundedVariationValuation`, `PaperLib.Order.BoundedVariationValuation.posPart`,
  `PaperLib.Order.BoundedVariationValuation.sup_zero_eq_posPart`,
  `PaperLib.Order.BoundedVariationValuation.jordan_decomposition`.

## References

- Garrett Birkhoff, *Lattice Theory*, AMS Colloquium Publications, vol. 25, American Mathematical
  Society, 1940, `doi:10.1090/coll/025`.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, ISBN `978-3-0348-0018-1`.
-/

public section

namespace PaperLib.Order

/-! ### Chain variations and bounded variation -/

section ChainVariation

variable {L : Type*}

/-- The total variation of `v : L → ℝ` along a finite sequence `c : Fin (n + 1) → L`. -/
@[expose]
def chainVariation (v : L → ℝ) {n : ℕ} (c : Fin (n + 1) → L) : ℝ :=
  ∑ j : Fin n, |v (c j.succ) - v (c j.castSucc)|

/-- Definitional unfolding of `PaperLib.Order.chainVariation`. -/
theorem chainVariation_def (v : L → ℝ) {n : ℕ} (c : Fin (n + 1) → L) :
    chainVariation v c = ∑ j : Fin n, |v (c j.succ) - v (c j.castSucc)| := by rfl

/-- The total variation along a trivial one-point chain vanishes. -/
@[simp]
theorem chainVariation_zero (v : L → ℝ) (c : Fin 1 → L) : chainVariation v c = 0 := by
  simp [chainVariation_def]

/-- Total chain variation is always nonnegative. -/
theorem chainVariation_nonneg (v : L → ℝ) {n : ℕ} (c : Fin (n + 1) → L) :
    0 ≤ chainVariation v c :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Subadditivity of `PaperLib.Order.chainVariation` under pointwise addition. -/
theorem chainVariation_add (v₁ v₂ : L → ℝ) {n : ℕ} (c : Fin (n + 1) → L) :
    chainVariation (v₁ + v₂) c ≤ chainVariation v₁ c + chainVariation v₂ c := by
  simp only [chainVariation_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h : (v₁ + v₂) (c j.succ) - (v₁ + v₂) (c j.castSucc) =
      (v₁ (c j.succ) - v₁ (c j.castSucc)) + (v₂ (c j.succ) - v₂ (c j.castSucc)) := by
    simp only [Pi.add_apply]; ring
  rw [h]
  exact abs_add_le _ _

/-- Pointwise negation preserves `PaperLib.Order.chainVariation`. -/
@[simp]
theorem chainVariation_neg (v : L → ℝ) {n : ℕ} (c : Fin (n + 1) → L) :
    chainVariation (-v) c = chainVariation v c := by
  simp only [chainVariation_def, Pi.neg_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show -v (c j.succ) - -v (c j.castSucc) = -(v (c j.succ) - v (c j.castSucc)) by ring,
    abs_neg]

/-- Pointwise scalar multiplication scales `PaperLib.Order.chainVariation` by `|a|`. -/
@[simp]
theorem chainVariation_smul (a : ℝ) (v : L → ℝ) {n : ℕ} (c : Fin (n + 1) → L) :
    chainVariation (a • v) c = |a| * chainVariation v c := by
  simp only [chainVariation_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sub, abs_mul]

/-- Subadditivity of `PaperLib.Order.chainVariation` under pointwise subtraction. -/
theorem chainVariation_sub (v₁ v₂ : L → ℝ) {n : ℕ} (c : Fin (n + 1) → L) :
    chainVariation (v₁ - v₂) c ≤ chainVariation v₁ c + chainVariation v₂ c := by
  rw [sub_eq_add_neg]
  simpa only [chainVariation_neg] using chainVariation_add v₁ (-v₂) c

/-- The positive variation of `u : L → ℝ` along a finite sequence `c : Fin (n + 1) → L`. -/
@[expose]
def chainPosVariation (u : L → ℝ) {n : ℕ} (c : Fin (n + 1) → L) : ℝ :=
  ∑ j : Fin n, max (u (c j.succ) - u (c j.castSucc)) 0

/-- Definitional unfolding of `PaperLib.Order.chainPosVariation`. -/
theorem chainPosVariation_def (u : L → ℝ) {n : ℕ} (c : Fin (n + 1) → L) :
    chainPosVariation u c = ∑ j : Fin n, max (u (c j.succ) - u (c j.castSucc)) 0 := by rfl

/-- The positive variation along a trivial one-point chain vanishes. -/
@[simp]
theorem chainPosVariation_zero (u : L → ℝ) (c : Fin 1 → L) : chainPosVariation u c = 0 := by
  simp [chainPosVariation_def]

/-- Positive chain variation is always nonnegative. -/
theorem chainPosVariation_nonneg (u : L → ℝ) {n : ℕ} (c : Fin (n + 1) → L) :
    0 ≤ chainPosVariation u c :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Positive chain variation is bounded above by total chain variation. -/
theorem chainPosVariation_le_chainVariation (u : L → ℝ) {n : ℕ} (c : Fin (n + 1) → L) :
    chainPosVariation u c ≤ chainVariation u c := by
  refine Finset.sum_le_sum fun j _ ↦ max_le (le_abs_self _) (abs_nonneg _)

/-- Positive variation of a two-element chain `![a, b]`. -/
@[simp]
theorem chainPosVariation_two (u : L → ℝ) (a b : L) :
    chainPosVariation u ![a, b] = max (u b - u a) 0 := by
  simp [chainPosVariation_def]

/-- Total variation of a two-element chain `![a, b]`. -/
@[simp]
theorem chainVariation_two (v : L → ℝ) (a b : L) :
    chainVariation v ![a, b] = |v b - v a| := by
  simp [chainVariation_def]

/-- Appending an element `d` to the end of a chain adds one positive-variation step. -/
theorem chainPosVariation_snoc (u : L → ℝ) {n : ℕ} (c : Fin (n + 1) → L) (d : L) :
    chainPosVariation u (Fin.snoc c d) =
      chainPosVariation u c + max (u d - u (c (Fin.last n))) 0 := by
  rw [chainPosVariation_def, Fin.sum_univ_castSucc, chainPosVariation_def]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (j.castSucc).succ = j.succ.castSucc := rfl
    have h2 : (j.castSucc).castSucc = j.castSucc.castSucc := rfl
    rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · have h1 : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [h1, Fin.snoc_last, Fin.snoc_castSucc]

/-- Prepending an element `d` to the start of a chain adds one positive-variation step. -/
theorem chainPosVariation_cons (u : L → ℝ) (d : L) {n : ℕ} (c : Fin (n + 1) → L) :
    chainPosVariation u (Fin.cons d c) =
      max (u (c 0) - u d) 0 + chainPosVariation u c := by
  simp [chainPosVariation_def, Fin.sum_univ_succ]

/-- Appending an element `d` to the end of a chain adds one total-variation step. -/
theorem chainVariation_snoc (v : L → ℝ) {n : ℕ} (c : Fin (n + 1) → L) (d : L) :
    chainVariation v (Fin.snoc c d) =
      chainVariation v c + |v d - v (c (Fin.last n))| := by
  rw [chainVariation_def, Fin.sum_univ_castSucc, chainVariation_def]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (j.castSucc).succ = j.succ.castSucc := rfl
    have h2 : (j.castSucc).castSucc = j.castSucc.castSucc := rfl
    rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · have h1 : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [h1, Fin.snoc_last, Fin.snoc_castSucc]

/-- Prepending an element `d` to the start of a chain adds one total-variation step. -/
theorem chainVariation_cons (v : L → ℝ) (d : L) {n : ℕ} (c : Fin (n + 1) → L) :
    chainVariation v (Fin.cons d c) =
      |v (c 0) - v d| + chainVariation v c := by
  simp [chainVariation_def, Fin.sum_univ_succ]

/-- Telescoping sum of increments along a finite sequence. -/
theorem sum_succ_sub_castSucc (f : L → ℝ) {n : ℕ} (c : Fin (n + 1) → L) :
    (∑ j : Fin n, (f (c j.succ) - f (c j.castSucc))) = f (c (Fin.last n)) - f (c 0) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hrec := ih (fun i ↦ c i.castSucc)
    have hsum : (∑ j : Fin k, (f (c j.castSucc.succ) - f (c j.castSucc.castSucc))) =
        f (c (Fin.last k).castSucc) - f (c 0) := by
      simpa only [Fin.castSucc_succ, Fin.castSucc_zero] using hrec
    rw [hsum]
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
    rw [hlast]
    ring

/-- For a monotone function along a monotone chain, `chainVariation` telescopes to the
endpoint difference. -/
theorem chainVariation_of_monotone [Preorder L] {v : L → ℝ} (hv : Monotone v)
    {n : ℕ} {c : Fin (n + 1) → L} (hc : Monotone c) :
    chainVariation v c = v (c (Fin.last n)) - v (c 0) := by
  rw [chainVariation_def, ← sum_succ_sub_castSucc v c]
  refine Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg ?_
  exact sub_nonneg.mpr (hv (hc (Fin.castSucc_le_succ j)))

end ChainVariation

section BoundedChain

variable {L : Type*} [Preorder L]

/-- `IsBoundedChain a b c` means `c : Fin (n + 1) → L` is a monotone chain starting at `a` and
ending at `b`. -/
@[expose]
def IsBoundedChain (a b : L) {n : ℕ} (c : Fin (n + 1) → L) : Prop :=
  c 0 = a ∧ c (Fin.last n) = b ∧ Monotone c

/-- Definitional unfolding of `PaperLib.Order.IsBoundedChain`. -/
theorem isBoundedChain_def (a b : L) {n : ℕ} (c : Fin (n + 1) → L) :
    IsBoundedChain a b c = (c 0 = a ∧ c (Fin.last n) = b ∧ Monotone c) := by rfl

/-- Characterization of `PaperLib.Order.IsBoundedChain`. -/
theorem isBoundedChain_iff {a b : L} {n : ℕ} {c : Fin (n + 1) → L} :
    IsBoundedChain a b c ↔ c 0 = a ∧ c (Fin.last n) = b ∧ Monotone c := by rfl

/-- Existence of a bounded chain from `a` to `b` implies `a ≤ b`. -/
theorem IsBoundedChain.le {a b : L} {n : ℕ} {c : Fin (n + 1) → L}
    (hc : IsBoundedChain a b c) : a ≤ b := by
  rw [← hc.1, ← hc.2.1]
  exact hc.2.2 (Fin.zero_le _)

/-- Constant one-point chain from `a` to `a`. -/
theorem isBoundedChain_refl (a : L) : IsBoundedChain a a (fun _ : Fin 1 ↦ a) :=
  ⟨rfl, rfl, fun _ _ _ ↦ le_rfl⟩

/-- Two-point bounded chain `![a, b]` whenever `a ≤ b`. -/
theorem isBoundedChain_two {a b : L} (hab : a ≤ b) : IsBoundedChain a b ![a, b] :=
  ⟨rfl, rfl, Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ hab⟩,
     Fin.forall_fin_two.mpr ⟨fun h ↦ absurd h (by decide), fun _ ↦ le_rfl⟩⟩⟩

/-- Extending a bounded chain at the upper endpoint by `Fin.snoc`. -/
theorem IsBoundedChain.snoc {a b d : L} {n : ℕ} {c : Fin (n + 1) → L}
    (hc : IsBoundedChain a b c) (hbd : b ≤ d) :
    IsBoundedChain a d (Fin.snoc c d) := by
  refine ⟨?_, by simp, fun i j hij ↦ ?_⟩
  · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hc.1]
  · induction i using Fin.lastCases with
    | last =>
      have hj : j = Fin.last (n + 1) := top_le_iff.mp hij
      subst hj
      exact le_rfl
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact (hc.2.2 (Fin.le_last i')).trans (hc.2.1 ▸ hbd)
      | cast j' =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hc.2.2 (Fin.castSucc_le_castSucc_iff.mp hij)

/-- Extending a bounded chain at the lower endpoint by `Fin.cons`. -/
theorem IsBoundedChain.cons {d a b : L} {n : ℕ} {c : Fin (n + 1) → L}
    (hda : d ≤ a) (hc : IsBoundedChain a b c) :
    IsBoundedChain d b (Fin.cons d c) := by
  refine ⟨by simp, ?_, fun i j hij ↦ ?_⟩
  · rw [← Fin.succ_last, Fin.cons_succ, hc.2.1]
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact le_rfl
      | succ j' =>
        rw [Fin.cons_zero, Fin.cons_succ]
        exact hda.trans (hc.1 ▸ hc.2.2 (Fin.zero_le j'))
    | succ i' =>
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.succ_pos i').not_ge
      | succ j' =>
        rw [Fin.cons_succ, Fin.cons_succ]
        exact hc.2.2 (Fin.succ_le_succ_iff.mp hij)

private def chainAppend {m n : ℕ} (c₁ : Fin (m + 1) → L) (c₂ : Fin (n + 1) → L) :
    Fin (m + n + 1 + 1) → L :=
  fun i ↦ if h : i.1 ≤ m then c₁ ⟨i.1, Nat.lt_succ_of_le h⟩
    else c₂ ⟨i.1 - (m + 1), by omega⟩

private theorem isBoundedChain_chainAppend {a b d : L} {m n : ℕ}
    {c₁ : Fin (m + 1) → L} {c₂ : Fin (n + 1) → L}
    (hc₁ : IsBoundedChain a b c₁) (hc₂ : IsBoundedChain b d c₂) :
    IsBoundedChain a d (chainAppend c₁ c₂) := by
  refine ⟨?_, ?_, fun i j hij ↦ ?_⟩
  · simp [chainAppend, hc₁.1]
  · simp only [chainAppend]
    split_ifs with h
    · simp only [Fin.val_last] at h; omega
    · have heq : (⟨(Fin.last (m + n + 1)).1 - (m + 1), by omega⟩ : Fin (n + 1)) =
          Fin.last n := by
        ext; simp
      rw [heq, hc₂.2.1]
  · simp only [chainAppend]
    split_ifs with hi hj hj
    · exact hc₁.2.2 hij
    · have h1 : c₁ ⟨i.1, Nat.lt_succ_of_le hi⟩ ≤ c₁ (Fin.last m) :=
        hc₁.2.2 (Fin.le_last _)
      have h2 : c₂ 0 ≤ c₂ ⟨j.1 - (m + 1), by omega⟩ :=
        hc₂.2.2 (Fin.zero_le _)
      rw [hc₁.2.1, ← hc₂.1] at h1
      exact h1.trans h2
    · have _hle : i.1 ≤ j.1 := hij
      omega
    · refine hc₂.2.2 (Fin.mk_le_mk.mpr ?_)
      have _hle : i.1 ≤ j.1 := hij
      omega

private theorem chainPosVariation_chainAppend (u : L → ℝ) {a b d : L} {m n : ℕ}
    {c₁ : Fin (m + 1) → L} {c₂ : Fin (n + 1) → L}
    (hc₁ : IsBoundedChain a b c₁) (hc₂ : IsBoundedChain b d c₂) :
    chainPosVariation u (chainAppend c₁ c₂) =
      chainPosVariation u c₁ + chainPosVariation u c₂ := by
  rw [chainPosVariation_def]
  have hcast :
      (∑ j : Fin (m + n + 1),
        max (u (chainAppend c₁ c₂ j.succ) - u (chainAppend c₁ c₂ j.castSucc)) 0) =
      ∑ j : Fin (m + (1 + n)),
        max (u (chainAppend c₁ c₂ (j.cast (by omega)).succ) -
          u (chainAppend c₁ c₂ (j.cast (by omega)).castSucc)) 0 := by
    refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
  rw [hcast, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
  have hleft :
      (∑ j : Fin m,
        max (u (chainAppend c₁ c₂ ((Fin.castAdd (1 + n) j).cast (by omega)).succ) -
          u (chainAppend c₁ c₂ ((Fin.castAdd (1 + n) j).cast (by omega)).castSucc)) 0) =
      chainPosVariation u c₁ := by
    rw [chainPosVariation_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [chainAppend]
    split_ifs with h1 h2 h2
    · rfl
    · simp only [Fin.val_castSucc, Fin.val_cast, Fin.val_castAdd] at h2; omega
    · simp only [Fin.val_succ, Fin.val_cast, Fin.val_castAdd] at h1; omega
    · simp only [Fin.val_succ, Fin.val_cast, Fin.val_castAdd] at h1; omega
  have hmid :
      max (u (chainAppend c₁ c₂
          ((Fin.natAdd m (Fin.castAdd n (0 : Fin 1))).cast (by omega)).succ) -
        u (chainAppend c₁ c₂
          ((Fin.natAdd m (Fin.castAdd n (0 : Fin 1))).cast (by omega)).castSucc)) 0 = 0 := by
    simp only [chainAppend]
    split_ifs with h1 h2 h2
    · simp at h1
    · simp at h1
    · have ha : (⟨((Fin.natAdd m (Fin.castAdd n (0 : Fin 1))).cast
          (by omega : m + (1 + n) = m + n + 1)).castSucc.1,
          Nat.lt_succ_of_le h2⟩ : Fin (m + 1)) = Fin.last m := by
        ext; simp
      have hb : (⟨((Fin.natAdd m (Fin.castAdd n (0 : Fin 1))).cast
          (by omega : m + (1 + n) = m + n + 1)).succ.1 - (m + 1), by omega⟩ :
          Fin (n + 1)) = 0 := by
        ext; simp
      rw [ha, hb, hc₁.2.1, hc₂.1, sub_self, max_self]
    · simp at h2
  have hright :
      (∑ j : Fin n,
        max (u (chainAppend c₁ c₂
            ((Fin.natAdd m (Fin.natAdd 1 j)).cast (by omega)).succ) -
          u (chainAppend c₁ c₂
            ((Fin.natAdd m (Fin.natAdd 1 j)).cast (by omega)).castSucc)) 0) =
      chainPosVariation u c₂ := by
    rw [chainPosVariation_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [chainAppend]
    split_ifs with h1 h2 h2
    · simp at h1
    · simp at h1
    · simp at h2
    · have ha : (⟨((Fin.natAdd m (Fin.natAdd 1 j)).cast
          (by omega : m + (1 + n) = m + n + 1)).succ.1 - (m + 1), by omega⟩ :
          Fin (n + 1)) = j.succ := by
        ext; simp; omega
      have hb : (⟨((Fin.natAdd m (Fin.natAdd 1 j)).cast
          (by omega : m + (1 + n) = m + n + 1)).castSucc.1 - (m + 1), by omega⟩ :
          Fin (n + 1)) = j.castSucc := by
        ext; simp; omega
      rw [ha, hb]
  rw [hleft, hmid, hright, zero_add]

end BoundedChain

section BoundedVariation

variable {L : Type*} [Preorder L] [BoundedOrder L]

/-- `HasBoundedVariation v` asserts that the total variations of `v` along all bounded chains
from `⊥` to `⊤` are bounded above. -/
@[expose]
def HasBoundedVariation (v : L → ℝ) : Prop :=
  BddAbove { r : ℝ | ∃ (n : ℕ) (c : Fin (n + 1) → L),
    IsBoundedChain ⊥ ⊤ c ∧ r = chainVariation v c }

/-- Definitional unfolding of `PaperLib.Order.HasBoundedVariation`. -/
theorem hasBoundedVariation_def (v : L → ℝ) :
    HasBoundedVariation v = BddAbove { r : ℝ | ∃ (n : ℕ) (c : Fin (n + 1) → L),
      IsBoundedChain ⊥ ⊤ c ∧ r = chainVariation v c } := by rfl

/-- Characterization of `PaperLib.Order.HasBoundedVariation`. -/
theorem hasBoundedVariation_iff {v : L → ℝ} :
    HasBoundedVariation v ↔
      ∃ M : ℝ, ∀ (n : ℕ) (c : Fin (n + 1) → L),
        IsBoundedChain ⊥ ⊤ c → chainVariation v c ≤ M := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun n c hc ↦ hM ⟨n, c, hc, rfl⟩⟩
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨n, c, hc, rfl⟩
    exact hM n c hc

/-- Every monotone function on a bounded preorder has bounded variation, bounded by
`v ⊤ - v ⊥`. -/
theorem HasBoundedVariation.of_monotone {v : L → ℝ} (hv : Monotone v) :
    HasBoundedVariation v := by
  refine hasBoundedVariation_iff.mpr ⟨v ⊤ - v ⊥, fun n c hc ↦ ?_⟩
  rw [chainVariation_of_monotone hv hc.2.2, hc.1, hc.2.1]

/-- Pointwise sum of two functions of bounded variation has bounded variation. -/
theorem HasBoundedVariation.add {v₁ v₂ : L → ℝ}
    (hv₁ : HasBoundedVariation v₁) (hv₂ : HasBoundedVariation v₂) :
    HasBoundedVariation (v₁ + v₂) := by
  obtain ⟨M₁, hM₁⟩ := hasBoundedVariation_iff.mp hv₁
  obtain ⟨M₂, hM₂⟩ := hasBoundedVariation_iff.mp hv₂
  refine hasBoundedVariation_iff.mpr ⟨M₁ + M₂, fun n c hc ↦ ?_⟩
  exact (chainVariation_add v₁ v₂ c).trans (add_le_add (hM₁ n c hc) (hM₂ n c hc))

/-- Pointwise negation preserves `PaperLib.Order.HasBoundedVariation`. -/
theorem HasBoundedVariation.neg {v : L → ℝ} (hv : HasBoundedVariation v) :
    HasBoundedVariation (-v) := by
  obtain ⟨M, hM⟩ := hasBoundedVariation_iff.mp hv
  refine hasBoundedVariation_iff.mpr ⟨M, fun n c hc ↦ ?_⟩
  rw [chainVariation_neg]
  exact hM n c hc

/-- Scalar multiplication preserves `PaperLib.Order.HasBoundedVariation`. -/
theorem HasBoundedVariation.smul (a : ℝ) {v : L → ℝ} (hv : HasBoundedVariation v) :
    HasBoundedVariation (a • v) := by
  obtain ⟨M, hM⟩ := hasBoundedVariation_iff.mp hv
  refine hasBoundedVariation_iff.mpr ⟨|a| * M, fun n c hc ↦ ?_⟩
  rw [chainVariation_smul]
  exact mul_le_mul_of_nonneg_left (hM n c hc) (abs_nonneg a)

/-- Pointwise difference of two functions of bounded variation has bounded variation. -/
theorem HasBoundedVariation.sub {v₁ v₂ : L → ℝ}
    (hv₁ : HasBoundedVariation v₁) (hv₂ : HasBoundedVariation v₂) :
    HasBoundedVariation (v₁ - v₂) := by
  rw [sub_eq_add_neg]
  exact hv₁.add hv₂.neg

/-- Bounded variation implies that positive chain variations on any interval `[a, b]` are
bounded above. -/
theorem HasBoundedVariation.bddAbove_intervalPosVariation {u : L → ℝ}
    (hu : HasBoundedVariation u) (a b : L) :
    BddAbove { r : ℝ | ∃ (n : ℕ) (c : Fin (n + 1) → L),
      IsBoundedChain a b c ∧ r = chainPosVariation u c } := by
  obtain ⟨M, hM⟩ := hasBoundedVariation_iff.mp hu
  refine ⟨M, ?_⟩
  rintro _ ⟨n, c, hc, rfl⟩
  let c' : Fin (n + 3) → L := Fin.cons ⊥ (Fin.snoc c ⊤)
  have hc' : IsBoundedChain ⊥ ⊤ c' :=
    (hc.snoc le_top).cons bot_le
  have hle : chainPosVariation u c ≤ chainVariation u c' := by
    calc chainPosVariation u c
      _ ≤ chainPosVariation u (Fin.snoc c ⊤) := by
        rw [chainPosVariation_snoc]
        exact le_add_of_nonneg_right (le_max_right _ _)
      _ ≤ chainPosVariation u c' := by
        dsimp only [c']
        rw [chainPosVariation_cons]
        exact le_add_of_nonneg_left (le_max_right _ _)
      _ ≤ chainVariation u c' := chainPosVariation_le_chainVariation u c'
  exact hle.trans (hM (n + 2) c' hc')

/-- Bounded variation implies that positive chain variations on `[⊥, x]` are bounded above. -/
theorem HasBoundedVariation.bddAbove_posVariation {u : L → ℝ}
    (hu : HasBoundedVariation u) (x : L) :
    BddAbove { r : ℝ | ∃ (n : ℕ) (c : Fin (n + 1) → L),
      IsBoundedChain ⊥ x c ∧ r = chainPosVariation u c } :=
  hu.bddAbove_intervalPosVariation ⊥ x

end BoundedVariation

/-! ### Positive variation and Birkhoff's decomposition for valuations -/

section ValuationPosPart

section PreorderBase

variable {L : Type*} [Preorder L]

/-- The supremum of positive chain variations of `u : L → ℝ` over bounded chains from `a` to
`b`. -/
@[expose]
noncomputable def intervalPosVariation (u : L → ℝ) (a b : L) : ℝ :=
  sSup { r : ℝ | ∃ (n : ℕ) (c : Fin (n + 1) → L),
    IsBoundedChain a b c ∧ r = chainPosVariation u c }

/-- Definitional unfolding of `PaperLib.Order.intervalPosVariation`. -/
theorem intervalPosVariation_def (u : L → ℝ) (a b : L) :
    intervalPosVariation u a b =
      sSup { r : ℝ | ∃ (n : ℕ) (c : Fin (n + 1) → L),
        IsBoundedChain a b c ∧ r = chainPosVariation u c } := by rfl

/-- The positive part `u⁺(x)` of a function `u : L → ℝ` on a bounded-below poset, defined as
the supremum of positive chain variations from `⊥` to `x`. -/
@[expose]
noncomputable def valuationPosPart [OrderBot L] (u : L → ℝ) (x : L) : ℝ :=
  intervalPosVariation u ⊥ x

/-- Definitional unfolding of `PaperLib.Order.valuationPosPart`. -/
theorem valuationPosPart_def [OrderBot L] (u : L → ℝ) (x : L) :
    valuationPosPart u x =
      sSup { r : ℝ | ∃ (n : ℕ) (c : Fin (n + 1) → L),
        IsBoundedChain ⊥ x c ∧ r = chainPosVariation u c } := by rfl

/-- `valuationPosPart u x` coincides with `intervalPosVariation u ⊥ x`. -/
theorem valuationPosPart_eq_intervalPosVariation [OrderBot L] (u : L → ℝ) (x : L) :
    valuationPosPart u x = intervalPosVariation u ⊥ x := by rfl

/-- Positive variation over any interval `[a, b]` is nonnegative. -/
theorem intervalPosVariation_nonneg (u : L → ℝ) (a b : L) :
    0 ≤ intervalPosVariation u a b := by
  by_cases hne : { r : ℝ | ∃ (n : ℕ) (c : Fin (n + 1) → L),
      IsBoundedChain a b c ∧ r = chainPosVariation u c }.Nonempty
  · by_cases hbdd : BddAbove { r : ℝ | ∃ (n : ℕ) (c : Fin (n + 1) → L),
        IsBoundedChain a b c ∧ r = chainPosVariation u c }
    · obtain ⟨_, n, c, hc, rfl⟩ := hne
      exact (chainPosVariation_nonneg u c).trans (le_csSup hbdd ⟨n, c, hc, rfl⟩)
    · rw [intervalPosVariation_def, Real.sSup_of_not_bddAbove hbdd]
  · rw [intervalPosVariation_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- `valuationPosPart u x` is always nonnegative. -/
theorem valuationPosPart_nonneg [OrderBot L] (u : L → ℝ) (x : L) :
    0 ≤ valuationPosPart u x :=
  intervalPosVariation_nonneg u ⊥ x

/-- Every bounded chain from `a` to `b` has positive variation at most `intervalPosVariation u a b`
when `u` has bounded variation. -/
theorem chainPosVariation_le_intervalPosVariation [BoundedOrder L] {u : L → ℝ}
    (hu : HasBoundedVariation u) {a b : L} {n : ℕ} {c : Fin (n + 1) → L}
    (hc : IsBoundedChain a b c) :
    chainPosVariation u c ≤ intervalPosVariation u a b :=
  le_csSup (hu.bddAbove_intervalPosVariation a b) ⟨n, c, hc, rfl⟩

/-- Superadditivity of `intervalPosVariation` under splitting at an intermediate point
`a ≤ x ≤ b`. -/
theorem intervalPosVariation_add_le [BoundedOrder L] {u : L → ℝ}
    (hu : HasBoundedVariation u) {a x b : L} (hax : a ≤ x) (hxb : x ≤ b) :
    intervalPosVariation u a x + intervalPosVariation u x b ≤
      intervalPosVariation u a b := by
  have hne₁ : { r : ℝ | ∃ (n : ℕ) (c : Fin (n + 1) → L),
      IsBoundedChain a x c ∧ r = chainPosVariation u c }.Nonempty :=
    ⟨_, ⟨1, ![a, x], isBoundedChain_two hax, rfl⟩⟩
  have hne₂ : { r : ℝ | ∃ (n : ℕ) (c : Fin (n + 1) → L),
      IsBoundedChain x b c ∧ r = chainPosVariation u c }.Nonempty :=
    ⟨_, ⟨1, ![x, b], isBoundedChain_two hxb, rfl⟩⟩
  rw [intervalPosVariation_def, intervalPosVariation_def,
    ← le_sub_iff_add_le]
  refine csSup_le hne₁ ?_
  rintro _ ⟨m, c₁, hc₁, rfl⟩
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  refine csSup_le hne₂ ?_
  rintro _ ⟨n, c₂, hc₂, rfl⟩
  rw [le_sub_iff_add_le, add_comm, ← chainPosVariation_chainAppend u hc₁ hc₂]
  exact chainPosVariation_le_intervalPosVariation hu (isBoundedChain_chainAppend hc₁ hc₂)

/-- Monotonicity of `valuationPosPart u` for any `u` of bounded variation. -/
theorem monotone_valuationPosPart [BoundedOrder L] {u : L → ℝ}
    (hu : HasBoundedVariation u) : Monotone (valuationPosPart u) := by
  intro x y hxy
  rw [valuationPosPart_eq_intervalPosVariation, valuationPosPart_eq_intervalPosVariation]
  have h := intervalPosVariation_add_le hu (bot_le : ⊥ ≤ x) hxy
  linarith [intervalPosVariation_nonneg u x y]

/-- `valuationPosPart u - u` is monotone whenever `u` has bounded variation. -/
theorem sub_monotone_valuationPosPart [BoundedOrder L] {u : L → ℝ}
    (hu : HasBoundedVariation u) : Monotone (valuationPosPart u - u) := by
  intro x y hxy
  dsimp only [Pi.sub_apply]
  have hne : { r : ℝ | ∃ (n : ℕ) (c : Fin (n + 1) → L),
      IsBoundedChain ⊥ x c ∧ r = chainPosVariation u c }.Nonempty :=
    ⟨_, ⟨1, ![⊥, x], isBoundedChain_two bot_le, rfl⟩⟩
  have hle : valuationPosPart u x + (u y - u x) ≤ valuationPosPart u y := by
    rw [valuationPosPart_def, ← le_sub_iff_add_le]
    refine csSup_le hne ?_
    rintro _ ⟨n, c, hc, rfl⟩
    rw [le_sub_iff_add_le]
    have hsnoc : IsBoundedChain ⊥ y (Fin.snoc c y) := hc.snoc hxy
    have hvar : chainPosVariation u c + (u y - u x) ≤
        chainPosVariation u (Fin.snoc c y) := by
      rw [chainPosVariation_snoc, hc.2.1]
      exact add_le_add_right (le_max_left (u y - u x) 0) _
    exact hvar.trans (chainPosVariation_le_intervalPosVariation hu hsnoc)
  linarith

end PreorderBase

section PartialOrderBase

variable {L : Type*} [PartialOrder L] [OrderBot L]

/-- At the bottom element `⊥`, `valuationPosPart u ⊥ = 0`. -/
@[simp]
theorem valuationPosPart_bot (u : L → ℝ) : valuationPosPart u ⊥ = 0 := by
  have hset : { r : ℝ | ∃ (n : ℕ) (c : Fin (n + 1) → L),
      IsBoundedChain ⊥ ⊥ c ∧ r = chainPosVariation u c } = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, c, hc, rfl⟩
      have hconst : ∀ i : Fin (n + 1), c i = ⊥ := fun i ↦
        le_antisymm (by rw [← hc.2.1]; exact hc.2.2 (Fin.le_last i)) bot_le
      simp [chainPosVariation_def, hconst]
    · rintro rfl
      exact ⟨0, fun _ ↦ ⊥, isBoundedChain_refl ⊥, (chainPosVariation_zero u _).symm⟩
  rw [valuationPosPart_def, hset, csSup_singleton]

end PartialOrderBase

section LatticeBase

variable {L : Type*} [Lattice L]

private theorem max_add_le_max_add_max (a b : ℝ) :
    max (a + b) 0 ≤ max a 0 + max b 0 :=
  max_le (add_le_add (le_max_left a 0) (le_max_left b 0))
    (add_nonneg (le_max_right a 0) (le_max_right b 0))

/-- Key valuation splitting inequality along any chain: for any `x : L`, the positive
variation of a valuation `u` along `c` is bounded by the sum of positive variations of `c ⊓ x`
and `c ⊔ x`. -/
theorem IsValuation.chainPosVariation_le_inf_add_sup {u : L → ℝ} (hu : IsValuation u)
    (x : L) {n : ℕ} (c : Fin (n + 1) → L) :
    chainPosVariation u c ≤
      chainPosVariation u (fun i ↦ c i ⊓ x) + chainPosVariation u (fun i ↦ c i ⊔ x) := by
  simp only [chainPosVariation_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 := hu (c j.castSucc) x
  have h2 := hu (c j.succ) x
  have hdiff : u (c j.succ) - u (c j.castSucc) =
      (u (c j.succ ⊓ x) - u (c j.castSucc ⊓ x)) +
      (u (c j.succ ⊔ x) - u (c j.castSucc ⊔ x)) := by
    linarith
  rw [hdiff]
  exact max_add_le_max_add_max _ _

/-- Projecting a bounded chain `[a, b]` onto `[a, x]` by `· ⊓ x` when `a ≤ x ≤ b`. -/
theorem IsBoundedChain.inf_right {a x b : L} (hax : a ≤ x) (hxb : x ≤ b)
    {n : ℕ} {c : Fin (n + 1) → L} (hc : IsBoundedChain a b c) :
    IsBoundedChain a x (fun i ↦ c i ⊓ x) :=
  ⟨by simp [hc.1, inf_eq_left.mpr hax], by simp [hc.2.1, inf_eq_right.mpr hxb],
    fun _ _ hij ↦ inf_le_inf_right x (hc.2.2 hij)⟩

/-- Projecting a bounded chain `[a, b]` onto `[x, b]` by `· ⊔ x` when `a ≤ x ≤ b`. -/
theorem IsBoundedChain.sup_right {a x b : L} (hax : a ≤ x) (hxb : x ≤ b)
    {n : ℕ} {c : Fin (n + 1) → L} (hc : IsBoundedChain a b c) :
    IsBoundedChain x b (fun i ↦ c i ⊔ x) :=
  ⟨by simp [hc.1, sup_eq_right.mpr hax], by simp [hc.2.1, sup_eq_left.mpr hxb],
    fun _ _ hij ↦ sup_le_sup_right (hc.2.2 hij) x⟩

/-- Transpose identity along `[a ⊓ b, a]` → `[b, a ⊔ b]` for a valuation `u`. -/
theorem IsValuation.chainPosVariation_sup_eq_of_le {u : L → ℝ} (hu : IsValuation u)
    {a b : L} {n : ℕ} {c : Fin (n + 1) → L} (hc : IsBoundedChain (a ⊓ b) a c) :
    chainPosVariation u (fun i ↦ c i ⊔ b) = chainPosVariation u c := by
  simp only [chainPosVariation_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle_j : a ⊓ b ≤ c j.castSucc := by rw [← hc.1]; exact hc.2.2 (Fin.zero_le _)
  have hle_ja : c j.castSucc ≤ a := by rw [← hc.2.1]; exact hc.2.2 (Fin.le_last _)
  have hle_s : a ⊓ b ≤ c j.succ := by rw [← hc.1]; exact hc.2.2 (Fin.zero_le _)
  have hle_sa : c j.succ ≤ a := by rw [← hc.2.1]; exact hc.2.2 (Fin.le_last _)
  have hinf_j : c j.castSucc ⊓ b = a ⊓ b :=
    le_antisymm (inf_le_inf_right b hle_ja) (le_inf hle_j inf_le_right)
  have hinf_s : c j.succ ⊓ b = a ⊓ b :=
    le_antisymm (inf_le_inf_right b hle_sa) (le_inf hle_s inf_le_right)
  have hv1 := hu (c j.castSucc) b
  have hv2 := hu (c j.succ) b
  rw [hinf_j] at hv1
  rw [hinf_s] at hv2
  have hdiff : u (c j.succ ⊔ b) - u (c j.castSucc ⊔ b) = u (c j.succ) - u (c j.castSucc) := by
    linarith
  rw [hdiff]

/-- Transpose identity along `[b, a ⊔ b]` → `[a ⊓ b, a]` for a valuation `u`. -/
theorem IsValuation.chainPosVariation_inf_eq_of_le {u : L → ℝ} (hu : IsValuation u)
    {a b : L} {n : ℕ} {c : Fin (n + 1) → L} (hc : IsBoundedChain b (a ⊔ b) c) :
    chainPosVariation u (fun i ↦ c i ⊓ a) = chainPosVariation u c := by
  simp only [chainPosVariation_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle_jb : b ≤ c j.castSucc := by rw [← hc.1]; exact hc.2.2 (Fin.zero_le _)
  have hle_j : c j.castSucc ≤ a ⊔ b := by rw [← hc.2.1]; exact hc.2.2 (Fin.le_last _)
  have hle_sb : b ≤ c j.succ := by rw [← hc.1]; exact hc.2.2 (Fin.zero_le _)
  have hle_s : c j.succ ≤ a ⊔ b := by rw [← hc.2.1]; exact hc.2.2 (Fin.le_last _)
  have hsup_j : c j.castSucc ⊔ a = a ⊔ b :=
    le_antisymm (sup_le hle_j le_sup_left) ((sup_comm a b).trans_le (sup_le_sup_right hle_jb a))
  have hsup_s : c j.succ ⊔ a = a ⊔ b :=
    le_antisymm (sup_le hle_s le_sup_left) ((sup_comm a b).trans_le (sup_le_sup_right hle_sb a))
  have hv1 := hu (c j.castSucc) a
  have hv2 := hu (c j.succ) a
  rw [hsup_j] at hv1
  rw [hsup_s] at hv2
  have hdiff : u (c j.succ ⊓ a) - u (c j.castSucc ⊓ a) = u (c j.succ) - u (c j.castSucc) := by
    linarith
  rw [hdiff]

variable [BoundedOrder L]

/-- Interval additivity of `intervalPosVariation` for any valuation of bounded variation:
`intervalPosVariation u a b = intervalPosVariation u a x + intervalPosVariation u x b` for
`a ≤ x ≤ b`. -/
theorem IsValuation.intervalPosVariation_add {u : L → ℝ} (hu : IsValuation u)
    (hbv : HasBoundedVariation u) {a x b : L} (hax : a ≤ x) (hxb : x ≤ b) :
    intervalPosVariation u a b =
      intervalPosVariation u a x + intervalPosVariation u x b := by
  refine le_antisymm ?_ (intervalPosVariation_add_le hbv hax hxb)
  have hne : { r : ℝ | ∃ (n : ℕ) (c : Fin (n + 1) → L),
      IsBoundedChain a b c ∧ r = chainPosVariation u c }.Nonempty :=
    ⟨_, ⟨1, ![a, b], isBoundedChain_two (hax.trans hxb), rfl⟩⟩
  rw [intervalPosVariation_def]
  refine csSup_le hne ?_
  rintro _ ⟨n, c, hc, rfl⟩
  have hsplit := hu.chainPosVariation_le_inf_add_sup x c
  have h1 := chainPosVariation_le_intervalPosVariation hbv (hc.inf_right hax hxb)
  have h2 := chainPosVariation_le_intervalPosVariation hbv (hc.sup_right hax hxb)
  linarith

/-- Transpose symmetry `intervalPosVariation u (a ⊓ b) a = intervalPosVariation u b (a ⊔ b)`
for any valuation `u` of bounded variation. -/
theorem IsValuation.intervalPosVariation_inf_eq_sup {u : L → ℝ} (hu : IsValuation u)
    (hbv : HasBoundedVariation u) (a b : L) :
    intervalPosVariation u (a ⊓ b) a = intervalPosVariation u b (a ⊔ b) := by
  refine le_antisymm ?_ ?_
  · have hne : { r : ℝ | ∃ (n : ℕ) (c : Fin (n + 1) → L),
        IsBoundedChain (a ⊓ b) a c ∧ r = chainPosVariation u c }.Nonempty :=
      ⟨_, ⟨1, ![a ⊓ b, a], isBoundedChain_two inf_le_left, rfl⟩⟩
    rw [intervalPosVariation_def]
    refine csSup_le hne ?_
    rintro _ ⟨n, c, hc, rfl⟩
    have hc' : IsBoundedChain b (a ⊔ b) (fun i ↦ c i ⊔ b) :=
      ⟨by simp [hc.1], by simp [hc.2.1], fun _ _ hij ↦ sup_le_sup_right (hc.2.2 hij) b⟩
    rw [← hu.chainPosVariation_sup_eq_of_le hc]
    exact chainPosVariation_le_intervalPosVariation hbv hc'
  · have hne : { r : ℝ | ∃ (n : ℕ) (c : Fin (n + 1) → L),
        IsBoundedChain b (a ⊔ b) c ∧ r = chainPosVariation u c }.Nonempty :=
      ⟨_, ⟨1, ![b, a ⊔ b], isBoundedChain_two le_sup_right, rfl⟩⟩
    rw [intervalPosVariation_def]
    refine csSup_le hne ?_
    rintro _ ⟨n, c, hc, rfl⟩
    have hc' : IsBoundedChain (a ⊓ b) a (fun i ↦ c i ⊓ a) :=
      ⟨by simp [hc.1, inf_comm], by simp [hc.2.1],
        fun _ _ hij ↦ inf_le_inf_right a (hc.2.2 hij)⟩
    rw [← hu.chainPosVariation_inf_eq_of_le hc]
    exact chainPosVariation_le_intervalPosVariation hbv hc'

/-- The positive part `valuationPosPart u` of a bounded-variation valuation `u` is itself a
valuation (`u⁺ a + u⁺ b = u⁺ (a ⊓ b) + u⁺ (a ⊔ b)`). -/
theorem IsValuation.valuationPosPart {u : L → ℝ} (hu : IsValuation u)
    (hbv : HasBoundedVariation u) : IsValuation (valuationPosPart u) := by
  intro a b
  rw [valuationPosPart_eq_intervalPosVariation, valuationPosPart_eq_intervalPosVariation,
    valuationPosPart_eq_intervalPosVariation, valuationPosPart_eq_intervalPosVariation]
  have ha := hu.intervalPosVariation_add hbv (bot_le : ⊥ ≤ a ⊓ b) inf_le_left
  have hab := hu.intervalPosVariation_add hbv (bot_le : ⊥ ≤ b) (le_sup_right : b ≤ a ⊔ b)
  have htr := hu.intervalPosVariation_inf_eq_sup hbv a b
  linarith

/-- The positive part `valuationPosPart u` has bounded variation whenever `u` does. -/
theorem HasBoundedVariation.valuationPosPart {u : L → ℝ} (hu : HasBoundedVariation u) :
    HasBoundedVariation (valuationPosPart u) :=
  HasBoundedVariation.of_monotone (monotone_valuationPosPart hu)

/-- Minimality of `valuationPosPart u`: if `w : L → ℝ` is monotone and `w - u` is monotone,
then `w - valuationPosPart u` is monotone. -/
theorem valuationPosPart_le_of_monotone {u w : L → ℝ} (hu : IsValuation u)
    (hw : Monotone w) (hwu : Monotone (w - u)) :
    Monotone (w - valuationPosPart u) := by
  have hu_bv : HasBoundedVariation u := by
    have heq : u = w - (w - u) := by ext x; simp
    rw [heq]
    exact (HasBoundedVariation.of_monotone hw).sub (HasBoundedVariation.of_monotone hwu)
  intro x y hxy
  dsimp only [Pi.sub_apply]
  have hne : { r : ℝ | ∃ (n : ℕ) (c : Fin (n + 1) → L),
      IsBoundedChain ⊥ y c ∧ r = chainPosVariation u c }.Nonempty :=
    ⟨_, ⟨1, ![⊥, y], isBoundedChain_two bot_le, rfl⟩⟩
  have hle : valuationPosPart u y ≤ valuationPosPart u x + (w y - w x) := by
    rw [valuationPosPart_def]
    refine csSup_le hne ?_
    rintro _ ⟨n, c, hc, rfl⟩
    have hsplit := hu.chainPosVariation_le_inf_add_sup x c
    have h1 : chainPosVariation u (fun i ↦ c i ⊓ x) ≤ valuationPosPart u x := by
      rw [valuationPosPart_eq_intervalPosVariation]
      exact chainPosVariation_le_intervalPosVariation hu_bv (hc.inf_right bot_le hxy)
    have h2 : chainPosVariation u (fun i ↦ c i ⊔ x) ≤ w y - w x := by
      have hc_sup : IsBoundedChain x y (fun i ↦ c i ⊔ x) := hc.sup_right bot_le hxy
      have h0 : c 0 ⊔ x = x := hc_sup.1
      have hn : c (Fin.last n) ⊔ x = y := hc_sup.2.1
      calc chainPosVariation u (fun i ↦ c i ⊔ x)
        _ = ∑ j : Fin n, max (u (c j.succ ⊔ x) - u (c j.castSucc ⊔ x)) 0 := rfl
        _ ≤ ∑ j : Fin n, (w (c j.succ ⊔ x) - w (c j.castSucc ⊔ x)) := by
          refine Finset.sum_le_sum fun j _ ↦ max_le ?_ ?_
          · have hle_step : c j.castSucc ⊔ x ≤ c j.succ ⊔ x :=
              hc_sup.2.2 (Fin.castSucc_le_succ j)
            have hstep := hwu hle_step
            dsimp only [Pi.sub_apply] at hstep
            linarith
          · exact sub_nonneg.mpr (hw (hc_sup.2.2 (Fin.castSucc_le_succ j)))
        _ = w (c (Fin.last n) ⊔ x) - w (c 0 ⊔ x) :=
          sum_succ_sub_castSucc w (fun i ↦ c i ⊔ x)
        _ = w y - w x := by rw [h0, hn]
    linarith
  linarith

end LatticeBase

end ValuationPosPart

/-! ### The lattice-ordered vector space `BoundedVariationValuation` -/

section BundledType

/-- A normalized (`toFun ⊥ = 0`) real-valued valuation of bounded variation on a bounded
lattice `L`. -/
structure BoundedVariationValuation (L : Type*) [Lattice L] [BoundedOrder L] where
  /-- The underlying real-valued function on `L`. -/
  toFun : L → ℝ
  /-- The valuation identity `v f + v g = v (f ⊓ g) + v (f ⊔ g)`. -/
  isValuation' : IsValuation toFun
  /-- Normalization at the bottom element `⊥`. -/
  map_bot' : toFun ⊥ = 0
  /-- Boundedness of total variation over chains from `⊥` to `⊤`. -/
  hasBoundedVariation' : HasBoundedVariation toFun

namespace BoundedVariationValuation

section Core

variable {L : Type*} [Lattice L] [BoundedOrder L]

instance instFunLike : FunLike (BoundedVariationValuation L) L ℝ where
  coe := BoundedVariationValuation.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `PaperLib.Order.BoundedVariationValuation`: two valuations are equal iff
they agree pointwise. -/
@[ext]
theorem ext {u v : BoundedVariationValuation L} (h : ∀ x : L, u x = v x) : u = v :=
  DFunLike.ext u v h

/-- Definitional equality between `u.toFun` and the coercion `⇑u`. -/
theorem toFun_eq_coe (u : BoundedVariationValuation L) : u.toFun = u := by rfl

/-- Applying a `BoundedVariationValuation` constructed via `mk` evaluates its underlying
function. -/
@[simp]
theorem coe_mk (f : L → ℝ) (hv : IsValuation f) (hb : f ⊥ = 0)
    (hbv : HasBoundedVariation f) :
    ⇑(mk f hv hb hbv) = f := by rfl

/-- Every `u : BoundedVariationValuation L` is a lattice valuation. -/
theorem isValuation (u : BoundedVariationValuation L) : IsValuation (u : L → ℝ) :=
  u.isValuation'

/-- Every `u : BoundedVariationValuation L` vanishes at `⊥`. -/
@[simp]
theorem map_bot (u : BoundedVariationValuation L) : u ⊥ = 0 :=
  u.map_bot'

/-- Every `u : BoundedVariationValuation L` has bounded variation. -/
theorem hasBoundedVariation (u : BoundedVariationValuation L) :
    HasBoundedVariation (u : L → ℝ) :=
  u.hasBoundedVariation'

/-- Every `u : BoundedVariationValuation L` satisfies `u f + u g = u (f ⊓ g) + u (f ⊔ g)`. -/
theorem map_add_map_eq (u : BoundedVariationValuation L) (f g : L) :
    u f + u g = u (f ⊓ g) + u (f ⊔ g) :=
  u.isValuation f g

instance instZero : Zero (BoundedVariationValuation L) where
  zero := ⟨fun _ ↦ 0, isValuation_const 0, rfl,
    HasBoundedVariation.of_monotone monotone_const⟩

instance instAdd : Add (BoundedVariationValuation L) where
  add u v := ⟨fun x ↦ u x + v x, u.isValuation.add v.isValuation, by simp,
    u.hasBoundedVariation.add v.hasBoundedVariation⟩

instance instNeg : Neg (BoundedVariationValuation L) where
  neg u := ⟨fun x ↦ -u x, by
    intro f g
    linarith [u.isValuation f g],
    by simp, u.hasBoundedVariation.neg⟩

instance instSub : Sub (BoundedVariationValuation L) where
  sub u v := ⟨fun x ↦ u x - v x, by
    intro f g
    linarith [u.isValuation f g, v.isValuation f g],
    by simp, u.hasBoundedVariation.sub v.hasBoundedVariation⟩

instance instSMulReal : SMul ℝ (BoundedVariationValuation L) where
  smul a u := ⟨fun x ↦ a * u x, u.isValuation.smul a, by simp,
    u.hasBoundedVariation.smul a⟩

/-- Pointwise evaluation of the zero valuation. -/
@[simp, grind =]
theorem zero_apply (x : L) : (0 : BoundedVariationValuation L) x = 0 := by rfl

/-- Pointwise evaluation of the sum of two bounded-variation valuations. -/
@[simp, grind =]
theorem add_apply (u v : BoundedVariationValuation L) (x : L) :
    (u + v) x = u x + v x := by rfl

/-- Pointwise evaluation of the negation of a bounded-variation valuation. -/
@[simp, grind =]
theorem neg_apply (u : BoundedVariationValuation L) (x : L) : (-u) x = -u x := by rfl

/-- Pointwise evaluation of the difference of two bounded-variation valuations. -/
@[simp, grind =]
theorem sub_apply (u v : BoundedVariationValuation L) (x : L) :
    (u - v) x = u x - v x := by rfl

/-- Pointwise evaluation of scalar multiplication on a bounded-variation valuation. -/
@[simp, grind =]
theorem smul_apply (a : ℝ) (u : BoundedVariationValuation L) (x : L) :
    (a • u) x = a * u x := by rfl

instance instAddCommGroup : AddCommGroup (BoundedVariationValuation L) where
  add_assoc u v w := by ext x; simp [add_assoc]
  zero_add u := by ext x; simp
  add_zero u := by ext x; simp
  nsmul n u := (n : ℝ) • u
  nsmul_zero u := by ext x; change ((0 : ℕ) : ℝ) * u x = 0; simp
  nsmul_succ n u := by
    ext x
    change ((n + 1 : ℕ) : ℝ) * u x = ((n : ℕ) : ℝ) * u x + u x
    push_cast
    ring
  zsmul z u := (z : ℝ) • u
  zsmul_zero' u := by ext x; change ((0 : ℤ) : ℝ) * u x = 0; simp
  zsmul_succ' n u := by
    ext x
    change ((Int.ofNat n.succ : ℤ) : ℝ) * u x = ((Int.ofNat n : ℤ) : ℝ) * u x + u x
    simp only [Int.ofNat_eq_natCast]
    push_cast
    ring
  zsmul_neg' n u := by
    ext x
    change ((Int.negSucc n : ℤ) : ℝ) * u x = -(((n.succ : ℕ) : ℝ) * u x)
    push_cast
    ring
  neg_add_cancel u := by ext x; simp
  add_comm u v := by ext x; simp [add_comm]
  sub_eq_add_neg u v := by ext x; simp [sub_eq_add_neg]

instance instModuleReal : Module ℝ (BoundedVariationValuation L) where
  one_smul u := by ext x; simp
  mul_smul a b u := by ext x; simp [mul_assoc]
  smul_zero a := by ext x; simp
  smul_add a u v := by ext x; simp [mul_add]
  add_smul a b u := by ext x; simp [add_mul]
  zero_smul u := by ext x; simp

/-- The partial order on `BoundedVariationValuation L`: `u ≤ v` iff `v - u` is monotone. -/
instance instPartialOrder : PartialOrder (BoundedVariationValuation L) where
  le u v := Monotone (fun x ↦ v x - u x)
  le_refl u _ _ _ := by simp
  le_trans u v w huv hvw x y hxy := by
    have h1 := huv hxy
    have h2 := hvw hxy
    linarith
  le_antisymm u v huv hvu := by
    ext x
    have h1 := huv (bot_le : ⊥ ≤ x)
    have h2 := hvu (bot_le : ⊥ ≤ x)
    simp only [map_bot, sub_zero] at h1 h2
    linarith

/-- Definitional unfolding of `≤` on `PaperLib.Order.BoundedVariationValuation`. -/
theorem le_def (u v : BoundedVariationValuation L) :
    (u ≤ v) = Monotone (fun x ↦ v x - u x) := by rfl

/-- Characterization of `≤` on `PaperLib.Order.BoundedVariationValuation`: `u ≤ v` iff `v - u` is
monotone. -/
theorem le_iff (u v : BoundedVariationValuation L) :
    u ≤ v ↔ Monotone (fun x ↦ v x - u x) := by rfl

/-- `0 ≤ u` in `PaperLib.Order.BoundedVariationValuation` iff `u` is monotone. -/
@[simp]
theorem zero_le_iff (u : BoundedVariationValuation L) :
    0 ≤ u ↔ Monotone (u : L → ℝ) := by
  simp [le_iff, Monotone]

/-- Order comparison in `PaperLib.Order.BoundedVariationValuation` implies pointwise
inequality. -/
theorem apply_le_apply {u v : BoundedVariationValuation L} (h : u ≤ v) (x : L) :
    u x ≤ v x := by
  have hbot := (le_iff u v).mp h (bot_le : ⊥ ≤ x)
  simp only [map_bot, sub_zero] at hbot
  linarith

@[expose]
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (BoundedVariationValuation L) where
  add_le_add_left u v huv w := by
    rw [le_iff] at huv ⊢
    intro x y hxy
    have h := huv hxy
    simp only [add_apply]
    linarith

@[expose]
instance instIsOrderedModuleReal : IsOrderedModule ℝ (BoundedVariationValuation L) :=
  IsOrderedModule.of_smul_nonneg fun a ha u hu ↦ by
    rw [le_iff] at hu ⊢
    intro x y hxy
    simp only [zero_apply, sub_zero, smul_apply] at hu ⊢
    exact mul_le_mul_of_nonneg_left (hu hxy) ha

/-- The positive part `u.posPart` of `u : BoundedVariationValuation L`, defined via
`PaperLib.Order.valuationPosPart`. -/
@[expose]
noncomputable def posPart (u : BoundedVariationValuation L) : BoundedVariationValuation L where
  toFun := valuationPosPart u
  isValuation' := u.isValuation.valuationPosPart u.hasBoundedVariation
  map_bot' := valuationPosPart_bot u
  hasBoundedVariation' := u.hasBoundedVariation.valuationPosPart

/-- Definitional unfolding of `PaperLib.Order.BoundedVariationValuation.posPart`. -/
theorem posPart_def (u : BoundedVariationValuation L) :
    u.posPart = ⟨valuationPosPart u, u.isValuation.valuationPosPart u.hasBoundedVariation,
      valuationPosPart_bot u, u.hasBoundedVariation.valuationPosPart⟩ := by rfl

/-- Pointwise evaluation of `PaperLib.Order.BoundedVariationValuation.posPart`. -/
@[simp, grind =]
theorem posPart_apply (u : BoundedVariationValuation L) (x : L) :
    u.posPart x = valuationPosPart u x := by rfl

/-- `0 ≤ u.posPart`. -/
theorem zero_le_posPart (u : BoundedVariationValuation L) : 0 ≤ u.posPart :=
  (zero_le_iff u.posPart).mpr (monotone_valuationPosPart u.hasBoundedVariation)

/-- `u ≤ u.posPart`. -/
theorem le_posPart (u : BoundedVariationValuation L) : u ≤ u.posPart := by
  rw [le_iff]
  exact sub_monotone_valuationPosPart u.hasBoundedVariation

/-- Leastness of `u.posPart`: if `0 ≤ w` and `u ≤ w`, then `u.posPart ≤ w`. -/
theorem posPart_le {u w : BoundedVariationValuation L} (hw : 0 ≤ w) (huw : u ≤ w) :
    u.posPart ≤ w := by
  rw [le_iff]
  exact valuationPosPart_le_of_monotone u.isValuation ((zero_le_iff w).mp hw)
    ((le_iff u w).mp huw)

/-- Birkhoff's lattice structure (Theorem 17) on `PaperLib.Order.BoundedVariationValuation L`:
`u ⊔ v = v + (u - v).posPart` and `u ⊓ v = u - (u - v).posPart`. -/
noncomputable instance instLattice : Lattice (BoundedVariationValuation L) where
  sup u v := v + (u - v).posPart
  le_sup_left u v := by
    rw [le_iff]
    intro x y hxy
    have h := (le_iff (u - v) (u - v).posPart).mp (le_posPart (u - v)) hxy
    simp only [sub_apply, posPart_apply, add_apply] at h ⊢
    linarith
  le_sup_right u v := by
    rw [le_iff]
    intro x y hxy
    have h := (zero_le_iff (u - v).posPart).mp (zero_le_posPart (u - v)) hxy
    simp only [posPart_apply, add_apply] at h ⊢
    linarith
  sup_le u v w huw hvw := by
    have hw : 0 ≤ w - v := sub_nonneg.mpr hvw
    have huv : u - v ≤ w - v := sub_le_sub_right huw v
    have hpos := (le_iff (u - v).posPart (w - v)).mp (posPart_le hw huv)
    rw [le_iff]
    intro x y hxy
    have h := hpos hxy
    simp only [sub_apply, posPart_apply, add_apply] at h ⊢
    linarith
  inf u v := u - (u - v).posPart
  inf_le_left u v := by
    rw [le_iff]
    intro x y hxy
    have h := (zero_le_iff (u - v).posPart).mp (zero_le_posPart (u - v)) hxy
    simp only [posPart_apply, sub_apply] at h ⊢
    linarith
  inf_le_right u v := by
    rw [le_iff]
    intro x y hxy
    have h := (le_iff (u - v) (u - v).posPart).mp (le_posPart (u - v)) hxy
    simp only [sub_apply, posPart_apply] at h ⊢
    linarith
  le_inf w u v hwu hwv := by
    have hw : 0 ≤ u - w := sub_nonneg.mpr hwu
    have huv : u - v ≤ u - w := sub_le_sub_left hwv u
    have hpos := (le_iff (u - v).posPart (u - w)).mp (posPart_le hw huv)
    rw [le_iff]
    intro x y hxy
    have h := hpos hxy
    simp only [sub_apply, posPart_apply] at h ⊢
    linarith

/-- Definitional formula for `u ⊔ v` in `PaperLib.Order.BoundedVariationValuation L`. -/
theorem sup_def (u v : BoundedVariationValuation L) :
    u ⊔ v = v + (u - v).posPart := by rfl

/-- Definitional formula for `u ⊓ v` in `PaperLib.Order.BoundedVariationValuation L`. -/
theorem inf_def (u v : BoundedVariationValuation L) :
    u ⊓ v = u - (u - v).posPart := by rfl

/-- Pointwise evaluation of `u ⊔ v`. -/
@[simp, grind =]
theorem sup_apply (u v : BoundedVariationValuation L) (x : L) :
    (u ⊔ v) x = v x + valuationPosPart (fun y ↦ u y - v y) x := by rfl

/-- Pointwise evaluation of `u ⊓ v`. -/
@[simp, grind =]
theorem inf_apply (u v : BoundedVariationValuation L) (x : L) :
    (u ⊓ v) x = u x - valuationPosPart (fun y ↦ u y - v y) x := by rfl

/-- `u ⊔ 0` coincides with `u.posPart`. -/
@[simp]
theorem sup_zero_eq_posPart (u : BoundedVariationValuation L) : u ⊔ 0 = u.posPart := by
  ext x
  simp [sup_apply, posPart_apply]

/-- Lattice-group identity `(u ⊔ v) + (u ⊓ v) = u + v`. -/
theorem sup_add_inf (u v : BoundedVariationValuation L) : (u ⊔ v) + (u ⊓ v) = u + v := by
  ext x
  simp only [add_apply, sup_apply, inf_apply]
  ring

/-- Negative part identity `(-u).posPart = u.posPart - u`. -/
theorem neg_posPart_eq_posPart_sub (u : BoundedVariationValuation L) :
    (-u).posPart = u.posPart - u := by
  refine le_antisymm ?_ ?_
  · refine posPart_le (sub_nonneg.mpr (le_posPart u)) ?_
    rw [le_iff]
    intro x y hxy
    have h := (zero_le_iff u.posPart).mp (zero_le_posPart u) hxy
    simp only [sub_apply, neg_apply]
    linarith
  · rw [sub_le_iff_le_add]
    have h0 : 0 ≤ (-u).posPart + u := by
      rw [zero_le_iff]
      intro x y hxy
      have h := (le_iff (-u) (-u).posPart).mp (le_posPart (-u)) hxy
      simp only [neg_apply, posPart_apply] at h
      simp only [add_apply, posPart_apply]
      linarith
    have h1 : u ≤ (-u).posPart + u := le_add_of_nonneg_left (zero_le_posPart (-u))
    exact posPart_le h0 h1

/-- Birkhoff's Jordan decomposition for valuations of bounded variation: every `u` splits
as `u = p - q` with `0 ≤ p`, `0 ≤ q`, and `p ⊓ q = 0` (taking `p = u.posPart` and
`q = (-u).posPart`). -/
theorem jordan_decomposition (u : BoundedVariationValuation L) :
    ∃ p q : BoundedVariationValuation L,
      0 ≤ p ∧ 0 ≤ q ∧ u = p - q ∧ p ⊓ q = 0 := by
  refine ⟨u.posPart, (-u).posPart, zero_le_posPart u, zero_le_posPart (-u), ?_, ?_⟩
  · ext x
    simp [neg_posPart_eq_posPart_sub]
  · rw [inf_def, neg_posPart_eq_posPart_sub]
    have hsub : u.posPart - (u.posPart - u) = u := by
      ext x; simp
    rw [hsub]
    ext x
    simp

end Core

/-! ### Examples and counterexamples -/

section Witnesses

/-- Underlying non-monotone valuation on `Bool × Bool`:
`v (false, false) = 0`, `v (false, true) = 1`, `v (true, false) = -1`, `v (true, true) = 0`. -/
private def boolProdWitnessFun (x : Bool × Bool) : ℝ :=
  match x with
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => -1
  | (true, true) => 0

/-- `boolProdWitnessFun` is a valuation on `Bool × Bool`. -/
private theorem isValuation_boolProdWitnessFun : IsValuation boolProdWitnessFun := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp [boolProdWitnessFun]

private def boolProdRank (x : Bool × Bool) : ℝ :=
  (if x.1 then 1 else 0) + (if x.2 then 1 else 0)

/-- `boolProdWitnessFun` has bounded variation on `Bool × Bool`. -/
private theorem hasBoundedVariation_boolProdWitnessFun :
    HasBoundedVariation boolProdWitnessFun := by
  refine hasBoundedVariation_iff.mpr ⟨2, fun n c hc ↦ ?_⟩
  have hstep : ∀ x y : Bool × Bool, x ≤ y →
      |boolProdWitnessFun y - boolProdWitnessFun x| ≤ boolProdRank y - boolProdRank x := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hle
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
      simp only [boolProdWitnessFun, boolProdRank, Prod.mk_le_mk, Bool.le_iff_imp] at hle ⊢ <;>
      norm_num at *
  have hsum : chainVariation boolProdWitnessFun c ≤
      ∑ j : Fin n, (boolProdRank (c j.succ) - boolProdRank (c j.castSucc)) := by
    rw [chainVariation_def]
    exact Finset.sum_le_sum fun j _ ↦ hstep _ _ (hc.2.2 (Fin.castSucc_le_succ j))
  rw [sum_succ_sub_castSucc boolProdRank c, hc.1, hc.2.1] at hsum
  have htop : boolProdRank (⊤ : Bool × Bool) - boolProdRank (⊥ : Bool × Bool) = 2 := by
    simp [boolProdRank]
    norm_num
  linarith

/-- Explicit non-monotone `BoundedVariationValuation` on `Bool × Bool`. -/
private def boolProdWitness : BoundedVariationValuation (Bool × Bool) where
  toFun := boolProdWitnessFun
  isValuation' := isValuation_boolProdWitnessFun
  map_bot' := rfl
  hasBoundedVariation' := hasBoundedVariation_boolProdWitnessFun

/-- `boolProdWitness` is genuinely non-monotone. -/
private theorem not_monotone_boolProdWitness :
    ¬ Monotone (boolProdWitness : Bool × Bool → ℝ) := by
  intro hm
  have h := hm (show (false, false) ≤ (true, false) by decide)
  change boolProdWitnessFun (false, false) ≤ boolProdWitnessFun (true, false) at h
  simp only [boolProdWitnessFun] at h
  norm_num at h

/-- Explicit formula for the positive part `boolProdWitness ⊔ 0` on `Bool × Bool`:
`(boolProdWitness ⊔ 0) (a, b) = if b then 1 else 0`. -/
private theorem boolProdWitness_sup_zero_apply (x : Bool × Bool) :
    (boolProdWitness ⊔ 0) x = if x.2 then 1 else 0 := by
  let pFun : Bool × Bool → ℝ := fun y ↦ if y.2 then 1 else 0
  have hp_val : IsValuation pFun := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp [pFun]
  have hp_mono : Monotone pFun := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hle
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
      simp_all [pFun, Prod.mk_le_mk, Bool.le_iff_imp]
  let p : BoundedVariationValuation (Bool × Bool) :=
    ⟨pFun, hp_val, rfl, HasBoundedVariation.of_monotone hp_mono⟩
  have hval : ∀ z : Bool × Bool, boolProdWitness z = boolProdWitnessFun z := fun _ ↦ rfl
  have hpval : ∀ z : Bool × Bool, p z = pFun z := fun _ ↦ rfl
  have hle_p : boolProdWitness ⊔ 0 ≤ p := by
    refine sup_le ?_ ((zero_le_iff p).mpr hp_mono)
    rw [le_iff]
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hle
    simp only [hval, hpval]
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
      simp_all [boolProdWitnessFun, pFun, Prod.mk_le_mk, Bool.le_iff_imp]
  have hle1 : p x ≤ (boolProdWitness ⊔ 0) x := by
    rw [sup_zero_eq_posPart, posPart_apply]
    rcases x with ⟨a, b⟩
    cases a <;> cases b
    · simpa [p, pFun] using
        valuationPosPart_nonneg (boolProdWitness : Bool × Bool → ℝ) (false, false)
    · have hc : IsBoundedChain (⊥ : Bool × Bool) (false, true)
          ![(false, false), (false, true)] :=
        isBoundedChain_two (by decide)
      have hvar :=
        chainPosVariation_le_intervalPosVariation boolProdWitness.hasBoundedVariation hc
      rw [← valuationPosPart_eq_intervalPosVariation, chainPosVariation_two] at hvar
      have hcalc : max (boolProdWitness (false, true) - boolProdWitness (false, false)) 0 =
          1 := by
        simp only [hval, boolProdWitnessFun]
        norm_num
      rw [hcalc] at hvar
      simpa [p, pFun] using hvar
    · simpa [p, pFun] using
        valuationPosPart_nonneg (boolProdWitness : Bool × Bool → ℝ) (true, false)
    · let c : Fin 3 → Bool × Bool :=
        Fin.snoc ![(false, false), (false, true)] (true, true)
      have hc : IsBoundedChain (⊥ : Bool × Bool) (true, true) c :=
        (isBoundedChain_two (by decide : (⊥ : Bool × Bool) ≤ (false, true))).snoc
          (by decide : (false, true) ≤ (true, true))
      have hvar :=
        chainPosVariation_le_intervalPosVariation boolProdWitness.hasBoundedVariation hc
      rw [← valuationPosPart_eq_intervalPosVariation] at hvar
      have hcalc : chainPosVariation (boolProdWitness : Bool × Bool → ℝ) c = 1 := by
        dsimp only [c]
        rw [chainPosVariation_snoc, chainPosVariation_two]
        have h1 : ![(false, false), (false, true)] (Fin.last 1) = (false, true) := rfl
        rw [h1, hval, hval, hval]
        simp only [boolProdWitnessFun]
        norm_num
      rw [hcalc] at hvar
      simpa [p, pFun] using hvar
  simpa [hpval, pFun] using le_antisymm (apply_le_apply hle_p x) hle1

/-- Negative witness 1: a normalized valuation on `Set.Icc (0 : ℝ) 1` with unbounded variation. -/
private noncomputable def unboundedVariationIccFun (x : Set.Icc (0 : ℝ) 1) : ℝ := by
  classical
  exact if ∃ k : ℕ, (x : ℝ) = 1 / ((2 * k + 1 : ℕ) : ℝ) then 1 else 0

/-- `unboundedVariationIccFun` is a normalized valuation on `Set.Icc (0 : ℝ) 1` that does not
have bounded variation. -/
private theorem unboundedVariationIcc_isValuation_not_bv :
    let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
    IsValuation unboundedVariationIccFun ∧
      unboundedVariationIccFun ⊥ = 0 ∧
      ¬ HasBoundedVariation unboundedVariationIccFun := by
  intro _
  classical
  refine ⟨IsValuation.of_linearOrder unboundedVariationIccFun, ?_, ?_⟩
  · dsimp only [unboundedVariationIccFun]
    rw [Set.Icc.coe_bot (0 : ℝ) 1, ite_eq_right_iff]
    rintro ⟨k, hk⟩
    have hpos : (0 : ℝ) < 1 / ((2 * k + 1 : ℕ) : ℝ) := by positivity
    linarith
  · intro hbv
    obtain ⟨M, hM⟩ := hasBoundedVariation_iff.mp hbv
    obtain ⟨N, hN⟩ := exists_nat_gt M
    let pt : Fin (2 * N + 2) → Set.Icc (0 : ℝ) 1 := fun i ↦
      if i.1 = 0 then ⊥
      else ⟨1 / ((2 * N + 2 - i.1 : ℕ) : ℝ), by
        have hpos : (0 : ℝ) < ((2 * N + 2 - i.1 : ℕ) : ℝ) := by
          have h1 : 1 ≤ 2 * N + 2 - i.1 := by omega
          positivity
        exact div_nonneg zero_le_one hpos.le, by
        have h1 : (1 : ℝ) ≤ ((2 * N + 2 - i.1 : ℕ) : ℝ) := by
          have : 1 ≤ 2 * N + 2 - i.1 := by omega
          exact_mod_cast this
        exact div_le_one_of_le₀ h1 (by positivity)⟩
    have hpt_val : ∀ i : Fin (2 * N + 2), i.1 ≠ 0 →
        (pt i : ℝ) = 1 / ((2 * N + 2 - i.1 : ℕ) : ℝ) := by
      intro i hi
      dsimp only [pt]
      split_ifs with h0
      · exact absurd h0 hi
      · rfl
    have hpt_bot : pt 0 = ⊥ := by simp [pt]
    have hpt_top : pt (Fin.last (2 * N + 1)) = ⊤ := by
      apply Subtype.ext
      rw [Set.Icc.coe_top, hpt_val (Fin.last (2 * N + 1)) (by simp)]
      have hsub : 2 * N + 2 - (Fin.last (2 * N + 1) : Fin (2 * N + 2)).1 = 1 := by
        simp
      rw [hsub]
      norm_num
    have hpt_mono : Monotone pt := by
      intro i j hij
      by_cases hi : i.1 = 0
      · have hpi : pt i = ⊥ := by
          dsimp only [pt]
          split_ifs
          rfl
        rw [hpi]
        exact bot_le
      · have hj : j.1 ≠ 0 := by
          have _hle : i.1 ≤ j.1 := hij
          omega
        change (pt i : ℝ) ≤ (pt j : ℝ)
        rw [hpt_val i hi, hpt_val j hj]
        have _hle : i.1 ≤ j.1 := hij
        have hpos : (0 : ℝ) < ((2 * N + 2 - j.1 : ℕ) : ℝ) := by
          have : 1 ≤ 2 * N + 2 - j.1 := by omega
          positivity
        refine one_div_le_one_div_of_le hpos ?_
        exact_mod_cast (show 2 * N + 2 - j.1 ≤ 2 * N + 2 - i.1 by omega)
    have hc : IsBoundedChain ⊥ ⊤ pt := ⟨hpt_bot, hpt_top, hpt_mono⟩
    have hval_pt : ∀ i : Fin (2 * N + 2), i.1 ≠ 0 →
        unboundedVariationIccFun (pt i) = if (2 * N + 2 - i.1) % 2 = 1 then 1 else 0 := by
      intro i hi
      classical
      dsimp only [unboundedVariationIccFun]
      rw [hpt_val i hi]
      split_ifs with h1 h2
      · rfl
      · exfalso
        obtain ⟨k, hk⟩ := h1
        have heq : ((2 * N + 2 - i.1 : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by
          simpa only [one_div, inv_inj] using hk
        have hnat : 2 * N + 2 - i.1 = 2 * k + 1 := by exact_mod_cast heq
        omega
      · exfalso
        apply h1
        refine ⟨(2 * N + 2 - i.1) / 2, ?_⟩
        have hnat : 2 * N + 2 - i.1 = 2 * ((2 * N + 2 - i.1) / 2) + 1 := by omega
        conv_lhs => rw [hnat]
      · rfl
    have hbound := hM (2 * N + 1) pt hc
    rw [chainVariation_def, Fin.sum_univ_succ] at hbound
    have htail :
        (∑ j : Fin (2 * N), |unboundedVariationIccFun (pt j.succ.succ) -
          unboundedVariationIccFun (pt j.succ.castSucc)|) = (2 * N : ℝ) := by
      have hterm : ∀ j : Fin (2 * N),
          |unboundedVariationIccFun (pt j.succ.succ) -
            unboundedVariationIccFun (pt j.succ.castSucc)| = 1 := by
        intro j
        have h1 : j.succ.succ.1 ≠ 0 := by simp
        have h2 : j.succ.castSucc.1 ≠ 0 := by simp
        rw [hval_pt _ h1, hval_pt _ h2]
        have hm0 : 2 * N + 2 - j.succ.succ.1 = 2 * N - j.1 := by
          simp only [Fin.val_succ]; omega
        have hm1 : 2 * N + 2 - j.succ.castSucc.1 = (2 * N - j.1) + 1 := by
          simp only [Fin.val_castSucc, Fin.val_succ]; omega
        rw [hm0, hm1]
        rcases Nat.even_or_odd (2 * N - j.1) with ⟨k, hk⟩ | ⟨k, hk⟩
        · have he0 : ¬ (2 * N - j.1) % 2 = 1 := by omega
          have he2 : (2 * N - j.1 + 1) % 2 = 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he0),
            ite_eq_left_iff.mpr (fun h ↦ absurd he2 h)]
          norm_num
        · have ho0 : (2 * N - j.1) % 2 = 1 := by omega
          have ho2 : ¬ (2 * N - j.1 + 1) % 2 = 1 := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ho0 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h ho2)]
          norm_num
      simp_rw [hterm]
      simp
    rw [htail] at hbound
    have h0 : (0 : ℝ) ≤ |unboundedVariationIccFun (pt (0 : Fin (2 * N + 1)).succ) -
        unboundedVariationIccFun (pt (0 : Fin (2 * N + 1)).castSucc)| := abs_nonneg _
    have hN2 : (N : ℝ) ≤ (2 * N : ℝ) := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    linarith [hN2]

/-- Negative witness 2: a monotone bounded-variation function on `Bool × Bool` vanishing at `⊥`
that is not a valuation. -/
private def nonValuationBoolProdFun (x : Bool × Bool) : ℝ :=
  if x.1 ∧ x.2 then 1 else 0

/-- `nonValuationBoolProdFun` is monotone and has bounded variation with value `0` at `⊥`, yet
fails the valuation identity. -/
private theorem nonValuationBoolProd_props :
    Monotone nonValuationBoolProdFun ∧
      nonValuationBoolProdFun ⊥ = 0 ∧
      HasBoundedVariation nonValuationBoolProdFun ∧
      ¬ IsValuation nonValuationBoolProdFun := by
  have hm : Monotone nonValuationBoolProdFun := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hle
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
      simp_all [nonValuationBoolProdFun, Prod.mk_le_mk, Bool.le_iff_imp]
  refine ⟨hm, rfl, HasBoundedVariation.of_monotone hm, ?_⟩
  intro hv
  have h := hv (true, false) (false, true)
  simp [nonValuationBoolProdFun] at h

end Witnesses

end BoundedVariationValuation

end BundledType

end PaperLib.Order
