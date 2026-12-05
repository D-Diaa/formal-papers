/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ReverseMathematics.HenkinHierarchy

import Mathlib.Tactic.Positivity

/-!
# Third-Order Comprehension, Coding, Range, and Uncountability Principles

This module formalizes third-order comprehension ($\mathsf{BOOT}$, $\mathsf{RANGE}$),
uncountability ($\mathsf{NIN}_{[0, 1]}$, $\mathsf{NBI}$), countable coding, range-existence,
range-inversion, and uniform finite-union enumeration ($\mathsf{cocode}_0$, $\mathsf{range}_0$,
$\mathsf{range}_0^{\mathrm{inv}}$, $\mathsf{cocode}_0^{\mathrm{cl}}$,
$\mathsf{range}_0^{\mathrm{cl}}$, $\mathsf{range}_0^{\mathrm{cl, inv}}$, $\mathsf{enum}$),
auxiliary real-sequence and Baire-combinator closures, Cantor's diagonal non-enumeration in
$\mathsf{RCA}_0^\omega$, equivalences over $\mathsf{RCA}_0^\omega$ and $\mathsf{ACA}_0^\omega$,
carrier completeness under $\mathsf{Z}_2^\Omega$, and separating counterhierarchies unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.Logic.ReverseMathematics.binaryPrefixNat`,
  `PaperLib.Logic.ReverseMathematics.realToCantor_binaryCantorToReal_of_forall_exists_false`,
  `PaperLib.Logic.ReverseMathematics.pos_iff_exists_cantorToSeq_realToCantor_eq_zero`,
  `PaperLib.Logic.ReverseMathematics.leastIndexRealFun`.
- `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.ModelsBOOT`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.ModelsRANGE`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.ModelsNIN`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.ModelsNBI`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.ModelsCocode0`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.ModelsRangeEx0`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.ModelsRange0`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.ModelsCocode0Closed`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.ModelsRangeEx0Closed`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.ModelsRange0Closed`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.RepresentsRealSetSeq`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.ModelsEnum`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.HasFloorSeqClosure`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.HasRealSeqClosure`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.HasBaireCombinatorClosure`.
- `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.IsRCA0Omega.modelsNBI`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.ModelsNIN.modelsNBI_of_leastIndexRealFun_mem`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.IsRCA0Omega.modelsNIN_of_modelsCocode0Closed`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.IsRCA0Omega.modelsNIN_of_modelsCocode0`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.IsRCA0Omega.modelsRANGE_of_modelsBOOT`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.IsACA0Omega.modelsBOOT_of_modelsRANGE`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.IsACA0Omega.modelsBOOT_iff_modelsRANGE`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.IsACA0Omega.modelsCocode0_iff_modelsRange0`,
  (and closed variant `modelsCocode0Closed_iff_modelsRange0Closed`),
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.IsACA0Omega.modelsCocode0_of_modelsBOOT`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.IsZ2BigOmega.realSeqs_eq_univ`.
- `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.zeroAtOneHierarchy`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.unitFractionHierarchy`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.shiftedUnitFractionHierarchy`.

## References

* D. Normann and S. Sanders, *On the mathematical and foundational significance of the uncountable*,
  Journal of Mathematical Logic **19** (2019), no. 1, 1950001,
  doi:10.1142/s0219061319500016.
* D. Normann and S. Sanders, *Open sets in computability theory and reverse mathematics*,
  Journal of Logic and Computation **30** (2020), no. 8, 1639--1679,
  doi:10.1093/logcom/exaa049.
* D. Normann and S. Sanders, *On the uncountability of $\mathbb{R}$*,
  Journal of Symbolic Logic **87** (2022), no. 4, 1474--1521,
  doi:10.1017/jsl.2022.27.

## Tags

reverse mathematics, Henkin hierarchy, third-order comprehension, uncountability, countable coding
-/

public section

namespace PaperLib.Logic.ReverseMathematics

open HenkinHierarchy (IsZ2BigOmega isZ2BigOmega_top omegaModel_eq_univ_of_seqs_eq_univ
  representsRealSet_of_realFuns_eq_univ)

section BinaryExpansionUniquenessAndPositivity

/-- Integer prefix numerator $\sum_{i < m} 2^{m - 1 - i} \mathbf{1}_{\alpha(i)}$ of $\alpha$. -/
@[expose] def binaryPrefixNat (α : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * binaryPrefixNat α m + if α m then 1 else 0

/-- Base case `binaryPrefixNat α 0 = 0`. -/
@[simp, grind =] theorem binaryPrefixNat_zero (α : ℕ → Bool) : binaryPrefixNat α 0 = 0 := rfl

/-- Recursive step for `binaryPrefixNat α (m + 1)`. -/
@[simp, grind =] theorem binaryPrefixNat_succ (α : ℕ → Bool) (m : ℕ) :
    binaryPrefixNat α (m + 1) = 2 * binaryPrefixNat α m + if α m then 1 else 0 := rfl

/-- The $m$-th partial dyadic sum of $\alpha$ equals `binaryPrefixNat α m / 2^m`. -/
theorem sum_binaryCantorToReal_eq_binaryPrefixNat (α : ℕ → Bool) :
    ∀ m : ℕ, (∑ n ∈ Finset.range m, (if α n then (1 : ℝ) else 0) / (2 : ℝ) ^ (n + 1)) =
      (binaryPrefixNat α m : ℝ) / (2 : ℝ) ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_binaryCantorToReal_eq_binaryPrefixNat α m, binaryPrefixNat_succ,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    cases α m <;> simp <;> ring

/-- Shifting a binary expansion by $2^m$ splits it into `binaryPrefixNat α m` plus the tail. -/
theorem binaryCantorToReal_mul_two_pow (α : ℕ → Bool) (m : ℕ) :
    (2 : ℝ) ^ m * MeasureTheory.binaryCantorToReal α =
      (binaryPrefixNat α m : ℝ) + MeasureTheory.binaryCantorToReal (fun j ↦ α (j + m)) := by
  have hsplit := ((summable_binaryCantorToReal_term α).sum_add_tsum_nat_add m).symm
  rw [sum_binaryCantorToReal_eq_binaryPrefixNat] at hsplit
  have htail : (∑' j : ℕ, (if α (j + m) then (1 : ℝ) else 0) / (2 : ℝ) ^ (j + m + 1)) =
      MeasureTheory.binaryCantorToReal (fun j ↦ α (j + m)) / (2 : ℝ) ^ m := by
    rw [binaryCantorToReal_eq_tsum, div_eq_mul_inv, ← tsum_mul_right]; congr 1; ext j
    rw [show j + m + 1 = (j + 1) + m by omega, pow_add]; ring
  have hm : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [binaryCantorToReal_eq_tsum, hsplit, htail]; field_simp

/-- Any Cantor sequence $\alpha$ with at least one `false` bit evaluates strictly below $1$. -/
theorem binaryCantorToReal_lt_one_of_exists_false {α : ℕ → Bool} {k : ℕ} (hk : α k = false) :
    MeasureTheory.binaryCantorToReal α < 1 := by
  have hsplit := ((summable_binaryCantorToReal_term α).sum_add_tsum_nat_add (k + 1)).symm
  have htrue :=
    ((summable_binaryCantorToReal_term (fun _ ↦ true)).sum_add_tsum_nat_add (k + 1)).symm
  rw [← binaryCantorToReal_eq_tsum] at hsplit
  rw [← binaryCantorToReal_eq_tsum, MeasureTheory.binaryCantorToReal_const_true] at htrue
  rw [Finset.sum_range_succ] at hsplit htrue
  have hsum_le : (∑ n ∈ Finset.range k, (if α n then (1 : ℝ) else 0) / (2 : ℝ) ^ (n + 1)) ≤
      ∑ n ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ (n + 1) :=
    Finset.sum_le_sum fun n _ ↦ by
      have h1 : (if α n then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      gcongr
  have htail_le : (∑' j : ℕ, (if α (j + (k + 1)) then (1 : ℝ) else 0) /
        (2 : ℝ) ^ (j + (k + 1) + 1)) ≤
      ∑' j : ℕ, (1 : ℝ) / (2 : ℝ) ^ (j + (k + 1) + 1) :=
    Summable.tsum_le_tsum
      (fun j ↦ by
        have h1 : (if α (j + (k + 1)) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        gcongr)
      ((summable_binaryCantorToReal_term α).comp_injective (add_left_injective (k + 1)))
      ((summable_binaryCantorToReal_term (fun _ ↦ true)).comp_injective
        (add_left_injective (k + 1)))
  have hk0 : (if α k then (1 : ℝ) else 0) / (2 : ℝ) ^ (k + 1) = 0 := by simp [hk]
  have hk_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1) := by positivity
  simp only [↓reduceIte] at htrue; linarith

/-- If $\alpha$ takes `false` infinitely often, $\beta(\iota_{\mathrm{bin}}(\alpha)) = \alpha$. -/
theorem realToCantor_binaryCantorToReal_of_forall_exists_false {α : ℕ → Bool}
    (hfalse : ∀ N : ℕ, ∃ k ≥ N, α k = false) :
    MeasureTheory.realToCantor (MeasureTheory.binaryCantorToReal α) = α := by
  have hy0 : 0 ≤ MeasureTheory.binaryCantorToReal α :=
    (MeasureTheory.binaryCantorToReal_mem_Icc α).1
  obtain ⟨k₀, -, hk₀⟩ := hfalse 0
  have hy1 : MeasureTheory.binaryCantorToReal α < 1 :=
    binaryCantorToReal_lt_one_of_exists_false hk₀
  ext n; rw [MeasureTheory.realToCantor_of_mem_Ico hy0 hy1 n]
  obtain ⟨k, hk, hαk⟩ := hfalse (n + 1)
  have hshift_false : (fun j ↦ α (j + (n + 1))) (k - (n + 1)) = false := by
    simpa [Nat.sub_add_cancel hk] using hαk
  have htail0 : 0 ≤ MeasureTheory.binaryCantorToReal (fun j ↦ α (j + (n + 1))) :=
    (MeasureTheory.binaryCantorToReal_mem_Icc _).1
  have htail1 : MeasureTheory.binaryCantorToReal (fun j ↦ α (j + (n + 1))) < 1 :=
    binaryCantorToReal_lt_one_of_exists_false hshift_false
  have hfl :
      ⌊(2 : ℝ) ^ (n + 1) * MeasureTheory.binaryCantorToReal α⌋₊ = binaryPrefixNat α (n + 1) := by
    rw [binaryCantorToReal_mul_two_pow, Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  rw [hfl, binaryPrefixNat_succ]; cases α n <;> simp

/-- A real number $r \in \mathbb{R}$ is strictly positive iff $\eta(\beta(r))$ has a zero entry. -/
theorem pos_iff_exists_cantorToSeq_realToCantor_eq_zero {r : ℝ} :
    0 < r ↔ ∃ j : ℕ, cantorToSeq (MeasureTheory.realToCantor r) j = 0 := by
  refine ⟨fun hr ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · rcases le_or_gt 1 r with hr1 | hr1
    · exact ⟨0, by simp [cantorToSeq_apply, MeasureTheory.realToCantor_of_one_le hr1]⟩
    · by_contra! hall
      have hfalse : MeasureTheory.realToCantor r = fun _ ↦ false := by
        ext j; specialize hall j
        cases h : MeasureTheory.realToCantor r j <;> simp [cantorToSeq_apply, h] at hall ⊢
      have heq := MeasureTheory.binaryCantorToReal_realToCantor (x := r) ⟨hr.le, hr1.le⟩
      rw [hfalse, MeasureTheory.binaryCantorToReal_const_false] at heq; linarith
  · by_contra! hr; simp [cantorToSeq_apply, MeasureTheory.realToCantor_of_nonpos hr] at hj

/-- Least-index real-to-natural map $\min\{n \in \mathbb{N} \mid x_n = y\}$, defaulting to $0$. -/
noncomputable def leastIndexRealFun (x : ℕ → ℝ) (y : ℝ) : ℕ := by
  classical exact if hex : ∃ n : ℕ, x n = y then Nat.find hex else 0

/-- When $y$ occurs in $x$, `leastIndexRealFun x y` returns a valid index witnessing `x n = y`. -/
theorem leastIndexRealFun_spec {x : ℕ → ℝ} {y : ℝ} (hex : ∃ n : ℕ, x n = y) :
    x (leastIndexRealFun x y) = y := by
  rw [leastIndexRealFun, dite_eq_left hex]; exact Nat.find_spec hex

/-- When $y$ does not occur in $x$, `leastIndexRealFun x y` defaults to $0$. -/
theorem leastIndexRealFun_eq_zero_of_forall_ne {x : ℕ → ℝ} {y : ℝ} (hall : ∀ n : ℕ, x n ≠ y) :
    leastIndexRealFun x y = 0 := by
  rw [leastIndexRealFun, dite_eq_right (not_exists.mpr hall)]

end BinaryExpansionUniquenessAndPositivity

section ThirdOrderPrinciplesAndClosures

namespace HenkinHierarchy

/-- Third-order comprehension principle $\mathsf{BOOT}$ on $\mathcal{M}$. -/
def ModelsBOOT (M : HenkinHierarchy) : Prop :=
  ∀ Y ∈ M.baireFuns2, ∃ X ∈ M.omegaModel, ∀ n : ℕ, n ∈ X ↔ ∃ f ∈ M.seqs, Y f n = 0

/-- Characterization of `ModelsBOOT`. -/
theorem modelsBOOT_iff {M : HenkinHierarchy} : ModelsBOOT M ↔
    ∀ Y ∈ M.baireFuns2, ∃ X ∈ M.omegaModel, ∀ n : ℕ, n ∈ X ↔ ∃ f ∈ M.seqs, Y f n = 0 := Iff.rfl

/-- Binary-sequence range existence principle $\mathsf{RANGE}$ on $\mathcal{M}$. -/
def ModelsRANGE (M : HenkinHierarchy) : Prop :=
  ∀ G ∈ M.baireFuns1, ∃ Z ∈ M.omegaModel,
    ∀ n : ℕ, n ∈ Z ↔ ∃ f ∈ M.seqs, (∀ k : ℕ, f k ≤ 1) ∧ G f = n

/-- Characterization of `ModelsRANGE`. -/
theorem modelsRANGE_iff {M : HenkinHierarchy} : ModelsRANGE M ↔ ∀ G ∈ M.baireFuns1,
    ∃ Z ∈ M.omegaModel, ∀ n : ℕ, n ∈ Z ↔ ∃ f ∈ M.seqs, (∀ k : ℕ, f k ≤ 1) ∧ G f = n := Iff.rfl

/-- Non-injection uncountability principle $\mathsf{NIN}_{[0, 1]}$ on $\mathcal{M}$. -/
def ModelsNIN (M : HenkinHierarchy) : Prop :=
  ¬ ∃ Y : ℝ → ℕ, (fun x : ℝ ↦ (Y x : ℝ)) ∈ M.realFuns ∧ Set.InjOn Y (Set.Icc 0 1 ∩ M.reals)

/-- Characterization of `ModelsNIN`. -/
theorem modelsNIN_iff {M : HenkinHierarchy} : ModelsNIN M ↔ ¬ ∃ Y : ℝ → ℕ,
    (fun x : ℝ ↦ (Y x : ℝ)) ∈ M.realFuns ∧ Set.InjOn Y (Set.Icc 0 1 ∩ M.reals) := Iff.rfl

/-- Non-enumeration uncountability principle $\mathsf{NBI}$ on $\mathcal{M}$. -/
def ModelsNBI (M : HenkinHierarchy) : Prop :=
  ∀ x ∈ M.realSeqs, ∃ y ∈ Set.Icc 0 1 ∩ M.reals, ∀ n : ℕ, x n ≠ y

/-- Characterization of `ModelsNBI`. -/
theorem modelsNBI_iff {M : HenkinHierarchy} :
    ModelsNBI M ↔ ∀ x ∈ M.realSeqs, ∃ y ∈ Set.Icc 0 1 ∩ M.reals, ∀ n : ℕ, x n ≠ y := Iff.rfl

/-- Countable coding principle $\mathsf{cocode}_0$ on represented subsets $A \subseteq [0, 1]$. -/
def ModelsCocode0 (M : HenkinHierarchy) : Prop :=
  ∀ A : Set ℝ, A ⊆ Set.Icc 0 1 → M.RepresentsRealSet A →
    ∀ Y : ℝ → ℕ, (fun x : ℝ ↦ (Y x : ℝ)) ∈ M.realFuns → Set.InjOn Y (A ∩ M.reals) →
      ∃ x ∈ M.realSeqs, ∀ a ∈ A ∩ M.reals, ∃ n : ℕ, x n = a

/-- Characterization of `ModelsCocode0`. -/
theorem modelsCocode0_iff {M : HenkinHierarchy} :
    ModelsCocode0 M ↔ ∀ A : Set ℝ, A ⊆ Set.Icc 0 1 → M.RepresentsRealSet A →
      ∀ Y : ℝ → ℕ, (fun x : ℝ ↦ (Y x : ℝ)) ∈ M.realFuns → Set.InjOn Y (A ∩ M.reals) →
        ∃ x ∈ M.realSeqs, ∀ a ∈ A ∩ M.reals, ∃ n : ℕ, x n = a := Iff.rfl

/-- Standard range-existence principle $\mathsf{range}_0$ on represented subsets
$A \subseteq [0, 1]$ (existence of the range set $Y(A \cap \mathcal{R}) \in \mathcal{M}_\omega$
without bundling an inverse real sequence). -/
def ModelsRangeEx0 (M : HenkinHierarchy) : Prop :=
  ∀ A : Set ℝ, A ⊆ Set.Icc 0 1 → M.RepresentsRealSet A →
    ∀ Y : ℝ → ℕ, (fun x : ℝ ↦ (Y x : ℝ)) ∈ M.realFuns → Set.InjOn Y (A ∩ M.reals) →
      ∃ X ∈ M.omegaModel, ∀ n : ℕ, n ∈ X ↔ ∃ a ∈ A ∩ M.reals, Y a = n

/-- Characterization of `ModelsRangeEx0`. -/
theorem modelsRangeEx0_iff {M : HenkinHierarchy} :
    ModelsRangeEx0 M ↔ ∀ A : Set ℝ, A ⊆ Set.Icc 0 1 → M.RepresentsRealSet A →
      ∀ Y : ℝ → ℕ, (fun x : ℝ ↦ (Y x : ℝ)) ∈ M.realFuns → Set.InjOn Y (A ∩ M.reals) →
        ∃ X ∈ M.omegaModel, ∀ n : ℕ, n ∈ X ↔ ∃ a ∈ A ∩ M.reals, Y a = n := Iff.rfl

/-- Combined range-and-inverse principle $\mathsf{range}_0^{\mathrm{inv}}$ on represented subsets
$A \subseteq [0, 1]$, bundling both the range $X \in \mathcal{M}_\omega$ of `ModelsRangeEx0` and
a right-inverse enumerating sequence $x \in \mathcal{R}_{\mathcal{M}}^{\mathbb{N}}$. -/
def ModelsRange0 (M : HenkinHierarchy) : Prop :=
  ∀ A : Set ℝ, A ⊆ Set.Icc 0 1 → M.RepresentsRealSet A →
    ∀ Y : ℝ → ℕ, (fun x : ℝ ↦ (Y x : ℝ)) ∈ M.realFuns → Set.InjOn Y (A ∩ M.reals) →
      ∃ X ∈ M.omegaModel, (∀ n : ℕ, n ∈ X ↔ ∃ a ∈ A ∩ M.reals, Y a = n) ∧
        ∃ x ∈ M.realSeqs, ∀ n ∈ X, x n ∈ A ∩ M.reals ∧ Y (x n) = n

/-- Characterization of `ModelsRange0`. -/
theorem modelsRange0_iff {M : HenkinHierarchy} :
    ModelsRange0 M ↔ ∀ A : Set ℝ, A ⊆ Set.Icc 0 1 → M.RepresentsRealSet A →
      ∀ Y : ℝ → ℕ, (fun x : ℝ ↦ (Y x : ℝ)) ∈ M.realFuns → Set.InjOn Y (A ∩ M.reals) →
        ∃ X ∈ M.omegaModel, (∀ n : ℕ, n ∈ X ↔ ∃ a ∈ A ∩ M.reals, Y a = n) ∧
          ∃ x ∈ M.realSeqs, ∀ n ∈ X, x n ∈ A ∩ M.reals ∧ Y (x n) = n := Iff.rfl

/-- Closed-set countable coding principle $\mathsf{cocode}_0^{\mathrm{cl}}$ on $\mathcal{M}$. -/
def ModelsCocode0Closed (M : HenkinHierarchy) : Prop :=
  ∀ C : Set ℝ, M.HasClosedSetCode C →
    ∀ Y : ℝ → ℕ, (fun x : ℝ ↦ (Y x : ℝ)) ∈ M.realFuns →
      Set.InjOn Y ((C ∩ Set.Icc 0 1) ∩ M.reals) →
        ∃ x ∈ M.realSeqs, ∀ a ∈ (C ∩ Set.Icc 0 1) ∩ M.reals, ∃ n : ℕ, x n = a

/-- Characterization of `ModelsCocode0Closed`. -/
theorem modelsCocode0Closed_iff {M : HenkinHierarchy} :
    ModelsCocode0Closed M ↔ ∀ C : Set ℝ, M.HasClosedSetCode C →
      ∀ Y : ℝ → ℕ, (fun x : ℝ ↦ (Y x : ℝ)) ∈ M.realFuns →
        Set.InjOn Y ((C ∩ Set.Icc 0 1) ∩ M.reals) →
          ∃ x ∈ M.realSeqs, ∀ a ∈ (C ∩ Set.Icc 0 1) ∩ M.reals, ∃ n : ℕ, x n = a := Iff.rfl

/-- Standard closed-set range-existence principle $\mathsf{range}_0^{\mathrm{cl}}$ on
$\mathcal{M}$ (without bundling an inverse real sequence). -/
def ModelsRangeEx0Closed (M : HenkinHierarchy) : Prop :=
  ∀ C : Set ℝ, M.HasClosedSetCode C →
    ∀ Y : ℝ → ℕ, (fun x : ℝ ↦ (Y x : ℝ)) ∈ M.realFuns →
      Set.InjOn Y ((C ∩ Set.Icc 0 1) ∩ M.reals) →
        ∃ X ∈ M.omegaModel, ∀ n : ℕ, n ∈ X ↔ ∃ a ∈ (C ∩ Set.Icc 0 1) ∩ M.reals, Y a = n

/-- Characterization of `ModelsRangeEx0Closed`. -/
theorem modelsRangeEx0Closed_iff {M : HenkinHierarchy} :
    ModelsRangeEx0Closed M ↔ ∀ C : Set ℝ, M.HasClosedSetCode C →
      ∀ Y : ℝ → ℕ, (fun x : ℝ ↦ (Y x : ℝ)) ∈ M.realFuns →
        Set.InjOn Y ((C ∩ Set.Icc 0 1) ∩ M.reals) →
          ∃ X ∈ M.omegaModel, ∀ n : ℕ, n ∈ X ↔ ∃ a ∈ (C ∩ Set.Icc 0 1) ∩ M.reals, Y a = n :=
  Iff.rfl

/-- Combined closed-set range-and-inverse principle $\mathsf{range}_0^{\mathrm{cl, inv}}$ on
$\mathcal{M}$, bundling both the range $X \in \mathcal{M}_\omega$ and a right-inverse real
sequence $x \in \mathcal{R}_{\mathcal{M}}^{\mathbb{N}}$. -/
def ModelsRange0Closed (M : HenkinHierarchy) : Prop :=
  ∀ C : Set ℝ, M.HasClosedSetCode C →
    ∀ Y : ℝ → ℕ, (fun x : ℝ ↦ (Y x : ℝ)) ∈ M.realFuns →
      Set.InjOn Y ((C ∩ Set.Icc 0 1) ∩ M.reals) →
        ∃ X ∈ M.omegaModel, (∀ n : ℕ, n ∈ X ↔ ∃ a ∈ (C ∩ Set.Icc 0 1) ∩ M.reals, Y a = n) ∧
          ∃ x ∈ M.realSeqs, ∀ n ∈ X, x n ∈ (C ∩ Set.Icc 0 1) ∩ M.reals ∧ Y (x n) = n

/-- Characterization of `ModelsRange0Closed`. -/
theorem modelsRange0Closed_iff {M : HenkinHierarchy} :
    ModelsRange0Closed M ↔ ∀ C : Set ℝ, M.HasClosedSetCode C →
      ∀ Y : ℝ → ℕ, (fun x : ℝ ↦ (Y x : ℝ)) ∈ M.realFuns →
        Set.InjOn Y ((C ∩ Set.Icc 0 1) ∩ M.reals) →
          ∃ X ∈ M.omegaModel, (∀ n : ℕ, n ∈ X ↔ ∃ a ∈ (C ∩ Set.Icc 0 1) ∩ M.reals, Y a = n) ∧
            ∃ x ∈ M.realSeqs, ∀ n ∈ X, x n ∈ (C ∩ Set.Icc 0 1) ∩ M.reals ∧ Y (x n) = n := Iff.rfl

/-- Uniform internal representation of a sequence $(A_n)_{n \in \mathbb{N}}$ of real subsets in
$\mathcal{M}$: each $A_n$ is represented in $\mathcal{M}$ and a single function
$F \in \mathcal{F}_{\mathcal{M}}$ encodes $\{(n, x) \mid x \in A_n\}$ via `cantorToIcc`. -/
def RepresentsRealSetSeq (M : HenkinHierarchy) (A : ℕ → Set ℝ) : Prop :=
  (∃ F ∈ M.realFuns, ∀ x : ℝ,
      ∃ α : ℕ → Bool, (∀ n : ℕ, α n = true ↔ x ∈ A n) ∧ F x = cantorToIcc α) ∧
    ∀ n : ℕ, M.RepresentsRealSet (A n)

/-- Characterization of `RepresentsRealSetSeq`. -/
theorem representsRealSetSeq_iff {M : HenkinHierarchy} {A : ℕ → Set ℝ} :
    RepresentsRealSetSeq M A ↔
      (∃ F ∈ M.realFuns, ∀ x : ℝ,
          ∃ α : ℕ → Bool, (∀ n : ℕ, α n = true ↔ x ∈ A n) ∧ F x = cantorToIcc α) ∧
        ∀ n : ℕ, M.RepresentsRealSet (A n) := Iff.rfl

/-- Extracts the single uniform encoding function $F \in \mathcal{F}_{\mathcal{M}}$. -/
theorem RepresentsRealSetSeq.exists_realFun {M : HenkinHierarchy} {A : ℕ → Set ℝ}
    (hA : RepresentsRealSetSeq M A) :
    ∃ F ∈ M.realFuns, ∀ x : ℝ,
      ∃ α : ℕ → Bool, (∀ n : ℕ, α n = true ↔ x ∈ A n) ∧ F x = cantorToIcc α := hA.1

/-- Extracts pointwise representation of each fiber $A_n$. -/
theorem RepresentsRealSetSeq.representsRealSet {M : HenkinHierarchy} {A : ℕ → Set ℝ}
    (hA : RepresentsRealSetSeq M A) (n : ℕ) : M.RepresentsRealSet (A n) := hA.2 n

/-- Uniform finite-union enumeration principle $\mathsf{enum}$ on $\mathcal{M}$. -/
def ModelsEnum (M : HenkinHierarchy) : Prop :=
  ∀ A : ℕ → Set ℝ, (∀ n : ℕ, (A n).Finite) → RepresentsRealSetSeq M A →
    ∃ x ∈ M.realSeqs, ∀ a ∈ (⋃ n : ℕ, A n) ∩ M.reals, ∃ m : ℕ, x m = a

/-- Characterization of `ModelsEnum`. -/
theorem modelsEnum_iff {M : HenkinHierarchy} : ModelsEnum M ↔ ∀ A : ℕ → Set ℝ,
    (∀ n : ℕ, (A n).Finite) → RepresentsRealSetSeq M A →
      ∃ x ∈ M.realSeqs, ∀ a ∈ (⋃ n, A n) ∩ M.reals, ∃ m, x m = a := Iff.rfl

/-- Floor-sequence closure: $(n \mapsto \lfloor u_n \rfloor_+) \in \mathcal{S}$. -/
def HasFloorSeqClosure (M : HenkinHierarchy) : Prop :=
  ∀ u ∈ M.realSeqs, (fun n : ℕ ↦ ⌊u n⌋₊) ∈ M.seqs

/-- Characterization of `HasFloorSeqClosure`. -/
theorem hasFloorSeqClosure_iff {M : HenkinHierarchy} :
    HasFloorSeqClosure M ↔ ∀ u ∈ M.realSeqs, (fun n : ℕ ↦ ⌊u n⌋₊) ∈ M.seqs := Iff.rfl

/-- Real-sequence closure: bundled binary evaluations, $u \pm v$, and `HasFloorSeqClosure`. -/
structure HasRealSeqClosure (M : HenkinHierarchy) : Prop where
  /-- Bundled binary evaluations of paired sequences belong to `M.realSeqs`. -/
  binary_mem : ∀ f ∈ M.seqs,
    (fun n : ℕ ↦
      MeasureTheory.binaryCantorToReal (seqToCantor (fun k : ℕ ↦ f (Nat.pair n k)))) ∈ M.realSeqs
  /-- Pointwise sums of sequences in `M.realSeqs` belong to `M.realSeqs`. -/
  add_mem : ∀ u ∈ M.realSeqs, ∀ v ∈ M.realSeqs, (fun n : ℕ ↦ u n + v n) ∈ M.realSeqs
  /-- Pointwise differences of sequences in `M.realSeqs` belong to `M.realSeqs`. -/
  sub_mem : ∀ u ∈ M.realSeqs, ∀ v ∈ M.realSeqs, (fun n : ℕ ↦ u n - v n) ∈ M.realSeqs
  /-- Natural-part floors of real sequences in `M.realSeqs` belong to `M.seqs`. -/
  hasFloorSeqClosure : HasFloorSeqClosure M

/-- Characterization of `HasRealSeqClosure`. -/
theorem hasRealSeqClosure_iff {M : HenkinHierarchy} :
    HasRealSeqClosure M ↔ (∀ f ∈ M.seqs,
        (fun n : ℕ ↦
          MeasureTheory.binaryCantorToReal (seqToCantor (fun k : ℕ ↦ f (Nat.pair n k)))) ∈
        M.realSeqs) ∧
      (∀ u ∈ M.realSeqs, ∀ v ∈ M.realSeqs,
        (fun n : ℕ ↦ u n + v n) ∈ M.realSeqs ∧ (fun n : ℕ ↦ u n - v n) ∈ M.realSeqs) ∧
      HasFloorSeqClosure M :=
  ⟨fun h ↦ ⟨h.binary_mem, fun u hu v hv ↦ ⟨h.add_mem u hu v hv, h.sub_mem u hu v hv⟩,
      h.hasFloorSeqClosure⟩,
    fun ⟨hb, had, hf⟩ ↦ ⟨hb, fun u hu v hv ↦ (had u hu v hv).1,
      fun u hu v hv ↦ (had u hu v hv).2, hf⟩⟩

/-- Type-$2$ Baire combinator closure on $\mathcal{B}_1$ and $\mathcal{B}_2$. -/
structure HasBaireCombinatorClosure (M : HenkinHierarchy) : Prop where
  /-- Constant unary Baire functionals belong to `M.baireFuns1`. -/
  const1_mem : ∀ c : ℕ, (fun _ : ℕ → ℕ ↦ c) ∈ M.baireFuns1
  /-- Constant binary Baire functionals belong to `M.baireFuns2`. -/
  const2_mem : ∀ c : ℕ, (fun (_ : ℕ → ℕ) (_ : ℕ) ↦ c) ∈ M.baireFuns2
  /-- The index projection `(f, n) ↦ n` belongs to `M.baireFuns2`. -/
  index_mem : (fun (_ : ℕ → ℕ) (n : ℕ) ↦ n) ∈ M.baireFuns2
  /-- Addition of unary Baire functionals belongs to `M.baireFuns1`. -/
  add1_mem : ∀ G₁ ∈ M.baireFuns1, ∀ G₂ ∈ M.baireFuns1, (fun f ↦ G₁ f + G₂ f) ∈ M.baireFuns1
  /-- Subtraction of unary Baire functionals belongs to `M.baireFuns1`. -/
  sub1_mem : ∀ G₁ ∈ M.baireFuns1, ∀ G₂ ∈ M.baireFuns1, (fun f ↦ G₁ f - G₂ f) ∈ M.baireFuns1
  /-- Multiplication of unary Baire functionals belongs to `M.baireFuns1`. -/
  mul1_mem : ∀ G₁ ∈ M.baireFuns1, ∀ G₂ ∈ M.baireFuns1, (fun f ↦ G₁ f * G₂ f) ∈ M.baireFuns1
  /-- Pointwise addition of binary Baire functionals belongs to `M.baireFuns2`. -/
  add2_mem : ∀ Y₁ ∈ M.baireFuns2, ∀ Y₂ ∈ M.baireFuns2,
    (fun f n ↦ Y₁ f n + Y₂ f n) ∈ M.baireFuns2
  /-- Pointwise subtraction of binary Baire functionals belongs to `M.baireFuns2`. -/
  sub2_mem : ∀ Y₁ ∈ M.baireFuns2, ∀ Y₂ ∈ M.baireFuns2,
    (fun f n ↦ Y₁ f n - Y₂ f n) ∈ M.baireFuns2
  /-- Binary input clamping `k ↦ min (f k) 1` preserves `M.baireFuns1`. -/
  clampBinary_mem : ∀ G ∈ M.baireFuns1, (fun f ↦ G (fun k ↦ min (f k) 1)) ∈ M.baireFuns1
  /-- Embedding `M.baireFuns1` into `M.baireFuns2` ignoring the index argument. -/
  constIndex2_mem : ∀ G ∈ M.baireFuns1, (fun (f : ℕ → ℕ) (_ : ℕ) ↦ G f) ∈ M.baireFuns2
  /-- Reparameterization of the index argument by internal sequences `s ∈ M.seqs`. -/
  reindex2_mem : ∀ Y ∈ M.baireFuns2, ∀ s ∈ M.seqs, (fun f n ↦ Y f (s n)) ∈ M.baireFuns2
  /-- Diagonal evaluation `f ↦ Y f (G f)` belongs to `M.baireFuns1`. -/
  evalAt1_mem : ∀ Y ∈ M.baireFuns2, ∀ G ∈ M.baireFuns1, (fun f ↦ Y f (G f)) ∈ M.baireFuns1
  /-- Composition `f ↦ E (Y f)` belongs to `M.baireFuns1`. -/
  comp1_mem : ∀ E ∈ M.baireFuns1, ∀ Y ∈ M.baireFuns2, (fun f ↦ E (Y f)) ∈ M.baireFuns1
  /-- Paired section composition `f k ↦ E (fun j ↦ Y f (Nat.pair k j))` in `M.baireFuns2`. -/
  sectionComp2_mem : ∀ E ∈ M.baireFuns1, ∀ Y ∈ M.baireFuns2,
    (fun f k ↦ E (fun j ↦ Y f (Nat.pair k j))) ∈ M.baireFuns2
  /-- Unbounded-minimization substitution `α n ↦ Y₁ (unbddMin (Y₂ α)) n` in `M.baireFuns2`. -/
  unbddMinComp2_mem : ∀ Y₁ ∈ M.baireFuns2, ∀ Y₂ ∈ M.baireFuns2,
    (fun α n ↦ Y₁ (unbddMin (Y₂ α)) n) ∈ M.baireFuns2
  /-- Binary-digit extraction of `F ∘ binaryCantorToReal ∘ seqToCantor` in `M.baireFuns2`. -/
  realFunCantor2_mem : ∀ F ∈ M.realFuns,
    (fun f k ↦ cantorToSeq
      (MeasureTheory.realToCantor (F (MeasureTheory.binaryCantorToReal (seqToCantor f)))) k) ∈
      M.baireFuns2
  /-- Floor of `F ∘ binaryCantorToReal ∘ seqToCantor` belongs to `M.baireFuns1`. -/
  realFunFloor1_mem : ∀ F ∈ M.realFuns,
    (fun f ↦ ⌊F (MeasureTheory.binaryCantorToReal (seqToCantor f))⌋₊) ∈ M.baireFuns1

/-- Characterization of `HasBaireCombinatorClosure`. -/
theorem hasBaireCombinatorClosure_iff {M : HenkinHierarchy} :
    HasBaireCombinatorClosure M ↔ (∀ c : ℕ, (fun _ : ℕ → ℕ ↦ c) ∈ M.baireFuns1) ∧
      (∀ c : ℕ, (fun (_ : ℕ → ℕ) (_ : ℕ) ↦ c) ∈ M.baireFuns2) ∧
      (fun (_ : ℕ → ℕ) (n : ℕ) ↦ n) ∈ M.baireFuns2 ∧
      (∀ G₁ ∈ M.baireFuns1, ∀ G₂ ∈ M.baireFuns1,
        (fun f ↦ G₁ f + G₂ f) ∈ M.baireFuns1 ∧ (fun f ↦ G₁ f - G₂ f) ∈ M.baireFuns1 ∧
          (fun f ↦ G₁ f * G₂ f) ∈ M.baireFuns1) ∧
      (∀ Y₁ ∈ M.baireFuns2, ∀ Y₂ ∈ M.baireFuns2,
        (fun f n ↦ Y₁ f n + Y₂ f n) ∈ M.baireFuns2 ∧ (fun f n ↦ Y₁ f n - Y₂ f n) ∈ M.baireFuns2) ∧
      (∀ G ∈ M.baireFuns1, (fun f ↦ G (fun k ↦ min (f k) 1)) ∈ M.baireFuns1) ∧
      (∀ G ∈ M.baireFuns1, (fun (f : ℕ → ℕ) (_ : ℕ) ↦ G f) ∈ M.baireFuns2) ∧
      (∀ Y ∈ M.baireFuns2, ∀ s ∈ M.seqs, (fun f n ↦ Y f (s n)) ∈ M.baireFuns2) ∧
      (∀ Y ∈ M.baireFuns2, ∀ G ∈ M.baireFuns1, (fun f ↦ Y f (G f)) ∈ M.baireFuns1) ∧
      (∀ E ∈ M.baireFuns1, ∀ Y ∈ M.baireFuns2,
        (fun f ↦ E (Y f)) ∈ M.baireFuns1 ∧
          (fun f k ↦ E (fun j ↦ Y f (Nat.pair k j))) ∈ M.baireFuns2) ∧
      (∀ Y₁ ∈ M.baireFuns2, ∀ Y₂ ∈ M.baireFuns2,
        (fun α n ↦ Y₁ (unbddMin (Y₂ α)) n) ∈ M.baireFuns2) ∧
      ∀ F ∈ M.realFuns,
        (fun f k ↦ cantorToSeq
            (MeasureTheory.realToCantor (F (MeasureTheory.binaryCantorToReal (seqToCantor f))))
            k) ∈ M.baireFuns2 ∧
          (fun f ↦ ⌊F (MeasureTheory.binaryCantorToReal (seqToCantor f))⌋₊) ∈
            M.baireFuns1 :=
  ⟨fun h ↦ ⟨h.const1_mem, h.const2_mem, h.index_mem,
      fun G₁ hG₁ G₂ hG₂ ↦ ⟨h.add1_mem G₁ hG₁ G₂ hG₂, h.sub1_mem G₁ hG₁ G₂ hG₂,
        h.mul1_mem G₁ hG₁ G₂ hG₂⟩,
      fun Y₁ hY₁ Y₂ hY₂ ↦ ⟨h.add2_mem Y₁ hY₁ Y₂ hY₂, h.sub2_mem Y₁ hY₁ Y₂ hY₂⟩,
      h.clampBinary_mem, h.constIndex2_mem, h.reindex2_mem, h.evalAt1_mem,
      fun E hE Y hY ↦ ⟨h.comp1_mem E hE Y hY, h.sectionComp2_mem E hE Y hY⟩,
      h.unbddMinComp2_mem,
      fun F hF ↦ ⟨h.realFunCantor2_mem F hF, h.realFunFloor1_mem F hF⟩⟩,
    fun ⟨hc1, hc2, hi, hop1, hop2, hcl, hci, hre, hev, hco, hun, hrf⟩ ↦
      ⟨hc1, hc2, hi,
        fun G₁ hG₁ G₂ hG₂ ↦ (hop1 G₁ hG₁ G₂ hG₂).1,
        fun G₁ hG₁ G₂ hG₂ ↦ (hop1 G₁ hG₁ G₂ hG₂).2.1,
        fun G₁ hG₁ G₂ hG₂ ↦ (hop1 G₁ hG₁ G₂ hG₂).2.2,
        fun Y₁ hY₁ Y₂ hY₂ ↦ (hop2 Y₁ hY₁ Y₂ hY₂).1,
        fun Y₁ hY₁ Y₂ hY₂ ↦ (hop2 Y₁ hY₁ Y₂ hY₂).2,
        hcl, hci, hre, hev,
        fun E hE Y hY ↦ (hco E hE Y hY).1,
        fun E hE Y hY ↦ (hco E hE Y hY).2,
        hun,
        fun F hF ↦ (hrf F hF).1,
        fun F hF ↦ (hrf F hF).2⟩⟩

end HenkinHierarchy

end ThirdOrderPrinciplesAndClosures

section CantorNonEnumerationAndNINBridges

namespace HenkinHierarchy

/-- **Cantor's diagonal non-enumeration**: `IsRCA0Omega` implies `ModelsNBI`. -/
theorem IsRCA0Omega.modelsNBI {M : HenkinHierarchy} (hM : M.IsRCA0Omega) : ModelsNBI M := by
  intro x hx
  rcases hM.hasSeqArithClosure with ⟨hid, _, _, harith⟩; have hc := hM.hasConstClosure.1
  have hdiv3 := hM.div_const_succ_mem 2; have hmod3 := hM.mod_const_succ_mem 2
  have hraw := hM.hasCantorBinaryClosure.2.2 x hx
  have hpair := (harith _ hdiv3 _ hid).2.2.2.2.2.1
  have hd : (fun m : ℕ ↦ cantorToSeq (MeasureTheory.realToCantor (x (m / 3))) m) ∈ M.seqs := by
    simpa [Function.comp_def] using (harith _ hraw _ hpair).2.2.2.2.1
  have hind2 := (harith _ hmod3 _ (hc 2)).2.2.2.2.2.2
  have hind1 := (harith _ hmod3 _ (hc 1)).2.2.2.2.2.2
  have hflip := (harith _ hind1 _ ((harith _ (hc 1) _ hd).2.1)).2.2.1
  let g : ℕ → ℕ := fun m ↦ (if m % 3 = 2 then 1 else 0) +
    (if m % 3 = 1 then 1 else 0) * (1 - cantorToSeq (MeasureTheory.realToCantor (x (m / 3))) m)
  have hg : g ∈ M.seqs := (harith _ hind2 _ hflip).1
  let y : ℝ := MeasureTheory.binaryCantorToReal (seqToCantor g)
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 ∩ M.reals :=
    ⟨MeasureTheory.binaryCantorToReal_mem_Icc _, (hM.hasCantorBinaryClosure.1 g hg).1⟩
  have hfalse : ∀ N : ℕ, ∃ k ≥ N, seqToCantor g k = false := fun N ↦
    ⟨3 * N + 2, by omega, by simp [seqToCantor_apply, g, show (3 * N + 2) % 3 = 2 by omega]⟩
  have hrc : MeasureTheory.realToCantor y = seqToCantor g :=
    realToCantor_binaryCantorToReal_of_forall_exists_false hfalse
  refine ⟨y, hy_mem, fun n hxn ↦ ?_⟩
  have hbit := congrFun (congrArg MeasureTheory.realToCantor hxn ▸ hrc.symm) (3 * n + 1)
  have hdiv : (3 * n + 1) / 3 = n := by omega
  have hmod1 : (3 * n + 1) % 3 = 1 := by omega
  cases hb : MeasureTheory.realToCantor (x n) (3 * n + 1) <;>
    simp [seqToCantor_apply, g, hmod1, hdiv, cantorToSeq_apply, hb] at hbit

/-- Least-index real-function closure bridges `ModelsNIN` to `ModelsNBI`. -/
theorem ModelsNIN.modelsNBI_of_leastIndexRealFun_mem {M : HenkinHierarchy} (hNIN : ModelsNIN M)
    (hidx : ∀ x ∈ M.realSeqs, (fun y : ℝ ↦ (leastIndexRealFun x y : ℝ)) ∈ M.realFuns) :
    ModelsNBI M := by
  intro x hx; by_contra! hall
  refine hNIN ⟨leastIndexRealFun x, hidx x hx, fun a ha b hb hab ↦ ?_⟩
  rw [← leastIndexRealFun_spec (hall a ha), ← leastIndexRealFun_spec (hall b hb), hab]

/-- If `M.realFuns = Set.univ`, then `ModelsNIN` implies `ModelsNBI`. -/
theorem ModelsNIN.modelsNBI_of_realFuns_eq_univ {M : HenkinHierarchy} (hNIN : ModelsNIN M)
    (hF : M.realFuns = Set.univ) : ModelsNBI M :=
  hNIN.modelsNBI_of_leastIndexRealFun_mem fun _ _ ↦ hF ▸ Set.mem_univ _

/-- Over $\mathsf{RCA}_0^\omega$, `ModelsCocode0Closed` implies `ModelsNIN`. -/
theorem IsRCA0Omega.modelsNIN_of_modelsCocode0Closed {M : HenkinHierarchy} (hM : M.IsRCA0Omega)
    (hcocode : ModelsCocode0Closed M) : ModelsNIN M := by
  rintro ⟨Y, hYF, hYinj⟩
  have h1 : (1 : ℝ) ∈ M.reals := by simpa using hM.hasRealRingClosure.1 1
  have h2 : (2 : ℝ) ∈ M.reals := by simpa using hM.hasRealRingClosure.1 2
  have hC : M.HasClosedSetCode (Set.Ioo (1 : ℝ) 2)ᶜ := hM.hasClosedSetCode_compl_Ioo h1 h2
  have hCIcc : (Set.Ioo (1 : ℝ) 2)ᶜ ∩ Set.Icc 0 1 = Set.Icc 0 1 :=
    Set.inter_eq_right.mpr fun _ hz ⟨hgt, _⟩ ↦ not_lt_of_ge hz.2 hgt
  obtain ⟨x, hx, henum⟩ := hcocode _ hC Y hYF (hCIcc.symm ▸ hYinj)
  rw [hCIcc] at henum
  obtain ⟨y, hy, hne⟩ := IsRCA0Omega.modelsNBI hM x hx
  obtain ⟨n, hn⟩ := henum y hy; exact hne n hn

/-- Over $\mathsf{RCA}_0^\omega$, `ModelsCocode0` implies `ModelsNIN`. -/
theorem IsRCA0Omega.modelsNIN_of_modelsCocode0 {M : HenkinHierarchy} (hM : M.IsRCA0Omega)
    (hcocode : ModelsCocode0 M) : ModelsNIN M := by
  rintro ⟨Y, hYF, hYinj⟩
  obtain ⟨x₀, hx₀, henum₀⟩ := hcocode (Set.Ioo 0 1) Set.Ioo_subset_Icc_self
    hM.representsRealSet_Ioo_zero_one Y hYF
    (hYinj.mono (Set.inter_subset_inter_left _ Set.Ioo_subset_Icc_self))
  rcases hM.hasSeqArithClosure with ⟨hid, _, _, harith⟩
  have hsub2 : (fun n : ℕ ↦ n - 2) ∈ M.seqs := (harith _ hid _ (hM.hasConstClosure.1 2)).2.1
  have hx₁ : (fun n : ℕ ↦ x₀ (n - 2)) ∈ M.realSeqs := hM.hasRealSeqEvalClosure.2 x₀ hx₀ _ hsub2
  have h0 : (0 : ℝ) ∈ M.reals := by simpa using hM.hasRealRingClosure.1 0
  have h1 : (1 : ℝ) ∈ M.reals := by simpa using hM.hasRealRingClosure.1 1
  let x := Function.update (Function.update (fun n : ℕ ↦ x₀ (n - 2)) 0 0) 1 1
  have hx : x ∈ M.realSeqs :=
    hM.hasPrimRecMuClosure.2.2.2.2 _ (hM.hasPrimRecMuClosure.2.2.2.2 _ hx₁ 0 0 h0) 1 1 h1
  obtain ⟨y, ⟨⟨hy0, hy1⟩, hyR⟩, hne⟩ := IsRCA0Omega.modelsNBI hM x hx
  rcases eq_or_lt_of_le hy0 with rfl | hy0'
  · exact hne 0 (by simp [x])
  · rcases eq_or_lt_of_le hy1 with rfl | hy1'
    · exact hne 1 (by simp [x])
    · obtain ⟨m, hm⟩ := henum₀ y ⟨⟨hy0', hy1'⟩, hyR⟩
      exact hne (m + 2) (by simp [x, hm])

/-- If uniformly represented finite sets cover $[0, 1] \cap \mathcal{R}$, `ModelsNBI` refutes
`ModelsEnum`. -/
theorem ModelsNBI.not_modelsEnum_of_cover {M : HenkinHierarchy} (hNBI : ModelsNBI M)
    {A : ℕ → Set ℝ} (hfin : ∀ n : ℕ, (A n).Finite) (hrep : RepresentsRealSetSeq M A)
    (hcov : Set.Icc 0 1 ∩ M.reals ⊆ ⋃ n : ℕ, A n) : ¬ ModelsEnum M := by
  intro henum; obtain ⟨x, hx, hx_enum⟩ := henum A hfin hrep
  obtain ⟨y, hy, hne⟩ := hNBI x hx
  obtain ⟨m, hm⟩ := hx_enum y ⟨hcov hy, hy.2⟩; exact hne m hm

end HenkinHierarchy

end CantorNonEnumerationAndNINBridges

section PrincipleEquivalences

namespace HenkinHierarchy

/-- Over `IsRCA0Omega` and `HasBaireCombinatorClosure`, `ModelsBOOT` implies `ModelsRANGE`. -/
theorem IsRCA0Omega.modelsRANGE_of_modelsBOOT {M : HenkinHierarchy} (hM : M.IsRCA0Omega)
    (hB : HasBaireCombinatorClosure M) (hBOOT : ModelsBOOT M) : ModelsRANGE M := by
  intro G hG
  have hGc2 := hB.constIndex2_mem _ (hB.clampBinary_mem G hG)
  have hn2 := hB.index_mem
  have hY := hB.add2_mem _ (hB.sub2_mem _ hGc2 _ hn2) _ (hB.sub2_mem _ hn2 _ hGc2)
  obtain ⟨Z, hZ, hZ_spec⟩ := hBOOT _ hY
  refine ⟨Z, hZ, fun n ↦ ⟨fun hn ↦ ?_, fun ⟨f, hf, hle, hGf⟩ ↦ ?_⟩⟩
  · obtain ⟨f, hf, h0⟩ := (hZ_spec n).mp hn
    have hf' : (fun k ↦ min (f k) 1) ∈ M.seqs :=
      (hM.hasSeqArithClosure.2.2.2 _ hf _ (hM.hasConstClosure.1 1)).2.2.2.1
    exact ⟨fun k ↦ min (f k) 1, hf', fun _ ↦ Nat.min_le_right _ _, by omega⟩
  · refine (hZ_spec n).mpr ⟨f, hf, ?_⟩
    rw [show (fun k ↦ min (f k) 1) = f from funext fun k ↦ min_eq_left (hle k), hGf]; omega

/-- Over `IsACA0Omega` and `HasBaireCombinatorClosure`, `ModelsRANGE` implies `ModelsBOOT`. -/
theorem IsACA0Omega.modelsBOOT_of_modelsRANGE {M : HenkinHierarchy} (hACA : M.IsACA0Omega)
    (hB : HasBaireCombinatorClosure M) (hRANGE : ModelsRANGE M) : ModelsBOOT M := by
  intro Y hYM; obtain ⟨E, hEM, hE⟩ := hACA.2.2.1
  rcases hACA.1.hasSeqArithClosure with ⟨_, hu1, hu2, harith⟩
  have hc := hACA.1.hasConstClosure.1
  have hs₀ : (fun p : ℕ ↦ Nat.pair 0 p.unpair.2) ∈ M.seqs :=
    (harith _ (hc 0) _ hu2).2.2.2.2.2.1
  have hs_pair : (fun p : ℕ ↦ Nat.pair (p.unpair.1 + 1) p.unpair.2) ∈ M.seqs :=
    (harith _ ((harith _ hu1 _ (hc 1)).1) _ hu2).2.2.2.2.2.1
  have heval := hACA.1.hasBaireEvalClosure.2.1
  have hc1_1 := hB.const1_mem 1; have hc0_1 := hB.const1_mem 0; have hc1_2 := hB.const2_mem 1
  have hY₀ := hB.sub2_mem _ hc1_2 _ (hB.reindex2_mem _ heval _ hs₀)
  have hY_pair := hB.sub2_mem _ hc1_2 _ (hB.reindex2_mem _ heval _ hs_pair)
  have hY_in := hB.sectionComp2_mem E hEM _ hY_pair
  have ht₁ := hB.comp1_mem E hEM _ (hB.sub2_mem _ hc1_2 _ hY_in)
  have hG_nat := hB.evalAt1_mem _ (hB.unbddMinComp2_mem _ heval _ hY₀) _ hc0_1
  have hG_val := hB.evalAt1_mem _ (hB.unbddMinComp2_mem _ hYM _ hY_pair) _ hG_nat
  have hG := hB.mul1_mem _ (hB.mul1_mem _ (hB.add1_mem _ hG_nat _ hc1_1) _ ht₁) _
    (hB.sub1_mem _ hc1_1 _ hG_val)
  obtain ⟨Z, hZ, hZ_spec⟩ := hRANGE _ hG
  let X : Set ℕ := {n : ℕ | n + 1 ∈ Z}
  have hX : X ∈ M.omegaModel :=
    hACA.2.1.mem_of_arith1 hZ (.mem 0 (.succ (.var 0))) fun _ ↦ by simp [X]
  refine ⟨X, hX, fun n ↦ ⟨fun hn ↦ ?_, fun ⟨f, hf, hYf⟩ ↦ ?_⟩⟩
  · obtain ⟨α, hαM, -, hGα⟩ := (hZ_spec (n + 1)).mp hn
    change (decodePairNat α + 1) *
      E (fun k ↦ 1 - E (fun j ↦ 1 - α (Nat.pair ((Nat.pair k j).unpair.1 + 1)
        (Nat.pair k j).unpair.2))) *
      (1 - Y (decodePairSeq α) (decodePairNat α)) = n + 1 at hGα
    simp only [Nat.unpair_pair] at hGα
    have hE1 : ∀ k, E (fun j ↦ 1 - α (Nat.pair (k + 1) j)) ≤ 1 := fun _ ↦ hE.apply_le_one _
    have ht1_le : E (fun k ↦ 1 - E (fun j ↦ 1 - α (Nat.pair (k + 1) j))) ≤ 1 := hE.apply_le_one _
    have ht1_eq : E (fun k ↦ 1 - E (fun j ↦ 1 - α (Nat.pair (k + 1) j))) = 1 := by
      rcases (by omega : E (fun k ↦ 1 - E (fun j ↦ 1 - α (Nat.pair (k + 1) j))) = 0 ∨
        E (fun k ↦ 1 - E (fun j ↦ 1 - α (Nat.pair (k + 1) j))) = 1) with h0 | h1
      · rw [h0] at hGα; simp at hGα
      · exact h1
    have hval_sub : 1 - Y (decodePairSeq α) (decodePairNat α) = 1 := by
      rcases (by omega : 1 - Y (decodePairSeq α) (decodePairNat α) = 0 ∨
        1 - Y (decodePairSeq α) (decodePairNat α) = 1) with h0 | h1
      · rw [h0] at hGα; simp at hGα
      · exact h1
    rw [ht1_eq, hval_sub, mul_one, mul_one] at hGα
    have hnat : decodePairNat α = n := by omega
    have hY0 : Y (decodePairSeq α) n = 0 := by rw [← hnat]; omega
    have htot : ∀ k : ℕ, ∃ m : ℕ,
        (fun p : ℕ ↦ 1 - α (Nat.pair (p.unpair.1 + 1) p.unpair.2)) (Nat.pair k m) = 0 := by
      intro k; have hk := (hE.apply_eq_one_iff _).mp ht1_eq k
      have hEk0 : E (fun j ↦ 1 - α (Nat.pair (k + 1) j)) = 0 := by have := hE1 k; omega
      simpa only [Nat.unpair_pair] using (hE.apply_eq_zero_iff _).mp hEk0
    have hh_mem : (fun p : ℕ ↦ 1 - α (Nat.pair (p.unpair.1 + 1) p.unpair.2)) ∈ M.seqs :=
      (harith _ (hc 1) _ ((harith _ hαM _ hs_pair).2.2.2.2.1)).2.1
    exact ⟨decodePairSeq α, hACA.2.2.2 _ hh_mem htot, hY0⟩
  · refine (hZ_spec (n + 1)).mpr ⟨encodeSeqNatPair f n, hACA.1.encodeSeqNatPair_mem hf n,
      encodeSeqNatPair_le_one f n, ?_⟩
    let α := encodeSeqNatPair f n
    change (decodePairNat α + 1) *
      E (fun k ↦ 1 - E (fun j ↦ 1 - α (Nat.pair ((Nat.pair k j).unpair.1 + 1)
        (Nat.pair k j).unpair.2))) *
      (1 - Y (decodePairSeq α) (decodePairNat α)) = n + 1
    simp only [α, Nat.unpair_pair, decodePairNat_encodeSeqNatPair, decodePairSeq_encodeSeqNatPair,
      hYf, Nat.sub_zero, mul_one]
    have ht1 : E (fun k ↦ 1 - E (fun j ↦ 1 - encodeSeqNatPair f n (Nat.pair (k + 1) j))) = 1 := by
      rw [hE.apply_eq_one_iff]; intro k
      have h0 : E (fun j ↦ 1 - encodeSeqNatPair f n (Nat.pair (k + 1) j)) = 0 :=
        (hE.apply_eq_zero_iff _).mpr ⟨f k, by simp⟩
      rw [h0]; omega
    rw [ht1, mul_one]

/-- Over `IsACA0Omega` and `HasBaireCombinatorClosure`, `ModelsBOOT ↔ ModelsRANGE`. -/
theorem IsACA0Omega.modelsBOOT_iff_modelsRANGE {M : HenkinHierarchy} (hACA : M.IsACA0Omega)
    (hB : HasBaireCombinatorClosure M) : ModelsBOOT M ↔ ModelsRANGE M :=
  ⟨IsRCA0Omega.modelsRANGE_of_modelsBOOT hACA.1 hB, IsACA0Omega.modelsBOOT_of_modelsRANGE hACA hB⟩

/-- In every hierarchy, `ModelsRange0` implies `ModelsRangeEx0`. -/
theorem ModelsRange0.modelsRangeEx0 {M : HenkinHierarchy} (hrange : ModelsRange0 M) :
    ModelsRangeEx0 M := fun A hAIcc hArep Y hYF hYinj ↦
  let ⟨X, hX, hX_spec, _⟩ := hrange A hAIcc hArep Y hYF hYinj
  ⟨X, hX, hX_spec⟩

/-- In every hierarchy, `ModelsRange0Closed` implies `ModelsRangeEx0Closed`. -/
theorem ModelsRange0Closed.modelsRangeEx0Closed {M : HenkinHierarchy}
    (hrange : ModelsRange0Closed M) : ModelsRangeEx0Closed M := fun C hC Y hYF hYinj ↦
  let ⟨X, hX, hX_spec, _⟩ := hrange C hC Y hYF hYinj
  ⟨X, hX, hX_spec⟩

/-- In every hierarchy, `ModelsRange0` implies `ModelsCocode0`. -/
theorem ModelsRange0.modelsCocode0 {M : HenkinHierarchy} (hrange : ModelsRange0 M) :
    ModelsCocode0 M := by
  intro A hAIcc hArep Y hYF hYinj
  obtain ⟨X, -, hX, x, hx, hx_spec⟩ := hrange A hAIcc hArep Y hYF hYinj
  exact ⟨x, hx, fun a ha ↦ ⟨Y a, hYinj (hx_spec (Y a) ((hX (Y a)).mpr ⟨a, ha, rfl⟩)).1 ha
    (hx_spec (Y a) ((hX (Y a)).mpr ⟨a, ha, rfl⟩)).2⟩⟩

/-- In every hierarchy, `ModelsRange0Closed` implies `ModelsCocode0Closed`. -/
theorem ModelsRange0Closed.modelsCocode0Closed {M : HenkinHierarchy}
    (hrange : ModelsRange0Closed M) : ModelsCocode0Closed M := by
  intro C hC Y hYF hYinj
  obtain ⟨X, -, hX, x, hx, hx_spec⟩ := hrange C hC Y hYF hYinj
  exact ⟨x, hx, fun a ha ↦ ⟨Y a, hYinj (hx_spec (Y a) ((hX (Y a)).mpr ⟨a, ha, rfl⟩)).1 ha
    (hx_spec (Y a) ((hX (Y a)).mpr ⟨a, ha, rfl⟩)).2⟩⟩

/-- Under closed-interval representation, `ModelsCocode0` implies `ModelsCocode0Closed`. -/
theorem ModelsCocode0.modelsCocode0Closed_of_representsRealSet {M} (hcocode : ModelsCocode0 M)
    (hrep : ∀ C, M.HasClosedSetCode C → M.RepresentsRealSet (C ∩ Set.Icc 0 1)) :
    ModelsCocode0Closed M :=
  fun C hC Y hYF hYinj ↦ hcocode (C ∩ Set.Icc 0 1) Set.inter_subset_right (hrep C hC) Y hYF hYinj

/-- Under closed-interval representation, `ModelsRangeEx0` implies `ModelsRangeEx0Closed`. -/
theorem ModelsRangeEx0.modelsRangeEx0Closed_of_representsRealSet {M}
    (hrange : ModelsRangeEx0 M)
    (hrep : ∀ C, M.HasClosedSetCode C → M.RepresentsRealSet (C ∩ Set.Icc 0 1)) :
    ModelsRangeEx0Closed M :=
  fun C hC Y hYF hYinj ↦ hrange (C ∩ Set.Icc 0 1) Set.inter_subset_right (hrep C hC) Y hYF hYinj

/-- Under closed-interval representation, `ModelsRange0` implies `ModelsRange0Closed`. -/
theorem ModelsRange0.modelsRange0Closed_of_representsRealSet {M} (hrange : ModelsRange0 M)
    (hrep : ∀ C, M.HasClosedSetCode C → M.RepresentsRealSet (C ∩ Set.Icc 0 1)) :
    ModelsRange0Closed M :=
  fun C hC Y hYF hYinj ↦ hrange (C ∩ Set.Icc 0 1) Set.inter_subset_right (hrep C hC) Y hYF hYinj

/-- Over `IsACA0Omega`, $\{n \mid 0 < w_n\} \in \mathcal{M}_2(\mathcal{M})$ for `w ∈ M.realSeqs`. -/
theorem IsACA0Omega.posSet_mem_omegaModel {M : HenkinHierarchy} (hACA : M.IsACA0Omega)
    {w : ℕ → ℝ} (hw : w ∈ M.realSeqs) : {n : ℕ | 0 < w n} ∈ M.omegaModel := by
  have hd := hACA.1.hasCantorBinaryClosure.2.2 w hw
  rcases hACA.1.hasSeqArithClosure with ⟨_, _, _, harith⟩
  have hD :
      {p : ℕ | cantorToSeq (MeasureTheory.realToCantor (w p.unpair.1)) p.unpair.2 = 0} ∈
        M.omegaModel :=
    ⟨fun p ↦ if cantorToSeq (MeasureTheory.realToCantor (w p.unpair.1)) p.unpair.2 = 0 then 1
        else 0,
      (harith _ hd _ (hACA.1.hasConstClosure.1 0)).2.2.2.2.2.2,
      fun p ↦ by
        rw [Set.mem_ofPred_eq]; dsimp only
        by_cases h : cantorToSeq (MeasureTheory.realToCantor (w p.unpair.1)) p.unpair.2 = 0
        · rw [ite_eq_left h]; exact iff_of_true h rfl
        · rw [ite_eq_right h]; exact iff_of_false h Nat.zero_ne_one⟩
  refine hACA.2.1.mem_of_arith1 hD (.ex (.mem 0 (.pair (.var 1) (.var 0)))) fun n ↦ ?_
  simp only [Set.mem_ofPred_eq, ArithFormula.holds_ex, ArithFormula.holds_mem,
    ArithTerm.eval_pair, ArithTerm.eval_var, Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero,
    Nat.unpair_pair]
  exact pos_iff_exists_cantorToSeq_realToCantor_eq_zero

/-- Abstract range-inversion engine over `IsACA0Omega` and `HasFloorSeqClosure`. -/
theorem IsACA0Omega.exists_omegaModel_and_inv_of_enum {M : HenkinHierarchy} (hACA : M.IsACA0Omega)
    (hF : HasFloorSeqClosure M) {B : Set ℝ} {Y : ℝ → ℕ}
    (hYF : (fun x : ℝ ↦ (Y x : ℝ)) ∈ M.realFuns) {u : ℕ → ℝ} (hu : u ∈ M.realSeqs)
    (henum : ∀ a ∈ B ∩ M.reals, ∃ m : ℕ, u m = a)
    (hP : {m : ℕ | u m ∈ B} ∈ M.omegaModel) :
    ∃ X ∈ M.omegaModel, (∀ n : ℕ, n ∈ X ↔ ∃ a ∈ B ∩ M.reals, Y a = n) ∧
      ∃ x ∈ M.realSeqs, ∀ n ∈ X, x n ∈ B ∩ M.reals ∧ Y (x n) = n := by
  rcases hACA.1.hasSeqArithClosure with ⟨_, hu1, hu2, harith⟩
  have hc := hACA.1.hasConstClosure.1
  have hySeq_mem : (fun m : ℕ ↦ Y (u m)) ∈ M.seqs := by
    simpa [Function.comp_def] using hF _ (hACA.1.hasRealFunClosure.2.1 _ hYF u hu)
  have hy_u2 := (harith _ hySeq_mem _ hu2).2.2.2.2.1
  have hG : {p : ℕ | Y (u p.unpair.1) = p.unpair.2} ∈ M.omegaModel :=
    ⟨fun p ↦ if Y (u (p.unpair.1)) = p.unpair.2 then 1 else 0,
      (harith _ ((harith _ hySeq_mem _ hu1).2.2.2.2.1) _ hu2).2.2.2.2.2.2,
      fun p ↦ by simp only [Set.mem_ofPred_eq]; split_ifs with h <;> simp [h]⟩
  let X : Set ℕ := {n : ℕ | ∃ a ∈ B ∩ M.reals, Y a = n}
  have hX_iff : ∀ n : ℕ, n ∈ X ↔ ∃ m : ℕ, u m ∈ B ∧ Y (u m) = n := fun n ↦
    ⟨fun ⟨a, ha, hYa⟩ ↦ let ⟨m, hm⟩ := henum a ha; ⟨m, hm ▸ ha.1, hm ▸ hYa⟩,
      fun ⟨m, hmB, hYm⟩ ↦ ⟨u m, ⟨hmB, hACA.1.hasRealSeqEvalClosure.1 u hu m⟩, hYm⟩⟩
  have hX_mem : X ∈ M.omegaModel := by
    refine hACA.2.1.mem_of_arith2 hP hG
      (.ex (.and (.mem 0 (.var 0)) (.mem 1 (.pair (.var 0) (.var 1))))) fun n ↦ ?_
    simp only [hX_iff, Set.mem_ofPred_eq, ArithFormula.holds_ex, ArithFormula.holds_and,
      ArithFormula.holds_mem, ArithTerm.eval_var, ArithTerm.eval_pair, Fin.cons_zero,
      Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.unpair_pair]
  refine ⟨X, hX_mem, fun _ ↦ Iff.rfl, ?_⟩
  by_cases hX_ne : X.Nonempty
  · obtain ⟨n₀, hn₀⟩ := hX_ne; obtain ⟨m₀, -, -⟩ := (hX_iff n₀).mp hn₀
    obtain ⟨χX, hχXM, hχX⟩ := hX_mem; obtain ⟨χP, hχPM, hχP⟩ := hP
    have hiX := (harith _ ((harith _ hχXM _ hu1).2.2.2.2.1) _ (hc 1)).2.2.2.2.2.2
    have hiP := (harith _ ((harith _ hχPM _ hu2).2.2.2.2.1) _ (hc 1)).2.2.2.2.2.2
    have hdiffY := (harith _ ((harith _ hy_u2 _ hu1).2.1) _ ((harith _ hu1 _ hy_u2).2.1)).1
    have hnotM0 := (harith _ (hc 1) _ ((harith _ hu2 _ (hc m₀)).2.2.2.2.2.2)).2.1
    let h_search : ℕ → ℕ := fun p ↦
      (if χX p.unpair.1 = 1 then 1 else 0) *
        ((1 - if χP p.unpair.2 = 1 then 1 else 0) +
          ((Y (u p.unpair.2) - p.unpair.1) + (p.unpair.1 - Y (u p.unpair.2)))) +
      (1 - if χX p.unpair.1 = 1 then 1 else 0) * (1 - if p.unpair.2 = m₀ then 1 else 0)
    have hh_mem : h_search ∈ M.seqs := (harith _
      ((harith _ hiX _ ((harith _ ((harith _ (hc 1) _ hiP).2.1) _ hdiffY).1)).2.2.1) _
      ((harith _ ((harith _ (hc 1) _ hiX).2.1) _ hnotM0).2.2.1)).1
    have htot : ∀ n : ℕ, ∃ m : ℕ, h_search (Nat.pair n m) = 0 := fun n ↦ by
      by_cases hn : n ∈ X
      · obtain ⟨m, hmB, hYm⟩ := (hX_iff n).mp hn
        exact ⟨m, by simp [h_search, (hχX n).mp hn, (hχP m).mp hmB, hYm]⟩
      · exact ⟨m₀, by simp [h_search, mt (hχX n).mpr hn]⟩
    let idx : ℕ → ℕ := unbddMin h_search
    have hidx : idx ∈ M.seqs := hACA.2.2.2 h_search hh_mem htot
    refine ⟨u ∘ idx, hACA.1.hasRealSeqEvalClosure.2 u hu idx hidx, fun n hn ↦ ?_⟩
    have hspec : (if χX (Nat.pair n (idx n)).unpair.1 = 1 then 1 else 0) *
        ((1 - if χP (Nat.pair n (idx n)).unpair.2 = 1 then 1 else 0) +
          ((Y (u (Nat.pair n (idx n)).unpair.2) - (Nat.pair n (idx n)).unpair.1) +
            ((Nat.pair n (idx n)).unpair.1 - Y (u (Nat.pair n (idx n)).unpair.2)))) +
      (1 - if χX (Nat.pair n (idx n)).unpair.1 = 1 then 1 else 0) *
        (1 - if (Nat.pair n (idx n)).unpair.2 = m₀ then 1 else 0) = 0 := unbddMin_spec (htot n)
    rw [Nat.unpair_pair, (hχX n).mp hn] at hspec
    simp only [↓reduceIte, one_mul, Nat.sub_self, zero_mul, add_zero] at hspec
    have hcP1 : χP (idx n) = 1 := by by_contra hne; rw [ite_eq_right hne] at hspec; omega
    exact ⟨⟨(hχP (idx n)).mpr hcP1, hACA.1.hasRealSeqEvalClosure.1 u hu (idx n)⟩, by
      dsimp only [Function.comp_apply]; omega⟩
  · exact ⟨u, hu, fun n hn ↦ False.elim (hX_ne ⟨n, hn⟩)⟩

/-- Over `IsACA0Omega` and `HasFloorSeqClosure`, `ModelsCocode0` implies `ModelsRange0`. -/
theorem IsACA0Omega.modelsRange0_of_modelsCocode0 {M : HenkinHierarchy} (hACA : M.IsACA0Omega)
    (hF : HasFloorSeqClosure M) (hcocode : ModelsCocode0 M) : ModelsRange0 M := by
  intro A hAIcc ⟨FA, hFA, hFA_spec⟩ Y hYF hYinj
  obtain ⟨u, hu, henum⟩ := hcocode A hAIcc ⟨FA, hFA, hFA_spec⟩ Y hYF hYinj
  have hFAu : (FA ∘ u) ∈ M.realSeqs := hACA.1.hasRealFunClosure.2.1 FA hFA u hu
  have heq : {m : ℕ | 0 < (FA ∘ u) m} = {m : ℕ | u m ∈ A} := by
    ext m; exact (hFA_spec (u m)).2.symm
  have hP : {m : ℕ | u m ∈ A} ∈ M.omegaModel := heq ▸ IsACA0Omega.posSet_mem_omegaModel hACA hFAu
  exact IsACA0Omega.exists_omegaModel_and_inv_of_enum hACA hF hYF hu henum hP

/-- Over `IsACA0Omega` and `HasFloorSeqClosure`, `ModelsCocode0` implies `ModelsRangeEx0`. -/
theorem IsACA0Omega.modelsRangeEx0_of_modelsCocode0 {M : HenkinHierarchy} (hACA : M.IsACA0Omega)
    (hF : HasFloorSeqClosure M) (hcocode : ModelsCocode0 M) : ModelsRangeEx0 M :=
  (IsACA0Omega.modelsRange0_of_modelsCocode0 hACA hF hcocode).modelsRangeEx0

/-- Over `IsACA0Omega` and `HasFloorSeqClosure`, `ModelsCocode0 ↔ ModelsRange0`. -/
theorem IsACA0Omega.modelsCocode0_iff_modelsRange0 {M : HenkinHierarchy} (hACA : M.IsACA0Omega)
    (hF : HasFloorSeqClosure M) : ModelsCocode0 M ↔ ModelsRange0 M :=
  ⟨IsACA0Omega.modelsRange0_of_modelsCocode0 hACA hF, ModelsRange0.modelsCocode0⟩

/-- Over `IsACA0Omega` + `HasRealSeqClosure`, `ModelsCocode0Closed → ModelsRange0Closed`. -/
theorem IsACA0Omega.modelsRange0Closed_of_modelsCocode0Closed {M : HenkinHierarchy}
    (hACA : M.IsACA0Omega) (hRS : HasRealSeqClosure M) (hcocode : ModelsCocode0Closed M) :
    ModelsRange0Closed M := by
  intro C ⟨a, ha, b, hb, hCeq⟩ Y hYF hYinj
  obtain ⟨u, hu, henum⟩ := hcocode C ⟨a, ha, b, hb, hCeq⟩ Y hYF hYinj
  rcases hACA.1.hasSeqArithClosure with ⟨_, hu1, hu2, _⟩
  have h0R : (0 : ℝ) ∈ M.reals := by simpa using hACA.1.hasRealRingClosure.1 0
  have h1R : (1 : ℝ) ∈ M.reals := by simpa using hACA.1.hasRealRingClosure.1 1
  have hu_p1 := hACA.1.hasRealSeqEvalClosure.2 u hu _ hu1
  have ha_p2 := hACA.1.hasRealSeqEvalClosure.2 a ha _ hu2
  have hb_p2 := hACA.1.hasRealSeqEvalClosure.2 b hb _ hu2
  have hP_neg := IsACA0Omega.posSet_mem_omegaModel hACA
    (hRS.sub_mem _ (hACA.1.hasConstClosure.2 0 h0R) u hu)
  have hP_gt1 := IsACA0Omega.posSet_mem_omegaModel hACA
    (hRS.sub_mem u hu _ (hACA.1.hasConstClosure.2 1 h1R))
  have hP_ab := hACA.2.1.inter_mem
    (IsACA0Omega.posSet_mem_omegaModel hACA (hRS.sub_mem _ hu_p1 _ ha_p2))
    (IsACA0Omega.posSet_mem_omegaModel hACA (hRS.sub_mem _ hb_p2 _ hu_p1))
  have hP_Icc := hACA.2.1.inter_mem (hACA.2.1.compl_mem hP_neg) (hACA.2.1.compl_mem hP_gt1)
  have hP : {m : ℕ | u m ∈ C ∩ Set.Icc 0 1} ∈ M.omegaModel := by
    refine hACA.2.1.mem_of_arith2 hP_Icc hP_ab
      (.and (.mem 0 (.var 0)) (.all (.not (.mem 1 (.pair (.var 1) (.var 0)))))) fun m ↦ ?_
    simp only [Set.mem_ofPred_eq, ArithFormula.holds_and, ArithFormula.holds_all,
      ArithFormula.holds_not, ArithFormula.holds_mem, ArithTerm.eval_var, ArithTerm.eval_pair,
      Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_inter_iff,
      Set.mem_compl_iff, Nat.unpair_pair, Function.comp_apply]
    have hC_iff : u m ∈ C ↔ ∀ k : ℕ, ¬ (0 < u m - a k ∧ 0 < b k - u m) := by
      rw [← compl_compl C, Set.mem_compl_iff, hCeq, Set.mem_iUnion, not_exists]
      exact forall_congr' fun _ ↦ not_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨sub_pos.mpr h1, sub_pos.mpr h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨sub_pos.mp h1, sub_pos.mp h2⟩⟩
    have hIcc_iff : u m ∈ Set.Icc 0 1 ↔ ¬ 0 < 0 - u m ∧ ¬ 0 < u m - 1 :=
      ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩
    exact ⟨fun ⟨hmC, hmI⟩ ↦ ⟨hIcc_iff.mp hmI, hC_iff.mp hmC⟩,
      fun ⟨hmI, hmC⟩ ↦ ⟨hC_iff.mpr hmC, hIcc_iff.mpr hmI⟩⟩
  exact IsACA0Omega.exists_omegaModel_and_inv_of_enum hACA hRS.hasFloorSeqClosure hYF hu henum hP

/-- Over `IsACA0Omega` + `HasRealSeqClosure`, `ModelsCocode0Closed` implies
`ModelsRangeEx0Closed`. -/
theorem IsACA0Omega.modelsRangeEx0Closed_of_modelsCocode0Closed {M : HenkinHierarchy}
    (hACA : M.IsACA0Omega) (hRS : HasRealSeqClosure M) (hcocode : ModelsCocode0Closed M) :
    ModelsRangeEx0Closed M :=
  (IsACA0Omega.modelsRange0Closed_of_modelsCocode0Closed hACA hRS hcocode).modelsRangeEx0Closed

/-- Over `IsACA0Omega` and `HasRealSeqClosure`, `ModelsCocode0Closed ↔ ModelsRange0Closed`. -/
theorem IsACA0Omega.modelsCocode0Closed_iff_modelsRange0Closed {M : HenkinHierarchy}
    (hACA : M.IsACA0Omega) (hRS : HasRealSeqClosure M) :
    ModelsCocode0Closed M ↔ ModelsRange0Closed M :=
  ⟨IsACA0Omega.modelsRange0Closed_of_modelsCocode0Closed hACA hRS,
    ModelsRange0Closed.modelsCocode0Closed⟩

/-- Over `IsACA0Omega` + closures, `ModelsBOOT` implies `ModelsCocode0`. -/
theorem IsACA0Omega.modelsCocode0_of_modelsBOOT {M : HenkinHierarchy} (hACA : M.IsACA0Omega)
    (hRS : HasRealSeqClosure M) (hB : HasBaireCombinatorClosure M) (hBOOT : ModelsBOOT M) :
    ModelsCocode0 M := by
  intro A hAIcc ⟨FA, hFA, hFA_spec⟩ Y hYF hYinj
  obtain ⟨E, hEM, hE⟩ := hACA.2.2.1
  have h0R : (0 : ℝ) ∈ M.reals := by simpa using hACA.1.hasRealRingClosure.1 0
  have h2R : (2 : ℝ) ∈ M.reals := by simpa using hACA.1.hasRealRingClosure.1 2
  have hFIcc : (fun x : ℝ ↦ max 0 (min (x - 0) (2 - x))) ∈ M.realFuns :=
    hACA.1.hasRealFunClosure.2.2.1 0 h0R 2 h2R
  have hFIcc_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, max 0 (min (t - 0) (2 - t)) = t := fun t ⟨ht0, ht1⟩ ↦ by
    rw [sub_zero, min_eq_left (by linarith), max_eq_right ht0]
  have hYA := hB.realFunCantor2_mem FA hFA
  have hGA := hB.constIndex2_mem _ (hB.comp1_mem E hEM _ hYA)
  have hGY := hB.constIndex2_mem _ (hB.realFunFloor1_mem _ hYF)
  have hp1 := hB.reindex2_mem _ hB.index_mem _ hACA.1.hasSeqArithClosure.2.1
  have hdiffY := hB.add2_mem _ (hB.sub2_mem _ hGY _ hp1) _ (hB.sub2_mem _ hp1 _ hGY)
  have hYbit := hB.reindex2_mem _ (hB.realFunCantor2_mem _ hFIcc) _
    hACA.1.hasSeqArithClosure.2.2.1
  have hYboot := hB.add2_mem _ (hB.add2_mem _ hGA _ hdiffY) _ hYbit
  obtain ⟨W, ⟨χ, hχM, hχ⟩, hW_spec⟩ := hBOOT _ hYboot
  rcases hACA.1.hasSeqArithClosure with ⟨_, _, _, harith⟩; have hc := hACA.1.hasConstClosure.1
  let hW : ℕ → ℕ := fun p ↦ 1 - if χ p = 1 then 1 else 0
  have hhW : hW ∈ M.seqs := (harith _ (hc 1) _ ((harith _ hχM _ (hc 1)).2.2.2.2.2.2)).2.1
  refine ⟨_, hRS.binary_mem hW hhW, fun a ha ↦ ⟨Y a, ?_⟩⟩
  have haIcc : a ∈ Set.Icc (0 : ℝ) 1 := hAIcc ha.1
  have hseq_eq :
      seqToCantor (fun k : ℕ ↦ hW (Nat.pair (Y a) k)) = MeasureTheory.realToCantor a := by
    ext k
    have hmemW : Nat.pair (Y a) k ∈ W ↔ MeasureTheory.realToCantor a k = true := by
      rw [hW_spec]; constructor
      · rintro ⟨f, hfM, h0⟩
        have hyf_Icc : MeasureTheory.binaryCantorToReal (seqToCantor f) ∈ Set.Icc (0 : ℝ) 1 :=
          MeasureTheory.binaryCantorToReal_mem_Icc _
        simp only [hFIcc_eq _ hyf_Icc, Nat.floor_natCast, Nat.unpair_pair] at h0
        have hGA0 : E (fun j ↦ cantorToSeq (MeasureTheory.realToCantor
            (FA (MeasureTheory.binaryCantorToReal (seqToCantor f)))) j) = 0 := by omega
        have hyfA : MeasureTheory.binaryCantorToReal (seqToCantor f) ∈ A := (hFA_spec _).2.mpr
          (pos_iff_exists_cantorToSeq_realToCantor_eq_zero.mpr
            ((hE.apply_eq_zero_iff _).mp hGA0))
        have hyfR := (hACA.1.hasCantorBinaryClosure.1 f hfM).1
        have heq_a : MeasureTheory.binaryCantorToReal (seqToCantor f) = a :=
          hYinj ⟨hyfA, hyfR⟩ ha (by omega)
        have hbit0 : cantorToSeq (MeasureTheory.realToCantor a) k = 0 := by rw [← heq_a]; omega
        cases hrc : MeasureTheory.realToCantor a k <;> simp [cantorToSeq_apply, hrc] at hbit0 ⊢
      · intro hrc
        refine ⟨cantorToSeq (MeasureTheory.realToCantor a),
          hACA.1.hasCantorBinaryClosure.2.1 a ⟨haIcc, ha.2⟩, ?_⟩
        simp only [seqToCantor_cantorToSeq, MeasureTheory.binaryCantorToReal_realToCantor haIcc,
          hFIcc_eq a haIcc, Nat.floor_natCast, Nat.unpair_pair, Nat.sub_self, add_zero]
        have hGA0 : E (fun j ↦ cantorToSeq (MeasureTheory.realToCantor (FA a)) j) = 0 :=
          (hE.apply_eq_zero_iff _).mpr
            (pos_iff_exists_cantorToSeq_realToCantor_eq_zero.mp ((hFA_spec a).2.mp ha.1))
        rw [hGA0, zero_add, cantorToSeq_apply, ite_eq_left hrc]
    have hhW0 : hW (Nat.pair (Y a) k) = 0 ↔ χ (Nat.pair (Y a) k) = 1 := by
      dsimp only [hW]; split_ifs with h <;> simp [h]
    rw [seqToCantor_apply]
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (hhW0.trans ((hχ _).symm.trans hmemW)))
  rw [hseq_eq, MeasureTheory.binaryCantorToReal_realToCantor haIcc]

/-- Over `IsACA0Omega` + closures, `ModelsBOOT` implies `ModelsRange0`. -/
theorem IsACA0Omega.modelsRange0_of_modelsBOOT {M : HenkinHierarchy} (hACA : M.IsACA0Omega)
    (hRS : HasRealSeqClosure M) (hB : HasBaireCombinatorClosure M) (hBOOT : ModelsBOOT M) :
    ModelsRange0 M :=
  IsACA0Omega.modelsRange0_of_modelsCocode0 hACA hRS.hasFloorSeqClosure
    (IsACA0Omega.modelsCocode0_of_modelsBOOT hACA hRS hB hBOOT)

/-- Over `IsACA0Omega` + closures, `ModelsBOOT` implies `ModelsRangeEx0`. -/
theorem IsACA0Omega.modelsRangeEx0_of_modelsBOOT {M : HenkinHierarchy} (hACA : M.IsACA0Omega)
    (hRS : HasRealSeqClosure M) (hB : HasBaireCombinatorClosure M) (hBOOT : ModelsBOOT M) :
    ModelsRangeEx0 M :=
  (IsACA0Omega.modelsRange0_of_modelsBOOT hACA hRS hB hBOOT).modelsRangeEx0

/-- Over `IsACA0Omega`, `HasRealSeqClosure`, `HasBaireCombinatorClosure`, and `ModelsQFAC01`,
standard range-existence `ModelsRangeEx0` upgrades to full range-and-inverse `ModelsRange0`. -/
theorem IsACA0Omega.modelsRange0_of_modelsRangeEx0 {M : HenkinHierarchy} (hACA : M.IsACA0Omega)
    (hRS : HasRealSeqClosure M) (hB : HasBaireCombinatorClosure M) (hAC : M.ModelsQFAC01)
    (hrange : ModelsRangeEx0 M) : ModelsRange0 M := by
  intro A hAIcc ⟨FA, hFA, hFA_spec⟩ Y hYF hYinj
  obtain ⟨X, hXM, hX_spec⟩ := hrange A hAIcc ⟨FA, hFA, hFA_spec⟩ Y hYF hYinj
  obtain ⟨E, hEM, hE⟩ := hACA.2.2.1
  obtain ⟨χ, hχM, hχ⟩ := hXM
  rcases hACA.1.hasSeqArithClosure with ⟨_, hu1, hu2, harith⟩
  have hc := hACA.1.hasConstClosure.1
  have hnotχ : (fun n : ℕ ↦ 1 - if χ n = 1 then 1 else 0) ∈ M.seqs :=
    (harith _ (hc 1) _ ((harith _ hχM _ (hc 1)).2.2.2.2.2.2)).2.1
  have hYA := hB.realFunCantor2_mem FA hFA
  have hGA := hB.constIndex2_mem _ (hB.comp1_mem E hEM _ hYA)
  have hGY := hB.constIndex2_mem _ (hB.realFunFloor1_mem _ hYF)
  have hn2 := hB.index_mem
  have hdiffY := hB.add2_mem _ (hB.sub2_mem _ hGY _ hn2) _ (hB.sub2_mem _ hn2 _ hGY)
  have hZ := hB.reindex2_mem _ (hB.add2_mem _ hGA _ hdiffY) _ hu1
  have hE_test := hB.sectionComp2_mem E hEM _ hZ
  have hχ_off := hB.reindex2_mem _ hn2 _ hnotχ
  have hY₂ := hB.sub2_mem _ hE_test _ hχ_off
  have htot : ∀ n : ℕ, ∃ f ∈ M.seqs,
      E (fun _ : ℕ ↦ E (fun j ↦ cantorToSeq
          (MeasureTheory.realToCantor (FA (MeasureTheory.binaryCantorToReal (seqToCantor f)))) j) +
        ((Y (MeasureTheory.binaryCantorToReal (seqToCantor f)) - n) +
          (n - Y (MeasureTheory.binaryCantorToReal (seqToCantor f))))) -
      (1 - if χ n = 1 then 1 else 0) = 0 := by
    intro n
    by_cases hnX : n ∈ X
    · obtain ⟨a, ha, rfl⟩ := (hX_spec n).mp hnX
      have haIcc : a ∈ Set.Icc (0 : ℝ) 1 := hAIcc ha.1
      refine ⟨cantorToSeq (MeasureTheory.realToCantor a),
        hACA.1.hasCantorBinaryClosure.2.1 a ⟨haIcc, ha.2⟩, ?_⟩
      simp only [seqToCantor_cantorToSeq, MeasureTheory.binaryCantorToReal_realToCantor haIcc,
        Nat.sub_self, add_zero]
      have hGA0 : E (fun j ↦ cantorToSeq (MeasureTheory.realToCantor (FA a)) j) = 0 :=
        (hE.apply_eq_zero_iff _).mpr
          (pos_iff_exists_cantorToSeq_realToCantor_eq_zero.mp ((hFA_spec a).2.mp ha.1))
      have hE0 : E (fun _ : ℕ ↦ 0) = 0 := (hE.apply_eq_zero_iff _).mpr ⟨0, rfl⟩
      rw [hGA0, hE0, (hχ (Y a)).mp hnX]; simp
    · refine ⟨fun _ ↦ 0, hc 0, ?_⟩
      have hnot1 : χ n ≠ 1 := mt (hχ n).mpr hnX
      have hE1 : E (fun _ : ℕ ↦ E (fun j ↦ cantorToSeq (MeasureTheory.realToCantor
          (FA (MeasureTheory.binaryCantorToReal (seqToCantor fun _ ↦ 0)))) j) +
        ((Y (MeasureTheory.binaryCantorToReal (seqToCantor fun _ ↦ 0)) - n) +
          (n - Y (MeasureTheory.binaryCantorToReal (seqToCantor fun _ ↦ 0))))) ≤ 1 :=
        hE.apply_le_one _
      rw [ite_eq_right hnot1, Nat.sub_zero]; omega
  obtain ⟨Φ, hΦ_mem, hΦ_pair, hΦ_spec⟩ := hAC _ hY₂ (by simpa [Nat.unpair_pair] using htot)
  refine ⟨X, ⟨χ, hχM, hχ⟩, hX_spec, _, hRS.binary_mem _ hΦ_pair, fun n hnX ↦ ?_⟩
  have hspec := hΦ_spec n
  simp only [Nat.unpair_pair, Nat.floor_natCast] at hspec
  rw [(hχ n).mp hnX, ite_eq_left rfl, Nat.sub_self, Nat.sub_zero] at hspec
  obtain ⟨_, hZ0⟩ := (hE.apply_eq_zero_iff _).mp hspec
  have hGA0 : E (fun j ↦ cantorToSeq (MeasureTheory.realToCantor
      (FA (MeasureTheory.binaryCantorToReal (seqToCantor (Φ n))))) j) = 0 := by omega
  have hxA : MeasureTheory.binaryCantorToReal (seqToCantor (Φ n)) ∈ A := (hFA_spec _).2.mpr
    (pos_iff_exists_cantorToSeq_realToCantor_eq_zero.mpr ((hE.apply_eq_zero_iff _).mp hGA0))
  have hxR := (hACA.1.hasCantorBinaryClosure.1 (Φ n) (hΦ_mem n)).1
  have hYn : Y (MeasureTheory.binaryCantorToReal (seqToCantor (Φ n))) = n := by omega
  simpa only [Nat.unpair_pair] using ⟨⟨hxA, hxR⟩, hYn⟩

/-- Over `IsACA0Omega`, `HasRealSeqClosure`, `HasBaireCombinatorClosure`, and `ModelsQFAC01`,
standard range-existence `ModelsRangeEx0` implies `ModelsCocode0`. -/
theorem IsACA0Omega.modelsCocode0_of_modelsRangeEx0 {M : HenkinHierarchy} (hACA : M.IsACA0Omega)
    (hRS : HasRealSeqClosure M) (hB : HasBaireCombinatorClosure M) (hAC : M.ModelsQFAC01)
    (hrange : ModelsRangeEx0 M) : ModelsCocode0 M :=
  (IsACA0Omega.modelsRange0_of_modelsRangeEx0 hACA hRS hB hAC hrange).modelsCocode0

end HenkinHierarchy

end PrincipleEquivalences

section CarrierCompletenessAndCountermodels

namespace HenkinHierarchy

/-- If `M.seqs = Set.univ`, then `ModelsBOOT M`. -/
theorem modelsBOOT_of_seqs_eq_univ {M : HenkinHierarchy} (hS : M.seqs = Set.univ) :
    ModelsBOOT M :=
  fun Y _ ↦ ⟨{n : ℕ | ∃ f ∈ M.seqs, Y f n = 0},
    omegaModel_eq_univ_of_seqs_eq_univ hS ▸ Set.mem_univ _, fun _ ↦ Iff.rfl⟩

/-- If `M.seqs = Set.univ`, then `ModelsRANGE M`. -/
theorem modelsRANGE_of_seqs_eq_univ {M : HenkinHierarchy} (hS : M.seqs = Set.univ) :
    ModelsRANGE M :=
  fun G _ ↦ ⟨{n : ℕ | ∃ f ∈ M.seqs, (∀ k : ℕ, f k ≤ 1) ∧ G f = n},
    omegaModel_eq_univ_of_seqs_eq_univ hS ▸ Set.mem_univ _, fun _ ↦ Iff.rfl⟩

/-- If `M.reals = Set.univ`, then `ModelsNIN M`. -/
theorem modelsNIN_of_reals_eq_univ {M : HenkinHierarchy} (hR : M.reals = Set.univ) :
    ModelsNIN M := by
  rintro ⟨Y, -, hYinj⟩; rw [hR, Set.inter_univ] at hYinj
  exact not_isRMCountable_Icc_zero_one ⟨Y, hYinj⟩

/-- If `M.reals = Set.univ`, then `ModelsNBI M`. -/
theorem modelsNBI_of_reals_eq_univ {M : HenkinHierarchy} (hR : M.reals = Set.univ) :
    ModelsNBI M := by
  intro x _; obtain ⟨y, hy, hne⟩ := exists_mem_Icc_zero_one_notMem_range x
  exact ⟨y, ⟨hy, hR ▸ Set.mem_univ y⟩, hne⟩

/-- If `M.realSeqs = Set.univ`, then `ModelsCocode0 M`. -/
theorem modelsCocode0_of_realSeqs_eq_univ {M : HenkinHierarchy} (hU : M.realSeqs = Set.univ) :
    ModelsCocode0 M := by
  intro A _ _ Y _ hYinj; obtain ⟨x, hx⟩ := IsRMCountable.isRMEnumerable ⟨Y, hYinj⟩
  exact ⟨x, hU ▸ Set.mem_univ x, hx⟩

/-- If `M.realSeqs = Set.univ`, then `ModelsCocode0Closed M`. -/
theorem modelsCocode0Closed_of_realSeqs_eq_univ {M : HenkinHierarchy}
    (hU : M.realSeqs = Set.univ) : ModelsCocode0Closed M := by
  intro C _ Y _ hYinj; obtain ⟨x, hx⟩ := IsRMCountable.isRMEnumerable ⟨Y, hYinj⟩
  exact ⟨x, hU ▸ Set.mem_univ x, hx⟩

/-- If `M.realSeqs = Set.univ`, then `ModelsEnum M`. -/
theorem modelsEnum_of_realSeqs_eq_univ {M : HenkinHierarchy} (hU : M.realSeqs = Set.univ) :
    ModelsEnum M := by
  intro A hfin _; obtain ⟨x, hx⟩ := isRMEnumerable_iUnion fun n ↦ (hfin n).isRMEnumerable
  exact ⟨x, hU ▸ Set.mem_univ x, fun a ⟨ha, _⟩ ↦ hx a ha⟩

/-- If `M.seqs = Set.univ`, then standard range-existence `ModelsRangeEx0 M` holds. -/
theorem modelsRangeEx0_of_seqs_eq_univ {M : HenkinHierarchy} (hS : M.seqs = Set.univ) :
    ModelsRangeEx0 M := fun _ _ _ Y _ _ ↦
  ⟨{n : ℕ | ∃ a ∈ _ ∩ M.reals, Y a = n},
    omegaModel_eq_univ_of_seqs_eq_univ hS ▸ Set.mem_univ _, fun _ ↦ Iff.rfl⟩

/-- If `M.seqs = Set.univ`, then closed-set range-existence `ModelsRangeEx0Closed M` holds. -/
theorem modelsRangeEx0Closed_of_seqs_eq_univ {M : HenkinHierarchy} (hS : M.seqs = Set.univ) :
    ModelsRangeEx0Closed M := fun C _ Y _ _ ↦
  ⟨{n : ℕ | ∃ a ∈ (C ∩ Set.Icc 0 1) ∩ M.reals, Y a = n},
    omegaModel_eq_univ_of_seqs_eq_univ hS ▸ Set.mem_univ _, fun _ ↦ Iff.rfl⟩

/-- If `M.seqs = Set.univ` and `M.realSeqs = Set.univ`, then `ModelsRange0 M`. -/
theorem modelsRange0_of_seqs_realSeqs_eq_univ {M : HenkinHierarchy}
    (hS : M.seqs = Set.univ) (hU : M.realSeqs = Set.univ) : ModelsRange0 M := by
  classical
  intro A _ _ Y _ _
  let X : Set ℕ := {n : ℕ | ∃ a ∈ A ∩ M.reals, Y a = n}
  refine ⟨X, omegaModel_eq_univ_of_seqs_eq_univ hS ▸ Set.mem_univ X, fun _ ↦ Iff.rfl,
    fun n ↦ if hn : n ∈ X then Classical.choose hn else 0, hU ▸ Set.mem_univ _, fun n hn ↦ ?_⟩
  simpa only [hn, ↓reduceDIte] using Classical.choose_spec hn

/-- If `M.seqs = Set.univ` and `M.realSeqs = Set.univ`, then `ModelsRange0Closed M`. -/
theorem modelsRange0Closed_of_seqs_realSeqs_eq_univ {M : HenkinHierarchy}
    (hS : M.seqs = Set.univ) (hU : M.realSeqs = Set.univ) : ModelsRange0Closed M := by
  classical
  intro C _ Y _ _
  let X : Set ℕ := {n : ℕ | ∃ a ∈ (C ∩ Set.Icc 0 1) ∩ M.reals, Y a = n}
  refine ⟨X, omegaModel_eq_univ_of_seqs_eq_univ hS ▸ Set.mem_univ X, fun _ ↦ Iff.rfl,
    fun n ↦ if hn : n ∈ X then Classical.choose hn else 0, hU ▸ Set.mem_univ _, fun n hn ↦ ?_⟩
  simpa only [hn, ↓reduceDIte] using Classical.choose_spec hn

namespace IsZ2BigOmega

/-- Any $\mathsf{Z}_2^\Omega$ hierarchy models $\mathsf{BOOT}$. -/
theorem modelsBOOT {M} (hZ : IsZ2BigOmega M) : ModelsBOOT M :=
  modelsBOOT_of_seqs_eq_univ hZ.seqs_eq_univ

/-- Any $\mathsf{Z}_2^\Omega$ hierarchy models $\mathsf{RANGE}$. -/
theorem modelsRANGE {M} (hZ : IsZ2BigOmega M) : ModelsRANGE M :=
  modelsRANGE_of_seqs_eq_univ hZ.seqs_eq_univ

/-- Any $\mathsf{Z}_2^\Omega$ hierarchy models $\mathsf{NIN}_{[0, 1]}$. -/
theorem modelsNIN {M} (hZ : IsZ2BigOmega M) : ModelsNIN M :=
  modelsNIN_of_reals_eq_univ hZ.reals_eq_univ

/-- Any $\mathsf{Z}_2^\Omega$ hierarchy models $\mathsf{NBI}$. -/
theorem modelsNBI {M} (hZ : IsZ2BigOmega M) : ModelsNBI M :=
  modelsNBI_of_reals_eq_univ hZ.reals_eq_univ

/-- Under `IsZ2BigOmega` and `HasRealSeqClosure`, `M.realSeqs = Set.univ`. -/
theorem realSeqs_eq_univ {M} (hZ : IsZ2BigOmega M) (hRS : HasRealSeqClosure M) :
    M.realSeqs = Set.univ := by
  refine Set.eq_univ_of_forall fun s ↦ ?_
  let f_fr : ℕ → ℕ :=
    fun p ↦ cantorToSeq (MeasureTheory.realToCantor (Int.fract (s p.unpair.1))) p.unpair.2
  have hfr_raw := hRS.binary_mem f_fr (hZ.seqs_eq_univ ▸ Set.mem_univ f_fr)
  have hfr_eq : (fun n : ℕ ↦ MeasureTheory.binaryCantorToReal
      (seqToCantor (fun k : ℕ ↦ f_fr (Nat.pair n k)))) = fun n : ℕ ↦ Int.fract (s n) := by
    ext n; simp only [f_fr, Nat.unpair_pair]
    rw [show (fun k ↦ cantorToSeq (MeasureTheory.realToCantor (Int.fract (s n))) k) =
        cantorToSeq (MeasureTheory.realToCantor (Int.fract (s n))) from rfl,
      seqToCantor_cantorToSeq,
      MeasureTheory.binaryCantorToReal_realToCantor ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩]
  have hfr : (fun n : ℕ ↦ Int.fract (s n)) ∈ M.realSeqs := hfr_eq ▸ hfr_raw
  have hpos_fl := hZ.1.hasPrimRecMuClosure.2.2.2.1 (fun n : ℕ ↦ (⌊s n⌋).toNat)
    (hZ.seqs_eq_univ ▸ Set.mem_univ _)
  have hneg_fl := hZ.1.hasPrimRecMuClosure.2.2.2.1 (fun n : ℕ ↦ (-⌊s n⌋).toNat)
    (hZ.seqs_eq_univ ▸ Set.mem_univ _)
  have hfl_raw := hRS.sub_mem _ hpos_fl _ hneg_fl
  have hfl_eq : (fun n : ℕ ↦ ((⌊s n⌋.toNat : ℕ) : ℝ) - (((-⌊s n⌋).toNat : ℕ) : ℝ)) =
      fun n : ℕ ↦ (⌊s n⌋ : ℝ) := by
    ext n; have hz : ((⌊s n⌋.toNat : ℤ) - ((-⌊s n⌋).toNat : ℤ)) = ⌊s n⌋ := by omega
    exact_mod_cast hz
  have hfl : (fun n : ℕ ↦ (⌊s n⌋ : ℝ)) ∈ M.realSeqs := hfl_eq ▸ hfl_raw
  simpa only [Int.floor_add_fract] using hRS.add_mem _ hfl _ hfr

/-- Under `IsZ2BigOmega` and `HasRealSeqClosure`, `M` models $\mathsf{cocode}_0$. -/
theorem modelsCocode0 {M} (hZ : IsZ2BigOmega M) (hRS : HasRealSeqClosure M) : ModelsCocode0 M :=
  modelsCocode0_of_realSeqs_eq_univ (IsZ2BigOmega.realSeqs_eq_univ hZ hRS)

/-- Under `IsZ2BigOmega`, `M` models standard range-existence $\mathsf{range}_0$. -/
theorem modelsRangeEx0 {M} (hZ : IsZ2BigOmega M) : ModelsRangeEx0 M :=
  modelsRangeEx0_of_seqs_eq_univ hZ.seqs_eq_univ

/-- Under `IsZ2BigOmega` and `HasRealSeqClosure`, `M` models $\mathsf{range}_0^{\mathrm{inv}}$. -/
theorem modelsRange0 {M} (hZ : IsZ2BigOmega M) (hRS : HasRealSeqClosure M) : ModelsRange0 M :=
  modelsRange0_of_seqs_realSeqs_eq_univ hZ.seqs_eq_univ (IsZ2BigOmega.realSeqs_eq_univ hZ hRS)

/-- Under `IsZ2BigOmega` and `HasRealSeqClosure`, `M` models $\mathsf{cocode}_0^{\mathrm{cl}}$. -/
theorem modelsCocode0Closed {M} (hZ : IsZ2BigOmega M) (hRS : HasRealSeqClosure M) :
    ModelsCocode0Closed M :=
  modelsCocode0Closed_of_realSeqs_eq_univ (IsZ2BigOmega.realSeqs_eq_univ hZ hRS)

/-- Under `IsZ2BigOmega`, `M` models closed-set range-existence $\mathsf{range}_0^{\mathrm{cl}}$. -/
theorem modelsRangeEx0Closed {M} (hZ : IsZ2BigOmega M) : ModelsRangeEx0Closed M :=
  modelsRangeEx0Closed_of_seqs_eq_univ hZ.seqs_eq_univ

/-- Under `IsZ2BigOmega` and `HasRealSeqClosure`, `M` models
$\mathsf{range}_0^{\mathrm{cl, inv}}$. -/
theorem modelsRange0Closed {M} (hZ : IsZ2BigOmega M) (hRS : HasRealSeqClosure M) :
    ModelsRange0Closed M :=
  modelsRange0Closed_of_seqs_realSeqs_eq_univ hZ.seqs_eq_univ
    (IsZ2BigOmega.realSeqs_eq_univ hZ hRS)

/-- Under `IsZ2BigOmega` and `HasRealSeqClosure`, `M` models $\mathsf{enum}$. -/
theorem modelsEnum {M} (hZ : IsZ2BigOmega M) (hRS : HasRealSeqClosure M) : ModelsEnum M :=
  modelsEnum_of_realSeqs_eq_univ (IsZ2BigOmega.realSeqs_eq_univ hZ hRS)

end IsZ2BigOmega

/-- The full hierarchy `⊤` satisfies `HasFloorSeqClosure`. -/
theorem hasFloorSeqClosure_top : HasFloorSeqClosure (⊤ : HenkinHierarchy) := fun _ _ ↦ trivial

/-- The full hierarchy `⊤` satisfies `HasRealSeqClosure`. -/
theorem hasRealSeqClosure_top : HasRealSeqClosure (⊤ : HenkinHierarchy) :=
  ⟨fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, hasFloorSeqClosure_top⟩

/-- The full hierarchy `⊤` satisfies `HasBaireCombinatorClosure`. -/
theorem hasBaireCombinatorClosure_top : HasBaireCombinatorClosure (⊤ : HenkinHierarchy) :=
  ⟨fun _ ↦ trivial, fun _ ↦ trivial, trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial,
    fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial,
    fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- The full hierarchy `⊤` models $\mathsf{BOOT}$. -/
theorem modelsBOOT_top : ModelsBOOT (⊤ : HenkinHierarchy) :=
  IsZ2BigOmega.modelsBOOT isZ2BigOmega_top

/-- The full hierarchy `⊤` models $\mathsf{RANGE}$. -/
theorem modelsRANGE_top : ModelsRANGE (⊤ : HenkinHierarchy) :=
  IsZ2BigOmega.modelsRANGE isZ2BigOmega_top

/-- The full hierarchy `⊤` models $\mathsf{NIN}_{[0, 1]}$. -/
theorem modelsNIN_top : ModelsNIN (⊤ : HenkinHierarchy) :=
  IsZ2BigOmega.modelsNIN isZ2BigOmega_top

/-- The full hierarchy `⊤` models $\mathsf{NBI}$. -/
theorem modelsNBI_top : ModelsNBI (⊤ : HenkinHierarchy) :=
  IsZ2BigOmega.modelsNBI isZ2BigOmega_top

/-- The full hierarchy `⊤` models $\mathsf{cocode}_0$. -/
theorem modelsCocode0_top : ModelsCocode0 (⊤ : HenkinHierarchy) :=
  IsZ2BigOmega.modelsCocode0 isZ2BigOmega_top hasRealSeqClosure_top

/-- The full hierarchy `⊤` models standard range-existence $\mathsf{range}_0$. -/
theorem modelsRangeEx0_top : ModelsRangeEx0 (⊤ : HenkinHierarchy) :=
  IsZ2BigOmega.modelsRangeEx0 isZ2BigOmega_top

/-- The full hierarchy `⊤` models $\mathsf{range}_0^{\mathrm{inv}}$. -/
theorem modelsRange0_top : ModelsRange0 (⊤ : HenkinHierarchy) :=
  IsZ2BigOmega.modelsRange0 isZ2BigOmega_top hasRealSeqClosure_top

/-- The full hierarchy `⊤` models $\mathsf{cocode}_0^{\mathrm{cl}}$. -/
theorem modelsCocode0Closed_top : ModelsCocode0Closed (⊤ : HenkinHierarchy) :=
  IsZ2BigOmega.modelsCocode0Closed isZ2BigOmega_top hasRealSeqClosure_top

/-- The full hierarchy `⊤` models closed-set range-existence $\mathsf{range}_0^{\mathrm{cl}}$. -/
theorem modelsRangeEx0Closed_top : ModelsRangeEx0Closed (⊤ : HenkinHierarchy) :=
  IsZ2BigOmega.modelsRangeEx0Closed isZ2BigOmega_top

/-- The full hierarchy `⊤` models $\mathsf{range}_0^{\mathrm{cl, inv}}$. -/
theorem modelsRange0Closed_top : ModelsRange0Closed (⊤ : HenkinHierarchy) :=
  IsZ2BigOmega.modelsRange0Closed isZ2BigOmega_top hasRealSeqClosure_top

/-- The full hierarchy `⊤` models $\mathsf{enum}$. -/
theorem modelsEnum_top : ModelsEnum (⊤ : HenkinHierarchy) :=
  IsZ2BigOmega.modelsEnum isZ2BigOmega_top hasRealSeqClosure_top

/-- `⊥` refutes `HasBaireCombinatorClosure`. -/
theorem not_hasBaireCombinatorClosure_bot : ¬ HasBaireCombinatorClosure (⊥ : HenkinHierarchy) :=
  fun h ↦ h.const1_mem 0

/-- Counterhierarchy restricting $\mathcal{S} = \{f \mid f(1) = 0\}$. -/
def zeroAtOneHierarchy : HenkinHierarchy :=
  ⟨{f : ℕ → ℕ | f 1 = 0}, .univ, .univ, .univ, .univ, .univ, .univ⟩

/-- `zeroAtOneHierarchy` refutes `HasFloorSeqClosure`. -/
theorem not_hasFloorSeqClosure_zeroAtOneHierarchy : ¬ HasFloorSeqClosure zeroAtOneHierarchy := by
  intro h; have h1 : ⌊(1 : ℝ)⌋₊ = 0 := h (fun _ ↦ 1) trivial; simp at h1

/-- `zeroAtOneHierarchy` refutes `HasRealSeqClosure`. -/
theorem not_hasRealSeqClosure_zeroAtOneHierarchy : ¬ HasRealSeqClosure zeroAtOneHierarchy :=
  fun h ↦ not_hasFloorSeqClosure_zeroAtOneHierarchy h.hasFloorSeqClosure

/-- `zeroAtOneHierarchy` refutes `ModelsBOOT`. -/
theorem not_modelsBOOT_zeroAtOneHierarchy : ¬ ModelsBOOT zeroAtOneHierarchy := by
  intro hBOOT; obtain ⟨X, ⟨χ, hχ0, hχ⟩, hX⟩ := hBOOT (fun _ _ ↦ 0) trivial
  exact Nat.one_ne_zero (((hχ 1).mp ((hX 1).mpr ⟨fun _ ↦ 0, rfl, rfl⟩)).symm.trans hχ0)

/-- `zeroAtOneHierarchy` refutes `ModelsRANGE`. -/
theorem not_modelsRANGE_zeroAtOneHierarchy : ¬ ModelsRANGE zeroAtOneHierarchy := by
  intro hRANGE; obtain ⟨Z, ⟨χ, hχ0, hχ⟩, hZ⟩ := hRANGE (fun _ ↦ 1) trivial
  exact Nat.one_ne_zero
    (((hχ 1).mp ((hZ 1).mpr ⟨fun _ ↦ 0, rfl, fun _ ↦ Nat.zero_le 1, rfl⟩)).symm.trans hχ0)

/-- Counterhierarchy restricting $\mathcal{R} = \{1 / (n + 1) \mid n \in \mathbb{N}\}$. -/
noncomputable def unitFractionHierarchy : HenkinHierarchy :=
  ⟨.univ, Set.range (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)), .univ, .univ, .univ, .univ, .univ⟩

/-- `unitFractionHierarchy` refutes `ModelsNIN`. -/
theorem not_modelsNIN_unitFractionHierarchy : ¬ ModelsNIN unitFractionHierarchy := by
  rw [modelsNIN_iff, not_not]; refine ⟨fun y : ℝ ↦ ⌊1 / y⌋₊, trivial, ?_⟩
  rintro _ ⟨-, n₁, rfl⟩ _ ⟨-, n₂, rfl⟩ heq
  have hd₁ : 1 / (1 / ((n₁ : ℝ) + 1)) = ((n₁ + 1 : ℕ) : ℝ) := by push_cast; field_simp
  have hd₂ : 1 / (1 / ((n₂ : ℝ) + 1)) = ((n₂ + 1 : ℕ) : ℝ) := by push_cast; field_simp
  dsimp only at heq; rw [hd₁, hd₂, Nat.floor_natCast, Nat.floor_natCast] at heq
  obtain rfl : n₁ = n₂ := by omega
  rfl

/-- `unitFractionHierarchy` refutes `ModelsNBI`. -/
theorem not_modelsNBI_unitFractionHierarchy : ¬ ModelsNBI unitFractionHierarchy := by
  intro hNBI; obtain ⟨_, ⟨-, n, rfl⟩, hne⟩ := hNBI (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) trivial
  exact hne n rfl

/-- Counterhierarchy with $\mathcal{R} = \{1 / (n + 2) \mid n \in \mathbb{N}\}$ and
$\mathcal{R}^{\mathbb{N}} = \{s \mid \forall n,\; 1 \le s_n\}$. -/
noncomputable def shiftedUnitFractionHierarchy : HenkinHierarchy :=
  ⟨.univ, Set.range (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)), {s : ℕ → ℝ | ∀ n : ℕ, 1 ≤ s n},
    .univ, .univ, .univ, .univ⟩

private lemma injOn_inv_floor_shiftedUnitFraction :
    Set.InjOn (fun y : ℝ ↦ ⌊1 / y⌋₊) shiftedUnitFractionHierarchy.reals := by
  rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩ heq
  have hd₁ : 1 / (1 / ((n₁ : ℝ) + 2)) = ((n₁ + 2 : ℕ) : ℝ) := by push_cast; field_simp
  have hd₂ : 1 / (1 / ((n₂ : ℝ) + 2)) = ((n₂ + 2 : ℕ) : ℝ) := by push_cast; field_simp
  dsimp only at heq; rw [hd₁, hd₂, Nat.floor_natCast, Nat.floor_natCast] at heq
  obtain rfl : n₁ = n₂ := by omega
  rfl

/-- `shiftedUnitFractionHierarchy` refutes `ModelsCocode0Closed`. -/
theorem not_modelsCocode0Closed_shiftedUnitFractionHierarchy :
    ¬ ModelsCocode0Closed shiftedUnitFractionHierarchy := by
  intro hcocode
  have hC : shiftedUnitFractionHierarchy.HasClosedSetCode Set.univ :=
    ⟨fun _ ↦ 1, fun _ ↦ le_rfl, fun _ ↦ 1, fun _ ↦ le_rfl, by simp⟩
  obtain ⟨x, hx, henum⟩ := hcocode Set.univ hC (fun y : ℝ ↦ ⌊1 / y⌋₊) trivial
    (injOn_inv_floor_shiftedUnitFraction.mono Set.inter_subset_right)
  obtain ⟨n, hn⟩ := henum (1 / 2) ⟨⟨trivial, by norm_num⟩, ⟨0, by norm_num⟩⟩
  have hge := hx n; linarith

/-- `shiftedUnitFractionHierarchy` refutes `ModelsRange0Closed`. -/
theorem not_modelsRange0Closed_shiftedUnitFractionHierarchy :
    ¬ ModelsRange0Closed shiftedUnitFractionHierarchy :=
  fun h ↦ not_modelsCocode0Closed_shiftedUnitFractionHierarchy h.modelsCocode0Closed

/-- `shiftedUnitFractionHierarchy` satisfies standard closed-set range-existence
`ModelsRangeEx0Closed`. -/
theorem modelsRangeEx0Closed_shiftedUnitFractionHierarchy :
    ModelsRangeEx0Closed shiftedUnitFractionHierarchy :=
  modelsRangeEx0Closed_of_seqs_eq_univ rfl

/-- `shiftedUnitFractionHierarchy` refutes `ModelsCocode0`. -/
theorem not_modelsCocode0_shiftedUnitFractionHierarchy :
    ¬ ModelsCocode0 shiftedUnitFractionHierarchy := by
  intro hcocode
  obtain ⟨x, hx, henum⟩ := hcocode (Set.Icc 0 1) le_rfl
    (representsRealSet_of_realFuns_eq_univ rfl _) (fun y : ℝ ↦ ⌊1 / y⌋₊) trivial
    (injOn_inv_floor_shiftedUnitFraction.mono Set.inter_subset_right)
  obtain ⟨n, hn⟩ := henum (1 / 2) ⟨by norm_num, ⟨0, by norm_num⟩⟩
  have hge := hx n; linarith

/-- `shiftedUnitFractionHierarchy` refutes `ModelsRange0`. -/
theorem not_modelsRange0_shiftedUnitFractionHierarchy :
    ¬ ModelsRange0 shiftedUnitFractionHierarchy :=
  fun h ↦ not_modelsCocode0_shiftedUnitFractionHierarchy h.modelsCocode0

/-- `shiftedUnitFractionHierarchy` satisfies standard range-existence `ModelsRangeEx0`,
separating pure range-existence from range-and-inverse `ModelsRange0`. -/
theorem modelsRangeEx0_shiftedUnitFractionHierarchy :
    ModelsRangeEx0 shiftedUnitFractionHierarchy :=
  modelsRangeEx0_of_seqs_eq_univ rfl

/-- `shiftedUnitFractionHierarchy` refutes `ModelsEnum`. -/
theorem not_modelsEnum_shiftedUnitFractionHierarchy :
    ¬ ModelsEnum shiftedUnitFractionHierarchy := by
  intro henum
  obtain ⟨x, hx, hx_enum⟩ := henum (fun _ ↦ {(1 / 2 : ℝ)}) (fun _ ↦ Set.finite_singleton _)
    ⟨⟨fun x ↦ if x = (1 / 2 : ℝ) then (1 / 2 : ℝ) else 0, trivial, fun x ↦ by
        by_cases hx : x = (1 / 2 : ℝ)
        · exact ⟨fun _ ↦ true, fun _ ↦ iff_of_true rfl hx, by simp [hx]⟩
        · exact ⟨fun _ ↦ false, fun _ ↦ iff_of_false Bool.false_ne_true (by simpa using hx),
            by dsimp only; rw [ite_eq_right hx, cantorToIcc_const_false]⟩⟩,
      fun _ ↦ representsRealSet_of_realFuns_eq_univ rfl _⟩
  obtain ⟨n, hn⟩ := hx_enum (1 / 2) ⟨Set.mem_iUnion.mpr ⟨0, rfl⟩, ⟨0, by norm_num⟩⟩
  have hge := hx n; linarith

/-- A countable hierarchy representing every singleton `{r}` (`r ∈ M.reals`) can satisfy both
`ModelsNBI` and uniform `ModelsEnum`, since arbitrary external covers need not be uniformly
represented by a single function in `M.realFuns`. -/
theorem exists_countable_modelsNBI_modelsEnum_singletonRepresented :
    ∃ M : HenkinHierarchy, M.reals.Countable ∧ (∀ r ∈ M.reals, M.RepresentsRealSet {r}) ∧
      ModelsNBI M ∧ ModelsEnum M := by
  let F_set : Set (ℝ → ℝ) :=
    Set.range (fun r : ℝ ↦ fun x : ℝ ↦ if x = r then (1 / 2 : ℝ) else 0)
  let M : HenkinHierarchy :=
    ⟨∅, Set.range ((↑) : ℚ → ℝ), Set.range (fun r : ℝ ↦ fun _ : ℕ ↦ r), F_set, ∅, ∅, ∅⟩
  refine ⟨M, Set.countable_range _, fun r _ ↦ ⟨_, ⟨r, rfl⟩, fun x ↦ ?_⟩, ?_, ?_⟩
  · by_cases hxr : x = r <;> simp [hxr]
  · rintro _ ⟨r, rfl⟩
    rcases eq_or_ne r 0 with rfl | hr0
    · exact ⟨1, ⟨by norm_num, ⟨1, by norm_num⟩⟩, fun _ ↦ zero_ne_one⟩
    · exact ⟨0, ⟨by norm_num, ⟨0, by norm_num⟩⟩, fun _ ↦ hr0⟩
  · rintro A _ ⟨⟨F, ⟨r, hFr⟩, hF_spec⟩, -⟩
    have hA_eq : ⋃ n : ℕ, A n = {r} := by
      ext x
      obtain ⟨α, hα, hFx⟩ := hF_spec x
      have hxF := (congrFun hFr x).trans hFx
      dsimp only at hxF
      by_cases hxr : x = r
      · subst hxr
        rw [ite_eq_left rfl, ← cantorToIcc_const_true] at hxF
        have hall := funext_iff.mp (injective_cantorToIcc hxF)
        exact ⟨fun _ ↦ rfl, fun _ ↦ Set.mem_iUnion.mpr ⟨0, (hα 0).mp (hall 0).symm⟩⟩
      · rw [ite_eq_right hxr, ← cantorToIcc_const_false] at hxF
        have hnone := funext_iff.mp (injective_cantorToIcc hxF)
        simp only [Set.mem_iUnion, Set.mem_singleton_iff]
        exact ⟨fun ⟨n, hn⟩ ↦ False.elim (Bool.false_ne_true ((hnone n).trans ((hα n).mpr hn))),
          fun h ↦ False.elim (hxr h)⟩
    exact ⟨fun _ ↦ r, ⟨r, rfl⟩,
      fun a ⟨ha, _⟩ ↦ ⟨0, (Set.mem_singleton_iff.mp (hA_eq ▸ ha)).symm⟩⟩

end HenkinHierarchy

end CarrierCompletenessAndCountermodels

end PaperLib.Logic.ReverseMathematics
