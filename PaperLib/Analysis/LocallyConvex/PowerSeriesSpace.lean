/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.KoetheSpace
public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Shift
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import Mathlib.Analysis.LocallyConvex.Montel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Nth
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Power Series Spaces, Köthe Sequence Duals, and Nuclearity/Montel Criteria

This module develops the functional-analytic structure theory of $\ell^1$-Köthe sequence spaces
`KotheSeqSpace 𝕜 A 1` over `[RCLike 𝕜]` and specializes it to finite-type and infinite-type power
series spaces $\Lambda_1(\alpha)$ and $\Lambda_\infty(\alpha)$, following R. Meise & D. Vogt,
*Introduction to Functional Analysis*, Oxford Graduate Texts in Mathematics, vol. 2, Clarendon
Press, Oxford, 1997, §§27–29.

## Main declarations

- `KotheSeqSpace.equivKoetheSpaceLpOne`, `KotheSeqSpace.isNuclearSpace_of_isGrothendieckPietsch`,
  `KotheSeqSpace.isNuclearSpace_iff_isGrothendieckPietsch`,
  `KotheSeqSpace.isNuclearSpace_iff_summable_div`: canonical topological linear isomorphism
  `KotheSeqSpace 𝕜 A 1 ≃L[𝕜] KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) A` preserving every seminorm,
  and the resulting Grothendieck–Pietsch nuclearity characterizations for $\lambda_1(A)$.
- `KotheSeqSpace.IsMontelMatrix`, `KotheSeqSpace.exists_l1_retraction_of_not_isMontelMatrix`,
  `KotheSeqSpace.montelSpace_iff_isMontelMatrix`: the Dieudonné–Gomes / Meise–Vogt Montel matrix
  criterion (`MontelSpace 𝕜 (KotheSeqSpace 𝕜 A 1) ↔ IsMontelMatrix A`) together with explicit
  complemented-$\ell^1$ factorization when `¬ IsMontelMatrix A`.
- `KotheSeqSpace.IsDualSeq`, `KotheSeqSpace.DualSeq`, `KotheSeqSpace.dualPairing`,
  `KotheSeqSpace.dualLinearEquiv`: the Köthe sequence dual $\lambda_1(A)^\times$ and its canonical
  `𝕜`-linear equivalence `DualSeq 𝕜 A ≃ₗ[𝕜] StrongDual 𝕜 (KotheSeqSpace 𝕜 A 1)`.
- `KotheSeqSpace.IsPowerSeriesExp`, `KotheSeqSpace.IsStableExp`,
  `KotheSeqSpace.le_mul_sub_of_two_mul_lt`, `KotheSeqSpace.le_mul_add_sub`: exponent sequences,
  stability via `kotheRatio`, and subadditivity-up-to-constant inequalities.
- `KotheSeqSpace.powerSeriesFiniteMatrix`, `KotheSeqSpace.powerSeriesInfiniteMatrix`,
  `KotheSeqSpace.PowerSeriesFinite`, `KotheSeqSpace.PowerSeriesInfinite`,
  `KotheSeqSpace.PowerSeriesFiniteDual`, `KotheSeqSpace.PowerSeriesInfiniteDual`: finite-type and
  infinite-type power series spaces $\Lambda_1(\alpha)$ and $\Lambda_\infty(\alpha)$ and their
  sequence duals.
- `KotheSeqSpace.montelSpace_powerSeriesFinite`, `KotheSeqSpace.montelSpace_powerSeriesInfinite`,
  `KotheSeqSpace.isNuclearSpace_powerSeriesInfinite_iff_exists_summable`,
  `KotheSeqSpace.isNuclearSpace_powerSeriesInfinite_iff_bddAbove_log_div`,
  `KotheSeqSpace.exists_sum_exp_le_of_isNuclearSpace_powerSeriesInfinite`,
  `KotheSeqSpace.isNuclearSpace_powerSeriesFinite_iff_forall_summable`,
  `KotheSeqSpace.isNuclearSpace_powerSeriesFinite_iff_tendsto_log_div`,
  `KotheSeqSpace.exists_nat_mul_exp_le_of_isNuclearSpace_powerSeriesFinite`: Montelness and
  series/logarithmic nuclearity criteria for $\Lambda_1(\alpha)$ and $\Lambda_\infty(\alpha)$.
- `KotheSeqSpace.natPowerExp`, `KotheSeqSpace.logPowerExp`: the standard nuclear stable exponent
  $\alpha_n = n + 1$ and the separating logarithmic exponent $\beta_n = \ln(n + 2)$.
-/

public section

open Filter Finset Set Topology
open scoped BigOperators ENNReal NNReal Uniformity

namespace KotheSeqSpace

/-! ### 1. Bridge to $\ell^1$-echelon `KoetheSpace` and Grothendieck–Pietsch nuclearity -/

section EchelonBridge

/-- Equivalence between `KotheSeqSpace.IsKotheMatrix` on `ℕ` and `IsKoetheMatrix`. -/
theorem isKotheMatrix_iff_isKoetheMatrix {A : ℕ → ℕ → ℝ} :
    IsKotheMatrix A ↔ IsKoetheMatrix A := by
  rw [isKotheMatrix_iff, isKoetheMatrix_iff]; rfl

/-- Exact `tsum` formula for the `k`-th seminorm on `KotheSeqSpace 𝕜 A 1`. -/
theorem seminorm_one_eq_tsum {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ} [ValidParams A 1]
    (k : ℕ) (x : KotheSeqSpace 𝕜 A 1) :
    seminorm 𝕜 A 1 k x = ∑' j : J, ‖x j‖ * A j k := by
  rw [seminorm_eq_tsum le_rfl, one_div_one, Real.rpow_one]
  simp_rw [Real.rpow_one]

private lemma summable_norm_mul_of_mem_one {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ}
    {x : J → 𝕜} (hx : IsKotheSeq 𝕜 A 1 x) (k : ℕ) :
    Summable (fun j : J ↦ ‖x j‖ * A j k) := by
  simpa only [Real.rpow_one] using (isKotheSeq_of_one_le_iff (le_rfl : (1 : ℝ) ≤ 1)).mp hx k

private lemma norm_ofReal_mul_nonneg {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 ≤ a) (z : 𝕜) :
    ‖(a : 𝕜) * z‖ = ‖z‖ * a := by
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg ha, mul_comm]

private lemma mem_koethe_lp_one_of_isKotheSeq {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ}
    (hA : ∀ n k, 0 ≤ A n k) {x : ℕ → 𝕜} (hx : IsKotheSeq 𝕜 A 1 x) (k : ℕ) :
    ∃ y : lp (fun _ : ℕ ↦ 𝕜) 1, ∀ n : ℕ, y n = (A n k : 𝕜) * x n := by
  have hpos : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  have hmem : Memℓp (fun n : ℕ ↦ (A n k : 𝕜) * x n) 1 := by
    rw [memℓp_gen_iff hpos, ENNReal.toReal_one]
    exact (summable_norm_mul_of_mem_one hx k).congr fun n ↦ by
      rw [Real.rpow_one, norm_ofReal_mul_nonneg (hA n k)]
  exact ⟨⟨fun n ↦ (A n k : 𝕜) * x n, hmem⟩, fun _ ↦ rfl⟩

private lemma isKotheSeq_one_of_koethe_lp_one {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ}
    (hA : ∀ n k, 0 ≤ A n k) (y : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) A) :
    IsKotheSeq 𝕜 A 1 y := by
  rw [isKotheSeq_of_one_le_iff le_rfl]; intro k
  obtain ⟨z, hz⟩ := y.mem' k
  have hpos : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  have hsum := (memℓp_gen_iff hpos).mp (lp.memℓp z)
  rw [ENNReal.toReal_one] at hsum
  refine hsum.congr fun n ↦ ?_
  have hzn : ‖(z : PreLp fun _ : ℕ ↦ 𝕜) n‖ = ‖(A n k : 𝕜) * y n‖ := congrArg norm (hz n)
  rw [Real.rpow_one, Real.rpow_one, hzn, norm_ofReal_mul_nonneg (hA n k)]

private lemma norm_lp_one_eq_tsum {𝕜 : Type*} [RCLike 𝕜] (z : lp (fun _ : ℕ ↦ 𝕜) 1) :
    ‖z‖ = ∑' n : ℕ, ‖CoeFun.coe z n‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, one_div_one, Real.rpow_one]
  rfl

/-- Canonical topological linear isomorphism between `KotheSeqSpace 𝕜 A 1` and the echelon space
`KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) A`, given by the identity on coordinates. -/
noncomputable def equivKoetheSpaceLpOne (𝕜 : Type*) [RCLike 𝕜] (A : ℕ → ℕ → ℝ)
    [h : ValidParams A 1] :
    KotheSeqSpace 𝕜 A 1 ≃L[𝕜] KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) A :=
  let toLM : KotheSeqSpace 𝕜 A 1 →ₗ[𝕜] KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) A :=
    { toFun := fun x ↦ ⟨x.toFun, mem_koethe_lp_one_of_isKotheSeq h.isKotheMatrix.nonneg x.mem⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let invLM : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) A →ₗ[𝕜] KotheSeqSpace 𝕜 A 1 :=
    { toFun := fun y ↦ ⟨y.toFun, isKotheSeq_one_of_koethe_lp_one h.isKotheMatrix.nonneg y⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsem : ∀ (k : ℕ) (x : KotheSeqSpace 𝕜 A 1),
      KoetheSpace.seminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) A k (toLM x) = seminorm 𝕜 A 1 k x :=
    fun k x ↦ by
      rw [KoetheSpace.seminorm_apply, norm_lp_one_eq_tsum, seminorm_one_eq_tsum]
      refine tsum_congr fun n ↦ ?_
      exact (congrArg norm
        (KoetheSpace.weightMapLM_apply_coord 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) A k (toLM x) n)).trans
        (norm_ofReal_mul_nonneg (h.isKotheMatrix.nonneg n k) (x n))
  { toLinearEquiv := LinearEquiv.ofLinearMap toLM invLM (by ext; rfl) (by ext; rfl)
    continuous_toFun :=
      (withSeminorms 𝕜 A 1).continuous_of_isBounded
        (KoetheSpace.withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) A) toLM fun k ↦
        ⟨{k}, 1, fun x ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul, hsem k x, le_rfl]⟩
    continuous_invFun :=
      (KoetheSpace.withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) A).continuous_of_isBounded
        (withSeminorms 𝕜 A 1) invLM fun k ↦
        ⟨{k}, 1, fun y ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
          have hy : toLM (invLM y) = y := by ext; rfl
          rw [← hsem k (invLM y), hy]⟩ }

@[simp, grind =]
theorem equivKoetheSpaceLpOne_apply {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ} [ValidParams A 1]
    (x : KotheSeqSpace 𝕜 A 1) (n : ℕ) :
    equivKoetheSpaceLpOne 𝕜 A x n = x n := by rfl

@[simp, grind =]
theorem equivKoetheSpaceLpOne_symm_apply {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ} [ValidParams A 1]
    (y : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) A) (n : ℕ) :
    (equivKoetheSpaceLpOne 𝕜 A).symm y n = y n := by rfl

/-- `equivKoetheSpaceLpOne` preserves every generating `k`-th seminorm identically. -/
theorem seminorm_equivKoetheSpaceLpOne {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ}
    [h : ValidParams A 1] (k : ℕ) (x : KotheSeqSpace 𝕜 A 1) :
    KoetheSpace.seminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) A k (equivKoetheSpaceLpOne 𝕜 A x) =
      seminorm 𝕜 A 1 k x := by
  rw [KoetheSpace.seminorm_apply, norm_lp_one_eq_tsum, seminorm_one_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  exact (congrArg norm (KoetheSpace.weightMapLM_apply_coord 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) A k
    (equivKoetheSpaceLpOne 𝕜 A x) n)).trans (by
      rw [equivKoetheSpaceLpOne_apply]; exact norm_ofReal_mul_nonneg (h.isKotheMatrix.nonneg n k) _)

/-- **Grothendieck–Pietsch nuclearity sufficiency** for `KotheSeqSpace 𝕜 A 1`. -/
theorem isNuclearSpace_of_isGrothendieckPietsch (𝕜 : Type*) [RCLike 𝕜] {A : ℕ → ℕ → ℝ}
    [h : ValidParams A 1] (hgp : IsGrothendieckPietsch A) :
    IsNuclearSpace 𝕜 (KotheSeqSpace 𝕜 A 1) :=
  (equivKoetheSpaceLpOne 𝕜 A).isNuclearSpace_iff.mpr <|
    KoetheSpace.isNuclearSpace_of_isGrothendieckPietsch
      (isKotheMatrix_iff_isKoetheMatrix.mp h.isKotheMatrix) hgp

/-- **Grothendieck–Pietsch nuclearity criterion** for strictly positive Köthe matrices. -/
theorem isNuclearSpace_iff_isGrothendieckPietsch (𝕜 : Type*) [RCLike 𝕜] {A : ℕ → ℕ → ℝ}
    [h : ValidParams A 1] (hpos : ∀ n k, 0 < A n k) :
    IsNuclearSpace 𝕜 (KotheSeqSpace 𝕜 A 1) ↔ IsGrothendieckPietsch A :=
  (equivKoetheSpaceLpOne 𝕜 A).isNuclearSpace_iff.trans <|
    KoetheSpace.isNuclearSpace_lp_one_iff
      (isPositiveKoetheMatrix_iff.mpr ⟨hpos, fun n _ _ hkm ↦ h.isKotheMatrix.monotone n hkm⟩)

/-- **Grothendieck–Pietsch ratio-series nuclearity criterion** for strictly positive `A`. -/
theorem isNuclearSpace_iff_summable_div (𝕜 : Type*) [RCLike 𝕜] {A : ℕ → ℕ → ℝ}
    [ValidParams A 1] (hpos : ∀ n k, 0 < A n k) :
    IsNuclearSpace 𝕜 (KotheSeqSpace 𝕜 A 1) ↔
      ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ Summable (fun n : ℕ ↦ A n k / A n m) :=
  (isNuclearSpace_iff_isGrothendieckPietsch 𝕜 hpos).trans
    (isGrothendieckPietsch_iff_summable_div hpos)

end EchelonBridge

/-! ### 2. Dieudonné–Gomes / Meise–Vogt Montel criterion and complemented $\ell^1$-subspaces -/

section MontelCriterion

/-- Canonical `ValidParams` instance for `constOneMatrix J` at `p = 1`. -/
instance instValidParamsConstOneOne {J : Type*} : ValidParams (constOneMatrix J) 1 :=
  validParams_constOne le_rfl

/-- A matrix `A : ℕ → ℕ → ℝ` satisfies the **Montel matrix condition** (`IsMontelMatrix A`) if on
no infinite subset `I ⊆ ℕ` where column `k` is strictly positive are all columns `m` uniformly
dominated by multiples of column `k`. -/
def IsMontelMatrix (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (I : Set ℕ), I.Infinite → (∀ n ∈ I, 0 < A n k) →
    ¬ (∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n ∈ I, A n m ≤ C * A n k)

/-- Definitional unfolding of `KotheSeqSpace.IsMontelMatrix`. -/
theorem isMontelMatrix_def (A : ℕ → ℕ → ℝ) :
    IsMontelMatrix A =
      (∀ (k : ℕ) (I : Set ℕ), I.Infinite → (∀ n ∈ I, 0 < A n k) →
        ¬ (∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n ∈ I, A n m ≤ C * A n k)) := by rfl

@[simp, grind =]
theorem isMontelMatrix_iff {A : ℕ → ℕ → ℝ} :
    IsMontelMatrix A ↔
      ∀ (k : ℕ) (I : Set ℕ), I.Infinite → (∀ n ∈ I, 0 < A n k) →
        ¬ (∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n ∈ I, A n m ≤ C * A n k) := Iff.rfl

private noncomputable def extendSubseq {𝕜 : Type*} [RCLike 𝕜] (idx : ℕ → ℕ) (A : ℕ → ℕ → ℝ)
    (k₀ : ℕ) (y : ℕ → 𝕜) (n : ℕ) : 𝕜 := by
  classical
  exact if hn : n ∈ Set.range idx then (A n k₀ : 𝕜)⁻¹ * y hn.choose else 0

private lemma extendSubseq_apply_idx {𝕜 : Type*} [RCLike 𝕜] {idx : ℕ → ℕ}
    (hidx : Function.Injective idx) (A : ℕ → ℕ → ℝ) (k₀ : ℕ) (y : ℕ → 𝕜) (j : ℕ) :
    extendSubseq idx A k₀ y (idx j) = (A (idx j) k₀ : 𝕜)⁻¹ * y j := by
  classical
  have hmem : idx j ∈ Set.range idx := Set.mem_range_self j
  rw [extendSubseq, dite_eq_left hmem, hidx hmem.choose_spec]

private lemma extendSubseq_apply_of_notMem {𝕜 : Type*} [RCLike 𝕜] {idx : ℕ → ℕ}
    (A : ℕ → ℕ → ℝ) (k₀ : ℕ) (y : ℕ → 𝕜) {n : ℕ} (hn : n ∉ Set.range idx) :
    extendSubseq idx A k₀ y n = 0 := by
  classical rw [extendSubseq, dite_eq_right hn]

private lemma sum_extendSubseq_norm_mul_le {𝕜 : Type*} [RCLike 𝕜] {idx : ℕ → ℕ}
    (hmono : StrictMono idx) {A : ℕ → ℕ → ℝ} (hA : ∀ n k, 0 ≤ A n k) {k₀ m : ℕ}
    (hpos : ∀ j, 0 < A (idx j) k₀) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ j, A (idx j) m ≤ C * A (idx j) k₀)
    (y : KotheSeqSpace 𝕜 (constOneMatrix ℕ) 1) (s : Finset ℕ) :
    ∑ n ∈ s, ‖extendSubseq idx A k₀ y n‖ * A n m ≤
      C * seminorm 𝕜 (constOneMatrix ℕ) 1 0 y := by
  classical
  let N := s.sup id + 1
  have hs_sub : s.filter (· ∈ Set.range idx) ⊆ (Finset.range N).image idx := by
    intro n hn
    obtain ⟨hns, j, rfl⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
    exact lt_of_le_of_lt (hmono.id_le j)
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hns))
  have hy_sum : Summable (fun j : ℕ ↦ ‖y j‖) := by
    simpa only [constOneMatrix_apply, mul_one] using summable_norm_mul_of_mem_one y.mem 0
  calc ∑ n ∈ s, ‖extendSubseq idx A k₀ y n‖ * A n m
      = ∑ n ∈ s.filter (· ∈ Set.range idx), ‖extendSubseq idx A k₀ y n‖ * A n m := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        split_ifs with hn
        · rfl
        · rw [extendSubseq_apply_of_notMem A k₀ y hn, norm_zero, zero_mul]
    _ ≤ ∑ n ∈ (Finset.range N).image idx, ‖extendSubseq idx A k₀ y n‖ * A n m :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub
          fun n _ _ ↦ mul_nonneg (norm_nonneg _) (hA n m)
    _ = ∑ j ∈ Finset.range N, ‖extendSubseq idx A k₀ y (idx j)‖ * A (idx j) m :=
        Finset.sum_image hmono.injective.injOn
    _ ≤ ∑ j ∈ Finset.range N, C * ‖y j‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [extendSubseq_apply_idx hmono.injective, norm_mul, norm_inv, RCLike.norm_ofReal,
          abs_of_pos (hpos j)]
        have hle : A (idx j) m / A (idx j) k₀ ≤ C := (div_le_iff₀ (hpos j)).mpr (hdom j)
        calc (A (idx j) k₀)⁻¹ * ‖y j‖ * A (idx j) m
            = ‖y j‖ * (A (idx j) m / A (idx j) k₀) := by ring
          _ ≤ ‖y j‖ * C := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          _ = C * ‖y j‖ := mul_comm _ _
    _ = C * ∑ j ∈ Finset.range N, ‖y j‖ := (Finset.mul_sum _ _ C).symm
    _ ≤ C * ∑' j : ℕ, ‖y j‖ :=
        mul_le_mul_of_nonneg_left
          (hy_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _) hC
    _ = C * seminorm 𝕜 (constOneMatrix ℕ) 1 0 y := by
        rw [seminorm_one_eq_tsum]; simp only [constOneMatrix_apply, mul_one]

/-- **Complemented-$\ell^1$ retraction when `¬ IsMontelMatrix A`**: if `A` fails the Montel matrix
condition, `KotheSeqSpace 𝕜 (constOneMatrix ℕ) 1` is a continuous linear retract of
`KotheSeqSpace 𝕜 A 1`. -/
theorem exists_l1_retraction_of_not_isMontelMatrix (𝕜 : Type*) [RCLike 𝕜] {A : ℕ → ℕ → ℝ}
    [h : ValidParams A 1] (hnot : ¬ IsMontelMatrix A) :
    ∃ (k₀ : ℕ) (Φ : KotheSeqSpace 𝕜 (constOneMatrix ℕ) 1 →L[𝕜] KotheSeqSpace 𝕜 A 1)
      (Ψ : KotheSeqSpace 𝕜 A 1 →L[𝕜] KotheSeqSpace 𝕜 (constOneMatrix ℕ) 1),
      Ψ.comp Φ = ContinuousLinearMap.id 𝕜 (KotheSeqSpace 𝕜 (constOneMatrix ℕ) 1) ∧
        ∀ x : KotheSeqSpace 𝕜 A 1,
          seminorm 𝕜 (constOneMatrix ℕ) 1 0 (Ψ x) ≤ seminorm 𝕜 A 1 k₀ x := by
  rw [isMontelMatrix_iff] at hnot; push Not at hnot
  obtain ⟨k₀, I, hI, hposI, hdomI⟩ := hnot
  classical
  let idx : ℕ → ℕ := Nat.nth (· ∈ I)
  have hidx_mono : StrictMono idx := Nat.nth_strictMono hI
  have hidx_inj : Function.Injective idx := hidx_mono.injective
  have hidx_mem : ∀ j, idx j ∈ I := Nat.nth_mem_of_infinite hI
  have hpos : ∀ j, 0 < A (idx j) k₀ := fun j ↦ hposI (idx j) (hidx_mem j)
  choose C hC_pos hC_dom using fun m ↦ hdomI m
  have hdom : ∀ m j, A (idx j) m ≤ C m * A (idx j) k₀ := fun m j ↦ hC_dom m (idx j) (hidx_mem j)
  have hΨ_mem : ∀ x : KotheSeqSpace 𝕜 A 1,
      IsKotheSeq 𝕜 (constOneMatrix ℕ) 1 (fun j ↦ (A (idx j) k₀ : 𝕜) * x (idx j)) := fun x ↦ by
    rw [isKotheSeq_of_one_le_iff le_rfl]; intro _
    refine ((summable_norm_mul_of_mem_one x.mem k₀).comp_injective hidx_inj).congr fun j ↦ ?_
    simp only [Function.comp_apply, constOneMatrix_apply, mul_one, Real.rpow_one]
    exact (norm_ofReal_mul_nonneg (hpos j).le (x (idx j))).symm
  let ψLM : KotheSeqSpace 𝕜 A 1 →ₗ[𝕜] KotheSeqSpace 𝕜 (constOneMatrix ℕ) 1 :=
    { toFun := fun x ↦ ⟨fun j ↦ (A (idx j) k₀ : 𝕜) * x (idx j), hΨ_mem x⟩
      map_add' := fun _ _ ↦ ext_of_forall fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ ext_of_forall fun _ ↦ mul_left_comm _ _ _ }
  have hΨ_bound : ∀ (m : ℕ) (x : KotheSeqSpace 𝕜 A 1),
      seminorm 𝕜 (constOneMatrix ℕ) 1 m (ψLM x) ≤ seminorm 𝕜 A 1 k₀ x := fun m x ↦ by
    rw [seminorm_one_eq_tsum, seminorm_one_eq_tsum]
    have hx_sum := summable_norm_mul_of_mem_one x.mem k₀
    have hcomp_le := tsum_comp_le_tsum_of_inj hx_sum
      (fun n ↦ mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg n k₀)) hidx_inj
    refine le_trans (le_of_eq (tsum_congr fun j ↦ ?_)) hcomp_le
    change ‖(A (idx j) k₀ : 𝕜) * x (idx j)‖ * constOneMatrix ℕ j m = ‖x (idx j)‖ * A (idx j) k₀
    rw [constOneMatrix_apply, mul_one, norm_ofReal_mul_nonneg (hpos j).le]
  let Ψ : KotheSeqSpace 𝕜 A 1 →L[𝕜] KotheSeqSpace 𝕜 (constOneMatrix ℕ) 1 :=
    { __ := ψLM
      cont := (withSeminorms 𝕜 A 1).continuous_of_isBounded
        (withSeminorms 𝕜 (constOneMatrix ℕ) 1) ψLM fun m ↦
        ⟨{k₀}, 1, fun x ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]; exact hΨ_bound m x⟩ }
  have hΦ_sum : ∀ (y : KotheSeqSpace 𝕜 (constOneMatrix ℕ) 1) (m : ℕ),
      Summable (fun n : ℕ ↦ ‖extendSubseq idx A k₀ y n‖ * A n m) := fun y m ↦
    summable_of_sum_le (fun n ↦ mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg n m))
      (sum_extendSubseq_norm_mul_le hidx_mono h.isKotheMatrix.nonneg hpos (hC_pos m).le (hdom m) y)
  let φLM : KotheSeqSpace 𝕜 (constOneMatrix ℕ) 1 →ₗ[𝕜] KotheSeqSpace 𝕜 A 1 :=
    { toFun := fun y ↦ ⟨extendSubseq idx A k₀ y,
        (isKotheSeq_of_one_le_iff le_rfl).mpr fun m ↦ by
          simpa only [Real.rpow_one] using hΦ_sum y m⟩
      map_add' := fun y₁ y₂ ↦ ext_of_forall fun n ↦ by
        change extendSubseq idx A k₀ (y₁ + y₂) n =
          extendSubseq idx A k₀ y₁ n + extendSubseq idx A k₀ y₂ n
        by_cases hn : n ∈ Set.range idx
        · obtain ⟨j, rfl⟩ := hn; simp only [extendSubseq_apply_idx hidx_inj, coe_add, mul_add]
        · simp only [extendSubseq_apply_of_notMem A k₀ _ hn, add_zero]
      map_smul' := fun c y ↦ ext_of_forall fun n ↦ by
        change extendSubseq idx A k₀ (c • y) n = c • extendSubseq idx A k₀ y n
        by_cases hn : n ∈ Set.range idx
        · obtain ⟨j, rfl⟩ := hn
          simp only [extendSubseq_apply_idx hidx_inj, coe_smul, smul_eq_mul, mul_left_comm]
        · simp only [extendSubseq_apply_of_notMem A k₀ _ hn, smul_zero] }
  let Φ : KotheSeqSpace 𝕜 (constOneMatrix ℕ) 1 →L[𝕜] KotheSeqSpace 𝕜 A 1 :=
    { __ := φLM
      cont := (withSeminorms 𝕜 (constOneMatrix ℕ) 1).continuous_of_isBounded
        (withSeminorms 𝕜 A 1) φLM fun m ↦
        ⟨{0}, (C m).toNNReal, fun y ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, FunLike.coe_smul, NNReal.smul_def,
            Real.coe_toNNReal _ (hC_pos m).le]
          rw [seminorm_one_eq_tsum]
          exact (hΦ_sum y m).tsum_le_of_sum_le
            (sum_extendSubseq_norm_mul_le hidx_mono h.isKotheMatrix.nonneg hpos
              (hC_pos m).le (hdom m) y)⟩ }
  refine ⟨k₀, Φ, Ψ, ?_, fun x ↦ hΨ_bound 0 x⟩
  ext y j
  change (A (idx j) k₀ : 𝕜) * extendSubseq idx A k₀ y (idx j) = y j
  rw [extendSubseq_apply_idx hidx_inj]
  exact mul_inv_cancel_left₀ (RCLike.ofReal_ne_zero.mpr (hpos j).ne') (y j)

private lemma totallyBounded_iff_seminorm_cover {𝕜 J : Type*} [RCLike 𝕜] {A : J → ℕ → ℝ}
    [ValidParams A 1] {B : Set (KotheSeqSpace 𝕜 A 1)} :
    TotallyBounded B ↔
      ∀ (k : ℕ) (ε : ℝ), 0 < ε →
        ∃ t : Set (KotheSeqSpace 𝕜 A 1), t.Finite ∧
          B ⊆ ⋃ y ∈ t, {x | seminorm 𝕜 A 1 k (x - y) < ε} := by
  have hnhds : (𝓝 (0 : KotheSeqSpace 𝕜 A 1)).HasBasis (fun p : ℕ × ℝ ↦ 0 < p.2)
      (fun p ↦ (seminorm 𝕜 A 1 p.1).ball 0 p.2) := by
    rw [Filter.hasBasis_iff]; intro U; rw [(withSeminorms 𝕜 A 1).mem_nhds_iff 0 U]
    refine ⟨fun ⟨s, r, hr, hsub⟩ ↦ ?_, fun ⟨⟨k, r⟩, hr, hsub⟩ ↦
      ⟨{k}, r, hr, fun x hx ↦ hsub (by simpa only [Finset.sup_singleton] using hx)⟩⟩
    obtain ⟨m, hm⟩ := (isDirectedSeminormFamily (𝕜 := 𝕜) (A := A) (p := 1)).exists_finset_sup_le s
    exact ⟨(m, r), hr, fun x hx ↦ hsub ((Seminorm.mem_ball_zero _).mpr
      (lt_of_le_of_lt (hm x) ((Seminorm.mem_ball_zero _).mp hx)))⟩
  have hunif : (𝓤 (KotheSeqSpace 𝕜 A 1)).HasBasis (fun p : ℕ × ℝ ↦ 0 < p.2)
      (fun p ↦ {xy : KotheSeqSpace 𝕜 A 1 × KotheSeqSpace 𝕜 A 1 |
        xy.2 - xy.1 ∈ (seminorm 𝕜 A 1 p.1).ball 0 p.2}) := by
    rw [uniformity_eq_comap_nhds_zero]; exact hnhds.comap _
  rw [hunif.totallyBounded_iff]
  refine ⟨fun h k ε hε ↦ ?_, fun h ⟨k, ε⟩ hε ↦ ?_⟩
  · obtain ⟨t, ht, hcov⟩ := h (k, ε) hε
    refine ⟨t, ht, fun x hx ↦ ?_⟩
    obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (hcov hx)
    have hlt : seminorm 𝕜 A 1 k (x - y) < ε := by
      rw [map_sub_rev]; exact (Seminorm.mem_ball_zero _).mp hxy
    exact Set.mem_iUnion₂.mpr ⟨y, hyt, hlt⟩
  · obtain ⟨t, ht, hcov⟩ := h k ε hε
    refine ⟨t, ht, fun x hx ↦ ?_⟩
    obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (hcov hx)
    have hlt : seminorm 𝕜 A 1 k (y - x) < ε := by rw [map_sub_rev]; exact hxy
    exact Set.mem_iUnion₂.mpr ⟨y, hyt, (Seminorm.mem_ball_zero _).mpr hlt⟩

private lemma not_totallyBounded_range_single_constOne (𝕜 : Type*) [RCLike 𝕜] :
    ¬ TotallyBounded
      (Set.range fun j : ℕ ↦ single (A := constOneMatrix ℕ) (p := 1) j (1 : 𝕜)) := by
  rw [totallyBounded_iff_seminorm_cover]; intro h
  obtain ⟨t, ht_fin, hcov⟩ := h 0 1 one_pos
  let e : ℕ → KotheSeqSpace 𝕜 (constOneMatrix ℕ) 1 :=
    fun j ↦ single (A := constOneMatrix ℕ) (p := 1) j (1 : 𝕜)
  choose f hf using fun j : ℕ ↦
    show ∃ y : t, seminorm 𝕜 (constOneMatrix ℕ) 1 0 (e j - y.1) < 1 from by
      obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_range_self j)); exact ⟨⟨y, hyt⟩, hy⟩
  have _ : Finite t := ht_fin.to_subtype
  obtain ⟨i, j, hij, hfij⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hdist : (2 : ℝ) ≤ seminorm 𝕜 (constOneMatrix ℕ) 1 0 (e i - e j) := by
    rw [seminorm_one_eq_tsum]
    have hsum := summable_norm_mul_of_mem_one (e i - e j).mem 0
    have hpair : ({i, j} : Finset ℕ).sum
        (fun n ↦ ‖(e i - e j) n‖ * constOneMatrix ℕ n 0) = 2 := by
      classical
      rw [Finset.sum_pair hij]
      simp only [e, coe_sub, single_apply_self, single_apply_ne hij, single_apply_ne hij.symm,
        sub_zero, zero_sub, norm_one, norm_neg, constOneMatrix_apply, mul_one, one_add_one_eq_two]
    rw [← hpair]
    exact hsum.sum_le_tsum {i, j} fun n _ ↦ mul_nonneg (norm_nonneg _) zero_le_one
  have heq : e i - e j = (e i - (f i).1) - (e j - (f j).1) := by rw [hfij]; abel
  have htri : seminorm 𝕜 (constOneMatrix ℕ) 1 0 (e i - e j) < 2 := by
    rw [heq]
    exact (map_sub_le_add _ _ _).trans_lt (by linarith [hf i, hf j])
  linarith

private lemma tsum_geometric_inv_two_shift :
    (∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (m + 2)) = (2 : ℝ≥0∞)⁻¹ := by
  have h1 : (fun m : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (m + 2)) =
      fun m : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ 2 * ((2 : ℝ≥0∞)⁻¹) ^ m :=
    funext fun m ↦ by rw [pow_add, mul_comm]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    simpa only [one_div] using ENNReal.sub_half ENNReal.one_ne_top
  rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hsub, inv_inv, sq, mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

private lemma uniform_tail_vanishing_of_isMontelMatrix {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ}
    [h : ValidParams A 1] (hM : IsMontelMatrix A) {B : Set (KotheSeqSpace 𝕜 A 1)}
    (hB_bdd : Bornology.IsVonNBounded 𝕜 B) (k₀ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ x ∈ B, seminorm 𝕜 A 1 k₀ (restrict (Set.Ici N) x) ≤ η := by
  by_contra! hbad
  have hstep : ∀ N : ℕ, ∃ N' : ℕ, N < N' ∧ ∃ x ∈ B,
      η / 2 < ∑ n ∈ Finset.Ico N N', ‖x n‖ * A n k₀ := fun N ↦ by
    obtain ⟨x, hxB, hx_gt⟩ := hbad N
    rw [seminorm_one_eq_tsum] at hx_gt
    have htend :=
      (summable_norm_mul_of_mem_one (restrict (Set.Ici N) x).mem k₀).hasSum.tendsto_sum_nat
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp htend).1 (η / 2) (by linarith [half_lt_self hη]))
    let N' := max M₀ (N + 1)
    have hNN' : N ≤ N' := le_trans (Nat.le_succ N) (le_max_right _ _)
    refine ⟨N', lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right _ _), x, hxB, ?_⟩
    refine lt_of_lt_of_le (hM₀ N' (le_max_left _ _)) (le_of_eq ?_)
    rw [← Finset.sum_range_add_sum_Ico _ hNN']
    have hzero : ∑ n ∈ Finset.range N, ‖restrict (Set.Ici N) x n‖ * A n k₀ = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hn' : n ∉ Set.Ici N := by simp [Finset.mem_range.mp hn]
        simp [restrict_apply, hn']
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' : n ∈ Set.Ici N := Set.mem_Ici.mpr (Finset.mem_Ico.mp hn).1
    simp [restrict_apply, hn']
  choose nextN hlt_next blockX hblockX_mem hblock_sum using hstep
  let Nseq : ℕ → ℕ := fun j ↦ nextN^[j] 0
  have hN_lt : ∀ j : ℕ, Nseq j < Nseq (j + 1) := fun j ↦ by
    simpa only [Nseq, Function.iterate_succ_apply'] using hlt_next (Nseq j)
  let z : ℕ → KotheSeqSpace 𝕜 A 1 := fun j ↦ blockX (Nseq j)
  have hz_mem : ∀ j, z j ∈ B := fun j ↦ hblockX_mem (Nseq j)
  have hz_sum : ∀ j, η / 2 < ∑ n ∈ Finset.Ico (Nseq j) (Nseq (j + 1)), ‖z j n‖ * A n k₀ :=
    fun j ↦ by simpa only [Nseq, Function.iterate_succ_apply', z] using hblock_sum (Nseq j)
  choose M hM_nonneg hM_bound using fun m : ℕ ↦
    show ∃ R : ℝ, 0 ≤ R ∧ ∀ u ∈ B, seminorm 𝕜 A 1 m u ≤ R from by
      obtain ⟨R, _, hR⟩ := (withSeminorms 𝕜 A 1).isVonNBounded_iff_seminorm_bounded.mp hB_bdd m
      exact ⟨max R 0, le_max_right _ _, fun u hu ↦ (hR u hu).le.trans (le_max_left _ _)⟩
  let w : ℕ → ℝ := fun m ↦ ((2 : ℝ) ^ (m + 2) * (M m + 1))⁻¹
  have hw_pos : ∀ m, 0 < w m := fun m ↦
    inv_pos.mpr (mul_pos (by positivity) (by linarith [hM_nonneg m]))
  have hex_coord : ∀ j : ℕ, ∃ n ∈ Finset.Ico (Nseq j) (Nseq (j + 1)),
      0 < A n k₀ ∧ ∀ m : ℕ, A n m ≤ (η * w m)⁻¹ * A n k₀ := fun j ↦ by
    by_contra! hall
    let S := Finset.Ico (Nseq j) (Nseq (j + 1))
    have hpt : ∀ n ∈ S,
        ENNReal.ofReal (η⁻¹ * (‖z j n‖ * A n k₀)) ≤
          ∑' m : ℕ, ENNReal.ofReal (‖z j n‖ * (w m * A n m)) := fun n hn ↦ by
      rcases eq_or_lt_of_le (h.isKotheMatrix.nonneg n k₀) with ha0 | ha_pos
      · rw [← ha0, mul_zero, mul_zero, ENNReal.ofReal_zero]; exact bot_le
      · obtain ⟨m₀, hm₀⟩ := hall n hn ha_pos
        have hwm0 : 0 < η * w m₀ := mul_pos hη (hw_pos m₀)
        have hm₀' : A n k₀ ≤ (η * w m₀) * A n m₀ := by
          have := mul_le_mul_of_nonneg_left hm₀.le hwm0.le
          rwa [mul_inv_cancel_left₀ hwm0.ne'] at this
        have hineq : η⁻¹ * A n k₀ ≤ w m₀ * A n m₀ := by
          have : η * (η⁻¹ * A n k₀) ≤ η * (w m₀ * A n m₀) := by
            rw [mul_inv_cancel_left₀ hη.ne']; linarith
          exact le_of_mul_le_mul_left this hη
        calc ENNReal.ofReal (η⁻¹ * (‖z j n‖ * A n k₀))
            = ENNReal.ofReal (‖z j n‖ * (η⁻¹ * A n k₀)) := by ring_nf
          _ ≤ ENNReal.ofReal (‖z j n‖ * (w m₀ * A n m₀)) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hineq (norm_nonneg _))
          _ ≤ ∑' m : ℕ, ENNReal.ofReal (‖z j n‖ * (w m * A n m)) :=
              le_tsum (fun m ↦ ENNReal.ofReal (‖z j n‖ * (w m * A n m))) m₀
    have hcol : ∀ m : ℕ,
        ∑ n ∈ S, ENNReal.ofReal (‖z j n‖ * (w m * A n m)) ≤ ((2 : ℝ≥0∞)⁻¹) ^ (m + 2) := fun m ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦
        mul_nonneg (norm_nonneg _) (mul_nonneg (hw_pos m).le (h.isKotheMatrix.nonneg n m))]
      have hsum_le : ∑ n ∈ S, ‖z j n‖ * (w m * A n m) ≤ ((2 : ℝ) ^ (m + 2))⁻¹ := by
        have h1 : ∑ n ∈ S, ‖z j n‖ * (w m * A n m) = w m * ∑ n ∈ S, ‖z j n‖ * A n m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
        have h2 : ∑ n ∈ S, ‖z j n‖ * A n m ≤ M m + 1 := by
          have htsum := (summable_norm_mul_of_mem_one (z j).mem m).sum_le_tsum S
            fun n _ ↦ mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg n m)
          rw [← seminorm_one_eq_tsum] at htsum
          linarith [hM_bound m (z j) (hz_mem j)]
        have hM1 : M m + 1 ≠ 0 := by linarith [hM_nonneg m]
        rw [h1]
        refine (mul_le_mul_of_nonneg_left h2 (hw_pos m).le).trans_eq ?_
        simp only [w]; field_simp [hM1]
      refine (ENNReal.ofReal_le_ofReal hsum_le).trans_eq ?_
      rw [← inv_pow, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    have hlow : (2 : ℝ≥0∞)⁻¹ < ENNReal.ofReal (η⁻¹ * ∑ n ∈ S, ‖z j n‖ * A n k₀) := by
      have hgt : (2 : ℝ)⁻¹ < η⁻¹ * ∑ n ∈ S, ‖z j n‖ * A n k₀ := by
        have := mul_lt_mul_of_pos_left (hz_sum j) (inv_pos.mpr hη)
        field_simp [hη.ne'] at this ⊢; linarith
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos zero_lt_two]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hgt
    have hup : ENNReal.ofReal (η⁻¹ * ∑ n ∈ S, ‖z j n‖ * A n k₀) ≤ (2 : ℝ≥0∞)⁻¹ := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun n _ ↦
        mul_nonneg (inv_nonneg.mpr hη.le)
          (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg n k₀))]
      calc ∑ n ∈ S, ENNReal.ofReal (η⁻¹ * (‖z j n‖ * A n k₀))
          ≤ ∑ n ∈ S, ∑' m : ℕ, ENNReal.ofReal (‖z j n‖ * (w m * A n m)) := Finset.sum_le_sum hpt
        _ = ∑' m : ℕ, ∑ n ∈ S, ENNReal.ofReal (‖z j n‖ * (w m * A n m)) :=
            (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
        _ ≤ ∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (m + 2) := tsum_le_tsum hcol
        _ = (2 : ℝ≥0∞)⁻¹ := tsum_geometric_inv_two_shift
    exact lt_irrefl _ (lt_of_lt_of_le hlow hup)
  choose idx hidx_Ico hidx_pos hidx_dom using hex_coord
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun j ↦
    lt_of_lt_of_le (Finset.mem_Ico.mp (hidx_Ico j)).2 (Finset.mem_Ico.mp (hidx_Ico (j + 1))).1
  refine hM k₀ (Set.range idx) (Set.infinite_range_of_injective hidx_mono.injective) ?_ ?_
  · rintro _ ⟨j, rfl⟩; exact hidx_pos j
  · exact fun m ↦ ⟨(η * w m)⁻¹, inv_pos.mpr (mul_pos hη (hw_pos m)),
      by rintro _ ⟨j, rfl⟩; exact hidx_dom j m⟩

/-- **Dieudonné–Gomes / Meise–Vogt Montel Criterion**: for any Köthe matrix `A : ℕ → ℕ → ℝ`,
`KotheSeqSpace 𝕜 A 1` is a Montel space over `𝕜` if and only if `IsMontelMatrix A`. -/
theorem montelSpace_iff_isMontelMatrix (𝕜 : Type*) [RCLike 𝕜] (A : ℕ → ℕ → ℝ)
    [h : ValidParams A 1] :
    MontelSpace 𝕜 (KotheSeqSpace 𝕜 A 1) ↔ IsMontelMatrix A := by
  constructor
  · intro _
    by_contra hnot
    obtain ⟨_, Φ, Ψ, hcomp, _⟩ := exists_l1_retraction_of_not_isMontelMatrix 𝕜 hnot
    let e : ℕ → KotheSeqSpace 𝕜 (constOneMatrix ℕ) 1 :=
      fun j ↦ single (A := constOneMatrix ℕ) (p := 1) j (1 : 𝕜)
    have he_bdd : Bornology.IsVonNBounded 𝕜 (Set.range e) := by
      rw [(withSeminorms 𝕜 (constOneMatrix ℕ) 1).isVonNBounded_iff_seminorm_bounded]
      intro m; refine ⟨2, by norm_num, ?_⟩
      rintro _ ⟨j, rfl⟩
      rw [seminorm_single, norm_one, constOneMatrix_apply, mul_one]; norm_num
    have hcomp_closure : IsCompact (closure (Φ '' Set.range e)) :=
      MontelSpace.isCompact_of_isClosed_of_isVonNBounded 𝕜 isClosed_closure
        ((he_bdd.image Φ).closure)
    have hsub : Set.range e ⊆ Ψ '' closure (Φ '' Set.range e) := by
      rintro _ ⟨j, rfl⟩
      exact ⟨Φ (e j), subset_closure ⟨e j, Set.mem_range_self j, rfl⟩,
        DFunLike.congr_fun hcomp (e j)⟩
    exact not_totallyBounded_range_single_constOne 𝕜
      ((hcomp_closure.image Ψ.continuous).totallyBounded.subset hsub)
  · intro hM
    refine ⟨fun B hB_closed hB_bdd ↦ TotallyBounded.isCompact_of_isClosed ?_ hB_closed⟩
    rw [totallyBounded_iff_seminorm_cover]; intro k ε hε
    obtain ⟨N, htail⟩ :=
      uniform_tail_vanishing_of_isMontelMatrix hM hB_bdd k (by positivity : 0 < ε / 4)
    let π : KotheSeqSpace 𝕜 A 1 →L[𝕜] (Fin N → 𝕜) :=
      ContinuousLinearMap.pi fun i : Fin N ↦ coordCLM (i : ℕ)
    let ι : (Fin N → 𝕜) → KotheSeqSpace 𝕜 A 1 :=
      fun v ↦ ∑ i : Fin N, single (A := A) (p := 1) (i : ℕ) (v i)
    have hsplit : ∀ x : KotheSeqSpace 𝕜 A 1, x - ι (π x) = restrict (Set.Ici N) x := fun x ↦ by
      classical
      refine ext_of_forall fun n ↦ ?_
      rw [coe_sub, coe_sum, restrict_apply]
      by_cases hn : n < N
      · have hnotIci : n ∉ Set.Ici N := by simp [hn]
        rw [ite_eq_right hnotIci, Finset.sum_eq_single ⟨n, hn⟩]
        · simp [π]
        · intro i _ hi; exact single_apply_ne (fun h' ↦ hi (Fin.ext h'.symm)) _
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · have hIci : n ∈ Set.Ici N := Set.mem_Ici.mpr (not_lt.mp hn)
        rw [ite_eq_left hIci, Finset.sum_eq_zero fun i _ ↦
          single_apply_ne (ne_of_gt (lt_of_lt_of_le i.2 (not_lt.mp hn))) _, sub_zero]
    let L : ℝ := (∑ i : Fin N, A (i : ℕ) k) + 1
    have hL_pos : 0 < L :=
      add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun i _ ↦ h.isKotheMatrix.nonneg (i : ℕ) k) one_pos
    have hι_lip : ∀ v w : Fin N → 𝕜, seminorm 𝕜 A 1 k (ι v - ι w) ≤ L * ‖v - w‖ := fun v w ↦ by
      have hdiff : ι v - ι w = ∑ i : Fin N, single (A := A) (p := 1) (i : ℕ) (v i - w i) := by
        simp only [ι, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ext_of_forall fun n ↦ ?_
        classical
        rw [coe_sub, single_apply, single_apply, single_apply]
        by_cases hni : n = (i : ℕ) <;> simp [hni]
      rw [hdiff]
      calc seminorm 𝕜 A 1 k (∑ i : Fin N, single (A := A) (p := 1) (i : ℕ) (v i - w i))
          ≤ ∑ i : Fin N, seminorm 𝕜 A 1 k (single (A := A) (p := 1) (i : ℕ) (v i - w i)) :=
            map_sum_le_sum _ _ _
        _ = ∑ i : Fin N, ‖v i - w i‖ * A (i : ℕ) k := by simp_rw [seminorm_single]
        _ ≤ ∑ i : Fin N, ‖v - w‖ * A (i : ℕ) k :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
              (norm_le_pi_norm (v - w) i) (h.isKotheMatrix.nonneg (i : ℕ) k)
        _ = (∑ i : Fin N, A (i : ℕ) k) * ‖v - w‖ := by rw [← Finset.mul_sum, mul_comm]
        _ ≤ L * ‖v - w‖ := mul_le_mul_of_nonneg_right (by simp [L]) (norm_nonneg _)
    have hπ_tot : TotallyBounded (π '' B) :=
      ((NormedSpace.isVonNBounded_iff 𝕜).mp
        (hB_bdd.image π)).isCompact_closure.totallyBounded.subset subset_closure
    obtain ⟨t₀, ht₀_sub, ht₀_fin, ht₀_cov⟩ :=
      Metric.finite_approx_of_totallyBounded hπ_tot ((ε / 4) / L) (div_pos (by positivity) hL_pos)
    choose liftY hliftY_mem hliftY_eq using fun w : t₀ ↦ ht₀_sub w.2
    have _ : Finite t₀ := ht₀_fin.to_subtype
    refine ⟨Set.range liftY, Set.finite_range liftY, fun x hxB ↦ ?_⟩
    obtain ⟨w, hwt₀, hxw⟩ := Set.mem_iUnion₂.mp (ht₀_cov ⟨x, hxB, rfl⟩)
    let y := liftY ⟨w, hwt₀⟩
    refine Set.mem_iUnion₂.mpr ⟨y, ⟨⟨w, hwt₀⟩, rfl⟩, ?_⟩
    change seminorm 𝕜 A 1 k (x - y) < ε
    rw [Metric.mem_ball, dist_eq_norm] at hxw
    rw [show x - y = (x - ι (π x)) + ((ι (π x) - ι (π y)) - (y - ι (π y))) by abel]
    calc seminorm 𝕜 A 1 k ((x - ι (π x)) + ((ι (π x) - ι (π y)) - (y - ι (π y))))
        ≤ seminorm 𝕜 A 1 k (x - ι (π x)) +
            (seminorm 𝕜 A 1 k (ι (π x) - ι (π y)) + seminorm 𝕜 A 1 k (y - ι (π y))) :=
          (map_add_le_add _ _ _).trans (add_le_add le_rfl (map_sub_le_add _ _ _))
      _ ≤ ε / 4 + (L * ‖π x - π y‖ + ε / 4) := by
          rw [hsplit x, hsplit y]
          exact add_le_add (htail x hxB)
            (add_le_add (hι_lip (π x) (π y)) (htail y (hliftY_mem ⟨w, hwt₀⟩)))
      _ < ε / 4 + (L * ((ε / 4) / L) + ε / 4) := by
          rw [hliftY_eq ⟨w, hwt₀⟩]; linarith [mul_lt_mul_of_pos_left hxw hL_pos]
      _ = 3 * (ε / 4) := by rw [mul_div_cancel₀ _ hL_pos.ne']; ring
      _ < ε := by linarith

end MontelCriterion

/-! ### 3. Köthe sequence dual `DualSeq 𝕜 A` and canonical strong-dual isomorphism -/

section SequenceDual

/-- Membership predicate `IsDualSeq 𝕜 A y` for the Köthe sequence dual $\lambda_1(A)^\times$. -/
def IsDualSeq (𝕜 : Type*) [RCLike 𝕜] (A : ℕ → ℕ → ℝ) (y : ℕ → 𝕜) : Prop :=
  ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖y n‖ ≤ C * A n k

/-- Definitional unfolding of `KotheSeqSpace.IsDualSeq`. -/
theorem isDualSeq_def (𝕜 : Type*) [RCLike 𝕜] (A : ℕ → ℕ → ℝ) (y : ℕ → 𝕜) :
    IsDualSeq 𝕜 A y = (∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖y n‖ ≤ C * A n k) := by rfl

@[simp, grind =]
theorem isDualSeq_iff {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ} {y : ℕ → 𝕜} :
    IsDualSeq 𝕜 A y ↔ ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖y n‖ ≤ C * A n k := Iff.rfl

/-- For strictly positive `A`, `IsDualSeq 𝕜 A y` holds iff `{‖y n‖ / A n k | n : ℕ}` is bounded
above in `ℝ` for some `k : ℕ`. -/
theorem isDualSeq_iff_bddAbove_div {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ}
    (hpos : ∀ n k, 0 < A n k) {y : ℕ → 𝕜} :
    IsDualSeq 𝕜 A y ↔ ∃ k : ℕ, BddAbove (Set.range fun n : ℕ ↦ ‖y n‖ / A n k) := by
  refine ⟨fun ⟨k, C, _, hC⟩ ↦
    ⟨k, C, by rintro _ ⟨n, rfl⟩; exact (div_le_iff₀ (hpos n k)).mpr (hC n)⟩, ?_⟩
  rintro ⟨k, M, hM⟩
  exact ⟨k, max M 0, le_max_right M 0, fun n ↦
    (div_le_iff₀ (hpos n k)).mp ((hM (Set.mem_range_self n)).trans (le_max_left M 0))⟩

/-- The **Köthe sequence dual** $\lambda_1(A)^\times$ over `[RCLike 𝕜]` and `A : ℕ → ℕ → ℝ`. -/
@[ext]
structure DualSeq (𝕜 : Type*) [RCLike 𝕜] (A : ℕ → ℕ → ℝ) where
  /-- The underlying scalar sequence `ℕ → 𝕜`. -/
  toFun : ℕ → 𝕜
  /-- Proof that `toFun` satisfies `IsDualSeq 𝕜 A`. -/
  mem : IsDualSeq 𝕜 A toFun

namespace DualSeq

variable {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ}

/-- Coercion of `DualSeq 𝕜 A` to `ℕ → 𝕜`. -/
instance instCoeFun : CoeFun (DualSeq 𝕜 A) (fun _ ↦ ℕ → 𝕜) := ⟨DualSeq.toFun⟩

@[simp] theorem coe_mk (f : ℕ → 𝕜) (hf : IsDualSeq 𝕜 A f) :
    ⇑(DualSeq.mk f hf : DualSeq 𝕜 A) = f := by rfl

/-- Coordinatewise extensionality for `DualSeq 𝕜 A`. -/
theorem ext_of_forall {u v : DualSeq 𝕜 A} (h : ∀ n : ℕ, u n = v n) : u = v :=
  DualSeq.ext (funext h)

/-- Zero element of `DualSeq 𝕜 A`. -/
instance instZero : Zero (DualSeq 𝕜 A) := ⟨⟨0, isDualSeq_iff.mpr ⟨0, 0, le_rfl, fun _ ↦ by simp⟩⟩⟩

/-- Inhabited instance for `DualSeq 𝕜 A`. -/
instance instInhabited : Inhabited (DualSeq 𝕜 A) := ⟨0⟩

@[simp, grind =] theorem coe_zero (n : ℕ) : (0 : DualSeq 𝕜 A) n = 0 := by rfl

/-- Coordinatewise addition on `DualSeq 𝕜 A`. -/
instance instAdd [h : ValidParams A 1] : Add (DualSeq 𝕜 A) where
  add u v := ⟨u.toFun + v.toFun, by
    obtain ⟨k₁, C₁, hC₁, hu⟩ := u.mem; obtain ⟨k₂, C₂, hC₂, hv⟩ := v.mem
    refine ⟨max k₁ k₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun n ↦ ?_⟩
    calc ‖u n + v n‖
        ≤ C₁ * A n k₁ + C₂ * A n k₂ := (norm_add_le _ _).trans (add_le_add (hu n) (hv n))
      _ ≤ C₁ * A n (max k₁ k₂) + C₂ * A n (max k₁ k₂) :=
          add_le_add (mul_le_mul_of_nonneg_left (h.isKotheMatrix.monotone n (le_max_left _ _)) hC₁)
            (mul_le_mul_of_nonneg_left (h.isKotheMatrix.monotone n (le_max_right _ _)) hC₂)
      _ = (C₁ + C₂) * A n (max k₁ k₂) := (add_mul C₁ C₂ _).symm⟩

@[simp, grind =]
theorem coe_add [ValidParams A 1] (u v : DualSeq 𝕜 A) (n : ℕ) : (u + v) n = u n + v n := by rfl

/-- Coordinatewise negation on `DualSeq 𝕜 A`. -/
instance instNeg : Neg (DualSeq 𝕜 A) where
  neg u := ⟨-u.toFun, by
    obtain ⟨k, C, hC, hu⟩ := u.mem
    exact ⟨k, C, hC, fun n ↦ by simpa only [Pi.neg_apply, norm_neg] using hu n⟩⟩

@[simp, grind =] theorem coe_neg (u : DualSeq 𝕜 A) (n : ℕ) : (-u) n = -u n := by rfl

/-- Coordinatewise subtraction on `DualSeq 𝕜 A`. -/
instance instSub [ValidParams A 1] : Sub (DualSeq 𝕜 A) := ⟨fun u v ↦ u + -v⟩

@[simp, grind =]
theorem coe_sub [ValidParams A 1] (u v : DualSeq 𝕜 A) (n : ℕ) : (u - v) n = u n - v n :=
  (sub_eq_add_neg (u n) (v n)).symm

/-- Coordinatewise scalar multiplication on `DualSeq 𝕜 A`. -/
instance instSMul {R : Type*} [Semiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜] :
    SMul R (DualSeq 𝕜 A) where
  smul r u := ⟨fun n ↦ r • u.toFun n, by
    obtain ⟨k, C, hC, hu⟩ := u.mem
    refine ⟨k, ‖r • (1 : 𝕜)‖ * C, mul_nonneg (norm_nonneg _) hC, fun n ↦ ?_⟩
    dsimp only
    rw [show r • u.toFun n = (r • (1 : 𝕜)) * u.toFun n by rw [smul_mul_assoc, one_mul],
      norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _)⟩

@[simp, grind =] theorem coe_smul {R : Type*} [Semiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜]
    (r : R) (u : DualSeq 𝕜 A) (n : ℕ) : (r • u) n = r • u n := by rfl

/-- Additive commutative group structure on `DualSeq 𝕜 A`. -/
instance instAddCommGroup [ValidParams A 1] : AddCommGroup (DualSeq 𝕜 A) :=
  Function.Injective.addCommGroup (fun u : DualSeq 𝕜 A ↦ (u : ℕ → 𝕜))
    (fun _ _ h ↦ DualSeq.ext h) (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun u v ↦ funext fun n ↦ coe_sub u v n) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

@[simp, grind =]
theorem coe_sum [ValidParams A 1] {ι : Type*} (s : Finset ι) (f : ι → DualSeq 𝕜 A) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coe_zero]
  | insert i s his ih => simp [his, coe_add, ih]

/-- Module structure on `DualSeq 𝕜 A`. -/
instance instModule {R : Type*} [Semiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜]
    [ValidParams A 1] : Module R (DualSeq 𝕜 A) :=
  Function.Injective.module R
    { toFun := fun u : DualSeq 𝕜 A ↦ (u : ℕ → 𝕜)
      map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
    (fun _ _ h ↦ DualSeq.ext h) (fun _ _ ↦ by rfl)

/-- Scalar tower instance on `DualSeq 𝕜 A`. -/
instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ 𝕜] [Module R₂ 𝕜] [IsScalarTower R₁ 𝕜 𝕜] [IsScalarTower R₂ 𝕜 𝕜]
    [IsScalarTower R₁ R₂ 𝕜] : IsScalarTower R₁ R₂ (DualSeq 𝕜 A) where
  smul_assoc r₁ r₂ u := ext_of_forall fun n ↦ by simp [coe_smul, smul_assoc]

end DualSeq

/-- Every coordinatewise product `n ↦ x n * y n` between `x : KotheSeqSpace 𝕜 A 1` and
`y : DualSeq 𝕜 A` is absolutely summable. -/
theorem summable_mul_dualSeq {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ}
    (y : DualSeq 𝕜 A) (x : KotheSeqSpace 𝕜 A 1) :
    Summable (fun n : ℕ ↦ ‖x n * y n‖) := by
  obtain ⟨k, C, _, hy⟩ := y.mem
  refine ((summable_norm_mul_of_mem_one x.mem k).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  calc ‖x n * y n‖ = ‖x n‖ * ‖y n‖ := norm_mul _ _
    _ ≤ ‖x n‖ * (C * A n k) := mul_le_mul_of_nonneg_left (hy n) (norm_nonneg _)
    _ = C * (‖x n‖ * A n k) := by ring

/-- Canonical bilinear pairing `⟨y, x⟩ = ∑' n, x n * y n` between `DualSeq 𝕜 A` and
`KotheSeqSpace 𝕜 A 1`. -/
noncomputable def dualPairing {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ}
    (y : DualSeq 𝕜 A) (x : KotheSeqSpace 𝕜 A 1) : 𝕜 :=
  ∑' n : ℕ, x n * y n

/-- Definitional unfolding of `KotheSeqSpace.dualPairing`. -/
theorem dualPairing_def {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ}
    (y : DualSeq 𝕜 A) (x : KotheSeqSpace 𝕜 A 1) :
    dualPairing y x = ∑' n : ℕ, x n * y n := by rfl

/-- Unconditional series convergence of `dualPairing y x`. -/
theorem hasSum_dualPairing {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ}
    (y : DualSeq 𝕜 A) (x : KotheSeqSpace 𝕜 A 1) :
    HasSum (fun n : ℕ ↦ x n * y n) (dualPairing y x) :=
  (summable_mul_dualSeq y x).of_norm.hasSum

@[simp, grind =]
theorem dualPairing_single {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ} [ValidParams A 1]
    (y : DualSeq 𝕜 A) (n : ℕ) (c : 𝕜) :
    dualPairing y (single (A := A) (p := 1) n c) = c * y n := by
  rw [dualPairing_def, tsum_eq_single n]
  · rw [single_apply_self]
  · intro m hmn; rw [single_apply_ne hmn, zero_mul]

private lemma norm_dualPairing_le {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ} [ValidParams A 1]
    {y : DualSeq 𝕜 A} {k : ℕ} {C : ℝ} (hy : ∀ n : ℕ, ‖y n‖ ≤ C * A n k)
    (x : KotheSeqSpace 𝕜 A 1) :
    ‖dualPairing y x‖ ≤ C * seminorm 𝕜 A 1 k x := by
  rw [dualPairing_def, seminorm_one_eq_tsum]
  calc ‖∑' n : ℕ, x n * y n‖
      ≤ ∑' n : ℕ, ‖x n * y n‖ := norm_tsum_le_tsum_norm (summable_mul_dualSeq y x)
    _ ≤ ∑' n : ℕ, C * (‖x n‖ * A n k) :=
        (summable_mul_dualSeq y x).tsum_le_tsum
          (fun n ↦ by
            calc ‖x n * y n‖ = ‖x n‖ * ‖y n‖ := norm_mul _ _
              _ ≤ ‖x n‖ * (C * A n k) := mul_le_mul_of_nonneg_left (hy n) (norm_nonneg _)
              _ = C * (‖x n‖ * A n k) := by ring)
          ((summable_norm_mul_of_mem_one x.mem k).mul_left C)
    _ = C * ∑' n : ℕ, ‖x n‖ * A n k := tsum_mul_left

private lemma isDualSeq_of_strongDual {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ} [ValidParams A 1]
    (φ : StrongDual 𝕜 (KotheSeqSpace 𝕜 A 1)) :
    IsDualSeq 𝕜 A (fun n : ℕ ↦ φ (single (A := A) (p := 1) n (1 : 𝕜))) := by
  obtain ⟨s, C, hC⟩ :=
    Seminorm.bound_of_continuous (withSeminorms 𝕜 A 1)
      ((normSeminorm 𝕜 𝕜).comp φ.toLinearMap) (continuous_norm.comp φ.continuous)
  obtain ⟨m, hm⟩ := (isDirectedSeminormFamily (𝕜 := 𝕜) (A := A) (p := 1)).exists_finset_sup_le s
  refine ⟨m, C, C.coe_nonneg, fun n ↦ ?_⟩
  have hn := hC.2 (single (A := A) (p := 1) n (1 : 𝕜))
  simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, coe_normSeminorm, FunLike.coe_smul,
    NNReal.smul_def] at hn
  exact hn.trans ((mul_le_mul_of_nonneg_left (hm _) C.coe_nonneg).trans_eq
    (by rw [seminorm_single, norm_one, one_mul]))

/-- **Canonical duality isomorphism** `DualSeq 𝕜 A ≃ₗ[𝕜] StrongDual 𝕜 (KotheSeqSpace 𝕜 A 1)`
sending `y` to `x ↦ ∑' n, x n * y n` and `φ` to `n ↦ φ (single n 1)`. -/
noncomputable def dualLinearEquiv (𝕜 : Type*) [RCLike 𝕜] (A : ℕ → ℕ → ℝ) [ValidParams A 1] :
    DualSeq 𝕜 A ≃ₗ[𝕜] StrongDual 𝕜 (KotheSeqSpace 𝕜 A 1) :=
  let toCLM : DualSeq 𝕜 A → StrongDual 𝕜 (KotheSeqSpace 𝕜 A 1) := fun y ↦
    let f : KotheSeqSpace 𝕜 A 1 →ₗ[𝕜] 𝕜 :=
      { toFun := dualPairing y
        map_add' := fun x₁ x₂ ↦
          (hasSum_dualPairing y (x₁ + x₂)).unique
            (((hasSum_dualPairing y x₁).add (hasSum_dualPairing y x₂)).congr_fun fun n ↦
              add_mul (x₁ n) (x₂ n) (y n))
        map_smul' := fun c x ↦
          (hasSum_dualPairing y (c • x)).unique
            (((hasSum_dualPairing y x).const_smul c).congr_fun fun n ↦ by
              simp [coe_smul, smul_eq_mul, mul_assoc]) }
    { __ := f
      cont := by
        obtain ⟨k, C, hC, hy⟩ := y.mem
        exact (withSeminorms 𝕜 A 1).continuous_normedSpace_rng 𝕜 f
          ⟨{k}, C.toNNReal, fun x ↦ by
            simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton,
              FunLike.coe_smul, NNReal.smul_def, Real.coe_toNNReal _ hC]
            exact norm_dualPairing_le hy x⟩ }
  let toLM : DualSeq 𝕜 A →ₗ[𝕜] StrongDual 𝕜 (KotheSeqSpace 𝕜 A 1) :=
    { toFun := toCLM
      map_add' := fun y₁ y₂ ↦ by
        ext x; change dualPairing (y₁ + y₂) x = dualPairing y₁ x + dualPairing y₂ x
        exact (hasSum_dualPairing (y₁ + y₂) x).unique
          (((hasSum_dualPairing y₁ x).add (hasSum_dualPairing y₂ x)).congr_fun fun n ↦ by
            rw [DualSeq.coe_add, mul_add])
      map_smul' := fun c y ↦ by
        ext x; change dualPairing (c • y) x = c * dualPairing y x
        exact (hasSum_dualPairing (c • y) x).unique
          (((hasSum_dualPairing y x).const_smul c).congr_fun fun n ↦ by
            simp [DualSeq.coe_smul, smul_eq_mul, mul_left_comm]) }
  let invLM : StrongDual 𝕜 (KotheSeqSpace 𝕜 A 1) →ₗ[𝕜] DualSeq 𝕜 A :=
    { toFun := fun φ ↦ ⟨fun n ↦ φ (single (A := A) (p := 1) n (1 : 𝕜)), isDualSeq_of_strongDual φ⟩
      map_add' := fun φ₁ φ₂ ↦ DualSeq.ext_of_forall fun n ↦ by simp [DualSeq.coe_add]
      map_smul' := fun c φ ↦ DualSeq.ext_of_forall fun n ↦ by simp [DualSeq.coe_smul] }
  LinearEquiv.ofLinearMap toLM invLM
    (by
      ext φ x; change dualPairing (invLM φ) x = φ x
      refine (hasSum_dualPairing (invLM φ) x).unique
        (((hasSum_smul_single_one x).map φ φ.continuous).congr_fun fun n ↦ ?_)
      simp [invLM, map_smul, smul_eq_mul])
    (by
      ext y n; change dualPairing y (single (A := A) (p := 1) n (1 : 𝕜)) = y n
      rw [dualPairing_single, one_mul])

@[simp, grind =]
theorem dualLinearEquiv_apply {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ} [ValidParams A 1]
    (y : DualSeq 𝕜 A) (x : KotheSeqSpace 𝕜 A 1) :
    dualLinearEquiv 𝕜 A y x = dualPairing y x := by rfl

/-- Evaluation of `dualLinearEquiv 𝕜 A y` on `single n c`. -/
theorem dualLinearEquiv_apply_single {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ} [ValidParams A 1]
    (y : DualSeq 𝕜 A) (n : ℕ) (c : 𝕜) :
    dualLinearEquiv 𝕜 A y (single (A := A) (p := 1) n c) = c * y n := by simp

@[simp, grind =]
theorem dualLinearEquiv_symm_apply {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ} [ValidParams A 1]
    (φ : StrongDual 𝕜 (KotheSeqSpace 𝕜 A 1)) (n : ℕ) :
    (dualLinearEquiv 𝕜 A).symm φ n = φ (single (A := A) (p := 1) n (1 : 𝕜)) := by rfl

end SequenceDual

/-! ### 4. Power series spaces $\Lambda_1(\alpha)$ and $\Lambda_\infty(\alpha)$ -/

section PowerSeriesSpaces

/-- An **exponent sequence** (`IsPowerSeriesExp α`) is a nondecreasing nonnegative sequence
`α : ℕ → ℝ` tending to `+∞`. -/
def IsPowerSeriesExp (α : ℕ → ℝ) : Prop := (∀ n, 0 ≤ α n) ∧ Monotone α ∧ Tendsto α atTop atTop

/-- Definitional unfolding of `KotheSeqSpace.IsPowerSeriesExp`. -/
theorem isPowerSeriesExp_def (α : ℕ → ℝ) :
    IsPowerSeriesExp α = ((∀ n, 0 ≤ α n) ∧ Monotone α ∧ Tendsto α atTop atTop) := by rfl

@[simp, grind =] theorem isPowerSeriesExp_iff {α : ℕ → ℝ} :
    IsPowerSeriesExp α ↔ (∀ n, 0 ≤ α n) ∧ Monotone α ∧ Tendsto α atTop atTop := Iff.rfl

/-- Every term of an exponent sequence is nonnegative. -/
theorem IsPowerSeriesExp.nonneg {α : ℕ → ℝ} (hα : IsPowerSeriesExp α) (n : ℕ) : 0 ≤ α n := hα.1 n

/-- An exponent sequence is monotone nondecreasing. -/
theorem IsPowerSeriesExp.monotone {α : ℕ → ℝ} (hα : IsPowerSeriesExp α) : Monotone α := hα.2.1

/-- An exponent sequence diverges to `+∞`. -/
theorem IsPowerSeriesExp.tendsto_atTop {α : ℕ → ℝ} (hα : IsPowerSeriesExp α) :
    Tendsto α atTop atTop := hα.2.2

/-- **Stability** (`IsStableExp α`) of a sequence `α : ℕ → ℝ` via `kotheRatio`. -/
def IsStableExp (α : ℕ → ℝ) : Prop := (⨆ n : ℕ, kotheRatio (α (2 * n + 1)) (α n)) < ⊤

/-- Definitional unfolding of `KotheSeqSpace.IsStableExp`. -/
theorem isStableExp_def (α : ℕ → ℝ) :
    IsStableExp α = ((⨆ n : ℕ, kotheRatio (α (2 * n + 1)) (α n)) < ⊤) := by rfl

@[simp, grind =] theorem isStableExp_iff {α : ℕ → ℝ} :
    IsStableExp α ↔ (⨆ n : ℕ, kotheRatio (α (2 * n + 1)) (α n)) < ⊤ := Iff.rfl

/-- A nonnegative stable sequence satisfies `α (2 * n + 1) ≤ M * α n` for some integer `M ≥ 1`. -/
theorem IsStableExp.exists_nat_bound {α : ℕ → ℝ} (h0 : ∀ n, 0 ≤ α n) (h : IsStableExp α) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ n : ℕ, α (2 * n + 1) ≤ (M : ℝ) * α n := by
  have hmul : (⨆ n : ℕ, kotheRatio (α (2 * n + 1) * 1) (α n)) < ⊤ := by
    simpa only [isStableExp_iff, mul_one] using h
  obtain ⟨C, _, hC⟩ := (iSup_kotheRatio_mul_lt_top_iff (fun n ↦ h0 (2 * n + 1)) h0
    (fun _ ↦ zero_le_one)).mp hmul
  refine ⟨max (Nat.ceil C) 1, le_max_right _ _, fun n ↦ ?_⟩
  have hle : C ≤ (max (Nat.ceil C) 1 : ℕ) :=
    (Nat.le_ceil C).trans (Nat.cast_le.mpr (le_max_left _ _))
  exact (by simpa only [mul_one] using hC n : α (2 * n + 1) ≤ C * α n).trans
    (mul_le_mul_of_nonneg_right hle (h0 n))

/-- For nonnegative `α`, `IsStableExp α` holds iff `α (2 * n + 1) ≤ M * α n` for some `M ≥ 1`. -/
theorem isStableExp_iff_exists_nat_bound {α : ℕ → ℝ} (h0 : ∀ n, 0 ≤ α n) :
    IsStableExp α ↔ ∃ M : ℕ, 1 ≤ M ∧ ∀ n : ℕ, α (2 * n + 1) ≤ (M : ℝ) * α n := by
  refine ⟨fun h ↦ h.exists_nat_bound h0, fun ⟨M, _, hM⟩ ↦ isStableExp_iff.mpr ?_⟩
  simpa only [mul_one] using (iSup_kotheRatio_mul_lt_top_iff (fun n ↦ h0 (2 * n + 1)) h0
    (fun _ ↦ zero_le_one)).mpr ⟨M, Nat.cast_nonneg M, fun n ↦ by simpa only [mul_one] using hM n⟩

/-- First stability inequality: if `α` is monotone and `α (2 * k + 1) ≤ M * α k`, then
`α j ≤ M * α (j - n)` whenever `2 * n + 1 ≤ j`. -/
theorem le_mul_sub_of_two_mul_lt {α : ℕ → ℝ} (hmono : Monotone α) {M : ℕ}
    (hstab : ∀ k : ℕ, α (2 * k + 1) ≤ (M : ℝ) * α k) {n j : ℕ} (hj : 2 * n + 1 ≤ j) :
    α j ≤ (M : ℝ) * α (j - n) :=
  (hmono (by omega : j ≤ 2 * (j - n) + 1)).trans (hstab (j - n))

/-- Second stability inequality: if `α` is nonnegative and monotone and
`α (2 * k + 1) ≤ M * α k`, then `α n ≤ M * (α (n - j) + α j)` for all `j, n : ℕ`. -/
theorem le_mul_add_sub {α : ℕ → ℝ} (h0 : ∀ k, 0 ≤ α k) (hmono : Monotone α) {M : ℕ}
    (hstab : ∀ k : ℕ, α (2 * k + 1) ≤ (M : ℝ) * α k) (j n : ℕ) :
    α n ≤ (M : ℝ) * (α (n - j) + α j) := by
  by_cases h : 2 * j + 1 ≤ n
  · exact (le_mul_sub_of_two_mul_lt hmono hstab h).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (h0 j)) (Nat.cast_nonneg M))
  · exact (hmono (by omega : n ≤ 2 * j + 1)).trans ((hstab j).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (h0 (n - j))) (Nat.cast_nonneg M)))

/-- The **finite-type power series Köthe matrix** `A n k = exp(-max 0 (α n) / (k + 1))`. -/
noncomputable def powerSeriesFiniteMatrix (α : ℕ → ℝ) (n k : ℕ) : ℝ :=
  Real.exp (-max 0 (α n) / (k + 1 : ℝ))

/-- Definitional unfolding of `KotheSeqSpace.powerSeriesFiniteMatrix`. -/
theorem powerSeriesFiniteMatrix_def (α : ℕ → ℝ) (n k : ℕ) :
    powerSeriesFiniteMatrix α n k = Real.exp (-max 0 (α n) / (k + 1 : ℝ)) := by rfl

@[simp, grind =] theorem powerSeriesFiniteMatrix_apply_of_nonneg {α : ℕ → ℝ} {n : ℕ}
    (h : 0 ≤ α n) (k : ℕ) : powerSeriesFiniteMatrix α n k = Real.exp (-α n / (k + 1 : ℝ)) := by
  rw [powerSeriesFiniteMatrix_def, max_eq_right h]

/-- Every entry of `powerSeriesFiniteMatrix α` is strictly positive. -/
theorem pos_powerSeriesFiniteMatrix (α : ℕ → ℝ) (n k : ℕ) : 0 < powerSeriesFiniteMatrix α n k :=
  Real.exp_pos _

/-- `powerSeriesFiniteMatrix α` is unconditionally a Köthe matrix for any `α : ℕ → ℝ`. -/
theorem isKotheMatrix_powerSeriesFiniteMatrix (α : ℕ → ℝ) :
    IsKotheMatrix (powerSeriesFiniteMatrix α) := by
  refine ⟨fun n k ↦ (pos_powerSeriesFiniteMatrix α n k).le, fun n k m hkm ↦ ?_,
    fun n ↦ ⟨0, pos_powerSeriesFiniteMatrix α n 0⟩⟩
  rw [powerSeriesFiniteMatrix_def, powerSeriesFiniteMatrix_def, Real.exp_le_exp,
    neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (le_max_left 0 (α n)) (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hkm 1)

/-- Canonical `ValidParams` instance for `powerSeriesFiniteMatrix α` at `p = 1`. -/
instance instValidParamsPowerSeriesFinite (α : ℕ → ℝ) :
    ValidParams (powerSeriesFiniteMatrix α) 1 :=
  ⟨isKotheMatrix_powerSeriesFiniteMatrix α, Or.inr le_rfl⟩

/-- The **infinite-type power series Köthe matrix** `A n k = exp((k + 1) * max 0 (α n))`. -/
noncomputable def powerSeriesInfiniteMatrix (α : ℕ → ℝ) (n k : ℕ) : ℝ :=
  Real.exp ((k + 1 : ℝ) * max 0 (α n))

/-- Definitional unfolding of `KotheSeqSpace.powerSeriesInfiniteMatrix`. -/
theorem powerSeriesInfiniteMatrix_def (α : ℕ → ℝ) (n k : ℕ) :
    powerSeriesInfiniteMatrix α n k = Real.exp ((k + 1 : ℝ) * max 0 (α n)) := by rfl

@[simp, grind =] theorem powerSeriesInfiniteMatrix_apply_of_nonneg {α : ℕ → ℝ} {n : ℕ}
    (h : 0 ≤ α n) (k : ℕ) : powerSeriesInfiniteMatrix α n k = Real.exp ((k + 1 : ℝ) * α n) := by
  rw [powerSeriesInfiniteMatrix_def, max_eq_right h]

/-- Every entry of `powerSeriesInfiniteMatrix α` is strictly positive. -/
theorem pos_powerSeriesInfiniteMatrix (α : ℕ → ℝ) (n k : ℕ) :
    0 < powerSeriesInfiniteMatrix α n k := Real.exp_pos _

/-- `powerSeriesInfiniteMatrix α` is unconditionally a Köthe matrix for any `α : ℕ → ℝ`. -/
theorem isKotheMatrix_powerSeriesInfiniteMatrix (α : ℕ → ℝ) :
    IsKotheMatrix (powerSeriesInfiniteMatrix α) := by
  refine ⟨fun n k ↦ (pos_powerSeriesInfiniteMatrix α n k).le, fun n k m hkm ↦ ?_,
    fun n ↦ ⟨0, pos_powerSeriesInfiniteMatrix α n 0⟩⟩
  rw [powerSeriesInfiniteMatrix_def, powerSeriesInfiniteMatrix_def, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hkm 1)
    (le_max_left 0 (α n))

/-- Canonical `ValidParams` instance for `powerSeriesInfiniteMatrix α` at `p = 1`. -/
instance instValidParamsPowerSeriesInfinite (α : ℕ → ℝ) :
    ValidParams (powerSeriesInfiniteMatrix α) 1 :=
  ⟨isKotheMatrix_powerSeriesInfiniteMatrix α, Or.inr le_rfl⟩

/-- The **power series space of finite type** $\Lambda_1(\alpha) = \lambda_1(a^{(1)})$. -/
abbrev PowerSeriesFinite (𝕜 : Type*) [RCLike 𝕜] (α : ℕ → ℝ) : Type _ :=
  KotheSeqSpace 𝕜 (powerSeriesFiniteMatrix α) 1

/-- The **power series space of infinite type** $\Lambda_\infty(\alpha)$. -/
abbrev PowerSeriesInfinite (𝕜 : Type*) [RCLike 𝕜] (α : ℕ → ℝ) : Type _ :=
  KotheSeqSpace 𝕜 (powerSeriesInfiniteMatrix α) 1

/-- The sequence dual $\Lambda_1(\alpha)^\times$ of `PowerSeriesFinite 𝕜 α`. -/
abbrev PowerSeriesFiniteDual (𝕜 : Type*) [RCLike 𝕜] (α : ℕ → ℝ) : Type _ :=
  DualSeq 𝕜 (powerSeriesFiniteMatrix α)

/-- The sequence dual $\Lambda_\infty(\alpha)^\times$ of `PowerSeriesInfinite 𝕜 α`. -/
abbrev PowerSeriesInfiniteDual (𝕜 : Type*) [RCLike 𝕜] (α : ℕ → ℝ) : Type _ :=
  DualSeq 𝕜 (powerSeriesInfiniteMatrix α)

/-- For any exponent sequence `α`, `powerSeriesFiniteMatrix α` is a Montel matrix. -/
theorem isMontelMatrix_powerSeriesFinite {α : ℕ → ℝ} (hα : IsPowerSeriesExp α) :
    IsMontelMatrix (powerSeriesFiniteMatrix α) := by
  intro k I hI _ hall
  obtain ⟨C, hC_pos, hC⟩ := hall (k + 1)
  have hd_pos : 0 < (k + 1 : ℝ) * ((k + 1 : ℝ) + 1) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hα.tendsto_atTop.eventually_ge_atTop (((k + 1 : ℝ) * ((k + 1 : ℝ) + 1)) * (Real.log C + 1)))
  obtain ⟨n, hnI, hn_gt⟩ := hI.exists_gt N
  have hn_bound := hC n hnI
  rw [powerSeriesFiniteMatrix_apply_of_nonneg (hα.nonneg n),
    powerSeriesFiniteMatrix_apply_of_nonneg (hα.nonneg n)] at hn_bound
  push_cast at hn_bound
  have hdiv : Real.exp (α n / ((k + 1 : ℝ) * ((k + 1 : ℝ) + 1))) ≤ C := by
    have hle := (div_le_iff₀ (Real.exp_pos (-α n / (k + 1 : ℝ)))).mpr hn_bound
    rw [← Real.exp_sub] at hle
    refine le_trans (le_of_eq (congrArg Real.exp ?_)) hle
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hk2 : (k + 1 : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have hlarge : Real.log C + 1 ≤ α n / ((k + 1 : ℝ) * ((k + 1 : ℝ) + 1)) :=
    (le_div_iff₀ hd_pos).mpr (by rw [mul_comm]; exact hN n hn_gt.le)
  have hgt : C < Real.exp (α n / ((k + 1 : ℝ) * ((k + 1 : ℝ) + 1))) := by
    rw [← Real.exp_log hC_pos]
    exact (Real.exp_lt_exp.mpr (lt_add_one _)).trans_le (Real.exp_le_exp.mpr hlarge)
  linarith

/-- For any exponent sequence `α`, `powerSeriesInfiniteMatrix α` is a Montel matrix. -/
theorem isMontelMatrix_powerSeriesInfinite {α : ℕ → ℝ} (hα : IsPowerSeriesExp α) :
    IsMontelMatrix (powerSeriesInfiniteMatrix α) := by
  intro k I hI _ hall
  obtain ⟨C, hC_pos, hC⟩ := hall (k + 1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hα.tendsto_atTop.eventually_ge_atTop (Real.log C + 1))
  obtain ⟨n, hnI, hn_gt⟩ := hI.exists_gt N
  have hn_bound := hC n hnI
  rw [powerSeriesInfiniteMatrix_apply_of_nonneg (hα.nonneg n),
    powerSeriesInfiniteMatrix_apply_of_nonneg (hα.nonneg n)] at hn_bound
  push_cast at hn_bound
  have hdiv : Real.exp (α n) ≤ C := by
    have hle := (div_le_iff₀ (Real.exp_pos ((k + 1 : ℝ) * α n))).mpr hn_bound
    rw [← Real.exp_sub] at hle
    exact (le_of_eq (congrArg Real.exp (by ring))).trans hle
  have hgt : C < Real.exp (α n) := by
    rw [← Real.exp_log hC_pos]
    exact (Real.exp_lt_exp.mpr (lt_add_one _)).trans_le (Real.exp_le_exp.mpr (hN n hn_gt.le))
  linarith

/-- Every finite-type power series space `PowerSeriesFinite 𝕜 α` over an exponent sequence `α` is
a Montel space. -/
theorem montelSpace_powerSeriesFinite (𝕜 : Type*) [RCLike 𝕜] {α : ℕ → ℝ}
    (hα : IsPowerSeriesExp α) : MontelSpace 𝕜 (PowerSeriesFinite 𝕜 α) :=
  (montelSpace_iff_isMontelMatrix 𝕜 (powerSeriesFiniteMatrix α)).mpr
    (isMontelMatrix_powerSeriesFinite hα)

/-- Every infinite-type power series space `PowerSeriesInfinite 𝕜 α` over an exponent sequence `α`
is a Montel space. -/
theorem montelSpace_powerSeriesInfinite (𝕜 : Type*) [RCLike 𝕜] {α : ℕ → ℝ}
    (hα : IsPowerSeriesExp α) : MontelSpace 𝕜 (PowerSeriesInfinite 𝕜 α) :=
  (montelSpace_iff_isMontelMatrix 𝕜 (powerSeriesInfiniteMatrix α)).mpr
    (isMontelMatrix_powerSeriesInfinite hα)

private lemma nat_add_one_mul_exp_le_tsum {f : ℕ → ℝ} (hf : Antitone f)
    (hsum : Summable (fun j : ℕ ↦ Real.exp (f j))) (n : ℕ) :
    (n + 1 : ℝ) * Real.exp (f n) ≤ ∑' j : ℕ, Real.exp (f j) := by
  calc (n + 1 : ℝ) * Real.exp (f n)
      = ∑ _j ∈ Finset.range (n + 1), Real.exp (f n) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    _ ≤ ∑ j ∈ Finset.range (n + 1), Real.exp (f j) :=
        Finset.sum_le_sum fun j hj ↦
          Real.exp_le_exp.mpr (hf (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    _ ≤ ∑' j : ℕ, Real.exp (f j) :=
        hsum.sum_le_tsum (Finset.range (n + 1)) fun _ _ ↦ (Real.exp_pos _).le

private lemma summable_inv_nat_add_one_sq :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (2 : ℕ))⁻¹) := by
  have h1 := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  rw [← summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1] at h1
  exact h1.congr fun n ↦ by simp [one_div, Nat.cast_add, Nat.cast_one]

private lemma exp_neg_two_mul_log_nat_add_one (n : ℕ) :
    Real.exp (-2 * Real.log (n + 1 : ℝ)) = ((n + 1 : ℝ) ^ (2 : ℕ))⁻¹ := by
  have hpos : 0 < (n + 1 : ℝ) := by positivity
  rw [show -2 * Real.log (n + 1 : ℝ) = -((2 : ℕ) • Real.log (n + 1 : ℝ)) by
      rw [nsmul_eq_mul]; norm_num,
    Real.exp_neg, Real.exp_nsmul, Real.exp_log hpos]

/-- **Nuclearity series criterion for $\Lambda_\infty(\alpha)$**: `PowerSeriesInfinite 𝕜 α` is
nuclear iff `∑' n, exp(-m * α n)` converges for some integer `m ≥ 1`. -/
theorem isNuclearSpace_powerSeriesInfinite_iff_exists_summable (𝕜 : Type*) [RCLike 𝕜]
    {α : ℕ → ℝ} (hα : IsPowerSeriesExp α) :
    IsNuclearSpace 𝕜 (PowerSeriesInfinite 𝕜 α) ↔
      ∃ m : ℕ, 1 ≤ m ∧ Summable (fun n : ℕ ↦ Real.exp (-(m : ℝ) * α n)) := by
  rw [isNuclearSpace_iff_summable_div 𝕜 (pos_powerSeriesInfiniteMatrix α)]
  refine ⟨fun h ↦ ?_, fun ⟨m, _, hsum⟩ k ↦ ⟨k + m, Nat.le_add_right k m, hsum.congr fun n ↦ ?_⟩⟩
  · obtain ⟨m, _, hsum⟩ := h 0
    have hsum' : Summable (fun n : ℕ ↦ Real.exp (-(m : ℝ) * α n)) := hsum.congr fun n ↦ by
      rw [powerSeriesInfiniteMatrix_apply_of_nonneg (hα.nonneg n),
        powerSeriesInfiniteMatrix_apply_of_nonneg (hα.nonneg n), ← Real.exp_sub]
      congr 1; push_cast; ring
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, summable_const_iff] at hsum'
      exact absurd hsum' one_ne_zero
    · exact ⟨m, hm_pos, hsum'⟩
  · rw [powerSeriesInfiniteMatrix_apply_of_nonneg (hα.nonneg n),
      powerSeriesInfiniteMatrix_apply_of_nonneg (hα.nonneg n), ← Real.exp_sub]
    congr 1; push_cast; ring

/-- Finite-sum exponential domination for nuclear infinite-type power series spaces. -/
theorem exists_sum_exp_le_of_isNuclearSpace_powerSeriesInfinite {𝕜 : Type*} [RCLike 𝕜]
    {α : ℕ → ℝ} (hα : IsPowerSeriesExp α) (hnuc : IsNuclearSpace 𝕜 (PowerSeriesInfinite 𝕜 α)) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ D : ℝ, 0 < D ∧
      ∀ (p n : ℕ), ∑ j ∈ Finset.range (n + 1), Real.exp ((p + 1 : ℝ) * α j) ≤
        D * Real.exp ((p + 1 + m : ℝ) * α n) := by
  obtain ⟨m, hm1, hsum⟩ := (isNuclearSpace_powerSeriesInfinite_iff_exists_summable 𝕜 hα).mp hnuc
  let S := ∑' j : ℕ, Real.exp (-(m : ℝ) * α j)
  refine ⟨m, hm1, S, lt_of_lt_of_le (Real.exp_pos _) (hsum.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le),
    fun p n ↦ ?_⟩
  calc ∑ j ∈ Finset.range (n + 1), Real.exp ((p + 1 : ℝ) * α j)
      ≤ ∑ j ∈ Finset.range (n + 1),
          Real.exp ((p + 1 + m : ℝ) * α n) * Real.exp (-(m : ℝ) * α j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        have hjn := hα.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        linarith [mul_le_mul_of_nonneg_left hjn (by positivity : (0 : ℝ) ≤ (p + 1 + m : ℝ))]
    _ = Real.exp ((p + 1 + m : ℝ) * α n) * ∑ j ∈ Finset.range (n + 1), Real.exp (-(m : ℝ) * α j) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp ((p + 1 + m : ℝ) * α n) * S :=
        mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum (Finset.range (n + 1)) fun _ _ ↦ (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = S * Real.exp ((p + 1 + m : ℝ) * α n) := mul_comm _ _

/-- **Logarithmic nuclearity criterion for $\Lambda_\infty(\alpha)$** when `∀ n, 0 < α n`. -/
theorem isNuclearSpace_powerSeriesInfinite_iff_bddAbove_log_div (𝕜 : Type*) [RCLike 𝕜]
    {α : ℕ → ℝ} (hα : IsPowerSeriesExp α) (hpos : ∀ n, 0 < α n) :
    IsNuclearSpace 𝕜 (PowerSeriesInfinite 𝕜 α) ↔
      BddAbove (Set.range fun n : ℕ ↦ Real.log (n + 1 : ℝ) / α n) := by
  rw [isNuclearSpace_powerSeriesInfinite_iff_exists_summable 𝕜 hα]
  constructor
  · rintro ⟨m, _, hsum⟩
    let S := max (∑' j : ℕ, Real.exp (-(m : ℝ) * α j)) 1
    have hS1 : 1 ≤ S := le_max_right _ _
    refine ⟨Real.log S / α 0 + m, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn_le : (n + 1 : ℝ) * Real.exp (-(m : ℝ) * α n) ≤ S :=
      (nat_add_one_mul_exp_le_tsum
        (fun i j hij ↦ by
          have := mul_le_mul_of_nonneg_left (hα.monotone hij) (Nat.cast_nonneg (α := ℝ) m)
          linarith) hsum n).trans (le_max_left _ _)
    have hn_exp : (n + 1 : ℝ) ≤ S * Real.exp ((m : ℝ) * α n) := by
      have hmul := mul_le_mul_of_nonneg_right hn_le (Real.exp_pos ((m : ℝ) * α n)).le
      rwa [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    have hlog : Real.log (n + 1 : ℝ) ≤ Real.log S + (m : ℝ) * α n :=
      (Real.log_le_log (by positivity) hn_exp).trans_eq
        (by rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp])
    rw [div_le_iff₀ (hpos n), add_mul]
    refine hlog.trans (add_le_add_left ?_ _)
    calc Real.log S = (Real.log S / α 0) * α 0 := (div_mul_cancel₀ _ (hpos 0).ne').symm
      _ ≤ (Real.log S / α 0) * α n :=
          mul_le_mul_of_nonneg_left (hα.monotone (Nat.zero_le n))
            (div_nonneg (Real.log_nonneg hS1) (hpos 0).le)
  · rintro ⟨B, hB⟩
    let K : ℕ := Nat.ceil (max B 0) + 1
    refine ⟨2 * K, by omega, summable_inv_nat_add_one_sq.of_nonneg_of_le
      (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_⟩
    have hBn : Real.log (n + 1 : ℝ) / α n ≤ (K : ℝ) :=
      (hB (Set.mem_range_self n)).trans
        ((le_max_left B 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)))
    have hlog_le : Real.log (n + 1 : ℝ) ≤ (K : ℝ) * α n := (div_le_iff₀ (hpos n)).mp hBn
    rw [← exp_neg_two_mul_log_nat_add_one n, Real.exp_le_exp]; push_cast; linarith

/-- **Nuclearity series criterion for $\Lambda_1(\alpha)$**: `PowerSeriesFinite 𝕜 α` is nuclear iff
`∑' n, exp(-α n / (k + 1))` converges for every `k : ℕ`. -/
theorem isNuclearSpace_powerSeriesFinite_iff_forall_summable (𝕜 : Type*) [RCLike 𝕜]
    {α : ℕ → ℝ} (hα : IsPowerSeriesExp α) :
    IsNuclearSpace 𝕜 (PowerSeriesFinite 𝕜 α) ↔
      ∀ k : ℕ, Summable (fun n : ℕ ↦ Real.exp (-α n / (k + 1 : ℝ))) := by
  rw [isNuclearSpace_iff_summable_div 𝕜 (pos_powerSeriesFiniteMatrix α)]
  refine ⟨fun h k ↦ ?_, fun h k ↦ ⟨2 * k + 1, by omega, (h (2 * k + 1)).congr fun n ↦ ?_⟩⟩
  · obtain ⟨m, _, hsum⟩ := h k
    refine hsum.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
    rw [powerSeriesFiniteMatrix_apply_of_nonneg (hα.nonneg n),
      powerSeriesFiniteMatrix_apply_of_nonneg (hα.nonneg n), ← Real.exp_sub, Real.exp_le_exp]
    linarith [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hα.nonneg n))
      (by positivity : 0 ≤ (m + 1 : ℝ))]
  · rw [powerSeriesFiniteMatrix_apply_of_nonneg (hα.nonneg n),
      powerSeriesFiniteMatrix_apply_of_nonneg (hα.nonneg n), ← Real.exp_sub]
    congr 1
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    rw [show ((2 * k + 1 : ℕ) + 1 : ℝ) = 2 * (k + 1 : ℝ) by push_cast; ring]
    field_simp; ring

/-- Monomial-exponential bound for nuclear finite-type power series spaces. -/
theorem exists_nat_mul_exp_le_of_isNuclearSpace_powerSeriesFinite {𝕜 : Type*} [RCLike 𝕜]
    {α : ℕ → ℝ} (hα : IsPowerSeriesExp α) (hnuc : IsNuclearSpace 𝕜 (PowerSeriesFinite 𝕜 α))
    (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧
      ∀ n : ℕ, (n + 1 : ℝ) * Real.exp (-α n / (k + 1 : ℝ)) ≤
        D * Real.exp (-α n / (2 * (k + 1 : ℝ))) := by
  have hsum := ((isNuclearSpace_powerSeriesFinite_iff_forall_summable 𝕜 hα).mp hnuc) (2 * k + 1)
  have h2k : ((2 * k + 1 : ℕ) + 1 : ℝ) = 2 * (k + 1 : ℝ) := by push_cast; ring
  let D := ∑' j : ℕ, Real.exp (-α j / ((2 * k + 1 : ℕ) + 1 : ℝ))
  refine ⟨D, lt_of_lt_of_le (Real.exp_pos _) (hsum.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le),
    fun n ↦ ?_⟩
  have hn_half : (n + 1 : ℝ) * Real.exp (-α n / (2 * (k + 1 : ℝ))) ≤ D := by
    rw [← h2k]
    exact nat_add_one_mul_exp_le_tsum
      (fun i j hij ↦ div_le_div_of_nonneg_right (neg_le_neg (hα.monotone hij)) (by positivity))
      hsum n
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  rw [show Real.exp (-α n / (k + 1 : ℝ)) =
      Real.exp (-α n / (2 * (k + 1 : ℝ))) * Real.exp (-α n / (2 * (k + 1 : ℝ))) by
      rw [← Real.exp_add]; congr 1; field_simp; ring, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn_half (Real.exp_pos _).le

/-- **Logarithmic nuclearity criterion for $\Lambda_1(\alpha)$**: `PowerSeriesFinite 𝕜 α` is
nuclear iff `log (n + 1) / α n → 0` as `n → ∞`. -/
theorem isNuclearSpace_powerSeriesFinite_iff_tendsto_log_div (𝕜 : Type*) [RCLike 𝕜]
    {α : ℕ → ℝ} (hα : IsPowerSeriesExp α) :
    IsNuclearSpace 𝕜 (PowerSeriesFinite 𝕜 α) ↔
      Tendsto (fun n : ℕ ↦ Real.log (n + 1 : ℝ) / α n) atTop (𝓝 0) := by
  rw [isNuclearSpace_powerSeriesFinite_iff_forall_summable 𝕜 hα]
  constructor
  · intro hsum; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨k, hk_lt⟩ := exists_nat_one_div_lt (half_pos hε)
    let S := max (∑' j : ℕ, Real.exp (-α j / (k + 1 : ℝ))) 1
    have hS1 : 1 ≤ S := le_max_right _ _
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hα.tendsto_atTop.eventually_ge_atTop (max 1 (2 * Real.log S / ε + 1)))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hα_ge := hN n hn
    have hα_pos : 0 < α n := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hα_ge)
    have hn1_ge : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hn1_ge) hα_pos.le)]
    have hn_le : (n + 1 : ℝ) * Real.exp (-α n / (k + 1 : ℝ)) ≤ S :=
      (nat_add_one_mul_exp_le_tsum
        (fun i j hij ↦ div_le_div_of_nonneg_right (neg_le_neg (hα.monotone hij)) (by positivity))
        (hsum k) n).trans (le_max_left _ _)
    have hn_exp : (n + 1 : ℝ) ≤ S * Real.exp (α n / (k + 1 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hn_le (Real.exp_pos (α n / (k + 1 : ℝ))).le
      rwa [mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    have hlog : Real.log (n + 1 : ℝ) ≤ Real.log S + α n / (k + 1 : ℝ) :=
      (Real.log_le_log (by positivity) hn_exp).trans_eq
        (by rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp])
    have h1 : Real.log S / α n < ε / 2 := by
      rw [div_lt_iff₀ hα_pos]
      have h2 : 2 * Real.log S / ε + 1 ≤ α n := (le_max_right _ _).trans hα_ge
      have h3 := mul_lt_mul_of_pos_right (lt_of_lt_of_le (lt_add_one (2 * Real.log S / ε)) h2) hε
      rw [div_mul_cancel₀ _ hε.ne'] at h3; linarith
    calc Real.log (n + 1 : ℝ) / α n
        ≤ (Real.log S + α n / (k + 1 : ℝ)) / α n := div_le_div_of_nonneg_right hlog hα_pos.le
      _ = Real.log S / α n + 1 / (k + 1 : ℝ) := by
          rw [add_div, div_right_comm, div_self hα_pos.ne']
      _ < ε / 2 + ε / 2 := add_lt_add h1 hk_lt
      _ = ε := add_halves ε
  · intro htend k
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((hα.tendsto_atTop.eventually_gt_atTop 0).and
        ((tendsto_order.mp htend).2 (1 / (2 * (k + 1 : ℝ))) (by positivity)))
    rw [← summable_nat_add_iff N]
    refine ((summable_nat_add_iff N).mpr summable_inv_nat_add_one_sq).of_nonneg_of_le
      (fun _ ↦ (Real.exp_pos _).le) fun m ↦ ?_
    obtain ⟨hα_pos, hdiv_lt⟩ := hN (m + N) (Nat.le_add_left N m)
    rw [← exp_neg_two_mul_log_nat_add_one (m + N), Real.exp_le_exp, neg_div]
    have h1 : Real.log ((m + N : ℕ) + 1 : ℝ) < α (m + N) / (2 * (k + 1 : ℝ)) := by
      have := (div_lt_iff₀ hα_pos).mp hdiv_lt
      linarith [show 1 / (2 * (k + 1 : ℝ)) * α (m + N) = α (m + N) / (2 * (k + 1 : ℝ)) by ring]
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have h2 := mul_lt_mul_of_pos_left h1 zero_lt_two
    rw [show 2 * (α (m + N) / (2 * (k + 1 : ℝ))) = α (m + N) / (k + 1 : ℝ) by field_simp] at h2
    linarith

/-! ### Standard linear and logarithmic exponent sequences -/

/-- The standard linear exponent sequence `natPowerExp n = n + 1`. -/
def natPowerExp (n : ℕ) : ℝ := (n + 1 : ℝ)

/-- Definitional unfolding of `KotheSeqSpace.natPowerExp`. -/
theorem natPowerExp_def (n : ℕ) : natPowerExp n = (n + 1 : ℝ) := by rfl

@[simp, grind =]
theorem natPowerExp_apply (n : ℕ) : natPowerExp n = (n + 1 : ℝ) := by rfl

/-- `natPowerExp` is an exponent sequence. -/
theorem isPowerSeriesExp_natPowerExp : IsPowerSeriesExp natPowerExp := by
  refine ⟨fun n ↦ ?_, fun m n hmn ↦ ?_, ?_⟩
  · rw [natPowerExp_apply]; positivity
  · rw [natPowerExp_apply, natPowerExp_apply]; exact_mod_cast Nat.add_le_add_right hmn 1
  · exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- `natPowerExp` is stable (`natPowerExp (2 * n + 1) = 2 * natPowerExp n`). -/
theorem isStableExp_natPowerExp : IsStableExp natPowerExp :=
  (isStableExp_iff_exists_nat_bound isPowerSeriesExp_natPowerExp.nonneg).mpr
    ⟨2, by omega, fun n ↦ by simp only [natPowerExp_apply]; push_cast; linarith⟩

/-- `PowerSeriesFinite 𝕜 natPowerExp` is Montel over `𝕜`. -/
instance instMontelSpacePowerSeriesFiniteNat {𝕜 : Type*} [RCLike 𝕜] :
    MontelSpace 𝕜 (PowerSeriesFinite 𝕜 natPowerExp) :=
  montelSpace_powerSeriesFinite 𝕜 isPowerSeriesExp_natPowerExp

/-- `PowerSeriesInfinite 𝕜 natPowerExp` is Montel over `𝕜`. -/
instance instMontelSpacePowerSeriesInfiniteNat {𝕜 : Type*} [RCLike 𝕜] :
    MontelSpace 𝕜 (PowerSeriesInfinite 𝕜 natPowerExp) :=
  montelSpace_powerSeriesInfinite 𝕜 isPowerSeriesExp_natPowerExp

/-- `PowerSeriesFinite 𝕜 natPowerExp` is nuclear over `𝕜`. -/
instance instIsNuclearSpacePowerSeriesFiniteNat {𝕜 : Type*} [RCLike 𝕜] :
    IsNuclearSpace 𝕜 (PowerSeriesFinite 𝕜 natPowerExp) := by
  rw [isNuclearSpace_powerSeriesFinite_iff_forall_summable 𝕜 isPowerSeriesExp_natPowerExp]
  intro k
  let r := Real.exp (-1 / (k + 1 : ℝ))
  have hr_lt : r < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left r).congr fun n ↦ ?_
  simp only [natPowerExp_apply, r, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- `PowerSeriesInfinite 𝕜 natPowerExp` is nuclear over `𝕜`. -/
instance instIsNuclearSpacePowerSeriesInfiniteNat {𝕜 : Type*} [RCLike 𝕜] :
    IsNuclearSpace 𝕜 (PowerSeriesInfinite 𝕜 natPowerExp) := by
  rw [isNuclearSpace_powerSeriesInfinite_iff_exists_summable 𝕜 isPowerSeriesExp_natPowerExp]
  let r := Real.exp (-1)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨1, le_rfl,
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left r).congr fun n ↦ ?_⟩
  simp only [natPowerExp_apply, Nat.cast_one, r, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- The logarithmic exponent sequence `logPowerExp n = log (n + 2)`. -/
noncomputable def logPowerExp (n : ℕ) : ℝ := Real.log (n + 2 : ℝ)

/-- Definitional unfolding of `KotheSeqSpace.logPowerExp`. -/
theorem logPowerExp_def (n : ℕ) : logPowerExp n = Real.log (n + 2 : ℝ) := by rfl

@[simp, grind =]
theorem logPowerExp_apply (n : ℕ) : logPowerExp n = Real.log (n + 2 : ℝ) := by rfl

/-- `logPowerExp` is an exponent sequence. -/
theorem isPowerSeriesExp_logPowerExp : IsPowerSeriesExp logPowerExp := by
  refine ⟨fun n ↦ ?_, fun m n hmn ↦ ?_,
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)⟩
  · rw [logPowerExp_apply]; exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · rw [logPowerExp_apply, logPowerExp_apply]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)

/-- `PowerSeriesInfinite 𝕜 logPowerExp` is nuclear over `𝕜`. -/
theorem isNuclearSpace_powerSeriesInfinite_logPowerExp (𝕜 : Type*) [RCLike 𝕜] :
    IsNuclearSpace 𝕜 (PowerSeriesInfinite 𝕜 logPowerExp) := by
  rw [isNuclearSpace_powerSeriesInfinite_iff_exists_summable 𝕜 isPowerSeriesExp_logPowerExp]
  refine ⟨2, by omega, ?_⟩
  have hsq : Summable (fun n : ℕ ↦ ((n + 2 : ℝ) ^ (2 : ℕ))⁻¹) :=
    ((summable_nat_add_iff 1).mpr summable_inv_nat_add_one_sq).congr fun n ↦ by push_cast; ring_nf
  refine hsq.congr fun n ↦ ?_
  have hpos : 0 < (n + 2 : ℝ) := by positivity
  rw [logPowerExp_apply, show -(2 : ℕ) * Real.log (n + 2 : ℝ) = -((2 : ℕ) • Real.log (n + 2 : ℝ))
    by rw [nsmul_eq_mul]; ring, Real.exp_neg, Real.exp_nsmul, Real.exp_log hpos]

/-- `PowerSeriesFinite 𝕜 logPowerExp` is **not** nuclear over `𝕜`. -/
theorem not_isNuclearSpace_powerSeriesFinite_logPowerExp (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsNuclearSpace 𝕜 (PowerSeriesFinite 𝕜 logPowerExp) := by
  rw [isNuclearSpace_powerSeriesFinite_iff_forall_summable 𝕜 isPowerSeriesExp_logPowerExp]
  intro h
  have hharm : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 1) := by
    rw [← summable_nat_add_iff 2]
    refine (h 0).congr fun n ↦ ?_
    have hpos : 0 < (n + 2 : ℝ) := by positivity
    rw [logPowerExp_apply, Nat.cast_zero, zero_add, div_one, Real.exp_neg, Real.exp_log hpos]
    push_cast; simp [one_div]
  exact absurd (Real.summable_one_div_nat_pow.mp hharm) (lt_irrefl 1)

/-- Non-vacuous separation witness: `logPowerExp` is an exponent sequence whose finite-type power
series space `PowerSeriesFinite 𝕜 logPowerExp` is Montel over `𝕜` yet not nuclear. -/
theorem isPowerSeriesExp_and_montel_and_not_nuclear_logPowerExp (𝕜 : Type*) [RCLike 𝕜] :
    IsPowerSeriesExp logPowerExp ∧
      MontelSpace 𝕜 (PowerSeriesFinite 𝕜 logPowerExp) ∧
      ¬ IsNuclearSpace 𝕜 (PowerSeriesFinite 𝕜 logPowerExp) :=
  ⟨isPowerSeriesExp_logPowerExp,
    montelSpace_powerSeriesFinite 𝕜 isPowerSeriesExp_logPowerExp,
    not_isNuclearSpace_powerSeriesFinite_logPowerExp 𝕜⟩

end PowerSeriesSpaces

end KotheSeqSpace
