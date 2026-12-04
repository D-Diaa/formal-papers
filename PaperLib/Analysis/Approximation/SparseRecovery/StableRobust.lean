module

public import PaperLib.Analysis.Approximation.SparseRecovery.NullSpaceProperty
public import Mathlib.Analysis.Normed.Lp.LpEquiv

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Best $s$-Term Approximation, Stable & Robust Null Space Properties, and $\ell^1$-Quotient

Reusable compressed sensing recovery infrastructure on `lp (fun _ : ι ↦ 𝕜) 1` (over arbitrary
index sets `ι` and nontrivially normed fields `𝕜`):

1. **Embedding `PaperLib.lp.toL2 : lp (fun _ : ι ↦ E) 1 → lp (fun _ : ι ↦ E) 2`**: continuous
   inclusion of $\ell^1$ into $\ell^2$, norm comparison `‖PaperLib.lp.toL2 x‖ ≤ ‖x‖`, and
   Euclidean finite-support norm evaluation.
2. **Best $s$-term $\ell^1$-approximation error (`PaperLib.NormedSpace.bestSTermL1Error`)**: infimal
   $\ell^1$ distance from `x` to vectors `z` with `l0Encard (z : ι → E) ≤ s`, nonnegativity,
   triangle inequality, and vanishing on $s$-sparse vectors.
3. **Stable Null Space Property (`PaperLib.NormedSpace.HasStableNullSpaceProperty`) and
   Foucart--Rauhut Theorem 4.14 (`PaperLib.NormedSpace.HasStableNullSpaceProperty.norm_sub_le`)**:
   quantitative $\ell^1$ reconstruction error bound
   `‖z - x‖ ≤ ((1 + ρ) / (1 - ρ)) * (‖z‖ - ‖x‖ + 2 * σ_s(x)_1)`.
4. **$\ell^2$-Robust Null Space Property (`PaperLib.NormedSpace.HasRobustL2NullSpaceProperty`) and
   Foucart--Rauhut Theorem 4.25 (`PaperLib.NormedSpace.HasRobustL2NullSpaceProperty.norm_sub_le`,
   `PaperLib.NormedSpace.HasRobustL2NullSpaceProperty.norm_toL2_sub_le`)**: quantitative $\ell^1$
   and $\ell^2$ error bounds under noisy measurements.
5. **$\ell^1$-Quotient Property (`PaperLib.NormedSpace.HasL1QuotientProperty`) and Foucart--Rauhut
   Lemma 11.15 (`PaperLib.NormedSpace.exists_norm_le_and_norm_toL2_le_of_l1Quotient`)**:
   simultaneous $(\ell^2, \ell^1)$-quotient bound from $\ell^2$-robust NSP and $\ell^1$-quotient
   property.

## Main definitions

* `PaperLib.lp.toL2`: continuous inclusion `lp (fun _ : ι ↦ E) 1 → lp (fun _ : ι ↦ E) 2`.
* `PaperLib.NormedSpace.bestSTermL1Error`: best $s$-term $\ell^1$-approximation error.
* `PaperLib.NormedSpace.HasStableNullSpaceProperty`: stable null space property of order `s` with
  constant `ρ`.
* `PaperLib.NormedSpace.HasRobustL2NullSpaceProperty`: $\ell^2$-robust null space property of
  order `s` with constants `ρ, τ`.
* `PaperLib.NormedSpace.HasL1QuotientProperty`: $\ell^1$-quotient property with parameters
  `sStar, d`.

## Main results

* `PaperLib.lp.norm_toL2_le`, `PaperLib.lp.norm_toL2_restrictL1_eq_sqrt_sum`,
  `PaperLib.lp.norm_toL2_restrictL1_mono`: norm estimates for `lp.toL2`.
* `PaperLib.NormedSpace.bestSTermL1Error_nonneg`, `PaperLib.NormedSpace.bestSTermL1Error_le`,
  `PaperLib.NormedSpace.bestSTermL1Error_eq_zero_of_l0Encard_le`,
  `PaperLib.NormedSpace.bestSTermL1Error_mono`, `PaperLib.NormedSpace.bestSTermL1Error_add_le`,
  `PaperLib.NormedSpace.bestSTermL1Error_add_le_norm`: properties of `bestSTermL1Error`.
* `PaperLib.NormedSpace.HasStableNullSpaceProperty.hasNullSpaceProperty`,
  `PaperLib.NormedSpace.HasStableNullSpaceProperty.norm_sub_le`: Foucart--Rauhut Theorem 4.14.
* `PaperLib.NormedSpace.hasRobustL2NullSpaceProperty_of_card_eq`,
  `PaperLib.NormedSpace.HasRobustL2NullSpaceProperty.hasStableNullSpaceProperty`,
  `PaperLib.NormedSpace.HasRobustL2NullSpaceProperty.norm_sub_le`,
  `PaperLib.NormedSpace.HasRobustL2NullSpaceProperty.norm_toL2_sub_le`: Foucart--Rauhut
  Theorem 4.25.
* `PaperLib.NormedSpace.exists_norm_le_and_norm_toL2_le_of_l1Quotient`: Foucart--Rauhut
  Lemma 11.15.

## References

* A. Cohen, W. Dahmen, and R. DeVore, *Compressed sensing and best $k$-term approximation*,
  J. Amer. Math. Soc. 22(1) (2008), 211--231, DOI `10.1090/s0894-0347-08-00610-3`.
* E. J. Candès, *The restricted isometry property and its implications for compressed sensing*,
  C. R. Math. Acad. Sci. Paris 346(9--10) (2008), 589--592, DOI `10.1016/j.crma.2008.03.014`.
* E. J. Candès, Y. C. Eldar, D. Needell, and P. Randall, *Compressed sensing with coherent and
  redundant dictionaries*, Appl. Comput. Harmon. Anal. 31(1) (2011), 59--73,
  DOI `10.1016/j.acha.2010.10.002`.
* M. Elad, *Sparse and Redundant Representations*, Springer New York, 2010,
  DOI `10.1007/978-1-4419-7011-4`.
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*,
  Springer New York, 2013, DOI `10.1007/978-0-8176-4948-7`.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace PaperLib.lp

/-! ### Continuous Inclusion `ℓ¹ → ℓ²` -/

section ToL2

variable {ι E : Type*} [NormedAddCommGroup E]

/-- Canonical inclusion of `lp (fun _ : ι ↦ E) 1` into `lp (fun _ : ι ↦ E) 2`. -/
@[expose] noncomputable def toL2 (x : lp (fun _ : ι ↦ E) 1) : lp (fun _ : ι ↦ E) 2 :=
  ⟨(x : ι → E), (lp.memℓp x).of_exponent_ge (by norm_num)⟩

/-- Definitional coordinate formula for `PaperLib.lp.toL2`. -/
lemma toL2_def (x : lp (fun _ : ι ↦ E) 1) : (lp.toL2 x : ι → E) = (x : ι → E) := rfl

@[simp, grind =]
lemma toL2_apply (x : lp (fun _ : ι ↦ E) 1) (i : ι) : lp.toL2 x i = x i := rfl

@[simp, grind =]
lemma toL2_zero : lp.toL2 (0 : lp (fun _ : ι ↦ E) 1) = 0 := by
  ext i
  simp

@[simp, grind =]
lemma toL2_neg (x : lp (fun _ : ι ↦ E) 1) : lp.toL2 (-x) = -lp.toL2 x := by
  ext i
  simp

/-- `lp.toL2` preserves addition. -/
theorem toL2_add (x y : lp (fun _ : ι ↦ E) 1) : lp.toL2 (x + y) = lp.toL2 x + lp.toL2 y := by
  ext i
  simp

/-- `lp.toL2` preserves subtraction. -/
theorem toL2_sub (x y : lp (fun _ : ι ↦ E) 1) : lp.toL2 (x - y) = lp.toL2 x - lp.toL2 y := by
  ext i
  simp

/-- `lp.toL2` preserves scalar multiplication. -/
theorem toL2_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (a : 𝕜) (x : lp (fun _ : ι ↦ E) 1) : lp.toL2 (a • x) = a • lp.toL2 x := by
  ext i
  simp

/-- The `ℓ²` norm of `lp.toL2 x` is bounded above by the `ℓ¹` norm `‖x‖`. -/
theorem norm_toL2_le (x : lp (fun _ : ι ↦ E) 1) : ‖lp.toL2 x‖ ≤ ‖x‖ :=
  lp.norm_le_norm_of_exponent_le (p := 1) (q := 2) (by norm_num) (by norm_num) (fun _ ↦ rfl)

/-- On a finite subset `M : Finset ι`, `‖lp.toL2 (lp.restrictL1 (M : Set ι) x)‖` equals
`√(∑ i ∈ M, ‖x i‖ ^ 2)`. -/
theorem norm_toL2_restrictL1_eq_sqrt_sum (M : Finset ι) (x : lp (fun _ : ι ↦ E) 1) :
    ‖lp.toL2 (lp.restrictL1 (M : Set ι) x)‖ = √(∑ i ∈ M, ‖x i‖ ^ 2) := by
  classical
  have hsum_apply : ∀ (F : Finset ι) (i : ι),
      (∑ j ∈ F, lp.single (2 : ℝ≥0∞) j (x j)) i =
        ∑ j ∈ F, (lp.single (2 : ℝ≥0∞) j (x j)) i := by
    intro F i
    induction F using Finset.induction_on with
    | empty => simp
    | insert a F ha ih =>
        rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, Finset.sum_insert ha, ih]
  have heq : lp.toL2 (lp.restrictL1 (M : Set ι) x) = ∑ i ∈ M, lp.single 2 i (x i) := by
    ext i
    rw [toL2_apply, restrictL1_apply, hsum_apply M i]
    by_cases hi : i ∈ M
    · rw [Set.indicator_of_mem hi, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        exact lp.single_apply_ne (E := fun _ : ι ↦ E) 2 j (x j) hji.symm
      · intro hnot
        exact (hnot hi).elim
    · rw [Set.indicator_of_notMem hi]
      exact (Finset.sum_eq_zero fun j hj ↦
        lp.single_apply_ne (E := fun _ : ι ↦ E) 2 j (x j)
          (fun h : i = j ↦ hi (h.symm ▸ hj))).symm
  rw [heq, ← Real.sqrt_sq (norm_nonneg _), lp.norm_sum_single_sq]

/-- Monotonicity of `‖lp.toL2 (lp.restrictL1 M x)‖` under subset inclusion `M₁ ⊆ M₂`. -/
theorem norm_toL2_restrictL1_mono {M₁ M₂ : Set ι} (hM : M₁ ⊆ M₂)
    (x : lp (fun _ : ι ↦ E) 1) :
    ‖lp.toL2 (lp.restrictL1 M₁ x)‖ ≤ ‖lp.toL2 (lp.restrictL1 M₂ x)‖ := by
  classical
  refine lp.norm_mono (p := 2) (by norm_num) fun i ↦ ?_
  simp only [toL2_apply, restrictL1_apply]
  by_cases hi1 : i ∈ M₁
  · simp [hi1, hM hi1]
  · simp [hi1]

end ToL2

end PaperLib.lp

namespace PaperLib.NormedSpace

/-! ### Best $s$-Term $\ell^1$-Approximation Error -/

section BestApproximation

variable {ι E : Type*} [NormedAddCommGroup E]

/-- Best $s$-term $\ell^1$-approximation error `σ_s(x)_1` of `x : lp (fun _ : ι ↦ E) 1`, defined
as the infimum of `‖x - z‖` over all `z : lp (fun _ : ι ↦ E) 1` with `l0Encard (z : ι → E) ≤ s`. -/
@[expose] noncomputable def bestSTermL1Error (x : lp (fun _ : ι ↦ E) 1) (s : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ z : lp (fun _ : ι ↦ E) 1, l0Encard (z : ι → E) ≤ s ∧ r = ‖x - z‖}

/-- Definitional formula for `PaperLib.NormedSpace.bestSTermL1Error`. -/
lemma bestSTermL1Error_def (x : lp (fun _ : ι ↦ E) 1) (s : ℕ) :
    bestSTermL1Error x s =
      sInf {r : ℝ | ∃ z : lp (fun _ : ι ↦ E) 1, l0Encard (z : ι → E) ≤ s ∧ r = ‖x - z‖} :=
  rfl

private lemma bestSTermL1Error_set_nonempty (x : lp (fun _ : ι ↦ E) 1) (s : ℕ) :
    {r : ℝ | ∃ z : lp (fun _ : ι ↦ E) 1, l0Encard (z : ι → E) ≤ s ∧ r = ‖x - z‖}.Nonempty :=
  ⟨‖x - 0‖, 0, by rw [lp.coeFn_zero, l0Encard_zero]; exact zero_le, rfl⟩

private lemma bestSTermL1Error_set_bddBelow (x : lp (fun _ : ι ↦ E) 1) (s : ℕ) :
    BddBelow {r : ℝ | ∃ z : lp (fun _ : ι ↦ E) 1, l0Encard (z : ι → E) ≤ s ∧ r = ‖x - z‖} :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩

/-- `bestSTermL1Error x s` is always non-negative. -/
theorem bestSTermL1Error_nonneg (x : lp (fun _ : ι ↦ E) 1) (s : ℕ) :
    0 ≤ bestSTermL1Error x s :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Any `s`-sparse vector `z` bounds `bestSTermL1Error x s` from above by `‖x - z‖`. -/
theorem bestSTermL1Error_le {x z : lp (fun _ : ι ↦ E) 1} {s : ℕ}
    (hz : l0Encard (z : ι → E) ≤ s) :
    bestSTermL1Error x s ≤ ‖x - z‖ :=
  csInf_le (bestSTermL1Error_set_bddBelow x s) ⟨z, hz, rfl⟩

/-- Any `s`-sparse vector `x` has `bestSTermL1Error x s = 0`. -/
@[simp, grind =]
theorem bestSTermL1Error_eq_zero_of_l0Encard_le {x : lp (fun _ : ι ↦ E) 1} {s : ℕ}
    (hx : l0Encard (x : ι → E) ≤ s) :
    bestSTermL1Error x s = 0 := by
  have hle := bestSTermL1Error_le (x := x) hx
  rw [sub_self, norm_zero] at hle
  exact le_antisymm hle (bestSTermL1Error_nonneg x s)

/-- Monotonicity of `bestSTermL1Error x s` in the sparsity level `s`. -/
theorem bestSTermL1Error_mono (x : lp (fun _ : ι ↦ E) 1) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    bestSTermL1Error x s₂ ≤ bestSTermL1Error x s₁ := by
  refine le_csInf (bestSTermL1Error_set_nonempty x s₁) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact bestSTermL1Error_le (hz.trans (Nat.cast_le.mpr hs))

/-- Subadditivity of `bestSTermL1Error`: `σ_{s₁ + s₂}(x + y)_1 ≤ σ_{s₁}(x)_1 + σ_{s₂}(y)_1`. -/
theorem bestSTermL1Error_add_le (x y : lp (fun _ : ι ↦ E) 1) (s₁ s₂ : ℕ) :
    bestSTermL1Error (x + y) (s₁ + s₂) ≤ bestSTermL1Error x s₁ + bestSTermL1Error y s₂ := by
  have h1 : ∀ z₂ : lp (fun _ : ι ↦ E) 1, l0Encard (z₂ : ι → E) ≤ s₂ →
      bestSTermL1Error (x + y) (s₁ + s₂) - ‖y - z₂‖ ≤ bestSTermL1Error x s₁ := by
    intro z₂ hz₂
    refine le_csInf (bestSTermL1Error_set_nonempty x s₁) ?_
    rintro _ ⟨z₁, hz₁, rfl⟩
    have hcard : l0Encard ((z₁ + z₂ : lp (fun _ : ι ↦ E) 1) : ι → E) ≤ (s₁ + s₂ : ℕ) := by
      rw [Nat.cast_add]
      exact (l0Encard_add_le (z₁ : ι → E) (z₂ : ι → E)).trans (add_le_add hz₁ hz₂)
    have hle := bestSTermL1Error_le (x := x + y) hcard
    have hnorm : ‖(x + y) - (z₁ + z₂)‖ ≤ ‖x - z₁‖ + ‖y - z₂‖ := by
      rw [show (x + y) - (z₁ + z₂) = (x - z₁) + (y - z₂) by abel]
      exact norm_add_le _ _
    linarith
  have h2 : bestSTermL1Error (x + y) (s₁ + s₂) - bestSTermL1Error x s₁ ≤
      bestSTermL1Error y s₂ := by
    refine le_csInf (bestSTermL1Error_set_nonempty y s₂) ?_
    rintro _ ⟨z₂, hz₂, rfl⟩
    linarith [h1 z₂ hz₂]
  linarith

/-- Perturbation bound `σ_s(x + y)_1 ≤ σ_s(x)_1 + ‖y‖` for best $s$-term $\ell^1$ error. -/
theorem bestSTermL1Error_add_le_norm (x y : lp (fun _ : ι ↦ E) 1) (s : ℕ) :
    bestSTermL1Error (x + y) s ≤ bestSTermL1Error x s + ‖y‖ := by
  have h := bestSTermL1Error_add_le x y s 0
  rw [add_zero] at h
  have hy0 : bestSTermL1Error y 0 ≤ ‖y - 0‖ :=
    bestSTermL1Error_le (x := y) (z := 0) (by rw [lp.coeFn_zero, l0Encard_zero]; exact zero_le)
  rw [sub_zero] at hy0
  linarith

end BestApproximation

/-! ### Top-$s$ Coordinate Selection and Splitting Helpers -/

section Helpers

private lemma norm_restrictL1_compl_sub_le {ι E : Type*} [NormedAddCommGroup E]
    (M : Set ι) (x z : lp (fun _ : ι ↦ E) 1) :
    ‖lp.restrictL1 Mᶜ (z - x)‖ ≤
      ‖z‖ - ‖x‖ + ‖lp.restrictL1 M (z - x)‖ + 2 * ‖lp.restrictL1 Mᶜ x‖ := by
  have hz := lp.norm_restrictL1_add_compl M z
  have hx := lp.norm_restrictL1_add_compl M x
  have hM : ‖lp.restrictL1 M x‖ - ‖lp.restrictL1 M (z - x)‖ ≤ ‖lp.restrictL1 M z‖ := by
    have hsub : lp.restrictL1 M x - lp.restrictL1 M z = -lp.restrictL1 M (z - x) := by
      rw [← lp.restrictL1_sub, ← lp.restrictL1_neg, neg_sub]
    have hnorm := norm_sub_norm_le (lp.restrictL1 M x) (lp.restrictL1 M z)
    rw [hsub, norm_neg] at hnorm
    linarith
  have hMc : ‖lp.restrictL1 Mᶜ (z - x)‖ - ‖lp.restrictL1 Mᶜ x‖ ≤ ‖lp.restrictL1 Mᶜ z‖ := by
    rw [lp.restrictL1_sub]
    linarith [norm_sub_le (lp.restrictL1 Mᶜ z) (lp.restrictL1 Mᶜ x)]
  linarith

private lemma norm_restrictL1_compl_le_of_l0Encard {ι E : Type*} [NormedAddCommGroup E]
    {x u : lp (fun _ : ι ↦ E) 1} {s : ℕ} (hu : l0Encard (u : ι → E) ≤ s) :
    let M : Set ι := Function.support (u : ι → E)
    M.encard ≤ s ∧ ‖lp.restrictL1 Mᶜ x‖ ≤ ‖x - u‖ := by
  intro M
  refine ⟨hu, ?_⟩
  have huMc : lp.restrictL1 Mᶜ u = 0 :=
    lp.restrictL1_compl_eq_zero_of_support_subset Subset.rfl
  have heq : lp.restrictL1 Mᶜ x = lp.restrictL1 Mᶜ (x - u) := by
    rw [lp.restrictL1_sub, huMc, sub_zero]
  rw [heq]
  exact lp.norm_restrictL1_le Mᶜ (x - u)

private lemma exists_finset_topCard_subset {ι E : Type*} [NormedAddCommGroup E] [DecidableEq ι]
    (v : lp (fun _ : ι ↦ E) 1) (S : Finset ι) (s : ℕ) :
    ∃ M₀ ⊆ S, M₀.card = min s S.card ∧ ∀ i ∈ M₀, ∀ j ∈ S \ M₀, ‖v j‖ ≤ ‖v i‖ := by
  induction s with
  | zero =>
    exact ⟨∅, Finset.empty_subset S, by simp, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
  | succ s ih =>
    obtain ⟨M, hMS, hMcard, hMtop⟩ := ih
    by_cases hcard_lt : M.card < S.card
    · have hne : (S \ M).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [Finset.sdiff_eq_empty_iff_subset] at hemp
        exact (not_le.mpr hcard_lt) (Finset.card_le_card hemp)
      obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image (S \ M) (fun i ↦ ‖v i‖) hne
      have hi₀S : i₀ ∈ S := (Finset.mem_sdiff.mp hi₀_mem).1
      have hi₀M : i₀ ∉ M := (Finset.mem_sdiff.mp hi₀_mem).2
      have hcard_eq : (insert i₀ M).card = min (s + 1) S.card := by
        rw [Finset.card_insert_of_notMem hi₀M, hMcard]
        omega
      refine ⟨insert i₀ M, Finset.insert_subset_iff.mpr ⟨hi₀S, hMS⟩, hcard_eq, fun i hi j hj ↦ ?_⟩
      have hjSM : j ∈ S \ M := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hj).1, fun hjM ↦ (Finset.mem_sdiff.mp hj).2
          (Finset.mem_insert_of_mem hjM)⟩
      rcases Finset.mem_insert.mp hi with rfl | hiM
      · exact hi₀_max j hjSM
      · exact hMtop i hiM j hjSM
    · have hScard_le : S.card ≤ M.card := not_lt.mp hcard_lt
      have hMS_eq : M = S := Finset.eq_of_subset_of_card_le hMS hScard_le
      have hcard_eq : M.card = min (s + 1) S.card := by
        rw [hMS_eq]
        omega
      refine ⟨M, hMS, hcard_eq, fun _ _ j hj ↦ ?_⟩
      exfalso
      rw [hMS_eq, Finset.sdiff_self] at hj
      exact Finset.notMem_empty j hj

private lemma exists_topCard_finset {ι E : Type*} [NormedAddCommGroup E]
    (v : lp (fun _ : ι ↦ E) 1) (s : ℕ) :
    ∃ M₀ : Finset ι, M₀.card ≤ s ∧
      (∀ i ∈ M₀, ∀ j ∉ M₀, ‖v j‖ ≤ ‖v i‖) ∧
      (M₀.card < s → lp.restrictL1 (M₀ : Set ι)ᶜ v = 0) := by
  classical
  by_cases hfin : (Function.support (v : ι → E)).Finite
  · let S : Finset ι := hfin.toFinset
    obtain ⟨M₀, hM₀S, hM₀card, hM₀top⟩ := exists_finset_topCard_subset v S s
    refine ⟨M₀, by omega, fun i hi j hj ↦ ?_, fun hlt ↦ ?_⟩
    · by_cases hjS : j ∈ S
      · exact hM₀top i hi j (Finset.mem_sdiff.mpr ⟨hjS, hj⟩)
      · have hvj : v j = 0 := by
          by_contra hne
          exact hjS (hfin.mem_toFinset.mpr hne)
        rw [hvj, norm_zero]
        exact norm_nonneg _
    · have hSM : S = M₀ := (Finset.eq_of_subset_of_card_le hM₀S (by omega)).symm
      have hsupp : Function.support (v : ι → E) ⊆ (M₀ : Set ι) := by
        intro j hj
        have hjS : j ∈ S := hfin.mem_toFinset.mpr hj
        exact Finset.mem_coe.mpr (hSM ▸ hjS)
      exact lp.restrictL1_compl_eq_zero_of_support_subset hsupp
  · have hsum : Summable fun i : ι ↦ ‖v i‖ := (lp.hasSum_norm_one v).summable
    have htend : Tendsto (fun i : ι ↦ ‖v i‖) cofinite (𝓝 0) := hsum.tendsto_cofinite_zero
    let A : ℕ → Set ι := fun k ↦ {i : ι | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖v i‖}
    have hAfin : ∀ k : ℕ, (A k).Finite := fun k ↦ by
      have hkpos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      have hev : ∀ᶠ i in cofinite, ‖v i‖ < (1 : ℝ) / ((k : ℝ) + 1) :=
        htend (Iio_mem_nhds hkpos)
      have hsub : A k ⊆ {i : ι | ‖v i‖ < (1 : ℝ) / ((k : ℝ) + 1)}ᶜ :=
        fun _ (hi : (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖v _‖) hlt ↦ not_le_of_gt hlt hi
      exact (mem_cofinite.mp hev).subset hsub
    have hex_k : ∃ k : ℕ, s ≤ (hAfin k).toFinset.card := by
      have hinf : (Function.support (v : ι → E)).Infinite := hfin
      obtain ⟨F, hF_sub, hF_card⟩ := hinf.exists_subset_card_eq s
      rcases eq_or_ne s 0 with rfl | hs_ne
      · exact ⟨0, Nat.zero_le _⟩
      · have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image F (fun i ↦ ‖v i‖) hF_ne
        have hj₀_supp : v j₀ ≠ 0 := hF_sub hj₀_mem
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hj₀_supp)
        refine ⟨k, ?_⟩
        rw [← hF_card]
        refine Finset.card_le_card fun i hi ↦ ?_
        rw [(hAfin k).mem_toFinset]
        exact hk.le.trans (hj₀_min i hi)
    obtain ⟨k, hk_card⟩ := hex_k
    let S : Finset ι := (hAfin k).toFinset
    have hkS : s ≤ S.card := hk_card
    obtain ⟨M₀, hM₀S, hM₀card, hM₀top⟩ := exists_finset_topCard_subset v S s
    have hM₀_eq : M₀.card = s := by omega
    refine ⟨M₀, hM₀_eq.le, fun i hi j hj ↦ ?_, fun hlt ↦ by omega⟩
    by_cases hjS : j ∈ S
    · exact hM₀top i hi j (Finset.mem_sdiff.mpr ⟨hjS, hj⟩)
    · have hiS : i ∈ S := hM₀S hi
      have hiA : (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖v i‖ := (hAfin k).mem_toFinset.mp hiS
      have hjA : ¬ ((1 : ℝ) / ((k : ℝ) + 1) ≤ ‖v j‖) := fun h ↦
        hjS ((hAfin k).mem_toFinset.mpr h)
      exact (not_le.mp hjA).le.trans hiA

private lemma finset_sum_sdiff_add_inter {ι : Type*} [DecidableEq ι] (A B : Finset ι)
    (f : ι → ℝ) :
    (∑ i ∈ A \ B, f i) + (∑ i ∈ A ∩ B, f i) = ∑ i ∈ A, f i := by
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]

private lemma norm_restrictL1_le_of_topCard {ι E : Type*} [NormedAddCommGroup E]
    (v : lp (fun _ : ι ↦ E) 1) {M₀ : Finset ι} {s : ℕ}
    (htop : ∀ i ∈ M₀, ∀ j ∉ M₀, ‖v j‖ ≤ ‖v i‖)
    (hemp : M₀.card < s → lp.restrictL1 (M₀ : Set ι)ᶜ v = 0)
    {M₁ : Set ι} (hM₁ : M₁.encard ≤ s) :
    ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ ≤ ‖lp.restrictL1 M₁ᶜ v‖ := by
  classical
  by_cases hlt : M₀.card < s
  · rw [hemp hlt, norm_zero]
    exact norm_nonneg _
  · have hM₀s : s ≤ M₀.card := not_lt.mp hlt
    have hfin₁ : M₁.Finite := Set.finite_of_encard_le_coe hM₁
    let F₁ : Finset ι := hfin₁.toFinset
    have hF₁_card : F₁.card ≤ M₀.card := by
      have h1 : (F₁.card : ℕ∞) ≤ s := by
        rw [← hfin₁.encard_eq_coe_toFinset_card]
        exact hM₁
      exact (Nat.cast_le.mp h1).trans hM₀s
    have hsum_le : ∑ i ∈ F₁, ‖v i‖ ≤ ∑ i ∈ M₀, ‖v i‖ := by
      have h1 : ∑ i ∈ F₁, ‖v i‖ = (∑ i ∈ F₁ ∩ M₀, ‖v i‖) + (∑ i ∈ F₁ \ M₀, ‖v i‖) := by
        rw [add_comm]
        exact (finset_sum_sdiff_add_inter F₁ M₀ fun i ↦ ‖v i‖).symm
      have h2 : ∑ i ∈ M₀, ‖v i‖ = (∑ i ∈ M₀ ∩ F₁, ‖v i‖) + (∑ i ∈ M₀ \ F₁, ‖v i‖) := by
        rw [add_comm]
        exact (finset_sum_sdiff_add_inter M₀ F₁ fun i ↦ ‖v i‖).symm
      rw [h1, h2, Finset.inter_comm F₁ M₀]
      refine add_le_add_right ?_ _
      by_cases hne : (F₁ \ M₀).Nonempty
      · obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image (F₁ \ M₀) (fun i ↦ ‖v i‖) hne
        have hj₀_not : j₀ ∉ M₀ := (Finset.mem_sdiff.mp hj₀_mem).2
        have hdiff_card : (F₁ \ M₀).card ≤ (M₀ \ F₁).card := by
          have hc1 := Finset.card_sdiff_add_card_inter F₁ M₀
          have hc2 := Finset.card_sdiff_add_card_inter M₀ F₁
          rw [Finset.inter_comm F₁ M₀] at hc1
          omega
        calc ∑ i ∈ F₁ \ M₀, ‖v i‖
            ≤ ∑ _ ∈ F₁ \ M₀, ‖v j₀‖ := Finset.sum_le_sum fun i hi ↦ hj₀_max i hi
          _ = ((F₁ \ M₀).card : ℝ) * ‖v j₀‖ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((M₀ \ F₁).card : ℝ) * ‖v j₀‖ := by
              gcongr
          _ = ∑ _ ∈ M₀ \ F₁, ‖v j₀‖ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ M₀ \ F₁, ‖v i‖ := Finset.sum_le_sum fun i hi ↦
              htop i (Finset.mem_sdiff.mp hi).1 j₀ hj₀_not
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hsplit₀ := lp.norm_restrictL1_add_compl (M₀ : Set ι) v
    have hsplit₁ := lp.norm_restrictL1_add_compl M₁ v
    have hF₁_eq : (F₁ : Set ι) = M₁ := hfin₁.coe_toFinset
    have hnorm₁ : ‖lp.restrictL1 M₁ v‖ ≤ ‖lp.restrictL1 (M₀ : Set ι) v‖ := by
      rw [← hF₁_eq, lp.norm_restrictL1_eq_sum F₁ v, lp.norm_restrictL1_eq_sum M₀ v]
      exact hsum_le
    linarith

private lemma norm_toL2_restrictL1_compl_le_of_topCard {ι E : Type*} [NormedAddCommGroup E]
    (v : lp (fun _ : ι ↦ E) 1) {M₀ : Finset ι} {s : ℕ} (hs : 0 < s)
    (hcard : M₀.card ≤ s)
    (htop : ∀ i ∈ M₀, ∀ j ∉ M₀, ‖v j‖ ≤ ‖v i‖)
    (hemp : M₀.card < s → lp.restrictL1 (M₀ : Set ι)ᶜ v = 0)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hbound : ‖lp.restrictL1 (M₀ : Set ι) v‖ / s ≤ C) :
    ‖lp.toL2 (lp.restrictL1 (M₀ : Set ι)ᶜ v)‖ ≤
      √(C * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖) := by
  classical
  refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (Real.sqrt_nonneg _) fun F ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, lp.toL2_apply, lp.restrictL1_apply]
  rw [Real.sq_sqrt (mul_nonneg hC0 (norm_nonneg _))]
  by_cases hlt : M₀.card < s
  · have hzero : ∀ j : ι, (M₀ : Set ι)ᶜ.indicator (v : ι → E) j = 0 := fun j ↦ by
      rw [← lp.restrictL1_apply, hemp hlt, lp.coeFn_zero, Pi.zero_apply]
    simp only [hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    exact mul_nonneg hC0 (norm_nonneg _)
  · have hM₀_eq : M₀.card = s := le_antisymm hcard (not_lt.mp hlt)
    have hpt : ∀ j : ι, ‖(M₀ : Set ι)ᶜ.indicator (v : ι → E) j‖ ≤ C := fun j ↦ by
      by_cases hj : j ∈ M₀
      · have hj' : j ∉ (M₀ : Set ι)ᶜ := fun h ↦ h hj
        rw [Set.indicator_of_notMem hj', norm_zero]
        exact hC0
      · have hj' : j ∈ (M₀ : Set ι)ᶜ := hj
        rw [Set.indicator_of_mem hj']
        have hs_mul : (s : ℝ) * ‖v j‖ ≤ ‖lp.restrictL1 (M₀ : Set ι) v‖ := by
          rw [lp.norm_restrictL1_eq_sum M₀ v, ← hM₀_eq, ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun i hi ↦ htop i hi j hj
        have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
        exact ((le_div_iff₀' hspos).mpr hs_mul).trans hbound
    calc ∑ j ∈ F, ‖(M₀ : Set ι)ᶜ.indicator (v : ι → E) j‖ ^ 2
        ≤ ∑ j ∈ F, C * ‖(M₀ : Set ι)ᶜ.indicator (v : ι → E) j‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hpt j) (norm_nonneg _)
      _ = C * ∑ j ∈ F, ‖(M₀ : Set ι)ᶜ.indicator (v : ι → E) j‖ := (Finset.mul_sum ..).symm
      _ ≤ C * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ := by
          gcongr
          have hsum_F : ∑ j ∈ F, ‖(M₀ : Set ι)ᶜ.indicator (v : ι → E) j‖ =
              ‖lp.restrictL1 (F : Set ι) (lp.restrictL1 (M₀ : Set ι)ᶜ v)‖ := by
            rw [lp.norm_restrictL1_eq_sum F (lp.restrictL1 (M₀ : Set ι)ᶜ v)]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [lp.restrictL1_apply]
          rw [hsum_F]
          exact lp.norm_restrictL1_le (F : Set ι) (lp.restrictL1 (M₀ : Set ι)ᶜ v)

end Helpers

/-! ### Stable Null Space Property and Foucart--Rauhut Theorem 4.14 -/

section StableNSP

variable {𝕜 ι X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A $\mathbb{K}$-linear map `θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X` has the *stable null space
property* of order `s : ℕ` with constant `ρ : ℝ` if
`‖PaperLib.lp.restrictL1 M v‖ ≤ ρ * ‖PaperLib.lp.restrictL1 Mᶜ v‖` for every subset `M : Set ι`
with `M.encard ≤ s` and every `v ∈ LinearMap.ker θ`. -/
@[expose] def HasStableNullSpaceProperty (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X)
    (s : ℕ) (ρ : ℝ) : Prop :=
  ∀ M : Set ι, M.encard ≤ s → ∀ v ∈ LinearMap.ker θ,
    ‖lp.restrictL1 M v‖ ≤ ρ * ‖lp.restrictL1 Mᶜ v‖

/-- Definitional characterization of `PaperLib.NormedSpace.HasStableNullSpaceProperty`. -/
lemma hasStableNullSpaceProperty_def (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X)
    (s : ℕ) (ρ : ℝ) :
    HasStableNullSpaceProperty θ s ρ ↔
      ∀ M : Set ι, M.encard ≤ s → ∀ v ∈ LinearMap.ker θ,
        ‖lp.restrictL1 M v‖ ≤ ρ * ‖lp.restrictL1 Mᶜ v‖ :=
  Iff.rfl

@[grind =]
lemma hasStableNullSpaceProperty_iff {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X}
    {s : ℕ} {ρ : ℝ} :
    HasStableNullSpaceProperty θ s ρ ↔
      ∀ M : Set ι, M.encard ≤ s → ∀ v ∈ LinearMap.ker θ,
        ‖lp.restrictL1 M v‖ ≤ ρ * ‖lp.restrictL1 Mᶜ v‖ :=
  Iff.rfl

/-- Downward monotonicity of `HasStableNullSpaceProperty` in the sparsity order `s`. -/
theorem HasStableNullSpaceProperty.mono {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X}
    {s₁ s₂ : ℕ} {ρ : ℝ} (hs : s₁ ≤ s₂) (h : HasStableNullSpaceProperty θ s₂ ρ) :
    HasStableNullSpaceProperty θ s₁ ρ :=
  fun M hM v hv ↦ h M (hM.trans (Nat.cast_le.mpr hs)) v hv

/-- If `θ` has the stable null space property of order `s` with constant `ρ < 1`, then `θ` has
the null space property of order `s`. -/
theorem HasStableNullSpaceProperty.hasNullSpaceProperty
    {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {s : ℕ} {ρ : ℝ}
    (h : HasStableNullSpaceProperty θ s ρ) (hρ : ρ < 1) :
    HasNullSpaceProperty θ s := by
  intro M hM d hd hne
  have hst := h M hM d hd
  have hsplit := lp.norm_restrictL1_add_compl M d
  have hMc_pos : 0 < ‖lp.restrictL1 Mᶜ d‖ := by
    by_contra hle
    have hMc0 : ‖lp.restrictL1 Mᶜ d‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hM0 : ‖lp.restrictL1 M d‖ = 0 :=
      le_antisymm (by simpa [hMc0] using hst) (norm_nonneg _)
    apply hne
    rw [← norm_eq_zero, ← hsplit, hM0, hMc0, add_zero]
  have hlt : ‖lp.restrictL1 M d‖ < ‖lp.restrictL1 Mᶜ d‖ :=
    hst.trans_lt (mul_lt_of_lt_one_left hMc_pos hρ)
  linarith

/-- **Foucart--Rauhut Theorem 4.14 (Stable Null Space Property Error Bound)**:
if `θ` satisfies the stable null space property of order `s` with constant `ρ ∈ [0, 1)`, then
for all `x, z : lp (fun _ : ι ↦ 𝕜) 1` with `θ z = θ x`,
`‖z - x‖ ≤ ((1 + ρ) / (1 - ρ)) * (‖z‖ - ‖x‖ + 2 * bestSTermL1Error x s)`. -/
theorem HasStableNullSpaceProperty.norm_sub_le
    {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {s : ℕ} {ρ : ℝ}
    (h : HasStableNullSpaceProperty θ s ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {x z : lp (fun _ : ι ↦ 𝕜) 1} (hz : θ z = θ x) :
    ‖z - x‖ ≤ ((1 + ρ) / (1 - ρ)) * (‖z‖ - ‖x‖ + 2 * bestSTermL1Error x s) := by
  have hvker : z - x ∈ LinearMap.ker θ := by
    rw [LinearMap.mem_ker, map_sub, hz, sub_self]
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1ρ_plus : 0 < 1 + ρ := by linarith
  have hfor_u : ∀ u : lp (fun _ : ι ↦ 𝕜) 1, l0Encard (u : ι → 𝕜) ≤ s →
      ‖z - x‖ ≤ ((1 + ρ) / (1 - ρ)) * (‖z‖ - ‖x‖ + 2 * ‖x - u‖) := by
    intro u hu
    obtain ⟨hMcard, hxMc⟩ := norm_restrictL1_compl_le_of_l0Encard (x := x) hu
    set M : Set ι := Function.support (u : ι → 𝕜)
    have hsplit := norm_restrictL1_compl_sub_le M x z
    have hnsp := h M hMcard (z - x) hvker
    have hMc_bound : (1 - ρ) * ‖lp.restrictL1 Mᶜ (z - x)‖ ≤ ‖z‖ - ‖x‖ + 2 * ‖x - u‖ := by
      linarith
    have htot : ‖z - x‖ ≤ (1 + ρ) * ‖lp.restrictL1 Mᶜ (z - x)‖ := by
      rw [← lp.norm_restrictL1_add_compl M (z - x)]
      linarith
    calc ‖z - x‖
        ≤ (1 + ρ) * ‖lp.restrictL1 Mᶜ (z - x)‖ := htot
      _ = ((1 + ρ) / (1 - ρ)) * ((1 - ρ) * ‖lp.restrictL1 Mᶜ (z - x)‖) := by
          field_simp [h1ρ_pos.ne']
      _ ≤ ((1 + ρ) / (1 - ρ)) * (‖z‖ - ‖x‖ + 2 * ‖x - u‖) := by
          gcongr
  have hinf : (1 / 2 : ℝ) * (((1 - ρ) / (1 + ρ)) * ‖z - x‖ - (‖z‖ - ‖x‖)) ≤
      bestSTermL1Error x s := by
    refine le_csInf (bestSTermL1Error_set_nonempty x s) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hle := hfor_u u hu
    have hmul : ((1 - ρ) / (1 + ρ)) * ‖z - x‖ ≤ ‖z‖ - ‖x‖ + 2 * ‖x - u‖ := by
      calc ((1 - ρ) / (1 + ρ)) * ‖z - x‖
          ≤ ((1 - ρ) / (1 + ρ)) * (((1 + ρ) / (1 - ρ)) * (‖z‖ - ‖x‖ + 2 * ‖x - u‖)) := by
            gcongr
        _ = ‖z‖ - ‖x‖ + 2 * ‖x - u‖ := by
            field_simp [h1ρ_pos.ne', h1ρ_plus.ne']
    linarith
  calc ‖z - x‖
      = ((1 + ρ) / (1 - ρ)) * (((1 - ρ) / (1 + ρ)) * ‖z - x‖) := by
          field_simp [h1ρ_pos.ne', h1ρ_plus.ne']
    _ ≤ ((1 + ρ) / (1 - ρ)) * (‖z‖ - ‖x‖ + 2 * bestSTermL1Error x s) := by
          gcongr
          linarith

end StableNSP

/-! ### $\ell^2$-Robust Null Space Property and Foucart--Rauhut Theorem 4.25 -/

section RobustNSP

variable {𝕜 ι X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A $\mathbb{K}$-linear map `θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X` has the *$\ell^2$-robust null
space property* of order `s : ℕ` with constants `ρ, τ : ℝ` if
`‖PaperLib.lp.toL2 (PaperLib.lp.restrictL1 M v)‖ ≤ (ρ / √s) * ‖PaperLib.lp.restrictL1 Mᶜ v‖ +
τ * ‖θ v‖` for every subset `M : Set ι` with `M.encard ≤ s` and every
`v : lp (fun _ : ι ↦ 𝕜) 1`. -/
@[expose] def HasRobustL2NullSpaceProperty (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X)
    (s : ℕ) (ρ τ : ℝ) : Prop :=
  ∀ M : Set ι, M.encard ≤ s → ∀ v : lp (fun _ : ι ↦ 𝕜) 1,
    ‖lp.toL2 (lp.restrictL1 M v)‖ ≤
      (ρ / Real.sqrt s) * ‖lp.restrictL1 Mᶜ v‖ + τ * ‖θ v‖

/-- Definitional characterization of `PaperLib.NormedSpace.HasRobustL2NullSpaceProperty`. -/
lemma hasRobustL2NullSpaceProperty_def (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X)
    (s : ℕ) (ρ τ : ℝ) :
    HasRobustL2NullSpaceProperty θ s ρ τ ↔
      ∀ M : Set ι, M.encard ≤ s → ∀ v : lp (fun _ : ι ↦ 𝕜) 1,
        ‖lp.toL2 (lp.restrictL1 M v)‖ ≤
          (ρ / Real.sqrt s) * ‖lp.restrictL1 Mᶜ v‖ + τ * ‖θ v‖ :=
  Iff.rfl

@[grind =]
lemma hasRobustL2NullSpaceProperty_iff {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X}
    {s : ℕ} {ρ τ : ℝ} :
    HasRobustL2NullSpaceProperty θ s ρ τ ↔
      ∀ M : Set ι, M.encard ≤ s → ∀ v : lp (fun _ : ι ↦ 𝕜) 1,
        ‖lp.toL2 (lp.restrictL1 M v)‖ ≤
          (ρ / Real.sqrt s) * ‖lp.restrictL1 Mᶜ v‖ + τ * ‖θ v‖ :=
  Iff.rfl

/-- Downward monotonicity of `HasRobustL2NullSpaceProperty` in the sparsity order `s` when `0 ≤ ρ`.
-/
theorem HasRobustL2NullSpaceProperty.mono {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X}
    {s₁ s₂ : ℕ} {ρ τ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) (hρ : 0 ≤ ρ)
    (h : HasRobustL2NullSpaceProperty θ s₂ ρ τ) :
    HasRobustL2NullSpaceProperty θ s₁ ρ τ := by
  intro M hM v
  have hle := h M (hM.trans (Nat.cast_le.mpr hs)) v
  have hsqrt : Real.sqrt s₁ ≤ Real.sqrt s₂ := Real.sqrt_le_sqrt (Nat.cast_le.mpr hs)
  have hs₁_pos : (0 : ℝ) < Real.sqrt s₁ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs₁)
  have hdiv : ρ / Real.sqrt s₂ ≤ ρ / Real.sqrt s₁ :=
    div_le_div_of_nonneg_left hρ hs₁_pos hsqrt
  exact hle.trans (by gcongr)

/-- On a finite index type `[Fintype ι]`, checking the $\ell^2$-robust null space inequality on
all subsets `M : Finset ι` of exact cardinality `s` (`s ≤ Fintype.card ι`) implies
`HasRobustL2NullSpaceProperty θ s ρ τ`. -/
theorem hasRobustL2NullSpaceProperty_of_card_eq [Fintype ι]
    {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {s : ℕ} {ρ τ : ℝ}
    (hs : s ≤ Fintype.card ι) (hρ : 0 ≤ ρ)
    (h : ∀ M : Finset ι, M.card = s → ∀ v : lp (fun _ : ι ↦ 𝕜) 1,
      ‖lp.toL2 (lp.restrictL1 (M : Set ι) v)‖ ≤
        (ρ / Real.sqrt s) * ‖lp.restrictL1 (M : Set ι)ᶜ v‖ + τ * ‖θ v‖) :
    HasRobustL2NullSpaceProperty θ s ρ τ := by
  classical
  intro M hM v
  have hfin : M.Finite := Set.finite_of_encard_le_coe hM
  have hcard : hfin.toFinset.card ≤ s := by
    rw [← Nat.cast_le (α := ℕ∞), ← hfin.encard_eq_coe_toFinset_card]
    exact hM
  obtain ⟨M₁, hsub, hM₁card⟩ := Finset.exists_superset_card_eq hcard hs
  have hM_eq : (hfin.toFinset : Set ι) = M := hfin.coe_toFinset
  have hL2 : ‖lp.toL2 (lp.restrictL1 M v)‖ ≤ ‖lp.toL2 (lp.restrictL1 (M₁ : Set ι) v)‖ := by
    rw [← hM_eq]
    exact lp.norm_toL2_restrictL1_mono (Finset.coe_subset.mpr hsub) v
  have hMc : ‖lp.restrictL1 (M₁ : Set ι)ᶜ v‖ ≤ ‖lp.restrictL1 Mᶜ v‖ := by
    refine lp.norm_mono (p := 1) one_ne_zero fun i ↦ ?_
    rw [lp.restrictL1_apply, lp.restrictL1_apply]
    by_cases hi1 : i ∈ M₁
    · have hi1' : i ∉ (M₁ : Set ι)ᶜ := fun h ↦ h hi1
      rw [Set.indicator_of_notMem hi1', norm_zero]
      exact norm_nonneg _
    · have hiM : i ∉ M := fun hM ↦ hi1 (hsub (hfin.mem_toFinset.mpr hM))
      rw [Set.indicator_of_mem (show i ∈ (M₁ : Set ι)ᶜ from hi1),
        Set.indicator_of_mem (show i ∈ Mᶜ from hiM)]
  have hdiv : 0 ≤ ρ / Real.sqrt s := div_nonneg hρ (Real.sqrt_nonneg _)
  calc ‖lp.toL2 (lp.restrictL1 M v)‖
      ≤ ‖lp.toL2 (lp.restrictL1 (M₁ : Set ι) v)‖ := hL2
    _ ≤ (ρ / Real.sqrt s) * ‖lp.restrictL1 (M₁ : Set ι)ᶜ v‖ + τ * ‖θ v‖ := h M₁ hM₁card v
    _ ≤ (ρ / Real.sqrt s) * ‖lp.restrictL1 Mᶜ v‖ + τ * ‖θ v‖ := by gcongr

private lemma norm_restrictL1_finset_le_sqrt_mul_toL2 {ι E : Type*} [NormedAddCommGroup E]
    (M : Finset ι) (v : lp (fun _ : ι ↦ E) 1) :
    ‖lp.restrictL1 (M : Set ι) v‖ ≤
      Real.sqrt M.card * ‖lp.toL2 (lp.restrictL1 (M : Set ι) v)‖ := by
  classical
  rw [lp.norm_restrictL1_eq_sum M v, lp.norm_toL2_restrictL1_eq_sqrt_sum M v]
  simpa using Real.sum_mul_le_sqrt_mul_sqrt M (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖v i‖)

/-- For `0 < s` and `0 ≤ ρ`, `HasRobustL2NullSpaceProperty θ s ρ τ` implies
`HasStableNullSpaceProperty θ s ρ`. -/
theorem HasRobustL2NullSpaceProperty.hasStableNullSpaceProperty
    {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {s : ℕ} {ρ τ : ℝ}
    (h : HasRobustL2NullSpaceProperty θ s ρ τ) (hs : 0 < s) (hρ : 0 ≤ ρ) :
    HasStableNullSpaceProperty θ s ρ := by
  classical
  intro M hM v hv
  have hfin : M.Finite := Set.finite_of_encard_le_coe hM
  have hcard : hfin.toFinset.card ≤ s := by
    rw [← Nat.cast_le (α := ℕ∞), ← hfin.encard_eq_coe_toFinset_card]
    exact hM
  have hM_eq : (hfin.toFinset : Set ι) = M := hfin.coe_toFinset
  have hrob := h M hM v
  rw [LinearMap.mem_ker.mp hv, norm_zero, mul_zero, add_zero] at hrob
  have hcs := norm_restrictL1_finset_le_sqrt_mul_toL2 hfin.toFinset v
  rw [hM_eq] at hcs
  have hsqrt_le : Real.sqrt hfin.toFinset.card ≤ Real.sqrt s :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hcard)
  have hspos : (0 : ℝ) < Real.sqrt s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)
  have hdiv : 0 ≤ ρ / Real.sqrt s := div_nonneg hρ hspos.le
  calc ‖lp.restrictL1 M v‖
      ≤ Real.sqrt hfin.toFinset.card * ‖lp.toL2 (lp.restrictL1 M v)‖ := hcs
    _ ≤ Real.sqrt s * ((ρ / Real.sqrt s) * ‖lp.restrictL1 Mᶜ v‖) := by
        gcongr
    _ = ρ * ‖lp.restrictL1 Mᶜ v‖ := by
        field_simp [hspos.ne']

private lemma norm_restrictL1_compl_topCard_robust_le
    {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {s : ℕ} {ρ τ : ℝ}
    (h : HasRobustL2NullSpaceProperty θ s ρ τ) (hs : 0 < s)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hτ : 0 ≤ τ)
    (x z : lp (fun _ : ι ↦ 𝕜) 1) {M₀ : Finset ι} (hM₀_card : M₀.card ≤ s)
    (hM₀_top : ∀ i ∈ M₀, ∀ j ∉ M₀, ‖(z - x) j‖ ≤ ‖(z - x) i‖)
    (hM₀_emp : M₀.card < s → lp.restrictL1 (M₀ : Set ι)ᶜ (z - x) = 0) :
    let v : lp (fun _ : ι ↦ 𝕜) 1 := z - x
    ‖lp.restrictL1 (M₀ : Set ι) v‖ ≤
      ρ * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ + (τ * Real.sqrt s) * ‖θ v‖ ∧
    ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ ≤
      (1 / (1 - ρ)) * (‖z‖ - ‖x‖ + 2 * bestSTermL1Error x s) +
        ((τ * Real.sqrt s) / (1 - ρ)) * ‖θ v‖ := by
  classical
  intro v
  have hM₀_encard : (M₀ : Set ι).encard ≤ s := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr hM₀_card
  have hrob := h (M₀ : Set ι) hM₀_encard v
  have hcs := norm_restrictL1_finset_le_sqrt_mul_toL2 M₀ v
  have hsqrt_le : Real.sqrt M₀.card ≤ Real.sqrt s :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hM₀_card)
  have hspos : (0 : ℝ) < Real.sqrt s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)
  have hdiv : 0 ≤ ρ / Real.sqrt s := div_nonneg hρ0 hspos.le
  have hnonneg_rhs : 0 ≤ (ρ / Real.sqrt s) * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ + τ * ‖θ v‖ := by
    positivity
  have hM₀_l1 : ‖lp.restrictL1 (M₀ : Set ι) v‖ ≤
      ρ * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ + (τ * Real.sqrt s) * ‖θ v‖ := by
    calc ‖lp.restrictL1 (M₀ : Set ι) v‖
        ≤ Real.sqrt M₀.card * ‖lp.toL2 (lp.restrictL1 (M₀ : Set ι) v)‖ := hcs
      _ ≤ Real.sqrt s * ((ρ / Real.sqrt s) * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ + τ * ‖θ v‖) := by
          gcongr
      _ = ρ * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ + (τ * Real.sqrt s) * ‖θ v‖ := by
          field_simp [hspos.ne']
  refine ⟨hM₀_l1, ?_⟩
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hfor_u : ∀ u : lp (fun _ : ι ↦ 𝕜) 1, l0Encard (u : ι → 𝕜) ≤ s →
      (1 - ρ) * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ ≤
        ‖z‖ - ‖x‖ + 2 * ‖x - u‖ + (τ * Real.sqrt s) * ‖θ v‖ := by
    intro u hu
    obtain ⟨hM₁_card, hxM₁c⟩ := norm_restrictL1_compl_le_of_l0Encard (x := x) hu
    set M₁ : Set ι := Function.support (u : ι → 𝕜)
    have hcomp_le := norm_restrictL1_le_of_topCard v hM₀_top hM₀_emp hM₁_card
    have hsplit₁ := norm_restrictL1_compl_sub_le M₁ x z
    have hM₀_from_M₁ : ‖lp.restrictL1 M₁ v‖ ≤ ‖lp.restrictL1 (M₀ : Set ι) v‖ := by
      have hs0 := lp.norm_restrictL1_add_compl (M₀ : Set ι) v
      have hs1 := lp.norm_restrictL1_add_compl M₁ v
      linarith
    linarith
  have hinf : (1 / 2 : ℝ) * ((1 - ρ) * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ -
      (τ * Real.sqrt s) * ‖θ v‖ - (‖z‖ - ‖x‖)) ≤ bestSTermL1Error x s := by
    refine le_csInf (bestSTermL1Error_set_nonempty x s) ?_
    rintro _ ⟨u, hu, rfl⟩
    linarith [hfor_u u hu]
  have hineq : (1 - ρ) * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ ≤
      ‖z‖ - ‖x‖ + 2 * bestSTermL1Error x s + (τ * Real.sqrt s) * ‖θ v‖ := by
    linarith
  calc ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖
      = ((1 - ρ) * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖) / (1 - ρ) := by
          field_simp [h1ρ_pos.ne']
    _ ≤ (‖z‖ - ‖x‖ + 2 * bestSTermL1Error x s + (τ * Real.sqrt s) * ‖θ v‖) / (1 - ρ) := by
          gcongr
    _ = (1 / (1 - ρ)) * (‖z‖ - ‖x‖ + 2 * bestSTermL1Error x s) +
          ((τ * Real.sqrt s) / (1 - ρ)) * ‖θ v‖ := by
          ring

/-- **Foucart--Rauhut Theorem 4.25 ($\ell^1$ Error Bound under $\ell^2$-Robust NSP)**:
if `0 < s`, `0 ≤ ρ < 1`, `0 ≤ τ`, and `θ` satisfies `HasRobustL2NullSpaceProperty θ s ρ τ`, then
for all `x, z : lp (fun _ : ι ↦ 𝕜) 1`,
`‖z - x‖ ≤ ((1 + ρ) / (1 - ρ)) * (‖z‖ - ‖x‖ + 2 * bestSTermL1Error x s) +
  ((2 * τ * √s) / (1 - ρ)) * ‖θ (z - x)‖`. -/
theorem HasRobustL2NullSpaceProperty.norm_sub_le
    {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {s : ℕ} {ρ τ : ℝ}
    (h : HasRobustL2NullSpaceProperty θ s ρ τ) (hs : 0 < s)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hτ : 0 ≤ τ)
    (x z : lp (fun _ : ι ↦ 𝕜) 1) :
    ‖z - x‖ ≤ ((1 + ρ) / (1 - ρ)) * (‖z‖ - ‖x‖ + 2 * bestSTermL1Error x s) +
      ((2 * τ * Real.sqrt s) / (1 - ρ)) * ‖θ (z - x)‖ := by
  set v : lp (fun _ : ι ↦ 𝕜) 1 := z - x
  obtain ⟨M₀, hM₀_card, hM₀_top, hM₀_emp⟩ := exists_topCard_finset v s
  obtain ⟨hM₀_l1, hMc_l1⟩ := norm_restrictL1_compl_topCard_robust_le h hs hρ0 hρ1 hτ x z
    hM₀_card hM₀_top hM₀_emp
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1ρ_plus : 0 < 1 + ρ := by linarith
  have hv_split := lp.norm_restrictL1_add_compl (M₀ : Set ι) v
  calc ‖v‖
      = ‖lp.restrictL1 (M₀ : Set ι) v‖ + ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ := hv_split.symm
    _ ≤ (1 + ρ) * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ + (τ * Real.sqrt s) * ‖θ v‖ := by
        linarith
    _ ≤ (1 + ρ) * ((1 / (1 - ρ)) * (‖z‖ - ‖x‖ + 2 * bestSTermL1Error x s) +
          ((τ * Real.sqrt s) / (1 - ρ)) * ‖θ v‖) + (τ * Real.sqrt s) * ‖θ v‖ := by
        gcongr
    _ = ((1 + ρ) / (1 - ρ)) * (‖z‖ - ‖x‖ + 2 * bestSTermL1Error x s) +
          ((2 * τ * Real.sqrt s) / (1 - ρ)) * ‖θ v‖ := by
        field_simp [h1ρ_pos.ne']
        ring

/-- **Foucart--Rauhut Theorem 4.25 ($\ell^2$ Error Bound under $\ell^2$-Robust NSP)**:
if `0 < s`, `0 ≤ ρ < 1`, `0 ≤ τ`, and `θ` satisfies `HasRobustL2NullSpaceProperty θ s ρ τ`, then
for all `x, z : lp (fun _ : ι ↦ 𝕜) 1`,
`‖lp.toL2 (z - x)‖ ≤ ((1 + ρ) / ((1 - ρ) * √s)) * (‖z‖ - ‖x‖ + 2 * bestSTermL1Error x s) +
  (((5 - ρ) / (2 * (1 - ρ))) * τ) * ‖θ (z - x)‖`. -/
theorem HasRobustL2NullSpaceProperty.norm_toL2_sub_le
    {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {s : ℕ} {ρ τ : ℝ}
    (h : HasRobustL2NullSpaceProperty θ s ρ τ) (hs : 0 < s)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hτ : 0 ≤ τ)
    (x z : lp (fun _ : ι ↦ 𝕜) 1) :
    ‖lp.toL2 (z - x)‖ ≤
      ((1 + ρ) / ((1 - ρ) * Real.sqrt s)) * (‖z‖ - ‖x‖ + 2 * bestSTermL1Error x s) +
        (((5 - ρ) / (2 * (1 - ρ))) * τ) * ‖θ (z - x)‖ := by
  set v : lp (fun _ : ι ↦ 𝕜) 1 := z - x
  obtain ⟨M₀, hM₀_card, hM₀_top, hM₀_emp⟩ := exists_topCard_finset v s
  obtain ⟨hM₀_l1, hMc_l1⟩ := norm_restrictL1_compl_topCard_robust_le h hs hρ0 hρ1 hτ x z
    hM₀_card hM₀_top hM₀_emp
  have hM₀_encard : (M₀ : Set ι).encard ≤ s := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr hM₀_card
  have hrob := h (M₀ : Set ι) hM₀_encard v
  have hs_posR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hspos : (0 : ℝ) < Real.sqrt s := Real.sqrt_pos.mpr hs_posR
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_posR.le
  have hs_div : Real.sqrt s / (s : ℝ) = 1 / Real.sqrt s := by
    rw [div_eq_div_iff hs_posR.ne' hspos.ne', one_mul, ← sq, hsq]
  have hM₀_div : ‖lp.restrictL1 (M₀ : Set ι) v‖ / s ≤
      (ρ / s) * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ + (τ / Real.sqrt s) * ‖θ v‖ := by
    calc ‖lp.restrictL1 (M₀ : Set ι) v‖ / s
        ≤ (ρ * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ + (τ * Real.sqrt s) * ‖θ v‖) / s := by
          gcongr
      _ = (ρ / s) * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ +
            τ * (Real.sqrt s / (s : ℝ)) * ‖θ v‖ := by
          ring
      _ = (ρ / s) * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ + (τ / Real.sqrt s) * ‖θ v‖ := by
          rw [hs_div]
          ring
  have hC0 : 0 ≤ (ρ / s) * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ + (τ / Real.sqrt s) * ‖θ v‖ := by
    positivity
  have hcompl_sqrt := norm_toL2_restrictL1_compl_le_of_topCard v hs hM₀_card hM₀_top hM₀_emp
    hC0 hM₀_div
  have hcompl_L2 : ‖lp.toL2 (lp.restrictL1 (M₀ : Set ι)ᶜ v)‖ ≤
      ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ / Real.sqrt s + (τ / 2) * ‖θ v‖ := by
    refine hcompl_sqrt.trans ?_
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    set a := ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖
    set b := ‖θ v‖
    have h1 : (ρ / s) * a ^ 2 ≤ (1 / s) * a ^ 2 := by gcongr
    have h2 : (a / Real.sqrt s + (τ / 2) * b) ^ 2 =
        (1 / s) * a ^ 2 + (τ / Real.sqrt s) * a * b + ((τ / 2) * b) ^ 2 := by
      calc (a / Real.sqrt s + (τ / 2) * b) ^ 2
          = a ^ 2 / Real.sqrt s ^ 2 + (τ / Real.sqrt s) * a * b + ((τ / 2) * b) ^ 2 := by ring
        _ = (1 / s) * a ^ 2 + (τ / Real.sqrt s) * a * b + ((τ / 2) * b) ^ 2 := by
            rw [hsq, div_eq_inv_mul, one_div]
    nlinarith [sq_nonneg ((τ / 2) * b)]
  have hv_L2 : ‖lp.toL2 v‖ ≤
      ((1 + ρ) / Real.sqrt s) * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ + (3 * τ / 2) * ‖θ v‖ := by
    have hadd : lp.toL2 v =
        lp.toL2 (lp.restrictL1 (M₀ : Set ι) v) + lp.toL2 (lp.restrictL1 (M₀ : Set ι)ᶜ v) := by
      rw [← lp.toL2_add, lp.restrictL1_add_compl]
    calc ‖lp.toL2 v‖
        ≤ ‖lp.toL2 (lp.restrictL1 (M₀ : Set ι) v)‖ +
            ‖lp.toL2 (lp.restrictL1 (M₀ : Set ι)ᶜ v)‖ := by
          rw [hadd]
          exact norm_add_le _ _
      _ ≤ ((ρ / Real.sqrt s) * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ + τ * ‖θ v‖) +
            (‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ / Real.sqrt s + (τ / 2) * ‖θ v‖) := by
          gcongr
      _ = ((1 + ρ) / Real.sqrt s) * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ + (3 * τ / 2) * ‖θ v‖ := by
          ring
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1ρ_plus : 0 < 1 + ρ := by linarith
  calc ‖lp.toL2 v‖
      ≤ ((1 + ρ) / Real.sqrt s) * ‖lp.restrictL1 (M₀ : Set ι)ᶜ v‖ + (3 * τ / 2) * ‖θ v‖ := hv_L2
    _ ≤ ((1 + ρ) / Real.sqrt s) *
          ((1 / (1 - ρ)) * (‖z‖ - ‖x‖ + 2 * bestSTermL1Error x s) +
            ((τ * Real.sqrt s) / (1 - ρ)) * ‖θ v‖) + (3 * τ / 2) * ‖θ v‖ := by
        gcongr
    _ = ((1 + ρ) / ((1 - ρ) * Real.sqrt s)) * (‖z‖ - ‖x‖ + 2 * bestSTermL1Error x s) +
          (((5 - ρ) / (2 * (1 - ρ))) * τ) * ‖θ v‖ := by
        field_simp [h1ρ_pos.ne', hspos.ne']
        ring

end RobustNSP

/-! ### $\ell^1$-Quotient Property and Foucart--Rauhut Lemma 11.15 -/

section QuotientProperty

variable {𝕜 ι X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A $\mathbb{K}$-linear map `θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X` has the *$\ell^1$-quotient
property* with parameters `sStar, d : ℝ` if every `e : X` has a preimage `u` (`θ u = e`) with
`‖u‖ ≤ d * √sStar * ‖e‖`. -/
@[expose] def HasL1QuotientProperty (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X) (sStar d : ℝ) : Prop :=
  ∀ e : X, ∃ u : lp (fun _ : ι ↦ 𝕜) 1, θ u = e ∧ ‖u‖ ≤ d * Real.sqrt sStar * ‖e‖

/-- Definitional characterization of `PaperLib.NormedSpace.HasL1QuotientProperty`. -/
lemma hasL1QuotientProperty_def (θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X) (sStar d : ℝ) :
    HasL1QuotientProperty θ sStar d ↔
      ∀ e : X, ∃ u : lp (fun _ : ι ↦ 𝕜) 1, θ u = e ∧ ‖u‖ ≤ d * Real.sqrt sStar * ‖e‖ :=
  Iff.rfl

@[grind =]
lemma hasL1QuotientProperty_iff {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {sStar d : ℝ} :
    HasL1QuotientProperty θ sStar d ↔
      ∀ e : X, ∃ u : lp (fun _ : ι ↦ 𝕜) 1, θ u = e ∧ ‖u‖ ≤ d * Real.sqrt sStar * ‖e‖ :=
  Iff.rfl

/-- **Foucart--Rauhut Lemma 11.15 (Simultaneous $(\ell^2, \ell^1)$-Quotient Property)**:
if `θ` has both the $\ell^2$-robust null space property of order `s > 0` (with constant `ρ ≥ 0`)
and the $\ell^1$-quotient property with `sStar ≤ s` and `d ≥ 0`, then every `e : X` admits a
preimage `u` (`θ u = e`) satisfying simultaneously `‖u‖ ≤ d * √sStar * ‖e‖` and
`‖PaperLib.lp.toL2 u‖ ≤ ((1 + ρ) * d + τ) * ‖e‖`. -/
theorem exists_norm_le_and_norm_toL2_le_of_l1Quotient
    {θ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] X} {s : ℕ} {ρ τ sStar d : ℝ}
    (hrob : HasRobustL2NullSpaceProperty θ s ρ τ) (hs : 0 < s) (hρ : 0 ≤ ρ)
    (hquot : HasL1QuotientProperty θ sStar d) (hsStar_le : sStar ≤ s) (hd : 0 ≤ d)
    (e : X) :
    ∃ u : lp (fun _ : ι ↦ 𝕜) 1,
      θ u = e ∧
      ‖u‖ ≤ d * Real.sqrt sStar * ‖e‖ ∧
      ‖lp.toL2 u‖ ≤ ((1 + ρ) * d + τ) * ‖e‖ := by
  classical
  obtain ⟨u, hue, hu_l1⟩ := hquot e
  refine ⟨u, hue, hu_l1, ?_⟩
  obtain ⟨M₀, hM₀_card, hM₀_top, hM₀_emp⟩ := exists_topCard_finset u s
  have hM₀_encard : (M₀ : Set ι).encard ≤ s := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr hM₀_card
  have hrob_u := hrob (M₀ : Set ι) hM₀_encard u
  rw [hue] at hrob_u
  have hs_posR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hspos : (0 : ℝ) < Real.sqrt s := Real.sqrt_pos.mpr hs_posR
  have hM₀_div : ‖lp.restrictL1 (M₀ : Set ι) u‖ / s ≤ ‖u‖ / s := by
    gcongr
    exact lp.norm_restrictL1_le (M₀ : Set ι) u
  have hcompl_sqrt := norm_toL2_restrictL1_compl_le_of_topCard u hs hM₀_card hM₀_top hM₀_emp
    (by positivity) hM₀_div
  have hcompl_L2 : ‖lp.toL2 (lp.restrictL1 (M₀ : Set ι)ᶜ u)‖ ≤ ‖u‖ / Real.sqrt s := by
    refine hcompl_sqrt.trans ?_
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_posR.le
    have hle_u : ‖lp.restrictL1 (M₀ : Set ι)ᶜ u‖ ≤ ‖u‖ := lp.norm_restrictL1_le _ u
    calc (‖u‖ / s) * ‖lp.restrictL1 (M₀ : Set ι)ᶜ u‖
        ≤ (‖u‖ / s) * ‖u‖ := by gcongr
      _ = (‖u‖ / Real.sqrt s) ^ 2 := by
          rw [div_pow, hsq]
          ring
  have hhead_L2 : ‖lp.toL2 (lp.restrictL1 (M₀ : Set ι) u)‖ ≤
      (ρ / Real.sqrt s) * ‖u‖ + τ * ‖e‖ := by
    refine hrob_u.trans ?_
    gcongr
    exact lp.norm_restrictL1_le (M₀ : Set ι)ᶜ u
  have hadd : lp.toL2 u =
      lp.toL2 (lp.restrictL1 (M₀ : Set ι) u) + lp.toL2 (lp.restrictL1 (M₀ : Set ι)ᶜ u) := by
    rw [← lp.toL2_add, lp.restrictL1_add_compl]
  have hsqrt_star : Real.sqrt sStar ≤ Real.sqrt s := Real.sqrt_le_sqrt hsStar_le
  calc ‖lp.toL2 u‖
      ≤ ‖lp.toL2 (lp.restrictL1 (M₀ : Set ι) u)‖ +
          ‖lp.toL2 (lp.restrictL1 (M₀ : Set ι)ᶜ u)‖ := by
        rw [hadd]
        exact norm_add_le _ _
    _ ≤ ((ρ / Real.sqrt s) * ‖u‖ + τ * ‖e‖) + ‖u‖ / Real.sqrt s := by
        gcongr
    _ = ((1 + ρ) / Real.sqrt s) * ‖u‖ + τ * ‖e‖ := by
        ring
    _ ≤ ((1 + ρ) / Real.sqrt s) * (d * Real.sqrt sStar * ‖e‖) + τ * ‖e‖ := by
        gcongr
    _ ≤ ((1 + ρ) / Real.sqrt s) * (d * Real.sqrt s * ‖e‖) + τ * ‖e‖ := by
        gcongr
    _ = ((1 + ρ) * d + τ) * ‖e‖ := by
        field_simp [hspos.ne']

end QuotientProperty

end PaperLib.NormedSpace
