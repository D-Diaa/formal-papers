module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.FredholmKernel
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Dyadic Lagrange Interpolation, Bernoulli Tail Bound, and Fredholm Scaling

This module provides (under standard Lean axioms) analytic utilities for edge convergence of random
matrix ensembles:
dyadic Lagrange interpolation polynomials on `{2 ^ (-ℓ) | ℓ ≤ M}` with sharp uniform bounds at all
dyadic nodes `2 ^ (-n)`, a Bernoulli tail tightness lower bound `1 - (1 - M⁻¹) ^ M ≥ 1 / 2`, and
affine rescaling, null-avoiding congruence, and small-kernel perturbation bounds for Fredholm
determinants `ProbabilityTheory.bbpFredDet`.

## Main declarations

* `ProbabilityTheory.lagrangeDyadic`, `ProbabilityTheory.lagrangeDyadicPoly`,
  `ProbabilityTheory.lagrangeDyadicPoly_eval`, `ProbabilityTheory.lagrangeDyadic_self`,
  `ProbabilityTheory.lagrangeDyadic_eq_zero_of_ne`,
  `ProbabilityTheory.abs_lagrangeDyadic_pow_neg_le`,
  `ProbabilityTheory.lagrangeDyadic_eq_sum_range`,
  `ProbabilityTheory.prod_lagrangeDyadic_eq_sum`: dyadic Lagrange interpolation basis, sharp
  uniform bound `|L_{m₀, M}(2 ^ (-n))| ≤ 2 ^ m₀`, and multivariate power expansion.
* `ProbabilityTheory.one_sub_one_sub_inv_pow_ge`: Bernoulli tail tightness inequality
  `1 / 2 ≤ 1 - (1 - M⁻¹) ^ M` for `M ≥ 1`.
* `ProbabilityTheory.bbpFredholmT_zero`, `ProbabilityTheory.bbpFredholmT_congr_ae_avoid`,
  `ProbabilityTheory.bbpFredDet_congr_ae_avoid`, `ProbabilityTheory.bbpFredholmT_affine_scale`,
  `ProbabilityTheory.bbpFredDet_affine_scale`,
  `ProbabilityTheory.abs_bbpFredDet_sub_one_le_of_small_bound`: Fredholm determinant zero-th
  term, null-avoiding congruence, affine change-of-variables invariance, and small-kernel
  perturbation estimate.

## Source correspondence

Self-contained (under standard Lean axioms) infrastructure for GOE edge convergence and Fredholm
determinant analysis.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Matrix Pointwise

namespace ProbabilityTheory

/-! ### Dyadic Lagrange interpolation polynomials -/

/-- The dyadic Lagrange basis value at `u : ℝ` for node `2 ^ (-m₀)` among `{2 ^ (-ℓ) | ℓ ≤ M}`. -/
def lagrangeDyadic (m₀ M : ℕ) (u : ℝ) : ℝ :=
  ∏ ℓ ∈ Finset.range (M + 1) \ {m₀},
    (u - (2 : ℝ) ^ (-(ℓ : ℤ))) / ((2 : ℝ) ^ (-(m₀ : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)))

/-- Definitional expansion of `ProbabilityTheory.lagrangeDyadic`. -/
theorem lagrangeDyadic_def (m₀ M : ℕ) (u : ℝ) :
    lagrangeDyadic m₀ M u =
      ∏ ℓ ∈ Finset.range (M + 1) \ {m₀},
        (u - (2 : ℝ) ^ (-(ℓ : ℤ))) / ((2 : ℝ) ^ (-(m₀ : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ))) := (rfl)

/-- The dyadic Lagrange basis polynomial over `ℝ` for node `2 ^ (-m₀)` among
`{2 ^ (-ℓ) | ℓ ≤ M}`. -/
def lagrangeDyadicPoly (m₀ M : ℕ) : Polynomial ℝ :=
  ∏ ℓ ∈ Finset.range (M + 1) \ {m₀},
    Polynomial.C ((2 : ℝ) ^ (-(m₀ : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)))⁻¹ *
      (Polynomial.X - Polynomial.C ((2 : ℝ) ^ (-(ℓ : ℤ))))

/-- Definitional expansion of `ProbabilityTheory.lagrangeDyadicPoly`. -/
theorem lagrangeDyadicPoly_def (m₀ M : ℕ) :
    lagrangeDyadicPoly m₀ M =
      ∏ ℓ ∈ Finset.range (M + 1) \ {m₀},
        Polynomial.C ((2 : ℝ) ^ (-(m₀ : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)))⁻¹ *
          (Polynomial.X - Polynomial.C ((2 : ℝ) ^ (-(ℓ : ℤ)))) := (rfl)

/-- Evaluating `lagrangeDyadicPoly m₀ M` at `u` recovers `lagrangeDyadic m₀ M u`. -/
@[simp, grind =]
theorem lagrangeDyadicPoly_eval (m₀ M : ℕ) (u : ℝ) :
    (lagrangeDyadicPoly m₀ M).eval u = lagrangeDyadic m₀ M u := by
  rw [lagrangeDyadicPoly_def, lagrangeDyadic_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  simp [div_eq_inv_mul]

/-- The dyadic Lagrange basis function equals `1` at its own node `2 ^ (-m₀)`. -/
theorem lagrangeDyadic_self (m₀ M : ℕ) :
    lagrangeDyadic m₀ M ((2 : ℝ) ^ (-(m₀ : ℤ))) = 1 := by
  rw [lagrangeDyadic_def]
  refine Finset.prod_eq_one fun ℓ hℓ ↦ ?_
  have hne : ℓ ≠ m₀ := by
    simpa only [Finset.mem_singleton] using (Finset.mem_sdiff.mp hℓ).2
  have hpow_ne : (2 : ℝ) ^ (-(m₀ : ℤ)) ≠ (2 : ℝ) ^ (-(ℓ : ℤ)) := by
    intro heq
    have hint : -(m₀ : ℤ) = -(ℓ : ℤ) :=
      (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective heq
    exact hne (by omega)
  exact div_self (sub_ne_zero.mpr hpow_ne)

/-- Simp-normal form of `lagrangeDyadic_self`: `lagrangeDyadic m₀ M ((2 ^ m₀)⁻¹) = 1`. -/
@[simp]
theorem lagrangeDyadic_inv_two_pow (m₀ M : ℕ) :
    lagrangeDyadic m₀ M (((2 : ℝ) ^ m₀)⁻¹) = 1 := by
  simpa [zpow_neg, zpow_natCast] using lagrangeDyadic_self m₀ M

/-- The dyadic Lagrange basis function vanishes at every other node `2 ^ (-n)` with `n ≤ M`. -/
theorem lagrangeDyadic_eq_zero_of_ne {m₀ n M : ℕ} (hn : n ≤ M) (hne : n ≠ m₀) :
    lagrangeDyadic m₀ M ((2 : ℝ) ^ (-(n : ℤ))) = 0 := by
  rw [lagrangeDyadic_def]
  refine Finset.prod_eq_zero (i := n) ?_ ?_
  · simp [Finset.mem_sdiff, Finset.mem_range, hn, hne]
  · simp

/-- Sharp uniform bound on dyadic Lagrange basis values at all dyadic points `2 ^ (-n)`:
`|lagrangeDyadic m₀ M (2 ^ (-n))| ≤ 2 ^ m₀` whenever `m₀ ≤ M`. -/
theorem abs_lagrangeDyadic_pow_neg_le {m₀ M : ℕ} (hm : m₀ ≤ M) (n : ℕ) :
    |lagrangeDyadic m₀ M ((2 : ℝ) ^ (-(n : ℤ)))| ≤ (2 : ℝ) ^ m₀ := by
  by_cases hn : n ≤ M
  · by_cases heq : n = m₀
    · rw [heq, lagrangeDyadic_self, abs_one]
      exact one_le_pow₀ (by norm_num)
    · rw [lagrangeDyadic_eq_zero_of_ne hn heq, abs_zero]
      positivity
  · have hMn : M < n := Nat.lt_of_not_le hn
    rw [lagrangeDyadic_def, Finset.abs_prod]
    let s : Finset ℕ := Finset.range (M + 1) \ {m₀}
    have hfactor : ∀ ℓ ∈ s,
        |((2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ))) /
          ((2 : ℝ) ^ (-(m₀ : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)))| ≤
        if ℓ < m₀ then (2 : ℝ) else 1 := by
      intro ℓ hℓ
      have hℓ_le : ℓ ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sdiff.mp hℓ).1)
      have hℓ_ne : ℓ ≠ m₀ := by
        simpa only [Finset.mem_singleton] using (Finset.mem_sdiff.mp hℓ).2
      have h2ℓ_pos : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℤ)) := by positivity
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
      have h2n_lt : (2 : ℝ) ^ (-(n : ℤ)) < (2 : ℝ) ^ (-(ℓ : ℤ)) :=
        zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      have hnum : |(2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ))| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := by
        rw [abs_of_neg (sub_neg.mpr h2n_lt)]
        linarith
      rw [abs_div]
      split_ifs with hlt
      · have hle_half : (2 : ℝ) ^ (-(m₀ : ℤ)) ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) / 2 := by
          have h1 : (2 : ℝ) ^ (-(m₀ : ℤ)) ≤ (2 : ℝ) ^ (-(ℓ : ℤ) - 1) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          have h2 : (2 : ℝ) ^ (-(ℓ : ℤ) - 1) = (2 : ℝ) ^ (-(ℓ : ℤ)) / 2 := by
            rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
          linarith
        have hden : (2 : ℝ) ^ (-(ℓ : ℤ)) / 2 ≤ |(2 : ℝ) ^ (-(m₀ : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ))| := by
          rw [abs_of_neg (by linarith)]
          linarith
        have hden_pos : 0 < |(2 : ℝ) ^ (-(m₀ : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ))| := by linarith
        rw [div_le_iff₀ hden_pos]
        linarith
      · have hm_lt : m₀ < ℓ := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hℓ_ne.symm
        have hge_twice : 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (2 : ℝ) ^ (-(m₀ : ℤ)) := by
          have h1 : (2 : ℝ) ^ (-(ℓ : ℤ) + 1) ≤ (2 : ℝ) ^ (-(m₀ : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          have h2 : (2 : ℝ) ^ (-(ℓ : ℤ) + 1) = 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
          linarith
        have hden : (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ |(2 : ℝ) ^ (-(m₀ : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ))| := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        have hden_pos : 0 < |(2 : ℝ) ^ (-(m₀ : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ))| := by linarith
        rw [div_le_one hden_pos]
        exact hnum.trans hden
    have hprod_le :
        ∏ ℓ ∈ s,
            |((2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ))) /
              ((2 : ℝ) ^ (-(m₀ : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)))| ≤
          ∏ ℓ ∈ s, (if ℓ < m₀ then (2 : ℝ) else 1) := by
      gcongr with ℓ hℓ
      exact hfactor ℓ hℓ
    have hfilt : s.filter (· < m₀) = Finset.range m₀ := by
      ext ℓ
      simp only [s, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
      omega
    have hprod_eq : ∏ ℓ ∈ s, (if ℓ < m₀ then (2 : ℝ) else 1) = (2 : ℝ) ^ m₀ := by
      rw [← Finset.prod_filter, hfilt, Finset.prod_const, Finset.card_range]
    exact hprod_le.trans_eq hprod_eq

/-- Power-series expansion of `lagrangeDyadic m₀ M u` of degree at most `M` when `m₀ ≤ M`. -/
theorem lagrangeDyadic_eq_sum_range {m₀ M : ℕ} (hm : m₀ ≤ M) (u : ℝ) :
    lagrangeDyadic m₀ M u =
      ∑ d ∈ Finset.range (M + 1), (lagrangeDyadicPoly m₀ M).coeff d * u ^ d := by
  rw [← lagrangeDyadicPoly_eval]
  refine Polynomial.eval_eq_sum_range' ?_ u
  rw [lagrangeDyadicPoly_def]
  have hdeg :
      (∏ ℓ ∈ Finset.range (M + 1) \ {m₀},
        Polynomial.C ((2 : ℝ) ^ (-(m₀ : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)))⁻¹ *
          (Polynomial.X - Polynomial.C ((2 : ℝ) ^ (-(ℓ : ℤ))))).natDegree ≤ M := by
    calc (∏ ℓ ∈ Finset.range (M + 1) \ {m₀},
            Polynomial.C ((2 : ℝ) ^ (-(m₀ : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)))⁻¹ *
              (Polynomial.X - Polynomial.C ((2 : ℝ) ^ (-(ℓ : ℤ))))).natDegree
        ≤ ∑ ℓ ∈ Finset.range (M + 1) \ {m₀},
            (Polynomial.C ((2 : ℝ) ^ (-(m₀ : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)))⁻¹ *
              (Polynomial.X - Polynomial.C ((2 : ℝ) ^ (-(ℓ : ℤ))))).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _ℓ ∈ Finset.range (M + 1) \ {m₀}, 1 := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          calc (Polynomial.C ((2 : ℝ) ^ (-(m₀ : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)))⁻¹ *
                  (Polynomial.X - Polynomial.C ((2 : ℝ) ^ (-(ℓ : ℤ))))).natDegree
              ≤ (Polynomial.C ((2 : ℝ) ^ (-(m₀ : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)))⁻¹).natDegree +
                  (Polynomial.X - Polynomial.C ((2 : ℝ) ^ (-(ℓ : ℤ)))).natDegree :=
                Polynomial.natDegree_mul_le
            _ = 1 := by simp
      _ = (Finset.range (M + 1) \ {m₀}).card := by simp
      _ = M := by
          rw [Finset.card_sdiff,
            Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))),
            Finset.card_range, Finset.card_singleton]
          omega
  exact Nat.lt_succ_of_le hdeg

/-- Multivariate expansion of a product of dyadic Lagrange basis values at `2 ^ (-C j)` as a linear
combination of products `∏ j, (2 ^ (-d j)) ^ (C j)`. -/
theorem prod_lagrangeDyadic_eq_sum {p : ℕ} {m : Fin p → ℕ} {M : ℕ}
    (hm : ∀ j, m j ≤ M) (C : Fin p → ℕ) :
    (∏ j : Fin p, lagrangeDyadic (m j) M ((2 : ℝ) ^ (-(C j : ℤ)))) =
      ∑ d ∈ Fintype.piFinset (fun _ : Fin p ↦ Finset.range (M + 1)),
        (∏ j : Fin p, (lagrangeDyadicPoly (m j) M).coeff (d j)) *
          ∏ j : Fin p, ((2 : ℝ) ^ (-(d j : ℤ))) ^ (C j) := by
  have hexp (j : Fin p) :
      lagrangeDyadic (m j) M ((2 : ℝ) ^ (-(C j : ℤ))) =
        ∑ d ∈ Finset.range (M + 1),
          (lagrangeDyadicPoly (m j) M).coeff d * ((2 : ℝ) ^ (-(C j : ℤ))) ^ d :=
    lagrangeDyadic_eq_sum_range (hm j) _
  simp_rw [hexp]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← zpow_natCast ((2 : ℝ) ^ (-(C j : ℤ))), ← zpow_mul,
    ← zpow_natCast ((2 : ℝ) ^ (-(d j : ℤ))), ← zpow_mul]
  congr 1
  ring

/-! ### Bernoulli tail tightness inequality -/

/-- For every `M ≥ 1`, `1 - (1 - M⁻¹) ^ M ≥ 1 / 2`. -/
theorem one_sub_one_sub_inv_pow_ge {M : ℕ} (hM : 1 ≤ M) :
    (1 / 2 : ℝ) ≤ 1 - (1 - (M : ℝ)⁻¹) ^ M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMge : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hinv_le : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hMge
  have hsub_nonneg : 0 ≤ 1 - (M : ℝ)⁻¹ := sub_nonneg.mpr hinv_le
  have hprod : (1 - (M : ℝ)⁻¹) * (1 + (M : ℝ)⁻¹) ≤ 1 := by
    nlinarith [sq_nonneg ((M : ℝ)⁻¹)]
  have hpow_prod : (1 - (M : ℝ)⁻¹) ^ M * (1 + (M : ℝ)⁻¹) ^ M ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) hprod
  have hbern : (2 : ℝ) ≤ (1 + (M : ℝ)⁻¹) ^ M := by
    have h1 := one_add_mul_le_pow (a := (M : ℝ)⁻¹) (by linarith [inv_nonneg.mpr hMpos.le]) M
    have hmul : (M : ℝ) * (M : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hMpos.ne'
    linarith
  have hle_half : (1 - (M : ℝ)⁻¹) ^ M * 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hbern (pow_nonneg hsub_nonneg M)).trans hpow_prod
  linarith

/-! ### Fredholm determinant zero-th term, congruence, scaling, and perturbation bounds -/

/-- The `k = 0` Fredholm determinant integral term equals `1`. -/
@[simp, grind =]
theorem bbpFredholmT_zero (K : ℝ → ℝ → ℝ) (s : ℝ) : bbpFredholmT K s 0 = 1 := by
  rw [bbp_fhTerm_def]
  simp only [Matrix.det_isEmpty, integral_const, smul_eq_mul, mul_one,
    show Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Ioi s) = Set.univ by ext x; simp,
    Measure.restrict_univ, Measure.real_def]
  change ((Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ).toReal = 1
  simp

/-- Two kernels agreeing on `(s, ∞) × ((s, ∞) \ {c})` have identical `k`-th Fredholm terms. -/
theorem bbpFredholmT_congr_ae_avoid {K₁ K₂ : ℝ → ℝ → ℝ} {s c : ℝ}
    (hK : ∀ x > s, ∀ y > s, y ≠ c → K₁ x y = K₂ x y) (k : ℕ) :
    bbpFredholmT K₁ s k = bbpFredholmT K₂ s k := by
  rw [bbp_fhTerm_def, bbp_fhTerm_def]
  refine setIntegral_congr_ae (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) ?_
  have hae : ∀ᵐ x : Fin k → ℝ ∂volume, ∀ j : Fin k, x j ≠ c := by
    rw [ae_all_iff]
    intro j
    have hnull : (volume : Measure (Fin k → ℝ)) {x : Fin k → ℝ | ¬ x j ≠ c} = 0 := by
      have hset : {x : Fin k → ℝ | ¬ x j ≠ c} = (fun x : Fin k → ℝ ↦ x j) ⁻¹' ({c} : Set ℝ) := by
        ext x; simp
      rw [hset]
      have hqmp :=
        Measure.quasiMeasurePreserving_eval (fun _ : Fin k ↦ (volume : Measure ℝ)) j
      exact hqmp.preimage_null Real.volume_singleton
    exact measure_mono_null (fun _ hx ↦ hx) hnull
  filter_upwards [hae] with x hx hmem
  congr 1
  ext i j
  exact hK (x i) (hmem i (Set.mem_univ i)) (x j) (hmem j (Set.mem_univ j)) (hx j)

/-- Two kernels agreeing on `(s, ∞) × ((s, ∞) \ {c})` have identical Fredholm determinants. -/
theorem bbpFredDet_congr_ae_avoid {K₁ K₂ : ℝ → ℝ → ℝ} {s c : ℝ}
    (hK : ∀ x > s, ∀ y > s, y ≠ c → K₁ x y = K₂ x y) :
    bbpFredDet K₁ s = bbpFredDet K₂ s := by
  rw [bbpFredDet_def, bbpFredDet_def]
  simp_rw [bbpFredholmT_congr_ae_avoid hK]

/-- Affine change-of-variables identity for `bbpFredholmT`: rescaling by `x = β + u / α`
(`α > 0`) scales the kernel by `α⁻¹` and shifts the cutoff from `β + a / α` to `a`. -/
theorem bbpFredholmT_affine_scale {K : ℝ → ℝ → ℝ} {α : ℝ} (hα : 0 < α) (β a : ℝ) (k : ℕ) :
    bbpFredholmT K (β + a / α) k =
      bbpFredholmT (fun x y ↦ α⁻¹ * K (β + x / α) (β + y / α)) a k := by
  rw [fredholmTerm_shift K (β + a / α) k,
    fredholmTerm_shift (fun x y ↦ α⁻¹ * K (β + x / α) (β + y / α)) a k]
  let K' : ℝ → ℝ → ℝ := fun x y ↦ K (x + (β + a / α)) (y + (β + a / α))
  have hK' : (fun x y ↦ α⁻¹ * K (β + (x + a) / α) (β + (y + a) / α)) =
      fun x y ↦ α⁻¹ * K' (x / α) (y / α) := by
    ext x y
    dsimp only [K']
    congr 1
    rw [add_div, add_div]
    congr 1 <;> ring
  rw [hK', bbp_fhTerm_def, bbp_fhTerm_def]
  have hdet (x : Fin k → ℝ) :
      (Matrix.of fun i j : Fin k ↦ α⁻¹ * K' (x i / α) (x j / α)).det =
        (α⁻¹) ^ k * (Matrix.of fun i j : Fin k ↦ K' ((α⁻¹ • x) i) ((α⁻¹ • x) j)).det := by
    have hmat : (Matrix.of fun i j : Fin k ↦ α⁻¹ * K' (x i / α) (x j / α)) =
        α⁻¹ • Matrix.of fun i j : Fin k ↦ K' ((α⁻¹ • x) i) ((α⁻¹ • x) j) := by
      ext i j
      simp [Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
  simp_rw [hdet]
  rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos (μ := volume)
    (f := fun x : Fin k → ℝ ↦ (Matrix.of fun i j : Fin k ↦ K' (x i) (x j)).det)
    (Set.pi Set.univ fun _ : Fin k ↦ Set.Ioi (0 : ℝ)) (inv_pos.mpr hα)]
  have hset : α⁻¹ • Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)) =
      Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)) := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hα.ne'), inv_inv]
    simp only [Set.mem_univ_pi, Pi.smul_apply, smul_eq_mul, Set.mem_Ioi]
    exact forall_congr' fun i ↦ mul_pos_iff_of_pos_left hα
  rw [hset, Module.finrank_pi, Fintype.card_fin, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero k (inv_ne_zero hα.ne')), one_mul]

/-- Affine change-of-variables invariance of `bbpFredDet`. -/
theorem bbpFredDet_affine_scale {K : ℝ → ℝ → ℝ} {α : ℝ} (hα : 0 < α) (β a : ℝ) :
    bbpFredDet K (β + a / α) =
      bbpFredDet (fun x y ↦ α⁻¹ * K (β + x / α) (β + y / α)) a := by
  rw [bbpFredDet_def, bbpFredDet_def]
  simp_rw [bbpFredholmT_affine_scale hα β a]

/-- Small-kernel perturbation bound for `bbpFredDet`: if `|K x y| ≤ η * A * exp(-c * x)` on
`(s, ∞)²` with `0 ≤ η ≤ 1`, then `|bbpFredDet K s - 1|` is bounded by `η` times the Hadamard
majorant series. -/
theorem abs_bbpFredDet_sub_one_le_of_small_bound {K : ℝ → ℝ → ℝ}
    (hK : Measurable (Function.uncurry K)) {s c A η : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hbound : ∀ x > s, ∀ y > s, |K x y| ≤ η * A * Real.exp (-c * x)) :
    |bbpFredDet K s - 1| ≤
      η * ∑' k : ℕ,
        (k : ℝ) ^ ((k : ℝ) / 2) * (A * Real.exp (-c * s) / c) ^ k / (k.factorial : ℝ) := by
  let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / (k.factorial : ℝ) * bbpFredholmT K s k
  let R : ℝ := A * Real.exp (-c * s) / c
  let g : ℕ → ℝ := fun k ↦ (k : ℝ) ^ ((k : ℝ) / 2) * R ^ k / (k.factorial : ℝ)
  have hR : 0 ≤ R := by positivity
  have hg_nonneg (k : ℕ) : 0 ≤ g k := by dsimp only [g]; positivity
  have hg_sum : Summable g := summable_hadamard_series hR
  have hf_bound (k : ℕ) : |f k| ≤ η ^ k * g k := by
    dsimp only [f, g, R]
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))]
    have hle := abs_fredholmTerm_le_of_row_exp_bound hK hc (mul_nonneg hη0 hA) hbound k
    have hpow : (η * A * Real.exp (-c * s) / c) ^ k =
        η ^ k * (A * Real.exp (-c * s) / c) ^ k := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hpow] at hle
    calc 1 / (k.factorial : ℝ) * |bbpFredholmT K s k|
        ≤ 1 / (k.factorial : ℝ) *
            ((k : ℝ) ^ ((k : ℝ) / 2) * (η ^ k * (A * Real.exp (-c * s) / c) ^ k)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = η ^ k * ((k : ℝ) ^ ((k : ℝ) / 2) * (A * Real.exp (-c * s) / c) ^ k /
            (k.factorial : ℝ)) := by ring
  have hf_sum : Summable f :=
    Summable.of_norm_bounded hg_sum fun k ↦ by
      rw [Real.norm_eq_abs]
      exact (hf_bound k).trans
        (mul_le_of_le_one_left (hg_nonneg k) (pow_le_one₀ hη0 hη1))
  have hf0 : f 0 = 1 := by
    simp [f]
  have hsub : bbpFredDet K s - 1 = ∑' k : ℕ, f (k + 1) := by
    rw [bbpFredDet_def, show (fun k ↦ (-1 : ℝ) ^ k / (k.factorial : ℝ) * bbpFredholmT K s k) = f
      from rfl, hf_sum.tsum_eq_zero_add, hf0]
    ring
  have hf_succ_bound (k : ℕ) : |f (k + 1)| ≤ η * g (k + 1) := by
    have hηpow : η ^ (k + 1) ≤ η := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hη0 (pow_le_one₀ hη0 hη1)
    exact (hf_bound (k + 1)).trans (mul_le_mul_of_nonneg_right hηpow (hg_nonneg (k + 1)))
  have hf_succ_sum : Summable fun k : ℕ ↦ f (k + 1) := (summable_nat_add_iff 1).mpr hf_sum
  have hg_succ_sum : Summable fun k : ℕ ↦ g (k + 1) := (summable_nat_add_iff 1).mpr hg_sum
  rw [hsub]
  calc |∑' k : ℕ, f (k + 1)|
      ≤ ∑' k : ℕ, |f (k + 1)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf_succ_sum.norm
    _ ≤ ∑' k : ℕ, η * g (k + 1) :=
        Summable.tsum_le_tsum hf_succ_bound hf_succ_sum.abs (hg_succ_sum.mul_left η)
    _ = η * ∑' k : ℕ, g (k + 1) := tsum_mul_left
    _ ≤ η * ∑' k : ℕ, g k := by
        refine mul_le_mul_of_nonneg_left ?_ hη0
        rw [hg_sum.tsum_eq_zero_add]
        linarith [hg_nonneg 0]

end ProbabilityTheory
