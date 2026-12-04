module

public import PaperLib.RingTheory.Valuation.LeviCivita.Basic
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Weak Semi-Norms, Regular Sequences, and the Shamseddine--Berz Convergence Criterion

For a normed coefficient ring `R` (or normed field `K`, specializing directly to `LeviCivita ℝ`
and `LeviCivita ℂ`), this file develops the locally convex *weak* topology on `LeviCivita R`
introduced by Berz and Shamseddine--Berz, together with *regular sequences* whose supports have
left-finite union:

1. **Truncation semi-norms `semiNorm r a` (`‖a‖_r`)**:
   - Defined at every real cutoff `r : ℝ` as `sSup ((fun q : ℚ ↦ ‖a.coeff q‖) '' {q : ℚ | q ≤ r})`.
   - Finiteness and maximum attainment via left-finiteness of `a.support`, yielding unconditional
     `≤` and `<` characterizations (`semiNorm_le_iff`, `semiNorm_lt_iff`), monotonicity in `r`,
     subadditivity, scalar/monomial laws (`semiNorm_C_mul`, `semiNorm_smul`, `semiNorm_dPow_mul`),
     star-invariance (`semiNorm_star`), and separation of points
     (`eq_zero_of_forall_semiNorm_eq_zero`).
2. **Weak convergence `TendstoWeak` and weak Cauchy sequences `IsWeakCauchy`**:
   - Single-parameter definition (`semiNorm (1 / r) (u n - a) < r` for `r > 0`) and equivalence
     with the two-parameter cutoff/tolerance formulation (`tendstoWeak_iff_forall_pos`,
     `tendstoWeak_iff_eventually`, `isWeakCauchy_iff_forall_pos`).
   - Uniqueness of weak limits (`TendstoWeak.unique`), unconditional continuity of linear,
     monomial-shift, and star operations, series term-vanishing (`tendstoWeak_zero_of_series`),
     implication from truncation/strong convergence (`tendstoWeak_of_forall_eventually_truncEquiv`),
     and weak Cauchy incompleteness over every nontrivially normed field
     (`exists_isWeakCauchy_and_not_tendstoWeak`).
3. **Regular sequences `IsRegularSeq`, Shamseddine--Berz criterion, power regularity, and
   continuity of multiplication and inversion**:
   - Closure of `IsRegularSeq` under eventual congruence, finite sums, Cauchy products, shifts,
     conjugation, subsequences, and permutations, plus the exact domain characterization
     `isRegularSeq_pow_iff` (`IsRegularSeq (a ^ ·) ↔ IsAtMostFinite a`).
   - Shamseddine--Berz weak convergence criterion (`TendstoWeak.tendsto_coeff`,
     `TendstoWeak.tendstoUniformlyOn_bddAbove`, `tendstoWeak_of_isRegularSeq_of_tendsto_coeff`,
     `tendstoWeak_iff_tendsto_coeff_of_isRegularSeq`,
     `exists_tendstoWeak_of_isRegularSeq_of_tendsto_coeff`,
     `IsRegularSeq.exists_tendstoWeak_iff_isWeakCauchy`).
   - Weak continuity of regular multiplication (`TendstoWeak.mul_of_isRegularSeq`), geometric
     nullity of powers (`tendstoWeak_pow_zero_of_isInfinitelySmall`,
     `tendstoWeak_pow_zero_of_norm_coeff_zero_lt_one`), and regularity and weak continuity of
     inversion (`IsRegularSeq.inv_of_tendstoWeak`, `TendstoWeak.inv_of_isRegularSeq`).

## Main declarations

- `PaperLib.LeviCivita.semiNorm`, `PaperLib.LeviCivita.exists_norm_coeff_eq_semiNorm`,
  `PaperLib.LeviCivita.semiNorm_le_iff`, `PaperLib.LeviCivita.semiNorm_lt_iff`,
  `PaperLib.LeviCivita.semiNorm_mono`, `PaperLib.LeviCivita.semiNorm_C_mul`,
  `PaperLib.LeviCivita.semiNorm_smul`, `PaperLib.LeviCivita.semiNorm_dPow_mul`,
  `PaperLib.LeviCivita.semiNorm_star`, `PaperLib.LeviCivita.eq_zero_of_forall_semiNorm_eq_zero`
- `PaperLib.LeviCivita.TendstoWeak`, `PaperLib.LeviCivita.tendstoWeak_iff_forall_pos`,
  `PaperLib.LeviCivita.tendstoWeak_iff_eventually`, `PaperLib.LeviCivita.TendstoWeak.unique`,
  `PaperLib.LeviCivita.tendstoWeak_zero_of_series`, `PaperLib.LeviCivita.IsWeakCauchy`,
  `PaperLib.LeviCivita.TendstoWeak.isWeakCauchy`,
  `PaperLib.LeviCivita.exists_isWeakCauchy_and_not_tendstoWeak`
- `PaperLib.LeviCivita.IsRegularSeq`, `PaperLib.LeviCivita.IsRegularSeq.congr_eventually`,
  `PaperLib.LeviCivita.IsRegularSeq.mul`, `PaperLib.LeviCivita.isRegularSeq_pow_iff`
- `PaperLib.LeviCivita.TendstoWeak.tendsto_coeff`,
  `PaperLib.LeviCivita.TendstoWeak.tendstoUniformlyOn_bddAbove`,
  `PaperLib.LeviCivita.tendstoWeak_of_isRegularSeq_of_tendsto_coeff`,
  `PaperLib.LeviCivita.exists_tendstoWeak_of_isRegularSeq_of_tendsto_coeff`,
  `PaperLib.LeviCivita.IsRegularSeq.exists_tendstoWeak_iff_isWeakCauchy`
- `PaperLib.LeviCivita.TendstoWeak.mul_of_isRegularSeq`,
  `PaperLib.LeviCivita.tendstoWeak_pow_zero_of_isInfinitelySmall`,
  `PaperLib.LeviCivita.tendstoWeak_pow_zero_of_norm_coeff_zero_lt_one`,
  `PaperLib.LeviCivita.IsRegularSeq.inv_of_tendstoWeak`,
  `PaperLib.LeviCivita.TendstoWeak.inv_of_isRegularSeq`
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped Pointwise

namespace PaperLib.LeviCivita

/-! ### 1. Truncation semi-norms `semiNorm` -/

section SemiNormRing
variable {R : Type*} [NormedRing R]

/-- Below any real cutoff `r : ℝ`, the rational slice `{q : ℚ | (q : ℝ) ≤ r}` is nonempty. -/
theorem nonempty_rat_cast_le (r : ℝ) : {q : ℚ | (q : ℝ) ≤ r}.Nonempty :=
  ⟨⌊r⌋, by exact_mod_cast Int.floor_le r⟩

/-- At or below any real cutoff `r : ℝ`, a Levi-Civita series has finitely many nonzero
coefficients. -/
theorem finite_support_real_le {S : Type*} [Zero S] (a : LeviCivita S) (r : ℝ) :
    {q ∈ a.support | (q : ℝ) ≤ r}.Finite :=
  (PaperLib.Set.isLeftFinite_rat_iff_forall_real_lt.mp a.isLeftFinite_support (r + 1)).subset
    fun _ hq ↦ ⟨hq.1, by linarith [hq.2]⟩

/-- The set of coefficient norms `{‖a.coeff q‖ | (q : ℝ) ≤ r}` is finite for every real cutoff
`r : ℝ`. -/
theorem finite_image_norm_coeff_le (r : ℝ) (a : LeviCivita R) :
    ((fun q : ℚ ↦ ‖a.coeff q‖) '' {q : ℚ | (q : ℝ) ≤ r}).Finite := by
  refine ((Set.finite_singleton (0 : ℝ)).union
    ((finite_support_real_le a r).image fun q : ℚ ↦ ‖a.coeff q‖)).subset ?_
  rintro _ ⟨q, hqr, rfl⟩
  rcases eq_or_ne (a.coeff q) 0 with h0 | hne
  · exact Or.inl (by simp [h0])
  · exact Or.inr ⟨q, ⟨hne, hqr⟩, rfl⟩

private theorem nonempty_image_norm_coeff_le (r : ℝ) (a : LeviCivita R) :
    ((fun q : ℚ ↦ ‖a.coeff q‖) '' {q : ℚ | (q : ℝ) ≤ r}).Nonempty :=
  (nonempty_rat_cast_le r).image _

private theorem bddAbove_image_norm_coeff_le (r : ℝ) (a : LeviCivita R) :
    BddAbove ((fun q : ℚ ↦ ‖a.coeff q‖) '' {q : ℚ | (q : ℝ) ≤ r}) :=
  (finite_image_norm_coeff_le r a).bddAbove

/-- The **truncation semi-norm** `‖a‖_r = sup_{(q : ℝ) ≤ r} ‖a.coeff q‖` on `LeviCivita R` at real
cutoff `r : ℝ`. -/
@[expose] def semiNorm (r : ℝ) (a : LeviCivita R) : ℝ :=
  sSup ((fun q : ℚ ↦ ‖a.coeff q‖) '' {q : ℚ | (q : ℝ) ≤ r})

/-- Definitional unfolding of `LeviCivita.semiNorm`. -/
theorem semiNorm_def (r : ℝ) (a : LeviCivita R) :
    semiNorm r a = sSup ((fun q : ℚ ↦ ‖a.coeff q‖) '' {q : ℚ | (q : ℝ) ≤ r}) := rfl

/-- Because `{‖a.coeff q‖ | (q : ℝ) ≤ r}` is finite and nonempty, `semiNorm r a` is attained at
some rational exponent `q` with `(q : ℝ) ≤ r`. -/
theorem exists_norm_coeff_eq_semiNorm (r : ℝ) (a : LeviCivita R) :
    ∃ q : ℚ, (q : ℝ) ≤ r ∧ ‖a.coeff q‖ = semiNorm r a := by
  simpa [semiNorm_def] using
    (nonempty_image_norm_coeff_le r a).csSup_mem (finite_image_norm_coeff_le r a)

/-- Every coefficient at an exponent `(q : ℝ) ≤ r` has norm bounded by `semiNorm r a`. -/
theorem norm_coeff_le_semiNorm {r : ℝ} {a : LeviCivita R} {q : ℚ} (hq : (q : ℝ) ≤ r) :
    ‖a.coeff q‖ ≤ semiNorm r a :=
  le_csSup (bddAbove_image_norm_coeff_le r a) ⟨q, hq, rfl⟩

/-- Every coefficient `a.coeff q` has norm bounded by `semiNorm (q : ℝ) a`. -/
theorem norm_coeff_le_semiNorm_self (q : ℚ) (a : LeviCivita R) :
    ‖a.coeff q‖ ≤ semiNorm (q : ℝ) a :=
  norm_coeff_le_semiNorm le_rfl

@[grind =] theorem semiNorm_le_iff {r M : ℝ} {a : LeviCivita R} :
    semiNorm r a ≤ M ↔ ∀ q : ℚ, (q : ℝ) ≤ r → ‖a.coeff q‖ ≤ M := by
  rw [semiNorm_def, csSup_le_iff (bddAbove_image_norm_coeff_le r a)
    (nonempty_image_norm_coeff_le r a)]
  simp

/-- Support-restricted upper-bound characterization of `semiNorm r a` for `0 ≤ M`. -/
theorem semiNorm_le_iff_of_support {r M : ℝ} {a : LeviCivita R} (hM : 0 ≤ M) :
    semiNorm r a ≤ M ↔ ∀ q ∈ a.support, (q : ℝ) ≤ r → ‖a.coeff q‖ ≤ M := by
  rw [semiNorm_le_iff]
  refine ⟨fun h q _ hqr ↦ h q hqr, fun h q hqr ↦ ?_⟩
  rcases eq_or_ne (a.coeff q) 0 with h0 | hne
  · simpa [h0] using hM
  · exact h q hne hqr

@[grind =] theorem semiNorm_lt_iff {r M : ℝ} {a : LeviCivita R} :
    semiNorm r a < M ↔ ∀ q : ℚ, (q : ℝ) ≤ r → ‖a.coeff q‖ < M := by
  refine ⟨fun h q hqr ↦ (norm_coeff_le_semiNorm hqr).trans_lt h, fun h ↦ ?_⟩
  obtain ⟨q₀, hq₀, heq⟩ := exists_norm_coeff_eq_semiNorm r a
  exact heq ▸ h q₀ hq₀

/-- Support-restricted strict upper-bound characterization of `semiNorm r a` for `0 < M`. -/
theorem semiNorm_lt_iff_of_support {r M : ℝ} {a : LeviCivita R} (hM : 0 < M) :
    semiNorm r a < M ↔ ∀ q ∈ a.support, (q : ℝ) ≤ r → ‖a.coeff q‖ < M := by
  rw [semiNorm_lt_iff]
  refine ⟨fun h q _ hqr ↦ h q hqr, fun h q hqr ↦ ?_⟩
  rcases eq_or_ne (a.coeff q) 0 with h0 | hne
  · simpa [h0] using hM
  · exact h q hne hqr

/-- `semiNorm r a` is always nonnegative. -/
theorem semiNorm_nonneg (r : ℝ) (a : LeviCivita R) : 0 ≤ semiNorm r a := by
  obtain ⟨q, hq⟩ := nonempty_rat_cast_le r
  exact (norm_nonneg (a.coeff q)).trans (norm_coeff_le_semiNorm hq)

@[simp, grind =] theorem semiNorm_zero (r : ℝ) : semiNorm r (0 : LeviCivita R) = 0 :=
  le_antisymm (semiNorm_le_iff.mpr fun _ _ ↦ by simp) (semiNorm_nonneg r 0)

@[simp, grind =] theorem semiNorm_neg (r : ℝ) (a : LeviCivita R) :
    semiNorm r (-a) = semiNorm r a := by
  simp only [semiNorm_def, coeff_neg, norm_neg]

/-- Subadditivity `‖a + b‖_r ≤ ‖a‖_r + ‖b‖_r` of the truncation semi-norms. -/
theorem semiNorm_add_le (r : ℝ) (a b : LeviCivita R) :
    semiNorm r (a + b) ≤ semiNorm r a + semiNorm r b :=
  semiNorm_le_iff.mpr fun q hq ↦ by
    rw [coeff_add]
    exact (norm_add_le _ _).trans (add_le_add (norm_coeff_le_semiNorm hq)
      (norm_coeff_le_semiNorm hq))

/-- Triangle bound `‖a - b‖_r ≤ ‖a‖_r + ‖b‖_r` on differences. -/
theorem semiNorm_sub_le (r : ℝ) (a b : LeviCivita R) :
    semiNorm r (a - b) ≤ semiNorm r a + semiNorm r b := by
  simpa only [sub_eq_add_neg, semiNorm_neg] using semiNorm_add_le r a (-b)

/-- Symmetry `‖a - b‖_r = ‖b - a‖_r` of `semiNorm` on differences. -/
theorem semiNorm_sub_comm (r : ℝ) (a b : LeviCivita R) :
    semiNorm r (a - b) = semiNorm r (b - a) := by
  rw [← neg_sub b a, semiNorm_neg]

/-- Finite-sum triangle inequality for `semiNorm`. -/
theorem semiNorm_finset_sum_le {ι : Type*} (s : Finset ι) (r : ℝ) (f : ι → LeviCivita R) :
    semiNorm r (∑ i ∈ s, f i) ≤ ∑ i ∈ s, semiNorm r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (semiNorm_add_le r _ _).trans (add_le_add_right ih _)

/-- Monotonicity of `semiNorm r a` in the cutoff `r`. -/
theorem semiNorm_mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (a : LeviCivita R) :
    semiNorm r₁ a ≤ semiNorm r₂ a :=
  semiNorm_le_iff.mpr fun _ hq ↦ norm_coeff_le_semiNorm (hq.trans hr)

/-- Submultiplicative bound `‖C c * a‖_r ≤ ‖c‖ * ‖a‖_r` for constant multiplication on the left. -/
theorem semiNorm_C_mul_le (r : ℝ) (c : R) (a : LeviCivita R) :
    semiNorm r (C c * a) ≤ ‖c‖ * semiNorm r a :=
  semiNorm_le_iff.mpr fun q hq ↦ by
    rw [coeff_C_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_coeff_le_semiNorm hq)
      (norm_nonneg c))

/-- Submultiplicative bound `‖a * C c‖_r ≤ ‖a‖_r * ‖c‖` for constant multiplication on the
right. -/
theorem semiNorm_mul_C_le (r : ℝ) (a : LeviCivita R) (c : R) :
    semiNorm r (a * C c) ≤ semiNorm r a * ‖c‖ :=
  semiNorm_le_iff.mpr fun q hq ↦ by
    rw [coeff_mul_C]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_coeff_le_semiNorm hq)
      (norm_nonneg c))

@[simp, grind =] theorem semiNorm_dPow_mul (r : ℝ) (q₀ : ℚ) (a : LeviCivita R) :
    semiNorm r (dPow q₀ * a) = semiNorm (r - q₀) a := by
  refine le_antisymm (semiNorm_le_iff.mpr fun q hq ↦ ?_) (semiNorm_le_iff.mpr fun p hp ↦ ?_)
  · rw [coeff_dPow_mul]
    exact norm_coeff_le_semiNorm (by push_cast; linarith)
  · have hqp : p = p + q₀ - q₀ := by ring
    rw [hqp, ← coeff_dPow_mul q₀ a (p + q₀)]
    exact norm_coeff_le_semiNorm (by push_cast; linarith)

@[simp, grind =] theorem semiNorm_mul_dPow (r : ℝ) (a : LeviCivita R) (q₀ : ℚ) :
    semiNorm r (a * dPow q₀) = semiNorm (r - q₀) a := by
  refine le_antisymm (semiNorm_le_iff.mpr fun q hq ↦ ?_) (semiNorm_le_iff.mpr fun p hp ↦ ?_)
  · rw [coeff_mul_dPow]
    exact norm_coeff_le_semiNorm (by push_cast; linarith)
  · have hqp : p = p + q₀ - q₀ := by ring
    rw [hqp, ← coeff_mul_dPow a q₀ (p + q₀)]
    exact norm_coeff_le_semiNorm (by push_cast; linarith)

@[simp, grind =] theorem semiNorm_star [StarRing R] [NormedStarGroup R] (r : ℝ)
    (a : LeviCivita R) : semiNorm r (star a) = semiNorm r a := by
  simp only [semiNorm_def, coeff_star, norm_star]

@[grind =] theorem semiNorm_eq_zero_iff {r : ℝ} {a : LeviCivita R} :
    semiNorm r a = 0 ↔ ∀ q : ℚ, (q : ℝ) ≤ r → a.coeff q = 0 := by
  refine ⟨fun h q hq ↦ norm_eq_zero.mp (le_antisymm (h ▸ norm_coeff_le_semiNorm hq)
    (norm_nonneg _)), fun h ↦ le_antisymm (semiNorm_le_iff.mpr fun q hq ↦ by simp [h q hq])
      (semiNorm_nonneg r a)⟩

/-- Truncation congruence `TruncEquiv r a b` implies `semiNorm (r : ℝ) (a - b) = 0`. -/
theorem semiNorm_sub_eq_zero_of_truncEquiv {r : ℚ} {a b : LeviCivita R} (h : TruncEquiv r a b) :
    semiNorm (r : ℝ) (a - b) = 0 :=
  semiNorm_eq_zero_iff.mpr fun q hq ↦ sub_eq_zero.mpr (truncEquiv_iff.mp h q (Rat.cast_le.mp hq))

/-- If `semiNorm r a = 0` at every rational cutoff `r : ℚ`, then `a = 0`. -/
theorem eq_zero_of_forall_semiNorm_eq_zero {a : LeviCivita R}
    (h : ∀ r : ℚ, semiNorm (r : ℝ) a = 0) : a = 0 := by
  ext q
  exact (semiNorm_eq_zero_iff.mp (h q) q le_rfl).trans (coeff_zero q).symm

@[simp] theorem forall_semiNorm_rat_eq_zero_iff {a : LeviCivita R} :
    (∀ r : ℚ, semiNorm (r : ℝ) a = 0) ↔ a = 0 :=
  ⟨eq_zero_of_forall_semiNorm_eq_zero, fun h r ↦ by simp [h]⟩

end SemiNormRing

section SemiNormField
variable {K : Type*} [NormedField K]

@[simp, grind =] theorem semiNorm_C_mul (r : ℝ) (c : K) (a : LeviCivita K) :
    semiNorm r (C c * a) = ‖c‖ * semiNorm r a := by
  refine le_antisymm (semiNorm_C_mul_le r c a) ?_
  obtain ⟨q, hq, heq⟩ := exists_norm_coeff_eq_semiNorm r a
  calc ‖c‖ * semiNorm r a = ‖c * a.coeff q‖ := by rw [← heq, norm_mul]
    _ = ‖(C c * a).coeff q‖ := by rw [coeff_C_mul]
    _ ≤ semiNorm r (C c * a) := norm_coeff_le_semiNorm hq

@[simp, grind =] theorem semiNorm_mul_C (r : ℝ) (a : LeviCivita K) (c : K) :
    semiNorm r (a * C c) = semiNorm r a * ‖c‖ := by
  rw [mul_comm a (C c), semiNorm_C_mul, mul_comm]

@[simp, grind =] theorem semiNorm_smul (r : ℝ) (c : K) (a : LeviCivita K) :
    semiNorm r (c • a) = ‖c‖ * semiNorm r a := by
  have heq : c • a = C c * a := by ext q; simp [smul_eq_mul]
  rw [heq, semiNorm_C_mul]

end SemiNormField

/-! ### 2. Weak convergence `TendstoWeak` and weak Cauchy sequences `IsWeakCauchy` -/

section WeakConvergenceRing
variable {R : Type*} [NormedRing R]

/-- **Weak convergence** `u n →_wk a` on `LeviCivita R` (Shamseddine--Berz): for every `r > 0`,
`semiNorm (1 / r) (u n - a) < r` holds for all sufficiently large `n`. -/
@[expose] def TendstoWeak (u : ℕ → LeviCivita R) (a : LeviCivita R) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ N₀ : ℕ, ∀ n > N₀, semiNorm (1 / r) (u n - a) < r

/-- Definitional unfolding of `LeviCivita.TendstoWeak`. -/
theorem tendstoWeak_def (u : ℕ → LeviCivita R) (a : LeviCivita R) :
    TendstoWeak u a = ∀ r : ℝ, 0 < r → ∃ N₀ : ℕ, ∀ n > N₀, semiNorm (1 / r) (u n - a) < r := rfl

/-- Two-parameter positive cutoff/tolerance characterization of weak convergence. -/
theorem tendstoWeak_iff_forall_pos {u : ℕ → LeviCivita R} {a : LeviCivita R} :
    TendstoWeak u a ↔
      ∀ r₀ : ℝ, 0 < r₀ → ∀ r₁ : ℝ, 0 < r₁ → ∃ N₀ : ℕ, ∀ n > N₀, semiNorm r₀ (u n - a) < r₁ := by
  refine ⟨fun h r₀ hr₀ r₁ hr₁ ↦ ?_, fun h r hr ↦ h (1 / r) (one_div_pos.mpr hr) r hr⟩
  rcases lt_or_ge (r₀ * r₁) 1 with hlt | hge
  · obtain ⟨N₀, hN₀⟩ := h r₁ hr₁
    have hr₀_le : r₀ ≤ 1 / r₁ := ((lt_div_iff₀ hr₁).mpr hlt).le
    exact ⟨N₀, fun n hn ↦ (semiNorm_mono hr₀_le _).trans_lt (hN₀ n hn)⟩
  · obtain ⟨N₀, hN₀⟩ := h (1 / r₀) (one_div_pos.mpr hr₀)
    have hr₁_ge : 1 / r₀ ≤ r₁ := (div_le_iff₀' hr₀).mpr hge
    refine ⟨N₀, fun n hn ↦ ?_⟩
    simpa only [one_div_one_div] using (hN₀ n hn).trans_le hr₁_ge

/-- Filter characterization of weak convergence across all real cutoffs `r₀ : ℝ` and positive
tolerances `ε > 0`. -/
theorem tendstoWeak_iff_eventually {u : ℕ → LeviCivita R} {a : LeviCivita R} :
    TendstoWeak u a ↔ ∀ r₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, semiNorm r₀ (u n - a) < ε := by
  rw [tendstoWeak_iff_forall_pos]
  refine ⟨fun h r₀ ε hε ↦ ?_, fun h r₀ _ r₁ hr₁ ↦ ?_⟩
  · let r₀' : ℝ := max r₀ 1
    obtain ⟨N₀, hN₀⟩ := h r₀' (lt_of_lt_of_le zero_lt_one (le_max_right r₀ 1)) ε hε
    refine eventually_atTop.mpr ⟨N₀ + 1, fun n hn ↦ ?_⟩
    exact (semiNorm_mono (le_max_left r₀ 1) _).trans_lt (hN₀ n (by omega))
  · obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h r₀ r₁ hr₁)
    exact ⟨N₀, fun n hn ↦ hN₀ n hn.le⟩

/-- Weak limits in `LeviCivita R` are unique. -/
theorem TendstoWeak.unique {u : ℕ → LeviCivita R} {a b : LeviCivita R}
    (ha : TendstoWeak u a) (hb : TendstoWeak u b) : a = b := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_semiNorm_eq_zero fun r ↦ ?_
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (semiNorm_nonneg (r : ℝ) (a - b))
  rw [zero_add]
  have half_pos : 0 < ε / 2 := half_pos hε
  obtain ⟨n, hna, hnb⟩ := ((tendstoWeak_iff_eventually.mp ha (r : ℝ) (ε / 2) half_pos).and
    (tendstoWeak_iff_eventually.mp hb (r : ℝ) (ε / 2) half_pos)).exists
  have hsub : a - b = (u n - b) - (u n - a) := by abel
  calc semiNorm (r : ℝ) (a - b)
      = semiNorm (r : ℝ) ((u n - b) - (u n - a)) := by rw [hsub]
    _ ≤ semiNorm (r : ℝ) (u n - b) + semiNorm (r : ℝ) (u n - a) := semiNorm_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hnb hna
    _ = ε := add_halves ε

/-- Every constant sequence converges weakly to its constant value. -/
@[simp] theorem tendstoWeak_const (a : LeviCivita R) : TendstoWeak (fun _ ↦ a) a :=
  tendstoWeak_iff_eventually.mpr fun _ _ hε ↦ Eventually.of_forall fun _ ↦ by simpa using hε

/-- Eventual equality at `Filter.atTop` preserves `TendstoWeak`. -/
theorem TendstoWeak.congr_eventually {u v : ℕ → LeviCivita R} {a : LeviCivita R}
    (h : ∀ᶠ n in atTop, u n = v n) : TendstoWeak u a ↔ TendstoWeak v a := by
  simp only [tendstoWeak_iff_eventually]
  refine ⟨fun hu r₀ ε hε ↦ ?_, fun hv r₀ ε hε ↦ ?_⟩
  · filter_upwards [hu r₀ ε hε, h] with n hn heq using heq ▸ hn
  · filter_upwards [hv r₀ ε hε, h] with n hn heq using heq.symm ▸ hn

/-- Eventual truncation congruence at every rational cutoff (i.e., strong convergence) implies
weak convergence. -/
theorem tendstoWeak_of_forall_eventually_truncEquiv {u : ℕ → LeviCivita R} {a : LeviCivita R}
    (h : ∀ r : ℚ, ∀ᶠ n in atTop, TruncEquiv r (u n) a) : TendstoWeak u a := by
  rw [tendstoWeak_iff_eventually]
  intro r₀ ε hε
  obtain ⟨r, hr⟩ := exists_rat_gt r₀
  filter_upwards [h r] with n hn
  calc semiNorm r₀ (u n - a) ≤ semiNorm (r : ℝ) (u n - a) := semiNorm_mono hr.le _
    _ = 0 := semiNorm_sub_eq_zero_of_truncEquiv hn
    _ < ε := hε

/-- Weak convergence is preserved under termwise addition (without regularity). -/
theorem TendstoWeak.add {u v : ℕ → LeviCivita R} {a b : LeviCivita R}
    (hu : TendstoWeak u a) (hv : TendstoWeak v b) :
    TendstoWeak (fun n ↦ u n + v n) (a + b) := by
  rw [tendstoWeak_iff_eventually]
  intro r₀ ε hε
  have h2 : 0 < ε / 2 := half_pos hε
  filter_upwards [tendstoWeak_iff_eventually.mp hu r₀ (ε / 2) h2,
    tendstoWeak_iff_eventually.mp hv r₀ (ε / 2) h2] with n hnu hnv
  have heq : u n + v n - (a + b) = (u n - a) + (v n - b) := by abel
  calc semiNorm r₀ (u n + v n - (a + b))
      = semiNorm r₀ ((u n - a) + (v n - b)) := by rw [heq]
    _ ≤ semiNorm r₀ (u n - a) + semiNorm r₀ (v n - b) := semiNorm_add_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hnu hnv
    _ = ε := add_halves ε

/-- Weak convergence is preserved under termwise negation. -/
theorem TendstoWeak.neg {u : ℕ → LeviCivita R} {a : LeviCivita R} (hu : TendstoWeak u a) :
    TendstoWeak (fun n ↦ -u n) (-a) := by
  rw [tendstoWeak_iff_eventually]
  intro r₀ ε hε
  filter_upwards [tendstoWeak_iff_eventually.mp hu r₀ ε hε] with n hn
  have heq : -u n - -a = -(u n - a) := by abel
  simpa only [heq, semiNorm_neg] using hn

/-- Weak convergence is preserved under termwise subtraction. -/
theorem TendstoWeak.sub {u v : ℕ → LeviCivita R} {a b : LeviCivita R}
    (hu : TendstoWeak u a) (hv : TendstoWeak v b) :
    TendstoWeak (fun n ↦ u n - v n) (a - b) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Weak convergence is preserved under finite sums. -/
theorem TendstoWeak.finset_sum {ι : Type*} (s : Finset ι) {u : ι → ℕ → LeviCivita R}
    {a : ι → LeviCivita R} (h : ∀ i ∈ s, TendstoWeak (u i) (a i)) :
    TendstoWeak (fun n ↦ ∑ i ∈ s, u i n) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Left multiplication by a constant `C c` preserves weak convergence. -/
theorem TendstoWeak.C_mul (c : R) {u : ℕ → LeviCivita R} {a : LeviCivita R}
    (hu : TendstoWeak u a) : TendstoWeak (fun n ↦ C c * u n) (C c * a) := by
  rw [tendstoWeak_iff_eventually]
  intro r₀ ε hε
  have hc_pos : 0 < ‖c‖ + 1 := by positivity
  filter_upwards [tendstoWeak_iff_eventually.mp hu r₀ (ε / (‖c‖ + 1))
    (div_pos hε hc_pos)] with n hn
  rw [← mul_sub]
  calc semiNorm r₀ (C c * (u n - a))
      ≤ ‖c‖ * semiNorm r₀ (u n - a) := semiNorm_C_mul_le r₀ c (u n - a)
    _ ≤ (‖c‖ + 1) * semiNorm r₀ (u n - a) :=
        mul_le_mul_of_nonneg_right (by linarith) (semiNorm_nonneg r₀ _)
    _ < (‖c‖ + 1) * (ε / (‖c‖ + 1)) := mul_lt_mul_of_pos_left hn hc_pos
    _ = ε := mul_div_cancel₀ ε hc_pos.ne'

/-- Right multiplication by a constant `C c` preserves weak convergence. -/
theorem TendstoWeak.mul_C {u : ℕ → LeviCivita R} {a : LeviCivita R}
    (hu : TendstoWeak u a) (c : R) : TendstoWeak (fun n ↦ u n * C c) (a * C c) := by
  rw [tendstoWeak_iff_eventually]
  intro r₀ ε hε
  have hc_pos : 0 < ‖c‖ + 1 := by positivity
  filter_upwards [tendstoWeak_iff_eventually.mp hu r₀ (ε / (‖c‖ + 1))
    (div_pos hε hc_pos)] with n hn
  rw [← sub_mul]
  calc semiNorm r₀ ((u n - a) * C c)
      ≤ semiNorm r₀ (u n - a) * ‖c‖ := semiNorm_mul_C_le r₀ (u n - a) c
    _ ≤ semiNorm r₀ (u n - a) * (‖c‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (semiNorm_nonneg r₀ _)
    _ < (ε / (‖c‖ + 1)) * (‖c‖ + 1) := mul_lt_mul_of_pos_right hn hc_pos
    _ = ε := div_mul_cancel₀ ε hc_pos.ne'

/-- Left multiplication by a monomial `dPow q₀` preserves weak convergence. -/
theorem TendstoWeak.dPow_mul (q₀ : ℚ) {u : ℕ → LeviCivita R} {a : LeviCivita R}
    (hu : TendstoWeak u a) : TendstoWeak (fun n ↦ dPow q₀ * u n) (dPow q₀ * a) := by
  rw [tendstoWeak_iff_eventually]
  intro r₀ ε hε
  filter_upwards [tendstoWeak_iff_eventually.mp hu (r₀ - q₀) ε hε] with n hn
  simpa only [← mul_sub, semiNorm_dPow_mul] using hn

/-- Right multiplication by a monomial `dPow q₀` preserves weak convergence. -/
theorem TendstoWeak.mul_dPow {u : ℕ → LeviCivita R} {a : LeviCivita R}
    (hu : TendstoWeak u a) (q₀ : ℚ) : TendstoWeak (fun n ↦ u n * dPow q₀) (a * dPow q₀) := by
  rw [tendstoWeak_iff_eventually]
  intro r₀ ε hε
  filter_upwards [tendstoWeak_iff_eventually.mp hu (r₀ - q₀) ε hε] with n hn
  simpa only [← sub_mul, semiNorm_mul_dPow] using hn

/-- Coefficientwise `star` preserves weak convergence over `[StarRing R] [NormedStarGroup R]`. -/
theorem TendstoWeak.star [StarRing R] [NormedStarGroup R] {u : ℕ → LeviCivita R}
    {a : LeviCivita R} (hu : TendstoWeak u a) :
    TendstoWeak (fun n ↦ star (u n)) (star a) := by
  rw [tendstoWeak_iff_eventually]
  intro r₀ ε hε
  filter_upwards [tendstoWeak_iff_eventually.mp hu r₀ ε hε] with n hn
  simpa only [← star_sub, semiNorm_star] using hn

/-- Precomposing with any index map `φ : ℕ → ℕ` tending to `atTop` preserves weak convergence. -/
theorem TendstoWeak.comp_tendsto_atTop {u : ℕ → LeviCivita R} {a : LeviCivita R}
    (hu : TendstoWeak u a) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoWeak (u ∘ φ) a := by
  rw [tendstoWeak_iff_eventually]
  exact fun r₀ ε hε ↦ hφ.eventually (tendstoWeak_iff_eventually.mp hu r₀ ε hε)

/-- If the partial sums `∑ k ∈ Finset.range (n + 1), u k` converge weakly, then the terms `u n`
converge weakly to `0`. -/
theorem tendstoWeak_zero_of_series {u : ℕ → LeviCivita R} {s : LeviCivita R}
    (h : TendstoWeak (fun n ↦ ∑ k ∈ Finset.range (n + 1), u k) s) :
    TendstoWeak u 0 := by
  have hshift : TendstoWeak (fun n ↦ ∑ k ∈ Finset.range (n + 2), u k) s :=
    h.comp_tendsto_atTop (tendsto_add_atTop_nat 1)
  have hdiff_eq : (fun n ↦ (∑ k ∈ Finset.range (n + 2), u k) -
      ∑ k ∈ Finset.range (n + 1), u k) = fun n ↦ u (n + 1) := by
    ext n
    rw [Finset.sum_range_succ _ (n + 1), add_sub_cancel_left]
  have hdiff : TendstoWeak (fun n ↦ u (n + 1)) 0 := by
    simpa only [hdiff_eq, sub_self] using hshift.sub h
  have hsub1 : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + 1, fun n hn ↦ by omega⟩
  have hcomp : TendstoWeak (fun n ↦ u (n - 1 + 1)) 0 := hdiff.comp_tendsto_atTop hsub1
  exact (TendstoWeak.congr_eventually (eventually_atTop.mpr ⟨1, fun n hn ↦ by
    congr 1; omega⟩)).mp hcomp

/-- A sequence `u : ℕ → LeviCivita R` is **weakly Cauchy** if for every `r > 0` there exists `N₀`
such that `semiNorm (1 / r) (u n - u m) < r` for all `n, m ≥ N₀`. -/
@[expose] def IsWeakCauchy (u : ℕ → LeviCivita R) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≥ N₀, semiNorm (1 / r) (u n - u m) < r

/-- Definitional unfolding of `LeviCivita.IsWeakCauchy`. -/
theorem isWeakCauchy_def (u : ℕ → LeviCivita R) :
    IsWeakCauchy u =
      ∀ r : ℝ, 0 < r → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≥ N₀, semiNorm (1 / r) (u n - u m) < r := rfl

/-- Two-parameter positive cutoff/tolerance characterization of weak Cauchy sequences. -/
theorem isWeakCauchy_iff_forall_pos {u : ℕ → LeviCivita R} :
    IsWeakCauchy u ↔ ∀ r₀ : ℝ, 0 < r₀ → ∀ r₁ : ℝ, 0 < r₁ →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≥ N₀, semiNorm r₀ (u n - u m) < r₁ := by
  refine ⟨fun h r₀ hr₀ r₁ hr₁ ↦ ?_, fun h r hr ↦ h (1 / r) (one_div_pos.mpr hr) r hr⟩
  rcases lt_or_ge (r₀ * r₁) 1 with hlt | hge
  · obtain ⟨N₀, hN₀⟩ := h r₁ hr₁
    have hr₀_le : r₀ ≤ 1 / r₁ := ((lt_div_iff₀ hr₁).mpr hlt).le
    exact ⟨N₀, fun n hn m hm ↦ (semiNorm_mono hr₀_le _).trans_lt (hN₀ n hn m hm)⟩
  · obtain ⟨N₀, hN₀⟩ := h (1 / r₀) (one_div_pos.mpr hr₀)
    have hr₁_ge : 1 / r₀ ≤ r₁ := (div_le_iff₀' hr₀).mpr hge
    refine ⟨N₀, fun n hn m hm ↦ ?_⟩
    simpa only [one_div_one_div] using (hN₀ n hn m hm).trans_le hr₁_ge

/-- All-real-cutoff characterization of weak Cauchy sequences. -/
theorem isWeakCauchy_iff_forall_real {u : ℕ → LeviCivita R} :
    IsWeakCauchy u ↔ ∀ r₀ : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≥ N₀, semiNorm r₀ (u n - u m) < ε := by
  rw [isWeakCauchy_iff_forall_pos]
  refine ⟨fun h r₀ ε hε ↦ ?_, fun h r₀ _ r₁ hr₁ ↦ h r₀ r₁ hr₁⟩
  obtain ⟨N₀, hN₀⟩ := h (max r₀ 1) (lt_of_lt_of_le zero_lt_one (le_max_right r₀ 1)) ε hε
  exact ⟨N₀, fun n hn m hm ↦ (semiNorm_mono (le_max_left r₀ 1) _).trans_lt (hN₀ n hn m hm)⟩

/-- Every weakly convergent sequence is weakly Cauchy. -/
theorem TendstoWeak.isWeakCauchy {u : ℕ → LeviCivita R} {a : LeviCivita R}
    (hu : TendstoWeak u a) : IsWeakCauchy u := by
  rw [isWeakCauchy_iff_forall_real]
  intro r₀ ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendstoWeak_iff_eventually.mp hu r₀ (ε / 2)
    (half_pos hε))
  refine ⟨N₀, fun n hn m hm ↦ ?_⟩
  have hsub : u n - u m = (u n - a) - (u m - a) := by abel
  calc semiNorm r₀ (u n - u m)
      = semiNorm r₀ ((u n - a) - (u m - a)) := by rw [hsub]
    _ ≤ semiNorm r₀ (u n - a) + semiNorm r₀ (u m - a) := semiNorm_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hN₀ n hn) (hN₀ m hm)
    _ = ε := add_halves ε

/-- Every weakly Cauchy sequence is componentwise Cauchy at each rational exponent `q : ℚ`. -/
theorem IsWeakCauchy.cauchySeq_coeff {u : ℕ → LeviCivita R} (hu : IsWeakCauchy u) (q : ℚ) :
    CauchySeq (fun n ↦ (u n).coeff q) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := isWeakCauchy_iff_forall_real.mp hu (q : ℝ) ε hε
  refine ⟨N₀, fun n hn m hm ↦ ?_⟩
  rw [dist_eq_norm, ← coeff_sub]
  exact (norm_coeff_le_semiNorm_self q (u n - u m)).trans_lt (hN₀ n hn m hm)

end WeakConvergenceRing

section WeakConvergenceField
variable {K : Type*} [NormedField K]

/-- Scalar multiplication by `c : K` preserves weak convergence on `LeviCivita K`. -/
theorem TendstoWeak.smul (c : K) {u : ℕ → LeviCivita K} {a : LeviCivita K}
    (hu : TendstoWeak u a) : TendstoWeak (fun n ↦ c • u n) (c • a) := by
  have heq : (fun n ↦ c • u n) = fun n ↦ C c * u n := by ext n q; simp [smul_eq_mul]
  have ha : c • a = C c * a := by ext q; simp [smul_eq_mul]
  rw [heq, ha]
  exact hu.C_mul c

end WeakConvergenceField

/-! ### 3. Regular sequences `IsRegularSeq` and Shamseddine--Berz criterion -/

section RegularSeq
variable {R : Type*}

section Zero
variable [Zero R]

/-- A sequence `u : ℕ → LeviCivita R` is **regular** if the union `⋃ n, (u n).support` of all term
supports is left-finite in `ℚ`. -/
@[expose] def IsRegularSeq (u : ℕ → LeviCivita R) : Prop :=
  PaperLib.Set.IsLeftFinite (⋃ n : ℕ, (u n).support)

/-- Definitional unfolding of `PaperLib.LeviCivita.IsRegularSeq`. -/
theorem isRegularSeq_def (u : ℕ → LeviCivita R) :
    IsRegularSeq u = PaperLib.Set.IsLeftFinite (⋃ n : ℕ, (u n).support) := rfl

@[grind =] theorem isRegularSeq_iff {u : ℕ → LeviCivita R} :
    IsRegularSeq u ↔ PaperLib.Set.IsLeftFinite (⋃ n : ℕ, (u n).support) := Iff.rfl

/-- Every constant sequence is regular. -/
@[simp] theorem isRegularSeq_const (a : LeviCivita R) : IsRegularSeq (fun _ ↦ a) :=
  a.isLeftFinite_support.subset (iUnion_subset fun _ ↦ Subset.rfl)

/-- Modifying finitely many terms preserves regularity. -/
theorem IsRegularSeq.congr_eventually {u v : ℕ → LeviCivita R} (h : ∀ᶠ n in atTop, u n = v n) :
    IsRegularSeq u ↔ IsRegularSeq v := by
  have aux : ∀ {x y : ℕ → LeviCivita R}, (∀ᶠ n in atTop, x n = y n) →
      IsRegularSeq x → IsRegularSeq y := by
    intro x y hxy hx
    obtain ⟨N, hN⟩ := eventually_atTop.mp hxy
    refine ((PaperLib.Set.isLeftFinite_iUnion_finset (Finset.range N)
      fun k _ ↦ (y k).isLeftFinite_support).union hx).subset ?_
    refine iUnion_subset fun n q hq ↦ ?_
    rcases lt_or_ge n N with hlt | hge
    · exact Or.inl (mem_biUnion (Finset.mem_range.mpr hlt) hq)
    · exact Or.inr (mem_iUnion.mpr ⟨n, hN n hge ▸ hq⟩)
  exact ⟨aux h, aux (h.mono fun _ hn ↦ hn.symm)⟩

/-- Precomposing with any map `φ : ℕ → ℕ` (covering all subsequences and rearrangements) preserves
regularity. -/
theorem IsRegularSeq.comp {u : ℕ → LeviCivita R} (hu : IsRegularSeq u) (φ : ℕ → ℕ) :
    IsRegularSeq (u ∘ φ) :=
  hu.subset (iUnion_subset fun k ↦ subset_iUnion (fun n ↦ (u n).support) (φ k))

/-- Permuting indices by `σ : Equiv.Perm ℕ` preserves regularity. -/
theorem IsRegularSeq.perm {u : ℕ → LeviCivita R} (hu : IsRegularSeq u) (σ : Equiv.Perm ℕ) :
    IsRegularSeq (u ∘ σ) :=
  hu.comp σ

/-- Coefficientwise scalar multiplication preserves regularity. -/
theorem IsRegularSeq.smul {S : Type*} [SMulZeroClass S R] (c : S) {u : ℕ → LeviCivita R}
    (hu : IsRegularSeq u) : IsRegularSeq (fun n ↦ c • u n) :=
  hu.subset <| iUnion_mono fun n q hq h0 ↦ hq (by change c • (u n).coeff q ≠ 0 at hq; simp [h0])

end Zero

section AdditiveRegular

/-- Termwise addition of regular sequences is regular. -/
theorem IsRegularSeq.add [AddZeroClass R] {u v : ℕ → LeviCivita R}
    (hu : IsRegularSeq u) (hv : IsRegularSeq v) :
    IsRegularSeq (fun n ↦ u n + v n) :=
  (hu.union hv).subset <| iUnion_subset fun n ↦
    (support_add_subset (u n) (v n)).trans
      (union_subset_union (subset_iUnion (fun k ↦ (u k).support) n)
        (subset_iUnion (fun k ↦ (v k).support) n))

/-- Termwise negation preserves regularity. -/
theorem IsRegularSeq.neg [AddGroup R] {u : ℕ → LeviCivita R} (hu : IsRegularSeq u) :
    IsRegularSeq (fun n ↦ -u n) := by
  simpa only [IsRegularSeq, support_neg] using hu

/-- Termwise subtraction of regular sequences is regular. -/
theorem IsRegularSeq.sub [AddGroup R] {u v : ℕ → LeviCivita R}
    (hu : IsRegularSeq u) (hv : IsRegularSeq v) :
    IsRegularSeq (fun n ↦ u n - v n) :=
  (hu.union hv).subset <| iUnion_subset fun n q hq ↦ by
    by_contra hnot
    have hu0 : (u n).coeff q = 0 := by
      by_contra hne
      exact hnot (Or.inl (mem_iUnion.mpr ⟨n, hne⟩))
    have hv0 : (v n).coeff q = 0 := by
      by_contra hne
      exact hnot (Or.inr (mem_iUnion.mpr ⟨n, hne⟩))
    exact hq (by rw [coeff_sub, hu0, hv0, sub_zero])

/-- Finite sums of regular sequences are regular. -/
theorem IsRegularSeq.finset_sum [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    {u : ι → ℕ → LeviCivita R} (h : ∀ i ∈ s, IsRegularSeq (u i)) :
    IsRegularSeq (fun n ↦ ∑ i ∈ s, u i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end AdditiveRegular

section MultiplicativeRegular

/-- Termwise Cauchy multiplication of regular sequences is regular. -/
theorem IsRegularSeq.mul [NonUnitalNonAssocSemiring R] {u v : ℕ → LeviCivita R}
    (hu : IsRegularSeq u) (hv : IsRegularSeq v) :
    IsRegularSeq (fun n ↦ u n * v n) :=
  (PaperLib.Set.IsLeftFinite.add hu hv).subset <| iUnion_subset fun n ↦
    (support_mul_subset (u n) (v n)).trans
      (Set.add_subset_add (subset_iUnion (fun k ↦ (u k).support) n)
        (subset_iUnion (fun k ↦ (v k).support) n))

/-- Left multiplication by `C c` preserves regularity. -/
theorem IsRegularSeq.C_mul [Semiring R] (c : R) {u : ℕ → LeviCivita R} (hu : IsRegularSeq u) :
    IsRegularSeq (fun n ↦ C c * u n) :=
  (isRegularSeq_const (C c)).mul hu

/-- Right multiplication by `C c` preserves regularity. -/
theorem IsRegularSeq.mul_C [Semiring R] {u : ℕ → LeviCivita R} (hu : IsRegularSeq u) (c : R) :
    IsRegularSeq (fun n ↦ u n * C c) :=
  hu.mul (isRegularSeq_const (C c))

/-- Left multiplication by a monomial `dPow q₀` preserves regularity. -/
theorem IsRegularSeq.dPow_mul [Semiring R] (q₀ : ℚ) {u : ℕ → LeviCivita R}
    (hu : IsRegularSeq u) : IsRegularSeq (fun n ↦ dPow q₀ * u n) :=
  (isRegularSeq_const (dPow q₀)).mul hu

/-- Right multiplication by a monomial `dPow q₀` preserves regularity. -/
theorem IsRegularSeq.mul_dPow [Semiring R] {u : ℕ → LeviCivita R} (hu : IsRegularSeq u)
    (q₀ : ℚ) : IsRegularSeq (fun n ↦ u n * dPow q₀) :=
  hu.mul (isRegularSeq_const (dPow q₀))

/-- Coefficientwise `star` preserves regularity. -/
theorem IsRegularSeq.star [Semiring R] [StarRing R] {u : ℕ → LeviCivita R}
    (hu : IsRegularSeq u) : IsRegularSeq (fun n ↦ star (u n)) := by
  simpa only [IsRegularSeq, support_star] using hu

end MultiplicativeRegular
end RegularSeq

section ShamseddineBerzCriterion
variable {R : Type*} [NormedRing R]

/-- Weak convergence implies pointwise convergence of coefficients at every rational exponent
`q : ℚ`. -/
theorem TendstoWeak.tendsto_coeff {u : ℕ → LeviCivita R} {a : LeviCivita R}
    (hu : TendstoWeak u a) (q : ℚ) :
    Tendsto (fun n ↦ (u n).coeff q) atTop (𝓝 (a.coeff q)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendstoWeak_iff_eventually.mp hu (q : ℝ) ε hε] with n hn
  rw [dist_eq_norm, ← coeff_sub]
  exact (norm_coeff_le_semiNorm_self q (u n - a)).trans_lt hn

/-- Weak convergence implies uniform convergence of coefficient functions on every bounded-above
subset `s ⊆ ℚ`. -/
theorem TendstoWeak.tendstoUniformlyOn_bddAbove {u : ℕ → LeviCivita R} {a : LeviCivita R}
    (hu : TendstoWeak u a) {s : Set ℚ} (hs : BddAbove s) :
    TendstoUniformlyOn (fun n q ↦ (u n).coeff q) a.coeff atTop s := by
  obtain ⟨r, hr⟩ := hs
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [tendstoWeak_iff_eventually.mp hu (r : ℝ) ε hε] with n hn q hqs
  rw [dist_comm, dist_eq_norm, ← coeff_sub]
  exact (norm_coeff_le_semiNorm (Rat.cast_le.mpr (hr hqs))).trans_lt hn

/-- The valuation subring predicate `IsAtMostFinite` is closed under weak limits. -/
theorem TendstoWeak.isAtMostFinite {u : ℕ → LeviCivita R} {a : LeviCivita R}
    (hu : TendstoWeak u a) (hu_fin : ∀ᶠ k in atTop, IsAtMostFinite (u k)) :
    IsAtMostFinite a := by
  rw [isAtMostFinite_iff_forall_neg]
  intro q hq
  have h0 : Tendsto (fun k ↦ (u k).coeff q) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [hu_fin] with k hk
      exact (isAtMostFinite_iff_forall_neg.mp hk q hq).symm)
  exact tendsto_nhds_unique (hu.tendsto_coeff q) h0

/-- **Weak Cauchy incompleteness of `LeviCivita K`**: over any nontrivially normed field `K`
(including `ℝ` and `ℂ`), there exists a weakly Cauchy sequence in `LeviCivita K` with no weak
limit in `LeviCivita K`, witnessed by `u n = ∑_{k < n} c^k d^(1 - 1/(k+1))` for `0 < ‖c‖ < 1`. -/
theorem exists_isWeakCauchy_and_not_tendstoWeak (K : Type*) [NontriviallyNormedField K] :
    ∃ u : ℕ → LeviCivita K, IsWeakCauchy u ∧ ¬∃ a : LeviCivita K, TendstoWeak u a := by
  obtain ⟨c, hc_pos, hc_lt⟩ := NormedField.exists_norm_lt_one K
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  let qExp : ℕ → ℚ := fun k ↦ 1 - 1 / (k + 1 : ℚ)
  have hstrict : StrictMono qExp := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [qExp]
    have h1 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    have h2 : (k : ℚ) + 1 < ((k + 1 : ℕ) : ℚ) + 1 := by push_cast; linarith
    linarith [one_div_lt_one_div_of_lt h1 h2]
  let u : ℕ → LeviCivita K := fun n ↦ ∑ k ∈ Finset.range n, single (qExp k) (c ^ k)
  refine ⟨u, ?_, ?_⟩
  · intro r hr
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) hc_lt).eventually (gt_mem_nhds hr))
    refine ⟨N₀, fun n hn m hm ↦ semiNorm_lt_iff.mpr fun q _ ↦ ?_⟩
    rw [coeff_sub, coeff_sum, coeff_sum]
    classical
    by_cases hq : ∃ k : ℕ, q = qExp k
    · obtain ⟨k, rfl⟩ := hq
      have hsum : ∀ M : ℕ, (∑ j ∈ Finset.range M, (single (qExp j) (c ^ j)).coeff (qExp k)) =
          if k < M then c ^ k else 0 := by
        intro M
        split_ifs with hkM
        · rw [Finset.sum_eq_single k]
          · exact coeff_single_same _ _
          · intro j _ hjk; exact coeff_single_of_ne (hstrict.injective.ne hjk.symm) _
          · intro hk; exact absurd (Finset.mem_range.mpr hkM) hk
        · refine Finset.sum_eq_zero fun j hj ↦ coeff_single_of_ne ?_ _
          exact hstrict.injective.ne (by have := Finset.mem_range.mp hj; omega)
      rw [hsum n, hsum m]
      by_cases hkn : k < n <;> by_cases hkm : k < m <;> simp only [hkn, hkm, ↓reduceIte]
      · simp [hr]
      · rw [sub_zero, norm_pow]
        exact hN₀ k (by omega)
      · rw [zero_sub, norm_neg, norm_pow]
        exact hN₀ k (by omega)
      · simp [hr]
    · push Not at hq
      have h0 : ∀ M : ℕ, (∑ j ∈ Finset.range M, (single (qExp j) (c ^ j)).coeff q) = 0 :=
        fun M ↦ Finset.sum_eq_zero fun j _ ↦ coeff_single_of_ne (hq j) _
      rw [h0 n, h0 m, sub_self, norm_zero]
      exact hr
  · rintro ⟨a, ha⟩
    have hmem : ∀ k : ℕ, qExp k ∈ a.support ∧ qExp k < 1 := by
      intro k
      have hev : ∀ᶠ n in atTop, (u n).coeff (qExp k) = c ^ k := by
        refine eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩
        rw [coeff_sum, Finset.sum_eq_single k]
        · exact coeff_single_same _ _
        · intro j _ hjk; exact coeff_single_of_ne (hstrict.injective.ne hjk.symm) _
        · intro hk; exact absurd (Finset.mem_range.mpr (by omega)) hk
      have ha_eq : a.coeff (qExp k) = c ^ k :=
        tendsto_nhds_unique (ha.tendsto_coeff (qExp k))
          (tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ hn.symm))
      refine ⟨?_, ?_⟩
      · rw [mem_support, ha_eq]; exact pow_ne_zero k hc_ne
      · dsimp only [qExp]
        have hpos : (0 : ℚ) < 1 / (k + 1 : ℚ) := by positivity
        linarith
    exact (Set.infinite_of_injective_forall_mem hstrict.injective hmem) (a.finite_support_lt 1)

/-- **Shamseddine--Berz weak convergence criterion (sufficiency)**: if `u` is a regular sequence
and `(u n).coeff q → a.coeff q` at every `q : ℚ`, then `u` converges weakly to `a`. -/
theorem tendstoWeak_of_isRegularSeq_of_tendsto_coeff {u : ℕ → LeviCivita R} {a : LeviCivita R}
    (hreg : IsRegularSeq u)
    (hcoeff : ∀ q : ℚ, Tendsto (fun n ↦ (u n).coeff q) atTop (𝓝 (a.coeff q))) :
    TendstoWeak u a := by
  rw [tendstoWeak_iff_eventually]
  intro r₀ ε hε
  let S : Set ℚ := (⋃ n : ℕ, (u n).support) ∪ a.support
  have hS : PaperLib.Set.IsLeftFinite S := hreg.union a.isLeftFinite_support
  have hF : {q ∈ S | (q : ℝ) ≤ r₀}.Finite :=
    (PaperLib.Set.isLeftFinite_rat_iff_forall_real_lt.mp hS (r₀ + 1)).subset fun _ hq ↦
      ⟨hq.1, by linarith [hq.2]⟩
  have hall : ∀ᶠ n in atTop, ∀ q ∈ {q ∈ S | (q : ℝ) ≤ r₀}, ‖(u n - a).coeff q‖ < ε := by
    refine (eventually_all_finite hF).mpr fun q _ ↦ ?_
    have hq := Metric.tendsto_nhds.mp (hcoeff q) ε hε
    filter_upwards [hq] with n hn
    rwa [dist_eq_norm, ← coeff_sub] at hn
  filter_upwards [hall] with n hn
  refine semiNorm_lt_iff.mpr fun q hqr ↦ ?_
  by_cases hqS : q ∈ S
  · exact hn q ⟨hqS, hqr⟩
  · have hu0 : (u n).coeff q = 0 := by
      by_contra hne
      exact hqS (Or.inl (mem_iUnion.mpr ⟨n, hne⟩))
    have ha0 : a.coeff q = 0 := by
      by_contra hne
      exact hqS (Or.inr hne)
    simpa [coeff_sub, hu0, ha0] using hε

/-- **Shamseddine--Berz weak convergence equivalence**: for a regular sequence `u`, weak
convergence to `a` is equivalent to componentwise convergence of all rational coefficients. -/
theorem tendstoWeak_iff_tendsto_coeff_of_isRegularSeq {u : ℕ → LeviCivita R} {a : LeviCivita R}
    (hreg : IsRegularSeq u) :
    TendstoWeak u a ↔ ∀ q : ℚ, Tendsto (fun n ↦ (u n).coeff q) atTop (𝓝 (a.coeff q)) :=
  ⟨fun h ↦ h.tendsto_coeff, tendstoWeak_of_isRegularSeq_of_tendsto_coeff hreg⟩

/-- If `u` is regular and `(u n).coeff q → f q` for every `q : ℚ`, then `Function.support f` is
left-finite. -/
theorem IsRegularSeq.isLeftFinite_support_of_tendsto_coeff {u : ℕ → LeviCivita R} {f : ℚ → R}
    (hreg : IsRegularSeq u)
    (hf : ∀ q : ℚ, Tendsto (fun n ↦ (u n).coeff q) atTop (𝓝 (f q))) :
    PaperLib.Set.IsLeftFinite (Function.support f) := by
  refine hreg.subset fun q hq ↦ ?_
  by_contra hnot
  have hzero : ∀ n : ℕ, (u n).coeff q = 0 := fun n ↦ by
    by_contra hne
    exact hnot (mem_iUnion.mpr ⟨n, hne⟩)
  have hf0 : f q = 0 := tendsto_nhds_unique (hf q) (by simpa only [hzero] using tendsto_const_nhds)
  exact hq hf0

/-- **Limit construction for regular sequences**: if `u` is regular and `(u n).coeff q → f q` at
every `q : ℚ`, then `f` defines a Levi-Civita series `a` to which `u` converges weakly. -/
theorem exists_tendstoWeak_of_isRegularSeq_of_tendsto_coeff {u : ℕ → LeviCivita R} {f : ℚ → R}
    (hreg : IsRegularSeq u)
    (hf : ∀ q : ℚ, Tendsto (fun n ↦ (u n).coeff q) atTop (𝓝 (f q))) :
    ∃ a : LeviCivita R, a.coeff = f ∧ TendstoWeak u a :=
  ⟨⟨f, hreg.isLeftFinite_support_of_tendsto_coeff hf⟩, rfl,
    tendstoWeak_of_isRegularSeq_of_tendsto_coeff hreg hf⟩

/-- Over a complete normed ring `R` (such as `ℝ` or `ℂ`), a regular sequence in `LeviCivita R`
converges weakly if and only if it is weakly Cauchy. -/
theorem IsRegularSeq.exists_tendstoWeak_iff_isWeakCauchy [CompleteSpace R] {u : ℕ → LeviCivita R}
    (hreg : IsRegularSeq u) :
    (∃ a : LeviCivita R, TendstoWeak u a) ↔ IsWeakCauchy u := by
  refine ⟨fun ⟨a, ha⟩ ↦ ha.isWeakCauchy, fun hcauchy ↦ ?_⟩
  have hex : ∀ q : ℚ, ∃ x : R, Tendsto (fun n ↦ (u n).coeff q) atTop (𝓝 x) :=
    fun q ↦ cauchySeq_tendsto_of_complete (hcauchy.cauchySeq_coeff q)
  choose f hf using hex
  obtain ⟨a, _, ha⟩ := exists_tendstoWeak_of_isRegularSeq_of_tendsto_coeff hreg hf
  exact ⟨a, ha⟩

/-- **Weak continuity of Cauchy multiplication on regular sequences**: if `u` and `v` are regular
sequences converging weakly to `a` and `b`, then `u * v` converges weakly to `a * b`. -/
theorem TendstoWeak.mul_of_isRegularSeq {u v : ℕ → LeviCivita R} {a b : LeviCivita R}
    (hu_reg : IsRegularSeq u) (hv_reg : IsRegularSeq v)
    (hu : TendstoWeak u a) (hv : TendstoWeak v b) :
    TendstoWeak (fun n ↦ u n * v n) (a * b) := by
  refine tendstoWeak_of_isRegularSeq_of_tendsto_coeff (hu_reg.mul hv_reg) fun q ↦ ?_
  let Q : Set ℚ := (⋃ n : ℕ, (u n).support) ∪ a.support
  let Q' : Set ℚ := (⋃ n : ℕ, (v n).support) ∪ b.support
  have hQ : Q.IsPWO := (hu_reg.union a.isLeftFinite_support).isPWO
  have hQ' : Q'.IsPWO := (hv_reg.union b.isLeftFinite_support).isPWO
  let s : Finset (ℚ × ℚ) := Finset.antidiagonal hQ hQ' q
  have hsum : ∀ p ∈ s, p.1 + p.2 = q := fun _ hp ↦ (Finset.mem_antidiagonal.mp hp).2.2
  have hun : ∀ n : ℕ, (u n * v n).coeff q = ∑ p ∈ s, (u n).coeff p.1 * (v n).coeff p.2 :=
    fun n ↦ coeff_mul_eq_sum hsum fun x y hxy hx hy ↦ Finset.mem_antidiagonal.mpr
      ⟨Or.inl (mem_iUnion.mpr ⟨n, hx⟩), Or.inl (mem_iUnion.mpr ⟨n, hy⟩), hxy⟩
  have hab : (a * b).coeff q = ∑ p ∈ s, a.coeff p.1 * b.coeff p.2 :=
    coeff_mul_eq_sum hsum fun x y hxy hx hy ↦
      Finset.mem_antidiagonal.mpr ⟨Or.inr hx, Or.inr hy, hxy⟩
  simp_rw [hun, hab]
  exact tendsto_finsetSum s fun p _ ↦ (hu.tendsto_coeff p.1).mul (hv.tendsto_coeff p.2)

end ShamseddineBerzCriterion

/-! ### 4. Power regularity, geometric nullity, and weak continuity of inversion -/

section PowerRegularity

private theorem nsmul_orderTop_le_orderTop_pow {R : Type*} [Semiring R] (a : LeviCivita R)
    (n : ℕ) : n • a.orderTop ≤ (a ^ n).orderTop := by
  induction n with
  | zero =>
    rw [zero_nsmul, pow_zero, ← isAtMostFinite_iff]
    exact isAtMostFinite_C 1
  | succ n ih =>
    rw [succ_nsmul, pow_succ]
    exact (add_le_add_left ih a.orderTop).trans (orderTop_add_le_mul (a ^ n) a)

/-- If `a` is infinitely small (`0 < a.orderTop`), then its power sequence `(a ^ k)_{k : ℕ}` is
regular. -/
theorem isRegularSeq_pow_of_isInfinitelySmall {R : Type*} [Semiring R] {a : LeviCivita R}
    (ha : IsInfinitelySmall a) : IsRegularSeq (fun k : ℕ ↦ a ^ k) := by
  rw [isRegularSeq_iff, PaperLib.Set.isLeftFinite_iff_finite_le]
  intro r
  rcases eq_or_ne a 0 with rfl | ha0
  · refine ((0 ^ 0 : LeviCivita R).finite_support_le r).subset ?_
    rintro q ⟨hq, hqr⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hq
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨hk, hqr⟩
    · rw [zero_pow hk0, support_zero] at hk
      exact hk.elim
  · have hord_pos : 0 < a.ord := by
      have h0 : (0 : WithTop ℚ) < (a.ord : WithTop ℚ) :=
        (isInfinitelySmall_iff.mp ha).trans_eq (orderTop_of_ne_zero ha0)
      exact WithTop.coe_lt_coe.mp h0
    obtain ⟨J, hJ⟩ := exists_nat_gt (r / a.ord)
    have hrJ : r < J • a.ord := by
      rw [nsmul_eq_mul]
      exact (div_lt_iff₀ hord_pos).mp hJ
    refine (Finset.finite_toSet (Finset.range J) |>.biUnion
      fun k _ ↦ (a ^ k).finite_support_le r).subset ?_
    rintro q ⟨hq, hqr⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hq
    have hkJ : k < J := by
      by_contra hge
      have hge' : J ≤ k := Nat.le_of_not_lt hge
      have hlt : (q : WithTop ℚ) < (a ^ k).orderTop := by
        refine (WithTop.coe_lt_coe.mpr (hqr.trans_lt (hrJ.trans_le
          (nsmul_le_nsmul_left hord_pos.le hge')))).trans_le ?_
        rw [WithTop.coe_nsmul, ← orderTop_of_ne_zero ha0]
        exact nsmul_orderTop_le_orderTop_pow a k
      exact hk (coeff_eq_zero_of_lt_orderTop hlt)
    exact mem_biUnion (Finset.mem_range.mpr hkJ) ⟨hk, hqr⟩

/-- Over any commutative ring `R`, if `a` is at most finite (`0 ≤ a.orderTop`), then its power
sequence `(a ^ k)_{k : ℕ}` is regular. -/
theorem IsAtMostFinite.isRegularSeq_pow {R : Type*} [CommRing R] {a : LeviCivita R}
    (ha : IsAtMostFinite a) : IsRegularSeq (fun k : ℕ ↦ a ^ k) := by
  let c : R := a.coeff 0
  let y : LeviCivita R := a - C c
  have hay : a = y + C c := (sub_add_cancel a (C c)).symm
  have hy_small : IsInfinitelySmall y := by
    rw [isInfinitelySmall_iff_forall_nonpos]
    intro q hq
    rw [coeff_sub]
    rcases hq.lt_or_eq with hlt | rfl
    · rw [isAtMostFinite_iff_forall_neg.mp ha q hlt, coeff_C_of_ne c hlt.ne, sub_zero]
    · rw [coeff_C_zero, sub_self]
  rw [isRegularSeq_iff, PaperLib.Set.isLeftFinite_iff_finite_le]
  intro r
  rcases eq_or_ne y 0 with hy0 | hy_ne
  · have haC : a = C c := by rw [hay, hy0, zero_add]
    refine (Set.finite_singleton (0 : ℚ)).subset ?_
    rintro q ⟨hq, -⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hq
    rw [haC, ← map_pow, C_apply] at hk
    exact support_single_subset 0 (c ^ k) hk
  · have hy_pos : 0 < y.ord := by
      have h0 : (0 : WithTop ℚ) < (y.ord : WithTop ℚ) :=
        (isInfinitelySmall_iff.mp hy_small).trans_eq (orderTop_of_ne_zero hy_ne)
      exact WithTop.coe_lt_coe.mp h0
    obtain ⟨J, hJ⟩ := exists_nat_gt (r / y.ord)
    have hrJ : r < J • y.ord := by
      rw [nsmul_eq_mul]
      exact (div_lt_iff₀ hy_pos).mp hJ
    refine (Finset.finite_toSet (Finset.range J) |>.biUnion
      fun j _ ↦ (y ^ j).finite_support_le r).subset ?_
    rintro q ⟨hq, hqr⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hq
    have hbinom : (a ^ k).coeff q =
        ∑ j ∈ Finset.range (k + 1), (y ^ j).coeff q * (c ^ (k - j) * (k.choose j : R)) := by
      rw [hay, add_pow, coeff_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcast : (k.choose j : LeviCivita R) = C (k.choose j : R) := rfl
      rw [← map_pow, mul_assoc, hcast, ← map_mul, coeff_mul_C]
    obtain ⟨j, _, hj_ne⟩ : ∃ j ∈ Finset.range (k + 1),
        (y ^ j).coeff q * (c ^ (k - j) * (k.choose j : R)) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hk (hbinom.trans (Finset.sum_eq_zero hall))
    have hyj_ne : (y ^ j).coeff q ≠ 0 := left_ne_zero_of_mul hj_ne
    have hjJ : j < J := by
      by_contra hge
      have hge' : J ≤ j := Nat.le_of_not_lt hge
      have hlt : (q : WithTop ℚ) < (y ^ j).orderTop := by
        refine (WithTop.coe_lt_coe.mpr (hqr.trans_lt (hrJ.trans_le
          (nsmul_le_nsmul_left hy_pos.le hge')))).trans_le ?_
        rw [WithTop.coe_nsmul, ← orderTop_of_ne_zero hy_ne]
        exact nsmul_orderTop_le_orderTop_pow y j
      exact hyj_ne (coeff_eq_zero_of_lt_orderTop hlt)
    exact mem_biUnion (Finset.mem_range.mpr hjJ) ⟨hyj_ne, hqr⟩

/-- **Power regularity characterization**: over an integral domain `R` (in particular over any
field `K`), the power sequence `(a ^ k)_{k : ℕ}` is regular if and only if `a` is at most finite
(`0 ≤ a.orderTop`). -/
@[simp, grind =] theorem isRegularSeq_pow_iff {R : Type*} [CommRing R] [IsDomain R]
    {a : LeviCivita R} : IsRegularSeq (fun k : ℕ ↦ a ^ k) ↔ IsAtMostFinite a := by
  refine ⟨fun hreg ↦ ?_, IsAtMostFinite.isRegularSeq_pow⟩
  by_contra hnot
  have hlt : a.orderTop < 0 := not_le.mp (isAtMostFinite_iff.not.mp hnot)
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at hlt
  have hord_neg : a.ord < 0 :=
    WithTop.coe_lt_coe.mp ((orderTop_of_ne_zero ha0).symm.trans_lt hlt)
  let f : ℕ → ℚ := fun m ↦ (m + 1) • a.ord
  have hinj : Injective f := by
    intro m₁ m₂ heq
    dsimp only [f] at heq
    rw [nsmul_eq_mul, nsmul_eq_mul] at heq
    have h1 := mul_right_cancel₀ hord_neg.ne heq
    exact Nat.succ_injective (Nat.cast_injective h1)
  have hmem : ∀ m : ℕ, f m ∈ {q ∈ ⋃ k : ℕ, (a ^ k).support | q < 0} := by
    intro m
    have hpow_ne : a ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) ha0
    have hmem_supp : (a ^ (m + 1)).ord ∈ (a ^ (m + 1)).support := ord_mem_support hpow_ne
    rw [ord_pow] at hmem_supp
    refine ⟨mem_iUnion.mpr ⟨m + 1, hmem_supp⟩, ?_⟩
    dsimp only [f]
    rw [nsmul_eq_mul]
    exact mul_neg_of_pos_of_neg (by positivity) hord_neg
  exact (Set.infinite_of_injective_forall_mem hinj hmem) (hreg 0)

/-- If `a` is infinitely small (`0 < a.orderTop`), then `a ^ k` converges weakly to `0` as
`k → ∞`. -/
theorem tendstoWeak_pow_zero_of_isInfinitelySmall {R : Type*} [NormedRing R] {a : LeviCivita R}
    (ha : IsInfinitelySmall a) : TendstoWeak (fun k : ℕ ↦ a ^ k) 0 := by
  refine tendstoWeak_of_isRegularSeq_of_tendsto_coeff (isRegularSeq_pow_of_isInfinitelySmall ha)
    fun q ↦ ?_
  rw [coeff_zero]
  rcases eq_or_ne a 0 with rfl | ha0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [zero_pow (Nat.one_le_iff_ne_zero.mp hk), coeff_zero]
  · have hord_pos : 0 < a.ord :=
      WithTop.coe_lt_coe.mp ((isInfinitelySmall_iff.mp ha).trans_eq (orderTop_of_ne_zero ha0))
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (q / a.ord)
    have hqK₀ : q < K₀ • a.ord := by
      rw [nsmul_eq_mul]
      exact (div_lt_iff₀ hord_pos).mp hK₀
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K₀] with k hk
    symm
    refine coeff_eq_zero_of_lt_orderTop ?_
    refine (WithTop.coe_lt_coe.mpr (hqK₀.trans_le (nsmul_le_nsmul_left hord_pos.le hk))).trans_le ?_
    rw [WithTop.coe_nsmul, ← orderTop_of_ne_zero ha0]
    exact nsmul_orderTop_le_orderTop_pow a k

/-- Over any normed commutative ring `R`, if `a` is at most finite (`0 ≤ a.orderTop`) and
`‖a.coeff 0‖ < 1`, then `a ^ k` converges weakly to `0` as `k → ∞`. -/
theorem tendstoWeak_pow_zero_of_norm_coeff_zero_lt_one {R : Type*} [NormedCommRing R]
    {a : LeviCivita R} (ha : IsAtMostFinite a) (hc : ‖a.coeff 0‖ < 1) :
    TendstoWeak (fun k : ℕ ↦ a ^ k) 0 := by
  refine tendstoWeak_of_isRegularSeq_of_tendsto_coeff ha.isRegularSeq_pow fun q ↦ ?_
  rw [coeff_zero]
  let c : R := a.coeff 0
  let y : LeviCivita R := a - C c
  have hay : a = y + C c := (sub_add_cancel a (C c)).symm
  have hy_small : IsInfinitelySmall y := by
    rw [isInfinitelySmall_iff_forall_nonpos]
    intro p hp
    rw [coeff_sub]
    rcases hp.lt_or_eq with hlt | rfl
    · rw [isAtMostFinite_iff_forall_neg.mp ha p hlt, coeff_C_of_ne c hlt.ne, sub_zero]
    · rw [coeff_C_zero, sub_self]
  rcases eq_or_ne y 0 with hy0 | hy_ne
  · have haC : a = C c := by rw [hay, hy0, zero_add]
    rcases eq_or_ne q 0 with rfl | hq0
    · simp_rw [haC, ← map_pow, coeff_C_zero]
      exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc
    · simp_rw [haC, ← map_pow, coeff_C_of_ne _ hq0]
      exact tendsto_const_nhds
  · have hy_pos : 0 < y.ord :=
      WithTop.coe_lt_coe.mp ((isInfinitelySmall_iff.mp hy_small).trans_eq
        (orderTop_of_ne_zero hy_ne))
    obtain ⟨J, hJ⟩ := exists_nat_gt (q / y.ord)
    have hqJ : q < J • y.ord := by
      rw [nsmul_eq_mul]
      exact (div_lt_iff₀ hy_pos).mp hJ
    have hev : ∀ᶠ k in atTop, (a ^ k).coeff q =
        ∑ j ∈ Finset.range J, (y ^ j).coeff q * (c ^ (k - j) * (k.choose j : R)) := by
      filter_upwards [eventually_ge_atTop J] with k hk
      rw [hay, add_pow, coeff_sum]
      have hcongr : ∀ j ∈ Finset.range (k + 1),
          (y ^ j * C c ^ (k - j) * (k.choose j : LeviCivita R)).coeff q =
            (y ^ j).coeff q * (c ^ (k - j) * (k.choose j : R)) := by
        intro j _
        have hcast : (k.choose j : LeviCivita R) = C (k.choose j : R) := rfl
        rw [← map_pow, mul_assoc, hcast, ← map_mul, coeff_mul_C]
      rw [Finset.sum_congr rfl hcongr]
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjJ ↦ ?_).symm
      have hge : J ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp hjJ)
      have hlt : (q : WithTop ℚ) < (y ^ j).orderTop := by
        refine (WithTop.coe_lt_coe.mpr (hqJ.trans_le (nsmul_le_nsmul_left hy_pos.le hge))).trans_le
          ?_
        rw [WithTop.coe_nsmul, ← orderTop_of_ne_zero hy_ne]
        exact nsmul_orderTop_le_orderTop_pow y j
      rw [coeff_eq_zero_of_lt_orderTop hlt, zero_mul]
    refine Tendsto.congr' (hev.mono fun _ hk ↦ hk.symm) ?_
    rw [← Finset.sum_const_zero (s := Finset.range J)]
    refine tendsto_finsetSum (Finset.range J) fun j _ ↦ ?_
    rw [← tendsto_add_atTop_iff_nat (j + 1)]
    refine squeeze_zero_norm (a := fun m : ℕ ↦ (‖(y ^ j).coeff q‖ * ‖(1 : R)‖) *
      (((m + 2 : ℕ) : ℝ) ^ j * ‖c‖ ^ (m + 1))) (fun m ↦ ?_) ?_
    · have hsub : m + (j + 1) - j = m + 1 := by omega
      rw [hsub]
      have hchoose : ((m + (j + 1)).choose j : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ j := by
        have hle : (m + (j + 1)).choose j ≤ (m + 2) ^ j := by
          have h1 := Nat.choose_le_sub_pow (m + (j + 1)) j
          have h2 : m + (j + 1) + 1 - j = m + 2 := by omega
          rwa [h2] at h1
        exact_mod_cast hle
      have hnat : ‖((m + (j + 1)).choose j : R)‖ ≤
          (((m + 2 : ℕ) : ℝ) ^ j) * ‖(1 : R)‖ :=
        (Nat.norm_cast_le _).trans (mul_le_mul_of_nonneg_right hchoose (norm_nonneg _))
      calc ‖(y ^ j).coeff q * (c ^ (m + 1) * ((m + (j + 1)).choose j : R))‖
          ≤ ‖(y ^ j).coeff q‖ * ‖c ^ (m + 1) * ((m + (j + 1)).choose j : R)‖ := norm_mul_le _ _
        _ ≤ ‖(y ^ j).coeff q‖ * (‖c ^ (m + 1)‖ * ‖((m + (j + 1)).choose j : R)‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ‖(y ^ j).coeff q‖ * (‖c‖ ^ (m + 1) * ((((m + 2 : ℕ) : ℝ) ^ j) * ‖(1 : R)‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (norm_pow_le' c (Nat.succ_pos m))
              hnat (norm_nonneg _) (pow_nonneg (norm_nonneg c) _)) (norm_nonneg _)
        _ = (‖(y ^ j).coeff q‖ * ‖(1 : R)‖) * (((m + 2 : ℕ) : ℝ) ^ j * ‖c‖ ^ (m + 1)) := by ring
    · rcases eq_or_ne c 0 with hc0 | hc_ne
      · simp [hc0]
      · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
        have hlim : Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ j * ‖c‖ ^ (m + 2)) atTop (𝓝 0) :=
          (tendsto_pow_const_mul_const_pow_of_lt_one j (norm_nonneg c) hc).comp
            (tendsto_add_atTop_nat 2)
        have heq : (fun m : ℕ ↦ (‖(y ^ j).coeff q‖ * ‖(1 : R)‖) *
              (((m + 2 : ℕ) : ℝ) ^ j * ‖c‖ ^ (m + 1))) =
            fun m : ℕ ↦ (‖(y ^ j).coeff q‖ * ‖(1 : R)‖ * ‖c‖⁻¹) *
              (((m + 2 : ℕ) : ℝ) ^ j * ‖c‖ ^ (m + 2)) := by
          ext m
          have hpow : ‖c‖ ^ (m + 2) = ‖c‖ * ‖c‖ ^ (m + 1) := by rw [pow_succ']
          rw [hpow]
          calc (‖(y ^ j).coeff q‖ * ‖(1 : R)‖) * (((m + 2 : ℕ) : ℝ) ^ j * ‖c‖ ^ (m + 1))
              = (‖(y ^ j).coeff q‖ * ‖(1 : R)‖) * (‖c‖⁻¹ * ‖c‖) *
                  (((m + 2 : ℕ) : ℝ) ^ j * ‖c‖ ^ (m + 1)) := by
                rw [inv_mul_cancel₀ hc_pos.ne', mul_one]
            _ = (‖(y ^ j).coeff q‖ * ‖(1 : R)‖ * ‖c‖⁻¹) *
                  (((m + 2 : ℕ) : ℝ) ^ j * (‖c‖ * ‖c‖ ^ (m + 1))) := by ring
        rw [heq]
        simpa only [mul_zero] using hlim.const_mul (‖(y ^ j).coeff q‖ * ‖(1 : R)‖ * ‖c‖⁻¹)

/-- Over a normed field `K`, `(a ^ k)_{k : ℕ}` is regular and converges weakly to `0` if and only
if `a` is at most finite (`0 ≤ a.orderTop`) and `‖a.coeff 0‖ < 1`. -/
theorem isRegularSeq_and_tendstoWeak_pow_zero_iff {K : Type*} [NormedField K]
    {a : LeviCivita K} :
    (IsRegularSeq (fun k : ℕ ↦ a ^ k) ∧ TendstoWeak (fun k ↦ a ^ k) 0) ↔
      IsAtMostFinite a ∧ ‖a.coeff 0‖ < 1 := by
  refine ⟨fun ⟨hreg, hwk⟩ ↦ ?_, fun ⟨ha, hc⟩ ↦
    ⟨ha.isRegularSeq_pow, tendstoWeak_pow_zero_of_norm_coeff_zero_lt_one ha hc⟩⟩
  have ha : IsAtMostFinite a := isRegularSeq_pow_iff.mp hreg
  refine ⟨ha, ?_⟩
  let x : atMostFiniteSubring K := ⟨a, mem_atMostFiniteSubring_iff.mpr ha⟩
  have hpow0 : ∀ k : ℕ, (a ^ k).coeff 0 = (a.coeff 0) ^ k := fun k ↦ by
    change constPart ((x ^ k : atMostFiniteSubring K) : LeviCivita K) =
      (constPart (x : LeviCivita K)) ^ k
    rw [← constPartRingHom_apply, map_pow, constPartRingHom_apply]
  have hlim : Tendsto (fun k : ℕ ↦ (a.coeff 0) ^ k) atTop (𝓝 0) := by
    simpa only [hpow0, coeff_zero] using hwk.tendsto_coeff 0
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hlim

end PowerRegularity

section InversionContinuity
variable {K : Type*} [NormedField K]

/-- **Regularity of termwise inverses**: if `u` is a regular sequence of at-most-finite series in
`LeviCivita K` converging weakly to `a` with `a.coeff 0 ≠ 0`, then `fun k ↦ (u k)⁻¹` is regular. -/
theorem IsRegularSeq.inv_of_tendstoWeak {u : ℕ → LeviCivita K} {a : LeviCivita K}
    (hu_reg : IsRegularSeq u) (hu : TendstoWeak u a) (ha0 : a.coeff 0 ≠ 0)
    (hu_fin : ∀ k, IsAtMostFinite (u k)) :
    IsRegularSeq (fun k ↦ (u k)⁻¹) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((hu.tendsto_coeff 0).eventually (isOpen_ne.mem_nhds ha0))
  rw [isRegularSeq_iff, PaperLib.Set.isLeftFinite_iff_finite_le]
  intro r
  rcases lt_or_ge r 0 with hr_neg | hr_nonneg
  · refine (Finset.finite_toSet (Finset.range K₀) |>.biUnion
      fun k _ ↦ ((u k)⁻¹).finite_support_le r).subset ?_
    rintro q ⟨hq, hqr⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hq
    rcases lt_or_ge k K₀ with hk_lt | hk_ge
    · exact mem_biUnion (Finset.mem_range.mpr hk_lt) ⟨hk, hqr⟩
    · have hinv0 : ((u k)⁻¹).orderTop = 0 :=
        orderTop_inv_eq_zero_of_nonneg (isAtMostFinite_iff.mp (hu_fin k)) (hK₀ k hk_ge)
      have hq_neg : (q : WithTop ℚ) < ((u k)⁻¹).orderTop := by
        rw [hinv0]; exact WithTop.coe_lt_coe.mpr (hqr.trans_lt hr_neg)
      exact (hk (coeff_eq_zero_of_lt_orderTop hq_neg)).elim
  · classical
    let F_set : Set ℚ := {q ∈ ⋃ k : ℕ, (u k).support | 0 ≤ q ∧ q ≤ r}
    have hF_fin : F_set.Finite := (hu_reg.finite_le r).subset fun _ hq ↦ ⟨hq.1, hq.2.2⟩
    let F : Finset ℚ := hF_fin.toFinset
    let M : AddSubmonoid ℚ := AddSubmonoid.closure (↑F : Set ℚ)
    let p : ℕ := ∏ x ∈ F, x.den
    have hp_pos : 0 < p := Finset.prod_pos fun x _ ↦ x.pos
    have hp_qpos : (0 : ℚ) < p := by exact_mod_cast hp_pos
    let L : AddSubmonoid ℚ :=
      { carrier := {q : ℚ | ∃ m : ℕ, q = (m : ℚ) / (p : ℚ)}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
          exact ⟨m₁ + m₂, by push_cast; ring⟩ }
    have hML : M ≤ L := AddSubmonoid.closure_le.mpr fun x hx ↦ by
      have hxF : x ∈ F := Finset.mem_coe.mp hx
      have hx_nonneg : 0 ≤ x := ((hF_fin.mem_toFinset).mp hxF).2.1
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun y : ℚ ↦ y.den) hxF
      have hnum_nonneg : 0 ≤ x.num := Rat.num_nonneg.mpr hx_nonneg
      refine ⟨x.num.natAbs * c, ?_⟩
      have hnum_eq : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
        simpa only [Int.cast_natCast] using
          congrArg (Int.cast : ℤ → ℚ) (Int.natAbs_of_nonneg hnum_nonneg)
      have hc_p : p = x.den * c := hc
      have hc_ne : (c : ℚ) ≠ 0 := by
        intro hc0
        have hc0' : c = 0 := Nat.cast_eq_zero.mp hc0
        rw [hc0', mul_zero] at hc_p
        omega
      symm
      rw [Nat.cast_mul, hnum_eq, hc_p, Nat.cast_mul, mul_div_mul_right _ _ hc_ne, Rat.num_div_den]
    have hM_fin : {q ∈ (M : Set ℚ) | q ≤ r}.Finite := by
      refine ((Finset.range (⌈r * (p : ℚ)⌉₊ + 1)).finite_toSet.image
        fun m : ℕ ↦ (m : ℚ) / (p : ℚ)).subset ?_
      rintro q ⟨hqM, hqr⟩
      obtain ⟨m, rfl⟩ := hML hqM
      have hmp : (m : ℚ) ≤ r * (p : ℚ) := (div_le_iff₀ hp_qpos).mp hqr
      have hm_le : m ≤ ⌈r * (p : ℚ)⌉₊ := Nat.cast_le.mp (hmp.trans (Nat.le_ceil _))
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le)), rfl⟩
    refine ((Finset.finite_toSet (Finset.range K₀) |>.biUnion
      fun k _ ↦ ((u k)⁻¹).finite_support_le r).union hM_fin).subset ?_
    rintro q ⟨hq, hqr⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hq
    rcases lt_or_ge k K₀ with hk_lt | hk_ge
    · exact Or.inl (mem_biUnion (Finset.mem_range.mpr hk_lt) ⟨hk, hqr⟩)
    · refine Or.inr ⟨?_, hqr⟩
      by_contra hqM
      let B : Set ℚ := {y ∈ ((u k)⁻¹).support | y ≤ r ∧ y ∉ M}
      have hB_wf : B.IsWF := ((u k)⁻¹).isWF_support.mono fun _ hy ↦ hy.1
      have hB_ne : B.Nonempty := ⟨q, hk, hqr, hqM⟩
      let q₀ : ℚ := hB_wf.min hB_ne
      have hq₀_mem : q₀ ∈ B := hB_wf.min_mem hB_ne
      obtain ⟨hq₀_supp, hq₀_le, hq₀_notM⟩ := hq₀_mem
      have huk0 : (u k).coeff 0 ≠ 0 := hK₀ k hk_ge
      have huk_ne : u k ≠ 0 := fun h ↦ huk0 (by simp [h])
      have hinv_ord0 : ((u k)⁻¹).orderTop = 0 :=
        orderTop_inv_eq_zero_of_nonneg (isAtMostFinite_iff.mp (hu_fin k)) huk0
      have hq₀_nonneg : 0 ≤ q₀ := by
        have hle := orderTop_le_of_coeff_ne_zero hq₀_supp
        rw [hinv_ord0] at hle
        exact WithTop.coe_le_coe.mp hle
      have hq₀_ne : q₀ ≠ 0 := by
        intro h0
        rw [h0] at hq₀_notM
        exact hq₀_notM M.zero_mem
      let s := Finset.antidiagonal (u k).isPWO_support ((u k)⁻¹).isPWO_support q₀
      have h1_zero : (u k * (u k)⁻¹).coeff q₀ = 0 := by
        rw [mul_inv_cancel₀ huk_ne, coeff_one]
        simp [hq₀_ne]
      rw [coeff_mul] at h1_zero
      have hmem0 : (0, q₀) ∈ s :=
        Finset.mem_antidiagonal.mpr ⟨huk0, hq₀_supp, zero_add q₀⟩
      have hsingle : ∀ z ∈ s, z = (0, q₀) := by
        rintro ⟨x, y⟩ hxy
        obtain ⟨hx_supp, hy_supp, hxy_sum⟩ := Finset.mem_antidiagonal.mp hxy
        change x + y = q₀ at hxy_sum
        by_contra hne
        have hx_nonneg : 0 ≤ x := by
          by_contra hx_lt
          exact hx_supp (isAtMostFinite_iff_forall_neg.mp (hu_fin k) x (not_le.mp hx_lt))
        have hy_nonneg : 0 ≤ y := by
          have hle := orderTop_le_of_coeff_ne_zero hy_supp
          rw [hinv_ord0] at hle
          exact WithTop.coe_le_coe.mp hle
        have hx_ne : x ≠ 0 := fun hx0 ↦ hne (Prod.ext hx0 (by linarith))
        have hx_pos : 0 < x := lt_of_le_of_ne hx_nonneg hx_ne.symm
        have hx_le_r : x ≤ r := by linarith
        have hxM : x ∈ M := AddSubmonoid.subset_closure <| Finset.mem_coe.mpr <|
          (hF_fin.mem_toFinset).mpr ⟨mem_iUnion.mpr ⟨k, hx_supp⟩, hx_nonneg, hx_le_r⟩
        have hy_lt : y < q₀ := by linarith
        have hy_le_r : y ≤ r := hy_lt.le.trans hq₀_le
        have hy_notB : y ∉ B := fun hyB ↦ hB_wf.not_lt_min hB_ne hyB hy_lt
        have hyM : y ∈ M := by
          by_contra hy_notM
          exact hy_notB ⟨hy_supp, hy_le_r, hy_notM⟩
        have hsumM : q₀ ∈ M := by
          rw [← hxy_sum]
          exact M.add_mem hxM hyM
        exact hq₀_notM hsumM
      rw [Finset.sum_eq_single (0, q₀) (fun z hz hne ↦ absurd (hsingle z hz) hne)
        (fun hnot ↦ absurd hmem0 hnot)] at h1_zero
      exact mul_ne_zero huk0 hq₀_supp h1_zero

/-- **Weak continuity of inversion on regular sequences**: if `u` is a regular sequence of
at-most-finite series in `LeviCivita K` converging weakly to `a` with `a.coeff 0 ≠ 0`, then
`(u k)⁻¹` converges weakly to `a⁻¹`. -/
theorem TendstoWeak.inv_of_isRegularSeq {u : ℕ → LeviCivita K} {a : LeviCivita K}
    (hu : TendstoWeak u a) (ha0 : a.coeff 0 ≠ 0)
    (hu_fin : ∀ k, IsAtMostFinite (u k)) (hu_reg : IsRegularSeq u) :
    TendstoWeak (fun k ↦ (u k)⁻¹) a⁻¹ := by
  have ha_ne : a ≠ 0 := fun h ↦ ha0 (by simp [h])
  have hinv_reg : IsRegularSeq (fun k ↦ (u k)⁻¹) :=
    hu_reg.inv_of_tendstoWeak hu ha0 hu_fin
  let c : ℕ → LeviCivita K := fun k ↦ (u k)⁻¹ - a⁻¹
  have hc_reg : IsRegularSeq c := hinv_reg.sub (isRegularSeq_const a⁻¹)
  suffices hc_wk : TendstoWeak c 0 by
    simpa only [c, sub_add_cancel, zero_add] using hc_wk.add (tendstoWeak_const a⁻¹)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((hu.tendsto_coeff 0).eventually (isOpen_ne.mem_nhds ha0))
  have hprod_ev : ∀ᶠ k in atTop, 1 - u k * a⁻¹ = u k * c k := by
    refine eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩
    have huk_ne : u k ≠ 0 := fun h ↦ hK₀ k hk (by simp [h])
    rw [mul_sub, mul_inv_cancel₀ huk_ne]
  have hprod_wk : TendstoWeak (fun k ↦ u k * c k) 0 := by
    have h1 : TendstoWeak (fun k ↦ 1 - u k * a⁻¹) 0 := by
      have hm := TendstoWeak.mul_of_isRegularSeq hu_reg (isRegularSeq_const a⁻¹)
        hu (tendstoWeak_const a⁻¹)
      rw [mul_inv_cancel₀ ha_ne] at hm
      simpa only [sub_self] using (tendstoWeak_const (1 : LeviCivita K)).sub hm
    exact (TendstoWeak.congr_eventually hprod_ev).mp h1
  let U_supp : Set ℚ := ⋃ k : ℕ, (u k).support
  let C_supp : Set ℚ := ⋃ k ∈ {k : ℕ | K₀ ≤ k}, (c k).support
  have hC_lf : PaperLib.Set.IsLeftFinite C_supp :=
    hc_reg.subset (iUnion₂_subset fun k _ ↦ subset_iUnion (fun m ↦ (c m).support) k)
  have hnot_C : ∀ q ∉ C_supp, Tendsto (fun k ↦ (c k).coeff q) atTop (𝓝 0) := by
    intro q hq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K₀] with k hk
    symm
    by_contra hne
    exact hq (mem_iUnion₂.mpr ⟨k, hk, hne⟩)
  have hmem_C : ∀ q ∈ C_supp, Tendsto (fun k ↦ (c k).coeff q) atTop (𝓝 0) := by
    intro q hq
    refine hC_lf.isWF.induction (P := fun r ↦ Tendsto (fun k ↦ (c k).coeff r) atTop (𝓝 0)) hq ?_
    intro q₀ _ ih
    let U' : Set ℚ := U_supp ∪ {0}
    let C' : Set ℚ := C_supp ∪ {q₀}
    have hU' : U'.IsPWO := (hu_reg.union (PaperLib.Set.isLeftFinite_singleton 0)).isPWO
    have hC' : C'.IsPWO := (hC_lf.union (PaperLib.Set.isLeftFinite_singleton q₀)).isPWO
    let s : Finset (ℚ × ℚ) := Finset.antidiagonal hU' hC' q₀
    have h0q₀ : (0, q₀) ∈ s :=
      Finset.mem_antidiagonal.mpr ⟨Or.inr rfl, Or.inr rfl, zero_add q₀⟩
    let rem : ℕ → K := fun k ↦ ∑ p ∈ s.erase (0, q₀), (u k).coeff p.1 * (c k).coeff p.2
    have hrem_lim : Tendsto rem atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := s.erase (0, q₀))]
      refine tendsto_finsetSum (s.erase (0, q₀)) fun p hp ↦ ?_
      obtain ⟨hne, hp_mem⟩ := Finset.mem_erase.mp hp
      obtain ⟨hxU', _, hxy⟩ := Finset.mem_antidiagonal.mp hp_mem
      have hx_nonneg : 0 ≤ p.1 := by
        rcases hxU' with hxU | hx0
        · obtain ⟨m, hm⟩ := mem_iUnion.mp hxU
          by_contra hlt
          exact hm (isAtMostFinite_iff_forall_neg.mp (hu_fin m) p.1 (not_le.mp hlt))
        · rw [Set.mem_singleton_iff.mp hx0]
      have hx_ne : p.1 ≠ 0 := fun hx0 ↦ hne (Prod.ext hx0 (by linarith))
      have hy_lt : p.2 < q₀ := by
        have hx_pos : 0 < p.1 := lt_of_le_of_ne hx_nonneg hx_ne.symm
        linarith
      have hcy : Tendsto (fun k ↦ (c k).coeff p.2) atTop (𝓝 0) := by
        by_cases hyC : p.2 ∈ C_supp
        · exact ih p.2 hyC hy_lt
        · exact hnot_C p.2 hyC
      simpa only [mul_zero] using (hu.tendsto_coeff p.1).mul hcy
    have heq_ev : ∀ᶠ k in atTop,
        ((u k).coeff 0)⁻¹ * ((u k * c k).coeff q₀ - rem k) = (c k).coeff q₀ := by
      filter_upwards [eventually_ge_atTop K₀] with k hk
      have hmul_eq : (u k * c k).coeff q₀ =
          ∑ p ∈ s, (u k).coeff p.1 * (c k).coeff p.2 :=
        coeff_mul_eq_sum (fun _ hp ↦ (Finset.mem_antidiagonal.mp hp).2.2)
          fun x y hxy hx hy ↦ Finset.mem_antidiagonal.mpr
            ⟨Or.inl (mem_iUnion.mpr ⟨k, hx⟩), Or.inl (mem_iUnion₂.mpr ⟨k, hk, hy⟩), hxy⟩
      rw [hmul_eq, ← Finset.add_sum_erase s _ h0q₀]
      change ((u k).coeff 0)⁻¹ * ((u k).coeff 0 * (c k).coeff q₀ + rem k - rem k) = (c k).coeff q₀
      rw [add_sub_cancel_right, inv_mul_cancel_left₀ (hK₀ k hk)]
    have hlim_lhs : Tendsto (fun k ↦ ((u k).coeff 0)⁻¹ * ((u k * c k).coeff q₀ - rem k))
        atTop (𝓝 0) := by
      have h1 := (hu.tendsto_coeff 0).inv₀ ha0
      have h2 : Tendsto (fun k ↦ (u k * c k).coeff q₀) atTop (𝓝 0) := by
        simpa only [coeff_zero] using hprod_wk.tendsto_coeff q₀
      simpa only [sub_self, mul_zero] using h1.mul (h2.sub hrem_lim)
    exact hlim_lhs.congr' heq_ev
  refine tendstoWeak_of_isRegularSeq_of_tendsto_coeff hc_reg fun q ↦ ?_
  rw [coeff_zero]
  by_cases hq : q ∈ C_supp
  · exact hmem_C q hq
  · exact hnot_C q hq

end InversionContinuity

end PaperLib.LeviCivita
