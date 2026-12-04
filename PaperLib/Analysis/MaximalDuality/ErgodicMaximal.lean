/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MaximalDuality.OffZeroMarcinkiewicz
public import PaperLib.Analysis.MaximalDuality.SupremumDuality
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Maximal Ergodic Theorem via Dualization

This module develops the symmetric ergodic averages
$A_N f(x) = \frac{1}{2N+1} \sum_{n=-N}^N f(T^n x)$ associated with an invertible
measure-preserving transformation $T : \alpha \simeq^m \alpha$ on a measure space $(\alpha, \mu)$,
and proves the $L^p(\mu)$ maximal ergodic inequality for all $p \in (1, \infty]$ via the
dualization method of Langowski, Mirek, Wright, and Wróbel.

## Main declarations

* `MeasureTheory.MeasurableEquiv.zpow`: integer iterates $T^n : \alpha \simeq^m \alpha$ of a
  measurable automorphism `T : α ≃ᵐ α`.
* `MeasureTheory.symmErgodicAvg`, `MeasureTheory.symmErgodicAvgReal`,
  `MeasureTheory.symmErgodicAvgENNReal`, `MeasureTheory.symmErgodicAvgLp`: symmetric ergodic
  averages on `ℂ`, `ℝ`, `ℝ≥0∞`, and `Lp ℂ p μ` (`1 ≤ p ≤ ∞`).
* `MeasureTheory.integral_symmErgodicAvg_mul`: self-adjointness / transpose identity
  $\int (A_N f) g \, d\mu = \int f (A_N g) \, d\mu$.
* `MeasureTheory.eLpNorm_symmErgodicAvg_le`: $L^p(\mu)$ contractivity for all $1 \le p \le \infty$.
* `MeasureTheory.lintegral_symmErgodicAvgENNReal_mul_prod_le` and
  `MeasureTheory.integral_symmErgodicAvgReal_mul_prod_le`: $k$-fold engulfing inequalities.
* `MeasureTheory.eLpNorm_sum_symmErgodicAvg_le`: vector-valued $L^k$ bound for $k \ge 2$.
* `MeasureTheory.eLpNorm_iSup_symmErgodicAvg_conjNat_le`: maximal ergodic inequality at conjugate
  exponents $p_k = k / (k - 1)$ ($k \ge 2$) with explicit constant $k 2^{k-1}$.
* `MeasureTheory.eLpNorm_iSup_symmErgodicAvg_le`: maximal ergodic inequality on $L^p(\mu)$ for
  every $1 < p \le \infty$ with a universal constant depending only on $p$.
* `MeasureTheory.exists_symmErgodicAvg_int_witness`: nontrivial witness on $\mathbb{Z}$ with
  counting measure.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped ENNReal NNReal ComplexOrder

namespace MeasureTheory

/-! ### Integer iterates of measurable automorphisms -/

section MeasurableEquivZPow

/-- Iterated measurable automorphism `T^[n] : α ≃ᵐ α` for `n : ℕ`. -/
def MeasurableEquiv.iterate {α : Type*} [MeasurableSpace α] (T : α ≃ᵐ α) : ℕ → α ≃ᵐ α
  | 0 => MeasurableEquiv.refl α
  | n + 1 => (MeasurableEquiv.iterate T n).trans T

@[simp]
theorem MeasurableEquiv.iterate_zero {α : Type*} [MeasurableSpace α] (T : α ≃ᵐ α) :
    MeasurableEquiv.iterate T 0 = MeasurableEquiv.refl α := rfl

@[simp]
theorem MeasurableEquiv.iterate_succ {α : Type*} [MeasurableSpace α] (T : α ≃ᵐ α) (n : ℕ) :
    MeasurableEquiv.iterate T (n + 1) = (MeasurableEquiv.iterate T n).trans T := rfl

private lemma measurableEquivIterate_toEquiv {α : Type*} [MeasurableSpace α] (T : α ≃ᵐ α) :
    ∀ n : ℕ, (MeasurableEquiv.iterate T n).toEquiv = (T.toEquiv : Equiv.Perm α) ^ n
  | 0 => rfl
  | n + 1 => by
    ext x
    simp only [MeasurableEquiv.iterate_succ, MeasurableEquiv.trans_toEquiv, Equiv.coe_trans,
      Function.comp_apply, pow_succ', Equiv.Perm.mul_apply, measurableEquivIterate_toEquiv T n]

/-- Integer iterates `T ^ n : α ≃ᵐ α` of a measurable automorphism `T : α ≃ᵐ α`. -/
def MeasurableEquiv.zpow {α : Type*} [MeasurableSpace α] (T : α ≃ᵐ α) : ℤ → α ≃ᵐ α
  | (n : ℕ) => MeasurableEquiv.iterate T n
  | Int.negSucc n => MeasurableEquiv.iterate T.symm (n + 1)

private lemma measurableEquiv_zpow_toEquiv {α : Type*} [MeasurableSpace α]
    (T : α ≃ᵐ α) (n : ℤ) :
    (MeasurableEquiv.zpow T n).toEquiv = (T.toEquiv : Equiv.Perm α) ^ n := by
  cases n with
  | ofNat m =>
    simpa [MeasurableEquiv.zpow, zpow_natCast] using measurableEquivIterate_toEquiv T m
  | negSucc m =>
    rw [MeasurableEquiv.zpow, measurableEquivIterate_toEquiv T.symm (m + 1), zpow_negSucc,
      ← inv_pow]
    rfl

@[simp, grind =]
theorem MeasurableEquiv.zpow_zero {α : Type*} [MeasurableSpace α] (T : α ≃ᵐ α) :
    MeasurableEquiv.zpow T 0 = MeasurableEquiv.refl α := rfl

@[simp, grind =]
theorem MeasurableEquiv.zpow_one {α : Type*} [MeasurableSpace α] (T : α ≃ᵐ α) :
    MeasurableEquiv.zpow T 1 = T := by ext x; rfl

@[simp, grind =]
theorem MeasurableEquiv.zpow_neg {α : Type*} [MeasurableSpace α] (T : α ≃ᵐ α) (n : ℤ) :
    MeasurableEquiv.zpow T (-n) = (MeasurableEquiv.zpow T n).symm := by
  apply MeasurableEquiv.toEquiv_injective
  change (MeasurableEquiv.zpow T (-n)).toEquiv = (MeasurableEquiv.zpow T n).toEquiv.symm
  rw [measurableEquiv_zpow_toEquiv, measurableEquiv_zpow_toEquiv, _root_.zpow_neg]
  rfl

theorem MeasurableEquiv.zpow_add {α : Type*} [MeasurableSpace α]
    (T : α ≃ᵐ α) (m n : ℤ) (x : α) :
    MeasurableEquiv.zpow T (m + n) x = MeasurableEquiv.zpow T m (MeasurableEquiv.zpow T n x) := by
  have h : ((T.toEquiv : Equiv.Perm α) ^ (m + n)) x =
      ((T.toEquiv : Equiv.Perm α) ^ m) (((T.toEquiv : Equiv.Perm α) ^ n) x) := by
    rw [_root_.zpow_add, Equiv.Perm.mul_apply]
  simpa only [← MeasurableEquiv.coe_toEquiv, measurableEquiv_zpow_toEquiv] using h

theorem MeasurableEquiv.zpow_sub {α : Type*} [MeasurableSpace α]
    (T : α ≃ᵐ α) (m n : ℤ) (x : α) :
    MeasurableEquiv.zpow T (m - n) x =
      MeasurableEquiv.zpow T m ((MeasurableEquiv.zpow T n).symm x) := by
  rw [sub_eq_add_neg, MeasurableEquiv.zpow_add, MeasurableEquiv.zpow_neg]

private lemma measurePreserving_iterate_equiv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ) :
    ∀ n : ℕ, MeasurePreserving (MeasurableEquiv.iterate T n) μ μ
  | 0 => MeasurePreserving.id μ
  | n + 1 => hT.comp (measurePreserving_iterate_equiv hT n)

/-- Every integer iterate `MeasurableEquiv.zpow T n` of an invertible measure-preserving map `T`
preserves the measure `μ`. -/
theorem MeasurePreserving.zpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ) (n : ℤ) :
    MeasurePreserving (MeasurableEquiv.zpow T n) μ μ := by
  cases n with
  | ofNat m => exact measurePreserving_iterate_equiv hT m
  | negSucc m => exact measurePreserving_iterate_equiv (hT.symm T) (m + 1)

end MeasurableEquivZPow

/-! ### Symmetric ergodic averages: complex, real, extended-nonnegative, and $L^p$ -/

section SymmErgodicAvgDefs

variable {α : Type*} [MeasurableSpace α]

/-- Pointwise symmetric ergodic average `A_N f(x) = (2N + 1)⁻¹ ∑_{n=-N}^N f(T^n x)` on `ℂ`. -/
noncomputable def symmErgodicAvg (T : α ≃ᵐ α) (N : ℕ) (f : α → ℂ) (x : α) : ℂ :=
  ((2 * (N : ℝ) + 1 : ℝ)⁻¹ : ℂ) *
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (MeasurableEquiv.zpow T n x)

theorem symmErgodicAvg_def (T : α ≃ᵐ α) (N : ℕ) (f : α → ℂ) :
    symmErgodicAvg T N f = fun x ↦ ((2 * (N : ℝ) + 1 : ℝ)⁻¹ : ℂ) *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (MeasurableEquiv.zpow T n x) := rfl

@[simp, grind =]
theorem symmErgodicAvg_apply (T : α ≃ᵐ α) (N : ℕ) (f : α → ℂ) (x : α) :
    symmErgodicAvg T N f x = ((2 * (N : ℝ) + 1 : ℝ)⁻¹ : ℂ) *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (MeasurableEquiv.zpow T n x) := rfl

/-- Pointwise real-valued symmetric ergodic average `A_N f` for `f : α → ℝ`. -/
noncomputable def symmErgodicAvgReal (T : α ≃ᵐ α) (N : ℕ) (f : α → ℝ) (x : α) : ℝ :=
  (2 * (N : ℝ) + 1)⁻¹ * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (MeasurableEquiv.zpow T n x)

theorem symmErgodicAvgReal_def (T : α ≃ᵐ α) (N : ℕ) (f : α → ℝ) :
    symmErgodicAvgReal T N f = fun x ↦ (2 * (N : ℝ) + 1)⁻¹ *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (MeasurableEquiv.zpow T n x) := rfl

@[simp, grind =]
theorem symmErgodicAvgReal_apply (T : α ≃ᵐ α) (N : ℕ) (f : α → ℝ) (x : α) :
    symmErgodicAvgReal T N f x = (2 * (N : ℝ) + 1)⁻¹ *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (MeasurableEquiv.zpow T n x) := rfl

/-- Extended-nonnegative symmetric ergodic average `A_N f` for `f : α → ℝ≥0∞`. -/
noncomputable def symmErgodicAvgENNReal (T : α ≃ᵐ α) (N : ℕ) (f : α → ℝ≥0∞) (x : α) : ℝ≥0∞ :=
  ((2 * N + 1 : ℕ) : ℝ≥0∞)⁻¹ *
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (MeasurableEquiv.zpow T n x)

theorem symmErgodicAvgENNReal_def (T : α ≃ᵐ α) (N : ℕ) (f : α → ℝ≥0∞) :
    symmErgodicAvgENNReal T N f = fun x ↦ ((2 * N + 1 : ℕ) : ℝ≥0∞)⁻¹ *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (MeasurableEquiv.zpow T n x) := rfl

@[simp, grind =]
theorem symmErgodicAvgENNReal_apply (T : α ≃ᵐ α) (N : ℕ) (f : α → ℝ≥0∞) (x : α) :
    symmErgodicAvgENNReal T N f x = ((2 * N + 1 : ℕ) : ℝ≥0∞)⁻¹ *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (MeasurableEquiv.zpow T n x) := rfl

private lemma card_Icc_neg_nat (N : ℕ) :
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
  rw [Int.card_Icc]; omega

private lemma two_mul_nat_add_one_pos (N : ℕ) : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity

private lemma enorm_inv_two_mul_add_one (N : ℕ) :
    ‖((2 * (N : ℝ) + 1 : ℝ)⁻¹ : ℂ)‖ₑ = ((2 * N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hpos := two_mul_nat_add_one_pos N
  rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    ENNReal.ofReal_inv_of_pos hpos]
  norm_cast

theorem symmErgodicAvg_zero (T : α ≃ᵐ α) (N : ℕ) (x : α) :
    symmErgodicAvg T N (0 : α → ℂ) x = 0 := by simp [symmErgodicAvg_apply]

theorem symmErgodicAvg_add (T : α ≃ᵐ α) (N : ℕ) (f g : α → ℂ) (x : α) :
    symmErgodicAvg T N (f + g) x = symmErgodicAvg T N f x + symmErgodicAvg T N g x := by
  simp [symmErgodicAvg_apply, Finset.sum_add_distrib, mul_add]

theorem symmErgodicAvg_smul (T : α ≃ᵐ α) (N : ℕ) (c : ℂ) (f : α → ℂ) (x : α) :
    symmErgodicAvg T N (c • f) x = c * symmErgodicAvg T N f x := by
  simp [symmErgodicAvg_apply, ← Finset.mul_sum, mul_left_comm]

/-- Symmetric ergodic averages preserve constant functions: `A_N (fun _ ↦ c) x = c`. -/
theorem symmErgodicAvg_const (T : α ≃ᵐ α) (N : ℕ) (c : ℂ) (x : α) :
    symmErgodicAvg T N (fun _ ↦ c) x = c := by
  have hne : (2 * (N : ℂ) + 1) ≠ 0 := by exact_mod_cast (two_mul_nat_add_one_pos N).ne'
  simp only [symmErgodicAvg_apply, Finset.sum_const, card_Icc_neg_nat, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Pointwise extended-norm domination: `‖A_N f x‖ₑ ≤ A_N (fun y ↦ ‖f y‖ₑ) x`. -/
theorem enorm_symmErgodicAvg_le (T : α ≃ᵐ α) (N : ℕ) (f : α → ℂ) (x : α) :
    ‖symmErgodicAvg T N f x‖ₑ ≤ symmErgodicAvgENNReal T N (fun y ↦ ‖f y‖ₑ) x := by
  rw [symmErgodicAvg_apply, symmErgodicAvgENNReal_apply, eNorm_mul, enorm_inv_two_mul_add_one]
  exact mul_le_mul_right (eNorm_sum_le _ _) _

/-- Extended-nonnegative symmetric ergodic averages commute with `ENNReal.ofReal` on
nonnegative real-valued functions. -/
theorem symmErgodicAvgENNReal_ofReal {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (T : α ≃ᵐ α) (N : ℕ)
    (x : α) :
    symmErgodicAvgENNReal T N (fun y ↦ ENNReal.ofReal (f y)) x =
      ENNReal.ofReal (symmErgodicAvgReal T N f x) := by
  have hpos := two_mul_nat_add_one_pos N
  rw [symmErgodicAvgENNReal_apply, symmErgodicAvgReal_apply,
    ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), ENNReal.ofReal_inv_of_pos hpos,
    ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hf (MeasurableEquiv.zpow T n x))]
  norm_cast

end SymmErgodicAvgDefs

/-! ### Structural properties: measurability, positivity, self-adjointness, contractivity -/

section SymmErgodicAvgProperties

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem measurable_symmErgodicAvg {T : α ≃ᵐ α} (N : ℕ) {f : α → ℂ} (hf : Measurable f) :
    Measurable (symmErgodicAvg T N f) := by
  rw [symmErgodicAvg_def]
  exact measurable_const.mul (Finset.measurable_sum _ fun n _ ↦
    hf.comp (MeasurableEquiv.zpow T n).measurable)

theorem aestronglyMeasurable_symmErgodicAvg {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ) (N : ℕ)
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (symmErgodicAvg T N f) μ := by
  rw [symmErgodicAvg_def]
  exact aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
    hf.comp_quasiMeasurePreserving (hT.zpow n).quasiMeasurePreserving)

theorem aestronglyMeasurable_symmErgodicAvgReal {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ) (N : ℕ)
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (symmErgodicAvgReal T N f) μ := by
  rw [symmErgodicAvgReal_def]
  exact aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
    hf.comp_quasiMeasurePreserving (hT.zpow n).quasiMeasurePreserving)

theorem symmErgodicAvg_congr_ae {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ) (N : ℕ)
    {f g : α → ℂ} (hfg : f =ᵐ[μ] g) :
    symmErgodicAvg T N f =ᵐ[μ] symmErgodicAvg T N g := by
  have hall : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (fun x ↦ f (MeasurableEquiv.zpow T n x)) =ᵐ[μ] fun x ↦ g (MeasurableEquiv.zpow T n x) :=
    fun n _ ↦ (hT.zpow n).quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [(eventually_all_finset _).mpr hall] with x hx
  simp only [symmErgodicAvg_apply]; congr 1; exact Finset.sum_congr rfl hx

theorem measurable_symmErgodicAvgENNReal {T : α ≃ᵐ α} (N : ℕ) {f : α → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable (symmErgodicAvgENNReal T N f) := by
  rw [symmErgodicAvgENNReal_def]
  exact (Finset.measurable_sum _ fun n _ ↦
    hf.comp (MeasurableEquiv.zpow T n).measurable).const_mul _

theorem aemeasurable_symmErgodicAvgENNReal {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ) (N : ℕ)
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    AEMeasurable (symmErgodicAvgENNReal T N f) μ := by
  rw [symmErgodicAvgENNReal_def]
  exact (Finset.aemeasurable_fun_sum _ fun n _ ↦
    hf.comp_quasiMeasurePreserving (hT.zpow n).quasiMeasurePreserving).const_mul _

/-- Positivity preservation for `symmErgodicAvg`: `0 ≤ f` a.e. implies `0 ≤ A_N f` a.e. -/
theorem ae_nonneg_symmErgodicAvg {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ) (N : ℕ)
    {f : α → ℂ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ∀ᵐ x ∂μ, 0 ≤ symmErgodicAvg T N f x := by
  have hall : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ∀ᵐ x ∂μ, 0 ≤ f (MeasurableEquiv.zpow T n x) :=
    fun n _ ↦ (hT.zpow n).quasiMeasurePreserving.tendsto_ae.eventually hf
  filter_upwards [(eventually_all_finset _).mpr hall] with x hx
  rw [symmErgodicAvg_apply]
  have hc : (0 : ℂ) ≤ ((2 * (N : ℝ) + 1 : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_zero, Complex.real_le_real]
    exact inv_nonneg.mpr (two_mul_nat_add_one_pos N).le
  exact mul_nonneg hc (Finset.sum_nonneg hx)

/-- Lebesgue integral preservation: `∫⁻ x, A_N f x ∂μ = ∫⁻ x, f x ∂μ`. -/
theorem lintegral_symmErgodicAvgENNReal_eq {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ) (N : ℕ)
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ x, symmErgodicAvgENNReal T N f x ∂μ = ∫⁻ x, f x ∂μ := by
  have hmeas : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      AEMeasurable (fun x ↦ f (MeasurableEquiv.zpow T n x)) μ :=
    fun n _ ↦ hf.comp_quasiMeasurePreserving (hT.zpow n).quasiMeasurePreserving
  change ∫⁻ x, ((2 * N + 1 : ℕ) : ℝ≥0∞)⁻¹ *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (MeasurableEquiv.zpow T n x) ∂μ = _
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by simp)), lintegral_finsetSum' _ hmeas,
    Finset.sum_congr rfl fun n _ ↦ (hT.zpow n).lintegral_comp' hf, Finset.sum_const,
    card_Icc_neg_nat, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]

/-- **$L^p(\mu)$ contractivity** of `symmErgodicAvgENNReal T N` for ALL `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_symmErgodicAvgENNReal_le {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ) (N : ℕ)
    {f : α → ℝ≥0∞} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (symmErgodicAvgENNReal T N f) p μ ≤ eLpNorm f p μ := by
  by_cases hf : AEMeasurable f μ
  · have hA_meas : AEStronglyMeasurable (symmErgodicAvgENNReal T N f) μ :=
      (aemeasurable_symmErgodicAvgENNReal hT N hf).aestronglyMeasurable
    by_cases hp_top : p = ∞
    · subst hp_top
      rw [eLpNorm_exponent_top hA_meas, eLpNorm_exponent_top hf.aestronglyMeasurable]
      have hall : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∀ᵐ x ∂μ, f (MeasurableEquiv.zpow T n x) ≤ eLpNormEssSup f μ :=
        fun n _ ↦ (hT.zpow n).quasiMeasurePreserving.tendsto_ae.eventually
          (by simpa only [eNorm_eq_self] using ae_le_eLpNormEssSup (f := f) (μ := μ))
      refine eLpNormEssSup_le_of_ae_eNorm_bound
        (((eventually_all_finset _).mpr hall).mono fun x hx ↦ ?_)
      rw [eNorm_eq_self]
      calc symmErgodicAvgENNReal T N f x
          ≤ ((2 * N + 1 : ℕ) : ℝ≥0∞)⁻¹ *
              ∑ _n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), eLpNormEssSup f μ :=
            mul_le_mul_right (Finset.sum_le_sum hx) _
        _ = eLpNormEssSup f μ := by
            rw [Finset.sum_const, card_Icc_neg_nat, nsmul_eq_mul, ← mul_assoc,
              ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]
    · have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
      have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr
      have hc_eq : (((2 * N + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ p.toReal *
          ((2 * N + 1 : ℕ) : ℝ≥0∞) ^ p.toReal = 1 := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
          ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), ENNReal.one_rpow]
      have hconv : ∀ x, (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          f (MeasurableEquiv.zpow T n x)) ^ p.toReal ≤
          ((2 * N + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1) *
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (MeasurableEquiv.zpow T n x) ^ p.toReal := by
        intro x
        have hholder := ENNReal.rpow_sum_le_const_mul_sum_rpow
          (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun n ↦ f (MeasurableEquiv.zpow T n x)) hr
        rwa [card_Icc_neg_nat] at hholder
      have hlint : ∫⁻ x, symmErgodicAvgENNReal T N f x ^ p.toReal ∂μ ≤
          ∫⁻ x, f x ^ p.toReal ∂μ := by
        have hpow : ((2 * N + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1) *
            ((2 * N + 1 : ℕ) : ℝ≥0∞) = ((2 * N + 1 : ℕ) : ℝ≥0∞) ^ p.toReal := by
          nth_rw 2 [← ENNReal.rpow_one ((2 * N + 1 : ℕ) : ℝ≥0∞)]
          rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hr) zero_le_one, sub_add_cancel]
        calc ∫⁻ x, symmErgodicAvgENNReal T N f x ^ p.toReal ∂μ
            = (((2 * N + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ p.toReal *
                ∫⁻ x, (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                  f (MeasurableEquiv.zpow T n x)) ^ p.toReal ∂μ := by
              rw [← lintegral_const_mul' _ _
                (ENNReal.rpow_ne_top_of_nonneg hr0.le (ENNReal.inv_ne_top.mpr (by simp)))]
              exact lintegral_congr fun x ↦ by
                rw [symmErgodicAvgENNReal_apply, ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
          _ ≤ (((2 * N + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ p.toReal *
                (((2 * N + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1) *
                  ∫⁻ x, ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                    f (MeasurableEquiv.zpow T n x) ^ p.toReal ∂μ) := by
              gcongr
              exact (lintegral_mono hconv).trans_eq (lintegral_const_mul' _ _
                (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hr) (ENNReal.natCast_ne_top _)))
          _ = (((2 * N + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ p.toReal *
                (((2 * N + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1) *
                  (((2 * N + 1 : ℕ) : ℝ≥0∞) * ∫⁻ x, f x ^ p.toReal ∂μ)) := by
              congr 2
              have hmeas_n : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                  AEMeasurable (fun x ↦ f (MeasurableEquiv.zpow T n x) ^ p.toReal) μ :=
                fun n _ ↦ (hf.comp_quasiMeasurePreserving
                  (hT.zpow n).quasiMeasurePreserving).pow_const p.toReal
              rw [lintegral_finsetSum' _ hmeas_n,
                Finset.sum_congr rfl fun n _ ↦ (hT.zpow n).lintegral_comp' (hf.pow_const _),
                Finset.sum_const, card_Icc_neg_nat, nsmul_eq_mul]
          _ = ∫⁻ x, f x ^ p.toReal ∂μ := by
              rw [← mul_assoc (((2 * N + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1)), hpow, ← mul_assoc,
                hc_eq, one_mul]
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hA_meas,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable]
      simp only [eNorm_eq_self]
      exact ENNReal.rpow_le_rpow hlint (by positivity)
  · rw [eLpNorm_of_not_aestronglyMeasurable (fun h ↦ hf h.aemeasurable)]; exact le_top

/-- **$L^p(\mu)$ contractivity** of `symmErgodicAvg T N` for ALL `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_symmErgodicAvg_le {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ) (N : ℕ)
    {f : α → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (symmErgodicAvg T N f) p μ ≤ eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · calc eLpNorm (symmErgodicAvg T N f) p μ
        ≤ eLpNorm (symmErgodicAvgENNReal T N (fun y ↦ ‖f y‖ₑ)) p μ :=
          eLpNorm_mono_eNorm (aestronglyMeasurable_symmErgodicAvg hT N hf)
            (fun x ↦ by simpa only [eNorm_eq_self] using enorm_symmErgodicAvg_le T N f x)
      _ ≤ eLpNorm (fun y ↦ ‖f y‖ₑ) p μ := eLpNorm_symmErgodicAvgENNReal_le hT N hp
      _ = eLpNorm f p μ := eLpNorm_eNorm f hf
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]; exact le_top

theorem MemLp.symmErgodicAvg {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ) (N : ℕ)
    {f : α → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p μ) :
    MemLp (symmErgodicAvg T N f) p μ :=
  (eLpNorm_symmErgodicAvg_le hT N hp).trans_lt hf.eLpNorm_lt_top

/-- **Self-adjointness / transpose identity**:
`∫ x, symmErgodicAvg T N f x * g x ∂μ = ∫ x, f x * symmErgodicAvg T N g x ∂μ`. -/
theorem integral_symmErgodicAvg_mul {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ) (N : ℕ)
    {p p' : ℝ≥0∞} [p.HolderConjugate p'] {f g : α → ℂ} (hf : MemLp f p μ) (hg : MemLp g p' μ) :
    ∫ x, symmErgodicAvg T N f x * g x ∂μ = ∫ x, f x * symmErgodicAvg T N g x ∂μ := by
  set c : ℂ := ((2 * (N : ℝ) + 1 : ℝ)⁻¹ : ℂ)
  set I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hintL : ∀ n ∈ I, Integrable (fun x ↦ f (MeasurableEquiv.zpow T n x) * g x) μ :=
    fun n _ ↦ (hf.comp_measurePreserving (hT.zpow n)).integrable_mul hg
  have hintR : ∀ n ∈ I, Integrable (fun x ↦ f x * g (MeasurableEquiv.zpow T n x)) μ :=
    fun n _ ↦ hf.integrable_mul (hg.comp_measurePreserving (hT.zpow n))
  have hterm : ∀ n : ℤ, ∫ x, f (MeasurableEquiv.zpow T n x) * g x ∂μ =
      ∫ x, f x * g (MeasurableEquiv.zpow T (-n) x) ∂μ := fun n ↦ by
    rw [← (hT.zpow n).integral_comp' (fun y ↦ f y * g (MeasurableEquiv.zpow T (-n) y))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [MeasurableEquiv.zpow_neg, MeasurableEquiv.symm_apply_apply]
  have hbij : ∑ n ∈ I, ∫ x, f x * g (MeasurableEquiv.zpow T (-n) x) ∂μ =
      ∑ m ∈ I, ∫ x, f x * g (MeasurableEquiv.zpow T m x) ∂μ :=
    Finset.sum_bij (fun n _ ↦ -n)
      (fun n hn ↦ by simp only [I, Finset.mem_Icc] at hn ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ ⟨-m, by simp only [I, Finset.mem_Icc] at hm ⊢; omega, neg_neg m⟩)
      (fun _ _ ↦ rfl)
  calc ∫ x, symmErgodicAvg T N f x * g x ∂μ
      = ∫ x, c * ∑ n ∈ I, f (MeasurableEquiv.zpow T n x) * g x ∂μ :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          simp only [symmErgodicAvg_apply, c, I, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    _ = c * ∑ n ∈ I, ∫ x, f (MeasurableEquiv.zpow T n x) * g x ∂μ := by
        rw [integral_const_mul, integral_finsetSum I hintL]
    _ = c * ∑ m ∈ I, ∫ x, f x * g (MeasurableEquiv.zpow T m x) ∂μ := by
        rw [Finset.sum_congr rfl fun n _ ↦ hterm n, hbij]
    _ = ∫ x, c * ∑ m ∈ I, f x * g (MeasurableEquiv.zpow T m x) ∂μ := by
        rw [← integral_finsetSum I hintR, integral_const_mul]
    _ = ∫ x, f x * symmErgodicAvg T N g x ∂μ :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          simp only [symmErgodicAvg_apply, c, I, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Bounded linear operator on `Lp ℂ p μ` (`1 ≤ p ≤ ∞`) induced by `symmErgodicAvg T N`. -/
noncomputable def symmErgodicAvgLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : α ≃ᵐ α) (hT : MeasurePreserving T μ μ) (N : ℕ) :
    Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦
        (MemLp.symmErgodicAvg hT N (Fact.out : 1 ≤ p) (Lp.memLp f)).toLp (symmErgodicAvg T N f)
       map_add' := fun f g ↦ by
         apply Lp.ext
         filter_upwards
           [(MemLp.symmErgodicAvg hT N (Fact.out : 1 ≤ p) (Lp.memLp f)).coeFn_toLp,
             (MemLp.symmErgodicAvg hT N (Fact.out : 1 ≤ p) (Lp.memLp g)).coeFn_toLp,
             (MemLp.symmErgodicAvg hT N (Fact.out : 1 ≤ p) (Lp.memLp (f + g))).coeFn_toLp,
             Lp.coeFn_add ((MemLp.symmErgodicAvg hT N (Fact.out : 1 ≤ p) (Lp.memLp f)).toLp
               (symmErgodicAvg T N f))
               ((MemLp.symmErgodicAvg hT N (Fact.out : 1 ≤ p) (Lp.memLp g)).toLp
                 (symmErgodicAvg T N g)),
             symmErgodicAvg_congr_ae hT N (Lp.coeFn_add f g)] with x hf hg hfg hadd hA
         rw [hadd, Pi.add_apply, hf, hg, hfg, hA, symmErgodicAvg_add]
       map_smul' := fun c f ↦ by
         apply Lp.ext
         filter_upwards
           [(MemLp.symmErgodicAvg hT N (Fact.out : 1 ≤ p) (Lp.memLp f)).coeFn_toLp,
             (MemLp.symmErgodicAvg hT N (Fact.out : 1 ≤ p) (Lp.memLp (c • f))).coeFn_toLp,
             Lp.coeFn_smul c ((MemLp.symmErgodicAvg hT N (Fact.out : 1 ≤ p) (Lp.memLp f)).toLp
               (symmErgodicAvg T N f)),
             symmErgodicAvg_congr_ae hT N (Lp.coeFn_smul c f)] with x hf hcf hsmul hA
         simp only [RingHom.id_apply]
         rw [hsmul, Pi.smul_apply, smul_eq_mul, hf, hcf, hA, symmErgodicAvg_smul] } :
      Lp ℂ p μ →ₗ[ℂ] Lp ℂ p μ)
    1
    fun f ↦ by
      change ‖(MemLp.symmErgodicAvg hT N (Fact.out : 1 ≤ p) (Lp.memLp f)).toLp
        (symmErgodicAvg T N f)‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) <|
        (eLpNorm_congr_ae
          (MemLp.symmErgodicAvg hT N (Fact.out : 1 ≤ p) (Lp.memLp f)).coeFn_toLp).le.trans
          (eLpNorm_symmErgodicAvg_le hT N Fact.out)

theorem symmErgodicAvgLp_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : α ≃ᵐ α) (hT : MeasurePreserving T μ μ) (N : ℕ) (f : Lp ℂ p μ) :
    ⇑(symmErgodicAvgLp T hT N f) =ᵐ[μ] symmErgodicAvg T N f :=
  (MemLp.symmErgodicAvg hT N (Fact.out : 1 ≤ p) (Lp.memLp f)).coeFn_toLp

theorem integral_symmErgodicAvgLp_mul {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [p.HolderConjugate p'] (T : α ≃ᵐ α) (hT : MeasurePreserving T μ μ) (N : ℕ)
    (f : Lp ℂ p μ) (g : Lp ℂ p' μ) :
    ∫ x, symmErgodicAvgLp T hT N f x * g x ∂μ = ∫ x, f x * symmErgodicAvgLp T hT N g x ∂μ := by
  calc ∫ x, symmErgodicAvgLp T hT N f x * g x ∂μ
      = ∫ x, symmErgodicAvg T N f x * g x ∂μ :=
        integral_congr_ae ((symmErgodicAvgLp_ae_eq T hT N f).mono fun _ hx ↦ by dsimp only; rw [hx])
    _ = ∫ x, f x * symmErgodicAvg T N g x ∂μ :=
        integral_symmErgodicAvg_mul hT N (Lp.memLp f) (Lp.memLp g)
    _ = ∫ x, f x * symmErgodicAvgLp T hT N g x ∂μ :=
        integral_congr_ae ((symmErgodicAvgLp_ae_eq T hT N g).symm.mono fun _ hx ↦ by
          dsimp only; rw [hx])

end SymmErgodicAvgProperties

/-! ### Step 1: Engulfing inequality (`eq:ergodic-engulfing`) -/

section Engulfing

variable {α : Type*} [MeasurableSpace α]

/-- Sharp pointwise scale comparison: if `|m| ≤ M ≤ N`, then
`A_N f (T^{-m} y) ≤ ((4 * N + 1) / (2 * N + 1)) * A_{2N} f(y)`. -/
theorem symmErgodicAvgENNReal_zpow_neg_le_mul_div (T : α ≃ᵐ α) {m : ℤ} {M N : ℕ}
    (hm : |m| ≤ (M : ℤ)) (hMN : M ≤ N) (f : α → ℝ≥0∞) (y : α) :
    symmErgodicAvgENNReal T N f (MeasurableEquiv.zpow T (-m) y) ≤
      ((4 * N + 1 : ℕ) : ℝ≥0∞) / ((2 * N + 1 : ℕ) : ℝ≥0∞) *
        symmErgodicAvgENNReal T (2 * N) f y := by
  have hsub : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      n - m ∈ Finset.Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ) := fun n hn ↦ by
    simp only [Finset.mem_Icc] at hn ⊢; obtain ⟨hm1, hm2⟩ := abs_le.mp hm; omega
  have hsum : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      f (MeasurableEquiv.zpow T n (MeasurableEquiv.zpow T (-m) y)) ≤
      ∑ k ∈ Finset.Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ), f (MeasurableEquiv.zpow T k y) := by
    have hrew : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        f (MeasurableEquiv.zpow T n (MeasurableEquiv.zpow T (-m) y)) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (MeasurableEquiv.zpow T (n - m) y) :=
      Finset.sum_congr rfl fun n _ ↦ by rw [← MeasurableEquiv.zpow_add, ← sub_eq_add_neg]
    rw [hrew, ← Finset.sum_image (f := fun k ↦ f (MeasurableEquiv.zpow T k y))
      (fun _ _ _ _ h ↦ by omega)]
    exact Finset.sum_le_sum_of_subset fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩; exact hsub n hn
  have h2N1 : ((2 * (2 * N) + 1 : ℕ) : ℝ≥0∞) = ((4 * N + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring_nf
  have hcancel : ((4 * N + 1 : ℕ) : ℝ≥0∞) / ((2 * N + 1 : ℕ) : ℝ≥0∞) *
      ((4 * N + 1 : ℕ) : ℝ≥0∞)⁻¹ = ((2 * N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _),
      one_mul]
  rw [symmErgodicAvgENNReal_apply, symmErgodicAvgENNReal_apply, h2N1, ← mul_assoc, hcancel]
  exact mul_le_mul_right hsum _

/-- Pointwise scale comparison with factor `2`: if `|m| ≤ M ≤ N`, then
`A_N f (T^{-m} y) ≤ 2 * A_{2N} f(y)`. -/
theorem symmErgodicAvgENNReal_zpow_neg_le_two_mul (T : α ≃ᵐ α) {m : ℤ} {M N : ℕ}
    (hm : |m| ≤ (M : ℤ)) (hMN : M ≤ N) (f : α → ℝ≥0∞) (y : α) :
    symmErgodicAvgENNReal T N f (MeasurableEquiv.zpow T (-m) y) ≤
      2 * symmErgodicAvgENNReal T (2 * N) f y := by
  refine (symmErgodicAvgENNReal_zpow_neg_le_mul_div T hm hMN f y).trans (mul_le_mul_left ?_ _)
  rw [ENNReal.div_le_iff_le_mul (Or.inl (by simp)) (Or.inl (ENNReal.natCast_ne_top _))]
  norm_cast; omega

/-- **Full `k`-fold engulfing inequality** (`eq:ergodic-engulfing`) for `ℝ≥0∞`-valued functions. -/
theorem lintegral_symmErgodicAvgENNReal_mul_prod_le {μ : Measure α}
    (T : α ≃ᵐ α) (hT : MeasurePreserving T μ μ) (m M : ℕ) (N : Fin m → ℕ)
    (hMN : ∀ j, M ≤ N j) (f₀ : α → ℝ≥0∞) (hf₀ : AEMeasurable f₀ μ)
    (f : Fin m → α → ℝ≥0∞) (hf : ∀ j, AEMeasurable (f j) μ) :
    ∫⁻ x, symmErgodicAvgENNReal T M f₀ x *
        ∏ j : Fin m, symmErgodicAvgENNReal T (N j) (f j) x ∂μ ≤
      2 ^ m * ∫⁻ x, f₀ x * ∏ j : Fin m, symmErgodicAvgENNReal T (2 * N j) (f j) x ∂μ := by
  let P : α → ℝ≥0∞ := fun x ↦ ∏ j : Fin m, symmErgodicAvgENNReal T (N j) (f j) x
  have hP_meas : AEMeasurable P μ :=
    Finset.aemeasurable_fun_prod Finset.univ fun j _ ↦
      aemeasurable_symmErgodicAvgENNReal hT (N j) (hf j)
  have hrewrite : ∫⁻ x, symmErgodicAvgENNReal T M f₀ x * P x ∂μ =
      ((2 * M + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∫⁻ y, f₀ y * P (MeasurableEquiv.zpow T (-n) y) ∂μ := by
    have hpt : (fun x ↦ symmErgodicAvgENNReal T M f₀ x * P x) =
        fun x ↦ ((2 * M + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f₀ (MeasurableEquiv.zpow T n x) * P x := by
      ext x; rw [symmErgodicAvgENNReal_apply, mul_assoc, Finset.sum_mul]
    have hterm_m : ∀ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        AEMeasurable (fun x ↦ f₀ (MeasurableEquiv.zpow T n x) * P x) μ :=
      fun n _ ↦ (hf₀.comp_quasiMeasurePreserving (hT.zpow n).quasiMeasurePreserving).mul hP_meas
    rw [hpt, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by simp)),
      lintegral_finsetSum' _ hterm_m]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcomp : (fun x ↦ f₀ (MeasurableEquiv.zpow T n x) * P x) =
        fun x ↦ (fun y ↦ f₀ y * P (MeasurableEquiv.zpow T (-n) y))
          (MeasurableEquiv.zpow T n x) := by
      ext x; dsimp only
      rw [← MeasurableEquiv.zpow_add, neg_add_cancel, MeasurableEquiv.zpow_zero,
        MeasurableEquiv.refl_apply]
    rw [hcomp]
    exact (hT.zpow n).lintegral_comp' (hf₀.mul (hP_meas.comp_quasiMeasurePreserving
      (hT.zpow (-n)).quasiMeasurePreserving))
  have hpt_bound : ∀ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∀ y,
      f₀ y * P (MeasurableEquiv.zpow T (-n) y) ≤
        2 ^ m * (f₀ y * ∏ j : Fin m, symmErgodicAvgENNReal T (2 * N j) (f j) y) := by
    intro n hn y
    have hn_abs : |n| ≤ (M : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hn)
    have hprod_le : P (MeasurableEquiv.zpow T (-n) y) ≤
        2 ^ m * ∏ j : Fin m, symmErgodicAvgENNReal T (2 * N j) (f j) y :=
      (Finset.prod_le_prod fun j _ ↦
        symmErgodicAvgENNReal_zpow_neg_le_two_mul T hn_abs (hMN j) (f j) y).trans_eq
        (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin])
    exact (mul_le_mul_right hprod_le _).trans_eq (by ring)
  calc ∫⁻ x, symmErgodicAvgENNReal T M f₀ x *
          ∏ j : Fin m, symmErgodicAvgENNReal T (N j) (f j) x ∂μ
      = ((2 * M + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∫⁻ y, f₀ y * P (MeasurableEquiv.zpow T (-n) y) ∂μ := hrewrite
    _ ≤ ((2 * M + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ _n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (2 ^ m * ∫⁻ y, f₀ y * ∏ j : Fin m, symmErgodicAvgENNReal T (2 * N j) (f j) y ∂μ) := by
        gcongr with n hn
        exact (lintegral_mono (hpt_bound n hn)).trans_eq (lintegral_const_mul' _ _ (by simp))
    _ = 2 ^ m * ∫⁻ x, f₀ x * ∏ j : Fin m, symmErgodicAvgENNReal T (2 * N j) (f j) x ∂μ := by
        rw [Finset.sum_const, card_Icc_neg_nat, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]

/-- Real Bochner-integral version of the `k`-fold engulfing inequality (`eq:ergodic-engulfing`)
for nonnegative real-valued functions whose right-hand product is integrable. -/
theorem integral_symmErgodicAvgReal_mul_prod_le {μ : Measure α}
    (T : α ≃ᵐ α) (hT : MeasurePreserving T μ μ) (m M : ℕ) (N : Fin m → ℕ)
    (hMN : ∀ j, M ≤ N j) {f₀ : α → ℝ} (hf₀ : AEStronglyMeasurable f₀ μ) (hf₀_nn : ∀ x, 0 ≤ f₀ x)
    {f : Fin m → α → ℝ} (hf : ∀ j, AEStronglyMeasurable (f j) μ) (hf_nn : ∀ j x, 0 ≤ f j x)
    (hintR : Integrable (fun x ↦ f₀ x * ∏ j : Fin m, symmErgodicAvgReal T (2 * N j) (f j) x) μ) :
    ∫ x, symmErgodicAvgReal T M f₀ x * ∏ j : Fin m, symmErgodicAvgReal T (N j) (f j) x ∂μ ≤
      2 ^ m * ∫ x, f₀ x * ∏ j : Fin m, symmErgodicAvgReal T (2 * N j) (f j) x ∂μ := by
  have hA_nn : ∀ {g : α → ℝ}, (∀ x, 0 ≤ g x) → ∀ L x, 0 ≤ symmErgodicAvgReal T L g x :=
    fun hg L x ↦ mul_nonneg (inv_nonneg.mpr (two_mul_nat_add_one_pos L).le)
      (Finset.sum_nonneg fun n _ ↦ hg _)
  have hL_nn : 0 ≤ᵐ[μ] fun x ↦
      symmErgodicAvgReal T M f₀ x * ∏ j : Fin m, symmErgodicAvgReal T (N j) (f j) x :=
    ae_of_all _ fun x ↦ mul_nonneg (hA_nn hf₀_nn M x)
      (Finset.prod_nonneg fun j _ ↦ hA_nn (hf_nn j) (N j) x)
  have hR_nn : 0 ≤ᵐ[μ] fun x ↦
      f₀ x * ∏ j : Fin m, symmErgodicAvgReal T (2 * N j) (f j) x :=
    ae_of_all _ fun x ↦ mul_nonneg (hf₀_nn x)
      (Finset.prod_nonneg fun j _ ↦ hA_nn (hf_nn j) (2 * N j) x)
  have hL_meas : AEStronglyMeasurable
      (fun x ↦ symmErgodicAvgReal T M f₀ x * ∏ j : Fin m, symmErgodicAvgReal T (N j) (f j) x) μ :=
    (aestronglyMeasurable_symmErgodicAvgReal hT M hf₀).mul
      (Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ ↦
        aestronglyMeasurable_symmErgodicAvgReal hT (N j) (hf j))
  have heng := lintegral_symmErgodicAvgENNReal_mul_prod_le T hT m M N hMN
    (fun x ↦ ENNReal.ofReal (f₀ x)) hf₀.aemeasurable.ennreal_ofReal
    (fun j x ↦ ENNReal.ofReal (f j x)) (fun j ↦ (hf j).aemeasurable.ennreal_ofReal)
  have hL_ofReal : (fun x ↦ symmErgodicAvgENNReal T M (fun y ↦ ENNReal.ofReal (f₀ y)) x *
        ∏ j : Fin m, symmErgodicAvgENNReal T (N j) (fun y ↦ ENNReal.ofReal (f j y)) x) =
      fun x ↦ ENNReal.ofReal
        (symmErgodicAvgReal T M f₀ x * ∏ j : Fin m, symmErgodicAvgReal T (N j) (f j) x) := by
    ext x
    simp_rw [symmErgodicAvgENNReal_ofReal hf₀_nn, fun j ↦ symmErgodicAvgENNReal_ofReal (hf_nn j)]
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hA_nn (hf_nn j) (N j) x,
      ← ENNReal.ofReal_mul (hA_nn hf₀_nn M x)]
  have hR_ofReal : (fun x ↦ ENNReal.ofReal (f₀ x) *
        ∏ j : Fin m, symmErgodicAvgENNReal T (2 * N j) (fun y ↦ ENNReal.ofReal (f j y)) x) =
      fun x ↦ ENNReal.ofReal
        (f₀ x * ∏ j : Fin m, symmErgodicAvgReal T (2 * N j) (f j) x) := by
    ext x
    simp_rw [fun j ↦ symmErgodicAvgENNReal_ofReal (hf_nn j)]
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hA_nn (hf_nn j) (2 * N j) x,
      ← ENNReal.ofReal_mul (hf₀_nn x)]
  rw [hL_ofReal, hR_ofReal] at heng
  have hR_ne_top : ∫⁻ x, ENNReal.ofReal
      (f₀ x * ∏ j : Fin m, symmErgodicAvgReal T (2 * N j) (f j) x) ∂μ ≠ ∞ := by
    have := hintR.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal hR_nn] at this
    exact this.ne
  rw [integral_eq_lintegral_of_nonneg_ae hL_nn hL_meas,
    integral_eq_lintegral_of_nonneg_ae hR_nn hintR.aestronglyMeasurable]
  calc (∫⁻ x, ENNReal.ofReal (symmErgodicAvgReal T M f₀ x *
          ∏ j : Fin m, symmErgodicAvgReal T (N j) (f j) x) ∂μ).toReal
      ≤ ((2 : ℝ≥0∞) ^ m * ∫⁻ x, ENNReal.ofReal
          (f₀ x * ∏ j : Fin m, symmErgodicAvgReal T (2 * N j) (f j) x) ∂μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hR_ne_top) heng
    _ = 2 ^ m * (∫⁻ x, ENNReal.ofReal
          (f₀ x * ∏ j : Fin m, symmErgodicAvgReal T (2 * N j) (f j) x) ∂μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

end Engulfing

/-! ### Step 2: Vector-valued $L^k$ bound (`eq:ergodic-vector`, `eq:ergodic-B-bound`) -/

section VectorLkBound

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma lintegral_sum_pow_le_vector_bound (T : α ≃ᵐ α) (hT : MeasurePreserving T μ μ)
    {k : ℕ} (hk : 2 ≤ k) {ι : Type*} [Fintype ι] (N : ι → ℕ)
    (h : ι → α → ℝ≥0∞) (hh : ∀ i, AEMeasurable (h i) μ) :
    ∫⁻ x, (∑ i : ι, symmErgodicAvgENNReal T (N i) (h i) x) ^ k ∂μ ≤
      k * 2 ^ (k - 1) *
        (∫⁻ x, (∑ i : ι, h i x) ^ k ∂μ) ^ (1 / (k : ℝ)) *
        (∫⁻ x, (∑ i : ι, symmErgodicAvgENNReal T (2 * N i) (h i) x) ^ k ∂μ) ^
          ((k - 1 : ℕ) / (k : ℝ)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  set F : α → ℝ≥0∞ := fun x ↦ ∑ i : ι, symmErgodicAvgENNReal T (N i) (h i) x
  set H : α → ℝ≥0∞ := fun x ↦ ∑ i : ι, h i x
  set Ftilde : α → ℝ≥0∞ := fun x ↦ ∑ i : ι, symmErgodicAvgENNReal T (2 * N i) (h i) x
  have hH_meas : AEMeasurable H μ := Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hh i
  have hFt_meas : AEMeasurable Ftilde μ :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      aemeasurable_symmErgodicAvgENNReal hT (2 * N i) (hh i)
  have hA_meas : ∀ i : ι, AEMeasurable (symmErgodicAvgENNReal T (N i) (h i)) μ :=
    fun i ↦ aemeasurable_symmErgodicAvgENNReal hT (N i) (hh i)
  have hA2_meas : ∀ i : ι, AEMeasurable (symmErgodicAvgENNReal T (2 * N i) (h i)) μ :=
    fun i ↦ aemeasurable_symmErgodicAvgENNReal hT (2 * N i) (hh i)
  have hexpand : ∀ x, F x ^ (m + 1) =
      ∑ p : Fin (m + 1) → ι, ∏ r : Fin (m + 1), symmErgodicAvgENNReal T (N (p r)) (h (p r)) x :=
    fun x ↦ Fintype.sum_pow (fun i ↦ symmErgodicAvgENNReal T (N i) (h i) x) (m + 1)
  have hmin_ex : ∀ p : Fin (m + 1) → ι, ∃ r₀ : Fin (m + 1), ∀ r : Fin (m + 1), N (p r₀) ≤ N (p r) :=
    fun p ↦ by
      obtain ⟨r₀, -, hr₀⟩ := Finset.exists_min_image Finset.univ (fun r : Fin (m + 1) ↦ N (p r))
        ⟨0, Finset.mem_univ _⟩
      exact ⟨r₀, fun r ↦ hr₀ r (Finset.mem_univ r)⟩
  choose r₀ hr₀ using hmin_ex
  have heng_p : ∀ p : Fin (m + 1) → ι,
      ∫⁻ x, ∏ r : Fin (m + 1), symmErgodicAvgENNReal T (N (p r)) (h (p r)) x ∂μ ≤
        2 ^ m * ∫⁻ x, h (p (r₀ p)) x *
          ∏ j : Fin m, symmErgodicAvgENNReal T (2 * N (p ((r₀ p).succAbove j)))
            (h (p ((r₀ p).succAbove j))) x ∂μ := fun p ↦ by
    rw [lintegral_congr fun x ↦ Fin.prod_univ_succAbove
      (fun r ↦ symmErgodicAvgENNReal T (N (p r)) (h (p r)) x) (r₀ p)]
    exact lintegral_symmErgodicAvgENNReal_mul_prod_le T hT m (N (p (r₀ p)))
      (fun j ↦ N (p ((r₀ p).succAbove j))) (fun j ↦ hr₀ p ((r₀ p).succAbove j))
      (h (p (r₀ p))) (hh (p (r₀ p))) (fun j ↦ h (p ((r₀ p).succAbove j)))
      (fun j ↦ hh (p ((r₀ p).succAbove j)))
  have hfiber : ∀ r : Fin (m + 1),
      ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) → ι ↦ r₀ p = r),
        (2 ^ m * ∫⁻ x, h (p (r₀ p)) x *
          ∏ j : Fin m, symmErgodicAvgENNReal T (2 * N (p ((r₀ p).succAbove j)))
            (h (p ((r₀ p).succAbove j))) x ∂μ) ≤
        2 ^ m * ∫⁻ x, H x * Ftilde x ^ m ∂μ := by
    intro r
    let e : ι × (Fin m → ι) ≃ (Fin (m + 1) → ι) := Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ ι) r
    have hsub : ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) → ι ↦ r₀ p = r),
          (2 ^ m * ∫⁻ x, h (p (r₀ p)) x *
            ∏ j : Fin m, symmErgodicAvgENNReal T (2 * N (p ((r₀ p).succAbove j)))
              (h (p ((r₀ p).succAbove j))) x ∂μ) ≤
        ∑ iq : ι × (Fin m → ι), (2 ^ m * ∫⁻ x, h iq.1 x *
          ∏ j : Fin m, symmErgodicAvgENNReal T (2 * N (iq.2 j)) (h (iq.2 j)) x ∂μ) := by
      have hcongr : ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) → ι ↦ r₀ p = r),
            (2 ^ m * ∫⁻ x, h (p (r₀ p)) x *
              ∏ j : Fin m, symmErgodicAvgENNReal T (2 * N (p ((r₀ p).succAbove j)))
                (h (p ((r₀ p).succAbove j))) x ∂μ) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) → ι ↦ r₀ p = r),
            (2 ^ m * ∫⁻ x, h (e.symm p).1 x *
              ∏ j : Fin m, symmErgodicAvgENNReal T (2 * N ((e.symm p).2 j))
                (h ((e.symm p).2 j)) x ∂μ) :=
        Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]; rfl
      rw [hcongr, ← Finset.sum_image (f := fun iq : ι × (Fin m → ι) ↦
          2 ^ m * ∫⁻ x, h iq.1 x *
            ∏ j : Fin m, symmErgodicAvgENNReal T (2 * N (iq.2 j)) (h (iq.2 j)) x ∂μ)
        (fun _ _ _ _ h ↦ e.symm.injective h)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    refine hsub.trans_eq ?_
    rw [← Finset.mul_sum, ← lintegral_finsetSum' Finset.univ fun iq _ ↦
      (hh iq.1).mul (Finset.aemeasurable_fun_prod Finset.univ fun j _ ↦ hA2_meas (iq.2 j))]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_pow (fun i ↦ symmErgodicAvgENNReal T (2 * N i) (h i) x)
      m, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
  have hmoment : ∫⁻ x, F x ^ (m + 1) ∂μ ≤ ((m + 1 : ℕ) : ℝ≥0∞) * 2 ^ m *
      ∫⁻ x, H x * Ftilde x ^ m ∂μ := by
    calc ∫⁻ x, F x ^ (m + 1) ∂μ
        = ∑ p : Fin (m + 1) → ι,
            ∫⁻ x, ∏ r : Fin (m + 1), symmErgodicAvgENNReal T (N (p r)) (h (p r)) x ∂μ := by
          simp_rw [hexpand]
          exact lintegral_finsetSum' Finset.univ fun p _ ↦
            Finset.aemeasurable_fun_prod Finset.univ fun r _ ↦ hA_meas (p r)
      _ ≤ ∑ p : Fin (m + 1) → ι,
            (2 ^ m * ∫⁻ x, h (p (r₀ p)) x *
              ∏ j : Fin m, symmErgodicAvgENNReal T (2 * N (p ((r₀ p).succAbove j)))
                (h (p ((r₀ p).succAbove j))) x ∂μ) := Finset.sum_le_sum fun p _ ↦ heng_p p
      _ = ∑ r : Fin (m + 1), ∑ p ∈ Finset.univ.filter (fun p ↦ r₀ p = r),
            (2 ^ m * ∫⁻ x, h (p (r₀ p)) x *
              ∏ j : Fin m, symmErgodicAvgENNReal T (2 * N (p ((r₀ p).succAbove j)))
                (h (p ((r₀ p).succAbove j))) x ∂μ) :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
      _ ≤ ∑ _r : Fin (m + 1), (2 ^ m * ∫⁻ x, H x * Ftilde x ^ m ∂μ) :=
          Finset.sum_le_sum fun r _ ↦ hfiber r
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * 2 ^ m * ∫⁻ x, H x * Ftilde x ^ m ∂μ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hholder : ∫⁻ x, H x * Ftilde x ^ m ∂μ ≤
      (∫⁻ x, H x ^ (m + 1) ∂μ) ^ (1 / ((m + 1 : ℕ) : ℝ)) *
        (∫⁻ x, Ftilde x ^ (m + 1) ∂μ) ^ (m / ((m + 1 : ℕ) : ℝ)) := by
    have hk_gt : (1 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast (by omega : 1 < m + 1)
    have hconj :
        ((m + 1 : ℕ) : ℝ).HolderConjugate (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)) :=
      Real.HolderConjugate.conjExponent hk_gt
    have hpow_eq : ∀ x, (Ftilde x ^ m) ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)) =
        Ftilde x ^ (m + 1) := fun x ↦ by
      have hm_eq : (m : ℝ) = (((m + 1 : ℕ) : ℝ) - 1) := by push_cast; ring
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hm_eq,
        mul_div_cancel₀ _ (sub_ne_zero.mpr hk_gt.ne'), ENNReal.rpow_natCast]
    have hone_div_q : 1 / (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)) =
        (m / ((m + 1 : ℕ) : ℝ)) := by rw [one_div_div]; push_cast; ring
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hH_meas (hFt_meas.pow_const m)
    simpa only [Pi.mul_apply, hpow_eq, ENNReal.rpow_natCast, hone_div_q] using h
  simpa only [Nat.add_sub_cancel, mul_assoc] using hmoment.trans (mul_le_mul_right hholder _)

private lemma eLpNorm_pow_eq_lintegral_pow {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    {k : ℕ} (hk : 0 < k) :
    eLpNorm f (k : ℝ≥0∞) μ ^ k = ∫⁻ x, f x ^ k ∂μ := by
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hk0 (ENNReal.natCast_ne_top k) hf.aestronglyMeasurable]
  simp only [eNorm_eq_self, ENNReal.toReal_natCast, ENNReal.rpow_natCast]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    one_div_mul_cancel (by exact_mod_cast hk.ne'), ENNReal.rpow_one]

/-- **Vector-valued $L^k$ bound for `symmErgodicAvgENNReal`** (`eq:ergodic-vector`,
`eq:ergodic-B-bound`): `‖∑ i, A_{N i} (h i)‖_{L^k} ≤ k * 2 ^ (k - 1) * ‖∑ i, h i‖_{L^k}`. -/
theorem eLpNorm_sum_symmErgodicAvgENNReal_le (T : α ≃ᵐ α) (hT : MeasurePreserving T μ μ)
    {k : ℕ} (hk : 2 ≤ k) {ι : Type*} [Fintype ι] (N : ι → ℕ)
    (h : ι → α → ℝ≥0∞) (hh : ∀ i, AEMeasurable (h i) μ) :
    eLpNorm (fun x ↦ ∑ i : ι, symmErgodicAvgENNReal T (N i) (h i) x) (k : ℝ≥0∞) μ ≤
      ((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞) * eLpNorm (fun x ↦ ∑ i : ι, h i x) (k : ℝ≥0∞) μ := by
  have hk_pos : 0 < k := by omega
  have hk1 : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ k)
  let U : Type _ :=
    { u : ι → α → ℝ≥0∞ // (∀ i, AEMeasurable (u i) μ) ∧
      eLpNorm (fun x ↦ ∑ i : ι, u i x) (k : ℝ≥0∞) μ ≤ 1 }
  let B : ℝ≥0∞ := ⨆ (M : ι → ℕ) (u : U),
    eLpNorm (fun x ↦ ∑ i : ι, symmErgodicAvgENNReal T (M i) (u.1 i) x) (k : ℝ≥0∞) μ
  have hB_ne_top : B ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top (Fintype.card ι)) (iSup₂_le fun M u ↦ ?_)
    have hfn : (fun x ↦ ∑ i : ι, symmErgodicAvgENNReal T (M i) (u.1 i) x) =
        ∑ i ∈ Finset.univ, symmErgodicAvgENNReal T (M i) (u.1 i) := by ext x; simp
    calc eLpNorm (fun x ↦ ∑ i : ι, symmErgodicAvgENNReal T (M i) (u.1 i) x) (k : ℝ≥0∞) μ
        ≤ ∑ i : ι, eLpNorm (symmErgodicAvgENNReal T (M i) (u.1 i)) (k : ℝ≥0∞) μ := by
          rw [hfn]; exact eLpNorm_sum_le hk1
      _ ≤ ∑ i : ι, eLpNorm (u.1 i) (k : ℝ≥0∞) μ :=
          Finset.sum_le_sum fun i _ ↦ eLpNorm_symmErgodicAvgENNReal_le hT (M i) hk1
      _ ≤ ∑ _i : ι, eLpNorm (fun x ↦ ∑ j : ι, u.1 j x) (k : ℝ≥0∞) μ :=
          Finset.sum_le_sum fun i _ ↦ eLpNorm_mono_eNorm (u.2.1 i).aestronglyMeasurable fun x ↦ by
            simpa only [eNorm_eq_self] using
              Finset.single_le_sum (f := fun j ↦ u.1 j x) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
      _ ≤ ∑ _i : ι, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ ↦ u.2.2
      _ = (Fintype.card ι : ℝ≥0∞) := by simp
  have hB_pow : B ^ k ≤ ((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞) * B ^ (k - 1) := by
    have hunit_pow : ∀ (M : ι → ℕ) (u : U),
        eLpNorm (fun x ↦ ∑ i : ι, symmErgodicAvgENNReal T (M i) (u.1 i) x) (k : ℝ≥0∞) μ ^ k ≤
          ((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞) * B ^ (k - 1) := fun M u ↦ by
      have hF_m : AEMeasurable (fun x ↦ ∑ i : ι, symmErgodicAvgENNReal T (M i) (u.1 i) x) μ :=
        Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
          aemeasurable_symmErgodicAvgENNReal hT (M i) (u.2.1 i)
      have hH_m : AEMeasurable (fun x ↦ ∑ i : ι, u.1 i x) μ :=
        Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ u.2.1 i
      have hFt_m : AEMeasurable
          (fun x ↦ ∑ i : ι, symmErgodicAvgENNReal T (2 * M i) (u.1 i) x) μ :=
        Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
          aemeasurable_symmErgodicAvgENNReal hT (2 * M i) (u.2.1 i)
      have hH_pow : (∫⁻ x, (∑ i : ι, u.1 i x) ^ k ∂μ) ^ (1 / (k : ℝ)) ≤ 1 := by
        rw [← eLpNorm_pow_eq_lintegral_pow hH_m hk_pos, ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul, mul_one_div_cancel (by exact_mod_cast hk_pos.ne'), ENNReal.rpow_one]
        exact u.2.2
      have hFt_pow : (∫⁻ x, (∑ i : ι, symmErgodicAvgENNReal T (2 * M i) (u.1 i) x) ^ k ∂μ) ^
            ((k - 1 : ℕ) / (k : ℝ)) ≤ B ^ (k - 1) := by
        have hFt_le_B : eLpNorm (fun x ↦ ∑ i : ι, symmErgodicAvgENNReal T (2 * M i) (u.1 i) x)
            (k : ℝ≥0∞) μ ≤ B := le_iSup₂_of_le (fun i ↦ 2 * M i) u le_rfl
        rw [← eLpNorm_pow_eq_lintegral_pow hFt_m hk_pos, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          mul_div_cancel₀ _ (by exact_mod_cast hk_pos.ne'), ENNReal.rpow_natCast]
        exact pow_le_pow_left' hFt_le_B (k - 1)
      rw [eLpNorm_pow_eq_lintegral_pow hF_m hk_pos]
      calc ∫⁻ x, (∑ i : ι, symmErgodicAvgENNReal T (M i) (u.1 i) x) ^ k ∂μ
          ≤ k * 2 ^ (k - 1) * (∫⁻ x, (∑ i : ι, u.1 i x) ^ k ∂μ) ^ (1 / (k : ℝ)) *
              (∫⁻ x, (∑ i : ι, symmErgodicAvgENNReal T (2 * M i) (u.1 i) x) ^ k ∂μ) ^
                ((k - 1 : ℕ) / (k : ℝ)) :=
            lintegral_sum_pow_le_vector_bound T hT hk M u.1 u.2.1
        _ ≤ ((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞) * 1 * B ^ (k - 1) := by push_cast; gcongr
        _ = ((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞) * B ^ (k - 1) := by rw [mul_one]
    have hB_le_rpow : B ≤ (((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞) * B ^ (k - 1)) ^ (1 / (k : ℝ)) := by
      refine iSup₂_le fun M u ↦ ?_
      have h1 := ENNReal.rpow_le_rpow (hunit_pow M u) (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        mul_one_div_cancel (by exact_mod_cast hk_pos.ne'), ENNReal.rpow_one] at h1
    have h2 := ENNReal.rpow_le_rpow hB_le_rpow (by positivity : (0 : ℝ) ≤ (k : ℝ))
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by exact_mod_cast hk_pos.ne'),
      ENNReal.rpow_one, ENNReal.rpow_natCast] at h2
  have hB_le : B ≤ ((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞) := by
    by_cases hB0 : B = 0
    · rw [hB0]; exact zero_le
    · have hB_pow_eq : B ^ k = B * B ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
      have hne0 : B ^ (k - 1) ≠ 0 := pow_ne_zero _ hB0
      have hnetop : B ^ (k - 1) ≠ ∞ := ENNReal.pow_ne_top hB_ne_top
      rw [hB_pow_eq] at hB_pow
      calc B = B * B ^ (k - 1) * (B ^ (k - 1))⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, mul_one]
        _ ≤ ((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞) * B ^ (k - 1) * (B ^ (k - 1))⁻¹ :=
            mul_le_mul_left hB_pow _
        _ = ((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞) := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, mul_one]
  set s : ℝ≥0∞ := eLpNorm (fun x ↦ ∑ i : ι, h i x) (k : ℝ≥0∞) μ
  have hh_sum : AEMeasurable (fun x ↦ ∑ i : ι, h i x) μ :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hh i
  by_cases hs0 : s = 0
  · have hzero : (fun x ↦ ∑ i : ι, h i x) =ᵐ[μ] 0 :=
      (eLpNorm_eq_zero_iff (by exact_mod_cast hk_pos.ne')).mp hs0
    have hh0 : ∀ i : ι, h i =ᵐ[μ] 0 := fun i ↦ hzero.mono fun x hx ↦ by
      rw [Pi.zero_apply] at hx ⊢
      exact nonpos_iff_eq_zero.mp ((Finset.single_le_sum (f := fun j ↦ h j x)
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans_eq hx)
    have hA0 : ∀ i : ι, symmErgodicAvgENNReal T (N i) (h i) =ᵐ[μ] 0 := fun i ↦ by
      have hall : ∀ n ∈ Finset.Icc (-(N i : ℤ)) (N i : ℤ),
          (fun x ↦ h i (MeasurableEquiv.zpow T n x)) =ᵐ[μ] 0 :=
        fun n _ ↦ (hT.zpow n).quasiMeasurePreserving.ae_eq_comp (hh0 i)
      filter_upwards [(eventually_all_finset _).mpr hall] with x hx
      rw [symmErgodicAvgENNReal_apply, Pi.zero_apply, Finset.sum_eq_zero fun n hn ↦ hx n hn,
        mul_zero]
    have hsum0 : (fun x ↦ ∑ i : ι, symmErgodicAvgENNReal T (N i) (h i) x) =ᵐ[μ] 0 := by
      filter_upwards [(eventually_all_finset Finset.univ).mpr fun i _ ↦ hA0 i] with x hx
      rw [Pi.zero_apply]; exact Finset.sum_eq_zero fun i hi ↦ hx i hi
    rw [eLpNorm_congr_ae hsum0, eLpNorm_zero]; exact zero_le
  · by_cases hstop : s = ∞
    · rw [hstop, ENNReal.mul_top (by exact_mod_cast (by positivity : 0 < k * 2 ^ (k - 1)).ne')]
      exact le_top
    · let u : ι → α → ℝ≥0∞ := fun i x ↦ s⁻¹ * h i x
      have hu_norm : eLpNorm (fun x ↦ ∑ i : ι, u i x) (k : ℝ≥0∞) μ ≤ 1 := by
        have hrew : (fun x ↦ ∑ i : ι, u i x) = fun x ↦ s⁻¹ * ∑ i : ι, h i x := by
          ext x; simp [u, Finset.mul_sum]
        rw [hrew, eLpNorm_const_mul_ennreal hh_sum.aestronglyMeasurable,
          ENNReal.inv_mul_cancel hs0 hstop]
      have hAu : eLpNorm (fun x ↦ ∑ i : ι, symmErgodicAvgENNReal T (N i) (u i) x)
          (k : ℝ≥0∞) μ ≤ B :=
        le_iSup₂_of_le N ⟨u, fun i ↦ (hh i).const_mul s⁻¹, hu_norm⟩ le_rfl
      have hA_rew : (fun x ↦ ∑ i : ι, symmErgodicAvgENNReal T (N i) (u i) x) =
          fun x ↦ s⁻¹ * ∑ i : ι, symmErgodicAvgENNReal T (N i) (h i) x := by
        ext x; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [u, symmErgodicAvgENNReal_apply, ← Finset.mul_sum]; ring
      have hAh_m : AEMeasurable (fun x ↦ ∑ i : ι, symmErgodicAvgENNReal T (N i) (h i) x) μ :=
        Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
          aemeasurable_symmErgodicAvgENNReal hT (N i) (hh i)
      rw [hA_rew, eLpNorm_const_mul_ennreal hAh_m.aestronglyMeasurable] at hAu
      calc eLpNorm (fun x ↦ ∑ i : ι, symmErgodicAvgENNReal T (N i) (h i) x) (k : ℝ≥0∞) μ
          = (s⁻¹ * eLpNorm (fun x ↦ ∑ i : ι, symmErgodicAvgENNReal T (N i) (h i) x)
              (k : ℝ≥0∞) μ) * s := by
            rw [mul_right_comm, ENNReal.inv_mul_cancel hs0 hstop, one_mul]
        _ ≤ B * s := mul_le_mul_left hAu s
        _ ≤ ((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞) * s := mul_le_mul_left hB_le s

/-- **Vector-valued $L^k$ bound for complex-valued functions** (`eq:ergodic-vector`): for every
`k ≥ 2`, finite `ι`, `N : ι → ℕ`, and `AEStronglyMeasurable` `h : ι → α → ℂ`,
`‖∑ i, A_{N i} (h i)‖_{L^k} ≤ k * 2 ^ (k - 1) * ‖∑ i, ‖h i‖ₑ‖_{L^k}`. -/
theorem eLpNorm_sum_symmErgodicAvg_le (T : α ≃ᵐ α) (hT : MeasurePreserving T μ μ)
    {k : ℕ} (hk : 2 ≤ k) {ι : Type*} [Fintype ι] (N : ι → ℕ)
    (h : ι → α → ℂ) (hh : ∀ i, AEStronglyMeasurable (h i) μ) :
    eLpNorm (fun x ↦ ∑ i : ι, symmErgodicAvg T (N i) (h i) x) (k : ℝ≥0∞) μ ≤
      ((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞) * eLpNorm (fun x ↦ ∑ i : ι, ‖h i x‖ₑ) (k : ℝ≥0∞) μ := by
  have hsum_meas : AEStronglyMeasurable (fun x ↦ ∑ i : ι, symmErgodicAvg T (N i) (h i) x) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      aestronglyMeasurable_symmErgodicAvg hT (N i) (hh i)
  calc eLpNorm (fun x ↦ ∑ i : ι, symmErgodicAvg T (N i) (h i) x) (k : ℝ≥0∞) μ
      ≤ eLpNorm (fun x ↦ ∑ i : ι, symmErgodicAvgENNReal T (N i) (fun y ↦ ‖h i y‖ₑ) x)
          (k : ℝ≥0∞) μ :=
        eLpNorm_mono_eNorm hsum_meas fun x ↦ by
          rw [eNorm_eq_self]
          exact (eNorm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ enorm_symmErgodicAvg_le T (N i) (h i) x)
    _ ≤ ((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞) * eLpNorm (fun x ↦ ∑ i : ι, ‖h i x‖ₑ) (k : ℝ≥0∞) μ :=
        eLpNorm_sum_symmErgodicAvgENNReal_le T hT hk N (fun i y ↦ ‖h i y‖ₑ) fun i ↦ (hh i).eNorm

/-- Vector-valued $L^k$ bound for bundled `symmErgodicAvgLp` operators on `Lp ℂ k μ` (`k ≥ 2`). -/
theorem eLpNorm_sum_symmErgodicAvgLp_le (T : α ≃ᵐ α) (hT : MeasurePreserving T μ μ)
    {k : ℕ} (hk : 2 ≤ k) [Fact ((1 : ℝ≥0∞) ≤ (k : ℝ≥0∞))] {ι : Type*} [Fintype ι]
    (N : ι → ℕ) (h : ι → Lp ℂ (k : ℝ≥0∞) μ) :
    eLpNorm (fun x ↦ ∑ i : ι, symmErgodicAvgLp T hT (N i) (h i) x) (k : ℝ≥0∞) μ ≤
      ((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞) * eLpNorm (fun x ↦ ∑ i : ι, ‖h i x‖ₑ) (k : ℝ≥0∞) μ := by
  have hae : (fun x ↦ ∑ i : ι, symmErgodicAvgLp T hT (N i) (h i) x) =ᵐ[μ]
      fun x ↦ ∑ i : ι, symmErgodicAvg T (N i) (h i) x := by
    filter_upwards [(eventually_all_finset Finset.univ).mpr fun i _ ↦
      symmErgodicAvgLp_ae_eq T hT (N i) (h i)] with x hx
    exact Finset.sum_congr rfl hx
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_sum_symmErgodicAvg_le T hT hk N (fun i ↦ h i) fun i ↦ Lp.aestronglyMeasurable (h i)

end VectorLkBound

/-! ### Step 3: Maximal ergodic theorem via dualization (`thm:ergodic-maximal`) -/

section MaximalErgodicTheorem

private lemma holderConjugate_conjNat {k : ℕ} (hk : 2 ≤ k) :
    (ENNReal.ofReal ((k : ℝ) / ((k : ℝ) - 1))).HolderConjugate (k : ℝ≥0∞) := by
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hreal := (Real.HolderConjugate.conjExponent hk_gt).symm
  have h1 : (ENNReal.ofReal ((k : ℝ) / ((k : ℝ) - 1))).toReal = (k : ℝ) / ((k : ℝ) - 1) :=
    ENNReal.toReal_ofReal (div_nonneg (by positivity) (sub_nonneg.mpr hk_gt.le))
  exact ENNReal.HolderConjugate.of_toReal (by rwa [h1, ENNReal.toReal_natCast])

/-- **Maximal ergodic inequality at conjugate exponents `p_k = k / (k - 1)`** (`eq:1`):
`‖⨆ N : ℕ, ‖A_N f‖ₑ‖_{L^{p_k}} ≤ k * 2 ^ (k - 1) * ‖f‖_{L^{p_k}}` for `k ≥ 2`. -/
theorem eLpNorm_iSup_symmErgodicAvg_conjNat_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] (T : α ≃ᵐ α) (hT : MeasurePreserving T μ μ) {k : ℕ} (hk : 2 ≤ k)
    (f : α → ℂ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ ⨆ N : ℕ, ‖symmErgodicAvg T N f x‖ₑ)
        (ENNReal.ofReal ((k : ℝ) / ((k : ℝ) - 1))) μ ≤
      ((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞) *
        eLpNorm f (ENNReal.ofReal ((k : ℝ) / ((k : ℝ) - 1))) μ := by
  set p : ℝ≥0∞ := ENNReal.ofReal ((k : ℝ) / ((k : ℝ) - 1))
  set q : ℝ≥0∞ := (k : ℝ≥0∞)
  have _ : p.HolderConjugate q := holderConjugate_conjNat hk
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hp1 : 1 ≤ p := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) / ((k : ℝ) - 1) := by rw [one_le_div (sub_pos.mpr hk_gt)]; linarith
    simpa [p] using ENNReal.ofReal_le_ofReal h1
  have hq1 : (1 : ℝ≥0∞) ≤ q := by change (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞); exact_mod_cast (by omega : 1 ≤ k)
  have _ : Fact (1 ≤ p) := ⟨hp1⟩
  have _ : Fact (1 ≤ q) := ⟨hq1⟩
  by_cases hf_top : eLpNorm f p μ = ∞
  · rw [hf_top, ENNReal.mul_top (by exact_mod_cast (by positivity : 0 < k * 2 ^ (k - 1)).ne')]
    exact le_top
  · have hmem : MemLp f p μ := lt_top_iff_ne_top.mpr hf_top
    let fLp : Lp ℂ p μ := hmem.toLp f
    have hfin : ∀ M : ℕ,
        eLpNorm (fun x ↦ ⨆ N : Fin (M + 1), ‖symmErgodicAvg T N.1 f x‖ₑ) p μ ≤
          ((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞) * eLpNorm f p μ := fun M ↦ by
      have hdual := eLpNorm_iSup_op_le_of_sum_adjoint_le (p := p) (p' := q)
        (S := fun i : Fin (M + 1) ↦ symmErgodicAvgLp T hT i.1)
        (S_adj := fun i : Fin (M + 1) ↦ symmErgodicAvgLp T hT i.1)
        (fun i u v ↦ integral_symmErgodicAvgLp_mul T hT i.1 u v)
        (fun g ↦ eLpNorm_sum_symmErgodicAvgLp_le T hT hk (fun i : Fin (M + 1) ↦ i.1) g)
        fLp
      have hLHS : (fun x ↦ ⨆ N : Fin (M + 1), ‖symmErgodicAvg T N.1 f x‖ₑ) =ᵐ[μ]
          fun x ↦ ⨆ i : Fin (M + 1), ‖symmErgodicAvgLp T hT i.1 fLp x‖ₑ := by
        have hall : ∀ i : Fin (M + 1),
            symmErgodicAvg T i.1 f =ᵐ[μ] ⇑(symmErgodicAvgLp T hT i.1 fLp) := fun i ↦
          (symmErgodicAvg_congr_ae hT i.1 hmem.coeFn_toLp.symm).trans
            (symmErgodicAvgLp_ae_eq T hT i.1 fLp).symm
        filter_upwards [(eventually_all_finset Finset.univ).mpr fun i _ ↦ hall i] with x hx
        exact iSup_congr fun i ↦ by rw [hx i (Finset.mem_univ i)]
      rw [eLpNorm_congr_ae hLHS]
      exact hdual.trans_eq (by rw [eLpNorm_congr_ae hmem.coeFn_toLp])
    let gM : ℕ → α → ℝ≥0∞ := fun M x ↦ ⨆ N : Fin (M + 1), ‖symmErgodicAvg T N.1 f x‖ₑ
    have hgM_m : ∀ M, AEMeasurable (gM M) μ := fun M ↦
      AEMeasurable.iSup fun N ↦ (aestronglyMeasurable_symmErgodicAvg hT N.1 hf).eNorm
    have hgM_mono : ∀ᵐ x ∂μ, Monotone fun M ↦ gM M x := ae_of_all _ fun _ _ _ hle ↦
      iSup_le fun N ↦
        le_iSup_of_le ⟨N.1, Nat.lt_of_lt_of_le N.2 (Nat.add_le_add_right hle 1)⟩ le_rfl
    have hsup_eq : (fun x ↦ ⨆ N : ℕ, ‖symmErgodicAvg T N f x‖ₑ) = fun x ↦ ⨆ M : ℕ, gM M x := by
      ext x
      exact le_antisymm
        (iSup_le fun N ↦ le_iSup_of_le N (le_iSup_of_le ⟨N, Nat.lt_succ_self N⟩ le_rfl))
        (iSup_le fun _ ↦ iSup_le fun N ↦ le_iSup (fun n : ℕ ↦ ‖symmErgodicAvg T n f x‖ₑ) N.1)
    rw [hsup_eq, eLpNorm_iSup_eq_iSup_eLpNorm hgM_m hgM_mono]
    exact iSup_le hfin

/-- **$L^\infty(\mu)$ maximal ergodic inequality**: `‖⨆ N, ‖A_N f‖ₑ‖_∞ ≤ ‖f‖_∞`. -/
theorem eLpNorm_iSup_symmErgodicAvg_top_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (T : α ≃ᵐ α) (hT : MeasurePreserving T μ μ) (f : α → ℂ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ ⨆ N : ℕ, ‖symmErgodicAvg T N f x‖ₑ) ∞ μ ≤ eLpNorm f ∞ μ := by
  have hmeas : AEMeasurable (fun x ↦ ⨆ N : ℕ, ‖symmErgodicAvg T N f x‖ₑ) μ :=
    AEMeasurable.iSup fun N ↦ (aestronglyMeasurable_symmErgodicAvg hT N hf).eNorm
  rw [eLpNorm_exponent_top hmeas.aestronglyMeasurable, eLpNorm_exponent_top hf]
  have hall : ∀ N : ℕ, ∀ᵐ x ∂μ, ‖symmErgodicAvg T N f x‖ₑ ≤ eLpNormEssSup f μ := fun N ↦ by
    have h2 : eLpNormEssSup (symmErgodicAvg T N f) μ ≤ eLpNormEssSup f μ := by
      have hle := eLpNorm_symmErgodicAvg_le hT N (f := f) (p := ∞) le_top
      rwa [eLpNorm_exponent_top (aestronglyMeasurable_symmErgodicAvg hT N hf),
        eLpNorm_exponent_top hf] at hle
    exact (ae_le_eLpNormEssSup (f := symmErgodicAvg T N f) (μ := μ)).mono fun _ hx ↦ hx.trans h2
  refine eLpNormEssSup_le_of_ae_eNorm_bound ((ae_all_iff.mpr hall).mono fun _ hx ↦ ?_)
  rw [eNorm_eq_self]; exact iSup_le hx

/-- Auxiliary integer index `k ≥ 2` such that `k / (k - 1) < p` for `1 < p < ∞`. -/
noncomputable def conjNatIndex (p : ℝ≥0∞) : ℕ :=
  max 2 (Nat.ceil (p.toReal / (p.toReal - 1)) + 1)

private lemma conjNat_lt_of_one_lt {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ENNReal.ofReal ((conjNatIndex p : ℝ) / ((conjNatIndex p : ℝ) - 1)) < p := by
  have hp_gt : (1 : ℝ) < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hk_ge2 : 2 ≤ conjNatIndex p := le_max_left _ _
  have hk_gt : p.toReal / (p.toReal - 1) < (conjNatIndex p : ℝ) :=
    (Nat.le_ceil _).trans_lt <|
      (show (Nat.ceil (p.toReal / (p.toReal - 1)) : ℝ) <
          (Nat.ceil (p.toReal / (p.toReal - 1)) + 1 : ℕ) by push_cast; linarith).trans_le
        (by exact_mod_cast le_max_right 2 _)
  have hk_sub : (0 : ℝ) < (conjNatIndex p : ℝ) - 1 := by
    have : (1 : ℝ) < (conjNatIndex p : ℝ) := by exact_mod_cast (by omega : 1 < conjNatIndex p)
    linarith
  have hlt_real : (conjNatIndex p : ℝ) / ((conjNatIndex p : ℝ) - 1) < p.toReal := by
    rw [div_lt_iff₀ hk_sub]
    have hmul : p.toReal < (conjNatIndex p : ℝ) * (p.toReal - 1) :=
      (div_lt_iff₀ (sub_pos.mpr hp_gt)).mp hk_gt
    linarith
  have hlt_enn := (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp_gt)).mpr hlt_real
  rwa [ENNReal.ofReal_toReal hp_top] at hlt_enn

/-- Universal positive constant in the $L^p(\mu)$ maximal ergodic inequality
(`thm:ergodic-maximal`), depending only on the exponent `p ∈ (1, ∞]`. -/
noncomputable def maximalErgodicConst (p : ℝ≥0∞) : ℝ≥0 :=
  if p = ∞ then 1
  else
    let k : ℕ := conjNatIndex p
    let p₀ : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    let C₀ : ℝ≥0 := ((k * 2 ^ (k - 1) : ℕ) : ℝ≥0)
    (2 : ℝ≥0) * ((p.toReal / (p.toReal - p₀)) ^ (1 / p.toReal)).toNNReal *
      C₀ ^ (p₀ / p.toReal)

theorem maximalErgodicConst_pos {p : ℝ≥0∞} (hp : 1 < p) : 0 < maximalErgodicConst p := by
  by_cases hp_top : p = ∞
  · simp [maximalErgodicConst, hp_top]
  · simp only [maximalErgodicConst, hp_top, ↓reduceIte]
    set k : ℕ := conjNatIndex p
    have hk2 : 2 ≤ k := le_max_left _ _
    have hk_sub : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      linarith
    have hp₀_lt_r : (k : ℝ) / ((k : ℝ) - 1) < p.toReal := by
      have h := ENNReal.toReal_strict_mono hp_top (conjNat_lt_of_one_lt hp hp_top)
      rwa [ENNReal.toReal_ofReal (div_nonneg (by positivity) hk_sub.le)] at h
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
    have hterm1 : (0 : ℝ≥0) <
        ((p.toReal / (p.toReal - (k : ℝ) / ((k : ℝ) - 1))) ^ (1 / p.toReal)).toNNReal :=
      Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (div_pos hp_pos (sub_pos.mpr hp₀_lt_r)) _)
    have hterm2 : (0 : ℝ≥0) < (((k * 2 ^ (k - 1) : ℕ) : ℝ≥0)) ^
        (((k : ℝ) / ((k : ℝ) - 1)) / p.toReal) :=
      NNReal.rpow_pos (by exact_mod_cast (by positivity : 0 < k * 2 ^ (k - 1)))
    exact mul_pos (mul_pos (by norm_num) hterm1) hterm2

/-- **Maximal Ergodic Theorem via Dualization** (`thm:ergodic-maximal`, `eq:ergodic-maximal`):
for every `1 < p ≤ ∞`, every `σ`-finite measure space `(α, μ)`, every invertible measure-preserving
map `T : α ≃ᵐ α`, and every `AEStronglyMeasurable` `f : α → ℂ`,
`‖⨆ N : ℕ, ‖A_N f‖ₑ‖_{L^p(μ)} ≤ maximalErgodicConst p * ‖f‖_{L^p(μ)}`. -/
theorem eLpNorm_iSup_symmErgodicAvg_le {p : ℝ≥0∞} (hp : 1 < p)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    (T : α ≃ᵐ α) (hT : MeasurePreserving T μ μ) (f : α → ℂ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ ⨆ N : ℕ, ‖symmErgodicAvg T N f x‖ₑ) p μ ≤
      (maximalErgodicConst p : ℝ≥0∞) * eLpNorm f p μ := by
  by_cases hp_top : p = ∞
  · subst hp_top
    simpa [maximalErgodicConst] using eLpNorm_iSup_symmErgodicAvg_top_le T hT f hf
  · set k : ℕ := conjNatIndex p
    have hk2 : 2 ≤ k := le_max_left _ _
    set p₀_r : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    set p₀ : ℝ≥0∞ := ENNReal.ofReal p₀_r
    have hk_sub : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      linarith
    have hp₀_pos_r : 0 < p₀_r := div_pos (by positivity) hk_sub
    have hp₀_toReal : p₀.toReal = p₀_r := ENNReal.toReal_ofReal hp₀_pos_r.le
    let Op : (α → ℂ) → α → ℝ≥0∞ := fun g x ↦ ⨆ N : ℕ, ‖symmErgodicAvg T N g x‖ₑ
    have hOp_m : ∀ g : α → ℂ, AEStronglyMeasurable g μ → AEMeasurable (Op g) μ :=
      fun g hg ↦ AEMeasurable.iSup fun N ↦ (aestronglyMeasurable_symmErgodicAvg hT N hg).eNorm
    have hOp_add : ∀ g h : α → ℂ, AEStronglyMeasurable g μ → AEStronglyMeasurable h μ →
        Op (g + h) ≤ᵐ[μ] Op g + Op h := fun g h _ _ ↦ ae_of_all _ fun x ↦ iSup_le fun N ↦ by
      calc ‖symmErgodicAvg T N (g + h) x‖ₑ
          = ‖symmErgodicAvg T N g x + symmErgodicAvg T N h x‖ₑ := by rw [symmErgodicAvg_add]
        _ ≤ ‖symmErgodicAvg T N g x‖ₑ + ‖symmErgodicAvg T N h x‖ₑ := eNorm_add_le _ _
        _ ≤ Op g x + Op h x :=
            add_le_add (le_iSup (fun n : ℕ ↦ ‖symmErgodicAvg T n g x‖ₑ) N)
              (le_iSup (fun n : ℕ ↦ ‖symmErgodicAvg T n h x‖ₑ) N)
    have hOp_infty : ∀ g : α → ℂ, AEStronglyMeasurable g μ →
        Op g ≤ᵐ[μ] fun _ ↦ ENNReal.ofReal 1 * eLpNormEssSup g μ := fun g hg ↦ by
      have h2 : eLpNormEssSup (Op g) μ ≤ eLpNormEssSup g μ := by
        have hle := eLpNorm_iSup_symmErgodicAvg_top_le T hT g hg
        rwa [eLpNorm_exponent_top (hOp_m g hg).aestronglyMeasurable,
          eLpNorm_exponent_top hg] at hle
      exact (ae_le_eLpNormEssSup (f := Op g) (μ := μ)).mono fun _ hx ↦ by
        rw [ENNReal.ofReal_one, one_mul]; rw [eNorm_eq_self] at hx; exact hx.trans h2
    have hmarc := eLpNorm_le_of_strongType_and_top (T := Op) (v := f) (p₀ := p₀) (b := 1)
      (C₀ := ((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞)) (ENNReal.ofReal_pos.mpr hp₀_pos_r)
      (conjNat_lt_of_one_lt hp hp_top) hp_top zero_le_one hf hOp_m hOp_add
      (fun g hg ↦ eLpNorm_iSup_symmErgodicAvg_conjNat_le T hT hk2 g hg) hOp_infty
    refine hmarc.trans_eq ?_
    congr 1
    have hrpow_eq : (((k * 2 ^ (k - 1) : ℕ) : ℝ≥0∞)) ^ (p₀_r / p.toReal) =
        ((((k * 2 ^ (k - 1) : ℕ) : ℝ≥0) ^ (p₀_r / p.toReal) : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_rpow_of_nonneg _ (div_nonneg hp₀_pos_r.le ENNReal.toReal_nonneg),
        ENNReal.coe_natCast]
    simp only [maximalErgodicConst, hp_top, ↓reduceIte, ENNReal.ofReal_one, ENNReal.one_rpow,
      mul_one, hp₀_toReal, ENNReal.coe_mul, ENNReal.coe_ofNat]
    rw [hrpow_eq, ENNReal.ofReal]

/-- Existence formulation of `thm:ergodic-maximal` (`eq:ergodic-maximal`) with a universal constant
`C > 0` depending only on `p ∈ (1, ∞]`. -/
theorem exists_maximal_ergodic_const {p : ℝ≥0∞} (hp : 1 < p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (α : Type*) [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
      (T : α ≃ᵐ α), MeasurePreserving T μ μ → ∀ (f : α → ℂ), AEStronglyMeasurable f μ →
        eLpNorm (fun x ↦ ⨆ N : ℕ, ‖symmErgodicAvg T N f x‖ₑ) p μ ≤
          (C : ℝ≥0∞) * eLpNorm f p μ :=
  ⟨maximalErgodicConst p, maximalErgodicConst_pos hp,
    fun _ _ _ _ T hT f hf ↦ eLpNorm_iSup_symmErgodicAvg_le hp T hT f hf⟩

/-- `MemLp` corollary of `eLpNorm_iSup_symmErgodicAvg_le`. -/
theorem memLp_iSup_symmErgodicAvg {p : ℝ≥0∞} (hp : 1 < p)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    (T : α ≃ᵐ α) (hT : MeasurePreserving T μ μ) {f : α → ℂ} (hf : MemLp f p μ) :
    MemLp (fun x ↦ ⨆ N : ℕ, ‖symmErgodicAvg T N f x‖ₑ) p μ :=
  (eLpNorm_iSup_symmErgodicAvg_le hp T hT f hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)

/-- `Lp` corollary of `eLpNorm_iSup_symmErgodicAvg_le` for `f : Lp ℂ p μ` (`1 < p ≤ ∞`). -/
theorem eLpNorm_iSup_symmErgodicAvgLp_le {p : ℝ≥0∞} (hp : 1 < p)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    (T : α ≃ᵐ α) (hT : MeasurePreserving T μ μ) (f : Lp ℂ p μ) :
    eLpNorm (fun x ↦ ⨆ N : ℕ, ‖symmErgodicAvg T N f x‖ₑ) p μ ≤
      (maximalErgodicConst p : ℝ≥0∞) * eLpNorm f p μ :=
  eLpNorm_iSup_symmErgodicAvg_le hp T hT f (Lp.aestronglyMeasurable f)

end MaximalErgodicTheorem

/-! ### Non-vacuity witness on $\mathbb{Z}$ with counting measure -/

section NontrivialWitness

/-- Concrete nontrivial witness: the unit shift `x ↦ x + 1` on `(ℤ, Measure.count)` preserves
counting measure, satisfies `symmErgodicAvg T 1 δ₀ 0 = 1 / 3` and `symmErgodicAvg T 1 δ₀ 2 = 0`,
and obeys the $L^2$ maximal ergodic inequality with explicit constant `4`. -/
theorem exists_symmErgodicAvg_int_witness :
    Nontrivial ℤ ∧ ∃ (T : ℤ ≃ᵐ ℤ) (f : ℤ → ℂ),
      MeasurePreserving T (Measure.count : Measure ℤ) Measure.count ∧
      symmErgodicAvg T 1 f 0 = (3 : ℂ)⁻¹ ∧
      symmErgodicAvg T 1 f 2 = 0 ∧
      eLpNorm (fun x ↦ ⨆ N : ℕ, ‖symmErgodicAvg T N f x‖ₑ) 2 (Measure.count : Measure ℤ) ≤
        4 * eLpNorm f 2 (Measure.count : Measure ℤ) := by
  let T : ℤ ≃ᵐ ℤ :=
    { toEquiv := Equiv.addRight (1 : ℤ)
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }
  have hT : MeasurePreserving T (Measure.count : Measure ℤ) Measure.count := by
    refine ⟨T.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply T.measurable hs, Measure.count_apply hs,
      Measure.count_apply (T.measurable hs), show T ⁻¹' s = T.symm '' s by ext x; simp [T]]
    exact congrArg ENat.toENNReal (T.symm.injective.encard_image s)
  let f : ℤ → ℂ := fun x ↦ if x = 0 then 1 else 0
  have hzpow : ∀ n x : ℤ, MeasurableEquiv.zpow T n x = x + n := by
    have hnat : ∀ (m : ℕ) (x : ℤ), MeasurableEquiv.iterate T m x = x + (m : ℤ) := fun m ↦ by
      induction m with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        simp only [MeasurableEquiv.iterate_succ, MeasurableEquiv.trans_apply, ih, Nat.cast_add,
          Nat.cast_one]
        change x + (m : ℤ) + 1 = x + ((m : ℤ) + 1); ring
    have hneg : ∀ (m : ℕ) (x : ℤ), MeasurableEquiv.iterate T.symm m x = x - (m : ℤ) := fun m ↦ by
      induction m with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        simp only [MeasurableEquiv.iterate_succ, MeasurableEquiv.trans_apply, ih, Nat.cast_add,
          Nat.cast_one]
        change x - (m : ℤ) - 1 = x - ((m : ℤ) + 1); ring
    intro n x
    cases n with
    | ofNat m => exact hnat m x
    | negSucc m => rw [MeasurableEquiv.zpow, hneg (m + 1) x, Int.negSucc_eq]; push_cast; ring
  have hI : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  have hf0 : symmErgodicAvg T 1 f 0 = (3 : ℂ)⁻¹ := by
    simp only [symmErgodicAvg_apply, hzpow, f, zero_add, Nat.cast_one]; rw [hI]; norm_num
  have hf2 : symmErgodicAvg T 1 f 2 = 0 := by
    simp only [symmErgodicAvg_apply, hzpow, f, Nat.cast_one]; rw [hI]; norm_num
  have hmax : eLpNorm (fun x ↦ ⨆ N : ℕ, ‖symmErgodicAvg T N f x‖ₑ) 2
      (Measure.count : Measure ℤ) ≤ 4 * eLpNorm f 2 (Measure.count : Measure ℤ) := by
    have h2 := eLpNorm_iSup_symmErgodicAvg_conjNat_le (μ := (Measure.count : Measure ℤ))
      T hT (k := 2) le_rfl f (measurable_of_countable f).aestronglyMeasurable
    have h2eq : ENNReal.ofReal (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) = 2 := by norm_num
    rw [h2eq] at h2
    simpa only [show (2 * 2 ^ (2 - 1) : ℕ) = 4 by norm_num, Nat.cast_ofNat] using h2
  exact ⟨inferInstance, T, f, hT, hf0, hf2, hmax⟩

end NontrivialWitness

end MeasureTheory
