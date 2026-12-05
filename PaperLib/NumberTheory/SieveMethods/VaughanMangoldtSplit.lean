module

public import PaperLib.NumberTheory.Analytic.VaughanIdentity
public import PaperLib.NumberTheory.SieveMethods.VaughanDispersion.TruncatedDirichletRing
public import PaperLib.NumberTheory.SieveMethods.VaughanDispersion.ProgressionHyperbola
public import PaperLib.NumberTheory.SieveMethods.VaughanDispersion.AdditiveMinorArcs
public import PaperLib.NumberTheory.SieveMethods.VaughanDispersion.DivisorMomentBounds
public import PaperLib.NumberTheory.SieveMethods.VaughanDispersion.CoprimeTotientSums

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vaughan's Identity, Unconditional Type I Equidistribution, and Minor-Arc Sums

Synthesis of R. C. Vaughan's bilinear partition of `ArithmeticFunction.vonMangoldt`
(R. C. Vaughan, *C. R. Acad. Sci. Paris Sér. A* **285** (1977), A981–A983; H. Davenport,
*Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Ch. 24 and Ch. 28), bridging
`VaughanIdentity` (`ArithmeticFunction.vonMangoldt_eq_vaughan_decomp`,
`ArithmeticFunction.moebiusTrunc`, `ArithmeticFunction.vonMangoldtTrunc`,
`ArithmeticFunction.vaughanWeightA`, `ArithmeticFunction.vaughanWeightB`,
`ArithmeticFunction.vonMangoldtRem`) with `TruncatedDirichletRing` (`vonMangoldt_eq_four_part`,
`vonMangoldt_eq_heathBrown`, `sumTypeZero`, `sumTypeIConv`, `sumTypeILog`, `sumTypeII`),
`ProgressionHyperbola` (`progressionSum`, `coprimeAvg`, `typeIUnweightedProg`, `typeILogProg`),
`AdditiveMinorArcs` (`addPhase`, `minorArcCap`, `linearPhaseSum`, `logPhaseSum`),
`DivisorMomentBounds` (`divisorCount`, `mangoldtEnergyL1`, `mangoldtEnergyL2`, `dyadicScale`), and
`CoprimeTotientSums` (`coprimeMangoldtDefect`, `norm_sum_vonMangoldt_changeLevel_sub_le`).
-/

@[expose] public section

namespace NumberTheory.SieveMethods.VaughanMangoldtSplit

open Finset (Icc Ioc range sum_congr sum_le_sum sum_le_sum_of_subset_of_nonneg sum_add_distrib
  sum_sub_distrib sum_neg_distrib sum_comm sum_filter mul_sum sum_mul sum_const sum_eq_zero
  sum_insert sum_pair sum_singleton sum_map sum_range_succ sum_range_one sum_image add_sum_erase
  abs_sum_le_sum_abs sum_mul_sq_le_sq_mul_sq mem_Icc mem_Ioc mem_filter mem_image mem_insert
  mem_singleton mem_erase filter_subset Icc_subset_Icc_right Icc_add_one_left_eq_Ioc Ioc_eq_empty
  sum_empty card_range)
open ArithmeticFunction (vonMangoldt moebius zeta moebiusTrunc vonMangoldtTrunc vaughanWeightA
  vaughanWeightB vonMangoldtRem vonMangoldt_eq_vaughan_decomp vonMangoldt_nonneg
  abs_moebius_le_one vonMangoldt_apply_prime vonMangoldt_apply_one moebius_apply_prime
  moebius_apply_one vonMangoldt_le_log vonMangoldt_eq_zero_iff vonMangoldt_apply_pow)
open NumberTheory.SieveMethods.VaughanDispersion.TruncatedDirichletRing
open NumberTheory.SieveMethods.VaughanDispersion.ProgressionHyperbola
open NumberTheory.SieveMethods.VaughanDispersion.AdditiveMinorArcs
open NumberTheory.SieveMethods.VaughanDispersion.DivisorMomentBounds
open NumberTheory.SieveMethods.VaughanDispersion.CoprimeTotientSums

/-! ### 1. Canonical Kernel Bridge and High-Range Three-Term Partition -/

/-- Natural-cutoff truncated Möbius function `μ_{≤ U}`, retaining `μ(n)` for `n ≤ U`. -/
noncomputable def truncMoebius (U : ℕ) : ArithmeticFunction ℝ := moebiusLow (U : ℝ)

/-- Definitional formula for `truncMoebius`. -/
theorem truncMoebius_def (U : ℕ) : truncMoebius U = moebiusLow (U : ℝ) := rfl

@[simp] theorem truncMoebius_zero : truncMoebius 0 = 0 := by
  simpa [truncMoebius_def, moebiusLow_def] using truncLe_eq_zero_of_lt_one zero_lt_one _

/-- Pointwise evaluation of `truncMoebius U`. -/
theorem truncMoebius_apply (U n : ℕ) :
    truncMoebius U n = if n ≤ U then (moebius n : ℝ) else 0 := by
  rw [truncMoebius_def, moebiusLow_apply]
  simp only [Nat.cast_le]

/-- Natural-cutoff truncated von Mangoldt function `Λ_{≤ V}`, retaining `Λ(n)` for `n ≤ V`. -/
noncomputable def truncVonMangoldt (V : ℕ) : ArithmeticFunction ℝ := mangoldtLow (V : ℝ)

/-- Definitional formula for `truncVonMangoldt`. -/
theorem truncVonMangoldt_def (V : ℕ) : truncVonMangoldt V = mangoldtLow (V : ℝ) := rfl

@[simp] theorem truncVonMangoldt_zero : truncVonMangoldt 0 = 0 := by
  simpa [truncVonMangoldt_def, mangoldtLow_def] using truncLe_eq_zero_of_lt_one zero_lt_one _

/-- Pointwise evaluation of `truncVonMangoldt V`. -/
theorem truncVonMangoldt_apply (V n : ℕ) :
    truncVonMangoldt V n = if n ≤ V then vonMangoldt n else 0 := by
  rw [truncVonMangoldt_def, mangoldtLow_apply]
  simp only [Nat.cast_le]

/-- Davenport's Type I convolution weight `μ_{≤ U} * Λ_{≤ V}` (`U` on `μ`, `V` on `Λ`). -/
noncomputable def truncMulLog (U V : ℕ) : ArithmeticFunction ℝ :=
  truncMoebius U * truncVonMangoldt V

/-- Definitional formula for `truncMulLog`. -/
theorem truncMulLog_def (U V : ℕ) : truncMulLog U V = truncMoebius U * truncVonMangoldt V := rfl

@[simp] theorem truncMulLog_zero_left (V : ℕ) : truncMulLog 0 V = 0 := by simp [truncMulLog_def]

/-- Signed unweighted Type I arithmetic function `-((μ_{≤ U} * Λ_{≤ V}) * ζ)`. -/
noncomputable def vaughanTypeIRight (U V : ℕ) : ArithmeticFunction ℝ :=
  -(truncMulLog U V * (zeta : ArithmeticFunction ℝ))

/-- Definitional formula for `vaughanTypeIRight`. -/
theorem vaughanTypeIRight_def (U V : ℕ) :
    vaughanTypeIRight U V = -(truncMulLog U V * (zeta : ArithmeticFunction ℝ)) := rfl

@[simp] theorem vaughanTypeIRight_zero_left (V : ℕ) : vaughanTypeIRight 0 V = 0 := by
  simp [vaughanTypeIRight_def]

/-- Logarithmic Type I arithmetic function `μ_{≤ U} * log`. -/
noncomputable def vaughanTypeILog (U : ℕ) : ArithmeticFunction ℝ :=
  truncMoebius U * ArithmeticFunction.log

/-- Definitional formula for `vaughanTypeILog`. -/
theorem vaughanTypeILog_def (U : ℕ) :
    vaughanTypeILog U = truncMoebius U * ArithmeticFunction.log := rfl

@[simp] theorem vaughanTypeILog_zero : vaughanTypeILog 0 = 0 := by simp [vaughanTypeILog_def]

/-- High-range Möbius divisor sum `b_U = μ_{> U} * ζ`. -/
noncomputable def moebiusTailConv (U : ℕ) : ArithmeticFunction ℝ := typeIIKernel (U : ℝ)

/-- Definitional formula for `moebiusTailConv`. -/
theorem moebiusTailConv_def (U : ℕ) : moebiusTailConv U = typeIIKernel (U : ℝ) := rfl

/-- High-range von Mangoldt tail `Λ_{> V}`. -/
noncomputable def vonMangoldtTail (V : ℕ) : ArithmeticFunction ℝ := mangoldtHigh (V : ℝ)

/-- Definitional formula for `vonMangoldtTail`. -/
theorem vonMangoldtTail_def (V : ℕ) : vonMangoldtTail V = mangoldtHigh (V : ℝ) := rfl

/-- Pointwise evaluation of `vonMangoldtTail V`. -/
theorem vonMangoldtTail_apply (V k : ℕ) :
    vonMangoldtTail V k = if V < k then vonMangoldt k else 0 := by
  rw [vonMangoldtTail_def, mangoldtHigh_apply]
  simp only [Nat.cast_lt]

/-- Vaughan's bilinear Type II arithmetic function `(μ_{> U} * ζ) * Λ_{> V}`. -/
noncomputable def vaughanTypeII (U V : ℕ) : ArithmeticFunction ℝ :=
  moebiusTailConv U * vonMangoldtTail V

/-- Definitional formula for `vaughanTypeII`. -/
theorem vaughanTypeII_def (U V : ℕ) : vaughanTypeII U V = moebiusTailConv U * vonMangoldtTail V :=
  rfl

/-- Bridge from `truncMoebius U` to `ArithmeticFunction.moebiusTrunc (U : ℝ)`. -/
theorem truncMoebius_eq_moebiusTrunc (U : ℕ) : truncMoebius U = moebiusTrunc (U : ℝ) :=
  ArithmeticFunction.ext fun n ↦ by
    rw [truncMoebius_def, moebiusLow_apply, ArithmeticFunction.moebiusTrunc_apply]

/-- Bridge from `truncVonMangoldt V` to `ArithmeticFunction.vonMangoldtTrunc (V : ℝ)`. -/
theorem truncVonMangoldt_eq_vonMangoldtTrunc (V : ℕ) :
    truncVonMangoldt V = vonMangoldtTrunc (V : ℝ) :=
  ArithmeticFunction.ext fun n ↦ by
    rw [truncVonMangoldt_def, mangoldtLow_apply, ArithmeticFunction.vonMangoldtTrunc_apply]

/-- Bridge from `truncMulLog U V` to `ArithmeticFunction.vaughanWeightA (V : ℝ) (U : ℝ)`. -/
theorem truncMulLog_eq_vaughanWeightA (U V : ℕ) :
    truncMulLog U V = vaughanWeightA (V : ℝ) (U : ℝ) := by
  rw [truncMulLog_def, truncMoebius_eq_moebiusTrunc, truncVonMangoldt_eq_vonMangoldtTrunc,
    ArithmeticFunction.vaughanWeightA_def]

/-- Bridge from `truncMulLog U V` to `TruncatedDirichletRing.typeIKernel (V : ℝ) (U : ℝ)`. -/
theorem truncMulLog_eq_typeIKernel (U V : ℕ) : truncMulLog U V = typeIKernel (V : ℝ) (U : ℝ) := by
  rw [truncMulLog_def, truncMoebius_def, truncVonMangoldt_def, typeIKernel_def, mul_comm]

/-- Bridge from `moebiusTailConv U` to `ArithmeticFunction.vaughanWeightB (U : ℝ)`. -/
theorem moebiusTailConv_eq_vaughanWeightB (U : ℕ) : moebiusTailConv U = vaughanWeightB (U : ℝ) :=
  ArithmeticFunction.ext fun m ↦ by
    rw [moebiusTailConv_def, typeIIKernel_apply, ArithmeticFunction.vaughanWeightB_apply]

/-- Bridge from `vonMangoldtTail V` to `ArithmeticFunction.vonMangoldtRem (V : ℝ)`. -/
theorem vonMangoldtTail_eq_vonMangoldtRem (V : ℕ) : vonMangoldtTail V = vonMangoldtRem (V : ℝ) :=
  ArithmeticFunction.ext fun k ↦ by
    rw [vonMangoldtTail_def, mangoldtHigh_apply, ArithmeticFunction.vonMangoldtRem_apply]

/-- **Exact Four-Term Natural-Cutoff Vaughan Identity** in `ArithmeticFunction ℝ`. -/
theorem vonMangoldt_eq_nat_four_part (U V : ℕ) : vonMangoldt =
    truncVonMangoldt V + vaughanTypeIRight U V + vaughanTypeILog U + vaughanTypeII U V := by
  rw [vonMangoldt_eq_vaughan_decomp (V : ℝ) (U : ℝ), ← truncVonMangoldt_eq_vonMangoldtTrunc,
    ← truncMulLog_eq_vaughanWeightA, ← truncMoebius_eq_moebiusTrunc,
    ← moebiusTailConv_eq_vaughanWeightB, ← vonMangoldtTail_eq_vonMangoldtRem, ← vaughanTypeII_def,
    vaughanTypeIRight_def, vaughanTypeILog_def]
  abel

/-- **Exact High-Range Three-Term Vaughan Partition** for `V < n`. -/
theorem vonMangoldt_apply_three_part_of_gt {V : ℕ} (U : ℕ) {n : ℕ} (hn : V < n) :
    vonMangoldt n = -((truncMulLog U V * (zeta : ArithmeticFunction ℝ)) n) +
      vaughanTypeILog U n + vaughanTypeII U V n := by
  have h4 := congr_arg (fun f : ArithmeticFunction ℝ ↦ f n) (vonMangoldt_eq_nat_four_part U V)
  simp only [add_apply] at h4
  rw [h4, truncVonMangoldt_apply, ite_eq_right (not_le.mpr hn), zero_add, vaughanTypeIRight_def,
    neg_apply]

/-- Diagonal-cutoff (`V = U`) high-range three-term Vaughan partition for `U < n`. -/
theorem vonMangoldt_apply_three_part_diag_of_gt {U n : ℕ} (hn : U < n) :
    vonMangoldt n = -((truncMulLog U U * (zeta : ArithmeticFunction ℝ)) n) +
      vaughanTypeILog U n + vaughanTypeII U U n := vonMangoldt_apply_three_part_of_gt U hn

/-- Divisor-times-log bound `|truncMulLog U V m| ≤ divisorCount m * Real.log V` for `1 ≤ V`. -/
theorem abs_truncMulLog_le_divisorCount_mul_log (U : ℕ) {V : ℕ} (hV : 1 ≤ V) (m : ℕ) :
    |truncMulLog U V m| ≤ (divisorCount m : ℝ) * Real.log V := by
  rw [truncMulLog_eq_vaughanWeightA, ArithmeticFunction.vaughanWeightA_apply, divisorCount_def]
  have hlogV_nn : 0 ≤ Real.log V := Real.log_nonneg (Nat.one_le_cast.mpr hV)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ ↦ Real.log V)
    fun x _ ↦ ?_).trans_eq ((Nat.sum_divisorsAntidiagonal fun _ _ : ℕ ↦ Real.log V).trans
      ((sum_const _).trans (nsmul_eq_mul _ _))))
  rw [abs_mul, ArithmeticFunction.moebiusTrunc_apply, ArithmeticFunction.vonMangoldtTrunc_apply]
  have hμ : |if (x.1 : ℝ) ≤ U then (moebius x.1 : ℝ) else 0| ≤ 1 :=
    if h : (x.1 : ℝ) ≤ U then by
      rw [ite_eq_left h]
      exact_mod_cast abs_moebius_le_one
    else by simp [h]
  have hΛ : |if (x.2 : ℝ) ≤ V then vonMangoldt x.2 else 0| ≤ Real.log V := by
    split_ifs with hx2
    · rw [abs_of_nonneg vonMangoldt_nonneg]
      rcases eq_or_ne x.2 0 with hx0 | hx0
      · simpa [hx0] using hlogV_nn
      · exact vonMangoldt_le_log.trans
          (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx0)) hx2)
    · simpa using hlogV_nn
  exact (mul_le_mul hμ hΛ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- **Simultaneous Support and Magnitude Bounds for Vaughan's Kernels**. -/
theorem vaughan_kernels_support_and_bounds (U : ℕ) {V : ℕ} (hV : 1 ≤ V) (m k : ℕ) :
    (U * V < m → truncMulLog U V m = 0) ∧
      |truncMulLog U V m| ≤ (divisorCount m : ℝ) * Real.log V ∧
      |truncMulLog U V m| ≤ Real.log m ∧ (U < m → truncMoebius U m = 0) ∧
      (m ≤ U → moebiusTailConv U m = 0) ∧ |moebiusTailConv U m| ≤ (divisorCount m : ℝ) ∧
      ((k ≤ V → vonMangoldtTail V k = 0) ∧ 0 ≤ vonMangoldtTail V k ∧
        vonMangoldtTail V k ≤ vonMangoldt k) :=
  ⟨fun hm ↦ (congr_arg (· m) (truncMulLog_eq_typeIKernel U V)).trans
      (typeIKernel_natCast_eq_zero_of_gt (mul_comm U V ▸ hm)),
    abs_truncMulLog_le_divisorCount_mul_log U hV m,
    (congr_arg (fun f : ArithmeticFunction ℝ ↦ |f m|) (truncMulLog_eq_typeIKernel U V)).trans_le
      (abs_typeIKernel_le_log (V : ℝ) (U : ℝ) m),
    fun hm ↦ (truncMoebius_apply U m).trans (ite_eq_right (not_le.mpr hm)),
    fun hm ↦ typeIIKernel_eq_zero_of_le (Nat.cast_le.mpr hm),
    (divisorCount_def m).symm ▸ abs_typeIIKernel_le_divisors_card (U : ℝ) m,
    ⟨fun hk ↦ (vonMangoldtTail_apply V k).trans (ite_eq_right (not_lt.mpr hk)),
      (vonMangoldtTail_apply V k).symm ▸ if h : V < k then by simp [h, vonMangoldt_nonneg]
        else by simp [h],
      (vonMangoldtTail_apply V k).symm ▸ if h : V < k then by simp [h]
        else by simp [h, vonMangoldt_nonneg]⟩⟩

/-! ### 2. Progression Discrepancy Decomposition and Unconditional Type I Equidistribution -/
/-- Low-range (`n ≤ V`) Vaughan progression piece for `progressionSum Λ N q a`. -/
noncomputable def progFourPartZero (V N q : ℕ) (a : ZMod q) : ℝ :=
  progressionSum (truncVonMangoldt V) N q a

/-- Definitional formula for `progFourPartZero`. -/
theorem progFourPartZero_def (V N q : ℕ) (a : ZMod q) :
    progFourPartZero V N q a = progressionSum (truncVonMangoldt V) N q a := rfl

@[simp] theorem progFourPartZero_zero_cutoff (N q : ℕ) (a : ZMod q) :
    progFourPartZero 0 N q a = 0 := by simp [progFourPartZero_def, progressionSum_def]

/-- Unweighted Type I progression piece on `1 ≤ n ≤ N`, `n ≡ a (mod q)`. -/
noncomputable def progFourPartTypeIUnweighted (U V N q : ℕ) (a : ZMod q) : ℝ :=
  progressionSum (vaughanTypeIRight U V) N q a

/-- Definitional formula for `progFourPartTypeIUnweighted`. -/
theorem progFourPartTypeIUnweighted_def (U V N q : ℕ) (a : ZMod q) :
    progFourPartTypeIUnweighted U V N q a = progressionSum (vaughanTypeIRight U V) N q a := rfl

@[simp] theorem progFourPartTypeIUnweighted_zero_left (V N q : ℕ) (a : ZMod q) :
    progFourPartTypeIUnweighted 0 V N q a = 0 := by
  simp [progFourPartTypeIUnweighted_def, progressionSum_def]

/-- Logarithmic Type I progression piece `μ_{≤ U} * log` on `1 ≤ n ≤ N`, `n ≡ a (mod q)`. -/
noncomputable def progFourPartTypeILog (U N q : ℕ) (a : ZMod q) : ℝ :=
  progressionSum (vaughanTypeILog U) N q a

/-- Definitional formula for `progFourPartTypeILog`. -/
theorem progFourPartTypeILog_def (U N q : ℕ) (a : ZMod q) :
    progFourPartTypeILog U N q a = progressionSum (vaughanTypeILog U) N q a := rfl

@[simp] theorem progFourPartTypeILog_zero_cutoff (N q : ℕ) (a : ZMod q) :
    progFourPartTypeILog 0 N q a = 0 := by simp [progFourPartTypeILog_def, progressionSum_def]

/-- Bilinear Type II progression piece `(μ_{> U} * ζ) * Λ_{> V}` on `1 ≤ n ≤ N`, `n ≡ a (mod q)`. -/
noncomputable def progFourPartTypeII (U V N q : ℕ) (a : ZMod q) : ℝ :=
  progressionSum (vaughanTypeII U V) N q a

/-- Definitional formula for `progFourPartTypeII`. -/
theorem progFourPartTypeII_def (U V N q : ℕ) (a : ZMod q) :
    progFourPartTypeII U V N q a = progressionSum (vaughanTypeII U V) N q a := rfl

@[simp] theorem progFourPartTypeII_zero_bound (U V q : ℕ) (a : ZMod q) :
    progFourPartTypeII U V 0 q a = 0 := by rw [progFourPartTypeII_def, progressionSum_zero_bound]

/-- **Exact Four-Part Progression Decomposition of `Λ`**. -/
theorem progressionSum_vonMangoldt_eq_four_part (U V N q : ℕ) (a : ZMod q) :
    progressionSum vonMangoldt N q a = progFourPartZero V N q a +
      progFourPartTypeIUnweighted U V N q a + progFourPartTypeILog U N q a +
      progFourPartTypeII U V N q a := by
  have hpt : ∀ n : ℕ, vonMangoldt n = ((truncVonMangoldt V n + vaughanTypeIRight U V n) +
      vaughanTypeILog U n) + vaughanTypeII U V n := fun n ↦ by
    simpa [add_apply, add_assoc] using
      congr_arg (fun f : ArithmeticFunction ℝ ↦ f n) (vonMangoldt_eq_nat_four_part U V)
  rw [progressionSum_congr (fun n _ _ ↦ hpt n), progressionSum_add, progressionSum_add,
    progressionSum_add, ← progFourPartZero_def, ← progFourPartTypeIUnweighted_def,
    ← progFourPartTypeILog_def, ← progFourPartTypeII_def]

/-- Coprime-centered arithmetic-progression discrepancy `Δ(f; N, q, a)`. -/
noncomputable def coprimeProgDiscrepancy (f : ℕ → ℝ) (N q : ℕ) [NeZero q] (a : ZMod q) : ℝ :=
  progressionSum f N q a - coprimeAvg q (progressionSum f N q)

/-- Definitional formula for `coprimeProgDiscrepancy`. -/
theorem coprimeProgDiscrepancy_def (f : ℕ → ℝ) (N q : ℕ) [NeZero q] (a : ZMod q) :
    coprimeProgDiscrepancy f N q a = progressionSum f N q a - coprimeAvg q (progressionSum f N q) :=
  rfl

@[simp] theorem coprimeProgDiscrepancy_zero_func (N q : ℕ) [NeZero q] (a : ZMod q) :
    coprimeProgDiscrepancy (0 : ℕ → ℝ) N q a = 0 := by
  rw [coprimeProgDiscrepancy_def, progressionSum_zero_func,
    show progressionSum (0 : ℕ → ℝ) N q = 0 from funext (progressionSum_zero_func N q),
    coprimeAvg_zero, sub_zero]

/-- Explicit Euler-totient coprime-sum representation of `coprimeProgDiscrepancy`. -/
theorem coprimeProgDiscrepancy_eq_sub_totient_inv_sum (f : ℕ → ℝ) (N q : ℕ) [NeZero q]
    (a : ZMod q) : coprimeProgDiscrepancy f N q a = progressionSum f N q a -
      (q.totient : ℝ)⁻¹ * ∑ n ∈ (Icc 1 N).filter (·.Coprime q), f n := by
  rw [coprimeProgDiscrepancy_def, coprimeAvg_progressionSum_eq]

private lemma coprimeProgDiscrepancy_add (f g : ℕ → ℝ) (N q : ℕ) [NeZero q] (a : ZMod q) :
    coprimeProgDiscrepancy (fun n ↦ f n + g n) N q a =
      coprimeProgDiscrepancy f N q a + coprimeProgDiscrepancy g N q a := by
  rw [coprimeProgDiscrepancy_def, coprimeProgDiscrepancy_def, coprimeProgDiscrepancy_def,
    progressionSum_add, coprimeAvg_def, coprimeAvg_def, coprimeAvg_def,
    show (∑ u : (ZMod q)ˣ, progressionSum (fun n ↦ f n + g n) N q (u : ZMod q)) =
      (∑ u : (ZMod q)ˣ, progressionSum f N q (u : ZMod q)) +
        ∑ u : (ZMod q)ˣ, progressionSum g N q (u : ZMod q) by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun u _ ↦ progressionSum_add f g N q (u : ZMod q)]
  ring

private lemma coprimeProgDiscrepancy_neg (f : ℕ → ℝ) (N q : ℕ) [NeZero q] (a : ZMod q) :
    coprimeProgDiscrepancy (fun n ↦ -f n) N q a = -coprimeProgDiscrepancy f N q a := by
  rw [coprimeProgDiscrepancy_def, coprimeProgDiscrepancy_def, progressionSum_neg, coprimeAvg_def,
    coprimeAvg_def, show (∑ u : (ZMod q)ˣ, progressionSum (fun n ↦ -f n) N q (u : ZMod q)) =
      -∑ u : (ZMod q)ˣ, progressionSum f N q (u : ZMod q) by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun u _ ↦ progressionSum_neg f N q (u : ZMod q)]
  ring

/-- Four-part decomposition of `coprimeProgDiscrepancy ArithmeticFunction.vonMangoldt`. -/
theorem coprimeProgDiscrepancy_vonMangoldt_eq_four_part (U V N q : ℕ) [NeZero q] (a : ZMod q) :
    coprimeProgDiscrepancy vonMangoldt N q a = coprimeProgDiscrepancy (truncVonMangoldt V) N q a +
      coprimeProgDiscrepancy (vaughanTypeIRight U V) N q a +
      coprimeProgDiscrepancy (vaughanTypeILog U) N q a +
      coprimeProgDiscrepancy (vaughanTypeII U V) N q a := by
  have hfn : (vonMangoldt : ℕ → ℝ) = fun n ↦ ((truncVonMangoldt V n + vaughanTypeIRight U V n) +
      vaughanTypeILog U n) + vaughanTypeII U V n := funext fun n ↦ by
    simpa [add_apply, add_assoc] using
      congr_arg (fun f : ArithmeticFunction ℝ ↦ f n) (vonMangoldt_eq_nat_four_part U V)
  rw [hfn, coprimeProgDiscrepancy_add, coprimeProgDiscrepancy_add, coprimeProgDiscrepancy_add]

private lemma truncVonMangoldt_nonneg (V n : ℕ) : 0 ≤ truncVonMangoldt V n :=
  (truncVonMangoldt_apply V n).symm ▸ if h : n ≤ V then by simp [h, vonMangoldt_nonneg]
    else by simp [h]

private lemma sum_Icc_truncVonMangoldt_le (V N : ℕ) :
    ∑ n ∈ Icc 1 N, truncVonMangoldt V n ≤ mangoldtEnergyL1 V := by
  rw [mangoldtEnergyL1_def, show ∑ n ∈ Icc 1 N, truncVonMangoldt V n =
      ∑ n ∈ (Icc 1 N).filter (· ≤ V), vonMangoldt n by
    rw [sum_filter]
    exact sum_congr rfl fun n _ ↦ truncVonMangoldt_apply V n]
  exact sum_le_sum_of_subset_of_nonneg (fun n hn ↦ mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,
    (mem_filter.mp hn).2⟩) (fun _ _ _ ↦ vonMangoldt_nonneg)

private lemma progressionSum_truncVonMangoldt_le (V N q : ℕ) (a : ZMod q) :
    progressionSum (truncVonMangoldt V) N q a ≤ mangoldtEnergyL1 V := by
  rw [progressionSum_def]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun n _ _ ↦ truncVonMangoldt_nonneg V n)).trans (sum_Icc_truncVonMangoldt_le V N)

/-- Low-range discrepancy bound `|coprimeProgDiscrepancy (truncVonMangoldt V) N q a| ≤ ψ(V)`. -/
theorem abs_coprimeProgDiscrepancy_zero_le (V N q : ℕ) [NeZero q] (a : ZMod q) :
    |coprimeProgDiscrepancy (truncVonMangoldt V) N q a| ≤ mangoldtEnergyL1 V := by
  rw [coprimeProgDiscrepancy_def]
  refine abs_sub_coprimeAvg_le q (progressionSum (truncVonMangoldt V) N q) a fun u ↦ ?_
  have h1 := progressionSum_nonneg (N := N) (q := q) (a := a) fun n _ _ ↦
    truncVonMangoldt_nonneg V n
  have h2 := progressionSum_nonneg (N := N) (q := q) (a := (u : ZMod q)) fun n _ _ ↦
    truncVonMangoldt_nonneg V n
  exact abs_le.mpr ⟨by linarith [progressionSum_truncVonMangoldt_le V N q (u : ZMod q)],
    by linarith [progressionSum_truncVonMangoldt_le V N q a]⟩

private lemma sum_Icc_abs_truncMulLog_le (U V : ℕ) :
    ∑ m ∈ Icc 1 (U * V), |truncMulLog U V m| ≤ (U : ℝ) * mangoldtEnergyL1 V := by
  refine ((sum_le_sum (g := fun m ↦ ∑ d ∈ m.divisors,
      |truncMoebius U d * truncVonMangoldt V (m / d)|) fun m _ ↦ ?_).trans_eq
    (sum_Icc_sum_divisors_eq (U * V) fun m d ↦
      |truncMoebius U d * truncVonMangoldt V (m / d)|)).trans ?_
  · rw [truncMulLog_def, ArithmeticFunction.mul_apply]
    exact (abs_sum_le_sum_abs _ _).trans_eq
      (Nat.sum_divisorsAntidiagonal fun d k ↦ |truncMoebius U d * truncVonMangoldt V k|)
  · refine (sum_le_sum (g := fun d ↦ if d ≤ U then mangoldtEnergyL1 V else 0)
        fun d hd ↦ ?_).trans ?_
    · split_ifs with hdU
      · refine (sum_le_sum (g := fun k ↦ truncVonMangoldt V k) fun k _ ↦ ?_).trans
          (sum_Icc_truncVonMangoldt_le V ((U * V) / d))
        rw [Nat.mul_div_right k (mem_Icc.mp hd).1, abs_mul, truncMoebius_apply, ite_eq_left hdU,
          abs_of_nonneg (truncVonMangoldt_nonneg V k)]
        have hμ : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        exact (mul_le_mul_of_nonneg_right hμ (truncVonMangoldt_nonneg V k)).trans_eq (one_mul _)
      · exact le_of_eq (sum_eq_zero fun _ _ ↦ by
          rw [truncMoebius_apply, ite_eq_right hdU, zero_mul, abs_zero])
    · rw [← sum_filter]
      refine (sum_le_sum_of_subset_of_nonneg (fun d hd ↦ mem_Icc.mpr
        ⟨(mem_Icc.mp (mem_filter.mp hd).1).1, (mem_filter.mp hd).2⟩)
        (fun _ _ _ ↦ mangoldtEnergyL1_nonneg V)).trans_eq ?_
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- Unconditional bound on the unweighted Type I progression discrepancy for `IsUnit a`. -/
theorem abs_coprimeProgDiscrepancy_typeIUnweighted_le (U V N q : ℕ) [NeZero q] {a : ZMod q}
    (ha : IsUnit a) :
    |coprimeProgDiscrepancy (vaughanTypeIRight U V) N q a| ≤ (U : ℝ) * mangoldtEnergyL1 V := by
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hsupp : ∀ m : ℕ, U * V < m → truncMulLog U V m = 0 := fun m hm ↦
    (congr_arg (· m) (truncMulLog_eq_typeIKernel U V)).trans
      (typeIKernel_natCast_eq_zero_of_gt (mul_comm U V ▸ hm))
  rw [show (vaughanTypeIRight U V : ℕ → ℝ) = fun n ↦
      -((truncMulLog U V * (zeta : ArithmeticFunction ℝ)) n) from
      funext fun n ↦ by rw [vaughanTypeIRight_def, neg_apply],
    coprimeProgDiscrepancy_neg, abs_neg, coprimeProgDiscrepancy_def]
  refine (abs_sub_coprimeAvg_le q _ a fun u ↦ ?_).trans ((sum_le_sum_of_subset_of_nonneg
    (filter_subset (·.Coprime q) (Icc 1 (U * V))) (fun _ _ _ ↦ abs_nonneg _)).trans
    (sum_Icc_abs_truncMulLog_le U V))
  have ha' := progressionSum_mul_zeta_eq_typeIUnweightedProg (Nat.cast_nonneg N) ha hsupp
  have hu' := progressionSum_mul_zeta_eq_typeIUnweightedProg (Nat.cast_nonneg N) u.isUnit hsupp
  rw [Nat.floor_natCast N] at ha' hu'
  rw [ha', hu']
  exact abs_typeIUnweightedProg_sub_le (truncMulLog U V) (N : ℝ) (U * V) q a (u : ZMod q) hq1

/-- Unconditional modulus-uniform bound on the logarithmic Type I progression discrepancy. -/
theorem abs_coprimeProgDiscrepancy_typeILog_le (U : ℕ) {N : ℕ} (hN : 2 ≤ N) (q : ℕ) [NeZero q]
    {a : ZMod q} (ha : IsUnit a) :
    |coprimeProgDiscrepancy (vaughanTypeILog U) N q a| ≤ 2 * (U : ℝ) * Real.log N := by
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hsupp : ∀ m : ℕ, U < m → truncMoebius U m = 0 := fun m hm ↦
    (truncMoebius_apply U m).trans (ite_eq_right (not_le.mpr hm))
  rw [coprimeProgDiscrepancy_def]
  refine abs_sub_coprimeAvg_le q (progressionSum (vaughanTypeILog U) N q) a fun u ↦ ?_
  have ha' := progressionSum_mul_log_eq_typeILogProg (Nat.cast_nonneg N) ha hsupp
  have hu' := progressionSum_mul_log_eq_typeILogProg (Nat.cast_nonneg N) u.isUnit hsupp
  rw [Nat.floor_natCast N, ← vaughanTypeILog_def] at ha' hu'
  rw [ha', hu', typeILogProg_def, typeILogProg_def, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg
    (filter_subset (·.Coprime q) (Icc 1 U)) (fun _ _ _ ↦ abs_nonneg _)).trans
    ((sum_le_sum (g := fun _ ↦ 2 * Real.log N) fun m hm ↦ ?_).trans_eq ?_))
  · rw [← mul_sub, abs_mul, truncMoebius_apply, ite_eq_left (mem_Icc.mp hm).2]
    have hμ : |(moebius m : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    have hmax_le : max ((N : ℝ) / m) 1 ≤ N := max_le (div_le_self (Nat.cast_nonneg N)
      (Nat.one_le_cast.mpr (mem_Icc.mp hm).1)) (by exact_mod_cast (show 1 ≤ N by omega))
    have hlog_sub := (abs_logProgressionSum_sub_le_two_mul_log_max ((N : ℝ) / m) q
      ((m : ZMod q)⁻¹ * a) ((m : ZMod q)⁻¹ * (u : ZMod q)) hq1
      (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg m))).trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_le) zero_le_two)
    exact (mul_le_mul hμ hlog_sub (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    ring

/-- **Master Unconditional Coprime Type I Progression Reduction Theorem**. -/
theorem abs_coprimeProgDiscrepancy_vonMangoldt_sub_typeII_le {U V N : ℕ} (hU : 1 ≤ U)
    (hV : 1 ≤ V) (hN : 2 ≤ N) (q : ℕ) [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    |coprimeProgDiscrepancy vonMangoldt N q a - coprimeProgDiscrepancy (vaughanTypeII U V) N q a| ≤
      (V : ℝ) * Real.log V + (U : ℝ) * V * (1 + Real.log U) * Real.log V +
        2 * (U : ℝ) * Real.log N := by
  rw [show coprimeProgDiscrepancy vonMangoldt N q a -
        coprimeProgDiscrepancy (vaughanTypeII U V) N q a =
      (coprimeProgDiscrepancy (truncVonMangoldt V) N q a +
        coprimeProgDiscrepancy (vaughanTypeIRight U V) N q a) +
        coprimeProgDiscrepancy (vaughanTypeILog U) N q a by
    rw [coprimeProgDiscrepancy_vonMangoldt_eq_four_part U V N q a]
    ring]
  have h0 := (abs_coprimeProgDiscrepancy_zero_le V N q a).trans (mangoldtEnergyL1_le_mul_log hV)
  have hI1 := (abs_coprimeProgDiscrepancy_typeIUnweighted_le U V N q ha).trans
    (mul_le_mul_of_nonneg_left (mangoldtEnergyL1_le_mul_log hV) (Nat.cast_nonneg U))
  have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg (Nat.one_le_cast.mpr hU)
  have hlogV_nn : 0 ≤ Real.log V := Real.log_nonneg (Nat.one_le_cast.mpr hV)
  have hmul := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 1 + Real.log U)
    (by positivity : 0 ≤ (U : ℝ) * ((V : ℝ) * Real.log V))
  refine (abs_add_le _ _).trans ?_
  linarith [abs_add_le (coprimeProgDiscrepancy (truncVonMangoldt V) N q a)
      (coprimeProgDiscrepancy (vaughanTypeIRight U V) N q a),
    abs_coprimeProgDiscrepancy_typeILog_le U hN q ha,
    show (U : ℝ) * ((V : ℝ) * Real.log V) * (1 + Real.log U) =
      (U : ℝ) * V * (1 + Real.log U) * Real.log V by ring]

/-- **Modulus-Summed Unconditional Type I Reduction Corollary** over `1 ≤ q ≤ Q`. -/
theorem sum_Icc_abs_progDiscrepancy_vonMangoldt_sub_typeII_le {U V N : ℕ} (hU : 1 ≤ U)
    (hV : 1 ≤ V) (hN : 2 ≤ N) (Q : ℕ) (a : (q : ℕ) → ZMod q) (ha : ∀ q ∈ Icc 1 Q, IsUnit (a q)) :
    ∑ q ∈ Icc 1 Q, |(progressionSum vonMangoldt N q (a q) - (q.totient : ℝ)⁻¹ *
          ∑ n ∈ (Icc 1 N).filter (·.Coprime q), vonMangoldt n) -
        (progressionSum (vaughanTypeII U V) N q (a q) - (q.totient : ℝ)⁻¹ *
          ∑ n ∈ (Icc 1 N).filter (·.Coprime q), vaughanTypeII U V n)| ≤
      (Q : ℝ) * ((V : ℝ) * Real.log V + (U : ℝ) * V * (1 + Real.log U) * Real.log V +
        2 * (U : ℝ) * Real.log N) := by
  set E : ℝ := (V : ℝ) * Real.log V + (U : ℝ) * V * (1 + Real.log U) * Real.log V +
    2 * (U : ℝ) * Real.log N
  refine (sum_le_sum (g := fun _ ↦ E) fun q hq ↦ ?_).trans_eq ?_
  · have hq_ne : q ≠ 0 := Nat.pos_iff_ne_zero.mp (mem_Icc.mp hq).1
    rw [← @coprimeProgDiscrepancy_eq_sub_totient_inv_sum vonMangoldt N q ⟨hq_ne⟩ (a q),
      ← @coprimeProgDiscrepancy_eq_sub_totient_inv_sum (vaughanTypeII U V) N q ⟨hq_ne⟩ (a q)]
    exact @abs_coprimeProgDiscrepancy_vonMangoldt_sub_typeII_le U V N hU hV hN q ⟨hq_ne⟩
      (a q) (ha q hq)
  · rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-! ### 3. Dirichlet-Character Four-Part Decomposition and Prime-Power Defect Bridge -/
/-- Character-twisted von Mangoldt sum `ψ(N, χ) = ∑_{1 ≤ n ≤ N} Λ(n) χ(n)`. -/
noncomputable def charMangoldtSum (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod q)

/-- Definitional formula for `charMangoldtSum`. -/
theorem charMangoldtSum_def (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charMangoldtSum N χ = ∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod q) := rfl

@[simp] theorem charMangoldtSum_zero {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charMangoldtSum 0 χ = 0 := by simp [charMangoldtSum_def]

/-- Low-range (`n ≤ V`) Vaughan piece of `charMangoldtSum N χ`. -/
noncomputable def charVaughanZero (V N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Icc 1 N, (truncVonMangoldt V n : ℂ) * χ (n : ZMod q)

/-- Definitional formula for `charVaughanZero`. -/
theorem charVaughanZero_def (V N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charVaughanZero V N χ = ∑ n ∈ Icc 1 N, (truncVonMangoldt V n : ℂ) * χ (n : ZMod q) := rfl

/-- Unweighted Type I piece `-∑_{n ≤ N} ((truncMulLog U V * ζ) n) χ(n)` of `charMangoldtSum`. -/
noncomputable def charVaughanTypeIUnweighted (U V N : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Icc 1 N, (vaughanTypeIRight U V n : ℂ) * χ (n : ZMod q)

/-- Definitional formula for `charVaughanTypeIUnweighted`. -/
theorem charVaughanTypeIUnweighted_def (U V N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charVaughanTypeIUnweighted U V N χ =
      ∑ n ∈ Icc 1 N, (vaughanTypeIRight U V n : ℂ) * χ (n : ZMod q) := rfl

/-- Logarithmic Type I piece `∑_{n ≤ N} ((truncMoebius U * log) n) χ(n)` of `charMangoldtSum`. -/
noncomputable def charVaughanTypeILog (U N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Icc 1 N, (vaughanTypeILog U n : ℂ) * χ (n : ZMod q)

/-- Definitional formula for `charVaughanTypeILog`. -/
theorem charVaughanTypeILog_def (U N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charVaughanTypeILog U N χ = ∑ n ∈ Icc 1 N, (vaughanTypeILog U n : ℂ) * χ (n : ZMod q) := rfl

/-- Bilinear Type II piece `∑_{n ≤ N} (vaughanTypeII U V n) χ(n)` of `charMangoldtSum`. -/
noncomputable def charVaughanTypeII (U V N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Icc 1 N, (vaughanTypeII U V n : ℂ) * χ (n : ZMod q)

/-- Definitional formula for `charVaughanTypeII`. -/
theorem charVaughanTypeII_def (U V N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charVaughanTypeII U V N χ = ∑ n ∈ Icc 1 N, (vaughanTypeII U V n : ℂ) * χ (n : ZMod q) := rfl

/-- **Exact Four-Part Dirichlet-Character Vaughan Identity**. -/
theorem charMangoldtSum_eq_four_part (U V N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charMangoldtSum N χ = charVaughanZero V N χ + charVaughanTypeIUnweighted U V N χ +
      charVaughanTypeILog U N χ + charVaughanTypeII U V N χ := by
  rw [charMangoldtSum_def, charVaughanZero_def, charVaughanTypeIUnweighted_def,
    charVaughanTypeILog_def, charVaughanTypeII_def, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  have h4 := congr_arg (fun f : ArithmeticFunction ℝ ↦ f n) (vonMangoldt_eq_nat_four_part U V)
  simp only [add_apply] at h4
  rw [h4]
  push_cast
  ring

/-- Sharp L¹ and `V log V` upper bounds on `‖charVaughanZero V N χ‖` for `1 ≤ V`. -/
theorem norm_charVaughanZero_le {V : ℕ} (hV : 1 ≤ V) (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖charVaughanZero V N χ‖ ≤ mangoldtEnergyL1 V ∧
      ‖charVaughanZero V N χ‖ ≤ (V : ℝ) * Real.log V := by
  have h1 : ‖charVaughanZero V N χ‖ ≤ mangoldtEnergyL1 V := by
    rw [charVaughanZero_def]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun n ↦ truncVonMangoldt V n)
      fun n _ ↦ ?_).trans (sum_Icc_truncVonMangoldt_le V N))
    have hnn := truncVonMangoldt_nonneg V n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact (mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ (n : ZMod q)) hnn).trans_eq
      (mul_one _)
  exact ⟨h1, h1.trans (mangoldtEnergyL1_le_mul_log hV)⟩

/-- **Primitive-Character Conductor Reduction** for `charMangoldtSum`. -/
theorem norm_charMangoldtSum_sub_primitiveCharacter_le {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ‖charMangoldtSum N χ - charMangoldtSum N χ.primitiveCharacter‖ ≤ coprimeMangoldtDefect q N ∧
      ‖charMangoldtSum N χ - charMangoldtSum N χ.primitiveCharacter‖ ≤
        Real.log q * ((Nat.log 2 N : ℝ) + 1) := by
  rw [show charMangoldtSum N χ - charMangoldtSum N χ.primitiveCharacter = ∑ n ∈ Icc 1 N,
        (vonMangoldt n : ℂ) * ((DirichletCharacter.changeLevel χ.conductor_dvd_level
          χ.primitiveCharacter) (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor)) by
    rw [DirichletCharacter.changeLevel_primitiveCharacter, charMangoldtSum_def, charMangoldtSum_def,
      ← sum_sub_distrib]
    exact sum_congr rfl fun n _ ↦ (mul_sub _ _ _).symm]
  exact ⟨norm_sum_vonMangoldt_changeLevel_sub_le_defect hq χ.conductor_dvd_level
      χ.primitiveCharacter N,
    norm_sum_vonMangoldt_changeLevel_sub_le hq χ.conductor_dvd_level χ.primitiveCharacter N⟩

/-- **Combined Primitive Three-Part Reduction** for `charMangoldtSum`. -/
theorem norm_charMangoldtSum_sub_primitive_three_part_le {q V : ℕ} (hq : 1 ≤ q) (hV : 1 ≤ V)
    (U N : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖charMangoldtSum N χ - (charVaughanTypeIUnweighted U V N χ.primitiveCharacter +
        charVaughanTypeILog U N χ.primitiveCharacter +
        charVaughanTypeII U V N χ.primitiveCharacter)‖ ≤
      (V : ℝ) * Real.log V + Real.log q * ((Nat.log 2 N : ℝ) + 1) := by
  rw [show charMangoldtSum N χ - (charVaughanTypeIUnweighted U V N χ.primitiveCharacter +
        charVaughanTypeILog U N χ.primitiveCharacter +
        charVaughanTypeII U V N χ.primitiveCharacter) = charVaughanZero V N χ.primitiveCharacter +
      (charMangoldtSum N χ - charMangoldtSum N χ.primitiveCharacter) by
    rw [charMangoldtSum_eq_four_part U V N χ.primitiveCharacter]
    ring]
  exact (norm_add_le _ _).trans (add_le_add (norm_charVaughanZero_le hV N χ.primitiveCharacter).2
    (norm_charMangoldtSum_sub_primitiveCharacter_le hq χ N).2)

/-! ### 4. Vaughan's (1977) Master Minor-Arc Exponential Sum Theorem -/
/-- Prime exponential sum `S(α; N) = ∑_{1 ≤ n ≤ N} Λ(n) e(n α)`. -/
noncomputable def mangoldtPhaseSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * addPhase ((n : ℝ) * α)

/-- Definitional formula for `mangoldtPhaseSum`. -/
theorem mangoldtPhaseSum_def (N : ℕ) (α : ℝ) :
    mangoldtPhaseSum N α = ∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * addPhase ((n : ℝ) * α) := rfl

@[simp] theorem mangoldtPhaseSum_zero_left (α : ℝ) : mangoldtPhaseSum 0 α = 0 := by
  simp [mangoldtPhaseSum_def]

/-- Bilinear Type II phase piece `∑_{U < m ≤ N} ∑_{V < k ≤ N / m} b_U(m) Λ(k) e(m k α)`. -/
noncomputable def phaseVaughanTypeII (U V N : ℕ) (α : ℝ) : ℂ := ∑ m ∈ Ioc U N, ∑ k ∈ Ioc V (N / m),
  (moebiusTailConv U m : ℂ) * (vonMangoldt k : ℂ) * addPhase (((m * k : ℕ) : ℝ) * α)

/-- Definitional formula for `phaseVaughanTypeII`. -/
theorem phaseVaughanTypeII_def (U V N : ℕ) (α : ℝ) : phaseVaughanTypeII U V N α =
    ∑ m ∈ Ioc U N, ∑ k ∈ Ioc V (N / m),
      (moebiusTailConv U m : ℂ) * (vonMangoldt k : ℂ) * addPhase (((m * k : ℕ) : ℝ) * α) := rfl

/-- Hyperbolic bilinear phase shell `∑_{M₀ < m ≤ M₀ + M} ∑_{K₀ < k ≤ N / m} α_m β_k e(m k θ)`. -/
noncomputable def hypBilinearPhaseSum (α_seq β_seq : ℕ → ℂ) (M₀ M K₀ N : ℕ) (θ : ℝ) : ℂ :=
  ∑ m ∈ Ioc M₀ (M₀ + M), ∑ k ∈ Ioc K₀ (N / m), α_seq m * β_seq k * addPhase (((m * k : ℕ) : ℝ) * θ)

/-- Definitional formula for `hypBilinearPhaseSum`. -/
theorem hypBilinearPhaseSum_def (α_seq β_seq : ℕ → ℂ) (M₀ M K₀ N : ℕ) (θ : ℝ) :
    hypBilinearPhaseSum α_seq β_seq M₀ M K₀ N θ = ∑ m ∈ Ioc M₀ (M₀ + M),
      ∑ k ∈ Ioc K₀ (N / m), α_seq m * β_seq k * addPhase (((m * k : ℕ) : ℝ) * θ) := rfl

@[simp] theorem hypBilinearPhaseSum_zero_width (α_seq β_seq : ℕ → ℂ) (M₀ K₀ N : ℕ) (θ : ℝ) :
    hypBilinearPhaseSum α_seq β_seq M₀ 0 K₀ N θ = 0 := by simp [hypBilinearPhaseSum_def]

private lemma norm_sq_eq_re_mul_star_local (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq]

/-- **Hyperbolic Inner Mean-Square Dispersion Lemma (Vaughan 1977)**. -/
theorem sum_Ioc_norm_hypInnerPhaseSum_sq_le (β_seq : ℕ → ℂ) {M₀ : ℕ} (hM₀ : 1 ≤ M₀)
    (M K₀ K N : ℕ) (hK : N / M₀ ≤ K₀ + K) (θ : ℝ) :
    ∑ m ∈ Ioc M₀ (M₀ + M), ‖∑ k ∈ Ioc K₀ (N / m), β_seq k * addPhase (((m * k : ℕ) : ℝ) * θ)‖ ^ 2 ≤
      (∑ k ∈ Ioc K₀ (N / M₀), ‖β_seq k‖ ^ 2) *
        ((M : ℝ) + 2 * ∑ h ∈ Icc 1 K, minorArcCap (M : ℝ) ((h : ℝ) * θ)) := by
  set IM : Finset ℕ := Ioc M₀ (M₀ + M)
  set IK : Finset ℕ := Ioc K₀ (N / M₀)
  set B : ℕ → ℕ → ℕ := fun k₁ k₂ ↦ min (M₀ + M) (min (N / k₁) (N / k₂))
  have hinner_ext : ∀ m ∈ IM, (∑ k ∈ Ioc K₀ (N / m), β_seq k * addPhase (((m * k : ℕ) : ℝ) * θ)) =
      ∑ k ∈ IK, (if m ≤ N / k then β_seq k * addPhase (((m * k : ℕ) : ℝ) * θ) else 0) :=
    fun m hm ↦ by
      have hm_gt : M₀ < m := (mem_Ioc.mp hm).1
      have hm_pos : 0 < m := by omega
      rw [← sum_filter]
      refine sum_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
      simp only [IK, mem_Ioc, mem_filter]
      exact ⟨fun ⟨hk1, hk2⟩ ↦ ⟨⟨hk1, hk2.trans (Nat.div_le_div_left hm_gt.le hM₀)⟩,
          (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr
            ((Nat.mul_comm m k).trans_le ((Nat.le_div_iff_mul_le hm_pos).mp hk2))⟩,
        fun ⟨⟨hk1, _⟩, hmk⟩ ↦ ⟨hk1, (Nat.le_div_iff_mul_le hm_pos).mpr
          ((Nat.mul_comm k m).trans_le ((Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hmk))⟩⟩
  let capD : ℕ → ℕ → ℝ := fun k₁ k₂ ↦
    if k₂ = k₁ then (M : ℝ) else minorArcCap (M : ℝ) (((max k₁ k₂ - min k₁ k₂ : ℕ) : ℝ) * θ)
  have hlin_cap : ∀ (A : ℕ) (x : ℝ), A ≤ M₀ + M → ‖linearPhaseSum M₀ A x‖ ≤ minorArcCap (M : ℝ) x :=
    fun A x hA ↦ by
      by_cases hle : M₀ ≤ A
      · have h2 : (A : ℝ) ≤ (M₀ : ℝ) + M := by exact_mod_cast hA
        exact (norm_linearPhaseSum_le_minorArcCap hle x).trans
          (minorArcCap_mono_left (by linarith) x)
      · rw [linearPhaseSum_eq_zero_of_le (by omega), norm_zero]
        exact minorArcCap_nonneg (Nat.cast_nonneg M) x
  have hcap_le : ∀ k₁ k₂ : ℕ,
      ‖linearPhaseSum M₀ (B k₁ k₂) (((k₁ : ℝ) - k₂) * θ)‖ ≤ capD k₁ k₂ := fun k₁ k₂ ↦ by
    dsimp only [capD]
    rcases lt_trichotomy k₂ k₁ with hlt | rfl | hgt
    · rw [ite_eq_right hlt.ne, max_eq_left hlt.le, min_eq_right hlt.le, ← Nat.cast_sub hlt.le]
      exact hlin_cap _ _ (min_le_left _ _)
    · rw [ite_eq_left rfl]
      have hmin : B k₂ k₂ ≤ M₀ + M := min_le_left _ _
      exact (norm_linearPhaseSum_le_natSub M₀ (B k₂ k₂) _).trans
        (by exact_mod_cast (by omega : B k₂ k₂ - M₀ ≤ M))
    · rw [ite_eq_right hgt.ne', max_eq_right hgt.le, min_eq_left hgt.le, Nat.cast_sub hgt.le,
        show ((k₂ : ℝ) - k₁) * θ = -(((k₁ : ℝ) - k₂) * θ) by ring]
      simpa only [minorArcCap_def, distInt_neg] using
        hlin_cap _ (((k₁ : ℝ) - k₂) * θ) (min_le_left _ _)
  have hto_cap : 2 * ∑ m ∈ IM,
        ‖∑ k ∈ Ioc K₀ (N / m), β_seq k * addPhase (((m * k : ℕ) : ℝ) * θ)‖ ^ 2 ≤
      ∑ k₁ ∈ IK, ∑ k₂ ∈ IK, (‖β_seq k₁‖ ^ 2 + ‖β_seq k₂‖ ^ 2) * capD k₁ k₂ := by
    have hm_eq : ∀ m ∈ IM, ‖∑ k ∈ Ioc K₀ (N / m), β_seq k * addPhase (((m * k : ℕ) : ℝ) * θ)‖ ^ 2 =
        (∑ k₁ ∈ IK, ∑ k₂ ∈ IK, if m ≤ N / k₁ ∧ m ≤ N / k₂ then
          β_seq k₁ * star (β_seq k₂) * addPhase ((m : ℝ) * (((k₁ : ℝ) - k₂) * θ))
          else 0).re := fun m hm ↦ by
      rw [hinner_ext m hm, norm_sq_eq_re_mul_star_local, star_sum, sum_mul]
      congr 1
      refine sum_congr rfl fun k₁ _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun k₂ _ ↦ ?_
      by_cases h1 : m ≤ N / k₁
      · by_cases h2 : m ≤ N / k₂
        · simp only [h1, h2, and_self, ↓reduceIte, star_mul', star_addPhase]
          rw [mul_mul_mul_comm, ← addPhase_add]
          congr 2
          push_cast
          ring
        · simp [h1, h2]
      · simp [h1]
    rw [sum_congr rfl hm_eq, ← Complex.re_sum,
      show (∑ x ∈ IM, ∑ k₁ ∈ IK, ∑ k₂ ∈ IK, if x ≤ N / k₁ ∧ x ≤ N / k₂ then
            β_seq k₁ * star (β_seq k₂) * addPhase ((x : ℝ) * (((k₁ : ℝ) - k₂) * θ)) else 0) =
          ∑ k₁ ∈ IK, ∑ k₂ ∈ IK, β_seq k₁ * star (β_seq k₂) *
            ∑ m ∈ Ioc M₀ (B k₁ k₂), addPhase ((m : ℝ) * (((k₁ : ℝ) - k₂) * θ)) by
        rw [sum_comm]
        refine sum_congr rfl fun k₁ _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun k₂ _ ↦ ?_
        rw [← sum_filter, mul_sum]
        refine sum_congr (Finset.ext fun m ↦ ?_) fun _ _ ↦ rfl
        simp only [IM, B, mem_filter, mem_Ioc, le_min_iff, and_assoc]]
    refine (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
      (sum_le_sum fun k₁ _ ↦ (norm_sum_le _ _).trans (sum_le_sum fun k₂ _ ↦ le_rfl))))
      zero_le_two).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun k₁ _ ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun k₂ _ ↦ ?_
    rw [norm_mul, norm_mul, norm_star, ← linearPhaseSum_def, ← mul_assoc]
    have hab : 2 * (‖β_seq k₁‖ * ‖β_seq k₂‖) ≤ ‖β_seq k₁‖ ^ 2 + ‖β_seq k₂‖ ^ 2 := by
      nlinarith [sq_nonneg (‖β_seq k₁‖ - ‖β_seq k₂‖)]
    exact mul_le_mul hab (hcap_le k₁ k₂) (norm_nonneg _) (by positivity)
  have hsymm_sum : ∑ k₁ ∈ IK, ∑ k₂ ∈ IK, (‖β_seq k₁‖ ^ 2 + ‖β_seq k₂‖ ^ 2) * capD k₁ k₂ =
      2 * ∑ k₁ ∈ IK, ‖β_seq k₁‖ ^ 2 * ∑ k₂ ∈ IK, capD k₁ k₂ := by
    simp_rw [add_mul, sum_add_distrib, ← mul_sum]
    rw [two_mul, add_right_inj, sum_comm]
    refine sum_congr rfl fun k₂ _ ↦ ?_
    rw [← mul_sum]
    congr 1
    refine sum_congr rfl fun k₁ _ ↦ ?_
    dsimp only [capD]
    simp [eq_comm, max_comm, min_comm]
  set C_cap : ℝ := ∑ h ∈ Icc 1 K, minorArcCap (M : ℝ) ((h : ℝ) * θ)
  have himg_le : ∀ (S : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f S → (∀ x ∈ S, 1 ≤ f x ∧ f x ≤ K) →
      ∑ x ∈ S, minorArcCap (M : ℝ) ((f x : ℝ) * θ) ≤ C_cap := fun S f hinj hmem ↦ by
    rw [← sum_image (f := fun h : ℕ ↦ minorArcCap (M : ℝ) ((h : ℝ) * θ)) hinj]
    exact sum_le_sum_of_subset_of_nonneg (fun h hh ↦ by
      rcases mem_image.mp hh with ⟨x, hx, rfl⟩
      exact mem_Icc.mpr (hmem x hx)) fun _ _ _ ↦ minorArcCap_nonneg (Nat.cast_nonneg M) _
  have hinner_cap : ∀ k₁ ∈ IK, ∑ k₂ ∈ IK, capD k₁ k₂ ≤ (M : ℝ) + 2 * C_cap := fun k₁ hk₁ ↦ by
    have hk₁_lo := (mem_Ioc.mp hk₁).1
    have hk₁_hi : k₁ ≤ K₀ + K := (mem_Ioc.mp hk₁).2.trans hK
    have hpt : ∀ k₂ ∈ IK, capD k₁ k₂ = (if k₂ = k₁ then (M : ℝ) else 0) +
        (if k₂ < k₁ then minorArcCap (M : ℝ) (((k₁ - k₂ : ℕ) : ℝ) * θ) else 0) +
        if k₁ < k₂ then minorArcCap (M : ℝ) (((k₂ - k₁ : ℕ) : ℝ) * θ) else 0 := fun k₂ _ ↦ by
      dsimp only [capD]
      rcases lt_trichotomy k₂ k₁ with hlt | rfl | hgt
      · simp [hlt, hlt.ne, not_lt.mpr hlt.le, max_eq_left hlt.le, min_eq_right hlt.le]
      · simp
      · simp [hgt, hgt.ne', not_lt.mpr hgt.le, max_eq_right hgt.le, min_eq_left hgt.le]
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
      ← sum_filter]
    have hd : ∑ k₂ ∈ IK.filter (· = k₁), (M : ℝ) ≤ M := (sum_le_sum_of_subset_of_nonneg (t := {k₁})
      (fun k₂ hk₂ ↦ mem_singleton.mpr (mem_filter.mp hk₂).2) fun _ _ _ ↦ Nat.cast_nonneg M).trans_eq
      (sum_singleton _ _)
    have hlt1 := himg_le (IK.filter (· < k₁)) (k₁ - ·) (fun a ha b hb (hab : k₁ - a = k₁ - b) ↦ by
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      omega) fun k₂ hk₂ ↦ by
      have := (mem_Ioc.mp (mem_filter.mp hk₂).1).1
      have := (mem_filter.mp hk₂).2
      exact ⟨by omega, by omega⟩
    have hlt2 := himg_le (IK.filter (k₁ < ·)) (· - k₁) (fun a ha b hb (hab : a - k₁ = b - k₁) ↦ by
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      omega) fun k₂ hk₂ ↦ by
      have : k₂ ≤ K₀ + K := (mem_Ioc.mp (mem_filter.mp hk₂).1).2.trans hK
      have := (mem_filter.mp hk₂).2
      exact ⟨by omega, by omega⟩
    linarith
  have hsum_cap : ∑ k₁ ∈ IK, ‖β_seq k₁‖ ^ 2 * ∑ k₂ ∈ IK, capD k₁ k₂ ≤
      (∑ k ∈ IK, ‖β_seq k‖ ^ 2) * ((M : ℝ) + 2 * C_cap) := by
    rw [sum_mul]
    exact sum_le_sum fun k₁ hk₁ ↦ mul_le_mul_of_nonneg_left (hinner_cap k₁ hk₁) (sq_nonneg _)
  linarith [hto_cap, hsymm_sum]

/-- **Vaughan's Hyperbolic Cauchy–Schwarz Bound (`minorArcCap` Form)**. -/
theorem norm_hypBilinearPhaseSum_sq_le_minorArcCap (α_seq β_seq : ℕ → ℂ) {M₀ : ℕ}
    (hM₀ : 1 ≤ M₀) (M K₀ K N : ℕ) (hK : N / M₀ ≤ K₀ + K) (θ : ℝ) :
    ‖hypBilinearPhaseSum α_seq β_seq M₀ M K₀ N θ‖ ^ 2 ≤
      (∑ m ∈ Ioc M₀ (M₀ + M), ‖α_seq m‖ ^ 2) * (∑ k ∈ Ioc K₀ (N / M₀), ‖β_seq k‖ ^ 2) *
        ((M : ℝ) + 2 * ∑ h ∈ Icc 1 K, minorArcCap (M : ℝ) ((h : ℝ) * θ)) := by
  set IM : Finset ℕ := Ioc M₀ (M₀ + M)
  set F : ℕ → ℂ := fun m ↦ ∑ k ∈ Ioc K₀ (N / m), β_seq k * addPhase (((m * k : ℕ) : ℝ) * θ)
  rw [show hypBilinearPhaseSum α_seq β_seq M₀ M K₀ N θ = ∑ m ∈ IM, α_seq m * F m by
    rw [hypBilinearPhaseSum_def]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring, mul_assoc]
  have htri : ‖∑ m ∈ IM, α_seq m * F m‖ ≤ ∑ m ∈ IM, ‖α_seq m‖ * ‖F m‖ :=
    (norm_sum_le _ _).trans_eq (sum_congr rfl fun m _ ↦ norm_mul _ _)
  exact ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (sum_mul_sq_le_sq_mul_sq IM (fun m ↦ ‖α_seq m‖) (fun m ↦ ‖F m‖))).trans
    (mul_le_mul_of_nonneg_left (sum_Ioc_norm_hypInnerPhaseSum_sq_le β_seq hM₀ M K₀ K N hK θ)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **Vaughan's (1977) Hyperbolic Minor-Arc Bilinear Inequality**. -/
theorem norm_hypBilinearPhaseSum_sq_le_of_rat_approx (α_seq β_seq : ℕ → ℂ) {M₀ : ℕ}
    (hM₀ : 1 ≤ M₀) (M K₀ K N : ℕ) (hK : N / M₀ ≤ K₀ + K) {a q : ℕ} {θ : ℝ} (hq : 2 ≤ q)
    (hcop : Nat.Coprime a q) (hθ : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖hypBilinearPhaseSum α_seq β_seq M₀ M K₀ N θ‖ ^ 2 ≤
      7 * ((∑ m ∈ Ioc M₀ (M₀ + M), ‖α_seq m‖ ^ 2) * (∑ k ∈ Ioc K₀ (N / M₀), ‖β_seq k‖ ^ 2)) *
        ((M : ℝ) + (M : ℝ) * K / q + K + q) * (1 + Real.log q) := by
  have hq1 : 1 ≤ q := by omega
  have hcop_int : Int.gcd (a : ℤ) q = 1 := by
    rwa [Int.gcd_natCast_natCast, Nat.coprime_iff_gcd_eq_one.mp]
  have h1 := norm_hypBilinearPhaseSum_sq_le_minorArcCap α_seq β_seq hM₀ M K₀ K N hK θ
  have h2 := sum_Icc_minorArcCap_le (M := K) hq1 (Nat.cast_nonneg M) hcop_int (by simpa using hθ)
  set P : ℝ := (∑ m ∈ Ioc M₀ (M₀ + M), ‖α_seq m‖ ^ 2) * ∑ k ∈ Ioc K₀ (N / M₀), ‖β_seq k‖ ^ 2
  have hP_nn : 0 ≤ P := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hbase : ‖hypBilinearPhaseSum α_seq β_seq M₀ M K₀ N θ‖ ^ 2 ≤
      P * ((M : ℝ) + 2 * ((K / q + 1 : ℕ) : ℝ) * (3 * (M : ℝ) + (q : ℝ) * (1 + Real.log q))) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) hP_nn)
  have hq_pos : (0 : ℝ) < q := by positivity
  have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.mpr hq1)
  have hdiv_le : ((K / q + 1 : ℕ) : ℝ) ≤ (K : ℝ) / q + 1 := by
    have hle : ((K / q : ℕ) : ℝ) ≤ (K : ℝ) / q :=
      (le_div_iff₀ hq_pos).mpr (by exact_mod_cast Nat.div_mul_le_self K q)
    push_cast
    linarith
  have hfactor : (M : ℝ) + 2 * ((K / q + 1 : ℕ) : ℝ) * (3 * (M : ℝ) + (q : ℝ) * (1 + Real.log q)) ≤
      7 * ((M : ℝ) + (M : ℝ) * K / q + K + q) * (1 + Real.log q) := by
    have hstep1 := mul_le_mul_of_nonneg_right (by linarith : 2 * ((K / q + 1 : ℕ) : ℝ) ≤
        2 * ((K : ℝ) / q + 1)) (by positivity : 0 ≤ 3 * (M : ℝ) + (q : ℝ) * (1 + Real.log q))
    have hdiff : 0 ≤ 7 * ((M : ℝ) + (M : ℝ) * K / q + K + q) * (1 + Real.log q) -
        ((M : ℝ) + 2 * ((K : ℝ) / q + 1) * (3 * (M : ℝ) + (q : ℝ) * (1 + Real.log q))) := by
      rw [show 7 * ((M : ℝ) + (M : ℝ) * K / q + K + q) * (1 + Real.log q) -
            ((M : ℝ) + 2 * ((K : ℝ) / q + 1) * (3 * (M : ℝ) + (q : ℝ) * (1 + Real.log q))) =
          7 * ((M : ℝ) * Real.log q) + (M : ℝ) * K / q + 7 * (((M : ℝ) * K / q) * Real.log q) +
            5 * ((K : ℝ) + q) + 5 * (((K : ℝ) + q) * Real.log q) by
        field_simp [hq_pos.ne']
        ring]
      positivity
    linarith
  refine (hbase.trans (mul_le_mul_of_nonneg_left hfactor hP_nn)).trans_eq ?_
  dsimp only [P]
  ring

private lemma sum_hyperbolicRegion_eq_sum_Ioc {β : Type*} [AddCommMonoid β] (U V N : ℕ)
    (F : ℕ → ℕ → β) :
    ∑ p ∈ hyperbolicRegion U V N, F p.1 p.2 = ∑ m ∈ Ioc U N, ∑ k ∈ Ioc V (N / m), F m k := by
  rw [hyperbolicRegion_def, sum_filter, Finset.sum_product]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le U) (mem_Ioc.mp hm).1
  rw [← sum_filter]
  refine sum_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
  simp only [mem_filter, mem_Ioc]
  exact ⟨fun ⟨⟨hk1, _⟩, hmk⟩ ↦ ⟨hk1, (Nat.le_div_iff_mul_le hm_pos).mpr
      ((Nat.mul_comm k m).trans_le hmk)⟩, fun ⟨hk1, hk2⟩ ↦ ⟨⟨hk1, hk2.trans (Nat.div_le_self N m)⟩,
      (Nat.mul_comm m k).trans_le ((Nat.le_div_iff_mul_le hm_pos).mp hk2)⟩⟩

/-- **Exact Four-Part Vaughan Split of `mangoldtPhaseSum N α`**. -/
theorem mangoldtPhaseSum_eq_four_part (U V N : ℕ) (α : ℝ) :
    mangoldtPhaseSum N α = sumTypeZero (V : ℝ) N (fun n ↦ addPhase ((n : ℝ) * α)) -
      sumTypeIConv (V : ℝ) (U : ℝ) N (fun n ↦ addPhase ((n : ℝ) * α)) +
      sumTypeILog (U : ℝ) N (fun n ↦ addPhase ((n : ℝ) * α)) + phaseVaughanTypeII U V N α := by
  let w : ℕ → ℂ := fun n ↦ addPhase ((n : ℝ) * α)
  rw [mangoldtPhaseSum_def, show (∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * w n) =
      ∑ n ∈ Icc 1 N, w n * (vonMangoldt n : ℂ) from sum_congr rfl fun _ _ ↦ mul_comm _ _,
    sum_Icc_vonMangoldt_mul_complex_eq_four_part (Nat.cast_nonneg V) (Nat.cast_nonneg U) N w,
    show sumTypeII (V : ℝ) (U : ℝ) N w = phaseVaughanTypeII U V N α by
      rw [sumTypeII_eq_sum_filter, Nat.floor_natCast, Nat.floor_natCast, phaseVaughanTypeII_def,
        ← sum_hyperbolicRegion_eq_sum_Ioc U V N, hyperbolicRegion_def, sum_filter, sum_filter,
        Finset.sum_product, Finset.sum_product, sum_comm]
      refine sum_congr rfl fun m _ ↦ sum_congr rfl fun k _ ↦ ?_
      simp only [Nat.mul_comm k m]
      split_ifs
      · dsimp only [w]
        rw [Complex.real_smul, ← moebiusTailConv_def]
        push_cast
        ring
      · rfl]
  ring

private lemma norm_sumTypeZero_phase_le {V : ℕ} (hV : 1 ≤ V) (N : ℕ) (α : ℝ) :
    ‖sumTypeZero (V : ℝ) N (fun n ↦ addPhase ((n : ℝ) * α))‖ ≤ (V : ℝ) * Real.log V := by
  rw [sumTypeZero_def, Nat.floor_natCast]
  refine (norm_sum_le _ _).trans ((?h1 : _ ≤ mangoldtEnergyL1 V).trans
    (mangoldtEnergyL1_le_mul_log hV))
  rw [mangoldtEnergyL1_def]
  refine (sum_le_sum (g := fun n ↦ vonMangoldt n) fun n _ ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (min_le_right N V))
      (fun _ _ _ ↦ vonMangoldt_nonneg))
  rw [Complex.real_smul, norm_mul, norm_addPhase, mul_one, Complex.norm_real,
    Real.norm_of_nonneg vonMangoldt_nonneg]

/-- Unweighted Type I minor-arc phase-sum bound under `|α - a / q| ≤ 1 / q^2`. -/
theorem norm_sumTypeIConv_phase_le_of_rat_approx {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (N : ℕ) {a q : ℕ} {α : ℝ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖sumTypeIConv (V : ℝ) (U : ℝ) N (fun n ↦ addPhase ((n : ℝ) * α))‖ ≤
      Real.log ((U * V : ℕ) : ℝ) * ((9 * (N : ℝ) / q) * (1 + Real.log ((U * V : ℕ) : ℝ)) +
        (((U * V : ℕ) : ℝ) + 5 * q) * (1 + Real.log q)) := by
  have hcop_int : Int.gcd (a : ℤ) q = 1 := by
    rwa [Int.gcd_natCast_natCast, Nat.coprime_iff_gcd_eq_one.mp]
  have hUV : 1 ≤ U * V := Nat.mul_pos hU hV
  have hlogUV_nn : 0 ≤ Real.log ((U * V : ℕ) : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hUV)
  rw [sumTypeIConv_def, show ⌊(V : ℝ) * (U : ℝ)⌋₊ = U * V by
    rw [← Nat.cast_mul, Nat.floor_natCast, mul_comm]]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum (g := fun m : ℕ ↦
    Real.log ((U * V : ℕ) : ℝ) * minorArcCap ((N : ℝ) / m) ((m : ℝ) * α)) fun m hm ↦ ?_) ?_)
  · rcases mem_Icc.mp hm with ⟨hm1, hm2⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show (∑ k ∈ Icc 1 (N / m), addPhase (((m * k : ℕ) : ℝ) * α)) =
          linearPhaseSum 0 (N / m) ((m : ℝ) * α) by
        rw [linearPhaseSum_def, ← Icc_add_one_left_eq_Ioc, zero_add]
        refine sum_congr rfl fun k _ ↦ ?_
        congr 1
        push_cast
        ring]
    have hdiv : ((N / m : ℕ) : ℝ) - (0 : ℕ) ≤ (N : ℝ) / m := by
      simp only [Nat.cast_zero, sub_zero]
      exact (le_div_iff₀ hm_pos).mpr (by exact_mod_cast Nat.div_mul_le_self N m)
    exact mul_le_mul ((abs_typeIKernel_le_log (V : ℝ) (U : ℝ) m).trans
        (Real.log_le_log hm_pos (Nat.cast_le.mpr hm2)))
      ((norm_linearPhaseSum_le_minorArcCap (Nat.zero_le _) _).trans (minorArcCap_mono_left hdiv _))
      (norm_nonneg _) hlogUV_nn
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_Icc_minorArcCap_div_le hq hUV (Nat.cast_nonneg N) hcop_int (by simpa using hα)) hlogUV_nn

/-- Logarithmic Type I minor-arc phase-sum bound under `|α - a / q| ≤ 1 / q^2`. -/
theorem norm_sumTypeILog_phase_le_of_rat_approx {U N : ℕ} (hU : 1 ≤ U) (hN : 1 ≤ N)
    {a q : ℕ} {α : ℝ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖sumTypeILog (U : ℝ) N (fun n ↦ addPhase ((n : ℝ) * α))‖ ≤
      Real.log N * ((9 * (N : ℝ) / q) * (1 + Real.log U) +
        ((U : ℝ) + 5 * q) * (1 + Real.log q)) := by
  have hcop_int : Int.gcd (a : ℤ) q = 1 := by
    rwa [Int.gcd_natCast_natCast, Nat.coprime_iff_gcd_eq_one.mp]
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  rw [sumTypeILog_def, Nat.floor_natCast]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum (g := fun m : ℕ ↦ Real.log N *
    minorArcCap ((N : ℝ) / m) ((m : ℝ) * α)) fun m hm ↦ ?_) ?_)
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (mem_Icc.mp hm).1
    rw [Complex.real_smul, norm_mul,
      show (∑ k ∈ Icc 1 (N / m), Real.log k • addPhase (((m * k : ℕ) : ℝ) * α)) =
          logPhaseSum 0 (N / m) ((m : ℝ) * α) by
        rw [logPhaseSum_def, ← Icc_add_one_left_eq_Ioc, zero_add]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [Complex.real_smul]
        congr 2
        push_cast
        ring]
    have hμ : ‖((moebius m : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast abs_moebius_le_one
    have hlog_ph : ‖logPhaseSum 0 (N / m) ((m : ℝ) * α)‖ ≤
        Real.log N * minorArcCap ((N : ℝ) / m) ((m : ℝ) * α) := by
      rcases eq_or_ne (N / m) 0 with h0 | hne
      · rw [h0, logPhaseSum_self, norm_zero]
        exact mul_nonneg hlogN_nn (minorArcCap_nonneg (div_nonneg (Nat.cast_nonneg N) hm_pos.le) _)
      · have hdiv_pos : 1 ≤ N / m := Nat.pos_of_ne_zero hne
        have hdiv : ((N / m : ℕ) : ℝ) - (0 : ℕ) ≤ (N : ℝ) / m := by
          simp only [Nat.cast_zero, sub_zero]
          exact (le_div_iff₀ hm_pos).mpr (by exact_mod_cast Nat.div_mul_le_self N m)
        exact (norm_logPhaseSum_le_minorArcCap (Nat.zero_le _) hdiv_pos _).trans
          (mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr hdiv_pos)
            (Nat.cast_le.mpr (Nat.div_le_self N m))) (minorArcCap_mono_left hdiv _)
            (minorArcCap_nonneg (by simp) _) hlogN_nn)
    exact (mul_le_mul hμ hlog_ph (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_Icc_minorArcCap_div_le hq hU (Nat.cast_nonneg N) hcop_int (by simpa using hα)) hlogN_nn

/-- **Dyadic Hyperbolic Minor-Arc Bound on Vaughan's Type II Sum**. -/
theorem norm_phaseVaughanTypeII_le_of_rat_approx {U V N : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hN : 2 ≤ N) {a q : ℕ} {α : ℝ} (hq : 2 ≤ q) (hcop : Nat.Coprime a q)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖phaseVaughanTypeII U V N α‖ ≤ 9 * ((Nat.log 2 N : ℝ) + 1) * (1 + Real.log (2 * N : ℕ)) ^ 2 *
      Real.sqrt ((N : ℝ) * ((N : ℝ) / U + (N : ℝ) / V + (N : ℝ) / q + q) * (1 + Real.log q)) := by
  let α_seq : ℕ → ℂ := fun m ↦ (moebiusTailConv U m : ℂ)
  let β_seq : ℕ → ℂ := fun k ↦ (vonMangoldt k : ℂ)
  have hdyadic : phaseVaughanTypeII U V N α = ∑ j ∈ range (Nat.log 2 N + 1),
      hypBilinearPhaseSum α_seq β_seq (dyadicScale U j) (dyadicScale U j) V N α := by
    let F : ℕ → ℕ → ℂ := fun m k ↦ α_seq m * β_seq k * addPhase (((m * k : ℕ) : ℝ) * α)
    rw [phaseVaughanTypeII_def, ← sum_hyperbolicRegion_eq_sum_Ioc U V N F,
      sum_hyperbolicRegion_eq_sum_dyadicShell hU V N F]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [dyadicShell_eq_Ioc_dyadicScale, two_mul, hypBilinearPhaseSum_def]
  set S_rad : ℝ := (N : ℝ) * ((N : ℝ) / U + (N : ℝ) / V + (N : ℝ) / q + q) * (1 + Real.log q)
  have hlogq_nn : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hlog2N_nn : 0 ≤ Real.log (2 * N : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * N by omega))
  have hS_nn : 0 ≤ S_rad := by positivity
  set R_sh : ℝ := 9 * (1 + Real.log (2 * N : ℕ)) ^ 2 * Real.sqrt S_rad
  have hR_nn : 0 ≤ R_sh := by positivity
  have hper_j : ∀ j ∈ range (Nat.log 2 N + 1),
      ‖hypBilinearPhaseSum α_seq β_seq (dyadicScale U j) (dyadicScale U j) V N α‖ ≤ R_sh :=
    fun j _ ↦ by
      set M_j : ℕ := dyadicScale U j
      have hMj_pos : 1 ≤ M_j := dyadicScale_pos hU j
      by_cases hact : V < N / M_j
      · set K_j : ℕ := N / M_j
        have hKj_pos : 1 ≤ K_j := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hact.le
        have hMK_le : M_j * K_j ≤ N := dyadicScale_mul_div_le U j N
        have hMjV_lt : M_j * V < N := (Nat.mul_lt_mul_of_pos_left hact hMj_pos).trans_le hMK_le
        have hMj_le_NV : (M_j : ℝ) ≤ (N : ℝ) / V :=
          (le_div_iff₀ (Nat.cast_pos.mpr hV)).mpr (by exact_mod_cast hMjV_lt.le)
        have hMj_le_N : M_j ≤ N := (Nat.le_mul_of_pos_right M_j hV).trans hMjV_lt.le
        have hU_le_Mj : U ≤ M_j := (show U * 2 ^ j = M_j from (dyadicScale_def U j).symm) ▸
          Nat.le_mul_of_pos_right U (Nat.pow_pos two_pos)
        have hKj_le_NU : (K_j : ℝ) ≤ (N : ℝ) / U :=
          (Nat.cast_le.mpr (Nat.div_le_div_left hU_le_Mj hU)).trans
            ((le_div_iff₀ (Nat.cast_pos.mpr hU)).mpr (by exact_mod_cast Nat.div_mul_le_self N U))
        have hMKq_le : (M_j : ℝ) * K_j / q ≤ (N : ℝ) / q :=
          div_le_div_of_nonneg_right (by exact_mod_cast hMK_le) (Nat.cast_nonneg q)
        have hhyp := norm_hypBilinearPhaseSum_sq_le_of_rat_approx α_seq β_seq hMj_pos M_j V K_j N
          (Nat.le_add_left K_j V) hq hcop hα
        have hL2_α : ∑ m ∈ Ioc M_j (M_j + M_j), ‖α_seq m‖ ^ 2 ≤
            2 * (M_j : ℝ) * (1 + Real.log (2 * N : ℕ)) ^ 3 := by
          rw [← two_mul]
          simp_rw [show ∀ m : ℕ, ‖α_seq m‖ ^ 2 = (moebiusTailConv U m) ^ 2 from fun m ↦ by
            simp [α_seq, Complex.norm_real, sq_abs]]
          have h1 := sum_Ioc_sq_le_of_abs_le_divisorCount (b := moebiusTailConv U) hMj_pos
            fun m _ ↦ (divisorCount_def m).symm ▸ abs_typeIIKernel_le_divisors_card (U : ℝ) m
          have hlog_mono : Real.log (2 * M_j : ℕ) ≤ Real.log (2 * N : ℕ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 hMj_le_N)
          have hlog2M : 0 ≤ Real.log (2 * M_j : ℕ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * M_j))
          exact h1.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by positivity))
        have hL2_β : ∑ k ∈ Ioc V K_j, ‖β_seq k‖ ^ 2 ≤
            (Real.log 4 + 4) * (K_j : ℝ) * (1 + Real.log (2 * N : ℕ)) := by
          simp_rw [show ∀ k : ℕ, ‖β_seq k‖ ^ 2 = (vonMangoldt k) ^ 2 from
            fun k ↦ by simp [β_seq, Complex.norm_real, sq_abs]]
          have h1 : ∑ k ∈ Ioc V K_j, (vonMangoldt k) ^ 2 ≤ mangoldtEnergyL2 K_j := by
            rw [mangoldtEnergyL2_def]
            exact sum_le_sum_of_subset_of_nonneg (fun k hk ↦ mem_Icc.mpr
              ⟨lt_of_le_of_lt (Nat.zero_le V) (mem_Ioc.mp hk).1, (mem_Ioc.mp hk).2⟩)
              fun _ _ _ ↦ sq_nonneg _
          have hK2N : K_j ≤ 2 * N := (Nat.div_le_self N M_j).trans (by omega)
          exact (h1.trans (mangoldtEnergyL2_le hKj_pos)).trans (mul_le_mul_of_nonneg_left
            (by linarith [Real.log_le_log (Nat.cast_pos.mpr hKj_pos) (Nat.cast_le.mpr hK2N)])
            (by positivity))
        have hconst : 14 * (Real.log 4 + 4) ≤ 81 := by
          have h4 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
            norm_num
          linarith [Real.log_two_lt_d9]
        have hprod_L2 : 7 * ((∑ m ∈ Ioc M_j (M_j + M_j), ‖α_seq m‖ ^ 2) *
            (∑ k ∈ Ioc V K_j, ‖β_seq k‖ ^ 2)) ≤ 81 * (N : ℝ) * (1 + Real.log (2 * N : ℕ)) ^ 4 := by
          have hm := mul_le_mul hL2_α hL2_β (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (by positivity)
          have hMK_R : (M_j : ℝ) * K_j ≤ N := by exact_mod_cast hMK_le
          have hstep1 : 7 * ((2 * (M_j : ℝ) * (1 + Real.log (2 * N : ℕ)) ^ 3) *
                ((Real.log 4 + 4) * (K_j : ℝ) * (1 + Real.log (2 * N : ℕ)))) =
              14 * (Real.log 4 + 4) * ((M_j : ℝ) * K_j) * (1 + Real.log (2 * N : ℕ)) ^ 4 := by ring
          have hstep2 := mul_le_mul hconst hMK_R (by positivity) (by norm_num)
          nlinarith [pow_nonneg (by linarith : 0 ≤ 1 + Real.log (2 * N : ℕ)) 4]
        refine (abs_le_of_sq_le_sq' ?_ hR_nn).2
        rw [show R_sh ^ 2 = 81 * (1 + Real.log (2 * N : ℕ)) ^ 4 * S_rad by
          dsimp only [R_sh]
          rw [mul_pow, mul_pow, Real.sq_sqrt hS_nn]
          ring]
        have hcomb := mul_le_mul hprod_L2 (mul_le_mul_of_nonneg_right
          (by linarith : (M_j : ℝ) + (M_j : ℝ) * K_j / q + K_j + q ≤
            (N : ℝ) / U + (N : ℝ) / V + (N : ℝ) / q + q)
          (by linarith : 0 ≤ 1 + Real.log q)) (by positivity) (by positivity)
        rw [← mul_assoc] at hcomb
        refine hhyp.trans (hcomb.trans_eq ?_)
        dsimp only [S_rad]
        ring
      · rw [show hypBilinearPhaseSum α_seq β_seq M_j M_j V N α = 0 by
            rw [hypBilinearPhaseSum_def]
            refine sum_eq_zero fun m hm ↦ ?_
            rw [Ioc_eq_empty (not_lt.mpr ((Nat.div_le_div_left (mem_Ioc.mp hm).1.le hMj_pos).trans
              (not_lt.mp hact))), sum_empty], norm_zero]
        exact hR_nn
  rw [hdyadic]
  refine (norm_sum_le _ _).trans ((sum_le_sum hper_j).trans_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  dsimp only [R_sh, S_rad]
  ring

/-- **Vaughan's (1977) Master Minor-Arc Bound for `‖mangoldtPhaseSum N α‖`**. -/
theorem norm_mangoldtPhaseSum_le_vaughan_minor_arc {U V N : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hN : 2 ≤ N) {a q : ℕ} {α : ℝ} (hq : 2 ≤ q) (hcop : Nat.Coprime a q)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) : ‖mangoldtPhaseSum N α‖ ≤ (V : ℝ) * Real.log V +
      Real.log ((U * V : ℕ) : ℝ) * ((9 * (N : ℝ) / q) * (1 + Real.log ((U * V : ℕ) : ℝ)) +
        (((U * V : ℕ) : ℝ) + 5 * q) * (1 + Real.log q)) +
      Real.log N * ((9 * (N : ℝ) / q) * (1 + Real.log U) + ((U : ℝ) + 5 * q) * (1 + Real.log q)) +
      9 * ((Nat.log 2 N : ℝ) + 1) * (1 + Real.log (2 * N : ℕ)) ^ 2 *
        Real.sqrt ((N : ℝ) * ((N : ℝ) / U + (N : ℝ) / V + (N : ℝ) / q + q) *
          (1 + Real.log q)) := by
  let w : ℕ → ℂ := fun n ↦ addPhase ((n : ℝ) * α)
  rw [mangoldtPhaseSum_eq_four_part U V N α]
  have h0 := norm_sumTypeZero_phase_le hV N α
  have hI1 := norm_sumTypeIConv_phase_le_of_rat_approx hU hV N (by omega) hcop hα
  have hI2 := norm_sumTypeILog_phase_le_of_rat_approx (N := N) hU (by omega) (by omega) hcop hα
  have hII := norm_phaseVaughanTypeII_le_of_rat_approx hU hV hN hq hcop hα
  have ht1 := norm_add_le
    (sumTypeZero (V : ℝ) N w - sumTypeIConv (V : ℝ) (U : ℝ) N w + sumTypeILog (U : ℝ) N w)
    (phaseVaughanTypeII U V N α)
  have ht2 := norm_add_le (sumTypeZero (V : ℝ) N w - sumTypeIConv (V : ℝ) (U : ℝ) N w)
    (sumTypeILog (U : ℝ) N w)
  have ht3 := norm_sub_le (sumTypeZero (V : ℝ) N w) (sumTypeIConv (V : ℝ) (U : ℝ) N w)
  dsimp only [w] at ht1 ht2 ht3
  linarith

/-! ### 5. $k$-Fold Heath-Brown–Vaughan Identity, Non-Vacuity Witnesses, and Sharpness -/
/-- $j$-th logarithmic resolvent term `(1 - μ_{≤ U} * ζ)^j * μ_{≤ U} * log`. -/
noncomputable def heathBrownLogTerm (U j : ℕ) : ArithmeticFunction ℝ :=
  resolventDefect (U : ℝ) ^ j * truncMoebius U * ArithmeticFunction.log

/-- Definitional formula for `heathBrownLogTerm`. -/
theorem heathBrownLogTerm_def (U j : ℕ) : heathBrownLogTerm U j =
    resolventDefect (U : ℝ) ^ j * truncMoebius U * ArithmeticFunction.log := rfl

@[simp] theorem heathBrownLogTerm_zero_right (U : ℕ) :
    heathBrownLogTerm U 0 = vaughanTypeILog U := by
  rw [heathBrownLogTerm_def, pow_zero, one_mul, vaughanTypeILog_def]

/-- $k$-fold Heath-Brown resolvent remainder `(1 - μ_{≤ U} * ζ)^k * Λ`. -/
noncomputable def heathBrownRemTerm (U k : ℕ) : ArithmeticFunction ℝ :=
  resolventDefect (U : ℝ) ^ k * vonMangoldt

/-- Definitional formula for `heathBrownRemTerm`. -/
theorem heathBrownRemTerm_def (U k : ℕ) :
    heathBrownRemTerm U k = resolventDefect (U : ℝ) ^ k * vonMangoldt := rfl

@[simp] theorem heathBrownRemTerm_zero_right (U : ℕ) : heathBrownRemTerm U 0 = vonMangoldt := by
  rw [heathBrownRemTerm_def, pow_zero, one_mul]

/-- Exact vanishing of `heathBrownRemTerm U k n` for `n ≤ 2 * U ^ k` (`1 ≤ U`, `1 ≤ k`). -/
theorem heathBrownRemTerm_apply_eq_zero_of_le_two_mul_pow {U k n : ℕ} (hU : 1 ≤ U) (hk : 1 ≤ k)
    (hn : n ≤ 2 * U ^ k) : heathBrownRemTerm U k n = 0 := by
  rw [heathBrownRemTerm_def, ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun x hx ↦ ?_
  have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases hx2 : x.2 ≤ 1
  · rcases (show x.2 = 0 ∨ x.2 = 1 by omega) with h0 | h1
    · simp [h0]
    · simp [h1, vonMangoldt_apply_one]
  · rw [resolventDefect_pow_eq_zero_of_le (Nat.one_le_cast.mpr hU) hk
        (by exact_mod_cast (show x.1 ≤ U ^ k by nlinarith)), zero_mul]

private lemma arithmeticFunction_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → ArithmeticFunction ℝ) (n : ℕ) : (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [sum_insert ha, add_apply, ih, sum_insert ha]

/-- **$k$-Fold Heath-Brown–Vaughan Progression Identity** for `progressionSum Λ N q a`. -/
theorem progressionSum_vonMangoldt_eq_kfold (U k N q : ℕ) (a : ZMod q) :
    progressionSum vonMangoldt N q a =
      (∑ j ∈ range k, progressionSum (heathBrownLogTerm U j) N q a) +
        progressionSum (heathBrownRemTerm U k) N q a := by
  have hring := vonMangoldt_eq_heathBrown (U : ℝ) k
  rw [progressionSum_def, progressionSum_def,
    show ∑ j ∈ range k, progressionSum (heathBrownLogTerm U j) N q a =
        ∑ n ∈ (Icc 1 N).filter (fun n : ℕ ↦ (n : ZMod q) = a),
          ∑ j ∈ range k, heathBrownLogTerm U j n by
      simp_rw [progressionSum_def]
      exact sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  have hn := congr_arg (fun f : ArithmeticFunction ℝ ↦ f n) hring
  rwa [add_apply, arithmeticFunction_sum_apply] at hn

/-- Remainder-free $k$-fold progression identity when `N ≤ 2 * U ^ k` (`1 ≤ U`, `1 ≤ k`). -/
theorem progressionSum_vonMangoldt_eq_kfold_of_le {U k N : ℕ} (hU : 1 ≤ U) (hk : 1 ≤ k)
    (hN : N ≤ 2 * U ^ k) (q : ℕ) (a : ZMod q) : progressionSum vonMangoldt N q a =
      ∑ j ∈ range k, progressionSum (heathBrownLogTerm U j) N q a := by
  rw [progressionSum_vonMangoldt_eq_kfold U k N q a,
    show progressionSum (heathBrownRemTerm U k) N q a = 0 by
      rw [progressionSum_def]
      exact sum_eq_zero fun n hn ↦ heathBrownRemTerm_apply_eq_zero_of_le_two_mul_pow hU hk
        ((mem_Icc.mp (mem_filter.mp hn).1).2.trans hN), add_zero]

/-- **$k$-Fold Heath-Brown–Vaughan Exponential-Sum Identity** for `mangoldtPhaseSum N α`. -/
theorem mangoldtPhaseSum_eq_kfold (U k N : ℕ) (α : ℝ) : mangoldtPhaseSum N α =
    (∑ j ∈ range k, ∑ n ∈ Icc 1 N, (heathBrownLogTerm U j n : ℂ) * addPhase ((n : ℝ) * α)) +
      ∑ n ∈ Icc 1 N, (heathBrownRemTerm U k n : ℂ) * addPhase ((n : ℝ) * α) := by
  have hring := vonMangoldt_eq_heathBrown (U : ℝ) k
  rw [mangoldtPhaseSum_def, sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  have hn := congr_arg (fun f : ArithmeticFunction ℝ ↦ f n) hring
  rw [add_apply, arithmeticFunction_sum_apply] at hn
  rw [hn, ← sum_mul, Complex.ofReal_add, Complex.ofReal_sum]
  exact add_mul _ _ _

/-- Remainder-free $k$-fold exponential-sum identity when `N ≤ 2 * U ^ k` (`1 ≤ U`, `1 ≤ k`). -/
theorem mangoldtPhaseSum_eq_kfold_of_le {U k N : ℕ} (hU : 1 ≤ U) (hk : 1 ≤ k)
    (hN : N ≤ 2 * U ^ k) (α : ℝ) : mangoldtPhaseSum N α =
      ∑ j ∈ range k, ∑ n ∈ Icc 1 N, (heathBrownLogTerm U j n : ℂ) * addPhase ((n : ℝ) * α) := by
  rw [mangoldtPhaseSum_eq_kfold U k N α,
    show (∑ n ∈ Icc 1 N, (heathBrownRemTerm U k n : ℂ) * addPhase ((n : ℝ) * α)) = 0 from
      sum_eq_zero fun n hn ↦ by
        rw [heathBrownRemTerm_apply_eq_zero_of_le_two_mul_pow hU hk
          ((mem_Icc.mp hn).2.trans hN), Complex.ofReal_zero, zero_mul], add_zero]

private lemma vaughanTypeII_eq_zero_of_lt_succ_mul {U V n : ℕ} (hn : n < (U + 1) * (V + 1)) :
    vaughanTypeII U V n = 0 := by
  rw [vaughanTypeII_def, ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun x hx ↦ ?_
  have hm := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases hx1 : x.1 ≤ U
  · rw [moebiusTailConv_def, typeIIKernel_eq_zero_of_le (by exact_mod_cast hx1), zero_mul]
  · have hx2 : x.2 ≤ V := by
      by_contra hgt
      have := Nat.mul_le_mul (by omega : U + 1 ≤ x.1) (by omega : V + 1 ≤ x.2)
      omega
    rw [vonMangoldtTail_apply, ite_eq_right (not_lt.mpr hx2), mul_zero]

private lemma vaughanTypeILog_two_eval :
    vaughanTypeILog 2 1 = 0 ∧ vaughanTypeILog 2 2 = Real.log 2 ∧
      vaughanTypeILog 2 4 = Real.log 2 ∧ vaughanTypeILog 2 6 = Real.log 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [vaughanTypeILog_def, truncMoebius_def, moebiusLow_mul_log_apply_of_le (by norm_num),
      vonMangoldt_apply_one]
  · rw [vaughanTypeILog_def, truncMoebius_def, moebiusLow_mul_log_apply_of_le (by norm_num),
      vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  · rw [vaughanTypeILog_def, ArithmeticFunction.mul_apply,
      show (4 : ℕ).divisorsAntidiagonal = {(1, 4), (2, 2), (4, 1)} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [truncMoebius_apply, ArithmeticFunction.log_apply]
    norm_num [moebius_apply_one, moebius_apply_prime Nat.prime_two]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  · rw [vaughanTypeILog_def, ArithmeticFunction.mul_apply,
      show (6 : ℕ).divisorsAntidiagonal = {(1, 6), (2, 3), (3, 2), (6, 1)} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
    simp only [truncMoebius_apply, ArithmeticFunction.log_apply]
    norm_num [moebius_apply_one, moebius_apply_prime Nat.prime_two]
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
    ring

/-- Explicit small-parameter evaluation at `(U, V, N, q, a) = (2, 2, 6, 3, 1)`. -/
theorem progFourPart_eval_two_two_six_three_one :
    progFourPartZero 2 6 3 1 = 0 ∧ progFourPartTypeIUnweighted 2 2 6 3 1 = 0 ∧
      progFourPartTypeILog 2 6 3 1 = Real.log 2 ∧ progFourPartTypeII 2 2 6 3 1 = 0 := by
  have hflt : (Icc 1 6).filter (fun n : ℕ ↦ (n : ZMod 3) = 1) = {1, 4} := by decide
  have hz : progFourPartZero 2 6 3 1 = 0 := by
    rw [progFourPartZero_def, progressionSum_def, hflt]
    simp [truncVonMangoldt_apply]
  have hII : progFourPartTypeII 2 2 6 3 1 = 0 := by
    rw [progFourPartTypeII_def, progressionSum_def, hflt, sum_pair (by decide : (1 : ℕ) ≠ 4),
      vaughanTypeII_eq_zero_of_lt_succ_mul (by decide),
      vaughanTypeII_eq_zero_of_lt_succ_mul (by decide), add_zero]
  have hI2 : progFourPartTypeILog 2 6 3 1 = Real.log 2 := by
    rw [progFourPartTypeILog_def, progressionSum_def, hflt, sum_pair (by decide : (1 : ℕ) ≠ 4),
      vaughanTypeILog_two_eval.1, vaughanTypeILog_two_eval.2.2.1, zero_add]
  have htot := progressionSum_vonMangoldt_eq_four_part 2 2 6 3 1
  rw [progressionSum_vonMangoldt_six_three_one, hz, hI2, hII] at htot
  exact ⟨hz, by linarith, hI2, hII⟩

/-- Explicit small-parameter evaluation at `(U, V, N, q, a) = (2, 2, 6, 3, 2)`. -/
theorem progFourPart_eval_two_two_six_three_two :
    progFourPartZero 2 6 3 2 = Real.log 2 ∧ progFourPartTypeIUnweighted 2 2 6 3 2 = -Real.log 2 ∧
      progFourPartTypeILog 2 6 3 2 = Real.log 2 + Real.log 5 ∧
      progFourPartTypeII 2 2 6 3 2 = 0 := by
  have hflt : (Icc 1 6).filter (fun n : ℕ ↦ (n : ZMod 3) = 2) = {2, 5} := by decide
  have hz : progFourPartZero 2 6 3 2 = Real.log 2 := by
    rw [progFourPartZero_def, progressionSum_def, hflt, sum_pair (by decide : (2 : ℕ) ≠ 5)]
    simp only [truncVonMangoldt_apply, vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  have hII : progFourPartTypeII 2 2 6 3 2 = 0 := by
    rw [progFourPartTypeII_def, progressionSum_def, hflt, sum_pair (by decide : (2 : ℕ) ≠ 5),
      vaughanTypeII_eq_zero_of_lt_succ_mul (by decide),
      vaughanTypeII_eq_zero_of_lt_succ_mul (by decide), add_zero]
  have hI2 : progFourPartTypeILog 2 6 3 2 = Real.log 2 + Real.log 5 := by
    rw [progFourPartTypeILog_def, progressionSum_def, hflt, sum_pair (by decide : (2 : ℕ) ≠ 5),
      vaughanTypeILog_two_eval.2.1, show vaughanTypeILog 2 5 = Real.log 5 by
        rw [vaughanTypeILog_def, ArithmeticFunction.mul_apply,
          show (5 : ℕ).divisorsAntidiagonal = {(1, 5), (5, 1)} by decide, sum_pair (by decide)]
        simp [truncMoebius_apply, ArithmeticFunction.log_apply]]
  have htot := progressionSum_vonMangoldt_eq_four_part 2 2 6 3 2
  rw [progressionSum_vonMangoldt_six_three_two, hz, hI2, hII] at htot
  exact ⟨hz, by linarith, hI2, hII⟩

/-- Non-vanishing Type II progression evaluation `progFourPartTypeII 1 1 6 3 1 = -Real.log 2`. -/
theorem progFourPartTypeII_eval_one_one_six_three_one :
    progFourPartTypeII 1 1 6 3 1 = -Real.log 2 ∧ progFourPartTypeII 1 1 6 3 1 ≠ 0 := by
  have heval : progFourPartTypeII 1 1 6 3 1 = -Real.log 2 := by
    rw [progFourPartTypeII_def, progressionSum_def,
      show (Icc 1 6).filter (fun n : ℕ ↦ (n : ZMod 3) = 1) = {1, 4} by decide,
      sum_pair (by decide : (1 : ℕ) ≠ 4), vaughanTypeII_eq_zero_of_lt_succ_mul (by decide),
      zero_add, vaughanTypeII_def, ArithmeticFunction.mul_apply,
      show (4 : ℕ).divisorsAntidiagonal = {(1, 4), (2, 2), (4, 1)} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_singleton,
      show moebiusTailConv 1 1 = 0 from typeIIKernel_one_of_one_le (by norm_num),
      show moebiusTailConv 1 2 = -1 from
        typeIIKernel_prime_of_gt (by norm_num) Nat.prime_two (by norm_num),
      show vonMangoldtTail 1 1 = 0 by simp [vonMangoldtTail_apply],
      show vonMangoldtTail 1 2 = Real.log 2 by
        simp only [vonMangoldtTail_apply, vonMangoldt_apply_prime Nat.prime_two]
        norm_num]
    ring
  exact ⟨heval, heval ▸ by linarith [Real.log_pos one_lt_two]⟩

/-- Major-arc evaluation at `α = 0`: `mangoldtPhaseSum N 0 = Chebyshev.psi N`. -/
theorem mangoldtPhaseSum_zero_eq_chebyshev_psi (N : ℕ) :
    mangoldtPhaseSum N 0 = (Chebyshev.psi N : ℂ) := by
  rw [mangoldtPhaseSum_def, ← mangoldtEnergyL1_eq_chebyshev_psi, mangoldtEnergyL1_def,
    Complex.ofReal_sum]
  exact sum_congr rfl fun n _ ↦ by rw [mul_zero, addPhase_zero, mul_one]

/-- Linear major-arc lower bound at `α = 0`: for `7 ≤ N`, `N * log 2 ≤ ‖mangoldtPhaseSum N 0‖`. -/
theorem linear_lower_bound_mangoldtPhaseSum_zero {N : ℕ} (hN : 7 ≤ N) :
    (N : ℝ) * Real.log 2 ≤ ‖mangoldtPhaseSum N 0‖ := by
  rw [mangoldtPhaseSum_zero_eq_chebyshev_psi, Complex.norm_real,
    Real.norm_of_nonneg (Chebyshev.psi_nonneg N)]
  exact Chebyshev.psi_ge_of_seven_le hN

/-- First unconditional non-degenerate witness family across custom definitions (`p = 2` scale). -/
theorem nonvacuity_custom_definitions_witness_one :
    truncMoebius 2 2 ≠ 0 ∧ truncVonMangoldt 2 2 ≠ 0 ∧ truncMulLog 2 2 4 ≠ 0 ∧
      vaughanTypeIRight 2 2 2 ≠ 0 ∧ vaughanTypeILog 2 2 ≠ 0 ∧
      coprimeProgDiscrepancy vonMangoldt 6 3 1 ≠ 0 ∧
      charMangoldtSum 2 (1 : DirichletCharacter ℂ 3) ≠ 0 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨?_, ?_, ?_, ?_, vaughanTypeILog_two_eval.2.1 ▸ hl2.ne', ?_, ?_⟩
  · rw [truncMoebius_apply]
    norm_num [moebius_apply_prime Nat.prime_two]
  · rw [truncVonMangoldt_apply, ite_eq_left le_rfl, vonMangoldt_apply_prime Nat.prime_two]
    exact hl2.ne'
  · rw [truncMulLog_eq_typeIKernel, Nat.cast_ofNat, typeIKernel_two_two_four]
    linarith
  · rw [vaughanTypeIRight_def, neg_apply, truncMulLog_eq_typeIKernel, Nat.cast_ofNat,
      typeIKernel_mul_zeta_apply_of_le (by norm_num) (by norm_num),
      vonMangoldt_apply_prime Nat.prime_two]
    exact neg_ne_zero.mpr hl2.ne'
  · rw [coprimeProgDiscrepancy_eq_sub_totient_inv_sum, progressionSum_vonMangoldt_six_three_one,
      show (Icc 1 6).filter (·.Coprime 3) = {1, 2, 4, 5} by decide,
      show Nat.totient 3 = 2 by decide]
    simp only [mem_insert, mem_singleton, not_false_eq_true, sum_insert, Nat.reduceEqDiff, or_self,
      sum_singleton, vonMangoldt_apply_one, vonMangoldt_apply_prime Nat.prime_two]
    rw [show vonMangoldt 4 = Real.log (2 : ℕ) by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, vonMangoldt_apply_pow (by decide),
          vonMangoldt_apply_prime Nat.prime_two],
      vonMangoldt_apply_prime (by norm_num : Nat.Prime 5)]
    push_cast
    intro h0
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 5)]
  · rw [charMangoldtSum_def, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2),
      MulChar.one_apply (by decide : IsUnit ((2 : ℕ) : ZMod 3)), vonMangoldt_apply_one,
      Complex.ofReal_zero, zero_mul, zero_add, mul_one, vonMangoldt_apply_prime Nat.prime_two]
    exact Complex.ofReal_ne_zero.mpr hl2.ne'

/-- Second independent unconditional non-degenerate witness family (`p = 3` and phase/kfold). -/
theorem nonvacuity_custom_definitions_witness_two :
    moebiusTailConv 2 3 ≠ 0 ∧ vonMangoldtTail 2 3 ≠ 0 ∧ mangoldtPhaseSum 7 0 ≠ 0 ∧
      hypBilinearPhaseSum (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 4 0 ≠ 0 ∧
      heathBrownLogTerm 2 1 6 ≠ 0 ∧ heathBrownRemTerm 1 1 4 ≠ 0 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h7 := (mul_pos (by norm_num) hl2).trans_le
    (linear_lower_bound_mangoldtPhaseSum_zero (le_refl 7))
  refine ⟨?_, ?_, norm_ne_zero_iff.mp h7.ne', ?_, ?_, ?_⟩
  · rw [moebiusTailConv_def, Nat.cast_ofNat, typeIIKernel_two_three]
    norm_num
  · rw [vonMangoldtTail_apply, ite_eq_left (by decide : 2 < 3),
      vonMangoldt_apply_prime Nat.prime_three]
    exact (Real.log_pos (by norm_num)).ne'
  · rw [hypBilinearPhaseSum_def]
    simp [show Ioc 1 2 = {2} by decide]
  · rw [heathBrownLogTerm_def, pow_one, resolventDefect_eq_typeIIKernel, mul_assoc,
      ArithmeticFunction.mul_apply,
      show (6 : ℕ).divisorsAntidiagonal = {(1, 6), (2, 3), (3, 2), (6, 1)} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
    dsimp only
    rw [← vaughanTypeILog_def, vaughanTypeILog_two_eval.1, vaughanTypeILog_two_eval.2.1,
      Nat.cast_ofNat, typeIIKernel_eq_zero_of_le (by norm_num : ((1 : ℕ) : ℝ) ≤ 2),
      typeIIKernel_eq_zero_of_le (by norm_num : ((2 : ℕ) : ℝ) ≤ 2), typeIIKernel_two_three]
    linarith
  · rw [heathBrownRemTerm_def, pow_one, resolventDefect_eq_typeIIKernel,
      ArithmeticFunction.mul_apply,
      show (4 : ℕ).divisorsAntidiagonal = {(1, 4), (2, 2), (4, 1)} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    dsimp only
    rw [Nat.cast_one, typeIIKernel_one_of_one_le (by norm_num),
      typeIIKernel_prime_of_gt (by norm_num) Nat.prime_two (by norm_num), vonMangoldt_apply_one,
      vonMangoldt_apply_prime Nat.prime_two]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < (2 : ℕ))]

/-- **Sharpness Counterexample 1 (Major-Arc Breakdown at `α = 0`)**. -/
theorem not_exists_sublinear_mangoldtPhaseSum_at_zero :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ‖mangoldtPhaseSum N 0‖ ≤ C * (N : ℝ) ^ (4 / 5 : ℝ) := by
  rintro ⟨C, hC⟩
  set K : ℕ := max 2 (⌈C / Real.log 2⌉₊ + 1)
  have h32 : 2 ^ 5 ≤ K ^ 5 := Nat.pow_le_pow_left (le_max_left _ _) 5
  have hlo := linear_lower_bound_mangoldtPhaseSum_zero (N := K ^ 5) (by omega)
  have hhi := hC (K ^ 5) (by omega)
  rw [show (((K ^ 5 : ℕ) : ℝ)) ^ (4 / 5 : ℝ) = (K : ℝ) ^ 4 by
    rw [Nat.cast_pow, ← Real.rpow_natCast (K : ℝ) 5, ← Real.rpow_mul (Nat.cast_nonneg K)]
    norm_num] at hhi
  rw [Nat.cast_pow] at hlo
  have h3 : (⌈C / Real.log 2⌉₊ : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast le_max_right 2 _
  have hC_lt : C < (K : ℝ) * Real.log 2 :=
    (div_lt_iff₀ (Real.log_pos one_lt_two)).mp (by linarith [Nat.le_ceil (C / Real.log 2)])
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hmul_lt := mul_lt_mul_of_pos_right hC_lt (pow_pos hK_pos 4)
  linarith [show ((K : ℝ) * Real.log 2) * (K : ℝ) ^ 4 = (K : ℝ) ^ 5 * Real.log 2 by ring]

/-- **Sharpness Counterexample 2 (Non-Unit Residue Class `a = 2 mod 4`)**. -/
theorem nonunit_mod_four_typeI_reduction_counterexample :
    ¬ IsUnit (2 : ZMod 4) ∧ progFourPartTypeILog 2 6 4 2 ≠ typeILogProg (truncMoebius 2) 6 2 4 2 ∧
      ∀ N : ℕ, 2 ≤ N → progressionSum vonMangoldt N 4 2 = Real.log 2 := by
  refine ⟨not_isUnit_two_zmod_four, ?_, fun N hN ↦ ?_⟩
  · have hlhs : progFourPartTypeILog 2 6 4 2 = 2 * Real.log 2 := by
      rw [progFourPartTypeILog_def, progressionSum_def,
        show (Icc 1 6).filter (fun n : ℕ ↦ (n : ZMod 4) = 2) = {2, 6} by decide,
        sum_pair (by decide : (2 : ℕ) ≠ 6), vaughanTypeILog_two_eval.2.1,
        vaughanTypeILog_two_eval.2.2.2]
      ring
    have hrhs : typeILogProg (truncMoebius 2) 6 2 4 2 = 2 * Real.log 2 + Real.log 3 := by
      rw [typeILogProg_def, show (Icc 1 2).filter (·.Coprime 4) = {1} by decide, sum_singleton,
        truncMoebius_apply]
      simp only [Nat.one_le_ofNat, ↓reduceIte, moebius_apply_one, Int.cast_one, one_mul,
        Nat.cast_one, div_one, logProgressionSum_def, ZMod.inv_one]
      rw [show ⌊(6 : ℝ)⌋₊ = 6 by norm_num,
        show (Icc 1 6).filter (fun k : ℕ ↦ (k : ZMod 4) = 2) = {2, 6} by decide,
        sum_pair (by decide : (2 : ℕ) ≠ 6)]
      push_cast
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
      ring
    rw [hlhs, hrhs]
    intro heq
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  · rw [progressionSum_def]
    have hvan : ∀ n ∈ (Icc 1 N).filter (fun n : ℕ ↦ (n : ZMod 4) = 2),
        n ≠ 2 → vonMangoldt n = 0 := fun n hn hne ↦ by
      have hmod : n % 4 = 2 := by
        have hz := congr_arg ZMod.val (mem_filter.mp hn).2
        rwa [ZMod.val_natCast, show (2 : ZMod 4).val = 2 by decide] at hz
      rw [vonMangoldt_eq_zero_iff]
      intro hpp
      rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, _, rfl⟩
      have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.Prime.dvd_of_dvd_pow Nat.prime_two (by omega : 2 ∣ p ^ k))).symm
      subst hp2
      match k with
      | 0 => omega
      | 1 => omega
      | m + 2 =>
        rw [pow_add] at hmod
        omega
    have hmem2 : (2 : ℕ) ∈ (Icc 1 N).filter (fun n : ℕ ↦ (n : ZMod 4) = 2) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hN⟩, rfl⟩
    rw [← add_sum_erase _ _ hmem2,
      sum_eq_zero fun n hn ↦ hvan n (mem_erase.mp hn).2 (mem_erase.mp hn).1, add_zero,
      vonMangoldt_apply_prime Nat.prime_two]
    norm_num

/-- **Sharpness Counterexample 3 (Trivializing Cutoff `U = V = N`)**. -/
theorem cutoff_at_N_typeII_zero_and_typeI_quadratic (N : ℕ) :
    (∀ n : ℕ, n ≤ N ^ 2 → vaughanTypeII N N n = 0) ∧
      (∀ q : ℕ, ∀ a : ZMod q, progFourPartTypeII N N N q a = 0) ∧
      (N.Prime → truncMulLog N N (N ^ 2) = -Real.log N ∧ truncMulLog N N (N ^ 2) ≠ 0) := by
  have hvan : ∀ n : ℕ, n ≤ N ^ 2 → vaughanTypeII N N n = 0 := fun n hn ↦
    vaughanTypeII_eq_zero_of_lt_succ_mul (by nlinarith)
  refine ⟨hvan, fun q a ↦ ?_, fun hNp ↦ ?_⟩
  · rw [progFourPartTypeII_def, progressionSum_def]
    exact sum_eq_zero fun n hn ↦ hvan n (by nlinarith [(mem_Icc.mp (mem_filter.mp hn).1).2])
  · have hN2_gt : N < N ^ 2 := by nlinarith [hNp.two_le]
    have heval : truncMulLog N N (N ^ 2) = -Real.log N := by
      rw [truncMulLog_def, ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal fun d k ↦ truncMoebius N d * truncVonMangoldt N k,
        Nat.divisors_prime_pow hNp 2, sum_map, sum_range_succ, sum_range_succ, sum_range_one]
      simp only [Function.Embedding.coeFn_mk, pow_zero, pow_one, Nat.div_one,
        Nat.div_self (Nat.pow_pos hNp.pos),
        show N ^ 2 / N = N by rw [sq, Nat.mul_div_cancel _ hNp.pos]]
      rw [truncMoebius_apply (n := N ^ 2), ite_eq_right (not_le.mpr hN2_gt), zero_mul, add_zero,
        truncVonMangoldt_apply (n := N ^ 2), ite_eq_right (not_le.mpr hN2_gt), mul_zero, zero_add,
        truncMoebius_apply, ite_eq_left le_rfl, truncVonMangoldt_apply, ite_eq_left le_rfl,
        moebius_apply_prime hNp, vonMangoldt_apply_prime hNp]
      push_cast
      ring
    exact ⟨heval, heval ▸ by linarith [Real.log_pos (Nat.one_lt_cast.mpr hNp.one_lt)]⟩

end NumberTheory.SieveMethods.VaughanMangoldtSplit
