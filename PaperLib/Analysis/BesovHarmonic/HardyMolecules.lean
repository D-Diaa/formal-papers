module

public import PaperLib.Analysis.HarmonicAnalysis.AtomicHardy
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Integral.DistRpow

/-!
# Real-Variable Hardy Molecules and Molecular-to-Atomic Decomposition

Formalizes real-variable `(1, q, ε)`-molecules (`MeasureTheory.IsHardyMolecule`), the
Taibleson–Weiss molecular-to-atomic decomposition into `MeasureTheory.MemAtomicHardy`, the
inclusion of zero-mean Schwartz functions as `(1, q, ε)`-molecules (and hence into atomic Hardy
spaces), and a concrete non-degenerate molecule witness on `(ℝ, volume)`.

All results are proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.IsHardyMolecule`, `isHardyMolecule_def`, `isHardyMolecule_iff`,
  `IsHardyMolecule.{integrable,integral_eq_zero,congr_ae,mono_const,const_smul,neg}`,
  `IsHardyMolecule.{mono_exponent,eLpNorm_one_restrict_ball_le,eLpNorm_one_restrict_annulus_le}`,
  `isHardyMolecule_zero`, `IsBallHardyAtom.isHardyMolecule`.
* `MeasureTheory.hardyMoleculeAtomicConst`, `hardyMoleculeAtomicConst_def`,
  `hardyMoleculeAtomicConst_pos`, `IsHardyMolecule.{memAtomicHardy,eAtomicHardyNorm_le}`,
  `exists_eAtomicHardyNorm_le_of_isHardyMolecule`.
* `SchwartzMap.exists_isHardyMolecule_of_integral_eq_zero`,
  `SchwartzMap.memAtomicHardy_of_integral_eq_zero`.
* `MeasureTheory.gaussianOddMolecule`, `gaussianOddMolecule_def`,
  `isHardyMolecule_gaussianOddMolecule`, `not_isBallHardyAtom_gaussianOddMolecule`,
  `memAtomicHardy_gaussianOddMolecule`, `eAtomicHardyNorm_gaussianOddMolecule_pos`,
  `exists_isHardyMolecule_not_isBallHardyAtom_real`.
-/

public section

open Filter Finset Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Real-Variable `(1, q, ε)`-Molecules (`def:hm-molecule`, `prop:hm-molecule-basic`) -/

section Molecules
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A real-variable `(1, q, ε)`-molecule centered at `c` of radius `r > 0` and constant `M ≥ 0`:
Bochner integrable with zero mean, core `L^q` bound on `ball c r`, and dyadic-annulus `L^q` decay
at rate `2 ^ (-k * ε)` on `ball c (2 ^ (k + 1) * r) \ ball c (2 ^ k * r)`. -/
def IsHardyMolecule (q : ℝ≥0∞) (ε : ℝ) (c : E) (r M : ℝ) (m : E → F) : Prop :=
  0 < ε ∧ 0 < r ∧ 0 ≤ M ∧ Integrable m (volume : Measure E) ∧ ∫ x, m x = 0 ∧
    eLpNorm m q ((volume : Measure E).restrict (ball c r)) ≤
      ENNReal.ofReal M * (volume : Measure E) (ball c r) ^ ((1 / q).toReal - 1) ∧
    ∀ k : ℕ, eLpNorm m q ((volume : Measure E).restrict
        (ball c ((2 : ℝ) ^ (k + 1) * r) \ ball c ((2 : ℝ) ^ k * r))) ≤
      ENNReal.ofReal (M * (2 : ℝ) ^ (-(k : ℝ) * ε)) *
        (volume : Measure E) (ball c ((2 : ℝ) ^ (k + 1) * r)) ^ ((1 / q).toReal - 1)

/-- Definitional unfolding of `MeasureTheory.IsHardyMolecule`. -/
theorem isHardyMolecule_def (q : ℝ≥0∞) (ε : ℝ) (c : E) (r M : ℝ) (m : E → F) :
    IsHardyMolecule q ε c r M m =
      (0 < ε ∧ 0 < r ∧ 0 ≤ M ∧ Integrable m (volume : Measure E) ∧ ∫ x, m x = 0 ∧
        eLpNorm m q ((volume : Measure E).restrict (ball c r)) ≤
          ENNReal.ofReal M * (volume : Measure E) (ball c r) ^ ((1 / q).toReal - 1) ∧
        ∀ k : ℕ, eLpNorm m q ((volume : Measure E).restrict
            (ball c ((2 : ℝ) ^ (k + 1) * r) \ ball c ((2 : ℝ) ^ k * r))) ≤
          ENNReal.ofReal (M * (2 : ℝ) ^ (-(k : ℝ) * ε)) *
            (volume : Measure E) (ball c ((2 : ℝ) ^ (k + 1) * r)) ^ ((1 / q).toReal - 1)) := by
  rfl

@[simp, grind =]
theorem isHardyMolecule_iff {q : ℝ≥0∞} {ε : ℝ} {c : E} {r M : ℝ} {m : E → F} :
    IsHardyMolecule q ε c r M m ↔
      0 < ε ∧ 0 < r ∧ 0 ≤ M ∧ Integrable m (volume : Measure E) ∧ ∫ x, m x = 0 ∧
        eLpNorm m q ((volume : Measure E).restrict (ball c r)) ≤
          ENNReal.ofReal M * (volume : Measure E) (ball c r) ^ ((1 / q).toReal - 1) ∧
        ∀ k : ℕ, eLpNorm m q ((volume : Measure E).restrict
            (ball c ((2 : ℝ) ^ (k + 1) * r) \ ball c ((2 : ℝ) ^ k * r))) ≤
          ENNReal.ofReal (M * (2 : ℝ) ^ (-(k : ℝ) * ε)) *
            (volume : Measure E) (ball c ((2 : ℝ) ^ (k + 1) * r)) ^ ((1 / q).toReal - 1) := by
  rfl

/-- Bochner integrability of a `(1, q, ε)`-molecule. -/
theorem IsHardyMolecule.integrable {q : ℝ≥0∞} {ε : ℝ} {c : E} {r M : ℝ} {m : E → F}
    (hm : IsHardyMolecule q ε c r M m) : Integrable m (volume : Measure E) := hm.2.2.2.1

/-- Vanishing Bochner integral of a `(1, q, ε)`-molecule. -/
theorem IsHardyMolecule.integral_eq_zero {q : ℝ≥0∞} {ε : ℝ} {c : E} {r M : ℝ} {m : E → F}
    (hm : IsHardyMolecule q ε c r M m) : ∫ x, m x = 0 := hm.2.2.2.2.1

/-- Almost-everywhere congruence of `IsHardyMolecule`. -/
theorem IsHardyMolecule.congr_ae {q : ℝ≥0∞} {ε : ℝ} {c : E} {r M : ℝ} {m₁ m₂ : E → F}
    (hm : IsHardyMolecule q ε c r M m₁) (h : m₁ =ᵐ[volume] m₂) :
    IsHardyMolecule q ε c r M m₂ := by
  obtain ⟨hε, hr, hM, hint, hmean, hcore, hann⟩ := hm
  exact ⟨hε, hr, hM, hint.congr h, (integral_congr_ae h).symm.trans hmean,
    by rwa [← eLpNorm_congr_ae (ae_restrict_of_ae h)],
    fun k ↦ by rw [← eLpNorm_congr_ae (ae_restrict_of_ae h)]; exact hann k⟩

/-- The zero function is a `(1, q, ε)`-molecule for any `0 < ε`, `0 < r`, `0 ≤ M`. -/
theorem isHardyMolecule_zero (q : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) (c : E) {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) : IsHardyMolecule q ε c r M (0 : E → F) :=
  ⟨hε, hr, hM, integrable_zero _ _ _, integral_zero _ _, by simp, fun _ ↦ by simp⟩

/-- Monotonicity of `IsHardyMolecule` in the molecular constant (`M₁ ≤ M₂`). -/
theorem IsHardyMolecule.mono_const {q : ℝ≥0∞} {ε : ℝ} {c : E} {r M₁ M₂ : ℝ} {m : E → F}
    (hm : IsHardyMolecule q ε c r M₁ m) (hM : M₁ ≤ M₂) : IsHardyMolecule q ε c r M₂ m := by
  obtain ⟨hε, hr, hM₁, hint, hmean, hcore, hann⟩ := hm
  exact ⟨hε, hr, hM₁.trans hM, hint, hmean,
    hcore.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hM) _), fun k ↦
      (hann k).trans (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hM (by positivity))) _)⟩

/-- Scalar multiplication scales the molecular constant by `|a|`. -/
theorem IsHardyMolecule.const_smul {q : ℝ≥0∞} {ε : ℝ} {c : E} {r M : ℝ} {m : E → F}
    (hm : IsHardyMolecule q ε c r M m) (a : ℝ) : IsHardyMolecule q ε c r (|a| * M) (a • m) := by
  obtain ⟨hε, hr, hM, hint, hmean, hcore, hann⟩ := hm
  exact ⟨hε, hr, mul_nonneg (abs_nonneg a) hM, hint.smul a, by simp [integral_smul, hmean],
    by rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg a),
        mul_assoc]; exact mul_le_mul_right hcore _,
    fun k ↦ by rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, mul_assoc,
        ENNReal.ofReal_mul (abs_nonneg a), mul_assoc]; exact mul_le_mul_right (hann k) _⟩

/-- Negation preserves `(1, q, ε)`-molecules with the same constant. -/
theorem IsHardyMolecule.neg {q : ℝ≥0∞} {ε : ℝ} {c : E} {r M : ℝ} {m : E → F}
    (hm : IsHardyMolecule q ε c r M m) : IsHardyMolecule q ε c r M (-m) := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using hm.const_smul (-1 : ℝ)

/-- Exponent monotonicity (`0 < q₁ ≤ q₂`): every `(1, q₂, ε)`-molecule is a `(1, q₁, ε)`-molecule.
-/
theorem IsHardyMolecule.mono_exponent {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂)
    {ε : ℝ} {c : E} {r M : ℝ} {m : E → F} (hm : IsHardyMolecule q₂ ε c r M m) :
    IsHardyMolecule q₁ ε c r M m := by
  obtain ⟨hε, hr, hM, hint, hmean, hcore, hann⟩ := hm
  have hexp_nn : 0 ≤ 1 / q₁.toReal - 1 / q₂.toReal := by
    rcases eq_or_ne q₂ ∞ with rfl | hq₂
    · simp [ENNReal.toReal_nonneg]
    · exact sub_nonneg.mpr (one_div_le_one_div_of_le
        (ENNReal.toReal_pos hq₁.ne' (hq₁₂.trans_lt hq₂.lt_top).ne) (ENNReal.toReal_mono hq₂ hq₁₂))
  have hexp_eq :
      ((1 / q₂).toReal - 1) + (1 / q₁.toReal - 1 / q₂.toReal) = (1 / q₁).toReal - 1 := by
    simp only [one_div, ENNReal.toReal_inv]; ring
  have hstep : ∀ {S B : Set E} {α : ℝ≥0∞}, S ⊆ B → 0 < (volume : Measure E) B →
      (volume : Measure E) B < ∞ →
      eLpNorm m q₂ ((volume : Measure E).restrict S) ≤
        α * (volume : Measure E) B ^ ((1 / q₂).toReal - 1) →
      eLpNorm m q₁ ((volume : Measure E).restrict S) ≤
        α * (volume : Measure E) B ^ ((1 / q₁).toReal - 1) := fun {S B α} hSB hB0 hBtop hle ↦ by
    have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (μ := (volume : Measure E).restrict S) (f := m) hq₁₂ hq₁
    rw [Measure.restrict_apply_univ] at hcmp
    refine (hcmp.trans (mul_le_mul hle (ENNReal.rpow_le_rpow (measure_mono hSB) hexp_nn)
      zero_le zero_le)).trans_eq ?_
    rw [mul_assoc, ← ENNReal.rpow_add _ _ hB0.ne' hBtop.ne, hexp_eq]
  exact ⟨hε, hr, hM, hint, hmean,
    hstep Subset.rfl (isOpen_ball.measure_pos volume ⟨c, mem_ball_self hr⟩)
      measure_ball_lt_top hcore,
    fun k ↦ hstep Set.sdiff_subset
      (isOpen_ball.measure_pos volume ⟨c, mem_ball_self (by positivity)⟩)
      measure_ball_lt_top (hann k)⟩

/-- Core-ball `L¹` bound for a `(1, q, ε)`-molecule (`1 ≤ q`). -/
theorem IsHardyMolecule.eLpNorm_one_restrict_ball_le {q : ℝ≥0∞} (hq : 1 ≤ q)
    {ε : ℝ} {c : E} {r M : ℝ} {m : E → F} (hm : IsHardyMolecule q ε c r M m) :
    eLpNorm m 1 ((volume : Measure E).restrict (ball c r)) ≤ ENNReal.ofReal M := by
  simpa using (hm.mono_exponent zero_lt_one hq).2.2.2.2.2.1

/-- Dyadic-annulus `L¹` bound for a `(1, q, ε)`-molecule (`1 ≤ q`). -/
theorem IsHardyMolecule.eLpNorm_one_restrict_annulus_le {q : ℝ≥0∞} (hq : 1 ≤ q)
    {ε : ℝ} {c : E} {r M : ℝ} {m : E → F} (hm : IsHardyMolecule q ε c r M m) (k : ℕ) :
    eLpNorm m 1 ((volume : Measure E).restrict
      (ball c ((2 : ℝ) ^ (k + 1) * r) \ ball c ((2 : ℝ) ^ k * r))) ≤
      ENNReal.ofReal (M * (2 : ℝ) ^ (-(k : ℝ) * ε)) := by
  simpa using (hm.mono_exponent zero_lt_one hq).2.2.2.2.2.2 k

/-- Every `(1, q)`-atom on `(E, volume)` is a `(1, q, ε)`-molecule with constant `M = 1`. -/
theorem IsBallHardyAtom.isHardyMolecule {q : ℝ≥0∞} {a : E → F}
    (ha : IsBallHardyAtom (volume : Measure E) q a) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : E) (r : ℝ), IsHardyMolecule q ε c r 1 a := by
  obtain ⟨ha_int, c, r, hr, _, _, hsupp, hmean, hnorm⟩ := ha
  refine ⟨c, r, hε, hr, zero_le_one, ha_int, hmean,
    by simpa using (eLpNorm_restrict_le a q (volume : Measure E) (ball c r)).trans hnorm,
    fun k ↦ ?_⟩
  have hzero : a =ᵐ[(volume : Measure E).restrict
      (ball c ((2 : ℝ) ^ (k + 1) * r) \ ball c ((2 : ℝ) ^ k * r))] 0 :=
    ae_restrict_of_forall_mem (measurableSet_ball.diff measurableSet_ball) fun x hx ↦
      hsupp x fun hmem ↦
        hx.2 (ball_subset_ball (le_mul_of_one_le_left hr.le (one_le_pow₀ one_le_two)) hmem)
  rw [eLpNorm_congr_ae hzero, eLpNorm_zero]; exact zero_le
end Molecules

/-! ### 2. Atomic Decomposition of `(1, q, ε)`-Molecules (`thm:hm-molecule-atomic`) -/

section MolecularAtomicDecomposition

/-- Explicit constant `(2 * 2 ^ ε + 2 * 4 ^ d * (1 - 2 ^ (-ε))⁻¹) * (1 - 2 ^ (-ε))⁻¹` controlling
the `(1, q)`-atomic Hardy norm of a `(1, q, ε)`-molecule in dimension `d`. -/
noncomputable def hardyMoleculeAtomicConst (d : ℕ) (ε : ℝ) : ℝ :=
  (2 * (2 : ℝ) ^ ε + 2 * (4 : ℝ) ^ d * (1 - (2 : ℝ) ^ (-ε))⁻¹) * (1 - (2 : ℝ) ^ (-ε))⁻¹

/-- Definitional unfolding of `MeasureTheory.hardyMoleculeAtomicConst`. -/
theorem hardyMoleculeAtomicConst_def (d : ℕ) (ε : ℝ) :
    hardyMoleculeAtomicConst d ε =
      (2 * (2 : ℝ) ^ ε + 2 * (4 : ℝ) ^ d * (1 - (2 : ℝ) ^ (-ε))⁻¹) * (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
  rfl

/-- Strict positivity of `hardyMoleculeAtomicConst d ε` whenever `0 < ε`. -/
theorem hardyMoleculeAtomicConst_pos (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < hardyMoleculeAtomicConst d ε := by
  have h1 : 0 < 1 - (2 : ℝ) ^ (-ε) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε))
  rw [hardyMoleculeAtomicConst_def]; positivity

private lemma summable_two_rpow_neg_mul {ε : ℝ} (hε : 0 < ε) :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℝ) * ε)) ∧
      ∑' k : ℕ, (2 : ℝ) ^ (-(k : ℝ) * ε) = (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
  have hlt : (2 : ℝ) ^ (-ε) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε)
  have heq : ∀ k : ℕ, ((2 : ℝ) ^ (-ε)) ^ k = (2 : ℝ) ^ (-(k : ℝ) * ε) := fun k ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring
  exact ⟨(summable_geometric_of_lt_one (by positivity) hlt).congr heq,
    (tsum_congr fun k ↦ (heq k).symm).trans (tsum_geometric_of_lt_one (by positivity) hlt)⟩

section ShellMetricHelpers
variable {E : Type*} [PseudoMetricSpace E]

private def dyadicShell (c : E) (r : ℝ) : ℕ → Set E
  | 0 => ball c r
  | k + 1 => ball c ((2 : ℝ) ^ (k + 1) * r) \ ball c ((2 : ℝ) ^ k * r)

private lemma measurableSet_dyadicShell [MeasurableSpace E] [OpensMeasurableSpace E]
    (c : E) (r : ℝ) (k : ℕ) : MeasurableSet (dyadicShell c r k) := by
  cases k <;> [exact measurableSet_ball; exact measurableSet_ball.diff measurableSet_ball]

private lemma dyadicShell_subset_ball (c : E) (r : ℝ) (k : ℕ) :
    dyadicShell c r k ⊆ ball c ((2 : ℝ) ^ k * r) := by
  cases k <;> [simp [dyadicShell]; exact Set.sdiff_subset]

private lemma pairwise_disjoint_dyadicShell (c : E) {r : ℝ} (hr : 0 < r) :
    Pairwise (Function.onFun Disjoint (dyadicShell c r)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  cases j with
  | zero => omega
  | succ j =>
    rw [Function.onFun, Set.disjoint_left]
    exact fun x hxi hxj ↦ hxj.2 (ball_subset_ball
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.lt_succ_iff.mp hlt)) hr.le)
      (dyadicShell_subset_ball c r i hxi))

private lemma iUnion_dyadicShell_eq_univ (c : E) {r : ℝ} (hr : 0 < r) :
    ⋃ k : ℕ, dyadicShell c r k = Set.univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true]; classical
  have hex : ∃ n : ℕ, x ∈ ball c ((2 : ℝ) ^ n * r) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x c / r)
    have hlt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    exact ⟨n, mem_ball.mpr (by nlinarith [(div_lt_iff₀ hr).mp hn])⟩
  have hspec := Nat.find_spec hex
  cases hkeq : Nat.find hex with
  | zero => rw [hkeq, pow_zero, one_mul] at hspec; exact ⟨0, hspec⟩
  | succ m => rw [hkeq] at hspec; exact ⟨m + 1, hspec, Nat.find_min hex (by omega)⟩

private lemma compl_ball_eq_iUnion_dyadicShell (c : E) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    (ball c ((2 : ℝ) ^ j * r))ᶜ = ⋃ i : ℕ, dyadicShell c r (j + 1 + i) := by
  ext x; simp only [mem_compl_iff, mem_iUnion]
  refine ⟨fun hx ↦ ?_, fun ⟨i, hxi⟩ hmem ↦ ?_⟩
  · rcases mem_iUnion.mp ((iUnion_dyadicShell_eq_univ c hr).symm ▸ mem_univ x) with ⟨k, hxk⟩
    have hkj : j < k := by
      by_contra hle
      exact hx (ball_subset_ball (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two (not_lt.mp hle)) hr.le) (dyadicShell_subset_ball c r k hxk))
    exact ⟨k - (j + 1), by rwa [show j + 1 + (k - (j + 1)) = k by omega]⟩
  · rw [show j + 1 + i = (j + i) + 1 by omega] at hxi
    exact hxi.2 (ball_subset_ball (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (Nat.le_add_right j i)) hr.le) hmem)
end ShellMetricHelpers

section ShellVolumeHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_ball_two_mul (c : E) (r : ℝ) :
    (volume : Measure E) (ball c (2 * r)) =
      ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) * (volume : Measure E) (ball c r) := by
  rw [Measure.addHaar_ball_mul_of_pos volume c two_pos r, Measure.addHaar_ball_center volume c r]

private lemma volume_dyadicShell_succ (c : E) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (volume : Measure E) (dyadicShell c r (k + 1)) =
      ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E - 1) *
        (volume : Measure E) (ball c ((2 : ℝ) ^ k * r)) := by
  have hsub : ball c ((2 : ℝ) ^ k * r) ⊆ ball c ((2 : ℝ) ^ (k + 1) * r) := ball_subset_ball <|
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ k)) hr.le
  rw [dyadicShell, measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    show (2 : ℝ) ^ (k + 1) * r = 2 * ((2 : ℝ) ^ k * r) by ring, volume_ball_two_mul c]
  conv_lhs => rhs; rw [← one_mul ((volume : Measure E) (ball c ((2 : ℝ) ^ k * r)))]
  rw [← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one]

private lemma volume_dyadicShell_pos [Nontrivial E] (c : E) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    0 < (volume : Measure E) (dyadicShell c r k) := by
  cases k with
  | zero => exact isOpen_ball.measure_pos volume ⟨c, mem_ball_self hr⟩
  | succ k =>
    rw [volume_dyadicShell_succ c hr k]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ Module.finrank ℝ E := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Module.finrank_pos (R := ℝ))
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      (isOpen_ball.measure_pos volume ⟨c, mem_ball_self (by positivity)⟩).ne'

private lemma volume_ball_succ_le_four_pow_mul_dyadicShell [Nontrivial E]
    (c : E) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    (volume : Measure E) (ball c ((2 : ℝ) ^ (j + 1) * r)) ≤
      ENNReal.ofReal ((4 : ℝ) ^ Module.finrank ℝ E) * (volume : Measure E) (dyadicShell c r j) ∧
    (volume : Measure E) (ball c ((2 : ℝ) ^ (j + 1) * r)) ≤
      ENNReal.ofReal ((4 : ℝ) ^ Module.finrank ℝ E) *
        (volume : Measure E) (dyadicShell c r (j + 1)) := by
  set d := Module.finrank ℝ E
  have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Module.finrank_pos (R := ℝ))
  have hsub1 : (1 : ℝ) ≤ (2 : ℝ) ^ d - 1 := by linarith
  have h24 : (2 : ℝ) ^ d ≤ (4 : ℝ) ^ d := pow_le_pow_left₀ zero_le_two (by norm_num) d
  have h4eq : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by rw [← mul_pow]; norm_num
  have hrad : (2 : ℝ) ^ (j + 1) * r = 2 * ((2 : ℝ) ^ j * r) := by ring
  refine ⟨?_, ?_⟩
  · cases j with
    | zero =>
      rw [zero_add, pow_one, dyadicShell, volume_ball_two_mul c]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h24) _
    | succ m =>
      rw [hrad, volume_ball_two_mul c,
        show (2 : ℝ) ^ (m + 1) * r = 2 * ((2 : ℝ) ^ m * r) by ring,
        volume_ball_two_mul c, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← h4eq,
        volume_dyadicShell_succ c hr m, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity) hsub1)) _
  · rw [hrad, volume_ball_two_mul c, volume_dyadicShell_succ c hr j,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (h24.trans (le_mul_of_one_le_right (by positivity) hsub1))) _

private lemma enorm_tail_integral_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℝ≥0∞} (hq : 1 ≤ q) {ε : ℝ} {c : E} {r M : ℝ}
    {m : E → F} (hm : IsHardyMolecule q ε c r M m) (j : ℕ) :
    ‖∫ x in (ball c ((2 : ℝ) ^ j * r))ᶜ, m x‖ₑ ≤
      ENNReal.ofReal (M * (1 - (2 : ℝ) ^ (-ε))⁻¹ * (2 : ℝ) ^ (-(j : ℝ) * ε)) := by
  have hε := hm.1; have hr := hm.2.1; have hM := hm.2.2.1
  obtain ⟨hgs, hgt⟩ := summable_two_rpow_neg_mul hε
  calc ‖∫ x in (ball c ((2 : ℝ) ^ j * r))ᶜ, m x‖ₑ
      ≤ ∑' i : ℕ, ∫⁻ x in dyadicShell c r (j + 1 + i), ‖m x‖ₑ :=
        (eNorm_integral_le_lintegral_eNorm _).trans
          (by rw [compl_ball_eq_iUnion_dyadicShell c hr j]; exact lintegral_iUnion_le _ _)
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (M * (2 : ℝ) ^ (-((j + i : ℕ) : ℝ) * ε)) :=
        _root_.tsum_le_tsum fun i ↦ by
          rw [← eLpNorm_one_eq_lintegral_eNorm hm.integrable.1.restrict,
            show j + 1 + i = (j + i) + 1 by omega]
          exact hm.eLpNorm_one_restrict_annulus_le hq (j + i)
    _ = ∑' i : ℕ, ENNReal.ofReal ((M * (2 : ℝ) ^ (-(j : ℝ) * ε)) * (2 : ℝ) ^ (-(i : ℝ) * ε)) :=
        tsum_congr fun i ↦ congrArg ENNReal.ofReal <| by
          rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; push_cast; ring
    _ = ENNReal.ofReal (M * (1 - (2 : ℝ) ^ (-ε))⁻¹ * (2 : ℝ) ^ (-(j : ℝ) * ε)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hgs.mul_left _),
          tsum_mul_left, hgt]; congr 1; ring

private lemma eLpNorm_const_restrict_eq {F : Type*} [NormedAddCommGroup F] {q : ℝ≥0∞} (hq : 1 ≤ q)
    {S : Set E} (hS0 : 0 < (volume : Measure E) S) (v : F) :
    eLpNorm (fun _ : E ↦ v) q ((volume : Measure E).restrict S) =
      ‖v‖ₑ * (volume : Measure E) S ^ (1 / q).toReal := by
  have hne : ((volume : Measure E).restrict S) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun μ : Measure E ↦ μ Set.univ) h0; simp [hS0.ne'] at this
  rw [eLpNorm_const _ (zero_lt_one.trans_le hq).ne' hne, Measure.restrict_apply_univ]
  simp only [one_div, ENNReal.toReal_inv]
end ShellVolumeHelpers

section AtomicProof
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private lemma rpow_sub_one_le_mul_of_le_mul {a b C q : ℝ≥0∞} (hq : 1 ≤ q)
    (hatop : a < ∞) (hC1 : 1 ≤ C) (hCtop : C < ∞) (hab : b ≤ C * a) :
    a ^ ((1 / q).toReal - 1) ≤ C * b ^ ((1 / q).toReal - 1) := by
  set α : ℝ := 1 - (1 / q).toReal
  have hα0 : 0 ≤ α := sub_nonneg.mpr <| by
    rcases eq_or_ne q ∞ with rfl | hq_top
    · simp
    · rw [one_div, ENNReal.toReal_inv]
      exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hq_top hq)
  have hα1 : α ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := 1 / q)]
  rw [show (1 / q).toReal - 1 = -α by ring]
  have hstep : C ^ (-α) * a ^ (-α) ≤ b ^ (-α) := by
    rw [← ENNReal.mul_rpow_of_ne_top hCtop.ne hatop.ne, ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab hα0)
  calc a ^ (-α) = C ^ α * (C ^ (-α) * a ^ (-α)) := by
        rw [← mul_assoc, ← ENNReal.rpow_add _ _ (zero_lt_one.trans_le hC1).ne' hCtop.ne,
          add_neg_cancel, ENNReal.rpow_zero, one_mul]
    _ ≤ C * b ^ (-α) := (mul_le_mul_right hstep _).trans
        ((mul_le_mul_left (ENNReal.rpow_le_rpow_of_exponent_le hC1 hα1) _).trans_eq
          (by rw [ENNReal.rpow_one]))

private lemma isBallHardyAtom_shellLocal {q : ℝ≥0∞} (hq : 1 ≤ q) {ε : ℝ} {c : E} {r M : ℝ}
    {m : E → F} (hm : IsHardyMolecule q ε c r M m) (hM_pos : 0 < M) (k : ℕ) :
    IsBallHardyAtom (volume : Measure E) q
      ((2 * (2 : ℝ) ^ ε * M * (2 : ℝ) ^ (-(k : ℝ) * ε))⁻¹ •
        (dyadicShell c r k).indicator (fun x ↦ m x - ⨍ y in dyadicShell c r k, m y)) := by
  have hε := hm.1; have hr := hm.2.1; have hm_int := hm.integrable
  set S := dyadicShell c r k; set B := ball c ((2 : ℝ) ^ k * r); set μk := ⨍ y in S, m y
  set lam : ℝ := 2 * (2 : ℝ) ^ ε * M * (2 : ℝ) ^ (-(k : ℝ) * ε)
  have hlam : 0 < lam := by positivity
  have hSm := measurableSet_dyadicShell c r k; have hS0 := volume_dyadicShell_pos c hr k
  have hStop : (volume : Measure E) S < ∞ :=
    (measure_mono (dyadicShell_subset_ball c r k)).trans_lt measure_ball_lt_top
  have htr : 0 < ((volume : Measure E) S).toReal := ENNReal.toReal_pos hS0.ne' hStop.ne
  have hg_int : Integrable (S.indicator fun x ↦ m x - μk) (volume : Measure E) :=
    (hm_int.integrableOn.sub (integrableOn_const hStop.ne)).integrable_indicator hSm
  have hμ_mean : ∫ x, S.indicator (fun y ↦ m y - μk) x = 0 := by
    rw [integral_indicator hSm, integral_sub hm_int.integrableOn (integrableOn_const hStop.ne),
      setIntegral_const]
    simp [μk, setAverage_eq, measureReal_def, smul_smul, mul_inv_cancel₀ htr.ne']
  have hμ_le : eLpNorm (fun _ : E ↦ μk) q ((volume : Measure E).restrict S) ≤
      eLpNorm m q ((volume : Measure E).restrict S) := by
    rw [eLpNorm_const_restrict_eq hq hS0 μk]
    have havg :
        ‖μk‖ₑ ≤ ((volume : Measure E) S)⁻¹ * eLpNorm m 1 ((volume : Measure E).restrict S) := by
      rw [show μk = (((volume : Measure E) S).toReal)⁻¹ • ∫ x in S, m x by
            simp [μk, setAverage_eq, measureReal_def], eNorm_smul, Real.eNorm_eq_ofReal_abs,
          abs_of_pos (inv_pos.mpr htr), ENNReal.ofReal_inv_of_pos htr,
          ENNReal.ofReal_toReal hStop.ne, eLpNorm_one_eq_lintegral_eNorm hm_int.1.restrict]
      exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
    have hhold := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (μ := (volume : Measure E).restrict S) (f := m) hq zero_lt_one
    rw [Measure.restrict_apply_univ] at hhold
    calc ‖μk‖ₑ * (volume : Measure E) S ^ (1 / q).toReal
        ≤ ((volume : Measure E) S)⁻¹ *
            (eLpNorm m q ((volume : Measure E).restrict S) *
              (volume : Measure E) S ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal)) *
            (volume : Measure E) S ^ (1 / q).toReal :=
          mul_le_mul_left (havg.trans (mul_le_mul_right hhold _)) _
      _ = eLpNorm m q ((volume : Measure E).restrict S) *
            (((volume : Measure E) S)⁻¹ *
              ((volume : Measure E) S ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) *
                (volume : Measure E) S ^ (1 / q).toReal)) := by ring
      _ = eLpNorm m q ((volume : Measure E).restrict S) := by
          rw [← ENNReal.rpow_add _ _ hS0.ne' hStop.ne,
            show 1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal + (1 / q).toReal = 1 by simp [one_div],
            ENNReal.rpow_one, ENNReal.inv_mul_cancel hS0.ne' hStop.ne, mul_one]
  have hshell : eLpNorm m q ((volume : Measure E).restrict S) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ε * M * (2 : ℝ) ^ (-(k : ℝ) * ε)) *
        (volume : Measure E) B ^ ((1 / q).toReal - 1) := by
    cases k with
    | zero =>
      simpa only [S, B, dyadicShell, pow_zero, one_mul, Nat.cast_zero, neg_zero, zero_mul,
        Real.rpow_zero, mul_one] using hm.2.2.2.2.2.1.trans (mul_le_mul_left
          (ENNReal.ofReal_le_ofReal
            (le_mul_of_one_le_left hM_pos.le (Real.one_le_rpow one_le_two hε.le))) _)
    | succ k =>
      have heq : M * (2 : ℝ) ^ (-(k : ℝ) * ε) =
          (2 : ℝ) ^ ε * M * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * ε) := by
        rw [mul_comm ((2 : ℝ) ^ ε) M, mul_assoc, ← Real.rpow_add two_pos]
        congr 2; push_cast; ring
      simpa only [S, B, dyadicShell, heq] using hm.2.2.2.2.2.2 k
  have hg_norm : eLpNorm (S.indicator fun x ↦ m x - μk) q (volume : Measure E) ≤
      ENNReal.ofReal lam * (volume : Measure E) B ^ ((1 / q).toReal - 1) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hg_int.1 support_indicator_subset,
      eLpNorm_congr_ae (ae_restrict_of_forall_mem hSm fun x hx ↦ indicator_of_mem hx _)]
    have h2 : eLpNorm m q ((volume : Measure E).restrict S) +
        eLpNorm (fun _ : E ↦ μk) q ((volume : Measure E).restrict S) ≤
        2 * eLpNorm m q ((volume : Measure E).restrict S) := by
      rw [two_mul]; exact add_le_add_right hμ_le _
    refine ((eLpNorm_sub_le (f := m) (g := fun _ ↦ μk) hq).trans h2).trans
        ((mul_le_mul_right hshell _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    congr 2; dsimp [lam]; ring
  refine ⟨hg_int.smul _, c, (2 : ℝ) ^ k * r, by positivity,
    isOpen_ball.measure_pos volume ⟨c, mem_ball_self (by positivity)⟩, measure_ball_lt_top,
    fun x hx ↦ by
      simp only [Pi.smul_apply]
      rw [indicator_of_notMem (fun hmem ↦ hx (dyadicShell_subset_ball c r k hmem)), smul_zero],
    by change ∫ x, lam⁻¹ • S.indicator (fun y ↦ m y - μk) x = 0
       rw [integral_smul, hμ_mean, smul_zero],
    ?_⟩
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hlam),
    ENNReal.ofReal_inv_of_pos hlam]
  refine (mul_le_mul_right hg_norm _).trans_eq ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hlam).ne' ENNReal.ofReal_ne_top,
    one_mul]

private lemma isBallHardyAtom_shellBridge {q : ℝ≥0∞} (hq : 1 ≤ q) {ε : ℝ} {c : E} {r M : ℝ}
    {m : E → F} (hm : IsHardyMolecule q ε c r M m) (hM_pos : 0 < M) (j : ℕ) :
    IsBallHardyAtom (volume : Measure E) q
      ((2 * (4 : ℝ) ^ Module.finrank ℝ E * (1 - (2 : ℝ) ^ (-ε))⁻¹ * M *
          (2 : ℝ) ^ (-(j : ℝ) * ε))⁻¹ •
        fun x : E ↦
          ((dyadicShell c r (j + 1)).indicator
              (fun _ ↦ ((volume : Measure E).real (dyadicShell c r (j + 1)))⁻¹) x -
            (dyadicShell c r j).indicator
              (fun _ ↦ ((volume : Measure E).real (dyadicShell c r j))⁻¹) x) •
          ∫ y in (ball c ((2 : ℝ) ^ j * r))ᶜ, m y) := by
  have hε := hm.1; have hr := hm.2.1; set d := Module.finrank ℝ E
  set S : ℕ → Set E := dyadicShell c r; set B1 := ball c ((2 : ℝ) ^ (j + 1) * r)
  set χ : ℕ → E → ℝ := fun k ↦ (S k).indicator (fun _ ↦ ((volume : Measure E).real (S k))⁻¹)
  set tj : F := ∫ y in (ball c ((2 : ℝ) ^ j * r))ᶜ, m y
  set b : E → F := fun x ↦ (χ (j + 1) x - χ j x) • tj
  have h1sub : 0 < 1 - (2 : ℝ) ^ (-ε) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε))
  set lam : ℝ := 2 * (4 : ℝ) ^ d * (1 - (2 : ℝ) ^ (-ε))⁻¹ * M * (2 : ℝ) ^ (-(j : ℝ) * ε)
  have hlam : 0 < lam := by positivity
  have hSm := measurableSet_dyadicShell c r; have hS0 := volume_dyadicShell_pos c hr
  have hStop : ∀ k, (volume : Measure E) (S k) < ∞ := fun k ↦
    (measure_mono (dyadicShell_subset_ball c r k)).trans_lt measure_ball_lt_top
  have hSreal : ∀ k, 0 < (volume : Measure E).real (S k) := fun k ↦
    ENNReal.toReal_pos (hS0 k).ne' (hStop k).ne
  have hχ_int : ∀ k, Integrable (χ k) (volume : Measure E) := fun k ↦
    (integrableOn_const (hStop k).ne).integrable_indicator (hSm k)
  have hb_int : Integrable b (volume : Measure E) :=
    ((hχ_int (j + 1)).sub (hχ_int j)).smul_const tj
  have hb_mean : ∫ x, b x = 0 := by
    have h1 : ∀ k, ∫ x, χ k x = 1 := fun k ↦ by
      rw [integral_indicator (hSm k), setIntegral_const, smul_eq_mul,
        mul_inv_cancel₀ (hSreal k).ne']
    rw [integral_smul_const, integral_sub (hχ_int (j + 1)) (hχ_int j), h1, h1, sub_self,
      zero_smul]
  have hχ_norm : ∀ k, eLpNorm (χ k) q (volume : Measure E) =
      (volume : Measure E) (S k) ^ ((1 / q).toReal - 1) := fun k ↦ by
    rw [← eLpNorm_restrict_eq_of_support_subset (hχ_int k).1 support_indicator_subset,
      eLpNorm_congr_ae (ae_restrict_of_forall_mem (hSm k) fun x hx ↦ indicator_of_mem hx _),
      eLpNorm_const_restrict_eq hq (hS0 k), Real.eNorm_eq_ofReal_abs,
      abs_of_pos (inv_pos.mpr (hSreal k)), ENNReal.ofReal_inv_of_pos (hSreal k), measureReal_def,
      ENNReal.ofReal_toReal (hStop k).ne, ← ENNReal.rpow_neg_one,
      ← ENNReal.rpow_add _ _ (hS0 k).ne' (hStop k).ne, neg_add_eq_sub]
  have h4C1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((4 : ℝ) ^ d) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))
  obtain ⟨hvj, hvj1⟩ := volume_ball_succ_le_four_pow_mul_dyadicShell c hr j
  have hχj := (hχ_norm j).trans_le
    (rpow_sub_one_le_mul_of_le_mul hq (hStop j) h4C1 ENNReal.ofReal_lt_top hvj)
  have hχj1 := (hχ_norm (j + 1)).trans_le
    (rpow_sub_one_le_mul_of_le_mul hq (hStop (j + 1)) h4C1 ENNReal.ofReal_lt_top hvj1)
  have hb_norm : eLpNorm b q (volume : Measure E) ≤
      ENNReal.ofReal lam * (volume : Measure E) B1 ^ ((1 / q).toReal - 1) := by
    have hsmul :
        eLpNorm b q (volume : Measure E) = eLpNorm (χ (j + 1) - χ j) q volume * ‖tj‖ₑ := by
      have hmeas := ((hχ_int (j + 1)).1.sub (hχ_int j).1).const_smul ‖tj‖
      rw [eLpNorm_congr_norm_ae hb_int.1 hmeas (.of_forall fun x ↦ by
        simp [b, norm_smul, mul_comm]), eLpNorm_const_smul, eNorm_norm, mul_comm]
    rw [hsmul]
    have hχ_sub : eLpNorm (χ (j + 1) - χ j) q volume ≤
        2 * (ENNReal.ofReal ((4 : ℝ) ^ d) * (volume : Measure E) B1 ^ ((1 / q).toReal - 1)) := by
      refine (eLpNorm_sub_le (f := χ (j + 1)) (g := χ j) hq).trans ?_
      rw [two_mul]; exact add_le_add hχj1 hχj
    refine (mul_le_mul hχ_sub (enorm_tail_integral_le hq hm j) zero_le zero_le).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; dsimp [lam]; ring
  refine ⟨hb_int.smul _, c, (2 : ℝ) ^ (j + 1) * r, by positivity,
    isOpen_ball.measure_pos volume ⟨c, mem_ball_self (by positivity)⟩, measure_ball_lt_top,
    fun x hx ↦ ?_,
    by change ∫ x, lam⁻¹ • b x = 0; rw [integral_smul, hb_mean, smul_zero], ?_⟩
  · have hx1 : x ∉ S (j + 1) := fun h ↦ hx (dyadicShell_subset_ball c r (j + 1) h)
    have hx0 : x ∉ S j := fun h ↦ hx (ball_subset_ball (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) hr.le) (dyadicShell_subset_ball c r j h))
    simp [b, χ, indicator_of_notMem hx1, indicator_of_notMem hx0]
  · rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hlam),
      ENNReal.ofReal_inv_of_pos hlam]
    refine (mul_le_mul_right hb_norm _).trans_eq ?_
    rw [← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hlam).ne' ENNReal.ofReal_ne_top, one_mul]

omit [Nontrivial E] [CompleteSpace F] in
private lemma shell_telescope_eq {c : E} {r : ℝ} (hr : 0 < r) {m : E → F}
    (hm_int : Integrable m (volume : Measure E)) (hmean : ∫ x, m x = 0) :
    m = (fun x ↦ ∑' k, (dyadicShell c r k).indicator
          (fun y ↦ m y - ⨍ z in dyadicShell c r k, m z) x) +
      (fun x ↦ ∑' j,
        ((dyadicShell c r (j + 1)).indicator
            (fun _ ↦ ((volume : Measure E).real (dyadicShell c r (j + 1)))⁻¹) x -
          (dyadicShell c r j).indicator
            (fun _ ↦ ((volume : Measure E).real (dyadicShell c r j))⁻¹) x) •
          ∫ y in (ball c ((2 : ℝ) ^ j * r))ᶜ, m y) := by
  classical
  set S : ℕ → Set E := dyadicShell c r; set B : ℕ → Set E := fun k ↦ ball c ((2 : ℝ) ^ k * r)
  set μs : ℕ → F := fun k ↦ ⨍ x in S k, m x; set t : ℕ → F := fun j ↦ ∫ x in (B j)ᶜ, m x
  have ht_zero : ∫ x in S 0, m x = -t 0 := by
    have hadd := integral_add_compl (measurableSet_ball (x := c) (ε := (2 : ℝ) ^ 0 * r)) hm_int
    rw [hmean] at hadd
    exact eq_neg_of_add_eq_zero_left (by simpa [S, B, dyadicShell, t] using hadd)
  have ht_succ : ∀ j : ℕ, ∫ x in S (j + 1), m x = t j - t (j + 1) := fun j ↦ by
    have hsub : B j ⊆ B (j + 1) := ball_subset_ball <|
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) hr.le
    have hunion : (B j)ᶜ = S (j + 1) ∪ (B (j + 1))ᶜ := by
      ext x; simp only [S, B, dyadicShell, mem_compl_iff, Set.mem_union, Set.mem_sdiff]
      exact ⟨fun hx ↦ if h : x ∈ ball c ((2 : ℝ) ^ (j + 1) * r) then Or.inl ⟨h, hx⟩ else Or.inr h,
        fun h ↦ h.elim (fun h ↦ h.2) (fun h hmem ↦ h (hsub hmem))⟩
    exact eq_sub_of_add_eq <| by
      dsimp only [t]
      rw [hunion, setIntegral_union
        (disjoint_compl_right.mono_left (dyadicShell_subset_ball c r (j + 1)))
        measurableSet_ball.compl hm_int.integrableOn hm_int.integrableOn]
  ext x
  rcases mem_iUnion.mp ((iUnion_dyadicShell_eq_univ c hr).symm ▸ mem_univ x) with ⟨k₀, hxk₀⟩
  change x ∈ S k₀ at hxk₀
  have hnot : ∀ k ≠ k₀, x ∉ S k := fun k hk hxk ↦
    Set.disjoint_left.mp (pairwise_disjoint_dyadicShell c hr hk) hxk hxk₀
  have hg_sum : (∑' k, (S k).indicator (fun y ↦ m y - μs k) x) = m x - μs k₀ := by
    rw [tsum_eq_single k₀ fun k hk ↦ indicator_of_notMem (hnot k hk) _, indicator_of_mem hxk₀]
  have hb_sum : (∑' j,
      ((S (j + 1)).indicator (fun _ ↦ ((volume : Measure E).real (S (j + 1)))⁻¹) x -
        (S j).indicator (fun _ ↦ ((volume : Measure E).real (S j))⁻¹) x) • t j) = μs k₀ := by
    cases k₀ with
    | zero =>
      rw [tsum_eq_single 0 fun j hj ↦ by
        simp [indicator_of_notMem (hnot (j + 1) (Nat.succ_ne_zero j)),
          indicator_of_notMem (hnot j hj)]]
      simp only [indicator_of_notMem (hnot 1 one_ne_zero), indicator_of_mem hxk₀, zero_sub,
        neg_smul, ← smul_neg, ← ht_zero, μs, setAverage_eq]
    | succ n =>
      let fb : ℕ → F := fun j ↦
        ((S (j + 1)).indicator (fun _ ↦ ((volume : Measure E).real (S (j + 1)))⁻¹) x -
          (S j).indicator (fun _ ↦ ((volume : Measure E).real (S j))⁻¹) x) • t j
      have hfin : ∑' j, fb j = ∑ j ∈ ({n, n + 1} : Finset ℕ), fb j :=
        tsum_eq_sum fun j hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [fb, indicator_of_notMem (hnot (j + 1) fun h ↦ hj.1 (Nat.succ.inj h)),
            indicator_of_notMem (hnot j hj.2)]
      change ∑' j, fb j = μs (n + 1)
      rw [hfin, Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self n))]
      simp only [fb, indicator_of_mem hxk₀,
        indicator_of_notMem (hnot n (Nat.ne_of_lt (Nat.lt_succ_self n))),
        indicator_of_notMem (hnot (n + 2) (by omega)), sub_zero, zero_sub, neg_smul,
        ← sub_eq_add_neg, ← smul_sub, ← ht_succ n, μs, setAverage_eq]
  change m x = (∑' k, (S k).indicator (fun y ↦ m y - μs k) x) +
    (∑' j, ((S (j + 1)).indicator (fun _ ↦ ((volume : Measure E).real (S (j + 1)))⁻¹) x -
      (S j).indicator (fun _ ↦ ((volume : Measure E).real (S j))⁻¹) x) • t j)
  rw [hg_sum, hb_sum, sub_add_cancel]

private lemma isHardyMolecule_memAtomicHardy_and_norm_le {q : ℝ≥0∞} (hq : 1 ≤ q)
    {ε : ℝ} {c : E} {r M : ℝ} {m : E → F} (hm : IsHardyMolecule q ε c r M m) :
    MemAtomicHardy (volume : Measure E) q m ∧
      eAtomicHardyNorm (volume : Measure E) q m ≤
        ENNReal.ofReal (hardyMoleculeAtomicConst (Module.finrank ℝ E) ε * M) := by
  have hε := hm.1; have hr := hm.2.1; have hM := hm.2.2.1; have hm_int := hm.integrable
  rcases hM.eq_or_lt with rfl | hM_pos
  · have hm_zero : m =ᵐ[volume] 0 := by
      refine (eLpNorm_eq_zero_iff (p := 1) one_ne_zero).mp ?_
      rw [eLpNorm_one_eq_lintegral_eNorm hm_int.1, ← setLIntegral_univ,
        ← iUnion_dyadicShell_eq_univ c hr]
      refine le_antisymm ((lintegral_iUnion_le _ _).trans (tsum_eq_zero_iff.mpr fun k ↦ ?_).le)
        zero_le
      rw [← eLpNorm_one_eq_lintegral_eNorm hm_int.1.restrict]
      cases k with
      | zero => simpa [dyadicShell] using hm.eLpNorm_one_restrict_ball_le hq
      | succ k => simpa [dyadicShell] using hm.eLpNorm_one_restrict_annulus_le hq k
    exact ⟨memAtomicHardy_zero.congr_ae hm_zero.symm,
      by rw [eAtomicHardyNorm_congr_ae hm_zero, eAtomicHardyNorm_zero]; exact zero_le⟩
  set d := Module.finrank ℝ E
  obtain ⟨hsum_geom, htsum_geom⟩ := summable_two_rpow_neg_mul hε
  have h1sub : 0 < 1 - (2 : ℝ) ^ (-ε) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε))
  let g : ℕ → E → F := fun k ↦
    (dyadicShell c r k).indicator (fun x ↦ m x - ⨍ y in dyadicShell c r k, m y)
  let b : ℕ → E → F := fun j x ↦
    ((dyadicShell c r (j + 1)).indicator
        (fun _ ↦ ((volume : Measure E).real (dyadicShell c r (j + 1)))⁻¹) x -
      (dyadicShell c r j).indicator
        (fun _ ↦ ((volume : Measure E).real (dyadicShell c r j))⁻¹) x) •
      ∫ y in (ball c ((2 : ℝ) ^ j * r))ᶜ, m y
  have hm_eq := shell_telescope_eq (c := c) hr hm_int hm.integral_eq_zero
  let c₁ : ℝ := 2 * (2 : ℝ) ^ ε
  let c₂ : ℝ := 2 * (4 : ℝ) ^ d * (1 - (2 : ℝ) ^ (-ε))⁻¹
  let lam₁ : ℕ → ℝ := fun k ↦ c₁ * M * (2 : ℝ) ^ (-(k : ℝ) * ε)
  let lam₂ : ℕ → ℝ := fun j ↦ c₂ * M * (2 : ℝ) ^ (-(j : ℝ) * ε)
  have hdec₁ : IsAtomicHardyDecomp (volume : Measure E) q (fun x ↦ ∑' k, g k x) lam₁
      (fun k ↦ (lam₁ k)⁻¹ • g k) :=
    ⟨(hsum_geom.mul_left (c₁ * M)).congr fun k ↦ (abs_of_pos (by positivity : 0 < lam₁ k)).symm,
      fun k ↦ isBallHardyAtom_shellLocal hq hm hM_pos k,
      .of_forall fun x ↦ tsum_congr fun k ↦ by
        simp [smul_smul, mul_inv_cancel₀ (by positivity : lam₁ k ≠ 0)]⟩
  have hdec₂ : IsAtomicHardyDecomp (volume : Measure E) q (fun x ↦ ∑' j, b j x) lam₂
      (fun j ↦ (lam₂ j)⁻¹ • b j) :=
    ⟨(hsum_geom.mul_left (c₂ * M)).congr fun j ↦ (abs_of_pos (by positivity : 0 < lam₂ j)).symm,
      fun j ↦ isBallHardyAtom_shellBridge hq hm hM_pos j,
      .of_forall fun x ↦ tsum_congr fun j ↦ by
        simp [smul_smul, mul_inv_cancel₀ (by positivity : lam₂ j ≠ 0)]⟩
  have hsum_enorm : ∀ (C₀ : ℝ), 0 < C₀ → ∑' k : ℕ, ‖C₀ * M * (2 : ℝ) ^ (-(k : ℝ) * ε)‖ₑ =
      ENNReal.ofReal (C₀ * M * (1 - (2 : ℝ) ^ (-ε))⁻¹) := fun C₀ hC₀ ↦ by
    have hpos : ∀ k : ℕ, 0 ≤ C₀ * M * (2 : ℝ) ^ (-(k : ℝ) * ε) := fun _ ↦ by positivity
    simp_rw [Real.eNorm_eq_ofReal (hpos _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg hpos (hsum_geom.mul_left _), tsum_mul_left, htsum_geom]
  refine ⟨hm_eq ▸ MemAtomicHardy.add hq ⟨_, _, hdec₁⟩ ⟨_, _, hdec₂⟩, ?_⟩
  rw [hm_eq]
  refine ((eAtomicHardyNorm_add_le hq _ _).trans
    (add_le_add hdec₁.eAtomicHardyNorm_le hdec₂.eAtomicHardyNorm_le)).trans_eq ?_
  rw [hsum_enorm c₁ (by dsimp [c₁]; positivity), hsum_enorm c₂ (by dsimp [c₂]; positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), hardyMoleculeAtomicConst_def]
  congr 1; dsimp [c₁, c₂]; ring

/-- Every `(1, q, ε)`-molecule (`1 ≤ q ≤ ∞`) belongs to `MemAtomicHardy volume q`. -/
theorem IsHardyMolecule.memAtomicHardy {q : ℝ≥0∞} (hq : 1 ≤ q) {ε : ℝ} {c : E} {r M : ℝ}
    {m : E → F} (hm : IsHardyMolecule q ε c r M m) : MemAtomicHardy (volume : Measure E) q m :=
  (isHardyMolecule_memAtomicHardy_and_norm_le hq hm).1

/-- Quantitative atomic Hardy norm bound for `(1, q, ε)`-molecules (`1 ≤ q ≤ ∞`). -/
theorem IsHardyMolecule.eAtomicHardyNorm_le {q : ℝ≥0∞} (hq : 1 ≤ q) {ε : ℝ} {c : E} {r M : ℝ}
    {m : E → F} (hm : IsHardyMolecule q ε c r M m) :
    eAtomicHardyNorm (volume : Measure E) q m ≤
      ENNReal.ofReal (hardyMoleculeAtomicConst (Module.finrank ℝ E) ε * M) :=
  (isHardyMolecule_memAtomicHardy_and_norm_le hq hm).2

/-- Existential molecular-to-atomic decomposition theorem: for `1 ≤ q ≤ ∞` and `0 < ε`, there
exists `C > 0` depending only on `E` and `ε` bounding `eAtomicHardyNorm` of every `(1, q, ε)`-
molecule by `ENNReal.ofReal (C * M)`. -/
theorem exists_eAtomicHardyNorm_le_of_isHardyMolecule {q : ℝ≥0∞} (hq : 1 ≤ q) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : E} {r M : ℝ} {m : E → F}, IsHardyMolecule q ε c r M m →
      MemAtomicHardy (volume : Measure E) q m ∧
        eAtomicHardyNorm (volume : Measure E) q m ≤ ENNReal.ofReal (C * M) :=
  ⟨hardyMoleculeAtomicConst (Module.finrank ℝ E) ε,
    hardyMoleculeAtomicConst_pos (Module.finrank ℝ E) hε,
    fun hm ↦ ⟨hm.memAtomicHardy hq, hm.eAtomicHardyNorm_le hq⟩⟩
end AtomicProof
end MolecularAtomicDecomposition

end MeasureTheory

/-! ### 3. Zero-Mean Schwartz Functions as Hardy Molecules (`prop:hm-schwartz-molecule`) -/

namespace SchwartzMap

section SchwartzMolecules
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For every zero-mean Schwartz function `f : 𝓢(E, F)`, exponent `q : ℝ≥0∞`, and `0 < ε`,
there exists `M ≥ 0` such that `f` is a `(1, q, ε)`-molecule centered at `0` of radius `1` with
constant `M`. -/
theorem exists_isHardyMolecule_of_integral_eq_zero (f : 𝓢(E, F))
    (hmean : ∫ x, (f : E → F) x = 0) (q : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ IsHardyMolecule q ε (0 : E) 1 M (f : E → F) := by
  set d := Module.finrank ℝ E
  set N : ℕ := d + Nat.ceil ε
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := f.decay 0 0
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := f.decay N 0
  set V₁ : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  set M : ℝ := max (C₀ * V₁) (C₁ * (2 : ℝ) ^ d * V₁)
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hcore_pt : ∀ x : E, ‖(f : E → F) x‖ ≤ C₀ := fun x ↦ by
    simpa [norm_iteratedFDeriv_zero] using hC₀ x
  have hdecay_pt : ∀ x : E, ‖x‖ ^ N * ‖(f : E → F) x‖ ≤ C₁ := fun x ↦ by
    simpa [norm_iteratedFDeriv_zero] using hC₁ x
  have hinf : IsHardyMolecule ∞ ε (0 : E) 1 M (f : E → F) := by
    refine ⟨hε, one_pos, hM_nn, f.integrable, hmean, ?_, fun k ↦ ?_⟩
    · have hB0 := isOpen_ball.measure_pos (volume : Measure E) ⟨(0 : E), mem_ball_self one_pos⟩
      have hBtop : (volume : Measure E) (ball (0 : E) 1) < ∞ := measure_ball_lt_top
      have h1 : eLpNorm (f : E → F) ∞ ((volume : Measure E).restrict (ball (0 : E) 1)) ≤
          ENNReal.ofReal C₀ := by
        simpa using eLpNorm_le_of_ae_bound (μ := (volume : Measure E).restrict (ball (0 : E) 1))
          (p := ∞) f.continuous.aestronglyMeasurable.restrict (.of_forall hcore_pt)
      refine h1.trans ?_
      simp only [ENNReal.div_top, ENNReal.toReal_zero, zero_sub, ENNReal.rpow_neg_one]
      have hV1_eq : ENNReal.ofReal V₁ = (volume : Measure E) (ball (0 : E) 1) := by
        dsimp only [V₁]; rw [measureReal_def, ENNReal.ofReal_toReal hBtop.ne]
      calc ENNReal.ofReal C₀
          = ENNReal.ofReal (C₀ * V₁) * ((volume : Measure E) (ball (0 : E) 1))⁻¹ := by
              rw [ENNReal.ofReal_mul hC₀_pos.le, hV1_eq, mul_assoc,
                ENNReal.mul_inv_cancel hB0.ne' hBtop.ne, mul_one]
        _ ≤ ENNReal.ofReal M * ((volume : Measure E) (ball (0 : E) 1))⁻¹ :=
              mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
    · set U := ball (0 : E) ((2 : ℝ) ^ (k + 1) * 1) \ ball (0 : E) ((2 : ℝ) ^ k * 1)
      have hpt : ∀ᵐ x ∂((volume : Measure E).restrict U),
          ‖(f : E → F) x‖ ≤ C₁ * ((2 : ℝ) ^ k) ^ (-(N : ℝ)) := by
        rw [ae_restrict_iff' (measurableSet_ball.diff measurableSet_ball)]
        refine .of_forall fun x hx ↦ ?_
        have hx_ge : (2 : ℝ) ^ k ≤ ‖x‖ := by
          simpa [dist_zero_right] using not_lt.mp (mem_ball.not.mp hx.2)
        have hx_pow : ((2 : ℝ) ^ k) ^ N ≤ ‖x‖ ^ N := pow_le_pow_left₀ (by positivity) hx_ge N
        have hfx : ‖(f : E → F) x‖ ≤ C₁ / ((2 : ℝ) ^ k) ^ N :=
          (le_div_iff₀ (by positivity)).mpr <|
            (mul_le_mul_of_nonneg_left hx_pow (norm_nonneg _)).trans
              (by rw [mul_comm]; exact hdecay_pt x)
        refine hfx.trans_eq ?_
        rw [div_eq_mul_inv, Real.rpow_neg (by positivity), Real.rpow_natCast]
      have h1 : eLpNorm (f : E → F) ∞ ((volume : Measure E).restrict U) ≤
          ENNReal.ofReal (C₁ * ((2 : ℝ) ^ k) ^ (-(N : ℝ))) := by
        simpa using eLpNorm_le_of_ae_bound (μ := (volume : Measure E).restrict U) (p := ∞)
          f.continuous.aestronglyMeasurable.restrict hpt
      refine h1.trans ?_
      simp only [ENNReal.div_top, ENNReal.toReal_zero, zero_sub, ENNReal.rpow_neg_one]
      have hBpos := isOpen_ball.measure_pos (volume : Measure E)
        ⟨(0 : E), mem_ball_self (by positivity : 0 < (2 : ℝ) ^ (k + 1) * 1)⟩
      have hBtop : (volume : Measure E) (ball (0 : E) ((2 : ℝ) ^ (k + 1) * 1)) < ∞ :=
        measure_ball_lt_top
      have hvol : (volume : Measure E) (ball (0 : E) ((2 : ℝ) ^ (k + 1) * 1)) =
          ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ d * V₁) := by
        rw [mul_one, Measure.addHaar_ball_of_pos volume (0 : E) (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp only [V₁]
        rw [measureReal_def,
          ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : E)) (r := 1)).ne]
      rw [← mul_one (ENNReal.ofReal (C₁ * ((2 : ℝ) ^ k) ^ (-(N : ℝ)))),
        ← ENNReal.mul_inv_cancel hBpos.ne' hBtop.ne, ← mul_assoc, hvol,
        ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have hε_le : ε ≤ (Nat.ceil ε : ℝ) := Nat.le_ceil ε
      have hpow_le : ((2 : ℝ) ^ k) ^ (-(N : ℝ)) * ((2 : ℝ) ^ (k + 1)) ^ d ≤
          (2 : ℝ) ^ d * (2 : ℝ) ^ (-(k : ℝ) * ε) := by
        have h1eq : ((2 : ℝ) ^ (k + 1)) ^ d = ((2 : ℝ) ^ k) ^ d * (2 : ℝ) ^ d := by
          rw [pow_succ, mul_pow]
        have h2eq : ((2 : ℝ) ^ k) ^ (-(N : ℝ)) * ((2 : ℝ) ^ k) ^ d =
            (2 : ℝ) ^ (-(k : ℝ) * (Nat.ceil ε : ℝ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ k) d, ← Real.rpow_add (by positivity),
            ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two]
          congr 1; simp only [N, Nat.cast_add]; ring
        rw [h1eq, ← mul_assoc, h2eq, mul_comm _ ((2 : ℝ) ^ d)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le one_le_two
          (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      calc C₁ * ((2 : ℝ) ^ k) ^ (-(N : ℝ)) * (((2 : ℝ) ^ (k + 1)) ^ d * V₁)
          = C₁ * (((2 : ℝ) ^ k) ^ (-(N : ℝ)) * ((2 : ℝ) ^ (k + 1)) ^ d) * V₁ := by ring
        _ ≤ C₁ * ((2 : ℝ) ^ d * (2 : ℝ) ^ (-(k : ℝ) * ε)) * V₁ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le hC₁_pos.le) ENNReal.toReal_nonneg
        _ = (C₁ * (2 : ℝ) ^ d * V₁) * (2 : ℝ) ^ (-(k : ℝ) * ε) := by ring
        _ ≤ M * (2 : ℝ) ^ (-(k : ℝ) * ε) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  rcases eq_or_ne q 0 with rfl | hq0
  · refine ⟨M, hM_nn, hε, one_pos, hM_nn, f.integrable, hmean,
      by rw [eLpNorm_exponent_zero f.continuous.aestronglyMeasurable.restrict]; exact zero_le,
      fun _ ↦ by
        rw [eLpNorm_exponent_zero f.continuous.aestronglyMeasurable.restrict]; exact zero_le⟩
  · exact ⟨M, hM_nn, hinf.mono_exponent (pos_iff_ne_zero.mpr hq0) le_top⟩

/-- Every zero-mean Schwartz function `f : 𝓢(E, F)` belongs to `MemAtomicHardy volume q` for
every `1 ≤ q ≤ ∞`. -/
theorem memAtomicHardy_of_integral_eq_zero [Nontrivial E] [CompleteSpace F]
    (f : 𝓢(E, F)) (hmean : ∫ x, (f : E → F) x = 0) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    MemAtomicHardy (volume : Measure E) q (f : E → F) := by
  obtain ⟨_, _, hmol⟩ := f.exists_isHardyMolecule_of_integral_eq_zero hmean q one_pos
  exact hmol.memAtomicHardy hq
end SchwartzMolecules

end SchwartzMap

namespace MeasureTheory

/-! ### 4. Concrete Non-Degenerate Molecule Witness on `(ℝ, volume)`
(`prop:hm-gaussian-witness`) -/

section ConcreteMoleculeWitness

/-- The smooth odd Gaussian derivative `x ↦ x * Real.exp (-(x ^ 2))` on `ℝ`, a non-compactly
supported `(1, 2, 1)`-molecule that is not a single Hardy atom. -/
noncomputable def gaussianOddMolecule (x : ℝ) : ℝ := x * Real.exp (-(x ^ 2))

/-- Definitional unfolding of `MeasureTheory.gaussianOddMolecule`. -/
theorem gaussianOddMolecule_def (x : ℝ) :
    gaussianOddMolecule x = x * Real.exp (-(x ^ 2)) := by rfl

private lemma abs_gaussianOddMolecule_le_one (x : ℝ) : |gaussianOddMolecule x| ≤ 1 := by
  rw [gaussianOddMolecule, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr
    (by nlinarith [Real.add_one_le_exp (x ^ 2), sq_nonneg (|x| - 1), sq_abs x])

private lemma abs_gaussianOddMolecule_le_four_mul_rpow {x : ℝ} (hx : x ≠ 0) :
    |gaussianOddMolecule x| ≤ 4 * |x| ^ (-(3 : ℝ)) := by
  rw [gaussianOddMolecule, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg]
  have hsq : (x ^ 2 / 2 + 1) ^ 2 ≤ Real.exp (x ^ 2) := by
    have h1 : x ^ 2 / 2 + 1 ≤ Real.exp (x ^ 2 / 2) := Real.add_one_le_exp (x ^ 2 / 2)
    calc (x ^ 2 / 2 + 1) ^ 2
        ≤ (Real.exp (x ^ 2 / 2)) ^ 2 := by nlinarith [Real.exp_pos (x ^ 2 / 2)]
      _ = Real.exp (x ^ 2) := by rw [sq, ← Real.exp_add]; ring_nf
  have hinv : (Real.exp (x ^ 2))⁻¹ ≤ 4 / x ^ 4 := by
    rw [show 4 / x ^ 4 = (x ^ 4 / 4)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (x ^ 2)])
  have hpow3 : |x| ^ (-(3 : ℝ)) = (|x| ^ 3)⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg x), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow3]
  refine (mul_le_mul_of_nonneg_left hinv (abs_nonneg x)).trans_eq ?_
  have hxa : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  rw [← hxa]; field_simp [abs_ne_zero.mpr hx]

/-- `gaussianOddMolecule` is a `(1, 2, 1)`-molecule on `(ℝ, volume)` centered at `0` with radius
`1` and constant `16`. -/
theorem isHardyMolecule_gaussianOddMolecule :
    IsHardyMolecule 2 1 (0 : ℝ) 1 16 gaussianOddMolecule := by
  have hcont : Continuous gaussianOddMolecule :=
    continuous_id.mul (Real.continuous_exp.comp (continuous_pow 2).neg)
  have hint : Integrable gaussianOddMolecule (volume : Measure ℝ) := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← lintegral_add_compl _ isClosed_closedBall.measurableSet
      (s := closedBall (0 : ℝ) 1)]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · exact ((setLIntegral_mono' isClosed_closedBall.measurableSet fun x _ ↦
        (ofReal_norm _).symm.trans_le ((ENNReal.ofReal_le_ofReal
          (by simpa [Real.norm_eq_abs] using abs_gaussianOddMolecule_le_one x)).trans_eq
          ENNReal.ofReal_one)).trans_eq (by rw [setLIntegral_const, one_mul])).trans_lt
        measure_closedBall_lt_top
    · rw [show (closedBall (0 : ℝ) 1)ᶜ = {x : ℝ | 1 < ‖x‖} by ext x; simp]
      have htail := Measure.setLIntegral_ofReal_norm_rpow_neg_le (volume : Measure ℝ)
        (s := 3) (by simp) one_pos
      refine (le_trans ?_ (mul_le_mul_right htail (ENNReal.ofReal 4))).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top))
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (isOpen_lt continuous_const continuous_norm).measurableSet
        fun x hx ↦ ?_
      have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx; linarith
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal
        (by simpa [Real.norm_eq_abs] using abs_gaussianOddMolecule_le_four_mul_rpow hx0))
  have hmean : ∫ x : ℝ, gaussianOddMolecule x = 0 := by
    have hneg := ((Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding).integral_map
      (μ := (volume : Measure ℝ)) gaussianOddMolecule
    change ∫ y, gaussianOddMolecule y ∂Measure.map Neg.neg volume =
      ∫ x, gaussianOddMolecule (-x) at hneg
    rw [Measure.map_neg_eq_self] at hneg
    have hodd : (fun x : ℝ ↦ gaussianOddMolecule (-x)) = fun x ↦ -gaussianOddMolecule x := by
      ext x; simp [gaussianOddMolecule]
    rw [hodd, integral_neg] at hneg; linarith
  have hvol_ball : ∀ R : ℝ, 0 < R →
      (volume : Measure ℝ) (ball (0 : ℝ) R) = ENNReal.ofReal (2 * R) :=
    fun R _ ↦ by rw [Real.ball_eq_Ioo, Real.volume_Ioo]; congr 1; ring
  have hsplit : ∀ R : ℝ, 0 < R → (volume : Measure ℝ) (ball (0 : ℝ) R) ^ ((2 : ℝ)⁻¹) =
      (volume : Measure ℝ) (ball (0 : ℝ) R) *
        (volume : Measure ℝ) (ball (0 : ℝ) R) ^ ((1 / (2 : ℝ≥0∞)).toReal - 1) := fun R hR ↦ by
    have hpos := isOpen_ball.measure_pos (volume : Measure ℝ) ⟨0, mem_ball_self hR⟩
    conv_lhs => rw [show (2 : ℝ)⁻¹ = 1 + ((1 / (2 : ℝ≥0∞)).toReal - 1) by simp [one_div]]
    rw [ENNReal.rpow_add _ _ hpos.ne' measure_ball_lt_top.ne, ENNReal.rpow_one]
  refine ⟨one_pos, one_pos, by norm_num, hint, hmean, ?_, fun k ↦ ?_⟩
  · have h1 := eLpNorm_le_of_ae_bound (μ := (volume : Measure ℝ).restrict (ball (0 : ℝ) 1))
      (p := 2) hcont.aestronglyMeasurable.restrict
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_gaussianOddMolecule_le_one x)
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, mul_comm, hsplit 1 one_pos,
      ← mul_assoc] at h1
    refine h1.trans (mul_le_mul_left ?_ _)
    rw [hvol_ball 1 one_pos, ← ENNReal.ofReal_mul zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · set U := ball (0 : ℝ) ((2 : ℝ) ^ (k + 1) * 1) \ ball (0 : ℝ) ((2 : ℝ) ^ k * 1)
    have hpt : ∀ᵐ x ∂((volume : Measure ℝ).restrict U),
        ‖gaussianOddMolecule x‖ ≤ 4 * ((2 : ℝ) ^ k) ^ (-(3 : ℝ)) := by
      rw [ae_restrict_iff' (measurableSet_ball.diff measurableSet_ball)]
      refine .of_forall fun x hx ↦ ?_
      have hx_ge : (2 : ℝ) ^ k ≤ |x| := by simpa using not_lt.mp (mem_ball.not.mp hx.2)
      have hx0 : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hx_ge)
      have h4 := abs_gaussianOddMolecule_le_four_mul_rpow hx0
      rw [← Real.norm_eq_abs] at h4
      exact h4.trans <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hx_ge (by norm_num)) (by norm_num)
    have h1 := eLpNorm_le_of_ae_bound (μ := (volume : Measure ℝ).restrict U) (p := 2)
      hcont.aestronglyMeasurable.restrict hpt
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, mul_comm] at h1
    refine h1.trans <| (mul_le_mul_right (ENNReal.rpow_le_rpow (measure_mono Set.sdiff_subset)
      (by positivity)) _).trans ?_
    rw [hsplit _ (by positivity), ← mul_assoc, hvol_ball _ (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h3 : ((2 : ℝ) ^ k) ^ (-(3 : ℝ)) = (((2 : ℝ) ^ k) ^ 3)⁻¹ := by
      rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hk1 : (2 : ℝ) ^ (-(k : ℝ) * 1) = ((2 : ℝ) ^ k)⁻¹ := by
      rw [mul_one, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    rw [h3, hk1, mul_one]
    have hinv_le : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have hpos2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have heq : 4 * (((2 : ℝ) ^ k) ^ 3)⁻¹ * (2 * (2 : ℝ) ^ (k + 1)) =
        16 * ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ := by
      rw [pow_succ]; field_simp [hpos2k.ne']; ring
    rw [heq]; exact mul_le_of_le_one_right (by positivity) hinv_le

/-- `gaussianOddMolecule` is not supported in any bounded ball, hence is not a `(1, 2)`-atom. -/
theorem not_isBallHardyAtom_gaussianOddMolecule :
    ¬ IsBallHardyAtom (volume : Measure ℝ) 2 gaussianOddMolecule := by
  rintro ⟨_, c, r, _, _, _, hsupp, _, _⟩
  set x : ℝ := max (|c| + r + 1) 1
  have hx_not : x ∉ ball c r := by
    rw [mem_ball, Real.dist_eq, not_lt]
    have h1 : |c| + r + 1 ≤ x := le_max_left _ _; have h2 : c ≤ |c| := le_abs_self c
    rw [abs_of_pos (by linarith)]; linarith
  exact (mul_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) (Real.exp_pos _)).ne'
    (hsupp x hx_not)

/-- `gaussianOddMolecule` lies in `MemAtomicHardy volume 2`. -/
theorem memAtomicHardy_gaussianOddMolecule :
    MemAtomicHardy (volume : Measure ℝ) 2 gaussianOddMolecule :=
  isHardyMolecule_gaussianOddMolecule.memAtomicHardy (by norm_num)

/-- Strict positivity of `eAtomicHardyNorm volume 2 gaussianOddMolecule`. -/
theorem eAtomicHardyNorm_gaussianOddMolecule_pos :
    0 < eAtomicHardyNorm (volume : Measure ℝ) 2 gaussianOddMolecule := by
  refine lt_of_lt_of_le ?_ (eLpNorm_one_le_eAtomicHardyNorm (by norm_num) gaussianOddMolecule)
  rw [eLpNorm_one_eq_lintegral_eNorm isHardyMolecule_gaussianOddMolecule.integrable.1]
  have hlow : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ)⁻¹ * Real.exp (-1)) *
      (volume : Measure ℝ) (Ioo (2⁻¹ : ℝ) 1) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (by rw [Real.volume_Ioo]; norm_num)
  refine hlow.trans_le ((by rw [setLIntegral_const] :
    ENNReal.ofReal ((2 : ℝ)⁻¹ * Real.exp (-1)) * (volume : Measure ℝ) (Ioo (2⁻¹ : ℝ) 1) =
      ∫⁻ _ in Ioo (2⁻¹ : ℝ) 1, ENNReal.ofReal ((2 : ℝ)⁻¹ * Real.exp (-1))).trans_le ?_)
  refine (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_).trans
    (setLIntegral_le_lintegral _ _)
  rw [← ofReal_norm (gaussianOddMolecule x)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.norm_eq_abs, gaussianOddMolecule,
    abs_of_pos (mul_pos (by linarith [hx.1]) (Real.exp_pos _))]
  exact mul_le_mul hx.1.le (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2])) (by positivity)
    (by linarith [hx.1])

/-- Existence witness: a non-atomic `(1, 2, 1)`-molecule in `MemAtomicHardy volume 2` with
positive finite atomic Hardy norm. -/
theorem exists_isHardyMolecule_not_isBallHardyAtom_real :
    ∃ m : ℝ → ℝ, IsHardyMolecule 2 1 (0 : ℝ) 1 16 m ∧
      ¬ IsBallHardyAtom (volume : Measure ℝ) 2 m ∧ MemAtomicHardy (volume : Measure ℝ) 2 m ∧
      0 < eAtomicHardyNorm (volume : Measure ℝ) 2 m ∧
      eAtomicHardyNorm (volume : Measure ℝ) 2 m < ∞ :=
  ⟨gaussianOddMolecule, isHardyMolecule_gaussianOddMolecule,
    not_isBallHardyAtom_gaussianOddMolecule, memAtomicHardy_gaussianOddMolecule,
    eAtomicHardyNorm_gaussianOddMolecule_pos,
    eAtomicHardyNorm_lt_top_iff_memAtomicHardy.2 memAtomicHardy_gaussianOddMolecule⟩

end ConcreteMoleculeWitness

end MeasureTheory
