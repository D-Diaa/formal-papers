/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.FormEigenvalues
public import PaperLib.Analysis.UnboundedOperator.QuarticOscillator1D

import PaperLib.Analysis.Sobolev.DirichletSine1D
import PaperLib.Analysis.Sobolev.RealLine
import PaperLib.Analysis.Sobolev.RealLineH2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Sets.Opens
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Canonical Eigenvalues and Dirichlet Weyl Lower Bound for the 1D Quartic Oscillator

Constructs the canonical discrete eigenvalue sequence of the one-dimensional quartic anharmonic
oscillator `H_{m,λ} = -(2 m)⁻¹ d²/dx² + λ x⁴` on `L²(ℝ; ℂ)` (`m, λ > 0`), defines the exact
semiclassical phase-space Weyl constants, and establishes the asymptotic Weyl counting lower bound
via Dirichlet sine-mode bracketing on a uniform partition of the classically allowed region.

All results are proved under standard Lean axioms.

## Main declarations

- `MagneticSchrodinger.not_finiteDimensional_Lp_complex_real`: `L²(ℝ; ℂ)` is infinite-dimensional.
- `MagneticSchrodinger.quarticOscillatorEigenvalue`,
  `MagneticSchrodinger.quarticOscillatorEigenvalue_def`,
  `MagneticSchrodinger.exists_hilbertBasis_quarticOscillator1D`,
  `MagneticSchrodinger.monotone_quarticOscillatorEigenvalue`,
  `MagneticSchrodinger.quarticOscillatorEigenvalue_pos`,
  `MagneticSchrodinger.tendsto_quarticOscillatorEigenvalue_atTop`,
  `MagneticSchrodinger.quarticOscillatorEigenvalue_eq_of_monotone_eigenbasis`: canonical
  nondecreasing eigenvalue enumeration, orthonormal eigenbasis, and uniqueness.
- `MagneticSchrodinger.quarticWeylUnitConstant`, `MagneticSchrodinger.quarticWeylCountCoeff`,
  `MagneticSchrodinger.quarticWeylEigenvalueCoeff` (with `_def` and `_pos` lemmas): exact
  phase-space Weyl constants `c₀ = π⁻¹ ∫_{-1}^1 √(1 - t⁴) dt`,
  `C_N(m, λ) = √(2 m) λ^{-1/4} c₀`, and `C_E(m, λ) = C_N(m, λ)^{-4/3}`.
- `MagneticSchrodinger.eventually_le_eigenvalueCount_quarticOscillator1D_div_rpow`:
  asymptotic Weyl counting lower bound `C_N(m, λ) - ε ≤ N(Λ) / Λ^{3/4}` for all sufficiently
  large `Λ`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace MagneticSchrodinger

/-! ### Section 1: Infinite Dimensionality of `L²(ℝ; ℂ)` and Canonical Eigenvalues -/

private def unitIntervalIndicatorLp (n : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_Ico : MeasurableSet (Ico (n : ℝ) (n + 1)))
    (by rw [Real.volume_Ico]; simp) (1 : ℂ)

private theorem orthonormal_unitIntervalIndicatorLp :
    Orthonormal ℂ unitIntervalIndicatorLp := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have hm := indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
    (hs := (measurableSet_Ico : MeasurableSet (Ico (m : ℝ) (m + 1))))
    (hμs := by rw [Real.volume_Ico]; simp) (c := (1 : ℂ))
  have hn := indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
    (hs := (measurableSet_Ico : MeasurableSet (Ico (n : ℝ) (n + 1))))
    (hμs := by rw [Real.volume_Ico]; simp) (c := (1 : ℂ))
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    have hae : (fun x : ℝ ↦ inner ℂ (unitIntervalIndicatorLp m x)
        (unitIntervalIndicatorLp m x)) =ᵐ[volume]
        (Ico (m : ℝ) (m + 1)).indicator (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [hm] with x hx
      change inner ℂ (indicatorConstLp 2 measurableSet_Ico _ (1 : ℂ) x)
        (indicatorConstLp 2 measurableSet_Ico _ (1 : ℂ) x) = _
      rw [hx]
      by_cases hxm : x ∈ Ico (m : ℝ) (m + 1) <;> simp [hxm]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ico, setIntegral_const,
      Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
    simp
  · simp only [hmn, ↓reduceIte]
    have hdisj : Disjoint (Ico (m : ℝ) (m + 1)) (Ico (n : ℝ) (n + 1)) := by
      rw [Set.disjoint_left]
      intro x hxm hxn
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hle : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [hxm.2, hxn.1]
      · have hle : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [hxn.2, hxm.1]
    have hae : (fun x : ℝ ↦ inner ℂ (unitIntervalIndicatorLp m x)
        (unitIntervalIndicatorLp n x)) =ᵐ[volume]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [hm, hn] with x hxm hxn
      change inner ℂ (indicatorConstLp 2 measurableSet_Ico _ (1 : ℂ) x)
        (indicatorConstLp 2 measurableSet_Ico _ (1 : ℂ) x) = 0
      rw [hxm, hxn]
      by_cases h1 : x ∈ Ico (m : ℝ) (m + 1)
      · have h2 : x ∉ Ico (n : ℝ) (n + 1) := Set.disjoint_left.mp hdisj h1
        simp [h1, h2]
      · simp [h1]
    rw [integral_congr_ae hae, integral_zero]

/-- The complex Hilbert space `L²(ℝ; ℂ)` is infinite-dimensional. -/
theorem not_finiteDimensional_Lp_complex_real :
    ¬ FiniteDimensional ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  intro hfd
  let d := Module.finrank ℂ (Lp ℂ 2 (volume : Measure ℝ))
  have hli : LinearIndependent ℂ (fun i : Fin (d + 1) ↦ unitIntervalIndicatorLp i.1) :=
    orthonormal_unitIntervalIndicatorLp.linearIndependent.comp _ Fin.val_injective
  have hle := hli.fintype_card_le_finrank
  simp [d] at hle

/-- Canonical nondecreasing eigenvalue sequence of the 1D quartic anharmonic oscillator
`quarticOscillator1D m lam` (`m, lam > 0`), counting multiplicity. -/
def quarticOscillatorEigenvalue (m lam : ℝ) (hm : 0 < m) (hlam : 0 < lam) : ℕ → ℝ :=
  formEigenvalue QuarticW12.toLp (quarticForm m lam)
    not_finiteDimensional_Lp_complex_real QuarticW12.toLp_injective
    QuarticW12.denseRange_toLp QuarticW12.isCompactOperator_toLp
    (quarticForm_herm m lam) (isSesqCoercive_quarticForm hm hlam)

/-- Unfolding identity for `quarticOscillatorEigenvalue`. -/
theorem quarticOscillatorEigenvalue_def (m lam : ℝ) (hm : 0 < m) (hlam : 0 < lam) :
    quarticOscillatorEigenvalue m lam hm hlam =
      formEigenvalue QuarticW12.toLp (quarticForm m lam)
        not_finiteDimensional_Lp_complex_real QuarticW12.toLp_injective
        QuarticW12.denseRange_toLp QuarticW12.isCompactOperator_toLp
        (quarticForm_herm m lam) (isSesqCoercive_quarticForm hm hlam) := by rfl

/-- Existence of an orthonormal eigenbasis of `L²(ℝ; ℂ)` for `quarticOscillator1D m lam`
realizing `quarticOscillatorEigenvalue m lam hm hlam`. -/
theorem exists_hilbertBasis_quarticOscillator1D {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    ∃ (e : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ))),
      (∀ n, ∃ h : e n ∈ (quarticOscillator1D m lam).domain,
        quarticOscillator1D m lam ⟨e n, h⟩ =
          (quarticOscillatorEigenvalue m lam hm hlam n : ℂ) • e n) := by
  obtain ⟨e, _, _, heig, _⟩ := exists_hilbertBasis_formEigenvalue
    not_finiteDimensional_Lp_complex_real QuarticW12.toLp_injective
    QuarticW12.denseRange_toLp QuarticW12.isCompactOperator_toLp
    (quarticForm_herm m lam) (isSesqCoercive_quarticForm hm hlam)
  refine ⟨e, fun n ↦ ?_⟩
  obtain ⟨h, heq⟩ := heig n
  revert h heq
  rw [← quarticOscillator1D_def m lam]
  intro h heq
  exact ⟨h, by simpa only [quarticOscillatorEigenvalue_def] using heq⟩

/-- The canonical quartic oscillator eigenvalue sequence is monotone nondecreasing. -/
theorem monotone_quarticOscillatorEigenvalue {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    Monotone (quarticOscillatorEigenvalue m lam hm hlam) :=
  monotone_formEigenvalue not_finiteDimensional_Lp_complex_real QuarticW12.toLp_injective
    QuarticW12.denseRange_toLp QuarticW12.isCompactOperator_toLp
    (quarticForm_herm m lam) (isSesqCoercive_quarticForm hm hlam)

/-- Every canonical eigenvalue of `quarticOscillator1D m lam` is strictly positive. -/
theorem quarticOscillatorEigenvalue_pos {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) (n : ℕ) :
    0 < quarticOscillatorEigenvalue m lam hm hlam n :=
  formEigenvalue_pos not_finiteDimensional_Lp_complex_real QuarticW12.toLp_injective
    QuarticW12.denseRange_toLp QuarticW12.isCompactOperator_toLp
    (quarticForm_herm m lam) (isSesqCoercive_quarticForm hm hlam) n

/-- The canonical quartic oscillator eigenvalue sequence diverges to `+∞`. -/
theorem tendsto_quarticOscillatorEigenvalue_atTop {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    Tendsto (quarticOscillatorEigenvalue m lam hm hlam) atTop atTop :=
  tendsto_formEigenvalue_atTop not_finiteDimensional_Lp_complex_real QuarticW12.toLp_injective
    QuarticW12.denseRange_toLp QuarticW12.isCompactOperator_toLp
    (quarticForm_herm m lam) (isSesqCoercive_quarticForm hm hlam)

/-- Uniqueness of the monotone eigenbasis enumeration for `quarticOscillator1D m lam`. -/
theorem quarticOscillatorEigenvalue_eq_of_monotone_eigenbasis
    {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    {e : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ))} {E : ℕ → ℝ}
    (hE_mono : Monotone E) (hE_pos : ∀ n, 0 < E n) (hE_top : Tendsto E atTop atTop)
    (heig : ∀ n, ∃ h : e n ∈ (quarticOscillator1D m lam).domain,
      quarticOscillator1D m lam ⟨e n, h⟩ = (E n : ℂ) • e n) :
    quarticOscillatorEigenvalue m lam hm hlam = E := by
  have hv : ∀ n, ∃ v : QuarticW12, QuarticW12.toLp v = e n ∧
      ∀ u : QuarticW12, quarticForm m lam u v = (E n : ℂ) * ⟪QuarticW12.toLp u, e n⟫_ℂ := by
    intro n
    obtain ⟨hn, heqn⟩ := heig n
    revert hn heqn
    rw [quarticOscillator1D_def m lam]
    intro hn heqn
    obtain ⟨v, hv_map, hv_form⟩ :=
      exists_preimage_formOperator QuarticW12.toLp_injective QuarticW12.denseRange_toLp ⟨e n, hn⟩
    refine ⟨v, hv_map, fun u ↦ ?_⟩
    rw [hv_form u, heqn, inner_smul_right]
  choose v hv_map hv_form using hv
  exact formEigenvalue_eq_of_monotone_eigenbasis not_finiteDimensional_Lp_complex_real
    QuarticW12.toLp_injective QuarticW12.denseRange_toLp QuarticW12.isCompactOperator_toLp
    (quarticForm_herm m lam) (isSesqCoercive_quarticForm hm hlam)
    hE_mono hE_pos hE_top hv_map hv_form

/-! ### Section 2: Exact Weyl Phase-Space Constants -/

/-- The dimensionless 1D quartic phase-space constant
`c₀ = π⁻¹ ∫_{-1}^1 √(1 - t⁴) dt`. -/
def quarticWeylUnitConstant : ℝ :=
  (Real.pi)⁻¹ * ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 4)

/-- Unfolding identity for `quarticWeylUnitConstant`. -/
@[simp] theorem quarticWeylUnitConstant_def :
    quarticWeylUnitConstant = (Real.pi)⁻¹ * ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 4) := by rfl

/-- The dimensionless quartic Weyl constant `quarticWeylUnitConstant` is strictly positive. -/
theorem quarticWeylUnitConstant_pos : 0 < quarticWeylUnitConstant := by
  rw [quarticWeylUnitConstant_def]
  refine mul_pos (inv_pos.mpr Real.pi_pos) ?_
  refine intervalIntegral.integral_pos (by norm_num)
    (Continuous.continuousOn (by fun_prop))
    (fun t _ ↦ Real.sqrt_nonneg _)
    ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num

/-- The Weyl counting-function coefficient `C_N(m, λ) = √(2m) λ^{-1/4} c₀`. -/
def quarticWeylCountCoeff (m lam : ℝ) : ℝ :=
  Real.sqrt (2 * m) * lam ^ (-(1 / 4 : ℝ)) * quarticWeylUnitConstant

/-- Unfolding identity for `quarticWeylCountCoeff`. -/
@[simp] theorem quarticWeylCountCoeff_def (m lam : ℝ) :
    quarticWeylCountCoeff m lam =
      Real.sqrt (2 * m) * lam ^ (-(1 / 4 : ℝ)) * quarticWeylUnitConstant := by rfl

/-- The Weyl counting-function coefficient `quarticWeylCountCoeff m lam` is strictly positive for
`m, lam > 0`. -/
theorem quarticWeylCountCoeff_pos {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    0 < quarticWeylCountCoeff m lam :=
  mul_pos
    (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos hlam _))
    quarticWeylUnitConstant_pos

/-- The Weyl eigenvalue asymptotic coefficient `C_E(m, λ) = C_N(m, λ)^{-4/3}`. -/
def quarticWeylEigenvalueCoeff (m lam : ℝ) : ℝ :=
  (quarticWeylCountCoeff m lam) ^ (-(4 / 3 : ℝ))

/-- Unfolding identity for `quarticWeylEigenvalueCoeff`. -/
@[simp] theorem quarticWeylEigenvalueCoeff_def (m lam : ℝ) :
    quarticWeylEigenvalueCoeff m lam = (quarticWeylCountCoeff m lam) ^ (-(4 / 3 : ℝ)) := by rfl

/-- The Weyl eigenvalue coefficient `quarticWeylEigenvalueCoeff m lam` is strictly positive for
`m, lam > 0`. -/
theorem quarticWeylEigenvalueCoeff_pos {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    0 < quarticWeylEigenvalueCoeff m lam :=
  Real.rpow_pos_of_pos (quarticWeylCountCoeff_pos hm hlam) _

/-! ### Section 3: Lower Riemann-Sum Convergence on `[-1, 1]` -/

private theorem rpow_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = x := by
  calc (x ^ ((1 : ℝ) / 4)) ^ (4 : ℕ)
      = (x ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) := by norm_cast
    _ = x ^ (((1 : ℝ) / 4) * 4) := (Real.rpow_mul hx _ _).symm
    _ = x := by norm_num

private theorem pow_four_eq_abs_pow_four (x : ℝ) : x ^ (4 : ℕ) = |x| ^ (4 : ℕ) := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]

private theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have hle {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      Real.sqrt y - Real.sqrt x ≤ Real.sqrt (y - x) := by
    rw [sub_le_iff_le_add]
    have hsq : (Real.sqrt (y - x) + Real.sqrt x) ^ 2 =
        y + 2 * Real.sqrt (y - x) * Real.sqrt x := by
      rw [add_sq, Real.sq_sqrt (sub_nonneg.mpr hxy), Real.sq_sqrt hx]; ring
    have hnonneg : 0 ≤ 2 * Real.sqrt (y - x) * Real.sqrt x := by positivity
    nlinarith [Real.sq_sqrt (hx.trans hxy), Real.sqrt_nonneg (y - x), Real.sqrt_nonneg x]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact hle ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle hb hba

private theorem abs_pow_four_sub_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |a ^ 4 - b ^ 4| ≤ 4 * |a - b| := by
  have hfac : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
  rw [hfac, abs_mul]
  have hsum_nonneg : 0 ≤ a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by positivity
  rw [abs_of_nonneg hsum_nonneg, mul_comm]
  have hsum_le : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 := by
    nlinarith [pow_nonneg ha0 2, pow_nonneg hb0 2]
  exact mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)

private def unitNode (M k : ℕ) : ℝ := -1 + 2 * (k : ℝ) / (M : ℝ)

private theorem unitNode_sub_unitNode (M j : ℕ) :
    unitNode M (j + 1) - unitNode M j = 2 / (M : ℝ) := by
  simp only [unitNode, Nat.cast_add, Nat.cast_one]; ring

private theorem unitNode_lt_succ {M : ℕ} (hM : 0 < M) (j : ℕ) :
    unitNode M j < unitNode M (j + 1) := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  linarith [unitNode_sub_unitNode M j, show (0 : ℝ) < 2 / M by positivity]

private theorem unitNode_mem_Icc {M : ℕ} (hM : 0 < M) {j : ℕ} (hj : j ≤ M) :
    unitNode M j ∈ Icc (-1 : ℝ) 1 := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hj' : (j : ℝ) ≤ M := Nat.cast_le.mpr hj
  refine ⟨by simp only [unitNode]; linarith [show (0 : ℝ) ≤ 2 * (j : ℝ) / M by positivity], ?_⟩
  simp only [unitNode]
  have hdiv : 2 * (j : ℝ) / (M : ℝ) ≤ 2 := by rw [div_le_iff₀ hM']; linarith
  linarith

private def unitMaxAbs (M j : ℕ) : ℝ := max |unitNode M j| |unitNode M (j + 1)|

private theorem abs_le_unitMaxAbs (M j : ℕ) {t : ℝ}
    (ht : t ∈ Icc (unitNode M j) (unitNode M (j + 1))) :
    |t| ≤ unitMaxAbs M j := by
  rw [abs_le]
  have h1 := neg_abs_le (unitNode M j)
  have h2 := le_abs_self (unitNode M (j + 1))
  have hm1 : |unitNode M j| ≤ unitMaxAbs M j := le_max_left _ _
  have hm2 : |unitNode M (j + 1)| ≤ unitMaxAbs M j := le_max_right _ _
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem unitMaxAbs_le_one {M : ℕ} (hM : 0 < M) {j : ℕ} (hj : j < M) :
    unitMaxAbs M j ≤ 1 :=
  max_le (abs_le.mpr (unitNode_mem_Icc hM (le_of_lt hj)))
    (abs_le.mpr (unitNode_mem_Icc hM (Nat.succ_le_of_lt hj)))

private theorem unitMaxAbs_sub_abs_le (M j : ℕ) {t : ℝ}
    (ht : t ∈ Icc (unitNode M j) (unitNode M (j + 1))) :
    unitMaxAbs M j - |t| ≤ 2 / (M : ℝ) := by
  have hsub := unitNode_sub_unitNode M j
  have hle1 : |unitNode M j| - |t| ≤ |unitNode M j - t| := abs_sub_abs_le_abs_sub _ _
  have hle2 : |unitNode M (j + 1)| - |t| ≤ |unitNode M (j + 1) - t| := abs_sub_abs_le_abs_sub _ _
  rw [abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub] at hle1
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at hle2
  rw [unitMaxAbs, sub_le_iff_le_add]
  exact max_le (by linarith [ht.2]) (by linarith [ht.1])

private def lowerRiemannSum (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, (2 / (M : ℝ)) * Real.sqrt (1 - (unitMaxAbs M j) ^ 4)

private theorem tendsto_lowerRiemannSum :
    Tendsto lowerRiemannSum atTop (𝓝 (∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 4))) := by
  have hlim : Tendsto (fun M : ℕ ↦ 2 * Real.sqrt (8 / (M : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.continuous_sqrt.tendsto 0 |>.comp
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsplit : ∑ j ∈ Finset.range M,
      ∫ t in (unitNode M j)..(unitNode M (j + 1)), Real.sqrt (1 - t ^ 4) =
      ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 4) := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t : ℝ ↦ Real.sqrt (1 - t ^ 4)) (a := unitNode M) (n := M) (μ := volume)
      (fun k _ ↦ (Continuous.continuousOn (by fun_prop)).intervalIntegrable)
    have ha0 : unitNode M 0 = -1 := by simp [unitNode]
    have haM : unitNode M M = 1 := by
      simp only [unitNode, mul_div_cancel_right₀ _ hM'.ne']; norm_num
    rwa [ha0, haM] at h
  have hterm : ∀ j ∈ Finset.range M,
      0 ≤ (∫ t in (unitNode M j)..(unitNode M (j + 1)), Real.sqrt (1 - t ^ 4)) -
          (2 / (M : ℝ)) * Real.sqrt (1 - (unitMaxAbs M j) ^ 4) ∧
        (∫ t in (unitNode M j)..(unitNode M (j + 1)), Real.sqrt (1 - t ^ 4)) -
            (2 / (M : ℝ)) * Real.sqrt (1 - (unitMaxAbs M j) ^ 4) ≤
          (2 / (M : ℝ)) * Real.sqrt (8 / (M : ℝ)) := by
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    have hlt := unitNode_lt_succ hM j
    have hlen := unitNode_sub_unitNode M j
    have hd1 := unitMaxAbs_le_one hM hjM
    have hd0 : 0 ≤ unitMaxAbs M j := le_trans (abs_nonneg _) (le_max_left _ _)
    have hconst : (2 / (M : ℝ)) * Real.sqrt (1 - (unitMaxAbs M j) ^ 4) =
        ∫ _ in (unitNode M j)..(unitNode M (j + 1)), Real.sqrt (1 - (unitMaxAbs M j) ^ 4) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
    rw [hconst, ← intervalIntegral.integral_sub
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable intervalIntegrable_const]
    refine ⟨intervalIntegral.integral_nonneg hlt.le fun t ht ↦ ?_, ?_⟩
    · have hpow : t ^ 4 ≤ (unitMaxAbs M j) ^ 4 := by
        rw [pow_four_eq_abs_pow_four]
        exact pow_le_pow_left₀ (abs_nonneg t) (abs_le_unitMaxAbs M j ht) 4
      exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    · have hbd : ∀ t ∈ Icc (unitNode M j) (unitNode M (j + 1)),
          Real.sqrt (1 - t ^ 4) - Real.sqrt (1 - (unitMaxAbs M j) ^ 4) ≤
            Real.sqrt (8 / (M : ℝ)) := by
        intro t ht
        have habs := abs_le_unitMaxAbs M j ht
        have ht1 : |t| ≤ 1 := habs.trans hd1
        have h1t : 0 ≤ 1 - t ^ 4 := by
          rw [pow_four_eq_abs_pow_four]
          linarith [(pow_le_pow_left₀ (abs_nonneg t) ht1 4).trans_eq (one_pow 4)]
        have h1d : 0 ≤ 1 - (unitMaxAbs M j) ^ 4 := by
          linarith [(pow_le_pow_left₀ hd0 hd1 4).trans_eq (one_pow 4)]
        calc Real.sqrt (1 - t ^ 4) - Real.sqrt (1 - (unitMaxAbs M j) ^ 4)
            ≤ |Real.sqrt (1 - t ^ 4) - Real.sqrt (1 - (unitMaxAbs M j) ^ 4)| := le_abs_self _
          _ ≤ Real.sqrt |(1 - t ^ 4) - (1 - (unitMaxAbs M j) ^ 4)| :=
              abs_sqrt_sub_sqrt_le h1t h1d
          _ = Real.sqrt |(unitMaxAbs M j) ^ 4 - |t| ^ 4| := by
              congr 1; rw [pow_four_eq_abs_pow_four]; ring_nf
          _ ≤ Real.sqrt (4 * abs (unitMaxAbs M j - |t|)) :=
              Real.sqrt_le_sqrt (abs_pow_four_sub_le hd0 hd1 (abs_nonneg t) ht1)
          _ ≤ Real.sqrt (8 / (M : ℝ)) := Real.sqrt_le_sqrt (by
              rw [abs_of_nonneg (sub_nonneg.mpr habs)]
              calc 4 * (unitMaxAbs M j - |t|)
                  ≤ 4 * (2 / (M : ℝ)) := by linarith [unitMaxAbs_sub_abs_le M j ht]
                _ = 8 / (M : ℝ) := by ring)
      calc ∫ t in (unitNode M j)..(unitNode M (j + 1)),
              (Real.sqrt (1 - t ^ 4) - Real.sqrt (1 - (unitMaxAbs M j) ^ 4))
          ≤ ∫ _ in (unitNode M j)..(unitNode M (j + 1)), Real.sqrt (8 / (M : ℝ)) :=
            intervalIntegral.integral_mono_on hlt.le
              ((Continuous.continuousOn (by fun_prop)).sub continuousOn_const).intervalIntegrable
              intervalIntegrable_const hbd
        _ = (2 / (M : ℝ)) * Real.sqrt (8 / (M : ℝ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
  have h1 : 0 ≤ (∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 4)) - lowerRiemannSum M := by
    rw [← hsplit, lowerRiemannSum, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun j hj ↦ (hterm j hj).1
  have h2 : (∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 4)) - lowerRiemannSum M ≤
      2 * Real.sqrt (8 / (M : ℝ)) := by
    rw [← hsplit, lowerRiemannSum, ← Finset.sum_sub_distrib]
    calc ∑ j ∈ Finset.range M,
            ((∫ t in (unitNode M j)..(unitNode M (j + 1)), Real.sqrt (1 - t ^ 4)) -
              (2 / (M : ℝ)) * Real.sqrt (1 - (unitMaxAbs M j) ^ 4))
        ≤ ∑ _ ∈ Finset.range M, (2 / (M : ℝ)) * Real.sqrt (8 / (M : ℝ)) :=
          Finset.sum_le_sum fun j hj ↦ (hterm j hj).2
      _ = 2 * Real.sqrt (8 / (M : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            mul_div_cancel₀ _ hM'.ne']
  rw [norm_norm, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg h1]
  exact h2

/-! ### Section 4: Dirichlet Sine Modes and Counting Lower Bound -/

private theorem memLp_quartic_dirichletSineW1p {a b : ℝ} (hab : a < b) (k : ℕ) :
    MemLp (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ) *
      ((TauCeti.W1p.value (TauCeti.W1p.dirichletSineW1p a b hab k) x : ℝ) : ℂ)) 2
      (volume : Measure ℝ) := by
  let f : ℝ → ℂ := fun x ↦ ((x ^ 2 : ℝ) : ℂ) *
    ((TauCeti.W1p.realLineEval (TauCeti.W1p.dirichletSineW1p a b hab k) x : ℝ) : ℂ)
  have hf_cont : Continuous f :=
    (Complex.continuous_ofReal.comp (continuous_id.pow 2)).mul
      (Complex.continuous_ofReal.comp
        (TauCeti.W1p.continuous_realLineEval (TauCeti.W1p.dirichletSineW1p a b hab k)))
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) fun x hx ↦ by
      rw [Function.mem_support] at hx; by_contra hxIcc
      refine hx ?_
      dsimp only [f]
      rw [TauCeti.W1p.realLineEval_dirichletSineW1p]
      simp only [hxIcc, ↓reduceIte, Complex.ofReal_zero, mul_zero]
  refine (hf_cont.memLp_of_hasCompactSupport hf_supp (μ := (volume : Measure ℝ))
    (p := (2 : ℝ≥0∞))).ae_eq ?_
  filter_upwards [TauCeti.W1p.value_ae_eq_realLineEval (TauCeti.W1p.dirichletSineW1p a b hab k)]
    with x hx
  simp [f, hx]

private def dirichletSineQuartic {a b : ℝ} (hab : a < b) (k : ℕ) : QuarticW12 :=
  QuarticW12.ofRealW1p (TauCeti.W1p.dirichletSineW1p a b hab k)
    (memLp_quartic_dirichletSineW1p hab k)

private theorem toLp_dirichletSineQuartic_ae {a b : ℝ} (hab : a < b) (k : ℕ) :
    (QuarticW12.toLp (dirichletSineQuartic hab k) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (TauCeti.W1p.realLineEval (TauCeti.W1p.dirichletSineW1p a b hab k) x : ℂ) := by
  filter_upwards [QuarticW12.toLp_ofRealW1p_ae (TauCeti.W1p.dirichletSineW1p a b hab k)
      (memLp_quartic_dirichletSineW1p hab k),
    TauCeti.W1p.value_ae_eq_realLineEval (TauCeti.W1p.dirichletSineW1p a b hab k)] with x h1 h2
  dsimp only [dirichletSineQuartic]
  rw [h1, h2]

private theorem inner_toLp_dirichletSineQuartic {a₁ b₁ a₂ b₂ : ℝ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (k₁ k₂ : ℕ) :
    ⟪QuarticW12.toLp (dirichletSineQuartic hab₁ k₁),
      QuarticW12.toLp (dirichletSineQuartic hab₂ k₂)⟫_ℂ =
      ((∫ x : ℝ,
        TauCeti.W1p.realLineEval (TauCeti.W1p.dirichletSineW1p a₁ b₁ hab₁ k₁) x *
          TauCeti.W1p.realLineEval (TauCeti.W1p.dirichletSineW1p a₂ b₂ hab₂ k₂) x : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [toLp_dirichletSineQuartic_ae hab₁ k₁, toLp_dirichletSineQuartic_ae hab₂ k₂]
    with x h1 h2
  rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]; push_cast; ring

private def dirichletModeCount (m lam Λ : ℝ) (M j : ℕ) : ℝ :=
  ((2 * (Λ / lam) ^ ((1 : ℝ) / 4) / (M : ℝ)) / Real.pi) *
    Real.sqrt (max 0 (2 * m * (Λ - lam * ((Λ / lam) ^ ((1 : ℝ) / 4) * unitMaxAbs M j) ^ 4)))

private theorem clm_map_sum {𝕜 E F ι : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
    (T : E →L[𝕜] F) (s : Finset ι) (f : ι → E) :
    T (∑ i ∈ s, f i) = ∑ i ∈ s, T (f i) :=
  map_sum T.toLinearMap f s

private theorem lp_coeFn_finset_sum {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero E p μ] with x hx
    simp only [hx, Pi.zero_apply, Finset.sum_empty]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private theorem ae_of_ae_restrict_top {p : ℝ → Prop}
    (h : ∀ᵐ x ∂volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ), p x) :
    ∀ᵐ x ∂volume, p x := by
  rwa [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h

private theorem memLp_of_memLp_restrict_top {f : ℝ → ℝ} {p : ℝ≥0∞}
    (h : MemLp f p (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))) :
    MemLp f p volume := by
  rwa [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h

private theorem dirichlet_mode_energy_lt {m h Vmax Λ : ℝ} (hm : 0 < m) (hh : 0 < h) (k : ℕ)
    (hk : k < Nat.floor ((h / Real.pi) * Real.sqrt (max 0 (2 * m * (Λ - Vmax)))) - 1) :
    (2 * m)⁻¹ * (Real.pi * (k + 1) / h) ^ 2 + Vmax < Λ := by
  have hk_pos : 0 < Nat.floor ((h / Real.pi) * Real.sqrt (max 0 (2 * m * (Λ - Vmax)))) - 1 :=
    lt_of_le_of_lt (Nat.zero_le _) hk
  have hk1_lt : (k : ℝ) + 1 < (h / Real.pi) * Real.sqrt (max 0 (2 * m * (Λ - Vmax))) := by
    have h1 : k + 1 < Nat.floor ((h / Real.pi) * Real.sqrt (max 0 (2 * m * (Λ - Vmax)))) := by
      omega
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Nat.cast_lt.mpr h1).trans_le (Nat.floor_le (by positivity))
  have hsqrt_pos : 0 < Real.sqrt (max 0 (2 * m * (Λ - Vmax))) := by
    by_contra hle; push Not at hle
    have h0 : Real.sqrt (max 0 (2 * m * (Λ - Vmax))) = 0 :=
      le_antisymm hle (Real.sqrt_nonneg _)
    rw [h0, mul_zero] at hk1_lt; linarith [show (0 : ℝ) < (k : ℝ) + 1 by positivity]
  have hmax_eq : max 0 (2 * m * (Λ - Vmax)) = 2 * m * (Λ - Vmax) :=
    max_eq_right (by
      rcases le_total 0 (2 * m * (Λ - Vmax)) with hge | hle
      · exact hge
      · exact absurd (Real.sqrt_pos.mp hsqrt_pos)
          (by rw [max_eq_left hle]; exact lt_irrefl 0))
  rw [hmax_eq] at hk1_lt
  have hpi_lt : Real.pi * (k + 1) / h < Real.sqrt (2 * m * (Λ - Vmax)) := by
    rw [div_lt_iff₀ hh]; rw [div_mul_eq_mul_div, lt_div_iff₀ Real.pi_pos] at hk1_lt
    linarith [mul_comm (Real.pi * ((k : ℝ) + 1)) h, mul_comm Real.pi ((k : ℝ) + 1)]
  have hsq_lt : (Real.pi * (k + 1) / h) ^ 2 < 2 * m * (Λ - Vmax) := by
    calc (Real.pi * (k + 1) / h) ^ 2
        < (Real.sqrt (2 * m * (Λ - Vmax))) ^ 2 :=
          sq_lt_sq.mpr (by
            rw [abs_of_pos (by positivity), abs_of_pos (by rw [← hmax_eq]; exact hsqrt_pos)]
            exact hpi_lt)
      _ = 2 * m * (Λ - Vmax) := Real.sq_sqrt (by
          linarith [show 0 < 2 * m * (Λ - Vmax) by
            rw [← hmax_eq]; exact Real.sqrt_pos.mp hsqrt_pos])
  have hkin_lt : (2 * m)⁻¹ * (Real.pi * (k + 1) / h) ^ 2 < Λ - Vmax := by
    rw [inv_mul_lt_iff₀ (by positivity)]; linarith
  linarith

private theorem dirichlet_grid_orth_toLp {M : ℕ} {a : ℕ → ℝ} {K : Fin M → ℕ}
    (ha_mono : Monotone a) (ha_lt : ∀ j : ℕ, a j < a (j + 1)) :
    Pairwise (fun p q : (Σ j : Fin M, Fin (K j)) ↦
      ⟪QuarticW12.toLp (dirichletSineQuartic (ha_lt p.1.1) p.2.1),
        QuarticW12.toLp (dirichletSineQuartic (ha_lt q.1.1) q.2.1)⟫_ℂ = 0) := by
  intro p q hpq; rw [inner_toLp_dirichletSineQuartic]
  suffices h0 : ∫ x : ℝ,
      TauCeti.W1p.realLineEval (TauCeti.W1p.dirichletSineW1p (a p.1.1) (a (p.1.1 + 1))
        (ha_lt p.1.1) p.2.1) x *
      TauCeti.W1p.realLineEval (TauCeti.W1p.dirichletSineW1p (a q.1.1) (a (q.1.1 + 1))
        (ha_lt q.1.1) q.2.1) x = 0 by
    rw [h0, Complex.ofReal_zero]
  by_cases hj : p.1 = q.1
  · obtain ⟨j, k₁⟩ := p; obtain ⟨j', k₂⟩ := q; dsimp only at hj; subst hj
    have hk : k₁.1 ≠ k₂.1 := fun h_eq ↦ hpq (by congr 1; exact Fin.ext h_eq)
    rw [TauCeti.W1p.integral_dirichletSineW1p_mul]; simp only [hk, ↓reduceIte]
  · have hj_ne : p.1.1 ≠ q.1.1 := fun h_eq ↦ hj (Fin.ext h_eq)
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · have hdisj : a (p.1.1 + 1) ≤ a q.1.1 := ha_mono (Nat.succ_le_of_lt hlt)
      exact (TauCeti.W1p.integral_dirichletSineW1p_mul_disjoint (ha_lt p.1.1) (ha_lt q.1.1)
        hdisj p.2.1 q.2.1).1
    · have hdisj : a (q.1.1 + 1) ≤ a p.1.1 := ha_mono (Nat.succ_le_of_lt hgt)
      have hcomm : (fun x : ℝ ↦
          TauCeti.W1p.realLineEval (TauCeti.W1p.dirichletSineW1p (a p.1.1) (a (p.1.1 + 1))
            (ha_lt p.1.1) p.2.1) x *
          TauCeti.W1p.realLineEval (TauCeti.W1p.dirichletSineW1p (a q.1.1) (a (q.1.1 + 1))
            (ha_lt q.1.1) q.2.1) x) =
          fun x : ℝ ↦
          TauCeti.W1p.realLineEval (TauCeti.W1p.dirichletSineW1p (a q.1.1) (a (q.1.1 + 1))
            (ha_lt q.1.1) q.2.1) x *
          TauCeti.W1p.realLineEval (TauCeti.W1p.dirichletSineW1p (a p.1.1) (a (p.1.1 + 1))
            (ha_lt p.1.1) p.2.1) x := by ext x; ring
      rw [hcomm]
      exact (TauCeti.W1p.integral_dirichletSineW1p_mul_disjoint (ha_lt q.1.1) (ha_lt p.1.1)
        hdisj q.2.1 p.2.1).1

private theorem dirichlet_grid_orth_deriv {M : ℕ} {a : ℕ → ℝ} {K : Fin M → ℕ}
    (ha_mono : Monotone a) (ha_lt : ∀ j : ℕ, a j < a (j + 1)) :
    Pairwise (fun p q : (Σ j : Fin M, Fin (K j)) ↦
      ∫ x : ℝ,
        (TauCeti.h1DerivL (TauCeti.W1p.dirichletSineW1p (a p.1.1) (a (p.1.1 + 1))
          (ha_lt p.1.1) p.2.1) : ℝ → ℝ) x *
        (TauCeti.h1DerivL (TauCeti.W1p.dirichletSineW1p (a q.1.1) (a (q.1.1 + 1))
          (ha_lt q.1.1) q.2.1) : ℝ → ℝ) x = 0) := by
  intro p q hpq
  by_cases hj : p.1 = q.1
  · obtain ⟨j, k₁⟩ := p; obtain ⟨j', k₂⟩ := q; dsimp only at hj; subst hj
    have hk : k₁.1 ≠ k₂.1 := fun h_eq ↦ hpq (by congr 1; exact Fin.ext h_eq)
    rw [TauCeti.W1p.integral_h1DerivL_dirichletSineW1p_mul]; simp only [hk, ↓reduceIte]
  · have hj_ne : p.1.1 ≠ q.1.1 := fun h_eq ↦ hj (Fin.ext h_eq)
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · have hdisj : a (p.1.1 + 1) ≤ a q.1.1 := ha_mono (Nat.succ_le_of_lt hlt)
      exact (TauCeti.W1p.integral_dirichletSineW1p_mul_disjoint (ha_lt p.1.1) (ha_lt q.1.1)
        hdisj p.2.1 q.2.1).2
    · have hdisj : a (q.1.1 + 1) ≤ a p.1.1 := ha_mono (Nat.succ_le_of_lt hgt)
      have hcomm : (fun x : ℝ ↦
          (TauCeti.h1DerivL (TauCeti.W1p.dirichletSineW1p (a p.1.1) (a (p.1.1 + 1))
            (ha_lt p.1.1) p.2.1) : ℝ → ℝ) x *
          (TauCeti.h1DerivL (TauCeti.W1p.dirichletSineW1p (a q.1.1) (a (q.1.1 + 1))
            (ha_lt q.1.1) q.2.1) : ℝ → ℝ) x) =
          fun x : ℝ ↦
          (TauCeti.h1DerivL (TauCeti.W1p.dirichletSineW1p (a q.1.1) (a (q.1.1 + 1))
            (ha_lt q.1.1) q.2.1) : ℝ → ℝ) x *
          (TauCeti.h1DerivL (TauCeti.W1p.dirichletSineW1p (a p.1.1) (a (p.1.1 + 1))
            (ha_lt p.1.1) p.2.1) : ℝ → ℝ) x := by ext x; ring
      rw [hcomm]
      exact (TauCeti.W1p.integral_dirichletSineW1p_mul_disjoint (ha_lt q.1.1) (ha_lt p.1.1)
        hdisj q.2.1 p.2.1).2

private theorem dirichlet_grid_kin_eq {M : ℕ} {a : ℕ → ℝ} {h : ℝ} {K : Fin M → ℕ}
    (ha_sub : ∀ j : ℕ, a (j + 1) - a j = h) (ha_mono : Monotone a)
    (ha_lt : ∀ j : ℕ, a j < a (j + 1)) (c : (Σ j : Fin M, Fin (K j)) → ℂ) :
    ∫ x : ℝ,
      (ComplexW12.reGrad (QuarticW12.toComplexW12 (∑ p : (Σ j : Fin M, Fin (K j)),
          c p • dirichletSineQuartic (ha_lt p.1.1) p.2.1)) x ^ 2 +
        ComplexW12.imGrad (QuarticW12.toComplexW12 (∑ p : (Σ j : Fin M, Fin (K j)),
          c p • dirichletSineQuartic (ha_lt p.1.1) p.2.1)) x ^ 2) =
      ∑ p : (Σ j : Fin M, Fin (K j)), ‖c p‖ ^ 2 * ((Real.pi * (p.2.1 + 1)) ^ 2 / (2 * h)) := by
  let Idx := Σ j : Fin M, Fin (K j)
  let φ : Idx → QuarticW12 := fun p ↦ dirichletSineQuartic (ha_lt p.1.1) p.2.1
  let mode : ∀ (j : Fin M), ℕ → TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
    fun j k ↦ TauCeti.W1p.dirichletSineW1p (a j.1) (a (j.1 + 1)) (ha_lt j.1) k
  have hu_reGrad_ae : (ComplexW12.reGrad (QuarticW12.toComplexW12 (∑ p : Idx, c p • φ p)) :
      ℝ → ℝ) =ᵐ[volume]
      fun x ↦ ∑ p : Idx, (c p).re * (TauCeti.h1DerivL (mode p.1 p.2.1) : ℝ → ℝ) x := by
    rw [clm_map_sum QuarticW12.toComplexW12, clm_map_sum ComplexW12.reGrad]
    have hterm : ∀ p : Idx,
        (ComplexW12.reGrad (QuarticW12.toComplexW12 (c p • φ p)) : ℝ → ℝ) =ᵐ[volume]
          fun x ↦ (c p).re * (TauCeti.h1DerivL (mode p.1 p.2.1) : ℝ → ℝ) x := by
      intro p
      have hre : (QuarticW12.toComplexW12 (c p • φ p)).re = (c p).re • mode p.1 p.2.1 := by
        rw [QuarticW12.toComplexW12.map_smul, ComplexW12.re_smul]
        dsimp only [φ, dirichletSineQuartic, mode]
        rw [QuarticW12.toComplexW12_ofRealW1p, ComplexW12.re_ofRealW1p, ComplexW12.im_ofRealW1p,
          smul_zero, sub_zero]
      rw [ComplexW12.reGrad_apply, hre, ← TauCeti.W1p.gradientL_apply,
        ContinuousLinearMap.map_smul]
      filter_upwards [ae_of_ae_restrict_top
        (Lp.coeFn_smul (c p).re (TauCeti.W1p.gradient (mode p.1 p.2.1)))] with x hx
      rw [TauCeti.W1p.gradientL_apply, hx, Pi.smul_apply, smul_eq_mul, TauCeti.coeFn_h1DerivL]
    filter_upwards [ae_of_ae_restrict_top (lp_coeFn_finset_sum (Finset.univ : Finset Idx)
        (fun p ↦ ComplexW12.reGrad (QuarticW12.toComplexW12 (c p • φ p)))),
      (eventually_all_finset _).mpr fun p _ ↦ hterm p] with x hsum hpt
    rw [hsum]; exact Finset.sum_congr rfl fun p hp ↦ hpt p hp
  have hu_imGrad_ae : (ComplexW12.imGrad (QuarticW12.toComplexW12 (∑ p : Idx, c p • φ p)) :
      ℝ → ℝ) =ᵐ[volume]
      fun x ↦ ∑ p : Idx, (c p).im * (TauCeti.h1DerivL (mode p.1 p.2.1) : ℝ → ℝ) x := by
    rw [clm_map_sum QuarticW12.toComplexW12, clm_map_sum ComplexW12.imGrad]
    have hterm : ∀ p : Idx,
        (ComplexW12.imGrad (QuarticW12.toComplexW12 (c p • φ p)) : ℝ → ℝ) =ᵐ[volume]
          fun x ↦ (c p).im * (TauCeti.h1DerivL (mode p.1 p.2.1) : ℝ → ℝ) x := by
      intro p
      have him : (QuarticW12.toComplexW12 (c p • φ p)).im = (c p).im • mode p.1 p.2.1 := by
        rw [QuarticW12.toComplexW12.map_smul, ComplexW12.im_smul]
        dsimp only [φ, dirichletSineQuartic, mode]
        rw [QuarticW12.toComplexW12_ofRealW1p, ComplexW12.re_ofRealW1p, ComplexW12.im_ofRealW1p,
          smul_zero, add_zero]
      rw [ComplexW12.imGrad_apply, him, ← TauCeti.W1p.gradientL_apply,
        ContinuousLinearMap.map_smul]
      filter_upwards [ae_of_ae_restrict_top
        (Lp.coeFn_smul (c p).im (TauCeti.W1p.gradient (mode p.1 p.2.1)))] with x hx
      rw [TauCeti.W1p.gradientL_apply, hx, Pi.smul_apply, smul_eq_mul, TauCeti.coeFn_h1DerivL]
    filter_upwards [ae_of_ae_restrict_top (lp_coeFn_finset_sum (Finset.univ : Finset Idx)
        (fun p ↦ ComplexW12.imGrad (QuarticW12.toComplexW12 (c p • φ p)))),
      (eventually_all_finset _).mpr fun p _ ↦ hterm p] with x hsum hpt
    rw [hsum]; exact Finset.sum_congr rfl fun p hp ↦ hpt p hp
  have hae_sq : (fun x : ℝ ↦
      ComplexW12.reGrad (QuarticW12.toComplexW12 (∑ p : Idx, c p • φ p)) x ^ 2 +
        ComplexW12.imGrad (QuarticW12.toComplexW12 (∑ p : Idx, c p • φ p)) x ^ 2) =ᵐ[volume]
      fun x ↦ ∑ p : Idx, ∑ q : Idx,
        ((c p).re * (c q).re + (c p).im * (c q).im) *
          ((TauCeti.h1DerivL (mode p.1 p.2.1) : ℝ → ℝ) x *
            (TauCeti.h1DerivL (mode q.1 q.2.1) : ℝ → ℝ) x) := by
    filter_upwards [hu_reGrad_ae, hu_imGrad_ae] with x hre him
    rw [hre, him, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hint_pq : ∀ p q : Idx, Integrable (fun x : ℝ ↦
      ((c p).re * (c q).re + (c p).im * (c q).im) *
        ((TauCeti.h1DerivL (mode p.1 p.2.1) : ℝ → ℝ) x *
          (TauCeti.h1DerivL (mode q.1 q.2.1) : ℝ → ℝ) x)) :=
    fun p q ↦ ((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul _
  rw [integral_congr_ae hae_sq,
    integral_finsetSum _ (fun p _ ↦ integrable_finsetSum _ (fun q _ ↦ hint_pq p q))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum _ (fun q _ ↦ hint_pq p q), Finset.sum_eq_single p]
  · rw [integral_const_mul, TauCeti.W1p.integral_h1DerivL_dirichletSineW1p_mul,
      ha_sub, Complex.sq_norm, Complex.normSq_apply]
    simp only [↓reduceIte]
  · intro q _ hqp
    rw [integral_const_mul, dirichlet_grid_orth_deriv ha_mono ha_lt hqp.symm, mul_zero]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private theorem dirichlet_grid_pot_le {lam R : ℝ} {M : ℕ} {K : Fin M → ℕ}
    (hlam : 0 < lam) (hR_pos : 0 < R) (hM : 0 < M)
    (c : (Σ j : Fin M, Fin (K j)) → ℂ) :
    let h : ℝ := 2 * R / (M : ℝ)
    let a : ℕ → ℝ := fun j ↦ R * unitNode M j
    let ha_lt : ∀ j : ℕ, a j < a (j + 1) := fun j ↦ by
      have : a (j + 1) - a j = h := by
        dsimp only [a, h]; rw [← mul_sub, unitNode_sub_unitNode]; ring
      have hh : 0 < h := by positivity
      linarith
    let Vmax : Fin M → ℝ := fun j ↦ lam * (R * unitMaxAbs M j.1) ^ 4
    lam * ∫ x : ℝ, x ^ 4 * ‖QuarticW12.toLp (∑ p : (Σ j : Fin M, Fin (K j)),
        c p • dirichletSineQuartic (ha_lt p.1.1) p.2.1) x‖ ^ 2 ≤
      ∑ p : (Σ j : Fin M, Fin (K j)), ‖c p‖ ^ 2 * (h / 2) * Vmax p.1 := by
  intro h a ha_lt Vmax
  have ha_sub : ∀ j : ℕ, a (j + 1) - a j = h := fun j ↦ by
    dsimp only [a, h]; rw [← mul_sub, unitNode_sub_unitNode]; ring
  let Idx := Σ j : Fin M, Fin (K j)
  let φ : Idx → QuarticW12 := fun p ↦ dirichletSineQuartic (ha_lt p.1.1) p.2.1
  let mode : ∀ (j : Fin M), ℕ → TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
    fun j k ↦ TauCeti.W1p.dirichletSineW1p (a j.1) (a (j.1 + 1)) (ha_lt j.1) k
  have hu_toLp_ae : (QuarticW12.toLp (∑ p : Idx, c p • φ p) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ∑ p : Idx, c p * (TauCeti.W1p.realLineEval (mode p.1 p.2.1) x : ℂ) := by
    rw [clm_map_sum QuarticW12.toLp]
    have hterm : ∀ p : Idx, (QuarticW12.toLp (c p • φ p) : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ c p * (TauCeti.W1p.realLineEval (mode p.1 p.2.1) x : ℂ) := by
      intro p; rw [QuarticW12.toLp.map_smul]
      filter_upwards [Lp.coeFn_smul (c p) (QuarticW12.toLp (φ p)),
        toLp_dirichletSineQuartic_ae (ha_lt p.1.1) p.2.1] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [lp_coeFn_finset_sum (Finset.univ : Finset Idx)
        (fun p ↦ QuarticW12.toLp (c p • φ p)),
      (eventually_all_finset _).mpr fun p _ ↦ hterm p] with x hsum hpt
    rw [hsum]; exact Finset.sum_congr rfl fun p hp ↦ hpt p hp
  have hVmax_nn : ∀ j : Fin M, 0 ≤ Vmax j := fun j ↦ by
    dsimp only [Vmax]; exact mul_nonneg hlam.le (pow_nonneg (by
      exact mul_nonneg hR_pos.le (le_trans (abs_nonneg _) (le_max_left _ _))) 4)
  have hae_pot : (fun x : ℝ ↦ lam * (x ^ 4 * ‖QuarticW12.toLp (∑ p : Idx, c p • φ p) x‖ ^ 2))
      ≤ᵐ[volume]
      fun x ↦ ∑ j : Fin M, Vmax j *
        ‖∑ k : Fin (K j), c ⟨j, k⟩ * (TauCeti.W1p.realLineEval (mode j k.1) x : ℂ)‖ ^ 2 := by
    filter_upwards [hu_toLp_ae] with x hx; rw [hx, Fintype.sum_sigma]
    by_cases hx_all : ∃ j₀ : Fin M, x ∈ Icc (a j₀.1) (a (j₀.1 + 1))
    · obtain ⟨j₀, hj₀⟩ := hx_all
      have hsum_single : (∑ j : Fin M, ∑ k : Fin (K j),
          c ⟨j, k⟩ * (TauCeti.W1p.realLineEval (mode j k.1) x : ℂ)) =
          ∑ k : Fin (K j₀),
            c ⟨j₀, k⟩ * (TauCeti.W1p.realLineEval (mode j₀ k.1) x : ℂ) := by
        refine Finset.sum_eq_single j₀ (fun j _ hjj₀ ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ j₀) h)
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hxj : x ∈ Icc (a j.1) (a (j.1 + 1))
        · have hj_ne : j.1 ≠ j₀.1 := fun h_eq ↦ hjj₀ (Fin.ext h_eq)
          rcases lt_or_gt_of_ne hj_ne with hlt | hgt
          · have hle : a (j.1 + 1) ≤ a j₀.1 := by
              dsimp only [a, unitNode]
              have hle' : ((j.1 + 1 : ℕ) : ℝ) ≤ j₀.1 := Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
              gcongr
            have hxeq : x = a (j.1 + 1) := le_antisymm hxj.2 (hle.trans hj₀.1); subst hxeq
            have hsub0 : a (j.1 + 1) - a j.1 ≠ 0 := sub_ne_zero.mpr (ha_lt j.1).ne'
            rw [TauCeti.W1p.realLineEval_dirichletSineW1p]
            simp only [hxj, ↓reduceIte, mul_div_cancel_right₀ _ hsub0]
            have hsin : Real.sin (Real.pi * ((k.1 : ℝ) + 1)) = 0 := by
              have : Real.pi * ((k.1 : ℝ) + 1) = ((k.1 + 1 : ℕ) : ℝ) * Real.pi := by
                push_cast; ring
              rw [this, Real.sin_nat_mul_pi]
            rw [hsin, Complex.ofReal_zero, mul_zero]
          · have hle : a (j₀.1 + 1) ≤ a j.1 := by
              dsimp only [a, unitNode]
              have hle' : ((j₀.1 + 1 : ℕ) : ℝ) ≤ j.1 := Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
              gcongr
            have hxeq : x = a j.1 := le_antisymm (hj₀.2.trans hle) hxj.1; subst hxeq
            rw [TauCeti.W1p.realLineEval_dirichletSineW1p]; simp [hxj]
        · rw [TauCeti.W1p.realLineEval_dirichletSineW1p]
          simp only [hxj, ↓reduceIte, Complex.ofReal_zero, mul_zero]
      rw [hsum_single]
      have hx_unit : x / R ∈ Icc (unitNode M j₀.1) (unitNode M (j₀.1 + 1)) := by
        rw [mem_Icc, div_le_iff₀ hR_pos, le_div_iff₀ hR_pos]; simpa [a, mul_comm] using hj₀
      have habs_le : |x| ≤ R * unitMaxAbs M j₀.1 := by
        have := abs_le_unitMaxAbs M j₀.1 hx_unit
        rw [abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos] at this
        linarith [mul_comm (unitMaxAbs M j₀.1) R]
      have hlamx : lam * x ^ 4 ≤ Vmax j₀ := by
        dsimp only [Vmax]; refine mul_le_mul_of_nonneg_left ?_ hlam.le
        rw [pow_four_eq_abs_pow_four]; exact pow_le_pow_left₀ (abs_nonneg x) habs_le 4
      have hle_j₀ : lam * (x ^ 4 * ‖∑ k : Fin (K j₀),
          c ⟨j₀, k⟩ * (TauCeti.W1p.realLineEval (mode j₀ k.1) x : ℂ)‖ ^ 2) ≤
          Vmax j₀ * ‖∑ k : Fin (K j₀),
          c ⟨j₀, k⟩ * (TauCeti.W1p.realLineEval (mode j₀ k.1) x : ℂ)‖ ^ 2 := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlamx (sq_nonneg _)
      exact hle_j₀.trans (Finset.single_le_sum
        (f := fun j : Fin M ↦ Vmax j * ‖∑ k : Fin (K j),
          c ⟨j, k⟩ * (TauCeti.W1p.realLineEval (mode j k.1) x : ℂ)‖ ^ 2)
        (fun j _ ↦ mul_nonneg (hVmax_nn j) (sq_nonneg _)) (Finset.mem_univ j₀))
    · push Not at hx_all
      have hzero : (∑ j : Fin M, ∑ k : Fin (K j),
          c ⟨j, k⟩ * (TauCeti.W1p.realLineEval (mode j k.1) x : ℂ)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
          rw [TauCeti.W1p.realLineEval_dirichletSineW1p]
          simp only [hx_all j, ↓reduceIte, Complex.ofReal_zero, mul_zero]
      rw [hzero, norm_zero, sq, mul_zero, mul_zero, mul_zero]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hVmax_nn j) (sq_nonneg _)
  have hint_j : ∀ j : Fin M, Integrable (fun x : ℝ ↦
      Vmax j * ‖∑ k : Fin (K j),
        c ⟨j, k⟩ * (TauCeti.W1p.realLineEval (mode j k.1) x : ℂ)‖ ^ 2) := by
    intro j
    have hsum_cont : Continuous (fun x : ℝ ↦ ∑ k : Fin (K j),
        c ⟨j, k⟩ * (TauCeti.W1p.realLineEval (mode j k.1) x : ℂ)) := by
      have hterm_cont : ∀ k : Fin (K j), Continuous (fun x : ℝ ↦
          c ⟨j, k⟩ * (TauCeti.W1p.realLineEval (mode j k.1) x : ℂ)) :=
        fun k ↦ continuous_const.mul
          (Complex.continuous_ofReal.comp (TauCeti.W1p.continuous_realLineEval _))
      fun_prop
    have hcont : Continuous (fun x : ℝ ↦
        Vmax j * ‖∑ k : Fin (K j),
          c ⟨j, k⟩ * (TauCeti.W1p.realLineEval (mode j k.1) x : ℂ)‖ ^ 2) :=
      continuous_const.mul (hsum_cont.norm.pow 2)
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := a j.1) (b := a (j.1 + 1))) fun x hx ↦ ?_)
    rw [Function.mem_support] at hx; by_contra hnot
    have h0 : ∑ k : Fin (K j),
        c ⟨j, k⟩ * (TauCeti.W1p.realLineEval (mode j k.1) x : ℂ) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [TauCeti.W1p.realLineEval_dirichletSineW1p]
        simp only [hnot, ↓reduceIte, Complex.ofReal_zero, mul_zero]
    exact hx (by simp [h0])
  have hpot_int : Integrable (fun x : ℝ ↦
      lam * (x ^ 4 * ‖QuarticW12.toLp (∑ p : Idx, c p • φ p) x‖ ^ 2)) := by
    refine ((Lp.memLp (QuarticW12.quarticWeight (∑ p : Idx,
      c p • φ p))).norm.integrable_sq.const_mul
      lam).congr ?_
    filter_upwards [QuarticW12.quarticWeight_ae (∑ p : Idx, c p • φ p)] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), mul_pow]
    ring
  rw [← integral_const_mul]
  refine (integral_mono_ae hpot_int (integrable_finsetSum _ fun j _ ↦ hint_j j)
    hae_pot).trans_eq ?_
  rw [integral_finsetSum _ fun j _ ↦ hint_j j, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  have hsq_j : ∫ x : ℝ,
      ‖∑ k : Fin (K j),
        c ⟨j, k⟩ * (TauCeti.W1p.realLineEval (mode j k.1) x : ℂ)‖ ^ 2 =
      ∑ k : Fin (K j), ‖c ⟨j, k⟩‖ ^ 2 * (h / 2) := by
    have hrew : (fun x : ℝ ↦ ‖∑ k : Fin (K j),
        c ⟨j, k⟩ * (TauCeti.W1p.realLineEval (mode j k.1) x : ℂ)‖ ^ 2) =
        fun x ↦ ∑ k₁ : Fin (K j), ∑ k₂ : Fin (K j),
          ((c ⟨j, k₁⟩).re * (c ⟨j, k₂⟩).re + (c ⟨j, k₁⟩).im * (c ⟨j, k₂⟩).im) *
            (TauCeti.W1p.realLineEval (mode j k₁.1) x *
              TauCeti.W1p.realLineEval (mode j k₂.1) x) := by
      ext x
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
        Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k₂ _ ↦ by
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hint_k : ∀ k₁ k₂ : Fin (K j), Integrable (fun x : ℝ ↦
        ((c ⟨j, k₁⟩).re * (c ⟨j, k₂⟩).re + (c ⟨j, k₁⟩).im * (c ⟨j, k₂⟩).im) *
          (TauCeti.W1p.realLineEval (mode j k₁.1) x *
            TauCeti.W1p.realLineEval (mode j k₂.1) x)) := by
      intro k₁ k₂
      have hm1 := memLp_of_memLp_restrict_top (Lp.memLp (TauCeti.W1p.value (mode j k₁.1)))
      have hm2 := memLp_of_memLp_restrict_top (Lp.memLp (TauCeti.W1p.value (mode j k₂.1)))
      exact (hm1.integrable_mul hm2).congr
        (by
          filter_upwards [TauCeti.W1p.value_ae_eq_realLineEval (mode j k₁.1),
            TauCeti.W1p.value_ae_eq_realLineEval (mode j k₂.1)] with x h1 h2
          rw [Pi.mul_apply, h1, h2]) |>.const_mul _
    rw [hrew,
      integral_finsetSum _ (fun k₁ _ ↦ integrable_finsetSum _ (fun k₂ _ ↦ hint_k k₁ k₂))]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [integral_finsetSum _ (fun k₂ _ ↦ hint_k k₁ k₂), Finset.sum_eq_single k₁]
    · rw [integral_const_mul, TauCeti.W1p.integral_dirichletSineW1p_mul, ha_sub,
        Complex.sq_norm, Complex.normSq_apply]; simp only [↓reduceIte]
    · intro k₂ _ hk₂
      rw [integral_const_mul, TauCeti.W1p.integral_dirichletSineW1p_mul]
      have hne : k₁.1 ≠ k₂.1 := fun h_eq ↦ hk₂.symm (Fin.ext h_eq)
      simp only [hne, ↓reduceIte, mul_zero]
    · intro hk₁; exact absurd (Finset.mem_univ k₁) hk₁
  rw [hsq_j, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem dirichlet_lower_bound {m lam Λ : ℝ} (hm : 0 < m) (hlam : 0 < lam) (hΛ : 0 < Λ)
    {M : ℕ} (hM : 0 < M) :
    (∑ j ∈ Finset.range M, (Nat.floor (dirichletModeCount m lam Λ M j) - 1)) ≤
      eigenvalueCount (quarticOscillatorEigenvalue m lam hm hlam) Λ := by
  set R : ℝ := (Λ / lam) ^ ((1 : ℝ) / 4)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hΛ hlam) _
  set h : ℝ := 2 * R / (M : ℝ)
  have hh_pos : 0 < h := by positivity
  let a : ℕ → ℝ := fun j ↦ R * unitNode M j
  have ha_sub : ∀ j : ℕ, a (j + 1) - a j = h := fun j ↦ by
    dsimp only [a, h]; rw [← mul_sub, unitNode_sub_unitNode]; ring
  have ha_lt : ∀ j : ℕ, a j < a (j + 1) := fun j ↦ by linarith [ha_sub j]
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun j ↦ (ha_lt j).le
  let Vmax : Fin M → ℝ := fun j ↦ lam * (R * unitMaxAbs M j.1) ^ 4
  let K : Fin M → ℕ := fun j ↦ Nat.floor (dirichletModeCount m lam Λ M j.1) - 1
  let Idx := Σ j : Fin M, Fin (K j)
  let φ : Idx → QuarticW12 := fun p ↦ dirichletSineQuartic (ha_lt p.1.1) p.2.1
  have horth_toLp : Pairwise (fun p q : Idx ↦
      ⟪QuarticW12.toLp (φ p), QuarticW12.toLp (φ q)⟫_ℂ = 0) :=
    dirichlet_grid_orth_toLp ha_mono ha_lt
  have hinner_φ : ∀ p : Idx, ⟪QuarticW12.toLp (φ p), QuarticW12.toLp (φ p)⟫_ℂ =
      ((h / 2 : ℝ) : ℂ) := fun p ↦ by
    dsimp only [φ]
    rw [inner_toLp_dirichletSineQuartic, TauCeti.W1p.integral_dirichletSineW1p_mul, ha_sub]
    simp only [↓reduceIte]
  have hli : LinearIndependent ℂ φ := by
    rw [Fintype.linearIndependent_iff]; intro c hc p
    have h1 : ⟪QuarticW12.toLp (φ p), QuarticW12.toLp (∑ q : Idx, c q • φ q)⟫_ℂ = 0 := by
      rw [hc, QuarticW12.toLp.map_zero, inner_zero_right]
    rw [clm_map_sum QuarticW12.toLp, inner_sum] at h1
    have hsum : ∑ q : Idx, ⟪QuarticW12.toLp (φ p), QuarticW12.toLp (c q • φ q)⟫_ℂ =
        c p * ((h / 2 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single p]
      · rw [QuarticW12.toLp.map_smul, inner_smul_right, hinner_φ p]
      · intro q _ hqp
        rw [QuarticW12.toLp.map_smul, inner_smul_right, horth_toLp hqp.symm, mul_zero]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [hsum, mul_eq_zero] at h1
    exact h1.resolve_right (Complex.ofReal_ne_zero.mpr (by positivity))
  let Φ : (Idx → ℂ) →ₗ[ℂ] QuarticW12 := Fintype.linearCombination ℂ φ
  have hΦ_inj : Function.Injective Φ := by
    intro c₁ c₂ heq
    have hsub : Φ (c₁ - c₂) = 0 := by rw [map_sub, heq, sub_self]
    have h0 : ∀ p, (c₁ - c₂) p = 0 :=
      Fintype.linearIndependent_iff.mp hli (c₁ - c₂)
        (by simpa only [Φ, Fintype.linearCombination_apply] using hsub)
    ext p; exact sub_eq_zero.mp (h0 p)
  let W : Submodule ℂ QuarticW12 := LinearMap.range Φ
  have hfinW : Module.finrank ℂ W = Fintype.card Idx := by
    have h1 := LinearEquiv.finrank_eq (LinearEquiv.ofInjective Φ hΦ_inj)
    rw [Module.finrank_fintype_fun_eq_card] at h1; exact h1.symm
  have hW : ∀ u ∈ W, u ≠ 0 → (quarticForm m lam u u).re < Λ * ‖QuarticW12.toLp u‖ ^ 2 := by
    rintro u ⟨c, rfl⟩ hu0
    have hc0 : c ≠ 0 := fun h_eq ↦ hu0 (by simp [h_eq])
    have hu_norm_sq : ‖QuarticW12.toLp (Φ c)‖ ^ 2 = ∑ p : Idx, ‖c p‖ ^ 2 * (h / 2) := by
      change ‖QuarticW12.toLp (∑ p : Idx, c p • φ p)‖ ^ 2 = _
      rw [clm_map_sum QuarticW12.toLp, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      have hinner : ⟪∑ p : Idx, QuarticW12.toLp (c p • φ p),
          ∑ p : Idx, QuarticW12.toLp (c p • φ p)⟫_ℂ =
          ∑ p : Idx, ((‖c p‖ ^ 2 * (h / 2) : ℝ) : ℂ) := by
        rw [sum_inner]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single p]
        · rw [QuarticW12.toLp.map_smul, inner_smul_left, inner_smul_right, hinner_φ p,
            ← mul_assoc, Complex.conj_mul']
          push_cast; rfl
        · intro q _ hqp
          rw [QuarticW12.toLp.map_smul, QuarticW12.toLp.map_smul, inner_smul_left,
            inner_smul_right, horth_toLp hqp.symm, mul_zero, mul_zero]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      rw [hinner, RCLike.re_to_complex, Complex.re_sum]
      exact Finset.sum_congr rfl fun p _ ↦ Complex.ofReal_re _
    have hkin : ∫ x : ℝ,
        (ComplexW12.reGrad (QuarticW12.toComplexW12 (Φ c)) x ^ 2 +
          ComplexW12.imGrad (QuarticW12.toComplexW12 (Φ c)) x ^ 2) =
        ∑ p : Idx, ‖c p‖ ^ 2 * ((Real.pi * (p.2.1 + 1)) ^ 2 / (2 * h)) :=
      dirichlet_grid_kin_eq ha_sub ha_mono ha_lt c
    have hpot : lam * ∫ x : ℝ, x ^ 4 * ‖QuarticW12.toLp (Φ c) x‖ ^ 2 ≤
        ∑ p : Idx, ‖c p‖ ^ 2 * (h / 2) * Vmax p.1 :=
      dirichlet_grid_pot_le hlam hR_pos hM c
    have hcoeff_sum :
        (2 * m)⁻¹ * ∑ p : Idx, ‖c p‖ ^ 2 * ((Real.pi * (p.2.1 + 1)) ^ 2 / (2 * h)) +
        ∑ p : Idx, ‖c p‖ ^ 2 * (h / 2) * Vmax p.1 =
        ∑ p : Idx, ‖c p‖ ^ 2 * (h / 2) *
          ((2 * m)⁻¹ * (Real.pi * (p.2.1 + 1) / h) ^ 2 + Vmax p.1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; field_simp
    have hform_le : (quarticForm m lam (Φ c) (Φ c)).re ≤
        ∑ p : Idx, ‖c p‖ ^ 2 * (h / 2) *
          ((2 * m)⁻¹ * (Real.pi * (p.2.1 + 1) / h) ^ 2 + Vmax p.1) := by
      rw [quarticForm_re_eq_integral, hkin, ← hcoeff_sum]; linarith [hpot]
    obtain ⟨p₀, hp₀⟩ : ∃ p : Idx, c p ≠ 0 := Function.ne_iff.mp hc0
    have hstrict : ∑ p : Idx, ‖c p‖ ^ 2 * (h / 2) *
        ((2 * m)⁻¹ * (Real.pi * (p.2.1 + 1) / h) ^ 2 + Vmax p.1) <
        ∑ p : Idx, ‖c p‖ ^ 2 * (h / 2) * Λ := by
      refine Finset.sum_lt_sum (fun p _ ↦ ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
      · exact mul_le_mul_of_nonneg_left (dirichlet_mode_energy_lt hm hh_pos p.2.1 p.2.2).le
          (by positivity)
      · exact mul_lt_mul_of_pos_left (dirichlet_mode_energy_lt hm hh_pos p₀.2.1 p₀.2.2)
          (by positivity)
    rw [hu_norm_sq, mul_comm Λ, Finset.sum_mul]
    exact hform_le.trans_lt hstrict
  have hle_count := le_eigenvalueCount_formEigenvalue_of_subspace
    not_finiteDimensional_Lp_complex_real QuarticW12.toLp_injective
    QuarticW12.denseRange_toLp QuarticW12.isCompactOperator_toLp
    (quarticForm_herm m lam) (isSesqCoercive_quarticForm hm hlam) W hW
  rw [hfinW, Fintype.card_sigma] at hle_count
  simp only [Fintype.card_fin] at hle_count
  dsimp only [K] at hle_count
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Nat.floor (dirichletModeCount m lam Λ M j) - 1) M]
    at hle_count
  simpa only [quarticOscillatorEigenvalue_def] using hle_count

private theorem dirichlet_term_algebra {m lam Λ : ℝ} (hm : 0 < m) (hlam : 0 < lam) (hΛ : 0 < Λ)
    (M j : ℕ) :
    dirichletModeCount m lam Λ M j =
      Λ ^ ((3 : ℝ) / 4) * (Real.sqrt (2 * m) * lam ^ (-(1 / 4 : ℝ)) * (Real.pi)⁻¹) *
        ((2 / (M : ℝ)) * Real.sqrt (max 0 (1 - (unitMaxAbs M j) ^ 4))) := by
  dsimp only [dirichletModeCount]
  set R : ℝ := (Λ / lam) ^ ((1 : ℝ) / 4)
  have hR4 : lam * R ^ 4 = Λ := by
    rw [rpow_quarter_pow_four (div_pos hΛ hlam).le, mul_div_cancel₀ _ hlam.ne']
  have hR_split : R = Λ ^ ((1 : ℝ) / 4) * lam ^ (-(1 / 4 : ℝ)) := by
    dsimp only [R]; rw [Real.div_rpow hΛ.le hlam.le, Real.rpow_neg hlam.le, div_eq_mul_inv]
  have hpot : max 0 (2 * m * (Λ - lam * (R * unitMaxAbs M j) ^ 4)) =
      (2 * m * Λ) * max 0 (1 - (unitMaxAbs M j) ^ 4) := by
    have h1 : 2 * m * (Λ - lam * (R * unitMaxAbs M j) ^ 4) =
        (2 * m * Λ) * (1 - (unitMaxAbs M j) ^ 4) := by rw [mul_pow, ← mul_assoc, hR4]; ring
    rw [h1, mul_max_of_nonneg _ _ (by positivity)]; simp
  have hΛ_pow : Λ ^ ((1 : ℝ) / 4) * Real.sqrt Λ = Λ ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hΛ]; norm_num
  rw [hpot, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hR_split]
  calc (((2 * (Λ ^ ((1 : ℝ) / 4) * lam ^ (-(1 / 4 : ℝ))) / (M : ℝ)) / Real.pi) *
        (Real.sqrt (2 * m) * Real.sqrt Λ * Real.sqrt (max 0 (1 - (unitMaxAbs M j) ^ 4))))
      = (Λ ^ ((1 : ℝ) / 4) * Real.sqrt Λ) *
          (Real.sqrt (2 * m) * lam ^ (-(1 / 4 : ℝ)) * (Real.pi)⁻¹) *
          ((2 / (M : ℝ)) * Real.sqrt (max 0 (1 - (unitMaxAbs M j) ^ 4))) := by ring
    _ = Λ ^ ((3 : ℝ) / 4) * (Real.sqrt (2 * m) * lam ^ (-(1 / 4 : ℝ)) * (Real.pi)⁻¹) *
          ((2 / (M : ℝ)) * Real.sqrt (max 0 (1 - (unitMaxAbs M j) ^ 4))) := by rw [hΛ_pow]

/-- **Asymptotic Weyl counting lower bound** for the 1D quartic anharmonic oscillator:
for every `ε > 0`, `C_N(m, λ) - ε ≤ N(Λ) / Λ^{3/4}` holds for all sufficiently large `Λ`. -/
theorem eventually_le_eigenvalueCount_quarticOscillator1D_div_rpow
    {m lam ε : ℝ} (hm : 0 < m) (hlam : 0 < lam) (hε : 0 < ε) :
    ∀ᶠ Λ : ℝ in atTop,
      quarticWeylCountCoeff m lam - ε ≤
        (eigenvalueCount (quarticOscillatorEigenvalue m lam hm hlam) Λ : ℝ) /
          Λ ^ ((3 : ℝ) / 4) := by
  let M_of : ℝ → ℕ := fun Λ ↦ Nat.floor (Λ ^ ((1 : ℝ) / 8)) + 1
  have hM_tendsto : Tendsto M_of atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨B, hB⟩ :=
      tendsto_atTop_atTop.mp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)) (b : ℝ)
    refine ⟨max B 1, fun Λ hΛ ↦ ?_⟩
    have h1 := hB Λ ((le_max_left B 1).trans hΛ)
    have h2 : (b : ℝ) ≤ (M_of Λ : ℝ) := by
      dsimp only [M_of]; push_cast; linarith [Nat.lt_floor_add_one (Λ ^ ((1 : ℝ) / 8))]
    exact_mod_cast h2
  have hM_div_tendsto : Tendsto (fun Λ : ℝ ↦ (M_of Λ : ℝ) / Λ ^ ((3 : ℝ) / 4)) atTop (𝓝 0) := by
    have hupper : ∀ᶠ Λ : ℝ in atTop,
        (M_of Λ : ℝ) / Λ ^ ((3 : ℝ) / 4) ≤ Λ ^ (-(5 / 8 : ℝ)) + Λ ^ (-(3 / 4 : ℝ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
      have hfl : (M_of Λ : ℝ) ≤ Λ ^ ((1 : ℝ) / 8) + 1 := by
        dsimp only [M_of]; push_cast
        linarith [Nat.floor_le (Real.rpow_nonneg hΛ.le ((1 : ℝ) / 8))]
      calc (M_of Λ : ℝ) / Λ ^ ((3 : ℝ) / 4)
          ≤ (Λ ^ ((1 : ℝ) / 8) + 1) / Λ ^ ((3 : ℝ) / 4) :=
            div_le_div_of_nonneg_right hfl (Real.rpow_pos_of_pos hΛ _).le
        _ = Λ ^ ((1 : ℝ) / 8) / Λ ^ ((3 : ℝ) / 4) + 1 / Λ ^ ((3 : ℝ) / 4) := add_div _ _ _
        _ = Λ ^ (-(5 / 8 : ℝ)) + Λ ^ (-(3 / 4 : ℝ)) := by
            rw [← Real.rpow_sub hΛ, one_div (Λ ^ _), ← Real.rpow_neg hΛ.le]; norm_num
    have hsum_lim :
        Tendsto (fun Λ : ℝ ↦ Λ ^ (-(5 / 8 : ℝ)) + Λ ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa only [add_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 8)).add
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4))
    refine squeeze_zero' ?_ hupper hsum_lim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hΛ.le _)
  set C₀ : ℝ := Real.sqrt (2 * m) * lam ^ (-(1 / 4 : ℝ)) * (Real.pi)⁻¹
  have hC_eq : C₀ * (∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 4)) =
      quarticWeylCountCoeff m lam := by
    simp only [C₀, quarticWeylCountCoeff_def, quarticWeylUnitConstant_def]; ring
  let lowBound : ℝ → ℝ := fun Λ ↦
    C₀ * lowerRiemannSum (M_of Λ) - 2 * ((M_of Λ : ℝ) / Λ ^ ((3 : ℝ) / 4))
  have hlow_tendsto : Tendsto lowBound atTop (𝓝 (quarticWeylCountCoeff m lam)) := by
    rw [← hC_eq]
    simpa [lowBound] using
      (tendsto_const_nhds.mul (tendsto_lowerRiemannSum.comp hM_tendsto)).sub
        (tendsto_const_nhds.mul hM_div_tendsto)
  have hlow_gt : ∀ᶠ Λ : ℝ in atTop, quarticWeylCountCoeff m lam - ε < lowBound Λ :=
    hlow_tendsto.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hlow_gt, eventually_gt_atTop (0 : ℝ)] with Λ hΛ_low hΛ
  have hM_pos : 0 < M_of Λ := Nat.succ_pos _
  have hΛ34 : 0 < Λ ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hΛ _
  have hdir' : (∑ j ∈ Finset.range (M_of Λ), (dirichletModeCount m lam Λ (M_of Λ) j - 2)) ≤
      (eigenvalueCount (quarticOscillatorEigenvalue m lam hm hlam) Λ : ℝ) := by
    have hcast : (∑ j ∈ Finset.range (M_of Λ),
        ((Nat.floor (dirichletModeCount m lam Λ (M_of Λ) j) - 1 : ℕ) : ℝ)) ≤
        (eigenvalueCount (quarticOscillatorEigenvalue m lam hm hlam) Λ : ℝ) := by
      exact_mod_cast dirichlet_lower_bound hm hlam hΛ hM_pos
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) hcast
    set x : ℝ := dirichletModeCount m lam Λ (M_of Λ) j
    have hfl_ge : x - 1 < (Nat.floor x : ℝ) := Nat.sub_one_lt_floor x
    by_cases hfl1 : 1 ≤ Nat.floor x
    · rw [Nat.cast_sub hfl1, Nat.cast_one]; linarith
    · push Not at hfl1
      have hfl0 : Nat.floor x = 0 := Nat.lt_one_iff.mp hfl1
      simp only [hfl0, zero_tsub, Nat.cast_zero]; rw [hfl0, Nat.cast_zero] at hfl_ge; linarith
  have hsum_eq : (∑ j ∈ Finset.range (M_of Λ), (dirichletModeCount m lam Λ (M_of Λ) j - 2)) =
      Λ ^ ((3 : ℝ) / 4) * C₀ * lowerRiemannSum (M_of Λ) - 2 * (M_of Λ : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_comm (M_of Λ : ℝ) 2]
    congr 1; simp_rw [dirichlet_term_algebra hm hlam hΛ (M_of Λ)]
    rw [← Finset.mul_sum, lowerRiemannSum]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hd1 := unitMaxAbs_le_one hM_pos (Finset.mem_range.mp hj)
    have hd0 : 0 ≤ unitMaxAbs (M_of Λ) j := le_trans (abs_nonneg _) (le_max_left _ _)
    have h1d : 0 ≤ 1 - (unitMaxAbs (M_of Λ) j) ^ 4 := by
      linarith [(pow_le_pow_left₀ hd0 hd1 4).trans_eq (one_pow 4)]
    rw [max_eq_right h1d]
  rw [hsum_eq] at hdir'
  refine hΛ_low.le.trans ?_
  rw [le_div_iff₀ hΛ34]
  calc lowBound Λ * Λ ^ ((3 : ℝ) / 4)
      = Λ ^ ((3 : ℝ) / 4) * C₀ * lowerRiemannSum (M_of Λ) - 2 * (M_of Λ : ℝ) := by
        dsimp only [lowBound]; field_simp
    _ ≤ (eigenvalueCount (quarticOscillatorEigenvalue m lam hm hlam) Λ : ℝ) := hdir'

end MagneticSchrodinger
