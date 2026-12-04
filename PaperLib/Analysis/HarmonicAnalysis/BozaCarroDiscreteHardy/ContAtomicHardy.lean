/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.ContHardyAtoms
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.MeanInequalities

/-!
# Continuous Real-Variable Atomic Hardy Spaces `H^{p, q, s}_{at}(ℝ^n)`

Foundational real-variable theory of continuous atomic Hardy spaces on `ℝ^n` (`Fin n → ℝ`),
built on `ContHardyAtoms` and proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Continuous atomic Hardy spaces (`PaperLib.BozaCarroDiscreteHardy.contPairing`,
   `PaperLib.BozaCarroDiscreteHardy.IsContAtomicDecomp`,
   `PaperLib.BozaCarroDiscreteHardy.contAtomicHardyEPow`,
   `PaperLib.BozaCarroDiscreteHardy.contAtomicHardyENorm`,
   `PaperLib.BozaCarroDiscreteHardy.contAtomicHardyNorm`,
   `PaperLib.BozaCarroDiscreteHardy.MemContAtomicHardy`,
   `PaperLib.BozaCarroDiscreteHardy.ContAtomicHardySpace`)**:
   `L¹_loc` atomic decompositions against `C_c^{s+1}(ℝ^n)` test functions, `p`-th power
   quasinorm, translation invariance, vector-space and `MetricSpace` structures, distributional
   pairing bounds, uniqueness, and continuous embedding into `L¹(ℝ^n)` at `p = 1`.
2. **Distributional continuous atomic Hardy spaces
   (`PaperLib.BozaCarroDiscreteHardy.IsContDistAtomicDecomp`,
   `PaperLib.BozaCarroDiscreteHardy.contDistAtomicHardyEPow`,
   `PaperLib.BozaCarroDiscreteHardy.MemContDistAtomicHardy`)**:
   atomic decompositions of linear functionals on `C_c^{s+1}(ℝ^n)` and isometric embedding of
   `L¹_loc` Hardy spaces.
3. **Non-triviality and separation witnesses (`PaperLib.BozaCarroDiscreteHardy.contStep1D`,
   `PaperLib.BozaCarroDiscreteHardy.contStepAtom`)**: explicit nonzero `(p, q, s)`-atom on `[0,
   1)^n`
   (`1 ≤ n`) and non-membership of `1_{[0, 1)^n}` in `H^{p, q, s}_{at}(ℝ^n)`.

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.contPairing`,
  `PaperLib.BozaCarroDiscreteHardy.IsContAtomicDecomp`,
  `PaperLib.BozaCarroDiscreteHardy.contAtomicHardyEPow`,
  `PaperLib.BozaCarroDiscreteHardy.contAtomicHardyENorm`,
  `PaperLib.BozaCarroDiscreteHardy.contAtomicHardyNorm`,
  `PaperLib.BozaCarroDiscreteHardy.MemContAtomicHardy`,
  `PaperLib.BozaCarroDiscreteHardy.ContAtomicHardySpace`.
* `PaperLib.BozaCarroDiscreteHardy.IsContDistAtomicDecomp`,
  `PaperLib.BozaCarroDiscreteHardy.contDistAtomicHardyEPow`,
  `PaperLib.BozaCarroDiscreteHardy.contDistAtomicHardyENorm`,
  `PaperLib.BozaCarroDiscreteHardy.contDistAtomicHardyNorm`,
  `PaperLib.BozaCarroDiscreteHardy.MemContDistAtomicHardy`.
* `PaperLib.BozaCarroDiscreteHardy.contStep1D`, `PaperLib.BozaCarroDiscreteHardy.contStepAtom`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.enorm_contPairing_le_mul_contAtomicHardyENorm`,
  `PaperLib.BozaCarroDiscreteHardy.contAtomicHardyEPow_eq_zero_iff`,
  `PaperLib.BozaCarroDiscreteHardy.MemContAtomicHardy.integrable_of_p_eq_one`,
  `PaperLib.BozaCarroDiscreteHardy.eLpNorm_one_le_contAtomicHardyENorm_of_p_eq_one`,
  `PaperLib.BozaCarroDiscreteHardy.integral_eq_zero_of_memContAtomicHardy_p_eq_one`.
* `PaperLib.BozaCarroDiscreteHardy.ContAtomicHardySpace.dist_add_right`,
  `PaperLib.BozaCarroDiscreteHardy.contDistAtomicHardyEPow_contPairing_eq`.
* `PaperLib.BozaCarroDiscreteHardy.isContCubePQAtom_contStepAtom`,
  `PaperLib.BozaCarroDiscreteHardy.exists_nonzero_memContAtomicHardy`,
  `PaperLib.BozaCarroDiscreteHardy.not_memContAtomicHardy_indicator_unitCube`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
* J. García-Cuerva and J. L. Rubio de Francia, *Weighted Norm Inequalities and Related Topics*,
  North-Holland Math. Stud. **116**, North-Holland, 1985.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.BozaCarroDiscreteHardy

variable {n : ℕ}

/-! ### 1. Continuous Atomic Hardy Spaces (`L¹_loc` and Distributional) -/

section ContAtomicHardy

variable {p : ℝ} {q : ℝ≥0∞} {s : ℕ}

/-- Distributional pairing `∫ x, f x * φ x` on `ℝ^n`. -/
@[expose] noncomputable def contPairing (f φ : (Fin n → ℝ) → ℂ) : ℂ := ∫ x, f x * φ x

/-- Definitional expansion of `contPairing`. -/
theorem contPairing_def (f φ : (Fin n → ℝ) → ℂ) : contPairing f φ = ∫ x, f x * φ x := rfl

/-- Invariance of `contPairing` under almost-everywhere equality of `f`. -/
theorem contPairing_congr_ae {f g : (Fin n → ℝ) → ℂ} (hfg : f =ᵐ[volume] g)
    (φ : (Fin n → ℝ) → ℂ) : contPairing f φ = contPairing g φ :=
  integral_congr_ae (hfg.mono fun _ hx ↦ by simp [hx])

/-- Valid continuous `(p, q, s)`-atomic decomposition of `f : ℝ^n → ℂ` on `C_c^{s+1}(ℝ^n)`. -/
structure IsContAtomicDecomp (p : ℝ) (q : ℝ≥0∞) (s : ℕ) (f : (Fin n → ℝ) → ℂ) (lam : ℕ → ℂ)
    (Q : ℕ → Set (Fin n → ℝ)) (a : ℕ → (Fin n → ℝ) → ℂ) : Prop where
  /-- The represented function `f` is locally integrable on `ℝ^n`. -/
  locallyIntegrable : LocallyIntegrable f volume
  /-- The `ℓ^p` energy `∑' k, ‖lam k‖ₑ ^ p` of the coefficient sequence is finite. -/
  tsum_lt_top : ∑' k : ℕ, ‖lam k‖ₑ ^ p < ∞
  /-- Each `a k` is a continuous `(p, q, s)`-atom supported on `Q k`. -/
  atom : ∀ k : ℕ, IsContCubePQAtom p q s (Q k) (a k)
  /-- Distributional pairing identity `∑' k, lam k * ∫ a_k φ = ∫ f φ` for all
  `φ ∈ C_c^{s+1}(ℝ^n)`. -/
  hasSum : ∀ φ : (Fin n → ℝ) → ℂ, IsContTestFun n s φ →
    HasSum (fun k : ℕ ↦ lam k * ∫ x, a k x * φ x) (∫ x, f x * φ x)

/-- Equivalence unfolding the fields of `IsContAtomicDecomp`. -/
theorem isContAtomicDecomp_def {f : (Fin n → ℝ) → ℂ} {lam : ℕ → ℂ} {Q : ℕ → Set (Fin n → ℝ)}
    {a : ℕ → (Fin n → ℝ) → ℂ} :
    IsContAtomicDecomp p q s f lam Q a ↔
      LocallyIntegrable f volume ∧ (∑' k : ℕ, ‖lam k‖ₑ ^ p < ∞) ∧
      (∀ k : ℕ, IsContCubePQAtom p q s (Q k) (a k)) ∧
      (∀ φ : (Fin n → ℝ) → ℂ, IsContTestFun n s φ →
        HasSum (fun k : ℕ ↦ lam k * ∫ x, a k x * φ x) (∫ x, f x * φ x)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Almost-everywhere equal functions share the same valid atomic decompositions. -/
theorem IsContAtomicDecomp.congr_ae {f g : (Fin n → ℝ) → ℂ} {lam : ℕ → ℂ}
    {Q : ℕ → Set (Fin n → ℝ)} {a : ℕ → (Fin n → ℝ) → ℂ}
    (h : IsContAtomicDecomp p q s f lam Q a) (hfg : f =ᵐ[volume] g) :
    IsContAtomicDecomp p q s g lam Q a where
  locallyIntegrable := h.locallyIntegrable.congr hfg; tsum_lt_top := h.tsum_lt_top; atom := h.atom
  hasSum φ hφ := by
    rw [← contPairing_def, ← contPairing_congr_ae hfg φ, contPairing_def]; exact h.hasSum φ hφ

private lemma tsum_enorm_rpow_lt_top_iff_summable (hp₀ : 0 < p) {lam : ℕ → ℂ} :
    (∑' k : ℕ, ‖lam k‖ₑ ^ p) < ∞ ↔ Summable fun k : ℕ ↦ ‖lam k‖ ^ p := by
  let g : ℕ → ℝ≥0 := fun k ↦ ⟨‖lam k‖ ^ p, Real.rpow_nonneg (norm_nonneg _) _⟩
  have hcast : (fun k : ℕ ↦ ‖lam k‖ₑ ^ p) = fun k ↦ (g k : ℝ≥0∞) := funext fun k ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]
    exact ENNReal.ofReal_eq_coe_nnreal _
  rw [hcast, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]; rfl

/-- Real summability of `‖lam k‖ ^ p` for a valid atomic decomposition when `0 < p`. -/
theorem IsContAtomicDecomp.summable_rpow (hp₀ : 0 < p) {f : (Fin n → ℝ) → ℂ} {lam : ℕ → ℂ}
    {Q : ℕ → Set (Fin n → ℝ)} {a : ℕ → (Fin n → ℝ) → ℂ}
    (h : IsContAtomicDecomp p q s f lam Q a) : Summable fun k : ℕ ↦ ‖lam k‖ ^ p :=
  (tsum_enorm_rpow_lt_top_iff_summable hp₀).mp h.tsum_lt_top

private lemma summable_norm_of_tsum_enorm_rpow_lt_top (hp₀ : 0 < p) (hp₁ : p ≤ 1) {lam : ℕ → ℂ}
    (hsum : ∑' k : ℕ, ‖lam k‖ₑ ^ p < ∞) : Summable fun k : ℕ ↦ ‖lam k‖ := by
  have hs := (tsum_enorm_rpow_lt_top_iff_summable hp₀).mp hsum
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.tendsto_atTop_zero 1 zero_lt_one
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_nat_add_iff N).mpr hs)
  have hk1 : ‖lam (k + N)‖ ^ p < 1 := by
    simpa [Real.dist_eq, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
      hN (k + N) (Nat.le_add_left N k)
  have hn1 : ‖lam (k + N)‖ ≤ 1 := by
    by_contra hgt; push Not at hgt; linarith [Real.one_le_rpow hgt.le hp₀.le]
  rcases eq_or_lt_of_le (norm_nonneg (lam (k + N))) with hz | hpos
  · rw [← hz, Real.zero_rpow hp₀.ne']
  · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hn1 hp₁

/-- Absolute summability `Summable (fun k ↦ ‖lam k‖)` of atomic coefficients for `0 < p ≤ 1`. -/
theorem IsContAtomicDecomp.summable_lam (hp₀ : 0 < p) (hp₁ : p ≤ 1) {f : (Fin n → ℝ) → ℂ}
    {lam : ℕ → ℂ} {Q : ℕ → Set (Fin n → ℝ)} {a : ℕ → (Fin n → ℝ) → ℂ}
    (h : IsContAtomicDecomp p q s f lam Q a) : Summable fun k : ℕ ↦ ‖lam k‖ :=
  summable_norm_of_tsum_enorm_rpow_lt_top hp₀ hp₁ h.tsum_lt_top

private lemma integrable_tsum_of_summable_integral_norm {lam : ℕ → ℂ} {a : ℕ → (Fin n → ℝ) → ℂ}
    (ha_int : ∀ k, Integrable (a k) volume) (hsum : Summable fun k : ℕ ↦ ‖lam k‖ * ∫ x, ‖a k x‖) :
    Integrable (fun x ↦ ∑' k : ℕ, lam k • a k x) volume ∧
      (∀ᵐ x ∂volume, Summable fun k : ℕ ↦ lam k • a k x) ∧
      eLpNorm (fun x ↦ ∑' k : ℕ, lam k • a k x) 1 volume ≤
        ENNReal.ofReal (∑' k : ℕ, ‖lam k‖ * ∫ x, ‖a k x‖) := by
  have hg : ∀ k, Integrable (fun x ↦ lam k • a k x) volume := fun k ↦ (ha_int k).smul (lam k)
  let L : ℕ → Lp ℂ 1 volume := fun k ↦ (memLp_one_iff_integrable.mpr (hg k)).toLp _
  have hLn : ∀ k, ‖L k‖ₑ = ENNReal.ofReal (‖lam k‖ * ∫ x, ‖a k x‖) := fun k ↦ by
    rw [Lp.eNorm_toLp (memLp_one_iff_integrable.mpr (hg k)),
      eLpNorm_one_eq_lintegral_eNorm (hg k).1,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hg k)]
    congr 1; simp_rw [smul_eq_mul, norm_mul, integral_const_mul]
  have hL_sum : ∑' k : ℕ, ‖L k‖ₑ = ENNReal.ofReal (∑' k : ℕ, ‖lam k‖ * ∫ x, ‖a k x‖) := by
    simp_rw [hLn]; exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _)
      (integral_nonneg fun _ ↦ norm_nonneg _)) hsum).symm
  have hL_norm : ∑' k : ℕ, ‖L k‖ₑ ≠ ∞ := hL_sum ▸ ENNReal.ofReal_ne_top
  have hs_ae : ∀ᵐ x ∂volume, Summable fun k : ℕ ↦ lam k • a k x := by
    have hts : ∑' k : ℕ, eLpNorm (fun x ↦ lam k • a k x) 1 volume ≠ ∞ := by
      simpa only [← Lp.eNorm_toLp (memLp_one_iff_integrable.mpr (hg _)), ← hLn] using hL_norm
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl hts] with x hx using hx.of_norm
  have hcoe : (⇑(∑' k : ℕ, L k) : (Fin n → ℝ) → ℂ) =ᵐ[volume] fun x ↦ ∑' k : ℕ, lam k • a k x := by
    filter_upwards [Lp.coeFn_tsum hL_norm, ae_all_iff.mpr fun k ↦
      MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (hg k))] with x hx hxk
    rw [hx]; exact tsum_congr hxk
  have hlp : eLpNorm (fun x ↦ ∑' k : ℕ, lam k • a k x) 1 volume ≤
      ENNReal.ofReal (∑' k : ℕ, ‖lam k‖ * ∫ x, ‖a k x‖) := by
    rw [← eLpNorm_congr_ae hcoe, ← Lp.eNorm_def, ← hL_sum]; exact eNorm_tsum_le_tsum_eNorm
  exact ⟨(memLp_one_iff_integrable.mp (Lp.memLp (∑' k, L k))).congr hcoe, hs_ae, hlp⟩

/-- A series `∑' k, lam k • a k` converging in `L¹(ℝ^n)` with finite `ℓ^p` coefficient energy
forms a valid continuous atomic decomposition. -/
theorem isContAtomicDecomp_of_summable_integral_norm (hq : 1 ≤ q) {f : (Fin n → ℝ) → ℂ}
    {lam : ℕ → ℂ} {Q : ℕ → Set (Fin n → ℝ)} {a : ℕ → (Fin n → ℝ) → ℂ}
    (hlam : ∑' k : ℕ, ‖lam k‖ₑ ^ p < ∞) (hatom : ∀ k : ℕ, IsContCubePQAtom p q s (Q k) (a k))
    (hnorm : Summable fun k : ℕ ↦ ‖lam k‖ * ∫ x, ‖a k x‖)
    (hae : f =ᵐ[volume] fun x ↦ ∑' k : ℕ, lam k • a k x) : IsContAtomicDecomp p q s f lam Q a := by
  obtain ⟨hint_tsum, hs_ae, _⟩ :=
    integrable_tsum_of_summable_integral_norm (fun k ↦ (hatom k).integrable hq) hnorm
  refine ⟨(hint_tsum.congr hae.symm).locallyIntegrable, hlam, hatom, fun φ hφ ↦ ?_⟩
  obtain ⟨M, hM⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  have hF_int : ∀ k, Integrable (fun x ↦ lam k * (a k x * φ x)) volume := fun k ↦ by
    simpa [smul_eq_mul] using
      (((hatom k).integrable hq).locallyIntegrable.integrable_smul_right_of_hasCompactSupport
        hφ.1.continuous hφ.2).const_mul (lam k)
  have hF_sum : Summable fun k : ℕ ↦ ∫ x, ‖lam k * (a k x * φ x)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hnorm.mul_right M)
    have hle : (fun x ↦ ‖lam k * (a k x * φ x)‖) ≤ fun x ↦ (‖lam k‖ * M) * ‖a k x‖ := fun x ↦ by
      dsimp only; rw [norm_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _))
        (norm_nonneg _)).trans_eq (by ring)
    refine (integral_mono (hF_int k).norm (((hatom k).integrable hq).norm.const_mul _) hle).trans_eq
      (by rw [integral_const_mul]; ring)
  have hts_eq : ∫ x, f x * φ x = ∫ x, ∑' k : ℕ, lam k * (a k x * φ x) := by
    refine integral_congr_ae ?_; filter_upwards [hae, hs_ae] with x hfx _
    rw [hfx, ← tsum_mul_right]; exact tsum_congr fun k ↦ by simp [smul_eq_mul, mul_assoc]
  rw [hts_eq]; simpa only [integral_const_mul] using
    hasSum_integral_of_summable_integral_norm hF_int hF_sum

private lemma summable_norm_mul_integral_norm_of_p_eq_one (hq : 1 ≤ q) {lam : ℕ → ℂ}
    {Q : ℕ → Set (Fin n → ℝ)} {a : ℕ → (Fin n → ℝ) → ℂ} (hlam : ∑' k : ℕ, ‖lam k‖ₑ ^ (1 : ℝ) < ∞)
    (hatom : ∀ k : ℕ, IsContCubePQAtom 1 q s (Q k) (a k)) :
    Summable fun k : ℕ ↦ ‖lam k‖ * ∫ x, ‖a k x‖ :=
  Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))
    (fun k ↦ mul_le_of_le_one_right (norm_nonneg _) ((hatom k).integral_norm_le_one hq))
    (summable_norm_of_tsum_enorm_rpow_lt_top zero_lt_one le_rfl hlam)

/-- At `p = 1`, any `ℓ¹` series of continuous `(1, q, s)`-atoms gives a valid atomic decomposition
of its almost-everywhere sum. -/
theorem isContAtomicDecomp_of_p_eq_one_tsum_ae (hq : 1 ≤ q) {f : (Fin n → ℝ) → ℂ} {lam : ℕ → ℂ}
    {Q : ℕ → Set (Fin n → ℝ)} {a : ℕ → (Fin n → ℝ) → ℂ} (hlam : ∑' k : ℕ, ‖lam k‖ₑ ^ (1 : ℝ) < ∞)
    (hatom : ∀ k : ℕ, IsContCubePQAtom 1 q s (Q k) (a k))
    (hae : f =ᵐ[volume] fun x ↦ ∑' k : ℕ, lam k • a k x) : IsContAtomicDecomp 1 q s f lam Q a :=
  isContAtomicDecomp_of_summable_integral_norm hq hlam hatom
    (summable_norm_mul_integral_norm_of_p_eq_one hq hlam hatom) hae

/-- Extended `p`-th power of the continuous atomic Hardy quasinorm. -/
@[expose] noncomputable def contAtomicHardyEPow (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin n → ℝ) → ℂ) : ℝ≥0∞ :=
  ⨅ (lam : ℕ → ℂ) (Q : ℕ → Set (Fin n → ℝ)) (a : ℕ → (Fin n → ℝ) → ℂ)
    (_ : IsContAtomicDecomp p q s f lam Q a), ∑' k : ℕ, ‖lam k‖ₑ ^ p

/-- Definitional expansion of `contAtomicHardyEPow`. -/
theorem contAtomicHardyEPow_def (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ) (f : (Fin n → ℝ) → ℂ) :
    contAtomicHardyEPow n p q s f = ⨅ (lam : ℕ → ℂ) (Q : ℕ → Set (Fin n → ℝ))
      (a : ℕ → (Fin n → ℝ) → ℂ) (_ : IsContAtomicDecomp p q s f lam Q a),
      ∑' k : ℕ, ‖lam k‖ₑ ^ p := rfl

/-- Extended continuous atomic Hardy quasinorm. -/
@[expose] noncomputable def contAtomicHardyENorm (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin n → ℝ) → ℂ) : ℝ≥0∞ := (contAtomicHardyEPow n p q s f) ^ (1 / p)

/-- Definitional expansion of `contAtomicHardyENorm`. -/
theorem contAtomicHardyENorm_def (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ) (f : (Fin n → ℝ) → ℂ) :
    contAtomicHardyENorm n p q s f = (contAtomicHardyEPow n p q s f) ^ (1 / p) := rfl

/-- Real-valued continuous atomic Hardy quasinorm. -/
@[expose] noncomputable def contAtomicHardyNorm (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin n → ℝ) → ℂ) : ℝ := (contAtomicHardyENorm n p q s f).toReal

/-- Definitional expansion of `contAtomicHardyNorm`. -/
theorem contAtomicHardyNorm_def (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ) (f : (Fin n → ℝ) → ℂ) :
    contAtomicHardyNorm n p q s f = (contAtomicHardyENorm n p q s f).toReal := rfl

/-- Membership predicate for `H^{p, q, s}_{at}(ℝ^n)`. -/
@[expose] def MemContAtomicHardy (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin n → ℝ) → ℂ) : Prop := contAtomicHardyEPow n p q s f < ⊤

/-- Equivalence unfolding `MemContAtomicHardy`. -/
theorem memContAtomicHardy_def (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ) (f : (Fin n → ℝ) → ℂ) :
    MemContAtomicHardy n p q s f ↔ contAtomicHardyEPow n p q s f < ⊤ := Iff.rfl

/-- Upper bound on `contAtomicHardyEPow` from any valid atomic decomposition. -/
theorem contAtomicHardyEPow_le_of_decomp {f : (Fin n → ℝ) → ℂ} {lam : ℕ → ℂ}
    {Q : ℕ → Set (Fin n → ℝ)} {a : ℕ → (Fin n → ℝ) → ℂ}
    (h : IsContAtomicDecomp p q s f lam Q a) :
    contAtomicHardyEPow n p q s f ≤ ∑' k : ℕ, ‖lam k‖ₑ ^ p := iInf₂_le_of_le lam Q (iInf₂_le a h)

/-- Characterization of `MemContAtomicHardy` by existence of a valid atomic decomposition. -/
theorem memContAtomicHardy_iff {f : (Fin n → ℝ) → ℂ} :
    MemContAtomicHardy n p q s f ↔ ∃ lam Q a, IsContAtomicDecomp p q s f lam Q a := by
  constructor
  · intro hf; by_contra hnone; push Not at hnone; exact hf.ne (by simp [contAtomicHardyEPow, hnone])
  · rintro ⟨lam, Q, a, h⟩; exact (contAtomicHardyEPow_le_of_decomp h).trans_lt h.tsum_lt_top

/-- Existence of a near-optimal atomic decomposition within `ε > 0` of `contAtomicHardyEPow`. -/
theorem exists_contAtomicDecomp_lt_add {f : (Fin n → ℝ) → ℂ} (hf : MemContAtomicHardy n p q s f)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (lam : ℕ → ℂ) (Q : ℕ → Set (Fin n → ℝ)) (a : ℕ → (Fin n → ℝ) → ℂ),
      IsContAtomicDecomp p q s f lam Q a ∧
      ∑' k : ℕ, ‖lam k‖ₑ ^ p < contAtomicHardyEPow n p q s f + ε := by
  obtain ⟨lam, hlam⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right hf.ne hε.ne')
  obtain ⟨Q, hQ⟩ := iInf_lt_iff.mp hlam; obtain ⟨a, ha⟩ := iInf_lt_iff.mp hQ
  obtain ⟨hdec, hval⟩ := iInf_lt_iff.mp ha; exact ⟨lam, Q, a, hdec, hval⟩

/-- Every element of `H^{p, q, s}_{at}(ℝ^n)` is locally integrable on `ℝ^n`. -/
theorem MemContAtomicHardy.locallyIntegrable {f : (Fin n → ℝ) → ℂ}
    (hf : MemContAtomicHardy n p q s f) : LocallyIntegrable f volume :=
  let ⟨_, _, _, h⟩ := memContAtomicHardy_iff.mp hf; h.locallyIntegrable

/-- Every element of `H^{p, q, s}_{at}(ℝ^n)` is strongly measurable modulo null sets. -/
@[fun_prop] theorem MemContAtomicHardy.aestronglyMeasurable {f : (Fin n → ℝ) → ℂ}
    (hf : MemContAtomicHardy n p q s f) : AEStronglyMeasurable f volume :=
  hf.locallyIntegrable.aestronglyMeasurable

/-- Invariance of `contAtomicHardyEPow` under almost-everywhere equality. -/
theorem contAtomicHardyEPow_congr_ae (p : ℝ) (q : ℝ≥0∞) (s : ℕ) {f g : (Fin n → ℝ) → ℂ}
    (hfg : f =ᵐ[volume] g) : contAtomicHardyEPow n p q s f = contAtomicHardyEPow n p q s g :=
  le_antisymm (le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hdec ↦
      contAtomicHardyEPow_le_of_decomp (hdec.congr_ae hfg.symm))
    (le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hdec ↦
      contAtomicHardyEPow_le_of_decomp (hdec.congr_ae hfg))

/-- Invariance of `MemContAtomicHardy` under almost-everywhere equality. -/
theorem MemContAtomicHardy.congr_ae {f g : (Fin n → ℝ) → ℂ} (hf : MemContAtomicHardy n p q s f)
    (hfg : f =ᵐ[volume] g) : MemContAtomicHardy n p q s g := by
  rwa [MemContAtomicHardy, ← contAtomicHardyEPow_congr_ae p q s hfg]

/-- Equivalence of `MemContAtomicHardy` for almost-everywhere equal functions. -/
theorem memContAtomicHardy_congr_ae (p : ℝ) (q : ℝ≥0∞) (s : ℕ) {f g : (Fin n → ℝ) → ℂ}
    (hfg : f =ᵐ[volume] g) : MemContAtomicHardy n p q s f ↔ MemContAtomicHardy n p q s g :=
  ⟨fun hf ↦ hf.congr_ae hfg, fun hg ↦ hg.congr_ae hfg.symm⟩

/-- Monotonicity of `contAtomicHardyEPow` as the atom integrability exponent `q` decreases. -/
theorem contAtomicHardyEPow_le_of_q_le (p : ℝ) {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂)
    (s : ℕ) (f : (Fin n → ℝ) → ℂ) :
    contAtomicHardyEPow n p q₁ s f ≤ contAtomicHardyEPow n p q₂ s f :=
  le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hdec ↦
    contAtomicHardyEPow_le_of_decomp
      ⟨hdec.locallyIntegrable, hdec.tsum_lt_top, fun k ↦ (hdec.atom k).mono hq₁ hq₁₂ le_rfl,
        hdec.hasSum⟩

/-- Inclusion `H^{p, q₂, s}_{at}(ℝ^n) ⊆ H^{p, q₁, s}_{at}(ℝ^n)` for `0 < q₁ ≤ q₂`. -/
theorem MemContAtomicHardy.mono_q {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂)
    {f : (Fin n → ℝ) → ℂ} (hf : MemContAtomicHardy n p q₂ s f) : MemContAtomicHardy n p q₁ s f :=
  (contAtomicHardyEPow_le_of_q_le p hq₁ hq₁₂ s f).trans_lt hf

/-- Canonical zero-coefficient atomic decomposition of the zero function for `0 < p`. -/
theorem isContAtomicDecomp_zero (p : ℝ) (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ) :
    IsContAtomicDecomp p q s (0 : (Fin n → ℝ) → ℂ) (fun _ ↦ 0) (fun _ ↦ contCube 0 1)
      (fun _ _ ↦ 0) where
  locallyIntegrable := locallyIntegrable_zero; tsum_lt_top := by simp [ENNReal.zero_rpow_of_pos hp₀]
  atom _ := isContCubePQAtom_zero p q s (isContCube_contCube 0 one_pos)
  hasSum _ _ := by simp [hasSum_zero]

/-- Vanishing of `contAtomicHardyEPow` on the zero function (`0 < p`). -/
theorem contAtomicHardyEPow_zero (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ) :
    contAtomicHardyEPow n p q s 0 = 0 :=
  le_antisymm ((contAtomicHardyEPow_le_of_decomp (isContAtomicDecomp_zero p hp₀ q s)).trans_eq
    (by simp [ENNReal.zero_rpow_of_pos hp₀])) bot_le

/-- Vanishing of `contAtomicHardyENorm` on the zero function (`0 < p`). -/
theorem contAtomicHardyENorm_zero (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ) :
    contAtomicHardyENorm n p q s 0 = 0 := by
  rw [contAtomicHardyENorm, contAtomicHardyEPow_zero hp₀,
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp₀)]

/-- Vanishing of `contAtomicHardyNorm` on the zero function (`0 < p`). -/
theorem contAtomicHardyNorm_zero (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ) :
    contAtomicHardyNorm n p q s 0 = 0 := by
      simp [contAtomicHardyNorm, contAtomicHardyENorm_zero hp₀]

/-- The zero function belongs to `H^{p, q, s}_{at}(ℝ^n)` for `0 < p`. -/
theorem memContAtomicHardy_zero (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ) :
    MemContAtomicHardy n p q s 0 := by simp [MemContAtomicHardy, contAtomicHardyEPow_zero hp₀]

/-- Single-atom energy bound `contAtomicHardyEPow n p q s (c • a₀) ≤ ‖c‖ₑ ^ p` (`0 < p`,
`1 ≤ q`). -/
theorem contAtomicHardyEPow_single_atom (hp₀ : 0 < p) (hq : 1 ≤ q) {Q₀ : Set (Fin n → ℝ)}
    {a₀ : (Fin n → ℝ) → ℂ} (ha₀ : IsContCubePQAtom p q s Q₀ a₀) (c : ℂ) :
    contAtomicHardyEPow n p q s (c • a₀) ≤ ‖c‖ₑ ^ p := by
  let lam : ℕ → ℂ := fun k ↦ if k = 0 then c else 0
  have hts : (∑' k : ℕ, ‖lam k‖ₑ ^ p) = ‖c‖ₑ ^ p := by
    rw [show (fun k : ℕ ↦ ‖lam k‖ₑ ^ p) = fun k ↦ if k = 0 then ‖c‖ₑ ^ p else 0 from
      funext fun k ↦ by rcases k with _ | k <;> simp [lam, ENNReal.zero_rpow_of_pos hp₀],
        tsum_ite_eq]
  have hdec : IsContAtomicDecomp p q s (c • a₀) lam
      (fun k ↦ if k = 0 then Q₀ else contCube 0 1) (fun k ↦ if k = 0 then a₀ else 0) :=
    ⟨((ha₀.integrable hq).smul c).locallyIntegrable,
      hts ▸ ENNReal.rpow_lt_top_of_nonneg hp₀.le eNorm_ne_top,
      fun k ↦ by rcases k with _ | k
                 exacts [ha₀, isContCubePQAtom_zero p q s (isContCube_contCube 0 one_pos)],
      fun φ _ ↦ by
        rw [show (fun k : ℕ ↦ lam k * ∫ x, (if k = 0 then a₀ else 0) x * φ x) =
            fun k ↦ if k = 0 then c * ∫ x, a₀ x * φ x else 0 from
            funext fun k ↦ by rcases k with _ | k <;> simp [lam],
          show ∫ x, (c • a₀) x * φ x = c * ∫ x, a₀ x * φ x by
            simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]]
        exact hasSum_ite_eq 0 _⟩
  exact (contAtomicHardyEPow_le_of_decomp hdec).trans_eq hts

/-- Every continuous `(p, q, s)`-atom (`0 < p`, `1 ≤ q`) belongs to `H^{p, q, s}_{at}(ℝ^n)`. -/
theorem IsContCubePQAtom.memContAtomicHardy (hp₀ : 0 < p) (hq : 1 ≤ q) {Q₀ : Set (Fin n → ℝ)}
    {a₀ : (Fin n → ℝ) → ℂ} (ha₀ : IsContCubePQAtom p q s Q₀ a₀) :
    MemContAtomicHardy n p q s a₀ := by
  have hle := contAtomicHardyEPow_single_atom hp₀ hq ha₀ 1
  simp only [one_smul, eNorm_one, ENNReal.one_rpow] at hle; exact hle.trans_lt ENNReal.one_lt_top

private def interleaveContSeq {α : Type*} (u v : ℕ → α) (k : ℕ) : α :=
  if k % 2 = 0 then u (k / 2) else v (k / 2)

@[simp] private lemma interleaveContSeq_two_mul {α : Type*} (u v : ℕ → α) (k : ℕ) :
    interleaveContSeq u v (2 * k) = u k := by simp [interleaveContSeq]

@[simp] private lemma interleaveContSeq_two_mul_add_one {α : Type*} (u v : ℕ → α) (k : ℕ) :
    interleaveContSeq u v (2 * k + 1) = v k := by simp [interleaveContSeq, Nat.add_div]

/-- Subadditivity (`p`-triangle inequality) of `contAtomicHardyEPow`. -/
theorem contAtomicHardyEPow_add_le (p : ℝ) (q : ℝ≥0∞) (s : ℕ) (f g : (Fin n → ℝ) → ℂ) :
    contAtomicHardyEPow n p q s (f + g) ≤
      contAtomicHardyEPow n p q s f + contAtomicHardyEPow n p q s g := by
  by_cases hf : MemContAtomicHardy n p q s f
  · by_cases hg : MemContAtomicHardy n p q s g
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hhalf : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
        ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofNat_ne_top
      obtain ⟨lam₁, Q₁, a₁, h₁, hlt₁⟩ := exists_contAtomicDecomp_lt_add hf hhalf
      obtain ⟨lam₂, Q₂, a₂, h₂, hlt₂⟩ := exists_contAtomicDecomp_lt_add hg hhalf
      let lam := interleaveContSeq lam₁ lam₂
      let Q := interleaveContSeq Q₁ Q₂; let a := interleaveContSeq a₁ a₂
      have hsum_en : (∑' k : ℕ, ‖lam k‖ₑ ^ p) =
          (∑' k : ℕ, ‖lam₁ k‖ₑ ^ p) + ∑' k : ℕ, ‖lam₂ k‖ₑ ^ p := by
        simpa [lam] using (tsum_even_add_odd (f := fun k : ℕ ↦ ‖lam k‖ₑ ^ p)
          CompleteLattice.summable CompleteLattice.summable).symm
      have hdec : IsContAtomicDecomp p q s (f + g) lam Q a :=
        ⟨h₁.locallyIntegrable.add h₂.locallyIntegrable,
          hsum_en ▸ ENNReal.add_lt_top.mpr ⟨h₁.tsum_lt_top, h₂.tsum_lt_top⟩,
          fun k ↦ by dsimp [Q, a, interleaveContSeq]; split_ifs
                     exacts [h₁.atom (k / 2), h₂.atom (k / 2)],
          fun φ hφ ↦ by
            have he : HasSum (fun k ↦ lam (2 * k) * ∫ x, a (2 * k) x * φ x) (∫ x, f x * φ x) := by
              simpa [lam, a] using h₁.hasSum φ hφ
            have ho : HasSum (fun k ↦ lam (2 * k + 1) * ∫ x, a (2 * k + 1) x * φ x)
                (∫ x, g x * φ x) := by simpa [lam, a] using h₂.hasSum φ hφ
            have hsum := tsum_even_add_odd (f := fun k ↦ lam k * ∫ x, a k x * φ x)
              he.summable ho.summable
            rw [he.tsum_eq, ho.tsum_eq] at hsum
            have hint : ∀ {u}, LocallyIntegrable u volume → Integrable (fun x ↦ u x * φ x) volume :=
              fun hu ↦ by simpa [smul_eq_mul] using
                hu.integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2
            have hfg_eq : ∫ x, (f + g) x * φ x = (∫ x, f x * φ x) + ∫ x, g x * φ x := by
              simp only [Pi.add_apply, add_mul]
              exact integral_add (hint h₁.locallyIntegrable) (hint h₂.locallyIntegrable)
            have hhas := (Summable.even_add_odd (f := fun k ↦ lam k * ∫ x, a k x * φ x)
              he.summable ho.summable).hasSum
            rwa [← hsum, ← hfg_eq] at hhas⟩
      calc contAtomicHardyEPow n p q s (f + g) ≤ ∑' k : ℕ, ‖lam k‖ₑ ^ p :=
            contAtomicHardyEPow_le_of_decomp hdec
        _ = (∑' k : ℕ, ‖lam₁ k‖ₑ ^ p) + ∑' k : ℕ, ‖lam₂ k‖ₑ ^ p := hsum_en
        _ ≤ (contAtomicHardyEPow n p q s f + (ε : ℝ≥0∞) / 2) +
              (contAtomicHardyEPow n p q s g + (ε : ℝ≥0∞) / 2) := add_le_add hlt₁.le hlt₂.le
        _ = contAtomicHardyEPow n p q s f + contAtomicHardyEPow n p q s g + ε := by
            rw [add_add_add_comm, ENNReal.add_halves]
    · rw [eq_top_iff.mpr (not_lt.mp hg)]; simp
  · rw [eq_top_iff.mpr (not_lt.mp hf)]; simp

/-- Homogeneity `contAtomicHardyEPow n p q s (c • f) = ‖c‖ₑ ^ p * contAtomicHardyEPow n p q s f`
for `0 < p`. -/
theorem contAtomicHardyEPow_smul (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ) (c : ℂ)
    (f : (Fin n → ℝ) → ℂ) :
    contAtomicHardyEPow n p q s (c • f) = ‖c‖ₑ ^ p * contAtomicHardyEPow n p q s f := by
  have hle : ∀ (d : ℂ) (g : (Fin n → ℝ) → ℂ),
      contAtomicHardyEPow n p q s (d • g) ≤ ‖d‖ₑ ^ p * contAtomicHardyEPow n p q s g := by
    intro d g; by_cases hd : d = 0
    · subst hd; simp [contAtomicHardyEPow_zero hp₀, ENNReal.zero_rpow_of_pos hp₀]
    · let M : ℝ≥0∞ := ‖d‖ₑ ^ p
      have hM0 : M ≠ 0 := fun h ↦ by
        rcases ENNReal.rpow_eq_zero_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        exacts [hd (eNorm_eq_zero.mp h1), eNorm_ne_top h1]
      have hMtop : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp₀.le eNorm_ne_top
      change contAtomicHardyEPow n p q s (d • g) ≤ M * contAtomicHardyEPow n p q s g
      rw [contAtomicHardyEPow_def, contAtomicHardyEPow_def]
      simp_rw [ENNReal.mul_iInf_of_ne hM0 hMtop]
      refine le_iInf fun lam ↦ le_iInf fun Q ↦ le_iInf fun a ↦ le_iInf fun hdec ↦ ?_
      have heq : (∑' k : ℕ, ‖d * lam k‖ₑ ^ p) = M * ∑' k : ℕ, ‖lam k‖ₑ ^ p := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun k ↦ by rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
      have hdec' : IsContAtomicDecomp p q s (d • g) (fun k ↦ d * lam k) Q a :=
        ⟨hdec.locallyIntegrable.smul d, heq ▸ ENNReal.mul_lt_top hMtop.lt_top hdec.tsum_lt_top,
          hdec.atom, fun φ hφ ↦ by
            rw [show ∫ x, (d • g) x * φ x = d * ∫ x, g x * φ x by
              simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]]
            simpa [mul_assoc] using (hdec.hasSum φ hφ).const_smul d⟩
      exact (contAtomicHardyEPow_le_of_decomp hdec').trans_eq heq
  by_cases hc : c = 0
  · subst hc; simp [contAtomicHardyEPow_zero hp₀, ENNReal.zero_rpow_of_pos hp₀]
  · refine le_antisymm (hle c f) ?_
    have hinv : ‖c‖ₑ ^ p * contAtomicHardyEPow n p q s f ≤
        ‖c‖ₑ ^ p * (‖c⁻¹‖ₑ ^ p * contAtomicHardyEPow n p q s (c • f)) :=
      mul_le_mul_of_nonneg_left (by simpa [inv_smul_smul₀ hc] using hle c⁻¹ (c • f)) bot_le
    have hprod : ‖c‖ₑ ^ p * ‖c⁻¹‖ₑ ^ p = 1 := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one,
        ENNReal.one_rpow]
    rwa [← mul_assoc, hprod, one_mul] at hinv

/-- Positive homogeneity of `contAtomicHardyENorm` for `0 < p`. -/
theorem contAtomicHardyENorm_smul (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ) (c : ℂ)
    (f : (Fin n → ℝ) → ℂ) :
    contAtomicHardyENorm n p q s (c • f) = ‖c‖ₑ * contAtomicHardyENorm n p q s f := by
  simp only [contAtomicHardyENorm, contAtomicHardyEPow_smul hp₀,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one]

/-- Positive homogeneity of `contAtomicHardyNorm` for `0 < p`. -/
theorem contAtomicHardyNorm_smul (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ) (c : ℂ) (f : (Fin n → ℝ) → ℂ) :
    contAtomicHardyNorm n p q s (c • f) = ‖c‖ * contAtomicHardyNorm n p q s f := by
  simp [contAtomicHardyNorm, contAtomicHardyENorm_smul hp₀, ENNReal.toReal_mul, ← ofReal_norm]

/-- Symmetry `contAtomicHardyEPow n p q s (-f) = contAtomicHardyEPow n p q s f` for `0 < p`. -/
theorem contAtomicHardyEPow_neg (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ) (f : (Fin n → ℝ) → ℂ) :
    contAtomicHardyEPow n p q s (-f) = contAtomicHardyEPow n p q s f := by
  rw [← neg_one_smul ℂ f, contAtomicHardyEPow_smul hp₀]; simp [ENNReal.one_rpow]

private lemma locallyIntegrable_sub_right {g : (Fin n → ℝ) → ℂ} (hg : LocallyIntegrable g volume)
    (w : Fin n → ℝ) : LocallyIntegrable (fun x ↦ g (x - w)) volume := by
  rw [locallyIntegrable_iff] at hg ⊢; intro K hK
  have hmp := measurePreserving_sub_right (volume : Measure (Fin n → ℝ)) w
  have hint : Integrable (((fun x ↦ x - w) '' K).indicator g) volume :=
    (hg ((fun x ↦ x - w) '' K) (hK.image (continuous_sub_right w))).integrable_indicator
      (hK.image (continuous_sub_right w)).isClosed.measurableSet
  have hind : K.indicator (fun x ↦ g (x - w)) =
      (((fun x ↦ x - w) '' K).indicator g) ∘ (fun x ↦ x - w) := by
    ext x; by_cases hx : x ∈ K
    · simp [hx, Set.mem_image_of_mem _ hx]
    · have hnot : x - w ∉ (fun y ↦ y - w) '' K := by
        rintro ⟨y, hy, hyx⟩; exact hx ((sub_left_injective hyx) ▸ hy)
      simp [hx, hnot]
  change IntegrableOn (fun x ↦ g (x - w)) K volume
  rw [← integrable_indicator_iff hK.isClosed.measurableSet, hind]
  exact (hmp.integrable_comp_emb (Homeomorph.subRight w).measurableEmbedding).mpr hint

/-- Spatial translation invariance of `contAtomicHardyEPow` for `1 ≤ q`. -/
theorem contAtomicHardyEPow_translate (p : ℝ) (hq : 1 ≤ q) (s : ℕ) (f : (Fin n → ℝ) → ℂ)
    (v : Fin n → ℝ) :
    contAtomicHardyEPow n p q s (fun x ↦ f (x - v)) = contAtomicHardyEPow n p q s f := by
  have hshift : ∀ (g : (Fin n → ℝ) → ℂ) (w : Fin n → ℝ),
      contAtomicHardyEPow n p q s (fun x ↦ g (x - w)) ≤ contAtomicHardyEPow n p q s g := by
    intro g w; refine le_iInf fun lam ↦ le_iInf fun Q ↦ le_iInf fun a ↦ le_iInf fun hdec ↦ ?_
    have hmp := measurePreserving_sub_right (volume : Measure (Fin n → ℝ)) w
    have hemb := (Homeomorph.subRight w).measurableEmbedding
    refine contAtomicHardyEPow_le_of_decomp
      ⟨locallyIntegrable_sub_right hdec.locallyIntegrable w, hdec.tsum_lt_top,
        fun k ↦ (hdec.atom k).translate hq w, fun φ hφ ↦ by
          let ψ : (Fin n → ℝ) → ℂ := fun y ↦ φ (y + w)
          have hψ : IsContTestFun n s ψ := ⟨hφ.1.comp (contDiff_id.add contDiff_const),
            show HasCompactSupport (φ ∘ Homeomorph.addRight w) from
              hφ.2.comp_homeomorph (Homeomorph.addRight w)⟩
          simp_rw [show ∀ k : ℕ, ∫ x, a k (x - w) * φ x = ∫ y, a k y * ψ y from fun k ↦ by
              simpa [ψ] using hmp.integral_comp hemb (fun y ↦ a k y * ψ y),
            show ∫ x, g (x - w) * φ x = ∫ y, g y * ψ y by
              simpa [ψ] using hmp.integral_comp hemb (fun y ↦ g y * ψ y)]
          exact hdec.hasSum ψ hψ⟩
  refine le_antisymm (hshift f v) ?_
  simpa [sub_neg_eq_add, add_sub_cancel_right] using hshift (fun x ↦ f (x - v)) (-v)

/-- Closure of `MemContAtomicHardy` under pointwise addition. -/
theorem MemContAtomicHardy.add {f g : (Fin n → ℝ) → ℂ} (hf : MemContAtomicHardy n p q s f)
    (hg : MemContAtomicHardy n p q s g) : MemContAtomicHardy n p q s (f + g) :=
  (contAtomicHardyEPow_add_le p q s f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

/-- Closure of `MemContAtomicHardy` under scalar multiplication (`0 < p`). -/
theorem MemContAtomicHardy.smul (hp₀ : 0 < p) (c : ℂ) {f : (Fin n → ℝ) → ℂ}
    (hf : MemContAtomicHardy n p q s f) : MemContAtomicHardy n p q s (c • f) := by
  rw [MemContAtomicHardy, contAtomicHardyEPow_smul hp₀]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp₀.le eNorm_ne_top) hf

/-- Closure of `MemContAtomicHardy` under negation (`0 < p`). -/
theorem MemContAtomicHardy.neg (hp₀ : 0 < p) {f : (Fin n → ℝ) → ℂ}
    (hf : MemContAtomicHardy n p q s f) : MemContAtomicHardy n p q s (-f) := by
  simpa [MemContAtomicHardy, contAtomicHardyEPow_neg hp₀] using hf

/-- Closure of `MemContAtomicHardy` under subtraction (`0 < p`). -/
theorem MemContAtomicHardy.sub (hp₀ : 0 < p) {f g : (Fin n → ℝ) → ℂ}
    (hf : MemContAtomicHardy n p q s f) (hg : MemContAtomicHardy n p q s g) :
    MemContAtomicHardy n p q s (f - g) := by simpa [sub_eq_add_neg] using hf.add (hg.neg hp₀)

/-- Closure of `MemContAtomicHardy` under spatial translation (`1 ≤ q`). -/
theorem MemContAtomicHardy.translate (hq : 1 ≤ q) {f : (Fin n → ℝ) → ℂ}
    (hf : MemContAtomicHardy n p q s f) (v : Fin n → ℝ) :
    MemContAtomicHardy n p q s (fun x ↦ f (x - v)) := by
  simpa [MemContAtomicHardy, contAtomicHardyEPow_translate p hq s] using hf

/-! #### Distributional Pairing Bounds, Uniqueness, and `L¹` Embedding at `p = 1` -/

/-- Continuity of the distributional pairing `f ↦ contPairing f φ` on `H^{p, q, s}_{at}(ℝ^n)`
for `0 < p ≤ 1 ≤ q`, `discreteHardyOrder n p ≤ s`, and `φ ∈ C_c^{s+1}(ℝ^n)`. -/
theorem enorm_contPairing_le_mul_contAtomicHardyENorm (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hq : 1 ≤ q)
    (hs : discreteHardyOrder n p ≤ s) {φ : (Fin n → ℝ) → ℂ} (hφ : IsContTestFun n s φ) :
    ∃ C ≥ 0, ∀ f : (Fin n → ℝ) → ℂ,
      ‖contPairing f φ‖ₑ ≤ ENNReal.ofReal C * contAtomicHardyENorm n p q s f := by
  obtain ⟨C₀, _, hC⟩ := hφ.exists_uniform_bound_atom_integral_mul hp₀ hp₁ hq hs
  let C : ℝ := max C₀ 1; have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hCp0 : (ENNReal.ofReal C) ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hC_pos) ENNReal.ofReal_ne_top).ne'
  have hCpTop : (ENNReal.ofReal C) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp₀.le ENNReal.ofReal_ne_top
  refine ⟨C, hC_pos.le, fun f ↦ ?_⟩
  have hpow : ‖contPairing f φ‖ₑ ^ p ≤ (ENNReal.ofReal C) ^ p * contAtomicHardyEPow n p q s f := by
    rw [contAtomicHardyEPow_def]; simp_rw [ENNReal.mul_iInf_of_ne hCp0 hCpTop]
    refine le_iInf fun lam ↦ le_iInf fun Q ↦ le_iInf fun a ↦ le_iInf fun hdec ↦ ?_
    have hsum_lam := hdec.summable_lam hp₀ hp₁
    have hterm_le : ∀ k, ‖lam k * ∫ x, a k x * φ x‖ ≤ C * ‖lam k‖ := fun k ↦ by
      rw [norm_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left ((hC (hdec.atom k)).trans (le_max_left _ _)) (norm_nonneg _)
    have hterm_sum : Summable fun k : ℕ ↦ ‖lam k * ∫ x, a k x * φ x‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hsum_lam.mul_left C)
    have hle_real : ‖contPairing f φ‖ ≤ C * ∑' k : ℕ, ‖lam k‖ := by
      rw [contPairing_def, ← (hdec.hasSum φ hφ).tsum_eq]
      refine (norm_tsum_le_tsum_norm hterm_sum).trans ?_; rw [← tsum_mul_left]
      exact Summable.tsum_le_tsum hterm_le hterm_sum (hsum_lam.mul_left C)
    have hlq := ENNReal.Lq_le_Lp_tsum (fun k ↦ ‖lam k‖ₑ) hp₀ hp₁
    simp only [ENNReal.rpow_one, one_div_one] at hlq
    have hlam_en : ENNReal.ofReal (∑' k : ℕ, ‖lam k‖) = ∑' k : ℕ, ‖lam k‖ₑ := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_lam]
      exact tsum_congr fun k ↦ ofReal_norm (lam k)
    have hbase : ‖contPairing f φ‖ₑ ≤ ENNReal.ofReal C * (∑' k : ℕ, ‖lam k‖ₑ ^ p) ^ (1 / p) := by
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal hle_real).trans_eq
        (by rw [ENNReal.ofReal_mul hC_pos.le,
          hlam_en]) |>.trans (mul_le_mul_of_nonneg_left hlq bot_le)
    refine (ENNReal.rpow_le_rpow hbase hp₀.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp₀.ne', ENNReal.rpow_one]
  have hrt := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp₀.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp₀.ne', ENNReal.rpow_one] at hrt

/-- Definiteness of `contAtomicHardyEPow`: `contAtomicHardyEPow n p q s f = 0` iff
`f =ᵐ[volume] 0` (`0 < p ≤ 1 ≤ q`, `discreteHardyOrder n p ≤ s`). -/
theorem contAtomicHardyEPow_eq_zero_iff (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hq : 1 ≤ q)
    (hs : discreteHardyOrder n p ≤ s) {f : (Fin n → ℝ) → ℂ} :
    contAtomicHardyEPow n p q s f = 0 ↔ f =ᵐ[volume] 0 := by
  constructor
  · intro hz
    have hf_mem : MemContAtomicHardy n p q s f := by
      rw [MemContAtomicHardy, hz]; exact ENNReal.zero_lt_top
    have hnorm0 : contAtomicHardyENorm n p q s f = 0 := by
      rw [contAtomicHardyENorm_def, hz, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp₀)]
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf_mem.locallyIntegrable fun g hg hsupp ↦ ?_
    obtain ⟨C, _, hC⟩ := enorm_contPairing_le_mul_contAtomicHardyENorm hp₀ hp₁ hq hs
      (IsContTestFun.of_real_contDiff (n := n) (s := s)
        (hg.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp)
    have hint0 : contPairing f (fun x ↦ (g x : ℂ)) = 0 :=
      eNorm_eq_zero.mp (le_antisymm (by simpa [hnorm0] using hC f) bot_le)
    simpa [contPairing_def, Complex.real_smul, mul_comm] using hint0
  · intro hfg; rw [contAtomicHardyEPow_congr_ae p q s hfg, contAtomicHardyEPow_zero hp₀]

/-- At `p = 1`, any valid atomic decomposition represents `f` as the almost-everywhere `L¹` sum
`∑' k, lam k • a k`. -/
theorem IsContAtomicDecomp.tsum_ae_eq_of_p_eq_one (hq : 1 ≤ q) {f : (Fin n → ℝ) → ℂ}
    {lam : ℕ → ℂ} {Q : ℕ → Set (Fin n → ℝ)} {a : ℕ → (Fin n → ℝ) → ℂ}
    (hdec : IsContAtomicDecomp 1 q s f lam Q a) :
    f =ᵐ[volume] fun x ↦ ∑' k : ℕ, lam k • a k x := by
  have hnorm := summable_norm_mul_integral_norm_of_p_eq_one hq hdec.tsum_lt_top hdec.atom
  have hts_dec := isContAtomicDecomp_of_summable_integral_norm hq hdec.tsum_lt_top hdec.atom hnorm
    (Filter.EventuallyEq.refl _ _)
  refine ae_eq_of_integral_contDiff_smul_eq hdec.locallyIntegrable hts_dec.locallyIntegrable
    fun g hg hsupp ↦ ?_
  have hφ := IsContTestFun.of_real_contDiff (n := n) (s := s)
    (hg.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp
  simpa [Complex.real_smul, mul_comm] using (hdec.hasSum _ hφ).unique (hts_dec.hasSum _ hφ)

/-- Every element of `H^{1, q, s}_{at}(ℝ^n)` (`1 ≤ q`) is Lebesgue integrable on `ℝ^n`. -/
@[fun_prop] theorem MemContAtomicHardy.integrable_of_p_eq_one (hq : 1 ≤ q)
    {f : (Fin n → ℝ) → ℂ} (hf : MemContAtomicHardy n 1 q s f) : Integrable f volume := by
  obtain ⟨lam, Q, a, hdec⟩ := memContAtomicHardy_iff.mp hf
  have hnorm := summable_norm_mul_integral_norm_of_p_eq_one hq hdec.tsum_lt_top hdec.atom
  obtain ⟨hint, _, _⟩ := integrable_tsum_of_summable_integral_norm
    (fun k ↦ (hdec.atom k).integrable hq) hnorm
  exact hint.congr (hdec.tsum_ae_eq_of_p_eq_one hq).symm

/-- Continuous embedding `H^{1, q, s}_{at}(ℝ^n) ↪ L¹(ℝ^n)` for `1 ≤ q`. -/
theorem eLpNorm_one_le_contAtomicHardyENorm_of_p_eq_one (hq : 1 ≤ q) (f : (Fin n → ℝ) → ℂ) :
    eLpNorm f 1 volume ≤ contAtomicHardyENorm n 1 q s f := by
  rw [contAtomicHardyENorm_def, div_one, ENNReal.rpow_one, contAtomicHardyEPow_def]
  refine le_iInf fun lam ↦ le_iInf fun Q ↦ le_iInf fun a ↦ le_iInf fun hdec ↦ ?_
  have hnorm := summable_norm_mul_integral_norm_of_p_eq_one hq hdec.tsum_lt_top hdec.atom
  obtain ⟨_, _, hlp⟩ := integrable_tsum_of_summable_integral_norm
    (fun k ↦ (hdec.atom k).integrable hq) hnorm
  rw [eLpNorm_congr_ae (hdec.tsum_ae_eq_of_p_eq_one hq)]
  have hlam_sum := summable_norm_of_tsum_enorm_rpow_lt_top zero_lt_one le_rfl hdec.tsum_lt_top
  have hle : ∑' k : ℕ, ‖lam k‖ * ∫ x, ‖a k x‖ ≤ ∑' k : ℕ, ‖lam k‖ := Summable.tsum_le_tsum
    (fun k ↦ mul_le_of_le_one_right (norm_nonneg _) ((hdec.atom k).integral_norm_le_one hq))
    hnorm hlam_sum
  refine hlp.trans ((ENNReal.ofReal_le_ofReal hle).trans_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hlam_sum]
  exact tsum_congr fun k ↦ by simp [← ofReal_norm]

/-- Every element of `H^{1, q, s}_{at}(ℝ^n)` (`1 ≤ q`) has vanishing Lebesgue integral. -/
theorem integral_eq_zero_of_memContAtomicHardy_p_eq_one (hq : 1 ≤ q) {f : (Fin n → ℝ) → ℂ}
    (hf : MemContAtomicHardy n 1 q s f) : ∫ x, f x = 0 := by
  obtain ⟨lam, Q, a, hdec⟩ := memContAtomicHardy_iff.mp hf
  have hnorm := summable_norm_mul_integral_norm_of_p_eq_one hq hdec.tsum_lt_top hdec.atom
  have hg : ∀ k, Integrable (fun x ↦ lam k • a k x) volume :=
    fun k ↦ ((hdec.atom k).integrable hq).smul (lam k)
  rw [integral_congr_ae (hdec.tsum_ae_eq_of_p_eq_one hq),
    ← integral_tsum_of_summable_integral_norm hg
      (by simpa [smul_eq_mul, norm_mul, integral_const_mul] using hnorm)]
  simp only [smul_eq_mul, integral_const_mul, (hdec.atom _).integral_eq_zero, mul_zero, tsum_zero]

/-- The continuous atomic Hardy space `H^{p, q, s}_{at}(ℝ^n)` as a subtype of `AEEqFun`. -/
structure ContAtomicHardySpace (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ) where
  /-- Underlying equivalence class of measurable functions modulo a.e. equality. -/
  toAEEqFun : (Fin n → ℝ) →ₘ[volume] ℂ
  /-- Membership witness in `H^{p, q, s}_{at}(ℝ^n)`. -/
  mem : MemContAtomicHardy n p q s toAEEqFun

namespace ContAtomicHardySpace

/-- Extensionality for `ContAtomicHardySpace`: equality holds iff underlying `AEEqFun` classes
agree. -/
@[ext] theorem ext {f g : ContAtomicHardySpace n p q s} (h : f.toAEEqFun = g.toAEEqFun) :
    f = g := by
  cases f; cases g; simp only [mk.injEq]; exact h

noncomputable instance instCoeFun :
    CoeFun (ContAtomicHardySpace n p q s) (fun _ ↦ (Fin n → ℝ) → ℂ) where
  coe f := f.toAEEqFun

noncomputable instance instZero [hp₀ : Fact (0 < p)] : Zero (ContAtomicHardySpace n p q s) where
  zero := ⟨0, (memContAtomicHardy_zero hp₀.out q s).congr_ae AEEqFun.coeFn_zero.symm⟩

noncomputable instance instAdd : Add (ContAtomicHardySpace n p q s) where
  add f g := ⟨f.toAEEqFun + g.toAEEqFun,
    (f.mem.add g.mem).congr_ae (AEEqFun.coeFn_add f.toAEEqFun g.toAEEqFun).symm⟩

noncomputable instance instNeg [hp₀ : Fact (0 < p)] : Neg (ContAtomicHardySpace n p q s) where
  neg f := ⟨-f.toAEEqFun, (f.mem.neg hp₀.out).congr_ae (AEEqFun.coeFn_neg f.toAEEqFun).symm⟩

noncomputable instance instSub [hp₀ : Fact (0 < p)] : Sub (ContAtomicHardySpace n p q s) where
  sub f g := ⟨f.toAEEqFun - g.toAEEqFun,
    (f.mem.sub hp₀.out g.mem).congr_ae (AEEqFun.coeFn_sub f.toAEEqFun g.toAEEqFun).symm⟩

noncomputable instance instSMul [hp₀ : Fact (0 < p)] : SMul ℂ (ContAtomicHardySpace n p q s) where
  smul c f := ⟨c • f.toAEEqFun,
    (f.mem.smul hp₀.out c).congr_ae (AEEqFun.coeFn_smul c f.toAEEqFun).symm⟩

noncomputable instance instAddCommGroup [Fact (0 < p)] :
    AddCommGroup (ContAtomicHardySpace n p q s) where
  add_assoc a b c := ext (add_assoc a.toAEEqFun b.toAEEqFun c.toAEEqFun)
  zero_add a := ext (zero_add a.toAEEqFun); add_zero a := ext (add_zero a.toAEEqFun)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel a.toAEEqFun); add_comm a b := ext (add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.toAEEqFun b.toAEEqFun)

noncomputable instance instModule [Fact (0 < p)] : Module ℂ (ContAtomicHardySpace n p q s) where
  one_smul a := ext (one_smul ℂ a.toAEEqFun); mul_smul c d a := ext (mul_smul c d a.toAEEqFun)
  smul_zero c := ext (smul_zero c); smul_add c a b := ext (smul_add c a.toAEEqFun b.toAEEqFun)
  add_smul c d a := ext (add_smul c d a.toAEEqFun); zero_smul a := ext (zero_smul ℂ a.toAEEqFun)

noncomputable instance instDist : Dist (ContAtomicHardySpace n p q s) where
  dist f g := (contAtomicHardyEPow n p q s (fun x ↦ f x - g x)).toReal

/-- Definitional expansion of the `p`-energy distance on `ContAtomicHardySpace`. -/
theorem dist_def (f g : ContAtomicHardySpace n p q s) :
    dist f g = (contAtomicHardyEPow n p q s (fun x ↦ f x - g x)).toReal := rfl

/-- Translation invariance of the distance on `ContAtomicHardySpace`. -/
theorem dist_add_right (f g h : ContAtomicHardySpace n p q s) :
    dist (f + h) (g + h) = dist f g := by
  rw [dist_def, dist_def, contAtomicHardyEPow_congr_ae p q s ?_]
  filter_upwards [AEEqFun.coeFn_add f.toAEEqFun h.toAEEqFun,
    AEEqFun.coeFn_add g.toAEEqFun h.toAEEqFun] with x hfx hgx
  change (f.toAEEqFun + h.toAEEqFun) x - (g.toAEEqFun + h.toAEEqFun) x = f x - g x
  rw [hfx, hgx]; simp only [Pi.add_apply]; ring

noncomputable instance instMetricSpace (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] [hq : Fact (1 ≤ q)]
    [hs : Fact (discreteHardyOrder n p ≤ s)] : MetricSpace (ContAtomicHardySpace n p q s) where
  dist_self f := by rw [dist_def, show (fun x ↦ f x - f x) = 0 by ext; simp,
    contAtomicHardyEPow_zero hp₀.out, ENNReal.toReal_zero]
  dist_comm f g := by rw [dist_def, dist_def, show (fun x ↦ g x - f x) =
    -(fun x ↦ f x - g x) by ext; simp, contAtomicHardyEPow_neg hp₀.out]
  dist_triangle f g h := by
    have hf : contAtomicHardyEPow n p q s (fun x ↦ f x - g x) ≠ ⊤ := (f.mem.sub hp₀.out g.mem).ne
    have hg : contAtomicHardyEPow n p q s (fun x ↦ g x - h x) ≠ ⊤ := (g.mem.sub hp₀.out h.mem).ne
    rw [dist_def, dist_def, dist_def, show (fun x ↦ f x - h x) = (fun x ↦ f x - g x) +
      (fun x ↦ g x - h x) by ext; simp [sub_add_sub_cancel], ← ENNReal.toReal_add hf hg]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,
      hg⟩) (contAtomicHardyEPow_add_le p q s _ _)
  eq_of_dist_eq_zero {f g} hfg := by
    have hlt := f.mem.sub hp₀.out g.mem
    rw [dist_def, ENNReal.toReal_eq_zero_iff] at hfg; rcases hfg with h0 | htop
    · rw [contAtomicHardyEPow_eq_zero_iff hp₀.out hp₁.out hq.out hs.out] at h0
      exact ext (AEEqFun.ext (h0.mono fun _ hx ↦ sub_eq_zero.mp hx))
    · exact False.elim (hlt.ne htop)

/-- Embed a function in `MemContAtomicHardy` into `ContAtomicHardySpace`. -/
noncomputable def ofFun {f : (Fin n → ℝ) → ℂ} (hf : MemContAtomicHardy n p q s f) :
    ContAtomicHardySpace n p q s :=
  ⟨AEEqFun.mk f hf.aestronglyMeasurable, hf.congr_ae (AEEqFun.coeFn_mk f _).symm⟩

/-- Almost-everywhere equality between the representative of `ofFun hf` and `f`. -/
theorem coeFn_ofFun {f : (Fin n → ℝ) → ℂ} (hf : MemContAtomicHardy n p q s f) :
    (ofFun hf : (Fin n → ℝ) → ℂ) =ᵐ[volume] f := AEEqFun.coeFn_mk f hf.aestronglyMeasurable

/-- Embed a continuous `(p, q, s)`-atom into `ContAtomicHardySpace`. -/
noncomputable def ofAtom (hp₀ : 0 < p) (hq : 1 ≤ q) {Q : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → ℂ}
    (ha : IsContCubePQAtom p q s Q a) : ContAtomicHardySpace n p q s :=
  ofFun (ha.memContAtomicHardy hp₀ hq)

end ContAtomicHardySpace

/-! #### Distributional Continuous Atomic Hardy Space -/

/-- Valid continuous `(p, q, s)`-atomic decomposition of a functional `Λ` on `C_c^{s+1}(ℝ^n)`. -/
structure IsContDistAtomicDecomp (p : ℝ) (q : ℝ≥0∞) (s : ℕ) (Λ : ((Fin n → ℝ) → ℂ) → ℂ)
    (lam : ℕ → ℂ) (Q : ℕ → Set (Fin n → ℝ)) (a : ℕ → (Fin n → ℝ) → ℂ) : Prop where
  /-- The `ℓ^p` energy `∑' k, ‖lam k‖ₑ ^ p` of the coefficient sequence is finite. -/
  tsum_lt_top : ∑' k : ℕ, ‖lam k‖ₑ ^ p < ∞
  /-- Each `a k` is a continuous `(p, q, s)`-atom supported on `Q k`. -/
  atom : ∀ k : ℕ, IsContCubePQAtom p q s (Q k) (a k)
  /-- Distributional pairing identity `∑' k, lam k * ∫ a_k φ = Λ φ` for all
  `φ ∈ C_c^{s+1}(ℝ^n)`. -/
  hasSum : ∀ φ : (Fin n → ℝ) → ℂ, IsContTestFun n s φ →
    HasSum (fun k : ℕ ↦ lam k * ∫ x, a k x * φ x) (Λ φ)

/-- Equivalence unfolding the fields of `IsContDistAtomicDecomp`. -/
theorem isContDistAtomicDecomp_def {Λ : ((Fin n → ℝ) → ℂ) → ℂ} {lam : ℕ → ℂ}
    {Q : ℕ → Set (Fin n → ℝ)} {a : ℕ → (Fin n → ℝ) → ℂ} :
    IsContDistAtomicDecomp p q s Λ lam Q a ↔ (∑' k : ℕ, ‖lam k‖ₑ ^ p < ∞) ∧
      (∀ k : ℕ, IsContCubePQAtom p q s (Q k) (a k)) ∧
      (∀ φ : (Fin n → ℝ) → ℂ, IsContTestFun n s φ →
        HasSum (fun k : ℕ ↦ lam k * ∫ x, a k x * φ x) (Λ φ)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Extended `p`-th power of the distributional continuous atomic Hardy quasinorm. -/
@[expose] noncomputable def contDistAtomicHardyEPow (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (Λ : ((Fin n → ℝ) → ℂ) → ℂ) : ℝ≥0∞ :=
  ⨅ (lam : ℕ → ℂ) (Q : ℕ → Set (Fin n → ℝ)) (a : ℕ → (Fin n → ℝ) → ℂ)
    (_ : IsContDistAtomicDecomp p q s Λ lam Q a), ∑' k : ℕ, ‖lam k‖ₑ ^ p

/-- Definitional expansion of `contDistAtomicHardyEPow`. -/
theorem contDistAtomicHardyEPow_def (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (Λ : ((Fin n → ℝ) → ℂ) → ℂ) :
    contDistAtomicHardyEPow n p q s Λ = ⨅ (lam : ℕ → ℂ) (Q : ℕ → Set (Fin n → ℝ))
      (a : ℕ → (Fin n → ℝ) → ℂ) (_ : IsContDistAtomicDecomp p q s Λ lam Q a),
      ∑' k : ℕ, ‖lam k‖ₑ ^ p := rfl

/-- Extended distributional continuous atomic Hardy quasinorm. -/
@[expose] noncomputable def contDistAtomicHardyENorm (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (Λ : ((Fin n → ℝ) → ℂ) → ℂ) : ℝ≥0∞ := (contDistAtomicHardyEPow n p q s Λ) ^ (1 / p)

/-- Definitional expansion of `contDistAtomicHardyENorm`. -/
theorem contDistAtomicHardyENorm_def (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (Λ : ((Fin n → ℝ) → ℂ) → ℂ) :
    contDistAtomicHardyENorm n p q s Λ = (contDistAtomicHardyEPow n p q s Λ) ^ (1 / p) := rfl

/-- Real-valued distributional continuous atomic Hardy quasinorm. -/
@[expose] noncomputable def contDistAtomicHardyNorm (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (Λ : ((Fin n → ℝ) → ℂ) → ℂ) : ℝ := (contDistAtomicHardyENorm n p q s Λ).toReal

/-- Definitional expansion of `contDistAtomicHardyNorm`. -/
theorem contDistAtomicHardyNorm_def (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (Λ : ((Fin n → ℝ) → ℂ) → ℂ) :
    contDistAtomicHardyNorm n p q s Λ = (contDistAtomicHardyENorm n p q s Λ).toReal := rfl

/-- Membership predicate for the distributional continuous atomic Hardy space. -/
@[expose] def MemContDistAtomicHardy (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (Λ : ((Fin n → ℝ) → ℂ) → ℂ) : Prop := contDistAtomicHardyEPow n p q s Λ < ⊤

/-- Equivalence unfolding `MemContDistAtomicHardy`. -/
theorem memContDistAtomicHardy_def (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (Λ : ((Fin n → ℝ) → ℂ) → ℂ) :
    MemContDistAtomicHardy n p q s Λ ↔ contDistAtomicHardyEPow n p q s Λ < ⊤ := Iff.rfl

/-- Characterization of `MemContDistAtomicHardy` by existence of a distributional atomic
decomposition. -/
theorem memContDistAtomicHardy_iff {Λ : ((Fin n → ℝ) → ℂ) → ℂ} :
    MemContDistAtomicHardy n p q s Λ ↔ ∃ lam Q a, IsContDistAtomicDecomp p q s Λ lam Q a := by
  constructor
  · intro h; by_contra hnone; push Not at hnone; exact h.ne (by simp [contDistAtomicHardyEPow,
    hnone])
  · rintro ⟨lam, Q, a, h⟩; exact (iInf₂_le_of_le lam Q (iInf₂_le a h)).trans_lt h.tsum_lt_top

/-- Lift an `L¹_loc` atomic decomposition of `f` to a distributional atomic decomposition of
`contPairing f`. -/
theorem IsContAtomicDecomp.toDist {f : (Fin n → ℝ) → ℂ} {lam : ℕ → ℂ} {Q : ℕ → Set (Fin n → ℝ)}
    {a : ℕ → (Fin n → ℝ) → ℂ} (h : IsContAtomicDecomp p q s f lam Q a) :
    IsContDistAtomicDecomp p q s (contPairing f) lam Q a := ⟨h.tsum_lt_top, h.atom, h.hasSum⟩

/-- Recover an `L¹_loc` atomic decomposition of `f` from a distributional decomposition of
`contPairing f` when `f` is locally integrable. -/
theorem IsContDistAtomicDecomp.ofLocallyIntegrable {f : (Fin n → ℝ) → ℂ}
    (hf : LocallyIntegrable f volume) {lam : ℕ → ℂ} {Q : ℕ → Set (Fin n → ℝ)}
    {a : ℕ → (Fin n → ℝ) → ℂ} (h : IsContDistAtomicDecomp p q s (contPairing f) lam Q a) :
    IsContAtomicDecomp p q s f lam Q a := ⟨hf, h.tsum_lt_top, h.atom, h.hasSum⟩

/-- Monotonicity comparing distributional and `L¹_loc` atomic Hardy `p`-energies of `f`. -/
theorem contDistAtomicHardyEPow_le_contAtomicHardyEPow (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin n → ℝ) → ℂ) :
    contDistAtomicHardyEPow n p q s (contPairing f) ≤ contAtomicHardyEPow n p q s f :=
  le_iInf fun lam ↦ le_iInf fun Q ↦ le_iInf fun a ↦ le_iInf fun hdec ↦
    iInf₂_le_of_le lam Q (iInf₂_le a hdec.toDist)

/-- Isometric identification of distributional and `L¹_loc` atomic Hardy `p`-energies for locally
integrable `f`. -/
theorem contDistAtomicHardyEPow_contPairing_eq (p : ℝ) (q : ℝ≥0∞) (s : ℕ) {f : (Fin n → ℝ) → ℂ}
    (hf : LocallyIntegrable f volume) :
    contDistAtomicHardyEPow n p q s (contPairing f) = contAtomicHardyEPow n p q s f :=
  le_antisymm (contDistAtomicHardyEPow_le_contAtomicHardyEPow n p q s f)
    (le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hdec ↦
      contAtomicHardyEPow_le_of_decomp (hdec.ofLocallyIntegrable hf))

/-- Embedding of `MemContAtomicHardy` into `MemContDistAtomicHardy` via `contPairing`. -/
theorem MemContAtomicHardy.memContDistAtomicHardy {f : (Fin n → ℝ) → ℂ}
    (hf : MemContAtomicHardy n p q s f) : MemContDistAtomicHardy n p q s (contPairing f) :=
  (contDistAtomicHardyEPow_le_contAtomicHardyEPow n p q s f).trans_lt hf

end ContAtomicHardy

/-! ### 2. Witnesses -/

section Witnesses

private lemma sum_alt_choose_pow_aux (m : ℕ) : ∀ d : ℕ, d < m →
    ∑ k ∈ range (m + 1), ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) * (k : ℂ) ^ d = 0 := by
  induction m with
  | zero => intro d hd; omega
  | succ m ih =>
    have hshift : ∀ f : ℕ → ℂ, ∑ k ∈ range (m + 2),
        ((-1 : ℂ) ^ k * (Nat.choose (m + 1) k : ℂ)) * f k =
        ∑ k ∈ range (m + 1), ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) * (f k - f (k + 1)) := by
      intro f; rw [sum_range_succ']; simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one,
        one_mul]
      have hsplit : ∑ k ∈ range (m + 1), ((-1 : ℂ) ^ (k + 1) *
          (Nat.choose (m + 1) (k + 1) : ℂ)) * f (k + 1) =
          (∑ k ∈ range (m + 1), (-1 : ℂ) ^ (k + 1) * (Nat.choose m k : ℂ) * f (k + 1)) +
          ∑ k ∈ range (m + 1), (-1 : ℂ) ^ (k + 1) * (Nat.choose m (k + 1) : ℂ) * f (k + 1) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun k _ ↦ by rw [Nat.choose_succ_succ', Nat.cast_add]; ring
      have hm_eq : (∑ k ∈ range (m + 1), (-1 : ℂ) ^ (k + 1) * (Nat.choose m (k + 1) : ℂ) *
          f (k + 1)) + f 0 = ∑ k ∈ range (m + 1), (-1 : ℂ) ^ k * (Nat.choose m k : ℂ) * f k := by
        have h1 := sum_range_succ' (fun k ↦ (-1 : ℂ) ^ k * (Nat.choose m k : ℂ) * f k) m
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at h1
        rw [h1, sum_range_succ, Nat.choose_succ_self]; simp
      rw [hsplit, add_assoc, hm_eq, add_comm, ← sum_add_distrib]
      exact sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
    intro d hd; rw [hshift (fun k ↦ (k : ℂ) ^ d)]; rcases Nat.eq_zero_or_pos d with rfl | _
    · simp
    · have hbin : ∀ k : ℕ, (k : ℂ) ^ d - ((k + 1 : ℕ) : ℂ) ^ d =
          - ∑ r ∈ range d, (Nat.choose d r : ℂ) * (k : ℂ) ^ r := fun k ↦ by
        have hadd := add_pow (k : ℂ) (1 : ℂ) d; rw [sum_range_succ, Nat.choose_self] at hadd
        simp only [Nat.cast_one, one_pow, mul_one, Nat.cast_add] at hadd ⊢; rw [hadd]; ring_nf
      simp_rw [hbin, mul_neg, sum_neg_distrib, mul_sum]; rw [neg_eq_zero, sum_comm]
      refine sum_eq_zero fun r hr ↦ ?_
      have hrs : r < m := (mem_range.mp hr).trans_le (Nat.lt_succ_iff.mp hd)
      rw [show ∑ k ∈ range (m + 1), ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) *
          ((Nat.choose d r : ℂ) * (k : ℂ) ^ r) = (Nat.choose d r : ℂ) * ∑ k ∈ range (m + 1),
          ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) * (k : ℂ) ^ r from by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, ih r hrs, mul_zero]

/-- Explicit 1D piecewise-constant function on `[0, 1)` orthogonal to deg-`≤ s` polynomials. -/
@[expose] noncomputable def contStep1D (s : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (s + 2), (Set.Ico ((k : ℝ) / (s + 2 : ℝ)) ((k + 1 : ℝ) / (s + 2 : ℝ))).indicator
    (fun _ ↦ (((2 : ℝ) ^ (s + 1))⁻¹ : ℂ) * (-1 : ℂ) ^ k * (Nat.choose (s + 1) k : ℂ)) t

/-- Definitional expansion of `contStep1D`. -/
theorem contStep1D_def (s : ℕ) (t : ℝ) :
    contStep1D s t = ∑ k ∈ range (s + 2),
      (Set.Ico ((k : ℝ) / (s + 2 : ℝ)) ((k + 1 : ℝ) / (s + 2 : ℝ))).indicator
        (fun _ ↦ (((2 : ℝ) ^ (s + 1))⁻¹ : ℂ) * (-1 : ℂ) ^ k * (Nat.choose (s + 1) k : ℂ)) t := rfl

/-- Explicit nonzero continuous `(p, q, s)`-atom on `[0, 1)^n` (`1 ≤ n`). -/
@[expose] noncomputable def contStepAtom (n s : ℕ) (hn : 1 ≤ n) : (Fin n → ℝ) → ℂ :=
  (contCube (0 : Fin n → ℝ) 1).indicator fun x ↦ contStep1D s (x ⟨0, hn⟩)

/-- Definitional expansion of `contStepAtom`. -/
theorem contStepAtom_def (n s : ℕ) (hn : 1 ≤ n) :
    contStepAtom n s hn =
      (contCube (0 : Fin n → ℝ) 1).indicator fun x ↦ contStep1D s (x ⟨0, hn⟩) := rfl

private lemma measurable_contStep1D (s : ℕ) : Measurable (contStep1D s) :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ico

private lemma norm_contStep1D_le_one (s : ℕ) (t : ℝ) : ‖contStep1D s t‖ ≤ 1 := by
  calc ‖contStep1D s t‖ ≤ ∑ k ∈ range (s + 2),
        ‖(Set.Ico ((k : ℝ) / (s + 2 : ℝ)) ((k + 1 : ℝ) / (s + 2 : ℝ))).indicator
          (fun _ ↦ (((2 : ℝ) ^ (s + 1))⁻¹ : ℂ) * (-1 : ℂ) ^ k *
            (Nat.choose (s + 1) k : ℂ)) t‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range (s + 2), ((2 : ℝ) ^ (s + 1))⁻¹ * (Nat.choose (s + 1) k : ℝ) :=
        sum_le_sum fun k _ ↦ (norm_indicator_le_norm_self _ _).trans_eq (by simp)
    _ = 1 := by rw [← mul_sum, show ∑ k ∈ range (s + 2), (Nat.choose (s + 1) k : ℝ) =
        (2 : ℝ) ^ (s + 1) from by exact_mod_cast Nat.sum_range_choose (s + 1),
        inv_mul_cancel₀ (by positivity)]

private lemma integral_pow_mul_contStep1D (s d : ℕ) (hd : d ≤ s) :
    ∫ t in Set.Ico (0 : ℝ) 1, (t : ℂ) ^ d * contStep1D s t = 0 := by
  let I : ℕ → Set ℝ := fun k ↦ Set.Ico ((k : ℝ) / (s + 2 : ℝ)) ((k + 1 : ℝ) / (s + 2 : ℝ))
  let c : ℕ → ℂ := fun k ↦ (((2 : ℝ) ^ (s + 1))⁻¹ : ℂ) * (-1 : ℂ) ^ k * (Nat.choose (s + 1) k : ℂ)
  have hsub : ∀ k ∈ range (s + 2), I k ⊆ Set.Ico (0 : ℝ) 1 := fun k hk t ⟨ht1, ht2⟩ ↦
    ⟨le_trans (div_nonneg (Nat.cast_nonneg k) (by positivity)) ht1, lt_of_lt_of_le ht2
      ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hk)))⟩
  have hfun : (fun t : ℝ ↦ (t : ℂ) ^ d * contStep1D s t) =
      fun t ↦ ∑ k ∈ range (s + 2), (I k).indicator (fun u ↦ c k * (u : ℂ) ^ d) t := by
    ext t; simp only [contStep1D, mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
    by_cases ht : t ∈ I k <;> simp [I, c, ht, mul_comm]
  rw [hfun, integral_finsetSum _ fun k _ ↦ ((ContinuousOn.integrableOn_Icc (by
    fun_prop : ContinuousOn (fun t : ℝ ↦ c k * (t : ℂ) ^ d) (Set.Icc 0 1))).mono_set
    Set.Ico_subset_Icc_self).indicator measurableSet_Ico]
  have hterm : ∀ k ∈ range (s + 2), ∫ t in Set.Ico (0 : ℝ) 1,
      (I k).indicator (fun u ↦ c k * (u : ℂ) ^ d) t =
      ((((2 : ℝ) ^ (s + 1))⁻¹ : ℂ) / ((d + 1 : ℂ) * (s + 2 : ℂ) ^ (d + 1))) *
        ((-1 : ℂ) ^ k * (Nat.choose (s + 1) k : ℂ) *
          ∑ r ∈ range (d + 1), (Nat.choose (d + 1) r : ℂ) * (k : ℂ) ^ r) := fun k hk ↦ by
    rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr (hsub k hk),
      integral_const_mul, setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith) (by positivity)),
      show ∫ t in ((k : ℝ) / (s + 2 : ℝ))..((k + 1 : ℝ) / (s + 2 : ℝ)), (t : ℂ) ^ d =
        (((((k + 1 : ℝ) / (s + 2 : ℝ)) ^ (d + 1) - ((k : ℝ) / (s + 2 : ℝ)) ^ (d + 1)) /
          (d + 1 : ℝ) : ℝ) : ℂ) from by
        simpa [Complex.ofRealCLM_apply, integral_pow] using
          Complex.ofRealCLM.intervalIntegral_comp_comm ((continuous_pow d).intervalIntegrable
            ((k : ℝ) / (s + 2 : ℝ)) ((k + 1 : ℝ) / (s + 2 : ℝ)) (μ := volume))]
    have hadd := add_pow (k : ℂ) (1 : ℂ) (d + 1); rw [sum_range_succ, Nat.choose_self] at hadd
    simp only [Nat.cast_one, one_pow, mul_one] at hadd
    have hdsub : (k + 1 : ℂ) ^ (d + 1) - (k : ℂ) ^ (d + 1) =
        ∑ r ∈ range (d + 1), (Nat.choose (d + 1) r : ℂ) * (k : ℂ) ^ r := by rw [hadd]; ring_nf
    have hs2 : ((s : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < s + 2).ne'
    have hd1 : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < d + 1).ne'
    dsimp only [c]; push_cast; rw [div_pow, div_pow, ← sub_div, hdsub]; field_simp
  rw [sum_congr rfl hterm, ← mul_sum]
  have hzero : ∑ k ∈ range (s + 2), (-1 : ℂ) ^ k * (Nat.choose (s + 1) k : ℂ) *
      ∑ r ∈ range (d + 1), (Nat.choose (d + 1) r : ℂ) * (k : ℂ) ^ r = 0 := by
    simp_rw [mul_sum]; rw [sum_comm]; refine sum_eq_zero fun r hr ↦ ?_
    have hrs : r < s + 1 := Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp (mem_range.mp hr)).trans hd)
    rw [show ∑ k ∈ range (s + 2), (-1 : ℂ) ^ k * (Nat.choose (s + 1) k : ℂ) *
        ((Nat.choose (d + 1) r : ℂ) * (k : ℂ) ^ r) = (Nat.choose (d + 1) r : ℂ) *
        ∑ k ∈ range (s + 2), ((-1 : ℂ) ^ k * (Nat.choose (s + 1) k : ℂ)) * (k : ℂ) ^ r from by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, sum_alt_choose_pow_aux (s + 1) r hrs,
      mul_zero]
  rw [hzero, mul_zero]

/-- `contStepAtom n s hn` is a continuous `(p, q, s)`-atom on `[0, 1)^n` for any `p : ℝ` and
`1 ≤ q`. -/
theorem isContCubePQAtom_contStepAtom (n s : ℕ) (hn : 1 ≤ n) {p : ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q) :
    IsContCubePQAtom p q s (contCube (0 : Fin n → ℝ) 1) (contStepAtom n s hn) := by
  have hmeas_fun : Measurable (contStepAtom n s hn) :=
    ((measurable_contStep1D s).comp (continuous_apply (⟨0, hn⟩ : Fin n)).measurable).indicator
      (measurableSet_contCube 0 1)
  refine IsContCubePQAtom.mono (zero_lt_one.trans_le hq) le_top le_rfl
    ⟨isContCube_contCube 0 one_pos, hmeas_fun.aestronglyMeasurable,
      fun _ hx ↦ Set.indicator_of_notMem hx _, ?_, ?_⟩
  · rw [volume_real_contCube 0 zero_le_one, one_pow, ENNReal.toReal_top, inv_zero, zero_sub,
      Real.one_rpow, ENNReal.ofReal_one]
    exact (eLpNorm_le_of_ae_bound hmeas_fun.aestronglyMeasurable (ae_of_all volume fun x ↦ by
      by_cases hx : x ∈ contCube (0 : Fin n → ℝ) 1
      · simp only [contStepAtom, Set.indicator_of_mem hx]; exact norm_contStep1D_le_one s _
      · simp [contStepAtom, Set.indicator_of_notMem hx])).trans (by simp)
  · intro β hβ; let i0 : Fin n := ⟨0, hn⟩
    let F : Fin n → ℝ → ℂ := fun l t ↦
      if l = i0 then (t : ℂ) ^ β l * contStep1D s t else (t : ℂ) ^ β l
    have hprod_eq : ∀ x : Fin n → ℝ, (contCube (0 : Fin n → ℝ) 1).indicator
        (fun y ↦ contMultiPow y β * contStepAtom n s hn y) x =
        ∏ l : Fin n, (Set.Ico (0 : ℝ) 1).indicator (F l) (x l) := fun x ↦ by
      by_cases hx : x ∈ contCube (0 : Fin n → ℝ) 1
      · have hx' : ∀ l : Fin n, x l ∈ Set.Ico (0 : ℝ) 1 := by simpa [mem_contCube] using hx
        simp only [Set.indicator_of_mem hx, contStepAtom, contMultiPow_def]
        rw [prod_congr rfl fun l _ ↦ Set.indicator_of_mem (hx' l) _,
          ← mul_prod_erase univ (fun l ↦ (x l : ℂ) ^ β l) (mem_univ i0),
          ← mul_prod_erase univ (fun l ↦ F l (x l)) (mem_univ i0)]
        have hrest : ∏ l ∈ univ.erase i0, F l (x l) = ∏ l ∈ univ.erase i0, (x l : ℂ) ^ β l :=
          prod_congr rfl fun l hl ↦ by simp [F, ne_of_mem_erase hl]
        rw [hrest]; simp only [F, ↓reduceIte, i0]; ring
      · rw [Set.indicator_of_notMem hx]; rw [mem_contCube] at hx; push Not at hx
        obtain ⟨l₀, hl₀⟩ := hx; symm
        exact prod_eq_zero (mem_univ l₀) (Set.indicator_of_notMem (by simpa using hl₀) _)
    rw [← integral_indicator (measurableSet_contCube 0 1)]; simp_rw [hprod_eq]
    rw [integral_fintype_prod_volume_eq_prod]; refine prod_eq_zero (mem_univ i0) ?_
    rw [integral_indicator measurableSet_Ico]
    simpa [F] using integral_pow_mul_contStep1D s (β i0)
      ((single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (mem_univ i0)).trans hβ)

private lemma contStepAtom_on_first_subcube (n s : ℕ) (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ contCube (0 : Fin n → ℝ) (1 / (s + 2 : ℝ))) :
    contStepAtom n s hn x = (((2 : ℝ) ^ (s + 1))⁻¹ : ℂ) := by
  have hsub : contCube (0 : Fin n → ℝ) (1 / (s + 2 : ℝ)) ⊆ contCube 0 1 := fun y hy ↦
    mem_contCube.mpr fun l ↦ ⟨(mem_contCube.mp hy l).1, (mem_contCube.mp hy l).2.trans_le (by
      simp only [Pi.zero_apply, zero_add]; rw [div_le_one (by positivity)]; norm_cast; omega)⟩
  rw [contStepAtom, Set.indicator_of_mem (hsub hx), contStep1D]
  have hx0 := (mem_contCube.mp hx) ⟨0, hn⟩; simp only [Pi.zero_apply, zero_add] at hx0
  rw [sum_eq_single 0]
  · simp only [Nat.cast_zero, Nat.cast_one, pow_zero, mul_one, Nat.choose_zero_right]
    rw [Set.indicator_of_mem (by simpa [one_div] using hx0)]
  · intro k _ hne; refine Set.indicator_of_notMem (fun hm ↦ ?_) _
    have hle : (1 : ℝ) / (s + 2 : ℝ) ≤ (k : ℝ) / (s + 2 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.pos_of_ne_zero hne) (by positivity)
    linarith [hx0.2, hm.1]
  · intro h0; exact False.elim (h0 (mem_range.mpr (by omega)))

/-- `contStepAtom n s hn` (`1 ≤ n`) is not almost everywhere zero on `ℝ^n`. -/
theorem not_ae_zero_contStepAtom (n s : ℕ) (hn : 1 ≤ n) : ¬ (contStepAtom n s hn =ᵐ[volume] 0) :=
  fun hae ↦ (isContCube_contCube (0 : Fin n → ℝ)
    (show (0 : ℝ) < 1 / (s + 2 : ℝ) by positivity)).volume_pos.ne' (measure_mono_null (fun x hx ↦ by
      change contStepAtom n s hn x ≠ 0; rw [contStepAtom_on_first_subcube n s hn hx]
      norm_cast; exact inv_ne_zero (by positivity)) hae)

private noncomputable def prodBump (n : ℕ) (c rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut)
    (x : Fin n → ℝ) : ℂ :=
  let b : ContDiffBump c := ⟨rIn, rOut, hrIn, hr⟩; ∏ l : Fin n, (b (x l) : ℂ)

private lemma isContTestFun_prodBump (n s : ℕ) (c rIn rOut : ℝ) (hrIn : 0 < rIn)
    (hr : rIn < rOut) : IsContTestFun n s (prodBump n c rIn rOut hrIn hr) := by
  let b : ContDiffBump c := ⟨rIn, rOut, hrIn, hr⟩
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (fun _ : Fin n ↦ c) rOut) fun x hx ↦ ?_⟩
  · have _ : ∀ l : Fin n, ContDiff ℝ (s + 1) fun x : Fin n → ℝ ↦ (b (x l) : ℂ) := fun l ↦
      Complex.ofRealCLM.contDiff.comp (((b.contDiff (n := (s + 1 : ℕ))).of_le (by norm_cast)).comp
        (contDiff_apply ℝ (fun _ ↦ ℝ) l))
    unfold prodBump; fun_prop
  · rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (hrIn.trans hr).le]
    intro l; by_contra hlt; push Not at hlt; refine hx (prod_eq_zero (mem_univ l) ?_)
    change (b (x l) : ℂ) = 0; simp [b.zero_of_le_dist (by simpa [Real.dist_eq] using hlt.le)]

/-- Strictly positive `p`-energy of `contStepAtom n s hn` when `0 < p ≤ 1 ≤ q` and
`discreteHardyOrder n p ≤ s`. -/
theorem contAtomicHardyEPow_contStepAtom_pos (n s : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hs : discreteHardyOrder n p ≤ s) :
    0 < contAtomicHardyEPow n p q s (contStepAtom n s hn) := by
  by_contra hle; push Not at hle
  exact not_ae_zero_contStepAtom n s hn
    ((contAtomicHardyEPow_eq_zero_iff hp₀ hp₁ hq hs).mp (le_antisymm hle bot_le))

/-- Non-triviality of `H^{p, q, s}_{at}(ℝ^n)` for `1 ≤ n`, `0 < p`, `1 ≤ q`, and `s : ℕ`. -/
theorem exists_nonzero_memContAtomicHardy (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (s : ℕ) :
    ∃ f : (Fin n → ℝ) → ℂ, ¬ (f =ᵐ[volume] 0) ∧ MemContAtomicHardy n p q s f :=
  ⟨contStepAtom n s hn, not_ae_zero_contStepAtom n s hn,
    (isContCubePQAtom_contStepAtom n s hn hq).memContAtomicHardy hp₀ hq⟩

/-- Separation witness: the indicator of `[0, 1)^n` does not belong to `H^{p, q, s}_{at}(ℝ^n)`
for `0 < p ≤ 1 ≤ q` and `discreteHardyOrder n p ≤ s`. -/
theorem not_memContAtomicHardy_indicator_unitCube {s : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hs : discreteHardyOrder n p ≤ s) :
    ¬ MemContAtomicHardy n p q s ((contCube (0 : Fin n → ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) := by
  intro hf; obtain ⟨lam, Q, a, hdec⟩ := memContAtomicHardy_iff.mp hf
  let b₀ : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let φ₀ := prodBump n 0 2 3 (by norm_num) (by norm_num)
  have hφ₀_test := isContTestFun_prodBump n s 0 2 3 (by norm_num) (by norm_num)
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hφ₀_test.2.exists_bound_iteratedFDeriv_of_contDiff hφ₀_test.1
  let φ : ℝ → (Fin n → ℝ) → ℂ := fun R x ↦ φ₀ (R⁻¹ • x)
  have hφ_test : ∀ R : ℝ, 1 ≤ R → IsContTestFun n s (φ R) := fun R hR ↦
    ⟨hφ₀_test.1.comp (contDiff_id.const_smul R⁻¹),
      hφ₀_test.2.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero (by linarith)))⟩
  have hφ_one_on : ∀ (a₀ : Fin n → ℝ) (r : ℝ), 0 < r → ∀ R : ℝ, max (‖a₀‖ + r) 1 ≤ R →
      ∀ x ∈ contCube a₀ r, φ R x = 1 := fun a₀ r hr R hR x hx ↦ by
    have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
    simp only [φ, φ₀, prodBump]; refine prod_eq_one fun l _ ↦ ?_
    have hx' : ‖x - a₀‖ ≤ r := (pi_norm_le_iff_of_nonneg hr.le).mpr fun m ↦ by
      have hm := mem_contCube.mp hx m
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm.1)]; linarith
    have hnx : ‖x‖ ≤ ‖a₀‖ + r :=
      (show ‖x‖ = ‖a₀ + (x - a₀)‖ by simp) ▸ (norm_add_le _ _).trans (add_le_add_right hx' _)
    have hmem : R⁻¹ * x l ∈ Metric.closedBall (0 : ℝ) b₀.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_le_iff₀ (by linarith)]
      have hxl : |x l| ≤ R := (norm_le_pi_norm x l).trans (hnx.trans ((le_max_left _ _).trans hR))
      have hrin : b₀.rIn = 2 := rfl; linarith
    change ((b₀ (R⁻¹ * x l) : ℝ) : ℂ) = 1; simp [b₀.one_of_mem_closedBall hmem]
  have hpair_f : ∀ R : ℝ, 1 ≤ R →
      ∫ x, ((contCube (0 : Fin n → ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) x) * φ R x = 1 :=
    fun R hR ↦ by
      have heq : (fun x ↦ ((contCube (0 : Fin n → ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) x) * φ R x) =
          (contCube (0 : Fin n → ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) := by
        ext x; by_cases hx : x ∈ contCube (0 : Fin n → ℝ) 1
        · simp [hx, hφ_one_on 0 1 one_pos R (by simpa using hR) x hx]
        · simp [hx]
      rw [heq, integral_indicator (measurableSet_contCube 0 1), setIntegral_const,
        Complex.real_smul, volume_real_contCube 0 zero_le_one, one_pow, Complex.ofReal_one, mul_one]
  have hφ_deriv : ∀ R : ℝ, 1 ≤ R → ∀ x, ‖iteratedFDeriv ℝ (s + 1) (φ R) x‖ ≤ M₀ := fun R hR x ↦ by
    let S : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := R⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ)
    rw [show φ R = φ₀ ∘ S from by ext y; simp [φ, S],
      ContinuousLinearMap.iteratedFDeriv_comp_right S hφ₀_test.1 x le_rfl]
    have hSn : ‖S‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [one_mul, smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hR)
    have hpow1 : (∏ _i : Fin (s + 1), ‖S‖) ≤ 1 := by
      simpa [prod_const] using pow_le_one₀ (norm_nonneg _) hSn
    exact ((iteratedFDeriv ℝ (s + 1) φ₀ (S x)).norm_compContinuousLinearMap_le _).trans
      ((mul_le_mul_of_nonneg_left hpow1 (norm_nonneg _)).trans
        ((mul_one _).trans_le (hM₀ (s + 1) le_rfl (S x))))
  have hbound : ∀ R : ℝ, 1 ≤ R → ∀ k : ℕ, ‖lam k * ∫ x, a k x * φ R x‖ ≤ M₀ * ‖lam k‖ :=
    fun R hR k ↦ by
      rw [norm_mul, mul_comm M₀]
      exact mul_le_mul_of_nonneg_left ((hdec.atom k).norm_integral_mul_le_of_global_bound hp₀ hp₁ hq
        hs (hφ_test R hR).1 hM₀_nn (fun y ↦ by simpa using hM₀ 0 (Nat.zero_le _) (R⁻¹ • y))
        (hφ_deriv R hR)) (norm_nonneg _)
  have hlim_zero : ∀ k : ℕ, Tendsto (fun R : ℝ ↦ lam k * ∫ x, a k x * φ R x) atTop (𝓝 0) :=
    fun k ↦ by
      rcases (hdec.atom k).isContCube with ⟨a₀, r, hr, hQ⟩
      have hev : ∀ᶠ R : ℝ in atTop, lam k * ∫ x, a k x * φ R x = 0 :=
        eventually_atTop.mpr ⟨max (‖a₀‖ + r) 1, fun R hR ↦ by
          have hint_eq : ∫ x, a k x * φ R x = ∫ x, a k x :=
            integral_congr_ae (.of_forall fun x ↦ by
              by_cases hx : x ∈ contCube a₀ r
              · dsimp only; rw [hφ_one_on a₀ r hr R hR x hx, mul_one]
              · dsimp only; rw [(hdec.atom k).eq_zero_of_notMem x (hQ ▸ hx), zero_mul])
          rw [hint_eq, (hdec.atom k).integral_eq_zero, mul_zero]⟩
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hts_tend : Tendsto (fun R : ℝ ↦ ∑' k : ℕ, lam k * ∫ x, a k x * φ R x) atTop (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      ((hdec.summable_lam hp₀ hp₁).mul_left M₀) hlim_zero
      (eventually_atTop.mpr ⟨1, fun R hR k ↦ hbound R hR k⟩)
  have hconst_tend : Tendsto (fun R : ℝ ↦ ∑' k : ℕ, lam k * ∫ x, a k x * φ R x) atTop (𝓝 (1 : ℂ)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun R hR ↦ by
      dsimp only; rw [(hdec.hasSum (φ R) (hφ_test R hR)).tsum_eq, hpair_f R hR]⟩)
  exact one_ne_zero (tendsto_nhds_unique hconst_tend hts_tend)

end Witnesses

end PaperLib.BozaCarroDiscreteHardy
