module

public import PaperLib.InformationTheory.Coding.ComplementarySeq.Basic
public import PaperLib.InformationTheory.Coding.Cazac.Ambiguity
public import PaperLib.InformationTheory.Coding.Cazac.Bjorck
public import PaperLib.InformationTheory.Coding.AmbiguitySequence.Basic

import PaperLib.InformationTheory.Coding.Cazac.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Aperiodic-to-Periodic Golay Folding, DFT Flatness, and OFDM Crest Factor

This module bridges the aperiodic Golay complementary sequence theory on `Fin N → ℂ`
(`PaperLib.InformationTheory.Coding.ComplementarySeq.Basic`), the periodic correlation and CAZAC
theory on `ZMod N → ℂ` (`PaperLib.InformationTheory.Coding.Cazac.Basic`,
`PaperLib.InformationTheory.Coding.Cazac.Bjorck`), and the discrete ambiguity framework
(`PaperLib.InformationTheory.Coding.Cazac.Ambiguity`,
`PaperLib.InformationTheory.Coding.AmbiguitySequence.Basic`):

1. **Aperiodic-to-periodic modulo-$N$ folding**: relates
   `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr` and
   `PaperLib.InformationTheory.ComplementarySeq.aperiodicAutoCorr` wrapped over lags $\tau$ and
   $\tau - N$ ($0 \le \tau < N$) to `PaperLib.ZMod.periodicCrossCorr`,
   `PaperLib.ZMod.periodicAutoCorr`, and the zero-Doppler slice of
   `PaperLib.InformationTheory.periodicAmbiguity`.
2. **Induced periodic complementary pairs and sets + DFT flatness**: defines
   `InformationTheory.CazacGolaySiloInterop.IsPeriodicComplementaryPair` and
   `InformationTheory.CazacGolaySiloInterop.IsPeriodicComplementarySet`, proves closure under
   symmetry, conjugation, and unit-modulus scaling, shows that every Golay complementary pair or
   set folds to a periodic complementary pair or set, and establishes the Wiener--Khinchin DFT
   flatness characterization.
3. **Continuous trigonometric spectrum and OFDM PAPR / crest factor**: defines
   `InformationTheory.CazacGolaySiloInterop.trigSpectrum` and
   `InformationTheory.CazacGolaySiloInterop.peakToMeanPowerRatio`, aligns the DFT grid with
   `ZMod.dft`, expands the power spectrum in aperiodic autocorrelations, proves the
   constant-spectrum characterization of Golay pairs via roots-of-unity sampling over
   $\mathrm{Fin}(2N + 1)$, and derives the $\mathrm{PAPR} \le 2$ (amplitude crest factor
   $\le \sqrt{2}$) and GCS $\le M$ bounds.
4. **Joint concrete witnesses and negative counterexamples**: certifies the length-$2$ Golay pair
   and length-$3$ Björck CAZAC sequence jointly under standard Lean axioms, and refutes periodic
   complementarity and the $\mathrm{PAPR} \le 2$ bound on constant-one sequences.

## Main declarations

* `InformationTheory.CazacGolaySiloInterop.aperiodicCrossCorr_wrapSum_eq_periodicCrossCorr`,
  `InformationTheory.CazacGolaySiloInterop.aperiodicAutoCorr_wrapSum_eq_periodicAutoCorr`,
  `InformationTheory.CazacGolaySiloInterop.aperiodicAutoCorr_wrapSum_eq_periodicZeroDoppler`:
  modulo-$N$ folding identities from aperiodic correlation to periodic correlation and ambiguity.
* `InformationTheory.CazacGolaySiloInterop.IsPeriodicComplementaryPair`,
  `InformationTheory.CazacGolaySiloInterop.IsPeriodicComplementarySet`,
  `InformationTheory.CazacGolaySiloInterop.isPeriodicComplementaryPair_of_isGolayComplementaryPair`,
  `InformationTheory.CazacGolaySiloInterop.isPeriodicComplementaryPair_iff_dft_norm_sq_sum_const`:
  periodic complementary sequences, induced Golay folding, and DFT spectral flatness.
* `InformationTheory.CazacGolaySiloInterop.trigSpectrum`,
  `InformationTheory.CazacGolaySiloInterop.peakToMeanPowerRatio`,
  `InformationTheory.CazacGolaySiloInterop.isGolayComplementaryPair_iff_powerSpectrum_const`,
  `InformationTheory.CazacGolaySiloInterop.golayPair_crestFactor_peakToMean_le_two`,
  `InformationTheory.CazacGolaySiloInterop.golayPair_amplitudeCrestFactor_le_sqrt_two`:
  continuous trigonometric spectrum, constant-spectrum criterion, and OFDM crest-factor bounds.
* `InformationTheory.CazacGolaySiloInterop.lengthTwoGolay_bjorckThree_witness`,
  `InformationTheory.CazacGolaySiloInterop.not_isPeriodicComplementaryPair_constOne_two`,
  `InformationTheory.CazacGolaySiloInterop.peakToMeanPowerRatio_constOne_four`:
  concrete joint witness and negative sharpness counterexamples.
-/

public section

open scoped BigOperators

namespace InformationTheory.CazacGolaySiloInterop

open PaperLib PaperLib.InformationTheory

/-! ### Private Arithmetic, Fourier, and Exponential Helpers -/

section PrivateHelpers

private def finZModEquiv (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun i := (i.1 : ZMod N)
  invFun k := ⟨k.val, k.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv k := ZMod.natCast_zmod_val k

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  change z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma dft_single_zero_one {N : ℕ} [NeZero N] (k : ZMod N) :
    ZMod.dft (Pi.single (0 : ZMod N) (1 : ℂ)) k = 1 := by
  rw [ZMod.dft_apply, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, smul_zero]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

private lemma norm_exp_neg_I_mul (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  have h : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (-x)

private lemma exp_neg_I_mul_mul_star (a b : ℝ) :
    Complex.exp (-Complex.I * (a : ℂ)) * star (Complex.exp (-Complex.I * (b : ℂ))) =
      Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) := by
  change Complex.exp (-Complex.I * (a : ℂ)) *
      starRingEnd ℂ (Complex.exp (-Complex.I * (b : ℂ))) = _
  rw [← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma sum_exp_roots_of_unity {M : ℕ} [NeZero M] (m : ℤ) :
    (∑ k : Fin M,
      Complex.exp (Complex.I * ((m : ℝ) * (2 * Real.pi * (k.1 : ℝ) / (M : ℝ)) : ℝ))) =
        if (m : ZMod M) = 0 then (M : ℂ) else 0 := by
  have hterm : ∀ k : Fin M,
      Complex.exp (Complex.I * ((m : ℝ) * (2 * Real.pi * (k.1 : ℝ) / (M : ℝ)) : ℝ)) =
        ZMod.stdAddChar (N := M) ((m : ZMod M) * (k.1 : ZMod M)) := by
    intro k
    have hcast : ((m : ZMod M) * (k.1 : ZMod M)) = (((m * (k.1 : ℤ) : ℤ)) : ZMod M) := by
      push_cast
      rfl
    rw [hcast, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  have hsum : (∑ k : Fin M, ZMod.stdAddChar (N := M) ((m : ZMod M) * (k.1 : ZMod M))) =
      ∑ x : ZMod M, ZMod.stdAddChar (N := M) ((m : ZMod M) * x) :=
    Equiv.sum_comp (finZModEquiv M) (fun x : ZMod M ↦ ZMod.stdAddChar (N := M) ((m : ZMod M) * x))
  rw [hsum]
  split_ifs with hm
  · simp [hm]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M hm)

end PrivateHelpers

/-! ### 1. Aperiodic-to-Periodic Modulo-`N` Folding Bridge -/

section FoldingBridge

/-- Modulo-`N` folding of aperiodic cross-correlation at lags `τ` and `τ - N` (`0 ≤ τ < N`) into
`PaperLib.ZMod.periodicCrossCorr`. -/
theorem aperiodicCrossCorr_wrapSum_eq_periodicCrossCorr {N : ℕ} [NeZero N] (a b : Fin N → ℂ)
    {τ : ℤ} (h0 : 0 ≤ τ) (hN : τ < N) :
    ComplementarySeq.aperiodicCrossCorr a b τ +
        ComplementarySeq.aperiodicCrossCorr a b (τ - (N : ℤ)) =
      ZMod.periodicCrossCorr (fun k : ZMod N ↦ a ⟨k.val, k.val_lt⟩)
        (fun k : ZMod N ↦ b ⟨k.val, k.val_lt⟩) (τ : ZMod N) := by
  rw [ComplementarySeq.aperiodicCrossCorr_eq_double_sum,
    ComplementarySeq.aperiodicCrossCorr_eq_double_sum, ← Finset.sum_add_distrib,
    ZMod.periodicCrossCorr_apply]
  have hequiv :
      (∑ k : ZMod N, a ⟨k.val, k.val_lt⟩ * star (b ⟨(k + (τ : ZMod N)).val,
        (k + (τ : ZMod N)).val_lt⟩)) =
      ∑ i : Fin N, a i * star (b ⟨((i.1 : ZMod N) + (τ : ZMod N)).val,
        ((i.1 : ZMod N) + (τ : ZMod N)).val_lt⟩) := by
    refine (Equiv.sum_comp (finZModEquiv N) (fun k : ZMod N ↦
      a ⟨k.val, k.val_lt⟩ * star (b ⟨(k + (τ : ZMod N)).val,
        (k + (τ : ZMod N)).val_lt⟩))).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (⟨(finZModEquiv N i).val, (finZModEquiv N i).val_lt⟩ : Fin N) = i :=
      Fin.ext (ZMod.val_natCast_of_lt i.isLt)
    dsimp only [finZModEquiv, Equiv.coe_fn_mk] at hi ⊢
    rw [hi]
  rw [hequiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set t : ℕ := τ.toNat
  have ht_eq : (t : ℤ) = τ := Int.toNat_of_nonneg h0
  have _ht_lt : t < N := by omega
  have hτ_zmod : (τ : ZMod N) = (t : ZMod N) := by
    rw [← ht_eq, Int.cast_natCast]
  have hval_add : ((i.1 : ZMod N) + (τ : ZMod N)).val = (i.1 + t) % N := by
    rw [hτ_zmod, ← Nat.cast_add, ZMod.val_natCast]
  by_cases hi : i.1 + t < N
  · have hwrap : (⟨((i.1 : ZMod N) + (τ : ZMod N)).val,
        ((i.1 : ZMod N) + (τ : ZMod N)).val_lt⟩ : Fin N) = ⟨i.1 + t, hi⟩ :=
      Fin.ext (by dsimp; rw [hval_add, Nat.mod_eq_of_lt hi])
    have hj1 : ∀ j : Fin N, ((j : ℤ) - (i : ℤ) = τ) ↔ j = ⟨i.1 + t, hi⟩ := fun j ↦ by
      rw [Fin.ext_iff]
      dsimp
      omega
    have hj2 : ∀ j : Fin N, (j : ℤ) - (i : ℤ) ≠ τ - (N : ℤ) := fun j ↦ by omega
    simp only [hj1, hj2, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero,
      add_zero, hwrap]
  · have hi_ge : N ≤ i.1 + t := Nat.le_of_not_lt hi
    have hi_sub_lt : i.1 + t - N < N := by omega
    have hmod : (i.1 + t) % N = i.1 + t - N := by
      rw [Nat.mod_eq_sub_mod hi_ge, Nat.mod_eq_of_lt hi_sub_lt]
    have hwrap : (⟨((i.1 : ZMod N) + (τ : ZMod N)).val,
        ((i.1 : ZMod N) + (τ : ZMod N)).val_lt⟩ : Fin N) = ⟨i.1 + t - N, hi_sub_lt⟩ :=
      Fin.ext (by dsimp; rw [hval_add, hmod])
    have hj1 : ∀ j : Fin N, (j : ℤ) - (i : ℤ) ≠ τ := fun j ↦ by omega
    have hj2 : ∀ j : Fin N, ((j : ℤ) - (i : ℤ) = τ - (N : ℤ)) ↔ j = ⟨i.1 + t - N, hi_sub_lt⟩ :=
      fun j ↦ by
        rw [Fin.ext_iff]
        dsimp
        omega
    simp only [hj1, hj2, ↓reduceIte, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      zero_add, hwrap]

/-- Modulo-`N` folding of aperiodic autocorrelation at lags `τ` and `τ - N` (`0 ≤ τ < N`) into
`PaperLib.ZMod.periodicAutoCorr`. -/
theorem aperiodicAutoCorr_wrapSum_eq_periodicAutoCorr {N : ℕ} [NeZero N] (a : Fin N → ℂ)
    {τ : ℤ} (h0 : 0 ≤ τ) (hN : τ < N) :
    ComplementarySeq.aperiodicAutoCorr a τ +
        ComplementarySeq.aperiodicAutoCorr a (τ - (N : ℤ)) =
      ZMod.periodicAutoCorr (fun k : ZMod N ↦ a ⟨k.val, k.val_lt⟩) (τ : ZMod N) := by
  rw [ComplementarySeq.aperiodicAutoCorr_apply, ComplementarySeq.aperiodicAutoCorr_apply,
    ZMod.periodicAutoCorr_apply]
  exact aperiodicCrossCorr_wrapSum_eq_periodicCrossCorr a a h0 hN

/-- Modulo-`N` folding of aperiodic autocorrelation at lags `τ` and `τ - N` (`0 ≤ τ < N`) into the
zero-Doppler periodic ambiguity slice at negated cyclic delay `-(τ : ZMod N)`. -/
theorem aperiodicAutoCorr_wrapSum_eq_periodicZeroDoppler {N : ℕ} [NeZero N] (a : Fin N → ℂ)
    {τ : ℤ} (h0 : 0 ≤ τ) (hN : τ < N) :
    ComplementarySeq.aperiodicAutoCorr a τ +
        ComplementarySeq.aperiodicAutoCorr a (τ - (N : ℤ)) =
      (N : ℂ) * periodicAmbiguity (fun k : ZMod N ↦ a ⟨k.val, k.val_lt⟩) (-(τ : ZMod N)) 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [aperiodicAutoCorr_wrapSum_eq_periodicAutoCorr a h0 hN, periodicAmbiguity_zero_right, neg_neg,
    ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]

/-- Conjugate form of `aperiodicAutoCorr_wrapSum_eq_periodicZeroDoppler`: the wrapped aperiodic
autocorrelation equals `N` times the conjugate of `periodicAmbiguity ... (τ : ZMod N) 0`. -/
theorem aperiodicAutoCorr_wrapSum_eq_star_periodicZeroDoppler {N : ℕ} [NeZero N] (a : Fin N → ℂ)
    {τ : ℤ} (h0 : 0 ≤ τ) (hN : τ < N) :
    ComplementarySeq.aperiodicAutoCorr a τ +
        ComplementarySeq.aperiodicAutoCorr a (τ - (N : ℤ)) =
      (N : ℂ) * star (periodicAmbiguity (fun k : ZMod N ↦ a ⟨k.val, k.val_lt⟩) (τ : ZMod N) 0) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hinv : star ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    change starRingEnd ℂ ((N : ℂ)⁻¹) = (N : ℂ)⁻¹
    rw [map_inv₀, Complex.conj_natCast]
  rw [aperiodicAutoCorr_wrapSum_eq_periodicAutoCorr a h0 hN, periodicAmbiguity_zero_right_eq_star,
    star_mul', star_star, hinv, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]

/-- `ZMod N`-indexed form of `aperiodicAutoCorr_wrapSum_eq_periodicZeroDoppler` evaluated at the
canonical representative `d.val` of `d : ZMod N`. -/
theorem aperiodicAutoCorr_wrapSum_eq_periodicZeroDoppler_zmod {N : ℕ} [NeZero N] (a : Fin N → ℂ)
    (d : ZMod N) :
    ComplementarySeq.aperiodicAutoCorr a (d.val : ℤ) +
        ComplementarySeq.aperiodicAutoCorr a ((d.val : ℤ) - (N : ℤ)) =
      (N : ℂ) * periodicAmbiguity (fun k : ZMod N ↦ a ⟨k.val, k.val_lt⟩) (-d) 0 := by
  have h := aperiodicAutoCorr_wrapSum_eq_periodicZeroDoppler a (Int.natCast_nonneg d.val)
    (Int.ofNat_lt.mpr d.val_lt)
  have hd : ((d.val : ℤ) : ZMod N) = d := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  simpa only [hd] using h

end FoldingBridge

/-! ### 2. Induced Periodic Complementary Pairs, Sets, and DFT Flatness -/

section PeriodicComplementaryAndDFT

/-- A pair `(x, y)` of complex sequences on `ZMod N` is a periodic complementary pair if the sum
of their periodic autocorrelations vanishes at every non-zero cyclic lag `d ≠ 0`. -/
def IsPeriodicComplementaryPair {N : ℕ} [NeZero N] (x y : ZMod N → ℂ) : Prop :=
  ∀ d : ZMod N, d ≠ 0 → ZMod.periodicAutoCorr x d + ZMod.periodicAutoCorr y d = 0

/-- Definitional unfolding equation for `IsPeriodicComplementaryPair`. -/
theorem isPeriodicComplementaryPair_def {N : ℕ} [NeZero N] (x y : ZMod N → ℂ) :
    IsPeriodicComplementaryPair x y =
      ∀ d : ZMod N, d ≠ 0 → ZMod.periodicAutoCorr x d + ZMod.periodicAutoCorr y d = 0 := by rfl

/-- Logical equivalence characterizing `IsPeriodicComplementaryPair`. -/
@[simp, grind =]
theorem isPeriodicComplementaryPair_iff {N : ℕ} [NeZero N] {x y : ZMod N → ℂ} :
    IsPeriodicComplementaryPair x y ↔
      ∀ d : ZMod N, d ≠ 0 → ZMod.periodicAutoCorr x d + ZMod.periodicAutoCorr y d = 0 := by rfl

/-- A pair `(x, y)` on `ZMod N` is periodically complementary if and only if the zero-Doppler
periodic ambiguity functions sum to zero at every non-zero cyclic delay `k ≠ 0`. -/
theorem isPeriodicComplementaryPair_iff_periodicAmbiguity {N : ℕ} [NeZero N] {x y : ZMod N → ℂ} :
    IsPeriodicComplementaryPair x y ↔
      ∀ k : ZMod N, k ≠ 0 → periodicAmbiguity x k 0 + periodicAmbiguity y k 0 = 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [isPeriodicComplementaryPair_iff]
  constructor
  · intro h k hk
    rw [periodicAmbiguity_zero_right, periodicAmbiguity_zero_right, ← mul_add,
      h (-k) (neg_ne_zero.mpr hk), mul_zero]
  · intro h d hd
    have hneg := h (-d) (neg_ne_zero.mpr hd)
    rw [periodicAmbiguity_zero_right, periodicAmbiguity_zero_right, neg_neg, ← mul_add] at hneg
    exact (mul_eq_zero.mp hneg).resolve_left (inv_ne_zero hN0)

/-- Symmetry of `IsPeriodicComplementaryPair`. -/
theorem isPeriodicComplementaryPair_symm {N : ℕ} [NeZero N] {x y : ZMod N → ℂ}
    (h : IsPeriodicComplementaryPair x y) : IsPeriodicComplementaryPair y x := fun d hd ↦ by
  rw [add_comm]
  exact h d hd

/-- Pointwise complex conjugation preserves `IsPeriodicComplementaryPair`. -/
theorem isPeriodicComplementaryPair_star {N : ℕ} [NeZero N] {x y : ZMod N → ℂ}
    (h : IsPeriodicComplementaryPair x y) :
    IsPeriodicComplementaryPair (fun k ↦ star (x k)) (fun k ↦ star (y k)) := fun d hd ↦ by
  rw [ZMod.periodicAutoCorr_star, ZMod.periodicAutoCorr_star, ← star_add, h d hd, star_zero]

/-- Multiplying each sequence in a periodic complementary pair by a unit-modulus scalar preserves
`IsPeriodicComplementaryPair`. -/
theorem isPeriodicComplementaryPair_const_mul {N : ℕ} [NeZero N] {c₁ c₂ : ℂ}
    (hc₁ : ‖c₁‖ = 1) (hc₂ : ‖c₂‖ = 1) {x y : ZMod N → ℂ}
    (h : IsPeriodicComplementaryPair x y) :
    IsPeriodicComplementaryPair (fun k ↦ c₁ * x k) (fun k ↦ c₂ * y k) := fun d hd ↦ by
  rw [ZMod.periodicAutoCorr_const_mul hc₁, ZMod.periodicAutoCorr_const_mul hc₂]
  exact h d hd

/-- An `M`-tuple `A : Fin M → ZMod N → ℂ` is a periodic complementary set if the sum of the
periodic autocorrelations vanishes at every non-zero cyclic lag `d ≠ 0`. -/
def IsPeriodicComplementarySet {M N : ℕ} [NeZero N] (A : Fin M → ZMod N → ℂ) : Prop :=
  ∀ d : ZMod N, d ≠ 0 → ∑ i : Fin M, ZMod.periodicAutoCorr (A i) d = 0

/-- Definitional unfolding equation for `IsPeriodicComplementarySet`. -/
theorem isPeriodicComplementarySet_def {M N : ℕ} [NeZero N] (A : Fin M → ZMod N → ℂ) :
    IsPeriodicComplementarySet A =
      ∀ d : ZMod N, d ≠ 0 → ∑ i : Fin M, ZMod.periodicAutoCorr (A i) d = 0 := by rfl

/-- Logical equivalence characterizing `IsPeriodicComplementarySet`. -/
@[simp, grind =]
theorem isPeriodicComplementarySet_iff {M N : ℕ} [NeZero N] {A : Fin M → ZMod N → ℂ} :
    IsPeriodicComplementarySet A ↔
      ∀ d : ZMod N, d ≠ 0 → ∑ i : Fin M, ZMod.periodicAutoCorr (A i) d = 0 := by rfl

/-- Every Golay complementary pair `(a, b)` on `Fin N → ℂ` induces a periodic complementary pair on
`ZMod N → ℂ`. -/
theorem isPeriodicComplementaryPair_of_isGolayComplementaryPair {N : ℕ} [NeZero N]
    {a b : Fin N → ℂ} (hpair : ComplementarySeq.IsGolayComplementaryPair a b) :
    IsPeriodicComplementaryPair (fun k : ZMod N ↦ a ⟨k.val, k.val_lt⟩)
      (fun k : ZMod N ↦ b ⟨k.val, k.val_lt⟩) := by
  rw [ComplementarySeq.isGolayComplementaryPair_iff] at hpair
  intro d hd
  have h0 : 0 ≤ (d.val : ℤ) := Int.natCast_nonneg d.val
  have hN : (d.val : ℤ) < N := Int.ofNat_lt.mpr d.val_lt
  have hd_cast : ((d.val : ℤ) : ZMod N) = d := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have ha_fold := aperiodicAutoCorr_wrapSum_eq_periodicAutoCorr a h0 hN
  have hb_fold := aperiodicAutoCorr_wrapSum_eq_periodicAutoCorr b h0 hN
  rw [hd_cast] at ha_fold hb_fold
  rw [← ha_fold, ← hb_fold]
  have hτ_ne : (d.val : ℤ) ≠ 0 := fun hz ↦ hd (by rw [← hd_cast, hz, Int.cast_zero])
  have hτN_ne : (d.val : ℤ) - (N : ℤ) ≠ 0 := by omega
  calc (ComplementarySeq.aperiodicAutoCorr a (d.val : ℤ) +
          ComplementarySeq.aperiodicAutoCorr a ((d.val : ℤ) - (N : ℤ))) +
        (ComplementarySeq.aperiodicAutoCorr b (d.val : ℤ) +
          ComplementarySeq.aperiodicAutoCorr b ((d.val : ℤ) - (N : ℤ)))
      = (ComplementarySeq.aperiodicAutoCorr a (d.val : ℤ) +
            ComplementarySeq.aperiodicAutoCorr b (d.val : ℤ)) +
          (ComplementarySeq.aperiodicAutoCorr a ((d.val : ℤ) - (N : ℤ)) +
            ComplementarySeq.aperiodicAutoCorr b ((d.val : ℤ) - (N : ℤ))) := by ring
    _ = 0 + 0 := by rw [hpair _ hτ_ne, hpair _ hτN_ne]
    _ = 0 := add_zero 0

/-- Every Golay complementary set `A : Fin M → Fin N → ℂ` induces a periodic complementary set on
`ZMod N → ℂ`. -/
theorem isPeriodicComplementarySet_of_isGolayComplementarySet {M N : ℕ} [NeZero N]
    {A : Fin M → Fin N → ℂ} (hset : ComplementarySeq.IsGolayComplementarySet A) :
    IsPeriodicComplementarySet (fun i k ↦ A i ⟨k.val, k.val_lt⟩) := by
  rw [ComplementarySeq.isGolayComplementarySet_iff] at hset
  intro d hd
  have h0 : 0 ≤ (d.val : ℤ) := Int.natCast_nonneg d.val
  have hN : (d.val : ℤ) < N := Int.ofNat_lt.mpr d.val_lt
  have hd_cast : ((d.val : ℤ) : ZMod N) = d := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hfold : ∀ i : Fin M,
      ZMod.periodicAutoCorr (fun k : ZMod N ↦ A i ⟨k.val, k.val_lt⟩) d =
        ComplementarySeq.aperiodicAutoCorr (A i) (d.val : ℤ) +
          ComplementarySeq.aperiodicAutoCorr (A i) ((d.val : ℤ) - (N : ℤ)) := fun i ↦ by
    have h := (aperiodicAutoCorr_wrapSum_eq_periodicAutoCorr (A i) h0 hN).symm
    rwa [hd_cast] at h
  have hτ_ne : (d.val : ℤ) ≠ 0 := fun hz ↦ hd (by rw [← hd_cast, hz, Int.cast_zero])
  have hτN_ne : (d.val : ℤ) - (N : ℤ) ≠ 0 := by omega
  simp_rw [hfold]
  rw [Finset.sum_add_distrib, hset _ hτ_ne, hset _ hτN_ne, add_zero]

/-- For a Golay complementary pair `(a, b)`, the zero-Doppler periodic ambiguity functions of the
induced `ZMod N` sequences sum to zero at every non-zero cyclic delay `k ≠ 0`. -/
theorem periodicAmbiguity_add_eq_zero_of_isGolayComplementaryPair {N : ℕ} [NeZero N]
    {a b : Fin N → ℂ} (hpair : ComplementarySeq.IsGolayComplementaryPair a b)
    {k : ZMod N} (hk : k ≠ 0) :
    periodicAmbiguity (fun j : ZMod N ↦ a ⟨j.val, j.val_lt⟩) k 0 +
      periodicAmbiguity (fun j : ZMod N ↦ b ⟨j.val, j.val_lt⟩) k 0 = 0 :=
  isPeriodicComplementaryPair_iff_periodicAmbiguity.mp
    (isPeriodicComplementaryPair_of_isGolayComplementaryPair hpair) k hk

/-- Energy-explicit DFT flatness equivalence: `(x, y)` on `ZMod N` is periodically complementary if
and only if `‖ZMod.dft x k‖ ^ 2 + ‖ZMod.dft y k‖ ^ 2 = ∑ j, ‖x j‖ ^ 2 + ∑ j, ‖y j‖ ^ 2` for all
frequencies `k : ZMod N`. -/
theorem isPeriodicComplementaryPair_iff_dft_norm_sq_sum_eq {N : ℕ} [NeZero N]
    {x y : ZMod N → ℂ} :
    IsPeriodicComplementaryPair x y ↔
      ∀ k : ZMod N, ‖ZMod.dft x k‖ ^ 2 + ‖ZMod.dft y k‖ ^ 2 =
        ∑ j : ZMod N, ‖x j‖ ^ 2 + ∑ j : ZMod N, ‖y j‖ ^ 2 := by
  constructor
  · intro hpair k
    have hdft_sum :
        ZMod.dft (fun d : ZMod N ↦ ZMod.periodicAutoCorr x d + ZMod.periodicAutoCorr y d) (-k) =
          ZMod.periodicAutoCorr x 0 + ZMod.periodicAutoCorr y 0 := by
      rw [ZMod.dft_apply, Finset.sum_eq_single 0]
      · simp
      · intro d _ hd
        rw [hpair d hd, smul_zero]
      · intro h0
        exact absurd (Finset.mem_univ 0) h0
    have hadd :
        ZMod.dft (fun d : ZMod N ↦ ZMod.periodicAutoCorr x d + ZMod.periodicAutoCorr y d) (-k) =
          ZMod.dft (ZMod.periodicAutoCorr x) (-k) + ZMod.dft (ZMod.periodicAutoCorr y) (-k) :=
      congrFun (ZMod.dft.map_add (ZMod.periodicAutoCorr x) (ZMod.periodicAutoCorr y)) (-k)
    rw [hadd, ZMod.dft_periodicAutoCorr, ZMod.dft_periodicAutoCorr, neg_neg,
      ZMod.periodicAutoCorr_zero, ZMod.periodicAutoCorr_zero] at hdft_sum
    exact_mod_cast hdft_sum
  · intro hspec d hd
    let c : ℂ := ∑ j : ZMod N, ((‖x j‖ : ℝ) : ℂ) ^ 2 + ∑ j : ZMod N, ((‖y j‖ : ℝ) : ℂ) ^ 2
    have hImpulse :
        ZMod.dft (ZMod.periodicAutoCorr x + ZMod.periodicAutoCorr y) =
          ZMod.dft (c • Pi.single (0 : ZMod N) (1 : ℂ)) := by
      ext k
      rw [ZMod.dft.map_add, Pi.add_apply, ZMod.dft_periodicAutoCorr, ZMod.dft_periodicAutoCorr,
        ZMod.dft.map_smul, Pi.smul_apply, dft_single_zero_one, smul_eq_mul, mul_one]
      dsimp only [c]
      exact_mod_cast hspec (-k)
    have heq := congrFun (ZMod.dft.injective hImpulse) d
    simpa [Pi.single_eq_of_ne hd] using heq

/-- Constant-spectrum DFT characterization: `(x, y)` on `ZMod N` is periodically complementary if
and only if `‖ZMod.dft x k‖ ^ 2 + ‖ZMod.dft y k‖ ^ 2` is constant in `k : ZMod N`. -/
theorem isPeriodicComplementaryPair_iff_dft_norm_sq_sum_const {N : ℕ} [NeZero N]
    {x y : ZMod N → ℂ} :
    IsPeriodicComplementaryPair x y ↔
      ∃ C : ℝ, ∀ k : ZMod N, ‖ZMod.dft x k‖ ^ 2 + ‖ZMod.dft y k‖ ^ 2 = C := by
  constructor
  · intro hpair
    refine ⟨∑ j : ZMod N, ‖x j‖ ^ 2 + ∑ j : ZMod N, ‖y j‖ ^ 2, ?_⟩
    exact isPeriodicComplementaryPair_iff_dft_norm_sq_sum_eq.mp hpair
  · rintro ⟨C, hspec⟩ d hd
    have hImpulse :
        ZMod.dft (ZMod.periodicAutoCorr x + ZMod.periodicAutoCorr y) =
          ZMod.dft ((C : ℂ) • Pi.single (0 : ZMod N) (1 : ℂ)) := by
      ext k
      rw [ZMod.dft.map_add, Pi.add_apply, ZMod.dft_periodicAutoCorr, ZMod.dft_periodicAutoCorr,
        ZMod.dft.map_smul, Pi.smul_apply, dft_single_zero_one, smul_eq_mul, mul_one]
      exact_mod_cast hspec (-k)
    have heq := congrFun (ZMod.dft.injective hImpulse) d
    simpa [Pi.single_eq_of_ne hd] using heq

/-- For a unimodular Golay complementary pair `(a, b)` of length `N`, the sum of squared DFT
magnitudes of the induced `ZMod N` sequences equals `2 * N` at every frequency `k : ZMod N`. -/
theorem dft_norm_sq_add_eq_two_mul_of_isGolayComplementaryPair {N : ℕ} [NeZero N]
    {a b : Fin N → ℂ} (hpair : ComplementarySeq.IsGolayComplementaryPair a b)
    (ha : ∀ j : Fin N, ‖a j‖ = 1) (hb : ∀ j : Fin N, ‖b j‖ = 1) (k : ZMod N) :
    ‖ZMod.dft (fun j : ZMod N ↦ a ⟨j.val, j.val_lt⟩) k‖ ^ 2 +
        ‖ZMod.dft (fun j : ZMod N ↦ b ⟨j.val, j.val_lt⟩) k‖ ^ 2 = 2 * (N : ℝ) := by
  have hpcp := isPeriodicComplementaryPair_of_isGolayComplementaryPair hpair
  have hflat := isPeriodicComplementaryPair_iff_dft_norm_sq_sum_eq.mp hpcp k
  have ha_sum : (∑ j : ZMod N, ‖a ⟨j.val, j.val_lt⟩‖ ^ 2) = (N : ℝ) := by
    have h1 : ∀ j : ZMod N, ‖a ⟨j.val, j.val_lt⟩‖ ^ 2 = (1 : ℝ) := fun j ↦ by
      rw [ha ⟨j.val, j.val_lt⟩, one_pow]
    simp [h1]
  have hb_sum : (∑ j : ZMod N, ‖b ⟨j.val, j.val_lt⟩‖ ^ 2) = (N : ℝ) := by
    have h1 : ∀ j : ZMod N, ‖b ⟨j.val, j.val_lt⟩‖ ^ 2 = (1 : ℝ) := fun j ↦ by
      rw [hb ⟨j.val, j.val_lt⟩, one_pow]
    simp [h1]
  rw [hflat, ha_sum, hb_sum]
  ring

end PeriodicComplementaryAndDFT

/-! ### 3. Continuous Trigonometric Spectrum and OFDM PAPR / Crest Factor -/

section TrigSpectrumAndPAPR

/-- Continuous trigonometric Fourier spectrum
`∑ j : Fin N, a j * Complex.exp (-Complex.I * ((j : ℝ) * ω : ℝ))` of `a : Fin N → ℂ` at angular
frequency `ω : ℝ`. -/
noncomputable def trigSpectrum {N : ℕ} (a : Fin N → ℂ) (ω : ℝ) : ℂ :=
  ∑ j : Fin N, a j * Complex.exp (-Complex.I * ((j : ℝ) * ω : ℝ))

/-- Function-level definitional formula for `trigSpectrum`. -/
theorem trigSpectrum_def {N : ℕ} (a : Fin N → ℂ) :
    trigSpectrum a = fun ω : ℝ ↦
      ∑ j : Fin N, a j * Complex.exp (-Complex.I * ((j : ℝ) * ω : ℝ)) := by rfl

/-- Pointwise evaluation formula for `trigSpectrum`. -/
@[simp, grind =]
theorem trigSpectrum_apply {N : ℕ} (a : Fin N → ℂ) (ω : ℝ) :
    trigSpectrum a ω = ∑ j : Fin N, a j * Complex.exp (-Complex.I * ((j : ℝ) * ω : ℝ)) := by rfl

/-- `2 * Real.pi`-periodicity of `trigSpectrum`. -/
theorem trigSpectrum_add_two_pi {N : ℕ} (a : Fin N → ℂ) (ω : ℝ) :
    trigSpectrum a (ω + 2 * Real.pi) = trigSpectrum a ω := by
  rw [trigSpectrum_apply, trigSpectrum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have harg : -Complex.I * (((j : ℝ) * (ω + 2 * Real.pi) : ℝ) : ℂ) =
      -Complex.I * (((j : ℝ) * ω : ℝ) : ℂ) + ((-(j : ℤ) : ℤ) * (2 * Real.pi * Complex.I)) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact alignment between `trigSpectrum` at the DFT grid point `2 * Real.pi * k.val / N` and
`ZMod.dft` of the induced `ZMod N` sequence. -/
theorem trigSpectrum_at_dftGrid {N : ℕ} [NeZero N] (a : Fin N → ℂ) (k : ZMod N) :
    trigSpectrum a (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) =
      ZMod.dft (fun j : ZMod N ↦ a ⟨j.val, j.val_lt⟩) k := by
  rw [trigSpectrum_apply, ZMod.dft_apply]
  refine Fintype.sum_equiv (finZModEquiv N) _ _ fun j ↦ ?_
  have hj : (⟨(finZModEquiv N j).val, (finZModEquiv N j).val_lt⟩ : Fin N) = j :=
    Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  dsimp only [finZModEquiv, Equiv.coe_fn_mk] at hj ⊢
  rw [hj, smul_eq_mul, mul_comm]
  congr 1
  have hcast : -((j.1 : ZMod N) * k) = (((-(j.1 : ℤ) * (k.val : ℤ) : ℤ)) : ZMod N) := by
    have hk : k = (k.val : ZMod N) := (ZMod.natCast_zmod_val k).symm
    conv_lhs => rw [hk]
    push_cast
    ring
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Expansion of the squared magnitude `‖trigSpectrum a ω‖ ^ 2` as a trigonometric polynomial in
`ComplementarySeq.aperiodicAutoCorr a τ`. -/
theorem norm_trigSpectrum_sq_eq_sum_aperiodicAutoCorr {N : ℕ} (a : Fin N → ℂ) (ω : ℝ) :
    ((‖trigSpectrum a ω‖ : ℝ) : ℂ) ^ 2 =
      ∑ τ ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
        ComplementarySeq.aperiodicAutoCorr a τ * Complex.exp (Complex.I * ((τ : ℝ) * ω : ℝ)) := by
  rw [← mul_star_eq_ofReal_norm_sq, trigSpectrum_apply, star_sum, Finset.sum_mul_sum]
  have hprod :
      (∑ i : Fin N, ∑ j : Fin N,
        (a i * Complex.exp (-Complex.I * ((i : ℝ) * ω : ℝ))) *
          star (a j * Complex.exp (-Complex.I * ((j : ℝ) * ω : ℝ)))) =
      ∑ ij : Fin N × Fin N,
        (a ij.1 * Complex.exp (-Complex.I * ((ij.1 : ℝ) * ω : ℝ))) *
          star (a ij.2 * Complex.exp (-Complex.I * ((ij.2 : ℝ) * ω : ℝ))) :=
    (Fintype.sum_prod_type (fun ij : Fin N × Fin N ↦
      (a ij.1 * Complex.exp (-Complex.I * ((ij.1 : ℝ) * ω : ℝ))) *
        star (a ij.2 * Complex.exp (-Complex.I * ((ij.2 : ℝ) * ω : ℝ))))).symm
  rw [hprod]
  have hmaps : ∀ ij ∈ (Finset.univ : Finset (Fin N × Fin N)),
      (ij.2 : ℤ) - (ij.1 : ℤ) ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1) := by
    intro ij _
    simp only [Finset.mem_Icc]
    have h1 : ij.1.val < N := ij.1.isLt
    have h2 : ij.2.val < N := ij.2.isLt
    omega
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin N × Fin N)))
    (t := Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1))
    (g := fun ij : Fin N × Fin N ↦ (ij.2 : ℤ) - (ij.1 : ℤ))
    (f := fun ij : Fin N × Fin N ↦
      (a ij.1 * Complex.exp (-Complex.I * ((ij.1 : ℝ) * ω : ℝ))) *
        star (a ij.2 * Complex.exp (-Complex.I * ((ij.2 : ℝ) * ω : ℝ))))
    hmaps]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [ComplementarySeq.aperiodicAutoCorr_apply, ComplementarySeq.aperiodicCrossCorr_eq_double_sum]
  have hcorr :
      (∑ i : Fin N, ∑ j : Fin N, if (j : ℤ) - (i : ℤ) = τ then a i * star (a j) else 0) =
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N ↦ (ij.2 : ℤ) - (ij.1 : ℤ) = τ),
        a ij.1 * star (a ij.2) := by
    rw [Finset.sum_filter]
    exact (Fintype.sum_prod_type (fun ij : Fin N × Fin N ↦
      if (ij.2 : ℤ) - (ij.1 : ℤ) = τ then a ij.1 * star (a ij.2) else 0)).symm
  rw [hcorr, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
  rw [star_mul', ← hij]
  calc (a ij.1 * Complex.exp (-Complex.I * ((ij.1 : ℝ) * ω : ℝ))) *
        (star (a ij.2) * star (Complex.exp (-Complex.I * ((ij.2 : ℝ) * ω : ℝ))))
      = (a ij.1 * star (a ij.2)) *
          (Complex.exp (-Complex.I * ((ij.1 : ℝ) * ω : ℝ)) *
            star (Complex.exp (-Complex.I * ((ij.2 : ℝ) * ω : ℝ)))) := by ring
    _ = (a ij.1 * star (a ij.2)) *
          Complex.exp (Complex.I * ((((ij.2 : ℤ) - (ij.1 : ℤ) : ℤ) : ℝ) * ω : ℝ)) := by
        rw [exp_neg_I_mul_mul_star]
        congr 2
        push_cast
        ring

/-- Triangle-inequality bound `‖trigSpectrum a ω‖ ≤ ∑ j : Fin N, ‖a j‖`. -/
theorem norm_trigSpectrum_le_sum_norm {N : ℕ} (a : Fin N → ℂ) (ω : ℝ) :
    ‖trigSpectrum a ω‖ ≤ ∑ j : Fin N, ‖a j‖ := by
  rw [trigSpectrum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_exp_neg_I_mul, mul_one]

/-- Power-spectrum conservation for a Golay complementary set: the sum of
`‖trigSpectrum (A i) ω‖ ^ 2` over all sequences `i : Fin M` equals the total sequence energy at
every frequency `ω : ℝ`. -/
theorem golaySet_powerSpectrum_sum_eq {M N : ℕ} {A : Fin M → Fin N → ℂ}
    (hset : ComplementarySeq.IsGolayComplementarySet A) (ω : ℝ) :
    ∑ i : Fin M, ‖trigSpectrum (A i) ω‖ ^ 2 = ∑ i : Fin M, ∑ j : Fin N, ‖A i j‖ ^ 2 := by
  rw [ComplementarySeq.isGolayComplementarySet_iff] at hset
  have hcomplex :
      (∑ i : Fin M, ((‖trigSpectrum (A i) ω‖ : ℝ) : ℂ) ^ 2) =
        ∑ i : Fin M, ∑ j : Fin N, ((‖A i j‖ : ℝ) : ℂ) ^ 2 := by
    simp_rw [norm_trigSpectrum_sq_eq_sum_aperiodicAutoCorr]
    rw [Finset.sum_comm]
    have hterm : ∀ τ ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
        (∑ i : Fin M, ComplementarySeq.aperiodicAutoCorr (A i) τ *
          Complex.exp (Complex.I * ((τ : ℝ) * ω : ℝ))) =
        if τ = 0 then ∑ i : Fin M, ∑ j : Fin N, ((‖A i j‖ : ℝ) : ℂ) ^ 2 else 0 := by
      intro τ _
      rw [← Finset.sum_mul]
      by_cases hτ : τ = 0
      · subst hτ
        simp only [↓reduceIte, Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero,
          Complex.exp_zero, mul_one]
        exact Finset.sum_congr rfl fun i _ ↦
          ComplementarySeq.aperiodicAutoCorr_zero_eq_sum_norm_sq (A i)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hτ), hset τ hτ, zero_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with h0
    · rfl
    · have hN0 : N = 0 := by
        simp only [Finset.mem_Icc] at h0
        omega
      subst hN0
      simp
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact hre

/-- Power-spectrum energy identity for a Golay complementary pair `(a, b)`:
`‖trigSpectrum a ω‖ ^ 2 + ‖trigSpectrum b ω‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 + ∑ j, ‖b j‖ ^ 2`. -/
theorem golayPair_powerSpectrum_energy_eq {N : ℕ} {a b : Fin N → ℂ}
    (hpair : ComplementarySeq.IsGolayComplementaryPair a b) (ω : ℝ) :
    ‖trigSpectrum a ω‖ ^ 2 + ‖trigSpectrum b ω‖ ^ 2 =
      ∑ j : Fin N, ‖a j‖ ^ 2 + ∑ j : Fin N, ‖b j‖ ^ 2 := by
  rw [ComplementarySeq.isGolayComplementaryPair_def] at hpair
  have h := golaySet_powerSpectrum_sum_eq hpair ω
  have h0 : Fin.cases (motive := fun _ ↦ Fin N → ℂ) a (fun _ ↦ b) 0 = a :=
    @Fin.cases_zero 1 (fun _ ↦ Fin N → ℂ) a (fun _ ↦ b)
  have h1 : Fin.cases (motive := fun _ ↦ Fin N → ℂ) a (fun _ ↦ b) 1 = b :=
    @Fin.cases_succ 1 (fun _ ↦ Fin N → ℂ) a (fun _ ↦ b) 0
  simpa [Fin.sum_univ_two, h0, h1] using h

/-- Spectral flatness equivalence: `(a, b)` is a Golay complementary pair if and only if the sum of
squared trigonometric spectra `‖trigSpectrum a ω‖ ^ 2 + ‖trigSpectrum b ω‖ ^ 2` is constant in
`ω : ℝ`. -/
theorem isGolayComplementaryPair_iff_powerSpectrum_const {N : ℕ} {a b : Fin N → ℂ} :
    ComplementarySeq.IsGolayComplementaryPair a b ↔
      ∃ C : ℝ, ∀ ω : ℝ, ‖trigSpectrum a ω‖ ^ 2 + ‖trigSpectrum b ω‖ ^ 2 = C := by
  constructor
  · intro hpair
    exact ⟨∑ j : Fin N, ‖a j‖ ^ 2 + ∑ j : Fin N, ‖b j‖ ^ 2,
      golayPair_powerSpectrum_energy_eq hpair⟩
  · rintro ⟨C, hC⟩
    rw [ComplementarySeq.isGolayComplementaryPair_iff]
    intro τ hτ
    by_cases hle : (N : ℤ) ≤ |τ|
    · rw [ComplementarySeq.aperiodicAutoCorr_of_le_abs a hle,
        ComplementarySeq.aperiodicAutoCorr_of_le_abs b hle, add_zero]
    · have hτ_abs : -(N : ℤ) < τ ∧ τ < (N : ℤ) := abs_lt.mp (not_le.mp hle)
      have hτ_mem : τ ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1) := by
        rw [Finset.mem_Icc]
        omega
      let M : ℕ := 2 * N + 1
      let ω : Fin M → ℝ := fun k ↦ 2 * Real.pi * (k.1 : ℝ) / (M : ℝ)
      have hgrid : ∀ k : Fin M,
          ∑ σ ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
            (ComplementarySeq.aperiodicAutoCorr a σ +
              ComplementarySeq.aperiodicAutoCorr b σ) *
              Complex.exp (Complex.I * ((σ : ℝ) * ω k : ℝ)) = (C : ℂ) := by
        intro k
        have hsum :
            (∑ σ ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
              (ComplementarySeq.aperiodicAutoCorr a σ +
                ComplementarySeq.aperiodicAutoCorr b σ) *
                Complex.exp (Complex.I * ((σ : ℝ) * ω k : ℝ))) =
            ((‖trigSpectrum a (ω k)‖ : ℝ) : ℂ) ^ 2 +
              ((‖trigSpectrum b (ω k)‖ : ℝ) : ℂ) ^ 2 := by
          simp_rw [add_mul, Finset.sum_add_distrib, ← norm_trigSpectrum_sq_eq_sum_aperiodicAutoCorr]
        rw [hsum]
        exact_mod_cast hC (ω k)
      have hlhs :
          (∑ k : Fin M, (C : ℂ) * Complex.exp (Complex.I * ((-τ : ℝ) * ω k : ℝ))) = 0 := by
        rw [← Finset.mul_sum]
        have hnegτ : ((-τ : ℤ) : ZMod M) ≠ 0 := by
          intro hz
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
          have hdvd : M ∣ (-τ).natAbs := Int.natCast_dvd.mp hz
          have hpos : 0 < (-τ).natAbs := Int.natAbs_pos.mpr (neg_ne_zero.mpr hτ)
          have hlt : (-τ).natAbs < M := by omega
          exact (Nat.le_of_dvd hpos hdvd).not_gt hlt
        have hzero := sum_exp_roots_of_unity (M := M) (-τ)
        rw [ite_eq_right hnegτ] at hzero
        dsimp only [ω]
        push_cast at hzero ⊢
        rw [hzero, mul_zero]
      have hsub : ∀ k : Fin M,
          (∑ σ ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
            (ComplementarySeq.aperiodicAutoCorr a σ +
              ComplementarySeq.aperiodicAutoCorr b σ) *
              Complex.exp (Complex.I * ((σ : ℝ) * ω k : ℝ))) *
            Complex.exp (Complex.I * ((-τ : ℝ) * ω k : ℝ)) =
          ∑ σ ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
            (ComplementarySeq.aperiodicAutoCorr a σ +
              ComplementarySeq.aperiodicAutoCorr b σ) *
              Complex.exp (Complex.I * (((σ - τ : ℤ) : ℝ) * ω k : ℝ)) := by
        intro k
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      have horth :
          (∑ k : Fin M, (C : ℂ) * Complex.exp (Complex.I * ((-τ : ℝ) * ω k : ℝ))) =
            (ComplementarySeq.aperiodicAutoCorr a τ +
              ComplementarySeq.aperiodicAutoCorr b τ) * (M : ℂ) := by
        have hstep1 :
            (∑ k : Fin M, (C : ℂ) * Complex.exp (Complex.I * ((-τ : ℝ) * ω k : ℝ))) =
              ∑ k : Fin M, ∑ σ ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
                (ComplementarySeq.aperiodicAutoCorr a σ +
                  ComplementarySeq.aperiodicAutoCorr b σ) *
                  Complex.exp (Complex.I * (((σ - τ : ℤ) : ℝ) * ω k : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← hgrid k, hsub k]
        rw [hstep1, Finset.sum_comm]
        have hterm : ∀ σ ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
            (∑ k : Fin M,
              (ComplementarySeq.aperiodicAutoCorr a σ +
                ComplementarySeq.aperiodicAutoCorr b σ) *
                Complex.exp (Complex.I * (((σ - τ : ℤ) : ℝ) * ω k : ℝ))) =
            if σ = τ then
              (ComplementarySeq.aperiodicAutoCorr a σ +
                ComplementarySeq.aperiodicAutoCorr b σ) * (M : ℂ)
            else 0 := by
          intro σ hσ
          rw [Finset.mem_Icc] at hσ
          rw [← Finset.mul_sum]
          dsimp only [ω]
          rw [sum_exp_roots_of_unity (M := M) (σ - τ)]
          have hiff : ((σ - τ : ℤ) : ZMod M) = 0 ↔ σ = τ := by
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
            constructor
            · intro hdvd
              have hdvd' : M ∣ (σ - τ).natAbs := Int.natCast_dvd.mp hdvd
              have hlt : (σ - τ).natAbs < M := by omega
              have hz : (σ - τ).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
              exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)
            · rintro rfl
              simp
          simp only [hiff]
          split_ifs with hσeq
          · rfl
          · rw [mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hτ_mem]
      have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      rw [hlhs] at horth
      exact (mul_eq_zero.mp horth.symm).resolve_right hM_ne

/-- Constant power-spectrum value `2 * N` for a unimodular Golay complementary pair `(a, b)`. -/
theorem golayPair_powerSpectrum_constTwoN {N : ℕ} {a b : Fin N → ℂ}
    (hpair : ComplementarySeq.IsGolayComplementaryPair a b)
    (ha : ∀ j : Fin N, ‖a j‖ = 1) (hb : ∀ j : Fin N, ‖b j‖ = 1) (ω : ℝ) :
    ‖trigSpectrum a ω‖ ^ 2 + ‖trigSpectrum b ω‖ ^ 2 = 2 * (N : ℝ) := by
  rw [golayPair_powerSpectrum_energy_eq hpair ω]
  simp only [ha, hb, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  ring

/-- Peak-to-mean power ratio (PAPR)
`sSup (Set.range fun ω : ℝ ↦ ‖trigSpectrum a ω‖ ^ 2 / (N : ℝ))` of `a : Fin N → ℂ`. -/
noncomputable def peakToMeanPowerRatio {N : ℕ} (a : Fin N → ℂ) : ℝ :=
  sSup (Set.range fun ω : ℝ ↦ ‖trigSpectrum a ω‖ ^ 2 / (N : ℝ))

/-- Definitional formula for `peakToMeanPowerRatio`. -/
theorem peakToMeanPowerRatio_def {N : ℕ} (a : Fin N → ℂ) :
    peakToMeanPowerRatio a = sSup (Set.range fun ω : ℝ ↦ ‖trigSpectrum a ω‖ ^ 2 / (N : ℝ)) := by
  rfl

/-- Non-negativity of `peakToMeanPowerRatio`. -/
theorem peakToMeanPowerRatio_nonneg {N : ℕ} (a : Fin N → ℂ) : 0 ≤ peakToMeanPowerRatio a := by
  rw [peakToMeanPowerRatio_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨ω, rfl⟩
  exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg N)

/-- Boundedness above of `{‖trigSpectrum a ω‖ ^ 2 / N | ω ∈ ℝ}`. -/
theorem bddAbove_range_norm_trigSpectrum_sq_div {N : ℕ} (a : Fin N → ℂ) :
    BddAbove (Set.range fun ω : ℝ ↦ ‖trigSpectrum a ω‖ ^ 2 / (N : ℝ)) := by
  refine ⟨(∑ j : Fin N, ‖a j‖) ^ 2 / (N : ℝ), ?_⟩
  rintro _ ⟨ω, rfl⟩
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  refine sq_le_sq' ?_ (norm_trigSpectrum_le_sum_norm a ω)
  exact (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans (norm_nonneg _)

/-- Lower bound on `peakToMeanPowerRatio` from any frequency sample `ω : ℝ`. -/
theorem norm_trigSpectrum_sq_div_le_peakToMeanPowerRatio {N : ℕ} (a : Fin N → ℂ) (ω : ℝ) :
    ‖trigSpectrum a ω‖ ^ 2 / (N : ℝ) ≤ peakToMeanPowerRatio a := by
  rw [peakToMeanPowerRatio_def]
  exact le_csSup (bddAbove_range_norm_trigSpectrum_sq_div a) (Set.mem_range_self ω)

/-- Upper bound on `peakToMeanPowerRatio` from a uniform bound on `‖trigSpectrum a ω‖ ^ 2 / N`. -/
theorem peakToMeanPowerRatio_le_of_forall_le {N : ℕ} {a : Fin N → ℂ} {B : ℝ}
    (hB : ∀ ω : ℝ, ‖trigSpectrum a ω‖ ^ 2 / (N : ℝ) ≤ B) :
    peakToMeanPowerRatio a ≤ B := by
  rw [peakToMeanPowerRatio_def]
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨ω, rfl⟩; exact hB ω)

/-- Fundamental Golay OFDM crest-factor / PAPR theorem: every unimodular Golay complementary pair
`(a, b)` of positive length `N` satisfies `peakToMeanPowerRatio a ≤ 2` and
`peakToMeanPowerRatio b ≤ 2`. -/
theorem golayPair_crestFactor_peakToMean_le_two {N : ℕ} [NeZero N] {a b : Fin N → ℂ}
    (hpair : ComplementarySeq.IsGolayComplementaryPair a b)
    (ha : ∀ j : Fin N, ‖a j‖ = 1) (hb : ∀ j : Fin N, ‖b j‖ = 1) :
    peakToMeanPowerRatio a ≤ 2 ∧ peakToMeanPowerRatio b ≤ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨peakToMeanPowerRatio_le_of_forall_le fun ω ↦ ?_,
      peakToMeanPowerRatio_le_of_forall_le fun ω ↦ ?_⟩
  · have hsum := golayPair_powerSpectrum_constTwoN hpair ha hb ω
    have hle : ‖trigSpectrum a ω‖ ^ 2 ≤ 2 * (N : ℝ) := by linarith [sq_nonneg ‖trigSpectrum b ω‖]
    exact (div_le_iff₀ hNpos).mpr hle
  · have hsum := golayPair_powerSpectrum_constTwoN hpair ha hb ω
    have hle : ‖trigSpectrum b ω‖ ^ 2 ≤ 2 * (N : ℝ) := by linarith [sq_nonneg ‖trigSpectrum a ω‖]
    exact (div_le_iff₀ hNpos).mpr hle

/-- Amplitude crest-factor bound: for every unimodular Golay complementary pair `(a, b)` of
positive length `N`, `‖trigSpectrum a ω‖ / Real.sqrt N ≤ Real.sqrt 2` at all `ω : ℝ`. -/
theorem golayPair_amplitudeCrestFactor_le_sqrt_two {N : ℕ} [NeZero N] {a b : Fin N → ℂ}
    (hpair : ComplementarySeq.IsGolayComplementaryPair a b)
    (ha : ∀ j : Fin N, ‖a j‖ = 1) (hb : ∀ j : Fin N, ‖b j‖ = 1) (ω : ℝ) :
    ‖trigSpectrum a ω‖ / Real.sqrt N ≤ Real.sqrt 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum := golayPair_powerSpectrum_constTwoN hpair ha hb ω
  have hle : ‖trigSpectrum a ω‖ ^ 2 ≤ 2 * (N : ℝ) := by linarith [sq_nonneg ‖trigSpectrum b ω‖]
  have hsq : (‖trigSpectrum a ω‖ / Real.sqrt N) ^ 2 ≤ 2 := by
    rw [div_pow, Real.sq_sqrt hNpos.le]
    exact (div_le_iff₀ hNpos).mpr hle
  exact Real.le_sqrt_of_sq_le hsq

/-- General Golay complementary set PAPR bound: every unimodular sequence in an `M`-sequence
Golay complementary set of positive length `N` has `peakToMeanPowerRatio (A i) ≤ M`. -/
theorem golaySet_peakToMean_le_card {M N : ℕ} [NeZero N] {A : Fin M → Fin N → ℂ}
    (hset : ComplementarySeq.IsGolayComplementarySet A)
    (hA : ∀ (i : Fin M) (j : Fin N), ‖A i j‖ = 1) (i : Fin M) :
    peakToMeanPowerRatio (A i) ≤ (M : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine peakToMeanPowerRatio_le_of_forall_le fun ω ↦ ?_
  have hsum := golaySet_powerSpectrum_sum_eq hset ω
  have hRHS : (∑ i' : Fin M, ∑ j : Fin N, ‖A i' j‖ ^ 2) = (M : ℝ) * (N : ℝ) := by
    have h1 : ∀ i' : Fin M, (∑ j : Fin N, ‖A i' j‖ ^ 2) = (N : ℝ) := fun i' ↦ by
      simp [hA i']
    simp [h1]
  have hsingle : ‖trigSpectrum (A i) ω‖ ^ 2 ≤ ∑ i' : Fin M, ‖trigSpectrum (A i') ω‖ ^ 2 :=
    Finset.single_le_sum (fun i' _ ↦ sq_nonneg ‖trigSpectrum (A i') ω‖) (Finset.mem_univ i)
  rw [hsum, hRHS] at hsingle
  exact (div_le_iff₀ hNpos).mpr hsingle

end TrigSpectrumAndPAPR

/-! ### 4. Joint Concrete Witnesses and Negative Sharpness Counterexamples -/

section Witnesses

private lemma norm_golayPairTwo_fst (j : Fin 2) :
    ‖ComplementarySeq.golayPairTwo.1 j‖ = 1 := by
  rw [ComplementarySeq.golayPairTwo_fst_apply]
  exact norm_one

private lemma norm_golayPairTwo_snd (j : Fin 2) :
    ‖ComplementarySeq.golayPairTwo.2 j‖ = 1 := by
  rw [ComplementarySeq.golayPairTwo_snd_apply]
  split_ifs <;> simp

/-- Joint concrete witness certifying unconditionally under standard Lean axioms:
(i) `ComplementarySeq.golayPairTwo` is a Golay complementary pair,
(ii) its induced `ZMod 2` pair is periodically complementary,
(iii) its trigonometric power spectrum sums identically to `4`, with `peakToMeanPowerRatio = 2` on
the first sequence and `≤ 2` on the second, and
(iv) the length-`3` Björck sequence is unimodular on `Fin 3`, CAZAC on `ZMod 3`, has zero
off-origin zero-Doppler ambiguity, and satisfies periodic ambiguity volume conservation `= 3`. -/
theorem lengthTwoGolay_bjorckThree_witness :
    ComplementarySeq.IsGolayComplementaryPair
        ComplementarySeq.golayPairTwo.1 ComplementarySeq.golayPairTwo.2 ∧
      IsPeriodicComplementaryPair
        (fun k : ZMod 2 ↦ ComplementarySeq.golayPairTwo.1 ⟨k.val, k.val_lt⟩)
        (fun k : ZMod 2 ↦ ComplementarySeq.golayPairTwo.2 ⟨k.val, k.val_lt⟩) ∧
      (∀ ω : ℝ, ‖trigSpectrum ComplementarySeq.golayPairTwo.1 ω‖ ^ 2 +
        ‖trigSpectrum ComplementarySeq.golayPairTwo.2 ω‖ ^ 2 = 4) ∧
      peakToMeanPowerRatio ComplementarySeq.golayPairTwo.1 = 2 ∧
      peakToMeanPowerRatio ComplementarySeq.golayPairTwo.2 ≤ 2 ∧
      IsUnimodularSeq (fun t : Fin 3 ↦ ZMod.bjorckSeq 3 (t.1 : ZMod 3)) ∧
      ZMod.IsCazac (ZMod.bjorckSeq 3) ∧
      (∀ k : ZMod 3, k ≠ 0 → periodicAmbiguity (ZMod.bjorckSeq 3) k 0 = 0) ∧
      ∑ k : ZMod 3, ∑ ℓ : ZMod 3, ‖periodicAmbiguity (ZMod.bjorckSeq 3) k ℓ‖ ^ 2 = 3 := by
  have hgolay := ComplementarySeq.isGolayComplementaryPair_golayPairTwo
  have hpcp := isPeriodicComplementaryPair_of_isGolayComplementaryPair (N := 2) hgolay
  have hspec : ∀ ω : ℝ,
      ‖trigSpectrum ComplementarySeq.golayPairTwo.1 ω‖ ^ 2 +
        ‖trigSpectrum ComplementarySeq.golayPairTwo.2 ω‖ ^ 2 = 4 := fun ω ↦ by
    have h := golayPair_powerSpectrum_constTwoN hgolay norm_golayPairTwo_fst
      norm_golayPairTwo_snd ω
    rw [Nat.cast_ofNat] at h
    linarith
  have hpapr := golayPair_crestFactor_peakToMean_le_two hgolay norm_golayPairTwo_fst
    norm_golayPairTwo_snd
  have hpapr1_eq : peakToMeanPowerRatio ComplementarySeq.golayPairTwo.1 = 2 := by
    refine le_antisymm hpapr.1 ?_
    have h0 : trigSpectrum ComplementarySeq.golayPairTwo.1 0 = 2 := by
      rw [trigSpectrum_apply, Fin.sum_univ_two]
      simp [ComplementarySeq.golayPairTwo_fst_apply]
      norm_num
    have hlow := norm_trigSpectrum_sq_div_le_peakToMeanPowerRatio
      ComplementarySeq.golayPairTwo.1 0
    rw [h0] at hlow
    norm_num at hlow
    exact hlow
  have hbj_unim : IsUnimodularSeq (fun t : Fin 3 ↦ ZMod.bjorckSeq 3 (t.1 : ZMod 3)) :=
    isUnimodularSeq_iff.mpr fun t ↦ ZMod.norm_bjorckSeq 3 (t.1 : ZMod 3)
  have hbj_cazac : ZMod.IsCazac (ZMod.bjorckSeq 3) := ZMod.isCazac_bjorckSeq 3 (by decide)
  have hbj_amb : ∀ k : ZMod 3, k ≠ 0 → periodicAmbiguity (ZMod.bjorckSeq 3) k 0 = 0 :=
    fun _ hk ↦ periodicAmbiguity_eq_zero_of_isCazac hbj_cazac hk
  have hbj_vol :
      ∑ k : ZMod 3, ∑ ℓ : ZMod 3, ‖periodicAmbiguity (ZMod.bjorckSeq 3) k ℓ‖ ^ 2 = 3 := by
    simpa using sum_norm_sq_periodicAmbiguity_of_isConstantAmplitude
      (ZMod.isConstantAmplitude_bjorckSeq 3)
  exact ⟨hgolay, hpcp, hspec, hpapr1_eq, hpapr.2, hbj_unim, hbj_cazac, hbj_amb, hbj_vol⟩

/-- Negative counterexample: the constant-one pair on `ZMod 2` is not periodically complementary. -/
theorem not_isPeriodicComplementaryPair_constOne_two :
    ¬ IsPeriodicComplementaryPair (fun _ : ZMod 2 ↦ (1 : ℂ)) (fun _ : ZMod 2 ↦ (1 : ℂ)) := by
  intro h
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hcorr := h 1 h10
  have hval : ZMod.periodicAutoCorr (fun _ : ZMod 2 ↦ (1 : ℂ)) 1 = 2 := by
    rw [ZMod.periodicAutoCorr_eq_sum]
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rw [huniv, Finset.sum_insert (by simp [h01]), Finset.sum_singleton]
    norm_num
  rw [hval] at hcorr
  norm_num at hcorr

/-- Negative sharpness counterexample: the constant-one sequence of length `4` has
`peakToMeanPowerRatio = 4`. -/
theorem peakToMeanPowerRatio_constOne_four :
    peakToMeanPowerRatio (fun _ : Fin 4 ↦ (1 : ℂ)) = 4 := by
  refine le_antisymm ?_ ?_
  · refine peakToMeanPowerRatio_le_of_forall_le fun ω ↦ ?_
    have hnorm := norm_trigSpectrum_le_sum_norm (fun _ : Fin 4 ↦ (1 : ℂ)) ω
    have hsum : (∑ _j : Fin 4, ‖(1 : ℂ)‖) = 4 := by simp
    rw [hsum] at hnorm
    have hsq : ‖trigSpectrum (fun _ : Fin 4 ↦ (1 : ℂ)) ω‖ ^ 2 ≤ 4 ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (trigSpectrum (fun _ : Fin 4 ↦ (1 : ℂ)) ω)]) hnorm
    linarith
  · have h0 : trigSpectrum (fun _ : Fin 4 ↦ (1 : ℂ)) 0 = 4 := by
      rw [trigSpectrum_apply]
      simp
    have hlow := norm_trigSpectrum_sq_div_le_peakToMeanPowerRatio (fun _ : Fin 4 ↦ (1 : ℂ)) 0
    rw [h0] at hlow
    norm_num at hlow
    exact hlow

/-- The constant-one sequence of length `4` strictly violates the Golay PAPR bound `2`. -/
theorem two_lt_peakToMeanPowerRatio_constOne_four :
    2 < peakToMeanPowerRatio (fun _ : Fin 4 ↦ (1 : ℂ)) := by
  rw [peakToMeanPowerRatio_constOne_four]
  norm_num

end Witnesses

end InformationTheory.CazacGolaySiloInterop
