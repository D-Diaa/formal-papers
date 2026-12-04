module

public import PaperLib.InformationTheory.Coding.AmbiguitySequence.Basic
public import PaperLib.InformationTheory.Coding.Cazac.Ambiguity
public import PaperLib.InformationTheory.Coding.Cazac.Bjorck

import PaperLib.InformationTheory.Coding.Cazac.Basic
import PaperLib.InformationTheory.Coding.Cazac.ZadoffChu
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Unimodular Ambiguity, Björck CAZAC, and Moyano Radar Volume Bridge

Bridges `Fin N → ℂ` ambiguity sequences, `ZMod N → ℂ` CAZAC sequences, discrete Fourier
analysis, Björck's Legendre-phase CAZAC sequences, discrete Moyano--Sussman radar ambiguity volume
conservation, and zero-Doppler Welch/Ye bounds.

## Main declarations

All declarations below are in `namespace InformationTheory.CazacGolaySiloInterop`:

* `toFinSeq`, `toZModSeq`, `isUnimodularSeq_toFinSeq_iff`,
  `isConstantAmplitude_toZModSeq_iff`, `isUnimodularSeq_natCast_iff`: canonical bridge between
  `Fin N → ℂ` and `ZMod N → ℂ` with algebraic, star, cyclic-shift, and `ZMod.finEquiv` APIs.
* `bjorckAngle_zero`, `bjorckAngle_abs_le_pi`, `norm_toFinSeq_bjorckSeq`,
  `bjorckSeq_natCast_isUnimodularSeq`, `bjorckSeq_isUnimodularSeq_simp`: Björck phase bounds and
  unimodular `Fin p → ℂ` embedding.
* `star_periodicAmbiguity_eq_periodicAF`, `periodicAmbiguity_eq_stdAddChar_mul_periodicAF`,
  `norm_periodicAF_eq_mul_norm_periodicAmbiguity`,
  `periodicAF_zero_doppler_eq_periodicAutoCorr`,
  `periodicAmbiguity_hermitianDelayDoppler_symm`, `periodicAmbiguity_neg_fst`,
  `norm_periodicAmbiguity_neg_neg`, `norm_periodicAmbiguity_neg_fst`,
  `periodicAmbiguity_cazac_zero_doppler_iff`: periodic ambiguity bridge and Hermitian
  delay--Doppler symmetries.
* `periodicAmbiguity_moyanoVolume_sumSq_eq`, `periodicAmbiguity_moyanoVolume_eq_mul_origin_sq`,
  `periodicAmbiguity_moyanoVolume_of_isUnimodularSeq`,
  `periodicAmbiguity_unitaryNorm_moyanoVolume_of_isUnimodularSeq`,
  `periodicAF_moyanoVolume_sumSq_eq`, `periodicAF_moyanoVolume_of_isUnimodularSeq`: discrete
  Moyano--Sussman radar ambiguity volume invariance.
* `dft_parseval_energy_eq`, `isUnimodularSeq_dftParseval_energy_simp`,
  `dft_periodicAmbiguity_zero_doppler`, `isPeriodicLAZ_singleton_of_isCazac`,
  `periodicMaxAF_singleton_eq_periodicYeBound_of_isCazac`, `isPeriodicLAZ_singleton_bjorckSeq`,
  `welchZeroDoppler_crossCorr_sumSq_ge`, `sarwate_cazac_crossCorr_sumSq_eq`: Parseval DFT energy,
  zero-Doppler Welch/Ye saturation by CAZAC and Björck sequences, and Sarwate's CAZAC identity.
* `bjorckSeven_bridge_witness`, `not_isPeriodicLAZ_constOneFour_zero`: concrete positive
  and negative witnesses.
-/

public section

namespace InformationTheory.CazacGolaySiloInterop

open scoped BigOperators
open PaperLib PaperLib.InformationTheory

/-! ### Private Helpers -/

section PrivateHelpers

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  change z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma star_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    star (ZMod.stdAddChar (N := N) a : ℂ) = (ZMod.stdAddChar (N := N) (-a) : ℂ) := by
  rw [Complex.star_def, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]

private lemma twiddle_val_mul_val {N : ℕ} [NeZero N] (j ℓ : ZMod N) :
    ZMod.twiddle N ((j.val : ℤ) * (ℓ.val : ℤ)) = (ZMod.stdAddChar (N := N) (-(j * ℓ)) : ℂ) := by
  rw [ZMod.twiddle_def]
  congr 2
  push_cast
  simp

private lemma finEquiv_apply_eq_natCast {N : ℕ} [NeZero N] (t : Fin N) :
    ZMod.finEquiv N t = (t.1 : ZMod N) := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    apply Fin.ext
    change t.1 = (t.1 : ZMod (m + 1)).val
    rw [ZMod.val_natCast_of_lt t.isLt]

private lemma finEquiv_symm_apply_eq_mk {N : ℕ} [NeZero N] (k : ZMod N) :
    (ZMod.finEquiv N).symm k = ⟨k.val, k.val_lt⟩ := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rfl

private lemma zmod_intCast_ne_zero_of_abs_lt {N : ℕ} {v : ℤ} (hv0 : v ≠ 0)
    (hvN : |v| < N) : (v : ZMod N) ≠ 0 := by
  intro hvz
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hvz
  have hdvd : N ∣ Int.natAbs v := Int.natCast_dvd.mp hvz
  have habs : (Int.natAbs v : ℤ) = |v| := Int.natCast_natAbs v
  exact hv0 (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdvd (by omega)))

end PrivateHelpers

/-! ### Canonical Sequence Bridge (`Fin N → ℂ` <-> `ZMod N → ℂ`) -/

section SequenceBridge

/-- Canonical restriction of a `ZMod N`-indexed complex sequence to `Fin N`. -/
def toFinSeq {N : ℕ} (x : ZMod N → ℂ) (t : Fin N) : ℂ :=
  x (t.1 : ZMod N)

/-- Function-level definitional formula for `toFinSeq`. -/
theorem toFinSeq_def {N : ℕ} (x : ZMod N → ℂ) :
    toFinSeq x = fun t : Fin N ↦ x (t.1 : ZMod N) := by
  rfl

/-- Pointwise evaluation formula for `toFinSeq`. -/
@[simp, grind =]
theorem toFinSeq_apply {N : ℕ} (x : ZMod N → ℂ) (t : Fin N) :
    toFinSeq x t = x (t.1 : ZMod N) := by
  rfl

/-- Canonical lift of a `Fin N`-indexed complex sequence to `ZMod N` when `NeZero N`. -/
def toZModSeq {N : ℕ} [NeZero N] (a : Fin N → ℂ) (k : ZMod N) : ℂ :=
  a ⟨k.val, k.val_lt⟩

/-- Function-level definitional formula for `toZModSeq`. -/
theorem toZModSeq_def {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    toZModSeq a = fun k : ZMod N ↦ a ⟨k.val, k.val_lt⟩ := by
  rfl

/-- Pointwise evaluation formula for `toZModSeq`. -/
@[simp, grind =]
theorem toZModSeq_apply {N : ℕ} [NeZero N] (a : Fin N → ℂ) (k : ZMod N) :
    toZModSeq a k = a ⟨k.val, k.val_lt⟩ := by
  rfl

/-- Left inverse round-trip: `toFinSeq (toZModSeq a) = a`. -/
@[simp]
theorem toFinSeq_toZModSeq {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    toFinSeq (toZModSeq a) = a := by
  ext t
  simp [ZMod.val_natCast_of_lt t.isLt]

/-- Right inverse round-trip: `toZModSeq (toFinSeq x) = x`. -/
@[simp]
theorem toZModSeq_toFinSeq {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    toZModSeq (toFinSeq x) = x := by
  ext k
  simp

/-- Function-level representation of `toFinSeq` via `ZMod.finEquiv`. -/
theorem toFinSeq_eq_comp_finEquiv {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    toFinSeq x = x ∘ ZMod.finEquiv N := by
  ext t
  rw [toFinSeq_apply, Function.comp_apply, finEquiv_apply_eq_natCast]

/-- Pointwise evaluation of `toFinSeq` via `ZMod.finEquiv`. -/
theorem toFinSeq_apply_finEquiv {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (t : Fin N) :
    toFinSeq x t = x (ZMod.finEquiv N t) := by
  rw [toFinSeq_apply, finEquiv_apply_eq_natCast]

/-- Function-level representation of `toZModSeq` via `(ZMod.finEquiv N).symm`. -/
theorem toZModSeq_eq_comp_finEquiv_symm {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    toZModSeq a = a ∘ (ZMod.finEquiv N).symm := by
  ext k
  rw [toZModSeq_apply, Function.comp_apply, finEquiv_symm_apply_eq_mk]

/-- Pointwise compatibility of `toZModSeq` with `ZMod.finEquiv`. -/
theorem toZModSeq_apply_finEquiv {N : ℕ} [NeZero N] (a : Fin N → ℂ) (t : Fin N) :
    toZModSeq a (ZMod.finEquiv N t) = a t := by
  rw [finEquiv_apply_eq_natCast, toZModSeq_apply]
  congr 1
  ext
  simp [ZMod.val_natCast_of_lt t.isLt]

/-- Pointwise compatibility of `toFinSeq` with `(ZMod.finEquiv N).symm`. -/
theorem toFinSeq_apply_finEquiv_symm {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (k : ZMod N) :
    toFinSeq x ((ZMod.finEquiv N).symm k) = x k := by
  rw [finEquiv_symm_apply_eq_mk, toFinSeq_apply, ZMod.natCast_zmod_val]

/-- Injectivity of `toFinSeq` when `NeZero N`. -/
theorem toFinSeq_injective {N : ℕ} [NeZero N] : Function.Injective (toFinSeq (N := N)) := by
  intro x y hxy
  have h := congrArg toZModSeq hxy
  simpa using h

/-- Injectivity of `toZModSeq` when `NeZero N`. -/
theorem toZModSeq_injective {N : ℕ} [NeZero N] : Function.Injective (toZModSeq (N := N)) := by
  intro a b hab
  have h := congrArg toFinSeq hab
  simpa using h

/-- Evaluating `toFinSeq x` at `cyclicShiftFin t τ` yields `x ((t.1 : ZMod N) + τ)`. -/
theorem toFinSeq_cyclicShiftFin {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (t : Fin N) (τ : ℤ) :
    toFinSeq x (cyclicShiftFin t τ) = x ((t.1 : ZMod N) + (τ : ZMod N)) := by
  rw [toFinSeq_apply, natCast_cyclicShiftFin]

/-- Translating in `ZMod N` corresponds under `toZModSeq` to `cyclicShiftFin`. -/
theorem toZModSeq_add_zmod {N : ℕ} [NeZero N] (a : Fin N → ℂ) (j k : ZMod N) :
    toZModSeq a (j + k) = a (cyclicShiftFin ⟨j.val, j.val_lt⟩ (k.val : ℤ)) := by
  rw [toZModSeq_apply]
  congr 1
  ext
  simp

/-- Pointwise addition compatibility for `toFinSeq`. -/
theorem toFinSeq_add {N : ℕ} (x y : ZMod N → ℂ) :
    toFinSeq (x + y) = toFinSeq x + toFinSeq y := by
  ext t
  simp

/-- Scalar multiplication compatibility for `toFinSeq`. -/
theorem toFinSeq_smul {N : ℕ} (c : ℂ) (x : ZMod N → ℂ) :
    toFinSeq (c • x) = c • toFinSeq x := by
  ext t
  simp

/-- Left constant multiplication compatibility for `toFinSeq`. -/
theorem toFinSeq_const_mul {N : ℕ} (c : ℂ) (x : ZMod N → ℂ) :
    toFinSeq (fun k ↦ c * x k) = fun t ↦ c * toFinSeq x t := by
  ext t
  simp

/-- Complex conjugation compatibility for `toFinSeq`. -/
theorem toFinSeq_star {N : ℕ} (x : ZMod N → ℂ) :
    toFinSeq (fun k ↦ star (x k)) = fun t ↦ star (toFinSeq x t) := by
  ext t
  simp

/-- Image of the constant-one sequence on `ZMod N` under `toFinSeq`. -/
theorem toFinSeq_const_one {N : ℕ} :
    toFinSeq (fun _ : ZMod N ↦ (1 : ℂ)) = constOneSeq N := by
  ext t
  rw [toFinSeq_apply, constOneSeq_def]

/-- Pointwise addition compatibility for `toZModSeq`. -/
theorem toZModSeq_add {N : ℕ} [NeZero N] (a b : Fin N → ℂ) :
    toZModSeq (a + b) = toZModSeq a + toZModSeq b := by
  ext k
  simp

/-- Scalar multiplication compatibility for `toZModSeq`. -/
theorem toZModSeq_smul {N : ℕ} [NeZero N] (c : ℂ) (a : Fin N → ℂ) :
    toZModSeq (c • a) = c • toZModSeq a := by
  ext k
  simp

/-- Left constant multiplication compatibility for `toZModSeq`. -/
theorem toZModSeq_const_mul {N : ℕ} [NeZero N] (c : ℂ) (a : Fin N → ℂ) :
    toZModSeq (fun t ↦ c * a t) = fun k ↦ c * toZModSeq a k := by
  ext k
  simp

/-- Complex conjugation compatibility for `toZModSeq`. -/
theorem toZModSeq_star {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    toZModSeq (fun t ↦ star (a t)) = fun k ↦ star (toZModSeq a k) := by
  ext k
  simp

/-- Image of `constOneSeq N` under `toZModSeq`. -/
theorem toZModSeq_constOneSeq {N : ℕ} [NeZero N] :
    toZModSeq (constOneSeq N) = fun _ ↦ (1 : ℂ) := by
  ext k
  rw [toZModSeq_apply, constOneSeq_def]

/-- Summation bridge between `Fin N` and `ZMod N` via `toFinSeq`. -/
theorem sum_toFinSeq {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    ∑ t : Fin N, toFinSeq x t = ∑ k : ZMod N, x k := by
  simp_rw [toFinSeq_apply_finEquiv]
  exact Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ (fun _ ↦ rfl)

/-- Squared-norm energy conservation under `toFinSeq`. -/
theorem sum_norm_sq_toFinSeq {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    ∑ t : Fin N, ‖toFinSeq x t‖ ^ 2 = ∑ k : ZMod N, ‖x k‖ ^ 2 := by
  simp_rw [toFinSeq_apply_finEquiv]
  exact Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ (fun _ ↦ rfl)

/-- Squared-norm energy conservation under `toZModSeq`. -/
theorem sum_norm_sq_toZModSeq {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    ∑ k : ZMod N, ‖toZModSeq a k‖ ^ 2 = ∑ t : Fin N, ‖a t‖ ^ 2 := by
  have h := sum_norm_sq_toFinSeq (toZModSeq a)
  rw [toFinSeq_toZModSeq] at h
  exact h.symm

/-- `toFinSeq x` is unimodular if and only if `x` has constant unit amplitude on `ZMod N`. -/
@[grind =]
theorem isUnimodularSeq_toFinSeq_iff {N : ℕ} [NeZero N] {x : ZMod N → ℂ} :
    IsUnimodularSeq (toFinSeq x) ↔ ZMod.IsConstantAmplitude x := by
  rw [isUnimodularSeq_iff, ZMod.isConstantAmplitude_iff]
  constructor
  · intro hx k
    have hk := hx ((ZMod.finEquiv N).symm k)
    rwa [toFinSeq_apply_finEquiv_symm] at hk
  · intro hx t
    rw [toFinSeq_apply]
    exact hx (t.1 : ZMod N)

/-- `toZModSeq a` has constant unit amplitude if and only if `a` is unimodular on `Fin N`. -/
@[simp, grind =]
theorem isConstantAmplitude_toZModSeq_iff {N : ℕ} [NeZero N] {a : Fin N → ℂ} :
    ZMod.IsConstantAmplitude (toZModSeq a) ↔ IsUnimodularSeq a := by
  rw [← isUnimodularSeq_toFinSeq_iff, toFinSeq_toZModSeq]

/-- Unimodularity of `fun t : Fin N ↦ x (t.1 : ZMod N)` is equivalent to
`PaperLib.ZMod.IsConstantAmplitude x` when `NeZero N`. -/
theorem isUnimodularSeq_natCast_iff {N : ℕ} [NeZero N] {x : ZMod N → ℂ} :
    IsUnimodularSeq (fun t : Fin N ↦ x (t.1 : ZMod N)) ↔ ZMod.IsConstantAmplitude x :=
  isUnimodularSeq_toFinSeq_iff

end SequenceBridge

/-! ### Björck Legendre-Phase Sequences -/

section BjorckBridge

/-- The Björck phase angle vanishes at `0 : ZMod p`. -/
theorem bjorckAngle_zero (p : ℕ) [Fact p.Prime] :
    ZMod.bjorckAngle p 0 = 0 := by
  rw [ZMod.bjorckAngle_def]
  have hval : ((0 : ZMod p).val : ℤ) = 0 := by simp
  rw [hval, legendreSym.at_zero]
  split_ifs with h1 h2
  · simp
  · norm_num at h2
  · rfl

/-- Every Björck phase angle lies in `[-π, π]`. -/
theorem bjorckAngle_abs_le_pi (p : ℕ) [Fact p.Prime] (k : ZMod p) :
    |ZMod.bjorckAngle p k| ≤ Real.pi := by
  rw [ZMod.bjorckAngle_def]
  split_ifs with h1 h2
  · have hleg_eq : legendreSym p (k.val : ℤ) = quadraticChar (ZMod p) k := by
      rw [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hleg : |(legendreSym p (k.val : ℤ) : ℝ)| ≤ 1 := by
      rw [hleg_eq]
      by_cases hk : k = 0
      · simp [hk]
      · rcases quadraticChar_dichotomy hk with hq | hq <;> simp [hq]
    have harc : |Real.arccos (1 / (1 + Real.sqrt p))| ≤ Real.pi := by
      rw [abs_of_nonneg (Real.arccos_nonneg _)]
      exact Real.arccos_le_pi _
    rw [abs_mul]
    calc |(legendreSym p (k.val : ℤ) : ℝ)| * |Real.arccos (1 / (1 + Real.sqrt p))|
        ≤ 1 * Real.pi := mul_le_mul hleg harc (abs_nonneg _) zero_le_one
      _ = Real.pi := one_mul _
  · rw [abs_of_nonneg (Real.arccos_nonneg _)]
    exact Real.arccos_le_pi _
  · simp [Real.pi_nonneg]

/-- Every entry of `toFinSeq (PaperLib.ZMod.bjorckSeq p)` has norm `1`. -/
theorem norm_toFinSeq_bjorckSeq (p : ℕ) [Fact p.Prime] (t : Fin p) :
    ‖toFinSeq (ZMod.bjorckSeq p) t‖ = 1 := by
  rw [toFinSeq_apply, ZMod.norm_bjorckSeq]

/-- The natural-cast embedding `fun t : Fin p ↦ PaperLib.ZMod.bjorckSeq p (t.1 : ZMod p)` is
unimodular. -/
theorem bjorckSeq_natCast_isUnimodularSeq (p : ℕ) [Fact p.Prime] :
    IsUnimodularSeq (fun t : Fin p ↦ ZMod.bjorckSeq p (t.1 : ZMod p)) :=
  isUnimodularSeq_iff.mpr fun t ↦ ZMod.norm_bjorckSeq p (t.1 : ZMod p)

/-- `toFinSeq (PaperLib.ZMod.bjorckSeq p)` is a unimodular sequence on `Fin p`. -/
theorem bjorckSeq_isUnimodularSeq_simp (p : ℕ) [Fact p.Prime] :
    IsUnimodularSeq (toFinSeq (ZMod.bjorckSeq p)) :=
  isUnimodularSeq_iff.mpr (norm_toFinSeq_bjorckSeq p)

end BjorckBridge

/-! ### Periodic Ambiguity Bridge and Hermitian Delay-Doppler Symmetry -/

section PeriodicAmbiguityBridge

/-- Exact conjugate bridge between `PaperLib.InformationTheory.periodicAmbiguity` on `ZMod N → ℂ`
and `PaperLib.InformationTheory.periodicAF` on `Fin N → ℂ`. -/
theorem star_periodicAmbiguity_eq_periodicAF {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (τ v : ℤ) :
    star (periodicAmbiguity x (τ : ZMod N) (v : ZMod N)) =
      (N : ℂ)⁻¹ * periodicAF (toFinSeq x) (toFinSeq x) τ v := by
  rw [periodicAmbiguity_apply, periodicAF_def, star_mul', star_sum]
  have hinv : star ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    change starRingEnd ℂ ((N : ℂ)⁻¹) = (N : ℂ)⁻¹
    rw [map_inv₀, Complex.conj_natCast]
  rw [hinv]
  congr 1
  symm
  refine Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun t ↦ ?_
  have ht : (ZMod.finEquiv N).toEquiv t = (t.1 : ZMod N) := finEquiv_apply_eq_natCast t
  rw [ht, toFinSeq_apply, toFinSeq_cyclicShiftFin, star_mul', star_mul', star_star,
    twiddle_val_mul_val, star_stdAddChar, neg_neg]
  have hchar1 : (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ) =
      (ZMod.stdAddChar ((t.1 : ZMod N) * (v : ZMod N)) : ℂ) := by
    congr 1
    push_cast
    ring
  rw [hchar1]
  ring

/-- Exact Hermitian delay--Doppler symmetry of `PaperLib.InformationTheory.periodicAmbiguity`:
`A_x(-k, -ℓ) = e_N(k * ℓ) * star (A_x(k, ℓ))`. -/
theorem periodicAmbiguity_hermitianDelayDoppler_symm {N : ℕ} [NeZero N] (x : ZMod N → ℂ)
    (k ℓ : ZMod N) :
    periodicAmbiguity x (-k) (-ℓ) = ZMod.stdAddChar (k * ℓ) * star (periodicAmbiguity x k ℓ) := by
  rw [periodicAmbiguity_apply, periodicAmbiguity_apply, star_mul', star_sum]
  have hinv : star ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    change starRingEnd ℂ ((N : ℂ)⁻¹) = (N : ℂ)⁻¹
    rw [map_inv₀, Complex.conj_natCast]
  rw [hinv, mul_left_comm (ZMod.stdAddChar (k * ℓ) : ℂ) (N : ℂ)⁻¹]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight k) _ _ fun j ↦ ?_
  rw [Equiv.subRight_apply, sub_add_cancel, twiddle_val_mul_val, twiddle_val_mul_val,
    star_mul', star_mul', star_star, star_stdAddChar, neg_neg]
  have hchar : (ZMod.stdAddChar (N := N) (-(j * -ℓ)) : ℂ) =
      (ZMod.stdAddChar (N := N) (k * ℓ) : ℂ) *
        (ZMod.stdAddChar (N := N) ((j - k) * ℓ) : ℂ) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hchar, ← sub_eq_add_neg]
  ring

/-- Bridge from `PaperLib.InformationTheory.periodicAmbiguity` directly to
`PaperLib.InformationTheory.periodicAF` with negated delay and Doppler shifts and a chirp
prefactor. -/
theorem periodicAmbiguity_eq_stdAddChar_mul_periodicAF {N : ℕ} [NeZero N] (x : ZMod N → ℂ)
    (τ v : ℤ) :
    periodicAmbiguity x (τ : ZMod N) (v : ZMod N) =
      (ZMod.stdAddChar ((τ : ZMod N) * (v : ZMod N)) : ℂ) *
        ((N : ℂ)⁻¹ * periodicAF (toFinSeq x) (toFinSeq x) (-τ) (-v)) := by
  have hsym := periodicAmbiguity_hermitianDelayDoppler_symm x (-(τ : ZMod N)) (-(v : ZMod N))
  rw [neg_neg, neg_neg, neg_mul_neg] at hsym
  rw [hsym, ← Int.cast_neg τ, ← Int.cast_neg v, star_periodicAmbiguity_eq_periodicAF]

/-- Magnitude bridge:
`‖periodicAF (toFinSeq x) (toFinSeq x) τ v‖ = N * ‖periodicAmbiguity x τ v‖`. -/
theorem norm_periodicAF_eq_mul_norm_periodicAmbiguity {N : ℕ} [NeZero N] (x : ZMod N → ℂ)
    (τ v : ℤ) :
    ‖periodicAF (toFinSeq x) (toFinSeq x) τ v‖ =
      (N : ℝ) * ‖periodicAmbiguity x (τ : ZMod N) (v : ZMod N)‖ := by
  have h := congrArg norm (star_periodicAmbiguity_eq_periodicAF x τ v)
  rw [norm_star, norm_mul, norm_inv, Complex.norm_natCast] at h
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  calc ‖periodicAF (toFinSeq x) (toFinSeq x) τ v‖
      = (N : ℝ) * ((N : ℝ)⁻¹ * ‖periodicAF (toFinSeq x) (toFinSeq x) τ v‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
    _ = (N : ℝ) * ‖periodicAmbiguity x (τ : ZMod N) (v : ZMod N)‖ := by rw [← h]

/-- Magnitude bridge for `Fin N → ℂ` sequences via `toZModSeq`. -/
theorem norm_periodicAF_toZModSeq_eq_mul_norm_periodicAmbiguity {N : ℕ} [NeZero N]
    (a : Fin N → ℂ) (τ v : ℤ) :
    ‖periodicAF a a τ v‖ =
      (N : ℝ) * ‖periodicAmbiguity (toZModSeq a) (τ : ZMod N) (v : ZMod N)‖ := by
  have h := norm_periodicAF_eq_mul_norm_periodicAmbiguity (toZModSeq a) τ v
  rwa [toFinSeq_toZModSeq] at h

/-- Zero-Doppler slice identity: `periodicAF (toFinSeq x) (toFinSeq x) τ 0` equals
`PaperLib.ZMod.periodicAutoCorr x (τ : ZMod N)`. -/
theorem periodicAF_zero_doppler_eq_periodicAutoCorr {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (τ : ℤ) :
    periodicAF (toFinSeq x) (toFinSeq x) τ 0 = ZMod.periodicAutoCorr x (τ : ZMod N) := by
  have h1 := star_periodicAmbiguity_eq_periodicAF x τ 0
  rw [Int.cast_zero, periodicAmbiguity_zero_right_eq_star, star_mul', star_star] at h1
  have hinv : star ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    change starRingEnd ℂ ((N : ℂ)⁻¹) = (N : ℂ)⁻¹
    rw [map_inv₀, Complex.conj_natCast]
  rw [hinv] at h1
  have hne : (N : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
  exact (mul_left_cancel₀ hne h1).symm

/-- Negating only the cyclic delay in `periodicAmbiguity`. -/
theorem periodicAmbiguity_neg_fst {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (k ℓ : ZMod N) :
    periodicAmbiguity x (-k) ℓ =
      ZMod.stdAddChar (-(k * ℓ)) * star (periodicAmbiguity x k (-ℓ)) := by
  simpa [mul_neg] using periodicAmbiguity_hermitianDelayDoppler_symm x k (-ℓ)

/-- Negating both delay and Doppler leaves `‖periodicAmbiguity x k ℓ‖` invariant. -/
@[grind =]
theorem norm_periodicAmbiguity_neg_neg {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (k ℓ : ZMod N) :
    ‖periodicAmbiguity x (-k) (-ℓ)‖ = ‖periodicAmbiguity x k ℓ‖ := by
  rw [periodicAmbiguity_hermitianDelayDoppler_symm, norm_mul,
    (ZMod.stdAddChar (N := N)).norm_apply, one_mul, norm_star]

/-- Negating cyclic delay negates Doppler inside `‖periodicAmbiguity x k ℓ‖`. -/
theorem norm_periodicAmbiguity_neg_fst {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (k ℓ : ZMod N) :
    ‖periodicAmbiguity x (-k) ℓ‖ = ‖periodicAmbiguity x k (-ℓ)‖ := by
  simpa only [neg_neg] using norm_periodicAmbiguity_neg_neg x k (-ℓ)

/-- Zero-Doppler characterization of `PaperLib.ZMod.IsCazac` via
`PaperLib.InformationTheory.periodicAmbiguity`. -/
theorem periodicAmbiguity_cazac_zero_doppler_iff {N : ℕ} [NeZero N] {x : ZMod N → ℂ} :
    ZMod.IsCazac x ↔
      ZMod.IsConstantAmplitude x ∧
        ∀ k : ZMod N, periodicAmbiguity x k 0 = if k = 0 then 1 else 0 := by
  constructor
  · intro hx
    refine ⟨hx.isConstantAmplitude, fun k ↦ ?_⟩
    split_ifs with hk
    · subst hk
      exact periodicAmbiguity_zero_zero_of_isConstantAmplitude hx.isConstantAmplitude
    · exact periodicAmbiguity_eq_zero_of_isCazac hx hk
  · rintro ⟨hca, hzero⟩
    refine ZMod.isCazac_iff.mpr ⟨hca, ZMod.isZeroAutoCorr_iff.mpr fun d hd ↦ ?_⟩
    have h := hzero d
    rw [ite_eq_right hd, periodicAmbiguity_zero_right_eq_star] at h
    have hne : (N : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
    have hstar : star (ZMod.periodicAutoCorr x d) = 0 := (mul_eq_zero.mp h).resolve_left hne
    exact star_eq_zero.mp hstar

end PeriodicAmbiguityBridge

/-! ### Discrete Fourier Parseval Energy and Moyano-Sussman Radar Volume Invariance -/

section ParsevalAndMoyanoVolume

/-- Discrete Parseval energy identity for `ZMod.dft`:
`∑ k, ‖ZMod.dft x k‖ ^ 2 = N * ∑ j, ‖x j‖ ^ 2`. -/
theorem dft_parseval_energy_eq {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖ZMod.dft x k‖ ^ 2 = (N : ℝ) * ∑ j : ZMod N, ‖x j‖ ^ 2 := by
  have hinv := congrFun (ZMod.dft_dft (ZMod.periodicAutoCorr x)) 0
  rw [ZMod.dft_apply_zero] at hinv
  simp_rw [ZMod.dft_periodicAutoCorr] at hinv
  rw [neg_zero, ZMod.periodicAutoCorr_zero, smul_eq_mul] at hinv
  have hre := congrArg Complex.re hinv
  rw [Complex.re_sum] at hre
  have hneg : ∑ k : ZMod N, ‖ZMod.dft x (-k)‖ ^ 2 = ∑ k : ZMod N, ‖ZMod.dft x k‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun _ ↦ rfl)
  have hre_lhs :
      (∑ k : ZMod N, (((‖ZMod.dft x (-k)‖ : ℝ) : ℂ) ^ 2).re) =
        ∑ k : ZMod N, ‖ZMod.dft x k‖ ^ 2 := by
    rw [← hneg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hre_rhs :
      ((N : ℂ) * ∑ j : ZMod N, ((‖x j‖ : ℝ) : ℂ) ^ 2).re =
        (N : ℝ) * ∑ j : ZMod N, ‖x j‖ ^ 2 := by
    have hsum : (∑ j : ZMod N, ((‖x j‖ : ℝ) : ℂ) ^ 2) =
        ((∑ j : ZMod N, ‖x j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hsum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre_lhs, hre_rhs] at hre
  exact hre

/-- For any unimodular sequence `a : Fin N → ℂ`, the DFT of `toZModSeq a` has squared energy
`N ^ 2`. -/
theorem isUnimodularSeq_dftParseval_energy_simp {N : ℕ} [NeZero N] {a : Fin N → ℂ}
    (ha : IsUnimodularSeq a) :
    ∑ k : ZMod N, ‖ZMod.dft (toZModSeq a) k‖ ^ 2 = (N : ℝ) ^ 2 := by
  rw [dft_parseval_energy_eq, sum_norm_sq_toZModSeq]
  have hsum : ∑ t : Fin N, ‖a t‖ ^ 2 = (N : ℝ) := by
    simp [ha.norm_sq_apply]
  rw [hsum, sq]

/-- Discrete Moyano--Sussman radar ambiguity volume identity for an arbitrary sequence on
`ZMod N`:
`∑ k, ∑ ℓ, ‖periodicAmbiguity x k ℓ‖ ^ 2 = N⁻¹ * (∑ j, ‖x j‖ ^ 2) ^ 2`. -/
theorem periodicAmbiguity_moyanoVolume_sumSq_eq {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    ∑ k : ZMod N, ∑ ℓ : ZMod N, ‖periodicAmbiguity x k ℓ‖ ^ 2 =
      (N : ℝ)⁻¹ * (∑ j : ZMod N, ‖x j‖ ^ 2) ^ 2 := by
  have hslice : ∀ k : ZMod N,
      ∑ ℓ : ZMod N, ‖periodicAmbiguity x k ℓ‖ ^ 2 =
        (N : ℝ)⁻¹ * ∑ j : ZMod N, ‖x (j + k)‖ ^ 2 * ‖x j‖ ^ 2 := by
    intro k
    let f : ZMod N → ℂ := fun j ↦ x (j + k) * star (x j)
    have hdft : ∀ ℓ : ZMod N, periodicAmbiguity x k ℓ = (N : ℂ)⁻¹ * ZMod.dft f ℓ := by
      intro ℓ
      rw [periodicAmbiguity_apply, ZMod.dft_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [twiddle_val_mul_val, smul_eq_mul]
      dsimp only [f]
      ring
    simp_rw [hdft, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← Finset.mul_sum,
      dft_parseval_energy_eq]
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hcoeff : ((N : ℝ)⁻¹) ^ 2 * (N : ℝ) = (N : ℝ)⁻¹ := by
      rw [sq, mul_assoc, inv_mul_cancel₀ hN, mul_one]
    rw [← mul_assoc, hcoeff]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f]
    rw [norm_mul, norm_star, mul_pow]
  simp_rw [hslice, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  have hinner : ∀ j : ZMod N,
      ∑ k : ZMod N, ‖x (j + k)‖ ^ 2 * ‖x j‖ ^ 2 =
        ‖x j‖ ^ 2 * ∑ m : ZMod N, ‖x m‖ ^ 2 := by
    intro j
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun _ ↦ rfl)
  simp_rw [hinner, ← Finset.sum_mul, sq]

/-- Radar volume equals `N * ‖periodicAmbiguity x 0 0‖ ^ 2` for every `x : ZMod N → ℂ`. -/
theorem periodicAmbiguity_moyanoVolume_eq_mul_origin_sq {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    ∑ k : ZMod N, ∑ ℓ : ZMod N, ‖periodicAmbiguity x k ℓ‖ ^ 2 =
      (N : ℝ) * ‖periodicAmbiguity x 0 0‖ ^ 2 := by
  rw [periodicAmbiguity_moyanoVolume_sumSq_eq, periodicAmbiguity_zero_zero]
  have hsum : (∑ j : ZMod N, ((‖x j‖ : ℝ) : ℂ) ^ 2) =
      ((∑ j : ZMod N, ‖x j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hsum, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← mul_assoc, show (N : ℝ) * ((N : ℝ)⁻¹) ^ 2 = (N : ℝ)⁻¹ by field_simp]

/-- For a unimodular sequence `a : Fin N → ℂ`, the discrete Moyano ambiguity volume of
`periodicAmbiguity (toZModSeq a)` equals `N`. -/
theorem periodicAmbiguity_moyanoVolume_of_isUnimodularSeq {N : ℕ} [NeZero N]
    {a : Fin N → ℂ} (ha : IsUnimodularSeq a) :
    ∑ k : ZMod N, ∑ ℓ : ZMod N, ‖periodicAmbiguity (toZModSeq a) k ℓ‖ ^ 2 = (N : ℝ) :=
  sum_norm_sq_periodicAmbiguity_of_isConstantAmplitude (isConstantAmplitude_toZModSeq_iff.mpr ha)

/-- Under the unitary `√N` ambiguity scaling `(Real.sqrt N : ℂ) * periodicAmbiguity`, the Moyano
ambiguity volume of a unimodular sequence equals `N ^ 2`. -/
theorem periodicAmbiguity_unitaryNorm_moyanoVolume_of_isUnimodularSeq {N : ℕ} [NeZero N]
    {a : Fin N → ℂ} (ha : IsUnimodularSeq a) :
    ∑ k : ZMod N, ∑ ℓ : ZMod N,
        ‖(Real.sqrt N : ℂ) * periodicAmbiguity (toZModSeq a) k ℓ‖ ^ 2 = (N : ℝ) ^ 2 := by
  have hterm : ∀ k ℓ : ZMod N,
      ‖(Real.sqrt N : ℂ) * periodicAmbiguity (toZModSeq a) k ℓ‖ ^ 2 =
        (N : ℝ) * ‖periodicAmbiguity (toZModSeq a) k ℓ‖ ^ 2 := by
    intro k ℓ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg N), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg N)]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [periodicAmbiguity_moyanoVolume_of_isUnimodularSeq ha, sq]

/-- Discrete Moyano--Sussman radar volume identity for `PaperLib.InformationTheory.periodicAF` on
`Fin N → ℂ`. -/
theorem periodicAF_moyanoVolume_sumSq_eq {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    ∑ τ : Fin N, ∑ v : Fin N, ‖periodicAF a a (τ.1 : ℤ) (v.1 : ℤ)‖ ^ 2 =
      (N : ℝ) * (∑ t : Fin N, ‖a t‖ ^ 2) ^ 2 := by
  have hterm : ∀ τ v : Fin N,
      ‖periodicAF a a (τ.1 : ℤ) (v.1 : ℤ)‖ ^ 2 =
        (N : ℝ) ^ 2 * ‖periodicAmbiguity (toZModSeq a) (τ.1 : ZMod N) (v.1 : ZMod N)‖ ^ 2 := by
    intro τ v
    rw [norm_periodicAF_toZModSeq_eq_mul_norm_periodicAmbiguity, Int.cast_natCast, Int.cast_natCast,
      mul_pow]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_v : ∀ τ : Fin N,
      ∑ v : Fin N, ‖periodicAmbiguity (toZModSeq a) (τ.1 : ZMod N) (v.1 : ZMod N)‖ ^ 2 =
        ∑ ℓ : ZMod N, ‖periodicAmbiguity (toZModSeq a) (τ.1 : ZMod N) ℓ‖ ^ 2 := by
    intro τ
    refine Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun v ↦ ?_
    have hv : (ZMod.finEquiv N).toEquiv v = (v.1 : ZMod N) := finEquiv_apply_eq_natCast v
    rw [hv]
  simp_rw [hsum_v]
  have hsum_τ :
      ∑ τ : Fin N, ∑ ℓ : ZMod N, ‖periodicAmbiguity (toZModSeq a) (τ.1 : ZMod N) ℓ‖ ^ 2 =
        ∑ k : ZMod N, ∑ ℓ : ZMod N, ‖periodicAmbiguity (toZModSeq a) k ℓ‖ ^ 2 := by
    refine Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun τ ↦ ?_
    have hτ : (ZMod.finEquiv N).toEquiv τ = (τ.1 : ZMod N) := finEquiv_apply_eq_natCast τ
    rw [hτ]
  rw [hsum_τ, periodicAmbiguity_moyanoVolume_sumSq_eq, sum_norm_sq_toZModSeq]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← mul_assoc, show (N : ℝ) ^ 2 * (N : ℝ)⁻¹ = (N : ℝ) by field_simp]

/-- For a unimodular sequence `a : Fin N → ℂ`, the `periodicAF` Moyano ambiguity volume equals
`N ^ 3`. -/
theorem periodicAF_moyanoVolume_of_isUnimodularSeq {N : ℕ} [NeZero N]
    {a : Fin N → ℂ} (ha : IsUnimodularSeq a) :
    ∑ τ : Fin N, ∑ v : Fin N, ‖periodicAF a a (τ.1 : ℤ) (v.1 : ℤ)‖ ^ 2 = (N : ℝ) ^ 3 := by
  rw [periodicAF_moyanoVolume_sumSq_eq]
  have hsum : ∑ t : Fin N, ‖a t‖ ^ 2 = (N : ℝ) := by
    simp [ha.norm_sq_apply]
  rw [hsum]
  ring

end ParsevalAndMoyanoVolume

/-! ### Spectral Ambiguity, Welch Zero-Doppler Bounds, and CAZAC Saturation -/

section WelchAndSarwate

/-- Discrete Fourier transform of the zero-Doppler slice `k ↦ periodicAmbiguity x k 0`. -/
theorem dft_periodicAmbiguity_zero_doppler {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (m : ZMod N) :
    ZMod.dft (fun k ↦ periodicAmbiguity x k 0) m =
      (N : ℂ)⁻¹ * ((‖ZMod.dft x m‖ : ℝ) : ℂ) ^ 2 := by
  simp_rw [periodicAmbiguity_zero_right]
  rw [ZMod.dft_const_mul]
  dsimp only
  rw [congrFun (ZMod.dft_comp_neg (ZMod.periodicAutoCorr x)) m, ZMod.dft_periodicAutoCorr, neg_neg]

/-- Every CAZAC sequence `x : ZMod N → ℂ` induces a singleton periodic
`(1, N, (-N, N) × (-1, 1), 0)`-LAZ sequence set `{toFinSeq x}`. -/
theorem isPeriodicLAZ_singleton_of_isCazac {N : ℕ} [NeZero N] {x : ZMod N → ℂ}
    (hx : ZMod.IsCazac x) :
    IsPeriodicLAZ ({toFinSeq x} : Finset (Fin N → ℂ)) 1 N 1 0 := by
  have hN : 0 < N := NeZero.pos N
  rw [isPeriodicLAZ_iff]
  refine ⟨Finset.card_singleton _, ?_, hN, le_rfl, one_pos, hN, ?_⟩
  · intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact isUnimodularSeq_toFinSeq_iff.mpr hx.isConstantAmplitude
  · rw [periodicMaxAF_le_iff]
    refine ⟨le_rfl, ?_, ?_⟩
    · intro a ha p hp hp0
      rw [Finset.mem_singleton.mp ha]
      rw [mem_lazRegion_iff] at hp
      have hp2 : p.2 = 0 := by omega
      have hp1 : p.1 ≠ 0 := fun h0 ↦ hp0 (Prod.ext h0 hp2)
      have habs : |p.1| < N := abs_lt.mpr ⟨hp.1, hp.2.1⟩
      have hmod : (p.1 : ZMod N) ≠ 0 := zmod_intCast_ne_zero_of_abs_lt hp1 habs
      rw [hp2, periodicAF_zero_doppler_eq_periodicAutoCorr,
        ZMod.isZeroAutoCorr_iff.mp hx.isZeroAutoCorr _ hmod, norm_zero]
    · intro a ha b hb hab
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
      exact absurd rfl hab

/-- The periodic maximum ambiguity magnitude of `{toFinSeq x}` over `(-N, N) × (-1, 1)` vanishes
for every CAZAC sequence `x`. -/
theorem periodicMaxAF_singleton_eq_zero_of_isCazac {N : ℕ} [NeZero N] {x : ZMod N → ℂ}
    (hx : ZMod.IsCazac x) :
    periodicMaxAF ({toFinSeq x} : Finset (Fin N → ℂ)) N 1 = 0 :=
  le_antisymm (isPeriodicLAZ_iff.mp (isPeriodicLAZ_singleton_of_isCazac hx)).2.2.2.2.2.2
    (periodicMaxAF_nonneg _ _ _)

/-- Every CAZAC sequence `x : ZMod N → ℂ` attains the periodic Ye bound
`periodicYeBound 1 N N 1 = 0` at zero Doppler. -/
theorem periodicMaxAF_singleton_eq_periodicYeBound_of_isCazac {N : ℕ} [NeZero N] {x : ZMod N → ℂ}
    (hx : ZMod.IsCazac x) :
    periodicMaxAF ({toFinSeq x} : Finset (Fin N → ℂ)) N 1 = periodicYeBound 1 N N 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hye : periodicYeBound 1 N N 1 = 0 := by
    rw [periodicYeBound_def]
    simp [hN]
  rw [periodicMaxAF_singleton_eq_zero_of_isCazac hx, hye]

/-- Every odd-prime Björck sequence forms a singleton periodic `(1, p, (-p, p) × (-1, 1), 0)`-LAZ
sequence set. -/
theorem isPeriodicLAZ_singleton_bjorckSeq (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    IsPeriodicLAZ ({toFinSeq (ZMod.bjorckSeq p)} : Finset (Fin p → ℂ)) 1 p 1 0 :=
  isPeriodicLAZ_singleton_of_isCazac (ZMod.isCazac_bjorckSeq p hp)

/-- **Welch zero-Doppler cross-correlation energy lower bound** for an arbitrary finite family of
sequences `x : ι → ZMod N → ℂ`, proved via Parseval's DFT identity and Cauchy--Schwarz. -/
theorem welchZeroDoppler_crossCorr_sumSq_ge {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (x : ι → ZMod N → ℂ) :
    (∑ i : ι, ∑ j : ZMod N, ‖x i j‖ ^ 2) ^ 2 ≤
      ∑ i : ι, ∑ j : ι, ∑ d : ZMod N, ‖ZMod.periodicCrossCorr (x i) (x j) d‖ ^ 2 := by
  have hpair : ∀ i j : ι,
      (N : ℝ) * ∑ d : ZMod N, ‖ZMod.periodicCrossCorr (x i) (x j) d‖ ^ 2 =
        ∑ k : ZMod N, ‖ZMod.dft (x i) k‖ ^ 2 * ‖ZMod.dft (x j) k‖ ^ 2 := by
    intro i j
    rw [← dft_parseval_energy_eq]
    simp_rw [ZMod.dft_periodicCrossCorr, norm_mul, norm_star, mul_pow]
    exact Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun _ ↦ rfl)
  have hrhs :
      (N : ℝ) * ∑ i : ι, ∑ j : ι, ∑ d : ZMod N, ‖ZMod.periodicCrossCorr (x i) (x j) d‖ ^ 2 =
        ∑ k : ZMod N, (∑ i : ι, ‖ZMod.dft (x i) k‖ ^ 2) ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ hpair i j]]
    calc
      ∑ i : ι, ∑ j : ι, ∑ k : ZMod N, ‖ZMod.dft (x i) k‖ ^ 2 * ‖ZMod.dft (x j) k‖ ^ 2
        = ∑ i : ι, ∑ k : ZMod N, ∑ j : ι, ‖ZMod.dft (x i) k‖ ^ 2 * ‖ZMod.dft (x j) k‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : ZMod N, ∑ i : ι, ∑ j : ι, ‖ZMod.dft (x i) k‖ ^ 2 * ‖ZMod.dft (x j) k‖ ^ 2 :=
          Finset.sum_comm
      _ = ∑ k : ZMod N, (∑ i : ι, ‖ZMod.dft (x i) k‖ ^ 2) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sq, Finset.sum_mul_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod N))
    (fun _ ↦ (1 : ℝ)) (fun k ↦ ∑ i : ι, ‖ZMod.dft (x i) k‖ ^ 2)
  have hcard : ∑ _k : ZMod N, (1 : ℝ) ^ 2 = (N : ℝ) := by
    simp
  rw [hcard] at hcs
  have hones : (∑ k : ZMod N, 1 * ∑ i : ι, ‖ZMod.dft (x i) k‖ ^ 2) =
      (N : ℝ) * ∑ i : ι, ∑ j : ZMod N, ‖x i j‖ ^ 2 := by
    simp_rw [one_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun i _ ↦ dft_parseval_energy_eq (x i), ← Finset.mul_sum]
  rw [hones, ← hrhs, mul_pow, ← mul_assoc, ← sq] at hcs
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos N))
  exact le_of_mul_le_mul_left hcs hN2

/-- Constant-amplitude specialization of `welchZeroDoppler_crossCorr_sumSq_ge`:
`(Fintype.card ι) ^ 2 * N ^ 2 ≤
  ∑ i, ∑ j, ∑ d, ‖PaperLib.ZMod.periodicCrossCorr (x i) (x j) d‖ ^ 2`. -/
theorem welchZeroDoppler_crossCorr_sumSq_ge_of_isConstantAmplitude {N : ℕ} [NeZero N]
    {ι : Type*} [Fintype ι] {x : ι → ZMod N → ℂ} (hx : ∀ i, ZMod.IsConstantAmplitude (x i)) :
    (Fintype.card ι : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤
      ∑ i : ι, ∑ j : ι, ∑ d : ZMod N, ‖ZMod.periodicCrossCorr (x i) (x j) d‖ ^ 2 := by
  have h := welchZeroDoppler_crossCorr_sumSq_ge x
  have hsum : ∑ i : ι, ∑ j : ZMod N, ‖x i j‖ ^ 2 = (Fintype.card ι : ℝ) * (N : ℝ) := by
    have hi : ∀ i : ι, ∑ j : ZMod N, ‖x i j‖ ^ 2 = (N : ℝ) := fun i ↦ by
      simp [(hx i).norm_eq_one]
    simp [hi]
  rwa [hsum, mul_pow] at h

/-- **Sarwate's CAZAC cross-correlation energy identity**: any two CAZAC sequences `x, y` on
`ZMod N` satisfy `∑ d, ‖PaperLib.ZMod.periodicCrossCorr x y d‖ ^ 2 = N ^ 2`. -/
theorem sarwate_cazac_crossCorr_sumSq_eq {N : ℕ} [NeZero N] {x y : ZMod N → ℂ}
    (hx : ZMod.IsCazac x) (hy : ZMod.IsCazac y) :
    ∑ d : ZMod N, ‖ZMod.periodicCrossCorr x y d‖ ^ 2 = (N : ℝ) ^ 2 := by
  have hparseval := dft_parseval_energy_eq (ZMod.periodicCrossCorr x y)
  have hspec_x := ZMod.isCazac_iff_isConstantAmplitude_and_norm_dft.mp hx
  have hspec_y := ZMod.isCazac_iff_isConstantAmplitude_and_norm_dft.mp hy
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hnorm_sq : ∀ {z : ZMod N → ℂ},
      ZMod.IsConstantAmplitude (fun k ↦ (Real.sqrt N : ℂ)⁻¹ * ZMod.dft z k) →
        ∀ k : ZMod N, ‖ZMod.dft z k‖ ^ 2 = (N : ℝ) := by
    intro z hz k
    have hk := hz.norm_eq_one k
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
      inv_mul_eq_one₀ hsqrt_pos.ne'] at hk
    rw [← hk, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hfx := hnorm_sq hspec_x.2
  have hfy := hnorm_sq hspec_y.2
  have hdft_sum : ∑ k : ZMod N, ‖ZMod.dft (ZMod.periodicCrossCorr x y) k‖ ^ 2 = (N : ℝ) ^ 3 := by
    have hterm : ∀ k : ZMod N, ‖ZMod.dft (ZMod.periodicCrossCorr x y) k‖ ^ 2 = (N : ℝ) ^ 2 := by
      intro k
      rw [ZMod.dft_periodicCrossCorr, norm_mul, norm_star, mul_pow, hfx (-k), hfy (-k), ← sq]
    simp only [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  rw [hdft_sum] at hparseval
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpow : (N : ℝ) * ∑ d : ZMod N, ‖ZMod.periodicCrossCorr x y d‖ ^ 2 =
    (N : ℝ) * (N : ℝ) ^ 2 := by
    linarith [show (N : ℝ) ^ 3 = (N : ℝ) * (N : ℝ) ^ 2 by ring]
  exact mul_left_cancel₀ hN hpow

end WelchAndSarwate

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

local instance instBridgeFactNatPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete length-`7` Björck bridge witness combining singleton periodic
`(1, 7, (-7, 7) × (-1, 1), 0)`-LAZ membership, Ye-bound saturation, Moyano ambiguity volume
conservation, DFT Parseval energy, and `periodicAF` volume conservation. -/
theorem bjorckSeven_bridge_witness :
    IsPeriodicLAZ ({toFinSeq (ZMod.bjorckSeq 7)} : Finset (Fin 7 → ℂ)) 1 7 1 0 ∧
      periodicMaxAF ({toFinSeq (ZMod.bjorckSeq 7)} : Finset (Fin 7 → ℂ)) 7 1 =
        periodicYeBound 1 7 7 1 ∧
      ∑ k : ZMod 7, ∑ ℓ : ZMod 7, ‖periodicAmbiguity (ZMod.bjorckSeq 7) k ℓ‖ ^ 2 = (7 : ℝ) ∧
      ∑ k : ZMod 7, ‖ZMod.dft (ZMod.bjorckSeq 7) k‖ ^ 2 = (7 : ℝ) ^ 2 ∧
      ∑ τ : Fin 7, ∑ v : Fin 7,
          ‖periodicAF (toFinSeq (ZMod.bjorckSeq 7)) (toFinSeq (ZMod.bjorckSeq 7))
            (τ.1 : ℤ) (v.1 : ℤ)‖ ^ 2 = (7 : ℝ) ^ 3 := by
  refine ⟨isPeriodicLAZ_singleton_bjorckSeq 7 (by decide),
    periodicMaxAF_singleton_eq_periodicYeBound_of_isCazac ZMod.isCazac_bjorckSeq_seven, ?_, ?_, ?_⟩
  · exact sum_norm_sq_periodicAmbiguity_of_isConstantAmplitude
      (ZMod.isConstantAmplitude_bjorckSeq 7)
  · have h := isUnimodularSeq_dftParseval_energy_simp (bjorckSeq_isUnimodularSeq_simp 7)
    rwa [toZModSeq_toFinSeq] at h
  · exact periodicAF_moyanoVolume_of_isUnimodularSeq (bjorckSeq_isUnimodularSeq_simp 7)

/-- Negative witness: the unimodular constant-one sequence `constOneSeq 4` does NOT form a
periodic `(1, 4, (-4, 4) × (-1, 1), 0)`-LAZ singleton. -/
theorem not_isPeriodicLAZ_constOneFour_zero :
    ¬ IsPeriodicLAZ ({constOneSeq 4} : Finset (Fin 4 → ℂ)) 1 4 1 0 := by
  intro hLAZ
  have hle := hLAZ.norm_periodicAF_self_le (Finset.mem_singleton_self _)
    (mem_lazRegion_iff (p := (1, 0)).mpr (by omega)) (by decide)
  have h4 : periodicAF (constOneSeq 4) (constOneSeq 4) 1 0 = 4 := by
    rw [← toFinSeq_const_one, periodicAF_zero_doppler_eq_periodicAutoCorr,
      ZMod.periodicAutoCorr_eq_sum]
    simp
  rw [h4] at hle
  norm_num at hle

end Witnesses

end InformationTheory.CazacGolaySiloInterop
