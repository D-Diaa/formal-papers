module

public import PaperLib.InformationTheory.Coding.Cazac.Basic
public import PaperLib.InformationTheory.Coding.Cazac.ZadoffChu
public import PaperLib.InformationTheory.Coding.ComplementaryCode.AperiodicCorrelation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Max

/-!
# Discrete Ambiguity Functions and Sidelobe Levels

For finite complex sequences on $\mathbb{Z}/N\mathbb{Z}$ (`ZMod N`) and $\{0, \dots, N - 1\}$
(`Fin N`), this module formalizes the discrete periodic and aperiodic ambiguity functions together
with aperiodic sidelobe metrics:

1. **Discrete periodic ambiguity function on `ZMod N`**:
   `PaperLib.InformationTheory.periodicAmbiguity`
   ($A_x(k, \ell) = \frac{1}{N} \sum_{j \in \mathbb{Z}/N\mathbb{Z}} x(j + k)\,\overline{x(j)}\,
   W_N^{j \ell}$), its zero-Doppler slice identity $A_x(k, 0) = \frac{1}{N}\theta_x(-k) =
   \frac{1}{N}\overline{\theta_x(k)}$, origin normalization $A_x(0, 0) = 1$ for constant-amplitude
   sequences, vanishing off-origin zero-Doppler slice $A_x(k, 0) = 0$ ($k \neq 0$) for CAZAC
   sequences, unit-modulus phase-rotation invariance, and discrete radar ambiguity volume
   conservation $\sum_{k, \ell \in \mathbb{Z}/N\mathbb{Z}} \lVert A_x(k, \ell) \rVert^2 = N$.
2. **Zero-padded extension, discrete aperiodic ambiguity, PSL, and ISL on `Fin N`**:
   `PaperLib.InformationTheory.zeroPad`, `PaperLib.InformationTheory.aperiodicAmbiguity`, the
   zero-frequency reduction `PaperLib.InformationTheory.aperiodicAmbiguity_zero_right` to
   `PaperLib.InformationTheory.aperiodicAutoCorr`, `PaperLib.InformationTheory.peakSidelobeLevel`
   (PSL), `PaperLib.InformationTheory.integratedSidelobeLevel` (ISL), symmetric shift-set
   characterizations over $\{-(N - 1), \dots, N - 1\} \setminus \{0\}$, unit-modulus
   phase-rotation invariance, constant-amplitude endpoint sidelobe identities at $\pm (N - 1)$,
   and exact evaluation on the length-$4$ biphase CAZAC sequence $(1, 1, 1, -1)$
   ($\mathrm{PSL} = 1/4$, $\mathrm{ISL} = 1/8$).

## Main declarations

* `PaperLib.InformationTheory.periodicAmbiguity`: discrete periodic ambiguity function on
  `ZMod N → ℂ`.
* `PaperLib.InformationTheory.periodicAmbiguity_zero_right`,
  `PaperLib.InformationTheory.periodicAmbiguity_zero_right_eq_star`,
  `PaperLib.InformationTheory.periodicAmbiguity_zero_zero`,
  `PaperLib.InformationTheory.periodicAmbiguity_zero_zero_of_isConstantAmplitude`,
  `PaperLib.InformationTheory.periodicAmbiguity_eq_zero_of_isCazac`: zero-Doppler and origin
  properties.
* `PaperLib.InformationTheory.norm_periodicAmbiguity_const_mul`,
  `PaperLib.InformationTheory.sum_norm_sq_periodicAmbiguity_of_isConstantAmplitude`:
  phase-equivalence invariance and periodic ambiguity volume conservation.
* `PaperLib.InformationTheory.zeroPad`, `PaperLib.InformationTheory.aperiodicAmbiguity`,
  `PaperLib.InformationTheory.aperiodicAutoCorr_eq_sum_zeroPad`,
  `PaperLib.InformationTheory.aperiodicAmbiguity_zero_right`,
  `PaperLib.InformationTheory.aperiodicAmbiguity_zero_zero`: zero-padded sequence extension and
  discrete aperiodic ambiguity function on `Fin N → ℂ`.
* `PaperLib.InformationTheory.peakSidelobeLevel`,
  `PaperLib.InformationTheory.integratedSidelobeLevel`,
  `PaperLib.InformationTheory.peakSidelobeLevel_eq_sup'_ne_zero`,
  `PaperLib.InformationTheory.integratedSidelobeLevel_eq_half_sum_ne_zero`,
  `PaperLib.InformationTheory.peakSidelobeLevel_const_mul`,
  `PaperLib.InformationTheory.integratedSidelobeLevel_const_mul`,
  `PaperLib.InformationTheory.norm_aperiodicAutoCorr_sub_one`,
  `PaperLib.InformationTheory.norm_aperiodicAutoCorr_neg_sub_one`,
  `PaperLib.InformationTheory.peakSidelobeLevel_biphaseFour`,
  `PaperLib.InformationTheory.integratedSidelobeLevel_biphaseFour`: PSL/ISL definitions, symmetric
  shift-set equivalences, phase invariance, endpoint sidelobe identities, and length-$4$ biphase
  witness.
-/

public section

open scoped BigOperators

namespace PaperLib.InformationTheory

/-! ### Private Complex Norm and Character Helpers -/

section PrivateHelpers

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  change z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma mul_star_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z * star z = 1 := by
  rw [mul_star_eq_ofReal_norm_sq, hz]
  simp

private lemma star_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    star (ZMod.stdAddChar (N := N) a) = ZMod.stdAddChar (N := N) (-a) := by
  have hnorm : ‖ZMod.stdAddChar (N := N) a‖ = 1 := (ZMod.stdAddChar (N := N)).norm_apply a
  have hne : ZMod.stdAddChar (N := N) a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  apply mul_left_cancel₀ hne
  rw [mul_star_eq_one_of_norm_eq_one hnorm, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one]

private lemma twiddle_val_mul_val {N : ℕ} [NeZero N] (j ℓ : ZMod N) :
    ZMod.twiddle N ((j.val : ℤ) * (ℓ.val : ℤ)) = ZMod.stdAddChar (N := N) (-(j * ℓ)) := by
  rw [ZMod.twiddle_def]
  congr 2
  push_cast
  simp

private lemma sum_stdAddChar_sub_mul {N : ℕ} [NeZero N] (j₁ j₂ : ZMod N) :
    ∑ ℓ : ZMod N, ZMod.stdAddChar (N := N) (-(j₁ * ℓ)) *
        star (ZMod.stdAddChar (N := N) (-(j₂ * ℓ))) =
      if j₁ = j₂ then (N : ℂ) else 0 := by
  have hterm : ∀ ℓ : ZMod N,
      ZMod.stdAddChar (N := N) (-(j₁ * ℓ)) * star (ZMod.stdAddChar (N := N) (-(j₂ * ℓ))) =
        ZMod.stdAddChar (N := N) ((j₂ - j₁) * ℓ) := by
    intro ℓ
    rw [star_stdAddChar, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hterm]
  split_ifs with h
  · subst h
    simp
  · exact AddChar.sum_eq_zero_of_ne_one
      (ZMod.isPrimitive_stdAddChar N (sub_ne_zero.mpr (Ne.symm h)))

end PrivateHelpers

/-! ### Discrete Periodic Ambiguity Function on `ZMod N` -/

section PeriodicAmbiguity

variable {N : ℕ} [NeZero N]

/-- Discrete periodic ambiguity function
$A_x(k, \ell) = \frac{1}{N} \sum_{j \in \mathbb{Z}/N\mathbb{Z}} x(j + k)\,\overline{x(j)}\,
e^{-2\pi i j \ell / N}$ of a complex sequence $x \colon \mathbb{Z}/N\mathbb{Z} \to \mathbb{C}$
at cyclic delay $k \in \mathbb{Z}/N\mathbb{Z}$ and cyclic Doppler shift
$\ell \in \mathbb{Z}/N\mathbb{Z}$. -/
noncomputable def periodicAmbiguity (x : ZMod N → ℂ) (k ℓ : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ *
    ∑ j : ZMod N, x (j + k) * star (x j) * ZMod.twiddle N ((j.val : ℤ) * (ℓ.val : ℤ))

/-- Function-level definitional formula for `PaperLib.InformationTheory.periodicAmbiguity`. -/
theorem periodicAmbiguity_def (x : ZMod N → ℂ) :
    periodicAmbiguity x = fun k ℓ : ZMod N ↦
      (N : ℂ)⁻¹ *
        ∑ j : ZMod N, x (j + k) * star (x j) * ZMod.twiddle N ((j.val : ℤ) * (ℓ.val : ℤ)) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.InformationTheory.periodicAmbiguity`. -/
@[simp, grind =]
theorem periodicAmbiguity_apply (x : ZMod N → ℂ) (k ℓ : ZMod N) :
    periodicAmbiguity x k ℓ =
      (N : ℂ)⁻¹ *
        ∑ j : ZMod N, x (j + k) * star (x j) * ZMod.twiddle N ((j.val : ℤ) * (ℓ.val : ℤ)) := by
  rfl

/-- Zero-Doppler slice of `PaperLib.InformationTheory.periodicAmbiguity`:
$A_x(k, 0) = \frac{1}{N} \theta_x(-k)$. -/
theorem periodicAmbiguity_zero_right (x : ZMod N → ℂ) (k : ZMod N) :
    periodicAmbiguity x k 0 = (N : ℂ)⁻¹ * ZMod.periodicAutoCorr x (-k) := by
  rw [periodicAmbiguity_apply, ZMod.periodicAutoCorr_eq_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun j ↦ ?_
  change x (j + k) * star (x j) * ZMod.twiddle N ((j.val : ℤ) * ((0 : ZMod N).val : ℤ)) =
    x (j + k) * star (x (j + k + -k))
  rw [add_neg_cancel_right]
  simp

/-- Zero-Doppler slice of `PaperLib.InformationTheory.periodicAmbiguity` in conjugate form:
$A_x(k, 0) = \frac{1}{N} \overline{\theta_x(k)}$. -/
theorem periodicAmbiguity_zero_right_eq_star (x : ZMod N → ℂ) (k : ZMod N) :
    periodicAmbiguity x k 0 = (N : ℂ)⁻¹ * star (ZMod.periodicAutoCorr x k) := by
  rw [periodicAmbiguity_zero_right, ZMod.periodicAutoCorr_neg]

/-- Origin value of `PaperLib.InformationTheory.periodicAmbiguity`:
$A_x(0, 0) = \frac{1}{N} \sum_{j \in \mathbb{Z}/N\mathbb{Z}} \lVert x(j) \rVert^2$. -/
theorem periodicAmbiguity_zero_zero (x : ZMod N → ℂ) :
    periodicAmbiguity x 0 0 = (N : ℂ)⁻¹ * ∑ j : ZMod N, ((‖x j‖ : ℝ) : ℂ) ^ 2 := by
  rw [periodicAmbiguity_zero_right, neg_zero, ZMod.periodicAutoCorr_zero]

/-- For a constant-amplitude sequence on `ZMod N`, the origin periodic ambiguity value equals
`1`. -/
theorem periodicAmbiguity_zero_zero_of_isConstantAmplitude {x : ZMod N → ℂ}
    (hx : ZMod.IsConstantAmplitude x) : periodicAmbiguity x 0 0 = 1 := by
  rw [periodicAmbiguity_zero_right, neg_zero, hx.periodicAutoCorr_zero]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  exact inv_mul_cancel₀ hN

/-- For a CAZAC sequence on `ZMod N`, the zero-Doppler periodic ambiguity vanishes at every
non-zero cyclic delay `k ≠ 0`. -/
theorem periodicAmbiguity_eq_zero_of_isCazac {x : ZMod N → ℂ} (hx : ZMod.IsCazac x)
    {k : ZMod N} (hk : k ≠ 0) : periodicAmbiguity x k 0 = 0 := by
  rw [periodicAmbiguity_zero_right,
    ZMod.isZeroAutoCorr_iff.mp hx.isZeroAutoCorr (-k) (neg_ne_zero.mpr hk), mul_zero]

/-- Multiplying a sequence by a unit-modulus scalar `c : ℂ` leaves its periodic ambiguity
function unchanged. -/
theorem periodicAmbiguity_const_mul {c : ℂ} (hc : ‖c‖ = 1) (x : ZMod N → ℂ) (k ℓ : ZMod N) :
    periodicAmbiguity (fun j ↦ c * x j) k ℓ = periodicAmbiguity x k ℓ := by
  have hc1 : c * star c = 1 := mul_star_eq_one_of_norm_eq_one hc
  rw [periodicAmbiguity_apply, periodicAmbiguity_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc (c * x (j + k)) * star (c * x j) * ZMod.twiddle N ((j.val : ℤ) * (ℓ.val : ℤ))
      = (c * star c) * (x (j + k) * star (x j) * ZMod.twiddle N ((j.val : ℤ) * (ℓ.val : ℤ))) := by
        rw [star_mul']
        ring
    _ = x (j + k) * star (x j) * ZMod.twiddle N ((j.val : ℤ) * (ℓ.val : ℤ)) := by
        rw [hc1, one_mul]

/-- Phase-rotation invariance of the periodic ambiguity modulus `‖periodicAmbiguity x k ℓ‖`. -/
theorem norm_periodicAmbiguity_const_mul {c : ℂ} (hc : ‖c‖ = 1) (x : ZMod N → ℂ)
    (k ℓ : ZMod N) :
    ‖periodicAmbiguity (fun j ↦ c * x j) k ℓ‖ = ‖periodicAmbiguity x k ℓ‖ := by
  rw [periodicAmbiguity_const_mul hc]

private lemma sum_norm_sq_periodicAmbiguity_slice {x : ZMod N → ℂ}
    (hx : ZMod.IsConstantAmplitude x) (k : ZMod N) :
    ∑ ℓ : ZMod N, ‖periodicAmbiguity x k ℓ‖ ^ 2 = 1 := by
  let f : ZMod N → ℂ := fun j ↦ x (j + k) * star (x j)
  have hf : ∀ j : ZMod N, f j * star (f j) = 1 := by
    intro j
    dsimp only [f]
    rw [star_mul', star_star]
    calc x (j + k) * star (x j) * (star (x (j + k)) * x j)
        = (x (j + k) * star (x (j + k))) * (x j * star (x j)) := by ring
      _ = 1 * 1 := by rw [hx.mul_star (j + k), hx.mul_star j]
      _ = 1 := one_mul 1
  have hcomplex : (∑ ℓ : ZMod N, ((‖periodicAmbiguity x k ℓ‖ : ℝ) : ℂ) ^ 2) = 1 := by
    simp_rw [← mul_star_eq_ofReal_norm_sq]
    simp_rw [periodicAmbiguity_apply, twiddle_val_mul_val]
    have hfold : (∑ ℓ : ZMod N,
        ((N : ℂ)⁻¹ *
          ∑ j : ZMod N, x (j + k) * star (x j) * ZMod.stdAddChar (N := N) (-(j * ℓ))) *
        star ((N : ℂ)⁻¹ *
          ∑ j : ZMod N, x (j + k) * star (x j) * ZMod.stdAddChar (N := N) (-(j * ℓ)))) =
        ∑ ℓ : ZMod N,
          ((N : ℂ)⁻¹ * ∑ j : ZMod N, f j * ZMod.stdAddChar (N := N) (-(j * ℓ))) *
            star ((N : ℂ)⁻¹ * ∑ j : ZMod N, f j * ZMod.stdAddChar (N := N) (-(j * ℓ))) := rfl
    rw [hfold]
    have hinv : star ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
      change starRingEnd ℂ ((N : ℂ)⁻¹) = (N : ℂ)⁻¹
      rw [map_inv₀, Complex.conj_natCast]
    have hterm : ∀ ℓ : ZMod N,
        ((N : ℂ)⁻¹ * ∑ j : ZMod N, f j * ZMod.stdAddChar (N := N) (-(j * ℓ))) *
          star ((N : ℂ)⁻¹ * ∑ j : ZMod N, f j * ZMod.stdAddChar (N := N) (-(j * ℓ))) =
        ((N : ℂ)⁻¹) ^ 2 * ∑ j₁ : ZMod N, ∑ j₂ : ZMod N,
          f j₁ * star (f j₂) *
            (ZMod.stdAddChar (N := N) (-(j₁ * ℓ)) *
              star (ZMod.stdAddChar (N := N) (-(j₂ * ℓ)))) := by
      intro ℓ
      rw [star_mul', hinv, star_sum]
      calc ((N : ℂ)⁻¹ * ∑ j : ZMod N, f j * ZMod.stdAddChar (N := N) (-(j * ℓ))) *
            ((N : ℂ)⁻¹ * ∑ j : ZMod N, star (f j * ZMod.stdAddChar (N := N) (-(j * ℓ))))
          = ((N : ℂ)⁻¹) ^ 2 *
              ((∑ j : ZMod N, f j * ZMod.stdAddChar (N := N) (-(j * ℓ))) *
                ∑ j : ZMod N, star (f j * ZMod.stdAddChar (N := N) (-(j * ℓ)))) := by ring
        _ = ((N : ℂ)⁻¹) ^ 2 * ∑ j₁ : ZMod N, ∑ j₂ : ZMod N,
              (f j₁ * ZMod.stdAddChar (N := N) (-(j₁ * ℓ))) *
                star (f j₂ * ZMod.stdAddChar (N := N) (-(j₂ * ℓ))) := by
            rw [Finset.sum_mul_sum]
        _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
            rw [star_mul']
            ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hswap :
        (∑ j₁ : ZMod N, ∑ ℓ : ZMod N, ∑ j₂ : ZMod N,
          f j₁ * star (f j₂) *
            (ZMod.stdAddChar (N := N) (-(j₁ * ℓ)) *
              star (ZMod.stdAddChar (N := N) (-(j₂ * ℓ))))) =
        ∑ j₁ : ZMod N, ∑ j₂ : ZMod N,
          f j₁ * star (f j₂) *
            ∑ ℓ : ZMod N,
              ZMod.stdAddChar (N := N) (-(j₁ * ℓ)) *
                star (ZMod.stdAddChar (N := N) (-(j₂ * ℓ))) := by
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [← Finset.mul_sum]
    rw [hswap]
    simp_rw [sum_stdAddChar_sub_mul]
    have hdiag : (∑ j₁ : ZMod N, ∑ j₂ : ZMod N,
        f j₁ * star (f j₂) * (if j₁ = j₂ then (N : ℂ) else 0)) = (N : ℂ) ^ 2 := by
      have h1 : ∀ j₁ : ZMod N,
          (∑ j₂ : ZMod N, f j₁ * star (f j₂) * (if j₁ = j₂ then (N : ℂ) else 0)) = (N : ℂ) := by
        intro j₁
        rw [Finset.sum_eq_single j₁]
        · rw [ite_eq_left rfl, hf j₁, one_mul]
        · intro j₂ _ hne
          rw [ite_eq_right (Ne.symm hne), mul_zero]
        · intro hj₁
          exact absurd (Finset.mem_univ j₁) hj₁
      simp_rw [h1]
      simp [sq]
    rw [hdiag]
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp
  have hre : (∑ ℓ : ZMod N, ((‖periodicAmbiguity x k ℓ‖ : ℝ) : ℂ) ^ 2).re = (1 : ℂ).re :=
    congrArg Complex.re hcomplex
  rw [Complex.re_sum] at hre
  simpa only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] using hre

/-- Periodic ambiguity volume conservation: for any constant-amplitude sequence on `ZMod N`,
$\sum_{k \in \mathbb{Z}/N\mathbb{Z}} \sum_{\ell \in \mathbb{Z}/N\mathbb{Z}}
\lVert A_x(k, \ell) \rVert^2 = N$. -/
theorem sum_norm_sq_periodicAmbiguity_of_isConstantAmplitude {x : ZMod N → ℂ}
    (hx : ZMod.IsConstantAmplitude x) :
    ∑ k : ZMod N, ∑ ℓ : ZMod N, ‖periodicAmbiguity x k ℓ‖ ^ 2 = (N : ℝ) := by
  simp_rw [sum_norm_sq_periodicAmbiguity_slice hx]
  simp

end PeriodicAmbiguity

/-! ### Zero-Padded Sequence Extension, Aperiodic Ambiguity, PSL, and ISL -/

section AperiodicAmbiguityAndSidelobes

/-- Zero-padded integer-indexed extension of a finite sequence `x : Fin N → ℂ`, equal to
`x j` for `0 ≤ j < N` and `0` outside `{0, ..., N - 1}`. -/
def zeroPad {N : ℕ} (x : Fin N → ℂ) (j : ℤ) : ℂ :=
  if h : 0 ≤ j ∧ j < (N : ℤ) then x ⟨j.toNat, by omega⟩ else 0

/-- Definitional formula for `PaperLib.InformationTheory.zeroPad`. -/
theorem zeroPad_def {N : ℕ} (x : Fin N → ℂ) (j : ℤ) :
    zeroPad x j = if h : 0 ≤ j ∧ j < (N : ℤ) then x ⟨j.toNat, by omega⟩ else 0 := by
  rfl

/-- Evaluation of `PaperLib.InformationTheory.zeroPad` on in-bounds integer indices `0 ≤ j < N`. -/
theorem zeroPad_of_lt {N : ℕ} (x : Fin N → ℂ) {j : ℤ} (hj0 : 0 ≤ j) (hjN : j < (N : ℤ)) :
    zeroPad x j = x ⟨j.toNat, by omega⟩ :=
  dite_eq_left ⟨hj0, hjN⟩

/-- Evaluation of `PaperLib.InformationTheory.zeroPad` on coerced finite indices `(j : ℤ)` for
`j : Fin N`. -/
@[simp]
theorem zeroPad_natCast {N : ℕ} (x : Fin N → ℂ) (j : Fin N) :
    zeroPad x (j : ℤ) = x j := by
  rw [zeroPad_of_lt x (Int.natCast_nonneg j.val) (Int.ofNat_lt.mpr j.isLt)]
  simp

/-- Vanishing of `PaperLib.InformationTheory.zeroPad` at negative integer indices `j < 0`. -/
theorem zeroPad_of_neg {N : ℕ} (x : Fin N → ℂ) {j : ℤ} (hj : j < 0) :
    zeroPad x j = 0 :=
  dite_eq_right (fun h ↦ by omega)

/-- Vanishing of `PaperLib.InformationTheory.zeroPad` at integer indices `N ≤ j`. -/
theorem zeroPad_of_ge {N : ℕ} (x : Fin N → ℂ) {j : ℤ} (hj : (N : ℤ) ≤ j) :
    zeroPad x j = 0 :=
  dite_eq_right (fun h ↦ by omega)

/-- Scalar multiplication commutes with `PaperLib.InformationTheory.zeroPad`. -/
theorem zeroPad_const_mul {N : ℕ} (c : ℂ) (x : Fin N → ℂ) (j : ℤ) :
    zeroPad (fun i ↦ c * x i) j = c * zeroPad x j := by
  by_cases hj : 0 ≤ j ∧ j < (N : ℤ)
  · rw [zeroPad_of_lt _ hj.1 hj.2, zeroPad_of_lt x hj.1 hj.2]
  · rw [zeroPad_def, zeroPad_def, dite_eq_right hj, dite_eq_right hj, mul_zero]

/-- Discrete aperiodic ambiguity function
$A_{\mathbf{x}}^{\mathrm{ap}}(k, \ell) = \sum_{j = 0}^{N - 1}
\tilde{x}(j + k)\,\overline{\tilde{x}(j)}\,e^{-2\pi i j \ell / N}$ of a finite complex sequence
$\mathbf{x} \in \mathbb{C}^N$ at integer delay $k \in \mathbb{Z}$ and integer frequency bin
$\ell \in \mathbb{Z}$. -/
noncomputable def aperiodicAmbiguity {N : ℕ} (x : Fin N → ℂ) (k ℓ : ℤ) : ℂ :=
  ∑ j : Fin N, zeroPad x ((j : ℤ) + k) * star (zeroPad x (j : ℤ)) *
    Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (ℓ : ℂ) / (N : ℂ))

/-- Function-level definitional formula for `PaperLib.InformationTheory.aperiodicAmbiguity`. -/
theorem aperiodicAmbiguity_def {N : ℕ} (x : Fin N → ℂ) :
    aperiodicAmbiguity x = fun k ℓ : ℤ ↦
      ∑ j : Fin N, zeroPad x ((j : ℤ) + k) * star (zeroPad x (j : ℤ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (ℓ : ℂ) / (N : ℂ)) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.InformationTheory.aperiodicAmbiguity`. -/
@[simp, grind =]
theorem aperiodicAmbiguity_apply {N : ℕ} (x : Fin N → ℂ) (k ℓ : ℤ) :
    aperiodicAmbiguity x k ℓ =
      ∑ j : Fin N, zeroPad x ((j : ℤ) + k) * star (zeroPad x (j : ℤ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (ℓ : ℂ) / (N : ℂ)) := by
  rfl

/-- Expression of `PaperLib.InformationTheory.aperiodicAutoCorr` as a sum over `Fin N` using
`PaperLib.InformationTheory.zeroPad`. -/
theorem aperiodicAutoCorr_eq_sum_zeroPad {N : ℕ} (x : Fin N → ℂ) (k : ℤ) :
    aperiodicAutoCorr x k =
      ∑ j : Fin N, zeroPad x ((j : ℤ) + k) * star (zeroPad x (j : ℤ)) := by
  rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_sum_diffPairs, Finset.sum_filter,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zeroPad_natCast]
  by_cases hj : 0 ≤ (j : ℤ) + k ∧ (j : ℤ) + k < (N : ℤ)
  · let i₀ : Fin N := ⟨((j : ℤ) + k).toNat, by omega⟩
    rw [zeroPad_of_lt x hj.1 hj.2, Finset.sum_eq_single i₀]
    · have heq : (i₀ : ℤ) - (j : ℤ) = k := by
        dsimp only [i₀]
        omega
      rw [ite_eq_left heq]
    · intro i _ hne
      have hne' : (i : ℤ) - (j : ℤ) ≠ k := by
        intro heq
        apply hne
        ext
        dsimp only [i₀]
        omega
      rw [ite_eq_right hne']
    · intro hi₀
      exact absurd (Finset.mem_univ i₀) hi₀
  · rw [zeroPad_def, dite_eq_right hj, zero_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp only
    have hi0 : 0 ≤ (i : ℤ) := Int.natCast_nonneg i.val
    have hiN : (i : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr i.isLt
    exact ite_eq_right (fun heq ↦ hj ⟨by omega, by omega⟩)

/-- Zero-frequency slice of `PaperLib.InformationTheory.aperiodicAmbiguity` equals
`PaperLib.InformationTheory.aperiodicAutoCorr`. -/
theorem aperiodicAmbiguity_zero_right {N : ℕ} (x : Fin N → ℂ) (k : ℤ) :
    aperiodicAmbiguity x k 0 = aperiodicAutoCorr x k := by
  rw [aperiodicAmbiguity_apply, aperiodicAutoCorr_eq_sum_zeroPad]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Origin value of `PaperLib.InformationTheory.aperiodicAmbiguity` equals the total $\ell^2$
sequence energy $\sum_{j = 0}^{N - 1} \lVert x_j \rVert^2$. -/
theorem aperiodicAmbiguity_zero_zero {N : ℕ} (x : Fin N → ℂ) :
    aperiodicAmbiguity x 0 0 = ∑ j : Fin N, ((‖x j‖ : ℝ) : ℂ) ^ 2 := by
  rw [aperiodicAmbiguity_zero_right, aperiodicAutoCorr_zero]

/-- Peak Sidelobe Level (PSL) of a finite complex sequence `x : Fin N → ℂ`, defined for `1 < N` as
$\lVert \mathcal{C}_{\mathbf{x}}(0) \rVert^{-1} \max_{1 \le k \le N - 1}
\lVert \mathcal{C}_{\mathbf{x}}(k) \rVert$ and `0` for `N ≤ 1`. -/
noncomputable def peakSidelobeLevel {N : ℕ} (x : Fin N → ℂ) : ℝ :=
  if h : 1 < N then
    (‖aperiodicAutoCorr x 0‖)⁻¹ *
      (Finset.Icc (1 : ℤ) ((N : ℤ) - 1)).sup'
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun k ↦ ‖aperiodicAutoCorr x k‖)
  else 0

/-- Definitional formula for `PaperLib.InformationTheory.peakSidelobeLevel`. -/
theorem peakSidelobeLevel_def {N : ℕ} (x : Fin N → ℂ) :
    peakSidelobeLevel x =
      if h : 1 < N then
        (‖aperiodicAutoCorr x 0‖)⁻¹ *
          (Finset.Icc (1 : ℤ) ((N : ℤ) - 1)).sup'
            ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
            (fun k ↦ ‖aperiodicAutoCorr x k‖)
      else 0 := by
  rfl

/-- Integrated Sidelobe Level (ISL) of a finite complex sequence `x : Fin N → ℂ`, defined as
$\lVert \mathcal{C}_{\mathbf{x}}(0) \rVert^{-2} \sum_{k = 1}^{N - 1}
\lVert \mathcal{C}_{\mathbf{x}}(k) \rVert^2$. -/
noncomputable def integratedSidelobeLevel {N : ℕ} (x : Fin N → ℂ) : ℝ :=
  (‖aperiodicAutoCorr x 0‖ ^ 2)⁻¹ *
    ∑ k ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), ‖aperiodicAutoCorr x k‖ ^ 2

/-- Definitional formula for `PaperLib.InformationTheory.integratedSidelobeLevel`. -/
theorem integratedSidelobeLevel_def {N : ℕ} (x : Fin N → ℂ) :
    integratedSidelobeLevel x =
      (‖aperiodicAutoCorr x 0‖ ^ 2)⁻¹ *
        ∑ k ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), ‖aperiodicAutoCorr x k‖ ^ 2 := by
  rfl

/-- Non-negativity of `PaperLib.InformationTheory.peakSidelobeLevel`. -/
theorem peakSidelobeLevel_nonneg {N : ℕ} (x : Fin N → ℂ) : 0 ≤ peakSidelobeLevel x := by
  rw [peakSidelobeLevel_def]
  split_ifs with h
  · refine mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ?_
    exact Finset.le_sup'_of_le _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (norm_nonneg _)
  · exact le_rfl

/-- Non-negativity of `PaperLib.InformationTheory.integratedSidelobeLevel`. -/
theorem integratedSidelobeLevel_nonneg {N : ℕ} (x : Fin N → ℂ) :
    0 ≤ integratedSidelobeLevel x := by
  rw [integratedSidelobeLevel_def]
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Equivalence of `PaperLib.InformationTheory.peakSidelobeLevel` with the symmetric non-zero lag
maximum over `[-(N - 1), N - 1] \ {0}` for `1 < N`. -/
theorem peakSidelobeLevel_eq_sup'_ne_zero {N : ℕ} (hN : 1 < N) (x : Fin N → ℂ) :
    peakSidelobeLevel x =
      (‖aperiodicAutoCorr x 0‖)⁻¹ *
        ((Finset.Icc (-(N - 1 : ℤ)) ((N : ℤ) - 1)).erase 0).sup'
          ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
          (fun k ↦ ‖aperiodicAutoCorr x k‖) := by
  rw [peakSidelobeLevel_def, dite_eq_left hN]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    refine Finset.le_sup' (fun m ↦ ‖aperiodicAutoCorr x m‖) ?_
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_Icc] at hk
    rcases lt_trichotomy k 0 with hneg | rfl | hpos
    · have hsym : ‖aperiodicAutoCorr x k‖ = ‖aperiodicAutoCorr x (-k)‖ := by
        have h := aperiodicAutoCorr_neg x (-k)
        rw [neg_neg] at h
        rw [h, norm_star]
      rw [hsym]
      exact Finset.le_sup' (fun m ↦ ‖aperiodicAutoCorr x m‖)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · exact absurd rfl hk.1
    · exact Finset.le_sup' (fun m ↦ ‖aperiodicAutoCorr x m‖)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Equivalence of `PaperLib.InformationTheory.integratedSidelobeLevel` with half the symmetric
non-zero lag energy sum over `[-(N - 1), N - 1] \ {0}`. -/
theorem integratedSidelobeLevel_eq_half_sum_ne_zero {N : ℕ} (x : Fin N → ℂ) :
    integratedSidelobeLevel x =
      (2 : ℝ)⁻¹ * (‖aperiodicAutoCorr x 0‖ ^ 2)⁻¹ *
        ∑ k ∈ (Finset.Icc (-(N - 1 : ℤ)) ((N : ℤ) - 1)).erase 0,
          ‖aperiodicAutoCorr x k‖ ^ 2 := by
  have hdisj : Disjoint (Finset.Icc (-(N - 1 : ℤ)) (-1))
      (Finset.Icc (1 : ℤ) ((N : ℤ) - 1)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  have hunion : (Finset.Icc (-(N - 1 : ℤ)) ((N : ℤ) - 1)).erase 0 =
      Finset.Icc (-(N - 1 : ℤ)) (-1) ∪ Finset.Icc (1 : ℤ) ((N : ℤ) - 1) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
    omega
  have hnegSum : (∑ k ∈ Finset.Icc (-(N - 1 : ℤ)) (-1), ‖aperiodicAutoCorr x k‖ ^ 2) =
      ∑ k ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), ‖aperiodicAutoCorr x k‖ ^ 2 := by
    refine Finset.sum_bij (fun k _ ↦ -k)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ _ k₂ _ h12 ↦ by omega)
      (fun k hk ↦ ⟨-k, by simp only [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
      (fun k _ ↦ by
        have h := aperiodicAutoCorr_neg x (-k)
        rw [neg_neg] at h
        rw [h, norm_star])
  rw [integratedSidelobeLevel_def, hunion, Finset.sum_union hdisj, hnegSum]
  ring

/-- Multiplying a finite sequence by a unit-modulus scalar `c : ℂ` leaves its aperiodic
ambiguity function unchanged. -/
theorem aperiodicAmbiguity_const_mul {N : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (x : Fin N → ℂ)
    (k ℓ : ℤ) :
    aperiodicAmbiguity (fun j ↦ c * x j) k ℓ = aperiodicAmbiguity x k ℓ := by
  have hc1 : c * star c = 1 := mul_star_eq_one_of_norm_eq_one hc
  rw [aperiodicAmbiguity_apply, aperiodicAmbiguity_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zeroPad_const_mul, zeroPad_const_mul]
  calc (c * zeroPad x ((j : ℤ) + k)) * star (c * zeroPad x (j : ℤ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (ℓ : ℂ) / (N : ℂ))
      = (c * star c) * (zeroPad x ((j : ℤ) + k) * star (zeroPad x (j : ℤ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (ℓ : ℂ) / (N : ℂ))) := by
        rw [star_mul']
        ring
    _ = zeroPad x ((j : ℤ) + k) * star (zeroPad x (j : ℤ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (ℓ : ℂ) / (N : ℂ)) := by
        rw [hc1, one_mul]

/-- Phase-rotation invariance of the aperiodic ambiguity modulus
`‖aperiodicAmbiguity x k ℓ‖`. -/
theorem norm_aperiodicAmbiguity_const_mul {N : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (x : Fin N → ℂ)
    (k ℓ : ℤ) :
    ‖aperiodicAmbiguity (fun j ↦ c * x j) k ℓ‖ = ‖aperiodicAmbiguity x k ℓ‖ := by
  rw [aperiodicAmbiguity_const_mul hc]

/-- Multiplying a finite sequence by a unit-modulus scalar `c : ℂ` leaves its aperiodic
autocorrelation unchanged. -/
theorem aperiodicAutoCorr_const_mul {N : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (x : Fin N → ℂ)
    (k : ℤ) :
    aperiodicAutoCorr (fun j ↦ c * x j) k = aperiodicAutoCorr x k := by
  rw [← aperiodicAmbiguity_zero_right, aperiodicAmbiguity_const_mul hc,
    aperiodicAmbiguity_zero_right]

/-- Phase-rotation invariance of the aperiodic autocorrelation modulus
`‖aperiodicAutoCorr x k‖`. -/
theorem norm_aperiodicAutoCorr_const_mul {N : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (x : Fin N → ℂ)
    (k : ℤ) :
    ‖aperiodicAutoCorr (fun j ↦ c * x j) k‖ = ‖aperiodicAutoCorr x k‖ := by
  rw [aperiodicAutoCorr_const_mul hc]

/-- Phase-rotation invariance of `PaperLib.InformationTheory.peakSidelobeLevel`. -/
theorem peakSidelobeLevel_const_mul {N : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (x : Fin N → ℂ) :
    peakSidelobeLevel (fun j ↦ c * x j) = peakSidelobeLevel x := by
  simp only [peakSidelobeLevel_def, norm_aperiodicAutoCorr_const_mul hc]

/-- Phase-rotation invariance of `PaperLib.InformationTheory.integratedSidelobeLevel`. -/
theorem integratedSidelobeLevel_const_mul {N : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (x : Fin N → ℂ) :
    integratedSidelobeLevel (fun j ↦ c * x j) = integratedSidelobeLevel x := by
  simp only [integratedSidelobeLevel_def, norm_aperiodicAutoCorr_const_mul hc]

/-- Explicit value of `PaperLib.InformationTheory.aperiodicAutoCorr` at maximum positive shift
`N - 1` for `0 < N`. -/
theorem aperiodicAutoCorr_sub_one {N : ℕ} (hN : 0 < N) (x : Fin N → ℂ) :
    aperiodicAutoCorr x ((N : ℤ) - 1) = x ⟨N - 1, by omega⟩ * star (x ⟨0, hN⟩) := by
  rw [aperiodicAutoCorr_eq_sum_zeroPad, Finset.sum_eq_single ⟨0, hN⟩]
  · have hj0 : 0 ≤ ((⟨0, hN⟩ : Fin N) : ℤ) + ((N : ℤ) - 1) := by
      change 0 ≤ (0 : ℤ) + ((N : ℤ) - 1)
      omega
    have hjN : ((⟨0, hN⟩ : Fin N) : ℤ) + ((N : ℤ) - 1) < (N : ℤ) := by
      change (0 : ℤ) + ((N : ℤ) - 1) < (N : ℤ)
      omega
    rw [zeroPad_of_lt x hj0 hjN, zeroPad_natCast]
    have hidx : (⟨(((⟨0, hN⟩ : Fin N) : ℤ) + ((N : ℤ) - 1)).toNat, by omega⟩ : Fin N) =
        ⟨N - 1, by omega⟩ := by
      ext
      change ((0 : ℤ) + ((N : ℤ) - 1)).toNat = N - 1
      omega
    rw [hidx]
  · intro j _ hne
    have hjval : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h0 ↦ hne (Fin.ext h0))
    have hge : (N : ℤ) ≤ (j : ℤ) + ((N : ℤ) - 1) := by omega
    rw [zeroPad_of_ge x hge, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ (⟨0, hN⟩ : Fin N)) hmem

/-- Constant-amplitude endpoint sidelobe identity at shift `N - 1`:
`‖aperiodicAutoCorr x (N - 1)‖ = 1` whenever `0 < N` and `∀ j : Fin N, ‖x j‖ = 1`. -/
theorem norm_aperiodicAutoCorr_sub_one {N : ℕ} (hN : 0 < N) {x : Fin N → ℂ}
    (hx : ∀ j : Fin N, ‖x j‖ = 1) :
    ‖aperiodicAutoCorr x ((N : ℤ) - 1)‖ = 1 := by
  rw [aperiodicAutoCorr_sub_one hN x, norm_mul, norm_star, hx ⟨N - 1, by omega⟩, hx ⟨0, hN⟩,
    one_mul]

/-- Constant-amplitude endpoint sidelobe identity at shift `-(N - 1)`:
`‖aperiodicAutoCorr x (-(N - 1))‖ = 1` whenever `0 < N` and `∀ j : Fin N, ‖x j‖ = 1`. -/
theorem norm_aperiodicAutoCorr_neg_sub_one {N : ℕ} (hN : 0 < N) {x : Fin N → ℂ}
    (hx : ∀ j : Fin N, ‖x j‖ = 1) :
    ‖aperiodicAutoCorr x (-((N : ℤ) - 1))‖ = 1 := by
  rw [aperiodicAutoCorr_neg, norm_star, norm_aperiodicAutoCorr_sub_one hN hx]

private lemma aperiodicAutoCorr_biphaseFour_zero :
    aperiodicAutoCorr (![1, 1, 1, -1] : Fin 4 → ℂ) 0 = 4 := by
  rw [aperiodicAutoCorr_zero, Fin.sum_univ_four]
  norm_num

private lemma aperiodicAutoCorr_biphaseFour_one :
    aperiodicAutoCorr (![1, 1, 1, -1] : Fin 4 → ℂ) 1 = 1 := by
  rw [aperiodicAutoCorr_eq_sum_zeroPad, Fin.sum_univ_four]
  simp only [zeroPad_natCast]
  rw [zeroPad_of_lt _ (by norm_num) (by norm_num),
    zeroPad_of_lt _ (by norm_num) (by norm_num),
    zeroPad_of_lt _ (by norm_num) (by norm_num),
    zeroPad_of_ge _ (by norm_num)]
  norm_num

private lemma aperiodicAutoCorr_biphaseFour_two :
    aperiodicAutoCorr (![1, 1, 1, -1] : Fin 4 → ℂ) 2 = 0 := by
  rw [aperiodicAutoCorr_eq_sum_zeroPad, Fin.sum_univ_four]
  simp only [zeroPad_natCast]
  rw [zeroPad_of_lt _ (by norm_num) (by norm_num),
    zeroPad_of_lt _ (by norm_num) (by norm_num),
    zeroPad_of_ge _ (by norm_num),
    zeroPad_of_ge _ (by norm_num)]
  norm_num

private lemma aperiodicAutoCorr_biphaseFour_three :
    aperiodicAutoCorr (![1, 1, 1, -1] : Fin 4 → ℂ) 3 = -1 := by
  rw [aperiodicAutoCorr_eq_sum_zeroPad, Fin.sum_univ_four]
  simp only [zeroPad_natCast]
  rw [zeroPad_of_lt _ (by norm_num) (by norm_num),
    zeroPad_of_ge _ (by norm_num),
    zeroPad_of_ge _ (by norm_num),
    zeroPad_of_ge _ (by norm_num)]
  norm_num

/-- Peak Sidelobe Level of the length-`4` biphase sequence `(1, 1, 1, -1)` equals `1 / 4`. -/
theorem peakSidelobeLevel_biphaseFour :
    peakSidelobeLevel (![1, 1, 1, -1] : Fin 4 → ℂ) = 1 / 4 := by
  rw [peakSidelobeLevel_def, dite_eq_left (by decide : 1 < 4)]
  have hIcc : Finset.Icc (1 : ℤ) ((4 : ℕ) - 1) = {1, 2, 3} := by decide
  have h12 : (1 : ℤ) ∉ ({2, 3} : Finset ℤ) := by decide
  have h23 : (2 : ℤ) ∉ ({3} : Finset ℤ) := by decide
  simp_rw [hIcc]
  rw [Finset.sup'_insert (H := ⟨2, by simp⟩), Finset.sup'_insert (H := ⟨3, by simp⟩),
    Finset.sup'_singleton]
  rw [aperiodicAutoCorr_biphaseFour_zero, aperiodicAutoCorr_biphaseFour_one,
    aperiodicAutoCorr_biphaseFour_two, aperiodicAutoCorr_biphaseFour_three]
  norm_num

/-- Integrated Sidelobe Level of the length-`4` biphase sequence `(1, 1, 1, -1)` equals `1 / 8`. -/
theorem integratedSidelobeLevel_biphaseFour :
    integratedSidelobeLevel (![1, 1, 1, -1] : Fin 4 → ℂ) = 1 / 8 := by
  rw [integratedSidelobeLevel_def]
  have hIcc : Finset.Icc (1 : ℤ) ((4 : ℕ) - 1) = {1, 2, 3} := by decide
  have h12 : (1 : ℤ) ∉ ({2, 3} : Finset ℤ) := by decide
  have h23 : (2 : ℤ) ∉ ({3} : Finset ℤ) := by decide
  rw [hIcc, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
  rw [aperiodicAutoCorr_biphaseFour_zero, aperiodicAutoCorr_biphaseFour_one,
    aperiodicAutoCorr_biphaseFour_two, aperiodicAutoCorr_biphaseFour_three]
  norm_num

end AperiodicAmbiguityAndSidelobes

end PaperLib.InformationTheory
