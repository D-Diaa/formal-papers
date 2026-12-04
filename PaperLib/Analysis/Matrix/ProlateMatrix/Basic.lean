module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.SpecialFunctions.Sinc

/-!
# Prolate Matrices: Centered Indexing, Fourier Kernel, Symmetries, and Positive Definiteness

This module develops the foundational definitions, integral representations, algebraic
symmetries, and strict positive definiteness of discrete prolate matrices $\mathbb{P}_J(\alpha)$
and alternating prolate matrices $\mathbb{P}_{d,J}(\alpha)$ on centered integer indices
$\{-J, \dots, J\}$.

## Main declarations

* `PaperLib.Equiv.intCenteredVal`, `PaperLib.Equiv.intCentered`: centered integer indexing
  $\mathrm{Fin}(2J + 1) \simeq \{-J, \dots, J\}$ and its reversal symmetry.
* `PaperLib.MeasureTheory.circleFourierMode`,
  `PaperLib.MeasureTheory.integral_circleFourierMode_mul_star`: normalized circle Fourier modes
  $\phi_m(\theta) = (2\pi)^{-1/2} e^{i m \theta}$, their analyticity, and $L^2((-\pi, \pi))$
  orthonormality.
* `PaperLib.Matrix.prolateEntry`, `PaperLib.Matrix.prolate`, `PaperLib.Matrix.signDiag`,
  `PaperLib.Matrix.altProlate`: prolate kernel entries $(\alpha/\pi)\,\mathrm{sinc}((m - n)\alpha)$,
  prolate matrices $\mathbb{P}_J(\alpha)$, sign-alternating diagonal involution $D_J$, and
  alternating prolate matrices $\mathbb{P}_{d,J}(\alpha) = D_J \mathbb{P}_J(\alpha) D_J$.
* `PaperLib.Matrix.prolateEntry_eq_ite`, `PaperLib.Matrix.prolateEntry_eq_integral`,
  `PaperLib.Matrix.altProlate_eq_integral`, `PaperLib.Matrix.prolate_zero`,
  `PaperLib.Matrix.prolate_pi`, `PaperLib.Matrix.isHermitian_prolate`,
  `PaperLib.Matrix.isHermitian_altProlate`, `PaperLib.Matrix.trace_prolate`,
  `PaperLib.Matrix.prolate_add_signDiag_prolate_pi_sub`,
  `PaperLib.Matrix.altProlate_add_prolate_pi_sub`: integral representations, special values, trace
  formulas, and reflection identities.
* `PaperLib.Matrix.dotProduct_mulVec_prolate`, `PaperLib.Matrix.dotProduct_mulVec_prolate_pi`,
  `PaperLib.Matrix.posDef_prolate`, `PaperLib.Matrix.posDef_one_sub_prolate`,
  `PaperLib.Matrix.posDef_altProlate`, `PaperLib.Matrix.posDef_one_sub_altProlate`: quadratic form
  Fourier-energy identities and strict positive definiteness of $\mathbb{P}_J(\alpha)$,
  $\mathbb{P}_{d,J}(\alpha)$ for $\alpha > 0$ and of $I - \mathbb{P}_J(\alpha)$,
  $I - \mathbb{P}_{d,J}(\alpha)$ for $\alpha < \pi$ (hence all four for $0 < \alpha < \pi$).
* `PaperLib.Matrix.prolate_zero_dim_apply`, `PaperLib.Matrix.posDef_prolate_zero_dim`,
  `PaperLib.Matrix.prolate_pi_div_two_one_apply`, `PaperLib.Matrix.det_prolate_pi_div_two_one`,
  `PaperLib.Matrix.posDef_prolate_pi_div_two_one`,
  `PaperLib.Matrix.posDef_one_sub_prolate_pi_div_two_one`,
  `PaperLib.Matrix.not_posDef_prolate_zero`, `PaperLib.Matrix.not_posDef_one_sub_prolate_pi`,
  `PaperLib.Matrix.prolate_pi_div_two_one_ne_prolate_pi_one`: explicit low-dimensional evaluations
  and boundary-sharpness results.
* `PaperLib.Matrix.slepianTridiag`, `PaperLib.Matrix.isHermitian_slepianTridiag`,
  `PaperLib.Matrix.slepianTridiag_mul_prolate`,
  `PaperLib.Matrix.eq_zero_of_slepianTridiag_mulVec_of_zero_head`,
  `PaperLib.Matrix.slepianTridiag_eigenvector_endpoints_ne_zero`,
  `PaperLib.Matrix.slepianTridiag_eigenvector_parity`: Slepian's commuting unreduced symmetric
  tridiagonal matrix, commutation via Sturm--Liouville Lagrange identity, endpoint nonvanishing,
  and definite parity of eigenvectors.

## References

* D. Slepian, *Prolate Spheroidal Wave Functions, Fourier Analysis, and Uncertainty--V: The
  Discrete Case*, Bell System Technical Journal 57 (1978), 1371--1430,
  doi:10.1002/j.1538-7305.1978.tb02104.x.
* F. A. Grünbaum, *Eigenvectors of a Toeplitz Matrix: Discrete Version of the Prolate Spheroidal
  Wave Functions*, SIAM Journal on Algebraic Discrete Methods 2 (1981), 136--141,
  doi:10.1137/0602017.
* J. M. Varah, *The prolate matrix*, Linear Algebra and its Applications 187 (1993), 269--278,
  doi:10.1016/0024-3795(93)90142-b.
-/

public section

open Complex Matrix MeasureTheory Set
open scoped Interval Matrix Topology

/-! ### Centered integer indexing -/

namespace PaperLib.Equiv

/-- Centered integer coordinate `(i : ℤ) - J` corresponding to `i : Fin (2 * J + 1)`. -/
def intCenteredVal (J : ℕ) (i : Fin (2 * J + 1)) : ℤ :=
  (i : ℤ) - J

/-- Definitional unfolding of `PaperLib.Equiv.intCenteredVal`. -/
theorem intCenteredVal_def (J : ℕ) (i : Fin (2 * J + 1)) :
    intCenteredVal J i = (i : ℤ) - J := by rfl

/-- The centered coordinate `intCenteredVal J i` lies in `[-(J : ℤ), J]`. -/
theorem intCenteredVal_mem_Icc (J : ℕ) (i : Fin (2 * J + 1)) :
    intCenteredVal J i ∈ Set.Icc (-(J : ℤ)) J := by
  have hi : (i : ℕ) < 2 * J + 1 := i.isLt
  rw [intCenteredVal_def, Set.mem_Icc]
  omega

/-- Lower bound `-(J : ℤ) ≤ intCenteredVal J i`. -/
@[simp]
theorem neg_le_intCenteredVal (J : ℕ) (i : Fin (2 * J + 1)) :
    -(J : ℤ) ≤ intCenteredVal J i :=
  (intCenteredVal_mem_Icc J i).1

/-- Upper bound `intCenteredVal J i ≤ J`. -/
@[simp]
theorem intCenteredVal_le (J : ℕ) (i : Fin (2 * J + 1)) :
    intCenteredVal J i ≤ J :=
  (intCenteredVal_mem_Icc J i).2

/-- Reversal symmetry `intCenteredVal J i.rev = -intCenteredVal J i`. -/
@[simp, grind =]
theorem intCenteredVal_rev (J : ℕ) (i : Fin (2 * J + 1)) :
    intCenteredVal J i.rev = -intCenteredVal J i := by
  have hi : (i : ℕ) ≤ 2 * J := Nat.lt_succ_iff.mp i.isLt
  rw [intCenteredVal_def, intCenteredVal_def, Fin.val_rev]
  omega

/-- For `J = 0`, the unique centered index evaluates to `0`. -/
@[simp, grind =]
theorem intCenteredVal_zero (i : Fin 1) : intCenteredVal 0 i = 0 := by
  have hi : i = 0 := Subsingleton.elim i 0
  simp [hi, intCenteredVal_def]

/-- Differences of centered coordinates match differences of standard `Fin` indices. -/
theorem intCenteredVal_sub_intCenteredVal (J : ℕ) (i j : Fin (2 * J + 1)) :
    intCenteredVal J i - intCenteredVal J j = (i : ℤ) - (j : ℤ) := by
  rw [intCenteredVal_def, intCenteredVal_def]
  ring

/-- `PaperLib.Equiv.intCenteredVal J` is injective. -/
theorem intCenteredVal_injective (J : ℕ) : Function.Injective (intCenteredVal J) := by
  intro i j hij
  rw [intCenteredVal_def, intCenteredVal_def] at hij
  exact Fin.ext (by omega)

/-- Equivalence between `Fin (2 * J + 1)` and the centered integer interval `[-(J : ℤ), J]`. -/
def intCentered (J : ℕ) : Fin (2 * J + 1) ≃ Set.Icc (-(J : ℤ)) J where
  toFun i := ⟨intCenteredVal J i, intCenteredVal_mem_Icc J i⟩
  invFun m := ⟨(m.1 + J).toNat, by
    have hm := m.2
    rw [Set.mem_Icc] at hm
    omega⟩
  left_inv i := by
    ext
    simp only [intCenteredVal_def]
    omega
  right_inv m := by
    ext
    have hm := m.2
    rw [Set.mem_Icc] at hm
    simp only [intCenteredVal_def]
    omega

/-- Definitional formula for `PaperLib.Equiv.intCentered`. -/
theorem intCentered_def (J : ℕ) (i : Fin (2 * J + 1)) :
    intCentered J i = ⟨intCenteredVal J i, intCenteredVal_mem_Icc J i⟩ := by rfl

/-- Integer value of `PaperLib.Equiv.intCentered J i`. -/
@[simp, grind =]
theorem coe_intCentered (J : ℕ) (i : Fin (2 * J + 1)) :
    (intCentered J i : ℤ) = intCenteredVal J i := by rfl

/-- Integer index of `(PaperLib.Equiv.intCentered J).symm m`. -/
@[simp, grind =]
theorem val_intCentered_symm (J : ℕ) (m : Set.Icc (-(J : ℤ)) J) :
    (((intCentered J).symm m : Fin (2 * J + 1)) : ℤ) = (m : ℤ) + J := by
  have hm := m.2
  rw [Set.mem_Icc] at hm
  simp only [intCentered, _root_.Equiv.coe_fn_symm_mk]
  omega

end PaperLib.Equiv

/-! ### Normalized circle Fourier modes -/

namespace PaperLib.MeasureTheory

/-- Normalized circle Fourier mode `φ_m(θ) = (2 * π) ^ (-1/2) * exp (I * m * θ)`. -/
noncomputable def circleFourierMode (m : ℤ) (θ : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) * Complex.exp (Complex.I * m * θ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.circleFourierMode`. -/
theorem circleFourierMode_def (m : ℤ) (θ : ℝ) :
    circleFourierMode m θ =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) * Complex.exp (Complex.I * m * θ) := by rfl

/-- Continuity of `circleFourierMode m` on `ℝ`. -/
@[fun_prop]
theorem continuous_circleFourierMode (m : ℤ) : Continuous (circleFourierMode m) := by
  unfold circleFourierMode
  fun_prop

/-- Real analyticity of `circleFourierMode m` at every `θ : ℝ`. -/
theorem analyticAt_circleFourierMode (m : ℤ) (θ : ℝ) :
    AnalyticAt ℝ (circleFourierMode m) θ := by
  have hC : AnalyticAt ℂ (fun z : ℂ ↦
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * z)) θ :=
    analyticAt_const.mul (analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id))
  exact hC.restrictScalars.comp (Complex.ofRealCLM.analyticAt θ)

/-- Real analyticity of `circleFourierMode m` on all of `ℝ`. -/
theorem analyticOnNhd_circleFourierMode (m : ℤ) :
    AnalyticOnNhd ℝ (circleFourierMode m) Set.univ :=
  fun θ _ ↦ analyticAt_circleFourierMode m θ

/-- Value of `circleFourierMode 0 θ`. -/
@[simp, grind =]
theorem circleFourierMode_zero (θ : ℝ) :
    circleFourierMode 0 θ = (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) := by
  simp [circleFourierMode_def]

/-- Complex conjugation of `circleFourierMode m θ` negates the frequency index `m`. -/
@[simp, grind =]
theorem star_circleFourierMode (m : ℤ) (θ : ℝ) :
    star (circleFourierMode m θ) = circleFourierMode (-m) θ := by
  have hexp : star (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
      Complex.exp (Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal, Int.cast_neg]
    ring
  rw [circleFourierMode_def, circleFourierMode_def, star_mul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.star_def, hexp, mul_comm]

/-- Negating the angle `θ` conjugates `circleFourierMode m θ`. -/
theorem circleFourierMode_neg (m : ℤ) (θ : ℝ) :
    circleFourierMode m (-θ) = star (circleFourierMode m θ) := by
  rw [star_circleFourierMode, circleFourierMode_def, circleFourierMode_def]
  simp only [Complex.ofReal_neg, Int.cast_neg]
  ring_nf

/-- Pointwise norm of `circleFourierMode m θ`. -/
@[simp, grind =]
theorem norm_circleFourierMode (m : ℤ) (θ : ℝ) :
    ‖circleFourierMode m θ‖ = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [circleFourierMode_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hexp : ‖Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ = 1 := by
    rw [show Complex.I * (m : ℂ) * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I ((m : ℝ) * θ)
  rw [hexp, mul_one]

/-- Product of `circleFourierMode m θ` and `star (circleFourierMode n θ)`. -/
theorem circleFourierMode_mul_star (m n : ℤ) (θ : ℝ) :
    circleFourierMode m θ * star (circleFourierMode n θ) =
      ((2 * Real.pi)⁻¹ : ℂ) * Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * θ) := by
  rw [star_circleFourierMode, circleFourierMode_def, circleFourierMode_def]
  have hsqrt : (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  rw [show (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
      ((((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ))) =
      ((((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ))) by ring, hsqrt, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Half-period shift of `circleFourierMode m` by `π` multiplies by `(-1 : ℝ) ^ m`. -/
theorem circleFourierMode_add_pi (m : ℤ) (θ : ℝ) :
    circleFourierMode m (θ + Real.pi) = ((-1 : ℝ) ^ m : ℂ) * circleFourierMode m θ := by
  rw [circleFourierMode_def, circleFourierMode_def]
  have hexp : Complex.exp (Complex.I * (m : ℂ) * ((θ + Real.pi : ℝ) : ℂ)) =
      ((-1 : ℝ) ^ m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
    rw [show Complex.I * (m : ℂ) * ((θ + Real.pi : ℝ) : ℂ) =
        (m : ℤ) * (Real.pi * Complex.I) + Complex.I * (m : ℂ) * (θ : ℂ) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    push_cast; rfl
  rw [hexp]; ring

end PaperLib.MeasureTheory

open PaperLib.MeasureTheory

/-! ### Prolate kernel entries, prolate matrices, and alternating prolate matrices -/

namespace PaperLib.Matrix

/-- Entry `(m, n)` of the prolate matrix of bandwidth `α`:
`(α / π) * Real.sinc ((m - n) * α)`. -/
noncomputable def prolateEntry (α : ℝ) (m n : ℤ) : ℝ :=
  (α / Real.pi) * Real.sinc ((m - n : ℤ) * α)

/-- Definitional unfolding of `PaperLib.Matrix.prolateEntry`. -/
theorem prolateEntry_def (α : ℝ) (m n : ℤ) :
    prolateEntry α m n = (α / Real.pi) * Real.sinc ((m - n : ℤ) * α) := by rfl

/-- Piecewise formula for `PaperLib.Matrix.prolateEntry α m n`: `α / π` on the diagonal and
`Real.sin ((m - n) * α) / (π * (m - n))` off the diagonal. -/
theorem prolateEntry_eq_ite (α : ℝ) (m n : ℤ) :
    prolateEntry α m n =
      if m = n then α / Real.pi else Real.sin ((m - n : ℤ) * α) / (Real.pi * (m - n : ℤ)) := by
  by_cases hmn : m = n
  · subst hmn
    simp [prolateEntry_def]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hmn h).elim, prolateEntry_def]
    by_cases hα : α = 0
    · subst hα
      simp
    · have hdiff : ((m - n : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmn)
      have harg : ((m - n : ℤ) : ℝ) * α ≠ 0 := mul_ne_zero hdiff hα
      rw [Real.sinc_of_ne_zero harg]
      field_simp [Real.pi_ne_zero, hdiff, hα]

/-- Diagonal evaluation `prolateEntry α m m = α / π`. -/
@[simp, grind =]
theorem prolateEntry_self (α : ℝ) (m : ℤ) : prolateEntry α m m = α / Real.pi := by
  simp [prolateEntry_def]

/-- Symmetry `prolateEntry α n m = prolateEntry α m n`. -/
theorem prolateEntry_symm (α : ℝ) (m n : ℤ) : prolateEntry α n m = prolateEntry α m n := by
  rw [prolateEntry_def, prolateEntry_def, show ((n - m : ℤ) : ℝ) * α = -(((m - n : ℤ) : ℝ) * α)
    by push_cast; ring, Real.sinc_neg]

/-- Sign-reversal invariance `prolateEntry α (-m) (-n) = prolateEntry α m n`. -/
@[simp, grind =]
theorem prolateEntry_neg (α : ℝ) (m n : ℤ) : prolateEntry α (-m) (-n) = prolateEntry α m n := by
  rw [prolateEntry_def, prolateEntry_def,
    show (((-m - -n : ℤ) : ℝ) * α) = -(((m - n : ℤ) : ℝ) * α) by push_cast; ring, Real.sinc_neg]

/-- Toeplitz translation invariance `prolateEntry α (m + k) (n + k) = prolateEntry α m n`. -/
theorem prolateEntry_shift (α : ℝ) (m n k : ℤ) :
    prolateEntry α (m + k) (n + k) = prolateEntry α m n := by
  simp [prolateEntry_def]

/-- Vanishing at zero bandwidth: `prolateEntry 0 m n = 0`. -/
@[simp, grind =]
theorem prolateEntry_zero (m n : ℤ) : prolateEntry 0 m n = 0 := by
  simp [prolateEntry_def]

/-- Kronecker-delta evaluation at `α = π`: `prolateEntry π m n = if m = n then 1 else 0`. -/
@[simp, grind =]
theorem prolateEntry_pi (m n : ℤ) : prolateEntry Real.pi m n = if m = n then 1 else 0 := by
  rw [prolateEntry_eq_ite]
  by_cases hmn : m = n
  · simp [hmn, Real.pi_ne_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hmn h).elim, ite_eq_right_iff.mpr fun h ↦ (hmn h).elim,
      Real.sin_int_mul_pi, zero_div]

/-- Entrywise reflection identity `prolateEntry α m n + (-1) ^ (m - n) * prolateEntry (π - α) m n`
equals `if m = n then 1 else 0`. -/
theorem prolateEntry_add_sign_prolateEntry_pi_sub (α : ℝ) (m n : ℤ) :
    prolateEntry α m n + (-1 : ℝ) ^ (m - n) * prolateEntry (Real.pi - α) m n =
      if m = n then 1 else 0 := by
  rw [prolateEntry_eq_ite α m n, prolateEntry_eq_ite (Real.pi - α) m n]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, sub_self, zpow_zero, one_mul]
    field_simp [Real.pi_ne_zero]
    ring
  · simp only [ite_eq_right_iff.mpr fun h ↦ (hmn h).elim]
    have hsin : Real.sin (((m - n : ℤ) : ℝ) * (Real.pi - α)) =
        -((-1 : ℝ) ^ (m - n) * Real.sin (((m - n : ℤ) : ℝ) * α)) := by
      rw [mul_sub]
      exact Real.sin_int_mul_pi_sub (((m - n : ℤ) : ℝ) * α) (m - n)
    have hpow : (-1 : ℝ) ^ (m - n) * (-1 : ℝ) ^ (m - n) = 1 := by rw [← mul_zpow]; norm_num
    rw [hsin]
    rw [show (-1 : ℝ) ^ (m - n) *
          (-((-1 : ℝ) ^ (m - n) * Real.sin (((m - n : ℤ) : ℝ) * α)) /
            (Real.pi * ((m - n : ℤ) : ℝ))) =
        -(((-1 : ℝ) ^ (m - n) * (-1 : ℝ) ^ (m - n)) *
            Real.sin (((m - n : ℤ) : ℝ) * α)) / (Real.pi * ((m - n : ℤ) : ℝ)) by ring,
      hpow, one_mul, neg_div, add_neg_cancel]

/-- Spectral integral representation of `PaperLib.Matrix.prolateEntry α m n` over `[-α, α]`. -/
theorem prolateEntry_eq_integral (α : ℝ) (m n : ℤ) :
    (prolateEntry α m n : ℂ) =
      ∫ θ in (-α)..α, circleFourierMode m θ * star (circleFourierMode n θ) := by
  simp_rw [circleFourierMode_mul_star, intervalIntegral.integral_const_mul]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, prolateEntry_self]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]; ring
  · have hk : ((m - n : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmn)
    have hIk : Complex.I * ((m - n : ℤ) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hk
    let G : ℝ → ℂ := fun θ ↦
      (Complex.I * ((m - n : ℤ) : ℂ))⁻¹ * Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * θ)
    have hderiv : ∀ θ ∈ Set.uIcc (-α) α,
        HasDerivAt G (Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (θ : ℂ))) θ := fun θ _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * ((m - n : ℤ) : ℂ) * (t : ℂ))
          (Complex.I * ((m - n : ℤ) : ℂ)) θ := by
        simpa using ((hasDerivAt_id' θ).ofReal_comp).const_mul (Complex.I * ((m - n : ℤ) : ℂ))
      convert (hlin.cexp).const_mul (Complex.I * ((m - n : ℤ) : ℂ))⁻¹ using 1
      field_simp [hIk]
    have hint : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (θ : ℂ))) volume (-α) α :=
      (by fun_prop : Continuous _).intervalIntegrable (-α) α
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp_sub : G α - G (-α) =
        (Complex.I * ((m - n : ℤ) : ℂ))⁻¹ *
          (2 * Complex.I * (Real.sin (((m - n : ℤ) : ℝ) * α) : ℂ)) := by
      have h1 : Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (α : ℂ)) =
          (Real.cos (((m - n : ℤ) : ℝ) * α) : ℂ) +
            (Real.sin (((m - n : ℤ) : ℝ) * α) : ℂ) * Complex.I := by
        rw [show Complex.I * ((m - n : ℤ) : ℂ) * (α : ℂ) =
            ((((m - n : ℤ) : ℝ) * α : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
        push_cast; rfl
      have h2 : Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * -(α : ℂ)) =
          (Real.cos (((m - n : ℤ) : ℝ) * α) : ℂ) -
            (Real.sin (((m - n : ℤ) : ℝ) * α) : ℂ) * Complex.I := by
        rw [show Complex.I * ((m - n : ℤ) : ℂ) * -(α : ℂ) =
            (((-(((m - n : ℤ) : ℝ) * α) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
        push_cast; ring
      simp only [G, Complex.ofReal_neg]
      rw [← mul_sub, h1, h2]; congr 1; ring
    rw [hexp_sub, prolateEntry_eq_ite, ite_eq_right_iff.mpr fun h ↦ (hmn h).elim]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast]
    field_simp [hpi, hk, Complex.I_ne_zero]

/-- The `(2 * J + 1) × (2 * J + 1)` prolate matrix `prolate α J` with centered indices
`PaperLib.Equiv.intCenteredVal J`. -/
noncomputable def prolate (α : ℝ) (J : ℕ) :
    _root_.Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ :=
  _root_.Matrix.of fun i j ↦ prolateEntry α (Equiv.intCenteredVal J i) (Equiv.intCenteredVal J j)

/-- Definitional unfolding of `PaperLib.Matrix.prolate`. -/
theorem prolate_def (α : ℝ) (J : ℕ) :
    prolate α J =
      _root_.Matrix.of fun i j ↦
        prolateEntry α (Equiv.intCenteredVal J i) (Equiv.intCenteredVal J j) := by
  rfl

/-- Entry formula for `PaperLib.Matrix.prolate`. -/
@[simp, grind =]
theorem prolate_apply (α : ℝ) (J : ℕ) (i j : Fin (2 * J + 1)) :
    prolate α J i j = prolateEntry α (Equiv.intCenteredVal J i) (Equiv.intCenteredVal J j) := by
  rfl

/-- The `(2 * J + 1) × (2 * J + 1)` sign-alternating diagonal involution
`diagonal fun (i : Fin (2 * J + 1)) ↦ (-1 : ℝ) ^ (i : ℕ)`. -/
def signDiag (J : ℕ) : _root_.Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ :=
  _root_.Matrix.diagonal fun (i : Fin (2 * J + 1)) ↦ (-1 : ℝ) ^ (i : ℕ)

/-- Definitional unfolding of `PaperLib.Matrix.signDiag`. -/
theorem signDiag_def (J : ℕ) :
    signDiag J = _root_.Matrix.diagonal fun (i : Fin (2 * J + 1)) ↦ (-1 : ℝ) ^ (i : ℕ) := by rfl

/-- Entry formula for `PaperLib.Matrix.signDiag`. -/
@[simp, grind =]
theorem signDiag_apply (J : ℕ) (i j : Fin (2 * J + 1)) :
    signDiag J i j = if i = j then (-1 : ℝ) ^ (i : ℕ) else 0 :=
  _root_.Matrix.diagonal_apply (fun (k : Fin (2 * J + 1)) ↦ (-1 : ℝ) ^ (k : ℕ)) i j

/-- `PaperLib.Matrix.signDiag J` is an involution: `signDiag J * signDiag J = 1`. -/
@[simp, grind =]
theorem signDiag_mul_signDiag (J : ℕ) : signDiag J * signDiag J = 1 := by
  rw [signDiag_def, _root_.Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [_root_.Matrix.diagonal_apply, _root_.Matrix.one_apply]
  split_ifs with h
  · rw [← sq, ← pow_mul, mul_comm, pow_mul]
    norm_num
  · rfl

/-- `PaperLib.Matrix.signDiag J` is invertible (a unit in the matrix ring). -/
theorem isUnit_signDiag (J : ℕ) : IsUnit (signDiag J) :=
  ⟨⟨signDiag J, signDiag J, signDiag_mul_signDiag J, signDiag_mul_signDiag J⟩, rfl⟩

/-- `PaperLib.Matrix.signDiag J` is symmetric (Hermitian). -/
theorem isHermitian_signDiag (J : ℕ) : (signDiag J).IsHermitian := by
  rw [signDiag_def]
  exact _root_.Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ IsSelfAdjoint.all _)

/-- The alternating prolate matrix `altProlate α J := signDiag J * prolate α J * signDiag J`. -/
noncomputable def altProlate (α : ℝ) (J : ℕ) :
    _root_.Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ :=
  signDiag J * prolate α J * signDiag J

/-- Definitional unfolding of `PaperLib.Matrix.altProlate`. -/
theorem altProlate_def (α : ℝ) (J : ℕ) :
    altProlate α J = signDiag J * prolate α J * signDiag J := by rfl

private lemma neg_one_zpow_mul (m n : ℤ) :
    (-1 : ℝ) ^ m * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (m - n) := by
  have h2n : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_zpow]; norm_num
  rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), show m + n = (m - n) + (n + n) by ring,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
    h2n, mul_one]

/-- Entry formula for `PaperLib.Matrix.altProlate α J`. -/
@[simp, grind =]
theorem altProlate_apply (α : ℝ) (J : ℕ) (i j : Fin (2 * J + 1)) :
    altProlate α J i j =
      (-1 : ℝ) ^ (Equiv.intCenteredVal J i - Equiv.intCenteredVal J j) *
        prolateEntry α (Equiv.intCenteredVal J i) (Equiv.intCenteredVal J j) := by
  rw [altProlate_def, signDiag_def, _root_.Matrix.mul_assoc, _root_.Matrix.diagonal_mul,
    _root_.Matrix.mul_diagonal, prolate_apply, show (-1 : ℝ) ^ (i : ℕ) *
      (prolateEntry α (Equiv.intCenteredVal J i) (Equiv.intCenteredVal J j) *
        (-1 : ℝ) ^ (j : ℕ)) =
      ((-1 : ℝ) ^ ((i : ℕ) : ℤ) * (-1 : ℝ) ^ ((j : ℕ) : ℤ)) *
        prolateEntry α (Equiv.intCenteredVal J i) (Equiv.intCenteredVal J j) by
      simp only [zpow_natCast]; ring,
    neg_one_zpow_mul, Equiv.intCenteredVal_sub_intCenteredVal]

/-- Spectral integral representation of `PaperLib.Matrix.altProlate α J i j` over
`[π - α, π + α]`. -/
theorem altProlate_eq_integral (α : ℝ) (J : ℕ) (i j : Fin (2 * J + 1)) :
    (altProlate α J i j : ℂ) =
      ∫ θ in (Real.pi - α)..(Real.pi + α),
        circleFourierMode (Equiv.intCenteredVal J i) θ *
          star (circleFourierMode (Equiv.intCenteredVal J j) θ) := by
  set m : ℤ := Equiv.intCenteredVal J i
  set n : ℤ := Equiv.intCenteredVal J j
  have hshift :
      ∫ θ in (Real.pi - α)..(Real.pi + α),
          circleFourierMode m θ * star (circleFourierMode n θ) =
        ∫ θ in (-α)..α,
          circleFourierMode m (θ + Real.pi) * star (circleFourierMode n (θ + Real.pi)) := by
    rw [intervalIntegral.integral_comp_add_right
      (fun θ ↦ circleFourierMode m θ * star (circleFourierMode n θ)) Real.pi,
      neg_add_eq_sub, add_comm α Real.pi]
  have hmode : ∀ θ : ℝ,
      circleFourierMode m (θ + Real.pi) * star (circleFourierMode n (θ + Real.pi)) =
        ((-1 : ℝ) ^ (m - n) : ℂ) * (circleFourierMode m θ * star (circleFourierMode n θ)) := by
    intro θ
    rw [circleFourierMode_add_pi, circleFourierMode_add_pi, star_mul,
      show star ((-1 : ℝ) ^ n : ℂ) = ((-1 : ℝ) ^ n : ℂ) by simp]
    have hpow : (((-1 : ℝ) ^ m : ℂ) * ((-1 : ℝ) ^ n : ℂ)) = ((-1 : ℝ) ^ (m - n) : ℂ) := by
      rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow, ← Complex.ofReal_zpow,
        ← Complex.ofReal_mul, neg_one_zpow_mul]
    rw [show ((-1 : ℝ) ^ m : ℂ) * circleFourierMode m θ *
        (star (circleFourierMode n θ) * ((-1 : ℝ) ^ n : ℂ)) =
      (((-1 : ℝ) ^ m : ℂ) * ((-1 : ℝ) ^ n : ℂ)) *
        (circleFourierMode m θ * star (circleFourierMode n θ)) by ring, hpow]
  rw [hshift]
  simp_rw [hmode, intervalIntegral.integral_const_mul, ← prolateEntry_eq_integral α m n,
    altProlate_apply]
  push_cast; rfl

end PaperLib.Matrix

/-! ### Circle Fourier mode orthonormality -/

namespace PaperLib.MeasureTheory

/-- Orthonormality of `PaperLib.MeasureTheory.circleFourierMode` on `[-π, π]`:
`∫ θ in (-π)..π, circleFourierMode m θ * star (circleFourierMode n θ) = if m = n then 1 else 0`. -/
theorem integral_circleFourierMode_mul_star (m n : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, circleFourierMode m θ * star (circleFourierMode n θ) =
      if m = n then 1 else 0 := by
  rw [← Matrix.prolateEntry_eq_integral Real.pi m n, Matrix.prolateEntry_pi]
  split_ifs <;> simp

end PaperLib.MeasureTheory

/-! ### Algebraic symmetries, special values, and reflection identities -/

namespace PaperLib.Matrix

/-- At `α = 0`, `prolate 0 J = 0`. -/
@[simp, grind =]
theorem prolate_zero (J : ℕ) : prolate 0 J = 0 := by ext i j; simp [prolate_apply]

/-- At `α = π`, `prolate π J = 1`. -/
@[simp, grind =]
theorem prolate_pi (J : ℕ) : prolate Real.pi J = 1 := by
  ext i j
  simp [prolate_apply, _root_.Matrix.one_apply, (Equiv.intCenteredVal_injective J).eq_iff]

/-- At `α = 0`, `altProlate 0 J = 0`. -/
@[simp, grind =]
theorem altProlate_zero (J : ℕ) : altProlate 0 J = 0 := by simp [altProlate_def]

/-- At `α = π`, `altProlate π J = 1`. -/
@[simp, grind =]
theorem altProlate_pi (J : ℕ) : altProlate Real.pi J = 1 := by simp [altProlate_def]

/-- `PaperLib.Matrix.prolate α J` is symmetric (Hermitian) for every `α : ℝ` and `J : ℕ`. -/
theorem isHermitian_prolate (α : ℝ) (J : ℕ) : (prolate α J).IsHermitian := by
  ext i j; simp [prolate_apply, prolateEntry_symm]

/-- `PaperLib.Matrix.altProlate α J` is symmetric (Hermitian) for every `α : ℝ` and `J : ℕ`. -/
theorem isHermitian_altProlate (α : ℝ) (J : ℕ) : (altProlate α J).IsHermitian := by
  have hs : (signDiag J)ᴴ = signDiag J := (isHermitian_signDiag J).eq
  have h := isHermitian_conjTranspose_mul_mul (signDiag J) (isHermitian_prolate α J)
  rwa [hs, ← altProlate_def] at h

/-- Trace of `prolate α J` equals `(2 * J + 1) * (α / π)`. -/
theorem trace_prolate (α : ℝ) (J : ℕ) :
    (prolate α J).trace = (2 * J + 1 : ℝ) * (α / Real.pi) := by
  simp [_root_.Matrix.trace, prolate_apply]

/-- Trace of `altProlate α J` equals `(2 * J + 1) * (α / π)`. -/
theorem trace_altProlate (α : ℝ) (J : ℕ) :
    (altProlate α J).trace = (2 * J + 1 : ℝ) * (α / Real.pi) := by
  simp [_root_.Matrix.trace, altProlate_apply]

/-- Reflection identity `prolate α J + signDiag J * prolate (π - α) J * signDiag J = 1`. -/
theorem prolate_add_signDiag_prolate_pi_sub (α : ℝ) (J : ℕ) :
    prolate α J + signDiag J * prolate (Real.pi - α) J * signDiag J = 1 := by
  ext i j
  simp [_root_.Matrix.add_apply, prolate_apply, ← altProlate_def, altProlate_apply,
    prolateEntry_add_sign_prolateEntry_pi_sub, _root_.Matrix.one_apply,
    (Equiv.intCenteredVal_injective J).eq_iff]

/-- Equivalent reflection identity `altProlate α J + prolate (π - α) J = 1`. -/
theorem altProlate_add_prolate_pi_sub (α : ℝ) (J : ℕ) :
    altProlate α J + prolate (Real.pi - α) J = 1 := by
  have h := prolate_add_signDiag_prolate_pi_sub (Real.pi - α) J
  rw [sub_sub_cancel, ← altProlate_def] at h
  rwa [add_comm (prolate (Real.pi - α) J) (altProlate α J)] at h

/-! ### Quadratic form energy identities and strict positive definiteness -/

/-- Quadratic form of `prolate α J` as the `[-α, α]` $L^2$-energy of the trigonometric
polynomial `∑ i, v i * circleFourierMode (intCenteredVal J i) θ`. -/
theorem dotProduct_mulVec_prolate (α : ℝ) (J : ℕ) (v : Fin (2 * J + 1) → ℝ) :
    star v ⬝ᵥ (prolate α J *ᵥ v) =
      ∫ θ in (-α)..α,
        ‖∑ i : Fin (2 * J + 1),
          (v i : ℂ) * circleFourierMode (Equiv.intCenteredVal J i) θ‖ ^ 2 := by
  let φ : Fin (2 * J + 1) → ℝ → ℂ := fun i θ ↦
    circleFourierMode (Equiv.intCenteredVal J i) θ
  have hnormSq : ∀ θ : ℝ,
      ‖∑ i : Fin (2 * J + 1), (v i : ℂ) * φ i θ‖ ^ 2 =
        (∑ i : Fin (2 * J + 1), ∑ j : Fin (2 * J + 1),
          ((v i * v j : ℝ) : ℂ) * (φ i θ * star (φ j θ))).re := by
    intro θ
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq (∑ i, (v i : ℂ) * φ i θ)),
      ← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    push_cast
    ring
  have hint : ∀ i j : Fin (2 * J + 1),
      IntervalIntegrable (fun θ : ℝ ↦ ((v i * v j : ℝ) : ℂ) * (φ i θ * star (φ j θ)))
        volume (-α) α := fun i j ↦
    (by dsimp [φ]; fun_prop : Continuous _).intervalIntegrable (-α) α
  have hint_outer : ∀ i : Fin (2 * J + 1),
      IntervalIntegrable
        (fun θ : ℝ ↦ ∑ j : Fin (2 * J + 1), ((v i * v j : ℝ) : ℂ) * (φ i θ * star (φ j θ)))
        volume (-α) α := fun i ↦
    (by dsimp [φ]; fun_prop : Continuous _).intervalIntegrable (-α) α
  have hcont_sum : Continuous fun θ : ℝ ↦
      ∑ i : Fin (2 * J + 1), ∑ j : Fin (2 * J + 1),
        ((v i * v j : ℝ) : ℂ) * (φ i θ * star (φ j θ)) := by
    dsimp [φ]
    fun_prop
  have hnormSq_eq :
      (fun θ : ℝ ↦ ‖∑ i : Fin (2 * J + 1),
          (v i : ℂ) * circleFourierMode (Equiv.intCenteredVal J i) θ‖ ^ 2) =
        fun θ : ℝ ↦ (∑ i : Fin (2 * J + 1), ∑ j : Fin (2 * J + 1),
          ((v i * v j : ℝ) : ℂ) * (φ i θ * star (φ j θ))).re :=
    funext hnormSq
  rw [hnormSq_eq]
  have hre_comm :
      ∫ θ in (-α)..α,
          (∑ i : Fin (2 * J + 1), ∑ j : Fin (2 * J + 1),
            ((v i * v j : ℝ) : ℂ) * (φ i θ * star (φ j θ))).re =
        (∫ θ in (-α)..α,
          ∑ i : Fin (2 * J + 1), ∑ j : Fin (2 * J + 1),
            ((v i * v j : ℝ) : ℂ) * (φ i θ * star (φ j θ))).re := by
    simpa only [Complex.reCLM_apply] using
      Complex.reCLM.intervalIntegral_comp_comm (hcont_sum.intervalIntegrable (-α) α)
  rw [hre_comm, intervalIntegral.integral_finsetSum fun i _ ↦ hint_outer i]
  simp_rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint _ j,
    intervalIntegral.integral_const_mul]
  have hentry : ∀ i j : Fin (2 * J + 1),
      ((v i * v j : ℝ) : ℂ) * ∫ θ in (-α)..α, φ i θ * star (φ j θ) =
        ((v i * (prolate α J i j * v j) : ℝ) : ℂ) := fun i j ↦ by
    dsimp [φ]
    rw [← Complex.star_def,
      ← prolateEntry_eq_integral α (Equiv.intCenteredVal J i) (Equiv.intCenteredVal J j),
      ← prolate_apply α J i j]
    push_cast
    ring
  simp_rw [hentry, ← Complex.ofReal_sum, Complex.ofReal_re]
  simp [dotProduct, _root_.Matrix.mulVec, Finset.mul_sum]

/-- Parseval identity on `[-π, π]` for finite linear combinations of `circleFourierMode`:
`star v ⬝ᵥ v = ∫ θ in (-π)..π, ‖∑ i, v i * circleFourierMode (intCenteredVal J i) θ‖ ^ 2`. -/
theorem dotProduct_mulVec_prolate_pi (J : ℕ) (v : Fin (2 * J + 1) → ℝ) :
    star v ⬝ᵥ v =
      ∫ θ in (-Real.pi)..Real.pi,
        ‖∑ i : Fin (2 * J + 1),
          (v i : ℂ) * circleFourierMode (Equiv.intCenteredVal J i) θ‖ ^ 2 := by
  simpa [prolate_pi, _root_.Matrix.one_mulVec] using dotProduct_mulVec_prolate Real.pi J v

/-- For `0 < α`, the prolate matrix `PaperLib.Matrix.prolate α J` is strictly positive
definite. -/
theorem posDef_prolate {α : ℝ} (hα₀ : 0 < α) (J : ℕ) :
    (prolate α J).PosDef := by
  refine _root_.Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_prolate α J) fun v hv ↦ ?_
  rw [dotProduct_mulVec_prolate α J v]
  let f : ℝ → ℂ := fun θ ↦
    ∑ i : Fin (2 * J + 1), (v i : ℂ) * circleFourierMode (Equiv.intCenteredVal J i) θ
  change 0 < ∫ θ in (-α)..α, ‖f θ‖ ^ 2
  have hcont_normSq : Continuous fun θ : ℝ ↦ ‖f θ‖ ^ 2 := by
    dsimp [f]
    fun_prop
  by_contra hnot
  have hf_zero_Ioo : ∀ θ ∈ Set.Ioo (-α) α, f θ = 0 := by
    intro θ hθ
    by_contra hfθ
    exact hnot (intervalIntegral.integral_pos (by linarith) hcont_normSq.continuousOn
      (fun _ _ ↦ sq_nonneg _)
      ⟨θ, Set.Ioo_subset_Icc_self hθ, sq_pos_iff.mpr (norm_ne_zero_iff.mpr hfθ)⟩)
  have hf_ev : f =ᶠ[𝓝 (0 : ℝ)] 0 := by
    have hmem : Set.Ioo (-α) α ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hα₀, hα₀⟩
    filter_upwards [hmem] with θ hθ
    exact hf_zero_Ioo θ hθ
  have hf_ana : AnalyticOnNhd ℝ f Set.univ := by
    intro θ _
    have heq : f = fun t : ℝ ↦ ∑ i : Fin (2 * J + 1),
        v i • circleFourierMode (Equiv.intCenteredVal J i) t := by
      ext t
      simp [f, Complex.real_smul]
    rw [heq]
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
      (analyticAt_const (v := v i)).fun_smul
        (analyticAt_circleFourierMode (Equiv.intCenteredVal J i) θ)
  have hf_all : ∀ θ : ℝ, f θ = 0 := fun θ ↦
    hf_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0)
      hf_ev (Set.mem_univ θ)
  have hnorm_zero : star v ⬝ᵥ v = 0 := by
    rw [dotProduct_mulVec_prolate_pi J v]
    change ∫ θ in (-Real.pi)..Real.pi, ‖f θ‖ ^ 2 = 0
    simp [hf_all]
  have hvv : star v ⬝ᵥ v = ∑ i : Fin (2 * J + 1), v i ^ 2 := by
    simp [dotProduct, sq]
  rw [hvv, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (v i)] at hnorm_zero
  apply hv
  ext i
  exact sq_eq_zero_iff.mp (hnorm_zero i (Finset.mem_univ i))

/-- For `α < π`, `1 - PaperLib.Matrix.prolate α J` is strictly positive definite. -/
theorem posDef_one_sub_prolate {α : ℝ} (hαπ : α < Real.pi) (J : ℕ) :
    (1 - prolate α J).PosDef := by
  have heq : 1 - prolate α J = star (signDiag J) * prolate (Real.pi - α) J * signDiag J := by
    have hrefl := prolate_add_signDiag_prolate_pi_sub α J
    have hstar : star (signDiag J) = signDiag J := (isHermitian_signDiag J).eq
    rw [hstar, ← hrefl, add_sub_cancel_left]
  rw [heq, (isUnit_signDiag J).posDef_star_left_conjugate_iff]
  exact posDef_prolate (sub_pos.mpr hαπ) J

/-- For `0 < α`, the alternating prolate matrix `PaperLib.Matrix.altProlate α J` is strictly
positive definite. -/
theorem posDef_altProlate {α : ℝ} (hα₀ : 0 < α) (J : ℕ) :
    (altProlate α J).PosDef := by
  have heq : altProlate α J = star (signDiag J) * prolate α J * signDiag J := by
    have hstar : star (signDiag J) = signDiag J := (isHermitian_signDiag J).eq
    rw [altProlate_def, hstar]
  rw [heq, (isUnit_signDiag J).posDef_star_left_conjugate_iff]
  exact posDef_prolate hα₀ J

/-- For `α < π`, `1 - PaperLib.Matrix.altProlate α J` is strictly positive definite. -/
theorem posDef_one_sub_altProlate {α : ℝ} (hαπ : α < Real.pi) (J : ℕ) :
    (1 - altProlate α J).PosDef := by
  have heq : 1 - altProlate α J = prolate (Real.pi - α) J := by
    rw [← altProlate_add_prolate_pi_sub α J, add_sub_cancel_left]
  rw [heq]
  exact posDef_prolate (sub_pos.mpr hαπ) J

/-! ### Low-dimensional evaluations and boundary sharpness -/

/-- At `J = 0`, `prolate α 0` has single entry `α / π`. -/
theorem prolate_zero_dim_apply (α : ℝ) (i j : Fin 1) : prolate α 0 i j = α / Real.pi := by
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  simp [hi, hj, prolate_apply]

/-- At `J = 0`, `prolate α 0` is positive definite if and only if `0 < α`. -/
theorem posDef_prolate_zero_dim (α : ℝ) : (prolate α 0).PosDef ↔ 0 < α := by
  refine ⟨fun h ↦ ?_, fun hα ↦ posDef_prolate hα 0⟩
  have hdiag : 0 < prolate α 0 0 0 := h.diag_pos
  rw [prolate_zero_dim_apply] at hdiag
  exact (div_pos_iff_of_pos_right Real.pi_pos).mp hdiag

/-- Explicit entries of `prolate (π / 2) 1`: diagonal `1 / 2`, super/sub-diagonal `1 / π`,
and corner entries `0`. -/
theorem prolate_pi_div_two_one_apply (i j : Fin 3) :
    prolate (Real.pi / 2) 1 i j =
      if i = j then (1 / 2 : ℝ)
      else if (i : ℤ) - (j : ℤ) = 1 ∨ (j : ℤ) - (i : ℤ) = 1 then 1 / Real.pi
      else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [prolate_apply, Equiv.intCenteredVal_def, prolateEntry_def] <;>
    field_simp [Real.pi_ne_zero] <;>
    simp [Real.sinc_pi_div_two, Real.sinc_pi] <;>
    field_simp [Real.pi_ne_zero]

/-- Explicit determinant `det (prolate (π / 2) 1) = (1 / 2) * (1 / 4 - 2 / π ^ 2)`. -/
theorem det_prolate_pi_div_two_one :
    (prolate (Real.pi / 2) 1).det = (1 / 2 : ℝ) * (1 / 4 - 2 / Real.pi ^ 2) := by
  rw [_root_.Matrix.det_fin_three]
  simp only [prolate_pi_div_two_one_apply]
  norm_num
  ring

/-- At `J = 1` and `α = π / 2`, `prolate (π / 2) 1` is positive definite. -/
theorem posDef_prolate_pi_div_two_one : (prolate (Real.pi / 2) 1).PosDef :=
  posDef_prolate (half_pos Real.pi_pos) 1

/-- At `J = 1` and `α = π / 2`, `prolate (π / 2) 1` has strictly positive determinant. -/
theorem det_prolate_pi_div_two_one_pos : 0 < (prolate (Real.pi / 2) 1).det := by
  rw [det_prolate_pi_div_two_one]
  have hpi2 : (8 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hfrac : (2 : ℝ) / Real.pi ^ 2 < 1 / 4 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos Real.pi_pos) (by norm_num)]
    linarith
  linarith

/-- At `J = 1` and `α = π / 2`, `1 - prolate (π / 2) 1` is positive definite. -/
theorem posDef_one_sub_prolate_pi_div_two_one : (1 - prolate (Real.pi / 2) 1).PosDef :=
  posDef_one_sub_prolate (half_lt_self Real.pi_pos) 1

/-- Sharpness at `α = 0`: `prolate 0 1` is not positive definite. -/
theorem not_posDef_prolate_zero : ¬ (prolate 0 1).PosDef := by
  intro hpos
  have hdiag : (0 : ℝ) < prolate 0 1 0 0 := hpos.diag_pos
  simp at hdiag

/-- Sharpness at `α = π`: `1 - prolate π 1` is not positive definite. -/
theorem not_posDef_one_sub_prolate_pi : ¬ (1 - prolate Real.pi 1).PosDef := by
  intro hpos
  have hdiag : (0 : ℝ) < (1 - prolate Real.pi 1) 0 0 := hpos.diag_pos
  simp [prolate_pi] at hdiag

/-- At `J = 1`, `prolate (π / 2) 1 ≠ prolate π 1`. -/
theorem prolate_pi_div_two_one_ne_prolate_pi_one :
    prolate (Real.pi / 2) 1 ≠ prolate Real.pi 1 := by
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  rw [prolate_pi_div_two_one_apply, prolate_pi] at h00
  norm_num at h00

end PaperLib.Matrix

/-! ### Slepian's commuting tridiagonal matrix and Sturm-Liouville commutation -/

namespace PaperLib.Matrix

/-- Slepian's commuting symmetric tridiagonal matrix `T_J(α)` on centered indices
`{-J, ..., J}`, with diagonal entries `m^2 * cos α` and off-diagonal entries
`(1 / 2) * (J * (J + 1) - m * (m + 1))` between adjacent indices `m` and `m + 1`. -/
noncomputable def slepianTridiag (α : ℝ) (J : ℕ) :
    _root_.Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ :=
  _root_.Matrix.of fun i j ↦
    let m : ℤ := Equiv.intCenteredVal J i
    let n : ℤ := Equiv.intCenteredVal J j
    if n = m then (m : ℝ) ^ 2 * Real.cos α
    else if n = m + 1 then (1 / 2 : ℝ) * ((J : ℝ) * (J + 1) - (m : ℝ) * (m + 1))
    else if m = n + 1 then (1 / 2 : ℝ) * ((J : ℝ) * (J + 1) - (n : ℝ) * (n + 1))
    else 0

/-- Definitional unfolding of `PaperLib.Matrix.slepianTridiag`. -/
theorem slepianTridiag_def (α : ℝ) (J : ℕ) :
    slepianTridiag α J = _root_.Matrix.of fun i j ↦
      let m : ℤ := Equiv.intCenteredVal J i
      let n : ℤ := Equiv.intCenteredVal J j
      if n = m then (m : ℝ) ^ 2 * Real.cos α
      else if n = m + 1 then (1 / 2 : ℝ) * ((J : ℝ) * (J + 1) - (m : ℝ) * (m + 1))
      else if m = n + 1 then (1 / 2 : ℝ) * ((J : ℝ) * (J + 1) - (n : ℝ) * (n + 1))
      else 0 := by rfl

/-- Entry formula for `PaperLib.Matrix.slepianTridiag`. -/
@[simp, grind =]
theorem slepianTridiag_apply (α : ℝ) (J : ℕ) (i j : Fin (2 * J + 1)) :
    slepianTridiag α J i j =
      if Equiv.intCenteredVal J j = Equiv.intCenteredVal J i then
        ((Equiv.intCenteredVal J i : ℝ) ^ 2) * Real.cos α
      else if Equiv.intCenteredVal J j = Equiv.intCenteredVal J i + 1 then
        (1 / 2 : ℝ) * ((J : ℝ) * (J + 1) -
          (Equiv.intCenteredVal J i : ℝ) * ((Equiv.intCenteredVal J i : ℝ) + 1))
      else if Equiv.intCenteredVal J i = Equiv.intCenteredVal J j + 1 then
        (1 / 2 : ℝ) * ((J : ℝ) * (J + 1) -
          (Equiv.intCenteredVal J j : ℝ) * ((Equiv.intCenteredVal J j : ℝ) + 1))
      else 0 := by rfl

/-- `PaperLib.Matrix.slepianTridiag α J` is symmetric (Hermitian). -/
theorem isHermitian_slepianTridiag (α : ℝ) (J : ℕ) : (slepianTridiag α J).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, slepianTridiag_apply]
  split_ifs with h1 h2 h3 h4 h5 h6
  · rw [h1]
  all_goals first | rfl | omega

/-- Reversal symmetry of `PaperLib.Matrix.slepianTridiag`. -/
theorem slepianTridiag_rev_rev (α : ℝ) (J : ℕ) (i j : Fin (2 * J + 1)) :
    slepianTridiag α J i.rev j.rev = slepianTridiag α J i j := by
  simp only [slepianTridiag_apply, Equiv.intCenteredVal_rev]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> try omega
  · simp
  · have hm : ((-Equiv.intCenteredVal J i : ℤ) : ℝ) = -((Equiv.intCenteredVal J j : ℝ) + 1) := by
      exact_mod_cast (by omega : -Equiv.intCenteredVal J i = -(Equiv.intCenteredVal J j + 1))
    rw [hm]; ring
  · have hn : ((-Equiv.intCenteredVal J j : ℤ) : ℝ) = -((Equiv.intCenteredVal J i : ℝ) + 1) := by
      exact_mod_cast (by omega : -Equiv.intCenteredVal J j = -(Equiv.intCenteredVal J i + 1))
    rw [hn]; ring
  · rfl

/-- Every superdiagonal entry `(k, k + 1)` of `PaperLib.Matrix.slepianTridiag α J` is strictly
positive. -/
theorem slepianTridiag_superdiag_pos (α : ℝ) (J : ℕ) {k : ℕ} (hk : k < 2 * J) :
    0 < slepianTridiag α J ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
  have hm_lo : -(J : ℤ) ≤ Equiv.intCenteredVal J ⟨k, by omega⟩ := Equiv.neg_le_intCenteredVal J _
  have hm_hi : Equiv.intCenteredVal J ⟨k, by omega⟩ ≤ (J : ℤ) - 1 := by
    rw [Equiv.intCenteredVal_def]; dsimp; omega
  have hnext : Equiv.intCenteredVal J ⟨k + 1, by omega⟩ =
      Equiv.intCenteredVal J ⟨k, by omega⟩ + 1 := by
    rw [Equiv.intCenteredVal_def, Equiv.intCenteredVal_def]; dsimp; omega
  simp only [slepianTridiag_apply, hnext]
  set m : ℤ := Equiv.intCenteredVal J ⟨k, by omega⟩
  have hne : m + 1 ≠ m := by omega
  simp only [hne, ↓reduceIte]
  rw [show (1 / 2 : ℝ) * ((J : ℝ) * (J + 1) - (m : ℝ) * ((m : ℝ) + 1)) =
      (1 / 2 : ℝ) * (((J : ℝ) - m) * ((J : ℝ) + 1 + m)) by ring]
  have h1 : (0 : ℝ) < (J : ℝ) - m := by exact_mod_cast (by omega : (0 : ℤ) < (J : ℤ) - m)
  have h2 : (0 : ℝ) < (J : ℝ) + 1 + m := by exact_mod_cast (by omega : (0 : ℤ) < (J : ℤ) + 1 + m)
  positivity

private noncomputable def slepianSLMode (α : ℝ) (J : ℕ) (m : ℤ) (θ : ℝ) : ℂ :=
  ((Real.cos θ - Real.cos α : ℝ) : ℂ) * (-((m : ℂ) ^ 2) * circleFourierMode m θ) -
    ((Real.sin θ : ℝ) : ℂ) * (Complex.I * (m : ℂ) * circleFourierMode m θ) +
      ((J * (J + 1) : ℕ) : ℂ) * (Real.cos θ : ℂ) * circleFourierMode m θ

private lemma hasDerivAt_circleFourierMode (m : ℤ) (θ : ℝ) :
    HasDerivAt (circleFourierMode m) (Complex.I * (m : ℂ) * circleFourierMode m θ) θ := by
  have heq : circleFourierMode m = fun t : ℝ ↦
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) :=
    funext (circleFourierMode_def m)
  rw [heq]
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (m : ℂ) * (t : ℂ)) (Complex.I * (m : ℂ)) θ := by
    simpa using ((hasDerivAt_id' θ).ofReal_comp).const_mul (Complex.I * (m : ℂ))
  convert (hlin.cexp).const_mul (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) using 1
  dsimp; ring

private lemma slepianSLMode_eq_three_term (α : ℝ) (J : ℕ) (m : ℤ) (θ : ℝ) :
    slepianSLMode α J m θ =
      (((1 / 2 : ℝ) * ((J : ℝ) * (J + 1) - (m : ℝ) * (m + 1)) : ℝ) : ℂ) *
          circleFourierMode (m + 1) θ +
        (((m : ℝ) ^ 2 * Real.cos α : ℝ) : ℂ) * circleFourierMode m θ +
        (((1 / 2 : ℝ) * ((J : ℝ) * (J + 1) - (m : ℝ) * (m - 1)) : ℝ) : ℂ) *
          circleFourierMode (m - 1) θ := by
  have hcos : (Real.cos θ : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]; simp [mul_comm (θ : ℂ) Complex.I]
  have hsin : (Real.sin θ : ℂ) =
      (Complex.exp (-(Complex.I * (θ : ℂ))) - Complex.exp (Complex.I * (θ : ℂ))) *
        Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]; simp [mul_comm (θ : ℂ) Complex.I]
  have hplus : Complex.exp (Complex.I * (θ : ℂ)) * circleFourierMode m θ =
      circleFourierMode (m + 1) θ := by
    rw [circleFourierMode_def, circleFourierMode_def, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hminus : Complex.exp (-(Complex.I * (θ : ℂ))) * circleFourierMode m θ =
      circleFourierMode (m - 1) θ := by
    rw [circleFourierMode_def, circleFourierMode_def, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  unfold slepianSLMode
  rw [Complex.ofReal_sub, hcos, hsin, ← hplus, ← hminus]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma slepianSLMode_eq_sum (α : ℝ) (J : ℕ) (j : Fin (2 * J + 1)) (θ : ℝ) :
    slepianSLMode α J (Equiv.intCenteredVal J j) θ =
      ∑ k : Fin (2 * J + 1),
        (slepianTridiag α J k j : ℂ) * circleFourierMode (Equiv.intCenteredVal J k) θ := by
  rw [slepianSLMode_eq_three_term]
  let m : ℤ := Equiv.intCenteredVal J j
  let c₀ : ℂ := (((m : ℝ) ^ 2 * Real.cos α : ℝ) : ℂ) * circleFourierMode m θ
  let c₁ : ℂ := (((1 / 2 : ℝ) * ((J : ℝ) * (J + 1) - (m : ℝ) * (m + 1)) : ℝ) : ℂ) *
    circleFourierMode (m + 1) θ
  let c₂ : ℂ := (((1 / 2 : ℝ) * ((J : ℝ) * (J + 1) - (m : ℝ) * (m - 1)) : ℝ) : ℂ) *
    circleFourierMode (m - 1) θ
  have hterm : ∀ k : Fin (2 * J + 1),
      (slepianTridiag α J k j : ℂ) * circleFourierMode (Equiv.intCenteredVal J k) θ =
        (if k = j then c₀ else 0) + (if Equiv.intCenteredVal J k = m + 1 then c₁ else 0) +
        (if m = Equiv.intCenteredVal J k + 1 then c₂ else 0) := fun k ↦ by
    have hkj : k = j ↔ Equiv.intCenteredVal J k = m :=
      (Equiv.intCenteredVal_injective J).eq_iff.symm
    simp only [slepianTridiag_apply]
    by_cases h1 : Equiv.intCenteredVal J j = Equiv.intCenteredVal J k
    · have hk : k = j := hkj.mpr h1.symm
      rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim), ite_eq_left_iff.mpr (fun h ↦ (h hk).elim),
        ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega), ← h1]
      simp [m, c₀]
    · have hk : k ≠ j := fun h ↦ h1 (hkj.mp h).symm
      rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)]
      by_cases h2 : Equiv.intCenteredVal J j = Equiv.intCenteredVal J k + 1
      · have hke : Equiv.intCenteredVal J k = m - 1 := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim), ite_eq_right_iff.mpr (fun h ↦ by omega),
          ite_eq_left_iff.mpr (fun h ↦ (h h2).elim), hke]
        simp only [c₂, zero_add]; push_cast; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]
        by_cases h3 : Equiv.intCenteredVal J k = Equiv.intCenteredVal J j + 1
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h h3).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h h3).elim), h3]; simp [m, c₁]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (h3 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h3 h).elim)]; simp
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : (∑ k : Fin (2 * J + 1), if k = j then c₀ else 0) = c₀ := by simp
  have hs2 : (∑ k : Fin (2 * J + 1), if Equiv.intCenteredVal J k = m + 1 then c₁ else 0) = c₁ := by
    by_cases hj : (j : ℕ) < 2 * J
    · let k₀ : Fin (2 * J + 1) := ⟨j.1 + 1, by omega⟩
      have hk₀ : Equiv.intCenteredVal J k₀ = m + 1 := by
        simp only [m, Equiv.intCenteredVal_def]; dsimp [k₀]; omega
      rw [Finset.sum_eq_single k₀ (fun _ _ hk ↦ ite_eq_right_iff.mpr fun h ↦
        (hk (Equiv.intCenteredVal_injective J (h.trans hk₀.symm))).elim)
        (fun hk ↦ absurd (Finset.mem_univ k₀) hk), ite_eq_left_iff.mpr (fun h ↦ absurd hk₀ h)]
    · have hmJ : m = J := by have := j.isLt; simp only [m, Equiv.intCenteredVal_def] at *; omega
      rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by
        have := Equiv.intCenteredVal_le J k; omega]; simp [c₁, hmJ]
  have hs3 : (∑ k : Fin (2 * J + 1), if m = Equiv.intCenteredVal J k + 1 then c₂ else 0) = c₂ := by
    by_cases hj : 0 < (j : ℕ)
    · let k₀ : Fin (2 * J + 1) := ⟨j.1 - 1, by omega⟩
      have hk₀ : m = Equiv.intCenteredVal J k₀ + 1 := by
        simp only [m, Equiv.intCenteredVal_def]; dsimp [k₀]; omega
      rw [Finset.sum_eq_single k₀ (fun _ _ hk ↦ ite_eq_right_iff.mpr fun h ↦
        (hk (Equiv.intCenteredVal_injective J (by omega))).elim)
        (fun hk ↦ absurd (Finset.mem_univ k₀) hk), ite_eq_left_iff.mpr (fun h ↦ absurd hk₀ h)]
    · have hmJ : m = -J := by simp only [m, Equiv.intCenteredVal_def] at *; omega
      rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by
        have := Equiv.neg_le_intCenteredVal J k; omega]; dsimp [c₂]; rw [hmJ]; push_cast; ring
  rw [hs1, hs2, hs3]; change c₁ + c₀ + c₂ = c₀ + c₁ + c₂; ring

private lemma star_slepianSLMode (α : ℝ) (J : ℕ) (m : ℤ) (θ : ℝ) :
    star (slepianSLMode α J m θ) = slepianSLMode α J (-m) θ := by
  simp only [slepianSLMode, star_add, star_sub, star_mul, star_neg, star_pow, star_intCast,
    star_natCast, star_circleFourierMode]
  have hre : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r ↦ by simp
  simp only [hre, Complex.star_def, Complex.conj_I, Int.cast_neg]; ring

private lemma integral_slepianSLMode_mul_star (α : ℝ) (J : ℕ) (m n : ℤ) :
    ∫ θ in (-α)..α, slepianSLMode α J n θ * star (circleFourierMode m θ) =
      ∫ θ in (-α)..α, circleFourierMode n θ * star (slepianSLMode α J m θ) := by
  let W : ℝ → ℂ := fun θ ↦ ((Real.cos θ - Real.cos α : ℝ) : ℂ) *
    ((Complex.I * (n : ℂ) * circleFourierMode n θ) * circleFourierMode (-m) θ -
      circleFourierMode n θ * (Complex.I * ((-m : ℤ) : ℂ) * circleFourierMode (-m) θ))
  have hderiv : ∀ θ ∈ Set.uIcc (-α) α, HasDerivAt W
      (slepianSLMode α J n θ * star (circleFourierMode m θ) -
        circleFourierMode n θ * star (slepianSLMode α J m θ)) θ := fun θ _ ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ ((Real.cos t - Real.cos α : ℝ) : ℂ))
        ((-(Real.sin θ) : ℝ) : ℂ) θ := by
      simpa using ((Real.hasDerivAt_cos θ).sub_const (Real.cos α)).ofReal_comp
    have hfn := hasDerivAt_circleFourierMode n θ
    have hfn' : HasDerivAt (fun t : ℝ ↦ Complex.I * (n : ℂ) * circleFourierMode n t)
        (-((n : ℂ) ^ 2) * circleFourierMode n θ) θ := by
      convert hfn.const_mul (Complex.I * (n : ℂ)) using 1
      linear_combination (-(n : ℂ) ^ 2 * circleFourierMode n θ) * Complex.I_mul_I
    have hfm := hasDerivAt_circleFourierMode (-m) θ
    have hfm' : HasDerivAt (fun t : ℝ ↦ Complex.I * ((-m : ℤ) : ℂ) * circleFourierMode (-m) t)
        (-(((-m : ℤ) : ℂ) ^ 2) * circleFourierMode (-m) θ) θ := by
      convert hfm.const_mul (Complex.I * ((-m : ℤ) : ℂ)) using 1
      linear_combination (-((-m : ℤ) : ℂ) ^ 2 * circleFourierMode (-m) θ) * Complex.I_mul_I
    convert hp.mul ((hfn'.mul hfm).sub (hfn.mul hfm')) using 1
    dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [star_circleFourierMode, star_slepianSLMode]
    unfold slepianSLMode; simp only [Complex.ofReal_sub, Complex.ofReal_neg, Int.cast_neg]; ring
  have hc1 : Continuous fun θ : ℝ ↦ slepianSLMode α J n θ * star (circleFourierMode m θ) := by
    simp_rw [star_circleFourierMode, slepianSLMode]; fun_prop
  have hc2 : Continuous fun θ : ℝ ↦ circleFourierMode n θ * star (slepianSLMode α J m θ) := by
    simp_rw [star_slepianSLMode, slepianSLMode]; fun_prop
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hc1.sub hc2).intervalIntegrable (-α) α)
  rw [show W α = 0 by simp [W], show W (-α) = 0 by simp [W], sub_self,
    intervalIntegral.integral_sub (hc1.intervalIntegrable (-α) α)
      (hc2.intervalIntegrable (-α) α)] at h0
  exact sub_eq_zero.mp h0

/-- Slepian's commuting tridiagonal matrix commutes with `PaperLib.Matrix.prolate α J` for all
`α : ℝ` and `J : ℕ`: `slepianTridiag α J * prolate α J = prolate α J * slepianTridiag α J`. -/
theorem slepianTridiag_mul_prolate (α : ℝ) (J : ℕ) :
    slepianTridiag α J * prolate α J = prolate α J * slepianTridiag α J := by
  ext i j; apply Complex.ofReal_injective
  have hPT : ((prolate α J * slepianTridiag α J) i j : ℂ) =
      ∫ θ in (-α)..α, slepianSLMode α J (Equiv.intCenteredVal J j) θ *
        star (circleFourierMode (Equiv.intCenteredVal J i) θ) := by
    simp_rw [slepianSLMode_eq_sum α J j, Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous _).intervalIntegrable (-α) α]
    simp only [_root_.Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul,
      ← prolateEntry_eq_integral α (Equiv.intCenteredVal J k) (Equiv.intCenteredVal J i),
      prolateEntry_symm, ← prolate_apply α J i k]; ring
  have hTP : ((slepianTridiag α J * prolate α J) i j : ℂ) =
      ∫ θ in (-α)..α, circleFourierMode (Equiv.intCenteredVal J j) θ *
        star (slepianSLMode α J (Equiv.intCenteredVal J i) θ) := by
    simp_rw [slepianSLMode_eq_sum α J i, star_sum, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous _).intervalIntegrable (-α) α]
    simp only [_root_.Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcomm : (fun θ : ℝ ↦ circleFourierMode (Equiv.intCenteredVal J j) θ *
        star ((slepianTridiag α J k i : ℂ) * circleFourierMode (Equiv.intCenteredVal J k) θ)) =
        fun θ : ℝ ↦ (slepianTridiag α J k i : ℂ) * (circleFourierMode (Equiv.intCenteredVal J j) θ *
          star (circleFourierMode (Equiv.intCenteredVal J k) θ)) := by
      ext θ; rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; ring
    rw [hcomm, intervalIntegral.integral_const_mul,
      ← prolateEntry_eq_integral α (Equiv.intCenteredVal J j) (Equiv.intCenteredVal J k),
      prolateEntry_symm α (Equiv.intCenteredVal J k) (Equiv.intCenteredVal J j),
      ← prolate_apply α J k j]
    have hsym : slepianTridiag α J k i = slepianTridiag α J i k := by
      have h := (isHermitian_slepianTridiag α J).apply i k; rwa [star_trivial] at h
    rw [hsym]
  rw [hTP, hPT, integral_slepianSLMode_mul_star]

/-- Any eigenvector of `PaperLib.Matrix.slepianTridiag α J` vanishing at index `0` is identically
zero. -/
theorem eq_zero_of_slepianTridiag_mulVec_of_zero_head {α μ : ℝ} {J : ℕ}
    {v : Fin (2 * J + 1) → ℝ} (heig : slepianTridiag α J *ᵥ v = μ • v) (hv0 : v 0 = 0) :
    v = 0 := by
  have hzero : ∀ k : ℕ, ∀ hk : k < 2 * J + 1, v ⟨k, hk⟩ = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; cases k with
      | zero => exact hv0
      | succ r =>
        have hr : r < 2 * J := by omega
        have hrow := congrFun heig ⟨r, by omega⟩
        simp only [_root_.Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ih r (by omega),
          mul_zero] at hrow
        have hsum : ∑ x : Fin (2 * J + 1), slepianTridiag α J ⟨r, by omega⟩ x * v x =
            slepianTridiag α J ⟨r, by omega⟩ ⟨r + 1, hk⟩ * v ⟨r + 1, hk⟩ := by
          refine Finset.sum_eq_single (⟨r + 1, hk⟩ : Fin (2 * J + 1)) (fun j _ hj ↦ ?_)
            (fun hj ↦ absurd (Finset.mem_univ _) hj)
          by_cases hjr : (j : ℕ) ≤ r
          · rw [ih j.1 (by omega) j.isLt, mul_zero]
          · have hgt : r + 1 < (j : ℕ) := by
              have hne : (j : ℕ) ≠ r + 1 := fun h ↦ hj (Fin.ext h); omega
            have h1 : Equiv.intCenteredVal J j ≠ Equiv.intCenteredVal J ⟨r, by omega⟩ := by
              rw [Equiv.intCenteredVal_def, Equiv.intCenteredVal_def]; dsimp; omega
            have h2 : Equiv.intCenteredVal J j ≠ Equiv.intCenteredVal J ⟨r, by omega⟩ + 1 := by
              rw [Equiv.intCenteredVal_def, Equiv.intCenteredVal_def]; dsimp; omega
            have h3 : Equiv.intCenteredVal J ⟨r, by omega⟩ ≠ Equiv.intCenteredVal J j + 1 := by
              rw [Equiv.intCenteredVal_def, Equiv.intCenteredVal_def]; dsimp; omega
            rw [slepianTridiag_apply, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (h3 h).elim), zero_mul]
        rw [hsum] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (slepianTridiag_superdiag_pos α J hr).ne'
  ext i; exact hzero i.1 i.isLt

private lemma slepianTridiag_mulVec_rev {α μ : ℝ} {J : ℕ} {v : Fin (2 * J + 1) → ℝ}
    (heig : slepianTridiag α J *ᵥ v = μ • v) :
    slepianTridiag α J *ᵥ (fun i ↦ v i.rev) = μ • (fun i ↦ v i.rev) := by
  ext i; have hrow := congrFun heig i.rev
  simp only [_root_.Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow ⊢
  rw [← hrow, ← _root_.Equiv.sum_comp Fin.revPerm fun j ↦ slepianTridiag α J i.rev j * v j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.revPerm_apply]; rw [← Fin.rev_rev i, slepianTridiag_rev_rev, Fin.rev_rev]

/-- Every nonzero eigenvector of `PaperLib.Matrix.slepianTridiag α J` has nonzero first and last
coordinates. -/
theorem slepianTridiag_eigenvector_endpoints_ne_zero {α μ : ℝ} {J : ℕ}
    {v : Fin (2 * J + 1) → ℝ} (heig : slepianTridiag α J *ᵥ v = μ • v) (hv : v ≠ 0) :
    v 0 ≠ 0 ∧ v ⟨2 * J, by omega⟩ ≠ 0 := by
  have hhead : v 0 ≠ 0 := fun h0 ↦ hv (eq_zero_of_slepianTridiag_mulVec_of_zero_head heig h0)
  let w : Fin (2 * J + 1) → ℝ := fun i ↦ v i.rev
  have hw_ne : w ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by simpa [w] using congrFun h0 i.rev)
  have hw0 : w 0 ≠ 0 := fun h0 ↦
    hw_ne (eq_zero_of_slepianTridiag_mulVec_of_zero_head (slepianTridiag_mulVec_rev heig) h0)
  have hlast : (0 : Fin (2 * J + 1)).rev = ⟨2 * J, by omega⟩ := by ext; simp
  rw [← hlast]; exact ⟨hhead, hw0⟩

/-- Every nonzero eigenvector of `PaperLib.Matrix.slepianTridiag α J` has definite parity under
index reversal: either `v i.rev = v i` for all `i`, or `v i.rev = -v i` for all `i`. -/
theorem slepianTridiag_eigenvector_parity {α μ : ℝ} {J : ℕ}
    {v : Fin (2 * J + 1) → ℝ} (heig : slepianTridiag α J *ᵥ v = μ • v) (hv : v ≠ 0) :
    (∀ i, v i.rev = v i) ∨ (∀ i, v i.rev = -v i) := by
  have hhead : v 0 ≠ 0 := (slepianTridiag_eigenvector_endpoints_ne_zero heig hv).1
  let c : ℝ := v ⟨2 * J, by omega⟩ / v 0
  let w : Fin (2 * J + 1) → ℝ := fun i ↦ v i.rev - c * v i
  have hw_eig : slepianTridiag α J *ᵥ w = μ • w := by
    have hw_eq : w = (fun i ↦ v i.rev) - c • v := rfl
    rw [hw_eq, mulVec_sub, mulVec_smul, slepianTridiag_mulVec_rev heig, heig, smul_sub, smul_comm]
  have hlast : (0 : Fin (2 * J + 1)).rev = ⟨2 * J, by omega⟩ := by ext; simp
  have hw0 : w 0 = 0 := by dsimp [w, c]; rw [hlast, div_mul_cancel₀ _ hhead, sub_self]
  have hrel : ∀ i, v i.rev = c * v i := fun i ↦
    sub_eq_zero.mp (congrFun (eq_zero_of_slepianTridiag_mulVec_of_zero_head hw_eig hw0) i)
  have hc2 : c ^ 2 = 1 := by
    have h0 : v 0 = c ^ 2 * v 0 := by
      calc v 0 = v (0 : Fin (2 * J + 1)).rev.rev := by simp
        _ = c * v (0 : Fin (2 * J + 1)).rev := hrel _
        _ = c * (c * v 0) := by rw [hrel 0]
        _ = c ^ 2 * v 0 := by ring
    exact mul_right_cancel₀ hhead (by linarith)
  rcases sq_eq_one_iff.mp hc2 with hc | hc
  · exact Or.inl fun i ↦ by simpa [hc] using hrel i
  · exact Or.inr fun i ↦ by simpa [hc] using hrel i

end PaperLib.Matrix
