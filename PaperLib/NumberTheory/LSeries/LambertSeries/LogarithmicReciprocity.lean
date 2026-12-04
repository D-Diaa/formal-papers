module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import PaperLib.NumberTheory.QSeries.EtaAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Bose--Einstein Mittag-Leffler Expansions and Logarithmic Lambert Reciprocity

This module develops the Mittag-Leffler partial-fraction expansion and even parity symmetry of the
Bose--Einstein kernel $(e^{2\pi z} - 1)^{-1}$, together with the analytic logarithmic Lambert
series $L(z) = \sum_{n=1}^{\infty} \frac{1}{n(e^{2\pi n z} - 1)}$ on the open right half-plane
$\{z \in \mathbb{C} \mid \mathrm{Re}\,z > 0\}$, its holomorphy and Euler-product exponential
representation, Schlömilch--Ramanujan modular reciprocity, and divergence sharpness on the
negative real axis.

## Main definitions

* `PaperLib.Complex.boseMittagLefflerTerm`: the $m$-th Mittag-Leffler partial-fraction summand
  $\frac{z}{\pi(z^2 + m^2)}$ for the Bose--Einstein kernel.
* `PaperLib.Complex.logLambert`: the complex logarithmic Lambert series
  $L(z) = \sum_{n=1}^{\infty} \frac{1}{n(e^{2\pi n z} - 1)}$.
* `PaperLib.Real.logLambert`: the real logarithmic Lambert series
  $L_{\mathbb{R}}(x) = \sum_{n=1}^{\infty} \frac{1}{n(e^{2\pi n x} - 1)}$.

## Main results

* `PaperLib.Complex.exp_two_pi_mul_sub_one_ne_zero_iff`,
  `PaperLib.Complex.exp_two_pi_mul_sub_one_ne_zero_of_re_pos`,
  `PaperLib.Complex.sq_add_nat_sq_ne_zero_of_exp_two_pi_mul_sub_one_ne_zero`,
  `PaperLib.Complex.hasSum_boseMittagLeffler`, `PaperLib.Complex.summable_boseMittagLeffler`,
  `PaperLib.Complex.tsum_boseMittagLeffler`,
  `PaperLib.Complex.summable_one_div_mul_sq_add_nat_sq`,
  `PaperLib.Complex.boseKernel_add_half_sub_polar_eq_tsum`,
  `PaperLib.Complex.boseKernel_add_half_neg`:
  Mittag-Leffler expansion and parity of the Bose--Einstein kernel.
* `PaperLib.Complex.summable_logLambert`, `PaperLib.Complex.differentiableOn_logLambert`,
  `PaperLib.Complex.exp_logLambert_eq_inv_qPochhammerInf`,
  `PaperLib.Complex.logLambert_sub_logLambert_inv`:
  complex logarithmic Lambert series, holomorphy, Euler-product exponential, and
  Schlömilch--Ramanujan reciprocity on $\mathrm{Re}\,z > 0$.
* `PaperLib.Real.summable_logLambert`, `PaperLib.Complex.ofReal_logLambert`,
  `PaperLib.Real.logLambert_sub_logLambert_inv`,
  `PaperLib.Real.not_summable_logLambert_of_neg`,
  `PaperLib.Real.not_summable_logLambert_neg_one`:
  real logarithmic Lambert reciprocity and divergence sharpness.

## References

* T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, 2nd ed., Springer, 1990,
  doi:10.1007/978-1-4612-0999-7.
* G. E. Andrews and B. C. Berndt, *Ramanujan's Lost Notebook, Part I*, Springer, 2005,
  doi:10.1007/0-387-28124-x.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 5th ed., Cambridge University
  Press, 2021.
* H. M. Srivastava and J. Choi, *Zeta and q-Zeta Functions and Associated Series and Integrals*,
  Elsevier, 2012, doi:10.1016/c2010-0-67023-4.
* V. Twersky, *Elementary function representations of Schlömilch series*, Arch. Rational Mech.
  Anal. **8** (1961), 323–332, doi:10.1007/bf00277447.
* S. H. Chan, *Generalized Lambert series identities*, Proc. London Math. Soc. **91** (2005),
  598–622, doi:10.1112/s0024611505015364.
* A. Dixit and B. Maji, *Generalized Lambert series and arithmetic nature of odd zeta values*,
  Proc. Roy. Soc. Edinburgh Sect. A **150** (2020), 741–769, doi:10.1017/prm.2018.146.
-/

public section

open Filter Set
open scoped Real Topology

/-! ### Part 1: Mittag-Leffler expansion and parity of the Bose--Einstein kernel -/

section BoseMittagLeffler

open _root_.Complex

namespace PaperLib.Complex

/-- The $m$-th Mittag-Leffler partial-fraction summand $\frac{z}{\pi(z^2 + m^2)}$ for the
Bose--Einstein kernel $(e^{2\pi z} - 1)^{-1}$. -/
noncomputable def boseMittagLefflerTerm (z : ℂ) (m : ℕ+) : ℂ :=
  z / (Real.pi * (z ^ 2 + (m : ℂ) ^ 2))

/-- Explicit rational formula for `PaperLib.Complex.boseMittagLefflerTerm`. -/
theorem boseMittagLefflerTerm_def (z : ℂ) (m : ℕ+) :
    boseMittagLefflerTerm z m = z / (Real.pi * (z ^ 2 + (m : ℂ) ^ 2)) := by rfl

@[simp, grind =]
theorem boseMittagLefflerTerm_zero (m : ℕ+) : boseMittagLefflerTerm 0 m = 0 := by
  simp [boseMittagLefflerTerm_def]

@[simp, grind =]
theorem boseMittagLefflerTerm_neg (z : ℂ) (m : ℕ+) :
    boseMittagLefflerTerm (-z) m = -boseMittagLefflerTerm z m := by
  simp [boseMittagLefflerTerm_def, neg_div]

/-- The denominator $e^{2\pi z} - 1$ is nonzero if and only if $z$ avoids all imaginary integer
multiples $k i$ ($k \in \mathbb{Z}$). -/
theorem exp_two_pi_mul_sub_one_ne_zero_iff {z : ℂ} :
    Complex.exp (2 * Real.pi * z) - 1 ≠ 0 ↔ ∀ k : ℤ, z ≠ (k : ℂ) * Complex.I := by
  rw [sub_ne_zero, ne_eq, Complex.exp_eq_one_iff, not_exists]
  have h2pi : (2 : ℂ) * Real.pi ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  refine forall_congr' fun k ↦ not_congr
    ⟨fun h ↦ mul_left_cancel₀ h2pi ?_, fun h ↦ by subst h; ring⟩
  calc (2 : ℂ) * Real.pi * z = (k : ℂ) * (2 * Real.pi * Complex.I) := h
    _ = (2 : ℂ) * Real.pi * ((k : ℂ) * Complex.I) := by ring

/-- On the open right half-plane $\mathrm{Re}\,z > 0$, $e^{2\pi z} - 1 \ne 0$. -/
theorem exp_two_pi_mul_sub_one_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.exp (2 * Real.pi * z) - 1 ≠ 0 := by
  intro h0
  have hnorm : ‖Complex.exp (2 * Real.pi * z)‖ = 1 := by rw [sub_eq_zero.mp h0, norm_one]
  rw [show 2 * (Real.pi : ℂ) * z = ((2 * Real.pi : ℝ) : ℂ) * z by push_cast; ring,
    Complex.norm_exp, re_ofReal_mul, Real.exp_eq_one_iff] at hnorm
  exact (mul_pos (mul_pos two_pos Real.pi_pos) hz).ne' hnorm

private lemma mul_I_mem_integerComplement {z : ℂ}
    (hexp : Complex.exp (2 * Real.pi * z) - 1 ≠ 0) :
    Complex.I * z ∈ integerComplement := by
  rintro ⟨k, hk⟩
  have hz : z = ((-k : ℤ) : ℂ) * Complex.I := by
    calc z = -Complex.I * (Complex.I * z) := by rw [← mul_assoc]; simp
      _ = -Complex.I * (k : ℂ) := by rw [← hk]
      _ = ((-k : ℤ) : ℂ) * Complex.I := by push_cast; ring
  exact exp_two_pi_mul_sub_one_ne_zero_iff.mp hexp (-k) hz

/-- Whenever $e^{2\pi z} - 1 \ne 0$, the quadratic denominator $z^2 + m^2$ is nonzero for every
positive integer $m$. -/
theorem sq_add_nat_sq_ne_zero_of_exp_two_pi_mul_sub_one_ne_zero {z : ℂ}
    (hexp : Complex.exp (2 * Real.pi * z) - 1 ≠ 0) (m : ℕ+) :
    z ^ 2 + (m : ℂ) ^ 2 ≠ 0 := by
  have hk := exp_two_pi_mul_sub_one_ne_zero_iff.mp hexp
  intro hsq
  have hfac : (z - (m : ℂ) * Complex.I) * (z + (m : ℂ) * Complex.I) = 0 := by
    linear_combination hsq - (m : ℂ) ^ 2 * (Complex.I_sq.trans (by ring : (-1 : ℂ) = -1))
  rcases mul_eq_zero.mp hfac with hm | hm
  · exact hk (m : ℤ) (by simpa using sub_eq_zero.mp hm)
  · exact hk (-(m : ℤ)) (by push_cast; linear_combination hm)

/-- **Mittag-Leffler partial-fraction expansion** for the Bose--Einstein kernel: for $z \ne 0$
with $e^{2\pi z} - 1 \ne 0$, the series $\sum_{m=1}^\infty \frac{z}{\pi(z^2 + m^2)}$ converges to
$\frac{1}{e^{2\pi z} - 1} + \frac{1}{2} - \frac{1}{2\pi z}$. -/
theorem hasSum_boseMittagLeffler {z : ℂ} (hz : z ≠ 0)
    (hexp : Complex.exp (2 * Real.pi * z) - 1 ≠ 0) :
    HasSum (boseMittagLefflerTerm z)
      (1 / (Complex.exp (2 * Real.pi * z) - 1) + 1 / 2 - 1 / (2 * Real.pi * z)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc_ne : (-2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  have hw : Complex.I * z ∈ integerComplement := mul_I_mem_integerComplement hexp
  have hsum_pnat : Summable (fun m : ℕ+ ↦
      1 / (Complex.I * z - (m : ℂ)) + 1 / (Complex.I * z + (m : ℂ))) := by
    rw [summable_pnat_iff_summable_succ (f := fun n : ℕ ↦
      1 / (Complex.I * z - (n : ℂ)) + 1 / (Complex.I * z + (n : ℂ)))]
    exact (summable_cotTerm hw).congr fun n ↦ by push_cast; rfl
  have hterm : ∀ m : ℕ+,
      (-2 * (Real.pi : ℂ) * Complex.I) * boseMittagLefflerTerm z m =
        1 / (Complex.I * z - (m : ℂ)) + 1 / (Complex.I * z + (m : ℂ)) := by
    intro m
    have hsub : Complex.I * z - (m : ℂ) ≠ 0 := by
      simpa [sub_eq_add_neg] using integerComplement_add_ne_zero hw (-(m : ℤ))
    have hadd : Complex.I * z + (m : ℂ) ≠ 0 := by
      simpa using integerComplement_add_ne_zero hw (m : ℤ)
    have hden : z ^ 2 + (m : ℂ) ^ 2 ≠ 0 :=
      sq_add_nat_sq_ne_zero_of_exp_two_pi_mul_sub_one_ne_zero hexp m
    have hsq : (Complex.I * z - (m : ℂ)) * (Complex.I * z + (m : ℂ)) =
        -(z ^ 2 + (m : ℂ) ^ 2) := by
      calc (Complex.I * z - (m : ℂ)) * (Complex.I * z + (m : ℂ))
          = Complex.I ^ 2 * z ^ 2 - (m : ℂ) ^ 2 := by ring
        _ = -(z ^ 2 + (m : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
    rw [boseMittagLefflerTerm_def, one_div_add_one_div hsub hadd, hsq]
    field_simp [hpi, hden]; ring
  have hlhs : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (Complex.I * z)) -
      1 / (Complex.I * z) =
      (-2 * (Real.pi : ℂ) * Complex.I) *
        (1 / (Complex.exp (2 * Real.pi * z) - 1) + 1 / 2 - 1 / (2 * Real.pi * z)) := by
    rw [Complex.cot_pi_eq_exp_ratio (Complex.I * z),
      show 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * z) = -(2 * Real.pi * z) by
        calc 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * z)
            = 2 * (Real.pi : ℂ) * Complex.I ^ 2 * z := by ring
          _ = -(2 * Real.pi * z) := by rw [Complex.I_sq]; ring,
      Complex.exp_neg]
    set E : ℂ := Complex.exp (2 * Real.pi * z)
    have hE0 : E ≠ 0 := Complex.exp_ne_zero _
    have hEinv : 1 - E⁻¹ ≠ 0 := fun h0 ↦
      hexp (sub_eq_zero.mpr (inv_eq_one.mp (sub_eq_zero.mp h0).symm))
    field_simp [hpi, hz, Complex.I_ne_zero, hE0, hexp, hEinv]
    rw [Complex.I_sq]; ring
  have hhas : HasSum (fun m : ℕ+ ↦ (-2 * (Real.pi : ℂ) * Complex.I) * boseMittagLefflerTerm z m)
      ((-2 * (Real.pi : ℂ) * Complex.I) *
        (1 / (Complex.exp (2 * Real.pi * z) - 1) + 1 / 2 - 1 / (2 * Real.pi * z))) := by
    have h1 := hsum_pnat.hasSum
    rw [show ∑' m : ℕ+, (1 / (Complex.I * z - (m : ℂ)) + 1 / (Complex.I * z + (m : ℂ))) =
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (Complex.I * z)) - 1 / (Complex.I * z) by
        linear_combination -(cot_series_rep hw), hlhs] at h1
    exact h1.congr_fun hterm
  simpa [← mul_assoc, inv_mul_cancel₀ hc_ne] using hhas.mul_left (-2 * (Real.pi : ℂ) * Complex.I)⁻¹

/-- Summability of `PaperLib.Complex.boseMittagLefflerTerm z` away from the imaginary-integer
poles. -/
theorem summable_boseMittagLeffler {z : ℂ} (hz : z ≠ 0)
    (hexp : Complex.exp (2 * Real.pi * z) - 1 ≠ 0) :
    Summable (boseMittagLefflerTerm z) :=
  (hasSum_boseMittagLeffler hz hexp).summable

/-- Series evaluation of `PaperLib.Complex.boseMittagLefflerTerm z` away from the imaginary-integer
poles. -/
theorem tsum_boseMittagLeffler {z : ℂ} (hz : z ≠ 0)
    (hexp : Complex.exp (2 * Real.pi * z) - 1 ≠ 0) :
    ∑' m : ℕ+, boseMittagLefflerTerm z m =
      1 / (Complex.exp (2 * Real.pi * z) - 1) + 1 / 2 - 1 / (2 * Real.pi * z) :=
  (hasSum_boseMittagLeffler hz hexp).tsum_eq

/-- Summability of the scaled Mittag-Leffler series $\sum_{m=1}^\infty (y^2 u^2 + m^2)^{-1}$ when
$y \ne 0$, $u \ne 0$, and $e^{2\pi y u} - 1 \ne 0$. -/
theorem summable_one_div_mul_sq_add_nat_sq {u y : ℂ} (hy : y ≠ 0) (hu : u ≠ 0)
    (hexp : Complex.exp (2 * Real.pi * y * u) - 1 ≠ 0) :
    Summable (fun m : ℕ+ ↦ 1 / (y ^ 2 * u ^ 2 + (m : ℂ) ^ 2)) := by
  have hexp' : Complex.exp (2 * Real.pi * (y * u)) - 1 ≠ 0 := by simpa [mul_assoc] using hexp
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ((summable_boseMittagLeffler (mul_ne_zero hy hu) hexp').mul_left
    ((Real.pi : ℂ) / (y * u))).congr fun m ↦ ?_
  rw [boseMittagLefflerTerm_def]; field_simp [hy, hu, hpi]

/-- Scaled Mittag-Leffler decomposition of the Bose--Einstein kernel:
$\frac{1}{u(e^{2\pi y u} - 1)} + \frac{1}{2u} - \frac{1}{2\pi y u^2} =
\frac{y}{\pi}\sum_{m=1}^\infty \frac{1}{y^2 u^2 + m^2}$. -/
theorem boseKernel_add_half_sub_polar_eq_tsum {u y : ℂ} (hy : y ≠ 0) (hu : u ≠ 0)
    (hexp : Complex.exp (2 * Real.pi * y * u) - 1 ≠ 0) :
    1 / (u * (Complex.exp (2 * Real.pi * y * u) - 1)) + 1 / (2 * u) -
        1 / (2 * Real.pi * y * u ^ 2) =
      (y / Real.pi) * ∑' m : ℕ+, 1 / (y ^ 2 * u ^ 2 + (m : ℂ) ^ 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp' : Complex.exp (2 * Real.pi * (y * u)) - 1 ≠ 0 := by simpa [mul_assoc] using hexp
  have htsum := congrArg (u⁻¹ * ·) (tsum_boseMittagLeffler (mul_ne_zero hy hu) hexp')
  change u⁻¹ * (∑' m : ℕ+, boseMittagLefflerTerm (y * u) m) = _ at htsum
  rw [← tsum_mul_left] at htsum
  have hcongr : (∑' m : ℕ+, u⁻¹ * boseMittagLefflerTerm (y * u) m) =
      (y / Real.pi) * ∑' m : ℕ+, 1 / (y ^ 2 * u ^ 2 + (m : ℂ) ^ 2) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [boseMittagLefflerTerm_def]; field_simp [hu, hpi]
  rw [hcongr] at htsum
  rw [htsum, show Complex.exp (2 * Real.pi * (y * u)) = Complex.exp (2 * Real.pi * y * u) by
    ring_nf]
  field_simp [hu, hy, hpi, hexp]

/-- Even parity of the shifted Bose--Einstein kernel $\frac{1}{u(e^{2\pi y u} - 1)} + \frac{1}{2u}$
under $u \mapsto -u$ away from poles. -/
theorem boseKernel_add_half_neg {u y : ℂ}
    (hexp : Complex.exp (2 * Real.pi * y * u) - 1 ≠ 0) :
    1 / ((-u) * (Complex.exp (2 * Real.pi * y * (-u)) - 1)) + 1 / (2 * (-u)) =
      1 / (u * (Complex.exp (2 * Real.pi * y * u) - 1)) + 1 / (2 * u) := by
  have hu : u ≠ 0 := by rintro rfl; simp at hexp
  rw [show 2 * (Real.pi : ℂ) * y * (-u) = -(2 * (Real.pi : ℂ) * y * u) by ring, Complex.exp_neg]
  set E : ℂ := Complex.exp (2 * Real.pi * y * u)
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hEinv : E⁻¹ - 1 ≠ 0 := fun h0 ↦ hexp (sub_eq_zero.mpr (inv_eq_one.mp (sub_eq_zero.mp h0)))
  have h1E : 1 - E ≠ 0 := fun h0 ↦ hexp (sub_eq_zero.mpr (sub_eq_zero.mp h0).symm)
  field_simp [hu, hE0, hexp, hEinv, h1E]; ring

end PaperLib.Complex

end BoseMittagLeffler

/-! ### Part 2: Logarithmic Lambert series and Schlömilch--Ramanujan reciprocity -/

section ComplexLogLambert

open _root_.Complex

namespace PaperLib.Complex

/-- The analytic logarithmic Lambert series
$L(z) = \sum_{n=1}^\infty \frac{1}{n(e^{2\pi n z} - 1)}$ on $\mathbb{C}$. -/
noncomputable def logLambert (z : ℂ) : ℂ :=
  ∑' n : ℕ+, 1 / ((n : ℂ) * (Complex.exp (2 * Real.pi * (n : ℂ) * z) - 1))

/-- Explicit infinite-series definition of `PaperLib.Complex.logLambert`. -/
theorem logLambert_def (z : ℂ) :
    logLambert z = ∑' n : ℕ+, 1 / ((n : ℂ) * (Complex.exp (2 * Real.pi * (n : ℂ) * z) - 1)) := by
  rfl

@[simp, grind =]
theorem logLambert_zero : logLambert 0 = 0 := by simp [logLambert_def]

private lemma norm_exp_neg_two_pi_lt_one {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.exp (-2 * Real.pi * z)‖ < 1 := by
  have hre : (-2 * (Real.pi : ℂ) * z).re = -2 * Real.pi * z.re := by
    rw [show -2 * (Real.pi : ℂ) * z = ((-2 * Real.pi : ℝ) : ℂ) * z by push_cast; ring,
      re_ofReal_mul]
  rw [Complex.norm_exp, hre, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

private lemma logLambert_summand_eq_q {z : ℂ} (n : ℕ+) :
    1 / ((n : ℂ) * (Complex.exp (2 * Real.pi * (n : ℂ) * z) - 1)) =
      Complex.exp (-2 * Real.pi * z) ^ (n : ℕ) /
        ((n : ℂ) * (1 - Complex.exp (-2 * Real.pi * z) ^ (n : ℕ))) := by
  have hpow : Complex.exp (-2 * Real.pi * z) ^ (n : ℕ) =
      (Complex.exp (2 * Real.pi * (n : ℂ) * z))⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; ring
  rw [hpow]
  set E : ℂ := Complex.exp (2 * Real.pi * (n : ℂ) * z)
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  by_cases hE1 : E - 1 = 0
  · simp [sub_eq_zero.mp hE1]
  · have hEinv : 1 - E⁻¹ ≠ 0 := fun h0 ↦
      hE1 (sub_eq_zero.mpr (inv_eq_one.mp (sub_eq_zero.mp h0).symm))
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    field_simp [hE, hE1, hEinv, hn]

private lemma norm_logLambert_summand_le {z : ℂ} {r : ℝ}
    (hr0 : ‖Complex.exp (-2 * Real.pi * z)‖ ≤ r) (hr1 : r < 1) (n : ℕ+) :
    ‖1 / ((n : ℂ) * (Complex.exp (2 * Real.pi * (n : ℂ) * z) - 1))‖ ≤ r ^ (n : ℕ) / (1 - r) := by
  rw [logLambert_summand_eq_q]
  set q : ℂ := Complex.exp (-2 * Real.pi * z)
  have hq_nonneg : 0 ≤ ‖q‖ := norm_nonneg q
  have hr_nonneg : 0 ≤ r := hq_nonneg.trans hr0
  have h1_sub : 1 - r ≤ ‖1 - q ^ (n : ℕ)‖ := by
    have hqn_le_r : ‖q ^ (n : ℕ)‖ ≤ r := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ hq_nonneg hr0 _).trans
        ((pow_le_pow_of_le_one hr_nonneg hr1.le n.pos).trans_eq (pow_one r))
    have h := norm_sub_norm_le (1 : ℂ) (q ^ (n : ℕ))
    simp only [norm_one] at h; linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hden : 1 - r ≤ ‖(n : ℂ) * (1 - q ^ (n : ℕ))‖ := by
    rw [norm_mul, Complex.norm_natCast]
    calc 1 - r = 1 * (1 - r) := (one_mul _).symm
      _ ≤ (n : ℝ) * ‖1 - q ^ (n : ℕ)‖ :=
        mul_le_mul hn1 h1_sub (by linarith) (Nat.cast_nonneg _)
  rw [norm_div, norm_pow]
  exact div_le_div₀ (pow_nonneg hr_nonneg _) (pow_le_pow_left₀ hq_nonneg hr0 _)
    (by linarith) hden

private lemma summable_pow_pnat_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ+ ↦ r ^ (n : ℕ) / (1 - r)) :=
  ((summable_geometric_of_lt_one hr0 hr1).div_const (1 - r)).comp_injective PNat.coe_injective

/-- On the open right half-plane $\mathrm{Re}\,z > 0$, the logarithmic Lambert series is
summable. -/
theorem summable_logLambert {z : ℂ} (hz : 0 < z.re) :
    Summable (fun n : ℕ+ ↦ 1 / ((n : ℂ) * (Complex.exp (2 * Real.pi * (n : ℂ) * z) - 1))) :=
  Summable.of_norm_bounded (summable_pow_pnat_div (norm_nonneg _)
    (norm_exp_neg_two_pi_lt_one hz)) fun n ↦ norm_logLambert_summand_le le_rfl
      (norm_exp_neg_two_pi_lt_one hz) n

/-- The logarithmic Lambert series `PaperLib.Complex.logLambert` is holomorphic on the open right
half-plane $\{z \in \mathbb{C} \mid 0 < \mathrm{Re}\,z\}$. -/
theorem differentiableOn_logLambert :
    DifferentiableOn ℂ logLambert {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  set δ : ℝ := z₀.re / 2
  have hδ : 0 < δ := half_pos hz₀
  set B : Set ℂ := Metric.ball z₀ δ
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_re : ∀ z ∈ B, δ < z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hre : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
    have hlt := abs_lt.mp (hre.trans_lt hz)
    linarith [show δ = z₀.re / 2 from rfl]
  set r : ℝ := Real.exp (-2 * Real.pi * δ)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hbound : ∀ (n : ℕ+) (z : ℂ), z ∈ B →
      ‖1 / ((n : ℂ) * (Complex.exp (2 * Real.pi * (n : ℂ) * z) - 1))‖ ≤
        r ^ (n : ℕ) / (1 - r) := by
    intro n z hz
    refine norm_logLambert_summand_le ?_ hr1 n
    rw [show -2 * (Real.pi : ℂ) * z = ((-2 * Real.pi : ℝ) : ℂ) * z by push_cast; ring,
      Complex.norm_exp, re_ofReal_mul]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hB_re z hz])
  have hunif : HasSumUniformlyOn
      (fun n : ℕ+ ↦ fun z : ℂ ↦ 1 / ((n : ℂ) * (Complex.exp (2 * Real.pi * (n : ℂ) * z) - 1)))
      logLambert B :=
    HasSumUniformlyOn.of_norm_le_summable (summable_pow_pnat_div hr0 hr1) hbound
  have hloc : TendstoLocallyUniformlyOn
      (fun s : Finset ℕ+ ↦ fun z : ℂ ↦
        ∑ n ∈ s, 1 / ((n : ℂ) * (Complex.exp (2 * Real.pi * (n : ℂ) * z) - 1)))
      logLambert atTop B :=
    (hasSumUniformlyOn_iff_tendstoUniformlyOn.mp hunif).tendstoLocallyUniformlyOn
  have hdiff_fin : ∀ s : Finset ℕ+, DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑ n ∈ s, 1 / ((n : ℂ) * (Complex.exp (2 * Real.pi * (n : ℂ) * z) - 1))) B := by
    intro s
    refine DifferentiableOn.fun_sum fun n _ ↦ DifferentiableOn.div
      (differentiableOn_const (𝕜 := ℂ) (s := B) (1 : ℂ)) ?_ ?_
    · exact ((differentiable_id.const_mul (2 * (Real.pi : ℂ) * (n : ℂ))).cexp.sub_const
        (1 : ℂ)).differentiableOn.const_mul (n : ℂ)
    · intro z hz
      refine mul_ne_zero (Nat.cast_ne_zero.mpr n.ne_zero) ?_
      rw [show 2 * (Real.pi : ℂ) * (n : ℂ) * z = 2 * Real.pi * ((n : ℂ) * z) by ring]
      refine exp_two_pi_mul_sub_one_ne_zero_of_re_pos ?_
      rw [show (n : ℂ) * z = ((n : ℝ) : ℂ) * z by push_cast; rfl, re_ofReal_mul]
      exact mul_pos (Nat.cast_pos.mpr n.pos) (hδ.trans (hB_re z hz))
  have hdiffB : DifferentiableOn ℂ logLambert B :=
    hloc.differentiableOn (Eventually.of_forall hdiff_fin) hB_open
  exact (hdiffB.differentiableAt
    (hB_open.mem_nhds (Metric.mem_ball_self hδ))).differentiableWithinAt

/-- Exponential product representation of `PaperLib.Complex.logLambert`: for $\mathrm{Re}\,z > 0$,
$\exp(L(z)) = (e^{-2\pi z}; e^{-2\pi z})_\infty^{-1}$. -/
theorem exp_logLambert_eq_inv_qPochhammerInf {z : ℂ} (hz : 0 < z.re) :
    Complex.exp (logLambert z) =
      (TauCeti.qPochhammerInf (Complex.exp (-2 * Real.pi * z))
        (Complex.exp (-2 * Real.pi * z)))⁻¹ := by
  set q : ℂ := Complex.exp (-2 * Real.pi * z)
  have hq : ‖q‖ < 1 := norm_exp_neg_two_pi_lt_one hz
  let F : ℕ+ → ℕ+ → ℂ := fun n k ↦ q ^ ((n : ℕ) * (k : ℕ)) / (n : ℂ)
  have hF_norm_sum : Summable (Function.uncurry fun n k ↦ ‖F n k‖) := by
    refine summable_prod_of_nonneg (f := Function.uncurry fun n k ↦ ‖F n k‖)
      (fun _ ↦ norm_nonneg _) |>.mpr ?_
    have hrow : ∀ n : ℕ+, Summable (fun k : ℕ+ ↦ ‖F n k‖) := by
      intro n
      have hqn : ‖q‖ ^ (n : ℕ) < 1 := pow_lt_one₀ (norm_nonneg q) hq n.ne_zero
      have hg : Summable (fun m : ℕ ↦ (‖q‖ ^ (n : ℕ)) ^ m / (n : ℝ)) :=
        (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) _) hqn).div_const (n : ℝ)
      exact (hg.comp_injective PNat.coe_injective).congr fun k ↦ by simp [F, norm_pow, pow_mul]
    refine ⟨hrow, Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_pow_pnat_div (norm_nonneg q) hq)⟩
    dsimp only [Function.uncurry]
    have hqn : ‖q‖ ^ (n : ℕ) < 1 := pow_lt_one₀ (norm_nonneg q) hq n.ne_zero
    have hg : HasSum (fun m : ℕ ↦ (‖q‖ ^ (n : ℕ)) ^ (m + 1) / (n : ℝ))
        (‖q‖ ^ (n : ℕ) * ((1 - ‖q‖ ^ (n : ℕ))⁻¹ / (n : ℝ))) :=
      (((hasSum_geometric_of_lt_one (pow_nonneg (norm_nonneg q) _) hqn).div_const
        (n : ℝ)).mul_left (‖q‖ ^ (n : ℕ))).congr_fun fun m ↦ by rw [pow_succ', mul_div_assoc]
    have hhas : HasSum (fun k : ℕ+ ↦ ‖F n k‖)
        (‖q‖ ^ (n : ℕ) * ((1 - ‖q‖ ^ (n : ℕ))⁻¹ / (n : ℝ))) :=
      ((hasSum_pnat_iff_hasSum_succ
        (f := fun k : ℕ ↦ (‖q‖ ^ (n : ℕ)) ^ k / (n : ℝ))).mpr hg).congr_fun
        fun k ↦ by simp [F, norm_pow, pow_mul]
    rw [hhas.tsum_eq, show ‖q‖ ^ (n : ℕ) * ((1 - ‖q‖ ^ (n : ℕ))⁻¹ / (n : ℝ)) =
      ‖q‖ ^ (n : ℕ) / ((1 - ‖q‖ ^ (n : ℕ)) * (n : ℝ)) by
        rw [div_eq_mul_inv, ← mul_inv, ← div_eq_mul_inv]]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    have hpow_le : ‖q‖ ^ (n : ℕ) ≤ ‖q‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg q) hq.le n.pos
    exact div_le_div₀ (pow_nonneg (norm_nonneg q) _) le_rfl (by linarith)
      (by calc 1 - ‖q‖ ≤ (1 - ‖q‖ ^ (n : ℕ)) * 1 := by linarith
            _ ≤ (1 - ‖q‖ ^ (n : ℕ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hn1 (by linarith))
  have hF_sum : Summable (Function.uncurry F) := hF_norm_sum.of_norm_bounded fun _ ↦ le_rfl
  have hrow_eq : ∀ n : ℕ+, ∑' k : ℕ+, F n k =
      1 / ((n : ℂ) * (Complex.exp (2 * Real.pi * (n : ℂ) * z) - 1)) := by
    intro n
    rw [logLambert_summand_eq_q, show Complex.exp (-2 * Real.pi * z) = q from rfl]
    have hqn : ‖q ^ (n : ℕ)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq n.ne_zero
    have hg : HasSum (fun m : ℕ ↦ (q ^ (n : ℕ)) ^ (m + 1) / (n : ℂ))
        (q ^ (n : ℕ) * ((1 - q ^ (n : ℕ))⁻¹ / (n : ℂ))) :=
      (((hasSum_geometric_of_norm_lt_one hqn).div_const (n : ℂ)).mul_left
        (q ^ (n : ℕ))).congr_fun fun m ↦ by rw [pow_succ', mul_div_assoc]
    have hg' := (hasSum_pnat_iff_hasSum_succ
      (f := fun k : ℕ ↦ (q ^ (n : ℕ)) ^ k / (n : ℂ))).mpr hg
    rw [((hg'.congr_fun fun k ↦ by simp [F, pow_mul]).tsum_eq)]
    have h1q : 1 - q ^ (n : ℕ) ≠ 0 := fun h0 ↦ hqn.ne (by rw [sub_eq_zero.mp h0 |>.symm, norm_one])
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    field_simp [h1q, hn0]
  have hcol_eq : ∀ k : ℕ+, ∑' n : ℕ+, F n k = -Complex.log (1 - q ^ (k : ℕ)) := by
    intro k
    have hqk : ‖q ^ (k : ℕ)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq k.ne_zero
    have hg := (hasSum_pnat_iff_hasSum_succ
      (f := fun n : ℕ ↦ (q ^ (k : ℕ)) ^ n / (n : ℂ))).mpr
      ((Complex.hasSum_taylorSeries_neg_log' hqk).congr_fun fun m ↦ by push_cast; rfl)
    refine (hg.congr_fun fun n ↦ ?_).tsum_eq
    dsimp only [F]; rw [← pow_mul, mul_comm (k : ℕ) (n : ℕ)]
  have hL_eq : logLambert z = ∑' k : ℕ+, -Complex.log (1 - q ^ (k : ℕ)) := by
    rw [logLambert_def]
    calc ∑' n : ℕ+, 1 / ((n : ℂ) * (Complex.exp (2 * Real.pi * (n : ℂ) * z) - 1))
        = ∑' n : ℕ+, ∑' k : ℕ+, F n k := tsum_congr fun n ↦ (hrow_eq n).symm
      _ = ∑' k : ℕ+, ∑' n : ℕ+, F n k := hF_sum.prod_symm.tsum_comm
      _ = ∑' k : ℕ+, -Complex.log (1 - q ^ (k : ℕ)) := tsum_congr hcol_eq
  have hlog_nat : Summable (fun m : ℕ ↦ Complex.log (1 - q ^ (m + 1))) :=
    (summable_pnat_iff_summable_succ (f := fun m : ℕ ↦ Complex.log (1 - q ^ m))).mp
      (by simpa using (hF_sum.prod_symm.prod.congr hcol_eq).neg)
  have hnegL : -logLambert z = ∑' m : ℕ, Complex.log (1 - q ^ (m + 1)) := by
    rw [hL_eq, ← tsum_neg]; simp only [neg_neg]
    exact tsum_pnat_eq_tsum_succ (f := fun m : ℕ ↦ Complex.log (1 - q ^ m))
  have h1_ne : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0 := fun m h0 ↦
    (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)).ne
      (by rw [← norm_pow, sub_eq_zero.mp h0 |>.symm, norm_one])
  have hexp_neg : Complex.exp (-logLambert z) = TauCeti.qPochhammerInf q q := by
    rw [hnegL, Complex.cexp_tsum_eq_tprod h1_ne hlog_nat, TauCeti.qPochhammerInf_def,
      tprod_eq_zero_mul' (f := fun m : ℕ ↦ 1 - q ^ (m + 1))
        (by simpa [pow_succ] using TauCeti.multipliable_one_sub_pow_mul hq q)]
    simp only [zero_add, pow_one]
    exact congrArg ((1 - q) * ·) (tprod_congr fun m ↦ by ring)
  rw [Complex.exp_neg] at hexp_neg
  exact inv_eq_iff_eq_inv.mp hexp_neg

/-- **Schlömilch--Ramanujan logarithmic Lambert reciprocity** on the open right half-plane
$\mathrm{Re}\,z > 0$: $L(z) - L(z^{-1}) = \frac{1}{2}\log z + \frac{\pi}{12}(z^{-1} - z)$. -/
theorem logLambert_sub_logLambert_inv {z : ℂ} (hz : 0 < z.re) :
    logLambert z - logLambert z⁻¹ = Complex.log z / 2 + (Real.pi / 12) * (z⁻¹ - z) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    simp only [U, Set.mem_ofPred_eq, add_re, smul_re] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simpa using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  have hU_inv : ∀ w ∈ U, w⁻¹ ∈ U := by
    intro w hw; simp only [U, Set.mem_ofPred_eq] at hw ⊢
    rw [Complex.inv_re]
    exact div_pos hw (Complex.normSq_pos.mpr fun h0 ↦ by simp [h0] at hw)
  let g : ℂ → ℂ := fun w ↦
    logLambert w - logLambert w⁻¹ - Complex.log w / 2 - (Real.pi / 12) * (w⁻¹ - w)
  have hg_diff : DifferentiableOn ℂ g U := by
    have hd_inv : DifferentiableOn ℂ (fun w : ℂ ↦ w⁻¹) U :=
      differentiableOn_inv.mono fun w hw h0 ↦ by simp [U, h0] at hw
    exact (((differentiableOn_logLambert.sub
      (differentiableOn_logLambert.comp hd_inv hU_inv)).sub
      ((DifferentiableOn.clog differentiableOn_id fun _ hw ↦ Or.inl hw).div_const 2)).sub
      ((hd_inv.sub differentiableOn_id).const_mul ((Real.pi : ℂ) / 12)))
  have hexp_g : ∀ w ∈ U, Complex.exp (g w) = 1 := by
    intro w hw
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [U, h0] at hw
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2pi_re : 0 < (2 * (Real.pi : ℂ) * w).re := by
      rw [show 2 * (Real.pi : ℂ) * w = ((2 * Real.pi : ℝ) : ℂ) * w by push_cast; ring,
        re_ofReal_mul]
      exact mul_pos (mul_pos two_pos Real.pi_pos) hw
    have heta := QSeries.inv_qPochhammerInf_cexp_neg_eq h2pi_re
    rw [show -(2 * (Real.pi : ℂ) * w) = -2 * Real.pi * w by ring,
      show -4 * (Real.pi : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * w) = -2 * Real.pi * w⁻¹ by
        field_simp [hpi, hw_ne]; ring,
      show 2 * (Real.pi : ℂ) * w / (2 * Real.pi) = w by field_simp [hpi],
      show w ^ ((1 : ℂ) / 2) = Complex.exp (Complex.log w / 2) by
        rw [Complex.cpow_def_of_ne_zero hw_ne]; congr 1; ring,
      show (Real.pi : ℂ) ^ 2 / (6 * (2 * (Real.pi : ℂ) * w)) -
        2 * (Real.pi : ℂ) * w / 24 = (Real.pi / 12) * (w⁻¹ - w) by
        field_simp [hpi, hw_ne]; ring,
      ← exp_logLambert_eq_inv_qPochhammerInf hw,
      ← exp_logLambert_eq_inv_qPochhammerInf (hU_inv w hw)] at heta
    dsimp only [g]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, Complex.exp_add, Complex.exp_add,
      Complex.exp_add, heta, Complex.exp_neg, Complex.exp_neg, Complex.exp_neg]
    have he1 := Complex.exp_ne_zero (Complex.log w / 2)
    have he2 := Complex.exp_ne_zero ((Real.pi / 12) * (w⁻¹ - w))
    have he3 := Complex.exp_ne_zero (logLambert w⁻¹)
    field_simp [he1, he2, he3]
  have hderiv_zero : ∀ w ∈ U, deriv g w = 0 := by
    intro w hw
    have hd_exp : HasDerivAt (fun u ↦ Complex.exp (g u)) (Complex.exp (g w) * deriv g w) w :=
      (hg_diff.differentiableAt (hU_open.mem_nhds hw)).hasDerivAt.cexp
    have hd_const : HasDerivAt (fun u ↦ Complex.exp (g u)) 0 w := by
      refine (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hw] with u hu using hexp_g u hu
    exact (mul_eq_zero.mp (hd_exp.unique hd_const)).resolve_left (Complex.exp_ne_zero _)
  have hgz : g z = 0 := by
    rw [hU_open.is_const_of_deriv_eq_zero hU_conv.isPreconnected hg_diff hderiv_zero hz
      (by simp [U] : (1 : ℂ) ∈ U)]
    simp [g]
  dsimp only [g] at hgz
  linear_combination hgz

end PaperLib.Complex

end ComplexLogLambert

namespace PaperLib.Real

/-- The real logarithmic Lambert series
$L_{\mathbb{R}}(x) = \sum_{n=1}^\infty \frac{1}{n(e^{2\pi n x} - 1)}$. -/
noncomputable def logLambert (x : ℝ) : ℝ :=
  ∑' n : ℕ+, 1 / ((n : ℝ) * (Real.exp (2 * Real.pi * (n : ℝ) * x) - 1))

/-- Explicit infinite-series definition of `PaperLib.Real.logLambert`. -/
theorem logLambert_def (x : ℝ) :
    logLambert x = ∑' n : ℕ+, 1 / ((n : ℝ) * (Real.exp (2 * Real.pi * (n : ℝ) * x) - 1)) := by rfl

@[simp, grind =]
theorem logLambert_zero : logLambert 0 = 0 := by simp [logLambert_def]

/-- For every real $x > 0$, the real logarithmic Lambert series is summable. -/
theorem summable_logLambert {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ+ ↦ 1 / ((n : ℝ) * (Real.exp (2 * Real.pi * (n : ℝ) * x) - 1))) :=
  _root_.Complex.summable_ofReal.mp <| (PaperLib.Complex.summable_logLambert (z := (x : ℂ))
    (by simpa using hx)).congr fun _ ↦ by push_cast [_root_.Complex.ofReal_exp]; rfl

end PaperLib.Real

namespace PaperLib.Complex

/-- Compatibility of `PaperLib.Real.logLambert` and `PaperLib.Complex.logLambert` for every
$x \in \mathbb{R}$. -/
@[simp, grind =]
theorem ofReal_logLambert (x : ℝ) :
    ((PaperLib.Real.logLambert x : ℝ) : ℂ) = logLambert (x : ℂ) := by
  rw [PaperLib.Real.logLambert_def, logLambert_def, _root_.Complex.ofReal_tsum]
  exact tsum_congr fun _ ↦ by push_cast [_root_.Complex.ofReal_exp]; rfl

end PaperLib.Complex

namespace PaperLib.Real

/-- **Real Schlömilch--Ramanujan logarithmic Lambert reciprocity** for $x > 0$:
$L_{\mathbb{R}}(x) - L_{\mathbb{R}}(x^{-1}) = \frac{1}{2}\ln x + \frac{\pi}{12}(x^{-1} - x)$. -/
theorem logLambert_sub_logLambert_inv {x : ℝ} (hx : 0 < x) :
    logLambert x - logLambert x⁻¹ = Real.log x / 2 + (Real.pi / 12) * (x⁻¹ - x) := by
  apply _root_.Complex.ofReal_injective
  push_cast
  rw [PaperLib.Complex.ofReal_logLambert, PaperLib.Complex.ofReal_logLambert,
    _root_.Complex.ofReal_inv, _root_.Complex.ofReal_log hx.le]
  exact PaperLib.Complex.logLambert_sub_logLambert_inv (by simpa using hx)

/-- **Divergence sharpness** of the real logarithmic Lambert series on $(-\infty, 0)$: for every
real $x < 0$, the series $\sum_{n=1}^\infty \frac{1}{n(e^{2\pi n x} - 1)}$ is not summable. -/
theorem not_summable_logLambert_of_neg {x : ℝ} (hx : x < 0) :
    ¬ Summable (fun n : ℕ+ ↦ 1 / ((n : ℝ) * (Real.exp (2 * Real.pi * (n : ℝ) * x) - 1))) := by
  intro hsum
  have hharm_pnat : Summable (fun n : ℕ+ ↦ 1 / (n : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum.neg
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have harg_neg : 2 * Real.pi * (n : ℝ) * x < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (mul_pos two_pos Real.pi_pos) hn_pos) hx
    have hexp_lt : Real.exp (2 * Real.pi * (n : ℝ) * x) < 1 := Real.exp_lt_one_iff.mpr harg_neg
    have hexp_pos : 0 < Real.exp (2 * Real.pi * (n : ℝ) * x) := Real.exp_pos _
    have heq : -(1 / ((n : ℝ) * (Real.exp (2 * Real.pi * (n : ℝ) * x) - 1))) =
        1 / ((n : ℝ) * (1 - Real.exp (2 * Real.pi * (n : ℝ) * x))) := by
      rw [← neg_div, show (-1 : ℝ) = -(1 : ℝ) by norm_num,
        show (n : ℝ) * (Real.exp (2 * Real.pi * (n : ℝ) * x) - 1) =
          -((n : ℝ) * (1 - Real.exp (2 * Real.pi * (n : ℝ) * x))) by ring, neg_div_neg_eq]
    rw [heq]
    exact one_div_le_one_div_of_le (mul_pos hn_pos (by linarith)) (by nlinarith)
  have h1 : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) := by
    simpa [one_div] using
      (summable_pnat_iff_summable_succ (f := fun m : ℕ ↦ 1 / (m : ℝ))).mp hharm_pnat
  exact _root_.Real.not_summable_natCast_inv
    ((summable_nat_add_iff 1 (f := fun m : ℕ ↦ (m : ℝ)⁻¹)).mp h1)

/-- Concrete divergence witness for the real logarithmic Lambert series at $x = -1$. -/
theorem not_summable_logLambert_neg_one :
    ¬ Summable (fun n : ℕ+ ↦ 1 / ((n : ℝ) * (Real.exp (2 * Real.pi * (n : ℝ) * (-1 : ℝ)) - 1))) :=
  not_summable_logLambert_of_neg neg_one_lt_zero

end PaperLib.Real
