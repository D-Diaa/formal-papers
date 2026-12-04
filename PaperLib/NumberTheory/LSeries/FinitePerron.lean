/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import TauCeti.Analysis.Complex.Rectangle
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic

/-!
# Finite Perron Inversion and Quantitative Rectangle Contour Shifting

This module develops effective truncated Perron inversion formulas at half-integer cutoffs
$x = N + 1/2$ and quantitative contour-shift bounds for Dirichlet series on vertical strips under
standard Lean axioms:

## Main definitions

* `PaperLib.LSeries.perronLeftFactor`: the left-edge growth factor $1 + \log T$ (for $q = 0$) or
  $1 + T^q / q$ (for $q \ne 0$), with positivity and specialization lemmas;
* `PaperLib.LSeries.verticalContourIntegral`: the normalized vertical line integral
  $(2\pi)^{-1} \int_{-T}^T f(d + it)\,dt$.

## Main results

* `PaperLib.LSeries.verticalContourIntegral_sub_eq_sum_residue_sub_horiz`: the rectangle residue
  formula expressing the difference between two vertical contour integrals in terms of interior
  residues and top/bottom horizontal edge integrals;
* `PaperLib.LSeries.exists_finitePerron_halfInt_uniform` and
  `PaperLib.LSeries.exists_finitePerron_halfInt`: uniform and fixed-parameter truncated Perron
  inversion formulas at $x = N + 1/2$ for Dirichlet series with polynomial coefficient bounds
  $\lVert a(n) \rVert \le C n^{\kappa - 1}$;
* `PaperLib.LSeries.exists_perron_rectangle_shift`: quantitative contour shift from
  $\mathrm{Re}(w) = c$ to $\mathrm{Re}(w) = b$ with explicit dependence on $x$, $T$, and the
  vertical growth exponent $q$;
* `PaperLib.LSeries.exists_powerSaving_of_perron_height_window` and
  `PaperLib.LSeries.exists_perron_subpower_halfInt`: height-window power-saving optimization and
  subpower remainder bounds $O(x^{b + \varepsilon})$ under vertical subpolynomial growth.

## References

* O. Perron, *Zur Theorie der Dirichletschen Reihen*, J. Reine Angew. Math. **134** (1908),
  95–143, `doi:10.1515/crll.1908.134.95`.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics **97**, Cambridge University Press, 2006,
  `doi:10.1017/cbo9780511618314`.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, American Mathematical
  Society, 2015, `doi:10.1090/gsm/163`, ISBN `9780821898543`.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986.
* H. Davenport, *Multiplicative Number Theory*, 2nd ed., Graduate Texts in Mathematics **74**,
  Springer, 1980, `doi:10.1007/978-1-4757-5927-3`.
-/

open Complex Filter Finset MeasureTheory Set
open scoped Interval Real Topology

namespace PaperLib.LSeries

/-! ### Left-edge growth factor and normalized vertical contour integrals -/

/-- Left-edge growth factor in Perron contour shifts: $1 + \log T$ for exponent $q = 0$ and
$1 + T^q / q$ for $q \ne 0$. -/
@[expose] public noncomputable def perronLeftFactor (q T : ℝ) : ℝ :=
  if q = 0 then 1 + Real.log T else 1 + T ^ q / q

/-- Definitional unfolding of `PaperLib.LSeries.perronLeftFactor`. -/
public theorem perronLeftFactor_def (q T : ℝ) :
    perronLeftFactor q T = if q = 0 then 1 + Real.log T else 1 + T ^ q / q :=
  rfl

/-- At $q = 0$, `PaperLib.LSeries.perronLeftFactor` evaluates to $1 + \log T$. -/
@[simp]
public theorem perronLeftFactor_zero (T : ℝ) : perronLeftFactor 0 T = 1 + Real.log T := by
  simp [perronLeftFactor_def]

/-- For $q \ne 0$, `PaperLib.LSeries.perronLeftFactor` evaluates to $1 + T^q / q$. -/
public theorem perronLeftFactor_of_ne_zero {q : ℝ} (hq : q ≠ 0) (T : ℝ) :
    perronLeftFactor q T = 1 + T ^ q / q := by
  simp [perronLeftFactor_def, hq]

/-- For $q \ge 0$ and $T \ge 1$, `PaperLib.LSeries.perronLeftFactor q T` is strictly positive. -/
public theorem perronLeftFactor_pos {q T : ℝ} (hq : 0 ≤ q) (hT : 1 ≤ T) :
    0 < perronLeftFactor q T := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · rw [perronLeftFactor_zero]; linarith [Real.log_nonneg hT]
  · rw [perronLeftFactor_of_ne_zero hq_pos.ne']
    have hdiv : 0 < T ^ q / q := div_pos (Real.rpow_pos_of_pos (by linarith) q) hq_pos
    linarith

/-- Normalized vertical contour integral $(2\pi)^{-1} \int_{-T}^T f(d + it)\,dt$ along the
vertical segment from $d - iT$ to $d + iT$. -/
@[expose] public noncomputable def verticalContourIntegral (f : ℂ → ℂ) (d T : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, f ((d : ℂ) + (t : ℂ) * Complex.I)

/-- Unapplied definitional equality for `PaperLib.LSeries.verticalContourIntegral`. -/
public theorem verticalContourIntegral_def (f : ℂ → ℂ) :
    verticalContourIntegral f = fun (d T : ℝ) ↦
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, f ((d : ℂ) + (t : ℂ) * Complex.I) :=
  rfl

/-- Applied definitional equality for `PaperLib.LSeries.verticalContourIntegral`. -/
public theorem verticalContourIntegral_apply (f : ℂ → ℂ) (d T : ℝ) :
    verticalContourIntegral f d T =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, f ((d : ℂ) + (t : ℂ) * Complex.I) :=
  rfl

/-! ### Rectangle residue theorem -/

/-- **Rectangle residue formula** relating two vertical contour integrals on $\mathrm{Re}(w) = c$
and $\mathrm{Re}(w) = b$ ($b < c$) over $[-T, T]$ ($T > 0$) to the sum of interior residues and
the horizontal edge integrals along $\mathrm{Im}(w) = \pm T$. -/
public theorem verticalContourIntegral_sub_eq_sum_residue_sub_horiz
    {g : ℂ → ℂ} {b c T : ℝ} {U : Set ℂ} {S : Finset ℂ}
    (hbc : b < c) (hT : 0 < T) (hU : IsOpen U)
    (hrect : Complex.Rectangle ((b : ℂ) - (T : ℂ) * Complex.I)
      ((c : ℂ) + (T : ℂ) * Complex.I) ⊆ U)
    (hS : ∀ ρ ∈ S, b < ρ.re ∧ ρ.re < c ∧ |ρ.im| < T)
    (hg : DifferentiableOn ℂ g (U \ (S : Set ℂ)))
    (hmero : ∀ ρ ∈ S, MeromorphicAt g ρ) :
    verticalContourIntegral g c T - verticalContourIntegral g b T =
      (∑ ρ ∈ S, TauCeti.Contour.residue g ρ) -
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ((∫ σ in b..c, g ((σ : ℂ) - (T : ℂ) * Complex.I)) -
            (∫ σ in b..c, g ((σ : ℂ) + (T : ℂ) * Complex.I)))) := by
  let z : ℂ := (b : ℂ) - (T : ℂ) * Complex.I
  let w : ℂ := (c : ℂ) + (T : ℂ) * Complex.I
  have hz_re : z.re = b := by simp [z]
  have hz_im : z.im = -T := by simp [z]
  have hw_re : w.re = c := by simp [w]
  have hw_im : w.im = T := by simp [w]
  have hmem_ioo : ∀ ρ ∈ S, ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := fun ρ hρ ↦ by
    obtain ⟨h1, h2, h3⟩ := hS ρ hρ; rw [hz_re, hw_re, hz_im, hw_im]; exact ⟨⟨h1, h2⟩, abs_lt.mp h3⟩
  have hoff_frontier : ∀ p ∈ frontier (Complex.Rectangle z w), p ∉ (S : Set ℂ) :=
    fun p hp hpS ↦ hp.2 ((@Complex.interior_rectangle z w (by rw [hz_re, hw_re]; exact hbc.le)
      (by rw [hz_im, hw_im]; linarith)).symm ▸ hmem_ioo p hpS)
  have hcont : ContinuousOn g (frontier (Complex.Rectangle z w)) :=
    hg.continuousOn.mono fun p hp ↦
      ⟨hrect ((Complex.isClosed_rectangle z w).frontier_subset hp), hoff_frontier p hp⟩
  have hint_rect := Complex.integral_rectBoundary hcont
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (f := g) (S := S) (U := U) hU hg (fun s hs _ ↦ hmero s hs)
    (Complex.isPiecewiseC1On_rectBoundary z w)
    (fun t _ ↦ hrect (Complex.rectBoundary_mem_rectangle t))
    (by rw [Complex.rectBoundary_zero, Complex.rectBoundary_four])
    (fun t _ ↦ hoff_frontier _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hrect)
  have hsum_wind : (∑ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 s *
      TauCeti.Contour.residue g s) = ∑ ρ ∈ S, TauCeti.Contour.residue g ρ :=
    Finset.sum_congr rfl fun ρ hρ ↦ by
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (hmem_ioo ρ hρ), one_mul]
  rw [hsum_wind, hint_rect] at hres
  simp only [hz_re, hz_im, hw_re, hw_im, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg,
    smul_eq_mul] at hres
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcomb : Complex.I * ((∫ t in (-T)..T, g ((c : ℂ) + (t : ℂ) * Complex.I)) -
      ∫ t in (-T)..T, g ((b : ℂ) + (t : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * (∑ ρ ∈ S, TauCeti.Contour.residue g ρ) -
        ((∫ x in b..c, g ((x : ℂ) - (T : ℂ) * Complex.I)) -
          (∫ x in b..c, g ((x : ℂ) + (T : ℂ) * Complex.I))) := by linear_combination hres
  rw [verticalContourIntegral_apply, verticalContourIntegral_apply]; push_cast; rw [← mul_sub]
  have hI : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.I = (2 * (Real.pi : ℂ))⁻¹ := by field_simp
  calc
    (2 * (Real.pi : ℂ))⁻¹ * ((∫ t in (-T)..T, g ((c : ℂ) + (t : ℂ) * Complex.I)) -
        ∫ t in (-T)..T, g ((b : ℂ) + (t : ℂ) * Complex.I))
        = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            (Complex.I * ((∫ t in (-T)..T, g ((c : ℂ) + (t : ℂ) * Complex.I)) -
              ∫ t in (-T)..T, g ((b : ℂ) + (t : ℂ) * Complex.I))) := by rw [← mul_assoc, hI]
    _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (2 * (Real.pi : ℂ) * Complex.I * (∑ ρ ∈ S, TauCeti.Contour.residue g ρ) -
            ((∫ x in b..c, g ((x : ℂ) - (T : ℂ) * Complex.I)) -
              (∫ x in b..c, g ((x : ℂ) + (T : ℂ) * Complex.I)))) := by rw [hcomb]
    _ = (∑ ρ ∈ S, TauCeti.Contour.residue g ρ) -
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ((∫ x in b..c, g ((x : ℂ) - (T : ℂ) * Complex.I)) -
              (∫ x in b..c, g ((x : ℂ) + (T : ℂ) * Complex.I))) := by
          rw [mul_sub, inv_mul_cancel_left₀ h2piI]

/-! ### Finite Perron inversion at half-integers -/

private lemma ofReal_div_natCast_cpow {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) (w : ℂ) :
    ((x / (n : ℝ) : ℝ) : ℂ) ^ w = (x : ℂ) ^ w / (n : ℂ) ^ w := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hxn_pos : 0 < x / (n : ℝ) := div_pos hx hn_pos
  rw [← Complex.ofReal_natCast n,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxn_pos.ne') w,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') w,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne') w,
    ← Complex.ofReal_log hxn_pos.le, ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hn_pos.le,
    Real.log_div hx.ne' hn_pos.ne', Complex.ofReal_sub, sub_mul, Complex.exp_sub]

private lemma verticalContourIntegral_perron_eq_tsum {κ c C x T : ℝ} {a : ℕ → ℂ}
    (hc : 0 < c) (hκc : κ < c) (hC : 0 ≤ C) (hx : 0 < x) (hT : 0 ≤ T)
    (ha : ∀ n, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ (κ - 1)) :
    verticalContourIntegral (fun w ↦ LSeries a w * (x : ℂ) ^ w / w) c T =
      ∑' n : ℕ, a n * TauCeti.truncatedPerronKernel (x / n) c T ∧
    Summable (fun n : ℕ ↦ a n * TauCeti.truncatedPerronKernel (x / n) c T) := by
  let F : ℕ → ℝ → ℂ := fun n t ↦ a n * TauCeti.perronIntegrand (x / n) c t
  have hF_eq : ∀ (n : ℕ) (t : ℝ),
      LSeries.term a ((c : ℂ) + (t : ℂ) * Complex.I) n *
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
            ((c : ℂ) + (t : ℂ) * Complex.I)) = F n t := fun n t ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · rw [LSeries.term_of_ne_zero hn]; dsimp only [F]
      rw [TauCeti.perronIntegrand_def, ofReal_div_natCast_cpow hx (Nat.pos_of_ne_zero hn)]; ring
  have hsum_pw : ∀ t : ℝ, LSeries a ((c : ℂ) + (t : ℂ) * Complex.I) *
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I) =
      ∑' n : ℕ, F n t := fun t ↦ by
    have hs : Summable (LSeries.term a ((c : ℂ) + (t : ℂ) * Complex.I)) :=
      LSeriesSummable_of_le_const_mul_rpow (x := κ) (by simpa using hκc)
        ⟨C, fun n hn ↦ ha n (Nat.one_le_iff_ne_zero.mpr hn)⟩
    rw [mul_div_assoc, LSeries, ← Summable.tsum_mul_right _ hs]
    exact tsum_congr fun n ↦ hF_eq n t
  let μ : Measure ℝ := volume.restrict (Ioc (-T) T)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · exact (integrable_zero ℝ ℂ μ).congr (Filter.Eventually.of_forall fun t ↦ by simp [F])
    · exact (continuous_const.mul (TauCeti.continuous_perronIntegrand
        (div_ne_zero hx.ne' (Nat.cast_ne_zero.mpr hn)) hc.ne')).integrableOn_Ioc
  have hF_norm_sum : Summable (fun n : ℕ ↦ ∫ t, ‖F n t‖ ∂μ) := by
    have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(1 + c - κ))) := by
      rw [Real.summable_nat_rpow]; linarith
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hp.mul_left (C * (2 * T * x ^ c / c)))
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [F, Nat.cast_zero, div_zero, TauCeti.perronIntegrand_zero, mul_zero,
        norm_zero, integral_zero]; positivity
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hxn_pos : 0 < x / (n : ℝ) := div_pos hx hn_pos
      have hpt : ∀ t ∈ Ioc (-T) T, ‖F n t‖ ≤ ‖a n‖ * ((x / (n : ℝ)) ^ c / c) := fun t _ ↦ by
        dsimp only [F]; rw [norm_mul, TauCeti.norm_perronIntegrand hxn_pos c t]
        have hsqrt : c ≤ Real.sqrt (c ^ 2 + t ^ 2) :=
          Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg t))
        gcongr
      have hint_le : ∫ t, ‖F n t‖ ∂μ ≤ (2 * T) * (‖a n‖ * ((x / (n : ℝ)) ^ c / c)) := by
        have hconst : ∫ _ in Ioc (-T) T, ‖a n‖ * ((x / (n : ℝ)) ^ c / c) =
            (2 * T) * (‖a n‖ * ((x / (n : ℝ)) ^ c / c)) := by
          rw [MeasureTheory.integral_const, Measure.real_def, Measure.restrict_apply_univ,
            Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), sub_neg_eq_add, two_mul,
            smul_eq_mul]
        rw [← hconst]
        exact MeasureTheory.integral_mono_ae (hF_int n).norm (integrable_const _)
          (ae_restrict_of_forall_mem measurableSet_Ioc hpt)
      refine hint_le.trans ?_; rw [Real.div_rpow hx.le hn_pos.le]
      have ha_n := ha n (Nat.one_le_iff_ne_zero.mpr hn)
      calc
        (2 * T) * (‖a n‖ * (x ^ c / (n : ℝ) ^ c / c))
            ≤ (2 * T) * ((C * (n : ℝ) ^ (κ - 1)) * (x ^ c / (n : ℝ) ^ c / c)) := by gcongr
        _ = C * (2 * T * x ^ c / c) * ((n : ℝ) ^ (κ - 1) / (n : ℝ) ^ c) := by ring
        _ = C * (2 * T * x ^ c / c) * (n : ℝ) ^ (-(1 + c - κ)) := by
              congr 1; rw [← Real.rpow_sub hn_pos]; ring_nf
  have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  have htsum_int : (∫ t in (-T)..T, ∑' n : ℕ, F n t) = ∑' n : ℕ, ∫ t in (-T)..T, F n t := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
    exact tsum_congr fun n ↦ (intervalIntegral.integral_of_le (by linarith)).symm
  have hterm_eq : ∀ n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F n t) =
      a n * TauCeti.truncatedPerronKernel (x / n) c T := fun n ↦ by
    dsimp only [F]; rw [intervalIntegral.integral_const_mul,
      TauCeti.truncatedPerronKernel_def]; ring
  have hs1 : Summable (fun n : ℕ ↦ ∫ t in (-T)..T, F n t) := by
    convert hhas.summable using 1; ext n; exact intervalIntegral.integral_of_le (by linarith)
  refine ⟨?_, ?_⟩
  · rw [verticalContourIntegral_apply, intervalIntegral.integral_congr fun t _ ↦ hsum_pw t,
      htsum_int, ← hs1.tsum_mul_left]
    exact tsum_congr hterm_eq
  · convert hs1.mul_left (((2 * Real.pi : ℝ) : ℂ)⁻¹) using 1; ext n; exact (hterm_eq n).symm

private lemma tsum_mul_perronStep_halfInt (a : ℕ → ℂ) (N : ℕ) :
    let x : ℝ := (N : ℝ) + 1 / 2
    (∑' n : ℕ, a n * TauCeti.perronStep (x / n)) = ∑ n ∈ Finset.Icc 1 N, a n ∧
    Summable (fun n : ℕ ↦ a n * TauCeti.perronStep (x / n)) := by
  intro x
  have hsupport : ∀ n : ℕ, n ∉ Finset.Icc 1 N → a n * TauCeti.perronStep (x / n) = 0 :=
    fun n hn ↦ by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with hn0 | hnN
    · have : n = 0 := by omega
      subst this; simp
    · have hlt : x / (n : ℝ) < 1 := by
        rw [div_lt_one (by exact_mod_cast (by omega : 0 < n))]
        have h1 : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
        push_cast at h1; dsimp only [x]; linarith
      rw [TauCeti.perronStep_of_lt_one hlt, mul_zero]
  refine ⟨?_, summable_of_ne_finset_zero hsupport⟩
  rw [tsum_eq_sum hsupport]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hgt : 1 < x / (n : ℝ) := by
    rw [one_lt_div (Nat.cast_pos.mpr hn.1)]
    have h1 : (n : ℝ) ≤ N := Nat.cast_le.mpr hn.2; dsimp only [x]; linarith
  rw [TauCeti.perronStep_of_one_lt hgt, mul_one]

private lemma abs_log_div_ge_of_mem_Ioo {x : ℝ} (hx : 0 < x) {n : ℕ}
    (hn_pos : 0 < (n : ℝ)) (hn_lt : (n : ℝ) < 3 * x) (hne : (n : ℝ) ≠ x) :
    |x - (n : ℝ)| / (3 * x) ≤ |Real.log (x / (n : ℝ))| := by
  have hxn_pos : 0 < x / (n : ℝ) := div_pos hx hn_pos
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : 1 - (n : ℝ) / x ≤ Real.log (x / (n : ℝ)) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hxn_pos)
      rw [Real.log_inv, inv_div] at hinv; linarith
    have h2 : (x - (n : ℝ)) / (3 * x) ≤ 1 - (n : ℝ) / x := by
      have hsub : 1 - (n : ℝ) / x = (x - (n : ℝ)) / x := by field_simp
      rw [hsub]; gcongr; linarith
    rw [abs_of_pos (sub_pos.mpr hlt)]; exact (h2.trans h1).trans (le_abs_self _)
  · have h1 : Real.log (x / (n : ℝ)) ≤ x / (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hxn_pos
    have h2 : x / (n : ℝ) - 1 ≤ -(((n : ℝ) - x) / (3 * x)) := by
      have hsub : x / (n : ℝ) - 1 = -(((n : ℝ) - x) / (n : ℝ)) := by field_simp; ring
      rw [hsub, neg_le_neg_iff]; gcongr
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)]
    exact (le_neg.mpr (h1.trans h2)).trans (neg_le_abs _)

private lemma abs_log_div_ge_log_two_of_notMem {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n)
    (hnot : n ∉ Finset.Ioo ⌊x / 2⌋₊ ⌈2 * x⌉₊) :
    Real.log 2 ≤ |Real.log (x / (n : ℝ))| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
  rcases hnot with hle | hge
  · have hn_le : (n : ℝ) ≤ x / 2 := (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
    exact (Real.log_le_log zero_lt_two ((le_div_iff₀ hn_pos).mpr (by linarith))).trans
      (le_abs_self _)
  · have hn_ge : 2 * x ≤ (n : ℝ) := (Nat.le_ceil (2 * x)).trans (Nat.cast_le.mpr hge)
    have hlog : Real.log (x / (n : ℝ)) ≤ -Real.log 2 := by
      rw [← Real.log_inv]
      exact Real.log_le_log (div_pos hx hn_pos) ((div_le_iff₀ hn_pos).mpr (by linarith))
    exact (le_neg.mpr hlog).trans (neg_le_abs _)

private lemma sum_inv_range_add_half_le {N : ℕ} (hN_pos : 0 < N) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) ≤ 3 + Real.log N := by
  rw [← Finset.sum_range_add_sum_Ico _ hN_pos, Finset.range_one, Finset.sum_singleton]
  have hharm : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log N := by
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h; simpa [one_div] using h
  have hico : ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + 1 / 2) ≤
      ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) :=
    (Finset.sum_le_sum fun k hk ↦ by
      have : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Ico.mp hk).1; gcongr; linarith).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega)
        (fun _ _ _ ↦ by positivity))
  have h0 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1 / 2) = 2 := by norm_num
  linarith

private lemma sum_inv_abs_sub_halfInt_le {N : ℕ} (hN : 2 ≤ N) :
    let x : ℝ := (N : ℝ) + 1 / 2
    ∑ n ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / |x - (n : ℝ)| ≤
      (6 * (Real.log 2)⁻¹ + 2) * Real.log x := by
  intro x
  have hsplit : Finset.Icc 1 (2 * N) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N)) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft_eq : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / |x - (n : ℝ)| =
      ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) :=
    Finset.sum_nbij' (fun n ↦ N - n) (fun k ↦ N - k)
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn; omega)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; omega)
      (fun n hn ↦ by
        rw [Finset.mem_Icc] at hn
        have hcast : ((N - n : ℕ) : ℝ) = (N : ℝ) - (n : ℝ) := Nat.cast_sub hn.2
        have hn_le : (n : ℝ) ≤ N := Nat.cast_le.mpr hn.2
        dsimp only [x]; rw [abs_of_pos (by linarith), hcast]; ring_nf)
  have hright_eq : ∑ n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / |x - (n : ℝ)| =
      ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) :=
    Finset.sum_nbij' (fun n ↦ n - (N + 1)) (fun k ↦ N + 1 + k)
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn; omega)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; omega)
      (fun n hn ↦ by
        rw [Finset.mem_Icc] at hn
        have hcast : ((n - (N + 1) : ℕ) : ℝ) = (n : ℝ) - ((N + 1 : ℕ) : ℝ) := Nat.cast_sub hn.1
        push_cast at hcast
        have h1 : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn.1; push_cast at h1
        dsimp only [x]; rw [abs_of_neg (by linarith), hcast]; ring_nf)
  have hhalf := sum_inv_range_add_half_le (by omega : 0 < N)
  have hlogN_le : Real.log N ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by dsimp only [x]; linarith)
  have h1_le : 1 ≤ (Real.log 2)⁻¹ * Real.log x := by
    have h2_le : Real.log 2 ≤ Real.log x :=
      (Real.log_le_log zero_lt_two (by exact_mod_cast hN)).trans hlogN_le
    rw [← div_eq_inv_mul, le_div_iff₀ (Real.log_pos one_lt_two)]; linarith
  calc
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / |x - (n : ℝ)| +
        ∑ n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / |x - (n : ℝ)|
        ≤ (3 + Real.log N) + (3 + Real.log N) := by rw [hleft_eq, hright_eq]; linarith
    _ = 6 * 1 + 2 * Real.log N := by ring
    _ ≤ 6 * ((Real.log 2)⁻¹ * Real.log x) + 2 * Real.log x := by gcongr
    _ = (6 * (Real.log 2)⁻¹ + 2) * Real.log x := by ring

/-- **Uniform finite Perron inversion at half-integers.** Given parameter bounds
$c_{\max} > 0$, $K \ge 0$, and $\delta > 0$, there exists an explicit constant $M > 0$ such that
for all $c \in (0, c_{\max}]$, $\lvert \kappa \rvert \le K$ with $c - \kappa \ge \delta$, all
sequences $a$ with $\lVert a(n) \rVert \le C n^{\kappa - 1}$ ($n \ge 1$), all $N \ge 2$ with
$x = N + 1/2$, and all $T \ge 2$,
$$\left\lVert \sum_{n=1}^N a(n) -
  \frac{1}{2\pi} \int_{-T}^T L(a, c + it)\,\frac{x^{c+it}}{c+it}\,dt \right\rVert
  \le \frac{M C (x^c + x^\kappa \log x)}{T}.$$ -/
public theorem exists_finitePerron_halfInt_uniform
    {c_max K δ : ℝ} (hδ : 0 < δ) :
    ∃ M > 0, ∀ (c κ : ℝ), 0 < c → c ≤ c_max → |κ| ≤ K → δ ≤ c - κ →
      ∀ (C : ℝ), 0 ≤ C → ∀ (a : ℕ → ℂ),
        (∀ n, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ (κ - 1)) →
        ∀ (N : ℕ), 2 ≤ N → ∀ (T : ℝ), 2 ≤ T →
          let x : ℝ := (N : ℝ) + 1 / 2
          ‖(∑ n ∈ Finset.Icc 1 N, a n) -
            verticalContourIntegral
              (fun w ↦ LSeries a w * (x : ℂ) ^ w / w) c T‖ ≤
            M * C * (x ^ c + x ^ κ * Real.log x) / T := by
  let M₁ : ℝ := (∑' n : ℕ, (n : ℝ) ^ (-(1 + δ))) / (Real.pi * Real.log 2)
  let M₂ : ℝ := (3 ^ (K + 2) * 2 ^ c_max / Real.pi) * (6 * (Real.log 2)⁻¹ + 2)
  have hM₁_nn : 0 ≤ M₁ := div_nonneg (tsum_nonneg fun n ↦ Real.rpow_nonneg n.cast_nonneg _)
    (mul_nonneg Real.pi_pos.le (Real.log_nonneg one_le_two))
  have hM₂_nn : 0 ≤ M₂ := by positivity
  refine ⟨M₁ + M₂ + 1, by linarith, fun c κ hc hc_le hκ_le hδ_le C hC a ha N hN T hT ↦ ?_⟩
  let x : ℝ := (N : ℝ) + 1 / 2
  have hx_def : x = (N : ℝ) + 1 / 2 := rfl
  have hx_ge : (5 / 2 : ℝ) ≤ x := by have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  obtain ⟨hvert_eq, hsum_kern⟩ :=
    verticalContourIntegral_perron_eq_tsum hc (by linarith) hC hx_pos (by linarith : 0 ≤ T) ha
  obtain ⟨hstep_eq, hsum_step⟩ := tsum_mul_perronStep_halfInt a N
  change ‖(∑ n ∈ Finset.Icc 1 N, a n) -
      verticalContourIntegral (fun w ↦ LSeries a w * (x : ℂ) ^ w / w) c T‖ ≤
    (M₁ + M₂ + 1) * C * (x ^ c + x ^ κ * Real.log x) / T
  rw [hvert_eq]
  have hstep_eq' : (∑' n : ℕ, a n * TauCeti.perronStep (x / n)) = ∑ n ∈ Finset.Icc 1 N, a n :=
    hstep_eq
  rw [← hstep_eq', ← hsum_step.tsum_sub hsum_kern]
  let A : Finset ℕ := Finset.Ioo ⌊x / 2⌋₊ ⌈2 * x⌉₊
  let err : ℕ → ℝ := fun n ↦
    ‖a n‖ * ‖TauCeti.truncatedPerronKernel (x / n) c T - TauCeti.perronStep (x / n)‖
  have houter_bound : ∀ n : ℕ, n ∉ A →
      err n ≤ (C * x ^ c / (Real.pi * Real.log 2 * T)) * (n : ℝ) ^ (-(1 + δ)) := by
    intro n hnot
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [err, Nat.cast_zero, div_zero, TauCeti.truncatedPerronKernel_zero,
        TauCeti.perronStep_of_lt_one zero_lt_one, sub_zero, norm_zero, mul_zero]
      positivity
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hxn_ne1 : x / (n : ℝ) ≠ 1 := fun heq ↦ by
        rw [div_eq_one_iff_eq hn_pos.ne', hx_def] at heq
        have h2 : (2 * N + 1 : ℝ) = (2 * n : ℝ) := by linarith
        have h2N : 2 * N + 1 = 2 * n := Nat.cast_injective (R := ℝ) (by push_cast; exact h2)
        omega
      have hkern := TauCeti.norm_truncatedPerronKernel_sub_step_le
        (div_pos hx_pos hn_pos) hxn_ne1 hc hT_pos
      have hlog_ge := abs_log_div_ge_log_two_of_notMem hx_pos hn1 hnot
      have hpow_le : (n : ℝ) ^ (κ - 1 - c) ≤ (n : ℝ) ^ (-(1 + δ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      dsimp only [err]
      calc
        ‖a n‖ * ‖TauCeti.truncatedPerronKernel (x / n) c T - TauCeti.perronStep (x / n)‖
            ≤ (C * (n : ℝ) ^ (κ - 1)) *
                ((x / (n : ℝ)) ^ c / (Real.pi * T * Real.log 2)) := by
                  refine mul_le_mul (ha n hn1) (hkern.trans ?_) (norm_nonneg _) (by positivity)
                  gcongr
        _ = (C * x ^ c / (Real.pi * Real.log 2 * T)) *
              ((n : ℝ) ^ (κ - 1) / (n : ℝ) ^ c) := by
              rw [Real.div_rpow hx_pos.le hn_pos.le]; ring
        _ = (C * x ^ c / (Real.pi * Real.log 2 * T)) * (n : ℝ) ^ (κ - 1 - c) := by
              rw [← Real.rpow_sub hn_pos]
        _ ≤ (C * x ^ c / (Real.pi * Real.log 2 * T)) * (n : ℝ) ^ (-(1 + δ)) := by gcongr
  have hp_sum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(1 + δ))) := by
    rw [Real.summable_nat_rpow]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htail_bd : ∀ n : ℕ, (if n ∈ A then 0 else err n) ≤
      (C * x ^ c / (Real.pi * Real.log 2 * T)) * (n : ℝ) ^ (-(1 + δ)) := fun n ↦ by
    split_ifs with hmem
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg n.cast_nonneg _)
    · exact houter_bound n hmem
  have htail_sum : Summable (fun n : ℕ ↦ if n ∈ A then 0 else err n) :=
    Summable.of_nonneg_of_le (fun n ↦ by dsimp only [err]; split_ifs <;> positivity)
      htail_bd (hp_sum.mul_left (C * x ^ c / (Real.pi * Real.log 2 * T)))
  have hfin_sum : Summable (fun n : ℕ ↦ if n ∈ A then err n else 0) :=
    summable_of_ne_finset_zero (s := A) fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn
  have herr_sum : Summable err := by
    convert hfin_sum.add htail_sum using 1; ext n; split_ifs <;> ring
  have hnorm_tsum : ‖∑' n : ℕ, (a n * TauCeti.perronStep (x / n) -
      a n * TauCeti.truncatedPerronKernel (x / n) c T)‖ ≤ ∑' n : ℕ, err n :=
    (norm_tsum_le_tsum_norm (herr_sum.congr fun n ↦ by
      rw [← mul_sub, norm_mul, norm_sub_rev])).trans_eq
      (tsum_congr fun n ↦ by rw [← mul_sub, norm_mul, norm_sub_rev])
  have hsplit_err : (∑' n : ℕ, err n) =
      (∑ n ∈ A, err n) + (∑' n : ℕ, if n ∈ A then 0 else err n) := by
    have hdecomp : err = fun n : ℕ ↦ (if n ∈ A then err n else 0) +
        (if n ∈ A then 0 else err n) := funext fun n ↦ by split_ifs <;> ring
    conv_lhs => rw [hdecomp]
    rw [hfin_sum.tsum_add htail_sum]
    congr 1
    rw [tsum_eq_sum (s := A) fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left_iff.mpr fun h ↦ absurd hn h
  have htail_le : (∑' n : ℕ, if n ∈ A then 0 else err n) ≤ M₁ * C * x ^ c / T := by
    have h1 := htail_sum.tsum_le_tsum htail_bd
      (hp_sum.mul_left (C * x ^ c / (Real.pi * Real.log 2 * T)))
    rw [tsum_mul_left] at h1; refine h1.trans_eq ?_; dsimp only [M₁]; ring
  have hA_sub : A ⊆ Finset.Icc 1 (2 * N) := fun n hn ↦ by
    rw [Finset.mem_Ioo] at hn
    have hceil : ⌈2 * x⌉₊ = 2 * N + 1 := by
      have h2x : 2 * x = ((2 * N + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [h2x, Nat.ceil_natCast]
    have hfloor_ge : 1 ≤ ⌊x / 2⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by linarith)
    rw [hceil] at hn; rw [Finset.mem_Icc]; omega
  have hinner_le : (∑ n ∈ A, err n) ≤ M₂ * C * (x ^ κ * Real.log x) / T := by
    have hterm_inner : ∀ n ∈ A, err n ≤
        (3 ^ (K + 2) * 2 ^ c_max / Real.pi) * C * (x ^ κ / T) * (1 / |x - (n : ℝ)|) := by
      intro n hn
      have hnIcc := hA_sub hn
      rw [Finset.mem_Icc] at hnIcc; rw [Finset.mem_Ioo] at hn
      have hn1 : 1 ≤ n := hnIcc.1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hxn_pos : 0 < x / (n : ℝ) := div_pos hx_pos hn_pos
      have hn_gt : x / 2 < (n : ℝ) :=
        (Nat.lt_floor_add_one (x / 2)).trans_le (by exact_mod_cast hn.1)
      have hn_lt : (n : ℝ) < 3 * x := by
        have hle2N : (n : ℝ) ≤ 2 * N := by exact_mod_cast hnIcc.2
        linarith
      have hne_x : (n : ℝ) ≠ x := fun heq ↦ by
        have h2 : (2 * N + 1 : ℕ) = 2 * n := Nat.cast_injective (R := ℝ) (by push_cast; linarith)
        omega
      have hkern := TauCeti.norm_truncatedPerronKernel_sub_step_le hxn_pos
        (fun h ↦ hne_x ((div_eq_one_iff_eq hn_pos.ne').mp h).symm) hc hT_pos
      have hlog_ge := abs_log_div_ge_of_mem_Ioo hx_pos hn_pos hn_lt hne_x
      have hxn_pow : (x / (n : ℝ)) ^ c ≤ 2 ^ c_max :=
        (Real.rpow_le_rpow hxn_pos.le ((div_le_iff₀ hn_pos).mpr (by linarith)) hc.le).trans
          (Real.rpow_le_rpow_of_exponent_le one_le_two hc_le)
      have hn_pow : (n : ℝ) ^ (κ - 1) ≤ 3 ^ (K + 1) * x ^ (κ - 1) := by
        rcases le_or_gt 0 (κ - 1) with hkm | hkm
        · have hκ_bd : κ - 1 ≤ K + 1 := by linarith [(abs_le.mp hκ_le).2]
          calc
            (n : ℝ) ^ (κ - 1) ≤ (3 * x) ^ (κ - 1) := Real.rpow_le_rpow hn_pos.le hn_lt.le hkm
            _ = 3 ^ (κ - 1) * x ^ (κ - 1) := Real.mul_rpow (by norm_num) hx_pos.le
            _ ≤ 3 ^ (K + 1) * x ^ (κ - 1) := mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) hκ_bd)
                  (Real.rpow_nonneg hx_pos.le _)
        · have hκ_bd : 1 - κ ≤ K + 1 := by linarith [(abs_le.mp hκ_le).1]
          have hinv_le : (x / 2) ^ (κ - 1) = 2 ^ (1 - κ) * x ^ (κ - 1) := by
            rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by norm_num),
              ← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num)]; ring_nf
          calc
            (n : ℝ) ^ (κ - 1) ≤ (x / 2) ^ (κ - 1) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hn_gt.le hkm.le
            _ = 2 ^ (1 - κ) * x ^ (κ - 1) := hinv_le
            _ ≤ 3 ^ (K + 1) * x ^ (κ - 1) := mul_le_mul_of_nonneg_right
                ((Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)).trans
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) hκ_bd))
                (Real.rpow_nonneg hx_pos.le _)
      have hx_rpow : x ^ (κ - 1) * x = x ^ κ := by
        conv_rhs => rw [show κ = (κ - 1) + 1 by ring]
        rw [Real.rpow_add hx_pos, Real.rpow_one]
      have habs_pos : 0 < |x - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne_x.symm)
      dsimp only [err]
      calc
        ‖a n‖ * ‖TauCeti.truncatedPerronKernel (x / n) c T - TauCeti.perronStep (x / n)‖
            ≤ (C * (n : ℝ) ^ (κ - 1)) *
                ((x / (n : ℝ)) ^ c / (Real.pi * T * |Real.log (x / (n : ℝ))|)) := by
                  gcongr; exact ha n hn1
        _ ≤ (C * (3 ^ (K + 1) * x ^ (κ - 1))) *
              (2 ^ c_max / (Real.pi * T * (|x - (n : ℝ)| / (3 * x)))) := by gcongr
        _ = (3 ^ (K + 2) * 2 ^ c_max / Real.pi) * C * ((x ^ (κ - 1) * x) / T) *
            (1 / |x - (n : ℝ)|) := by
              have h3 : (3 : ℝ) ^ (K + 2) = 3 ^ (K + 1) * 3 := by
                rw [show K + 2 = (K + 1) + 1 by ring, Real.rpow_add (by norm_num), Real.rpow_one]
              rw [h3]; field_simp
        _ = (3 ^ (K + 2) * 2 ^ c_max / Real.pi) * C * (x ^ κ / T) *
            (1 / |x - (n : ℝ)|) := by rw [hx_rpow]
    calc
      ∑ n ∈ A, err n
          ≤ ∑ n ∈ A, (3 ^ (K + 2) * 2 ^ c_max / Real.pi) * C * (x ^ κ / T) *
              (1 / |x - (n : ℝ)|) := Finset.sum_le_sum hterm_inner
      _ = (3 ^ (K + 2) * 2 ^ c_max / Real.pi) * C * (x ^ κ / T) *
            ∑ n ∈ A, (1 / |x - (n : ℝ)|) := by rw [← Finset.mul_sum]
      _ ≤ (3 ^ (K + 2) * 2 ^ c_max / Real.pi) * C * (x ^ κ / T) *
            ((6 * (Real.log 2)⁻¹ + 2) * Real.log x) := by
              gcongr
              exact (Finset.sum_le_sum_of_subset_of_nonneg hA_sub
                (fun _ _ _ ↦ by positivity)).trans (sum_inv_abs_sub_halfInt_le hN)
      _ = M₂ * C * (x ^ κ * Real.log x) / T := by dsimp only [M₂]; ring
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hterm1_nn : 0 ≤ C * x ^ c / T := by positivity
  have hterm2_nn : 0 ≤ C * (x ^ κ * Real.log x) / T := by positivity
  calc
    ‖∑' n : ℕ, (a n * TauCeti.perronStep (x / n) -
        a n * TauCeti.truncatedPerronKernel (x / n) c T)‖
        ≤ (∑ n ∈ A, err n) + (∑' n : ℕ, if n ∈ A then 0 else err n) :=
          hnorm_tsum.trans_eq hsplit_err
    _ ≤ M₂ * C * (x ^ κ * Real.log x) / T + M₁ * C * x ^ c / T := add_le_add hinner_le htail_le
    _ = M₁ * (C * x ^ c / T) + M₂ * (C * (x ^ κ * Real.log x) / T) := by ring
    _ ≤ (M₁ + M₂ + 1) * (C * x ^ c / T) +
          (M₁ + M₂ + 1) * (C * (x ^ κ * Real.log x) / T) := by gcongr <;> linarith
    _ = (M₁ + M₂ + 1) * C * (x ^ c + x ^ κ * Real.log x) / T := by ring

/-- **Fixed-parameter finite Perron inversion at half-integers.** For any $\kappa, c \in \mathbb{R}$
with $\max(0, \kappa) < c$, there exists $M > 0$ such that for all sequences $a$ with
$\lVert a(n) \rVert \le C n^{\kappa - 1}$ ($n \ge 1$), all $N \ge 2$ with $x = N + 1/2$, and all
$T \ge 2$,
$$\left\lVert \sum_{n=1}^N a(n) -
  \frac{1}{2\pi} \int_{-T}^T L(a, c + it)\,\frac{x^{c+it}}{c+it}\,dt \right\rVert
  \le \frac{M C (x^c + x^\kappa \log x)}{T}.$$ -/
public theorem exists_finitePerron_halfInt {κ c : ℝ} (hκc : max 0 κ < c) :
    ∃ M > 0, ∀ (C : ℝ), 0 ≤ C → ∀ (a : ℕ → ℂ),
      (∀ n, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ (κ - 1)) →
      ∀ (N : ℕ), 2 ≤ N → ∀ (T : ℝ), 2 ≤ T →
        let x : ℝ := (N : ℝ) + 1 / 2
        ‖(∑ n ∈ Finset.Icc 1 N, a n) -
          verticalContourIntegral (fun w ↦ LSeries a w * (x : ℂ) ^ w / w) c T‖ ≤
          M * C * (x ^ c + x ^ κ * Real.log x) / T := by
  have hc : 0 < c := lt_of_le_of_lt (le_max_left _ _) hκc
  have hδ : 0 < c - κ := sub_pos.mpr (lt_of_le_of_lt (le_max_right _ _) hκc)
  obtain ⟨M, hM, hbd⟩ := exists_finitePerron_halfInt_uniform (c_max := c) (K := |κ|) hδ
  exact ⟨M, hM, fun C hC a ha N hN T hT ↦ hbd c κ hc le_rfl le_rfl le_rfl C hC a ha N hN T hT⟩

/-! ### Quantitative contour shift on a rectangle -/

private lemma one_add_rpow_sub_one_le {q u : ℝ} (hq : 0 ≤ q) (hu : 1 ≤ u) :
    (1 + u) ^ (q - 1) ≤ 2 ^ q * u ^ (q - 1) := by
  have hu_pos : 0 < u := by linarith
  rcases le_or_gt 0 (q - 1) with hqm | hqm
  · calc
      (1 + u) ^ (q - 1) ≤ (2 * u) ^ (q - 1) := Real.rpow_le_rpow (by linarith) (by linarith) hqm
      _ = 2 ^ (q - 1) * u ^ (q - 1) := Real.mul_rpow zero_le_two hu_pos.le
      _ ≤ 2 ^ q * u ^ (q - 1) := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
            (Real.rpow_nonneg hu_pos.le _)
  · calc
      (1 + u) ^ (q - 1) ≤ u ^ (q - 1) := Real.rpow_le_rpow_of_nonpos hu_pos (by linarith) hqm.le
      _ = 1 * u ^ (q - 1) := (one_mul _).symm
      _ ≤ 2 ^ q * u ^ (q - 1) := by gcongr; exact Real.one_le_rpow one_le_two hq

private lemma integral_rpow_const_le {x b c : ℝ} (hx : 1 < x) :
    ∫ σ in b..c, x ^ σ ≤ x ^ c / Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hfn : (fun σ : ℝ ↦ x ^ σ) = fun σ : ℝ ↦ Real.exp (Real.log x * σ) :=
    funext fun σ ↦ Real.rpow_def_of_pos hx_pos σ
  rw [hfn, intervalIntegral.integral_comp_mul_left Real.exp hlog_pos.ne', integral_exp,
    ← Real.rpow_def_of_pos hx_pos c, ← Real.rpow_def_of_pos hx_pos b, smul_eq_mul, inv_mul_eq_div]
  have hxb_pos : 0 < x ^ b := Real.rpow_pos_of_pos hx_pos b
  gcongr; linarith

private lemma integral_one_add_rpow_sub_one_le {q T₀ T : ℝ}
    (hq : 0 ≤ q) (hT₀ : 1 ≤ T₀) (hT : T₀ ≤ T) :
    ∫ t in T₀..T, (1 + t) ^ (q - 1) ≤ 2 ^ q * (if q = 0 then Real.log T else T ^ q / q) := by
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 + t) ^ (q - 1)) volume T₀ T :=
    ContinuousOn.intervalIntegrable (ContinuousOn.rpow_const
      (continuousOn_const.add continuousOn_id) fun t ht ↦ by
        rw [uIcc_of_le hT] at ht; exact Or.inl (by linarith [ht.1]))
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ 2 ^ q * t ^ (q - 1)) volume T₀ T :=
    IntervalIntegrable.const_mul (ContinuousOn.intervalIntegrable
      (ContinuousOn.rpow_const (continuousOn_id (s := [[T₀, T]])) fun t ht ↦ by
        rw [uIcc_of_le hT] at ht; exact Or.inl (by dsimp; linarith [ht.1]))) (2 ^ q)
  have hmono : ∫ t in T₀..T, (1 + t) ^ (q - 1) ≤ 2 ^ q * ∫ t in T₀..T, t ^ (q - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hT hint1 hint2 fun t ht ↦
      one_add_rpow_sub_one_le hq (hT₀.trans ht.1)
  refine hmono.trans ?_; gcongr
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simp only [↓reduceIte, zero_sub]
    have hfn : (fun t : ℝ ↦ t ^ (-1 : ℝ)) = fun t : ℝ ↦ t⁻¹ := funext Real.rpow_neg_one
    rw [hfn, integral_inv (by rw [uIcc_of_le hT, Set.mem_Icc]; rintro ⟨h1, _⟩; linarith),
      Real.log_div (by linarith) (by linarith)]
    linarith [Real.log_nonneg hT₀]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq_pos.ne',
      integral_rpow (Or.inl (by linarith : -1 < q - 1))]
    have hqp : q - 1 + 1 = q := by ring
    rw [hqp]; have hT₀_nn : 0 ≤ T₀ ^ q := Real.rpow_nonneg (by linarith) q; gcongr; linarith

/-- **Quantitative contour shift on a rectangle.** Suppose $F$ is holomorphic on $U \setminus S$
for an open set $U \supseteq \{w : b \le \mathrm{Re}(w) \le c\}$ and a finite pole set $S$ with
$b < \mathrm{Re}(\rho) < c$ and $\lvert \mathrm{Im}(\rho) \rvert < T_0$, agrees with
$L(a, w) / w$ on $\mathrm{Re}(w) = c$, and satisfies $\lVert F(\sigma + it) \rVert \le
C_F (1 + \lvert t \rvert)^{q - 1}$ for $\lvert t \rvert \ge T_0$. Then there exists $M > 0$
such that for all $N \ge 2$ ($x = N + 1/2$) and all $T \ge T_0$,
$$\left\lVert \sum_{n=1}^N a(n) - \sum_{\rho \in S} \mathrm{Res}_{w=\rho}\bigl(F(w) x^w\bigr)
  \right\rVert \le M \left( x^b \, \mathrm{perronLeftFactor}(q, T) +
    \frac{x^c T^{q - 1}}{\log x} + \frac{x^c + x^\kappa \log x}{T} \right).$$ -/
public theorem exists_perron_rectangle_shift
    {κ b c q C C_F T₀ : ℝ} {a : ℕ → ℂ} {F : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ}
    (hκc : max 0 κ < c) (hbc : b < c) (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hCF : 0 ≤ C_F) (hT₀ : 2 ≤ T₀)
    (ha : ∀ n, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ (κ - 1))
    (hU : IsOpen U) (hU_sub : {w : ℂ | b ≤ w.re ∧ w.re ≤ c} ⊆ U)
    (hS : ∀ ρ ∈ S, b < ρ.re ∧ ρ.re < c ∧ |ρ.im| < T₀)
    (hF : DifferentiableOn ℂ F (U \ (S : Set ℂ)))
    (hmero : ∀ ρ ∈ S, MeromorphicAt F ρ)
    (hFc : ∀ t : ℝ, F ((c : ℂ) + (t : ℂ) * Complex.I) =
      LSeries a ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I))
    (hF_bd : ∀ σ t : ℝ, b ≤ σ → σ ≤ c → T₀ ≤ |t| →
      ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_F * (1 + |t|) ^ (q - 1)) :
    ∃ M > 0, ∀ (N : ℕ), 2 ≤ N → ∀ T : ℝ, T₀ ≤ T →
      let x : ℝ := (N : ℝ) + 1 / 2
      ‖(∑ n ∈ Finset.Icc 1 N, a n) -
        ∑ ρ ∈ S, TauCeti.Contour.residue (fun w ↦ F w * (x : ℂ) ^ w) ρ‖ ≤
        M * (x ^ b * perronLeftFactor q T +
          x ^ c * T ^ (q - 1) / Real.log x + (x ^ c + x ^ κ * Real.log x) / T) := by
  obtain ⟨M₀, hM₀, hperron⟩ := exists_finitePerron_halfInt hκc
  have hFb_cont : Continuous (fun t : ℝ ↦ F ((b : ℂ) + (t : ℂ) * Complex.I)) := by
    refine hF.continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t ↦ ?_
    refine ⟨hU_sub ⟨by simp, by simp [hbc.le]⟩, fun htS ↦ ?_⟩
    have hlt := (hS _ htS).1; simp at hlt
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := -T₀) (b := T₀)).exists_bound_of_continuousOn hFb_cont.continuousOn
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩))
  let K₁ : ℝ := max (2 * T₀ * B) (2 ^ (q + 1) * C_F)
  have hK₁_nn : 0 ≤ K₁ := le_max_of_le_left (by positivity)
  let M : ℝ := M₀ * C + K₁ / (2 * Real.pi) + C_F * 2 ^ q / Real.pi + 1
  refine ⟨M, by positivity, fun N hN T hT ↦ ?_⟩
  let x : ℝ := (N : ℝ) + 1 / 2
  have hx_def : x = (N : ℝ) + 1 / 2 := rfl
  have hx_ge : (5 / 2 : ℝ) ≤ x := by have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
  have hx_pos : 0 < x := by linarith
  have hx_gt1 : 1 < x := by linarith
  have hT_ge2 : 2 ≤ T := hT₀.trans hT
  have hT_pos : 0 < T := by linarith
  let g : ℂ → ℂ := fun w ↦ F w * (x : ℂ) ^ w
  have hrect : Complex.Rectangle ((b : ℂ) - (T : ℂ) * Complex.I)
      ((c : ℂ) + (T : ℂ) * Complex.I) ⊆ U := fun w hw ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm] at hw
    simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_re, add_zero, uIcc_of_le hbc.le] at hw
    exact hU_sub hw.1
  have hS_T : ∀ ρ ∈ S, b < ρ.re ∧ ρ.re < c ∧ |ρ.im| < T :=
    fun ρ hρ ↦ ⟨(hS ρ hρ).1, (hS ρ hρ).2.1, (hS ρ hρ).2.2.trans_le hT⟩
  have hcpow_eq : (fun w : ℂ ↦ (x : ℂ) ^ w) = fun w : ℂ ↦ Complex.exp (Complex.log x * w) :=
    funext fun w ↦ Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne') w
  have hcpow_diff : Differentiable ℂ (fun w : ℂ ↦ (x : ℂ) ^ w) := by
    rw [hcpow_eq]; exact ((differentiable_const _).mul differentiable_id).cexp
  have hg_diff : DifferentiableOn ℂ g (U \ (S : Set ℂ)) := hF.mul hcpow_diff.differentiableOn
  have hg_mero : ∀ ρ ∈ S, MeromorphicAt g ρ := fun ρ hρ ↦ by
    have hcpow_ana : AnalyticAt ℂ (fun w : ℂ ↦ (x : ℂ) ^ w) ρ := by
      rw [hcpow_eq]; exact (analyticAt_const.mul analyticAt_id).cexp
    exact (hmero ρ hρ).mul hcpow_ana.meromorphicAt
  have hres_eq := verticalContourIntegral_sub_eq_sum_residue_sub_horiz
    hbc hT_pos hU hrect hS_T hg_diff hg_mero
  have hvert_c : verticalContourIntegral g c T =
      verticalContourIntegral (fun w ↦ LSeries a w * (x : ℂ) ^ w / w) c T := by
    rw [verticalContourIntegral_apply, verticalContourIntegral_apply]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [g]; rw [hFc t, div_mul_eq_mul_div]
  have hright_bd : ‖(∑ n ∈ Finset.Icc 1 N, a n) - verticalContourIntegral g c T‖ ≤
      M₀ * C * ((x ^ c + x ^ κ * Real.log x) / T) := by
    rw [hvert_c, ← mul_div_assoc]; exact hperron C hC a ha N hN T hT_ge2
  have hleft_bd : ‖verticalContourIntegral g b T‖ ≤
      (K₁ / (2 * Real.pi)) * (x ^ b * perronLeftFactor q T) := by
    rw [verticalContourIntegral_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    let φ : ℝ → ℝ := fun t ↦ ‖F ((b : ℂ) + (t : ℂ) * Complex.I)‖
    have hφ_int : ∀ u v : ℝ, IntervalIntegrable φ volume u v :=
      fun u v ↦ hFb_cont.norm.intervalIntegrable u v
    have hnorm_int : ‖∫ t in (-T)..T, g ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (∫ t in (-T)..T, φ t) * x ^ b :=
      (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq (by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun t _ ↦ by
          dsimp only [g, φ]; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp)
    have hsplit : ∫ t in (-T)..T, φ t =
        (∫ t in (-T)..(-T₀), φ t) + (∫ t in (-T₀)..T₀, φ t) + (∫ t in T₀..T, φ t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hφ_int (-T) T₀) (hφ_int T₀ T),
        ← intervalIntegral.integral_add_adjacent_intervals (hφ_int (-T) (-T₀)) (hφ_int (-T₀) T₀)]
    have hmid : ∫ t in (-T₀)..T₀, φ t ≤ 2 * T₀ * B :=
      (intervalIntegral.integral_mono_on (by linarith) (hφ_int (-T₀) T₀)
        intervalIntegrable_const fun t ht ↦ hB t ht).trans_eq
        (by rw [intervalIntegral.integral_const, sub_neg_eq_add, two_mul, smul_eq_mul])
    have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ C_F * (1 + t) ^ (q - 1)) volume T₀ T :=
      IntervalIntegrable.const_mul (ContinuousOn.intervalIntegrable
        (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun t ht ↦ by
          rw [uIcc_of_le hT] at ht; exact Or.inl (by dsimp; linarith [ht.1]))) C_F
    have hpos_tail : ∫ t in T₀..T, φ t ≤
        C_F * 2 ^ q * (if q = 0 then Real.log T else T ^ q / q) := by
      have h1 := intervalIntegral.integral_mono_on hT (hφ_int T₀ T) hint_rhs fun t ht ↦ by
        simpa [φ, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t)] using
          hF_bd b t le_rfl hbc.le (ht.1.trans (le_abs_self t))
      rw [intervalIntegral.integral_const_mul] at h1
      exact h1.trans (by
        rw [mul_assoc]; gcongr; exact integral_one_add_rpow_sub_one_le hq (by linarith) hT)
    have hneg_tail : ∫ t in (-T)..(-T₀), φ t ≤
        C_F * 2 ^ q * (if q = 0 then Real.log T else T ^ q / q) := by
      rw [← intervalIntegral.integral_comp_neg φ]
      have h1 := intervalIntegral.integral_mono_on hT
        ((hFb_cont.comp continuous_neg).norm.intervalIntegrable T₀ T) hint_rhs fun t ht ↦ by
          simpa [φ, abs_neg, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t)] using
            hF_bd b (-t) le_rfl hbc.le (by rw [abs_neg]; exact ht.1.trans (le_abs_self t))
      rw [intervalIntegral.integral_const_mul] at h1
      exact h1.trans (by
        rw [mul_assoc]; gcongr; exact integral_one_add_rpow_sub_one_le hq (by linarith) hT)
    have htotal_int : ∫ t in (-T)..T, φ t ≤ K₁ * perronLeftFactor q T := by
      rcases eq_or_lt_of_le hq with rfl | hq_pos
      · simp only [↓reduceIte, Real.rpow_zero, mul_one] at hpos_tail hneg_tail
        rw [perronLeftFactor_zero]
        have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
        have hK₁_1 : 2 * T₀ * B ≤ K₁ := le_max_left _ _
        have hK₁_2 : 2 * C_F ≤ K₁ := by
          have h2CF : (2 : ℝ) ^ ((0 : ℝ) + 1) * C_F = 2 * C_F := by norm_num
          rw [← h2CF]; exact le_max_right (2 * T₀ * B) (2 ^ ((0 : ℝ) + 1) * C_F)
        calc
          ∫ t in (-T)..T, φ t ≤ (2 * T₀ * B) * 1 + (2 * C_F) * Real.log T := by linarith
          _ ≤ K₁ * 1 + K₁ * Real.log T := by gcongr
          _ = K₁ * (1 + Real.log T) := by ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq_pos.ne'] at hpos_tail hneg_tail
        rw [perronLeftFactor_of_ne_zero hq_pos.ne']
        have hTq_nn : 0 ≤ T ^ q / q := div_nonneg (Real.rpow_nonneg hT_pos.le q) hq_pos.le
        have hK₁_1 : 2 * T₀ * B ≤ K₁ := le_max_left _ _
        have hK₁_2 : 2 ^ (q + 1) * C_F ≤ K₁ := le_max_right _ _
        have h2 : (2 : ℝ) ^ (q + 1) = 2 ^ q * 2 := by rw [Real.rpow_add zero_lt_two, Real.rpow_one]
        calc
          ∫ t in (-T)..T, φ t
              ≤ (2 * T₀ * B) * 1 + (2 ^ (q + 1) * C_F) * (T ^ q / q) := by rw [h2]; linarith
          _ ≤ K₁ * 1 + K₁ * (T ^ q / q) := by gcongr
          _ = K₁ * (1 + T ^ q / q) := by ring
    calc
      (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, g ((b : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (2 * Real.pi)⁻¹ * ((∫ t in (-T)..T, φ t) * x ^ b) := by gcongr
      _ ≤ (2 * Real.pi)⁻¹ * ((K₁ * perronLeftFactor q T) * x ^ b) := by gcongr
      _ = (K₁ / (2 * Real.pi)) * (x ^ b * perronLeftFactor q T) := by ring
  have hhoriz_edge : ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ σ in b..c, g ((σ : ℂ) + (sgn * T : ℝ) * Complex.I)‖ ≤
        C_F * 2 ^ q * (x ^ c * T ^ (q - 1) / Real.log x) := fun sgn hsgn ↦ by
    have hint_rhs : IntervalIntegrable
        (fun σ : ℝ ↦ (C_F * 2 ^ q * T ^ (q - 1)) * x ^ σ) volume b c :=
      IntervalIntegrable.const_mul ((Continuous.rpow continuous_const continuous_id
        fun _ ↦ Or.inl hx_pos.ne').intervalIntegrable b c) _
    calc
      ‖∫ σ in b..c, g ((σ : ℂ) + (sgn * T : ℝ) * Complex.I)‖
          ≤ ∫ σ in b..c, ‖g ((σ : ℂ) + (sgn * T : ℝ) * Complex.I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hbc.le
      _ ≤ ∫ σ in b..c, (C_F * 2 ^ q * T ^ (q - 1)) * x ^ σ := by
            refine intervalIntegral.integral_mono_on hbc.le ?_ hint_rhs fun σ hσ ↦ ?_
            · refine ContinuousOn.intervalIntegrable ?_
              have hγ : Continuous (fun σ : ℝ ↦ (σ : ℂ) + (sgn * T : ℝ) * Complex.I) :=
                Complex.continuous_ofReal.add continuous_const
              refine (hg_diff.continuousOn.comp hγ.continuousOn fun σ hσ' ↦ ?_).norm
              rw [uIcc_of_le hbc.le] at hσ'
              refine ⟨hU_sub ⟨by simp [hσ'.1], by simp [hσ'.2]⟩, fun hmem ↦ ?_⟩
              have him := (hS _ hmem).2.2
              simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one, add_zero,
                zero_add, Complex.ofReal_re] at him
              rw [abs_mul, hsgn, one_mul, abs_of_pos hT_pos] at him; linarith
            · dsimp only [g]; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
              simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                sub_zero, add_zero]
              have habs : T₀ ≤ |sgn * T| := by
                rw [abs_mul, hsgn, one_mul, abs_of_pos hT_pos]; exact hT
              have hbd := hF_bd σ (sgn * T) hσ.1 hσ.2 habs
              rw [abs_mul, hsgn, one_mul, abs_of_pos hT_pos] at hbd
              have h1T := one_add_rpow_sub_one_le hq (by linarith : 1 ≤ T)
              calc
                ‖F ((σ : ℂ) + (sgn * T : ℝ) * Complex.I)‖ * x ^ σ
                    ≤ (C_F * (1 + T) ^ (q - 1)) * x ^ σ := by gcongr
                _ ≤ (C_F * (2 ^ q * T ^ (q - 1))) * x ^ σ := by gcongr
                _ = (C_F * 2 ^ q * T ^ (q - 1)) * x ^ σ := by ring
      _ = (C_F * 2 ^ q * T ^ (q - 1)) * ∫ σ in b..c, x ^ σ :=
            intervalIntegral.integral_const_mul _ _
      _ ≤ (C_F * 2 ^ q * T ^ (q - 1)) * (x ^ c / Real.log x) := by
            gcongr; exact integral_rpow_const_le hx_gt1
      _ = C_F * 2 ^ q * (x ^ c * T ^ (q - 1) / Real.log x) := by ring
  let H : ℂ := (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ((∫ σ in b..c, g ((σ : ℂ) - (T : ℂ) * Complex.I)) -
      (∫ σ in b..c, g ((σ : ℂ) + (T : ℂ) * Complex.I)))
  have hH_bd : ‖H‖ ≤ (C_F * 2 ^ q / Real.pi) * (x ^ c * T ^ (q - 1) / Real.log x) := by
    have hbot : (fun σ : ℝ ↦ g ((σ : ℂ) - (T : ℂ) * Complex.I)) =
        fun σ : ℝ ↦ g ((σ : ℂ) + ((-1 : ℝ) * T : ℝ) * Complex.I) := by
          ext σ; congr 1; push_cast; ring
    have htop : (fun σ : ℝ ↦ g ((σ : ℂ) + (T : ℂ) * Complex.I)) =
        fun σ : ℝ ↦ g ((σ : ℂ) + ((1 : ℝ) * T : ℝ) * Complex.I) := by
          ext σ; congr 1; push_cast; ring
    have h1 := hhoriz_edge (-1) (by norm_num); rw [← hbot] at h1
    have h2 := hhoriz_edge 1 (by norm_num); rw [← htop] at h2
    have hpi_norm : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    calc
      ‖H‖ = ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ *
          ‖(∫ σ in b..c, g ((σ : ℂ) - (T : ℂ) * Complex.I)) -
            (∫ σ in b..c, g ((σ : ℂ) + (T : ℂ) * Complex.I))‖ := norm_mul _ _
      _ ≤ (2 * Real.pi)⁻¹ * (‖∫ σ in b..c, g ((σ : ℂ) - (T : ℂ) * Complex.I)‖ +
            ‖∫ σ in b..c, g ((σ : ℂ) + (T : ℂ) * Complex.I)‖) := by
            rw [hpi_norm]; gcongr; exact norm_sub_le _ _
      _ ≤ (2 * Real.pi)⁻¹ * (C_F * 2 ^ q * (x ^ c * T ^ (q - 1) / Real.log x) +
            C_F * 2 ^ q * (x ^ c * T ^ (q - 1) / Real.log x)) := by gcongr
      _ = (C_F * 2 ^ q / Real.pi) * (x ^ c * T ^ (q - 1) / Real.log x) := by ring
  have hdecomp : (∑ n ∈ Finset.Icc 1 N, a n) - ∑ ρ ∈ S, TauCeti.Contour.residue g ρ =
      ((∑ n ∈ Finset.Icc 1 N, a n) - verticalContourIntegral g c T) +
        verticalContourIntegral g b T - H := by
    have hsum_res : ∑ ρ ∈ S, TauCeti.Contour.residue g ρ =
        verticalContourIntegral g c T - verticalContourIntegral g b T + H := by
      dsimp only [H]; rw [hres_eq]; ring
    rw [hsum_res]; ring
  have hterm1_nn : 0 ≤ x ^ b * perronLeftFactor q T :=
    mul_nonneg (Real.rpow_nonneg hx_pos.le b) (perronLeftFactor_pos hq (by linarith)).le
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hterm2_nn : 0 ≤ x ^ c * T ^ (q - 1) / Real.log x := by positivity
  have hterm3_nn : 0 ≤ (x ^ c + x ^ κ * Real.log x) / T := by positivity
  have h1 : 0 ≤ M₀ * C := by positivity
  have h2 : 0 ≤ K₁ / (2 * Real.pi) := by positivity
  have h3 : 0 ≤ C_F * 2 ^ q / Real.pi := by positivity
  have hM_c1 : K₁ / (2 * Real.pi) ≤ M := by dsimp only [M]; linarith
  have hM_c2 : C_F * 2 ^ q / Real.pi ≤ M := by dsimp only [M]; linarith
  have hM_c3 : M₀ * C ≤ M := by dsimp only [M]; linarith
  have htri : ‖((∑ n ∈ Finset.Icc 1 N, a n) - verticalContourIntegral g c T) +
      verticalContourIntegral g b T - H‖ ≤
      ‖(∑ n ∈ Finset.Icc 1 N, a n) - verticalContourIntegral g c T‖ +
        ‖verticalContourIntegral g b T‖ + ‖H‖ :=
    (norm_sub_le _ H).trans (by gcongr; exact norm_add_le _ _)
  calc
    ‖(∑ n ∈ Finset.Icc 1 N, a n) - ∑ ρ ∈ S, TauCeti.Contour.residue g ρ‖
        ≤ ‖(∑ n ∈ Finset.Icc 1 N, a n) - verticalContourIntegral g c T‖ +
          ‖verticalContourIntegral g b T‖ + ‖H‖ := hdecomp ▸ htri
    _ ≤ (K₁ / (2 * Real.pi)) * (x ^ b * perronLeftFactor q T) +
          (C_F * 2 ^ q / Real.pi) * (x ^ c * T ^ (q - 1) / Real.log x) +
          (M₀ * C) * ((x ^ c + x ^ κ * Real.log x) / T) := by linarith
    _ ≤ M * (x ^ b * perronLeftFactor q T) +
          M * (x ^ c * T ^ (q - 1) / Real.log x) +
          M * ((x ^ c + x ^ κ * Real.log x) / T) := by gcongr
    _ = M * (x ^ b * perronLeftFactor q T + x ^ c * T ^ (q - 1) / Real.log x +
          (x ^ c + x ^ κ * Real.log x) / T) := by ring

/-! ### Height-window power saving and subpower bounds -/

private lemma log_le_inv_mul_rpow {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    Real.log x ≤ α⁻¹ * x ^ α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx α] at h1; rw [← div_eq_inv_mul, le_div_iff₀' hα]; linarith

/-- **Height-window power saving** for truncated Perron contour shifts: choosing $T = x^L$
with $c + \beta < L(1 - q)$ and $Lq < -\beta - b$ yields a strict power saving
$O(x^{-\beta - \eta})$ ($\eta > 0$) for all $x \ge 5/2$. -/
public theorem exists_powerSaving_of_perron_height_window
    {b c κ β q L : ℝ}
    (hb : b < -β) (hκc : κ < c)
    (hq0 : 0 ≤ q) (hL : 0 < L)
    (h_horiz : c + β < L * (1 - q)) (h_vert : L * q < -β - b) :
    ∃ η > 0, ∃ M > 0, ∀ x : ℝ, (5 / 2 : ℝ) ≤ x →
      x ^ b * perronLeftFactor q (x ^ L) +
        x ^ c * (x ^ L) ^ (q - 1) / Real.log x +
        (x ^ c + x ^ κ * Real.log x) / x ^ L ≤ M * x ^ (-β - η) := by
  let g₁₀ : ℝ := (-β - b) / 2
  let g₁₁ : ℝ := (-β - b) - L * q
  let g₂ : ℝ := L * (1 - q) - (c + β)
  let g₃ : ℝ := (-β) - (c - L)
  have hg₁₀ : 0 < g₁₀ := by dsimp only [g₁₀]; linarith
  have hg₁₁ : 0 < g₁₁ := by dsimp only [g₁₁]; linarith
  have hg₂ : 0 < g₂ := by dsimp only [g₂]; linarith
  have hg₃ : 0 < g₃ := by have hLq : 0 ≤ L * q := mul_nonneg hL.le hq0; dsimp only [g₃]; linarith
  let η : ℝ := min (min g₁₀ g₁₁) (min g₂ (g₃ / 2))
  have hη : 0 < η := lt_min (lt_min hg₁₀ hg₁₁) (lt_min hg₂ (by linarith))
  let c₁ : ℝ := if q = 0 then 1 + L * g₁₀⁻¹ else 1 + q⁻¹
  let M : ℝ := c₁ + (Real.log (5 / 2))⁻¹ + 1 + (g₃ / 2)⁻¹
  have hM : 0 < M := by
    have hc₁_pos : 0 < c₁ := by
      dsimp only [c₁]; split_ifs with hq
      · positivity
      · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq); positivity
    have hlog52_pos : 0 < Real.log (5 / 2) := Real.log_pos (by norm_num); positivity
  refine ⟨η, hη, M, hM, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hterm1 : x ^ b * perronLeftFactor q (x ^ L) ≤ c₁ * x ^ (-β - η) := by
    rcases eq_or_lt_of_le hq0 with rfl | hq_pos
    · have hc₁_eq : c₁ = 1 + L * g₁₀⁻¹ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [hc₁_eq, perronLeftFactor_zero, Real.log_rpow hx_pos L]
      have hlog_le : Real.log x ≤ g₁₀⁻¹ * x ^ g₁₀ := log_le_inv_mul_rpow hg₁₀ hx_pos
      have hexp : b + g₁₀ ≤ -β - η := by
        have h1 : η ≤ g₁₀ := (min_le_left _ _).trans (min_le_left _ _)
        dsimp only [g₁₀] at *; linarith
      calc
        x ^ b * (1 + L * Real.log x)
            ≤ x ^ b * (1 * x ^ g₁₀ + L * (g₁₀⁻¹ * x ^ g₁₀)) := by
              rw [one_mul]; gcongr; exact Real.one_le_rpow hx1 hg₁₀.le
        _ = (1 + L * g₁₀⁻¹) * (x ^ b * x ^ g₁₀) := by ring
        _ = (1 + L * g₁₀⁻¹) * x ^ (b + g₁₀) := by rw [← Real.rpow_add hx_pos]
        _ ≤ (1 + L * g₁₀⁻¹) * x ^ (-β - η) := by gcongr
    · have hc₁_eq : c₁ = 1 + q⁻¹ := ite_eq_right_iff.mpr fun h ↦ absurd h hq_pos.ne'
      rw [hc₁_eq, perronLeftFactor_of_ne_zero hq_pos.ne', ← Real.rpow_mul hx_pos.le L q]
      have hexp : b + L * q ≤ -β - η := by
        have h1 : η ≤ g₁₁ := (min_le_left _ _).trans (min_le_right _ _)
        dsimp only [g₁₁] at *; linarith
      calc
        x ^ b * (1 + x ^ (L * q) / q)
            ≤ x ^ b * (1 * x ^ (L * q) + q⁻¹ * x ^ (L * q)) := by
              rw [div_eq_inv_mul,
                one_mul]; gcongr; exact Real.one_le_rpow hx1 (mul_nonneg hL.le hq0)
        _ = (1 + q⁻¹) * (x ^ b * x ^ (L * q)) := by ring
        _ = (1 + q⁻¹) * x ^ (b + L * q) := by rw [← Real.rpow_add hx_pos]
        _ ≤ (1 + q⁻¹) * x ^ (-β - η) := by gcongr
  have hterm2 : x ^ c * (x ^ L) ^ (q - 1) / Real.log x ≤
      (Real.log (5 / 2))⁻¹ * x ^ (-β - η) := by
    have hlog52_pos : 0 < Real.log (5 / 2) := Real.log_pos (by norm_num)
    have hlog_ge : Real.log (5 / 2) ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hexp : c + L * (q - 1) ≤ -β - η := by
      have h1 : η ≤ g₂ := (min_le_right _ _).trans (min_le_left _ _)
      dsimp only [g₂] at *; linarith
    calc
      x ^ c * (x ^ L) ^ (q - 1) / Real.log x
          = (Real.log x)⁻¹ * x ^ (c + L * (q - 1)) := by
              rw [← Real.rpow_mul hx_pos.le L (q - 1), ← Real.rpow_add hx_pos]; ring
      _ ≤ (Real.log (5 / 2))⁻¹ * x ^ (-β - η) := by gcongr
  have hterm3 : (x ^ c + x ^ κ * Real.log x) / x ^ L ≤ (1 + (g₃ / 2)⁻¹) * x ^ (-β - η) := by
    have hlog_le : Real.log x ≤ (g₃ / 2)⁻¹ * x ^ (g₃ / 2) :=
      log_le_inv_mul_rpow (by linarith) hx_pos
    have hη_le : η ≤ g₃ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hexp1 : c - L ≤ -β - η := by dsimp only [g₃] at *; linarith
    have hexp2 : κ - L + g₃ / 2 ≤ -β - η := by dsimp only [g₃] at *; linarith
    calc
      (x ^ c + x ^ κ * Real.log x) / x ^ L
          = x ^ c / x ^ L + (x ^ κ / x ^ L) * Real.log x := by ring
      _ = x ^ (c - L) + x ^ (κ - L) * Real.log x := by
            rw [← Real.rpow_sub hx_pos, ← Real.rpow_sub hx_pos]
      _ ≤ x ^ (c - L) + x ^ (κ - L) * ((g₃ / 2)⁻¹ * x ^ (g₃ / 2)) := by gcongr
      _ = x ^ (c - L) + (g₃ / 2)⁻¹ * (x ^ (κ - L) * x ^ (g₃ / 2)) := by ring
      _ = x ^ (c - L) + (g₃ / 2)⁻¹ * x ^ (κ - L + g₃ / 2) := by rw [← Real.rpow_add hx_pos]
      _ ≤ 1 * x ^ (-β - η) + (g₃ / 2)⁻¹ * x ^ (-β - η) := by rw [one_mul]; gcongr
      _ = (1 + (g₃ / 2)⁻¹) * x ^ (-β - η) := by ring
  calc
    x ^ b * perronLeftFactor q (x ^ L) +
        x ^ c * (x ^ L) ^ (q - 1) / Real.log x + (x ^ c + x ^ κ * Real.log x) / x ^ L
        ≤ c₁ * x ^ (-β - η) + (Real.log (5 / 2))⁻¹ * x ^ (-β - η) +
            (1 + (g₃ / 2)⁻¹) * x ^ (-β - η) := by gcongr
    _ = M * x ^ (-β - η) := by dsimp only [M]; ring

/-- **Subpower bound on the vertical strip** for Dirichlet series with polynomial coefficient
growth and subpolynomial vertical growth: for $\max(0, \kappa) < c$ and $0 < b < c$, under
$\lVert f(n) \rVert \le C n^{\kappa - 1}$ and vertical growth $O((1 + \lvert t \rvert)^\nu)$ for
every $\nu > 0$ on $b \le \sigma \le c$, the truncated partial sum $\sum_{n=1}^N f(n)$ differs
from the residue sum on $b < \mathrm{Re}(s) < c$ by $O(x^{b + \varepsilon})$ for every
$\varepsilon > 0$. -/
public theorem exists_perron_subpower_halfInt
    {κ b c C : ℝ} {f : ℕ → ℂ} {D : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ}
    (hκc : max 0 κ < c) (hb0 : 0 < b) (hbc : b < c) (hC : 0 ≤ C)
    (hf : ∀ n, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ (κ - 1))
    (hU : IsOpen U) (hU_sub : {s : ℂ | b ≤ s.re ∧ s.re ≤ c} ⊆ U)
    (hS : ∀ ρ ∈ S, b < ρ.re ∧ ρ.re < c)
    (hD : DifferentiableOn ℂ D (U \ (S : Set ℂ)))
    (hmero : ∀ ρ ∈ S, MeromorphicAt D ρ)
    (hDc : ∀ t : ℝ, D ((c : ℂ) + (t : ℂ) * Complex.I) =
      LSeries f ((c : ℂ) + (t : ℂ) * Complex.I))
    (hD_bd : ∀ ν : ℝ, 0 < ν → ∃ C_ν ≥ 0, ∃ T_ν ≥ 1,
      ∀ σ t : ℝ, b ≤ σ → σ ≤ c → T_ν ≤ |t| →
        ‖D ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_ν * (1 + |t|) ^ ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ N : ℕ,
      let x : ℝ := (N : ℝ) + 1 / 2
      ‖(∑ n ∈ Finset.Icc 1 N, f n) -
        ∑ ρ ∈ S, TauCeti.Contour.residue
          (fun s ↦ D s * (x : ℂ) ^ s / s) ρ‖ ≤ M * x ^ (b + ε) := by
  let L : ℝ := 2 * (c - b) + 2
  have hL_ge2 : 2 ≤ L := by dsimp only [L]; linarith
  have hL : 0 < L := by linarith
  let ν : ℝ := min (ε / (2 * L)) (1 / 2)
  have hν : 0 < ν := lt_min (by positivity) (by norm_num)
  have hν_le1 : ν ≤ ε / (2 * L) := min_le_left _ _
  have hν_le2 : ν ≤ 1 / 2 := min_le_right _ _
  obtain ⟨C_ν, hC_ν, T_ν, hT_ν, hD_growth⟩ := hD_bd ν hν
  have hS_im : ∃ T_S : ℝ, ∀ ρ ∈ S, |ρ.im| < T_S := by
    clear hS hD hmero
    induction S using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | @insert ρ₀ S' _ ih =>
      obtain ⟨T', hT'⟩ := ih; refine ⟨max |ρ₀.im| T' + 1, fun ρ hρ ↦ ?_⟩
      rcases Finset.mem_insert.mp hρ with rfl | hρ'
      · exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
      · exact lt_trans (hT' ρ hρ') (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
  obtain ⟨T_S, hT_S⟩ := hS_im
  let T₀ : ℝ := max 2 (max T_ν T_S)
  have hT₀_ge2 : 2 ≤ T₀ := le_max_left _ _
  have hT_ν_le : T_ν ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hT_S_le : T_S ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
  let U' : Set ℂ := U ∩ {s : ℂ | 0 < s.re}
  let F : ℂ → ℂ := fun s ↦ D s / s
  have hU'_open : IsOpen U' := hU.inter (isOpen_Ioi.preimage Complex.continuous_re)
  have hU'_sub : {w : ℂ | b ≤ w.re ∧ w.re ≤ c} ⊆ U' :=
    fun w hw ↦ ⟨hU_sub hw, lt_of_lt_of_le hb0 hw.1⟩
  have hS' : ∀ ρ ∈ S, b < ρ.re ∧ ρ.re < c ∧ |ρ.im| < T₀ :=
    fun ρ hρ ↦ ⟨(hS ρ hρ).1, (hS ρ hρ).2, (hT_S ρ hρ).trans_le hT_S_le⟩
  have hF_diff : DifferentiableOn ℂ F (U' \ (S : Set ℂ)) :=
    (hD.mono (fun w hw ↦ by dsimp only [U'] at hw; exact ⟨hw.1.1, hw.2⟩)).div differentiableOn_id
      fun w hw h0 ↦ by dsimp only [U'] at hw; have hre := hw.1.2; rw [h0] at hre; simp at hre
  have hF_mero : ∀ ρ ∈ S, MeromorphicAt F ρ :=
    fun ρ hρ ↦ (hmero ρ hρ).div analyticAt_id.meromorphicAt
  have hFc : ∀ t : ℝ, F ((c : ℂ) + (t : ℂ) * Complex.I) =
      LSeries f ((c : ℂ) + (t : ℂ) * Complex.I) /
        ((c : ℂ) + (t : ℂ) * Complex.I) :=
    fun t ↦ by dsimp only [F]; rw [hDc t]
  have hF_bd : ∀ σ t : ℝ, b ≤ σ → σ ≤ c → T₀ ≤ |t| →
      ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (2 * C_ν) * (1 + |t|) ^ (ν - 1) := by
    intro σ t hσ1 hσ2 ht
    have hD_bd' := hD_growth σ t hσ1 hσ2 (hT_ν_le.trans ht)
    have ht_pos : 0 < |t| := by linarith
    have hnorm_ge : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
      have him : |((σ : ℂ) + (t : ℂ) * Complex.I).im| = |t| := by simp
      rw [← him]; exact Complex.abs_im_le_norm _
    have h1t : 1 + |t| ≤ 2 * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by linarith
    have hnorm_pos : 0 < ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := lt_of_lt_of_le ht_pos hnorm_ge
    have hinv_le : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖⁻¹ ≤ 2 * (1 + |t|) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
        inv_mul_le_iff₀ hnorm_pos]; linarith
    dsimp only [F]; rw [norm_div, div_eq_mul_inv]
    calc
      ‖D ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖⁻¹
          ≤ (C_ν * (1 + |t|) ^ ν) * (2 * (1 + |t|) ^ (-1 : ℝ)) := by gcongr
      _ = (2 * C_ν) * ((1 + |t|) ^ ν * (1 + |t|) ^ (-1 : ℝ)) := by ring
      _ = (2 * C_ν) * (1 + |t|) ^ (ν - 1) := by
            rw [← Real.rpow_add (by positivity : 0 < 1 + |t|), ← sub_eq_add_neg]
  obtain ⟨M₁, hM₁, hshift⟩ := exists_perron_rectangle_shift
    (κ := κ) (b := b) (c := c) (q := ν) (C := C) (C_F := 2 * C_ν) (T₀ := T₀)
    hκc hbc hν.le hC (by positivity) hT₀_ge2 hf
    hU'_open hU'_sub hS' hF_diff hF_mero hFc hF_bd
  have h_horiz : c + -(b + ε) < L * (1 - ν) := by
    have h1 : c - b + 1 ≤ L * (1 - ν) := by
      have hhalf : (1 / 2 : ℝ) ≤ 1 - ν := by linarith
      calc
        c - b + 1 = L * (1 / 2) := by dsimp only [L]; ring
        _ ≤ L * (1 - ν) := mul_le_mul_of_nonneg_left hhalf hL.le
    linarith
  have h_vert : L * ν < -( -(b + ε)) - b := by
    have h1 : L * ν ≤ L * (ε / (2 * L)) := mul_le_mul_of_nonneg_left hν_le1 hL.le
    have h2 : L * (ε / (2 * L)) = ε / 2 := by field_simp
    linarith
  obtain ⟨η, hη, M₂, hM₂, hwin⟩ := exists_powerSaving_of_perron_height_window
    (b := b) (c := c) (κ := κ) (β := -(b + ε)) (q := ν) (L := L)
    (by linarith) (lt_of_le_of_lt (le_max_right 0 κ) hκc) hν.le hL h_horiz h_vert
  let N₀ : ℕ := max 2 ⌈T₀⌉₊
  have hsmall : ∃ M_small ≥ 0, ∀ N : ℕ, N < N₀ → let x : ℝ := (N : ℝ) + 1 / 2
      ‖(∑ n ∈ Finset.Icc 1 N, f n) -
        ∑ ρ ∈ S, TauCeti.Contour.residue (fun s ↦ D s * (x : ℂ) ^ s / s) ρ‖ ≤
        M_small * x ^ (b + ε) := by
    let g_err : ℕ → ℝ := fun N ↦ let x : ℝ := (N : ℝ) + 1 / 2
      ‖(∑ n ∈ Finset.Icc 1 N, f n) -
        ∑ ρ ∈ S, TauCeti.Contour.residue (fun s ↦ D s * (x : ℂ) ^ s / s) ρ‖ / x ^ (b + ε)
    have hfin : ∃ M_small ≥ 0, ∀ N ∈ Finset.range N₀, g_err N ≤ M_small := by
      induction (Finset.range N₀) using Finset.induction with
      | empty => exact ⟨0, le_rfl, by simp⟩
      | @insert N s' _ ih =>
        obtain ⟨M', hM', hbd'⟩ := ih
        refine ⟨max M' (g_err N), le_max_of_le_left hM', fun k hk ↦ ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact le_max_right _ _
        · exact (hbd' k hk').trans (le_max_left _ _)
    obtain ⟨M_small, hM_small, hbd_small⟩ := hfin
    refine ⟨M_small, hM_small, fun N hN ↦ ?_⟩
    set x : ℝ := (N : ℝ) + 1 / 2
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) (b + ε))).mp
      (hbd_small N (Finset.mem_range.mpr hN))
  obtain ⟨M_small, hM_small, hbd_small⟩ := hsmall
  refine ⟨max (M₁ * M₂) M_small + 1, by positivity, fun N ↦ ?_⟩
  let x : ℝ := (N : ℝ) + 1 / 2
  have hx_def : x = (N : ℝ) + 1 / 2 := rfl
  rcases lt_or_ge N N₀ with hN_lt | hN_ge
  · refine (hbd_small N hN_lt).trans ?_
    gcongr; exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  · have hN2 : 2 ≤ N := (le_max_left 2 ⌈T₀⌉₊).trans hN_ge
    have hx_ge : (5 / 2 : ℝ) ≤ x := by have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN2; linarith
    have hx1 : 1 ≤ x := by linarith
    have hT₀_le : T₀ ≤ x ^ L := by
      have hN_ceil : ⌈T₀⌉₊ ≤ N := (le_max_right 2 ⌈T₀⌉₊).trans hN_ge
      have hT₀_x : T₀ ≤ x := by
        have h1 : T₀ ≤ (⌈T₀⌉₊ : ℝ) := Nat.le_ceil T₀
        have h2 : (⌈T₀⌉₊ : ℝ) ≤ N := Nat.cast_le.mpr hN_ceil; linarith
      have hx_pow : x ≤ x ^ L := by
        conv_lhs => rw [← Real.rpow_one x]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      exact hT₀_x.trans hx_pow
    have hsh : ‖(∑ n ∈ Finset.Icc 1 N, f n) -
        ∑ ρ ∈ S, TauCeti.Contour.residue (fun w ↦ F w * (x : ℂ) ^ w) ρ‖ ≤
        M₁ * (x ^ b * perronLeftFactor ν (x ^ L) +
          x ^ c * (x ^ L) ^ (ν - 1) / Real.log x +
          (x ^ c + x ^ κ * Real.log x) / x ^ L) :=
      hshift N hN2 (x ^ L) hT₀_le
    have hres_eq : (∑ ρ ∈ S, TauCeti.Contour.residue (fun w ↦ F w * (x : ℂ) ^ w) ρ) =
        ∑ ρ ∈ S, TauCeti.Contour.residue (fun s ↦ D s * (x : ℂ) ^ s / s) ρ :=
      Finset.sum_congr rfl fun ρ _ ↦ by congr 1; ext s; dsimp only [F]; ring
    rw [hres_eq] at hsh
    have hw := hwin x hx_ge
    have hxpow_le : x ^ (-(-(b + ε)) - η) ≤ x ^ (b + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc
      ‖(∑ n ∈ Finset.Icc 1 N, f n) -
          ∑ ρ ∈ S, TauCeti.Contour.residue (fun s ↦ D s * (x : ℂ) ^ s / s) ρ‖
          ≤ M₁ * (M₂ * x ^ (-(-(b + ε)) - η)) := hsh.trans (by gcongr)
      _ = (M₁ * M₂) * x ^ (-(-(b + ε)) - η) := by ring
      _ ≤ (max (M₁ * M₂) M_small + 1) * x ^ (b + ε) := by
            gcongr; exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)

end PaperLib.LSeries
