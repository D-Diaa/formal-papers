module

public import Mathlib.Tactic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.BacklundZeroCount

@[expose] public section

namespace PaperLib.NumberTheory.PrimeCounting.Explicit.ExplicitPsi

open scoped BigOperators
open Complex Real MeasureTheory

/-!
# Explicit Zero-Free Region, Riemann-von Mangoldt Formula, and Explicit Chebyshev Psi Bounds

This module develops explicit analytic bounds for the Chebyshev function `Chebyshev.psi`:
1. The trigonometric 3-4-1 inequality for `-ζ'/ζ`, explicit zero-free region framework,
   and explicit Riemann-von Mangoldt zero-counting bounds `N(T)` with dyadic tail sums.
2. The first-order smoothed Chebyshev function `ψ₁(x) = ∫₀ˣ ψ(t) dt`, its exact von Mangoldt
   representation, smoothing-window transfer inequalities, and explicit Perron zero-sum
   tail estimates.
3. Explicit bounds of the form `|ψ(x) - x| ≤ ε x / (log x)^k` on explicit ranges, together
   with explicit comparison bounds between `ψ(x)` and `θ(x)`.
-/

/-! ### Part 1: Explicit Zero-Free Region and Riemann-von Mangoldt Bounds -/

/-- The classical 3-4-1 trigonometric inequality `0 ≤ 3 + 4 cos θ + cos (2 θ)`. -/
lemma trig_three_four_one_nonneg (θ : ℝ) :
    0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  have h : 3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
    rw [Real.cos_two_mul]
    ring
  rw [h]
  positivity

/-- Real part of `n ^ (-(σ + i t))` for positive natural `n`. -/
lemma re_nat_cpow_neg_eq (n : ℕ) (hn : 0 < n) (σ t : ℝ) :
    ((n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))).re =
      (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.ofReal_natCast, ← Complex.ofReal_log hnR.le,
    Complex.exp_re, Real.rpow_def_of_pos hnR]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
  rw [show Real.log (n : ℝ) * -t = -(t * Real.log (n : ℝ)) by ring, Real.cos_neg]

/-- Termwise 3-4-1 nonnegativity for the von Mangoldt Dirichlet series. -/
lemma three_four_one_vonMangoldt_term_nonneg (n : ℕ) (σ t : ℝ) :
    0 ≤ 3 * (LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) (σ : ℂ) n).re +
      4 * (LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) n).re +
      (LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
        ((σ : ℂ) + (2 * t : ℂ) * Complex.I) n).re := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · have hterm (s : ℂ) :
        (LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) s n).re =
          ArithmeticFunction.vonMangoldt n * ((n : ℂ) ^ (-s)).re := by
      simp only [LSeries.term, hn.ne', ↓reduceIte, div_eq_mul_inv, ← Complex.cpow_neg,
        Complex.re_ofReal_mul]
    rw [hterm, hterm, hterm]
    have h0 := re_nat_cpow_neg_eq n hn σ 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Real.cos_zero, mul_one] at h0
    have h1 := re_nat_cpow_neg_eq n hn σ t
    have h2 := re_nat_cpow_neg_eq n hn σ (2 * t)
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at h2
    rw [h0, h1, h2]
    have hfactor :
        3 * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) +
          4 * (ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (-σ) * Real.cos (t * Real.log n))) +
          ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n)) =
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) *
          (3 + 4 * Real.cos (t * Real.log n) + Real.cos (2 * (t * Real.log n))) := by
      rw [mul_assoc 2 t (Real.log n)]
      ring
    rw [hfactor]
    exact mul_nonneg
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      (trig_three_four_one_nonneg (t * Real.log n))

/-- The de la Vallée Poussin 3-4-1 inequality for `-ζ'/ζ` in the half-plane `Re(s) > 1`. -/
theorem three_four_one_neg_logDeriv_riemannZeta_nonneg (σ t : ℝ) (hσ : 1 < σ) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
      4 * (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re +
      (-deriv riemannZeta ((σ : ℂ) + (2 * t : ℂ) * Complex.I) /
        riemannZeta ((σ : ℂ) + (2 * t : ℂ) * Complex.I)).re := by
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
    simpa [Complex.add_re, Complex.mul_re] using hσ
  have hs2 : 1 < ((σ : ℂ) + (2 * t : ℂ) * Complex.I).re := by
    simpa [Complex.add_re, Complex.mul_re] using hσ
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs0,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs2]
  have h0 : HasSum
      (fun n ↦ (LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) (σ : ℂ) n).re)
      (LSeries (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) (σ : ℂ)).re := by
    simpa only [Complex.reCLM_apply, LSeries] using
      Complex.reCLM.hasSum (ArithmeticFunction.LSeriesSummable_vonMangoldt hs0).hasSum
  have h1 : HasSum
      (fun n ↦ (LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) n).re)
      (LSeries (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
    simpa only [Complex.reCLM_apply, LSeries] using
      Complex.reCLM.hasSum (ArithmeticFunction.LSeriesSummable_vonMangoldt hs1).hasSum
  have h2 : HasSum
      (fun n ↦ (LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
        ((σ : ℂ) + (2 * t : ℂ) * Complex.I) n).re)
      (LSeries (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
        ((σ : ℂ) + (2 * t : ℂ) * Complex.I)).re := by
    simpa only [Complex.reCLM_apply, LSeries] using
      Complex.reCLM.hasSum (ArithmeticFunction.LSeriesSummable_vonMangoldt hs2).hasSum
  have hsum := ((h0.mul_left 3).add (h1.mul_left 4)).add h2
  rw [← hsum.tsum_eq]
  exact tsum_nonneg (fun n ↦ three_four_one_vonMangoldt_term_nonneg n σ t)

/-- A classical logarithmic zero-free region of width parameter `R` above height `T₀`. -/
def ZeroFreeRegion (R T₀ : ℝ) : Prop :=
  ∀ s : ℂ, T₀ ≤ |s.im| → 1 - 1 / (R * Real.log |s.im|) ≤ s.re → riemannZeta s ≠ 0

/-- Monotonicity of a zero-free region in the width constant `R`. -/
lemma zeroFreeRegion_mono_R {R₁ R₂ T₀ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) (hT₀ : 1 < T₀)
    (h : ZeroFreeRegion R₁ T₀) : ZeroFreeRegion R₂ T₀ := by
  intro s hT hs
  apply h s hT
  have hlog : 0 < Real.log |s.im| := Real.log_pos (hT₀.trans_le hT)
  have hdiv : 1 / (R₂ * Real.log |s.im|) ≤ 1 / (R₁ * Real.log |s.im|) :=
    one_div_le_one_div_of_le (mul_pos hR₁ hlog) (by gcongr)
  linarith

/-- Monotonicity of a zero-free region in the height threshold `T₀`. -/
lemma zeroFreeRegion_mono_T₀ {R T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    (h : ZeroFreeRegion R T₁) : ZeroFreeRegion R T₂ := fun s hs hre ↦
  h s (le_trans hT hs) hre

/-- Explicit de la Vallée Poussin zero-free bound derived from upper bounds on
`Re(-ζ'/ζ)` along vertical lines `σ`, `σ + i γ`, and `σ + 2 i γ`. -/
theorem zeroFree_of_logDeriv_bounds (β γ A₀ A₁ : ℝ) (hβ : β < 1) (hγ : 1 < γ)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 < A₁)
    (h1 : let C := 5 * A₁ + 3 * A₀ / Real.log γ
      let σ := 1 + 1 / (2 * C * Real.log γ)
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + A₀)
    (h2 : let C := 5 * A₁ + 3 * A₀ / Real.log γ
      let σ := 1 + 1 / (2 * C * Real.log γ)
      (-deriv riemannZeta ((σ : ℂ) + (γ : ℂ) * Complex.I) /
        riemannZeta ((σ : ℂ) + (γ : ℂ) * Complex.I)).re ≤ -(1 / (σ - β)) + A₁ * Real.log γ)
    (h3 : let C := 5 * A₁ + 3 * A₀ / Real.log γ
      let σ := 1 + 1 / (2 * C * Real.log γ)
      (-deriv riemannZeta ((σ : ℂ) + (2 * γ : ℂ) * Complex.I) /
        riemannZeta ((σ : ℂ) + (2 * γ : ℂ) * Complex.I)).re ≤ A₁ * Real.log γ) :
    β ≤ 1 - 1 / (14 * (5 * A₁ + 3 * A₀ / Real.log γ) * Real.log γ) := by
  set L := Real.log γ
  have hL : 0 < L := Real.log_pos hγ
  set C := 5 * A₁ + 3 * A₀ / L
  have hC : 0 < C := by positivity
  set σ := 1 + 1 / (2 * C * L)
  have hσ_eq : σ = 1 + 1 / (2 * C * L) := rfl
  have hσ : 1 < σ := by linarith [show (0 : ℝ) < 1 / (2 * C * L) by positivity]
  have hσβ : 0 < σ - β := by linarith
  have h341 := three_four_one_neg_logDeriv_riemannZeta_nonneg σ γ hσ
  have h1' : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + A₀ := h1
  have h2' : (-deriv riemannZeta ((σ : ℂ) + (γ : ℂ) * Complex.I) /
      riemannZeta ((σ : ℂ) + (γ : ℂ) * Complex.I)).re ≤ -(1 / (σ - β)) + A₁ * L := h2
  have h3' : (-deriv riemannZeta ((σ : ℂ) + (2 * γ : ℂ) * Complex.I) /
      riemannZeta ((σ : ℂ) + (2 * γ : ℂ) * Complex.I)).re ≤ A₁ * L := h3
  have hcomb : 0 ≤ 3 * (1 / (σ - 1) + A₀) + 4 * (-(1 / (σ - β)) + A₁ * L) + A₁ * L := by
    linarith
  have hσ1 : 1 / (σ - 1) = 2 * C * L := by
    simp only [σ, add_sub_cancel_left, one_div_one_div]
  have hCL : 5 * A₁ * L + 3 * A₀ = C * L := by
    simp only [C]
    field_simp
  have h4 : 4 * (1 / (σ - β)) ≤ 7 * C * L := by linarith
  have h5 : 4 ≤ 7 * C * L * (σ - β) := by
    have := mul_le_mul_of_nonneg_right h4 hσβ.le
    have hne : σ - β ≠ 0 := hσβ.ne'
    field_simp at this
    linarith
  have h6 : 4 / (7 * C * L) ≤ σ - β := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h7 : 1 / (2 * C * L) - 4 / (7 * C * L) = -(1 / (14 * C * L)) := by
    field_simp
    ring
  linarith

/-- The Riemann zeta zero-counting function `N(T)` for `0 < Im(ρ) < T`. -/
noncomputable def zeroCount (T : ℝ) : ℕ := Complex.zetaZeroCount T

/-- The main term `(T / (2π)) log (T / (2π e)) + 7/8` of the Riemann-von Mangoldt formula. -/
noncomputable def rvmMain (T : ℝ) : ℝ := Complex.riemannVonMangoldtMain T

lemma zeroCount_mono : Monotone zeroCount := Complex.zetaZeroCount_mono

lemma zeroCount_of_nonpos {T : ℝ} (hT : T ≤ 0) : zeroCount T = 0 :=
  Complex.zetaZeroCount_of_nonpos hT

lemma rvmMain_eq (T : ℝ) :
    rvmMain T = (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8 :=
  Complex.riemannVonMangoldtMain_eq T

/-- Explicit Riemann-von Mangoldt error bound `|N(T) - rvmMain T| ≤ 5 log T + 22` for `T ≥ 10`. -/
theorem abs_zeroCount_sub_rvmMain_le (T : ℝ) (hT : 10 ≤ T) :
    |(zeroCount T : ℝ) - rvmMain T| ≤ 5 * Real.log T + 22 :=
  Complex.abs_zetaZeroCount_sub_main_le hT

/-- Explicit upper bound on the Riemann zeta zero-counting function `N(T)` for `T ≥ 10`. -/
lemma zeroCount_le_explicit (T : ℝ) (hT : 10 ≤ T) :
    (zeroCount T : ℝ) ≤ (T / (2 * Real.pi)) * Real.log T + 5 * Real.log T + 23 := by
  have hT0 : 0 < T := by linarith
  have h1 : (zeroCount T : ℝ) - rvmMain T ≤ 5 * Real.log T + 22 :=
    (le_abs_self _).trans (abs_zeroCount_sub_rvmMain_le T hT)
  rw [rvmMain_eq] at h1
  have hden : 1 ≤ 2 * Real.pi * Real.exp 1 := by
    nlinarith [Real.two_le_pi, Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)]
  have hlog : Real.log (T / (2 * Real.pi * Real.exp 1)) ≤ Real.log T := by
    apply Real.log_le_log (by positivity)
    exact div_le_self hT0.le hden
  have hmul :
      (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤
        (T / (2 * Real.pi)) * Real.log T := by
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  linarith

/-- Unit-interval growth bound on the Riemann-von Mangoldt main term. -/
lemma rvmMain_add_one_sub_le (T : ℝ) (hT : 10 ≤ T) :
    rvmMain (T + 1) - rvmMain T ≤ Real.log (T + 1) / (2 * Real.pi) := by
  let f : ℝ → ℝ := fun t ↦ t * Real.log (t / (2 * Real.pi * Real.exp 1))
  let f' : ℝ → ℝ := fun t ↦ Real.log (t / (2 * Real.pi))
  have hderiv : ∀ t ∈ Set.Icc T (T + 1), HasDerivAt f (f' t) t := by
    intro t ht_mem
    have ht : 0 < t := by linarith [ht_mem.1]
    have hdiv : HasDerivAt (fun x ↦ x / (2 * Real.pi * Real.exp 1))
        (1 / (2 * Real.pi * Real.exp 1)) t :=
      (hasDerivAt_id t).div_const _
    have hlog : HasDerivAt (fun x ↦ Real.log (x / (2 * Real.pi * Real.exp 1)))
        ((1 / (2 * Real.pi * Real.exp 1)) / (t / (2 * Real.pi * Real.exp 1))) t :=
      hdiv.log (by positivity)
    have hmul := (hasDerivAt_id t).mul hlog
    have hlog_eq : Real.log (t / (2 * Real.pi * Real.exp 1)) = Real.log (t / (2 * Real.pi)) - 1
        := by
      rw [show t / (2 * Real.pi * Real.exp 1) = (t / (2 * Real.pi)) / Real.exp 1 by ring,
        Real.log_div (by positivity) (by positivity), Real.log_exp]
    have hder_eq : 1 * Real.log (t / (2 * Real.pi * Real.exp 1)) +
        t * ((1 / (2 * Real.pi * Real.exp 1)) / (t / (2 * Real.pi * Real.exp 1))) = f' t := by
      dsimp only [f']
      rw [hlog_eq]
      field_simp
      ring
    exact hmul.congr_deriv hder_eq
  have hcont : ContinuousOn f (Set.Icc T (T + 1)) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : T < T + 1) hcont
    (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
  have hc_pos : 0 < c := by linarith [hc.1]
  have h2pi_ge_one : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hc_div_le : c / (2 * Real.pi) ≤ T + 1 := by
    calc c / (2 * Real.pi)
        ≤ c / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one h2pi_ge_one
      _ = c := div_one c
      _ ≤ T + 1 := le_of_lt hc.2
  have hlog_le : Real.log (c / (2 * Real.pi)) ≤ Real.log (T + 1) :=
    Real.log_le_log (by positivity) hc_div_le
  rw [rvmMain_eq, rvmMain_eq]
  have hsub : ((T + 1) / (2 * Real.pi) * Real.log ((T + 1) / (2 * Real.pi * Real.exp 1)) + 7 / 8) -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8) =
      (f (T + 1) - f T) / (2 * Real.pi) := by
    simp only [f]
    ring
  rw [hsub]
  have hdiff : f (T + 1) - f T = Real.log (c / (2 * Real.pi)) := by
    have h1 : T + 1 - T = 1 := by ring
    rw [h1, div_one] at hfc
    exact hfc.symm
  rw [hdiff]
  exact div_le_div_of_nonneg_right hlog_le (by positivity)

/-- Explicit bound on the number of zeta zeros in a unit vertical strip `(T, T + 1]`. -/
theorem zeroCount_unit_interval_le (T : ℝ) (hT : 10 ≤ T) :
    (zeroCount (T + 1) : ℝ) - (zeroCount T : ℝ) ≤
      (1 / (2 * Real.pi) + 10) * Real.log (T + 1) + 44 := by
  have h1 := (abs_le.mp (abs_zeroCount_sub_rvmMain_le (T + 1) (by linarith))).2
  have h2 := (abs_le.mp (abs_zeroCount_sub_rvmMain_le T hT)).1
  have h3 := rvmMain_add_one_sub_le T hT
  have hlog : Real.log T ≤ Real.log (T + 1) := Real.log_le_log (by linarith) (by linarith)
  have hring :
      (1 / (2 * Real.pi) + 10) * Real.log (T + 1) =
        Real.log (T + 1) / (2 * Real.pi) + 10 * Real.log (T + 1) := by ring
  linarith

/-- Elementary finite geometric sum bound `∑_{k < K} (1/2)^k ≤ 2`. -/
lemma sum_inv_two_pow_le (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / (2 : ℝ) ^ k) ≤ 2 := by
  have h : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / (2 : ℝ) ^ k) = 2 - 2 / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
      ring
  rw [h K]
  have : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ K := by positivity
  linarith

/-- Elementary weighted geometric sum bound `∑_{k < K} (k + 1) / 2^k ≤ 4`. -/
lemma sum_succ_div_two_pow_le (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k + 1 : ℝ) / (2 : ℝ) ^ k) ≤ 4 := by
  have h : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k + 1 : ℝ) / (2 : ℝ) ^ k) =
      4 - (2 * (n : ℝ) + 4) / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ]
      field_simp
      ring
  rw [h K]
  have hpos : (0 : ℝ) ≤ (2 * (K : ℝ) + 4) / (2 : ℝ) ^ K := by positivity
  linarith

/-- Explicit dyadic tail estimate for the inverse-square sum of zeta zero heights above `T ≥ 10`. -/
theorem dyadic_zeroCount_inv_sq_sum_le (T : ℝ) (hT : 10 ≤ T) (K : ℕ) :
    ∑ k ∈ Finset.range K,
      ((zeroCount ((2 : ℝ) ^ (k + 1) * T) : ℝ) - (zeroCount ((2 : ℝ) ^ k * T) : ℝ)) /
        ((2 : ℝ) ^ k * T) ^ 2 ≤ (2 * Real.log T + 10) / T := by
  have hT_pos : 0 < T := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hterm : ∀ k ∈ Finset.range K,
      ((zeroCount ((2 : ℝ) ^ (k + 1) * T) : ℝ) - (zeroCount ((2 : ℝ) ^ k * T) : ℝ)) /
        ((2 : ℝ) ^ k * T) ^ 2 ≤
        (1 / T) * (((k + 1 : ℝ)) / (2 : ℝ) ^ k) +
          ((Real.log T + 3) / T) * (1 / (2 : ℝ) ^ k) := by
    intro k _
    set x : ℝ := (2 : ℝ) ^ k * T
    have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hx_ge : 10 ≤ x := by
      dsimp [x]
      nlinarith
    have hx_pos : 0 < x := by linarith
    have h2x_eq : (2 : ℝ) ^ (k + 1) * T = 2 * x := by
      dsimp [x]
      ring
    have h2x_ge : 10 ≤ 2 * x := by linarith
    have hzc : (zeroCount (2 * x) : ℝ) ≤
        ((2 * x) / (2 * Real.pi)) * Real.log (2 * x) + 5 * Real.log (2 * x) + 23 :=
      zeroCount_le_explicit (2 * x) h2x_ge
    have hzc_nonneg : (0 : ℝ) ≤ (zeroCount x : ℝ) := Nat.cast_nonneg _
    have hlog_nonneg : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (2 * x) ≤ (k + 1 : ℝ) + Real.log T := by
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [← h2x_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      nlinarith
    have hnum : (zeroCount (2 * x) : ℝ) - (zeroCount x : ℝ) ≤
        x * ((k + 1 : ℝ) + Real.log T + 3) := by
      have h1 : (2 * x) / (2 * Real.pi) ≤ x / 2 := by
        have hpi_pos : 0 < Real.pi := by linarith
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h2 : ((2 * x) / (2 * Real.pi)) * Real.log (2 * x) ≤ (x / 2) * Real.log (2 * x) :=
        mul_le_mul_of_nonneg_right h1 hlog_nonneg
      have h3 : 5 * Real.log (2 * x) ≤ (x / 2) * Real.log (2 * x) :=
        mul_le_mul_of_nonneg_right (by linarith) hlog_nonneg
      have h5 : x * Real.log (2 * x) ≤ x * ((k + 1 : ℝ) + Real.log T) :=
        mul_le_mul_of_nonneg_left hlog_le hx_pos.le
      nlinarith
    rw [h2x_eq]
    calc
      ((zeroCount (2 * x) : ℝ) - (zeroCount x : ℝ)) / x ^ 2
          ≤ (x * ((k + 1 : ℝ) + Real.log T + 3)) / x ^ 2 := by
            gcongr
      _ = (1 / T) * (((k + 1 : ℝ)) / (2 : ℝ) ^ k) +
            ((Real.log T + 3) / T) * (1 / (2 : ℝ) ^ k) := by
            dsimp [x]
            field_simp
            ring
  calc
    ∑ k ∈ Finset.range K,
        ((zeroCount ((2 : ℝ) ^ (k + 1) * T) : ℝ) - (zeroCount ((2 : ℝ) ^ k * T) : ℝ)) /
          ((2 : ℝ) ^ k * T) ^ 2
        ≤ ∑ k ∈ Finset.range K,
            ((1 / T) * (((k + 1 : ℝ)) / (2 : ℝ) ^ k) +
              ((Real.log T + 3) / T) * (1 / (2 : ℝ) ^ k)) :=
          Finset.sum_le_sum hterm
    _ = (1 / T) * (∑ k ∈ Finset.range K, ((k + 1 : ℝ) / (2 : ℝ) ^ k)) +
          ((Real.log T + 3) / T) * (∑ k ∈ Finset.range K, (1 / (2 : ℝ) ^ k)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 / T) * 4 + ((Real.log T + 3) / T) * 2 := by
          have hlogT_nonneg : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
          gcongr
          · exact sum_succ_div_two_pow_le K
          · exact sum_inv_two_pow_le K
    _ = (2 * Real.log T + 10) / T := by
          ring

/-! ### Part 2: Smoothed Chebyshev Function and Explicit Perron Tail Estimates -/

/-- The first-order smoothed Chebyshev function `ψ₁(x) = ∫₀ˣ ψ(t) dt`. -/
noncomputable def psi1 (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Chebyshev.psi t

/-- Interval integrability of `Chebyshev.psi` on any bounded interval. -/
lemma intervalIntegrable_chebyshevPsi (a b : ℝ) :
    IntervalIntegrable Chebyshev.psi volume a b := Chebyshev.psi_mono.intervalIntegrable

/-- Interval integral of a constant supported on `[c, ∞)` over `[0, x]` with `0 ≤ c ≤ x`. -/
lemma intervalIntegral_indicator_const_Ici {c x a : ℝ} (hc0 : 0 ≤ c) (hcx : c ≤ x) :
    ∫ t in (0 : ℝ)..x, Set.indicator (Set.Ici c) (fun _ ↦ a) t = a * (x - c) := by
  rw [intervalIntegral.integral_of_le (hc0.trans hcx),
    MeasureTheory.setIntegral_indicator measurableSet_Ici,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
  have hvol : volume (Set.Ioc 0 x ∩ Set.Ici c) = ENNReal.ofReal (x - c) := by
    apply le_antisymm
    · calc volume (Set.Ioc 0 x ∩ Set.Ici c)
          ≤ volume (Set.Icc c x) := measure_mono fun t ht ↦ ⟨ht.2, ht.1.2⟩
        _ = ENNReal.ofReal (x - c) := Real.volume_Icc
    · calc ENNReal.ofReal (x - c)
          = volume (Set.Ioc c x) := Real.volume_Ioc.symm
        _ ≤ volume (Set.Ioc 0 x ∩ Set.Ici c) :=
            measure_mono fun t ht ↦ ⟨⟨hc0.trans_lt ht.1, ht.2⟩, ht.1.le⟩
  rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hcx)]

/-- Exact von Mangoldt sum representation `ψ₁(x) = ∑_{1 ≤ n ≤ x} Λ(n) (x - n)`. -/
theorem psi1_eq_sum_vonMangoldt (x : ℝ) (hx : 0 ≤ x) :
    psi1 x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - (n : ℝ)) := by
  unfold psi1
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      Chebyshev.psi t = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        Set.indicator (Set.Ici (n : ℝ)) (fun _ ↦ ArithmeticFunction.vonMangoldt n) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    rw [Chebyshev.psi]
    simp only [Set.indicator, Set.mem_Ici, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_filter]
    constructor
    · rintro ⟨hn0, hnt⟩
      have hnt' : (n : ℝ) ≤ t := (Nat.le_floor_iff ht.1).mp hnt
      exact ⟨⟨hn0, (Nat.le_floor_iff hx).mpr (le_trans hnt' ht.2)⟩, hnt'⟩
    · rintro ⟨⟨hn0, _⟩, hnt'⟩
      exact ⟨hn0, (Nat.le_floor_iff ht.1).mpr hnt'⟩
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ n ∈ s, IntervalIntegrable (f n) volume 0 x) →
      IntervalIntegrable (fun t ↦ ∑ n ∈ s, f n t) volume 0 x ∧
      ∫ t in (0 : ℝ)..x, ∑ n ∈ s, f n t = ∑ n ∈ s, ∫ t in (0 : ℝ)..x, f n t := by
    intro s f hf
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty, intervalIntegral.integral_zero]
      exact ⟨intervalIntegrable_const, trivial⟩
    | cons a s ha ih =>
      have ha_int : IntervalIntegrable (f a) volume 0 x := hf a (Finset.mem_cons_self a s)
      obtain ⟨hs_int, hs_eq⟩ := ih (fun n hn ↦ hf n (Finset.mem_cons_of_mem hn))
      simp only [Finset.sum_cons]
      exact ⟨ha_int.add hs_int, by rw [intervalIntegral.integral_add ha_int hs_int, hs_eq]⟩
  rw [intervalIntegral.integral_congr hcongr]
  rw [(hsum (Finset.Ioc 0 ⌊x⌋₊)
    (fun n t ↦ Set.indicator (Set.Ici (n : ℝ)) (fun _ ↦ ArithmeticFunction.vonMangoldt n) t)
    (fun n _ ↦ intervalIntegrable_iff.mpr
      ((intervalIntegrable_iff.mp intervalIntegrable_const).indicator measurableSet_Ici))).2]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp (Finset.mem_Ioc.mp hn).2
  exact intervalIntegral_indicator_const_Ici (Nat.cast_nonneg n) hnx

/-- Upper smoothing-window inequality `ψ(x) ≤ (ψ₁(x + h) - ψ₁(x)) / h`. -/
lemma psi_le_psi1_diff_div (x h : ℝ) (hh : 0 < h) :
    Chebyshev.psi x ≤ (psi1 (x + h) - psi1 x) / h := by
  rw [le_div_iff₀ hh]
  have hdiff : psi1 (x + h) - psi1 x = ∫ t in x..(x + h), Chebyshev.psi t := by
    unfold psi1
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_chebyshevPsi 0 x) (intervalIntegrable_chebyshevPsi x (x + h))
    linarith
  rw [hdiff]
  have hconst : Chebyshev.psi x * h = ∫ _ in x..(x + h), Chebyshev.psi x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hconst]
  exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
    (intervalIntegrable_chebyshevPsi x (x + h)) (fun t ht ↦ Chebyshev.psi_mono ht.1)

/-- Lower smoothing-window inequality `(ψ₁(x) - ψ₁(x - h)) / h ≤ ψ(x)`. -/
lemma psi1_diff_div_le_psi (x h : ℝ) (hh : 0 < h) :
    (psi1 x - psi1 (x - h)) / h ≤ Chebyshev.psi x := by
  rw [div_le_iff₀ hh]
  have hsplit : psi1 x - psi1 (x - h) = ∫ t in (x - h)..x, Chebyshev.psi t := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_chebyshevPsi 0 (x - h)) (intervalIntegrable_chebyshevPsi (x - h) x)
    dsimp only [psi1]
    linarith
  rw [hsplit]
  have hle : ∫ t in (x - h)..x, Chebyshev.psi t ≤ ∫ _ in (x - h)..x, Chebyshev.psi x := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_chebyshevPsi (x - h) x) intervalIntegrable_const
    intro t ht
    exact Chebyshev.psi_mono ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

/-- Transfer of a uniform error bound on `ψ₁(y) - y²/2` over `[x - h, x + h]` to `|ψ(x) - x|`. -/
lemma abs_psi_sub_self_le_of_psi1_bound (x h M : ℝ) (hh : 0 < h)
    (hM : ∀ y ∈ Set.Icc (x - h) (x + h), |psi1 y - y ^ 2 / 2| ≤ M) :
    |Chebyshev.psi x - x| ≤ 2 * M / h + h / 2 := by
  have h1 : |psi1 x - x ^ 2 / 2| ≤ M := hM x ⟨by linarith, by linarith⟩
  have h2 : |psi1 (x + h) - (x + h) ^ 2 / 2| ≤ M := hM (x + h) ⟨by linarith, by linarith⟩
  have h3 : |psi1 (x - h) - (x - h) ^ 2 / 2| ≤ M := hM (x - h) ⟨by linarith, by linarith⟩
  rw [abs_le] at h1 h2 h3 ⊢
  have hup := psi_le_psi1_diff_div x h hh
  have hlo := psi1_diff_div_le_psi x h hh
  have hne : h ≠ 0 := ne_of_gt hh
  constructor
  · have h_num : x * h - h ^ 2 / 2 - 2 * M ≤ psi1 x - psi1 (x - h) := by nlinarith
    have h_div : (x * h - h ^ 2 / 2 - 2 * M) / h ≤ (psi1 x - psi1 (x - h)) / h :=
      div_le_div_of_nonneg_right h_num hh.le
    have h_eq : (x * h - h ^ 2 / 2 - 2 * M) / h = x - (2 * M / h + h / 2) := by
      field_simp
      ring
    linarith
  · have h_num : psi1 (x + h) - psi1 x ≤ x * h + h ^ 2 / 2 + 2 * M := by nlinarith
    have h_div : (psi1 (x + h) - psi1 x) / h ≤ (x * h + h ^ 2 / 2 + 2 * M) / h :=
      div_le_div_of_nonneg_right h_num hh.le
    have h_eq : (x * h + h ^ 2 / 2 + 2 * M) / h = x + (2 * M / h + h / 2) := by
      field_simp
      ring
    linarith

/-- Optimal window-width smoothing transfer `|ψ(x) - x| ≤ 2 √M`. -/
theorem abs_psi_sub_self_le_two_sqrt_of_psi1_bound (x M : ℝ) (hM0 : 0 < M)
    (hM : ∀ y ∈ Set.Icc (x - 2 * Real.sqrt M) (x + 2 * Real.sqrt M),
      |psi1 y - y ^ 2 / 2| ≤ M) :
    |Chebyshev.psi x - x| ≤ 2 * Real.sqrt M := by
  have hh : 0 < 2 * Real.sqrt M := by positivity
  have h1 := abs_psi_sub_self_le_of_psi1_bound x (2 * Real.sqrt M) M hh hM
  have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0.le
  have heq : 2 * M / (2 * Real.sqrt M) + 2 * Real.sqrt M / 2 = 2 * Real.sqrt M := by
    field_simp
    nlinarith [hsq]
  linarith

/-- Individual Perron zero-term magnitude bound `‖x^(ρ+1) / (ρ (ρ+1))‖ ≤ x^(Re ρ + 1) / |Im ρ|²`. -/
lemma norm_perron_zero_term_le (x : ℝ) (hx : 1 ≤ x) (ρ : ℂ) (hγ : 0 < |ρ.im|) :
    ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖ ≤ x ^ (ρ.re + 1) / |ρ.im| ^ 2 := by
  have hx0 : 0 < x := by linarith
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : (ρ + 1).re = ρ.re + 1 := by simp
  rw [hre]
  have h1 : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
  have h2 : |ρ.im| ≤ ‖ρ + 1‖ := by
    simpa using Complex.abs_im_le_norm (ρ + 1)
  have hden : |ρ.im| ^ 2 ≤ ‖ρ‖ * ‖ρ + 1‖ := by
    rw [sq]
    exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

/-- Finite-sum bound for Perron zero terms inside a zero-free strip `Re(ρ) ≤ 1 - δ`. -/
lemma norm_sum_perron_zero_terms_le (x δ : ℝ) (hx : 1 ≤ x) (S : Finset ℂ)
    (hγ : ∀ ρ ∈ S, 0 < |ρ.im|) (hre : ∀ ρ ∈ S, ρ.re ≤ 1 - δ) :
    ‖∑ ρ ∈ S, (x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖ ≤
      x ^ 2 * Real.exp (-δ * Real.log x) * ∑ ρ ∈ S, 1 / |ρ.im| ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (2 - δ) = x ^ 2 * Real.exp (-δ * Real.log x) := by
    rw [sub_eq_add_neg, Real.rpow_add hx0, show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_def_of_pos hx0, mul_comm (Real.log x) (-δ)]
  calc
    ‖∑ ρ ∈ S, (x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖
        ≤ ∑ ρ ∈ S, ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ S, (x ^ 2 * Real.exp (-δ * Real.log x)) * (1 / |ρ.im| ^ 2) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        calc
          ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖
              ≤ x ^ (ρ.re + 1) / |ρ.im| ^ 2 := norm_perron_zero_term_le x hx ρ (hγ ρ hρ)
          _ ≤ x ^ (2 - δ) / |ρ.im| ^ 2 := by
              apply div_le_div_of_nonneg_right _ (sq_nonneg _)
              exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [hre ρ hρ])
          _ = x ^ 2 * Real.exp (-δ * Real.log x) * (1 / |ρ.im| ^ 2) := by
              rw [hpow, mul_one_div]
    _ = x ^ 2 * Real.exp (-δ * Real.log x) * ∑ ρ ∈ S, 1 / |ρ.im| ^ 2 := by
        rw [Finset.mul_sum]

/-- Optimal truncation-height balance for a smoothed Perron remainder of the form
`y² (C₁ exp(-log y / (R log T)) + C₂ (log T + C₃) / T)`. -/
lemma smoothed_perron_balanced_bound (y R C₁ C₂ C₃ : ℝ)
    (hR : 0 < R) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃)
    (hy : Real.exp (100 * R) ≤ y)
    (hperron : ∀ T : ℝ, 10 ≤ T →
      |psi1 y - y ^ 2 / 2| ≤
        y ^ 2 * (C₁ * Real.exp (-Real.log y / (R * Real.log T)) +
          C₂ * (Real.log T + C₃) / T)) :
    |psi1 y - y ^ 2 / 2| ≤
      y ^ 2 * (C₁ + C₂ * C₃ + 2 * C₂) * Real.exp (-(1 / 2) * Real.sqrt (Real.log y / R)) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy
  have hlogy : 100 * R ≤ Real.log y := by
    rw [← Real.log_exp (100 * R)]
    exact Real.log_le_log (Real.exp_pos _) hy
  have hdiv : 100 ≤ Real.log y / R := (le_div_iff₀ hR).2 hlogy
  set u := Real.sqrt (Real.log y / R)
  have hu10 : 10 ≤ u := by
    have h100 : (10 : ℝ) = Real.sqrt 100 := by norm_num
    rw [h100]
    exact Real.sqrt_le_sqrt hdiv
  have hu_pos : 0 < u := by linarith
  set T := Real.exp u
  have hT10 : 10 ≤ T := by
    have := Real.add_one_le_exp u
    linarith
  have hlogT : Real.log T = u := Real.log_exp u
  have hu_sq : u ^ 2 = Real.log y / R := Real.sq_sqrt (by linarith)
  have hterm1 : -Real.log y / (R * Real.log T) = -u := by
    rw [hlogT]
    have hlogy_eq : Real.log y = R * u ^ 2 := by
      field_simp [hR.ne'] at hu_sq
      linarith
    rw [hlogy_eq]
    field_simp [hR.ne', hu_pos.ne']
  have hexp_le : Real.exp (-u) ≤ Real.exp (-(1 / 2) * u) :=
    Real.exp_le_exp.2 (by linarith)
  have hu_exp : u * Real.exp (-u) ≤ 2 * Real.exp (-(1 / 2) * u) := by
    have h1 : u / 2 + 1 ≤ Real.exp (u / 2) := Real.add_one_le_exp (u / 2)
    have h2 : u ≤ 2 * Real.exp (u / 2) := by linarith
    have h3 : u * Real.exp (-u) ≤ 2 * Real.exp (u / 2) * Real.exp (-u) := by gcongr
    have h4 : Real.exp (u / 2) * Real.exp (-u) = Real.exp (-(1 / 2) * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  have hmain := hperron T hT10
  rw [hterm1, hlogT] at hmain
  have hdivT : C₂ * (u + C₃) / T = C₂ * (u * Real.exp (-u)) + C₂ * C₃ * Real.exp (-u) := by
    rw [show T = Real.exp u from rfl, div_eq_mul_inv, ← Real.exp_neg]
    ring
  rw [hdivT] at hmain
  calc
    |psi1 y - y ^ 2 / 2|
        ≤ y ^ 2 * (C₁ * Real.exp (-u) + (C₂ * (u * Real.exp (-u)) + C₂ * C₃ * Real.exp (-u))) :=
      hmain
    _ ≤ y ^ 2 * (C₁ * Real.exp (-(1 / 2) * u) +
          (C₂ * (2 * Real.exp (-(1 / 2) * u)) + C₂ * C₃ * Real.exp (-(1 / 2) * u))) := by
      gcongr
    _ = y ^ 2 * (C₁ + C₂ * C₃ + 2 * C₂) * Real.exp (-(1 / 2) * u) := by ring

/-- Explicit threshold ensuring the optimal smoothing window satisfies `2 √M ≤ x / 2` and
`x / 2 ≥ exp(100 R)`. -/
noncomputable def smoothedPerronThreshold (R C₁ C₂ C₃ : ℝ) : ℝ :=
  max (2 * Real.exp (100 * R))
    (Real.exp (2 * R * (4 * Real.log (max 1 (8 * Real.sqrt (C₁ + C₂ * C₃ + 2 * C₂)))) ^ 2 + 2))

/-- Explicit de la Vallée Poussin exponential error bound on `|ψ(x) - x|` derived from a
smoothed Perron remainder estimate via optimal windowing. -/
theorem abs_psi_sub_self_exp_bound_of_smoothed_perron (x R C₁ C₂ C₃ : ℝ)
    (hR : 0 < R) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃)
    (hx : smoothedPerronThreshold R C₁ C₂ C₃ ≤ x)
    (hperron : ∀ y : ℝ, Real.exp (100 * R) ≤ y → ∀ T : ℝ, 10 ≤ T →
      |psi1 y - y ^ 2 / 2| ≤
        y ^ 2 * (C₁ * Real.exp (-Real.log y / (R * Real.log T)) +
          C₂ * (Real.log T + C₃) / T)) :
    |Chebyshev.psi x - x| ≤
      4 * Real.sqrt (C₁ + C₂ * C₃ + 2 * C₂) * x *
        Real.exp (-(1 / (4 * Real.sqrt (2 * R))) * Real.sqrt (Real.log x)) := by
  set K : ℝ := C₁ + C₂ * C₃ + 2 * C₂
  have hK : 0 < K := by positivity
  unfold smoothedPerronThreshold at hx
  have hx1 : 2 * Real.exp (100 * R) ≤ x := le_trans (le_max_left _ _) hx
  have hx2 :
      Real.exp (2 * R * (4 * Real.log (max 1 (8 * Real.sqrt K))) ^ 2 + 2) ≤ x :=
    le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := by linarith [Real.exp_pos (100 * R)]
  have hlogx_ge :
      2 * R * (4 * Real.log (max 1 (8 * Real.sqrt K))) ^ 2 + 2 ≤ Real.log x := by
    rw [← Real.log_exp (2 * R * (4 * Real.log (max 1 (8 * Real.sqrt K))) ^ 2 + 2)]
    exact Real.log_le_log (Real.exp_pos _) hx2
  have hlogx_ge2 : 2 ≤ Real.log x := by
    have hnn : 0 ≤ 2 * R * (4 * Real.log (max 1 (8 * Real.sqrt K))) ^ 2 := by positivity
    linarith
  set M : ℝ := (2 * x) ^ 2 * K * Real.exp (-(1 / 2) * Real.sqrt (Real.log x / (2 * R)))
  have hM_pos : 0 < M := by positivity
  have h2sqrtM :
      2 * Real.sqrt M =
        4 * Real.sqrt K * x *
          Real.exp (-(1 / (4 * Real.sqrt (2 * R))) * Real.sqrt (Real.log x)) := by
    have hsqrt_exp :
        Real.sqrt (Real.exp (-(1 / 2) * Real.sqrt (Real.log x / (2 * R)))) =
          Real.exp (-(1 / (4 * Real.sqrt (2 * R))) * Real.sqrt (Real.log x)) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)),
        ← Real.exp_add]
      congr 1
      rw [Real.sqrt_div (by linarith : 0 ≤ Real.log x) (2 * R)]
      ring
    calc
      2 * Real.sqrt M
          = 2 * (Real.sqrt ((2 * x) ^ 2) * Real.sqrt K *
              Real.sqrt (Real.exp (-(1 / 2) * Real.sqrt (Real.log x / (2 * R))))) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      _ = 2 * (2 * x * Real.sqrt K *
            Real.exp (-(1 / (4 * Real.sqrt (2 * R))) * Real.sqrt (Real.log x))) := by
            rw [Real.sqrt_sq (by positivity : 0 ≤ 2 * x), hsqrt_exp]
      _ = 4 * Real.sqrt K * x *
            Real.exp (-(1 / (4 * Real.sqrt (2 * R))) * Real.sqrt (Real.log x)) := by
            ring
  have h2sqrtM_le : 2 * Real.sqrt M ≤ x / 2 := by
    set L : ℝ := Real.log (max 1 (8 * Real.sqrt K))
    have hL_nonneg : 0 ≤ L := Real.log_nonneg (le_max_left _ _)
    have h4L : 4 * L * Real.sqrt (2 * R) ≤ Real.sqrt (Real.log x) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * L * Real.sqrt (2 * R))]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * R)]
      linarith
    have hL_le : L ≤ (1 / (4 * Real.sqrt (2 * R))) * Real.sqrt (Real.log x) := by
      have hpos : 0 < 4 * Real.sqrt (2 * R) := by positivity
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
      linarith
    have h8K_le :
        8 * Real.sqrt K ≤
          Real.exp ((1 / (4 * Real.sqrt (2 * R))) * Real.sqrt (Real.log x)) := by
      calc
        8 * Real.sqrt K ≤ max 1 (8 * Real.sqrt K) := le_max_right _ _
        _ = Real.exp L :=
          (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).symm
        _ ≤ Real.exp ((1 / (4 * Real.sqrt (2 * R))) * Real.sqrt (Real.log x)) :=
          Real.exp_le_exp.mpr hL_le
    have hprod_le :
        8 * Real.sqrt K *
          Real.exp (-(1 / (4 * Real.sqrt (2 * R))) * Real.sqrt (Real.log x)) ≤ 1 := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact h8K_le
    rw [h2sqrtM]
    nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) h2e
  have hM_bound :
      ∀ y ∈ Set.Icc (x - 2 * Real.sqrt M) (x + 2 * Real.sqrt M), |psi1 y - y ^ 2 / 2| ≤ M := by
    intro y hy
    have hy_lo : x / 2 ≤ y := by linarith [hy.1, h2sqrtM_le]
    have hy_hi : y ≤ 2 * x := by linarith [hy.2, h2sqrtM_le, hx_pos]
    have hy_pos : 0 < y := by linarith
    have hy_exp : Real.exp (100 * R) ≤ y := by linarith [hx1]
    have hbal :=
      smoothed_perron_balanced_bound y R C₁ C₂ C₃ hR hC₁ hC₂ hC₃ hy_exp (hperron y hy_exp)
    have hlogy : Real.log x / 2 ≤ Real.log y := by
      have h1 : Real.log (x / 2) ≤ Real.log y := Real.log_le_log (by positivity) hy_lo
      rw [Real.log_div (ne_of_gt hx_pos) (by norm_num)] at h1
      linarith
    have hexp_le :
        Real.exp (-(1 / 2) * Real.sqrt (Real.log y / R)) ≤
          Real.exp (-(1 / 2) * Real.sqrt (Real.log x / (2 * R))) := by
      apply Real.exp_le_exp.mpr
      have hdiv : Real.log x / (2 * R) ≤ Real.log y / R := by
        rw [show Real.log x / (2 * R) = (Real.log x / 2) / R by ring]
        exact div_le_div_of_nonneg_right hlogy (le_of_lt hR)
      have hsqrt : Real.sqrt (Real.log x / (2 * R)) ≤ Real.sqrt (Real.log y / R) :=
        Real.sqrt_le_sqrt hdiv
      linarith
    calc
      |psi1 y - y ^ 2 / 2|
          ≤ y ^ 2 * K * Real.exp (-(1 / 2) * Real.sqrt (Real.log y / R)) := hbal
      _ ≤ (2 * x) ^ 2 * K * Real.exp (-(1 / 2) * Real.sqrt (Real.log x / (2 * R))) := by
            gcongr
  simpa [h2sqrtM] using abs_psi_sub_self_le_two_sqrt_of_psi1_bound x M hM_pos hM_bound

/-! ### Part 3: Explicit Bounds `|ψ(x) - x| ≤ ε x / (log x)^k` on Standard Ranges -/

/-- Elementary bound `(log x)^k exp(-c √(log x)) ≤ (2k)! / c^(2k)` for `x > 1` and `c > 0`. -/
lemma log_pow_mul_exp_neg_sqrt_log_le (x c : ℝ) (hx : 1 < x) (hc : 0 < c) (k : ℕ) :
    (Real.log x) ^ k * Real.exp (-c * Real.sqrt (Real.log x)) ≤
      ((2 * k).factorial : ℝ) / c ^ (2 * k) := by
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (le_of_lt hx)
  set u := Real.sqrt (Real.log x)
  have hu2 : Real.log x = u ^ 2 := (Real.sq_sqrt hlog).symm
  have hcu : 0 ≤ c * u := by positivity
  have hexp := Real.pow_div_factorial_le_exp (c * u) hcu (2 * k)
  rw [div_le_iff₀ (by positivity)] at hexp
  rw [hu2, ← pow_mul, show -c * u = -(c * u) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos (c * u)), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    u ^ (2 * k) * c ^ (2 * k) = (c * u) ^ (2 * k) := by rw [mul_pow]; ring
    _ ≤ Real.exp (c * u) * ((2 * k).factorial : ℝ) := hexp
    _ = ((2 * k).factorial : ℝ) * Real.exp (c * u) := by ring

/-- Explicit threshold `X₀(A, c, k, ε)` above which `A x exp(-c √(log x)) ≤ ε x / (log x)^k`. -/
noncomputable def explicitLogPowThreshold (A c : ℝ) (k : ℕ) (ε : ℝ) : ℝ :=
  Real.exp (((2 / c) * Real.log (max 1 (A * ((2 * k).factorial : ℝ) /
    (ε * (c / 2) ^ (2 * k))))) ^ 2 + 1)

/-- Conversion of an explicit exponential bound `|ψ(x) - x| ≤ A x exp(-c √(log x))` to the
explicit logarithmic-power bound `|ψ(x) - x| ≤ ε x / (log x)^k` on `x ≥ X₀(A, c, k, ε)`. -/
theorem abs_psi_sub_self_le_div_log_pow_of_exp_bound (x A c ε : ℝ) (k : ℕ)
    (hA : 0 < A) (hc : 0 < c) (hε : 0 < ε)
    (hx : explicitLogPowThreshold A c k ε ≤ x)
    (hexp : |Chebyshev.psi x - x| ≤ A * x * Real.exp (-c * Real.sqrt (Real.log x))) :
    |Chebyshev.psi x - x| ≤ ε * x / (Real.log x) ^ k := by
  set M : ℝ := max 1 (A * ((2 * k).factorial : ℝ) / (ε * (c / 2) ^ (2 * k)))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  have hM2 : A * ((2 * k).factorial : ℝ) / (ε * (c / 2) ^ (2 * k)) ≤ M := le_max_right _ _
  unfold explicitLogPowThreshold at hx
  have hlog_ge : ((2 / c) * Real.log M) ^ 2 + 1 ≤ Real.log x := by
    have hpos : 0 < Real.exp (((2 / c) * Real.log M) ^ 2 + 1) := Real.exp_pos _
    calc ((2 / c) * Real.log M) ^ 2 + 1
        = Real.log (Real.exp (((2 / c) * Real.log M) ^ 2 + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hpos hx
  have hlog_pos : 0 < Real.log x := by nlinarith [sq_nonneg ((2 / c) * Real.log M)]
  have hx1 : 1 < x := by
    have : Real.exp 0 < Real.exp (((2 / c) * Real.log M) ^ 2 + 1) := by
      apply Real.exp_lt_exp.mpr
      nlinarith [sq_nonneg ((2 / c) * Real.log M)]
    rw [Real.exp_zero] at this
    exact lt_of_lt_of_le this hx
  have hx0 : 0 < x := by linarith
  have hsqrt : (2 / c) * Real.log M ≤ Real.sqrt (Real.log x) := by
    have hnonneg : 0 ≤ (2 / c) * Real.log M := mul_nonneg (by positivity) (Real.log_nonneg hM1)
    rw [← Real.sqrt_sq hnonneg]
    apply Real.sqrt_le_sqrt
    linarith
  have hlogM_le : Real.log M ≤ (c / 2) * Real.sqrt (Real.log x) := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ c / 2 by positivity)
    calc Real.log M = (c / 2) * ((2 / c) * Real.log M) := by field_simp
      _ ≤ (c / 2) * Real.sqrt (Real.log x) := hmul
  have hexp2 : Real.exp (-(c / 2) * Real.sqrt (Real.log x)) ≤ M⁻¹ := by
    calc Real.exp (-(c / 2) * Real.sqrt (Real.log x))
        ≤ Real.exp (-Real.log M) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log M))⁻¹ := Real.exp_neg _
      _ = M⁻¹ := by rw [Real.exp_log hM0]
  have hfac := log_pow_mul_exp_neg_sqrt_log_le x (c / 2) hx1 (by positivity) k
  refine le_trans hexp ?_
  rw [le_div_iff₀ (pow_pos hlog_pos k)]
  have hsplit : Real.exp (-c * Real.sqrt (Real.log x)) =
      Real.exp (-(c / 2) * Real.sqrt (Real.log x)) *
      Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod : A * ((2 * k).factorial : ℝ) / (c / 2) ^ (2 * k) * M⁻¹ ≤ ε := by
    have h1 : A * ((2 * k).factorial : ℝ) / (c / 2) ^ (2 * k) ≤ ε * M := by
      have h2 : A * ((2 * k).factorial : ℝ) ≤ M * (ε * (c / 2) ^ (2 * k)) :=
        (div_le_iff₀ (by positivity)).mp hM2
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc A * ((2 * k).factorial : ℝ) / (c / 2) ^ (2 * k) * M⁻¹
        ≤ (ε * M) * M⁻¹ := by gcongr
      _ = ε := by field_simp
  calc A * x * Real.exp (-c * Real.sqrt (Real.log x)) * (Real.log x) ^ k
      = x * (A * ((Real.log x) ^ k * Real.exp (-(c / 2) * Real.sqrt (Real.log x))) *
          Real.exp (-(c / 2) * Real.sqrt (Real.log x))) := by
        rw [hsplit]; ring
    _ ≤ x * (A * (((2 * k).factorial : ℝ) / (c / 2) ^ (2 * k)) * M⁻¹) := by
        gcongr
    _ = x * (A * ((2 * k).factorial : ℝ) / (c / 2) ^ (2 * k) * M⁻¹) := by ring
    _ ≤ x * ε := by gcongr
    _ = ε * x := by ring

/-- End-to-end explicit bound `|ψ(x) - x| ≤ ε x / (log x)^k` from a smoothed Perron
remainder estimate, valid for all `x` above an explicit closed-form threshold. -/
theorem abs_psi_sub_self_le_div_log_pow_of_smoothed_perron (x R C₁ C₂ C₃ ε : ℝ) (k : ℕ)
    (hR : 0 < R) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃) (hε : 0 < ε)
    (hx : max (smoothedPerronThreshold R C₁ C₂ C₃)
      (explicitLogPowThreshold (4 * Real.sqrt (C₁ + C₂ * C₃ + 2 * C₂))
        (1 / (4 * Real.sqrt (2 * R))) k ε) ≤ x)
    (hperron : ∀ y : ℝ, Real.exp (100 * R) ≤ y → ∀ T : ℝ, 10 ≤ T →
      |psi1 y - y ^ 2 / 2| ≤
        y ^ 2 * (C₁ * Real.exp (-Real.log y / (R * Real.log T)) +
          C₂ * (Real.log T + C₃) / T)) :
    |Chebyshev.psi x - x| ≤ ε * x / (Real.log x) ^ k := by
  have hexp := abs_psi_sub_self_exp_bound_of_smoothed_perron x R C₁ C₂ C₃ hR hC₁ hC₂ hC₃
    (le_trans (le_max_left _ _) hx) hperron
  exact abs_psi_sub_self_le_div_log_pow_of_exp_bound x
    (4 * Real.sqrt (C₁ + C₂ * C₃ + 2 * C₂)) (1 / (4 * Real.sqrt (2 * R))) ε k
    (by positivity) (by positivity) hε (le_trans (le_max_right _ _) hx) hexp

/-- Lowering the logarithmic exponent `k` in an explicit Chebyshev bound `|ψ(x) - x|
    ≤ ε x / (log x)^k`
on a range `x ≥ x₀ > 1` improves the constant by `(log x₀)^(k - j)`. -/
lemma abs_psi_sub_self_le_div_log_pow_of_le (x x₀ ε : ℝ) (j k : ℕ)
    (hx₀ : 1 < x₀) (hx : x₀ ≤ x) (hε : 0 ≤ ε) (hjk : j ≤ k)
    (hbound : |Chebyshev.psi x - x| ≤ ε * x / (Real.log x) ^ k) :
    |Chebyshev.psi x - x| ≤ (ε / (Real.log x₀) ^ (k - j)) * x / (Real.log x) ^ j := by
  have hx₀_pos : 0 < x₀ := by linarith
  have hx_pos : 0 < x := by linarith
  have hlog0 : 0 < Real.log x₀ := Real.log_pos hx₀
  have hlog_le : Real.log x₀ ≤ Real.log x := Real.log_le_log hx₀_pos hx
  have hlogx : 0 < Real.log x := lt_of_lt_of_le hlog0 hlog_le
  have hk : Real.log x ^ k = Real.log x ^ (k - j) * Real.log x ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjk]
  refine hbound.trans ?_
  rw [hk, div_mul_eq_mul_div, div_div]
  gcongr

/-- Explicit elementary upper bound `ψ(x) - θ(x) ≤ √x (log x)²` for all `x ≥ 1`. -/
theorem psi_sub_theta_le_sqrt_mul_log_sq (x : ℝ) (hx : 1 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ Real.sqrt x * (Real.log x) ^ 2 := by
  have hx0 : 0 ≤ x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hsub : Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n),
        ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psi, Chebyshev.theta]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊) Nat.Prime]
    have hprime : ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt p =
        ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, Real.log p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
    rw [hprime, add_sub_cancel_left]
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n)) IsPrimePow]
    have hzero : ∑ n ∈ ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n)).filter
        (fun n => ¬ IsPrimePow n), ArithmeticFunction.vonMangoldt n = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnp : ¬ IsPrimePow n := (Finset.mem_filter.mp hn).2
      rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_right hnp]
    rw [hzero, add_zero, Finset.filter_filter]
  set S := (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n)
  set P := Finset.Icc 2 ⌊Real.sqrt x⌋₊
  set M := Finset.Icc 2 ⌊Real.log x / Real.log 2⌋₊
  have hS_sub : S ⊆ (P ×ˢ M).image (fun pm => pm.1 ^ pm.2) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ioc, hnp, hpp⟩
    have hn_le : (n : ℝ) ≤ x :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn_ioc).2) (Nat.floor_le hx0)
    rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [pow_one] at hnp
      exact hnp hp
    have hp_sq_le : (p : ℝ) ^ 2 ≤ x := by
      have h1 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      exact_mod_cast le_trans (Nat.cast_le.mpr h1) hn_le
    have hp_le_sqrt : (p : ℝ) ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg p)]
      exact Real.sqrt_le_sqrt hp_sq_le
    have hpP : p ∈ P := Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_floor hp_le_sqrt⟩
    have h2k_le : (2 : ℝ) ^ k ≤ x := by
      have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      exact_mod_cast le_trans (Nat.cast_le.mpr h1) hn_le
    have hk_le : (k : ℝ) ≤ Real.log x / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h2k_le
      rwa [Real.log_pow] at hlog
    have hkM : k ∈ M := Finset.mem_Icc.mpr ⟨hk2, Nat.le_floor hk_le⟩
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨hpP, hkM⟩, rfl⟩
  have hterm : ∀ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ Real.log x / 2 := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ioc, hnp, hpp⟩
    have hn_le : (n : ℝ) ≤ x :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn_ioc).2) (Nat.floor_le hx0)
    rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [pow_one] at hnp
      exact hnp hp
    have hp_sq_le : (p : ℝ) ^ 2 ≤ x := by
      have h1 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      exact_mod_cast le_trans (Nat.cast_le.mpr h1) hn_le
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    have h1 : Real.log ((p : ℝ) ^ 2) ≤ Real.log x :=
      Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) 2) hp_sq_le
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hS_card : (S.card : ℝ) ≤ Real.sqrt x * (Real.log x / Real.log 2) := by
    have hcard : S.card ≤ P.card * M.card :=
      (Finset.card_le_card hS_sub).trans
        (Finset.card_image_le.trans (by rw [Finset.card_product]))
    have hP : (P.card : ℝ) ≤ Real.sqrt x := by
      have h1 : P.card ≤ ⌊Real.sqrt x⌋₊ := by
        rw [Nat.card_Icc]
        omega
      exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (Real.sqrt_nonneg x))
    have hM : (M.card : ℝ) ≤ Real.log x / Real.log 2 := by
      have h1 : M.card ≤ ⌊Real.log x / Real.log 2⌋₊ := by
        rw [Nat.card_Icc]
        omega
      exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (div_nonneg hlogx hlog2_pos.le))
    calc (S.card : ℝ) ≤ (P.card : ℝ) * (M.card : ℝ) := by exact_mod_cast hcard
      _ ≤ Real.sqrt x * (Real.log x / Real.log 2) := by gcongr
  rw [hsub]
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n
      ≤ ∑ _n ∈ S, (Real.log x / 2) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (Real.log x / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.sqrt x * (Real.log x / Real.log 2)) * (Real.log x / 2) := by gcongr
    _ = Real.sqrt x * (Real.log x) ^ 2 * (1 / (2 * Real.log 2)) := by ring
    _ ≤ Real.sqrt x * (Real.log x) ^ 2 * 1 := by
        gcongr
        rw [div_le_one (by linarith)]
        linarith
    _ = Real.sqrt x * (Real.log x) ^ 2 := by ring

/-- Transfer of an explicit Chebyshev `ψ` bound `|ψ(x) - x| ≤ ε x / (log x)^k` to `θ(x)`. -/
theorem abs_theta_sub_self_le_of_psi_bound (x ε : ℝ) (k : ℕ) (hx : 1 ≤ x)
    (hbound : |Chebyshev.psi x - x| ≤ ε * x / (Real.log x) ^ k) :
    |Chebyshev.theta x - x| ≤ ε * x / (Real.log x) ^ k + Real.sqrt x * (Real.log x) ^ 2 := by
  have h1 : Chebyshev.theta x ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
  have h2 : Chebyshev.psi x - Chebyshev.theta x ≤ Real.sqrt x * (Real.log x) ^ 2 :=
    psi_sub_theta_le_sqrt_mul_log_sq x hx
  have h3 := abs_le.mp hbound
  rw [abs_le]
  constructor <;> linarith

end PaperLib.NumberTheory.PrimeCounting.Explicit.ExplicitPsi
