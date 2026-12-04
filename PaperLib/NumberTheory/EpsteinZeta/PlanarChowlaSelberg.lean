module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.NumberTheory.EpsteinZeta.UpperHalfPlane
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Chowla–Selberg Fourier–Bessel Expansion for the 2D Epstein Zeta Function

This module establishes an exponential comparison bound for `Real.besselK`, proves the
Chowla–Selberg Fourier–Bessel expansion of `UpperHalfPlane.epsteinZeta` for real exponents `1 < s`,
and computes the termwise horizontal partial derivative $\partial_x \zeta(s, x + iy)$ by uniform
convergence on `ℝ`.

## Main declarations

* `Real.besselK_le_exp_mul`: exponential comparison bound for `Real.besselK` on `[c, ∞)`.
* `UpperHalfPlane.summable_epsteinZeta_chowlaSelberg`: absolute summability of the
  Chowla–Selberg Fourier–Bessel series for `1 < s` and `z : ℍ`.
* `UpperHalfPlane.epsteinZeta_chowlaSelberg`: the Chowla–Selberg Fourier–Bessel expansion for
  `1 < s` and `z : ℍ`.
* `UpperHalfPlane.summable_deriv_re_epsteinZeta_chowlaSelberg`: absolute summability of the
  differentiated Chowla–Selberg series in `Re z`.
* `UpperHalfPlane.hasDerivAt_epsteinZeta_re_chowlaSelberg`,
  `UpperHalfPlane.deriv_re_epsteinZeta_chowlaSelberg`: horizontal derivative formula for
  `x ↦ ζ(s, x + iy)` via the Chowla–Selberg expansion.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators UpperHalfPlane

namespace Real

/-- Exponential comparison bound for `Real.besselK`:
for `0 < c ≤ x`, `besselK ν x ≤ exp (-(x - c)) * besselK ν c`. -/
theorem besselK_le_exp_mul (ν : ℝ) {c x : ℝ} (hc : 0 < c) (hcx : c ≤ x) :
    besselK ν x ≤ exp (-(x - c)) * besselK ν c := by
  have hx : 0 < x := hc.trans_le hcx
  rw [besselK_def, besselK_def, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun t ↦ by positivity) ?_ ?_
  · exact ((besselKIntegrable_def ν c).mp (besselKIntegrable_of_pos ν hc)).const_mul _
  · filter_upwards with t
    have hcosh : 1 ≤ cosh t := one_le_cosh t
    have hexp : exp (-x * cosh t) ≤ exp (-(x - c)) * exp (-c * cosh t) := by
      rw [← exp_add, exp_le_exp]
      nlinarith
    calc exp (-x * cosh t) * cosh (ν * t)
        ≤ (exp (-(x - c)) * exp (-c * cosh t)) * cosh (ν * t) :=
          mul_le_mul_of_nonneg_right hexp (cosh_pos _).le
      _ = exp (-(x - c)) * (exp (-c * cosh t) * cosh (ν * t)) := by ring

end Real

namespace UpperHalfPlane

private lemma riemannZeta_ofReal_re_eq_tsum_pnat {α : ℝ} (hα : 1 < α) :
    (riemannZeta (α : ℂ)).re = ∑' n : ℕ+, (n : ℝ) ^ (-α) := by
  have hre : 1 < (α : ℂ).re := by simpa using hα
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hsumR : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-α) := by
    have hnat : Summable fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ α :=
      Real.summable_one_div_nat_rpow.mpr hα
    have hshift := (summable_nat_add_iff 1).mpr hnat
    refine hshift.congr fun k ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, one_div, ← Real.rpow_neg (by positivity)]
  have htermC : ∀ k : ℕ,
      (1 : ℂ) / ((k : ℂ) + 1) ^ (α : ℂ) = ((((k : ℝ) + 1) ^ (-α) : ℝ) : ℂ) := fun k ↦ by
    rw [one_div, Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.cpow_neg]
    push_cast; rfl
  have hsumC : Summable fun k : ℕ ↦ (1 : ℂ) / ((k : ℂ) + 1) ^ (α : ℂ) :=
    (hsumR.hasSum.map Complex.ofRealCLM Complex.ofRealCLM.continuous).summable.congr
      fun k ↦ (htermC k).symm
  have hmap := Complex.reCLM.map_tsum hsumC
  change Complex.reCLM (∑' k : ℕ, 1 / ((k : ℂ) + 1) ^ (α : ℂ)) = _
  rw [hmap]
  have hterm : (fun k : ℕ ↦ Complex.reCLM (1 / ((k : ℂ) + 1) ^ (α : ℂ))) =
      fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-α) := by
    ext k
    rw [htermC k]
    exact Complex.ofReal_re _
  have hcast : (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-α)) =
      fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (-α)) := by
    ext k; push_cast; rfl
  rw [hterm, hcast]
  exact (tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ (k : ℝ) ^ (-α))).symm

private lemma summable_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2) := by
  have hdom : Summable fun n : ℤ ↦ (Real.exp (-c)) ^ n.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · simpa using summable_geometric_of_lt_one (Real.exp_pos (-c)).le
        (Real.exp_lt_one_iff.mpr (by linarith))
    · refine (summable_geometric_of_lt_one (Real.exp_pos (-c)).le
        (Real.exp_lt_one_iff.mpr (by linarith))).congr fun n ↦ by simp
  refine hdom.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hsq : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnat : (n.natAbs : ℕ) ≤ n.natAbs ^ 2 := by
      rw [sq]; exact Nat.le_mul_self n.natAbs
    have hreal : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by exact_mod_cast hnat
    have hcast : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
      rcases Int.natAbs_eq n with h | h
      · have hr : (n : ℝ) = (n.natAbs : ℝ) := by
          calc (n : ℝ) = ((n.natAbs : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) h
            _ = (n.natAbs : ℝ) := Int.cast_natCast _
        rw [hr]
      · have hr : (n : ℝ) = -(n.natAbs : ℝ) := by
          calc (n : ℝ) = ((-(n.natAbs : ℤ) : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) h
            _ = -(n.natAbs : ℝ) := by rw [Int.cast_neg, Int.cast_natCast]
        rw [hr, neg_sq]
    exact hreal.trans_eq hcast
  nlinarith

private lemma summable_pnat_rpow_mul_besselK (α ν : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℕ+ ↦ (k : ℝ) ^ α * Real.besselK ν (c * k) := by
  let r : ℝ := Real.exp (-c)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_ge α
  let C : ℝ := Real.exp c * Real.besselK ν c
  have hC_nn : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (Real.besselK_pos _ hc).le
  have hdom : Summable fun k : ℕ+ ↦ C * ((k : ℝ) ^ K * r ^ (k : ℕ)) :=
    ((summable_pow_mul_geometric_of_norm_lt_one K
      (by simpa [Real.norm_eq_abs, abs_of_pos hr_pos] using hr_lt)).mul_left C).subtype _
  refine hdom.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.besselK_pos _ (by positivity)).le)
    fun k ↦ ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr k.2
  have hcx : c ≤ c * (k : ℝ) := by nlinarith
  have hb : Real.besselK ν (c * k) ≤ C * r ^ (k : ℕ) := by
    refine (Real.besselK_le_exp_mul ν hc hcx).trans_eq ?_
    dsimp [C, r]
    rw [← Real.exp_nat_mul]
    calc Real.exp (-(c * (k : ℝ) - c)) * Real.besselK ν c
        = Real.exp (c + (k : ℝ) * (-c)) * Real.besselK ν c := by congr 2; ring
      _ = (Real.exp c * Real.exp ((k : ℝ) * (-c))) * Real.besselK ν c := by rw [Real.exp_add]
      _ = Real.exp c * Real.besselK ν c * Real.exp ((k : ℝ) * (-c)) := by ring
  have hk_pow : (k : ℝ) ^ α ≤ (k : ℝ) ^ K := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hk1 hK
  have hb_nn : 0 ≤ Real.besselK ν (c * k) := (Real.besselK_pos _ (by positivity)).le
  calc (k : ℝ) ^ α * Real.besselK ν (c * k)
      ≤ (k : ℝ) ^ K * (C * r ^ (k : ℕ)) := by gcongr
    _ = C * ((k : ℝ) ^ K * r ^ (k : ℕ)) := by ring

private lemma tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = f 0 + ∑' k : ℕ+, (f k + f (-k)) := by
  let e : Unit ⊕ (ℕ+ × Bool) ≃ ℤ :=
    { toFun := fun
        | .inl () => 0
        | .inr (k, true) => (k : ℤ)
        | .inr (k, false) => -(k : ℤ)
      invFun := fun n ↦
        if h0 : n = 0 then .inl ()
        else if hpos : 0 < n then .inr (⟨n.natAbs, Int.natAbs_pos.mpr h0⟩, true)
        else .inr (⟨n.natAbs, Int.natAbs_pos.mpr h0⟩, false)
      left_inv := fun
        | .inl () => rfl
        | .inr (k, true) => by
          dsimp only
          have hk0 : ¬ (k : ℤ) = 0 := Int.natCast_ne_zero.mpr k.ne_zero
          have hkpos : (0 : ℤ) < k := by positivity
          simp only [hk0, ↓reduceDIte, hkpos]
          exact congrArg (fun x ↦ Sum.inr (x, true)) (PNat.eq (Int.natAbs_natCast k))
        | .inr (k, false) => by
          dsimp only
          have hk0 : ¬ -(k : ℤ) = 0 := neg_ne_zero.mpr (Int.natCast_ne_zero.mpr k.ne_zero)
          have hkneg : ¬ (0 : ℤ) < -(k : ℤ) := by
            have : (0 : ℤ) < k := by positivity
            omega
          simp only [hk0, ↓reduceDIte, hkneg, Int.natAbs_neg]
          exact congrArg (fun x ↦ Sum.inr (x, false)) (PNat.eq (Int.natAbs_natCast k))
      right_inv := fun n ↦ by
        dsimp only
        split_ifs with h0 hpos
        · exact h0.symm
        · exact Int.natAbs_of_nonneg hpos.le
        · have hneg : n ≤ 0 := not_lt.mp hpos
          change -((n.natAbs : ℕ) : ℤ) = n
          rw [Int.ofNat_natAbs_of_nonpos hneg, neg_neg] }
  rw [← e.tsum_eq]
  have hsum : Summable fun x ↦ f (e x) := e.summable_iff.mpr hf
  have hinr : Summable fun x : ℕ+ × Bool ↦ f (e (.inr x)) :=
    hsum.comp_injective Sum.inr_injective
  rw [(hsum.comp_injective Sum.inl_injective).tsum_sum hinr,
    tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  congr 1
  rw [hinr.tsum_prod' (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun k ↦ ?_
  rw [tsum_fintype, Fintype.sum_bool]
  rfl

private lemma divisors_rpow_le_self {s : ℝ} (hs : 1 < s) (n : ℕ+) :
    ∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s) ≤ (n : ℝ) := by
  calc ∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s)
      ≤ ∑ _d ∈ (n : ℕ).divisors, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_mem_divisors hd)
          exact Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith)
    _ = ((n : ℕ).divisors.card : ℝ) := by simp
    _ ≤ (n : ℝ) := by exact_mod_cast Nat.card_divisors_le_self n

private lemma norm_pnat_rpow_divisors_besselK_mul_le {s : ℝ} (hs : 1 < s) (α : ℝ) {y : ℝ}
    (hy : 0 < y) (n : ℕ+) {t : ℝ} (ht : |t| ≤ 1) :
    ‖(n : ℝ) ^ α * (∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s)) *
        Real.besselK (s - 1 / 2) (2 * Real.pi * n * y) * t‖ ≤
      (n : ℝ) ^ (α + 1) * Real.besselK (s - 1 / 2) (2 * Real.pi * y * n) := by
  have hb_pos : 0 < Real.besselK (s - 1 / 2) (2 * Real.pi * n * y) :=
    Real.besselK_pos _ (by positivity)
  have hsum_nn : 0 ≤ ∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdiv : ∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s) ≤ (n : ℝ) :=
    divisors_rpow_le_self hs n
  have hpow : (n : ℝ) ^ α * (n : ℝ) = (n : ℝ) ^ (α + 1) := by
    nth_rw 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add (by positivity)]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_of_nonneg hsum_nn,
    abs_of_pos hb_pos]
  calc (n : ℝ) ^ α * (∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s)) *
        Real.besselK (s - 1 / 2) (2 * Real.pi * n * y) * |t|
      ≤ (n : ℝ) ^ α * (n : ℝ) * Real.besselK (s - 1 / 2) (2 * Real.pi * n * y) * 1 := by
        gcongr
    _ = (n : ℝ) ^ (α + 1) * Real.besselK (s - 1 / 2) (2 * Real.pi * y * n) := by
        rw [hpow, mul_one]; ring_nf

/-- Absolute summability of the Chowla–Selberg Fourier–Bessel series for `1 < s` and `z : ℍ`. -/
theorem summable_epsteinZeta_chowlaSelberg {s : ℝ} (hs : 1 < s) (z : ℍ) :
    Summable fun n : ℕ+ ↦
      (n : ℝ) ^ (s - 1 / 2) * (∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s)) *
        Real.besselK (s - 1 / 2) (2 * Real.pi * n * z.im) *
        Real.cos (2 * Real.pi * n * z.re) := by
  have hdom : Summable fun n : ℕ+ ↦
      (n : ℝ) ^ (s + 1 / 2) * Real.besselK (s - 1 / 2) (2 * Real.pi * z.im * n) :=
    summable_pnat_rpow_mul_besselK (s + 1 / 2) (s - 1 / 2) (by positivity)
  refine hdom.of_norm_bounded fun n ↦ ?_
  exact (norm_pnat_rpow_divisors_besselK_mul_le hs (s - 1 / 2) z.im_pos n
    (Real.abs_cos_le_one (2 * Real.pi * n * z.re))).trans_eq (by congr 2; ring)

private lemma tsum_add_sq_add_sq_rpow {s : ℝ} (hs : 1 < s) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∑' n : ℤ, ((u + n) ^ 2 + a ^ 2) ^ (-s)) =
      (Real.pi ^ s / Real.Gamma s) *
        (Real.pi ^ (1 / 2 - s) * Real.Gamma (s - 1 / 2) * a ^ (1 - 2 * s) +
          4 * a ^ (1 / 2 - s) * ∑' k : ℕ+,
            (k : ℝ) ^ (s - 1 / 2) * Real.besselK (s - 1 / 2) (2 * Real.pi * k * a) *
              Real.cos (2 * Real.pi * k * u)) := by
  have hs_pos : 0 < s := by linarith
  have hs_half : 0 < s - 1 / 2 := by linarith
  have hG_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs_pos
  let F : ℤ → ℝ → ℝ :=
    fun n t ↦ t ^ (s - 1) * Real.exp (-(Real.pi * ((u + n) ^ 2 + a ^ 2) * t))
  have hF_int : ∀ n : ℤ, IntegrableOn (F n) (Ioi 0) := fun n ↦
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs_pos (by positivity)
  have hF_val : ∀ n : ℤ,
      ∫ t in Ioi (0 : ℝ), F n t =
        Real.pi ^ (-s) * Real.Gamma s * ((u + n) ^ 2 + a ^ 2) ^ (-s) := by
    intro n
    have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi hs_pos
      (by positivity : 0 < Real.pi * ((u + n) ^ 2 + a ^ 2))
    refine hi.trans ?_
    rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow Real.pi_pos.le (by positivity),
      mul_inv, ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_neg (by positivity)]
    ring
  have hF_sum : Summable fun n : ℤ ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    have hnorm_eq : ∀ n : ℤ,
        ∫ t in Ioi (0 : ℝ), ‖F n t‖ = ∫ t in Ioi (0 : ℝ), F n t := fun n ↦
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
    simp_rw [hnorm_eq, hF_val]
    let z₀ : ℍ := UpperHalfPlane.mk (u + Complex.I * a) (by simp [ha])
    have hsum_bd : Summable fun n : ℤ ↦ ((u + n) ^ 2 + a ^ 2) ^ (-s) := by
      have h1 := (summable_epsteinZeta hs z₀).comp_injective
        (i := fun n : ℤ ↦ (⟨((1 : ℤ), n), by simp⟩ : {p : ℤ × ℤ // p ≠ 0}))
        fun m n hmn ↦ congrArg (Prod.snd ∘ Subtype.val) hmn
      refine (h1.mul_left (a ^ (-s))).congr fun n ↦ ?_
      have hns : Complex.normSq ((z₀ : ℂ) + n) = (u + n) ^ 2 + a ^ 2 := by
        rw [Complex.normSq_apply]
        simp [z₀]
        ring
      have hz₀_im : z₀.im = a := by simp [z₀]
      dsimp only [Function.comp_apply]
      rw [Int.cast_one, one_mul, hns, hz₀_im, ← mul_assoc, ← Real.rpow_add ha,
        neg_add_cancel, Real.rpow_zero, one_mul]
    exact hsum_bd.mul_left _
  have hLHS := (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  simp_rw [hF_val, tsum_mul_left] at hLHS
  let G : ℤ → ℝ → ℝ := fun n t ↦
    t ^ (s - 3 / 2) * Real.exp (-(Real.pi * a ^ 2 * t) - Real.pi * (n : ℝ) ^ 2 / t) *
      Real.cos (2 * Real.pi * n * u)
  have h_poisson : ∀ t ∈ Ioi (0 : ℝ), ∑' n : ℤ, F n t = ∑' n : ℤ, G n t := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hF_eq : (fun n : ℤ ↦ F n t) = fun n : ℤ ↦
        (t ^ (s - 1) * Real.exp (-(Real.pi * a ^ 2 * t))) *
          Real.exp (-(Real.pi * t * (u + n) ^ 2)) := by
      ext n; dsimp [F]
      rw [mul_assoc (t ^ (s - 1)), ← Real.exp_add]
      congr 2; ring
    have harg_eq : ∀ n : ℤ,
        -Real.pi * ((t⁻¹ : ℝ) : ℂ) * (n : ℂ) ^ 2 + 2 * Real.pi * (-Complex.I * u) * n =
          ((-(Real.pi * (n : ℝ) ^ 2 / t) : ℝ) : ℂ) +
            ((-(2 * Real.pi * (n : ℝ) * u) : ℝ) : ℂ) * Complex.I := by
      intro n
      push_cast
      rw [div_eq_mul_inv]
      ring
    have hre_add_I : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).re = x := fun x y ↦ by simp
    have him_add_I : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).im = y := fun x y ↦ by simp
    have hsum_lhs : Summable fun n : ℤ ↦ Complex.exp
        (-Real.pi * ((t⁻¹ : ℝ) : ℂ) * (n : ℂ) ^ 2 + 2 * Real.pi * (-Complex.I * u) * n) := by
      refine Summable.of_norm
        ((summable_exp_neg_mul_sq (by positivity : 0 < Real.pi * t⁻¹)).congr fun n ↦ ?_)
      rw [Complex.norm_exp, harg_eq n, hre_add_I, div_eq_mul_inv]
      congr 1; ring
    have hsum_rhs : Summable fun n : ℤ ↦
        Complex.exp (-Real.pi / ((t⁻¹ : ℝ) : ℂ) *
          ((n : ℂ) + Complex.I * (-Complex.I * u)) ^ 2) := by
      have hdom : Summable fun n : ℤ ↦
          Real.exp (Real.pi * t * u ^ 2) * Real.exp (-(Real.pi * t / 2) * (n : ℝ) ^ 2) :=
        (summable_exp_neg_mul_sq (by positivity : 0 < Real.pi * t / 2)).mul_left _
      refine Summable.of_norm_bounded hdom fun n ↦ ?_
      rw [Complex.norm_exp]
      have hre : (-Real.pi / ((t⁻¹ : ℝ) : ℂ) *
          ((n : ℂ) + Complex.I * (-Complex.I * u)) ^ 2).re = -Real.pi * t * (u + n) ^ 2 := by
        have hid : ((n : ℂ) + Complex.I * (-Complex.I * u)) = ((u + n : ℝ) : ℂ) := by
          calc ((n : ℂ) + Complex.I * (-Complex.I * u))
              = (n : ℂ) - Complex.I ^ 2 * u := by ring
            _ = (n : ℂ) + u := by rw [Complex.I_sq]; ring
            _ = ((u + n : ℝ) : ℂ) := by push_cast; ring
        rw [hid, div_eq_mul_inv, ← Complex.ofReal_inv, inv_inv]
        norm_cast
      rw [hre, ← Real.exp_add, Real.exp_le_exp]
      have hsq : (n : ℝ) ^ 2 ≤ 2 * (u + n) ^ 2 + 2 * u ^ 2 := by
        nlinarith [sq_nonneg (2 * u + n)]
      nlinarith [mul_pos Real.pi_pos ht_pos]
    have hq := Complex.tsum_exp_neg_quadratic (a := ((t⁻¹ : ℝ) : ℂ))
      (by simp [ht_pos]) (-Complex.I * u)
    have hre_q := congrArg Complex.re hq
    have hL_map : (∑' n : ℤ, Complex.exp
        (-Real.pi * ((t⁻¹ : ℝ) : ℂ) * (n : ℂ) ^ 2 +
          2 * Real.pi * (-Complex.I * u) * n)).re =
        ∑' n : ℤ, Real.exp (-(Real.pi * (n : ℝ) ^ 2 / t)) * Real.cos (2 * Real.pi * n * u) := by
      change Complex.reCLM (∑' n : ℤ, _) = _
      rw [Complex.reCLM.map_tsum hsum_lhs]
      refine tsum_congr fun n ↦ ?_
      change (Complex.exp _).re = _
      rw [Complex.exp_re, harg_eq n, hre_add_I, him_add_I, Real.cos_neg]
    have hR_map : (1 / ((t⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ∑' n : ℤ, Complex.exp
        (-Real.pi / ((t⁻¹ : ℝ) : ℂ) * ((n : ℂ) + Complex.I * (-Complex.I * u)) ^ 2)).re =
        t ^ (1 / 2 : ℝ) * ∑' n : ℤ, Real.exp (-(Real.pi * t * (u + n) ^ 2)) := by
      have hcoeff : (1 / ((t⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow (inv_pos.mpr ht_pos).le, one_div, ← Complex.ofReal_inv,
          Real.inv_rpow ht_pos.le, inv_inv]
      rw [hcoeff, Complex.re_ofReal_mul]
      congr 1
      change Complex.reCLM (∑' n : ℤ, _) = _
      rw [Complex.reCLM.map_tsum hsum_rhs]
      refine tsum_congr fun n ↦ ?_
      change (Complex.exp _).re = _
      have hid : ((n : ℂ) + Complex.I * (-Complex.I * u)) = ((u + n : ℝ) : ℂ) := by
        calc ((n : ℂ) + Complex.I * (-Complex.I * u))
            = (n : ℂ) - Complex.I ^ 2 * u := by ring
          _ = (n : ℂ) + u := by rw [Complex.I_sq]; ring
          _ = ((u + n : ℝ) : ℂ) := by push_cast; ring
      rw [hid, div_eq_mul_inv, ← Complex.ofReal_inv, inv_inv]
      norm_cast
      congr 1; ring
    rw [hL_map, hR_map] at hre_q
    have hsum_theta : ∑' n : ℤ, Real.exp (-(Real.pi * t * (u + n) ^ 2)) =
        t ^ (-(1 / 2 : ℝ)) *
          ∑' n : ℤ, Real.exp (-(Real.pi * (n : ℝ) ^ 2 / t)) * Real.cos (2 * Real.pi * n * u) := by
      rw [hre_q, ← mul_assoc, Real.rpow_neg ht_pos.le,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos ht_pos _).ne', one_mul]
    rw [hF_eq, tsum_mul_left, hsum_theta, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp [G]
    have htp : t ^ (s - 1) * t ^ (-(1 / 2 : ℝ)) = t ^ (s - 3 / 2) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    calc t ^ (s - 1) * Real.exp (-(Real.pi * a ^ 2 * t)) * t ^ (-(1 / 2 : ℝ)) *
          (Real.exp (-(Real.pi * (n : ℝ) ^ 2 / t)) * Real.cos (2 * Real.pi * n * u))
        = (t ^ (s - 1) * t ^ (-(1 / 2 : ℝ))) *
            (Real.exp (-(Real.pi * a ^ 2 * t)) * Real.exp (-(Real.pi * (n : ℝ) ^ 2 / t))) *
            Real.cos (2 * Real.pi * n * u) := by ring
      _ = G n t := by rw [htp, ← Real.exp_add, ← sub_eq_add_neg]
  have hG_zero_int : IntegrableOn (G 0) (Ioi 0) := by
    have h := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs_half
      (by positivity : 0 < Real.pi * a ^ 2)
    refine h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp [G]; rw [show s - 1 / 2 - 1 = s - 3 / 2 by ring]; simp
  have hG_zero_val : ∫ t in Ioi (0 : ℝ), G 0 t =
      Real.pi ^ (1 / 2 - s) * Real.Gamma (s - 1 / 2) * a ^ (1 - 2 * s) := by
    have hcon : ∫ t in Ioi (0 : ℝ), G 0 t =
        ∫ t in Ioi (0 : ℝ), t ^ (s - 1 / 2 - 1) * Real.exp (-(Real.pi * a ^ 2 * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        dsimp [G]; rw [show s - 1 / 2 - 1 = s - 3 / 2 by ring]; simp
    rw [hcon,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs_half (by positivity : 0 < Real.pi * a ^ 2),
      one_div, Real.inv_rpow (by positivity), Real.mul_rpow Real.pi_pos.le (sq_nonneg a),
      mul_inv, ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le,
      ← Real.rpow_neg ha.le,
      show -(s - 1 / 2) = 1 / 2 - s by ring,
      show -((2 : ℕ) * (s - 1 / 2)) = 1 - 2 * s by push_cast; ring]
    ring
  let K_part : ℕ+ → ℝ → ℝ := fun k t ↦
    t ^ (s - 3 / 2) * Real.exp (-(Real.pi * a ^ 2 * t) - Real.pi * (k : ℝ) ^ 2 / t)
  have hK_int : ∀ k : ℕ+, IntegrableOn (K_part k) (Ioi 0) := by
    intro k
    let g : ℝ → ℝ := fun w ↦
      w ^ (s - 1 / 2 - 1) * Real.exp (-(2 * Real.pi * k * a / 2) * (w + w⁻¹))
    have hg : IntegrableOn g (Ioi 0) := Real.integrableOn_bassetMacdonald (s - 1 / 2)
      (by positivity : 0 < 2 * Real.pi * k * a)
    have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff g 0
      (by positivity : 0 < a / k)).mpr (by rw [mul_zero]; exact hg)
    refine IntegrableOn.congr_fun (hcomp.const_mul (((k : ℝ) / a) ^ (s - 3 / 2)))
      (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    dsimp [K_part, g]
    have hmul_pow : ((k : ℝ) / a) ^ (s - 3 / 2) * ((a / k * t) ^ (s - 1 / 2 - 1)) =
        t ^ (s - 3 / 2) := by
      rw [show s - 1 / 2 - 1 = s - 3 / 2 by ring, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp [ha.ne']
    rw [← mul_assoc, hmul_pow]
    congr 2; field_simp [ht.ne', ha.ne']; ring
  have hK_val : ∀ k : ℕ+, ∫ t in Ioi (0 : ℝ), K_part k t =
      2 * (k : ℝ) ^ (s - 1 / 2) * a ^ (1 / 2 - s) *
        Real.besselK (s - 1 / 2) (2 * Real.pi * k * a) := by
    intro k
    let g : ℝ → ℝ := fun w ↦
      w ^ (s - 1 / 2 - 1) * Real.exp (-(2 * Real.pi * k * a / 2) * (w + w⁻¹))
    have hcon : ∫ t in Ioi (0 : ℝ), K_part k t =
        ∫ t in Ioi (0 : ℝ), ((k : ℝ) / a) ^ (s - 3 / 2) * g (a / k * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      dsimp [K_part, g]
      have hmul_pow : ((k : ℝ) / a) ^ (s - 3 / 2) * ((a / k * t) ^ (s - 1 / 2 - 1)) =
          t ^ (s - 3 / 2) := by
        rw [show s - 1 / 2 - 1 = s - 3 / 2 by ring,
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; field_simp [ha.ne']
      rw [← mul_assoc, hmul_pow]; congr 2; field_simp [ht.ne', ha.ne']; ring
    have hb_eq : ∫ x in Ioi (0 : ℝ), g x =
        2 * Real.besselK (s - 1 / 2) (2 * Real.pi * k * a) := by
      rw [Real.besselK_eq_basset_integral _ (by positivity)]
      ring
    rw [hcon, integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi g 0 (by positivity : 0 < a / k),
      mul_zero, smul_eq_mul, inv_div, hb_eq]
    have hpow_ka : ((k : ℝ) / a) ^ (s - 3 / 2) * ((k : ℝ) / a) =
        (k : ℝ) ^ (s - 1 / 2) * a ^ (1 / 2 - s) := by
      nth_rw 2 [← Real.rpow_one ((k : ℝ) / a)]
      rw [← Real.rpow_add (by positivity), show s - 3 / 2 + 1 = s - 1 / 2 by ring,
        Real.div_rpow (Nat.cast_nonneg _) ha.le, div_eq_mul_inv,
        ← Real.rpow_neg ha.le, show -(s - 1 / 2) = 1 / 2 - s by ring]
    linear_combination 2 * Real.besselK (s - 1 / 2) (2 * Real.pi * k * a) * hpow_ka
  have hG_int : ∀ n : ℤ, IntegrableOn (G n) (Ioi 0) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · exact hG_zero_int
    · let k : ℕ+ := ⟨n.natAbs, Int.natAbs_pos.mpr hn⟩
      have hkn : (n : ℝ) ^ 2 = (k : ℝ) ^ 2 := by exact_mod_cast (Int.natAbs_sq n).symm
      have hcon : IntegrableOn (fun t ↦ K_part k t * Real.cos (2 * Real.pi * n * u)) (Ioi 0) :=
        (hK_int k).mul_const _
      refine hcon.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp [G, K_part]; rw [hkn]
  have hG_sum : Summable fun n : ℤ ↦ ∫ t in Ioi (0 : ℝ), ‖G n t‖ := by
    let B : ℤ → ℝ := fun n ↦
      if n = 0 then ∫ t in Ioi (0 : ℝ), G 0 t
      else 2 * (n.natAbs : ℝ) ^ (s - 1 / 2) * a ^ (1 / 2 - s) *
        Real.besselK (s - 1 / 2) (2 * Real.pi * n.natAbs * a)
    have hB_pos_sum : Summable fun k : ℕ+ ↦ B k := by
      have hsum := (summable_pnat_rpow_mul_besselK (s - 1 / 2) (s - 1 / 2)
        (by positivity : 0 < 2 * Real.pi * a)).mul_left (2 * a ^ (1 / 2 - s))
      refine hsum.congr fun k ↦ ?_
      have hk0 : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr k.ne_zero
      simp only [B, hk0, ↓reduceIte, Int.natAbs_natCast]
      ring_nf
    have hB_nat : Summable fun n : ℕ ↦ B n := by
      refine (summable_nat_add_iff 1).mp ?_
      have h1 : Summable fun n : ℕ ↦ B ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℤ) :=
        hB_pos_sum.comp_injective (i := fun n : ℕ ↦ (⟨n + 1, Nat.succ_pos n⟩ : ℕ+))
          fun m n hmn ↦ Nat.succ.inj (congrArg PNat.val hmn)
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hB_sum : Summable B := by
      rw [summable_int_iff_summable_nat_and_neg]
      refine ⟨hB_nat, hB_nat.congr fun n ↦ ?_⟩
      simp [B]
    refine hB_sum.of_nonneg_of_le
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)
      fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · refine setIntegral_mono_on (hG_int 0).norm hG_zero_int measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := ht
      dsimp [G]
      have h0 : (2 : ℝ) * Real.pi * ((0 : ℤ) : ℝ) * u = 0 := by simp
      have h1 : Real.pi * ((0 : ℤ) : ℝ) ^ 2 / t = 0 := by simp
      rw [h0, h1, Real.cos_zero, mul_one, sub_zero]
      exact le_of_eq (Real.norm_of_nonneg (by positivity))
    · let k : ℕ+ := ⟨n.natAbs, Int.natAbs_pos.mpr hn⟩
      have hkn : (n : ℝ) ^ 2 = (k : ℝ) ^ 2 := by exact_mod_cast (Int.natAbs_sq n).symm
      have hle := setIntegral_mono_on (hG_int n).norm (hK_int k) measurableSet_Ioi
        fun t (ht : 0 < t) ↦ by
          dsimp [G, K_part]
          rw [abs_mul,
            abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le), hkn]
          exact mul_le_of_le_one_right
            (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
            (Real.abs_cos_le_one _)
      refine hle.trans_eq ?_
      rw [hK_val k]
      simp [B, hn, k]
  have hG_int_sum : Summable fun n : ℤ ↦ ∫ t in Ioi (0 : ℝ), G n t :=
    hG_sum.of_norm_bounded fun _ ↦ norm_integral_le_integral_norm _
  have h_eq_int :
      Real.pi ^ (-s) * Real.Gamma s * ∑' n : ℤ, ((u + n) ^ 2 + a ^ 2) ^ (-s) =
        ∑' n : ℤ, ∫ t in Ioi (0 : ℝ), G n t := by
    calc Real.pi ^ (-s) * Real.Gamma s * ∑' n : ℤ, ((u + n) ^ 2 + a ^ 2) ^ (-s)
        = ∫ t in Ioi (0 : ℝ), ∑' n : ℤ, F n t := hLHS.symm
      _ = ∫ t in Ioi (0 : ℝ), ∑' n : ℤ, G n t :=
          setIntegral_congr_fun measurableSet_Ioi h_poisson
      _ = ∑' n : ℤ, ∫ t in Ioi (0 : ℝ), G n t :=
          (MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum).symm
  have h_split :
      ∑' n : ℤ, ∫ t in Ioi (0 : ℝ), G n t =
        Real.pi ^ (1 / 2 - s) * Real.Gamma (s - 1 / 2) * a ^ (1 - 2 * s) +
          4 * a ^ (1 / 2 - s) * ∑' k : ℕ+,
            (k : ℝ) ^ (s - 1 / 2) * Real.besselK (s - 1 / 2) (2 * Real.pi * k * a) *
              Real.cos (2 * Real.pi * k * u) := by
    rw [tsum_int_split hG_int_sum, hG_zero_val]
    congr 1
    have h_pair : ∀ k : ℕ+,
        (∫ t in Ioi (0 : ℝ), G k t) + (∫ t in Ioi (0 : ℝ), G (-k) t) =
          (4 * a ^ (1 / 2 - s)) *
            ((k : ℝ) ^ (s - 1 / 2) * Real.besselK (s - 1 / 2) (2 * Real.pi * k * a) *
              Real.cos (2 * Real.pi * k * u)) := by
      intro k
      have hGk : ∀ t : ℝ, G k t = K_part k t * Real.cos (2 * Real.pi * k * u) := by
        intro t; dsimp [G, K_part]; simp
      have hGnk : ∀ t : ℝ, G (-k) t = K_part k t * Real.cos (2 * Real.pi * k * u) := by
        intro t
        dsimp [G, K_part]
        simp only [Int.cast_neg, Int.cast_natCast, neg_sq]
        rw [show (2 : ℝ) * Real.pi * (-(k : ℝ)) * u = -(2 * Real.pi * k * u) by ring,
          Real.cos_neg]
      have hI1 : ∫ t in Ioi (0 : ℝ), G k t =
          (∫ t in Ioi (0 : ℝ), K_part k t) * Real.cos (2 * Real.pi * k * u) := by
        simp_rw [hGk]; exact integral_mul_const _ _
      have hI2 : ∫ t in Ioi (0 : ℝ), G (-k) t =
          (∫ t in Ioi (0 : ℝ), K_part k t) * Real.cos (2 * Real.pi * k * u) := by
        simp_rw [hGnk]; exact integral_mul_const _ _
      rw [hI1, hI2, hK_val k]
      ring
    simp_rw [h_pair, tsum_mul_left]
  rw [h_split] at h_eq_int
  have hpi_inv : (Real.pi ^ s / Real.Gamma s) * (Real.pi ^ (-s) * Real.Gamma s) = 1 := by
    rw [div_eq_mul_inv, mul_mul_mul_comm, ← Real.rpow_add Real.pi_pos, add_neg_cancel,
      Real.rpow_zero, one_mul, inv_mul_cancel₀ hG_pos.ne']
  calc (∑' n : ℤ, ((u + n) ^ 2 + a ^ 2) ^ (-s))
      = ((Real.pi ^ s / Real.Gamma s) * (Real.pi ^ (-s) * Real.Gamma s)) *
          (∑' n : ℤ, ((u + n) ^ 2 + a ^ 2) ^ (-s)) := by rw [hpi_inv, one_mul]
    _ = (Real.pi ^ s / Real.Gamma s) *
          (Real.pi ^ (-s) * Real.Gamma s * ∑' n : ℤ, ((u + n) ^ 2 + a ^ 2) ^ (-s)) := by ring
    _ = _ := by rw [h_eq_int]

/-- The Chowla–Selberg Fourier–Bessel expansion of `UpperHalfPlane.epsteinZeta s z` for `1 < s`.
-/
theorem epsteinZeta_chowlaSelberg {s : ℝ} (hs : 1 < s) (z : ℍ) :
    epsteinZeta s z =
      2 * (riemannZeta ((2 * s : ℝ) : ℂ)).re * z.im ^ s +
        2 * Real.sqrt Real.pi * (Real.Gamma (s - 1 / 2) / Real.Gamma s) *
          (riemannZeta ((2 * s - 1 : ℝ) : ℂ)).re * z.im ^ (1 - s) +
        (8 * Real.pi ^ s / Real.Gamma s) * Real.sqrt z.im *
          ∑' n : ℕ+,
            (n : ℝ) ^ (s - 1 / 2) * (∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s)) *
              Real.besselK (s - 1 / 2) (2 * Real.pi * n * z.im) *
              Real.cos (2 * Real.pi * n * z.re) := by
  let Fprod : ℤ × ℤ → ℝ := fun p ↦
    if p = 0 then 0 else z.im ^ s * Complex.normSq ((p.1 : ℂ) * z + p.2) ^ (-s)
  have hF_nonneg : 0 ≤ Fprod := fun p ↦ by
    dsimp [Fprod]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg z.im_pos.le _)
        (Real.rpow_nonneg (Complex.normSq_nonneg _) _)
  have hF_sum : Summable Fprod := by
    let e : Unit ⊕ {p : ℤ × ℤ // p ≠ 0} ≃ ℤ × ℤ :=
      { toFun := fun
          | .inl () => (0, 0)
          | .inr p => p.1
        invFun := fun p ↦ if hp : p = 0 then .inl () else .inr ⟨p, hp⟩
        left_inv := fun
          | .inl () => rfl
          | .inr p => by simp [p.2]
        right_inv := fun p ↦ by
          dsimp only
          split_ifs with hp
          · exact hp.symm
          · rfl }
    rw [← e.summable_iff]
    refine Summable.sum _ (hasSum_fintype _).summable ?_
    exact (summable_epsteinZeta hs z).congr fun p ↦ by simp [Fprod, e, p.2]
  have hF_outer : Summable fun m : ℤ ↦ ∑' n : ℤ, Fprod (m, n) :=
    ((summable_prod_of_nonneg hF_nonneg).mp hF_sum).2
  have hm0 : ∑' n : ℤ, Fprod (0, n) =
      2 * (riemannZeta ((2 * s : ℝ) : ℂ)).re * z.im ^ s := by
    have h0_sum : Summable fun n : ℤ ↦ Fprod (0, n) :=
      ((summable_prod_of_nonneg hF_nonneg).mp hF_sum).1 0
    rw [tsum_int_split h0_sum]
    have hF00 : Fprod (0, 0) = 0 := by simp [Fprod]
    have hpair : ∀ k : ℕ+, Fprod (0, (k : ℤ)) + Fprod (0, -(k : ℤ)) =
        (2 * z.im ^ s) * (k : ℝ) ^ (-(2 * s)) := by
      intro k
      have hk0 : ((0 : ℤ), (k : ℤ)) ≠ 0 := by simp [k.ne_zero]
      have hkn0 : ((0 : ℤ), -(k : ℤ)) ≠ 0 := by simp [k.ne_zero]
      have hns1 : Complex.normSq (((0 : ℤ) : ℂ) * z + (k : ℤ)) = (k : ℝ) ^ 2 := by
        rw [Complex.normSq_apply]; simp; ring
      have hns2 : Complex.normSq (((0 : ℤ) : ℂ) * z + ((-(k : ℤ) : ℤ) : ℂ)) = (k : ℝ) ^ 2 := by
        rw [Complex.normSq_apply]; simp; ring
      have hpow : ((k : ℝ) ^ 2) ^ (-s) = (k : ℝ) ^ (-(2 * s)) := by
        rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring
      dsimp only [Fprod]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkn0), hns1, hns2, hpow]
      ring
    rw [hF00, zero_add]
    simp_rw [hpair, tsum_mul_left,
      ← riemannZeta_ofReal_re_eq_tsum_pnat (by linarith : 1 < 2 * s)]
    ring
  let term : ℕ+ → ℕ+ → ℝ := fun k m ↦
    ((k * m : ℕ) : ℝ) ^ (s - 1 / 2) * (k : ℝ) ^ (1 - 2 * s) *
      Real.besselK (s - 1 / 2) (2 * Real.pi * ((k * m : ℕ) : ℝ) * z.im) *
      Real.cos (2 * Real.pi * ((k * m : ℕ) : ℝ) * z.re)
  have hmk : ∀ k : ℕ+,
      (∑' n : ℤ, Fprod (k, n)) + (∑' n : ℤ, Fprod (-k, n)) =
        (2 * Real.sqrt Real.pi * (Real.Gamma (s - 1 / 2) / Real.Gamma s) * z.im ^ (1 - s)) *
            (k : ℝ) ^ (-(2 * s - 1)) +
          (8 * Real.pi ^ s / Real.Gamma s) * Real.sqrt z.im * ∑' m : ℕ+, term k m := by
    intro k
    have hneg_eq : ∑' n : ℤ, Fprod (-k, n) = ∑' n : ℤ, Fprod (k, n) := by
      rw [← (Equiv.neg ℤ).tsum_eq]
      refine tsum_congr fun n ↦ ?_
      have hk1 : (-(k : ℤ), -n) ≠ 0 := by simp
      have hk2 : ((k : ℤ), n) ≠ 0 := by simp
      have hns : Complex.normSq (((-(k : ℤ) : ℤ) : ℂ) * z + ((-n : ℤ) : ℂ)) =
          Complex.normSq (((k : ℤ) : ℂ) * z + n) := by
        rw [Complex.normSq_apply, Complex.normSq_apply]
        simp; ring
      dsimp only [Fprod]
      rw [Equiv.neg_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hk1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk2), hns]
    have hpos_eq : ∑' n : ℤ, Fprod (k, n) =
        z.im ^ s * ∑' n : ℤ, (((k : ℝ) * z.re + n) ^ 2 + ((k : ℝ) * z.im) ^ 2) ^ (-s) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hk1 : ((k : ℤ), n) ≠ 0 := by simp
      have hns : Complex.normSq (((k : ℤ) : ℂ) * z + n) =
          ((k : ℝ) * z.re + n) ^ 2 + ((k : ℝ) * z.im) ^ 2 := by
        rw [Complex.normSq_apply]
        simp; ring
      dsimp only [Fprod]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1), hns]
    rw [hneg_eq, hpos_eq,
      tsum_add_sq_add_sq_rpow hs (by positivity : 0 < (k : ℝ) * z.im) ((k : ℝ) * z.re)]
    have hpi_s : Real.pi ^ s * Real.pi ^ (1 / 2 - s) = Real.sqrt Real.pi := by
      rw [← Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow]
      congr 1; ring
    have him_1 : z.im ^ s * z.im ^ (1 - 2 * s) = z.im ^ (1 - s) := by
      rw [← Real.rpow_add z.im_pos]; congr 1; ring
    have him_2 : z.im ^ s * z.im ^ (1 / 2 - s) = Real.sqrt z.im := by
      rw [← Real.rpow_add z.im_pos, Real.sqrt_eq_rpow]
      congr 1; ring
    have hkim_1 : ((k : ℝ) * z.im) ^ (1 - 2 * s) =
        (k : ℝ) ^ (-(2 * s - 1)) * z.im ^ (1 - 2 * s) := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) z.im_pos.le]
      congr 1; congr 1; ring
    have hkim_2 : ((k : ℝ) * z.im) ^ (1 / 2 - s) =
        (k : ℝ) ^ (1 / 2 - s) * z.im ^ (1 / 2 - s) :=
      Real.mul_rpow (Nat.cast_nonneg _) z.im_pos.le
    have hterm_congr :
        (k : ℝ) ^ (1 / 2 - s) * ∑' m : ℕ+,
            (m : ℝ) ^ (s - 1 / 2) * Real.besselK (s - 1 / 2) (2 * Real.pi * m * (k * z.im)) *
              Real.cos (2 * Real.pi * m * (k * z.re)) =
          ∑' m : ℕ+, term k m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      dsimp [term]
      have hk_pow : ((k * m : ℕ) : ℝ) ^ (s - 1 / 2) * (k : ℝ) ^ (1 - 2 * s) =
          (k : ℝ) ^ (1 / 2 - s) * (m : ℝ) ^ (s - 1 / 2) := by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          mul_assoc, mul_comm ((m : ℝ) ^ (s - 1 / 2)), ← mul_assoc,
          ← Real.rpow_add (by positivity : (0 : ℝ) < k)]
        congr 2; ring
      have harg_im : 2 * Real.pi * m * (k * z.im) = 2 * Real.pi * ((k * m : ℕ) : ℝ) * z.im := by
        push_cast; ring
      have harg_re : 2 * Real.pi * m * (k * z.re) = 2 * Real.pi * ((k * m : ℕ) : ℝ) * z.re := by
        push_cast; ring
      rw [harg_im, harg_re]
      calc (k : ℝ) ^ (1 / 2 - s) *
            ((m : ℝ) ^ (s - 1 / 2) *
              Real.besselK (s - 1 / 2) (2 * Real.pi * ((k * m : ℕ) : ℝ) * z.im) *
              Real.cos (2 * Real.pi * ((k * m : ℕ) : ℝ) * z.re))
          = ((k : ℝ) ^ (1 / 2 - s) * (m : ℝ) ^ (s - 1 / 2)) *
              Real.besselK (s - 1 / 2) (2 * Real.pi * ((k * m : ℕ) : ℝ) * z.im) *
              Real.cos (2 * Real.pi * ((k * m : ℕ) : ℝ) * z.re) := by ring
        _ = ((k * m : ℕ) : ℝ) ^ (s - 1 / 2) * (k : ℝ) ^ (1 - 2 * s) *
              Real.besselK (s - 1 / 2) (2 * Real.pi * ((k * m : ℕ) : ℝ) * z.im) *
              Real.cos (2 * Real.pi * ((k * m : ℕ) : ℝ) * z.re) := by rw [← hk_pow]
    calc z.im ^ s * ((Real.pi ^ s / Real.Gamma s) *
            (Real.pi ^ (1 / 2 - s) * Real.Gamma (s - 1 / 2) * ((k : ℝ) * z.im) ^ (1 - 2 * s) +
              4 * ((k : ℝ) * z.im) ^ (1 / 2 - s) * ∑' m : ℕ+,
                (m : ℝ) ^ (s - 1 / 2) * Real.besselK (s - 1 / 2) (2 * Real.pi * m * (k * z.im)) *
                  Real.cos (2 * Real.pi * m * (k * z.re)))) +
          z.im ^ s * ((Real.pi ^ s / Real.Gamma s) *
            (Real.pi ^ (1 / 2 - s) * Real.Gamma (s - 1 / 2) * ((k : ℝ) * z.im) ^ (1 - 2 * s) +
              4 * ((k : ℝ) * z.im) ^ (1 / 2 - s) * ∑' m : ℕ+,
                (m : ℝ) ^ (s - 1 / 2) * Real.besselK (s - 1 / 2) (2 * Real.pi * m * (k * z.im)) *
                  Real.cos (2 * Real.pi * m * (k * z.re))))
        = 2 * (Real.pi ^ s * Real.pi ^ (1 / 2 - s)) * (Real.Gamma (s - 1 / 2) / Real.Gamma s) *
            (z.im ^ s * ((k : ℝ) * z.im) ^ (1 - 2 * s)) +
          (8 * Real.pi ^ s / Real.Gamma s) * (z.im ^ s * ((k : ℝ) * z.im) ^ (1 / 2 - s)) *
            ∑' m : ℕ+,
              (m : ℝ) ^ (s - 1 / 2) * Real.besselK (s - 1 / 2) (2 * Real.pi * m * (k * z.im)) *
                Real.cos (2 * Real.pi * m * (k * z.re)) := by ring
      _ = (2 * Real.sqrt Real.pi * (Real.Gamma (s - 1 / 2) / Real.Gamma s) * z.im ^ (1 - s)) *
            (k : ℝ) ^ (-(2 * s - 1)) +
          (8 * Real.pi ^ s / Real.Gamma s) * Real.sqrt z.im *
            ((k : ℝ) ^ (1 / 2 - s) * ∑' m : ℕ+,
              (m : ℝ) ^ (s - 1 / 2) * Real.besselK (s - 1 / 2) (2 * Real.pi * m * (k * z.im)) *
                Real.cos (2 * Real.pi * m * (k * z.re))) := by
            rw [hpi_s, hkim_1, hkim_2]
            have h1 : z.im ^ s * ((k : ℝ) ^ (-(2 * s - 1)) * z.im ^ (1 - 2 * s)) =
                z.im ^ (1 - s) * (k : ℝ) ^ (-(2 * s - 1)) := by
              rw [← him_1]; ring
            have h2 : z.im ^ s * ((k : ℝ) ^ (1 / 2 - s) * z.im ^ (1 / 2 - s)) =
                Real.sqrt z.im * (k : ℝ) ^ (1 / 2 - s) := by
              rw [← him_2]; ring
            rw [h1, h2]
            ring
      _ = _ := by rw [hterm_congr]
  have h_sigma_norm : Summable fun x : (Σ n : ℕ+, Nat.divisorsAntidiagonal n) ↦
      ‖term (sigmaAntidiagonalEquivProd x).1 (sigmaAntidiagonalEquivProd x).2‖ := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have hbound : Summable fun n : ℕ+ ↦
        (n : ℝ) ^ (s - 1 / 2) * (∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s)) *
          Real.besselK (s - 1 / 2) (2 * Real.pi * n * z.im) := by
      refine (summable_pnat_rpow_mul_besselK (s + 1 / 2) (s - 1 / 2)
        (by positivity : 0 < 2 * Real.pi * z.im)).of_nonneg_of_le (fun n ↦ ?_) fun n ↦ ?_
      · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.besselK_pos _ (by positivity)).le
      · have hdiv := divisors_rpow_le_self hs n
        have hpow : (n : ℝ) ^ (s - 1 / 2) * (n : ℝ) = (n : ℝ) ^ (s + 1 / 2) := by
          nth_rw 2 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add (by positivity)]
          congr 1; ring
        have hb := (Real.besselK_pos (s - 1 / 2) (by positivity : 0 < 2 * Real.pi * n * z.im)).le
        calc (n : ℝ) ^ (s - 1 / 2) * (∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s)) *
              Real.besselK (s - 1 / 2) (2 * Real.pi * n * z.im)
            ≤ (n : ℝ) ^ (s - 1 / 2) * (n : ℝ) *
                Real.besselK (s - 1 / 2) (2 * Real.pi * n * z.im) := by gcongr
          _ = (n : ℝ) ^ (s + 1 / 2) * Real.besselK (s - 1 / 2) (2 * Real.pi * z.im * n) := by
              rw [hpow]; ring_nf
    refine hbound.of_nonneg_of_le
      (fun n ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hsum_le : ∑' y : Nat.divisorsAntidiagonal n,
        ‖term (sigmaAntidiagonalEquivProd ⟨n, y⟩).1 (sigmaAntidiagonalEquivProd ⟨n, y⟩).2‖ ≤
        ∑ y : Nat.divisorsAntidiagonal n,
          (n : ℝ) ^ (s - 1 / 2) * ((y.1.1 : ℝ) ^ (1 - 2 * s)) *
            Real.besselK (s - 1 / 2) (2 * Real.pi * n * z.im) := by
      rw [tsum_fintype]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hmul_eq : ((sigmaAntidiagonalEquivProd ⟨n, y⟩).1 : ℕ) *
          ((sigmaAntidiagonalEquivProd ⟨n, y⟩).2 : ℕ) = (n : ℕ) :=
        (Nat.mem_divisorsAntidiagonal.mp y.2).1
      have hfst_eq : ((sigmaAntidiagonalEquivProd ⟨n, y⟩).1 : ℝ) = (y.1.1 : ℝ) := rfl
      dsimp [term]
      have hb_pos : 0 < Real.besselK (s - 1 / 2) (2 * Real.pi * n * z.im) :=
        Real.besselK_pos _ (by positivity)
      rw [hmul_eq, hfst_eq, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        abs_of_pos hb_pos]
      exact mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hb_pos.le)
        (Real.abs_cos_le_one _)
    refine hsum_le.trans_eq ?_
    rw [Finset.univ_eq_attach,
      (n : ℕ).divisorsAntidiagonal.sum_attach fun x ↦
        (n : ℝ) ^ (s - 1 / 2) * (x.1 : ℝ) ^ (1 - 2 * s) *
          Real.besselK (s - 1 / 2) (2 * Real.pi * n * z.im),
      Nat.sum_divisorsAntidiagonal fun x _ ↦
        (n : ℝ) ^ (s - 1 / 2) * (x : ℝ) ^ (1 - 2 * s) *
          Real.besselK (s - 1 / 2) (2 * Real.pi * n * z.im),
      ← Finset.sum_mul, ← Finset.mul_sum]
  have h_prod_norm : Summable fun p : ℕ+ × ℕ+ ↦ ‖term p.1 p.2‖ :=
    sigmaAntidiagonalEquivProd.summable_iff.mp h_sigma_norm
  have h_prod_sum : Summable fun p : ℕ+ × ℕ+ ↦ term p.1 p.2 := h_prod_norm.of_norm
  have h_outer_term : Summable fun k : ℕ+ ↦ ∑' m : ℕ+, term k m := by
    have hnorm := ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp h_prod_norm).2
    refine hnorm.of_norm_bounded fun k ↦ ?_
    exact norm_tsum_le_tsum_norm
      (((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp h_prod_norm).1 k)
  have hA_sum : Summable fun k : ℕ+ ↦
      (2 * Real.sqrt Real.pi * (Real.Gamma (s - 1 / 2) / Real.Gamma s) * z.im ^ (1 - s)) *
        (k : ℝ) ^ (-(2 * s - 1)) := by
    have hnat : Summable fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ (2 * s - 1) :=
      Real.summable_one_div_nat_rpow.mpr (by linarith)
    have hpnat : Summable fun k : ℕ+ ↦ (k : ℝ) ^ (-(2 * s - 1)) :=
      (hnat.comp_injective (i := fun k : ℕ+ ↦ (k : ℕ)) fun _ _ h ↦ PNat.eq h).congr
        fun k ↦ by rw [Function.comp_apply, one_div, ← Real.rpow_neg (Nat.cast_nonneg _)]
    exact hpnat.mul_left _
  have hB_sum : Summable fun k : ℕ+ ↦
      (8 * Real.pi ^ s / Real.Gamma s) * Real.sqrt z.im * ∑' m : ℕ+, term k m :=
    h_outer_term.mul_left _
  have h_reidx :
      (∑' k : ℕ+, ∑' m : ℕ+, term k m) =
        ∑' n : ℕ+,
          (n : ℝ) ^ (s - 1 / 2) * (∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s)) *
            Real.besselK (s - 1 / 2) (2 * Real.pi * n * z.im) *
            Real.cos (2 * Real.pi * n * z.re) := by
    have h_sigma_sum : Summable fun x : (Σ n : ℕ+, Nat.divisorsAntidiagonal n) ↦
        term (sigmaAntidiagonalEquivProd x).1 (sigmaAntidiagonalEquivProd x).2 :=
      h_sigma_norm.of_norm
    rw [← h_prod_sum.tsum_prod,
      ← sigmaAntidiagonalEquivProd.tsum_eq (fun p : ℕ+ × ℕ+ ↦ term p.1 p.2),
      h_sigma_sum.tsum_sigma]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype, Finset.univ_eq_attach]
    have hcon :
        (∑ y ∈ (n : ℕ).divisorsAntidiagonal.attach,
          term (sigmaAntidiagonalEquivProd ⟨n, y⟩).1 (sigmaAntidiagonalEquivProd ⟨n, y⟩).2) =
        ∑ y ∈ (n : ℕ).divisorsAntidiagonal.attach,
          (n : ℝ) ^ (s - 1 / 2) * (y.1.1 : ℝ) ^ (1 - 2 * s) *
            Real.besselK (s - 1 / 2) (2 * Real.pi * n * z.im) *
            Real.cos (2 * Real.pi * n * z.re) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hmul_eq : ((sigmaAntidiagonalEquivProd ⟨n, y⟩).1 : ℕ) *
          ((sigmaAntidiagonalEquivProd ⟨n, y⟩).2 : ℕ) = (n : ℕ) :=
        (Nat.mem_divisorsAntidiagonal.mp y.2).1
      dsimp [term]
      rw [hmul_eq]
      rfl
    rw [hcon,
      (n : ℕ).divisorsAntidiagonal.sum_attach fun x ↦
        (n : ℝ) ^ (s - 1 / 2) * (x.1 : ℝ) ^ (1 - 2 * s) *
          Real.besselK (s - 1 / 2) (2 * Real.pi * n * z.im) *
          Real.cos (2 * Real.pi * n * z.re),
      Nat.sum_divisorsAntidiagonal fun x _ ↦
        (n : ℝ) ^ (s - 1 / 2) * (x : ℝ) ^ (1 - 2 * s) *
          Real.besselK (s - 1 / 2) (2 * Real.pi * n * z.im) *
          Real.cos (2 * Real.pi * n * z.re),
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [epsteinZeta_eq_tsum_prod, hF_sum.tsum_prod, tsum_int_split hF_outer, hm0]
  simp_rw [hmk]
  rw [hA_sum.tsum_add hB_sum, tsum_mul_left,
    ← riemannZeta_ofReal_re_eq_tsum_pnat (by linarith : 1 < 2 * s - 1),
    tsum_mul_left, h_reidx]
  ring

/-- Absolute summability of the horizontal derivative Chowla–Selberg Fourier–Bessel series for
`1 < s`, `0 < y`, and `x : ℝ`. -/
theorem summable_deriv_re_epsteinZeta_chowlaSelberg {s : ℝ} (hs : 1 < s) {y : ℝ} (hy : 0 < y)
    (x : ℝ) :
    Summable fun n : ℕ+ ↦
      (n : ℝ) ^ (s + 1 / 2) * (∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s)) *
        Real.besselK (s - 1 / 2) (2 * Real.pi * n * y) *
        Real.sin (2 * Real.pi * n * x) := by
  have hdom : Summable fun n : ℕ+ ↦
      (n : ℝ) ^ (s + 3 / 2) * Real.besselK (s - 1 / 2) (2 * Real.pi * y * n) :=
    summable_pnat_rpow_mul_besselK (s + 3 / 2) (s - 1 / 2) (by positivity)
  refine hdom.of_norm_bounded fun n ↦ ?_
  exact (norm_pnat_rpow_divisors_besselK_mul_le hs (s + 1 / 2) hy n
    (Real.abs_sin_le_one (2 * Real.pi * n * x))).trans_eq (by congr 2; ring)

/-- Termwise horizontal derivative `HasDerivAt` for `x ↦ epsteinZeta s ⟨x + I * y, ...⟩` via the
Chowla–Selberg Fourier–Bessel expansion. -/
theorem hasDerivAt_epsteinZeta_re_chowlaSelberg {s : ℝ} (hs : 1 < s) {y : ℝ} (hy : 0 < y)
    (x₀ : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ epsteinZeta s (UpperHalfPlane.mk (x + Complex.I * y) (by simp [hy])))
      (-(16 * Real.pi ^ (s + 1) / Real.Gamma s) * Real.sqrt y *
        ∑' n : ℕ+,
          (n : ℝ) ^ (s + 1 / 2) * (∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s)) *
            Real.besselK (s - 1 / 2) (2 * Real.pi * n * y) *
            Real.sin (2 * Real.pi * n * x₀))
      x₀ := by
  let c : ℕ+ → ℝ := fun n ↦
    (n : ℝ) ^ (s - 1 / 2) * (∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s)) *
      Real.besselK (s - 1 / 2) (2 * Real.pi * n * y)
  let g : ℕ+ → ℝ → ℝ := fun n x ↦ c n * Real.cos (2 * Real.pi * n * x)
  let g' : ℕ+ → ℝ → ℝ := fun n x ↦
    -(2 * Real.pi) * ((n : ℝ) ^ (s + 1 / 2) *
      (∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s)) *
      Real.besselK (s - 1 / 2) (2 * Real.pi * n * y) *
      Real.sin (2 * Real.pi * n * x))
  let u : ℕ+ → ℝ := fun n ↦
    2 * Real.pi * (n : ℝ) ^ (s + 3 / 2) * Real.besselK (s - 1 / 2) (2 * Real.pi * y * n)
  have hu : Summable u := by
    have h := (summable_pnat_rpow_mul_besselK (s + 3 / 2) (s - 1 / 2)
      (by positivity : 0 < 2 * Real.pi * y)).mul_left (2 * Real.pi)
    refine h.congr fun n ↦ ?_
    dsimp [u]; ring
  have hg : ∀ n : ℕ+, ∀ x : ℝ, HasDerivAt (g n) (g' n x) x := by
    intro n x
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * n * x) (2 * Real.pi * n) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (n : ℝ))
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * Real.pi * n * x))
        (-Real.sin (2 * Real.pi * n * x) * (2 * Real.pi * n)) x :=
      (Real.hasDerivAt_cos _).comp x hlin
    have hpow : (n : ℝ) ^ (s - 1 / 2) * (n : ℝ) = (n : ℝ) ^ (s + 1 / 2) := by
      nth_rw 2 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add (by positivity)]
      congr 1; ring
    refine (hcos.const_mul (c n)).congr_deriv ?_
    dsimp [c, g']
    calc c n * (-Real.sin (2 * Real.pi * n * x) * (2 * Real.pi * n))
        = -(2 * Real.pi) * (((n : ℝ) ^ (s - 1 / 2) * (n : ℝ)) *
            (∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s)) *
            Real.besselK (s - 1 / 2) (2 * Real.pi * n * y) *
            Real.sin (2 * Real.pi * n * x)) := by dsimp [c]; ring
      _ = _ := by rw [hpow]
  have hg' : ∀ n : ℕ+, ∀ x : ℝ, ‖g' n x‖ ≤ u n := by
    intro n x
    have hbd := norm_pnat_rpow_divisors_besselK_mul_le hs (s + 1 / 2) hy n
      (Real.abs_sin_le_one (2 * Real.pi * n * x))
    have hmul : ‖g' n x‖ ≤
        2 * Real.pi * ((n : ℝ) ^ (s + 1 / 2 + 1) *
          Real.besselK (s - 1 / 2) (2 * Real.pi * y * n)) := by
      dsimp only [g']
      rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact mul_le_mul_of_nonneg_left hbd (by positivity)
    refine hmul.trans_eq ?_
    dsimp [u]
    rw [show s + 1 / 2 + 1 = s + 3 / 2 by ring]
    ring
  have hg0 : Summable fun n : ℕ+ ↦ g n x₀ := by
    have hcs := summable_epsteinZeta_chowlaSelberg hs
      (UpperHalfPlane.mk (x₀ + Complex.I * y) (by simp [hy]))
    have hre : (UpperHalfPlane.mk (x₀ + Complex.I * y) (by simp [hy])).re = x₀ := by simp
    have him : (UpperHalfPlane.mk (x₀ + Complex.I * y) (by simp [hy])).im = y := by simp
    simpa [g, c, hre, him] using hcs
  have hsum_deriv : HasDerivAt (fun x : ℝ ↦ ∑' n : ℕ+, g n x) (∑' n : ℕ+, g' n x₀) x₀ :=
    hasDerivAt_tsum hu hg hg' hg0 x₀
  let A₀ : ℝ :=
    2 * (riemannZeta ((2 * s : ℝ) : ℂ)).re * y ^ s +
      2 * Real.sqrt Real.pi * (Real.Gamma (s - 1 / 2) / Real.Gamma s) *
        (riemannZeta ((2 * s - 1 : ℝ) : ℂ)).re * y ^ (1 - s)
  let B₀ : ℝ := (8 * Real.pi ^ s / Real.Gamma s) * Real.sqrt y
  have hfull := (hsum_deriv.const_mul B₀).const_add A₀
  have hfun_eq : (fun x : ℝ ↦ A₀ + B₀ * ∑' n : ℕ+, g n x) =
      fun x : ℝ ↦ epsteinZeta s (UpperHalfPlane.mk (x + Complex.I * y) (by simp [hy])) := by
    ext x
    have hcs := epsteinZeta_chowlaSelberg hs
      (UpperHalfPlane.mk (x + Complex.I * y) (by simp [hy]))
    have hre : (UpperHalfPlane.mk (x + Complex.I * y) (by simp [hy])).re = x := by simp
    have him : (UpperHalfPlane.mk (x + Complex.I * y) (by simp [hy])).im = y := by simp
    simpa [A₀, B₀, g, c, hre, him] using hcs.symm
  have hderiv_eq : B₀ * ∑' n : ℕ+, g' n x₀ =
      -(16 * Real.pi ^ (s + 1) / Real.Gamma s) * Real.sqrt y *
        ∑' n : ℕ+,
          (n : ℝ) ^ (s + 1 / 2) * (∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s)) *
            Real.besselK (s - 1 / 2) (2 * Real.pi * n * y) *
            Real.sin (2 * Real.pi * n * x₀) := by
    have hpi1 : Real.pi ^ (s + 1) = Real.pi ^ s * Real.pi :=
      Real.rpow_add_one Real.pi_pos.ne' s
    dsimp [B₀, g']
    rw [tsum_mul_left, hpi1]
    ring
  rw [hfun_eq, hderiv_eq] at hfull
  exact hfull

/-- Horizontal derivative formula for `x ↦ epsteinZeta s ⟨x + I * y, ...⟩` via the
Chowla–Selberg Fourier–Bessel expansion. -/
theorem deriv_re_epsteinZeta_chowlaSelberg {s : ℝ} (hs : 1 < s) {y : ℝ} (hy : 0 < y)
    (x₀ : ℝ) :
    deriv (fun x : ℝ ↦ epsteinZeta s (UpperHalfPlane.mk (x + Complex.I * y) (by simp [hy]))) x₀ =
      -(16 * Real.pi ^ (s + 1) / Real.Gamma s) * Real.sqrt y *
        ∑' n : ℕ+,
          (n : ℝ) ^ (s + 1 / 2) * (∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (1 - 2 * s)) *
            Real.besselK (s - 1 / 2) (2 * Real.pi * n * y) *
            Real.sin (2 * Real.pi * n * x₀) :=
  (hasDerivAt_epsteinZeta_re_chowlaSelberg hs hy x₀).deriv

end UpperHalfPlane

end
