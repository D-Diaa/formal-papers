module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GaussContFract
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GaussFractionConvergence

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Gauss's Continued Fraction for `arctan x / x` on `[-1, 1)` and Leibniz's Expansion for `π / 4`

This module specializes Gauss's continued fraction for `₂F₁(a, b + 1; c + 1; z) / ₂F₁(a, b; c; z)`
to `(a, b, c) = (1 / 2, 0, 1 / 2)`, connecting `Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2)` to
`arctan` and proving full convergence across the entire half-open interval `[-1, 1)`:

1. **Hypergeometric `arctan` identities**:
   `Real.hypergeometricAnalytic_half_one_three_halves_neg_one` evaluating
   `Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2) (-1) = Real.pi / 4` via Euler's integral, and
   `Real.hypergeometricAnalytic_half_one_three_halves_neg_sq` proving
   `Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2) (-x ^ 2) = Real.arctan x / x` on `(-1, 1) \ {0}`.
2. **Closed-form coefficients**: `Hypergeometric.gaussContFractCoeff_half_zero_half`,
   showing `gaussContFractCoeff (1 / 2) 0 (1 / 2) j = j ^ 2 / ((2 * j - 1) * (2 * j + 1))`.
3. **Full convergence on `[-1, 1)`**: `Hypergeometric.tendsto_gaussRatioGCF_half_zero_half_convs`,
   proving convergence of `(gaussRatioGCF (1 / 2) 0 (1 / 2) z).convs` to
   `Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2) z` for all `z ∈ [-1, 1)`, including the
   boundary point `z = -1` outside the Worpitzky disk (`d_j → 1 / 4`, `|z| = 1`).
4. **Boundary witness at `z = -1`**: `Hypergeometric.gaussRatioGCF_half_zero_half_witness`,
   verifying the first two convergents `1` and `3 / 4` and convergence to `Real.pi / 4`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped Nat

/-! ### 1. Evaluation of `Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2)` via `arctan` -/

/-- Boundary value of `Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2)` at `z = -1`:
`Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2) (-1) = Real.pi / 4`. -/
theorem Real.hypergeometricAnalytic_half_one_three_halves_neg_one :
    Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2) (-1) = Real.pi / 4 := by
  have hgam : Real.Gamma (3 / 2 : ℝ) / (Real.Gamma 1 * Real.Gamma (3 / 2 - 1)) = 1 / 2 := by
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one, one_mul]
    have hg12 : Real.Gamma (1 / 2 : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
    field_simp [hg12]
  have hint_eq : ∫ t in (0 : ℝ)..1,
        t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((3 / 2 : ℝ) - 1 - 1) *
          (1 - (-1 : ℝ) * t) ^ (-(1 / 2 : ℝ)) =
      ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have ht1' : 0 < 1 + t := by linarith [ht.1]
    have hsq : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [sub_self, Real.rpow_zero, one_mul, show (3 / 2 : ℝ) - 1 - 1 = -(1 / 2 : ℝ) by norm_num,
      show (1 - (-1 : ℝ) * t) = 1 + t by ring,
      ← Real.mul_rpow ht1.le ht1'.le, show (1 - t) * (1 + t) = 1 - t ^ 2 by ring,
      Real.rpow_neg hsq.le, ← Real.sqrt_eq_rpow, one_div]
  have hint := Real.hypergeometricAnalytic_eq_euler_integral (a := (1 : ℝ)) (1 / 2 : ℝ)
    (c := (3 / 2 : ℝ)) (x := (-1 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.hypergeometricAnalytic_symm (1 / 2) 1 (fun n ↦ by positivity) (by norm_num),
    hint, hgam, hint_eq, TauCeti.integral_one_div_sqrt_one_sub_sq, Real.arcsin_one,
    Real.arcsin_zero, sub_zero]
  ring

/-- Representation of `Real.arctan x / x` via `Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2)` on
`(-1, 1) \ {0}`: `Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2) (-x ^ 2) = Real.arctan x / x`. -/
theorem Real.hypergeometricAnalytic_half_one_three_halves_neg_sq {x : ℝ}
    (hx : |x| < 1) (hx0 : x ≠ 0) :
    Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2) (-x ^ 2) = Real.arctan x / x := by
  let f : ℝ → ℝ := fun s ↦ s * Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2) (-s ^ 2) -
    Real.arctan s
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f 0 t := by
    intro t ht
    have ht_sq : 0 < t ^ 2 := sq_pos_of_pos ht.1
    have hg_outer : HasDerivAt
        (fun y : ℝ ↦ y ^ (1 / 2 : ℝ) *
          Real.hypergeometricAnalytic (1 / 2) 1 (1 / 2 + 1) (-y))
        ((1 / 2 : ℝ) * (t ^ 2) ^ ((1 / 2 : ℝ) - 1) *
          Real.hypergeometricAnalytic (1 / 2) 1 (1 / 2) (-t ^ 2))
        (t ^ 2) :=
      Real.hasDerivAt_rpow_mul_hypergeometricAnalytic_neg (1 / 2 : ℝ) 1
        (by norm_num : (0 : ℝ) < 1 / 2) ht_sq
    have hg_inner : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hg := HasDerivAt.comp (h := fun s : ℝ ↦ s ^ 2) t hg_outer hg_inner
    have hev : (fun s : ℝ ↦ (s ^ 2) ^ (1 / 2 : ℝ) *
          Real.hypergeometricAnalytic (1 / 2) 1 (1 / 2 + 1) (-s ^ 2)) =ᶠ[𝓝 t]
        (fun s : ℝ ↦ s * Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2) (-s ^ 2)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht.1] with s hs
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
    have hg' := hg.congr_of_eventuallyEq hev.symm
    have hval : (1 / 2 : ℝ) * (t ^ 2) ^ ((1 / 2 : ℝ) - 1) *
          Real.hypergeometricAnalytic (1 / 2) 1 (1 / 2) (-t ^ 2) * (2 * t) =
        (1 + t ^ 2)⁻¹ := by
      have hc12 : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
      have hself : Real.hypergeometricAnalytic (1 / 2) 1 (1 / 2) (-t ^ 2) = (1 + t ^ 2)⁻¹ := by
        rw [Real.hypergeometricAnalytic_symm (1 / 2) 1 hc12 (by nlinarith : -t ^ 2 < 1),
          Real.hypergeometricAnalytic_self_right 1 hc12 (by nlinarith : -t ^ 2 < 1),
          show 1 - (-t ^ 2) = 1 + t ^ 2 by ring, Real.rpow_neg_one]
      have hpow : (t ^ 2) ^ ((1 / 2 : ℝ) - 1) = t⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht_sq.le,
          ← Real.sqrt_eq_rpow, Real.sqrt_sq ht.1.le]
      rw [hself, hpow]
      field_simp [ht.1.ne']
    exact ((hg'.congr_deriv hval).sub (Real.hasDerivAt_arctan t)).congr_deriv
      (by rw [one_div, sub_self])
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (isPreconnected_Ioo : IsPreconnected (Set.Ioo (0 : ℝ) 1))
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv)
  have hcont : ContinuousAt f 0 := by
    have hg0 : ContinuousAt (Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2)) 0 :=
      (Real.continuousOn_hypergeometricAnalytic (1 / 2) 1
        (fun n : ℕ ↦ by positivity)).continuousAt
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hf0 : ContinuousAt (fun s : ℝ ↦ -s ^ 2) 0 :=
      (continuous_id.pow 2).neg.continuousAt
    have hF : ContinuousAt
        (fun s : ℝ ↦ Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2) (-s ^ 2)) 0 :=
      hg0.comp_of_eq hf0 (by norm_num)
    exact (continuousAt_id.mul hF).sub Real.continuous_arctan.continuousAt
  have hC0 : C = 0 := by
    have : NeBot (𝓝[Set.Ioo (0 : ℝ) 1] 0) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; norm_num)
    have ht1 : Tendsto f (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (f 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds hcont
    have ht2 : Tendsto f (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 C) :=
      tendsto_const_nhds.congr' (eventuallyEq_of_mem eventually_mem_nhdsWithin
        fun t ht ↦ (hC t ht).symm)
    simpa [f] using tendsto_nhds_unique ht2 ht1
  have hpos_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      t * Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2) (-t ^ 2) = Real.arctan t := fun t ht ↦
    sub_eq_zero.mp ((hC t ht).trans hC0)
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · have hmem : -x ∈ Set.Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr hx_neg, neg_lt.mpr (abs_lt.mp hx).1⟩
    have hneg := hpos_eq (-x) hmem
    rw [neg_sq, Real.arctan_neg] at hneg
    exact (eq_div_iff hx0).mpr (by linarith)
  · have hmem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_pos, (abs_lt.mp hx).2⟩
    exact (eq_div_iff hx0).mpr (by rw [mul_comm]; exact hpos_eq x hmem)

/-! ### 2. Continued Fraction Expansion on `[-1, 1)` and Boundary Witness -/

namespace Hypergeometric

/-- Specialization of `Hypergeometric.gaussContFractCoeff` at `(a, b, c) = (1 / 2, 0, 1 / 2)`:
`gaussContFractCoeff (1 / 2) 0 (1 / 2) j = j ^ 2 / ((2 * j - 1) * (2 * j + 1))`. -/
theorem gaussContFractCoeff_half_zero_half (j : ℕ) :
    gaussContFractCoeff (1 / 2) 0 (1 / 2) j =
      (j : ℝ) ^ 2 / ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1)) := by
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rw [gaussContFractCoeff_two_mul]
    push_cast
    have h1 : 2 * (k : ℝ) - 1 ≠ 0 := by
      intro h
      have : 2 * k = 1 := by exact_mod_cast sub_eq_zero.mp h
      omega
    field_simp [h1]
    ring
  · rw [gaussContFractCoeff_two_mul_add_one]
    push_cast
    rw [show 2 * (2 * (k : ℝ) + 1) - 1 = 4 * k + 1 by ring,
      show 2 * (2 * (k : ℝ) + 1) + 1 = 4 * k + 3 by ring]
    have h41 : 4 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h43 : 4 * (k : ℝ) + 3 ≠ 0 := by positivity
    field_simp [h41, h43]
    ring

private lemma gaussContFractCoeff_half_zero_half_succ_nonneg (j : ℕ) :
    0 ≤ gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1) := by
  rw [gaussContFractCoeff_half_zero_half]
  push_cast
  have h1 : (0 : ℝ) ≤ 2 * ((j : ℝ) + 1) - 1 := by linarith
  positivity

private lemma prod_gaussContFractCoeff_half_zero_half_le (n : ℕ) :
    ∏ j ∈ Finset.range n, gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1) ≤
      (2 * (n : ℝ) + 1) / 4 ^ n := by
  have hprod_4 : 4 ^ n * ∏ j ∈ Finset.range n, gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1) ≤
      2 * (n : ℝ) + 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Finset.prod_range_succ]
      have hterm : 4 * gaussContFractCoeff (1 / 2) 0 (1 / 2) (n + 1) ≤
          (2 * ((n + 1 : ℕ) : ℝ) + 1) / (2 * (n : ℝ) + 1) := by
        rw [gaussContFractCoeff_half_zero_half]
        have hn1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
        have hn3_pos : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
        push_cast
        rw [show 2 * ((n : ℝ) + 1) - 1 = 2 * n + 1 by ring,
          show 2 * ((n : ℝ) + 1) + 1 = 2 * n + 3 by ring]
        rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hn1_pos hn3_pos) hn1_pos]
        nlinarith [sq_nonneg (2 * (n : ℝ) + 2)]
      have hnn : 0 ≤ ∏ j ∈ Finset.range n, gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1) :=
        Finset.prod_nonneg fun j _ ↦ gaussContFractCoeff_half_zero_half_succ_nonneg j
      calc 4 ^ n * 4 * ((∏ j ∈ Finset.range n, gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1)) *
              gaussContFractCoeff (1 / 2) 0 (1 / 2) (n + 1))
          = (4 ^ n * ∏ j ∈ Finset.range n, gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1)) *
              (4 * gaussContFractCoeff (1 / 2) 0 (1 / 2) (n + 1)) := by ring
        _ ≤ (2 * (n : ℝ) + 1) * ((2 * ((n + 1 : ℕ) : ℝ) + 1) / (2 * (n : ℝ) + 1)) :=
            mul_le_mul ih hterm
              (mul_nonneg (by norm_num) (gaussContFractCoeff_half_zero_half_succ_nonneg n))
              (by positivity)
        _ = 2 * ((n + 1 : ℕ) : ℝ) + 1 := by
            have hn1_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hn1_ne]
  exact (le_div_iff₀' (by positivity : (0 : ℝ) < 4 ^ n)).mpr hprod_4

private lemma dens_half_zero_half_ge_one_of_nonpos {z : ℝ} (hz : z ≤ 0) (n : ℕ) :
    1 ≤ (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n ∧
      (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n ≤
        (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens (n + 1) := by
  set g := gaussRatioGCF (1 / 2) 0 (1 / 2) z
  induction n with
  | zero =>
    have hs0 : g.s.get? 0 = some ⟨1, 1⟩ := by simp [g]
    have h0 : g.dens 0 = 1 := GenContFract.zeroth_den_eq_one
    have h1 : g.dens 1 = 1 := GenContFract.first_den_eq hs0
    exact ⟨le_of_eq h0.symm, by rw [h0, h1]⟩
  | succ n ih =>
    have hs1 : g.s.get? (n + 1) =
        some ⟨-gaussContFractCoeff (1 / 2) 0 (1 / 2) (n + 1) * z, 1⟩ := by
      simp [g]
    have hrec := GenContFract.dens_recurrence hs1 rfl rfl
    dsimp only at hrec
    have hd_nonneg := gaussContFractCoeff_half_zero_half_succ_nonneg n
    have hterm_nonneg : 0 ≤ (-gaussContFractCoeff (1 / 2) 0 (1 / 2) (n + 1) * z) * g.dens n :=
      mul_nonneg (by nlinarith) (by linarith [ih.1])
    refine ⟨le_trans ih.1 ih.2, ?_⟩
    rw [hrec, one_mul]
    linarith

private lemma dens_half_zero_half_pos_bound {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (n : ℕ) :
    0 < (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n ∧
      (((n + 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1)) * (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n ≤
        (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens (n + 1) := by
  set g := gaussRatioGCF (1 / 2) 0 (1 / 2) z
  induction n with
  | zero =>
    have hs0 : g.s.get? 0 = some ⟨1, 1⟩ := by simp [g]
    have h0 : g.dens 0 = 1 := GenContFract.zeroth_den_eq_one
    have h1 : g.dens 1 = 1 := GenContFract.first_den_eq hs0
    refine ⟨by rw [h0]; norm_num, ?_⟩
    rw [h0, h1]
    norm_num
  | succ n ih =>
    have hs1 : g.s.get? (n + 1) =
        some ⟨-gaussContFractCoeff (1 / 2) 0 (1 / 2) (n + 1) * z, 1⟩ := by
      simp [g]
    have hrec := GenContFract.dens_recurrence hs1 rfl rfl
    dsimp only at hrec
    have hd_pos : 0 < gaussContFractCoeff (1 / 2) 0 (1 / 2) (n + 1) := by
      rw [gaussContFractCoeff_half_zero_half]
      push_cast
      have h1 : (0 : ℝ) < 2 * ((n : ℝ) + 1) - 1 := by linarith
      have h2 : (0 : ℝ) < 2 * ((n : ℝ) + 1) + 1 := by linarith
      positivity
    have hratio : g.dens n ≤ ((2 * (n : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) * g.dens (n + 1) := by
      have := ih.2
      have hpos1 : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hpos2 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos1]
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos2] at this
      linarith
    have hid : 1 - gaussContFractCoeff (1 / 2) 0 (1 / 2) (n + 1) *
          ((2 * (n : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) =
        ((n + 2 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1) := by
      rw [gaussContFractCoeff_half_zero_half]
      push_cast
      rw [show 2 * ((n : ℝ) + 1) - 1 = 2 * n + 1 by ring,
        show 2 * ((n : ℝ) + 1) + 1 = 2 * n + 3 by ring]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
      field_simp [hn1, h2n1, h2n3]
      ring
    have hstep : (((n + 2 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) * g.dens (n + 1) ≤
        g.dens (n + 2) := by
      rw [hrec, one_mul]
      calc (((n + 2 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) * g.dens (n + 1)
          = (1 - gaussContFractCoeff (1 / 2) 0 (1 / 2) (n + 1) *
              ((2 * (n : ℝ) + 1) / ((n + 1 : ℕ) : ℝ))) * g.dens (n + 1) := by rw [hid]
        _ = g.dens (n + 1) - gaussContFractCoeff (1 / 2) 0 (1 / 2) (n + 1) *
              (((2 * (n : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) * g.dens (n + 1)) := by ring
        _ ≤ g.dens (n + 1) - gaussContFractCoeff (1 / 2) 0 (1 / 2) (n + 1) * g.dens n := by
            linarith [mul_le_mul_of_nonneg_left hratio hd_pos.le]
        _ ≤ g.dens (n + 1) + (-gaussContFractCoeff (1 / 2) 0 (1 / 2) (n + 1) * z) * g.dens n := by
            have hz_lt : gaussContFractCoeff (1 / 2) 0 (1 / 2) (n + 1) * z * g.dens n ≤
                gaussContFractCoeff (1 / 2) 0 (1 / 2) (n + 1) * 1 * g.dens n :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hz1.le hd_pos.le) ih.1.le
            linarith
    have hg_pos : 0 < g.dens (n + 1) := by
      have hpos_r : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1) := by positivity
      exact lt_of_lt_of_le (mul_pos hpos_r ih.1) ih.2
    exact ⟨hg_pos, hstep⟩

private lemma dens_half_zero_half_ge_prod {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (n : ℕ) :
    ∏ k ∈ Finset.range n, ((k + 1 : ℝ) / (2 * k + 1)) ≤
      (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n := by
  induction n with
  | zero => rw [Finset.prod_range_zero, GenContFract.zeroth_den_eq_one]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hstep := (dens_half_zero_half_pos_bound hz0 hz1 n).2
    have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1) := by positivity
    calc (∏ k ∈ Finset.range n, ((k + 1 : ℝ) / (2 * k + 1))) * ((n + 1 : ℝ) / (2 * n + 1))
        = (((n + 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1)) *
            ∏ k ∈ Finset.range n, ((k + 1 : ℝ) / (2 * k + 1)) := by push_cast; ring
      _ ≤ (((n + 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1)) *
            (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n :=
          mul_le_mul_of_nonneg_left ih hnn
      _ ≤ (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens (n + 1) := hstep

/-- Full convergence of Gauss's continued fraction at `(a, b, c) = (1 / 2, 0, 1 / 2)` for all
`z ∈ [-1, 1)` (including `z = -1`), to `Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2) z`. -/
theorem tendsto_gaussRatioGCF_half_zero_half_convs {z : ℝ} (hz : z ∈ Set.Ico (-1 : ℝ) 1) :
    Tendsto (gaussRatioGCF (1 / 2) 0 (1 / 2) z).convs atTop
      (𝓝 (Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2) z)) := by
  have hc : ∀ k : ℕ, (1 / 2 : ℝ) + k ≠ 0 := fun k ↦ by positivity
  have hF0_eq : Real.hypergeometricAnalytic (1 / 2) 0 (1 / 2) z = 1 :=
    Real.hypergeometricAnalytic_zero_right (1 / 2) hc z
  have hF0 : Real.hypergeometricAnalytic (1 / 2) 0 (1 / 2) z ≠ 0 := by
    rw [hF0_eq]; exact one_ne_zero
  have hz1 : z < 1 := hz.2
  let L : ℝ := Real.hypergeometricAnalytic (1 / 2) 1 (3 / 2) z
  have hL_eq : Real.hypergeometricAnalytic (1 / 2) (0 + 1) ((1 / 2 : ℝ) + 1) z /
      Real.hypergeometricAnalytic (1 / 2) 0 (1 / 2) z = L := by
    rw [hF0_eq, div_one, zero_add, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
  have hzero : Tendsto (fun n : ℕ ↦ L - (gaussRatioGCF (1 / 2) 0 (1 / 2) z).convs n)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    by_cases hz0 : z ≤ 0
    · have hdens_ge : ∀ n : ℕ, 1 ≤ (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n :=
        fun n ↦ (dens_half_zero_half_ge_one_of_nonpos hz0 n).1
      have hdens_ne : ∀ n : ℕ, (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n ≠ 0 :=
        fun n ↦ by linarith [hdens_ge n]
      have herr_bd : ∀ n : ℕ, |L - (gaussRatioGCF (1 / 2) 0 (1 / 2) z).convs n| ≤
          (2 * (n : ℝ) + 1) / 4 ^ n := fun n ↦ by
        rw [← hL_eq, gaussRatioGCF_sub_convs (1 / 2) 0 hc hz1 hF0 n (hdens_ne n), hF0_eq, one_mul]
        have hprod_le :
            |∏ j ∈ Finset.range n, gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1) * z| ≤
              (2 * (n : ℝ) + 1) / 4 ^ n := by
          rw [Finset.abs_prod, Finset.prod_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (gaussContFractCoeff_half_zero_half_succ_nonneg j)],
            Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
          calc (∏ j ∈ Finset.range n, gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1)) * |z| ^ n
              ≤ (∏ j ∈ Finset.range n, gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1)) * 1 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_one₀ (abs_nonneg z) (abs_le.mpr ⟨hz.1, by linarith⟩))
                  (Finset.prod_nonneg fun j _ ↦ gaussContFractCoeff_half_zero_half_succ_nonneg j)
            _ ≤ (2 * (n : ℝ) + 1) / 4 ^ n := by
                rw [mul_one]; exact prod_gaussContFractCoeff_half_zero_half_le n
        have hseq_bd : |gaussCFSeq (1 / 2) 0 (1 / 2) z (n + 1)| ≤ 1 := by
          have ha : (0 : ℝ) ≤ (1 / 2 : ℝ) + ((n + 1) / 2 : ℕ) := by positivity
          have hb : (0 : ℝ) < 0 + (((n + 1 + 1) / 2 : ℕ) : ℝ) := by
            rw [zero_add]; exact_mod_cast (by omega : 0 < (n + 1 + 1) / 2)
          have hsplit : ((n + 1) / 2 : ℕ) + ((n + 1 + 1) / 2 : ℕ) = n + 1 := by omega
          have hbc : 0 + (((n + 1 + 1) / 2 : ℕ) : ℝ) < (1 / 2 : ℝ) + (n + 1 : ℕ) := by
            rw [zero_add]
            have : (((n + 1) / 2 : ℕ) : ℝ) + ((n + 1 + 1) / 2 : ℕ) = (n + 1 : ℕ) := by
              exact_mod_cast hsplit
            linarith [show (0 : ℝ) ≤ ((n + 1) / 2 : ℕ) from Nat.cast_nonneg _]
          obtain ⟨_, hle⟩ := hypergeometricAnalytic_nonneg_le_one_of_nonneg_of_nonpos ha hb hbc hz0
          rw [gaussCFSeq_def]
          exact abs_le.mpr ⟨by linarith, by simpa using hle⟩
        have hdn_pos : 0 < (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n := by linarith [hdens_ge n]
        rw [abs_div, abs_mul, abs_of_pos hdn_pos, div_le_iff₀ hdn_pos]
        calc |∏ j ∈ Finset.range n, gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1) * z| *
                |gaussCFSeq (1 / 2) 0 (1 / 2) z (n + 1)|
            ≤ ((2 * (n : ℝ) + 1) / 4 ^ n) * 1 :=
              mul_le_mul hprod_le hseq_bd (abs_nonneg _) (by positivity)
          _ ≤ (2 * (n : ℝ) + 1) / 4 ^ n * (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n := by
              rw [mul_one]; exact le_mul_of_one_le_right (by positivity) (hdens_ge n)
      have htend_bound : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) / 4 ^ n) atTop (𝓝 0) := by
        have h2n1 : ∀ n : ℕ, (2 * (n : ℝ) + 1) / 4 ^ n ≤ 2 * (1 / 2 : ℝ) ^ n := fun n ↦ by
          have hpow : 2 * (n : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ n := by
            induction n with
            | zero => norm_num
            | succ k ih =>
              have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
              rw [Nat.cast_succ, pow_succ]; linarith
          calc (2 * (n : ℝ) + 1) / 4 ^ n ≤ (2 * (2 : ℝ) ^ n) / 4 ^ n :=
                div_le_div_of_nonneg_right hpow (by positivity)
            _ = 2 * (1 / 2 : ℝ) ^ n := by
                rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, one_div, inv_pow]; field_simp
        have hgeo : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 (2 * 0)) :=
          tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        rw [mul_zero] at hgeo
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeo
          (fun _ ↦ by positivity) h2n1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_bound
        (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs] using herr_bd n)
    · have hz0_pos : 0 < z := lt_of_not_ge hz0
      have hdens_pos : ∀ n : ℕ, 0 < (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n :=
        fun n ↦ (dens_half_zero_half_pos_bound hz0_pos hz1 n).1
      have hdens_ne : ∀ n : ℕ, (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n ≠ 0 :=
        fun n ↦ (hdens_pos n).ne'
      have h1z : 0 < 1 - z := sub_pos.mpr hz1
      have hs_pos : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr h1z
      let ε : ℝ := Real.sqrt (1 - z) / 2
      have hε : 0 < ε := by positivity
      obtain ⟨C, hC_pos, hCF⟩ := gaussCFSeq_abs_le_of_lt_one (1 / 2) 0 (1 / 2) hz1 hε
      let q : ℝ := (1 + ε) * z / (1 + Real.sqrt (1 - z))
      have hq0 : 0 ≤ q := by positivity
      have hq1 : q < 1 := by
        rw [div_lt_one (by linarith)]
        have h1 : (1 + ε) * z ≤ (1 + ε) * 1 := mul_le_mul_of_nonneg_left hz1.le (by positivity)
        dsimp only [ε] at h1 ⊢
        linarith
      let M : ℝ := C * (2 * (1 + ε) / (1 + Real.sqrt (1 - z)))
      have herr_bd : ∀ n : ℕ, |L - (gaussRatioGCF (1 / 2) 0 (1 / 2) z).convs n| ≤ M * q ^ n := by
        intro n
        rw [← hL_eq, gaussRatioGCF_sub_convs (1 / 2) 0 hc hz1 hF0 n (hdens_ne n), hF0_eq, one_mul]
        have hprod_div : |∏ j ∈ Finset.range n, gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1) * z| /
            |(gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n| ≤ (z / 2) ^ n := by
          rw [abs_of_pos (hdens_pos n), Finset.abs_prod, Finset.prod_congr rfl fun j _ ↦ by
            rw [abs_of_nonneg
              (mul_nonneg (gaussContFractCoeff_half_zero_half_succ_nonneg j) hz0_pos.le)],
            Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
          have hden_ge := dens_half_zero_half_ge_prod hz0_pos hz1 n
          have hP_pos : 0 < ∏ k ∈ Finset.range n, ((k + 1 : ℝ) / (2 * k + 1)) :=
            Finset.prod_pos fun k _ ↦ by positivity
          have hquo : (∏ j ∈ Finset.range n, gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1)) /
              (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n ≤ (1 / 2 : ℝ) ^ n := by
            have hprod_le_half :
                ∏ k ∈ Finset.range n,
                  (gaussContFractCoeff (1 / 2) 0 (1 / 2) (k + 1) /
                    ((k + 1 : ℝ) / (2 * k + 1))) ≤
                ∏ _k ∈ Finset.range n, (1 / 2 : ℝ) := by
              refine Finset.prod_le_prod₀ (fun k _ ↦ div_nonneg
                (gaussContFractCoeff_half_zero_half_succ_nonneg k) (by positivity)) fun k _ ↦ ?_
              rw [gaussContFractCoeff_half_zero_half]
              push_cast
              have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              have h2 : (0 : ℝ) < 2 * ((k : ℝ) + 1) - 1 := by linarith
              have h3 : (0 : ℝ) < 2 * ((k : ℝ) + 1) + 1 := by positivity
              have h4 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
              rw [div_div_div_eq, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            calc (∏ j ∈ Finset.range n, gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1)) /
                  (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n
                ≤ (∏ j ∈ Finset.range n, gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1)) /
                    (∏ k ∈ Finset.range n, ((k + 1 : ℝ) / (2 * k + 1))) :=
                  div_le_div_of_nonneg_left
                    (Finset.prod_nonneg fun j _ ↦ gaussContFractCoeff_half_zero_half_succ_nonneg j)
                    hP_pos hden_ge
              _ = ∏ k ∈ Finset.range n,
                    (gaussContFractCoeff (1 / 2) 0 (1 / 2) (k + 1) /
                      ((k + 1 : ℝ) / (2 * k + 1))) := by rw [← Finset.prod_div_distrib]
              _ ≤ ∏ _k ∈ Finset.range n, (1 / 2 : ℝ) := hprod_le_half
              _ = (1 / 2 : ℝ) ^ n := by simp
          calc (∏ j ∈ Finset.range n, gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1)) * z ^ n /
                (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n
              = ((∏ j ∈ Finset.range n, gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1)) /
                  (gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n) * z ^ n := by ring
            _ ≤ (1 / 2 : ℝ) ^ n * z ^ n := mul_le_mul_of_nonneg_right hquo (by positivity)
            _ = (z / 2) ^ n := by rw [← mul_pow]; ring_nf
        rw [abs_div, abs_mul,
          mul_comm (|∏ j ∈ Finset.range n, gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1) * z|),
          mul_div_assoc]
        have hseq := hCF (n + 1)
        rw [pow_succ] at hseq
        calc |gaussCFSeq (1 / 2) 0 (1 / 2) z (n + 1)| *
              (|∏ j ∈ Finset.range n, gaussContFractCoeff (1 / 2) 0 (1 / 2) (j + 1) * z| /
                |(gaussRatioGCF (1 / 2) 0 (1 / 2) z).dens n|)
            ≤ (C * ((2 * (1 + ε) / (1 + Real.sqrt (1 - z))) ^ n *
                (2 * (1 + ε) / (1 + Real.sqrt (1 - z))))) * (z / 2) ^ n :=
              mul_le_mul hseq hprod_div (by positivity) (by positivity)
          _ = M * q ^ n := by
              have hq_pow :
                  (2 * (1 + ε) / (1 + Real.sqrt (1 - z))) ^ n * (z / 2) ^ n = q ^ n := by
                rw [← mul_pow]; congr 1; dsimp only [q]; ring
              dsimp only [M]; rw [← hq_pow]; ring
      have hq_tend : Tendsto (fun n : ℕ ↦ M * q ^ n) atTop (𝓝 (M * 0)) :=
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
      rw [mul_zero] at hq_tend
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq_tend
        (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs] using herr_bd n)
  have hconv : Tendsto (fun n : ℕ ↦ L - (L - (gaussRatioGCF (1 / 2) 0 (1 / 2) z).convs n))
      atTop (𝓝 (L - 0)) := tendsto_const_nhds.sub hzero
  simpa only [sub_sub_cancel, sub_zero] using hconv

/-- Concrete boundary witness at `z = -1` for `tendsto_gaussRatioGCF_half_zero_half_convs`:
outside the open disk of convergence of `₂F₁`, `(gaussRatioGCF (1 / 2) 0 (1 / 2) (-1)).convs`
still converges to `Real.pi / 4`, with first two convergents `1` and `3 / 4`. -/
theorem gaussRatioGCF_half_zero_half_witness :
    (gaussRatioGCF (1 / 2) 0 (1 / 2) (-1)).convs 1 = 1 ∧
      (gaussRatioGCF (1 / 2) 0 (1 / 2) (-1)).convs 2 = 3 / 4 ∧
      Tendsto (gaussRatioGCF (1 / 2) 0 (1 / 2) (-1)).convs atTop (𝓝 (Real.pi / 4)) := by
  let g := gaussRatioGCF (1 / 2) 0 (1 / 2) (-1)
  have hs0 : g.s.get? 0 = some ⟨1, 1⟩ := by simp [g]
  have hc1 : gaussContFractCoeff (1 / 2) 0 (1 / 2) 1 = 1 / 3 := by
    have h := gaussContFractCoeff_two_mul_add_one (1 / 2) 0 (1 / 2) 0
    norm_num at h
    exact h
  have hs1 : g.s.get? 1 = some ⟨1 / 3, 1⟩ := by
    simp only [g, gaussRatioGCF_s_get?, one_ne_zero, ↓reduceIte, hc1]
    norm_num
  have hA0 : g.nums 0 = 0 := by simp [g, gaussRatioGCF_def]
  have hB0 : g.dens 0 = 1 := GenContFract.zeroth_den_eq_one
  have hA1 : g.nums 1 = 1 := by
    have h := GenContFract.first_num_eq hs0
    dsimp only [g] at h
    rw [gaussRatioGCF_h] at h
    norm_num at h
    exact h
  have hB1 : g.dens 1 = 1 := GenContFract.first_den_eq hs0
  have hconv1 : g.convs 1 = 1 := by rw [GenContFract.conv_eq_num_div_den, hA1, hB1]; norm_num
  have hconv2 : g.convs 2 = 3 / 4 := by
    have hA2 := GenContFract.nums_recurrence hs1 rfl rfl
    have hB2 := GenContFract.dens_recurrence hs1 rfl rfl
    dsimp only at hA2 hB2
    rw [GenContFract.conv_eq_num_div_den, hA2, hB2, hA1, hA0, hB1, hB0]
    norm_num
  have htend := tendsto_gaussRatioGCF_half_zero_half_convs (z := (-1 : ℝ))
    (by constructor <;> norm_num)
  rw [Real.hypergeometricAnalytic_half_one_three_halves_neg_one] at htend
  exact ⟨hconv1, hconv2, htend⟩

end Hypergeometric

end
