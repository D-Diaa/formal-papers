/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.ModulatedGroup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Choose.Sum

/-!
# Sobolev and Hardy–Sobolev Weights on Modulated LCA Groups

This module defines the polynomial-logarithmic Sobolev weights
$w_s(g) = (1 + (\log |g|_G)^2)^{s/2}$ and the two equivalent Hardy–Sobolev weights on a strip
$I = [-\alpha, \alpha]$ ($\alpha \ge 0$, $s \in \mathbb{R}$):
$$w_{I,s}(g) = \max(|g|_G^{-2\alpha}, |g|_G^{2\alpha}) (1 + (\log |g|_G)^2)^{s/2},$$
$$w_{I,s}^{\mathrm{sm}}(g) = (|g|_G^{-2\alpha} + |g|_G^{2\alpha}) (1 + (\log |g|_G)^2)^{s/2}$$
on an $\mathbb{R}_{>0}$-modulated locally compact abelian group $G$.

It proves the sharp integrability threshold (Lemma 9.1.2.4): for any Haar measure $\mu$ on $G$,
the reciprocal weight $(1 + |\log |g|_G|^2)^{-s/2}$ is integrable if and only if $s > 1$. It also
establishes the exact binomial expansion of $w_{2m}(g)$ for even nonnegative integers $s = 2m$, the
pointwise factor-$2$ equivalence between $w_{I,s}$ and $w_{I,s}^{\mathrm{sm}}$, monotonicity in
$(\alpha, s)$, and Gaussian-in-$\log$ integrability witnesses supplying non-degenerate elements of
every Hardy–Sobolev space $W_I^{s,2}(G)$.

## Main declarations

* `HarmonicAnalysis.ModulatedGroup.sobolevWeight`: the Sobolev weight
  $w_s(g) = (1 + (\log |g|_G)^2)^{s/2}$.
* `HarmonicAnalysis.ModulatedGroup.hardySobolevWeight`: the canonical Hardy–Sobolev weight
  $w_{I,s}(g) = \max(|g|_G^{-2\alpha}, |g|_G^{2\alpha}) (1 + (\log |g|_G)^2)^{s/2}$.
* `HarmonicAnalysis.ModulatedGroup.hardySobolevSmoothWeight`: the equivalent smooth Hardy–Sobolev
  weight $(|g|_G^{-2\alpha} + |g|_G^{2\alpha}) (1 + (\log |g|_G)^2)^{s/2}$.
* `HarmonicAnalysis.ModulatedGroup.hardySobolevWeight_le_smooth`,
  `HarmonicAnalysis.ModulatedGroup.hardySobolevSmoothWeight_le_two_mul`: two-sided equivalence
  $w_{I,s} \le w_{I,s}^{\mathrm{sm}} \le 2 w_{I,s}$.
* `HarmonicAnalysis.ModulatedGroup.sobolevWeight_two_mul_nat`: binomial expansion
  $w_{2m}(g) = \sum_{k=0}^m \binom{m}{k} (\log |g|_G)^{2k}$.
* `HarmonicAnalysis.integrable_one_add_sq_rpow_neg_half_iff`: sharp integrability criterion on
  $\mathbb{R}$, $\int_{\mathbb{R}} (1 + x^2)^{-s/2}\,\mathrm{d}x < \infty \iff 1 < s$.
* `HarmonicAnalysis.ModulatedGroup.integrable_inv_sobolevWeight_canonicalHaar_iff`,
  `HarmonicAnalysis.ModulatedGroup.integrable_inv_sobolevWeight_haar_iff`: sharp integrability
  criterion on any modulated LCA group $G$ (Lemma 9.1.2.4).
* `HarmonicAnalysis.ModulatedGroup.integrable_exp_neg_sq_mul_hardySobolevWeight`: Gaussian-in-$\log$
  integrability witness for all $\alpha, s \in \mathbb{R}$.

## Source correspondence

Corresponds to the Sobolev weight, binomial expansion, Hardy–Sobolev strip weights, and
Lemma 9.1.2.4 of Chapter 9 (Section 9.1).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace HarmonicAnalysis

/-! ### Sharp integrability threshold on `ℝ` -/

section RealIntegrability

/-- For `s : ℝ`, the function `x ↦ (1 + x ^ 2) ^ (-s / 2)` is Lebesgue integrable on `ℝ` if and
only if `1 < s`. -/
theorem integrable_one_add_sq_rpow_neg_half_iff {s : ℝ} :
    Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (-s / 2)) (volume : Measure ℝ) ↔ 1 < s := by
  constructor
  · intro hint
    by_contra hle
    push Not at hle
    have hIoi : IntegrableOn (fun x : ℝ ↦ (1 + x ^ 2) ^ (-s / 2)) (Ioi (1 : ℝ)) volume :=
      hint.integrableOn
    rcases le_or_gt 0 s with hs0 | hs0
    · have hdom : IntegrableOn (fun x : ℝ ↦ (2 : ℝ) ^ (-s / 2) * x ^ (-s))
          (Ioi (1 : ℝ)) volume := by
        have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (2 : ℝ) ^ (-s / 2) * x ^ (-s))
            (volume.restrict (Ioi (1 : ℝ))) :=
          ((continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦
            Or.inl (zero_lt_one.trans hx).ne')).aestronglyMeasurable measurableSet_Ioi)
        refine hIoi.mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : (1 : ℝ) < x)
        have hx0 : 0 < x := zero_lt_one.trans hx
        have h1 : 1 + x ^ 2 ≤ 2 * x ^ 2 := by nlinarith
        have hpos : 0 ≤ (2 : ℝ) ^ (-s / 2) * x ^ (-s) := by positivity
        rw [Real.norm_of_nonneg hpos]
        calc (2 : ℝ) ^ (-s / 2) * x ^ (-s)
            = (2 : ℝ) ^ (-s / 2) * (x ^ (2 : ℝ)) ^ (-s / 2) := by
              congr 1
              rw [← Real.rpow_mul hx0.le]
              ring_nf
          _ = (2 * x ^ 2) ^ (-s / 2) := by
              rw [← Real.mul_rpow (by norm_num) (by positivity), Real.rpow_two]
          _ ≤ (1 + x ^ 2) ^ (-s / 2) := by
              exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      have hpow : IntegrableOn (fun x : ℝ ↦ x ^ (-s)) (Ioi (1 : ℝ)) volume := by
        have hmul : IntegrableOn (fun x : ℝ ↦ (2 : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-s / 2) * x ^ (-s)))
            (Ioi (1 : ℝ)) volume := hdom.const_mul ((2 : ℝ) ^ (s / 2))
        refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
        dsimp only
        rw [← mul_assoc, ← Real.rpow_add two_pos]
        ring_nf
        simp
      have hlt : -s < -1 := (integrableOn_Ioi_rpow_iff zero_lt_one).mp hpow
      linarith
    · have hdom : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (1 : ℝ)) volume := by
        refine hIoi.mono' aestronglyMeasurable_const ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        rw [Real.norm_of_nonneg zero_le_one]
        exact Real.one_le_rpow (by nlinarith [sq_nonneg x]) (by linarith)
      have hlt : volume (Ioi (1 : ℝ)) < ∞ :=
        ((integrableOn_const_iff (C := (1 : ℝ))).mp hdom).resolve_left (by simp)
      simp [Real.volume_Ioi] at hlt
  · intro hs
    have hfin : (Module.finrank ℝ ℝ : ℝ) < s := by simpa using hs
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := (volume : Measure ℝ)) hfin
    refine h.congr (Eventually.of_forall fun x ↦ ?_)
    simp [Real.norm_eq_abs, sq_abs]

/-- `abs`-form of `integrable_one_add_sq_rpow_neg_half_iff`:
`x ↦ (1 + |x| ^ 2) ^ (-s / 2)` is Lebesgue integrable on `ℝ` if and only if `1 < s`. -/
private theorem integrable_one_add_abs_sq_rpow_neg_half_iff {s : ℝ} :
    Integrable (fun x : ℝ ↦ (1 + |x| ^ 2) ^ (-s / 2)) (volume : Measure ℝ) ↔ 1 < s := by
  simpa only [sq_abs] using integrable_one_add_sq_rpow_neg_half_iff (s := s)

/-- The exponential-polynomial function `x ↦ exp (-a * x ^ 2) * exp (b * |x|) * (1 + x ^ 2) ^ r`
is Lebesgue integrable on `ℝ` for every `a > 0` and all `b, r : ℝ`. -/
theorem integrable_exp_neg_sq_mul_exp_abs_mul_one_add_sq_rpow
    {a : ℝ} (ha : 0 < a) (b r : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2) * Real.exp (b * |x|) * (1 + x ^ 2) ^ r)
      (volume : Measure ℝ) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hgauss : Integrable (fun x : ℝ ↦ Real.exp (-(a / 2) * x ^ 2)) (volume : Measure ℝ) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq ha2
  have hbound : ∃ C : ℝ, ∀ x : ℝ,
      Real.exp (-(a / 2) * x ^ 2) * Real.exp (b * |x|) * (1 + x ^ 2) ^ r ≤ C := by
    let m : ℕ := Nat.ceil (max r 0)
    have hrm : r ≤ (m : ℝ) := (le_max_left r 0).trans (Nat.le_ceil _)
    let c : ℝ := a / 4
    have hc : 0 < c := by positivity
    refine ⟨Real.exp (b ^ 2 / a) * (Nat.factorial m : ℝ) * (c⁻¹) ^ m * Real.exp c, fun x ↦ ?_⟩
    have h1 : (1 + x ^ 2) ^ r ≤ (1 + x ^ 2) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg x]) hrm
    have h2 : (1 + x ^ 2) ^ (m : ℝ) = (1 + x ^ 2) ^ m := Real.rpow_natCast _ _
    have h3 : (c * (1 + x ^ 2)) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (c * (1 + x ^ 2)) :=
      Real.pow_div_factorial_le_exp _ (by positivity) m
    have h4 : (1 + x ^ 2) ^ m ≤ (Nat.factorial m : ℝ) * (c⁻¹) ^ m * Real.exp (c * (1 + x ^ 2)) := by
      have hmpos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have h3' : (c * (1 + x ^ 2)) ^ m ≤ (Nat.factorial m : ℝ) * Real.exp (c * (1 + x ^ 2)) := by
        calc (c * (1 + x ^ 2)) ^ m
            ≤ Real.exp (c * (1 + x ^ 2)) * (Nat.factorial m : ℝ) := (div_le_iff₀ hmpos).mp h3
          _ = (Nat.factorial m : ℝ) * Real.exp (c * (1 + x ^ 2)) := mul_comm _ _
      rw [mul_pow] at h3'
      calc (1 + x ^ 2) ^ m
          = (c⁻¹) ^ m * (c ^ m * (1 + x ^ 2) ^ m) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
        _ ≤ (c⁻¹) ^ m * ((Nat.factorial m : ℝ) * Real.exp (c * (1 + x ^ 2))) :=
            mul_le_mul_of_nonneg_left h3' (by positivity)
        _ = (Nat.factorial m : ℝ) * (c⁻¹) ^ m * Real.exp (c * (1 + x ^ 2)) := by ring
    have hquad : -(a / 2) * x ^ 2 + b * |x| + c * (1 + x ^ 2) ≤ b ^ 2 / a + c := by
      have hsq : 0 ≤ (√a / 2 * |x| - b / √a) ^ 2 := sq_nonneg _
      have hsq' : (√a / 2 * |x| - b / √a) ^ 2 =
          a / 4 * x ^ 2 - b * |x| + b ^ 2 / a := by
        have hsqrt : (√a) ^ 2 = a := Real.sq_sqrt ha.le
        have hne : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
        calc (√a / 2 * |x| - b / √a) ^ 2
            = (√a) ^ 2 / 4 * |x| ^ 2 - 2 * (√a / 2 * |x|) * (b / √a) + b ^ 2 / (√a) ^ 2 := by
              ring
          _ = a / 4 * x ^ 2 - b * |x| + b ^ 2 / a := by
              rw [hsqrt, sq_abs]
              have hcancel : 2 * (√a / 2 * |x|) * (b / √a) = b * |x| := by
                field_simp [hne]
              rw [hcancel]
      have : a / 4 * x ^ 2 - b * |x| + b ^ 2 / a ≥ 0 := by linarith
      dsimp only [c]
      linarith
    calc Real.exp (-(a / 2) * x ^ 2) * Real.exp (b * |x|) * (1 + x ^ 2) ^ r
        ≤ Real.exp (-(a / 2) * x ^ 2) * Real.exp (b * |x|) *
            ((Nat.factorial m : ℝ) * (c⁻¹) ^ m * Real.exp (c * (1 + x ^ 2))) := by
          gcongr
          exact h1.trans (h2 ▸ h4)
      _ = (Nat.factorial m : ℝ) * (c⁻¹) ^ m *
            Real.exp (-(a / 2) * x ^ 2 + b * |x| + c * (1 + x ^ 2)) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ (Nat.factorial m : ℝ) * (c⁻¹) ^ m * Real.exp (b ^ 2 / a + c) := by
          gcongr
      _ = Real.exp (b ^ 2 / a) * (Nat.factorial m : ℝ) * (c⁻¹) ^ m * Real.exp c := by
          rw [Real.exp_add]; ring
  obtain ⟨C, hC⟩ := hbound
  have hcont : Continuous (fun x : ℝ ↦
      Real.exp (-a * x ^ 2) * Real.exp (b * |x|) * (1 + x ^ 2) ^ r) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).mul
      ((continuous_const.add (continuous_id.pow 2)).rpow_const fun x ↦
        Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x))))
  refine (hgauss.const_mul C).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hnonneg : 0 ≤ Real.exp (-a * x ^ 2) * Real.exp (b * |x|) * (1 + x ^ 2) ^ r := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hsplit : Real.exp (-a * x ^ 2) =
      Real.exp (-(a / 2) * x ^ 2) * Real.exp (-(a / 2) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-a * x ^ 2) * Real.exp (b * |x|) * (1 + x ^ 2) ^ r
      = (Real.exp (-(a / 2) * x ^ 2) * Real.exp (b * |x|) * (1 + x ^ 2) ^ r) *
          Real.exp (-(a / 2) * x ^ 2) := by rw [hsplit]; ring
    _ ≤ C * Real.exp (-(a / 2) * x ^ 2) :=
        mul_le_mul_of_nonneg_right (hC x) (Real.exp_pos _).le

end RealIntegrability

/-! ### Sobolev and Hardy–Sobolev weights on `ModulatedGroup G` -/

namespace ModulatedGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

section Weights

variable (M : ModulatedGroup G)

/-- The Sobolev weight $w_s(g) = (1 + (\log |g|_G)^2)^{s/2}$ on an $\mathbb{R}_{>0}$-modulated
LCA group. -/
def sobolevWeight (s : ℝ) (g : G) : ℝ :=
  (1 + (M.logMod g) ^ 2) ^ (s / 2)

/-- Definitional unfolding of `sobolevWeight`. -/
theorem sobolevWeight_def (s : ℝ) (g : G) :
    M.sobolevWeight s g = (1 + (M.logMod g) ^ 2) ^ (s / 2) := rfl

/-- The Sobolev weight is strictly positive everywhere. -/
theorem sobolevWeight_pos (s : ℝ) (g : G) : 0 < M.sobolevWeight s g := by
  rw [sobolevWeight_def]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The Sobolev weight is nonnegative everywhere. -/
theorem sobolevWeight_nonneg (s : ℝ) (g : G) : 0 ≤ M.sobolevWeight s g :=
  (M.sobolevWeight_pos s g).le

@[simp, grind =]
theorem sobolevWeight_zero (g : G) : M.sobolevWeight 0 g = 1 := by
  simp [sobolevWeight_def]

@[simp, grind =]
theorem sobolevWeight_one_apply (s : ℝ) : M.sobolevWeight s 1 = 1 := by
  simp [sobolevWeight_def]

@[simp, grind =]
theorem sobolevWeight_inv (s : ℝ) (g : G) : M.sobolevWeight s g⁻¹ = M.sobolevWeight s g := by
  simp [sobolevWeight_def]

/-- Left translation by `G¹` leaves `sobolevWeight` invariant. -/
theorem sobolevWeight_kerOne_mul (s : ℝ) (k : M.kerOne) (g : G) :
    M.sobolevWeight s ((k : G) * g) = M.sobolevWeight s g := by
  simp [sobolevWeight_def]

@[fun_prop]
theorem continuous_sobolevWeight (s : ℝ) : Continuous (M.sobolevWeight s) := by
  unfold sobolevWeight
  exact (continuous_const.add (M.continuous_logMod.pow 2)).rpow_const fun g ↦
    Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))

/-- Multiplication law for Sobolev weights: `w_{s₁}(g) * w_{s₂}(g) = w_{s₁ + s₂}(g)`. -/
theorem sobolevWeight_add (s₁ s₂ : ℝ) (g : G) :
    M.sobolevWeight (s₁ + s₂) g = M.sobolevWeight s₁ g * M.sobolevWeight s₂ g := by
  rw [sobolevWeight_def, sobolevWeight_def, sobolevWeight_def, add_div,
    Real.rpow_add (by positivity)]

/-- Reciprocal Sobolev weight: `(w_s(g))⁻¹ = w_{-s}(g)`. -/
theorem sobolevWeight_neg (s : ℝ) (g : G) :
    M.sobolevWeight (-s) g = (M.sobolevWeight s g)⁻¹ := by
  rw [sobolevWeight_def, sobolevWeight_def, neg_div, Real.rpow_neg (by positivity)]

/-- Monotonicity of `sobolevWeight` in the smoothness parameter `s`. -/
theorem sobolevWeight_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (g : G) :
    M.sobolevWeight s₁ g ≤ M.sobolevWeight s₂ g := by
  rw [sobolevWeight_def, sobolevWeight_def]
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (M.logMod g)]) (by linarith)

/-- For an even nonnegative integer `2 * m`, the Sobolev weight expands binomially as
`w_{2m}(g) = ∑ k ∈ range (m + 1), C(m, k) * (log |g|_G) ^ (2 * k)`. -/
theorem sobolevWeight_two_mul_nat (m : ℕ) (g : G) :
    M.sobolevWeight (2 * (m : ℝ)) g =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * (M.logMod g) ^ (2 * k) := by
  rw [sobolevWeight_def]
  have hhalf : (2 * (m : ℝ)) / 2 = (m : ℝ) := by ring
  rw [hhalf, Real.rpow_natCast, add_comm, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, ← pow_mul, mul_comm]

/-- Lower bound for individual logarithmic monomials against the even-order Sobolev weight. -/
theorem logMod_pow_two_mul_le_sobolevWeight (m : ℕ) {k : ℕ} (hk : k ≤ m) (g : G) :
    (M.logMod g) ^ (2 * k) ≤ M.sobolevWeight (2 * (m : ℝ)) g := by
  rw [M.sobolevWeight_two_mul_nat m g]
  have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hsingle : (Nat.choose m k : ℝ) * (M.logMod g) ^ (2 * k) ≤
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (M.logMod g) ^ (2 * j) :=
    Finset.single_le_sum (f := fun j ↦ (Nat.choose m j : ℝ) * (M.logMod g) ^ (2 * j))
      (fun j _ ↦ by rw [pow_mul]; positivity) hmem
  have hchoose : (1 : ℝ) ≤ (Nat.choose m k : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  have hpow : 0 ≤ (M.logMod g) ^ (2 * k) := by rw [pow_mul]; positivity
  calc (M.logMod g) ^ (2 * k)
      = 1 * (M.logMod g) ^ (2 * k) := (one_mul _).symm
    _ ≤ (Nat.choose m k : ℝ) * (M.logMod g) ^ (2 * k) :=
        mul_le_mul_of_nonneg_right hchoose hpow
    _ ≤ _ := hsingle

/-- Exponential identity `|g|_G ^ r = exp (r * log |g|_G)`. -/
theorem modVal_rpow_eq_exp_mul_logMod (r : ℝ) (g : G) :
    M.modVal g ^ r = Real.exp (r * M.logMod g) := by
  rw [Real.rpow_def_of_pos (M.modVal_pos g), logMod_def, mul_comm]

/-- The strip weight `max (|g|_G ^ (-2α)) (|g|_G ^ (2α))` equals `exp (2 * α * |log |g|_G|)` for
`α ≥ 0`. -/
theorem max_modVal_rpow_eq_exp_abs {α : ℝ} (hα : 0 ≤ α) (g : G) :
    max (M.modVal g ^ (-2 * α)) (M.modVal g ^ (2 * α)) =
      Real.exp (2 * α * |M.logMod g|) := by
  rw [M.modVal_rpow_eq_exp_mul_logMod, M.modVal_rpow_eq_exp_mul_logMod]
  rcases le_or_gt 0 (M.logMod g) with h | h
  · rw [abs_of_nonneg h, max_eq_right]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · rw [abs_of_neg h, max_eq_left]
    · congr 1; ring
    · exact Real.exp_le_exp.mpr (by nlinarith)

/-- The canonical Hardy–Sobolev weight on the symmetric strip `I = [-α, α]`:
$$w_{I,s}(g) = \max(|g|_G^{-2\alpha}, |g|_G^{2\alpha}) (1 + (\log |g|_G)^2)^{s/2}.$$ -/
def hardySobolevWeight (α s : ℝ) (g : G) : ℝ :=
  max (M.modVal g ^ (-2 * α)) (M.modVal g ^ (2 * α)) * M.sobolevWeight s g

/-- Definitional unfolding of `hardySobolevWeight`. -/
theorem hardySobolevWeight_def (α s : ℝ) (g : G) :
    M.hardySobolevWeight α s g =
      max (M.modVal g ^ (-2 * α)) (M.modVal g ^ (2 * α)) * (1 + (M.logMod g) ^ 2) ^ (s / 2) := rfl

/-- The equivalent smooth Hardy–Sobolev weight on `I = [-α, α]`:
$$w_{I,s}^{\mathrm{sm}}(g) = (|g|_G^{-2\alpha} + |g|_G^{2\alpha}) (1 + (\log |g|_G)^2)^{s/2}.$$ -/
def hardySobolevSmoothWeight (α s : ℝ) (g : G) : ℝ :=
  (M.modVal g ^ (-2 * α) + M.modVal g ^ (2 * α)) * M.sobolevWeight s g

/-- Definitional unfolding of `hardySobolevSmoothWeight`. -/
theorem hardySobolevSmoothWeight_def (α s : ℝ) (g : G) :
    M.hardySobolevSmoothWeight α s g =
      (M.modVal g ^ (-2 * α) + M.modVal g ^ (2 * α)) * (1 + (M.logMod g) ^ 2) ^ (s / 2) := rfl

/-- `hardySobolevWeight` is strictly positive everywhere. -/
theorem hardySobolevWeight_pos (α s : ℝ) (g : G) : 0 < M.hardySobolevWeight α s g := by
  rw [hardySobolevWeight]
  have h1 : 0 < max (M.modVal g ^ (-2 * α)) (M.modVal g ^ (2 * α)) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (M.modVal_pos g) _) (le_max_left _ _)
  exact mul_pos h1 (M.sobolevWeight_pos s g)

/-- `hardySobolevSmoothWeight` is strictly positive everywhere. -/
theorem hardySobolevSmoothWeight_pos (α s : ℝ) (g : G) : 0 < M.hardySobolevSmoothWeight α s g := by
  rw [hardySobolevSmoothWeight]
  have h1 : 0 < M.modVal g ^ (-2 * α) + M.modVal g ^ (2 * α) :=
    add_pos (Real.rpow_pos_of_pos (M.modVal_pos g) _) (Real.rpow_pos_of_pos (M.modVal_pos g) _)
  exact mul_pos h1 (M.sobolevWeight_pos s g)

@[simp, grind =]
theorem hardySobolevWeight_zero_left (s : ℝ) (g : G) :
    M.hardySobolevWeight 0 s g = M.sobolevWeight s g := by
  simp [hardySobolevWeight]

@[simp, grind =]
theorem hardySobolevSmoothWeight_zero_left (s : ℝ) (g : G) :
    M.hardySobolevSmoothWeight 0 s g = 2 * M.sobolevWeight s g := by
  rw [hardySobolevSmoothWeight]
  norm_num

/-- Left translation by `G¹` leaves `hardySobolevWeight` invariant. -/
theorem hardySobolevWeight_kerOne_mul (α s : ℝ) (k : M.kerOne) (g : G) :
    M.hardySobolevWeight α s ((k : G) * g) = M.hardySobolevWeight α s g := by
  simp [hardySobolevWeight, M.sobolevWeight_kerOne_mul]

/-- Left translation by `G¹` leaves `hardySobolevSmoothWeight` invariant. -/
theorem hardySobolevSmoothWeight_kerOne_mul (α s : ℝ) (k : M.kerOne) (g : G) :
    M.hardySobolevSmoothWeight α s ((k : G) * g) = M.hardySobolevSmoothWeight α s g := by
  simp [hardySobolevSmoothWeight, M.sobolevWeight_kerOne_mul]

@[fun_prop]
theorem continuous_hardySobolevWeight (α s : ℝ) : Continuous (M.hardySobolevWeight α s) := by
  unfold hardySobolevWeight
  have h1 : Continuous (fun g : G ↦ M.modVal g ^ (-2 * α)) :=
    M.continuous_modVal.rpow_const fun g ↦ Or.inl (M.modVal_ne_zero g)
  have h2 : Continuous (fun g : G ↦ M.modVal g ^ (2 * α)) :=
    M.continuous_modVal.rpow_const fun g ↦ Or.inl (M.modVal_ne_zero g)
  exact (h1.max h2).mul (M.continuous_sobolevWeight s)

@[fun_prop]
theorem continuous_hardySobolevSmoothWeight (α s : ℝ) :
    Continuous (M.hardySobolevSmoothWeight α s) := by
  unfold hardySobolevSmoothWeight
  have h1 : Continuous (fun g : G ↦ M.modVal g ^ (-2 * α)) :=
    M.continuous_modVal.rpow_const fun g ↦ Or.inl (M.modVal_ne_zero g)
  have h2 : Continuous (fun g : G ↦ M.modVal g ^ (2 * α)) :=
    M.continuous_modVal.rpow_const fun g ↦ Or.inl (M.modVal_ne_zero g)
  exact (h1.add h2).mul (M.continuous_sobolevWeight s)

/-- Lower comparison: `w_{I,s}(g) ≤ w_{I,s}^{sm}(g)`. -/
theorem hardySobolevWeight_le_smooth (α s : ℝ) (g : G) :
    M.hardySobolevWeight α s g ≤ M.hardySobolevSmoothWeight α s g := by
  rw [hardySobolevWeight, hardySobolevSmoothWeight]
  refine mul_le_mul_of_nonneg_right ?_ (M.sobolevWeight_nonneg s g)
  have h1 : 0 ≤ M.modVal g ^ (-2 * α) := (Real.rpow_pos_of_pos (M.modVal_pos g) _).le
  have h2 : 0 ≤ M.modVal g ^ (2 * α) := (Real.rpow_pos_of_pos (M.modVal_pos g) _).le
  exact max_le (le_add_of_nonneg_right h2) (le_add_of_nonneg_left h1)

/-- Upper comparison: `w_{I,s}^{sm}(g) ≤ 2 * w_{I,s}(g)`. -/
theorem hardySobolevSmoothWeight_le_two_mul (α s : ℝ) (g : G) :
    M.hardySobolevSmoothWeight α s g ≤ 2 * M.hardySobolevWeight α s g := by
  rw [hardySobolevSmoothWeight, hardySobolevWeight, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (M.sobolevWeight_nonneg s g)
  linarith [le_max_left (M.modVal g ^ (-2 * α)) (M.modVal g ^ (2 * α)),
    le_max_right (M.modVal g ^ (-2 * α)) (M.modVal g ^ (2 * α))]

/-- Monotonicity of `hardySobolevWeight` in `0 ≤ α₁ ≤ α₂` and `s₁ ≤ s₂`. -/
theorem hardySobolevWeight_mono {α₁ α₂ s₁ s₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂)
    (hs : s₁ ≤ s₂) (g : G) :
    M.hardySobolevWeight α₁ s₁ g ≤ M.hardySobolevWeight α₂ s₂ g := by
  rw [hardySobolevWeight, hardySobolevWeight,
    M.max_modVal_rpow_eq_exp_abs hα₁ g, M.max_modVal_rpow_eq_exp_abs (hα₁.trans hα) g]
  exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (M.logMod g)]))
    (M.sobolevWeight_mono hs g) (M.sobolevWeight_nonneg s₁ g) (Real.exp_pos _).le

/-- Exponential bound `|g|_G ^ (2σ) ≤ max (|g|_G ^ (-2α)) (|g|_G ^ (2α))` whenever `|σ| ≤ α`. -/
theorem modVal_rpow_two_mul_le_max {σ α : ℝ} (hσ : |σ| ≤ α) (g : G) :
    M.modVal g ^ (2 * σ) ≤ max (M.modVal g ^ (-2 * α)) (M.modVal g ^ (2 * α)) := by
  have hα : 0 ≤ α := (abs_nonneg σ).trans hσ
  rw [M.modVal_rpow_eq_exp_mul_logMod, M.max_modVal_rpow_eq_exp_abs hα]
  refine Real.exp_le_exp.mpr ?_
  calc 2 * σ * M.logMod g
      ≤ |2 * σ * M.logMod g| := le_abs_self _
    _ = 2 * |σ| * |M.logMod g| := by rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
    _ ≤ 2 * α * |M.logMod g| := by gcongr

end Weights

/-! ### Sharp integrability threshold on `G` (Lemma 9.1.2.4) and Gaussian witnesses -/

section Integrability

variable [MeasurableSpace G] [BorelSpace G] (M : ModulatedGroup G)

/-- **Lemma 9.1.2.4 (canonical Haar measure):** On an $\mathbb{R}_{>0}$-modulated LCA group $G$
with canonical Haar measure $\mu_G$, the function $g \mapsto (1 + |\log |g|_G|^2)^{-s/2}$ is
integrable if and only if $s > 1$. -/
theorem integrable_inv_sobolevWeight_canonicalHaar_iff {s : ℝ} :
    Integrable (fun g : G ↦ (1 + |M.logMod g| ^ 2) ^ (-s / 2)) M.canonicalHaar ↔ 1 < s := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (1 + |x| ^ 2) ^ (-s / 2))
      (volume : Measure ℝ) := by
    have hc : Continuous (fun x : ℝ ↦ (1 + |x| ^ 2) ^ (-s / 2)) :=
      (continuous_const.add (continuous_abs.pow 2)).rpow_const fun x ↦
        Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))
    exact hc.aestronglyMeasurable
  rw [M.integrable_comp_logMod_iff hmeas]
  exact integrable_one_add_abs_sq_rpow_neg_half_iff

/-- **Lemma 9.1.2.4 (arbitrary Haar measure):** On a second-countable $\mathbb{R}_{>0}$-modulated
LCA group $G$ with any Haar measure $\mu$, the function $g \mapsto (1 + |\log |g|_G|^2)^{-s/2}$
is integrable if and only if $s > 1$. -/
theorem integrable_inv_sobolevWeight_haar_iff [SecondCountableTopology G]
    (μ : Measure G) [μ.IsHaarMeasure] {s : ℝ} :
    Integrable (fun g : G ↦ (1 + |M.logMod g| ^ 2) ^ (-s / 2)) μ ↔ 1 < s := by
  obtain ⟨c, hcpos, hμ⟩ := M.exists_pos_smul_canonicalHaar μ
  rw [hμ, integrable_smul_measure (ENNReal.coe_ne_zero.mpr hcpos.ne') ENNReal.coe_ne_top]
  exact M.integrable_inv_sobolevWeight_canonicalHaar_iff

/-- Reciprocal Sobolev weight `sobolevWeight (-s)` is integrable with respect to `canonicalHaar`
if and only if `1 < s`. -/
theorem integrable_sobolevWeight_neg_iff {s : ℝ} :
    Integrable (M.sobolevWeight (-s)) M.canonicalHaar ↔ 1 < s := by
  have heq : M.sobolevWeight (-s) = fun g : G ↦ (1 + |M.logMod g| ^ 2) ^ (-s / 2) := by
    funext g; simp [sobolevWeight_def, sq_abs]
  rw [heq]
  exact M.integrable_inv_sobolevWeight_canonicalHaar_iff

/-- For `|σ| < α` and any `s : ℝ`, the ratio `|g|_G ^ (2σ) / hardySobolevWeight α s g` is
integrable with respect to `canonicalHaar`. -/
theorem integrable_modVal_rpow_div_hardySobolevWeight {σ α s : ℝ} (hσ : |σ| < α) :
    Integrable (fun g : G ↦ M.modVal g ^ (2 * σ) / M.hardySobolevWeight α s g) M.canonicalHaar := by
  have hα : 0 ≤ α := (abs_nonneg σ).trans hσ.le
  have hgap : 0 < α - |σ| := sub_pos.mpr hσ
  have heq : (fun g : G ↦ M.modVal g ^ (2 * σ) / M.hardySobolevWeight α s g) =
      fun g : G ↦ (fun x : ℝ ↦ Real.exp (2 * σ * x - 2 * α * |x|) * (1 + x ^ 2) ^ (-s / 2))
        (M.logMod g) := by
    funext g
    rw [hardySobolevWeight, M.modVal_rpow_eq_exp_mul_logMod, M.max_modVal_rpow_eq_exp_abs hα,
      sobolevWeight_def, div_eq_mul_inv, mul_inv, ← Real.exp_neg, ← Real.rpow_neg (by positivity),
      ← neg_div]
    calc Real.exp (2 * σ * M.logMod g) *
          (Real.exp (-(2 * α * |M.logMod g|)) * (1 + M.logMod g ^ 2) ^ (-s / 2))
        = (Real.exp (2 * σ * M.logMod g) * Real.exp (-(2 * α * |M.logMod g|))) *
            (1 + M.logMod g ^ 2) ^ (-s / 2) := by ring
      _ = Real.exp (2 * σ * M.logMod g - 2 * α * |M.logMod g|) *
            (1 + M.logMod g ^ 2) ^ (-s / 2) := by rw [← Real.exp_add, sub_eq_add_neg]
  rw [heq]
  have hφ : Integrable (fun x : ℝ ↦ Real.exp (2 * σ * x - 2 * α * |x|) * (1 + x ^ 2) ^ (-s / 2))
      (volume : Measure ℝ) := by
    have hbase : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(2 : ℝ) / 2)) (volume : Measure ℝ) :=
      integrable_one_add_sq_rpow_neg_half_iff.mpr one_lt_two
    let δ : ℝ := α - |σ|
    have hδ : 0 < δ := hgap
    let m : ℕ := Nat.ceil (max (1 - s / 2) 0)
    have hrm : 1 - s / 2 ≤ (m : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    have hdom_const : ∀ x : ℝ,
        Real.exp (-(2 * δ) * |x|) * (1 + x ^ 2) ^ (1 - s / 2) ≤
          (2 : ℝ) ^ m * (Nat.factorial (2 * m) : ℝ) * (δ⁻¹) ^ (2 * m) * Real.exp δ := fun x ↦ by
      have h1 : (1 + x ^ 2) ^ (1 - s / 2) ≤ (1 + x ^ 2) ^ (m : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg x]) hrm
      have h2 : (1 + x ^ 2) ^ (m : ℝ) = (1 + x ^ 2) ^ m := Real.rpow_natCast _ _
      have h3 : (1 + x ^ 2) ^ m ≤ (1 + |x|) ^ (2 * m) := by
        rw [pow_mul]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        have : 0 ≤ 2 * |x| := by positivity
        nlinarith [sq_abs x]
      have h4 : (δ * (1 + |x|)) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ≤
          Real.exp (δ * (1 + |x|)) :=
        Real.pow_div_factorial_le_exp _ (by positivity) (2 * m)
      have h5 : (1 + |x|) ^ (2 * m) ≤
          (Nat.factorial (2 * m) : ℝ) * (δ⁻¹) ^ (2 * m) * Real.exp (δ * (1 + |x|)) := by
        have hmpos : (0 : ℝ) < (Nat.factorial (2 * m) : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        have h4' : (δ * (1 + |x|)) ^ (2 * m) ≤
            (Nat.factorial (2 * m) : ℝ) * Real.exp (δ * (1 + |x|)) := by
          calc (δ * (1 + |x|)) ^ (2 * m)
              ≤ Real.exp (δ * (1 + |x|)) * (Nat.factorial (2 * m) : ℝ) :=
                (div_le_iff₀ hmpos).mp h4
            _ = (Nat.factorial (2 * m) : ℝ) * Real.exp (δ * (1 + |x|)) := mul_comm _ _
        rw [mul_pow] at h4'
        calc (1 + |x|) ^ (2 * m)
            = (δ⁻¹) ^ (2 * m) * (δ ^ (2 * m) * (1 + |x|) ^ (2 * m)) := by
              rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_mul]
          _ ≤ (δ⁻¹) ^ (2 * m) * ((Nat.factorial (2 * m) : ℝ) * Real.exp (δ * (1 + |x|))) :=
              mul_le_mul_of_nonneg_left h4' (by positivity)
          _ = (Nat.factorial (2 * m) : ℝ) * (δ⁻¹) ^ (2 * m) * Real.exp (δ * (1 + |x|)) := by ring
      have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
      calc Real.exp (-(2 * δ) * |x|) * (1 + x ^ 2) ^ (1 - s / 2)
          ≤ Real.exp (-(2 * δ) * |x|) *
              ((Nat.factorial (2 * m) : ℝ) * (δ⁻¹) ^ (2 * m) * Real.exp (δ * (1 + |x|))) := by
            gcongr
            exact h1.trans (h2 ▸ h3.trans h5)
        _ = (Nat.factorial (2 * m) : ℝ) * (δ⁻¹) ^ (2 * m) *
              Real.exp (-(2 * δ) * |x| + δ * (1 + |x|)) := by
            rw [Real.exp_add]; ring
        _ ≤ (Nat.factorial (2 * m) : ℝ) * (δ⁻¹) ^ (2 * m) * Real.exp δ := by
            gcongr
            nlinarith [abs_nonneg x]
        _ ≤ (2 : ℝ) ^ m * ((Nat.factorial (2 * m) : ℝ) * (δ⁻¹) ^ (2 * m) * Real.exp δ) :=
            le_mul_of_one_le_left (by positivity) h2m
        _ = (2 : ℝ) ^ m * (Nat.factorial (2 * m) : ℝ) * (δ⁻¹) ^ (2 * m) * Real.exp δ := by ring
    let C : ℝ := (2 : ℝ) ^ m * (Nat.factorial (2 * m) : ℝ) * (δ⁻¹) ^ (2 * m) * Real.exp δ
    have hcont : Continuous (fun x : ℝ ↦
        Real.exp (2 * σ * x - 2 * α * |x|) * (1 + x ^ 2) ^ (-s / 2)) :=
      (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).sub (continuous_const.mul continuous_abs))).mul
        ((continuous_const.add (continuous_id.pow 2)).rpow_const fun x ↦
          Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))))
    refine (hbase.const_mul C).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp : 2 * σ * x - 2 * α * |x| ≤ -(2 * δ) * |x| := by
      have h1 : σ * x ≤ |σ| * |x| := by
        calc σ * x ≤ |σ * x| := le_abs_self _
          _ = |σ| * |x| := abs_mul σ x
      dsimp only [δ]
      linarith
    have hsplit : (1 + x ^ 2) ^ (-s / 2) =
        (1 + x ^ 2) ^ (1 - s / 2) * (1 + x ^ 2) ^ (-(2 : ℝ) / 2) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    calc Real.exp (2 * σ * x - 2 * α * |x|) * (1 + x ^ 2) ^ (-s / 2)
        ≤ Real.exp (-(2 * δ) * |x|) *
            ((1 + x ^ 2) ^ (1 - s / 2) * (1 + x ^ 2) ^ (-(2 : ℝ) / 2)) := by
          rw [hsplit]; gcongr
      _ = (Real.exp (-(2 * δ) * |x|) * (1 + x ^ 2) ^ (1 - s / 2)) *
            (1 + x ^ 2) ^ (-(2 : ℝ) / 2) := by ring
      _ ≤ C * (1 + x ^ 2) ^ (-(2 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (hdom_const x) (by positivity)
  exact (M.integrable_comp_logMod_iff hφ.aestronglyMeasurable).mpr hφ

/-- Gaussian-in-`log` integrability witness: for every `c > 0`, `α ≥ 0`, and `s : ℝ`, the function
`g ↦ exp (-c * (log |g|_G) ^ 2) * hardySobolevWeight α s g` is integrable on `(G, canonicalHaar)`.
Taking `c = 2` shows `g ↦ exp (-(log |g|_G) ^ 2)` belongs to every Hardy–Sobolev space
`W_{[-α, α]}^{s, 2}(G)`. -/
theorem integrable_exp_neg_sq_mul_hardySobolevWeight {c α : ℝ} (hc : 0 < c) (hα : 0 ≤ α) (s : ℝ) :
    Integrable (fun g : G ↦ Real.exp (-c * (M.logMod g) ^ 2) * M.hardySobolevWeight α s g)
      M.canonicalHaar := by
  have heq : (fun g : G ↦ Real.exp (-c * (M.logMod g) ^ 2) * M.hardySobolevWeight α s g) =
      fun g : G ↦
        (fun x : ℝ ↦ Real.exp (-c * x ^ 2) * Real.exp (2 * α * |x|) * (1 + x ^ 2) ^ (s / 2))
          (M.logMod g) := by
    funext g
    rw [hardySobolevWeight, M.max_modVal_rpow_eq_exp_abs hα, sobolevWeight_def]
    ring
  rw [heq]
  have hφ := integrable_exp_neg_sq_mul_exp_abs_mul_one_add_sq_rpow hc (2 * α) (s / 2)
  exact (M.integrable_comp_logMod_iff hφ.aestronglyMeasurable).mpr hφ

end Integrability

end ModulatedGroup

end HarmonicAnalysis
