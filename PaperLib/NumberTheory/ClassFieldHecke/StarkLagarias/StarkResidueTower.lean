module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.ArtinBridge
public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.SiegelLowerBound
public import PaperLib.NumberTheory.ClassFieldHecke.SiegelLowerBound
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber

import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
import PaperLib.NumberTheory.ClassFieldHecke.SiegelQuadratic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Factorization.Induction
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Order
import TauCeti.NumberTheory.EffectiveBounds.Regulator
import TauCeti.NumberTheory.EffectiveBounds.WorkedExamples
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Units

/-!
# Hecke–Dedekind Analytic Envelopes and Quadratic Subfield Zero-Gap Tower Scaling

This module establishes the analytic bridge between trivial primitive Hecke `L`-functions and
continued Dedekind zeta functions on `{s : ℂ | 0 < s.re}`, proves explicit constant-free disk and
residue bounds together with the logarithmic class-number–regulator equivalence, and derives Stark's
quadratic subfield discriminant root-scaling and effective real-zero gap bounds (Stark 1974, §2–3)
under standard Lean axioms:

1. **Analytic Hecke–Dedekind bridge and explicit disk/residue envelopes**
   (`\label{subsec:srt-bridge}`):
   - Identity on `{s : ℂ | 0 < s.re}` between `heckeLReg1 K` and `dedekindZetaMulSubOne K`, hence
     between `heckeL 1` and `dedekindZetaCont K` away from `s = 1`, and equivalence between
     `heckeZeroMult (1 : PrimitiveRayClassCharacter K) s ≠ 0` and `dedekindZetaCont K s = 0`.
   - Constant-free disk bound `‖dedekindZetaMulSubOne K s‖ ≤ (58 * exp 300)^[K : ℚ] * |d_K|²` on
     `closedBall (2 : ℂ) (3 / 2)`, explicit Siegel–Lang lower envelopes, and explicit residue upper
     bound `dedekindZeta_residue L ≤ 2 * |d_L|^(α / 2) * (2 / α)^[L : ℚ]` via Bohr–Mollerup
     convexity.
2. **Logarithmic class-number–regulator ratio and sharp torsion-unit bounds**
   (`\label{subsec:srt-class-reg}`):
   - Definition of `starkBrauerClassRegRatio K = log(h_K * R_K) / log √|d_K|`, sharp torsion
     bounds `2 ≤ w_K ≤ 2 * [K : ℚ]²` via prime-power coprime induction, class-number-formula
     decomposition, sequence equivalence with `log κ_K / log |d_K| → 0`, and evaluations on `ℚ`,
     `ℚ(i)`, and `ℚ(√-5)`.
3. **Effective quadratic zero-gap bounds and subfield tower scaling**
   (`\label{subsec:srt-quad-gap}`):
   - Effective Dirichlet lower bounds `1 / √|d_F| ≤ κ_F` (imaginary quadratic) and
     `(1 / 7000) / √|d_F| ≤ κ_F` (arbitrary quadratic, via the bounded-house unit height gap).
   - Both Deuring–Heilbronn exponential (`exp(-420000175 * log |d_K|) ≤ 1 - β` for `[K : ℚ] > 1`)
     and polynomial Hecke–Dirichlet (`1 / (224000 * √|d_F| * (1 + log |d_F|)²) ≤ 1 - β` and
     `1 / (5600000 * |d_F|) ≤ 1 - β` for `[F : ℚ] = 2`) effective lower bounds on `1 - β`.
   - Subfield discriminant root-scaling `|d_E| ≤ |d_L|^([E : ℚ] / [L : ℚ])`, degree-scaled zero-gap
     bounds `(1 / 5600000) * |d_L|^(-2 / [L : ℚ]) ≤ 1 - β` and
     `exp(-840000350 * log |d_L| / [L : ℚ]) ≤ 1 - β`, and strict scaling gain witnesses.

## References

* H. M. Stark, *Some effective cases of the Brauer–Siegel theorem*, Invent. Math. 23 (1974),
  135–152, §2–3.
* S. Lang, *Algebraic Number Theory*, Chapter XVI.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric NumberField NumberField.BrauerSiegel NumberField.Hecke
open NumberField.InfinitePlace Polynomial Set TauCeti TauCeti.GlobalNumberFields
open TauCeti.LFunctions
open scoped NumberField Real Topology

namespace NumberField.StarkLagarias

/-! ### Part 1: Hecke–Dedekind Analytic Bridge and Explicit Envelopes -/

private lemma exp_one_gt_27_div_10 : (27 / 10 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma exp_one_le_three : Real.exp 1 ≤ 3 :=
  Real.exp_one_lt_d9.le.trans (by norm_num)

private lemma nat_le_exp_of_pow {n m : ℕ} (h : (n : ℝ) ≤ (27 / 10 : ℝ) ^ m) :
    (n : ℝ) ≤ Real.exp (m : ℝ) := by
  calc (n : ℝ) ≤ (27 / 10 : ℝ) ^ m := h
    _ ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) exp_one_gt_27_div_10.le m
    _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

private lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  intro h0
  rw [h0] at hz
  simp at hz

/-- On the open right half-plane `{s : ℂ | 0 < s.re}`, the pole-cleared trivial Hecke function
`heckeLReg1 K` agrees identically with `dedekindZetaMulSubOne K`. -/
theorem starkBrauer_heckeLReg1_eq_dedekindZetaMulSubOne (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 0 < s.re) :
    heckeLReg1 K s = dedekindZetaMulSubOne K s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hL_diff : DifferentiableOn ℂ (heckeLReg1 K) {z : ℂ | 0 < z.re} := fun z hz ↦
    (differentiableAt_heckeLReg1 (ne_zero_of_re_pos hz)).differentiableWithinAt
  have hL_an : AnalyticOnNhd ℂ (heckeLReg1 K) {z : ℂ | 0 < z.re} := hL_diff.analyticOnNhd hopen
  have hR_an : AnalyticOnNhd ℂ (dedekindZetaMulSubOne K) {z : ℂ | 0 < z.re} :=
    analyticOnNhd_dedekindZetaMulSubOne
  have hagree : heckeLReg1 K =ᶠ[𝓝 (2 : ℂ)] dedekindZetaMulSubOne K := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz0 : z ≠ 0 := ne_zero_of_re_pos (zero_lt_one.trans hz)
    have hz1 : z ≠ 1 := by
      intro h1
      rw [h1] at hz
      norm_num at hz
    rw [heckeLReg1_eq_sub_one_mul_heckeL hz0 hz1, heckeL_eq_heckeLSeries _ hz, heckeLSeries_one,
      dedekindZetaMulSubOne_eq_mul hz0 hz1, dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz]
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an
    (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hagree hs

/-- On `{s : ℂ | 0 < s.re ∧ s ≠ 1}`, the trivial Hecke `L`-function `heckeL 1` agrees with
`dedekindZetaCont K`. -/
theorem starkBrauer_heckeL_one_eq_dedekindZetaCont (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    heckeL (1 : PrimitiveRayClassCharacter K) s = dedekindZetaCont K s := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos hs
  have hmul := starkBrauer_heckeLReg1_eq_dedekindZetaMulSubOne K hs
  rw [heckeLReg1_eq_sub_one_mul_heckeL hs0 hs1, dedekindZetaMulSubOne_eq_mul hs0 hs1] at hmul
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs1) hmul

/-- On `{s : ℂ | 0 < s.re ∧ s ≠ 1}`, the nontrivial Hecke zero multiplicity `heckeZeroMult 1 s`
is nonzero if and only if `dedekindZetaCont K s = 0`. -/
theorem starkBrauer_heckeZeroMult_one_ne_zero_iff_dedekindZetaCont
    (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    heckeZeroMult (1 : PrimitiveRayClassCharacter K) s ≠ 0 ↔ dedekindZetaCont K s = 0 := by
  rw [heckeZeroMult_ne_zero_iff]
  have hs0 : s ≠ 0 := ne_zero_of_re_pos hs
  have hD_ne : (analyticConductor (1 : PrimitiveRayClassCharacter K) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (analyticConductor_pos _).ne'
  have hDpow_ne :
      (analyticConductor (1 : PrimitiveRayClassCharacter K) : ℂ) ^ (-(s / 2)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ hD_ne h.1
  have hΓ_ne : (heckeGammaFactor (1 : PrimitiveRayClassCharacter K) s)⁻¹ ≠ 0 :=
    inv_ne_zero (heckeGammaFactor_ne_zero_of_re_pos _ hs)
  have hreg := starkBrauer_heckeLReg1_eq_dedekindZetaMulSubOne K hs
  rw [heckeLReg1_def, dedekindZetaMulSubOne_eq_mul hs0 hs1] at hreg
  constructor
  · intro hξ
    rw [hξ, zero_div, zero_mul, zero_mul] at hreg
    exact (mul_eq_zero.mp hreg.symm).resolve_left (sub_ne_zero.mpr hs1)
  · intro hζ
    rw [hζ, mul_zero] at hreg
    have h1 := (mul_eq_zero.mp hreg).resolve_right hΓ_ne
    have h2 := (mul_eq_zero.mp h1).resolve_right hDpow_ne
    exact (div_eq_zero_iff.mp h2).resolve_right hs0

/-- For any real `β ∈ (0, 1)`, `dedekindZetaCont K β = 0` is equivalent to
`heckeZeroMult (1 : PrimitiveRayClassCharacter K) β ≠ 0`. -/
theorem starkBrauer_real_zero_iff_heckeZeroMult (K : Type*) [Field K] [NumberField K]
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    dedekindZetaCont K (β : ℂ) = 0 ↔
      heckeZeroMult (1 : PrimitiveRayClassCharacter K) (β : ℂ) ≠ 0 := by
  have hs : 0 < (β : ℂ).re := by simpa using hβ₀
  have hs1 : (β : ℂ) ≠ 1 := by exact_mod_cast hβ₁.ne
  exact (starkBrauer_heckeZeroMult_one_ne_zero_iff_dedekindZetaCont K hs hs1).symm

private lemma norm_inv_Gammaℝ_le_exp_135 {s : ℂ} (hs : s ∈ closedBall (2 : ℂ) (3 / 2)) :
    ‖(Gammaℝ s)⁻¹‖ ≤ Real.exp 135 := by
  have hs2 : ‖s - 2‖ ≤ 3 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hs
  have hs_norm : ‖s‖ ≤ 7 / 2 := by
    calc ‖s‖ = ‖(s - 2) + 2‖ := by ring_nf
      _ ≤ ‖s - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 / 2 + 2 := by
          have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          linarith
      _ = 7 / 2 := by norm_num
  have hlog_le : Real.log (2 + ‖s‖) ≤ 2 := by
    have hlt : 2 + ‖s‖ ≤ Real.exp 2 := by
      have he : (27 / 10 : ℝ) ^ (2 : ℕ) < Real.exp 2 := by
        have hmul : (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 := by norm_num
        rw [hmul, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ exp_one_gt_27_div_10 (by norm_num) (by norm_num)
      norm_num at he
      linarith
    exact (Real.log_le_log (by positivity) hlt).trans_eq (Real.log_exp 2)
  have hexp_le : 15 * (1 + ‖s‖) * Real.log (2 + ‖s‖) ≤ 135 := by
    have h0 : 0 ≤ Real.log (2 + ‖s‖) := Real.log_nonneg (by linarith [norm_nonneg s])
    nlinarith
  exact (Complex.norm_inv_Gammaℝ_le_exp_mul_log s).trans (Real.exp_le_exp.mpr hexp_le)

private lemma norm_inv_Gammaℂ_le_exp_300 {s : ℂ} (hs : s ∈ closedBall (2 : ℂ) (3 / 2)) :
    ‖(Gammaℂ s)⁻¹‖ ≤ Real.exp 300 := by
  have hs2 : ‖s - 2‖ ≤ 3 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hs
  have hs_norm : ‖s‖ ≤ 7 / 2 := by
    calc ‖s‖ = ‖(s - 2) + 2‖ := by ring_nf
      _ ≤ ‖s - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 / 2 + 2 := by
          have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          linarith
      _ = 7 / 2 := by norm_num
  have hs1_norm : ‖s + 1‖ ≤ 9 / 2 := by
    calc ‖s + 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 7 / 2 + 1 := by simp [hs_norm]
      _ = 9 / 2 := by norm_num
  have hlog1_le : Real.log (2 + ‖s + 1‖) ≤ 2 := by
    have hlt : 2 + ‖s + 1‖ ≤ Real.exp 2 := by
      have he : (27 / 10 : ℝ) ^ (2 : ℕ) < Real.exp 2 := by
        have hmul : (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 := by norm_num
        rw [hmul, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ exp_one_gt_27_div_10 (by norm_num) (by norm_num)
      norm_num at he
      linarith
    exact (Real.log_le_log (by positivity) hlt).trans_eq (Real.log_exp 2)
  have hG1 : ‖(Gammaℝ (s + 1))⁻¹‖ ≤ Real.exp 165 := by
    have hexp_le : 15 * (1 + ‖s + 1‖) * Real.log (2 + ‖s + 1‖) ≤ 165 := by
      have h0 : 0 ≤ Real.log (2 + ‖s + 1‖) :=
        Real.log_nonneg (by linarith [norm_nonneg (s + 1)])
      nlinarith
    exact (Complex.norm_inv_Gammaℝ_le_exp_mul_log (s + 1)).trans (Real.exp_le_exp.mpr hexp_le)
  have hG0 : ‖(Gammaℝ s)⁻¹‖ ≤ Real.exp 135 := norm_inv_Gammaℝ_le_exp_135 hs
  rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv, norm_mul]
  calc ‖(Gammaℝ s)⁻¹‖ * ‖(Gammaℝ (s + 1))⁻¹‖
      ≤ Real.exp 135 * Real.exp 165 := mul_le_mul hG0 hG1 (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp 300 := by
        rw [← Real.exp_add]
        norm_num

private lemma completedDedekindZeta_real_formula (K : Type*) [Field K] [NumberField K]
    {σ : ℝ} (hσ : 1 < σ) :
    (completedDedekindZeta K (σ : ℂ)).re =
      ((discr K).natAbs : ℝ) ^ (σ / 2) *
        (Real.pi ^ (-σ / 2) * Real.Gamma (σ / 2)) ^ nrRealPlaces K *
        (2 * (2 * Real.pi) ^ (-σ) * Real.Gamma σ) ^ nrComplexPlaces K *
        (dedekindZeta K (σ : ℂ)).re := by
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hζ := dedekindZeta_real_ge_one (K := K) hσ
  have hζeq : dedekindZeta K (σ : ℂ) = (((dedekindZeta K (σ : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [hζ.1])
  have hDpow : (((discr K).natAbs : ℝ) : ℂ) ^ ((σ : ℂ) / 2) =
      ((((discr K).natAbs : ℝ) ^ (σ / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hD_pos.le]
    push_cast
    rfl
  have hGR : Gammaℝ (σ : ℂ) = ((Real.pi ^ (-σ / 2) * Real.Gamma (σ / 2) : ℝ) : ℂ) := by
    rw [Gammaℝ_def, Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le,
      ← Complex.Gamma_ofReal]
    congr 2
    · push_cast
      ring
    · push_cast
      ring
  have hGC : Gammaℂ (σ : ℂ) = ((2 * (2 * Real.pi) ^ (-σ) * Real.Gamma σ : ℝ) : ℂ) := by
    rw [Gammaℂ_def, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [completedDedekindZeta_eq_of_one_lt_re hs, hDpow, hGR, hGC, hζeq]
  norm_cast

private lemma completedDedekindZeta_four_le_explicit (K : Type*) [Field K] [NumberField K] :
    (completedDedekindZeta K (4 : ℂ)).re ≤
      ((discr K).natAbs : ℝ) ^ 2 * (2 : ℝ) ^ Module.finrank ℚ K := by
  have h4 : (1 : ℝ) < 4 := by norm_num
  have hreal := completedDedekindZeta_real_formula K h4
  have h4eq : ((4 : ℝ) : ℂ) = (4 : ℂ) := by norm_num
  rw [h4eq] at hreal
  rw [hreal]
  have hD2 : ((discr K).natAbs : ℝ) ^ ((4 : ℝ) / 2) = ((discr K).natAbs : ℝ) ^ 2 := by norm_num
  have hGR : Real.pi ^ (-(4 : ℝ) / 2) * Real.Gamma ((4 : ℝ) / 2) ≤ 1 := by
    have hG2 : Real.Gamma ((4 : ℝ) / 2) = 1 := by norm_num
    have hneg2 : -(4 : ℝ) / 2 = -2 := by norm_num
    rw [hG2, mul_one, hneg2]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  have hGC : 2 * (2 * Real.pi) ^ (-(4 : ℝ)) * Real.Gamma 4 ≤ 1 := by
    have hG4 : Real.Gamma (4 : ℝ) = 6 := by
      have h4_succ : (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 := by norm_num
      rw [h4_succ, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have hpi : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hpow : (2 * Real.pi) ^ (-(4 : ℝ)) = ((2 * Real.pi) ^ (4 : ℕ))⁻¹ := by
      rw [Real.rpow_neg (by positivity)]
      norm_cast
    rw [hG4, hpow]
    have h12 : (12 : ℝ) ≤ (2 * Real.pi) ^ (4 : ℕ) := by
      have h6 : (6 : ℝ) ^ (4 : ℕ) ≤ (2 * Real.pi) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hpi.le 4
      norm_num at h6
      linarith
    have halg : 2 * ((2 * Real.pi) ^ (4 : ℕ))⁻¹ * 6 = 12 / (2 * Real.pi) ^ (4 : ℕ) := by ring
    rw [halg]
    exact (div_le_one (by positivity)).mpr h12
  have hGR0 : 0 ≤ Real.pi ^ (-(4 : ℝ) / 2) * Real.Gamma ((4 : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (by norm_num)).le
  have hGC0 : 0 ≤ 2 * (2 * Real.pi) ^ (-(4 : ℝ)) * Real.Gamma 4 :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
      (Real.Gamma_pos_of_pos (by norm_num)).le
  have hζ4 : (dedekindZeta K ((4 : ℝ) : ℂ)).re ≤ (2 : ℝ) ^ Module.finrank ℚ K := by
    calc (dedekindZeta K ((4 : ℝ) : ℂ)).re
        ≤ (riemannZeta ((4 : ℝ) : ℂ)).re ^ Module.finrank ℚ K :=
          dedekindZeta_real_le_riemannZeta_pow h4
      _ ≤ (4 / 3 : ℝ) ^ Module.finrank ℚ K := by
          have h := riemannZeta_real_le (α := 3) (by norm_num)
          norm_num at h
          exact pow_le_pow_left₀ (riemannZeta_real_pos h4).2.le (by simpa using h) _
      _ ≤ (2 : ℝ) ^ Module.finrank ℚ K := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hζ0 : 0 ≤ (dedekindZeta K ((4 : ℝ) : ℂ)).re :=
    le_trans zero_le_one (dedekindZeta_real_ge_one (K := K) h4).2
  rw [hD2]
  calc ((discr K).natAbs : ℝ) ^ 2 *
          (Real.pi ^ (-(4 : ℝ) / 2) * Real.Gamma ((4 : ℝ) / 2)) ^ nrRealPlaces K *
          (2 * (2 * Real.pi) ^ (-(4 : ℝ)) * Real.Gamma 4) ^ nrComplexPlaces K *
          (dedekindZeta K ((4 : ℝ) : ℂ)).re
      ≤ ((discr K).natAbs : ℝ) ^ 2 * 1 ^ nrRealPlaces K * 1 ^ nrComplexPlaces K *
          (2 : ℝ) ^ Module.finrank ℚ K := by
        have h1 := pow_le_pow_left₀ hGR0 hGR (nrRealPlaces K)
        have h2 := pow_le_pow_left₀ hGC0 hGC (nrComplexPlaces K)
        gcongr
    _ = ((discr K).natAbs : ℝ) ^ 2 * (2 : ℝ) ^ Module.finrank ℚ K := by simp

/-- **Explicit constant-free disk bound for `(s - 1) ζ_K(s)`**: for every number field `K` and
every `s ∈ closedBall (2 : ℂ) (3 / 2)`,
`‖dedekindZetaMulSubOne K s‖ ≤ (58 * exp 300)^[K : ℚ] * |d_K|²`. -/
theorem starkBrauer_norm_dedekindZetaMulSubOne_le_explicit
    (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : s ∈ closedBall (2 : ℂ) (3 / 2)) :
    ‖dedekindZetaMulSubOne K s‖ ≤
      (58 * Real.exp 300) ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2 := by
  have hs2 : ‖s - 2‖ ≤ 3 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hs
  have hs_lo : (1 / 2 : ℝ) ≤ s.re := by
    have habs : |2 - s.re| ≤ 3 / 2 := by
      calc |2 - s.re| = |(s - 2).re| := by
            rw [Complex.sub_re, Complex.re_ofNat]
            exact abs_sub_comm _ _
        _ ≤ ‖s - 2‖ := Complex.abs_re_le_norm _
        _ ≤ 3 / 2 := hs2
    linarith [(abs_le.mp habs).2]
  have hs_hi : s.re ≤ 7 / 2 := by
    have habs : |s.re - 2| ≤ 3 / 2 :=
      (by simp : |s.re - 2| = |(s - 2).re|).trans_le ((Complex.abs_re_le_norm _).trans hs2)
    linarith [(abs_le.mp habs).2]
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hD_ge1 : (1 : ℝ) ≤ ((discr K).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
  have hΛ4_eq : (completedDedekindZeta K (4 : ℂ)).re =
      (completedDedekindZeta₀ K (4 : ℂ)).re + (2 * zetaKernelConst K) / 12 := by
    have h := congrArg Complex.re (completedDedekindZeta_eq_add_poles (K := K) (4 : ℂ))
    have hdiv1 : ((2 * (zetaKernelConst K : ℂ)) / (4 : ℂ)).re = 2 * zetaKernelConst K / 4 := by
      have hc : (2 * (zetaKernelConst K : ℂ)) / (4 : ℂ) =
          (((2 * zetaKernelConst K / 4 : ℝ) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hc, Complex.ofReal_re]
    have hdiv2 : ((2 * (zetaKernelConst K : ℂ)) / ((4 : ℂ) - 1)).re =
        2 * zetaKernelConst K / 3 := by
      have hsub : (4 : ℂ) - 1 = ((3 : ℝ) : ℂ) := by norm_num
      have hc : (2 * (zetaKernelConst K : ℂ)) / ((4 : ℂ) - 1) =
          (((2 * zetaKernelConst K / 3 : ℝ) : ℝ) : ℂ) := by
        rw [hsub]
        push_cast
        rfl
      rw [hc, Complex.ofReal_re]
    rw [Complex.add_re, Complex.sub_re, hdiv1, hdiv2] at h
    linarith
  have hΛ0_4_nonneg : 0 ≤ (completedDedekindZeta₀ K (4 : ℂ)).re := by
    have h := (completedDedekindZeta₀_real_nonneg (K := K) 4).2
    norm_num at h
    exact h
  have hc_pos : 0 < zetaKernelConst K := zetaKernelConst_pos (K := K)
  have hsm1 : ‖s - 1‖ ≤ 5 / 2 := by
    calc ‖s - 1‖ = ‖(s - 2) + 1‖ := by ring_nf
      _ ≤ ‖s - 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 / 2 + 1 := by simp [hs2]
      _ = 5 / 2 := by norm_num
  have hs_norm : (1 / 2 : ℝ) ≤ ‖s‖ :=
    hs_lo.trans ((le_abs_self s.re).trans (Complex.abs_re_le_norm s))
  have hΛ0_s : ‖completedDedekindZeta₀ K s‖ ≤ 2 * (completedDedekindZeta₀ K 4).re :=
    norm_completedDedekindZeta₀_le (by linarith) (by linarith)
  have hbrack : ‖(s - 1) * completedDedekindZeta₀ K s + (2 * zetaKernelConst K : ℂ) / s‖ ≤
      29 * (completedDedekindZeta K (4 : ℂ)).re := by
    have hterm1 : ‖(s - 1) * completedDedekindZeta₀ K s‖ ≤
        5 * (completedDedekindZeta K (4 : ℂ)).re := by
      rw [norm_mul]
      calc ‖s - 1‖ * ‖completedDedekindZeta₀ K s‖
          ≤ (5 / 2) * (2 * (completedDedekindZeta₀ K 4).re) :=
            mul_le_mul hsm1 hΛ0_s (norm_nonneg _) (by norm_num)
        _ = 5 * (completedDedekindZeta₀ K 4).re := by ring
        _ ≤ 5 * (completedDedekindZeta K 4).re := by linarith
    have hterm2 : ‖(2 * zetaKernelConst K : ℂ) / s‖ ≤
        24 * (completedDedekindZeta K (4 : ℂ)).re := by
      have hcast : (2 * (zetaKernelConst K : ℂ)) =
          (((2 * zetaKernelConst K : ℝ) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [norm_div, hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      calc 2 * zetaKernelConst K / ‖s‖
          ≤ 2 * zetaKernelConst K / (1 / 2) :=
            div_le_div_of_nonneg_left (by linarith) (by norm_num) hs_norm
        _ = 4 * zetaKernelConst K := by ring
        _ ≤ 24 * (completedDedekindZeta K 4).re := by linarith
    exact (norm_add_le _ _).trans (by linarith)
  have hDpow : ‖(((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hD_pos]
    have hre : (-s / 2).re ≤ 0 := by
      rw [Complex.div_ofNat_re, Complex.neg_re]
      linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos hD_ge1 hre
  have hR_le : ‖(Gammaℝ s)⁻¹‖ ≤ Real.exp 300 :=
    (norm_inv_Gammaℝ_le_exp_135 hs).trans (Real.exp_le_exp.mpr (by norm_num))
  have hC_le : ‖(Gammaℂ s)⁻¹‖ ≤ Real.exp 300 := norm_inv_Gammaℂ_le_exp_300 hs
  have hrank : nrRealPlaces K + nrComplexPlaces K ≤ Module.finrank ℚ K := by
    have h := card_add_two_mul_card_eq_rank K
    omega
  have h29_pow : (29 : ℝ) ≤ (29 : ℝ) ^ Module.finrank ℚ K := by
    conv_lhs => rw [← pow_one (29 : ℝ)]
    exact pow_le_pow_right₀ (by norm_num) Module.finrank_pos
  have hM_ge1 : (1 : ℝ) ≤ Real.exp 300 := Real.one_le_exp (by norm_num)
  rw [dedekindZetaMulSubOne_def, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖(((discr K).natAbs : ℝ) : ℂ) ^ (-s / 2)‖ *
          ‖(Gammaℝ s)⁻¹‖ ^ nrRealPlaces K * ‖(Gammaℂ s)⁻¹‖ ^ nrComplexPlaces K *
          ‖(s - 1) * completedDedekindZeta₀ K s + (2 * zetaKernelConst K : ℂ) / s‖
      ≤ 1 * (Real.exp 300) ^ nrRealPlaces K * (Real.exp 300) ^ nrComplexPlaces K *
          (29 * (((discr K).natAbs : ℝ) ^ 2 * (2 : ℝ) ^ Module.finrank ℚ K)) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hR_le (nrRealPlaces K)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) hC_le (nrComplexPlaces K)
        have h3 : ‖(s - 1) * completedDedekindZeta₀ K s + (2 * zetaKernelConst K : ℂ) / s‖ ≤
            29 * (((discr K).natAbs : ℝ) ^ 2 * (2 : ℝ) ^ Module.finrank ℚ K) :=
          hbrack.trans (by linarith [completedDedekindZeta_four_le_explicit K])
        gcongr
    _ = (Real.exp 300) ^ (nrRealPlaces K + nrComplexPlaces K) * 29 *
          (2 : ℝ) ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2 := by
        rw [pow_add]
        ring
    _ ≤ (Real.exp 300) ^ Module.finrank ℚ K * (29 : ℝ) ^ Module.finrank ℚ K *
          (2 : ℝ) ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2 := by
        have hMpow := pow_le_pow_right₀ hM_ge1 hrank
        gcongr
    _ = (58 * Real.exp 300) ^ Module.finrank ℚ K * ((discr K).natAbs : ℝ) ^ 2 := by
        rw [← mul_pow, ← mul_pow]
        congr 2
        ring

/-- **Explicit power-form Siegel–Lang residue lower bound**: for every number field `L` and real
`β ∈ [3 / 4, 1)` with `(dedekindZetaCont L β).re ≤ 0`,
`((1 - β) / (2 * e)) * (48 * (58 * exp 300)^[L : ℚ] * |d_L|²)^(-6 * (1 - β)) ≤ κ_L`. -/
theorem starkBrauer_siegel_lang_rpow_lower (L : Type*) [Field L] [NumberField L]
    {β : ℝ} (hβ_lo : 3 / 4 ≤ β) (hβ_hi : β < 1)
    (hζβ : (dedekindZetaCont L (β : ℂ)).re ≤ 0) :
    ((1 - β) / (2 * Real.exp 1)) *
        (48 * ((58 * Real.exp 300) ^ Module.finrank ℚ L * ((discr L).natAbs : ℝ) ^ 2)) ^
          (-6 * (1 - β)) ≤
      dedekindZeta_residue L := by
  have hD_ge1 : (1 : ℝ) ≤ ((discr L).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero L)
  have hC_ge1 : (1 : ℝ) ≤ 58 * Real.exp 300 := by
    linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 300)]
  have hB1 : 1 ≤ (58 * Real.exp 300) ^ Module.finrank ℚ L * ((discr L).natAbs : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC_ge1) (one_le_pow₀ hD_ge1)
  exact siegel_lang_residue_lower_bound_of_bound hB1
    (fun _ hs ↦ starkBrauer_norm_dedekindZetaMulSubOne_le_explicit L hs) hβ_lo hβ_hi hζβ

/-- **Explicit exponential Siegel–Lang residue lower envelope**: for every number field `L` and
real `β ∈ [3 / 4, 1)` with `(dedekindZetaCont L β).re ≤ 0`,
`((1 - β) / (2 * e)) * exp(-6 * (1 - β) * (309 * [L : ℚ] + 2 * log |d_L|)) ≤ κ_L`. -/
theorem starkBrauer_siegel_lang_exp_lower (L : Type*) [Field L] [NumberField L]
    {β : ℝ} (hβ_lo : 3 / 4 ≤ β) (hβ_hi : β < 1)
    (hζβ : (dedekindZetaCont L (β : ℂ)).re ≤ 0) :
    ((1 - β) / (2 * Real.exp 1)) *
        Real.exp (-6 * (1 - β) *
          (309 * (Module.finrank ℚ L : ℝ) + 2 * Real.log ((discr L).natAbs : ℝ))) ≤
      dedekindZeta_residue L := by
  have hSL := starkBrauer_siegel_lang_rpow_lower L hβ_lo hβ_hi hζβ
  set n : ℕ := Module.finrank ℚ L
  set D : ℝ := ((discr L).natAbs : ℝ)
  have hn_pos : 1 ≤ n := Module.finrank_pos
  have hD_pos : 0 < D := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero L))
  have h48 : (48 : ℝ) ≤ (Real.exp 4) ^ n := by
    have h48_e4 : (48 : ℝ) ≤ Real.exp 4 := by
      simpa using nat_le_exp_of_pow (n := 48) (m := 4) (by norm_num)
    have hpow : (Real.exp 4) ^ (1 : ℕ) ≤ (Real.exp 4) ^ n :=
      pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) hn_pos
    rw [pow_one] at hpow
    exact h48_e4.trans hpow
  have h58 : 58 * Real.exp 300 ≤ Real.exp 305 := by
    have h5 : (58 : ℝ) ≤ Real.exp 5 := by
      simpa using nat_le_exp_of_pow (n := 58) (m := 5) (by norm_num)
    calc 58 * Real.exp 300
        ≤ Real.exp 5 * Real.exp 300 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = Real.exp 305 := by
          rw [← Real.exp_add]
          norm_num
  have hbase_le :
      48 * ((58 * Real.exp 300) ^ n * D ^ 2) ≤ Real.exp (309 * (n : ℝ) + 2 * Real.log D) := by
    have hD2 : D ^ 2 = Real.exp (2 * Real.log D) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hD_pos]
      norm_cast
    calc 48 * ((58 * Real.exp 300) ^ n * D ^ 2)
        ≤ (Real.exp 4) ^ n * ((Real.exp 305) ^ n * D ^ 2) := by gcongr
      _ = Real.exp ((n : ℝ) * 4) * (Real.exp ((n : ℝ) * 305) * Real.exp (2 * Real.log D)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hD2]
      _ = Real.exp (309 * (n : ℝ) + 2 * Real.log D) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  have hrpow :
      (Real.exp (309 * (n : ℝ) + 2 * Real.log D)) ^ (-6 * (1 - β)) ≤
        (48 * ((58 * Real.exp 300) ^ n * D ^ 2)) ^ (-6 * (1 - β)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le (by linarith)
  have hexp_eq :
      (Real.exp (309 * (n : ℝ) + 2 * Real.log D)) ^ (-6 * (1 - β)) =
        Real.exp (-6 * (1 - β) * (309 * (n : ℝ) + 2 * Real.log D)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [← hexp_eq]
  exact (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans hSL

private lemma gamma_real_factor_le_one {σ : ℝ} (hσ₁ : 1 ≤ σ) (hσ₂ : σ ≤ 2) :
    Real.pi ^ (-σ / 2) * Real.Gamma (σ / 2) ≤ 1 := by
  have hconv := Real.convexOn_Gamma.2 (by norm_num : (1 / 2 : ℝ) ∈ Ioi (0 : ℝ))
    (by norm_num : (1 : ℝ) ∈ Ioi (0 : ℝ)) (by linarith : 0 ≤ 2 - σ) (by linarith : 0 ≤ σ - 1)
    (by ring : (2 - σ) + (σ - 1) = 1)
  have hcomb : (2 - σ) • (1 / 2 : ℝ) + (σ - 1) • (1 : ℝ) = σ / 2 := by
    simp only [smul_eq_mul]
    ring
  rw [hcomb, Real.Gamma_one_half_eq, Real.Gamma_one] at hconv
  simp only [smul_eq_mul, mul_one] at hconv
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
    rw [Real.le_sqrt zero_le_one Real.pi_pos.le]
    linarith [Real.two_le_pi]
  have hGamma_le : Real.Gamma (σ / 2) ≤ Real.sqrt Real.pi := by nlinarith
  have hpi_le : Real.pi ^ (-σ / 2) ≤ Real.pi ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith)
  calc Real.pi ^ (-σ / 2) * Real.Gamma (σ / 2)
      ≤ Real.pi ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi :=
        mul_le_mul hpi_le hGamma_le (Real.Gamma_pos_of_pos (by linarith)).le (by positivity)
    _ = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos, neg_add_cancel, Real.rpow_zero]

private lemma gamma_complex_factor_le_one {σ : ℝ} (hσ₁ : 1 ≤ σ) (hσ₂ : σ ≤ 2) :
    Real.pi * (2 * (2 * Real.pi) ^ (-σ) * Real.Gamma σ) ≤ 1 := by
  have hconv := Real.convexOn_Gamma.2 (by norm_num : (1 : ℝ) ∈ Ioi (0 : ℝ))
    (by norm_num : (2 : ℝ) ∈ Ioi (0 : ℝ)) (by linarith : 0 ≤ 2 - σ) (by linarith : 0 ≤ σ - 1)
    (by ring : (2 - σ) + (σ - 1) = 1)
  have hcomb : (2 - σ) • (1 : ℝ) + (σ - 1) • (2 : ℝ) = σ := by
    simp only [smul_eq_mul]
    ring
  rw [hcomb, Real.Gamma_one, Real.Gamma_two] at hconv
  simp only [smul_eq_mul, mul_one] at hconv
  have hGamma_le1 : Real.Gamma σ ≤ 1 := by linarith
  have hGamma_nn : 0 ≤ Real.Gamma σ := (Real.Gamma_pos_of_pos (by linarith)).le
  have hpow_le : (2 * Real.pi) ^ (-σ) ≤ (2 * Real.pi) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith)
  calc Real.pi * (2 * (2 * Real.pi) ^ (-σ) * Real.Gamma σ)
      ≤ Real.pi * (2 * (2 * Real.pi) ^ (-1 : ℝ) * 1) := by gcongr
    _ = (2 * Real.pi) * (2 * Real.pi)⁻¹ := by
        rw [Real.rpow_neg_one]
        ring
    _ = 1 := mul_inv_cancel₀ (by positivity)

/-- **Explicit unconditional residue upper bound**: for every number field `L` and every
`α ∈ (0, 1]`, `dedekindZeta_residue L ≤ 2 * |d_L|^(α / 2) * (2 / α)^[L : ℚ]`. -/
theorem starkBrauer_dedekindZeta_residue_le_explicit (L : Type*) [Field L] [NumberField L]
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) :
    dedekindZeta_residue L ≤
      2 * ((discr L).natAbs : ℝ) ^ (α / 2) * (2 / α) ^ Module.finrank ℚ L := by
  have hσ : 1 < 1 + α := by linarith
  have hD_pos : (0 : ℝ) < ((discr L).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero L))
  have hpoles : (2 * zetaKernelConst L) / (α * (1 + α)) ≤
      (completedDedekindZeta L ((1 + α : ℝ) : ℂ)).re := by
    have hadd := congrArg Complex.re
      (completedDedekindZeta_eq_add_poles (K := L) ((1 + α : ℝ) : ℂ))
    have h0 := (completedDedekindZeta₀_real_nonneg (K := L) (1 + α)).2
    have hdiv1 : ((2 * (zetaKernelConst L : ℂ)) / ((1 + α : ℝ) : ℂ)).re =
        2 * zetaKernelConst L / (1 + α) := by
      have hc : (2 * (zetaKernelConst L : ℂ)) / ((1 + α : ℝ) : ℂ) =
          (((2 * zetaKernelConst L / (1 + α) : ℝ) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hc, Complex.ofReal_re]
    have hdiv2 : ((2 * (zetaKernelConst L : ℂ)) / (((1 + α : ℝ) : ℂ) - 1)).re =
        2 * zetaKernelConst L / α := by
      have hsub : ((1 + α : ℝ) : ℂ) - 1 = (α : ℂ) := by
        push_cast
        ring
      have hc : (2 * (zetaKernelConst L : ℂ)) / (((1 + α : ℝ) : ℂ) - 1) =
          (((2 * zetaKernelConst L / α : ℝ) : ℝ) : ℂ) := by
        rw [hsub]
        push_cast
        rfl
      rw [hc, Complex.ofReal_re]
    rw [Complex.add_re, Complex.sub_re, hdiv1, hdiv2] at hadd
    have halg : 2 * zetaKernelConst L / (α * (1 + α)) =
        -(2 * zetaKernelConst L / (1 + α)) + 2 * zetaKernelConst L / α := by
      field_simp [hα.ne', (show (1 + α : ℝ) ≠ 0 by linarith)]
      ring
    linarith
  have hres_eq : dedekindZeta_residue L =
      2 * zetaKernelConst L * Real.pi ^ nrComplexPlaces L /
        Real.sqrt ((discr L).natAbs : ℝ) := by
    rw [two_mul_zetaKernelConst_mul_pi_pow]
    field_simp [(Real.sqrt_pos.mpr hD_pos).ne']
  have hGR_pos : 0 ≤ Real.pi ^ (-(1 + α) / 2) * Real.Gamma ((1 + α) / 2) :=
    mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (by linarith)).le
  have hGC_pos : 0 ≤ Real.pi * (2 * (2 * Real.pi) ^ (-(1 + α)) * Real.Gamma (1 + α)) :=
    mul_nonneg Real.pi_pos.le (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (by positivity) _)) (Real.Gamma_pos_of_pos (by linarith)).le)
  have hGR_le : Real.pi ^ (-(1 + α) / 2) * Real.Gamma ((1 + α) / 2) ≤ 1 :=
    gamma_real_factor_le_one (by linarith) (by linarith)
  have hGC_le : Real.pi * (2 * (2 * Real.pi) ^ (-(1 + α)) * Real.Gamma (1 + α)) ≤ 1 :=
    gamma_complex_factor_le_one (by linarith) (by linarith)
  have hζ_le : (dedekindZeta L ((1 + α : ℝ) : ℂ)).re ≤ (2 / α) ^ Module.finrank ℚ L := by
    calc (dedekindZeta L ((1 + α : ℝ) : ℂ)).re
        ≤ (riemannZeta ((1 + α : ℝ) : ℂ)).re ^ Module.finrank ℚ L :=
          dedekindZeta_real_le_riemannZeta_pow hσ
      _ ≤ (1 + 1 / α) ^ Module.finrank ℚ L :=
          pow_le_pow_left₀ (riemannZeta_real_pos hσ).2.le (riemannZeta_real_le hα) _
      _ ≤ (2 / α) ^ Module.finrank ℚ L := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have h1 : 1 ≤ 1 / α := (one_le_div hα).mpr hα1
          linarith [show (2 : ℝ) / α = 1 / α + 1 / α by ring]
  have hD_ratio : ((discr L).natAbs : ℝ) ^ ((1 + α) / 2) /
      Real.sqrt ((discr L).natAbs : ℝ) = ((discr L).natAbs : ℝ) ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hD_pos]
    congr 1
    ring
  have hscale : 0 < α * (1 + α) * Real.pi ^ nrComplexPlaces L /
      Real.sqrt ((discr L).natAbs : ℝ) := by
    have hsq := Real.sqrt_pos.mpr hD_pos
    positivity
  calc dedekindZeta_residue L
      = (2 * zetaKernelConst L / (α * (1 + α))) *
          (α * (1 + α) * Real.pi ^ nrComplexPlaces L / Real.sqrt ((discr L).natAbs : ℝ)) := by
        rw [hres_eq]
        field_simp [hα.ne', (show (1 + α : ℝ) ≠ 0 by linarith),
          (Real.sqrt_pos.mpr hD_pos).ne']
    _ ≤ (completedDedekindZeta L ((1 + α : ℝ) : ℂ)).re *
          (α * (1 + α) * Real.pi ^ nrComplexPlaces L / Real.sqrt ((discr L).natAbs : ℝ)) :=
        mul_le_mul_of_nonneg_right hpoles hscale.le
    _ = (α * (1 + α)) * ((discr L).natAbs : ℝ) ^ (α / 2) *
          ((Real.pi ^ (-(1 + α) / 2) * Real.Gamma ((1 + α) / 2)) ^ nrRealPlaces L *
          (Real.pi * (2 * (2 * Real.pi) ^ (-(1 + α)) * Real.Gamma (1 + α))) ^ nrComplexPlaces L) *
          (dedekindZeta L ((1 + α : ℝ) : ℂ)).re := by
        rw [completedDedekindZeta_real_formula L hσ, mul_pow, ← hD_ratio]
        ring
    _ ≤ 2 * ((discr L).natAbs : ℝ) ^ (α / 2) *
          (1 ^ nrRealPlaces L * 1 ^ nrComplexPlaces L) * (2 / α) ^ Module.finrank ℚ L := by
        have hα2 : α * (1 + α) ≤ 2 := by nlinarith
        have h1 := pow_le_pow_left₀ hGR_pos hGR_le (nrRealPlaces L)
        have h2 := pow_le_pow_left₀ hGC_pos hGC_le (nrComplexPlaces L)
        have h3 : (0 : ℝ) ≤ (dedekindZeta L ((1 + α : ℝ) : ℂ)).re :=
          le_trans zero_le_one (dedekindZeta_real_ge_one (K := L) hσ).2
        gcongr
    _ = 2 * ((discr L).natAbs : ℝ) ^ (α / 2) * (2 / α) ^ Module.finrank ℚ L := by simp

/-- Explicit single-field upper bound on `Real.log (dedekindZeta_residue L) / Real.log |d_L|`
whenever `Real.exp 1 ≤ |d_L|`. -/
theorem starkBrauer_log_residue_div_log_discr_le_explicit (L : Type*) [Field L] [NumberField L]
    (hD : Real.exp 1 ≤ ((discr L).natAbs : ℝ)) :
    Real.log (dedekindZeta_residue L) / Real.log ((discr L).natAbs : ℝ) ≤
      Real.log 4 / Real.log ((discr L).natAbs : ℝ) +
        ((Module.finrank ℚ L : ℝ) / Real.log ((discr L).natAbs : ℝ)) *
          Real.log (2 * Real.log ((discr L).natAbs : ℝ)) := by
  set D : ℝ := ((discr L).natAbs : ℝ)
  have hD_pos : 0 < D := (Real.exp_pos 1).trans_le hD
  have hlog_ge1 : 1 ≤ Real.log D := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hD
  have hlog_pos : 0 < Real.log D := zero_lt_one.trans_le hlog_ge1
  set α : ℝ := 1 / Real.log D
  have hup := starkBrauer_dedekindZeta_residue_le_explicit L α (by positivity)
    (div_le_one_of_le₀ hlog_ge1 hlog_pos.le)
  have hrpow : D ^ (α / 2) ≤ 2 := by
    rw [Real.rpow_def_of_pos hD_pos]
    have hexp_eq : Real.log D * (α / 2) = 1 / 2 := by
      dsimp only [α]
      field_simp [hlog_pos.ne']
    rw [hexp_eq]
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact exp_one_le_three.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h2α : 2 / α = 2 * Real.log D := by
    dsimp only [α]
    field_simp [hlog_pos.ne']
  have hκ_le : dedekindZeta_residue L ≤ 4 * (2 * Real.log D) ^ Module.finrank ℚ L := by
    rw [h2α] at hup
    calc dedekindZeta_residue L
        ≤ 2 * D ^ (α / 2) * (2 * Real.log D) ^ Module.finrank ℚ L := hup
      _ ≤ 2 * 2 * (2 * Real.log D) ^ Module.finrank ℚ L := by gcongr
      _ = 4 * (2 * Real.log D) ^ Module.finrank ℚ L := by ring
  have hlog_le := Real.log_le_log (dedekindZeta_residue_pos L) hκ_le
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_le
  rw [div_le_iff₀ hlog_pos]
  have hrhs :
      (Real.log 4 / Real.log D +
        ((Module.finrank ℚ L : ℝ) / Real.log D) * Real.log (2 * Real.log D)) * Real.log D =
      Real.log 4 + (Module.finrank ℚ L : ℝ) * Real.log (2 * Real.log D) := by
    field_simp [hlog_pos.ne']
  linarith

/-! ### Part 2: Logarithmic Class-Number–Regulator Ratio and Torsion Unit Bounds -/

/-- The logarithmic Brauer–Siegel class-number–regulator ratio
`log(h_K * R_K) / log(√|d_K|)` of an algebraic number field `K`. -/
def starkBrauerClassRegRatio (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log ((classNumber K : ℝ) * Units.regulator K) /
    Real.log (Real.sqrt ((discr K).natAbs : ℝ))

/-- Definitional formula for `starkBrauerClassRegRatio`. -/
theorem starkBrauer_classRegRatio_def (K : Type*) [Field K] [NumberField K] :
    starkBrauerClassRegRatio K =
      Real.log ((classNumber K : ℝ) * Units.regulator K) /
        Real.log (Real.sqrt ((discr K).natAbs : ℝ)) :=
  rfl

/-- On `ℚ`, `|d_ℚ| = 1`, so `starkBrauerClassRegRatio ℚ = 0`. -/
@[simp]
theorem starkBrauer_classRegRatio_rat : starkBrauerClassRegRatio ℚ = 0 := by
  simp [starkBrauerClassRegRatio]

/-- On `ℚ(i) = CyclotomicField 4 ℚ`, `h = 1` and `R = 1`, so
`starkBrauerClassRegRatio (CyclotomicField 4 ℚ) = 0`. -/
@[simp]
theorem starkBrauer_classRegRatio_cyclotomicFour :
    starkBrauerClassRegRatio (CyclotomicField 4 ℚ) = 0 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  set ζ := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)
  have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  have hmin := hζ.minpoly_toInteger_eq_X_sq_add_one
  have hcoe : (hζ.toInteger : CyclotomicField 4 ℚ) = ζ := IsPrimitiveRoot.coe_toInteger hζ
  have hgen : Algebra.adjoin ℚ {(hζ.toInteger : CyclotomicField 4 ℚ)} = ⊤ := by
    rw [hcoe]
    exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hrk0 : Units.rank (CyclotomicField 4 ℚ) = 0 :=
    TauCeti.NumberField.GaussianRationals.units_rank_eq_zero hmin hgen
  have hcl1 : classNumber (CyclotomicField 4 ℚ) = 1 :=
    TauCeti.NumberField.GaussianRationals.classNumber_eq_one hmin hgen
  have hreg1 : Units.regulator (CyclotomicField 4 ℚ) = 1 :=
    Units.regulator_eq_one_of_rank_eq_zero (CyclotomicField 4 ℚ) hrk0
  rw [starkBrauer_classRegRatio_def, hcl1, hreg1]
  simp

/-- Every number field `K` contains `±1`, so `2 ≤ Units.torsionOrder K`. -/
theorem starkBrauer_two_le_torsionOrder (K : Type*) [Field K] [NumberField K] :
    2 ≤ Units.torsionOrder K := by
  obtain ⟨k, hk⟩ := Units.even_torsionOrder K
  have hpos := Units.torsionOrder_pos K
  omega

private lemma nat_le_two_mul_totient_sq (n : ℕ) :
    (Odd n → n ≤ n.totient ^ 2) ∧ n ≤ 2 * n.totient ^ 2 := by
  refine Nat.recOnPrimeCoprime (by simp) ?_ ?_ n
  · intro p k hp
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.totient_prime_pow_succ hp m]
      by_cases hp2 : p = 2
      · subst hp2
        have hnot_odd : ¬ Odd (2 ^ (m + 1)) :=
          Nat.not_odd_iff_even.mpr (even_two.pow_of_ne_zero (Nat.succ_ne_zero m))
        refine ⟨fun hodd ↦ absurd hodd hnot_odd, ?_⟩
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        have hsub : 2 - 1 = 1 := rfl
        rw [hsub, mul_one, pow_succ]
        nlinarith
      · have hp3 : 3 ≤ p := by
          have hp_ge2 := hp.two_le
          omega
        have hpm_ge1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
        have hp_le_sq : p ≤ (p - 1) ^ 2 := by
          have hsub : 1 ≤ p := by omega
          zify [hsub] at hp3 ⊢
          nlinarith
        have hodd_bound : p ^ (m + 1) ≤ (p ^ m * (p - 1)) ^ 2 := by
          rw [pow_succ, mul_pow]
          exact Nat.mul_le_mul (by nlinarith) hp_le_sq
        exact ⟨fun _ ↦ hodd_bound, hodd_bound.trans (by omega)⟩
  · intro a b _ _ hcop iha ihb
    rw [Nat.totient_mul hcop, mul_pow]
    refine ⟨fun hab_odd ↦ ?_, ?_⟩
    · rcases Nat.odd_mul.mp hab_odd with ⟨ha_odd, hb_odd⟩
      exact Nat.mul_le_mul (iha.1 ha_odd) (ihb.1 hb_odd)
    · by_cases ha_odd : Odd a
      · calc a * b ≤ a.totient ^ 2 * (2 * b.totient ^ 2) :=
              Nat.mul_le_mul (iha.1 ha_odd) ihb.2
          _ = 2 * (a.totient ^ 2 * b.totient ^ 2) := by ring
      · have hb_odd : Odd b := by
          rw [Nat.not_odd_iff_even] at ha_odd
          rw [← Nat.not_even_iff_odd]
          intro hb_even
          have h2g : 2 ∣ a.gcd b :=
            Nat.dvd_gcd (even_iff_two_dvd.mp ha_odd) (even_iff_two_dvd.mp hb_even)
          rw [hcop.gcd_eq_one] at h2g
          omega
        calc a * b ≤ (2 * a.totient ^ 2) * b.totient ^ 2 :=
              Nat.mul_le_mul iha.2 (ihb.1 hb_odd)
          _ = 2 * (a.totient ^ 2 * b.totient ^ 2) := by ring

/-- **Sharp torsion-order bound**: in every number field `K`,
`Units.torsionOrder K ≤ 2 * (Module.finrank ℚ K) ^ 2`. -/
theorem starkBrauer_torsionOrder_le_two_mul_finrank_sq (K : Type*) [Field K] [NumberField K] :
    Units.torsionOrder K ≤ 2 * Module.finrank ℚ K ^ 2 := by
  have htot := TauCeti.NumberField.Units.totient_torsionOrder_le_finrank (K := K)
  exact (nat_le_two_mul_totient_sq (Units.torsionOrder K)).2.trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left htot 2))

/-- Explicit linear-in-degree bound on the torsion and archimedean signature remainder in the
analytic class number formula:
`|log w_K - r₁ log 2 - r₂ log(2π)| ≤ 10 * [K : ℚ]`. -/
theorem starkBrauer_abs_torsion_sig_le (K : Type*) [Field K] [NumberField K] :
    |Real.log (Units.torsionOrder K : ℝ) - (nrRealPlaces K : ℝ) * Real.log 2 -
      (nrComplexPlaces K : ℝ) * Real.log (2 * Real.pi)| ≤
      10 * (Module.finrank ℚ K : ℝ) := by
  have hd_ge_one : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hw_ge : (2 : ℝ) ≤ (Units.torsionOrder K : ℝ) := by
    exact_mod_cast starkBrauer_two_le_torsionOrder K
  have hw_le : (Units.torsionOrder K : ℝ) ≤ 2 * (Module.finrank ℚ K : ℝ) ^ 2 := by
    exact_mod_cast starkBrauer_torsionOrder_le_two_mul_finrank_sq K
  have hlogw_nn : 0 ≤ Real.log (Units.torsionOrder K : ℝ) := Real.log_nonneg (by linarith)
  have hlog2_le : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlogw_le : Real.log (Units.torsionOrder K : ℝ) ≤ 3 * (Module.finrank ℚ K : ℝ) := by
    have h1 := Real.log_le_log (by linarith) hw_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    push_cast at h1
    have hlogd : Real.log (Module.finrank ℚ K : ℝ) ≤ (Module.finrank ℚ K : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith
  have hsig := card_add_two_mul_card_eq_rank K
  have hr1 : (nrRealPlaces K : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (by omega : nrRealPlaces K ≤ Module.finrank ℚ K)
  have hr2 : (nrComplexPlaces K : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (by omega : nrComplexPlaces K ≤ Module.finrank ℚ K)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.two_le_pi])
  have hlog2pi_le : Real.log (2 * Real.pi) ≤ 6 := by
    have hpi : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  rw [abs_le]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Analytic class-number-formula decomposition of `starkBrauerClassRegRatio K - 1` whenever
`1 < (discr K).natAbs`. -/
theorem starkBrauer_classRegRatio_sub_one_eq (K : Type*) [Field K] [NumberField K]
    (hD : 1 < (discr K).natAbs) :
    starkBrauerClassRegRatio K - 1 =
      2 * (Real.log (dedekindZeta_residue K) + Real.log (Units.torsionOrder K : ℝ) -
        (nrRealPlaces K : ℝ) * Real.log 2 -
        (nrComplexPlaces K : ℝ) * Real.log (2 * Real.pi)) /
        Real.log ((discr K).natAbs : ℝ) := by
  have hD_gt_one : (1 : ℝ) < ((discr K).natAbs : ℝ) := by exact_mod_cast hD
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) := zero_lt_one.trans hD_gt_one
  have hlogD_pos : 0 < Real.log ((discr K).natAbs : ℝ) := Real.log_pos hD_gt_one
  have hsqrt_pos : 0 < Real.sqrt ((discr K).natAbs : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hlog_sqrt : Real.log (Real.sqrt ((discr K).natAbs : ℝ)) =
      Real.log ((discr K).natAbs : ℝ) / 2 := Real.log_sqrt hD_pos.le
  have hlog_sqrt_ne : Real.log (Real.sqrt ((discr K).natAbs : ℝ)) ≠ 0 := by
    rw [hlog_sqrt]
    exact (half_pos hlogD_pos).ne'
  have hR_pos : 0 < Units.regulator K := Units.regulator_pos K
  have hh_pos : (0 : ℝ) < (classNumber K : ℝ) := Nat.cast_pos.mpr (classNumber_pos K)
  have hw_pos : (0 : ℝ) < (Units.torsionOrder K : ℝ) :=
    Nat.cast_pos.mpr (Units.torsionOrder_pos K)
  have habs_discr : |(discr K : ℝ)| = ((discr K).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hlog_res :
      Real.log (dedekindZeta_residue K) =
        (nrRealPlaces K : ℝ) * Real.log 2 +
          (nrComplexPlaces K : ℝ) * Real.log (2 * Real.pi) +
          Real.log ((classNumber K : ℝ) * Units.regulator K) -
          Real.log (Units.torsionOrder K : ℝ) -
          Real.log (Real.sqrt ((discr K).natAbs : ℝ)) := by
    rw [dedekindZeta_residue_def, habs_discr]
    have hnum_ne : (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
        Units.regulator K * (classNumber K : ℝ) ≠ 0 := by positivity
    have hden_ne : (Units.torsionOrder K : ℝ) * Real.sqrt ((discr K).natAbs : ℝ) ≠ 0 := by
      positivity
    rw [Real.log_div hnum_ne hden_ne, Real.log_mul hw_pos.ne' hsqrt_pos.ne']
    have hmul_eq : (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
        Units.regulator K * (classNumber K : ℝ) =
        ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K) *
        ((classNumber K : ℝ) * Units.regulator K) := by ring
    rw [hmul_eq, Real.log_mul (by positivity) (mul_pos hh_pos hR_pos).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    ring
  rw [starkBrauer_classRegRatio_def, div_sub_one hlog_sqrt_ne]
  have hnum : Real.log ((classNumber K : ℝ) * Units.regulator K) -
      Real.log (Real.sqrt ((discr K).natAbs : ℝ)) =
      Real.log (dedekindZeta_residue K) + Real.log (Units.torsionOrder K : ℝ) -
        (nrRealPlaces K : ℝ) * Real.log 2 -
        (nrComplexPlaces K : ℝ) * Real.log (2 * Real.pi) := by linarith
  rw [hnum, hlog_sqrt]
  field_simp [hlogD_pos.ne']

/-- **Analytic-residue equivalence for `starkBrauerClassRegRatio`**: along any sequence `(K m)`
with `|d_{K m}| → ∞` and `[K m : ℚ] / log |d_{K m}| → 0`, `starkBrauerClassRegRatio (K m) → 1`
if and only if `log (dedekindZeta_residue (K m)) / log |d_{K m}| → 0`. -/
theorem starkBrauer_tendsto_classRegRatio_one_iff
    {K : ℕ → Type*} [∀ m, Field (K m)] [∀ m, NumberField (K m)]
    (hD : Tendsto (fun m ↦ ((discr (K m)).natAbs : ℝ)) atTop atTop)
    (hd : Tendsto (fun m ↦ (Module.finrank ℚ (K m) : ℝ) /
      Real.log ((discr (K m)).natAbs : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ starkBrauerClassRegRatio (K m)) atTop (𝓝 1) ↔
      Tendsto (fun m ↦ Real.log (dedekindZeta_residue (K m)) /
        Real.log ((discr (K m)).natAbs : ℝ)) atTop (𝓝 0) := by
  let err : ℕ → ℝ := fun m ↦
    2 * (Real.log (Units.torsionOrder (K m) : ℝ) -
      (nrRealPlaces (K m) : ℝ) * Real.log 2 -
      (nrComplexPlaces (K m) : ℝ) * Real.log (2 * Real.pi)) /
      Real.log ((discr (K m)).natAbs : ℝ)
  have herr : Tendsto err atTop (𝓝 0) := by
    have h20 : Tendsto (fun m ↦ (20 : ℝ) *
        ((Module.finrank ℚ (K m) : ℝ) / Real.log ((discr (K m)).natAbs : ℝ))) atTop (𝓝 0) := by
      simpa using hd.const_mul 20
    refine squeeze_zero_norm' ?_ h20
    filter_upwards [hD.eventually_gt_atTop 1] with m hm
    have hlogD_pos : 0 < Real.log ((discr (K m)).natAbs : ℝ) := Real.log_pos hm
    rw [Real.norm_eq_abs]
    calc |err m|
        = 2 * |Real.log (Units.torsionOrder (K m) : ℝ) -
            (nrRealPlaces (K m) : ℝ) * Real.log 2 -
            (nrComplexPlaces (K m) : ℝ) * Real.log (2 * Real.pi)| /
            Real.log ((discr (K m)).natAbs : ℝ) := by
          simp only [err, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hlogD_pos]
      _ ≤ 2 * (10 * (Module.finrank ℚ (K m) : ℝ)) / Real.log ((discr (K m)).natAbs : ℝ) := by
          gcongr
          exact starkBrauer_abs_torsion_sig_le (K m)
      _ = 20 * ((Module.finrank ℚ (K m) : ℝ) / Real.log ((discr (K m)).natAbs : ℝ)) := by ring
  have hev : ∀ᶠ m in atTop,
      starkBrauerClassRegRatio (K m) - 1 =
        2 * (Real.log (dedekindZeta_residue (K m)) / Real.log ((discr (K m)).natAbs : ℝ)) +
          err m := by
    filter_upwards [hD.eventually_gt_atTop 1] with m hm
    have hD_nat : 1 < (discr (K m)).natAbs := by exact_mod_cast hm
    rw [starkBrauer_classRegRatio_sub_one_eq (K m) hD_nat]
    simp only [err]
    ring
  constructor
  · intro hBS
    have hsub : Tendsto (fun m ↦ starkBrauerClassRegRatio (K m) - 1) atTop (𝓝 0) := by
      simpa using hBS.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have h2 : Tendsto (fun m ↦ 2 * (Real.log (dedekindZeta_residue (K m)) /
        Real.log ((discr (K m)).natAbs : ℝ))) atTop (𝓝 0) := by
      refine (show Tendsto (fun m ↦ (starkBrauerClassRegRatio (K m) - 1) - err m) atTop (𝓝 0) by
        simpa using hsub.sub herr).congr' ?_
      filter_upwards [hev] with m hm
      linarith
    simpa [mul_assoc] using h2.const_mul (2 : ℝ)⁻¹
  · intro hres
    have hsub : Tendsto (fun m ↦ starkBrauerClassRegRatio (K m) - 1) atTop (𝓝 0) := by
      refine (show Tendsto (fun m ↦ 2 * (Real.log (dedekindZeta_residue (K m)) /
          Real.log ((discr (K m)).natAbs : ℝ)) + err m) atTop (𝓝 0) by
        simpa using (hres.const_mul 2).add herr).congr' ?_
      filter_upwards [hev] with m hm
      exact hm.symm
    simpa using hsub.add (tendsto_const_nhds (x := (1 : ℝ)))

/-- Concrete positive evaluation of `starkBrauerClassRegRatio` on `ℚ(√-5)`:
`starkBrauerClassRegRatio ℚ(√-5) = log 2 / log √20 > 0`. -/
theorem starkBrauer_classRegRatio_sqrt_neg_five_pos :
    let F := QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0
    starkBrauerClassRegRatio F = Real.log 2 / Real.log (Real.sqrt 20) ∧
      0 < starkBrauerClassRegRatio F := by
  intro F
  have hsf : Squarefree (-5 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)).squarefree
  have hdiscr : discr F = -20 := by
    rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsf (by decide)]
    norm_num
  have hd20 : (discr F).natAbs = 20 := by
    rw [hdiscr]
    decide
  have hfin2 : Module.finrank ℚ F = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have htc : IsTotallyComplex F := QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)
  have hreg1 : Units.regulator F = 1 :=
    Units.regulator_eq_one_of_isTotallyComplex_of_finrank_eq_two F hfin2
  have heq : starkBrauerClassRegRatio F = Real.log 2 / Real.log (Real.sqrt 20) := by
    rw [starkBrauer_classRegRatio_def, TauCeti.NumberField.SqrtNegFive.classNumber_eq_two,
      hreg1, hd20]
    norm_num
  refine ⟨heq, ?_⟩
  rw [heq]
  have hsq_gt1 : (1 : ℝ) < Real.sqrt 20 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos hsq_gt1)

/-! ### Part 3: Effective Quadratic Zero-Gap Bounds and Subfield Tower Scaling -/

private lemma torsionOrder_le_six_of_finrank_eq_two (F : Type*) [Field F] [NumberField F]
    (hF : Module.finrank ℚ F = 2) : (Units.torsionOrder F : ℝ) ≤ 6 := by
  rcases TauCeti.NumberField.Units.torsionOrder_eq_two_or_four_or_six (K := F) hF.le with
    h | h | h
  · rw [h]
    norm_num
  · rw [h]
    norm_num
  · rw [h]
    norm_num

/-- **Effective residue lower bound for imaginary quadratic fields**: if `[F : ℚ] = 2` and
`IsTotallyComplex F`, then `1 / √|d_F| ≤ dedekindZeta_residue F`. -/
theorem starkBrauer_imagQuad_residue_lower (F : Type*) [Field F] [NumberField F]
    [IsTotallyComplex F] (hF : Module.finrank ℚ F = 2) :
    1 / Real.sqrt ((discr F).natAbs : ℝ) ≤ dedekindZeta_residue F := by
  have hr1 : nrRealPlaces F = 0 := IsTotallyComplex.nrRealPlaces_eq_zero F
  have hsig := card_add_two_mul_card_eq_rank F
  rw [hr1, zero_add, hF] at hsig
  have hr2 : nrComplexPlaces F = 1 := by omega
  have hreg : Units.regulator F = 1 :=
    Units.regulator_eq_one_of_isTotallyComplex_of_finrank_eq_two F hF
  have hw_le := torsionOrder_le_six_of_finrank_eq_two F hF
  have hw_pos : (0 : ℝ) < (Units.torsionOrder F : ℝ) := Nat.cast_pos.mpr (Units.torsionOrder_pos F)
  have hh_ge1 : (1 : ℝ) ≤ (classNumber F : ℝ) := Nat.one_le_cast.mpr (classNumber_pos F)
  have habs : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hD_pos : (0 : ℝ) < ((discr F).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero F))
  have hnum_ge : (Units.torsionOrder F : ℝ) ≤ 2 * Real.pi * (classNumber F : ℝ) := by
    have h6 : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith
  rw [dedekindZeta_residue_def, habs, hr1, hr2, hreg]
  simp only [pow_zero, pow_one, one_mul, mul_one]
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hD_pos) (by positivity)]
  nlinarith [Real.sqrt_pos.mpr hD_pos]

/-- **Effective Dirichlet residue lower bound for arbitrary quadratic fields**: every quadratic
number field `F` (`[F : ℚ] = 2`, real or imaginary) satisfies
`(1 / 7000) / √|d_F| ≤ dedekindZeta_residue F`. -/
theorem starkBrauer_quad_residue_lower (F : Type*) [Field F] [NumberField F]
    (hF : Module.finrank ℚ F = 2) :
    (1 / 7000 : ℝ) / Real.sqrt ((discr F).natAbs : ℝ) ≤ dedekindZeta_residue F := by
  have hsig := card_add_two_mul_card_eq_rank F
  rw [hF] at hsig
  have hw_le := torsionOrder_le_six_of_finrank_eq_two F hF
  have hw_pos : (0 : ℝ) < (Units.torsionOrder F : ℝ) := Nat.cast_pos.mpr (Units.torsionOrder_pos F)
  have hh_ge1 : (1 : ℝ) ≤ (classNumber F : ℝ) := Nat.one_le_cast.mpr (classNumber_pos F)
  have habs : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hD_pos : (0 : ℝ) < ((discr F).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero F))
  have hcases : (nrRealPlaces F = 0 ∧ nrComplexPlaces F = 1) ∨
      (nrRealPlaces F = 2 ∧ nrComplexPlaces F = 0) := by omega
  rcases hcases with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
  · have hrk : Units.rank F = 0 := by
      change Fintype.card (InfinitePlace F) - 1 = 0
      rw [card_eq_nrRealPlaces_add_nrComplexPlaces, hr1, hr2]
    have hreg : Units.regulator F = 1 := Units.regulator_eq_one_of_rank_eq_zero F hrk
    have hnum_ge : (Units.torsionOrder F : ℝ) ≤ 2 * Real.pi * (classNumber F : ℝ) := by
      have h6 : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      nlinarith
    rw [dedekindZeta_residue_def, habs, hr1, hr2, hreg]
    simp only [pow_zero, pow_one, one_mul, mul_one]
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hD_pos) (by positivity)]
    nlinarith [Real.sqrt_pos.mpr hD_pos]
  · have hrk : Units.rank F = 1 := by
      change Fintype.card (InfinitePlace F) - 1 = 1
      rw [card_eq_nrRealPlaces_add_nrComplexPlaces, hr1, hr2]
    have hreg_lb := TauCeti.NumberField.Units.regulatorLowerBound_le_regulator F
    rw [hF, hrk, TauCeti.NumberField.Units.regulatorLowerBound_def, Nat.factorial_one,
      Nat.cast_one, div_one, pow_one,
      TauCeti.NumberField.Units.unitHeightLowerBound_def] at hreg_lb
    have hcnt : TauCeti.NumberField.Units.unitPowerCountBound 2 = 2187 := by
      rw [TauCeti.NumberField.Units.unitPowerCountBound_def]
      decide
    rw [hcnt] at hreg_lb
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [← Real.log_exp (1 / 2 : ℝ)]
      refine Real.log_le_log (Real.exp_pos _) ?_
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        exact exp_one_le_three.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hreg_ge : (1 / 4376 : ℝ) ≤ Units.regulator F := by linarith
    have hprod_ge : (1 / 1094 : ℝ) ≤ 4 * Units.regulator F * (classNumber F : ℝ) := by nlinarith
    rw [dedekindZeta_residue_def, habs, hr1, hr2]
    simp only [pow_zero, mul_one]
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hD_pos) (by positivity)]
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4]
    nlinarith [Real.sqrt_pos.mpr hD_pos]

/-- **Deuring–Heilbronn effective real-zero lower bound for `[K : ℚ] > 1`**: every real zero
`β ∈ (0, 1)` of `dedekindZetaCont K` satisfies `exp(-420000175 * log |d_K|) ≤ 1 - β`. -/
theorem starkBrauer_siegelZero_gap_of_finrank_gt_one (K : Type*) [Field K] [NumberField K]
    (hK : 1 < Module.finrank ℚ K) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hζ : dedekindZetaCont K (β : ℂ) = 0) :
    Real.exp (-420000175 * Real.log ((discr K).natAbs : ℝ)) ≤ 1 - β := by
  have hmult : heckeZeroMult (1 : PrimitiveRayClassCharacter K) (β : ℂ) ≠ 0 :=
    (starkBrauer_real_zero_iff_heckeZeroMult K hβ₀ hβ₁).mp hζ
  have h1 := one_sub_siegelZero_ge hmult
  have hL := logConductorHeight_one_zero_le_seven_mul_log_discr hK
  exact (Real.exp_le_exp.mpr (by linarith)).trans h1

/-- **Quadratic Deuring–Heilbronn effective real-zero lower bound** in both `heckeZeroMult` and
`dedekindZetaCont` formulations for `[F : ℚ] = 2`. -/
theorem starkBrauer_quad_zero_gap_hecke_exp (F : Type*) [Field F] [NumberField F]
    (hF : Module.finrank ℚ F = 2) {β : ℝ} :
    (heckeZeroMult (1 : PrimitiveRayClassCharacter F) (β : ℂ) ≠ 0 →
      Real.exp (-420000175 * Real.log ((discr F).natAbs : ℝ)) ≤ 1 - β) ∧
    (0 < β → β < 1 → dedekindZetaCont F (β : ℂ) = 0 →
      Real.exp (-420000175 * Real.log ((discr F).natAbs : ℝ)) ≤ 1 - β) := by
  have hgt : 1 < Module.finrank ℚ F := by omega
  refine ⟨fun hmult ↦ ?_, fun hβ₀ hβ₁ hζ ↦
    starkBrauer_siegelZero_gap_of_finrank_gt_one F hgt hβ₀ hβ₁ hζ⟩
  have h1 := one_sub_siegelZero_ge hmult
  have hL := logConductorHeight_one_zero_le_seven_mul_log_discr hgt
  exact (Real.exp_le_exp.mpr (by linarith)).trans h1

/-- **Log-refined Hecke–Dirichlet effective quadratic zero-gap**: for any quadratic number field
`F` (`[F : ℚ] = 2`) and real `β ∈ (0, 1)` with `dedekindZetaCont F β = 0`,
`1 / (224000 * √|d_F| * (1 + log |d_F|)²) ≤ 1 - β`. -/
theorem starkBrauer_quad_zero_gap_sqrt_log (F : Type*) [Field F] [NumberField F]
    (hF : Module.finrank ℚ F = 2) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hζ : dedekindZetaCont F (β : ℂ) = 0) :
    1 / (224000 * Real.sqrt ((discr F).natAbs : ℝ) *
      (1 + Real.log ((discr F).natAbs : ℝ)) ^ 2) ≤ 1 - β := by
  set D : ℝ := ((discr F).natAbs : ℝ)
  have hD_ge1 : 1 ≤ D := by
    dsimp only [D]
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero F)
  have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge1
  have hsqrt_ge1 : 1 ≤ Real.sqrt D := by
    rw [Real.le_sqrt zero_le_one hD_pos.le]
    simpa using hD_ge1
  set L : ℝ := 1 + Real.log D
  have hL_ge1 : 1 ≤ L := by linarith [Real.log_nonneg hD_ge1]
  by_cases hnear : 1 - 1 / (4 * L) ≤ β
  · have hcomb : (1 / 7000 : ℝ) / Real.sqrt D ≤ 32 * L ^ 2 * (1 - β) :=
      (starkBrauer_quad_residue_lower F hF).trans
        (dedekindZeta_residue_le_of_zero_of_finrank_eq_two hF hnear hβ₁ hζ)
    rw [div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ (Real.sqrt_pos.mpr hD_pos)).mp hcomb
    nlinarith
  · push Not at hnear
    refine le_trans ?_ (by linarith : 1 / (4 * L) ≤ 1 - β)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod_ge1 : 1 ≤ Real.sqrt D * L := one_le_mul_of_one_le_of_one_le hsqrt_ge1 hL_ge1
    nlinarith

/-- **Polynomial Hecke–Dirichlet effective quadratic zero-gap**: for any quadratic number field
`F` (`[F : ℚ] = 2`) and real `β ∈ (0, 1)` with `dedekindZetaCont F β = 0`,
`1 / (5600000 * |d_F|) ≤ 1 - β`. -/
theorem starkBrauer_quad_zero_gap_inv_discr (F : Type*) [Field F] [NumberField F]
    (hF : Module.finrank ℚ F = 2) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hζ : dedekindZetaCont F (β : ℂ) = 0) :
    1 / (5600000 * ((discr F).natAbs : ℝ)) ≤ 1 - β := by
  have hmain := starkBrauer_quad_zero_gap_sqrt_log F hF hβ₀ hβ₁ hζ
  set D : ℝ := ((discr F).natAbs : ℝ)
  have hD_ge1 : 1 ≤ D := by
    dsimp only [D]
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero F)
  have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge1
  have hlog : 1 + Real.log D ≤ 5 * D ^ (1 / 4 : ℝ) := by
    have h1 := one_add_log_le_mul_rpow (a := (1 / 4 : ℝ)) (by norm_num) hD_ge1
    norm_num at h1
    exact h1
  have hsq : (1 + Real.log D) ^ 2 ≤ 25 * Real.sqrt D := by
    have h1 : (1 + Real.log D) ^ 2 ≤ (5 * D ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg hD_ge1]) hlog 2
    have h2 : (5 * D ^ (1 / 4 : ℝ)) ^ 2 = 25 * Real.sqrt D := by
      rw [mul_pow, ← Real.rpow_natCast (D ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hD_pos.le,
        Real.sqrt_eq_rpow]
      norm_num
    exact h1.trans_eq h2
  have hden : 224000 * Real.sqrt D * (1 + Real.log D) ^ 2 ≤ 5600000 * D := by
    calc 224000 * Real.sqrt D * (1 + Real.log D) ^ 2
        ≤ 224000 * Real.sqrt D * (25 * Real.sqrt D) := by gcongr
      _ = 5600000 * (Real.sqrt D * Real.sqrt D) := by ring
      _ = 5600000 * D := by rw [Real.mul_self_sqrt hD_pos.le]
  exact (one_div_le_one_div_of_le (by positivity) hden).trans hmain

/-- Stark's degree-scaled quadratic subfield zero-gap envelope
`(1 / 5600000) * D ^ (-(2 / n))`. -/
def starkBrauerQuadTowerGap (n : ℕ) (D : ℝ) : ℝ :=
  (1 / 5600000 : ℝ) * D ^ (-(2 / (n : ℝ)))

/-- Definitional formula for `starkBrauerQuadTowerGap`. -/
theorem starkBrauer_quadTowerGap_def (n : ℕ) (D : ℝ) :
    starkBrauerQuadTowerGap n D = (1 / 5600000 : ℝ) * D ^ (-(2 / (n : ℝ))) :=
  rfl

/-- At `D = 1`, `starkBrauerQuadTowerGap n 1 = 1 / 5600000`. -/
@[simp]
theorem starkBrauer_quadTowerGap_one (n : ℕ) :
    starkBrauerQuadTowerGap n 1 = 1 / 5600000 := by
  simp [starkBrauerQuadTowerGap]

/-- At formal degree `n = 0`, `starkBrauerQuadTowerGap 0 D = 1 / 5600000`. -/
@[simp]
theorem starkBrauer_quadTowerGap_zero_deg (D : ℝ) :
    starkBrauerQuadTowerGap 0 D = 1 / 5600000 := by
  simp [starkBrauerQuadTowerGap]

/-- Positivity of `starkBrauerQuadTowerGap n D` for `D > 0`. -/
theorem starkBrauer_quadTowerGap_pos {n : ℕ} {D : ℝ} (hD : 0 < D) :
    0 < starkBrauerQuadTowerGap n D := by
  rw [starkBrauer_quadTowerGap_def]
  positivity

/-- Monotonicity of `starkBrauerQuadTowerGap` in the extension degree for `1 ≤ D` and
`1 ≤ m ≤ n`. -/
theorem starkBrauer_quadTowerGap_mono_deg {m n : ℕ} {D : ℝ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hD : 1 ≤ D) :
    starkBrauerQuadTowerGap m D ≤ starkBrauerQuadTowerGap n D := by
  rw [starkBrauer_quadTowerGap_def, starkBrauer_quadTowerGap_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hdiv : 2 / (n : ℝ) ≤ 2 / (m : ℝ) := div_le_div_of_nonneg_left (by norm_num) hm_pos hmn_r
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD (by linarith))
    (by positivity)

/-- **Subfield logarithmic discriminant scaling**: for any extension `E ⊆ L` of number fields,
`log |d_E| ≤ ([E : ℚ] / [L : ℚ]) * log |d_L|`. -/
theorem starkBrauer_subfield_log_discr_le (E L : Type*) [Field E] [NumberField E]
    [Field L] [NumberField L] [Algebra E L] :
    Real.log ((discr E).natAbs : ℝ) ≤
      ((Module.finrank ℚ E : ℝ) / (Module.finrank ℚ L : ℝ)) *
        Real.log ((discr L).natAbs : ℝ) := by
  have htower := natAbs_discr_eq_pow_mul_absNorm_relDiscr (K := E) (L := L)
  have hDL_pos_nat : 0 < (discr L).natAbs := Int.natAbs_pos.mpr (discr_ne_zero L)
  have hrel_pos : 0 < Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 L)) := by
    by_contra h0
    have hz : Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 L)) = 0 := by omega
    rw [hz, mul_zero] at htower
    omega
  have hpow_le : (((discr E).natAbs : ℝ)) ^ Module.finrank E L ≤ ((discr L).natAbs : ℝ) := by
    exact_mod_cast (htower ▸ Nat.le_mul_of_pos_right _ hrel_pos)
  have hDE_pos : (0 : ℝ) < ((discr E).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero E))
  have hlog := Real.log_le_log (by positivity) hpow_le
  rw [Real.log_pow] at hlog
  have hdeg := Module.finrank_mul_finrank ℚ E L
  have hEL_pos : (0 : ℝ) < (Module.finrank E L : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hQL_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hratio : (Module.finrank ℚ E : ℝ) / (Module.finrank ℚ L : ℝ) =
      1 / (Module.finrank E L : ℝ) := by
    rw [div_eq_div_iff hQL_pos.ne' hEL_pos.ne', one_mul]
    exact_mod_cast hdeg
  rw [hratio, one_div_mul_eq_div, le_div_iff₀ hEL_pos, mul_comm]
  exact hlog

/-- **Subfield root-discriminant scaling**: for any extension `E ⊆ L` of number fields,
`|d_E| ≤ |d_L| ^ ([E : ℚ] / [L : ℚ])`. -/
theorem starkBrauer_subfield_discr_le_rpow (E L : Type*) [Field E] [NumberField E]
    [Field L] [NumberField L] [Algebra E L] :
    ((discr E).natAbs : ℝ) ≤
      ((discr L).natAbs : ℝ) ^ ((Module.finrank ℚ E : ℝ) / (Module.finrank ℚ L : ℝ)) := by
  have hDE_pos : (0 : ℝ) < ((discr E).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero E))
  have hDL_pos : (0 : ℝ) < ((discr L).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero L))
  rw [← Real.exp_log hDE_pos, Real.rpow_def_of_pos hDL_pos, mul_comm]
  exact Real.exp_le_exp.mpr (starkBrauer_subfield_log_discr_le E L)

/-- **Stark's polynomial-power zero-gap improvement via a quadratic subfield**: if `F ⊆ L` has
`[F : ℚ] = 2` and `dedekindZetaCont F β = 0` (`0 < β < 1`), then
`starkBrauerQuadTowerGap [L : ℚ] |d_L| = (1 / 5600000) * |d_L|^(-2 / [L : ℚ]) ≤ 1 - β`. -/
theorem starkBrauer_tower_zero_gap_rpow (F L : Type*) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] (hF : Module.finrank ℚ F = 2)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hζ : dedekindZetaCont F (β : ℂ) = 0) :
    starkBrauerQuadTowerGap (Module.finrank ℚ L) ((discr L).natAbs : ℝ) ≤ 1 - β := by
  have hquad := starkBrauer_quad_zero_gap_inv_discr F hF hβ₀ hβ₁ hζ
  have hsub := starkBrauer_subfield_discr_le_rpow F L
  rw [hF, Nat.cast_ofNat] at hsub
  have hDF_pos : (0 : ℝ) < ((discr F).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero F))
  have hDL_pos : (0 : ℝ) < ((discr L).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero L))
  rw [starkBrauer_quadTowerGap_def, Real.rpow_neg hDL_pos.le]
  calc (1 / 5600000 : ℝ) * (((discr L).natAbs : ℝ) ^ (2 / (Module.finrank ℚ L : ℝ)))⁻¹
      ≤ (1 / 5600000 : ℝ) * (((discr F).natAbs : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hDF_pos hsub) (by positivity)
    _ = 1 / (5600000 * ((discr F).natAbs : ℝ)) := by ring
    _ ≤ 1 - β := hquad

/-- **Stark's Deuring–Heilbronn exponential zero-gap improvement via a quadratic subfield**:
if `F ⊆ L` has `[F : ℚ] = 2` and `dedekindZetaCont F β = 0` (`0 < β < 1`), then
`exp(-840000350 * log |d_L| / [L : ℚ]) ≤ 1 - β`. -/
theorem starkBrauer_tower_zero_gap_hecke_exp (F L : Type*) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] (hF : Module.finrank ℚ F = 2)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hζ : dedekindZetaCont F (β : ℂ) = 0) :
    Real.exp (-840000350 * Real.log ((discr L).natAbs : ℝ) / (Module.finrank ℚ L : ℝ)) ≤
      1 - β := by
  have hquad := (starkBrauer_quad_zero_gap_hecke_exp F hF).2 hβ₀ hβ₁ hζ
  have hsub := starkBrauer_subfield_log_discr_le F L
  rw [hF, Nat.cast_ofNat] at hsub
  refine (Real.exp_le_exp.mpr ?_).trans hquad
  have h1 := mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 420000175)
  have h2 :
      -420000175 * ((2 / (Module.finrank ℚ L : ℝ)) * Real.log ((discr L).natAbs : ℝ)) =
        -840000350 * Real.log ((discr L).natAbs : ℝ) / (Module.finrank ℚ L : ℝ) := by ring
  linarith

/-- **Strict degree-scaling gain over naive discriminant bounds**: for every `n ≥ 3`, `C > 0`, and
`D > 1`, `D ^ (-C) < D ^ (-2 * C / n)` and `exp(-C * log D) < exp(-2 * C * log D / n)`. -/
theorem starkBrauer_tower_gain_gt_naive {n : ℕ} (hn : 3 ≤ n) {C D : ℝ}
    (hC : 0 < C) (hD : 1 < D) :
    D ^ (-C) < D ^ (-2 * C / (n : ℝ)) ∧
      Real.exp (-C * Real.log D) < Real.exp (-2 * C * Real.log D / (n : ℝ)) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hexp_lt : -C < -2 * C / (n : ℝ) := by
    rw [lt_div_iff₀ hn_pos]
    nlinarith
  have hCL_pos : 0 < C * Real.log D := mul_pos hC (Real.log_pos hD)
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt hD hexp_lt, Real.exp_lt_exp.mpr ?_⟩
  rw [lt_div_iff₀ hn_pos]
  nlinarith

/-- **Concrete tower zero-gap witness at `(n, D) = (4, 16)`**: exact evaluations of
`starkBrauerQuadTowerGap` showing a `4×` gain at degree `4` over degree `2`. -/
theorem starkBrauer_witness_tower_gain_four_sixteen :
    starkBrauerQuadTowerGap 2 16 = 1 / 89600000 ∧
      starkBrauerQuadTowerGap 4 16 = 1 / 22400000 ∧
      starkBrauerQuadTowerGap 2 16 < starkBrauerQuadTowerGap 4 16 := by
  have h2 : starkBrauerQuadTowerGap 2 16 = 1 / 89600000 := by
    rw [starkBrauer_quadTowerGap_def]
    have hexp : -((2 : ℝ) / ((2 : ℕ) : ℝ)) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
    norm_num
  have h4 : starkBrauerQuadTowerGap 4 16 = 1 / 22400000 := by
    rw [starkBrauer_quadTowerGap_def]
    have hexp : -((2 : ℝ) / ((4 : ℕ) : ℝ)) = -(1 / 2 : ℝ) := by norm_num
    have h16_sq : (16 : ℝ) = 4 ^ 2 := by norm_num
    have hs : Real.sqrt 16 = 4 := by
      rw [h16_sq, Real.sqrt_sq (by norm_num)]
    have h16 : (16 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, hs]
      norm_num
    rw [hexp, h16]
    norm_num
  refine ⟨h2, h4, ?_⟩
  rw [h2, h4]
  norm_num

end NumberField.StarkLagarias
