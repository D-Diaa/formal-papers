module

public import PaperLib.Analysis.PositiveDefinite.GaussianMercerExpansion
import PaperLib.Analysis.SpecialFunctions.Mehler
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.WeightL2Isometry

/-!
# Gaussian Mercer Power Spaces, Constant Membership, and Minh's Criterion

Building on the explicit Gaussian Mercer spectral expansions in
`PaperLib.Analysis.PositiveDefinite.GaussianMercerExpansion`, this module characterizes when
constant functions belong to the associated Mercer power interpolation spaces
`RKHS.MercerPowerSpace` (`β < 1` vs. failure at `β = 1` for `d ≥ 1`) and establishes Minh's (2010)
power-series weighted norm criterion.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace lp ENNReal NNReal Topology

namespace RKHS

/-! ### Section 1: Constant-function membership in `MercerPowerSpace` for `β ∈ (0, 1)` -/

section ConstantMembership

private lemma nnreal_sq_ne_zero {τ : ℝ} (hτ : 0 < τ) : NNReal.mk (τ ^ 2) (sq_nonneg τ) ≠ 0 :=
  fun h ↦ pow_ne_zero 2 hτ.ne' (congrArg NNReal.toReal h)

private lemma gaussianPDFReal_eq_density {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    gaussianPDFReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)) x =
      Real.sqrt (2 * gaussianMercerA τ / Real.pi) * Real.exp (-2 * gaussianMercerA τ * x ^ 2) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_mk, sub_zero, gaussianMercerA_def, ← Real.sqrt_inv]
  rw [show (2 * Real.pi * τ ^ 2)⁻¹ = 2 * (1 / (4 * τ ^ 2)) / Real.pi by
      field_simp [hτ.ne', Real.pi_ne_zero]; ring,
    show -(x ^ 2) / (2 * τ ^ 2) = -2 * (1 / (4 * τ ^ 2)) * x ^ 2 by field_simp [hτ.ne']; ring]

private lemma two_mul_factorial_div_eq_choose (m : ℕ) :
    ((2 * m).factorial : ℝ) / (4 ^ m * (m.factorial : ℝ) ^ 2) = ((2 * m).choose m : ℝ) / 4 ^ m := by
  have hmul := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
  rw [show 2 * m - m = m by omega] at hmul
  have hmulR : ((2 * m).choose m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) =
      ((2 * m).factorial : ℝ) := by exact_mod_cast hmul
  field_simp [(Nat.cast_ne_zero.2 m.factorial_ne_zero : (m.factorial : ℝ) ≠ 0),
    (by positivity : (4 : ℝ) ^ m ≠ 0)]
  linear_combination -hmulR

private lemma two_mul_factorial_div_le_one (m : ℕ) :
    ((2 * m).factorial : ℝ) / (4 ^ m * (m.factorial : ℝ) ^ 2) ≤ 1 := by
  rw [two_mul_factorial_div_eq_choose, div_le_one (by positivity)]
  have hle : (2 * m).choose m ≤ ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (by omega))
  rw [Nat.sum_range_choose, show 2 ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num] at hle
  exact_mod_cast hle

private lemma one_div_le_two_mul_factorial_div (m : ℕ) :
    1 / (2 * (m : ℝ) + 1) ≤ ((2 * m).factorial : ℝ) / (4 ^ m * (m.factorial : ℝ) ^ 2) := by
  rw [two_mul_factorial_div_eq_choose, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hbound : 4 ^ m ≤ (2 * m).choose m * (2 * m + 1) := by
    rw [show 4 ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num, ← Nat.sum_range_choose (2 * m)]
    calc ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k
        ≤ ∑ _ ∈ Finset.range (2 * m + 1), (2 * m).choose m := Finset.sum_le_sum fun k _ ↦ by
            simpa [Nat.mul_div_right m two_pos] using Nat.choose_le_middle k (2 * m)
      _ = (2 * m).choose m * (2 * m + 1) := by simp [Finset.sum_const, mul_comm]
  exact_mod_cast hbound

private lemma not_summable_of_le_one_div_two_mul_add_one {f : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hf : ∀ m : ℕ, C * (1 / (2 * (m : ℝ) + 1)) ≤ f m) (hsum : Summable f) : False := by
  have hharm : Summable fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) (hsum.mul_left C⁻¹)
    have h1 := mul_le_mul_of_nonneg_left (hf m) (inv_nonneg.2 hC.le)
    rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at h1
    calc (1 / 2 : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) = 1 / (2 * (m : ℝ) + 2) := by
          rw [one_div, one_div, ← mul_inv]; push_cast; ring_nf
      _ ≤ 1 / (2 * (m : ℝ) + 1) := by gcongr; linarith
      _ ≤ C⁻¹ * f m := h1
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 <| by
    simpa [Nat.cast_add, Nat.cast_one] using hharm.mul_left 2)

private lemma hermiteFunction_sq_le_of_lt_one {w₀ : ℝ} (hw0 : 0 < w₀) (hw1 : w₀ < 1)
    (n : ℕ) (v : ℝ) :
    w₀ ^ n * TauCeti.hermiteFunction n v ^ 2 ≤ (Real.sqrt (Real.pi * (1 - w₀ ^ 2)))⁻¹ := by
  have hs := Real.hasSum_hermiteFunction_bilinear (abs_lt.2 ⟨by linarith, hw1⟩) v v
  have hle := hs.summable.le_tsum n fun k _ ↦ by
    rw [mul_assoc]; exact mul_nonneg (pow_nonneg hw0.le k) (mul_self_nonneg _)
  rw [hs.tsum_eq, Real.mehlerKernel_def, one_div] at hle
  calc w₀ ^ n * TauCeti.hermiteFunction n v ^ 2
      = w₀ ^ n * TauCeti.hermiteFunction n v * TauCeti.hermiteFunction n v := by ring
    _ ≤ (Real.sqrt (Real.pi * (1 - w₀ ^ 2)))⁻¹ *
        Real.exp (-(((1 + w₀ ^ 2) * (v ^ 2 + v ^ 2) - 4 * w₀ * v * v) / (2 * (1 - w₀ ^ 2)))) := hle
    _ ≤ (Real.sqrt (Real.pi * (1 - w₀ ^ 2)))⁻¹ :=
        mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _)) <| by
          rw [Real.exp_le_one_iff, neg_nonpos,
            show (1 + w₀ ^ 2) * (v ^ 2 + v ^ 2) - 4 * w₀ * v * v =
              2 * (1 - w₀) ^ 2 * v ^ 2 by ring]
          exact div_nonneg (by positivity) (by nlinarith)

private lemma hermiteFunction_abs_bounded (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, |TauCeti.hermiteFunction n v| ≤ C := by
  let M := Real.sqrt (2 ^ n * (Real.sqrt (Real.pi * (1 - (2⁻¹ : ℝ) ^ 2)))⁻¹)
  refine ⟨M, Real.sqrt_nonneg _, fun v ↦ (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1 ?_⟩
  have h := hermiteFunction_sq_le_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1) n v
  rw [inv_pow] at h; rw [sq_abs, Real.sq_sqrt (by positivity)]
  calc TauCeti.hermiteFunction n v ^ 2 = 2 ^ n * ((2 ^ n)⁻¹ * TauCeti.hermiteFunction n v ^ 2) := by
        field_simp
    _ ≤ 2 ^ n * (Real.sqrt (Real.pi * (1 - (2⁻¹ : ℝ) ^ 2)))⁻¹ :=
        mul_le_mul_of_nonneg_left h (by positivity)

private lemma hasSum_even_ite {g : ℕ → ℝ} {S : ℝ} (hg : HasSum g S) :
    HasSum (fun n : ℕ ↦ if Even n then g (n / 2) else 0) S := by
  let f : ℕ → ℝ := fun n ↦ if Even n then g (n / 2) else 0
  have hsupp : Function.support f ⊆ Set.range (2 * · : ℕ → ℕ) := fun n hn ↦ by
    have hev : Even n := by by_contra hodd; simp [f, hodd] at hn
    obtain ⟨m, hm⟩ := hev; exact ⟨m, by simpa [two_mul] using hm.symm⟩
  rw [← hasSum_subtype_iff_of_support_subset hsupp]
  let e : ℕ ≃ Set.range (2 * · : ℕ → ℕ) :=
    Equiv.ofInjective (2 * ·) (mul_right_injective₀ two_ne_zero)
  rw [← e.hasSum_iff]; exact hg.congr_fun fun m ↦ by simp [f, e]

theorem integral_gaussianMercerEigfun1D_odd {σ τ : ℝ} (hτ : 0 < τ) (m : ℕ) :
    ∫ x : ℝ, gaussianMercerEigfun1D σ τ (2 * m + 1) x
        ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ))) = 0 := by
  let v := NNReal.mk (τ ^ 2) (sq_nonneg τ); have hv : v ≠ 0 := nnreal_sq_ne_zero hτ
  change ∫ x, _ ∂(gaussianReal 0 v) = 0; rw [integral_gaussianReal_eq_integral_smul hv]
  have hneg : ∫ x : ℝ, gaussianPDFReal 0 v x • gaussianMercerEigfun1D σ τ (2 * m + 1) x =
      -(∫ x : ℝ, gaussianPDFReal 0 v x • gaussianMercerEigfun1D σ τ (2 * m + 1) x) := by
    conv_lhs => rw [← integral_neg_eq_self _ volume]
    rw [← integral_neg]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    rw [gaussianPDFReal_def]; simp only [sub_zero, neg_sq, smul_eq_mul,
      gaussianMercerEigfun1D_neg, pow_add, pow_mul, one_pow, pow_one, one_mul]; ring
  linarith

private lemma gaussianMercer_ibp_step {a c s w : ℝ} (ha : 0 < a) (hc : 0 < c) (hs_pos : 0 < s)
    (hs2 : s ^ 2 = 2 * c) (hw : w = (c - a) / (c + a)) (k : ℕ) :
    (∫ x : ℝ, Real.exp (-a * x ^ 2) * TauCeti.hermiteFunction (k + 2) (s * x)) =
      w * Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + 2)) *
        ∫ x : ℝ, Real.exp (-a * x ^ 2) * TauCeti.hermiteFunction k (s * x) := by
  let F (x : ℝ) := Real.exp (-a * x ^ 2) * TauCeti.hermiteFunction (k + 1) (s * x)
  let F' (x : ℝ) := Real.exp (-a * x ^ 2) *
    ((s - 2 * a / s) * Real.sqrt (((k : ℝ) + 1) / 2) * TauCeti.hermiteFunction k (s * x) -
      (s + 2 * a / s) * Real.sqrt (((k : ℝ) + 2) / 2) * TauCeti.hermiteFunction (k + 2) (s * x))
  have hderiv (x : ℝ) : HasDerivAt F (F' x) x := by
    have he := (((hasDerivAt_id x).pow 2).const_mul (-a)).exp
    have hh := (TauCeti.hasDerivAt_hermiteFunction (k + 1) (s * x)).comp x
      ((hasDerivAt_id x).const_mul s)
    refine (he.mul hh).congr_deriv ?_
    have hmul0 := TauCeti.mul_hermiteFunction (k + 1) (s * x)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hmul0
    rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at hmul0
    have hmul' : x * TauCeti.hermiteFunction (k + 1) (s * x) =
        (Real.sqrt (((k : ℝ) + 2) / 2) * TauCeti.hermiteFunction (k + 2) (s * x) +
          Real.sqrt (((k : ℝ) + 1) / 2) * TauCeti.hermiteFunction k (s * x)) / s := by
      rw [eq_div_iff hs_pos.ne']; linear_combination hmul0
    calc Real.exp (-a * (id ^ 2) x) * (-a * (↑2 * id x ^ (2 - 1) * 1)) *
          (TauCeti.hermiteFunction (k + 1) ∘ HMul.hMul s) x +
          Real.exp (-a * (id ^ 2) x) * ((Real.sqrt ((↑(k + 1) : ℝ) / 2) *
            TauCeti.hermiteFunction (k + 1 - 1) (s * x) - Real.sqrt ((↑(k + 1) + 1) / 2) *
            TauCeti.hermiteFunction (k + 1 + 1) (s * x)) * (s * 1))
        = Real.exp (-a * x ^ 2) * (-2 * a * (x * TauCeti.hermiteFunction (k + 1) (s * x)) +
            s * (Real.sqrt (((k : ℝ) + 1) / 2) * TauCeti.hermiteFunction k (s * x) -
              Real.sqrt (((k : ℝ) + 2) / 2) * TauCeti.hermiteFunction (k + 2) (s * x))) := by
            simp only [id_eq, Pi.pow_apply, Function.comp_apply, Nat.add_sub_cancel,
              Nat.cast_add, Nat.cast_one]
            rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]; ring
      _ = F' x := by rw [hmul']; dsimp only [F']; ring
  obtain ⟨C_bd, _, hbd⟩ := hermiteFunction_abs_bounded (k + 1)
  have htend0 : Tendsto (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop ha).congr
      fun x ↦ by dsimp only [Function.comp_apply]; rw [neg_mul]
  have htend0' : Tendsto (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) atBot (𝓝 0) :=
    (htend0.comp tendsto_neg_atBot_atTop).congr fun x ↦ by
      dsimp only [Function.comp_apply]; rw [neg_sq]
  have hF_bd (x : ℝ) : ‖F x‖ ≤ Real.exp (-a * x ^ 2) * C_bd := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hbd _) (Real.exp_pos _).le
  have hJ_int (r : ℕ) : Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2) *
      TauCeti.hermiteFunction r (s * x)) := by
    obtain ⟨Cr, _, hbr⟩ := hermiteFunction_abs_bounded r
    refine (integrable_exp_neg_mul_sq ha |>.const_mul Cr).mono'
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).mul
        ((TauCeti.continuous_hermiteFunction r).comp
          (continuous_const.mul continuous_id))).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm Cr]
    exact mul_le_mul_of_nonneg_left (hbr _) (Real.exp_pos _).le
  have hF'_eq : F' = fun x ↦ ((s - 2 * a / s) * Real.sqrt (((k : ℝ) + 1) / 2)) *
      (Real.exp (-a * x ^ 2) * TauCeti.hermiteFunction k (s * x)) -
      ((s + 2 * a / s) * Real.sqrt (((k : ℝ) + 2) / 2)) *
      (Real.exp (-a * x ^ 2) * TauCeti.hermiteFunction (k + 2) (s * x)) :=
    funext fun _ ↦ by dsimp only [F']; ring
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv
    (hF'_eq ▸ ((hJ_int k).const_mul _).sub ((hJ_int (k + 2)).const_mul _))
    (squeeze_zero_norm hF_bd (by simpa only [zero_mul] using htend0'.mul_const C_bd))
    (squeeze_zero_norm hF_bd (by simpa only [zero_mul] using htend0.mul_const C_bd))
  rw [sub_self, hF'_eq, integral_sub ((hJ_int k).const_mul _) ((hJ_int (k + 2)).const_mul _),
    integral_const_mul, integral_const_mul] at hzero
  have hw_rat : (s - 2 * a / s) / (s + 2 * a / s) = w := by
    rw [hw, div_eq_div_iff (by positivity) (by positivity)]
    calc (s - 2 * a / s) * (c + a) = (s ^ 2 - 2 * a) * (c + a) / s := by field_simp [hs_pos.ne']
      _ = (c - a) * (s ^ 2 + 2 * a) / s := by rw [hs2]; ring
      _ = (c - a) * (s + 2 * a / s) := by field_simp [hs_pos.ne']
  have hrt : Real.sqrt (((k : ℝ) + 1) / 2) / Real.sqrt (((k : ℝ) + 2) / 2) =
      Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + 2)) := by
    rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp
  have hne : (s + 2 * a / s) * Real.sqrt (((k : ℝ) + 2) / 2) ≠ 0 := by positivity
  rw [← hw_rat, ← hrt, div_mul_div_comm, div_mul_eq_mul_div, eq_div_iff hne]
  linarith [hzero]

theorem integral_gaussianMercerEigfun1D_even {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (m : ℕ) :
    ∫ x : ℝ, gaussianMercerEigfun1D σ τ (2 * m) x
        ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ))) =
      Real.sqrt (2 * Real.sqrt (gaussianMercerA τ * gaussianMercerC σ τ) /
          (gaussianMercerA τ + gaussianMercerC σ τ)) *
        Real.sqrt ((2 * m).factorial : ℝ) / (2 ^ m * (m.factorial : ℝ)) *
        gaussianMercerW σ τ ^ m := by
  have ha := gaussianMercerA_pos hτ; have hc := gaussianMercerC_pos hσ hτ
  let a := gaussianMercerA τ; let c := gaussianMercerC σ τ; let w := gaussianMercerW σ τ
  let v := NNReal.mk (τ ^ 2) (sq_nonneg τ); have hv : v ≠ 0 := nnreal_sq_ne_zero hτ
  let s := Real.sqrt (2 * c); have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  let P := (Real.pi / (2 * a)) ^ (1 / 4 : ℝ) * (2 * c) ^ (1 / 4 : ℝ) * Real.sqrt (2 * a / Real.pi)
  let J (k : ℕ) : ℝ := ∫ x : ℝ, Real.exp (-a * x ^ 2) * TauCeti.hermiteFunction k (s * x)
  have hI_eq (k : ℕ) : ∫ x : ℝ, gaussianMercerEigfun1D σ τ k x ∂(gaussianReal 0 v) = P * J k := by
    rw [integral_gaussianReal_eq_integral_smul hv, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    rw [smul_eq_mul, gaussianPDFReal_eq_density hτ x, gaussianMercerEigfun1D_def]
    calc _ = P * (Real.exp (a * x ^ 2) * Real.exp (-2 * a * x ^ 2) *
          TauCeti.hermiteFunction k (s * x)) := by dsimp only [P, a, c, s]; ring
      _ = _ := by rw [← Real.exp_add, show a * x ^ 2 + -2 * a * x ^ 2 = -a * x ^ 2 by ring]
  have hJ0 : P * J 0 = Real.sqrt (2 * Real.sqrt (a * c) / (a + c)) := by
    have hint0 : J 0 = (Real.pi ^ (1 / 4 : ℝ))⁻¹ * Real.sqrt (Real.pi / (a + c)) := by
      have hrew : (fun x : ℝ ↦ Real.exp (-a * x ^ 2) * TauCeti.hermiteFunction 0 (s * x)) =
          fun x ↦ (Real.pi ^ (1 / 4 : ℝ))⁻¹ * Real.exp (-(a + c) * x ^ 2) := by
        ext x; rw [TauCeti.hermiteFunction_zero, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul Real.pi_pos.le, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num,
          mul_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv,
          show (2 * c * x ^ 2) / 2 = c * x ^ 2 by ring, ← mul_assoc, ← Real.exp_add,
          show -a * x ^ 2 + -(c * x ^ 2) = -(a + c) * x ^ 2 by ring]; ring
      rw [show J 0 = ∫ x, _ from rfl, hrew, integral_const_mul, integral_gaussian (a + c)]
    refine (sq_eq_sq₀ (by rw [hint0]; positivity) (by positivity)).1 ?_
    rw [hint0, mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2) a,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2) c, Real.sqrt_mul ha.le c,
      show 2 * a = 2 * (Real.sqrt a * Real.sqrt a) by rw [Real.mul_self_sqrt ha.le]]
    field_simp [Real.pi_ne_zero, ha.ne', Real.sqrt_ne_zero'.2 Real.pi_pos,
      Real.sqrt_ne_zero'.2 ha, Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [hI_eq (2 * m)]; change P * J (2 * m) = Real.sqrt (2 * Real.sqrt (a * c) / (a + c)) *
    Real.sqrt ((2 * m).factorial : ℝ) / (2 ^ m * (m.factorial : ℝ)) * w ^ m
  induction m with
  | zero => simpa only [mul_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, mul_one,
      pow_zero, div_one] using hJ0
  | succ m ihm =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
    have hstep : J (2 * m + 2) =
        w * Real.sqrt ((((2 * m : ℕ) : ℝ) + 1) / (((2 * m : ℕ) : ℝ) + 2)) * J (2 * m) :=
      gaussianMercer_ibp_step ha hc hs_pos (Real.sq_sqrt (by positivity))
        (gaussianMercerW_eq_sub_div_add hσ hτ) (2 * m)
    rw [hstep]
    have hsq_rt : Real.sqrt ((((2 * m : ℕ) : ℝ) + 1) / (((2 * m : ℕ) : ℝ) + 2)) =
        Real.sqrt ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) / (2 * ((m : ℝ) + 1)) := by
      rw [show ((2 * m : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 1 by push_cast; ring,
        show ((2 * m : ℕ) : ℝ) + 2 = 2 * (m : ℝ) + 2 by push_cast; ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        div_eq_div_iff (by positivity) (by positivity),
        show 2 * ((m : ℝ) + 1) = 2 * (m : ℝ) + 2 by ring, mul_assoc,
        Real.mul_self_sqrt (by positivity)]
    have hf_step : ((2 * (m + 1)).factorial : ℝ) =
        (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) * ((2 * m).factorial : ℝ) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    calc P * (w * Real.sqrt ((((2 * m : ℕ) : ℝ) + 1) / (((2 * m : ℕ) : ℝ) + 2)) * J (2 * m))
        = w * Real.sqrt ((((2 * m : ℕ) : ℝ) + 1) / (((2 * m : ℕ) : ℝ) + 2)) * (P * J (2 * m)) := by
            ring
      _ = w * (Real.sqrt ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) / (2 * ((m : ℝ) + 1))) *
          (Real.sqrt (2 * Real.sqrt (a * c) / (a + c)) * Real.sqrt ((2 * m).factorial : ℝ) /
            (2 ^ m * (m.factorial : ℝ)) * w ^ m) := by rw [hsq_rt, ihm]
      _ = Real.sqrt (2 * Real.sqrt (a * c) / (a + c)) *
          (Real.sqrt ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) * Real.sqrt ((2 * m).factorial : ℝ)) /
          ((2 ^ m * 2) * (((m : ℝ) + 1) * (m.factorial : ℝ))) * (w * w ^ m) := by
            field_simp [(by positivity : 2 * ((m : ℝ) + 1) ≠ 0),
              (by positivity : (2 : ℝ) ^ m * (m.factorial : ℝ) ≠ 0)]
      _ = Real.sqrt (2 * Real.sqrt (a * c) / (a + c)) *
          Real.sqrt ((2 * (m + 1)).factorial : ℝ) / (2 ^ (m + 1) * ((m + 1).factorial : ℝ)) *
          w ^ (m + 1) := by
            rw [← Real.sqrt_mul (by positivity), ← hf_step, pow_succ, Nat.factorial_succ]
            push_cast; ring

theorem integral_gaussianMercerEigfun1D_even_sq {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (m : ℕ) :
    (∫ x : ℝ, gaussianMercerEigfun1D σ τ (2 * m) x
        ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))) ^ 2 =
      (2 * Real.sqrt (gaussianMercerA τ * gaussianMercerC σ τ) /
          (gaussianMercerA τ + gaussianMercerC σ τ)) *
        (((2 * m).factorial : ℝ) / (4 ^ m * (m.factorial : ℝ) ^ 2)) *
        gaussianMercerW σ τ ^ (2 * m) := by
  have ha := gaussianMercerA_pos hτ; have hc := gaussianMercerC_pos hσ hτ
  rw [integral_gaussianMercerEigfun1D_even hσ hτ m, mul_pow, div_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _), mul_pow,
    show (2 ^ m : ℝ) ^ 2 = 4 ^ m by rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num,
    ← pow_mul, mul_comm m 2]; ring

private lemma abs_integral_mul_eigfun1D_bound {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (u : ℝ), u ∈ Set.Icc (-R) R →
      ‖(∫ y : ℝ, gaussianMercerEigfun1D σ τ n y
            ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))) *
          gaussianMercerEigfun1D σ τ n u‖ ≤
        if Even n then K * (gaussianMercerW σ τ / ((gaussianMercerW σ τ + 1) / 2)) ^ (n / 2)
          else 0 := by
  have ha := gaussianMercerA_pos hτ; have hc := gaussianMercerC_pos hσ hτ
  have hw0 := gaussianMercerW_pos hσ hτ; have hw1 := gaussianMercerW_lt_one hσ hτ
  let w₀ := (gaussianMercerW σ τ + 1) / 2
  have hw₀_pos : 0 < w₀ := by dsimp only [w₀]; linarith
  have hw₀_lt1 : w₀ < 1 := by dsimp only [w₀]; linarith
  let C₀ := Real.sqrt (2 * Real.sqrt (gaussianMercerA τ * gaussianMercerC σ τ) /
    (gaussianMercerA τ + gaussianMercerC σ τ))
  let M₀ := Real.sqrt ((Real.sqrt (Real.pi * (1 - w₀ ^ 2)))⁻¹)
  refine ⟨C₀ * (Real.pi / (2 * gaussianMercerA τ)) ^ (1 / 4 : ℝ) *
    (2 * gaussianMercerC σ τ) ^ (1 / 4 : ℝ) * Real.exp (gaussianMercerA τ * R ^ 2) * M₀,
    by positivity, fun n u hu ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := (Nat.even_add).2 ⟨fun h ↦ h, fun h ↦ h⟩
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hev hn, show m + m = 2 * m by omega,
      Nat.mul_div_right m two_pos]
    have hI : |∫ y : ℝ, gaussianMercerEigfun1D σ τ (2 * m) y
        ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))| ≤ C₀ * gaussianMercerW σ τ ^ m := by
      rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs,
        integral_gaussianMercerEigfun1D_even_sq hσ hτ m, mul_pow, Real.sq_sqrt (by positivity),
        ← pow_mul, mul_comm m 2]
      have hfac := two_mul_factorial_div_le_one m
      calc _ ≤ 2 * Real.sqrt (gaussianMercerA τ * gaussianMercerC σ τ) /
            (gaussianMercerA τ + gaussianMercerC σ τ) * 1 * gaussianMercerW σ τ ^ (2 * m) := by
            gcongr
        _ = _ := by ring
    have hh : |TauCeti.hermiteFunction (2 * m) (Real.sqrt (2 * gaussianMercerC σ τ) * u)| ≤
        M₀ * (w₀ ^ m)⁻¹ := by
      rw [le_mul_inv_iff₀ (pow_pos hw₀_pos m), mul_comm]
      refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1 ?_
      rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m 2]
      exact hermiteFunction_sq_le_of_lt_one hw₀_pos hw₀_lt1 (2 * m) _
    have hu2 : u ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 hu) 2
    have hexp : Real.exp (gaussianMercerA τ * u ^ 2) ≤ Real.exp (gaussianMercerA τ * R ^ 2) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu2 ha.le)
    rw [Real.norm_eq_abs, abs_mul, gaussianMercerEigfun1D_def, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_of_pos (Real.exp_pos _)]
    calc _ ≤ (C₀ * gaussianMercerW σ τ ^ m) *
          ((Real.pi / (2 * gaussianMercerA τ)) ^ (1 / 4 : ℝ) *
            (2 * gaussianMercerC σ τ) ^ (1 / 4 : ℝ) *
            Real.exp (gaussianMercerA τ * R ^ 2) * (M₀ * (w₀ ^ m)⁻¹)) := by gcongr
      _ = _ := by
          dsimp only [w₀]; simp only [div_pow]; rw [div_div_eq_mul_div, inv_div]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_two_mul_add_one m),
      integral_gaussianMercerEigfun1D_odd hτ m, zero_mul, norm_zero]

private lemma summable_abs_integral_mul_eigfun1D {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (x : ℝ) :
    Summable fun n : ℕ ↦ ‖(∫ y : ℝ, gaussianMercerEigfun1D σ τ n y
      ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))) * gaussianMercerEigfun1D σ τ n x‖ := by
  obtain ⟨K, _, hbd⟩ := abs_integral_mul_eigfun1D_bound hσ hτ |x|
  have hw0 := gaussianMercerW_pos hσ hτ; have hw1 := gaussianMercerW_lt_one hσ hτ
  let w₀ := (gaussianMercerW σ τ + 1) / 2
  have hgeom : Summable fun m : ℕ ↦ K * (gaussianMercerW σ τ / w₀) ^ m :=
    (summable_geometric_of_lt_one (div_nonneg hw0.le (by dsimp only [w₀]; linarith))
      ((div_lt_one (by dsimp only [w₀]; linarith)).2 (by dsimp only [w₀]; linarith))).mul_left K
  exact .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hbd n x (abs_le.1 le_rfl))
    (hasSum_even_ite hgeom.hasSum).summable

theorem hasSum_integral_mul_gaussianMercerEigfun1D {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (x : ℝ) :
    HasSum (fun n : ℕ ↦
        (∫ y : ℝ, gaussianMercerEigfun1D σ τ n y
            ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))) *
          gaussianMercerEigfun1D σ τ n x) 1 := by
  have ha := gaussianMercerA_pos hτ; have hc := gaussianMercerC_pos hσ hτ
  have hw0 := gaussianMercerW_pos hσ hτ; have hw1 := gaussianMercerW_lt_one hσ hτ
  let a := gaussianMercerA τ; let c := gaussianMercerC σ τ
  let v := NNReal.mk (τ ^ 2) (sq_nonneg τ); have hv : v ≠ 0 := nnreal_sq_ne_zero hτ
  let I : ℕ → ℝ := fun n ↦ ∫ y : ℝ, gaussianMercerEigfun1D σ τ n y ∂(gaussianReal 0 v)
  let g : ℝ → ℝ := fun u ↦ ∑' n : ℕ, I n * gaussianMercerEigfun1D σ τ n u
  have hg_summ (u : ℝ) : Summable fun n : ℕ ↦ I n * gaussianMercerEigfun1D σ τ n u :=
    (summable_abs_integral_mul_eigfun1D hσ hτ u).of_norm
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro u₀
    obtain ⟨K, _, hbd⟩ := abs_integral_mul_eigfun1D_bound hσ hτ (|u₀| + 1)
    let w₀ := (gaussianMercerW σ τ + 1) / 2
    have hsum_bd : Summable fun n : ℕ ↦
        if Even n then K * (gaussianMercerW σ τ / w₀) ^ (n / 2) else 0 :=
      (hasSum_even_ite ((summable_geometric_of_lt_one
        (div_nonneg hw0.le (by dsimp only [w₀]; linarith))
        ((div_lt_one (by dsimp only [w₀]; linarith)).2 (by dsimp only [w₀]; linarith))).mul_left
        K).hasSum).summable
    exact (continuousOn_tsum (fun n ↦ (continuous_const.mul
        (continuous_gaussianMercerEigfun1D σ τ n)).continuousOn) hsum_bd hbd).continuousAt
      (Icc_mem_nhds (by linarith [neg_abs_le u₀]) (by linarith [le_abs_self u₀]))
  let μw : Measure ℝ := volume.withDensity fun z ↦ ENNReal.ofReal (gaussianPDFReal 0 v z)
  have hμ_eq : gaussianReal 0 v = μw := by rw [gaussianReal_of_var_ne_zero 0 hv, gaussianPDF_def]
  have : IsProbabilityMeasure μw := hμ_eq ▸ inferInstance
  have hw_pos : ∀ᵐ z ∂(volume : Measure ℝ), 0 < gaussianPDFReal 0 v z :=
    .of_forall fun z ↦ gaussianPDFReal_pos 0 v z hv
  have hw_meas : AEMeasurable (gaussianPDFReal 0 v) volume :=
    Continuous.aemeasurable (by rw [funext (gaussianPDFReal_eq_density hτ)]; fun_prop)
  let e₁ : Lp ℝ 2 μw ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    TauCeti.weightL2Isometry ℝ volume (gaussianPDFReal 0 v) hw_pos hw_meas
  let s := Real.sqrt (2 * c); have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  let e₂ : Lp ℝ 2 (volume : Measure ℝ) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    Measure.dilateLp volume 2 s⁻¹ (inv_pos.2 hs_pos)
  let b_w (n : ℕ) : Lp ℝ 2 μw := e₁.symm (e₂ (TauCeti.hermiteHilbertBasis ℝ n))
  have hb_coe (n : ℕ) : (b_w n : ℝ → ℝ) =ᵐ[μw] gaussianMercerEigfun1D σ τ n := by
    have hac : μw ≪ (volume : Measure ℝ) := withDensity_absolutelyContinuous _ _
    have h1 := TauCeti.coeFn_weightL2Isometry_symm ℝ volume (gaussianPDFReal 0 v) hw_pos hw_meas
      (e₂ (TauCeti.hermiteHilbertBasis ℝ n))
    have h2 := Measure.coeFn_dilateLp (μ := (volume : Measure ℝ)) (p := 2) (inv_pos.2 hs_pos)
      (TauCeti.hermiteHilbertBasis ℝ n)
    have h3_base : ⇑(TauCeti.hermiteHilbertBasis ℝ n) =ᵐ[volume] TauCeti.hermiteFunction n := by
      rw [TauCeti.coe_hermiteHilbertBasis]
      simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
        TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℝ) n
    have h3 := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
      (inv_ne_zero (inv_ne_zero hs_pos.ne'))).ae h3_base
    filter_upwards [hac.ae_le h1, hac.ae_le h2, hac.ae_le h3] with z hz1 hz2 hz3
    rw [hz1, hz2, hz3]
    simp only [smul_eq_mul, inv_inv, Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat]
    have hr_s : (s⁻¹) ^ (-(1 / 2 : ℝ)) = (2 * c) ^ (1 / 4 : ℝ) := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg]
      dsimp only [s]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
    have hdens_inv : (Real.sqrt (gaussianPDFReal 0 v z))⁻¹ =
        (Real.pi / (2 * a)) ^ (1 / 4 : ℝ) * Real.exp (a * z ^ 2) := by
      rw [gaussianPDFReal_eq_density hτ z, Real.sqrt_mul (by positivity),
        show Real.exp (-2 * a * z ^ 2) = Real.exp (-a * z ^ 2) * Real.exp (-a * z ^ 2) by
          rw [← Real.exp_add]; congr 1; ring, Real.sqrt_mul_self (Real.exp_pos _).le, mul_inv,
        ← Real.exp_neg, show -(-a * z ^ 2) = a * z ^ 2 by ring, ← Real.sqrt_inv, ← Real.sqrt_inv,
        inv_div, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]
    rw [hr_s, hdens_inv, gaussianMercerEigfun1D_def]; ring
  let one_w : Lp ℝ 2 μw := Lp.const 2 μw (1 : ℝ)
  have hhas_l2 : HasSum (fun n : ℕ ↦ I n • b_w n) one_w := by
    have hmap := ((TauCeti.hermiteHilbertBasis ℝ).hasSum_repr (e₂.symm (e₁ one_w))).mapL
      (e₁.symm.toLinearIsometry.toContinuousLinearMap.comp
        e₂.toLinearIsometry.toContinuousLinearMap)
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, map_smul, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.symm_apply_apply] at hmap
    refine hmap.congr_fun fun n ↦ ?_
    have hcoord : (TauCeti.hermiteHilbertBasis ℝ).repr (e₂.symm (e₁ one_w)) n = I n := by
      rw [HilbertBasis.repr_apply_apply, ← e₂.inner_map_map, e₂.apply_symm_apply,
        ← e₁.symm.inner_map_map, e₁.symm_apply_apply]
      change inner ℝ (b_w n) one_w = I n; rw [L2.inner_def]
      calc ∫ z, ⟪(b_w n : ℝ → ℝ) z, (one_w : ℝ → ℝ) z⟫_ℝ ∂μw
          = ∫ z, gaussianMercerEigfun1D σ τ n z ∂μw := integral_congr_ae <| by
              filter_upwards [hb_coe n, Lp.coeFn_const 2 μw (1 : ℝ)] with z hbz h1z
              rw [hbz, h1z, RCLike.inner_apply, conj_trivial]
              dsimp only [Function.const_apply]; rw [one_mul]
        _ = I n := by rw [← hμ_eq]
    rw [hcoord]
  obtain ⟨ns, hns, hae_sub⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hhas_l2.comp tendsto_finset_range)).exists_seq_tendsto_ae
  have hS_ae (N : ℕ) : ((∑ n ∈ Finset.range N, I n • b_w n : Lp ℝ 2 μw) : ℝ → ℝ) =ᵐ[μw]
      fun z ↦ ∑ n ∈ Finset.range N, I n * gaussianMercerEigfun1D σ τ n z := by
    have hterm (n : ℕ) : ((I n • b_w n : Lp ℝ 2 μw) : ℝ → ℝ) =ᵐ[μw]
        fun z ↦ I n * gaussianMercerEigfun1D σ τ n z := by
      filter_upwards [Lp.coeFn_smul (I n) (b_w n), hb_coe n] with z hsz hbz
      rw [hsz, Pi.smul_apply, smul_eq_mul, hbz]
    filter_upwards [Lp.coeFn_finsetSum (Finset.range N) (fun n ↦ I n • b_w n),
      ae_all_iff.2 hterm] with z hz1 hz2
    rw [hz1, Finset.sum_apply]; exact Finset.sum_congr rfl fun n _ ↦ hz2 n
  have hae_g : g =ᵐ[μw] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hae_sub, ae_all_iff.2 hS_ae, Lp.coeFn_const 2 μw (1 : ℝ)] with z htz hsz h1z
    have h1z' : (one_w : ℝ → ℝ) z = 1 := h1z
    have h1 : Tendsto (fun k ↦ ∑ n ∈ Finset.range (ns k), I n * gaussianMercerEigfun1D σ τ n z)
        atTop (𝓝 1) := h1z' ▸ htz.congr' (.of_forall fun k ↦ hsz (ns k))
    have h2 : Tendsto (fun k ↦ ∑ n ∈ Finset.range (ns k), I n * gaussianMercerEigfun1D σ τ n z)
        atTop (𝓝 (g z)) := (hg_summ z).hasSum.comp (tendsto_finset_range.comp hns.tendsto_atTop)
    exact tendsto_nhds_unique h2 h1
  have : (gaussianReal 0 v).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 hv).isOpenPosMeasure
  have hg_eq : g = fun _ ↦ 1 :=
    (gaussianReal 0 v).eq_of_ae_eq (hμ_eq ▸ hae_g) hg_cont continuous_const
  exact congrFun hg_eq x ▸ (hg_summ x).hasSum

theorem summable_const_sq_div_eigval_rpow {d : ℕ} {σ τ β : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hβ1 : β < 1) (c : ℝ) :
    Summable (fun α : Fin d → ℕ ↦
      (c * ∏ j : Fin d, ∫ x : ℝ, gaussianMercerEigfun1D σ τ (α j) x
          ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))) ^ 2 /
        gaussianMercerEigval d σ τ α ^ β) := by
  have h1d : Summable fun n : ℕ ↦
      (∫ x : ℝ, gaussianMercerEigfun1D σ τ n x
          ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))) ^ 2 /
        gaussianMercerEigval1D σ τ n ^ β := by
    have ha := gaussianMercerA_pos hτ; have hc := gaussianMercerC_pos hσ hτ
    have hw0 := gaussianMercerW_pos hσ hτ; have hw1 := gaussianMercerW_lt_one hσ hτ
    let lam0 := gaussianMercerEigval1D σ τ 0; have hlam0 : 0 < lam0 :=
      gaussianMercerEigval1D_pos hσ hτ 0
    let K₀ := (2 * Real.sqrt (gaussianMercerA τ * gaussianMercerC σ τ) /
      (gaussianMercerA τ + gaussianMercerC σ τ)) / lam0 ^ β
    have hgeom : Summable fun m : ℕ ↦ K₀ * (gaussianMercerW σ τ ^ (2 * (1 - β))) ^ m :=
      (summable_geometric_of_lt_one (Real.rpow_nonneg hw0.le _)
        (Real.rpow_lt_one hw0.le hw1 (by linarith))).mul_left K₀
    have heven : Summable fun m : ℕ ↦
        (∫ x : ℝ, gaussianMercerEigfun1D σ τ (2 * m) x
            ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))) ^ 2 /
          gaussianMercerEigval1D σ τ (2 * m) ^ β := by
      refine Summable.of_nonneg_of_le (fun m ↦ div_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (gaussianMercerEigval1D_pos hσ hτ _).le _)) (fun m ↦ ?_) hgeom
      rw [integral_gaussianMercerEigfun1D_even_sq hσ hτ m]
      have hlam : gaussianMercerEigval1D σ τ (2 * m) ^ β =
          lam0 ^ β * (gaussianMercerW σ τ ^ (2 * β)) ^ m := by
        rw [show gaussianMercerEigval1D σ τ (2 * m) = lam0 * gaussianMercerW σ τ ^ (2 * m) by
            simp [lam0, gaussianMercerEigval1D_def],
          Real.mul_rpow hlam0.le (pow_nonneg hw0.le _), ← Real.rpow_natCast (gaussianMercerW σ τ),
          ← Real.rpow_mul hw0.le, ← Real.rpow_natCast (gaussianMercerW σ τ ^ (2 * β)),
          ← Real.rpow_mul hw0.le, show ((2 * m : ℕ) : ℝ) * β = 2 * β * (m : ℝ) by push_cast; ring]
      have hfac := two_mul_factorial_div_le_one m
      have hw_split : gaussianMercerW σ τ ^ (2 * m) / (gaussianMercerW σ τ ^ (2 * β)) ^ m =
          (gaussianMercerW σ τ ^ (2 * (1 - β))) ^ m := by
        rw [← Real.rpow_natCast (gaussianMercerW σ τ) (2 * m),
          ← Real.rpow_natCast (gaussianMercerW σ τ ^ (2 * β)) m, ← Real.rpow_mul hw0.le,
          ← Real.rpow_natCast (gaussianMercerW σ τ ^ (2 * (1 - β))) m, ← Real.rpow_mul hw0.le,
          ← Real.rpow_sub hw0, show ((2 * m : ℕ) : ℝ) - 2 * β * (m : ℝ) =
            2 * (1 - β) * (m : ℝ) by push_cast; ring]
      rw [hlam]
      calc _ ≤ (2 * Real.sqrt (gaussianMercerA τ * gaussianMercerC σ τ) /
              (gaussianMercerA τ + gaussianMercerC σ τ)) * 1 * gaussianMercerW σ τ ^ (2 * m) /
              (lam0 ^ β * (gaussianMercerW σ τ ^ (2 * β)) ^ m) := by gcongr
        _ = K₀ * (gaussianMercerW σ τ ^ (2 * m) / (gaussianMercerW σ τ ^ (2 * β)) ^ m) := by
            dsimp only [K₀]; ring
        _ = _ := by rw [hw_split]
    refine (hasSum_even_ite heven.hasSum).summable.congr fun n ↦ ?_
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp only [show m + m = 2 * m by omega, even_two_mul, ↓reduceIte, Nat.mul_div_right m two_pos]
    · simp only [Nat.not_even_two_mul_add_one m, ↓reduceIte,
        integral_gaussianMercerEigfun1D_odd hτ m, zero_pow two_ne_zero, zero_div]
  have hpi := (summable_norm_and_tsum_prod_fin (fun (_ : Fin d) n ↦
    (∫ x : ℝ, gaussianMercerEigfun1D σ τ n x
        ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))) ^ 2 /
      gaussianMercerEigval1D σ τ n ^ β) fun _ ↦ h1d.norm).1.of_norm
  refine (hpi.mul_left (c ^ 2)).congr fun α ↦ ?_
  have hprod_rpow : gaussianMercerEigval d σ τ α ^ β =
      ∏ j : Fin d, gaussianMercerEigval1D σ τ (α j) ^ β := by
    rw [gaussianMercerEigval_def]
    exact (Real.finsetProd_rpow Finset.univ _
      (fun j _ ↦ (gaussianMercerEigval1D_pos hσ hτ (α j)).le) β).symm
  rw [mul_pow, ← Finset.prod_pow, hprod_rpow, mul_div_assoc, ← Finset.prod_div_distrib]

private lemma integral_const_mul_gaussianMercerEigfun {d : ℕ} {σ τ : ℝ} (c : ℝ) (α : Fin d → ℕ) :
    ∫ x, c * gaussianMercerEigfun d σ τ α x ∂(gaussianMeasurePi d τ) =
      c * ∏ j : Fin d, ∫ u : ℝ, gaussianMercerEigfun1D σ τ (α j) u
        ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ))) := by
  have hm_toLp : Measurable (WithLp.equiv 2 (Fin d → ℝ)).symm := WithLp.measurable_toLp 2 _
  rw [integral_const_mul, gaussianMeasurePi_def,
    integral_map hm_toLp.aemeasurable
      (continuous_gaussianMercerEigfun d σ τ α).aestronglyMeasurable,
    show (fun x : Fin d → ℝ ↦ gaussianMercerEigfun d σ τ α
        ((WithLp.equiv 2 (Fin d → ℝ)).symm x)) =
        fun x ↦ ∏ j, gaussianMercerEigfun1D σ τ (α j) (x j) from
      funext fun x ↦ by simp only [gaussianMercerEigfun_def]; rfl, integral_fintype_prod_eq_prod]

theorem exists_mercerPowerSpace_const {d : ℕ} {σ τ β : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hβ1 : β < 1) (c : ℝ) :
    ∃ f : MercerPowerSpace (gaussianMercerExpansion d σ τ hσ hτ) β,
      (∀ α : Fin d → ℕ,
        f.toLp α * (gaussianMercerExpansion d σ τ hσ hτ).eigval α ^ (β / 2) =
          ∫ x, c * (gaussianMercerExpansion d σ τ hσ hτ).eigfun α x
            ∂(gaussianMeasurePi d τ)) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        HasSum (fun α : Fin d → ℕ ↦
            f.toLp α * (gaussianMercerExpansion d σ τ hσ hτ).eigval α ^ (β / 2) *
              (gaussianMercerExpansion d σ τ hσ hτ).eigfun α x) c) := by
  let M := gaussianMercerExpansion d σ τ hσ hτ
  let coeff (α : Fin d → ℕ) : ℝ :=
    (∫ x, c * M.eigfun α x ∂(gaussianMeasurePi d τ)) / M.eigval α ^ (β / 2)
  have hmem : Memℓp coeff 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two]
    refine (summable_const_sq_div_eigval_rpow (d := d) hσ hτ hβ1 c).congr fun α ↦ ?_
    rw [sq_abs, div_pow, ← Real.rpow_natCast (M.eigval α ^ (β / 2)) 2,
      ← Real.rpow_mul (M.eigval_pos α).le, show β / 2 * ((2 : ℕ) : ℝ) = β by ring,
      gaussianMercerExpansion_eigfun, integral_const_mul_gaussianMercerEigfun c α,
      gaussianMercerExpansion_eigval]
  let f : MercerPowerSpace M β := ⟨⟨coeff, hmem⟩⟩
  refine ⟨f, fun α ↦ div_mul_cancel₀ _ (Real.rpow_pos_of_pos (M.eigval_pos α) _).ne',
    fun x ↦ ?_⟩
  have hpair := summable_norm_and_tsum_prod_fin (fun j n ↦
    (∫ u : ℝ, gaussianMercerEigfun1D σ τ n u
        ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))) *
      gaussianMercerEigfun1D σ τ n (x j))
    (fun j ↦ summable_abs_integral_mul_eigfun1D hσ hτ (x j))
  have hsum_prod : HasSum (fun α : Fin d → ℕ ↦ ∏ j : Fin d,
      (∫ u : ℝ, gaussianMercerEigfun1D σ τ (α j) u
          ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))) *
        gaussianMercerEigfun1D σ τ (α j) (x j)) 1 := by
    refine hpair.1.of_norm.hasSum_iff.2 ?_; rw [hpair.2]
    exact Finset.prod_eq_one fun j _ ↦
      (hasSum_integral_mul_gaussianMercerEigfun1D hσ hτ (x j)).tsum_eq
  refine ((mul_one c ▸ hsum_prod.mul_left c)).congr_fun fun α ↦ ?_
  have hdiv : f.toLp α * M.eigval α ^ (β / 2) = ∫ y, c * M.eigfun α y ∂(gaussianMeasurePi d τ) :=
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos (M.eigval_pos α) _).ne'
  rw [hdiv, gaussianMercerExpansion_eigfun, integral_const_mul_gaussianMercerEigfun c α,
    gaussianMercerEigfun_def, mul_assoc, ← Finset.prod_mul_distrib]

theorem not_summable_const_sq_div_eigval {d : ℕ} (hd : 1 ≤ d) {σ τ c : ℝ} (hσ : 0 < σ)
    (hτ : 0 < τ) (hc : c ≠ 0) :
    ¬ Summable (fun α : Fin d → ℕ ↦
      (c * ∏ j : Fin d, ∫ x : ℝ, gaussianMercerEigfun1D σ τ (α j) x
          ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))) ^ 2 /
        gaussianMercerEigval d σ τ α) := by
  intro hsum
  have ha := gaussianMercerA_pos hτ; have hcp := gaussianMercerC_pos hσ hτ
  let j₀ : Fin d := ⟨0, hd⟩; let inj : ℕ → Fin d → ℕ := fun m j ↦ if j = j₀ then 2 * m else 0
  have hinj : Function.Injective inj := fun m₁ m₂ hm ↦ by
    have h : 2 * m₁ = 2 * m₂ := by simpa [inj] using congrFun hm j₀
    omega
  have hcomp := hsum.comp_injective hinj
  let I₀ := ∫ x : ℝ, gaussianMercerEigfun1D σ τ 0 x
    ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))
  let lam0 := gaussianMercerEigval1D σ τ 0
  have hI₀_pos : 0 < I₀ ^ 2 := by
    have h := integral_gaussianMercerEigfun1D_even_sq hσ hτ 0
    simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one] at h
    change I₀ ^ 2 = _ at h; rw [h]; positivity
  have hlam0_pos : 0 < lam0 := gaussianMercerEigval1D_pos hσ hτ 0
  let C_pref := c ^ 2 * (I₀ ^ 2 / lam0) ^ (d - 1) *
    ((2 * Real.sqrt (gaussianMercerA τ * gaussianMercerC σ τ) /
      (gaussianMercerA τ + gaussianMercerC σ τ)) / lam0)
  have hC_pos : 0 < C_pref := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc; dsimp only [C_pref]; positivity
  refine not_summable_of_le_one_div_two_mul_add_one hC_pos (fun m ↦ ?_) hcomp
  have hprod_int : (∏ j : Fin d, ∫ x : ℝ, gaussianMercerEigfun1D σ τ (inj m j) x
      ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))) ^ 2 =
      (∫ x : ℝ, gaussianMercerEigfun1D σ τ (2 * m) x
        ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))) ^ 2 * (I₀ ^ 2) ^ (d - 1) := by
    rw [← Finset.prod_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
    have hj0 : inj m j₀ = 2 * m := by simp [inj]
    have hrest : ∏ x ∈ Finset.univ.erase j₀,
        (∫ u : ℝ, gaussianMercerEigfun1D σ τ (inj m x) u
          ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))) ^ 2 = (I₀ ^ 2) ^ (d - 1) := by
      calc _ = ∏ _ ∈ Finset.univ.erase j₀, I₀ ^ 2 :=
              Finset.prod_congr rfl fun j hj ↦ by simp [inj, (Finset.mem_erase.1 hj).1, I₀]
        _ = (I₀ ^ 2) ^ (d - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
    rw [hj0, hrest]
  have hprod_ev : gaussianMercerEigval d σ τ (inj m) =
      gaussianMercerEigval1D σ τ (2 * m) * lam0 ^ (d - 1) := by
    rw [gaussianMercerEigval_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
    have hj0 : inj m j₀ = 2 * m := by simp [inj]
    have hrest : ∏ x ∈ Finset.univ.erase j₀, gaussianMercerEigval1D σ τ (inj m x) =
        lam0 ^ (d - 1) := by
      calc _ = ∏ _ ∈ Finset.univ.erase j₀, lam0 :=
              Finset.prod_congr rfl fun j hj ↦ by simp [inj, (Finset.mem_erase.1 hj).1, lam0]
        _ = lam0 ^ (d - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
    rw [hj0, hrest]
  dsimp only [Function.comp_apply]
  rw [mul_pow, hprod_int, hprod_ev, integral_gaussianMercerEigfun1D_even_sq hσ hτ m,
    show gaussianMercerEigval1D σ τ (2 * m) = lam0 * gaussianMercerW σ τ ^ (2 * m) by
      simp [lam0, gaussianMercerEigval1D_def]]
  have hw_ne : gaussianMercerW σ τ ^ (2 * m) ≠ 0 :=
    pow_ne_zero _ (gaussianMercerW_pos hσ hτ).ne'
  have hfac := one_div_le_two_mul_factorial_div m
  calc C_pref * (1 / (2 * (m : ℝ) + 1))
      ≤ C_pref * (((2 * m).factorial : ℝ) / (4 ^ m * (m.factorial : ℝ) ^ 2)) := by gcongr
    _ = _ := by
        dsimp only [C_pref]; rw [div_pow, mul_div_mul_comm]
        field_simp [hlam0_pos.ne', hw_ne, (pow_pos hlam0_pos (d - 1)).ne']

theorem not_exists_mercerPowerSpace_one_const {d : ℕ} (hd : 1 ≤ d) {σ τ c : ℝ} (hσ : 0 < σ)
    (hτ : 0 < τ) (hc : c ≠ 0) :
    ¬ ∃ f : MercerPowerSpace (gaussianMercerExpansion d σ τ hσ hτ) 1,
      ∀ α : Fin d → ℕ, f.toLp α * (gaussianMercerExpansion d σ τ hσ hτ).eigval α ^ ((1 : ℝ) / 2) =
        ∫ x, c * (gaussianMercerExpansion d σ τ hσ hτ).eigfun α x ∂(gaussianMeasurePi d τ) := by
  rintro ⟨f, hf⟩
  have hsum_f : Summable fun α : Fin d → ℕ ↦ (f.toLp α) ^ 2 := by
    simpa only [RCLike.inner_apply, conj_trivial, sq] using lp.summable_inner (𝕜 := ℝ) f.toLp f.toLp
  refine not_summable_const_sq_div_eigval hd hσ hτ hc (hsum_f.congr fun α ↦ ?_)
  have hlam : 0 < (gaussianMercerExpansion d σ τ hσ hτ).eigval α :=
    (gaussianMercerExpansion d σ τ hσ hτ).eigval_pos α
  have hsq := congrArg (· ^ 2) (hf α)
  rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hlam.le, gaussianMercerExpansion_eigval,
    gaussianMercerExpansion_eigfun, integral_const_mul_gaussianMercerEigfun c α] at hsq
  rw [← hsq, mul_div_cancel_right₀ _ (gaussianMercerEigval_pos hσ hτ α).ne']

theorem eq_zero_of_ae_eq_const_gaussianRKHS {d : ℕ} (hd : 1 ≤ d) {σ τ c : ℝ} (hσ : 0 < σ)
    (hτ : 0 < τ)
    (h : OfKernel (toOpKernel (gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ)))
    (hconst : (fun x ↦ h x) =ᵐ[gaussianMeasurePi d τ] fun _ ↦ c) : c = 0 := by
  by_contra hc
  let M := gaussianMercerExpansion d σ τ hσ hτ
  let f : MercerPowerSpace M 1 := M.equivBase.symm h
  refine not_exists_mercerPowerSpace_one_const hd hσ hτ hc ⟨f, fun α ↦ ?_⟩
  have hf_lp : f.toLp α = M.basis.repr h α := by
    dsimp only [f]
    rw [M.equivBase_def, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_symm, M.toLpEquiv_symm_apply]
  rw [hf_lp, ← Real.sqrt_eq_rpow]
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ∑' β : Fin d → ℕ, (Real.sqrt (M.eigval β) * M.basis.repr h β) * M.eigfun β x = h x := by
    rw [← inner_featureMap (H := OfKernel (toOpKernel (gaussianKernel σ))) h x,
      ← M.basis.repr.inner_map_map, lp.inner_eq_tsum]
    refine tsum_congr fun β ↦ ?_; rw [RCLike.inner_apply, conj_trivial, M.featureMap_repr]; ring
  have hu2 : Summable fun β : Fin d → ℕ ↦ (M.basis.repr h β) ^ 2 := by
    simpa only [RCLike.inner_apply, conj_trivial, sq] using
      lp.summable_inner (𝕜 := ℝ) (M.basis.repr h) (M.basis.repr h)
  have hcoef := integral_tsum_weighted_eigfun_mul M.eigval_pos M.eigval_summable M.eigfun_memLp
    M.eigfun_orthonormal hu2 α
  simp_rw [hpt] at hcoef
  exact hcoef.trans <| integral_congr_ae <| hconst.mono fun x hx ↦ by
    dsimp only at hx ⊢; rw [hx, mul_comm]

theorem eq_zero_of_forall_eq_const_gaussianRKHS {d : ℕ} (hd : 1 ≤ d) {σ c : ℝ} (hσ : 0 < σ)
    (h : OfKernel (toOpKernel (gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ)))
    (hconst : ∀ x, h x = c) : c = 0 :=
  eq_zero_of_ae_eq_const_gaussianRKHS hd hσ zero_lt_one h (.of_forall hconst)

end ConstantMembership

/-!
### Section 2: Minh (2010) `β`-weighted power-series norms and constant-series summability

This section defines the 1D and `d`-dimensional Minh (2010) `β`-weighted power-series squared norms
and proves power-series expansions and `β`-weighted summability (`0 < β < 1`) vs. non-summability
(`β = 1`, `c ≠ 0`) for constant functions.
-/

section MinhCriterion

/-- 1D Minh (2010) `β`-weighted power-series squared norm
`∑' k, w k ^ 2 * (σ ^ (2 * k) * k! / 2 ^ k) ^ β`. -/
def minhGaussianBetaNormSq (σ β : ℝ) (w : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, w k ^ 2 * (σ ^ (2 * k) * (k.factorial : ℝ) / 2 ^ k) ^ β

@[simp] theorem minhGaussianBetaNormSq_def (σ β : ℝ) (w : ℕ → ℝ) :
    minhGaussianBetaNormSq σ β w =
      ∑' k : ℕ, w k ^ 2 * (σ ^ (2 * k) * (k.factorial : ℝ) / 2 ^ k) ^ β := by
  unfold minhGaussianBetaNormSq; rfl

/-- `d`-dimensional Minh (2010) `β`-weighted power-series squared norm. -/
def minhGaussianPiBetaNormSq {d : ℕ} (σ β : ℝ) (w : (Fin d → ℕ) → ℝ) : ℝ :=
  ∑' α : Fin d → ℕ, w α ^ 2 * ∏ j : Fin d, (σ ^ (2 * α j) * ((α j).factorial : ℝ) / 2 ^ α j) ^ β

@[simp] theorem minhGaussianPiBetaNormSq_def {d : ℕ} (σ β : ℝ) (w : (Fin d → ℕ) → ℝ) :
    minhGaussianPiBetaNormSq σ β w = ∑' α : Fin d → ℕ,
      w α ^ 2 * ∏ j : Fin d, (σ ^ (2 * α j) * ((α j).factorial : ℝ) / 2 ^ α j) ^ β := by
  unfold minhGaussianPiBetaNormSq; rfl

/-- Power-series coefficient of `x ^ n` in `c * exp (x ^ 2 / σ ^ 2)`. -/
def minhGaussianConstCoeff (σ c : ℝ) (n : ℕ) : ℝ :=
  if Even n then c / (((n / 2).factorial : ℝ) * σ ^ n) else 0

@[simp] theorem minhGaussianConstCoeff_def (σ c : ℝ) (n : ℕ) : minhGaussianConstCoeff σ c n =
    if Even n then c / (((n / 2).factorial : ℝ) * σ ^ n) else 0 := by
  unfold minhGaussianConstCoeff; rfl

/-- Multi-index power-series coefficient of `∏ j, x j ^ α j` in `c * exp (‖x‖ ^ 2 / σ ^ 2)`. -/
def minhGaussianPiConstCoeff {d : ℕ} (σ c : ℝ) (α : Fin d → ℕ) : ℝ :=
  c * ∏ j : Fin d, minhGaussianConstCoeff σ 1 (α j)

@[simp] theorem minhGaussianPiConstCoeff_def {d : ℕ} (σ c : ℝ) (α : Fin d → ℕ) :
    minhGaussianPiConstCoeff σ c α = c * ∏ j : Fin d, minhGaussianConstCoeff σ 1 (α j) := by
  unfold minhGaussianPiConstCoeff; rfl

theorem hasSum_minhGaussianConst {σ : ℝ} (hσ : 0 < σ) (c x : ℝ) :
    HasSum (fun k : ℕ ↦
        Real.exp (-x ^ 2 / σ ^ 2) * (c / ((k.factorial : ℝ) * σ ^ (2 * k))) * x ^ (2 * k)) c := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp (x ^ 2 / σ ^ 2)
  rw [← Real.exp_eq_exp_ℝ] at hexp
  have hmul := hexp.mul_left (Real.exp (-x ^ 2 / σ ^ 2) * c)
  rw [mul_right_comm _ c _, ← Real.exp_add, show -x ^ 2 / σ ^ 2 + x ^ 2 / σ ^ 2 = 0 by
    field_simp [hσ.ne']; ring, Real.exp_zero, one_mul] at hmul
  refine hmul.congr_fun fun k ↦ ?_; rw [div_pow, ← pow_mul, mul_comm 2 k]; ring

theorem hasSum_minhGaussianPiConst {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun α : Fin d → ℕ ↦ Real.exp (-‖x‖ ^ 2 / σ ^ 2) * minhGaussianPiConstCoeff σ c α *
        ∏ j : Fin d, x j ^ α j) c := by
  have h1d (j : Fin d) : Summable fun n : ℕ ↦ ‖minhGaussianConstCoeff σ 1 n * x j ^ n‖ := by
    have hs : Summable fun m : ℕ ↦ ‖(1 / ((m.factorial : ℝ) * σ ^ (2 * m))) * x j ^ (2 * m)‖ := by
      refine (Real.summable_pow_div_factorial (|(x j) ^ 2 / σ ^ 2|)).congr fun m ↦ Eq.symm (by
        rw [show (x j) ^ (2 * m) = ((x j) ^ 2) ^ m by rw [← pow_mul, mul_comm]]
        simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_one,
          abs_of_pos (Nat.cast_pos.2 m.factorial_pos : (0 : ℝ) < m.factorial), abs_pow,
          abs_of_pos hσ, sq_abs, div_pow, pow_mul, mul_comm 2 m]
        ring)
    refine (hasSum_even_ite hs.hasSum).summable.congr fun n ↦ ?_
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp only [show m + m = 2 * m by omega, even_two_mul, ↓reduceIte,
        Nat.mul_div_right m two_pos, minhGaussianConstCoeff_def]
    · simp [minhGaussianConstCoeff_def, Nat.not_even_two_mul_add_one m]
  have hpair := summable_norm_and_tsum_prod_fin
    (fun j n ↦ minhGaussianConstCoeff σ 1 n * x j ^ n) h1d
  have h1d_sum (j : Fin d) : ∑' n : ℕ, minhGaussianConstCoeff σ 1 n * x j ^ n =
      Real.exp (x j ^ 2 / σ ^ 2) := by
    have hexp := NormedSpace.expSeries_div_hasSum_exp (x j ^ 2 / σ ^ 2)
    rw [← Real.exp_eq_exp_ℝ] at hexp
    refine (tsum_congr fun n ↦ ?_).trans (hasSum_even_ite hexp).tsum_eq
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp only [show m + m = 2 * m by omega, even_two_mul, ↓reduceIte,
        Nat.mul_div_right m two_pos, minhGaussianConstCoeff_def]
      rw [div_pow, ← pow_mul, mul_comm 2 m]; ring
    · simp [minhGaussianConstCoeff_def, Nat.not_even_two_mul_add_one m]
  have htsum : ∑' α : Fin d → ℕ, (∏ j : Fin d, minhGaussianConstCoeff σ 1 (α j) * x j ^ α j) =
      Real.exp (‖x‖ ^ 2 / σ ^ 2) := by
    rw [hpair.2]; simp_rw [h1d_sum, ← Real.exp_sum, ← Finset.sum_div, EuclideanSpace.norm_sq_eq]
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hhas := (hpair.1.of_norm.hasSum_iff.2 htsum).mul_left (Real.exp (-‖x‖ ^ 2 / σ ^ 2) * c)
  rw [mul_right_comm _ c _, ← Real.exp_add, show -‖x‖ ^ 2 / σ ^ 2 + ‖x‖ ^ 2 / σ ^ 2 = 0 by ring,
    Real.exp_zero, one_mul] at hhas
  refine hhas.congr_fun fun α ↦ ?_; rw [minhGaussianPiConstCoeff_def, Finset.prod_mul_distrib]; ring

theorem summable_minhGaussianConstSeries {σ β : ℝ} (hσ : 0 < σ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (c : ℝ) :
    Summable (fun k : ℕ ↦ (c / ((k.factorial : ℝ) * σ ^ (2 * k))) ^ 2 *
      (σ ^ (4 * k) * ((2 * k).factorial : ℝ) / 4 ^ k) ^ β) := by
  by_cases hc : c = 0
  · simp [hc]
  let a : ℕ → ℝ := fun k ↦ (c / ((k.factorial : ℝ) * σ ^ (2 * k))) ^ 2 *
    (σ ^ (4 * k) * ((2 * k).factorial : ℝ) / 4 ^ k) ^ β
  have ha_pos (k : ℕ) : 0 < a k := by
    have hfac1 : (0 : ℝ) < k.factorial := Nat.cast_pos.2 k.factorial_pos
    have hfac2 : (0 : ℝ) < (2 * k).factorial := Nat.cast_pos.2 (2 * k).factorial_pos
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc; dsimp only [a]; positivity
  have hratio (k : ℕ) : a (k + 1) / a k = σ ^ (4 * (β - 1)) *
      ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ β * ((k : ℝ) + 1) ^ (2 * (β - 1)) := by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2k2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
    have hfac1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_pos.ne'
    have hfac_succ : (((k + 1).factorial : ℝ)) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac2_succ : (((2 * (k + 1)).factorial : ℝ)) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hbase : (σ ^ (4 * (k + 1)) * ((2 * (k + 1)).factorial : ℝ) / 4 ^ (k + 1)) =
        (σ ^ (4 * k) * ((2 * k).factorial : ℝ) / 4 ^ k) *
          (σ ^ 4 * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ((k : ℝ) + 1) ^ 2) := by
      rw [hfac2_succ, show 4 * (k + 1) = 4 * k + 4 by omega, pow_add, pow_succ]
      field_simp [h2k2, hk1]; ring
    have hrpow : (σ ^ (4 * (k + 1)) * ((2 * (k + 1)).factorial : ℝ) / 4 ^ (k + 1)) ^ β /
        (σ ^ (4 * k) * ((2 * k).factorial : ℝ) / 4 ^ k) ^ β =
        σ ^ (4 * β) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ β * ((k : ℝ) + 1) ^ (2 * β) := by
      rw [hbase, Real.mul_rpow (by positivity) (by positivity), mul_div_cancel_left₀ _
          (Real.rpow_pos_of_pos (by positivity) _).ne',
        Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast σ 4, ← Real.rpow_mul hσ.le,
        ← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_mul (by positivity)]
      simp [mul_comm]
    have hsq_ratio : (c / (((k + 1).factorial : ℝ) * σ ^ (2 * (k + 1)))) ^ 2 /
        (c / ((k.factorial : ℝ) * σ ^ (2 * k))) ^ 2 =
        σ ^ (-4 : ℝ) * ((k : ℝ) + 1) ^ (-2 : ℝ) := by
      rw [hfac_succ, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, Real.rpow_neg hσ.le,
        Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hc, hfac1, hσ.ne', hk1]
    dsimp only [a]
    rw [mul_div_mul_comm, hsq_ratio, hrpow, show σ ^ (-4 : ℝ) * ((k : ℝ) + 1) ^ (-2 : ℝ) *
        (σ ^ (4 * β) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ β * ((k : ℝ) + 1) ^ (2 * β)) =
        (σ ^ (-4 : ℝ) * σ ^ (4 * β)) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ β *
          (((k : ℝ) + 1) ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ (2 * β)) by ring,
      ← Real.rpow_add hσ, ← Real.rpow_add (by positivity : 0 < (k : ℝ) + 1),
      show (-4 : ℝ) + 4 * β = 4 * (β - 1) by ring, show (-2 : ℝ) + 2 * β = 2 * (β - 1) by ring]
  have htend : Tendsto (fun k : ℕ ↦ σ ^ (4 * (β - 1)) * ((k : ℝ) + 1) ^ (2 * (β - 1))) atTop
      (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (2 * (β - 1))) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * (β - 1)))).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
        fun _ ↦ by dsimp only [Function.comp_apply]; rw [neg_neg]
    simpa only [mul_zero] using h0.const_mul (σ ^ (4 * (β - 1)))
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 htend) (1 / 2) (by norm_num)
  have hle_half {k : ℕ} (hk : K ≤ k) : a (k + 1) ≤ (1 / 2 : ℝ) * a k := by
    have h1 := hK k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have hq : ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ β ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).2 (by linarith)) hβ0.le
    refine (div_le_iff₀ (ha_pos k)).1 ?_; rw [hratio k]
    calc _ ≤ σ ^ (4 * (β - 1)) * 1 * ((k : ℝ) + 1) ^ (2 * (β - 1)) := by gcongr
      _ = σ ^ (4 * (β - 1)) * ((k : ℝ) + 1) ^ (2 * (β - 1)) := by ring
      _ ≤ 1 / 2 := h1.le
  have htail : Summable fun m : ℕ ↦ a (m + K) := by
    refine Summable.of_nonneg_of_le (fun m ↦ (ha_pos _).le) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (a K))
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [show m + 1 + K = m + K + 1 by omega, pow_succ, ← mul_assoc, mul_comm (a K * (1 / 2) ^ m)]
      exact (hle_half (Nat.le_add_left K m)).trans (mul_le_mul_of_nonneg_left ihm (by norm_num))
  exact (summable_nat_add_iff K).1 htail

theorem not_summable_minhGaussianConstSeries_one {σ c : ℝ} (hσ : 0 < σ) (hc : c ≠ 0) :
    ¬ Summable (fun k : ℕ ↦ (c / ((k.factorial : ℝ) * σ ^ (2 * k))) ^ 2 *
      (σ ^ (4 * k) * ((2 * k).factorial : ℝ) / 4 ^ k) ^ (1 : ℝ)) := by
  intro hsum
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  refine not_summable_of_le_one_div_two_mul_add_one hc2 (fun k ↦ ?_) hsum
  calc c ^ 2 * (1 / (2 * (k : ℝ) + 1))
      ≤ c ^ 2 * (((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (one_div_le_two_mul_factorial_div k) hc2.le
    _ = _ := by
          rw [Real.rpow_one, show 4 * k = 2 * k + 2 * k by omega, pow_add]
          field_simp [hσ.ne', (Nat.cast_ne_zero.2 k.factorial_ne_zero : (k.factorial : ℝ) ≠ 0)]

theorem summable_minhGaussianConstSeries_pi {d : ℕ} {σ β : ℝ} (hσ : 0 < σ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (c : ℝ) :
    Summable (fun α : Fin d → ℕ ↦ minhGaussianPiConstCoeff σ c α ^ 2 *
      ∏ j : Fin d, (σ ^ (2 * α j) * ((α j).factorial : ℝ) / 2 ^ α j) ^ β) := by
  have h1d : Summable fun n : ℕ ↦ minhGaussianConstCoeff σ 1 n ^ 2 *
      (σ ^ (2 * n) * (n.factorial : ℝ) / 2 ^ n) ^ β := by
    refine (hasSum_even_ite (summable_minhGaussianConstSeries hσ hβ0 hβ1 1).hasSum).summable.congr
      fun n ↦ ?_
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp only [show m + m = 2 * m by omega, even_two_mul, ↓reduceIte,
        Nat.mul_div_right m two_pos, minhGaussianConstCoeff_def,
        show 2 * (2 * m) = 4 * m by omega,
        show (2 : ℝ) ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num]
    · simp [minhGaussianConstCoeff_def, Nat.not_even_two_mul_add_one m]
  have hpi := (summable_norm_and_tsum_prod_fin (fun (_ : Fin d) n ↦
    minhGaussianConstCoeff σ 1 n ^ 2 * (σ ^ (2 * n) * (n.factorial : ℝ) / 2 ^ n) ^ β)
    fun _ ↦ h1d.norm).1.of_norm
  refine (hpi.mul_left (c ^ 2)).congr fun α ↦ ?_
  rw [minhGaussianPiConstCoeff_def, mul_pow, ← Finset.prod_pow, mul_assoc,
    ← Finset.prod_mul_distrib]

theorem not_summable_minhGaussianConstSeries_pi_one {d : ℕ} (hd : 1 ≤ d) {σ c : ℝ} (hσ : 0 < σ)
    (hc : c ≠ 0) :
    ¬ Summable (fun α : Fin d → ℕ ↦ minhGaussianPiConstCoeff σ c α ^ 2 *
      ∏ j : Fin d, (σ ^ (2 * α j) * ((α j).factorial : ℝ) / 2 ^ α j) ^ (1 : ℝ)) := by
  intro hsum
  let j₀ : Fin d := ⟨0, hd⟩; let inj : ℕ → Fin d → ℕ := fun k j ↦ if j = j₀ then 2 * k else 0
  have hinj : Function.Injective inj := fun k₁ k₂ hk ↦ by
    have h : 2 * k₁ = 2 * k₂ := by simpa [inj] using congrFun hk j₀
    omega
  refine not_summable_minhGaussianConstSeries_one hσ hc
    ((hsum.comp_injective hinj).congr fun k ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [minhGaussianPiConstCoeff_def, mul_pow, ← Finset.prod_pow, mul_assoc,
    ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
  have hj₀ : minhGaussianConstCoeff σ 1 (inj k j₀) ^ 2 *
      (σ ^ (2 * inj k j₀) * ((inj k j₀).factorial : ℝ) / 2 ^ inj k j₀) ^ (1 : ℝ) =
      (1 / ((k.factorial : ℝ) * σ ^ (2 * k))) ^ 2 *
        (σ ^ (4 * k) * ((2 * k).factorial : ℝ) / 4 ^ k) ^ (1 : ℝ) := by
    simp [inj, minhGaussianConstCoeff_def, show 2 * (2 * k) = 4 * k by omega,
      show (2 : ℝ) ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num]
  have hrest : ∏ j ∈ Finset.univ.erase j₀,
      minhGaussianConstCoeff σ 1 (inj k j) ^ 2 *
        (σ ^ (2 * inj k j) * ((inj k j).factorial : ℝ) / 2 ^ inj k j) ^ (1 : ℝ) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      simp [inj, (Finset.mem_erase.1 hj).1, minhGaussianConstCoeff_def]
  rw [hj₀, hrest, mul_one]; ring

end MinhCriterion

end RKHS
