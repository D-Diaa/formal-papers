module

public import PaperLib.Analysis.PositiveOperator.Basic
public import PaperLib.Analysis.PositiveOperator.Cordes
public import Mathlib.Analysis.Convex.Function

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Bhatia–Davis Log-Convexity and Abu Omar–Kittaneh Spectral Radius Inequality

This module establishes logarithmic convexity for operator power products in unital
$C^*$-algebras and the Abu Omar–Kittaneh block-operator spectral radius inequality on complex
Hilbert spaces:
1. `CStarAlgebra.rpow_add_of_nonneg` and `CStarAlgebra.norm_rpow_mul_rpow_midpoint_le`: exponent
   additivity on the positive cone and the algebraic midpoint log-convexity inequality
   `‖a ^ ((s + t) / 2) * b ^ ((s + t) / 2)‖ ≤ √(‖a ^ s * b ^ s‖ * ‖a ^ t * b ^ t‖)` for
   `0 ≤ a, b` and `0 ≤ s, t`.
2. `CStarAlgebra.norm_rpow_mul_rpow_interp_le`, `CStarAlgebra.convexOn_norm_rpow_mul_rpow`, and
   `CStarAlgebra.convexOn_log_norm_rpow_mul_rpow`: Bhatia–Davis log-convexity of
   `t ↦ ‖a ^ t * b ^ t‖` on `[0, ∞)` and `[0, 1]`, together with the midpoint-vs-product bound
   `‖a ^ (1 / 2) * b ^ (1 / 2)‖ ≤ √(‖a ^ t * b ^ t‖ * ‖a ^ (1 - t) * b ^ (1 - t)‖) ≤ √‖a * b‖`.
3. `ContinuousLinearMap.norm_rpow_comp_rpow_interp_le`,
   `ContinuousLinearMap.convexOn_norm_rpow_comp_rpow`,
   `ContinuousLinearMap.convexOn_log_norm_rpow_comp_rpow`, and
   `ContinuousLinearMap.norm_rpow_one_half_comp_le_sqrt_mul`: Hilbert-space specializations.
4. `ContinuousLinearMap.toReal_spectralRadius_comp_add_comp_le`: Abu Omar–Kittaneh's spectral
   radius bound for `A ∘L B + C ∘L D` via $2 \times 2$ block diagonal similarity and the
   numerical radius.
5. `ContinuousLinearMap.exists_toReal_spectralRadius_comp_add_comp_lt_norm_finTwo` and
   `ContinuousLinearMap.exists_norm_rpow_one_half_comp_lt_sqrt_norm_finTwo`: `Fin 2` witnesses.

## Main declarations

* `CStarAlgebra.rpow_add_of_nonneg`
* `CStarAlgebra.norm_rpow_mul_rpow_midpoint_le`
* `CStarAlgebra.norm_rpow_mul_rpow_interp_le`
* `CStarAlgebra.convexOn_norm_rpow_mul_rpow`
* `CStarAlgebra.convexOn_norm_rpow_mul_rpow_Icc`
* `CStarAlgebra.convexOn_log_norm_rpow_mul_rpow`
* `CStarAlgebra.convexOn_log_norm_rpow_mul_rpow_Icc`
* `CStarAlgebra.norm_rpow_one_half_mul_le_sqrt_mul`
* `CStarAlgebra.sqrt_norm_rpow_mul_le_sqrt_norm`
* `ContinuousLinearMap.norm_rpow_comp_rpow_interp_le`
* `ContinuousLinearMap.convexOn_norm_rpow_comp_rpow`
* `ContinuousLinearMap.convexOn_norm_rpow_comp_rpow_Icc`
* `ContinuousLinearMap.convexOn_log_norm_rpow_comp_rpow`
* `ContinuousLinearMap.convexOn_log_norm_rpow_comp_rpow_Icc`
* `ContinuousLinearMap.norm_rpow_one_half_comp_le_sqrt_mul`
* `ContinuousLinearMap.sqrt_norm_rpow_comp_mul_le_sqrt_norm`
* `ContinuousLinearMap.toReal_spectralRadius_comp_add_comp_le`
* `ContinuousLinearMap.exists_toReal_spectralRadius_comp_add_comp_lt_norm_finTwo`
* `ContinuousLinearMap.exists_norm_rpow_one_half_comp_lt_sqrt_norm_finTwo`
-/

public section

open Filter Topology
open scoped InnerProductSpace NNReal CStarAlgebra

namespace CStarAlgebra

section LogConvexity

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma isStrictlyPositive_algebraMap_pos {c : ℝ} (hc : 0 < c) :
    IsStrictlyPositive (algebraMap ℝ A c) := by
  refine ⟨?_, ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one]
    exact smul_nonneg hc.le zero_le_one
  · refine isUnit_iff_exists.mpr ⟨algebraMap ℝ A c⁻¹, ?_, ?_⟩
    · rw [← map_mul, mul_inv_cancel₀ hc.ne', map_one]
    · rw [← map_mul, inv_mul_cancel₀ hc.ne', map_one]

/-- Exponent additivity for `CFC.rpow` at nonnegative exponents on any nonnegative element of a
unital `CStarAlgebra`: `a ^ (x + y) = a ^ x * a ^ y` for `0 ≤ a`, `0 ≤ x`, `0 ≤ y`. -/
theorem rpow_add_of_nonneg {a : A} (ha : 0 ≤ a) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a ^ (x + y) = a ^ x * a ^ y := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [CFC.rpow_zero a ha]
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp [CFC.rpow_zero a ha]
    · lift x to ℝ≥0 using hx_pos.le
      lift y to ℝ≥0 using hy_pos.le
      have hx' : (0 : ℝ≥0) < x := hx_pos
      have hy' : (0 : ℝ≥0) < y := hy_pos
      rw [← NNReal.coe_add, ← CFC.nnrpow_eq_rpow (add_pos hx' hy'),
        ← CFC.nnrpow_eq_rpow hx', ← CFC.nnrpow_eq_rpow hy']
      exact CFC.nnrpow_add hx' hy'

/-- Algebraic midpoint log-convexity for nonnegative elements of a unital `CStarAlgebra`:
for `0 ≤ a, b` and `0 ≤ s, t`,
`‖a ^ ((s + t) / 2) * b ^ ((s + t) / 2)‖ ≤ √(‖a ^ s * b ^ s‖ * ‖a ^ t * b ^ t‖)`. -/
theorem norm_rpow_mul_rpow_midpoint_le {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖a ^ ((s + t) / 2) * b ^ ((s + t) / 2)‖ ≤ √(‖a ^ s * b ^ s‖ * ‖a ^ t * b ^ t‖) := by
  set u : ℝ := (s + t) / 2
  have hu : 0 ≤ u := by positivity
  have huu : u + u = s + t := by ring
  set x : A := a ^ u * b ^ u
  refine Real.le_sqrt_of_sq_le ?_
  have hstar_x : star x = b ^ u * a ^ u := by
    rw [star_mul, (CFC.rpow_nonneg (a := a) (y := u)).star_eq,
      (CFC.rpow_nonneg (a := b) (y := u)).star_eq]
  have hstar_mul : star x * x = b ^ u * (a ^ (s + t) * b ^ u) := by
    rw [hstar_x, mul_assoc, ← mul_assoc (a ^ u) (a ^ u), ← rpow_add_of_nonneg ha hu hu, huu]
  have hsr_self : (spectralRadius ℂ (star x * x)).toReal = ‖star x * x‖ := by
    rw [(IsSelfAdjoint.star_mul_self x).spectralRadius_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]
  have hsr_eq :
      spectralRadius ℂ (star x * x) =
        spectralRadius ℂ ((a ^ t * b ^ t) * (b ^ s * a ^ s)) := by
    rw [hstar_mul, spectralRadius_mul_comm (b ^ u) (a ^ (s + t) * b ^ u), mul_assoc (a ^ (s + t)),
      ← rpow_add_of_nonneg hb hu hu, huu, rpow_add_of_nonneg ha hs ht,
      show s + t = t + s by ring, rpow_add_of_nonneg hb ht hs,
      show (a ^ s * a ^ t) * (b ^ t * b ^ s) = a ^ s * (a ^ t * b ^ t * b ^ s) by
        simp only [mul_assoc],
      spectralRadius_mul_comm (a ^ s) (a ^ t * b ^ t * b ^ s)]
    simp only [mul_assoc]
  have hsr_le :
      (spectralRadius ℂ ((a ^ t * b ^ t) * (b ^ s * a ^ s))).toReal ≤
        ‖(a ^ t * b ^ t) * (b ^ s * a ^ s)‖ := by
    have hnn := spectralRadius_le_nnNorm (𝕜 := ℂ) ((a ^ t * b ^ t) * (b ^ s * a ^ s))
    simpa [ENNReal.coe_toReal, coe_nnNorm] using ENNReal.toReal_mono ENNReal.coe_ne_top hnn
  have hnorm_star : ‖b ^ s * a ^ s‖ = ‖a ^ s * b ^ s‖ := by
    have hst : star (a ^ s * b ^ s) = b ^ s * a ^ s := by
      rw [star_mul, (CFC.rpow_nonneg (a := a) (y := s)).star_eq,
        (CFC.rpow_nonneg (a := b) (y := s)).star_eq]
    rw [← hst, norm_star]
  calc
    ‖x‖ ^ 2 = ‖star x * x‖ := by rw [sq, ← CStarRing.norm_star_mul_self]
    _ = (spectralRadius ℂ (star x * x)).toReal := hsr_self.symm
    _ = (spectralRadius ℂ ((a ^ t * b ^ t) * (b ^ s * a ^ s))).toReal := by rw [hsr_eq]
    _ ≤ ‖(a ^ t * b ^ t) * (b ^ s * a ^ s)‖ := hsr_le
    _ ≤ ‖a ^ t * b ^ t‖ * ‖b ^ s * a ^ s‖ := norm_mul_le _ _
    _ = ‖a ^ s * b ^ s‖ * ‖a ^ t * b ^ t‖ := by rw [hnorm_star, mul_comm]

private lemma norm_rpow_mul_rpow_midpoint_le_of_isStrictlyPositive {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) (s t : ℝ) :
    ‖a ^ ((s + t) / 2) * b ^ ((s + t) / 2)‖ ≤ √(‖a ^ s * b ^ s‖ * ‖a ^ t * b ^ t‖) := by
  set u : ℝ := (s + t) / 2
  have huu : u + u = s + t := by ring
  set x : A := a ^ u * b ^ u
  refine Real.le_sqrt_of_sq_le ?_
  have hstar_x : star x = b ^ u * a ^ u := by
    rw [star_mul, (CFC.rpow_nonneg (a := a) (y := u)).star_eq,
      (CFC.rpow_nonneg (a := b) (y := u)).star_eq]
  have hstar_mul : star x * x = b ^ u * (a ^ (s + t) * b ^ u) := by
    rw [hstar_x, mul_assoc, ← mul_assoc (a ^ u) (a ^ u), ← CFC.rpow_add ha.isUnit, huu]
  have hsr_self : (spectralRadius ℂ (star x * x)).toReal = ‖star x * x‖ := by
    rw [(IsSelfAdjoint.star_mul_self x).spectralRadius_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]
  have hsr_eq :
      spectralRadius ℂ (star x * x) =
        spectralRadius ℂ ((a ^ t * b ^ t) * (b ^ s * a ^ s)) := by
    rw [hstar_mul, spectralRadius_mul_comm (b ^ u) (a ^ (s + t) * b ^ u), mul_assoc (a ^ (s + t)),
      ← CFC.rpow_add hb.isUnit, huu, CFC.rpow_add ha.isUnit,
      show s + t = t + s by ring, CFC.rpow_add hb.isUnit,
      show (a ^ s * a ^ t) * (b ^ t * b ^ s) = a ^ s * (a ^ t * b ^ t * b ^ s) by
        simp only [mul_assoc],
      spectralRadius_mul_comm (a ^ s) (a ^ t * b ^ t * b ^ s)]
    simp only [mul_assoc]
  have hsr_le :
      (spectralRadius ℂ ((a ^ t * b ^ t) * (b ^ s * a ^ s))).toReal ≤
        ‖(a ^ t * b ^ t) * (b ^ s * a ^ s)‖ := by
    have hnn := spectralRadius_le_nnNorm (𝕜 := ℂ) ((a ^ t * b ^ t) * (b ^ s * a ^ s))
    simpa [ENNReal.coe_toReal, coe_nnNorm] using ENNReal.toReal_mono ENNReal.coe_ne_top hnn
  have hnorm_star : ‖b ^ s * a ^ s‖ = ‖a ^ s * b ^ s‖ := by
    have hst : star (a ^ s * b ^ s) = b ^ s * a ^ s := by
      rw [star_mul, (CFC.rpow_nonneg (a := a) (y := s)).star_eq,
        (CFC.rpow_nonneg (a := b) (y := s)).star_eq]
    rw [← hst, norm_star]
  calc
    ‖x‖ ^ 2 = ‖star x * x‖ := by rw [sq, ← CStarRing.norm_star_mul_self]
    _ = (spectralRadius ℂ (star x * x)).toReal := hsr_self.symm
    _ = (spectralRadius ℂ ((a ^ t * b ^ t) * (b ^ s * a ^ s))).toReal := by rw [hsr_eq]
    _ ≤ ‖(a ^ t * b ^ t) * (b ^ s * a ^ s)‖ := hsr_le
    _ ≤ ‖a ^ t * b ^ t‖ * ‖b ^ s * a ^ s‖ := norm_mul_le _ _
    _ = ‖a ^ s * b ^ s‖ * ‖a ^ t * b ^ t‖ := by rw [hnorm_star, mul_comm]

private lemma rpow_eq_normedSpace_exp_smul_log {a : A} (ha : IsStrictlyPositive a) (r : ℝ) :
    a ^ r = NormedSpace.exp (r • CFC.log a) := by
  have hsa_smul : IsSelfAdjoint (r • CFC.log a) :=
    (isSelfAdjoint_iff.mpr (star_trivial r)).smul IsSelfAdjoint.log
  have hlog_cont : ContinuousOn Real.log (spectrum ℝ a) :=
    ContinuousOn.log continuousOn_id fun u hu ↦ (ha.spectrum_pos hu).ne'
  rw [CFC.rpow_eq_cfc_real ha.nonneg, ← CFC.real_exp_eq_normedSpace_exp hsa_smul,
    CFC.log, ← cfc_smul (R := ℝ) r Real.log a hlog_cont]
  have hcont : ContinuousOn Real.exp ((fun z : ℝ ↦ r • Real.log z) '' spectrum ℝ a) :=
    Real.continuous_exp.continuousOn
  rw [← cfc_comp' Real.exp (fun z : ℝ ↦ r • Real.log z) a hcont]
  refine cfc_congr fun u hu ↦ ?_
  rw [Real.rpow_def_of_pos (ha.spectrum_pos hu), smul_eq_mul, mul_comm]

private lemma continuous_rpow_of_isStrictlyPositive {a : A} (ha : IsStrictlyPositive a) :
    Continuous (fun r : ℝ ↦ a ^ r) := by
  simp_rw [rpow_eq_normedSpace_exp_smul_log ha]
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma sqrt_mul_rpow_mul_rpow {x y m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    √(x * (x ^ (1 - m) * y ^ m)) = x ^ (1 - m / 2) * y ^ (m / 2) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hm_pos : 0 < 1 - m / 2 := by linarith [hm.2]
    rw [zero_mul, Real.sqrt_zero, Real.zero_rpow hm_pos.ne', zero_mul]
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · rcases eq_or_lt_of_le hm.1 with rfl | hm_pos
      · simp [Real.sqrt_mul_self hx_pos.le]
      · rw [Real.zero_rpow hm_pos.ne', mul_zero, mul_zero, Real.sqrt_zero,
          Real.zero_rpow (half_pos hm_pos).ne', mul_zero]
    · rw [← mul_assoc, ← Real.rpow_one_add' hx_pos.le (by linarith [hm.2]), Real.sqrt_eq_rpow,
        Real.mul_rpow (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hy_pos.le _),
        ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hy_pos.le]
      congr 2 <;> ring

private lemma dyadic_interp_le {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_mid : ∀ x y, f ((x + y) / 2) ≤ √(f x * f y)) (s t : ℝ) :
    ∀ n k : ℕ, k ≤ 2 ^ n →
      f ((1 - (k : ℝ) / 2 ^ n) * s + ((k : ℝ) / 2 ^ n) * t) ≤
        f s ^ (1 - (k : ℝ) / 2 ^ n) * f t ^ ((k : ℝ) / 2 ^ n) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [pow_zero] at hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> simp
  | succ n ih =>
    intro k hk
    rcases le_or_gt k (2 ^ n) with hk_le | hk_gt
    · set m : ℝ := (k : ℝ) / 2 ^ n
      have hm_mem : m ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
        exact_mod_cast hk_le
      have harg : (1 - (k : ℝ) / 2 ^ (n + 1)) * s + ((k : ℝ) / 2 ^ (n + 1)) * t =
          (s + ((1 - m) * s + m * t)) / 2 := by
        dsimp only [m]; rw [pow_succ]; ring
      have hexp1 : (1 - (k : ℝ) / 2 ^ (n + 1)) = 1 - m / 2 := by
        dsimp only [m]; rw [pow_succ]; ring
      have hexp2 : ((k : ℝ) / 2 ^ (n + 1)) = m / 2 := by
        dsimp only [m]; rw [pow_succ]; ring
      rw [harg, hexp1, hexp2]
      refine (hf_mid s ((1 - m) * s + m * t)).trans ?_
      refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ih k hk_le) (hf_nn s))).trans ?_
      exact (sqrt_mul_rpow_mul_rpow (hf_nn s) (hf_nn t) hm_mem).le
    · set k' : ℕ := k - 2 ^ n
      have hk'_le : k' ≤ 2 ^ n := by rw [pow_succ] at hk; omega
      have hk_eq : (k : ℝ) = 2 ^ n + k' := by
        have hk_ge : 2 ^ n ≤ k := hk_gt.le
        have hnat : k = 2 ^ n + k' := by omega
        exact_mod_cast hnat
      set m : ℝ := (k' : ℝ) / 2 ^ n
      have hm_mem : m ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
        exact_mod_cast hk'_le
      have h1m_mem : 1 - m ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hm_mem.2, sub_le_self 1 hm_mem.1⟩
      have harg : (1 - (k : ℝ) / 2 ^ (n + 1)) * s + ((k : ℝ) / 2 ^ (n + 1)) * t =
          (((1 - m) * s + m * t) + t) / 2 := by
        rw [hk_eq, pow_succ]; dsimp only [m]; field_simp; ring
      have hexp1 : 1 - (k : ℝ) / 2 ^ (n + 1) = (1 - m) / 2 := by
        rw [hk_eq, pow_succ]; dsimp only [m]; field_simp; ring
      have hexp2 : (k : ℝ) / 2 ^ (n + 1) = 1 - (1 - m) / 2 := by
        rw [hk_eq, pow_succ]; dsimp only [m]; field_simp; ring
      rw [harg, hexp1, hexp2]
      refine (hf_mid ((1 - m) * s + m * t) t).trans ?_
      refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (ih k' hk'_le) (hf_nn t))).trans ?_
      have hcomm : (f s ^ (1 - m) * f t ^ m) * f t =
          f t * (f t ^ (1 - (1 - m)) * f s ^ (1 - m)) := by
        rw [sub_sub_cancel]; ring
      rw [hcomm, sqrt_mul_rpow_mul_rpow (hf_nn t) (hf_nn s) h1m_mem, mul_comm]

private lemma norm_rpow_mul_rpow_interp_le_of_isStrictlyPositive [Nontrivial A] {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) (s t : ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖a ^ ((1 - θ) * s + θ * t) * b ^ ((1 - θ) * s + θ * t)‖ ≤
      ‖a ^ s * b ^ s‖ ^ (1 - θ) * ‖a ^ t * b ^ t‖ ^ θ := by
  let f : ℝ → ℝ := fun r ↦ ‖a ^ r * b ^ r‖
  have hf_cont : Continuous f :=
    ((continuous_rpow_of_isStrictlyPositive ha).mul
      (continuous_rpow_of_isStrictlyPositive hb)).norm
  have hfs_pos : 0 < f s := norm_pos_iff.mpr
    (((ha.isUnit.cfcRpow s).mul (hb.isUnit.cfcRpow s)).ne_zero)
  have hft_pos : 0 < f t := norm_pos_iff.mpr
    (((ha.isUnit.cfcRpow t).mul (hb.isUnit.cfcRpow t)).ne_zero)
  let q : ℕ → ℝ := fun n ↦ (Nat.floor (θ * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n
  have hq_le : ∀ n : ℕ, Nat.floor (θ * (2 : ℝ) ^ n) ≤ 2 ^ n := fun n ↦ by
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    exact Nat.floor_le_of_le <| by
      calc θ * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hθ.2 hpow_nn
        _ = ((2 ^ n : ℕ) : ℝ) := by norm_num
  have hq_bound : ∀ n : ℕ, |q n - θ| ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfl := Nat.floor_le (mul_nonneg hθ.1 hpow_pos.le)
    have hlt := Nat.lt_floor_add_one (θ * (2 : ℝ) ^ n)
    have h1 : q n - θ ≤ 0 := by
      dsimp only [q]
      rw [sub_nonpos, div_le_iff₀ hpow_pos]
      exact hfl
    have h2 : -(1 / 2 : ℝ) ^ n ≤ q n - θ := by
      have hlt' : (θ * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n ≤ q n := by
        dsimp only [q]
        exact div_le_div_of_nonneg_right (by linarith) hpow_pos.le
      have hsub : (θ * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n = θ - (1 / 2 : ℝ) ^ n := by
        rw [sub_div, mul_div_cancel_right₀ _ hpow_pos.ne', one_div_pow, one_div]
      linarith
    exact abs_le.mpr ⟨h2, h1.trans (by positivity)⟩
  have hq_tend : Tendsto q atTop (𝓝 θ) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    simpa [Real.norm_eq_abs] using hq_bound n
  have hLHS_tend : Tendsto (fun n ↦ f ((1 - q n) * s + q n * t)) atTop
      (𝓝 (f ((1 - θ) * s + θ * t))) :=
    hf_cont.continuousAt.tendsto.comp <|
      (((tendsto_const_nhds.sub hq_tend).mul_const s).add (hq_tend.mul_const t))
  have hRHS_tend : Tendsto (fun n ↦ (f s) ^ (1 - q n) * (f t) ^ (q n)) atTop
      (𝓝 ((f s) ^ (1 - θ) * (f t) ^ θ)) := by
    refine Tendsto.mul ?_ ?_
    · exact tendsto_const_nhds.rpow (tendsto_const_nhds.sub hq_tend) (Or.inl hfs_pos.ne')
    · exact tendsto_const_nhds.rpow hq_tend (Or.inl hft_pos.ne')
  refine le_of_tendsto_of_tendsto hLHS_tend hRHS_tend (Eventually.of_forall fun n ↦ ?_)
  exact dyadic_interp_le (f := f) (fun _ ↦ norm_nonneg _)
    (norm_rpow_mul_rpow_midpoint_le_of_isStrictlyPositive ha hb) s t n _ (hq_le n)

/-- **Bhatia–Davis log-convexity** in a unital `CStarAlgebra`: for nonnegative elements `a, b : A`,
exponents `s, t ≥ 0`, and `θ ∈ [0, 1]`,
`‖a ^ ((1 - θ) * s + θ * t) * b ^ ((1 - θ) * s + θ * t)‖ ≤`
`‖a ^ s * b ^ s‖ ^ (1 - θ) * ‖a ^ t * b ^ t‖ ^ θ`. -/
theorem norm_rpow_mul_rpow_interp_le {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {s t θ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖a ^ ((1 - θ) * s + θ * t) * b ^ ((1 - θ) * s + θ * t)‖ ≤
      ‖a ^ s * b ^ s‖ ^ (1 - θ) * ‖a ^ t * b ^ t‖ ^ θ := by
  by_cases hA : Nontrivial A
  · rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
    · simp
    rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
    · simp
    let aε : ℝ → A := fun ε ↦ a + algebraMap ℝ A ε
    let bε : ℝ → A := fun ε ↦ b + algebraMap ℝ A ε
    have hlim : ∀ z : A, 0 ≤ z → ∀ r : ℝ, 0 ≤ r →
        Tendsto (fun ε ↦ (z + algebraMap ℝ A ε) ^ r) (𝓝[>] (0 : ℝ)) (𝓝 (z ^ r)) := by
      intro z hz r hr
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hsp : IsStrictlyPositive (z + algebraMap ℝ A ε) :=
          (isStrictlyPositive_algebraMap_pos hε).nonneg_add hz
        rw [CFC.rpow_zero _ hsp.nonneg, CFC.rpow_zero _ hz]
      · lift r to ℝ≥0 using hr_pos.le
        have hr_pos' : (0 : ℝ≥0) < r := hr_pos
        have hz_tend : Tendsto (fun ε ↦ z + algebraMap ℝ A ε) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
          simpa only [map_zero, add_zero] using
            (tendsto_const_nhds (x := z)).add
              (((continuous_algebraMap ℝ A).tendsto 0).mono_left nhdsWithin_le_nhds)
        have hc := (CFC.continuousOn_nnrpow r).continuousWithinAt hz
        have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z + algebraMap ℝ A ε ∈ {w : A | 0 ≤ w} := by
          filter_upwards [self_mem_nhdsWithin] with ε hε
          exact add_nonneg hz (isStrictlyPositive_algebraMap_pos hε).nonneg
        have h_nnr : Tendsto (fun ε ↦ (z + algebraMap ℝ A ε) ^ r) (𝓝[>] (0 : ℝ)) (𝓝 (z ^ r)) :=
          hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tend hev)
        simp_rw [← CFC.nnrpow_eq_rpow hr_pos']
        exact h_nnr
    set u : ℝ := (1 - θ) * s + θ * t
    have hu : 0 ≤ u := by nlinarith [hθ.1, hθ.2]
    have hLHS : Tendsto (fun ε ↦ ‖(aε ε) ^ u * (bε ε) ^ u‖) (𝓝[>] (0 : ℝ))
        (𝓝 ‖a ^ u * b ^ u‖) :=
      ((hlim a ha u hu).mul (hlim b hb u hu)).norm
    have hs_tend : Tendsto (fun ε ↦ ‖(aε ε) ^ s * (bε ε) ^ s‖) (𝓝[>] (0 : ℝ))
        (𝓝 ‖a ^ s * b ^ s‖) :=
      ((hlim a ha s hs).mul (hlim b hb s hs)).norm
    have ht_tend : Tendsto (fun ε ↦ ‖(aε ε) ^ t * (bε ε) ^ t‖) (𝓝[>] (0 : ℝ))
        (𝓝 ‖a ^ t * b ^ t‖) :=
      ((hlim a ha t ht).mul (hlim b hb t ht)).norm
    have hRHS : Tendsto (fun ε ↦ ‖(aε ε) ^ s * (bε ε) ^ s‖ ^ (1 - θ) *
        ‖(aε ε) ^ t * (bε ε) ^ t‖ ^ θ) (𝓝[>] (0 : ℝ))
        (𝓝 (‖a ^ s * b ^ s‖ ^ (1 - θ) * ‖a ^ t * b ^ t‖ ^ θ)) :=
      (hs_tend.rpow_const (Or.inr (sub_nonneg.mpr hθ.2))).mul
        (ht_tend.rpow_const (Or.inr hθ.1))
    refine le_of_tendsto_of_tendsto hLHS hRHS ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact norm_rpow_mul_rpow_interp_le_of_isStrictlyPositive
      ((isStrictlyPositive_algebraMap_pos hε).nonneg_add ha)
      ((isStrictlyPositive_algebraMap_pos hε).nonneg_add hb) s t hθ
  · rw [not_nontrivial_iff_subsingleton] at hA
    have h0 : ∀ x : A, ‖x‖ = 0 := fun x ↦ by rw [Subsingleton.elim x 0, norm_zero]
    rw [h0, h0, h0]
    positivity

/-- Convexity of `t ↦ ‖a ^ t * b ^ t‖` on `[0, ∞)` for nonnegative elements `a, b` in a unital
`CStarAlgebra`. -/
theorem convexOn_norm_rpow_mul_rpow {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ ‖a ^ t * b ^ t‖) := by
  refine ⟨convex_Ici 0, fun s hs t ht α β hα hβ hαβ ↦ ?_⟩
  have hβ_eq : 1 - β = α := by linarith
  have hβ_mem : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ, by linarith⟩
  have h_interp := norm_rpow_mul_rpow_interp_le ha hb hs ht hβ_mem
  rw [hβ_eq] at h_interp
  change ‖a ^ (α * s + β * t) * b ^ (α * s + β * t)‖ ≤ α * ‖a ^ s * b ^ s‖ + β * ‖a ^ t * b ^ t‖
  exact h_interp.trans <|
    Real.geom_mean_le_arith_mean2_weighted hα hβ (norm_nonneg _) (norm_nonneg _) hαβ

/-- Convexity of `t ↦ ‖a ^ t * b ^ t‖` on `[0, 1]` for nonnegative elements `a, b` in a unital
`CStarAlgebra`. -/
theorem convexOn_norm_rpow_mul_rpow_Icc {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ ‖a ^ t * b ^ t‖) :=
  (convexOn_norm_rpow_mul_rpow ha hb).subset Set.Icc_subset_Ici_self (convex_Icc 0 1)

private lemma norm_rpow_mul_rpow_eq_zero_of_pos_eq_zero {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hz : ‖a ^ r₀ * b ^ r₀‖ = 0) {r : ℝ} (hr : 0 < r) :
    ‖a ^ r * b ^ r‖ = 0 := by
  have hmul₀ : a ^ r₀ * b ^ r₀ = 0 := norm_eq_zero.mp hz
  have hpow2 : ∀ n : ℕ, a ^ ((2 : ℝ) ^ n * r₀) * b ^ ((2 : ℝ) ^ n * r₀) = 0 := by
    intro n
    induction n with
    | zero => simpa using hmul₀
    | succ n ih =>
      have hn : 0 ≤ (2 : ℝ) ^ n * r₀ := by positivity
      have hexp : (2 : ℝ) ^ (n + 1) * r₀ = (2 : ℝ) ^ n * r₀ + (2 : ℝ) ^ n * r₀ := by
        rw [pow_succ]; ring
      rw [hexp, rpow_add_of_nonneg ha hn hn, rpow_add_of_nonneg hb hn hn, mul_assoc (a ^ _),
        ← mul_assoc (a ^ _) (b ^ _), ih, zero_mul, mul_zero]
  obtain ⟨N, hN⟩ := exists_nat_gt (r / r₀)
  have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ N := by
    exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  have h_le : r ≤ (2 : ℝ) ^ N * r₀ := by
    calc r = (r / r₀) * r₀ := (div_mul_cancel₀ r hr₀.ne').symm
      _ ≤ (N : ℝ) * r₀ := mul_le_mul_of_nonneg_right hN.le hr₀.le
      _ ≤ (2 : ℝ) ^ N * r₀ := mul_le_mul_of_nonneg_right hN_le hr₀.le
  set s : ℝ := (2 : ℝ) ^ N * r₀
  have hs : 0 < s := by positivity
  have hcord := norm_rpow_mul_rpow_le_of_le ha hb hr.le h_le hs
  rw [hpow2 N, norm_zero, Real.zero_rpow (div_pos hr hs).ne'] at hcord
  exact le_antisymm hcord (norm_nonneg _)

/-- Log-convexity of `t ↦ Real.log ‖a ^ t * b ^ t‖` on `[0, ∞)` (with Lean's `Real.log 0 = 0`)
for nonnegative elements `a, b` in a unital `CStarAlgebra`. -/
theorem convexOn_log_norm_rpow_mul_rpow {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ Real.log ‖a ^ t * b ^ t‖) := by
  refine ⟨convex_Ici 0, fun s hs t ht α β hα hβ hαβ ↦ ?_⟩
  change Real.log ‖a ^ (α * s + β * t) * b ^ (α * s + β * t)‖ ≤
    α * Real.log ‖a ^ s * b ^ s‖ + β * Real.log ‖a ^ t * b ^ t‖
  have hβ_mem : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ, by linarith⟩
  have hβ_eq : 1 - β = α := by linarith
  set u : ℝ := α * s + β * t
  have hu_nn : 0 ≤ u := add_nonneg (mul_nonneg hα hs) (mul_nonneg hβ ht)
  have log_norm_zero_at : ∀ r : ℝ, 0 ≤ r → (∃ r₀ : ℝ, 0 < r₀ ∧ ‖a ^ r₀ * b ^ r₀‖ = 0) →
      Real.log ‖a ^ r * b ^ r‖ = 0 := by
    intro r hr ⟨r₀, hr₀, hz₀⟩
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [CFC.rpow_zero a ha, CFC.rpow_zero b hb, mul_one]
      by_cases hA : Nontrivial A
      · simp
      · rw [not_nontrivial_iff_subsingleton] at hA
        simp [Subsingleton.elim (1 : A) 0]
    · rw [norm_rpow_mul_rpow_eq_zero_of_pos_eq_zero ha hb hr₀ hz₀ hr_pos, Real.log_zero]
  by_cases hdeg : ∃ r₀ : ℝ, 0 < r₀ ∧ ‖a ^ r₀ * b ^ r₀‖ = 0
  · rw [log_norm_zero_at u hu_nn hdeg, log_norm_zero_at s hs hdeg, log_norm_zero_at t ht hdeg]
    simp
  · push Not at hdeg
    have h_pos_of_nonneg : ∀ r : ℝ, 0 ≤ r → 0 < ‖a ^ r * b ^ r‖ := by
      intro r hr
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · rcases subsingleton_or_nontrivial A with hA | hA
        · exfalso
          have h0 : ‖a ^ (1 : ℝ) * b ^ (1 : ℝ)‖ = 0 := by
            rw [Subsingleton.elim (a ^ (1 : ℝ) * b ^ (1 : ℝ)) 0, norm_zero]
          exact (hdeg 1 zero_lt_one) h0
        · rw [CFC.rpow_zero a ha, CFC.rpow_zero b hb, mul_one, norm_one]
          exact zero_lt_one
      · exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hdeg r hr_pos))
    have hu_pos : 0 < ‖a ^ u * b ^ u‖ := h_pos_of_nonneg u hu_nn
    have hs_pos : 0 < ‖a ^ s * b ^ s‖ := h_pos_of_nonneg s hs
    have ht_pos : 0 < ‖a ^ t * b ^ t‖ := h_pos_of_nonneg t ht
    have h_interp := norm_rpow_mul_rpow_interp_le ha hb hs ht hβ_mem
    rw [hβ_eq] at h_interp
    have hlog := Real.log_le_log hu_pos h_interp
    rw [Real.log_mul (Real.rpow_pos_of_pos hs_pos α).ne' (Real.rpow_pos_of_pos ht_pos β).ne',
      Real.log_rpow hs_pos, Real.log_rpow ht_pos] at hlog
    exact hlog

/-- Log-convexity of `t ↦ Real.log ‖a ^ t * b ^ t‖` on `[0, 1]` for nonnegative elements
`a, b` in a unital `CStarAlgebra`. -/
theorem convexOn_log_norm_rpow_mul_rpow_Icc {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ Real.log ‖a ^ t * b ^ t‖) :=
  (convexOn_log_norm_rpow_mul_rpow ha hb).subset Set.Icc_subset_Ici_self (convex_Icc 0 1)

/-- Symmetric power-product midpoint bound in a unital `CStarAlgebra`: for `0 ≤ a, b` and
`t ∈ [0, 1]`,
`‖a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)‖ ≤ √(‖a ^ t * b ^ t‖ * ‖a ^ (1 - t) * b ^ (1 - t)‖)`. -/
theorem norm_rpow_one_half_mul_le_sqrt_mul {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)‖ ≤ √(‖a ^ t * b ^ t‖ * ‖a ^ (1 - t) * b ^ (1 - t)‖) := by
  have hmid := norm_rpow_mul_rpow_midpoint_le ha hb ht.1 (sub_nonneg.mpr ht.2)
  rwa [show (t + (1 - t)) / 2 = (1 / 2 : ℝ) by ring] at hmid

/-- Symmetric Cordes upper bound in a unital `CStarAlgebra`: for `0 ≤ a, b` and `t ∈ [0, 1]`,
`√(‖a ^ t * b ^ t‖ * ‖a ^ (1 - t) * b ^ (1 - t)‖) ≤ √‖a * b‖`. -/
theorem sqrt_norm_rpow_mul_le_sqrt_norm {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    √(‖a ^ t * b ^ t‖ * ‖a ^ (1 - t) * b ^ (1 - t)‖) ≤ √‖a * b‖ := by
  refine Real.sqrt_le_sqrt ?_
  have h1 := norm_rpow_mul_rpow_le ha hb ht
  have h2 := norm_rpow_mul_rpow_le ha hb ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have hprod := mul_le_mul h1 h2 (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  refine hprod.trans_eq ?_
  rcases eq_or_lt_of_le (norm_nonneg (a * b)) with h0 | hpos
  · rw [← h0]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · rw [Real.zero_rpow ht_pos.ne', zero_mul]
  · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]

end LogConvexity

end CStarAlgebra

namespace ContinuousLinearMap

section BhatiaDavisHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Bhatia–Davis log-convexity** for bounded positive Hilbert-space operators: for `0 ≤ A, B`,
`0 ≤ s, t`, and `θ ∈ [0, 1]`,
`‖(A ^ ((1 - θ) * s + θ * t)) ∘L (B ^ ((1 - θ) * s + θ * t))‖ ≤`
`‖(A ^ s) ∘L (B ^ s)‖ ^ (1 - θ) * ‖(A ^ t) ∘L (B ^ t)‖ ^ θ`. -/
theorem norm_rpow_comp_rpow_interp_le {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {s t θ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖(A ^ ((1 - θ) * s + θ * t)) ∘L (B ^ ((1 - θ) * s + θ * t))‖ ≤
      ‖(A ^ s) ∘L (B ^ s)‖ ^ (1 - θ) * ‖(A ^ t) ∘L (B ^ t)‖ ^ θ := by
  simp_rw [← mul_def]
  exact CStarAlgebra.norm_rpow_mul_rpow_interp_le hA hB hs ht hθ

/-- Convexity of `t ↦ ‖(A ^ t) ∘L (B ^ t)‖` on `[0, ∞)` for positive operators `A, B`. -/
theorem convexOn_norm_rpow_comp_rpow {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ ‖(A ^ t) ∘L (B ^ t)‖) := by
  simpa only [← mul_def] using CStarAlgebra.convexOn_norm_rpow_mul_rpow hA hB

/-- Convexity of `t ↦ ‖(A ^ t) ∘L (B ^ t)‖` on `[0, 1]` for positive operators `A, B`. -/
theorem convexOn_norm_rpow_comp_rpow_Icc {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ ‖(A ^ t) ∘L (B ^ t)‖) :=
  (convexOn_norm_rpow_comp_rpow hA hB).subset Set.Icc_subset_Ici_self (convex_Icc 0 1)

/-- Log-convexity of `t ↦ Real.log ‖(A ^ t) ∘L (B ^ t)‖` on `[0, ∞)` for positive operators
`A, B`. -/
theorem convexOn_log_norm_rpow_comp_rpow {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ Real.log ‖(A ^ t) ∘L (B ^ t)‖) := by
  simpa only [← mul_def] using CStarAlgebra.convexOn_log_norm_rpow_mul_rpow hA hB

/-- Log-convexity of `t ↦ Real.log ‖(A ^ t) ∘L (B ^ t)‖` on `[0, 1]` for positive operators
`A, B`. -/
theorem convexOn_log_norm_rpow_comp_rpow_Icc {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ Real.log ‖(A ^ t) ∘L (B ^ t)‖) :=
  (convexOn_log_norm_rpow_comp_rpow hA hB).subset Set.Icc_subset_Ici_self (convex_Icc 0 1)

/-- Symmetric power-product midpoint bound for positive Hilbert-space operators: for `t ∈ [0, 1]`,
`‖(A ^ (1 / 2 : ℝ)) ∘L (B ^ (1 / 2 : ℝ))‖ ≤`
`√(‖(A ^ t) ∘L (B ^ t)‖ * ‖(A ^ (1 - t)) ∘L (B ^ (1 - t))‖)`. -/
theorem norm_rpow_one_half_comp_le_sqrt_mul {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(A ^ (1 / 2 : ℝ)) ∘L (B ^ (1 / 2 : ℝ))‖ ≤
      √(‖(A ^ t) ∘L (B ^ t)‖ * ‖(A ^ (1 - t)) ∘L (B ^ (1 - t))‖) := by
  simp_rw [← mul_def]
  exact CStarAlgebra.norm_rpow_one_half_mul_le_sqrt_mul hA hB ht

/-- Symmetric Cordes upper bound for positive Hilbert-space operators: for `t ∈ [0, 1]`,
`√(‖(A ^ t) ∘L (B ^ t)‖ * ‖(A ^ (1 - t)) ∘L (B ^ (1 - t))‖) ≤ √‖A ∘L B‖`. -/
theorem sqrt_norm_rpow_comp_mul_le_sqrt_norm {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    √(‖(A ^ t) ∘L (B ^ t)‖ * ‖(A ^ (1 - t)) ∘L (B ^ (1 - t))‖) ≤ √‖A ∘L B‖ := by
  simp_rw [← mul_def]
  exact CStarAlgebra.sqrt_norm_rpow_mul_le_sqrt_norm hA hB ht

end BhatiaDavisHilbert

section AbuOmarKittaneh

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma quad_form_uv_le_half_add_sqrt {w₁ w₂ m u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    w₁ * u ^ 2 + m * u * v + w₂ * v ^ 2 ≤
      (1 / 2 : ℝ) * (w₁ + w₂ + √((w₁ - w₂) ^ 2 + m ^ 2)) := by
  set Λ : ℝ := (1 / 2 : ℝ) * (w₁ + w₂ + √((w₁ - w₂) ^ 2 + m ^ 2))
  have hdisc : 0 ≤ (w₁ - w₂) ^ 2 + m ^ 2 := by positivity
  have hsqrt_ge : |w₁ - w₂| ≤ √((w₁ - w₂) ^ 2 + m ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg m])
  have hΛ₁ : w₁ ≤ Λ := by
    have h1 : w₁ - w₂ ≤ √((w₁ - w₂) ^ 2 + m ^ 2) := (le_abs_self _).trans hsqrt_ge
    dsimp only [Λ]; linarith
  have hΛ₂ : w₂ ≤ Λ := by
    have h2 : w₂ - w₁ ≤ √((w₁ - w₂) ^ 2 + m ^ 2) :=
      (neg_sub w₁ w₂ ▸ neg_le_abs (w₁ - w₂)).trans hsqrt_ge
    dsimp only [Λ]; linarith
  have hprod : 4 * (Λ - w₁) * (Λ - w₂) = m ^ 2 := by
    have hsq : (2 * Λ - w₁ - w₂) ^ 2 = (w₁ - w₂) ^ 2 + m ^ 2 := by
      have h2 : 2 * Λ - w₁ - w₂ = √((w₁ - w₂) ^ 2 + m ^ 2) := by dsimp only [Λ]; ring
      rw [h2, Real.sq_sqrt hdisc]
    linarith
  have hdiff : Λ - (w₁ * u ^ 2 + m * u * v + w₂ * v ^ 2) =
      (Λ - w₁) * u ^ 2 - m * u * v + (Λ - w₂) * v ^ 2 := by
    calc Λ - (w₁ * u ^ 2 + m * u * v + w₂ * v ^ 2)
        = Λ * (u ^ 2 + v ^ 2) - (w₁ * u ^ 2 + m * u * v + w₂ * v ^ 2) := by rw [huv, mul_one]
      _ = (Λ - w₁) * u ^ 2 - m * u * v + (Λ - w₂) * v ^ 2 := by ring
  have hquad : 0 ≤ (Λ - w₁) * u ^ 2 - m * u * v + (Λ - w₂) * v ^ 2 := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hΛ₁) with hzero | hpos
    · have hm0 : m = 0 := by
        have hmsq : m ^ 2 = 0 := by rw [← hprod, ← hzero, mul_zero, zero_mul]
        exact sq_eq_zero_iff.mp hmsq
      rw [← hzero, hm0]
      nlinarith [sub_nonneg.mpr hΛ₂, sq_nonneg v]
    · refine nonneg_of_mul_nonneg_left ?_ (show 0 < 4 * (Λ - w₁) by linarith)
      have hid : ((Λ - w₁) * u ^ 2 - m * u * v + (Λ - w₂) * v ^ 2) * (4 * (Λ - w₁)) =
          (2 * (Λ - w₁) * u - m * v) ^ 2 := by
        calc ((Λ - w₁) * u ^ 2 - m * u * v + (Λ - w₂) * v ^ 2) * (4 * (Λ - w₁))
            = (2 * (Λ - w₁) * u) ^ 2 - 2 * (2 * (Λ - w₁) * u) * (m * v) +
                (4 * (Λ - w₁) * (Λ - w₂)) * v ^ 2 := by ring
          _ = (2 * (Λ - w₁) * u - m * v) ^ 2 := by rw [hprod]; ring
      rw [hid]
      exact sq_nonneg _
  linarith

/-- **Abu Omar–Kittaneh spectral radius inequality**: for any bounded linear operators
`A, B, C, D : H →L[ℂ] H` on a complex Hilbert space `H`,
`(spectralRadius ℂ (A ∘L B + C ∘L D)).toReal ≤ (1 / 2) * ((B ∘L A).numericalRadius +`
`(D ∘L C).numericalRadius + √(((B ∘L A).numericalRadius - (D ∘L C).numericalRadius) ^ 2 +`
`4 * ‖B ∘L C‖ * ‖D ∘L A‖))`. -/
theorem toReal_spectralRadius_comp_add_comp_le (A B C D : H →L[ℂ] H) :
    (spectralRadius ℂ (A ∘L B + C ∘L D)).toReal ≤
      (1 / 2 : ℝ) * ((B ∘L A).numericalRadius + (D ∘L C).numericalRadius +
        √(((B ∘L A).numericalRadius - (D ∘L C).numericalRadius) ^ 2 +
          4 * ‖B ∘L C‖ * ‖D ∘L A‖)) := by
  let P : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := blockOp A C 0 0
  let Q : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := blockOp B 0 D 0
  have hPQ : P * Q = blockOp (A ∘L B + C ∘L D) 0 0 0 := by
    change blockOp A C 0 0 * blockOp B 0 D 0 = _
    rw [blockOp_mul_blockOp]
    simp
  have hQP : Q * P = blockOp (B ∘L A) (B ∘L C) (D ∘L A) (D ∘L C) := by
    change blockOp B 0 D 0 * blockOp A C 0 0 = _
    rw [blockOp_mul_blockOp]
    simp
  have hspec_sub : spectrum ℂ (A ∘L B + C ∘L D) ⊆ spectrum ℂ (P * Q) := by
    intro μ hμ hunit
    change IsUnit (algebraMap ℂ _ μ - P * Q) at hunit
    rw [hPQ, Algebra.algebraMap_eq_smul_one, ← blockOp_one, ← blockOp_smul, ← blockOp_sub,
      smul_zero, sub_zero, isUnit_blockOp_diag_iff] at hunit
    change ¬ IsUnit (algebraMap ℂ _ μ - (A ∘L B + C ∘L D)) at hμ
    exact hμ (by simpa [Algebra.algebraMap_eq_smul_one] using hunit.1)
  have hsr_le_PQ : spectralRadius ℂ (A ∘L B + C ∘L D) ≤ spectralRadius ℂ (P * Q) := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
    exact iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ (hspec_sub hμ) le_rfl
  have hsr_le_QP : spectralRadius ℂ (A ∘L B + C ∘L D) ≤ spectralRadius ℂ (Q * P) :=
    hsr_le_PQ.trans_eq (spectralRadius_mul_comm P Q)
  set w₁ : ℝ := (B ∘L A).numericalRadius
  set w₂ : ℝ := (D ∘L C).numericalRadius
  have hw₁ : 0 ≤ w₁ := numericalRadius_nonneg _
  have hw₂ : 0 ≤ w₂ := numericalRadius_nonneg _
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      (spectralRadius ℂ (A ∘L B + C ∘L D)).toReal ≤
        (1 / 2 : ℝ) * (w₁ + w₂ +
          √((w₁ - w₂) ^ 2 + 4 * (‖B ∘L C‖ + ε) * (‖D ∘L A‖ + ε))) := by
    intro ε hε
    set b' : ℝ := ‖B ∘L C‖ + ε
    set d' : ℝ := ‖D ∘L A‖ + ε
    have hb' : 0 < b' := add_pos_of_nonneg_of_pos (norm_nonneg _) hε
    have hd' : 0 < d' := add_pos_of_nonneg_of_pos (norm_nonneg _) hε
    set t : ℝ := √(d' / b')
    have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hd' hb')
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    let S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
      blockOp ((t : ℂ) • (1 : H →L[ℂ] H)) 0 0 1
    let S_inv : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
      blockOp (((t : ℂ)⁻¹) • (1 : H →L[ℂ] H)) 0 0 1
    have hSinvS : S_inv * S = 1 := by
      dsimp only [S_inv, S]
      rw [blockOp_mul_blockOp, ← blockOp_one, blockOp_eq_iff]
      refine ⟨?_, by simp, by simp, by ext x; simp⟩
      ext x
      simp only [comp_apply, add_apply, zero_apply, add_zero, smul_apply, one_def, id_apply]
      rw [smul_smul, inv_mul_cancel₀ htC, one_smul]
    set Mt : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := S * (Q * P) * S_inv
    have hMt_eq : Mt =
        blockOp (B ∘L A) ((t : ℂ) • (B ∘L C)) (((t : ℂ)⁻¹) • (D ∘L A)) (D ∘L C) := by
      dsimp only [Mt, S, S_inv]
      rw [hQP, blockOp_mul_blockOp, blockOp_mul_blockOp, blockOp_eq_iff]
      refine ⟨?_, ?_, ?_, by ext x; simp⟩
      · ext x
        simp only [comp_apply, add_apply, zero_apply, map_zero, add_zero, smul_apply,
          one_def, id_apply, map_smul]
        rw [smul_smul, inv_mul_cancel₀ htC, one_smul]
      · ext x; simp
      · ext x; simp
    have hsr_Mt : spectralRadius ℂ (Q * P) = spectralRadius ℂ Mt := by
      calc spectralRadius ℂ (Q * P)
          = spectralRadius ℂ (S_inv * (S * (Q * P))) := by rw [← mul_assoc, hSinvS, one_mul]
        _ = spectralRadius ℂ ((S * (Q * P)) * S_inv) := spectralRadius_mul_comm S_inv (S * (Q * P))
        _ = spectralRadius ℂ Mt := rfl
    have htoReal_le_nr : (spectralRadius ℂ (A ∘L B + C ∘L D)).toReal ≤ Mt.numericalRadius := by
      have hsr_Mt_le : spectralRadius ℂ (A ∘L B + C ∘L D) ≤ spectralRadius ℂ Mt := by
        rwa [← hsr_Mt]
      exact (ENNReal.toReal_mono Mt.spectralRadius_ne_top hsr_Mt_le).trans
        Mt.toReal_spectralRadius_le_numericalRadius
    set Λε : ℝ := (1 / 2 : ℝ) * (w₁ + w₂ + √((w₁ - w₂) ^ 2 + 4 * b' * d'))
    have hΛε : 0 ≤ Λε := by positivity
    have hnr_le : Mt.numericalRadius ≤ Λε := by
      rw [numericalRadius_le_iff hΛε]
      intro z hz
      have hz_sq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = 1 := by
        rw [← WithLp.prod_norm_sq_eq_of_L2 z, hz, one_pow]
      rw [hMt_eq, inner_blockOp_apply]
      have h1 : ‖⟪z.fst, (B ∘L A) z.fst⟫_ℂ‖ ≤ w₁ * ‖z.fst‖ ^ 2 :=
        (B ∘L A).norm_inner_apply_self_le_numericalRadius z.fst
      have h4 : ‖⟪z.snd, (D ∘L C) z.snd⟫_ℂ‖ ≤ w₂ * ‖z.snd‖ ^ 2 :=
        (D ∘L C).norm_inner_apply_self_le_numericalRadius z.snd
      have h2 : ‖⟪z.fst, ((t : ℂ) • (B ∘L C)) z.snd⟫_ℂ‖ ≤
          (t * ‖B ∘L C‖) * ‖z.fst‖ * ‖z.snd‖ := by
        refine (norm_inner_le_norm z.fst _).trans ?_
        rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        calc ‖z.fst‖ * (t * ‖(B ∘L C) z.snd‖)
            ≤ ‖z.fst‖ * (t * (‖B ∘L C‖ * ‖z.snd‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ((B ∘L C).le_opNorm z.snd) ht.le) (norm_nonneg _)
          _ = (t * ‖B ∘L C‖) * ‖z.fst‖ * ‖z.snd‖ := by ring
      have h3 : ‖⟪z.snd, (((t : ℂ)⁻¹) • (D ∘L A)) z.fst⟫_ℂ‖ ≤
          (t⁻¹ * ‖D ∘L A‖) * ‖z.fst‖ * ‖z.snd‖ := by
        refine (norm_inner_le_norm z.snd _).trans ?_
        rw [smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le]
        calc ‖z.snd‖ * (t⁻¹ * ‖(D ∘L A) z.fst‖)
            ≤ ‖z.snd‖ * (t⁻¹ * (‖D ∘L A‖ * ‖z.fst‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ((D ∘L A).le_opNorm z.fst)
                  (inv_nonneg.mpr ht.le)) (norm_nonneg _)
          _ = (t⁻¹ * ‖D ∘L A‖) * ‖z.fst‖ * ‖z.snd‖ := by ring
      set m : ℝ := t * ‖B ∘L C‖ + t⁻¹ * ‖D ∘L A‖
      have hm_nn : 0 ≤ m := by positivity
      have hnorm_quad : ‖⟪z.fst, (B ∘L A) z.fst⟫_ℂ + ⟪z.fst, ((t : ℂ) • (B ∘L C)) z.snd⟫_ℂ +
          ⟪z.snd, (((t : ℂ)⁻¹) • (D ∘L A)) z.fst⟫_ℂ + ⟪z.snd, (D ∘L C) z.snd⟫_ℂ‖ ≤
          w₁ * ‖z.fst‖ ^ 2 + m * ‖z.fst‖ * ‖z.snd‖ + w₂ * ‖z.snd‖ ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) h3)) h4).trans
          ?_
        linarith [h1, h2]
      have hm_sq : m ^ 2 ≤ 4 * b' * d' := by
        have hm_le : m ≤ t * b' + t⁻¹ * d' := by
          dsimp only [m, b', d']
          have hε1 : t * ‖B ∘L C‖ ≤ t * (‖B ∘L C‖ + ε) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) ht.le
          have hε2 : t⁻¹ * ‖D ∘L A‖ ≤ t⁻¹ * (‖D ∘L A‖ + ε) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) (inv_nonneg.mpr ht.le)
          linarith
        have hsq_eq : (t * b' + t⁻¹ * d') ^ 2 = 4 * b' * d' := by
          have ht_sq : t ^ 2 = d' / b' := Real.sq_sqrt (div_nonneg hd'.le hb'.le)
          have hti_sq : (t⁻¹) ^ 2 = b' / d' := by rw [inv_pow, ht_sq, inv_div]
          calc (t * b' + t⁻¹ * d') ^ 2
              = t ^ 2 * b' ^ 2 + 2 * (t * t⁻¹) * (b' * d') + (t⁻¹) ^ 2 * d' ^ 2 := by ring
            _ = (d' / b') * b' ^ 2 + 2 * 1 * (b' * d') + (b' / d') * d' ^ 2 := by
                  rw [ht_sq, hti_sq, mul_inv_cancel₀ ht.ne']
            _ = 4 * b' * d' := by field_simp [hb'.ne', hd'.ne']; ring
        nlinarith [pow_le_pow_left₀ hm_nn hm_le 2]
      have hquad := quad_form_uv_le_half_add_sqrt (w₁ := w₁) (w₂ := w₂) (m := m) hz_sq
      have hΛ_le : (1 / 2 : ℝ) * (w₁ + w₂ + √((w₁ - w₂) ^ 2 + m ^ 2)) ≤ Λε := by
        dsimp only [Λε]
        gcongr
      exact hnorm_quad.trans (hquad.trans hΛ_le)
    exact htoReal_le_nr.trans hnr_le
  have htend :
      Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * (w₁ + w₂ +
        √((w₁ - w₂) ^ 2 + 4 * (‖B ∘L C‖ + ε) * (‖D ∘L A‖ + ε))))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((1 / 2 : ℝ) * (w₁ + w₂ + √((w₁ - w₂) ^ 2 + 4 * ‖B ∘L C‖ * ‖D ∘L A‖)))) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hinner : Tendsto (fun ε : ℝ ↦ (w₁ - w₂) ^ 2 + 4 * (‖B ∘L C‖ + ε) * (‖D ∘L A‖ + ε))
        (𝓝[>] (0 : ℝ)) (𝓝 ((w₁ - w₂) ^ 2 + 4 * ‖B ∘L C‖ * ‖D ∘L A‖)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds.mul (tendsto_const_nhds.add h0)).mul (tendsto_const_nhds.add h0))
    exact tendsto_const_nhds.mul (tendsto_const_nhds.add (hinner.sqrt))
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hε_bound ε hε

end AbuOmarKittaneh

section Witnesses

private lemma jordanShiftFinTwo_comp_self :
    jordanShiftFinTwo ∘L jordanShiftFinTwo = 0 := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have h10 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ), EuclideanSpace.single 0 1⟫_ℂ = 0 :=
    horth.2 (by decide)
  ext x
  rw [comp_apply, jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, inner_smul_right, h10, mul_zero, zero_smul, zero_apply]

private lemma spectralRadius_eq_zero_of_sq_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {T : E →L[ℂ] E} (hT : T * T = 0) :
    spectralRadius ℂ T = 0 := by
  have hspec : ∀ μ ∈ spectrum ℂ T, μ = 0 := by
    intro μ hμ
    by_contra hμ0
    apply hμ
    refine isUnit_iff_exists.mpr ⟨μ⁻¹ • 1 + (μ ^ 2)⁻¹ • T, ?_, ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, mul_add, smul_mul_smul_comm,
        smul_mul_smul_comm, mul_one, one_mul, mul_smul_comm, mul_smul_comm, mul_one, hT,
        smul_zero, add_zero, mul_inv_cancel₀ hμ0, one_smul]
      have hcoef : μ * (μ ^ 2)⁻¹ = μ⁻¹ := by field_simp [hμ0]
      rw [hcoef]
      abel
    · rw [Algebra.algebraMap_eq_smul_one, mul_sub, add_mul, add_mul, smul_mul_smul_comm,
        smul_mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, one_mul, mul_one, hT,
        smul_zero, add_zero, inv_mul_cancel₀ hμ0, one_smul]
      have hcoef : (μ ^ 2)⁻¹ * μ = μ⁻¹ := by field_simp [hμ0]
      rw [hcoef]
      abel
  rw [spectralRadius_eq_of_unital]
  exact le_antisymm (iSup₂_le fun μ hμ ↦ by simp [hspec μ hμ]) bot_le

/-- Sharpness witness on `EuclideanSpace ℂ (Fin 2)` for Abu Omar–Kittaneh's spectral radius
inequality: there exist nonzero `A, B, C, D` with `A ∘L B + C ∘L D ≠ 0` such that the spectral
radius `(spectralRadius ℂ (A ∘L B + C ∘L D)).toReal = 0`, the Abu Omar–Kittaneh upper bound equals
`1 / 2`, and `‖A ∘L B + C ∘L D‖ = 2`, giving a strict gap `0 < 1 / 2 < 2`. -/
theorem exists_toReal_spectralRadius_comp_add_comp_lt_norm_finTwo :
    ∃ A B C D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧ A ∘L B + C ∘L D ≠ 0 ∧
        (spectralRadius ℂ (A ∘L B + C ∘L D)).toReal <
          (1 / 2 : ℝ) * ((B ∘L A).numericalRadius + (D ∘L C).numericalRadius +
            √(((B ∘L A).numericalRadius - (D ∘L C).numericalRadius) ^ 2 +
              4 * ‖B ∘L C‖ * ‖D ∘L A‖)) ∧
        (1 / 2 : ℝ) * ((B ∘L A).numericalRadius + (D ∘L C).numericalRadius +
            √(((B ∘L A).numericalRadius - (D ∘L C).numericalRadius) ^ 2 +
              4 * ‖B ∘L C‖ * ‖D ∘L A‖)) < ‖A ∘L B + C ∘L D‖ := by
  let I2 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
  let J := jordanShiftFinTwo
  have hsum : I2 ∘L J + J ∘L I2 = (2 : ℂ) • J := by
    rw [show I2 = 1 from rfl, one_def, id_comp, comp_id, two_smul]
  have hsq : ((2 : ℂ) • J) * ((2 : ℂ) • J) = 0 := by
    rw [mul_def, comp_smul, smul_comp, smul_smul, jordanShiftFinTwo_comp_self, smul_zero]
  have hsr : (spectralRadius ℂ ((2 : ℂ) • J)).toReal = 0 := by
    rw [spectralRadius_eq_zero_of_sq_eq_zero hsq, ENNReal.toReal_zero]
  have hBA : (J ∘L I2).numericalRadius = 1 / 2 := by
    rw [show I2 = 1 from rfl, one_def, comp_id, numericalRadius_jordanShiftFinTwo]
  have hDC : (I2 ∘L J).numericalRadius = 1 / 2 := by
    rw [show I2 = 1 from rfl, one_def, id_comp, numericalRadius_jordanShiftFinTwo]
  have hBC : ‖J ∘L J‖ = 0 := by rw [jordanShiftFinTwo_comp_self, norm_zero]
  have hDA : ‖I2 ∘L I2‖ = 1 := by
    rw [show I2 = 1 from rfl, ← mul_def, one_mul, norm_one]
  have hnorm : ‖(2 : ℂ) • J‖ = 2 := by
    rw [norm_smul, norm_jordanShiftFinTwo, mul_one]
    norm_num
  refine ⟨I2, J, J, I2, one_ne_zero, jordanShiftFinTwo_ne_zero, jordanShiftFinTwo_ne_zero,
    one_ne_zero, ?_, ?_, ?_⟩
  · rw [hsum]
    exact smul_ne_zero (by norm_num) jordanShiftFinTwo_ne_zero
  · rw [hsum, hsr, hBA, hDC, hBC, hDA]
    norm_num
  · rw [hsum, hBA, hDC, hBC, hDA, hnorm]
    norm_num

/-- Strict non-commuting log-convexity witness on `EuclideanSpace ℂ (Fin 2)`: there exist
non-commuting positive operators `0 ≤ A, B` such that
`‖(A ^ (1 / 2 : ℝ)) ∘L (B ^ (1 / 2 : ℝ))‖ < √‖A ∘L B‖`. -/
theorem exists_norm_rpow_one_half_comp_lt_sqrt_norm_finTwo :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ A ∧ 0 ≤ B ∧ A ∘L B ≠ B ∘L A ∧
        ‖(A ^ (1 / 2 : ℝ)) ∘L (B ^ (1 / 2 : ℝ))‖ < √‖A ∘L B‖ := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let v : EuclideanSpace ℂ (Fin 2) := e₀ + e₁
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  let B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ v v
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he00 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, horth.1 0]; norm_num
  have he11 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, horth.1 1]; norm_num
  have he01 : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have he10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have he0v : ⟪e₀, v⟫_ℂ = 1 := by
    rw [show v = e₀ + e₁ from rfl, inner_add_right, he00, he01, add_zero]
  have hve0 : ⟪v, e₀⟫_ℂ = 1 := by
    rw [show v = e₀ + e₁ from rfl, inner_add_left, he00, he10, add_zero]
  have hvv : ⟪v, v⟫_ℂ = 2 := by
    simp only [v, inner_add_left, inner_add_right, he00, he01, he10, he11]; norm_num
  have hv_norm_sq : ‖v‖ ^ 2 = 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, hvv]; norm_num
  have hv_norm : ‖v‖ = √2 := by
    rw [← hv_norm_sq, Real.sqrt_sq (norm_nonneg v)]
  have hA0 : 0 ≤ A := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hB0 : 0 ≤ B := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self v)
  have hAB : A ∘L B = InnerProductSpace.rankOne ℂ e₀ v := by
    ext x
    rw [comp_apply, show A = InnerProductSpace.rankOne ℂ e₀ e₀ from rfl,
      show B = InnerProductSpace.rankOne ℂ v v from rfl,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_smul_right, he0v, mul_one]
  have hBA : B ∘L A = InnerProductSpace.rankOne ℂ v e₀ := by
    ext x
    rw [comp_apply, show A = InnerProductSpace.rankOne ℂ e₀ e₀ from rfl,
      show B = InnerProductSpace.rankOne ℂ v v from rfl,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_smul_right, hve0, mul_one]
  have hne : A ∘L B ≠ B ∘L A := by
    intro h
    have happ := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (T e₀).ofLp 1) h
    rw [hAB, hBA, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      hve0, he00, one_smul, one_smul] at happ
    change (e₀.ofLp 1 : ℂ) = (v.ofLp 1 : ℂ) at happ
    simp [e₀, e₁, v] at happ
  have hA_sq : A * A = A := by
    rw [mul_def]
    ext x
    rw [comp_apply, show A = InnerProductSpace.rankOne ℂ e₀ e₀ from rfl,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_right, he00,
      mul_one]
  have hA_half : A ^ (1 / 2 : ℝ) = A := by
    rw [← CFC.sqrt_eq_rpow]
    exact CFC.sqrt_unique hA_sq hA0
  have hB_half : B ^ (1 / 2 : ℝ) = (√2)⁻¹ • B := by
    rw [← CFC.sqrt_eq_rpow]
    refine CFC.sqrt_unique ?_ (smul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)) hB0)
    rw [mul_def]
    ext x : 1
    rw [comp_apply, smul_apply, smul_apply, map_smul_of_tower,
      show B = InnerProductSpace.rankOne ℂ v v from rfl,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_right, hvv]
    rw [smul_smul, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  have hAB_norm : ‖A ∘L B‖ = √2 := by
    rw [hAB, InnerProductSpace.norm_rankOne, horth.1 0, hv_norm, one_mul]
  have h_half_norm : ‖(A ^ (1 / 2 : ℝ)) ∘L (B ^ (1 / 2 : ℝ))‖ = 1 := by
    rw [hA_half, hB_half, comp_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
      hAB_norm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  refine ⟨A, B, hA0, hB0, hne, ?_⟩
  rw [h_half_norm, hAB_norm]
  exact Real.lt_sqrt_of_sq_lt (by simpa using Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2))

end Witnesses

end ContinuousLinearMap
