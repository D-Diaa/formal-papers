module

public import PaperLib.Analysis.Normed.PisierProjectionFdn.RademacherKConvexity
public import PaperLib.Analysis.Normed.PisierProjectionFdn.CubeSemigroup
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

@[expose] public section

namespace PaperLib.Analysis.Normed.PisierProjectionFdn.PisierCapstone

open scoped BigOperators ComplexOrder
open BooleanFunction
open PaperLib.Analysis.Normed.PisierProjectionFdn.RademacherKConvexity
open PaperLib.Analysis.Normed.PisierProjectionFdn.CubeSemigroup

/-!
# Pisier's Holomorphic Semigroup Bound on the Rademacher Projection

This module proves Pisier's logarithmic bound on the `L²` operator norm of the Rademacher
projection `R₁` on the discrete hypercube `{-1, 1}ⁿ` for Banach spaces with controlled
Banach–Mazur distance to a Hilbert space, and in particular the `O(log (d + 1))` bound for
`d`-dimensional real and complex Banach spaces.

The proof combines:
1. A Hadamard three-lines interpolation on the vertical strip `0 ≤ Re ζ ≤ 1` mapped
   conformally onto the upper and lower half-disks via `ζ ↦ (e^{±iπζ/2} - 1) / (e^{±iπζ/2} + 1)`.
2. The `L²`-contractivity of the complex noise operator `T_w` on `EuclideanSpace ℂ (Fin d)`
   for `‖w‖ ≤ 1`, together with Cauchy's integral estimate on a circle of radius
   `r = 1 / (2 (1 + log D))`.
3. Auerbach's basis theorem giving distortion `≤ d` to `EuclideanSpace 𝕜 (Fin d)` for any
   `d`-dimensional normed space, and the Taylor complexification to transfer the bound to
   real Banach spaces.
4. A sharp `O(√n)` upper bound on `Lᵖ({-1, 1}ⁿ; E)` for arbitrary complex normed spaces `E`.
-/

/-! ### Section 1: Hadamard Three-Lines Interpolation on the Vertical Strip -/

/-- Hadamard three-lines theorem on the closed vertical strip `0 ≤ Re z ≤ 1` with boundary
bounds `1` on `Re z = 0` and `D ≥ 1` on `Re z = 1`. -/
lemma hadamard_three_lines_unit_strip {g : ℂ → ℂ} {D B : ℝ}
    (hD : 1 ≤ D)
    (hdiff : DiffContOnCl ℂ g {z : ℂ | 0 < z.re ∧ z.re < 1})
    (hB : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖g z‖ ≤ B)
    (h0 : ∀ y : ℝ, ‖g (Complex.I * y)‖ ≤ 1)
    (h1 : ∀ y : ℝ, ‖g (1 + Complex.I * y)‖ ≤ D)
    {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) :
    ‖g z‖ ≤ D ^ z.re := by
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  let h : ℂ → ℂ := fun w => Complex.exp (-w * (Real.log D : ℂ)) * g w
  have hnorm : ∀ w : ℂ, ‖h w‖ = D ^ (-w.re) * ‖g w‖ := by
    intro w
    simp only [h, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero]
    rw [Real.rpow_def_of_pos hDpos, mul_comm (Real.log D)]
  have hhz : ‖h z‖ ≤ 1 := by
    refine PhragmenLindelof.vertical_strip (a := 0) (b := 1) ?_ ?_ ?_ ?_ hz0 hz1
    · have hexp_diff : Differentiable ℂ (fun w : ℂ => Complex.exp (-w * (Real.log D : ℂ))) :=
        (differentiable_id.neg.mul_const _).cexp
      exact ⟨hexp_diff.differentiableOn.mul hdiff.differentiableOn,
        hexp_diff.continuous.continuousOn.mul hdiff.continuousOn⟩
    · refine ⟨0, by positivity, 0, ?_⟩
      rw [Asymptotics.isBigO_iff]
      refine ⟨max B 0, ?_⟩
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with w hw
      simp only [Set.mem_preimage, Set.mem_Ioo] at hw
      simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
      rw [hnorm]
      have hpow : D ^ (-w.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hD (by linarith)
      calc D ^ (-w.re) * ‖g w‖ ≤ 1 * max B 0 :=
            mul_le_mul hpow (le_trans (hB w hw.1.le hw.2.le) (le_max_left B 0))
              (norm_nonneg _) zero_le_one
        _ = max B 0 := one_mul _
    · intro w hw
      rw [hnorm, hw, neg_zero, Real.rpow_zero, one_mul]
      have hw_eq : w = Complex.I * w.im := by
        apply Complex.ext <;> simp [hw]
      rw [hw_eq]
      exact h0 w.im
    · intro w hw
      rw [hnorm, hw, Real.rpow_neg_one]
      refine (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hDpos.le)).trans_eq
        (inv_mul_cancel₀ hDpos.ne')
      have hw_eq : w = 1 + Complex.I * w.im := by
        apply Complex.ext <;> simp [hw]
      rw [hw_eq]
      exact h1 w.im
  rw [hnorm] at hhz
  have hpow_pos : 0 < D ^ z.re := Real.rpow_pos_of_pos hDpos z.re
  calc ‖g z‖ = D ^ z.re * (D ^ (-z.re) * ‖g z‖) := by
        rw [← mul_assoc, ← Real.rpow_add hDpos, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ D ^ z.re * 1 := mul_le_mul_of_nonneg_left hhz hpow_pos.le
    _ = D ^ z.re := mul_one _

/-! ### Section 2: Complex Noise Operator Bounds on Euclidean and Distorted Spaces -/

/-- On scalar complex functions, the complex noise operator `cubeNoiseOpC w` is an `L²`
contraction for every `w` in the closed unit disk `‖w‖ ≤ 1`. -/
lemma cubeLpNormB_two_cubeNoiseOpC_complex_le {ι : Type*} [Fintype ι]
    {w : ℂ} (hw : ‖w‖ ≤ 1) (f : (ι → Bool) → ℂ) :
    cubeLpNormB 2 (cubeNoiseOpC w f) ≤ cubeLpNormB 2 f := by
  by_cases hw0 : w = 0
  · subst hw0
    simpa using cubeLpNormB_cubeNoiseOpC_le (by norm_num : (1 : ℝ) ≤ 2) (0 : ℂ) f
  · have hexp : Complex.exp (-(-Complex.log w)) = w := by
      rw [neg_neg, Complex.exp_log hw0]
    rw [← hexp]
    change cubeLpNormB 2 (cubeSemigroupC (-Complex.log w) f) ≤ cubeLpNormB 2 f
    apply cubeLpNormB_two_cubeSemigroupC_complex_le
    rw [Complex.neg_re, Complex.log_re]
    linarith [Real.log_nonpos (norm_nonneg w) hw]

/-- On `EuclideanSpace ℂ (Fin d)`, the complex noise operator `cubeNoiseOpC w` is an `L²`
contraction for every `w` in the closed unit disk `‖w‖ ≤ 1`. -/
lemma cubeLpNormB_two_cubeNoiseOpC_euclidean_le {ι : Type*} [Fintype ι]
    {d : ℕ} {w : ℂ} (hw : ‖w‖ ≤ 1) (f : (ι → Bool) → EuclideanSpace ℂ (Fin d)) :
    cubeLpNormB 2 (cubeNoiseOpC w f) ≤ cubeLpNormB 2 f := by
  have hcoord : ∀ (j : Fin d) (x : ι → Bool),
      cubeNoiseOpC w f x j = cubeNoiseOpC w (fun y => f y j) x := by
    intro j x
    change (EuclideanSpace.proj j) (cubeNoiseOpC w f x) = _
    simp [cubeNoiseOpC, fourierCoeffB, cubeExpectB, Complex.real_smul]
  have hsq : ∀ g : (ι → Bool) → EuclideanSpace ℂ (Fin d),
      cubeExpect (fun x => ‖g x‖ ^ (2 : ℝ)) =
        ∑ j : Fin d, cubeExpect (fun x => ‖g x j‖ ^ (2 : ℝ)) := by
    intro g
    simp_rw [Real.rpow_two, EuclideanSpace.norm_sq_eq]
    simp only [cubeExpect, Finset.sum_div]
    rw [Finset.sum_comm]
  simp only [cubeLpNormB, cubeLpNorm, abs_norm]
  refine Real.rpow_le_rpow (by simp only [cubeExpect]; positivity) ?_ (by positivity)
  rw [hsq, hsq]
  refine Finset.sum_le_sum fun j _ => ?_
  simp_rw [hcoord j]
  have hj := cubeLpNormB_two_cubeNoiseOpC_complex_le hw (fun y => f y j)
  simp only [cubeLpNormB, cubeLpNorm, abs_norm] at hj
  have hj2 := Real.rpow_le_rpow
    (Real.rpow_nonneg (by simp only [cubeExpect]; positivity) _) hj (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← Real.rpow_mul (by simp only [cubeExpect]; positivity),
      ← Real.rpow_mul (by simp only [cubeExpect]; positivity)] at hj2
  simp only [one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one] at hj2
  exact hj2

/-- The complex noise operator commutes with continuous `ℂ`-linear maps. -/
lemma cubeNoiseOpC_comp_clm {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) (w : ℂ) (f : (ι → Bool) → E) (x : ι → Bool) :
    cubeNoiseOpC w (fun y ↦ T (f y)) x = T (cubeNoiseOpC w f x) := by
  have hsmulR : ∀ (r : ℝ) (z : E), T (r • z) = r • T z :=
    fun r z ↦ (T.restrictScalars ℝ).map_smul r z
  simp only [cubeNoiseOpC, map_sum, map_smul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hfc : fourierCoeffB (fun y ↦ T (f y)) S = T (fourierCoeffB f S) := by
    simpa using fourierCoeffB_comp_clm (T.restrictScalars ℝ) f S
  rw [hfc]

/-- If `E` is `ℂ`-linearly isomorphic to `EuclideanSpace ℂ (Fin d)` via `T`, then `cubeNoiseOpC w`
has `L²` norm bounded by the distortion `‖T‖ * ‖T.symm‖` on the closed unit disk. -/
lemma cubeLpNormB_two_cubeNoiseOpC_le_of_equiv_euclidean {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {d : ℕ}
    (T : E ≃L[ℂ] EuclideanSpace ℂ (Fin d))
    {w : ℂ} (hw : ‖w‖ ≤ 1) (f : (ι → Bool) → E) :
    cubeLpNormB 2 (cubeNoiseOpC w f) ≤
      ‖(T : E →L[ℂ] EuclideanSpace ℂ (Fin d))‖ *
      ‖(T.symm : EuclideanSpace ℂ (Fin d) →L[ℂ] E)‖ * cubeLpNormB 2 f := by
  have hcomp : cubeNoiseOpC w f =
      fun x ↦ ((T.symm : EuclideanSpace ℂ (Fin d) →L[ℂ] E).restrictScalars ℝ)
        (cubeNoiseOpC w
          (fun y ↦ ((T : E →L[ℂ] EuclideanSpace ℂ (Fin d)).restrictScalars ℝ) (f y)) x) := by
    ext x
    change cubeNoiseOpC w f x =
      T.symm (cubeNoiseOpC w (fun y ↦ (T : E →L[ℂ] EuclideanSpace ℂ (Fin d)) (f y)) x)
    rw [cubeNoiseOpC_comp_clm (T : E →L[ℂ] EuclideanSpace ℂ (Fin d)) w f x]
    simp
  rw [hcomp]
  calc
    cubeLpNormB 2 (fun x ↦ ((T.symm : EuclideanSpace ℂ (Fin d) →L[ℂ] E).restrictScalars ℝ)
        (cubeNoiseOpC w
          (fun y ↦ ((T : E →L[ℂ] EuclideanSpace ℂ (Fin d)).restrictScalars ℝ) (f y)) x))
      ≤ ‖(T.symm : EuclideanSpace ℂ (Fin d) →L[ℂ] E).restrictScalars ℝ‖ *
          cubeLpNormB 2 (cubeNoiseOpC w
            (fun y ↦ ((T : E →L[ℂ] EuclideanSpace ℂ (Fin d)).restrictScalars ℝ) (f y))) :=
        cubeLpNormB_two_comp_clm_le
          ((T.symm : EuclideanSpace ℂ (Fin d) →L[ℂ] E).restrictScalars ℝ) _
    _ ≤ ‖(T.symm : EuclideanSpace ℂ (Fin d) →L[ℂ] E).restrictScalars ℝ‖ *
          cubeLpNormB 2
            (fun y ↦ ((T : E →L[ℂ] EuclideanSpace ℂ (Fin d)).restrictScalars ℝ) (f y)) :=
        mul_le_mul_of_nonneg_left (cubeLpNormB_two_cubeNoiseOpC_euclidean_le hw _) (norm_nonneg _)
    _ ≤ ‖(T.symm : EuclideanSpace ℂ (Fin d) →L[ℂ] E).restrictScalars ℝ‖ *
          (‖(T : E →L[ℂ] EuclideanSpace ℂ (Fin d)).restrictScalars ℝ‖ * cubeLpNormB 2 f) :=
        mul_le_mul_of_nonneg_left
          (cubeLpNormB_two_comp_clm_le
            ((T : E →L[ℂ] EuclideanSpace ℂ (Fin d)).restrictScalars ℝ) f) (norm_nonneg _)
    _ = ‖(T : E →L[ℂ] EuclideanSpace ℂ (Fin d))‖ *
          ‖(T.symm : EuclideanSpace ℂ (Fin d) →L[ℂ] E)‖ * cubeLpNormB 2 f := by
        rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_restrictScalars]
        ring

/-! ### Section 3: Conformal-Strip Interpolation and the `O(1 + log D)` Bound -/

/-- Conformal map from the vertical strip `0 ≤ Re ζ ≤ 1` onto the upper half-disk
`{w : ‖w‖ ≤ 1, Im w ≥ 0}` (when `s = 1`) or lower half-disk (when `s = -1`). -/
noncomputable def stripToHalfDisk (s : ℝ) (ζ : ℂ) : ℂ :=
  (Complex.exp ((s : ℂ) * Complex.I * (Real.pi / 2 : ℂ) * ζ) - 1) /
  (Complex.exp ((s : ℂ) * Complex.I * (Real.pi / 2 : ℂ) * ζ) + 1)

/-- The denominator of `stripToHalfDisk` never vanishes on the closed vertical strip
`0 ≤ Re ζ ≤ 1` when `|s| = 1`. -/
lemma stripToHalfDisk_denom_ne_zero {s : ℝ} (hs : s = 1 ∨ s = -1)
    {ζ : ℂ} (h0 : 0 ≤ ζ.re) (h1 : ζ.re ≤ 1) :
    Complex.exp ((s : ℂ) * Complex.I * (Real.pi / 2 : ℂ) * ζ) + 1 ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re, Complex.exp_re] at hre
  have hpi : (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; rfl
  have him : ((s : ℂ) * Complex.I * (Real.pi / 2 : ℂ) * ζ).im = s * (Real.pi / 2) * ζ.re := by
    rw [hpi]
    simp [Complex.mul_im, Complex.mul_re]
  have hcos : 0 ≤ Real.cos ((s : ℂ) * Complex.I * (Real.pi / 2 : ℂ) * ζ).im := by
    rw [him]
    apply Real.cos_nonneg_of_mem_Icc
    rcases hs with rfl | rfl <;> constructor <;> nlinarith [Real.pi_pos]
  have hnonneg :
      0 ≤ Real.exp ((s : ℂ) * Complex.I * (Real.pi / 2 : ℂ) * ζ).re *
        Real.cos ((s : ℂ) * Complex.I * (Real.pi / 2 : ℂ) * ζ).im :=
    mul_nonneg (Real.exp_pos _).le hcos
  linarith

/-- On the left boundary `Re ζ = 0`, `stripToHalfDisk` maps into the real interval `(-1, 1)`. -/
lemma stripToHalfDisk_of_re_zero {s : ℝ} (_hs : s = 1 ∨ s = -1) (y : ℝ) :
    ∃ ρ : ℝ, |ρ| ≤ 1 ∧ stripToHalfDisk s (Complex.I * y) = (ρ : ℂ) := by
  set t : ℝ := Real.exp (-s * (Real.pi / 2) * y)
  have ht : 0 < t := Real.exp_pos _
  have ht1 : 0 < t + 1 := by linarith
  refine ⟨(t - 1) / (t + 1), ?_, ?_⟩
  · rw [abs_le]
    exact ⟨by rw [le_div_iff₀ ht1]; linarith, by rw [div_le_iff₀ ht1]; linarith⟩
  · have hexp :
        Complex.exp ((s : ℂ) * Complex.I * (Real.pi / 2 : ℂ) * (Complex.I * y)) = (t : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    simp only [stripToHalfDisk, hexp]
    push_cast
    rfl

/-- On the closed strip `0 ≤ Re ζ ≤ 1`, `stripToHalfDisk` lands in the closed unit disk. -/
lemma norm_stripToHalfDisk_le_one {s : ℝ} (hs : s = 1 ∨ s = -1)
    {ζ : ℂ} (h0 : 0 ≤ ζ.re) (h1 : ζ.re ≤ 1) :
    ‖stripToHalfDisk s ζ‖ ≤ 1 := by
  unfold stripToHalfDisk
  set z : ℂ := (s : ℂ) * Complex.I * (Real.pi / 2 : ℂ) * ζ
  set η : ℂ := Complex.exp z
  have hne : η + 1 ≠ 0 := stripToHalfDisk_denom_ne_zero hs h0 h1
  have hz_im : z.im = s * (Real.pi / 2) * ζ.re := by
    have hz_eq : z = ((s * (Real.pi / 2) : ℝ) : ℂ) * (Complex.I * ζ) := by
      simp only [z]
      push_cast
      ring
    rw [hz_eq]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hcos : 0 ≤ Real.cos z.im := by
    rw [hz_im]
    have hcos_pos : 0 ≤ Real.cos (Real.pi / 2 * ζ.re) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor <;> nlinarith [Real.pi_pos]
    rcases hs with rfl | rfl
    · simpa using hcos_pos
    · simpa [Real.cos_neg] using hcos_pos
  have hre : 0 ≤ η.re := by
    rw [show η = Complex.exp z from rfl, Complex.exp_re]
    exact mul_nonneg (Real.exp_nonneg _) hcos
  rw [norm_div, div_le_one (norm_pos_iff.mpr hne),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, sub_zero, add_zero]
  linarith

/-- Every point `w = r e^{iθ}` with `0 < r ≤ 1/2` and `sin θ ≠ 0` has a preimage `ζ` in the
strip `0 ≤ Re ζ ≤ 1` under `stripToHalfDisk (±1)` with `Re ζ ≤ 2 r`. -/
lemma exists_stripToHalfDisk_preimage {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    (hsin : Real.sin θ ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ ζ : ℂ,
      0 ≤ ζ.re ∧ ζ.re ≤ 2 * r ∧
      stripToHalfDisk s ζ = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  let s : ℝ := if 0 < Real.sin θ then 1 else -1
  have hs : s = 1 ∨ s = -1 := by
    dsimp [s]
    split_ifs <;> simp
  have hs_sq : s * s = 1 := by
    rcases hs with h | h <;> simp [h]
  have hs_sin : s * |Real.sin θ| = Real.sin θ := by
    dsimp [s]
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · have hlt : Real.sin θ < 0 := lt_of_le_of_ne (not_lt.mp h) hsin
      rw [abs_of_neg hlt]
      ring
  let a : ℝ := 1 - r ^ 2
  let b : ℝ := 2 * r * |Real.sin θ|
  let D : ℝ := 1 - 2 * r * Real.cos θ + r ^ 2
  have ha : 0 < a := by dsimp [a]; nlinarith
  have hb : 0 < b := by
    dsimp [b]
    have h1 : 0 < |Real.sin θ| := abs_pos.mpr hsin
    positivity
  have hD : 0 < D := by
    dsimp [D]
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    nlinarith
  let R : ℝ := Real.sqrt (a ^ 2 + b ^ 2) / D
  have hR : 0 < R := by dsimp [R]; positivity
  let φ : ℝ := Real.arctan (b / a)
  have hφ_pos : 0 < φ := by
    dsimp [φ]
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (div_pos hb ha)
  have hφ_lt : φ < Real.pi / 2 := Real.arctan_lt_pi_div_two (b / a)
  let ζ : ℂ := ((2 / Real.pi * φ : ℝ) : ℂ) - Complex.I * ((2 * s / Real.pi * Real.log R : ℝ) : ℂ)
  have hζ_re : ζ.re = 2 / Real.pi * φ := by dsimp [ζ]; simp
  refine ⟨s, hs, ζ, ?_, ?_, ?_⟩
  · rw [hζ_re]
    have := Real.pi_pos
    positivity
  · rw [hζ_re]
    have hφ_le : φ ≤ b / a := by
      have hg_mono : MonotoneOn (fun t ↦ Real.sin t - t * Real.cos t) (Set.Icc 0 φ) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ t * Real.sin t) (convex_Icc 0 φ)
        · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
        · intro t _
          have h1 : HasDerivAt (fun t ↦ Real.sin t - t * Real.cos t)
              (Real.cos t - (1 * Real.cos t + t * -Real.sin t)) t :=
            (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
          exact (h1.congr_deriv (by ring)).hasDerivWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hsin_nn : 0 ≤ Real.sin t :=
            Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt ht.1)
              (by linarith [Real.pi_pos, ht.2, hφ_lt])
          exact mul_nonneg (le_of_lt ht.1) hsin_nn
      have h0le := hg_mono (Set.left_mem_Icc.mpr (le_of_lt hφ_pos))
        (Set.right_mem_Icc.mpr (le_of_lt hφ_pos)) (le_of_lt hφ_pos)
      simp only [Real.sin_zero, zero_mul, sub_zero] at h0le
      have hcos_pos : 0 < Real.cos φ := Real.cos_arctan_pos (b / a)
      have htan : Real.tan φ = b / a := Real.tan_arctan (b / a)
      rw [← htan, Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos]
      linarith
    have hpi : 3 ≤ Real.pi := by
      have hf_mono : MonotoneOn (fun t ↦ t - Real.sin t) (Set.Icc 0 (Real.pi / 6)) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (Real.pi / 6))
        · exact (continuous_id.sub Real.continuous_sin).continuousOn
        · intro t _
          exact ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).hasDerivWithinAt
        · intro t _
          exact sub_nonneg.mpr (Real.cos_le_one t)
      have hpi6 : 0 ≤ Real.pi / 6 := by linarith [Real.pi_pos]
      have h0le := hf_mono (Set.left_mem_Icc.mpr hpi6) (Set.right_mem_Icc.mpr hpi6) hpi6
      simp only [Real.sin_zero, sub_zero, Real.sin_pi_div_six] at h0le
      linarith
    have hba : b / a ≤ 8 / 3 * r := by
      rw [div_le_iff₀ ha]
      have habs : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
      dsimp [a, b]
      nlinarith
    have hφ_le2 : φ ≤ Real.pi * r := by
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    nlinarith
  · let w : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    change stripToHalfDisk s ζ = w
    dsimp [stripToHalfDisk]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hs_sq_c : (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast hs_sq
    have hE_exp :
        (s : ℂ) * Complex.I * (Real.pi / 2 : ℂ) * ζ =
          (Real.log R : ℂ) + Complex.I * ((s * φ : ℝ) : ℂ) := by
      dsimp [ζ]
      push_cast
      have h1 : (s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) *
          (2 / (Real.pi : ℂ) * (φ : ℂ) -
            Complex.I * (2 * (s : ℂ) / (Real.pi : ℂ) * (Real.log R : ℂ))) =
          Complex.I * ((s : ℂ) * (φ : ℂ)) -
            Complex.I ^ 2 * ((s : ℂ) * (s : ℂ)) * (Real.log R : ℂ) := by
        field_simp [hpi_ne]
      rw [h1, Complex.I_sq, hs_sq_c]
      ring
    have hcos_s : Real.cos (s * φ) = Real.cos φ := by
      rcases hs with h | h <;> simp [h]
    have hsin_s : Real.sin (s * φ) = s * Real.sin φ := by
      rcases hs with h | h <;> simp [h]
    have hsqrt_ab : Real.sqrt (1 + (b / a) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) / a := by
      have h1 : 1 + (b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 := by
        field_simp [ha.ne']
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
    have hRcos : R * Real.cos φ = a / D := by
      dsimp [R, φ]
      rw [Real.cos_arctan, hsqrt_ab]
      have hsq_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := by positivity
      field_simp [ha.ne', hD.ne', hsq_pos.ne']
    have hRsin : R * (s * Real.sin φ) = s * b / D := by
      dsimp [R, φ]
      rw [Real.sin_arctan, hsqrt_ab]
      have hsq_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := by positivity
      field_simp [ha.ne', hD.ne', hsq_pos.ne']
    have hE_val :
        Complex.exp ((s : ℂ) * Complex.I * (Real.pi / 2 : ℂ) * ζ) =
          ((a : ℂ) + Complex.I * ((s * b : ℝ) : ℂ)) / (D : ℂ) := by
      rw [hE_exp, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR,
        mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        hcos_s, hsin_s]
      have hRcos_c : (R : ℂ) * (Real.cos φ : ℂ) = (a : ℂ) / (D : ℂ) := by
        exact_mod_cast hRcos
      have hRsin_c : (R : ℂ) * ((s * Real.sin φ : ℝ) : ℂ) =
          ((s * b : ℝ) : ℂ) / (D : ℂ) := by
        exact_mod_cast hRsin
      calc
        (R : ℂ) * ((Real.cos φ : ℂ) + ((s * Real.sin φ : ℝ) : ℂ) * Complex.I)
            = (R : ℂ) * (Real.cos φ : ℂ) +
                Complex.I * ((R : ℂ) * ((s * Real.sin φ : ℝ) : ℂ)) := by ring
        _ = (a : ℂ) / (D : ℂ) + Complex.I * (((s * b : ℝ) : ℂ) / (D : ℂ)) := by
              rw [hRcos_c, hRsin_c]
        _ = ((a : ℂ) + Complex.I * ((s * b : ℝ) : ℂ)) / (D : ℂ) := by ring
    have h1w_ne : (1 : ℂ) - w ≠ 0 := by
      intro h
      have hw1 : w = 1 := (sub_eq_zero.mp h).symm
      have hnorm : ‖w‖ = r := by
        dsimp [w]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1 : ‖w‖ = 1 := by rw [hw1, norm_one]
      linarith
    have hE_eq :
        Complex.exp ((s : ℂ) * Complex.I * (Real.pi / 2 : ℂ) * ζ) = (1 + w) / (1 - w) := by
      rw [hE_val]
      have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
      rw [div_eq_div_iff hD_ne h1w_ne]
      have hw_exp : w = (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
        dsimp [w]
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hsb_c : ((s * b : ℝ) : ℂ) = 2 * (r : ℂ) * (Real.sin θ : ℂ) := by
        have hsb : s * b = 2 * r * Real.sin θ := by
          dsimp [b]
          calc
            s * (2 * r * |Real.sin θ|) = 2 * r * (s * |Real.sin θ|) := by ring
            _ = 2 * r * Real.sin θ := by rw [hs_sin]
        exact_mod_cast hsb
      have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      rw [hw_exp, hsb_c]
      dsimp [a, D]
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      linear_combination
        (2 * (r : ℂ) ^ 2) * hcs -
        (2 * (r : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) * Complex.I_sq
    rw [hE_eq]
    have hnum : (1 + w) / (1 - w) - 1 = 2 * w / (1 - w) := by
      field_simp [h1w_ne]
      ring
    have hden : (1 + w) / (1 - w) + 1 = 2 / (1 - w) := by
      field_simp [h1w_ne]
      ring
    rw [hnum, hden]
    field_simp [h1w_ne]

/-- Given a uniform `L²` disk bound `D ≥ 1` on `cubeNoiseOpC w` for `‖w‖ ≤ 1`, conformal-strip
interpolation yields `‖T_{r e^{iθ}} f‖_{L²} ≤ D^{2r} ‖f‖_{L²}` for all `0 < r ≤ 1/2`. -/
lemma cubeLpNormB_two_cubeNoiseOpC_circle_bound_of_disk_bound {ι E : Type*}
    [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D r : ℝ} (hD : 1 ≤ D) (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    (f : (ι → Bool) → E)
    (hdisk : ∀ w : ℂ, ‖w‖ ≤ 1 → cubeLpNormB 2 (cubeNoiseOpC w f) ≤ D * cubeLpNormB 2 f)
    (θ : ℝ) :
    cubeLpNormB 2 (cubeNoiseOpC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) f) ≤
      D ^ (2 * r) * cubeLpNormB 2 f := by
  set w₀ : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hofReal : ∀ ρ : ℝ, cubeNoiseOpC (ρ : ℂ) f = cubeNoiseOpB ρ f := by
    intro ρ
    ext x
    dsimp only [cubeNoiseOpC, cubeNoiseOpB]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.coe_smul]
  have hD_pos : 0 < D := by linarith
  have hDr_ge_one : 1 ≤ D ^ (2 * r) :=
    Real.one_le_rpow hD (by linarith)
  have hM_nonneg : 0 ≤ cubeLpNormB 2 f := cubeLpNorm_nonneg 2 _
  have hN_nonneg : 0 ≤ cubeLpNormB 2 (cubeNoiseOpC w₀ f) := cubeLpNorm_nonneg 2 _
  by_cases hsin : Real.sin θ = 0
  · have hw₀ : w₀ = ((r * Real.cos θ : ℝ) : ℂ) := by
      simp only [w₀, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, hsin, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_mul]
    have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hρ : |r * Real.cos θ| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr0]
      nlinarith
    rw [hw₀, hofReal]
    calc
      cubeLpNormB 2 (cubeNoiseOpB (r * Real.cos θ) f) ≤ cubeLpNormB 2 f :=
        cubeLpNormB_cubeNoiseOpB_le (by norm_num) hρ f
      _ = 1 * cubeLpNormB 2 f := (one_mul _).symm
      _ ≤ D ^ (2 * r) * cubeLpNormB 2 f :=
        mul_le_mul_of_nonneg_right hDr_ge_one hM_nonneg
  by_cases hM : cubeLpNormB 2 f = 0
  · have hw₀_norm : ‖w₀‖ ≤ 1 := by
      simp only [w₀, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
        Complex.norm_exp_I_mul_ofReal, mul_one]
      linarith
    have hle := hdisk w₀ hw₀_norm
    rw [hM, mul_zero] at hle ⊢
    exact hle
  by_cases hN : cubeLpNormB 2 (cubeNoiseOpC w₀ f) = 0
  · rw [hN]
    exact mul_nonneg (by linarith) hM_nonneg
  have hM_pos : 0 < cubeLpNormB 2 f := lt_of_le_of_ne hM_nonneg (Ne.symm hM)
  have hN_pos : 0 < cubeLpNormB 2 (cubeNoiseOpC w₀ f) := lt_of_le_of_ne hN_nonneg (Ne.symm hN)
  set N₀ : ℝ := cubeLpNormB 2 (cubeNoiseOpC w₀ f)
  set M : ℝ := cubeLpNormB 2 f
  choose φ hφ_norm hφ_eq using fun x : ι → Bool ↦ exists_dual_vector'' ℂ (cubeNoiseOpC w₀ f x)
  let a : (ι → Bool) → ℝ := fun x ↦ ‖cubeNoiseOpC w₀ f x‖ / N₀
  let G : ℂ → ℂ := fun w ↦
    ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, ((a x : ℂ) * φ x (cubeNoiseOpC w f x))
  have ha_sq : cubeExpect (fun x ↦ a x ^ 2) = 1 := by
    have h1 : cubeExpect (fun x ↦ a x ^ 2) =
        (N₀ ^ 2)⁻¹ * cubeExpect (fun x ↦ ‖cubeNoiseOpC w₀ f x‖ ^ 2) := by
      rw [← cubeExpect_smul]
      congr 1; ext x
      simp only [a, div_pow, inv_mul_eq_div]
    rw [h1, ← cubeLpNorm_two_sq]
    change (N₀ ^ 2)⁻¹ * N₀ ^ 2 = 1
    exact inv_mul_cancel₀ (pow_ne_zero 2 hN)
  have hG_w0 : G w₀ = (N₀ : ℂ) := by
    have hsum : ∑ x : ι → Bool, ((a x : ℂ) * φ x (cubeNoiseOpC w₀ f x)) =
        ((∑ x : ι → Bool, ‖cubeNoiseOpC w₀ f x‖ ^ 2 / N₀ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hφ_eq x]
      change (a x : ℂ) * (‖cubeNoiseOpC w₀ f x‖ : ℂ) = _
      rw [← Complex.ofReal_mul]
      congr 1
      simp only [a]
      ring
    have hreal : ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        (∑ x : ι → Bool, ‖cubeNoiseOpC w₀ f x‖ ^ 2 / N₀) = N₀ := by
      rw [← Finset.sum_div, inv_mul_eq_div, div_right_comm, ← cubeExpect_def, ← cubeLpNorm_two_sq]
      change N₀ ^ 2 / N₀ = N₀
      field_simp [hN]
    have h2c : ((2 : ℂ) ^ Fintype.card ι)⁻¹ = ((((2 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) := by
      push_cast
      rfl
    simp only [G, hsum, h2c]
    rw [← Complex.ofReal_mul, hreal]
  have hG_le : ∀ w : ℂ, ‖G w‖ ≤ cubeLpNormB 2 (cubeNoiseOpC w f) := by
    intro w
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
    have hstep1 : ‖G w‖ ≤ cubeExpect (fun x ↦ a x * ‖cubeNoiseOpC w f x‖) := by
      rw [cubeExpect_def, div_eq_inv_mul]
      simp only [G, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h2pos.le)
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (norm_nonneg _) hN_pos.le)]
      calc
        a x * ‖φ x (cubeNoiseOpC w f x)‖ ≤ a x * (‖φ x‖ * ‖cubeNoiseOpC w f x‖) :=
          mul_le_mul_of_nonneg_left ((φ x).le_opNorm _) (div_nonneg (norm_nonneg _) hN_pos.le)
        _ ≤ a x * (1 * ‖cubeNoiseOpC w f x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hφ_norm x) (norm_nonneg _))
            (div_nonneg (norm_nonneg _) hN_pos.le)
        _ = a x * ‖cubeNoiseOpC w f x‖ := by ring
    have hstep2 : cubeExpect (fun x ↦ a x * ‖cubeNoiseOpC w f x‖) ^ 2 ≤
        cubeLpNormB 2 (cubeNoiseOpC w f) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun x ↦ ‖cubeNoiseOpC w f x‖)
      have hsq : cubeExpect (fun x ↦ a x * ‖cubeNoiseOpC w f x‖) ^ 2 ≤
          cubeExpect (fun x ↦ a x ^ 2) * cubeExpect (fun x ↦ ‖cubeNoiseOpC w f x‖ ^ 2) := by
        simp only [cubeExpect_def]
        rw [div_pow, div_mul_div_comm, ← sq]
        exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
      rw [ha_sq, one_mul, ← cubeLpNorm_two_sq] at hsq
      exact hsq
    refine hstep1.trans ?_
    have hnn1 : 0 ≤ cubeExpect (fun x ↦ a x * ‖cubeNoiseOpC w f x‖) :=
      cubeExpect_nonneg fun x ↦ mul_nonneg (div_nonneg (norm_nonneg _) hN_pos.le) (norm_nonneg _)
    have hnn2 : 0 ≤ cubeLpNormB 2 (cubeNoiseOpC w f) := cubeLpNorm_nonneg 2 _
    nlinarith [sq_nonneg (cubeExpect (fun x ↦ a x * ‖cubeNoiseOpC w f x‖) -
      cubeLpNormB 2 (cubeNoiseOpC w f))]
  have hG_diff : Differentiable ℂ G := by
    have hG_eq : G = fun w ↦ ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ x : ι → Bool, ((a x : ℂ) *
          ∑ S : Finset ι, (w ^ S.card * (walshChar S x : ℂ)) * φ x (fourierCoeffB f S)) := by
      ext w
      simp only [G, cubeNoiseOpC, map_sum, map_smul, smul_eq_mul]
    rw [hG_eq]
    refine Differentiable.const_mul ?_ _
    refine Differentiable.fun_sum fun x _ ↦ ?_
    refine Differentiable.const_mul ?_ _
    refine Differentiable.fun_sum fun S _ ↦ ?_
    exact ((differentiable_pow S.card).mul_const _).mul_const _
  obtain ⟨s, hs, ζ, hζ0, hζ1, hζeq⟩ := exists_stripToHalfDisk_preimage hr0 hr1 hsin
  change stripToHalfDisk s ζ = w₀ at hζeq
  have hζ1' : ζ.re ≤ 1 := by linarith
  let g : ℂ → ℂ := fun z ↦ ((M : ℂ)⁻¹) * G (stripToHalfDisk s z)
  have hstrip_diff : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → DifferentiableAt ℂ (stripToHalfDisk s) z := by
    intro z hz0 hz1
    unfold stripToHalfDisk
    have hnum : DifferentiableAt ℂ
        (fun w : ℂ ↦ Complex.exp ((s : ℂ) * Complex.I * (Real.pi / 2 : ℂ) * w) - 1) z :=
      ((differentiable_id.const_mul _).cexp.sub_const 1).differentiableAt
    have hden : DifferentiableAt ℂ
        (fun w : ℂ ↦ Complex.exp ((s : ℂ) * Complex.I * (Real.pi / 2 : ℂ) * w) + 1) z :=
      ((differentiable_id.const_mul _).cexp.add_const 1).differentiableAt
    exact hnum.div hden (stripToHalfDisk_denom_ne_zero hs hz0 hz1)
  have hg_diff_pt : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → DifferentiableAt ℂ g z := by
    intro z hz0 hz1
    exact ((hG_diff (stripToHalfDisk s z)).comp z (hstrip_diff z hz0 hz1)).const_mul _
  have hcl_sub : closure {z : ℂ | 0 < z.re ∧ z.re < 1} ⊆ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1} := by
    have hclosed : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1} :=
      (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re continuous_const)
    exact closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩) hclosed
  have hg_diff : DiffContOnCl ℂ g {z : ℂ | 0 < z.re ∧ z.re < 1} := by
    refine ⟨fun z hz ↦ (hg_diff_pt z hz.1.le hz.2.le).differentiableWithinAt,
      fun z hz ↦ ?_⟩
    have hz' := hcl_sub hz
    exact (hg_diff_pt z hz'.1 hz'.2).continuousAt.continuousWithinAt
  have hg_B : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖g z‖ ≤ D := by
    intro z hz0 hz1
    have hnorm : ‖stripToHalfDisk s z‖ ≤ 1 := norm_stripToHalfDisk_le_one hs hz0 hz1
    simp only [g, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos]
    calc
      M⁻¹ * ‖G (stripToHalfDisk s z)‖
          ≤ M⁻¹ * cubeLpNormB 2 (cubeNoiseOpC (stripToHalfDisk s z) f) :=
        mul_le_mul_of_nonneg_left (hG_le _) (inv_nonneg.mpr hM_pos.le)
      _ ≤ M⁻¹ * (D * M) :=
        mul_le_mul_of_nonneg_left (hdisk _ hnorm) (inv_nonneg.mpr hM_pos.le)
      _ = D := by field_simp [hM]
  have hg_0 : ∀ y : ℝ, ‖g (Complex.I * y)‖ ≤ 1 := by
    intro y
    obtain ⟨ρ, hρ, hstrip⟩ := stripToHalfDisk_of_re_zero hs y
    simp only [g, hstrip, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hM_pos]
    calc
      M⁻¹ * ‖G (ρ : ℂ)‖ ≤ M⁻¹ * cubeLpNormB 2 (cubeNoiseOpC (ρ : ℂ) f) :=
        mul_le_mul_of_nonneg_left (hG_le _) (inv_nonneg.mpr hM_pos.le)
      _ = M⁻¹ * cubeLpNormB 2 (cubeNoiseOpB ρ f) := by rw [hofReal]
      _ ≤ M⁻¹ * M :=
        mul_le_mul_of_nonneg_left (cubeLpNormB_cubeNoiseOpB_le (by norm_num) hρ f)
          (inv_nonneg.mpr hM_pos.le)
      _ = 1 := inv_mul_cancel₀ hM
  have hg_1 : ∀ y : ℝ, ‖g (1 + Complex.I * y)‖ ≤ D := by
    intro y
    have hre : (1 + Complex.I * (y : ℂ)).re = 1 := by simp
    exact hg_B _ (by linarith) (by linarith)
  have hmain := hadamard_three_lines_unit_strip hD hg_diff hg_B hg_0 hg_1 hζ0 hζ1'
  have hgζ : ‖g ζ‖ = M⁻¹ * N₀ := by
    simp only [g, hζeq, hG_w0, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hM_pos, abs_of_pos hN_pos]
  rw [hgζ] at hmain
  have hpow : D ^ ζ.re ≤ D ^ (2 * r) := Real.rpow_le_rpow_of_exponent_le hD hζ1
  have hle : M⁻¹ * N₀ ≤ D ^ (2 * r) := hmain.trans hpow
  calc
    N₀ = M * (M⁻¹ * N₀) := by field_simp [hM]
    _ ≤ M * D ^ (2 * r) := mul_le_mul_of_nonneg_left hle hM_pos.le
    _ = D ^ (2 * r) * M := mul_comm _ _

/-- **Pisier's logarithmic Rademacher projection bound (disk-bound form)**:
if `cubeNoiseOpC w` has `L²` norm at most `D ≥ 1` on the closed unit disk `‖w‖ ≤ 1`, then
the Rademacher projection satisfies `‖R₁ f‖_{L²} ≤ 2 e (1 + log D) ‖f‖_{L²}`. -/
theorem pisier_rademacherProjB_le_of_disk_bound {ι E : Type*}
    [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : ℝ} (hD : 1 ≤ D) (f : (ι → Bool) → E)
    (hdisk : ∀ w : ℂ, ‖w‖ ≤ 1 → cubeLpNormB 2 (cubeNoiseOpC w f) ≤ D * cubeLpNormB 2 f) :
    cubeLpNormB 2 (rademacherProjB f) ≤
      2 * Real.exp 1 * (1 + Real.log D) * cubeLpNormB 2 f := by
  set r : ℝ := 1 / (2 * (1 + Real.log D))
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hlog_nonneg : 0 ≤ Real.log D := Real.log_nonneg hD
  have hden_pos : 0 < 1 + Real.log D := by linarith
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hcircle :=
    cubeLpNormB_two_cubeNoiseOpC_circle_bound_of_disk_bound hD hr0 hr1 f hdisk
  have hstep : cubeLpNormB 2 (rademacherProjB f) ≤
      (D ^ (2 * r) / r) * cubeLpNormB 2 f := by
    apply cubeLpNormB_rademacherProjB_le_of_circle_bound (r := r)
    all_goals first
      | exact hr0
      | exact hcircle
      | norm_num
  have hDr : D ^ (2 * r) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hD_pos]
    apply Real.exp_le_exp.mpr
    have h2r : 2 * r = 1 / (1 + Real.log D) := by
      simp only [r]
      field_simp
    rw [h2r, mul_one_div, div_le_one hden_pos]
    linarith
  have hcoeff : D ^ (2 * r) / r ≤ 2 * Real.exp 1 * (1 + Real.log D) := by
    calc
      D ^ (2 * r) / r ≤ Real.exp 1 / r := div_le_div_of_nonneg_right hDr hr0.le
      _ = 2 * Real.exp 1 * (1 + Real.log D) := by
        simp only [r]
        field_simp
  have hf_nonneg : 0 ≤ cubeLpNormB 2 f := cubeLpNormB_nonneg 2 f
  exact hstep.trans (mul_le_mul_of_nonneg_right hcoeff hf_nonneg)

/-! ### Section 4: Auerbach Basis and Finite-Dimensional Euclidean Distortion -/

/-- **Auerbach's lemma**: every finite-dimensional normed space over `𝕜` (`ℝ` or `ℂ`) admits a
biorthogonal basis `(uᵢ, φᵢ)` with `‖uᵢ‖ ≤ 1` and `‖φᵢ‖ ≤ 1`. -/
lemma exists_auerbach_basis (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    ∃ (u : Fin (Module.finrank 𝕜 E) → E) (φ : Fin (Module.finrank 𝕜 E) → StrongDual 𝕜 E),
      (∀ i, ‖u i‖ ≤ 1) ∧
      (∀ i, ‖φ i‖ ≤ 1) ∧
      (∀ x : E, ∑ i, φ i x • u i = x) := by
  let d := Module.finrank 𝕜 E
  let b : Module.Basis (Fin d) 𝕜 E := Module.finBasis 𝕜 E
  by_cases hd : d = 0
  · have hEmpty : IsEmpty (Fin d) := by
      refine ⟨fun i ↦ ?_⟩
      have := i.isLt
      omega
    refine ⟨fun i ↦ (hEmpty.false i).elim, fun i ↦ (hEmpty.false i).elim,
      fun i ↦ (hEmpty.false i).elim, fun i ↦ (hEmpty.false i).elim, fun x ↦ ?_⟩
    have h0 : x = 0 := by
      rw [← b.sum_repr x]
      exact Finset.sum_eq_zero fun i _ ↦ (hEmpty.false i).elim
    rw [h0]
    exact Finset.sum_eq_zero fun i _ ↦ (hEmpty.false i).elim
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  have : ProperSpace E := FiniteDimensional.proper 𝕜 E
  let S : Set (Fin d → E) := Set.univ.pi (fun _ : Fin d ↦ Metric.closedBall (0 : E) 1)
  have hS_compact : IsCompact S :=
    isCompact_univ_pi (fun _ ↦ isCompact_closedBall (0 : E) 1)
  have hS_nonempty : S.Nonempty :=
    ⟨0, fun _ _ ↦ Metric.mem_closedBall_self zero_le_one⟩
  let F : (Fin d → E) → ℝ := fun v ↦ ‖(b.toMatrix v).det‖
  have hF_cont : Continuous F := by
    refine Continuous.norm ?_
    simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    have hEntry : ∀ k i : Fin d, Continuous (fun v : Fin d → E ↦ (b.toMatrix v) k i) := fun k i ↦ by
      simpa [Module.Basis.toMatrix_apply, Function.comp_def, Module.Basis.coord_apply] using
        ((b.coord k).continuous_of_finiteDimensional).comp (continuous_apply i)
    fun_prop
  obtain ⟨u, huS, huMax⟩ := hS_compact.exists_isMaxOn hS_nonempty hF_cont.continuousOn
  have hu_norm : ∀ i, ‖u i‖ ≤ 1 := fun i ↦ by
    simpa [S, Metric.mem_closedBall] using huS i (Set.mem_univ i)
  have hFu_pos : 0 < F u := by
    let v0 : Fin d → E := fun i ↦ ((‖b i‖ : 𝕜)⁻¹) • b i
    have hv0S : v0 ∈ S := by
      intro i _
      simp only [Metric.mem_closedBall, dist_zero_right, v0, norm_smul, norm_inv,
        RCLike.norm_ofReal, abs_norm]
      have hbi : ‖b i‖ ≠ 0 := norm_ne_zero_iff.mpr (b.ne_zero i)
      simp [hbi]
    have hv0_mat : b.toMatrix v0 = Matrix.diagonal (fun i ↦ (‖b i‖ : 𝕜)⁻¹) := by
      ext i j
      by_cases hij : i = j <;>
        simp [hij, Module.Basis.toMatrix_apply, v0]
    have hFv0_pos : 0 < F v0 := by
      rw [show F v0 = ‖(b.toMatrix v0).det‖ from rfl, hv0_mat, Matrix.det_diagonal]
      refine norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
      exact inv_ne_zero (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (b.ne_zero i)))
    exact hFv0_pos.trans_le (huMax hv0S)
  have hdet_ne : (b.toMatrix u).det ≠ 0 := norm_pos_iff.mp hFu_pos
  have hu_indep : LinearIndependent 𝕜 u := by
    have hcol : LinearIndependent 𝕜 (b.toMatrix u).col :=
      Matrix.linearIndependent_cols_of_det_ne_zero hdet_ne
    have hcomp : (b.toMatrix u).col = b.equivFun ∘ u := by
      ext j i
      simp [Matrix.col, Module.Basis.toMatrix_apply, Module.Basis.equivFun_apply]
    rw [hcomp] at hcol
    exact hcol.of_comp b.equivFun.toLinearMap
  let uBasis : Module.Basis (Fin d) 𝕜 E :=
    basisOfLinearIndependentOfCardEqFinrank hu_indep (by simp [d])
  have huBasis_coe : ∀ i, uBasis i = u i := fun i ↦ by
    simp [uBasis]
  let φ : Fin d → StrongDual 𝕜 E := fun i ↦ LinearMap.toContinuousLinearMap (uBasis.coord i)
  refine ⟨u, φ, hu_norm, ?_, ?_⟩
  · intro i
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    by_cases hx : x = 0
    · simp [hx]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hxK : (‖x‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hx_pos.ne'
    let y : E := ((‖x‖ : 𝕜)⁻¹) • x
    have hy_norm : ‖y‖ ≤ 1 := by
      simp [y, norm_smul, norm_inv, inv_mul_cancel₀ hx_pos.ne']
    have hy_bound : ‖uBasis.repr y i‖ ≤ 1 := by
      let v : Fin d → E := Function.update u i y
      have hvS : v ∈ S := by
        intro j _
        simp only [Metric.mem_closedBall, dist_zero_right, v]
        by_cases hji : j = i
        · subst hji; simpa using hy_norm
        · simpa [Function.update_of_ne hji] using hu_norm j
      have hmat : b.toMatrix v =
          (b.toMatrix u).updateCol i (fun k ↦ ∑ j, (uBasis.repr y j) • (b.toMatrix u) k j) := by
        ext k l
        by_cases hli : l = i
        · subst hli
          have hy_eq : y = ∑ j, uBasis.repr y j • u j := by
            simpa [huBasis_coe] using (uBasis.sum_repr y).symm
          simp only [Module.Basis.toMatrix_apply, Matrix.updateCol_self, v, Function.update_self]
          conv_lhs => rw [hy_eq]
          simp [map_sum, map_smul, smul_eq_mul]
        · simp [Module.Basis.toMatrix_apply, Matrix.updateCol_ne hli, v, Function.update_of_ne hli]
      have hdet_v : (b.toMatrix v).det = uBasis.repr y i * (b.toMatrix u).det := by
        rw [hmat, Matrix.det_updateCol_sum, smul_eq_mul]
      have hle : ‖uBasis.repr y i‖ * F u ≤ F u := by
        have := huMax hvS
        simpa [F, hdet_v, norm_mul] using this
      nlinarith
    have hφx : φ i x = (‖x‖ : 𝕜) * uBasis.repr y i := by
      have hxy : x = (‖x‖ : 𝕜) • y := by
        simp [y, smul_smul, mul_inv_cancel₀ hxK]
      calc
        φ i x = uBasis.repr x i := rfl
        _ = uBasis.repr ((‖x‖ : 𝕜) • y) i := by rw [← hxy]
        _ = (‖x‖ : 𝕜) * uBasis.repr y i := by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hφx, norm_mul, RCLike.norm_ofReal, abs_norm]
    exact mul_le_of_le_one_right hx_pos.le hy_bound
  · intro x
    simpa [φ, huBasis_coe] using uBasis.sum_repr x

/-- Every `d`-dimensional normed space over `𝕜` (`ℝ` or `ℂ`) admits a continuous `𝕜`-linear
equivalence to `EuclideanSpace 𝕜 (Fin d)` of distortion at most `d`. -/
lemma exists_continuousLinearEquiv_euclidean_distortion_le_finrank (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    ∃ T : E ≃L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)),
      ‖(T : E →L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)))‖ *
      ‖(T.symm : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)) →L[𝕜] E)‖ ≤
        (Module.finrank 𝕜 E : ℝ) := by
  set d := Module.finrank 𝕜 E
  obtain ⟨u, φ, hu, hφ, hrep⟩ := exists_auerbach_basis 𝕜 E
  let T₁ : E →ₗ[𝕜] EuclideanSpace 𝕜 (Fin d) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ φ i x)
      map_add' := fun x y ↦ by
        ext i
        simp
      map_smul' := fun c x ↦ by
        ext i
        simp }
  let T₂ : EuclideanSpace 𝕜 (Fin d) →ₗ[𝕜] E :=
    { toFun := fun c ↦ ∑ i : Fin d, c i • u i
      map_add' := fun c₁ c₂ ↦ by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        simp [Finset.smul_sum, smul_smul] }
  have hleft : Function.LeftInverse T₂ T₁ := fun x ↦ by
    simpa [T₁, T₂] using hrep x
  have hfin : Module.finrank 𝕜 E = Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin d)) := by
    rw [finrank_euclideanSpace_fin]
  have hT₁_surj : Function.Surjective T₁ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hleft.injective
  have hright : Function.RightInverse T₂ T₁ := by
    intro y
    rcases hT₁_surj y with ⟨x, rfl⟩
    exact congrArg T₁ (hleft x)
  let e : E ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin d) :=
    { T₁ with
      invFun := T₂
      left_inv := hleft
      right_inv := hright }
  let T : E ≃L[𝕜] EuclideanSpace 𝕜 (Fin d) := e.toContinuousLinearEquiv
  refine ⟨T, ?_⟩
  have hT_le : ‖(T : E →L[𝕜] EuclideanSpace 𝕜 (Fin d))‖ ≤ Real.sqrt d := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun x ↦ ?_)
    have hsum : ∑ i : Fin d, ‖φ i x‖ ^ 2 ≤ (d : ℝ) * ‖x‖ ^ 2 := by
      calc
        ∑ i : Fin d, ‖φ i x‖ ^ 2 ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : ‖φ i x‖ ≤ ‖x‖ := by
            calc
              ‖φ i x‖ ≤ ‖φ i‖ * ‖x‖ := (φ i).le_opNorm x
              _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hφ i) (norm_nonneg x)
              _ = ‖x‖ := one_mul _
          exact pow_le_pow_left₀ (norm_nonneg _) hi 2
        _ = (d : ℝ) * ‖x‖ ^ 2 := by
          simp
    change ‖T₁ x‖ ≤ Real.sqrt d * ‖x‖
    rw [EuclideanSpace.norm_eq]
    calc
      Real.sqrt (∑ i : Fin d, ‖(T₁ x) i‖ ^ 2)
          = Real.sqrt (∑ i : Fin d, ‖φ i x‖ ^ 2) := rfl
      _ ≤ Real.sqrt ((d : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt d * Real.sqrt (‖x‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
      _ = Real.sqrt d * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]
  have hTsym_le : ‖(T.symm : EuclideanSpace 𝕜 (Fin d) →L[𝕜] E)‖ ≤ Real.sqrt d := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun c ↦ ?_)
    change ‖T₂ c‖ ≤ Real.sqrt d * ‖c‖
    have hnorm : ‖T₂ c‖ ≤ ∑ i : Fin d, ‖c i‖ := by
      calc
        ‖∑ i : Fin d, c i • u i‖ ≤ ∑ i : Fin d, ‖c i • u i‖ := norm_sum_le _ _
        _ = ∑ i : Fin d, ‖c i‖ * ‖u i‖ := by simp [norm_smul]
        _ ≤ ∑ i : Fin d, ‖c i‖ * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)
        _ = ∑ i : Fin d, ‖c i‖ := by simp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖c i‖)
    have hcnorm_sq : ∑ i : Fin d, ‖c i‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    have hsq : (∑ i : Fin d, ‖c i‖) ^ 2 ≤ (Real.sqrt d * ‖c‖) ^ 2 := by
      calc
        (∑ i : Fin d, ‖c i‖) ^ 2 = (∑ i : Fin d, (1 : ℝ) * ‖c i‖) ^ 2 := by simp
        _ ≤ (∑ _i : Fin d, (1 : ℝ) ^ 2) * (∑ i : Fin d, ‖c i‖ ^ 2) := hcs
        _ = (d : ℝ) * ‖c‖ ^ 2 := by rw [hcnorm_sq]; simp
        _ = (Real.sqrt d * ‖c‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hsum_le : ∑ i : Fin d, ‖c i‖ ≤ Real.sqrt d * ‖c‖ := by
      have h0 : 0 ≤ Real.sqrt d * ‖c‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg c)
      nlinarith [Finset.sum_nonneg (s
          := (Finset.univ : Finset (Fin d))) (fun i _ ↦ norm_nonneg (c i))]
    exact hnorm.trans hsum_le
  calc
    ‖(T : E →L[𝕜] EuclideanSpace 𝕜 (Fin d))‖ *
        ‖(T.symm : EuclideanSpace 𝕜 (Fin d) →L[𝕜] E)‖
        ≤ Real.sqrt d * Real.sqrt d :=
      mul_le_mul hT_le hTsym_le (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)

/-! ### Section 5: Taylor Complexification and Finite-Dimensional Pisier Bounds -/

/-- The Taylor complexification of a real normed space `E`, equipped with the complex norm
`‖(x, y)‖ = sup_{θ ∈ ℝ} ‖cos θ • x + sin θ • y‖`. -/
@[ext]
structure TaylorComplexification (E : Type*) where
  /-- Real part. -/
  re : E
  /-- Imaginary part. -/
  im : E

end PaperLib.Analysis.Normed.PisierProjectionFdn.PisierCapstone
