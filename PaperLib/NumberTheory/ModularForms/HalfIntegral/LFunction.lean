module

public import PaperLib.NumberTheory.ModularForms.HalfIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.NumberTheory.LSeries.Basic
public import TauCeti.Analysis.Complex.FiniteOrder

import PaperLib.NumberTheory.LSeries.CriticalLineZeros.Basic
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.ModularForms.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.NumberTheory.LSeries.MellinGrowth

/-!
# Fricke Slash Operator and Completed $L$-Functions for Half-Integral Weight Cusp Forms

Analytic theory of the Fricke slash operator $W_{4N}$ and Hecke's completed and uncompleted
$L$-functions $\Lambda(s, f)$ and $L(s, f)$ for $f \in S_{k+1/2}(\Gamma_0(4N))$ ($N \ge 1$).

## Main declarations
- `PaperLib.HalfIntegralModular.frickeInv`, `PaperLib.HalfIntegralModular.frickeSlash`: Fricke
  involution and slash operator $f \mid W_{4N}$, holomorphy, involution, `1`-periodicity, Petersson
  and decay bounds.
- `PaperLib.HalfIntegralModular.halfIntegralCompletedL`,
  `PaperLib.HalfIntegralModular.frickeCompletedL`, `PaperLib.HalfIntegralModular.halfIntegralL`:
  completed and uncompleted $L$-functions, entire continuation, finite order, Hecke functional
  equation, Dirichlet series, nonvanishing, and convexity bounds.
-/

public section

open Asymptotics Complex Filter MeasureTheory Matrix Matrix.SpecialLinearGroup Set Topology
open UpperHalfPlane hiding I
open scoped Interval Manifold MatrixGroups ModularForm Pointwise Real

namespace PaperLib.HalfIntegralModular

/-! ### 1. Principal-branch fractional power helpers and the Fricke slash operator -/

private lemma pos_of_one_le {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < n := Nat.cast_pos.mpr hn

private lemma mul_cpow_of_re_pos {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) (s : ℂ) :
    (u * v) ^ s = u ^ s * v ^ s := by
  have hu0 := Complex.ne_zero_of_re_pos hu; have hv0 := Complex.ne_zero_of_re_pos hv
  have hau := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu))
  have hav := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv))
  have hlog : Complex.log (u * v) = Complex.log u + Complex.log v := Complex.ext
    (by simp [Complex.log_re, Real.log_mul (norm_ne_zero_iff.mpr hu0) (norm_ne_zero_iff.mpr hv0)])
    (by simp [Complex.log_im, Complex.arg_mul hu0 hv0 ⟨by linarith, by linarith⟩])
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hu0 hv0), Complex.cpow_def_of_ne_zero hu0,
    Complex.cpow_def_of_ne_zero hv0, hlog, add_mul, Complex.exp_add]

private lemma arg_pos_of_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < w.arg :=
  lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hw.le) fun e ↦ by
    have := Complex.arg_eq_zero_iff.mp e.symm; linarith

private lemma neg_I_mul_cpow_neg_add_half {w : ℂ} (hw : 0 < w.im) (k : ℕ) :
    (-I * w) ^ (-(k : ℂ) - 1 / 2) = I ^ ((k : ℂ) + 1 / 2) * w ^ (-(k : ℂ) - 1 / 2) := by
  have hw0 : w ≠ 0 := fun e ↦ by simp [e] at hw
  have hIw0 : -I * w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw0
  have harg : (-I).arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_neg_I]; exact ⟨by linarith [arg_pos_of_im_pos hw, Real.pi_pos],
      by linarith [Complex.arg_le_pi w, Real.pi_pos]⟩
  have hlog : Complex.log (-I * w) = Complex.log w - Complex.log I := Complex.ext
    (by simp [Complex.log_re])
    (by rw [Complex.log_im, Complex.sub_im, Complex.log_im, Complex.log_im,
          Complex.arg_mul (neg_ne_zero.mpr I_ne_zero) hw0 harg, Complex.arg_neg_I, Complex.arg_I]
        ring)
  rw [Complex.cpow_def_of_ne_zero hIw0, Complex.cpow_def_of_ne_zero I_ne_zero,
    Complex.cpow_def_of_ne_zero hw0, ← Complex.exp_add, hlog]; congr 1; ring

private lemma norm_cpow_im_zero {w s : ℂ} (hw : w ≠ 0) (hs : s.im = 0) : ‖w ^ s‖ = ‖w‖ ^ s.re := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp]
  simp [Complex.mul_re, Complex.log_re, hs, Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

lemma sl_denom_and_smul {M : SL(2, ℤ)} {z : ℍ} {t : ℂ}
    (hc : (M 1 0 : ℂ) ≠ 0) (ht : t ≠ 0) (hz : (z : ℂ) = (-(M 1 1 : ℂ) + t) / (M 1 0 : ℂ)) :
    UpperHalfPlane.denom M z = t ∧ ((M • z : ℍ) : ℂ) = ((M 0 0 : ℂ) - 1 / t) / (M 1 0 : ℂ) := by
  have hdet : (M 0 0 : ℂ) * (M 1 1 : ℂ) - (M 0 1 : ℂ) * (M 1 0 : ℂ) = 1 := by
    have h := congrArg (Int.cast : ℤ → ℂ) M.det_coe; rw [Matrix.det_fin_two] at h; push_cast at h
    exact h
  have hden : (M 1 0 : ℂ) * (z : ℂ) + (M 1 1 : ℂ) = t := by rw [hz]; field_simp [hc]; ring
  refine ⟨(ModularGroup.denom_apply M z).trans hden, ?_⟩
  have hcast (m : ℤ) : (algebraMap ℤ ℝ m : ℂ) = (m : ℂ) := by simp
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, hcast, hcast, hcast, hcast, hden, hz]
  field_simp [hc, ht]; linear_combination -hdet

private lemma inv_neg_four_mul_im {N : ℕ} (hN : 1 ≤ N) (z : ℍ) :
    (-1 / (4 * (N : ℂ) * (z : ℂ))).im = z.im / (4 * (N : ℝ) * ‖(z : ℂ)‖ ^ 2) := by
  have h4N : (0 : ℝ) < 4 * (N : ℝ) := mul_pos (by positivity) (pos_of_one_le hN)
  have him : (4 * (N : ℂ) * (z : ℂ)).im = 4 * (N : ℝ) * z.im := by simp [Complex.mul_im]
  have hnm : ‖4 * (N : ℂ) * (z : ℂ)‖ = 4 * (N : ℝ) * ‖(z : ℂ)‖ := by
    rw [norm_mul, show (4 * (N : ℂ)) = ((4 * (N : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg h4N.le]
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq, him, hnm,
    mul_pow]; field_simp [h4N.ne']

lemma frickeInv_im_pos {N : ℕ} (hN : 1 ≤ N) (z : ℍ) : 0 < (-1 / (4 * (N : ℂ) * (z : ℂ))).im := by
  rw [inv_neg_four_mul_im hN z]
  exact div_pos z.im_pos (mul_pos (mul_pos (by positivity) (pos_of_one_le hN))
    (sq_pos_of_pos (norm_pos_iff.mpr z.ne_zero)))

/-- The Fricke involution $z \mapsto -1 / (4 N z)$ on $\mathbb{H}$ for $N \ge 1$. -/
@[expose] noncomputable def frickeInv (N : ℕ) (hN : 1 ≤ N) (z : ℍ) : ℍ :=
  ⟨-1 / (4 * (N : ℂ) * (z : ℂ)), frickeInv_im_pos hN z⟩

lemma frickeInv_def (N : ℕ) (hN : 1 ≤ N) (z : ℍ) :
    frickeInv N hN z = ⟨-1 / (4 * (N : ℂ) * (z : ℂ)), frickeInv_im_pos hN z⟩ := rfl

@[simp, grind =] lemma coe_frickeInv (N : ℕ) (hN : 1 ≤ N) (z : ℍ) :
    ((frickeInv N hN z : ℍ) : ℂ) = -1 / (4 * (N : ℂ) * (z : ℂ)) := rfl

@[simp, grind =] lemma frickeInv_im (N : ℕ) (hN : 1 ≤ N) (z : ℍ) :
    (frickeInv N hN z).im = z.im / (4 * (N : ℝ) * ‖(z : ℂ)‖ ^ 2) := inv_neg_four_mul_im hN z

@[simp, grind =] lemma frickeInv_frickeInv (N : ℕ) (hN : 1 ≤ N) (z : ℍ) :
    frickeInv N hN (frickeInv N hN z) = z := by
  ext; simp only [coe_frickeInv]; field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), z.ne_zero]

/-- Weight-$(k + 1/2)$ Fricke slash operator $(f \mid W_{4N})(z)$ on $\mathbb{H}$ ($N \ge 1$). -/
@[expose] noncomputable def frickeSlash (N k : ℕ) (hN : 1 ≤ N) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4) * (-I * (z : ℂ)) ^ (-(k : ℂ) - 1 / 2) *
    f (frickeInv N hN z)

lemma frickeSlash_def (N k : ℕ) (hN : 1 ≤ N) (f : ℍ → ℂ) (z : ℍ) :
    frickeSlash N k hN f z = (4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4) *
      (-I * (z : ℂ)) ^ (-(k : ℂ) - 1 / 2) * f (frickeInv N hN z) := rfl

/-- Principal-branch rewrite of `frickeSlash` separating $i^{k+1/2}$ and $z^{-k-1/2}$. -/
lemma frickeSlash_eq_I_cpow (N k : ℕ) (hN : 1 ≤ N) (f : ℍ → ℂ) (z : ℍ) :
    frickeSlash N k hN f z = I ^ ((k : ℂ) + 1 / 2) * (4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4) *
      (z : ℂ) ^ (-(k : ℂ) - 1 / 2) * f (frickeInv N hN z) := by
  rw [frickeSlash_def, neg_I_mul_cpow_neg_add_half z.im_pos k]; ring

@[simp, grind =] lemma frickeSlash_zero (N k : ℕ) (hN : 1 ≤ N) :
    frickeSlash N k hN (0 : ℍ → ℂ) = 0 := by ext z; simp [frickeSlash_def]

@[simp, grind =] lemma frickeSlash_add (N k : ℕ) (hN : 1 ≤ N) (f g : ℍ → ℂ) :
    frickeSlash N k hN (f + g) = frickeSlash N k hN f + frickeSlash N k hN g := by
  ext z; simp [frickeSlash_def, mul_add]

@[simp, grind =] lemma frickeSlash_neg (N k : ℕ) (hN : 1 ≤ N) (f : ℍ → ℂ) :
    frickeSlash N k hN (-f) = -frickeSlash N k hN f := by ext z; simp [frickeSlash_def]

@[simp, grind =] lemma frickeSlash_sub (N k : ℕ) (hN : 1 ≤ N) (f g : ℍ → ℂ) :
    frickeSlash N k hN (f - g) = frickeSlash N k hN f - frickeSlash N k hN g := by
  ext z; simp [frickeSlash_def, mul_sub]

@[simp, grind =] lemma frickeSlash_smul (N k : ℕ) (hN : 1 ≤ N) (c : ℂ) (f : ℍ → ℂ) :
    frickeSlash N k hN (c • f) = c • frickeSlash N k hN f := by
  ext z; simp [frickeSlash_def, mul_left_comm, mul_assoc]

/-- The Fricke slash operator preserves holomorphy (`MDiff`) on $\mathbb{H}$. -/
theorem mdiff_frickeSlash {N k : ℕ} (hN : 1 ≤ N) {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (frickeSlash N k hN f) := by
  intro z; rw [UpperHalfPlane.mdifferentiableAt_iff]
  have h4N : (4 * (N : ℂ)) ≠ 0 := by exact_mod_cast (show (4 * N : ℕ) ≠ 0 by omega)
  have hmem : -I * (z : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using z.im_pos)
  let invMap : ℂ → ℂ := fun w ↦ -1 / (4 * (N : ℂ) * w)
  have hinv : DifferentiableAt ℂ invMap (z : ℂ) := by
    dsimp [invMap]; fun_prop (disch := exact mul_ne_zero h4N z.ne_zero)
  have hf_at := UpperHalfPlane.mdifferentiableAt_iff.mp (hf (frickeInv N hN z))
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4) *
      (-I * w) ^ (-(k : ℂ) - 1 / 2)) (z : ℂ) := (differentiableAt_const _).mul
    (((differentiableAt_const _).mul differentiableAt_id).cpow (differentiableAt_const _) hmem)
  refine (h1.mul (hf_at.comp (z : ℂ) hinv)).congr_of_eventuallyEq ?_
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos,
    hinv.continuousAt.preimage_mem_nhds
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (frickeInv N hN z).im_pos)] with w hw hwi
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw, frickeSlash_def]
  congr 2; rw [UpperHalfPlane.ofComplex_apply_of_im_pos hwi]; rfl

/-- **Involution property** of `frickeSlash`: $(f \mid W_{4N}) \mid W_{4N} = f$ on $\mathbb{H}$. -/
@[simp, grind =] theorem frickeSlash_frickeSlash (N k : ℕ) (hN : 1 ≤ N) (f : ℍ → ℂ) (z : ℍ) :
    frickeSlash N k hN (frickeSlash N k hN f) z = f z := by
  let w : ℍ := frickeInv N hN z
  have hu_re : 0 < (-I * (z : ℂ)).re := by simpa using z.im_pos
  have hv_re : 0 < (-I * (w : ℂ)).re := by simpa using w.im_pos
  have h4N_pos : (0 : ℝ) < 4 * (N : ℝ) := mul_pos (by positivity) (pos_of_one_le hN)
  have h4N_ne : (4 * (N : ℂ)) ≠ 0 := by exact_mod_cast (show (4 * N : ℕ) ≠ 0 by omega)
  have huv : (-I * (z : ℂ)) * (-I * (w : ℂ)) = ((4 * (N : ℝ))⁻¹ : ℝ) := by
    simp only [w, coe_frickeInv, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
    rw [show (-I * (z : ℂ)) * (-I * (-1 / (4 * (N : ℂ) * (z : ℂ)))) =
      (-I * -I) * ((z : ℂ) * (-1 / (4 * (N : ℂ) * (z : ℂ)))) by ring,
      show (-I : ℂ) * -I = -1 by simp]; field_simp [h4N_ne, z.ne_zero]
  have hprod : (4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4) * (-I * (z : ℂ)) ^ (-(k : ℂ) - 1 / 2) *
      ((4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4) * (-I * (w : ℂ)) ^ (-(k : ℂ) - 1 / 2)) = 1 := by
    rw [show (4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4) * (-I * (z : ℂ)) ^ (-(k : ℂ) - 1 / 2) *
        ((4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4) * (-I * (w : ℂ)) ^ (-(k : ℂ) - 1 / 2)) =
      (4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4) * (4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4) *
        ((-I * (z : ℂ)) ^ (-(k : ℂ) - 1 / 2) * (-I * (w : ℂ)) ^ (-(k : ℂ) - 1 / 2)) by ring,
      ← mul_cpow_of_re_pos hu_re hv_re, huv,
      show (4 * (N : ℂ)) = ((4 * (N : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      show (-(k : ℂ) / 2 - 1 / 4) = ((-(k : ℝ) / 2 - 1 / 4 : ℝ) : ℂ) by push_cast; rfl,
      show (-(k : ℂ) - 1 / 2) = ((-(k : ℝ) - 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow h4N_pos.le, ← Complex.ofReal_cpow (inv_nonneg.mpr h4N_pos.le),
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.inv_rpow h4N_pos.le,
      ← Real.rpow_neg h4N_pos.le, ← Real.rpow_add h4N_pos, ← Real.rpow_add h4N_pos,
      show -(k : ℝ) / 2 - 1 / 4 + (-(k : ℝ) / 2 - 1 / 4) + -(-(k : ℝ) - 1 / 2) = 0 by ring,
      Real.rpow_zero, Complex.ofReal_one]
  change (4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4) * (-I * (z : ℂ)) ^ (-(k : ℂ) - 1 / 2) *
    ((4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4) * (-I * (w : ℂ)) ^ (-(k : ℂ) - 1 / 2) *
      f (frickeInv N hN w)) = f z
  rw [← mul_assoc, hprod, one_mul]; simp [w]

lemma im_I_mul_div_sqrt_pos {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : 0 < y) :
    0 < (I * ((y : ℂ) / (Real.sqrt (4 * (N : ℝ)) : ℂ))).im := by
  have hs : 0 < Real.sqrt (4 * (N : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (pos_of_one_le hN))
  rw [← Complex.ofReal_div]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    one_mul, zero_mul, zero_add]; exact div_pos hy hs

/-- Evaluation of `frickeSlash` along $z = i y / \sqrt{4N}$ ($y > 0$). -/
theorem frickeSlash_imag_axis {N k : ℕ} (hN : 1 ≤ N) (f : ℍ → ℂ) {y : ℝ} (hy : 0 < y) :
    frickeSlash N k hN f
        ⟨I * ((y : ℂ) / (Real.sqrt (4 * (N : ℝ)) : ℂ)), im_I_mul_div_sqrt_pos hN hy⟩ =
      (y : ℂ) ^ (-(k : ℂ) - 1 / 2) * f ⟨I * (((1 / y : ℝ) : ℂ) / (Real.sqrt (4 * (N : ℝ)) : ℂ)),
        im_I_mul_div_sqrt_pos hN (one_div_pos.mpr hy)⟩ := by
  let sN : ℝ := Real.sqrt (4 * (N : ℝ))
  have h4N_pos : (0 : ℝ) < 4 * (N : ℝ) := mul_pos (by positivity) (pos_of_one_le hN)
  have hsN_pos : 0 < sN := Real.sqrt_pos.mpr h4N_pos
  have hsN_sq : sN ^ 2 = 4 * (N : ℝ) := Real.sq_sqrt h4N_pos.le
  let z : ℍ := ⟨I * ((y : ℂ) / (sN : ℂ)), im_I_mul_div_sqrt_pos hN hy⟩
  let w : ℍ := ⟨I * (((1 / y : ℝ) : ℂ) / (sN : ℂ)), im_I_mul_div_sqrt_pos hN (one_div_pos.mpr hy)⟩
  have hinv_eq : frickeInv N hN z = w := by
    ext; simp only [z, w, coe_frickeInv, Complex.ofReal_div, Complex.ofReal_one]
    have h4Nc : (4 * (N : ℂ)) = (sN : ℂ) ^ 2 := by
      simpa [Complex.ofReal_pow] using congrArg (Complex.ofReal : ℝ → ℂ) hsN_sq.symm
    rw [h4Nc]; field_simp [Complex.ofReal_ne_zero.mpr hsN_pos.ne',
      Complex.ofReal_ne_zero.mpr hy.ne', I_ne_zero]; simp [sq]
  have hIw : -I * (z : ℂ) = ((y / sN : ℝ) : ℂ) := by
    simp only [z, Complex.ofReal_div]
    rw [show -I * (I * ((y : ℂ) / (sN : ℂ))) = (-I * I) * ((y : ℂ) / (sN : ℂ)) by ring]; simp
  change frickeSlash N k hN f z = (y : ℂ) ^ (-(k : ℂ) - 1 / 2) * f w
  rw [frickeSlash_def, hinv_eq, hIw,
    show (4 * (N : ℂ)) = ((4 * (N : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    show (-(k : ℂ) / 2 - 1 / 4) = ((-(k : ℝ) / 2 - 1 / 4 : ℝ) : ℂ) by push_cast; rfl,
    show (-(k : ℂ) - 1 / 2) = ((-(k : ℝ) - 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow h4N_pos.le, ← Complex.ofReal_cpow (div_nonneg hy.le hsN_pos.le),
    ← Complex.ofReal_cpow hy.le, ← Complex.ofReal_mul]; congr 2
  rw [Real.div_rpow hy.le hsN_pos.le, ← hsN_sq, ← Real.rpow_natCast sN 2,
    ← Real.rpow_mul hsN_pos.le,
    show ((2 : ℕ) : ℝ) * (-(k : ℝ) / 2 - 1 / 4) = -(k : ℝ) - 1 / 2 by push_cast; ring]
  field_simp [(Real.rpow_pos_of_pos hsN_pos _).ne']

lemma frickeSlash_ofComplex_I_mul {N k : ℕ} (hN : 1 ≤ N) (f : ℍ → ℂ) {y : ℝ} (hy : 0 < y) :
    frickeSlash N k hN f
        (UpperHalfPlane.ofComplex (I * ((y : ℂ) / (Real.sqrt (4 * (N : ℝ)) : ℂ)))) =
      ((y ^ (-((k : ℝ) + 1 / 2)) : ℝ) : ℂ) *
        f (UpperHalfPlane.ofComplex (I * (((1 / y : ℝ) : ℂ) / (Real.sqrt (4 * (N : ℝ)) : ℂ)))) := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (im_I_mul_div_sqrt_pos hN hy),
    UpperHalfPlane.ofComplex_apply_of_im_pos (im_I_mul_div_sqrt_pos hN (one_div_pos.mpr hy)),
    frickeSlash_imag_axis hN f hy, Complex.ofReal_cpow hy.le]; congr 2; push_cast; ring

namespace HalfIntegralCuspForm
private lemma cpow_half_div_of_im_pos {w₁ w₂ : ℂ} (h₁ : 0 < w₁.im) (h₂ : 0 < w₂.im) :
    (w₁ / w₂) ^ (1 / 2 : ℂ) = w₁ ^ (1 / 2 : ℂ) / w₂ ^ (1 / 2 : ℂ) := by
  have hw₁ : w₁ ≠ 0 := fun e ↦ by simp [e] at h₁
  have hw₂ : w₂ ≠ 0 := fun e ↦ by simp [e] at h₂
  have hsq : (w₁ ^ (1 / 2 : ℂ) / w₂ ^ (1 / 2 : ℂ)) ^ 2 = w₁ / w₂ := by
    rw [div_pow, sq, ← Complex.cpow_add _ _ hw₁, sq, ← Complex.cpow_add _ _ hw₂]; norm_num
  have hre : 0 < (w₁ ^ (1 / 2 : ℂ) / w₂ ^ (1 / 2 : ℂ)).re := by
    rw [Complex.cpow_def_of_ne_zero hw₁, Complex.cpow_def_of_ne_zero hw₂, ← Complex.exp_sub,
      ← sub_mul, Complex.exp_re, show ((Complex.log w₁ - Complex.log w₂) * (1 / 2 : ℂ)).im =
        (w₁.arg - w₂.arg) / 2 by simp [Complex.log_im]; ring]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [arg_pos_of_im_pos h₁, Complex.arg_lt_pi_iff.mpr (Or.inr h₂.ne')],
       by linarith [Complex.arg_lt_pi_iff.mpr (Or.inr h₁.ne'), arg_pos_of_im_pos h₂]⟩)
  rw [← hsq, one_div]; exact Complex.sq_cpow_two_inv (by rwa [← one_div])

/-- For any $f \in S_{k+1/2}(\Gamma_0(4N))$ ($N \ge 1$), $f \mid W_{4N}$ is `1`-periodic. -/
theorem frickeSlash_periodic_one {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k) (z : ℍ) :
    frickeSlash N k hN f ((1 : ℝ) +ᵥ z) = frickeSlash N k hN f z := by
  let γ : SL(2, ℤ) := ⟨Matrix.of ![![1, 0], ![-(4 * (N : ℤ)), 1] ], by simp [Matrix.det_fin_two]⟩
  have hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * N) := by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨-1, by simp [γ]⟩
  let w : ℍ := frickeInv N hN z; let z1 : ℍ := (1 : ℝ) +ᵥ z
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz1_coe : (z1 : ℂ) = (z : ℂ) + 1 := by simp [z1, UpperHalfPlane.coe_vadd, add_comm]
  obtain ⟨hden, hsmul_c⟩ := sl_denom_and_smul (M := γ) (z := w) (t := (z1 : ℂ) / (z : ℂ))
    (by simp [γ, hN0]) (div_ne_zero z1.ne_zero z.ne_zero) (by
      have h10 : (γ 1 0 : ℂ) = -(4 * (N : ℂ)) := by simp [γ]
      have h11 : (γ 1 1 : ℂ) = 1 := by simp [γ]
      rw [h10, h11, coe_frickeInv, hz1_coe]; field_simp [hN0, z.ne_zero]; ring)
  have hsmul : γ • w = frickeInv N hN z1 := by
    ext; rw [hsmul_c, show (γ 0 0 : ℂ) = 1 by simp [γ],
      show (γ 1 0 : ℂ) = -(4 * (N : ℂ)) by simp [γ], coe_frickeInv, hz1_coe]
    field_simp [hN0, z.ne_zero, hz1_coe ▸ z1.ne_zero]; ring
  have hf_eq : f (frickeInv N hN z1) =
      ((z1 : ℂ) ^ ((k : ℂ) + 1 / 2) / (z : ℂ) ^ ((k : ℂ) + 1 / 2)) * f w := by
    rw [← hsmul, f.slash_eq hγ w, shimuraJ_def, show γ 1 1 = 1 from rfl,
      TauCeti.kroneckerSym_one_right, Int.cast_one, one_mul, shimuraEps_one, inv_one, one_mul, hden,
      cpow_half_div_of_im_pos z1.im_pos z.im_pos, div_pow,
      cpow_half_pow_two_mul_add_one z1.ne_zero k, cpow_half_pow_two_mul_add_one z.ne_zero k]
  have hp1_ne : (z1 : ℂ) ^ ((k : ℂ) + 1 / 2) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
      intro h; have := congrArg Complex.re h; simp at this; linarith)).mpr z1.ne_zero
  have hn (u : ℂ) : u ^ (-(k : ℂ) - 1 / 2) = (u ^ ((k : ℂ) + 1 / 2))⁻¹ := by
    rw [show -(k : ℂ) - 1 / 2 = -((k : ℂ) + 1 / 2) by ring, Complex.cpow_neg]
  have hcancel {A B : ℂ} (hA : A ≠ 0) : A⁻¹ * (A / B) = B⁻¹ := by
    rw [div_eq_mul_inv, inv_mul_cancel_left₀ hA]
  rw [frickeSlash_eq_I_cpow N k hN f z1, frickeSlash_eq_I_cpow N k hN f z, hf_eq, hn, hn,
    show I ^ ((k : ℂ) + 1 / 2) * (4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4) *
        ((z1 : ℂ) ^ ((k : ℂ) + 1 / 2))⁻¹ *
        (((z1 : ℂ) ^ ((k : ℂ) + 1 / 2) / (z : ℂ) ^ ((k : ℂ) + 1 / 2)) * f w) =
      I ^ ((k : ℂ) + 1 / 2) * (4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4) *
        (((z1 : ℂ) ^ ((k : ℂ) + 1 / 2))⁻¹ *
          ((z1 : ℂ) ^ ((k : ℂ) + 1 / 2) / (z : ℂ) ^ ((k : ℂ) + 1 / 2))) * f w by ring,
    hcancel hp1_ne]

private lemma norm_4N_cpow_neg (N k : ℕ) (hN : 1 ≤ N) :
    ‖(4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4)‖ = (4 * (N : ℝ)) ^ (-(k : ℝ) / 2 - 1 / 4) := by
  have h4N_pos : (0 : ℝ) < 4 * (N : ℝ) := mul_pos (by positivity) (pos_of_one_le hN)
  have h4N_ne : (4 * (N : ℂ)) ≠ 0 := by exact_mod_cast (show (4 * N : ℕ) ≠ 0 by omega)
  have hre : (-(k : ℂ) / 2 - 1 / 4).re = -(k : ℝ) / 2 - 1 / 4 := by
    rw [show (-(k : ℂ) / 2 - 1 / 4) = ((-(k : ℝ) / 2 - 1 / 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [norm_cpow_im_zero h4N_ne (by simp), hre,
    show (4 * (N : ℂ)) = ((4 * (N : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg h4N_pos.le]

private lemma norm_neg_I_mul_cpow_neg (z : ℍ) (k : ℕ) :
    ‖(-I * (z : ℂ)) ^ (-(k : ℂ) - 1 / 2)‖ = ‖(z : ℂ)‖ ^ (-(k : ℝ) - 1 / 2) := by
  have hre : (-(k : ℂ) - 1 / 2).re = -(k : ℝ) - 1 / 2 := by
    rw [show (-(k : ℂ) - 1 / 2) = ((-(k : ℝ) - 1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [norm_cpow_im_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) z.ne_zero) (by simp), hre]; simp

/-- **Uniform Petersson bound** for $f \mid W_{4N}$ ($N \ge 1$). -/
theorem exists_frickeSlash_uniform_bound {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k) :
    ∃ C > 0, ∀ z : ℍ, ‖frickeSlash N k hN f z‖ ≤ C / z.im ^ ((k : ℝ) / 2 + 1 / 4) := by
  obtain ⟨A, hA, hbound⟩ := f.exists_uniform_bound hN; refine ⟨A, hA, fun z ↦ ?_⟩
  have h4N_pos : (0 : ℝ) < 4 * (N : ℝ) := mul_pos (by positivity) (pos_of_one_le hN)
  have hz_pos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero
  have hw_bd := hbound (frickeInv N hN z)
  rw [frickeInv_im, Real.div_rpow z.im_pos.le (by positivity),
    Real.mul_rpow h4N_pos.le (sq_nonneg _), ← Real.rpow_natCast ‖(z : ℂ)‖ 2,
    ← Real.rpow_mul hz_pos.le,
    show (2 : ℕ) * ((k : ℝ) / 2 + 1 / 4) = (k : ℝ) + 1 / 2 by push_cast; ring] at hw_bd
  rw [frickeSlash_def, norm_mul, norm_mul, norm_4N_cpow_neg N k hN, norm_neg_I_mul_cpow_neg z k]
  refine (mul_le_mul_of_nonneg_left hw_bd (by positivity)).trans_eq ?_
  rw [show -(k : ℝ) / 2 - 1 / 4 = -((k : ℝ) / 2 + 1 / 4) by ring, Real.rpow_neg h4N_pos.le,
    show -(k : ℝ) - 1 / 2 = -((k : ℝ) + 1 / 2) by ring, Real.rpow_neg hz_pos.le]
  field_simp [(Real.rpow_pos_of_pos h4N_pos _).ne', (Real.rpow_pos_of_pos hz_pos _).ne',
    (Real.rpow_pos_of_pos z.im_pos _).ne']

/-- $f \mid W_{4N}$ vanishes at $i\infty$ (`IsZeroAtImInfty`). -/
theorem frickeSlash_zero_at_imInfty {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k) :
    UpperHalfPlane.IsZeroAtImInfty (frickeSlash N k hN f) := by
  rw [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero]
  have h4N_pos : (0 : ℝ) < 4 * (N : ℝ) := mul_pos (by positivity) (pos_of_one_le hN)
  let scaleMap : ℍ → ℍ := fun z ↦ ⟨4 * (N : ℂ) * (z : ℂ), by
    have him : (4 * (N : ℂ) * (z : ℂ)).im = 4 * (N : ℝ) * z.im := by simp [Complex.mul_im]
    rw [him]; exact mul_pos h4N_pos z.im_pos⟩
  have hscale : Tendsto scaleMap UpperHalfPlane.atImInfty UpperHalfPlane.atImInfty := by
    rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
    have hcomp : (UpperHalfPlane.im ∘ scaleMap) = fun z : ℍ ↦ (4 * (N : ℝ)) * z.im := by
      ext z; change (4 * (N : ℂ) * (z : ℂ)).im = _; simp [Complex.mul_im]
    rw [hcomp]; exact Tendsto.const_mul_atTop h4N_pos tendsto_comap
  have hlim := (((f.zero_at_cusps ModularGroup.S).comp hscale).norm).const_mul
    ((4 * (N : ℝ)) ^ ((k : ℝ) / 2 + 1 / 4))
  rw [norm_zero, mul_zero] at hlim; refine hlim.congr fun z ↦ ?_
  have hz_pos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero
  have hS_smul : ModularGroup.S • scaleMap z = frickeInv N hN z := by
    ext; rw [UpperHalfPlane.modular_S_smul]; simp [scaleMap, coe_frickeInv, neg_div, one_div]
  have hden_S : UpperHalfPlane.denom ModularGroup.S (scaleMap z) = (scaleMap z : ℂ) := by
    rw [ModularGroup.denom_apply, show ModularGroup.S 1 0 = 1 from rfl,
      show ModularGroup.S 1 1 = 0 from rfl]; simp
  have hnm_z' : ‖(scaleMap z : ℂ)‖ = 4 * (N : ℝ) * ‖(z : ℂ)‖ := by
    dsimp [scaleMap]; rw [norm_mul, show (4 * (N : ℂ)) = ((4 * (N : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg h4N_pos.le]
  have hnm_fac : ‖((metaplecticOfSL ModularGroup.S).factor (scaleMap z)) ^ (-(2 * (k : ℤ) + 1))‖ =
      (4 * (N : ℝ)) ^ (-(k : ℝ) - 1 / 2) * ‖(z : ℂ)‖ ^ (-(k : ℝ) - 1 / 2) := by
    rw [norm_zpow, metaplecticOfSL_factor, hden_S,
      norm_cpow_im_zero (scaleMap z).ne_zero (by simp), ← Real.rpow_intCast,
      ← Real.rpow_mul (norm_nonneg _), hnm_z',
      show (1 / 2 : ℂ).re * ((-(2 * (k : ℤ) + 1) : ℤ) : ℝ) = -(k : ℝ) - 1 / 2 by simp; ring,
      Real.mul_rpow h4N_pos.le hz_pos.le]
  have hc_pow : (4 * (N : ℝ)) ^ ((k : ℝ) / 2 + 1 / 4) * (4 * (N : ℝ)) ^ (-(k : ℝ) - 1 / 2) =
      (4 * (N : ℝ)) ^ (-(k : ℝ) / 2 - 1 / 4) := by rw [← Real.rpow_add h4N_pos]; congr 1; ring
  simp only [Function.comp_apply, frickeSlash_def, norm_mul, norm_4N_cpow_neg N k hN,
    norm_neg_I_mul_cpow_neg z k, halfSlash_def, metaplecticOfSL_mat]
  change (4 * (N : ℝ)) ^ ((k : ℝ) / 2 + 1 / 4) * (‖f (ModularGroup.S • scaleMap z)‖ *
    ‖(metaplecticOfSL ModularGroup.S).factor (scaleMap z) ^ (-(2 * (k : ℤ) + 1))‖) = _
  rw [hS_smul, hnm_fac]
  linear_combination ‖f (frickeInv N hN z)‖ * ‖(z : ℂ)‖ ^ (-(k : ℝ) - 1 / 2) * hc_pow

/-- **Exponential decay** of $f \mid W_{4N}$ on $\mathrm{im}\, z \ge 1$. -/
theorem exists_frickeSlash_exp_decay {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k) :
    ∃ C > 0, ∀ z : ℍ, 1 ≤ z.im → ‖frickeSlash N k hN f z‖ ≤ C * Real.exp (-2 * Real.pi * z.im) := by
  obtain ⟨A, hA, hbd⟩ := f.exists_frickeSlash_uniform_bound hN
  obtain ⟨C₁, hC₁_ev⟩ := Asymptotics.isBigO_iff.mp
    ((f.frickeSlash_zero_at_imInfty hN).exp_decay_atImInfty one_pos
      (UpperHalfPlane.periodic_comp_ofComplex (f.frickeSlash_periodic_one hN))
      (mdiff_frickeSlash hN f.holo) (f.frickeSlash_zero_at_imInfty hN).isBoundedAtImInfty)
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hC₁_ev
  obtain ⟨Y₀, hY₀⟩ := hC₁_ev; let Y : ℝ := max Y₀ 1
  let C : ℝ := max (max C₁ 1) (A * Real.exp (2 * Real.pi * Y))
  refine ⟨C, lt_of_lt_of_le zero_lt_one ((le_max_right C₁ 1).trans (le_max_left _ _)),
    fun z hz ↦ ?_⟩
  by_cases hzY : Y ≤ z.im
  · have h1 := hY₀ z.im ((le_max_left Y₀ 1).trans hzY) z rfl
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, div_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_left C₁ 1).trans (le_max_left _ _))
      (Real.exp_pos _).le)
  · push Not at hzY
    have hgz : ‖frickeSlash N k hN f z‖ ≤ A :=
      (hbd z).trans (div_le_self hA.le (Real.one_le_rpow hz (by positivity)))
    have hexp : 1 ≤ Real.exp (2 * Real.pi * Y) * Real.exp (-2 * Real.pi * z.im) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith [Real.pi_pos]
    calc ‖frickeSlash N k hN f z‖
        ≤ A * (Real.exp (2 * Real.pi * Y) * Real.exp (-2 * Real.pi * z.im)) := by
          simpa using mul_le_mul hgz hexp zero_le_one hA.le
      _ ≤ C * Real.exp (-2 * Real.pi * z.im) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
end HalfIntegralCuspForm

/-! ### Shared Mellin, `WeakFEPair`, Dirichlet-series, and convexity infrastructure -/

private lemma im_ray_pos (x : ℝ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    0 < (((x : ℂ) + I * (y : ℂ)) / (a : ℂ)).im := by
  rw [show ((x : ℂ) + I * (y : ℂ)) / (a : ℂ) = ((x / a : ℝ) : ℂ) + I * ((y / a : ℝ) : ℂ) by
    push_cast; ring]; simpa using div_pos hy ha

lemma continuousOn_ray {g : ℍ → ℂ} (hg : MDiff g) (x : ℝ) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun y : ℝ ↦ g (UpperHalfPlane.ofComplex (((x : ℂ) + I * (y : ℂ)) / (a : ℂ))))
      (Set.Ioi 0) := fun y (hy : 0 < y) ↦ by
  let φ : ℝ → ℂ := fun t ↦ ((x : ℂ) + I * (t : ℂ)) / (a : ℂ)
  have hφ : Continuous φ := by
    dsimp [φ]; fun_prop (disch := exact Complex.ofReal_ne_zero.mpr ha.ne')
  have h1 : ContinuousAt UpperHalfPlane.ofComplex (φ y) :=
    (UpperHalfPlane.mdifferentiableAt_ofComplex (im_ray_pos x ha hy)).continuousAt
  exact (ContinuousAt.comp (ContinuousAt.comp hg.continuous.continuousAt h1)
    hφ.continuousAt).continuousWithinAt

lemma exists_ray_exp_bound {g : ℍ → ℂ} {h a : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hg_zero : UpperHalfPlane.IsZeroAtImInfty g)
    (hg_per : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) h) (hg_hol : MDiff g) (x : ℝ) :
    ∃ C > 0, ∀ y : ℝ, 1 ≤ y → ‖g (UpperHalfPlane.ofComplex (((x : ℂ) + I * (y : ℂ)) / (a : ℂ)))‖ ≤
      C * Real.exp (-(2 * Real.pi / (h * a)) * y) := by
  let F : ℝ → ℂ := fun y ↦ g (UpperHalfPlane.ofComplex (((x : ℂ) + I * (y : ℂ)) / (a : ℂ)))
  obtain ⟨C₁, hC₁_ev⟩ := Asymptotics.isBigO_iff.mp
    (hg_zero.exp_decay_atImInfty hh hg_per hg_hol hg_zero.isBoundedAtImInfty)
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hC₁_ev
  obtain ⟨Y₀, hY₀⟩ := hC₁_ev; let Y : ℝ := max 1 (a * max Y₀ 1)
  obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 1 Y)
    (continuous_norm.comp_continuousOn
      ((continuousOn_ray hg_hol x ha).mono fun y hy ↦ zero_lt_one.trans_le hy.1))
  let c : ℝ := 2 * Real.pi / (h * a); let C : ℝ := max (max C₁ 1) (max Mc 0 * Real.exp (c * Y))
  refine ⟨C, lt_of_lt_of_le zero_lt_one ((le_max_right C₁ 1).trans (le_max_left _ _)),
    fun y hy ↦ ?_⟩
  by_cases hyY : Y ≤ y
  · have him_pos := im_ray_pos x ha (zero_lt_one.trans_le hy)
    let z : ℍ := ⟨((x : ℂ) + I * (y : ℂ)) / (a : ℂ), him_pos⟩
    have him_eq : z.im = y / a := by
      change (((x : ℂ) + I * (y : ℂ)) / (a : ℂ)).im = _
      rw [show ((x : ℂ) + I * (y : ℂ)) / (a : ℂ) = ((x / a : ℝ) : ℂ) + I * ((y / a : ℝ) : ℂ) by
        push_cast; ring]; simp
    have hz_ge : Y₀ ≤ z.im := by
      rw [him_eq, le_div_iff₀ ha, mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_max_left Y₀ 1) ha.le).trans
        ((le_max_right 1 _).trans hyY)
    have h1 := hY₀ z.im hz_ge z rfl
    have heq_c : -2 * Real.pi * (y / a) / h = -c * y := by dsimp [c]; field_simp [hh.ne', ha.ne']
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, him_eq, heq_c] at h1
    simpa only [F, z, UpperHalfPlane.ofComplex_apply_of_im_pos him_pos] using h1.trans
      (mul_le_mul_of_nonneg_right ((le_max_left C₁ 1).trans (le_max_left _ _)) (Real.exp_pos _).le)
  · push Not at hyY
    have hFy : ‖F y‖ ≤ max Mc 0 :=
      (le_trans (le_abs_self _) (hMc y ⟨hy, hyY.le⟩)).trans (le_max_left _ _)
    have hexp : 1 ≤ Real.exp (c * Y) * Real.exp (-c * y) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; have hc_pos : 0 < c := by dsimp [c]; positivity
      nlinarith
    calc ‖F y‖ ≤ max Mc 0 * (Real.exp (c * Y) * Real.exp (-c * y)) := by
          simpa using mul_le_mul hFy hexp zero_le_one (le_max_right _ _)
      _ ≤ C * Real.exp (-c * y) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Strong `WeakFEPair ℂ` (`f₀ = g₀ = 0`) associated to exponentially decaying functions. -/
@[expose] noncomputable def mkExpWeakFEPair (f₁ f₂ : ℝ → ℂ) {k₀ : ℝ} {ε₀ : ℂ} {c₁ c₂ : ℝ}
    (hk₀ : 0 < k₀) (hε₀ : ε₀ ≠ 0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf₁_cont : ContinuousOn f₁ (Set.Ioi 0)) (hf₂_cont : ContinuousOn f₂ (Set.Ioi 0))
    (hfeq : ∀ y ∈ Set.Ioi (0 : ℝ), f₁ (1 / y) = (ε₀ * ↑(y ^ k₀)) • f₂ y)
    (hf₁_exp : ∃ C > 0, ∀ y : ℝ, 1 ≤ y → ‖f₁ y‖ ≤ C * Real.exp (-c₁ * y))
    (hf₂_exp : ∃ C > 0, ∀ y : ℝ, 1 ≤ y → ‖f₂ y‖ ≤ C * Real.exp (-c₂ * y)) : WeakFEPair ℂ :=
  { f := f₁, g := f₂, k := k₀, ε := ε₀, f₀ := 0, g₀ := 0
    hf_int := hf₁_cont.locallyIntegrableOn measurableSet_Ioi
    hg_int := hf₂_cont.locallyIntegrableOn measurableSet_Ioi
    hk := hk₀, hε := hε₀, h_feq := hfeq
    hf_top r := by
      obtain ⟨C₁, _, hexp₁⟩ := hf₁_exp; exact (Asymptotics.IsBigO.of_bound C₁ <| by
        filter_upwards [eventually_ge_atTop 1] with y hy
        simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hexp₁ y hy)
        |>.trans (isLittleO_exp_neg_mul_rpow_atTop hc₁ r).isBigO
    hg_top r := by
      obtain ⟨C₂, _, hexp₂⟩ := hf₂_exp; exact (Asymptotics.IsBigO.of_bound C₂ <| by
        filter_upwards [eventually_ge_atTop 1] with y hy
        simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hexp₂ y hy)
        |>.trans (isLittleO_exp_neg_mul_rpow_atTop hc₂ r).isBigO }

/-- Entire continuation, Mellin convergence, finite order, functional equation, and strip bound. -/
theorem weakFEPair_strong_props (P : WeakFEPair ℂ) (hf₀ : P.f₀ = 0) (hg₀ : P.g₀ = 0)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf_exp : ∃ C > 0, ∀ y : ℝ, 1 ≤ y → ‖P.f y‖ ≤ C * Real.exp (-c₁ * y))
    (hg_exp : ∃ C > 0, ∀ y : ℝ, 1 ≤ y → ‖P.g y‖ ≤ C * Real.exp (-c₂ * y)) :
    P.Λ = mellin P.f ∧ P.symm.Λ = mellin P.g ∧ Differentiable ℂ P.Λ ∧
      (∀ s : ℂ, HasMellin P.f s (P.Λ s)) ∧ TauCeti.IsFiniteOrder P.Λ ∧
      (∀ s : ℂ, P.Λ s = P.ε * P.symm.Λ ((P.k : ℂ) - s)) ∧
      (∀ a b : ℝ, ∃ M > 0, ∀ s : ℂ, s.re ∈ Set.Icc a b → ‖P.Λ s‖ ≤ M) := by
  obtain ⟨C₁, hC₁, hexp₁⟩ := hf_exp; obtain ⟨C₂, hC₂, hexp₂⟩ := hg_exp
  have hstrong : IsStrongFEPair P := ⟨hf₀, hg₀⟩
  have hΛ₀ : P.Λ = P.Λ₀ := by ext s; simp [WeakFEPair.Λ, hf₀, hg₀]
  have hb₁ : ∀ u ∈ Set.Ioi (1 : ℝ), ‖P.f u - P.f₀‖ ≤ C₁ * Real.exp (-c₁ * u ^ (1 : ℝ)) :=
    fun u hu ↦ by simpa [hf₀] using hexp₁ u hu.le
  have hb₂ : ∀ u ∈ Set.Ioi (1 : ℝ), ‖P.g u - P.g₀‖ ≤ C₂ * Real.exp (-c₂ * u ^ (1 : ℝ)) :=
    fun u hu ↦ by simpa [hg₀] using hexp₂ u hu.le
  refine ⟨hstrong.Λ_eq, hstrong.symm_Λ_eq, hstrong.differentiable_Λ, fun s ↦ hstrong.hasMellin s,
    hΛ₀ ▸ (P.orderLE_Λ₀_of_norm_sub_le_exp_neg_mul_rpow hC₁.le hc₁ one_pos hC₂.le hc₂
      one_pos hb₁ hb₂).isFiniteOrder,
    fun s ↦ by simpa [sub_sub_cancel] using P.functional_equation ((P.k : ℂ) - s), fun a b ↦ ?_⟩
  let maj₁ : ℝ → ℝ := fun u ↦ C₁ * (u ^ |b| * Real.exp (-c₁ * u ^ (1 : ℝ)) / u)
  let maj₂ : ℝ → ℝ := fun u ↦ C₂ * (u ^ |P.k - a| * Real.exp (-c₂ * u ^ (1 : ℝ)) / u)
  have hi₁ := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_rpow_div (R := |b|) hc₁
    one_pos).const_mul C₁
  have hi₂ := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_rpow_div (R := |P.k - a|) hc₂
    one_pos).const_mul C₂
  have hnn₁ : 0 ≤ ∫ u in Set.Ioi 1, maj₁ u := setIntegral_nonneg measurableSet_Ioi fun u hu ↦ by
    have : 0 < u := zero_lt_one.trans hu; dsimp [maj₁]; positivity
  have hnn₂ : 0 ≤ ∫ u in Set.Ioi 1, maj₂ u := setIntegral_nonneg measurableSet_Ioi fun u hu ↦ by
    have : 0 < u := zero_lt_one.trans hu; dsimp [maj₂]; positivity
  refine ⟨(∫ u in Set.Ioi 1, maj₁ u) + ‖P.ε‖ * (∫ u in Set.Ioi 1, maj₂ u) + 1, by positivity,
    fun s hs ↦ ?_⟩
  have hfmeas := ((P.hf_int.sub (locallyIntegrableOn_const P.f₀)).mono_set
    (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
  have hgmeas := ((P.hg_int.sub (locallyIntegrableOn_const P.g₀)).mono_set
    (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
  rw [hΛ₀, P.Λ₀_eq_integral_add_smul_integral s
    (TauCeti.integrableOn_cpow_smul_of_norm_le_exp_neg_mul_rpow hc₁ one_pos hfmeas hb₁ s)
    (TauCeti.integrableOn_cpow_smul_of_norm_le_exp_neg_mul_rpow hc₂ one_pos hgmeas hb₂ (P.k - s))]
  have hle₁ : ‖∫ u : ℝ in Set.Ioi 1, (u : ℂ) ^ (s - 1) • (P.f u - P.f₀)‖ ≤
      ∫ u in Set.Ioi 1, maj₁ u := norm_integral_le_of_norm_le hi₁ <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re, Complex.one_re,
      Real.rpow_sub hu0, Real.rpow_one]
    exact (mul_le_mul (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hu.le (hs.2.trans (le_abs_self b))) hu0.le)
      (hb₁ u hu) (norm_nonneg _) (by positivity)).trans_eq (by dsimp [maj₁]; ring)
  have hle₂ : ‖∫ u : ℝ in Set.Ioi 1, (u : ℂ) ^ ((P.k - s) - 1) • (P.g u - P.g₀)‖ ≤
      ∫ u in Set.Ioi 1, maj₂ u := norm_integral_le_of_norm_le hi₂ <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re, Complex.one_re,
      Real.rpow_sub hu0, Real.rpow_one]
    have hre : ((P.k : ℂ) - s).re ≤ |P.k - a| := by
      simpa using (sub_le_sub_left hs.1 P.k).trans (le_abs_self _)
    exact (mul_le_mul (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hu.le hre)
      hu0.le) (hb₂ u hu) (norm_nonneg _) (by positivity)).trans_eq (by dsimp [maj₂]; ring)
  exact (norm_add_le _ _).trans
    (by rw [norm_smul]; linarith [mul_le_mul_of_nonneg_left hle₂ (norm_nonneg P.ε)])

lemma differentiable_uncompleted {c₀ : ℝ} (hc₀ : 0 < c₀) {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) :
    Differentiable ℂ (fun s : ℂ ↦ ((c₀ : ℝ) : ℂ) ^ s * (Λ s / Complex.Gamma s)) := by
  refine (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hc₀.ne'))).mul ?_
  rw [show (fun s : ℂ ↦ Λ s / Complex.Gamma s) = fun s ↦ Λ s * (Complex.Gamma s)⁻¹ by
    ext s; rw [div_eq_mul_inv] ]; exact hΛ.mul Complex.differentiable_one_div_Gamma

lemma isFiniteOrder_uncompleted {c₀ : ℝ} (hc₀ : 0 < c₀) {Λ : ℂ → ℂ} (hΛ : TauCeti.IsFiniteOrder Λ) :
    TauCeti.IsFiniteOrder (fun s : ℂ ↦ ((c₀ : ℝ) : ℂ) ^ s * (Λ s / Complex.Gamma s)) := by
  have hc0_ne : ((c₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀.ne'
  have hpow : TauCeti.IsFiniteOrder (fun s : ℂ ↦ ((c₀ : ℝ) : ℂ) ^ s) := by
    rw [show (fun s : ℂ ↦ ((c₀ : ℝ) : ℂ) ^ s) =
      fun s ↦ Complex.exp (Complex.log ((c₀ : ℝ) : ℂ) * s + 0) by
        ext s; simp [Complex.cpow_def_of_ne_zero hc0_ne] ]
    exact TauCeti.isFiniteOrder_cexp.comp_mul_add _ 0
  rw [show (fun s : ℂ ↦ ((c₀ : ℝ) : ℂ) ^ s * (Λ s / Complex.Gamma s)) =
    fun s ↦ (((c₀ : ℝ) : ℂ) ^ s * Λ s) * (Complex.Gamma s)⁻¹ by ext s; rw [div_eq_mul_inv]; ring]
  exact (hpow.mul hΛ).mul
    (TauCeti.orderLE_one_of_norm_le_exp_mul_log Complex.norm_inv_Gamma_le_exp_mul_log).isFiniteOrder

lemma completed_eq_mul_uncompleted {c₀ : ℝ} (hc₀ : 0 < c₀) (Λ : ℂ → ℂ) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) : Λ s = ((c₀ : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
      (((c₀ : ℝ) : ℂ) ^ s * (Λ s / Complex.Gamma s)) := by
  have hcp : ((c₀ : ℝ) : ℂ) ^ (-s) * ((c₀ : ℝ) : ℂ) ^ s = 1 := by
    rw [Complex.cpow_neg, inv_mul_cancel₀ (by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc₀.ne')]
      exact Complex.exp_ne_zero _)]
  calc Λ s = (((c₀ : ℝ) : ℂ) ^ (-s) * ((c₀ : ℝ) : ℂ) ^ s) *
        (Complex.Gamma s * (Λ s / Complex.Gamma s)) := by
        rw [hcp, one_mul, mul_div_cancel₀ _ (Complex.Gamma_ne_zero hs)]
    _ = _ := by ring

private lemma exists_qExpansion_coeff_bound_one {g : ℍ → ℂ} {A e : ℝ} (hA : 0 < A)
    (hg_per : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) 1) (hg_hol : MDiff g)
    (hg_zero : UpperHalfPlane.IsZeroAtImInfty g) (hg_bd : ∀ z : ℍ, ‖g z‖ ≤ A / z.im ^ e) :
    (UpperHalfPlane.qExpansion 1 g).coeff 0 = 0 ∧
      ∃ B > 0, ∀ n : ℕ, ‖(UpperHalfPlane.qExpansion 1 g).coeff n‖ ≤ B * (n : ℝ) ^ e := by
  have hg_bdd := hg_zero.isBoundedAtImInfty
  have hg0 : (UpperHalfPlane.qExpansion 1 g).coeff 0 = 0 := by
    rw [UpperHalfPlane.qExpansion_coeff_zero one_pos
      (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hg_per hg_hol hg_bdd) hg_per,
      hg_zero.valueAtInfty_eq_zero]
  refine ⟨hg0, Real.exp (4 * Real.pi) * A, by positivity, fun n ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [hg0, norm_zero, Nat.cast_zero]; positivity
  let y : ℝ := 1 / (n : ℝ); have hy : 0 < y := by dsimp [y]; positivity
  have hbes := UpperHalfPlane.sum_range_norm_sq_qExpansion_coeff_le one_pos hg_per hg_hol hg_bdd
    hy (n + 1)
  have hc : Continuous g := hg_hol.continuous
  have hint : ∫ u in (0 : ℝ)..1,
      ‖g ⟨(u : ℂ) + (y : ℂ) * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2 ≤ (A * (n : ℝ) ^ e) ^ 2 :=
    (intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) 0 1)
      intervalIntegrable_const fun u _ ↦ by
        have hz := hg_bd ⟨(u : ℂ) + (y : ℂ) * UpperHalfPlane.I, by simpa using hy⟩
        have him : (⟨(u : ℂ) + (y : ℂ) * UpperHalfPlane.I, by simpa using hy⟩ : ℍ).im = 1 / n := by
          simp [y]
        rw [him, Real.div_rpow zero_le_one (Nat.cast_nonneg n), Real.one_rpow,
          div_div_eq_mul_div, div_one] at hz
        exact pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_eq (by simp)
  have hexp : Real.exp (4 * Real.pi * ↑(n + 1) * y / 1) ≤ (Real.exp (4 * Real.pi)) ^ 2 := by
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have hn1 : ((n + 1 : ℕ) : ℝ) * y ≤ 2 := by
      dsimp [y]; push_cast; rw [mul_one_div, div_le_iff₀ (Nat.cast_pos.mpr hn)]
      linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
    have := mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ 4 * Real.pi)
    push_cast at *; linarith
  have hsq_le : ‖(UpperHalfPlane.qExpansion 1 g).coeff n‖ ^ 2 ≤
      (Real.exp (4 * Real.pi) * A * (n : ℝ) ^ e) ^ 2 := by
    refine (Finset.single_le_sum (f := fun m ↦ ‖(UpperHalfPlane.qExpansion 1 g).coeff m‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (hbes.trans ?_)
    rw [inv_one, one_mul]
    exact (mul_le_mul hexp hint
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _) (by positivity)).trans_eq
      (by ring : Real.exp (4 * Real.pi) ^ 2 * (A * (n : ℝ) ^ e) ^ 2 =
        (Real.exp (4 * Real.pi) * A * (n : ℝ) ^ e) ^ 2)
  exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2

lemma hasSum_ray_uncompleted {g : ℍ → ℂ} {A : ℝ} {k : ℕ} (hA : 0 < A)
    (hg_per : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) 1) (hg_hol : MDiff g)
    (hg_zero : UpperHalfPlane.IsZeroAtImInfty g)
    (hg_bd : ∀ z : ℍ, ‖g z‖ ≤ A / z.im ^ ((k : ℝ) / 2 + 1 / 4))
    (x : ℝ) {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : (k : ℝ) / 2 + 5 / 4 < s.re) :
    let b : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 g).coeff n *
      Complex.exp (2 * Real.pi * I * (n : ℂ) * (x : ℂ) / (a : ℂ))
    let c₀ : ℝ := 2 * Real.pi / a
    HasSum (fun n : ℕ ↦ b (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s)
      (((c₀ : ℝ) : ℂ) ^ s * (mellin (fun y : ℝ ↦
        g (UpperHalfPlane.ofComplex (((x : ℂ) + I * (y : ℂ)) / (a : ℂ)))) s / Complex.Gamma s)) ∧
      LSeriesSummable b s := by
  intro b c₀; have hc₀ : 0 < c₀ := div_pos (by positivity) ha
  have hs_pos : 0 < s.re := by linarith [k.cast_nonneg (α := ℝ)]
  obtain ⟨hg0, B, hB, hcoeff⟩ := exists_qExpansion_coeff_bound_one hA hg_per hg_hol hg_zero hg_bd
  have hb0 : b 0 = 0 := by simp [b, hg0]
  have hb_norm (n : ℕ) : ‖b n‖ = ‖(UpperHalfPlane.qExpansion 1 g).coeff n‖ := by
    dsimp [b]; rw [norm_mul, show 2 * Real.pi * I * (n : ℂ) * (x : ℂ) / (a : ℂ) =
      ((2 * Real.pi * n * x / a : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsum_norm : Summable (fun n : ℕ ↦ ‖b n‖ / (n : ℝ) ^ s.re) :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ by
      rcases n.eq_zero_or_pos with rfl | hn
      · rw [hb0, norm_zero, zero_div]; positivity
      · rw [hb_norm, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
        exact (mul_le_mul_of_nonneg_right (hcoeff n) (by positivity)).trans_eq
          (by rw [mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr hn), sub_eq_add_neg]))
      ((Real.summable_nat_rpow.mpr (show (k : ℝ) / 2 + 1 / 4 - s.re < -1 by linarith)).mul_left B)
  have hLS : LSeriesSummable b s := Summable.of_norm_bounded hsum_norm fun n ↦ by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [LSeries.term_def, hb0]
    · rw [LSeries.term_of_ne_zero hn.ne', norm_div, Complex.norm_natCast_cpow_of_pos hn]
  let p_seq : ℕ → ℝ := fun n ↦ c₀ * (n : ℝ)
  have hp (n : ℕ) : b n = 0 ∨ 0 < p_seq n := n.eq_zero_or_pos.elim
    (fun h0 ↦ Or.inl (h0 ▸ hb0)) (fun hn ↦ Or.inr (mul_pos hc₀ (Nat.cast_pos.mpr hn)))
  have hF : ∀ y ∈ Set.Ioi (0 : ℝ), HasSum (fun n : ℕ ↦ b n * Real.exp (-p_seq n * y))
      (g (UpperHalfPlane.ofComplex (((x : ℂ) + I * (y : ℂ)) / (a : ℂ)))) := fun y hy ↦ by
    have him := im_ray_pos x ha hy; rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
    refine (UpperHalfPlane.hasSum_qExpansion one_pos hg_per hg_hol hg_zero.isBoundedAtImInfty
      ⟨((x : ℂ) + I * (y : ℂ)) / (a : ℂ), him⟩).congr_fun fun n ↦ ?_
    simp only [smul_eq_mul, Function.Periodic.qParam, ← Complex.exp_nat_mul, b, p_seq, c₀]
    rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]; congr 2
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha.ne']; ring_nf; simp [I_sq]; ring
  have h_sum_p : Summable (fun n : ℕ ↦ ‖b n‖ / p_seq n ^ s.re) :=
    (hsum_norm.mul_left (c₀ ^ (-s.re))).congr fun n ↦ by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [hb0]
      · dsimp [p_seq]; rw [Real.mul_rpow hc₀.le (Nat.cast_nonneg n), Real.rpow_neg hc₀.le]
        field_simp [(Real.rpow_pos_of_pos hc₀ _).ne']
  have hm_shift : HasSum (fun n : ℕ ↦ Complex.Gamma s * b (n + 1) / ((p_seq (n + 1) : ℝ) : ℂ) ^ s)
      (mellin (fun y : ℝ ↦
        g (UpperHalfPlane.ofComplex (((x : ℂ) + I * (y : ℂ)) / (a : ℂ)))) s) := by
    simpa [Finset.sum_range_one, hb0] using
      (hasSum_nat_add_iff' 1).mpr (hasSum_mellin hp hs_pos hF h_sum_p)
  have hG_ne := Complex.Gamma_ne_zero_of_re_pos hs_pos
  have hc0_ne : ((c₀ : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc₀.ne')]
    exact Complex.exp_ne_zero _
  refine ⟨?_, hLS⟩
  convert hm_shift.mul_left (((c₀ : ℝ) : ℂ) ^ s / Complex.Gamma s) using 1
  · ext n; have hp_eq : ((p_seq (n + 1) : ℝ) : ℂ) ^ s =
        ((c₀ : ℝ) : ℂ) ^ s * ((n + 1 : ℕ) : ℂ) ^ s := by
      dsimp [p_seq]; rw [Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hc₀.le (Nat.cast_nonneg _), Complex.ofReal_natCast]
    rw [hp_eq]; field_simp [hG_ne, hc0_ne]
  · field_simp [hG_ne]

lemma exists_right_halfplane_bound {g : ℍ → ℂ} {A : ℝ} {k : ℕ} (hA : 0 < A)
    (hg_per : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) 1) (hg_hol : MDiff g)
    (hg_zero : UpperHalfPlane.IsZeroAtImInfty g)
    (hg_bd : ∀ z : ℍ, ‖g z‖ ≤ A / z.im ^ ((k : ℝ) / 2 + 1 / 4))
    (x : ℝ) {a σ₂ : ℝ} (ha : 0 < a) (hσ₂ : (k : ℝ) / 2 + 5 / 4 < σ₂) :
    ∃ M₂ > 0, ∀ w : ℂ, σ₂ ≤ w.re → ‖((2 * Real.pi / a : ℝ) : ℂ) ^ w *
      (mellin (fun y : ℝ ↦ g (UpperHalfPlane.ofComplex (((x : ℂ) + I * (y : ℂ)) / (a : ℂ)))) w /
        Complex.Gamma w)‖ ≤ M₂ := by
  obtain ⟨_, B, hB, hcoeff⟩ := exists_qExpansion_coeff_bound_one hA hg_per hg_hol hg_zero hg_bd
  have hsum : Summable (fun n : ℕ ↦ B * ((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2 + 1 / 4 - σ₂)) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (show (k : ℝ) / 2 + 1 / 4 - σ₂ < -1 by linarith))).mul_left B
  have hnn : 0 ≤ ∑' n : ℕ, B * ((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2 + 1 / 4 - σ₂) :=
    tsum_nonneg fun _ ↦ by positivity
  refine ⟨(∑' n : ℕ, B * ((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2 + 1 / 4 - σ₂)) + 1, by linarith,
    fun w hw ↦ ?_⟩
  rw [← (hasSum_ray_uncompleted hA hg_per hg_hol hg_zero hg_bd x ha (hσ₂.trans_le hw)).1.tsum_eq]
  have hterm_le (n : ℕ) :
      ‖(UpperHalfPlane.qExpansion 1 g).coeff (n + 1) *
        Complex.exp (2 * Real.pi * I * ((n + 1 : ℕ) : ℂ) * (x : ℂ) / (a : ℂ)) /
        ((n + 1 : ℕ) : ℂ) ^ w‖ ≤ B * ((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2 + 1 / 4 - σ₂) := by
    have hn_pos : 0 < n + 1 := Nat.succ_pos n
    rw [norm_div, norm_mul, show 2 * Real.pi * I * ((n + 1 : ℕ) : ℂ) * (x : ℂ) / (a : ℂ) =
      ((2 * Real.pi * (n + 1 : ℕ) * x / a : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_natCast_cpow_of_pos hn_pos,
      div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)]
    exact (mul_le_mul (hcoeff (n + 1))
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos) (neg_le_neg hw))
      (by positivity) (by positivity)).trans_eq
      (by rw [mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr hn_pos), sub_eq_add_neg])
  have hs_n := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum
  exact (norm_tsum_le_tsum_norm hs_n).trans
    ((Summable.tsum_le_tsum hterm_le hs_n hsum).trans (by linarith))

private lemma ne_neg_nat_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) (m : ℕ) : z ≠ -(m : ℂ) :=
  fun hm ↦ hz (by have := congrArg Complex.im hm; simpa using this)

lemma convexity_of_fe_and_right_bounds {L₁ L₂ : ℂ → ℂ} {c₀ : ℝ} {ε₀ : ℂ} {k : ℕ}
    (hc₀ : 0 < c₀) (hε₀ : ‖ε₀‖ ≤ 1) (hL₁_diff : Differentiable ℂ L₁)
    (hL₁_ord : TauCeti.IsFiniteOrder L₁)
    (hfe : ∀ s : ℂ, s.im ≠ 0 → ((c₀ : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * L₁ s =
      ε₀ * (((c₀ : ℝ) : ℂ) ^ (-((k : ℂ) + 1 / 2 - s)) *
        Complex.Gamma ((k : ℂ) + 1 / 2 - s) * L₂ ((k : ℂ) + 1 / 2 - s)))
    (hright₁ : ∀ σ₂ : ℝ, (k : ℝ) / 2 + 5 / 4 < σ₂ → ∃ M > 0, ∀ t : ℝ,
      ‖L₁ ((σ₂ : ℂ) + (t : ℂ) * I)‖ ≤ M)
    (hright₂ : ∀ σ₂ : ℝ, (k : ℝ) / 2 + 5 / 4 < σ₂ → ∃ M > 0, ∀ t : ℝ,
      ‖L₂ ((σ₂ : ℂ) - (t : ℂ) * I)‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Set.Icc ((k : ℝ) / 2 - 3 / 4 - ε) ((k : ℝ) / 2 + 5 / 4 + ε) →
      ‖L₁ s‖ ≤ C * (1 + |s.im|) ^ ((k : ℝ) / 2 + 5 / 4 - s.re + ε) := by
  let σ₁ : ℝ := (k : ℝ) / 2 - 3 / 4 - ε; let σ₂ : ℝ := (k : ℝ) / 2 + 5 / 4 + ε
  let α : ℝ := 2 + 2 * ε
  have hσ : σ₁ < σ₂ := by dsimp [σ₁, σ₂]; linarith
  have hα : 0 ≤ α := by dsimp [α]; positivity
  obtain ⟨M₂, _, hbd₂⟩ := hright₁ σ₂ (by dsimp [σ₂]; linarith)
  obtain ⟨M₂', _, hbd₂'⟩ := hright₂ σ₂ (by dsimp [σ₂]; linarith)
  obtain ⟨CG, _, T₀, hT₀, hGratio⟩ :=
    PaperLib.CriticalLineZeros.exists_norm_Gamma_ratio_le ((k : ℝ) + 1 / 2) σ₁
  obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-T₀) T₀)
    (continuous_norm.comp (hL₁_diff.continuous.comp (by fun_prop) :
      Continuous fun t : ℝ ↦ L₁ ((σ₁ : ℂ) + (t : ℂ) * I))).continuousOn
  let M₁ : ℝ := max (max Mc 1) (c₀ ^ (σ₁ - σ₂) * CG * M₂')
  have hM₁_nn : 0 ≤ M₁ := le_trans zero_le_one ((le_max_right Mc 1).trans (le_max_left _ _))
  have hleft (t : ℝ) : ‖L₁ ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ M₁ * (1 + |t|) ^ α := by
    by_cases ht : T₀ ≤ |t|
    · have ht1 : 1 ≤ |t| := hT₀.trans ht
      have ht_ne : t ≠ 0 := fun h0 ↦ by simp [h0] at ht1; linarith
      let s : ℂ := (σ₁ : ℂ) + (t : ℂ) * I; have hs_im : s.im = t := by simp [s]
      have hw_eq : (k : ℂ) + 1 / 2 - s = (σ₂ : ℂ) - (t : ℂ) * I := by
        dsimp [s, σ₁, σ₂]; push_cast; ring
      have hGs_ne := Complex.Gamma_ne_zero (ne_neg_nat_of_im_ne_zero (hs_im ▸ ht_ne))
      have hs_re : (-s).re = -σ₁ := by simp [s]
      have hw_re : (-((σ₂ : ℂ) - (t : ℂ) * I)).re = -σ₂ := by simp
      have hfe_n := congrArg norm (hfe s (hs_im ▸ ht_ne))
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hc₀, hs_re, norm_mul, norm_mul,
        norm_mul, hw_eq, Complex.norm_cpow_eq_rpow_re_of_pos hc₀, hw_re] at hfe_n
      have hcast : (((k : ℝ) + 1 / 2 : ℝ) : ℂ) - s = (σ₂ : ℂ) - (t : ℂ) * I := by
        rw [← hw_eq]; push_cast; rfl
      have hsub_c : c₀ ^ (σ₁ - σ₂) = c₀ ^ (-σ₂) / c₀ ^ (-σ₁) := by
        rw [← Real.rpow_sub hc₀]; congr 1; ring
      have hL₁_eq : ‖L₁ s‖ = c₀ ^ (σ₁ - σ₂) *
          ‖Complex.Gamma (((k : ℝ) + 1 / 2 : ℝ) - s) / Complex.Gamma s‖ *
            ‖L₂ ((σ₂ : ℂ) - (t : ℂ) * I)‖ * ‖ε₀‖ := by
        rw [hcast, norm_div, hsub_c]
        field_simp [(Real.rpow_pos_of_pos hc₀ (-σ₁)).ne', norm_ne_zero_iff.mpr hGs_ne]
        linear_combination hfe_n
      have hGr := hGratio t ht
      rw [show (k : ℝ) + 1 / 2 - 2 * σ₁ = α by dsimp [σ₁, α]; ring] at hGr
      calc ‖L₁ s‖ ≤ c₀ ^ (σ₁ - σ₂) * (CG * |t| ^ α) * M₂' * 1 := by
            rw [hL₁_eq]
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hGr (by positivity))
              (hbd₂' t) (norm_nonneg _) (by positivity)) hε₀ (norm_nonneg _) (by positivity)
        _ = (c₀ ^ (σ₁ - σ₂) * CG * M₂') * |t| ^ α := by ring
        _ ≤ M₁ * (1 + |t|) ^ α := mul_le_mul (le_max_right _ _)
            (Real.rpow_le_rpow (abs_nonneg t) (by linarith) hα) (by positivity) hM₁_nn
    · push Not at ht
      exact (((le_abs_self _).trans (hMc t (abs_le.mp ht.le))).trans
        ((le_max_left Mc 1).trans (le_max_left _ _))).trans
        (le_mul_of_one_le_right hM₁_nn (Real.one_le_rpow (by linarith [abs_nonneg t]) hα))
  obtain ⟨C, hC, hPL⟩ := PaperLib.CriticalLineZeros.phragmen_lindelof_convexity_interp
    hσ hα hL₁_diff hL₁_ord hleft hbd₂
  refine ⟨C, hC, fun s hs ↦ (hPL s hs).trans_eq ?_⟩
  congr 2; rw [show σ₂ - σ₁ = α by dsimp [σ₁, σ₂, α]; ring,
    mul_div_cancel_left₀ _ (by dsimp [α]; positivity)]; dsimp [σ₂]; ring

lemma strip_bound_of_convexity {L : ℂ → ℂ} {k : ℕ}
    (hconv : ∀ {ε : ℝ}, 0 < ε → ∃ C > 0, ∀ s : ℂ,
      s.re ∈ Set.Icc ((k : ℝ) / 2 - 3 / 4 - ε) ((k : ℝ) / 2 + 5 / 4 + ε) →
        ‖L s‖ ≤ C * (1 + |s.im|) ^ ((k : ℝ) / 2 + 5 / 4 - s.re + ε)) (a b : ℝ) :
    ∃ C > 0, ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℂ, s.re ∈ Set.Icc a b → ‖L s‖ ≤ C * (1 + |s.im|) ^ A := by
  let ε : ℝ := max 1 (max ((k : ℝ) / 2 - 3 / 4 - a) (b - ((k : ℝ) / 2 + 5 / 4)))
  obtain ⟨C, hC, hc⟩ := hconv (lt_of_lt_of_le zero_lt_one (le_max_left _ _) : 0 < ε)
  refine ⟨C, hC, max 0 ((k : ℝ) / 2 + 5 / 4 - a + ε), le_max_left _ _, fun s hs ↦ ?_⟩
  have ha1 : (k : ℝ) / 2 - 3 / 4 - a ≤ ε := (le_max_left _ _).trans (le_max_right 1 _)
  have hb1 : b - ((k : ℝ) / 2 + 5 / 4) ≤ ε := (le_max_right _ _).trans (le_max_right 1 _)
  exact (hc s ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im])
      ((by linarith [hs.1] : (k : ℝ) / 2 + 5 / 4 - s.re + ε ≤ (k : ℝ) / 2 + 5 / 4 - a + ε).trans
        (le_max_right _ _))) hC.le)

/-! ### 2. Completed and uncompleted $L$-functions $\Lambda(s, f)$ and $L(s, f)$ -/

private lemma imag_arg_eq (y sN : ℝ) :
    I * ((y : ℂ) / (sN : ℂ)) = (((0 : ℝ) : ℂ) + I * (y : ℂ)) / (sN : ℂ) := by simp [mul_div_assoc]

private noncomputable def untwistedWeakFEPair {N k : ℕ} (hN : 1 ≤ N)
    (f : HalfIntegralCuspForm N k) : WeakFEPair ℂ :=
  let sN : ℝ := Real.sqrt (4 * (N : ℝ))
  have hsN : 0 < sN := Real.sqrt_pos.mpr (mul_pos (by positivity) (pos_of_one_le hN))
  mkExpWeakFEPair (fun y : ℝ ↦ f (UpperHalfPlane.ofComplex (I * ((y : ℂ) / (sN : ℂ)))))
    (fun y : ℝ ↦ frickeSlash N k hN f (UpperHalfPlane.ofComplex (I * ((y : ℂ) / (sN : ℂ)))))
    (k₀ := (k : ℝ) + 1 / 2) (ε₀ := 1) (c₁ := 2 * Real.pi / (1 * sN)) (c₂ := 2 * Real.pi / (1 * sN))
    (by positivity) one_ne_zero (by positivity) (by positivity)
    (by simp_rw [imag_arg_eq]; exact continuousOn_ray f.holo 0 hsN)
    (by simp_rw [imag_arg_eq]; exact continuousOn_ray (mdiff_frickeSlash hN f.holo) 0 hsN)
    (fun y (hy : 0 < y) ↦ by
      rw [one_mul, smul_eq_mul, frickeSlash_ofComplex_I_mul hN f hy, ← mul_assoc,
        ← Complex.ofReal_mul, ← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero,
        Complex.ofReal_one, one_mul])
    (by simp_rw [imag_arg_eq]; exact exists_ray_exp_bound one_pos hsN f.zero_at_imInfty
          f.periodic_comp_ofComplex f.holo 0)
    (by simp_rw [imag_arg_eq]; exact exists_ray_exp_bound one_pos hsN
          (f.frickeSlash_zero_at_imInfty hN)
          (UpperHalfPlane.periodic_comp_ofComplex (f.frickeSlash_periodic_one hN))
          (mdiff_frickeSlash hN f.holo) 0)

private lemma untwistedWeakFEPair_props {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k) :
    let P := untwistedWeakFEPair hN f
    P.Λ = mellin P.f ∧ P.symm.Λ = mellin P.g ∧ Differentiable ℂ P.Λ ∧
      (∀ s : ℂ, HasMellin P.f s (P.Λ s)) ∧ TauCeti.IsFiniteOrder P.Λ ∧
      (∀ s : ℂ, P.Λ s = P.ε * P.symm.Λ ((P.k : ℂ) - s)) ∧
      (∀ a b : ℝ, ∃ M > 0, ∀ s : ℂ, s.re ∈ Set.Icc a b → ‖P.Λ s‖ ≤ M) := by
  let sN : ℝ := Real.sqrt (4 * (N : ℝ))
  have hsN : 0 < sN := Real.sqrt_pos.mpr (mul_pos (by positivity) (pos_of_one_le hN))
  exact weakFEPair_strong_props (untwistedWeakFEPair hN f) rfl rfl
    (c₁ := 2 * Real.pi / (1 * sN)) (c₂ := 2 * Real.pi / (1 * sN)) (by positivity) (by positivity)
    (by change ∃ C : ℝ, C > 0 ∧ ∀ y : ℝ, 1 ≤ y →
          ‖f (UpperHalfPlane.ofComplex (I * ((y : ℂ) / (sN : ℂ))))‖ ≤ _
        simp_rw [imag_arg_eq]
        exact exists_ray_exp_bound one_pos hsN f.zero_at_imInfty f.periodic_comp_ofComplex f.holo 0)
    (by change ∃ C : ℝ, C > 0 ∧ ∀ y : ℝ, 1 ≤ y →
          ‖frickeSlash N k hN f (UpperHalfPlane.ofComplex (I * ((y : ℂ) / (sN : ℂ))))‖ ≤ _
        simp_rw [imag_arg_eq]; exact exists_ray_exp_bound one_pos hsN
          (f.frickeSlash_zero_at_imInfty hN)
          (UpperHalfPlane.periodic_comp_ofComplex (f.frickeSlash_periodic_one hN))
          (mdiff_frickeSlash hN f.holo) 0)

/-- Completed $L$-function $\Lambda(s, f)$ of $f \in S_{k+1/2}(\Gamma_0(4N))$ ($N \ge 1$). -/
noncomputable def halfIntegralCompletedL {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k)
    (s : ℂ) : ℂ := (untwistedWeakFEPair hN f).Λ s

lemma halfIntegralCompletedL_def {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k) (s : ℂ) :
    halfIntegralCompletedL hN f s = mellin (fun y : ℝ ↦
      f (UpperHalfPlane.ofComplex (I * ((y : ℂ) / (Real.sqrt (4 * (N : ℝ)) : ℂ))))) s :=
  congrFun (untwistedWeakFEPair_props hN f).1 s

/-- Completed $L$-function $\Lambda(s, f \mid W_{4N})$ of $f \mid W_{4N}$ ($N \ge 1$). -/
noncomputable def frickeCompletedL {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k)
    (s : ℂ) : ℂ := (untwistedWeakFEPair hN f).symm.Λ s

lemma frickeCompletedL_def {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k) (s : ℂ) :
    frickeCompletedL hN f s = mellin (fun y : ℝ ↦ frickeSlash N k hN f
      (UpperHalfPlane.ofComplex (I * ((y : ℂ) / (Real.sqrt (4 * (N : ℝ)) : ℂ))))) s :=
  congrFun (untwistedWeakFEPair_props hN f).2.1 s

lemma frickeCompletedL_eq_of_coe_eq {N k : ℕ} (hN : 1 ≤ N) {f g : HalfIntegralCuspForm N k}
    (hg : ∀ z : ℍ, g z = frickeSlash N k hN f z) :
    frickeCompletedL hN f = halfIntegralCompletedL hN g := by
  ext s; simp only [frickeCompletedL_def, halfIntegralCompletedL_def, hg]

/-- Uncompleted $L$-function $L(s, f) = (2\pi / \sqrt{4N})^s \Lambda(s, f) / \Gamma(s)$. -/
@[expose] noncomputable def halfIntegralL {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k)
    (s : ℂ) : ℂ := ((2 * Real.pi / Real.sqrt (4 * (N : ℝ)) : ℝ) : ℂ) ^ s *
      (halfIntegralCompletedL hN f s / Complex.Gamma s)

lemma halfIntegralL_def {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k) (s : ℂ) :
    halfIntegralL hN f s = ((2 * Real.pi / Real.sqrt (4 * (N : ℝ)) : ℝ) : ℂ) ^ s *
      (halfIntegralCompletedL hN f s / Complex.Gamma s) := rfl

@[simp, grind =] lemma halfIntegralL_neg_nat {N k : ℕ} (hN : 1 ≤ N)
    (f : HalfIntegralCuspForm N k) (m : ℕ) : halfIntegralL hN f (-(m : ℂ)) = 0 := by
  rw [halfIntegralL_def, Complex.Gamma_neg_nat_eq_zero, div_zero, mul_zero]

/-- Gamma-factor identity $\Lambda(s, f) = (2\pi / \sqrt{4N})^{-s} \Gamma(s) L(s, f)$. -/
theorem halfIntegralCompletedL_eq_mul_halfIntegralL {N k : ℕ} (hN : 1 ≤ N)
    (f : HalfIntegralCuspForm N k) {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    halfIntegralCompletedL hN f s = ((2 * Real.pi / Real.sqrt (4 * (N : ℝ)) : ℝ) : ℂ) ^ (-s) *
      Complex.Gamma s * halfIntegralL hN f s := completed_eq_mul_uncompleted
  (div_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos (by positivity) (pos_of_one_le hN))))
  (halfIntegralCompletedL hN f) hs

lemma halfIntegralCompletedL_eq_mul_halfIntegralL_of_re_pos {N k : ℕ} (hN : 1 ≤ N)
    (f : HalfIntegralCuspForm N k) {s : ℂ} (hs : 0 < s.re) :
    halfIntegralCompletedL hN f s = ((2 * Real.pi / Real.sqrt (4 * (N : ℝ)) : ℝ) : ℂ) ^ (-s) *
      Complex.Gamma s * halfIntegralL hN f s :=
  halfIntegralCompletedL_eq_mul_halfIntegralL hN f fun m hm ↦ by
    have := congrArg Complex.re hm; simp at this; linarith [m.cast_nonneg (α := ℝ)]

/-- The completed $L$-function $\Lambda(s, f)$ is entire on $\mathbb{C}$. -/
@[fun_prop] theorem differentiable_halfIntegralCompletedL {N k : ℕ} (hN : 1 ≤ N)
    (f : HalfIntegralCuspForm N k) : Differentiable ℂ (halfIntegralCompletedL hN f) :=
  (untwistedWeakFEPair_props hN f).2.2.1

theorem hasMellin_halfIntegralCompletedL {N k : ℕ} (hN : 1 ≤ N)
    (f : HalfIntegralCuspForm N k) (s : ℂ) : HasMellin (fun y : ℝ ↦
      f (UpperHalfPlane.ofComplex (I * ((y : ℂ) / (Real.sqrt (4 * (N : ℝ)) : ℂ))))) s
      (halfIntegralCompletedL hN f s) := (untwistedWeakFEPair_props hN f).2.2.2.1 s

theorem isFiniteOrder_halfIntegralCompletedL {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k) :
    TauCeti.IsFiniteOrder (halfIntegralCompletedL hN f) :=
  (untwistedWeakFEPair_props hN f).2.2.2.2.1

/-- **Hecke functional equation** (slash form, valid for all $N \ge 1$). -/
theorem halfIntegralCompletedL_functional_eq_slash {N k : ℕ} (hN : 1 ≤ N)
    (f : HalfIntegralCuspForm N k) (s : ℂ) :
    halfIntegralCompletedL hN f s = frickeCompletedL hN f ((k : ℂ) + 1 / 2 - s) := by
  have h := (untwistedWeakFEPair_props hN f).2.2.2.2.2.1 s
  simpa [halfIntegralCompletedL, frickeCompletedL, untwistedWeakFEPair, mkExpWeakFEPair,
    show (((k : ℝ) + 1 / 2 : ℝ) : ℂ) = (k : ℂ) + 1 / 2 by push_cast; rfl] using h

/-- **Hecke functional equation** for bundled Fricke cusp forms. -/
theorem halfIntegralCompletedL_functional_eq_of_frickeSlash {N k : ℕ} (hN : 1 ≤ N)
    {f g : HalfIntegralCuspForm N k} (hg : ∀ z : ℍ, g z = frickeSlash N k hN f z) (s : ℂ) :
    halfIntegralCompletedL hN f s = halfIntegralCompletedL hN g ((k : ℂ) + 1 / 2 - s) := by
  rw [halfIntegralCompletedL_functional_eq_slash hN f s, frickeCompletedL_eq_of_coe_eq hN hg]

@[fun_prop] theorem differentiable_frickeCompletedL {N k : ℕ} (hN : 1 ≤ N)
    (f : HalfIntegralCuspForm N k) : Differentiable ℂ (frickeCompletedL hN f) := by
  rw [show frickeCompletedL hN f = fun w : ℂ ↦ halfIntegralCompletedL hN f ((k : ℂ) + 1 / 2 - w) by
    ext w; rw [halfIntegralCompletedL_functional_eq_slash]; ring_nf]
  exact (differentiable_halfIntegralCompletedL hN f).comp (by fun_prop)

/-- The uncompleted $L$-function $L(s, f)$ is entire on $\mathbb{C}$. -/
@[fun_prop] theorem differentiable_halfIntegralL {N k : ℕ} (hN : 1 ≤ N)
    (f : HalfIntegralCuspForm N k) : Differentiable ℂ (halfIntegralL hN f) :=
  differentiable_uncompleted
    (div_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos (by positivity) (pos_of_one_le hN))))
    (differentiable_halfIntegralCompletedL hN f)

theorem isFiniteOrder_halfIntegralL {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k) :
    TauCeti.IsFiniteOrder (halfIntegralL hN f) := isFiniteOrder_uncompleted
  (div_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos (by positivity) (pos_of_one_le hN))))
  (isFiniteOrder_halfIntegralCompletedL hN f)

theorem exists_halfIntegralCompletedL_strip_bound {N k : ℕ} (hN : 1 ≤ N)
    (f : HalfIntegralCuspForm N k) (a b : ℝ) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Set.Icc a b → ‖halfIntegralCompletedL hN f s‖ ≤ C :=
  (untwistedWeakFEPair_props hN f).2.2.2.2.2.2 a b

/-- **Dirichlet series representation** of $L(s, f)$ on $\mathrm{Re}(s) > k/2 + 5/4$. -/
theorem hasSum_halfIntegralL {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k) {s : ℂ}
    (hs : (k : ℝ) / 2 + 5 / 4 < s.re) :
    HasSum (fun n : ℕ ↦ f.coeff (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) (halfIntegralL hN f s) := by
  obtain ⟨A, hA, hbd⟩ := f.exists_uniform_bound hN
  let sN : ℝ := Real.sqrt (4 * (N : ℝ))
  have hsN : 0 < sN := Real.sqrt_pos.mpr (mul_pos (by positivity) (pos_of_one_le hN))
  have h1 := (hasSum_ray_uncompleted hA f.periodic_comp_ofComplex f.holo f.zero_at_imInfty
    hbd 0 hsN hs).1
  rw [show (fun y : ℝ ↦ f (UpperHalfPlane.ofComplex (((0 : ℝ) + I * (y : ℂ)) / (sN : ℂ)))) =
    fun y : ℝ ↦ f (UpperHalfPlane.ofComplex (I * ((y : ℂ) / (sN : ℂ)))) by
      ext y; congr 2; simp [mul_div_assoc],
    ← halfIntegralCompletedL_def hN f s, ← halfIntegralL_def hN f s] at h1
  exact h1.congr_fun fun n ↦ by simp [HalfIntegralCuspForm.coeff_def]

theorem halfIntegralL_eq_lseries {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k) {s : ℂ}
    (hs : (k : ℝ) / 2 + 5 / 4 < s.re) : halfIntegralL hN f s = LSeries f.coeff s := by
  have h1 : HasSum (fun n : ℕ ↦ LSeries.term f.coeff s (n + 1))
      (halfIntegralL hN f s - ∑ i ∈ Finset.range 1, LSeries.term f.coeff s i) := by
    rw [Finset.sum_range_one, LSeries.term_zero, sub_zero]
    exact (hasSum_halfIntegralL hN f hs).congr_fun fun n ↦ by simp
  exact ((hasSum_nat_add_iff' 1).mp h1).tsum_eq.symm

@[simp, grind =] lemma halfIntegralCompletedL_zero {N k : ℕ} (hN : 1 ≤ N) (s : ℂ) :
    halfIntegralCompletedL hN (0 : HalfIntegralCuspForm N k) s = 0 := by
  simp [halfIntegralCompletedL_def, mellin]

@[simp, grind =] lemma halfIntegralCompletedL_add {N k : ℕ} (hN : 1 ≤ N)
    (f g : HalfIntegralCuspForm N k) (s : ℂ) : halfIntegralCompletedL hN (f + g) s =
      halfIntegralCompletedL hN f s + halfIntegralCompletedL hN g s := by
  simp only [halfIntegralCompletedL_def, HalfIntegralCuspForm.coe_add, Pi.add_apply]
  exact (hasMellin_add (hasMellin_halfIntegralCompletedL hN f s).1
    (hasMellin_halfIntegralCompletedL hN g s).1).2

@[simp, grind =] lemma halfIntegralCompletedL_smul {N k : ℕ} (hN : 1 ≤ N) (c : ℂ)
    (f : HalfIntegralCuspForm N k) (s : ℂ) :
    halfIntegralCompletedL hN (c • f) s = c * halfIntegralCompletedL hN f s := by
  simp only [halfIntegralCompletedL_def, HalfIntegralCuspForm.coe_smul, Pi.smul_apply]
  simp_rw [← smul_eq_mul, mellin_const_smul]

@[simp, grind =] lemma halfIntegralCompletedL_neg {N k : ℕ} (hN : 1 ≤ N)
    (f : HalfIntegralCuspForm N k) (s : ℂ) :
    halfIntegralCompletedL hN (-f) s = -halfIntegralCompletedL hN f s := by
  rw [show -f = (-1 : ℂ) • f by ext; simp, halfIntegralCompletedL_smul]; ring

@[simp, grind =] lemma halfIntegralCompletedL_sub {N k : ℕ} (hN : 1 ≤ N)
    (f g : HalfIntegralCuspForm N k) (s : ℂ) : halfIntegralCompletedL hN (f - g) s =
      halfIntegralCompletedL hN f s - halfIntegralCompletedL hN g s := by
  rw [sub_eq_add_neg, halfIntegralCompletedL_add, halfIntegralCompletedL_neg, ← sub_eq_add_neg]

@[simp, grind =] lemma halfIntegralL_zero {N k : ℕ} (hN : 1 ≤ N) (s : ℂ) :
    halfIntegralL hN (0 : HalfIntegralCuspForm N k) s = 0 := by simp [halfIntegralL_def]

@[simp, grind =] lemma halfIntegralL_add {N k : ℕ} (hN : 1 ≤ N) (f g : HalfIntegralCuspForm N k)
    (s : ℂ) : halfIntegralL hN (f + g) s = halfIntegralL hN f s + halfIntegralL hN g s := by
  simp only [halfIntegralL_def, halfIntegralCompletedL_add]; ring

@[simp, grind =] lemma halfIntegralL_smul {N k : ℕ} (hN : 1 ≤ N) (c : ℂ)
    (f : HalfIntegralCuspForm N k) (s : ℂ) :
    halfIntegralL hN (c • f) s = c * halfIntegralL hN f s := by
  simp only [halfIntegralL_def, halfIntegralCompletedL_smul]; ring

@[simp, grind =] lemma halfIntegralL_neg {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k)
    (s : ℂ) : halfIntegralL hN (-f) s = -halfIntegralL hN f s := by
  simp only [halfIntegralL_def, halfIntegralCompletedL_neg]; ring

@[simp, grind =] lemma halfIntegralL_sub {N k : ℕ} (hN : 1 ≤ N) (f g : HalfIntegralCuspForm N k)
    (s : ℂ) : halfIntegralL hN (f - g) s = halfIntegralL hN f s - halfIntegralL hN g s := by
  simp only [halfIntegralL_def, halfIntegralCompletedL_sub]; ring

/-- **Nonvanishing of $L(s, f)$**: if $f \neq 0$, then $L(s, f)$ is not identically zero. -/
theorem exists_halfIntegralL_ne_zero {N k : ℕ} (hN : 1 ≤ N) {f : HalfIntegralCuspForm N k}
    (hf : f ≠ 0) : ∃ s : ℂ, halfIntegralL hN f s ≠ 0 := by
  by_contra! hall; obtain ⟨A, hA, hbd⟩ := f.exists_uniform_bound hN
  have hsN : 0 < Real.sqrt (4 * (N : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (pos_of_one_le hN))
  have hLS₀ := (hasSum_ray_uncompleted hA f.periodic_comp_ofComplex f.holo f.zero_at_imInfty
    hbd 0 hsN (s := (((k : ℝ) / 2 + 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; linarith)).2
  have hLS : LSeriesSummable f.coeff (((k : ℝ) / 2 + 2 : ℝ) : ℂ) :=
    hLS₀.congr' _ (Filter.Eventually.of_forall fun n ↦ by simp [HalfIntegralCuspForm.coeff_def])
  have habs_ne : LSeries.abscissaOfAbsConv f.coeff ≠ ⊤ :=
    ((LSeriesSummable.abscissaOfAbsConv_le hLS).trans_lt
      (by simpa [Complex.ofReal_re] using EReal.coe_lt_top ((k : ℝ) / 2 + 2))).ne
  have hev : (fun x : ℝ ↦ LSeries f.coeff x) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop ((k : ℝ) / 2 + 5 / 4)] with x hx
    rw [← halfIntegralL_eq_lseries hN f (by simpa using hx)]; exact hall x
  have hzero := (LSeries_eventually_eq_zero_iff'.mp hev).resolve_right habs_ne
  apply hf; apply HalfIntegralCuspForm.coeff_injective; ext n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact (hzero n hn.ne').trans (by simp)

theorem exists_halfIntegralCompletedL_ne_zero {N k : ℕ} (hN : 1 ≤ N) {f : HalfIntegralCuspForm N k}
    (hf : f ≠ 0) : ∃ s : ℂ, halfIntegralCompletedL hN f s ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_halfIntegralL_ne_zero hN hf
  exact ⟨s, fun h0 ↦ hs (by simp [halfIntegralL_def, h0])⟩

/-- **Phragmén–Lindelöf convexity bound** for $L(s, f)$ on
$[k/2 - 3/4 - \varepsilon, k/2 + 5/4 + \varepsilon]$. -/
theorem exists_halfIntegralL_convexity_bound {N k : ℕ} (hN : 1 ≤ N)
    (f : HalfIntegralCuspForm N k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Set.Icc ((k : ℝ) / 2 - 3 / 4 - ε) ((k : ℝ) / 2 + 5 / 4 + ε) →
      ‖halfIntegralL hN f s‖ ≤ C * (1 + |s.im|) ^ ((k : ℝ) / 2 + 5 / 4 - s.re + ε) := by
  let sN : ℝ := Real.sqrt (4 * (N : ℝ))
  have hsN : 0 < sN := Real.sqrt_pos.mpr (mul_pos (by positivity) (pos_of_one_le hN))
  let c₀ : ℝ := 2 * Real.pi / sN; have hc₀ : 0 < c₀ := div_pos (by positivity) hsN
  let L₂ : ℂ → ℂ := fun w ↦ ((c₀ : ℝ) : ℂ) ^ w * (frickeCompletedL hN f w / Complex.Gamma w)
  obtain ⟨A₁, hA₁, hbd₁⟩ := f.exists_uniform_bound hN
  obtain ⟨A₂, hA₂, hbd₂⟩ := f.exists_frickeSlash_uniform_bound hN
  have hker (g : ℍ → ℂ) : (fun y : ℝ ↦ g (UpperHalfPlane.ofComplex (((0 : ℝ) + I * (y : ℂ)) /
      (sN : ℂ)))) = fun y : ℝ ↦ g (UpperHalfPlane.ofComplex (I * ((y : ℂ) / (sN : ℂ)))) := by
    ext y; congr 2; simp [mul_div_assoc]
  refine convexity_of_fe_and_right_bounds (L₂ := L₂) (c₀ := c₀) (ε₀ := 1) hc₀ (by simp)
    (differentiable_halfIntegralL hN f) (isFiniteOrder_halfIntegralL hN f) ?_ ?_ ?_ hε
  · intro s hsim
    rw [one_mul, ← halfIntegralCompletedL_eq_mul_halfIntegralL hN f (ne_neg_nat_of_im_ne_zero hsim),
      halfIntegralCompletedL_functional_eq_slash hN f s]
    exact completed_eq_mul_uncompleted hc₀ (frickeCompletedL hN f)
      (ne_neg_nat_of_im_ne_zero (by simpa using hsim))
  · intro σ₂ hσ₂
    obtain ⟨M, hM, hbd⟩ := exists_right_halfplane_bound hA₁ f.periodic_comp_ofComplex f.holo
      f.zero_at_imInfty hbd₁ 0 hsN hσ₂
    refine ⟨M, hM, fun t ↦ ?_⟩; have ht := hbd ((σ₂ : ℂ) + (t : ℂ) * I) (by simp)
    rw [hker f] at ht; rw [halfIntegralL_def, halfIntegralCompletedL_def]; exact ht
  · intro σ₂ hσ₂
    obtain ⟨M, hM, hbd⟩ := exists_right_halfplane_bound hA₂
      (UpperHalfPlane.periodic_comp_ofComplex (f.frickeSlash_periodic_one hN))
      (mdiff_frickeSlash hN f.holo) (f.frickeSlash_zero_at_imInfty hN) hbd₂ 0 hsN hσ₂
    refine ⟨M, hM, fun t ↦ ?_⟩; have ht := hbd ((σ₂ : ℂ) - (t : ℂ) * I) (by simp)
    rw [hker (frickeSlash N k hN f)] at ht; dsimp [L₂]; rw [frickeCompletedL_def]; exact ht

/-- Polynomial growth bound for $L(s, f)$ on any closed vertical strip. -/
theorem exists_halfIntegralL_strip_bound {N k : ℕ} (hN : 1 ≤ N)
    (f : HalfIntegralCuspForm N k) (a b : ℝ) :
    ∃ C > 0, ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℂ, s.re ∈ Set.Icc a b →
      ‖halfIntegralL hN f s‖ ≤ C * (1 + |s.im|) ^ A :=
  strip_bound_of_convexity (exists_halfIntegralL_convexity_bound hN f) a b

end PaperLib.HalfIntegralModular
