/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Periodic Peetre Maximal Function and Fourth-Order Reproducing Kernel

Periodic Peetre maximal function on `UnitAddTorus (Fin d)` and its $L^p$-boundedness across the
full quasi-Banach range $1 / 2 < p \le \infty$:

1. `UnitAddTorus.peetreMax` with definitional unfolding, self-domination, shift inequality, and
   continuity.
2. Fourth-order smooth reproducing kernel with $(1 + 2^m \|t\|)^{-4}$ spatial decay and pointwise
   Peetre control of mixed partial derivatives (`mixedTrigDeriv`).
3. Nikolskii–Peetre maximal $L^p$ inequality (`eLpNorm_peetreMax_le`) and full-range periodic
   Bernstein inequality (`norm_trigPoly_le_eLpNorm_of_half_lt`) for $1 / 2 < p \le \infty$.

## Main declarations

* `UnitAddTorus.peetreMax`, `UnitAddTorus.le_peetreMax_mul`, `UnitAddTorus.norm_le_peetreMax`,
  `UnitAddTorus.peetreMax_nonneg`, `UnitAddTorus.continuous_peetreMax`.
* `UnitAddTorus.mixedTrigDeriv`, `UnitAddTorus.hasDerivAt_mixedTrigDeriv_update`,
  `UnitAddTorus.exists_norm_mixedTrigDeriv_le_peetreMax`,
  `UnitAddTorus.volume_unitAddCircle_closedBall`.
* `UnitAddTorus.eLpNorm_peetreMax_le`, `UnitAddTorus.norm_trigPoly_le_eLpNorm_of_half_lt`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Complex Filter Topology Set AddCircle
open scoped BigOperators ENNReal NNReal Real ComplexConjugate ContDiff

namespace UnitAddTorus

/-! ### 1. Periodic Peetre Maximal Function -/

private lemma cont_int {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma one_le_prod_peetreWeight {d : ℕ} (m : Fin d → ℕ)
    (x y : UnitAddTorus (Fin d)) :
    (1 : ℝ) ≤ ∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖x i - y i‖) ^ 2 := by
  simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin d)))
    (f := fun _ ↦ (1 : ℝ)) (g := fun i ↦ (1 + (2 : ℝ) ^ (m i) * ‖x i - y i‖) ^ 2)
    (fun _ _ ↦ zero_le_one) fun i _ ↦ by
      nlinarith [mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) (m i)) (norm_nonneg (x i - y i))]

/-- The **periodic Peetre maximal function** of `g : UnitAddTorus (Fin d) → ℂ` at dyadic scale
`m : Fin d → ℕ`:
`peetreMax m g x = ⨆ y, ‖g y‖ / ∏ i, (1 + 2^(m i) * ‖x i - y i‖)^2`. -/
def peetreMax {d : ℕ} (m : Fin d → ℕ) (g : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ⨆ y : UnitAddTorus (Fin d),
    ‖g y‖ / ∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖x i - y i‖) ^ 2

/-- Definitional unfolding of `UnitAddTorus.peetreMax`. -/
theorem peetreMax_def {d : ℕ} (m : Fin d → ℕ) (g : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) :
    peetreMax m g x =
      ⨆ y : UnitAddTorus (Fin d),
        ‖g y‖ / ∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖x i - y i‖) ^ 2 := rfl

/-- The Peetre maximal function of the zero function vanishes identically. -/
@[simp]
theorem peetreMax_zero {d : ℕ} (m : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :
    peetreMax m 0 x = 0 := by
  simp [peetreMax_def]

private lemma bddAbove_peetreQuot {d : ℕ} (m : Fin d → ℕ) {g : UnitAddTorus (Fin d) → ℂ}
    (hg : Continuous g) (x : UnitAddTorus (Fin d)) :
    BddAbove (Set.range fun y : UnitAddTorus (Fin d) ↦
      ‖g y‖ / ∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖x i - y i‖) ^ 2) := by
  refine ⟨‖(⟨g, hg⟩ : C(UnitAddTorus (Fin d), ℂ))‖, ?_⟩; rintro _ ⟨y, rfl⟩
  exact (div_le_self (norm_nonneg _) (one_le_prod_peetreWeight m x y)).trans
    ((⟨g, hg⟩ : C(UnitAddTorus (Fin d), ℂ)).norm_coe_le_norm y)

/-- Pointwise lower bound on `peetreMax` for continuous `g`. -/
theorem le_peetreMax_mul {d : ℕ} (m : Fin d → ℕ) {g : UnitAddTorus (Fin d) → ℂ}
    (hg : Continuous g) (x y : UnitAddTorus (Fin d)) :
    ‖g y‖ ≤
      peetreMax m g x * ∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖x i - y i‖) ^ 2 := by
  rw [← div_le_iff₀ (Finset.prod_pos fun i _ ↦ by positivity), peetreMax_def]
  exact le_ciSup (bddAbove_peetreQuot m hg x) y

/-- Pointwise self-domination `‖g x‖ ≤ peetreMax m g x` for continuous `g`. -/
theorem norm_le_peetreMax {d : ℕ} (m : Fin d → ℕ) {g : UnitAddTorus (Fin d) → ℂ}
    (hg : Continuous g) (x : UnitAddTorus (Fin d)) : ‖g x‖ ≤ peetreMax m g x := by
  simpa using le_peetreMax_mul m hg x x

/-- Nonnegativity of `peetreMax` for continuous `g`. -/
theorem peetreMax_nonneg {d : ℕ} (m : Fin d → ℕ) {g : UnitAddTorus (Fin d) → ℂ}
    (hg : Continuous g) (x : UnitAddTorus (Fin d)) : 0 ≤ peetreMax m g x :=
  (norm_nonneg (g x)).trans (norm_le_peetreMax m hg x)

/-- Continuity of `peetreMax m g` when `g` is continuous. -/
theorem continuous_peetreMax {d : ℕ} (m : Fin d → ℕ) {g : UnitAddTorus (Fin d) → ℂ}
    (hg : Continuous g) : Continuous (peetreMax m g) := by
  let F : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) → ℝ := fun p ↦
    ‖g p.2‖ / ∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖p.1 i - p.2 i‖) ^ 2
  have hF_cont : Continuous F := (hg.comp continuous_snd).norm.div (by fun_prop)
    fun _ ↦ ne_of_gt (Finset.prod_pos fun _ _ ↦ by positivity)
  have hF_uc := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF_cont)
  rw [Metric.continuous_iff]; intro x ε hε
  obtain ⟨δ, hδ, hclose⟩ := hF_uc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x' hx' ↦ (Real.dist_eq _ _ ▸ abs_lt).mpr ?_⟩
  have hstep (a b : UnitAddTorus (Fin d)) (hab : dist a b < δ) :
      peetreMax m g a - peetreMax m g b ≤ ε / 2 := by
    rw [sub_le_iff_le_add, peetreMax_def]; refine ciSup_le fun y ↦ ?_
    have hxy := abs_lt.mp (Real.dist_eq _ _ ▸ hclose (by simp [Prod.dist_eq, hab] :
      dist (a, y) (b, y) < δ))
    have hy : F (b, y) ≤ peetreMax m g b := le_ciSup (bddAbove_peetreQuot m hg b) y
    dsimp only [F] at hxy hy; linarith
  exact ⟨by linarith [hstep x x' (dist_comm x x' ▸ hx')], by linarith [hstep x' x hx']⟩

/-! ### 2. Fourth-Order Smooth Cutoff Kernel and Derivative Control -/

private lemma one_add_scale_norm_sub_le (m : ℕ) (x w u : UnitAddCircle) :
    1 + (2 : ℝ) ^ m * ‖x - u‖ ≤
      (1 + (2 : ℝ) ^ m * ‖x - w‖) * (1 + (2 : ℝ) ^ m * ‖w - u‖) := by
  have htri : ‖x - u‖ ≤ ‖x - w‖ + ‖w - u‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (x - w) (w - u)
  have h2m : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  nlinarith [mul_nonneg h2m (norm_nonneg (x - w)), mul_nonneg h2m (norm_nonneg (w - u)),
    mul_le_mul_of_nonneg_left htri h2m]

private lemma four_mul_norm_le_norm_fourier_one_sub_one (t : UnitAddCircle) :
    4 * ‖t‖ ≤ ‖fourier 1 t - 1‖ := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  set x : ℝ := r - round r; have hx_abs : |x| ≤ 1 / 2 := abs_sub_round r
  have hround0 : (((round r : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨round r, by simp⟩
  have hx_coe : (x : UnitAddCircle) = (r : UnitAddCircle) := by
    dsimp only [x]; rw [QuotientAddGroup.mk_sub, hround0, sub_zero]
  rw [UnitAddCircle.norm_eq, ← hx_coe, fourier_coe_apply,
    show (2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) / (1 : ℝ)) =
      (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hnsq : ‖(Real.cos (2 * Real.pi * x) : ℂ) +
      (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I - 1‖ ^ 2 =
      (2 * Real.sin (Real.pi * x)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im]
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul, Real.sin_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
  have hnorm_eq := congrArg Real.sqrt hnsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs, abs_mul, abs_two] at hnorm_eq
  have hjordan := Real.mul_abs_le_abs_sin (x := Real.pi * x)
    (by rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
  rw [abs_mul, abs_of_pos Real.pi_pos] at hjordan
  have hmul : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by field_simp [Real.pi_pos.ne']
  linarith

private def peetreBump : ContDiffBump (0 : ℝ) := ⟨2, 4, by norm_num, by norm_num⟩

private def peetreSymbol (s : ℕ) (ξ : ℝ) : ℂ :=
  (2 * ↑Real.pi * Complex.I * (ξ : ℂ)) ^ s * (peetreBump ξ : ℂ)

private lemma peetreSymbol_eq_zero_of_four_le {s : ℕ} {ξ : ℝ} (hξ : 4 ≤ |ξ|) :
    peetreSymbol s ξ = 0 := by
  have hd : dist ξ 0 ≥ 4 := by simpa [Real.norm_eq_abs] using hξ
  simp [peetreSymbol, peetreBump.zero_of_le_dist hd]

private lemma contDiff_peetreSymbol_re_im (s : ℕ) :
    ContDiff ℝ ∞ (fun ξ ↦ (peetreSymbol s ξ).re) ∧
      ContDiff ℝ ∞ (fun ξ ↦ (peetreSymbol s ξ).im) := by
  have hc : ContDiff ℝ ∞ (peetreSymbol s) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow s).mul
      (Complex.ofRealCLM.contDiff.comp peetreBump.contDiff)
  exact ⟨Complex.reCLM.contDiff.comp hc, Complex.imCLM.contDiff.comp hc⟩

private def peetreKernel (s m : ℕ) (t : UnitAddCircle) : ℂ :=
  ((2 : ℝ) ^ (m * s) : ℂ) *
    ∑ k ∈ Finset.Icc (-(4 * 2 ^ m : ℤ)) (4 * 2 ^ m : ℤ),
      peetreSymbol s ((k : ℝ) / (2 : ℝ) ^ m) * fourier k t

@[fun_prop]
private lemma continuous_peetreKernel (s m : ℕ) : Continuous (peetreKernel s m) := by
  unfold peetreKernel; fun_prop

private def iterBackDiff : ℕ → (ℤ → ℂ) → ℤ → ℂ
  | 0, a, k => a k
  | n + 1, a, k => iterBackDiff n a (k - 1) - iterBackDiff n a k

private lemma fourier_one_sub_one_mul_sum_Icc {a : ℤ → ℂ} {L : ℤ} (hL : 0 ≤ L)
    (hlo : a (-L - 1) = 0) (hhi : a L = 0) (t : UnitAddCircle) :
    (fourier 1 t - 1) * ∑ k ∈ Finset.Icc (-L) L, a k * fourier k t =
      ∑ k ∈ Finset.Icc (-L) L, (a (k - 1) - a k) * fourier k t := by
  have hterm (k : ℤ) : (fourier 1 t - 1) * (a k * fourier k t) =
      a k * fourier (k + 1) t - a k * fourier k t := by
    rw [show (fourier 1 t - 1) * (a k * fourier k t) =
      a k * (fourier 1 t * fourier k t) - a k * fourier k t by ring, ← fourier_add, add_comm]
  rw [Finset.mul_sum]; simp_rw [hterm, Finset.sum_sub_distrib]
  have hshift : ∑ k ∈ Finset.Icc (-L) L, a k * fourier (k + 1) t =
      ∑ k ∈ Finset.Icc (-L) L, a (k - 1) * fourier k t := by
    have hbij : ∑ k ∈ Finset.Icc (-L) (L - 1), a k * fourier (k + 1) t =
        ∑ m ∈ Finset.Icc (-L + 1) L, a (m - 1) * fourier m t :=
      Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hm; omega,
          by rw [Finset.mem_Icc] at hm; omega⟩, by omega⟩) (fun _ _ ↦ by simp)
    have h1 : Finset.Icc (-L) L = insert L (Finset.Icc (-L) (L - 1)) := by ext; simp; omega
    have h2 : Finset.Icc (-L) L = insert (-L) (Finset.Icc (-L + 1) L) := by ext; simp; omega
    conv_lhs => rw [h1, Finset.sum_insert (by simp), hhi, zero_mul, zero_add]
    conv_rhs => rw [h2, Finset.sum_insert (by simp), hlo, zero_mul, zero_add]
    exact hbij
  rw [hshift, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma iterBackDiff_eq_zero_of_outside {a : ℤ → ℂ} {R : ℤ}
    (ha : ∀ k, k < -R ∨ R < k → a k = 0) :
    ∀ (n : ℕ) (k : ℤ), k < -R ∨ R + n < k → iterBackDiff n a k = 0
  | 0, k, hk => ha k (by omega)
  | n + 1, k, hk => by
    simp [iterBackDiff, iterBackDiff_eq_zero_of_outside ha n (k - 1) (by omega),
      iterBackDiff_eq_zero_of_outside ha n k (by omega)]

private lemma fourier_one_sub_one_pow_mul_sum_Icc {a : ℤ → ℂ} {R : ℤ} (hR : 0 ≤ R)
    (ha : ∀ k, k < -R ∨ R < k → a k = 0) (n : ℕ) (t : UnitAddCircle) :
    (fourier 1 t - 1) ^ n * ∑ k ∈ Finset.Icc (-R) R, a k * fourier k t =
      ∑ k ∈ Finset.Icc (-(R + n)) (R + n), iterBackDiff n a k * fourier k t := by
  have hext : ∑ k ∈ Finset.Icc (-R) R, a k * fourier k t =
      ∑ k ∈ Finset.Icc (-(R + n)) (R + n), a k * fourier k t :=
    Finset.sum_subset (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) fun k _ hnot ↦ by
      have hout : k < -R ∨ R < k := by
        by_contra hc; exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [ha k hout, zero_mul]
  rw [hext]; set L : ℤ := R + n; have hL : 0 ≤ L := by omega
  have hstep : ∀ j ≤ n, (fourier 1 t - 1) ^ j * ∑ k ∈ Finset.Icc (-L) L, a k * fourier k t =
      ∑ k ∈ Finset.Icc (-L) L, iterBackDiff j a k * fourier k t := fun j hj ↦ by
    induction j with
    | zero => simp [iterBackDiff]
    | succ j ih =>
      rw [pow_succ', mul_assoc, ih (by omega), fourier_one_sub_one_mul_sum_Icc hL
        (iterBackDiff_eq_zero_of_outside ha j (-L - 1) (by omega))
        (iterBackDiff_eq_zero_of_outside ha j L (by omega))]; rfl
  exact hstep n le_rfl

private def realBackDiff (h : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, g, x => g x
  | n + 1, g, x => realBackDiff h n g (x - h) - realBackDiff h n g x

private lemma contDiff_realBackDiff (h : ℝ) :
    ∀ (n : ℕ) {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (realBackDiff h n g)
  | 0, _, hg => hg
  | n + 1, _, hg =>
    ((contDiff_realBackDiff h n hg).comp (contDiff_id.sub contDiff_const)).sub
      (contDiff_realBackDiff h n hg)

private lemma deriv_realBackDiff (h : ℝ) :
    ∀ (n : ℕ) {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ x,
      deriv (realBackDiff h n g) x = realBackDiff h n (deriv g) x
  | 0, _, _, _ => rfl
  | n + 1, g, hg, x => by
    have hd : Differentiable ℝ (realBackDiff h n g) :=
      (contDiff_infty_iff_deriv.mp (contDiff_realBackDiff h n hg)).1
    have hd1 : DifferentiableAt ℝ (fun y ↦ realBackDiff h n g (y - h)) x :=
      hd.differentiableAt.comp x (differentiableAt_id.sub (differentiableAt_const h))
    change deriv ((fun y ↦ realBackDiff h n g (y - h)) - realBackDiff h n g) x = _
    rw [deriv_sub hd1 hd.differentiableAt, deriv_comp_sub_const,
      deriv_realBackDiff h n hg (x - h), deriv_realBackDiff h n hg x]; rfl

private lemma abs_realBackDiff_le {h : ℝ} (hh : 0 ≤ h) :
    ∀ (n : ℕ) {g : ℝ → ℝ} {B : ℝ}, 0 ≤ B → ContDiff ℝ ∞ g →
      (∀ x, |iteratedDeriv n g x| ≤ B) → ∀ x, |realBackDiff h n g x| ≤ B * h ^ n
  | 0, g, B, _, _, hB, x => by simpa [realBackDiff, iteratedDeriv_zero] using hB x
  | n + 1, g, B, hB0, hg, hB, x => by
    have hbound_dg : ∀ y, |iteratedDeriv n (deriv g) y| ≤ B := fun y ↦ by
      rw [← iteratedDeriv_succ']; exact hB y
    have ih := abs_realBackDiff_le hh n hB0 (contDiff_infty_iff_deriv.mp hg).2 hbound_dg
    have hd : Differentiable ℝ (realBackDiff h n g) :=
      (contDiff_infty_iff_deriv.mp (contDiff_realBackDiff h n hg)).1
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.univ)
      (f := realBackDiff h n g) (C := B * h ^ n) (fun _ _ ↦ hd.differentiableAt)
      (fun y _ ↦ by rw [Real.norm_eq_abs, deriv_realBackDiff h n hg y]; exact ih y)
      convex_univ (mem_univ x) (mem_univ (x - h))
    simp only [Real.norm_eq_abs, sub_sub_cancel_left, abs_neg, abs_of_nonneg hh] at hmvt
    simpa [realBackDiff, pow_succ, mul_assoc] using hmvt

private lemma iterBackDiff_rescaled_eq (h : ℝ) (g : ℝ → ℂ) :
    ∀ (n : ℕ) (k : ℤ),
      iterBackDiff n (fun j : ℤ ↦ g (h * (j : ℝ))) k =
        (realBackDiff h n (fun x ↦ (g x).re) (h * (k : ℝ)) : ℂ) +
          Complex.I * (realBackDiff h n (fun x ↦ (g x).im) (h * (k : ℝ)) : ℂ)
  | 0, k => by simp only [iterBackDiff, realBackDiff]; rw [mul_comm Complex.I, Complex.re_add_im]
  | n + 1, k => by
    simp only [iterBackDiff, realBackDiff]
    rw [iterBackDiff_rescaled_eq h g n (k - 1), iterBackDiff_rescaled_eq h g n k]
    simp only [Int.cast_sub, Int.cast_one, show h * ((k : ℝ) - 1) = h * (k : ℝ) - h by ring]
    push_cast; ring

private lemma exists_abs_iteratedDeriv_le_of_eq_zero_outside {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hout : ∀ x, 4 ≤ |x| → g x = 0) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |iteratedDeriv n g x| ≤ B := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-5 : ℝ) 5) (hg.continuous_iteratedDeriv n (by simp)).continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc (-5 : ℝ) 5
  · exact (Real.norm_eq_abs _ ▸ hC x hx).trans (le_max_right _ _)
  · have heq : g =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx; rcases hx with hlt | hgt
      · filter_upwards [Iio_mem_nhds (by linarith : x < -4)] with y (hy : y < -4)
        exact hout y (by rw [abs_of_neg (by linarith)]; linarith)
      · filter_upwards [Ioi_mem_nhds (by linarith : 4 < x)] with y (hy : 4 < y)
        exact hout y (by rw [abs_of_pos (by linarith)]; linarith)
    rw [heq.iteratedDeriv_eq n, iteratedDeriv_const_zero, abs_zero]; exact le_max_left _ _

private lemma exists_peetreKernel_decay (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (t : UnitAddCircle),
      (1 + (2 : ℝ) ^ m * ‖t‖) ^ 4 * ‖peetreKernel s m t‖ ≤
        C * (2 : ℝ) ^ ((s + 1) * m) := by
  have hcd := contDiff_peetreSymbol_re_im s
  have hout_re : ∀ ξ, 4 ≤ |ξ| → (peetreSymbol s ξ).re = 0 := fun _ hξ ↦ by
    simp [peetreSymbol_eq_zero_of_four_le hξ]
  have hout_im : ∀ ξ, 4 ≤ |ξ| → (peetreSymbol s ξ).im = 0 := fun _ hξ ↦ by
    simp [peetreSymbol_eq_zero_of_four_le hξ]
  obtain ⟨B₀re, _, hB₀re⟩ := exists_abs_iteratedDeriv_le_of_eq_zero_outside hcd.1 hout_re 0
  obtain ⟨B₀im, _, hB₀im⟩ := exists_abs_iteratedDeriv_le_of_eq_zero_outside hcd.2 hout_im 0
  obtain ⟨B₄re, hB₄re0, hB₄re⟩ :=
    exists_abs_iteratedDeriv_le_of_eq_zero_outside hcd.1 hout_re 4
  obtain ⟨B₄im, hB₄im0, hB₄im⟩ :=
    exists_abs_iteratedDeriv_le_of_eq_zero_outside hcd.2 hout_im 4
  simp only [iteratedDeriv_zero] at hB₀re hB₀im
  set M₀ : ℝ := max 1 (B₀re + B₀im); set M₄ : ℝ := max 1 (B₄re + B₄im)
  have hM₀_pos : 0 < M₀ := lt_max_of_lt_left one_pos
  have hM₄_pos : 0 < M₄ := lt_max_of_lt_left one_pos
  have hsym_le (ξ : ℝ) : ‖peetreSymbol s ξ‖ ≤ M₀ := by
    have htri :
        ‖peetreSymbol s ξ‖ ≤ |(peetreSymbol s ξ).re| + |(peetreSymbol s ξ).im| := by
      rw [← Complex.re_add_im (peetreSymbol s ξ)]
      exact (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
    exact htri.trans ((add_le_add (hB₀re ξ) (hB₀im ξ)).trans (le_max_right _ _))
  refine ⟨8 * (9 * M₀ + 17 * M₄), by positivity, fun m t ↦ ?_⟩
  set h : ℝ := ((2 : ℝ) ^ m)⁻¹; have hh_pos : 0 < h := by positivity
  let a : ℤ → ℂ := fun k ↦ peetreSymbol s (h * (k : ℝ))
  have ha_eq (k : ℤ) : peetreSymbol s ((k : ℝ) / (2 : ℝ) ^ m) = a k := by
    dsimp only [a, h]; rw [div_eq_inv_mul]
  set S : ℂ := ∑ k ∈ Finset.Icc (-(4 * 2 ^ m : ℤ)) (4 * 2 ^ m : ℤ), a k * fourier k t
  have hK_eq : ‖peetreKernel s m t‖ = (2 : ℝ) ^ (m * s) * ‖S‖ := by
    unfold peetreKernel; simp_rw [ha_eq]
    rw [← Complex.ofReal_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2m_int_pos : (0 : ℤ) < (2 : ℤ) ^ m := pow_pos (by decide) m
  have h2m_cast : ((2 ^ m : ℕ) : ℤ) = (2 : ℤ) ^ m := Nat.cast_pow 2 m
  have hS_sup : ‖S‖ ≤ 9 * M₀ * (2 : ℝ) ^ m := by
    have hcard_nat : (Finset.Icc (-(4 * 2 ^ m : ℤ)) (4 * 2 ^ m : ℤ)).card = 8 * 2 ^ m + 1 := by
      rw [Int.card_Icc]; omega
    have hcard : ((Finset.Icc (-(4 * 2 ^ m : ℤ)) (4 * 2 ^ m : ℤ)).card : ℝ) ≤
        9 * (2 : ℝ) ^ m := by
      rw [hcard_nat]; push_cast; linarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := m)]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ M₀) fun k _ ↦ ?_).trans ?_)
    · rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]; exact hsym_le _
    · rw [Finset.sum_const, nsmul_eq_mul]; nlinarith [hM₀_pos]
  have ha_out : ∀ k : ℤ, k < -(4 * 2 ^ m : ℤ) ∨ (4 * 2 ^ m : ℤ) < k → a k = 0 :=
    fun k hk ↦ by
      dsimp only [a, h]; apply peetreSymbol_eq_zero_of_four_le
      rw [abs_mul, abs_of_pos hh_pos, ← Int.cast_abs]
      have hk_ge : (4 * (2 : ℤ) ^ m : ℤ) ≤ |k| := by
        rcases hk with _ | _ <;> [rw [abs_of_neg (by omega)]; rw [abs_of_pos (by omega)]] <;> omega
      calc (4 : ℝ) = ((2 : ℝ) ^ m)⁻¹ * (4 * (2 : ℝ) ^ m) := by field_simp
        _ ≤ ((2 : ℝ) ^ m)⁻¹ * (|k| : ℤ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hk_ge) hh_pos.le
  have hS_decay : ((2 : ℝ) ^ m * ‖t‖) ^ 4 * ‖S‖ ≤ 17 * M₄ * (2 : ℝ) ^ m := by
    have hsbp := fourier_one_sub_one_pow_mul_sum_Icc (R := (4 * 2 ^ m : ℤ)) (by omega) ha_out 4 t
    have hdiff_le (k : ℤ) : ‖iterBackDiff 4 a k‖ ≤ M₄ * h ^ 4 := by
      rw [iterBackDiff_rescaled_eq h (peetreSymbol s) 4 k]
      have hre := abs_realBackDiff_le hh_pos.le 4 hB₄re0 hcd.1 hB₄re (h * (k : ℝ))
      have him := abs_realBackDiff_le hh_pos.le 4 hB₄im0 hcd.2 hB₄im (h * (k : ℝ))
      refine ((norm_add_le _ _).trans_eq (by simp [Complex.norm_real])).trans
        ((add_le_add hre him).trans ?_)
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    set I₄ := Finset.Icc (-((4 * 2 ^ m : ℤ) + (4 : ℕ))) ((4 * 2 ^ m : ℤ) + (4 : ℕ))
    have hrhs_le :
        ‖∑ k ∈ I₄, iterBackDiff 4 a k * fourier k t‖ ≤ 17 * M₄ * h ^ 3 := by
      have hcard_nat : I₄.card = 8 * 2 ^ m + 9 := by rw [Int.card_Icc]; omega
      have hcard : (I₄.card : ℝ) ≤ 17 * (2 : ℝ) ^ m := by
        rw [hcard_nat]; push_cast; linarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := m)]
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ M₄ * h ^ 4) fun k _ ↦ ?_).trans ?_)
      · rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]; exact hdiff_le k
      · rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
          (by dsimp only [h]; field_simp)
    have hjord : (4 * ‖t‖) ^ 4 * ‖S‖ ≤ 17 * M₄ * h ^ 3 :=
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (four_mul_norm_le_norm_fourier_one_sub_one t) 4)
        (norm_nonneg _)).trans (by rw [← norm_pow, ← norm_mul]; exact hsbp ▸ hrhs_le)
    calc ((2 : ℝ) ^ m * ‖t‖) ^ 4 * ‖S‖
        = (((2 : ℝ) ^ m) ^ 4 / 256) * ((4 * ‖t‖) ^ 4 * ‖S‖) := by ring
      _ ≤ (((2 : ℝ) ^ m) ^ 4 / 256) * (17 * M₄ * h ^ 3) :=
          mul_le_mul_of_nonneg_left hjord (by positivity)
      _ = (17 / 256) * M₄ * (2 : ℝ) ^ m := by dsimp only [h]; field_simp
      _ ≤ 17 * M₄ * (2 : ℝ) ^ m := by nlinarith [hM₄_pos, pow_pos (two_pos (α := ℝ)) m]
  have h1u4 (u : ℝ) (hu : 0 ≤ u) : (1 + u) ^ 4 ≤ 8 * (1 + u ^ 4) := by
    have h2 : (1 + u) ^ 2 ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_nonneg (1 - u)]
    have h4 := pow_le_pow_left₀ (by positivity) h2 2
    nlinarith [sq_nonneg (1 - u ^ 2)]
  rw [hK_eq]
  calc (1 + (2 : ℝ) ^ m * ‖t‖) ^ 4 * ((2 : ℝ) ^ (m * s) * ‖S‖)
      ≤ 8 * (1 + ((2 : ℝ) ^ m * ‖t‖) ^ 4) * ((2 : ℝ) ^ (m * s) * ‖S‖) :=
        mul_le_mul_of_nonneg_right (h1u4 _ (by positivity)) (by positivity)
    _ = 8 * (2 : ℝ) ^ (m * s) * (‖S‖ + ((2 : ℝ) ^ m * ‖t‖) ^ 4 * ‖S‖) := by ring
    _ ≤ 8 * (2 : ℝ) ^ (m * s) * (9 * M₀ * (2 : ℝ) ^ m + 17 * M₄ * (2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (add_le_add hS_sup hS_decay) (by positivity)
    _ = 8 * (9 * M₀ + 17 * M₄) * (2 : ℝ) ^ ((s + 1) * m) := by
        rw [show (s + 1) * m = m * s + m by ring, pow_add]; ring

private lemma fourierCoeff_peetreKernel_eq {s m : ℕ} {n : ℤ}
    (hn : -(2 ^ (m + 1) : ℤ) ≤ n ∧ n ≤ (2 ^ (m + 1) : ℤ)) :
    fourierCoeff (peetreKernel s m) n = (2 * ↑Real.pi * Complex.I * (n : ℂ)) ^ s := by
  have hortho (r : ℤ) :
      ∫ t : UnitAddCircle, fourier (-n) t • fourier r t ∂AddCircle.haarAddCircle =
        if r = n then (1 : ℂ) else 0 := by
    have h := orthonormal_iff_ite.mp (orthonormal_fourier (T := 1)) n r
    rw [ContinuousMap.inner_toLp] at h
    have h' : ∫ x : UnitAddCircle, fourier r x * conj (fourier n x) ∂AddCircle.haarAddCircle =
        if n = r then (1 : ℂ) else 0 := by simpa [RCLike.inner_apply] using h
    rw [show (fun t : UnitAddCircle ↦ fourier r t * conj (fourier n t)) =
      fun t ↦ fourier (-n) t • fourier r t from
      funext fun t ↦ by rw [← fourier_neg, smul_eq_mul, mul_comm]] at h'
    rw [h']; by_cases hnr : n = r <;> simp [hnr, Ne.symm]
  simp only [fourierCoeff, peetreKernel, smul_eq_mul]
  rw [show (fun t : UnitAddCircle ↦ fourier (-n) t * (((2 : ℝ) ^ (m * s) : ℂ) *
        ∑ k ∈ Finset.Icc (-(4 * 2 ^ m : ℤ)) (4 * 2 ^ m : ℤ),
          peetreSymbol s ((k : ℝ) / (2 : ℝ) ^ m) * fourier k t)) =
      fun t ↦ ((2 : ℝ) ^ (m * s) : ℂ) *
        ∑ k ∈ Finset.Icc (-(4 * 2 ^ m : ℤ)) (4 * 2 ^ m : ℤ),
          peetreSymbol s ((k : ℝ) / (2 : ℝ) ^ m) * (fourier (-n) t • fourier k t) from
    funext fun t ↦ by simp only [smul_eq_mul, Finset.mul_sum]; congr 1; ext k; ring,
    integral_const_mul, integral_finsetSum _ (fun _ _ ↦ cont_int (by fun_prop))]
  simp_rw [integral_const_mul, hortho]
  have hn_mem : n ∈ Finset.Icc (-(4 * 2 ^ m : ℤ)) (4 * 2 ^ m : ℤ) := by
    rw [Finset.mem_Icc]; have : (2 ^ (m + 1) : ℤ) ≤ 4 * 2 ^ m := by rw [pow_succ]; omega
    omega
  rw [Finset.sum_eq_single n (fun k _ hkn ↦ by simp [hkn]) (fun hnot ↦ absurd hn_mem hnot)]
  simp only [↓reduceIte, mul_one, peetreSymbol]
  have hbump : peetreBump ((n : ℝ) / (2 : ℝ) ^ m) = 1 := by
    apply peetreBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    change |(n : ℝ) / (2 : ℝ) ^ m| ≤ 2
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [abs_div, abs_of_pos h2m_pos, div_le_iff₀ h2m_pos]
    have habs : |(n : ℝ)| ≤ ((2 ^ (m + 1) : ℤ) : ℝ) :=
      abs_le.mpr ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
    refine habs.trans_eq ?_; push_cast [pow_succ]; ring
  rw [hbump, Complex.ofReal_one, mul_one,
    show ((2 : ℝ) ^ (m * s) : ℂ) = (((2 : ℝ) ^ m : ℂ)) ^ s by push_cast [pow_mul]; rfl,
    ← mul_pow]
  congr 1
  have h2m : ((2 : ℝ) ^ m : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (two_pos (α := ℝ)) m).ne'
  push_cast; field_simp [h2m]

private lemma integral_peetreWeight_rpow_le {γ : ℝ} (hγ : 1 < γ) (m : ℕ) :
    ∫ t : UnitAddCircle, (2 : ℝ) ^ m / (1 + (2 : ℝ) ^ m * ‖t‖) ^ γ ≤
      2 * (γ / (γ - 1)) := by
  have hγ0 : 0 ≤ γ := by linarith
  let f : UnitAddCircle → ℝ := fun t ↦ (2 : ℝ) ^ m / (1 + (2 : ℝ) ^ m * ‖t‖) ^ γ
  rw [← UnitAddCircle.intervalIntegral_preimage (-1 / 2) f,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring]
  have hcongr : ∫ x in (-1 / 2 : ℝ)..(1 / 2), f (x : UnitAddCircle) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), (2 : ℝ) ^ m / (1 + (2 : ℝ) ^ m * |x|) ^ γ := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hx
    dsimp only [f]
    have hx_abs : |x| ≤ |1| / 2 := by
      rw [abs_one]; exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hx_abs]
  rw [hcongr]
  let g : ℝ → ℝ := fun x ↦ (2 : ℝ) ^ m / (1 + (2 : ℝ) ^ m * |x|) ^ γ
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    (continuous_const.div
      ((continuous_const.add (continuous_const.mul continuous_abs)).rpow_const
        fun _ ↦ Or.inr hγ0)
      fun x ↦ ne_of_gt (Real.rpow_pos_of_pos (by
        change 0 < 1 + (2 : ℝ) ^ m * |x|; positivity) _)).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int (-1 / 2) 0) (hg_int 0 (1 / 2))]
  have hsymm : ∫ x in (-1 / 2 : ℝ)..0, g x = ∫ x in (0 : ℝ)..(1 / 2), g x := by
    have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := (-1 / 2 : ℝ)) (b := 0)
    have hneg_eq : (fun x : ℝ ↦ g (-x)) = g := funext fun x ↦ by dsimp only [g]; rw [abs_neg]
    rw [hneg_eq, neg_zero, show -(-1 / 2 : ℝ) = 1 / 2 by ring] at hcomp
    exact hcomp
  rw [hsymm, ← two_mul]
  have hpos_eq : ∫ x in (0 : ℝ)..(1 / 2), g x =
      ∫ s in (1 : ℝ)..(1 + (2 : ℝ) ^ m / 2), s ^ (-γ) := by
    have h1 : ∫ x in (0 : ℝ)..(1 / 2), g x =
        ∫ x in (0 : ℝ)..(1 / 2), (2 : ℝ) ^ m * (1 + (2 : ℝ) ^ m * x) ^ (-γ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      have hx0 : 0 ≤ x := hx.1
      dsimp only [g]
      rw [abs_of_nonneg hx0, Real.rpow_neg
        (by linarith [mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) m) hx0]), div_eq_mul_inv]
    rw [h1, intervalIntegral.integral_const_mul]
    have hmul := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ ↦ (1 + u) ^ (-γ)) (a := (0 : ℝ)) (b := 1 / 2)
      (c := (2 : ℝ) ^ m) (by positivity)
    rw [mul_zero, smul_eq_mul, mul_one_div] at hmul
    have hcancel : (2 : ℝ) ^ m *
        ∫ x in (0 : ℝ)..(1 / 2), (1 + (2 : ℝ) ^ m * x) ^ (-γ) =
        ∫ u in (0 : ℝ)..((2 : ℝ) ^ m / 2), (1 + u) ^ (-γ) := by
      rw [hmul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [hcancel]
    have hadd := intervalIntegral.integral_comp_add_left (f := fun s : ℝ ↦ s ^ (-γ))
      (a := (0 : ℝ)) (b := (2 : ℝ) ^ m / 2) 1
    rwa [add_zero] at hadd
  have h1le : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ m / 2 := by
    linarith [div_nonneg (pow_nonneg (zero_le_two (α := ℝ)) m) (zero_le_two (α := ℝ))]
  rw [hpos_eq, integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
    rw [uIcc_of_le h1le] at h0; linarith [h0.1]⟩)]
  have htop_nn : 0 ≤ (1 + (2 : ℝ) ^ m / 2) ^ (-γ + 1) :=
    Real.rpow_nonneg (by positivity) _
  have hden_neg : -γ + 1 < 0 := by linarith
  have hsub : ((1 + (2 : ℝ) ^ m / 2) ^ (-γ + 1) - (1 : ℝ) ^ (-γ + 1)) / (-γ + 1) =
      (1 - (1 + (2 : ℝ) ^ m / 2) ^ (-γ + 1)) / (γ - 1) := by
    rw [Real.one_rpow]
    field_simp [hden_neg.ne, (by linarith : γ - 1 ≠ 0)]; ring
  have hub : (1 - (1 + (2 : ℝ) ^ m / 2) ^ (-γ + 1)) / (γ - 1) ≤ 1 / (γ - 1) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have h1 : 1 / (γ - 1) ≤ γ / (γ - 1) :=
    div_le_div_of_nonneg_right hγ.le (by linarith)
  linarith

/-- Mixed Fourier partial derivative of order `α : Fin d → ℕ` of a trigonometric polynomial
supported in `mixedFreqBox m`. -/
def mixedTrigDeriv {d : ℕ} (m α : Fin d → ℕ) (c : (Fin d → ℤ) → ℂ)
    (w : UnitAddTorus (Fin d)) : ℂ :=
  ∑ n ∈ mixedFreqBox m, c n *
    (∏ i : Fin d, (2 * ↑Real.pi * Complex.I * (n i : ℂ)) ^ (α i)) * mFourier n w

/-- Definitional unfolding of `UnitAddTorus.mixedTrigDeriv`. -/
theorem mixedTrigDeriv_def {d : ℕ} (m α : Fin d → ℕ) (c : (Fin d → ℤ) → ℂ)
    (w : UnitAddTorus (Fin d)) :
    mixedTrigDeriv m α c w =
      ∑ n ∈ mixedFreqBox m, c n *
        (∏ i : Fin d, (2 * ↑Real.pi * Complex.I * (n i : ℂ)) ^ (α i)) * mFourier n w := rfl

@[simp]
theorem mixedTrigDeriv_zero_order {d : ℕ} (m : Fin d → ℕ) (c : (Fin d → ℤ) → ℂ)
    (w : UnitAddTorus (Fin d)) :
    mixedTrigDeriv m 0 c w = ∑ n ∈ mixedFreqBox m, c n * mFourier n w := by
  simp [mixedTrigDeriv_def]

@[fun_prop]
theorem continuous_mixedTrigDeriv {d : ℕ} (m α : Fin d → ℕ) (c : (Fin d → ℤ) → ℂ) :
    Continuous (mixedTrigDeriv m α c) := by
  unfold mixedTrigDeriv; fun_prop

/-- Directional derivative of `mixedTrigDeriv` along coordinate `i₀`. -/
theorem hasDerivAt_mixedTrigDeriv_update {d : ℕ} (m α : Fin d → ℕ)
    (c : (Fin d → ℤ) → ℂ) (w : UnitAddTorus (Fin d)) (i₀ : Fin d) (z : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ mixedTrigDeriv m α c (Function.update w i₀ (r : UnitAddCircle)))
      (mixedTrigDeriv m (fun i ↦ α i + if i = i₀ then 1 else 0) c
        (Function.update w i₀ (z : UnitAddCircle))) z := by
  have hterm (n : Fin d → ℤ) :
      HasDerivAt
        (fun r : ℝ ↦ c n *
          (∏ i : Fin d, (2 * ↑Real.pi * Complex.I * (n i : ℂ)) ^ (α i)) *
          mFourier n (Function.update w i₀ (r : UnitAddCircle)))
        (c n * (∏ i : Fin d, (2 * ↑Real.pi * Complex.I * (n i : ℂ)) ^
            (α i + if i = i₀ then 1 else 0)) *
          mFourier n (Function.update w i₀ (z : UnitAddCircle))) z := by
    have hprod_eq (r : ℝ) : mFourier n (Function.update w i₀ (r : UnitAddCircle)) =
        (∏ k ∈ Finset.univ.erase i₀, fourier (n k) (w k)) *
          Complex.exp ((2 * ↑Real.pi * Complex.I * (n i₀ : ℂ)) * (r : ℂ)) := by
      change ∏ k : Fin d, fourier (n k) (Function.update w i₀ (r : UnitAddCircle) k) = _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), mul_comm]; congr 1
      · exact Finset.prod_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      · rw [Function.update_self, fourier_coe_apply]; congr 1; push_cast; ring
    have hlin :
        HasDerivAt (fun r : ℝ ↦ (2 * ↑Real.pi * Complex.I * (n i₀ : ℂ)) * (r : ℂ))
          ((2 * ↑Real.pi * Complex.I * (n i₀ : ℂ)) * 1) z :=
      (Complex.ofRealCLM.hasDerivAt).const_mul _
    have hexp_d : HasDerivAt
        (fun r : ℝ ↦ Complex.exp ((2 * ↑Real.pi * Complex.I * (n i₀ : ℂ)) * (r : ℂ)))
        (Complex.exp ((2 * ↑Real.pi * Complex.I * (n i₀ : ℂ)) * (z : ℂ)) *
          (2 * ↑Real.pi * Complex.I * (n i₀ : ℂ))) z := by
      simpa only [mul_one] using hlin.cexp
    have hd1 := hexp_d.const_mul
      (c n * (∏ i : Fin d, (2 * ↑Real.pi * Complex.I * (n i : ℂ)) ^ (α i)) *
        (∏ k ∈ Finset.univ.erase i₀, fourier (n k) (w k)))
    have hfun :
        (fun r : ℝ ↦ c n *
          (∏ i : Fin d, (2 * ↑Real.pi * Complex.I * (n i : ℂ)) ^ (α i)) *
          mFourier n (Function.update w i₀ (r : UnitAddCircle))) = fun r : ℝ ↦
        c n * (∏ i : Fin d, (2 * ↑Real.pi * Complex.I * (n i : ℂ)) ^ (α i)) *
          (∏ k ∈ Finset.univ.erase i₀, fourier (n k) (w k)) *
          Complex.exp ((2 * ↑Real.pi * Complex.I * (n i₀ : ℂ)) * (r : ℂ)) :=
      funext fun r ↦ by rw [hprod_eq r]; ring
    rw [hfun]; convert hd1 using 1
    have hshift : ∏ i : Fin d, (2 * ↑Real.pi * Complex.I * (n i : ℂ)) ^
        (α i + if i = i₀ then 1 else 0) =
        (∏ i : Fin d, (2 * ↑Real.pi * Complex.I * (n i : ℂ)) ^ (α i)) *
          (2 * ↑Real.pi * Complex.I * (n i₀ : ℂ)) := by
      simp_rw [pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single i₀ (fun i _ hi ↦ by simp [hi])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      simp
    rw [hshift, hprod_eq z]; ring
  simpa only [mixedTrigDeriv] using HasDerivAt.fun_sum (u := mixedFreqBox m) fun n _ ↦ hterm n

private lemma mixedTrigDeriv_eq_integral_peetreKernel {d : ℕ} (m α : Fin d → ℕ)
    (c : (Fin d → ℤ) → ℂ) (w : UnitAddTorus (Fin d)) :
    mixedTrigDeriv m α c w = ∫ u : UnitAddTorus (Fin d),
      (∏ i : Fin d, peetreKernel (α i) (m i) (w i - u i)) *
        (∑ n ∈ mixedFreqBox m, c n * mFourier n u) := by
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun _ _ ↦ cont_int (by fun_prop)]
  unfold mixedTrigDeriv
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [show (fun u : UnitAddTorus (Fin d) ↦
      (∏ i : Fin d, peetreKernel (α i) (m i) (w i - u i)) * (c n * mFourier n u)) =
      fun u ↦ c n * ∏ i : Fin d,
        (peetreKernel (α i) (m i) (w i - u i) * fourier (n i) (u i)) from
    funext fun u ↦ by rw [Finset.prod_mul_distrib]; change _ = c n * (_ * mFourier n u); ring,
    integral_const_mul, mul_assoc]
  congr 1
  change (∏ i : Fin d, _) * ∏ i : Fin d, fourier (n i) (w i) =
    ∫ u : Fin d → UnitAddCircle,
      ∏ i : Fin d, (peetreKernel (α i) (m i) (w i - u i) * fourier (n i) (u i))
  rw [← Finset.prod_mul_distrib, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (i : Fin d) (t : UnitAddCircle) ↦
      peetreKernel (α i) (m i) (w i - t) * fourier (n i) t)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; symm
  rw [← integral_sub_left_eq_self
      (fun t : UnitAddCircle ↦
        peetreKernel (α i) (m i) (w i - t) * fourier (n i) t) volume (w i),
    show (fun v : UnitAddCircle ↦ peetreKernel (α i) (m i) (w i - (w i - v)) *
        fourier (n i) (w i - v)) =
      fun v ↦ fourier (n i) (w i) * (fourier (-(n i)) v • peetreKernel (α i) (m i) v) from
      funext fun v ↦ by
        rw [sub_sub_cancel, fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg,
          AddCircle.toCircle_add, ← neg_zsmul, Circle.coe_mul, ← fourier_apply,
          ← fourier_apply, smul_eq_mul]; ring,
    integral_const_mul,
    show (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle by
      simp [AddCircle.volume_eq_smul_haarAddCircle]]
  change fourier (n i) (w i) * fourierCoeff (peetreKernel (α i) (m i)) (n i) = _
  rw [fourierCoeff_peetreKernel_eq ((mem_mixedFreqBox.mp hn) i), mul_comm]

/-- Pointwise Peetre maximal bound for mixed partial derivatives of order `α i ≤ 2` of any
trigonometric polynomial supported in `mixedFreqBox m`. -/
theorem exists_norm_mixedTrigDeriv_le_peetreMax :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {d : ℕ} (m α : Fin d → ℕ), (∀ i, α i ≤ 2) →
      ∀ (c : (Fin d → ℤ) → ℂ) (x w : UnitAddTorus (Fin d)),
        ‖mixedTrigDeriv m α c w‖ ≤
          K ^ d * (∏ i : Fin d, (2 : ℝ) ^ (α i * m i)) *
            (∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖x i - w i‖) ^ 2) *
            peetreMax m (fun u ↦ ∑ n ∈ mixedFreqBox m, c n * mFourier n u) x := by
  obtain ⟨C₀, _, h0⟩ := exists_peetreKernel_decay 0
  obtain ⟨C₁, _, h1⟩ := exists_peetreKernel_decay 1
  obtain ⟨C₂, _, h2⟩ := exists_peetreKernel_decay 2
  set C : ℝ := max 1 (max C₀ (max C₁ C₂))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hdecay : ∀ s ≤ 2, ∀ (mi : ℕ) (t : UnitAddCircle),
      (1 + (2 : ℝ) ^ mi * ‖t‖) ^ 4 * ‖peetreKernel s mi t‖ ≤
        C * (2 : ℝ) ^ ((s + 1) * mi) := by
    intro s hs mi t
    have hCs : ∃ Cs ≤ C, (1 + (2 : ℝ) ^ mi * ‖t‖) ^ 4 * ‖peetreKernel s mi t‖ ≤
        Cs * (2 : ℝ) ^ ((s + 1) * mi) := by
      rcases s with _ | _ | _ | s
      · exact ⟨C₀, (le_max_left _ _).trans (le_max_right _ _), h0 mi t⟩
      · exact ⟨C₁, ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
          h1 mi t⟩
      · exact ⟨C₂, ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
          h2 mi t⟩
      · omega
    obtain ⟨Cs, hle, hb⟩ := hCs
    exact hb.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  refine ⟨4 * C, by linarith, fun {d} m α hα c x w ↦ ?_⟩
  set g : UnitAddTorus (Fin d) → ℂ := fun u ↦ ∑ n ∈ mixedFreqBox m, c n * mFourier n u
  have hg_cont : Continuous g := by fun_prop
  have h1d (i : Fin d) :
      ∫ v : UnitAddCircle,
        ‖peetreKernel (α i) (m i) v‖ * (1 + (2 : ℝ) ^ (m i) * ‖v‖) ^ 2 ≤
        (4 * C) * (2 : ℝ) ^ (α i * m i) := by
    have hpt (v : UnitAddCircle) :
        ‖peetreKernel (α i) (m i) v‖ * (1 + (2 : ℝ) ^ (m i) * ‖v‖) ^ 2 ≤
          C * (2 : ℝ) ^ (α i * m i) *
            ((2 : ℝ) ^ (m i) / (1 + (2 : ℝ) ^ (m i) * ‖v‖) ^ (2 : ℝ)) := by
      have hd := hdecay (α i) (hα i) (m i) v
      have hpos : 0 < (1 + (2 : ℝ) ^ (m i) * ‖v‖) ^ 2 := by positivity
      rw [show (α i + 1) * m i = α i * m i + m i by ring, pow_add] at hd
      rw [Real.rpow_two, mul_div_assoc', le_div_iff₀ hpos]
      calc ‖peetreKernel (α i) (m i) v‖ * (1 + (2 : ℝ) ^ (m i) * ‖v‖) ^ 2 *
              (1 + (2 : ℝ) ^ (m i) * ‖v‖) ^ 2
          = (1 + (2 : ℝ) ^ (m i) * ‖v‖) ^ 4 * ‖peetreKernel (α i) (m i) v‖ := by ring
        _ ≤ C * ((2 : ℝ) ^ (α i * m i) * (2 : ℝ) ^ (m i)) := hd
        _ = C * (2 : ℝ) ^ (α i * m i) * (2 : ℝ) ^ (m i) := by ring
    have hint1 : Integrable (fun v : UnitAddCircle ↦
        ‖peetreKernel (α i) (m i) v‖ * (1 + (2 : ℝ) ^ (m i) * ‖v‖) ^ 2) :=
      cont_int (by fun_prop)
    have hint2 : Integrable (fun v : UnitAddCircle ↦
        C * (2 : ℝ) ^ (α i * m i) *
          ((2 : ℝ) ^ (m i) / (1 + (2 : ℝ) ^ (m i) * ‖v‖) ^ (2 : ℝ))) :=
      cont_int (continuous_const.mul (continuous_const.div
        ((continuous_const.add (continuous_const.mul continuous_norm)).rpow_const
          fun _ ↦ Or.inr (by norm_num))
        fun _ ↦ ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)))
    refine (integral_mono hint1 hint2 hpt).trans ?_
    rw [integral_const_mul]
    have hInt := integral_peetreWeight_rpow_le (γ := 2) (by norm_num) (m i)
    rw [show (2 : ℝ) * (2 / (2 - 1)) = 4 by norm_num] at hInt
    calc C * (2 : ℝ) ^ (α i * m i) *
          ∫ a : UnitAddCircle, (2 : ℝ) ^ (m i) / (1 + (2 : ℝ) ^ (m i) * ‖a‖) ^ (2 : ℝ)
        ≤ C * (2 : ℝ) ^ (α i * m i) * 4 :=
          mul_le_mul_of_nonneg_left hInt (by positivity)
      _ = (4 * C) * (2 : ℝ) ^ (α i * m i) := by ring
  rw [mixedTrigDeriv_eq_integral_peetreKernel]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpoint (u : UnitAddTorus (Fin d)) :
      ‖(∏ i : Fin d, peetreKernel (α i) (m i) (w i - u i)) * g u‖ ≤
        (peetreMax m g x * ∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖x i - w i‖) ^ 2) *
          ∏ i : Fin d, (‖peetreKernel (α i) (m i) (w i - u i)‖ *
            (1 + (2 : ℝ) ^ (m i) * ‖w i - u i‖) ^ 2) := by
    rw [norm_mul, norm_prod]
    have hgu := le_peetreMax_mul m hg_cont x u
    have hprod_sub : ∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖x i - u i‖) ^ 2 ≤
        (∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖x i - w i‖) ^ 2) *
          ∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖w i - u i‖) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
      exact (pow_le_pow_left₀ (by positivity)
        (one_add_scale_norm_sub_le (m i) (x i) (w i) (u i)) 2).trans_eq (mul_pow _ _ 2)
    have hgu' := hgu.trans (mul_le_mul_of_nonneg_left hprod_sub (peetreMax_nonneg m hg_cont x))
    rw [Finset.prod_mul_distrib]
    calc (∏ i : Fin d, ‖peetreKernel (α i) (m i) (w i - u i)‖) * ‖g u‖
        ≤ (∏ i : Fin d, ‖peetreKernel (α i) (m i) (w i - u i)‖) *
            (peetreMax m g x * ((∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖x i - w i‖) ^ 2) *
              ∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖w i - u i‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left hgu' (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ = (peetreMax m g x * ∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖x i - w i‖) ^ 2) *
            ((∏ i : Fin d, ‖peetreKernel (α i) (m i) (w i - u i)‖) *
              ∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖w i - u i‖) ^ 2) := by ring
  refine (integral_mono (cont_int (by fun_prop)) (cont_int (by fun_prop)) hpoint).trans ?_
  rw [integral_const_mul]
  have hprod_int :
      (∫ u : UnitAddTorus (Fin d), ∏ i : Fin d,
        (‖peetreKernel (α i) (m i) (w i - u i)‖ *
          (1 + (2 : ℝ) ^ (m i) * ‖w i - u i‖) ^ 2)) ≤
        (4 * C) ^ d * ∏ i : Fin d, (2 : ℝ) ^ (α i * m i) := by
    change (∫ u : Fin d → UnitAddCircle, ∏ i : Fin d, _) ≤ _
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
      (f := fun (i : Fin d) (t : UnitAddCircle) ↦
        ‖peetreKernel (α i) (m i) (w i - t)‖ * (1 + (2 : ℝ) ^ (m i) * ‖w i - t‖) ^ 2)]
    refine (Finset.prod_le_prod₀ (g := fun i : Fin d ↦ (4 * C) * (2 : ℝ) ^ (α i * m i))
      (fun i _ ↦ integral_nonneg fun _ ↦ by positivity) fun i _ ↦ ?_).trans_eq ?_
    · rw [← integral_sub_left_eq_self
        (fun t : UnitAddCircle ↦
          ‖peetreKernel (α i) (m i) (w i - t)‖ * (1 + (2 : ℝ) ^ (m i) * ‖w i - t‖) ^ 2)
        volume (w i)]
      simpa only [sub_sub_cancel] using h1d i
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc (peetreMax m g x * ∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖x i - w i‖) ^ 2) *
        ∫ a : UnitAddTorus (Fin d), ∏ i : Fin d,
          (‖peetreKernel (α i) (m i) (w i - a i)‖ *
            (1 + (2 : ℝ) ^ (m i) * ‖w i - a i‖) ^ 2)
      ≤ (peetreMax m g x * ∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖x i - w i‖) ^ 2) *
          ((4 * C) ^ d * ∏ i : Fin d, (2 : ℝ) ^ (α i * m i)) :=
        mul_le_mul_of_nonneg_left hprod_int
          (mul_nonneg (peetreMax_nonneg m hg_cont x) (Finset.prod_nonneg fun _ _ ↦ by positivity))
    _ = (4 * C) ^ d * (∏ i : Fin d, (2 : ℝ) ^ (α i * m i)) *
          (∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖x i - w i‖) ^ 2) *
          peetreMax m g x := by ring

/-! ### 3. Periodic Nikolskii–Peetre Maximal $L^p$ Inequality and Bernstein Bound -/

private lemma continuous_prod_univ {X : Type*} [TopologicalSpace X] {d : ℕ}
    {f : Fin d → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i : Fin d, f i x) := by
  have h : ∀ s : Finset (Fin d), Continuous (fun x ↦ ∏ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (hf a).mul ih
  exact h Finset.univ

private lemma norm_le_eLpNormEssSup_toReal_of_continuous {X E : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure] [NormedAddCommGroup E]
    {g : X → E} (hg : Continuous g) (y : X) : ‖g y‖ ≤ (eLpNormEssSup g μ).toReal := by
  have hfin : eLpNormEssSup g μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound (C := ‖(⟨g, hg⟩ : C(X, E))‖)
      (Eventually.of_forall fun z ↦ (⟨g, hg⟩ : C(X, E)).norm_coe_le_norm z))
  by_contra hgt; push Not at hgt
  have hpos := (isOpen_lt continuous_const hg.norm).measure_pos μ ⟨y, hgt⟩
  have hzero : μ {u : X | (eLpNormEssSup g μ).toReal < ‖g u‖} = 0 := by
    refine measure_mono_null (fun u (hu : (eLpNormEssSup g μ).toReal < ‖g u‖) ↦ ?_)
      ((ae_iff (μ := μ)).mp (ae_le_eLpNormEssSup (f := g) (μ := μ)))
    change ¬ ‖g u‖ₑ ≤ eLpNormEssSup g μ
    rw [not_le, ← ENNReal.ofReal_toReal hfin, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hu)).mpr hu
  exact hpos.ne' hzero

private lemma eLpNorm_eq_ofReal_integral_rpow {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin d) → E} (hf : Continuous f) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) :
    eLpNorm f p volume =
      ENNReal.ofReal ((∫ x : UnitAddTorus (Fin d), ‖f x‖ ^ p.toReal) ^ (1 / p.toReal)) := by
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable]
  change (∫⁻ x, ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) = _
  have hlin : ∫⁻ x : UnitAddTorus (Fin d), ‖f x‖ₑ ^ p.toReal =
      ENNReal.ofReal (∫ x : UnitAddTorus (Fin d), ‖f x‖ ^ p.toReal) := by
    rw [ofReal_integral_eq_lintegral_ofReal (cont_int (hf.norm.rpow_const fun _ ↦ Or.inr hpR.le))
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpR.le]
  rw [hlin, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity)]

/-- Exact Haar measure of a closed ball of radius `r < 1 / 2` on `UnitAddCircle`. -/
theorem volume_unitAddCircle_closedBall {y : UnitAddCircle} {r : ℝ} (hr : r < 1 / 2) :
    volume (Metric.closedBall y r) = ENNReal.ofReal (2 * r) := by
  obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hmp := UnitAddCircle.measurePreserving_mk (y₀ - 1 / 2)
  have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall (y₀ : UnitAddCircle) r ∩
      Set.Ioc (y₀ - 1 / 2) (y₀ - 1 / 2 + 1) = Set.Icc (y₀ - r) (y₀ + r) := by
    have hsub : Set.Ioc (y₀ - 1 / 2) (y₀ - 1 / 2 + 1) ⊆
        Metric.closedBall y₀ (|(1 : ℝ)| / 2) := fun t ht ↦ by
      rw [abs_one, Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [AddCircle.coe_real_preimage_closedBall_inter_eq (1 : ℝ) _ hsub,
      ite_eq_left (by rw [abs_one]; exact hr), Real.closedBall_eq_Icc, Set.inter_eq_left]
    exact fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmeas : MeasurableSet (Metric.closedBall (y₀ : UnitAddCircle) r) :=
    Metric.isClosed_closedBall.measurableSet
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet,
    Measure.restrict_apply (hmeas.preimage AddCircle.measurable_mk'), hpre, Real.volume_Icc]
  congr 1; ring

private lemma volume_pi_closedBall_dyadic {d : ℕ} (y : UnitAddTorus (Fin d)) (m : Fin d → ℕ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    volume (Set.univ.pi fun i : Fin d ↦ Metric.closedBall (y i) (ε / (2 : ℝ) ^ (m i))) =
      ENNReal.ofReal ((2 * ε) ^ d * ∏ i : Fin d, ((2 : ℝ) ^ (m i))⁻¹) := by
  change Measure.pi (fun _ : Fin d ↦ (volume : Measure UnitAddCircle)) _ = _
  rw [Measure.pi_pi, Finset.prod_congr rfl fun (i : Fin d) _ ↦
    volume_unitAddCircle_closedBall ((div_le_self hε0 (one_le_pow₀ one_le_two)).trans_lt hε),
    ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
  congr 1; simp only [div_eq_mul_inv, ← mul_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma trigPoly_sub_le_coord_deriv {d : ℕ} (m : Fin d → ℕ)
    (c : (Fin d → ℤ) → ℂ) (y z : UnitAddTorus (Fin d)) {B : Fin d → ℝ}
    (hB : ∀ (i : Fin d) (w : UnitAddTorus (Fin d)),
      (∀ k, ‖w k - y k‖ ≤ ‖z k - y k‖) →
        ‖mixedTrigDeriv m (fun k ↦ if k = i then 1 else 0) c w‖ ≤ B i) :
    ‖(∑ n ∈ mixedFreqBox m, c n * mFourier n y) -
        ∑ n ∈ mixedFreqBox m, c n * mFourier n z‖ ≤
      ∑ i : Fin d, ‖z i - y i‖ * B i := by
  let g : UnitAddTorus (Fin d) → ℂ := fun w ↦ ∑ n ∈ mixedFreqBox m, c n * mFourier n w
  let h : Fin d → ℝ := fun i ↦
    let r := (AddCircle.equivIco (1 : ℝ) 0 (z i - y i)).1
    r - round r
  have hh_coe (i : Fin d) : ((h i : ℝ) : UnitAddCircle) = z i - y i := by
    dsimp only [h]
    have h0 : (((round (AddCircle.equivIco (1 : ℝ) 0 (z i - y i)).1 : ℤ) : ℝ) :
        UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
        ⟨round (AddCircle.equivIco (1 : ℝ) 0 (z i - y i)).1, by simp⟩
    rw [QuotientAddGroup.mk_sub, h0, sub_zero, AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)]
  have hh_abs (i : Fin d) : |h i| = ‖z i - y i‖ := by
    rw [← hh_coe i, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by rw [abs_one]; exact abs_sub_round _)]
  let pt (q : ℕ) : UnitAddTorus (Fin d) := fun k ↦ if k.1 < q then z k else y k
  have htel : g y - g z = ∑ i : Fin d, (g (pt i.1) - g (pt (i.1 + 1))) := by
    have hpt0 : pt 0 = y := funext fun k ↦ by simp [pt]
    have hptd : pt d = z := funext fun k ↦ by simp [pt, k.2]
    rw [← hpt0, ← hptd]
    have hfin : ∀ N : ℕ, g (pt 0) - g (pt N) =
        ∑ k ∈ Finset.range N, (g (pt k) - g (pt (k + 1))) := fun N ↦ by
      induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ← ih]; ring
    rw [hfin d, Fin.sum_univ_eq_sum_range (fun k ↦ g (pt k) - g (pt (k + 1)))]
  rw [show (∑ n ∈ mixedFreqBox m, c n * mFourier n y) -
      ∑ n ∈ mixedFreqBox m, c n * mFourier n z = g y - g z from rfl, htel]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  let γ (t : ℝ) : UnitAddTorus (Fin d) :=
    Function.update (pt i.1) i (y i + ((t * h i : ℝ) : UnitAddCircle))
  have hγ0 : γ 0 = pt i.1 := funext fun k ↦ by
    by_cases hki : k = i <;> [subst hki; skip] <;> simp [γ, pt, *]
  have hγ1 : γ 1 = pt (i.1 + 1) := funext fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp [γ, pt, hh_coe]
    · simp only [γ, Function.update_of_ne hki, pt]
      have hne : k.1 ≠ i.1 := fun heq ↦ hki (Fin.ext heq)
      by_cases hlt : k.1 < i.1 <;> simp [hlt, show (k.1 < i.1 + 1) ↔ k.1 < i.1 by omega]
  have hderiv (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ g (γ s))
        ((h i : ℂ) * mixedTrigDeriv m (fun k ↦ if k = i then 1 else 0) c (γ t)) t := by
    obtain ⟨yi, hyi⟩ := QuotientAddGroup.mk_surjective (y i)
    have hγ_eq (s : ℝ) : γ s =
        Function.update (pt i.1) i (((yi + s * h i : ℝ) : UnitAddCircle)) := funext fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp [γ, ← hyi]
      · simp [γ, Function.update_of_ne hki]
    have hg0 : g = mixedTrigDeriv m 0 c := funext fun u ↦ by simp [g]
    have haff : HasDerivAt (fun s : ℝ ↦ yi + s * h i) (h i) t := by
      simpa using ((hasDerivAt_id t).mul_const (h i)).const_add yi
    have hcomp := (hasDerivAt_mixedTrigDeriv_update m 0 c (pt i.1) i (yi + t * h i)).scomp t haff
    simp only [Function.comp_def, Pi.zero_apply, zero_add, Complex.real_smul] at hcomp
    have hfun : (fun s : ℝ ↦ g (γ s)) = fun s ↦
        mixedTrigDeriv m 0 c
          (Function.update (pt i.1) i ((yi + s * h i : ℝ) : UnitAddCircle)) :=
      funext fun s ↦ by rw [hg0, hγ_eq s]
    rw [hfun, hγ_eq t]; exact hcomp
  have hclose (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin d) :
      ‖γ t k - y k‖ ≤ ‖z k - y k‖ := by
    by_cases hki : k = i
    · subst hki; simp only [γ, Function.update_self, add_sub_cancel_left]
      have habs : |t * h k| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (abs_sub_round _)
      rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by rw [abs_one]; exact habs),
        abs_mul, abs_of_nonneg ht.1, hh_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    · simp only [γ, Function.update_of_ne hki, pt]; split_ifs <;> simp
  let dg (s : ℝ) : ℂ :=
    (h i : ℂ) * mixedTrigDeriv m (fun k ↦ if k = i then 1 else 0) c (γ s)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ ↦ g (γ s)) (f' := dg)
    (C := ‖z i - y i‖ * B i) (fun t _ ↦ (hderiv t).hasDerivWithinAt)
    (fun t ht ↦ by
      dsimp only [dg]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hh_abs]
      exact mul_le_mul_of_nonneg_left (hB i (γ t) (hclose t ⟨ht.1, ht.2.le⟩)) (norm_nonneg _))
  rwa [hγ1, hγ0, norm_sub_rev] at hmvt

/-- **Periodic Nikolskii–Peetre Maximal Inequality**: for every `1 / 2 < p ≤ ⊤` and dimension
`d : ℕ`, there exists `C > 0` such that for all dyadic scales `m : Fin d → ℕ` and all
trigonometric polynomials `g` supported in `mixedFreqBox m`,
`eLpNorm (peetreMax m g) p volume ≤ ENNReal.ofReal C * eLpNorm g p volume`. -/
theorem eLpNorm_peetreMax_le {d : ℕ} {p : ℝ≥0∞} (hp : (1 / 2 : ℝ≥0∞) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : Fin d → ℕ) (c : (Fin d → ℤ) → ℂ),
      eLpNorm (peetreMax m fun u ↦ ∑ n ∈ mixedFreqBox m, c n * mFourier n u) p volume ≤
        ENNReal.ofReal C *
          eLpNorm (fun u ↦ ∑ n ∈ mixedFreqBox m, c n * mFourier n u) p volume := by
  by_cases hp_top : p = ⊤
  · subst hp_top; refine ⟨1, one_pos, fun m c ↦ ?_⟩
    rw [ENNReal.ofReal_one, one_mul]
    set g : UnitAddTorus (Fin d) → ℂ := fun u ↦ ∑ n ∈ mixedFreqBox m, c n * mFourier n u
    have hg_cont : Continuous g := by fun_prop
    have hM_cont : Continuous (peetreMax m g) := continuous_peetreMax m hg_cont
    rw [eLpNorm_exponent_top hM_cont.aestronglyMeasurable,
      eLpNorm_exponent_top hg_cont.aestronglyMeasurable]
    have hfin : eLpNormEssSup g volume ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound (C := ‖(⟨g, hg_cont⟩ : C(UnitAddTorus (Fin d), ℂ))‖)
        (Eventually.of_forall fun y ↦
          (⟨g, hg_cont⟩ : C(UnitAddTorus (Fin d), ℂ)).norm_coe_le_norm y))
    rw [← ENNReal.ofReal_toReal hfin]
    refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (peetreMax_nonneg m hg_cont x), peetreMax_def]
    exact ciSup_le fun y ↦ (div_le_self (norm_nonneg _) (one_le_prod_peetreWeight m x y)).trans
      (norm_le_eLpNormEssSup_toReal_of_continuous hg_cont y)
  · have hp0 : p ≠ 0 := ne_of_gt (lt_trans (by norm_num) hp)
    have hpR_gt : (1 / 2 : ℝ) < p.toReal := by
      have h12 : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by
        rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      rwa [← h12, ENNReal.toReal_lt_toReal (by norm_num) hp_top]
    set pR : ℝ := p.toReal
    have hpR_pos : 0 < pR := by linarith
    have h2pR_gt1 : 1 < 2 * pR := by linarith
    obtain ⟨K, hK1, hderiv_bound⟩ := exists_norm_mixedTrigDeriv_le_peetreMax
    set A : ℝ := ((d : ℝ) + 1) * (4 * K) ^ d
    have hA_pos : 0 < A := by positivity
    set ε : ℝ := min (1 / 4) ((1 / 2 : ℝ) ^ (1 / pR) / (2 * A))
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_lt_half : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have h2Aε : (2 * A * ε) ^ pR ≤ 1 / 2 := by
      have hle : 2 * A * ε ≤ (1 / 2 : ℝ) ^ (1 / pR) :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity))
      exact (Real.rpow_le_rpow (by positivity) hle hpR_pos.le).trans_eq
        (by rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hpR_pos.ne', Real.rpow_one])
    set C0 : ℝ := 2 * (2 ^ pR * (4 ^ d) ^ pR / (2 * ε) ^ d *
      (2 * ((2 * pR) / (2 * pR - 1))) ^ d)
    have hC0_pos : 0 < C0 := by positivity
    refine ⟨C0 ^ (1 / pR), by positivity, fun m c ↦ ?_⟩
    set g : UnitAddTorus (Fin d) → ℂ := fun u ↦ ∑ n ∈ mixedFreqBox m, c n * mFourier n u
    have hg_cont : Continuous g := by fun_prop
    have hM_cont : Continuous (peetreMax m g) := continuous_peetreMax m hg_cont
    let W (x z : UnitAddTorus (Fin d)) : ℝ :=
      ∏ i : Fin d, ((2 : ℝ) ^ (m i) / (1 + (2 : ℝ) ^ (m i) * ‖x i - z i‖) ^ (2 * pR))
    let P2 (x y : UnitAddTorus (Fin d)) : ℝ :=
      ∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖x i - y i‖) ^ 2
    have hpt_bound (x : UnitAddTorus (Fin d)) :
        (peetreMax m g x) ^ pR ≤
          (2 ^ pR * (4 ^ d) ^ pR / (2 * ε) ^ d) *
            (∫ z : UnitAddTorus (Fin d), ‖g z‖ ^ pR * W x z) +
          (1 / 2) * (peetreMax m g x) ^ pR := by
      set RHS : ℝ := (2 ^ pR * (4 ^ d) ^ pR / (2 * ε) ^ d) *
        (∫ z : UnitAddTorus (Fin d), ‖g z‖ ^ pR * W x z) +
        (1 / 2) * (peetreMax m g x) ^ pR
      have hRHS_nn : 0 ≤ RHS := add_nonneg
        (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ mul_nonneg
          (Real.rpow_nonneg (norm_nonneg _) _) (Finset.prod_nonneg fun _ _ ↦ by positivity)))
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (peetreMax_nonneg m hg_cont x) _))
      have hsup : peetreMax m g x ≤ RHS ^ pR⁻¹ := by
        rw [peetreMax_def]; refine ciSup_le fun y ↦ ?_
        have hquot_nn : 0 ≤ ‖g y‖ / P2 x y :=
          div_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
        rw [Real.le_rpow_inv_iff_of_pos hquot_nn hRHS_nn hpR_pos]
        let r : Fin d → ℝ := fun i ↦ ε / (2 : ℝ) ^ (m i)
        let B : Set (UnitAddTorus (Fin d)) := Set.univ.pi fun i ↦ Metric.closedBall (y i) (r i)
        have hB_meas : MeasurableSet B :=
          MeasurableSet.univ_pi fun i ↦ Metric.isClosed_closedBall.measurableSet
        have hB_vol :
            volume B = ENNReal.ofReal ((2 * ε) ^ d * ∏ i : Fin d, ((2 : ℝ) ^ (m i))⁻¹) :=
          volume_pi_closedBall_dyadic y m hε_pos.le hε_lt_half
        let Qp (z : UnitAddTorus (Fin d)) : ℝ :=
          ∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) * ‖x i - z i‖) ^ (2 * pR)
        have hz_bound (z : UnitAddTorus (Fin d)) (hz : z ∈ B) :
            (‖g y‖ / P2 x y) ^ pR ≤
              2 ^ pR * (4 ^ d) ^ pR * (‖g z‖ ^ pR / Qp z) +
              (1 / 2) * (peetreMax m g x) ^ pR := by
          have hz_dist (i : Fin d) : ‖z i - y i‖ ≤ r i := by
            simpa [B, Metric.mem_closedBall, dist_eq_norm] using hz i (mem_univ i)
          have hwt_close (w : UnitAddTorus (Fin d)) (hw : ∀ k, ‖w k - y k‖ ≤ r k) :
              P2 x w ≤ 4 ^ d * P2 x y := by
            have h1 (k : Fin d) : (1 + (2 : ℝ) ^ (m k) * ‖x k - w k‖) ^ 2 ≤
                4 * (1 + (2 : ℝ) ^ (m k) * ‖x k - y k‖) ^ 2 := by
              have hle := one_add_scale_norm_sub_le (m k) (x k) (y k) (w k)
              have hwy : (2 : ℝ) ^ (m k) * ‖y k - w k‖ ≤ 1 := by
                rw [norm_sub_rev]
                exact ((mul_le_mul_of_nonneg_left (hw k) (by positivity)).trans_eq
                  (mul_div_cancel₀ _ (by positivity))).trans (hε_lt_half.le.trans (by norm_num))
              have h2 : 1 + (2 : ℝ) ^ (m k) * ‖x k - w k‖ ≤
                  2 * (1 + (2 : ℝ) ^ (m k) * ‖x k - y k‖) :=
                hle.trans ((mul_le_mul_of_nonneg_left
                  (by linarith : 1 + (2 : ℝ) ^ (m k) * ‖y k - w k‖ ≤ 2)
                  (by positivity)).trans_eq (by ring))
              nlinarith [pow_le_pow_left₀ (by positivity) h2 2]
            exact (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ h1 k).trans_eq
              (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin])
          have hdiff := trigPoly_sub_le_coord_deriv m c y z
            (B := fun i ↦ K ^ d * (2 : ℝ) ^ (m i) * (4 ^ d * P2 x y) * peetreMax m g x)
            fun i w hw ↦ by
              have hdb := hderiv_bound m (fun k ↦ if k = i then 1 else 0)
                (fun k ↦ by split_ifs <;> omega) c x w
              have hprod2 : ∏ k : Fin d, (2 : ℝ) ^ ((if k = i then 1 else 0) * m k) =
                  (2 : ℝ) ^ (m i) := by
                rw [Finset.prod_eq_single i (fun k _ hki ↦ by simp [hki])
                  (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
              rw [hprod2] at hdb
              exact hdb.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hwt_close w fun k ↦ (hw k).trans (hz_dist k))
                  (by positivity)) (peetreMax_nonneg m hg_cont x))
          have hP2_pos : 0 < P2 x y := Finset.prod_pos fun _ _ ↦ by positivity
          have hdiff_le : ‖g y - g z‖ ≤ (A * ε) * P2 x y * peetreMax m g x := by
            refine hdiff.trans ?_
            have hterm (i : Fin d) :
                ‖z i - y i‖ *
                    (K ^ d * (2 : ℝ) ^ (m i) * (4 ^ d * P2 x y) * peetreMax m g x) ≤
                ((4 * K) ^ d * ε) * P2 x y * peetreMax m g x := by
              have hzr : ‖z i - y i‖ * (2 : ℝ) ^ (m i) ≤ ε :=
                (mul_le_mul_of_nonneg_right (hz_dist i) (by positivity)).trans_eq
                  (div_mul_cancel₀ _ (by positivity))
              have hnn : 0 ≤ (4 * K) ^ d * P2 x y * peetreMax m g x :=
                mul_nonneg (mul_nonneg (by positivity) hP2_pos.le) (peetreMax_nonneg m hg_cont x)
              calc ‖z i - y i‖ *
                    (K ^ d * (2 : ℝ) ^ (m i) * (4 ^ d * P2 x y) * peetreMax m g x)
                  = (‖z i - y i‖ * (2 : ℝ) ^ (m i)) *
                      ((4 * K) ^ d * P2 x y * peetreMax m g x) := by rw [mul_pow]; ring
                _ ≤ ε * ((4 * K) ^ d * P2 x y * peetreMax m g x) :=
                    mul_le_mul_of_nonneg_right hzr hnn
                _ = ((4 * K) ^ d * ε) * P2 x y * peetreMax m g x := by ring
            refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact (mul_le_mul_of_nonneg_right (by linarith : (d : ℝ) ≤ (d : ℝ) + 1)
              (mul_nonneg (mul_nonneg (by positivity) hP2_pos.le)
                (peetreMax_nonneg m hg_cont x))).trans_eq (by dsimp only [A]; ring)
          have hgy_le : ‖g y‖ / P2 x y ≤
              4 ^ d * (‖g z‖ / P2 x z) + (A * ε) * peetreMax m g x := by
            have hden_z : 0 < P2 x z := Finset.prod_pos fun _ _ ↦ by positivity
            have htri : ‖g y‖ ≤ ‖g z‖ + ‖g y - g z‖ := by
              simpa [sub_add_cancel] using norm_add_le (g z) (g y - g z)
            have h1 := div_le_div_of_nonneg_right
              (htri.trans (add_le_add_right hdiff_le _)) hP2_pos.le
            rw [add_div, show A * ε * P2 x y * peetreMax m g x / P2 x y =
                A * ε * peetreMax m g x by field_simp [hP2_pos.ne']] at h1
            have hratio : ‖g z‖ / P2 x y ≤ 4 ^ d * (‖g z‖ / P2 x z) := by
              rw [mul_div_assoc', div_le_div_iff₀ hP2_pos hden_z]
              exact (mul_le_mul_of_nonneg_left (hwt_close z hz_dist) (norm_nonneg _)).trans_eq
                (by ring)
            linarith
          have hpow_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
              (a + b) ^ pR ≤ 2 ^ pR * a ^ pR + 2 ^ pR * b ^ pR := by
            have hmax : (a + b) ^ pR ≤ (2 * max a b) ^ pR :=
              Real.rpow_le_rpow (by linarith) (by linarith [le_max_left a b, le_max_right a b])
                hpR_pos.le
            rw [Real.mul_rpow zero_le_two (le_trans ha (le_max_left a b))] at hmax
            rcases max_choice a b with h | h <;> rw [h] at hmax <;>
              linarith [mul_nonneg (Real.rpow_nonneg zero_le_two pR) (Real.rpow_nonneg ha pR),
                mul_nonneg (Real.rpow_nonneg zero_le_two pR) (Real.rpow_nonneg hb pR)]
          have hP2z_nn : 0 ≤ P2 x z := Finset.prod_nonneg fun _ _ ↦ by positivity
          have ha_nn : 0 ≤ 4 ^ d * (‖g z‖ / P2 x z) :=
            mul_nonneg (by positivity) (div_nonneg (norm_nonneg _) hP2z_nn)
          have hb_nn : 0 ≤ A * ε * peetreMax m g x :=
            mul_nonneg (by positivity) (peetreMax_nonneg m hg_cont x)
          refine (Real.rpow_le_rpow hquot_nn hgy_le hpR_pos.le).trans
            ((hpow_add _ _ ha_nn hb_nn).trans (add_le_add ?_ ?_))
          · apply le_of_eq
            rw [Real.mul_rpow (by positivity) (div_nonneg (norm_nonneg _) hP2z_nn),
              Real.div_rpow (norm_nonneg _) hP2z_nn,
              prod_rpow_nonneg Finset.univ _ (fun _ _ ↦ by positivity), mul_assoc]
            congr 3; refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; rfl
          · rw [← Real.mul_rpow zero_le_two hb_nn,
              show 2 * (A * ε * peetreMax m g x) = (2 * A * ε) * peetreMax m g x by ring,
              Real.mul_rpow (by positivity) (peetreMax_nonneg m hg_cont x)]
            exact mul_le_mul_of_nonneg_right h2Aε
              (Real.rpow_nonneg (peetreMax_nonneg m hg_cont x) _)
        set vB : ℝ := (2 * ε) ^ d * ∏ i : Fin d, ((2 : ℝ) ^ (m i))⁻¹
        have hvol_pos : 0 < vB := by positivity
        have hint_B :
            vB * (‖g y‖ / P2 x y) ^ pR ≤
            2 ^ pR * (4 ^ d) ^ pR * (∫ z : UnitAddTorus (Fin d), ‖g z‖ ^ pR / Qp z) +
            vB * ((1 / 2) * (peetreMax m g x) ^ pR) := by
          have hint_const :
              ∫ _ in B, (‖g y‖ / P2 x y) ^ pR = vB * (‖g y‖ / P2 x y) ^ pR := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, hB_vol,
              ENNReal.toReal_ofReal hvol_pos.le]
          let ψ : UnitAddTorus (Fin d) → ℝ := fun z ↦ ‖g z‖ ^ pR / Qp z
          have hQp_pos (z : UnitAddTorus (Fin d)) : 0 < Qp z :=
            Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos (by positivity) _
          have hψ_cont : Continuous ψ :=
            (hg_cont.norm.rpow_const fun _ ↦ Or.inr hpR_pos.le).div
              (continuous_prod_univ fun i ↦
                (continuous_const.add (continuous_const.mul
                  (continuous_const.sub (continuous_apply i)).norm)).rpow_const
                  fun _ ↦ Or.inr (by positivity))
              fun z ↦ ne_of_gt (hQp_pos z)
          have hmono := setIntegral_mono_on (f := fun _ ↦ (‖g y‖ / P2 x y) ^ pR)
            (g := fun z ↦ 2 ^ pR * (4 ^ d) ^ pR * ψ z + (1 / 2) * (peetreMax m g x) ^ pR)
            (integrableOn_const (hs := by rw [hB_vol]; exact ENNReal.ofReal_ne_top))
            (((cont_int hψ_cont).const_mul (2 ^ pR * (4 ^ d) ^ pR)).integrableOn.add
              (integrableOn_const (hs := by rw [hB_vol]; exact ENNReal.ofReal_ne_top)))
            hB_meas hz_bound
          rw [hint_const, integral_add ((cont_int hψ_cont).const_mul _).integrableOn
            (integrableOn_const (hs := by rw [hB_vol]; exact ENNReal.ofReal_ne_top)),
            integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real, hB_vol,
            ENNReal.toReal_ofReal hvol_pos.le] at hmono
          have hsub_int : ∫ z in B, ψ z ≤ ∫ z : UnitAddTorus (Fin d), ψ z :=
            setIntegral_le_integral (cont_int hψ_cont)
              (Eventually.of_forall fun z ↦
                div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hQp_pos z).le)
          linarith [mul_le_mul_of_nonneg_left hsub_int
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ pR * ((4 : ℝ) ^ d) ^ pR)]
        have hdiv := (le_div_iff₀' hvol_pos).mpr hint_B
        rw [add_div, mul_div_cancel_left₀ _ hvol_pos.ne'] at hdiv
        refine hdiv.trans_eq ?_; dsimp only [RHS]; congr 1
        rw [div_eq_inv_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only [W, Qp, vB]
        rw [Finset.prod_div_distrib, Finset.prod_inv_distrib]
        have hprod_pos : (∏ i : Fin d, (2 : ℝ) ^ (m i)) ≠ 0 :=
          ne_of_gt (Finset.prod_pos fun _ _ ↦ by positivity)
        have h2e_ne : (2 * ε) ^ d ≠ 0 := by positivity
        field_simp [hprod_pos, h2e_ne]
      exact (Real.rpow_le_rpow (peetreMax_nonneg m hg_cont x) hsup hpR_pos.le).trans_eq
        (Real.rpow_inv_rpow hRHS_nn hpR_pos.ne')
    have hpt_clean (x : UnitAddTorus (Fin d)) :
        (peetreMax m g x) ^ pR ≤
          (2 * (2 ^ pR * (4 ^ d) ^ pR / (2 * ε) ^ d)) *
            ∫ z : UnitAddTorus (Fin d), ‖g z‖ ^ pR * W x z := by linarith [hpt_bound x]
    have hK_cont : Continuous (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
        ‖g p.2‖ ^ pR * W p.1 p.2) :=
      (hg_cont.comp continuous_snd).norm.rpow_const (fun _ ↦ Or.inr hpR_pos.le) |>.mul
        (continuous_prod_univ fun i ↦ continuous_const.div
          ((continuous_const.add (continuous_const.mul
            (((continuous_apply i).comp continuous_fst).sub
              ((continuous_apply i).comp continuous_snd)).norm)).rpow_const
            fun _ ↦ Or.inr (by positivity))
          fun _ ↦ ne_of_gt (Real.rpow_pos_of_pos (by positivity) _))
    have hint_M : ∫ x : UnitAddTorus (Fin d), (peetreMax m g x) ^ pR ≤
        C0 * ∫ z : UnitAddTorus (Fin d), ‖g z‖ ^ pR := by
      have hint1 : Integrable (fun x : UnitAddTorus (Fin d) ↦ (peetreMax m g x) ^ pR) :=
        cont_int (hM_cont.rpow_const fun _ ↦ Or.inr hpR_pos.le)
      have hprod_int := cont_int (μ := volume) hK_cont
      refine (integral_mono hint1 (hprod_int.integral_prod_left.const_mul _) hpt_clean).trans ?_
      rw [integral_const_mul, integral_integral_swap hprod_int]
      have hinner (z : UnitAddTorus (Fin d)) :
          ∫ x : UnitAddTorus (Fin d), ‖g z‖ ^ pR * W x z ≤
            ‖g z‖ ^ pR * (2 * ((2 * pR) / (2 * pR - 1))) ^ d := by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _)
        change (∫ x : Fin d → UnitAddCircle, ∏ i : Fin d, _) ≤ _
        rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
          (f := fun (i : Fin d) (t : UnitAddCircle) ↦
            (2 : ℝ) ^ (m i) / (1 + (2 : ℝ) ^ (m i) * ‖t - z i‖) ^ (2 * pR))]
        refine (Finset.prod_le_prod₀ (g := fun _ ↦ 2 * ((2 * pR) / (2 * pR - 1)))
          (fun _ _ ↦ integral_nonneg fun _ ↦ by positivity) fun i _ ↦ ?_).trans_eq
          (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
        let h1d (t : UnitAddCircle) : ℝ :=
          (2 : ℝ) ^ (m i) / (1 + (2 : ℝ) ^ (m i) * ‖t‖) ^ (2 * pR)
        rw [integral_sub_right_eq_self h1d (z i)]
        exact integral_peetreWeight_rpow_le h2pR_gt1 (m i)
      have hmono_z := integral_mono hprod_int.integral_prod_right
        ((cont_int (hg_cont.norm.rpow_const fun _ ↦ Or.inr hpR_pos.le)).mul_const _) hinner
      rw [integral_mul_const] at hmono_z
      exact (mul_le_mul_of_nonneg_left hmono_z (by positivity)).trans_eq (by dsimp only [C0]; ring)
    rw [eLpNorm_eq_ofReal_integral_rpow hM_cont hp0 hp_top,
      eLpNorm_eq_ofReal_integral_rpow hg_cont hp0 hp_top, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm_M (x : UnitAddTorus (Fin d)) : ‖peetreMax m g x‖ = peetreMax m g x :=
      Real.norm_of_nonneg (peetreMax_nonneg m hg_cont x)
    simp_rw [hnorm_M]
    rw [← Real.mul_rpow hC0_pos.le (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (peetreMax_nonneg m hg_cont _) _)
      hint_M (by positivity)

/-- Full-range periodic Bernstein inequality for `1 / 2 < p ≤ ⊤`: deduced from
`eLpNorm_peetreMax_le` by integrating `peetreMax` over a dyadic closed ball around `y`. -/
theorem norm_trigPoly_le_eLpNorm_of_half_lt {d : ℕ} {p : ℝ≥0∞}
    (hp : (1 / 2 : ℝ≥0∞) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : Fin d → ℕ) (c : (Fin d → ℤ) → ℂ)
      (y : UnitAddTorus (Fin d)),
      ‖∑ n ∈ mixedFreqBox m, c n * mFourier n y‖ ≤
        C * (2 : ℝ) ^ ((∑ i : Fin d, (m i : ℝ)) * (if p = ⊤ then 0 else 1 / p.toReal)) *
          (eLpNorm (fun u ↦ ∑ n ∈ mixedFreqBox m, c n * mFourier n u) p volume).toReal := by
  by_cases hp_top : p = ⊤
  · subst hp_top; refine ⟨1, one_pos, fun m c y ↦ ?_⟩
    simp only [↓reduceIte, mul_zero, Real.rpow_zero, mul_one, one_mul]
    set g : UnitAddTorus (Fin d) → ℂ := fun u ↦ ∑ n ∈ mixedFreqBox m, c n * mFourier n u
    have hg_cont : Continuous g := by fun_prop
    rw [eLpNorm_exponent_top hg_cont.aestronglyMeasurable]
    exact norm_le_eLpNormEssSup_toReal_of_continuous hg_cont y
  · obtain ⟨Cp, hCp, hP⟩ := eLpNorm_peetreMax_le (d := d) hp
    have hp0 : p ≠ 0 := ne_of_gt (lt_trans (by norm_num) hp)
    set pR : ℝ := p.toReal
    have hpR_pos : 0 < pR := ENNReal.toReal_pos hp0 hp_top
    refine ⟨4 ^ d * (2 ^ d : ℝ) ^ (1 / pR) * Cp, by positivity, fun m c y ↦ ?_⟩
    simp only [hp_top, ↓reduceIte]
    set g : UnitAddTorus (Fin d) → ℂ := fun u ↦ ∑ n ∈ mixedFreqBox m, c n * mFourier n u
    have hg_cont : Continuous g := by fun_prop
    have hM_cont : Continuous (peetreMax m g) := continuous_peetreMax m hg_cont
    let r : Fin d → ℝ := fun i ↦ (1 / 4 : ℝ) / (2 : ℝ) ^ (m i)
    let B : Set (UnitAddTorus (Fin d)) := Set.univ.pi fun i ↦ Metric.closedBall (y i) (r i)
    have hB_meas : MeasurableSet B :=
      MeasurableSet.univ_pi fun i ↦ Metric.isClosed_closedBall.measurableSet
    set vB : ℝ := (1 / 2 : ℝ) ^ d * ∏ i : Fin d, ((2 : ℝ) ^ (m i))⁻¹
    have hB_vol : volume B = ENNReal.ofReal vB := by
      simpa only [vB, show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num] using
        volume_pi_closedBall_dyadic y m (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    have hx_le (x : UnitAddTorus (Fin d)) (hx : x ∈ B) :
        (‖g y‖ / (4 : ℝ) ^ d) ^ pR ≤ (peetreMax m g x) ^ pR := by
      refine Real.rpow_le_rpow (by positivity) ?_ hpR_pos.le
      rw [div_le_iff₀ (by positivity)]
      refine (le_peetreMax_mul m hg_cont x y).trans
        (mul_le_mul_of_nonneg_left ?_ (peetreMax_nonneg m hg_cont x))
      refine (Finset.prod_le_prod₀ (g := fun _ ↦ (4 : ℝ))
        (fun _ _ ↦ by positivity) fun i _ ↦ ?_).trans_eq
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
      have hdist : ‖x i - y i‖ ≤ r i := by
        simpa [B, Metric.mem_closedBall, dist_eq_norm] using hx i (mem_univ i)
      have h1 : (2 : ℝ) ^ (m i) * ‖x i - y i‖ ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity))
      nlinarith [pow_le_pow_left₀ (by positivity) (by linarith :
        1 + (2 : ℝ) ^ (m i) * ‖x i - y i‖ ≤ 2) 2]
    have hvol_pos : 0 < vB := by positivity
    have hint_le :
        vB * (‖g y‖ / (4 : ℝ) ^ d) ^ pR ≤
          ∫ x : UnitAddTorus (Fin d), (peetreMax m g x) ^ pR := by
      have h1 := setIntegral_mono_on
        (integrableOn_const (hs := by rw [hB_vol]; exact ENNReal.ofReal_ne_top))
        (cont_int (hM_cont.rpow_const fun _ ↦ Or.inr hpR_pos.le)).integrableOn hB_meas hx_le
      rw [setIntegral_const, smul_eq_mul, Measure.real, hB_vol,
        ENNReal.toReal_ofReal hvol_pos.le] at h1
      exact h1.trans (setIntegral_le_integral
        (cont_int (hM_cont.rpow_const fun _ ↦ Or.inr hpR_pos.le))
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (peetreMax_nonneg m hg_cont x) _))
    have hM_int_eq : (∫ x : UnitAddTorus (Fin d), (peetreMax m g x) ^ pR) ^ (1 / pR) =
        (eLpNorm (peetreMax m g) p volume).toReal := by
      rw [eLpNorm_eq_ofReal_integral_rpow hM_cont hp0 hp_top]
      have hnorm_M (x : UnitAddTorus (Fin d)) : ‖peetreMax m g x‖ = peetreMax m g x :=
        Real.norm_of_nonneg (peetreMax_nonneg m hg_cont x)
      simp_rw [hnorm_M]
      exact (ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun x ↦ Real.rpow_nonneg (peetreMax_nonneg m hg_cont x) _) _)).symm
    have hPeetre_real : (eLpNorm (peetreMax m g) p volume).toReal ≤
        Cp * (eLpNorm g p volume).toReal := by
      have hg_fin : eLpNorm g p volume ≠ ⊤ := by
        rw [eLpNorm_eq_ofReal_integral_rpow hg_cont hp0 hp_top]; exact ENNReal.ofReal_ne_top
      have hle := (ENNReal.toReal_le_toReal
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_fin) (hP m c))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_fin)).mpr (hP m c)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCp.le] at hle
    have hdiv := (le_div_iff₀' hvol_pos).mpr hint_le
    have hrpow := Real.rpow_le_rpow (by positivity) hdiv (one_div_nonneg.mpr hpR_pos.le)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hpR_pos.ne', Real.rpow_one,
      Real.div_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (peetreMax_nonneg m hg_cont x) _)
        hvol_pos.le, hM_int_eq] at hrpow
    have hvol_inv :
        vB ^ (1 / pR) =
          ((2 ^ d : ℝ) ^ (1 / pR) *
            (2 : ℝ) ^ ((∑ i : Fin d, (m i : ℝ)) * (1 / pR)))⁻¹ := by
      have hprod_eq : vB = ((2 ^ d : ℝ) * (2 : ℝ) ^ (∑ i : Fin d, (m i : ℝ)))⁻¹ := by
        dsimp only [vB]; rw [Real.rpow_sum_of_pos two_pos]; simp_rw [Real.rpow_natCast]
        rw [mul_inv, Finset.prod_inv_distrib, one_div, inv_pow]
      rw [hprod_eq, Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul zero_le_two]
    rw [hvol_inv, div_inv_eq_mul, div_le_iff₀ (by positivity)] at hrpow
    exact hrpow.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hPeetre_real (by positivity)) (by positivity)).trans_eq (by ring))

end UnitAddTorus
