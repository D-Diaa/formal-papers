module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedHilbert.Basic

import PaperLib.Analysis.Fourier.VanDerCorput
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Oscillatory Integral Decay and Anisotropic Gaussian Shells for Homogeneous Curves

Anisotropic dyadic dilations, homogeneous norms, Van der Corput oscillatory-integral Fourier
decay for dyadic pieces of homogeneous power curves $\gamma : \mathbb{R} \to \mathbb{R}^d$ with
exponents $1 < \alpha_0 < \dots < \alpha_{d-1}$, and exponential decay against anisotropic Gaussian
Littlewood–Paley shells, proved entirely under standard Lean axioms.

## Main declarations

* `PaperLib.MeasureTheory.curvedDyadicDilation`, `PaperLib.MeasureTheory.anisotropicNorm`:
  anisotropic dyadic dilations $D_r x = (r^{\alpha_i} x_i)_i$, homogeneous norm
  $\rho_\alpha(\xi) = \sum_i |\xi_i|^{1/\alpha_i}$, equivariance, and Euclidean comparison bounds.
* `PaperLib.MeasureTheory.exists_norm_integral_rpow_oscillatory_le`: oscillatory decay
  $\|\int_1^2 e^{-2\pi i \sum_i \xi_i t^{\alpha_i}}\, \frac{dt}{t}\| \le C \|\xi\|^{-1/(d+1)}$.
* `PaperLib.MeasureTheory.curvedDyadicMult`, `PaperLib.MeasureTheory.curvedDyadicAbsMult`,
  `PaperLib.MeasureTheory.curvedDyadicCancelMult`,
  `PaperLib.MeasureTheory.anisotropicGaussianShell`: dyadic curve Fourier multipliers and Gaussian
  Littlewood–Paley shells.
* `PaperLib.MeasureTheory.exists_sum_norm_curvedDyadicMult_le`,
  `PaperLib.MeasureTheory.exists_decay_curvedDyadicCancelMult_mul_shell`,
  `PaperLib.MeasureTheory.exists_decay_curvedDyadicMult_mul_double_shell`: uniform $\ell^1$
  multiplier sum bound and exponential off-diagonal decay against anisotropic Gaussian shells.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Real

namespace PaperLib.MeasureTheory

/-! ### 1. Anisotropic Dyadic Dilations and Homogeneous Norms -/

section AnisotropicDilation

/-- The anisotropic dilation `D_r x = (r ^ α i * x i)_i` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def curvedDyadicDilation {d : ℕ} (α : Fin d → ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ r ^ α i * x i
theorem curvedDyadicDilation_def {d : ℕ} (α : Fin d → ℝ) (r : ℝ) :
    curvedDyadicDilation α r = fun x ↦ WithLp.toLp 2 fun i ↦ r ^ α i * x i := by rfl
@[simp, grind =] theorem curvedDyadicDilation_apply {d : ℕ} (α : Fin d → ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    curvedDyadicDilation α r x i = r ^ α i * x i := by rfl
@[simp, grind =] theorem curvedDyadicDilation_one {d : ℕ} (α : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : curvedDyadicDilation α 1 x = x := by ext i; simp
@[simp, grind =] theorem curvedDyadicDilation_zero {d : ℕ} (α : Fin d → ℝ) (r : ℝ) :
    curvedDyadicDilation α r 0 = 0 := by ext i; simp
theorem curvedDyadicDilation_mul {d : ℕ} (α : Fin d → ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (x : EuclideanSpace ℝ (Fin d)) :
    curvedDyadicDilation α (r₁ * r₂) x =
      curvedDyadicDilation α r₁ (curvedDyadicDilation α r₂ x) := by
  ext i; simp [Real.mul_rpow hr₁ hr₂, mul_assoc]
theorem inner_curvedDyadicDilation_left {d : ℕ} (α : Fin d → ℝ) (r : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (curvedDyadicDilation α r x) y = inner ℝ x (curvedDyadicDilation α r y) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, curvedDyadicDilation_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem curvedDyadicDilation_homogeneousCurve {d : ℕ} {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) {r t : ℝ}
    (hr : 0 < r) (ht : t ≠ 0) : γ (r * t) = curvedDyadicDilation α r (γ t) := by
  obtain ⟨_, _, hγ_adm⟩ := (isHomogeneousCurve_iff α γ).mp hγ
  ext i; rw [curvedDyadicDilation_apply]
  obtain ⟨hpos_i, hneg_i⟩ := (isAdmissiblePower_iff (α i) _).mp (hγ_adm i)
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hrt : r * t < 0 := mul_neg_of_pos_of_neg hr hneg
    rcases hneg_i with hodd | heven
    · rw [hodd _ hrt, hodd _ hneg, show -(r * t) = r * (-t) by ring,
        Real.mul_rpow hr.le (neg_pos.mpr hneg).le]; ring
    · rw [heven _ hrt, heven _ hneg, show -(r * t) = r * (-t) by ring,
        Real.mul_rpow hr.le (neg_pos.mpr hneg).le]
  · rw [hpos_i _ (mul_pos hr hpos), hpos_i _ hpos, Real.mul_rpow hr.le hpos.le]

/-- The homogeneous anisotropic norm `∑ i, |ξ i| ^ (α i)⁻¹` associated with exponents `α`. -/
noncomputable def anisotropicNorm {d : ℕ} (α : Fin d → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : Fin d, |ξ i| ^ (α i)⁻¹
theorem anisotropicNorm_def {d : ℕ} (α : Fin d → ℝ) :
    anisotropicNorm α = fun ξ ↦ ∑ i : Fin d, |ξ i| ^ (α i)⁻¹ := by rfl
theorem anisotropicNorm_apply {d : ℕ} (α : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicNorm α ξ = ∑ i : Fin d, |ξ i| ^ (α i)⁻¹ := by rfl
theorem anisotropicNorm_nonneg {d : ℕ} (α : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ anisotropicNorm α ξ := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
theorem anisotropicNorm_eq_zero_iff {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (ξ : EuclideanSpace ℝ (Fin d)) : anisotropicNorm α ξ = 0 ↔ ξ = 0 := by
  rw [anisotropicNorm_apply, Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
  constructor
  · intro h; ext i
    exact abs_eq_zero.mp
      ((Real.rpow_eq_zero (abs_nonneg _) (inv_ne_zero (hα i).ne')).mp (h i (Finset.mem_univ i)))
  · rintro rfl i _; simp [Real.zero_rpow (inv_ne_zero (hα i).ne')]
theorem anisotropicNorm_curvedDyadicDilation {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    {r : ℝ} (hr : 0 ≤ r) (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicNorm α (curvedDyadicDilation α r ξ) = r * anisotropicNorm α ξ := by
  simp only [anisotropicNorm_apply, curvedDyadicDilation_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr _),
    Real.mul_rpow (Real.rpow_nonneg hr _) (abs_nonneg _),
    ← Real.rpow_mul hr, mul_inv_cancel₀ (hα i).ne', Real.rpow_one]

/-- Small-scale Euclidean upper bound in terms of `anisotropicNorm`. -/
theorem norm_le_sqrt_mul_anisotropicNorm_rpow {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (hα_mono : StrictMono α) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : anisotropicNorm α ξ ≤ 1) :
    ‖ξ‖ ≤ Real.sqrt d * anisotropicNorm α ξ ^ α ⟨0, hd⟩ := by
  let _ : NeZero d := ⟨hd.ne'⟩; let i₀ : Fin d := ⟨0, hd⟩
  rcases eq_or_lt_of_le (anisotropicNorm_nonneg α ξ) with h0 | hpos
  · rw [(anisotropicNorm_eq_zero_iff hα ξ).mp h0.symm, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (anisotropicNorm_nonneg _ _) _)
  · have hcoord : ∀ i : Fin d, |ξ i| ≤ anisotropicNorm α ξ ^ α i₀ := fun i ↦ by
      have ht := Finset.single_le_sum (f := fun j ↦ |ξ j| ^ (α j)⁻¹)
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
      calc |ξ i| = (|ξ i| ^ (α i)⁻¹) ^ α i := by
            rw [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ (hα i).ne', Real.rpow_one]
        _ ≤ anisotropicNorm α ξ ^ α i :=
            Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) ht (hα i).le
        _ ≤ anisotropicNorm α ξ ^ α i₀ :=
            Real.rpow_le_rpow_of_exponent_ge hpos hξ (hα_mono.monotone (Fin.zero_le i))
    refine nonneg_le_nonneg_of_sq_le_sq
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hpos.le _)) ?_
    simp only [← sq]; rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖ξ i‖ ^ 2 ≤ ∑ _i : Fin d, (anisotropicNorm α ξ ^ α i₀) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (d : ℝ) * (anisotropicNorm α ξ ^ α i₀) ^ 2 := by simp

/-- Large-scale Euclidean lower bound in terms of `anisotropicNorm`. -/
theorem anisotropicNorm_div_rpow_le_norm {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (hα_mono : StrictMono α) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : (d : ℝ) ≤ anisotropicNorm α ξ) :
    (anisotropicNorm α ξ / d) ^ α ⟨0, hd⟩ ≤ ‖ξ‖ := by
  let _ : NeZero d := ⟨hd.ne'⟩; let i₀ : Fin d := ⟨0, hd⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hex : ∃ i : Fin d, anisotropicNorm α ξ / d ≤ |ξ i| ^ (α i)⁻¹ := by
    by_contra h; push Not at h
    have hlt := Finset.sum_lt_sum_of_nonempty ⟨i₀, Finset.mem_univ i₀⟩ fun i _ ↦ h i
    rw [← anisotropicNorm_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hd_pos.ne'] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨i, hi⟩ := hex
  calc (anisotropicNorm α ξ / d) ^ α i₀
      ≤ (anisotropicNorm α ξ / d) ^ α i :=
        Real.rpow_le_rpow_of_exponent_le ((one_le_div hd_pos).mpr hξ)
          (hα_mono.monotone (Fin.zero_le i))
    _ ≤ (|ξ i| ^ (α i)⁻¹) ^ α i :=
        Real.rpow_le_rpow (div_nonneg (anisotropicNorm_nonneg _ _) hd_pos.le) hi (hα i).le
    _ = |ξ i| := by rw [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ (hα i).ne', Real.rpow_one]
    _ ≤ ‖ξ‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le ξ i

end AnisotropicDilation

/-! ### 2. Oscillatory Integral Decay on `[1, 2]` -/

section OscillatoryDecay

private lemma contDiffAt_rpow_phase {d : ℕ} (α : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ n (fun s : ℝ ↦ -2 * Real.pi * ∑ i : Fin d, ξ i * s ^ α i) t :=
  ContDiffAt.const_smul (-2 * Real.pi) <| ContDiffAt.sum fun i _ ↦
    contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne (p := α i) ht.ne')

private lemma iteratedDeriv_rpow_of_pos (a : ℝ) (k : ℕ) :
    ∀ {t : ℝ}, 0 < t → iteratedDeriv k (fun s : ℝ ↦ s ^ a) t =
      (∏ r ∈ Finset.range k, (a - (r : ℝ))) * t ^ (a - (k : ℝ)) := by
  induction k with
  | zero => intro t _; simp
  | succ k ih =>
    intro t ht; rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun s : ℝ ↦ s ^ a) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (∏ r ∈ Finset.range k, (a - (r : ℝ))) * s ^ (a - (k : ℝ)) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; exact ih hs
    rw [hev.deriv_eq, ((Real.hasDerivAt_rpow_const (p := a - (k : ℝ))
      (Or.inl ht.ne')).const_mul _).deriv, Finset.prod_range_succ]
    push_cast; rw [show a - ((k : ℝ) + 1) = a - (k : ℝ) - 1 by ring]; ring

private lemma iteratedDeriv_rpow_phase {d : ℕ} (α : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv k (fun s : ℝ ↦ -2 * Real.pi * ∑ i : Fin d, ξ i * s ^ α i) t =
      -2 * Real.pi * ∑ i : Fin d,
        ξ i * (∏ r ∈ Finset.range k, (α i - (r : ℝ))) * t ^ (α i - (k : ℝ)) := by
  rw [show (fun s : ℝ ↦ -2 * Real.pi * ∑ i : Fin d, ξ i * s ^ α i) =
      (-2 * Real.pi) • (∑ i : Fin d, fun u : ℝ ↦ ξ i * u ^ α i) by
        ext s; simp [Finset.sum_apply, smul_eq_mul],
    iteratedDeriv_const_smul_field, smul_eq_mul]; congr 1
  have hcont : ∀ S : Finset (Fin d), iteratedDeriv k (∑ i ∈ S, fun u : ℝ ↦ ξ i * u ^ α i) t =
      ∑ i ∈ S, iteratedDeriv k (fun u : ℝ ↦ ξ i * u ^ α i) t := fun S ↦ by
    induction S using Finset.cons_induction with
    | empty => simp [iteratedDeriv_const_zero]
    | cons a s _ ih =>
      have ha_cd : ContDiffAt ℝ k (fun u : ℝ ↦ ξ a * u ^ α a) t :=
        contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne (p := α a) ht.ne')
      have hs_cd : ContDiffAt ℝ k (∑ i ∈ s, fun u : ℝ ↦ ξ i * u ^ α i) t := by
        rw [show (∑ i ∈ s, fun u : ℝ ↦ ξ i * u ^ α i) = fun u ↦ ∑ i ∈ s, ξ i * u ^ α i by
          ext u; simp]
        exact ContDiffAt.sum fun i _ ↦
          contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne (p := α i) ht.ne')
      rw [Finset.sum_cons, Finset.sum_cons, iteratedDeriv_add ha_cd hs_cd, ih]
  rw [hcont Finset.univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun u : ℝ ↦ ξ i * u ^ α i) = (ξ i) • (fun u : ℝ ↦ u ^ α i) by ext u; rfl,
    iteratedDeriv_const_smul_field, smul_eq_mul, iteratedDeriv_rpow_of_pos (α i) k ht, mul_assoc]

private lemma hasDerivAt_iteratedDeriv_rpow_phase {d : ℕ} (α : Fin d → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (iteratedDeriv k fun s : ℝ ↦ -2 * Real.pi * ∑ i : Fin d, ξ i * s ^ α i)
      (iteratedDeriv (k + 1) (fun s : ℝ ↦ -2 * Real.pi * ∑ i : Fin d, ξ i * s ^ α i) t) t := by
  have hev : (iteratedDeriv k fun s : ℝ ↦ -2 * Real.pi * ∑ i : Fin d, ξ i * s ^ α i) =ᶠ[𝓝 t]
      fun s : ℝ ↦ -2 * Real.pi * ∑ i : Fin d,
        ξ i * (∏ r ∈ Finset.range k, (α i - (r : ℝ))) * s ^ (α i - (k : ℝ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs; exact iteratedDeriv_rpow_phase α ξ k hs
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ i : Fin d,
        ξ i * (∏ r ∈ Finset.range k, (α i - (r : ℝ))) * s ^ (α i - (k : ℝ)))
      (∑ i : Fin d, ξ i * (∏ r ∈ Finset.range k, (α i - (r : ℝ))) *
        ((α i - (k : ℝ)) * t ^ (α i - (k : ℝ) - 1))) t :=
    HasDerivAt.fun_sum fun i _ ↦
      (Real.hasDerivAt_rpow_const (p := α i - (k : ℝ)) (Or.inl ht.ne')).const_mul _
  rw [iteratedDeriv_rpow_phase α ξ (k + 1) ht]
  refine ((hsum.const_mul (-2 * Real.pi)).congr_deriv ?_).congr_of_eventuallyEq hev
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_range_succ]; push_cast
  rw [show α i - ((k : ℝ) + 1) = α i - (k : ℝ) - 1 by ring]; ring

private lemma falling_matrix_injective {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) (hα_mono : StrictMono α) {v : Fin d → ℝ}
    (hv : ∀ m : Fin d, ∑ i : Fin d, (∏ r ∈ Finset.range (m.1 + 2), (α i - (r : ℝ))) * v i = 0) :
    v = 0 := by
  let w : Fin d → ℝ := fun i ↦ α i * (α i - 1) * v i
  have hw : ∀ m : Fin d,
      ∑ i : Fin d, (∏ r ∈ Finset.range m.1, (α i - ((r + 2 : ℕ) : ℝ))) * w i = 0 := fun m ↦ by
    simpa only [show ∀ i : Fin d, (∏ r ∈ Finset.range m.1, (α i - ((r + 2 : ℕ) : ℝ))) * w i =
        (∏ r ∈ Finset.range (m.1 + 2), (α i - (r : ℝ))) * v i from fun i ↦ by
      rw [show m.1 + 2 = 2 + m.1 by omega, Finset.prod_range_add]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one,
        one_mul, add_comm 2]; dsimp [w]; ring] using hv m
  have hpow : ∀ k : ℕ, k < d → ∑ i : Fin d, (α i) ^ k * w i = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let p : Polynomial ℝ := ∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C ((r + 2 : ℕ) : ℝ))
      have hp_monic : p.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hp_deg : p.natDegree = k := by
        simpa only [p, Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_one] using Polynomial.natDegree_prod_of_monic (Finset.range k)
          (fun r ↦ Polynomial.X - Polynomial.C ((r + 2 : ℕ) : ℝ))
          fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hsum_p : ∑ i : Fin d, p.eval (α i) * w i = 0 := by
        simpa [p, Polynomial.eval_prod] using hw ⟨k, hk⟩
      have hsplit : ∑ i : Fin d, p.eval (α i) * w i =
          (∑ j ∈ Finset.range k, p.coeff j * ∑ i : Fin d, (α i) ^ j * w i) +
            ∑ i : Fin d, (α i) ^ k * w i := by
        simp_rw [Polynomial.eval_eq_sum_range, hp_deg, Finset.sum_range_succ,
          show p.coeff k = 1 by rw [← hp_deg]; exact hp_monic.leadingCoeff, one_mul, add_mul,
          Finset.sum_add_distrib, Finset.sum_mul]; congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hlower : ∑ j ∈ Finset.range k, p.coeff j * ∑ i : Fin d, (α i) ^ j * w i = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).trans hk), mul_zero]
      linarith
  have hpoly : ∀ q : Polynomial ℝ, q.natDegree < d → ∑ i : Fin d, q.eval (α i) * w i = 0 :=
    fun q hq ↦ by
      calc ∑ i : Fin d, q.eval (α i) * w i
          = ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * ∑ i : Fin d, (α i) ^ k * w i := by
            simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := Finset.sum_eq_zero fun k hk ↦ by
            rw [hpow k (by have := Finset.mem_range.mp hk; omega), mul_zero]
  funext j
  let q : Polynomial ℝ := ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α i))
  have hq_deg : q.natDegree < d := by
    have h1 := Polynomial.natDegree_prod_of_monic (Finset.univ.erase j)
      (fun i ↦ Polynomial.X - Polynomial.C (α i)) fun _ _ ↦ Polynomial.monic_X_sub_C _
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    change q.natDegree = d - 1 at h1; omega
  have hq_zero := hpoly q hq_deg
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by
    have : q.eval (α i) = 0 := by
      simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) (sub_self _)
    rw [this, zero_mul]) (fun h ↦ absurd (Finset.mem_univ j) h)] at hq_zero
  have hq_ne : q.eval (α j) ≠ 0 := by
    simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun k hk ↦
      sub_ne_zero.mpr fun heq ↦ (Finset.mem_erase.mp hk).1 (hα_mono.injective heq).symm
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hq_zero).resolve_left hq_ne)).resolve_left
    (mul_ne_zero (by linarith [hα_gt j]) (by linarith [hα_gt j]))

private lemma exists_lower_bound_iteratedDeriv_rpow_phase {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) (hα_mono : StrictMono α) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ), t ∈ Set.Icc (1 : ℝ) 2 →
      ∃ m : Fin d, c * ‖ξ‖ ≤
        |iteratedDeriv (m.1 + 2) (fun s : ℝ ↦ -2 * Real.pi * ∑ i : Fin d, ξ i * s ^ α i) t| := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun m ↦
        ∑ i : Fin d, (∏ r ∈ Finset.range (m.1 + 2), (α i - (r : ℝ))) * v i
      map_add' := fun _ _ ↦ by ext m; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext m; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hL_inj : ∀ v : EuclideanSpace ℝ (Fin d), L v = 0 → v = 0 := fun v hv ↦ by
    ext i; exact congrFun (falling_matrix_injective hd hα_gt hα_mono fun m ↦ by
      simpa [L] using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x m) hv) i
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn
    ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩
    L.continuous_of_finiteDimensional.norm.continuousOn
  have hc₀_pos : 0 < ‖L v₀‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [Metric.mem_sphere, dist_zero_right, hL_inj v₀ h0, norm_zero] at hv₀_mem; norm_num at hv₀_mem
  have hL_ge : ∀ v : EuclideanSpace ℝ (Fin d), ‖L v₀‖ * ‖v‖ ≤ ‖L v‖ := fun v ↦ by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hmin : ‖L v₀‖ ≤ ‖L (‖v‖⁻¹ • v)‖ := hv₀_min (show ‖v‖⁻¹ • v ∈ Metric.sphere 0 1 by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hp.ne'])
      rw [map_smul, norm_smul, norm_inv, norm_norm] at hmin
      have := (le_inv_mul_iff₀ hp).mp hmin; linarith
  let c : ℝ := 2 * Real.pi * (2 : ℝ) ^ (-((d : ℝ) + 1)) * (‖L v₀‖ / Real.sqrt d)
  have hc_pos : 0 < c := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have := Real.pi_pos; positivity
  refine ⟨c, hc_pos, fun ξ t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ ξ i * t ^ α i
  have hnorm_le : ‖ξ‖ ≤ ‖v‖ := nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) <| by
    simp only [← sq]; rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [v, Real.norm_eq_abs]
    have hge1 : 1 ≤ t ^ α i := Real.one_le_rpow ht.1 (by linarith [hα_gt i])
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]; nlinarith [abs_nonneg (ξ i)]) 2
  have hex_m : ∃ m : Fin d, ‖L v₀‖ / Real.sqrt d * ‖v‖ ≤ |L v m| := by
    by_contra h; push Not at h
    have hsq : ‖L v‖ ^ 2 < (‖L v₀‖ * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun m _ ↦ by
        rw [Real.norm_eq_abs]; exact pow_lt_pow_left₀ (h m) (abs_nonneg _)
          (by norm_num)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, div_pow,
        Real.sq_sqrt (Nat.cast_nonneg d)]
      field_simp [Nat.cast_ne_zero.mpr hd.ne']
    linarith [pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hL_ge v) 2]
  obtain ⟨m, hm⟩ := hex_m; refine ⟨m, ?_⟩
  have hfact : ∑ i : Fin d, ξ i * (∏ r ∈ Finset.range (m.1 + 2), (α i - (r : ℝ))) *
      t ^ (α i - ((m.1 + 2 : ℕ) : ℝ)) = t ^ (-((m.1 + 2 : ℕ) : ℝ)) * (L v m) := by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_sub ht_pos, Real.rpow_neg ht_pos.le]; ring
  rw [iteratedDeriv_rpow_phase α ξ (m.1 + 2) ht_pos, hfact, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_pos two_pos, abs_of_pos Real.pi_pos, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
  have hm_le : ((m.1 + 2 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (by omega : m.1 + 2 ≤ d + 1)
  have ht_rpow : (2 : ℝ) ^ (-((d : ℝ) + 1)) ≤ t ^ (-((m.1 + 2 : ℕ) : ℝ)) := by
    calc (2 : ℝ) ^ (-((d : ℝ) + 1))
        ≤ (2 : ℝ) ^ (-((m.1 + 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ ≤ t ^ (-((m.1 + 2 : ℕ) : ℝ)) := by
          rw [Real.rpow_neg zero_le_two, Real.rpow_neg ht_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _)
            (Real.rpow_le_rpow ht_pos.le ht.2 (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left hnorm_le hc_pos.le).trans ?_
  dsimp only [c]; have hpi2 : 0 ≤ 2 * Real.pi := by positivity
  calc 2 * Real.pi * (2 : ℝ) ^ (-((d : ℝ) + 1)) * (‖L v₀‖ / Real.sqrt d) * ‖v‖
      = 2 * Real.pi * (2 : ℝ) ^ (-((d : ℝ) + 1)) * (‖L v₀‖ / Real.sqrt d * ‖v‖) := by ring
    _ ≤ 2 * Real.pi * t ^ (-((m.1 + 2 : ℕ) : ℝ)) * |L v m| :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht_rpow hpi2) hm (by positivity) (by positivity)
    _ = 2 * Real.pi * (t ^ (-((m.1 + 2 : ℕ) : ℝ)) * |L v m|) := by ring

private lemma exists_upper_bound_iteratedDeriv_rpow_phase {d : ℕ} (α : Fin d → ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (ξ : EuclideanSpace ℝ (Fin d)) (m : Fin d) (t : ℝ),
      t ∈ Set.Icc (1 : ℝ) 2 →
        |iteratedDeriv (m.1 + 3) (fun s : ℝ ↦ -2 * Real.pi * ∑ i : Fin d, ξ i * s ^ α i) t| ≤
          B * ‖ξ‖ := by
  let term : Fin d → ℝ := fun m ↦ ∑ i : Fin d,
    |∏ r ∈ Finset.range (m.1 + 3), (α i - (r : ℝ))| * (2 : ℝ) ^ |α i - ((m.1 + 3 : ℕ) : ℝ)|
  let B : ℝ := 1 + 2 * Real.pi * ∑ m : Fin d, term m
  have hterm_nn : ∀ m : Fin d, 0 ≤ term m := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hB_pos : 0 < B := by
    have hsum_nn : 0 ≤ ∑ m : Fin d, term m := Finset.sum_nonneg fun m _ ↦ hterm_nn m
    have := Real.pi_pos; linarith [mul_nonneg (show 0 ≤ 2 * Real.pi by positivity) hsum_nn]
  refine ⟨B, hB_pos, fun ξ m t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
  rw [iteratedDeriv_rpow_phase α ξ (m.1 + 3) ht_pos, abs_mul, abs_mul, abs_neg,
    abs_of_pos two_pos, abs_of_pos Real.pi_pos]
  have hsum : |∑ i : Fin d, ξ i * (∏ r ∈ Finset.range (m.1 + 3), (α i - (r : ℝ))) *
      t ^ (α i - ((m.1 + 3 : ℕ) : ℝ))| ≤ term m * ‖ξ‖ := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
    have hξi : |ξ i| ≤ ‖ξ‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le ξ i
    have hrpow : t ^ (α i - ((m.1 + 3 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ |α i - ((m.1 + 3 : ℕ) : ℝ)| := by
      rcases le_or_gt 0 (α i - ((m.1 + 3 : ℕ) : ℝ)) with hβ | hβ
      · rw [abs_of_nonneg hβ]; exact Real.rpow_le_rpow ht_pos.le ht.2 hβ
      · exact (Real.rpow_le_one_of_one_le_of_nonpos ht.1 hβ.le).trans
          (Real.one_le_rpow one_le_two (abs_nonneg _))
    calc |ξ i| * |∏ r ∈ Finset.range (m.1 + 3), (α i - (r : ℝ))| *
            t ^ (α i - ((m.1 + 3 : ℕ) : ℝ))
        ≤ ‖ξ‖ * |∏ r ∈ Finset.range (m.1 + 3), (α i - (r : ℝ))| *
            (2 : ℝ) ^ |α i - ((m.1 + 3 : ℕ) : ℝ)| := by gcongr
      _ = _ := by ring
  have hsingle : term m ≤ ∑ m' : Fin d, term m' :=
    Finset.single_le_sum (f := term) (fun m' _ ↦ hterm_nn m') (Finset.mem_univ m)
  have hpi2 : 0 ≤ 2 * Real.pi := by positivity
  calc 2 * Real.pi * |∑ i : Fin d, ξ i * (∏ r ∈ Finset.range (m.1 + 3), (α i - (r : ℝ))) *
          t ^ (α i - ((m.1 + 3 : ℕ) : ℝ))|
      ≤ 2 * Real.pi * (term m * ‖ξ‖) := mul_le_mul_of_nonneg_left hsum hpi2
    _ ≤ B * ‖ξ‖ := by
        dsimp only [B]; nlinarith [mul_le_mul_of_nonneg_left hsingle hpi2, norm_nonneg ξ]

/-- **Oscillatory integral decay on `[1, 2]` for homogeneous power phases**: for `0 < d`,
exponents `1 < α₀ < ⋯ < α_{d-1}`, there exists `C ≥ 0` such that for all `ξ ≠ 0`,
`‖∫ t in 1..2, exp(-2π i ∑_j ξ_j t^{α_j}) / t‖ ≤ C ‖ξ‖^{-1/(d+1)}`. -/
theorem exists_norm_integral_rpow_oscillatory_le {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) (hα_mono : StrictMono α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      ‖∫ t in (1 : ℝ)..2,
        Complex.exp (Complex.I * ((-2 * Real.pi * ∑ i : Fin d, ξ i * t ^ α i : ℝ) : ℂ)) /
          (t : ℂ)‖ ≤ C * ‖ξ‖ ^ (-(1 / ((d : ℝ) + 1))) := by
  obtain ⟨c, hc_pos, hc_ge⟩ := exists_lower_bound_iteratedDeriv_rpow_phase hd hα_gt hα_mono
  obtain ⟨B, hB_pos, hB_le⟩ := exists_upper_bound_iteratedDeriv_rpow_phase α
  let N : ℕ := ⌈2 * B / c⌉₊ + 1; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hstep_le : (1 : ℝ) / N ≤ c / (2 * B) := by
    have hceil : 2 * B / c ≤ (N : ℝ) := by
      have := Nat.le_ceil (2 * B / c); dsimp only [N]; push_cast; linarith
    rw [div_le_div_iff₀ hN_pos (by positivity)]; linarith [(div_le_iff₀ hc_pos).mp hceil]
  let C₀ : ℝ := (N : ℝ) * vanDerCorputConst (d + 1) * max 1 ((c / 2)⁻¹); let C : ℝ := max 1 C₀
  refine ⟨C, le_trans zero_le_one (le_max_left _ _), fun ξ hξ ↦ ?_⟩
  let F : ℝ → ℝ := fun t ↦ -2 * Real.pi * ∑ i : Fin d, ξ i * t ^ α i
  change ‖∫ t in (1 : ℝ)..2, Complex.exp (Complex.I * (F t : ℂ)) / (t : ℂ)‖ ≤ _
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rcases lt_or_ge ‖ξ‖ 1 with hsmall | hbig
  · have htriv : ‖∫ t in (1 : ℝ)..2, Complex.exp (Complex.I * (F t : ℂ)) / (t : ℂ)‖ ≤ 1 := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
        (a := (1 : ℝ)) (b := 2) (f := fun t ↦ Complex.exp (Complex.I * (F t : ℂ)) / (t : ℂ))
        fun t ht ↦ by
          rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
          rw [norm_div, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans ht.1)]
          exact div_le_one_of_le₀ ht.1.le (zero_lt_one.trans ht.1).le
      norm_num at hbd; exact hbd
    have hrpow_ge : 1 ≤ ‖ξ‖ ^ (-(1 / ((d : ℝ) + 1))) := by
      rw [Real.rpow_neg hξ_pos.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hξ_pos _)).mpr
        (Real.rpow_le_one hξ_pos.le hsmall.le (by positivity))
    exact (htriv.trans hrpow_ge).trans <| by
      simpa using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) C₀) (Real.rpow_nonneg hξ_pos.le _)
  · let pt : ℕ → ℝ := fun r ↦ 1 + (r : ℝ) / (N : ℝ)
    have hpt_sub : ∀ r < N, Set.Icc (pt r) (pt (r + 1)) ⊆ Set.Icc (1 : ℝ) 2 := fun r hr t ht ↦
      ⟨(le_add_of_nonneg_right (by positivity)).trans ht.1, ht.2.trans <| by
        dsimp [pt]; linarith [(div_le_one hN_pos).mpr (show ((r + 1 : ℕ) : ℝ) ≤ N by
          exact_mod_cast Nat.succ_le_of_lt hr)]⟩
    have hpt_lt : ∀ r : ℕ, pt r < pt (r + 1) := fun r ↦ by
      dsimp [pt]; push_cast
      linarith [div_lt_div_of_pos_right (show (r : ℝ) < (r : ℝ) + 1 by linarith) hN_pos]
    have hFc : ContinuousOn F (Set.Icc 1 2) := fun t ht ↦
      (contDiffAt_rpow_phase α ξ 0 (zero_lt_one.trans_le ht.1)).continuousAt.continuousWithinAt
    have hcont : ContinuousOn (fun t : ℝ ↦ Complex.exp (Complex.I * (F t : ℂ)) / (t : ℂ))
        (Set.Icc 1 2) := (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn hFc))).div
        Complex.continuous_ofReal.continuousOn fun t ht ↦
        Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le ht.1).ne'
    have hsplit : ∫ t in (1 : ℝ)..2, Complex.exp (Complex.I * (F t : ℂ)) / (t : ℂ) =
        ∑ r ∈ Finset.range N,
          ∫ t in pt r..pt (r + 1), Complex.exp (Complex.I * (F t : ℂ)) / (t : ℂ) := by
      rw [show (1 : ℝ) = pt 0 by simp [pt],
        show (2 : ℝ) = pt N by dsimp [pt]; rw [div_self hN_pos.ne']; norm_num]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun r hr ↦
        (hcont.mono (hpt_sub r hr)).intervalIntegrable_of_Icc (hpt_lt r).le).symm
    have hsub_bd : ∀ r ∈ Finset.range N,
        ‖∫ t in pt r..pt (r + 1), Complex.exp (Complex.I * (F t : ℂ)) / (t : ℂ)‖ ≤
          vanDerCorputConst (d + 1) * max 1 ((c / 2)⁻¹) * ‖ξ‖ ^ (-(1 / ((d : ℝ) + 1))) := by
      intro r hr; have hab := hpt_lt r; have hsub := hpt_sub r (Finset.mem_range.mp hr)
      obtain ⟨m, hm⟩ := hc_ge ξ (pt r) (hsub ⟨le_rfl, hab.le⟩)
      have hge_Icc : ∀ t ∈ Set.Icc (pt r) (pt (r + 1)),
          (c / 2) * ‖ξ‖ ≤ |iteratedDerivWithin (m.1 + 2) F (Set.Icc (pt r) (pt (r + 1))) t| := by
        intro t ht
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
          (contDiffAt_rpow_phase α ξ (m.1 + 2) (zero_lt_one.trans_le (hsub ht).1)) ht]
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := iteratedDeriv (m.1 + 2) F) (f' := iteratedDeriv (m.1 + 3) F)
          (s := Set.Icc (pt r) (pt (r + 1))) (C := B * ‖ξ‖)
          (fun u hu ↦ (hasDerivAt_iteratedDeriv_rpow_phase α ξ (m.1 + 2)
            (zero_lt_one.trans_le (hsub hu).1)).hasDerivWithinAt)
          (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hB_le ξ m u (hsub hu))
          (convex_Icc _ _) ⟨le_rfl, hab.le⟩ ht
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hmvt
        have hlen : t - pt r ≤ 1 / (N : ℝ) := by
          have : pt (r + 1) - pt r = 1 / (N : ℝ) := by dsimp [pt]; push_cast; ring
          linarith [ht.2]
        have hdiff : |iteratedDeriv (m.1 + 2) F t - iteratedDeriv (m.1 + 2) F (pt r)| ≤
            (c / 2) * ‖ξ‖ := (hmvt.trans (mul_le_mul_of_nonneg_left (hlen.trans hstep_le)
          (by positivity))).trans_eq (by field_simp [hB_pos.ne'])
        have htri := abs_sub_abs_le_abs_sub (iteratedDeriv (m.1 + 2) F (pt r))
          (iteratedDeriv (m.1 + 2) F t); rw [abs_sub_comm] at htri; linarith
      rw [show (∫ t in pt r..pt (r + 1), Complex.exp (Complex.I * (F t : ℂ)) / (t : ℂ)) =
          ∫ t in pt r..pt (r + 1), ((t⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (F t : ℂ)) from
        intervalIntegral.integral_congr fun _ _ ↦ by simp [div_eq_inv_mul]]
      have hvdc := norm_integral_mul_exp_I_le_of_iteratedDerivWithin_ge
        (F := F) (G := fun t : ℝ ↦ t⁻¹) (k := m.1 + 2) (μ := (c / 2) * ‖ξ‖) (M := 1)
        (by omega) hab.le (by positivity) zero_le_one
        (fun t ht ↦ (contDiffAt_rpow_phase α ξ (m.1 + 2)
          (zero_lt_one.trans_le (hsub ht).1)).contDiffWithinAt) hge_Icc
        (fun t ht ↦ inv_nonneg.mpr (zero_lt_one.trans_le (hsub ht).1).le)
        (fun t ht ↦ inv_le_one_of_one_le₀ (hsub ht).1)
        (Or.inr fun x hx _ _ hxy ↦ inv_anti₀ (zero_lt_one.trans_le (hsub hx).1) hxy)
      have hm_le : m.1 + 2 ≤ d + 1 := by omega
      have hinv_le : ((c / 2) : ℝ) ^ (-((m.1 + 2 : ℕ) : ℝ)⁻¹) ≤ max 1 ((c / 2)⁻¹) := by
        have hexp_le : (((m.1 + 2 : ℕ) : ℝ)⁻¹) ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m.1 + 2))
        rcases le_or_gt 1 (c / 2) with hc1 | hc1
        · exact (Real.rpow_le_one_of_one_le_of_nonpos hc1
            (neg_nonpos.mpr (by positivity))).trans (le_max_left _ _)
        · rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
          exact ((Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ (by positivity)).mpr hc1.le)
            hexp_le).trans_eq (Real.rpow_one _)).trans (le_max_right _ _)
      have hξ_le : ‖ξ‖ ^ (-((m.1 + 2 : ℕ) : ℝ)⁻¹) ≤ ‖ξ‖ ^ (-(1 / ((d : ℝ) + 1))) :=
        Real.rpow_le_rpow_of_exponent_le hbig <| by
          rw [one_div, neg_le_neg_iff]; exact inv_anti₀ (by positivity) (by exact_mod_cast hm_le)
      refine hvdc.trans ?_; rw [mul_one, Real.mul_rpow (by positivity) hξ_pos.le]
      linarith [mul_le_mul (vanDerCorputConst_mono hm_le)
        (mul_le_mul hinv_le hξ_le (Real.rpow_nonneg hξ_pos.le _) (by positivity))
        (by positivity) (vanDerCorputConst_nonneg _)]
    rw [hsplit]
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hsub_bd)).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [C₀]; ring) |>.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hξ_pos.le _))

end OscillatoryDecay

/-! ### 3. Dyadic Curve Multipliers and Anisotropic Gaussian Shells -/

section DyadicMultipliers

/-- The `k`-th dyadic odd Fourier multiplier along `γ`. -/
noncomputable def curvedDyadicMult {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
    Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ ξ (γ t) : ℝ) : ℂ)) / (t : ℂ)
theorem curvedDyadicMult_def {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ) :
    curvedDyadicMult γ k = fun ξ ↦
      ∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
        Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ ξ (γ t) : ℝ) : ℂ)) / (t : ℂ) := by rfl
theorem curvedDyadicMult_apply {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) : curvedDyadicMult γ k ξ =
      ∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
        Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ ξ (γ t) : ℝ) : ℂ)) / (t : ℂ) := by rfl

/-- The `k`-th dyadic unsigned Fourier multiplier along `γ`. -/
noncomputable def curvedDyadicAbsMult {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
    Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ ξ (γ t) : ℝ) : ℂ)) / ((|t| : ℝ) : ℂ)
theorem curvedDyadicAbsMult_def {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ) :
    curvedDyadicAbsMult γ k = fun ξ ↦
      ∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
        Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ ξ (γ t) : ℝ) : ℂ)) /
          ((|t| : ℝ) : ℂ) := by rfl
theorem curvedDyadicAbsMult_apply {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) : curvedDyadicAbsMult γ k ξ =
      ∫ t in {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)},
        Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ ξ (γ t) : ℝ) : ℂ)) /
          ((|t| : ℝ) : ℂ) := by rfl

/-- The `k`-th cancelled unsigned dyadic multiplier with Gaussian zero-frequency subtraction. -/
noncomputable def curvedDyadicCancelMult {d : ℕ} (α : Fin d → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  curvedDyadicAbsMult γ k ξ - ((2 * Real.log 2 : ℝ) : ℂ) *
    Complex.exp ((-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ k) ξ‖ ^ 2 : ℝ) : ℂ)
theorem curvedDyadicCancelMult_def {d : ℕ} (α : Fin d → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ) :
    curvedDyadicCancelMult α γ k = fun ξ ↦ curvedDyadicAbsMult γ k ξ -
      ((2 * Real.log 2 : ℝ) : ℂ) *
        Complex.exp ((-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ k) ξ‖ ^ 2 : ℝ) : ℂ) := by rfl
theorem curvedDyadicCancelMult_apply {d : ℕ} (α : Fin d → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    curvedDyadicCancelMult α γ k ξ = curvedDyadicAbsMult γ k ξ - ((2 * Real.log 2 : ℝ) : ℂ) *
      Complex.exp ((-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ k) ξ‖ ^ 2 : ℝ) : ℂ) := by rfl

/-- The `j`-th anisotropic Gaussian Littlewood–Paley shell. -/
noncomputable def anisotropicGaussianShell {d : ℕ} (α : Fin d → ℝ) (j : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ j) ξ‖ ^ 2) -
    Real.exp (-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ (j + 1)) ξ‖ ^ 2)
theorem anisotropicGaussianShell_def {d : ℕ} (α : Fin d → ℝ) (j : ℤ) :
    anisotropicGaussianShell α j = fun ξ ↦
      Real.exp (-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ j) ξ‖ ^ 2) -
        Real.exp (-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ (j + 1)) ξ‖ ^ 2) := by rfl
theorem anisotropicGaussianShell_apply {d : ℕ} (α : Fin d → ℝ) (j : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) : anisotropicGaussianShell α j ξ =
      Real.exp (-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ j) ξ‖ ^ 2) -
        Real.exp (-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ (j + 1)) ξ‖ ^ 2) := by rfl

private abbrev dyadicAnnulus (k : ℤ) : Set ℝ :=
  {t : ℝ | (2 : ℝ) ^ k ≤ |t| ∧ |t| < (2 : ℝ) ^ (k + 1)}

private lemma measurableSet_dyadicAnnulus (k : ℤ) : MeasurableSet (dyadicAnnulus k) :=
  (isClosed_le continuous_const continuous_abs).measurableSet.inter
    (isOpen_lt continuous_abs continuous_const).measurableSet

private lemma dyadicAnnulus_eq_union (k : ℤ) :
    dyadicAnnulus k = Ioc (-((2 : ℝ) ^ (k + 1))) (-((2 : ℝ) ^ k)) ∪
      Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  ext t; simp only [dyadicAnnulus, mem_ofPred_eq, mem_union, mem_Ioc, mem_Ico]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ by linarith) id⟩
  · rw [abs_of_neg ht]
    exact ⟨fun h ↦ Or.inl ⟨by linarith, by linarith⟩,
      fun h ↦ h.elim (fun h' ↦ ⟨by linarith, by linarith⟩) (fun h' ↦ by linarith)⟩

private lemma dyadicAnnulus_disjoint (k : ℤ) :
    Disjoint (Ioc (-((2 : ℝ) ^ (k + 1))) (-((2 : ℝ) ^ k)))
      (Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) := by
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  exact Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
private lemma setIntegral_Ioc_neg_eq_Ico {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (f : ℝ → E) : ∫ t in Ioc (-b) (-a), f t = ∫ t in Ico a b, f (-t) := by
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ico,
    ← integral_neg_eq_self ((Ioc (-b) (-a)).indicator f) volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  have hmem : -t ∈ Ioc (-b) (-a) ↔ t ∈ Ico a b := by
    simp only [mem_Ioc, mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  dsimp only; by_cases ht : t ∈ Ico a b
  · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht]
  · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
private lemma integrableOn_inv_abs_dyadicAnnulus (k : ℤ) :
    IntegrableOn (fun t : ℝ ↦ (|t|)⁻¹) (dyadicAnnulus k) volume := by
  let _ : Fact (volume (dyadicAnnulus k) < (⊤ : ENNReal)) :=
    ⟨lt_of_le_of_lt (measure_mono fun _ ht ↦ abs_lt.mp ht.2) measure_Ioo_lt_top⟩
  refine Integrable.of_bound
    (continuous_abs.measurable.inv.aestronglyMeasurable.restrict) ((2 : ℝ) ^ k)⁻¹ ?_
  filter_upwards [ae_restrict_mem (measurableSet_dyadicAnnulus k)] with t ht
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg _))]
  exact inv_anti₀ (zpow_pos two_pos k) ht.1

private lemma setIntegral_inv_abs_dyadicAnnulus (k : ℤ) :
    ∫ t in dyadicAnnulus k, (|t|)⁻¹ = 2 * Real.log 2 := by
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hk1_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := zpow_pos two_pos (k + 1)
  have hle : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by rw [zpow_add_one₀ two_ne_zero]; linarith
  have hint := integrableOn_inv_abs_dyadicAnnulus k
  rw [dyadicAnnulus_eq_union] at hint ⊢
  rw [setIntegral_union (dyadicAnnulus_disjoint k) measurableSet_Ico
    (hint.mono_set subset_union_left) (hint.mono_set subset_union_right),
    setIntegral_Ioc_neg_eq_Ico]; simp_rw [abs_neg]
  have hpos : ∫ t in Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), (|t|)⁻¹ = Real.log 2 := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      show ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), (|t|)⁻¹ =
          ∫ t in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), t⁻¹ from
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hle] at ht; rw [abs_of_pos (hk_pos.trans_le ht.1)],
      integral_inv_of_pos hk_pos hk1_pos, zpow_add_one₀ two_ne_zero,
      mul_div_cancel_left₀ _ hk_pos.ne']
  rw [hpos]; ring

@[simp, grind =] theorem curvedDyadicMult_zero_right {d : ℕ}
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ) : curvedDyadicMult γ k 0 = 0 := by
  rw [curvedDyadicMult_apply, show (∫ t in dyadicAnnulus k,
      Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ (0 : EuclideanSpace ℝ (Fin d)) (γ t) :
        ℝ) : ℂ)) / (t : ℂ)) = ∫ t in dyadicAnnulus k, (1 : ℂ) / (t : ℂ) from
    setIntegral_congr_fun (measurableSet_dyadicAnnulus k) fun _ _ ↦ by simp,
    ← integral_indicator (measurableSet_dyadicAnnulus k)]
  let h : ℝ → ℂ := (dyadicAnnulus k).indicator fun t : ℝ ↦ (1 : ℂ) / (t : ℂ)
  refine CharZero.eq_neg_self_iff.mp ?_
  calc (∫ t : ℝ, h t) = ∫ t : ℝ, h (-t) := (integral_neg_eq_self h volume).symm
    _ = ∫ t : ℝ, -(h t) := integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
        have hsymm : -t ∈ dyadicAnnulus k ↔ t ∈ dyadicAnnulus k := by simp [dyadicAnnulus, abs_neg]
        dsimp only [h]; by_cases ht : t ∈ dyadicAnnulus k
        · rw [indicator_of_mem (hsymm.mpr ht), indicator_of_mem ht, Complex.ofReal_neg, div_neg]
        · rw [indicator_of_notMem (mt hsymm.mp ht), indicator_of_notMem ht, neg_zero])
    _ = -(∫ t : ℝ, h t) := integral_neg h
@[simp, grind =] theorem curvedDyadicAbsMult_zero_right {d : ℕ}
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ) :
    curvedDyadicAbsMult γ k 0 = ((2 * Real.log 2 : ℝ) : ℂ) := by
  rw [curvedDyadicAbsMult_apply, show (∫ t in dyadicAnnulus k,
      Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ (0 : EuclideanSpace ℝ (Fin d)) (γ t) :
        ℝ) : ℂ)) / ((|t| : ℝ) : ℂ)) = ∫ t in dyadicAnnulus k, Complex.ofRealCLM ((|t|)⁻¹) from
    setIntegral_congr_fun (measurableSet_dyadicAnnulus k) fun _ _ ↦ by
      simp only [inner_zero_left, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_div,
        Complex.ofRealCLM_apply, Complex.ofReal_inv],
    Complex.ofRealCLM.integral_comp_comm (integrableOn_inv_abs_dyadicAnnulus k),
    setIntegral_inv_abs_dyadicAnnulus]; rfl
@[simp, grind =] theorem curvedDyadicCancelMult_zero_right {d : ℕ} (α : Fin d → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ) : curvedDyadicCancelMult α γ k 0 = 0 := by
  simp [curvedDyadicCancelMult_apply]
theorem norm_curvedDyadicMult_le {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖curvedDyadicMult γ k ξ‖ ≤ 2 * Real.log 2 := by
  rw [curvedDyadicMult_apply]; refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_div, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs, one_div]; exact (setIntegral_inv_abs_dyadicAnnulus k).le
theorem norm_curvedDyadicAbsMult_le {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖curvedDyadicAbsMult γ k ξ‖ ≤ 2 * Real.log 2 := by
  rw [curvedDyadicAbsMult_apply]; refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_div, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs, abs_abs, one_div]; exact (setIntegral_inv_abs_dyadicAnnulus k).le
theorem norm_curvedDyadicCancelMult_le {d : ℕ} (α : Fin d → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖curvedDyadicCancelMult α γ k ξ‖ ≤ 4 * Real.log 2 := by
  rw [curvedDyadicCancelMult_apply]
  have h1 := norm_curvedDyadicAbsMult_le γ k ξ; have hlog : 0 ≤ 2 * Real.log 2 := by positivity
  have hexp : Real.exp (-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ k) ξ‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (by nlinarith [Real.pi_pos, sq_nonneg ‖curvedDyadicDilation α ((2 : ℝ) ^ k) ξ‖])
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog, Complex.norm_exp_ofReal]; nlinarith

private lemma setIntegral_dyadicAnnulus_scale (k : ℤ) (g : ℝ → ℂ) :
    ∫ t in dyadicAnnulus k, g t =
      ((2 : ℝ) ^ k : ℝ) • ∫ s in dyadicAnnulus 0, g ((2 : ℝ) ^ k * s) := by
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hk1 : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := zpow_add_one₀ two_ne_zero k
  rw [← integral_indicator (measurableSet_dyadicAnnulus k),
    ← integral_indicator (measurableSet_dyadicAnnulus 0)]
  have hcomp := Measure.integral_comp_mul_left ((dyadicAnnulus k).indicator g) ((2 : ℝ) ^ k)
  rw [abs_inv, abs_of_pos hk_pos] at hcomp
  rw [show ∫ t : ℝ, (dyadicAnnulus k).indicator g t =
      ((2 : ℝ) ^ k) • ∫ s : ℝ, (dyadicAnnulus k).indicator g ((2 : ℝ) ^ k * s) by
    rw [hcomp, ← mul_smul, mul_inv_cancel₀ hk_pos.ne', one_smul]]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  have hmem : (2 : ℝ) ^ k * s ∈ dyadicAnnulus k ↔ s ∈ dyadicAnnulus 0 := by
    simp only [dyadicAnnulus, mem_ofPred_eq, abs_mul, abs_of_pos hk_pos, zpow_zero, zero_add,
      zpow_one, hk1]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(mul_le_mul_iff_right₀ hk_pos).mp (by linarith),
      (mul_lt_mul_iff_right₀ hk_pos).mp (by linarith)⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  dsimp only
  by_cases hs : s ∈ dyadicAnnulus 0
  · rw [indicator_of_mem (hmem.mpr hs), indicator_of_mem hs]
  · rw [indicator_of_notMem (mt hmem.mp hs), indicator_of_notMem hs]

theorem curvedDyadicMult_eq_zero_comp_dilation {d : ℕ} {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) (k : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    curvedDyadicMult γ k ξ = curvedDyadicMult γ 0 (curvedDyadicDilation α ((2 : ℝ) ^ k) ξ) := by
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  rw [curvedDyadicMult_apply, curvedDyadicMult_apply, setIntegral_dyadicAnnulus_scale k,
    ← integral_smul]
  refine setIntegral_congr_fun (measurableSet_dyadicAnnulus 0) fun s hs ↦ ?_
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [dyadicAnnulus, h0] at hs; norm_num at hs
  rw [curvedDyadicDilation_homogeneousCurve hγ hk_pos hs0, inner_curvedDyadicDilation_left,
    Complex.real_smul, mul_div_assoc', Complex.ofReal_mul ((2 : ℝ) ^ k)]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hk_pos.ne')

theorem curvedDyadicAbsMult_eq_zero_comp_dilation {d : ℕ} {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) (k : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    curvedDyadicAbsMult γ k ξ =
      curvedDyadicAbsMult γ 0 (curvedDyadicDilation α ((2 : ℝ) ^ k) ξ) := by
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  rw [curvedDyadicAbsMult_apply, curvedDyadicAbsMult_apply, setIntegral_dyadicAnnulus_scale k,
    ← integral_smul]
  refine setIntegral_congr_fun (measurableSet_dyadicAnnulus 0) fun s hs ↦ ?_
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [dyadicAnnulus, h0] at hs; norm_num at hs
  rw [curvedDyadicDilation_homogeneousCurve hγ hk_pos hs0, inner_curvedDyadicDilation_left,
    abs_mul, abs_of_pos hk_pos, Complex.real_smul, mul_div_assoc', Complex.ofReal_mul ((2 : ℝ) ^ k)]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hk_pos.ne')

theorem curvedDyadicCancelMult_eq_zero_comp_dilation {d : ℕ} {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) (k : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    curvedDyadicCancelMult α γ k ξ =
      curvedDyadicCancelMult α γ 0 (curvedDyadicDilation α ((2 : ℝ) ^ k) ξ) := by
  rw [curvedDyadicCancelMult_apply, curvedDyadicCancelMult_apply,
    curvedDyadicAbsMult_eq_zero_comp_dilation hγ k ξ, zpow_zero, curvedDyadicDilation_one]

theorem anisotropicGaussianShell_nonneg {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) (j : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) : 0 ≤ anisotropicGaussianShell α j ξ := by
  rw [anisotropicGaussianShell_apply, sub_nonneg, Real.exp_le_exp]
  have hsq : ‖curvedDyadicDilation α ((2 : ℝ) ^ j) ξ‖ ^ 2 ≤
      ‖curvedDyadicDilation α ((2 : ℝ) ^ (j + 1)) ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [curvedDyadicDilation_apply, Real.norm_eq_abs, abs_mul]
    have hj_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
    have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := by rw [zpow_add_one₀ two_ne_zero]; linarith
    rw [abs_of_nonneg (Real.rpow_nonneg (zpow_nonneg zero_le_two j) _),
      abs_of_nonneg (Real.rpow_nonneg (zpow_nonneg zero_le_two (j + 1)) _)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (zpow_nonneg zero_le_two j) hle (hα i).le) (abs_nonneg _)) 2
  nlinarith [Real.pi_pos]

theorem sum_anisotropicGaussianShell_Icc {d : ℕ} (α : Fin d → ℝ) {m n : ℤ} (hmn : m ≤ n)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∑ j ∈ Finset.Icc m n, anisotropicGaussianShell α j ξ =
      Real.exp (-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ m) ξ‖ ^ 2) -
        Real.exp (-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ (n + 1)) ξ‖ ^ 2) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmn)
  have hn : n = m + (k : ℤ) := by linarith
  subst hn; clear hmn hk; induction k with
  | zero => simp [anisotropicGaussianShell_apply]
  | succ k ih =>
    have hIcc : Finset.Icc m (m + ((k + 1 : ℕ) : ℤ)) =
        insert (m + ((k + 1 : ℕ) : ℤ)) (Finset.Icc m (m + (k : ℤ))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      anisotropicGaussianShell_apply]
    push_cast; rw [show m + ((k : ℤ) + 1) = m + (k : ℤ) + 1 by ring]; ring

theorem sum_anisotropicGaussianShell_le_one {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (F : Finset ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ∑ j ∈ F, anisotropicGaussianShell α j ξ ≤ 1 := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  · let m := F.min' hne; let n := F.max' hne
    have hsub : ∑ j ∈ F, anisotropicGaussianShell α j ξ ≤
        ∑ j ∈ Finset.Icc m n, anisotropicGaussianShell α j ξ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le F j hj, Finset.le_max' F j hj⟩)
        fun j _ _ ↦ anisotropicGaussianShell_nonneg hα j ξ
    rw [sum_anisotropicGaussianShell_Icc α (Finset.min'_le F n (Finset.max'_mem F hne)) ξ] at hsub
    have h1 := Real.exp_le_one_iff.mpr
      (show -Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ m) ξ‖ ^ 2 ≤ 0 by
        nlinarith [Real.pi_pos, sq_nonneg ‖curvedDyadicDilation α ((2 : ℝ) ^ m) ξ‖])
    linarith [Real.exp_pos (-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ (n + 1)) ξ‖ ^ 2)]

theorem tendsto_sum_anisotropicGaussianShell {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), anisotropicGaussianShell α j ξ)
      atTop (𝓝 1) := by
  refine Filter.Tendsto.congr (fun N ↦ (sum_anisotropicGaussianShell_Icc α (by omega) ξ).symm) ?_
  have h1 : Tendsto
      (fun N : ℕ ↦ Real.exp (-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ (-(N : ℤ))) ξ‖ ^ 2))
      atTop (𝓝 1) := by
    have hcoord : ∀ i : Fin d, Tendsto
        (fun N : ℕ ↦ ‖curvedDyadicDilation α ((2 : ℝ) ^ (-(N : ℤ))) ξ i‖ ^ 2) atTop (𝓝 0) := by
      intro i
      rw [show (fun N : ℕ ↦ ‖curvedDyadicDilation α ((2 : ℝ) ^ (-(N : ℤ))) ξ i‖ ^ 2) =
          fun N : ℕ ↦ (((2 : ℝ) ^ (-(2 * α i))) ^ N) * (ξ i) ^ 2 by
        ext N; simp only [curvedDyadicDilation_apply, Real.norm_eq_abs, sq_abs, mul_pow]
        congr 1; rw [zpow_neg, zpow_natCast, Real.inv_rpow (by positivity), inv_pow,
          ← Real.rpow_natCast (_ ^ α i), ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two, Real.rpow_neg zero_le_two,
          inv_pow, ← Real.rpow_natCast (_ ^ (2 * α i)), ← Real.rpow_mul zero_le_two]
        congr 2; ring, show (0 : ℝ) = 0 * (ξ i) ^ 2 by ring]
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_).mul_const _
      rw [Real.rpow_neg zero_le_two]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by linarith [hα i]))
    have hnorm0 : Tendsto
        (fun N : ℕ ↦ ‖curvedDyadicDilation α ((2 : ℝ) ^ (-(N : ℤ))) ξ‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      have hfin : ∀ S : Finset (Fin d), Tendsto
          (fun N : ℕ ↦ ∑ i ∈ S, ‖curvedDyadicDilation α ((2 : ℝ) ^ (-(N : ℤ))) ξ i‖ ^ 2)
          atTop (𝓝 0) := fun S ↦ by
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s _ ih =>
          simp_rw [Finset.sum_cons]
          simpa only [add_zero] using (hcoord a).add ih
      exact hfin Finset.univ
    have hmul : Tendsto
        (fun N : ℕ ↦ -Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ (-(N : ℤ))) ξ‖ ^ 2)
        atTop (𝓝 0) := by simpa using hnorm0.const_mul (-Real.pi)
    simpa [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hmul
  have h2 : Tendsto
      (fun N : ℕ ↦ Real.exp (-Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ ((N : ℤ) + 1)) ξ‖ ^ 2))
      atTop (𝓝 0) := by
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, ξ i ≠ 0 := by
      by_contra h; push Not at h; exact hξ (by ext i; exact h i)
    have hinf : Tendsto
        (fun N : ℕ ↦ ‖curvedDyadicDilation α ((2 : ℝ) ^ ((N : ℤ) + 1)) ξ‖ ^ 2) atTop atTop := by
      refine tendsto_atTop_mono (fun N : ℕ ↦ ?_)
        ((tendsto_pow_atTop_atTop_of_one_lt
          (Real.one_lt_rpow one_lt_two (z := 2 * α i₀) (by linarith [hα i₀]))).atTop_mul_const
          (sq_pos_of_ne_zero hi₀))
      rw [EuclideanSpace.norm_sq_eq]
      refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin d ↦
        ‖curvedDyadicDilation α ((2 : ℝ) ^ ((N : ℤ) + 1)) ξ i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
      simp only [curvedDyadicDilation_apply, Real.norm_eq_abs, sq_abs, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hge : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ ((N : ℤ) + 1) := by
        rw [← zpow_natCast, zpow_add_one₀ two_ne_zero]
        linarith [zpow_pos (two_pos : (0 : ℝ) < 2) (N : ℤ)]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 * α i₀)), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast (_ ^ α i₀), ← Real.rpow_mul (zpow_nonneg zero_le_two _)]
      exact (show (2 : ℝ) ^ (2 * α i₀ * (N : ℝ)) = ((2 : ℝ) ^ N) ^ (α i₀ * 2) by
        rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two]; congr 1; ring).le.trans
        (Real.rpow_le_rpow (by positivity) hge (by linarith [hα i₀]))
    have hneg_inf : Tendsto
        (fun N : ℕ ↦ -Real.pi * ‖curvedDyadicDilation α ((2 : ℝ) ^ ((N : ℤ) + 1)) ξ‖ ^ 2)
        atTop atBot := by
      simpa only [neg_mul, Function.comp_def] using
        tendsto_neg_atTop_atBot.comp (hinf.const_mul_atTop Real.pi_pos)
    exact Real.tendsto_exp_atBot.comp hneg_inf
  simpa using h1.sub h2

end DyadicMultipliers

/-! ### 4. Exponential Localization and Shell Decay Theorems -/

section ShellDecay

private lemma norm_exp_I_sub_one_le (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := fun s ↦ by
    simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).cexp
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ)))
    (f' := fun u : ℝ ↦ Complex.I * Complex.exp (Complex.I * (u : ℂ)))
    (s := Set.univ) (C := 1) (fun s _ ↦ (hd s).hasDerivWithinAt)
    (fun s _ ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
    convex_univ (mem_univ 0) (mem_univ θ)

private lemma integrableOn_dyadic_phase {d : ℕ} {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun t : ℝ ↦
      Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ ξ (γ t) : ℝ) : ℂ)) / (t : ℂ))
      (dyadicAnnulus 0) volume ∧
    IntegrableOn (fun t : ℝ ↦
      Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ ξ (γ t) : ℝ) : ℂ)) / ((|t| : ℝ) : ℂ))
      (dyadicAnnulus 0) volume := by
  have hm : Measurable fun t : ℝ ↦
      Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ ξ (γ t) : ℝ) : ℂ)) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul
        ((continuous_inner.comp (continuous_const.prodMk continuous_id)).measurable.comp
          hγ.measurable))))
  refine ⟨(integrableOn_inv_abs_dyadicAnnulus 0).mono'
      (hm.div Complex.measurable_ofReal).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun t ↦ by
        rw [norm_div, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
          Real.norm_eq_abs, one_div]),
    (integrableOn_inv_abs_dyadicAnnulus 0).mono'
      (hm.div (Complex.continuous_ofReal.measurable.comp
        continuous_abs.measurable)).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun t ↦ by
        rw [norm_div, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
          Real.norm_eq_abs, abs_abs, one_div])⟩

private lemma curvedDyadicMult_zero_eq_sub_rpow_integral {d : ℕ} {α : Fin d → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) :
    ∃ σ : Fin d → ℝ, (∀ i, σ i = -1 ∨ σ i = 1) ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
      curvedDyadicMult γ 0 ξ =
        (∫ t in (1 : ℝ)..2, Complex.exp (Complex.I *
          ((-2 * Real.pi * ∑ i : Fin d, ξ i * t ^ α i : ℝ) : ℂ)) / (t : ℂ)) -
        (∫ t in (1 : ℝ)..2, Complex.exp (Complex.I *
          ((-2 * Real.pi * ∑ i : Fin d, (σ i * ξ i) * t ^ α i : ℝ) : ℂ)) / (t : ℂ)) ∧
      curvedDyadicAbsMult γ 0 ξ =
        (∫ t in (1 : ℝ)..2, Complex.exp (Complex.I *
          ((-2 * Real.pi * ∑ i : Fin d, ξ i * t ^ α i : ℝ) : ℂ)) / (t : ℂ)) +
        (∫ t in (1 : ℝ)..2, Complex.exp (Complex.I *
          ((-2 * Real.pi * ∑ i : Fin d, (σ i * ξ i) * t ^ α i : ℝ) : ℂ)) / (t : ℂ)) := by
  classical
  obtain ⟨_, _, hγ_adm⟩ := (isHomogeneousCurve_iff α γ).mp hγ
  let σ : Fin d → ℝ := fun i ↦ if ∀ t < 0, γ t i = -((-t) ^ α i) then -1 else 1
  have hγ_neg : ∀ i, ∀ t > 0, γ (-t) i = σ i * t ^ α i := fun i t ht ↦ by
    obtain ⟨_, hneg_i⟩ := (isAdmissiblePower_iff (α i) _).mp (hγ_adm i)
    dsimp [σ]; split_ifs with hodd
    · rw [hodd (-t) (neg_lt_zero.mpr ht), neg_neg]; ring
    · rw [hneg_i.resolve_left hodd (-t) (neg_lt_zero.mpr ht), neg_neg, one_mul]
  refine ⟨σ, fun i ↦ by dsimp [σ]; split_ifs <;> simp, fun ξ ↦ ?_⟩
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  obtain ⟨hint_g, hint_ga⟩ := integrableOn_dyadic_phase hγ ξ
  have hunion := dyadicAnnulus_eq_union 0; have hdisj := dyadicAnnulus_disjoint 0
  simp only [zpow_zero, zero_add, zpow_one] at hunion hdisj
  have hpos : ∀ t > 0, inner ℝ ξ (γ t) = ∑ i : Fin d, ξ i * t ^ α i := fun t ht ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [((isAdmissiblePower_iff (α i) _).mp (hγ_adm i)).1 t ht]; ring
  have hneg : ∀ t > 0, inner ℝ ξ (γ (-t)) = ∑ i : Fin d, (σ i * ξ i) * t ^ α i := fun t ht ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hγ_neg i t ht]; ring
  constructor
  · rw [curvedDyadicMult_apply]; change ∫ t in dyadicAnnulus 0, _ = _
    rw [hunion, setIntegral_union hdisj measurableSet_Ico
      (hint_g.mono_set (hunion ▸ subset_union_left))
      (hint_g.mono_set (hunion ▸ subset_union_right)),
      setIntegral_Ioc_neg_eq_Ico, add_comm, sub_eq_add_neg]; congr 1
    · rw [integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le h12]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [hpos t (zero_lt_one.trans ht.1)]
    · rw [integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le h12, ← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [hneg t (zero_lt_one.trans ht.1), Complex.ofReal_neg, div_neg]
  · rw [curvedDyadicAbsMult_apply]; change ∫ t in dyadicAnnulus 0, _ = _
    rw [hunion, setIntegral_union hdisj measurableSet_Ico
      (hint_ga.mono_set (hunion ▸ subset_union_left))
      (hint_ga.mono_set (hunion ▸ subset_union_right)),
      setIntegral_Ioc_neg_eq_Ico, add_comm]; congr 1
    · rw [integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le h12]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [hpos t (zero_lt_one.trans ht.1), abs_of_pos (zero_lt_one.trans ht.1)]
    · rw [integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le h12]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [hneg t (zero_lt_one.trans ht.1), abs_neg, abs_of_pos (zero_lt_one.trans ht.1)]

private lemma exists_zero_mult_bounds {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ ξ : EuclideanSpace ℝ (Fin d),
        ‖curvedDyadicMult γ 0 ξ‖ ≤ C * ‖ξ‖ ∧
        ‖curvedDyadicCancelMult α γ 0 ξ‖ ≤ C * ‖ξ‖) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
        ‖curvedDyadicMult γ 0 ξ‖ ≤ C * ‖ξ‖ ^ (-(1 / ((d : ℝ) + 1))) ∧
        ‖curvedDyadicCancelMult α γ 0 ξ‖ ≤ C * ‖ξ‖ ^ (-(1 / ((d : ℝ) + 1)))) := by
  obtain ⟨hα_pos, hα_mono, hγ_adm⟩ := (isHomogeneousCurve_iff α γ).mp hγ
  obtain ⟨C_osc, hC_osc_nn, hosc⟩ := exists_norm_integral_rpow_oscillatory_le hd hα_gt hα_mono
  obtain ⟨σ, hσ, hdecomp⟩ := curvedDyadicMult_zero_eq_sub_rpow_integral hγ
  let Mγ : ℝ := Real.sqrt (∑ i : Fin d, ((2 : ℝ) ^ α i) ^ 2)
  have hγ_bd : ∀ t ∈ dyadicAnnulus 0, ‖γ t‖ ≤ Mγ := fun t ht ↦ by
    have ht0 : t ≠ 0 := fun h0 ↦ by simp [dyadicAnnulus, h0] at ht; norm_num at ht
    refine nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _) ?_
    simp only [← sq]
    rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, (hγ_adm i).abs_eq_rpow ht0]
    exact pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow (abs_nonneg _) (by simpa [dyadicAnnulus] using ht.2.le) (hα_pos i).le) 2
  have hsmall_common : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖curvedDyadicMult γ 0 ξ‖ ≤ (4 * Real.pi * Real.log 2 * Mγ) * ‖ξ‖ ∧
      ‖curvedDyadicAbsMult γ 0 ξ - ((2 * Real.log 2 : ℝ) : ℂ)‖ ≤
        (4 * Real.pi * Real.log 2 * Mγ) * ‖ξ‖ := fun ξ ↦ by
    obtain ⟨hg, hga⟩ := integrableOn_dyadic_phase hγ ξ
    obtain ⟨h1, h1a⟩ := integrableOn_dyadic_phase hγ 0
    have hpt : ∀ t ∈ dyadicAnnulus 0,
        ‖Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ ξ (γ t) : ℝ) : ℂ)) - 1‖ / |t| ≤
          (2 * Real.pi * Mγ * ‖ξ‖) * (|t|)⁻¹ := fun t ht ↦ by
      rw [div_eq_mul_inv]; refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (abs_nonneg _))
      calc ‖Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ ξ (γ t) : ℝ) : ℂ)) - 1‖
          ≤ |-2 * Real.pi * inner ℝ ξ (γ t)| := norm_exp_I_sub_one_le _
        _ = 2 * Real.pi * |inner ℝ ξ (γ t)| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
        _ ≤ 2 * Real.pi * (‖ξ‖ * ‖γ t‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ (γ t)) (by positivity)
        _ ≤ 2 * Real.pi * (‖ξ‖ * Mγ) := by gcongr; exact hγ_bd t ht
        _ = 2 * Real.pi * Mγ * ‖ξ‖ := by ring
    refine ⟨?_, ?_⟩
    · rw [← sub_zero (curvedDyadicMult γ 0 ξ), ← curvedDyadicMult_zero_right γ 0,
        curvedDyadicMult_apply, curvedDyadicMult_apply, ← integral_sub hg h1]
      exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on (hg.sub h1).norm
        ((integrableOn_inv_abs_dyadicAnnulus 0).const_mul (2 * Real.pi * Mγ * ‖ξ‖))
        (measurableSet_dyadicAnnulus 0) fun t ht ↦ by
          simp only [Pi.sub_apply, inner_zero_left, mul_zero, Complex.ofReal_zero,
            Complex.exp_zero, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs]
          exact hpt t ht).trans_eq (by rw [integral_const_mul,
            setIntegral_inv_abs_dyadicAnnulus]; ring))
    · rw [← curvedDyadicAbsMult_zero_right γ 0, curvedDyadicAbsMult_apply,
        curvedDyadicAbsMult_apply, ← integral_sub hga h1a]
      exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on (hga.sub h1a).norm
        ((integrableOn_inv_abs_dyadicAnnulus 0).const_mul (2 * Real.pi * Mγ * ‖ξ‖))
        (measurableSet_dyadicAnnulus 0) fun t ht ↦ by
          simp only [Pi.sub_apply, inner_zero_left, mul_zero, Complex.ofReal_zero,
            Complex.exp_zero, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_abs]
          exact hpt t ht).trans_eq (by rw [integral_const_mul,
            setIntegral_inv_abs_dyadicAnnulus]; ring))
  let C : ℝ := max (4 * Real.pi * Real.log 2 * Mγ + 2 * Real.pi * Real.log 2 + 4 * Real.log 2)
    (2 * C_osc + 4 * Real.log 2 + 2 * Real.log 2 / Real.pi)
  have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hCl : 4 * Real.pi * Real.log 2 * Mγ + 2 * Real.pi * Real.log 2 + 4 * Real.log 2 ≤ C :=
    le_max_left _ _
  have hCr : 2 * C_osc + 4 * Real.log 2 + 2 * Real.log 2 / Real.pi ≤ C := le_max_right _ _
  have hpi_nn : 0 ≤ 2 * Real.log 2 / Real.pi := div_nonneg (by positivity) Real.pi_pos.le
  refine ⟨C, (by positivity : 0 ≤ 2 * C_osc + 4 * Real.log 2 + 2 * Real.log 2 / Real.pi).trans hCr,
    fun ξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · have ⟨h1, h2⟩ := hsmall_common ξ
    have h4log : 0 ≤ 4 * Real.log 2 := by positivity
    have h2pilog : 0 ≤ 2 * Real.pi * Real.log 2 := by positivity
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg ξ)), ?_⟩
    rcases le_or_gt ‖ξ‖ 1 with hle1 | hgt1
    · rw [show curvedDyadicCancelMult α γ 0 ξ =
          (curvedDyadicAbsMult γ 0 ξ - ((2 * Real.log 2 : ℝ) : ℂ)) +
          ((2 * Real.log 2 : ℝ) : ℂ) * ((1 - Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) by
        rw [curvedDyadicCancelMult_apply, zpow_zero, curvedDyadicDilation_one, Complex.ofReal_sub,
          Complex.ofReal_one, Complex.ofReal_exp]; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by nlinarith [Real.pi_pos, sq_nonneg ‖ξ‖])))]
      have hexp : 1 - Real.exp (-Real.pi * ‖ξ‖ ^ 2) ≤ Real.pi * ‖ξ‖ ^ 2 := by
        linarith [Real.add_one_le_exp (-Real.pi * ‖ξ‖ ^ 2)]
      have hsq : ‖ξ‖ ^ 2 ≤ ‖ξ‖ := by nlinarith [norm_nonneg ξ]
      have h1' := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 * Real.log 2 by positivity)
      have h2' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le)
        (show 0 ≤ 2 * Real.log 2 by positivity)
      have hsum_le := mul_le_mul_of_nonneg_right (show 4 * Real.pi * Real.log 2 * Mγ +
        2 * Real.pi * Real.log 2 ≤ C by linarith) (norm_nonneg ξ)
      linarith
    · have htriv := norm_curvedDyadicCancelMult_le α γ 0 ξ; nlinarith
  · let ξ' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ σ i * ξ i
    have hnorm_eq : ‖ξ'‖ = ‖ξ‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ξ', Real.norm_eq_abs, abs_mul]; rcases hσ i with h | h <;> simp [h]
    have hI1 := hosc ξ hξ
    have hI2 := hosc ξ' fun h0 ↦ hξ (norm_eq_zero.mp (by rw [← hnorm_eq, h0, norm_zero]))
    rw [hnorm_eq] at hI2; have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hrp_nn : 0 ≤ ‖ξ‖ ^ (-(1 / ((d : ℝ) + 1))) := Real.rpow_nonneg hξ_pos.le _
    constructor
    · rw [(hdecomp ξ).1]; refine (norm_sub_le _ _).trans ?_
      have hsum : ‖∫ t in (1 : ℝ)..2, Complex.exp (Complex.I *
            ((-2 * Real.pi * ∑ i : Fin d, ξ i * t ^ α i : ℝ) : ℂ)) / (t : ℂ)‖ +
          ‖∫ t in (1 : ℝ)..2, Complex.exp (Complex.I *
            ((-2 * Real.pi * ∑ i : Fin d, (σ i * ξ i) * t ^ α i : ℝ) : ℂ)) / (t : ℂ)‖ ≤
          2 * C_osc * ‖ξ‖ ^ (-(1 / ((d : ℝ) + 1))) := by linarith
      exact hsum.trans (mul_le_mul_of_nonneg_right (by linarith) hrp_nn)
    · rcases le_or_gt ‖ξ‖ 1 with hle1 | hgt1
      · have hrp1 : 1 ≤ ‖ξ‖ ^ (-(1 / ((d : ℝ) + 1))) := by
          rw [Real.rpow_neg hξ_pos.le]
          exact (one_le_inv₀ (Real.rpow_pos_of_pos hξ_pos _)).mpr
            (Real.rpow_le_one hξ_pos.le hle1 (by positivity))
        have htriv := norm_curvedDyadicCancelMult_le α γ 0 ξ; nlinarith
      · rw [curvedDyadicCancelMult_apply, zpow_zero, curvedDyadicDilation_one]
        refine (norm_sub_le _ _).trans ?_
        have habs : ‖curvedDyadicAbsMult γ 0 ξ‖ ≤ 2 * C_osc * ‖ξ‖ ^ (-(1 / ((d : ℝ) + 1))) := by
          rw [(hdecomp ξ).2]; refine (norm_add_le _ _).trans ?_; linarith
        have h1 : Real.exp (-Real.pi * ‖ξ‖ ^ 2) ≤ (Real.pi * ‖ξ‖ ^ 2)⁻¹ := by
          rw [neg_mul, Real.exp_neg]
          exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (Real.pi * ‖ξ‖ ^ 2)])
        have h2 : (‖ξ‖ ^ 2)⁻¹ ≤ ‖ξ‖ ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]; exact inv_anti₀ hξ_pos (by nlinarith)
        have h3 : ‖ξ‖ ^ (-1 : ℝ) ≤ ‖ξ‖ ^ (-(1 / ((d : ℝ) + 1))) :=
          Real.rpow_le_rpow_of_exponent_le hgt1.le <| by
            rw [neg_le_neg_iff]
            exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)
        have hgauss : Real.exp (-Real.pi * ‖ξ‖ ^ 2) ≤ Real.pi⁻¹ * ‖ξ‖ ^ (-(1 / ((d : ℝ) + 1))) :=
          (by simpa [mul_inv_rev, mul_comm] using h1 : _ ≤ Real.pi⁻¹ * (‖ξ‖ ^ 2)⁻¹).trans
            (mul_le_mul_of_nonneg_left (h2.trans h3) (inv_nonneg.mpr Real.pi_pos.le))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_exp_ofReal]
        have := mul_le_mul_of_nonneg_left hgauss (show 0 ≤ 2 * Real.log 2 by positivity)
        have hgb : 2 * Real.log 2 * Real.exp (-Real.pi * ‖ξ‖ ^ 2) ≤
            (2 * Real.log 2 / Real.pi) * ‖ξ‖ ^ (-(1 / ((d : ℝ) + 1))) := by
          linarith [show 2 * Real.log 2 * (Real.pi⁻¹ * ‖ξ‖ ^ (-(1 / ((d : ℝ) + 1)))) =
            (2 * Real.log 2 / Real.pi) * ‖ξ‖ ^ (-(1 / ((d : ℝ) + 1))) by ring]
        nlinarith

private lemma exists_anisotropic_localization {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β : ℝ, 0 < β ∧
      ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
        ∃ k₀ : ℤ, ∀ k : ℤ,
          ‖curvedDyadicMult γ k ξ‖ ≤ C * (2 : ℝ) ^ (-β * |((k - k₀ : ℤ) : ℝ)|) ∧
          ‖curvedDyadicCancelMult α γ k ξ‖ ≤ C * (2 : ℝ) ^ (-β * |((k - k₀ : ℤ) : ℝ)|) ∧
          anisotropicGaussianShell α k ξ ≤ C * (2 : ℝ) ^ (-β * |((k - k₀ : ℤ) : ℝ)|) := by
  obtain ⟨hα_pos, hα_mono, _⟩ := (isHomogeneousCurve_iff α γ).mp hγ
  obtain ⟨C₀, hC₀_nn, hsmall, hlarge⟩ := exists_zero_mult_bounds hd hα_gt hγ
  let i₀ : Fin d := ⟨0, hd⟩; let δ : ℝ := 1 / ((d : ℝ) + 1); let β : ℝ := α i₀ * δ
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    dsimp only [δ]; exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hβ_pos : 0 < β := mul_pos (hα_pos i₀) hδ_pos
  have hβ_le : β ≤ α i₀ := by nlinarith [hα_pos i₀]
  have hd_le_2d : (d : ℝ) ≤ (2 : ℝ) ^ (d : ℤ) := by
    rw [zpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  let C₁ : ℝ := C₀ * Real.sqrt d * (2 : ℝ) ^ α i₀; let C₂ : ℝ := C₀ * (d : ℝ) ^ β
  let C₃ : ℝ := (4 * Real.log 2 + 1) * (2 : ℝ) ^ (β * ((d : ℝ) + 2))
  let C₄ : ℝ := Real.pi * (d : ℝ) * (2 : ℝ) ^ (4 * α i₀)
  let C₅ : ℝ := ((d : ℝ) ^ (2 * α i₀)) / Real.pi
  let C : ℝ := max (max C₁ C₂) (max C₃ (max C₄ C₅))
  refine ⟨C, (by positivity : 0 ≤ C₁).trans ((le_max_left _ _).trans (le_max_left _ _)),
    β, hβ_pos, fun ξ hξ ↦ ?_⟩
  have hρ_pos : 0 < anisotropicNorm α ξ := lt_of_le_of_ne (anisotropicNorm_nonneg α ξ)
    (Ne.symm (mt (anisotropicNorm_eq_zero_iff hα_pos ξ).mp hξ))
  let k₀ : ℤ := -⌊Real.logb 2 (anisotropicNorm α ξ)⌋
  have hk₀_bd : 1 ≤ (2 : ℝ) ^ k₀ * anisotropicNorm α ξ ∧
    (2 : ℝ) ^ k₀ * anisotropicNorm α ξ < 2 := by
    have h1 : (2 : ℝ) ^ ⌊Real.logb 2 (anisotropicNorm α ξ)⌋ ≤ anisotropicNorm α ξ := by
      rw [← Real.rpow_intCast]
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le _)).trans_eq
        (Real.rpow_logb two_pos (by norm_num) hρ_pos)
    have h2 : anisotropicNorm α ξ < (2 : ℝ) ^ ⌊Real.logb 2 (anisotropicNorm α ξ)⌋ * 2 := by
      rw [← zpow_add_one₀ two_ne_zero, ← Real.rpow_intCast]; push_cast
      exact (Real.rpow_logb two_pos (by norm_num) hρ_pos).symm.trans_lt
        (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Int.lt_floor_add_one _))
    have h2p : (0 : ℝ) < (2 : ℝ) ^ ⌊Real.logb 2 (anisotropicNorm α ξ)⌋ := zpow_pos two_pos _
    dsimp only [k₀]; rw [zpow_neg]
    exact ⟨(one_le_inv_mul₀ h2p).mpr h1, (inv_mul_lt_iff₀ h2p).mpr (by linarith)⟩
  refine ⟨k₀, fun k ↦ ?_⟩
  let n : ℤ := k - k₀; let η := curvedDyadicDilation α ((2 : ℝ) ^ k) ξ
  let η' := curvedDyadicDilation α ((2 : ℝ) ^ (k + 1)) ξ; let W : ℝ := (2 : ℝ) ^ (-β * |(n : ℝ)|)
  have hρ_k : ∀ j : ℤ,
      (2 : ℝ) ^ (j - k₀) ≤ anisotropicNorm α (curvedDyadicDilation α ((2 : ℝ) ^ j) ξ) ∧
      anisotropicNorm α (curvedDyadicDilation α ((2 : ℝ) ^ j) ξ) ≤ (2 : ℝ) ^ (j - k₀ + 1) := by
    intro j
    have hj_eq : (2 : ℝ) ^ j = (2 : ℝ) ^ (j - k₀) * (2 : ℝ) ^ k₀ := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    rw [anisotropicNorm_curvedDyadicDilation hα_pos (zpow_nonneg zero_le_two j), hj_eq,
      zpow_add_one₀ two_ne_zero]
    have hp : (0 : ℝ) < (2 : ℝ) ^ (j - k₀) := zpow_pos two_pos _
    exact ⟨by nlinarith [hk₀_bd.1], by nlinarith [hk₀_bd.2]⟩
  have ⟨hρ_lo, hρ_hi⟩ := hρ_k k
  have hη_ne : η ≠ 0 := fun h0 ↦ by
    have := congrArg (anisotropicNorm α) h0
    rw [(anisotropicNorm_eq_zero_iff hα_pos 0).mpr rfl] at this
    linarith [zpow_pos (two_pos : (0 : ℝ) < 2) n]
  have hC1 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC3 : C₃ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC4 : C₄ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC5 : C₅ ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hlarge_norm : (d : ℤ) ≤ n → ((2 : ℝ) ^ n / d) ^ α i₀ ≤ ‖η‖ := fun hbig ↦
    (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hρ_lo (Nat.cast_nonneg d))
      (hα_pos i₀).le).trans (anisotropicNorm_div_rpow_le_norm hd hα_pos hα_mono
        ((hd_le_2d.trans (zpow_le_zpow_right₀ one_le_two hbig)).trans hρ_lo))
  have hmid_W : -1 ≤ n → n < (d : ℤ) → 1 ≤ (2 : ℝ) ^ (β * ((d : ℝ) + 2)) * W := fun h1 h2 ↦ by
    dsimp only [W]; rw [← Real.rpow_add two_pos]
    have h1' : (-1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    have h2' : (n : ℝ) < (d : ℝ) := by exact_mod_cast h2
    have habs : |(n : ℝ)| ≤ (d : ℝ) + 2 :=
      abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) d], by linarith⟩
    exact Real.one_le_rpow one_le_two (by nlinarith)
  have hexp_le1 : Real.exp (-Real.pi * ‖η‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖η‖])
  have hmult : ‖curvedDyadicMult γ k ξ‖ ≤ C * W ∧ ‖curvedDyadicCancelMult α γ k ξ‖ ≤ C * W := by
    rw [curvedDyadicMult_eq_zero_comp_dilation hγ k ξ,
      curvedDyadicCancelMult_eq_zero_comp_dilation hγ k ξ]
    rcases lt_or_ge n 0 with hneg | hnn
    · have hnorm := norm_le_sqrt_mul_anisotropicNorm_rpow hd hα_pos hα_mono
        (hρ_hi.trans (zpow_le_one_of_nonpos₀ one_le_two (by omega)))
      have hr : ((2 : ℝ) ^ (n + 1)) ^ α i₀ ≤ (2 : ℝ) ^ α i₀ * W := by
        rw [zpow_add_one₀ two_ne_zero, Real.mul_rpow (zpow_nonneg zero_le_two n) zero_le_two,
          ← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul zero_le_two, mul_comm _ ((2 : ℝ) ^ α i₀)]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
          (by positivity)
        have hn_neg : (n : ℝ) < 0 := by exact_mod_cast hneg
        rw [abs_of_neg hn_neg]; nlinarith
      have h1 : anisotropicNorm α η ^ α i₀ ≤ ((2 : ℝ) ^ (n + 1)) ^ α i₀ :=
        Real.rpow_le_rpow (anisotropicNorm_nonneg _ _) hρ_hi (hα_pos i₀).le
      have hbd : C₀ * ‖η‖ ≤ C₁ * W :=
        (mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul_of_nonneg_left h1
          (Real.sqrt_nonneg _))) hC₀_nn).trans <|
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _))
            hC₀_nn).trans_eq (by dsimp [C₁]; ring)
      exact ⟨((hsmall η).1.trans hbd).trans (mul_le_mul_of_nonneg_right hC1 (by positivity)),
        ((hsmall η).2.trans hbd).trans (mul_le_mul_of_nonneg_right hC1 (by positivity))⟩
    · rcases lt_or_ge n (d : ℤ) with hmid | hbig
      · have hW := hmid_W (by omega) hmid
        have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        exact ⟨((norm_curvedDyadicMult_le _ _ _).trans (show 2 * Real.log 2 ≤ C₃ * W by
            dsimp [C₃]; rw [mul_assoc]; nlinarith)).trans
            (mul_le_mul_of_nonneg_right hC3 (by positivity)),
          ((norm_curvedDyadicCancelMult_le _ _ _ _).trans (show 4 * Real.log 2 ≤ C₃ * W by
            dsimp [C₃]; rw [mul_assoc]; nlinarith)).trans
            (mul_le_mul_of_nonneg_right hC3 (by positivity))⟩
      · have hlo := hlarge_norm hbig
        have hpos : 0 < ((2 : ℝ) ^ n / d) ^ α i₀ :=
          Real.rpow_pos_of_pos (div_pos (zpow_pos two_pos n) (Nat.cast_pos.mpr hd)) _
        have hrpow : ‖η‖ ^ (-δ) ≤ (d : ℝ) ^ β * W := by
          have h1 : ‖η‖ ^ (-δ) ≤ (((2 : ℝ) ^ n / d) ^ α i₀) ^ (-δ) := by
            rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg hpos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hpos _)
              (Real.rpow_le_rpow hpos.le hlo hδ_pos.le)
          refine h1.trans_eq ?_
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnn
          dsimp only [β, W]
          rw [← Real.rpow_mul (by positivity),
            Real.div_rpow (zpow_nonneg zero_le_two n) (Nat.cast_nonneg d), div_eq_mul_inv,
            ← Real.rpow_neg (Nat.cast_nonneg d), ← Real.rpow_intCast (2 : ℝ),
            ← Real.rpow_mul zero_le_two, abs_of_nonneg hn_nn]; ring_nf
        have hbd : C₀ * ‖η‖ ^ (-δ) ≤ C₂ * W :=
          (mul_le_mul_of_nonneg_left hrpow hC₀_nn).trans_eq (by dsimp [C₂]; ring)
        exact ⟨((hlarge η hη_ne).1.trans hbd).trans
            (mul_le_mul_of_nonneg_right hC2 (by positivity)),
          ((hlarge η hη_ne).2.trans hbd).trans
            (mul_le_mul_of_nonneg_right hC2 (by positivity))⟩
  refine ⟨hmult.1, hmult.2, ?_⟩
  rcases lt_or_ge n (-1) with hneg2 | hge1
  · have hρ' : anisotropicNorm α η' ≤ (2 : ℝ) ^ (n + 2) := by
      simpa only [show k + 1 - k₀ + 1 = n + 2 by omega] using (hρ_k (k + 1)).2
    have hnorm := norm_le_sqrt_mul_anisotropicNorm_rpow hd hα_pos hα_mono
      (hρ'.trans (zpow_le_one_of_nonpos₀ one_le_two (by omega)))
    have hshell : anisotropicGaussianShell α k ξ ≤ Real.pi * ‖η'‖ ^ 2 := by
      rw [anisotropicGaussianShell_apply]; linarith [Real.add_one_le_exp (-Real.pi * ‖η'‖ ^ 2)]
    have hsq : ‖η'‖ ^ 2 ≤ (d : ℝ) * (2 : ℝ) ^ (4 * α i₀) * (2 : ℝ) ^ (2 * α i₀ * (n : ℝ)) := by
      have h1 : anisotropicNorm α η' ^ α i₀ ≤ ((2 : ℝ) ^ (n + 2)) ^ α i₀ :=
        Real.rpow_le_rpow (anisotropicNorm_nonneg _ _) hρ' (hα_pos i₀).le
      refine (pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans
        (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))) 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), ← Real.rpow_natCast (_ ^ α i₀),
        ← Real.rpow_mul (zpow_nonneg zero_le_two _), ← Real.rpow_intCast (2 : ℝ),
        ← Real.rpow_mul zero_le_two, mul_assoc, ← Real.rpow_add two_pos]; congr 2; push_cast; ring
    have hexp : (2 : ℝ) ^ (2 * α i₀ * (n : ℝ)) ≤ W := Real.rpow_le_rpow_of_exponent_le one_le_two
      (by have hn_neg : (n : ℝ) < 0 := by exact_mod_cast (by omega : n < 0)
          rw [abs_of_neg hn_neg]; nlinarith [hα_pos i₀])
    exact (hshell.trans (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le)).trans <|
      ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq' (by dsimp [C₄]; ring)).trans
        (mul_le_mul_of_nonneg_right hC4 (by positivity))
  · rcases lt_or_ge n (d : ℤ) with hmid | hbig
    · have hW := hmid_W hge1 hmid
      have h1 : anisotropicGaussianShell α k ξ ≤ 1 := by
        rw [anisotropicGaussianShell_apply]; linarith [Real.exp_pos (-Real.pi * ‖η'‖ ^ 2)]
      have hC3W : 1 ≤ C₃ * W := by
        dsimp [C₃]; rw [mul_assoc]
        have : 0 ≤ 4 * Real.log 2 := by positivity
        nlinarith
      exact (h1.trans hC3W).trans (mul_le_mul_of_nonneg_right hC3 (by positivity))
    · have hlo := hlarge_norm hbig
      have hpos : 0 < ((2 : ℝ) ^ n / d) ^ α i₀ :=
        Real.rpow_pos_of_pos (div_pos (zpow_pos two_pos n) (Nat.cast_pos.mpr hd)) _
      have hshell : anisotropicGaussianShell α k ξ ≤
          (Real.pi * (((2 : ℝ) ^ n / d) ^ α i₀) ^ 2)⁻¹ := by
        rw [anisotropicGaussianShell_apply]
        have h1 : Real.exp (-Real.pi * ‖η‖ ^ 2) ≤ (Real.pi * ‖η‖ ^ 2)⁻¹ := by
          rw [neg_mul, Real.exp_neg]
          exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (Real.pi * ‖η‖ ^ 2)])
        have h2 := inv_anti₀ (by positivity : 0 < Real.pi * (((2 : ℝ) ^ n / d) ^ α i₀) ^ 2)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hlo 2) Real.pi_pos.le)
        linarith [Real.exp_pos (-Real.pi * ‖η'‖ ^ 2)]
      have hrew : (Real.pi * (((2 : ℝ) ^ n / d) ^ α i₀) ^ 2)⁻¹ =
          C₅ * (2 : ℝ) ^ (-2 * α i₀ * (n : ℝ)) := by
        rw [← Real.rpow_natCast (_ ^ α i₀), ← Real.rpow_mul (by positivity),
          Real.div_rpow (zpow_nonneg zero_le_two n) (Nat.cast_nonneg d),
          ← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul zero_le_two,
          show -2 * α i₀ * (n : ℝ) = -(2 * α i₀ * (n : ℝ)) by ring, Real.rpow_neg zero_le_two]
        dsimp [C₅]
        rw [show (2 : ℝ) ^ ((n : ℝ) * (α i₀ * 2)) = (2 : ℝ) ^ (2 * α i₀ * (n : ℝ)) by congr 1; ring,
          show (d : ℝ) ^ (α i₀ * 2) = (d : ℝ) ^ (2 * α i₀) by congr 1; ring]
        field_simp [Real.pi_pos.ne', (Real.rpow_pos_of_pos two_pos _).ne',
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _).ne']
      have hexp : (2 : ℝ) ^ (-2 * α i₀ * (n : ℝ)) ≤ W := Real.rpow_le_rpow_of_exponent_le one_le_two
        (by have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 0 ≤ n)
            rw [abs_of_nonneg hn_nn]; nlinarith [hα_pos i₀])
      exact (hshell.trans_eq hrew).trans <| (mul_le_mul_of_nonneg_left hexp (by positivity)).trans
        (mul_le_mul_of_nonneg_right hC5 (by positivity))

private lemma sum_two_rpow_neg_abs_sub_le {r : ℝ} (hr : 0 < r) (k₀ : ℤ) (F : Finset ℤ) :
    ∑ k ∈ F, (2 : ℝ) ^ (-r * |((k - k₀ : ℤ) : ℝ)|) ≤ 2 / (1 - (2 : ℝ) ^ (-r)) := by
  let q : ℝ := (2 : ℝ) ^ (-r); have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    dsimp [q]; rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hr)
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have hgeom : ∀ S : Finset ℕ, ∑ n ∈ S, q ^ n ≤ 1 / (1 - q) := fun S ↦ by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.sum_empty]; exact div_nonneg zero_le_one h1q.le
    · let M := S.max' hne + 1
      calc ∑ n ∈ S, q ^ n ≤ ∑ n ∈ Finset.range M, q ^ n :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Finset.le_max' S n hn))) fun _ _ _ ↦ pow_nonneg hq_nn _
        _ = (1 - q ^ M) / (1 - q) := by
            rw [geom_sum_eq hq_lt.ne M, ← neg_sub 1 (q ^ M), ← neg_sub 1 q, neg_div_neg_eq]
        _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_nn M]) h1q.le
  rw [← Finset.sum_filter_add_sum_filter_not F (fun k ↦ k₀ ≤ k)]
  have hpos_le : ∑ k ∈ F.filter (fun k ↦ k₀ ≤ k), (2 : ℝ) ^ (-r * |((k - k₀ : ℤ) : ℝ)|) ≤
      1 / (1 - q) := by
    refine (Eq.trans ?_ (Finset.sum_image (s := F.filter (fun k ↦ k₀ ≤ k)) (f := fun n ↦ q ^ n)
      (g := fun k : ℤ ↦ (k - k₀).toNat) (fun a ha b hb hab ↦ by
        dsimp only at hab; have := (Finset.mem_filter.mp ha).2
        have := (Finset.mem_filter.mp hb).2; omega)).symm).le.trans (hgeom _)
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := (Finset.mem_filter.mp hk).2
    rw [abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ k - k₀)),
      show ((k - k₀ : ℤ) : ℝ) = ((k - k₀).toNat : ℝ) by
        exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ k - k₀)).symm]
    dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  have hneg_le : ∑ k ∈ F.filter (fun k ↦ ¬k₀ ≤ k), (2 : ℝ) ^ (-r * |((k - k₀ : ℤ) : ℝ)|) ≤
      1 / (1 - q) := by
    refine (Eq.trans ?_ (Finset.sum_image (s := F.filter (fun k ↦ ¬k₀ ≤ k)) (f := fun n ↦ q ^ n)
      (g := fun k : ℤ ↦ (k₀ - k).toNat) (fun a ha b hb hab ↦ by
        dsimp only at hab; have := (Finset.mem_filter.mp ha).2
        have := (Finset.mem_filter.mp hb).2; omega)).symm).le.trans (hgeom _)
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := (Finset.mem_filter.mp hk).2
    have hnat : ((k₀ - k).toNat : ℝ) = -((k - k₀ : ℤ) : ℝ) := by
      have h1 : (((k₀ - k).toNat : ℤ) : ℝ) = ((k₀ - k : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at h1 ⊢; linarith
    rw [abs_of_neg (by exact_mod_cast (by omega : k - k₀ < 0)), ← hnat]
    dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  exact (add_le_add hpos_le hneg_le).trans_eq (by dsimp [q]; ring)

private lemma one_sub_two_rpow_neg_pos {r : ℝ} (hr : 0 < r) : 0 < 1 - (2 : ℝ) ^ (-r) := by
  rw [sub_pos, Real.rpow_neg zero_le_two]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hr)

/-- **Uniform $\ell^1$ sum bound for dyadic odd multipliers**. -/
theorem exists_sum_norm_curvedDyadicMult_le {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Finset ℤ) (ξ : EuclideanSpace ℝ (Fin d)),
      ∑ k ∈ F, ‖curvedDyadicMult γ k ξ‖ ≤ C := by
  obtain ⟨C₀, hC₀_nn, β, hβ_pos, hloc⟩ := exists_anisotropic_localization hd hα_gt hγ
  have h1q := one_sub_two_rpow_neg_pos hβ_pos
  refine ⟨C₀ * (2 / (1 - (2 : ℝ) ^ (-β))), by positivity, fun F ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [curvedDyadicMult_zero_right, norm_zero, Finset.sum_const_zero]; positivity
  · obtain ⟨k₀, hk₀⟩ := hloc ξ hξ
    exact ((Finset.sum_le_sum fun k _ ↦ (hk₀ k).1).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left (sum_two_rpow_neg_abs_sub_le hβ_pos k₀ F) hC₀_nn)

/-- **Exponential off-diagonal decay of cancelled unsigned multipliers against Gaussian shells**. -/
theorem exists_decay_curvedDyadicCancelMult_mul_shell {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (j : ℤ) (F : Finset ℤ) (ξ : EuclideanSpace ℝ (Fin d)),
      ∑ k ∈ F, ‖curvedDyadicCancelMult α γ k ξ‖ ^ 2 *
          anisotropicGaussianShell α (j + k) ξ ^ 2 ≤ C * (2 : ℝ) ^ (-ε * |(j : ℝ)|) := by
  obtain ⟨hα_pos, _, _⟩ := (isHomogeneousCurve_iff α γ).mp hγ
  obtain ⟨C₀, hC₀_nn, β, hβ_pos, hloc⟩ := exists_anisotropic_localization hd hα_gt hγ
  have h1q := one_sub_two_rpow_neg_pos hβ_pos
  refine ⟨C₀ ^ 4 * (2 / (1 - (2 : ℝ) ^ (-β))), by positivity, β, hβ_pos, fun j F ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [curvedDyadicCancelMult_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, Finset.sum_const_zero]; positivity
  · obtain ⟨k₀, hk₀⟩ := hloc ξ hξ
    let w : ℤ → ℝ := fun m ↦ (2 : ℝ) ^ (-β * |((m - k₀ : ℤ) : ℝ)|)
    have hterm : ∀ k ∈ F, ‖curvedDyadicCancelMult α γ k ξ‖ ^ 2 *
        anisotropicGaussianShell α (j + k) ξ ^ 2 ≤
        C₀ ^ 4 * (2 : ℝ) ^ (-β * |(j : ℝ)|) * w k := fun k _ ↦ by
      have htri : |(j : ℝ)| ≤ |((j + k - k₀ : ℤ) : ℝ)| + |((k - k₀ : ℤ) : ℝ)| := by
        rw [show (j : ℝ) = ((j + k - k₀ : ℤ) : ℝ) - ((k - k₀ : ℤ) : ℝ) by push_cast; ring]
        exact abs_sub _ _
      have hexp : w k ^ 2 * w (j + k) ^ 2 ≤ (2 : ℝ) ^ (-β * |(j : ℝ)|) * w k := by
        dsimp [w]; rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        push_cast at htri ⊢
        nlinarith [abs_nonneg ((j : ℝ) + (k : ℝ) - (k₀ : ℝ)), abs_nonneg ((k : ℝ) - (k₀ : ℝ))]
      exact ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hk₀ k).2.1 2)
          (pow_le_pow_left₀ (anisotropicGaussianShell_nonneg hα_pos _ _) (hk₀ (j + k)).2.2 2)
          (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left hexp (pow_nonneg hC₀_nn 4)).trans_eq (by ring))
    exact ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left (sum_two_rpow_neg_abs_sub_le hβ_pos k₀ F)
        (by positivity)).trans_eq (by ring))

/-- **Exponential double-shell off-diagonal decay for dyadic odd multipliers**. -/
theorem exists_decay_curvedDyadicMult_mul_double_shell {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα_gt : ∀ i, 1 < α i) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : IsHomogeneousCurve α γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (a b : ℤ) (F : Finset ℤ) (ξ : EuclideanSpace ℝ (Fin d)),
      ∑ k ∈ F, anisotropicGaussianShell α (k + a) ξ * ‖curvedDyadicMult γ k ξ‖ *
          anisotropicGaussianShell α (k + b) ξ ≤
        C * (2 : ℝ) ^ (-ε * (|(a : ℝ)| + |(b : ℝ)|)) := by
  obtain ⟨hα_pos, _, _⟩ := (isHomogeneousCurve_iff α γ).mp hγ
  obtain ⟨C₀, hC₀_nn, β, hβ_pos, hloc⟩ := exists_anisotropic_localization hd hα_gt hγ
  let ε : ℝ := β / 3; have hε_pos : 0 < ε := by positivity
  have h1q := one_sub_two_rpow_neg_pos hε_pos
  refine ⟨C₀ ^ 3 * (2 / (1 - (2 : ℝ) ^ (-ε))), by positivity, ε, hε_pos, fun a b F ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [curvedDyadicMult_zero_right, norm_zero, mul_zero, zero_mul,
      Finset.sum_const_zero]; positivity
  · obtain ⟨k₀, hk₀⟩ := hloc ξ hξ
    let w : ℤ → ℝ := fun m ↦ (2 : ℝ) ^ (-β * |((m - k₀ : ℤ) : ℝ)|)
    have hterm : ∀ k ∈ F, anisotropicGaussianShell α (k + a) ξ * ‖curvedDyadicMult γ k ξ‖ *
        anisotropicGaussianShell α (k + b) ξ ≤
        C₀ ^ 3 * (2 : ℝ) ^ (-ε * (|(a : ℝ)| + |(b : ℝ)|)) *
          (2 : ℝ) ^ (-ε * |((k - k₀ : ℤ) : ℝ)|) := fun k _ ↦ by
      have ha : |(a : ℝ)| ≤ |((k + a - k₀ : ℤ) : ℝ)| + |((k - k₀ : ℤ) : ℝ)| := by
        rw [show (a : ℝ) = ((k + a - k₀ : ℤ) : ℝ) - ((k - k₀ : ℤ) : ℝ) by push_cast; ring]
        exact abs_sub _ _
      have hb : |(b : ℝ)| ≤ |((k + b - k₀ : ℤ) : ℝ)| + |((k - k₀ : ℤ) : ℝ)| := by
        rw [show (b : ℝ) = ((k + b - k₀ : ℤ) : ℝ) - ((k - k₀ : ℤ) : ℝ) by push_cast; ring]
        exact abs_sub _ _
      have hexp : w (k + a) * w k * w (k + b) ≤ (2 : ℝ) ^ (-ε * (|(a : ℝ)| + |(b : ℝ)|)) *
          (2 : ℝ) ^ (-ε * |((k - k₀ : ℤ) : ℝ)|) := by
        dsimp [w]; rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        dsimp [ε]; nlinarith [abs_nonneg ((k + a - k₀ : ℤ) : ℝ),
          abs_nonneg ((k + b - k₀ : ℤ) : ℝ), abs_nonneg ((k - k₀ : ℤ) : ℝ)]
      exact ((mul_le_mul (mul_le_mul (hk₀ (k + a)).2.2 (hk₀ k).1 (norm_nonneg _) (by positivity))
          (hk₀ (k + b)).2.2 (anisotropicGaussianShell_nonneg hα_pos _ _) (by positivity)).trans_eq
          (by ring)).trans ((mul_le_mul_of_nonneg_left hexp (pow_nonneg hC₀_nn 3)).trans_eq
          (by ring))
    exact ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left (sum_two_rpow_neg_abs_sub_le hε_pos k₀ F)
        (by positivity)).trans_eq (by ring))

end ShellDecay

end PaperLib.MeasureTheory
