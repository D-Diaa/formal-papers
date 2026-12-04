/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PorousMedium.GrowingWeak

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Exponential Parabolic Barrier for Far-Field Porous Medium Pressures

Proves under standard Lean axioms that any smooth bounded classical pressure solution
`v : ℝ^d × [0, τ + 1) → [ε, M]` (`0 < ε`, `m > 1`) of the porous medium pressure equation
`∂ₜ v = v Δ v + (m - 1)⁻¹ |∇ v|²` whose initial datum equals `ε` outside a ball satisfies
the uniform exponential spatial decay bound
`0 ≤ v(x, t) - ε ≤ A exp(C₀ t - √(1 + ‖x‖²))` on `ℝ^d × [0, τ]`.

## References

- O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasi-linear Equations
  of Parabolic Type*, Transl. Math. Monogr. 23, AMS, 1968, Chapters IV–V.
- J. L. Vázquez, *The Porous Medium Equation: Mathematical Theory*, Oxford Mathematical
  Monographs, Oxford University Press, 2007, Chapters 3 and 9.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Laplacian
open TauCeti.PDE (hessianMatrix hessianMatrix_apply sum_diag_hessianMatrix_eq_laplacian)

namespace PaperLib.PorousMedium

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Smooth Radial Weight and Exponential Parabolic Barrier -/

private def psi (d : ℕ) (x : E d) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

private lemma one_le_psi {d : ℕ} (x : E d) : 1 ≤ psi d x := by
  rw [psi, Real.le_sqrt zero_le_one (by positivity)]
  nlinarith [sq_nonneg ‖x‖]

private lemma psi_pos {d : ℕ} (x : E d) : 0 < psi d x :=
  lt_of_lt_of_le zero_lt_one (one_le_psi x)

private lemma norm_le_psi {d : ℕ} (x : E d) : ‖x‖ ≤ psi d x := by
  rw [psi, Real.le_sqrt (norm_nonneg x) (by positivity)]
  linarith

private lemma contDiff_psi (d : ℕ) : ContDiff ℝ ∞ (psi d) := by
  have h1 : ContDiff ℝ ∞ (fun x : E d ↦ (1 : ℝ) + ‖x‖ ^ 2) :=
    contDiff_const.add (contDiff_id.norm_sq ℝ)
  have hne : ∀ x : E d, (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := fun x ↦ by positivity
  exact h1.sqrt hne

private lemma hasDerivAt_psi_line {d : ℕ} (x : E d) (i : Fin d) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ psi d (x + t • EuclideanSpace.single i (1 : ℝ)))
      ((x i + s) / psi d (x + s • EuclideanSpace.single i (1 : ℝ))) s := by
  have hsq : ∀ t : ℝ, 1 + ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 =
      (1 + ‖x‖ ^ 2 - (x i) ^ 2) + (x i + t) ^ 2 := fun t ↦ by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ j : Fin d, ‖(x + t • EuclideanSpace.single i (1 : ℝ)) j‖ ^ 2 =
        (∑ j : Fin d, ‖x j‖ ^ 2) - ‖x i‖ ^ 2 + ‖x i + t‖ ^ 2 := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun j : Fin d ↦ ‖(x + t • EuclideanSpace.single i (1 : ℝ)) j‖ ^ 2) (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase Finset.univ
        (fun j : Fin d ↦ ‖x j‖ ^ 2) (Finset.mem_univ i)
      have hrest : ∑ j ∈ Finset.univ.erase i,
            ‖(x + t • EuclideanSpace.single i (1 : ℝ)) j‖ ^ 2 =
          ∑ j ∈ Finset.univ.erase i, ‖x j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [hji]
      have hi : (x + t • EuclideanSpace.single i (1 : ℝ)) i = x i + t := by
        simp
      rw [← h1, hrest, hi]
      linarith [h2]
    rw [hsum]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have hfn : (fun t : ℝ ↦ psi d (x + t • EuclideanSpace.single i (1 : ℝ))) =
      fun t : ℝ ↦ Real.sqrt ((1 + ‖x‖ ^ 2 - (x i) ^ 2) + (x i + t) ^ 2) :=
    funext fun t ↦ by simp only [psi, hsq t]
  rw [hfn]
  have hd_inner : HasDerivAt (fun t : ℝ ↦ (1 + ‖x‖ ^ 2 - (x i) ^ 2) + (x i + t) ^ 2)
      (2 * (x i + s)) s := by
    have hlin : HasDerivAt (fun t : ℝ ↦ x i + t) 1 s := (hasDerivAt_id s).const_add (x i)
    have hpow := hlin.pow 2
    simpa [mul_one, pow_one] using hpow.const_add (1 + ‖x‖ ^ 2 - (x i) ^ 2)
  have hpos : (1 + ‖x‖ ^ 2 - (x i) ^ 2) + (x i + s) ^ 2 ≠ 0 := by
    rw [← hsq s]; positivity
  have hsqrt := hd_inner.sqrt hpos
  have heq_val : Real.sqrt ((1 + ‖x‖ ^ 2 - (x i) ^ 2) + (x i + s) ^ 2) =
      psi d (x + s • EuclideanSpace.single i (1 : ℝ)) := by
    simp only [psi, hsq s]
  rw [heq_val] at hsqrt
  refine hsqrt.congr_deriv ?_
  have hne : psi d (x + s • EuclideanSpace.single i (1 : ℝ)) ≠ 0 := (psi_pos _).ne'
  field_simp [hne]

private lemma pDeriv_psi {d : ℕ} (i : Fin d) (x : E d) :
    _root_.PorousMedium.pDeriv i (psi d) x = x i / psi d x := by
  have hd := hasDerivAt_psi_line x i 0
  simp only [zero_smul, add_zero] at hd
  have hf := (contDiff_psi d).differentiable (by simp) x |>.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ psi d (x + t • EuclideanSpace.single i (1 : ℝ)))
      (fderiv ℝ (psi d) x (EuclideanSpace.single i (1 : ℝ))) 0 := by
    have hf0 : HasFDerivAt (psi d) (fderiv ℝ (psi d) x)
        (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
      simpa using hf
    exact hf0.comp_hasDerivAt 0 hline
  rw [_root_.PorousMedium.pDeriv_def]
  exact hcomp.unique hd

private lemma gradNormSq_psi_le {d : ℕ} (x : E d) :
    _root_.PorousMedium.gradNormSq (psi d) x ≤ 1 := by
  rw [_root_.PorousMedium.gradNormSq_def]
  simp_rw [pDeriv_psi, div_pow, ← Finset.sum_div]
  have hnum : ∑ i : Fin d, x i ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnum, div_le_one (sq_pos_of_pos (psi_pos x)), psi, Real.sq_sqrt (by positivity)]
  linarith

private lemma hessianMatrix_psi_diag {d : ℕ} (i : Fin d) (x : E d) :
    hessianMatrix (psi d) x i i = 1 / psi d x - (x i) ^ 2 / (psi d x) ^ 3 := by
  have hcd2 : ContDiff ℝ 2 (psi d) := (contDiff_psi d).of_le (by decide)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hf_fderiv : DifferentiableAt ℝ (fderiv ℝ (psi d)) x :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hcd2).2.2.differentiable (by simp) x
  have hcomp_deriv : HasDerivAt
      (fun t : ℝ ↦ fderiv ℝ (psi d) (x + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)))
      (fderiv ℝ (fderiv ℝ (psi d)) x (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) 0 := by
    have hf0 : HasFDerivAt (fderiv ℝ (psi d)) (fderiv ℝ (fderiv ℝ (psi d)) x)
        (x + (0 : ℝ) • EuclideanSpace.single i 1) := by simpa using hf_fderiv.hasFDerivAt
    have h1 := hf0.comp_hasDerivAt 0 hline
    exact h1.clm_apply (hasDerivAt_const 0 (EuclideanSpace.single i (1 : ℝ))) |>
      fun h ↦ by simpa [Function.comp_def] using h
  have hval_eq : (fun t : ℝ ↦ fderiv ℝ (psi d) (x + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) =
      fun t : ℝ ↦ (x i + t) / psi d (x + t • EuclideanSpace.single i (1 : ℝ)) := by
    funext t
    have h1 := pDeriv_psi i (x + t • EuclideanSpace.single i (1 : ℝ))
    rw [_root_.PorousMedium.pDeriv_def] at h1
    simpa [PiLp.single_apply] using h1
  rw [hval_eq] at hcomp_deriv
  have hquot : HasDerivAt
      (fun t : ℝ ↦ (x i + t) / psi d (x + t • EuclideanSpace.single i (1 : ℝ)))
      ((1 * psi d x - x i * (x i / psi d x)) / (psi d x) ^ 2) 0 := by
    have hnum : HasDerivAt (fun t : ℝ ↦ x i + t) 1 0 := (hasDerivAt_id 0).const_add (x i)
    have hden := hasDerivAt_psi_line x i 0
    simp only [zero_smul, add_zero] at hden
    have hne : psi d (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) ≠ 0 := by
      simpa using (psi_pos x).ne'
    have hq := hnum.div hden hne
    have hq' : HasDerivAt
        (fun t : ℝ ↦ (x i + t) / psi d (x + t • EuclideanSpace.single i (1 : ℝ)))
        ((1 * psi d (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) -
          (x i + 0) * (x i / psi d x)) /
          psi d (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) ^ 2) 0 :=
      hq.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine hq'.congr_deriv ?_
    simp [zero_smul, add_zero]
  rw [hessianMatrix_apply]
  have heq := hcomp_deriv.unique hquot
  rw [heq]
  have hne : psi d x ≠ 0 := (psi_pos x).ne'
  field_simp [hne]

private lemma laplacian_psi_bounds {d : ℕ} (x : E d) :
    0 ≤ Δ (psi d) x ∧ Δ (psi d) x ≤ (d : ℝ) := by
  rw [← sum_diag_hessianMatrix_eq_laplacian]
  simp_rw [hessianMatrix_psi_diag]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div]
  have hnum : ∑ i : Fin d, x i ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnum]
  have hp : 1 ≤ psi d x := one_le_psi x
  have hp0 : 0 < psi d x := psi_pos x
  have hsq : ‖x‖ ^ 2 ≤ (psi d x) ^ 2 := by
    rw [psi, Real.sq_sqrt (by positivity)]; linarith
  constructor
  · by_cases hd0 : d = 0
    · subst hd0
      have hx0 : ‖x‖ = 0 := by simp [Subsingleton.elim x 0]
      simp [hx0]
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
      have h1 : ‖x‖ ^ 2 / (psi d x) ^ 3 ≤ 1 / psi d x := by
        rw [div_le_div_iff₀ (pow_pos hp0 3) hp0]
        nlinarith [hsq, hp0]
      have h2 : 1 / psi d x ≤ (d : ℝ) * (1 / psi d x) := by
        have hpos : 0 ≤ 1 / psi d x := by positivity
        nlinarith
      linarith
  · have hnonneg : 0 ≤ ‖x‖ ^ 2 / (psi d x) ^ 3 := by positivity
    have hle1 : 1 / psi d x ≤ 1 := (div_le_one hp0).mpr hp
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith

private def expBarrier (d : ℕ) (A C₀ : ℝ) (x : E d) (t : ℝ) : ℝ :=
  A * Real.exp (C₀ * t - psi d x)

private lemma expBarrier_pos {d : ℕ} {A C₀ : ℝ} (hA : 0 < A) (x : E d) (t : ℝ) :
    0 < expBarrier d A C₀ x t :=
  mul_pos hA (Real.exp_pos _)

private lemma contDiff_expBarrier (d : ℕ) (A C₀ : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (expBarrier d A C₀)) := by
  have h1 : ContDiff ℝ ∞ (fun p : E d × ℝ ↦ C₀ * p.2 - psi d p.1) :=
    (contDiff_const.mul contDiff_snd).sub ((contDiff_psi d).comp contDiff_fst)
  exact contDiff_const.mul h1.exp

private lemma deriv_time_expBarrier {d : ℕ} (A C₀ : ℝ) (x : E d) (t : ℝ) :
    deriv (fun s ↦ expBarrier d A C₀ x s) t = C₀ * expBarrier d A C₀ x t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ C₀ * s - psi d x) C₀ t := by
    simpa using ((hasDerivAt_id t).const_mul C₀).sub_const (psi d x)
  have h2 := (h1.exp).const_mul A
  change deriv (fun s ↦ A * Real.exp (C₀ * s - psi d x)) t = C₀ * expBarrier d A C₀ x t
  rw [h2.deriv]
  dsimp [expBarrier]
  ring

private lemma pDeriv_expBarrier {d : ℕ} (A C₀ : ℝ) (t : ℝ) (i : Fin d) (x : E d) :
    _root_.PorousMedium.pDeriv i (fun y ↦ expBarrier d A C₀ y t) x =
      -expBarrier d A C₀ x t * _root_.PorousMedium.pDeriv i (psi d) x := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hpsi := hasDerivAt_psi_line x i 0
  simp only [zero_smul, add_zero] at hpsi
  have hexp : HasDerivAt (fun s : ℝ ↦ expBarrier d A C₀ (x + s • EuclideanSpace.single i (1 : ℝ)) t)
      (A * (Real.exp (C₀ * t - psi d x) * (-(x i / psi d x)))) 0 := by
    have hsub := hpsi.const_sub (C₀ * t)
    have he := hsub.exp.const_mul A
    simpa [expBarrier, zero_smul, add_zero] using he
  have hcd : DifferentiableAt ℝ (fun y ↦ expBarrier d A C₀ y t) x :=
    ((contDiff_expBarrier d A C₀).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) x
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ expBarrier d A C₀ (x + s • EuclideanSpace.single i (1 : ℝ)) t)
      (fderiv ℝ (fun y ↦ expBarrier d A C₀ y t) x (EuclideanSpace.single i (1 : ℝ))) 0 := by
    have hf0 : HasFDerivAt (fun y ↦ expBarrier d A C₀ y t)
        (fderiv ℝ (fun y ↦ expBarrier d A C₀ y t) x)
        (x + (0 : ℝ) • EuclideanSpace.single i 1) := by simpa using hcd.hasFDerivAt
    exact hf0.comp_hasDerivAt 0 hline
  rw [_root_.PorousMedium.pDeriv_def, hcomp.unique hexp, pDeriv_psi]
  dsimp [expBarrier]
  ring

private lemma gradNormSq_expBarrier_le {d : ℕ} {A C₀ : ℝ} (x : E d) (t : ℝ) :
    _root_.PorousMedium.gradNormSq (fun y ↦ expBarrier d A C₀ y t) x ≤
      (expBarrier d A C₀ x t) ^ 2 := by
  rw [_root_.PorousMedium.gradNormSq_def]
  simp_rw [pDeriv_expBarrier, mul_pow, neg_sq, ← Finset.mul_sum]
  have hpsi := gradNormSq_psi_le x
  rw [_root_.PorousMedium.gradNormSq_def] at hpsi
  calc (expBarrier d A C₀ x t) ^ 2 * ∑ i : Fin d, _root_.PorousMedium.pDeriv i (psi d) x ^ 2
      ≤ (expBarrier d A C₀ x t) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hpsi (sq_nonneg _)
    _ = (expBarrier d A C₀ x t) ^ 2 := mul_one _

private lemma laplacian_expBarrier_le {d : ℕ} {A C₀ : ℝ} (hA : 0 < A) (x : E d) (t : ℝ) :
    Δ (fun y ↦ expBarrier d A C₀ y t) x ≤ expBarrier d A C₀ x t := by
  rw [← sum_diag_hessianMatrix_eq_laplacian]
  have hdiag : ∀ i : Fin d, hessianMatrix (fun y ↦ expBarrier d A C₀ y t) x i i =
      expBarrier d A C₀ x t *
        ((_root_.PorousMedium.pDeriv i (psi d) x) ^ 2 - hessianMatrix (psi d) x i i) := by
    intro i
    have hcd_w : ContDiff ℝ 2 (fun y ↦ expBarrier d A C₀ y t) :=
      ((contDiff_expBarrier d A C₀).comp (contDiff_id.prodMk contDiff_const)).of_le (by decide)
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
    have hf_fderiv : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ expBarrier d A C₀ y t)) x :=
      ((contDiff_succ_iff_fderiv (n := 1)).mp hcd_w).2.2.differentiable (by simp) x
    have hcomp : HasDerivAt
        (fun s : ℝ ↦ fderiv ℝ (fun y ↦ expBarrier d A C₀ y t)
          (x + s • EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)))
        (hessianMatrix (fun y ↦ expBarrier d A C₀ y t) x i i) 0 := by
      have hf0 : HasFDerivAt (fderiv ℝ (fun y ↦ expBarrier d A C₀ y t))
          (fderiv ℝ (fderiv ℝ (fun y ↦ expBarrier d A C₀ y t)) x)
          (x + (0 : ℝ) • EuclideanSpace.single i 1) := by simpa using hf_fderiv.hasFDerivAt
      have h1 := hf0.comp_hasDerivAt 0 hline
      rw [hessianMatrix_apply]
      simpa [Function.comp_def] using
        h1.clm_apply (hasDerivAt_const (0 : ℝ) (EuclideanSpace.single i (1 : ℝ)))
    have hval_eq : (fun s : ℝ ↦ fderiv ℝ (fun y ↦ expBarrier d A C₀ y t)
          (x + s • EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) =
        fun s : ℝ ↦ -expBarrier d A C₀ (x + s • EuclideanSpace.single i (1 : ℝ)) t *
          _root_.PorousMedium.pDeriv i (psi d) (x + s • EuclideanSpace.single i (1 : ℝ)) := by
      funext s
      rw [← _root_.PorousMedium.pDeriv_def, pDeriv_expBarrier]
    rw [hval_eq] at hcomp
    have hde : HasDerivAt
        (fun s : ℝ ↦ -expBarrier d A C₀ (x + s • EuclideanSpace.single i (1 : ℝ)) t)
        (expBarrier d A C₀ x t * _root_.PorousMedium.pDeriv i (psi d) x) 0 := by
      have hpsi := hasDerivAt_psi_line x i 0
      simp only [zero_smul, add_zero] at hpsi
      have h1 := ((hpsi.const_sub (C₀ * t)).exp.const_mul A).neg
      refine h1.congr_deriv ?_
      rw [pDeriv_psi]
      simp only [expBarrier, zero_smul, add_zero]
      ring
    have hdp : HasDerivAt
        (fun s : ℝ ↦ _root_.PorousMedium.pDeriv i (psi d)
          (x + s • EuclideanSpace.single i (1 : ℝ)))
        (hessianMatrix (psi d) x i i) 0 := by
      have hcd_p : ContDiff ℝ 2 (psi d) := (contDiff_psi d).of_le (by decide)
      have hf_p : DifferentiableAt ℝ (fderiv ℝ (psi d)) x :=
        ((contDiff_succ_iff_fderiv (n := 1)).mp hcd_p).2.2.differentiable (by simp) x
      have hf0 : HasFDerivAt (fderiv ℝ (psi d)) (fderiv ℝ (fderiv ℝ (psi d)) x)
          (x + (0 : ℝ) • EuclideanSpace.single i 1) := by simpa using hf_p.hasFDerivAt
      have h1 := hf0.comp_hasDerivAt 0 hline
      rw [hessianMatrix_apply]
      have h2 := h1.clm_apply (hasDerivAt_const (0 : ℝ) (EuclideanSpace.single i (1 : ℝ)))
      simpa [_root_.PorousMedium.pDeriv_def, Function.comp_def] using h2
    have hprod := hde.mul hdp
    simp only [zero_smul, add_zero] at hprod
    have heq := hcomp.unique hprod
    rw [heq]
    ring
  simp_rw [hdiag, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [sum_diag_hessianMatrix_eq_laplacian]
  have h1 : ∑ i : Fin d, _root_.PorousMedium.pDeriv i (psi d) x ^ 2 ≤ 1 := by
    rw [← _root_.PorousMedium.gradNormSq_def]; exact gradNormSq_psi_le x
  have h2 : 0 ≤ Δ (psi d) x := (laplacian_psi_bounds x).1
  have hepos : 0 < expBarrier d A C₀ x t := expBarrier_pos hA x t
  nlinarith

/-! ### 2. Elementary Parabolic Maximum Principle for Far-Field Value Decay -/

private lemma localMax_spatial_grad_laplacian {d : ℕ} {f : E d → ℝ} {x₀ : E d}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x₀) :
    (∀ i : Fin d, _root_.PorousMedium.pDeriv i f x₀ = 0) ∧ Δ f x₀ ≤ 0 := by
  have hgrad : ∀ i : Fin d, _root_.PorousMedium.pDeriv i f x₀ = 0 := fun i ↦ by
    rw [_root_.PorousMedium.pDeriv_def, hmax.fderiv_eq_zero, _root_.zero_apply]
  refine ⟨hgrad, ?_⟩
  rw [← sum_diag_hessianMatrix_eq_laplacian]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  let g : ℝ → ℝ := fun s ↦ f (x₀ + s • EuclideanSpace.single i (1 : ℝ))
  have hg_max : IsLocalMax g 0 := by
    have hcont : Continuous (fun s : ℝ ↦ x₀ + s • EuclideanSpace.single i (1 : ℝ)) := by fun_prop
    have hmem : {x | f x ≤ f x₀} ∈ 𝓝 x₀ := hmax
    have hpre : (fun s : ℝ ↦ x₀ + s • EuclideanSpace.single i (1 : ℝ)) ⁻¹' {x | f x ≤ f x₀} ∈
        𝓝 (0 : ℝ) := by
      have := hcont.continuousAt (x := (0 : ℝ)) |>.preimage_mem_nhds (by simpa using hmem)
      exact this
    filter_upwards [hpre] with s hs
    simpa [g] using hs
  have hg_cd : ContDiff ℝ 2 g :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hline : ∀ s, HasDerivAt (fun t : ℝ ↦ x₀ + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x₀
  have hdg : ∀ s, deriv g s = fderiv ℝ f (x₀ + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) := fun s ↦ by
    have hf' := (hf.differentiable (by simp) (x₀ + s • EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
    exact (hf'.comp_hasDerivAt s (hline s)).deriv
  have hddg : HasDerivAt (deriv g) (hessianMatrix f x₀ i i) 0 := by
    have hf_fderiv : DifferentiableAt ℝ (fderiv ℝ f) x₀ :=
      ((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2.differentiable (by simp) x₀
    have hf0 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x₀)
        (x₀ + (0 : ℝ) • EuclideanSpace.single i 1) := by simpa using hf_fderiv.hasFDerivAt
    have h1 := hf0.comp_hasDerivAt 0 (hline 0)
    rw [hessianMatrix_apply]
    have h2 := h1.clm_apply (hasDerivAt_const (0 : ℝ) (EuclideanSpace.single i (1 : ℝ)))
    simpa [Function.comp_def, funext hdg] using h2
  have hdg0 : deriv g 0 = 0 := hg_max.deriv_eq_zero
  by_contra hpos
  have hgt : 0 < hessianMatrix f x₀ i i := not_le.mp hpos
  have hslope := hddg.tendsto_slope_zero_right
  have hev_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < deriv g s := by
    filter_upwards [hslope.eventually (Ioi_mem_nhds hgt), self_mem_nhdsWithin] with s hs hs0
    simp only [smul_eq_mul, zero_add, hdg0, sub_zero] at hs
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hs0)).mp hs
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  obtain ⟨δ₁, hδ₁, hderiv_pos⟩ := hev_pos
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hg_max
  obtain ⟨δ₂, hδ₂, hmax_le⟩ := hg_max
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := by positivity
  have hcont_g : ContinuousOn g (Icc 0 δ) := hg_cd.continuous.continuousOn
  have hdiff_g : DifferentiableOn ℝ g (Ioo 0 δ) :=
    (hg_cd.differentiable (by simp)).differentiableOn
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g hδ_pos hcont_g hdiff_g
  have hc_pos : 0 < deriv g c := hderiv_pos (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact lt_of_lt_of_le hc.2 (by dsimp [δ]; linarith [min_le_left δ₁ δ₂])) hc.1
  have hle_g : g δ ≤ g 0 := hmax_le (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_lt_of_le (by dsimp [δ]; linarith [min_le_right δ₁ δ₂]) le_rfl)
  have hslope_le : (g δ - g 0) / (δ - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_g) (by linarith)
  linarith

/-- **Exponential far-field value decay barrier.** Any smooth bounded classical pressure solution
`v : ℝ^d × [0, τ + 1) → [ε, M]` whose initial datum equals `ε` outside the closed ball of radius
`R₀` obeys `v x t - ε ≤ A * exp (C₀ * t - √(1 + ‖x‖²))` uniformly for `t ∈ [0, τ]`. -/
theorem far_field_value_bound {d : ℕ} {m ε M R₀ τ : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hm : 1 < m) (hε : 0 < ε) (hR₀ : 0 ≤ R₀) (hτ : 0 < τ)
    (hv_sol : _root_.PorousMedium.IsClassicalPressureSolOn d m (τ + 1) v)
    (hinit : ∀ x, R₀ < ‖x‖ → v x 0 = ε)
    (hbdd : ∀ x, ∀ t ∈ Set.Icc 0 τ, ε ≤ v x t ∧ v x t ≤ M) :
    ∃ A > 0, ∃ C₀ > 0, ∀ t ∈ Set.Icc 0 τ, ∀ x,
      v x t - ε ≤ A * Real.exp (C₀ * t - Real.sqrt (1 + ‖x‖ ^ 2)) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hM_ge : ε ≤ M := (hbdd 0 0 ⟨le_rfl, hτ.le⟩).1.trans (hbdd 0 0 ⟨le_rfl, hτ.le⟩).2
  have hM_pos : 0 < M := lt_of_lt_of_le hε hM_ge
  let A : ℝ := M * Real.exp (Real.sqrt (1 + R₀ ^ 2))
  have hA_pos : 0 < A := mul_pos hM_pos (Real.exp_pos _)
  let C₀ : ℝ := M + 2 * M / (m - 1) + 1
  have hC₀_pos : 0 < C₀ := by positivity
  let K : ℝ := M * (d : ℝ) + 2 / (m - 1) + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨A, hA_pos, C₀, hC₀_pos, fun t ht x ↦ ?_⟩
  have hle_sigma : ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      v x t - (ε + expBarrier d A C₀ x t) - σ * (psi d x + K * t) ≤ 0 := by
    intro σ ⟨hσ0, hσ1⟩
    let z : E d × ℝ → ℝ := fun p ↦
      v p.1 p.2 - (ε + expBarrier d A C₀ p.1 p.2) - σ * (psi d p.1 + K * p.2)
    let Rσ : ℝ := max (‖x‖ + 1) ((M + 1) / σ)
    have hRσ_pos : 0 < Rσ := lt_of_lt_of_le (by linarith [norm_nonneg x]) (le_max_left _ _)
    let S : Set (E d × ℝ) := closedBall (0 : E d) Rσ ×ˢ Set.Icc 0 τ
    have hS_comp : IsCompact S := (isCompact_closedBall 0 Rσ).prod isCompact_Icc
    have hS_ne : S.Nonempty := ⟨(0, 0), mem_closedBall_self hRσ_pos.le, left_mem_Icc.mpr hτ.le⟩
    have hz_cont : ContinuousOn z S := by
      have hv_cont : ContinuousOn (Function.uncurry v) S :=
        hv_sol.1.continuousOn.mono fun p hp ↦ ⟨trivial, hp.2.1, by linarith [hp.2.2]⟩
      have hw_cont : Continuous (fun p : E d × ℝ ↦ ε + expBarrier d A C₀ p.1 p.2) :=
        continuous_const.add (contDiff_expBarrier d A C₀).continuous
      have hpen_cont : Continuous (fun p : E d × ℝ ↦ σ * (psi d p.1 + K * p.2)) :=
        continuous_const.mul (((contDiff_psi d).continuous.comp continuous_fst).add
          (continuous_const.mul continuous_snd))
      exact (hv_cont.sub hw_cont.continuousOn).sub hpen_cont.continuousOn
    obtain ⟨⟨x₁, t₁⟩, hmem, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hz_cont
    have hx_mem : (x, t) ∈ S := ⟨by
      rw [mem_closedBall, dist_zero_right]
      linarith [le_max_left (‖x‖ + 1) ((M + 1) / σ)], ht⟩
    suffices hle0 : z (x₁, t₁) ≤ 0 from (hmax hx_mem).trans hle0
    by_contra hgt0
    have hz_pos : 0 < z (x₁, t₁) := not_le.mp hgt0
    have ht1_Icc : t₁ ∈ Set.Icc 0 τ := hmem.2
    -- Cannot have t₁ = 0
    have ht1_pos : 0 < t₁ := by
      rcases ht1_Icc.1.eq_or_lt with h0 | hpos
      · exfalso
        have hv0_le : v x₁ 0 ≤ ε + expBarrier d A C₀ x₁ 0 := by
          by_cases hxR : R₀ < ‖x₁‖
          · rw [hinit x₁ hxR]
            linarith [expBarrier_pos (C₀ := C₀) hA_pos x₁ 0]
          · have hleR : ‖x₁‖ ≤ R₀ := not_lt.mp hxR
            have hpsi_le : psi d x₁ ≤ Real.sqrt (1 + R₀ ^ 2) := by
              rw [psi]
              exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x₁, hR₀])
            have hexp_ge : M ≤ expBarrier d A C₀ x₁ 0 := by
              dsimp [expBarrier, A]
              rw [mul_zero, zero_sub, mul_assoc, ← Real.exp_add]
              calc M = M * Real.exp 0 := by simp
                _ ≤ M * Real.exp (Real.sqrt (1 + R₀ ^ 2) + -psi d x₁) :=
                    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM_pos.le
            have hvM : v x₁ 0 ≤ M := (hbdd x₁ 0 ⟨le_rfl, hτ.le⟩).2
            linarith
        have hpen_pos : 0 < σ * (psi d x₁ + K * 0) := by
          rw [mul_zero, add_zero]; exact mul_pos hσ0 (psi_pos x₁)
        have hz0 : z (x₁, 0) < 0 := by dsimp [z]; linarith
        rw [← h0] at hz_pos
        linarith
      · exact hpos
    -- Cannot lie on spatial boundary ‖x₁‖ = Rσ
    have hx1_lt : ‖x₁‖ < Rσ := by
      have hx1_le : ‖x₁‖ ≤ Rσ := by simpa [mem_closedBall, dist_zero_right] using hmem.1
      rcases hx1_le.eq_or_lt with heq | hlt
      · exfalso
        have hvM : v x₁ t₁ ≤ M := (hbdd x₁ t₁ ht1_Icc).2
        have hpsi_ge : (M + 1) / σ ≤ psi d x₁ := by
          calc (M + 1) / σ ≤ Rσ := le_max_right (‖x‖ + 1) ((M + 1) / σ)
            _ = ‖x₁‖ := heq.symm
            _ ≤ psi d x₁ := norm_le_psi x₁
        have hσpsi : M + 1 ≤ σ * psi d x₁ := (div_le_iff₀' hσ0).mp hpsi_ge
        have hKt : 0 ≤ σ * (K * t₁) := mul_nonneg hσ0.le (mul_nonneg hK_pos.le ht1_Icc.1)
        have hepos : 0 < expBarrier d A C₀ x₁ t₁ := expBarrier_pos hA_pos x₁ t₁
        dsimp [z] at hz_pos
        nlinarith
      · exact hlt
    -- Spatial local maximum at x₁
    have hsp_max : IsLocalMax (fun y ↦ z (y, t₁)) x₁ := by
      have hopen : IsOpen (ball (0 : E d) Rσ) := isOpen_ball
      have hx1_ball : x₁ ∈ ball (0 : E d) Rσ := by simpa [mem_ball, dist_zero_right] using hx1_lt
      filter_upwards [hopen.mem_nhds hx1_ball] with y hy
      exact hmax ⟨ball_subset_closedBall hy, ht1_Icc⟩
    have hv_nhds : ∀ y, (Set.univ ×ˢ Set.Ico 0 (τ + 1) : Set (E d × ℝ)) ∈ 𝓝 (y, t₁) := fun y ↦
      Filter.mem_of_superset
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht1_pos, by linarith [ht1_Icc.2]⟩)
        (Set.prod_mono Set.Subset.rfl Set.Ioo_subset_Ico_self)
    have hv_slice_cd : ContDiff ℝ 2 (fun y ↦ v y t₁) := by
      have h1 : ContDiff ℝ ∞ (fun y ↦ v y t₁) :=
        contDiff_iff_contDiffAt.mpr fun y ↦
          (hv_sol.1.contDiffAt (hv_nhds y)).comp y (contDiff_id.prodMk contDiff_const).contDiffAt
      exact h1.of_le (by decide)
    have hz_slice_cd : ContDiff ℝ 2 (fun y ↦ z (y, t₁)) := by
      dsimp only [z]
      exact (hv_slice_cd.sub (contDiff_const.add
        (((contDiff_expBarrier d A C₀).comp (contDiff_id.prodMk contDiff_const)).of_le
          (by decide)))).sub
        (contDiff_const.mul (((contDiff_psi d).of_le (by decide)).add contDiff_const))
    obtain ⟨hgrad0, hlap_le0⟩ := localMax_spatial_grad_laplacian hz_slice_cd hsp_max
    -- Time derivative at t₁ is nonnegative
    have hv_tdiff : DifferentiableAt ℝ (fun s ↦ v x₁ s) t₁ :=
      ((hv_sol.1.contDiffAt (hv_nhds x₁)).comp t₁
        (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
    have ht_deriv_ge : 0 ≤ deriv (fun s ↦ z (x₁, s)) t₁ := by
      have hz_tdiff : DifferentiableAt ℝ (fun s ↦ z (x₁, s)) t₁ := by
        have hw_tdiff : DifferentiableAt ℝ (fun s ↦ ε + expBarrier d A C₀ x₁ s) t₁ :=
          (differentiableAt_const ε).add
            (((contDiff_expBarrier d A C₀).comp (contDiff_const.prodMk contDiff_id)).differentiable
              (by simp) t₁)
        have hp_tdiff : DifferentiableAt ℝ (fun s ↦ σ * (psi d x₁ + K * s)) t₁ := by fun_prop
        exact (hv_tdiff.sub hw_tdiff).sub hp_tdiff
      by_contra hneg
      have hlt0 : deriv (fun s ↦ z (x₁, s)) t₁ < 0 := not_le.mp hneg
      have hslope := hz_tdiff.hasDerivAt.tendsto_slope_zero_left
      have hev := hslope.eventually (Iio_mem_nhds hlt0)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hδ_lt⟩ := hev
      let s : ℝ := -min (δ / 2) (t₁ / 2)
      have hs_neg : s < 0 := by dsimp [s]; linarith [lt_min (half_pos hδ) (half_pos ht1_pos)]
      have hs_mem : t₁ + s ∈ Set.Icc 0 τ := ⟨by
        dsimp [s]; linarith [min_le_right (δ / 2) (t₁ / 2)], by linarith [ht1_Icc.2]⟩
      have hslope_s : (z (x₁, t₁ + s) - z (x₁, t₁)) / s < 0 := by
        have hdist : dist s 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_neg hs_neg]
          dsimp [s]; linarith [min_le_left (δ / 2) (t₁ / 2)]
        have hs' := hδ_lt hdist hs_neg
        simpa [smul_eq_mul, div_eq_inv_mul] using hs'
      have hgt_z : z (x₁, t₁) < z (x₁, t₁ + s) := by
        have hpos_num : 0 < z (x₁, t₁ + s) - z (x₁, t₁) := by
          have := mul_pos_of_neg_of_neg hslope_s hs_neg
          rwa [div_mul_cancel₀ _ hs_neg.ne] at this
        linarith
      have hle_z : z (x₁, t₁ + s) ≤ z (x₁, t₁) := hmax ⟨hmem.1, hs_mem⟩
      linarith
    -- Unpack time derivative, gradient, and Laplacian inequalities
    have hw_tdiff : DifferentiableAt ℝ (fun s ↦ expBarrier d A C₀ x₁ s) t₁ :=
      ((contDiff_expBarrier d A C₀).comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) t₁
    have hdt_z : deriv (fun s ↦ z (x₁, s)) t₁ =
        deriv (fun s ↦ v x₁ s) t₁ - C₀ * expBarrier d A C₀ x₁ t₁ - σ * K := by
      have h1 : HasDerivAt (fun s ↦ v x₁ s) (deriv (fun s ↦ v x₁ s) t₁) t₁ := hv_tdiff.hasDerivAt
      have h2 : HasDerivAt (fun s ↦ ε + expBarrier d A C₀ x₁ s)
          (C₀ * expBarrier d A C₀ x₁ t₁) t₁ := by
        have hd := hw_tdiff.hasDerivAt
        rw [deriv_time_expBarrier] at hd
        exact hd.const_add ε
      have h3 : HasDerivAt (fun s ↦ σ * (psi d x₁ + K * s)) (σ * K) t₁ := by
        have ha : HasDerivAt (fun s : ℝ ↦ psi d x₁ + K * s) K t₁ := by
          have hk : HasDerivAt (fun s : ℝ ↦ K * s) K t₁ := by
            simpa using (hasDerivAt_id t₁).const_mul K
          exact hk.const_add (psi d x₁)
        exact ha.const_mul σ
      exact ((h1.sub h2).sub h3).deriv
    have hdt_ge : C₀ * expBarrier d A C₀ x₁ t₁ + σ * K ≤ deriv (fun s ↦ v x₁ s) t₁ := by
      linarith [ht_deriv_ge, hdt_z]
    -- Bound |∇ v|² from ∇ z = 0
    have hgrad_v : _root_.PorousMedium.gradNormSq (fun y ↦ v y t₁) x₁ ≤
        2 * (expBarrier d A C₀ x₁ t₁) ^ 2 + 2 * σ ^ 2 := by
      have hpd_v : ∀ i : Fin d, _root_.PorousMedium.pDeriv i (fun y ↦ v y t₁) x₁ =
          _root_.PorousMedium.pDeriv i (fun y ↦ expBarrier d A C₀ y t₁) x₁ +
            σ * _root_.PorousMedium.pDeriv i (psi d) x₁ := fun i ↦ by
        have hv_d : DifferentiableAt ℝ (fun y ↦ v y t₁) x₁ :=
          hv_slice_cd.differentiable (by simp) x₁
        have hw_d : DifferentiableAt ℝ (fun y ↦ expBarrier d A C₀ y t₁) x₁ :=
          ((contDiff_expBarrier d A C₀).comp (contDiff_id.prodMk contDiff_const)).differentiable
            (by simp) x₁
        have hp_d : DifferentiableAt ℝ (psi d) x₁ := (contDiff_psi d).differentiable (by simp) x₁
        have hfd : fderiv ℝ (fun y ↦ z (y, t₁)) x₁ =
            fderiv ℝ (fun y ↦ v y t₁) x₁ - fderiv ℝ (fun y ↦ expBarrier d A C₀ y t₁) x₁ -
              σ • fderiv ℝ (psi d) x₁ := by
          have h1 : HasFDerivAt (fun y ↦ ε + expBarrier d A C₀ y t₁)
              (fderiv ℝ (fun y ↦ expBarrier d A C₀ y t₁) x₁) x₁ :=
            hw_d.hasFDerivAt.const_add ε
          have h2 : HasFDerivAt (fun y ↦ σ * (psi d y + K * t₁))
              (σ • fderiv ℝ (psi d) x₁) x₁ := by
            have ha := hp_d.hasFDerivAt.add_const (K * t₁)
            exact ha.const_mul σ
          exact ((hv_d.hasFDerivAt.sub h1).sub h2).fderiv
        have hz0 := hgrad0 i
        rw [_root_.PorousMedium.pDeriv_def, hfd] at hz0
        simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, ← _root_.PorousMedium.pDeriv_def] at hz0
        linarith
      rw [_root_.PorousMedium.gradNormSq_def]
      calc ∑ i : Fin d, _root_.PorousMedium.pDeriv i (fun y ↦ v y t₁) x₁ ^ 2
          = ∑ i : Fin d, (_root_.PorousMedium.pDeriv i (fun y ↦ expBarrier d A C₀ y t₁) x₁ +
              σ * _root_.PorousMedium.pDeriv i (psi d) x₁) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hpd_v i]
        _ ≤ ∑ i : Fin d, (2 * _root_.PorousMedium.pDeriv i (fun y ↦ expBarrier d A C₀ y t₁) x₁ ^ 2 +
              2 * σ ^ 2 * _root_.PorousMedium.pDeriv i (psi d) x₁ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by
              nlinarith [sq_nonneg (_root_.PorousMedium.pDeriv i
                (fun y ↦ expBarrier d A C₀ y t₁) x₁ - σ * _root_.PorousMedium.pDeriv i (psi d) x₁)]
        _ = 2 * _root_.PorousMedium.gradNormSq (fun y ↦ expBarrier d A C₀ y t₁) x₁ +
              2 * σ ^ 2 * _root_.PorousMedium.gradNormSq (psi d) x₁ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              _root_.PorousMedium.gradNormSq_def, _root_.PorousMedium.gradNormSq_def]
        _ ≤ 2 * (expBarrier d A C₀ x₁ t₁) ^ 2 + 2 * σ ^ 2 * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (gradNormSq_expBarrier_le x₁ t₁) (by norm_num))
              (mul_le_mul_of_nonneg_left (gradNormSq_psi_le x₁) (by positivity))
        _ = 2 * (expBarrier d A C₀ x₁ t₁) ^ 2 + 2 * σ ^ 2 := by ring
    -- Bound Δ v from Δ z ≤ 0
    have hlap_v : Δ (fun y ↦ v y t₁) x₁ ≤ expBarrier d A C₀ x₁ t₁ + σ * (d : ℝ) := by
      have hw_cd : ContDiff ℝ 2 (fun y ↦ expBarrier d A C₀ y t₁) :=
        ((contDiff_expBarrier d A C₀).comp (contDiff_id.prodMk contDiff_const)).of_le (by decide)
      have hp_cd : ContDiff ℝ 2 (psi d) := (contDiff_psi d).of_le (by decide)
      have hlap_split : Δ (fun y ↦ z (y, t₁)) x₁ =
          Δ (fun y ↦ v y t₁) x₁ - Δ (fun y ↦ expBarrier d A C₀ y t₁) x₁ - σ * Δ (psi d) x₁ := by
        have h1 : ContDiffAt ℝ 2 (fun y ↦ ε + expBarrier d A C₀ y t₁) x₁ :=
          contDiffAt_const.add hw_cd.contDiffAt
        have h2 : ContDiffAt ℝ 2 (fun y ↦ σ * (psi d y + K * t₁)) x₁ :=
          contDiffAt_const.mul (hp_cd.contDiffAt.add contDiffAt_const)
        have hsub1 := (hv_slice_cd.contDiffAt.sub h1).laplacian_sub h2
        have hsub2 := hv_slice_cd.contDiffAt.laplacian_sub h1
        have hadd1 := (contDiffAt_const (c := ε) (x := x₁)).laplacian_add hw_cd.contDiffAt
        have hsmul : Δ (fun y ↦ σ * (psi d y + K * t₁)) x₁ = σ * Δ (psi d) x₁ := by
          have h3 : (fun y ↦ σ * (psi d y + K * t₁)) = σ • (fun y ↦ psi d y + K * t₁) := rfl
          have h4 : (fun y ↦ psi d y + K * t₁) = psi d + fun _ ↦ K * t₁ := rfl
          rw [h3, InnerProductSpace.laplacian_smul σ (hp_cd.contDiffAt.add contDiffAt_const),
            smul_eq_mul, h4, hp_cd.contDiffAt.laplacian_add contDiffAt_const,
            InnerProductSpace.laplacian_const, Pi.zero_apply, add_zero]
        have h5 : (fun y : E d ↦ ε + expBarrier d A C₀ y t₁) =
            (fun _ : E d ↦ ε) + fun y : E d ↦ expBarrier d A C₀ y t₁ := rfl
        change Δ ((fun y ↦ v y t₁ - (ε + expBarrier d A C₀ y t₁)) -
          (fun y ↦ σ * (psi d y + K * t₁))) x₁ = _
        rw [hsub1, hsmul]
        change Δ ((fun y ↦ v y t₁) - (fun y ↦ ε + expBarrier d A C₀ y t₁)) x₁ - _ = _
        rw [hsub2, h5, hadd1, InnerProductSpace.laplacian_const, Pi.zero_apply, zero_add]
      linarith [hlap_le0, hlap_split, laplacian_expBarrier_le (C₀ := C₀) hA_pos x₁ t₁,
        (laplacian_psi_bounds x₁).2, mul_le_mul_of_nonneg_left (laplacian_psi_bounds x₁).2 hσ0.le]
    -- Since z (x₁, t₁) > 0, we automatically have expBarrier < v ≤ M!
    have hv_bounds := hbdd x₁ t₁ ht1_Icc
    have he_pos : 0 < expBarrier d A C₀ x₁ t₁ := expBarrier_pos hA_pos x₁ t₁
    have he_le_M : expBarrier d A C₀ x₁ t₁ ≤ M := by
      have hpen : 0 ≤ σ * (psi d x₁ + K * t₁) :=
        mul_nonneg hσ0.le (add_nonneg (psi_pos x₁).le (mul_nonneg hK_pos.le ht1_Icc.1))
      dsimp [z] at hz_pos
      linarith
    have hpde := hv_sol.2.2 x₁ t₁ ⟨ht1_pos, by linarith [ht1_Icc.2]⟩
    have hv_lap : v x₁ t₁ * Δ (fun y ↦ v y t₁) x₁ ≤
        M * (expBarrier d A C₀ x₁ t₁ + σ * (d : ℝ)) := by
      have hpos_v : 0 < v x₁ t₁ := lt_of_lt_of_le hε hv_bounds.1
      have hpos_rhs : 0 ≤ expBarrier d A C₀ x₁ t₁ + σ * (d : ℝ) := by positivity
      calc v x₁ t₁ * Δ (fun y ↦ v y t₁) x₁
          ≤ v x₁ t₁ * (expBarrier d A C₀ x₁ t₁ + σ * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hlap_v hpos_v.le
        _ ≤ M * (expBarrier d A C₀ x₁ t₁ + σ * (d : ℝ)) :=
            mul_le_mul_of_nonneg_right hv_bounds.2 hpos_rhs
    have hv_grad : (1 / (m - 1)) * _root_.PorousMedium.gradNormSq (fun y ↦ v y t₁) x₁ ≤
        (2 * M / (m - 1)) * expBarrier d A C₀ x₁ t₁ + (2 / (m - 1)) * σ := by
      have hsq_e : (expBarrier d A C₀ x₁ t₁) ^ 2 ≤ M * expBarrier d A C₀ x₁ t₁ := by
        nlinarith [he_pos, he_le_M]
      have hsq_σ : σ ^ 2 ≤ σ := by nlinarith [hσ0, hσ1]
      have hcomb : _root_.PorousMedium.gradNormSq (fun y ↦ v y t₁) x₁ ≤
          2 * M * expBarrier d A C₀ x₁ t₁ + 2 * σ := by linarith
      calc (1 / (m - 1)) * _root_.PorousMedium.gradNormSq (fun y ↦ v y t₁) x₁
          ≤ (1 / (m - 1)) * (2 * M * expBarrier d A C₀ x₁ t₁ + 2 * σ) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = (2 * M / (m - 1)) * expBarrier d A C₀ x₁ t₁ + (2 / (m - 1)) * σ := by ring
    have hcontra : C₀ * expBarrier d A C₀ x₁ t₁ + σ * K ≤
        (M + 2 * M / (m - 1)) * expBarrier d A C₀ x₁ t₁ +
          σ * (M * (d : ℝ) + 2 / (m - 1)) := by
      linarith [hdt_ge, hpde, hv_lap, hv_grad]
    dsimp [C₀, K] at hcontra
    linarith
  -- Let σ → 0⁺
  by_contra hgt
  have hdiff : 0 < v x t - (ε + expBarrier d A C₀ x t) := by
    dsimp [expBarrier, psi] at *; linarith
  have hfac_pos : 0 < psi d x + K * t := add_pos_of_pos_of_nonneg (psi_pos x)
    (mul_nonneg hK_pos.le ht.1)
  let σ : ℝ := min 1 ((v x t - (ε + expBarrier d A C₀ x t)) / (2 * (psi d x + K * t)))
  have hσ_pos : 0 < σ := lt_min one_pos (div_pos hdiff (by positivity))
  have hσ_le1 : σ ≤ 1 := min_le_left _ _
  have h1 := hle_sigma σ ⟨hσ_pos, hσ_le1⟩
  have h2 : σ * (psi d x + K * t) ≤ (v x t - (ε + expBarrier d A C₀ x t)) / 2 := by
    calc σ * (psi d x + K * t)
        ≤ ((v x t - (ε + expBarrier d A C₀ x t)) / (2 * (psi d x + K * t))) *
            (psi d x + K * t) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hfac_pos.le
      _ = (v x t - (ε + expBarrier d A C₀ x t)) / 2 := by field_simp [hfac_pos.ne']
  linarith


end PaperLib.PorousMedium
