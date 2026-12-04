/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SingularReactionDiffusion.AnalyticCollarChart

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Collar Pushforward, Planar Partial Calculus, and Cauchy Composition Bounds

Develops higher-order planar coordinate partial-derivative calculus, shifted Cauchy factorial
bounds for smooth compositions via the Fa\`a di Bruno ordered-partition recurrence, and the
smooth two-sided collar cutoff and pushforward operator on a real-analytic inward boundary collar
chart $(L, \rho_0, X, Y, \chi)$:

1. **Planar partial-derivative calculus**: smoothness (`contDiff_planarIteratedPartial`),
   Schwarz symmetry (`planarPartialX_planarPartialY_comm`), linearity and bivariate Leibniz rule
   (`planarIteratedPartial_fun_mul`), $L$-periodicity preservation
   (`planarIteratedPartial_periodic_snd`), equivalence with iterated Fr\'echet derivatives
   (`norm_iteratedFDeriv_le_sum_planarIteratedPartial`), and shifted Cauchy factorial bounds for
   composite functions (`norm_iteratedFDeriv_comp_le_factorial`).
2. **Symmetric cutoff and smooth collar pushforward**: `collarSymmetricCutoff` and `pushCollar2D`,
   extending $L$-periodic collar functions to globally $C^\infty$ planar functions supported inside
   $\psi((-\rho_0, \rho_0) \times \mathbb{R})$ and vanishing on
   $\overline{\Omega} \setminus \psi([0, 2\rho_0/3] \times [0, L))$.

## Main declarations

* `PaperLib.SingularReactionDiffusion.contDiff_planarIteratedPartial`,
  `PaperLib.SingularReactionDiffusion.planarIteratedPartial_fun_mul`,
  `PaperLib.SingularReactionDiffusion.norm_iteratedFDeriv_le_sum_planarIteratedPartial`,
  `PaperLib.SingularReactionDiffusion.norm_iteratedFDeriv_comp_le_factorial`
* `PaperLib.SingularReactionDiffusion.collarSymmetricCutoff`,
  `PaperLib.SingularReactionDiffusion.pushCollar2D`,
  `PaperLib.SingularReactionDiffusion.contDiff_pushCollar2D`,
  `PaperLib.SingularReactionDiffusion.pushCollar2D_eq_zero_outside_strip`

## References

* J. M. Melenk and C. Schwab, *hp FEM for reaction-diffusion equations I: Robust exponential
  convergence*, SIAM J. Numer. Anal. **35** (1998), no. 4, 1520--1557,
  DOI: `10.1137/S0036142997317602`.
* J. M. Melenk, *hp-Finite Element Methods for Singular Perturbations*, Lecture Notes in
  Mathematics, vol. 1796, Springer, 2002, ISBN: `978-3-540-44201-1`, DOI: `10.1007/b84212`.
-/

public section

noncomputable section

namespace PaperLib.SingularReactionDiffusion

open PaperLib.PDE _root_.MeasureTheory Metric Set Filter Topology
open scoped ContDiff

private lemma nat_le_top_enat' (k : ℕ) : (k : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp

private lemma contDiff_deriv_real {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv g) := by
  have heq : deriv g = fun t ↦ fderiv ℝ g t 1 :=
    funext fun t ↦ (hg.differentiable (by decide) t).hasFDerivAt.hasDerivAt.deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hg.fderiv_right (by simp))

/-! ### 1. Smooth Planar Coordinate Partial-Derivative Calculus and Cauchy Composition -/

section PlanarPartialCalculus

private def dirDeriv2 (v : ℝ × ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ g p v

private lemma contDiff_dirDeriv2 (v : ℝ × ℝ) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (dirDeriv2 v g) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hg.fderiv_right (by simp))

private lemma dirDeriv2_comm (u v : ℝ × ℝ) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (p : ℝ × ℝ) : dirDeriv2 u (dirDeriv2 v g) p = dirDeriv2 v (dirDeriv2 u g) p := by
  have hw1 : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg.fderiv_right (m := 1) (by simp)).differentiable (by decide) p
  change fderiv ℝ (fun y ↦ fderiv ℝ g y v) p u = fderiv ℝ (fun y ↦ fderiv ℝ g y u) p v
  rw [fderiv_clm_apply hw1 (differentiableAt_const v),
    fderiv_clm_apply hw1 (differentiableAt_const u)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact ((hg.contDiffAt (x := p)).of_le (nat_le_top_enat' 2)).isSymmSndFDerivAt (by simp) |>.eq u v

private lemma dirDeriv2_iterate_comm (u v : ℝ × ℝ) (m : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    dirDeriv2 u ((dirDeriv2 v)^[m] g) = (dirDeriv2 v)^[m] (dirDeriv2 u g) := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (contDiff_dirDeriv2 v hg)]
      exact congrArg (dirDeriv2 v)^[m] (funext fun q ↦ dirDeriv2_comm u v hg q)

private lemma iteratedDeriv_snd_eq_iterate_dirDeriv2 (m : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x y : ℝ) :
    iteratedDeriv m (fun t ↦ g (x, t)) y = ((dirDeriv2 (0, 1))^[m] g) (x, y) := by
  induction m generalizing g y with
  | zero => rfl
  | succ m ih =>
      rw [iteratedDeriv_succ', Function.iterate_succ_apply]
      have hstep : (deriv fun u ↦ g (x, u)) = fun t ↦ dirDeriv2 (0, 1) g (x, t) :=
        funext fun t ↦ by
          have hd := (hg.differentiable (by decide) (x, t)).hasFDerivAt
          have hc : HasDerivAt (fun u : ℝ ↦ (x, u)) (0, 1) t :=
            (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
          exact (hd.comp_hasDerivAt t hc).deriv
      rw [hstep]
      exact ih (contDiff_dirDeriv2 (0, 1) hg) y

private lemma iteratedDeriv_fst_eq_iterate_dirDeriv2 (m : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x y : ℝ) :
    iteratedDeriv m (fun s ↦ g (s, y)) x = ((dirDeriv2 (1, 0))^[m] g) (x, y) := by
  induction m generalizing g x with
  | zero => rfl
  | succ m ih =>
      rw [iteratedDeriv_succ', Function.iterate_succ_apply]
      have hstep : (deriv fun u ↦ g (u, y)) = fun s ↦ dirDeriv2 (1, 0) g (s, y) :=
        funext fun s ↦ by
          have hd := (hg.differentiable (by decide) (s, y)).hasFDerivAt
          have hc : HasDerivAt (fun u : ℝ ↦ (u, y)) (1, 0) s :=
            (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
          exact (hd.comp_hasDerivAt s hc).deriv
      rw [hstep]
      exact ih (contDiff_dirDeriv2 (1, 0) hg) x

private lemma contDiff_iterate_dirDeriv2 (v : ℝ × ℝ) (m : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) ((dirDeriv2 v)^[m] g) := by
  induction m generalizing g with
  | zero => exact hg
  | succ m ih => simpa [Function.iterate_succ_apply] using ih (contDiff_dirDeriv2 v hg)

private lemma planarIteratedPartial_eq_iterate_dirDeriv2 {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (α₁ α₂ : ℕ) (x y : ℝ) :
    planarIteratedPartial α₁ α₂ g x y =
      ((dirDeriv2 (1, 0))^[α₁] ((dirDeriv2 (0, 1))^[α₂] g)) (x, y) := by
  rw [planarIteratedPartial_def]
  have h1 : (fun s ↦ iteratedDeriv α₂ (fun t ↦ g (s, t)) y) =
      fun s ↦ ((dirDeriv2 (0, 1))^[α₂] g) (s, y) :=
    funext fun s ↦ iteratedDeriv_snd_eq_iterate_dirDeriv2 α₂ hg s y
  rw [h1]
  exact iteratedDeriv_fst_eq_iterate_dirDeriv2 α₁ (contDiff_iterate_dirDeriv2 (0, 1) α₂ hg) x y

/-- Every iterated coordinate partial derivative of a $C^\infty$ planar function is $C^\infty$. -/
@[fun_prop]
theorem contDiff_planarIteratedPartial {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (α₁ α₂ : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ planarIteratedPartial α₁ α₂ g p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ planarIteratedPartial α₁ α₂ g p.1 p.2) =
      (dirDeriv2 (1, 0))^[α₁] ((dirDeriv2 (0, 1))^[α₂] g) :=
    funext fun p ↦ planarIteratedPartial_eq_iterate_dirDeriv2 hg α₁ α₂ p.1 p.2
  rw [heq]
  exact contDiff_iterate_dirDeriv2 (1, 0) α₁ (contDiff_iterate_dirDeriv2 (0, 1) α₂ hg)

/-- Increasing the $x$-derivative order by one applies `planarPartialX` on smooth functions. -/
theorem planarIteratedPartial_succ_left {g : ℝ × ℝ → ℝ} (_hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (α₁ α₂ : ℕ) (x y : ℝ) :
    planarIteratedPartial (α₁ + 1) α₂ g x y =
      planarPartialX (fun p ↦ planarIteratedPartial α₁ α₂ g p.1 p.2) x y := by
  rw [planarIteratedPartial_def, iteratedDeriv_succ]
  rfl

/-- Increasing the $y$-derivative order by one applies `planarPartialY` on smooth functions. -/
theorem planarIteratedPartial_succ_right {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (α₁ α₂ : ℕ) (x y : ℝ) :
    planarIteratedPartial α₁ (α₂ + 1) g x y =
      planarPartialY (fun p ↦ planarIteratedPartial α₁ α₂ g p.1 p.2) x y := by
  rw [planarIteratedPartial_eq_iterate_dirDeriv2 hg α₁ (α₂ + 1) x y,
    Function.iterate_succ_apply',
    (dirDeriv2_iterate_comm (0, 1) (1, 0) α₁ (contDiff_iterate_dirDeriv2 (0, 1) α₂ hg)).symm]
  have hpeq : (dirDeriv2 (1, 0))^[α₁] ((dirDeriv2 (0, 1))^[α₂] g) =
      fun p ↦ planarIteratedPartial α₁ α₂ g p.1 p.2 :=
    funext fun p ↦ (planarIteratedPartial_eq_iterate_dirDeriv2 hg α₁ α₂ p.1 p.2).symm
  rw [hpeq]
  have h1 := iteratedDeriv_snd_eq_iterate_dirDeriv2 1
    (contDiff_planarIteratedPartial hg α₁ α₂) x y
  simp only [Function.iterate_one, iteratedDeriv_one] at h1
  rw [← h1, planarPartialY_def]

/-- Schwarz symmetry: `planarPartialX` and `planarPartialY` commute on $C^\infty$ functions. -/
theorem planarPartialX_planarPartialY_comm {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x y : ℝ) :
    planarPartialX (fun p ↦ planarPartialY g p.1 p.2) x y =
      planarPartialY (fun p ↦ planarPartialX g p.1 p.2) x y := by
  have h1 : (fun p : ℝ × ℝ ↦ planarPartialY g p.1 p.2) =
      fun p : ℝ × ℝ ↦ planarIteratedPartial 0 1 g p.1 p.2 := by ext p; simp
  have h2 : (fun p : ℝ × ℝ ↦ planarPartialX g p.1 p.2) =
      fun p : ℝ × ℝ ↦ planarIteratedPartial 1 0 g p.1 p.2 := by ext p; simp
  rw [h1, h2, ← planarIteratedPartial_succ_left hg 0 1 x y,
    ← planarIteratedPartial_succ_right hg 1 0 x y]

/-- Linearity of `planarIteratedPartial` under addition for smooth functions. -/
theorem planarIteratedPartial_fun_add {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (α₁ α₂ : ℕ) (x y : ℝ) :
    planarIteratedPartial α₁ α₂ (fun p ↦ u p + v p) x y =
      planarIteratedPartial α₁ α₂ u x y + planarIteratedPartial α₁ α₂ v x y := by
  rw [planarIteratedPartial_def, planarIteratedPartial_def, planarIteratedPartial_def]
  have hy_eq : (fun s ↦ iteratedDeriv α₂ (fun t ↦ u (s, t) + v (s, t)) y) =
      fun s ↦ iteratedDeriv α₂ (fun t ↦ u (s, t)) y +
        iteratedDeriv α₂ (fun t ↦ v (s, t)) y := funext fun s ↦ by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ u (s, t)) :=
      hu.comp ((contDiff_const (c := s)).prodMk contDiff_id)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ v (s, t)) :=
      hv.comp ((contDiff_const (c := s)).prodMk contDiff_id)
    exact iteratedDeriv_fun_add
      ((h1.contDiffAt (x := y)).of_le (nat_le_top_enat' α₂))
      ((h2.contDiffAt (x := y)).of_le (nat_le_top_enat' α₂))
  rw [hy_eq]
  have hcu : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ iteratedDeriv α₂ (fun t ↦ u (s, t)) y) := by
    have heq : (fun s ↦ iteratedDeriv α₂ (fun t ↦ u (s, t)) y) =
        fun s ↦ planarIteratedPartial 0 α₂ u s y := funext fun s ↦ by
      simp [planarIteratedPartial_def]
    rw [heq]
    exact (contDiff_planarIteratedPartial hu 0 α₂).comp
      (contDiff_id.prodMk (contDiff_const (c := y)))
  have hcv : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ iteratedDeriv α₂ (fun t ↦ v (s, t)) y) := by
    have heq : (fun s ↦ iteratedDeriv α₂ (fun t ↦ v (s, t)) y) =
        fun s ↦ planarIteratedPartial 0 α₂ v s y := funext fun s ↦ by
      simp [planarIteratedPartial_def]
    rw [heq]
    exact (contDiff_planarIteratedPartial hv 0 α₂).comp
      (contDiff_id.prodMk (contDiff_const (c := y)))
  exact iteratedDeriv_add ((hcu.contDiffAt (x := x)).of_le (nat_le_top_enat' α₁))
    ((hcv.contDiffAt (x := x)).of_le (nat_le_top_enat' α₁))

/-- Linearity of `planarIteratedPartial` under subtraction for smooth functions. -/
theorem planarIteratedPartial_fun_sub {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (α₁ α₂ : ℕ) (x y : ℝ) :
    planarIteratedPartial α₁ α₂ (fun p ↦ u p - v p) x y =
      planarIteratedPartial α₁ α₂ u x y - planarIteratedPartial α₁ α₂ v x y := by
  rw [planarIteratedPartial_def, planarIteratedPartial_def, planarIteratedPartial_def]
  have hy_eq : (fun s ↦ iteratedDeriv α₂ (fun t ↦ u (s, t) - v (s, t)) y) =
      fun s ↦ iteratedDeriv α₂ (fun t ↦ u (s, t)) y -
        iteratedDeriv α₂ (fun t ↦ v (s, t)) y := funext fun s ↦ by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ u (s, t)) :=
      hu.comp ((contDiff_const (c := s)).prodMk contDiff_id)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ v (s, t)) :=
      hv.comp ((contDiff_const (c := s)).prodMk contDiff_id)
    exact iteratedDeriv_fun_sub
      ((h1.contDiffAt (x := y)).of_le (nat_le_top_enat' α₂))
      ((h2.contDiffAt (x := y)).of_le (nat_le_top_enat' α₂))
  rw [hy_eq]
  have hcu : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ iteratedDeriv α₂ (fun t ↦ u (s, t)) y) := by
    have heq : (fun s ↦ iteratedDeriv α₂ (fun t ↦ u (s, t)) y) =
        fun s ↦ planarIteratedPartial 0 α₂ u s y := funext fun s ↦ by
      simp [planarIteratedPartial_def]
    rw [heq]
    exact (contDiff_planarIteratedPartial hu 0 α₂).comp
      (contDiff_id.prodMk (contDiff_const (c := y)))
  have hcv : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ iteratedDeriv α₂ (fun t ↦ v (s, t)) y) := by
    have heq : (fun s ↦ iteratedDeriv α₂ (fun t ↦ v (s, t)) y) =
        fun s ↦ planarIteratedPartial 0 α₂ v s y := funext fun s ↦ by
      simp [planarIteratedPartial_def]
    rw [heq]
    exact (contDiff_planarIteratedPartial hv 0 α₂).comp
      (contDiff_id.prodMk (contDiff_const (c := y)))
  exact iteratedDeriv_sub ((hcu.contDiffAt (x := x)).of_le (nat_le_top_enat' α₁))
    ((hcv.contDiffAt (x := x)).of_le (nat_le_top_enat' α₁))

/-- Linearity of `planarIteratedPartial` under scalar multiplication. -/
theorem planarIteratedPartial_const_mul (c : ℝ) (u : ℝ × ℝ → ℝ) (α₁ α₂ : ℕ) (x y : ℝ) :
    planarIteratedPartial α₁ α₂ (fun p ↦ c * u p) x y =
      c * planarIteratedPartial α₁ α₂ u x y := by
  rw [planarIteratedPartial_def, planarIteratedPartial_def]
  simp only [iteratedDeriv_const_mul_field]

/-- Linearity of `planarIteratedPartial` over finite sums of smooth functions. -/
theorem planarIteratedPartial_fun_sum {ι : Type*} (I : Finset ι) {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (f i)) (α₁ α₂ : ℕ) (x y : ℝ) :
    planarIteratedPartial α₁ α₂ (fun p ↦ ∑ i ∈ I, f i p) x y =
      ∑ i ∈ I, planarIteratedPartial α₁ α₂ (f i) x y := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [planarIteratedPartial_const]
  | insert a s ha ih =>
      rw [Finset.forall_mem_insert] at hf
      simp only [Finset.sum_insert ha]
      have hsum_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ ∑ i ∈ s, f i p) :=
        ContDiff.sum fun i hi ↦ hf.2 i hi
      rw [planarIteratedPartial_fun_add hf.1 hsum_cd α₁ α₂ x y, ih hf.2]

/-- **Bivariate Leibniz product rule** for `planarIteratedPartial`. -/
theorem planarIteratedPartial_fun_mul {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (α₁ α₂ : ℕ) (x y : ℝ) :
    planarIteratedPartial α₁ α₂ (fun p ↦ u p * v p) x y =
      ∑ i ∈ Finset.range (α₁ + 1), ∑ j ∈ Finset.range (α₂ + 1),
        (α₁.choose i : ℝ) * (α₂.choose j : ℝ) *
          planarIteratedPartial i j u x y * planarIteratedPartial (α₁ - i) (α₂ - j) v x y := by
  rw [planarIteratedPartial_def]
  have hy_eq : (fun s ↦ iteratedDeriv α₂ (fun t ↦ u (s, t) * v (s, t)) y) =
      fun s ↦ ∑ j ∈ Finset.range (α₂ + 1), (α₂.choose j : ℝ) *
        (iteratedDeriv j (fun t ↦ u (s, t)) y *
          iteratedDeriv (α₂ - j) (fun t ↦ v (s, t)) y) := funext fun s ↦ by
    have hcu_s : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ u (s, t)) :=
      hu.comp ((contDiff_const (c := s)).prodMk contDiff_id)
    have hcv_s : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ v (s, t)) :=
      hv.comp ((contDiff_const (c := s)).prodMk contDiff_id)
    have h1 := iteratedDeriv_fun_mul
      ((hcu_s.contDiffAt (x := y)).of_le (nat_le_top_enat' α₂))
      ((hcv_s.contDiffAt (x := y)).of_le (nat_le_top_enat' α₂))
    exact h1.trans (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hterm_cd : ∀ j : ℕ, ContDiff ℝ (⊤ : ℕ∞)
      (fun s ↦ (α₂.choose j : ℝ) * (iteratedDeriv j (fun t ↦ u (s, t)) y *
        iteratedDeriv (α₂ - j) (fun t ↦ v (s, t)) y)) := fun j ↦ by
    have hcu : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ iteratedDeriv j (fun t ↦ u (s, t)) y) := by
      have heq : (fun s ↦ iteratedDeriv j (fun t ↦ u (s, t)) y) =
          fun s ↦ planarIteratedPartial 0 j u s y := funext fun s ↦ by
        simp [planarIteratedPartial_def]
      rw [heq]
      exact (contDiff_planarIteratedPartial hu 0 j).comp
        (contDiff_id.prodMk (contDiff_const (c := y)))
    have hcv : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ iteratedDeriv (α₂ - j) (fun t ↦ v (s, t)) y) := by
      have heq : (fun s ↦ iteratedDeriv (α₂ - j) (fun t ↦ v (s, t)) y) =
          fun s ↦ planarIteratedPartial 0 (α₂ - j) v s y := funext fun s ↦ by
        simp [planarIteratedPartial_def]
      rw [heq]
      exact (contDiff_planarIteratedPartial hv 0 (α₂ - j)).comp
        (contDiff_id.prodMk (contDiff_const (c := y)))
    exact contDiff_const.mul (hcu.mul hcv)
  rw [hy_eq, iteratedDeriv_fun_sum fun j _ ↦
    ((hterm_cd j).contDiffAt (x := x)).of_le (nat_le_top_enat' α₁)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_const_mul_field]
  have hcu : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ iteratedDeriv j (fun t ↦ u (s, t)) y) := by
    have heq : (fun s ↦ iteratedDeriv j (fun t ↦ u (s, t)) y) =
        fun s ↦ planarIteratedPartial 0 j u s y := funext fun s ↦ by
      simp [planarIteratedPartial_def]
    rw [heq]
    exact (contDiff_planarIteratedPartial hu 0 j).comp
      (contDiff_id.prodMk (contDiff_const (c := y)))
  have hcv : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ iteratedDeriv (α₂ - j) (fun t ↦ v (s, t)) y) := by
    have heq : (fun s ↦ iteratedDeriv (α₂ - j) (fun t ↦ v (s, t)) y) =
        fun s ↦ planarIteratedPartial 0 (α₂ - j) v s y := funext fun s ↦ by
      simp [planarIteratedPartial_def]
    rw [heq]
    exact (contDiff_planarIteratedPartial hv 0 (α₂ - j)).comp
      (contDiff_id.prodMk (contDiff_const (c := y)))
  rw [iteratedDeriv_fun_mul ((hcu.contDiffAt (x := x)).of_le (nat_le_top_enat' α₁))
    ((hcv.contDiffAt (x := x)).of_le (nat_le_top_enat' α₁)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [planarIteratedPartial_def, planarIteratedPartial_def]
  ring

/-- Periodicity in the second coordinate passes to all `planarIteratedPartial` derivatives. -/
theorem planarIteratedPartial_periodic_snd {g : ℝ × ℝ → ℝ} {L : ℝ}
    (hg : ∀ ρ θ : ℝ, g (ρ, θ + L) = g (ρ, θ)) (m q : ℕ) (ρ θ : ℝ) :
    planarIteratedPartial m q g ρ (θ + L) = planarIteratedPartial m q g ρ θ := by
  rw [planarIteratedPartial_def, planarIteratedPartial_def]
  have hfun : (fun s ↦ iteratedDeriv q (fun t ↦ g (s, t)) (θ + L)) =
      fun s ↦ iteratedDeriv q (fun t ↦ g (s, t)) θ := funext fun s ↦ by
    have hshift := congrFun
      (iteratedDeriv_comp_add_const (n := q) (f := fun t ↦ g (s, t)) (s := L)) θ
    have heq : (fun z ↦ g (s, z + L)) = fun z ↦ g (s, z) := funext fun t ↦ hg s t
    rw [heq] at hshift
    exact hshift.symm
  rw [hfun]

private noncomputable def listDeriv2 (g : ℝ × ℝ → ℝ) : List (Fin 2) → (ℝ × ℝ → ℝ)
  | [] => g
  | i :: l => dirDeriv2 (if i = 0 then (1, 0) else (0, 1)) (listDeriv2 g l)

private lemma listDeriv2_eq_iteratedFDeriv {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ (l : List (Fin 2)) (p : ℝ × ℝ),
      listDeriv2 g l p =
        iteratedFDeriv ℝ l.length g p (fun j ↦ if l.get j = 0 then (1, 0) else (0, 1))
  | [], p => by simp [listDeriv2, iteratedFDeriv_zero_apply]
  | i :: l, p => by
      let e : Fin 2 → ℝ × ℝ := fun a ↦ if a = 0 then (1, 0) else (0, 1)
      let w : Fin l.length → ℝ × ℝ := fun j ↦ e (l.get j)
      have hev : listDeriv2 g l = fun y ↦ iteratedFDeriv ℝ l.length g y w :=
        funext fun y ↦ listDeriv2_eq_iteratedFDeriv hg l y
      have hlt : ((l.length : ℕ) : ℕ∞ω) < ((⊤ : ℕ∞) : ℕ∞ω) :=
        WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top l.length)
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ l.length g) p :=
        (hg.contDiffAt (x := p)).differentiableAt_iteratedFDeriv hlt
      have hfd : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ l.length g y w)
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin l.length ↦ ℝ × ℝ) ℝ w).comp
            (fderiv ℝ (iteratedFDeriv ℝ l.length g) p)) p :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l.length ↦ ℝ × ℝ) ℝ w).hasFDerivAt.comp
          p hdiff.hasFDerivAt
      dsimp only [listDeriv2, dirDeriv2]
      rw [hev, hfd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
        List.length_cons, iteratedFDeriv_succ_apply_left]
      rfl

private lemma listDeriv2_eq_planarIteratedPartial {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ (l : List (Fin 2)) (p : ℝ × ℝ),
      listDeriv2 g l p = planarIteratedPartial (l.count 0) (l.count 1) g p.1 p.2
  | [], p => by simp [listDeriv2]
  | i :: l, p => by
      have ih : listDeriv2 g l =
          (dirDeriv2 (1, 0))^[l.count 0] ((dirDeriv2 (0, 1))^[l.count 1] g) := funext fun q ↦ by
        rw [listDeriv2_eq_planarIteratedPartial hg l q,
          planarIteratedPartial_eq_iterate_dirDeriv2 hg _ _ q.1 q.2]
      fin_cases i
      · change dirDeriv2 (if (0 : Fin 2) = 0 then (1, 0) else (0, 1)) (listDeriv2 g l) p =
          planarIteratedPartial (List.count 0 ((0 : Fin 2) :: l))
            (List.count 1 ((0 : Fin 2) :: l)) g p.1 p.2
        have h0 : (if (0 : Fin 2) = 0 then ((1 : ℝ), (0 : ℝ)) else (0, 1)) = (1, 0) := rfl
        have hc0 : List.count 0 ((0 : Fin 2) :: l) = l.count 0 + 1 := List.count_cons_self
        have hc1 : List.count 1 ((0 : Fin 2) :: l) = l.count 1 :=
          List.count_cons_of_ne (by decide)
        rw [h0, hc0, hc1, ih, ← Function.iterate_succ_apply' (dirDeriv2 (1, 0)),
          ← planarIteratedPartial_eq_iterate_dirDeriv2 hg (l.count 0 + 1) (l.count 1) p.1 p.2]
      · change dirDeriv2 (if (1 : Fin 2) = 0 then (1, 0) else (0, 1)) (listDeriv2 g l) p =
          planarIteratedPartial (List.count 0 ((1 : Fin 2) :: l))
            (List.count 1 ((1 : Fin 2) :: l)) g p.1 p.2
        have h1 : (if (1 : Fin 2) = 0 then ((1 : ℝ), (0 : ℝ)) else (0, 1)) = (0, 1) := rfl
        have hc0 : List.count 0 ((1 : Fin 2) :: l) = l.count 0 :=
          List.count_cons_of_ne (by decide)
        have hc1 : List.count 1 ((1 : Fin 2) :: l) = l.count 1 + 1 := List.count_cons_self
        rw [h1, hc0, hc1, ih,
          congrFun (dirDeriv2_iterate_comm (0, 1) (1, 0) (l.count 0)
            (contDiff_iterate_dirDeriv2 (0, 1) _ hg)) p,
          ← Function.iterate_succ_apply' (dirDeriv2 (0, 1)),
          ← planarIteratedPartial_eq_iterate_dirDeriv2 hg (l.count 0) (l.count 1 + 1) p.1 p.2]

private lemma list_count_zero_add_one (l : List (Fin 2)) : l.count 0 + l.count 1 = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      fin_cases a
      · change List.count 0 ((0 : Fin 2) :: l) + List.count 1 ((0 : Fin 2) :: l) = l.length + 1
        rw [List.count_cons_self, List.count_cons_of_ne (by decide)]
        omega
      · change List.count 0 ((1 : Fin 2) :: l) + List.count 1 ((1 : Fin 2) :: l) = l.length + 1
        rw [List.count_cons_of_ne (by decide), List.count_cons_self]
        omega

/-- Bounding the $k$-th Fr\'echet derivative operator norm of a $C^\infty$ planar function by
its coordinate partials of total order $k$. -/
theorem norm_iteratedFDeriv_le_sum_planarIteratedPartial {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (k : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k g p‖ ≤
      (2 : ℝ) ^ k * ∑ j ∈ Finset.range (k + 1), |planarIteratedPartial j (k - j) g p.1 p.2| := by
  let e : Fin 2 → ℝ × ℝ := fun a ↦ if a = 0 then (1, 0) else (0, 1)
  let c : ℝ × ℝ → Fin 2 → ℝ := fun v a ↦ if a = 0 then v.1 else v.2
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hv : v = fun j ↦ ∑ a : Fin 2, c (v j) a • e a := funext fun j ↦ by
    ext <;> simp [Fin.sum_univ_two, c, e]
  conv_lhs => rw [hv]
  have hexp : (iteratedFDeriv ℝ k g p) (fun j ↦ ∑ a : Fin 2, c (v j) a • e a) =
      ∑ α : Fin k → Fin 2, (∏ j : Fin k, c (v j) (α j)) *
        (iteratedFDeriv ℝ k g p) (fun j ↦ e (α j)) := by
    rw [ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  rw [hexp, Real.norm_eq_abs]
  have hterm : ∀ α : Fin k → Fin 2,
      |(∏ j : Fin k, c (v j) (α j)) * (iteratedFDeriv ℝ k g p) (fun j ↦ e (α j))| ≤
        (∑ j ∈ Finset.range (k + 1), |planarIteratedPartial j (k - j) g p.1 p.2|) *
          ∏ j : Fin k, ‖v j‖ := fun α ↦ by
    rw [abs_mul, Finset.abs_prod]
    have hprod : ∏ j : Fin k, |c (v j) (α j)| ≤ ∏ j : Fin k, ‖v j‖ := by
      gcongr with j
      have hj_cases : α j = 0 ∨ α j = 1 := by
        rcases α j with ⟨val, hval⟩
        interval_cases val
        · left; rfl
        · right; rfl
      rcases hj_cases with hj0 | hj1
      · rw [hj0]; dsimp [c]; rw [Prod.norm_def]; exact le_max_left _ _
      · rw [hj1]; dsimp [c]; rw [Prod.norm_def]; exact le_max_right _ _
    let l : List (Fin 2) := List.ofFn α
    have hlen : l.length = k := List.length_ofFn
    have hld : (iteratedFDeriv ℝ k g p) (fun j ↦ e (α j)) =
        planarIteratedPartial (l.count 0) (l.count 1) g p.1 p.2 := by
      have hcast : (iteratedFDeriv ℝ l.length g p) (fun j ↦ e (l.get j)) =
          (iteratedFDeriv ℝ k g p) (fun j ↦ e (α j)) := by
        have : ∀ (n m : ℕ) (hnm : n = m) (w : Fin n → ℝ × ℝ) (w' : Fin m → ℝ × ℝ),
            (∀ j : Fin n, w j = w' (j.cast hnm)) →
            (iteratedFDeriv ℝ n g p) w = (iteratedFDeriv ℝ m g p) w' := by
          rintro n _ rfl w w' hw; congr 1; funext j; exact hw j
        exact this l.length k hlen _ _ fun j ↦ by simp [l]; rfl
      rw [← hcast, ← listDeriv2_eq_iteratedFDeriv hg l p,
        listDeriv2_eq_planarIteratedPartial hg l p]
    have hcnt_sum := list_count_zero_add_one l
    have hcnt0 : l.count 0 < k + 1 := by omega
    have hcnt1 : l.count 1 = k - l.count 0 := by omega
    have hpar : |(iteratedFDeriv ℝ k g p) (fun j ↦ e (α j))| ≤
        ∑ j ∈ Finset.range (k + 1), |planarIteratedPartial j (k - j) g p.1 p.2| := by
      rw [hld, hcnt1]
      exact Finset.single_le_sum
        (f := fun j ↦ |planarIteratedPartial j (k - j) g p.1 p.2|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hcnt0)
    calc (∏ j : Fin k, |c (v j) (α j)|) * |(iteratedFDeriv ℝ k g p) (fun j ↦ e (α j))|
        ≤ (∏ j : Fin k, ‖v j‖) *
            (∑ j ∈ Finset.range (k + 1), |planarIteratedPartial j (k - j) g p.1 p.2|) :=
          mul_le_mul hprod hpar (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ = _ := mul_comm _ _
  calc |∑ α : Fin k → Fin 2, (∏ j : Fin k, c (v j) (α j)) *
          (iteratedFDeriv ℝ k g p) (fun j ↦ e (α j))|
      ≤ ∑ α : Fin k → Fin 2, |(∏ j : Fin k, c (v j) (α j)) *
          (iteratedFDeriv ℝ k g p) (fun j ↦ e (α j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α : Fin k → Fin 2,
          (∑ j ∈ Finset.range (k + 1), |planarIteratedPartial j (k - j) g p.1 p.2|) *
            ∏ j : Fin k, ‖v j‖ := Finset.sum_le_sum fun α _ ↦ hterm α
    _ = ((2 : ℝ) ^ k * ∑ j ∈ Finset.range (k + 1), |planarIteratedPartial j (k - j) g p.1 p.2|) *
          ∏ j : Fin k, ‖v j‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring

private def faaMajorantTerm (Cg Ag Cf Bf : ℝ) (N : ℕ) {m : ℕ} (c : OrderedFinpartition m) : ℝ :=
  Cg * Ag ^ c.length * ((c.length + N).factorial : ℝ) *
    ∏ i : Fin c.length, (Cf * Bf ^ c.partSize i * ((c.partSize i).factorial : ℝ))

private lemma faaMajorantTerm_nonneg {Cg Ag Cf Bf : ℝ} (hCg : 0 ≤ Cg) (hAg : 0 ≤ Ag)
    (hCf : 0 ≤ Cf) (hBf : 0 ≤ Bf) (N : ℕ) {m : ℕ} (c : OrderedFinpartition m) :
    0 ≤ faaMajorantTerm Cg Ag Cf Bf N c := by
  dsimp [faaMajorantTerm]
  exact mul_nonneg (mul_nonneg (mul_nonneg hCg (pow_nonneg hAg _)) (Nat.cast_nonneg _))
    (Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg hCf (pow_nonneg hBf _)) (Nat.cast_nonneg _))

private lemma faaMajorantTerm_extend_none {Cg Ag Cf Bf : ℝ} (hCg : 0 ≤ Cg) (hAg : 0 ≤ Ag)
    (hCf : 0 ≤ Cf) (hBf : 0 ≤ Bf) (N : ℕ) {m : ℕ} (c : OrderedFinpartition m) :
    faaMajorantTerm Cg Ag Cf Bf N (c.extend none) ≤
      Ag * Cf * Bf * ((m + 1 + N : ℕ) : ℝ) * faaMajorantTerm Cg Ag Cf Bf N c := by
  have hl : (c.extend none).length = c.length + 1 := rfl
  have hp : ∏ i : Fin (c.extend none).length,
      (Cf * Bf ^ (c.extend none).partSize i * (((c.extend none).partSize i).factorial : ℝ)) =
      (Cf * Bf) * ∏ i : Fin c.length,
        (Cf * Bf ^ c.partSize i * ((c.partSize i).factorial : ℝ)) := by
    let ps : Fin (c.length + 1) → ℕ := Fin.cons (1 : ℕ) c.partSize
    change ∏ i : Fin (c.length + 1),
      (Cf * Bf ^ (ps i) * (Nat.factorial (ps i) : ℝ)) = _
    rw [Fin.prod_univ_succ]
    simp [ps]
  have hfac : ((c.length + 1 + N).factorial : ℝ) ≤
      ((m + 1 + N : ℕ) : ℝ) * ((c.length + N).factorial : ℝ) := by
    rw [show c.length + 1 + N = (c.length + N) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    have hcl := c.length_le
    have hle : ((c.length + N + 1 : ℕ) : ℝ) ≤ ((m + 1 + N : ℕ) : ℝ) := by
      exact_mod_cast (by omega : c.length + N + 1 ≤ m + 1 + N)
    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  dsimp only [faaMajorantTerm]
  rw [hp, hl, pow_succ]
  have hprod_nn : 0 ≤ ∏ i : Fin c.length,
      (Cf * Bf ^ c.partSize i * ((c.partSize i).factorial : ℝ)) :=
    Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg hCf (pow_nonneg hBf _)) (Nat.cast_nonneg _)
  calc Cg * (Ag ^ c.length * Ag) * ((c.length + 1 + N).factorial : ℝ) *
        (Cf * Bf * ∏ i : Fin c.length, (Cf * Bf ^ c.partSize i * ((c.partSize i).factorial : ℝ)))
      = (Ag * Cf * Bf) * ((c.length + 1 + N).factorial : ℝ) *
          (Cg * Ag ^ c.length *
            ∏ i : Fin c.length, (Cf * Bf ^ c.partSize i * ((c.partSize i).factorial : ℝ))) := by
          ring
    _ ≤ (Ag * Cf * Bf) * (((m + 1 + N : ℕ) : ℝ) * ((c.length + N).factorial : ℝ)) *
          (Cg * Ag ^ c.length *
            ∏ i : Fin c.length, (Cf * Bf ^ c.partSize i * ((c.partSize i).factorial : ℝ))) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfac (mul_nonneg (mul_nonneg hAg hCf) hBf)) ?_
          exact mul_nonneg (mul_nonneg hCg (pow_nonneg hAg _)) hprod_nn
    _ = Ag * Cf * Bf * ((m + 1 + N : ℕ) : ℝ) * faaMajorantTerm Cg Ag Cf Bf N c := by
          dsimp [faaMajorantTerm]; ring

private lemma faaMajorantTerm_extend_some (Cg Ag Cf Bf : ℝ) (N : ℕ) {m : ℕ}
    (c : OrderedFinpartition m) (k : Fin c.length) :
    faaMajorantTerm Cg Ag Cf Bf N (c.extend (some k)) =
      Bf * ((c.partSize k + 1 : ℕ) : ℝ) * faaMajorantTerm Cg Ag Cf Bf N c := by
  classical
  let f0 : Fin c.length → ℝ := fun i ↦ Cf * Bf ^ c.partSize i * ((c.partSize i).factorial : ℝ)
  let f1 : Fin c.length → ℝ := fun i ↦
    Cf * Bf ^ (Function.update c.partSize k (c.partSize k + 1) i) *
      ((Function.update c.partSize k (c.partSize k + 1) i).factorial : ℝ)
  have hprod : (∏ i : Fin c.length, f1 i) =
      Bf * ((c.partSize k + 1 : ℕ) : ℝ) * ∏ i : Fin c.length, f0 i := by
    rw [← Finset.mul_prod_erase Finset.univ f1 (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ f0 (Finset.mem_univ k)]
    have hrest : ∏ i ∈ Finset.univ.erase k, f1 i = ∏ i ∈ Finset.univ.erase k, f0 i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ k := Finset.ne_of_mem_erase hi
      simp [f0, f1, Function.update_of_ne hne]
    rw [hrest]
    dsimp [f0, f1]
    rw [Function.update_self, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    ring
  dsimp only [faaMajorantTerm]
  change Cg * Ag ^ c.length * ((c.length + N).factorial : ℝ) * (∏ i : Fin c.length, f1 i) =
    Bf * ((c.partSize k + 1 : ℕ) : ℝ) *
      (Cg * Ag ^ c.length * ((c.length + N).factorial : ℝ) * ∏ i : Fin c.length, f0 i)
  rw [hprod]
  ring

private lemma faaMajorantSum_le (Cg Ag Cf Bf : ℝ) (hCg : 0 ≤ Cg) (hAg : 0 ≤ Ag)
    (hCf : 0 ≤ Cf) (hBf : 0 ≤ Bf) (N m : ℕ) :
    ∑ c : OrderedFinpartition m, faaMajorantTerm Cg Ag Cf Bf N c ≤
      Cg * (Ag * Cf * Bf + 2 * Bf) ^ m * ((m + N).factorial : ℝ) := by
  induction m with
  | zero =>
      rw [Fintype.sum_unique]
      simp [faaMajorantTerm]
  | succ m ih =>
      rw [← Fintype.sum_equiv (OrderedFinpartition.extendEquiv m) _
        (fun c ↦ faaMajorantTerm Cg Ag Cf Bf N c) (fun _ ↦ rfl), Fintype.sum_sigma]
      have hinner : ∀ c : OrderedFinpartition m,
          ∑ o : Option (Fin c.length), faaMajorantTerm Cg Ag Cf Bf N (c.extend o) ≤
            (Ag * Cf * Bf + 2 * Bf) * ((m + 1 + N : ℕ) : ℝ) *
              faaMajorantTerm Cg Ag Cf Bf N c := fun c ↦ by
        rw [Fintype.sum_option]
        have hnone := faaMajorantTerm_extend_none hCg hAg hCf hBf N c
        have hsome : ∑ k : Fin c.length, faaMajorantTerm Cg Ag Cf Bf N (c.extend (some k)) =
            (Bf * ∑ k : Fin c.length, ((c.partSize k + 1 : ℕ) : ℝ)) *
              faaMajorantTerm Cg Ag Cf Bf N c := by
          simp_rw [faaMajorantTerm_extend_some, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [hsome]
        have hcard : ∑ k : Fin c.length, c.partSize k = m := by
          simpa using c.sum_sigma_eq_sum (fun _ ↦ (1 : ℕ))
        have hsum_le : ∑ k : Fin c.length, ((c.partSize k + 1 : ℕ) : ℝ) ≤
            2 * ((m + 1 + N : ℕ) : ℝ) := by
          have hnat : ∑ k : Fin c.length, (c.partSize k + 1) ≤ 2 * (m + 1 + N) := by
            rw [Finset.sum_add_distrib, hcard]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
            have := c.length_le
            omega
          exact_mod_cast hnat
        have hbase_nn := faaMajorantTerm_nonneg hCg hAg hCf hBf N c
        have hsome_le : (Bf * ∑ k : Fin c.length, ((c.partSize k + 1 : ℕ) : ℝ)) *
              faaMajorantTerm Cg Ag Cf Bf N c ≤
            (2 * Bf * ((m + 1 + N : ℕ) : ℝ)) * faaMajorantTerm Cg Ag Cf Bf N c := by
          refine mul_le_mul_of_nonneg_right ?_ hbase_nn
          calc Bf * ∑ k : Fin c.length, ((c.partSize k + 1 : ℕ) : ℝ)
              ≤ Bf * (2 * ((m + 1 + N : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hsum_le hBf
            _ = 2 * Bf * ((m + 1 + N : ℕ) : ℝ) := by ring
        calc faaMajorantTerm Cg Ag Cf Bf N (c.extend none) +
              (Bf * ∑ k : Fin c.length, ((c.partSize k + 1 : ℕ) : ℝ)) *
                faaMajorantTerm Cg Ag Cf Bf N c
            ≤ Ag * Cf * Bf * ((m + 1 + N : ℕ) : ℝ) * faaMajorantTerm Cg Ag Cf Bf N c +
                2 * Bf * ((m + 1 + N : ℕ) : ℝ) * faaMajorantTerm Cg Ag Cf Bf N c :=
              add_le_add hnone hsome_le
          _ = (Ag * Cf * Bf + 2 * Bf) * ((m + 1 + N : ℕ) : ℝ) *
                faaMajorantTerm Cg Ag Cf Bf N c := by ring
      calc ∑ c : OrderedFinpartition m,
            ∑ o : Option (Fin c.length), faaMajorantTerm Cg Ag Cf Bf N (c.extend o)
          ≤ ∑ c : OrderedFinpartition m,
              (Ag * Cf * Bf + 2 * Bf) * ((m + 1 + N : ℕ) : ℝ) *
                faaMajorantTerm Cg Ag Cf Bf N c := Finset.sum_le_sum fun c _ ↦ hinner c
        _ = (Ag * Cf * Bf + 2 * Bf) * ((m + 1 + N : ℕ) : ℝ) *
              ∑ c : OrderedFinpartition m, faaMajorantTerm Cg Ag Cf Bf N c := by
            rw [← Finset.mul_sum]
        _ ≤ (Ag * Cf * Bf + 2 * Bf) * ((m + 1 + N : ℕ) : ℝ) *
              (Cg * (Ag * Cf * Bf + 2 * Bf) ^ m * ((m + N).factorial : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ih ?_
            positivity
        _ = Cg * (Ag * Cf * Bf + 2 * Bf) ^ (m + 1) * ((m + 1 + N).factorial : ℝ) := by
            rw [show m + 1 + N = (m + N) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, pow_succ]
            ring

/-- **Pointwise shifted Cauchy factorial bound for smooth compositions.** If $g$ satisfies a
shifted Cauchy factorial bound $\|D^l g(f(x))\| \le C_g A_g^l (l + N)!$ at $f(x)$ and $f$
satisfies $\|D^s f(x)\| \le C_f B_f^s s!$ for all $1 \le s \le m$ at $x$, then
$\|D^m (g \circ f)(x)\| \le C_g (A_g C_f B_f + 2 B_f)^m (m + N)!$. -/
theorem norm_iteratedFDeriv_comp_le_factorial
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E} {m N : ℕ}
    (hg : ContDiffAt ℝ m g (f x)) (hf : ContDiffAt ℝ m f x)
    {Cg Ag Cf Bf : ℝ} (hCg : 0 ≤ Cg) (hAg : 0 ≤ Ag) (hCf : 0 ≤ Cf) (hBf : 0 ≤ Bf)
    (hg_bd : ∀ l : ℕ, l ≤ m →
      ‖iteratedFDeriv ℝ l g (f x)‖ ≤ Cg * Ag ^ l * ((l + N).factorial : ℝ))
    (hf_bd : ∀ s : ℕ, 1 ≤ s → s ≤ m →
      ‖iteratedFDeriv ℝ s f x‖ ≤ Cf * Bf ^ s * (s.factorial : ℝ)) :
    ‖iteratedFDeriv ℝ m (g ∘ f) x‖ ≤
      Cg * (Ag * Cf * Bf + 2 * Bf) ^ m * ((m + N).factorial : ℝ) := by
  rw [iteratedFDeriv_comp hg hf le_rfl]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ ↦ ?_).trans
    (faaMajorantSum_le Cg Ag Cf Bf hCg hAg hCf hBf N m))
  refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
  dsimp [faaMajorantTerm]
  refine mul_le_mul (hg_bd c.length c.length_le) ?_
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (mul_nonneg (mul_nonneg hCg (pow_nonneg hAg _)) (Nat.cast_nonneg _))
  gcongr with i
  exact hf_bd (c.partSize i) (c.partSize_pos i) (c.partSize_le i)

end PlanarPartialCalculus

/-! ### 2. Symmetric Collar Cutoff and Smooth Collar Pushforward -/

section SymmetricCutoffAndPushforward

/-- Two-sided symmetric collar cutoff $\chi_{\mathrm{sym},\rho_0}(r) =
\chi_{\rho_0}(r) \chi_{\rho_0}(-r)$, matching `collarCutoff` for $r \ge 0$, equal to $1$ on
$|r| \le \rho_0 / 3$, and vanishing for $|r| \ge 2 \rho_0 / 3$. -/
def collarSymmetricCutoff (ρ₀ r : ℝ) : ℝ :=
  collarCutoff ρ₀ r * collarCutoff ρ₀ (-r)

/-- Pointwise evaluation formula for `collarSymmetricCutoff ρ₀`. -/
lemma collarSymmetricCutoff_apply (ρ₀ r : ℝ) :
    collarSymmetricCutoff ρ₀ r = collarCutoff ρ₀ r * collarCutoff ρ₀ (-r) := by rfl

/-- `collarSymmetricCutoff ρ₀` is globally $C^\infty$ on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_collarSymmetricCutoff (ρ₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (collarSymmetricCutoff ρ₀) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (collarCutoff ρ₀) := by
    have heq : collarCutoff ρ₀ = fun r ↦ Real.smoothTransition (2 - 3 * r / ρ₀) :=
      funext fun r ↦ collarCutoff_def ρ₀ r
    rw [heq]
    exact Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const ρ₀))
  have heq : collarSymmetricCutoff ρ₀ = fun r ↦ collarCutoff ρ₀ r * collarCutoff ρ₀ (-r) :=
    funext (collarSymmetricCutoff_apply ρ₀)
  rw [heq]
  exact h1.mul (h1.comp contDiff_neg)

/-- Nonnegativity of `collarSymmetricCutoff`. -/
theorem collarSymmetricCutoff_nonneg (ρ₀ r : ℝ) : 0 ≤ collarSymmetricCutoff ρ₀ r := by
  rw [collarSymmetricCutoff_apply, collarCutoff_def, collarCutoff_def]
  exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- Upper bound `collarSymmetricCutoff ≤ 1`. -/
theorem collarSymmetricCutoff_le_one (ρ₀ r : ℝ) : collarSymmetricCutoff ρ₀ r ≤ 1 := by
  rw [collarSymmetricCutoff_apply, collarCutoff_def, collarCutoff_def]
  exact (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

/-- On $r \ge 0$ (`ρ₀ > 0`), `collarSymmetricCutoff ρ₀ r` agrees with `collarCutoff ρ₀ r`. -/
theorem collarSymmetricCutoff_eq_collarCutoff_of_nonneg {ρ₀ r : ℝ} (hρ₀ : 0 < ρ₀) (hr : 0 ≤ r) :
    collarSymmetricCutoff ρ₀ r = collarCutoff ρ₀ r := by
  have h1 : collarCutoff ρ₀ (-r) = 1 := by
    rw [collarCutoff_def]
    apply Real.smoothTransition.one_of_one_le
    have : 3 * (-r) / ρ₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hρ₀.le
    linarith
  rw [collarSymmetricCutoff_apply, h1, mul_one]

/-- On $|r| \le \rho_0 / 3$ (`ρ₀ > 0`), `collarSymmetricCutoff ρ₀ r = 1`. -/
theorem collarSymmetricCutoff_eq_one {ρ₀ r : ℝ} (hρ₀ : 0 < ρ₀) (hr : |r| ≤ ρ₀ / 3) :
    collarSymmetricCutoff ρ₀ r = 1 := by
  have hab := abs_le.mp hr
  have h1 : collarCutoff ρ₀ r = 1 := by
    rw [collarCutoff_def]
    apply Real.smoothTransition.one_of_one_le
    have : 3 * r / ρ₀ ≤ 1 := (div_le_one hρ₀).mpr (by linarith [hab.2])
    linarith
  have h2 : collarCutoff ρ₀ (-r) = 1 := by
    rw [collarCutoff_def]
    apply Real.smoothTransition.one_of_one_le
    have : 3 * (-r) / ρ₀ ≤ 1 := (div_le_one hρ₀).mpr (by linarith [hab.1])
    linarith
  rw [collarSymmetricCutoff_apply, h1, h2, mul_one]

/-- For $|r| \ge 2 \rho_0 / 3$ (`ρ₀ > 0`), `collarSymmetricCutoff ρ₀ r = 0`. -/
theorem collarSymmetricCutoff_eq_zero {ρ₀ r : ℝ} (hρ₀ : 0 < ρ₀) (hr : 2 * ρ₀ / 3 ≤ |r|) :
    collarSymmetricCutoff ρ₀ r = 0 := by
  rcases le_or_gt 0 r with hr0 | hr0
  · rw [abs_of_nonneg hr0] at hr
    have h1 : collarCutoff ρ₀ r = 0 := by
      rw [collarCutoff_def]
      apply Real.smoothTransition.zero_of_nonpos
      have : 2 ≤ 3 * r / ρ₀ := (le_div_iff₀ hρ₀).mpr (by linarith)
      linarith
    rw [collarSymmetricCutoff_apply, h1, zero_mul]
  · rw [abs_of_neg hr0] at hr
    have h2 : collarCutoff ρ₀ (-r) = 0 := by
      rw [collarCutoff_def]
      apply Real.smoothTransition.zero_of_nonpos
      have : 2 ≤ 3 * (-r) / ρ₀ := (le_div_iff₀ hρ₀).mpr (by linarith)
      linarith
    rw [collarSymmetricCutoff_apply, h2, mul_zero]

/-- Smooth collar pushforward sending $x = \psi(\rho, \theta)$ ($|\rho| < \rho_0$) to
$\chi_{\mathrm{sym},\rho_0}(\rho) g(\rho, \theta)$ and vanishing outside
$\psi((-\rho_0, \rho_0) \times \mathbb{R})$. -/
def pushCollar2D (ρ₀ : ℝ) (X Y : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := by
  classical
  exact if hx : ∃ q ∈ Ioo (-ρ₀) ρ₀ ×ˢ (univ : Set ℝ), boundaryCollarMap2D X Y q = x then
    collarSymmetricCutoff ρ₀ hx.choose.1 * g hx.choose
  else 0

/-- Smoothness of `boundaryCollarMap2D X Y` for smooth boundary curves $X, Y$. -/
@[fun_prop]
theorem contDiff_boundaryCollarMap2D {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) : ContDiff ℝ (⊤ : ℕ∞) (boundaryCollarMap2D X Y) := by
  have heq : boundaryCollarMap2D X Y =
      fun p : ℝ × ℝ ↦ (X p.2 - p.1 * deriv Y p.2, Y p.2 + p.1 * deriv X p.2) :=
    funext fun p ↦ boundaryCollarMap2D_def X Y p.1 p.2
  rw [heq]
  exact (hX.comp contDiff_snd |>.sub
    (contDiff_fst.mul ((contDiff_deriv_real hY).comp contDiff_snd))).prodMk
    (hY.comp contDiff_snd |>.add
      (contDiff_fst.mul ((contDiff_deriv_real hX).comp contDiff_snd)))

/-- $L$-periodicity of `boundaryCollarMap2D X Y` in the tangential coordinate $\theta$. -/
theorem boundaryCollarMap2D_periodic_snd {L : ℝ} {X Y : ℝ → ℝ}
    (hX : Function.Periodic X L) (hY : Function.Periodic Y L) (ρ θ : ℝ) :
    boundaryCollarMap2D X Y (ρ, θ + L) = boundaryCollarMap2D X Y (ρ, θ) := by
  have hdX := hX.deriv
  have hdY := hY.deriv
  simp [boundaryCollarMap2D_def, hX θ, hY θ, hdX θ, hdY θ]

private lemma collar_mod_period {L : ℝ} (hL : 0 < L) (θ : ℝ) :
    ∃ k : ℤ, θ - (k : ℝ) * L ∈ Ico 0 L := by
  refine ⟨⌊θ / L⌋, ?_⟩
  have h1 := Int.floor_le (θ / L)
  have h2 := Int.lt_floor_add_one (θ / L)
  rw [le_div_iff₀ hL] at h1
  rw [div_lt_iff₀ hL] at h2
  exact ⟨by linarith, by linarith⟩

private lemma collarMap_int_mul {L : ℝ} {X Y : ℝ → ℝ}
    (hX : Function.Periodic X L) (hY : Function.Periodic Y L) (ρ θ : ℝ) (k : ℤ) :
    boundaryCollarMap2D X Y (ρ, θ + (k : ℝ) * L) = boundaryCollarMap2D X Y (ρ, θ) := by
  have hp : Function.Periodic (fun t ↦ boundaryCollarMap2D X Y (ρ, t)) L := fun t ↦
    boundaryCollarMap2D_periodic_snd hX hY ρ t
  simpa only [add_comm ((k : ℝ) * L) θ] using hp.int_mul k θ

private lemma pushCollar2D_preimage_eq {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ)
    {g : ℝ × ℝ → ℝ} (hg_per : ∀ ρ θ : ℝ, g (ρ, θ + L) = g (ρ, θ))
    {ρ₁ θ₁ ρ₂ θ₂ : ℝ} (hρ₁ : ρ₁ ∈ Icc (-ρ₀) ρ₀) (hρ₂ : ρ₂ ∈ Icc (-ρ₀) ρ₀)
    (heq : boundaryCollarMap2D X Y (ρ₁, θ₁) = boundaryCollarMap2D X Y (ρ₂, θ₂)) :
    ρ₁ = ρ₂ ∧ g (ρ₁, θ₁) = g (ρ₂, θ₂) := by
  rw [isAnalyticCollarExtension2D_iff] at hcol
  have hchart := hcol.1
  rw [isBoundaryCollarChart2D_iff] at hchart
  have hL : 0 < L := hchart.1
  have hX_per : Function.Periodic X L := hchart.2.2.2.2.2.2.2.1
  have hY_per : Function.Periodic Y L := hchart.2.2.2.2.2.2.2.2.1
  obtain ⟨k₁, hk₁⟩ := collar_mod_period hL θ₁
  obtain ⟨k₂, hk₂⟩ := collar_mod_period hL θ₂
  let θ₁' : ℝ := θ₁ - (k₁ : ℝ) * L
  let θ₂' : ℝ := θ₂ - (k₂ : ℝ) * L
  have heq' : boundaryCollarMap2D X Y (ρ₁, θ₁') = boundaryCollarMap2D X Y (ρ₂, θ₂') := by
    have ha := collarMap_int_mul (hX := hX_per) (hY := hY_per) ρ₁ θ₁ (-k₁)
    have hb := collarMap_int_mul (hX := hX_per) (hY := hY_per) ρ₂ θ₂ (-k₂)
    simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at ha hb
    rw [ha, hb, heq]
  have hpair := hcol.2.2.2.2.1 ⟨hρ₁, hk₁⟩ ⟨hρ₂, hk₂⟩ heq'
  have hρ_eq : ρ₁ = ρ₂ := congrArg Prod.fst hpair
  have hθ_eq : θ₁' = θ₂' := congrArg Prod.snd hpair
  refine ⟨hρ_eq, ?_⟩
  have hg1 : g (ρ₁, θ₁) = g (ρ₁, θ₁') := by
    have hp : Function.Periodic (fun t ↦ g (ρ₁, t)) L := fun t ↦ hg_per ρ₁ t
    have hi := hp.int_mul (-k₁) θ₁
    simpa [θ₁', sub_eq_add_neg, neg_mul] using hi.symm
  have hg2 : g (ρ₂, θ₂) = g (ρ₂, θ₂') := by
    have hp : Function.Periodic (fun t ↦ g (ρ₂, t)) L := fun t ↦ hg_per ρ₂ t
    have hi := hp.int_mul (-k₂) θ₂
    simpa [θ₂', sub_eq_add_neg, neg_mul] using hi.symm
  rw [hg1, hg2, hρ_eq, hθ_eq]

/-- On the full two-sided collar $\rho \in [-\rho_0, \rho_0]$, `pushCollar2D` evaluates to
$\chi_{\mathrm{sym},\rho_0}(\rho) g(\rho, \theta)$. -/
theorem pushCollar2D_eq_symm_collar {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ)
    {g : ℝ × ℝ → ℝ} (hg_per : ∀ ρ θ : ℝ, g (ρ, θ + L) = g (ρ, θ))
    {ρ : ℝ} (hρ : ρ ∈ Icc (-ρ₀) ρ₀) (θ : ℝ) :
    pushCollar2D ρ₀ X Y g (boundaryCollarMap2D X Y (ρ, θ)) =
      collarSymmetricCutoff ρ₀ ρ * g (ρ, θ) := by
  classical
  have hcol' := (isAnalyticCollarExtension2D_iff.mp hcol)
  have hρ₀ : 0 < ρ₀ := (isBoundaryCollarChart2D_iff.mp hcol'.1).2.1
  by_cases hρ_int : ρ ∈ Ioo (-ρ₀) ρ₀
  · have hex : ∃ q ∈ Ioo (-ρ₀) ρ₀ ×ˢ (univ : Set ℝ),
        boundaryCollarMap2D X Y q = boundaryCollarMap2D X Y (ρ, θ) :=
      ⟨(ρ, θ), ⟨hρ_int, mem_univ θ⟩, rfl⟩
    rw [pushCollar2D, dite_eq_left_of_eq_true (eq_true hex)]
    let q_ch := hex.choose
    have hq_spec : q_ch ∈ Ioo (-ρ₀) ρ₀ ×ˢ (univ : Set ℝ) ∧
        boundaryCollarMap2D X Y q_ch = boundaryCollarMap2D X Y (ρ, θ) := hex.choose_spec
    have hq_cc : q_ch.1 ∈ Icc (-ρ₀) ρ₀ := Ioo_subset_Icc_self hq_spec.1.1
    obtain ⟨hρ_eq, hg_eq⟩ := pushCollar2D_preimage_eq hcol hg_per hq_cc hρ
      (show boundaryCollarMap2D X Y (q_ch.1, q_ch.2) = boundaryCollarMap2D X Y (ρ, θ) from
        hq_spec.2)
    change collarSymmetricCutoff ρ₀ q_ch.1 * g q_ch = _
    rw [hρ_eq, show g q_ch = g (q_ch.1, q_ch.2) from rfl, hg_eq]
  · have hno : ¬ ∃ q ∈ Ioo (-ρ₀) ρ₀ ×ˢ (univ : Set ℝ),
        boundaryCollarMap2D X Y q = boundaryCollarMap2D X Y (ρ, θ) := by
      rintro ⟨q, hq, hq_eq⟩
      obtain ⟨hq_ρ, _⟩ := pushCollar2D_preimage_eq hcol hg_per (Ioo_subset_Icc_self hq.1) hρ hq_eq
      exact hρ_int (hq_ρ ▸ hq.1)
    rw [pushCollar2D, dite_eq_right_of_eq_false (eq_false hno)]
    have habs : 2 * ρ₀ / 3 ≤ |ρ| := by
      rcases eq_or_ne ρ (-ρ₀) with rfl | hne1
      · rw [abs_neg, abs_of_pos hρ₀]; linarith
      · have h1 : -ρ₀ < ρ := lt_of_le_of_ne hρ.1 hne1.symm
        have h2 : ρ = ρ₀ := le_antisymm hρ.2 (not_lt.mp fun hlt ↦ hρ_int ⟨h1, hlt⟩)
        rw [h2, abs_of_pos hρ₀]; linarith
    rw [collarSymmetricCutoff_eq_zero hρ₀ habs, zero_mul]

/-- On the inward collar $\rho \in [0, \rho_0]$, `pushCollar2D` evaluates to
$\chi(\rho) g(\rho, \theta)$. -/
theorem pushCollar2D_eq_collar {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ)
    {g : ℝ × ℝ → ℝ} (hg_per : ∀ ρ θ : ℝ, g (ρ, θ + L) = g (ρ, θ))
    {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) ρ₀) (θ : ℝ) :
    pushCollar2D ρ₀ X Y g (boundaryCollarMap2D X Y (ρ, θ)) = χ ρ * g (ρ, θ) := by
  have hcol' := isAnalyticCollarExtension2D_iff.mp hcol
  have hρ₀ : 0 < ρ₀ := (isBoundaryCollarChart2D_iff.mp hcol'.1).2.1
  have hρ' : ρ ∈ Icc (-ρ₀) ρ₀ := ⟨by linarith [hρ.1, hρ₀], hρ.2⟩
  rw [pushCollar2D_eq_symm_collar hcol hg_per hρ' θ,
    collarSymmetricCutoff_eq_collarCutoff_of_nonneg hρ₀ hρ.1, hcol'.2.1]

/-- Outside $\psi((-\rho_0, \rho_0) \times \mathbb{R})$, `pushCollar2D` vanishes. -/
theorem pushCollar2D_eq_zero_of_notMem {ρ₀ : ℝ} {X Y : ℝ → ℝ} (g : ℝ × ℝ → ℝ)
    {x : ℝ × ℝ} (hx : x ∉ boundaryCollarMap2D X Y '' (Ioo (-ρ₀) ρ₀ ×ˢ (univ : Set ℝ))) :
    pushCollar2D ρ₀ X Y g x = 0 := by
  classical
  have hno : ¬ ∃ q ∈ Ioo (-ρ₀) ρ₀ ×ˢ (univ : Set ℝ), boundaryCollarMap2D X Y q = x := by
    rintro ⟨q, hq, rfl⟩
    exact hx ⟨q, hq, rfl⟩
  rw [pushCollar2D, dite_eq_right_of_eq_false (eq_false hno)]

/-- Outside the closed inward collar strip $\psi([0, 2\rho_0/3] \times [0, L))$,
`pushCollar2D` vanishes everywhere on $\overline{\Omega}$. -/
theorem pushCollar2D_eq_zero_outside_strip {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) (g : ℝ × ℝ → ℝ) {x : ℝ × ℝ}
    (hx : x ∈ closure Ω \ (boundaryCollarMap2D X Y '' (Icc 0 (2 * ρ₀ / 3) ×ˢ Ico 0 L))) :
    pushCollar2D ρ₀ X Y g x = 0 := by
  classical
  have hcol' := isAnalyticCollarExtension2D_iff.mp hcol
  have hchart := isBoundaryCollarChart2D_iff.mp hcol'.1
  have hL : 0 < L := hchart.1
  have hρ₀ : 0 < ρ₀ := hchart.2.1
  have hX_per : Function.Periodic X L := hchart.2.2.2.2.2.2.2.1
  have hY_per : Function.Periodic Y L := hchart.2.2.2.2.2.2.2.2.1
  by_cases hex : ∃ q ∈ Ioo (-ρ₀) ρ₀ ×ˢ (univ : Set ℝ), boundaryCollarMap2D X Y q = x
  · rw [pushCollar2D, dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨hq_mem, hq_eq⟩ := hex.choose_spec
    let ρ := hex.choose.1
    let θ := hex.choose.2
    obtain ⟨k, hk⟩ := collar_mod_period hL θ
    let θ' := θ - (k : ℝ) * L
    have hψ_eq : boundaryCollarMap2D X Y (ρ, θ') = x := by
      have hm := collarMap_int_mul (hX := hX_per) (hY := hY_per) ρ θ (-k)
      simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at hm
      rw [hm]; exact hq_eq
    rcases lt_or_ge ρ 0 with hneg | hnn
    · exfalso
      have hx_out : x ∈ (closure Ω)ᶜ :=
        hcol'.2.2.2.2.2 ⟨(ρ, θ'), ⟨⟨hq_mem.1.1.le, hneg⟩, hk⟩, hψ_eq⟩
      exact hx_out hx.1
    · have hge : 2 * ρ₀ / 3 ≤ ρ := by
        by_contra hlt
        push Not at hlt
        exact hx.2 ⟨(ρ, θ'), ⟨⟨hnn, hlt.le⟩, hk⟩, hψ_eq⟩
      have habs : 2 * ρ₀ / 3 ≤ |ρ| := by rwa [abs_of_nonneg hnn]
      rw [collarSymmetricCutoff_eq_zero hρ₀ habs, zero_mul]
  · rw [pushCollar2D, dite_eq_right_of_eq_false (eq_false hex)]

private noncomputable def collarDerivCLE (X Y : ℝ → ℝ) (ρ θ : ℝ)
    (hJ : collarJacobian X Y ρ θ ≠ 0) (hunit : deriv X θ ^ 2 + deriv Y θ ^ 2 = 1) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let a : ℝ := -deriv Y θ
  let b : ℝ := deriv X θ - ρ * iteratedDeriv 2 Y θ
  let c : ℝ := deriv X θ
  let d : ℝ := deriv Y θ + ρ * iteratedDeriv 2 X θ
  have hdet : a * d - b * c ≠ 0 := by
    have heq : a * d - b * c = -collarJacobian X Y ρ θ := by
      simp only [collarJacobian_def, collarCurvature_def, a, b, c, d]
      linear_combination -hunit
    rw [heq]
    exact neg_ne_zero.mpr hJ
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (a * v.1 + b * v.2, c * v.1 + d * v.2)
      invFun := fun w ↦
        ((d * w.1 - b * w.2) / (a * d - b * c), (-c * w.1 + a * w.2) / (a * d - b * c))
      map_add' := fun u v ↦ by ext <;> simp <;> ring
      map_smul' := fun r v ↦ by ext <;> simp [smul_eq_mul] <;> ring
      left_inv := fun v ↦ by
        ext <;> dsimp
        · rw [div_eq_iff hdet]; ring
        · rw [div_eq_iff hdet]; ring
      right_inv := fun w ↦ by
        ext <;> dsimp
        · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring
        · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring }

private lemma collarMap_hasFDerivAt (X Y : ℝ → ℝ) (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (ρ θ : ℝ)
    (hJ : collarJacobian X Y ρ θ ≠ 0) (hunit : deriv X θ ^ 2 + deriv Y θ ^ 2 = 1) :
    HasFDerivAt (boundaryCollarMap2D X Y)
      ((collarDerivCLE X Y ρ θ hJ hunit : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      (ρ, θ) := by
  have hX1 : HasDerivAt X (deriv X θ) θ := (hX.differentiable (by decide) θ).hasDerivAt
  have hY1 : HasDerivAt Y (deriv Y θ) θ := (hY.differentiable (by decide) θ).hasDerivAt
  have hX2 : HasDerivAt (deriv X) (iteratedDeriv 2 X θ) θ := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    exact ((contDiff_deriv_real hX).differentiable (by decide) θ).hasDerivAt
  have hY2 : HasDerivAt (deriv Y) (iteratedDeriv 2 Y θ) θ := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    exact ((contDiff_deriv_real hY).differentiable (by decide) θ).hasDerivAt
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ X p.2 - p.1 * deriv Y p.2)
      (((-deriv Y θ) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((deriv X θ - ρ * iteratedDeriv 2 Y θ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (ρ, θ) := by
    have h1 := hX1.comp_hasFDerivAt (ρ, θ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (ρ, θ))).mul
      (hY2.comp_hasFDerivAt (ρ, θ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
    refine (h1.sub h2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [smul_eq_mul]; ring
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ Y p.2 + p.1 * deriv X p.2)
      ((deriv X θ • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((deriv Y θ + ρ * iteratedDeriv 2 X θ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (ρ, θ) := by
    have h1 := hY1.comp_hasFDerivAt (ρ, θ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (ρ, θ))).mul
      (hX2.comp_hasFDerivAt (ρ, θ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
    refine (h1.add h2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [smul_eq_mul]; ring
  have heq : boundaryCollarMap2D X Y =
      fun p : ℝ × ℝ ↦ (X p.2 - p.1 * deriv Y p.2, Y p.2 + p.1 * deriv X p.2) :=
    funext fun p ↦ boundaryCollarMap2D_def X Y p.1 p.2
  rw [heq]
  refine (hfst.prodMk hsnd).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  ext <;> simp [collarDerivCLE, smul_eq_mul]

/-- The collar pushforward `pushCollar2D ρ₀ X Y g` is globally $C^\infty$ on $\mathbb{R}^2$
whenever $g \in C^\infty(\mathbb{R}^2)$ is $L$-periodic in $\theta$. -/
@[fun_prop]
theorem contDiff_pushCollar2D {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ)
    {g : ℝ × ℝ → ℝ} (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_per : ∀ ρ θ : ℝ, g (ρ, θ + L) = g (ρ, θ)) :
    ContDiff ℝ (⊤ : ℕ∞) (pushCollar2D ρ₀ X Y g) := by
  have hcol' := isAnalyticCollarExtension2D_iff.mp hcol
  have hchart := isBoundaryCollarChart2D_iff.mp hcol'.1
  have hL : 0 < L := hchart.1
  have hρ₀ : 0 < ρ₀ := hchart.2.1
  have hX_cd : ContDiff ℝ (⊤ : ℕ∞) X := hchart.2.2.2.2.1
  have hY_cd : ContDiff ℝ (⊤ : ℕ∞) Y := hchart.2.2.2.2.2.1
  have hX_per : Function.Periodic X L := hchart.2.2.2.2.2.2.2.1
  have hY_per : Function.Periodic Y L := hchart.2.2.2.2.2.2.2.2.1
  have hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1 := hchart.2.2.2.2.2.2.2.2.2.1
  have hψ_cd := contDiff_boundaryCollarMap2D hX_cd hY_cd
  let K_box : Set (ℝ × ℝ) := Icc (-(2 * ρ₀ / 3)) (2 * ρ₀ / 3) ×ˢ Icc 0 L
  have hK_cpt : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  let K_img : Set (ℝ × ℝ) := boundaryCollarMap2D X Y '' K_box
  have hK_closed : IsClosed K_img := (hK_cpt.image hψ_cd.continuous).isClosed
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ K_img
  · rcases hx with ⟨q, hq_box, rfl⟩
    have hq_cc : q.1 ∈ Icc (-ρ₀) ρ₀ :=
      ⟨by linarith [hq_box.1.1, hρ₀], by linarith [hq_box.1.2, hρ₀]⟩
    have hJ_ne : collarJacobian X Y q.1 q.2 ≠ 0 := by
      linarith [(hcol'.2.2.1 q.1 hq_cc q.2).1]
    have hfd := collarMap_hasFDerivAt X Y hX_cd hY_cd q.1 q.2 hJ_ne (hunit q.2)
    let φh := (hψ_cd.contDiffAt (x := q)).toOpenPartialHomeomorph _ hfd (by simp)
    have hq_src : q ∈ φh.source := (hψ_cd.contDiffAt (x := q)).mem_toOpenPartialHomeomorph_source
      hfd (by simp)
    have hψq_tgt : boundaryCollarMap2D X Y q ∈ φh.target :=
      (hψ_cd.contDiffAt (x := q)).image_mem_toOpenPartialHomeomorph_target hfd (by simp)
    let W : Set (ℝ × ℝ) := φh.target ∩ φh.symm ⁻¹' (Ioo (-ρ₀) ρ₀ ×ˢ (univ : Set ℝ))
    have hW_open : IsOpen W :=
      φh.continuousOn_symm.isOpen_inter_preimage φh.open_target (isOpen_Ioo.prod isOpen_univ)
    have hψq_W : boundaryCollarMap2D X Y q ∈ W := by
      refine ⟨hψq_tgt, ?_⟩
      change φh.symm (φh q) ∈ Ioo (-ρ₀) ρ₀ ×ˢ (univ : Set ℝ)
      rw [φh.left_inv hq_src]
      exact ⟨⟨by linarith [hq_box.1.1, hρ₀], by linarith [hq_box.1.2, hρ₀]⟩, mem_univ _⟩
    have hcoe : (φh : ℝ × ℝ → ℝ × ℝ) = boundaryCollarMap2D X Y := rfl
    have hsymm_q : φh.symm (boundaryCollarMap2D X Y q) = q := φh.left_inv hq_src
    have hsymm_cd : ContDiffAt ℝ (⊤ : ℕ∞) φh.symm (boundaryCollarMap2D X Y q) :=
      φh.contDiffAt_symm hψq_tgt
        (by rw [hcoe, hsymm_q]; exact hfd)
        (by rw [hcoe, hsymm_q]; exact hψ_cd.contDiffAt)
    have hloc_cd : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y ↦ collarSymmetricCutoff ρ₀ (φh.symm y).1 * g (φh.symm y))
        (boundaryCollarMap2D X Y q) :=
      ((contDiff_collarSymmetricCutoff ρ₀).contDiffAt.comp _
        (contDiffAt_fst.comp _ hsymm_cd)).mul (hg_cd.contDiffAt.comp _ hsymm_cd)
    refine hloc_cd.congr_of_eventuallyEq (Filter.eventually_of_mem (hW_open.mem_nhds hψq_W) ?_)
    intro y hy
    have hys : φh.symm y ∈ Ioo (-ρ₀) ρ₀ ×ˢ (univ : Set ℝ) := hy.2
    have hy_map : boundaryCollarMap2D X Y ((φh.symm y).1, (φh.symm y).2) = y := φh.right_inv hy.1
    have hval := pushCollar2D_eq_symm_collar hcol hg_per (Ioo_subset_Icc_self hys.1) (φh.symm y).2
    rw [hy_map] at hval
    exact hval
  · have hev : pushCollar2D ρ₀ X Y g =ᶠ[𝓝 x] fun _ ↦ 0 := by
      refine Filter.eventually_of_mem (hK_closed.isOpen_compl.mem_nhds hx) fun y hy ↦ ?_
      classical
      by_cases hex : ∃ q ∈ Ioo (-ρ₀) ρ₀ ×ˢ (univ : Set ℝ), boundaryCollarMap2D X Y q = y
      · rw [pushCollar2D, dite_eq_left_of_eq_true (eq_true hex)]
        obtain ⟨_hq_mem, hq_eq⟩ := hex.choose_spec
        by_cases habs : 2 * ρ₀ / 3 ≤ |hex.choose.1|
        · rw [collarSymmetricCutoff_eq_zero hρ₀ habs, zero_mul]
        · exfalso
          push Not at habs
          obtain ⟨k, hk⟩ := collar_mod_period hL hex.choose.2
          let θ' := hex.choose.2 - (k : ℝ) * L
          have hψ_eq : boundaryCollarMap2D X Y (hex.choose.1, θ') = y := by
            have hm := collarMap_int_mul (hX := hX_per) (hY := hY_per)
              hex.choose.1 hex.choose.2 (-k)
            simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at hm
            rw [hm]; exact hq_eq
          exact hy ⟨(hex.choose.1, θ'),
            ⟨abs_le.mp habs.le, Ico_subset_Icc_self hk⟩, hψ_eq⟩
      · rw [pushCollar2D, dite_eq_right_of_eq_false (eq_false hex)]
    exact contDiffAt_const.congr_of_eventuallyEq hev

end SymmetricCutoffAndPushforward

end PaperLib.SingularReactionDiffusion

end
