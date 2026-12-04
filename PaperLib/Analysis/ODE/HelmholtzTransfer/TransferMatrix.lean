/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.HelmholtzTransfer.Solutions
public import PaperLib.LinearAlgebra.Trace.UnimodularTrace.SpectralClassification
public import PaperLib.LinearAlgebra.Trace.UnimodularTrace.TraceMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Transfer Matrices, Reflection Symmetries, Homogeneous Layers, and Grönwall Bounds

Wronskian conservation, $\mathrm{SL}(2, \mathbb{R})$ transfer matrices, cocycle and tiling
factorization laws, spatial reflection symmetries, closed-form homogeneous layer formulas, and
intra-interval Grönwall estimates for one-dimensional Helmholtz equations.

## Main definitions

* `PaperLib.Analysis.Helmholtz.fundSolOne`, `PaperLib.Analysis.Helmholtz.fundSolTwo`: canonical
  fundamental solutions on `[a, b]` with initial Cauchy data `(1, 0)` and `(0, 1)`.
* `PaperLib.Analysis.Helmholtz.transferMatrix`: the $\mathrm{SL}(2, \mathbb{R})$ transfer matrix
  propagating Cauchy data across `[a, b]`.

## Main results

* `PaperLib.Analysis.Helmholtz.wronskian_eq_of_isHelmholtzSolOn`,
  `PaperLib.Analysis.Helmholtz.transferMatrix_self`,
  `PaperLib.Analysis.Helmholtz.transferMatrix_mulVec`,
  `PaperLib.Analysis.Helmholtz.IsHelmholtzSol.transferMatrix_mulVec`,
  `PaperLib.Analysis.Helmholtz.transferMatrix_congr_Ioo`,
  `PaperLib.Analysis.Helmholtz.transferMatrix_comp`,
  `PaperLib.Analysis.Helmholtz.transferMatrix_translate`,
  `PaperLib.Analysis.Helmholtz.transferMatrix_tiledWaveSpeed`: Wronskian conservation, Cauchy
  propagation, congruence, cocycle law, translation covariance, and finite word tiling
  factorization.
* `PaperLib.Analysis.Helmholtz.transferMatrix_inv_of_symm`,
  `PaperLib.Analysis.Helmholtz.transferMatrix_diag_eq_of_symm`,
  `PaperLib.Analysis.Helmholtz.reflectedWaveSpeed_state_neg`: reflection conjugation identities
  for symmetric unit cells and evenly reflected half-line wave speeds.
* `PaperLib.Analysis.Helmholtz.transferMatrix_const`,
  `PaperLib.Analysis.Helmholtz.transferMatrix_const_zero`,
  `PaperLib.Analysis.Helmholtz.transferMatrix_const_one`,
  `PaperLib.Analysis.Helmholtz.transferMatrix_const_inv`,
  `PaperLib.Analysis.Helmholtz.transferMatrix_const_self`: closed-form homogeneous layer transfer
  matrices.
* `PaperLib.Analysis.Helmholtz.state_norm_le_of_interval`,
  `PaperLib.Analysis.Helmholtz.state_norm_le_of_left_interval`: forward and left-interval
  Grönwall estimates for 1D Helmholtz Cauchy states.

## References

* J. M. Melenk and S. Sauter, "Wavenumber explicit convergence analysis for Galerkin
  discretizations of the Helmholtz equation", *SIAM J. Numer. Anal.* 49 (2011), 1210–1243,
  doi:10.1137/090776202.
* C. M. Linton, "The Green's function for the two-dimensional Helmholtz equation in periodic
  domains", *J. Eng. Math.* 33 (1998), 377–401, doi:10.1023/a:1004377501747.
* M. Ainsworth, P. Davies, D. Duncan, B. Rynne, and P. Martin, *Topics in Computational Wave
  Propagation*, LNCSE, Springer, 2003, doi:10.1007/978-3-642-55483-4.
* R. Weder, *Spectral and Scattering Theory for Wave Propagation in Perturbed Stratified Media*,
  Applied Mathematical Sciences, Springer, 1991, doi:10.1007/978-1-4612-4430-1.
-/

public section

open Filter Function MeasureTheory Set
open scoped Matrix MatrixGroups Topology
open PaperLib.Matrix (reflectionDiag reflectionDiag_mulVec reflectionDiag_mul_self)
open PaperLib.Matrix.SpecialLinearGroup (evalTransferWord evalTransferWord_append
  inv_eq_reflection_mul_self_iff)

namespace PaperLib.Analysis.Helmholtz

/-! ### 1. Wronskian Conservation, `SL(2, ℝ)` Transfer Matrices, Cocycle Law, and Symmetry -/

section TransferMatrix

private lemma mulVec_mulVec_apply (M N : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    (M * N) *ᵥ v = M *ᵥ (N *ᵥ v) :=
  (Matrix.mulVec_mulVec v M N).symm

private lemma matrix_fin_two_eq_of_mulVec_basis {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h1 : A *ᵥ ![1, 0] = B *ᵥ ![1, 0]) (h2 : A *ᵥ ![0, 1] = B *ᵥ ![0, 1]) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrArg (fun v : Fin 2 → ℝ ↦ v 0) h1
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrArg (fun v : Fin 2 → ℝ ↦ v 0) h2
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrArg (fun v : Fin 2 → ℝ ↦ v 1) h1
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrArg (fun v : Fin 2 → ℝ ↦ v 1) h2

/-- First canonical fundamental solution on `[a, b]` with initial data `(u(a), u'(a)) = (1, 0)`. -/
@[expose] noncomputable def fundSolOne (c : ℝ → ℝ) (ω a b : ℝ) : ℝ → ℝ := ivpSolOn c ω a b 1 0

/-- Definitional unfolding of `PaperLib.Analysis.Helmholtz.fundSolOne`. -/
theorem fundSolOne_def (c : ℝ → ℝ) (ω a b : ℝ) : fundSolOne c ω a b = ivpSolOn c ω a b 1 0 := rfl

/-- Second canonical fundamental solution on `[a, b]` with initial data `(u(a), u'(a)) = (0, 1)`. -/
@[expose] noncomputable def fundSolTwo (c : ℝ → ℝ) (ω a b : ℝ) : ℝ → ℝ := ivpSolOn c ω a b 0 1

/-- Definitional unfolding of `PaperLib.Analysis.Helmholtz.fundSolTwo`. -/
theorem fundSolTwo_def (c : ℝ → ℝ) (ω a b : ℝ) : fundSolTwo c ω a b = ivpSolOn c ω a b 0 1 := rfl

private lemma ac_of_eq_add_intervalIntegral (f : ℝ → ℝ) {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b)
    (heq : ∀ t ∈ Set.Icc a b, f t = f a + ∫ s in a..t, g s) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval f a b :=
  (((LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval).add
    (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral' hg left_mem_uIcc)).congr
    fun t ht ↦ (heq t (uIcc_of_le hab ▸ ht)).symm

/-- **Wronskian conservation**: for any two 1D Helmholtz solutions `u₁, u₂` on `[a, b]` (`a ≤ b`),
the Wronskian `u₁(t) u₂'(t) - u₁'(t) u₂(t)` is constant on `[a, b]`. -/
theorem wronskian_eq_of_isHelmholtzSolOn {c : ℝ → ℝ} {ω a b : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hab : a ≤ b) (hu₁ : IsHelmholtzSolOn c ω a b u₁) (hu₂ : IsHelmholtzSolOn c ω a b u₂) :
    u₁ b * deriv u₂ b - deriv u₁ b * u₂ b = u₁ a * deriv u₂ a - deriv u₁ a * u₂ a := by
  let g₁ : ℝ → ℝ := fun τ ↦ -(ω ^ 2 / c τ ^ 2) * u₁ τ
  let g₂ : ℝ → ℝ := fun τ ↦ -(ω ^ 2 / c τ ^ 2) * u₂ τ
  have hg₁_i : IntervalIntegrable g₁ volume a b :=
    (hu₁.2 a b (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)).1
  have hg₂_i : IntervalIntegrable g₂ volume a b :=
    (hu₂.2 a b (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)).1
  have hu₁_ac := ac_of_eq_add_intervalIntegral u₁
    ((hu₁.continuousOn_deriv hab).intervalIntegrable_of_Icc hab)
    (hu₁.eq_add_intervalIntegral hab) hab
  have hu₂_ac := ac_of_eq_add_intervalIntegral u₂
    ((hu₂.continuousOn_deriv hab).intervalIntegrable_of_Icc hab)
    (hu₂.eq_add_intervalIntegral hab) hab
  have hv₁_ac := ac_of_eq_add_intervalIntegral (deriv u₁) hg₁_i
    (fun t ht ↦ by linarith [(hu₁.2 a t (left_mem_Icc.mpr hab) ht).2]) hab
  have hv₂_ac := ac_of_eq_add_intervalIntegral (deriv u₂) hg₂_i
    (fun t ht ↦ by linarith [(hu₂.2 a t (left_mem_Icc.mpr hab) ht).2]) hab
  let W : ℝ → ℝ := fun t ↦ u₁ t * deriv u₂ t - deriv u₁ t * u₂ t
  have hderiv_ae : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt W 0 t := by
    have hnea : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
    have hneb : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
    have hae1 := IntervalIntegrable.ae_hasDerivAt_integral hg₁_i (a := a) (b := b)
    have hae2 := IntervalIntegrable.ae_hasDerivAt_integral hg₂_i (a := a) (b := b)
    filter_upwards [hae1, hae2, hnea, hneb] with t htg₁ htg₂ hta htb ht
    rw [uIcc_of_le hab] at ht
    have hIoo : Set.Icc a b ∈ 𝓝 t := Icc_mem_nhds (ht.1.lt_of_ne' hta) (ht.2.lt_of_ne htb)
    have hdv₁ : HasDerivAt (deriv u₁) (g₁ t) t :=
      ((htg₁ (uIcc_of_le hab ▸ ht) a left_mem_uIcc).const_add
        (deriv u₁ a)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hIoo fun r hr ↦ by
          linarith [(hu₁.2 a r (left_mem_Icc.mpr hab) hr).2])
    have hdv₂ : HasDerivAt (deriv u₂) (g₂ t) t :=
      ((htg₂ (uIcc_of_le hab ▸ ht) a left_mem_uIcc).const_add
        (deriv u₂ a)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hIoo fun r hr ↦ by
          linarith [(hu₂.2 a r (left_mem_Icc.mpr hab) hr).2])
    refine (((hu₁.1 t ht).hasDerivAt hIoo |>.mul hdv₂).sub
      (hdv₁.mul ((hu₂.1 t ht).hasDerivAt hIoo))).congr_deriv ?_
    simp only [g₁, g₂]; ring
  obtain ⟨_, hC⟩ := ((hu₁_ac.mul hv₂_ac).sub (hv₁_ac.mul hu₂_ac)).const_of_ae_hasDerivAt_zero
    hderiv_ae
  exact (hC b right_mem_uIcc).trans (hC a left_mem_uIcc).symm

private lemma det_fundSol_eq_one {c : ℝ → ℝ} {ω a b : ℝ}
    (hab : a ≤ b) (hc : IsAdmissibleWaveSpeedOn c a b) :
    (Matrix.of ![![fundSolOne c ω a b b, fundSolTwo c ω a b b],
        ![deriv (fundSolOne c ω a b) b, deriv (fundSolTwo c ω a b) b]]).det = 1 := by
  rw [Matrix.det_fin_two_of]
  have hw := wronskian_eq_of_isHelmholtzSolOn (c := c) (ω := ω) hab
    (isHelmholtzSolOn_ivpSolOn 1 0 hab hc) (isHelmholtzSolOn_ivpSolOn 0 1 hab hc)
  have h10 : fundSolOne c ω a b a = 1 := ivpSolOn_initial 1 0 hab hc
  have hd10 : deriv (fundSolOne c ω a b) a = 0 := deriv_ivpSolOn_initial 1 0 hab hc
  have h01 : fundSolTwo c ω a b a = 0 := ivpSolOn_initial 0 1 hab hc
  have hd01 : deriv (fundSolTwo c ω a b) a = 1 := deriv_ivpSolOn_initial 0 1 hab hc
  change fundSolOne c ω a b b * deriv (fundSolTwo c ω a b) b -
    deriv (fundSolOne c ω a b) b * fundSolTwo c ω a b b =
    fundSolOne c ω a b a * deriv (fundSolTwo c ω a b) a -
    deriv (fundSolOne c ω a b) a * fundSolTwo c ω a b a at hw
  rw [h10, hd10, h01, hd01] at hw
  linarith

/-- The $\mathrm{SL}(2, \mathbb{R})$ transfer matrix propagating Cauchy data `(u(a), u'(a))` to
`(u(b), u'(b))` across `[a, b]` when `a ≤ b` and `c` is admissible on `[a, b]`, and `1` outside
that domain. -/
noncomputable def transferMatrix (c : ℝ → ℝ) (ω a b : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  by
    classical
    exact if h : a ≤ b ∧ IsAdmissibleWaveSpeedOn c a b then
      ⟨Matrix.of ![![fundSolOne c ω a b b, fundSolTwo c ω a b b],
          ![deriv (fundSolOne c ω a b) b, deriv (fundSolTwo c ω a b) b]],
        det_fundSol_eq_one h.1 h.2⟩
    else 1

/-- Definitional unfolding of `PaperLib.Analysis.Helmholtz.transferMatrix` on valid intervals. -/
theorem transferMatrix_def {c : ℝ → ℝ} {ω a b : ℝ}
    (hab : a ≤ b) (hc : IsAdmissibleWaveSpeedOn c a b) :
    (transferMatrix c ω a b : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![fundSolOne c ω a b b, fundSolTwo c ω a b b],
         ![deriv (fundSolOne c ω a b) b, deriv (fundSolTwo c ω a b) b]] := by
  classical
  exact congrArg Subtype.val (dite_eq_left ⟨hab, hc⟩)

/-- Identity transfer matrix on a degenerate interval `[a, a]`. -/
@[simp, grind =]
theorem transferMatrix_self (c : ℝ → ℝ) (ω a : ℝ) :
    transferMatrix c ω a a = 1 := by
  classical
  by_cases hc : IsAdmissibleWaveSpeedOn c a a
  · ext i j
    rw [transferMatrix_def le_rfl hc]
    fin_cases i <;> fin_cases j <;>
      simp [fundSolOne_def, fundSolTwo_def, ivpSolOn_initial (a := a) (b := a) _ _ le_rfl hc,
        deriv_ivpSolOn_initial (a := a) (b := a) _ _ le_rfl hc]
  · exact dite_eq_right (not_and_of_not_right _ hc)

/-- Cauchy state propagation: for any 1D Helmholtz solution `u` on `[a, b]`, multiplication by
`transferMatrix c ω a b` maps `![u a, deriv u a]` to `![u b, deriv u b]`. -/
theorem transferMatrix_mulVec {c : ℝ → ℝ} {ω a b : ℝ} {u : ℝ → ℝ}
    (hab : a ≤ b) (hc : IsAdmissibleWaveSpeedOn c a b) (hu : IsHelmholtzSolOn c ω a b u) :
    (transferMatrix c ω a b : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![u a, deriv u a] =
      ![u b, deriv u b] := by
  let u₁ := fundSolOne c ω a b
  let u₂ := fundSolTwo c ω a b
  let w : ℝ → ℝ := fun t ↦ u a * u₁ t + deriv u a * u₂ t
  have hw_sol : IsHelmholtzSolOn c ω a b w :=
    IsHelmholtzSolOn.linear_comb (differentiable_ivpSolOn c ω a b 1 0)
      (differentiable_ivpSolOn c ω a b 0 1) (isHelmholtzSolOn_ivpSolOn 1 0 hab hc)
      (isHelmholtzSolOn_ivpSolOn 0 1 hab hc) (u a) (deriv u a)
  have hdw : ∀ t, deriv w t = u a * deriv u₁ t + deriv u a * deriv u₂ t := fun t ↦
    ((differentiable_ivpSolOn c ω a b 1 0 t).hasDerivAt.const_mul (u a) |>.add
      ((differentiable_ivpSolOn c ω a b 0 1 t).hasDerivAt.const_mul (deriv u a))).deriv
  have hwa : w a = u a := by
    simp [w, u₁, u₂, fundSolOne_def, fundSolTwo_def, ivpSolOn_initial _ _ hab hc]
  have hdwa : deriv w a = deriv u a := by
    rw [hdw a]; simp [u₁, u₂, fundSolOne_def, fundSolTwo_def, deriv_ivpSolOn_initial _ _ hab hc]
  have heq_w := hw_sol.eqOn_ivpSolOn hab hc
  have hdeq_w := hw_sol.deriv_eqOn_ivpSolOn hab hc
  rw [hwa, hdwa] at heq_w hdeq_w
  have hub : u b = w b :=
    (hu.eqOn_ivpSolOn hab hc (right_mem_Icc.mpr hab)).trans (heq_w (right_mem_Icc.mpr hab)).symm
  have hdub : deriv u b = deriv w b :=
    (hu.deriv_eqOn_ivpSolOn hab hc (right_mem_Icc.mpr hab)).trans
      (hdeq_w (right_mem_Icc.mpr hab)).symm
  rw [transferMatrix_def hab hc]
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hub, w]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hdub, hdw b]; ring

/-- Global solution specialization of `transferMatrix_mulVec`. -/
theorem IsHelmholtzSol.transferMatrix_mulVec {c : ℝ → ℝ} {ω a b : ℝ} {u : ℝ → ℝ}
    (hab : a ≤ b) (hc : IsAdmissibleWaveSpeedOn c a b) (hu : IsHelmholtzSol c ω u) :
    (transferMatrix c ω a b : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![u a, deriv u a] =
      ![u b, deriv u b] :=
  PaperLib.Analysis.Helmholtz.transferMatrix_mulVec hab hc (hu.on hab)

/-- Congruence of `transferMatrix` when two admissible wave speeds agree on `(a, b)`. -/
theorem transferMatrix_congr_Ioo {c₁ c₂ : ℝ → ℝ} {ω a b : ℝ}
    (hab : a ≤ b) (hc₁ : IsAdmissibleWaveSpeedOn c₁ a b) (hc₂ : IsAdmissibleWaveSpeedOn c₂ a b)
    (hcongr : ∀ x ∈ Set.Ioo a b, c₁ x = c₂ x) :
    transferMatrix c₁ ω a b = transferMatrix c₂ ω a b := by
  have hcol : ∀ u₀ v₀ : ℝ,
      (transferMatrix c₁ ω a b : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![u₀, v₀] =
        (transferMatrix c₂ ω a b : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![u₀, v₀] := fun u₀ v₀ ↦ by
    have hu := (isHelmholtzSolOn_ivpSolOn (c := c₁) (ω := ω) u₀ v₀ hab hc₁).congr_Ioo hab hcongr
    have hm1 := transferMatrix_mulVec hab hc₁
      (isHelmholtzSolOn_ivpSolOn (c := c₁) (ω := ω) u₀ v₀ hab hc₁)
    have hm2 := transferMatrix_mulVec hab hc₂ hu
    rw [ivpSolOn_initial u₀ v₀ hab hc₁, deriv_ivpSolOn_initial u₀ v₀ hab hc₁] at hm1 hm2
    exact hm1.trans hm2.symm
  exact Subtype.ext (matrix_fin_two_eq_of_mulVec_basis (hcol 1 0) (hcol 0 1))

/-- **Cocycle propagation law**: for `a ≤ m ≤ b` and `c` admissible on `[a, b]`,
`transferMatrix c ω m b * transferMatrix c ω a m = transferMatrix c ω a b`. -/
theorem transferMatrix_comp {c : ℝ → ℝ} {ω a m b : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) (hc : IsAdmissibleWaveSpeedOn c a b) :
    transferMatrix c ω m b * transferMatrix c ω a m = transferMatrix c ω a b := by
  have hab : a ≤ b := ham.trans hmb
  have hcol : ∀ u₀ v₀ : ℝ,
      ((transferMatrix c ω m b * transferMatrix c ω a m : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![u₀, v₀] =
        (transferMatrix c ω a b : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![u₀, v₀] := fun u₀ v₀ ↦ by
    have hsol := isHelmholtzSolOn_ivpSolOn (c := c) (ω := ω) u₀ v₀ hab hc
    have h1 := transferMatrix_mulVec ham (hc.mono le_rfl hmb) (hsol.mono le_rfl hmb)
    have h2 := transferMatrix_mulVec hmb (hc.mono ham le_rfl) (hsol.mono ham le_rfl)
    have h3 := transferMatrix_mulVec hab hc hsol
    rw [ivpSolOn_initial u₀ v₀ hab hc, deriv_ivpSolOn_initial u₀ v₀ hab hc] at h1 h3
    rw [Matrix.SpecialLinearGroup.coe_mul, mulVec_mulVec_apply, h1, h2, ← h3]
  exact Subtype.ext (matrix_fin_two_eq_of_mulVec_basis (hcol 1 0) (hcol 0 1))

/-- Spatial translation covariance of `transferMatrix`. -/
theorem transferMatrix_translate {c : ℝ → ℝ} {ω a b s : ℝ}
    (hab : a ≤ b) (hc : IsAdmissibleWaveSpeedOn (fun t ↦ c (t + s)) a b) :
    transferMatrix (fun t ↦ c (t + s)) ω a b = transferMatrix c ω (a + s) (b + s) := by
  have hc_shift := (isAdmissibleWaveSpeedOn_translate_iff c a b s).mp hc
  have hab_shift : a + s ≤ b + s := add_le_add_left hab s
  have hcol : ∀ u₀ v₀ : ℝ,
      (transferMatrix (fun t ↦ c (t + s)) ω a b : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![u₀, v₀] =
        (transferMatrix c ω (a + s) (b + s) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![u₀, v₀] := by
    intro u₀ v₀
    let u := ivpSolOn c ω (a + s) (b + s) u₀ v₀
    have hdiff := differentiable_ivpSolOn c ω (a + s) (b + s) u₀ v₀
    have hshift_sol : IsHelmholtzSolOn (fun t ↦ c (t + s)) ω a b (fun t ↦ u (t + s)) := by
      refine ⟨fun t _ ↦
        ((hdiff.comp (differentiable_id.add_const s)) t).hasDerivAt.hasDerivWithinAt,
        fun t₁ t₂ ht₁ ht₂ ↦ ?_⟩
      obtain ⟨hi, heq⟩ := (isHelmholtzSolOn_ivpSolOn (ω := ω) u₀ v₀ hab_shift hc_shift).2
        (t₁ + s) (t₂ + s) ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
        ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
      refine ⟨by simpa using hi.comp_add_right s, ?_⟩
      rw [deriv_comp_add_right u t₁ s (hdiff (t₁ + s)),
        deriv_comp_add_right u t₂ s (hdiff (t₂ + s)), heq,
        intervalIntegral.integral_comp_add_right (fun τ ↦ -(ω ^ 2 / c τ ^ 2) * u τ) s]
    have hm := transferMatrix_mulVec hab hc hshift_sol
    have hm_s := transferMatrix_mulVec (ω := ω) hab_shift hc_shift
      (isHelmholtzSolOn_ivpSolOn (ω := ω) u₀ v₀ hab_shift hc_shift)
    have h0s : ivpSolOn c ω (a + s) (b + s) u₀ v₀ (a + s) = u₀ :=
      ivpSolOn_initial u₀ v₀ hab_shift hc_shift
    have hd0s : deriv (ivpSolOn c ω (a + s) (b + s) u₀ v₀) (a + s) = v₀ :=
      deriv_ivpSolOn_initial u₀ v₀ hab_shift hc_shift
    rw [deriv_comp_add_right u a s (hdiff (a + s)),
      deriv_comp_add_right u b s (hdiff (b + s))] at hm
    dsimp [u] at hm
    rw [h0s, hd0s] at hm hm_s
    exact hm.trans hm_s.symm
  exact Subtype.ext (matrix_fin_two_eq_of_mulVec_basis (hcol 1 0) (hcol 0 1))

/-- **Finite word tiling factorization**: for admissible unit-cell profiles `cA, cB` on `[0, 1]`
and any binary word `w : List Bool`, the transfer matrix across `[0, w.length]` equals
`evalTransferWord (transferMatrix cA ω 0 1) (transferMatrix cB ω 0 1) w`. -/
theorem transferMatrix_tiledWaveSpeed {cA cB : ℝ → ℝ}
    (hcA : IsAdmissibleWaveSpeedOn cA 0 1) (hcB : IsAdmissibleWaveSpeedOn cB 0 1)
    (ω : ℝ) (w : List Bool) :
    transferMatrix (tiledWaveSpeed cA cB w) ω 0 w.length =
      evalTransferWord (transferMatrix cA ω 0 1) (transferMatrix cB ω 0 1) w := by
  induction w with
  | nil => simp
  | cons b w' ih =>
    set cFull : ℝ → ℝ := tiledWaveSpeed cA cB (b :: w')
    have hcFull := isAdmissibleWaveSpeed_tiledWaveSpeed hcA hcB (b :: w')
    have hlen_eq : ((b :: w').length : ℝ) = 1 + (w'.length : ℝ) := by simp [add_comm]
    have h1L : (1 : ℝ) ≤ ((b :: w').length : ℝ) := by
      rw [hlen_eq]; exact le_add_of_nonneg_right (Nat.cast_nonneg w'.length)
    have hcomp := transferMatrix_comp (c := cFull) (ω := ω) zero_le_one h1L
      (hcFull.on (zero_le_one.trans h1L))
    have hfirst : transferMatrix cFull ω 0 1 =
        if b then transferMatrix cA ω 0 1 else transferMatrix cB ω 0 1 := by
      have hcongr : ∀ x ∈ Set.Ioo (0 : ℝ) 1, cFull x = (if b then cA else cB) x := fun x hx ↦ by
        dsimp only [cFull]
        rw [tiledWaveSpeed_apply_of_mem_Ico cA cB (b :: w') (k := 0) (by simp)
          ⟨by simpa using hx.1.le, by simpa using hx.2⟩]
        simp
      have hcb : IsAdmissibleWaveSpeedOn (if b then cA else cB) 0 1 := by cases b <;> assumption
      rw [transferMatrix_congr_Ioo zero_le_one (hcFull.on zero_le_one) hcb hcongr]
      cases b <;> simp
    have hrest : transferMatrix cFull ω 1 ((b :: w').length : ℝ) =
        transferMatrix (tiledWaveSpeed cA cB w') ω 0 w'.length := by
      let cShift : ℝ → ℝ := fun t ↦ cFull (t + 1)
      have hcShift : IsAdmissibleWaveSpeedOn cShift 0 w'.length := by
        have h' := (isAdmissibleWaveSpeedOn_translate_iff cFull 0 w'.length 1).mpr
          (hcFull.on (by linarith [h1L, hlen_eq]))
        simpa [cShift, hlen_eq, add_comm] using h'
      have htr : transferMatrix cShift ω 0 w'.length =
          transferMatrix cFull ω 1 ((b :: w').length : ℝ) := by
        have h' :=
          transferMatrix_translate (c := cFull) (ω := ω) (Nat.cast_nonneg w'.length) hcShift
        simpa [cShift, hlen_eq, add_comm] using h'
      have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) w'.length, cShift t = tiledWaveSpeed cA cB w' t := by
        intro t ht
        set k : ℕ := ⌊t⌋₊
        have hk : k < w'.length := (Nat.floor_lt ht.1.le).mpr ht.2
        have ht_mem : t ∈ Set.Ico (k : ℝ) (k + 1) := ⟨Nat.floor_le ht.1.le, Nat.lt_floor_add_one t⟩
        have ht1_mem : t + 1 ∈ Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 1 : ℕ) + 1) := by
          push_cast; exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
        dsimp only [cShift, cFull]
        rw [tiledWaveSpeed_apply_of_mem_Ico cA cB (b :: w') (Nat.succ_lt_succ hk) ht1_mem,
          tiledWaveSpeed_apply_of_mem_Ico cA cB w' hk ht_mem]
        have hsub : t + 1 - ((k + 1 : ℕ) : ℝ) = t - (k : ℝ) := by push_cast; ring
        rw [hsub]; rfl
      rw [← htr, transferMatrix_congr_Ioo (Nat.cast_nonneg w'.length) hcShift
        ((isAdmissibleWaveSpeed_tiledWaveSpeed hcA hcB w').on (Nat.cast_nonneg w'.length)) hcongr]
    rw [← hcomp, hfirst, hrest, ih]
    have hword : (b :: w') = [b] ++ w' := rfl
    rw [hword, evalTransferWord_append]
    cases b <;> simp

/-- **Symmetric unit lemma**: if `c` is admissible on `[0, 1]` and spatially symmetric
(`c(x) = c(1 - x)` on `[0, 1]`), then the inverse of `T = transferMatrix c ω 0 1` equals
`reflectionDiag ℝ * T * reflectionDiag ℝ`. -/
theorem transferMatrix_inv_of_symm {c : ℝ → ℝ} {ω : ℝ}
    (hc : IsAdmissibleWaveSpeedOn c 0 1) (hsymm : ∀ x ∈ Set.Icc 0 1, c x = c (1 - x)) :
    ((transferMatrix c ω 0 1)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
      reflectionDiag ℝ * (transferMatrix c ω 0 1 : Matrix (Fin 2) (Fin 2) ℝ) *
        reflectionDiag ℝ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := transferMatrix c ω 0 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := reflectionDiag ℝ
  have hmul_id : (S * M * S) * M = 1 := by
    have hcheck : ∀ u₀ v₀ : ℝ,
        ((S * M * S) * M) *ᵥ ![u₀, v₀] = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![u₀, v₀] := by
      intro u₀ v₀
      let u := ivpSolOn c ω 0 1 u₀ v₀
      have hdiff := differentiable_ivpSolOn c ω 0 1 u₀ v₀
      have hm1 : M *ᵥ ![u₀, v₀] = ![u 1, deriv u 1] := by
        simpa [M, u, ivpSolOn_initial u₀ v₀ zero_le_one hc,
          deriv_ivpSolOn_initial u₀ v₀ zero_le_one hc] using
          transferMatrix_mulVec zero_le_one hc
            (isHelmholtzSolOn_ivpSolOn (c := c) (ω := ω) u₀ v₀ zero_le_one hc)
      have hrefl : IsHelmholtzSolOn c ω 0 1 (fun x ↦ u (1 - x)) := by
        have h := isHelmholtzSolOn_comp_sub_left (s₀ := 1) (a := 0) (b := 1) hdiff
          (by simpa using isHelmholtzSolOn_ivpSolOn (c := c) (ω := ω) u₀ v₀ zero_le_one hc)
        exact h.congr_Ioo zero_le_one fun x hx ↦ (hsymm x (Ioo_subset_Icc_self hx)).symm
      have hm2 : M *ᵥ ![u 1, -deriv u 1] = ![u₀, -v₀] := by
        have h := transferMatrix_mulVec (ω := ω) zero_le_one hc hrefl
        have h0 : ivpSolOn c ω 0 1 u₀ v₀ 0 = u₀ := ivpSolOn_initial u₀ v₀ zero_le_one hc
        have hd0 : deriv (ivpSolOn c ω 0 1 u₀ v₀) 0 = v₀ :=
          deriv_ivpSolOn_initial u₀ v₀ zero_le_one hc
        rw [deriv_comp_sub_left u 0 1 (hdiff (1 - 0)), deriv_comp_sub_left u 1 1 (hdiff (1 - 1)),
          sub_zero, sub_self] at h
        dsimp [u] at h
        rw [h0, hd0] at h
        exact h
      rw [← reflectionDiag_mulVec ℝ (u 1) (deriv u 1)] at hm2
      have hS_hm2 : (S * M * S) *ᵥ ![u 1, deriv u 1] = ![u₀, v₀] := by
        have h := congrArg (fun x ↦ S *ᵥ x) hm2
        change S *ᵥ (M *ᵥ (S *ᵥ ![u 1, deriv u 1])) = S *ᵥ ![u₀, -v₀] at h
        rw [← mulVec_mulVec_apply M S ![u 1, deriv u 1],
          ← mulVec_mulVec_apply S (M * S) ![u 1, deriv u 1],
          ← Matrix.mul_assoc S M S, reflectionDiag_mulVec ℝ u₀ (-v₀), neg_neg] at h
        exact h
      rw [mulVec_mulVec_apply (S * M * S) M ![u₀, v₀], hm1, hS_hm2, Matrix.one_mulVec]
    exact matrix_fin_two_eq_of_mulVec_basis (hcheck 1 0) (hcheck 0 1)
  have hminv : M * ((transferMatrix c ω 0 1)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    simp [M]
  calc ((transferMatrix c ω 0 1)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)
    _ = ((S * M * S) * M) * ((transferMatrix c ω 0 1)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [hmul_id, Matrix.one_mul]
    _ = S * M * S := by rw [Matrix.mul_assoc (S * M * S), hminv, Matrix.mul_one]

/-- Diagonal equality `T 0 0 = T 1 1` for the transfer matrix of a spatially symmetric unit
cell on `[0, 1]`. -/
theorem transferMatrix_diag_eq_of_symm {c : ℝ → ℝ} {ω : ℝ}
    (hc : IsAdmissibleWaveSpeedOn c 0 1) (hsymm : ∀ x ∈ Set.Icc 0 1, c x = c (1 - x)) :
    (transferMatrix c ω 0 1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      (transferMatrix c ω 0 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
  refine (inv_eq_reflection_mul_self_iff (transferMatrix c ω 0 1)).mp ?_
  have hinv := transferMatrix_inv_of_symm (ω := ω) hc hsymm
  rwa [Matrix.inv_def, (transferMatrix c ω 0 1).det_coe, Ring.inverse_one, one_smul,
    ← Matrix.SpecialLinearGroup.coe_inv] at hinv

/-- **Negative half-line reflection propagation**: for a globally admissible profile `cPos` and
a global solution `u` for `reflectedWaveSpeed cPos`, the Cauchy state at `-L` (`L ≥ 0`) is obtained
by conjugating the positive-axis transfer matrix `transferMatrix cPos ω 0 L` with
`reflectionDiag ℝ`. -/
theorem reflectedWaveSpeed_state_neg {cPos : ℝ → ℝ} {ω L : ℝ} {u : ℝ → ℝ}
    (hc : IsAdmissibleWaveSpeed cPos) (hL : 0 ≤ L)
    (hu : IsHelmholtzSol (reflectedWaveSpeed cPos) ω u) :
    ![u (-L), deriv u (-L)] =
      (reflectionDiag ℝ * (transferMatrix cPos ω 0 L : Matrix (Fin 2) (Fin 2) ℝ) *
        reflectionDiag ℝ) *ᵥ ![u 0, deriv u 0] := by
  have hv_sol : IsHelmholtzSolOn cPos ω 0 L (fun y ↦ u (0 - y)) := by
    have h := isHelmholtzSolOn_comp_sub_left (s₀ := 0) (a := 0) (b := L) hu.1
      (by simpa using hu.on (neg_nonpos.mpr hL))
    exact h.congr_Ioo hL fun τ hτ ↦ by
      rw [zero_sub, reflectedWaveSpeed_neg, reflectedWaveSpeed_of_nonneg cPos hτ.1.le]
  have hm := transferMatrix_mulVec hL (hc.on hL) hv_sol
  have hd0 : deriv (fun y ↦ u (0 - y)) 0 = -deriv u 0 := by
    have h0 : DifferentiableAt ℝ u (0 - 0) := by rw [sub_zero]; exact hu.1 0
    rw [deriv_comp_sub_left u 0 0 h0, sub_zero]
  have hdL : deriv (fun y ↦ u (0 - y)) L = -deriv u (-L) := by
    have hL0 : DifferentiableAt ℝ u (0 - L) := by rw [zero_sub]; exact hu.1 (-L)
    rw [deriv_comp_sub_left u L 0 hL0, zero_sub]
  rw [sub_zero, zero_sub, hd0, hdL,
    ← reflectionDiag_mulVec ℝ (u 0) (deriv u 0),
    ← reflectionDiag_mulVec ℝ (u (-L)) (deriv u (-L))] at hm
  have hS := congrArg (fun x ↦ reflectionDiag ℝ *ᵥ x) hm
  have hSS : ∀ v : Fin 2 → ℝ,
      reflectionDiag ℝ *ᵥ (reflectionDiag ℝ *ᵥ v) = v := fun v ↦ by
    rw [← mulVec_mulVec_apply (reflectionDiag ℝ) (reflectionDiag ℝ) v,
      reflectionDiag_mul_self, Matrix.one_mulVec]
  rw [hSS] at hS
  rw [mulVec_mulVec_apply
      (reflectionDiag ℝ * (transferMatrix cPos ω 0 L : Matrix (Fin 2) (Fin 2) ℝ))
      (reflectionDiag ℝ) ![u 0, deriv u 0],
    mulVec_mulVec_apply (reflectionDiag ℝ)
      (transferMatrix cPos ω 0 L : Matrix (Fin 2) (Fin 2) ℝ)
      (reflectionDiag ℝ *ᵥ ![u 0, deriv u 0])]
  exact hS.symm

end TransferMatrix

/-! ### 2. Homogeneous Layer Transfer Matrices and Intra-Interval Grönwall Estimates -/

section HomogeneousAndGronwall

private lemma isAdmissibleWaveSpeed_const {c₀ : ℝ} (hc₀ : 0 < c₀) :
    IsAdmissibleWaveSpeed (fun _ ↦ c₀) :=
  ⟨measurable_const, fun _ _ _ ↦ ⟨c₀, c₀, hc₀, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩⟩

private lemma isHelmholtzSolOn_of_hasDerivAt {c : ℝ → ℝ} {ω a b : ℝ} {u u' : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' (-(ω ^ 2 / c t ^ 2) * u t) t)
    (hc : Continuous (fun t ↦ -(ω ^ 2 / c t ^ 2) * u t)) :
    IsHelmholtzSolOn c ω a b u := by
  have hdu : ∀ t, deriv u t = u' t := fun t ↦ (hu t).deriv
  refine ⟨fun t _ ↦ (hdu t ▸ hu t).hasDerivWithinAt, fun s t _ _ ↦ ⟨hc.intervalIntegrable s t, ?_⟩⟩
  rw [hdu t, hdu s]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hu' τ)
    (hc.intervalIntegrable s t)).symm

private lemma cos_sin_helmholtzSolOn (c₀ ω A B : ℝ) :
    let k : ℝ := ω / c₀
    let u : ℝ → ℝ := fun t ↦ A * Real.cos (k * t) + B * Real.sin (k * t)
    let v : ℝ → ℝ := fun t ↦ -A * k * Real.sin (k * t) + B * k * Real.cos (k * t)
    IsHelmholtzSolOn (fun _ ↦ c₀) ω 0 1 u ∧ ∀ t, deriv u t = v t := by
  intro k u v
  have hk_sq : k ^ 2 = ω ^ 2 / c₀ ^ 2 := by simp [k, div_pow]
  have hu : ∀ t, HasDerivAt u (v t) t := fun t ↦ by
    have hcos := ((Real.hasDerivAt_cos (k * t)).comp t ((hasDerivAt_id t).const_mul k)).const_mul A
    have hsin := ((Real.hasDerivAt_sin (k * t)).comp t ((hasDerivAt_id t).const_mul k)).const_mul B
    exact (hcos.add hsin).congr_deriv (by dsimp only [v]; ring)
  have hv : ∀ t, HasDerivAt v (-(ω ^ 2 / c₀ ^ 2) * u t) t := fun t ↦ by
    have hsin := ((Real.hasDerivAt_sin (k * t)).comp t
      ((hasDerivAt_id t).const_mul k)).const_mul (-A * k)
    have hcos := ((Real.hasDerivAt_cos (k * t)).comp t
      ((hasDerivAt_id t).const_mul k)).const_mul (B * k)
    refine (hsin.add hcos).congr_deriv ?_
    dsimp only [u]; rw [← hk_sq]; ring
  refine ⟨isHelmholtzSolOn_of_hasDerivAt hu hv ?_, fun t ↦ (hu t).deriv⟩
  exact continuous_const.mul ((continuous_const.mul (Real.continuous_cos.comp
    (continuous_const.mul continuous_id))).add (continuous_const.mul (Real.continuous_sin.comp
    (continuous_const.mul continuous_id))))

/-- **Homogeneous layer transfer matrix (`ω ≠ 0`)**: for constant wave speed `c₀ > 0` and
non-zero frequency `ω`, the unit-cell transfer matrix on `[0, 1]` is the explicit elliptic
rotation-scaling matrix `[[cos(ω/c₀), (c₀/ω) sin(ω/c₀)], [-(ω/c₀) sin(ω/c₀), cos(ω/c₀)]]`. -/
theorem transferMatrix_const {c₀ : ℝ} (hc₀ : 0 < c₀) {ω : ℝ} (hω : ω ≠ 0) :
    (transferMatrix (fun _ ↦ c₀) ω 0 1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos (ω / c₀), (c₀ / ω) * Real.sin (ω / c₀)],
        ![-(ω / c₀) * Real.sin (ω / c₀), Real.cos (ω / c₀)]] := by
  have hadm := (isAdmissibleWaveSpeed_const hc₀).on zero_le_one
  obtain ⟨hsol₁, hd₁⟩ := cos_sin_helmholtzSolOn c₀ ω 1 0
  obtain ⟨hsol₂, hd₂⟩ := cos_sin_helmholtzSolOn c₀ ω 0 (c₀ / ω)
  have hm₁ := transferMatrix_mulVec zero_le_one hadm hsol₁
  have hm₂ := transferMatrix_mulVec zero_le_one hadm hsol₂
  rw [hd₁ 0, hd₁ 1] at hm₁
  rw [hd₂ 0, hd₂ 1] at hm₂
  have hk : (c₀ / ω) * (ω / c₀) = 1 := by field_simp [hc₀.ne', hω]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, zero_add,
    neg_zero, mul_one, hk] at hm₁ hm₂
  refine matrix_fin_two_eq_of_mulVec_basis ?_ ?_
  · ext i; fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrArg (fun v : Fin 2 → ℝ ↦ v 0) hm₁
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrArg (fun v : Fin 2 → ℝ ↦ v 1) hm₁
  · ext i; fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrArg (fun v : Fin 2 → ℝ ↦ v 0) hm₂
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrArg (fun v : Fin 2 → ℝ ↦ v 1) hm₂

/-- **Homogeneous layer transfer matrix at zero frequency (`ω = 0`)**: shear matrix
`[[1, 1], [0, 1]]`. -/
theorem transferMatrix_const_zero {c₀ : ℝ} (hc₀ : 0 < c₀) :
    (transferMatrix (fun _ ↦ c₀) 0 0 1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![1, 1], ![0, 1]] := by
  have hadm := (isAdmissibleWaveSpeed_const hc₀).on zero_le_one
  have hm₁ := transferMatrix_mulVec zero_le_one hadm
    (isHelmholtzSolOn_of_hasDerivAt (c := fun _ ↦ c₀) (ω := 0) (a := 0) (b := 1)
      (fun t ↦ hasDerivAt_const t (1 : ℝ))
      (fun _ ↦ (hasDerivAt_const _ (0 : ℝ)).congr_deriv
        (show (0 : ℝ) = -(0 ^ 2 / c₀ ^ 2) * 1 by ring))
      (by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          neg_zero, mul_one]
        exact continuous_const))
  have hm₂ := transferMatrix_mulVec zero_le_one hadm
    (isHelmholtzSolOn_of_hasDerivAt (c := fun _ ↦ c₀) (ω := 0) (a := 0) (b := 1)
      (fun t ↦ hasDerivAt_id t)
      (fun t ↦ (hasDerivAt_const t (1 : ℝ)).congr_deriv
        (show (0 : ℝ) = -(0 ^ 2 / c₀ ^ 2) * id t by simp))
      (by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          neg_zero, id_eq, zero_mul]
        exact continuous_const))
  simp only [deriv_const', id_eq] at hm₁ hm₂
  refine matrix_fin_two_eq_of_mulVec_basis ?_ ?_
  · ext i; fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrArg (fun v : Fin 2 → ℝ ↦ v 0) hm₁
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrArg (fun v : Fin 2 → ℝ ↦ v 1) hm₁
  · ext i; fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrArg (fun v : Fin 2 → ℝ ↦ v 0) hm₂
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrArg (fun v : Fin 2 → ℝ ↦ v 1) hm₂

/-- Homogeneous layer transfer matrix for unit wave speed `c₀ = 1` (`ω ≠ 0`). -/
theorem transferMatrix_const_one {ω : ℝ} (hω : ω ≠ 0) :
    (transferMatrix (fun _ ↦ 1) ω 0 1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos ω, (1 / ω) * Real.sin ω], ![-ω * Real.sin ω, Real.cos ω]] := by
  simpa only [div_one] using transferMatrix_const zero_lt_one hω

/-- Homogeneous layer transfer matrix for reciprocal wave speed `c₀ = r⁻¹` (`r > 0`, `ω ≠ 0`). -/
theorem transferMatrix_const_inv {r : ℝ} (hr : 0 < r) {ω : ℝ} (hω : ω ≠ 0) :
    (transferMatrix (fun _ ↦ r⁻¹) ω 0 1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos (r * ω), (1 / (r * ω)) * Real.sin (r * ω)],
        ![-(r * ω) * Real.sin (r * ω), Real.cos (r * ω)]] := by
  have h := transferMatrix_const (inv_pos.mpr hr) hω
  have h1 : ω / r⁻¹ = r * ω := by field_simp
  have h2 : r⁻¹ / ω = 1 / (r * ω) := by field_simp
  rwa [h1, h2] at h

/-- Homogeneous layer transfer matrix for positive wave speed `c₀ = r` (`r > 0`, `ω ≠ 0`). -/
theorem transferMatrix_const_self {r : ℝ} (hr : 0 < r) {ω : ℝ} (hω : ω ≠ 0) :
    (transferMatrix (fun _ ↦ r) ω 0 1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos (ω / r), (r / ω) * Real.sin (ω / r)],
        ![-(ω / r) * Real.sin (ω / r), Real.cos (ω / r)]] :=
  transferMatrix_const hr hω

private lemma fin_two_norm_le' {y : Fin 2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h0 : |y 0| ≤ M) (h1 : |y 1| ≤ M) : ‖y‖ ≤ M := by
  rw [pi_norm_le_iff_of_nonneg hM]; intro i; fin_cases i <;> simpa [Real.norm_eq_abs]

private lemma abs_fin_two_zero_le' (y : Fin 2 → ℝ) : |y 0| ≤ ‖y‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0

private lemma abs_fin_two_one_le' (y : Fin 2 → ℝ) : |y 1| ≤ ‖y‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm y 1

/-- **Intra-interval Grönwall bound**: if `0 < cMin ≤ c(t)` on `[a, a + L]` (`L ≥ 0`) with `c`
measurable and `u` solves the 1D Helmholtz equation, then for all `x ∈ [a, a + L]`,
`max |u(x)| |u'(x)| ≤ exp(max(1, ω² / cMin²) * L) * max |u(a)| |u'(a)|`. -/
theorem state_norm_le_of_interval {c : ℝ → ℝ} {ω a L cMin : ℝ} {u : ℝ → ℝ}
    (hL : 0 ≤ L) (hc : Measurable c) (hcMin : 0 < cMin)
    (hlow : ∀ t ∈ Set.Icc a (a + L), cMin ≤ c t) (hu : IsHelmholtzSol c ω u) :
    ∀ x ∈ Set.Icc a (a + L),
      max |u x| |deriv u x| ≤ Real.exp (max 1 (ω ^ 2 / cMin ^ 2) * L) * max |u a| |deriv u a| := by
  intro x hx
  have hab : a ≤ a + L := le_add_of_nonneg_right hL
  have hsol := hu.on hab
  set K : ℝ := max 1 (ω ^ 2 / cMin ^ 2)
  have hK_nn : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  have hf₁ := isCaratheodoryLipschitzOn_helmholtzRHS (ω := ω) hab hc hcMin hlow
  let x₁ : ℝ → (Fin 2 → ℝ) := fun t ↦ ![u t, deriv u t]
  have hx₁_cont : ContinuousOn x₁ (Set.Icc a (a + L)) :=
    continuousOn_pi.mpr fun i ↦ by
      fin_cases i <;> [exact hsol.continuousOn; exact hsol.continuousOn_deriv hab]
  have hx₁_eq : ∀ t ∈ Set.Icc a (a + L),
      x₁ t = x₁ a + ∫ s in a..t, helmholtzRHS c ω s (x₁ s) := by
    intro t ht
    have hint : IntervalIntegrable (fun s ↦ helmholtzRHS c ω s (x₁ s)) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hf₁.integrableOn_comp hx₁_cont).mono_set (Icc_subset_Icc_right ht.2))
    have hp0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).intervalIntegral_comp_comm hint
    have hp1 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).intervalIntegral_comp_comm hint
    simp only [ContinuousLinearMap.proj_apply, helmholtzRHS_zero, helmholtzRHS_one] at hp0 hp1
    ext i; fin_cases i
    · change u t = u a + (∫ s in a..t, helmholtzRHS c ω s (x₁ s)) 0
      rw [← hp0]; exact hsol.eq_add_intervalIntegral hab t ht
    · change deriv u t = deriv u a + (∫ s in a..t, helmholtzRHS c ω s (x₁ s)) 1
      rw [← hp1]
      have hsub : ∀ τ ∈ uIcc a t, -(ω ^ 2 / c τ ^ 2) * x₁ τ 0 = -(ω ^ 2 / c τ ^ 2) * u τ :=
        fun _ _ ↦ rfl
      rw [intervalIntegral.integral_congr hsub]
      linarith [(hsol.2 a t (left_mem_Icc.mpr hab) ht).2]
  have hf₂_zero : ∀ s, helmholtzRHS c ω s 0 = 0 := fun s ↦ by ext i; fin_cases i <;> simp
  have hf₂_int : IntegrableOn (fun s ↦ helmholtzRHS c ω s 0) (Set.Icc a (a + L)) := by
    simp only [hf₂_zero]; exact integrableOn_zero
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₂ := helmholtzRHS c ω) (x₂ := fun _ ↦ 0) hf₁ hx₁_cont continuousOn_const
    hf₂_int hx₁_eq (fun t _ ↦ by simp [hf₂_zero]) x hx
  simp only [sub_zero, hf₂_zero, norm_zero, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul] at hgr
  have hnorm_eq : ∀ t : ℝ, ‖x₁ t‖ = max |u t| |deriv u t| := fun t ↦
    le_antisymm (fin_two_norm_le' (le_trans (abs_nonneg _) (le_max_left _ _))
      (le_max_left _ _) (le_max_right _ _))
      (max_le (abs_fin_two_zero_le' (x₁ t)) (abs_fin_two_one_le' (x₁ t)))
  rw [hnorm_eq x, hnorm_eq a] at hgr
  change max |u x| |deriv u x| ≤ max |u a| |deriv u a| * Real.exp ((x - a) * K) at hgr
  have hexp : Real.exp ((x - a) * K) ≤ Real.exp (K * L) :=
    Real.exp_le_exp.mpr (by nlinarith [hx.2, hK_nn])
  calc max |u x| |deriv u x|
    _ ≤ max |u a| |deriv u a| * Real.exp ((x - a) * K) := hgr
    _ ≤ max |u a| |deriv u a| * Real.exp (K * L) :=
        mul_le_mul_of_nonneg_left hexp (le_trans (abs_nonneg _) (le_max_left _ _))
    _ = Real.exp (K * L) * max |u a| |deriv u a| := mul_comm _ _

/-- **Symmetric left-interval Grönwall bound**: if `0 < cMin ≤ c(t)` on `[a - L, a]` (`L ≥ 0`) with
`c` measurable and `u` solves the 1D Helmholtz equation, then for all `x ∈ [a - L, a]`,
`max |u(x)| |u'(x)| ≤ exp(max(1, ω² / cMin²) * L) * max |u(a)| |u'(a)|`. -/
theorem state_norm_le_of_left_interval {c : ℝ → ℝ} {ω a L cMin : ℝ} {u : ℝ → ℝ}
    (hL : 0 ≤ L) (hc : Measurable c) (hcMin : 0 < cMin)
    (hlow : ∀ t ∈ Set.Icc (a - L) a, cMin ≤ c t) (hu : IsHelmholtzSol c ω u) :
    ∀ x ∈ Set.Icc (a - L) a,
      max |u x| |deriv u x| ≤ Real.exp (max 1 (ω ^ 2 / cMin ^ 2) * L) * max |u a| |deriv u a| := by
  intro x hx
  let uRefl : ℝ → ℝ := fun y ↦ u (a - y)
  let cRefl : ℝ → ℝ := fun y ↦ c (a - y)
  have huRefl : IsHelmholtzSol cRefl ω uRefl := by
    refine ⟨hu.1.comp ((differentiable_const a).sub differentiable_id), fun s t _ ↦ ?_⟩
    obtain ⟨hi, heq⟩ := hu.2 (a - t) (a - s) (by linarith)
    have hcomp : (∫ τ in s..t, -(ω ^ 2 / cRefl τ ^ 2) * uRefl τ) =
        ∫ σ in (a - t)..(a - s), -(ω ^ 2 / c σ ^ 2) * u σ :=
      intervalIntegral.integral_comp_sub_left (fun σ ↦ -(ω ^ 2 / c σ ^ 2) * u σ) a
    refine ⟨IntervalIntegrable.symm
      (by simpa only [sub_sub_cancel] using IntervalIntegrable.comp_sub_left hi a), ?_⟩
    rw [deriv_comp_sub_left u t a (hu.1 (a - t)), deriv_comp_sub_left u s a (hu.1 (a - s)),
      hcomp, ← heq]
    ring
  have hbound := state_norm_le_of_interval hL (hc.comp (measurable_const.sub measurable_id))
    hcMin (fun y hy ↦ hlow (a - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩) huRefl
    (a - x) ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩
  have hd_ax : deriv uRefl (a - x) = -deriv u x := by
    simpa [sub_sub_cancel] using deriv_comp_sub_left u (a - x) a (hu.1 (a - (a - x)))
  have hd_0 : deriv uRefl 0 = -deriv u a := by
    simpa using deriv_comp_sub_left u 0 a (hu.1 (a - 0))
  simpa [uRefl, sub_sub_cancel, zero_add, hd_ax, hd_0, abs_neg] using hbound

end HomogeneousAndGronwall

/-! ### 3. Active Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Explicit evaluation of `transferMatrix_const` at `c₀ = 1` and `ω = π / 2`:
`T = [[0, 2 / π], [-π / 2, 0]]`. -/
private theorem transferMatrix_const_pi_div_two_witness :
    (transferMatrix (fun _ ↦ 1) (Real.pi / 2) 0 1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![0, 2 / Real.pi], ![-(Real.pi / 2), 0]] := by
  have hpi : Real.pi / 2 ≠ 0 := by positivity
  rw [transferMatrix_const_one hpi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Non-commutativity witness for two homogeneous layers `cA ≡ 1` and `cB ≡ 1 / 2` at `ω = π / 4`:
`T_A * T_B ≠ T_B * T_A`, and the corresponding bilayer tilings `[true, false]` and `[false, true]`
have distinct transfer matrices. -/
private theorem tiledWaveSpeed_noncomm_bilayer_witness :
    let cA : ℝ → ℝ := fun _ ↦ 1
    let cB : ℝ → ℝ := fun _ ↦ 1 / 2
    let ω : ℝ := Real.pi / 4
    transferMatrix cA ω 0 1 * transferMatrix cB ω 0 1 ≠
      transferMatrix cB ω 0 1 * transferMatrix cA ω 0 1 ∧
    transferMatrix (tiledWaveSpeed cA cB [true, false]) ω 0 2 ≠
      transferMatrix (tiledWaveSpeed cA cB [false, true]) ω 0 2 := by
  intro cA cB ω
  have hcA_pos : (0 : ℝ) < 1 := zero_lt_one
  have hcB_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hω_ne : ω ≠ 0 := by dsimp [ω]; positivity
  have hTA := transferMatrix_const hcA_pos hω_ne
  have hTB := transferMatrix_const hcB_pos hω_ne
  have h1 : ω / 1 = Real.pi / 4 := by dsimp [ω]; ring
  have h2 : ω / (1 / 2) = Real.pi / 2 := by dsimp [ω]; ring
  have hne : transferMatrix cA ω 0 1 * transferMatrix cB ω 0 1 ≠
      transferMatrix cB ω 0 1 * transferMatrix cA ω 0 1 := by
    intro heq
    have h00 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ ↦
      (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) heq
    dsimp only [cA, cB] at h00
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      hTA, hTB, h1, h2] at h00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Real.cos_pi_div_two, Real.sin_pi_div_two] at h00
    have hlhs : (Real.sqrt 2 / 2 * 0 + (1 / ω) * (Real.sqrt 2 / 2) * (-(Real.pi / 2) * 1)) =
        -Real.sqrt 2 := by dsimp [ω]; field_simp [Real.pi_ne_zero]; ring
    have hrhs : (0 * (Real.sqrt 2 / 2) + (1 / 2 / ω) * 1 * (-(Real.pi / 4) * (Real.sqrt 2 / 2))) =
        -(Real.sqrt 2 / 4) := by dsimp [ω]; field_simp [Real.pi_ne_zero]; ring
    rw [hlhs, hrhs] at h00
    linarith [Real.sqrt_pos.mpr zero_lt_two]
  refine ⟨hne, fun heq ↦ hne ?_⟩
  have hcA := (isAdmissibleWaveSpeed_const hcA_pos).on zero_le_one
  have hcB := (isAdmissibleWaveSpeed_const hcB_pos).on zero_le_one
  have ht1 : transferMatrix (tiledWaveSpeed cA cB [true, false]) ω 0 2 =
      transferMatrix cB ω 0 1 * transferMatrix cA ω 0 1 := by
    have h : transferMatrix (tiledWaveSpeed cA cB [true, false]) ω 0 2 =
        evalTransferWord (transferMatrix cA ω 0 1) (transferMatrix cB ω 0 1) [true, false] :=
      transferMatrix_tiledWaveSpeed hcA hcB ω [true, false]
    have hw : evalTransferWord (transferMatrix cA ω 0 1) (transferMatrix cB ω 0 1) [true, false] =
        transferMatrix cB ω 0 1 * transferMatrix cA ω 0 1 := by
      rw [show ([true, false] : List Bool) = [true] ++ [false] from rfl, evalTransferWord_append]
      simp
    exact h.trans hw
  have ht2 : transferMatrix (tiledWaveSpeed cA cB [false, true]) ω 0 2 =
      transferMatrix cA ω 0 1 * transferMatrix cB ω 0 1 := by
    have h : transferMatrix (tiledWaveSpeed cA cB [false, true]) ω 0 2 =
        evalTransferWord (transferMatrix cA ω 0 1) (transferMatrix cB ω 0 1) [false, true] :=
      transferMatrix_tiledWaveSpeed hcA hcB ω [false, true]
    have hw : evalTransferWord (transferMatrix cA ω 0 1) (transferMatrix cB ω 0 1) [false, true] =
        transferMatrix cA ω 0 1 * transferMatrix cB ω 0 1 := by
      rw [show ([false, true] : List Bool) = [false] ++ [true] from rfl, evalTransferWord_append]
      simp
    exact h.trans hw
  rw [ht1, ht2] at heq
  exact heq.symm

private lemma eulerCauchy_sol (α A B : ℝ) :
    let ω : ℝ := Real.sqrt (α ^ 2 + 1 / 4)
    let L : ℝ → ℝ := fun t ↦ α * Real.log (1 + t)
    let S : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t)
    let u : ℝ → ℝ := fun t ↦ S t * (A * Real.cos (L t) + B * Real.sin (L t))
    let v : ℝ → ℝ := fun t ↦ (S t)⁻¹ * ((A / 2 + α * B) * Real.cos (L t) +
      (B / 2 - α * A) * Real.sin (L t))
    IsHelmholtzSolOn (fun x ↦ 1 + x) ω 0 1 u ∧ ∀ t, -1 < t → deriv u t = v t := by
  intro ω L S u v
  have hpos : ∀ t : ℝ, -1 < t → 0 < 1 + t := fun t ht ↦ by linarith
  have hω_sq : ω ^ 2 = α ^ 2 + 1 / 4 := Real.sq_sqrt (by positivity)
  have hd_add : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ 1 + r) 1 t := fun t ↦
    ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (show (0 : ℝ) + 1 = 1 by ring)
  have hd_log : ∀ t : ℝ, -1 < t → HasDerivAt L (α / (1 + t)) t := fun t ht ↦
    (((Real.hasDerivAt_log (hpos t ht).ne').comp t (hd_add t)).const_mul α).congr_deriv (by ring)
  have hd_sqrt : ∀ t : ℝ, -1 < t → HasDerivAt S (1 / (2 * S t)) t := fun t ht ↦
    ((Real.hasDerivAt_sqrt (hpos t ht).ne').comp t (hd_add t)).congr_deriv (mul_one _)
  have hd_inv_sqrt : ∀ t : ℝ, -1 < t → HasDerivAt (fun r ↦ (S r)⁻¹) (-1 / (2 * S t * (1 + t))) t :=
    fun t ht ↦ by
      have hs_ne : S t ≠ 0 := (Real.sqrt_pos.mpr (hpos t ht)).ne'
      refine ((hd_sqrt t ht).inv hs_ne).congr_deriv ?_
      field_simp [hs_ne, (hpos t ht).ne']; rw [Real.sq_sqrt (hpos t ht).le]
  have hu_deriv : ∀ t, -1 < t → HasDerivAt u (v t) t := fun t ht ↦ by
    have hcos := ((Real.hasDerivAt_cos (L t)).comp t (hd_log t ht)).const_mul A
    have hsin := ((Real.hasDerivAt_sin (L t)).comp t (hd_log t ht)).const_mul B
    refine ((hd_sqrt t ht).mul (hcos.add hsin)).congr_deriv ?_
    have hs_ne : S t ≠ 0 := (Real.sqrt_pos.mpr (hpos t ht)).ne'
    simp only [Pi.add_apply, Function.comp_def]
    dsimp only [v, S, L]; field_simp [hs_ne, (hpos t ht).ne']
    rw [Real.sq_sqrt (hpos t ht).le]; ring
  have hv_deriv : ∀ t, -1 < t → HasDerivAt v (-(ω ^ 2 / (1 + t) ^ 2) * u t) t := fun t ht ↦ by
    have hcos := ((Real.hasDerivAt_cos (L t)).comp t (hd_log t ht)).const_mul (A / 2 + α * B)
    have hsin := ((Real.hasDerivAt_sin (L t)).comp t (hd_log t ht)).const_mul (B / 2 - α * A)
    refine ((hd_inv_sqrt t ht).mul (hcos.add hsin)).congr_deriv ?_
    have hs_ne : S t ≠ 0 := (Real.sqrt_pos.mpr (hpos t ht)).ne'
    simp only [Pi.add_apply, Function.comp_def]
    dsimp only [u, S, L]; rw [hω_sq]
    have hsq : Real.sqrt (1 + t) * Real.sqrt (1 + t) = 1 + t := Real.mul_self_sqrt (hpos t ht).le
    have hsimp1 : ((1 + t) * (-((A + 2 * α * B) * Real.cos (α * Real.log (1 + t)) +
          (B - 2 * A * α) * Real.sin (α * Real.log (1 + t))) +
        2 * α * (-((A + 2 * α * B) * Real.sin (α * Real.log (1 + t))) +
          Real.cos (α * Real.log (1 + t)) * (B - 2 * A * α))) * 4) =
        (Real.sqrt (1 + t) * Real.sqrt (1 + t)) *
          (-(4 * α ^ 2 + 1) * (A * Real.cos (α * Real.log (1 + t)) +
            B * Real.sin (α * Real.log (1 + t)))) * 4 := by rw [hsq]; ring
    field_simp [hs_ne, (hpos t ht).ne']; rw [hsimp1]; field_simp [hs_ne]; ring
  refine ⟨⟨fun t ht ↦ ((hu_deriv t (by linarith [ht.1])).deriv ▸
    hu_deriv t (by linarith [ht.1])).hasDerivWithinAt, fun s t hs ht ↦ ?_⟩,
    fun t ht ↦ (hu_deriv t ht).deriv⟩
  have hcont : ContinuousOn (fun τ ↦ -(ω ^ 2 / (1 + τ) ^ 2) * u τ) (Set.Icc 0 1) := by
    refine ((continuousOn_const.div ((continuous_const.add continuous_id).continuousOn.pow 2)
      (fun τ hτ ↦ pow_ne_zero 2 (hpos τ (by linarith [hτ.1])).ne')).neg).mul
      (fun τ hτ ↦ (hu_deriv τ (by linarith [hτ.1])).continuousAt.continuousWithinAt)
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hint := IntervalIntegrable.mono_set (hcont.intervalIntegrable_of_Icc (μ := volume) h01)
    (uIcc_subset_uIcc (uIcc_of_le h01 ▸ hs) (uIcc_of_le h01 ▸ ht))
  refine ⟨hint, ?_⟩
  rw [(hu_deriv t (by linarith [ht.1])).deriv, (hu_deriv s (by linarith [hs.1])).deriv]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ hv_deriv τ ?_) hint).symm
  have hsub := uIcc_subset_uIcc (uIcc_of_le h01 ▸ hs) (uIcc_of_le h01 ▸ ht) hτ
  rw [uIcc_of_le h01] at hsub
  linarith [hsub.1]

/-- Sharpness witness for `transferMatrix_inv_of_symm`: the spatially non-symmetric unit-cell
profile `c(x) = 1 + x` on `[0, 1]` satisfies `T 0 0 ≠ T 1 1` and fails
`T⁻¹ = reflectionDiag ℝ * T * reflectionDiag ℝ` at frequency
`ω = √((π / log 2)² + 1 / 4)`. -/
private theorem non_symm_linear_unit_witness :
    let c : ℝ → ℝ := fun x ↦ 1 + x
    let α : ℝ := Real.pi / Real.log 2
    let ω : ℝ := Real.sqrt (α ^ 2 + 1 / 4)
    let T := transferMatrix c ω 0 1
    IsAdmissibleWaveSpeedOn c 0 1 ∧
      (T : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ (T : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ∧
      ((T⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) ≠
        reflectionDiag ℝ * (T : Matrix (Fin 2) (Fin 2) ℝ) * reflectionDiag ℝ := by
  intro c α ω T
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hα_ne : α ≠ 0 := (div_pos Real.pi_pos hlog_pos).ne'
  have hadm : IsAdmissibleWaveSpeedOn c 0 1 :=
    ⟨measurable_const.add measurable_id, 1, 2, zero_lt_one,
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  let u₁ : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t) *
    (1 * Real.cos (α * Real.log (1 + t)) + -(1 / (2 * α)) * Real.sin (α * Real.log (1 + t)))
  let u₂ : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t) *
    (0 * Real.cos (α * Real.log (1 + t)) + 1 / α * Real.sin (α * Real.log (1 + t)))
  obtain ⟨hsol₁, hd₁⟩ := eulerCauchy_sol α 1 (-(1 / (2 * α)))
  obtain ⟨hsol₂, hd₂⟩ := eulerCauchy_sol α 0 (1 / α)
  change IsHelmholtzSolOn c ω 0 1 u₁ at hsol₁
  change ∀ t, -1 < t → deriv u₁ t = _ at hd₁
  change IsHelmholtzSolOn c ω 0 1 u₂ at hsol₂
  change ∀ t, -1 < t → deriv u₂ t = _ at hd₂
  have hm₁ := transferMatrix_mulVec zero_le_one hadm hsol₁
  have hm₂ := transferMatrix_mulVec zero_le_one hadm hsol₂
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  have hlog1 : α * Real.log (1 + 1) = Real.pi := by
    rw [h11]; dsimp [α]; exact div_mul_cancel₀ Real.pi hlog_pos.ne'
  have hsqrt1 : Real.sqrt (1 + 1) = Real.sqrt 2 := by rw [h11]
  have hu₁0 : u₁ 0 = 1 := by simp [u₁]
  have hdu₁0 : deriv u₁ 0 = 0 := by rw [hd₁ 0 (by norm_num)]; simp [hα_ne]
  have hu₁1 : u₁ 1 = -Real.sqrt 2 := by dsimp [u₁]; rw [hlog1, hsqrt1]; simp
  have hu₂0 : u₂ 0 = 0 := by simp [u₂]
  have hdu₂0 : deriv u₂ 0 = 1 := by rw [hd₂ 0 (by norm_num)]; simp [hα_ne]
  have hdu₂1 : deriv u₂ 1 = -(Real.sqrt 2)⁻¹ := by
    rw [hd₂ 1 (by norm_num)]; dsimp only; rw [hlog1, hsqrt1]; simp [hα_ne]
  rw [hu₁0, hdu₁0, hu₁1] at hm₁
  rw [hu₂0, hdu₂0, hdu₂1] at hm₂
  have hT00 : (T : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -Real.sqrt 2 := by
    simpa [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congrArg (fun v : Fin 2 → ℝ ↦ v 0) hm₁
  have hT11 : (T : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = -(Real.sqrt 2)⁻¹ := by
    simpa [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congrArg (fun v : Fin 2 → ℝ ↦ v 1) hm₂
  have hdiag_ne : (T : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ (T : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
    rw [hT00, hT11]
    intro heq
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsq : Real.sqrt 2 ^ 2 = 1 := by
      have h1 : Real.sqrt 2 = (Real.sqrt 2)⁻¹ := by linarith
      calc Real.sqrt 2 ^ 2 = Real.sqrt 2 * Real.sqrt 2 := sq _
        _ = Real.sqrt 2 * (Real.sqrt 2)⁻¹ := by nth_rw 2 [h1]
        _ = 1 := mul_inv_cancel₀ hsqrt_ne
    rw [Real.sq_sqrt zero_le_two] at hsq
    norm_num at hsq
  exact ⟨hadm, hdiag_ne, fun hinv ↦
    hdiag_ne ((inv_eq_reflection_mul_self_iff T).mp hinv)⟩

end Witnesses

end PaperLib.Analysis.Helmholtz
