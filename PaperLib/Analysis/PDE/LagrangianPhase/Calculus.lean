/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.LagrangianPhase.Basic
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.DiscreteSubset
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Smoothness and First/Second Fréchet Derivatives of the Lagrangian Phase Operator

Under standard Lean axioms, this module establishes global $C^\infty$ regularity, exact spectral
formulas for first and second Fréchet derivatives, orthogonal-conjugation equivariance, and
third-derivative Hessian chain rules for the Lagrangian phase operator
`PaperLib.PDE.lagrangianPhase` on real `n × n` matrices:

1. **Global $C^\infty$ regularity (`contDiff_lagrangianPhase`)**: local holomorphic logarithm
   lifting `z₀⁻¹ * det(1 + I • sym(M)_ℂ)` around any matrix `M₀` proves that `lagrangianPhase`
   is infinitely Fréchet differentiable everywhere on `Matrix (Fin n) (Fin n) ℝ`.
2. **First and second Fréchet derivatives (`fderiv_lagrangianPhase_diagonal`,
   `secondDeriv_lagrangianPhase_diagonal`, `fderiv_lagrangianPhase_conj_orthogonal`,
   `secondDeriv_lagrangianPhase_conj_orthogonal`)**: exact spectral formulas
   `DF(diag λ)(H) = ∑ i, H_{ii} / (1 + λ_i^2)` and
   `D²F(diag λ)(H, H) = -∑_{i,j} (λ_i + λ_j) / ((1 + λ_i^2)(1 + λ_j^2)) H_{ij}^2`
   and orthogonal-invariance transfer to arbitrary symmetric matrices.
3. **Hessian chain rule (`fderiv_lagrangianPhase_hessianMatrix_diagonal`,
   `fderiv_lagrangianPhase_hessianMatrix_apply`)**: explicit third-derivative formula for
   `x ↦ lagrangianPhase (coordHessianMatrix u x)` on `C³` functions.

## Main results

- `PaperLib.PDE.contDiff_lagrangianPhase`: global `C^∞` smoothness of `lagrangianPhase`.
- `PaperLib.PDE.differentiable_lagrangianPhase`: global differentiability of `lagrangianPhase`.
- `PaperLib.PDE.hasDerivAt_lagrangianPhase_diagonal`: directional derivative at `diagonal λ`.
- `PaperLib.PDE.fderiv_lagrangianPhase_diagonal`: Fréchet derivative at `diagonal λ`.
- `PaperLib.PDE.fderiv_lagrangianPhase_conj_orthogonal`: orthogonal conjugation formula for `DF`.
- `PaperLib.PDE.fderiv_lagrangianPhase_isHermitian`: spectral formula for `DF(M)(H)` at
  Hermitian `M`.
- `PaperLib.PDE.secondDeriv_lagrangianPhase_diagonal`: second directional derivative at
  `diagonal λ`.
- `PaperLib.PDE.fderiv_lagrangianPhase_hessianMatrix_diagonal`: diagonal Hessian chain rule.
- `PaperLib.PDE.fderiv_lagrangianPhase_hessianMatrix_apply`: general Hessian chain rule.
- `PaperLib.PDE.secondDeriv_lagrangianPhase_conj_orthogonal`: orthogonal conjugation for `D²F`.

## References

- R. Harvey and H. B. Lawson, Jr., *Calibrated geometries*, Acta Math. **148** (1982), 47–157,
  `doi:10.1007/bf02392726`.
- L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second order
  elliptic equations, III: Functions of the eigenvalues of the Hessian*, Acta Math. **155** (1985),
  261–301, `doi:10.1007/bf02392544`.
- Y. Yuan, *Global solutions to special Lagrangian equations*, Proc. Amer. Math. Soc. **134**
  (2006), 1355–1358, `doi:10.1090/s0002-9939-05-08081-0`.
- D. D. Joyce, *Riemannian Holonomy Groups and Calibrated Geometry*, Oxford Univ. Press, 2007,
  `doi:10.1093/oso/9780199215607.001.0001`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open PaperLib.Analysis.PDE
open Filter InnerProductSpace Matrix Metric Set TopologicalSpace
open TauCeti.PDE (coefficientSymmetricPart coefficientSymmetricPart_apply
  coefficientSymmetricPart_eq_self_of_isSymm)
open scoped ContDiff Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### 1. Local Holomorphic Logarithm Lifting and Global $C^\infty$ Smoothness -/

section SmoothnessAndFirstDerivative

variable {n : ℕ}

private def complexSymDet (M : Matrix (Fin n) (Fin n) ℝ) : ℂ :=
  ((1 : Matrix (Fin n) (Fin n) ℂ) +
    Complex.I • (coefficientSymmetricPart M).map Complex.ofReal).det

private lemma complexSymDet_apply_entry (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) +
      Complex.I • (coefficientSymmetricPart M).map Complex.ofReal) i j =
      (if i = j then (1 : ℂ) else 0) +
        Complex.I * (((M i j + M j i) / 2 : ℝ) : ℂ) := by
  by_cases hij : i = j <;> simp [hij]

private lemma contDiff_matrixEntry (a b : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M a b) := by
  fun_prop

private lemma contDiff_complexSymDet :
    ContDiff ℝ (⊤ : ℕ∞) (complexSymDet (n := n)) := by
  have heq : complexSymDet (n := n) = fun M : Matrix (Fin n) (Fin n) ℝ ↦
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n,
        ((if σ i = i then (1 : ℂ) else 0) +
          Complex.I * (((M (σ i) i + M i (σ i)) / 2 : ℝ) : ℂ)) := by
    ext M
    rw [complexSymDet, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ congr_arg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
    exact complexSymDet_apply_entry M (σ i) i
  rw [heq]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  refine contDiff_const.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_))
  exact ((contDiff_matrixEntry (σ i) i).add (contDiff_matrixEntry i (σ i))).div_const 2

private lemma complexSymDet_polar (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ R : ℝ, 0 < R ∧
      complexSymDet M = (R : ℂ) * Complex.exp (Complex.I * (lagrangianPhase M : ℂ)) := by
  set hS := isHermitian_coefficientSymmetricPart M
  refine ⟨∏ i : Fin n, Real.sqrt (1 + hS.eigenvalues i ^ 2),
    Finset.prod_pos fun _ _ ↦ Real.sqrt_pos.mpr (by positivity), ?_⟩
  rw [complexSymDet, det_one_add_I_smul_eq_norm_mul_exp hS,
    lagrangianPhase_coefficientSymmetricPart]

private lemma complexSymDet_ne_zero (M : Matrix (Fin n) (Fin n) ℝ) :
    complexSymDet M ≠ 0 :=
  det_one_add_I_smul_ne_zero (isHermitian_coefficientSymmetricPart M)

private lemma eq_const_of_exp_I_sub_eq_one {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {φ ψ : X → ℝ} (hφ : ContinuousOn φ s) (hψ : ContinuousOn ψ s)
    (hexp : ∀ x ∈ s, Complex.exp (Complex.I * ((φ x - ψ x : ℝ) : ℂ)) = 1)
    {x₀ x : X} (hx₀ : x₀ ∈ s) (hx : x ∈ s) (h₀ : φ x₀ = ψ x₀) :
    φ x = ψ x := by
  have hint : ∀ y ∈ s, ∃ k : ℤ, φ y - ψ y = (k : ℝ) * (2 * Real.pi) := fun y hy ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hexp y hy)
    refine ⟨k, ?_⟩
    have him := congr_arg Complex.im hk
    simp only [Complex.I_mul_im, Complex.ofReal_re] at him
    have hrhs : ((k : ℂ) * (2 * ↑Real.pi * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
      have : (k : ℂ) * (2 * ↑Real.pi * Complex.I) =
          Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.I_mul_im, Complex.ofReal_re]
    exact him.trans hrhs
  have hdisc : IsDiscrete (Set.range (fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi))) := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨Metric.ball ((k : ℝ) * (2 * Real.pi)) Real.pi, Metric.isOpen_ball, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, ⟨m, rfl⟩⟩
      by_contra hne
      have hkm : m ≠ k := fun h ↦ hne (by simp [h])
      have hone : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| := by
        have : (1 : ℤ) ≤ |m - k| := Int.one_le_abs (sub_ne_zero.mpr hkm)
        exact_mod_cast this
      rw [Metric.mem_ball, Real.dist_eq, ← sub_mul, abs_mul,
        abs_of_pos (mul_pos two_pos Real.pi_pos)] at hz
      nlinarith [Real.pi_pos]
    · rintro rfl
      exact ⟨Metric.mem_ball_self Real.pi_pos, ⟨k, rfl⟩⟩
  have hmaps : MapsTo (fun y ↦ φ y - ψ y) s (Set.range (fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi))) :=
    fun y hy ↦ by obtain ⟨k, hk⟩ := hint y hy; exact ⟨k, hk.symm⟩
  have hconst : φ x - ψ x = φ x₀ - ψ x₀ :=
    hs.constant_of_mapsTo hdisc (hφ.sub hψ) hmaps hx hx₀
  linarith [h₀]

/-- **Global $C^\infty$ smoothness of `lagrangianPhase`**: the Lagrangian phase operator is
infinitely Fréchet differentiable everywhere on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem contDiff_lagrangianPhase :
    ContDiff ℝ (⊤ : ℕ∞) (lagrangianPhase : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro M₀
  set z₀ : ℂ := complexSymDet M₀
  have hz₀_ne : z₀ ≠ 0 := complexSymDet_ne_zero M₀
  let w : Matrix (Fin n) (Fin n) ℝ → ℂ := fun M ↦ complexSymDet M / z₀
  have hw₀ : w M₀ = 1 := div_self hz₀_ne
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_complexSymDet.div_const z₀
  have hw_mem : w M₀ ∈ Complex.slitPlane := by
    rw [hw₀, Complex.mem_slitPlane_iff]; exact Or.inl zero_lt_one
  let localPhase : Matrix (Fin n) (Fin n) ℝ → ℝ :=
    fun M ↦ lagrangianPhase M₀ + (Complex.log (w M)).im
  have hlog_cd : ContDiffAt ℝ (⊤ : ℕ∞) localPhase M₀ := by
    have hclog : ContDiffAt ℝ (⊤ : ℕ∞) Complex.log (w M₀) :=
      ((analyticAt_clog hw_mem).restrictScalars (𝕜 := ℝ)).contDiffAt
    exact contDiffAt_const.add
      (Complex.imCLM.contDiff.contDiffAt.comp M₀ (hclog.comp M₀ hw_cd.contDiffAt))
  have hnhds : w ⁻¹' Complex.slitPlane ∈ 𝓝 M₀ :=
    hw_cd.continuous.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hw_mem)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨R₀, hR₀_pos, hz₀_pol⟩ := complexSymDet_polar M₀
  have hexp_eq : ∀ M ∈ Metric.ball M₀ r,
      Complex.exp (Complex.I * ((localPhase M - lagrangianPhase M : ℝ) : ℂ)) = 1 := fun M hM ↦ by
    obtain ⟨RM, hRM_pos, hzM_pol⟩ := complexSymDet_polar M
    have hwM_slit : w M ∈ Complex.slitPlane := hr_ball hM
    have hwM_pol : w M = ((RM / R₀ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((lagrangianPhase M - lagrangianPhase M₀ : ℝ) : ℂ)) := by
      dsimp only [w, z₀]
      rw [hzM_pol, hz₀_pol]
      have hexp_split : Complex.exp (Complex.I * (lagrangianPhase M : ℂ)) =
          Complex.exp (Complex.I * (lagrangianPhase M₀ : ℂ)) *
            Complex.exp (Complex.I * ((lagrangianPhase M - lagrangianPhase M₀ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp_split]
      have hR₀C : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀_pos.ne'
      have hexp₀ : Complex.exp (Complex.I * (lagrangianPhase M₀ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      push_cast
      field_simp [hR₀C, hexp₀]
    have hnorm_wM : ‖w M‖ = RM / R₀ := by
      rw [hwM_pol, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hRM_pos hR₀_pos).le,
        mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hlog_exp : Complex.exp (Complex.log (w M)) = w M :=
      Complex.exp_log (Complex.slitPlane_ne_zero hwM_slit)
    have hdecomp : w M = ((RM / R₀ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Complex.log (w M)).im : ℂ)) := by
      conv_lhs => rw [← hlog_exp, ← Complex.re_add_im (Complex.log (w M)), Complex.exp_add]
      rw [Complex.log_re, hnorm_wM, ← Complex.ofReal_exp, Real.exp_log (div_pos hRM_pos hR₀_pos),
        mul_comm _ Complex.I]
    have hratio_ne : ((RM / R₀ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos hRM_pos hR₀_pos).ne'
    have hexp_im : Complex.exp (Complex.I * ((Complex.log (w M)).im : ℂ)) =
        Complex.exp (Complex.I * ((lagrangianPhase M - lagrangianPhase M₀ : ℝ) : ℂ)) :=
      mul_left_cancel₀ hratio_ne (hdecomp.symm.trans hwM_pol)
    calc Complex.exp (Complex.I * ((localPhase M - lagrangianPhase M : ℝ) : ℂ))
        = Complex.exp (Complex.I * ((Complex.log (w M)).im : ℂ)) *
            Complex.exp (-Complex.I * ((lagrangianPhase M - lagrangianPhase M₀ : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; dsimp only [localPhase]; push_cast; ring
      _ = Complex.exp (Complex.I * ((lagrangianPhase M - lagrangianPhase M₀ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((lagrangianPhase M - lagrangianPhase M₀ : ℝ) : ℂ)) := by
          rw [hexp_im]
      _ = 1 := by
          rw [← Complex.exp_add]
          have : Complex.I * ((lagrangianPhase M - lagrangianPhase M₀ : ℝ) : ℂ) +
              -Complex.I * ((lagrangianPhase M - lagrangianPhase M₀ : ℝ) : ℂ) = 0 := by ring
          rw [this, Complex.exp_zero]
  have hlocal_cont : ContinuousOn localPhase (Metric.ball M₀ r) := by
    refine continuousOn_const.add (Complex.continuous_im.comp_continuousOn ?_)
    intro M hM
    exact ((analyticAt_clog (hr_ball hM)).continuousAt.comp
      hw_cd.continuous.continuousAt).continuousWithinAt
  have hev : localPhase =ᶠ[𝓝 M₀] lagrangianPhase := by
    filter_upwards [Metric.ball_mem_nhds M₀ hr_pos] with M hM
    exact eq_const_of_exp_I_sub_eq_one (convex_ball M₀ r).isPreconnected hlocal_cont
      continuous_lagrangianPhase.continuousOn hexp_eq (Metric.mem_ball_self hr_pos) hM
      (by simp [localPhase, hw₀])
  exact hlog_cd.congr_of_eventuallyEq hev.symm

/-- Differentiability of `lagrangianPhase` at every matrix `M`. -/
theorem differentiable_lagrangianPhase :
    Differentiable ℝ (lagrangianPhase : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
  contDiff_lagrangianPhase.differentiable (by simp)

/-! ### 2. First and Second Fréchet Derivatives at Diagonal and Symmetric Matrices -/

private lemma poly_det_one_add_smul_eval (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • A).det =
      ((1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) +
        (Polynomial.X : Polynomial ℂ) • A.map Polynomial.C).det.eval (t : ℂ) := by
  have hmap := RingHom.map_det (Polynomial.evalRingHom (t : ℂ))
    ((1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) +
      (Polynomial.X : Polynomial ℂ) • A.map Polynomial.C)
  rw [Polynomial.coe_evalRingHom] at hmap
  rw [hmap]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]; ring

private lemma derivative_eval_zero_eq_coeff_one (P : Polynomial ℂ) :
    P.derivative.eval 0 = P.coeff 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp

private lemma second_derivative_eval_zero_eq_two_mul_coeff_two (P : Polynomial ℂ) :
    P.derivative.derivative.eval 0 = 2 * P.coeff 2 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
    Polynomial.coeff_derivative]
  norm_num
  ring

private lemma hasDerivAt_det_one_add_smul_zero (A : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ ↦ ((1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • A).det) A.trace 0 := by
  let P : Polynomial ℂ :=
    ((1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) +
      (Polynomial.X : Polynomial ℂ) • A.map Polynomial.C).det
  have hfun : (fun t : ℝ ↦ ((1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • A).det) =
      fun t : ℝ ↦ P.eval (t : ℂ) := funext (poly_det_one_add_smul_eval A)
  rw [hfun]
  have hdC : HasDerivAt (fun z : ℂ ↦ P.eval z) (P.derivative.eval 0) (0 : ℂ) := P.hasDerivAt 0
  have hdR := hdC.comp_ofReal
  have hp1 : P.derivative.eval 0 = A.trace := by
    rw [derivative_eval_zero_eq_coeff_one]
    exact Matrix.coeff_det_one_add_X_smul_one A
  rwa [hp1] at hdR

private lemma deriv_second_det_one_add_smul_zero (A : Matrix (Fin n) (Fin n) ℂ) :
    deriv (deriv (fun t : ℝ ↦ ((1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • A).det)) 0 =
      2 * ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        (A.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det := by
  let P : Polynomial ℂ :=
    ((1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) +
      (Polynomial.X : Polynomial ℂ) • A.map Polynomial.C).det
  have hfun : (fun t : ℝ ↦ ((1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • A).det) =
      fun t : ℝ ↦ P.eval (t : ℂ) := funext (poly_det_one_add_smul_eval A)
  have hd1 : ∀ t : ℝ, deriv (fun s : ℝ ↦ P.eval (s : ℂ)) t = P.derivative.eval (t : ℂ) :=
    fun t ↦ ((P.hasDerivAt (t : ℂ)).comp_ofReal).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ P.derivative.eval (t : ℂ))
      (P.derivative.derivative.eval 0) 0 := (P.derivative.hasDerivAt (0 : ℂ)).comp_ofReal
  rw [hfun, funext hd1, hd2.deriv, second_derivative_eval_zero_eq_two_mul_coeff_two]
  congr 1
  exact Matrix.coeff_det_one_add_X_smul_eq_sum_minors A 2

private lemma sum_powersetCard_two_det_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    2 * (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        (A.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det) =
      A.trace ^ 2 - (A * A).trace := by
  have hcard2 : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
      2 * (A.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det =
        ∑ i ∈ s, ∑ j ∈ s, (A i i * A j j - A i j * A j i) := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
    let f : Fin 2 → {x // x ∈ ({a, b} : Finset (Fin n))} :=
      ![⟨a, Finset.mem_insert_self a {b}⟩, ⟨b, by simp⟩]
    have hf_inj : Function.Injective f := by
      intro p q hpq
      fin_cases p <;> fin_cases q
      · rfl
      · exact absurd (congr_arg Subtype.val hpq) hab
      · exact absurd (congr_arg Subtype.val hpq) hab.symm
      · rfl
    have hf_surj : Function.Surjective f := by
      rintro ⟨x, hx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    let e : ({x // x ∈ ({a, b} : Finset (Fin n))} ≃ Fin 2) :=
      (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm
    have he0 : (e.symm 0 : Fin n) = a := rfl
    have he1 : (e.symm 1 : Fin n) = b := rfl
    rw [← Matrix.det_reindex_self e (A.submatrix Subtype.val Subtype.val), Matrix.det_fin_two,
      Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, he0, he1]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hcard2]
  have hpair_sum : ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
      ∑ i ∈ s, ∑ j ∈ s, (A i i * A j j - A i j * A j i) =
      ∑ i : Fin n, ∑ j : Fin n, (A i i * A j j - A i j * A j i) := by
    symm
    calc ∑ i : Fin n, ∑ j : Fin n, (A i i * A j j - A i j * A j i)
        = ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
            (A p.1 p.1 * A p.2 p.2 - A p.1 p.2 * A p.2 p.1) := by
          rw [← Finset.sum_product']
          refine (Finset.sum_subset (fun p _ ↦ ?_) fun p _ hp ↦ ?_).symm
          · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
          · rw [Finset.mem_offDiag] at hp
            rcases p with ⟨i, j⟩
            by_cases hij : i = j
            · subst hij; dsimp; ring
            · exact absurd ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩ hp
      _ = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag with ({p.1, p.2} : Finset (Fin n)) = s,
              (A p.1 p.1 * A p.2 p.2 - A p.1 p.2 * A p.2 p.1) := by
          refine (Finset.sum_fiberwise_of_maps_to (fun p hp ↦ ?_) _).symm
          rw [Finset.mem_offDiag] at hp
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair hp.2.2⟩
      _ = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            ∑ i ∈ s, ∑ j ∈ s, (A i i * A j j - A i j * A j i) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [Finset.mem_powersetCard] at hs
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
          have hfilt : ((Finset.univ : Finset (Fin n)).offDiag.filter
              fun p ↦ ({p.1, p.2} : Finset (Fin n)) = {a, b}) = {(a, b), (b, a)} := by
            ext ⟨x, y⟩
            simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨hxy, hset⟩
              have hx : x ∈ ({a, b} : Finset (Fin n)) := hset ▸ by simp
              have hy : y ∈ ({a, b} : Finset (Fin n)) := hset ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact absurd rfl hxy
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact absurd rfl hxy
            · rintro (⟨hxa, hyb⟩ | ⟨hxb, hya⟩)
              · subst hxa; subst hyb; exact ⟨hab, rfl⟩
              · subst hxb; subst hya; exact ⟨hab.symm, Finset.pair_comm _ _⟩
          rw [hfilt, Finset.sum_pair (fun h ↦ hab (Prod.mk.inj h).1),
            Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab]
          dsimp
          ring
  rw [hpair_sum]
  simp only [Finset.sum_sub_distrib, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  congr 1
  rw [pow_two, Finset.sum_mul_sum]

private lemma complexSymDet_diagonal_add_smul (lam : Fin n → ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (t : ℝ) :
    complexSymDet (Matrix.diagonal lam + t • H) / complexSymDet (Matrix.diagonal lam) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) •
        (Matrix.diagonal (fun i ↦ Complex.I / (1 + Complex.I * (lam i : ℂ))) *
          H.map Complex.ofReal)).det := by
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i ↦ 1 + Complex.I * (lam i : ℂ))
  let Dinv : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i ↦ (1 + Complex.I * (lam i : ℂ))⁻¹)
  have hdiag_ne : ∀ i : Fin n, (1 + Complex.I * (lam i : ℂ)) ≠ 0 := fun i h ↦ by
    have hre := congr_arg Complex.re h
    simp at hre
  have hDinv_mul : Dinv * D = 1 := by
    dsimp only [D, Dinv]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (hdiag_ne i)]
    · simp [hij]
  have hDinv_det : Dinv.det = (D.det)⁻¹ := by
    have := congr_arg Matrix.det hDinv_mul
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact eq_inv_of_mul_eq_one_left this
  have hsym_diag : coefficientSymmetricPart (Matrix.diagonal lam) = Matrix.diagonal lam :=
    coefficientSymmetricPart_eq_self_of_isSymm (Matrix.isSymm_diagonal lam)
  have hsym_add : coefficientSymmetricPart (Matrix.diagonal lam + t • H) =
      Matrix.diagonal lam + t • H :=
    coefficientSymmetricPart_eq_self_of_isSymm ((Matrix.isSymm_diagonal lam).add (hH.smul t))
  have hc0 : complexSymDet (Matrix.diagonal lam) = D.det := by
    rw [complexSymDet, hsym_diag]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [D, hij]
  have hct : complexSymDet (Matrix.diagonal lam + t • H) =
      (D + (t : ℂ) • (Complex.I • H.map Complex.ofReal)).det := by
    rw [complexSymDet, hsym_add]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    · simp only [D, Matrix.add_apply, Matrix.one_apply_ne hij, Matrix.smul_apply,
        Matrix.map_apply, Matrix.diagonal_apply_ne _ hij, smul_eq_mul]
      push_cast
      ring
  rw [hc0, hct, div_eq_inv_mul, ← hDinv_det, ← Matrix.det_mul, Matrix.mul_add, hDinv_mul]
  congr 2
  ext i j
  simp only [Dinv, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.map_apply, smul_eq_mul]
  ring

/-- **First directional derivative of `lagrangianPhase` at `Matrix.diagonal lam`**:
for any real `n × n` matrix `H`,
`HasDerivAt (fun t ↦ lagrangianPhase (Matrix.diagonal lam + t • H))
  (∑ i, H i i / (1 + lam i ^ 2)) 0`. -/
theorem hasDerivAt_lagrangianPhase_diagonal (lam : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ lagrangianPhase (Matrix.diagonal lam + t • H))
      (∑ i : Fin n, H i i / (1 + lam i ^ 2)) 0 := by
  set Hs : Matrix (Fin n) (Fin n) ℝ := coefficientSymmetricPart H
  have hHs_sym : Hs.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (isHermitian_coefficientSymmetricPart H)
  have hHs_diag : ∀ i : Fin n, Hs i i = H i i := fun i ↦ by
    simp [Hs, coefficientSymmetricPart_apply]
  have hline_eq : (fun t : ℝ ↦ lagrangianPhase (Matrix.diagonal lam + t • H)) =
      fun t : ℝ ↦ lagrangianPhase (Matrix.diagonal lam + t • Hs) := by
    ext t
    rw [← lagrangianPhase_coefficientSymmetricPart (Matrix.diagonal lam + t • H),
      ← lagrangianPhase_coefficientSymmetricPart (Matrix.diagonal lam + t • Hs)]
    congr 1
    ext i j
    simp only [Hs, coefficientSymmetricPart_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij]; ring
  rw [hline_eq]
  let A : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i ↦ Complex.I / (1 + Complex.I * (lam i : ℂ))) * Hs.map Complex.ofReal
  let g : ℝ → ℂ := fun t ↦ ((1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • A).det
  have hg0 : g 0 = 1 := by simp [g]
  have hg_mem : g 0 ∈ Complex.slitPlane := by
    rw [hg0, Complex.mem_slitPlane_iff]; exact Or.inl zero_lt_one
  have hg_deriv : HasDerivAt g A.trace 0 := hasDerivAt_det_one_add_smul_zero A
  have hlog_g : HasDerivAt (fun t : ℝ ↦ Complex.log (g t)) A.trace 0 := by
    simpa [hg0] using hg_deriv.clog_real hg_mem
  have him_deriv : HasDerivAt (fun t : ℝ ↦ (Complex.log (g t)).im) A.trace.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hlog_g
  have hnhds : g ⁻¹' Complex.slitPlane ∈ 𝓝 (0 : ℝ) :=
    hg_deriv.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hg_mem)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨R₀, hR₀_pos, hz₀_pol⟩ := complexSymDet_polar (Matrix.diagonal lam)
  let loc : ℝ → ℝ := fun t ↦ lagrangianPhase (Matrix.diagonal lam) + (Complex.log (g t)).im
  have hexp_eq : ∀ t ∈ Metric.ball (0 : ℝ) r,
      Complex.exp
          (Complex.I * ((loc t - lagrangianPhase (Matrix.diagonal lam + t • Hs) : ℝ) : ℂ)) =
        1 := fun t ht ↦ by
    obtain ⟨Rt, hRt_pos, hzt_pol⟩ := complexSymDet_polar (Matrix.diagonal lam + t • Hs)
    have hgt_slit : g t ∈ Complex.slitPlane := hr_ball ht
    have hgt_eq : g t =
        complexSymDet (Matrix.diagonal lam + t • Hs) / complexSymDet (Matrix.diagonal lam) :=
      (complexSymDet_diagonal_add_smul lam hHs_sym t).symm
    have hgt_pol : g t = ((Rt / R₀ : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((lagrangianPhase (Matrix.diagonal lam + t • Hs) -
            lagrangianPhase (Matrix.diagonal lam) : ℝ) : ℂ)) := by
      rw [hgt_eq, hzt_pol, hz₀_pol]
      have hexp_split :
          Complex.exp (Complex.I * (lagrangianPhase (Matrix.diagonal lam + t • Hs) : ℂ)) =
            Complex.exp (Complex.I * (lagrangianPhase (Matrix.diagonal lam) : ℂ)) *
              Complex.exp (Complex.I *
                ((lagrangianPhase (Matrix.diagonal lam + t • Hs) -
                  lagrangianPhase (Matrix.diagonal lam) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp_split]
      have hR₀C : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀_pos.ne'
      have hexp₀ : Complex.exp (Complex.I * (lagrangianPhase (Matrix.diagonal lam) : ℂ)) ≠ 0 :=
        Complex.exp_ne_zero _
      push_cast
      field_simp [hR₀C, hexp₀]
    have hnorm_gt : ‖g t‖ = Rt / R₀ := by
      rw [hgt_pol, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hRt_pos hR₀_pos).le,
        mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hlog_exp : Complex.exp (Complex.log (g t)) = g t :=
      Complex.exp_log (Complex.slitPlane_ne_zero hgt_slit)
    have hdecomp : g t = ((Rt / R₀ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Complex.log (g t)).im : ℂ)) := by
      conv_lhs => rw [← hlog_exp, ← Complex.re_add_im (Complex.log (g t)), Complex.exp_add]
      rw [Complex.log_re, hnorm_gt, ← Complex.ofReal_exp, Real.exp_log (div_pos hRt_pos hR₀_pos),
        mul_comm _ Complex.I]
    have hratio_ne : ((Rt / R₀ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos hRt_pos hR₀_pos).ne'
    have hexp_im : Complex.exp (Complex.I * ((Complex.log (g t)).im : ℂ)) =
        Complex.exp (Complex.I *
          ((lagrangianPhase (Matrix.diagonal lam + t • Hs) -
            lagrangianPhase (Matrix.diagonal lam) : ℝ) : ℂ)) :=
      mul_left_cancel₀ hratio_ne (hdecomp.symm.trans hgt_pol)
    calc Complex.exp (Complex.I *
            ((loc t - lagrangianPhase (Matrix.diagonal lam + t • Hs) : ℝ) : ℂ))
        = Complex.exp (Complex.I * ((Complex.log (g t)).im : ℂ)) *
            Complex.exp (-Complex.I *
              ((lagrangianPhase (Matrix.diagonal lam + t • Hs) -
                lagrangianPhase (Matrix.diagonal lam) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; dsimp only [loc]; push_cast; ring
      _ = Complex.exp (Complex.I *
              ((lagrangianPhase (Matrix.diagonal lam + t • Hs) -
                lagrangianPhase (Matrix.diagonal lam) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I *
              ((lagrangianPhase (Matrix.diagonal lam + t • Hs) -
                lagrangianPhase (Matrix.diagonal lam) : ℝ) : ℂ)) := by
          rw [hexp_im]
      _ = 1 := by
          rw [← Complex.exp_add]
          have : Complex.I *
              ((lagrangianPhase (Matrix.diagonal lam + t • Hs) -
                lagrangianPhase (Matrix.diagonal lam) : ℝ) : ℂ) +
              -Complex.I *
              ((lagrangianPhase (Matrix.diagonal lam + t • Hs) -
                lagrangianPhase (Matrix.diagonal lam) : ℝ) : ℂ) = 0 := by ring
          rw [this, Complex.exp_zero]
  have hg_cont : Continuous g := by
    have hpoly : g = fun t : ℝ ↦
        (((1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) +
          (Polynomial.X : Polynomial ℂ) • A.map Polynomial.C).det).eval (t : ℂ) :=
      funext (poly_det_one_add_smul_eval A)
    rw [hpoly]
    exact (((1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) +
      (Polynomial.X : Polynomial ℂ) • A.map Polynomial.C).det.continuous).comp
        Complex.continuous_ofReal
  have hloc_cont : ContinuousOn loc (Metric.ball (0 : ℝ) r) := by
    refine continuousOn_const.add (Complex.continuous_im.comp_continuousOn ?_)
    intro t ht
    exact ((analyticAt_clog (hr_ball ht)).continuousAt.comp hg_cont.continuousAt).continuousWithinAt
  have hphase_cont : ContinuousOn (fun t : ℝ ↦ lagrangianPhase (Matrix.diagonal lam + t • Hs))
      (Metric.ball (0 : ℝ) r) :=
    (continuous_lagrangianPhase.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  have hev : loc =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ lagrangianPhase (Matrix.diagonal lam + t • Hs) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with t ht
    exact eq_const_of_exp_I_sub_eq_one (convex_ball (0 : ℝ) r).isPreconnected hloc_cont hphase_cont
      hexp_eq (Metric.mem_ball_self hr_pos) ht (by simp [loc, hg0])
  have htrace_im : A.trace.im = ∑ i : Fin n, H i i / (1 + lam i ^ 2) := by
    dsimp only [A]
    rw [Matrix.trace, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.map_apply, hHs_diag i]
    have hcalc : Complex.I / (1 + Complex.I * (lam i : ℂ)) * (H i i : ℂ) =
        (((lam i * H i i / (1 + lam i ^ 2) : ℝ)) : ℂ) +
          Complex.I * ((H i i / (1 + lam i ^ 2) : ℝ) : ℂ) := by
      have hden_real : (1 + lam i ^ 2 : ℝ) ≠ 0 := by positivity
      have hden_c : ((1 + lam i ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_real
      have h1 : (1 + Complex.I * (lam i : ℂ)) * (1 - Complex.I * (lam i : ℂ)) =
          ((1 + lam i ^ 2 : ℝ) : ℂ) := by
        calc (1 + Complex.I * (lam i : ℂ)) * (1 - Complex.I * (lam i : ℂ))
            = 1 - Complex.I ^ 2 * (lam i : ℂ) ^ 2 := by ring
          _ = ((1 + lam i ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
      have hnz : (1 + Complex.I * (lam i : ℂ)) ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at h1; exact hden_c h1.symm
      rw [div_mul_eq_mul_div, div_eq_iff hnz]
      calc Complex.I * (H i i : ℂ)
          = (Complex.I * (H i i : ℂ) * (1 - Complex.I * (lam i : ℂ))) /
              ((1 + lam i ^ 2 : ℝ) : ℂ) * (1 + Complex.I * (lam i : ℂ)) := by
            rw [div_mul_eq_mul_div, mul_assoc (Complex.I * (H i i : ℂ)), mul_comm (1 - _), h1,
              mul_div_cancel_right₀ _ hden_c]
        _ = ((((lam i * H i i / (1 + lam i ^ 2) : ℝ)) : ℂ) +
              Complex.I * ((H i i / (1 + lam i ^ 2) : ℝ) : ℂ)) *
              (1 + Complex.I * (lam i : ℂ)) := by
            congr 1
            have : Complex.I * (H i i : ℂ) * (1 - Complex.I * (lam i : ℂ)) =
                -Complex.I ^ 2 * (lam i : ℂ) * (H i i : ℂ) + Complex.I * (H i i : ℂ) := by ring
            rw [this, Complex.I_sq]
            push_cast
            ring
    rw [hcalc, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]
  have hloc_deriv : HasDerivAt loc (∑ i : Fin n, H i i / (1 + lam i ^ 2)) 0 := by
    have hadd := (hasDerivAt_const (0 : ℝ) (lagrangianPhase (Matrix.diagonal lam))).add him_deriv
    rw [zero_add, htrace_im] at hadd
    exact hadd
  exact hloc_deriv.congr_of_eventuallyEq hev.symm

/-- Fréchet derivative of `lagrangianPhase` at `Matrix.diagonal lam` applied to `H`. -/
theorem fderiv_lagrangianPhase_diagonal (lam : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ lagrangianPhase (Matrix.diagonal lam) H =
      ∑ i : Fin n, H i i / (1 + lam i ^ 2) := by
  have hline := (hasDerivAt_const (0 : ℝ) (Matrix.diagonal lam)).add
    ((hasDerivAt_id (0 : ℝ)).smul_const H)
  rw [zero_add, one_smul] at hline
  have hbase : HasFDerivAt lagrangianPhase (fderiv ℝ lagrangianPhase (Matrix.diagonal lam))
      (Matrix.diagonal lam + (0 : ℝ) • H) := by
    rw [zero_smul, add_zero]
    exact (differentiable_lagrangianPhase (Matrix.diagonal lam)).hasFDerivAt
  have hcomp := hbase.comp_hasDerivAt 0 hline
  exact hcomp.unique (hasDerivAt_lagrangianPhase_diagonal lam H)

/-- Orthogonal conjugation invariance of `fderiv ℝ lagrangianPhase`:
if `Q * Qᵀ = 1`, then `DF(Q * M * Qᵀ)(Q * H * Qᵀ) = DF(M)(H)`. -/
theorem fderiv_lagrangianPhase_conj_orthogonal {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) (M H : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ lagrangianPhase (Q * M * Qᵀ) (Q * H * Qᵀ) =
      fderiv ℝ lagrangianPhase M H := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ Q * A * Qᵀ
        map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c A ↦ by rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
  have hcomp_eq : (fun A ↦ lagrangianPhase (L A)) = lagrangianPhase := by
    ext A; exact lagrangianPhase_conj_orthogonal A Q hQ
  have hd : HasFDerivAt (fun A ↦ lagrangianPhase (L A))
      ((fderiv ℝ lagrangianPhase (L M)).comp L) M :=
    (differentiable_lagrangianPhase (L M)).hasFDerivAt.comp M L.hasFDerivAt
  have hfd : (fderiv ℝ lagrangianPhase (L M)).comp L = fderiv ℝ lagrangianPhase M := by
    rw [← hd.fderiv, hcomp_eq]
  simpa [L] using DFunLike.congr_fun hfd H

/-- **Second directional derivative of `lagrangianPhase` at `Matrix.diagonal lam`**:
for any real symmetric `n × n` matrix `H`,
`deriv (deriv (fun t ↦ lagrangianPhase (Matrix.diagonal lam + t • H))) 0 =
  -∑ i, ∑ j, (lam i + lam j) / ((1 + lam i ^ 2) * (1 + lam j ^ 2)) * (H i j) ^ 2`. -/
theorem secondDeriv_lagrangianPhase_diagonal (lam : Fin n → ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) :
    deriv (deriv (fun t : ℝ ↦ lagrangianPhase (Matrix.diagonal lam + t • H))) 0 =
      -∑ i : Fin n, ∑ j : Fin n,
        (lam i + lam j) / ((1 + lam i ^ 2) * (1 + lam j ^ 2)) * (H i j) ^ 2 := by
  let A : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i ↦ Complex.I / (1 + Complex.I * (lam i : ℂ))) * H.map Complex.ofReal
  let g : ℝ → ℂ := fun t ↦ ((1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • A).det
  let P : Polynomial ℂ :=
    ((1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) +
      (Polynomial.X : Polynomial ℂ) • A.map Polynomial.C).det
  have hg_poly : g = fun t : ℝ ↦ P.eval (t : ℂ) := funext (poly_det_one_add_smul_eval A)
  have hg0 : g 0 = 1 := by simp [g]
  have hg_mem : g 0 ∈ Complex.slitPlane := by
    rw [hg0, Complex.mem_slitPlane_iff]; exact Or.inl zero_lt_one
  have hg_cont : Continuous g := by
    rw [hg_poly]; exact P.continuous.comp Complex.continuous_ofReal
  have hnhds : g ⁻¹' Complex.slitPlane ∈ 𝓝 (0 : ℝ) :=
    hg_cont.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hg_mem)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨R₀, hR₀_pos, hz₀_pol⟩ := complexSymDet_polar (Matrix.diagonal lam)
  let loc : ℝ → ℝ := fun t ↦ lagrangianPhase (Matrix.diagonal lam) + (Complex.log (g t)).im
  have hexp_eq : ∀ t ∈ Metric.ball (0 : ℝ) r,
      Complex.exp
          (Complex.I * ((loc t - lagrangianPhase (Matrix.diagonal lam + t • H) : ℝ) : ℂ)) =
        1 := fun t ht ↦ by
    obtain ⟨Rt, hRt_pos, hzt_pol⟩ := complexSymDet_polar (Matrix.diagonal lam + t • H)
    have hgt_slit : g t ∈ Complex.slitPlane := hr_ball ht
    have hgt_eq : g t =
        complexSymDet (Matrix.diagonal lam + t • H) / complexSymDet (Matrix.diagonal lam) :=
      (complexSymDet_diagonal_add_smul lam hH t).symm
    have hgt_pol : g t = ((Rt / R₀ : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((lagrangianPhase (Matrix.diagonal lam + t • H) -
            lagrangianPhase (Matrix.diagonal lam) : ℝ) : ℂ)) := by
      rw [hgt_eq, hzt_pol, hz₀_pol]
      have hexp_split :
          Complex.exp (Complex.I * (lagrangianPhase (Matrix.diagonal lam + t • H) : ℂ)) =
            Complex.exp (Complex.I * (lagrangianPhase (Matrix.diagonal lam) : ℂ)) *
              Complex.exp (Complex.I *
                ((lagrangianPhase (Matrix.diagonal lam + t • H) -
                  lagrangianPhase (Matrix.diagonal lam) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp_split]
      have hR₀C : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀_pos.ne'
      have hexp₀ : Complex.exp (Complex.I * (lagrangianPhase (Matrix.diagonal lam) : ℂ)) ≠ 0 :=
        Complex.exp_ne_zero _
      push_cast
      field_simp [hR₀C, hexp₀]
    have hnorm_gt : ‖g t‖ = Rt / R₀ := by
      rw [hgt_pol, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hRt_pos hR₀_pos).le,
        mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hlog_exp : Complex.exp (Complex.log (g t)) = g t :=
      Complex.exp_log (Complex.slitPlane_ne_zero hgt_slit)
    have hdecomp : g t = ((Rt / R₀ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Complex.log (g t)).im : ℂ)) := by
      conv_lhs => rw [← hlog_exp, ← Complex.re_add_im (Complex.log (g t)), Complex.exp_add]
      rw [Complex.log_re, hnorm_gt, ← Complex.ofReal_exp, Real.exp_log (div_pos hRt_pos hR₀_pos),
        mul_comm _ Complex.I]
    have hratio_ne : ((Rt / R₀ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos hRt_pos hR₀_pos).ne'
    have hexp_im : Complex.exp (Complex.I * ((Complex.log (g t)).im : ℂ)) =
        Complex.exp (Complex.I *
          ((lagrangianPhase (Matrix.diagonal lam + t • H) -
            lagrangianPhase (Matrix.diagonal lam) : ℝ) : ℂ)) :=
      mul_left_cancel₀ hratio_ne (hdecomp.symm.trans hgt_pol)
    calc Complex.exp (Complex.I *
            ((loc t - lagrangianPhase (Matrix.diagonal lam + t • H) : ℝ) : ℂ))
        = Complex.exp (Complex.I * ((Complex.log (g t)).im : ℂ)) *
            Complex.exp (-Complex.I *
              ((lagrangianPhase (Matrix.diagonal lam + t • H) -
                lagrangianPhase (Matrix.diagonal lam) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; dsimp only [loc]; push_cast; ring
      _ = Complex.exp (Complex.I *
              ((lagrangianPhase (Matrix.diagonal lam + t • H) -
                lagrangianPhase (Matrix.diagonal lam) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I *
              ((lagrangianPhase (Matrix.diagonal lam + t • H) -
                lagrangianPhase (Matrix.diagonal lam) : ℝ) : ℂ)) := by
          rw [hexp_im]
      _ = 1 := by
          rw [← Complex.exp_add]
          have : Complex.I *
              ((lagrangianPhase (Matrix.diagonal lam + t • H) -
                lagrangianPhase (Matrix.diagonal lam) : ℝ) : ℂ) +
              -Complex.I *
              ((lagrangianPhase (Matrix.diagonal lam + t • H) -
                lagrangianPhase (Matrix.diagonal lam) : ℝ) : ℂ) = 0 := by ring
          rw [this, Complex.exp_zero]
  have hloc_cont : ContinuousOn loc (Metric.ball (0 : ℝ) r) := by
    refine continuousOn_const.add (Complex.continuous_im.comp_continuousOn ?_)
    intro t ht
    exact ((analyticAt_clog (hr_ball ht)).continuousAt.comp hg_cont.continuousAt).continuousWithinAt
  have hphase_cont : ContinuousOn (fun t : ℝ ↦ lagrangianPhase (Matrix.diagonal lam + t • H))
      (Metric.ball (0 : ℝ) r) :=
    (continuous_lagrangianPhase.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  have hev : loc =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ lagrangianPhase (Matrix.diagonal lam + t • H) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with t ht
    exact eq_const_of_exp_I_sub_eq_one (convex_ball (0 : ℝ) r).isPreconnected hloc_cont hphase_cont
      hexp_eq (Metric.mem_ball_self hr_pos) ht (by simp [loc, hg0])
  have hg_d1 : ∀ t : ℝ, HasDerivAt g (P.derivative.eval (t : ℂ)) t :=
    fun t ↦ by rw [hg_poly]; exact (P.hasDerivAt (t : ℂ)).comp_ofReal
  have hloc_d1 : ∀ t ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt loc ((P.derivative.eval (t : ℂ) / g t).im) t := fun t ht ↦ by
    have hlog_t : HasDerivAt (fun s : ℝ ↦ Complex.log (g s)) (P.derivative.eval (t : ℂ) / g t) t :=
      (hg_d1 t).clog_real (hr_ball ht)
    have him_t : HasDerivAt (fun s : ℝ ↦ (Complex.log (g s)).im)
        ((P.derivative.eval (t : ℂ) / g t).im) t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog_t
    have hadd := (hasDerivAt_const t (lagrangianPhase (Matrix.diagonal lam))).add him_t
    rwa [zero_add] at hadd
  have hderiv_ev : deriv loc =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ (P.derivative.eval (t : ℂ) / g t).im := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with t ht
    exact (hloc_d1 t ht).deriv
  have hquot_d : HasDerivAt (fun t : ℝ ↦ P.derivative.eval (t : ℂ) / g t)
      (P.derivative.derivative.eval 0 - (P.derivative.eval 0) ^ 2) 0 := by
    have hd_num : HasDerivAt (fun t : ℝ ↦ P.derivative.eval (t : ℂ))
        (P.derivative.derivative.eval 0) 0 := (P.derivative.hasDerivAt (0 : ℂ)).comp_ofReal
    have hd_den : HasDerivAt g (P.derivative.eval 0) 0 := hg_d1 0
    have hdiv := HasDerivAt.div hd_num hd_den (by rw [hg0]; exact one_ne_zero)
    have hval : (P.derivative.derivative.eval 0 * g 0 -
        P.derivative.eval ((0 : ℝ) : ℂ) * P.derivative.eval 0) / g 0 ^ 2 =
        P.derivative.derivative.eval 0 - (P.derivative.eval 0) ^ 2 := by
      rw [hg0, Complex.ofReal_zero]; ring
    rwa [hval] at hdiv
  have him_quot_d : HasDerivAt (fun t : ℝ ↦ (P.derivative.eval (t : ℂ) / g t).im)
      ((P.derivative.derivative.eval 0 - (P.derivative.eval 0) ^ 2).im) 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hquot_d
  have hd2_loc : deriv (deriv loc) 0 =
      (P.derivative.derivative.eval 0 - (P.derivative.eval 0) ^ 2).im := by
    rw [hderiv_ev.deriv_eq, him_quot_d.deriv]
  have hd2_eq : deriv (deriv (fun t : ℝ ↦ lagrangianPhase (Matrix.diagonal lam + t • H))) 0 =
      deriv (deriv loc) 0 := by
    have h1 : deriv (fun t : ℝ ↦ lagrangianPhase (Matrix.diagonal lam + t • H)) =ᶠ[𝓝 (0 : ℝ)]
        deriv loc := hev.symm.deriv
    exact h1.deriv_eq
  rw [hd2_eq, hd2_loc]
  have hp1 : P.derivative.eval 0 = A.trace := by
    rw [derivative_eval_zero_eq_coeff_one]
    exact Matrix.coeff_det_one_add_X_smul_one A
  have hp2 : P.derivative.derivative.eval 0 = A.trace ^ 2 - (A * A).trace := by
    rw [second_derivative_eval_zero_eq_two_mul_coeff_two,
      Matrix.coeff_det_one_add_X_smul_eq_sum_minors A 2]
    exact sum_powersetCard_two_det_eq A
  rw [hp1, hp2]
  have hsub_tr : A.trace ^ 2 - (A * A).trace - A.trace ^ 2 = -(A * A).trace := by ring
  rw [hsub_tr, Complex.neg_im]
  congr 1
  rw [Matrix.trace, Complex.im_sum]
  have hA_entry : ∀ a b : Fin n,
      A a b = (Complex.I / (1 + Complex.I * (lam a : ℂ))) * (H a b : ℂ) := fun a b ↦ by
    simp [A, Matrix.diagonal_mul]
  have hAA_diag : ∀ i : Fin n, (A * A).diag i =
      ∑ j : Fin n, (Complex.I / (1 + Complex.I * (lam i : ℂ))) *
        (Complex.I / (1 + Complex.I * (lam j : ℂ))) * ((H i j ^ 2 : ℝ) : ℂ) := fun i ↦ by
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA_entry i j, hA_entry j i, hH.apply j i]
    push_cast
    ring
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hAA_diag i, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry : (Complex.I / (1 + Complex.I * (lam i : ℂ))) *
      (Complex.I / (1 + Complex.I * (lam j : ℂ))) * ((H i j ^ 2 : ℝ) : ℂ) =
      (((-(1 - lam i * lam j) / ((1 + lam i ^ 2) * (1 + lam j ^ 2)) * H i j ^ 2 : ℝ)) : ℂ) +
        Complex.I *
          (((lam i + lam j) / ((1 + lam i ^ 2) * (1 + lam j ^ 2)) * H i j ^ 2 : ℝ) : ℂ) := by
    have hdi_r : (1 + lam i ^ 2 : ℝ) ≠ 0 := by positivity
    have hdj_r : (1 + lam j ^ 2 : ℝ) ≠ 0 := by positivity
    have hprod_c : (((1 + lam i ^ 2) * (1 + lam j ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero hdi_r hdj_r)
    have hfac : ∀ x : ℝ, (1 + Complex.I * (x : ℂ)) * (1 - Complex.I * (x : ℂ)) =
        ((1 + x ^ 2 : ℝ) : ℂ) := fun x ↦ by
      calc (1 + Complex.I * (x : ℂ)) * (1 - Complex.I * (x : ℂ))
          = 1 - Complex.I ^ 2 * (x : ℂ) ^ 2 := by ring
        _ = ((1 + x ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    have hni : (1 + Complex.I * (lam i : ℂ)) ≠ 0 := fun h0 ↦ by
      have := hfac (lam i); rw [h0, zero_mul] at this
      exact Complex.ofReal_ne_zero.mpr hdi_r this.symm
    have hnj : (1 + Complex.I * (lam j : ℂ)) ≠ 0 := fun h0 ↦ by
      have := hfac (lam j); rw [h0, zero_mul] at this
      exact Complex.ofReal_ne_zero.mpr hdj_r this.symm
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hni hnj)]
    have hId : Complex.I * Complex.I * ((H i j ^ 2 : ℝ) : ℂ) *
        ((1 - Complex.I * (lam i : ℂ)) * (1 - Complex.I * (lam j : ℂ))) =
        ((-(1 - lam i * lam j) * H i j ^ 2 : ℝ) : ℂ) +
          Complex.I * (((lam i + lam j) * H i j ^ 2 : ℝ) : ℂ) := by
      have : Complex.I * Complex.I * ((H i j ^ 2 : ℝ) : ℂ) *
          ((1 - Complex.I * (lam i : ℂ)) * (1 - Complex.I * (lam j : ℂ))) =
          Complex.I ^ 2 * (1 + Complex.I ^ 2 * (lam i : ℂ) * (lam j : ℂ)) *
              ((H i j ^ 2 : ℝ) : ℂ) -
            Complex.I ^ 3 * ((lam i : ℂ) + (lam j : ℂ)) * ((H i j ^ 2 : ℝ) : ℂ) := by ring
      rw [this, show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]
      push_cast
      ring
    calc Complex.I * Complex.I * ((H i j ^ 2 : ℝ) : ℂ)
        = (Complex.I * Complex.I * ((H i j ^ 2 : ℝ) : ℂ) *
            ((1 - Complex.I * (lam i : ℂ)) * (1 - Complex.I * (lam j : ℂ)))) /
            (((1 + lam i ^ 2) * (1 + lam j ^ 2) : ℝ) : ℂ) *
            ((1 + Complex.I * (lam i : ℂ)) * (1 + Complex.I * (lam j : ℂ))) := by
          rw [div_mul_eq_mul_div, mul_assoc (Complex.I * Complex.I * _)]
          have hden_eq : ((1 - Complex.I * (lam i : ℂ)) * (1 - Complex.I * (lam j : ℂ))) *
              ((1 + Complex.I * (lam i : ℂ)) * (1 + Complex.I * (lam j : ℂ))) =
              (((1 + lam i ^ 2) * (1 + lam j ^ 2) : ℝ) : ℂ) := by
            calc ((1 - Complex.I * (lam i : ℂ)) * (1 - Complex.I * (lam j : ℂ))) *
                  ((1 + Complex.I * (lam i : ℂ)) * (1 + Complex.I * (lam j : ℂ)))
                = ((1 + Complex.I * (lam i : ℂ)) * (1 - Complex.I * (lam i : ℂ))) *
                    ((1 + Complex.I * (lam j : ℂ)) * (1 - Complex.I * (lam j : ℂ))) := by ring
              _ = (((1 + lam i ^ 2) * (1 + lam j ^ 2) : ℝ) : ℂ) := by
                rw [hfac (lam i), hfac (lam j)]; push_cast; ring
          rw [hden_eq, mul_div_cancel_right₀ _ hprod_c]
      _ = ((((-(1 - lam i * lam j) / ((1 + lam i ^ 2) * (1 + lam j ^ 2)) * H i j ^ 2 : ℝ)) : ℂ) +
            Complex.I *
              (((lam i + lam j) / ((1 + lam i ^ 2) * (1 + lam j ^ 2)) * H i j ^ 2 : ℝ) : ℂ)) *
            ((1 + Complex.I * (lam i : ℂ)) * (1 + Complex.I * (lam j : ℂ))) := by
          congr 1
          rw [hId]
          push_cast
          ring
  rw [hentry, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]

/-- General spectral formula for the Fréchet derivative `fderiv ℝ lagrangianPhase M H` at any
Hermitian (real symmetric) matrix `M`: with `U = ↑hM.eigenvectorUnitary`,
`DF(M)(H) = ∑ i, (Uᵀ * H * U) i i / (1 + hM.eigenvalues i ^ 2)`. -/
theorem fderiv_lagrangianPhase_isHermitian {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (H : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ lagrangianPhase M H =
      ∑ i : Fin n,
        (((hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ * H *
          (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) i i) /
          (1 + hM.eigenvalues i ^ 2) := by
  let U : Matrix (Fin n) (Fin n) ℝ := ↑hM.eigenvectorUnitary
  have hUU : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.prop
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hM.spectral_theorem
  have hH_conj : H = U * (Uᵀ * H * U) * Uᵀ := by
    calc H = 1 * H * 1 := by simp
      _ = (U * Uᵀ) * H * (U * Uᵀ) := by rw [hUU]
      _ = U * (Uᵀ * H * U) * Uᵀ := by simp [Matrix.mul_assoc]
  conv_lhs => rw [hspec, hH_conj]
  rw [fderiv_lagrangianPhase_conj_orthogonal hUU, fderiv_lagrangianPhase_diagonal]

private lemma differentiableAt_hessianMatrix {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x) :
    DifferentiableAt ℝ (coordHessianMatrix u) x := by
  refine differentiableAt_pi'' fun i ↦ differentiableAt_pi'' fun j ↦ ?_
  have h1 : ContDiffAt ℝ 2 (partialDeriv j u) x :=
    ContDiffAt.partialDeriv hu (m := 2) (by norm_num) j
  have h2 : ContDiffAt ℝ 1 (partialDeriv i (partialDeriv j u)) x :=
    ContDiffAt.partialDeriv h1 (m := 1) (by norm_num) i
  simpa only [coordHessianMatrix_apply] using h2.differentiableAt one_ne_zero

private lemma fderiv_hessianMatrix_apply_entry {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x) (i j : Fin n) :
    fderiv ℝ (coordHessianMatrix u) x v i j =
      fderiv ℝ (partialDeriv i (partialDeriv j u)) x v := by
  have hd : DifferentiableAt ℝ (coordHessianMatrix u) x := differentiableAt_hessianMatrix hu
  have hrow := hasFDerivAt_pi'.1 hd.hasFDerivAt i
  have hentry := hasFDerivAt_pi'.1 hrow j
  have happ := DFunLike.congr_fun hentry.fderiv v
  change fderiv ℝ (fun y ↦ coordHessianMatrix u y i j) x v =
      (ContinuousLinearMap.proj j (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)).comp
        ((ContinuousLinearMap.proj i (R := ℝ)
          (φ := fun _ : Fin n ↦ Fin n → ℝ)).comp (fderiv ℝ (coordHessianMatrix u) x)) v at happ
  have hfun : (fun y ↦ coordHessianMatrix u y i j) = partialDeriv i (partialDeriv j u) :=
    funext fun y ↦ coordHessianMatrix_apply u y i j
  rw [hfun] at happ
  exact happ.symm

/-- **Third-derivative chain rule for `x ↦ lagrangianPhase (coordHessianMatrix u x)`** at a
point `x`
where `coordHessianMatrix u x = Matrix.diagonal lam`: for `u` of class `C³` at `x` and any direction
`v : EuclideanSpace ℝ (Fin n)`,
`fderiv ℝ (fun y ↦ lagrangianPhase (coordHessianMatrix u y)) x v =
  ∑ i, fderiv ℝ (partialDeriv i (partialDeriv i u)) x v / (1 + lam i ^ 2)`. -/
theorem fderiv_lagrangianPhase_hessianMatrix_diagonal {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin n → ℝ}
    (hu : ContDiffAt ℝ 3 u x) (hdiag : coordHessianMatrix u x = Matrix.diagonal lam)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ lagrangianPhase (coordHessianMatrix u y)) x v =
      ∑ i : Fin n,
        fderiv ℝ (partialDeriv i (partialDeriv i u)) x v / (1 + lam i ^ 2) := by
  have hdH : DifferentiableAt ℝ (coordHessianMatrix u) x := differentiableAt_hessianMatrix hu
  have hcomp : HasFDerivAt (fun y ↦ lagrangianPhase (coordHessianMatrix u y))
      ((fderiv ℝ lagrangianPhase (coordHessianMatrix u x)).comp
        (fderiv ℝ (coordHessianMatrix u) x)) x :=
    (differentiable_lagrangianPhase (coordHessianMatrix u x)).hasFDerivAt.comp x hdH.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hdiag, fderiv_lagrangianPhase_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_hessianMatrix_apply_entry hu i i]

/-- General chain rule for `x ↦ lagrangianPhase (coordHessianMatrix u x)` at any `C³` point `x`. -/
theorem fderiv_lagrangianPhase_hessianMatrix_apply {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ lagrangianPhase (coordHessianMatrix u y)) x v =
      fderiv ℝ lagrangianPhase (coordHessianMatrix u x) (fderiv ℝ (coordHessianMatrix u) x v) := by
  have hdH : DifferentiableAt ℝ (coordHessianMatrix u) x := differentiableAt_hessianMatrix hu
  have hcomp : HasFDerivAt (fun y ↦ lagrangianPhase (coordHessianMatrix u y))
      ((fderiv ℝ lagrangianPhase (coordHessianMatrix u x)).comp
        (fderiv ℝ (coordHessianMatrix u) x)) x :=
    (differentiable_lagrangianPhase (coordHessianMatrix u x)).hasFDerivAt.comp x hdH.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]

/-- Orthogonal conjugation invariance of the second directional derivative of `lagrangianPhase`:
for any orthogonal matrix `Q` (`Q * Qᵀ = 1`) and real `n × n` matrices `M, H`,
`deriv (deriv (fun t ↦ lagrangianPhase (Q * M * Qᵀ + t • (Q * H * Qᵀ)))) 0 =
  deriv (deriv (fun t ↦ lagrangianPhase (M + t • H))) 0`. -/
theorem secondDeriv_lagrangianPhase_conj_orthogonal {Q M H : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) :
    deriv (deriv (fun t : ℝ ↦ lagrangianPhase (Q * M * Qᵀ + t • (Q * H * Qᵀ)))) 0 =
      deriv (deriv (fun t : ℝ ↦ lagrangianPhase (M + t • H))) 0 := by
  have hfun : (fun t : ℝ ↦ lagrangianPhase (Q * M * Qᵀ + t • (Q * H * Qᵀ))) =
      fun t : ℝ ↦ lagrangianPhase (M + t • H) := funext fun t ↦ by
    have hlin : Q * M * Qᵀ + t • (Q * H * Qᵀ) = Q * (M + t • H) * Qᵀ := by
      simp [Matrix.mul_add, Matrix.add_mul]
    rw [hlin]
    exact lagrangianPhase_conj_orthogonal (M + t • H) Q hQ
  rw [hfun]

/-- Non-vacuity witness for the Fréchet calculus of `lagrangianPhase`: exhibits concrete nonzero
first and negative second directional derivatives on `Matrix (Fin 2) (Fin 2) ℝ`. -/
private theorem lagrangianPhase_calculus_witness :
    fderiv ℝ lagrangianPhase (Matrix.diagonal ![1, (0 : ℝ)]) (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      3 / 2 ∧
    deriv (deriv (fun t : ℝ ↦
        lagrangianPhase (Matrix.diagonal ![1, (0 : ℝ)] + t • (1 : Matrix (Fin 2) (Fin 2) ℝ)))) 0 =
      -1 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [fderiv_lagrangianPhase_diagonal]
    simp [Fin.sum_univ_two]
    norm_num
  · rw [secondDeriv_lagrangianPhase_diagonal ![1, (0 : ℝ)] Matrix.isSymm_one]
    simp [Fin.sum_univ_two]
    norm_num

end SmoothnessAndFirstDerivative

end PaperLib.PDE
