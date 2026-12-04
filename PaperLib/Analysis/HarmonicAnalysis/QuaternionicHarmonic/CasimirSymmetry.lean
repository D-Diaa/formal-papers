module

public import PaperLib.Analysis.HarmonicAnalysis.QuaternionicHarmonic.Casimir
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Algebra.Lie.Symplectic.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Symplectic Invariance and Sphere Symmetry of Quaternionic Casimir Operators

$\mathrm{Sp}(n)\mathrm{Sp}(1)$-invariance of the quaternionic Casimir operators $\Delta^L$ and
$\Delta^R$, one-parameter unitary flows on $S^{4n-1}$, skew-adjointness of infinitesimal
$\mathfrak{sp}(n)$ and $\mathfrak{sp}(1)$ actions, conjugation equivariance, and $L^2(S^{4n-1})$
symmetry of $\Delta^L$ and $\Delta^R$
(Wang 2010, *J. Geom. Phys.* 60; Wang 2019, *Linear Algebra Appl.* 562;
Ahrens–Cowling–Martini–Müller 2020, *Math. Z.* 294).

## Main declarations

* `PaperLib.Quaternion.quatEuler_add_comp_quatSpAction`,
    `PaperLib.Quaternion.quatRadialEulerSq_comp_quatSpAction`,
  `PaperLib.Quaternion.quatSymQuad_comp_quatSpAction`,
  `PaperLib.Quaternion.quatCasimirRight_comp_quatSpAction`,
  `PaperLib.Quaternion.quatCasimirLeft_comp_quatSpAction`.
* `PaperLib.Quaternion.exp_smul_mem_unitary_matrix`,
  `PaperLib.Quaternion.exp_smul_mem_unitary_quaternion`,
  `PaperLib.Quaternion.hasDerivAt_comp_exp_quatUnitaryMulVec`,
  `PaperLib.Quaternion.hasDerivAt_comp_exp_op_smul`,
  `PaperLib.Quaternion.integral_quatLieActionLeft_mul_eq_neg`,
  `PaperLib.Quaternion.integral_quatLieActionRight_mul_eq_neg`,
  `PaperLib.Quaternion.integral_quatCasimirLeft_mul_eq`,
  `PaperLib.Quaternion.integral_quatCasimirRight_mul_eq`,
  `PaperLib.Quaternion.star_quatCasimirLeft`, `PaperLib.Quaternion.star_quatCasimirRight`,
  `PaperLib.Quaternion.integral_star_quatCasimirLeft_mul_eq`,
  `PaperLib.Quaternion.integral_star_quatCasimirRight_mul_eq`.
-/

public section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric MulOpposite Set
open scoped ContDiff Matrix Quaternion RealInnerProductSpace RightActions

namespace PaperLib.Quaternion

open _root_.Quaternion

private lemma fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

/-! ### 1. $\mathrm{Sp}(n)\mathrm{Sp}(1)$-Invariance of $\Delta^L$ and $\Delta^R$ -/

section SpInvariance

private lemma quatWirtinger_comp_quatSpAction {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hf : DifferentiableAt ℝ f (quatSpAction U p q)) (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatWirtinger (f ∘ quatSpAction U p) q A A' =
      ∑ B : Fin n ⊕ Fin n, ∑ B' : Fin 2, quatWirtinger f (quatSpAction U p q) B B' *
        quatMatrixToComplex U.1 B A * quatToComplexMatrix (star p.1) A' B' := by
  have hdiff : DifferentiableAt ℝ (quatSpAction U p) q := by
    rw [show quatSpAction U p = ⇑(quatSpLinearIsometryEquiv U p) from
      (funext (quatSpLinearIsometryEquiv_apply U p)).symm]
    exact (quatSpLinearIsometryEquiv U p).toContinuousLinearEquiv.differentiableAt
  rw [quatWirtinger_comp hf hdiff]
  refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun B' _ ↦ ?_
  have hcoord : (fun x ↦ quatComplexCoord n (quatSpAction U p x) (B, B')) =
      fun x ↦ ∑ C : Fin n ⊕ Fin n, ∑ C' : Fin 2, (quatMatrixToComplex U.1 B C *
        quatToComplexMatrix (star p.1) C' B') * quatComplexCoord n x (C, C') := by
    funext x; rw [quatComplexCoord_quatSpAction]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcoord, quatWirtinger_sum Finset.univ _ (fun C _ ↦ DifferentiableAt.fun_sum fun C' _ ↦
    (differentiableAt_quatComplexCoord q C C').const_mul _)]
  have hstep (C : Fin n ⊕ Fin n) : quatWirtinger (fun x ↦ ∑ C' : Fin 2,
      (quatMatrixToComplex U.1 B C * quatToComplexMatrix (star p.1) C' B') *
        quatComplexCoord n x (C, C')) q A A' =
      if A = C then quatMatrixToComplex U.1 B C * quatToComplexMatrix (star p.1) A' B' else 0 := by
    rw [quatWirtinger_sum Finset.univ _
      (fun C' _ ↦ (differentiableAt_quatComplexCoord q C C').const_mul _)]
    simp_rw [quatWirtinger_smul _ (differentiableAt_quatComplexCoord q C _),
      quatWirtinger_quatComplexCoord]
    by_cases hAC : A = C
    · subst hAC; simp
    · simp [hAC]
  simp only [hstep, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring

private lemma quatWirtinger_quatWirtinger_comp_quatSpAction {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hf : ContDiffAt ℝ 2 f (quatSpAction U p q))
    (A B : Fin n ⊕ Fin n) (A' B' : Fin 2) :
    quatWirtinger (fun x ↦ quatWirtinger (f ∘ quatSpAction U p) x B B') q A A' =
      ∑ C : Fin n ⊕ Fin n, ∑ D : Fin n ⊕ Fin n, ∑ C' : Fin 2, ∑ D' : Fin 2,
        quatWirtinger (fun x ↦ quatWirtinger f x D D') (quatSpAction U p q) C C' *
          quatMatrixToComplex U.1 C A * quatToComplexMatrix (star p.1) A' C' *
          quatMatrixToComplex U.1 D B * quatToComplexMatrix (star p.1) B' D' := by
  have hact_eq : quatSpAction U p = ⇑(quatSpLinearIsometryEquiv U p) :=
    (funext (quatSpLinearIsometryEquiv_apply U p)).symm
  have hnbd : ∀ᶠ x in nhds q, DifferentiableAt ℝ f (quatSpAction U p x) := by
    have hcont : ContinuousAt (quatSpAction U p) q := by
      rw [hact_eq]; exact (quatSpLinearIsometryEquiv U p).continuous.continuousAt
    exact (hcont.eventually (hf.eventually (by simp))).mono
      fun x hx ↦ hx.differentiableAt (by decide)
  have heq : (fun x ↦ quatWirtinger (f ∘ quatSpAction U p) x B B') =ᶠ[nhds q]
      fun x ↦ ∑ D : Fin n ⊕ Fin n, ∑ D' : Fin 2,
        (quatMatrixToComplex U.1 D B * quatToComplexMatrix (star p.1) B' D') *
          quatWirtinger f (quatSpAction U p x) D D' :=
    hnbd.mono fun x hx ↦ by
      dsimp only; rw [quatWirtinger_comp_quatSpAction U p hx B B']
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hWloc : quatWirtinger (fun x ↦ quatWirtinger (f ∘ quatSpAction U p) x B B') q A A' =
      quatWirtinger (fun x ↦ ∑ D : Fin n ⊕ Fin n, ∑ D' : Fin 2,
        (quatMatrixToComplex U.1 D B * quatToComplexMatrix (star p.1) B' D') *
          quatWirtinger f (quatSpAction U p x) D D') q A A' := by
    have hfd : fderiv ℝ (fun x ↦ quatWirtinger (f ∘ quatSpAction U p) x B B') q =
        fderiv ℝ (fun x ↦ ∑ D : Fin n ⊕ Fin n, ∑ D' : Fin 2,
          (quatMatrixToComplex U.1 D B * quatToComplexMatrix (star p.1) B' D') *
            quatWirtinger f (quatSpAction U p x) D D') q := heq.fderiv_eq
    rcases A with i | i <;> rcases fin2_eq A' with rfl | rfl <;>
      simp only [quatWirtinger_apply_inl_zero, quatWirtinger_apply_inl_one,
        quatWirtinger_apply_inr_zero, quatWirtinger_apply_inr_one, hfd]
  have hd (D : Fin n ⊕ Fin n) (D' : Fin 2) :
      DifferentiableAt ℝ (fun x ↦ quatWirtinger f (quatSpAction U p x) D D') q := by
    have hact_diff : DifferentiableAt ℝ (quatSpAction U p) q := by
      rw [hact_eq]; exact (quatSpLinearIsometryEquiv U p).toContinuousLinearEquiv.differentiableAt
    exact (differentiableAt_quatWirtinger hf D D').comp q hact_diff
  rw [hWloc, quatWirtinger_sum Finset.univ _
    (fun D _ ↦ DifferentiableAt.fun_sum fun D' _ ↦ (hd D D').const_mul _)]
  have hstep (D : Fin n ⊕ Fin n) : quatWirtinger (fun x ↦ ∑ D' : Fin 2,
      (quatMatrixToComplex U.1 D B * quatToComplexMatrix (star p.1) B' D') *
        quatWirtinger f (quatSpAction U p x) D D') q A A' =
      ∑ D' : Fin 2, ∑ C : Fin n ⊕ Fin n, ∑ C' : Fin 2,
        quatWirtinger (fun x ↦ quatWirtinger f x D D') (quatSpAction U p q) C C' *
          quatMatrixToComplex U.1 C A * quatToComplexMatrix (star p.1) A' C' *
          quatMatrixToComplex U.1 D B * quatToComplexMatrix (star p.1) B' D' := by
    rw [quatWirtinger_sum Finset.univ _ (fun D' _ ↦ (hd D D').const_mul _)]
    refine Finset.sum_congr rfl fun D' _ ↦ ?_
    rw [quatWirtinger_smul _ (hd D D')]
    change _ * quatWirtinger ((fun x ↦ quatWirtinger f x D D') ∘ quatSpAction U p) q A A' = _
    rw [quatWirtinger_comp_quatSpAction U p (differentiableAt_quatWirtinger hf D D') A A',
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hstep]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))

/-- $\mathrm{Sp}(n)\mathrm{Sp}(1)$-invariance of the total Euler operator $R^{0'} + R^{1'}$. -/
theorem quatEuler_add_comp_quatSpAction {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (p : unitary ℍ[ℝ]) {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hf : DifferentiableAt ℝ f (quatSpAction U p q)) :
    quatEuler 0 (f ∘ quatSpAction U p) q + quatEuler 1 (f ∘ quatSpAction U p) q =
      quatEuler 0 f (quatSpAction U p q) + quatEuler 1 f (quatSpAction U p q) := by
  let L := (quatSpLinearIsometryEquiv U p).toContinuousLinearEquiv.toContinuousLinearMap
  have hact : quatSpAction U p = ⇑L := (funext (quatSpLinearIsometryEquiv_apply U p)).symm
  have hcomp : fderiv ℝ (f ∘ quatSpAction U p) q q = fderiv ℝ f (quatSpAction U p q) (L q) := by
    rw [hact, fderiv_comp q (by rw [← hact]; exact hf) L.differentiableAt, L.fderiv,
      ContinuousLinearMap.comp_apply]
  rw [quatEuler_add_eq_fderiv, quatEuler_add_eq_fderiv, hcomp, hact]

/-- $\mathrm{Sp}(n)\mathrm{Sp}(1)$-invariance of the radial second-order Euler invariant. -/
theorem quatRadialEulerSq_comp_quatSpAction {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hf : ContDiffAt ℝ 2 f (quatSpAction U p q)) :
    quatRadialEulerSq (f ∘ quatSpAction U p) q = quatRadialEulerSq f (quatSpAction U p q) := by
  let L := (quatSpLinearIsometryEquiv U p).toContinuousLinearEquiv.toContinuousLinearMap
  have hact : quatSpAction U p = ⇑L := (funext (quatSpLinearIsometryEquiv_apply U p)).symm
  have hfL : ContDiffAt ℝ 2 f (L q) := by rw [← congrFun hact q]; exact hf
  have h2 : ContDiffAt ℝ 2 (f ∘ L) q := hfL.comp q L.contDiff.contDiffAt
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) (L q) :=
    (hfL.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hrad (g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])
      (hg : ContDiffAt ℝ 2 g x) : quatRadialEulerSq g x = fderiv ℝ (fderiv ℝ g) x x x := by
    have hd1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y) x :=
      (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hff : fderiv ℝ (fun y ↦ fderiv ℝ g y y) x x =
        fderiv ℝ (fderiv ℝ g) x x x + fderiv ℝ g x x := by
      simpa [add_comm] using congrArg (fun T : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) →L[ℝ] ℂ ↦ T x)
        (fderiv_clm_apply hd1 differentiableAt_id)
    have hsum : quatEuler 0 (fun y ↦ quatEuler 0 g y + quatEuler 1 g y) x +
        quatEuler 1 (fun y ↦ quatEuler 0 g y + quatEuler 1 g y) x =
        quatRadialEulerSq g x + (quatEuler 0 g x + quatEuler 1 g x) := by
      have hdE (A' : Fin 2) : DifferentiableAt ℝ (quatEuler A' g) x := by
        rw [funext (quatEuler_def A' g)]
        exact DifferentiableAt.fun_sum fun A _ ↦
          (differentiableAt_quatComplexCoord x A A').fun_mul
            (differentiableAt_quatWirtinger hg A A')
      rw [quatEuler_add 0 (hdE 0) (hdE 1), quatEuler_add 1 (hdE 0) (hdE 1),
        quatRadialEulerSq_eq hg]; ring
    have heqfun : (fun y ↦ quatEuler 0 g y + quatEuler 1 g y) = fun y ↦ fderiv ℝ g y y :=
      funext (quatEuler_add_eq_fderiv g)
    rw [heqfun, quatEuler_add_eq_fderiv, hff, quatEuler_add_eq_fderiv] at hsum
    linear_combination -hsum
  rw [hrad (f ∘ quatSpAction U p) q (by rw [hact]; exact h2), hrad f (quatSpAction U p q) hf, hact]
  have h1 : ∀ᶠ y in nhds q, fderiv ℝ (f ∘ L) y = (fderiv ℝ f (L y)).comp L :=
    (L.continuous.continuousAt.eventually (hfL.eventually (by simp))).mono fun y hy ↦ by
      rw [fderiv_comp y (hy.differentiableAt (by decide)) L.differentiableAt, L.fderiv]
  rw [Filter.EventuallyEq.fderiv_eq h1]
  let postL := ContinuousLinearMap.compL ℝ (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])
    (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) ℂ |>.flip L
  rw [show (fun y ↦ (fderiv ℝ f (L y)).comp L) = postL ∘ fderiv ℝ f ∘ L from rfl,
    fderiv_comp q postL.differentiableAt (hfd.comp q L.differentiableAt), postL.fderiv,
    fderiv_comp q hfd L.differentiableAt, L.fderiv]; rfl

/-- $\mathrm{Sp}(n)\mathrm{Sp}(1)$-invariance of the symmetric second-order quadratic invariant. -/
theorem quatSymQuad_comp_quatSpAction {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (p : unitary ℍ[ℝ]) {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hf : ContDiffAt ℝ 2 f (quatSpAction U p q)) :
    quatSymQuad (f ∘ quatSpAction U p) q = quatSymQuad f (quatSpAction U p q) := by
  have hS (A : Fin n ⊕ Fin n) (A' : Fin 2) :
      ∑ C : Fin n ⊕ Fin n, ∑ C' : Fin 2, quatComplexCoord n q (C, C') *
        quatMatrixToComplex U.1 A C * quatToComplexMatrix (star p.1) C' A' =
      quatComplexCoord n (quatSpAction U p q) (A, A') := by
    rw [quatComplexCoord_quatSpAction]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcomm4 (β : Type) [Fintype β]
      (F : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Fin 2 → Fin 2 → β → ℂ) :
      (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b, F a₁ a₂ a₃ a₄ b) =
        ∑ b, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b := by
    calc (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b, F a₁ a₂ a₃ a₄ b)
        = ∑ a₁, ∑ a₂, ∑ a₃, ∑ b, ∑ a₄, F a₁ a₂ a₃ a₄ b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a₁, ∑ a₂, ∑ b, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a₁, ∑ b, ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b := Finset.sum_comm
  have hmul (f₁ f₂ : (Fin n ⊕ Fin n) → Fin 2 → ℂ) (w : ℂ) :
      (∑ a₁, ∑ a₃, f₁ a₁ a₃) * (∑ a₂, ∑ a₄, f₂ a₂ a₄) * w =
        ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, f₁ a₁ a₃ * f₂ a₂ a₄ * w := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₃ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [quatSymQuad_def, quatSymQuad_def]
  simp_rw [quatWirtinger_quatWirtinger_comp_quatSpAction U p hf, Finset.mul_sum]
  refine (hcomm4 (Fin n ⊕ Fin n) _).trans (Finset.sum_congr rfl fun C _ ↦
    (hcomm4 (Fin n ⊕ Fin n) _).trans (Finset.sum_congr rfl fun D _ ↦ ?_))
  refine (hcomm4 (Fin 2) _).trans ((Finset.sum_congr rfl fun C' _ ↦
    hcomm4 (Fin 2) _).trans ?_)
  symm
  have hswap : (∑ A' : Fin 2, ∑ B' : Fin 2,
      quatComplexCoord n (quatSpAction U p q) (C, A') *
        quatComplexCoord n (quatSpAction U p q) (D, B') *
        quatWirtinger (fun x ↦ quatWirtinger f x D A') (quatSpAction U p q) C B') =
      ∑ B' : Fin 2, ∑ A' : Fin 2,
        quatComplexCoord n (quatSpAction U p q) (C, A') *
          quatComplexCoord n (quatSpAction U p q) (D, B') *
          quatWirtinger (fun x ↦ quatWirtinger f x D A') (quatSpAction U p q) C B' :=
    Finset.sum_comm
  refine hswap.trans (Finset.sum_congr rfl fun B' _ ↦ Finset.sum_congr rfl fun A' _ ↦ ?_)
  rw [← hS C A', ← hS D B']
  exact (hmul _ _ _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- $\mathrm{Sp}(n)\mathrm{Sp}(1)$-invariance of the $\mathrm{Sp}(1)$ Casimir operator
$\Delta^R$. -/
theorem quatCasimirRight_comp_quatSpAction {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hf : ContDiffAt ℝ 2 f (quatSpAction U p q)) :
    quatCasimirRight (f ∘ quatSpAction U p) q = quatCasimirRight f (quatSpAction U p q) := by
  have hact : quatSpAction U p = ⇑(quatSpLinearIsometryEquiv U p) :=
    (funext (quatSpLinearIsometryEquiv_apply U p)).symm
  have h2 : ContDiffAt ℝ 2 (f ∘ quatSpAction U p) q := by
    rw [hact]
    exact (by rw [← congrFun hact q]; exact hf :
      ContDiffAt ℝ 2 f ((quatSpLinearIsometryEquiv U p) q)).comp q
      (quatSpLinearIsometryEquiv U p).toContinuousLinearEquiv.contDiff.contDiffAt
  rw [quatCasimirRight_eq_symQuad h2, quatCasimirRight_eq_symQuad hf,
    quatSymQuad_comp_quatSpAction U p hf, quatRadialEulerSq_comp_quatSpAction U p hf,
    quatEuler_add_comp_quatSpAction U p (hf.differentiableAt (by decide))]

/-- $\mathrm{Sp}(n)\mathrm{Sp}(1)$-invariance of the $\mathrm{Sp}(n)$ Casimir operator
$\Delta^L$. -/
theorem quatCasimirLeft_comp_quatSpAction {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hf : ContDiffAt ℝ 2 f (quatSpAction U p q)) :
    quatCasimirLeft (f ∘ quatSpAction U p) q = quatCasimirLeft f (quatSpAction U p q) := by
  have hact : quatSpAction U p = ⇑(quatSpLinearIsometryEquiv U p) :=
    (funext (quatSpLinearIsometryEquiv_apply U p)).symm
  have h2 : ContDiffAt ℝ 2 (f ∘ quatSpAction U p) q := by
    rw [hact]
    exact (by rw [← congrFun hact q]; exact hf :
      ContDiffAt ℝ 2 f ((quatSpLinearIsometryEquiv U p) q)).comp q
      (quatSpLinearIsometryEquiv U p).toContinuousLinearEquiv.contDiff.contDiffAt
  have hΔ : Δ (f ∘ quatSpAction U p) q = Δ f (quatSpAction U p q) := by
    rw [hact]
    exact congrFun
      (TauCeti.laplacian_comp_linearIsometryEquiv_right (quatSpLinearIsometryEquiv U p) f) q
  rw [quatCasimirLeft_eq_symQuad h2, quatCasimirLeft_eq_symQuad hf, hΔ, norm_quatSpAction,
    quatSymQuad_comp_quatSpAction U p hf,
    quatEuler_add_comp_quatSpAction U p (hf.differentiableAt (by decide))]

end SpInvariance

/-! ### 2. One-Parameter Unitary Subgroups and $L^2(S^{4n-1})$ Symmetry -/

section OneParameterAndIBP

open scoped Matrix.Norms.Operator

/-- For skew-Hermitian $X \in \mathfrak{sp}(n)$ ($X^* = -X$), $\exp(t X) \in \mathrm{Sp}(n)$. -/
theorem exp_smul_mem_unitary_matrix {n : ℕ} {X : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hX : Xᴴ = -X) (t : ℝ) : NormedSpace.exp (t • X) ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
  let _ : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
  have hsmul : (t • X)ᴴ = -(t • X) := by
    refine Matrix.ext fun i j ↦ ?_
    calc (t • X)ᴴ i j = star (t • X j i) := rfl
      _ = t • star (X j i) := QuaternionAlgebra.star_smul t (X j i)
      _ = t • (Xᴴ i j) := rfl
      _ = (-(t • X)) i j := by rw [hX]; simp [smul_neg]
  have hstar : (NormedSpace.exp (t • X))ᴴ = NormedSpace.exp (-(t • X)) := by
    rw [← Matrix.exp_conjTranspose, hsmul]
  have hcomm : Commute (-(t • X)) (t • X) := (Commute.refl (t • X)).neg_left
  refine ⟨?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, hstar, ← Matrix.exp_add_of_commute _ _ hcomm, neg_add_cancel,
      NormedSpace.exp_zero]
  · rw [Matrix.star_eq_conjTranspose, hstar, ← Matrix.exp_add_of_commute _ _ hcomm.symm,
      add_neg_cancel, NormedSpace.exp_zero]

/-- For purely imaginary $Y \in \mathfrak{sp}(1)$ ($\overline{Y} = -Y$),
$\exp(t Y) \in \mathrm{Sp}(1)$. -/
theorem exp_smul_mem_unitary_quaternion {Y : ℍ[ℝ]} (hY : star Y = -Y) (t : ℝ) :
    NormedSpace.exp (t • Y) ∈ unitary ℍ[ℝ] := by
  let _ : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
  have hstar : star (NormedSpace.exp (t • Y)) = NormedSpace.exp (-(t • Y)) := by
    have hsmul : star (t • Y) = -(t • Y) := by rw [QuaternionAlgebra.star_smul, hY, smul_neg]
    have hst := (NormedSpace.star_exp (t • Y)).symm
    rw [hsmul] at hst; exact hst.symm
  have hcomm : Commute (-(t • Y)) (t • Y) := (Commute.refl (t • Y)).neg_left
  refine ⟨?_, ?_⟩
  · rw [hstar, ← NormedSpace.exp_add_of_commute hcomm, neg_add_cancel, NormedSpace.exp_zero]
  · rw [hstar, ← NormedSpace.exp_add_of_commute hcomm.symm, add_neg_cancel, NormedSpace.exp_zero]

/-- Derivative of $t \mapsto f(\exp(t X^*)\,q)$ for $X^* = -X$ at arbitrary $t \in \mathbb{R}$. -/
theorem hasDerivAt_comp_exp_quatUnitaryMulVec {n : ℕ} {X : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hX : Xᴴ = -X) {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (t : ℝ) (hf : DifferentiableAt ℝ f (quatUnitaryMulVec ⟨NormedSpace.exp (t • Xᴴ),
      exp_smul_mem_unitary_matrix (by rw [Matrix.conjTranspose_conjTranspose, hX, neg_neg]) t⟩ q)) :
    HasDerivAt (fun s : ℝ ↦ f (quatUnitaryMulVec ⟨NormedSpace.exp (s • Xᴴ),
        exp_smul_mem_unitary_matrix
          (by rw [Matrix.conjTranspose_conjTranspose, hX, neg_neg]) s⟩ q))
      (quatLieActionLeft (quatMatrixToComplex X) f (quatUnitaryMulVec ⟨NormedSpace.exp (t • Xᴴ),
        exp_smul_mem_unitary_matrix
          (by rw [Matrix.conjTranspose_conjTranspose, hX, neg_neg]) t⟩ q)) t := by
  let _ : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
  let evq : Matrix (Fin n) (Fin n) ℍ[ℝ] →L[ℝ] (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ WithLp.toLp 2 (M *ᵥ q.ofLp)
        map_add' := fun M₁ M₂ ↦ PiLp.ext fun i ↦ by simp [Matrix.add_mulVec]
        map_smul' := fun r M ↦ PiLp.ext fun i ↦ by simp [Matrix.smul_mulVec] }
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Xᴴ))
      (Xᴴ * NormedSpace.exp (t • Xᴴ)) t := hasDerivAt_exp_smul_const' Xᴴ t
  have hcurve : HasDerivAt (fun s : ℝ ↦ evq (NormedSpace.exp (s • Xᴴ)))
      (evq (Xᴴ * NormedSpace.exp (t • Xᴴ))) t := evq.hasFDerivAt.comp_hasDerivAt t hexp
  have hev : ∀ s, quatUnitaryMulVec ⟨NormedSpace.exp (s • Xᴴ),
      exp_smul_mem_unitary_matrix (by rw [Matrix.conjTranspose_conjTranspose, hX, neg_neg]) s⟩ q =
      evq (NormedSpace.exp (s • Xᴴ)) := fun s ↦ quatUnitaryMulVec_def _ q
  have hcomp := (by rw [← hev t]; exact hf :
    DifferentiableAt ℝ f (evq (NormedSpace.exp (t • Xᴴ)))).hasFDerivAt.comp_hasDerivAt t hcurve
  simp_rw [hev]
  rw [quatLieActionLeft_eq_fderiv X f (evq (NormedSpace.exp (t • Xᴴ)))]
  have hev_mul : WithLp.toLp 2 (Xᴴ *ᵥ (evq (NormedSpace.exp (t • Xᴴ))).ofLp) =
      evq (Xᴴ * NormedSpace.exp (t • Xᴴ)) := by
    change WithLp.toLp 2 (Xᴴ *ᵥ (NormedSpace.exp (t • Xᴴ) *ᵥ q.ofLp)) = _
    rw [Matrix.mulVec_mulVec]; rfl
  rw [hev_mul]; exact hcomp

/-- Derivative of $t \mapsto f(q \cdot \exp(t Y))$ at arbitrary $t \in \mathbb{R}$. -/
theorem hasDerivAt_comp_exp_op_smul {n : ℕ} (Y : ℍ[ℝ])
    {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (t : ℝ)
    (hf : DifferentiableAt ℝ f (q <• NormedSpace.exp (t • Y))) :
    HasDerivAt (fun s : ℝ ↦ f (q <• NormedSpace.exp (s • Y)))
      (quatLieActionRight (quatToComplexMatrix Y) f (q <• NormedSpace.exp (t • Y))) t := by
  let evq : ℍ[ℝ] →L[ℝ] (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun r ↦ q <• r
        map_add' := fun r₁ r₂ ↦ PiLp.ext fun i ↦ by simp [mul_add]
        map_smul' := fun a r ↦ PiLp.ext fun i ↦ by simp }
  have hcurve := evq.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const Y t)
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt t hcurve
  have hsmul : evq (NormedSpace.exp (t • Y) * Y) = (q <• NormedSpace.exp (t • Y)) <• Y :=
    PiLp.ext fun i ↦ by simp [evq, mul_assoc]
  rw [quatLieActionRight_eq_fderiv, ← hsmul]; exact hcomp

private lemma integrable_sphere_continuousOn {n : ℕ}
    {h : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} (hh : ContinuousOn h (Metric.sphere 0 1)) :
    Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦ h η.1)
      (TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])) := by
  have _ : CompactSpace (Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact (hh.comp_continuous continuous_subtype_val fun η ↦ η.2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integral_sphere_deriv_flow_eq_neg {n : ℕ}
    (act : ℝ → PiLp 2 (fun _ : Fin n ↦ ℍ[ℝ]) → PiLp 2 (fun _ : Fin n ↦ ℍ[ℝ]))
    (U : ℝ → unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : ℝ → unitary ℍ[ℝ])
    (hact : ∀ t x, act t x = quatSpAction (U t) (p t) x) (hact0 : ∀ x, act 0 x = x)
    (hact_cont : Continuous fun y : ℝ × Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      act y.1 y.2.1)
    {D : ((PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) → (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {f g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    (hf_cont : ContinuousOn f (Metric.sphere 0 1)) (hg_cont : ContinuousOn g (Metric.sphere 0 1))
    (hDf_cont : ContinuousOn (D f) (Metric.sphere 0 1))
    (hDg_cont : ContinuousOn (D g) (Metric.sphere 0 1))
    (hf_deriv : ∀ (η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) (t : ℝ),
      HasDerivAt (fun r ↦ f (act r η.1)) (D f (act t η.1)) t)
    (hg_deriv : ∀ (η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) (t : ℝ),
      HasDerivAt (fun r ↦ g (act r η.1)) (D g (act t η.1)) t) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1, D f η.1 * g η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) =
    -∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1, f η.1 * D g η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])
  have hmem (t : ℝ) (η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
      act t η.1 ∈ Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 := by
    rw [hact]; exact mapsTo_sphere_quatSpAction (U t) (p t) η.2
  let F (t : ℝ) (η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) : ℂ :=
    f (act t η.1) * g (act t η.1)
  let F' (t : ℝ) (η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) : ℂ :=
    D f (act t η.1) * g (act t η.1) + f (act t η.1) * D g (act t η.1)
  have hF'_cont : Continuous (Function.uncurry F') :=
    ((hDf_cont.comp_continuous hact_cont fun x ↦ hmem x.1 x.2).mul
      (hg_cont.comp_continuous hact_cont fun x ↦ hmem x.1 x.2)).add
    ((hf_cont.comp_continuous hact_cont fun x ↦ hmem x.1 x.2).mul
      (hDg_cont.comp_continuous hact_cont fun x ↦ hmem x.1 x.2))
  have _ : CompactSpace (Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ
    (Set.univ : Set (Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1))))
    |>.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hF_cont (t : ℝ) : Continuous (F t) :=
    (hf_cont.comp_continuous (hact_cont.comp (continuous_const.prodMk continuous_id))
      fun η ↦ hmem t η).mul
    (hg_cont.comp_continuous (hact_cont.comp (continuous_const.prodMk continuous_id))
      fun η ↦ hmem t η)
  have hderiv : HasDerivAt (fun t : ℝ ↦ ∫ η, F t η ∂μ) (∫ η, F' 0 η ∂μ) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.Ioo (-1 : ℝ) 1)
      (Ioo_mem_nhds (by norm_num) (by norm_num))
      (Filter.Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
      ((hF_cont 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun η t ht ↦ hC (t, η) ⟨⟨ht.1.le, ht.2.le⟩, trivial⟩)
      (integrable_const C)
      (Filter.Eventually.of_forall fun η t _ ↦ (hf_deriv η t).mul (hg_deriv η t))).2
  have hconst : (fun t : ℝ ↦ ∫ η, F t η ∂μ) = fun _ ↦ ∫ η, f η.1 * g η.1 ∂μ := by
    funext t
    let φ : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 →
        Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 :=
      Subtype.map (quatSpAction (U t) (p t)) (mapsTo_sphere_quatSpAction (U t) (p t))
    have hφm : Measurable φ := by
      have hc : Continuous (quatSpAction (U t) (p t)) := by
        rw [show quatSpAction (U t) (p t) = ⇑(quatSpLinearIsometryEquiv (U t) (p t)) from
          (funext (quatSpLinearIsometryEquiv_apply (U t) (p t))).symm]
        exact (quatSpLinearIsometryEquiv (U t) (p t)).continuous
      exact hc.measurable.subtype_map _
    have hfg_cont : Continuous fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        f η.1 * g η.1 :=
      (hf_cont.comp_continuous continuous_subtype_val fun η ↦ η.2).mul
        (hg_cont.comp_continuous continuous_subtype_val fun η ↦ η.2)
    have hmap := integral_map (μ := μ) hφm.aemeasurable hfg_cont.aestronglyMeasurable
    have hφ_coe : ∀ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
        (φ η : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) = quatSpAction (U t) (p t) η.1 := fun _ ↦ rfl
    rw [map_uniformSphereMeasure_quatSpAction] at hmap
    simpa only [F, hact, hφ_coe] using hmap.symm
  rw [hconst] at hderiv
  have hzero : ∫ η, F' 0 η ∂μ = 0 := hderiv.unique (hasDerivAt_const 0 _)
  have hF'0 : (fun η ↦ F' 0 η) = fun η ↦ D f η.1 * g η.1 + f η.1 * D g η.1 :=
    funext fun η ↦ by simp [F', hact0]
  change _ = 0 at hzero; rw [hF'0] at hzero
  have hi1 : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      D f η.1 * g η.1) μ := integrable_sphere_continuousOn (hDf_cont.mul hg_cont)
  have hi2 : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      f η.1 * D g η.1) μ := integrable_sphere_continuousOn (hf_cont.mul hDg_cont)
  rw [integral_add hi1 hi2] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

/-- Integration by parts on $S^{4n-1}$ for real left generators $X \in \mathfrak{sp}(n)$:
$\int_{S^{4n-1}} (\pi(\tau(X)) f)\,g\,d\sigma = -\int_{S^{4n-1}} f\,(\pi(\tau(X)) g)\,d\sigma$.
-/
theorem integral_quatLieActionLeft_mul_eq_neg {n : ℕ} {X : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hX : Xᴴ = -X) {s : Set (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])} (hs : IsOpen s)
    (hS : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ⊆ s)
    {f g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    (hf : ContDiffOn ℝ 1 f s) (hg : ContDiffOn ℝ 1 g s) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      quatLieActionLeft (quatMatrixToComplex X) f η.1 * g η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) =
    -∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      f η.1 * quatLieActionLeft (quatMatrixToComplex X) g η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) := by
  let _ : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
  have hX' : Xᴴᴴ = -Xᴴ := by rw [Matrix.conjTranspose_conjTranspose, hX, neg_neg]
  let U (t : ℝ) : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
    ⟨NormedSpace.exp (t • Xᴴ), exp_smul_mem_unitary_matrix hX' t⟩
  have hmem (t : ℝ) (η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
      quatUnitaryMulVec (U t) η.1 ∈ Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 := by
    simpa [quatSpAction_def] using mapsTo_sphere_quatSpAction (U t) 1 η.2
  refine integral_sphere_deriv_flow_eq_neg (fun t x ↦ quatUnitaryMulVec (U t) x) U (fun _ ↦ 1)
    (fun t x ↦ by simp [quatSpAction_def])
    (fun x ↦ by simp [U, quatUnitaryMulVec_def, NormedSpace.exp_zero]) ?_
    (hf.continuousOn.mono hS) (hg.continuousOn.mono hS)
    ((contDiffOn_quatLieActionLeft (quatMatrixToComplex X) hs (k := 0) hf).continuousOn.mono hS)
    ((contDiffOn_quatLieActionLeft (quatMatrixToComplex X) hs (k := 0) hg).continuousOn.mono hS)
    (fun η t ↦ hasDerivAt_comp_exp_quatUnitaryMulVec hX t
      (hf.differentiableOn one_ne_zero |>.differentiableAt (hs.mem_nhds (hS (hmem t η)))))
    (fun η t ↦ hasDerivAt_comp_exp_quatUnitaryMulVec hX t
      (hg.differentiableOn one_ne_zero |>.differentiableAt (hs.mem_nhds (hS (hmem t η)))))
  simp_rw [quatUnitaryMulVec_def]
  exact (PiLp.continuous_toLp 2 _).comp
    (((differentiable_exp_smul_const ℝ Xᴴ).continuous.comp continuous_fst).matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_snd)))

/-- Integration by parts on $S^{4n-1}$ for real right generators $Y \in \mathfrak{sp}(1)$:
$\int_{S^{4n-1}} (\pi(\tau_1(Y)) f)\,g\,d\sigma =
-\int_{S^{4n-1}} f\,(\pi(\tau_1(Y)) g)\,d\sigma$. -/
theorem integral_quatLieActionRight_mul_eq_neg {n : ℕ} {Y : ℍ[ℝ]} (hY : star Y = -Y)
    {s : Set (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])} (hs : IsOpen s)
    (hS : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ⊆ s)
    {f g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    (hf : ContDiffOn ℝ 1 f s) (hg : ContDiffOn ℝ 1 g s) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      quatLieActionRight (quatToComplexMatrix Y) f η.1 * g η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) =
    -∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      f η.1 * quatLieActionRight (quatToComplexMatrix Y) g η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) := by
  let _ : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
  let p (t : ℝ) : unitary ℍ[ℝ] := ⟨NormedSpace.exp (-(t • Y)),
    by simpa [neg_smul] using exp_smul_mem_unitary_quaternion hY (-t)⟩
  have hstar_p (t : ℝ) : star (p t).1 = NormedSpace.exp (t • Y) := by
    have hsm : star (-(t • Y)) = t • Y := by
      rw [star_neg, QuaternionAlgebra.star_smul, hY, smul_neg, neg_neg]
    have hst := (NormedSpace.star_exp (-(t • Y))).symm
    rw [hsm] at hst; exact hst.symm
  have hmem (t : ℝ) (η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
      η.1 <• NormedSpace.exp (t • Y) ∈ Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 := by
    simpa [quatSpAction_def, hstar_p] using mapsTo_sphere_quatSpAction 1 (p t) η.2
  refine integral_sphere_deriv_flow_eq_neg (fun t x ↦ x <• NormedSpace.exp (t • Y)) (fun _ ↦ 1) p
    (fun t x ↦ by simp [quatSpAction_def, hstar_p]) (fun x ↦ by simp [NormedSpace.exp_zero])
    ((MulOpposite.continuous_op.comp
      ((differentiable_exp_smul_const ℝ Y).continuous.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd))
    (hf.continuousOn.mono hS) (hg.continuousOn.mono hS)
    ((contDiffOn_quatLieActionRight (quatToComplexMatrix Y) hs (k := 0) hf).continuousOn.mono hS)
    ((contDiffOn_quatLieActionRight (quatToComplexMatrix Y) hs (k := 0) hg).continuousOn.mono hS)
    (fun η t ↦ hasDerivAt_comp_exp_op_smul Y t
      (hf.differentiableOn one_ne_zero |>.differentiableAt (hs.mem_nhds (hS (hmem t η)))))
    (fun η t ↦ hasDerivAt_comp_exp_op_smul Y t
      (hg.differentiableOn one_ne_zero |>.differentiableAt (hs.mem_nhds (hS (hmem t η)))))

private lemma spnBasis_decomp {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (hM : M ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ) :
    ∃ X₁ X₂ : Matrix (Fin n) (Fin n) ℍ[ℝ],
      X₁ᴴ = -X₁ ∧ X₂ᴴ = -X₂ ∧ M = quatMatrixToComplex X₁ + Complex.I • quatMatrixToComplex X₂ := by
  have hblk := (Matrix.mem_symplecticLieAlgebra_iff M).mp hM
  let A (i j : Fin n) : ℂ := M (Sum.inl i) (Sum.inl j)
  let B (i j : Fin n) : ℂ := M (Sum.inl i) (Sum.inr j)
  let C (i j : Fin n) : ℂ := M (Sum.inr i) (Sum.inl j)
  let X₁ : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.of fun i j ↦
    ⟨(A i j - star (A j i)).re / 2, (A i j - star (A j i)).im / 2,
     (C i j - star (B j i)).re / 2, -(C i j - star (B j i)).im / 2⟩
  let X₂ : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.of fun i j ↦
    ⟨(A i j + star (A j i)).im / 2, -(A i j + star (A j i)).re / 2,
     (C i j + star (B j i)).im / 2, (C i j + star (B j i)).re / 2⟩
  refine ⟨X₁, X₂, ?_, ?_, ?_⟩
  · ext i j <;> simp [X₁, Matrix.conjTranspose_apply, A, B, C, hblk.1 j i, hblk.2.1 j i] <;> ring
  · ext i j <;> simp [X₂, Matrix.conjTranspose_apply, A, B, C, hblk.1 j i, hblk.2.1 j i] <;> ring
  · ext (i | i) (j | j) <;> refine Complex.ext ?_ ?_ <;>
      simp [X₁, X₂, A, B, C, hblk.1 j i, hblk.2.2 i j] <;> ring

private lemma sl2Basis_decomp {N : Matrix (Fin 2) (Fin 2) ℂ}
    (hN : N ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    ∃ Y₁ Y₂ : ℍ[ℝ], star Y₁ = -Y₁ ∧ star Y₂ = -Y₂ ∧
      N = quatToComplexMatrix Y₁ + Complex.I • quatToComplexMatrix Y₂ := by
  have htr : N 0 0 + N 1 1 = 0 := by
    change Matrix.trace N = 0 at hN; simpa [Matrix.trace, Fin.sum_univ_two] using hN
  have h11 : N 1 1 = -N 0 0 := eq_neg_of_add_eq_zero_right htr
  let Y₁ : ℍ[ℝ] := ⟨0, (N 0 0).im, ((N 1 0 - star (N 0 1)) / 2).re,
    -((N 1 0 - star (N 0 1)) / 2).im⟩
  let Y₂ : ℍ[ℝ] := ⟨0, -(N 0 0).re, ((N 1 0 + star (N 0 1)) / 2).im,
    ((N 1 0 + star (N 0 1)) / 2).re⟩
  refine ⟨Y₁, Y₂, by ext <;> simp [Y₁], by ext <;> simp [Y₂], ?_⟩
  ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    refine Complex.ext ?_ ?_ <;> simp [Y₁, Y₂, h11] <;> ring

private lemma integral_quatLieActionLeft_mul_complex_eq_neg {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hM : M ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ)
    {s : Set (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])} (hs : IsOpen s)
    (hS : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ⊆ s)
    {u v : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} (hu : ContDiffOn ℝ 1 u s) (hv : ContDiffOn ℝ 1 v s) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      quatLieActionLeft M u η.1 * v η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) =
    -∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      u η.1 * quatLieActionLeft M v η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) := by
  obtain ⟨X₁, X₂, hX₁, hX₂, rfl⟩ := spnBasis_decomp M hM
  have hintL (X : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
      Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        quatLieActionLeft (quatMatrixToComplex X) u η.1 * v η.1)
        (TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])) :=
    integrable_sphere_continuousOn
      (((contDiffOn_quatLieActionLeft (quatMatrixToComplex X) hs (k := 0) hu).continuousOn.mono
        hS).mul (hv.continuousOn.mono hS))
  have hintR (X : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
      Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        u η.1 * quatLieActionLeft (quatMatrixToComplex X) v η.1)
        (TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])) :=
    integrable_sphere_continuousOn
      ((hu.continuousOn.mono hS).mul
        ((contDiffOn_quatLieActionLeft (quatMatrixToComplex X) hs (k := 0) hv).continuousOn.mono
          hS))
  have hLcongr : (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      quatLieActionLeft (quatMatrixToComplex X₁ + Complex.I • quatMatrixToComplex X₂) u η.1 *
        v η.1) = fun η ↦ quatLieActionLeft (quatMatrixToComplex X₁) u η.1 * v η.1 +
        star Complex.I * (quatLieActionLeft (quatMatrixToComplex X₂) u η.1 * v η.1) :=
    funext fun η ↦ by rw [quatLieActionLeft_add_left, quatLieActionLeft_smul_left]; ring
  have hRcongr : (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      u η.1 * quatLieActionLeft (quatMatrixToComplex X₁ + Complex.I • quatMatrixToComplex X₂)
        v η.1) = fun η ↦ u η.1 * quatLieActionLeft (quatMatrixToComplex X₁) v η.1 +
        star Complex.I * (u η.1 * quatLieActionLeft (quatMatrixToComplex X₂) v η.1) :=
    funext fun η ↦ by rw [quatLieActionLeft_add_left, quatLieActionLeft_smul_left]; ring
  rw [hLcongr, hRcongr, integral_add (hintL X₁) ((hintL X₂).const_mul _),
    integral_add (hintR X₁) ((hintR X₂).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_quatLieActionLeft_mul_eq_neg hX₁ hs hS hu hv,
    integral_quatLieActionLeft_mul_eq_neg hX₂ hs hS hu hv]; ring

private lemma integral_quatLieActionLeft2_mul {n : ℕ}
    {M₁ M₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (h₁ : M₁ ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ) (h₂ : M₂ ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ)
    {s : Set (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])} (hs : IsOpen s)
    (hS : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ⊆ s)
    {f g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    (hf : ContDiffOn ℝ 2 f s) (hg : ContDiffOn ℝ 2 g s) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      quatLieActionLeft M₁ (quatLieActionLeft M₂ f) η.1 * g η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) =
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      f η.1 * quatLieActionLeft M₂ (quatLieActionLeft M₁ g) η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) := by
  rw [integral_quatLieActionLeft_mul_complex_eq_neg h₁ hs hS
    (contDiffOn_quatLieActionLeft M₂ hs (k := 1) hf) (hg.of_le (by decide)),
    integral_quatLieActionLeft_mul_complex_eq_neg h₂ hs hS (hf.of_le (by decide))
      (contDiffOn_quatLieActionLeft M₁ hs (k := 1) hg), neg_neg]

private lemma integrable_quatLieLeft2_mul {n : ℕ}
    {s : Set (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])} (hs : IsOpen s)
    (hS : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ⊆ s)
    {f g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    (hf : ContDiffOn ℝ 2 f s) (hg : ContDiffOn ℝ 2 g s)
    (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      quatLieActionLeft A (quatLieActionLeft B f) η.1 * g η.1)
      (TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])) :=
  integrable_sphere_continuousOn (((contDiffOn_quatLieActionLeft A hs (k := 0)
    (contDiffOn_quatLieActionLeft B hs (k := 1) hf)).continuousOn.mono hS).mul
    (hg.continuousOn.mono hS))

private lemma integrable_mul_quatLieLeft2 {n : ℕ}
    {s : Set (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])} (hs : IsOpen s)
    (hS : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ⊆ s)
    {f g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    (hf : ContDiffOn ℝ 2 f s) (hg : ContDiffOn ℝ 2 g s)
    (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      f η.1 * quatLieActionLeft A (quatLieActionLeft B g) η.1)
      (TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])) := by
  simpa only [mul_comm] using integrable_quatLieLeft2_mul hs hS hg hf A B

/-- Bilinear symmetry of $\Delta^L$ on $S^{4n-1}$:
$\int_{S^{4n-1}} (\Delta^L f)\,g\,d\sigma = \int_{S^{4n-1}} f\,(\Delta^L g)\,d\sigma$. -/
theorem integral_quatCasimirLeft_mul_eq {n : ℕ} {s : Set (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])}
    (hs : IsOpen s) (hS : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ⊆ s)
    {f g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    (hf : ContDiffOn ℝ 2 f s) (hg : ContDiffOn ℝ 2 g s) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1, quatCasimirLeft f η.1 * g η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) =
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1, f η.1 * quatCasimirLeft g η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])
  let hintL := integrable_quatLieLeft2_mul hs hS hf hg
  let hintR := integrable_mul_quatLieLeft2 hs hS hf hg
  have hPair (M₁ M₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
      (h₁ : M₁ ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ)
      (h₂ : M₂ ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ) :
      ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
        (quatLieActionLeft M₁ (quatLieActionLeft M₂ f) η.1 * g η.1 +
         quatLieActionLeft M₂ (quatLieActionLeft M₁ f) η.1 * g η.1) ∂μ =
      ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
        (f η.1 * quatLieActionLeft M₁ (quatLieActionLeft M₂ g) η.1 +
         f η.1 * quatLieActionLeft M₂ (quatLieActionLeft M₁ g) η.1) ∂μ := by
    rw [integral_add (hintL M₁ M₂) (hintL M₂ M₁), integral_add (hintR M₁ M₂) (hintR M₂ M₁),
      integral_quatLieActionLeft2_mul h₁ h₂ hs hS hf hg,
      integral_quatLieActionLeft2_mul h₂ h₁ hs hS hf hg, add_comm]
  have iLX (i j : Fin n) : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      quatLieActionLeft (spnBasisX n i j) (quatLieActionLeft (spnBasisXNeg n i j) f) η.1 * g η.1 +
      quatLieActionLeft (spnBasisXNeg n i j) (quatLieActionLeft (spnBasisX n i j) f) η.1 * g η.1 +
      quatLieActionLeft (spnBasisY n i j) (quatLieActionLeft (spnBasisYNeg n i j) f) η.1 * g η.1 +
      quatLieActionLeft (spnBasisYNeg n i j) (quatLieActionLeft (spnBasisY n i j) f) η.1 * g η.1)
      μ :=
    (((hintL (spnBasisX n i j) (spnBasisXNeg n i j)).add
      (hintL (spnBasisXNeg n i j) (spnBasisX n i j))).add
      (hintL (spnBasisY n i j) (spnBasisYNeg n i j))).add
      (hintL (spnBasisYNeg n i j) (spnBasisY n i j))
  have iRX (i j : Fin n) : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      f η.1 * quatLieActionLeft (spnBasisX n i j) (quatLieActionLeft (spnBasisXNeg n i j) g) η.1 +
      f η.1 * quatLieActionLeft (spnBasisXNeg n i j) (quatLieActionLeft (spnBasisX n i j) g) η.1 +
      f η.1 * quatLieActionLeft (spnBasisY n i j) (quatLieActionLeft (spnBasisYNeg n i j) g) η.1 +
      f η.1 * quatLieActionLeft (spnBasisYNeg n i j) (quatLieActionLeft (spnBasisY n i j) g) η.1)
      μ :=
    (((hintR (spnBasisX n i j) (spnBasisXNeg n i j)).add
      (hintR (spnBasisXNeg n i j) (spnBasisX n i j))).add
      (hintR (spnBasisY n i j) (spnBasisYNeg n i j))).add
      (hintR (spnBasisYNeg n i j) (spnBasisY n i j))
  have iL2_row (i : Fin n) :
      Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          (quatLieActionLeft (spnBasisX n i j) (quatLieActionLeft (spnBasisXNeg n i j) f) η.1 *
            g η.1 +
           quatLieActionLeft (spnBasisXNeg n i j) (quatLieActionLeft (spnBasisX n i j) f) η.1 *
            g η.1 +
           quatLieActionLeft (spnBasisY n i j) (quatLieActionLeft (spnBasisYNeg n i j) f) η.1 *
            g η.1 +
           quatLieActionLeft (spnBasisYNeg n i j) (quatLieActionLeft (spnBasisY n i j) f) η.1 *
            g η.1)) μ :=
    integrable_finsetSum _ fun j _ ↦ iLX i j
  have iR2_row (i : Fin n) :
      Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          (f η.1 * quatLieActionLeft (spnBasisX n i j) (quatLieActionLeft (spnBasisXNeg n i j) g)
            η.1 +
           f η.1 * quatLieActionLeft (spnBasisXNeg n i j) (quatLieActionLeft (spnBasisX n i j) g)
            η.1 +
           f η.1 * quatLieActionLeft (spnBasisY n i j) (quatLieActionLeft (spnBasisYNeg n i j) g)
            η.1 +
           f η.1 * quatLieActionLeft (spnBasisYNeg n i j) (quatLieActionLeft (spnBasisY n i j) g)
            η.1)) μ :=
    integrable_finsetSum _ fun j _ ↦ iRX i j
  have iL2 : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (quatLieActionLeft (spnBasisX n i j) (quatLieActionLeft (spnBasisXNeg n i j) f) η.1 *
          g η.1 +
         quatLieActionLeft (spnBasisXNeg n i j) (quatLieActionLeft (spnBasisX n i j) f) η.1 *
          g η.1 +
         quatLieActionLeft (spnBasisY n i j) (quatLieActionLeft (spnBasisYNeg n i j) f) η.1 *
          g η.1 +
         quatLieActionLeft (spnBasisYNeg n i j) (quatLieActionLeft (spnBasisY n i j) f) η.1 *
          g η.1)) μ :=
    integrable_finsetSum _ fun i _ ↦ iL2_row i
  have iR2 : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (f η.1 * quatLieActionLeft (spnBasisX n i j) (quatLieActionLeft (spnBasisXNeg n i j) g)
          η.1 +
         f η.1 * quatLieActionLeft (spnBasisXNeg n i j) (quatLieActionLeft (spnBasisX n i j) g)
          η.1 +
         f η.1 * quatLieActionLeft (spnBasisY n i j) (quatLieActionLeft (spnBasisYNeg n i j) g)
          η.1 +
         f η.1 * quatLieActionLeft (spnBasisYNeg n i j) (quatLieActionLeft (spnBasisY n i j) g)
          η.1)) μ :=
    integrable_finsetSum _ fun i _ ↦ iR2_row i
  have hLcongr : (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      quatCasimirLeft f η.1 * g η.1) = fun η ↦
      ((∑ i : Fin n, quatLieActionLeft (spnBasisH n i) (quatLieActionLeft (spnBasisH n i) f) η.1 *
          g η.1) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          (quatLieActionLeft (spnBasisX n i j) (quatLieActionLeft (spnBasisXNeg n i j) f) η.1 *
            g η.1 +
           quatLieActionLeft (spnBasisXNeg n i j) (quatLieActionLeft (spnBasisX n i j) f) η.1 *
            g η.1 +
           quatLieActionLeft (spnBasisY n i j) (quatLieActionLeft (spnBasisYNeg n i j) f) η.1 *
            g η.1 +
           quatLieActionLeft (spnBasisYNeg n i j) (quatLieActionLeft (spnBasisY n i j) f) η.1 *
            g η.1))) +
      2 * ∑ i : Fin n,
        (quatLieActionLeft (spnBasisU n i) (quatLieActionLeft (spnBasisUNeg n i) f) η.1 * g η.1 +
         quatLieActionLeft (spnBasisUNeg n i) (quatLieActionLeft (spnBasisU n i) f) η.1 * g η.1) :=
    funext fun η ↦ by
      simp only [quatCasimirLeft_def, add_mul, Finset.sum_mul]
      rw [mul_assoc, Finset.sum_mul]; simp only [add_mul]
  have hRcongr : (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      f η.1 * quatCasimirLeft g η.1) = fun η ↦
      ((∑ i : Fin n, f η.1 * quatLieActionLeft (spnBasisH n i)
          (quatLieActionLeft (spnBasisH n i) g) η.1) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          (f η.1 * quatLieActionLeft (spnBasisX n i j) (quatLieActionLeft (spnBasisXNeg n i j) g)
            η.1 +
           f η.1 * quatLieActionLeft (spnBasisXNeg n i j) (quatLieActionLeft (spnBasisX n i j) g)
            η.1 +
           f η.1 * quatLieActionLeft (spnBasisY n i j) (quatLieActionLeft (spnBasisYNeg n i j) g)
            η.1 +
           f η.1 * quatLieActionLeft (spnBasisYNeg n i j) (quatLieActionLeft (spnBasisY n i j) g)
            η.1))) +
      2 * ∑ i : Fin n,
        (f η.1 * quatLieActionLeft (spnBasisU n i) (quatLieActionLeft (spnBasisUNeg n i) g) η.1 +
         f η.1 * quatLieActionLeft (spnBasisUNeg n i) (quatLieActionLeft (spnBasisU n i) g) η.1) :=
    funext fun η ↦ by
      simp only [quatCasimirLeft_def, mul_add, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hiLH : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      ∑ i : Fin n, quatLieActionLeft (spnBasisH n i) (quatLieActionLeft (spnBasisH n i) f) η.1 *
        g η.1) μ := integrable_finsetSum _ fun _ _ ↦ hintL _ _
  have hiL12 : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      (∑ i : Fin n, quatLieActionLeft (spnBasisH n i) (quatLieActionLeft (spnBasisH n i) f) η.1 *
        g η.1) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (quatLieActionLeft (spnBasisX n i j) (quatLieActionLeft (spnBasisXNeg n i j) f) η.1 *
          g η.1 +
         quatLieActionLeft (spnBasisXNeg n i j) (quatLieActionLeft (spnBasisX n i j) f) η.1 *
          g η.1 +
         quatLieActionLeft (spnBasisY n i j) (quatLieActionLeft (spnBasisYNeg n i j) f) η.1 *
          g η.1 +
         quatLieActionLeft (spnBasisYNeg n i j) (quatLieActionLeft (spnBasisY n i j) f) η.1 *
          g η.1))) μ := hiLH.add iL2
  have hiLU_term (i : Fin n) :
      Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        quatLieActionLeft (spnBasisU n i) (quatLieActionLeft (spnBasisUNeg n i) f) η.1 * g η.1 +
        quatLieActionLeft (spnBasisUNeg n i) (quatLieActionLeft (spnBasisU n i) f) η.1 * g η.1)
        μ := (hintL _ _).add (hintL _ _)
  have hiLU : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      2 * ∑ i : Fin n,
        (quatLieActionLeft (spnBasisU n i) (quatLieActionLeft (spnBasisUNeg n i) f) η.1 * g η.1 +
         quatLieActionLeft (spnBasisUNeg n i) (quatLieActionLeft (spnBasisU n i) f) η.1 * g η.1))
        μ := (integrable_finsetSum _ fun i _ ↦ hiLU_term i).const_mul _
  have hiRH : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      ∑ i : Fin n, f η.1 * quatLieActionLeft (spnBasisH n i)
        (quatLieActionLeft (spnBasisH n i) g) η.1) μ := integrable_finsetSum _ fun _ _ ↦ hintR _ _
  have hiR12 : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      (∑ i : Fin n, f η.1 * quatLieActionLeft (spnBasisH n i)
        (quatLieActionLeft (spnBasisH n i) g) η.1) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (f η.1 * quatLieActionLeft (spnBasisX n i j) (quatLieActionLeft (spnBasisXNeg n i j) g)
          η.1 +
         f η.1 * quatLieActionLeft (spnBasisXNeg n i j) (quatLieActionLeft (spnBasisX n i j) g)
          η.1 +
         f η.1 * quatLieActionLeft (spnBasisY n i j) (quatLieActionLeft (spnBasisYNeg n i j) g)
          η.1 +
         f η.1 * quatLieActionLeft (spnBasisYNeg n i j) (quatLieActionLeft (spnBasisY n i j) g)
          η.1))) μ := hiRH.add iR2
  have hiRU_term (i : Fin n) :
      Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        f η.1 * quatLieActionLeft (spnBasisU n i) (quatLieActionLeft (spnBasisUNeg n i) g) η.1 +
        f η.1 * quatLieActionLeft (spnBasisUNeg n i) (quatLieActionLeft (spnBasisU n i) g) η.1)
        μ := (hintR _ _).add (hintR _ _)
  have hiRU : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      2 * ∑ i : Fin n,
        (f η.1 * quatLieActionLeft (spnBasisU n i) (quatLieActionLeft (spnBasisUNeg n i) g) η.1 +
         f η.1 * quatLieActionLeft (spnBasisUNeg n i) (quatLieActionLeft (spnBasisU n i) g) η.1))
        μ := (integrable_finsetSum _ fun i _ ↦ hiRU_term i).const_mul _
  rw [hLcongr, hRcongr,
    integral_add hiL12 hiLU, integral_add hiLH iL2,
    integral_add hiR12 hiRU, integral_add hiRH iR2,
    integral_finsetSum _ fun _ _ ↦ hintL _ _, integral_finsetSum _ fun _ _ ↦ hintR _ _,
    integral_finsetSum _ fun i _ ↦ iL2_row i,
    integral_finsetSum _ fun i _ ↦ iR2_row i,
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ hiLU_term i,
    integral_finsetSum _ fun i _ ↦ hiRU_term i]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg (2 * ·) ?_)
  · exact Finset.sum_congr rfl fun i _ ↦ integral_quatLieActionLeft2_mul
      (spnBasisH_mem_sp n i) (spnBasisH_mem_sp n i) hs hS hf hg
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ iLX i j, integral_finsetSum _ fun j _ ↦ iRX i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hX := hPair _ _ (spnBasisX_mem_sp n i j) (spnBasisXNeg_mem_sp n i j)
    have hY := hPair _ _ (spnBasisY_mem_sp n i j) (spnBasisYNeg_mem_sp n i j)
    have iL3 : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        quatLieActionLeft (spnBasisX n i j) (quatLieActionLeft (spnBasisXNeg n i j) f) η.1 *
          g η.1 +
        quatLieActionLeft (spnBasisXNeg n i j) (quatLieActionLeft (spnBasisX n i j) f) η.1 *
          g η.1 +
        quatLieActionLeft (spnBasisY n i j) (quatLieActionLeft (spnBasisYNeg n i j) f) η.1 *
          g η.1) μ := ((hintL _ _).add (hintL _ _)).add (hintL _ _)
    have iL2' : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        quatLieActionLeft (spnBasisX n i j) (quatLieActionLeft (spnBasisXNeg n i j) f) η.1 *
          g η.1 +
        quatLieActionLeft (spnBasisXNeg n i j) (quatLieActionLeft (spnBasisX n i j) f) η.1 *
          g η.1) μ := (hintL _ _).add (hintL _ _)
    have iR3 : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        f η.1 * quatLieActionLeft (spnBasisX n i j) (quatLieActionLeft (spnBasisXNeg n i j) g)
          η.1 +
        f η.1 * quatLieActionLeft (spnBasisXNeg n i j) (quatLieActionLeft (spnBasisX n i j) g)
          η.1 +
        f η.1 * quatLieActionLeft (spnBasisY n i j) (quatLieActionLeft (spnBasisYNeg n i j) g)
          η.1) μ := ((hintR _ _).add (hintR _ _)).add (hintR _ _)
    have iR2' : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        f η.1 * quatLieActionLeft (spnBasisX n i j) (quatLieActionLeft (spnBasisXNeg n i j) g)
          η.1 +
        f η.1 * quatLieActionLeft (spnBasisXNeg n i j) (quatLieActionLeft (spnBasisX n i j) g)
          η.1) μ := (hintR _ _).add (hintR _ _)
    rw [integral_add iL3 (hintL _ _), integral_add iL2' (hintL _ _),
      integral_add (hintL _ _) (hintL _ _),
      integral_add iR3 (hintR _ _), integral_add iR2' (hintR _ _),
      integral_add (hintR _ _) (hintR _ _), add_assoc, add_assoc]
    rw [integral_add (hintL _ _) (hintL _ _), integral_add (hintR _ _) (hintR _ _)] at hX hY
    linear_combination hX + hY
  · exact Finset.sum_congr rfl fun i _ ↦ hPair (spnBasisU n i) (spnBasisUNeg n i)
      (spnBasisU_mem_sp n i) (spnBasisUNeg_mem_sp n i)

/-- Bilinear symmetry of $\Delta^R$ on $S^{4n-1}$:
$\int_{S^{4n-1}} (\Delta^R f)\,g\,d\sigma = \int_{S^{4n-1}} f\,(\Delta^R g)\,d\sigma$. -/
theorem integral_quatCasimirRight_mul_eq {n : ℕ} {s : Set (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])}
    (hs : IsOpen s) (hS : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ⊆ s)
    {f g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    (hf : ContDiffOn ℝ 2 f s) (hg : ContDiffOn ℝ 2 g s) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1, quatCasimirRight f η.1 * g η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) =
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1, f η.1 * quatCasimirRight g η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])
  have hCplx (N : Matrix (Fin 2) (Fin 2) ℂ) (hN : N ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      {u v : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
      (hu : ContDiffOn ℝ 1 u s) (hv : ContDiffOn ℝ 1 v s) :
      ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
        quatLieActionRight N u η.1 * v η.1 ∂μ =
      -∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
        u η.1 * quatLieActionRight N v η.1 ∂μ := by
    obtain ⟨Y₁, Y₂, hY₁, hY₂, rfl⟩ := sl2Basis_decomp hN
    have hintL (Y : ℍ[ℝ]) : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        quatLieActionRight (quatToComplexMatrix Y) u η.1 * v η.1) μ :=
      integrable_sphere_continuousOn
        (((contDiffOn_quatLieActionRight (quatToComplexMatrix Y) hs (k := 0) hu).continuousOn.mono
          hS).mul (hv.continuousOn.mono hS))
    have hintR (Y : ℍ[ℝ]) : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        u η.1 * quatLieActionRight (quatToComplexMatrix Y) v η.1) μ :=
      integrable_sphere_continuousOn ((hu.continuousOn.mono hS).mul
        ((contDiffOn_quatLieActionRight (quatToComplexMatrix Y) hs (k := 0) hv).continuousOn.mono
          hS))
    have hLcongr : (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        quatLieActionRight (quatToComplexMatrix Y₁ + Complex.I • quatToComplexMatrix Y₂) u η.1 *
          v η.1) = fun η ↦ quatLieActionRight (quatToComplexMatrix Y₁) u η.1 * v η.1 +
          Complex.I * (quatLieActionRight (quatToComplexMatrix Y₂) u η.1 * v η.1) :=
      funext fun η ↦ by
        rw [quatLieActionRight_add_left, quatLieActionRight_smul_left]; ring
    have hRcongr : (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        u η.1 * quatLieActionRight (quatToComplexMatrix Y₁ + Complex.I • quatToComplexMatrix Y₂)
          v η.1) = fun η ↦ u η.1 * quatLieActionRight (quatToComplexMatrix Y₁) v η.1 +
          Complex.I * (u η.1 * quatLieActionRight (quatToComplexMatrix Y₂) v η.1) :=
      funext fun η ↦ by
        rw [quatLieActionRight_add_left, quatLieActionRight_smul_left]; ring
    rw [hLcongr, hRcongr, integral_add (hintL Y₁) ((hintL Y₂).const_mul _),
      integral_add (hintR Y₁) ((hintR Y₂).const_mul _), integral_const_mul, integral_const_mul,
      integral_quatLieActionRight_mul_eq_neg hY₁ hs hS hu hv,
      integral_quatLieActionRight_mul_eq_neg hY₂ hs hS hu hv]; ring
  have hStep (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : A ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (hB : B ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
      ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
        quatLieActionRight A (quatLieActionRight B f) η.1 * g η.1 ∂μ =
      ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
        f η.1 * quatLieActionRight B (quatLieActionRight A g) η.1 ∂μ := by
    rw [hCplx A hA (contDiffOn_quatLieActionRight B hs (k := 1) hf) (hg.of_le (by decide)),
      hCplx B hB (hf.of_le (by decide)) (contDiffOn_quatLieActionRight A hs (k := 1) hg), neg_neg]
  have hintL (A B : Matrix (Fin 2) (Fin 2) ℂ) :
      Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        quatLieActionRight A (quatLieActionRight B f) η.1 * g η.1) μ :=
    integrable_sphere_continuousOn (((contDiffOn_quatLieActionRight A hs (k := 0)
      (contDiffOn_quatLieActionRight B hs (k := 1) hf)).continuousOn.mono hS).mul
      (hg.continuousOn.mono hS))
  have hintR (A B : Matrix (Fin 2) (Fin 2) ℂ) :
      Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        f η.1 * quatLieActionRight A (quatLieActionRight B g) η.1) μ :=
    integrable_sphere_continuousOn ((hf.continuousOn.mono hS).mul
      ((contDiffOn_quatLieActionRight A hs (k := 0)
        (contDiffOn_quatLieActionRight B hs (k := 1) hg)).continuousOn.mono hS))
  have hLcongr : (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      quatCasimirRight f η.1 * g η.1) = fun η ↦
      quatLieActionRight sl2BasisH (quatLieActionRight sl2BasisH f) η.1 * g η.1 +
        2 * (quatLieActionRight sl2BasisU (quatLieActionRight sl2BasisUNeg f) η.1 * g η.1 +
          quatLieActionRight sl2BasisUNeg (quatLieActionRight sl2BasisU f) η.1 * g η.1) :=
    funext fun η ↦ by simp only [quatCasimirRight_def]; ring
  have hRcongr : (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      f η.1 * quatCasimirRight g η.1) = fun η ↦
      f η.1 * quatLieActionRight sl2BasisH (quatLieActionRight sl2BasisH g) η.1 +
        2 * (f η.1 * quatLieActionRight sl2BasisU (quatLieActionRight sl2BasisUNeg g) η.1 +
          f η.1 * quatLieActionRight sl2BasisUNeg (quatLieActionRight sl2BasisU g) η.1) :=
    funext fun η ↦ by simp only [quatCasimirRight_def]; ring
  have hiLU : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      2 * (quatLieActionRight sl2BasisU (quatLieActionRight sl2BasisUNeg f) η.1 * g η.1 +
        quatLieActionRight sl2BasisUNeg (quatLieActionRight sl2BasisU f) η.1 * g η.1)) μ :=
    ((hintL _ _).add (hintL _ _)).const_mul _
  have hiRU : Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      2 * (f η.1 * quatLieActionRight sl2BasisU (quatLieActionRight sl2BasisUNeg g) η.1 +
        f η.1 * quatLieActionRight sl2BasisUNeg (quatLieActionRight sl2BasisU g) η.1)) μ :=
    ((hintR _ _).add (hintR _ _)).const_mul _
  rw [hLcongr, hRcongr, integral_add (hintL _ _) hiLU, integral_add (hintR _ _) hiRU,
    integral_const_mul, integral_const_mul,
    integral_add (hintL _ _) (hintL _ _), integral_add (hintR _ _) (hintR _ _),
    hStep sl2BasisH sl2BasisH sl2BasisH_mem_sl sl2BasisH_mem_sl,
    hStep sl2BasisU sl2BasisUNeg sl2BasisU_mem_sl sl2BasisUNeg_mem_sl,
    hStep sl2BasisUNeg sl2BasisU sl2BasisUNeg_mem_sl sl2BasisU_mem_sl]; ring

private lemma star_quatWirtinger {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    star (quatWirtinger f q A A') =
      match A, A' with
      | Sum.inl i, ⟨0, _⟩ => quatWirtinger (fun x ↦ star (f x)) q (Sum.inr i) 1
      | Sum.inl i, ⟨1, _⟩ => -quatWirtinger (fun x ↦ star (f x)) q (Sum.inr i) 0
      | Sum.inr i, ⟨0, _⟩ => -quatWirtinger (fun x ↦ star (f x)) q (Sum.inl i) 1
      | Sum.inr i, ⟨1, _⟩ => quatWirtinger (fun x ↦ star (f x)) q (Sum.inl i) 0 := by
  have hfd (v) : star (fderiv ℝ f q v) = fderiv ℝ (fun x ↦ star (f x)) q v := by
    rw [fderiv_star]; rfl
  rcases A with i | i <;> rcases fin2_eq A' with rfl | rfl <;>
    · simp only [quatWirtinger_def, star_mul', star_add, star_sub, star_neg, star_div₀, star_one,
        star_ofNat, hfd]
      refine Complex.ext ?_ ?_ <;> simp <;> ring

private lemma star_quatEuler {n : ℕ} (A' : Fin 2)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    star (quatEuler A' f q) = quatEuler (1 - A') (fun x ↦ star (f x)) q := by
  rcases fin2_eq A' with rfl | rfl <;>
    · simp only [quatEuler_def, Fintype.sum_sum_type, star_add, star_sum, star_mul',
        star_quatWirtinger, sub_zero, sub_self]
      rw [add_comm]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ by refine Complex.ext ?_ ?_ <;> simp <;> ring)
        (Finset.sum_congr rfl fun _ _ ↦ by refine Complex.ext ?_ ?_ <;> simp <;> ring)

private lemma star_quatSympD {n : ℕ} {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f q) :
    star (quatSympD f q) = quatSympD (fun x ↦ star (f x)) q := by
  have h2' : ContDiffAt ℝ 2 (fun x ↦ star (f x)) q :=
    Complex.conjCLE.contDiff.contDiffAt.comp q hf
  have hsw (C D : Fin n ⊕ Fin n) :
      quatWirtinger (fun x ↦ quatWirtinger (fun y ↦ star (f y)) x C 0) q D 1 =
      quatWirtinger (fun x ↦ quatWirtinger (fun y ↦ star (f y)) x D 1) q C 0 :=
    quatWirtinger_comm h2' D C 1 0
  have hTerm (A B : Fin n ⊕ Fin n) :
      star (quatComplexCoord n q (A, 1) * quatComplexCoord n q (B, 0) *
        quatWirtinger (fun x ↦ quatWirtinger f x B 1) q A 0) =
      quatComplexCoord n q (B.swap, 1) * quatComplexCoord n q (A.swap, 0) *
        quatWirtinger (fun x ↦ quatWirtinger (fun y ↦ star (f y)) x A.swap 1) q B.swap 0 := by
    have hinl1 (i : Fin n) : star (quatComplexCoord n q (Sum.inl i, 1)) =
        -quatComplexCoord n q (Sum.inr i, 0) := by simp [Complex.ext_iff]
    have hinl0 (i : Fin n) : star (quatComplexCoord n q (Sum.inl i, 0)) =
        quatComplexCoord n q (Sum.inr i, 1) := by simp [Complex.ext_iff]
    have hinr1 (i : Fin n) : star (quatComplexCoord n q (Sum.inr i, 1)) =
        quatComplexCoord n q (Sum.inl i, 0) := by simp [Complex.ext_iff]
    have hinr0 (i : Fin n) : star (quatComplexCoord n q (Sum.inr i, 0)) =
        -quatComplexCoord n q (Sum.inl i, 1) := by simp [Complex.ext_iff]
    rcases A with i | i <;> rcases B with j | j
    · simp only [star_mul', star_quatWirtinger, quatWirtinger_neg, Sum.swap_inl]
      rw [hinl1, hinl0, hsw (Sum.inr j) (Sum.inr i)]; ring
    · simp only [star_mul', star_quatWirtinger, Sum.swap_inl, Sum.swap_inr]
      rw [hinl1, hinr0, hsw (Sum.inl j) (Sum.inr i)]; ring
    · simp only [star_mul', star_quatWirtinger, quatWirtinger_neg, Sum.swap_inl, Sum.swap_inr]
      rw [hinr1, hinl0, hsw (Sum.inr j) (Sum.inl i)]; ring
    · simp only [star_mul', star_quatWirtinger, Sum.swap_inr]
      rw [hinr1, hinr0, hsw (Sum.inl j) (Sum.inl i)]; ring
  rw [quatSympD_def, quatSympD_def, star_sum]
  simp_rw [star_sum, hTerm]
  refine Finset.sum_comm.trans ?_
  have h1 (B : Fin n ⊕ Fin n) : (∑ A : Fin n ⊕ Fin n, quatComplexCoord n q (B.swap, 1) *
      quatComplexCoord n q (A.swap, 0) *
        quatWirtinger (fun x ↦ quatWirtinger (fun y ↦ star (f y)) x A.swap 1) q B.swap 0) =
      ∑ A : Fin n ⊕ Fin n, quatComplexCoord n q (B.swap, 1) * quatComplexCoord n q (A, 0) *
        quatWirtinger (fun x ↦ quatWirtinger (fun y ↦ star (f y)) x A 1) q B.swap 0 := by
    simpa [Equiv.sumComm_apply] using Equiv.sum_comp (Equiv.sumComm (Fin n) (Fin n)) fun A ↦
      quatComplexCoord n q (B.swap, 1) * quatComplexCoord n q (A, 0) *
        quatWirtinger (fun x ↦ quatWirtinger (fun y ↦ star (f y)) x A 1) q B.swap 0
  simp_rw [h1]
  simpa [Equiv.sumComm_apply] using Equiv.sum_comp (Equiv.sumComm (Fin n) (Fin n))
    fun B ↦ ∑ A : Fin n ⊕ Fin n, quatComplexCoord n q (B, 1) * quatComplexCoord n q (A, 0) *
      quatWirtinger (fun x ↦ quatWirtinger (fun y ↦ star (f y)) x A 1) q B 0

/-- Conjugation equivariance of the $\mathrm{Sp}(1)$ Casimir operator:
$\overline{\Delta^R f} = \Delta^R \overline{f}$. -/
theorem star_quatCasimirRight {n : ℕ} {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f q) :
    star (quatCasimirRight f q) = quatCasimirRight (fun x ↦ star (f x)) q := by
  have h2' : ContDiffAt ℝ 2 (fun x ↦ star (f x)) q :=
    Complex.conjCLE.contDiff.contDiffAt.comp q hf
  have hE0 : (fun x ↦ star (quatEuler 0 f x)) = quatEuler 1 (fun y ↦ star (f y)) :=
    funext fun x ↦ by rw [star_quatEuler]; simp
  have hE1 : (fun x ↦ star (quatEuler 1 f x)) = quatEuler 0 (fun y ↦ star (f y)) :=
    funext fun x ↦ by rw [star_quatEuler]; simp
  have hs0 : star (quatEuler 0 (quatEuler 0 f) q) =
      quatEuler 1 (quatEuler 1 (fun y ↦ star (f y))) q := by rw [star_quatEuler, ← hE0]; rfl
  have hs01 : star (quatEuler 0 (quatEuler 1 f) q) =
      quatEuler 1 (quatEuler 0 (fun y ↦ star (f y))) q := by rw [star_quatEuler, ← hE1]; rfl
  have hs10 : star (quatEuler 1 (quatEuler 0 f) q) =
      quatEuler 0 (quatEuler 1 (fun y ↦ star (f y))) q := by rw [star_quatEuler, ← hE0]; rfl
  have hs11 : star (quatEuler 1 (quatEuler 1 f) q) =
      quatEuler 0 (quatEuler 0 (fun y ↦ star (f y))) q := by rw [star_quatEuler, ← hE1]; rfl
  rw [quatCasimirRight_eq hf, quatCasimirRight_eq h2']
  simp only [star_add, star_sub, star_mul', star_ofNat, star_quatSympD hf, hs0, hs01, hs10, hs11,
    star_quatEuler, sub_zero, sub_self]; ring

/-- Conjugation equivariance of the $\mathrm{Sp}(n)$ Casimir operator:
$\overline{\Delta^L f} = \Delta^L \overline{f}$. -/
theorem star_quatCasimirLeft {n : ℕ} {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f q) :
    star (quatCasimirLeft f q) = quatCasimirLeft (fun x ↦ star (f x)) q := by
  have h2' : ContDiffAt ℝ 2 (fun x ↦ star (f x)) q :=
    Complex.conjCLE.contDiff.contDiffAt.comp q hf
  have hE0 : (fun x ↦ star (quatEuler 0 f x)) = quatEuler 1 (fun y ↦ star (f y)) :=
    funext fun x ↦ by rw [star_quatEuler]; simp
  have hE1 : (fun x ↦ star (quatEuler 1 f x)) = quatEuler 0 (fun y ↦ star (f y)) :=
    funext fun x ↦ by rw [star_quatEuler]; simp
  have hs00 : star (quatEuler 0 (quatEuler 0 f) q) =
      quatEuler 1 (quatEuler 1 (fun y ↦ star (f y))) q := by rw [star_quatEuler, ← hE0]; rfl
  have hs11 : star (quatEuler 1 (quatEuler 1 f) q) =
      quatEuler 0 (quatEuler 0 (fun y ↦ star (f y))) q := by rw [star_quatEuler, ← hE1]; rfl
  have hΔ : star (Δ f q) = Δ (fun x ↦ star (f x)) q := by
    have hre := hf.laplacian_CLM_comp_left (l := Complex.reCLM)
    have hre' := h2'.laplacian_CLM_comp_left (l := Complex.reCLM)
    have him' := h2'.laplacian_CLM_comp_left (l := Complex.imCLM)
    have hnim := hf.laplacian_CLM_comp_left (l := -Complex.imCLM)
    have hre_eq : (Complex.reCLM ∘ fun x ↦ star (f x)) = (Complex.reCLM ∘ f) :=
      funext fun x ↦ by simp
    have him_eq : (Complex.imCLM ∘ fun x ↦ star (f x)) = ((-Complex.imCLM) ∘ f) :=
      funext fun x ↦ by simp
    refine Complex.ext ?_ ?_
    · calc (star (Δ f q)).re = (Complex.reCLM ∘ Δ f) q := rfl
        _ = Δ (Complex.reCLM ∘ f) q := hre.symm
        _ = Δ (Complex.reCLM ∘ fun x ↦ star (f x)) q := by rw [hre_eq]
        _ = (Complex.reCLM ∘ Δ (fun x ↦ star (f x))) q := hre'
        _ = (Δ (fun x ↦ star (f x)) q).re := rfl
    · calc (star (Δ f q)).im = ((-Complex.imCLM) ∘ Δ f) q := rfl
        _ = Δ ((-Complex.imCLM) ∘ f) q := hnim.symm
        _ = Δ (Complex.imCLM ∘ fun x ↦ star (f x)) q := by rw [him_eq]
        _ = (Complex.imCLM ∘ Δ (fun x ↦ star (f x))) q := him'
        _ = (Δ (fun x ↦ star (f x)) q).im := rfl
  rw [quatCasimirLeft_eq hf, quatCasimirLeft_eq h2']
  simp only [star_add, star_mul', star_neg, star_div₀, RCLike.star_def, Complex.conj_ofReal,
    star_ofNat, star_natCast, hΔ, star_quatSympD hf, hs00, hs11, star_quatEuler, sub_zero, sub_self]
  ring

/-- $L^2(S^{4n-1})$ Hermitian self-adjointness of $\Delta^L$:
$\int_{S^{4n-1}} \overline{\Delta^L f}\,g\,d\sigma =
\int_{S^{4n-1}} \overline{f}\,(\Delta^L g)\,d\sigma$. -/
theorem integral_star_quatCasimirLeft_mul_eq {n : ℕ} {s : Set (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])}
    (hs : IsOpen s) (hS : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ⊆ s)
    {f g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    (hf : ContDiffOn ℝ 2 f s) (hg : ContDiffOn ℝ 2 g s) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1, star (quatCasimirLeft f η.1) * g η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) =
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1, star (f η.1) * quatCasimirLeft g η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) := by
  have hf' : ContDiffOn ℝ 2 (fun x ↦ star (f x)) s := Complex.conjCLE.contDiff.comp_contDiffOn hf
  have hcongr : (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      star (quatCasimirLeft f η.1) * g η.1) =
      fun η ↦ quatCasimirLeft (fun x ↦ star (f x)) η.1 * g η.1 :=
    funext fun η ↦ by rw [star_quatCasimirLeft (hf.contDiffAt (hs.mem_nhds (hS η.2)))]
  rw [hcongr]
  exact integral_quatCasimirLeft_mul_eq hs hS hf' hg

/-- $L^2(S^{4n-1})$ Hermitian self-adjointness of $\Delta^R$:
$\int_{S^{4n-1}} \overline{\Delta^R f}\,g\,d\sigma =
\int_{S^{4n-1}} \overline{f}\,(\Delta^R g)\,d\sigma$. -/
theorem integral_star_quatCasimirRight_mul_eq {n : ℕ} {s : Set (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])}
    (hs : IsOpen s) (hS : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ⊆ s)
    {f g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    (hf : ContDiffOn ℝ 2 f s) (hg : ContDiffOn ℝ 2 g s) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      star (quatCasimirRight f η.1) * g η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) =
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      star (f η.1) * quatCasimirRight g η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) := by
  have hf' : ContDiffOn ℝ 2 (fun x ↦ star (f x)) s := Complex.conjCLE.contDiff.comp_contDiffOn hf
  have hcongr : (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      star (quatCasimirRight f η.1) * g η.1) =
      fun η ↦ quatCasimirRight (fun x ↦ star (f x)) η.1 * g η.1 :=
    funext fun η ↦ by rw [star_quatCasimirRight (hf.contDiffAt (hs.mem_nhds (hS η.2)))]
  rw [hcongr]
  exact integral_quatCasimirRight_mul_eq hs hS hf' hg

end OneParameterAndIBP

end PaperLib.Quaternion
