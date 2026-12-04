/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejWirtinger

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Quadratic Kähler Normal Coordinates for Yau's $C^2$ Estimate

Holomorphic coordinate transformations and quadratic Kähler normal coordinates for Yau's 1978
second-order Laplacian estimate on `Fin n → ℂ`:
1. Affine operator-norm bounds, holomorphic Wirtinger chain rules, and matrix congruence lemmas
   (`trace_conj_inv_mul`, `contDiffAt_matrix_inv_entry`, `eq_of_hermitian_quad_re_eq`).
2. Construction of quadratic holomorphic Kähler normal coordinates normalizing `ĝ(0) = 1`,
   `Dĝ(0) = 0`, `ĝ'(0) = diag(lam)` and deducing Yau's local-maximum inequality in general
   holomorphic coordinates in both exact-trace form (`yau_normal_coords_ineq_trace`) and
   Hessian-norm form (`yau_normal_coords_ineq`).
-/

noncomputable section

open Complex Filter Matrix Metric Set Topology TauCeti TauCeti.YauCalc
open scoped ComplexConjugate ComplexOrder ContDiff

namespace PaperLib.Geometry.ComplexGeometricAnalysis

/-! ### Part 1: Affine pullbacks, operator-norm bounds, and holomorphic chain rules -/

section AffineAndHolomorphic

variable {n : ℕ}

/-- Complex Jacobian matrix `(JΦ w) p q = (fderiv ℂ Φ w (eVec q)) p` of a map
`Φ : (Fin n → ℂ) → (Fin n → ℂ)`. -/
private def jacMat (Φ : (Fin n → ℂ) → (Fin n → ℂ)) (w : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun p q ↦ fderiv ℂ Φ w (eVec q) p

private lemma norm_eVec_le_one (k : Fin n) : ‖(eVec k : Fin n → ℂ)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; by_cases hi : i = k <;> simp [hi]

private lemma norm_I_smul_eVec_le_one (k : Fin n) : ‖Complex.I • (eVec k : Fin n → ℂ)‖ ≤ 1 := by
  rw [norm_smul, Complex.norm_I, one_mul]; exact norm_eVec_le_one k

private lemma quad_mulVec (Q A : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℂ) :
    star (Q *ᵥ v) ⬝ᵥ (A *ᵥ (Q *ᵥ w)) = star v ⬝ᵥ ((Qᴴ * A * Q) *ᵥ w) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Congruence invariance of `tr(A⁻¹ B)` under nonsingular conjugation `A ↦ Jᴴ A J`. -/
public lemma trace_conj_inv_mul {J A B : Matrix (Fin n) (Fin n) ℂ}
    (hJ : J.det ≠ 0) (hA : A.det ≠ 0) :
    ((Jᴴ * A * J)⁻¹ * (Jᴴ * B * J)).trace = (A⁻¹ * B).trace := by
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hJHu : IsUnit Jᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hJ)
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hinv : (Jᴴ * A * J)⁻¹ = J⁻¹ * A⁻¹ * (Jᴴ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc Jᴴ * A * J * (J⁻¹ * A⁻¹ * (Jᴴ)⁻¹)
        = Jᴴ * (A * ((J * J⁻¹) * A⁻¹)) * (Jᴴ)⁻¹ := by simp [Matrix.mul_assoc]
      _ = Jᴴ * (A * A⁻¹) * (Jᴴ)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hJu, Matrix.one_mul]
      _ = Jᴴ * (Jᴴ)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hAu, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ hJHu
  rw [hinv]
  calc (J⁻¹ * A⁻¹ * (Jᴴ)⁻¹ * (Jᴴ * B * J)).trace
      = (J⁻¹ * (A⁻¹ * (((Jᴴ)⁻¹ * Jᴴ) * B) * J)).trace := by simp [Matrix.mul_assoc]
    _ = (J⁻¹ * (A⁻¹ * B * J)).trace := by rw [Matrix.nonsing_inv_mul _ hJHu, Matrix.one_mul]
    _ = ((A⁻¹ * B * J) * J⁻¹).trace := Matrix.trace_mul_comm _ _
    _ = (A⁻¹ * B).trace := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJu, Matrix.mul_one]

private lemma contDiffAt_finset_prod' {ι : Type*} {m : ℕ} (s : Finset ι)
    {f : ι → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ m (f i) z) :
    ContDiffAt ℝ m (fun y ↦ ∏ i ∈ s, f i y) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffAt_const (c := (1 : ℂ)))
  | insert a s ha ih =>
      have heq : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y := by
        funext y; exact Finset.prod_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_det' {m : ℕ} {M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {z : Fin n → ℂ} (hM : ∀ i j, ContDiffAt ℝ m (fun y ↦ M y i j) z) :
    ContDiffAt ℝ m (fun y ↦ (M y).det) z := by
  have heq : (fun y ↦ (M y).det) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M y (σ i) i := by
    funext y; exact Matrix.det_apply' (M y)
  rw [heq]
  exact ContDiffAt.sum fun σ _ ↦
    contDiffAt_const.mul (contDiffAt_finset_prod' Finset.univ fun i _ ↦ hM (σ i) i)

/-- Entrywise `C^m` smoothness of the matrix inverse `M⁻¹` where `det (M z) ≠ 0`. -/
public lemma contDiffAt_matrix_inv_entry {m : ℕ} {M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {z : Fin n → ℂ} (hM : ∀ i j, ContDiffAt ℝ m (fun y ↦ M y i j) z) (hdet : (M z).det ≠ 0) :
    ∀ i j, ContDiffAt ℝ m (fun y ↦ (M y)⁻¹ i j) z := by
  intro i j
  have heq : (fun y ↦ (M y)⁻¹ i j) = fun y ↦ (M y).det⁻¹ * (M y).adjugate i j := by
    funext y; simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  refine ((contDiffAt_det' hM).inv hdet).mul ?_
  have hadj : (fun y ↦ (M y).adjugate i j) =
      fun y ↦ (M y).updateRow j (Pi.single i 1) |>.det := by
    funext y; exact Matrix.adjugate_apply _ _ _
  rw [hadj]
  refine contDiffAt_det' fun r s ↦ ?_
  by_cases hr : r = j
  · subst hr; simp only [Matrix.updateRow_self]; exact contDiffAt_const
  · simp only [Matrix.updateRow_ne hr]; exact hM r s

/-- Operator norm bound on the linear map `v ↦ Q *ᵥ v` when `Qᴴ * A * Q = 1` and `A` has a
uniform lower Hermitian bound `c_low > 0`. -/
private lemma opNorm_mulVec_le_of_posDef_conj {A Q : Matrix (Fin n) (Fin n) ℂ} {c_low : ℝ}
    (hc : 0 < c_low) (hQA : Qᴴ * A * Q = 1)
    (hlow : ∀ v : Fin n → ℂ, c_low * ∑ j : Fin n, ‖v j‖ ^ 2 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) :
    ‖(Q.mulVecLin.toContinuousLinearMap).restrictScalars ℝ‖ ≤ Real.sqrt ((n : ℝ) / c_low) := by
  let L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := (Q.mulVecLin.toContinuousLinearMap).restrictScalars ℝ
  refine L.opNorm_le_bound (Real.sqrt_nonneg _) fun w ↦ ?_
  have hquad : (star (Q *ᵥ w) ⬝ᵥ (A *ᵥ (Q *ᵥ w))).re = ∑ j : Fin n, ‖w j‖ ^ 2 := by
    rw [quad_mulVec, hQA, Matrix.one_mulVec]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsum_w : ∑ j : Fin n, ‖w j‖ ^ 2 ≤ (n : ℝ) * ‖w‖ ^ 2 := by
    calc ∑ j : Fin n, ‖w j‖ ^ 2
        ≤ ∑ _j : Fin n, ‖w‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w j) 2
      _ = (n : ℝ) * ‖w‖ ^ 2 := by simp
  have hsum_Qw : ∑ j : Fin n, ‖(Q *ᵥ w) j‖ ^ 2 ≤ ((n : ℝ) / c_low) * ‖w‖ ^ 2 := by
    have h1 := (hlow (Q *ᵥ w)).trans (hquad.le.trans hsum_w)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  intro i
  have hsq : ‖(Q *ᵥ w) i‖ ^ 2 ≤ (Real.sqrt ((n : ℝ) / c_low) * ‖w‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg n) hc.le)]
    exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(Q *ᵥ w) j‖) (Finset.mem_univ i)).trans
      hsum_Qw
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Entry bound `‖Q a b‖ ≤ ‖Q_lin‖`. -/
private lemma norm_matrix_entry_le_opNorm (Q : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    ‖Q a b‖ ≤ ‖(Q.mulVecLin.toContinuousLinearMap).restrictScalars ℝ‖ := by
  let L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := (Q.mulVecLin.toContinuousLinearMap).restrictScalars ℝ
  have hent : (L (eVec b)) a = Q a b := by
    simp [L, Matrix.mulVec, dotProduct, eVec_def, Pi.single_apply]
  rw [← hent]
  exact (norm_le_pi_norm (L (eVec b)) a).trans
    ((L.le_opNorm (eVec b)).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_eVec_le_one b)))

/-- First Wirtinger derivative bound under an affine map `L(ζ) = z₀ + L₀ ζ`. -/
private lemma norm_wDel_comp_affine_le {F : (Fin n → ℂ) → ℂ} {z₀ : Fin n → ℂ}
    (hF : DifferentiableAt ℝ F z₀) (L₀ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (r : Fin n) :
    ‖wDel r (fun ζ ↦ F (z₀ + L₀ ζ)) 0‖ ≤ ‖fderiv ℝ F z₀‖ * ‖L₀‖ := by
  have hL : HasFDerivAt (fun ζ : Fin n → ℂ ↦ z₀ + L₀ ζ) L₀ 0 := by
    simpa using (hasFDerivAt_const z₀ (0 : Fin n → ℂ)).add L₀.hasFDerivAt
  have hcomp : fderiv ℝ (fun ζ ↦ F (z₀ + L₀ ζ)) 0 = (fderiv ℝ F z₀).comp L₀ := by
    have hF0 : HasFDerivAt F (fderiv ℝ F z₀) (z₀ + L₀ 0) := by simpa using hF.hasFDerivAt
    exact (hF0.comp (0 : Fin n → ℂ) hL).fderiv
  rw [wDel_def, hcomp]
  have hb (v : Fin n → ℂ) (hv : ‖v‖ ≤ 1) : ‖((fderiv ℝ F z₀).comp L₀) v‖ ≤ ‖fderiv ℝ F z₀‖ * ‖L₀‖ :=
    calc ‖fderiv ℝ F z₀ (L₀ v)‖ ≤ ‖fderiv ℝ F z₀‖ * ‖L₀ v‖ := (fderiv ℝ F z₀).le_opNorm _
      _ ≤ ‖fderiv ℝ F z₀‖ * (‖L₀‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (L₀.le_opNorm v) (norm_nonneg _)
      _ ≤ ‖fderiv ℝ F z₀‖ * (‖L₀‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) (norm_nonneg _)
      _ = ‖fderiv ℝ F z₀‖ * ‖L₀‖ := by ring
  have h1 := hb (eVec r) (norm_eVec_le_one r)
  have h2 := hb (Complex.I • eVec r) (norm_I_smul_eVec_le_one r)
  calc ‖(2 : ℂ)⁻¹ * (((fderiv ℝ F z₀).comp L₀) (eVec r) -
          Complex.I * ((fderiv ℝ F z₀).comp L₀) (Complex.I • eVec r))‖
      = (2 : ℝ)⁻¹ * ‖((fderiv ℝ F z₀).comp L₀) (eVec r) -
          Complex.I * ((fderiv ℝ F z₀).comp L₀) (Complex.I • eVec r)‖ := by
          rw [norm_mul, norm_inv, Complex.norm_ofNat]
    _ ≤ (2 : ℝ)⁻¹ * (‖((fderiv ℝ F z₀).comp L₀) (eVec r)‖ +
          ‖Complex.I * ((fderiv ℝ F z₀).comp L₀) (Complex.I • eVec r)‖) := by
          gcongr; exact norm_sub_le _ _
    _ ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ F z₀‖ * ‖L₀‖ + ‖fderiv ℝ F z₀‖ * ‖L₀‖) := by
          rw [norm_mul, Complex.norm_I, one_mul]; gcongr
    _ = ‖fderiv ℝ F z₀‖ * ‖L₀‖ := by ring

/-- Second Wirtinger derivative bound under an affine map `L(ζ) = z₀ + L₀ ζ`. -/
private lemma norm_wDelBar_wDel_comp_affine_le {F : (Fin n → ℂ) → ℂ} {z₀ : Fin n → ℂ}
    (hF : ContDiffAt ℝ 2 F z₀) (L₀ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (k : Fin n) :
    ‖wDelBar k (wDel k (fun ζ ↦ F (z₀ + L₀ ζ))) 0‖ ≤
      ‖fderiv ℝ (fderiv ℝ F) z₀‖ * ‖L₀‖ ^ 2 := by
  let L : (Fin n → ℂ) → (Fin n → ℂ) := fun ζ ↦ z₀ + L₀ ζ
  have hL_c2 : ContDiff ℝ ∞ L := contDiff_const.add L₀.contDiff
  have hL0 : L 0 = z₀ := by simp [L]
  have hFL_c2 : ContDiffAt ℝ 2 (F ∘ L) 0 :=
    (hL0 ▸ hF).comp 0 (hL_c2.contDiffAt.of_le (by simp))
  have hFL_fderiv : fderiv ℝ (F ∘ L) =ᶠ[𝓝 (0 : Fin n → ℂ)]
      fun ζ ↦ (fderiv ℝ F (L ζ)).comp L₀ := by
    have hcont : ContinuousAt L 0 := hL_c2.continuous.continuousAt
    filter_upwards [hcont.eventually (hL0 ▸ hF.eventually (by simp))] with ζ hζ
    have hLζ : HasFDerivAt L L₀ ζ := by
      simpa [L] using (hasFDerivAt_const z₀ ζ).add L₀.hasFDerivAt
    exact ((hζ.differentiableAt (by simp)).hasFDerivAt.comp ζ hLζ).fderiv
  have h2 (u v : Fin n → ℂ) :
      fderiv ℝ (fderiv ℝ (F ∘ L)) 0 u v = fderiv ℝ (fderiv ℝ F) z₀ (L₀ u) (L₀ v) := by
    rw [hFL_fderiv.fderiv_eq]
    let preComp : ((Fin n → ℂ) →L[ℝ] ℂ) →L[ℝ] ((Fin n → ℂ) →L[ℝ] ℂ) :=
      (ContinuousLinearMap.compL ℝ (Fin n → ℂ) (Fin n → ℂ) ℂ).flip L₀
    have hdF : DifferentiableAt ℝ (fderiv ℝ F) z₀ :=
      (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have hLζ : HasFDerivAt L L₀ 0 := by
      simpa [L] using (hasFDerivAt_const z₀ (0 : Fin n → ℂ)).add L₀.hasFDerivAt
    have hc : HasFDerivAt (fun ζ ↦ preComp (fderiv ℝ F (L ζ)))
        ((preComp.comp (fderiv ℝ (fderiv ℝ F) z₀)).comp L₀) 0 :=
      (preComp.hasFDerivAt.comp (L 0) (hL0 ▸ hdF.hasFDerivAt)).comp 0 hLζ
    have hEq := congrArg (fun T : (Fin n → ℂ) →L[ℝ] ((Fin n → ℂ) →L[ℝ] ℂ) ↦ T u v) hc.fderiv
    simpa [preComp, Function.comp_def] using hEq
  have hfd_wDel (u : Fin n → ℂ) :
      fderiv ℝ (wDel k (F ∘ L)) 0 u =
        (2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ (F ∘ L)) 0 u (eVec k) -
          Complex.I * fderiv ℝ (fderiv ℝ (F ∘ L)) 0 u (Complex.I • eVec k)) := by
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (F ∘ L)) 0 :=
      (hFL_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have h1 := ((ContinuousLinearMap.apply ℝ ℂ (eVec k)).hasFDerivAt.comp 0 hd2.hasFDerivAt)
    have h2' := ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • eVec k)).hasFDerivAt.comp 0
      hd2.hasFDerivAt).const_smul Complex.I
    have h3 := (h1.sub h2').const_smul (2 : ℂ)⁻¹
    have hfun : wDel k (F ∘ L) =
        (2 : ℂ)⁻¹ • (((ContinuousLinearMap.apply ℝ ℂ (eVec k)) ∘ fderiv ℝ (F ∘ L)) -
          Complex.I •
            ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • eVec k)) ∘ fderiv ℝ (F ∘ L))) := by
      funext y; simp [wDel_def, smul_eq_mul]
    have heq := congrArg (fun T : (Fin n → ℂ) →L[ℝ] ℂ ↦ T u) h3.fderiv
    rw [← hfun] at heq
    simpa [smul_eq_mul] using heq
  have hval : wDelBar k (wDel k (F ∘ L)) 0 =
      (4 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ F) z₀ (L₀ (eVec k)) (L₀ (eVec k)) -
        Complex.I * fderiv ℝ (fderiv ℝ F) z₀ (L₀ (eVec k)) (L₀ (Complex.I • eVec k)) +
        Complex.I * fderiv ℝ (fderiv ℝ F) z₀ (L₀ (Complex.I • eVec k)) (L₀ (eVec k)) +
        fderiv ℝ (fderiv ℝ F) z₀ (L₀ (Complex.I • eVec k)) (L₀ (Complex.I • eVec k))) := by
    simp only [wDelBar_def, hfd_wDel, h2]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hterm (u v : Fin n → ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
      ‖fderiv ℝ (fderiv ℝ F) z₀ (L₀ u) (L₀ v)‖ ≤ ‖fderiv ℝ (fderiv ℝ F) z₀‖ * ‖L₀‖ ^ 2 := by
    calc ‖fderiv ℝ (fderiv ℝ F) z₀ (L₀ u) (L₀ v)‖
        ≤ ‖fderiv ℝ (fderiv ℝ F) z₀ (L₀ u)‖ * ‖L₀ v‖ :=
            (fderiv ℝ (fderiv ℝ F) z₀ (L₀ u)).le_opNorm _
      _ ≤ (‖fderiv ℝ (fderiv ℝ F) z₀‖ * ‖L₀ u‖) * ‖L₀ v‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ F) z₀).le_opNorm _) (norm_nonneg _)
      _ ≤ (‖fderiv ℝ (fderiv ℝ F) z₀‖ * (‖L₀‖ * 1)) * (‖L₀‖ * 1) := by
            have hu' : ‖L₀ u‖ ≤ ‖L₀‖ * 1 := (L₀.le_opNorm u).trans
              (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
            have hv' : ‖L₀ v‖ ≤ ‖L₀‖ * 1 := (L₀.le_opNorm v).trans
              (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left hu' (norm_nonneg (fderiv ℝ (fderiv ℝ F) z₀)))
              hv' (norm_nonneg _) (mul_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ F) z₀))
                (mul_nonneg (norm_nonneg _) zero_le_one))
      _ = ‖fderiv ℝ (fderiv ℝ F) z₀‖ * ‖L₀‖ ^ 2 := by ring
  rw [show (fun ζ ↦ F (z₀ + L₀ ζ)) = F ∘ L from rfl, hval, norm_mul, norm_inv, Complex.norm_ofNat]
  set M := ‖fderiv ℝ (fderiv ℝ F) z₀‖ * ‖L₀‖ ^ 2
  have h1 := hterm (eVec k) (eVec k) (norm_eVec_le_one k) (norm_eVec_le_one k)
  have h2' := hterm (eVec k) (Complex.I • eVec k) (norm_eVec_le_one k) (norm_I_smul_eVec_le_one k)
  have h3 := hterm (Complex.I • eVec k) (eVec k) (norm_I_smul_eVec_le_one k) (norm_eVec_le_one k)
  have h4 := hterm (Complex.I • eVec k) (Complex.I • eVec k)
    (norm_I_smul_eVec_le_one k) (norm_I_smul_eVec_le_one k)
  have htri : ‖fderiv ℝ (fderiv ℝ F) z₀ (L₀ (eVec k)) (L₀ (eVec k)) -
        Complex.I * fderiv ℝ (fderiv ℝ F) z₀ (L₀ (eVec k)) (L₀ (Complex.I • eVec k)) +
        Complex.I * fderiv ℝ (fderiv ℝ F) z₀ (L₀ (Complex.I • eVec k)) (L₀ (eVec k)) +
        fderiv ℝ (fderiv ℝ F) z₀ (L₀ (Complex.I • eVec k)) (L₀ (Complex.I • eVec k))‖ ≤ 4 * M := by
    calc _ ≤ ‖fderiv ℝ (fderiv ℝ F) z₀ (L₀ (eVec k)) (L₀ (eVec k)) -
            Complex.I * fderiv ℝ (fderiv ℝ F) z₀ (L₀ (eVec k)) (L₀ (Complex.I • eVec k)) +
            Complex.I * fderiv ℝ (fderiv ℝ F) z₀ (L₀ (Complex.I • eVec k)) (L₀ (eVec k))‖ +
            ‖fderiv ℝ (fderiv ℝ F) z₀ (L₀ (Complex.I • eVec k)) (L₀ (Complex.I • eVec k))‖ :=
          norm_add_le _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ F) z₀ (L₀ (eVec k)) (L₀ (eVec k)) -
            Complex.I * fderiv ℝ (fderiv ℝ F) z₀ (L₀ (eVec k)) (L₀ (Complex.I • eVec k))‖ +
            ‖Complex.I * fderiv ℝ (fderiv ℝ F) z₀ (L₀ (Complex.I • eVec k)) (L₀ (eVec k))‖) +
            M := add_le_add (norm_add_le _ _) h4
      _ ≤ ((‖fderiv ℝ (fderiv ℝ F) z₀ (L₀ (eVec k)) (L₀ (eVec k))‖ +
            ‖Complex.I * fderiv ℝ (fderiv ℝ F) z₀ (L₀ (eVec k)) (L₀ (Complex.I • eVec k))‖) +
            ‖Complex.I * fderiv ℝ (fderiv ℝ F) z₀ (L₀ (Complex.I • eVec k)) (L₀ (eVec k))‖) +
            M := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ 4 * M := by
            simp only [norm_mul, Complex.norm_I, one_mul]
            linarith
  calc (4 : ℝ)⁻¹ * _ ≤ (4 : ℝ)⁻¹ * (4 * M) := by gcongr
    _ = M := by ring

/-- Holomorphic chain rule for `wDel`: for a `ℂ`-differentiable map `Φ`, no `wDelBar` term
appears in `wDel k (F ∘ Φ)`. -/
private lemma wDel_comp_holomorphic {k : Fin n} {F : (Fin n → ℂ) → ℂ}
    {Φ : (Fin n → ℂ) → (Fin n → ℂ)} {w : Fin n → ℂ}
    (hF : DifferentiableAt ℝ F (Φ w)) (hΦ : DifferentiableAt ℂ Φ w) :
    wDel k (F ∘ Φ) w = ∑ r : Fin n, jacMat Φ w r k * wDel r F (Φ w) := by
  have hΦR : HasFDerivAt Φ ((fderiv ℂ Φ w).restrictScalars ℝ) w :=
    hΦ.hasFDerivAt.restrictScalars ℝ
  have hcomp : fderiv ℝ (F ∘ Φ) w = (fderiv ℝ F (Φ w)).comp ((fderiv ℂ Φ w).restrictScalars ℝ) :=
    (hF.hasFDerivAt.comp w hΦR).fderiv
  have hexp (u : Fin n → ℂ) :
      u = ∑ r : Fin n, ((u r).re • eVec r + (u r).im • (Complex.I • eVec r)) := by
    ext i
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, eVec_def, Pi.single_apply,
      smul_eq_mul,
      Complex.real_smul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
    simp [Complex.re_add_im]
  set u : Fin n → ℂ := fderiv ℂ Φ w (eVec k)
  have h1 : fderiv ℝ (F ∘ Φ) w (eVec k) =
      ∑ r : Fin n, (((u r).re : ℂ) * fderiv ℝ F (Φ w) (eVec r) +
        ((u r).im : ℂ) * fderiv ℝ F (Φ w) (Complex.I • eVec r)) := by
    rw [hcomp, ContinuousLinearMap.comp_apply]
    change fderiv ℝ F (Φ w) u = _
    conv_lhs => rw [hexp u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have h2 : fderiv ℝ (F ∘ Φ) w (Complex.I • eVec k) =
      ∑ r : Fin n, (-((u r).im : ℂ) * fderiv ℝ F (Φ w) (eVec r) +
        ((u r).re : ℂ) * fderiv ℝ F (Φ w) (Complex.I • eVec r)) := by
    rw [hcomp, ContinuousLinearMap.comp_apply]
    change fderiv ℝ F (Φ w) (fderiv ℂ Φ w (Complex.I • eVec k)) = _
    rw [map_smul]
    change fderiv ℝ F (Φ w) (Complex.I • u) = _
    conv_lhs => rw [hexp (Complex.I • u)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_sub, zero_add, Complex.ofReal_neg]
  rw [wDel_def, h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hur : jacMat Φ w r k = ((u r).re : ℂ) + ((u r).im : ℂ) * Complex.I := by
    rw [jacMat]; exact (Complex.re_add_im (u r)).symm
  rw [hur, wDel_def]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Holomorphic chain rule for `wDelBar`. -/
private lemma wDelBar_comp_holomorphic {k : Fin n} {F : (Fin n → ℂ) → ℂ}
    {Φ : (Fin n → ℂ) → (Fin n → ℂ)} {w : Fin n → ℂ}
    (hF : DifferentiableAt ℝ F (Φ w)) (hΦ : DifferentiableAt ℂ Φ w) :
    wDelBar k (F ∘ Φ) w = ∑ r : Fin n, star (jacMat Φ w r k) * wDelBar r F (Φ w) := by
  have hstar := wDel_comp_holomorphic (k := k) (F := fun y ↦ star (F y)) (Φ := Φ) (w := w)
    (Complex.conjCLE.differentiableAt.comp (Φ w) hF) hΦ
  have h1 : wDel k ((fun y ↦ star (F y)) ∘ Φ) w = star (wDelBar k (F ∘ Φ) w) := by
    simpa [Function.comp_def] using wDel_star (hF.comp w (hΦ.restrictScalars ℝ))
  rw [h1] at hstar
  have h2 := congrArg star hstar
  rw [star_star, star_sum] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [star_mul', wDel_star hF, star_star, mul_comm]

/-- Levi matrix transformation under a `ℂ`-`C²` map `Φ`:
`leviMat (h ∘ Φ) w = (jacMat Φ w)ᴴ * leviMat h (Φ w) * jacMat Φ w`. -/
private lemma leviMat_comp_holomorphic {h : (Fin n → ℂ) → ℝ}
    {Φ : (Fin n → ℂ) → (Fin n → ℂ)} {w : Fin n → ℂ}
    (hh : ContDiffAt ℝ 2 h (Φ w)) (hΦ : ContDiffAt ℂ 2 Φ w) :
    leviMat (h ∘ Φ) w = (jacMat Φ w)ᴴ * leviMat h (Φ w) * jacMat Φ w := by
  have hexp (u : Fin n → ℂ) : u = ∑ p : Fin n, u p • eVec p := by
    ext i
    simp [Finset.sum_apply, eVec_def, Pi.single_apply]
  ext i j
  rw [leviMat_def, leviForm_comp_apply hh hΦ]
  have hi : fderiv ℂ Φ w (eVec i) = ∑ p : Fin n, jacMat Φ w p i • eVec p := hexp _
  have hj : fderiv ℂ Φ w (eVec j) = ∑ q : Fin n, jacMat Φ w q j • eVec q := hexp _
  rw [hi, hj]
  have hL : (leviForm h (Φ w) (∑ p : Fin n, jacMat Φ w p i • eVec p))
      (∑ q : Fin n, jacMat Φ w q j • eVec q) =
      ∑ p : Fin n, ∑ q : Fin n,
        star (jacMat Φ w p i) * leviForm h (Φ w) (eVec p) (eVec q) * jacMat Φ w q j := by
    rw [map_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, map_sum, LinearMap.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    simp only [Complex.star_def]; ring
  rw [hL, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, leviMat_def, Finset.sum_mul]
  rw [Finset.sum_comm]


/-- If two Hermitian matrices `A, B` have equal real quadratic forms on all `v`, then `A = B`. -/
public lemma eq_of_hermitian_quad_re_eq {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ v : Fin n → ℂ, (star v ⬝ᵥ (A *ᵥ v)).re = (star v ⬝ᵥ (B *ᵥ v)).re) : A = B := by
  have hdiag (i : Fin n) : (A i i).re = (B i i).re := by
    simpa [dotProduct, Matrix.mulVec, eVec_def, Pi.single_apply] using h (eVec i)
  have hsym (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) (i j : Fin n) :
      M j i = star (M i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM.eq j) i).symm
  have hquad_e (M : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n) :
      star (eVec p) ⬝ᵥ (M *ᵥ eVec q) = M p q := by
    simp [dotProduct, Matrix.mulVec, eVec_def, Pi.single_apply]
  have hquad_lin (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (c : ℂ) :
      star (eVec i + c • eVec j) ⬝ᵥ (M *ᵥ (eVec i + c • eVec j)) =
        M i i + c * M i j + star c * M j i + (star c * c) * M j j := by
    rw [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, hquad_e, hquad_e, hquad_e, hquad_e]
    simp only [smul_eq_mul]; ring
  ext i j
  apply Complex.ext
  · have h1 := h (eVec i + (1 : ℂ) • eVec j)
    rw [hquad_lin A i j 1, hquad_lin B i j 1, hsym A hA i j, hsym B hB i j] at h1
    simp only [one_mul, star_one, Complex.add_re, Complex.star_def, Complex.conj_re] at h1
    linarith [hdiag i, hdiag j]
  · have h1 := h (eVec i + Complex.I • eVec j)
    have hII : star Complex.I * Complex.I = 1 := by simp
    rw [hquad_lin A i j Complex.I, hquad_lin B i j Complex.I, hsym A hA i j, hsym B hB i j,
      hII] at h1
    simp only [one_mul, Complex.star_def, Complex.conj_I, Complex.add_re, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
      zero_mul, neg_zero, zero_sub] at h1
    linarith [hdiag i, hdiag j]

end AffineAndHolomorphic

/-! ### Part 2: Quadratic holomorphic Kähler normal coordinates on `Fin n → ℂ` -/

public section KahlerNormalCoords

variable {n : ℕ}

/-- **Yau's exact-trace inequality in general holomorphic coordinates via quadratic Kähler normal
coordinates**: given a Kähler Hermitian matrix function `g`, `C⁴` potential `ψ`, `C²` RHS `f`, and
uniform background bounds `(c_low, M₁, M₂)` at a local maximum `z₀` of
`log tr(g⁻¹(g + leviMat ψ)) - A ψ`, constructs `Φ(w) = z₀ + Q *ᵥ (w - (1/2) Γ(w, w))` to
normalize `ĝ(0) = 1`, `Dĝ(0) = 0`, `ĝ'(0) = diag(lam)` and yields the normal-coordinate
inequality with the exact trace `((g z₀)⁻¹ * leviMat f z₀).trace.re`. -/
lemma yau_normal_coords_ineq_trace (hn0 : 0 < n) {z₀ : Fin n → ℂ}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {ψ f : (Fin n → ℂ) → ℝ}
    (hg_c2 : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) z₀)
    (hg_herm : ∀ᶠ y in 𝓝 z₀, (g y).IsHermitian)
    (hg_symm : ∀ᶠ y in 𝓝 z₀, ∀ k i j,
      wDel k (fun z ↦ g z i j) y = wDel j (fun z ↦ g z i k) y)
    (hψ : ContDiffAt ℝ 4 ψ z₀) (hf : ContDiffAt ℝ 2 f z₀)
    (hg_pos : (g z₀).PosDef) (hg'_pos : (g z₀ + leviMat ψ z₀).PosDef)
    (hma : ∀ᶠ y in 𝓝 z₀, (g y + leviMat ψ y).det = (Real.exp (f y) : ℂ) * (g y).det)
    {c_low M₁ M₂ A : ℝ} (hc : 0 < c_low) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hlow_g : ∀ v : Fin n → ℂ, c_low * ∑ j : Fin n, ‖v j‖ ^ 2 ≤ (star v ⬝ᵥ (g z₀ *ᵥ v)).re)
    (hbound1 : ∀ i j, ‖fderiv ℝ (fun y ↦ g y i j) z₀‖ ≤ M₁)
    (hbound2 : ∀ i j, ‖fderiv ℝ (fderiv ℝ (fun y ↦ g y i j)) z₀‖ ≤ M₂)
    (hmax : IsLocalMax
      (fun y ↦ Real.log (((g y)⁻¹ * (g y + leviMat ψ y)).trace.re) - A * ψ y) z₀) :
    let M_Q := Real.sqrt ((n : ℝ) / c_low)
    let B_g := (n : ℝ) ^ 2 * M_Q ^ 4 * M₂ + (n : ℝ) * ((n : ℝ) ^ 2 * M_Q ^ 3 * M₁) ^ 2
    ∃ lam : Fin n → ℝ, (∀ i, 0 < lam i) ∧
      ((g z₀)⁻¹ * (g z₀ + leviMat ψ z₀)).trace.re = ∑ i : Fin n, lam i ∧
      ∏ i : Fin n, lam i = Real.exp (f z₀) ∧
      (((g z₀)⁻¹ * leviMat f z₀).trace.re - (n : ℝ) ^ 2 * B_g) / (∑ i : Fin n, lam i) +
        (A - B_g) * (∑ i : Fin n, (lam i)⁻¹) - A * (n : ℝ) ≤ 0 := by
  intro M_Q B_g
  -- Step 1: Simultaneous diagonalization `Qᴴ g(z₀) Q = 1`, `Qᴴ g'(z₀) Q = diag(lam)`.
  obtain ⟨Q, lam, hlam, hQA, hQB⟩ := exists_simultaneous_diag_posDef hg_pos hg'_pos
  have hQ_det : Q.det ≠ 0 := by
    have h1 := congrArg Matrix.det hQA
    simp only [Matrix.det_mul, Matrix.det_one] at h1
    exact fun h0 ↦ one_ne_zero (by rw [← h1, h0, mul_zero])
  have hQ_unit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ_det
  have hQH_unit : IsUnit Qᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hQ_det)
  have hginv : (g z₀)⁻¹ = Q * Qᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 : Qᴴ * (g z₀ * (Q * Qᴴ)) = Qᴴ := by
      calc Qᴴ * (g z₀ * (Q * Qᴴ)) = (Qᴴ * g z₀ * Q) * Qᴴ := by simp [Matrix.mul_assoc]
        _ = Qᴴ := by rw [hQA, Matrix.one_mul]
    have h2 := congrArg (fun X ↦ (Qᴴ)⁻¹ * X) h1
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQH_unit] using h2
  have htr_z0 : ((g z₀)⁻¹ * (g z₀ + leviMat ψ z₀)).trace.re = ∑ i : Fin n, lam i := by
    have htr : ((g z₀)⁻¹ * (g z₀ + leviMat ψ z₀)).trace =
        (Matrix.diagonal (fun i : Fin n ↦ (lam i : ℂ))).trace := by
      rw [hginv, Matrix.mul_assoc, Matrix.trace_mul_comm Q, hQB]
    rw [htr]; simp [Matrix.trace, Matrix.diag]
  have hprod_lam : ∏ i : Fin n, lam i = Real.exp (f z₀) := by
    have hdet0 := hma.self_of_nhds
    have h1 : (Qᴴ * (g z₀ + leviMat ψ z₀) * Q).det =
        (Real.exp (f z₀) : ℂ) * (Qᴴ * g z₀ * Q).det := by
      simp only [Matrix.det_mul, hdet0]; ring
    rw [hQA, hQB, Matrix.det_diagonal, Matrix.det_one, mul_one] at h1
    have h2 := congrArg Complex.re h1
    rw [show (∏ i : Fin n, (lam i : ℂ)) = ((∏ i : Fin n, lam i : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re, Complex.ofReal_re] at h2
    exact h2
  -- Step 2: Affine map `L(ζ) = z₀ + Q *ᵥ ζ` and normalized matrix `g₁(ζ) = Qᴴ g(L ζ) Q`.
  let Q_CLM : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := Q.mulVecLin.toContinuousLinearMap
  let Q_lin : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := Q_CLM.restrictScalars ℝ
  have hQ_norm : ‖Q_lin‖ ≤ M_Q := opNorm_mulVec_le_of_posDef_conj hc hQA hlow_g
  have hMQ_nonneg : 0 ≤ M_Q := Real.sqrt_nonneg _
  have hQ_ent (a b : Fin n) : ‖Q a b‖ ≤ M_Q :=
    (norm_matrix_entry_le_opNorm Q a b).trans hQ_norm
  let L : (Fin n → ℂ) → (Fin n → ℂ) := fun ζ ↦ z₀ + Q_CLM ζ
  have hL_cinf : ContDiff ℂ ∞ L := contDiff_const.add Q_CLM.contDiff
  have hL_fderiv (ζ : Fin n → ℂ) : fderiv ℂ L ζ = Q_CLM := by
    have h : HasFDerivAt L Q_CLM ζ := by
      simpa [L] using (hasFDerivAt_const z₀ ζ).add Q_CLM.hasFDerivAt
    exact h.fderiv
  have hL_jac (ζ : Fin n → ℂ) : jacMat L ζ = Q := by
    ext p q; simp [jacMat, hL_fderiv, Q_CLM, Matrix.mulVec, dotProduct, eVec_def, Pi.single_apply]
  have hL0 : L 0 = z₀ := by simp [L]
  let g₁ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun ζ ↦ Qᴴ * g (L ζ) * Q
  have hg₁_entry (ζ : Fin n → ℂ) (p s : Fin n) :
      g₁ ζ p s = ∑ a : Fin n, ∑ b : Fin n, star (Q a p) * g (L ζ) a b * Q b s := by
    simp only [g₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hg₁_c2 (p s : Fin n) : ContDiffAt ℝ 2 (fun ζ ↦ g₁ ζ p s) 0 := by
    have hcomp (a b : Fin n) : ContDiffAt ℝ 2 (fun ζ ↦ g (L ζ) a b) 0 :=
      (hL0 ▸ hg_c2 a b).comp 0 ((hL_cinf.restrict_scalars ℝ).contDiffAt.of_le (by simp))
    have heq : (fun ζ ↦ g₁ ζ p s) =
        fun ζ ↦ ∑ a : Fin n, ∑ b : Fin n, star (Q a p) * g (L ζ) a b * Q b s := by
      funext ζ; exact hg₁_entry ζ p s
    rw [heq]
    exact ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦
      (contDiffAt_const.mul (hcomp a b)).mul contDiffAt_const
  have hg₁_0 : g₁ 0 = 1 := by simp [g₁, hL0, hQA]
  have hg₁_herm : ∀ᶠ ζ in 𝓝 (0 : Fin n → ℂ), (g₁ ζ).IsHermitian := by
    have hcont : ContinuousAt L 0 := hL_cinf.continuous.continuousAt
    filter_upwards [hcont.eventually (hL0 ▸ hg_herm)] with ζ hζ
    simp [g₁, Matrix.IsHermitian, Matrix.conjTranspose_mul, hζ.eq, Matrix.mul_assoc]
  have hg₁_symm : ∀ᶠ ζ in 𝓝 (0 : Fin n → ℂ), ∀ k i j,
      wDel k (fun x ↦ g₁ x i j) ζ = wDel j (fun x ↦ g₁ x i k) ζ := by
    have hcont : ContinuousAt L 0 := hL_cinf.continuous.continuousAt
    have hgd : ∀ᶠ y in 𝓝 z₀, ∀ a b, DifferentiableAt ℝ (fun z ↦ g z a b) y :=
      Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦
        ((hg_c2 a b).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
    filter_upwards [hcont.eventually (hL0 ▸ hg_symm), hcont.eventually (hL0 ▸ hgd)] with ζ hys hyd
    intro k i j
    have hdel_g₁ (r p s : Fin n) :
        wDel r (fun x ↦ g₁ x p s) ζ =
          ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            star (Q a p) * Q b s * Q c r * wDel c (fun z ↦ g z a b) (L ζ) := by
      have heq : (fun x ↦ g₁ x p s) =
          fun x ↦ ∑ a : Fin n, ∑ b : Fin n, (star (Q a p) * Q b s) * g (L x) a b := by
        funext x; rw [hg₁_entry]; refine Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun b _ ↦ by ring
      rw [heq]
      have hd (a b : Fin n) : DifferentiableAt ℝ (fun x ↦ g (L x) a b) ζ :=
        (hyd a b).comp ζ ((hL_cinf.restrict_scalars ℝ).differentiable (by simp) ζ)
      rw [wDel_sum Finset.univ fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦
        (hd a b).const_mul _]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [wDel_sum Finset.univ fun b _ ↦ (hd a b).const_mul _]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [wDel_const_mul _ (hd a b),
        show (fun x ↦ g (L x) a b) = (fun z ↦ g z a b) ∘ L from rfl,
        wDel_comp_holomorphic (F := fun z ↦ g z a b) (Φ := L) (hyd a b)
          (hL_cinf.differentiable (by simp) ζ), hL_jac, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hdel_g₁ k i j, hdel_g₁ j i k]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hys c a b]; ring
  -- Step 3: Christoffel coefficients `Γ p r s = wDel r (g₁ · p s) 0` and quadratic map `Ψ`.
  let Γ : Fin n → Fin n → Fin n → ℂ := fun p r s ↦ wDel r (fun ζ ↦ g₁ ζ p s) 0
  have hΓ_symm (p r s : Fin n) : Γ p r s = Γ p s r := hg₁_symm.self_of_nhds r p s
  let Ψ : (Fin n → ℂ) → (Fin n → ℂ) := fun w p ↦
    w p - (2 : ℂ)⁻¹ * ∑ r : Fin n, ∑ s : Fin n, Γ p r s * w r * w s
  let JΨ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun w p q ↦
    (if p = q then (1 : ℂ) else 0) - ∑ r : Fin n, Γ p q r * w r
  have hproj_cinf (r : Fin n) : ContDiff ℂ ∞ (fun x : Fin n → ℂ ↦ x r) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) r).contDiff
  have hΨ_cinf : ContDiff ℂ ∞ Ψ := by
    refine contDiff_pi.mpr fun p ↦ (hproj_cinf p).sub (contDiff_const.mul ?_)
    exact ContDiff.sum fun r _ ↦ ContDiff.sum fun s _ ↦
      (contDiff_const.mul (hproj_cinf r)).mul (hproj_cinf s)
  have hΨ_fderiv (w : Fin n → ℂ) : fderiv ℂ Ψ w = (JΨ w).mulVecLin.toContinuousLinearMap := by
    have hpi (p : Fin n) :
        HasFDerivAt (fun x : Fin n → ℂ ↦ Ψ x p)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) p).comp
            ((JΨ w).mulVecLin.toContinuousLinearMap)) w := by
      have hquad (r s : Fin n) :
          HasFDerivAt (fun x : Fin n → ℂ ↦ Γ p r s * x r * x s)
            ((Γ p r s * w r) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) s +
              (Γ p r s * w s) •
                ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) r) w := by
        have h1 : HasFDerivAt (fun x : Fin n → ℂ ↦ Γ p r s * x r)
            (Γ p r s • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) r) w :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) r).hasFDerivAt.const_mul
            (Γ p r s)
        have h2 : HasFDerivAt (fun x : Fin n → ℂ ↦ x s)
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) s) w :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) s).hasFDerivAt
        convert h1.mul h2 using 1
        ext v; simp [smul_eq_mul]; ring
      have hsum : HasFDerivAt (fun x : Fin n → ℂ ↦ ∑ r : Fin n, ∑ s : Fin n, Γ p r s * x r * x s)
          (∑ r : Fin n, ∑ s : Fin n,
            ((Γ p r s * w r) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) s +
              (Γ p r s * w s) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) r)) w :=
        HasFDerivAt.fun_sum fun r _ ↦ HasFDerivAt.fun_sum fun s _ ↦ hquad r s
      have hsub :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) p).hasFDerivAt.fun_sub
          (hsum.const_mul (2 : ℂ)⁻¹)
      have hderiv :
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) p).comp
              (JΨ w).mulVecLin.toContinuousLinearMap =
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) p -
              (2 : ℂ)⁻¹ • ∑ r : Fin n, ∑ s : Fin n,
                ((Γ p r s * w r) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) s +
                  (Γ p r s * w s) •
                    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) r) := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
          FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum, FunLike.coe_add,
          Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Pi.add_apply, smul_eq_mul]
        have hsum_eq :
            (2 : ℂ)⁻¹ * (∑ r : Fin n, ∑ s : Fin n, (Γ p r s * w r) * v s +
              ∑ r : Fin n, ∑ s : Fin n, (Γ p r s * w s) * v r) =
            ∑ q : Fin n, (∑ r : Fin n, Γ p q r * w r) * v q := by
          have h1 : ∑ r : Fin n, ∑ s : Fin n, (Γ p r s * w r) * v s =
              ∑ q : Fin n, (∑ r : Fin n, Γ p q r * w r) * v q := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hΓ_symm p r q]
          have h2 : ∑ r : Fin n, ∑ s : Fin n, (Γ p r s * w s) * v r =
              ∑ q : Fin n, (∑ r : Fin n, Γ p q r * w r) * v q :=
            Finset.sum_congr rfl fun q _ ↦ (Finset.sum_mul _ _ _).symm
          rw [h1, h2]; ring
        simp_rw [Finset.sum_add_distrib]
        rw [hsum_eq]
        simp only [JΨ, Matrix.mulVec, dotProduct, sub_mul, ite_mul, one_mul, zero_mul,
          Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hderiv]; exact hsub
    exact (hasFDerivAt_pi.mpr hpi).fderiv
  have hΨ_jac (w : Fin n → ℂ) : jacMat Ψ w = JΨ w := by
    ext p q; simp [jacMat, hΨ_fderiv, Matrix.mulVec, dotProduct, eVec_def, Pi.single_apply]
  have hΨ0 : Ψ 0 = 0 := by ext p; simp [Ψ]
  have hJΨ0 : JΨ 0 = 1 := by ext p q; simp [JΨ, Matrix.one_apply]
  have hJΨ_cinf (p q : Fin n) : ContDiff ℂ ∞ (fun w ↦ JΨ w p q) :=
    contDiff_const.sub (ContDiff.sum fun r _ ↦ contDiff_const.mul (hproj_cinf r))
  have hJΨ_fderiv (p q : Fin n) (w v : Fin n → ℂ) :
      fderiv ℝ (fun x ↦ JΨ x p q) w v = -(∑ r : Fin n, Γ p q r * v r) := by
    have h1 : HasFDerivAt (fun x : Fin n → ℂ ↦ ∑ r : Fin n, Γ p q r * x r)
        (∑ r : Fin n, Γ p q r • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) r) w :=
      HasFDerivAt.fun_sum fun r _ ↦
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) r).hasFDerivAt.const_mul
          (Γ p q r)
    have h2 : HasFDerivAt (fun x : Fin n → ℂ ↦ JΨ x p q)
        (((0 : (Fin n → ℂ) →L[ℂ] ℂ) -
          ∑ r : Fin n, Γ p q r •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) r).restrictScalars ℝ) w :=
      ((hasFDerivAt_const (if p = q then (1 : ℂ) else 0) w).sub h1).restrictScalars ℝ
    have h3 := congrArg (fun T : (Fin n → ℂ) →L[ℝ] ℂ ↦ T v) h2.fderiv
    simpa [smul_eq_mul] using h3
  have hJΨ_wDel (k p q : Fin n) (w : Fin n → ℂ) :
      wDel k (fun x ↦ JΨ x p q) w = -Γ p q k := by
    rw [wDel_def, hJΨ_fderiv, hJΨ_fderiv]
    simp only [eVec_def, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring_nf; simp only [Complex.I_sq]; ring
  have hJΨ_wDelBar (k p q : Fin n) (w : Fin n → ℂ) :
      wDelBar k (fun x ↦ JΨ x p q) w = 0 := by
    rw [wDelBar_def, hJΨ_fderiv, hJΨ_fderiv]
    simp only [eVec_def, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring_nf; simp only [Complex.I_sq]; ring
  -- Step 4: Pulled-back data `Φ = L ∘ Ψ`, `ĝ(w) = (JΨ w)ᴴ g₁(Ψ w) (JΨ w)`, `ψ̂ = ψ ∘ Φ`.
  let Φ : (Fin n → ℂ) → (Fin n → ℂ) := L ∘ Ψ
  let ghat : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun w ↦ (JΨ w)ᴴ * g₁ (Ψ w) * JΨ w
  let ψhat : (Fin n → ℂ) → ℝ := ψ ∘ Φ
  let fhat : (Fin n → ℂ) → ℝ := f ∘ Φ
  have hΦ_cinf : ContDiff ℂ ∞ Φ := hL_cinf.comp hΨ_cinf
  have hΦ0 : Φ 0 = z₀ := by simp [Φ, hΨ0, hL0]
  have hΦ_jac (w : Fin n → ℂ) : jacMat Φ w = Q * JΨ w := by
    have hc : fderiv ℂ Φ w = Q_CLM.comp (fderiv ℂ Ψ w) := by
      have h1 := ((hL_fderiv (Ψ w) ▸ (hL_cinf.differentiable (by simp) (Ψ w)).hasFDerivAt).comp w
        (hΨ_cinf.differentiable (by simp) w).hasFDerivAt).fderiv
      simpa [Φ, Function.comp_def] using h1
    ext p q
    rw [jacMat, hc, ContinuousLinearMap.comp_apply, hΨ_fderiv, Matrix.mul_apply]
    simp only [Q_CLM, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, eVec_def, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hghat_entry (w : Fin n → ℂ) (i j : Fin n) :
      ghat w i j = ∑ p : Fin n, ∑ q : Fin n, star (JΨ w p i) * g₁ (Ψ w) p q * JΨ w q j := by
    rw [show ghat w i j = ((JΨ w)ᴴ * g₁ (Ψ w) * JΨ w) i j from rfl, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hghat_c2 (i j : Fin n) : ContDiffAt ℝ 2 (fun w ↦ ghat w i j) 0 := by
    have heq : (fun w ↦ ghat w i j) =
        fun w ↦ ∑ p : Fin n, ∑ q : Fin n, star (JΨ w p i) * g₁ (Ψ w) p q * JΨ w q j := by
      funext w; exact hghat_entry w i j
    rw [heq]
    refine ContDiffAt.sum fun p _ ↦ ContDiffAt.sum fun q _ ↦ ?_
    have h1 : ContDiffAt ℝ 2 (fun w ↦ star (JΨ w p i)) 0 :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp 0
        (((hJΨ_cinf p i).restrict_scalars ℝ).contDiffAt.of_le (by simp))
    have h2 : ContDiffAt ℝ 2 (fun w ↦ g₁ (Ψ w) p q) 0 :=
      (hΨ0 ▸ hg₁_c2 p q).comp 0 ((hΨ_cinf.restrict_scalars ℝ).contDiffAt.of_le (by simp))
    have h3 : ContDiffAt ℝ 2 (fun w ↦ JΨ w q j) 0 :=
      ((hJΨ_cinf q j).restrict_scalars ℝ).contDiffAt.of_le (by simp)
    exact (h1.mul h2).mul h3
  have hghat_0 : ghat 0 = 1 := by simp [ghat, hJΨ0, hΨ0, hg₁_0]
  have hghat_herm : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), (ghat w).IsHermitian := by
    filter_upwards [hΨ_cinf.continuous.continuousAt.eventually (hΨ0 ▸ hg₁_herm)] with w hw
    simp [ghat, Matrix.IsHermitian, Matrix.conjTranspose_mul, hw.eq, Matrix.mul_assoc]
  -- Compute `wDel r (ghat · i j) w` in a neighborhood of `0` (used for both symmetry & `Dĝ(0)=0`).
  have hdel_ghat_ev : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), ∀ r i j,
      wDel r (fun x ↦ ghat x i j) w =
        ∑ p : Fin n, ∑ q : Fin n, star (JΨ w p i) *
          (∑ s : Fin n, JΨ w s r * wDel s (fun ζ ↦ g₁ ζ p q) (Ψ w)) * JΨ w q j -
        ∑ p : Fin n, ∑ q : Fin n, star (JΨ w p i) * g₁ (Ψ w) p q * Γ q j r := by
    have hg₁d : ∀ᶠ ζ in 𝓝 (0 : Fin n → ℂ), ∀ p q, DifferentiableAt ℝ (fun x ↦ g₁ x p q) ζ :=
      Filter.eventually_all.mpr fun p ↦ Filter.eventually_all.mpr fun q ↦
        ((hg₁_c2 p q).eventually (by simp)).mono fun ζ hζ ↦ hζ.differentiableAt (by simp)
    filter_upwards [hΨ_cinf.continuous.continuousAt.eventually (hΨ0 ▸ hg₁d)] with w hw
    intro r i j
    have heq : (fun x ↦ ghat x i j) =
        fun x ↦ ∑ p : Fin n, ∑ q : Fin n, star (JΨ x p i) * g₁ (Ψ x) p q * JΨ x q j := by
      funext x; exact hghat_entry x i j
    rw [heq]
    have hd1 (p q : Fin n) : DifferentiableAt ℝ (fun x ↦ star (JΨ x p i)) w :=
      Complex.conjCLE.differentiableAt.comp w
        (((hJΨ_cinf p i).restrict_scalars ℝ).differentiable (by simp) w)
    have hd2 (p q : Fin n) : DifferentiableAt ℝ (fun x ↦ g₁ (Ψ x) p q) w :=
      (hw p q).comp w ((hΨ_cinf.restrict_scalars ℝ).differentiable (by simp) w)
    have hd3 (p q : Fin n) : DifferentiableAt ℝ (fun x ↦ JΨ x q j) w :=
      ((hJΨ_cinf q j).restrict_scalars ℝ).differentiable (by simp) w
    rw [wDel_sum Finset.univ fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
      ((hd1 p q).fun_mul (hd2 p q)).fun_mul (hd3 p q), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [wDel_sum Finset.univ fun q _ ↦ ((hd1 p q).fun_mul (hd2 p q)).fun_mul (hd3 p q),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [wDel_mul ((hd1 p q).fun_mul (hd2 p q)) (hd3 p q), wDel_mul (hd1 p q) (hd2 p q),
      wDel_star (((hJΨ_cinf p i).restrict_scalars ℝ).differentiable (by simp) w), hJΨ_wDelBar,
      star_zero, hJΨ_wDel,
      show wDel r (fun x ↦ g₁ (Ψ x) p q) w = wDel r ((fun ζ ↦ g₁ ζ p q) ∘ Ψ) w from rfl,
      wDel_comp_holomorphic (F := fun ζ ↦ g₁ ζ p q) (Φ := Ψ) (hw p q)
        (hΨ_cinf.differentiable (by simp) w), hΨ_jac]
    ring
  have hghat_symm : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), ∀ k i j,
      wDel k (fun x ↦ ghat x i j) w = wDel j (fun x ↦ ghat x i k) w := by
    filter_upwards [hdel_ghat_ev, hΨ_cinf.continuous.continuousAt.eventually (hΨ0 ▸ hg₁_symm)]
      with w hdw hsw
    intro k i j
    rw [hdw k i j, hdw j i k]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hsw s p q]; ring
    · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hΓ_symm q j k]
  have hdghat_0 (i j : Fin n) : fderiv ℝ (fun w ↦ ghat w i j) 0 = 0 := by
    have hdel_any (r a b : Fin n) : wDel r (fun w ↦ ghat w a b) 0 = 0 := by
      refine (hdel_ghat_ev.self_of_nhds r a b).trans ?_
      rw [hJΨ0, hΨ0, hg₁_0]
      simp [Matrix.one_apply, ite_mul, mul_ite, Γ, hΓ_symm a r b]
    have hdbar0 (r : Fin n) : wDelBar r (fun w ↦ ghat w i j) 0 = 0 := by
      have heq : (fun w ↦ ghat w i j) =ᶠ[𝓝 (0 : Fin n → ℂ)] fun w ↦ star (ghat w j i) :=
        hghat_herm.mono fun w hw ↦ by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hw.eq i) j).symm
      rw [wDelBar_congr_of_eventuallyEq heq,
        wDelBar_star ((hghat_c2 j i).differentiableAt (by simp)), hdel_any r j i, star_zero]
    exact fderiv_eq_zero_of_wDel_wDelBar_eq_zero (fun r ↦ hdel_any r i j) hdbar0
  -- Step 5: Second derivative / curvature bound on `ghat` at `0`.
  have hcurv_ghat (a k : Fin n) :
      |(wDelBar k (wDel k (fun w ↦ ghat w a a)) 0).re| ≤ B_g := by
    have hdd : wDelBar k (wDel k (fun w ↦ ghat w a a)) 0 =
        wDelBar k (wDel k (fun ζ ↦ g₁ ζ a a)) 0 -
          ∑ q : Fin n, ((‖Γ q a k‖ ^ 2 : ℝ) : ℂ) := by
      rw [wDelBar_congr_of_eventuallyEq (hdel_ghat_ev.mono fun w hw ↦ hw k a a)]
      have hdif_g₁ (p q s : Fin n) :
          DifferentiableAt ℝ (fun w ↦ wDel s (fun ζ ↦ g₁ ζ p q) (Ψ w)) 0 := by
        have h1 : DifferentiableAt ℝ (wDel s (fun ζ ↦ g₁ ζ p q)) (Ψ 0) := by
          rw [hΨ0]; exact (contDiffAt_wDel (hg₁_c2 p q)).differentiableAt (by simp)
        exact h1.comp (0 : Fin n → ℂ) ((hΨ_cinf.restrict_scalars ℝ).differentiable (by simp) 0)
      have hdif_J (p q : Fin n) : DifferentiableAt ℝ (fun w ↦ JΨ w p q) 0 :=
        ((hJΨ_cinf p q).restrict_scalars ℝ).differentiable (by simp) 0
      have hdif_Js (p q : Fin n) : DifferentiableAt ℝ (fun w ↦ star (JΨ w p q)) 0 :=
        Complex.conjCLE.differentiableAt.comp 0 (hdif_J p q)
      have hdif_g₁0 (p q : Fin n) : DifferentiableAt ℝ (fun w ↦ g₁ (Ψ w) p q) 0 := by
        have h1 : DifferentiableAt ℝ (fun ζ ↦ g₁ ζ p q) (Ψ 0) := by
          rw [hΨ0]; exact (hg₁_c2 p q).differentiableAt (by simp)
        exact h1.comp (0 : Fin n → ℂ) ((hΨ_cinf.restrict_scalars ℝ).differentiable (by simp) 0)
      have hsplit : wDelBar k (fun w ↦
            ∑ p : Fin n, ∑ q : Fin n, star (JΨ w p a) *
              (∑ s : Fin n, JΨ w s k * wDel s (fun ζ ↦ g₁ ζ p q) (Ψ w)) * JΨ w q a -
            ∑ p : Fin n, ∑ q : Fin n, star (JΨ w p a) * g₁ (Ψ w) p q * Γ q a k) 0 =
          wDelBar k (fun w ↦ ∑ p : Fin n, ∑ q : Fin n, star (JΨ w p a) *
              (∑ s : Fin n, JΨ w s k * wDel s (fun ζ ↦ g₁ ζ p q) (Ψ w)) * JΨ w q a) 0 -
          wDelBar k (fun w ↦ ∑ p : Fin n, ∑ q : Fin n,
              star (JΨ w p a) * g₁ (Ψ w) p q * Γ q a k) 0 := by
        have hA : DifferentiableAt ℝ (fun w ↦ ∑ p : Fin n, ∑ q : Fin n, star (JΨ w p a) *
            (∑ s : Fin n, JΨ w s k * wDel s (fun ζ ↦ g₁ ζ p q) (Ψ w)) * JΨ w q a) 0 :=
          DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
            ((hdif_Js p a).fun_mul (DifferentiableAt.fun_sum fun s _ ↦
              (hdif_J s k).fun_mul (hdif_g₁ p q s))).fun_mul (hdif_J q a)
        have hB : DifferentiableAt ℝ (fun w ↦ ∑ p : Fin n, ∑ q : Fin n,
            star (JΨ w p a) * g₁ (Ψ w) p q * Γ q a k) 0 :=
          DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
            ((hdif_Js p a).fun_mul (hdif_g₁0 p q)).mul_const _
        have hsub_eq : (fun w ↦ (∑ p : Fin n, ∑ q : Fin n, star (JΨ w p a) *
              (∑ s : Fin n, JΨ w s k * wDel s (fun ζ ↦ g₁ ζ p q) (Ψ w)) * JΨ w q a) -
            (∑ p : Fin n, ∑ q : Fin n, star (JΨ w p a) * g₁ (Ψ w) p q * Γ q a k)) =
            fun w ↦ (∑ p : Fin n, ∑ q : Fin n, star (JΨ w p a) *
              (∑ s : Fin n, JΨ w s k * wDel s (fun ζ ↦ g₁ ζ p q) (Ψ w)) * JΨ w q a) +
            (-1 : ℂ) * (∑ p : Fin n, ∑ q : Fin n, star (JΨ w p a) * g₁ (Ψ w) p q * Γ q a k) := by
          funext w; ring
        rw [hsub_eq, wDelBar_add hA (hB.const_mul (-1 : ℂ)), wDelBar_const_mul (-1 : ℂ) hB]; ring
      rw [hsplit]
      have hterm1 : wDelBar k (fun w ↦ ∑ p : Fin n, ∑ q : Fin n, star (JΨ w p a) *
            (∑ s : Fin n, JΨ w s k * wDel s (fun ζ ↦ g₁ ζ p q) (Ψ w)) * JΨ w q a) 0 =
          wDelBar k (wDel k (fun ζ ↦ g₁ ζ a a)) 0 -
            ∑ p : Fin n, star (Γ p a k) * Γ p k a := by
        rw [wDelBar_sum Finset.univ fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
          ((hdif_Js p a).fun_mul (DifferentiableAt.fun_sum fun s _ ↦
            (hdif_J s k).fun_mul (hdif_g₁ p q s))).fun_mul (hdif_J q a)]
        have hinner (p : Fin n) :
            wDelBar k (fun w ↦ ∑ q : Fin n, star (JΨ w p a) *
              (∑ s : Fin n, JΨ w s k * wDel s (fun ζ ↦ g₁ ζ p q) (Ψ w)) * JΨ w q a) 0 =
            (if p = a then (1 : ℂ) else 0) * wDelBar k (wDel k (fun ζ ↦ g₁ ζ p a)) 0 -
              star (Γ p a k) * Γ p k a := by
          rw [wDelBar_sum Finset.univ fun q _ ↦
            ((hdif_Js p a).fun_mul (DifferentiableAt.fun_sum fun s _ ↦
              (hdif_J s k).fun_mul (hdif_g₁ p q s))).fun_mul (hdif_J q a)]
          have hq (q : Fin n) :
              wDelBar k (fun w ↦ star (JΨ w p a) *
                (∑ s : Fin n, JΨ w s k * wDel s (fun ζ ↦ g₁ ζ p q) (Ψ w)) * JΨ w q a) 0 =
              (if q = a then (1 : ℂ) else 0) *
                ((if p = a then (1 : ℂ) else 0) * wDelBar k (wDel k (fun ζ ↦ g₁ ζ p q)) 0 -
                  star (Γ p a k) * Γ p k q) := by
            rw [wDelBar_mul ((hdif_Js p a).fun_mul (DifferentiableAt.fun_sum fun s _ ↦
                (hdif_J s k).fun_mul (hdif_g₁ p q s))) (hdif_J q a),
              hJΨ_wDelBar, mul_zero, zero_add,
              wDelBar_mul (hdif_Js p a) (DifferentiableAt.fun_sum fun s _ ↦
                (hdif_J s k).fun_mul (hdif_g₁ p q s)),
              wDelBar_star (hdif_J p a), hJΨ_wDel,
              wDelBar_sum Finset.univ fun s _ ↦ (hdif_J s k).fun_mul (hdif_g₁ p q s)]
            have hs_sum :
                ∑ s : Fin n, wDelBar k (fun w ↦ JΨ w s k * wDel s (fun ζ ↦ g₁ ζ p q) (Ψ w)) 0 =
                  wDelBar k (wDel k (fun ζ ↦ g₁ ζ p q)) 0 := by
              have h1 (s : Fin n) :
                  wDelBar k (fun w ↦ JΨ w s k * wDel s (fun ζ ↦ g₁ ζ p q) (Ψ w)) 0 =
                    (if s = k then (1 : ℂ) else 0) * wDelBar k (wDel s (fun ζ ↦ g₁ ζ p q)) 0 := by
                have hcomp_s :
                    wDelBar k (fun w ↦ wDel s (fun ζ ↦ g₁ ζ p q) (Ψ w)) 0 =
                      ∑ r : Fin n, star (jacMat Ψ 0 r k) *
                        wDelBar r (wDel s (fun ζ ↦ g₁ ζ p q)) (Ψ 0) :=
                  wDelBar_comp_holomorphic (F := wDel s (fun ζ ↦ g₁ ζ p q)) (Φ := Ψ)
                    (by rw [hΨ0]; exact (contDiffAt_wDel (hg₁_c2 p q)).differentiableAt (by simp))
                    (hΨ_cinf.differentiable (by simp) 0)
                rw [wDelBar_mul (hdif_J s k) (hdif_g₁ p q s), hJΨ_wDelBar, mul_zero, add_zero,
                  hcomp_s, hΨ_jac, hJΨ0, hΨ0]
                simp [Matrix.one_apply, apply_ite star, ite_mul, Finset.sum_ite_eq']
              rw [Finset.sum_congr rfl fun s _ ↦ h1 s]
              simp [ite_mul, Finset.sum_ite_eq']
            rw [hs_sum, hJΨ0, hΨ0]
            simp only [Matrix.one_apply, apply_ite star, star_one, star_zero, star_neg, ite_mul,
              one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Γ]
            split_ifs <;> ring
          rw [Finset.sum_congr rfl fun q _ ↦ hq q]
          simp [ite_mul, Finset.sum_ite_eq']
        rw [Finset.sum_congr rfl fun p _ ↦ hinner p]
        simp [Finset.sum_sub_distrib, ite_mul, Finset.sum_ite_eq']
      have hterm2 : wDelBar k (fun w ↦ ∑ p : Fin n, ∑ q : Fin n,
            star (JΨ w p a) * g₁ (Ψ w) p q * Γ q a k) 0 =
          ∑ q : Fin n, (-star (Γ q a k) + wDelBar k (fun ζ ↦ g₁ ζ a q) 0) * Γ q a k := by
        rw [wDelBar_sum Finset.univ fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
          ((hdif_Js p a).fun_mul (hdif_g₁0 p q)).mul_const _]
        have hp (p : Fin n) :
            wDelBar k (fun w ↦ ∑ q : Fin n, star (JΨ w p a) * g₁ (Ψ w) p q * Γ q a k) 0 =
              ∑ q : Fin n, ((if p = a then (1 : ℂ) else 0) * wDelBar k (fun ζ ↦ g₁ ζ p q) 0 -
                (if p = q then (1 : ℂ) else 0) * star (Γ p a k)) * Γ q a k := by
          rw [wDelBar_sum Finset.univ fun q _ ↦ ((hdif_Js p a).fun_mul (hdif_g₁0 p q)).mul_const _]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hcomp_0 :
              wDelBar k (fun w ↦ g₁ (Ψ w) p q) 0 =
                ∑ r : Fin n, star (jacMat Ψ 0 r k) * wDelBar r (fun ζ ↦ g₁ ζ p q) (Ψ 0) :=
            wDelBar_comp_holomorphic (F := fun ζ ↦ g₁ ζ p q) (Φ := Ψ)
              (by rw [hΨ0]; exact (hg₁_c2 p q).differentiableAt (by simp))
              (hΨ_cinf.differentiable (by simp) 0)
          rw [wDelBar_mul ((hdif_Js p a).fun_mul (hdif_g₁0 p q)) (differentiableAt_const _),
            wDelBar_const, mul_zero, zero_add, wDelBar_mul (hdif_Js p a) (hdif_g₁0 p q),
            wDelBar_star (hdif_J p a), hJΨ_wDel, hcomp_0, hΨ_jac, hJΨ0, hΨ0, hg₁_0]
          simp only [Matrix.one_apply, apply_ite star, star_one, star_zero, star_neg, ite_mul,
            one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl fun p _ ↦ hp p, Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hdbar_g₁ (q : Fin n) : wDelBar k (fun ζ ↦ g₁ ζ a q) 0 = star (Γ q a k) := by
        have heq : (fun ζ ↦ g₁ ζ a q) =ᶠ[𝓝 (0 : Fin n → ℂ)] fun ζ ↦ star (g₁ ζ q a) :=
          hg₁_herm.mono fun ζ hζ ↦ by
            simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hζ.eq a) q).symm
        rw [wDelBar_congr_of_eventuallyEq heq,
          wDelBar_star ((hg₁_c2 q a).differentiableAt (by simp)),
          show wDel k (fun ζ ↦ g₁ ζ q a) 0 = Γ q k a from rfl, hΓ_symm q k a]
      rw [hterm1, hterm2]
      simp_rw [hdbar_g₁, neg_add_cancel, zero_mul, Finset.sum_const_zero, sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hΓ_symm q k a, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    -- Now bound `‖wDelBar k (wDel k (g₁ · a a)) 0‖` and `‖Γ q a k‖`.
    have hΓ_norm (p r s : Fin n) : ‖Γ p r s‖ ≤ (n : ℝ) ^ 2 * M_Q ^ 3 * M₁ := by
      have heq : (fun ζ ↦ g₁ ζ p s) =
          fun ζ ↦ ∑ u : Fin n, ∑ v : Fin n, (star (Q u p) * Q v s) * g (L ζ) u v := by
        funext ζ; rw [hg₁_entry]; refine Finset.sum_congr rfl fun u _ ↦
          Finset.sum_congr rfl fun v _ ↦ by ring
      have hd (u v : Fin n) : DifferentiableAt ℝ (fun ζ ↦ g (L ζ) u v) 0 :=
        (hL0 ▸ (hg_c2 u v).differentiableAt (by simp)).comp 0
          ((hL_cinf.restrict_scalars ℝ).differentiable (by simp) 0)
      have hsum : Γ p r s =
          ∑ u : Fin n, ∑ v : Fin n, (star (Q u p) * Q v s) * wDel r (fun ζ ↦ g (L ζ) u v) 0 := by
        dsimp only [Γ]; rw [heq,
          wDel_sum Finset.univ fun u _ ↦ DifferentiableAt.fun_sum fun v _ ↦ (hd u v).const_mul _]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [wDel_sum Finset.univ fun v _ ↦ (hd u v).const_mul _]
        exact Finset.sum_congr rfl fun v _ ↦ wDel_const_mul _ (hd u v)
      rw [hsum]
      calc ‖∑ u : Fin n, ∑ v : Fin n, (star (Q u p) * Q v s) * wDel r (fun ζ ↦ g (L ζ) u v) 0‖
          ≤ ∑ u : Fin n, ∑ v : Fin n,
              ‖(star (Q u p) * Q v s) * wDel r (fun ζ ↦ g (L ζ) u v) 0‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ norm_sum_le _ _)
        _ ≤ ∑ _u : Fin n, ∑ _v : Fin n, (M_Q * M_Q) * (M₁ * M_Q) := by
            refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
            rw [norm_mul, norm_mul, norm_star]
            have hw := (norm_wDel_comp_affine_le ((hg_c2 u v).differentiableAt (by simp))
              Q_lin r).trans (mul_le_mul (hbound1 u v) hQ_norm (norm_nonneg _) hM₁)
            exact mul_le_mul (mul_le_mul (hQ_ent u p) (hQ_ent v s) (norm_nonneg _) hMQ_nonneg)
              hw (norm_nonneg _) (mul_nonneg hMQ_nonneg hMQ_nonneg)
        _ = (n : ℝ) ^ 2 * M_Q ^ 3 * M₁ := by simp [pow_succ]; ring
    have hg₁_2_norm : ‖wDelBar k (wDel k (fun ζ ↦ g₁ ζ a a)) 0‖ ≤ (n : ℝ) ^ 2 * M_Q ^ 4 * M₂ := by
      have heq : (fun ζ ↦ g₁ ζ a a) =
          fun ζ ↦ ∑ u : Fin n, ∑ v : Fin n, (star (Q u a) * Q v a) * g (L ζ) u v := by
        funext ζ; rw [hg₁_entry]; refine Finset.sum_congr rfl fun u _ ↦
          Finset.sum_congr rfl fun v _ ↦ by ring
      have hc2 (u v : Fin n) : ContDiffAt ℝ 2 (fun ζ ↦ g (L ζ) u v) 0 :=
        (hL0 ▸ hg_c2 u v).comp 0 ((hL_cinf.restrict_scalars ℝ).contDiffAt.of_le (by simp))
      have hdel_ev : wDel k (fun ζ ↦ g₁ ζ a a) =ᶠ[𝓝 (0 : Fin n → ℂ)]
          fun ζ ↦ ∑ u : Fin n, ∑ v : Fin n,
            (star (Q u a) * Q v a) * wDel k (fun x ↦ g (L x) u v) ζ := by
        have hda : ∀ᶠ ζ in 𝓝 (0 : Fin n → ℂ), ∀ u v, DifferentiableAt ℝ (fun x ↦ g (L x) u v) ζ :=
          Filter.eventually_all.mpr fun u ↦ Filter.eventually_all.mpr fun v ↦
            ((hc2 u v).eventually (by simp)).mono fun ζ hζ ↦ hζ.differentiableAt (by simp)
        filter_upwards [hda] with ζ hζ
        rw [heq, wDel_sum Finset.univ fun u _ ↦ DifferentiableAt.fun_sum fun v _ ↦
          (hζ u v).const_mul _]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [wDel_sum Finset.univ fun v _ ↦ (hζ u v).const_mul _]
        exact Finset.sum_congr rfl fun v _ ↦ wDel_const_mul _ (hζ u v)
      have hsum : wDelBar k (wDel k (fun ζ ↦ g₁ ζ a a)) 0 =
          ∑ u : Fin n, ∑ v : Fin n,
            (star (Q u a) * Q v a) * wDelBar k (wDel k (fun x ↦ g (L x) u v)) 0 := by
        rw [wDelBar_congr_of_eventuallyEq hdel_ev,
          wDelBar_sum Finset.univ fun u _ ↦ DifferentiableAt.fun_sum fun v _ ↦
            ((contDiffAt_wDel (hc2 u v)).differentiableAt (by simp)).const_mul _]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [wDelBar_sum Finset.univ fun v _ ↦
          ((contDiffAt_wDel (hc2 u v)).differentiableAt (by simp)).const_mul _]
        exact Finset.sum_congr rfl fun v _ ↦
          wDelBar_const_mul _ ((contDiffAt_wDel (hc2 u v)).differentiableAt (by simp))
      rw [hsum]
      calc ‖∑ u : Fin n, ∑ v : Fin n,
            (star (Q u a) * Q v a) * wDelBar k (wDel k (fun x ↦ g (L x) u v)) 0‖
          ≤ ∑ u : Fin n, ∑ v : Fin n,
              ‖(star (Q u a) * Q v a) * wDelBar k (wDel k (fun x ↦ g (L x) u v)) 0‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ norm_sum_le _ _)
        _ ≤ ∑ _u : Fin n, ∑ _v : Fin n, (M_Q * M_Q) * (M₂ * M_Q ^ 2) := by
            refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
            rw [norm_mul, norm_mul, norm_star]
            have hw := (norm_wDelBar_wDel_comp_affine_le (hg_c2 u v) Q_lin k).trans
              (mul_le_mul (hbound2 u v) (pow_le_pow_left₀ (norm_nonneg _) hQ_norm 2)
                (sq_nonneg _) hM₂)
            exact mul_le_mul (mul_le_mul (hQ_ent u a) (hQ_ent v a) (norm_nonneg _) hMQ_nonneg)
              hw (norm_nonneg _) (mul_nonneg hMQ_nonneg hMQ_nonneg)
        _ = (n : ℝ) ^ 2 * M_Q ^ 4 * M₂ := by simp [pow_succ]; ring
    rw [hdd]
    calc |(wDelBar k (wDel k (fun ζ ↦ g₁ ζ a a)) 0 -
            ∑ q : Fin n, ((‖Γ q a k‖ ^ 2 : ℝ) : ℂ)).re|
        ≤ ‖wDelBar k (wDel k (fun ζ ↦ g₁ ζ a a)) 0 -
            ∑ q : Fin n, ((‖Γ q a k‖ ^ 2 : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖wDelBar k (wDel k (fun ζ ↦ g₁ ζ a a)) 0‖ +
            ∑ q : Fin n, ‖((‖Γ q a k‖ ^ 2 : ℝ) : ℂ)‖ :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ (n : ℝ) ^ 2 * M_Q ^ 4 * M₂ +
            ∑ _q : Fin n, ((n : ℝ) ^ 2 * M_Q ^ 3 * M₁) ^ 2 := by
          refine add_le_add hg₁_2_norm (Finset.sum_le_sum fun q _ ↦ ?_)
          rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hΓ_norm q a k) 2
      _ = B_g := by simp [B_g]
  -- Step 6: Verify remaining hypotheses of `yau_pointwise_max_principle_euclid` and conclude.
  have hψhat : ContDiffAt ℝ 4 ψhat 0 :=
    (hΦ0 ▸ hψ).comp 0 ((hΦ_cinf.restrict_scalars ℝ).contDiffAt.of_le (by simp))
  have hfhat : ContDiffAt ℝ 2 fhat 0 :=
    (hΦ0 ▸ hf).comp 0 ((hΦ_cinf.restrict_scalars ℝ).contDiffAt.of_le (by simp))
  have hghat'_ev : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      ghat w + leviMat ψhat w = (jacMat Φ w)ᴴ * (g (Φ w) + leviMat ψ (Φ w)) * jacMat Φ w := by
    filter_upwards [hΦ_cinf.continuous.continuousAt.eventually (hΦ0 ▸ hψ.eventually (by simp))]
      with w hw
    change ghat w + leviMat (ψ ∘ Φ) w = _
    rw [leviMat_comp_holomorphic (hw.of_le (by norm_num)) (hΦ_cinf.contDiffAt.of_le (by simp)),
      hΦ_jac w]
    simp only [ghat, g₁, Φ, Function.comp_apply, Matrix.conjTranspose_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc]
  have hghat_eq (w : Fin n → ℂ) : ghat w = (jacMat Φ w)ᴴ * g (Φ w) * jacMat Φ w := by
    have hj := hΦ_jac w
    rw [hj]
    simp only [ghat, g₁, Φ, Function.comp_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hghat'0 : ghat 0 + leviMat ψhat 0 = Matrix.diagonal (fun i ↦ (lam i : ℂ)) := by
    rw [hghat'_ev.self_of_nhds, hΦ_jac, hJΨ0, Matrix.mul_one, hΦ0, hQB]
  have hma_hat : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      (ghat w + leviMat ψhat w).det = (Real.exp (fhat w) : ℂ) * (ghat w).det := by
    filter_upwards [hghat'_ev, hΦ_cinf.continuous.continuousAt.eventually (hΦ0 ▸ hma)]
      with w hwg' hwma
    have h1 := congrArg Matrix.det hwg'
    have h2 := congrArg Matrix.det (hghat_eq w)
    rw [h1, h2]
    simp only [Matrix.det_mul, hwma, fhat, Function.comp_apply]; ring
  have hmax_hat : IsLocalMax
      (fun w ↦ Real.log (((ghat w)⁻¹ * (ghat w + leviMat ψhat w)).trace.re) - A * ψhat w) 0 := by
    have hdetJ_ev : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), (jacMat Φ w).det ≠ 0 := by
      have hcd : ∀ p q, ContDiffAt ℝ 1 (fun w ↦ jacMat Φ w p q) 0 := fun p q ↦ by
        have heq : (fun w ↦ jacMat Φ w p q) = fun w ↦ ∑ r : Fin n, Q p r * JΨ w r q := by
          funext w; rw [hΦ_jac w, Matrix.mul_apply]
        rw [heq]
        exact ContDiffAt.sum fun r _ ↦
          contDiffAt_const.mul (((hJΨ_cinf r q).restrict_scalars ℝ).contDiffAt.of_le (by simp))
      have h0 : (jacMat Φ 0).det ≠ 0 := by rw [hΦ_jac, hJΨ0, Matrix.mul_one]; exact hQ_det
      exact (contDiffAt_det' hcd).continuousAt.eventually_ne h0
    have hg_det0 : (g z₀).det ≠ 0 := by
      have h1 := congrArg Matrix.det hQA
      simp only [Matrix.det_mul, Matrix.det_one] at h1
      exact fun h0 ↦ one_ne_zero (by rw [← h1, h0, mul_zero, zero_mul])
    have hg_det_ev : ∀ᶠ y in 𝓝 z₀, (g y).det ≠ 0 :=
      (contDiffAt_det' hg_c2).continuousAt.eventually_ne hg_det0
    have heq_H :
        (fun w ↦ Real.log (((ghat w)⁻¹ * (ghat w + leviMat ψhat w)).trace.re) - A * ψhat w) =ᶠ[
          𝓝 (0 : Fin n → ℂ)]
        (fun w ↦ Real.log (((g (Φ w))⁻¹ * (g (Φ w) + leviMat ψ (Φ w))).trace.re) -
          A * ψ (Φ w)) := by
      filter_upwards [hghat'_ev, hdetJ_ev,
        hΦ_cinf.continuous.continuousAt.eventually (hΦ0 ▸ hg_det_ev)] with w hwg' hJdet hgdet
      have htr : ((ghat w)⁻¹ * (ghat w + leviMat ψhat w)).trace =
          ((g (Φ w))⁻¹ * (g (Φ w) + leviMat ψ (Φ w))).trace := by
        rw [hwg', hghat_eq w]; exact trace_conj_inv_mul hJdet hgdet
      simp only [htr]; rfl
    have hcomp_max : IsLocalMax
        (fun w ↦ Real.log (((g (Φ w))⁻¹ * (g (Φ w) + leviMat ψ (Φ w))).trace.re) -
          A * ψ (Φ w)) 0 :=
      (hΦ_cinf.continuous.continuousAt.eventually (hΦ0 ▸ hmax)).mono fun w hw ↦ by
        simpa [hΦ0] using hw
    exact hcomp_max.congr heq_H.symm
  have hineq := yau_pointwise_max_principle_euclid hn0 hghat_c2 hghat_herm hghat_symm hψhat hfhat
    hlam hghat_0 hdghat_0 hghat'0 hma_hat hcurv_ghat hmax_hat
  -- Step 7: Identify `∑ a, Re(leviForm f̂ 0 e_a e_a) = ((g z₀)⁻¹ * leviMat f z₀).trace.re`.
  have htr_f : ∑ a : Fin n, (leviForm fhat 0 (eVec a) (eVec a)).re =
      ((g z₀)⁻¹ * leviMat f z₀).trace.re := by
    have hJΦ0 : jacMat Φ 0 = Q := by rw [hΦ_jac, hJΨ0, Matrix.mul_one]
    have hfhat_mat : leviMat fhat 0 = Qᴴ * leviMat f z₀ * Q := by
      rw [show fhat = f ∘ Φ from rfl,
        leviMat_comp_holomorphic (hΦ0 ▸ hf) (hΦ_cinf.contDiffAt.of_le (by simp)), hΦ0, hJΦ0]
    have htr : (leviMat fhat 0).trace = ((g z₀)⁻¹ * leviMat f z₀).trace := by
      rw [hfhat_mat, hginv, Matrix.trace_mul_comm _ Q, ← Matrix.mul_assoc]
    calc ∑ a : Fin n, (leviForm fhat 0 (eVec a) (eVec a)).re
        = (∑ a : Fin n, leviMat fhat 0 a a).re := by simp [leviMat_def, Complex.re_sum]
      _ = (leviMat fhat 0).trace.re := rfl
      _ = ((g z₀)⁻¹ * leviMat f z₀).trace.re := congrArg Complex.re htr
  rw [htr_f] at hineq
  exact ⟨lam, hlam, htr_z0, hprod_lam, hineq⟩

/-- **Yau's inequality in general holomorphic coordinates via quadratic Kähler normal coordinates**:
given a Kähler Hermitian matrix function `g`, `C⁴` potential `ψ`, `C²` RHS `f`, and uniform
background bounds `(c_low, M₁, M₂, Mf₂)` at a local maximum `z₀` of
`log tr(g⁻¹(g + leviMat ψ)) - A ψ`, deduces the local-maximum inequality with `B_f = n Mf₂ M_Q²`
from `yau_normal_coords_ineq_trace`. -/
lemma yau_normal_coords_ineq (hn0 : 0 < n) {z₀ : Fin n → ℂ}
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {ψ f : (Fin n → ℂ) → ℝ}
    (hg_c2 : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) z₀)
    (hg_herm : ∀ᶠ y in 𝓝 z₀, (g y).IsHermitian)
    (hg_symm : ∀ᶠ y in 𝓝 z₀, ∀ k i j,
      wDel k (fun z ↦ g z i j) y = wDel j (fun z ↦ g z i k) y)
    (hψ : ContDiffAt ℝ 4 ψ z₀) (hf : ContDiffAt ℝ 2 f z₀)
    (hg_pos : (g z₀).PosDef) (hg'_pos : (g z₀ + leviMat ψ z₀).PosDef)
    (hma : ∀ᶠ y in 𝓝 z₀, (g y + leviMat ψ y).det = (Real.exp (f y) : ℂ) * (g y).det)
    {c_low M₁ M₂ Mf₂ A : ℝ} (hc : 0 < c_low) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hMf₂ : 0 ≤ Mf₂)
    (hlow_g : ∀ v : Fin n → ℂ, c_low * ∑ j : Fin n, ‖v j‖ ^ 2 ≤ (star v ⬝ᵥ (g z₀ *ᵥ v)).re)
    (hbound1 : ∀ i j, ‖fderiv ℝ (fun y ↦ g y i j) z₀‖ ≤ M₁)
    (hbound2 : ∀ i j, ‖fderiv ℝ (fderiv ℝ (fun y ↦ g y i j)) z₀‖ ≤ M₂)
    (hboundf : ‖fderiv ℝ (fderiv ℝ f) z₀‖ ≤ Mf₂)
    (hmax : IsLocalMax
      (fun y ↦ Real.log (((g y)⁻¹ * (g y + leviMat ψ y)).trace.re) - A * ψ y) z₀) :
    let M_Q := Real.sqrt ((n : ℝ) / c_low)
    let B_g := (n : ℝ) ^ 2 * M_Q ^ 4 * M₂ + (n : ℝ) * ((n : ℝ) ^ 2 * M_Q ^ 3 * M₁) ^ 2
    let B_f := (n : ℝ) * Mf₂ * M_Q ^ 2
    ∃ lam : Fin n → ℝ, (∀ i, 0 < lam i) ∧
      ((g z₀)⁻¹ * (g z₀ + leviMat ψ z₀)).trace.re = ∑ i : Fin n, lam i ∧
      ∏ i : Fin n, lam i = Real.exp (f z₀) ∧
      (-B_f - (n : ℝ) ^ 2 * B_g) / (∑ i : Fin n, lam i) +
        (A - B_g) * (∑ i : Fin n, (lam i)⁻¹) - A * (n : ℝ) ≤ 0 := by
  intro M_Q B_g B_f
  obtain ⟨lam, hlam, htr_z0, hprod_lam, hineq⟩ :=
    yau_normal_coords_ineq_trace hn0 hg_c2 hg_herm hg_symm hψ hf hg_pos hg'_pos hma
      hc hM₁ hM₂ hlow_g hbound1 hbound2 hmax
  obtain ⟨Q, _, _, hQA, _⟩ := exists_simultaneous_diag_posDef hg_pos hg_pos
  have hQ_det : Q.det ≠ 0 := by
    have h1 := congrArg Matrix.det hQA
    simp only [Matrix.det_mul, Matrix.det_one] at h1
    exact fun h0 ↦ one_ne_zero (by rw [← h1, h0, mul_zero])
  have hQH_unit : IsUnit Qᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hQ_det)
  have hginv : (g z₀)⁻¹ = Q * Qᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 : Qᴴ * (g z₀ * (Q * Qᴴ)) = Qᴴ := by
      calc Qᴴ * (g z₀ * (Q * Qᴴ)) = (Qᴴ * g z₀ * Q) * Qᴴ := by simp [Matrix.mul_assoc]
        _ = Qᴴ := by rw [hQA, Matrix.one_mul]
    have h2 := congrArg (fun X ↦ (Qᴴ)⁻¹ * X) h1
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQH_unit] using h2
  let Q_CLM : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := Q.mulVecLin.toContinuousLinearMap
  let Q_lin : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := Q_CLM.restrictScalars ℝ
  have hQ_norm : ‖Q_lin‖ ≤ M_Q := opNorm_mulVec_le_of_posDef_conj hc hQA hlow_g
  have hMQ_nonneg : 0 ≤ M_Q := Real.sqrt_nonneg _
  let L : (Fin n → ℂ) → (Fin n → ℂ) := fun ζ ↦ z₀ + Q_CLM ζ
  have hL_cinf : ContDiff ℂ ∞ L := contDiff_const.add Q_CLM.contDiff
  have hL_fderiv : fderiv ℂ L 0 = Q_CLM := by
    have h : HasFDerivAt L Q_CLM 0 := by
      simpa [L] using (hasFDerivAt_const z₀ (0 : Fin n → ℂ)).add Q_CLM.hasFDerivAt
    exact h.fderiv
  have hL_jac : jacMat L 0 = Q := by
    ext p q; simp [jacMat, hL_fderiv, Q_CLM, Matrix.mulVec, dotProduct, eVec_def, Pi.single_apply]
  have hL0 : L 0 = z₀ := by simp [L]
  have htr_eq : ((g z₀)⁻¹ * leviMat f z₀).trace.re =
      ∑ a : Fin n, (leviForm (f ∘ L) 0 (eVec a) (eVec a)).re := by
    have hmat : leviMat (f ∘ L) 0 = Qᴴ * leviMat f z₀ * Q := by
      rw [leviMat_comp_holomorphic (hL0 ▸ hf) (hL_cinf.contDiffAt.of_le (by simp)), hL0, hL_jac]
    have htr : (leviMat (f ∘ L) 0).trace = ((g z₀)⁻¹ * leviMat f z₀).trace := by
      rw [hmat, hginv, Matrix.trace_mul_comm _ Q, ← Matrix.mul_assoc]
    calc ((g z₀)⁻¹ * leviMat f z₀).trace.re
        = (leviMat (f ∘ L) 0).trace.re := congrArg Complex.re htr.symm
      _ = (∑ a : Fin n, leviMat (f ∘ L) 0 a a).re := rfl
      _ = ∑ a : Fin n, (leviForm (f ∘ L) 0 (eVec a) (eVec a)).re := by
          simp [leviMat_def, Complex.re_sum]
  have hf_low : -B_f ≤ ((g z₀)⁻¹ * leviMat f z₀).trace.re := by
    rw [htr_eq]
    have hper (a : Fin n) : -(Mf₂ * M_Q ^ 2) ≤ (leviForm (f ∘ L) 0 (eVec a) (eVec a)).re := by
      have hcomp := leviForm_comp_apply (hL0 ▸ hf) (hL_cinf.contDiffAt.of_le (by simp))
        (eVec a) (eVec a)
      have hv : fderiv ℂ L 0 (eVec a) = Q_lin (eVec a) :=
        congrArg (fun T : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) ↦ T (eVec a)) hL_fderiv
      rw [hcomp, hL0, hv, re_leviForm_apply]
      have hnorm_v : ‖Q_lin (eVec a)‖ ≤ M_Q :=
        (Q_lin.le_opNorm (eVec a)).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (norm_eVec_le_one a)).trans hQ_norm)
      have hnorm_Iv : ‖Complex.I • Q_lin (eVec a)‖ ≤ M_Q := by
        rw [norm_smul, Complex.norm_I, one_mul]; exact hnorm_v
      have hb (u : Fin n → ℂ) (hu : ‖u‖ ≤ M_Q) :
          |fderiv ℝ (fderiv ℝ f) z₀ u u| ≤ Mf₂ * M_Q ^ 2 := by
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ (fderiv ℝ f) z₀ u u‖
            ≤ ‖fderiv ℝ (fderiv ℝ f) z₀ u‖ * ‖u‖ := (fderiv ℝ (fderiv ℝ f) z₀ u).le_opNorm u
          _ ≤ (‖fderiv ℝ (fderiv ℝ f) z₀‖ * ‖u‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) z₀).le_opNorm u) (norm_nonneg _)
          _ ≤ (Mf₂ * M_Q) * M_Q :=
              mul_le_mul (mul_le_mul hboundf hu (norm_nonneg _) hMf₂) hu (norm_nonneg _)
                (mul_nonneg hMf₂ hMQ_nonneg)
          _ = Mf₂ * M_Q ^ 2 := by ring
      have h1 := (abs_le.mp (hb (Q_lin (eVec a)) hnorm_v)).1
      have h2 := (abs_le.mp (hb (Complex.I • Q_lin (eVec a)) hnorm_Iv)).1
      have hnonneg : 0 ≤ Mf₂ * M_Q ^ 2 := mul_nonneg hMf₂ (sq_nonneg _)
      linarith
    calc -B_f = ∑ _a : Fin n, -(Mf₂ * M_Q ^ 2) := by simp [B_f, mul_assoc]
      _ ≤ ∑ a : Fin n, (leviForm (f ∘ L) 0 (eVec a) (eVec a)).re :=
          Finset.sum_le_sum fun a _ ↦ hper a
  have hS_pos : 0 < ∑ i : Fin n, lam i :=
    Finset.sum_pos (fun i _ ↦ hlam i) ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  refine ⟨lam, hlam, htr_z0, hprod_lam, ?_⟩
  have hdiv : (-B_f - (n : ℝ) ^ 2 * B_g) / ∑ i : Fin n, lam i ≤
      (((g z₀)⁻¹ * leviMat f z₀).trace.re - (n : ℝ) ^ 2 * B_g) / ∑ i : Fin n, lam i :=
    div_le_div_of_nonneg_right (by linarith) hS_pos.le
  linarith

end KahlerNormalCoords

end PaperLib.Geometry.ComplexGeometricAnalysis
