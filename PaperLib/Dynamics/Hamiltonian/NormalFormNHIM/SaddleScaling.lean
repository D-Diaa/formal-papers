module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Canonical Symplectic Scaling and 1D Hyperbolic Saddle Monodromy

Foundations under standard Lean axioms for canonical symplectic rescaling of 1D hyperbolic saddle
Hamiltonians, matrix exponential solutions of linear variational equations, conjugation to the
symmetric hyperbolic monodromy matrix, and exact Gutzwiller determinant identities:

- **Block-diagonal matrix exponential ODE characterization**: `Dynamics.exp_smul_eq_of_hasDerivAt`
  and `Dynamics.exp_smul_fromBlocks_diag`.
- **Canonical symplectic scaling**: `Dynamics.unscaledSaddleHamiltonian`,
  `Dynamics.scaledSaddleHamiltonian`, and `Dynamics.symplecticScalingEquiv` preserving
  `TauCeti.stdSymplecticForm` and pulling back $H_\lambda$ to $H_{m, \lambda}$.
- **Matrix exponentials and conjugation**: `Dynamics.exp_smul_scaledSaddleGenMat`,
  `Dynamics.exp_smul_unscaledSaddleGenMat`, `Dynamics.saddleScalingMat_conj_unscaledSaddleGenMat`,
  and `Dynamics.saddleScalingMat_conj_unscaledSaddleMonodromy`.
- **Eigenvalues and Gutzwiller determinant**: `Dynamics.det_scaledSaddleGenMat_sub_smul_one`,
  `Dynamics.det_symmetricHyperbolicMonodromy`,
  `Dynamics.det_symmetricHyperbolicMonodromy_sub_smul_one`,
  `Dynamics.det_symmetricHyperbolicMonodromy_sub_one`, and
  `Dynamics.inv_sqrt_abs_det_symmetricHyperbolicMonodromy_sub_one`.
-/

@[expose] public section

namespace Dynamics

open Filter Set
open scoped InnerProductSpace Matrix Topology

section Helpers

private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | n, hn⟩; · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j; rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one j with rfl | rfl
  exacts [h00, h01, h10, h11]

private lemma mat2_conj_diag {s : ℝ} (hs : s ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then s else s⁻¹) else 0) * M *
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then s⁻¹ else s) else 0) =
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then M 0 0 else s ^ 2 * M 0 1)
      else (if j = 0 then s⁻¹ ^ 2 * M 1 0 else M 1 1) := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> (simp [Matrix.mul_apply]; field_simp [hs])

private lemma hasDerivAt_cosh_mul (a s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.cosh (a * r)) (a * Real.sinh (a * s)) s :=
  ((Real.hasDerivAt_cosh (a * s)).comp s ((hasDerivAt_id s).const_mul a)).congr_deriv (by ring)

private lemma hasDerivAt_sinh_mul (a s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.sinh (a * r)) (a * Real.cosh (a * s)) s :=
  ((Real.hasDerivAt_sinh (a * s)).comp s ((hasDerivAt_id s).const_mul a)).congr_deriv (by ring)

section MatrixODE

open scoped Matrix.Norms.Operator

/-- Uniqueness of matrix exponential solutions to the linear ODE $f'(s) = Y f(s)$, $f(0) = I$. -/
theorem exp_smul_eq_of_hasDerivAt {m : Type*} [Fintype m] [DecidableEq m]
    (Y : Matrix m m ℝ) (f : ℝ → Matrix m m ℝ) (hf0 : f 0 = 1)
    (hderiv : ∀ s : ℝ, ∀ i j : m, HasDerivAt (fun r : ℝ ↦ f r i j) ((Y * f s) i j) s) (t : ℝ) :
    NormedSpace.exp (t • Y) = f t := by
  have hf_mat : ∀ s : ℝ, HasDerivAt f (Y * f s) s := fun s ↦
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hderiv s i j
  have hprod : ∀ s : ℝ, HasDerivAt (fun r ↦ NormedSpace.exp ((-r) • Y) * f r) 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun r ↦ NormedSpace.exp (r • (-Y)))
        (NormedSpace.exp (s • (-Y)) * (-Y)) s := hasDerivAt_exp_smul_const (-Y) s
    have hexp' : HasDerivAt (fun r ↦ NormedSpace.exp ((-r) • Y))
        (NormedSpace.exp ((-s) • Y) * (-Y)) s := by simpa only [neg_smul, smul_neg] using hexp
    exact (hexp'.mul (hf_mat s)).congr_deriv (by rw [mul_neg, neg_mul, mul_assoc, neg_add_cancel])
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hprod s).differentiableAt)
    (fun s ↦ (hprod s).deriv) t 0
  simp only [neg_zero, zero_smul, NormedSpace.exp_zero, hf0, Matrix.one_mul] at hconst
  calc NormedSpace.exp (t • Y)
      = NormedSpace.exp (t • Y) * (NormedSpace.exp ((-t) • Y) * f t) := by
          rw [hconst, Matrix.mul_one]
    _ = (NormedSpace.exp (t • Y) * NormedSpace.exp ((-t) • Y)) * f t :=
          (Matrix.mul_assoc _ _ _).symm
    _ = f t := by rw [neg_smul, Matrix.exp_mul_exp_neg, Matrix.one_mul]

/-- Matrix exponential of a block-diagonal real matrix $\mathrm{diag}(A, D)$. -/
theorem exp_smul_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℝ) (D : Matrix n n ℝ) (t : ℝ) :
    NormedSpace.exp (t • Matrix.fromBlocks A 0 0 D) =
      Matrix.fromBlocks (NormedSpace.exp (t • A)) 0 0 (NormedSpace.exp (t • D)) := by
  have hf0 : Matrix.fromBlocks (NormedSpace.exp ((0 : ℝ) • A)) 0 0
      (NormedSpace.exp ((0 : ℝ) • D)) = 1 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [zero_smul, NormedSpace.exp_zero, Matrix.one_apply]
  refine exp_smul_eq_of_hasDerivAt (Matrix.fromBlocks A 0 0 D)
    (fun s ↦ Matrix.fromBlocks (NormedSpace.exp (s • A)) 0 0 (NormedSpace.exp (s • D))) hf0
    (fun s i j ↦ ?_) t
  have hmul : Matrix.fromBlocks A 0 0 D *
      Matrix.fromBlocks (NormedSpace.exp (s • A)) 0 0 (NormedSpace.exp (s • D)) =
      Matrix.fromBlocks (NormedSpace.exp (s • A) * A) 0 0 (NormedSpace.exp (s • D) * D) := by
    rw [Matrix.fromBlocks_multiply]
    simp [(Commute.refl A).smul_left s |>.exp_left.eq,
      (Commute.refl D).smul_left s |>.exp_left.eq]
  rw [hmul]; rcases i with i | i <;> rcases j with j | j
  · exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_exp_smul_const A s) i) j
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_exp_smul_const D s) i) j

end MatrixODE

end Helpers

/-! ### Canonical symplectic scaling of 1D hyperbolic saddle Hamiltonians -/

section SaddleScaling

/-- Unscaled 1D hyperbolic saddle Hamiltonian $H_{m, \lambda}(q, p) = \frac{p^2}{2m} -
\frac{m \lambda^2}{2} q^2$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def unscaledSaddleHamiltonian (m lam : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / (2 * m) - m * lam ^ 2 / 2 * z.1 ^ 2

/-- Definitional expansion of `Dynamics.unscaledSaddleHamiltonian`. -/
lemma unscaledSaddleHamiltonian_def (m lam : ℝ) (z : ℝ × ℝ) :
    unscaledSaddleHamiltonian m lam z = z.2 ^ 2 / (2 * m) - m * lam ^ 2 / 2 * z.1 ^ 2 := rfl

@[simp, grind =] lemma unscaledSaddleHamiltonian_apply (m lam q p : ℝ) :
    unscaledSaddleHamiltonian m lam (q, p) = p ^ 2 / (2 * m) - m * lam ^ 2 / 2 * q ^ 2 := rfl

/-- Fréchet derivative of `Dynamics.unscaledSaddleHamiltonian`. -/
lemma hasFDerivAt_unscaledSaddleHamiltonian (m lam : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (unscaledSaddleHamiltonian m lam)
      ((innerSL ℝ (-(m * lam ^ 2 * z.1))).coprod (innerSL ℝ (z.2 / m))) z := by
  rw [show unscaledSaddleHamiltonian m lam =
      fun y : ℝ × ℝ ↦ y.2 ^ 2 * (2 * m)⁻¹ + (-(m * lam ^ 2 / 2)) * y.1 ^ 2 from
    funext fun y ↦ by simp only [unscaledSaddleHamiltonian_def, div_eq_mul_inv]; ring]
  refine ((((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).pow 2).mul_const (2 * m)⁻¹).add
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).pow 2).const_mul (-(m * lam ^ 2 / 2)))).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ by simp [innerSL_apply_apply]; ring)

/-- Hamilton's equations for `Dynamics.unscaledSaddleHamiltonian`:
$X_H(q, p) = (p/m, m\lambda^2 q)$. -/
@[simp, grind =]
theorem stdSymplecticForm_hamiltonianVectorField_unscaledSaddleHamiltonian
    (m lam : ℝ) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (unscaledSaddleHamiltonian m lam) z = (z.2 / m, m * lam ^ 2 * z.1) := by
  simpa using TauCeti.stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_unscaledSaddleHamiltonian m lam z)

/-- Canonically scaled 1D hyperbolic saddle Hamiltonian
$H_\lambda(x, \xi) = \frac{\lambda}{2}(\xi^2 - x^2)$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def scaledSaddleHamiltonian (lam : ℝ) (z : ℝ × ℝ) : ℝ :=
  (lam / 2) * (z.2 ^ 2 - z.1 ^ 2)

/-- Definitional expansion of `Dynamics.scaledSaddleHamiltonian`. -/
lemma scaledSaddleHamiltonian_def (lam : ℝ) (z : ℝ × ℝ) :
    scaledSaddleHamiltonian lam z = (lam / 2) * (z.2 ^ 2 - z.1 ^ 2) := rfl

@[simp, grind =] lemma scaledSaddleHamiltonian_apply (lam x ξ : ℝ) :
    scaledSaddleHamiltonian lam (x, ξ) = (lam / 2) * (ξ ^ 2 - x ^ 2) := rfl

/-- Fréchet derivative of `Dynamics.scaledSaddleHamiltonian`. -/
lemma hasFDerivAt_scaledSaddleHamiltonian (lam : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (scaledSaddleHamiltonian lam)
      ((innerSL ℝ (-(lam * z.1))).coprod (innerSL ℝ (lam * z.2))) z :=
  ((((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).pow 2).sub
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).pow 2)).const_mul (lam / 2)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dx, dξ⟩ ↦ by simp [innerSL_apply_apply]; ring)

/-- Hamilton's equations for `Dynamics.scaledSaddleHamiltonian`:
$X_{H_\lambda}(x, \xi) = (\lambda \xi, \lambda x)$. -/
@[simp, grind =]
theorem stdSymplecticForm_hamiltonianVectorField_scaledSaddleHamiltonian
    (lam : ℝ) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (scaledSaddleHamiltonian lam) z = (lam * z.2, lam * z.1) := by
  simpa using TauCeti.stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_scaledSaddleHamiltonian lam z)

/-- Canonical linear symplectic scaling $(q, p) \mapsto (q \sqrt{m\lambda}, p / \sqrt{m\lambda})$
for $m > 0$ and $\lambda > 0$. -/
noncomputable def symplecticScalingEquiv (m lam : ℝ) (hm : 0 < m) (hlam : 0 < lam) :
    (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (z.1 * Real.sqrt (m * lam), z.2 / Real.sqrt (m * lam))
  invFun w := (w.1 / Real.sqrt (m * lam), w.2 * Real.sqrt (m * lam))
  map_add' _ _ := by ext <;> dsimp <;> ring
  map_smul' _ _ := by ext <;> dsimp <;> ring
  left_inv z := by
    have hs : Real.sqrt (m * lam) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hm hlam)).ne'
    ext <;> dsimp; · exact mul_div_cancel_right₀ z.1 hs
    · exact div_mul_cancel₀ z.2 hs
  right_inv w := by
    have hs : Real.sqrt (m * lam) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hm hlam)).ne'
    ext <;> dsimp; · exact div_mul_cancel₀ w.1 hs
    · exact mul_div_cancel_right₀ w.2 hs

@[simp, grind =]
lemma symplecticScalingEquiv_apply (m lam : ℝ) (hm : 0 < m) (hlam : 0 < lam) (z : ℝ × ℝ) :
    symplecticScalingEquiv m lam hm hlam z =
      (z.1 * Real.sqrt (m * lam), z.2 / Real.sqrt (m * lam)) := rfl

@[simp, grind =]
lemma symplecticScalingEquiv_symm_apply (m lam : ℝ) (hm : 0 < m) (hlam : 0 < lam) (w : ℝ × ℝ) :
    (symplecticScalingEquiv m lam hm hlam).symm w =
      (w.1 / Real.sqrt (m * lam), w.2 * Real.sqrt (m * lam)) := rfl

/-- `Dynamics.symplecticScalingEquiv` preserves `TauCeti.stdSymplecticForm`. -/
@[grind =]
theorem stdSymplecticForm_symplecticScalingEquiv (m lam : ℝ) (hm : 0 < m) (hlam : 0 < lam)
    (u v : ℝ × ℝ) :
    TauCeti.stdSymplecticForm (symplecticScalingEquiv m lam hm hlam u)
      (symplecticScalingEquiv m lam hm hlam v) = TauCeti.stdSymplecticForm u v := by
  have hs : Real.sqrt (m * lam) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hm hlam)).ne'
  simp only [TauCeti.stdSymplecticForm_apply, symplecticScalingEquiv_apply, RCLike.inner_apply,
    conj_trivial]; field_simp [hs]

/-- `Dynamics.symplecticScalingEquiv` pulls back `Dynamics.scaledSaddleHamiltonian lam` to
`Dynamics.unscaledSaddleHamiltonian m lam`. -/
@[grind =]
theorem scaledSaddleHamiltonian_symplecticScalingEquiv (m lam : ℝ) (hm : 0 < m) (hlam : 0 < lam)
    (z : ℝ × ℝ) :
    scaledSaddleHamiltonian lam (symplecticScalingEquiv m lam hm hlam z) =
      unscaledSaddleHamiltonian m lam z := by
  have hsq : Real.sqrt (m * lam) ^ 2 = m * lam := Real.sq_sqrt (mul_pos hm hlam).le
  simp only [scaledSaddleHamiltonian_apply, symplecticScalingEquiv_apply,
    unscaledSaddleHamiltonian_def, div_pow, mul_pow, hsq]; field_simp [hm.ne', hlam.ne']

/-- Infinitesimal generator matrix $\begin{pmatrix} 0 & 1/m \\ m\lambda^2 & 0 \end{pmatrix}$. -/
noncomputable def unscaledSaddleGenMat (m lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else 1 / m) else (if j = 0 then m * lam ^ 2 else 0)

/-- Definitional expansion of `Dynamics.unscaledSaddleGenMat`. -/
lemma unscaledSaddleGenMat_def (m lam : ℝ) :
    unscaledSaddleGenMat m lam = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else 1 / m) else (if j = 0 then m * lam ^ 2 else 0) := rfl

@[simp, grind =] lemma unscaledSaddleGenMat_apply (m lam : ℝ) (i j : Fin 2) :
    unscaledSaddleGenMat m lam i j =
      if i = 0 then (if j = 0 then 0 else 1 / m) else (if j = 0 then m * lam ^ 2 else 0) := rfl

/-- Infinitesimal generator matrix $\begin{pmatrix} 0 & \lambda \\ \lambda & 0 \end{pmatrix}$. -/
def scaledSaddleGenMat (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else lam

/-- Definitional expansion of `Dynamics.scaledSaddleGenMat`. -/
lemma scaledSaddleGenMat_def (lam : ℝ) :
    scaledSaddleGenMat lam = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else lam := rfl

@[simp, grind =] lemma scaledSaddleGenMat_apply (lam : ℝ) (i j : Fin 2) :
    scaledSaddleGenMat lam i j = if i = j then 0 else lam := rfl

/-- Characteristic polynomial of `Dynamics.scaledSaddleGenMat lam`:
$\det(A_{\mathrm{reac}} - \mu I_2) = \mu^2 - \lambda^2$. -/
theorem det_scaledSaddleGenMat_sub_smul_one (lam μ : ℝ) :
    (scaledSaddleGenMat lam - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = μ ^ 2 - lam ^ 2 := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, scaledSaddleGenMat_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one, zero_ne_one, mul_zero, sub_zero,
    one_ne_zero]
  ring

/-- Time-$t$ monodromy matrix of the unscaled hyperbolic saddle flow. -/
noncomputable def unscaledSaddleMonodromy (m lam t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then Real.cosh (lam * t)
      else if lam = 0 then t / m else Real.sinh (lam * t) / (m * lam)
    else if j = 0 then m * lam * Real.sinh (lam * t) else Real.cosh (lam * t)

/-- Definitional expansion of `Dynamics.unscaledSaddleMonodromy`. -/
lemma unscaledSaddleMonodromy_def (m lam t : ℝ) :
    unscaledSaddleMonodromy m lam t = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then
        if j = 0 then Real.cosh (lam * t)
        else if lam = 0 then t / m else Real.sinh (lam * t) / (m * lam)
      else if j = 0 then m * lam * Real.sinh (lam * t) else Real.cosh (lam * t) := rfl

@[simp, grind =] lemma unscaledSaddleMonodromy_apply (m lam t : ℝ) (i j : Fin 2) :
    unscaledSaddleMonodromy m lam t i j =
      if i = 0 then
        if j = 0 then Real.cosh (lam * t)
        else if lam = 0 then t / m else Real.sinh (lam * t) / (m * lam)
      else if j = 0 then m * lam * Real.sinh (lam * t) else Real.cosh (lam * t) := rfl

/-- Upper-right entry of `Dynamics.unscaledSaddleMonodromy` for nonzero saddle rate $\lambda \ne 0$.
-/
@[grind =]
lemma unscaledSaddleMonodromy_zero_one_of_ne_zero {m lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    unscaledSaddleMonodromy m lam t 0 1 = Real.sinh (lam * t) / (m * lam) := by
  simp [unscaledSaddleMonodromy_apply, hlam]

/-- Symmetric hyperbolic monodromy matrix
$M_{\mathrm{hyp}}(x) = \begin{pmatrix} \cosh x & \sinh x \\ \sinh x & \cosh x \end{pmatrix}$. -/
noncomputable def symmetricHyperbolicMonodromy (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then Real.cosh x else Real.sinh x

/-- Definitional expansion of `Dynamics.symmetricHyperbolicMonodromy`. -/
lemma symmetricHyperbolicMonodromy_def (x : ℝ) :
    symmetricHyperbolicMonodromy x =
      Matrix.of fun i j : Fin 2 ↦ if i = j then Real.cosh x else Real.sinh x := rfl

@[simp, grind =] lemma symmetricHyperbolicMonodromy_apply (x : ℝ) (i j : Fin 2) :
    symmetricHyperbolicMonodromy x i j = if i = j then Real.cosh x else Real.sinh x := rfl

@[simp, grind =] lemma symmetricHyperbolicMonodromy_zero : symmetricHyperbolicMonodromy 0 = 1 :=
  mat2_ext (by simp) (by simp) (by simp) (by simp)

/-- Exponential of `t • scaledSaddleGenMat lam` equals `symmetricHyperbolicMonodromy (lam * t)`. -/
theorem exp_smul_scaledSaddleGenMat (lam t : ℝ) :
    NormedSpace.exp (t • scaledSaddleGenMat lam) = symmetricHyperbolicMonodromy (lam * t) := by
  refine exp_smul_eq_of_hasDerivAt (scaledSaddleGenMat lam)
    (fun s ↦ symmetricHyperbolicMonodromy (lam * s)) (by simp) (fun s i j ↦ ?_) t
  rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one j with rfl | rfl
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_cosh_mul lam s
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_sinh_mul lam s
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_sinh_mul lam s
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_cosh_mul lam s

/-- Exponential of `t • unscaledSaddleGenMat m lam` equals `unscaledSaddleMonodromy m lam t` for
every nonzero mass $m \ne 0$. -/
theorem exp_smul_unscaledSaddleGenMat {m : ℝ} (hm : m ≠ 0) (lam t : ℝ) :
    NormedSpace.exp (t • unscaledSaddleGenMat m lam) = unscaledSaddleMonodromy m lam t := by
  refine exp_smul_eq_of_hasDerivAt (unscaledSaddleGenMat m lam)
    (unscaledSaddleMonodromy m lam) (mat2_ext (by simp) (by simp) (by simp) (by simp))
    (fun s i j ↦ ?_) t
  rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one j with rfl | rfl
  · simpa [show (unscaledSaddleGenMat m lam * unscaledSaddleMonodromy m lam s) 0 0 =
        lam * Real.sinh (lam * s) by
      simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hm]] using hasDerivAt_cosh_mul lam s
  · by_cases hlam : lam = 0
    · subst hlam
      rw [show (fun r : ℝ ↦ unscaledSaddleMonodromy m 0 r 0 1) = fun r : ℝ ↦ r * m⁻¹ by
          ext r; simp [div_eq_mul_inv],
        show (unscaledSaddleGenMat m 0 * unscaledSaddleMonodromy m 0 s) 0 1 = m⁻¹ by
          simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]]
      simpa using (hasDerivAt_id s).mul_const m⁻¹
    · rw [show (fun r : ℝ ↦ unscaledSaddleMonodromy m lam r 0 1) =
          fun r : ℝ ↦ Real.sinh (lam * r) / (m * lam) by ext r; simp [hlam],
        show (unscaledSaddleGenMat m lam * unscaledSaddleMonodromy m lam s) 0 1 =
          (lam * Real.cosh (lam * s)) / (m * lam) by
          simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hm, hlam]]
      exact (hasDerivAt_sinh_mul lam s).div_const (m * lam)
  · simpa [show (unscaledSaddleGenMat m lam * unscaledSaddleMonodromy m lam s) 1 0 =
        m * lam * (lam * Real.cosh (lam * s)) by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring]
      using (hasDerivAt_sinh_mul lam s).const_mul (m * lam)
  · by_cases hlam : lam = 0
    · subst hlam
      rw [show (fun r : ℝ ↦ unscaledSaddleMonodromy m 0 r 1 1) = fun _ ↦ 1 by ext r; simp,
        show (unscaledSaddleGenMat m 0 * unscaledSaddleMonodromy m 0 s) 1 1 = 0 by
          simp [Matrix.mul_apply]]
      exact hasDerivAt_const s 1
    · simpa [show (unscaledSaddleGenMat m lam * unscaledSaddleMonodromy m lam s) 1 1 =
          lam * Real.sinh (lam * s) by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hlam]; field_simp [hm, hlam]]
        using hasDerivAt_cosh_mul lam s

/-- Diagonal scaling matrix $\mathrm{diag}(\sqrt{m\lambda}, (\sqrt{m\lambda})^{-1})$. -/
noncomputable def saddleScalingMat (m lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = j then (if i = 0 then Real.sqrt (m * lam) else (Real.sqrt (m * lam))⁻¹) else 0

/-- Definitional expansion of `Dynamics.saddleScalingMat`. -/
lemma saddleScalingMat_def (m lam : ℝ) :
    saddleScalingMat m lam = Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then Real.sqrt (m * lam) else (Real.sqrt (m * lam))⁻¹) else 0 := rfl

@[simp, grind =] lemma saddleScalingMat_apply (m lam : ℝ) (i j : Fin 2) :
    saddleScalingMat m lam i j =
      if i = j then (if i = 0 then Real.sqrt (m * lam) else (Real.sqrt (m * lam))⁻¹) else 0 := rfl

/-- Inverse diagonal scaling matrix $\mathrm{diag}((\sqrt{m\lambda})^{-1}, \sqrt{m\lambda})$. -/
noncomputable def saddleScalingInvMat (m lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = j then (if i = 0 then (Real.sqrt (m * lam))⁻¹ else Real.sqrt (m * lam)) else 0

/-- Definitional expansion of `Dynamics.saddleScalingInvMat`. -/
lemma saddleScalingInvMat_def (m lam : ℝ) :
    saddleScalingInvMat m lam = Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then (Real.sqrt (m * lam))⁻¹ else Real.sqrt (m * lam)) else 0 := rfl

@[simp, grind =] lemma saddleScalingInvMat_apply (m lam : ℝ) (i j : Fin 2) :
    saddleScalingInvMat m lam i j =
      if i = j then (if i = 0 then (Real.sqrt (m * lam))⁻¹ else Real.sqrt (m * lam)) else 0 := rfl

/-- Multiplication of `Dynamics.saddleScalingMat` and its inverse gives the identity matrix. -/
lemma saddleScalingMat_mul_inv {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    saddleScalingMat m lam * saddleScalingInvMat m lam = 1 := by
  have hs : Real.sqrt (m * lam) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hm hlam)).ne'
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp [Matrix.mul_apply, hs]

/-- Conjugation by `Dynamics.saddleScalingMat` transforms `Dynamics.unscaledSaddleGenMat m lam`
into `Dynamics.scaledSaddleGenMat lam`. -/
theorem saddleScalingMat_conj_unscaledSaddleGenMat {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    saddleScalingMat m lam * unscaledSaddleGenMat m lam * saddleScalingInvMat m lam =
      scaledSaddleGenMat lam := by
  have hml : 0 < m * lam := mul_pos hm hlam
  have hs : Real.sqrt (m * lam) ≠ 0 := (Real.sqrt_pos.mpr hml).ne'
  have hsq : Real.sqrt (m * lam) ^ 2 = m * lam := Real.sq_sqrt hml.le
  rw [saddleScalingMat, saddleScalingInvMat, mat2_conj_diag hs]
  refine mat2_ext (by simp) ?_ ?_ (by simp)
  · simp [hsq]; field_simp [hm.ne']
  · simp [inv_pow, hsq]; field_simp [hm.ne', hlam.ne']

/-- Conjugation by `Dynamics.saddleScalingMat` transforms `Dynamics.unscaledSaddleMonodromy m lam t`
into `Dynamics.symmetricHyperbolicMonodromy (lam * t)`. -/
theorem saddleScalingMat_conj_unscaledSaddleMonodromy {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (t : ℝ) :
    saddleScalingMat m lam * unscaledSaddleMonodromy m lam t * saddleScalingInvMat m lam =
      symmetricHyperbolicMonodromy (lam * t) := by
  have hml : 0 < m * lam := mul_pos hm hlam
  have hs : Real.sqrt (m * lam) ≠ 0 := (Real.sqrt_pos.mpr hml).ne'
  have hsq : Real.sqrt (m * lam) ^ 2 = m * lam := Real.sq_sqrt hml.le
  rw [saddleScalingMat, saddleScalingInvMat, mat2_conj_diag hs]
  refine mat2_ext (by simp) ?_ ?_ (by simp)
  · simp [hlam.ne', hsq]; field_simp [hm.ne', hlam.ne']
  · simp [inv_pow, hsq]; field_simp [hm.ne', hlam.ne']

/-- `Dynamics.symmetricHyperbolicMonodromy x` has determinant $1$ for every $x \in \mathbb{R}$. -/
@[simp, grind =] theorem det_symmetricHyperbolicMonodromy (x : ℝ) :
    (symmetricHyperbolicMonodromy x).det = 1 := by
  simp only [Matrix.det_fin_two, symmetricHyperbolicMonodromy_apply, ↓reduceIte, zero_ne_one,
    one_ne_zero, ← sq]
  exact Real.cosh_sq_sub_sinh_sq x

/-- Characteristic polynomial of `Dynamics.symmetricHyperbolicMonodromy x`:
$\det(M_{\mathrm{hyp}}(x) - \mu I_2) = \mu^2 - 2\mu \cosh x + 1$. -/
theorem det_symmetricHyperbolicMonodromy_sub_smul_one (x μ : ℝ) :
    (symmetricHyperbolicMonodromy x - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      μ ^ 2 - 2 * μ * Real.cosh x + 1 := by
  have h1 := Real.cosh_sq_sub_sinh_sq x
  simp only [Matrix.det_fin_two, Matrix.sub_apply, symmetricHyperbolicMonodromy_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one, zero_ne_one, mul_zero,
    sub_zero, one_ne_zero]
  linear_combination h1

/-- Exact determinant formula $\det(M_{\mathrm{hyp}}(x) - I_2) = -4 \sinh^2(x / 2)$. -/
theorem det_symmetricHyperbolicMonodromy_sub_one (x : ℝ) :
    (symmetricHyperbolicMonodromy x - (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      -4 * Real.sinh (x / 2) ^ 2 := by
  have hchar : (symmetricHyperbolicMonodromy x - (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      1 ^ 2 - 2 * 1 * Real.cosh x + 1 := by
    simpa only [one_smul] using det_symmetricHyperbolicMonodromy_sub_smul_one x 1
  have hcosh : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
    have h2 := Real.cosh_two_mul (x / 2); have hsq := Real.cosh_sq_sub_sinh_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h2; linarith
  linarith

/-- Absolute determinant formula $|\det(M_{\mathrm{hyp}}(x) - I_2)| = 4 \sinh^2(x / 2)$. -/
theorem abs_det_symmetricHyperbolicMonodromy_sub_one (x : ℝ) :
    |(symmetricHyperbolicMonodromy x - (1 : Matrix (Fin 2) (Fin 2) ℝ)).det| =
      4 * Real.sinh (x / 2) ^ 2 := by
  rw [det_symmetricHyperbolicMonodromy_sub_one,
    show -4 * Real.sinh (x / 2) ^ 2 = -(4 * Real.sinh (x / 2) ^ 2) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]

/-- Inverse square-root determinant formula
$(\sqrt{|\det(M_{\mathrm{hyp}}(x) - I_2)|})^{-1} = (2 \sinh(x / 2))^{-1}$ for $x > 0$. -/
theorem inv_sqrt_abs_det_symmetricHyperbolicMonodromy_sub_one {x : ℝ} (hx : 0 < x) :
    (Real.sqrt |(symmetricHyperbolicMonodromy x - (1 : Matrix (Fin 2) (Fin 2) ℝ)).det|)⁻¹ =
      (2 * Real.sinh (x / 2))⁻¹ := by
  rw [abs_det_symmetricHyperbolicMonodromy_sub_one,
    show 4 * Real.sinh (x / 2) ^ 2 = (2 * Real.sinh (x / 2)) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg zero_le_two (Real.sinh_nonneg_iff.mpr (half_pos hx).le))]

end SaddleScaling

end Dynamics
