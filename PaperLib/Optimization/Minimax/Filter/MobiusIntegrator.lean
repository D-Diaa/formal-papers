module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Hamiltonian Lifting, Symplectic Möbius Riccati Integration, and Implicit-Midpoint Filtering

This module develops reusable linear-algebraic and differential-calculus infrastructure for
Hamiltonian lifting of matrix differential Riccati equations, continuous and discrete symplectic
Möbius integration, and implicit-midpoint linear state-estimator updates in
`namespace PaperLib.Matrix`.

## Main declarations

- `PaperLib.Matrix.riccatiHamiltonian`, `PaperLib.Matrix.riccatiHamiltonian_def`,
  `PaperLib.Matrix.riccatiHamiltonian_inl_inl`, `PaperLib.Matrix.riccatiHamiltonian_inl_inr`,
  `PaperLib.Matrix.riccatiHamiltonian_inr_inl`, `PaperLib.Matrix.riccatiHamiltonian_inr_inr`,
  `PaperLib.Matrix.riccatiHamiltonian_mul_fromBlocks`,
  `PaperLib.Matrix.riccatiHamiltonian_zero_obs`,
  `PaperLib.Matrix.isInfinitesimallySymplectic_riccatiHamiltonian`:
  the `2n × 2n` Riccati Hamiltonian block matrix and its infinitesimal symplecticity.
- `PaperLib.Matrix.mobiusQuotient`, `PaperLib.Matrix.mobiusQuotient_def`,
  `PaperLib.Matrix.mobiusQuotient_apply`, `PaperLib.Matrix.mobiusQuotient_one_left`,
  `PaperLib.Matrix.hasDerivAt_matrix_inv`, `PaperLib.Matrix.hasDerivAt_mobiusQuotient_riccati`,
  `PaperLib.Matrix.hasDerivAt_symplecticWronskian_eq_zero`,
  `PaperLib.Matrix.symplecticWronskian_eq_of_convex`,
  `PaperLib.Matrix.isSymm_mobiusQuotient_of_hamiltonian`:
  the Möbius quotient `V * U⁻¹`, unconditional entrywise differentiability of `U ↦ U⁻¹` at
  invertible points via Cramer's adjugate formula, equivalence between the linear Hamiltonian flow
  and the matrix differential Riccati equation, and continuous symplectic Wronskian conservation.
- `PaperLib.Matrix.cayleyLHS`, `PaperLib.Matrix.cayleyRHS`,
  `PaperLib.Matrix.symplectic_invariant_of_cayleyStep`,
  `PaperLib.Matrix.cayleyTransform_mem_symplecticGroup`:
  the Cayley / implicit-midpoint operators `1 ∓ (h / 2) • H`, exact discrete conservation of the
  symplectic form `Xᵀ * J * X`, and membership of `(cayleyLHS h H)⁻¹ * cayleyRHS h H` in
  `_root_.Matrix.symplecticGroup n ℝ`.
- `PaperLib.Matrix.IsMidpointMobiusStep`, `PaperLib.Matrix.isMidpointMobiusStep_iff`,
  `PaperLib.Matrix.isMidpointMobiusStep_iff_fromBlocks`,
  `PaperLib.Matrix.isMidpointMobiusStep_autonomous_iff_cayley`,
  `PaperLib.Matrix.IsMidpointMobiusStep.transpose_mul_eq`,
  `PaperLib.Matrix.IsMidpointMobiusStep.isSymm_mobiusQuotient`,
  `PaperLib.Matrix.IsMidpointMobiusStep.two_mul_transpose_mul_eq`,
  `PaperLib.Matrix.IsMidpointMobiusStep.posSemidef_mobiusQuotient`,
  `PaperLib.Matrix.IsMidpointMobiusStep.posDef_mobiusQuotient`,
  `PaperLib.Matrix.IsMidpointMobiusStep.zero_dynamics_consistency`:
  the reinitialized implicit-midpoint Möbius step, its block and Cayley characterizations, discrete
  symmetry preservation, the exact discrete quadratic energy identity, and unconditional
  preservation of `_root_.Matrix.PosSemidef` and `_root_.Matrix.PosDef`.
- `PaperLib.Matrix.midpointFilterLHS`, `PaperLib.Matrix.midpointFilterRHS`,
  `PaperLib.Matrix.IsMidpointFilterStep`, `PaperLib.Matrix.isMidpointFilterStep_iff`,
  `PaperLib.Matrix.isMidpointFilterStep_zero_obs_iff`,
  `PaperLib.Matrix.isMidpointFilterStep_iff_innovation`,
  `PaperLib.Matrix.isMidpointFilterStep_noiseless_equilibrium`,
  `PaperLib.Matrix.IsMidpointFilterStep.eq_mulVec_of_left_inv`,
  `PaperLib.Matrix.isMidpointFilterStep_iff_eq_mulVec`,
  `PaperLib.Matrix.exists_isMidpointMobiusStep_fin2_posDef`,
  `PaperLib.Matrix.exists_not_isMidpointMobiusStep_fin2`,
  `PaperLib.Matrix.exists_isMidpointFilterStep_fin2`,
  `PaperLib.Matrix.exists_not_isMidpointFilterStep_fin2`:
  the implicit-midpoint linear filter step, structural properties, and `Fin 2` witnesses.

## References

- J. Schiff and S. Shnider, *A Natural Approach to the Numerical Integration of Riccati
  Differential Equations*, SIAM J. Numer. Anal. **36** (1999), doi:10.1137/s0036142996307946.
- H. Abou-Kandil, G. Freiling, V. Ionescu, and G. Jank, *Matrix Riccati Equations in Control and
  Systems Theory*, Birkhäuser, 2003, doi:10.1007/978-3-0348-8081-7.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Riccati Hamiltonian Matrix and Infinitesimal Symplecticity -/

section RiccatiHamiltonian

variable {n m : Type*}

/-- The `2n × 2n` Riccati Hamiltonian block matrix `fromBlocks (-Aᵀ) S QBar A` governing lifted
matrix Riccati flows. -/
@[expose] def riccatiHamiltonian (A QBar S : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (-Aᵀ) S QBar A

lemma riccatiHamiltonian_def (A QBar S : Matrix n n ℝ) :
    riccatiHamiltonian A QBar S = Matrix.fromBlocks (-Aᵀ) S QBar A := rfl

@[simp, grind =]
lemma riccatiHamiltonian_inl_inl (A QBar S : Matrix n n ℝ) (i j : n) :
    riccatiHamiltonian A QBar S (Sum.inl i) (Sum.inl j) = -A j i := by simp [riccatiHamiltonian]

@[simp, grind =]
lemma riccatiHamiltonian_inl_inr (A QBar S : Matrix n n ℝ) (i j : n) :
    riccatiHamiltonian A QBar S (Sum.inl i) (Sum.inr j) = S i j := rfl

@[simp, grind =]
lemma riccatiHamiltonian_inr_inl (A QBar S : Matrix n n ℝ) (i j : n) :
    riccatiHamiltonian A QBar S (Sum.inr i) (Sum.inl j) = QBar i j := rfl

@[simp, grind =]
lemma riccatiHamiltonian_inr_inr (A QBar S : Matrix n n ℝ) (i j : n) :
    riccatiHamiltonian A QBar S (Sum.inr i) (Sum.inr j) = A i j := rfl

/-- Block multiplication of `riccatiHamiltonian A QBar S` against a `2n × (m ⊕ m)` block matrix. -/
theorem riccatiHamiltonian_mul_fromBlocks [Fintype n] (A QBar S : Matrix n n ℝ)
    (U₁₁ U₁₂ V₂₁ V₂₂ : Matrix n m ℝ) :
    riccatiHamiltonian A QBar S * Matrix.fromBlocks U₁₁ U₁₂ V₂₁ V₂₂ =
      Matrix.fromBlocks (-Aᵀ * U₁₁ + S * V₂₁) (-Aᵀ * U₁₂ + S * V₂₂)
        (QBar * U₁₁ + A * V₂₁) (QBar * U₁₂ + A * V₂₂) := by
  simp [riccatiHamiltonian, Matrix.fromBlocks_multiply]

/-- In the absence of observations (`S = 0`), `riccatiHamiltonian A QBar 0` is block
lower-triangular with diagonal blocks `-Aᵀ` and `A`. -/
@[simp]
theorem riccatiHamiltonian_zero_obs (A QBar : Matrix n n ℝ) :
    riccatiHamiltonian A QBar 0 = Matrix.fromBlocks (-Aᵀ) 0 QBar A := rfl

/-- Infinitesimal symplecticity of `riccatiHamiltonian`: whenever `QBar` and `S` are symmetric,
`Hᵀ * J + J * H = 0`, placing `riccatiHamiltonian A QBar S` in the symplectic Lie algebra. -/
theorem isInfinitesimallySymplectic_riccatiHamiltonian [Fintype n] [DecidableEq n]
    {A QBar S : Matrix n n ℝ} (hQ : QBar.IsSymm) (hS : S.IsSymm) :
    (riccatiHamiltonian A QBar S)ᵀ * Matrix.J n ℝ +
      Matrix.J n ℝ * riccatiHamiltonian A QBar S = 0 := by
  rw [riccatiHamiltonian_def, Matrix.J, Matrix.fromBlocks_transpose, Matrix.transpose_neg,
    Matrix.transpose_transpose, hQ.eq, hS.eq, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp [Matrix.fromBlocks_zero]

end RiccatiHamiltonian

/-! ### 2. Continuous Möbius Flow, Matrix-Inverse Derivative, and Symplectic Wronskian -/

section ContinuousMobius

variable {n : Type*}

/-- The Möbius quotient `V * U⁻¹` mapping a `2n × n` Lagrangian frame `(U, V)` to an `n × n`
Riccati matrix. -/
@[expose] noncomputable def mobiusQuotient [Fintype n] [DecidableEq n] (U V : Matrix n n ℝ) :
    Matrix n n ℝ := V * U⁻¹

lemma mobiusQuotient_def [Fintype n] [DecidableEq n] (U V : Matrix n n ℝ) :
    mobiusQuotient U V = V * U⁻¹ := rfl

@[simp, grind =]
lemma mobiusQuotient_apply [Fintype n] [DecidableEq n] (U V : Matrix n n ℝ) (i j : n) :
    mobiusQuotient U V i j = ∑ k, V i k * U⁻¹ k j := by simp [mobiusQuotient, Matrix.mul_apply]

/-- Evaluating `mobiusQuotient` at the identity frame `U = 1` recovers `V`. -/
@[simp]
theorem mobiusQuotient_one_left [Fintype n] [DecidableEq n] (V : Matrix n n ℝ) :
    mobiusQuotient 1 V = V := by simp [mobiusQuotient]

/-- Symmetry criterion for `mobiusQuotient`: if `U` has invertible determinant and
`Uᵀ * V = Vᵀ * U`, then `mobiusQuotient U V` is symmetric. -/
theorem isSymm_mobiusQuotient_of_transpose_mul_eq [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℝ} (hdet : IsUnit U.det) (hW : Uᵀ * V = Vᵀ * U) :
    (mobiusQuotient U V).IsSymm := by
  rw [Matrix.IsSymm, mobiusQuotient_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  have hdetT : IsUnit Uᵀ.det := by simpa using hdet
  calc
    (Uᵀ)⁻¹ * Vᵀ = (Uᵀ)⁻¹ * (Vᵀ * U) * U⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
    _ = (Uᵀ)⁻¹ * (Uᵀ * V) * U⁻¹ := by rw [hW]
    _ = V * U⁻¹ := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ hdetT]

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) t) :
    DifferentiableAt ℝ (fun τ ↦ ∏ i ∈ s, f i τ) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_matrix_det [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℝ} {t : ℝ} (hM : ∀ i j, DifferentiableAt ℝ (fun τ ↦ M τ i j) t) :
    DifferentiableAt ℝ (fun τ ↦ (M τ).det) t := by
  simp_rw [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul
    (differentiableAt_finset_prod Finset.univ fun i _ ↦ hM (σ i) i) _

private lemma differentiableAt_matrix_inv_entry [Fintype n] [DecidableEq n]
    {U : ℝ → Matrix n n ℝ} {t : ℝ} (hU : ∀ i j, DifferentiableAt ℝ (fun τ ↦ U τ i j) t)
    (hdet : IsUnit (U t).det) (i j : n) :
    DifferentiableAt ℝ (fun τ ↦ (U τ)⁻¹ i j) t := by
  have hadj_diff : DifferentiableAt ℝ (fun τ ↦ (U τ).adjugate i j) t := by
    simp_rw [Matrix.adjugate_apply]
    refine differentiableAt_matrix_det fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact differentiableAt_const _
    · simp only [Matrix.updateRow_ne hr]; exact hU r c
  have hfn : (fun τ ↦ (U τ)⁻¹ i j) = fun τ ↦ ((U τ).det)⁻¹ * (U τ).adjugate i j := by
    ext τ; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfn]
  exact ((differentiableAt_matrix_det hU).inv (isUnit_iff_ne_zero.mp hdet)).mul hadj_diff

private lemma hasDerivAt_matrix_mul_entry {α β γ : Type*} [Fintype β]
    {M : ℝ → Matrix α β ℝ} {M' : Matrix α β ℝ} {N : ℝ → Matrix β γ ℝ} {N' : Matrix β γ ℝ} {t : ℝ}
    (hM : ∀ i k, HasDerivAt (fun τ ↦ M τ i k) (M' i k) t)
    (hN : ∀ k j, HasDerivAt (fun τ ↦ N τ k j) (N' k j) t) (i : α) (j : γ) :
    HasDerivAt (fun τ ↦ (M τ * N τ) i j) ((M' * N t + M t * N') i j) t := by
  simp_rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ (hM i k).mul (hN k j)

/-- Unconditional entrywise derivative of `τ ↦ (U τ)⁻¹` at `t` whenever `U` is entrywise
differentiable at `t` and `IsUnit (U t).det`: `(U⁻¹)'(t) = -(U t)⁻¹ * U' * (U t)⁻¹`, requiring
zero extra differentiability assumption on `U⁻¹`. -/
theorem hasDerivAt_matrix_inv [Fintype n] [DecidableEq n]
    {U : ℝ → Matrix n n ℝ} {U' : Matrix n n ℝ} {t : ℝ}
    (hU : ∀ i j, HasDerivAt (fun τ ↦ U τ i j) (U' i j) t)
    (hdet : IsUnit (U t).det) (i j : n) :
    HasDerivAt (fun τ ↦ (U τ)⁻¹ i j) ((-(U t)⁻¹ * U' * (U t)⁻¹) i j) t := by
  have hU_diff : ∀ r c, DifferentiableAt ℝ (fun τ ↦ U τ r c) t :=
    fun r c ↦ (hU r c).differentiableAt
  let D : Matrix n n ℝ := Matrix.of fun r c ↦ deriv (fun τ ↦ (U τ)⁻¹ r c) t
  have hD : ∀ r c, HasDerivAt (fun τ ↦ (U τ)⁻¹ r c) (D r c) t :=
    fun r c ↦ (differentiableAt_matrix_inv_entry hU_diff hdet r c).hasDerivAt
  have hdet_ev : ∀ᶠ τ in nhds t, (U τ).det ≠ 0 :=
    (differentiableAt_matrix_det hU_diff).continuousAt.eventually_ne (isUnit_iff_ne_zero.mp hdet)
  have hprod_ev :
      ∀ r c, (fun τ ↦ (U τ * (U τ)⁻¹) r c) =ᶠ[nhds t] fun _ ↦ (1 : Matrix n n ℝ) r c := by
    intro r c; filter_upwards [hdet_ev] with τ hτ
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hτ)]
  have hzero_mat : U' * (U t)⁻¹ + U t * D = 0 := by
    ext r c
    have h2 : HasDerivAt (fun τ ↦ (U τ * (U τ)⁻¹) r c) 0 t :=
      (hasDerivAt_const t ((1 : Matrix n n ℝ) r c)).congr_of_eventuallyEq (hprod_ev r c)
    simpa using (hasDerivAt_matrix_mul_entry hU hD r c).unique h2
  have hD_eq : D = -(U t)⁻¹ * U' * (U t)⁻¹ := by
    calc
      D = (U t)⁻¹ * (U t * D) := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
      _ = (U t)⁻¹ * -(U' * (U t)⁻¹) := by rw [eq_neg_of_add_eq_zero_right hzero_mat]
      _ = -(U t)⁻¹ * U' * (U t)⁻¹ := by simp [Matrix.mul_assoc]
  rw [← hD_eq]; exact hD i j

/-- Continuous Möbius–Riccati equivalence: if `(U, V)` solves the lifted linear Hamiltonian ODE
`U' = -Aᵀ * U + S * V`, `V' = QBar * U + A * V` at `t` and `IsUnit (U t).det`, then
`P(τ) = mobiusQuotient (U τ) (V τ)` satisfies the matrix differential Riccati equation
`P'(t) = A * P(t) + P(t) * Aᵀ + QBar - P(t) * S * P(t)` entrywise at `t`. -/
theorem hasDerivAt_mobiusQuotient_riccati [Fintype n] [DecidableEq n]
    {A QBar S : Matrix n n ℝ} {U V : ℝ → Matrix n n ℝ} {t : ℝ}
    (hU : ∀ i j, HasDerivAt (fun τ ↦ U τ i j) ((-Aᵀ * U t + S * V t) i j) t)
    (hV : ∀ i j, HasDerivAt (fun τ ↦ V τ i j) ((QBar * U t + A * V t) i j) t)
    (hdet : IsUnit (U t).det) (i j : n) :
    HasDerivAt (fun τ ↦ mobiusQuotient (U τ) (V τ) i j)
      ((A * mobiusQuotient (U t) (V t) + mobiusQuotient (U t) (V t) * Aᵀ + QBar -
        mobiusQuotient (U t) (V t) * S * mobiusQuotient (U t) (V t)) i j) t := by
  have hmul := hasDerivAt_matrix_mul_entry hV (fun r c ↦ hasDerivAt_matrix_inv hU hdet r c) i j
  have halg : (QBar * U t + A * V t) * (U t)⁻¹ +
      V t * (-(U t)⁻¹ * (-Aᵀ * U t + S * V t) * (U t)⁻¹) =
      A * mobiusQuotient (U t) (V t) + mobiusQuotient (U t) (V t) * Aᵀ + QBar -
        mobiusQuotient (U t) (V t) * S * mobiusQuotient (U t) (V t) := by
    have hUU : U t * (U t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    rw [mobiusQuotient_def]
    calc
      (QBar * U t + A * V t) * (U t)⁻¹ + V t * (-(U t)⁻¹ * (-Aᵀ * U t + S * V t) * (U t)⁻¹)
        = QBar * (U t * (U t)⁻¹) + A * (V t * (U t)⁻¹) +
          (V t * (U t)⁻¹) * Aᵀ * (U t * (U t)⁻¹) - (V t * (U t)⁻¹) * S * (V t * (U t)⁻¹) := by
        noncomm_ring
      _ = A * (V t * (U t)⁻¹) + (V t * (U t)⁻¹) * Aᵀ + QBar -
          (V t * (U t)⁻¹) * S * (V t * (U t)⁻¹) := by
        rw [hUU, Matrix.mul_one, Matrix.mul_one]; abel
  have hfn : (fun τ ↦ mobiusQuotient (U τ) (V τ) i j) = fun τ ↦ (V τ * (U τ)⁻¹) i j := rfl
  rw [hfn, ← halg]; exact hmul

/-- Continuous symplectic Wronskian conservation: along any solution `(U, V)` of
`U' = -Aᵀ * U + S * V`, `V' = QBar * U + A * V` with symmetric `QBar` and `S`, the symplectic
Wronskian `U(τ)ᵀ * V(τ) - V(τ)ᵀ * U(τ)` has zero derivative entrywise at `t`. -/
theorem hasDerivAt_symplecticWronskian_eq_zero [Fintype n]
    {A QBar S : Matrix n n ℝ} {U V : ℝ → Matrix n n ℝ} {t : ℝ}
    (hQ : QBar.IsSymm) (hS : S.IsSymm)
    (hU : ∀ i j, HasDerivAt (fun τ ↦ U τ i j) ((-Aᵀ * U t + S * V t) i j) t)
    (hV : ∀ i j, HasDerivAt (fun τ ↦ V τ i j) ((QBar * U t + A * V t) i j) t)
    (i j : n) :
    HasDerivAt (fun τ ↦ ((U τ)ᵀ * V τ - (V τ)ᵀ * U τ) i j) 0 t := by
  have hsub : HasDerivAt (fun τ ↦ ((U τ)ᵀ * V τ) i j - ((V τ)ᵀ * U τ) i j)
      (((-Aᵀ * U t + S * V t)ᵀ * V t + (U t)ᵀ * (QBar * U t + A * V t)) i j -
        ((QBar * U t + A * V t)ᵀ * U t + (V t)ᵀ * (-Aᵀ * U t + S * V t)) i j) t :=
    HasDerivAt.sub (hasDerivAt_matrix_mul_entry (fun r c ↦ hU c r) hV i j)
      (hasDerivAt_matrix_mul_entry (fun r c ↦ hV c r) hU i j)
  have hcancel : ((-Aᵀ * U t + S * V t)ᵀ * V t + (U t)ᵀ * (QBar * U t + A * V t)) -
      ((QBar * U t + A * V t)ᵀ * U t + (V t)ᵀ * (-Aᵀ * U t + S * V t)) = 0 := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_neg,
      Matrix.transpose_transpose, hQ.eq, hS.eq]
    noncomm_ring
  have hcancel_ij : ((-Aᵀ * U t + S * V t)ᵀ * V t + (U t)ᵀ * (QBar * U t + A * V t)) i j -
      ((QBar * U t + A * V t)ᵀ * U t + (V t)ᵀ * (-Aᵀ * U t + S * V t)) i j = 0 := by
    simpa [Matrix.sub_apply] using congr_fun (congr_fun hcancel i) j
  rw [hcancel_ij] at hsub; exact hsub

/-- On any convex time domain `I ⊆ ℝ`, if `(U, V)` solves the linear Hamiltonian system with
symmetric `QBar(τ)` and `S(τ)` on `I`, then the symplectic Wronskian `(U τ)ᵀ * V τ - (V τ)ᵀ * U τ`
is constant across `I`. -/
theorem symplecticWronskian_eq_of_convex [Fintype n]
    {A QBar S U V : ℝ → Matrix n n ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hQ : ∀ τ ∈ I, (QBar τ).IsSymm) (hS : ∀ τ ∈ I, (S τ).IsSymm)
    (hU : ∀ τ ∈ I, ∀ i j, HasDerivAt (fun s ↦ U s i j) ((-(A τ)ᵀ * U τ + S τ * V τ) i j) τ)
    (hV : ∀ τ ∈ I, ∀ i j, HasDerivAt (fun s ↦ V s i j) ((QBar τ * U τ + A τ * V τ) i j) τ)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    (U t)ᵀ * V t - (V t)ᵀ * U t = (U t₀)ᵀ * V t₀ - (V t₀)ᵀ * U t₀ := by
  ext i j
  let f : ℝ → ℝ := fun τ ↦ ((U τ)ᵀ * V τ - (V τ)ᵀ * U τ) i j
  have hf_deriv : ∀ τ ∈ I, HasDerivAt f 0 τ := fun τ hτ ↦
    hasDerivAt_symplecticWronskian_eq_zero (hQ τ hτ) (hS τ hτ) (hU τ hτ) (hV τ hτ) i j
  have hf_diff : DifferentiableOn ℝ f I := fun τ hτ ↦
    (hf_deriv τ hτ).differentiableAt.differentiableWithinAt
  have hf_within : ∀ τ ∈ I, fderivWithin ℝ f I τ = 0 := by
    intro τ hτ
    have hfw : HasFDerivWithinAt f (0 : ℝ →L[ℝ] ℝ) I τ := by
      simpa using (hf_deriv τ hτ).hasFDerivAt.hasFDerivWithinAt
    by_cases huniq : UniqueDiffWithinAt ℝ I τ
    · exact hfw.fderivWithin huniq
    · exact fderivWithin_zero_of_not_uniqueDiffWithinAt huniq
  exact Convex.is_const_of_fderivWithin_eq_zero hI hf_diff hf_within ht ht₀

/-- Symmetry propagation along the continuous Hamiltonian Möbius flow: if `U(t₀) = 1` and
`V(t₀) = P₀` is symmetric on a convex time set `I`, then `(U t)ᵀ * V t = (V t)ᵀ * U t` for all
`t ∈ I`, and `mobiusQuotient (U t) (V t)` is symmetric whenever `IsUnit (U t).det`. -/
theorem isSymm_mobiusQuotient_of_hamiltonian [Fintype n] [DecidableEq n]
    {A QBar S U V : ℝ → Matrix n n ℝ} {P₀ : Matrix n n ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hP₀ : P₀.IsSymm)
    (hQ : ∀ τ ∈ I, (QBar τ).IsSymm) (hS : ∀ τ ∈ I, (S τ).IsSymm)
    (hU : ∀ τ ∈ I, ∀ i j, HasDerivAt (fun s ↦ U s i j) ((-(A τ)ᵀ * U τ + S τ * V τ) i j) τ)
    (hV : ∀ τ ∈ I, ∀ i j, HasDerivAt (fun s ↦ V s i j) ((QBar τ * U τ + A τ * V τ) i j) τ)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hUt₀ : U t₀ = 1) (hVt₀ : V t₀ = P₀)
    (hdet : IsUnit (U t).det) :
    (U t)ᵀ * V t = (V t)ᵀ * U t ∧ (mobiusQuotient (U t) (V t)).IsSymm := by
  have hW := symplecticWronskian_eq_of_convex hI hQ hS hU hV ht₀ ht
  rw [hUt₀, hVt₀, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hP₀.eq, sub_self] at hW
  have hUV : (U t)ᵀ * V t = (V t)ᵀ * U t := sub_eq_zero.mp hW
  exact ⟨hUV, isSymm_mobiusQuotient_of_transpose_mul_eq hdet hUV⟩

end ContinuousMobius

/-! ### 3. Cayley / Implicit-Midpoint Symplectic Propagator and Möbius Step -/

section CayleyAndMobiusStep

variable {n m : Type*}

/-- Left-hand operator `1 - (h / 2) • H` of the implicit-midpoint / Cayley transform. -/
@[expose] noncomputable def cayleyLHS [DecidableEq n] (h : ℝ)
    (H : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ := 1 - (h / 2) • H

lemma cayleyLHS_def [DecidableEq n] (h : ℝ) (H : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    cayleyLHS h H = 1 - (h / 2) • H := rfl

@[simp, grind =]
lemma cayleyLHS_apply [DecidableEq n] (h : ℝ)
    (H : Matrix (n ⊕ n) (n ⊕ n) ℝ) (i j : n ⊕ n) :
    cayleyLHS h H i j = (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) i j - (h / 2) * H i j := by simp [cayleyLHS]

@[simp]
lemma cayleyLHS_zero_step [DecidableEq n] (H : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    cayleyLHS 0 H = 1 := by simp [cayleyLHS]

/-- Right-hand operator `1 + (h / 2) • H` of the implicit-midpoint / Cayley transform. -/
@[expose] noncomputable def cayleyRHS [DecidableEq n] (h : ℝ)
    (H : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ := 1 + (h / 2) • H

lemma cayleyRHS_def [DecidableEq n] (h : ℝ) (H : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    cayleyRHS h H = 1 + (h / 2) • H := rfl

@[simp, grind =]
lemma cayleyRHS_apply [DecidableEq n] (h : ℝ)
    (H : Matrix (n ⊕ n) (n ⊕ n) ℝ) (i j : n ⊕ n) :
    cayleyRHS h H i j = (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) i j + (h / 2) * H i j := by simp [cayleyRHS]

@[simp]
lemma cayleyRHS_zero_step [DecidableEq n] (H : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    cayleyRHS 0 H = 1 := by simp [cayleyRHS]

/-- Exact discrete symplectic conservation for the relational Cayley / implicit-midpoint step:
whenever `H` is infinitesimally symplectic (`Hᵀ * J + J * H = 0`) and
`cayleyLHS h H * X₁ = cayleyRHS h H * X₀`, the quadratic symplectic form is conserved identically:
`X₁ᵀ * J * X₁ = X₀ᵀ * J * X₀`. -/
theorem symplectic_invariant_of_cayleyStep [Fintype n] [DecidableEq n]
    {h : ℝ} {H : Matrix (n ⊕ n) (n ⊕ n) ℝ} {X₀ X₁ : Matrix (n ⊕ n) m ℝ}
    (hH : Hᵀ * Matrix.J n ℝ + Matrix.J n ℝ * H = 0)
    (hStep : cayleyLHS h H * X₁ = cayleyRHS h H * X₀) :
    X₁ᵀ * Matrix.J n ℝ * X₁ = X₀ᵀ * Matrix.J n ℝ * X₀ := by
  rw [cayleyLHS_def, cayleyRHS_def, Matrix.sub_mul, Matrix.add_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul] at hStep
  have hDiff : X₁ - X₀ = (h / 2) • (H * (X₁ + X₀)) := by
    calc
      X₁ - X₀ = (X₁ - (h / 2) • (H * X₁)) - X₀ + (h / 2) • (H * X₁) := by abel
      _ = (X₀ + (h / 2) • (H * X₀)) - X₀ + (h / 2) • (H * X₁) := by rw [hStep]
      _ = (h / 2) • (H * X₀ + H * X₁) := by rw [add_sub_cancel_left, ← smul_add]
      _ = (h / 2) • (H * (X₁ + X₀)) := by rw [add_comm, Matrix.mul_add]
  let J := Matrix.J n ℝ
  have hTwo : (2 : ℝ) • (X₁ᵀ * J * X₁ - X₀ᵀ * J * X₀) =
      (X₁ + X₀)ᵀ * J * (X₁ - X₀) + (X₁ - X₀)ᵀ * J * (X₁ + X₀) := by
    rw [two_smul, Matrix.transpose_add, Matrix.transpose_sub]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub]; abel
  have hZero : (2 : ℝ) • (X₁ᵀ * J * X₁ - X₀ᵀ * J * X₀) = 0 := by
    rw [hTwo, hDiff, Matrix.transpose_smul, Matrix.transpose_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    have hMid : (X₁ + X₀)ᵀ * J * (H * (X₁ + X₀)) + (X₁ + X₀)ᵀ * Hᵀ * J * (X₁ + X₀) =
        (X₁ + X₀)ᵀ * (Hᵀ * J + J * H) * (X₁ + X₀) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
    rw [hMid, hH, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hZero).resolve_left two_ne_zero)

/-- Cayley symplectic group membership: if `H` is infinitesimally symplectic
(`Hᵀ * J + J * H = 0`) and `IsUnit (cayleyLHS h H)`, then the Cayley propagator
`(cayleyLHS h H)⁻¹ * cayleyRHS h H` belongs to `_root_.Matrix.symplecticGroup n ℝ`. -/
theorem cayleyTransform_mem_symplecticGroup [Fintype n] [DecidableEq n]
    {h : ℝ} {H : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hH : Hᵀ * Matrix.J n ℝ + Matrix.J n ℝ * H = 0)
    (hUnit : IsUnit (cayleyLHS h H)) :
    (cayleyLHS h H)⁻¹ * cayleyRHS h H ∈ Matrix.symplecticGroup n ℝ := by
  have hdet : IsUnit (cayleyLHS h H).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  have hStep : cayleyLHS h H * ((cayleyLHS h H)⁻¹ * cayleyRHS h H) = cayleyRHS h H * 1 := by
    rw [Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_left _ _ hdet]
  have hInv := symplectic_invariant_of_cayleyStep hH hStep
  rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hInv
  exact SymplecticGroup.mem_iff'.mpr hInv

/-- Reinitialized implicit-midpoint Möbius step advancing a prior Riccati matrix `P₀` (lifted to
the normalized frame `(1, P₀)`) to the updated frame `(U₁, V₁)` across step size `h`, allowing
endpoint observation precisions `S₀` and `S₁`. -/
@[expose] def IsMidpointMobiusStep [Fintype n] [DecidableEq n] (h : ℝ)
    (A QBar S₀ S₁ P₀ U₁ V₁ : Matrix n n ℝ) : Prop :=
  (1 + (h / 2) • Aᵀ) * U₁ - (h / 2) • (S₁ * V₁) =
      (1 - (h / 2) • Aᵀ) + (h / 2) • (S₀ * P₀) ∧
    -(h / 2) • (QBar * U₁) + (1 - (h / 2) • A) * V₁ =
      (h / 2) • QBar + (1 + (h / 2) • A) * P₀

@[simp, grind =]
lemma isMidpointMobiusStep_iff [Fintype n] [DecidableEq n] (h : ℝ)
    (A QBar S₀ S₁ P₀ U₁ V₁ : Matrix n n ℝ) :
    IsMidpointMobiusStep h A QBar S₀ S₁ P₀ U₁ V₁ ↔
      (1 + (h / 2) • Aᵀ) * U₁ - (h / 2) • (S₁ * V₁) =
          (1 - (h / 2) • Aᵀ) + (h / 2) • (S₀ * P₀) ∧
        -(h / 2) • (QBar * U₁) + (1 - (h / 2) • A) * V₁ =
          (h / 2) • QBar + (1 + (h / 2) • A) * P₀ := Iff.rfl

/-- Equivalent `fromBlocks` characterization of `IsMidpointMobiusStep` via `cayleyLHS`,
`cayleyRHS`, and `riccatiHamiltonian`. -/
theorem isMidpointMobiusStep_iff_fromBlocks [Fintype n] [DecidableEq n] (h : ℝ)
    (A QBar S₀ S₁ P₀ U₁ V₁ : Matrix n n ℝ) :
    IsMidpointMobiusStep h A QBar S₀ S₁ P₀ U₁ V₁ ↔
      cayleyLHS h (riccatiHamiltonian A QBar S₁) * Matrix.fromBlocks U₁ 0 V₁ 0 =
        cayleyRHS h (riccatiHamiltonian A QBar S₀) * Matrix.fromBlocks 1 0 P₀ 0 := by
  have hLHS : cayleyLHS h (riccatiHamiltonian A QBar S₁) *
      Matrix.fromBlocks U₁ (0 : Matrix n n ℝ) V₁ 0 =
      Matrix.fromBlocks ((1 + (h / 2) • Aᵀ) * U₁ - (h / 2) • (S₁ * V₁)) 0
        (-(h / 2) • (QBar * U₁) + (1 - (h / 2) • A) * V₁) 0 := by
    rw [cayleyLHS_def, riccatiHamiltonian_def, sub_eq_add_neg, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_neg, Matrix.fromBlocks_add,
      Matrix.fromBlocks_multiply]
    simp only [smul_neg, neg_neg, Matrix.mul_zero, add_zero, ← sub_eq_add_neg,
      zero_sub, Matrix.neg_mul, Matrix.smul_mul, neg_smul]
  have hRHS : cayleyRHS h (riccatiHamiltonian A QBar S₀) *
      Matrix.fromBlocks 1 (0 : Matrix n n ℝ) P₀ 0 =
      Matrix.fromBlocks ((1 - (h / 2) • Aᵀ) + (h / 2) • (S₀ * P₀)) 0
        ((h / 2) • QBar + (1 + (h / 2) • A) * P₀) 0 := by
    rw [cayleyRHS_def, riccatiHamiltonian_def, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply]
    simp only [smul_neg, zero_add, Matrix.mul_one, Matrix.mul_zero, add_zero,
      Matrix.smul_mul, ← sub_eq_add_neg]
  rw [hLHS, hRHS, Matrix.fromBlocks_inj]
  simp [IsMidpointMobiusStep]

/-- In the autonomous observation regime `S₁ = S₀ = S`, `IsMidpointMobiusStep` is equivalent to
the exact Cayley implicit-midpoint equation for `H = riccatiHamiltonian A QBar S`. -/
theorem isMidpointMobiusStep_autonomous_iff_cayley [Fintype n] [DecidableEq n] (h : ℝ)
    (A QBar S P₀ U₁ V₁ : Matrix n n ℝ) :
    IsMidpointMobiusStep h A QBar S S P₀ U₁ V₁ ↔
      cayleyLHS h (riccatiHamiltonian A QBar S) * Matrix.fromBlocks U₁ 0 V₁ 0 =
        cayleyRHS h (riccatiHamiltonian A QBar S) * Matrix.fromBlocks 1 0 P₀ 0 :=
  isMidpointMobiusStep_iff_fromBlocks h A QBar S S P₀ U₁ V₁

namespace IsMidpointMobiusStep

/-- Discrete Lagrangian frame symmetry: for `S₁ = S₀ = S`, if `P₀`, `QBar`, and `S` are symmetric,
then `U₁ᵀ * V₁ = V₁ᵀ * U₁`. -/
theorem transpose_mul_eq [Fintype n] [DecidableEq n]
    {h : ℝ} {A QBar S P₀ U₁ V₁ : Matrix n n ℝ}
    (hStep : IsMidpointMobiusStep h A QBar S S P₀ U₁ V₁)
    (hP₀ : P₀.IsSymm) (hQ : QBar.IsSymm) (hS : S.IsSymm) :
    U₁ᵀ * V₁ = V₁ᵀ * U₁ := by
  have hCay := (isMidpointMobiusStep_autonomous_iff_cayley h A QBar S P₀ U₁ V₁).mp hStep
  have hH := isInfinitesimallySymplectic_riccatiHamiltonian (A := A) hQ hS
  have hInv := symplectic_invariant_of_cayleyStep hH hCay
  simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
    hP₀.eq, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_neg, Matrix.mul_one, Matrix.fromBlocks_inj] at hInv
  have h1 := hInv.1
  simp only [Matrix.neg_mul, Matrix.one_mul, add_neg_cancel, ← sub_eq_add_neg] at h1
  exact (sub_eq_zero.mp h1).symm

/-- Discrete symmetry preservation of the Möbius integrator: if `P₀`, `QBar`, and `S` are
symmetric and `IsUnit U₁.det`, then `(mobiusQuotient U₁ V₁).IsSymm`. -/
theorem isSymm_mobiusQuotient [Fintype n] [DecidableEq n]
    {h : ℝ} {A QBar S P₀ U₁ V₁ : Matrix n n ℝ}
    (hStep : IsMidpointMobiusStep h A QBar S S P₀ U₁ V₁)
    (hP₀ : P₀.IsSymm) (hQ : QBar.IsSymm) (hS : S.IsSymm) (hdet : IsUnit U₁.det) :
    (mobiusQuotient U₁ V₁).IsSymm :=
  isSymm_mobiusQuotient_of_transpose_mul_eq hdet (hStep.transpose_mul_eq hP₀ hQ hS)

/-- Exact discrete quadratic energy identity for the implicit-midpoint Möbius step: when `S` is
symmetric, `2 • (U₁ᵀ * V₁) = 2 • P₀ + (h / 2) • ((U₁ + 1)ᵀ * QBar * (U₁ + 1)) +
(h / 2) • ((V₁ + P₀)ᵀ * S * (V₁ + P₀))`. -/
theorem two_mul_transpose_mul_eq [Fintype n] [DecidableEq n]
    {h : ℝ} {A QBar S P₀ U₁ V₁ : Matrix n n ℝ}
    (hStep : IsMidpointMobiusStep h A QBar S S P₀ U₁ V₁) (hS : S.IsSymm) :
    (2 : ℝ) • (U₁ᵀ * V₁) =
      (2 : ℝ) • P₀ + (h / 2) • ((U₁ + 1)ᵀ * QBar * (U₁ + 1)) +
        (h / 2) • ((V₁ + P₀)ᵀ * S * (V₁ + P₀)) := by
  obtain ⟨hU_eq, hV_eq⟩ := hStep
  have hU_diff : U₁ - 1 = -((h / 2) • (Aᵀ * (U₁ + 1))) + (h / 2) • (S * (V₁ + P₀)) := by
    have h1 : U₁ + (h / 2) • (Aᵀ * U₁) - (h / 2) • (S * V₁) =
        1 - (h / 2) • Aᵀ + (h / 2) • (S * P₀) := by
      simpa [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] using hU_eq
    calc
      U₁ - 1 = (U₁ + (h / 2) • (Aᵀ * U₁) - (h / 2) • (S * V₁)) - 1 -
          (h / 2) • (Aᵀ * U₁) + (h / 2) • (S * V₁) := by abel
      _ = (1 - (h / 2) • Aᵀ + (h / 2) • (S * P₀)) - 1 -
          (h / 2) • (Aᵀ * U₁) + (h / 2) • (S * V₁) := by rw [h1]
      _ = -((h / 2) • (Aᵀ * (U₁ + 1))) + (h / 2) • (S * (V₁ + P₀)) := by
        simp only [Matrix.mul_add, Matrix.mul_one, smul_add]; abel
  have hV_diff : V₁ - P₀ = (h / 2) • (QBar * (U₁ + 1)) + (h / 2) • (A * (V₁ + P₀)) := by
    have h2 : -((h / 2) • (QBar * U₁)) + (V₁ - (h / 2) • (A * V₁)) =
        (h / 2) • QBar + (P₀ + (h / 2) • (A * P₀)) := by
      simpa [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
        neg_smul] using hV_eq
    calc
      V₁ - P₀ = (-((h / 2) • (QBar * U₁)) + (V₁ - (h / 2) • (A * V₁))) - P₀ +
          (h / 2) • (QBar * U₁) + (h / 2) • (A * V₁) := by abel
      _ = ((h / 2) • QBar + (P₀ + (h / 2) • (A * P₀))) - P₀ +
          (h / 2) • (QBar * U₁) + (h / 2) • (A * V₁) := by rw [h2]
      _ = (h / 2) • (QBar * (U₁ + 1)) + (h / 2) • (A * (V₁ + P₀)) := by
        simp only [Matrix.mul_add, Matrix.mul_one, smul_add]; abel
  have hUT_diff : (U₁ - 1)ᵀ =
      -((h / 2) • ((U₁ + 1)ᵀ * A)) + (h / 2) • ((V₁ + P₀)ᵀ * S) := by
    rw [hU_diff, Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS.eq]
  have hPol : (2 : ℝ) • (U₁ᵀ * V₁) - (2 : ℝ) • P₀ =
      (U₁ + 1)ᵀ * (V₁ - P₀) + (U₁ - 1)ᵀ * (V₁ + P₀) := by
    rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, two_smul, two_smul]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul]
    abel
  have hRHS_eq : (U₁ + 1)ᵀ * (V₁ - P₀) + (U₁ - 1)ᵀ * (V₁ + P₀) =
      (h / 2) • ((U₁ + 1)ᵀ * QBar * (U₁ + 1)) +
        (h / 2) • ((V₁ + P₀)ᵀ * S * (V₁ + P₀)) := by
    let X := U₁ + 1; let Y := V₁ + P₀
    change Xᵀ * (V₁ - P₀) + (U₁ - 1)ᵀ * Y =
      (h / 2) • (Xᵀ * QBar * X) + (h / 2) • (Yᵀ * S * Y)
    rw [hV_diff, hUT_diff]
    change Xᵀ * ((h / 2) • (QBar * X) + (h / 2) • (A * Y)) +
      (-((h / 2) • (Xᵀ * A)) + (h / 2) • (Yᵀ * S)) * Y =
      (h / 2) • (Xᵀ * QBar * X) + (h / 2) • (Yᵀ * S * Y)
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.neg_mul, Matrix.mul_assoc]; abel
  rw [hRHS_eq] at hPol
  calc
    (2 : ℝ) • (U₁ᵀ * V₁) = (2 : ℝ) • P₀ + ((2 : ℝ) • (U₁ᵀ * V₁) - (2 : ℝ) • P₀) := by abel
    _ = (2 : ℝ) • P₀ + (h / 2) • ((U₁ + 1)ᵀ * QBar * (U₁ + 1)) +
          (h / 2) • ((V₁ + P₀)ᵀ * S * (V₁ + P₀)) := by rw [hPol]; abel

private lemma transpose_mul_eq_quarter [Fintype n] [DecidableEq n]
    {h : ℝ} {A QBar S P₀ U₁ V₁ : Matrix n n ℝ}
    (hStep : IsMidpointMobiusStep h A QBar S S P₀ U₁ V₁) (hS : S.IsSymm) :
    U₁ᵀ * V₁ = P₀ + ((h / 4) • ((U₁ + 1)ᵀ * QBar * (U₁ + 1)) +
      (h / 4) • ((V₁ + P₀)ᵀ * S * (V₁ + P₀))) := by
  have hQuad := hStep.two_mul_transpose_mul_eq hS
  have h1 : (2 : ℝ)⁻¹ * 2 = 1 := by norm_num
  have h2 : (2 : ℝ)⁻¹ * (h / 2) = h / 4 := by ring
  calc
    U₁ᵀ * V₁ = ((2 : ℝ)⁻¹) • ((2 : ℝ) • (U₁ᵀ * V₁)) := by rw [smul_smul, h1, one_smul]
    _ = ((2 : ℝ)⁻¹) • ((2 : ℝ) • P₀ + (h / 2) • ((U₁ + 1)ᵀ * QBar * (U₁ + 1)) +
          (h / 2) • ((V₁ + P₀)ᵀ * S * (V₁ + P₀))) := by rw [hQuad]
    _ = P₀ + ((h / 4) • ((U₁ + 1)ᵀ * QBar * (U₁ + 1)) +
          (h / 4) • ((V₁ + P₀)ᵀ * S * (V₁ + P₀))) := by
      simp only [smul_add, smul_smul, h1, one_smul, h2, add_assoc]

private lemma posSemidef_transpose_mul_mul_same [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (B : Matrix n n ℝ) :
    (Bᵀ * M * B).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hM.conjTranspose_mul_mul_same B

private lemma mobiusQuotient_eq_congr [Fintype n] [DecidableEq n]
    {U₁ V₁ : Matrix n n ℝ} (hdet : IsUnit U₁.det) :
    mobiusQuotient U₁ V₁ = (U₁⁻¹)ᴴ * (U₁ᵀ * V₁) * U₁⁻¹ := by
  have hdetT : IsUnit U₁ᵀ.det := by simpa using hdet
  rw [mobiusQuotient_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_mul_cancel_left _ _ hdetT]

/-- Positive-semidefiniteness preservation of the implicit-midpoint Möbius integrator: if `0 ≤ h`,
`P₀.PosSemidef`, `QBar.PosSemidef`, `S.PosSemidef`, and `IsUnit U₁.det`, then
`(mobiusQuotient U₁ V₁).PosSemidef`. -/
theorem posSemidef_mobiusQuotient [Fintype n] [DecidableEq n]
    {h : ℝ} {A QBar S P₀ U₁ V₁ : Matrix n n ℝ}
    (hStep : IsMidpointMobiusStep h A QBar S S P₀ U₁ V₁)
    (hh : 0 ≤ h) (hP₀ : P₀.PosSemidef) (hQ : QBar.PosSemidef) (hS : S.PosSemidef)
    (hdet : IsUnit U₁.det) :
    (mobiusQuotient U₁ V₁).PosSemidef := by
  have hh4 : 0 ≤ h / 4 := by linarith
  have hUV_psd : (U₁ᵀ * V₁).PosSemidef := by
    rw [hStep.transpose_mul_eq_quarter hS.isHermitian.isSymm]
    exact hP₀.add (((posSemidef_transpose_mul_mul_same hQ (U₁ + 1)).smul hh4).add
      ((posSemidef_transpose_mul_mul_same hS (V₁ + P₀)).smul hh4))
  rw [mobiusQuotient_eq_congr hdet]
  exact hUV_psd.conjTranspose_mul_mul_same U₁⁻¹

/-- Positive-definiteness preservation of the implicit-midpoint Möbius integrator: if `0 ≤ h`,
`P₀.PosDef`, `QBar.PosSemidef`, `S.PosSemidef`, and `IsUnit U₁.det`, then
`(mobiusQuotient U₁ V₁).PosDef`. -/
theorem posDef_mobiusQuotient [Fintype n] [DecidableEq n]
    {h : ℝ} {A QBar S P₀ U₁ V₁ : Matrix n n ℝ}
    (hStep : IsMidpointMobiusStep h A QBar S S P₀ U₁ V₁)
    (hh : 0 ≤ h) (hP₀ : P₀.PosDef) (hQ : QBar.PosSemidef) (hS : S.PosSemidef)
    (hdet : IsUnit U₁.det) :
    (mobiusQuotient U₁ V₁).PosDef := by
  have hh4 : 0 ≤ h / 4 := by linarith
  have hUV_pd : (U₁ᵀ * V₁).PosDef := by
    rw [hStep.transpose_mul_eq_quarter hS.isHermitian.isSymm]
    exact hP₀.add_posSemidef (((posSemidef_transpose_mul_mul_same hQ (U₁ + 1)).smul hh4).add
      ((posSemidef_transpose_mul_mul_same hS (V₁ + P₀)).smul hh4))
  have hUnitInv : IsUnit U₁⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det _ hdet)
  rw [mobiusQuotient_eq_congr hdet]
  exact hUV_pd.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hUnitInv)

/-- Zero-dynamics consistency of `IsMidpointMobiusStep`: when `A = 0`, `S₀ = 0`, `S₁ = 0`, and
`P₀ = 0`, the step forces `U₁ = 1`, `V₁ = h • QBar`, and `mobiusQuotient U₁ V₁ = h • QBar`. -/
theorem zero_dynamics_consistency [Fintype n] [DecidableEq n]
    {h : ℝ} {QBar U₁ V₁ : Matrix n n ℝ}
    (hStep : IsMidpointMobiusStep h 0 QBar 0 0 0 U₁ V₁) :
    U₁ = 1 ∧ V₁ = h • QBar ∧ mobiusQuotient U₁ V₁ = h • QBar := by
  obtain ⟨hU, hV⟩ := hStep
  simp only [Matrix.transpose_zero, smul_zero, add_zero, Matrix.one_mul, Matrix.zero_mul,
    sub_zero, Matrix.mul_zero] at hU hV
  subst hU
  rw [Matrix.mul_one, neg_smul] at hV
  have hV_eq : V₁ = h • QBar := by
    calc
      V₁ = (-((h / 2) • QBar) + V₁) + (h / 2) • QBar := by abel
      _ = (h / 2) • QBar + (h / 2) • QBar := by rw [hV]
      _ = (h / 2 + h / 2) • QBar := (add_smul _ _ _).symm
      _ = h • QBar := by rw [add_halves]
  exact ⟨rfl, hV_eq, by simp [hV_eq]⟩

end IsMidpointMobiusStep

end CayleyAndMobiusStep

/-! ### 4. Implicit-Midpoint Linear Filter Step and `Fin 2` Witnesses -/

section MidpointFilterStep

variable {n s₀ s₁ : Type*}

/-- Left-hand matrix `1 - (ΔT / 2) • A₁ + (ΔT / 2) • (P₁ * H₁ᵀ * RInv₁ * H₁)` of the
implicit-midpoint linear state-estimator step. -/
@[expose] noncomputable def midpointFilterLHS [Fintype n] [DecidableEq n] [Fintype s₁]
    (ΔT : ℝ) (A₁ P₁ : Matrix n n ℝ) (H₁ : Matrix s₁ n ℝ) (RInv₁ : Matrix s₁ s₁ ℝ) :
    Matrix n n ℝ :=
  1 - (ΔT / 2) • A₁ + (ΔT / 2) • (P₁ * H₁ᵀ * RInv₁ * H₁)

lemma midpointFilterLHS_def [Fintype n] [DecidableEq n] [Fintype s₁]
    (ΔT : ℝ) (A₁ P₁ : Matrix n n ℝ) (H₁ : Matrix s₁ n ℝ) (RInv₁ : Matrix s₁ s₁ ℝ) :
    midpointFilterLHS ΔT A₁ P₁ H₁ RInv₁ =
      1 - (ΔT / 2) • A₁ + (ΔT / 2) • (P₁ * H₁ᵀ * RInv₁ * H₁) := rfl

@[simp, grind =]
lemma midpointFilterLHS_apply [Fintype n] [DecidableEq n] [Fintype s₁]
    (ΔT : ℝ) (A₁ P₁ : Matrix n n ℝ) (H₁ : Matrix s₁ n ℝ) (RInv₁ : Matrix s₁ s₁ ℝ) (i j : n) :
    midpointFilterLHS ΔT A₁ P₁ H₁ RInv₁ i j =
      (1 : Matrix n n ℝ) i j - (ΔT / 2) * A₁ i j +
        (ΔT / 2) * (P₁ * H₁ᵀ * RInv₁ * H₁) i j := by simp [midpointFilterLHS]

@[simp]
lemma midpointFilterLHS_zero_obs [Fintype n] [DecidableEq n] [Fintype s₁]
    (ΔT : ℝ) (A₁ P₁ : Matrix n n ℝ) (RInv₁ : Matrix s₁ s₁ ℝ) :
    midpointFilterLHS ΔT A₁ P₁ (0 : Matrix s₁ n ℝ) RInv₁ = 1 - (ΔT / 2) • A₁ := by
  simp [midpointFilterLHS]

/-- Right-hand vector of the implicit-midpoint linear state-estimator step advancing prior
estimate `x₀` under source `b₀` and endpoint observations `(y₀, y₁)`. -/
@[expose]
noncomputable def midpointFilterRHS [Fintype n] [DecidableEq n] [Fintype s₀] [Fintype s₁]
    (ΔT : ℝ) (A₀ P₀ P₁ : Matrix n n ℝ)
    (H₀ : Matrix s₀ n ℝ) (RInv₀ : Matrix s₀ s₀ ℝ) (y₀ : s₀ → ℝ)
    (H₁ : Matrix s₁ n ℝ) (RInv₁ : Matrix s₁ s₁ ℝ) (y₁ : s₁ → ℝ)
    (b₀ x₀ : n → ℝ) : n → ℝ :=
  ΔT • b₀ + (1 + (ΔT / 2) • A₀ - (ΔT / 2) • (P₀ * H₀ᵀ * RInv₀ * H₀)) *ᵥ x₀ +
    (ΔT / 2) • ((P₁ * H₁ᵀ * RInv₁) *ᵥ y₁ + (P₀ * H₀ᵀ * RInv₀) *ᵥ y₀)

lemma midpointFilterRHS_def [Fintype n] [DecidableEq n] [Fintype s₀] [Fintype s₁]
    (ΔT : ℝ) (A₀ P₀ P₁ : Matrix n n ℝ)
    (H₀ : Matrix s₀ n ℝ) (RInv₀ : Matrix s₀ s₀ ℝ) (y₀ : s₀ → ℝ)
    (H₁ : Matrix s₁ n ℝ) (RInv₁ : Matrix s₁ s₁ ℝ) (y₁ : s₁ → ℝ) (b₀ x₀ : n → ℝ) :
    midpointFilterRHS ΔT A₀ P₀ P₁ H₀ RInv₀ y₀ H₁ RInv₁ y₁ b₀ x₀ =
      ΔT • b₀ + (1 + (ΔT / 2) • A₀ - (ΔT / 2) • (P₀ * H₀ᵀ * RInv₀ * H₀)) *ᵥ x₀ +
        (ΔT / 2) • ((P₁ * H₁ᵀ * RInv₁) *ᵥ y₁ + (P₀ * H₀ᵀ * RInv₀) *ᵥ y₀) := rfl

@[simp, grind =]
lemma midpointFilterRHS_apply [Fintype n] [DecidableEq n] [Fintype s₀] [Fintype s₁]
    (ΔT : ℝ) (A₀ P₀ P₁ : Matrix n n ℝ)
    (H₀ : Matrix s₀ n ℝ) (RInv₀ : Matrix s₀ s₀ ℝ) (y₀ : s₀ → ℝ)
    (H₁ : Matrix s₁ n ℝ) (RInv₁ : Matrix s₁ s₁ ℝ) (y₁ : s₁ → ℝ) (b₀ x₀ : n → ℝ) (i : n) :
    midpointFilterRHS ΔT A₀ P₀ P₁ H₀ RInv₀ y₀ H₁ RInv₁ y₁ b₀ x₀ i =
      ΔT * b₀ i + ((1 + (ΔT / 2) • A₀ - (ΔT / 2) • (P₀ * H₀ᵀ * RInv₀ * H₀)) *ᵥ x₀) i +
        (ΔT / 2) * (((P₁ * H₁ᵀ * RInv₁) *ᵥ y₁) i + ((P₀ * H₀ᵀ * RInv₀) *ᵥ y₀) i) := by
  simp [midpointFilterRHS, mul_add]

@[simp]
lemma midpointFilterRHS_zero_obs [Fintype n] [DecidableEq n] [Fintype s₀] [Fintype s₁]
    (ΔT : ℝ) (A₀ P₀ P₁ : Matrix n n ℝ) (RInv₀ : Matrix s₀ s₀ ℝ) (y₀ : s₀ → ℝ)
    (RInv₁ : Matrix s₁ s₁ ℝ) (y₁ : s₁ → ℝ) (b₀ x₀ : n → ℝ) :
    midpointFilterRHS ΔT A₀ P₀ P₁ (0 : Matrix s₀ n ℝ) RInv₀ y₀ (0 : Matrix s₁ n ℝ) RInv₁ y₁
        b₀ x₀ = ΔT • b₀ + (1 + (ΔT / 2) • A₀) *ᵥ x₀ := by
  simp [midpointFilterRHS]

/-- Relational predicate asserting that `x₁` solves the implicit-midpoint linear filter step from
`x₀` across time step `ΔT`. -/
@[expose] def IsMidpointFilterStep [Fintype n] [DecidableEq n] [Fintype s₀] [Fintype s₁]
    (ΔT : ℝ) (A₀ A₁ P₀ P₁ : Matrix n n ℝ)
    (H₀ : Matrix s₀ n ℝ) (RInv₀ : Matrix s₀ s₀ ℝ) (y₀ : s₀ → ℝ)
    (H₁ : Matrix s₁ n ℝ) (RInv₁ : Matrix s₁ s₁ ℝ) (y₁ : s₁ → ℝ)
    (b₀ x₀ x₁ : n → ℝ) : Prop :=
  midpointFilterLHS ΔT A₁ P₁ H₁ RInv₁ *ᵥ x₁ =
    midpointFilterRHS ΔT A₀ P₀ P₁ H₀ RInv₀ y₀ H₁ RInv₁ y₁ b₀ x₀

@[simp, grind =]
lemma isMidpointFilterStep_iff [Fintype n] [DecidableEq n] [Fintype s₀] [Fintype s₁]
    (ΔT : ℝ) (A₀ A₁ P₀ P₁ : Matrix n n ℝ)
    (H₀ : Matrix s₀ n ℝ) (RInv₀ : Matrix s₀ s₀ ℝ) (y₀ : s₀ → ℝ)
    (H₁ : Matrix s₁ n ℝ) (RInv₁ : Matrix s₁ s₁ ℝ) (y₁ : s₁ → ℝ) (b₀ x₀ x₁ : n → ℝ) :
    IsMidpointFilterStep ΔT A₀ A₁ P₀ P₁ H₀ RInv₀ y₀ H₁ RInv₁ y₁ b₀ x₀ x₁ ↔
      midpointFilterLHS ΔT A₁ P₁ H₁ RInv₁ *ᵥ x₁ =
        midpointFilterRHS ΔT A₀ P₀ P₁ H₀ RInv₀ y₀ H₁ RInv₁ y₁ b₀ x₀ := Iff.rfl

/-- When both observation operators vanish (`H₀ = 0` and `H₁ = 0`), `IsMidpointFilterStep` is
independent of `P₀, P₁, y₀, y₁` and reduces to the nominal implicit-midpoint ODE step. -/
theorem isMidpointFilterStep_zero_obs_iff [Fintype n] [DecidableEq n] [Fintype s₀] [Fintype s₁]
    (ΔT : ℝ) (A₀ A₁ P₀ P₁ : Matrix n n ℝ) (RInv₀ : Matrix s₀ s₀ ℝ) (y₀ : s₀ → ℝ)
    (RInv₁ : Matrix s₁ s₁ ℝ) (y₁ : s₁ → ℝ) (b₀ x₀ x₁ : n → ℝ) :
    IsMidpointFilterStep ΔT A₀ A₁ P₀ P₁ 0 RInv₀ y₀ 0 RInv₁ y₁ b₀ x₀ x₁ ↔
      (1 - (ΔT / 2) • A₁) *ᵥ x₁ = ΔT • b₀ + (1 + (ΔT / 2) • A₀) *ᵥ x₀ := by
  simp [IsMidpointFilterStep]

/-- Midpoint innovation-balance characterization of `IsMidpointFilterStep`: `x₁` solves the
implicit-midpoint filter step iff `x₁ - x₀` equals the midpoint nominal drift plus the midpoint
gain-weighted innovation `y - H *ᵥ x`. -/
theorem isMidpointFilterStep_iff_innovation [Fintype n] [DecidableEq n] [Fintype s₀] [Fintype s₁]
    (ΔT : ℝ) (A₀ A₁ P₀ P₁ : Matrix n n ℝ)
    (H₀ : Matrix s₀ n ℝ) (RInv₀ : Matrix s₀ s₀ ℝ) (y₀ : s₀ → ℝ)
    (H₁ : Matrix s₁ n ℝ) (RInv₁ : Matrix s₁ s₁ ℝ) (y₁ : s₁ → ℝ) (b₀ x₀ x₁ : n → ℝ) :
    IsMidpointFilterStep ΔT A₀ A₁ P₀ P₁ H₀ RInv₀ y₀ H₁ RInv₁ y₁ b₀ x₀ x₁ ↔
      x₁ - x₀ = ΔT • b₀ + (ΔT / 2) • (A₁ *ᵥ x₁ + A₀ *ᵥ x₀) +
        (ΔT / 2) • ((P₁ * H₁ᵀ * RInv₁) *ᵥ (y₁ - H₁ *ᵥ x₁) +
          (P₀ * H₀ᵀ * RInv₀) *ᵥ (y₀ - H₀ *ᵥ x₀)) := by
  rw [isMidpointFilterStep_iff, midpointFilterLHS_def, midpointFilterRHS_def]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, smul_add, smul_sub]
  constructor <;> intro h
  · calc
      x₁ - x₀ = (x₁ - (ΔT / 2) • (A₁ *ᵥ x₁) + (ΔT / 2) • ((P₁ * H₁ᵀ * RInv₁ * H₁) *ᵥ x₁)) - x₀ +
          (ΔT / 2) • (A₁ *ᵥ x₁) - (ΔT / 2) • ((P₁ * H₁ᵀ * RInv₁ * H₁) *ᵥ x₁) := by abel
      _ = (ΔT • b₀ + (x₀ + (ΔT / 2) • (A₀ *ᵥ x₀) -
            (ΔT / 2) • ((P₀ * H₀ᵀ * RInv₀ * H₀) *ᵥ x₀)) +
          ((ΔT / 2) • ((P₁ * H₁ᵀ * RInv₁) *ᵥ y₁) + (ΔT / 2) • ((P₀ * H₀ᵀ * RInv₀) *ᵥ y₀))) -
          x₀ + (ΔT / 2) • (A₁ *ᵥ x₁) - (ΔT / 2) • ((P₁ * H₁ᵀ * RInv₁ * H₁) *ᵥ x₁) := by rw [h]
      _ = _ := by abel
  · have h1 : x₁ = x₀ + (x₁ - x₀) := by abel
    calc
      x₁ - (ΔT / 2) • (A₁ *ᵥ x₁) + (ΔT / 2) • ((P₁ * H₁ᵀ * RInv₁ * H₁) *ᵥ x₁)
        = (x₀ + (x₁ - x₀)) - (ΔT / 2) • (A₁ *ᵥ x₁) +
            (ΔT / 2) • ((P₁ * H₁ᵀ * RInv₁ * H₁) *ᵥ x₁) := by rw [← h1]
      _ = (x₀ + (ΔT • b₀ + ((ΔT / 2) • (A₁ *ᵥ x₁) + (ΔT / 2) • (A₀ *ᵥ x₀)) +
            (((ΔT / 2) • ((P₁ * H₁ᵀ * RInv₁) *ᵥ y₁) -
              (ΔT / 2) • ((P₁ * H₁ᵀ * RInv₁ * H₁) *ᵥ x₁)) +
            ((ΔT / 2) • ((P₀ * H₀ᵀ * RInv₀) *ᵥ y₀) -
              (ΔT / 2) • ((P₀ * H₀ᵀ * RInv₀ * H₀) *ᵥ x₀))))) -
            (ΔT / 2) • (A₁ *ᵥ x₁) + (ΔT / 2) • ((P₁ * H₁ᵀ * RInv₁ * H₁) *ᵥ x₁) := by rw [h]
      _ = _ := by abel

/-- Noiseless equilibrium consistency: if `xStar` is an equilibrium of the forced dynamics at both
endpoints (`A₀ *ᵥ xStar + b₀ = 0` and `A₁ *ᵥ xStar + b₀ = 0`) and observations are noiseless at
`xStar` (`y₀ = H₀ *ᵥ xStar` and `y₁ = H₁ *ᵥ xStar`), then `xStar` is a fixed point of
`IsMidpointFilterStep`. -/
theorem isMidpointFilterStep_noiseless_equilibrium
    [Fintype n] [DecidableEq n] [Fintype s₀] [Fintype s₁]
    {ΔT : ℝ} {A₀ A₁ P₀ P₁ : Matrix n n ℝ}
    {H₀ : Matrix s₀ n ℝ} {RInv₀ : Matrix s₀ s₀ ℝ} {y₀ : s₀ → ℝ}
    {H₁ : Matrix s₁ n ℝ} {RInv₁ : Matrix s₁ s₁ ℝ} {y₁ : s₁ → ℝ} {b₀ xStar : n → ℝ}
    (hEq₀ : A₀ *ᵥ xStar + b₀ = 0) (hEq₁ : A₁ *ᵥ xStar + b₀ = 0)
    (hy₀ : y₀ = H₀ *ᵥ xStar) (hy₁ : y₁ = H₁ *ᵥ xStar) :
    IsMidpointFilterStep ΔT A₀ A₁ P₀ P₁ H₀ RInv₀ y₀ H₁ RInv₁ y₁ b₀ xStar xStar := by
  rw [isMidpointFilterStep_iff_innovation, hy₀, hy₁]
  simp only [sub_self, Matrix.mulVec_zero, add_zero, smul_zero]
  rw [eq_neg_of_add_eq_zero_left hEq₁, eq_neg_of_add_eq_zero_left hEq₀]
  ext i; simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

/-- Unique solvability of `IsMidpointFilterStep` given a left inverse `LInv` satisfying
`LInv * midpointFilterLHS = 1`. -/
theorem IsMidpointFilterStep.eq_mulVec_of_left_inv
    [Fintype n] [DecidableEq n] [Fintype s₀] [Fintype s₁]
    {ΔT : ℝ} {A₀ A₁ P₀ P₁ LInv : Matrix n n ℝ}
    {H₀ : Matrix s₀ n ℝ} {RInv₀ : Matrix s₀ s₀ ℝ} {y₀ : s₀ → ℝ}
    {H₁ : Matrix s₁ n ℝ} {RInv₁ : Matrix s₁ s₁ ℝ} {y₁ : s₁ → ℝ} {b₀ x₀ x₁ : n → ℝ}
    (hStep : IsMidpointFilterStep ΔT A₀ A₁ P₀ P₁ H₀ RInv₀ y₀ H₁ RInv₁ y₁ b₀ x₀ x₁)
    (hLeftInv : LInv * midpointFilterLHS ΔT A₁ P₁ H₁ RInv₁ = 1) :
    x₁ = LInv *ᵥ midpointFilterRHS ΔT A₀ P₀ P₁ H₀ RInv₀ y₀ H₁ RInv₁ y₁ b₀ x₀ := by
  calc
    x₁ = (1 : Matrix n n ℝ) *ᵥ x₁ := (Matrix.one_mulVec x₁).symm
    _ = (LInv * midpointFilterLHS ΔT A₁ P₁ H₁ RInv₁) *ᵥ x₁ := by rw [← hLeftInv]
    _ = LInv *ᵥ (midpointFilterLHS ΔT A₁ P₁ H₁ RInv₁ *ᵥ x₁) :=
      (Matrix.mulVec_mulVec x₁ LInv _).symm
    _ = LInv *ᵥ midpointFilterRHS ΔT A₀ P₀ P₁ H₀ RInv₀ y₀ H₁ RInv₁ y₁ b₀ x₀ := by rw [hStep]

/-- Two-sided inverse characterization of `IsMidpointFilterStep`: when `LInv` is a two-sided
inverse of `midpointFilterLHS`, `x₁` solves the filter step iff `x₁ = LInv *ᵥ midpointFilterRHS`. -/
theorem isMidpointFilterStep_iff_eq_mulVec
    [Fintype n] [DecidableEq n] [Fintype s₀] [Fintype s₁]
    {ΔT : ℝ} {A₀ A₁ P₀ P₁ LInv : Matrix n n ℝ}
    {H₀ : Matrix s₀ n ℝ} {RInv₀ : Matrix s₀ s₀ ℝ} {y₀ : s₀ → ℝ}
    {H₁ : Matrix s₁ n ℝ} {RInv₁ : Matrix s₁ s₁ ℝ} {y₁ : s₁ → ℝ} {b₀ x₀ x₁ : n → ℝ}
    (hLeftInv : LInv * midpointFilterLHS ΔT A₁ P₁ H₁ RInv₁ = 1)
    (hRightInv : midpointFilterLHS ΔT A₁ P₁ H₁ RInv₁ * LInv = 1) :
    IsMidpointFilterStep ΔT A₀ A₁ P₀ P₁ H₀ RInv₀ y₀ H₁ RInv₁ y₁ b₀ x₀ x₁ ↔
      x₁ = LInv *ᵥ midpointFilterRHS ΔT A₀ P₀ P₁ H₀ RInv₀ y₀ H₁ RInv₁ y₁ b₀ x₀ := by
  refine ⟨fun h ↦ h.eq_mulVec_of_left_inv hLeftInv, fun hx₁ ↦ ?_⟩
  rw [isMidpointFilterStep_iff, hx₁, Matrix.mulVec_mulVec, hRightInv, Matrix.one_mulVec]

/-! ### 5. Nontrivial Positive and Negative Witnesses on `Fin 2` -/

/-- Nontrivial positive witness on `Fin 2`: there exist `h > 0`, nonzero matrices
`A, QBar, S, P₀, U₁, V₁ : Matrix (Fin 2) (Fin 2) ℝ` with `P₀.PosDef`, `QBar.PosSemidef`,
`S.PosSemidef`, `IsUnit U₁.det`, and `IsMidpointMobiusStep h A QBar S S P₀ U₁ V₁` such that
`(mobiusQuotient U₁ V₁).PosDef`. -/
theorem exists_isMidpointMobiusStep_fin2_posDef :
    ∃ (h : ℝ) (A QBar S P₀ U₁ V₁ : Matrix (Fin 2) (Fin 2) ℝ),
      0 < h ∧ A ≠ 0 ∧ S ≠ 0 ∧ P₀.PosDef ∧ QBar.PosSemidef ∧ S.PosSemidef ∧
      IsUnit U₁.det ∧ IsMidpointMobiusStep h A QBar S S P₀ U₁ V₁ ∧
      (mobiusQuotient U₁ V₁).PosDef := by
  have hStep : IsMidpointMobiusStep 2 (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 1
      ((-7 : ℝ) • 1) ((-3 : ℝ) • 1) := by
    rw [isMidpointMobiusStep_iff]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hdet : IsUnit (((-7 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
  refine ⟨2, -1, 1, 1, 1, (-7 : ℝ) • 1, (-3 : ℝ) • 1, by norm_num, ?_, ?_,
    Matrix.PosDef.one, Matrix.PosSemidef.one, Matrix.PosSemidef.one, hdet, hStep,
    hStep.posDef_mobiusQuotient (by norm_num) Matrix.PosDef.one Matrix.PosSemidef.one
      Matrix.PosSemidef.one hdet⟩
  · intro hA; simpa using congr_fun (congr_fun hA 0) 0
  · intro hS; simpa using congr_fun (congr_fun hS 0) 0

/-- Nontrivial negative witness on `Fin 2`: there exist matrices on `Fin 2` violating
`IsMidpointMobiusStep`. -/
theorem exists_not_isMidpointMobiusStep_fin2 :
    ∃ (h : ℝ) (A QBar S₀ S₁ P₀ U₁ V₁ : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ IsMidpointMobiusStep h A QBar S₀ S₁ P₀ U₁ V₁ := by
  refine ⟨2, 0, 1, 0, 0, 0, 1, 0, fun hStep ↦ ?_⟩
  obtain ⟨_, hV, _⟩ := hStep.zero_dynamics_consistency
  have h00 := congr_fun (congr_fun hV 0) 0
  simp at h00

/-- Nontrivial positive witness on `Fin 2` for `IsMidpointFilterStep`: an active observation step
updating a nonzero state estimate on `Fin 2`. -/
theorem exists_isMidpointFilterStep_fin2 :
    ∃ (ΔT : ℝ) (A₀ A₁ P₀ P₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (H₀ H₁ RInv₀ RInv₁ : Matrix (Fin 2) (Fin 2) ℝ) (y₀ y₁ b₀ x₀ x₁ : Fin 2 → ℝ),
      0 < ΔT ∧ H₁ ≠ 0 ∧ x₁ ≠ x₀ ∧
      IsMidpointFilterStep ΔT A₀ A₁ P₀ P₁ H₀ RInv₀ y₀ H₁ RInv₁ y₁ b₀ x₀ x₁ := by
  refine ⟨2, 0, 0, 1, 1, 1, 1, 1, 1, 0, ![2, 4], 0, 0, ![1, 2], by norm_num, ?_, ?_, ?_⟩
  · intro hH; simpa using congr_fun (congr_fun hH 0) 0
  · intro hx; simpa using congr_fun hx 0
  · rw [isMidpointFilterStep_iff]
    ext i; fin_cases i <;>
      simp [midpointFilterLHS, midpointFilterRHS, Matrix.mulVec, dotProduct] <;> norm_num

/-- Nontrivial negative witness on `Fin 2` for `IsMidpointFilterStep`. -/
theorem exists_not_isMidpointFilterStep_fin2 :
    ∃ (ΔT : ℝ) (A₀ A₁ P₀ P₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (H₀ H₁ RInv₀ RInv₁ : Matrix (Fin 2) (Fin 2) ℝ) (y₀ y₁ b₀ x₀ x₁ : Fin 2 → ℝ),
      ¬ IsMidpointFilterStep ΔT A₀ A₁ P₀ P₁ H₀ RInv₀ y₀ H₁ RInv₁ y₁ b₀ x₀ x₁ := by
  refine ⟨2, 0, 0, 1, 1, 1, 1, 1, 1, 0, ![2, 4], 0, 0, 0, ?_⟩
  rw [isMidpointFilterStep_iff]
  intro hEq
  have h0 := congr_fun hEq 0
  simp [midpointFilterLHS, midpointFilterRHS] at h0

end MidpointFilterStep

end PaperLib.Matrix
