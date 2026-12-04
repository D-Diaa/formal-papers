/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SumHessian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.Normed

/-!
# Second-Order Calculus of Orthogonally Invariant Matrix Functions and Hessians

Under standard Lean axioms, second-order matrix calculus on real symmetric matrices
$\mathrm{Sym}_N(\mathbb{R})$ (equipped with the canonical Frobenius norm `Matrix.Norms.Frobenius`),
exact second directional derivatives of symmetric matrix polynomials without distinct-eigenvalue
assumptions, orthogonal diagonalization of $C^2$ Hessians, and sublevel-set barrier maximization.

## Main definitions

* `PaperLib.PDE.powerTrace`: power trace $P_m(A) = \mathrm{tr}(A^m)$ of a square real matrix $A$.

## Main results

* `PaperLib.PDE.firstDeriv_orthInvariant_diagonal`,
  `PaperLib.PDE.secondDeriv_orthInvariant_diagonal_general`,
  `PaperLib.PDE.secondDeriv_orthInvariant_diagonal`,
  `PaperLib.PDE.secondDeriv_orthInvariant_diagonal_lt`: John Ball's first- and second-derivative
  formulas for $C^2$ orthogonally invariant matrix functions at diagonal matrices (both with
  repeated eigenvalues and in the classical pairwise-distinct case).
* `PaperLib.PDE.geom_sum_eq_div_sub`: finite geometric sum ratio identity for $m \ge 2$.
* `PaperLib.PDE.secondDeriv_elemSymmMatrix_diagonal`,
  `PaperLib.PDE.secondDeriv_elemSymmMatrix_diagonal_of_lt_two`,
  `PaperLib.PDE.secondDeriv_sumHessianMatrix_diagonal`,
  `PaperLib.PDE.secondDeriv_sumHessianMatrix_diagonal_of_lt_two`: exact second directional
  derivatives of $S_k$ and $\tilde{S}_k(\alpha; \cdot)$ at arbitrary diagonal matrices (without
  distinct-eigenvalue hypotheses).
* `PaperLib.PDE.powerTrace_def`, `PaperLib.PDE.powerTrace_zero`, `PaperLib.PDE.powerTrace_one`,
  `PaperLib.PDE.powerTrace_diagonal`, `PaperLib.PDE.powerTrace_conj_orth`,
  `PaperLib.PDE.hasDerivAt_powerTrace`, `PaperLib.PDE.hasDerivAt_powerTrace_diagonal`,
  `PaperLib.PDE.secondDeriv_powerTrace`, `PaperLib.PDE.secondDeriv_powerTrace_diagonal`:
  algebraic identities and exact first and second directional derivatives of $P_m(A)$ at arbitrary
  matrices and diagonal matrices.
* `PaperLib.PDE.exists_orth_diagonal_antitone`, `PaperLib.PDE.hessianMatrix_comp_orth`,
  `PaperLib.PDE.exists_orth_hessianMatrix_diagonal_antitone`: orthogonal diagonalization with
  nonincreasing eigenvalues and rotation conjugation of $C^2$ Hessians.
* `PaperLib.PDE.exists_isMaxOn_sublevel_log_barrier`: interior attainment of the sublevel-set
  barrier maximum for $x \mapsto (-w(x))^\beta g(x)$.

## References

* J. M. Ball, *Differentiability properties of symmetric and isotropic functions*, Duke Math. J.
  51 (1984), no. 3, 699–728.
* M. Marcus and R. Purves, *Linear Transformations on Algebras of Matrices: The Invariance of the
  Elementary Symmetric Functions*, Canad. J. Math. 11 (1959), 383–396,
  DOI: `10.4153/cjm-1959-039-4`.
* L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second order
  elliptic equations, III: Functions of the eigenvalues of the Hessian*, Acta Math. 155 (1985),
  261–301, DOI: `10.1007/bf02392544`.
* J.-B. Hiriart-Urruty and C. Lemaréchal, *Fundamentals of Convex Analysis*, Springer, 2001,
  DOI: `10.1007/978-3-642-56468-0`, ISBN: `9783540422051`.
* R. Haslhofer and B. Kleiner, *On Brendle's estimate for the inscribed radius under mean
  curvature flow*, Int. Math. Res. Not. IMRN 2015, no. 15, 6558–6561 (2014),
  DOI: `10.1093/imrn/rnu139`.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition, Chapman and Hall/CRC, 2015, DOI: `10.1201/b18333`, ISBN: `9781482242393`.
-/

public section
noncomputable section

open Filter Finset Matrix Polynomial Set Topology

namespace PaperLib.PDE

open TauCeti.PDE

/-! ### 1. John Ball's First- and Second-Derivative Formulas -/
section BallFormula

open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

private def symBasis (j k : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.single j k 1 + Matrix.single k j 1

private def skewBasis (j k : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.single j k 1 - Matrix.single k j 1

private def diagCLM : (Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
  ({ toFun := Matrix.diagonal
     map_add' := fun u v ↦ (Matrix.diagonal_add u v).symm
     map_smul' := fun c u ↦ by ext i j; simp [Matrix.diagonal_apply] } :
    (Fin N → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ).toContinuousLinearMap

private def conjCLM (Q : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
  ({ toFun := fun M ↦ Q * M * Qᵀ
     map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
     map_smul' := fun c A ↦ by simp } :
    Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ).toContinuousLinearMap

private def signRefl (m : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun a ↦ if a = m then (-1 : ℝ) else 1)

private def swapPermMat (j k : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b ↦ if Equiv.swap j k a = b then (1 : ℝ) else 0

private def givensRot (j k : Fin N) (s : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 + (Real.cos s - 1) • (Matrix.single j j 1 + Matrix.single k k 1) +
    Real.sin s • skewBasis j k

private noncomputable def ballOmega (F : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (κ : Fin N → ℝ) (j k : Fin N) : ℝ :=
  if κ j ≠ κ k then
    (fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam)) κ (Pi.single j 1) -
      fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam)) κ (Pi.single k 1)) / (κ j - κ k)
  else
    fderiv ℝ (fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam))) κ
        (Pi.single j 1) (Pi.single j 1) -
      fderiv ℝ (fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam))) κ
        (Pi.single j 1) (Pi.single k 1)

private lemma single_transpose (a b : Fin N) :
    (Matrix.single a b (1 : ℝ))ᵀ = Matrix.single b a 1 := by
  ext x y; simp [Matrix.single, and_comm]

private lemma diag_single_eq (j : Fin N) :
    Matrix.diagonal (Pi.single j (1 : ℝ)) = Matrix.single j j 1 := by
  ext a b; by_cases ha : a = j <;> by_cases hb : b = j <;>
    simp [Matrix.single, Matrix.diagonal_apply, ha, hb, Ne.symm]

private lemma single_mul_single (a b c d : Fin N) :
    Matrix.single a b (1 : ℝ) * Matrix.single c d 1 =
      if b = c then Matrix.single a d 1 else 0 := by
  by_cases hbc : b = c
  · subst hbc; simp [Matrix.single_mul_single_same]
  · simp [hbc, Matrix.single_mul_single_of_ne]

private lemma hasDerivAt_const_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) (t₀ : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • v) v t₀ := by
  simpa using (hasDerivAt_const t₀ x).fun_add ((hasDerivAt_id t₀).smul_const v)

private lemma hasDerivAt_fderiv_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x u : E}
    {γ : ℝ → E} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (hγ : HasDerivAt γ u 0)
    (h0 : x = γ 0) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (γ t)) (fderiv ℝ (fderiv ℝ f) x u) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0

private lemma hasDerivAt_fderiv_comp_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x u : E}
    {γ : ℝ → E} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (hγ : HasDerivAt γ u 0)
    (h0 : x = γ 0) (v : E) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (γ t) v) (fderiv ℝ (fderiv ℝ f) x u v) 0 :=
  ((hasDerivAt_fderiv_comp hf hγ h0).clm_apply (hasDerivAt_const 0 v)).congr_deriv (by simp)

private lemma signRefl_mul_transpose (m : Fin N) : signRefl m * (signRefl m)ᵀ = 1 := by
  ext a b; simp only [signRefl, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp_all

private lemma signRefl_conj_diagonal (m : Fin N) (κ : Fin N → ℝ) :
    signRefl m * Matrix.diagonal κ * (signRefl m)ᵀ = Matrix.diagonal κ := by
  ext a b; simp only [signRefl, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply]; split_ifs <;> simp_all

private lemma signRefl_conj_single (m j k : Fin N) :
    signRefl m * Matrix.single j k (1 : ℝ) * (signRefl m)ᵀ =
      ((if j = m then (-1 : ℝ) else 1) * (if k = m then (-1 : ℝ) else 1)) •
        Matrix.single j k (1 : ℝ) := by
  ext a b; simp only [signRefl, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.single, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases ha : a = j <;> by_cases hb : b = k <;> simp [ha, hb, Ne.symm]

private lemma signRefl_conj_symBasis (m : Fin N) {j k : Fin N} :
    signRefl m * symBasis j k * (signRefl m)ᵀ =
      ((if j = m then (-1 : ℝ) else 1) * (if k = m then (-1 : ℝ) else 1)) • symBasis j k := by
  simp only [symBasis, Matrix.mul_add, Matrix.add_mul, signRefl_conj_single, smul_add]
  congr 1; rw [mul_comm]

private lemma swapPermMat_mul_transpose (j k : Fin N) :
    swapPermMat j k * (swapPermMat j k)ᵀ = 1 := by
  ext a b; simp only [swapPermMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hab : a = b <;> simp [hab, eq_comm]

private lemma swapPermMat_conj_diagonal (j k : Fin N) (κ : Fin N → ℝ) :
    swapPermMat j k * Matrix.diagonal κ * (swapPermMat j k)ᵀ =
      Matrix.diagonal (κ ∘ Equiv.swap j k) := by
  ext a b; simp only [swapPermMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.diagonal_apply, Function.comp_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq']
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, (Equiv.swap j k).injective.ne hab]

private lemma givensRot_transpose (j k : Fin N) (s : ℝ) :
    (givensRot j k s)ᵀ = 1 + (Real.cos s - 1) •
      (Matrix.single j j 1 + Matrix.single k k 1) - Real.sin s • skewBasis j k := by
  simp only [givensRot, skewBasis, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_sub, single_transpose, smul_sub]; abel

private lemma givensRot_mul_transpose {j k : Fin N} (hjk : j ≠ k) (s : ℝ) :
    givensRot j k s * (givensRot j k s)ᵀ = 1 := by
  let P : Matrix (Fin N) (Fin N) ℝ := Matrix.single j j 1 + Matrix.single k k 1
  let K : Matrix (Fin N) (Fin N) ℝ := skewBasis j k
  have hP2 : P * P = P := by simp [P, Matrix.mul_add, Matrix.add_mul, hjk, hjk.symm]
  have hPK : P * K = K := by
    simp only [P, K, skewBasis, Matrix.add_mul, Matrix.mul_sub, single_mul_single,
      hjk, hjk.symm, ↓reduceIte]; abel
  have hKP : K * P = K := by
    simp only [P, K, skewBasis, Matrix.mul_add, Matrix.sub_mul, single_mul_single,
      hjk, hjk.symm, ↓reduceIte]; abel
  have hK2 : K * K = -P := by
    simp only [P, K, skewBasis, Matrix.mul_sub, Matrix.sub_mul, single_mul_single,
      hjk, hjk.symm, ↓reduceIte]; abel
  have hcs : (Real.cos s - 1) + (Real.cos s - 1) + (Real.cos s - 1) ^ 2 + Real.sin s ^ 2 = 0 := by
    linarith [Real.cos_sq_add_sin_sq s]
  calc givensRot j k s * (givensRot j k s)ᵀ
      = (1 + (Real.cos s - 1) • P + Real.sin s • K) *
          (1 + (Real.cos s - 1) • P - Real.sin s • K) := by rw [givensRot_transpose]; rfl
    _ = 1 + ((Real.cos s - 1) + (Real.cos s - 1) +
          (Real.cos s - 1) ^ 2 + Real.sin s ^ 2) • P := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hP2, hPK, hKP, hK2]; module
    _ = 1 := by rw [hcs, zero_smul, add_zero]

private lemma givensRot_pi_div_four_conj_diagonal {j k : Fin N} (hjk : j ≠ k)
    {κ : Fin N → ℝ} (hκ : κ j = κ k) :
    givensRot j k (Real.pi / 4) * Matrix.diagonal κ * (givensRot j k (Real.pi / 4))ᵀ =
      Matrix.diagonal κ := by
  have hsingle_comm : ∀ r : Fin N,
      Matrix.single r r (1 : ℝ) * Matrix.diagonal κ = Matrix.diagonal κ * Matrix.single r r 1 :=
    fun r ↦ by
      ext a b; by_cases hr : r = a ∧ r = b
      · obtain ⟨rfl, rfl⟩ := hr; simp
      · simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hr]
  have hKcomm : skewBasis j k * Matrix.diagonal κ = Matrix.diagonal κ * skewBasis j k := by
    ext a b; simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, skewBasis, Matrix.sub_apply,
      Matrix.single_apply]; split_ifs <;> simp_all
  have hcomm : givensRot j k (Real.pi / 4) * Matrix.diagonal κ =
      Matrix.diagonal κ * givensRot j k (Real.pi / 4) := by
    simp only [givensRot, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hsingle_comm, hKcomm]
  rw [hcomm, Matrix.mul_assoc, givensRot_mul_transpose hjk, Matrix.mul_one]

private lemma givensRot_pi_div_four_conj_symBasis {j k : Fin N} (hjk : j ≠ k) :
    givensRot j k (Real.pi / 4) * symBasis j k * (givensRot j k (Real.pi / 4))ᵀ =
      Matrix.single j j 1 - Matrix.single k k 1 := by
  let P := Matrix.single j j (1 : ℝ) + Matrix.single k k 1
  let D := Matrix.single j j (1 : ℝ) - Matrix.single k k 1
  let S := symBasis j k; let K := skewBasis j k
  have hSP : S * P = S := by
    simp only [P, S, symBasis, Matrix.mul_add, Matrix.add_mul, single_mul_single,
      hjk, hjk.symm, ↓reduceIte]; abel
  have hPS : P * S = S := by
    simp only [P, S, symBasis, Matrix.mul_add, Matrix.add_mul, single_mul_single,
      hjk, hjk.symm, ↓reduceIte]; abel
  have hKS : K * S = D := by
    simp only [K, S, D, skewBasis, symBasis, Matrix.mul_add, Matrix.sub_mul, single_mul_single,
      hjk, hjk.symm, ↓reduceIte]; abel
  have hSK : S * K = -D := by
    simp only [K, S, D, skewBasis, symBasis, Matrix.mul_sub, Matrix.add_mul, single_mul_single,
      hjk, hjk.symm, ↓reduceIte]; abel
  have hDP : D * P = D := by
    simp only [D, P, Matrix.mul_add, Matrix.sub_mul, single_mul_single,
      hjk, hjk.symm, ↓reduceIte]; abel
  have hDK : D * K = S := by
    simp only [D, K, S, skewBasis, symBasis, Matrix.mul_sub, Matrix.sub_mul, single_mul_single,
      hjk, hjk.symm, ↓reduceIte]; abel
  set c := Real.cos (Real.pi / 4); set s := Real.sin (Real.pi / 4)
  have hcs1 : 2 * (c * s) = 1 := by
    rw [show c = Real.sqrt 2 / 2 from Real.cos_pi_div_four,
      show s = Real.sqrt 2 / 2 from Real.sin_pi_div_four]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcc : c * c - s * s = 0 := by
    rw [show c = Real.sqrt 2 / 2 from Real.cos_pi_div_four,
      show s = Real.sqrt 2 / 2 from Real.sin_pi_div_four]; ring
  have hstep1 : givensRot j k (Real.pi / 4) * S = c • S + s • D := by
    change (1 + (c - 1) • P + s • K) * S = c • S + s • D
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hPS, hKS]; module
  rw [hstep1, givensRot_transpose]
  calc (c • S + s • D) * (1 + (c - 1) • P - s • K)
      = (c * c - s * s) • S + (2 * (c * s)) • D := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, hSP, hSK, hDP, hDK]; module
    _ = D := by rw [hcc, hcs1, zero_smul, one_smul, zero_add]

private lemma skewBasis_comm_diagonal {j k : Fin N} (hjk : j ≠ k) (κ : Fin N → ℝ) :
    skewBasis j k * Matrix.diagonal κ - Matrix.diagonal κ * skewBasis j k =
      (κ k - κ j) • symBasis j k := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, skewBasis, symBasis,
    Matrix.add_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp_all; ring

private lemma skewBasis_comm_symBasis {j k : Fin N} (hjk : j ≠ k) :
    skewBasis j k * symBasis j k - symBasis j k * skewBasis j k =
      (2 : ℝ) • (Matrix.single j j 1 - Matrix.single k k 1) := by
  have h1 : skewBasis j k * symBasis j k = Matrix.single j j 1 - Matrix.single k k 1 := by
    simp only [skewBasis, symBasis, Matrix.mul_add, Matrix.sub_mul, single_mul_single,
      hjk, hjk.symm, ↓reduceIte]; abel
  have h2 : symBasis j k * skewBasis j k = -(Matrix.single j j 1 - Matrix.single k k 1) := by
    simp only [skewBasis, symBasis, Matrix.mul_sub, Matrix.add_mul, single_mul_single,
      hjk, hjk.symm, ↓reduceIte]; abel
  rw [h1, h2, sub_neg_eq_add, two_smul]

private lemma symMat_decomp_basis {B : Matrix (Fin N) (Fin N) ℝ} (hB : Bᵀ = B) :
    B = (∑ j : Fin N, B j j • Matrix.single j j 1) +
        ∑ j : Fin N, ∑ k ∈ Finset.Ioi j, B j k • symBasis j k := by
  ext a b; have hsym : B b a = B a b := congrFun (congrFun hB a) b
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, symBasis,
    Matrix.single, Matrix.of_apply]
  have hdiag : (∑ j : Fin N, B j j * if j = a ∧ j = b then (1 : ℝ) else 0) =
      if a = b then B a a else 0 := by
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [show ¬ (j = a ∧ j = b) from fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)]
  rw [hdiag]; rcases lt_trichotomy a b with hab | rfl | hba
  · simp only [hab.ne, ↓reduceIte, zero_add]; rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [hab.ne, hab.ne']
      · exact fun k hk hkb ↦ by simp [hkb, (Finset.mem_Ioi.mp hk).ne']
      · exact fun hb ↦ absurd (Finset.mem_Ioi.mpr hab) hb
    · exact fun j _ hja ↦ Finset.sum_eq_zero fun k hk ↦ by
        simp [hja, show ¬ (k = a ∧ j = b) from fun ⟨h1, h2⟩ ↦ by
          subst h1 h2; exact lt_asymm hab (Finset.mem_Ioi.mp hk)]
    · exact fun ha ↦ absurd (Finset.mem_univ a) ha
  · simp only [↓reduceIte, left_eq_add]
    exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k hk ↦ by
      have hlt := (Finset.mem_Ioi.mp hk).ne
      simp [show ¬ (j = a ∧ k = a) from fun ⟨h1, h2⟩ ↦ hlt (h1.trans h2.symm),
        show ¬ (k = a ∧ j = a) from fun ⟨h1, h2⟩ ↦ hlt (h2.trans h1.symm)]
  · simp only [hba.ne', ↓reduceIte, zero_add]; rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp [hba.ne, hba.ne', hsym]
      · exact fun k hk hka ↦ by simp [hba.ne, (Finset.mem_Ioi.mp hk).ne', hka]
      · exact fun ha ↦ absurd (Finset.mem_Ioi.mpr hba) ha
    · exact fun j _ hjb ↦ Finset.sum_eq_zero fun k hk ↦ by
        simp [hjb, show ¬ (j = a ∧ k = b) from fun ⟨h1, h2⟩ ↦ by
          subst h1 h2; exact lt_asymm hba (Finset.mem_Ioi.mp hk)]
    · exact fun hb ↦ absurd (Finset.mem_univ b) hb

private lemma fderiv_orthInvariant_comm {U : Set (Matrix (Fin N) (Fin N) ℝ)}
    {F : Matrix (Fin N) (Fin N) ℝ → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hInv : ∀ Q : Matrix (Fin N) (Fin N) ℝ, Q * Qᵀ = 1 →
      ∀ M ∈ U, Q * M * Qᵀ ∈ U ∧ F (Q * M * Qᵀ) = F M)
    {j k : Fin N} (hjk : j ≠ k) {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ U) :
    fderiv ℝ F M (skewBasis j k * M - M * skewBasis j k) = 0 := by
  have hF_at := (hF.contDiffAt (hU.mem_nhds hM)).differentiableAt (by norm_num)
  have hg : HasDerivAt (givensRot j k) (skewBasis j k) 0 :=
    (((hasDerivAt_const 0 (1 : Matrix (Fin N) (Fin N) ℝ)).fun_add
      ((by simpa using (Real.hasDerivAt_cos 0).sub_const 1 :
        HasDerivAt (fun s : ℝ ↦ Real.cos s - 1) 0 0).smul_const
        (Matrix.single j j (1 : ℝ) + Matrix.single k k 1))).fun_add
      ((by simpa using Real.hasDerivAt_sin 0 :
        HasDerivAt Real.sin 1 0).smul_const (skewBasis j k))).congr_deriv (by simp)
  let trCLM : Matrix (Fin N) (Fin N) ℝ →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    ({ toFun := Matrix.transpose
       map_add' := fun _ _ ↦ Matrix.transpose_add _ _
       map_smul' := fun _ _ ↦ Matrix.transpose_smul _ _ } :
      Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ).toContinuousLinearMap
  have hgt : HasDerivAt (fun s : ℝ ↦ (givensRot j k s)ᵀ) (-skewBasis j k) 0 :=
    (trCLM.hasFDerivAt.comp_hasDerivAt 0 hg).congr_deriv (by
      change (skewBasis j k)ᵀ = -skewBasis j k
      simp only [skewBasis, Matrix.transpose_sub, single_transpose]; abel)
  have hγ : HasDerivAt (fun s : ℝ ↦ givensRot j k s * M * (givensRot j k s)ᵀ)
      (skewBasis j k * M - M * skewBasis j k) 0 := by
    have hmul := (hg.mul_const M).mul hgt
    rwa [show givensRot j k 0 = 1 by simp [givensRot], Matrix.one_mul, Matrix.transpose_one,
      Matrix.mul_one, Matrix.mul_neg, ← sub_eq_add_neg] at hmul
  have hcomp : HasDerivAt (fun s : ℝ ↦ F (givensRot j k s * M * (givensRot j k s)ᵀ))
      (fderiv ℝ F M (skewBasis j k * M - M * skewBasis j k)) 0 :=
    hF_at.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp [givensRot])
  have hconst : (fun s : ℝ ↦ F (givensRot j k s * M * (givensRot j k s)ᵀ)) = fun _ ↦ F M :=
    funext fun s ↦ (hInv (givensRot j k s) (givensRot_mul_transpose hjk s) M hM).2
  rw [hconst] at hcomp; exact hcomp.unique (hasDerivAt_const 0 (F M))

private lemma fderiv_orthInvariant_conj {U : Set (Matrix (Fin N) (Fin N) ℝ)}
    {F : Matrix (Fin N) (Fin N) ℝ → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hInv : ∀ Q : Matrix (Fin N) (Fin N) ℝ, Q * Qᵀ = 1 →
      ∀ M ∈ U, Q * M * Qᵀ ∈ U ∧ F (Q * M * Qᵀ) = F M)
    {Q M : Matrix (Fin N) (Fin N) ℝ} (hQ : Q * Qᵀ = 1) (hM : M ∈ U)
    (hQM : Q * M * Qᵀ = M) (H : Matrix (Fin N) (Fin N) ℝ) :
    fderiv ℝ F M (Q * H * Qᵀ) = fderiv ℝ F M H := by
  have hF_at := (hF.contDiffAt (hU.mem_nhds hM)).differentiableAt (by norm_num)
  have hcongr : (fun X ↦ F (conjCLM Q X)) =ᶠ[𝓝 M] F :=
    Filter.mem_of_superset (hU.mem_nhds hM) fun X hX ↦ (hInv Q hQ X hX).2
  have hd1 : HasFDerivAt (fun X ↦ F (conjCLM Q X)) ((fderiv ℝ F M).comp (conjCLM Q)) M :=
    (show HasFDerivAt F (fderiv ℝ F M) (conjCLM Q M) from by
      change HasFDerivAt F (fderiv ℝ F M) (Q * M * Qᵀ); rw [hQM]; exact hF_at.hasFDerivAt).comp
      M (conjCLM Q).hasFDerivAt
  exact congrArg (fun L ↦ L H) (hd1.unique (hF_at.hasFDerivAt.congr_of_eventuallyEq hcongr))

private lemma secondFDeriv_orthInvariant_conj {U : Set (Matrix (Fin N) (Fin N) ℝ)}
    {F : Matrix (Fin N) (Fin N) ℝ → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hInv : ∀ Q : Matrix (Fin N) (Fin N) ℝ, Q * Qᵀ = 1 →
      ∀ M ∈ U, Q * M * Qᵀ ∈ U ∧ F (Q * M * Qᵀ) = F M)
    {Q M : Matrix (Fin N) (Fin N) ℝ} (hQ : Q * Qᵀ = 1) (hM : M ∈ U)
    (hQM : Q * M * Qᵀ = M) (H₁ H₂ : Matrix (Fin N) (Fin N) ℝ) :
    fderiv ℝ (fderiv ℝ F) M (Q * H₁ * Qᵀ) (Q * H₂ * Qᵀ) =
      fderiv ℝ (fderiv ℝ F) M H₁ H₂ := by
  have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) M :=
    ((hF.contDiffAt (hU.mem_nhds hM)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have hline := hasDerivAt_const_add_smul M H₁ 0
  have hfd_eq :
      (fun t : ℝ ↦ fderiv ℝ F (conjCLM Q (M + t • H₁)) (conjCLM Q H₂)) =ᶠ[𝓝 0]
        fun t : ℝ ↦ fderiv ℝ F (M + t • H₁) H₂ := by
    have hmem : (fun t : ℝ ↦ M + t • H₁) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hline.continuousAt.preimage_mem_nhds (by rw [zero_smul, add_zero]; exact hU.mem_nhds hM)
    filter_upwards [hmem] with t ht
    have hF_X := (hF.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)
    have hF_QX := (hF.contDiffAt (hU.mem_nhds (hInv Q hQ _ ht).1)).differentiableAt (by norm_num)
    have hcongr : (fun Y ↦ F (conjCLM Q Y)) =ᶠ[𝓝 (M + t • H₁)] F :=
      Filter.mem_of_superset (hU.mem_nhds ht) fun Y hY ↦ (hInv Q hQ Y hY).2
    exact congrArg (fun L ↦ L H₂)
      ((hF_QX.hasFDerivAt.comp (M + t • H₁) (conjCLM Q).hasFDerivAt).unique
        (hF_X.hasFDerivAt.congr_of_eventuallyEq hcongr))
  have h1 := hasDerivAt_fderiv_comp_apply hDF_diff
    ((conjCLM Q).hasFDerivAt.comp_hasDerivAt 0 hline) (by simp [conjCLM, hQM]) (conjCLM Q H₂)
  exact ((hasDerivAt_fderiv_comp_apply hDF_diff hline (by simp) H₂).congr_of_eventuallyEq
    hfd_eq).unique h1 |>.symm

private lemma fderiv_diag_eq {U : Set (Matrix (Fin N) (Fin N) ℝ)}
    {F : Matrix (Fin N) (Fin N) ℝ → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    {κ : Fin N → ℝ} (hA : Matrix.diagonal κ ∈ U) (v : Fin N → ℝ) :
    fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam)) κ v =
      fderiv ℝ F (Matrix.diagonal κ) (Matrix.diagonal v) :=
  congrArg (fun L ↦ L v) (((hF.contDiffAt (hU.mem_nhds hA)).differentiableAt
    (by norm_num)).hasFDerivAt.comp κ diagCLM.hasFDerivAt).fderiv

private lemma secondFDeriv_diag_eq {U : Set (Matrix (Fin N) (Fin N) ℝ)}
    {F : Matrix (Fin N) (Fin N) ℝ → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    {κ : Fin N → ℝ} (hA : Matrix.diagonal κ ∈ U) (u v : Fin N → ℝ) :
    fderiv ℝ (fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam))) κ u v =
      fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (Matrix.diagonal u) (Matrix.diagonal v) := by
  have hF_at := hF.contDiffAt (hU.mem_nhds hA)
  have hDF_diff := (hF_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDf_diff := ((hF_at.comp κ diagCLM.contDiff.contDiffAt).fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero
  have hline := hasDerivAt_const_add_smul κ u 0
  have hfd_eq : (fun t : ℝ ↦ fderiv ℝ F (diagCLM (κ + t • u)) (diagCLM v)) =ᶠ[𝓝 0]
      fun t : ℝ ↦ fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam)) (κ + t • u) v := by
    have hmem : (fun t : ℝ ↦ diagCLM (κ + t • u)) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      (diagCLM.continuous.continuousAt.comp hline.continuousAt).preimage_mem_nhds
        (by rw [Function.comp_apply, zero_smul, add_zero]; exact hU.mem_nhds hA)
    filter_upwards [hmem] with t ht using (fderiv_diag_eq hU hF ht v).symm
  exact ((hasDerivAt_fderiv_comp_apply hDf_diff hline (by simp) v).congr_of_eventuallyEq
    hfd_eq).unique (hasDerivAt_fderiv_comp_apply hDF_diff
      (diagCLM.hasFDerivAt.comp_hasDerivAt 0 hline) (by simp [diagCLM]) (diagCLM v))

/-- **Ball's first-derivative formula** for a $C^2$ orthogonally invariant matrix function at an
arbitrary diagonal matrix $\mathrm{diag}(\kappa) \in U$ and symmetric direction $B = B^\top$. -/
theorem firstDeriv_orthInvariant_diagonal {U : Set (Matrix (Fin N) (Fin N) ℝ)}
    {F : Matrix (Fin N) (Fin N) ℝ → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hInv : ∀ Q : Matrix (Fin N) (Fin N) ℝ, Q * Qᵀ = 1 →
      ∀ M ∈ U, Q * M * Qᵀ ∈ U ∧ F (Q * M * Qᵀ) = F M)
    {κ : Fin N → ℝ} (hA : Matrix.diagonal κ ∈ U)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : Bᵀ = B) :
    HasDerivAt (fun t : ℝ ↦ F (Matrix.diagonal κ + t • B))
      (∑ j : Fin N,
        fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam)) κ (Pi.single j 1) * B j j) 0 := by
  have hF_at := (hF.contDiffAt (hU.mem_nhds hA)).differentiableAt (by norm_num)
  have hcomp : HasDerivAt (fun t : ℝ ↦ F (Matrix.diagonal κ + t • B))
      (fderiv ℝ F (Matrix.diagonal κ) B) 0 :=
    hF_at.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hasDerivAt_const_add_smul (Matrix.diagonal κ) B 0) (by simp)
  refine hcomp.congr_deriv ?_
  conv_lhs => rw [symMat_decomp_basis hB]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  have hoff : ∑ j : Fin N, ∑ k ∈ Finset.Ioi j,
      B j k * fderiv ℝ F (Matrix.diagonal κ) (symBasis j k) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k hk ↦ by
      have h0 := fderiv_orthInvariant_conj hU hF hInv (signRefl_mul_transpose j) hA
        (signRefl_conj_diagonal j κ) (symBasis j k)
      rw [signRefl_conj_symBasis j] at h0
      simp only [↓reduceIte, (Finset.mem_Ioi.mp hk).ne.symm, mul_one, neg_one_smul, map_neg] at h0
      rw [show fderiv ℝ F (Matrix.diagonal κ) (symBasis j k) = 0 by linarith, mul_zero]
  rw [hoff, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_diag_eq hU hF hA, diag_single_eq, mul_comm]

private lemma secondFDeriv_orthInvariant_symBasis_self {U : Set (Matrix (Fin N) (Fin N) ℝ)}
    {F : Matrix (Fin N) (Fin N) ℝ → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hInv : ∀ Q : Matrix (Fin N) (Fin N) ℝ, Q * Qᵀ = 1 →
      ∀ M ∈ U, Q * M * Qᵀ ∈ U ∧ F (Q * M * Qᵀ) = F M)
    {κ : Fin N → ℝ} (hA : Matrix.diagonal κ ∈ U) {j k : Fin N} (hjk : j ≠ k) :
    fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (symBasis j k) (symBasis j k) =
      2 * ballOmega F κ j k := by
  by_cases hκ : κ j ≠ κ k
  · have hif : ballOmega F κ j k =
        (fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam)) κ (Pi.single j 1) -
          fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam)) κ (Pi.single k 1)) / (κ j - κ k) := by
      dsimp only [ballOmega]; split_ifs; rfl
    rw [hif]
    have hDF_diff := ((hF.contDiffAt (hU.mem_nhds hA)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
    let A := Matrix.diagonal κ; let S := symBasis j k; let K := skewBasis j k
    have hline := hasDerivAt_const_add_smul A S 0
    have hcomm_line : HasDerivAt (fun t : ℝ ↦ K * (A + t • S) - (A + t • S) * K)
        (K * S - S * K) 0 := by
      have heq : (fun t : ℝ ↦ K * (A + t • S) - (A + t • S) * K) =
          fun t : ℝ ↦ (K * A - A * K) + t • (K * S - S * K) := funext fun t ↦ by
        simp [Matrix.mul_add, Matrix.add_mul, smul_sub]; abel
      rw [heq]; exact hasDerivAt_const_add_smul (K * A - A * K) (K * S - S * K) 0
    have hprod := (hasDerivAt_fderiv_comp hDF_diff hline (by simp [A])).clm_apply hcomm_line
    simp only [zero_smul, add_zero] at hprod
    have hzero_ev :
        (fun t : ℝ ↦
          fderiv ℝ F (A + t • S) (K * (A + t • S) - (A + t • S) * K)) =ᶠ[𝓝 0]
          fun _ ↦ (0 : ℝ) := by
      have hmem : (fun t : ℝ ↦ A + t • S) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
        hline.continuousAt.preimage_mem_nhds (by rw [zero_smul, add_zero]; exact hU.mem_nhds hA)
      filter_upwards [hmem] with t ht using fderiv_orthInvariant_comm hU hF hInv hjk ht
    have hder0 := hprod.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hzero_ev)
    rw [skewBasis_comm_diagonal hjk κ, skewBasis_comm_symBasis hjk, map_smul, map_smul, map_sub,
      smul_eq_mul, smul_eq_mul, ← diag_single_eq j, ← diag_single_eq k] at hder0
    have hj := fderiv_diag_eq hU hF hA (Pi.single j 1)
    have hk' := fderiv_diag_eq hU hF hA (Pi.single k 1)
    change (κ k - κ j) *
        fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (symBasis j k) (symBasis j k) +
      2 * (fderiv ℝ F (Matrix.diagonal κ) (Matrix.diagonal (Pi.single j 1)) -
        fderiv ℝ F (Matrix.diagonal κ) (Matrix.diagonal (Pi.single k 1))) = 0 at hder0
    rw [← hj, ← hk'] at hder0
    field_simp [sub_ne_zero.mpr hκ]; linarith
  · have hκeq : κ j = κ k := not_ne_iff.mp hκ
    have hif : ballOmega F κ j k =
        fderiv ℝ (fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam))) κ
            (Pi.single j 1) (Pi.single j 1) -
          fderiv ℝ (fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam))) κ
            (Pi.single j 1) (Pi.single k 1) := by
      dsimp only [ballOmega]; split_ifs; rfl
    rw [hif]
    have hrot := secondFDeriv_orthInvariant_conj hU hF hInv
      (givensRot_mul_transpose hjk (Real.pi / 4)) hA
      (givensRot_pi_div_four_conj_diagonal hjk hκeq) (symBasis j k) (symBasis j k)
    rw [givensRot_pi_div_four_conj_symBasis hjk] at hrot
    have hsym : fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (Matrix.single j j (1 : ℝ))
          (Matrix.single k k 1) =
        fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (Matrix.single k k 1)
          (Matrix.single j j 1) :=
      (hF.contDiffAt (hU.mem_nhds hA)).isSymmSndFDerivAt (by norm_num) _ _
    have hswap_diag : swapPermMat j k * Matrix.diagonal κ * (swapPermMat j k)ᵀ =
        Matrix.diagonal κ := by
      rw [swapPermMat_conj_diagonal]; congr 1; ext a
      by_cases haj : a = j
      · subst haj; simp [hκeq]
      · by_cases hak : a = k
        · subst hak; simp [hκeq]
        · simp [Equiv.swap_apply_of_ne_of_ne haj hak]
    have hswap_single : swapPermMat j k * Matrix.single j j (1 : ℝ) * (swapPermMat j k)ᵀ =
        Matrix.single k k (1 : ℝ) := by
      rw [← diag_single_eq, swapPermMat_conj_diagonal, ← diag_single_eq]; congr 1; ext a
      by_cases hak : a = k
      · subst hak; simp
      · by_cases haj : a = j
        · subst haj; simp [hjk, hjk.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne haj hak, haj, hak]
    have hkk_eq_jj := secondFDeriv_orthInvariant_conj hU hF hInv
      (swapPermMat_mul_transpose j k) hA hswap_diag (Matrix.single j j 1) (Matrix.single j j 1)
    rw [hswap_single] at hkk_eq_jj
    have hexp : fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ)
        (Matrix.single j j 1 - Matrix.single k k 1)
        (Matrix.single j j 1 - Matrix.single k k 1) =
        fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (Matrix.single j j 1) (Matrix.single j j 1) -
        fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (Matrix.single j j 1) (Matrix.single k k 1) -
        fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (Matrix.single k k 1) (Matrix.single j j 1) +
        fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ)
          (Matrix.single k k 1) (Matrix.single k k 1) := by
      simp only [map_sub, sub_apply]; ring
    rw [← hrot, hexp, hkk_eq_jj, ← hsym, ← diag_single_eq, ← diag_single_eq,
      ← secondFDeriv_diag_eq hU hF hA, ← secondFDeriv_diag_eq hU hF hA]; ring

private lemma secondFDeriv_orth_diag_symBasis_zero {U : Set (Matrix (Fin N) (Fin N) ℝ)}
    {F : Matrix (Fin N) (Fin N) ℝ → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hInv : ∀ Q : Matrix (Fin N) (Fin N) ℝ, Q * Qᵀ = 1 →
      ∀ M ∈ U, Q * M * Qᵀ ∈ U ∧ F (Q * M * Qᵀ) = F M)
    {κ : Fin N → ℝ} (hA : Matrix.diagonal κ ∈ U) {r j k : Fin N} (hjk : j < k) :
    fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (Matrix.single r r 1) (symBasis j k) = 0 := by
  have hconj := secondFDeriv_orthInvariant_conj hU hF hInv (signRefl_mul_transpose j) hA
    (signRefl_conj_diagonal j κ) (Matrix.single r r 1) (symBasis j k)
  rw [signRefl_conj_single j r r, signRefl_conj_symBasis j] at hconj
  simp only [↓reduceIte, hjk.ne', mul_one, neg_one_smul, map_neg] at hconj
  rw [show (if r = j then (-1 : ℝ) else 1) * (if r = j then (-1 : ℝ) else 1) = 1 by
    by_cases hrj : r = j <;> simp [hrj], one_smul] at hconj; linarith

private lemma secondFDeriv_orth_symBasis_ne_zero {U : Set (Matrix (Fin N) (Fin N) ℝ)}
    {F : Matrix (Fin N) (Fin N) ℝ → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hInv : ∀ Q : Matrix (Fin N) (Fin N) ℝ, Q * Qᵀ = 1 →
      ∀ M ∈ U, Q * M * Qᵀ ∈ U ∧ F (Q * M * Qᵀ) = F M)
    {κ : Fin N → ℝ} (hA : Matrix.diagonal κ ∈ U) {j k p q : Fin N}
    (hjk : j < k) (hpq : p < q) (hne : (j, k) ≠ (p, q)) :
    fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (symBasis j k) (symBasis p q) = 0 := by
  have hm : ∃ m : Fin N,
      ((if j = m then (-1 : ℝ) else 1) * (if k = m then (-1 : ℝ) else 1)) *
      ((if p = m then (-1 : ℝ) else 1) * (if q = m then (-1 : ℝ) else 1)) = -1 := by
    by_cases hjp : j = p
    · subst hjp
      have hqk : q ≠ k := fun h ↦ hne (Prod.ext rfl h.symm)
      exact ⟨k, by simp [hjk.ne, hqk]⟩
    · by_cases hjq : j = q
      · subst hjq; exact ⟨k, by simp [hjk.ne, (lt_trans hpq hjk).ne]⟩
      · exact ⟨j, by simp [hjk.ne', Ne.symm hjp, Ne.symm hjq]⟩
  obtain ⟨m, hm⟩ := hm
  have hconj := secondFDeriv_orthInvariant_conj hU hF hInv (signRefl_mul_transpose m) hA
    (signRefl_conj_diagonal m κ) (symBasis j k) (symBasis p q)
  rw [signRefl_conj_symBasis m, signRefl_conj_symBasis m] at hconj
  simp only [map_smul, smul_apply, smul_eq_mul] at hconj
  have hneg : fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (symBasis j k) (symBasis p q) =
      -fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (symBasis j k) (symBasis p q) := by
    calc _ = ((if p = m then (-1 : ℝ) else 1) * (if q = m then (-1 : ℝ) else 1)) *
          (((if j = m then (-1 : ℝ) else 1) * (if k = m then (-1 : ℝ) else 1)) *
            fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ)
              (symBasis j k) (symBasis p q)) := hconj.symm
      _ = (-1) * fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (symBasis j k) (symBasis p q) := by
          linear_combination
            fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (symBasis j k) (symBasis p q) * hm
      _ = -fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (symBasis j k) (symBasis p q) := by ring
  linarith

/-- **Ball's general second-derivative formula** for a $C^2$ orthogonally invariant matrix function
at an arbitrary diagonal matrix $\mathrm{diag}(\kappa) \in U$ (allowing repeated eigenvalues) and
symmetric direction $B = B^\top$. -/
theorem secondDeriv_orthInvariant_diagonal_general {U : Set (Matrix (Fin N) (Fin N) ℝ)}
    {F : Matrix (Fin N) (Fin N) ℝ → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hInv : ∀ Q : Matrix (Fin N) (Fin N) ℝ, Q * Qᵀ = 1 →
      ∀ M ∈ U, Q * M * Qᵀ ∈ U ∧ F (Q * M * Qᵀ) = F M)
    {κ : Fin N → ℝ} (hA : Matrix.diagonal κ ∈ U)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : Bᵀ = B) :
    deriv (deriv (fun t : ℝ ↦ F (Matrix.diagonal κ + t • B))) 0 =
      (∑ j : Fin N, ∑ k : Fin N,
        fderiv ℝ (fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam))) κ
            (Pi.single j 1) (Pi.single k 1) * B j j * B k k) +
      2 * ∑ j : Fin N, ∑ k ∈ Finset.Ioi j,
        (if κ j ≠ κ k then
          (fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam)) κ (Pi.single j 1) -
            fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam)) κ (Pi.single k 1)) / (κ j - κ k)
        else
          fderiv ℝ (fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam))) κ
              (Pi.single j 1) (Pi.single j 1) -
            fderiv ℝ (fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam))) κ
              (Pi.single j 1) (Pi.single k 1)) * B j k ^ 2 := by
  have hF_at := hF.contDiffAt (hU.mem_nhds hA)
  have hDF_diff := (hF_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd1_ev : deriv (fun t : ℝ ↦ F (Matrix.diagonal κ + t • B)) =ᶠ[𝓝 0]
      fun t : ℝ ↦ fderiv ℝ F (Matrix.diagonal κ + t • B) B := by
    have hmem : (fun t : ℝ ↦ Matrix.diagonal κ + t • B) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      (hasDerivAt_const_add_smul (Matrix.diagonal κ) B 0).continuousAt.preimage_mem_nhds
        (by rw [zero_smul, add_zero]; exact hU.mem_nhds hA)
    filter_upwards [hmem] with t ht using
      (((hF.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
        t (hasDerivAt_const_add_smul (Matrix.diagonal κ) B t)).deriv
  have hd2 := hasDerivAt_fderiv_comp_apply hDF_diff
    (hasDerivAt_const_add_smul (Matrix.diagonal κ) B 0) (by simp) B
  rw [hd1_ev.deriv_eq.trans hd2.deriv]
  have hoff_diag : ∀ (r j k : Fin N), j < k →
      fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (symBasis j k) (Matrix.single r r 1) = 0 :=
    fun r j k hjk ↦ (hF_at.isSymmSndFDerivAt (by norm_num) _ _).trans
      (secondFDeriv_orth_diag_symBasis_zero hU hF hInv hA hjk)
  conv_lhs => rw [symMat_decomp_basis hB]
  simp only [map_add, add_apply, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hc1 : ∀ x : Fin N, ∑ p : Fin N, ∑ q ∈ Finset.Ioi p, B p q *
        fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (symBasis p q) (Matrix.single x x 1) = 0 :=
      fun x ↦ Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q hq ↦ by
        rw [hoff_diag x p q (Finset.mem_Ioi.mp hq), mul_zero]
    calc ∑ x : Fin N, B x x * ((∑ r : Fin N, B r r * fderiv ℝ (fderiv ℝ F)
            (Matrix.diagonal κ) (Matrix.single r r 1) (Matrix.single x x 1)) +
          ∑ p : Fin N, ∑ q ∈ Finset.Ioi p, B p q *
            fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (symBasis p q) (Matrix.single x x 1))
        = ∑ x : Fin N, ∑ r : Fin N, B x x * (B r r * fderiv ℝ (fderiv ℝ F)
            (Matrix.diagonal κ) (Matrix.single r r 1) (Matrix.single x x 1)) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [hc1 x, add_zero, Finset.mul_sum]
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl
            fun x _ ↦ by rw [secondFDeriv_diag_eq hU hF hA, diag_single_eq, diag_single_eq]; ring
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hjk : j < k := Finset.mem_Ioi.mp hk
    have hc2 : ∑ x : Fin N, B x x * fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ)
        (Matrix.single x x 1) (symBasis j k) = 0 := Finset.sum_eq_zero fun r _ ↦ by
      rw [secondFDeriv_orth_diag_symBasis_zero hU hF hInv hA hjk, mul_zero]
    have hc3 : ∑ p : Fin N, ∑ q ∈ Finset.Ioi p, B p q *
          fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (symBasis p q) (symBasis j k) =
        B j k * (2 * ballOmega F κ j k) := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · rw [secondFDeriv_orthInvariant_symBasis_self hU hF hInv hA hjk.ne]
        · exact fun q hq hqk ↦ by
            rw [secondFDeriv_orth_symBasis_ne_zero hU hF hInv hA (Finset.mem_Ioi.mp hq) hjk
              (fun h ↦ hqk (Prod.mk.inj h).2), mul_zero]
        · exact fun hk' ↦ absurd hk hk'
      · exact fun p _ hpj ↦ Finset.sum_eq_zero fun q hq ↦ by
          rw [secondFDeriv_orth_symBasis_ne_zero hU hF hInv hA (Finset.mem_Ioi.mp hq) hjk
            (fun h ↦ hpj (Prod.mk.inj h).1), mul_zero]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    calc B j k * ((∑ x : Fin N, B x x * fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ)
            (Matrix.single x x 1) (symBasis j k)) +
          ∑ p : Fin N, ∑ q ∈ Finset.Ioi p, B p q *
            fderiv ℝ (fderiv ℝ F) (Matrix.diagonal κ) (symBasis p q) (symBasis j k))
        = B j k * (0 + B j k * (2 * ballOmega F κ j k)) := by rw [hc2, hc3]
      _ = 2 * (ballOmega F κ j k * B j k ^ 2) := by ring

private lemma sum_Ioi_symm_eq_sum_erase {g : Fin N → Fin N → ℝ}
    (hgsym : ∀ j k : Fin N, g k j = g j k) :
    2 * ∑ j : Fin N, ∑ k ∈ Finset.Ioi j, g j k =
      ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, g j k := by
  have hpart : ∀ j : Fin N, Finset.univ.erase j = Finset.Ioi j ∪ Finset.Iio j := fun j ↦ by
    ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Ioi, Finset.mem_Iio]
    exact ⟨fun h ↦ lt_or_gt_of_ne h.symm, fun h ↦ h.elim ne_of_gt ne_of_lt⟩
  have hdisj : ∀ j : Fin N, Disjoint (Finset.Ioi j) (Finset.Iio j) := fun j ↦
    Finset.disjoint_left.mpr fun k h1 h2 ↦ lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)
  have hswap : ∑ j : Fin N, ∑ k ∈ Finset.Iio j, g j k =
      ∑ j : Fin N, ∑ k ∈ Finset.Ioi j, g j k := by
    have h1 : ∑ j : Fin N, ∑ k ∈ Finset.Iio j, g j k =
        ∑ j : Fin N, ∑ k : Fin N, if k < j then g j k else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext k; simp
    have h2 : ∑ j : Fin N, ∑ k ∈ Finset.Ioi j, g j k =
        ∑ j : Fin N, ∑ k : Fin N, if j < k then g j k else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext k; simp
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [hgsym]
  simp_rw [hpart, Finset.sum_union (hdisj _), Finset.sum_add_distrib, hswap]; ring

/-- **John Ball's second-derivative formula** at a diagonal matrix with pairwise
distinct eigenvalues, written in symmetric off-diagonal sum form (`k ≠ j`). -/
theorem secondDeriv_orthInvariant_diagonal {U : Set (Matrix (Fin N) (Fin N) ℝ)}
    {F : Matrix (Fin N) (Fin N) ℝ → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hInv : ∀ Q : Matrix (Fin N) (Fin N) ℝ, Q * Qᵀ = 1 →
      ∀ M ∈ U, Q * M * Qᵀ ∈ U ∧ F (Q * M * Qᵀ) = F M)
    {κ : Fin N → ℝ} (hA : Matrix.diagonal κ ∈ U) (hκ : Function.Injective κ)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : Bᵀ = B) :
    deriv (deriv (fun t : ℝ ↦ F (Matrix.diagonal κ + t • B))) 0 =
      (∑ j : Fin N, ∑ k : Fin N,
        fderiv ℝ (fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam))) κ
            (Pi.single j 1) (Pi.single k 1) * B j j * B k k) +
      ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
        ((fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam)) κ (Pi.single j 1) -
          fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam)) κ (Pi.single k 1)) / (κ j - κ k)) *
          B j k ^ 2 := by
  rw [secondDeriv_orthInvariant_diagonal_general hU hF hInv hA hB]; congr 1
  let g : Fin N → Fin N → ℝ := fun j k ↦
    ((fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam)) κ (Pi.single j 1) -
      fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam)) κ (Pi.single k 1)) / (κ j - κ k)) *
        B j k ^ 2
  have hgsym : ∀ j k : Fin N, g k j = g j k := fun j k ↦ by
    have hsym : B k j = B j k := congrFun (congrFun hB j) k
    simp only [g, hsym]
    rw [← neg_sub (fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam)) κ (Pi.single j 1)),
      ← neg_sub (κ j), neg_div_neg_eq]
  have hlt_eq : 2 * ∑ j : Fin N, ∑ k ∈ Finset.Ioi j,
      ballOmega F κ j k * B j k ^ 2 = 2 * ∑ j : Fin N, ∑ k ∈ Finset.Ioi j, g j k := by
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ by
      simp [ballOmega, g, hκ.ne (Finset.mem_Ioi.mp hk).ne]
  exact hlt_eq.trans (sum_Ioi_symm_eq_sum_erase hgsym)

/-- **John Ball's second-derivative formula** in ordered-pair (`j < k`) form for
pairwise distinct eigenvalues. -/
theorem secondDeriv_orthInvariant_diagonal_lt {U : Set (Matrix (Fin N) (Fin N) ℝ)}
    {F : Matrix (Fin N) (Fin N) ℝ → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hInv : ∀ Q : Matrix (Fin N) (Fin N) ℝ, Q * Qᵀ = 1 →
      ∀ M ∈ U, Q * M * Qᵀ ∈ U ∧ F (Q * M * Qᵀ) = F M)
    {κ : Fin N → ℝ} (hA : Matrix.diagonal κ ∈ U) (hκ : Function.Injective κ)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : Bᵀ = B) :
    deriv (deriv (fun t : ℝ ↦ F (Matrix.diagonal κ + t • B))) 0 =
      (∑ j : Fin N, ∑ k : Fin N,
        fderiv ℝ (fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam))) κ
            (Pi.single j 1) (Pi.single k 1) * B j j * B k k) +
      2 * ∑ j : Fin N, ∑ k ∈ Finset.Ioi j,
        ((fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam)) κ (Pi.single j 1) -
          fderiv ℝ (fun lam ↦ F (Matrix.diagonal lam)) κ (Pi.single k 1)) / (κ j - κ k)) *
          B j k ^ 2 := by
  rw [secondDeriv_orthInvariant_diagonal_general hU hF hInv hA hB]; congr 2
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ by
    simp [hκ.ne (Finset.mem_Ioi.mp hk).ne]

end BallFormula

/-! ### 2. Exact Second Directional Derivatives of Symmetric Matrix Polynomials -/
section MatrixPolynomials

/-- Finite geometric-sum quotient identity: for $m \ge 2$ and $a \ne b$,
$\sum_{\ell = 0}^{m - 2} a^{m - 2 - \ell} b^\ell = (a^{m - 1} - b^{m - 1}) / (a - b)$. -/
theorem geom_sum_eq_div_sub {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (hab : a ≠ b) :
    ∑ l ∈ Finset.range (m - 1), a ^ (m - 2 - l) * b ^ l =
      (a ^ (m - 1) - b ^ (m - 1)) / (a - b) := by
  rw [eq_div_iff (sub_ne_zero.mpr hab)]
  have hnat : ∀ n : ℕ, (∑ l ∈ Finset.range n, a ^ (n - 1 - l) * b ^ l) * (a - b) =
      a ^ n - b ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, add_mul]
      have hshift : ∑ l ∈ Finset.range n, a ^ (n - l) * b ^ l =
          a * ∑ l ∈ Finset.range n, a ^ (n - 1 - l) * b ^ l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [show n - l = (n - 1 - l) + 1 by have := Finset.mem_range.mp hl; omega, pow_succ']; ring
      rw [hshift, mul_assoc, ih]; ring
  simpa [show m - 1 - 1 = m - 2 by omega] using hnat (m - 1)

section ElemSymmAndSumHessian

open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

private lemma contDiff_coeff_finset_prod_mat {ι : Type*} (s : Finset ι)
    (P : ι → Matrix (Fin N) (Fin N) ℝ → Polynomial ℝ)
    (hP : ∀ i ∈ s, ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun M ↦ (P i M).coeff m)) :
    ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun M ↦ (∏ i ∈ s, P i M).coeff m) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m; simpa using (contDiff_const (c := (1 : Polynomial ℝ).coeff m))
  | @insert a s ha ih =>
    intro m
    rw [show (fun M ↦ (∏ i ∈ insert a s, P i M).coeff m) = fun M ↦
        ∑ p ∈ Finset.antidiagonal m,
          (P a M).coeff p.1 * (∏ i ∈ s, P i M).coeff p.2 from
      funext fun M ↦ by rw [Finset.prod_insert ha, Polynomial.coeff_mul]]
    exact ContDiff.sum fun p _ ↦ (hP a (Finset.mem_insert_self a s) p.1).mul
      (ih (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)) p.2)

private lemma contDiff_elemSymmMatrix (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun M : Matrix (Fin N) (Fin N) ℝ ↦ elemSymmMatrix k M) := by
  by_cases hk : k ≤ N
  · have heq : (fun M : Matrix (Fin N) (Fin N) ℝ ↦ elemSymmMatrix k M) =
        fun M ↦ (-1 : ℝ) ^ k * ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (∏ i : Fin N, M.charmatrix (σ i) i).coeff (N - k) := funext fun M ↦ by
      rw [elemSymmMatrix_of_le hk, Matrix.charpoly, Matrix.det_apply']; congr 1
      change (Polynomial.lcoeff ℝ (N - k)) (∑ σ : Equiv.Perm (Fin N), _) = _
      rw [map_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Polynomial.lcoeff_apply, show ((Equiv.Perm.sign σ : ℤ) : Polynomial ℝ) =
        Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) by simp, Polynomial.coeff_C_mul]
    rw [heq]; refine contDiff_const.mul (ContDiff.sum fun σ _ ↦ contDiff_const.mul
      (contDiff_coeff_finset_prod_mat Finset.univ (fun i M ↦ M.charmatrix (σ i) i)
        (fun i _ m ↦ ?_) (N - k)))
    have hcm : (fun M : Matrix (Fin N) (Fin N) ℝ ↦ (M.charmatrix (σ i) i).coeff m) =
        fun M ↦ (if σ i = i then (Polynomial.X : Polynomial ℝ).coeff m else 0) -
          (if m = 0 then M (σ i) i else 0) := funext fun M ↦ by
      by_cases hσ : σ i = i
      · rw [hσ, Matrix.charmatrix_apply_eq, Polynomial.coeff_sub, Polynomial.coeff_C]; simp
      · rw [Matrix.charmatrix_apply_ne M (σ i) i hσ, Polynomial.coeff_neg, Polynomial.coeff_C]
        simp [hσ]
    rw [hcm]; refine contDiff_const.sub ?_; split_ifs
    · exact ({ toFun := fun M : Matrix (Fin N) (Fin N) ℝ ↦ M (σ i) i
               map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap.contDiff
    · exact contDiff_const
  · rw [show (fun M : Matrix (Fin N) (Fin N) ℝ ↦ elemSymmMatrix k M) = fun _ ↦ 0 from
      funext fun M ↦ elemSymmMatrix_of_gt (Nat.lt_of_not_ge hk) M]
    exact contDiff_const

private lemma esymmErase_update_self (m : ℕ) (lam : Fin N → ℝ) (i : Fin N) (c : ℝ) :
    esymmErase m (Function.update lam i c) i = esymmErase m lam i :=
  Finset.sum_congr rfl fun _ hs ↦ Finset.prod_congr rfl fun _ hr ↦
    Function.update_of_ne (Finset.ne_of_mem_erase ((Finset.mem_powersetCard.mp hs).1 hr)) c lam

private lemma esymmErase₂_update_right (m : ℕ) (lam : Fin N → ℝ) (i j : Fin N) (c : ℝ) :
    esymmErase₂ m (Function.update lam j c) i j = esymmErase₂ m lam i j := by
  by_cases hij : i = j
  · subst hij; simp
  · simp only [esymmErase₂_def, hij, ↓reduceIte]
    exact Finset.sum_congr rfl fun _ hs ↦ Finset.prod_congr rfl fun _ hr ↦
      Function.update_of_ne (Finset.ne_of_mem_erase ((Finset.mem_powersetCard.mp hs).1 hr)) c lam

private lemma fderiv_esymmVec_single {k : ℕ} (hk : 1 ≤ k) (lam : Fin N → ℝ) (j : Fin N) :
    fderiv ℝ (fun μ : Fin N → ℝ ↦ elemSymmMatrix k (Matrix.diagonal μ))
      lam (Pi.single j 1) = esymmErase (k - 1) lam j := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞)
      (fun μ : Fin N → ℝ ↦ elemSymmMatrix k (Matrix.diagonal μ)) :=
    (contDiff_elemSymmMatrix k).comp diagCLM.contDiff
  have hd1 : HasDerivAt
      (fun t : ℝ ↦ elemSymmMatrix k (Matrix.diagonal (lam + t • Pi.single j 1)))
      (fderiv ℝ (fun μ ↦ elemSymmMatrix k (Matrix.diagonal μ)) lam (Pi.single j 1)) 0 :=
    (hcd.differentiable (by simp) lam).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hasDerivAt_const_add_smul lam (Pi.single j (1 : ℝ)) 0) (by simp)
  have heq : (fun t : ℝ ↦ elemSymmMatrix k (Matrix.diagonal (lam + t • Pi.single j 1))) =
      fun t : ℝ ↦ (lam j + t) * esymmErase (k - 1) lam j + esymmErase k lam j :=
    funext fun t ↦ by
      have hupd : lam + t • Pi.single j (1 : ℝ) = Function.update lam j (lam j + t) := by
        ext r; by_cases hrj : r = j <;> simp [hrj]
      rw [← esymmVec_eq_elemSymmMatrix_diagonal, hupd]
      have hsplit := esymmVec_eq_mul_erase_add (k - 1) (Function.update lam j (lam j + t)) j
      rw [Nat.sub_add_cancel hk, Function.update_self, esymmErase_update_self,
        esymmErase_update_self] at hsplit; exact hsplit
  rw [heq] at hd1
  exact hd1.unique (by simpa using (((hasDerivAt_id 0).const_add (lam j)).mul_const
    (esymmErase (k - 1) lam j)).add_const (esymmErase k lam j))

private lemma secondFDeriv_esymmVec_single {k : ℕ} (hk : 2 ≤ k)
    (lam : Fin N → ℝ) (j l : Fin N) :
    fderiv ℝ (fderiv ℝ (fun μ : Fin N → ℝ ↦ elemSymmMatrix k (Matrix.diagonal μ))) lam
        (Pi.single j 1) (Pi.single l 1) = esymmErase₂ (k - 2) lam j l := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞)
      (fun μ : Fin N → ℝ ↦ elemSymmMatrix k (Matrix.diagonal μ)) :=
    (contDiff_elemSymmMatrix k).comp diagCLM.contDiff
  have hDF_diff : DifferentiableAt ℝ
      (fderiv ℝ (fun μ : Fin N → ℝ ↦ elemSymmMatrix k (Matrix.diagonal μ))) lam :=
    (hcd.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hd1 : HasDerivAt
      (fun t : ℝ ↦ fderiv ℝ (fun μ ↦ elemSymmMatrix k (Matrix.diagonal μ))
        (lam + t • Pi.single l 1) (Pi.single j 1))
      (fderiv ℝ (fderiv ℝ (fun μ ↦ elemSymmMatrix k (Matrix.diagonal μ))) lam
        (Pi.single j 1) (Pi.single l 1)) 0 := by
    have h1 := hasDerivAt_fderiv_comp_apply hDF_diff
      (hasDerivAt_const_add_smul lam (Pi.single l (1 : ℝ)) 0) (by simp) (Pi.single j (1 : ℝ))
    rwa [← hcd.contDiffAt.isSymmSndFDerivAt (by simp)
      (Pi.single j (1 : ℝ)) (Pi.single l 1)] at h1
  have hfun : (fun t : ℝ ↦ fderiv ℝ (fun μ ↦ elemSymmMatrix k (Matrix.diagonal μ))
        (lam + t • Pi.single l 1) (Pi.single j 1)) =
      fun t : ℝ ↦ esymmErase (k - 1) (Function.update lam l (lam l + t)) j :=
    funext fun t ↦ by
      rw [fderiv_esymmVec_single (by omega)]; congr 1; ext r; by_cases hrl : r = l <;> simp [hrl]
  rw [hfun] at hd1
  by_cases hjl : j = l
  · subst hjl
    rw [show (fun t : ℝ ↦ esymmErase (k - 1) (Function.update lam j (lam j + t)) j) =
        fun _ ↦ esymmErase (k - 1) lam j from
      funext fun _ ↦ esymmErase_update_self _ _ _ _] at hd1
    simpa using hd1.unique (hasDerivAt_const 0 (esymmErase (k - 1) lam j))
  · have hlin : (fun t : ℝ ↦ esymmErase (k - 1) (Function.update lam l (lam l + t)) j) =
        fun t : ℝ ↦ (lam l + t) * esymmErase₂ (k - 2) lam j l +
          esymmErase₂ (k - 1) lam j l := funext fun t ↦ by
      have hsplit := esymmErase_succ_eq_mul_add_erase₂ (k - 2)
        (Function.update lam l (lam l + t)) hjl
      rw [show k - 2 + 1 = k - 1 by omega, Function.update_self, esymmErase₂_update_right,
        esymmErase₂_update_right] at hsplit; exact hsplit
    rw [hlin] at hd1
    exact hd1.unique (by simpa using (((hasDerivAt_id 0).const_add (lam l)).mul_const
      (esymmErase₂ (k - 2) lam j l)).add_const (esymmErase₂ (k - 1) lam j l))

/-- Exact second directional derivative of $t \mapsto S_k(\mathrm{diag}(\lambda) + t B)$ at $t = 0$
for $k \ge 2$ and symmetric $B = B^\top$, valid for arbitrary $\lambda \in \mathbb{R}^N$ (without
distinct-eigenvalue hypotheses). -/
theorem secondDeriv_elemSymmMatrix_diagonal {k : ℕ} (hk : 2 ≤ k) (lam : Fin N → ℝ)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : Bᵀ = B) :
    deriv (deriv (fun t : ℝ ↦ elemSymmMatrix k (Matrix.diagonal lam + t • B))) 0 =
      ∑ p : Fin N, ∑ q : Fin N,
        esymmErase₂ (k - 2) lam p q * (B p p * B q q - B p q ^ 2) := by
  have hInv : ∀ Q : Matrix (Fin N) (Fin N) ℝ, Q * Qᵀ = 1 →
      ∀ M ∈ (Set.univ : Set (Matrix (Fin N) (Fin N) ℝ)),
        Q * M * Qᵀ ∈ Set.univ ∧ elemSymmMatrix k (Q * M * Qᵀ) = elemSymmMatrix k M :=
    fun Q hQ M _ ↦ ⟨Set.mem_univ _, by
      simpa using elemSymmMatrix_conj_orth k (A := M) (O := Qᵀ) (by simpa using hQ)⟩
  rw [secondDeriv_orthInvariant_diagonal_general isOpen_univ
    ((contDiff_elemSymmMatrix k).of_le (by simp)).contDiffOn hInv (Set.mem_univ _) hB]
  have hdiag : ∑ j : Fin N, ∑ l : Fin N,
      fderiv ℝ (fderiv ℝ (fun μ ↦ elemSymmMatrix k (Matrix.diagonal μ))) lam
          (Pi.single j 1) (Pi.single l 1) * B j j * B l l =
      ∑ p : Fin N, ∑ q : Fin N, esymmErase₂ (k - 2) lam p q * (B p p * B q q) :=
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      rw [secondFDeriv_esymmVec_single hk lam p q]; ring
  have hω : ∀ p q : Fin N, p ≠ q →
      ballOmega (elemSymmMatrix k) lam p q = -esymmErase₂ (k - 2) lam p q := by
    intro p q hpq; by_cases hlpq : lam p ≠ lam q
    · have hif : ballOmega (elemSymmMatrix k) lam p q =
          (fderiv ℝ (fun μ ↦ elemSymmMatrix k (Matrix.diagonal μ)) lam (Pi.single p 1) -
            fderiv ℝ (fun μ ↦ elemSymmMatrix k (Matrix.diagonal μ)) lam (Pi.single q 1)) /
            (lam p - lam q) := by dsimp only [ballOmega]; split_ifs; rfl
      rw [hif, fderiv_esymmVec_single (by omega), fderiv_esymmVec_single (by omega)]
      have h1 := esymmErase_succ_eq_mul_add_erase₂ (k - 2) lam hpq
      have h2 := esymmErase_succ_eq_mul_add_erase₂ (k - 2) lam hpq.symm
      rw [show k - 2 + 1 = k - 1 by omega] at h1 h2
      rw [h1, h2, esymmErase₂_symm (k - 2) lam q p, esymmErase₂_symm (k - 1) lam q p]
      have hne : lam p - lam q ≠ 0 := sub_ne_zero.mpr hlpq
      calc (lam q * esymmErase₂ (k - 2) lam p q + esymmErase₂ (k - 1) lam p q -
              (lam p * esymmErase₂ (k - 2) lam p q + esymmErase₂ (k - 1) lam p q)) /
            (lam p - lam q)
          = (-(lam p - lam q) * esymmErase₂ (k - 2) lam p q) / (lam p - lam q) := by
              congr 1; ring
        _ = -esymmErase₂ (k - 2) lam p q := by field_simp [hne]
    · have hif : ballOmega (elemSymmMatrix k) lam p q =
          fderiv ℝ (fderiv ℝ (fun μ ↦ elemSymmMatrix k (Matrix.diagonal μ))) lam
              (Pi.single p 1) (Pi.single p 1) -
            fderiv ℝ (fderiv ℝ (fun μ ↦ elemSymmMatrix k (Matrix.diagonal μ))) lam
              (Pi.single p 1) (Pi.single q 1) := by dsimp only [ballOmega]; split_ifs; rfl
      rw [hif, secondFDeriv_esymmVec_single hk lam p p, secondFDeriv_esymmVec_single hk lam p q,
        esymmErase₂_self, zero_sub]
  have hoff : 2 * ∑ p : Fin N, ∑ q ∈ Finset.Ioi p,
      ballOmega (elemSymmMatrix k) lam p q * B p q ^ 2 =
      -∑ p : Fin N, ∑ q : Fin N, esymmErase₂ (k - 2) lam p q * B p q ^ 2 := by
    have h1 : 2 * ∑ p : Fin N, ∑ q ∈ Finset.Ioi p,
          ballOmega (elemSymmMatrix k) lam p q * B p q ^ 2 =
        -(2 * ∑ p : Fin N, ∑ q ∈ Finset.Ioi p,
          esymmErase₂ (k - 2) lam p q * B p q ^ 2) := by
      rw [← mul_neg]; congr 1
      have hs : ∑ p : Fin N, ∑ q ∈ Finset.Ioi p,
            ballOmega (elemSymmMatrix k) lam p q * B p q ^ 2 =
          ∑ p : Fin N, ∑ q ∈ Finset.Ioi p, -(esymmErase₂ (k - 2) lam p q * B p q ^ 2) :=
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q hq ↦ by
          rw [hω p q (Finset.mem_Ioi.mp hq).ne]; ring
      simpa [Finset.sum_neg_distrib] using hs
    have hsym_term : ∀ p q : Fin N,
        esymmErase₂ (k - 2) lam q p * B q p ^ 2 = esymmErase₂ (k - 2) lam p q * B p q ^ 2 :=
      fun p q ↦ by
        have hsym : B q p = B p q := congrFun (congrFun hB p) q
        rw [esymmErase₂_symm, hsym]
    have htot := sum_Ioi_symm_eq_sum_erase hsym_term
    have hdiag0 : ∀ p : Fin N, ∑ q ∈ Finset.univ.erase p,
        esymmErase₂ (k - 2) lam p q * B p q ^ 2 =
        ∑ q : Fin N, esymmErase₂ (k - 2) lam p q * B p q ^ 2 := fun p ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), esymmErase₂_self, zero_mul, zero_add]
    simp_rw [hdiag0] at htot; rw [h1, htot]
  have hgoal : (∑ j : Fin N, ∑ l : Fin N,
        fderiv ℝ (fderiv ℝ (fun μ ↦ elemSymmMatrix k (Matrix.diagonal μ))) lam
          (Pi.single j 1) (Pi.single l 1) * B j j * B l l) +
      2 * ∑ p : Fin N, ∑ q ∈ Finset.Ioi p,
        ballOmega (elemSymmMatrix k) lam p q * B p q ^ 2 =
      ∑ p : Fin N, ∑ q : Fin N,
        esymmErase₂ (k - 2) lam p q * (B p p * B q q - B p q ^ 2) := by
    rw [hdiag, hoff, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  exact hgoal

/-- For $k < 2$, the second directional derivative of $t \mapsto S_k(\mathrm{diag}(\lambda) + t B)$
at $t = 0$ vanishes identically. -/
theorem secondDeriv_elemSymmMatrix_diagonal_of_lt_two {k : ℕ} (hk : k < 2) (lam : Fin N → ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) :
    deriv (deriv (fun t : ℝ ↦ elemSymmMatrix k (Matrix.diagonal lam + t • B))) 0 = 0 := by
  interval_cases k
  · simp [elemSymmMatrix_zero]
  · by_cases hN : 1 ≤ N
    · have hlin : (fun t : ℝ ↦ elemSymmMatrix 1 (Matrix.diagonal lam + t • B)) =
          fun t : ℝ ↦ (Matrix.diagonal lam).trace + t * B.trace := funext fun t ↦ by
        rw [elemSymmMatrix_one hN, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      have hderiv : deriv (fun t : ℝ ↦ (Matrix.diagonal lam).trace + t * B.trace) =
          fun _ ↦ B.trace := funext fun t ↦ by
        simpa only [id_eq, one_mul] using
          (((hasDerivAt_id t).mul_const B.trace).const_add (Matrix.diagonal lam).trace).deriv
      rw [hlin, hderiv]; simp
    · simp [elemSymmMatrix_of_gt (Nat.lt_of_not_ge hN)]

/-- Exact second directional derivative of
$t \mapsto \tilde{S}_k(\alpha; \mathrm{diag}(\lambda) + t B)$ at $t = 0$ for $k \ge 2$ and
symmetric $B = B^\top$, valid without distinct-eigenvalue hypotheses. -/
theorem secondDeriv_sumHessianMatrix_diagonal {k : ℕ} (hk : 2 ≤ k) (α : ℝ)
    (lam : Fin N → ℝ) {B : Matrix (Fin N) (Fin N) ℝ} (hB : Bᵀ = B) :
    deriv (deriv (fun t : ℝ ↦ sumHessianMatrix k α (Matrix.diagonal lam + t • B))) 0 =
      ∑ p : Fin N, ∑ q : Fin N,
        sumHessianVecErase₂ (k - 2) α lam p q * (B p p * B q q - B p q ^ 2) := by
  have hk0 : k ≠ 0 := by omega
  have hcd : ∀ m : ℕ, ContDiff ℝ 2
      (fun t : ℝ ↦ elemSymmMatrix m (Matrix.diagonal lam + t • B)) := fun m ↦
    ((contDiff_elemSymmMatrix m).of_le (by simp)).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  rw [show (fun t : ℝ ↦ sumHessianMatrix k α (Matrix.diagonal lam + t • B)) =
    fun t : ℝ ↦ elemSymmMatrix k (Matrix.diagonal lam + t • B) +
      α * elemSymmMatrix (k - 1) (Matrix.diagonal lam + t • B) from
    funext fun t ↦ by simp [sumHessianMatrix_def, hk0]]
  have hd1 : deriv (fun t : ℝ ↦ elemSymmMatrix k (Matrix.diagonal lam + t • B) +
        α * elemSymmMatrix (k - 1) (Matrix.diagonal lam + t • B)) =
      fun t : ℝ ↦ deriv (fun s : ℝ ↦ elemSymmMatrix k (Matrix.diagonal lam + s • B)) t +
        α * deriv (fun s : ℝ ↦ elemSymmMatrix (k - 1) (Matrix.diagonal lam + s • B)) t :=
    funext fun t ↦ (((hcd k).differentiable (by norm_num) t).hasDerivAt.fun_add
      (((hcd (k - 1)).differentiable (by norm_num) t).hasDerivAt.const_mul α)).deriv
  have hdiff_d : ∀ m : ℕ, DifferentiableAt ℝ
      (deriv (fun s : ℝ ↦ elemSymmMatrix m (Matrix.diagonal lam + s • B))) 0 := fun m ↦
    (((hcd m).of_le (by decide)).deriv' (n := 1)).differentiable (by simp) 0
  rw [hd1, ((hdiff_d k).hasDerivAt.fun_add ((hdiff_d (k - 1)).hasDerivAt.const_mul α)).deriv,
    secondDeriv_elemSymmMatrix_diagonal hk lam hB]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [secondDeriv_elemSymmMatrix_diagonal_of_lt_two (by omega : 2 - 1 < 2) lam B, mul_zero,
      add_zero]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      simp [sumHessianVecErase₂_def]
  · rw [secondDeriv_elemSymmMatrix_diagonal (by omega : 2 ≤ k - 1) lam hB,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by
        simp only [sumHessianVecErase₂_def, show k - 2 ≠ 0 by omega, ↓reduceIte,
          show k - 1 - 2 = k - 2 - 1 by omega]; ring

/-- For $k < 2$, the second directional derivative of
$t \mapsto \tilde{S}_k(\alpha; \mathrm{diag}(\lambda) + t B)$ at $t = 0$ vanishes identically. -/
theorem secondDeriv_sumHessianMatrix_diagonal_of_lt_two {k : ℕ} (hk : k < 2) (α : ℝ)
    (lam : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ) :
    deriv (deriv
      (fun t : ℝ ↦ sumHessianMatrix k α (Matrix.diagonal lam + t • B))) 0 = 0 := by
  interval_cases k
  · simp [sumHessianMatrix_zero]
  · rw [show (fun t : ℝ ↦ sumHessianMatrix 1 α (Matrix.diagonal lam + t • B)) =
      fun t : ℝ ↦ elemSymmMatrix 1 (Matrix.diagonal lam + t • B) + α from
      funext fun t ↦ by simp [sumHessianMatrix_def],
      show deriv (fun t : ℝ ↦ elemSymmMatrix 1 (Matrix.diagonal lam + t • B) + α) =
        deriv (fun t : ℝ ↦ elemSymmMatrix 1 (Matrix.diagonal lam + t • B)) from
        funext fun _ ↦ deriv_add_const α]
    exact secondDeriv_elemSymmMatrix_diagonal_of_lt_two (by omega : 1 < 2) lam B

end ElemSymmAndSumHessian

section PowerTrace

variable {N : ℕ}

/-- Power trace $P_m(A) = \mathrm{tr}(A^m)$ of a square real matrix $A$. -/
@[expose] def powerTrace (m : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (A ^ m).trace

/-- Definitional unfolding of `powerTrace`. -/
theorem powerTrace_def (m : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    powerTrace m A = (A ^ m).trace := rfl

@[simp] theorem powerTrace_zero (A : Matrix (Fin N) (Fin N) ℝ) :
    powerTrace 0 A = (N : ℝ) := by simp [powerTrace]

@[simp] theorem powerTrace_one (A : Matrix (Fin N) (Fin N) ℝ) :
    powerTrace 1 A = A.trace := by simp [powerTrace]

@[simp] theorem powerTrace_diagonal (m : ℕ) (lam : Fin N → ℝ) :
    powerTrace m (Matrix.diagonal lam) = ∑ p : Fin N, lam p ^ m := by
  simp [powerTrace, Matrix.diagonal_pow, Matrix.trace, Matrix.diag]

/-- Orthogonal conjugation invariance of `powerTrace`. -/
theorem powerTrace_conj_orth (m : ℕ) {Q A : Matrix (Fin N) (Fin N) ℝ} (hQ : Q * Qᵀ = 1) :
    powerTrace m (Q * A * Qᵀ) = powerTrace m A := by
  have hQ' : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  have hpow : ∀ r : ℕ, (Q * A * Qᵀ) ^ r = Q * A ^ r * Qᵀ := fun r ↦ by
    induction r with
    | zero => simp [hQ]
    | succ r ih =>
      rw [pow_succ, pow_succ, ih]
      calc Q * A ^ r * Qᵀ * (Q * A * Qᵀ)
          = Q * A ^ r * (Qᵀ * Q) * A * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (A ^ r * A) * Qᵀ := by simp only [hQ', Matrix.mul_one, Matrix.mul_assoc]
  rw [powerTrace_def, powerTrace_def, hpow, Matrix.trace_mul_cycle, hQ', Matrix.one_mul]

section PowerTraceDeriv

open scoped Matrix.Norms.Frobenius

private lemma hasDerivAt_mat_pow_line (m : ℕ) (A B : Matrix (Fin N) (Fin N) ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (A + t • B) ^ m)
      (∑ j ∈ Finset.range m,
        (A + t₀ • B) ^ j * B * (A + t₀ • B) ^ (m - 1 - j)) t₀ := by
  induction m with
  | zero =>
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty]
    exact hasDerivAt_const t₀ (1 : Matrix (Fin N) (Fin N) ℝ)
  | succ m ih =>
    rw [show (fun t : ℝ ↦ (A + t • B) ^ (m + 1)) =
        fun t : ℝ ↦ (A + t • B) ^ m * (A + t • B) from funext fun t ↦ pow_succ _ m]
    refine (ih.mul (hasDerivAt_const_add_smul A B t₀)).congr_deriv ?_
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one,
      Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← pow_succ,
      show m - 1 - j + 1 = m - j by have := Finset.mem_range.mp hj; omega, ← Matrix.mul_assoc]

private def traceCLM : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
  ({ toFun := Matrix.trace
     map_add' := fun _ _ ↦ Matrix.trace_add _ _
     map_smul' := fun _ _ ↦ Matrix.trace_smul _ _ } :
    Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma hasDerivAt_powerTrace_at {m : ℕ} (hm : 1 ≤ m)
    (A B : Matrix (Fin N) (Fin N) ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ powerTrace m (A + t • B))
      ((m : ℝ) * ((A + t₀ • B) ^ (m - 1) * B).trace) t₀ := by
  refine (traceCLM.hasFDerivAt.comp_hasDerivAt t₀
    (hasDerivAt_mat_pow_line m A B t₀)).congr_deriv ?_
  change (∑ j ∈ Finset.range m,
    (A + t₀ • B) ^ j * B * (A + t₀ • B) ^ (m - 1 - j)).trace = _
  rw [Matrix.trace_sum]
  have hterm : ∀ j ∈ Finset.range m,
      ((A + t₀ • B) ^ j * B * (A + t₀ • B) ^ (m - 1 - j)).trace =
        ((A + t₀ • B) ^ (m - 1) * B).trace := fun j hj ↦ by
    rw [Matrix.trace_mul_cycle, ← pow_add,
      show m - 1 - j + j = m - 1 by have := Finset.mem_range.mp hj; omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- First directional derivative of $t \mapsto \mathrm{tr}((A + t B)^m)$ at $t = 0$ for
$m \ge 1$. -/
theorem hasDerivAt_powerTrace {m : ℕ} (hm : 1 ≤ m) (A B : Matrix (Fin N) (Fin N) ℝ) :
    HasDerivAt (fun t : ℝ ↦ powerTrace m (A + t • B))
      ((m : ℝ) * (A ^ (m - 1) * B).trace) 0 := by
  simpa using hasDerivAt_powerTrace_at hm A B 0

/-- First directional derivative of $t \mapsto \mathrm{tr}((\mathrm{diag}(\lambda) + t B)^m)$
at $t = 0$ for $m \ge 1$. -/
theorem hasDerivAt_powerTrace_diagonal {m : ℕ} (hm : 1 ≤ m) (lam : Fin N → ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) :
    HasDerivAt (fun t : ℝ ↦ powerTrace m (Matrix.diagonal lam + t • B))
      ((m : ℝ) * ∑ p : Fin N, lam p ^ (m - 1) * B p p) 0 := by
  refine (hasDerivAt_powerTrace hm (Matrix.diagonal lam) B).congr_deriv ?_
  simp [Matrix.diagonal_pow, Matrix.trace, Matrix.diag, Matrix.diagonal_mul]

/-- Exact second directional derivative of $t \mapsto \mathrm{tr}((A + t B)^m)$ at $t = 0$ for
$m \ge 2$. -/
theorem secondDeriv_powerTrace {m : ℕ} (hm : 2 ≤ m) (A B : Matrix (Fin N) (Fin N) ℝ) :
    deriv (deriv (fun t : ℝ ↦ powerTrace m (A + t • B))) 0 =
      (m : ℝ) * ∑ l ∈ Finset.range (m - 1), (A ^ (m - 2 - l) * B * A ^ l * B).trace := by
  rw [show deriv (fun t : ℝ ↦ powerTrace m (A + t • B)) =
    fun t : ℝ ↦ (m : ℝ) * ((A + t • B) ^ (m - 1) * B).trace from
    funext fun t ↦ (hasDerivAt_powerTrace_at (by omega) A B t).deriv]
  have hd2 : HasDerivAt (fun y : ℝ ↦ (m : ℝ) * ((A + y • B) ^ (m - 1) * B).trace)
      ((m : ℝ) * traceCLM ((∑ j ∈ Finset.range (m - 1),
        (A + (0 : ℝ) • B) ^ j * B * (A + (0 : ℝ) • B) ^ (m - 1 - 1 - j)) * B)) 0 :=
    (traceCLM.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_mat_pow_line (m - 1) A B 0).mul_const B)).const_mul (m : ℝ)
  rw [hd2.deriv]
  change (m : ℝ) * ((∑ j ∈ Finset.range (m - 1),
      (A + (0 : ℝ) • B) ^ j * B * (A + (0 : ℝ) • B) ^ (m - 1 - 1 - j)) * B).trace = _
  simp only [zero_smul, add_zero, Finset.sum_mul, Matrix.trace_sum,
    show m - 1 - 1 = m - 2 by omega]; congr 1
  rw [← Finset.sum_range_reflect (fun l ↦ (A ^ (m - 2 - l) * B * A ^ l * B).trace) (m - 1)]
  exact Finset.sum_congr rfl fun l hl ↦ by
    have hlm := Finset.mem_range.mp hl
    rw [show m - 2 - (m - 1 - 1 - l) = l by omega, show m - 1 - 1 - l = m - 2 - l by omega]

/-- Exact second directional derivative of $t \mapsto \mathrm{tr}((\mathrm{diag}(\lambda) + t B)^m)$
at $t = 0$ for $m \ge 2$ and symmetric $B = B^\top$, valid even when $\lambda_p = \lambda_q$. -/
theorem secondDeriv_powerTrace_diagonal {m : ℕ} (hm : 2 ≤ m) (lam : Fin N → ℝ)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : Bᵀ = B) :
    deriv (deriv (fun t : ℝ ↦ powerTrace m (Matrix.diagonal lam + t • B))) 0 =
      (m : ℝ) * ∑ p : Fin N, ∑ q : Fin N,
        (∑ l ∈ Finset.range (m - 1), lam p ^ (m - 2 - l) * lam q ^ l) * B p q ^ 2 := by
  rw [secondDeriv_powerTrace hm (Matrix.diagonal lam) B]; congr 1
  have htr : ∀ l : ℕ,
      (Matrix.diagonal lam ^ (m - 2 - l) * B * Matrix.diagonal lam ^ l * B).trace =
        ∑ p : Fin N, ∑ q : Fin N, (lam p ^ (m - 2 - l) * lam q ^ l) * B p q ^ 2 := fun l ↦ by
    simp only [Matrix.diagonal_pow, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hsym : B q p = B p q := congrFun (congrFun hB p) q
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq', hsym]
    change (lam ^ (m - 2 - l)) p * B p q * (lam ^ l) q * B p q = _
    simp only [Pi.pow_apply]; ring
  simp_rw [htr]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ ↦ by rw [Finset.sum_mul]

end PowerTraceDeriv

end PowerTrace

end MatrixPolynomials

/-! ### 3. Orthogonal Diagonalization of $C^2$ Hessians and Sublevel-Set Barrier Maximum -/
section HessianDiagonalizationAndBarrier

variable {N : ℕ}

/-- Every real symmetric $N \times N$ matrix can be orthogonally diagonalized with nonincreasing
diagonal entries (`Antitone lam`). -/
theorem exists_orth_diagonal_antitone {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    ∃ (Q : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ),
      Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ Antitone lam ∧ Q * A * Qᵀ = Matrix.diagonal lam := by
  let U : Matrix (Fin N) (Fin N) ℝ := hA.eigenvectorUnitary
  have hU₂ : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hdiagU : Uᵀ * A * U = Matrix.diagonal hA.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  let σ : Equiv.Perm (Fin N) := Tuple.sort (OrderDual.toDual ∘ hA.eigenvalues)
  let lam : Fin N → ℝ := hA.eigenvalues ∘ σ
  have hanti : Antitone lam := fun i j hij ↦
    Tuple.monotone_sort (OrderDual.toDual ∘ hA.eigenvalues) hij
  let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ if σ i = j then (1 : ℝ) else 0
  have hP₁ : P * Pᵀ = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, (σ.injective.ne hij).symm]
  let Q : Matrix (Fin N) (Fin N) ℝ := P * Uᵀ
  have hQ₁ : Q * Qᵀ = 1 := by
    calc Q * Qᵀ = P * (Uᵀ * U) * Pᵀ := by
          simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hU₂, Matrix.mul_one, hP₁]
  have hQ₂ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ₁
  have hQdiag : Q * A * Qᵀ = Matrix.diagonal lam := by
    have hstep : Q * A * Qᵀ = P * Matrix.diagonal hA.eigenvalues * Pᵀ := by
      calc Q * A * Qᵀ = P * (Uᵀ * A * U) * Pᵀ := by
            simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = P * Matrix.diagonal hA.eigenvalues * Pᵀ := by rw [hdiagU]
    rw [hstep]; ext i j
    simp only [P, lam, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.diagonal_apply, Function.comp_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq']
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  exact ⟨Q, lam, hQ₁, hQ₂, hanti, hQdiag⟩

/-- Conjugation identity for the classical Hessian matrix under a linear change of coordinates
$y \mapsto Q^\top y$: $D^2(u \circ Q^\top)(y_0) = Q \, D^2 u(Q^\top y_0) \, Q^\top$. -/
theorem hessianMatrix_comp_orth (Q : Matrix (Fin N) (Fin N) ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {y₀ : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ 2 u (WithLp.toLp 2 (Qᵀ *ᵥ y₀.ofLp))) :
    euclidHessian (fun y ↦ u (WithLp.toLp 2 (Qᵀ *ᵥ y.ofLp))) y₀ =
      Q * euclidHessian u (WithLp.toLp 2 (Qᵀ *ᵥ y₀.ofLp)) * Qᵀ := by
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ({ toFun := fun y ↦ WithLp.toLp 2 (Qᵀ *ᵥ y.ofLp)
       map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
       map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul] } :
      EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)).toContinuousLinearMap
  have hDF_diff : DifferentiableAt ℝ (fderiv ℝ u) (L y₀) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfd_ev : ∀ᶠ y in 𝓝 y₀,
      fderiv ℝ (fun z ↦ u (L z)) y = (fderiv ℝ u (L y)).comp L := by
    have hu_ev : ∀ᶠ x in 𝓝 (L y₀), DifferentiableAt ℝ u x :=
      (hu.eventually (by norm_num)).mono fun x hx ↦ hx.differentiableAt (by norm_num)
    filter_upwards [L.continuous.continuousAt.preimage_mem_nhds hu_ev] with y hy
    exact (hy.hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have hclm_u : ∀ p q : Fin N,
      fderiv ℝ (fderiv ℝ u) (L y₀) (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
        euclidHessian u (L y₀) p q := fun p q ↦ by
    rw [euclidHessian_apply, (hDF_diff.hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single q (1 : ℝ)) (L y₀))).fderiv]; simp
  have hexpand : ∀ v : EuclideanSpace ℝ (Fin N),
      v = ∑ p : Fin N, v p • EuclideanSpace.single p (1 : ℝ) := fun v ↦ by
    ext i; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  have hL_single : ∀ i p : Fin N, (L (EuclideanSpace.single i 1)) p = Q i p := fun i p ↦ by
    simp [L, EuclideanSpace.single]
  ext i j
  have hcongr :
      (fun y ↦ fderiv ℝ (fun z ↦ u (L z)) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 y₀]
        fun y ↦ fderiv ℝ u (L y) (L (EuclideanSpace.single j 1)) :=
    hfd_ev.mono fun y hy ↦ by simp [hy]
  rw [euclidHessian_apply,
    show (fun y ↦ u (WithLp.toLp 2 (Qᵀ *ᵥ y.ofLp))) = fun y ↦ u (L y) from rfl,
    hcongr.fderiv_eq]
  have hd : HasFDerivAt (fun y ↦ fderiv ℝ u (L y) (L (EuclideanSpace.single j 1)))
      (((fderiv ℝ (fderiv ℝ u) (L y₀)).comp L).flip (L (EuclideanSpace.single j 1))) y₀ :=
    ((hDF_diff.hasFDerivAt.comp y₀ L.hasFDerivAt).clm_apply
      (hasFDerivAt_const (L (EuclideanSpace.single j 1)) y₀)).congr_fderiv (by ext v; simp)
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]
  conv_lhs =>
    rw [hexpand (L (EuclideanSpace.single i 1)), hexpand (L (EuclideanSpace.single j 1))]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hL_single, hclm_u,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have heq : euclidHessian u (L y₀) = euclidHessian u (WithLp.toLp 2 (Qᵀ *ᵥ y₀.ofLp)) := rfl
  rw [heq]
  ring

/-- Orthogonal diagonalization of the classical Hessian matrix of a $C^2$ function at an interior
point $x_0 \in \Omega$, with eigenvalues ordered nonincreasingly (`Antitone lam`). -/
theorem exists_orth_hessianMatrix_diagonal_antitone {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ Ω) :
    ∃ (Q : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ),
      Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ Antitone lam ∧
        Q * euclidHessian u x₀ * Qᵀ = Matrix.diagonal lam :=
  exists_orth_diagonal_antitone (pv_hessian_isHerm hΩ hu hx₀)

/-- **Sublevel-set barrier maximum attainment**: on a bounded open set $U \subseteq \mathbb{R}^N$,
if $w \in C(\overline{U})$ satisfies $w < 0$ on $U$ and $w = 0$ on $\partial U$, $\beta > 0$, and
$g \in C(\overline{U})$ is strictly positive at some point of $U$, then the barrier product
$x \mapsto (-w(x))^\beta g(x)$ attains its maximum on $U$ at an interior point $x_0 \in U$. -/
theorem exists_isMaxOn_sublevel_log_barrier {U : Set (EuclideanSpace ℝ (Fin N))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_cont : ContinuousOn w (closure U))
    (hw_neg : ∀ x ∈ U, w x < 0) (hw_bdry : ∀ x ∈ frontier U, w x = 0)
    {β : ℝ} (hβ : 0 < β)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_cont : ContinuousOn g (closure U))
    (hg_pos : ∃ x ∈ U, 0 < g x) :
    ∃ x₀ ∈ U, IsMaxOn (fun x ↦ (-w x) ^ β * g x) U x₀ := by
  obtain ⟨x₁, hx₁U, hgx₁⟩ := hg_pos
  have hcl_cpt : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hUb.closure
  have hΦ_cont : ContinuousOn (fun x ↦ (-w x) ^ β * g x) (closure U) :=
    ((Real.continuous_rpow_const hβ.le).comp_continuousOn hw_cont.neg).mul hg_cont
  obtain ⟨x₀, hx₀_cl, hmax⟩ :=
    hcl_cpt.exists_isMaxOn ⟨x₁, subset_closure hx₁U⟩ hΦ_cont
  have hΦ_x₁_pos : 0 < (-w x₁) ^ β * g x₁ :=
    mul_pos (Real.rpow_pos_of_pos (neg_pos.mpr (hw_neg x₁ hx₁U)) β) hgx₁
  have hx₀U : x₀ ∈ U := by
    by_contra hx₀_notU
    have hx₀_fr : x₀ ∈ frontier U := ⟨hx₀_cl, by rwa [hUo.interior_eq]⟩
    have hΦ_x₀ : (-w x₀) ^ β * g x₀ = 0 := by
      rw [hw_bdry x₀ hx₀_fr, neg_zero, Real.zero_rpow hβ.ne', zero_mul]
    have hle : (-w x₁) ^ β * g x₁ ≤ (-w x₀) ^ β * g x₀ := hmax (subset_closure hx₁U)
    linarith
  exact ⟨x₀, hx₀U, fun x hx ↦ hmax (subset_closure hx)⟩

/- Non-vacuity witness on $\mathrm{Sym}_2(\mathbb{R})$ verifying
`secondDeriv_elemSymmMatrix_diagonal` at a repeated diagonal matrix with a non-diagonal symmetric
perturbation. -/
example :
    deriv (deriv (fun t : ℝ ↦ elemSymmMatrix 2
      (Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) +
        t • Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1))) 0 = -2 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hB : Bᵀ = B := by ext i j; simp [B, eq_comm]
  rw [secondDeriv_elemSymmMatrix_diagonal (k := 2) le_rfl (fun _ : Fin 2 ↦ (1 : ℝ)) hB]
  norm_num [B, esymmErase₂_def, Fin.sum_univ_two]

end HessianDiagonalizationAndBarrier

end PaperLib.PDE
