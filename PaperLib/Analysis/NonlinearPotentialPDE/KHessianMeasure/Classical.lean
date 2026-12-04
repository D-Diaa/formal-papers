/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Classical $k$-Hessian Operators and the Gårding Admissibility Cone

Classical Hessian matrices $D^2 u(x)$, elementary symmetric matrix invariants $S_k(A)$, classical
$k$-Hessian operators $F_k[u](x) = S_k(D^2 u(x))$, the closed Gårding admissibility cone
$\overline{\Gamma}_k$, spectral positivity and tangential-projection evaluations, and the
directional second-derivative quadratic form identity for $C^2$ functions on $\mathbb{R}^N$.

## Main declarations

* `TauCeti.PDE.euclidHessian`, `TauCeti.PDE.euclidHessian_half_norm_sq`,
  `TauCeti.PDE.euclidHessian_const_mul_half_norm_sq`, `TauCeti.PDE.euclidHessian_sub`.
* `TauCeti.PDE.elemSymmMatrix`, `TauCeti.PDE.elemSymmMatrix_one`,
  `TauCeti.PDE.elemSymmMatrix_self`, `TauCeti.PDE.elemSymmMatrix_one_matrix`,
  `TauCeti.PDE.elemSymmMatrix_smul_proj_unit`, `TauCeti.PDE.pos_elemSymmMatrix_of_ge_smul_one`.
* `TauCeti.PDE.kHessianOp`, `TauCeti.PDE.kHessianOp_half_norm_sq`.
* `TauCeti.PDE.IsKAdmissibleMatrix`, `TauCeti.PDE.isKAdmissibleMatrix_zero_matrix`,
  `TauCeti.PDE.isKAdmissibleMatrix_one_matrix`, `TauCeti.PDE.not_isKAdmissibleMatrix_neg_one`,
  `TauCeti.PDE.second_deriv_line_eq_quadForm`.
-/

public section

noncomputable section

open Polynomial
open scoped InnerProductSpace Matrix Topology

namespace TauCeti.PDE

section ClassicalKHessian

variable {N : ℕ}

/-- Classical Hessian matrix $D^2 u(x) = (\partial_i \partial_j u(x))_{i,j}$ on $\mathbb{R}^N$. -/
def euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `euclidHessian u x` into coordinate partial derivatives. -/
theorem euclidHessian_def (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    euclidHessian u x = Matrix.of fun i j ↦
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) := (rfl)

/-- The $(i, j)$ entry of `euclidHessian u x` is the iterated directional derivative along the
$j$-th and $i$-th standard basis vectors. -/
@[simp, grind =]
theorem euclidHessian_apply (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (i j : Fin N) :
    euclidHessian u x i j =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) := (rfl)

/-- Adding a constant to a function does not change its classical Hessian matrix. -/
@[simp]
theorem euclidHessian_add_const (u : EuclideanSpace ℝ (Fin N) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    euclidHessian (fun y ↦ u y + c) x = euclidHessian u x := by
  ext i j; simp only [euclidHessian_apply, fderiv_add_const]

/-- The classical Hessian matrix of a constant function is zero. -/
@[simp]
theorem euclidHessian_const (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    euclidHessian (fun _ ↦ c) x = 0 := by
  ext i j; simp [euclidHessian_apply]

/-- The classical Hessian matrix of the zero function is zero. -/
@[simp]
theorem euclidHessian_zero (x : EuclideanSpace ℝ (Fin N)) :
    euclidHessian (0 : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 :=
  euclidHessian_const 0 x

private lemma hasFDerivAt_half_norm_sq (x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (innerSL ℝ x) x := by
  have h := ((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ)
  have hL : (1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ _)) =
      innerSL ℝ x := by
    ext v; simp [two_smul]; ring
  exact hL ▸ h

/-- The Hessian matrix of $y \mapsto \varepsilon \cdot \frac{1}{2}\|y\|^2$ is $\varepsilon I_N$. -/
theorem euclidHessian_const_mul_half_norm_sq (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    euclidHessian (fun y : EuclideanSpace ℝ (Fin N) ↦ ε * ((1 / 2 : ℝ) * ‖y‖ ^ 2)) x =
      ε • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  have hf : ∀ y, fderiv ℝ (fun z : EuclideanSpace ℝ (Fin N) ↦ ε * ((1 / 2 : ℝ) * ‖z‖ ^ 2)) y =
      ε • innerSL ℝ y := fun y ↦ ((hasFDerivAt_half_norm_sq y).const_mul ε).fderiv
  ext i j
  simp only [euclidHessian_apply, hf, smul_apply, smul_eq_mul]
  have hlin : (fun y : EuclideanSpace ℝ (Fin N) ↦
      ε * innerSL ℝ y (EuclideanSpace.single j 1)) =
      (ε • innerSL ℝ (EuclideanSpace.single j 1) : EuclideanSpace ℝ (Fin N) → ℝ) :=
    funext fun y ↦ by simp [real_inner_comm]
  rw [hlin, ContinuousLinearMap.fderiv, smul_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_left, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij, EuclideanSpace.single]

/-- The Hessian matrix of $y \mapsto \frac{1}{2}\|y\|^2$ is the identity matrix $I_N$. -/
theorem euclidHessian_half_norm_sq (x : EuclideanSpace ℝ (Fin N)) :
    euclidHessian (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = 1 := by
  simpa using euclidHessian_const_mul_half_norm_sq (1 : ℝ) x

/-- Linearity of `euclidHessian` under subtraction of $C^2$ functions on an open set. -/
theorem euclidHessian_sub {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin N))} (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ D) (hu : ContDiffOn ℝ 2 u D) (hv : ContDiffOn ℝ 2 v D) :
    euclidHessian (fun y ↦ u y - v y) x = euclidHessian u x - euclidHessian v x := by
  have hu_df : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.contDiffAt (hD.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hv_df : DifferentiableAt ℝ (fderiv ℝ v) x :=
    ((hv.contDiffAt (hD.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hsub_ev : ∀ᶠ y in 𝓝 x, fderiv ℝ (fun z ↦ u z - v z) y = fderiv ℝ u y - fderiv ℝ v y :=
    Filter.mem_of_superset (hD.mem_nhds hx) fun y hy ↦
      fderiv_fun_sub ((hu.contDiffAt (hD.mem_nhds hy)).differentiableAt (by norm_num))
        ((hv.contDiffAt (hD.mem_nhds hy)).differentiableAt (by norm_num))
  ext i j
  rw [Matrix.sub_apply, euclidHessian_apply, euclidHessian_apply, euclidHessian_apply]
  have hcongr : (fun y ↦ fderiv ℝ (fun z ↦ u z - v z) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1) -
        fderiv ℝ v y (EuclideanSpace.single j 1) := hsub_ev.mono fun y hy ↦ by simp [hy]
  rw [hcongr.fderiv_eq, fderiv_fun_sub
    (hu_df.clm_apply (differentiableAt_const (EuclideanSpace.single j 1)))
    (hv_df.clm_apply (differentiableAt_const (EuclideanSpace.single j 1)))]
  rfl

/-- $k$-th elementary symmetric polynomial $S_k(A)$ of the eigenvalues of an $N \times N$ real
matrix $A$: $(-1)^k [X^{N - k}] \chi_A(X)$ for $k \le N$ and $0$ for $k > N$. -/
def elemSymmMatrix (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  if k ≤ N then (-1 : ℝ) ^ k * A.charpoly.coeff (N - k) else 0

/-- Definitional unfolding of `elemSymmMatrix k A` via the characteristic polynomial of $A$. -/
theorem elemSymmMatrix_def (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrix k A = if k ≤ N then (-1 : ℝ) ^ k * A.charpoly.coeff (N - k) else 0 := (rfl)

/-- For $k \le N$, $S_k(A) = (-1)^k [X^{N - k}] \chi_A(X)$. -/
theorem elemSymmMatrix_of_le {k : ℕ} (hk : k ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrix k A = (-1 : ℝ) ^ k * A.charpoly.coeff (N - k) := by
  simp [elemSymmMatrix, hk]

/-- For $k > N$, the $k$-th elementary symmetric matrix invariant $S_k(A)$ vanishes. -/
theorem elemSymmMatrix_of_gt {k : ℕ} (hk : N < k) (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrix k A = 0 := by
  simp [elemSymmMatrix, Nat.not_le.mpr hk]

/-- The $0$-th elementary symmetric matrix invariant $S_0(A)$ is identically $1$. -/
@[simp]
theorem elemSymmMatrix_zero (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrix 0 A = 1 := by
  rw [elemSymmMatrix_of_le (Nat.zero_le N)]
  have hdeg : A.charpoly.natDegree = N := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hlead : A.charpoly.coeff N = 1 :=
    (congrArg A.charpoly.coeff hdeg.symm).trans A.charpoly_monic.leadingCoeff
  simp [hlead]

/-- For $N \ge 1$, the first elementary symmetric matrix invariant $S_1(A)$ is the trace of $A$. -/
@[simp]
theorem elemSymmMatrix_one (hN : 1 ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrix 1 A = A.trace := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  rw [elemSymmMatrix_of_le hN]
  have htr : A.trace = -A.charpoly.coeff (N - 1) := by
    simpa using Matrix.trace_eq_neg_charpoly_coeff A
  linarith

/-- The top elementary symmetric matrix invariant $S_N(A)$ is the determinant $\det A$. -/
@[simp]
theorem elemSymmMatrix_self (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrix N A = A.det := by
  rw [elemSymmMatrix_of_le le_rfl, Nat.sub_self]
  simpa using (Matrix.det_eq_sign_charpoly_coeff A).symm

/-- For $k \ge 1$, the $k$-th elementary symmetric invariant of the zero matrix vanishes. -/
@[simp]
theorem elemSymmMatrix_zero_matrix {k : ℕ} (hk : 1 ≤ k) :
    elemSymmMatrix k (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by
  by_cases hkN : k ≤ N
  · rw [elemSymmMatrix_of_le hkN, Matrix.charpoly_zero, Fintype.card_fin, coeff_X_pow]
    have hne : N - k ≠ N := by omega
    simp [hne]
  · exact elemSymmMatrix_of_gt (Nat.lt_of_not_ge hkN) 0

private lemma elemSymmMatrix_eq_esymm_eigenvalues {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (k : ℕ) :
    elemSymmMatrix k A = (Finset.univ.powersetCard k).sum fun t ↦ t.prod hA.eigenvalues := by
  set s : Multiset ℝ := Finset.univ.val.map hA.eigenvalues
  have hcard : Multiset.card s = N := by simp [s]
  rw [← Finset.esymm_map_val]
  by_cases hkN : k ≤ N
  · rw [elemSymmMatrix_of_le hkN]
    have hpoly : A.charpoly = (s.map fun t : ℝ ↦ X - C t).prod := by
      rw [hA.charpoly_eq]; simp [s, Finset.prod_eq_multiset_prod, Function.comp_def]
    rw [hpoly, Multiset.prod_X_sub_C_coeff s (by omega), hcard, Nat.sub_sub_self hkN, ← mul_assoc,
      ← mul_pow]
    simp [s]
  · rw [elemSymmMatrix_of_gt (Nat.lt_of_not_ge hkN),
      Multiset.esymm_of_card_lt (by omega : Multiset.card s < k)]

private lemma dotProduct_ofLp_self (x : EuclideanSpace ℝ (Fin N)) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- The $k$-th elementary symmetric invariant of the identity matrix $I_N$ is $\binom{N}{k}$. -/
@[simp]
theorem elemSymmMatrix_one_matrix (k : ℕ) :
    elemSymmMatrix k (1 : Matrix (Fin N) (Fin N) ℝ) = (Nat.choose N k : ℝ) := by
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ).IsHermitian := Matrix.isHermitian_one
  rw [elemSymmMatrix_eq_esymm_eigenvalues h1 k]
  have heig : ∀ i : Fin N, h1.eigenvalues i = 1 := fun i ↦ by
    have heq := h1.eigenvalues_eq i
    simp only [RCLike.re_to_real, star_trivial, Matrix.one_mulVec] at heq
    rw [heq, dotProduct_ofLp_self, h1.eigenvectorBasis.orthonormal.1 i, one_pow]
  simp [heig, Finset.card_powersetCard]

private lemma proj_unit_idem {v : Fin N → ℝ} (hv : v ⬝ᵥ v = 1) :
    (1 - Matrix.vecMulVec v v) * (1 - Matrix.vecMulVec v v) = 1 - Matrix.vecMulVec v v := by
  have hvv : Matrix.vecMulVec v v * Matrix.vecMulVec v v = Matrix.vecMulVec v v := by
    ext i l
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ m, v i * v m * (v m * v l)
        = v i * (v ⬝ᵥ v) * v l := by
            simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = v i * v l := by rw [hv, mul_one]
  simp only [sub_mul, mul_sub, one_mul, mul_one, hvv]; abel

/-- Elementary symmetric invariant $S_j(c (I - v v^\top)) = \binom{N - 1}{j} c^j$ for a unit
vector $v \in \mathbb{R}^N$ ($N \ge 1$) and $c > 0$. -/
theorem elemSymmMatrix_smul_proj_unit (hN : 1 ≤ N) {v : Fin N → ℝ} (hv : v ⬝ᵥ v = 1)
    {c : ℝ} (hc : 0 < c) {j : ℕ} :
    elemSymmMatrix j (c • (1 - Matrix.vecMulVec v v)) = (Nat.choose (N - 1) j : ℝ) * c ^ j := by
  set P : Matrix (Fin N) (Fin N) ℝ := 1 - Matrix.vecMulVec v v
  set A : Matrix (Fin N) (Fin N) ℝ := c • P
  have hP_herm : P.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    congr 1; ext i l; simp [Matrix.vecMulVec_apply, mul_comm]
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hP_herm]
  have hA_sq : A * A = c • A := by
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [proj_unit_idem hv]
  have heig_dich : ∀ i : Fin N, hA_herm.eigenvalues i = 0 ∨ hA_herm.eigenvalues i = c := fun i ↦ by
    have hmul := hA_herm.mulVec_eigenvectorBasis i
    have h1 : (A * A) *ᵥ (hA_herm.eigenvectorBasis i).ofLp =
        (hA_herm.eigenvalues i * hA_herm.eigenvalues i) • (hA_herm.eigenvectorBasis i).ofLp := by
      rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul, hmul, smul_smul]
    have h2 : (c • A) *ᵥ (hA_herm.eigenvectorBasis i).ofLp =
        (c * hA_herm.eigenvalues i) • (hA_herm.eigenvectorBasis i).ofLp := by
      rw [Matrix.smul_mulVec, hmul, smul_smul]
    rw [hA_sq] at h1
    have hne : (hA_herm.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
      have hnorm := hA_herm.eigenvectorBasis.orthonormal.1 i
      have : hA_herm.eigenvectorBasis i = 0 := by ext m; exact congr_fun h0 m
      simp [this] at hnorm
    have hsc := smul_left_injective ℝ hne (h1.symm.trans h2)
    rcases mul_eq_zero.mp (show hA_herm.eigenvalues i * (hA_herm.eigenvalues i - c) = 0 by linarith)
      with h0 | hsub
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp hsub)
  classical
  set S : Finset (Fin N) := Finset.univ.filter fun i ↦ hA_herm.eigenvalues i = c
  have htr_sum : ∑ i : Fin N, hA_herm.eigenvalues i = (S.card : ℝ) * c := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ hA_herm.eigenvalues i = c)]
    have h1 : ∑ i ∈ S, hA_herm.eigenvalues i = (S.card : ℝ) * c := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        nsmul_eq_mul]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬hA_herm.eigenvalues i = c),
        hA_herm.eigenvalues i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ (heig_dich i).resolve_right (Finset.mem_filter.mp hi).2
    rw [h1, h2, add_zero]
  have htr_mat : A.trace = ((N - 1 : ℕ) : ℝ) * c := by
    have htrP : P.trace = ((N - 1 : ℕ) : ℝ) := by
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
        show (Matrix.vecMulVec v v).trace = 1 by
          simpa [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct] using hv,
        Nat.cast_sub hN, Nat.cast_one]
    rw [Matrix.trace_smul, smul_eq_mul, htrP, mul_comm]
  have htr_eq : A.trace = ∑ i : Fin N, hA_herm.eigenvalues i := by
    simpa [RCLike.re_to_real] using hA_herm.trace_eq_sum_eigenvalues
  have hS_card : S.card = N - 1 :=
    Nat.cast_injective <| mul_right_cancel₀ hc.ne' <| htr_sum.symm.trans (htr_eq.symm.trans htr_mat)
  rw [elemSymmMatrix_eq_esymm_eigenvalues hA_herm j]
  have hzero : ∀ t ∈ Finset.univ.powersetCard j, t ∉ S.powersetCard j →
      t.prod hA_herm.eigenvalues = 0 := fun t ht htS ↦ by
    rw [Finset.mem_powersetCard] at ht htS
    have hnot : ¬t ⊆ S := fun hsub ↦ htS ⟨hsub, ht.2⟩
    rcases Finset.not_subset.mp hnot with ⟨i, hit, hiS⟩
    exact Finset.prod_eq_zero hit
      ((heig_dich i).resolve_right fun h ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
  have hsub_pow : S.powersetCard j ⊆ Finset.univ.powersetCard j :=
    Finset.powersetCard_mono (Finset.subset_univ S)
  rw [← Finset.sum_subset hsub_pow hzero]
  have hprod_S : ∀ t ∈ S.powersetCard j, t.prod hA_herm.eigenvalues = c ^ j := fun t ht ↦ by
    rcases Finset.mem_powersetCard.mp ht with ⟨htS, hcard⟩
    rw [Finset.prod_congr rfl fun i hi ↦ (Finset.mem_filter.mp (htS hi)).2, Finset.prod_const,
      hcard]
  rw [Finset.sum_congr rfl hprod_S, Finset.sum_const, Finset.card_powersetCard, hS_card,
    nsmul_eq_mul]

/-- Classical $k$-Hessian operator $F_k[u](x) = S_k(D^2 u(x))$ on $\mathbb{R}^N$. -/
def kHessianOp (k : ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  elemSymmMatrix k (euclidHessian u x)

/-- Definitional unfolding of `kHessianOp k u x` as $S_k(D^2 u(x))$. -/
theorem kHessianOp_def (k : ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    kHessianOp k u x = elemSymmMatrix k (euclidHessian u x) := (rfl)

/-- Adding a constant to a function leaves its classical $k$-Hessian operator unchanged. -/
@[simp]
theorem kHessianOp_add_const (k : ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    kHessianOp k (fun y ↦ u y + c) x = kHessianOp k u x := by
  simp [kHessianOp]

/-- For $k \ge 1$, the classical $k$-Hessian operator vanishes on every constant function. -/
@[simp]
theorem kHessianOp_const {k : ℕ} (hk : 1 ≤ k) (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    kHessianOp k (fun _ ↦ c) x = 0 := by
  simp [kHessianOp, hk]

/-- The degree-$0$ classical $k$-Hessian operator $F_0[u](x)$ is identically $1$. -/
@[simp]
theorem kHessianOp_zero_deg (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    kHessianOp 0 u x = 1 := by
  simp [kHessianOp]

/-- On $y \mapsto \frac{1}{2}\|y\|^2$, $F_k[u](x) = \binom{N}{k}$. -/
theorem kHessianOp_half_norm_sq (k : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    kHessianOp k (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x =
      (Nat.choose N k : ℝ) := by
  rw [kHessianOp_def, euclidHessian_half_norm_sq, elemSymmMatrix_one_matrix]

/-- Closed Gårding $k$-admissibility cone $\overline{\Gamma}_k$: symmetric matrices $A$ with
$S_j(A) \ge 0$ for all $1 \le j \le k$. -/
def IsKAdmissibleMatrix (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  A.IsHermitian ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 ≤ elemSymmMatrix j A

/-- Characterization of `IsKAdmissibleMatrix k A` by symmetry and nonnegativity of $S_j(A)$
for $1 \le j \le k$. -/
@[grind =]
theorem isKAdmissibleMatrix_iff (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    IsKAdmissibleMatrix k A ↔
      A.IsHermitian ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 ≤ elemSymmMatrix j A := Iff.rfl

/-- The zero matrix belongs to the closed Gårding cone $\overline{\Gamma}_k$. -/
theorem isKAdmissibleMatrix_zero_matrix (k : ℕ) :
    IsKAdmissibleMatrix k (0 : Matrix (Fin N) (Fin N) ℝ) :=
  ⟨Matrix.isHermitian_zero, fun _ hj _ ↦ by rw [elemSymmMatrix_zero_matrix hj]⟩

/-- The identity matrix $I_N$ belongs to the closed Gårding cone $\overline{\Gamma}_k$. -/
theorem isKAdmissibleMatrix_one_matrix (k : ℕ) :
    IsKAdmissibleMatrix k (1 : Matrix (Fin N) (Fin N) ℝ) :=
  ⟨Matrix.isHermitian_one, fun j _ _ ↦ by rw [elemSymmMatrix_one_matrix]; exact Nat.cast_nonneg _⟩

/-- For $k \ge 1$ and $N \ge 1$, the negative identity matrix $-I_N$ does not belong to the closed
Gårding cone $\overline{\Gamma}_k$. -/
theorem not_isKAdmissibleMatrix_neg_one {k : ℕ} (hk1 : 1 ≤ k) (hN : 1 ≤ N) :
    ¬ IsKAdmissibleMatrix k (-(1 : Matrix (Fin N) (Fin N) ℝ)) := by
  intro h
  have h1 := h.2 1 le_rfl hk1
  rw [elemSymmMatrix_one hN, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin] at h1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  linarith

/-- If $A$ is real symmetric and $v^\top A v \ge \varepsilon \|v\|^2$ with $\varepsilon > 0$ and
$k \le N$, then $S_k(A) > 0$. -/
theorem pos_elemSymmMatrix_of_ge_smul_one {k : ℕ} (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) {ε : ℝ} (hε : 0 < ε)
    (hge : ∀ v : Fin N → ℝ, ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) :
    0 < elemSymmMatrix k A := by
  have heig : ∀ i : Fin N, ε ≤ hA.eigenvalues i := fun i ↦ by
    have hval : hA.eigenvalues i = (hA.eigenvectorBasis i).ofLp ⬝ᵥ
        (A *ᵥ (hA.eigenvectorBasis i).ofLp) := by
      simpa [RCLike.re_to_real, star_trivial] using hA.eigenvalues_eq i
    have hle := hge (hA.eigenvectorBasis i).ofLp
    rw [dotProduct_ofLp_self, hA.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one, ← hval] at hle
    exact hle
  rw [elemSymmMatrix_eq_esymm_eigenvalues hA k]
  have hsum : (Nat.choose N k : ℝ) * ε ^ k ≤
      (Finset.univ.powersetCard k).sum fun t ↦ t.prod hA.eigenvalues := by
    have hterm : ∀ t ∈ Finset.univ.powersetCard k, ε ^ k ≤ t.prod hA.eigenvalues := fun t ht ↦ by
      rw [← (Finset.mem_powersetCard.mp ht).2, ← Finset.prod_const]
      gcongr with i _
      exact heig i
    calc (Nat.choose N k : ℝ) * ε ^ k
        = (Finset.univ.powersetCard k).sum fun _ ↦ ε ^ k := by
            simp [Finset.card_powersetCard]
      _ ≤ (Finset.univ.powersetCard k).sum fun t ↦ t.prod hA.eigenvalues :=
            Finset.sum_le_sum hterm
  exact lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hkN)) (pow_pos hε k)) hsum

/-- For $\varphi \in C^2(D)$ on an open set $D \subseteq \mathbb{R}^N$ and $x_0 \in D$, the
directional derivative along $t \mapsto x_0 + t \xi$ exists near $0$ and has second derivative
$\xi^\top D^2 \varphi(x_0) \xi$ at $t = 0$. -/
theorem second_deriv_line_eq_quadForm {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {D : Set (EuclideanSpace ℝ (Fin N))}
    (hDo : IsOpen D) (hx₀ : x₀ ∈ D) (hφ : ContDiffOn ℝ 2 φ D)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ ↦ φ (x₀ + s • ξ))
      (fderiv ℝ φ (x₀ + t • ξ) ξ) t) ∧
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (x₀ + t • ξ) ξ)
      (ξ.ofLp ⬝ᵥ (euclidHessian φ x₀ *ᵥ ξ.ofLp)) 0 := by
  have hφ_at : ContDiffAt ℝ 2 φ x₀ := hφ.contDiffAt (hDo.mem_nhds hx₀)
  have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x₀ + s • ξ) ξ t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const ξ).const_add x₀
  have hev_D : ∀ᶠ t in 𝓝 (0 : ℝ), x₀ + t • ξ ∈ D :=
    (show Continuous fun t : ℝ ↦ x₀ + t • ξ by fun_prop).continuousAt.eventually
      (by simpa using hDo.mem_nhds hx₀)
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ ↦ φ (x₀ + s • ξ))
      (fderiv ℝ φ (x₀ + t • ξ) ξ) t :=
    hev_D.mono fun t ht ↦
      ((hφ.contDiffAt (hDo.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
        t (hline_deriv t)
  have hdiff_fderiv : DifferentiableAt ℝ (fderiv ℝ φ) x₀ :=
    (hφ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2_raw : HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (x₀ + t • ξ) ξ)
      (fderiv ℝ (fun y ↦ fderiv ℝ φ y ξ) x₀ ξ) 0 := by
    have hcomp_at : DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y ξ) x₀ :=
      hdiff_fderiv.clm_apply (differentiableAt_const ξ)
    have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ φ y ξ)
        (fderiv ℝ (fun y ↦ fderiv ℝ φ y ξ) x₀) (x₀ + (0 : ℝ) • ξ) := by
      simpa only [zero_smul, add_zero] using hcomp_at.hasFDerivAt
    exact hcomp.comp_hasDerivAt 0 (hline_deriv 0)
  have hexpand : ξ = ∑ j : Fin N, ξ.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  have hfun_eq : (fun y ↦ fderiv ℝ φ y ξ) =
      fun y ↦ ∑ j : Fin N, ξ.ofLp j • fderiv ℝ φ y (EuclideanSpace.single j 1) := by
    ext y; conv_lhs => rw [hexpand]; simp only [map_sum, map_smul]
  have hderiv_sum : fderiv ℝ (fun y ↦ fderiv ℝ φ y ξ) x₀ =
      ∑ j : Fin N, ξ.ofLp j •
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x₀ := by
    rw [hfun_eq]
    exact (HasFDerivAt.fun_sum fun j _ ↦
      ((hdiff_fderiv.clm_apply
        (differentiableAt_const (EuclideanSpace.single j 1))).hasFDerivAt).const_smul
          (ξ.ofLp j)).fderiv
  have hquad : fderiv ℝ (fun y ↦ fderiv ℝ φ y ξ) x₀ ξ =
      ξ.ofLp ⬝ᵥ (euclidHessian φ x₀ *ᵥ ξ.ofLp) := by
    rw [hderiv_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hinner : ∀ j : Fin N,
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x₀ ξ =
          ∑ i : Fin N, ξ.ofLp i * euclidHessian φ x₀ i j := fun j ↦ by
      conv_lhs => rw [hexpand]
      simp only [map_sum, map_smul, smul_eq_mul]
      rfl
    simp_rw [hinner, Finset.mul_sum, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact ⟨h1, hquad ▸ h2_raw⟩

end ClassicalKHessian

end TauCeti.PDE

end
