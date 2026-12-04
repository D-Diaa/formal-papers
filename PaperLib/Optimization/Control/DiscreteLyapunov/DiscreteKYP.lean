/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.DiscreteLyapunov.DiscreteTransferFDI

import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.SemidefiniteCone
import PaperLib.Optimization.Control.Controllability.Gramian
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.MulVec

/-!
# Discrete-Time Kalman–Yakubovich–Popov Lemma and Output-to-Output Gain SDP Equivalence

This module develops the controllable non-strict discrete-time Kalman–Yakubovich–Popov (KYP) lemma
via finite-dimensional conic Slater semidefinite programming duality, the strict discrete-time KYP
lemma without controllability via input-channel augmentation, and the exact frequency-domain and
KYP SDP characterizations of discrete-time $\ell_2$ output-to-output gain. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Matrix.exists_isSymm_dtKypBlock_of_dtKypFdi`: controllable non-strict discrete-time KYP lemma
  producing a symmetric storage matrix `P` with `-dtKypBlock A B P Q ⪰ 0` from `DtKypFdi A B Q`.
* `Matrix.exists_isSymm_posDef_neg_dtKypBlock_of_strictDtKypFdi`: strict discrete-time KYP lemma
  without controllability producing symmetric `P` with `-dtKypBlock A B P Q ≻ 0` under a strict
  unit-circle FDI margin `DtKypFdi A B (Q + δ • 1)` (`δ > 0`).
* `Matrix.dtUnitPrimalOutputGain_le_of_dtOogFdi`, `Matrix.dtOogFdi_iff_dtUnitPrimalOutputGain_le`:
  frequency-domain sufficiency and exact equivalence between `DtOogFdi A B C₁ D₁ C₂ D₂ γ` and
  `Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ ≤ ENNReal.ofReal γ` under Schur stability.
* `Matrix.dtUnitPrimalOutputGain_lt_top_of_isDtZeroFreeOnUnitCircle`: finiteness of discrete-time
  output-to-output gain when `(A, B, C₂, D₂)` has no unit-circle invariant zeros.
* `Matrix.exists_isSymm_dtOogKyp_of_dtUnitPrimalOutputGain_le`,
  `Matrix.exists_isSymm_posDef_neg_dtOogKyp_of_dtUnitPrimalOutputGain_lt_zeroFree`,
  `Matrix.dtUnitPrimalOutputGain_eq_sInf_dtOogKyp`: controllable non-strict and zero-free strict
  output-to-output gain KYP feasibility theorems and exact SDP infimum characterization.

## References

* J. C. Willems, *Dissipative dynamical systems part II: Linear systems with quadratic supply
  rates*, Arch. Ration. Mech. Anal. **45** (1972), 352–393, `doi:10.1007/bf00276494`.
* S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM Studies in Applied Mathematics **15**, SIAM, Philadelphia, PA, 1994,
  `doi:10.1137/1.9781611970777`.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, Cambridge,
  2004, `doi:10.1017/cbo9780511804441`, `ISBN 978-0-521-83378-3`.
* D. A. Bini, B. Iannazzo, and B. Meini, *Numerical Solution of Algebraic Riccati Equations*,
  SIAM, Philadelphia, PA, 2011, `doi:10.1137/1.9781611972092`.
* A. Rantzer, *On the Kalman–Yakubovich–Popov Lemma for Positive Systems*, IEEE Trans. Automat.
  Control **61** (2016), no. 5, 1346–1349, `doi:10.1109/tac.2015.2465571`.

## Tags

Kalman-Yakubovich-Popov lemma, discrete-time control, Schur stability, frequency-domain inequality,
output-to-output gain, semidefinite programming, conic duality
-/

public section

open Filter
open scoped ENNReal Topology Matrix InnerProductSpace MatrixOrder

namespace Matrix

private lemma map_mul_ofReal {p q r : Type*} [Fintype q]
    (A : Matrix p q ℝ) (B : Matrix q r ℝ) :
    (A * B).map Complex.ofRealHom = A.map Complex.ofRealHom * B.map Complex.ofRealHom := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_add_smul_one_ofReal {k : Type*} [DecidableEq k] (M : Matrix k k ℝ) (c : ℝ) :
    (M + c • (1 : Matrix k k ℝ)).map Complex.ofRealHom =
      M.map Complex.ofRealHom + (c : ℂ) • (1 : Matrix k k ℂ) := by
  ext a b; by_cases hab : a = b <;> simp [hab]

private lemma map_sub_smul_one_ofReal {k : Type*} [DecidableEq k] (M : Matrix k k ℝ) (c : ℝ) :
    (M - c • (1 : Matrix k k ℝ)).map Complex.ofRealHom =
      M.map Complex.ofRealHom - (c : ℂ) • (1 : Matrix k k ℂ) := by
  ext a b; by_cases hab : a = b <;> simp [hab]

private lemma re_star_dot_self {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i : ι, Complex.normSq (w i) := by
  simp only [dotProduct, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

private lemma exists_orthogonal_mul_eq {n k : Type*} [Fintype k] [DecidableEq k]
    {Y F : Matrix n k ℝ} (hgram : Y * Yᵀ = F * Fᵀ) :
    ∃ V : Matrix k k ℝ, Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧ Y * V = F := by
  let v : n → EuclideanSpace ℝ k := fun i ↦ WithLp.toLp 2 (Y i)
  let w : n → EuclideanSpace ℝ k := fun i ↦ WithLp.toLp 2 (F i)
  obtain ⟨e, he⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq (𝕜 := ℝ) (v := v) (w := w)
    fun i j ↦ by
      simpa [v, w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply, mul_comm]
        using congrFun (congrFun hgram i) j
  let eb : k → EuclideanSpace ℝ k := fun a ↦ WithLp.toLp 2 (Pi.single a (1 : ℝ))
  let V : Matrix k k ℝ := Matrix.of fun l a ↦ (e.symm (eb a)).ofLp l
  have hVtV : Vᵀ * V = 1 := Matrix.ext fun a b ↦ by
    have h1 : (Vᵀ * V) a b = ⟪e.symm (eb b), e.symm (eb a)⟫_ℝ := by
      simp only [V, Matrix.mul_apply, transpose_apply, of_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [h1, e.symm.inner_map_map]
    simp [eb, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply,
      Matrix.one_apply, eq_comm]
  have hYV : Y * V = F := Matrix.ext fun i a ↦ by
    have h1 : (Y * V) i a = ⟪e.symm (eb a), v i⟫_ℝ := by
      simp only [V, v, Matrix.mul_apply, of_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct]
    rw [h1, ← e.inner_map_map (e.symm (eb a)) (v i), e.apply_symm_apply, he i]
    simp [eb, w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]
  exact ⟨V, hVtV, mul_eq_one_comm.mp hVtV, hYV⟩

private lemma exists_unitary_diag_of_mul_transpose_eq_one {k : Type*} [Fintype k] [DecidableEq k]
    {V : Matrix k k ℝ} (hVVt : V * Vᵀ = 1) :
    ∃ (W : Matrix k k ℂ) (d : k → ℂ),
      W ∈ unitaryGroup k ℂ ∧ V.map Complex.ofRealHom = W * diagonal d * star W ∧
        ∀ j : k, ‖d j‖ = 1 := by
  let Vℂ : Matrix k k ℂ := V.map Complex.ofRealHom
  have hVℂ_mem : Vℂ ∈ unitaryGroup k ℂ := by
    rw [mem_unitaryGroup_iff, show star Vℂ = Vᵀ.map Complex.ofRealHom by ext i j; simp [Vℂ],
      ← map_mul_ofReal, hVVt]
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  obtain ⟨W, hW, d, hV_diag⟩ :=
    (isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star Vℂ).mp <| by
      rw [isStarNormal_iff, commute_iff_eq, mem_unitaryGroup_iff.mp hVℂ_mem,
        mem_unitaryGroup_iff'.mp hVℂ_mem]
  have hW_left : star W * W = 1 := mem_unitaryGroup_iff'.mp hW
  refine ⟨W, d, hW, hV_diag, fun j ↦ ?_⟩
  have hdiag_one : star (diagonal d) * diagonal d = 1 := by
    have h1 : star Vℂ * Vℂ = W * (star (diagonal d) * diagonal d) * star W := by
      rw [hV_diag]; simp only [star_mul, star_star, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star W) W, hW_left, Matrix.one_mul]
    calc star (diagonal d) * diagonal d
        = star W * (star Vℂ * Vℂ) * W := by
          rw [h1]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (star W) W, hW_left, Matrix.one_mul, Matrix.mul_one]
      _ = 1 := by rw [mem_unitaryGroup_iff'.mp hVℂ_mem, Matrix.mul_one, hW_left]
  have hns : Complex.normSq (d j) = 1 := by
    have hre := congrArg Complex.re (show star (d j) * d j = 1 by
      simpa [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal] using
        congrFun (congrFun hdiag_one j) j)
    rwa [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at hre
  rw [Complex.normSq_eq_norm_sq] at hns
  nlinarith [norm_nonneg (d j)]

section ControllableKYP

variable {n m : Type*} [Fintype n] [Fintype m]

private lemma isSymm_kypPrimal (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (X : SymmFrobenius (n ⊕ m)) :
    (fromCols A B * X.toMatrix * (fromCols A B)ᵀ - X.toMatrix.toBlocks₁₁).IsSymm :=
  IsSymm.sub (by rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      X.transpose_toMatrix, Matrix.mul_assoc])
    (by ext i j; exact X.toMatrix_apply_comm (Sum.inl j) (Sum.inl i))

private noncomputable def kypPrimalCLM (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    SymmFrobenius (n ⊕ m) →L[ℝ] SymmFrobenius n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ SymmFrobenius.ofIsSymm _ (isSymm_kypPrimal A B X)
      map_add' := fun X Y ↦ SymmFrobenius.toMatrix_injective <| Matrix.ext fun i j ↦ by
        simp [toBlocks₁₁, Matrix.mul_add, Matrix.add_mul]; ring
      map_smul' := fun r X ↦ SymmFrobenius.toMatrix_injective <| Matrix.ext fun i j ↦ by
        simp [toBlocks₁₁, Matrix.mul_smul, Matrix.smul_mul]; ring }

private lemma kypPrimalCLM_adjoint (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : SymmFrobenius n) :
    (kypPrimalCLM A B).adjoint P = SymmFrobenius.ofIsSymm (dtKypBlock A B P.toMatrix 0)
        (isSymm_dtKypBlock A B P.isSymm_toMatrix Matrix.isSymm_zero) := by
  refine ext_inner_left ℝ fun X ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, SymmFrobenius.inner_eq_trace_mul,
    SymmFrobenius.inner_eq_trace_mul]
  change ((fromCols A B * X.toMatrix * (fromCols A B)ᵀ - X.toMatrix.toBlocks₁₁) * P.toMatrix).trace
    = (X.toMatrix * dtKypBlock A B P.toMatrix 0).trace
  rw [Matrix.sub_mul, Matrix.trace_sub, dtKypBlock_def, add_zero, Matrix.mul_sub, Matrix.trace_sub]
  congr 1
  · rw [Matrix.mul_assoc (fromCols A B * X.toMatrix), Matrix.trace_mul_comm,
      ← Matrix.mul_assoc _ (fromCols A B), Matrix.trace_mul_comm]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, toBlocks₁₁]
    rfl

private lemma posSemidef_steinSeries_transpose_sub_gramian [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (B : Matrix n m ℝ) (N : ℕ) :
    (steinSeries Aᵀ (B * Bᵀ) - controllabilityGramian A B N).PosSemidef := by
  have hterm : ∀ k : ℕ, ((Aᵀ)ᵀ ^ k) * (B * Bᵀ) * (Aᵀ ^ k) = (A ^ k * B) * (A ^ k * B)ᵀ :=
    fun k ↦ by rw [transpose_transpose, transpose_mul, transpose_pow]; simp only [Matrix.mul_assoc]
  have hlim : Tendsto
      (fun M : ℕ ↦ (∑ k ∈ Finset.range (M + N), ((Aᵀ)ᵀ ^ k) * (B * Bᵀ) * (Aᵀ ^ k)) -
        controllabilityGramian A B N)
      atTop (𝓝 (steinSeries Aᵀ (B * Bᵀ) - controllabilityGramian A B N)) :=
    ((hA.transpose.hasSum_steinSeries (B * Bᵀ)).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat N)).sub tendsto_const_nhds
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hlim (Eventually.of_forall fun M ↦ ?_)
  rw [Nat.add_comm, Finset.sum_range_add, controllabilityGramian_def,
    Finset.sum_congr rfl fun k _ ↦ hterm k, add_sub_cancel_left]
  exact posSemidef_sum (Finset.range M) fun j _ ↦ by
    rw [hterm (N + j)]; exact posSemidef_self_mul_conjTranspose _

private lemma kypPrimal_hasPrimalSlater [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    {B : Matrix n m ℝ} (hc : IsControllable A B) :
    (ProperCone.psdCone (n ⊕ m)).HasPrimalSlater (kypPrimalCLM A B) 0 := by
  classical
  -- Step 1: Build the positive definite controllability Stein matrix W solving W - A W Aᵀ = B Bᵀ.
  let W : Matrix n n ℝ := steinSeries Aᵀ (B * Bᵀ)
  have hW_symm : W.IsSymm := hA.transpose.isSymm_steinSeries
    (by rw [IsSymm, transpose_mul, transpose_transpose])
  have hW_eq : W - A * W * Aᵀ = B * Bᵀ := by
    simpa [W, steinLinearMap_apply] using hA.transpose.steinLinearMap_steinSeries (B * Bᵀ)
  have hW_pd : W.PosDef :=
    posDef_of_posDef_of_posSemidef_sub (isControllable_iff_posDef_controllabilityGramian_card.mp hc)
      (posSemidef_steinSeries_transpose_sub_gramian hA B (Fintype.card n))
  -- Step 2: Show X₀ = diag(W, I_m) is positive definite (hence in interior psdCone) and feasible.
  let X₀ : SymmFrobenius (n ⊕ m) := SymmFrobenius.ofIsSymm (fromBlocks W 0 0 1)
    (by simp [IsSymm, fromBlocks_transpose, hW_symm.eq])
  have hX_pd : X₀.toMatrix.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos X₀.isHermitian_toMatrix fun v hv ↦ ?_
    have hv_eq : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (i | j) <;> rfl
    have hquad : v ⬝ᵥ (X₀.toMatrix *ᵥ v) =
        (v ∘ Sum.inl) ⬝ᵥ (W *ᵥ (v ∘ Sum.inl)) + (v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr) := by
      conv_lhs => rw [hv_eq]
      change Sum.elim _ _ ⬝ᵥ (fromBlocks W 0 0 (1 : Matrix m m ℝ) *ᵥ Sum.elim _ _) = _
      rw [fromBlocks_mulVec]; simp [dotProduct_block]
    rw [star_trivial, hquad]
    by_cases hx : v ∘ Sum.inl = 0
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp fun hu0 ↦ hv <| by
        ext (i | j) <;> [exact congrFun hx i; exact congrFun hu0 j]
      rw [hx, mulVec_zero, dotProduct_zero, zero_add]
      exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
        ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
    · linarith [show 0 < (v ∘ Sum.inl) ⬝ᵥ (W *ᵥ (v ∘ Sum.inl)) by
          simpa [star_trivial] using hW_pd.dotProduct_mulVec_pos hx,
        show (0 : ℝ) ≤ (v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr) from
          Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _]
  refine ⟨X₀, ProperCone.mem_interior_psdCone_iff.mpr hX_pd, SymmFrobenius.toMatrix_injective ?_⟩
  change fromCols A B * fromBlocks W 0 0 (1 : Matrix m m ℝ) * (fromCols A B)ᵀ -
    (fromBlocks W 0 0 (1 : Matrix m m ℝ)).toBlocks₁₁ = 0
  have hblk : (fromBlocks W 0 0 (1 : Matrix m m ℝ)).toBlocks₁₁ = W := rfl
  rw [transpose_fromCols, fromCols_mul_fromBlocks, fromCols_mul_fromRows, hblk]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]; rw [← hW_eq]; abel

private lemma trace_mul_nonpos_of_primalFeasible [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) {B : Matrix n m ℝ}
    {Q : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hfdi : DtKypFdi A B Q) {X : SymmFrobenius (n ⊕ m)}
    (hX : X ∈ (ProperCone.psdCone (n ⊕ m)).primalFeasible (kypPrimalCLM A B) 0) :
    (Q * X.toMatrix).trace ≤ 0 := by
  classical
  -- Step 1: Factor X = R * Rᵀ via symmetric square root and obtain orthogonal V.
  have hXeq : fromCols A B * X.toMatrix * (fromCols A B)ᵀ = X.toMatrix.toBlocks₁₁ :=
    sub_eq_zero.mp (congrArg SymmFrobenius.toMatrix hX.2)
  let R : Matrix (n ⊕ m) (n ⊕ m) ℝ := CFC.sqrt X.toMatrix
  have hRR : R * Rᵀ = X.toMatrix := hX.1.sqrt_mul_transpose_sqrt
  let Y : Matrix n (n ⊕ m) ℝ := R.toRows₁
  let U : Matrix m (n ⊕ m) ℝ := R.toRows₂
  have hR_rows : R = fromRows Y U := (fromRows_toRows R).symm
  have hgram : Y * Yᵀ = (A * Y + B * U) * (A * Y + B * U)ᵀ := by
    rw [show Y * Yᵀ = X.toMatrix.toBlocks₁₁ by
      rw [← hRR, hR_rows, transpose_fromRows, fromRows_mul_fromCols]; rfl, ← hXeq, ← hRR,
      ← Matrix.mul_assoc, Matrix.mul_assoc (fromCols A B * R), ← transpose_mul, hR_rows,
      fromCols_mul_fromRows]
  obtain ⟨V, _, hVVt, hYV⟩ := exists_orthogonal_mul_eq hgram
  -- Step 2: Diagonalize V over ℂ via unitary W and unit-circle eigenvalues d.
  obtain ⟨W, d, hW, hV_diag, hd_norm⟩ := exists_unitary_diag_of_mul_transpose_eq_one hVVt
  have hW_left : star W * W = 1 := mem_unitaryGroup_iff'.mp hW
  have hW_right : W * star W = 1 := mem_unitaryGroup_iff.mp hW
  -- Step 3: Rotate columns by W and apply DtKypFdi columnwise.
  let Aℂ := A.map Complex.ofRealHom
  let Bℂ := B.map Complex.ofRealHom
  let Qℂ := Q.map Complex.ofRealHom
  let Rℂ := R.map Complex.ofRealHom
  let Y' := Y.map Complex.ofRealHom * W
  let U' := U.map Complex.ofRealHom * W
  let R' := Rℂ * W
  have hY'_eq : Y' * diagonal d = Aℂ * Y' + Bℂ * U' := by
    have hYVℂ : Y.map Complex.ofRealHom * V.map Complex.ofRealHom =
        Aℂ * Y.map Complex.ofRealHom + Bℂ * U.map Complex.ofRealHom := by
      rw [← map_mul_ofReal, hYV]; ext i j; simp [Aℂ, Bℂ, Matrix.mul_apply]
    calc Y' * diagonal d = Y.map Complex.ofRealHom * (W * diagonal d * (star W * W)) := by
            rw [hW_left, Matrix.mul_one]; simp only [Y', Matrix.mul_assoc]
      _ = (Y.map Complex.ofRealHom * V.map Complex.ofRealHom) * W := by
            rw [hV_diag]; simp only [Matrix.mul_assoc]
      _ = Aℂ * Y' + Bℂ * U' := by rw [hYVℂ, Matrix.add_mul]; simp only [Y', U', Matrix.mul_assoc]
  have hR'_col : ∀ j : n ⊕ m, (fun a ↦ R' a j) = Sum.elim (fun i ↦ Y' i j) (fun k ↦ U' k j) :=
    fun j ↦ by ext (i | k) <;> simp [R', Rℂ, Y', U', Y, U, Matrix.mul_apply, toRows₁, toRows₂]
  have htr : (Q * X.toMatrix).trace = ∑ j : n ⊕ m,
      (star (Sum.elim (fun i ↦ Y' i j) (fun k ↦ U' k j)) ⬝ᵥ
        (Qℂ *ᵥ Sum.elim (fun i ↦ Y' i j) (fun k ↦ U' k j))).re := by
    have htrℂ : ((Q * X.toMatrix).trace : ℂ) = (R'ᴴ * Qℂ * R').trace := by
      have hXℂ : X.toMatrix.map Complex.ofRealHom = Rℂ * Rℂᴴ := by
        rw [show Rℂᴴ = Rᵀ.map Complex.ofRealHom by ext i j; simp [Rℂ], ← map_mul_ofReal, hRR]
      calc ((Q * X.toMatrix).trace : ℂ) = (Qℂ * (Rℂ * Rℂᴴ)).trace := by
              rw [show ((Q * X.toMatrix).trace : ℂ) = ((Q * X.toMatrix).map Complex.ofRealHom).trace
                by simp only [Matrix.trace, Matrix.diag_apply, map_apply,
                  Complex.ofRealHom_eq_coe, Complex.ofReal_sum], map_mul_ofReal, hXℂ]
        _ = (Rℂᴴ * (Qℂ * Rℂ * (W * Wᴴ))).trace := by
            rw [show W * Wᴴ = 1 from hW_right, Matrix.mul_one, ← Matrix.mul_assoc,
              Matrix.trace_mul_comm]
        _ = (R'ᴴ * Qℂ * R').trace := by
            rw [show Rℂᴴ * (Qℂ * Rℂ * (W * Wᴴ)) = (Rℂᴴ * Qℂ * Rℂ * W) * Wᴴ by
              simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
            simp only [R', conjTranspose_mul, Matrix.mul_assoc]
    have hre := congrArg Complex.re htrℂ; rw [Complex.ofReal_re] at hre
    rw [hre, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg Complex.re ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    simp only [← hR'_col j, dotProduct, Matrix.mulVec, Pi.star_apply, conjTranspose_apply,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htr]; refine Finset.sum_nonpos fun j _ ↦ ?_
  have hξ_eq : (fun i ↦ Y' i j) = (d j • (1 : Matrix n n ℂ) - Aℂ)⁻¹ *ᵥ (Bℂ *ᵥ fun k ↦ U' k j) := by
    have hcol : (d j • (1 : Matrix n n ℂ) - Aℂ) *ᵥ (fun i ↦ Y' i j) = Bℂ *ᵥ (fun k ↦ U' k j) := by
      rw [sub_mulVec, smul_mulVec, one_mulVec]; ext i
      have hij := congrFun (congrFun hY'_eq i) j
      rw [show (Y' * diagonal d) i j = Y' i j * d j by simp [Matrix.mul_apply, diagonal_apply]]
        at hij
      simp only [Matrix.add_apply, Matrix.mul_apply] at hij
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      rw [mul_comm (d j), hij]; ring
    rw [← hcol, mulVec_mulVec, nonsing_inv_mul _ (dtTransfer_isUnit_sub_of_isSchurStable hA
      (hd_norm j)), one_mulVec]
  simpa only [← hξ_eq, Aℂ, Bℂ, Qℂ] using hfdi (d j) (hd_norm j) (fun k ↦ U' k j)

/-- **Controllable non-strict discrete-time KYP lemma**: if `A` is Schur stable, `(A, B)` is
controllable, `Q` is symmetric, and `DtKypFdi A B Q` holds, then there exists a symmetric matrix
`P` satisfying `(-dtKypBlock A B P Q).PosSemidef`. -/
theorem exists_isSymm_dtKypBlock_of_dtKypFdi [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) {B : Matrix n m ℝ} (hc : IsControllable A B)
    {Q : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hQ : Q.IsSymm) (hfdi : DtKypFdi A B Q) :
    ∃ P : Matrix n n ℝ, P.IsSymm ∧ (-dtKypBlock A B P Q).PosSemidef := by
  let Qsym : SymmFrobenius (n ⊕ m) := SymmFrobenius.ofIsSymm (-Q) hQ.neg
  obtain ⟨P, hPopt, -⟩ :=
    (kypPrimal_hasPrimalSlater hA hc).exists_isDualOptimal_of_bot_lt_primalOptVal
      ((EReal.bot_lt_coe 0).trans_le <| ProperCone.le_primalOptVal_iff.mpr fun X hX ↦
        EReal.coe_le_coe_iff.mpr <| by
          rw [SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm, Matrix.neg_mul,
            Matrix.trace_neg, neg_nonneg]; exact trace_mul_nonpos_of_primalFeasible hA hfdi hX)
  have hdual : Qsym - (kypPrimalCLM A B).adjoint P ∈ ProperCone.psdCone (n ⊕ m) := by
    simpa [ProperCone.innerDual_psdCone] using hPopt.1
  rw [kypPrimalCLM_adjoint, ProperCone.mem_psdCone_iff] at hdual
  refine ⟨P.toMatrix, P.isSymm_toMatrix, (show (Qsym - SymmFrobenius.ofIsSymm
      (dtKypBlock A B P.toMatrix 0) (isSymm_dtKypBlock A B P.isSymm_toMatrix
      Matrix.isSymm_zero)).toMatrix = -dtKypBlock A B P.toMatrix Q by
        simp only [map_sub, SymmFrobenius.toMatrix_ofIsSymm, Qsym, dtKypBlock_def, add_zero]
        abel) ▸ hdual⟩

end ControllableKYP

section StrictKYP

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private lemma sum_normSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    0 ≤ ∑ i : ι, Complex.normSq (v i) := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

private lemma complex_mulVec_normSq_le {q k : Type*} [Fintype q] [Fintype k]
    (M : Matrix q k ℂ) (v : k → ℂ) :
    ∑ i : q, Complex.normSq ((M *ᵥ v) i) ≤
      (∑ i : q, ∑ j : k, Complex.normSq (M i j)) * (∑ j : k, Complex.normSq (v j)) := by
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq, Matrix.mulVec, dotProduct]
  have htri : ‖∑ j : k, M i j * v j‖ ≤ ∑ j : k, ‖M i j‖ * ‖v j‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ le_of_eq (norm_mul _ _))
  simpa only [← Complex.normSq_eq_norm_sq] using (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖M i j‖) (fun j ↦ ‖v j‖))

private lemma exists_sphere_mulVec_bound {q k : Type*} [Fintype q] [Fintype k]
    {F : ℂ → Matrix q k ℂ} (hF : ContinuousOn F (Metric.sphere 0 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖z‖ = 1 → ∀ v : k → ℂ,
      ∑ i : q, Complex.normSq ((F z *ᵥ v) i) ≤ M * ∑ j : k, Complex.normSq (v j) := by
  let g : Matrix q k ℂ → ℝ := fun X ↦ ∑ i : q, ∑ j : k, Complex.normSq (X i j)
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn ⟨1, by simp⟩
    ((by fun_prop : Continuous g).comp_continuousOn hF)
  exact ⟨g (F z₀), Finset.sum_nonneg fun _ _ ↦ sum_normSq_nonneg _, fun z hz v ↦
    (complex_mulVec_normSq_le (F z) v).trans
      (mul_le_mul_of_nonneg_right (hz₀ (by simpa using hz)) (sum_normSq_nonneg v))⟩

private lemma re_star_dotProduct_le_amgm {k : Type*} [Fintype k] {α : ℝ} (hα : 0 < α)
    (a b : k → ℂ) :
    2 * (star a ⬝ᵥ b).re ≤ α * (∑ i : k, Complex.normSq (b i)) +
      α⁻¹ * (∑ i : k, Complex.normSq (a i)) := by
  have h1 : (star a ⬝ᵥ b).re ≤ ∑ i : k, ‖a i‖ * ‖b i‖ := by
    rw [dotProduct, Complex.re_sum]
    exact Finset.sum_le_sum fun i _ ↦ ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
      (by rw [norm_mul, Pi.star_apply, norm_star])
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left h1 zero_le_two).trans ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmul : α * α⁻¹ = 1 := mul_inv_cancel₀ hα.ne'
  have hsq : 0 ≤ α * (α * ‖b i‖ ^ 2 + α⁻¹ * ‖a i‖ ^ 2 - 2 * (‖a i‖ * ‖b i‖)) := by
    rw [show α * (α * ‖b i‖ ^ 2 + α⁻¹ * ‖a i‖ ^ 2 - 2 * (‖a i‖ * ‖b i‖)) =
      (α * ‖b i‖ - ‖a i‖) ^ 2 by linear_combination ‖a i‖ ^ 2 * hmul]; exact sq_nonneg _
  simp only [Complex.normSq_eq_norm_sq]; linarith [nonneg_of_mul_nonneg_right hsq hα]

private lemma dotProduct_reindex_eq {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (e : α ≃ β) (M : Matrix α α R) (u v : β → R) :
    u ⬝ᵥ (reindex e e M *ᵥ v) = (u ∘ e) ⬝ᵥ (M *ᵥ (v ∘ e)) := by
  simp only [dotProduct, Matrix.mulVec, reindex_apply, submatrix_apply]
  rw [← e.sum_comp]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← e.sum_comp]
  simp only [e.symm_apply_apply, Function.comp_apply]

/-- **Strict discrete-time KYP lemma without controllability**: if `A` is Schur stable, `Q` is
symmetric, and `DtKypFdi A B (Q + δ • 1)` holds for some `δ > 0`, then there exists a symmetric
matrix `P` such that `(-dtKypBlock A B P Q).PosDef`. -/
theorem exists_isSymm_posDef_neg_dtKypBlock_of_strictDtKypFdi [DecidableEq m] {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (B : Matrix n m ℝ) {Q : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hQ : Q.IsSymm) (hstrict : ∃ δ : ℝ, 0 < δ ∧ DtKypFdi A B (Q + δ • 1)) :
    ∃ P : Matrix n n ℝ, P.IsSymm ∧ (-dtKypBlock A B P Q).PosDef := by
  -- Step 1: Choose AM-GM and resolvent-bound parameters and form controllable Baug = [ε I_n, B].
  obtain ⟨δ, hδ, hfdi_strict⟩ := hstrict
  let Q₁ := Q + (δ / 2) • 1
  let Q₁ℂ := Q₁.map Complex.ofRealHom
  have hQ₁_symm : Q₁.IsSymm := hQ.add (Matrix.isSymm_one.smul (δ / 2))
  let CQ : ℝ := ∑ i : n ⊕ m, ∑ j : n ⊕ m, Complex.normSq (Q₁ℂ i j)
  have hCQ : 0 ≤ CQ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  obtain ⟨MR, hMR, hMR_bound⟩ := exists_sphere_mulVec_bound (continuousOn_resolvent_sphere hA)
  let α := (δ / 2) / (CQ + 1)
  have hα : 0 < α := div_pos (half_pos hδ) (by linarith)
  let Ctot := α⁻¹ + (CQ + 1) / 2
  have hCtot : 0 ≤ Ctot := by positivity
  let ε := 1 / (MR * Ctot + 1)
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hε_bound : Ctot * MR * ε ^ 2 ≤ 1 := by
    have h1 : MR * Ctot * ε ≤ 1 := by
      rw [show MR * Ctot * ε = (MR * Ctot) / (MR * Ctot + 1) by dsimp [ε]; ring]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    nlinarith [sq_nonneg ε, mul_nonneg hCtot hMR]
  let Baug : Matrix n (n ⊕ m) ℝ := fromCols (ε • (1 : Matrix n n ℝ)) B
  have hc_aug : IsControllable A Baug := by
    rw [isControllable_iff, Submodule.eq_top_iff']; intro y
    have hy : Baug *ᵥ Sum.elim (ε⁻¹ • y) (0 : m → ℝ) = y := by
      rw [fromCols_mulVec_sumElim, smul_mulVec, one_mulVec, smul_smul, mul_inv_cancel₀ hε_pos.ne',
        one_smul, mulVec_zero, add_zero]
    exact hy ▸ mulVec_mem_reachableSubmodule A Baug _
  -- Step 2: Reindex Qaug = diag(Q₁, -I_n) and establish its quadratic form decomposition.
  let e : (n ⊕ m) ⊕ n ≃ n ⊕ (n ⊕ m) :=
    { toFun := Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) (Sum.inr ∘ Sum.inl)
      invFun := Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))
      left_inv := fun s ↦ by rcases s with (i | j) | k <;> rfl
      right_inv := fun s ↦ by rcases s with i | (k | j) <;> rfl }
  let Qaug := reindex e e (fromBlocks Q₁ 0 0 (-1 : Matrix n n ℝ))
  have hQaug_symm : Qaug.IsSymm := by
    have hblk : (fromBlocks Q₁ 0 0 (-1 : Matrix n n ℝ)).IsSymm := by
      simp [IsSymm, fromBlocks_transpose, hQ₁_symm.eq]
    ext a b; simpa [Qaug] using hblk.apply (e.symm a) (e.symm b)
  have hQaug_quad : ∀ (x v : n → ℂ) (u : m → ℂ),
      (star (Sum.elim x (Sum.elim v u)) ⬝ᵥ
        (Qaug.map Complex.ofRealHom *ᵥ Sum.elim x (Sum.elim v u))).re =
      (star (Sum.elim x u) ⬝ᵥ (Q₁ℂ *ᵥ Sum.elim x u)).re - ∑ i : n, Complex.normSq (v i) := by
    intro x v u
    have hmap : Qaug.map Complex.ofRealHom = reindex e e (fromBlocks Q₁ℂ 0 0 (-1 : Matrix n n ℂ)) :=
      Matrix.ext fun a b ↦ by
        simp only [map_apply, Qaug, reindex_apply, submatrix_apply]
        generalize e.symm a = sa; generalize e.symm b = sb
        rcases sa with (i | j) | k <;> rcases sb with (i' | j') | k' <;>
          (try by_cases h : k = k') <;> simp [Q₁ℂ, *]
    rw [hmap, dotProduct_reindex_eq,
      show star (Sum.elim x (Sum.elim v u)) ∘ e = Sum.elim (star (Sum.elim x u)) (star v) by
        ext ((i | j) | k) <;> rfl,
      show Sum.elim x (Sum.elim v u) ∘ e = Sum.elim (Sum.elim x u) v by ext ((i | j) | k) <;> rfl,
      fromBlocks_mulVec]
    simp [neg_mulVec, one_mulVec, dotProduct_block, re_star_dot_self, sub_eq_add_neg]
  -- Step 3: Prove DtKypFdi A Baug Qaug by splitting ξ = ξ₀ + Δξ and applying AM-GM.
  have hfdi_aug : DtKypFdi A Baug Qaug := by
    intro z hz vu
    let v : n → ℂ := vu ∘ Sum.inl
    let u : m → ℂ := vu ∘ Sum.inr
    have hvu : vu = Sum.elim v u := by ext (i | j) <;> rfl
    let Rz : Matrix n n ℂ := (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹
    let ξ₀ := Rz *ᵥ (B.map Complex.ofRealHom *ᵥ u)
    let Δξ := Rz *ᵥ ((ε : ℂ) • v)
    have hξ_aug : Rz *ᵥ (Baug.map Complex.ofRealHom *ᵥ vu) = ξ₀ + Δξ := by
      have hBaug_map : Baug.map Complex.ofRealHom =
          fromCols ((ε : ℂ) • (1 : Matrix n n ℂ)) (B.map Complex.ofRealHom) := by
        ext i (a | b) <;> (try by_cases hia : i = a) <;> simp [Baug, *]
      rw [hvu, hBaug_map, fromCols_mulVec_sumElim, smul_mulVec, one_mulVec, mulVec_add, add_comm]
    dsimp only
    rw [show (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ *ᵥ
      (Baug.map Complex.ofRealHom *ᵥ vu) = ξ₀ + Δξ from hξ_aug, hvu, hQaug_quad]
    let w₀ : n ⊕ m → ℂ := Sum.elim ξ₀ u
    let δw : n ⊕ m → ℂ := Sum.elim Δξ 0
    have hcross : (star w₀ ⬝ᵥ (Q₁ℂ *ᵥ δw)).re = (star δw ⬝ᵥ (Q₁ℂ *ᵥ w₀)).re := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [show (star (w₀ b) * (Q₁ℂ b a * δw a)).re =
          (star (star (w₀ b) * (Q₁ℂ b a * δw a))).re by rw [RCLike.star_def, Complex.conj_re],
        show Q₁ℂ b a = Q₁ℂ a b by simp [Q₁ℂ, hQ₁_symm.apply a b]]
      simp only [star_mul, Q₁ℂ, map_apply, Complex.ofRealHom_eq_coe,
        RCLike.star_def, Complex.conj_ofReal, Complex.conj_conj]; congr 1; ring
    have hexp : (star (w₀ + δw) ⬝ᵥ (Q₁ℂ *ᵥ (w₀ + δw))).re = (star w₀ ⬝ᵥ (Q₁ℂ *ᵥ w₀)).re +
        2 * (star δw ⬝ᵥ (Q₁ℂ *ᵥ w₀)).re + (star δw ⬝ᵥ (Q₁ℂ *ᵥ δw)).re := by
      rw [star_add, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, Complex.add_re,
        Complex.add_re, Complex.add_re, hcross]; ring
    have hmain : (star w₀ ⬝ᵥ (Q₁ℂ *ᵥ w₀)).re ≤ -(δ / 2) * ∑ i : n ⊕ m, Complex.normSq (w₀ i) := by
      have hs := hfdi_strict z hz u; dsimp only at hs
      rw [show Q + δ • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) = Q₁ + (δ / 2) • 1 by
          dsimp [Q₁]; rw [add_assoc, ← add_smul, add_halves],
        map_add_smul_one_ofReal, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
        dotProduct_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul] at hs
      change (star w₀ ⬝ᵥ (Q₁ℂ *ᵥ w₀)).re + (δ / 2) * (star w₀ ⬝ᵥ w₀).re ≤ 0 at hs
      rw [re_star_dot_self] at hs; linarith
    have hcr_le : 2 * (star δw ⬝ᵥ (Q₁ℂ *ᵥ w₀)).re ≤
        (δ / 2) * (∑ i : n ⊕ m, Complex.normSq (w₀ i)) +
          α⁻¹ * (∑ i : n ⊕ m, Complex.normSq (δw i)) := by
      have hαCQ : α * CQ ≤ δ / 2 := by
        have : α * (CQ + 1) = δ / 2 := div_mul_cancel₀ _ (by linarith); nlinarith
      nlinarith [re_star_dotProduct_le_amgm hα δw (Q₁ℂ *ᵥ w₀),
        mul_le_mul_of_nonneg_left (complex_mulVec_normSq_le Q₁ℂ w₀) hα.le,
        mul_le_mul_of_nonneg_right hαCQ (sum_normSq_nonneg w₀)]
    have hsq_le : (star δw ⬝ᵥ (Q₁ℂ *ᵥ δw)).re ≤
        ((CQ + 1) / 2) * (∑ i : n ⊕ m, Complex.normSq (δw i)) := by
      linarith [re_star_dotProduct_le_amgm zero_lt_one δw (Q₁ℂ *ᵥ δw),
        complex_mulVec_normSq_le Q₁ℂ δw, inv_one (G := ℝ)]
    have hδw_le : ∑ i : n ⊕ m, Complex.normSq (δw i) ≤
        MR * ε ^ 2 * (∑ i : n, Complex.normSq (v i)) := by
      rw [show ∑ i : n ⊕ m, Complex.normSq (δw i) = ∑ i : n, Complex.normSq (Δξ i) by
        simp [δw, Fintype.sum_sum_type]]
      have h1 := hMR_bound z hz ((ε : ℂ) • v)
      rw [show ∑ j : n, Complex.normSq (((ε : ℂ) • v) j) = ε ^ 2 * ∑ j : n, Complex.normSq (v j) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          simp [Complex.normSq_ofReal, sq]] at h1
      linarith
    rw [show Sum.elim (ξ₀ + Δξ) u = w₀ + δw by ext (i | j) <;> simp [w₀, δw], hexp]
    have hlin1 := mul_le_mul_of_nonneg_left hδw_le hCtot
    have hlin2 := mul_le_mul_of_nonneg_right hε_bound (sum_normSq_nonneg v)
    dsimp only [Ctot] at hlin1 hlin2; nlinarith
  -- Step 4: Apply controllable KYP to (A, Baug, Qaug), set v = 0, and add (δ / 2) • 1.
  obtain ⟨P, hPsymm, hPpsd⟩ := exists_isSymm_dtKypBlock_of_dtKypFdi hA hc_aug hQaug_symm hfdi_aug
  refine ⟨P, hPsymm, ?_⟩
  have hQ₁_psd : (-dtKypBlock A B P Q₁).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (isSymm_dtKypBlock A B hPsymm hQ₁_symm).neg) fun z ↦ ?_
    let x := z ∘ Sum.inl
    let u := z ∘ Sum.inr
    have hz_eq : z = Sum.elim x u := by ext (i | j) <;> rfl
    have h0 := hPpsd.dotProduct_mulVec_nonneg (Sum.elim x (Sum.elim 0 u))
    rw [star_trivial, neg_mulVec, dotProduct_neg, dotProduct_dtKypBlock_mulVec,
      show Baug *ᵥ Sum.elim (0 : n → ℝ) u = B *ᵥ u by simp [Baug],
      dotProduct_reindex_eq, show Sum.elim x (Sum.elim (0 : n → ℝ) u) ∘ e =
        Sum.elim (Sum.elim x u) 0 by ext ((i | j) | k) <;> rfl, fromBlocks_mulVec,
      dotProduct_block] at h0
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero,
      mulVec_zero, dotProduct_zero] at h0
    rwa [hz_eq, star_trivial, neg_mulVec, dotProduct_neg, dotProduct_dtKypBlock_mulVec]
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_dtKypBlock A B hPsymm hQ).neg) fun z hz ↦ ?_
  rw [show -dtKypBlock A B P Q = -dtKypBlock A B P Q₁ + (δ / 2) • 1 by
      simp only [dtKypBlock_def, Q₁]; abel,
    add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, star_trivial]
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hz
  have hz_pos : 0 < z ⬝ᵥ z :=
    Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨a, Finset.mem_univ a, mul_self_pos.mpr ha⟩
  have h1 := hQ₁_psd.dotProduct_mulVec_nonneg z; rw [star_trivial] at h1; nlinarith [half_pos hδ]

end StrictKYP

section OogKYP

variable {n m p₁ p₂ : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private lemma dtTruncatedL2EnergySq_le_toReal {q : Type*} [Fintype q] {y : ℕ → q → ℝ}
    (hfin : Dynamics.dtL2EnergySq y ≠ ⊤) (M : ℕ) :
    Dynamics.dtTruncatedL2EnergySq y M ≤ (Dynamics.dtL2EnergySq y).toReal := by
  have := ENNReal.toReal_mono hfin (Dynamics.ofReal_dtTruncatedL2EnergySq_le_dtL2EnergySq y M)
  rwa [ENNReal.toReal_ofReal (Dynamics.dtTruncatedL2EnergySq_nonneg y M)] at this

private lemma dtL2EnergySq_eventually_zero_of_dtOogFdi [Fintype p₁] [Fintype p₂]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n m ℝ)
    (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ) (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hfdi : DtOogFdi A B C₁ D₁ C₂ D₂ γ)
    {T : ℕ} (uT : ℕ → m → ℝ) (huT : ∀ k ≥ T, uT k = 0) :
    Dynamics.dtL2EnergySq (Dynamics.dtForcedOutput A B C₁ D₁ 0 uT) ≤
      ENNReal.ofReal γ * Dynamics.dtL2EnergySq (Dynamics.dtForcedOutput A B C₂ D₂ 0 uT) := by
  classical
  -- Step 1: Bound the total state-and-control energy along the finitely supported input uT.
  let y₁ := Dynamics.dtForcedOutput A B C₁ D₁ 0 uT
  let y₂ := Dynamics.dtForcedOutput A B C₂ D₂ 0 uT
  let x := controlTrajectory A B 0 uT
  have hfin2 := dtL2EnergySq_lt_top_of_eventually_zero hA B C₂ D₂ huT
  have hfin_x' : Dynamics.dtL2EnergySq x < ⊤ := by
    rw [show x = Dynamics.dtForcedOutput A B (1 : Matrix n n ℝ) 0 0 uT from
      funext fun k ↦ by simp [Dynamics.dtForcedOutput_apply, x]]
    exact dtL2EnergySq_lt_top_of_eventually_zero hA B (1 : Matrix n n ℝ) 0 huT
  let S : ℝ := (Dynamics.dtL2EnergySq x).toReal + Dynamics.dtTruncatedL2EnergySq uT T
  have hS : 0 ≤ S := add_nonneg ENNReal.toReal_nonneg (Dynamics.dtTruncatedL2EnergySq_nonneg uT T)
  have hbound_xu : ∀ M : ℕ,
      Dynamics.dtTruncatedL2EnergySq x M + Dynamics.dtTruncatedL2EnergySq uT M ≤ S := fun M ↦ by
    have huM : Dynamics.dtTruncatedL2EnergySq uT M ≤ Dynamics.dtTruncatedL2EnergySq uT T := by
      rcases le_or_gt M T with hMT | hTM
      · exact Dynamics.dtTruncatedL2EnergySq_mono uT hMT
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hTM
        rw [Nat.add_assoc, Dynamics.dtTruncatedL2EnergySq_def, Finset.sum_range_add,
          show ∑ j ∈ Finset.range (k + 1), uT (T + j) ⬝ᵥ uT (T + j) = 0 from
            Finset.sum_eq_zero fun j _ ↦ by
              rw [huT (T + j) (Nat.le_add_right T j), dotProduct_zero], add_zero]; rfl
    linarith [dtTruncatedL2EnergySq_le_toReal hfin_x'.ne M]
  -- Step 2: Perturb Q_oog(γ) by -η I to apply strict KYP and telescope as η → 0⁺.
  rw [← ENNReal.ofReal_toReal hfin2.ne, ← ENNReal.ofReal_mul hγ,
    Dynamics.dtL2EnergySq_le_ofReal_iff _ (mul_nonneg hγ ENNReal.toReal_nonneg)]
  intro N; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ := ε / (S + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  let Qη := dtOogSupply C₁ D₁ C₂ D₂ γ - η • 1
  have hstrict : DtKypFdi A B (Qη + (η / 2) • 1) := fun z hz u ↦ by
    dsimp only
    set w := Sum.elim ((z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ *ᵥ
      (B.map Complex.ofRealHom *ᵥ u)) u
    rw [show Qη + (η / 2) • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) =
        dtOogSupply C₁ D₁ C₂ D₂ γ - (η / 2) • 1 by
          dsimp [Qη]; rw [sub_add, ← sub_smul, sub_half],
      map_sub_smul_one_ofReal, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, re_star_dot_self]
    nlinarith [(dtKypFdi_oog_iff_dtOogFdi A B C₁ D₁ C₂ D₂ γ).mpr hfdi z hz u,
      sum_normSq_nonneg w, half_pos hη]
  obtain ⟨P, _, hPpd⟩ := exists_isSymm_posDef_neg_dtKypBlock_of_strictDtKypFdi hA B
    ((isSymm_dtOogSupply C₁ D₁ C₂ D₂ γ).sub (Matrix.isSymm_one.smul η))
    ⟨η / 2, half_pos hη, hstrict⟩
  have htele : ∀ M : ℕ, Dynamics.dtTruncatedL2EnergySq y₁ M ≤
      γ * Dynamics.dtTruncatedL2EnergySq y₂ M - x M ⬝ᵥ (P *ᵥ x M) +
        η * (Dynamics.dtTruncatedL2EnergySq x M + Dynamics.dtTruncatedL2EnergySq uT M) := fun M ↦ by
    induction M with
    | zero => simp [x]
    | succ M ih =>
      simp only [Dynamics.dtTruncatedL2EnergySq_succ]
      have hstep := hPpd.posSemidef.dotProduct_mulVec_nonneg (Sum.elim (x M) (uT M))
      rw [star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg,
        dotProduct_dtKypBlock_mulVec] at hstep
      rw [show Sum.elim (x M) (uT M) ⬝ᵥ (Qη *ᵥ Sum.elim (x M) (uT M)) =
          y₁ M ⬝ᵥ y₁ M - γ * (y₂ M ⬝ᵥ y₂ M) - η * (x M ⬝ᵥ x M + uT M ⬝ᵥ uT M) by
        rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
          dotProduct_dtOogSupply_mulVec, dotProduct_block]
        simp [y₁, y₂, Dynamics.dtForcedOutput_apply, x]] at hstep
      change _ ≤ _ - (A *ᵥ x M + B *ᵥ uT M) ⬝ᵥ (P *ᵥ (A *ᵥ x M + B *ᵥ uT M)) + _; linarith
  have hxP : Tendsto (fun M : ℕ ↦ x M ⬝ᵥ (P *ᵥ x M)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((by fun_prop : Continuous fun v : n → ℝ ↦
      v ⬝ᵥ (P *ᵥ v)).tendsto 0).comp
        (Dynamics.dtVanishingStateSubmodule_of_eventually_zero hA B huT)
  have hηS : η * S < ε := by
    have : η * (S + 1) = ε := div_mul_cancel₀ _ (by linarith); nlinarith
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hxP) (ε - η * S) (by linarith)
  let M := max N M₀
  have hM_dist := hM₀ M (le_max_right N M₀); rw [Real.dist_eq, sub_zero, abs_lt] at hM_dist
  nlinarith [Dynamics.dtTruncatedL2EnergySq_mono y₁ (le_max_left N M₀), htele M,
    mul_le_mul_of_nonneg_left (dtTruncatedL2EnergySq_le_toReal hfin2.ne M) hγ,
    mul_le_mul_of_nonneg_left (hbound_xu M) hη.le]

omit [DecidableEq n] in
private lemma dtTruncatedL2EnergySq_cutoff_eq {q : Type*} [Fintype q]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ) (D : Matrix q m ℝ)
    (u : ℕ → m → ℝ) {N T : ℕ} (hNT : N ≤ T) :
    Dynamics.dtTruncatedL2EnergySq (Dynamics.dtForcedOutput A B C D 0 u) N =
      Dynamics.dtTruncatedL2EnergySq
        (Dynamics.dtForcedOutput A B C D 0 fun k ↦ if k < T then u k else 0) N :=
  Finset.sum_congr rfl fun _ hk ↦ by
    rw [Dynamics.dtForcedOutput_congr_control fun _ ht ↦ (ite_eq_left_iff.mpr fun hnot ↦
      (hnot (lt_of_le_of_lt ht (lt_of_lt_of_le (Finset.mem_range.mp hk) hNT))).elim).symm]

/-- **Frequency-domain sufficiency for discrete-time output-to-output gain**: if `A` is Schur
stable, `0 ≤ γ`, and `DtOogFdi A B C₁ D₁ C₂ D₂ γ` holds, then
`Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ ≤ ENNReal.ofReal γ`. -/
theorem dtUnitPrimalOutputGain_le_of_dtOogFdi [Fintype p₁] [Fintype p₂]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n m ℝ)
    (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ) (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hfdi : DtOogFdi A B C₁ D₁ C₂ D₂ γ) :
    Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ ≤ ENNReal.ofReal γ := by
  refine Dynamics.dtUnitPrimalOutputGain_le_of_forall hγ fun u hu hfin2 ↦ ?_
  -- Step 1: Control the autonomous output tail and use x[T] → 0 for u ∈ dtVanishingStateSubmodule.
  obtain ⟨Ctail, hCtail, hCt⟩ := hA.exists_tsum_pow_mulVec_dot_le C₂
  have hx_tendsto : Tendsto (fun T : ℕ ↦ controlTrajectory A B 0 u T ⬝ᵥ controlTrajectory A B 0 u T)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((by fun_prop : Continuous fun v : n → ℝ ↦
      v ⬝ᵥ v).tendsto 0).comp (Dynamics.mem_dtVanishingStateSubmodule_iff.mp hu)
  rw [← ENNReal.ofReal_toReal hfin2.ne, ← ENNReal.ofReal_mul hγ,
    Dynamics.dtL2EnergySq_le_ofReal_iff _ (mul_nonneg hγ ENNReal.toReal_nonneg)]
  intro N
  let L := γ * (Dynamics.dtL2EnergySq (Dynamics.dtForcedOutput A B C₂ D₂ 0 u)).toReal
  have hrhs : Tendsto (fun T ↦ L + γ * Ctail *
      (controlTrajectory A B 0 u T ⬝ᵥ controlTrajectory A B 0 u T)) atTop (𝓝 L) := by
    simpa using (tendsto_const_nhds (x := L)).add (hx_tendsto.const_mul (γ * Ctail))
  refine ge_of_tendsto hrhs (eventually_atTop.mpr ⟨N, fun T hNT ↦ ?_⟩)
  -- Step 2: Apply the eventually-zero gain bound to the horizon-T cutoff uT and pass T → ∞.
  let uT : ℕ → m → ℝ := fun k ↦ if k < T then u k else 0
  have huT0 : ∀ k ≥ T, uT k = 0 := fun k hk ↦ by simp [uT, hk]
  have hxT : controlTrajectory A B 0 uT T = controlTrajectory A B 0 u T :=
    controlTrajectory_congr fun k hk ↦ by simp [uT, hk]
  have h1 : ENNReal.ofReal
        (Dynamics.dtTruncatedL2EnergySq (Dynamics.dtForcedOutput A B C₁ D₁ 0 u) N) ≤
      ENNReal.ofReal (γ * (Dynamics.dtTruncatedL2EnergySq
        (Dynamics.dtForcedOutput A B C₂ D₂ 0 uT) T +
        Ctail * (controlTrajectory A B 0 u T ⬝ᵥ controlTrajectory A B 0 u T))) := by
    rw [ENNReal.ofReal_mul hγ, dtTruncatedL2EnergySq_cutoff_eq A B C₁ D₁ u hNT]
    exact (Dynamics.ofReal_dtTruncatedL2EnergySq_le_dtL2EnergySq _ N).trans <|
      (dtL2EnergySq_eventually_zero_of_dtOogFdi hA B C₁ D₁ C₂ D₂ hγ hfdi uT huT0).trans <|
        mul_le_mul_right ((dtL2EnergySq_le_ofReal_add_tail hA B C₂ D₂ huT0).trans
          (ENNReal.ofReal_le_ofReal (add_le_add_right (hxT ▸ hCt _) _))) _
  have h1' : Dynamics.dtTruncatedL2EnergySq (Dynamics.dtForcedOutput A B C₁ D₁ 0 u) N ≤
      γ * (Dynamics.dtTruncatedL2EnergySq (Dynamics.dtForcedOutput A B C₂ D₂ 0 u) T +
        Ctail * (controlTrajectory A B 0 u T ⬝ᵥ controlTrajectory A B 0 u T)) := by
    rw [dtTruncatedL2EnergySq_cutoff_eq A B C₂ D₂ u le_rfl]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hγ (add_nonneg
      (Dynamics.dtTruncatedL2EnergySq_nonneg _ T)
      (mul_nonneg hCtail (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))))).mp h1
  nlinarith [mul_le_mul_of_nonneg_left (dtTruncatedL2EnergySq_le_toReal hfin2.ne T) hγ]

/-- **Exact FDI characterization of discrete-time output-to-output gain** under
`A.IsSchurStable`. -/
theorem dtOogFdi_iff_dtUnitPrimalOutputGain_le [Fintype p₁] [Fintype p₂]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n m ℝ)
    (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ) (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    DtOogFdi A B C₁ D₁ C₂ D₂ γ ↔
      Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ ≤ ENNReal.ofReal γ :=
  ⟨dtUnitPrimalOutputGain_le_of_dtOogFdi hA B C₁ D₁ C₂ D₂ hγ,
    dtOogFdi_of_dtUnitPrimalOutputGain_le hA B C₁ D₁ C₂ D₂ hγ⟩

private lemma exists_pos_lower_bound_of_isDtZeroFreeOnUnitCircle [Fintype p₂]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n m ℝ)
    (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ) (hzero : IsDtZeroFreeOnUnitCircle A B C₂ D₂) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ z : ℂ, ‖z‖ = 1 → ∀ u : m → ℂ,
      c₂ * ∑ k : m, Complex.normSq (u k) ≤
        ∑ j : p₂, Complex.normSq ((dtTransfer A B C₂ D₂ z *ᵥ u) j) := by
  classical
  rcases isEmpty_or_nonempty m with hm | hm
  · exact ⟨1, zero_lt_one, fun _ _ _ ↦ by simp [sum_normSq_nonneg]⟩
  · let f := fun p : ℂ × (m → ℂ) ↦ ∑ j : p₂, Complex.normSq ((dtTransfer A B C₂ D₂ p.1 *ᵥ p.2) j)
    have hf : ContinuousOn f (Metric.sphere (0 : ℂ) 1 ×ˢ Metric.sphere (0 : m → ℂ) 1) :=
      ((by fun_prop : Continuous fun q : Matrix p₂ m ℂ × (m → ℂ) ↦
        ∑ j : p₂, Complex.normSq (∑ k : m, q.1 j k * q.2 k)).comp_continuousOn
        ((continuousOn_dtTransfer_sphere hA B C₂ D₂).prodMap
          (continuousOn_id (s := Metric.sphere (0 : m → ℂ) 1)))).congr fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ congrArg Complex.normSq rfl
    have hu₁ : (fun _ : m ↦ (1 : ℂ)) ∈ Metric.sphere (0 : m → ℂ) 1 := by
      simp [Pi.norm_def, Finset.sup_const Finset.univ_nonempty]
    obtain ⟨⟨z₀, u₀⟩, ⟨hz₀, hu₀⟩, hmin⟩ := ((isCompact_sphere 0 1).prod
      (isCompact_sphere 0 1)).exists_isMinOn ⟨(1, fun _ ↦ 1), ⟨by simp, hu₁⟩⟩ hf
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
      have hn : ‖u₀‖ = 1 := by simpa using hu₀
      rw [h0, norm_zero] at hn; norm_num at hn
    have hc₀_pos : 0 < f (z₀, u₀) := by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp fun h0 ↦ hu₀_ne (hzero z₀ (by simpa using hz₀) u₀ h0)
      exact Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
        ⟨j₀, Finset.mem_univ j₀, Complex.normSq_pos.mpr hj₀⟩
    have hcard_pos : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨f (z₀, u₀) / (Fintype.card m : ℝ), div_pos hc₀_pos hcard_pos, fun z hz u ↦ ?_⟩
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hle : f (z₀, u₀) ≤ f (z, ((‖u‖⁻¹ : ℝ) : ℂ) • u) := hmin ⟨by simpa using hz, by
        simp [norm_smul, inv_mul_cancel₀ hn.ne']⟩
      rw [show f (z, ((‖u‖⁻¹ : ℝ) : ℂ) • u) = (‖u‖ ^ 2)⁻¹ * ∑ j : p₂,
          Complex.normSq ((dtTransfer A B C₂ D₂ z *ᵥ u) j) by
        simp only [f, mulVec_smul, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
          Complex.normSq_ofReal, ← Finset.mul_sum, ← sq, inv_pow]] at hle
      have hmul : f (z₀, u₀) * ‖u‖ ^ 2 ≤
          ∑ j : p₂, Complex.normSq ((dtTransfer A B C₂ D₂ z *ᵥ u) j) := by
        simpa [mul_comm ((‖u‖ ^ 2)⁻¹), mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hn.ne')] using
          mul_le_mul_of_nonneg_right hle (sq_nonneg ‖u‖)
      have hsum_le : ∑ k : m, Complex.normSq (u k) ≤ (Fintype.card m : ℝ) * ‖u‖ ^ 2 := by
        simpa [Complex.normSq_eq_norm_sq] using (Finset.sum_le_sum fun (k : m) _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u k) 2).trans_eq (by simp)
      have h1 := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hc₀_pos.le hcard_pos.le)
      rw [← mul_assoc, div_mul_cancel₀ _ hcard_pos.ne'] at h1; exact h1.trans hmul

/-- **Finiteness of discrete-time output-to-output gain under unit-circle zero-freeness**: if `A`
is Schur stable and `(A, B, C₂, D₂)` is zero-free on the unit circle, then
`Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ < ⊤`. -/
theorem dtUnitPrimalOutputGain_lt_top_of_isDtZeroFreeOnUnitCircle [Fintype p₁] [Fintype p₂]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n m ℝ)
    (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ) (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ)
    (hzero : IsDtZeroFreeOnUnitCircle A B C₂ D₂) :
    Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ < ⊤ := by
  obtain ⟨c₂, hc₂, hlow⟩ := exists_pos_lower_bound_of_isDtZeroFreeOnUnitCircle hA B C₂ D₂ hzero
  obtain ⟨c₁, hc₁, hup⟩ := exists_sphere_mulVec_bound (continuousOn_dtTransfer_sphere hA B C₁ D₁)
  refine (dtUnitPrimalOutputGain_le_of_dtOogFdi hA B C₁ D₁ C₂ D₂ (div_nonneg hc₁ hc₂.le)
    fun z hz u ↦ ?_).trans_lt ENNReal.ofReal_lt_top
  have h1 := mul_le_mul_of_nonneg_left (hlow z hz u) (div_nonneg hc₁ hc₂.le)
  rw [← mul_assoc, div_mul_cancel₀ c₁ hc₂.ne'] at h1; exact (hup z hz u).trans h1

/-- **Controllable exact OOG KYP theorem**: if `A` is Schur stable, `(A, B)` is controllable, and
`Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ ≤ ENNReal.ofReal γ` for `0 ≤ γ`, then there
exists symmetric `P` with `(-dtOogKypMatrix A B C₁ D₁ C₂ D₂ γ P).PosSemidef`. -/
theorem exists_isSymm_dtOogKyp_of_dtUnitPrimalOutputGain_le [Fintype p₁] [Fintype p₂]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) {B : Matrix n m ℝ} (hc : IsControllable A B)
    (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ) (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hle : Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ ≤ ENNReal.ofReal γ) :
    ∃ P : Matrix n n ℝ, P.IsSymm ∧ (-dtOogKypMatrix A B C₁ D₁ C₂ D₂ γ P).PosSemidef :=
  exists_isSymm_dtKypBlock_of_dtKypFdi hA hc (isSymm_dtOogSupply C₁ D₁ C₂ D₂ γ)
    ((dtKypFdi_oog_iff_dtOogFdi A B C₁ D₁ C₂ D₂ γ).mpr
      (dtOogFdi_of_dtUnitPrimalOutputGain_le hA B C₁ D₁ C₂ D₂ hγ hle))

/-- **Strict OOG KYP theorem without controllability**: if `A` is Schur stable, `(A, B, C₂, D₂)`
is zero-free on the unit circle, and `Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ <
ENNReal.ofReal γ`, then there exists symmetric `P` with
`(-dtOogKypMatrix A B C₁ D₁ C₂ D₂ γ P).PosDef`. -/
theorem exists_isSymm_posDef_neg_dtOogKyp_of_dtUnitPrimalOutputGain_lt_zeroFree
    [Fintype p₁] [Fintype p₂] {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n m ℝ)
    (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ) (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ)
    (hzero : IsDtZeroFreeOnUnitCircle A B C₂ D₂) {γ : ℝ}
    (hlt : Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ < ENNReal.ofReal γ) :
    ∃ P : Matrix n n ℝ, P.IsSymm ∧ (-dtOogKypMatrix A B C₁ D₁ C₂ D₂ γ P).PosDef := by
  classical
  -- Step 1: Extract the finite optimal gain γ₀ < γ and the unit-circle FDI at level γ₀.
  have hfin : Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ < ⊤ := hlt.trans ENNReal.ofReal_lt_top
  let γ₀ : ℝ := (Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂).toReal
  have hγ₀_lt : γ₀ < γ := by
    have hpos : 0 < γ := by
      by_contra h0; push Not at h0; rw [ENNReal.ofReal_of_nonpos h0] at hlt; exact not_lt_bot hlt
    have := (ENNReal.toReal_lt_toReal hfin.ne ENNReal.ofReal_ne_top).mpr hlt
    rwa [ENNReal.toReal_ofReal hpos.le] at this
  have hfdi₀ : DtOogFdi A B C₁ D₁ C₂ D₂ γ₀ :=
    dtOogFdi_of_dtUnitPrimalOutputGain_le hA B C₁ D₁ C₂ D₂ ENNReal.toReal_nonneg
      (le_of_eq (ENNReal.ofReal_toReal hfin.ne).symm)
  -- Step 2: Convert the gap (γ - γ₀) c₂ ‖u‖² into a full state-and-input margin δ (‖ξ‖² + ‖u‖²).
  obtain ⟨c₂, hc₂, hlow⟩ := exists_pos_lower_bound_of_isDtZeroFreeOnUnitCircle hA B C₂ D₂ hzero
  obtain ⟨Kξ, hKξ, hKξ_bound⟩ := exists_sphere_mulVec_bound
    ((by fun_prop : Continuous fun X : Matrix n n ℂ ↦ X * B.map Complex.ofRealHom).comp_continuousOn
      (continuousOn_resolvent_sphere hA))
  let δ : ℝ := (γ - γ₀) * c₂ / (Kξ + 1)
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hγ₀_lt) hc₂) (by linarith)
  refine exists_isSymm_posDef_neg_dtKypBlock_of_strictDtKypFdi hA B
    (isSymm_dtOogSupply C₁ D₁ C₂ D₂ γ) ⟨δ, hδ, fun z hz u ↦ ?_⟩
  dsimp only
  set ξ := (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ *ᵥ (B.map Complex.ofRealHom *ᵥ u)
  rw [map_add_smul_one_ofReal, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, re_star_dotProduct_dtOogSupply_eq,
    re_star_dot_self, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hδK : δ * (Kξ + 1) * ∑ k : m, Complex.normSq (u k) =
      (γ - γ₀) * c₂ * ∑ k : m, Complex.normSq (u k) := by rw [div_mul_cancel₀ _ (by linarith)]
  linarith [hfdi₀ z hz u, mul_le_mul_of_nonneg_left (hlow z hz u) (sub_pos.mpr hγ₀_lt).le,
    mul_le_mul_of_nonneg_left (show ∑ i : n, Complex.normSq (ξ i) ≤
      Kξ * ∑ k : m, Complex.normSq (u k) by
        simpa only [ξ, mulVec_mulVec, Function.comp_apply] using hKξ_bound z hz u) hδ.le]

/-- **Exact KYP SDP infimum characterization of discrete-time output-to-output gain** without
controllability under Schur stability and unit-circle zero-freeness of `(A, B, C₂, D₂)`. -/
theorem dtUnitPrimalOutputGain_eq_sInf_dtOogKyp [Fintype p₁] [Fintype p₂]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n m ℝ)
    (C₁ : Matrix p₁ n ℝ) (D₁ : Matrix p₁ m ℝ) (C₂ : Matrix p₂ n ℝ) (D₂ : Matrix p₂ m ℝ)
    (hzero : IsDtZeroFreeOnUnitCircle A B C₂ D₂) :
    Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂ =
      ENNReal.ofReal (sInf {γ : ℝ | 0 ≤ γ ∧
        ∃ P : Matrix n n ℝ, P.IsSymm ∧ (-dtOogKypMatrix A B C₁ D₁ C₂ D₂ γ P).PosSemidef}) := by
  let S : Set ℝ := {γ : ℝ | 0 ≤ γ ∧
    ∃ P : Matrix n n ℝ, P.IsSymm ∧ (-dtOogKypMatrix A B C₁ D₁ C₂ D₂ γ P).PosSemidef}
  have hfin := dtUnitPrimalOutputGain_lt_top_of_isDtZeroFreeOnUnitCircle hA B C₁ D₁ C₂ D₂ hzero
  let γ₀ : ℝ := (Dynamics.dtUnitPrimalOutputGain A B C₁ D₁ C₂ D₂).toReal
  have hγ₀_mem : ∀ ε : ℝ, 0 < ε → γ₀ + ε ∈ S := fun ε hε ↦ by
    have hnn : 0 ≤ γ₀ := ENNReal.toReal_nonneg
    obtain ⟨P, hPs, hPpd⟩ :=
      exists_isSymm_posDef_neg_dtOogKyp_of_dtUnitPrimalOutputGain_lt_zeroFree (γ := γ₀ + ε)
        hA B C₁ D₁ C₂ D₂ hzero (by rw [← ENNReal.ofReal_toReal hfin.ne]; exact
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    exact ⟨by linarith, P, hPs, hPpd.posSemidef⟩
  have hS_lb : ∀ γ ∈ S, γ₀ ≤ γ := fun γ ⟨hγ, P, _, hP⟩ ↦ by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (dtUnitPrimalOutputGain_le_of_dtOogKypMatrix hγ hP)
    rwa [ENNReal.toReal_ofReal hγ] at this
  rw [le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨γ₀, hS_lb⟩ (hγ₀_mem ε hε))
    (le_csInf ⟨γ₀ + 1, hγ₀_mem 1 zero_lt_one⟩ hS_lb), ENNReal.ofReal_toReal hfin.ne]

end OogKYP
end Matrix
