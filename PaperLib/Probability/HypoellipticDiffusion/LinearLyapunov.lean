module

public import PaperLib.Probability.HypoellipticDiffusion.FokkerPlanckEntropy

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Linear-Bulk Controllability, Polynomial Lyapunov Functions, and Maximum Principle

This module develops linear-algebraic controllability from parabolic hypoellipticity, all-order
polynomial Lyapunov functions built from a positive-definite symmetric solution of the Lyapunov
matrix equation, and the positive maximum principle for the unscaled generator of a hypoelliptic
linear-bulk boundary-driven Langevin diffusion.

## Main declarations

- `ProbabilityTheory.BoundaryLangevinDiffusion.controllable_subspace_eq_top`: parabolic
  hypoellipticity at the origin implies that the smallest subspace containing $e_{i_-}, e_{i_+}$
  and invariant under $A_0$ and $\sqrt{\gamma}\, X_k$ is the whole state space
  $\iota \to \mathbb{R}$.
- `ProbabilityTheory.BoundaryLangevinDiffusion.exists_poly_lyapunov`: positive-definite quadratic
  Lyapunov matrix $Q$ and all-order polynomial Lyapunov inequalities
  $L_0^{(0)} ((\sum_i x_i^2)^k \langle x, Q x \rangle) \le -\frac{1}{2} (\sum_i x_i^2)^{k+1} + D_k$.
- `ProbabilityTheory.BoundaryLangevinDiffusion.unscaledGeneratorAt_nonpos_of_isMax`: positive
  maximum principle for `B.unscaledGeneratorAt 0` on $C^2$ observables.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Matrix
open scoped ContDiff NNReal ENNReal

namespace ProbabilityTheory

section LinearSkewAndControllability

/-- Matrix representation of an $\mathbb{R}$-linear map on $\iota \to \mathbb{R}$. -/
private noncomputable def linearToMatrix {ι : Type*} [DecidableEq ι]
    {M : (ι → ℝ) → (ι → ℝ)} (_hM : IsLinearMap ℝ M) : Matrix ι ι ℝ :=
  fun i j ↦ M (Pi.single j 1) i

private lemma linearToMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : (ι → ℝ) → (ι → ℝ)} (hM : IsLinearMap ℝ M) (x : ι → ℝ) :
    (linearToMatrix hM).mulVec x = M x := by
  have hx : x = ∑ j : ι, x j • Pi.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hMx : M x = ∑ j : ι, x j • M (Pi.single j 1) := by
    conv_lhs => rw [hx]
    let f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := hM.mk' M
    change f (∑ j : ι, x j • Pi.single j (1 : ℝ)) = ∑ j : ι, x j • f (Pi.single j 1)
    simp [map_sum, map_smul]
  ext i
  rw [hMx, Matrix.mulVec, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [linearToMatrix, mul_comm]

private lemma linearToMatrix_transpose_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : (ι → ℝ) → (ι → ℝ)} (hM : IsLinearMap ℝ M)
    (hskew : ∀ x : ι → ℝ, ∑ i : ι, x i * M x i = 0) :
    (linearToMatrix hM)ᵀ = -(linearToMatrix hM) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, linearToMatrix]
  have hdiag : ∀ k : ι, M (Pi.single k 1) k = 0 := fun k ↦ by
    simpa [Pi.single_apply] using hskew (Pi.single k 1)
  have h := hskew (Pi.single i 1 + Pi.single j 1)
  rw [hM.map_add] at h
  simp only [Pi.add_apply] at h
  have hsum : ∀ u v : ι → ℝ,
      ∑ k : ι, ((Pi.single i (1 : ℝ) : ι → ℝ) k + (Pi.single j (1 : ℝ) : ι → ℝ) k) *
        (u k + v k) = u i + v i + (u j + v j) := fun u v ↦ by
    simp only [add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum, hdiag i, hdiag j] at h
  linarith

private lemma fderiv_affine_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : E →ₗ[ℝ] E} (c : E) (x : E) :
    fderiv ℝ (fun y ↦ L y + c) x = L.toContinuousLinearMap := by
  have h := (L.toContinuousLinearMap.hasFDerivAt (x := x)).add (hasFDerivAt_const c x)
  rw [add_zero] at h
  exact h.fderiv

private lemma lieBracket_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L₁ L₂ : E →ₗ[ℝ] E} (c₁ c₂ : E) :
    VectorField.lieBracket ℝ (fun y ↦ L₁ y + c₁) (fun y ↦ L₂ y + c₂) =
      fun y ↦ (L₂.comp L₁ - L₁.comp L₂) y + (L₂ c₁ - L₁ c₂) := by
  ext x
  rw [VectorField.lieBracket_eq]
  change fderiv ℝ (fun y ↦ L₂ y + c₂) x (L₁ x + c₁) -
      fderiv ℝ (fun y ↦ L₁ y + c₁) x (L₂ x + c₂) =
    (L₂.comp L₁ - L₁.comp L₂) x + (L₂ c₁ - L₁ c₂)
  rw [fderiv_affine_eq, fderiv_affine_eq]
  simp only [LinearMap.coe_toContinuousLinearMap', map_add, LinearMap.sub_apply,
    LinearMap.comp_apply]
  abel

/-- Parabolic hypoellipticity at time $0$ and the origin forces any subspace containing $e_{i_-}$
and $e_{i_+}$ and invariant under $A_0$ and $\sqrt{\gamma}\, X_k$ to be the whole space
$\iota \to \mathbb{R}$. -/
theorem BoundaryLangevinDiffusion.controllable_subspace_eq_top {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (U : Submodule ℝ (ι → ℝ))
    (hm : Pi.single B.iMinus (1 : ℝ) ∈ U) (hp : Pi.single B.iPlus (1 : ℝ) ∈ U)
    (hU₀ : ∀ u ∈ U, B.A₀ u ∈ U) (hUX : ∀ k : κ, ∀ u ∈ U, Real.sqrt B.γ • B.X k u ∈ U) :
    U = ⊤ := by
  let L₀ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    B.scale • (hA₀.mk' B.A₀ - (B.γTilde / 2) •
      ((LinearMap.proj B.iMinus).smulRight (Pi.single B.iMinus 1) +
        (LinearMap.proj B.iPlus).smulRight (Pi.single B.iPlus 1)))
  let c₀ : ι → ℝ := (B.scale * B.τExt 0) • Pi.single B.iPlus 1
  have hV₀ : B.stratonovichDriftAt 0 = fun y ↦ L₀ y + c₀ := by
    ext y i
    simp only [BoundaryLangevinDiffusion.stratonovichDriftAt_apply,
      BoundaryLangevinDiffusion.driftAt_apply, L₀, c₀, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, IsLinearMap.mk'_apply,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hL₀U : ∀ u ∈ U, L₀ u ∈ U := fun u hu ↦ by
    refine U.smul_mem B.scale (U.sub_mem (hU₀ u hu) (U.smul_mem (B.γTilde / 2) ?_))
    exact U.add_mem (U.smul_mem (u B.iMinus) hm) (U.smul_mem (u B.iPlus) hp)
  have hc₀U : c₀ ∈ U := U.smul_mem _ hp
  have hstep : ∀ r : ℕ, ∀ Y ∈ iteratedBracketSet (B.stratonovichDriftAt 0)
      B.stratonovichDiffusion r,
      ∃ (LY : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (cY : ι → ℝ),
        Y = (fun y ↦ LY y + cY) ∧ (∀ u ∈ U, LY u ∈ U) ∧ cY ∈ U := by
    intro r
    induction r with
    | zero =>
      rintro Y ⟨s, rfl⟩
      cases s with
      | inl k =>
        refine ⟨Real.sqrt (B.scale * B.γ) • (hX k).mk' (B.X k), 0, ?_, ?_, U.zero_mem⟩
        · ext y i; simp [BoundaryLangevinDiffusion.stratonovichDiffusion_inl]
        · intro u hu
          have hsq : Real.sqrt (B.scale * B.γ) = Real.sqrt B.scale * Real.sqrt B.γ :=
            Real.sqrt_mul B.scale_pos.le B.γ
          simp only [LinearMap.smul_apply, IsLinearMap.mk'_apply, hsq, mul_smul]
          exact U.smul_mem (Real.sqrt B.scale) (hUX k u hu)
      | inr b =>
        cases b with
        | false =>
          refine ⟨0, Real.sqrt (B.scale * B.γTilde * B.TMinus) • Pi.single B.iMinus 1,
            by ext y i; simp, fun _ _ ↦ U.zero_mem, U.smul_mem _ hm⟩
        | true =>
          refine ⟨0, Real.sqrt (B.scale * B.γTilde * B.TPlus) • Pi.single B.iPlus 1,
            by ext y i; simp, fun _ _ ↦ U.zero_mem, U.smul_mem _ hp⟩
    | succ r ih =>
      intro Y hY
      rcases hY with hY | ⟨Z, hZ, ⟨k, rfl⟩ | rfl⟩
      · exact ih Y hY
      · obtain ⟨LZ, cZ, rfl, hLZU, hcZU⟩ := ih Z hZ
        obtain ⟨Lk, ck, hVk, hLkU, hckU⟩ := ih (B.stratonovichDiffusion k)
          (iteratedBracketSet_mono _ _ (Nat.zero_le r) ⟨k, rfl⟩)
        refine ⟨LZ.comp Lk - Lk.comp LZ, LZ ck - Lk cZ, ?_, ?_,
          U.sub_mem (hLZU _ hckU) (hLkU _ hcZU)⟩
        · rw [hVk, lieBracket_affine]
        · intro u hu
          exact U.sub_mem (hLZU _ (hLkU u hu)) (hLkU _ (hLZU u hu))
      · obtain ⟨LZ, cZ, rfl, hLZU, hcZU⟩ := ih Z hZ
        refine ⟨LZ.comp L₀ - L₀.comp LZ, LZ c₀ - L₀ cZ, ?_, ?_,
          U.sub_mem (hLZU _ hc₀U) (hL₀U _ hcZU)⟩
        · rw [hV₀, lieBracket_affine]
        · intro u hu
          exact U.sub_mem (hLZU _ (hL₀U u hu)) (hL₀U _ (hLZU u hu))
  obtain ⟨r, hr⟩ := (BoundaryLangevinDiffusion.IsHypoelliptic.hormander_stratonovich (B := B) 0) 0
  rw [eq_top_iff, ← hr, iteratedBracketSpanAt_apply, Submodule.span_le]
  rintro _ ⟨Y, hY, rfl⟩
  obtain ⟨LY, cY, rfl, _, hcYU⟩ := hstep r Y hY
  change LY 0 + cY ∈ U
  simpa only [map_zero, zero_add] using hcYU

end LinearSkewAndControllability

section LyapunovMatrix

/-- Diagonal boundary projection matrix $P = e_{i_-} e_{i_-}^\top + e_{i_+} e_{i_+}^\top$. -/
private def boundaryProj {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ if i = B.iMinus ∨ i = B.iPlus then (1 : ℝ) else 0

private lemma boundaryProj_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) :
    (boundaryProj B)ᵀ = boundaryProj B := by
  simp [boundaryProj]

private lemma boundaryProj_mul_self {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) :
    boundaryProj B * boundaryProj B = boundaryProj B := by
  ext i j
  simp only [boundaryProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp

private lemma boundaryProj_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) (x : ι → ℝ) (i : ι) :
    (boundaryProj B).mulVec x i = if i = B.iMinus ∨ i = B.iPlus then x i else 0 := by
  simp only [boundaryProj, Matrix.mulVec_diagonal]
  split_ifs <;> simp

private lemma dotProduct_boundaryProj_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) (x : ι → ℝ) :
    x ⬝ᵥ (boundaryProj B).mulVec x = (x B.iMinus) ^ 2 + (x B.iPlus) ^ 2 := by
  simp only [dotProduct, boundaryProj_mulVec]
  have h1 : ∀ i : ι, x i * (if i = B.iMinus ∨ i = B.iPlus then x i else 0) =
      (if i = B.iMinus then (x i) ^ 2 else 0) + (if i = B.iPlus then (x i) ^ 2 else 0) := by
    intro i
    by_cases hm : i = B.iMinus
    · subst hm; simp [B.iMinus_ne_iPlus, sq]
    · by_cases hp : i = B.iPlus
      · subst hp; simp [hm, sq]
      · simp [hm, hp]
  simp_rw [h1, Finset.sum_add_distrib]
  simp

/-- Subspace of real symmetric matrices on $\iota$. -/
private def symMatrixSubmodule (ι : Type*) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {A | Aᵀ = A}
  add_mem' {a b} ha hb := by
    change (a + b)ᵀ = a + b
    change aᵀ = a at ha; change bᵀ = b at hb
    rw [Matrix.transpose_add, ha, hb]
  zero_mem' := Matrix.transpose_zero
  smul_mem' c {a} ha := by
    change (c • a)ᵀ = c • a
    change aᵀ = a at ha
    rw [Matrix.transpose_smul, ha]

/-- Lyapunov matrix operator $\mathcal{L}_{\mathrm{sym}}(Q)$ representing the quadratic part of
`B.unscaledGeneratorAt 0` on symmetric matrices. -/
private noncomputable def lyapunovMatrixOp {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let M₀ := linearToMatrix hA₀
  let P := boundaryProj B
  (Q * M₀ - M₀ * Q) +
    (B.γ / 2) • ∑ k : κ,
      (let Mk := linearToMatrix (hX k)
       (Q * Mk - Mk * Q) * Mk - Mk * (Q * Mk - Mk * Q)) -
    (B.γTilde / 2) • (P * Q + Q * P)

private lemma lyapunovMatrixOp_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q) :
    (lyapunovMatrixOp B hA₀ hX Q)ᵀ = lyapunovMatrixOp B hA₀ hX Q := by
  have hM₀ := linearToMatrix_transpose_eq_neg hA₀ B.sum_mul_A₀_eq_zero
  have hMk : ∀ k : κ, (linearToMatrix (hX k))ᵀ = -(linearToMatrix (hX k)) := fun k ↦
    linearToMatrix_transpose_eq_neg (hX k) (B.sum_mul_X_eq_zero k)
  have hcomm : ∀ {A M : Matrix ι ι ℝ}, Aᵀ = A → Mᵀ = -M → (A * M - M * A)ᵀ = A * M - M * A := by
    intro A M hA hM
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hA, hM,
      Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, neg_add_eq_sub]
  have hP := boundaryProj_transpose B
  simp only [lyapunovMatrixOp, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_sum]
  congr 1
  · congr 1
    · exact hcomm hQ hM₀
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact hcomm (hcomm hQ (hMk k)) (hMk k)
  · congr 1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hP, hQ, add_comm]

private lemma trace_mul_self_eq_sum_sq {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : Aᵀ = A) :
    Matrix.trace (A * A) = ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : A j i = A i j := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA i) j
  rw [hji]

private lemma trace_mul_lyapunovMatrixOp {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {A : Matrix ι ι ℝ} (hA : Aᵀ = A) :
    Matrix.trace (A * lyapunovMatrixOp B hA₀ hX A) =
      -(B.γ / 2) * ∑ k : κ, ∑ i : ι, ∑ j : ι,
          ((A * linearToMatrix (hX k) - linearToMatrix (hX k) * A) i j) ^ 2 -
        B.γTilde * ∑ i : ι, ∑ j : ι, ((boundaryProj B * A) i j) ^ 2 := by
  let M₀ := linearToMatrix hA₀
  let P := boundaryProj B
  have hMk : ∀ k : κ, (linearToMatrix (hX k))ᵀ = -(linearToMatrix (hX k)) := fun k ↦
    linearToMatrix_transpose_eq_neg (hX k) (B.sum_mul_X_eq_zero k)
  have htr0 : Matrix.trace (A * (A * M₀ - M₀ * A)) = 0 := by
    rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm A (M₀ * A), Matrix.mul_assoc M₀ A A,
      Matrix.trace_mul_comm M₀ (A * A), sub_self]
  have htrk : ∀ k : κ,
      Matrix.trace (A * ((A * linearToMatrix (hX k) - linearToMatrix (hX k) * A) *
        linearToMatrix (hX k) - linearToMatrix (hX k) *
        (A * linearToMatrix (hX k) - linearToMatrix (hX k) * A))) =
      -(∑ i : ι, ∑ j : ι,
        ((A * linearToMatrix (hX k) - linearToMatrix (hX k) * A) i j) ^ 2) := fun k ↦ by
    set Mk := linearToMatrix (hX k)
    set Ck := A * Mk - Mk * A
    have hCkT : Ckᵀ = Ck := by
      dsimp only [Ck]
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hA, hMk k,
        Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, neg_add_eq_sub]
    have h1 : Matrix.trace (A * (Ck * Mk - Mk * Ck)) = -Matrix.trace (Ck * Ck) := by
      rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (A * Ck) Mk, ← Matrix.mul_assoc Mk A Ck, ← Matrix.trace_sub,
        ← Matrix.sub_mul, ← neg_sub (A * Mk) (Mk * A), Matrix.neg_mul, Matrix.trace_neg]
    rw [h1, trace_mul_self_eq_sum_sq hCkT]
  have htrP : Matrix.trace (A * (P * A + A * P)) =
      2 * ∑ i : ι, ∑ j : ι, ((P * A) i j) ^ 2 := by
    have h1 : Matrix.trace (A * (P * A + A * P)) = 2 * Matrix.trace ((P * A)ᵀ * (P * A)) := by
      rw [Matrix.mul_add, Matrix.trace_add, Matrix.transpose_mul, boundaryProj_transpose B, hA,
        Matrix.mul_assoc A P (P * A), ← Matrix.mul_assoc P P A, boundaryProj_mul_self B,
        Matrix.trace_mul_comm A (A * P), ← Matrix.mul_assoc A P A, Matrix.mul_assoc]
      ring
    rw [h1]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    rw [Finset.sum_comm]
  change Matrix.trace (A * ((A * M₀ - M₀ * A) +
    (B.γ / 2) • ∑ k : κ,
      ((A * linearToMatrix (hX k) - linearToMatrix (hX k) * A) * linearToMatrix (hX k) -
        linearToMatrix (hX k) * (A * linearToMatrix (hX k) - linearToMatrix (hX k) * A)) -
    (B.γTilde / 2) • (P * A + A * P))) = _
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sum,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sum]
  simp only [smul_eq_mul, htr0, zero_add, htrk, Finset.sum_neg_distrib, htrP]
  ring

private lemma lyapunovMatrixOp_injective_on_sym {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (hLA : lyapunovMatrixOp B hA₀ hX A = 0) : A = 0 := by
  have htr := trace_mul_lyapunovMatrixOp B hA₀ hX hA
  rw [hLA, Matrix.mul_zero, Matrix.trace_zero] at htr
  have hsum_k_nn : 0 ≤ (B.γ / 2) * ∑ k : κ, ∑ i : ι, ∑ j : ι,
      ((A * linearToMatrix (hX k) - linearToMatrix (hX k) * A) i j) ^ 2 :=
    mul_nonneg (div_nonneg B.γ_nonneg zero_le_two)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum_P_nn : 0 ≤ B.γTilde * ∑ i : ι, ∑ j : ι, ((boundaryProj B * A) i j) ^ 2 :=
    mul_nonneg B.γTilde_pos.le
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hPA_zero : boundaryProj B * A = 0 := by
    have hP0 : ∑ i : ι, ∑ j : ι, ((boundaryProj B * A) i j) ^ 2 = 0 := by
      have h0 : B.γTilde * ∑ i : ι, ∑ j : ι, ((boundaryProj B * A) i j) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left B.γTilde_pos.ne'
    ext i j
    have hi : ∑ j' : ι, ((boundaryProj B * A) i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hP0 i (Finset.mem_univ i)
    have hij : ((boundaryProj B * A) i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  have hAP_zero : A * boundaryProj B = 0 := by
    have h := congrArg Matrix.transpose hPA_zero
    simpa [Matrix.transpose_mul, boundaryProj_transpose B, hA] using h
  have hcomm_k : ∀ k : κ,
      Real.sqrt B.γ • (A * linearToMatrix (hX k) - linearToMatrix (hX k) * A) = 0 := fun k ↦ by
    have hγ0 : B.γ * ∑ k' : κ, ∑ i : ι, ∑ j : ι,
        ((A * linearToMatrix (hX k') - linearToMatrix (hX k') * A) i j) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hγ0 with hγ | hsum0
    · simp [hγ]
    · have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 k
        (Finset.mem_univ k)
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hk0 i (Finset.mem_univ i)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j
        (Finset.mem_univ j)
      simp [sq_eq_zero_iff.mp hij]
  have hcomm_0 : A * linearToMatrix hA₀ - linearToMatrix hA₀ * A = 0 := by
    have hbulk : (B.γ / 2) • ∑ k : κ,
        ((A * linearToMatrix (hX k) - linearToMatrix (hX k) * A) * linearToMatrix (hX k) -
          linearToMatrix (hX k) * (A * linearToMatrix (hX k) - linearToMatrix (hX k) * A)) = 0 := by
      rcases eq_or_lt_of_le B.γ_nonneg with hγ | hγ
      · simp [← hγ]
      · refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
        have hc : A * linearToMatrix (hX k) - linearToMatrix (hX k) * A = 0 :=
          (smul_eq_zero.mp (hcomm_k k)).resolve_left (Real.sqrt_pos.mpr hγ).ne'
        simp [hc]
    dsimp only [lyapunovMatrixOp] at hLA
    rw [hbulk, hPA_zero, hAP_zero, add_zero, add_zero, smul_zero, sub_zero] at hLA
    exact hLA
  have hker : LinearMap.ker A.mulVecLin = ⊤ := by
    refine B.controllable_subspace_eq_top hA₀ hX (LinearMap.ker A.mulVecLin) ?_ ?_ ?_ ?_
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i
      have hAi : A B.iMinus i = 0 := by
        have h := congr_fun (congr_fun hPA_zero B.iMinus) i
        simpa [boundaryProj, Matrix.diagonal_mul] using h
      have hAi' : A i B.iMinus = 0 := by
        simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hA B.iMinus) i).trans hAi
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, hAi']
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i
      have hAi : A B.iPlus i = 0 := by
        have h := congr_fun (congr_fun hPA_zero B.iPlus) i
        simpa [boundaryProj, Matrix.diagonal_mul] using h
      have hAi' : A i B.iPlus = 0 := by
        simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hA B.iPlus) i).trans hAi
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, hAi']
    · intro u hu
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu ⊢
      rw [← linearToMatrix_mulVec hA₀ u, Matrix.mulVec_mulVec]
      have h0 : A * linearToMatrix hA₀ = linearToMatrix hA₀ * A := sub_eq_zero.mp hcomm_0
      rw [h0, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
    · intro k u hu
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu ⊢
      rw [← linearToMatrix_mulVec (hX k) u, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        ← Matrix.smul_mulVec]
      have hk : Real.sqrt B.γ • (A * linearToMatrix (hX k)) =
          Real.sqrt B.γ • (linearToMatrix (hX k) * A) := by
        have h := hcomm_k k; rw [smul_sub] at h; exact sub_eq_zero.mp h
      rw [hk, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero, smul_zero]
  ext i j
  have hj : A.mulVec (Pi.single j 1) = 0 := by
    have hmem : Pi.single j (1 : ℝ) ∈ LinearMap.ker A.mulVecLin := by rw [hker]; trivial
    simpa [LinearMap.mem_ker] using hmem
  have hji := congr_fun hj i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hji

/-- Existence of a symmetric positive-definite matrix $Q$ solving
$\mathcal{L}_{\mathrm{sym}}(Q) = -I$, with explicit Rayleigh lower bound $\mu > 0$. -/
private lemma exists_posDef_lyapunovMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∃ (Q : Matrix ι ι ℝ) (μ : ℝ), Qᵀ = Q ∧ 0 < μ ∧
      lyapunovMatrixOp B hA₀ hX Q = -(1 : Matrix ι ι ℝ) ∧
      ∀ x : ι → ℝ, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q.mulVec x := by
  let Sym := symMatrixSubmodule ι
  let Llin : Sym →ₗ[ℝ] Sym :=
    { toFun := fun Q ↦ ⟨lyapunovMatrixOp B hA₀ hX Q.1, lyapunovMatrixOp_transpose B hA₀ hX Q.2⟩
      map_add' := fun Q₁ Q₂ ↦ by
        apply Subtype.ext
        change lyapunovMatrixOp B hA₀ hX (Q₁.1 + Q₂.1) =
          lyapunovMatrixOp B hA₀ hX Q₁.1 + lyapunovMatrixOp B hA₀ hX Q₂.1
        dsimp only [lyapunovMatrixOp]
        simp only [Matrix.add_mul, Matrix.mul_add, smul_add]
        have hsum : ∑ k : κ,
            (((Q₁.1 * linearToMatrix (hX k) + Q₂.1 * linearToMatrix (hX k)) -
              (linearToMatrix (hX k) * Q₁.1 + linearToMatrix (hX k) * Q₂.1)) *
              linearToMatrix (hX k) - linearToMatrix (hX k) *
              ((Q₁.1 * linearToMatrix (hX k) + Q₂.1 * linearToMatrix (hX k)) -
              (linearToMatrix (hX k) * Q₁.1 + linearToMatrix (hX k) * Q₂.1))) =
            ∑ k : κ, ((Q₁.1 * linearToMatrix (hX k) - linearToMatrix (hX k) * Q₁.1) *
              linearToMatrix (hX k) - linearToMatrix (hX k) *
              (Q₁.1 * linearToMatrix (hX k) - linearToMatrix (hX k) * Q₁.1)) +
            ∑ k : κ, ((Q₂.1 * linearToMatrix (hX k) - linearToMatrix (hX k) * Q₂.1) *
              linearToMatrix (hX k) - linearToMatrix (hX k) *
              (Q₂.1 * linearToMatrix (hX k) - linearToMatrix (hX k) * Q₂.1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add]
          abel
        rw [hsum, smul_add]
        abel
      map_smul' := fun c Q ↦ by
        apply Subtype.ext
        change lyapunovMatrixOp B hA₀ hX (c • Q.1) = c • lyapunovMatrixOp B hA₀ hX Q.1
        dsimp only [lyapunovMatrixOp]
        have hsum : ∑ k : κ,
            (((c • Q.1) * linearToMatrix (hX k) - linearToMatrix (hX k) * (c • Q.1)) *
              linearToMatrix (hX k) - linearToMatrix (hX k) *
              ((c • Q.1) * linearToMatrix (hX k) - linearToMatrix (hX k) * (c • Q.1))) =
            c • ∑ k : κ,
              ((Q.1 * linearToMatrix (hX k) - linearToMatrix (hX k) * Q.1) *
                linearToMatrix (hX k) - linearToMatrix (hX k) *
                (Q.1 * linearToMatrix (hX k) - linearToMatrix (hX k) * Q.1)) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
        rw [hsum, smul_comm (B.γ / 2) c]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add]
        rw [smul_comm (B.γTilde / 2) c, smul_comm (B.γTilde / 2) c] }
  have hinj : Function.Injective Llin := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    apply Subtype.ext
    exact lyapunovMatrixOp_injective_on_sym B hA₀ hX Q.2 (congrArg Subtype.val hQ)
  have hsurj : Function.Surjective Llin := LinearMap.surjective_of_injective hinj
  have hneg1 : (-(1 : Matrix ι ι ℝ)) ∈ Sym := by
    change (-(1 : Matrix ι ι ℝ))ᵀ = -(1 : Matrix ι ι ℝ)
    simp
  obtain ⟨⟨Q, hQT⟩, hLQ⟩ := hsurj ⟨-(1 : Matrix ι ι ℝ), hneg1⟩
  have hLQ' : lyapunovMatrixOp B hA₀ hX Q = -(1 : Matrix ι ι ℝ) := congrArg Subtype.val hLQ
  -- Minimize Rayleigh quotient on the unit Euclidean sphere S = {v | v ⬝ᵥ v = 1}
  let S : Set (ι → ℝ) := {v | v ⬝ᵥ v = 1}
  have hS_ne : S.Nonempty := ⟨Pi.single B.iMinus 1, by simp [S, dotProduct, Pi.single_apply]⟩
  have hdot_cont : Continuous (fun v : ι → ℝ ↦ v ⬝ᵥ v) := by
    change Continuous (fun v : ι → ℝ ↦ ∑ i : ι, v i * v i)
    fun_prop
  have hS_closed : IsClosed S := isClosed_eq hdot_cont continuous_const
  have hS_sub : S ⊆ Metric.closedBall (0 : ι → ℝ) 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hv' : ∑ j : ι, (v j) ^ 2 = 1 := by simpa [S, dotProduct, sq] using hv
    have hle : (v i) ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)).trans_eq hv'
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (v i)]
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : ι → ℝ) 1).of_isClosed_subset hS_closed hS_sub
  have hq_cont : Continuous (fun v : ι → ℝ ↦ v ⬝ᵥ Q.mulVec v) := by
    change Continuous (fun v : ι → ℝ ↦ ∑ i : ι, v i * ∑ j : ι, Q i j * v j)
    fun_prop
  obtain ⟨v₀, hv₀S, hv₀min⟩ := hS_compact.exists_isMinOn hS_ne hq_cont.continuousOn
  set μ : ℝ := v₀ ⬝ᵥ Q.mulVec v₀
  have hray : ∀ x : ι → ℝ, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q.mulVec x := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · have hxx_pos : 0 < x ⬝ᵥ x := by
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
        have hpos : 0 < (x i) ^ 2 := sq_pos_of_ne_zero hi
        have hle : (x i) ^ 2 ≤ ∑ j : ι, (x j) ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
        simpa [dotProduct, sq] using hpos.trans_le hle
      set r : ℝ := Real.sqrt (x ⬝ᵥ x)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hxx_pos
      have hr2 : r ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hxx_pos.le
      have huS : r⁻¹ • x ∈ S := by
        change (r⁻¹ • x) ⬝ᵥ (r⁻¹ • x) = 1
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        field_simp [hr_pos.ne']
        exact hr2.symm
      have hmin : μ ≤ (r⁻¹ • x) ⬝ᵥ Q.mulVec (r⁻¹ • x) := hv₀min huS
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg r)
      have hsimp : r ^ 2 * (r⁻¹ * (r⁻¹ * (x ⬝ᵥ Q.mulVec x))) = x ⬝ᵥ Q.mulVec x := by
        field_simp [hr_pos.ne']
      rw [hsimp, hr2] at hmul
      linarith
  -- First-order optimality yields eigenvector equation Q v₀ = μ v₀
  have heig : Q.mulVec v₀ = μ • v₀ := by
    have horth : ∀ w : ι → ℝ, w ⬝ᵥ (Q.mulVec v₀ - μ • v₀) = 0 := fun w ↦ by
      set b : ℝ := w ⬝ᵥ (Q.mulVec v₀ - μ • v₀)
      set a : ℝ := w ⬝ᵥ Q.mulVec w - μ * (w ⬝ᵥ w)
      have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t := fun t ↦ by
        have h := hray (v₀ + t • w)
        have hsym : v₀ ⬝ᵥ Q.mulVec w = w ⬝ᵥ Q.mulVec v₀ := by
          rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hQT, dotProduct_comm]
        have h1 : (v₀ + t • w) ⬝ᵥ Q.mulVec (v₀ + t • w) =
            μ + 2 * t * (w ⬝ᵥ Q.mulVec v₀) + t ^ 2 * (w ⬝ᵥ Q.mulVec w) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
            dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
            hsym]
          simp only [smul_eq_mul, μ]
          ring
        have h2 : (v₀ + t • w) ⬝ᵥ (v₀ + t • w) =
            1 + 2 * t * (w ⬝ᵥ v₀) + t ^ 2 * (w ⬝ᵥ w) := by
          rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
            dotProduct_smul, smul_dotProduct, dotProduct_comm v₀ w]
          have hv1 : v₀ ⬝ᵥ v₀ = 1 := hv₀S
          simp only [smul_eq_mul, hv1]
          ring
        have hb : b = w ⬝ᵥ Q.mulVec v₀ - μ * (w ⬝ᵥ v₀) := by
          simp [b, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        rw [h1, h2] at h
        have hdiff : a * t ^ 2 + 2 * b * t =
            (μ + 2 * t * (w ⬝ᵥ Q.mulVec v₀) + t ^ 2 * (w ⬝ᵥ Q.mulVec w)) -
              μ * (1 + 2 * t * (w ⬝ᵥ v₀) + t ^ 2 * (w ⬝ᵥ w)) := by
          rw [hb]; dsimp only [a]; ring
        linarith
      by_contra hb0
      have hneg := hquad (-b / (|a| + 1))
      have ha1 : 0 < |a| + 1 := by positivity
      have hle_a : a ≤ |a| := le_abs_self a
      have hsq : (-b / (|a| + 1)) ^ 2 = b ^ 2 / (|a| + 1) ^ 2 := by
        rw [div_pow, neg_sq]
      have hbound : a * (b ^ 2 / (|a| + 1) ^ 2) + 2 * b * (-b / (|a| + 1)) ≤
          -b ^ 2 * (|a| + 2) / (|a| + 1) ^ 2 := by
        have h1 : a * (b ^ 2 / (|a| + 1) ^ 2) ≤ |a| * (b ^ 2 / (|a| + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hle_a (by positivity)
        have h2 : |a| * (b ^ 2 / (|a| + 1) ^ 2) + 2 * b * (-b / (|a| + 1)) =
            -b ^ 2 * (|a| + 2) / (|a| + 1) ^ 2 := by
          field_simp [ha1.ne']; ring
        linarith
      have hlt0 : -b ^ 2 * (|a| + 2) / (|a| + 1) ^ 2 < 0 := by
        have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
        have hnum : 0 < b ^ 2 * (|a| + 2) := by positivity
        have hden : 0 < (|a| + 1) ^ 2 := by positivity
        rw [neg_mul, neg_div]
        exact neg_lt_zero.mpr (div_pos hnum hden)
      rw [hsq] at hneg
      linarith
    ext i
    have hi := horth (Pi.single i 1)
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    exact sub_eq_zero.mp hi
  -- Plug eigenvector v₀ into v₀ ⬝ᵥ L_sym(Q) v₀ = -1 to deduce μ > 0
  have hμ_pos : 0 < μ := by
    have hMk : ∀ k : κ, (linearToMatrix (hX k))ᵀ = -(linearToMatrix (hX k)) := fun k ↦
      linearToMatrix_transpose_eq_neg (hX k) (B.sum_mul_X_eq_zero k)
    have hterm0 : v₀ ⬝ᵥ (Q * linearToMatrix hA₀ - linearToMatrix hA₀ * Q).mulVec v₀ = 0 := by
      rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        heig, Matrix.mulVec_smul, dotProduct_smul, dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hQT, heig, smul_dotProduct, smul_eq_mul, sub_self]
    have htermk : ∀ k : κ,
        0 ≤ v₀ ⬝ᵥ (((Q * linearToMatrix (hX k) - linearToMatrix (hX k) * Q) *
          linearToMatrix (hX k) - linearToMatrix (hX k) *
          (Q * linearToMatrix (hX k) - linearToMatrix (hX k) * Q)).mulVec v₀) := fun k ↦ by
      set Mk := linearToMatrix (hX k)
      set uk := Mk.mulVec v₀
      have h1 : v₀ ⬝ᵥ (Q * Mk * Mk).mulVec v₀ = -(μ * (uk ⬝ᵥ uk)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
          ← Matrix.mulVec_transpose, hQT, heig, smul_dotProduct, smul_eq_mul,
          dotProduct_mulVec, ← Matrix.mulVec_transpose, hMk k, Matrix.neg_mulVec,
          neg_dotProduct, dotProduct_comm]
        simp
      have h2 : v₀ ⬝ᵥ (Mk * Q * Mk).mulVec v₀ = -(uk ⬝ᵥ Q.mulVec uk) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
          ← Matrix.mulVec_transpose, hMk k, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
      have h3 : v₀ ⬝ᵥ (Mk * Mk * Q).mulVec v₀ = -(μ * (uk ⬝ᵥ uk)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul,
          Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
          ← Matrix.mulVec_transpose, hMk k, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
        simp
      have hexp : ((Q * Mk - Mk * Q) * Mk - Mk * (Q * Mk - Mk * Q)) =
          Q * Mk * Mk - Mk * Q * Mk - Mk * Q * Mk + Mk * Mk * Q := by
        simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
      rw [hexp, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_add,
        dotProduct_sub, dotProduct_sub, h1, h2, h3]
      linarith [hray uk]
    have htermP : v₀ ⬝ᵥ (boundaryProj B * Q + Q * boundaryProj B).mulVec v₀ =
        2 * μ * (v₀ ⬝ᵥ (boundaryProj B).mulVec v₀) := by
      have hPQ : v₀ ⬝ᵥ (boundaryProj B * Q).mulVec v₀ =
          μ * (v₀ ⬝ᵥ (boundaryProj B).mulVec v₀) := by
        rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have hQP : v₀ ⬝ᵥ (Q * boundaryProj B).mulVec v₀ =
          μ * (v₀ ⬝ᵥ (boundaryProj B).mulVec v₀) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose, hQT, heig,
          smul_dotProduct, smul_eq_mul]
      rw [Matrix.add_mulVec, dotProduct_add, hPQ, hQP]
      ring
    have heval : v₀ ⬝ᵥ (lyapunovMatrixOp B hA₀ hX Q).mulVec v₀ = -1 := by
      rw [hLQ', Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, hv₀S]
    have hexpand : v₀ ⬝ᵥ (lyapunovMatrixOp B hA₀ hX Q).mulVec v₀ =
        (B.γ / 2) * ∑ k : κ, v₀ ⬝ᵥ (((Q * linearToMatrix (hX k) - linearToMatrix (hX k) * Q) *
          linearToMatrix (hX k) - linearToMatrix (hX k) *
          (Q * linearToMatrix (hX k) - linearToMatrix (hX k) * Q)).mulVec v₀) -
        B.γTilde * μ * (v₀ ⬝ᵥ (boundaryProj B).mulVec v₀) := by
      dsimp only [lyapunovMatrixOp]
      rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hterm0, zero_add, htermP, Matrix.sum_mulVec, dotProduct_sum]
      ring
    have hbulk_nn : 0 ≤ (B.γ / 2) * ∑ k : κ, v₀ ⬝ᵥ (((Q * linearToMatrix (hX k) -
        linearToMatrix (hX k) * Q) * linearToMatrix (hX k) - linearToMatrix (hX k) *
        (Q * linearToMatrix (hX k) - linearToMatrix (hX k) * Q)).mulVec v₀) :=
      mul_nonneg (div_nonneg B.γ_nonneg zero_le_two) (Finset.sum_nonneg fun k _ ↦ htermk k)
    have hP_nn : 0 ≤ v₀ ⬝ᵥ (boundaryProj B).mulVec v₀ := by
      rw [dotProduct_boundaryProj_mulVec]; positivity
    have hge1 : 1 ≤ B.γTilde * μ * (v₀ ⬝ᵥ (boundaryProj B).mulVec v₀) := by linarith
    by_contra hμ_le
    push Not at hμ_le
    have hle0 : B.γTilde * μ * (v₀ ⬝ᵥ (boundaryProj B).mulVec v₀) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos B.γTilde_pos.le hμ_le) hP_nn
    linarith
  exact ⟨Q, μ, hQT, hμ_pos, hLQ', hray⟩

end LyapunovMatrix

section PolynomialLyapunov

private noncomputable def rSq {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := x ⬝ᵥ x

private noncomputable def qForm {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ Q.mulVec x

private lemma rSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ rSq x := by
  change 0 ≤ ∑ i : ι, x i * x i
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma sq_le_rSq {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) : (x i) ^ 2 ≤ rSq x := by
  simpa [rSq, dotProduct, sq] using
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)

private lemma abs_le_sqrt_rSq {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    |x i| ≤ Real.sqrt (rSq x) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_le_rSq x i)

private lemma contDiff_qForm {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) :
    ContDiff ℝ ∞ (qForm Q) := by
  change ContDiff ℝ ∞ (fun x : ι → ℝ ↦ ∑ i : ι, x i * ∑ j : ι, Q i j * x j)
  refine ContDiff.sum fun i _ ↦ ?_
  let pi : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  refine pi.contDiff.mul (ContDiff.sum fun j _ ↦ ?_)
  let pj : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact contDiff_const.mul pj.contDiff

private lemma contDiff_rSq {ι : Type*} [Fintype ι] : ContDiff ℝ ∞ (rSq (ι := ι)) := by
  change ContDiff ℝ ∞ (fun x : ι → ℝ ↦ ∑ i : ι, x i * x i)
  refine ContDiff.sum fun i _ ↦ ?_
  let pi : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact pi.contDiff.mul pi.contDiff

private lemma hasDerivAt_qForm_line {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q)
    (x v : ι → ℝ) :
    HasDerivAt (fun t : ℝ ↦ qForm Q (x + t • v)) (2 * (v ⬝ᵥ Q.mulVec x)) 0 := by
  have hsym : x ⬝ᵥ Q.mulVec v = v ⬝ᵥ Q.mulVec x := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ, dotProduct_comm]
  have hfun : (fun t : ℝ ↦ qForm Q (x + t • v)) =
      fun t : ℝ ↦ qForm Q x + (2 * (v ⬝ᵥ Q.mulVec x)) * t + (v ⬝ᵥ Q.mulVec v) * t ^ 2 := by
    ext t
    simp only [qForm, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ ↦ qForm Q x + (2 * (v ⬝ᵥ Q.mulVec x)) * t)
      (2 * (v ⬝ᵥ Q.mulVec x)) 0 := by
    have h0 := (hasDerivAt_id (0 : ℝ)).const_mul (2 * (v ⬝ᵥ Q.mulVec x))
    simpa using h0.const_add (qForm Q x)
  have h2 : HasDerivAt (fun t : ℝ ↦ (v ⬝ᵥ Q.mulVec v) * t ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (v ⬝ᵥ Q.mulVec v)
  simpa using h1.fun_add h2

private lemma hasDerivAt_rSq_line {ι : Type*} [Fintype ι] (x v : ι → ℝ) :
    HasDerivAt (fun t : ℝ ↦ rSq (x + t • v)) (2 * (v ⬝ᵥ x)) 0 := by
  have hfun : (fun t : ℝ ↦ rSq (x + t • v)) =
      fun t : ℝ ↦ rSq x + (2 * (v ⬝ᵥ x)) * t + (v ⬝ᵥ v) * t ^ 2 := by
    ext t
    simp only [rSq, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm x v]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ ↦ rSq x + (2 * (v ⬝ᵥ x)) * t) (2 * (v ⬝ᵥ x)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (v ⬝ᵥ x))).const_add (rSq x)
  have h2 : HasDerivAt (fun t : ℝ ↦ (v ⬝ᵥ v) * t ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (v ⬝ᵥ v)
  simpa using h1.fun_add h2

private lemma vecFieldAct_qForm {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q)
    (V : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    vecFieldAct V (qForm Q) x = 2 * (V x ⬝ᵥ Q.mulVec x) :=
  (hasDerivAt_qForm_line hQ x (V x)).deriv

private lemma vecFieldAct_rSq_pow_eq_zero_of_skew {ι : Type*} [Fintype ι]
    {V : (ι → ℝ) → (ι → ℝ)} (hskew : ∀ x : ι → ℝ, ∑ i : ι, x i * V x i = 0) (k : ℕ)
    (x : ι → ℝ) :
    vecFieldAct V (fun y ↦ (rSq y) ^ k) x = 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ rSq (x + t • V x)) 0 0 := by
    have h := hasDerivAt_rSq_line x (V x)
    have h0 : 2 * (V x ⬝ᵥ x) = 0 := by
      rw [dotProduct_comm]
      change 2 * (∑ i : ι, x i * V x i) = 0
      rw [hskew x, mul_zero]
    rwa [h0] at h
  simpa [vecFieldAct_apply, lineDeriv] using (hd.fun_pow k).deriv

private lemma vecFieldAct_qForm_linear_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q) {M : (ι → ℝ) → (ι → ℝ)} (hM : IsLinearMap ℝ M)
    (hskew : ∀ x : ι → ℝ, ∑ i : ι, x i * M x i = 0) (x : ι → ℝ) :
    vecFieldAct M (qForm Q) x = qForm (Q * linearToMatrix hM - linearToMatrix hM * Q) x := by
  rw [vecFieldAct_qForm hQ M x, ← linearToMatrix_mulVec hM x]
  set A := linearToMatrix hM
  have hAT : Aᵀ = -A := linearToMatrix_transpose_eq_neg hM hskew
  have h1 : A.mulVec x ⬝ᵥ Q.mulVec x = -(x ⬝ᵥ (A * Q).mulVec x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm (A.mulVec x), dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hAT, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  have h2 : A.mulVec x ⬝ᵥ Q.mulVec x = x ⬝ᵥ (Q * A).mulVec x := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ, dotProduct_comm]
  simp only [qForm, Matrix.sub_mulVec, dotProduct_sub]
  linarith

private lemma coordPartial_qForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (i : ι) (x : ι → ℝ) :
    coordPartial i (qForm Q) x = 2 * Q.mulVec x i := by
  have h := hasDerivAt_qForm_line hQ x (Pi.single i 1)
  have heq : 2 * (Pi.single i (1 : ℝ) ⬝ᵥ Q.mulVec x) = 2 * Q.mulVec x i := by
    simp [dotProduct, Pi.single_apply]
  rw [heq] at h
  exact h.deriv

private lemma coordPartial_coordPartial_qForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (i : ι) (x : ι → ℝ) :
    coordPartial i (coordPartial i (qForm Q)) x = 2 * Q i i := by
  have hfun : coordPartial i (qForm Q) = fun y ↦ 2 * Q.mulVec y i :=
    funext fun y ↦ coordPartial_qForm hQ i y
  rw [hfun, coordPartial_apply, lineDeriv]
  have hline : (fun t : ℝ ↦ 2 * Q.mulVec (x + t • Pi.single i 1) i) =
      fun t : ℝ ↦ 2 * Q.mulVec x i + (2 * Q i i) * t := by
    ext t
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsi : Q.mulVec (Pi.single i 1) i = Q i i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hsi]; ring
  rw [hline]
  exact ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Q i i) |>.const_add (2 * Q.mulVec x i)
    |>.congr_deriv (by ring)).deriv

private lemma coordPartial_rSq_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (k : ℕ) (x : ι → ℝ) :
    coordPartial i (fun y ↦ (rSq y) ^ k) x =
      match k with
      | 0 => 0
      | m + 1 => 2 * ((m + 1 : ℕ) : ℝ) * x i * (rSq x) ^ m := by
  cases k with
  | zero => simp
  | succ m =>
    have hd : HasDerivAt (fun t : ℝ ↦ rSq (x + t • Pi.single i 1)) (2 * x i) 0 := by
      simpa [dotProduct, Pi.single_apply] using hasDerivAt_rSq_line x (Pi.single i 1)
    have hp := hd.fun_pow (m + 1)
    rw [zero_smul, add_zero] at hp
    simpa [coordPartial_apply, lineDeriv, mul_comm, mul_left_comm, mul_assoc] using hp.deriv

private lemma abs_mulVec_le {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (i : ι) (x : ι → ℝ) :
    |Q.mulVec x i| ≤ (∑ j : ι, |Q i j|) * Real.sqrt (rSq x) := by
  rw [Matrix.mulVec, dotProduct]
  calc |∑ j : ι, Q i j * x j|
      ≤ ∑ j : ι, |Q i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : ι, |Q i j| * |x j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : ι, |Q i j| * Real.sqrt (rSq x) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (abs_le_sqrt_rSq x j) (abs_nonneg _)
    _ = (∑ j : ι, |Q i j|) * Real.sqrt (rSq x) := (Finset.sum_mul _ _ _).symm

private lemma abs_qForm_le {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    |qForm Q x| ≤ (∑ i : ι, ∑ j : ι, |Q i j|) * rSq x := by
  have h1 : |qForm Q x| ≤ ∑ i : ι, |x i| * |Q.mulVec x i| := by
    calc |∑ i : ι, x i * Q.mulVec x i|
        ≤ ∑ i : ι, |x i * Q.mulVec x i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : ι, |x i| * |Q.mulVec x i| := by simp_rw [abs_mul]
  have h2 : ∑ i : ι, |x i| * |Q.mulVec x i| ≤
      ∑ i : ι, Real.sqrt (rSq x) * ((∑ j : ι, |Q i j|) * Real.sqrt (rSq x)) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul (abs_le_sqrt_rSq x i) (abs_mulVec_le Q i x)
      (abs_nonneg _) (Real.sqrt_nonneg _)
  have h3 : ∑ i : ι, Real.sqrt (rSq x) * ((∑ j : ι, |Q i j|) * Real.sqrt (rSq x)) =
      (∑ i : ι, ∑ j : ι, |Q i j|) * rSq x := by
    have hsq : Real.sqrt (rSq x) * Real.sqrt (rSq x) = rSq x := Real.mul_self_sqrt (rSq_nonneg x)
    calc ∑ i : ι, Real.sqrt (rSq x) * ((∑ j : ι, |Q i j|) * Real.sqrt (rSq x))
        = ∑ i : ι, (∑ j : ι, |Q i j|) * (Real.sqrt (rSq x) * Real.sqrt (rSq x)) := by
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : ι, ∑ j : ι, |Q i j|) * rSq x := by rw [hsq, ← Finset.sum_mul]
  exact h1.trans (h2.trans_eq h3)

/-- All-order polynomial Lyapunov bound: for every $k \in \mathbb{N}$, the smooth polynomial
$V_k(x) = \|x\|_2^{2k} \langle x, Q x\rangle$ satisfies
$L_0^{(0)} V_k(x) \le -\frac{1}{2} \|x\|_2^{2(k+1)} + D_k$. -/
private lemma exists_poly_lyapunov_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∃ (Q : Matrix ι ι ℝ) (μ : ℝ), Qᵀ = Q ∧ 0 < μ ∧
      (∀ x : ι → ℝ, μ * rSq x ≤ qForm Q x) ∧
      ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧
        ∀ x : ι → ℝ,
          B.unscaledGeneratorAt 0 (fun y ↦ (rSq y) ^ k * qForm Q y) x ≤
            -(1 / 2 : ℝ) * (rSq x) ^ (k + 1) + D := by
  obtain ⟨Q, μ, hQT, hμ_pos, hLQ, hray⟩ := exists_posDef_lyapunovMatrix B hA₀ hX
  refine ⟨Q, μ, hQT, hμ_pos, hray, fun k ↦ ?_⟩
  set V : (ι → ℝ) → ℝ := fun y ↦ (rSq y) ^ k * qForm Q y
  have hq_nn : ∀ x, 0 ≤ qForm Q x := fun x ↦ (mul_nonneg hμ_pos.le (rSq_nonneg x)).trans (hray x)
  have hcont_rk : ContDiff ℝ ∞ (fun y : ι → ℝ ↦ (rSq y) ^ k) := contDiff_rSq.pow k
  have hcont_q : ContDiff ℝ ∞ (qForm Q) := contDiff_qForm Q
  -- Skew vector fields pass straight through (rSq y) ^ k
  have hskew_act : ∀ (M : (ι → ℝ) → (ι → ℝ)), (∀ x, ∑ i, x i * M x i = 0) →
      ∀ (G : (ι → ℝ) → ℝ), ContDiff ℝ ∞ G →
      ∀ x, vecFieldAct M (fun y ↦ (rSq y) ^ k * G y) x = (rSq x) ^ k * vecFieldAct M G x := by
    intro M hskew G hG x
    rw [vecFieldAct_mul M ((hcont_rk.differentiable (by simp)) x)
      ((hG.differentiable (by simp)) x), vecFieldAct_rSq_pow_eq_zero_of_skew hskew k x,
      zero_mul, zero_add]
  have hA0_V : ∀ x, vecFieldAct B.A₀ V x =
      (rSq x) ^ k * qForm (Q * linearToMatrix hA₀ - linearToMatrix hA₀ * Q) x := fun x ↦ by
    rw [hskew_act B.A₀ B.sum_mul_A₀_eq_zero (qForm Q) hcont_q x,
      vecFieldAct_qForm_linear_skew hQT hA₀ B.sum_mul_A₀_eq_zero x]
  have hXk_V : ∀ (j : κ) (x : ι → ℝ),
      vecFieldAct (B.X j) (vecFieldAct (B.X j) V) x =
        (rSq x) ^ k * qForm ((Q * linearToMatrix (hX j) - linearToMatrix (hX j) * Q) *
          linearToMatrix (hX j) - linearToMatrix (hX j) *
          (Q * linearToMatrix (hX j) - linearToMatrix (hX j) * Q)) x := fun j x ↦ by
    have h1 : vecFieldAct (B.X j) V =
        fun y ↦ (rSq y) ^ k * qForm (Q * linearToMatrix (hX j) - linearToMatrix (hX j) * Q) y := by
      ext y
      rw [hskew_act (B.X j) (B.sum_mul_X_eq_zero j) (qForm Q) hcont_q y,
        vecFieldAct_qForm_linear_skew hQT (hX j) (B.sum_mul_X_eq_zero j) y]
    have hcommT : (Q * linearToMatrix (hX j) - linearToMatrix (hX j) * Q)ᵀ =
        Q * linearToMatrix (hX j) - linearToMatrix (hX j) * Q := by
      have hMj := linearToMatrix_transpose_eq_neg (hX j) (B.sum_mul_X_eq_zero j)
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hQT, hMj,
        Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, neg_add_eq_sub]
    rw [h1, hskew_act (B.X j) (B.sum_mul_X_eq_zero j) _ (contDiff_qForm _) x,
      vecFieldAct_qForm_linear_skew hcommT (hX j) (B.sum_mul_X_eq_zero j) x]
  -- Coordinate derivative bounds for lower-order terms
  set CQ : ℝ := ∑ i : ι, ∑ j : ι, |Q i j|
  have hCQ_nn : 0 ≤ CQ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCQi_le : ∀ i : ι, ∑ j : ι, |Q i j| ≤ CQ := fun i ↦
    Finset.single_le_sum (f := fun i' : ι ↦ ∑ j : ι, |Q i' j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have h1st_bound : ∀ (i : ι), ∃ A₁ : ℝ, 0 ≤ A₁ ∧
      ∀ x : ι → ℝ, |coordPartial i V x| ≤ A₁ * ((rSq x) ^ k * Real.sqrt (rSq x)) := fun i ↦ by
    refine ⟨2 * (k : ℝ) * CQ + 2 * CQ, by positivity, fun x ↦ ?_⟩
    have hr_nn := rSq_nonneg x
    have hleib : coordPartial i V x =
        coordPartial i (fun y ↦ (rSq y) ^ k) x * qForm Q x +
          (rSq x) ^ k * coordPartial i (qForm Q) x := by
      change vecFieldAct (fun _ ↦ Pi.single i 1) V x = _
      exact vecFieldAct_mul (fun _ ↦ Pi.single i 1) ((hcont_rk.differentiable (by simp)) x)
        ((hcont_q.differentiable (by simp)) x)
    rw [hleib, coordPartial_qForm hQT i x, coordPartial_rSq_pow i k x]
    have ht2 : |(rSq x) ^ k * (2 * Q.mulVec x i)| ≤ 2 * CQ * ((rSq x) ^ k * Real.sqrt (rSq x)) := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hr_nn k), abs_mul, abs_of_nonneg zero_le_two]
      have hmv := (abs_mulVec_le Q i x).trans
        (mul_le_mul_of_nonneg_right (hCQi_le i) (Real.sqrt_nonneg _))
      nlinarith [pow_nonneg hr_nn k, Real.sqrt_nonneg (rSq x)]
    cases k with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add] at ht2 ⊢
      exact ht2
    | succ m =>
      have ht1 : |2 * ((m + 1 : ℕ) : ℝ) * x i * (rSq x) ^ m * qForm Q x| ≤
          2 * ((m + 1 : ℕ) : ℝ) * CQ * ((rSq x) ^ (m + 1) * Real.sqrt (rSq x)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two,
          abs_of_nonneg (Nat.cast_nonneg (m + 1)), abs_of_nonneg (pow_nonneg hr_nn m)]
        have hxi := abs_le_sqrt_rSq x i
        have hq := abs_qForm_le Q x
        have hpow : (rSq x) ^ m * rSq x = (rSq x) ^ (m + 1) := by ring
        calc 2 * ((m + 1 : ℕ) : ℝ) * |x i| * (rSq x) ^ m * |qForm Q x|
            ≤ 2 * ((m + 1 : ℕ) : ℝ) * Real.sqrt (rSq x) * (rSq x) ^ m * (CQ * rSq x) := by
              gcongr
          _ = 2 * ((m + 1 : ℕ) : ℝ) * CQ * (((rSq x) ^ m * rSq x) * Real.sqrt (rSq x)) := by ring
          _ = 2 * ((m + 1 : ℕ) : ℝ) * CQ * ((rSq x) ^ (m + 1) * Real.sqrt (rSq x)) := by rw [hpow]
      exact (abs_add_le _ _).trans (by linarith)
  have h2nd_bound : ∀ (i : ι), ∃ A₂ : ℝ, 0 ≤ A₂ ∧
      ∀ x : ι → ℝ, |coordPartial i (coordPartial i V) x| ≤ A₂ * (rSq x) ^ k := fun i ↦ by
    have hV1 : coordPartial i V = fun y ↦
        coordPartial i (fun z ↦ (rSq z) ^ k) y * qForm Q y +
          (rSq y) ^ k * (2 * Q.mulVec y i) := by
      ext y
      have hleib : coordPartial i V y =
          coordPartial i (fun z ↦ (rSq z) ^ k) y * qForm Q y +
            (rSq y) ^ k * coordPartial i (qForm Q) y := by
        change vecFieldAct (fun _ ↦ Pi.single i 1) V y = _
        exact vecFieldAct_mul (fun _ ↦ Pi.single i 1) ((hcont_rk.differentiable (by simp)) y)
          ((hcont_q.differentiable (by simp)) y)
      rw [hleib, coordPartial_qForm hQT i y]
    have h2rk : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ι → ℝ,
        |coordPartial i (coordPartial i (fun z ↦ (rSq z) ^ k)) x * qForm Q x| ≤
          C * (rSq x) ^ k := by
      cases k with
      | zero =>
        refine ⟨0, le_rfl, fun x ↦ ?_⟩
        have h0 : coordPartial i (fun z : ι → ℝ ↦ (rSq z) ^ 0) = fun _ ↦ 0 := by
          ext z; simp
        rw [h0]
        simp
      | succ m =>
        have h1f : coordPartial i (fun z : ι → ℝ ↦ (rSq z) ^ (m + 1)) =
            fun z ↦ (2 * ((m + 1 : ℕ) : ℝ)) * (z i * (rSq z) ^ m) := by
          ext z; rw [coordPartial_rSq_pow i (m + 1) z]; ring
        have h2f : ∀ x : ι → ℝ,
            coordPartial i (coordPartial i (fun z : ι → ℝ ↦ (rSq z) ^ (m + 1))) x =
              2 * ((m + 1 : ℕ) : ℝ) *
                ((rSq x) ^ m + x i * coordPartial i (fun z ↦ (rSq z) ^ m) x) := by
          intro x
          rw [h1f]
          have hcm : coordPartial i (fun z ↦ (2 * ((m + 1 : ℕ) : ℝ)) * (z i * (rSq z) ^ m)) x =
              (2 * ((m + 1 : ℕ) : ℝ)) * coordPartial i (fun z ↦ z i * (rSq z) ^ m) x := by
            change vecFieldAct (fun _ ↦ Pi.single i 1) _ x = _
            exact vecFieldAct_const_mul (fun _ ↦ Pi.single i 1) (2 * ((m + 1 : ℕ) : ℝ)) _ x
          rw [hcm]
          let pi : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
          have hprod : coordPartial i (fun z ↦ z i * (rSq z) ^ m) x =
              coordPartial i (fun z ↦ z i) x * (rSq x) ^ m +
                x i * coordPartial i (fun z ↦ (rSq z) ^ m) x := by
            change vecFieldAct (fun _ ↦ Pi.single i 1) (fun z ↦ pi z * (rSq z) ^ m) x = _
            exact vecFieldAct_mul (fun _ ↦ Pi.single i 1)
              pi.differentiableAt
              (((contDiff_rSq.pow m).differentiable (by simp)) x)
          have hxi1 : coordPartial i (fun z : ι → ℝ ↦ z i) x = 1 := by
            simp [coordPartial_eval]
          rw [hprod, hxi1, one_mul]
        refine ⟨2 * ((m + 1 : ℕ) : ℝ) * (1 + 2 * (m : ℝ)) * CQ, by positivity, fun x ↦ ?_⟩
        have hr_nn := rSq_nonneg x
        rw [h2f x]
        have hinner : |(rSq x) ^ m + x i * coordPartial i (fun z ↦ (rSq z) ^ m) x| ≤
            (1 + 2 * (m : ℝ)) * (rSq x) ^ m := by
          cases m with
          | zero => simp
          | succ n =>
            rw [coordPartial_rSq_pow i (n + 1) x]
            have heq : x i * (2 * ((n + 1 : ℕ) : ℝ) * x i * (rSq x) ^ n) =
                2 * ((n + 1 : ℕ) : ℝ) * (x i) ^ 2 * (rSq x) ^ n := by ring
            rw [heq, abs_of_nonneg (by positivity : 0 ≤ (rSq x) ^ (n + 1) +
              2 * ((n + 1 : ℕ) : ℝ) * (x i) ^ 2 * (rSq x) ^ n)]
            have hle : (x i) ^ 2 * (rSq x) ^ n ≤ (rSq x) ^ (n + 1) := by
              calc (x i) ^ 2 * (rSq x) ^ n ≤ rSq x * (rSq x) ^ n :=
                    mul_le_mul_of_nonneg_right (sq_le_rSq x i) (pow_nonneg hr_nn n)
                _ = (rSq x) ^ (n + 1) := by ring
            have hn_nn : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hle hn_nn]
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ))]
        have hq := abs_qForm_le Q x
        calc 2 * ((m + 1 : ℕ) : ℝ) *
              |(rSq x) ^ m + x i * coordPartial i (fun z ↦ (rSq z) ^ m) x| * |qForm Q x|
            ≤ 2 * ((m + 1 : ℕ) : ℝ) * ((1 + 2 * (m : ℝ)) * (rSq x) ^ m) * (CQ * rSq x) := by
              gcongr
          _ = 2 * ((m + 1 : ℕ) : ℝ) * (1 + 2 * (m : ℝ)) * CQ * ((rSq x) ^ m * rSq x) := by ring
          _ = 2 * ((m + 1 : ℕ) : ℝ) * (1 + 2 * (m : ℝ)) * CQ * (rSq x) ^ (m + 1) := by ring
    obtain ⟨C2, hC2_nn, hC2⟩ := h2rk
    refine ⟨C2 + 8 * (k : ℝ) * CQ + 2 * CQ, by positivity, fun x ↦ ?_⟩
    have hr_nn := rSq_nonneg x
    have hV2 : coordPartial i (coordPartial i V) x =
        coordPartial i (coordPartial i (fun z ↦ (rSq z) ^ k)) x * qForm Q x +
          2 * (coordPartial i (fun z ↦ (rSq z) ^ k) x * (2 * Q.mulVec x i)) +
          (rSq x) ^ k * (2 * Q i i) := by
      rw [hV1]
      have hd1 : DifferentiableAt ℝ
          (fun y ↦ coordPartial i (fun z ↦ (rSq z) ^ k) y * qForm Q y) x :=
        ((contDiff_coordPartial i hcont_rk).mul hcont_q).differentiable (by simp) x
      have hd2 : DifferentiableAt ℝ (fun y ↦ (rSq y) ^ k * (2 * Q.mulVec y i)) x := by
        simp_rw [← coordPartial_qForm hQT i]
        exact (hcont_rk.mul (contDiff_coordPartial i hcont_q)).differentiable (by simp) x
      have hadd : coordPartial i (fun y ↦
          coordPartial i (fun z ↦ (rSq z) ^ k) y * qForm Q y + (rSq y) ^ k * (2 * Q.mulVec y i)) x =
          coordPartial i (fun y ↦ coordPartial i (fun z ↦ (rSq z) ^ k) y * qForm Q y) x +
          coordPartial i (fun y ↦ (rSq y) ^ k * (2 * Q.mulVec y i)) x := by
        change vecFieldAct (fun _ ↦ Pi.single i 1) _ x = _
        exact vecFieldAct_add (fun _ ↦ Pi.single i 1) hd1 hd2
      have hp1 : coordPartial i (fun y ↦ coordPartial i (fun z ↦ (rSq z) ^ k) y * qForm Q y) x =
          coordPartial i (coordPartial i (fun z ↦ (rSq z) ^ k)) x * qForm Q x +
            coordPartial i (fun z ↦ (rSq z) ^ k) x * (2 * Q.mulVec x i) := by
        have h := vecFieldAct_mul (fun _ ↦ Pi.single i 1)
          ((contDiff_coordPartial i hcont_rk).differentiable (by simp) x)
          (hcont_q.differentiable (by simp) x)
        change vecFieldAct (fun _ ↦ Pi.single i 1) _ x = _
        rw [h, ← coordPartial_qForm hQT i x]; rfl
      have hp2 : coordPartial i (fun y ↦ (rSq y) ^ k * (2 * Q.mulVec y i)) x =
          coordPartial i (fun z ↦ (rSq z) ^ k) x * (2 * Q.mulVec x i) +
            (rSq x) ^ k * (2 * Q i i) := by
        simp_rw [← coordPartial_qForm hQT i]
        have h := vecFieldAct_mul (fun _ ↦ Pi.single i 1)
          (hcont_rk.differentiable (by simp) x)
          ((contDiff_coordPartial i hcont_q).differentiable (by simp) x)
        change vecFieldAct (fun _ ↦ Pi.single i 1) _ x = _
        rw [h, ← coordPartial_coordPartial_qForm hQT i x]; rfl
      rw [hadd, hp1, hp2]; ring
    rw [hV2]
    have hmid : |2 * (coordPartial i (fun z ↦ (rSq z) ^ k) x * (2 * Q.mulVec x i))| ≤
        8 * (k : ℝ) * CQ * (rSq x) ^ k := by
      cases k with
      | zero => simp
      | succ m =>
        rw [coordPartial_rSq_pow i (m + 1) x]
        have heq : 2 * (2 * ((m + 1 : ℕ) : ℝ) * x i * (rSq x) ^ m * (2 * Q.mulVec x i)) =
            8 * ((m + 1 : ℕ) : ℝ) * (rSq x) ^ m * (x i * Q.mulVec x i) := by ring
        rw [heq, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * ((m + 1 : ℕ) : ℝ)),
          abs_of_nonneg (pow_nonneg hr_nn m), abs_mul]
        have hmv := (abs_mulVec_le Q i x).trans
          (mul_le_mul_of_nonneg_right (hCQi_le i) (Real.sqrt_nonneg _))
        have hsq : Real.sqrt (rSq x) * Real.sqrt (rSq x) = rSq x := Real.mul_self_sqrt hr_nn
        have hprod : |x i| * |Q.mulVec x i| ≤ CQ * rSq x := by
          calc |x i| * |Q.mulVec x i|
              ≤ Real.sqrt (rSq x) * (CQ * Real.sqrt (rSq x)) :=
                mul_le_mul (abs_le_sqrt_rSq x i) hmv (abs_nonneg _) (Real.sqrt_nonneg _)
            _ = CQ * (Real.sqrt (rSq x) * Real.sqrt (rSq x)) := by ring
            _ = CQ * rSq x := by rw [hsq]
        calc 8 * ((m + 1 : ℕ) : ℝ) * (rSq x) ^ m * (|x i| * |Q.mulVec x i|)
            ≤ 8 * ((m + 1 : ℕ) : ℝ) * (rSq x) ^ m * (CQ * rSq x) := by gcongr
          _ = 8 * ((m + 1 : ℕ) : ℝ) * CQ * ((rSq x) ^ m * rSq x) := by ring
          _ = 8 * ((m + 1 : ℕ) : ℝ) * CQ * (rSq x) ^ (m + 1) := by ring
    have hlast : |(rSq x) ^ k * (2 * Q i i)| ≤ 2 * CQ * (rSq x) ^ k := by
      have hQii : |Q i i| ≤ CQ :=
        (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans (hCQi_le i)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hr_nn k), abs_mul, abs_of_nonneg zero_le_two]
      nlinarith [pow_nonneg hr_nn k]
    calc |coordPartial i (coordPartial i (fun z ↦ (rSq z) ^ k)) x * qForm Q x +
            2 * (coordPartial i (fun z ↦ (rSq z) ^ k) x * (2 * Q.mulVec x i)) +
            (rSq x) ^ k * (2 * Q i i)|
        ≤ |coordPartial i (coordPartial i (fun z ↦ (rSq z) ^ k)) x * qForm Q x +
            2 * (coordPartial i (fun z ↦ (rSq z) ^ k) x * (2 * Q.mulVec x i))| +
            |(rSq x) ^ k * (2 * Q i i)| := abs_add_le _ _
      _ ≤ |coordPartial i (coordPartial i (fun z ↦ (rSq z) ^ k)) x * qForm Q x| +
            |2 * (coordPartial i (fun z ↦ (rSq z) ^ k) x * (2 * Q.mulVec x i))| +
            |(rSq x) ^ k * (2 * Q i i)| := by
          have habs := abs_add_le
            (coordPartial i (coordPartial i (fun z ↦ (rSq z) ^ k)) x * qForm Q x)
            (2 * (coordPartial i (fun z ↦ (rSq z) ^ k) x * (2 * Q.mulVec x i)))
          linarith
      _ ≤ (C2 + 8 * (k : ℝ) * CQ + 2 * CQ) * (rSq x) ^ k := by linarith [hC2 x, hmid, hlast]
  -- Assemble the full unscaledGeneratorAt 0 V inequality
  obtain ⟨A₁, hA₁_nn, hA₁⟩ := h1st_bound B.iPlus
  obtain ⟨A₂m, hA₂m_nn, hA₂m⟩ := h2nd_bound B.iMinus
  obtain ⟨A₂p, hA₂p_nn, hA₂p⟩ := h2nd_bound B.iPlus
  set A : ℝ := |B.τExt 0| * A₁ + (B.γTilde / 2) * ((B.TMinus : ℝ) * A₂m + (B.TPlus : ℝ) * A₂p)
  have hγT_nn : 0 ≤ B.γTilde := B.γTilde_pos.le
  have hA_nn : 0 ≤ A := by positivity
  set R₀ : ℝ := max 1 ((4 * A + 1) ^ 2)
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀_nn : 0 ≤ R₀ := zero_le_one.trans hR₀_ge1
  refine ⟨A * (R₀ ^ k * Real.sqrt R₀ + R₀ ^ k), by positivity, fun x ↦ ?_⟩
  have hr_nn := rSq_nonneg x
  -- Key identity: main drift + bulk + OU damping = -(rSq x)^(k+1) + (nonpos term) + remainder
  have hdrift : vecFieldAct (B.driftAt 0) V x =
      vecFieldAct B.A₀ V x + B.τExt 0 * coordPartial B.iPlus V x := by
    have hV_diff : DifferentiableAt ℝ V x := (hcont_rk.mul hcont_q).differentiable (by simp) x
    rw [vecFieldAct_eq_fderiv _ hV_diff, BoundaryLangevinDiffusion.driftAt_apply, map_add, map_smul,
      smul_eq_mul, ← vecFieldAct_eq_fderiv B.A₀ hV_diff, coordPartial_apply,
      hV_diff.lineDeriv_eq_fderiv]
  have hOU_damp : ∀ i : ι,
      -x i * coordPartial i V x ≤ -(rSq x) ^ k * (2 * x i * Q.mulVec x i) := fun i ↦ by
    have hleib : coordPartial i V x =
        coordPartial i (fun y ↦ (rSq y) ^ k) x * qForm Q x +
          (rSq x) ^ k * (2 * Q.mulVec x i) := by
      have h := vecFieldAct_mul (fun _ ↦ Pi.single i 1)
        (hcont_rk.differentiable (by simp) x) (hcont_q.differentiable (by simp) x)
      change vecFieldAct (fun _ ↦ Pi.single i 1) V x = _
      rw [h, ← coordPartial_qForm hQT i x]; rfl
    rw [hleib]
    have hxi_nn : 0 ≤ x i * coordPartial i (fun y ↦ (rSq y) ^ k) x * qForm Q x := by
      cases k with
      | zero => simp
      | succ m =>
        rw [coordPartial_rSq_pow i (m + 1) x]
        have heq : x i * (2 * ((m + 1 : ℕ) : ℝ) * x i * (rSq x) ^ m) * qForm Q x =
            2 * ((m + 1 : ℕ) : ℝ) * (x i) ^ 2 * (rSq x) ^ m * qForm Q x := by ring
        rw [heq]
        have hq0 := hq_nn x
        positivity
    linarith
  have hP_quad : qForm (boundaryProj B * Q + Q * boundaryProj B) x =
      2 * x B.iMinus * Q.mulVec x B.iMinus + 2 * x B.iPlus * Q.mulVec x B.iPlus := by
    have hPQ : x ⬝ᵥ (boundaryProj B * Q).mulVec x =
        x B.iMinus * Q.mulVec x B.iMinus + x B.iPlus * Q.mulVec x B.iPlus := by
      rw [← Matrix.mulVec_mulVec]
      simp only [dotProduct, boundaryProj_mulVec]
      have h1 : ∀ i : ι, x i * (if i = B.iMinus ∨ i = B.iPlus then Q.mulVec x i else 0) =
          (if i = B.iMinus then x i * Q.mulVec x i else 0) +
            (if i = B.iPlus then x i * Q.mulVec x i else 0) := by
        intro i
        by_cases hm : i = B.iMinus
        · subst hm; simp [B.iMinus_ne_iPlus]
        · by_cases hp : i = B.iPlus
          · subst hp; simp [hm]
          · simp [hm, hp]
      simp_rw [h1, Finset.sum_add_distrib]
      simp
    have hQP : x ⬝ᵥ (Q * boundaryProj B).mulVec x = x ⬝ᵥ (boundaryProj B * Q).mulVec x := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
        boundaryProj_transpose B, hQT, dotProduct_comm]
    simp only [qForm, Matrix.add_mulVec, dotProduct_add, hQP, hPQ]
    ring
  have hmain : (rSq x) ^ k * qForm (Q * linearToMatrix hA₀ - linearToMatrix hA₀ * Q) x +
      (B.γ / 2) * ∑ j : κ, (rSq x) ^ k *
        qForm ((Q * linearToMatrix (hX j) - linearToMatrix (hX j) * Q) * linearToMatrix (hX j) -
          linearToMatrix (hX j) * (Q * linearToMatrix (hX j) - linearToMatrix (hX j) * Q)) x -
      (B.γTilde / 2) * (rSq x) ^ k *
        (2 * x B.iMinus * Q.mulVec x B.iMinus + 2 * x B.iPlus * Q.mulVec x B.iPlus) =
      -(rSq x) ^ (k + 1) := by
    have hLval : qForm (lyapunovMatrixOp B hA₀ hX Q) x = -rSq x := by
      rw [hLQ]
      simp [qForm, rSq, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]
    have hexp : qForm (lyapunovMatrixOp B hA₀ hX Q) x =
        qForm (Q * linearToMatrix hA₀ - linearToMatrix hA₀ * Q) x +
        (B.γ / 2) * ∑ j : κ,
          qForm ((Q * linearToMatrix (hX j) - linearToMatrix (hX j) * Q) * linearToMatrix (hX j) -
            linearToMatrix (hX j) * (Q * linearToMatrix (hX j) - linearToMatrix (hX j) * Q)) x -
        (B.γTilde / 2) * (2 * x B.iMinus * Q.mulVec x B.iMinus +
          2 * x B.iPlus * Q.mulVec x B.iPlus) := by
      rw [← hP_quad]
      simp only [qForm, lyapunovMatrixOp, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.sum_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_sum,
        smul_eq_mul]
    have hmul : (rSq x) ^ k * qForm (lyapunovMatrixOp B hA₀ hX Q) x = -(rSq x) ^ (k + 1) := by
      rw [hLval]; ring
    rw [hexp, mul_sub, mul_add, mul_left_comm ((rSq x) ^ k) (B.γ / 2), Finset.mul_sum] at hmul
    linarith
  have hgen_le : B.unscaledGeneratorAt 0 V x ≤
      -(rSq x) ^ (k + 1) + A * ((rSq x) ^ k * Real.sqrt (rSq x) + (rSq x) ^ k) := by
    rw [BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, hdrift, hA0_V]
    simp_rw [hXk_V, coordOrnsteinUhlenbeck_apply]
    have h1 : B.τExt 0 * coordPartial B.iPlus V x ≤
        |B.τExt 0| * A₁ * ((rSq x) ^ k * Real.sqrt (rSq x)) := by
      calc B.τExt 0 * coordPartial B.iPlus V x
          ≤ |B.τExt 0 * coordPartial B.iPlus V x| := le_abs_self _
        _ = |B.τExt 0| * |coordPartial B.iPlus V x| := abs_mul _ _
        _ ≤ |B.τExt 0| * (A₁ * ((rSq x) ^ k * Real.sqrt (rSq x))) :=
          mul_le_mul_of_nonneg_left (hA₁ x) (abs_nonneg _)
        _ = |B.τExt 0| * A₁ * ((rSq x) ^ k * Real.sqrt (rSq x)) := by ring
    have h2m : (B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus V) x ≤
        (B.TMinus : ℝ) * A₂m * (rSq x) ^ k := by
      have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hA₂m x))
        (NNReal.coe_nonneg B.TMinus)
      linarith
    have h2p : (B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus V) x ≤
        (B.TPlus : ℝ) * A₂p * (rSq x) ^ k := by
      have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hA₂p x))
        (NNReal.coe_nonneg B.TPlus)
      linarith
    have hdm := hOU_damp B.iMinus
    have hdp := hOU_damp B.iPlus
    have hγT_nn : 0 ≤ B.γTilde / 2 := div_nonneg B.γTilde_pos.le zero_le_two
    have hou_le : (B.γTilde / 2) *
        (((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus V) x -
          x B.iMinus * coordPartial B.iMinus V x) +
         ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus V) x -
          x B.iPlus * coordPartial B.iPlus V x)) ≤
        (B.γTilde / 2) * (((B.TMinus : ℝ) * A₂m + (B.TPlus : ℝ) * A₂p) * (rSq x) ^ k) -
          (B.γTilde / 2) * (rSq x) ^ k *
            (2 * x B.iMinus * Q.mulVec x B.iMinus + 2 * x B.iPlus * Q.mulVec x B.iPlus) := by
      have hinner : ((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus V) x -
          x B.iMinus * coordPartial B.iMinus V x) +
         ((B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus V) x -
          x B.iPlus * coordPartial B.iPlus V x) ≤
          ((B.TMinus : ℝ) * A₂m + (B.TPlus : ℝ) * A₂p) * (rSq x) ^ k -
          (rSq x) ^ k *
            (2 * x B.iMinus * Q.mulVec x B.iMinus + 2 * x B.iPlus * Q.mulVec x B.iPlus) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hinner hγT_nn
      linarith
    have hrem : |B.τExt 0| * A₁ * ((rSq x) ^ k * Real.sqrt (rSq x)) +
        (B.γTilde / 2) * (((B.TMinus : ℝ) * A₂m + (B.TPlus : ℝ) * A₂p) * (rSq x) ^ k) ≤
        A * ((rSq x) ^ k * Real.sqrt (rSq x) + (rSq x) ^ k) := by
      have hsq_nn : 0 ≤ (rSq x) ^ k * Real.sqrt (rSq x) :=
        mul_nonneg (pow_nonneg (rSq_nonneg x) k) (Real.sqrt_nonneg _)
      have hpk_nn : 0 ≤ (rSq x) ^ k := pow_nonneg (rSq_nonneg x) k
      have h1' : 0 ≤ |B.τExt 0| * A₁ * (rSq x) ^ k := by positivity
      have h2' : 0 ≤ (B.γTilde / 2) * ((B.TMinus : ℝ) * A₂m + (B.TPlus : ℝ) * A₂p) *
          ((rSq x) ^ k * Real.sqrt (rSq x)) := by positivity
      dsimp only [A]; linarith
    linarith
  -- Split rSq x ≤ R₀ vs R₀ < rSq x
  by_cases hle : rSq x ≤ R₀
  · have hpow : (rSq x) ^ k ≤ R₀ ^ k := pow_le_pow_left₀ (rSq_nonneg x) hle k
    have hsqrt : Real.sqrt (rSq x) ≤ Real.sqrt R₀ := Real.sqrt_le_sqrt hle
    have hprod : (rSq x) ^ k * Real.sqrt (rSq x) ≤ R₀ ^ k * Real.sqrt R₀ :=
      mul_le_mul hpow hsqrt (Real.sqrt_nonneg _) (pow_nonneg hR₀_nn k)
    have hrem_le : A * ((rSq x) ^ k * Real.sqrt (rSq x) + (rSq x) ^ k) ≤
        A * (R₀ ^ k * Real.sqrt R₀ + R₀ ^ k) :=
      mul_le_mul_of_nonneg_left (add_le_add hprod hpow) hA_nn
    have hlead : -(rSq x) ^ (k + 1) ≤ -(1 / 2 : ℝ) * (rSq x) ^ (k + 1) := by
      nlinarith [pow_nonneg (rSq_nonneg x) (k + 1)]
    linarith
  · push Not at hle
    have hgt1 : 1 < rSq x := hR₀_ge1.trans_lt hle
    have hsqrt_gt1 : 1 ≤ Real.sqrt (rSq x) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hgt1.le
    have hsqrt_gt : 4 * A + 1 < Real.sqrt (rSq x) := by
      have h4 : (4 * A + 1) ^ 2 < rSq x := (le_max_right _ _).trans_lt hle
      have h4_nn : 0 ≤ 4 * A + 1 := by positivity
      rw [← Real.sqrt_sq h4_nn]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h4
    have habsorb : A * ((rSq x) ^ k * Real.sqrt (rSq x) + (rSq x) ^ k) ≤
        (1 / 2 : ℝ) * (rSq x) ^ (k + 1) := by
      have h1 : (rSq x) ^ k ≤ (rSq x) ^ k * Real.sqrt (rSq x) :=
        le_mul_of_one_le_right (pow_nonneg (rSq_nonneg x) k) hsqrt_gt1
      have h2 : 2 * A * Real.sqrt (rSq x) ≤ (1 / 2 : ℝ) * rSq x := by
        have hsq : Real.sqrt (rSq x) * Real.sqrt (rSq x) = rSq x :=
          Real.mul_self_sqrt (rSq_nonneg x)
        nlinarith [Real.sqrt_nonneg (rSq x)]
      calc A * ((rSq x) ^ k * Real.sqrt (rSq x) + (rSq x) ^ k)
          ≤ A * (2 * ((rSq x) ^ k * Real.sqrt (rSq x))) := by
            gcongr; linarith
        _ = (rSq x) ^ k * (2 * A * Real.sqrt (rSq x)) := by ring
        _ ≤ (rSq x) ^ k * ((1 / 2 : ℝ) * rSq x) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (rSq_nonneg x) k)
        _ = (1 / 2 : ℝ) * (rSq x) ^ (k + 1) := by ring
    have hD_nn : 0 ≤ A * (R₀ ^ k * Real.sqrt R₀ + R₀ ^ k) := by positivity
    linarith

/-- All-order polynomial Lyapunov family for hypoelliptic linear-bulk Langevin diffusions:
there exist a positive-definite quadratic form $V_0(x) = x \cdot Q x$ (smooth, coercively
bounded below by $\mu \sum_i x_i^2$) and constants $D_k \ge 0$ such that
$L_0^{(0)} ((\sum_i x_i^2)^k V_0) (x) \le -\frac{1}{2} (\sum_i x_i^2)^{k+1} + D_k$. -/
theorem BoundaryLangevinDiffusion.exists_poly_lyapunov {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∃ (Q : Matrix ι ι ℝ) (μ : ℝ), Qᵀ = Q ∧ 0 < μ ∧
      ContDiff ℝ ∞ (fun x : ι → ℝ ↦ x ⬝ᵥ Q.mulVec x) ∧
      (∀ x : ι → ℝ, μ * (∑ i : ι, (x i) ^ 2) ≤ x ⬝ᵥ Q.mulVec x) ∧
      ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧
        ∀ x : ι → ℝ,
          B.unscaledGeneratorAt 0
              (fun y ↦ (∑ i : ι, (y i) ^ 2) ^ k * (y ⬝ᵥ Q.mulVec y)) x ≤
            -(1 / 2 : ℝ) * (∑ i : ι, (x i) ^ 2) ^ (k + 1) + D := by
  obtain ⟨Q, μ, hQT, hμ_pos, hray, hbd⟩ := exists_poly_lyapunov_bound B hA₀ hX
  have hr : ∀ y : ι → ℝ, rSq y = ∑ i : ι, (y i) ^ 2 := fun y ↦ by
    simp [rSq, dotProduct, sq]
  refine ⟨Q, μ, hQT, hμ_pos, contDiff_qForm Q, fun x ↦ ?_, fun k ↦ ?_⟩
  · simpa [hr x, qForm] using hray x
  · obtain ⟨D, hD_nn, hD⟩ := hbd k
    refine ⟨D, hD_nn, fun x ↦ ?_⟩
    have hfun : (fun y : ι → ℝ ↦ (∑ i : ι, (y i) ^ 2) ^ k * (y ⬝ᵥ Q.mulVec y)) =
        fun y ↦ (rSq y) ^ k * qForm Q y := by
      ext y; simp [hr y, qForm]
    rw [hfun, ← hr x]
    exact hD x

end PolynomialLyapunov

section PositiveMaximumPrinciple

private lemma deriv_deriv_nonpos_of_isMax {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hmax : ∀ t : ℝ, g t ≤ g 0) : deriv (deriv g) 0 ≤ 0 := by
  have hd1 : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hg'c : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hd2 : Differentiable ℝ (deriv g) := hg'c.differentiable one_ne_zero
  have hloc : IsLocalMax g 0 := Filter.Eventually.of_forall hmax
  have hg'0 : deriv g 0 = 0 := hloc.deriv_eq_zero
  by_contra hpos
  push Not at hpos
  have hhas : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := (hd2 0).hasDerivAt
  have htend : Tendsto (fun t : ℝ ↦ (t - 0)⁻¹ * (deriv g t - deriv g 0)) (𝓝[≠] 0)
      (𝓝 (deriv (deriv g) 0)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hhas
    have hfun : slope (deriv g) 0 = fun t : ℝ ↦ (t - 0)⁻¹ * (deriv g t - deriv g 0) := by
      ext t; simp [slope_def_field, div_eq_inv_mul]
    rwa [hfun] at hs
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < (t - 0)⁻¹ * (deriv g t - deriv g 0) :=
    htend.eventually (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  have hstrict : ∀ t ∈ Set.Ioo (0 : ℝ) δ, 0 < deriv g t := fun t ht ↦ by
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
    have hq := hδ hdist ht.1.ne'
    rw [sub_zero, hg'0, sub_zero] at hq
    have := mul_pos ht.1 hq
    rwa [← mul_assoc, mul_inv_cancel₀ ht.1.ne', one_mul] at this
  have hinc : StrictMonoOn g (Set.Icc 0 (δ / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2)) hd1.continuous.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht
      exact hstrict t ⟨ht.1, ht.2.trans (half_lt_self hδ_pos)⟩
  have hlt : g 0 < g (δ / 2) :=
    hinc (Set.left_mem_Icc.mpr (by positivity)) (Set.right_mem_Icc.mpr (by positivity))
      (half_pos hδ_pos)
  linarith [hmax (δ / 2)]

private lemma vecFieldAct_self_nonpos_of_isMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {φ : E → ℝ} {x₀ : E} (hV : ContDiff ℝ 1 V) (hφ : ContDiff ℝ 2 φ)
    (hmax : ∀ x : E, φ x ≤ φ x₀) :
    vecFieldAct V (vecFieldAct V φ) x₀ ≤ 0 := by
  have hdφ : Differentiable ℝ φ := hφ.differentiable two_ne_zero
  have hdV : Differentiable ℝ V := hV.differentiable one_ne_zero
  have hdfφ : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hf0 : fderiv ℝ φ x₀ = 0 := IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall hmax)
  have hVφ : vecFieldAct V φ = fun y ↦ fderiv ℝ φ y (V y) :=
    funext fun y ↦ vecFieldAct_eq_fderiv V (hdφ y)
  have hVV : vecFieldAct V (vecFieldAct V φ) x₀ =
      fderiv ℝ (fderiv ℝ φ) x₀ (V x₀) (V x₀) := by
    rw [hVφ, vecFieldAct_eq_fderiv V ((hdfφ x₀).clm_apply (hdV x₀)),
      fderiv_clm_apply (hdfφ x₀) (hdV x₀)]
    simp [hf0]
  set v : E := V x₀
  set g : ℝ → ℝ := fun t ↦ φ (x₀ + t • v)
  have hline : ContDiff ℝ 2 (fun t : ℝ ↦ x₀ + t • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg : ContDiff ℝ 2 g := hφ.comp hline
  have hg' : deriv g = fun t ↦ fderiv ℝ φ (x₀ + t • v) v := by
    ext t
    have hL : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
    exact ((hdφ (x₀ + t • v)).hasFDerivAt.comp_hasDerivAt t hL).deriv
  have hg'' : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ φ) x₀ v v := by
    rw [hg']
    have hL : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
    have h1 : HasFDerivAt (fun y ↦ fderiv ℝ φ y v)
        ((fderiv ℝ (fderiv ℝ φ) x₀).flip v) (x₀ + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact (hdfφ x₀).hasFDerivAt.clm_apply (hasFDerivAt_const v x₀) |>.congr_fderiv (by
        ext w; simp)
    have h2 := h1.comp_hasDerivAt (0 : ℝ) hL
    simpa [Function.comp_def, ContinuousLinearMap.flip_apply] using h2.deriv
  rw [hVV, ← hg'']
  exact deriv_deriv_nonpos_of_isMax hg fun t ↦ by
    change φ (x₀ + t • v) ≤ φ (x₀ + (0 : ℝ) • v)
    simpa only [zero_smul, add_zero] using hmax (x₀ + t • v)

/-- Positive maximum principle for `B.unscaledGeneratorAt 0`: at any global maximum $x_0$ of
$\varphi \in C^2(\iota \to \mathbb{R})$, $(L_0^{(0)} \varphi)(x_0) \le 0$. -/
theorem BoundaryLangevinDiffusion.unscaledGeneratorAt_nonpos_of_isMax {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) {φ : (ι → ℝ) → ℝ} {x₀ : ι → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hmax : ∀ x : ι → ℝ, φ x ≤ φ x₀) :
    B.unscaledGeneratorAt 0 φ x₀ ≤ 0 := by
  have hf0 : fderiv ℝ φ x₀ = 0 := IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall hmax)
  have hdφ : DifferentiableAt ℝ φ x₀ := (hφ.differentiable two_ne_zero) x₀
  have h1st : ∀ V : (ι → ℝ) → (ι → ℝ), vecFieldAct V φ x₀ = 0 := fun V ↦ by
    rw [vecFieldAct_eq_fderiv V hdφ, hf0]; simp
  have hcp : ∀ i : ι, coordPartial i φ x₀ = 0 := fun i ↦ by
    change vecFieldAct (fun _ ↦ Pi.single i 1) φ x₀ = 0
    exact h1st (fun _ ↦ Pi.single i 1)
  have hcp2 : ∀ i : ι, coordPartial i (coordPartial i φ) x₀ ≤ 0 := fun i ↦ by
    change vecFieldAct (fun _ ↦ Pi.single i 1) (vecFieldAct (fun _ ↦ Pi.single i 1) φ) x₀ ≤ 0
    exact vecFieldAct_self_nonpos_of_isMax (V := fun _ ↦ Pi.single i 1) contDiff_const hφ hmax
  have hbulk : ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) φ) x₀ ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦
      vecFieldAct_self_nonpos_of_isMax ((B.contDiff_X k).of_le (by simp)) hφ hmax
  rw [BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, h1st (B.driftAt 0), zero_add,
    coordOrnsteinUhlenbeck_apply, coordOrnsteinUhlenbeck_apply, hcp B.iMinus, hcp B.iPlus,
    mul_zero, mul_zero, sub_zero, sub_zero]
  have h1 : (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) φ) x₀ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg B.γ_nonneg zero_le_two) hbulk
  have h2 : (B.γTilde / 2) *
      ((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus φ) x₀ +
       (B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus φ) x₀) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg B.γTilde_pos.le zero_le_two)
      (add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg _) (hcp2 B.iMinus))
        (mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg _) (hcp2 B.iPlus)))
  linarith

end PositiveMaximumPrinciple

end ProbabilityTheory
