/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.CommutantInjectivity
public import PaperLib.Analysis.OperatorAlgebraClassification.TraceClass
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Halmos Dilation and Powers–Størmer Trace Norm Bounds

Given a positive trace-one operator `G : E →L[ℂ] E` and a contraction `L : E →L[ℂ] E` nearly
preserving `G` in trace norm (`‖L^* G L - G‖₁ ≤ ε_L`), this module constructs the 2×2 Halmos
unitary dilation `U` of `L` on `Hn E 2`, bounds `‖U^* (G ⊕ 0) U - (G ⊕ 0)‖₁`, and proves
`∑ i i', |lam i - lam i'| * ‖⟪e i, L (e i')⟫‖^2 ≤ 2 √(2 ε_L + 2 √ε_L)`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace VonNeumannAlgebra

namespace TraceDilationDetail

open TraceClassDetail

section BasicHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma trace_eq_sum_inner {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) :
    LinearMap.trace ℂ E T.toLinearMap = ∑ i : ι, ⟪b i, T (b i)⟫_ℂ :=
  LinearMap.trace_eq_sum_inner T.toLinearMap b

lemma trOp_top_eq_trace {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] (S : K →L[ℂ] K) (F : FinRankSA K) :
    trOp S F = LinearMap.trace ℂ K (S * F.op).toLinearMap := by
  have h1 := trOp_eq_trOn S F (V := ⊤) le_top
  rw [h1, trOn, restrictOp, LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  congr 1
  have hid : (⊤ : Submodule ℂ K).subtype.comp
      (⊤ : Submodule ℂ K).orthogonalProjectionOnto.toLinearMap = LinearMap.id := by
    ext x
    change ((⊤ : Submodule ℂ K).starProjection x) = x
    rw [Submodule.starProjection_top]
    rfl
  rw [hid, LinearMap.comp_id]

/-- Explicit $2 \times 2$ block matrix helper. -/
def fin2Mat {A : Type*} (a00 a01 a10 a11 : A) : Fin 2 → Fin 2 → A :=
  fun i j ↦ if i = 0 then (if j = 0 then a00 else a01) else (if j = 0 then a10 else a11)

@[simp] lemma fin2Mat_00 {A : Type*} (a00 a01 a10 a11 : A) :
    fin2Mat a00 a01 a10 a11 0 0 = a00 := rfl

@[simp] lemma fin2Mat_01 {A : Type*} (a00 a01 a10 a11 : A) :
    fin2Mat a00 a01 a10 a11 0 1 = a01 := rfl

@[simp] lemma fin2Mat_10 {A : Type*} (a00 a01 a10 a11 : A) :
    fin2Mat a00 a01 a10 a11 1 0 = a10 := rfl

@[simp] lemma fin2Mat_11 {A : Type*} (a00 a01 a10 a11 : A) :
    fin2Mat a00 a01 a10 a11 1 1 = a11 := rfl

lemma fin2Mat_ext {A : Type*} {M₁ M₂ : Fin 2 → Fin 2 → A}
    (h00 : M₁ 0 0 = M₂ 0 0) (h01 : M₁ 0 1 = M₂ 0 1)
    (h10 : M₁ 1 0 = M₂ 1 0) (h11 : M₁ 1 1 = M₂ 1 1) : M₁ = M₂ := by
  funext i j; fin_cases i <;> fin_cases j <;> assumption

lemma matrixOp_fin2Mat_mul (a00 a01 a10 a11 b00 b01 b10 b11 : E →L[ℂ] E) :
    matrixOp (fin2Mat a00 a01 a10 a11) * matrixOp (fin2Mat b00 b01 b10 b11) =
      matrixOp (fin2Mat (a00 * b00 + a01 * b10) (a00 * b01 + a01 * b11)
        (a10 * b00 + a11 * b10) (a10 * b01 + a11 * b11)) := by
  rw [← matrixOp_mul]; congr 1; apply fin2Mat_ext <;> simp [Fin.sum_univ_two, fin2Mat]

lemma matrixOp_fin2Mat_star [CompleteSpace E] (a00 a01 a10 a11 : E →L[ℂ] E) :
    star (matrixOp (fin2Mat a00 a01 a10 a11)) =
      matrixOp (fin2Mat (star a00) (star a10) (star a01) (star a11)) := by
  rw [← matrixOp_star]; congr 1; apply fin2Mat_ext <;> simp [fin2Mat]

lemma matrixOp_fin2Mat_one :
    matrixOp (fin2Mat (1 : E →L[ℂ] E) 0 0 1) = 1 := by
  rw [← matrixOp_one]; congr 1; apply fin2Mat_ext <;> simp [fin2Mat]

lemma matrixOp_fin2Mat_diag_nonneg [CompleteSpace E] {A B : E →L[ℂ] E}
    (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ matrixOp (fin2Mat A 0 0 B) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  have hA' := (ContinuousLinearMap.isPositive_iff' A).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA)
  have hB' := (ContinuousLinearMap.isPositive_iff' B).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hB)
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsSelfAdjoint, matrixOp_fin2Mat_star, hA'.1.star_eq, hB'.1.star_eq, star_zero]
  · change 0 ≤ ⟪matrixOp (fin2Mat A 0 0 B) x, x⟫_ℂ
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [matrixOp_apply, Fin.sum_univ_two, fin2Mat_00, fin2Mat_01, fin2Mat_10, fin2Mat_11,
      zero_apply, add_zero, zero_add]
    exact add_nonneg (hA'.2 (x 0)) (hB'.2 (x 1))

lemma halmos_unitary_dilation [CompleteSpace E] (L : E →L[ℂ] E) (hL : ‖L‖ ≤ 1) :
    let D₁ : E →L[ℂ] E := CFC.sqrt (1 - L * star L)
    let D₂ : E →L[ℂ] E := CFC.sqrt (1 - star L * L)
    let U : Hn E 2 →L[ℂ] Hn E 2 := matrixOp (fin2Mat L D₁ D₂ (-star L))
    D₁ * D₁ = 1 - L * star L ∧ D₂ * D₂ = 1 - star L * L ∧
      star D₁ = D₁ ∧ star D₂ = D₂ ∧ star U * U = 1 ∧ U * star U = 1 := by
  have hLLs : 0 ≤ 1 - L * star L := by
    rw [sub_nonneg]
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg (L * star L) (mul_star_self_nonneg L)).mp ?_
    rw [CStarRing.norm_self_mul_star]; nlinarith [norm_nonneg L]
  have hLsL : 0 ≤ 1 - star L * L := by
    rw [sub_nonneg]
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg (star L * L) (star_mul_self_nonneg L)).mp ?_
    rw [CStarRing.norm_star_mul_self]; nlinarith [norm_nonneg L]
  let D₁ : E →L[ℂ] E := CFC.sqrt (1 - L * star L)
  let D₂ : E →L[ℂ] E := CFC.sqrt (1 - star L * L)
  have hD₁_nn : 0 ≤ D₁ := CFC.sqrt_nonneg _
  have hD₂_nn : 0 ≤ D₂ := CFC.sqrt_nonneg _
  have hD₁_sa : star D₁ = D₁ := hD₁_nn.isSelfAdjoint.star_eq
  have hD₂_sa : star D₂ = D₂ := hD₂_nn.isSelfAdjoint.star_eq
  have hD₁_sq : D₁ * D₁ = 1 - L * star L := CFC.sqrt_mul_sqrt_self _ hLLs
  have hD₂_sq : D₂ * D₂ = 1 - star L * L := CFC.sqrt_mul_sqrt_self _ hLsL
  have hinter : D₁ * L = L * D₂ := by
    let P : Hn E 2 →L[ℂ] Hn E 2 := matrixOp (fin2Mat (1 - L * star L) 0 0 (1 - star L * L))
    let Q : Hn E 2 →L[ℂ] Hn E 2 := matrixOp (fin2Mat D₁ 0 0 D₂)
    let R : Hn E 2 →L[ℂ] Hn E 2 := matrixOp (fin2Mat 0 L 0 0)
    have hQ_eq : CFC.sqrt P = Q := by
      rw [CFC.sqrt_eq_iff P Q (matrixOp_fin2Mat_diag_nonneg hLLs hLsL)
        (matrixOp_fin2Mat_diag_nonneg hD₁_nn hD₂_nn)]
      simp only [Q, P, matrixOp_fin2Mat_mul, mul_zero, zero_mul, add_zero, zero_add,
        hD₁_sq, hD₂_sq]
    have hPR : Commute P R := by
      rw [commute_iff_eq]
      simp only [P, R, matrixOp_fin2Mat_mul, mul_zero, zero_mul, add_zero, zero_add]
      congr 1; apply fin2Mat_ext <;> simp [mul_sub, sub_mul, mul_assoc]
    have hQR : Commute Q R := by
      rw [← hQ_eq]; change Commute (cfcₙ NNReal.sqrt P) R; exact hPR.cfcₙ_nnreal NNReal.sqrt
    have hentry := congrArg (fun T : Hn E 2 →L[ℂ] Hn E 2 ↦ T.piLpEntry 0 1) hQR.eq
    simpa [Q, R, matrixOp_fin2Mat_mul, mul_zero, zero_mul, add_zero, zero_add,
      piLpEntry_matrixOp, fin2Mat_01] using hentry
  have hinter_star : star L * D₁ = D₂ * star L := by
    simpa [star_mul, hD₁_sa, hD₂_sa] using congrArg star hinter
  refine ⟨hD₁_sq, hD₂_sq, hD₁_sa, hD₂_sa, ?_, ?_⟩
  · rw [matrixOp_fin2Mat_star, matrixOp_fin2Mat_mul, star_neg, star_star, hD₁_sa, hD₂_sa]
    have h00 : star L * L + D₂ * D₂ = 1 := by rw [hD₂_sq]; abel
    have h01 : star L * D₁ + D₂ * -star L = 0 := by rw [mul_neg, hinter_star, add_neg_cancel]
    have h10 : D₁ * L + -L * D₂ = 0 := by rw [neg_mul, hinter, add_neg_cancel]
    have h11 : D₁ * D₁ + -L * -star L = 1 := by rw [hD₁_sq, neg_mul_neg]; abel
    rw [h00, h01, h10, h11, matrixOp_fin2Mat_one]
  · rw [matrixOp_fin2Mat_star, matrixOp_fin2Mat_mul, star_neg, star_star, hD₁_sa, hD₂_sa]
    have h00 : L * star L + D₁ * D₁ = 1 := by rw [hD₁_sq]; abel
    have h01 : L * D₂ + D₁ * -L = 0 := by rw [mul_neg, ← hinter, add_neg_cancel]
    have h10 : D₂ * star L + -star L * D₁ = 0 := by rw [neg_mul, hinter_star, add_neg_cancel]
    have h11 : D₂ * D₂ + -star L * -L = 1 := by rw [hD₂_sq, neg_mul_neg]; abel
    rw [h00, h01, h10, h11, matrixOp_fin2Mat_one]

/-- Embed into the first direct summand of `Hn E 2`. -/
def lift0 (x : E) : Hn E 2 := PiLp.single 2 (0 : Fin 2) x

/-- Embed into the second direct summand of `Hn E 2`. -/
def lift1 (x : E) : Hn E 2 := PiLp.single 2 (1 : Fin 2) x

lemma lift0_inner (x y : E) : ⟪lift0 x, lift0 y⟫_ℂ = ⟪x, y⟫_ℂ := by
  simp [lift0, PiLp.inner_apply, Fin.sum_univ_two]

lemma lift1_inner (x y : E) : ⟪lift1 x, lift1 y⟫_ℂ = ⟪x, y⟫_ℂ := by
  simp [lift1, PiLp.inner_apply, Fin.sum_univ_two]

lemma lift0_norm (x : E) : ‖lift0 x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), lift0_inner]

lemma lift1_norm (x : E) : ‖lift1 x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), lift1_inner]

lemma matrixOp_fin2Mat_apply_lift0 (a00 a01 a10 a11 : E →L[ℂ] E) (x : E) :
    matrixOp (fin2Mat a00 a01 a10 a11) (lift0 x) = lift0 (a00 x) + lift1 (a10 x) := by
  ext i
  fin_cases i <;> simp [lift0, lift1, matrixOp_apply, Fin.sum_univ_two, fin2Mat, PiLp.single_apply]

lemma matrixOp_fin2Mat_apply_lift1 (a00 a01 a10 a11 : E →L[ℂ] E) (x : E) :
    matrixOp (fin2Mat a00 a01 a10 a11) (lift1 x) = lift0 (a01 x) + lift1 (a11 x) := by
  ext i
  fin_cases i <;> simp [lift0, lift1, matrixOp_apply, Fin.sum_univ_two, fin2Mat, PiLp.single_apply]

/-- Doubled orthonormal basis on `Hn E 2` induced by an orthonormal basis of `E`. -/
noncomputable def doubledBasis {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ E) :
    OrthonormalBasis (Fin n ⊕ Fin n) ℂ (Hn E 2) :=
  OrthonormalBasis.mk
    (v := fun idx ↦ match idx with | Sum.inl i => lift0 (e i) | Sum.inr i => lift1 (e i))
    (by
      rw [orthonormal_iff_ite]
      rintro (i | i) (j | j)
      · simp [lift0_inner, orthonormal_iff_ite.mp e.orthonormal]
      · simp [lift0, lift1, PiLp.inner_apply, Fin.sum_univ_two]
      · simp [lift0, lift1, PiLp.inner_apply, Fin.sum_univ_two]
      · simp [lift1_inner, orthonormal_iff_ite.mp e.orthonormal])
    (by
      intro x _
      have hx : x = ∑ i : Fin n, ⟪e i, x 0⟫_ℂ • lift0 (e i) +
          ∑ i : Fin n, ⟪e i, x 1⟫_ℂ • lift1 (e i) := by
        ext k
        fin_cases k
        · have h0 : ∑ i : Fin n, ⟪e i, x 0⟫_ℂ • e i = x 0 := e.sum_repr' (x 0)
          simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
            PiLp.smul_apply, lift0, lift1, PiLp.single_apply]
          simpa [Finset.sum_apply] using (congrArg (fun v : E ↦ (v : E)) h0).symm
        · have h1 : ∑ i : Fin n, ⟪e i, x 1⟫_ℂ • e i = x 1 := e.sum_repr' (x 1)
          simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
            PiLp.smul_apply, lift0, lift1, PiLp.single_apply]
          simpa [Finset.sum_apply] using (congrArg (fun v : E ↦ (v : E)) h1).symm
      rw [hx]
      exact Submodule.add_mem _
        (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
        (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩)))

lemma fin2Mat_01_sa [CompleteSpace E] {G L D₁ : E →L[ℂ] E}
    (hG_sa : IsSelfAdjoint G) (hD₁_sa : star D₁ = D₁) :
    IsSelfAdjoint (matrixOp (fin2Mat 0 (star L * G * D₁) (D₁ * G * L) 0)) := by
  rw [IsSelfAdjoint, matrixOp_fin2Mat_star]
  congr 1
  apply fin2Mat_ext <;> simp [star_mul, hD₁_sa, hG_sa.star_eq, mul_assoc]

end BasicHelpers

section TraceNormDilation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
lemma nonneg_of_eigenbasis {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ E) (lam : Fin n → ℝ)
    (hlam_nn : ∀ i, 0 ≤ lam i) {G : E →L[ℂ] E} (hG_eig : ∀ i, G (e i) = (lam i : ℂ) • e i)
    (hG_sa : IsSelfAdjoint G) : 0 ≤ G := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨hG_sa, fun y ↦ ?_⟩
  change 0 ≤ ⟪G y, y⟫_ℂ
  have hadj : ⟪G y, y⟫_ℂ = ⟪y, G y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hG_sa.star_eq]
  have hval : ⟪y, G y⟫_ℂ = ((∑ a : Fin n, lam a * ‖⟪e a, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [← e.sum_repr' y]
    rw [map_sum, sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single a]
    · rw [map_smul, hG_eig a, inner_smul_left, inner_smul_right, inner_smul_right,
        (orthonormal_iff_ite.mp e.orthonormal a a)]
      simp only [↓reduceIte, mul_one]
      rw [← mul_assoc, mul_comm (starRingEnd ℂ ⟪e a, y⟫_ℂ), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast; ring
    · intro b _ hba
      rw [map_smul, hG_eig b, inner_smul_left, inner_smul_right, inner_smul_right,
        (orthonormal_iff_ite.mp e.orthonormal a b)]
      simp [hba.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hadj, hval, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.sum_nonneg fun a _ ↦ mul_nonneg (hlam_nn a) (sq_nonneg _), rfl⟩

lemma trNorm_sum_le {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {ι : Type*} (s : Finset ι) (f : ι → FinRankSA K) :
    trNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, trNorm (f i) := by
  obtain ⟨S, hS1, hStr⟩ := exists_signOp (∑ i ∈ s, f i)
  have h1 : trNorm (∑ i ∈ s, f i) = ‖trOp S (∑ i ∈ s, f i)‖ := by
    rw [hStr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (trNorm_nonneg _)]
  rw [h1, trOp_sum_right]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  calc ‖trOp S (f i)‖ ≤ ‖S‖ * trNorm (f i) := norm_trOp_le S (f i)
    _ ≤ 1 * trNorm (f i) := mul_le_mul_of_nonneg_right hS1 (trNorm_nonneg _)
    _ = trNorm (f i) := one_mul _

omit [FiniteDimensional ℂ E] in
lemma trNorm_fin2Mat_00_le (B : FinRankSA E) (T00 : FinRankSA (Hn E 2))
    (hT00 : T00.op = matrixOp (fin2Mat B.op 0 0 0)) :
    trNorm T00 ≤ trNorm B := by
  let hb := restrictOp_isSymmetric B
  let r := Module.finrank ℂ (LinearMap.range B.op.toLinearMap)
  let f : Fin r → E := fun i ↦ (hb.eigenvectorBasis rfl i : E)
  let μ : Fin r → ℝ := fun i ↦ hb.eigenvalues rfl i
  have hT00_eq : T00 = ∑ i : Fin r, μ i • rankOneSelf (lift0 (f i)) := by
    apply FinRankSA.ext
    rw [finset_sum_op]
    have hB_sum := op_eq_sum_rankOne_eigenvalues B
    ext v k
    fin_cases k
    · change (T00.op v) 0 = ((∑ i : Fin r, (μ i • rankOneSelf (lift0 (f i))).op) v) 0
      have h0 : (T00.op v) 0 = B.op (v 0) := by
        simp [hT00, matrixOp_apply, Fin.sum_univ_two, fin2Mat]
      have hsum_k : ((∑ i : Fin r, (μ i • rankOneSelf (lift0 (f i))).op) v) 0 =
          ∑ x : Fin r, (μ x : ℂ) • ⟪f x, v 0⟫_ℂ • f x := by
        simp only [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, smul_op, smul_apply,
          PiLp.smul_apply, rankOneSelf, InnerProductSpace.rankOne_apply, lift0,
          PiLp.single_apply, PiLp.inner_apply, Fin.sum_univ_two, one_ne_zero, ↓reduceIte,
          inner_zero_left, add_zero]
      have hB_app' : B.op (v 0) = ∑ x : Fin r, (μ x : ℂ) • ⟪f x, v 0⟫_ℂ • f x := by
        have hB_app := DFunLike.congr_fun hB_sum (v 0)
        simpa [f, μ, Complex.real_smul] using hB_app
      rw [h0, hsum_k, hB_app']
    · change (T00.op v) 1 = ((∑ i : Fin r, (μ i • rankOneSelf (lift0 (f i))).op) v) 1
      simp [hT00, matrixOp_apply, fin2Mat, rankOneSelf, lift0]
  rw [hT00_eq]
  calc trNorm (∑ i : Fin r, μ i • rankOneSelf (lift0 (f i)))
      ≤ ∑ i : Fin r, trNorm (μ i • rankOneSelf (lift0 (f i))) := trNorm_sum_le _ _
    _ = ∑ i : Fin r, |μ i| * trNorm (rankOneSelf (lift0 (f i))) :=
        Finset.sum_congr rfl fun i _ ↦ trNorm_smul _ _
    _ ≤ ∑ i : Fin r, |μ i| * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hnorm_fi : ‖f i‖ = 1 := by
          change ‖((hb.eigenvectorBasis rfl i :
            LinearMap.range B.op.toLinearMap) : E)‖ = 1
          exact (hb.eigenvectorBasis rfl).orthonormal.1 i
        calc trNorm (rankOneSelf (lift0 (f i)))
            = trNorm (symRankOne (lift0 (f i)) (lift0 (f i))) := by rw [symRankOne_self]
          _ ≤ ‖lift0 (f i)‖ * ‖lift0 (f i)‖ := trNorm_symRankOne_le _ _
          _ = 1 := by rw [lift0_norm, hnorm_fi, mul_one]
    _ = trNorm B := by
        simp only [mul_one, trNorm]
        rfl

lemma trNorm_fin2Mat_11_le {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ E)
    {T : E →L[ℂ] E} (hT_nn : 0 ≤ T) (hT_sa : IsSelfAdjoint T)
    (T11 : FinRankSA (Hn E 2)) (hT11 : T11.op = matrixOp (fin2Mat 0 0 0 T)) :
    trNorm T11 = (LinearMap.trace ℂ E T.toLinearMap).re := by
  have _ := hT_sa
  have hT11_pos : 0 ≤ T11.op := by rw [hT11]; exact matrixOp_fin2Mat_diag_nonneg le_rfl hT_nn
  have htr_T11 : trNorm T11 = (trOp 1 T11).re := by
    rw [trNorm, trOp_eq_sum_eigenvalues 1 T11, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set hb := restrictOp_isSymmetric T11
    set v : Hn E 2 := ((hb.eigenvectorBasis rfl i : LinearMap.range T11.op.toLinearMap) : Hn E 2)
    have hv_norm : ‖v‖ = 1 := by
      change ‖((hb.eigenvectorBasis rfl i :
        LinearMap.range T11.op.toLinearMap) : Hn E 2)‖ = 1
      exact (hb.eigenvectorBasis rfl).orthonormal.1 i
    have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv_norm]; simp
    have hlam_nn' : 0 ≤ hb.eigenvalues rfl i := by
      have h1 : ⟪T11.op v, v⟫_ℂ = (hb.eigenvalues rfl i : ℂ) := by
        rw [apply_eigenvector_eq T11 i, inner_smul_left, hvv, mul_one, Complex.conj_ofReal]
      have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT11_pos).inner_nonneg_left v
      rw [h1, Complex.nonneg_iff] at hpos
      exact hpos.1
    rw [abs_of_nonneg hlam_nn']
    change _ = ((hb.eigenvalues rfl i : ℂ) * ⟪v, (1 : Hn E 2 →L[ℂ] Hn E 2) v⟫_ℂ).re
    rw [one_apply_eq_self, hvv, mul_one, Complex.ofReal_re]
  rw [htr_T11, trOp_top_eq_trace, one_mul]
  let b2 := doubledBasis e
  have hb2_inl : ∀ i : Fin n, b2 (Sum.inl i) = lift0 (e i) := fun i ↦ by
    dsimp only [b2, doubledBasis]; rw [OrthonormalBasis.coe_mk]
  have hb2_inr : ∀ i : Fin n, b2 (Sum.inr i) = lift1 (e i) := fun i ↦ by
    dsimp only [b2, doubledBasis]; rw [OrthonormalBasis.coe_mk]
  have h0 : ∑ i : Fin n, ⟪b2 (Sum.inl i), T11.op.toLinearMap (b2 (Sum.inl i))⟫_ℂ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [hb2_inl]
      change ⟪lift0 (e i), T11.op (lift0 (e i))⟫_ℂ = 0
      rw [hT11, matrixOp_fin2Mat_apply_lift0]
      simp [lift0, lift1, PiLp.inner_apply]
  have h1 : ∑ i : Fin n, ⟪b2 (Sum.inr i), T11.op.toLinearMap (b2 (Sum.inr i))⟫_ℂ =
      ∑ i : Fin n, ⟪e i, T (e i)⟫_ℂ :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hb2_inr]
      change ⟪lift1 (e i), T11.op (lift1 (e i))⟫_ℂ = _
      rw [hT11, matrixOp_fin2Mat_apply_lift1]
      simp [lift0, lift1, PiLp.inner_apply]
  have heq_tr : LinearMap.trace ℂ (Hn E 2) T11.op.toLinearMap =
      LinearMap.trace ℂ E T.toLinearMap := by
    rw [LinearMap.trace_eq_sum_inner T11.op.toLinearMap b2, Fintype.sum_sum_type, h0, h1,
      zero_add, trace_eq_sum_inner e]
  rw [heq_tr]

omit [FiniteDimensional ℂ E] in
lemma trNorm_fin2Mat_01_le {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ E) (lam : Fin n → ℝ)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin n, lam i = 1)
    {G : E →L[ℂ] E} (hG_eig : ∀ i, G (e i) = (lam i : ℂ) • e i) (hG_sa : IsSelfAdjoint G)
    (L D₁ : E →L[ℂ] E) (hL : ‖L‖ ≤ 1) (hD₁_sa : star D₁ = D₁) {ε_L : ℝ}
    (hD₁_sum : ∑ i : Fin n, lam i * ‖D₁ (e i)‖ ^ 2 ≤ ε_L)
    (T01 : FinRankSA (Hn E 2))
    (hT01 : T01.op = matrixOp (fin2Mat 0 (star L * G * D₁) (D₁ * G * L) 0)) :
    trNorm T01 ≤ 2 * Real.sqrt ε_L := by
  have _ := hG_sa
  have hG_sum : ∀ y : E, G y = ∑ i : Fin n, (lam i : ℂ) • ⟪e i, y⟫_ℂ • e i := fun y ↦ by
    conv_lhs => rw [← e.sum_repr' y]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hG_eig i, smul_comm]
  have hT01_eq : T01 = ∑ i : Fin n, (2 * lam i) •
      symRankOne (lift0 (star L (e i))) (lift1 (D₁ (e i))) := by
    apply FinRankSA.ext
    rw [finset_sum_op]
    ext v k
    have hterm : ∀ i : Fin n,
        (((2 * lam i) • symRankOne (lift0 (star L (e i))) (lift1 (D₁ (e i)))).op v) k =
          if k = 0 then (lam i : ℂ) • ⟪D₁ (e i), v 1⟫_ℂ • star L (e i)
          else (lam i : ℂ) • ⟪star L (e i), v 0⟫_ℂ • D₁ (e i) := fun i ↦ by
      have h0 : ⟪lift0 (star L (e i)), v⟫_ℂ = ⟪star L (e i), v 0⟫_ℂ := by
        simp [lift0, PiLp.inner_apply, Fin.sum_univ_two]
      have h1 : ⟪lift1 (D₁ (e i)), v⟫_ℂ = ⟪D₁ (e i), v 1⟫_ℂ := by
        simp [lift1, PiLp.inner_apply, Fin.sum_univ_two]
      have hsum : ((2 * lam i : ℝ) • symRankOne (lift0 (star L (e i))) (lift1 (D₁ (e i)))).op v =
          (lam i : ℂ) • (⟪D₁ (e i), v 1⟫_ℂ • lift0 (star L (e i)) +
            ⟪star L (e i), v 0⟫_ℂ • lift1 (D₁ (e i))) := by
        rw [smul_op, smul_apply]
        dsimp only [symRankOne]
        rw [smul_apply, add_apply, InnerProductSpace.rankOne_apply,
          InnerProductSpace.rankOne_apply, h0, h1, smul_smul]
        congr 1
        push_cast; ring
      rw [hsum]
      fin_cases k
      · simp [lift0, lift1]
      · simp [lift0, lift1]
    simp only [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum]
    simp_rw [hterm]
    fin_cases k
    · change (T01.op v) 0 = _
      have h0_eq : (T01.op v) 0 = (star L * G * D₁) (v 1) := by
        simp [hT01, matrixOp_apply, Fin.sum_univ_two, fin2Mat]
      rw [h0_eq]
      simp only [mul_apply_eq_comp]
      rw [hG_sum (D₁ (v 1)), map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : ⟪e i, D₁ (v 1)⟫_ℂ = ⟪D₁ (e i), v 1⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hD₁_sa]
      rw [map_smul, map_smul, hinner, smul_comm]; simp
    · change (T01.op v) 1 = _
      have h1_eq : (T01.op v) 1 = (D₁ * G * L) (v 0) := by
        simp [hT01, matrixOp_apply, Fin.sum_univ_two, fin2Mat]
      rw [h1_eq]
      simp only [mul_apply_eq_comp]
      rw [hG_sum (L (v 0)), map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : ⟪e i, L (v 0)⟫_ℂ = ⟪star L (e i), v 0⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
      rw [map_smul, map_smul, hinner, smul_comm]; simp
  rw [hT01_eq]
  calc trNorm (∑ i : Fin n, (2 * lam i) • symRankOne (lift0 (star L (e i))) (lift1 (D₁ (e i))))
      ≤ ∑ i : Fin n, trNorm ((2 * lam i) •
          symRankOne (lift0 (star L (e i))) (lift1 (D₁ (e i)))) := trNorm_sum_le _ _
    _ = ∑ i : Fin n, |2 * lam i| *
          trNorm (symRankOne (lift0 (star L (e i))) (lift1 (D₁ (e i)))) :=
        Finset.sum_congr rfl fun i _ ↦ trNorm_smul _ _
    _ ≤ ∑ i : Fin n, (2 * lam i) * (‖lift0 (star L (e i))‖ * ‖lift1 (D₁ (e i))‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_of_nonneg (mul_nonneg zero_le_two (hlam_nn i))]
        exact mul_le_mul_of_nonneg_left (trNorm_symRankOne_le _ _) (by linarith [hlam_nn i])
    _ ≤ ∑ i : Fin n, 2 * Real.sqrt (lam i) * Real.sqrt (lam i * ‖D₁ (e i)‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [lift0_norm, lift1_norm]
        have hL_norm : ‖star L (e i)‖ ≤ 1 := by
          calc ‖star L (e i)‖ ≤ ‖star L‖ * ‖e i‖ := (star L).le_opNorm _
            _ ≤ 1 * 1 := by
                rw [norm_star, e.norm_eq_one i]
                exact mul_le_mul_of_nonneg_right hL zero_le_one
            _ = 1 := one_mul 1
        have hsq : Real.sqrt (lam i) * Real.sqrt (lam i * ‖D₁ (e i)‖ ^ 2) =
            lam i * ‖D₁ (e i)‖ := by
          rw [Real.sqrt_mul (hlam_nn i), Real.sqrt_sq (norm_nonneg _), ← mul_assoc,
            Real.mul_self_sqrt (hlam_nn i)]
        calc 2 * lam i * (‖star L (e i)‖ * ‖D₁ (e i)‖)
            ≤ 2 * lam i * (1 * ‖D₁ (e i)‖) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _))
                (mul_nonneg zero_le_two (hlam_nn i))
          _ = 2 * Real.sqrt (lam i) * Real.sqrt (lam i * ‖D₁ (e i)‖ ^ 2) := by
              rw [one_mul, mul_assoc, ← hsq, mul_assoc]
    _ = 2 * ∑ i : Fin n, Real.sqrt (lam i) * Real.sqrt (lam i * ‖D₁ (e i)‖ ^ 2) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
    _ ≤ 2 * (Real.sqrt (∑ i : Fin n, lam i) *
          Real.sqrt (∑ i : Fin n, lam i * ‖D₁ (e i)‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i : Fin n ↦ Real.sqrt (lam i))
          (fun i : Fin n ↦ Real.sqrt (lam i * ‖D₁ (e i)‖ ^ 2))
        simp_rw [Real.sq_sqrt (hlam_nn _),
          Real.sq_sqrt (mul_nonneg (hlam_nn _) (sq_nonneg _))] at hcs
        have hsqrt := Real.sqrt_le_sqrt hcs
        rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ hlam_nn _)] at hsqrt
    _ ≤ 2 * (Real.sqrt 1 * Real.sqrt ε_L) := by
        rw [hlam_sum]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD₁_sum) (Real.sqrt_nonneg _))
          zero_le_two
    _ = 2 * Real.sqrt ε_L := by simp

private lemma dilation_D1_sum
    {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ E) (lam : Fin n → ℝ)
    (hlam_nn : ∀ i, 0 ≤ lam i)
    {G : E →L[ℂ] E} (hG_eig : ∀ i, G (e i) = (lam i : ℂ) • e i)
    (hG_sa : IsSelfAdjoint G)
    (L D₁ : E →L[ℂ] E) (hD₁_sq : D₁ * D₁ = 1 - L * star L) (hD₁_sa : star D₁ = D₁)
    {ε_L : ℝ}
    (hL_tr : ∀ S : E →L[ℂ] E, ‖S‖ ≤ 1 →
      (LinearMap.trace ℂ E (S * (star L * G * L - G)).toLinearMap).re ≤ ε_L)
    (B00 : FinRankSA E) (hB00 : B00.op = star L * G * L - G) :
    trNorm B00 ≤ ε_L ∧
      (LinearMap.trace ℂ E (D₁ * G * D₁).toLinearMap).re ≤ ε_L ∧
      IsSelfAdjoint (D₁ * G * D₁) ∧ 0 ≤ D₁ * G * D₁ ∧
      ∑ i : Fin n, lam i * ‖D₁ (e i)‖ ^ 2 ≤ ε_L := by
  have hG_nn : 0 ≤ G := nonneg_of_eigenbasis e lam hlam_nn hG_eig hG_sa
  have hB00_norm : trNorm B00 ≤ ε_L := by
    obtain ⟨S, hS1, hStr⟩ := exists_signOp B00
    have h1 : trNorm B00 = (trOp S B00).re := by
      have h := congrArg Complex.re hStr
      simpa using h.symm
    rw [h1, trOp_top_eq_trace, hB00]
    exact hL_tr S hS1
  have hD₁GD₁_comm : LinearMap.trace ℂ E (D₁ * G * D₁).toLinearMap =
      LinearMap.trace ℂ E (G * (D₁ * D₁)).toLinearMap := by
    rw [mul_assoc]
    change LinearMap.trace ℂ E (D₁.toLinearMap * (G * D₁).toLinearMap) = _
    rw [LinearMap.trace_mul_comm]
    rfl
  have hD₁GD₁_tr : (LinearMap.trace ℂ E (D₁ * G * D₁).toLinearMap).re ≤ ε_L := by
    have h1 : LinearMap.trace ℂ E (D₁ * G * D₁).toLinearMap =
        LinearMap.trace ℂ E ((1 - L * star L) * G).toLinearMap := by
      rw [hD₁GD₁_comm, hD₁_sq]
      change LinearMap.trace ℂ E (G.toLinearMap * (1 - L * star L).toLinearMap) = _
      rw [LinearMap.trace_mul_comm]
      rfl
    have h2 : LinearMap.trace ℂ E ((1 - L * star L) * G).toLinearMap =
        LinearMap.trace ℂ E (G - star L * G * L).toLinearMap := by
      rw [sub_mul, one_mul, ContinuousLinearMap.toLinearMap_sub, map_sub,
        ContinuousLinearMap.toLinearMap_sub, map_sub]
      congr 1
      change LinearMap.trace ℂ E (L.toLinearMap * (star L * G).toLinearMap) = _
      rw [LinearMap.trace_mul_comm]
      rfl
    rw [h1, h2]
    have hneg : (LinearMap.trace ℂ E (G - star L * G * L).toLinearMap).re =
        (LinearMap.trace ℂ E ((-1 : E →L[ℂ] E) * B00.op).toLinearMap).re := by
      congr 2; ext x; simp [hB00]
    rw [hneg, hB00]
    exact hL_tr (-1) (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le)
  have hD₁GD₁_sa : IsSelfAdjoint (D₁ * G * D₁) := by
    rw [IsSelfAdjoint, star_mul, star_mul, hD₁_sa, hG_sa.star_eq, mul_assoc]
  have hD₁GD₁_nn : 0 ≤ D₁ * G * D₁ := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
    refine ⟨hD₁GD₁_sa, fun x ↦ ?_⟩
    change 0 ≤ ⟪D₁ (G (D₁ x)), x⟫_ℂ
    have hadj : ⟪D₁ (G (D₁ x)), x⟫_ℂ = ⟪G (D₁ x), D₁ x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hD₁_sa]
    rw [hadj]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hG_nn).inner_nonneg_left _
  have hD₁_sum : ∑ i : Fin n, lam i * ‖D₁ (e i)‖ ^ 2 ≤ ε_L := by
    have heq : ∑ i : Fin n, lam i * ‖D₁ (e i)‖ ^ 2 =
        (LinearMap.trace ℂ E (D₁ * G * D₁).toLinearMap).re := by
      rw [hD₁GD₁_comm, trace_eq_sum_inner e (G * (D₁ * D₁)), Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hadj : ⟪e i, (G * (D₁ * D₁)) (e i)⟫_ℂ = ⟪G (e i), (D₁ * D₁) (e i)⟫_ℂ := by
        change ⟪e i, G ((D₁ * D₁) (e i))⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hG_sa.star_eq]
      rw [hadj, hG_eig i, inner_smul_left, Complex.conj_ofReal]
      have hD1_in : ⟪e i, (D₁ * D₁) (e i)⟫_ℂ = ((‖D₁ (e i)‖ ^ 2 : ℝ) : ℂ) := by
        change ⟪e i, D₁ (D₁ (e i))⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hD₁_sa, inner_self_eq_norm_sq_to_K]
        exact (Complex.ofReal_pow _ 2).symm
      rw [hD1_in, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact heq ▸ hD₁GD₁_tr
  exact ⟨hB00_norm, hD₁GD₁_tr, hD₁GD₁_sa, hD₁GD₁_nn, hD₁_sum⟩

omit [FiniteDimensional ℂ E] in
private lemma dilation_hsplit
    {G L D₁ D₂ : E →L[ℂ] E} (hD₁_sa : star D₁ = D₁) (hD₂_sa : star D₂ = D₂)
    (U : Hn E 2 →L[ℂ] Hn E 2) (hU : U = matrixOp (fin2Mat L D₁ D₂ (-star L)))
    (G_hat T00 T11 T01 : FinRankSA (Hn E 2))
    (hG : G_hat.op = matrixOp (fin2Mat G 0 0 0))
    (hT00 : T00.op = matrixOp (fin2Mat (star L * G * L - G) 0 0 0))
    (hT11 : T11.op = matrixOp (fin2Mat 0 0 0 (D₁ * G * D₁)))
    (hT01 : T01.op = matrixOp (fin2Mat 0 (star L * G * D₁) (D₁ * G * L) 0)) :
    conjU (star U) G_hat - G_hat = T00 + T11 + T01 := by
  rw [sub_eq_iff_eq_add]
  apply FinRankSA.ext
  have hUstar : star U = matrixOp (fin2Mat (star L) D₂ D₁ (-L)) := by
    rw [hU, matrixOp_fin2Mat_star, star_neg, star_star, hD₁_sa, hD₂_sa]
  have hUGU_eq : (conjU (star U) G_hat).op = matrixOp
      (fin2Mat (star L * G * L) (star L * G * D₁) (D₁ * G * L) (D₁ * G * D₁)) := by
    rw [conjU_op, star_star, hUstar, hG, hU, matrixOp_fin2Mat_mul, matrixOp_fin2Mat_mul]
    congr 1
    apply fin2Mat_ext <;> simp [mul_assoc]
  have hrhs : (T00 + T11 + T01 + G_hat).op = matrixOp
      (fin2Mat (star L * G * L) (star L * G * D₁) (D₁ * G * L) (D₁ * G * D₁)) := by
    simp only [add_op, hT00, hT11, hT01, hG, ← matrixOp_add]
    congr 1
    apply fin2Mat_ext <;> simp
  exact hUGU_eq.trans hrhs.symm

private lemma trace_norm_bound_dilation_aux
    {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ E) (lam : Fin n → ℝ)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin n, lam i = 1)
    {G : E →L[ℂ] E} (hG_eig : ∀ i, G (e i) = (lam i : ℂ) • e i)
    (hG_sa : IsSelfAdjoint G)
    (L D₁ D₂ : E →L[ℂ] E) (hL : ‖L‖ ≤ 1)
    (hD₁_sq : D₁ * D₁ = 1 - L * star L)
    (hD₁_sa : star D₁ = D₁) (hD₂_sa : star D₂ = D₂)
    {ε_L : ℝ}
    (hL_tr : ∀ S : E →L[ℂ] E, ‖S‖ ≤ 1 →
      (LinearMap.trace ℂ E (S * (star L * G * L - G)).toLinearMap).re ≤ ε_L)
    (U : Hn E 2 →L[ℂ] Hn E 2) (hU : U = matrixOp (fin2Mat L D₁ D₂ (-star L)))
    (G_hat : FinRankSA (Hn E 2)) (hG_hat : G_hat.op = matrixOp (fin2Mat G 0 0 0))
    (B00 : FinRankSA E) (hB00 : B00.op = star L * G * L - G)
    (T00 T11 T01 : FinRankSA (Hn E 2))
    (hT00 : T00.op = matrixOp (fin2Mat B00.op 0 0 0))
    (hT11 : T11.op = matrixOp (fin2Mat 0 0 0 (D₁ * G * D₁)))
    (hT01 : T01.op = matrixOp (fin2Mat 0 (star L * G * D₁) (D₁ * G * L) 0)) :
    trNorm (conjU (star U) G_hat - G_hat) ≤ 2 * ε_L + 2 * Real.sqrt ε_L := by
  obtain ⟨hB00_norm, hD₁GD₁_tr, hD₁GD₁_sa, hD₁GD₁_nn, hD₁_sum⟩ :=
    dilation_D1_sum e lam hlam_nn hG_eig hG_sa L D₁ hD₁_sq hD₁_sa hL_tr B00 hB00
  have hT00' : T00.op = matrixOp (fin2Mat (star L * G * L - G) 0 0 0) :=
    hT00.trans (by rw [hB00])
  have hsplit : conjU (star U) G_hat - G_hat = T00 + T11 + T01 :=
    dilation_hsplit hD₁_sa hD₂_sa U hU G_hat T00 T11 T01 hG_hat hT00' hT11 hT01
  have h00 : trNorm T00 ≤ ε_L := (trNorm_fin2Mat_00_le B00 T00 hT00).trans hB00_norm
  have h11 : trNorm T11 ≤ ε_L :=
    (trNorm_fin2Mat_11_le e (T := D₁ * G * D₁) hD₁GD₁_nn hD₁GD₁_sa T11 hT11).le.trans hD₁GD₁_tr
  have h01 : trNorm T01 ≤ 2 * Real.sqrt ε_L :=
    trNorm_fin2Mat_01_le e lam hlam_nn hlam_sum hG_eig hG_sa L D₁ hL hD₁_sa hD₁_sum T01 hT01
  have htri1 : trNorm (T00 + T11 + T01) ≤ trNorm (T00 + T11) + trNorm T01 :=
    trNorm_add_le (T00 + T11) T01
  have htri2 : trNorm (T00 + T11) ≤ trNorm T00 + trNorm T11 := trNorm_add_le T00 T11
  calc trNorm (conjU (star U) G_hat - G_hat)
      = trNorm (T00 + T11 + T01) := congrArg trNorm hsplit
    _ ≤ trNorm (T00 + T11) + trNorm T01 := htri1
    _ ≤ trNorm T00 + trNorm T11 + trNorm T01 := by linarith
    _ ≤ ε_L + ε_L + 2 * Real.sqrt ε_L := by linarith
    _ = 2 * ε_L + 2 * Real.sqrt ε_L := by ring

lemma trace_norm_bound_dilation
    {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ E) (lam : Fin n → ℝ)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin n, lam i = 1)
    {G : E →L[ℂ] E} (hG_eig : ∀ i, G (e i) = (lam i : ℂ) • e i)
    (hG_sa : IsSelfAdjoint G)
    (L : E →L[ℂ] E) (hL : ‖L‖ ≤ 1) {ε_L : ℝ}
    (hL_tr : ∀ S : E →L[ℂ] E, ‖S‖ ≤ 1 →
      (LinearMap.trace ℂ E (S * (star L * G * L - G)).toLinearMap).re ≤ ε_L) :
    let D₁ : E →L[ℂ] E := CFC.sqrt (1 - L * star L)
    let U : Hn E 2 →L[ℂ] Hn E 2 :=
      matrixOp (fin2Mat L D₁ (CFC.sqrt (1 - star L * L)) (-star L))
    let G_hat : FinRankSA (Hn E 2) :=
      ⟨matrixOp (fin2Mat G 0 0 0), by
        rw [IsSelfAdjoint, matrixOp_fin2Mat_star, hG_sa.star_eq, star_zero], inferInstance⟩
    let UGU_hat : FinRankSA (Hn E 2) := conjU (star U) G_hat
    trNorm (UGU_hat - G_hat) ≤ 2 * ε_L + 2 * Real.sqrt ε_L := by
  obtain ⟨hD₁_sq, _, hD₁_sa, hD₂_sa, _, _⟩ := halmos_unitary_dilation L hL
  let D₁ : E →L[ℂ] E := CFC.sqrt (1 - L * star L)
  let D₂ : E →L[ℂ] E := CFC.sqrt (1 - star L * L)
  let B00 : FinRankSA E := ⟨star L * G * L - G, by
    rw [IsSelfAdjoint, star_sub, star_mul, star_mul, star_star, hG_sa.star_eq, mul_assoc],
    inferInstance⟩
  let T00 : FinRankSA (Hn E 2) := ⟨matrixOp (fin2Mat B00.op 0 0 0), by
    rw [IsSelfAdjoint, matrixOp_fin2Mat_star, B00.sa.star_eq, star_zero], inferInstance⟩
  let T11 : FinRankSA (Hn E 2) := ⟨matrixOp (fin2Mat 0 0 0 (D₁ * G * D₁)), by
    rw [IsSelfAdjoint, matrixOp_fin2Mat_star, star_zero, star_mul, star_mul,
      hD₁_sa, hG_sa.star_eq, mul_assoc], inferInstance⟩
  let T01 : FinRankSA (Hn E 2) := ⟨matrixOp (fin2Mat 0 (star L * G * D₁) (D₁ * G * L) 0),
    fin2Mat_01_sa hG_sa hD₁_sa, inferInstance⟩
  exact trace_norm_bound_dilation_aux e lam hlam_nn hlam_sum hG_eig hG_sa
    L D₁ D₂ hL hD₁_sq hD₁_sa hD₂_sa hL_tr _ rfl _ rfl B00 rfl T00 T11 T01 rfl rfl rfl

lemma abs_diff_lam_norm_inner_sq_le
    {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ E) (lam : Fin n → ℝ)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin n, lam i = 1)
    {G : E →L[ℂ] E} (hG_eig : ∀ i, G (e i) = (lam i : ℂ) • e i)
    (hG_sa : IsSelfAdjoint G)
    (L : E →L[ℂ] E) (hL : ‖L‖ ≤ 1) {ε_L : ℝ}
    (hL_tr : ∀ S : E →L[ℂ] E, ‖S‖ ≤ 1 →
      (LinearMap.trace ℂ E (S * (star L * G * L - G)).toLinearMap).re ≤ ε_L) :
    ∑ i : Fin n, ∑ i' : Fin n, |lam i - lam i'| * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 ≤
      2 * Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L) := by
  let D₁ : E →L[ℂ] E := CFC.sqrt (1 - L * star L)
  let D₂ : E →L[ℂ] E := CFC.sqrt (1 - star L * L)
  let U : Hn E 2 →L[ℂ] Hn E 2 := matrixOp (fin2Mat L D₁ D₂ (-star L))
  obtain ⟨_, _, _, _, hU1, hU2⟩ := halmos_unitary_dilation L hL
  let G_rt : E →L[ℂ] E :=
    ∑ i : Fin n, (Real.sqrt (lam i) : ℂ) • InnerProductSpace.rankOne ℂ (e i) (e i)
  have hG_rt_eig : ∀ i : Fin n, G_rt (e i) = (Real.sqrt (lam i) : ℂ) • e i := fun i ↦ by
    simp only [G_rt, FunLike.coe_sum, Finset.sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
    rw [Finset.sum_eq_single i]
    · rw [orthonormal_iff_ite.mp e.orthonormal i i]; simp
    · intro j _ hji; simp [orthonormal_iff_ite.mp e.orthonormal j i, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hG_rt_sa : IsSelfAdjoint G_rt := by
    rw [IsSelfAdjoint, star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, ContinuousLinearMap.star_eq_adjoint,
      InnerProductSpace.adjoint_rankOne]
  have hG_rt_nn : 0 ≤ G_rt :=
    nonneg_of_eigenbasis e (fun i ↦ Real.sqrt (lam i)) (fun _ ↦ Real.sqrt_nonneg _)
      hG_rt_eig hG_rt_sa
  have hG_rt_sq : G_rt * G_rt = G := by
    ext y
    conv_lhs => rw [← e.sum_repr' y]
    conv_rhs => rw [← e.sum_repr' y]
    simp only [mul_apply_eq_comp, map_sum, map_smul, hG_rt_eig, hG_eig, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nn _)]
  let G_hat : FinRankSA (Hn E 2) :=
    ⟨matrixOp (fin2Mat G 0 0 0), by
      rw [IsSelfAdjoint, matrixOp_fin2Mat_star, hG_sa.star_eq, star_zero], inferInstance⟩
  let X_hat : FinRankSA (Hn E 2) :=
    ⟨matrixOp (fin2Mat G_rt 0 0 0), by
      rw [IsSelfAdjoint, matrixOp_fin2Mat_star, hG_rt_sa.star_eq, star_zero], inferInstance⟩
  let UGU_hat : FinRankSA (Hn E 2) := conjU (star U) G_hat
  let Y_hat : FinRankSA (Hn E 2) := conjU (star U) X_hat
  have hX_pos : 0 ≤ X_hat.op := matrixOp_fin2Mat_diag_nonneg hG_rt_nn le_rfl
  have hY_pos : 0 ≤ Y_hat.op := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    change (star U ∘L X_hat.op ∘L (star U).adjoint).IsPositive
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hX_pos).conj_adjoint (star U)
  have hG_sq : G_hat.op = X_hat.op * X_hat.op := by
    simp only [G_hat, X_hat, matrixOp_fin2Mat_mul, mul_zero, zero_mul, add_zero, hG_rt_sq]
  have hY_sq : UGU_hat.op = Y_hat.op * Y_hat.op := by
    simp only [UGU_hat, Y_hat, conjU_op, star_star]
    calc star U * G_hat.op * U = star U * (X_hat.op * X_hat.op) * U := by rw [hG_sq]
      _ = star U * X_hat.op * (U * star U) * X_hat.op * U := by rw [hU2]; simp [mul_assoc]
      _ = (star U * X_hat.op * U) * (star U * X_hat.op * U) := by simp [mul_assoc]
  have hPS := (powers_stormer hX_pos hY_pos hG_sq hY_sq).trans
    (trace_norm_bound_dilation e lam hlam_nn hlam_sum hG_eig hG_sa L hL hL_tr)
  have htr_D2 : ∑ i' : Fin n, ‖(G_rt * L - L * G_rt) (e i')‖ ^ 2 ≤
      (trOp (Y_hat - X_hat).op (Y_hat - X_hat)).re := by
    let b2 := doubledBasis e
    have htr_sum : (trOp (Y_hat - X_hat).op (Y_hat - X_hat)).re =
        ∑ idx : Fin n ⊕ Fin n, ‖(Y_hat - X_hat).op (b2 idx)‖ ^ 2 := by
      rw [trOp_top_eq_trace, LinearMap.trace_eq_sum_inner _ b2, Complex.re_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      change (⟪b2 idx, ((Y_hat - X_hat).op * (Y_hat - X_hat).op) (b2 idx)⟫_ℂ).re = _
      have hadj : ⟪b2 idx, ((Y_hat - X_hat).op * (Y_hat - X_hat).op) (b2 idx)⟫_ℂ =
          ⟪(Y_hat - X_hat).op (b2 idx), (Y_hat - X_hat).op (b2 idx)⟫_ℂ := by
        change ⟪b2 idx, (Y_hat - X_hat).op ((Y_hat - X_hat).op (b2 idx))⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          (Y_hat - X_hat).sa.star_eq]
      rw [hadj, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    rw [htr_sum, Fintype.sum_sum_type]
    have hnonneg : 0 ≤ ∑ i : Fin n, ‖(Y_hat - X_hat).op (b2 (Sum.inr i))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hle_inl : ∑ i' : Fin n, ‖(G_rt * L - L * G_rt) (e i')‖ ^ 2 ≤
        ∑ i' : Fin n, ‖(Y_hat - X_hat).op (b2 (Sum.inl i'))‖ ^ 2 := by
      refine Finset.sum_le_sum fun i' _ ↦ ?_
      have hcomm_op : (Y_hat - X_hat).op = star U * (X_hat.op * U - U * X_hat.op) := by
        simp only [sub_op, Y_hat, conjU_op, star_star, mul_sub, ← mul_assoc]
        rw [hU1, one_mul]
      have hnorm_U : ∀ z : Hn E 2, ‖star U z‖ = ‖z‖ := fun z ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        have h1 : ⟪star U z, star U z⟫_ℂ = ⟪z, z⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            star_star]
          have := congrArg (fun T : Hn E 2 →L[ℂ] Hn E 2 ↦ T z) hU2
          simpa [mul_apply_eq_comp] using congrArg (fun w ↦ ⟪z, w⟫_ℂ) this
        calc ‖star U z‖ ^ 2 = (⟪star U z, star U z⟫_ℂ).re := by
              rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
          _ = (⟪z, z⟫_ℂ).re := by rw [h1]
          _ = ‖z‖ ^ 2 := by rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
      rw [hcomm_op, mul_apply_eq_comp, hnorm_U]
      have hb2_inl : b2 (Sum.inl i') = lift0 (e i') := by
        dsimp [b2, doubledBasis]
        rw [OrthonormalBasis.coe_mk]
      have h0_eq : ((X_hat.op * U - U * X_hat.op) (b2 (Sum.inl i'))) 0 =
          (G_rt * L - L * G_rt) (e i') := by
        rw [hb2_inl]
        simp [sub_apply, mul_apply_eq_comp, X_hat, U, lift0,
          PiLp.single_apply, matrixOp_apply, Fin.sum_univ_two, fin2Mat]
      rw [← h0_eq]
      have hcoord : ∀ w : Hn E 2, ‖w 0‖ ^ 2 ≤ ‖w‖ ^ 2 := fun w ↦ by
        have hw : (⟪w, w⟫_ℂ).re = (⟪w 0, w 0⟫_ℂ).re + (⟪w 1, w 1⟫_ℂ).re := by
          rw [PiLp.inner_apply, Fin.sum_univ_two, Complex.add_re]
        have h0' : (⟪w 0, w 0⟫_ℂ).re = ‖w 0‖ ^ 2 := by
          rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
        have hw' : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
          rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
        have h1nn : 0 ≤ (⟪w 1, w 1⟫_ℂ).re := by
          rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]; exact sq_nonneg _
        linarith
      exact hcoord _
    linarith
  have hcomm_sq : ∑ i : Fin n, ∑ i' : Fin n,
      (Real.sqrt (lam i) - Real.sqrt (lam i')) ^ 2 * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 ≤
      2 * ε_L + 2 * Real.sqrt ε_L := by
    have heq : ∑ i : Fin n, ∑ i' : Fin n,
        (Real.sqrt (lam i) - Real.sqrt (lam i')) ^ 2 * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 =
        ∑ i' : Fin n, ‖(G_rt * L - L * G_rt) (e i')‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [← e.sum_sq_norm_inner_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hin : ⟪e i, (G_rt * L - L * G_rt) (e i')⟫_ℂ =
          ((Real.sqrt (lam i) - Real.sqrt (lam i') : ℝ) : ℂ) * ⟪e i, L (e i')⟫_ℂ := by
        rw [sub_apply, inner_sub_right, mul_apply_eq_comp, mul_apply_eq_comp, hG_rt_eig i',
          map_smul, inner_smul_right]
        have hadj : ⟪e i, G_rt (L (e i'))⟫_ℂ = (Real.sqrt (lam i) : ℂ) * ⟪e i, L (e i')⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            hG_rt_sa.star_eq, hG_rt_eig i, inner_smul_left, Complex.conj_ofReal]
        rw [hadj]
        push_cast; ring
      rw [hin, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact htr_D2.trans hPS
  have hsum_col : ∀ i' : Fin n, ∑ i : Fin n, ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 ≤ 1 := fun i' ↦ by
    rw [e.sum_sq_norm_inner_right]
    have h1 : ‖L (e i')‖ ≤ 1 := (L.le_opNorm _).trans (by rw [e.norm_eq_one i']; linarith)
    nlinarith [norm_nonneg (L (e i'))]
  have hsum_row : ∀ i : Fin n, ∑ i' : Fin n, ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 ≤ 1 := fun i ↦ by
    have heq : ∑ i' : Fin n, ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 =
        ∑ i' : Fin n, ‖⟪e i', star L (e i)⟫_ℂ‖ ^ 2 :=
      Finset.sum_congr rfl fun i' _ ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_left,
          ← inner_conj_symm, Complex.norm_conj]
    rw [heq, e.sum_sq_norm_inner_right]
    have h1 : ‖star L (e i)‖ ≤ 1 :=
      ((star L).le_opNorm _).trans (by rw [norm_star, e.norm_eq_one i]; linarith)
    nlinarith [norm_nonneg (star L (e i))]
  have hsum_plus : ∑ i : Fin n, ∑ i' : Fin n,
      (Real.sqrt (lam i) + Real.sqrt (lam i')) ^ 2 * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 ≤ 4 := by
    calc ∑ i : Fin n, ∑ i' : Fin n,
          (Real.sqrt (lam i) + Real.sqrt (lam i')) ^ 2 * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2
        ≤ ∑ i : Fin n, ∑ i' : Fin n, (2 * lam i + 2 * lam i') * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun i' _ ↦ ?_
          have hsq := sq_nonneg (Real.sqrt (lam i) - Real.sqrt (lam i'))
          have hi := Real.sq_sqrt (hlam_nn i)
          have hi' := Real.sq_sqrt (hlam_nn i')
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = 2 * (∑ i : Fin n, lam i * ∑ i' : Fin n, ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2) +
            2 * (∑ i' : Fin n, lam i' * ∑ i : Fin n, ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2) := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          rw [Finset.sum_comm (f := fun i i' ↦ lam i' * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2)]
          simp_rw [← Finset.mul_sum]
      _ ≤ 2 * (∑ i : Fin n, lam i * 1) + 2 * (∑ i' : Fin n, lam i' * 1) :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsum_row i) (hlam_nn i))
              zero_le_two)
            (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i' _ ↦ mul_le_mul_of_nonneg_left (hsum_col i') (hlam_nn i'))
              zero_le_two)
      _ = 4 := by simp only [mul_one, hlam_sum]; norm_num
  have hprod_eq :
      (∑ i : Fin n, ∑ i' : Fin n, |lam i - lam i'| * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2) =
        ∑ p : Fin n × Fin n,
          (|Real.sqrt (lam p.1) - Real.sqrt (lam p.2)| * ‖⟪e p.1, L (e p.2)⟫_ℂ‖) *
          ((Real.sqrt (lam p.1) + Real.sqrt (lam p.2)) * ‖⟪e p.1, L (e p.2)⟫_ℂ‖) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    have hpos : 0 ≤ Real.sqrt (lam i) + Real.sqrt (lam i') :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hdiff : |Real.sqrt (lam i) - Real.sqrt (lam i')| *
        (Real.sqrt (lam i) + Real.sqrt (lam i')) = |lam i - lam i'| := by
      rw [← abs_of_nonneg hpos, ← abs_mul]
      have h1 := Real.mul_self_sqrt (hlam_nn i)
      have h2 := Real.mul_self_sqrt (hlam_nn i')
      congr 1; nlinarith
    calc |lam i - lam i'| * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2
        = (|Real.sqrt (lam i) - Real.sqrt (lam i')| *
            (Real.sqrt (lam i) + Real.sqrt (lam i'))) * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 := by rw [hdiff]
      _ = _ := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun p ↦ |Real.sqrt (lam p.1) - Real.sqrt (lam p.2)| * ‖⟪e p.1, L (e p.2)⟫_ℂ‖)
    (fun p ↦ (Real.sqrt (lam p.1) + Real.sqrt (lam p.2)) * ‖⟪e p.1, L (e p.2)⟫_ℂ‖)
  rw [← hprod_eq] at hcs
  have h2e_nn : 0 ≤ 2 * ε_L + 2 * Real.sqrt ε_L :=
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans hcomm_sq
  have hsq_minus : (∑ p : Fin n × Fin n,
      (|Real.sqrt (lam p.1) - Real.sqrt (lam p.2)| * ‖⟪e p.1, L (e p.2)⟫_ℂ‖) ^ 2) ≤
      2 * ε_L + 2 * Real.sqrt ε_L := by
    rw [Fintype.sum_prod_type]; simpa [mul_pow, sq_abs] using hcomm_sq
  have hsq_plus : (∑ p : Fin n × Fin n,
      ((Real.sqrt (lam p.1) + Real.sqrt (lam p.2)) * ‖⟪e p.1, L (e p.2)⟫_ℂ‖) ^ 2) ≤ 4 := by
    rw [Fintype.sum_prod_type]; simpa [mul_pow] using hsum_plus
  have hcs_bnd : (∑ i : Fin n, ∑ i' : Fin n, |lam i - lam i'| * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2) ^ 2 ≤
      (2 * ε_L + 2 * Real.sqrt ε_L) * 4 :=
    hcs.trans (mul_le_mul hsq_minus hsq_plus (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h2e_nn)
  have hsqrt := Real.sqrt_le_sqrt hcs_bnd
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (sq_nonneg _)), Real.sqrt_mul h2e_nn] at hsqrt
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [h4, mul_comm] at hsqrt
  exact hsqrt

end TraceNormDilation

end TraceDilationDetail

end VonNeumannAlgebra
