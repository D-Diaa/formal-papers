module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.Continuous
import Mathlib.LinearAlgebra.Lagrange

/-!
# Operator Monotone Functions, Concavity, and Hansen's Contraction Inequality

This module develops the finite-dimensional matrix theory of operator monotone functions on
`(0, ∞)` over `ℂ`, laying the spectral foundation for Petz monotone Riemannian metrics and
quantum Fisher information.

## Main declarations

- `PaperLib.QuantumInformation.MatrixMonotone`,
  `PaperLib.QuantumInformation.matrixMonotone_def`,
  `PaperLib.QuantumInformation.matrixMonotone_iff`,
  `PaperLib.QuantumInformation.OperatorMonotone`,
  `PaperLib.QuantumInformation.operatorMonotone_def`,
  `PaperLib.QuantumInformation.operatorMonotone_iff`,
  `PaperLib.QuantumInformation.OperatorMonotone.matrixMonotone`,
  `PaperLib.QuantumInformation.OperatorMonotone.posSemidef_cfc_sub`: Loewner monotonicity of the
  Hermitian continuous functional calculus on positive definite matrices.
- `PaperLib.QuantumInformation.MatrixMonotone.monotoneOn`,
  `PaperLib.QuantumInformation.MatrixMonotone.concaveOn`,
  `PaperLib.QuantumInformation.MatrixMonotone.continuousOn`: scalar monotonicity, concavity, and
  continuity on `(0, ∞)` deduced from `2 × 2` matrix monotonicity.
- `PaperLib.QuantumInformation.OperatorMonotone.hansen_inequality`,
  `PaperLib.QuantumInformation.OperatorMonotone.cfc_inv_conj_le`,
  `PaperLib.QuantumInformation.OperatorMonotone.div_self`: Hansen's operator inequality
  `Kᴴ f(B) K ≤ f(A)` for contractions `K` with `Kᴴ B K ≤ A`, reciprocal conjugation
  `K f(A)⁻¹ Kᴴ ≤ f(B)⁻¹`, and operator monotonicity of `t ↦ t / f t`.
- `PaperLib.QuantumInformation.fRLD`, `PaperLib.QuantumInformation.fRLD_def`,
  `PaperLib.QuantumInformation.fRLD_apply`, `PaperLib.QuantumInformation.fSLD`,
  `PaperLib.QuantumInformation.fSLD_def`, `PaperLib.QuantumInformation.fSLD_apply`,
  `PaperLib.QuantumInformation.operatorMonotone_fSLD`,
  `PaperLib.QuantumInformation.operatorMonotone_fRLD`,
  `PaperLib.QuantumInformation.operatorMonotone_sqrt`,
  `PaperLib.QuantumInformation.operatorMonotone_sandwich`,
  `PaperLib.QuantumInformation.exists_not_operatorMonotone_sq`: the symmetric normalized RLD–SLD
  sandwich `2t / (1 + t) ≤ f(t) ≤ (1 + t) / 2` and concrete `2 × 2` witnesses.
-/

public section

open Filter Matrix Polynomial Topology
open scoped ComplexOrder InnerProductSpace

namespace PaperLib.QuantumInformation

/-! ### Private Functional-Calculus and Block-Matrix Helpers -/

section Helpers

private lemma cfc_submatrix_equiv {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (f : ℝ → ℝ) (X : Matrix n n 𝕜) :
    cfc f (X.submatrix e e) = (cfc f X).submatrix e e := by
  classical
  by_cases hX : IsSelfAdjoint X
  · have hXh : X.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr hX
    have hYh : (X.submatrix e e).IsHermitian := hXh.submatrix e
    let P : Matrix m n 𝕜 := of fun i j ↦ if e i = j then 1 else 0
    have hP1 : P * Pᴴ = 1 := by
      ext i j
      simp only [P, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (e i)]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      · intro k _ hk
        simp [Ne.symm hk]
      · intro hi
        exact False.elim (hi (Finset.mem_univ _))
    have hP2 : Pᴴ * P = 1 := by
      ext i j
      simp only [P, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (e.symm i)]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · intro k _ hk
        have hki : e k ≠ i := fun h ↦ hk (e.symm_apply_eq.mpr h.symm).symm
        simp [hki]
      · intro hi
        exact False.elim (hi (Finset.mem_univ _))
    have hXP : (X.submatrix e e) * P = P * X := by
      ext i j
      simp only [Matrix.mul_apply, submatrix_apply, P, of_apply]
      rw [Finset.sum_eq_single (e.symm j), Finset.sum_eq_single (e i)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
      · intro k _ hk
        have hkj : e k ≠ j := fun h ↦ hk (e.symm_apply_eq.mpr h.symm).symm
        simp [hkj]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    have hinter := hYh.cfc_mul_eq_mul_cfc hXh hXP f
    calc cfc f (X.submatrix e e)
        = cfc f (X.submatrix e e) * (P * Pᴴ) := by rw [hP1, Matrix.mul_one]
      _ = (cfc f (X.submatrix e e) * P) * Pᴴ := by rw [Matrix.mul_assoc]
      _ = (P * cfc f X) * Pᴴ := by rw [hinter]
      _ = (cfc f X).submatrix e e := by
        ext i j
        simp only [Matrix.mul_apply, submatrix_apply, conjTranspose_apply, P, of_apply]
        rw [Finset.sum_eq_single (e j), Finset.sum_eq_single (e i)]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hi; exact False.elim (hi (Finset.mem_univ _))
        · intro k _ hk; simp [Ne.symm hk]
        · intro hi; exact False.elim (hi (Finset.mem_univ _))
  · have hY : ¬ IsSelfAdjoint (X.submatrix e e) := fun h ↦ hX <| by
      rw [← isHermitian_iff_isSelfAdjoint] at h ⊢
      ext i j
      simpa using h.apply (e.symm i) (e.symm j)
    simp [cfc_apply_of_not_predicate X hX, cfc_apply_of_not_predicate _ hY]

private lemma cfc_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (fun i ↦ (d i : ℂ))) = diagonal (fun i ↦ (f (d i) : ℂ)) := by
  classical
  set D : Matrix n n ℂ := diagonal (fun i ↦ (d i : ℂ))
  have hD : IsSelfAdjoint D := by
    rw [← isHermitian_iff_isSelfAdjoint]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  set s : Finset ℝ := Finset.univ.image d
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ x ∈ s, q.eval x = f x := fun x hx ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx
  have hspec : ∀ x ∈ spectrum ℝ D, x ∈ s := by
    intro x hx
    rw [spectrum.mem_iff] at hx
    by_contra hxs
    have hunit : IsUnit (algebraMap ℝ (Matrix n n ℂ) x - D) := by
      have heq : algebraMap ℝ (Matrix n n ℂ) x - D =
          diagonal (fun i ↦ ((x - d i : ℝ) : ℂ)) := by
        ext i j
        by_cases hij : i = j <;>
          simp [Algebra.algebraMap_eq_smul_one, D, hij]
      rw [heq, Matrix.isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero,
        Finset.prod_ne_zero_iff]
      intro i _
      exact Complex.ofReal_ne_zero.mpr
        (sub_ne_zero.mpr fun h ↦ hxs (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩))
    exact hx hunit
  have hcongr : cfc f D = cfc (fun x ↦ q.eval x) D :=
    cfc_congr fun x hx ↦ (hq x (hspec x hx)).symm
  rw [hcongr, cfc_polynomial q D hD]
  let φ : (n → ℝ) →ₐ[ℝ] Matrix n n ℂ :=
    { toFun := fun v ↦ diagonal (fun i ↦ (v i : ℂ))
      map_one' := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      map_mul' := fun u v ↦ by ext i j; by_cases hij : i = j <;> simp [hij]
      map_zero' := by ext i j; simp
      map_add' := fun u v ↦ by ext i j; by_cases hij : i = j <;> simp [hij]
      commutes' := fun r ↦ by
        ext i j
        by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij] }
  have hDφ : D = φ d := rfl
  rw [hDφ, Polynomial.aeval_algHom_apply φ d q]
  ext i j
  simp only [φ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, diagonal_apply]
  split_ifs with hij
  · subst hij
    congr 1
    rw [← hq (d i) (Finset.mem_image_of_mem d (Finset.mem_univ i))]
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ => simp
    | monomial k a => simp
  · rfl

private lemma cfc_conj_isometry {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {U : Matrix n m ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (f : ℝ → ℝ) :
    cfc f (Uᴴ * A * U) = Uᴴ * cfc f A * U := by
  have hB : (Uᴴ * A * U).IsHermitian := isHermitian_conjTranspose_mul_mul U hA
  have hinter : A * U = U * (Uᴴ * A * U) := by
    calc A * U = (U * Uᴴ) * A * U := by rw [hU1, Matrix.one_mul]
      _ = U * (Uᴴ * A * U) := by simp only [Matrix.mul_assoc]
  calc cfc f (Uᴴ * A * U)
      = (Uᴴ * U) * cfc f (Uᴴ * A * U) := by rw [hU2, Matrix.one_mul]
    _ = Uᴴ * (U * cfc f (Uᴴ * A * U)) := by rw [Matrix.mul_assoc]
    _ = Uᴴ * (cfc f A * U) := by rw [hA.cfc_mul_eq_mul_cfc hB hinter f]
    _ = Uᴴ * cfc f A * U := by rw [Matrix.mul_assoc]

private lemma cfc_fromBlocks_diag {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    cfc f (fromBlocks A 0 0 B) = fromBlocks (cfc f A) 0 0 (cfc f B) := by
  have hAB : (fromBlocks A 0 0 B).IsHermitian := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [hA.apply, hB.apply]
  let inlM : Matrix (m ⊕ n) m ℂ := of fun i j ↦ match i with
    | Sum.inl i' => if i' = j then 1 else 0
    | Sum.inr _ => 0
  let inrM : Matrix (m ⊕ n) n ℂ := of fun i j ↦ match i with
    | Sum.inl _ => 0
    | Sum.inr i' => if i' = j then 1 else 0
  have hinl : (fromBlocks A 0 0 B) * inlM = inlM * A := by
    ext i j
    rcases i with i | i <;> simp [inlM, Matrix.mul_apply]
  have hinr : (fromBlocks A 0 0 B) * inrM = inrM * B := by
    ext i j
    rcases i with i | i <;> simp [inrM, Matrix.mul_apply]
  have h1 : inlM * inlMᴴ + inrM * inrMᴴ = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [inlM, inrM, Matrix.mul_apply, Matrix.one_apply]
  have h2 : inlM * cfc f A * inlMᴴ + inrM * cfc f B * inrMᴴ =
      fromBlocks (cfc f A) 0 0 (cfc f B) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [inlM, inrM, Matrix.mul_apply]
  calc cfc f (fromBlocks A 0 0 B)
      = cfc f (fromBlocks A 0 0 B) * (inlM * inlMᴴ + inrM * inrMᴴ) := by
        rw [h1, Matrix.mul_one]
    _ = (cfc f (fromBlocks A 0 0 B) * inlM) * inlMᴴ +
          (cfc f (fromBlocks A 0 0 B) * inrM) * inrMᴴ := by
        simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = inlM * cfc f A * inlMᴴ + inrM * cfc f B * inrMᴴ := by
        rw [hAB.cfc_mul_eq_mul_cfc hA hinl f, hAB.cfc_mul_eq_mul_cfc hB hinr f]
    _ = fromBlocks (cfc f A) 0 0 (cfc f B) := h2

private lemma posDef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  have hH : (fromBlocks A 0 0 B).IsHermitian := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [hA.isHermitian.apply, hB.isHermitian.apply]
  refine PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have hsum : star x ⬝ᵥ (fromBlocks A 0 0 B) *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) +
        star (x ∘ Sum.inr) ⬝ᵥ B *ᵥ (x ∘ Sum.inr) := by
    simp [dotProduct, Matrix.mulVec, mul_add, Finset.sum_add_distrib]
  rw [hsum]
  by_cases h1 : x ∘ Sum.inl = 0
  · have h2 : x ∘ Sum.inr ≠ 0 := fun h2 ↦ hx <| funext fun i ↦ match i with
      | Sum.inl a => congrFun h1 a
      | Sum.inr b => congrFun h2 b
    have hnonneg : 0 ≤ star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) :=
      hA.posSemidef.dotProduct_mulVec_nonneg _
    exact add_pos_of_nonneg_of_pos hnonneg (hB.dotProduct_mulVec_pos h2)
  · have hnonneg : 0 ≤ star (x ∘ Sum.inr) ⬝ᵥ B *ᵥ (x ∘ Sum.inr) :=
      hB.posSemidef.dotProduct_mulVec_nonneg _
    exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h1) hnonneg

private lemma spectrum_pos_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) : ∀ x ∈ spectrum ℝ A, 0 < x := by
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact hA.eigenvalues_pos i

private lemma spectrum_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : ∀ x ∈ spectrum ℝ A, 0 ≤ x := by
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact hA.eigenvalues_nonneg i

private lemma posSemidef_cfc_sqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    cfc Real.sqrt A * cfc Real.sqrt A = A := by
  rw [← cfc_mul Real.sqrt Real.sqrt A
    (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  have hcongr : cfc (fun x ↦ Real.sqrt x * Real.sqrt x) A = cfc id A :=
    cfc_congr fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_posSemidef hA x hx)
  rw [hcongr, cfc_id ℝ A hA.isHermitian.isSelfAdjoint]

private lemma posDef_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) {f : ℝ → ℝ} (hf : ∀ x > 0, 0 < f x) :
    (cfc f A).PosDef := by
  rw [hA.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Unitary.isUnit_coe.posDef_star_right_conjugate_iff, posDef_diagonal_iff]
  intro i
  exact RCLike.ofReal_pos.mpr (hf _ (hA.eigenvalues_pos i))

private lemma posDef_cfc_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) {f : ℝ → ℝ} (hf : ∀ x > 0, 0 < f x) :
    cfc (fun x ↦ (f x)⁻¹) A = (cfc f A)⁻¹ := by
  have hS : (cfc f A).PosDef := posDef_cfc hA hf
  have hdet : IsUnit (cfc f A).det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  have hmul : cfc f A * cfc (fun x ↦ (f x)⁻¹) A = 1 := by
    rw [← cfc_mul f (fun x ↦ (f x)⁻¹) A
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
    have hcongr : cfc (fun x ↦ f x * (f x)⁻¹) A = cfc (1 : ℝ → ℝ) A :=
      cfc_congr fun x hx ↦ mul_inv_cancel₀ (hf x (spectrum_pos_of_posDef hA x hx)).ne'
    rw [hcongr, cfc_one ℝ A hA.isHermitian.isSelfAdjoint]
  calc cfc (fun x ↦ (f x)⁻¹) A
      = ((cfc f A)⁻¹ * cfc f A) * cfc (fun x ↦ (f x)⁻¹) A := by
        rw [nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (cfc f A)⁻¹ * (cfc f A * cfc (fun x ↦ (f x)⁻¹) A) := by rw [Matrix.mul_assoc]
    _ = (cfc f A)⁻¹ := by rw [hmul, Matrix.mul_one]

private lemma posDef_cfc_sqrt_mul_inv_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc Real.sqrt A * cfc (fun x ↦ (Real.sqrt x)⁻¹) A = 1 := by
  rw [← cfc_mul Real.sqrt (fun x ↦ (Real.sqrt x)⁻¹) A
    (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  have hcongr : cfc (fun x ↦ Real.sqrt x * (Real.sqrt x)⁻¹) A = cfc (1 : ℝ → ℝ) A :=
    cfc_congr fun x hx ↦
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (spectrum_pos_of_posDef hA x hx)).ne'
  rw [hcongr, cfc_one ℝ A hA.isHermitian.isSelfAdjoint]

private lemma posDef_cfc_inv_sqrt_mul_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc (fun x ↦ (Real.sqrt x)⁻¹) A * cfc Real.sqrt A = 1 := by
  rw [← cfc_mul (fun x ↦ (Real.sqrt x)⁻¹) Real.sqrt A
    (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  have hcongr : cfc (fun x ↦ (Real.sqrt x)⁻¹ * Real.sqrt x) A = cfc (1 : ℝ → ℝ) A :=
    cfc_congr fun x hx ↦
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (spectrum_pos_of_posDef hA x hx)).ne'
  rw [hcongr, cfc_one ℝ A hA.isHermitian.isSelfAdjoint]

private lemma posDef_cfc_inv_sqrt_mul_inv_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc (fun x ↦ (Real.sqrt x)⁻¹) A * cfc (fun x ↦ (Real.sqrt x)⁻¹) A = A⁻¹ := by
  rw [← cfc_mul (fun x ↦ (Real.sqrt x)⁻¹) (fun x ↦ (Real.sqrt x)⁻¹) A
    (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  have hcongr : cfc (fun x ↦ (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹) A = cfc (fun x ↦ x⁻¹) A :=
    cfc_congr fun x hx ↦ by
      have hxp := spectrum_pos_of_posDef hA x hx
      rw [← mul_inv, Real.mul_self_sqrt hxp.le]
  rw [hcongr]
  have hinv := posDef_cfc_inv hA (f := id) fun _ hx ↦ hx
  rw [cfc_id ℝ A hA.isHermitian.isSelfAdjoint] at hinv
  exact hinv

private lemma re_star_dotProduct_self_eq_norm_sq {k : Type*} [Fintype k] (w : k → ℂ) :
    ‖(WithLp.toLp 2 w : EuclideanSpace ℂ k)‖ ^ 2 = RCLike.re (star w ⬝ᵥ w) := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, WithLp.ofLp_toLp, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow]
  rfl

private lemma posSemidef_one_sub_mul_conjTranspose_of_conjTranspose_mul
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {K : Matrix n m ℂ} (hK : (1 - Kᴴ * K).PosSemidef) :
    (1 - K * Kᴴ).PosSemidef := by
  have hH : (1 - K * Kᴴ).IsHermitian :=
    isHermitian_one.sub (isHermitian_mul_conjTranspose_self K)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
  have h1 : ∀ u : m → ℂ,
      RCLike.re (star (K *ᵥ u) ⬝ᵥ (K *ᵥ u)) ≤ RCLike.re (star u ⬝ᵥ u) := by
    intro u
    have hu := (RCLike.nonneg_iff.mp (hK.dotProduct_mulVec_nonneg u)).1
    simp only [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hu
    have heq : star u ⬝ᵥ (Kᴴ * K) *ᵥ u = star (K *ᵥ u) ⬝ᵥ (K *ᵥ u) := by
      calc star u ⬝ᵥ (Kᴴ * K) *ᵥ u
          = star u ⬝ᵥ Kᴴ *ᵥ (K *ᵥ u) := by rw [mulVec_mulVec]
        _ = (star u ᵥ* Kᴴ) ⬝ᵥ (K *ᵥ u) := dotProduct_mulVec (star u) Kᴴ (K *ᵥ u)
        _ = star (K *ᵥ u) ⬝ᵥ (K *ᵥ u) := by rw [vecMul_conjTranspose, star_star]
    rwa [heq] at hu
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
  let y : EuclideanSpace ℂ m := WithLp.toLp 2 (Kᴴ *ᵥ v)
  let z : EuclideanSpace ℂ n := WithLp.toLp 2 (K *ᵥ (Kᴴ *ᵥ v))
  have hnorm_y_sq : ‖y‖ ^ 2 = RCLike.re (star (Kᴴ *ᵥ v) ⬝ᵥ (Kᴴ *ᵥ v)) :=
    re_star_dotProduct_self_eq_norm_sq _
  have hnorm_x_sq : ‖x‖ ^ 2 = RCLike.re (star v ⬝ᵥ v) :=
    re_star_dotProduct_self_eq_norm_sq _
  have hnorm_z_sq : ‖z‖ ^ 2 = RCLike.re (star (K *ᵥ (Kᴴ *ᵥ v)) ⬝ᵥ (K *ᵥ (Kᴴ *ᵥ v))) :=
    re_star_dotProduct_self_eq_norm_sq _
  have hKstar : star v ᵥ* K = star (Kᴴ *ᵥ v) := by
    calc star v ᵥ* K = star v ᵥ* Kᴴᴴ := by rw [conjTranspose_conjTranspose]
      _ = star (Kᴴ *ᵥ v) := by rw [vecMul_conjTranspose, star_star]
  have hinner : ⟪x, z⟫_ℂ = star (Kᴴ *ᵥ v) ⬝ᵥ (Kᴴ *ᵥ v) := by
    calc ⟪x, z⟫_ℂ = (K *ᵥ (Kᴴ *ᵥ v)) ⬝ᵥ star v := by
          simp only [x, z, EuclideanSpace.inner_eq_star_dotProduct]
      _ = star v ⬝ᵥ K *ᵥ (Kᴴ *ᵥ v) := dotProduct_comm _ _
      _ = (star v ᵥ* K) ⬝ᵥ (Kᴴ *ᵥ v) := dotProduct_mulVec (star v) K (Kᴴ *ᵥ v)
      _ = star (Kᴴ *ᵥ v) ⬝ᵥ (Kᴴ *ᵥ v) := by rw [hKstar]
  have hcs : ‖y‖ ^ 2 ≤ ‖x‖ * ‖z‖ := by
    rw [hnorm_y_sq, ← hinner]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm x z)
  have hzy : ‖z‖ ≤ ‖y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg z) (norm_nonneg y), hnorm_z_sq, hnorm_y_sq]
    exact h1 (Kᴴ *ᵥ v)
  have hyx : ‖y‖ ≤ ‖x‖ := by
    rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hypos
    · rw [← hy0]; exact norm_nonneg x
    · have hle : ‖y‖ * ‖y‖ ≤ ‖x‖ * ‖y‖ := by
        calc ‖y‖ * ‖y‖ = ‖y‖ ^ 2 := (sq ‖y‖).symm
          _ ≤ ‖x‖ * ‖z‖ := hcs
          _ ≤ ‖x‖ * ‖y‖ := mul_le_mul_of_nonneg_left hzy (norm_nonneg x)
      exact le_of_mul_le_mul_right hle hypos
  have hyx_sq : RCLike.re (star (Kᴴ *ᵥ v) ⬝ᵥ (Kᴴ *ᵥ v)) ≤ RCLike.re (star v ⬝ᵥ v) := by
    rw [← hnorm_y_sq, ← hnorm_x_sq]
    exact (sq_le_sq₀ (norm_nonneg y) (norm_nonneg x)).mpr hyx
  rw [RCLike.nonneg_iff]
  refine ⟨?_, ?_⟩
  · simp only [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, sub_nonneg]
    have heq : star v ⬝ᵥ (K * Kᴴ) *ᵥ v = star (Kᴴ *ᵥ v) ⬝ᵥ (Kᴴ *ᵥ v) := by
      calc star v ⬝ᵥ (K * Kᴴ) *ᵥ v
          = star v ⬝ᵥ K *ᵥ (Kᴴ *ᵥ v) := by rw [mulVec_mulVec]
        _ = (star v ᵥ* K) ⬝ᵥ (Kᴴ *ᵥ v) := dotProduct_mulVec (star v) K (Kᴴ *ᵥ v)
        _ = star (Kᴴ *ᵥ v) ⬝ᵥ (Kᴴ *ᵥ v) := by rw [hKstar]
    rwa [heq]
  · have hconj : star (star v ⬝ᵥ (1 - K * Kᴴ) *ᵥ v) = star v ⬝ᵥ (1 - K * Kᴴ) *ᵥ v := by
      calc star (star v ⬝ᵥ (1 - K * Kᴴ) *ᵥ v)
          = star ((1 - K * Kᴴ) *ᵥ v) ⬝ᵥ v :=
            (star_dotProduct ((1 - K * Kᴴ) *ᵥ v) v).symm
        _ = (star v ᵥ* (1 - K * Kᴴ)ᴴ) ⬝ᵥ v := by rw [vecMul_conjTranspose, star_star]
        _ = (star v ᵥ* (1 - K * Kᴴ)) ⬝ᵥ v := by rw [hH.eq]
        _ = star v ⬝ᵥ (1 - K * Kᴴ) *ᵥ v := (dotProduct_mulVec (star v) (1 - K * Kᴴ) v).symm
    exact RCLike.conj_eq_iff_im.mp hconj

private lemma exists_neg_eigenvector_of_not_posSemidef {k : ℕ}
    {X : Matrix (Fin k) (Fin k) ℂ} (hX : X.IsHermitian) (hnot : ¬ X.PosSemidef) :
    ∃ (μ : ℝ) (v : Fin k → ℂ), μ < 0 ∧ v ≠ 0 ∧ X *ᵥ v = (μ : ℂ) • v := by
  rw [hX.posSemidef_iff_eigenvalues_nonneg, Pi.le_def, not_forall] at hnot
  obtain ⟨i, hi⟩ := hnot
  replace hi : hX.eigenvalues i < 0 := lt_of_not_ge hi
  set U : Matrix (Fin k) (Fin k) ℂ := (hX.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)
  have hU2 : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hX.eigenvectorUnitary
  set v : Fin k → ℂ := U *ᵥ Pi.single i 1
  have hv : v ≠ 0 := fun h0 ↦ by
    have h1 : (Uᴴ * U) *ᵥ Pi.single i (1 : ℂ) = 0 := by
      rw [← mulVec_mulVec]
      change Uᴴ *ᵥ v = 0
      rw [h0, mulVec_zero]
    rw [hU2, one_mulVec] at h1
    have hi0 := congrFun h1 i
    simp at hi0
  refine ⟨hX.eigenvalues i, v, hi, hv, ?_⟩
  have hspec := hX.spectral_theorem
  calc X *ᵥ v
      = (U * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * Uᴴ) *ᵥ (U *ᵥ Pi.single i 1) := by
        conv_lhs => rw [hspec]
        rfl
    _ = U *ᵥ (diagonal (RCLike.ofReal ∘ hX.eigenvalues) *ᵥ ((Uᴴ * U) *ᵥ Pi.single i 1)) := by
        simp only [← mulVec_mulVec]
    _ = U *ᵥ (diagonal (RCLike.ofReal ∘ hX.eigenvalues) *ᵥ Pi.single i 1) := by
        rw [hU2, one_mulVec]
    _ = U *ᵥ (((hX.eigenvalues i : ℝ) : ℂ) • Pi.single i 1) := by
        congr 1
        ext j
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij]
    _ = ((hX.eigenvalues i : ℝ) : ℂ) • v := by
        rw [mulVec_smul]

end Helpers

/-! ### Section 1: Matrix and Operator Monotonicity on `(0, ∞)` -/

section OperatorMonotoneDef

/-- A function `f : ℝ → ℝ` is `k`-matrix monotone on `(0, ∞)` if for all positive definite
`k × k` complex matrices `A` and `B` with `A ≤ B` in the Loewner order, `cfc f A ≤ cfc f B`. -/
def MatrixMonotone (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ A B : Matrix (Fin k) (Fin k) ℂ,
    A.PosDef → B.PosDef → (B - A).PosSemidef → (cfc f B - cfc f A).PosSemidef

theorem matrixMonotone_def (k : ℕ) (f : ℝ → ℝ) :
    MatrixMonotone k f = ∀ A B : Matrix (Fin k) (Fin k) ℂ,
      A.PosDef → B.PosDef → (B - A).PosSemidef → (cfc f B - cfc f A).PosSemidef := by
  rfl

theorem matrixMonotone_iff (k : ℕ) (f : ℝ → ℝ) :
    MatrixMonotone k f ↔ ∀ A B : Matrix (Fin k) (Fin k) ℂ,
      A.PosDef → B.PosDef → (B - A).PosSemidef → (cfc f B - cfc f A).PosSemidef :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is operator monotone on `(0, ∞)` if it is `k`-matrix monotone for
every finite dimension `k : ℕ`. -/
def OperatorMonotone (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, MatrixMonotone k f

theorem operatorMonotone_def (f : ℝ → ℝ) :
    OperatorMonotone f = ∀ k : ℕ, MatrixMonotone k f := by
  rfl

theorem operatorMonotone_iff (f : ℝ → ℝ) :
    OperatorMonotone f ↔ ∀ k : ℕ, MatrixMonotone k f :=
  Iff.rfl

theorem OperatorMonotone.matrixMonotone {f : ℝ → ℝ} (hf : OperatorMonotone f) (k : ℕ) :
    MatrixMonotone k f :=
  hf k

/-- Transfer of operator monotonicity from `Fin k` matrices to arbitrary finite index types. -/
theorem OperatorMonotone.posSemidef_cfc_sub {n : Type*} [Fintype n] [DecidableEq n]
    {f : ℝ → ℝ} (hf : OperatorMonotone f) {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : (B - A).PosSemidef) :
    (cfc f B - cfc f A).PosSemidef := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have hsubm : (B.submatrix e e - A.submatrix e e).PosSemidef := by
    simpa only [submatrix_sub, Pi.sub_apply] using hAB.submatrix e
  have hsub := hf (Fintype.card n) (A.submatrix e e) (B.submatrix e e)
    (hA.submatrix e.injective) (hB.submatrix e.injective) hsubm
  rw [cfc_submatrix_equiv e f B, cfc_submatrix_equiv e f A] at hsub
  have hsub2 : ((cfc f B - cfc f A).submatrix e e).PosSemidef := by
    simpa only [submatrix_sub, Pi.sub_apply] using hsub
  exact (posSemidef_submatrix_equiv e).mp hsub2

/-- Downward dimension monotonicity: `(k + 1)`-matrix monotonicity implies `k`-matrix
monotonicity via block diagonal padding by `1`. -/
theorem MatrixMonotone.mono_succ {k : ℕ} {f : ℝ → ℝ} (hf : MatrixMonotone (k + 1) f) :
    MatrixMonotone k f := by
  intro A B hA hB hAB
  let e : Fin (k + 1) ≃ Fin k ⊕ Fin 1 := finSumFinEquiv.symm
  let A' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    (fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)).submatrix e e
  let B' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    (fromBlocks B 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)).submatrix e e
  have hA' : A'.PosDef := (posDef_fromBlocks_diag hA PosDef.one).submatrix e.injective
  have hB' : B'.PosDef := (posDef_fromBlocks_diag hB PosDef.one).submatrix e.injective
  have hblk : fromBlocks B 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      fromBlocks (B - A) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  have hpsd : (fromBlocks (B - A) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      rcases i with i | i <;> rcases j with j | j
      · have h := hAB.isHermitian.apply i j
        simpa only [sub_apply, conjTranspose_apply, fromBlocks_apply₁₁] using h
      · simp
      · simp
      · simp
    · have hsum : star x ⬝ᵥ (fromBlocks (B - A) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ x =
          star (x ∘ Sum.inl) ⬝ᵥ (B - A) *ᵥ (x ∘ Sum.inl) := by
        simp [dotProduct, Matrix.mulVec, mul_add, Finset.sum_add_distrib]
      rw [hsum]
      exact hAB.dotProduct_mulVec_nonneg _
  have hAB' : (B' - A').PosSemidef := by
    have h1 := hpsd.submatrix e
    rw [← hblk, submatrix_sub, Pi.sub_apply, Pi.sub_apply] at h1
    exact h1
  have hcfc := hf A' B' hA' hB' hAB'
  rw [cfc_submatrix_equiv e, cfc_submatrix_equiv e,
    cfc_fromBlocks_diag hB.isHermitian isHermitian_one,
    cfc_fromBlocks_diag hA.isHermitian isHermitian_one] at hcfc
  have hcfc2 :
      ((fromBlocks (cfc f B) 0 0 (cfc f (1 : Matrix (Fin 1) (Fin 1) ℂ)) -
        fromBlocks (cfc f A) 0 0 (cfc f (1 : Matrix (Fin 1) (Fin 1) ℂ))).submatrix
          e e).PosSemidef := by
    rwa [submatrix_sub, Pi.sub_apply, Pi.sub_apply]
  rw [posSemidef_submatrix_equiv] at hcfc2
  have hcomp := hcfc2.submatrix Sum.inl
  have hcomp_eq : (fromBlocks (cfc f B) 0 0 (cfc f (1 : Matrix (Fin 1) (Fin 1) ℂ)) -
      fromBlocks (cfc f A) 0 0 (cfc f (1 : Matrix (Fin 1) (Fin 1) ℂ))).submatrix Sum.inl Sum.inl =
      cfc f B - cfc f A := by
    ext i j; simp
  rwa [hcomp_eq] at hcomp

theorem operatorMonotone_const (c : ℝ) : OperatorMonotone (fun _ ↦ c) := by
  intro k A B hA hB _
  rw [cfc_const c B hB.isHermitian.isSelfAdjoint,
    cfc_const c A hA.isHermitian.isSelfAdjoint, sub_self]
  exact PosSemidef.zero

theorem operatorMonotone_id : OperatorMonotone id := by
  intro k A B hA hB hAB
  rwa [cfc_id ℝ B hB.isHermitian.isSelfAdjoint, cfc_id ℝ A hA.isHermitian.isSelfAdjoint]

theorem OperatorMonotone.add {f g : ℝ → ℝ} (hf : OperatorMonotone f)
    (hg : OperatorMonotone g) : OperatorMonotone (fun x ↦ f x + g x) := by
  intro k A B hA hB hAB
  rw [cfc_add B f g (B.finite_real_spectrum.continuousOn _) (B.finite_real_spectrum.continuousOn _),
    cfc_add A f g (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    add_sub_add_comm]
  exact (hf k A B hA hB hAB).add (hg k A B hA hB hAB)

theorem OperatorMonotone.smul {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ} (hf : OperatorMonotone f) :
    OperatorMonotone (fun x ↦ c * f x) := by
  intro k A B hA hB hAB
  rw [cfc_mul (fun _ ↦ c) f B
      (B.finite_real_spectrum.continuousOn _) (B.finite_real_spectrum.continuousOn _),
    cfc_mul (fun _ ↦ c) f A
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    cfc_const c B hB.isHermitian.isSelfAdjoint,
    cfc_const c A hA.isHermitian.isSelfAdjoint,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, ← smul_sub]
  exact (hf k A B hA hB hAB).smul hc

end OperatorMonotoneDef

/-! ### Section 2: Continuity and Concavity from `2 × 2` Matrix Monotonicity -/

section ConcavityAndContinuity

/-- `1 × 1` matrix monotonicity implies scalar monotonicity on `(0, ∞)`. -/
theorem MatrixMonotone.monotoneOn {f : ℝ → ℝ} (hf : MatrixMonotone 1 f) :
    MonotoneOn f (Set.Ioi 0) := by
  intro a ha b hb hab
  let A : Matrix (Fin 1) (Fin 1) ℂ := diagonal (fun _ : Fin 1 ↦ (a : ℂ))
  let B : Matrix (Fin 1) (Fin 1) ℂ := diagonal (fun _ : Fin 1 ↦ (b : ℂ))
  have hA : A.PosDef := posDef_diagonal_iff.mpr fun _ ↦ RCLike.ofReal_pos.mpr ha
  have hB : B.PosDef := posDef_diagonal_iff.mpr fun _ ↦ RCLike.ofReal_pos.mpr hb
  have hAB : (B - A).PosSemidef := by
    have hsub : B - A = diagonal (fun _ : Fin 1 ↦ ((b - a : ℝ) : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; simp [A, B]
    rw [hsub, posSemidef_diagonal_iff]
    intro _; exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hab)
  have hcfc := hf A B hA hB hAB
  have hBcfc : cfc f B = diagonal (fun _ : Fin 1 ↦ (f b : ℂ)) := cfc_diagonal _ f
  have hAcfc : cfc f A = diagonal (fun _ : Fin 1 ↦ (f a : ℂ)) := cfc_diagonal _ f
  have hsub2 : cfc f B - cfc f A = diagonal (fun _ : Fin 1 ↦ ((f b - f a : ℝ) : ℂ)) := by
    rw [hBcfc, hAcfc]
    ext i j; fin_cases i; fin_cases j; simp
  rw [hsub2, posSemidef_diagonal_iff] at hcfc
  have h0 : 0 ≤ f b - f a := RCLike.ofReal_nonneg.mp (hcfc 0)
  linarith

private lemma combo_le_add_pos_of_matrixMonotone_two {f : ℝ → ℝ} (hf : MatrixMonotone 2 f)
    {a b s t δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (hδ : 0 < δ) :
    s * f a + t * f b ≤ f (s * a + t * b + δ) := by
  have hs1 : s = 1 - t := by linarith
  subst hs1
  set c : ℝ := Real.sqrt (1 - t)
  set d : ℝ := Real.sqrt t
  have hc2 : c ^ 2 = 1 - t := Real.sq_sqrt hs
  have hd2 : d ^ 2 = t := Real.sq_sqrt ht
  let U : Matrix (Fin 2) (Fin 2) ℂ := of ![![(c : ℂ), -(d : ℂ)], ![(d : ℂ), (c : ℂ)]]
  have hU1 : U * Uᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · suffices (c : ℂ) * c + (-d : ℂ) * (-d : ℂ) = 1 by
        simpa [U, Matrix.mul_apply] using this
      exact_mod_cast (by linarith [hc2, hd2] : c * c + (-d) * (-d) = 1)
    · suffices (c : ℂ) * d + (-d : ℂ) * c = 0 by
        simpa [U, Matrix.mul_apply] using this
      exact_mod_cast (by ring : c * d + (-d) * c = 0)
    · suffices (d : ℂ) * c + c * (-d : ℂ) = 0 by
        simpa [U, Matrix.mul_apply] using this
      exact_mod_cast (by ring : d * c + c * (-d) = 0)
    · suffices (d : ℂ) * d + (c : ℂ) * c = 1 by
        simpa [U, Matrix.mul_apply] using this
      exact_mod_cast (by linarith [hc2, hd2] : d * d + c * c = 1)
  have hU2 : Uᴴ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · suffices (c : ℂ) * c + (d : ℂ) * d = 1 by
        simpa [U, Matrix.mul_apply] using this
      exact_mod_cast (by linarith [hc2, hd2] : c * c + d * d = 1)
    · suffices (c : ℂ) * (-d : ℂ) + (d : ℂ) * c = 0 by
        simpa [U, Matrix.mul_apply] using this
      exact_mod_cast (by ring : c * (-d) + d * c = 0)
    · suffices (-d : ℂ) * c + (c : ℂ) * d = 0 by
        simpa [U, Matrix.mul_apply] using this
      exact_mod_cast (by ring : (-d) * c + c * d = 0)
    · suffices (-d : ℂ) * (-d : ℂ) + (c : ℂ) * c = 1 by
        simpa [U, Matrix.mul_apply] using this
      exact_mod_cast (by linarith [hc2, hd2] : (-d) * (-d) + c * c = 1)
  let D₁ : Matrix (Fin 2) (Fin 2) ℂ := diagonal (fun i : Fin 2 ↦ ((![a, b] i : ℝ) : ℂ))
  have hD₁ : D₁.PosDef := posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i
    · exact RCLike.ofReal_pos.mpr ha
    · exact RCLike.ofReal_pos.mpr hb
  let A : Matrix (Fin 2) (Fin 2) ℂ := U * D₁ * Uᴴ
  have hUinj : Function.Injective Uᴴ.mulVec := fun x y hxy ↦ by
    have h := congrArg (U *ᵥ ·) hxy
    simpa only [mulVec_mulVec, hU1, one_mulVec] using h
  have hA : A.PosDef := by
    simpa only [A, conjTranspose_conjTranspose] using hD₁.conjTranspose_mul_mul_same hUinj
  set x₀ : ℝ := (1 - t) * a + t * b
  set y₀ : ℝ := t * a + (1 - t) * b
  set β : ℝ := c * d * (a - b)
  set M : ℝ := y₀ + (β ^ 2 + 1) / δ
  have hy₀ : 0 < y₀ := by
    by_cases ht0 : t = 0
    · subst ht0; simpa [y₀] using hb
    · by_cases ht1 : t = 1
      · subst ht1; simpa [y₀] using ha
      · exact add_pos (mul_pos (lt_of_le_of_ne ht (Ne.symm ht0)) ha)
          (mul_pos (lt_of_le_of_ne hs fun h ↦ ht1 (by linarith)) hb)
  have hM : 0 < M := add_pos hy₀ (div_pos (by positivity) hδ)
  have hx₀ : 0 < x₀ := by
    by_cases ht0 : t = 0
    · subst ht0; simpa [x₀] using ha
    · by_cases ht1 : t = 1
      · subst ht1; simpa [x₀] using hb
      · exact add_pos (mul_pos (lt_of_le_of_ne hs fun h ↦ ht1 (by linarith)) ha)
          (mul_pos (lt_of_le_of_ne ht (Ne.symm ht0)) hb)
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    diagonal (fun i : Fin 2 ↦ ((![x₀ + δ, M] i : ℝ) : ℂ))
  have hB : B.PosDef := posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i
    · exact RCLike.ofReal_pos.mpr (add_pos hx₀ hδ)
    · exact RCLike.ofReal_pos.mpr hM
  have hA00 : A 0 0 = (x₀ : ℂ) := by
    simp only [A, U, D₁, Matrix.mul_apply, conjTranspose_apply, of_apply, diagonal_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add, RCLike.star_def,
      Complex.conj_ofReal, map_neg]
    exact_mod_cast (calc c * a * c + -d * b * -d
        = c ^ 2 * a + d ^ 2 * b := by ring
      _ = (1 - t) * a + t * b := by rw [hc2, hd2])
  have hA01 : A 0 1 = (β : ℂ) := by
    simp only [A, U, D₁, Matrix.mul_apply, conjTranspose_apply, of_apply, diagonal_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add, RCLike.star_def,
      Complex.conj_ofReal]
    exact_mod_cast (by ring : c * a * d + -d * b * c = c * d * (a - b))
  have hA10 : A 1 0 = (β : ℂ) := by
    simp only [A, U, D₁, Matrix.mul_apply, conjTranspose_apply, of_apply, diagonal_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add, RCLike.star_def,
      Complex.conj_ofReal, map_neg]
    exact_mod_cast (by ring : d * a * c + c * b * -d = c * d * (a - b))
  have hA11 : A 1 1 = (y₀ : ℂ) := by
    simp only [A, U, D₁, Matrix.mul_apply, conjTranspose_apply, of_apply, diagonal_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add, RCLike.star_def,
      Complex.conj_ofReal]
    exact_mod_cast (calc d * a * d + c * b * c
        = d ^ 2 * a + c ^ 2 * b := by ring
      _ = t * a + (1 - t) * b := by rw [hc2, hd2])
  have hAB : (B - A).PosSemidef := by
    have hH : (B - A).IsHermitian := hB.isHermitian.sub hA.isHermitian
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
    rw [RCLike.nonneg_iff]
    refine ⟨?_, ?_⟩
    · set γ : ℝ := M - y₀
      have hγ : δ * γ = β ^ 2 + 1 := by
        simp only [γ, M, add_sub_cancel_left]
        exact mul_div_cancel₀ _ hδ.ne'
      have hB00 : B 0 0 = ((x₀ + δ : ℝ) : ℂ) := by simp [B]
      have hB01 : B 0 1 = 0 := by simp [B]
      have hB10 : B 1 0 = 0 := by simp [B]
      have hB11 : B 1 1 = (M : ℂ) := by simp [B]
      have hdot : star v ⬝ᵥ (B - A) *ᵥ v =
          star (v 0) * ((B 0 0 - A 0 0) * v 0 + (B 0 1 - A 0 1) * v 1) +
            star (v 1) * ((B 1 0 - A 1 0) * v 0 + (B 1 1 - A 1 1) * v 1) := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      have hre : RCLike.re (star v ⬝ᵥ (B - A) *ᵥ v) =
          δ * ((v 0).re ^ 2 + (v 0).im ^ 2) -
            2 * β * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
            γ * ((v 1).re ^ 2 + (v 1).im ^ 2) := by
        have hre_coe (z : ℂ) : RCLike.re z = z.re := rfl
        rw [hdot, hB00, hB01, hB10, hB11, hA00, hA01, hA10, hA11, hre_coe]
        simp only [RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
          Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, γ]
        ring
      rw [hre]
      have hmul : 0 ≤ δ * (δ * ((v 0).re ^ 2 + (v 0).im ^ 2) -
          2 * β * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
          γ * ((v 1).re ^ 2 + (v 1).im ^ 2)) := by
        have hid : δ * (δ * ((v 0).re ^ 2 + (v 0).im ^ 2) -
            2 * β * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
            γ * ((v 1).re ^ 2 + (v 1).im ^ 2)) =
            (δ * (v 0).re - β * (v 1).re) ^ 2 + (δ * (v 0).im - β * (v 1).im) ^ 2 +
              (δ * γ - β ^ 2) * ((v 1).re ^ 2 + (v 1).im ^ 2) := by ring
        rw [hid, hγ]
        have h1 : β ^ 2 + 1 - β ^ 2 = 1 := by ring
        rw [h1]
        positivity
      exact nonneg_of_mul_nonneg_right hmul hδ
    · have hconj : star (star v ⬝ᵥ (B - A) *ᵥ v) = star v ⬝ᵥ (B - A) *ᵥ v := by
        calc star (star v ⬝ᵥ (B - A) *ᵥ v)
            = star ((B - A) *ᵥ v) ⬝ᵥ v := (star_dotProduct ((B - A) *ᵥ v) v).symm
          _ = (star v ᵥ* (B - A)ᴴ) ⬝ᵥ v := by rw [vecMul_conjTranspose, star_star]
          _ = (star v ᵥ* (B - A)) ⬝ᵥ v := by rw [hH.eq]
          _ = star v ⬝ᵥ (B - A) *ᵥ v := (dotProduct_mulVec (star v) (B - A) v).symm
      exact RCLike.conj_eq_iff_im.mp hconj
  have hcfc := hf A B hA hB hAB
  have hdiag0 := hcfc.diag_nonneg (i := 0)
  have hBcfc : cfc f B = diagonal (fun i : Fin 2 ↦ ((![f (x₀ + δ), f M] i : ℝ) : ℂ)) := by
    rw [cfc_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hAcfc : cfc f A = U * diagonal (fun i : Fin 2 ↦ ((![f a, f b] i : ℝ) : ℂ)) * Uᴴ := by
    have hAeq : A = Uᴴᴴ * D₁ * Uᴴ := by simp [A]
    rw [hAeq, cfc_conj_isometry hD₁.isHermitian (U := Uᴴ)
      (by simpa using hU2) (by simpa using hU1) f]
    simp only [D₁, cfc_diagonal, conjTranspose_conjTranspose]
    have hdiag_eq : diagonal (fun i : Fin 2 ↦ (f (![a, b] i) : ℂ)) =
        diagonal (fun i : Fin 2 ↦ ((![f a, f b] i : ℝ) : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hdiag_eq]
  have hBcfc00 : cfc f B 0 0 = (f (x₀ + δ) : ℂ) := by simp [hBcfc]
  have hAcfc00 : cfc f A 0 0 = (((1 - t) * f a + t * f b : ℝ) : ℂ) := by
    simp only [hAcfc, U, Matrix.mul_apply, conjTranspose_apply, of_apply, diagonal_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add, RCLike.star_def,
      Complex.conj_ofReal, map_neg]
    have hval : c * f a * c + -d * f b * -d = (1 - t) * f a + t * f b := by
      calc c * f a * c + -d * f b * -d
          = c ^ 2 * f a + d ^ 2 * f b := by ring
        _ = (1 - t) * f a + t * f b := by rw [hc2, hd2]
    exact_mod_cast hval
  rw [Matrix.sub_apply, hBcfc00, hAcfc00, ← Complex.ofReal_sub] at hdiag0
  have hdiff : 0 ≤ f (x₀ + δ) - ((1 - t) * f a + t * f b) := by
    simpa using (RCLike.nonneg_iff.mp hdiag0).1
  linarith

/-- `2 × 2` matrix monotonicity of a positive function on `(0, ∞)` implies concavity on `(0, ∞)`. -/
theorem MatrixMonotone.concaveOn {f : ℝ → ℝ} (hf : MatrixMonotone 2 f)
    (hfpos : ∀ x > 0, 0 < f x) : ConcaveOn ℝ (Set.Ioi 0) f := by
  have hmono1 : MatrixMonotone 1 f := hf.mono_succ
  have hmonoOn : MonotoneOn f (Set.Ioi 0) := hmono1.monotoneOn
  have hright : ∀ x₀ : ℝ, 0 < x₀ → Tendsto (fun δ : ℝ ↦ f (x₀ + δ)) (𝓝[>] 0) (𝓝 (f x₀)) := by
    intro x₀ hx₀
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hfx₀ : 0 < f x₀ := hfpos x₀ hx₀
    refine ⟨min (x₀ / 4) (ε * x₀ / (8 * f x₀)), lt_min (by positivity) (by positivity), ?_⟩
    intro δ hδmem hδdist
    have hδpos : 0 < δ := hδmem
    rw [Real.dist_eq, sub_zero, abs_of_pos hδpos] at hδdist
    have hδ1 : δ < x₀ / 4 := lt_of_lt_of_le hδdist (min_le_left _ _)
    have hδ2 : δ < ε * x₀ / (8 * f x₀) := lt_of_lt_of_le hδdist (min_le_right _ _)
    have hden : 0 < x₀ + 2 * δ := by linarith
    have hnum : 0 < x₀ - 2 * δ := by linarith
    set s' : ℝ := (x₀ - 2 * δ) / (x₀ + 2 * δ)
    set t' : ℝ := 4 * δ / (x₀ + 2 * δ)
    have hst' : s' + t' = 1 := by
      simp only [s', t']
      field_simp
      ring
    have hcomb : s' * (x₀ + δ) + t' * (x₀ / 2) + δ = x₀ := by
      simp only [s', t']
      field_simp
      ring
    have hineq := combo_le_add_pos_of_matrixMonotone_two hf (a := x₀ + δ) (b := x₀ / 2)
      (s := s') (t := t') (δ := δ) (by linarith) (by linarith)
      (div_nonneg hnum.le hden.le) (div_nonneg (by linarith) hden.le) hst' hδpos
    rw [hcomb] at hineq
    have ht'pos : 0 < t' * f (x₀ / 2) :=
      mul_pos (div_pos (by linarith) hden) (hfpos (x₀ / 2) (by linarith))
    have hs'le : s' * f (x₀ + δ) ≤ f x₀ := by linarith
    have hub : f (x₀ + δ) ≤ ((x₀ + 2 * δ) / (x₀ - 2 * δ)) * f x₀ := by
      have h1 : f (x₀ + δ) = s'⁻¹ * (s' * f (x₀ + δ)) := by
        have hs'ne : s' ≠ 0 := (div_pos hnum hden).ne'
        rw [inv_mul_cancel_left₀ hs'ne]
      rw [h1]
      calc s'⁻¹ * (s' * f (x₀ + δ))
          ≤ s'⁻¹ * f x₀ :=
            mul_le_mul_of_nonneg_left hs'le (inv_nonneg.mpr (div_nonneg hnum.le hden.le))
        _ = ((x₀ + 2 * δ) / (x₀ - 2 * δ)) * f x₀ := by simp [s', inv_div]
    have hlb : f x₀ ≤ f (x₀ + δ) :=
      hmonoOn hx₀ (by linarith : 0 < x₀ + δ) (by linarith)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlb)]
    have hdiff : ((x₀ + 2 * δ) / (x₀ - 2 * δ)) * f x₀ - f x₀ =
        (4 * f x₀ / (x₀ - 2 * δ)) * δ := by
      field_simp
      ring
    have hbound1 : (4 * f x₀ / (x₀ - 2 * δ)) * δ ≤ (8 * f x₀ / x₀) * δ := by
      refine mul_le_mul_of_nonneg_right ?_ hδpos.le
      rw [div_le_div_iff₀ hnum hx₀]
      nlinarith
    have hbound2 : (8 * f x₀ / x₀) * δ < ε := by
      rw [← lt_div_iff₀' (by positivity : 0 < 8 * f x₀ / x₀)]
      simpa only [div_div_eq_mul_div, mul_comm ε x₀] using hδ2
    linarith
  refine ⟨convex_Ioi 0, fun a ha b hb s t hs ht hst ↦ ?_⟩
  have hx₀ : 0 < s * a + t * b := by
    rcases eq_or_lt_of_le ht with rfl | htpos
    · simpa [show s = 1 by linarith] using ha
    · rcases eq_or_lt_of_le hs with rfl | hspos
      · simpa [show t = 1 by linarith] using hb
      · exact add_pos (mul_pos hspos ha) (mul_pos htpos hb)
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, s * f a + t * f b ≤ f (s * a + t * b + δ) :=
    eventually_nhdsWithin_of_forall fun δ hδ ↦
      combo_le_add_pos_of_matrixMonotone_two hf ha hb hs ht hst hδ
  simp only [smul_eq_mul]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (hright (s * a + t * b) hx₀) hev

/-- `2 × 2` matrix monotonicity of a positive function on `(0, ∞)` implies continuity on
`(0, ∞)`. -/
theorem MatrixMonotone.continuousOn {f : ℝ → ℝ} (hf : MatrixMonotone 2 f)
    (hfpos : ∀ x > 0, 0 < f x) : ContinuousOn f (Set.Ioi 0) :=
  (hf.concaveOn hfpos).continuousOn isOpen_Ioi

end ConcavityAndContinuity

/-! ### Section 3: Hansen's Operator Inequality and Contraction Inversion -/

section HansenInequality

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- **Hansen's operator inequality**: if `f` is operator monotone and positive on `(0, ∞)`,
`A > 0`, `B > 0`, `Kᴴ K ≤ 1`, and `Kᴴ B K ≤ A`, then `Kᴴ f(B) K ≤ f(A)`. -/
theorem OperatorMonotone.hansen_inequality
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {f : ℝ → ℝ} (hf : OperatorMonotone f)
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} {K : Matrix n m ℂ}
    (hA : A.PosDef) (hB : B.PosDef)
    (hK : (1 - Kᴴ * K).PosSemidef) (hABK : (A - Kᴴ * B * K).PosSemidef)
    (hfpos : ∀ x > 0, 0 < f x) :
    (cfc f A - Kᴴ * cfc f B * K).PosSemidef := by
  by_cases hm : Nonempty m
  · let _ : Nonempty m := hm
    set S₁ : Matrix m m ℂ := 1 - Kᴴ * K
    set S₂ : Matrix n n ℂ := 1 - K * Kᴴ
    have hS₁ : S₁.PosSemidef := hK
    have hS₂ : S₂.PosSemidef := posSemidef_one_sub_mul_conjTranspose_of_conjTranspose_mul hK
    set D : Matrix m m ℂ := cfc Real.sqrt S₁
    set D' : Matrix n n ℂ := cfc Real.sqrt S₂
    have hD_herm : D.IsHermitian := (cfc_predicate Real.sqrt S₁).isHermitian
    have hD'_herm : D'.IsHermitian := (cfc_predicate Real.sqrt S₂).isHermitian
    have hDD : D * D = S₁ := posSemidef_cfc_sqrt_mul_self hS₁
    have hD'D' : D' * D' = S₂ := posSemidef_cfc_sqrt_mul_self hS₂
    have hKD : D' * K = K * D := by
      have hS2K : S₂ * K = K * S₁ := by
        simp only [S₁, S₂, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_assoc]
      exact hS₂.isHermitian.cfc_mul_eq_mul_cfc hS₁.isHermitian hS2K Real.sqrt
    have hKHD' : Kᴴ * D' = D * Kᴴ := by
      have h := congrArg conjTranspose hKD
      simpa only [conjTranspose_mul, hD_herm.eq, hD'_herm.eq] using h
    let U : Matrix (n ⊕ m) (m ⊕ n) ℂ := fromBlocks K D' D (-Kᴴ)
    have hUconj : Uᴴ = fromBlocks Kᴴ D D' (-K) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [U, hD_herm.apply, hD'_herm.apply]
    have hUUH : U * Uᴴ = 1 := by
      rw [hUconj, fromBlocks_multiply, ← fromBlocks_one]
      congr 1
      · calc K * Kᴴ + D' * D' = K * Kᴴ + (1 - K * Kᴴ) := by rw [hD'D']
          _ = 1 := by abel
      · rw [Matrix.mul_neg, ← sub_eq_add_neg, hKD, sub_self]
      · rw [Matrix.neg_mul, ← sub_eq_add_neg, hKHD', sub_self]
      · rw [hDD, Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_add_cancel]
    have hUHU : Uᴴ * U = 1 := by
      rw [hUconj, fromBlocks_multiply, ← fromBlocks_one]
      congr 1
      · calc Kᴴ * K + D * D = Kᴴ * K + (1 - Kᴴ * K) := by rw [hDD]
          _ = 1 := by abel
      · rw [Matrix.mul_neg, ← sub_eq_add_neg, hKHD', sub_self]
      · rw [Matrix.neg_mul, ← sub_eq_add_neg, hKD, sub_self]
      · rw [hD'D', Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_add_cancel]
    have hstep : ∀ δ : ℝ, 0 < δ →
        (cfc f (A + δ • (1 : Matrix m m ℂ)) - Kᴴ * cfc f B * K).PosSemidef := by
      intro δ hδ
      set ε : ℝ := δ / 2
      have hε : 0 < ε := by positivity
      have hδε : 0 < δ - ε := by simp only [ε]; linarith
      let P₁₁ : Matrix m m ℂ :=
        (A - Kᴴ * B * K) + (δ - ε) • (1 : Matrix m m ℂ) + ε • (Kᴴ * K)
      have hP₁₁ : P₁₁.PosDef :=
        ((PosDef.one.smul hδε).posSemidef_add hABK).add_posSemidef
          ((posSemidef_conjTranspose_mul_self K).smul hε.le)
      let P₁₂ : Matrix m n ℂ := -(Kᴴ * B * D' - ε • (D * Kᴴ))
      let Q : Matrix n n ℂ :=
        D' * B * D' + ε • (K * Kᴴ) + P₁₂ᴴ * P₁₁⁻¹ * P₁₂
      have hQ_herm : Q.IsHermitian := by
        have h1 : (D' * B * D').IsHermitian := by
          simpa only [hD'_herm.eq] using isHermitian_conjTranspose_mul_mul D' hB.isHermitian
        have h2 : (ε • (K * Kᴴ)).IsHermitian :=
          ((posSemidef_self_mul_conjTranspose K).smul hε.le).isHermitian
        have h3 : (P₁₂ᴴ * P₁₁⁻¹ * P₁₂).IsHermitian :=
          isHermitian_conjTranspose_mul_mul P₁₂ hP₁₁.inv.isHermitian
        exact (h1.add h2).add h3
      set M : ℝ := ‖Q‖ + 1
      have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg Q) zero_lt_one
      let X : Matrix (n ⊕ m) (n ⊕ m) ℂ := fromBlocks B 0 0 (ε • (1 : Matrix m m ℂ))
      have hX : X.PosDef := posDef_fromBlocks_diag hB (PosDef.one.smul hε)
      have hUinj : Function.Injective U.mulVec := fun x y hxy ↦ by
        have h := congrArg (Uᴴ *ᵥ ·) hxy
        simpa only [mulVec_mulVec, hUHU, one_mulVec] using h
      have hUXU : (Uᴴ * X * U).PosDef := hX.conjTranspose_mul_mul_same hUinj
      let Y : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
        fromBlocks (A + δ • (1 : Matrix m m ℂ)) 0 0 (M • (1 : Matrix n n ℂ))
      have hY : Y.PosDef :=
        posDef_fromBlocks_diag
          (hA.add_posSemidef (PosSemidef.one.smul hδ.le)) (PosDef.one.smul hM)
      have hUXU_eq : Uᴴ * X * U = fromBlocks
          (Kᴴ * B * K + ε • (1 - Kᴴ * K))
          (Kᴴ * B * D' - ε • (D * Kᴴ))
          (D' * B * K - ε • (K * D))
          (D' * B * D' + ε • (K * Kᴴ)) := by
        rw [hUconj, fromBlocks_multiply, fromBlocks_multiply]
        congr 1
        · simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul,
            smul_mul_assoc, Matrix.mul_one, hDD, S₁, Matrix.mul_assoc]
        · simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg,
            Matrix.mul_smul, Matrix.mul_one, ← sub_eq_add_neg, Matrix.mul_assoc]
          rw [Matrix.smul_mul]
        · simp only [Matrix.mul_zero, add_zero, smul_neg, zero_sub, Matrix.neg_mul,
            Matrix.mul_smul, Matrix.mul_one, ← sub_eq_add_neg, Matrix.mul_assoc]
          rw [Matrix.smul_mul]
        · simp only [Matrix.mul_zero, add_zero, zero_add, smul_neg, Matrix.neg_mul,
            Matrix.mul_neg, neg_neg, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
          rw [Matrix.smul_mul]
      have hYsub : Y - Uᴴ * X * U = fromBlocks P₁₁ P₁₂ P₁₂ᴴ (M • (1 : Matrix n n ℂ) -
          (D' * B * D' + ε • (K * Kᴴ))) := by
        have hfb : Y - Uᴴ * X * U = fromBlocks
            ((A + δ • (1 : Matrix m m ℂ)) - (Kᴴ * B * K + ε • (1 - Kᴴ * K)))
            (0 - (Kᴴ * B * D' - ε • (D * Kᴴ)))
            (0 - (D' * B * K - ε • (K * D)))
            (M • (1 : Matrix n n ℂ) - (D' * B * D' + ε • (K * Kᴴ))) := by
          rw [hUXU_eq]
          ext i j
          rcases i with i | i <;> rcases j with j | j <;> simp [Y]
        rw [hfb]
        congr 1
        · simp only [P₁₁, smul_sub, sub_smul]
          abel
        · simp only [P₁₂, zero_sub]
        · simp only [P₁₂, zero_sub, conjTranspose_neg, conjTranspose_sub, conjTranspose_mul,
            conjTranspose_smul, hD'_herm.eq, hB.isHermitian.eq, hD_herm.eq, RCLike.star_def,
            conjTranspose_conjTranspose, conj_trivial, Matrix.mul_assoc]
      have hYUXU : (Y - Uᴴ * X * U).PosSemidef := by
        rw [hYsub]
        let _ := hP₁₁.isUnit.invertible
        rw [PosDef.fromBlocks₁₁ P₁₂ _ hP₁₁]
        have hschur : M • (1 : Matrix n n ℂ) - (D' * B * D' + ε • (K * Kᴴ)) -
            P₁₂ᴴ * P₁₁⁻¹ * P₁₂ = M • (1 : Matrix n n ℂ) - Q := by
          simp only [Q]; abel
        rw [hschur]
        have hQle : Q ≤ algebraMap ℝ (Matrix n n ℂ) ‖Q‖ :=
          IsSelfAdjoint.le_algebraMap_norm_self Q hQ_herm.isSelfAdjoint
        have hMle : algebraMap ℝ (Matrix n n ℂ) ‖Q‖ ≤ M • (1 : Matrix n n ℂ) := by
          rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff, ← sub_smul]
          exact PosSemidef.one.smul (by simp [M])
        have hle : Q ≤ M • (1 : Matrix n n ℂ) := hQle.trans hMle
        rwa [Matrix.le_iff] at hle
      have hcfc_diff := hf.posSemidef_cfc_sub hUXU hY hYUXU
      have hcfcY : cfc f Y = fromBlocks (cfc f (A + δ • (1 : Matrix m m ℂ))) 0 0
          (cfc f (M • (1 : Matrix n n ℂ))) :=
        cfc_fromBlocks_diag (hA.add_posSemidef (PosSemidef.one.smul hδ.le)).isHermitian
          (PosDef.one.smul hM).isHermitian f
      have hcfcUXU : cfc f (Uᴴ * X * U) =
          Uᴴ * fromBlocks (cfc f B) 0 0 (cfc f (ε • (1 : Matrix m m ℂ))) * U := by
        rw [cfc_conj_isometry hX.isHermitian hUUH hUHU f,
          cfc_fromBlocks_diag hB.isHermitian (PosDef.one.smul hε).isHermitian f]
      have hcfc_eps : cfc f (ε • (1 : Matrix m m ℂ)) = (f ε) • (1 : Matrix m m ℂ) := by
        have hdiag : ε • (1 : Matrix m m ℂ) = diagonal (fun _ : m ↦ (ε : ℂ)) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdiag, cfc_diagonal]
        ext i j; by_cases hij : i = j <;> simp [hij]
      have hcfcUXU11 : (cfc f (Uᴴ * X * U)).submatrix Sum.inl Sum.inl =
          Kᴴ * cfc f B * K + (f ε) • (D * D) := by
        rw [hcfcUXU, hcfc_eps, hUconj, fromBlocks_multiply, fromBlocks_multiply]
        ext i j
        simp [Matrix.smul_mul, Matrix.mul_smul]
      have hcomp : (cfc f (A + δ • (1 : Matrix m m ℂ)) -
          (Kᴴ * cfc f B * K + (f ε) • (D * D))).PosSemidef := by
        have hsubm : ((cfc f Y - cfc f (Uᴴ * X * U)).submatrix Sum.inl Sum.inl).PosSemidef :=
          hcfc_diff.submatrix Sum.inl
        rw [submatrix_sub, Pi.sub_apply, Pi.sub_apply] at hsubm
        have hY11 : (cfc f Y).submatrix Sum.inl Sum.inl = cfc f (A + δ • (1 : Matrix m m ℂ)) := by
          rw [hcfcY]; ext i j; simp
        rwa [hY11, hcfcUXU11] at hsubm
      have hrem : ((f ε) • (D * D)).PosSemidef := by
        have hDD_psd : (D * D).PosSemidef := by
          simpa only [hD_herm.eq] using posSemidef_conjTranspose_mul_self D
        exact hDD_psd.smul (hfpos ε hε).le
      have hsum := hcomp.add hrem
      have heq : cfc f (A + δ • (1 : Matrix m m ℂ)) -
          (Kᴴ * cfc f B * K + (f ε) • (D * D)) + (f ε) • (D * D) =
          cfc f (A + δ • (1 : Matrix m m ℂ)) - Kᴴ * cfc f B * K := by abel
      rwa [heq] at hsum
    have hfcont : ContinuousOn f (Set.Ioi 0) := (hf.matrixMonotone 2).continuousOn hfpos
    set c : ℝ := hA.isHermitian.minEigenvalue
    have hc : 0 < c := hA.minEigenvalue_pos
    let g : ℝ → ℝ := fun x ↦ f (max x c)
    have hgcont : Continuous g :=
      hfcont.comp_continuous (continuous_id.max continuous_const) fun x ↦
        lt_of_lt_of_le hc (le_max_right x c)
    have hg_eq : ∀ δ : ℝ, 0 ≤ δ → cfc f (A + δ • (1 : Matrix m m ℂ)) =
        cfc g (A + δ • (1 : Matrix m m ℂ)) := by
      intro δ hδ
      refine cfc_congr fun x hx ↦ ?_
      have hx' : x - δ ∈ spectrum ℝ A := by
        rw [spectrum.mem_iff] at hx ⊢
        have heq : algebraMap ℝ (Matrix m m ℂ) (x - δ) - A =
            algebraMap ℝ (Matrix m m ℂ) x - (A + δ • (1 : Matrix m m ℂ)) := by
          ext i j
          by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
          ring
        rwa [heq]
      rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx'
      obtain ⟨i, hi⟩ := hx'
      have hle : c ≤ x := by
        have hmin := hA.isHermitian.minEigenvalue_le_eigenvalues i
        linarith
      simp [g, max_eq_left hle]
    have htend1 : Tendsto (fun δ : ℝ ↦ A + δ • (1 : Matrix m m ℂ)) (𝓝[>] 0) (𝓝 A) := by
      have hcont : Continuous (fun δ : ℝ ↦ A + δ • (1 : Matrix m m ℂ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto
      simp only [zero_smul, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have htend2 : Tendsto (fun δ : ℝ ↦ cfc g (A + δ • (1 : Matrix m m ℂ)))
        (𝓝[>] 0) (𝓝 (cfc g A)) := by
      have hcfc_cont := TauCeti.continuousOn_matrix_cfc (n := m) (𝕜 := ℂ) hgcont
      refine (hcfc_cont A hA.isHermitian).tendsto.comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨htend1, eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ ?_⟩
      exact (hA.add_posSemidef (PosSemidef.one.smul (le_of_lt hδ))).isHermitian
    have htend3 : Tendsto (fun δ : ℝ ↦ cfc g (A + δ • (1 : Matrix m m ℂ)) - Kᴴ * cfc f B * K)
        (𝓝[>] 0) (𝓝 (cfc g A - Kᴴ * cfc f B * K)) :=
      htend2.sub tendsto_const_nhds
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        cfc g (A + δ • (1 : Matrix m m ℂ)) - Kᴴ * cfc f B * K ∈
          {M : Matrix m m ℂ | M.PosSemidef} := by
      refine eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ ?_
      change (cfc g (A + δ • (1 : Matrix m m ℂ)) - Kᴴ * cfc f B * K).PosSemidef
      rw [← hg_eq δ hδ.le]
      exact hstep δ hδ
    have hclosed : IsClosed {M : Matrix m m ℂ | M.PosSemidef} := isClosed_setOfPred_posSemidef
    have hmem := hclosed.mem_of_tendsto htend3 hev
    change (cfc g A - Kᴴ * cfc f B * K).PosSemidef at hmem
    have hA0 : cfc f A = cfc g A := by
      simpa only [zero_smul, add_zero] using hg_eq 0 le_rfl
    rwa [hA0]
  · have hempty : IsEmpty m := not_nonempty_iff.mp hm
    have hzero : cfc f A - Kᴴ * cfc f B * K = 0 := by
      ext i; exact False.elim (hempty.false i)
    rw [hzero]
    exact PosSemidef.zero

/-- **Contraction inversion for operator monotone functions**: under the hypotheses of
`OperatorMonotone.hansen_inequality`, `K f(A)⁻¹ Kᴴ ≤ f(B)⁻¹`. -/
theorem OperatorMonotone.cfc_inv_conj_le
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {f : ℝ → ℝ} (hf : OperatorMonotone f)
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} {K : Matrix n m ℂ}
    (hA : A.PosDef) (hB : B.PosDef)
    (hK : (1 - Kᴴ * K).PosSemidef) (hABK : (A - Kᴴ * B * K).PosSemidef)
    (hfpos : ∀ x > 0, 0 < f x) :
    (cfc (fun x ↦ (f x)⁻¹) B - K * cfc (fun x ↦ (f x)⁻¹) A * Kᴴ).PosSemidef := by
  set S : Matrix m m ℂ := cfc f A
  set T : Matrix n n ℂ := cfc f B
  have hS : S.PosDef := posDef_cfc hA hfpos
  have hT : T.PosDef := posDef_cfc hB hfpos
  set S_inv_sqrt : Matrix m m ℂ := cfc (fun x ↦ (Real.sqrt x)⁻¹) S
  set T_sqrt : Matrix n n ℂ := cfc Real.sqrt T
  set T_inv_sqrt : Matrix n n ℂ := cfc (fun x ↦ (Real.sqrt x)⁻¹) T
  have hS_inv_sqrt_H : S_inv_sqrt.IsHermitian :=
    (cfc_predicate (fun x ↦ (Real.sqrt x)⁻¹) S).isHermitian
  have hT_sqrt_H : T_sqrt.IsHermitian := (cfc_predicate Real.sqrt T).isHermitian
  have hT_inv_sqrt_H : T_inv_sqrt.IsHermitian :=
    (cfc_predicate (fun x ↦ (Real.sqrt x)⁻¹) T).isHermitian
  let W : Matrix n m ℂ := T_sqrt * K * S_inv_sqrt
  have hWhW : Wᴴ * W = S_inv_sqrt * (Kᴴ * T * K) * S_inv_sqrt := by
    simp only [W, conjTranspose_mul, hT_sqrt_H.eq, hS_inv_sqrt_H.eq]
    calc S_inv_sqrt * (Kᴴ * T_sqrt) * (T_sqrt * K * S_inv_sqrt)
        = S_inv_sqrt * (Kᴴ * (T_sqrt * T_sqrt) * K) * S_inv_sqrt := by
          simp only [Matrix.mul_assoc]
      _ = S_inv_sqrt * (Kᴴ * T * K) * S_inv_sqrt := by
          rw [posSemidef_cfc_sqrt_mul_self hT.posSemidef]
  have h1WhW : 1 - Wᴴ * W = S_inv_sqrt * (S - Kᴴ * T * K) * S_inv_sqrt := by
    have h1S : S_inv_sqrt * S * S_inv_sqrt = 1 := by
      have hcomm : Commute S_inv_sqrt S := by
        simpa only [S_inv_sqrt, cfc_id ℝ S hS.isHermitian.isSelfAdjoint] using
          cfc_commute_cfc (fun x ↦ (Real.sqrt x)⁻¹) id S
      calc S_inv_sqrt * S * S_inv_sqrt
          = S * (S_inv_sqrt * S_inv_sqrt) := by rw [hcomm.eq, Matrix.mul_assoc]
        _ = S * S⁻¹ := by rw [posDef_cfc_inv_sqrt_mul_inv_sqrt hS]
        _ = 1 := mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
    rw [hWhW, ← h1S]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hW_psd : (1 - Wᴴ * W).PosSemidef := by
    rw [h1WhW]
    have hhan := hf.hansen_inequality hA hB hK hABK hfpos
    simpa only [hS_inv_sqrt_H.eq] using hhan.conjTranspose_mul_mul_same S_inv_sqrt
  have hWWh_psd : (1 - W * Wᴴ).PosSemidef :=
    posSemidef_one_sub_mul_conjTranspose_of_conjTranspose_mul hW_psd
  have hWWh : W * Wᴴ = T_sqrt * (K * S⁻¹ * Kᴴ) * T_sqrt := by
    simp only [W, conjTranspose_mul, hT_sqrt_H.eq, hS_inv_sqrt_H.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S_inv_sqrt S_inv_sqrt, posDef_cfc_inv_sqrt_mul_inv_sqrt hS]
  have hconj : T_inv_sqrt * (1 - W * Wᴴ) * T_inv_sqrt = T⁻¹ - K * S⁻¹ * Kᴴ := by
    have h1T : T_inv_sqrt * T_inv_sqrt = T⁻¹ := posDef_cfc_inv_sqrt_mul_inv_sqrt hT
    have h1T' : T_inv_sqrt * T_sqrt = 1 := posDef_cfc_inv_sqrt_mul_sqrt hT
    have h1T'' : T_sqrt * T_inv_sqrt = 1 := posDef_cfc_sqrt_mul_inv_sqrt hT
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1T, hWWh]
    calc T⁻¹ - T_inv_sqrt * (T_sqrt * (K * S⁻¹ * Kᴴ) * T_sqrt) * T_inv_sqrt
        = T⁻¹ - (T_inv_sqrt * T_sqrt) * (K * S⁻¹ * Kᴴ) * (T_sqrt * T_inv_sqrt) := by
          simp only [Matrix.mul_assoc]
      _ = T⁻¹ - K * S⁻¹ * Kᴴ := by rw [h1T', h1T'', Matrix.one_mul, Matrix.mul_one]
  rw [posDef_cfc_inv hB hfpos, posDef_cfc_inv hA hfpos, ← hconj]
  simpa only [hT_inv_sqrt_H.eq] using hWWh_psd.conjTranspose_mul_mul_same T_inv_sqrt

/-- If `f` is operator monotone and positive on `(0, ∞)`, then `t ↦ t / f t` is also
operator monotone on `(0, ∞)`. -/
theorem OperatorMonotone.div_self {f : ℝ → ℝ} (hf : OperatorMonotone f)
    (hfpos : ∀ x > 0, 0 < f x) : OperatorMonotone (fun t ↦ t / f t) := by
  intro k A B hA hB hAB
  set A_sqrt : Matrix (Fin k) (Fin k) ℂ := cfc Real.sqrt A
  set A_inv_sqrt : Matrix (Fin k) (Fin k) ℂ := cfc (fun x ↦ (Real.sqrt x)⁻¹) A
  set B_sqrt : Matrix (Fin k) (Fin k) ℂ := cfc Real.sqrt B
  set B_inv_sqrt : Matrix (Fin k) (Fin k) ℂ := cfc (fun x ↦ (Real.sqrt x)⁻¹) B
  have hA_sqrt_H : A_sqrt.IsHermitian := (cfc_predicate Real.sqrt A).isHermitian
  have hB_sqrt_H : B_sqrt.IsHermitian := (cfc_predicate Real.sqrt B).isHermitian
  have hB_inv_sqrt_H : B_inv_sqrt.IsHermitian :=
    (cfc_predicate (fun x ↦ (Real.sqrt x)⁻¹) B).isHermitian
  let K : Matrix (Fin k) (Fin k) ℂ := B_inv_sqrt * A_sqrt
  have hinvAB : (A⁻¹ - B⁻¹).PosSemidef := by
    let _ := hA.isUnit.invertible
    let _ := hB.isUnit.invertible
    have hblk : (fromBlocks B (1 : Matrix (Fin k) (Fin k) ℂ) 1ᴴ A⁻¹).PosSemidef := by
      rw [PosDef.fromBlocks₂₂ B 1 hA.inv]
      simpa only [conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
        Matrix.inv_inv_of_invertible] using hAB
    rw [PosDef.fromBlocks₁₁ 1 A⁻¹ hB] at hblk
    simpa only [conjTranspose_one, Matrix.mul_one, Matrix.one_mul] using hblk
  have hK : (1 - Kᴴ * K).PosSemidef := by
    have h1A : A_sqrt * A⁻¹ * A_sqrt = 1 := by
      rw [← posDef_cfc_inv_sqrt_mul_inv_sqrt hA]
      calc A_sqrt * (A_inv_sqrt * A_inv_sqrt) * A_sqrt
          = (A_sqrt * A_inv_sqrt) * (A_inv_sqrt * A_sqrt) := by simp only [Matrix.mul_assoc]
        _ = 1 * 1 := by rw [posDef_cfc_sqrt_mul_inv_sqrt hA, posDef_cfc_inv_sqrt_mul_sqrt hA]
        _ = 1 := Matrix.one_mul 1
    have hKhK : Kᴴ * K = A_sqrt * B⁻¹ * A_sqrt := by
      simp only [K, conjTranspose_mul, hA_sqrt_H.eq, hB_inv_sqrt_H.eq]
      calc A_sqrt * B_inv_sqrt * (B_inv_sqrt * A_sqrt)
          = A_sqrt * (B_inv_sqrt * B_inv_sqrt) * A_sqrt := by simp only [Matrix.mul_assoc]
        _ = A_sqrt * B⁻¹ * A_sqrt := by rw [posDef_cfc_inv_sqrt_mul_inv_sqrt hB]
    have heq : 1 - Kᴴ * K = A_sqrt * (A⁻¹ - B⁻¹) * A_sqrt := by
      rw [← h1A, hKhK]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [heq]
    simpa only [hA_sqrt_H.eq] using hinvAB.conjTranspose_mul_mul_same A_sqrt
  have hABK : (A - Kᴴ * B * K).PosSemidef := by
    have hBcomm : Commute B_inv_sqrt B := by
      simpa only [B_inv_sqrt, cfc_id ℝ B hB.isHermitian.isSelfAdjoint] using
        cfc_commute_cfc (fun x ↦ (Real.sqrt x)⁻¹) id B
    have hBB : B_inv_sqrt * B * B_inv_sqrt = 1 := by
      calc B_inv_sqrt * B * B_inv_sqrt
          = B * (B_inv_sqrt * B_inv_sqrt) := by rw [hBcomm.eq, Matrix.mul_assoc]
        _ = B * B⁻¹ := by rw [posDef_cfc_inv_sqrt_mul_inv_sqrt hB]
        _ = 1 := mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit)
    have hKhBK : Kᴴ * B * K = A := by
      simp only [K, conjTranspose_mul, hA_sqrt_H.eq, hB_inv_sqrt_H.eq]
      calc A_sqrt * B_inv_sqrt * B * (B_inv_sqrt * A_sqrt)
          = A_sqrt * (B_inv_sqrt * B * B_inv_sqrt) * A_sqrt := by simp only [Matrix.mul_assoc]
        _ = A_sqrt * A_sqrt := by rw [hBB, Matrix.mul_one]
        _ = A := posSemidef_cfc_sqrt_mul_self hA.posSemidef
    rw [hKhBK, sub_self]
    exact PosSemidef.zero
  have hinv := hf.cfc_inv_conj_le hA hB hK hABK hfpos
  have hconj := hinv.conjTranspose_mul_mul_same B_sqrt
  rw [hB_sqrt_H.eq] at hconj
  have hmul_cfc : ∀ C : Matrix (Fin k) (Fin k) ℂ, C.PosDef →
      cfc Real.sqrt C * cfc (fun x ↦ (f x)⁻¹) C * cfc Real.sqrt C = cfc (fun t ↦ t / f t) C := by
    intro C hC
    rw [← cfc_mul Real.sqrt (fun x ↦ (f x)⁻¹) C
        (C.finite_real_spectrum.continuousOn _) (C.finite_real_spectrum.continuousOn _),
      ← cfc_mul (fun x ↦ Real.sqrt x * (f x)⁻¹) Real.sqrt C
        (C.finite_real_spectrum.continuousOn _) (C.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun x hx ↦ ?_
    have hxp := spectrum_pos_of_posDef hC x hx
    calc Real.sqrt x * (f x)⁻¹ * Real.sqrt x
        = (Real.sqrt x * Real.sqrt x) * (f x)⁻¹ := by ring
      _ = x * (f x)⁻¹ := by rw [Real.mul_self_sqrt hxp.le]
      _ = x / f x := (div_eq_mul_inv x (f x)).symm
  have hBK : B_sqrt * K = A_sqrt := by
    calc B_sqrt * (B_inv_sqrt * A_sqrt)
        = (B_sqrt * B_inv_sqrt) * A_sqrt := (Matrix.mul_assoc _ _ _).symm
      _ = A_sqrt := by rw [posDef_cfc_sqrt_mul_inv_sqrt hB, Matrix.one_mul]
  have heq : B_sqrt * (cfc (fun x ↦ (f x)⁻¹) B - K * cfc (fun x ↦ (f x)⁻¹) A * Kᴴ) * B_sqrt =
      cfc (fun t ↦ t / f t) B - cfc (fun t ↦ t / f t) A := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hmul_cfc B hB]
    congr 1
    calc B_sqrt * (K * cfc (fun x ↦ (f x)⁻¹) A * Kᴴ) * B_sqrt
        = (B_sqrt * K) * cfc (fun x ↦ (f x)⁻¹) A * (Kᴴ * B_sqrt) := by
          simp only [Matrix.mul_assoc]
      _ = A_sqrt * cfc (fun x ↦ (f x)⁻¹) A * A_sqrt := by
          have hKB : Kᴴ * B_sqrt = A_sqrt := by
            have h := congrArg conjTranspose hBK
            simpa only [conjTranspose_mul, hB_sqrt_H.eq, hA_sqrt_H.eq] using h
          rw [hBK, hKB]
      _ = cfc (fun t ↦ t / f t) A := hmul_cfc A hA
  rwa [heq] at hconj

end HansenInequality

/-! ### Section 4: Symmetric Normalized Operator Monotone Functions and RLD–SLD Sandwich -/

section SandwichAndWitnesses

/-- The right logarithmic derivative (RLD) Petz operator monotone function `t ↦ 2 * t / (1 + t)`. -/
noncomputable def fRLD (t : ℝ) : ℝ := 2 * t / (1 + t)

theorem fRLD_def (t : ℝ) : fRLD t = 2 * t / (1 + t) := by rfl

@[simp] theorem fRLD_apply (t : ℝ) : fRLD t = 2 * t / (1 + t) := by rfl

/-- The symmetric logarithmic derivative (SLD) Petz operator monotone function `t ↦ (1 + t) / 2`. -/
noncomputable def fSLD (t : ℝ) : ℝ := (1 + t) / 2

theorem fSLD_def (t : ℝ) : fSLD t = (1 + t) / 2 := by rfl

@[simp] theorem fSLD_apply (t : ℝ) : fSLD t = (1 + t) / 2 := by rfl

/-- The SLD generator `t ↦ (1 + t) / 2` is operator monotone on `(0, ∞)`. -/
theorem operatorMonotone_fSLD : OperatorMonotone fSLD := by
  have hfun : fSLD = fun t : ℝ ↦ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * id t := by
    ext t; simp [fSLD]; ring
  rw [hfun]
  exact (operatorMonotone_const 1).smul (by norm_num) |>.add
    (operatorMonotone_id.smul (by norm_num))

/-- The RLD generator `t ↦ 2 * t / (1 + t)` is operator monotone on `(0, ∞)`. -/
theorem operatorMonotone_fRLD : OperatorMonotone fRLD := by
  have h := operatorMonotone_fSLD.div_self fun x hx ↦ by simp; linarith
  have hfun : (fun t : ℝ ↦ t / fSLD t) = fRLD := by
    ext t
    simp only [fSLD, fRLD]
    rw [div_div_eq_mul_div, mul_comm t 2]
  rwa [hfun] at h

/-- The principal square root `Real.sqrt` is operator monotone on `(0, ∞)`. -/
theorem operatorMonotone_sqrt : OperatorMonotone Real.sqrt := by
  intro k A B hA hB hAB
  set S : Matrix (Fin k) (Fin k) ℂ := cfc Real.sqrt A
  set T : Matrix (Fin k) (Fin k) ℂ := cfc Real.sqrt B
  have hS : S.PosDef := posDef_cfc hA fun _ hx ↦ Real.sqrt_pos.mpr hx
  have hT : T.PosDef := posDef_cfc hB fun _ hx ↦ Real.sqrt_pos.mpr hx
  set X : Matrix (Fin k) (Fin k) ℂ := T - S
  have hX : X.IsHermitian := hT.isHermitian.sub hS.isHermitian
  by_contra hnot
  obtain ⟨μ, v, hμ, hv, heig⟩ := exists_neg_eigenvector_of_not_posSemidef hX hnot
  have hTTSS : T * T - S * S = X * T + S * X := by
    simp only [X, Matrix.sub_mul, Matrix.mul_sub]; abel
  have hBA : B - A = X * T + S * X := by
    rw [← hTTSS, posSemidef_cfc_sqrt_mul_self hB.posSemidef,
      posSemidef_cfc_sqrt_mul_self hA.posSemidef]
  have h1 : star v ⬝ᵥ (X * T) *ᵥ v = (μ : ℂ) * (star v ⬝ᵥ T *ᵥ v) := by
    calc star v ⬝ᵥ (X * T) *ᵥ v
        = star v ⬝ᵥ X *ᵥ (T *ᵥ v) := by rw [mulVec_mulVec]
      _ = (star v ᵥ* X) ⬝ᵥ (T *ᵥ v) := dotProduct_mulVec (star v) X (T *ᵥ v)
      _ = star (X *ᵥ v) ⬝ᵥ (T *ᵥ v) := by
          have hXH : X = Xᴴ := hX.eq.symm
          conv_lhs => rw [hXH, vecMul_conjTranspose, star_star]
      _ = (μ : ℂ) * (star v ⬝ᵥ T *ᵥ v) := by
          rw [heig, star_smul, smul_dotProduct, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
  have h2 : star v ⬝ᵥ (S * X) *ᵥ v = (μ : ℂ) * (star v ⬝ᵥ S *ᵥ v) := by
    rw [← mulVec_mulVec, heig, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hnonneg : 0 ≤ RCLike.re (star v ⬝ᵥ (B - A) *ᵥ v) := hAB.re_dotProduct_nonneg v
  have hre : RCLike.re (star v ⬝ᵥ (B - A) *ᵥ v) =
      μ * (RCLike.re (star v ⬝ᵥ T *ᵥ v) + RCLike.re (star v ⬝ᵥ S *ᵥ v)) := by
    rw [hBA, add_mulVec, dotProduct_add, h1, h2, ← mul_add]
    change Complex.re ((μ : ℂ) * _) = _
    simp [Complex.mul_re]
  have hposT : 0 < RCLike.re (star v ⬝ᵥ T *ᵥ v) := hT.re_dotProduct_pos hv
  have hposS : 0 < RCLike.re (star v ⬝ᵥ S *ᵥ v) := hS.re_dotProduct_pos hv
  have hprod_neg :
      μ * (RCLike.re (star v ⬝ᵥ T *ᵥ v) + RCLike.re (star v ⬝ᵥ S *ᵥ v)) < 0 :=
    mul_neg_of_neg_of_pos hμ (add_pos hposT hposS)
  linarith

private lemma le_fSLD_of_concaveOn {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 1)
    (hfsym : ∀ t > 0, f t = t * f t⁻¹) {t : ℝ} (ht : 0 < t) :
    f t ≤ fSLD t := by
  have h1t : 0 < 1 + t := by linarith
  set a : ℝ := (1 + t)⁻¹
  set b : ℝ := t / (1 + t)
  have ha : 0 ≤ a := inv_nonneg.mpr h1t.le
  have hb : 0 ≤ b := div_nonneg ht.le h1t.le
  have hab : a + b = 1 := by
    calc (1 + t)⁻¹ + t / (1 + t) = (1 + t) / (1 + t) := by ring
      _ = 1 := div_self h1t.ne'
  have hcomb : a * t + b * t⁻¹ = 1 := by
    calc (1 + t)⁻¹ * t + (t / (1 + t)) * t⁻¹
        = t / (1 + t) + (t * t⁻¹) / (1 + t) := by ring
      _ = (t + 1) / (1 + t) := by rw [mul_inv_cancel₀ ht.ne', add_div]
      _ = 1 := by rw [add_comm, div_self h1t.ne']
  have hineq := hconc.2 ht (inv_pos.mpr ht) ha hb hab
  simp only [smul_eq_mul, hcomb, hf1] at hineq
  have hsym_term : b * f t⁻¹ = a * f t := by
    calc b * f t⁻¹ = (t / (1 + t)) * f t⁻¹ := rfl
      _ = (1 + t)⁻¹ * (t * f t⁻¹) := by ring
      _ = a * f t := by rw [← hfsym t ht]
  rw [hsym_term, ← two_mul] at hineq
  have h2a : 2 * (a * f t) = (2 / (1 + t)) * f t := by simp only [a]; ring
  rw [h2a] at hineq
  calc f t = ((1 + t) / 2) * ((2 / (1 + t)) * f t) := by field_simp
    _ ≤ ((1 + t) / 2) * 1 := mul_le_mul_of_nonneg_left hineq (div_nonneg h1t.le zero_le_two)
    _ = fSLD t := by simp [fSLD]

/-- **Petz RLD–SLD sandwich**: every symmetric (`f t = t * f t⁻¹`), normalized (`f 1 = 1`),
positive operator monotone function `f` on `(0, ∞)` satisfies
`2 * t / (1 + t) ≤ f t ≤ (1 + t) / 2` for all `t > 0`. -/
theorem operatorMonotone_sandwich {f : ℝ → ℝ} (hf : OperatorMonotone f)
    (hfpos : ∀ x > 0, 0 < f x) (hf1 : f 1 = 1) (hfsym : ∀ t > 0, f t = t * f t⁻¹)
    {t : ℝ} (ht : 0 < t) :
    fRLD t ≤ f t ∧ f t ≤ fSLD t := by
  have hconc : ConcaveOn ℝ (Set.Ioi 0) f := (hf.matrixMonotone 2).concaveOn hfpos
  have hub : f t ≤ fSLD t := le_fSLD_of_concaveOn hconc hf1 hfsym ht
  let g : ℝ → ℝ := fun s ↦ s / f s
  have hg_om : OperatorMonotone g := hf.div_self hfpos
  have hg_pos : ∀ x > 0, 0 < g x := fun x hx ↦ div_pos hx (hfpos x hx)
  have hg1 : g 1 = 1 := by simp [g, hf1]
  have hgsym : ∀ s > 0, g s = s * g s⁻¹ := by
    intro s hs
    simp only [g]
    have hfs : f s = s * f s⁻¹ := hfsym s hs
    have hfsinv : f s⁻¹ ≠ 0 := (hfpos s⁻¹ (inv_pos.mpr hs)).ne'
    calc s / f s = s / (s * f s⁻¹) := by rw [hfs]
      _ = s * (s⁻¹ / f s⁻¹) := by field_simp
  have hg_conc : ConcaveOn ℝ (Set.Ioi 0) g := (hg_om.matrixMonotone 2).concaveOn hg_pos
  have hg_ub : g t ≤ fSLD t := le_fSLD_of_concaveOn hg_conc hg1 hgsym ht
  have hftpos : 0 < f t := hfpos t ht
  have h1tpos : 0 < 1 + t := by linarith
  have hlb : fRLD t ≤ f t := by
    simp only [g, fSLD] at hg_ub
    simp only [fRLD]
    rw [div_le_div_iff₀ hftpos zero_lt_two] at hg_ub
    rw [div_le_iff₀ h1tpos]
    linarith
  exact ⟨hlb, hub⟩

/-- **Non-operator-monotonicity of `t ↦ t ^ 2`**: the square function fails `2 × 2` matrix
monotonicity on positive definite matrices. -/
theorem exists_not_operatorMonotone_sq : ¬ MatrixMonotone 2 (fun t ↦ t ^ 2) := by
  intro hsq
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1], ![1, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![3, 1], ![1, 1]]
  have hAh : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hBh : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hA : A.PosDef := hAh.posDef_fin_two_iff_trace_pos_and_det_pos.mpr
    ⟨by norm_num [A, trace_fin_two], by norm_num [A, det_fin_two]⟩
  have hB : B.PosDef := hBh.posDef_fin_two_iff_trace_pos_and_det_pos.mpr
    ⟨by norm_num [B, trace_fin_two], by norm_num [B, det_fin_two]⟩
  have hAB : (B - A).PosSemidef := by
    have hsub : B - A = diagonal ![(1 : ℂ), 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]; norm_num
    rw [hsub, posSemidef_diagonal_iff]
    intro i
    fin_cases i
    · norm_num
    · norm_num
  have hcfc := hsq A B hA hB hAB
  have hcfcA : cfc (fun t : ℝ ↦ t ^ 2) A = A ^ 2 :=
    cfc_pow_id A 2 hAh.isSelfAdjoint
  have hcfcB : cfc (fun t : ℝ ↦ t ^ 2) B = B ^ 2 :=
    cfc_pow_id B 2 hBh.isSelfAdjoint
  rw [hcfcB, hcfcA] at hcfc
  have hdet_nonneg : 0 ≤ (B ^ 2 - A ^ 2).det := hcfc.det_nonneg
  have hdet_val : (B ^ 2 - A ^ 2).det = -1 := by
    rw [sq, sq]
    norm_num [A, B, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hdet_val] at hdet_nonneg
  have hreal : (0 : ℝ) ≤ -1 := by exact_mod_cast hdet_nonneg
  norm_num at hreal

/-- Concrete non-vacuity and sharpness witnesses for `fSLD`, `fRLD`, `Real.sqrt`, and the
RLD–SLD sandwich at `t = 4`. -/
private theorem qf_operatorMonotone_witnesses :
    OperatorMonotone fSLD ∧ OperatorMonotone fRLD ∧ OperatorMonotone Real.sqrt ∧
      fRLD 4 < Real.sqrt 4 ∧ Real.sqrt 4 < fSLD 4 ∧
      (∀ t > 0, fRLD t ≤ Real.sqrt t ∧ Real.sqrt t ≤ fSLD t) := by
  have hsqrt_sym : ∀ t > 0, Real.sqrt t = t * Real.sqrt t⁻¹ := fun t ht ↦ by
    rw [Real.sqrt_inv, ← div_eq_mul_inv, Real.div_sqrt]
  have h4_sqrt : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  refine ⟨operatorMonotone_fSLD, operatorMonotone_fRLD, operatorMonotone_sqrt, ?_, ?_,
    fun t ht ↦ operatorMonotone_sandwich operatorMonotone_sqrt
      (fun _ hx ↦ Real.sqrt_pos.mpr hx) Real.sqrt_one hsqrt_sym ht⟩
  · rw [h4_sqrt]; simp [fRLD]; norm_num
  · rw [h4_sqrt]; simp [fSLD]; norm_num

end SandwichAndWitnesses

end PaperLib.QuantumInformation
