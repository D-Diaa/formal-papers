/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.OperatorSpace.BilateralShift

/-!
# Direct Sums on $\ell^2(\mathbb{N})$ and the Calkin Algebra

This module develops the canonical Hilbert-space direct-sum unitary equivalence
$\ell^2(\mathbb{N}) \oplus \ell^2(\mathbb{N}) \simeq \ell^2(\mathbb{N})$ and the induced
block-diagonal $*$-homomorphisms on $\mathcal{B}(\ell^2(\mathbb{N}))$ and the Calkin algebra
$\mathcal{Q}(\ell^2(\mathbb{N}))$, used to define direct sums and weak equivalence of
Brown–Douglas–Fillmore (BDF) extensions:

1. **Even/odd interleaving unitary**:
   `CStarAlgebra.ell2SumEquiv : WithLp 2 (Ell2 × Ell2) ≃ₗᵢ[ℂ] Ell2` along
   `Equiv.natSumNatEquivNat`, together with `CStarAlgebra.prodL2Congr` for $L^2$-product
   congruences.
2. **Operator and Calkin block-diagonal sums**: `CStarAlgebra.opDirectSumHom` on
   $\mathcal{B}(\ell^2(\mathbb{N}))$, compactness characterization
   `CStarAlgebra.isCompactOperator_opDirectSumHom_iff`, induced injective $*$-homomorphism
   `CStarAlgebra.calkinDirectSumHom` on $\mathcal{Q}(\ell^2(\mathbb{N}))$, and Calkin unitary
   conjugation for commutativity, associativity, and block-diagonal unitaries.

## Main declarations

- `CStarAlgebra.calkinStarAlgHom_surjective`, `CStarAlgebra.ell2SumEquiv`,
  `CStarAlgebra.prodL2Congr`, `CStarAlgebra.opDirectSumHom`,
  `CStarAlgebra.isCompactOperator_opDirectSumHom_iff`.
- `CStarAlgebra.calkinUnitaryOfEquiv`, `CStarAlgebra.calkinUnitaryOfEquiv_conj`,
  `CStarAlgebra.calkinDirectSumHom`, `CStarAlgebra.calkinDirectSumHom_calkinStarAlgHom`,
  `CStarAlgebra.calkinDirectSumHom_injective`.
- `CStarAlgebra.exists_unitary_calkinDirectSumHom_comm`,
  `CStarAlgebra.exists_unitary_calkinDirectSumHom_assoc`,
  `CStarAlgebra.calkinDirectSumUnitary`, `CStarAlgebra.calkinDirectSumHom_unitary_conj`.

## Source correspondence

- Arveson (1977), *Notes on extensions of $C^*$-algebras*, Duke Math. J. 44(2), 329–355.
- Brown, Douglas, and Fillmore (1977), *Extensions of $C^*$-algebras and $K$-homology*,
  Ann. of Math. 105(2), 265–324.
-/

@[expose] public section

noncomputable section

open scoped ENNReal InnerProductSpace lp

namespace CStarAlgebra

section Ell2DirectSum

private lemma norm_sq_ell2_eq_tsum (x : Ell2) : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x

private lemma summable_norm_sq_ell2 (x : Ell2) : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
  simpa using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private lemma memℓp_interleave (x y : Ell2) :
    Memℓp (fun n : ℕ ↦ (Equiv.natSumNatEquivNat.symm n).elim (fun k ↦ x k) (fun k ↦ y k)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa using Summable.even_add_odd
    ((summable_norm_sq_ell2 x).congr fun k ↦ by simp)
    ((summable_norm_sq_ell2 y).congr fun k ↦ by simp)

private lemma memℓp_even (z : Ell2) : Memℓp (fun k : ℕ ↦ z (2 * k)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa [Function.comp_def] using
    (summable_norm_sq_ell2 z).comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))

private lemma memℓp_odd (z : Ell2) : Memℓp (fun k : ℕ ↦ z (2 * k + 1)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa [Function.comp_def] using (summable_norm_sq_ell2 z).comp_injective
    ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))

/-- Surjectivity of the Calkin quotient homomorphism `ContinuousLinearMap.calkinStarAlgHom`. -/
theorem calkinStarAlgHom_surjective :
    Function.Surjective (ContinuousLinearMap.calkinStarAlgHom Ell2) := by
  rw [ContinuousLinearMap.calkinStarAlgHom_def]
  exact TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective _

/-- Unitary isomorphism `WithLp 2 (Ell2 × Ell2) ≃ₗᵢ[ℂ] Ell2` given by even/odd interleaving along
`Equiv.natSumNatEquivNat : ℕ ⊕ ℕ ≃ ℕ`. -/
def ell2SumEquiv : WithLp 2 (Ell2 × Ell2) ≃ₗᵢ[ℂ] Ell2 where
  toFun p :=
    ⟨fun n ↦ (Equiv.natSumNatEquivNat.symm n).elim (fun k ↦ p.fst k) (fun k ↦ p.snd k),
      by exact memℓp_interleave p.fst p.snd⟩
  invFun z := WithLp.toLp 2 (⟨fun k ↦ z (2 * k), by exact memℓp_even z⟩,
    ⟨fun k ↦ z (2 * k + 1), by exact memℓp_odd z⟩)
  left_inv p := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (by ext k; simp) (by ext k; simp)
  right_inv z := by
    ext n
    change (Equiv.natSumNatEquivNat.symm n).elim
      (fun k ↦ z (2 * k)) (fun k ↦ z (2 * k + 1)) = z n
    rcases h : Equiv.natSumNatEquivNat.symm n with k | k
    · have hn : n = 2 * k := (Equiv.symm_apply_eq _).mp h; simp [hn]
    · have hn : n = 2 * k + 1 := (Equiv.symm_apply_eq _).mp h; simp [hn]
  map_add' p q := by
    ext n
    change (Equiv.natSumNatEquivNat.symm n).elim
      (fun k ↦ (p + q).fst k) (fun k ↦ (p + q).snd k) =
      (Equiv.natSumNatEquivNat.symm n).elim (fun k ↦ p.fst k) (fun k ↦ p.snd k) +
      (Equiv.natSumNatEquivNat.symm n).elim (fun k ↦ q.fst k) (fun k ↦ q.snd k)
    cases Equiv.natSumNatEquivNat.symm n <;> simp
  map_smul' c p := by
    ext n
    change (Equiv.natSumNatEquivNat.symm n).elim
      (fun k ↦ (c • p).fst k) (fun k ↦ (c • p).snd k) =
      c * (Equiv.natSumNatEquivNat.symm n).elim (fun k ↦ p.fst k) (fun k ↦ p.snd k)
    cases Equiv.natSumNatEquivNat.symm n <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      norm_sq_ell2_eq_tsum, norm_sq_ell2_eq_tsum, norm_sq_ell2_eq_tsum]
    exact (HasSum.even_add_odd
      ((summable_norm_sq_ell2 p.fst).hasSum.congr_fun fun k ↦ by simp)
      ((summable_norm_sq_ell2 p.snd).hasSum.congr_fun fun k ↦ by simp)).tsum_eq

/-- Evaluation of `ell2SumEquiv` at an even index `2 * k`. -/
@[simp, grind =]
theorem ell2SumEquiv_apply_even (p : WithLp 2 (Ell2 × Ell2)) (k : ℕ) :
    ell2SumEquiv p (2 * k) = p.fst k := by
  change (Equiv.natSumNatEquivNat.symm (2 * k)).elim
    (fun i ↦ p.fst i) (fun i ↦ p.snd i) = p.fst k
  simp

/-- Evaluation of `ell2SumEquiv` at an odd index `2 * k + 1`. -/
@[simp, grind =]
theorem ell2SumEquiv_apply_odd (p : WithLp 2 (Ell2 × Ell2)) (k : ℕ) :
    ell2SumEquiv p (2 * k + 1) = p.snd k := by
  change (Equiv.natSumNatEquivNat.symm (2 * k + 1)).elim
    (fun i ↦ p.fst i) (fun i ↦ p.snd i) = p.snd k
  simp

/-- First component of `ell2SumEquiv.symm z`. -/
@[simp, grind =]
theorem ell2SumEquiv_symm_fst (z : Ell2) (k : ℕ) : (ell2SumEquiv.symm z).fst k = z (2 * k) := rfl

/-- Second component of `ell2SumEquiv.symm z`. -/
@[simp, grind =]
theorem ell2SumEquiv_symm_snd (z : Ell2) (k : ℕ) :
    (ell2SumEquiv.symm z).snd k = z (2 * k + 1) := rfl

/-- Block-diagonal unital $*$-homomorphism on $\mathcal{B}(\ell^2(\mathbb{N}))$ induced by
`ell2SumEquiv`: `(T₁, T₂) ↦ ell2SumEquiv ∘ (T₁ ⊕ T₂) ∘ ell2SumEquiv⁻¹`. -/
def opDirectSumHom :
    ((Ell2 →L[ℂ] Ell2) × (Ell2 →L[ℂ] Ell2)) →⋆ₐ[ℂ] (Ell2 →L[ℂ] Ell2) where
  toFun p := ell2SumEquiv.conjStarAlgEquiv (ContinuousLinearMap.blockOp p.1 0 0 p.2)
  map_one' := by
    change ell2SumEquiv.conjStarAlgEquiv (ContinuousLinearMap.blockOp 1 0 0 1) = 1
    rw [ContinuousLinearMap.blockOp_one, map_one]
  map_mul' p q := by
    change ell2SumEquiv.conjStarAlgEquiv
      (ContinuousLinearMap.blockOp (p.1 * q.1) 0 0 (p.2 * q.2)) = _
    rw [← map_mul, ContinuousLinearMap.blockOp_mul_blockOp]; simp [ContinuousLinearMap.mul_def]
  map_zero' := by
    change ell2SumEquiv.conjStarAlgEquiv (ContinuousLinearMap.blockOp 0 0 0 0) = 0
    rw [ContinuousLinearMap.blockOp_zero, map_zero]
  map_add' p q := by
    change ell2SumEquiv.conjStarAlgEquiv
      (ContinuousLinearMap.blockOp (p.1 + q.1) 0 0 (p.2 + q.2)) = _
    rw [← map_add, ← ContinuousLinearMap.blockOp_add]; simp
  commutes' c := by
    change ell2SumEquiv.conjStarAlgEquiv
      (ContinuousLinearMap.blockOp (algebraMap ℂ _ c) 0 0 (algebraMap ℂ _ c)) =
        algebraMap ℂ _ c
    simp_rw [Algebra.algebraMap_eq_smul_one]
    rw [show ContinuousLinearMap.blockOp (c • (1 : Ell2 →L[ℂ] Ell2)) 0 0 (c • 1) =
        c • 1 from by
      rw [← ContinuousLinearMap.blockOp_one, ← ContinuousLinearMap.blockOp_smul, smul_zero],
      map_smul, map_one]
  map_star' p := by
    change ell2SumEquiv.conjStarAlgEquiv
      (ContinuousLinearMap.blockOp (star p.1) 0 0 (star p.2)) = _
    rw [← map_star]
    congr 1
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_blockOp, map_zero]

/-- Definitional formula for `CStarAlgebra.opDirectSumHom`. -/
theorem opDirectSumHom_def (T₁ T₂ : Ell2 →L[ℂ] Ell2) :
    opDirectSumHom (T₁, T₂) =
      ell2SumEquiv.conjStarAlgEquiv (ContinuousLinearMap.blockOp T₁ 0 0 T₂) := rfl

/-- Evaluation of `opDirectSumHom (T₁, T₂)` on an interleaved vector `ell2SumEquiv p`. -/
@[simp, grind =]
theorem opDirectSumHom_apply_ell2SumEquiv (T₁ T₂ : Ell2 →L[ℂ] Ell2)
    (p : WithLp 2 (Ell2 × Ell2)) :
    opDirectSumHom (T₁, T₂) (ell2SumEquiv p) =
      ell2SumEquiv (WithLp.toLp 2 (T₁ p.fst, T₂ p.snd)) := by
  rw [opDirectSumHom_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    ell2SumEquiv.symm_apply_apply]
  simp

private lemma isCompactOperator_blockOp_diag_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (T₁ : E₁ →L[ℂ] E₁) (T₂ : E₂ →L[ℂ] E₂) :
    IsCompactOperator ⇑(ContinuousLinearMap.blockOp T₁ 0 0 T₂) ↔
      IsCompactOperator ⇑T₁ ∧ IsCompactOperator ⇑T₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have h1 : T₁ = WithLp.fstL 2 ℂ E₁ E₂ ∘L
        (ContinuousLinearMap.blockOp T₁ 0 0 T₂ ∘L WithLp.inlL 2 ℂ E₁ E₂) := by ext x; simp
    rw [h1]
    exact (h.comp_clm (WithLp.inlL 2 ℂ E₁ E₂)).clm_comp (WithLp.fstL 2 ℂ E₁ E₂)
  · have h2 : T₂ = WithLp.sndL 2 ℂ E₁ E₂ ∘L
        (ContinuousLinearMap.blockOp T₁ 0 0 T₂ ∘L WithLp.inrL 2 ℂ E₁ E₂) := by ext x; simp
    rw [h2]
    exact (h.comp_clm (WithLp.inrL 2 ℂ E₁ E₂)).clm_comp (WithLp.sndL 2 ℂ E₁ E₂)
  · have hdecomp : ContinuousLinearMap.blockOp T₁ 0 0 T₂ =
        WithLp.inlL 2 ℂ E₁ E₂ ∘L (T₁ ∘L WithLp.fstL 2 ℂ E₁ E₂) +
        WithLp.inrL 2 ℂ E₁ E₂ ∘L (T₂ ∘L WithLp.sndL 2 ℂ E₁ E₂) := by
      ext p; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
    rw [hdecomp]
    exact ((h₁.comp_clm (WithLp.fstL 2 ℂ E₁ E₂)).clm_comp (WithLp.inlL 2 ℂ E₁ E₂)).add
      ((h₂.comp_clm (WithLp.sndL 2 ℂ E₁ E₂)).clm_comp (WithLp.inrL 2 ℂ E₁ E₂))

/-- A block-diagonal operator `opDirectSumHom (T₁, T₂)` is compact iff both `T₁` and `T₂` are
compact. -/
theorem isCompactOperator_opDirectSumHom_iff (T₁ T₂ : Ell2 →L[ℂ] Ell2) :
    IsCompactOperator ⇑(opDirectSumHom (T₁, T₂)) ↔
      IsCompactOperator ⇑T₁ ∧ IsCompactOperator ⇑T₂ := by
  rw [opDirectSumHom_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ((isCompactOperator_blockOp_diag_iff T₁ T₂).mpr h).conjStarAlgEquiv _⟩
  have hsym := h.conjStarAlgEquiv ell2SumEquiv.symm
  have heq : ell2SumEquiv.symm.conjStarAlgEquiv
      (ell2SumEquiv.conjStarAlgEquiv (ContinuousLinearMap.blockOp T₁ 0 0 T₂)) =
      ContinuousLinearMap.blockOp T₁ 0 0 T₂ := by
    ext x; simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  rw [heq] at hsym
  exact (isCompactOperator_blockOp_diag_iff T₁ T₂).mp hsym

private lemma star_toCLM_linearIsometryEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) :
    star U.toLinearIsometry.toContinuousLinearMap =
      U.symm.toLinearIsometry.toContinuousLinearMap := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  change ⟪U.symm x, y⟫_ℂ = ⟪x, U y⟫_ℂ
  rw [← U.inner_map_map (U.symm x) y, U.apply_symm_apply]

/-- Unitary in `CalkinAlgebra ℂ H` induced by a unitary operator `U : H ≃ₗᵢ[ℂ] H`. -/
def calkinUnitaryOfEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) : unitary (ContinuousLinearMap.CalkinAlgebra ℂ H) :=
  ⟨ContinuousLinearMap.calkinStarAlgHom H U.toLinearIsometry.toContinuousLinearMap, by
    rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, star_toCLM_linearIsometryEquiv]
    have hL : U.symm.toLinearIsometry.toContinuousLinearMap *
        U.toLinearIsometry.toContinuousLinearMap = 1 := by
      ext x; simp [ContinuousLinearMap.mul_def]
    have hR : U.toLinearIsometry.toContinuousLinearMap *
        U.symm.toLinearIsometry.toContinuousLinearMap = 1 := by
      ext x; simp [ContinuousLinearMap.mul_def]
    rw [hL, hR, map_one]; exact ⟨rfl, rfl⟩⟩

/-- Conjugating in the Calkin algebra by `calkinUnitaryOfEquiv U` agrees with
`U.conjStarAlgEquiv`. -/
theorem calkinUnitaryOfEquiv_conj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    (calkinUnitaryOfEquiv U : ContinuousLinearMap.CalkinAlgebra ℂ H) *
        ContinuousLinearMap.calkinStarAlgHom H T *
        star (calkinUnitaryOfEquiv U : ContinuousLinearMap.CalkinAlgebra ℂ H) =
      ContinuousLinearMap.calkinStarAlgHom H (U.conjStarAlgEquiv T) := by
  have hconj : U.conjStarAlgEquiv T =
      U.toLinearIsometry.toContinuousLinearMap * T *
        star U.toLinearIsometry.toContinuousLinearMap := by
    rw [star_toCLM_linearIsometryEquiv]
    ext x; simp [ContinuousLinearMap.mul_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  rw [hconj, map_mul, map_mul, map_star]; rfl

/-- Product $L^2$ linear isometry equivalence induced by a pair of linear isometry equivalences
`e₁ : E₁ ≃ₗᵢ[ℂ] F₁` and `e₂ : E₂ ≃ₗᵢ[ℂ] F₂`. -/
def prodL2Congr {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    (e₁ : E₁ ≃ₗᵢ[ℂ] F₁) (e₂ : E₂ ≃ₗᵢ[ℂ] F₂) :
    WithLp 2 (E₁ × E₂) ≃ₗᵢ[ℂ] WithLp 2 (F₁ × F₂) where
  toFun p := WithLp.toLp 2 (e₁ p.fst, e₂ p.snd)
  invFun q := WithLp.toLp 2 (e₁.symm q.fst, e₂.symm q.snd)
  left_inv _ := WithLp.ofLp_injective 2 <| Prod.ext (e₁.symm_apply_apply _) (e₂.symm_apply_apply _)
  right_inv _ := WithLp.ofLp_injective 2 <| Prod.ext (e₁.apply_symm_apply _) (e₂.apply_symm_apply _)
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (map_add e₁ _ _) (map_add e₂ _ _)
  map_smul' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (map_smul e₁ _ _) (map_smul e₂ _ _)
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖e₁ p.fst‖ ^ 2 + ‖e₂ p.snd‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
    rw [e₁.norm_map, e₂.norm_map]

/-- Evaluation of `prodL2Congr e₁ e₂`. -/
@[simp, grind =]
theorem prodL2Congr_apply {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    (e₁ : E₁ ≃ₗᵢ[ℂ] F₁) (e₂ : E₂ ≃ₗᵢ[ℂ] F₂) (p : WithLp 2 (E₁ × E₂)) :
    prodL2Congr e₁ e₂ p = WithLp.toLp 2 (e₁ p.fst, e₂ p.snd) := rfl

/-- Evaluation of `(prodL2Congr e₁ e₂).symm`. -/
@[simp, grind =]
theorem prodL2Congr_symm_apply {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    (e₁ : E₁ ≃ₗᵢ[ℂ] F₁) (e₂ : E₂ ≃ₗᵢ[ℂ] F₂) (q : WithLp 2 (F₁ × F₂)) :
    (prodL2Congr e₁ e₂).symm q = WithLp.toLp 2 (e₁.symm q.fst, e₂.symm q.snd) := rfl

private def ell2ProdSwapEquiv : WithLp 2 (Ell2 × Ell2) ≃ₗᵢ[ℂ] WithLp 2 (Ell2 × Ell2) where
  toFun p := WithLp.toLp 2 (p.snd, p.fst)
  invFun p := WithLp.toLp 2 (p.snd, p.fst)
  left_inv _ := WithLp.ofLp_injective 2 rfl
  right_inv _ := WithLp.ofLp_injective 2 rfl
  map_add' _ _ := WithLp.ofLp_injective 2 rfl
  map_smul' _ _ := WithLp.ofLp_injective 2 rfl
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, add_comm]; rfl

private def ell2SwapUnitary : Ell2 ≃ₗᵢ[ℂ] Ell2 :=
  (ell2SumEquiv.symm.trans ell2ProdSwapEquiv).trans ell2SumEquiv

private lemma ell2SwapUnitary_conj_opDirectSumHom (T₁ T₂ : Ell2 →L[ℂ] Ell2) :
    ell2SwapUnitary.conjStarAlgEquiv (opDirectSumHom (T₁, T₂)) = opDirectSumHom (T₂, T₁) := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have hsym : ell2SwapUnitary.symm z =
      ell2SumEquiv (ell2ProdSwapEquiv.symm (ell2SumEquiv.symm z)) := rfl
  have hfwd : ∀ p, ell2SwapUnitary (ell2SumEquiv p) = ell2SumEquiv (ell2ProdSwapEquiv p) :=
    fun p ↦ by simp [ell2SwapUnitary]
  rw [hsym, opDirectSumHom_apply_ell2SumEquiv, hfwd]
  conv_rhs => rw [← ell2SumEquiv.apply_symm_apply z]
  rw [opDirectSumHom_apply_ell2SumEquiv]; rfl

private def ell2ProdAssocEquiv :
    WithLp 2 (WithLp 2 (Ell2 × Ell2) × Ell2) ≃ₗᵢ[ℂ]
      WithLp 2 (Ell2 × WithLp 2 (Ell2 × Ell2)) where
  toFun p := WithLp.toLp 2 (p.fst.fst, WithLp.toLp 2 (p.fst.snd, p.snd))
  invFun p := WithLp.toLp 2 (WithLp.toLp 2 (p.fst, p.snd.fst), p.snd.snd)
  left_inv _ := WithLp.ofLp_injective 2 <| Prod.ext (WithLp.ofLp_injective 2 rfl) rfl
  right_inv _ := WithLp.ofLp_injective 2 <| Prod.ext rfl (WithLp.ofLp_injective 2 rfl)
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext rfl (WithLp.ofLp_injective 2 rfl)
  map_smul' _ _ := WithLp.ofLp_injective 2 <| Prod.ext rfl (WithLp.ofLp_injective 2 rfl)
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖p.fst.fst‖ ^ 2 + (‖p.fst.snd‖ ^ 2 + ‖p.snd‖ ^ 2) =
      (‖p.fst.fst‖ ^ 2 + ‖p.fst.snd‖ ^ 2) + ‖p.snd‖ ^ 2
    ring

private def ell2AssocUnitary : Ell2 ≃ₗᵢ[ℂ] Ell2 :=
  (((ell2SumEquiv.symm.trans
    (prodL2Congr ell2SumEquiv.symm (LinearIsometryEquiv.refl ℂ Ell2))).trans
    ell2ProdAssocEquiv).trans (prodL2Congr (LinearIsometryEquiv.refl ℂ Ell2) ell2SumEquiv)).trans
    ell2SumEquiv

private lemma ell2AssocUnitary_conj_opDirectSumHom (T₁ T₂ T₃ : Ell2 →L[ℂ] Ell2) :
    ell2AssocUnitary.conjStarAlgEquiv (opDirectSumHom (opDirectSumHom (T₁, T₂), T₃)) =
      opDirectSumHom (T₁, opDirectSumHom (T₂, T₃)) := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  let a := (ell2SumEquiv.symm z).fst
  let b := (ell2SumEquiv.symm (ell2SumEquiv.symm z).snd).fst
  let c := (ell2SumEquiv.symm (ell2SumEquiv.symm z).snd).snd
  have hz : z = ell2SumEquiv (WithLp.toLp 2 (a, ell2SumEquiv (WithLp.toLp 2 (b, c)))) := by
    dsimp only [a, b, c]
    rw [show WithLp.toLp 2 ((ell2SumEquiv.symm (ell2SumEquiv.symm z).snd).fst,
          (ell2SumEquiv.symm (ell2SumEquiv.symm z).snd).snd) =
        ell2SumEquiv.symm (ell2SumEquiv.symm z).snd from WithLp.ofLp_injective 2 rfl,
      ell2SumEquiv.apply_symm_apply, show WithLp.toLp 2 ((ell2SumEquiv.symm z).fst,
        (ell2SumEquiv.symm z).snd) = ell2SumEquiv.symm z from WithLp.ofLp_injective 2 rfl,
      ell2SumEquiv.apply_symm_apply]
  have hsymm : ∀ x y w : Ell2,
      ell2AssocUnitary.symm
          (ell2SumEquiv (WithLp.toLp 2 (x, ell2SumEquiv (WithLp.toLp 2 (y, w))))) =
        ell2SumEquiv (WithLp.toLp 2 (ell2SumEquiv (WithLp.toLp 2 (x, y)), w)) := fun x y w ↦ by
    let p := ell2SumEquiv (WithLp.toLp 2 (x, ell2SumEquiv (WithLp.toLp 2 (y, w))))
    change ell2SumEquiv (WithLp.toLp 2 (ell2SumEquiv (WithLp.toLp 2
      ((ell2SumEquiv.symm p).fst, (ell2SumEquiv.symm (ell2SumEquiv.symm p).snd).fst)),
      (ell2SumEquiv.symm (ell2SumEquiv.symm p).snd).snd)) = _
    simp only [p, ell2SumEquiv.symm_apply_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  have hfwd : ∀ x y w : Ell2,
      ell2AssocUnitary (ell2SumEquiv (WithLp.toLp 2 (ell2SumEquiv (WithLp.toLp 2 (x, y)), w))) =
        ell2SumEquiv (WithLp.toLp 2 (x, ell2SumEquiv (WithLp.toLp 2 (y, w)))) := fun x y w ↦ by
    rw [← hsymm x y w, ell2AssocUnitary.apply_symm_apply]
  rw [hz, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hsymm]
  simp only [opDirectSumHom_apply_ell2SumEquiv, WithLp.toLp_fst, WithLp.toLp_snd, hfwd]

private lemma calkin_opDirectSumHom_congr {A₁ B₁ A₂ B₂ : Ell2 →L[ℂ] Ell2}
    (h₁ : ContinuousLinearMap.calkinStarAlgHom Ell2 A₁ =
      ContinuousLinearMap.calkinStarAlgHom Ell2 B₁)
    (h₂ : ContinuousLinearMap.calkinStarAlgHom Ell2 A₂ =
      ContinuousLinearMap.calkinStarAlgHom Ell2 B₂) :
    ContinuousLinearMap.calkinStarAlgHom Ell2 (opDirectSumHom (A₁, A₂)) =
      ContinuousLinearMap.calkinStarAlgHom Ell2 (opDirectSumHom (B₁, B₂)) := by
  rw [ContinuousLinearMap.calkinStarAlgHom_apply, ContinuousLinearMap.calkinStarAlgHom_apply,
    ContinuousLinearMap.calkinMk_eq_iff] at h₁ h₂ ⊢
  rw [← map_sub]; exact (isCompactOperator_opDirectSumHom_iff _ _).mpr ⟨h₁, h₂⟩

private lemma calkin_opDirectSumHom_choose
    (p : ContinuousLinearMap.CalkinAlgebra ℂ Ell2 × ContinuousLinearMap.CalkinAlgebra ℂ Ell2)
    (T₁ T₂ : Ell2 →L[ℂ] Ell2)
    (h₁ : ContinuousLinearMap.calkinStarAlgHom Ell2 T₁ = p.1)
    (h₂ : ContinuousLinearMap.calkinStarAlgHom Ell2 T₂ = p.2) :
    ContinuousLinearMap.calkinStarAlgHom Ell2 (opDirectSumHom
        (Classical.choose (calkinStarAlgHom_surjective p.1),
         Classical.choose (calkinStarAlgHom_surjective p.2))) =
      ContinuousLinearMap.calkinStarAlgHom Ell2 (opDirectSumHom (T₁, T₂)) :=
  calkin_opDirectSumHom_congr
    ((Classical.choose_spec (calkinStarAlgHom_surjective p.1)).trans h₁.symm)
    ((Classical.choose_spec (calkinStarAlgHom_surjective p.2)).trans h₂.symm)

/-- Block-diagonal unital $*$-homomorphism on the Calkin algebra
`(CalkinAlgebra ℂ Ell2 × CalkinAlgebra ℂ Ell2) →⋆ₐ[ℂ] CalkinAlgebra ℂ Ell2`. -/
def calkinDirectSumHom :
    (ContinuousLinearMap.CalkinAlgebra ℂ Ell2 × ContinuousLinearMap.CalkinAlgebra ℂ Ell2) →⋆ₐ[ℂ]
      ContinuousLinearMap.CalkinAlgebra ℂ Ell2 where
  toFun q := ContinuousLinearMap.calkinStarAlgHom Ell2 (opDirectSumHom
    (Classical.choose (calkinStarAlgHom_surjective q.1),
     Classical.choose (calkinStarAlgHom_surjective q.2)))
  map_one' := by
    refine (calkin_opDirectSumHom_choose 1 1 1 (map_one _) (map_one _)).trans ?_
    rw [show ((1 : Ell2 →L[ℂ] Ell2), (1 : Ell2 →L[ℂ] Ell2)) = 1 from rfl, map_one, map_one]
  map_mul' p q := by
    obtain ⟨T₁, hT₁⟩ := calkinStarAlgHom_surjective p.1
    obtain ⟨T₂, hT₂⟩ := calkinStarAlgHom_surjective p.2
    obtain ⟨S₁, hS₁⟩ := calkinStarAlgHom_surjective q.1
    obtain ⟨S₂, hS₂⟩ := calkinStarAlgHom_surjective q.2
    have hL := calkin_opDirectSumHom_choose (p * q) (T₁ * S₁) (T₂ * S₂)
      (by rw [map_mul, hT₁, hS₁]; rfl) (by rw [map_mul, hT₂, hS₂]; rfl)
    change ContinuousLinearMap.calkinStarAlgHom Ell2 (opDirectSumHom _) =
      ContinuousLinearMap.calkinStarAlgHom Ell2 (opDirectSumHom _) *
        ContinuousLinearMap.calkinStarAlgHom Ell2 (opDirectSumHom _)
    rw [hL, calkin_opDirectSumHom_choose p T₁ T₂ hT₁ hT₂,
      calkin_opDirectSumHom_choose q S₁ S₂ hS₁ hS₂, ← map_mul, ← map_mul]; rfl
  map_zero' := by
    refine (calkin_opDirectSumHom_choose 0 0 0 (map_zero _) (map_zero _)).trans ?_
    rw [show ((0 : Ell2 →L[ℂ] Ell2), (0 : Ell2 →L[ℂ] Ell2)) = 0 from rfl, map_zero, map_zero]
  map_add' p q := by
    obtain ⟨T₁, hT₁⟩ := calkinStarAlgHom_surjective p.1
    obtain ⟨T₂, hT₂⟩ := calkinStarAlgHom_surjective p.2
    obtain ⟨S₁, hS₁⟩ := calkinStarAlgHom_surjective q.1
    obtain ⟨S₂, hS₂⟩ := calkinStarAlgHom_surjective q.2
    have hL := calkin_opDirectSumHom_choose (p + q) (T₁ + S₁) (T₂ + S₂)
      (by rw [map_add, hT₁, hS₁]; rfl) (by rw [map_add, hT₂, hS₂]; rfl)
    change ContinuousLinearMap.calkinStarAlgHom Ell2 (opDirectSumHom _) =
      ContinuousLinearMap.calkinStarAlgHom Ell2 (opDirectSumHom _) +
        ContinuousLinearMap.calkinStarAlgHom Ell2 (opDirectSumHom _)
    rw [hL, calkin_opDirectSumHom_choose p T₁ T₂ hT₁ hT₂,
      calkin_opDirectSumHom_choose q S₁ S₂ hS₁ hS₂, ← map_add, ← map_add]; rfl
  commutes' c := by
    refine (calkin_opDirectSumHom_choose (algebraMap ℂ _ c) (algebraMap ℂ _ c)
      (algebraMap ℂ _ c) (AlgHomClass.commutes _ c) (AlgHomClass.commutes _ c)).trans ?_
    change ContinuousLinearMap.calkinStarAlgHom Ell2
      (opDirectSumHom (algebraMap ℂ ((Ell2 →L[ℂ] Ell2) × (Ell2 →L[ℂ] Ell2)) c)) = _
    rw [AlgHomClass.commutes opDirectSumHom c,
      AlgHomClass.commutes (ContinuousLinearMap.calkinStarAlgHom Ell2) c]
  map_star' p := by
    obtain ⟨T₁, hT₁⟩ := calkinStarAlgHom_surjective p.1
    obtain ⟨T₂, hT₂⟩ := calkinStarAlgHom_surjective p.2
    have hL := calkin_opDirectSumHom_choose (star p) (star T₁) (star T₂)
      (by rw [map_star, hT₁]; rfl) (by rw [map_star, hT₂]; rfl)
    change ContinuousLinearMap.calkinStarAlgHom Ell2 (opDirectSumHom _) =
      star (ContinuousLinearMap.calkinStarAlgHom Ell2 (opDirectSumHom _))
    rw [hL, calkin_opDirectSumHom_choose p T₁ T₂ hT₁ hT₂, ← map_star, ← map_star]; rfl

/-- Evaluation of `calkinDirectSumHom` on Calkin classes of bounded operators. -/
theorem calkinDirectSumHom_calkinStarAlgHom (T₁ T₂ : Ell2 →L[ℂ] Ell2) :
    calkinDirectSumHom (ContinuousLinearMap.calkinStarAlgHom Ell2 T₁,
      ContinuousLinearMap.calkinStarAlgHom Ell2 T₂) =
      ContinuousLinearMap.calkinStarAlgHom Ell2 (opDirectSumHom (T₁, T₂)) :=
  calkin_opDirectSumHom_choose (_, _) T₁ T₂ rfl rfl

/-- Evaluation of `calkinDirectSumHom` on `calkinMk` classes of bounded operators. -/
@[simp, grind =]
theorem calkinDirectSumHom_calkinMk (T₁ T₂ : Ell2 →L[ℂ] Ell2) :
    calkinDirectSumHom (ContinuousLinearMap.calkinMk ℂ Ell2 T₁,
      ContinuousLinearMap.calkinMk ℂ Ell2 T₂) =
      ContinuousLinearMap.calkinMk ℂ Ell2 (opDirectSumHom (T₁, T₂)) := by
  simpa only [← ContinuousLinearMap.calkinStarAlgHom_apply] using
    calkinDirectSumHom_calkinStarAlgHom T₁ T₂

/-- `calkinDirectSumHom` is injective (faithful on the product Calkin algebra). -/
theorem calkinDirectSumHom_injective : Function.Injective calkinDirectSumHom := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨q₁, q₂⟩ hp
  obtain ⟨T₁, rfl⟩ := calkinStarAlgHom_surjective q₁
  obtain ⟨T₂, rfl⟩ := calkinStarAlgHom_surjective q₂
  rw [calkinDirectSumHom_calkinStarAlgHom, ContinuousLinearMap.calkinStarAlgHom_apply,
    ContinuousLinearMap.calkinMk_eq_zero_iff, isCompactOperator_opDirectSumHom_iff] at hp
  refine Prod.ext ?_ ?_
  · change ContinuousLinearMap.calkinStarAlgHom Ell2 T₁ = 0
    rw [ContinuousLinearMap.calkinStarAlgHom_apply, ContinuousLinearMap.calkinMk_eq_zero_iff]
    exact hp.1
  · change ContinuousLinearMap.calkinStarAlgHom Ell2 T₂ = 0
    rw [ContinuousLinearMap.calkinStarAlgHom_apply, ContinuousLinearMap.calkinMk_eq_zero_iff]
    exact hp.2

/-- Commutativity of `calkinDirectSumHom` up to conjugation by a fixed unitary in the Calkin
algebra (induced by the swap unitary on `Ell2`). -/
theorem exists_unitary_calkinDirectSumHom_comm :
    ∃ u : unitary (ContinuousLinearMap.CalkinAlgebra ℂ Ell2),
      ∀ q₁ q₂ : ContinuousLinearMap.CalkinAlgebra ℂ Ell2,
        (u : ContinuousLinearMap.CalkinAlgebra ℂ Ell2) * calkinDirectSumHom (q₁, q₂) *
            star (u : ContinuousLinearMap.CalkinAlgebra ℂ Ell2) =
          calkinDirectSumHom (q₂, q₁) := by
  refine ⟨calkinUnitaryOfEquiv ell2SwapUnitary, fun q₁ q₂ ↦ ?_⟩
  obtain ⟨T₁, rfl⟩ := calkinStarAlgHom_surjective q₁
  obtain ⟨T₂, rfl⟩ := calkinStarAlgHom_surjective q₂
  rw [calkinDirectSumHom_calkinStarAlgHom, calkinDirectSumHom_calkinStarAlgHom,
    calkinUnitaryOfEquiv_conj, ell2SwapUnitary_conj_opDirectSumHom]

/-- Associativity of `calkinDirectSumHom` up to conjugation by a fixed unitary in the Calkin
algebra (induced by the reassociation unitary on `Ell2`). -/
theorem exists_unitary_calkinDirectSumHom_assoc :
    ∃ u : unitary (ContinuousLinearMap.CalkinAlgebra ℂ Ell2),
      ∀ q₁ q₂ q₃ : ContinuousLinearMap.CalkinAlgebra ℂ Ell2,
        (u : ContinuousLinearMap.CalkinAlgebra ℂ Ell2) *
            calkinDirectSumHom (calkinDirectSumHom (q₁, q₂), q₃) *
            star (u : ContinuousLinearMap.CalkinAlgebra ℂ Ell2) =
          calkinDirectSumHom (q₁, calkinDirectSumHom (q₂, q₃)) := by
  refine ⟨calkinUnitaryOfEquiv ell2AssocUnitary, fun q₁ q₂ q₃ ↦ ?_⟩
  obtain ⟨T₁, rfl⟩ := calkinStarAlgHom_surjective q₁
  obtain ⟨T₂, rfl⟩ := calkinStarAlgHom_surjective q₂
  obtain ⟨T₃, rfl⟩ := calkinStarAlgHom_surjective q₃
  rw [calkinDirectSumHom_calkinStarAlgHom, calkinDirectSumHom_calkinStarAlgHom,
    calkinDirectSumHom_calkinStarAlgHom, calkinDirectSumHom_calkinStarAlgHom,
    calkinUnitaryOfEquiv_conj, ell2AssocUnitary_conj_opDirectSumHom]

/-- Block-diagonal Calkin unitary built from a pair of Calkin unitaries. -/
def calkinDirectSumUnitary (u₁ u₂ : unitary (ContinuousLinearMap.CalkinAlgebra ℂ Ell2)) :
    unitary (ContinuousLinearMap.CalkinAlgebra ℂ Ell2) :=
  ⟨calkinDirectSumHom ((u₁ : ContinuousLinearMap.CalkinAlgebra ℂ Ell2),
      (u₂ : ContinuousLinearMap.CalkinAlgebra ℂ Ell2)), by
    let c₁ : ContinuousLinearMap.CalkinAlgebra ℂ Ell2 := u₁
    let c₂ : ContinuousLinearMap.CalkinAlgebra ℂ Ell2 := u₂
    rw [Unitary.mem_iff, ← map_star calkinDirectSumHom, ← map_mul calkinDirectSumHom,
      ← map_mul calkinDirectSumHom]
    have hL : star (c₁, c₂) * (c₁, c₂) = 1 :=
      Prod.ext (Unitary.coe_star_mul_self u₁) (Unitary.coe_star_mul_self u₂)
    have hR : (c₁, c₂) * star (c₁, c₂) = 1 :=
      Prod.ext (Unitary.coe_mul_star_self u₁) (Unitary.coe_mul_star_self u₂)
    exact ⟨by rw [hL, map_one], by rw [hR, map_one]⟩⟩

/-- Conjugating a Calkin direct sum by `calkinDirectSumUnitary u₁ u₂`. -/
theorem calkinDirectSumHom_unitary_conj
    (u₁ u₂ : unitary (ContinuousLinearMap.CalkinAlgebra ℂ Ell2))
    (q₁ q₂ : ContinuousLinearMap.CalkinAlgebra ℂ Ell2) :
    (calkinDirectSumUnitary u₁ u₂ : ContinuousLinearMap.CalkinAlgebra ℂ Ell2) *
        calkinDirectSumHom (q₁, q₂) *
        star (calkinDirectSumUnitary u₁ u₂ : ContinuousLinearMap.CalkinAlgebra ℂ Ell2) =
      calkinDirectSumHom
        ((u₁ : ContinuousLinearMap.CalkinAlgebra ℂ Ell2) * q₁ *
          star (u₁ : ContinuousLinearMap.CalkinAlgebra ℂ Ell2),
         (u₂ : ContinuousLinearMap.CalkinAlgebra ℂ Ell2) * q₂ *
          star (u₂ : ContinuousLinearMap.CalkinAlgebra ℂ Ell2)) := by
  let c₁ : ContinuousLinearMap.CalkinAlgebra ℂ Ell2 := u₁
  let c₂ : ContinuousLinearMap.CalkinAlgebra ℂ Ell2 := u₂
  change calkinDirectSumHom (c₁, c₂) * calkinDirectSumHom (q₁, q₂) *
      star (calkinDirectSumHom (c₁, c₂)) = _
  rw [← map_star calkinDirectSumHom, ← map_mul calkinDirectSumHom,
    ← map_mul calkinDirectSumHom]
  rfl

end Ell2DirectSum

end CStarAlgebra

end
