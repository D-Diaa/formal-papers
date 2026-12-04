/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.Defs
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArchimedeanWeightLift
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.SplitPlaceSatake

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adelic Definite Unitary Groups, Borel Weight Calculus, and Base-Change Invariants

Structural invariants of totally definite Hermitian forms, exposed adelic CM unitary groups and
place embeddings, split-place companions, regular $C$-algebraic Borel weights, definite unitary
automorphic representations, and rank-one base-change and sharpness results under standard Lean
axioms. Source correspondence (`AdelicUnitaryTrace.tex`, `\label{sec:aut-dubc-adelic-trace}`):
`\label{thm:aut-dubc-herm-congruence}` (§1), `\label{thm:aut-dubc-adelic-places}` (§2),
`\label{thm:aut-dubc-weight-borel-conj}` (§3), `\label{thm:aut-dubc-rep-invariance-rank1}` (§4),
and `\label{thm:aut-dubc-nonvacuity-sharpness}` (§5).
-/

public noncomputable section

open Complex IsDedekindDomain Matrix NumberField Polynomial
open AutomorphicForm TauCeti TauCeti.GlobalNumberFields
open PaperLib.AutomorphicForm
open Algebra.TensorProduct (includeLeft includeRight tmul_mul_tmul)
open UnitarySimilitude (SwapProd U mem_U_iff)
open LinearIsometryEquiv (apply_symm_apply symm_apply_apply)
open scoped BigOperators ComplexConjugate ComplexOrder MatrixGroups NumberField RestrictedProduct
open scoped TensorProduct Topology

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Totally Definite Hermitian Forms and Congruence Invariance -/

section TotallyDefiniteHermitian

variable {E : Type*} [Field E] [NumberField E] {n : ℕ}

private lemma isUnit_det_of_forall_posDef {J : Matrix (Fin n) (Fin n) E}
    (hpd : ∀ τ : E →+* ℂ, Matrix.PosDef (J.map τ)) : IsUnit J.det := by
  let w₀ : InfinitePlace E := Classical.arbitrary (InfinitePlace E)
  refine isUnit_iff_ne_zero.mpr fun h0 ↦ (ne_of_gt (hpd w₀.embedding).det_pos) ?_
  have hmd : w₀.embedding J.det = (J.map w₀.embedding).det := RingHom.map_det w₀.embedding J
  rw [← hmd, h0, map_zero]
private lemma inv_mul_conj_cancel {R : Type*} [CommRing R] [StarRing R]
    (C : GL (Fin n) R) (J : Matrix (Fin n) (Fin n) R) :
    (C⁻¹).val * (C.val * J * C.valᴴ) * (C⁻¹).valᴴ = J := by
  have hC : (C⁻¹).val * C.val = 1 := Units.inv_mul C
  have hCH : C.valᴴ * (C⁻¹).valᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hC, conjTranspose_one]
  simp only [Matrix.mul_assoc, hCH, Matrix.mul_one]; rw [← Matrix.mul_assoc, hC, Matrix.one_mul]

variable [IsCMField E]

private lemma cmEmbedding_conjTranspose {m : ℕ} (τ : E →+* ℂ) (M : Matrix (Fin m) (Fin n) E) :
    (M.map τ)ᴴ = Mᴴ.map τ := by
  ext i j; exact (IsCMField.complexEmbedding_complexConj E τ (M j i)).symm
private lemma cmEmbedding_pos_of_star_eq_self (τ : E →+* ℂ) {c : E}
    (hstar : star c = c) (hre : 0 < (τ c).re) : (0 : ℂ) < τ c := by
  rw [Complex.lt_def]
  have him : (τ c).im = 0 := by
    have h := congrArg Complex.im
      ((IsCMField.complexEmbedding_complexConj E τ c).symm.trans (congrArg τ hstar))
    simp only [Complex.conj_im] at h; linarith
  exact ⟨by simpa using hre, by simpa using him.symm⟩
/-- The $n \times n$ identity matrix ($n \ge 1$) is totally positive-definite Hermitian. -/
theorem definiteHerm_one (hn : 1 ≤ n) :
    IsTotallyDefiniteHermitianMatrix (1 : Matrix (Fin n) (Fin n) E) := by
  rw [isTotallyDefiniteHermitianMatrix_iff]
  refine ⟨hn, Matrix.conjTranspose_one, by simp, fun τ ↦ ?_⟩
  rw [show (1 : Matrix (Fin n) (Fin n) E).map τ = Matrix.diagonal (fun _ : Fin n ↦ (1 : ℂ)) by
    ext i j; by_cases hij : i = j <;> simp [hij]]
  exact Matrix.PosDef.diagonal fun _ ↦ zero_lt_one
/-- Congruence stability: $C J C^{\mathsf{H}}$ is totally definite Hermitian whenever $J$ is. -/
theorem definiteHerm_congruence {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsTotallyDefiniteHermitianMatrix J) (C : GL (Fin n) E) :
    IsTotallyDefiniteHermitianMatrix (C.val * J * C.valᴴ) := by
  rw [isTotallyDefiniteHermitianMatrix_iff] at hJ ⊢
  rcases hJ with ⟨hn, hHerm, hdet, hpd⟩
  refine ⟨hn, by rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hHerm,
      Matrix.mul_assoc], ?_, fun τ ↦ ?_⟩
  · rw [det_mul, det_mul, det_conjTranspose]
    have hC : IsUnit C.val.det := isUnit_iff_exists_inv.mpr
      ⟨(C⁻¹).val.det, by rw [← det_mul, Units.mul_inv, det_one]⟩
    exact (hC.mul hdet).mul (hC.map (starRingAut (R := E)).toMonoidHom)
  · rw [Matrix.map_mul, Matrix.map_mul, ← cmEmbedding_conjTranspose]
    refine (hpd τ).mul_mul_conjTranspose_same fun _ _ hv ↦ ?_
    have hCinv : C.val.map τ * (C⁻¹).val.map τ = 1 := by
      rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one τ (map_zero τ) (map_one τ)]
    simpa [vecMul_vecMul, hCinv] using congrArg (fun u ↦ u ᵥ* (C⁻¹).val.map τ) hv
/-- Congruence invariance: $C J C^{\mathsf{H}}$ is totally definite Hermitian iff $J$ is. -/
theorem definiteHerm_congruence_iff (J : Matrix (Fin n) (Fin n) E) (C : GL (Fin n) E) :
    IsTotallyDefiniteHermitianMatrix (C.val * J * C.valᴴ) ↔ IsTotallyDefiniteHermitianMatrix J :=
  ⟨fun h ↦ by simpa only [inv_mul_conj_cancel C J] using definiteHerm_congruence h C⁻¹,
    fun h ↦ definiteHerm_congruence h C⟩
/-- Additive cone closure for `IsTotallyDefiniteHermitianMatrix`. -/
theorem definiteHerm_add {J₁ J₂ : Matrix (Fin n) (Fin n) E}
    (hJ₁ : IsTotallyDefiniteHermitianMatrix J₁) (hJ₂ : IsTotallyDefiniteHermitianMatrix J₂) :
    IsTotallyDefiniteHermitianMatrix (J₁ + J₂) := by
  rw [isTotallyDefiniteHermitianMatrix_iff] at hJ₁ hJ₂ ⊢
  have hpd : ∀ τ : E →+* ℂ, Matrix.PosDef ((J₁ + J₂).map τ) := fun τ ↦ by
    rw [Matrix.map_add τ (map_add τ)]; exact (hJ₁.2.2.2 τ).add (hJ₂.2.2.2 τ)
  exact ⟨hJ₁.1, by rw [conjTranspose_add, hJ₁.2.1, hJ₂.2.1], isUnit_det_of_forall_posDef hpd, hpd⟩
/-- Totally positive scalar scaling preserves `IsTotallyDefiniteHermitianMatrix`. -/
theorem definiteHerm_smul {J : Matrix (Fin n) (Fin n) E} (hJ : IsTotallyDefiniteHermitianMatrix J)
    {c : E} (hstar : star c = c) (hpos : ∀ τ : E →+* ℂ, 0 < (τ c).re) :
    IsTotallyDefiniteHermitianMatrix (c • J) := by
  rw [isTotallyDefiniteHermitianMatrix_iff] at hJ ⊢
  have hpd : ∀ τ : E →+* ℂ, Matrix.PosDef ((c • J).map τ) := fun τ ↦ by
    rw [show (c • J).map τ = (τ c) • J.map τ by ext i j; simp [Matrix.map_apply, map_mul]]
    exact (hJ.2.2.2 τ).smul (cmEmbedding_pos_of_star_eq_self τ hstar (hpos τ))
  exact ⟨hJ.1, by rw [conjTranspose_smul, hstar, hJ.2.1], isUnit_det_of_forall_posDef hpd, hpd⟩
/-- Diagonal positive-definite construction for $n \ge 1$. -/
theorem definiteHerm_diagonal (hn : 1 ≤ n) {d : Fin n → E}
    (hstar : ∀ i : Fin n, star (d i) = d i) (hpos : ∀ (τ : E →+* ℂ) (i : Fin n), 0 < (τ (d i)).re) :
    IsTotallyDefiniteHermitianMatrix (Matrix.diagonal d) := by
  rw [isTotallyDefiniteHermitianMatrix_iff]
  have hH : (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [conjTranspose_apply, hstar i]
    · simp [conjTranspose_apply, hij, Ne.symm hij]
  have hpd : ∀ τ : E →+* ℂ, Matrix.PosDef ((Matrix.diagonal d).map τ) := fun τ ↦ by
    rw [show (Matrix.diagonal d).map τ = Matrix.diagonal (fun i ↦ τ (d i)) by
      ext i j; by_cases hij : i = j <;> simp [hij]]
    exact Matrix.PosDef.diagonal fun i ↦ cmEmbedding_pos_of_star_eq_self τ (hstar i) (hpos τ i)
  exact ⟨hn, hH, isUnit_det_of_forall_posDef hpd, hpd⟩
/-- Exact characterization of totally definite diagonal Hermitian matrices ($n \ge 1$). -/
theorem definiteHerm_diagonal_iff (hn : 1 ≤ n) (d : Fin n → E) :
    IsTotallyDefiniteHermitianMatrix (Matrix.diagonal d) ↔
      (∀ i : Fin n, star (d i) = d i) ∧ ∀ (τ : E →+* ℂ) (i : Fin n), 0 < (τ (d i)).re := by
  refine ⟨fun h ↦ ?_, fun ⟨hstar, hpos⟩ ↦ definiteHerm_diagonal hn hstar hpos⟩
  rw [isTotallyDefiniteHermitianMatrix_iff] at h
  refine ⟨fun i ↦ by simpa [conjTranspose_apply] using congrFun (congrFun h.2.1 i) i, fun τ i ↦ ?_⟩
  have hpd' := h.2.2.2 τ
  rw [show (Matrix.diagonal d).map τ = Matrix.diagonal (fun j ↦ τ (d j)) by
    ext r s; by_cases hrs : r = s <;> simp [hrs], posDef_diagonal_iff] at hpd'
  exact (Complex.lt_def.mp (hpd' i)).1
/-- Block direct sum $J_1 \oplus J_2 \in M_{n_1 + n_2}(R)$ via `Matrix.fromBlocks`. -/
@[expose]
def definiteHermBlockSum {R : Type*} [Zero R] {n₁ n₂ : ℕ}
    (J₁ : Matrix (Fin n₁) (Fin n₁) R) (J₂ : Matrix (Fin n₂) (Fin n₂) R) :
    Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R :=
  (Matrix.fromBlocks J₁ 0 0 J₂).reindex finSumFinEquiv finSumFinEquiv
@[simp]
theorem definiteHermBlockSum_det {R : Type*} [CommRing R] {n₁ n₂ : ℕ}
    (J₁ : Matrix (Fin n₁) (Fin n₁) R) (J₂ : Matrix (Fin n₂) (Fin n₂) R) :
    (definiteHermBlockSum J₁ J₂).det = J₁.det * J₂.det := by
  dsimp only [definiteHermBlockSum]; rw [det_reindex_self, det_fromBlocks_zero₂₁]
/-- Block-direct-sum stability for `IsTotallyDefiniteHermitianMatrix`. -/
theorem definiteHerm_fromBlocks {n₁ n₂ : ℕ} {J₁ : Matrix (Fin n₁) (Fin n₁) E}
    {J₂ : Matrix (Fin n₂) (Fin n₂) E} (hJ₁ : IsTotallyDefiniteHermitianMatrix J₁)
    (hJ₂ : IsTotallyDefiniteHermitianMatrix J₂) :
    IsTotallyDefiniteHermitianMatrix (definiteHermBlockSum J₁ J₂) := by
  rw [isTotallyDefiniteHermitianMatrix_iff] at hJ₁ hJ₂ ⊢
  have hH : (definiteHermBlockSum J₁ J₂)ᴴ = definiteHermBlockSum J₁ J₂ := by
    ext i j; simp only [definiteHermBlockSum, conjTranspose_apply, reindex_apply, submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      simp [← conjTranspose_apply, hJ₁.2.1, hJ₂.2.1]
  refine ⟨by omega, hH, by rw [definiteHermBlockSum_det]; exact hJ₁.2.2.1.mul hJ₂.2.2.1,
    fun τ ↦ posDef_iff_dotProduct_mulVec.mpr ⟨by
      change ((definiteHermBlockSum J₁ J₂).map τ)ᴴ = _; rw [cmEmbedding_conjTranspose, hH],
      fun x hx ↦ ?_⟩⟩
  have hA := (posDef_iff_dotProduct_mulVec.mp (hJ₁.2.2.2 τ)).2
  have hB := (posDef_iff_dotProduct_mulVec.mp (hJ₂.2.2.2 τ)).2
  let x₁ : Fin n₁ → ℂ := fun i ↦ x (finSumFinEquiv (Sum.inl i))
  let x₂ : Fin n₂ → ℂ := fun j ↦ x (finSumFinEquiv (Sum.inr j))
  rw [show star x ⬝ᵥ (definiteHermBlockSum J₁ J₂).map τ *ᵥ x =
      star x₁ ⬝ᵥ J₁.map τ *ᵥ x₁ + star x₂ ⬝ᵥ J₂.map τ *ᵥ x₂ by
    simp only [dotProduct, mulVec, Pi.star_apply, map_apply, definiteHermBlockSum, reindex_apply,
      submatrix_apply]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type] <;> simp [x₁, x₂]]
  by_cases hx1 : x₁ = 0
  · have hx2 : x₂ ≠ 0 := fun h0 ↦ hx (funext fun k ↦ by
      have hk := finSumFinEquiv.apply_symm_apply k
      cases hs : finSumFinEquiv.symm k with
      | inl i => rw [← hk, hs]; exact congrFun hx1 i
      | inr j => rw [← hk, hs]; exact congrFun h0 j)
    simpa [hx1] using hB hx2
  · exact add_pos_of_pos_of_nonneg (hA hx1) (if hx2 : x₂ = 0 then by simp [hx2] else (hB hx2).le)
private lemma unitaryCongruence_mem {R : Type*} [CommRing R] [StarRing R]
    {J : Matrix (Fin n) (Fin n) R} (C : GL (Fin n) R) {g : GL (Fin n) R} (hg : g ∈ U J) :
    C * g * C⁻¹ ∈ U (C.val * J * C.valᴴ) := by
  rw [mem_U_iff] at hg ⊢
  have hC : (C⁻¹).val * C.val = 1 := Units.inv_mul C
  have hCH : C.valᴴ * (C⁻¹).valᴴ = 1 := by rw [← conjTranspose_mul, hC, conjTranspose_one]
  simp only [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (C⁻¹).val C.val, hC, Matrix.one_mul,
    ← Matrix.mul_assoc C.valᴴ (C⁻¹).valᴴ, hCH, Matrix.one_mul, ← Matrix.mul_assoc g.val,
    ← Matrix.mul_assoc (g.val * J), hg]
/-- Congruence isomorphism $\mathrm{U}(J) \simeq_* \mathrm{U}(C J C^{\mathsf{H}})$. -/
def unitaryCongruenceEquiv {R : Type*} [CommRing R] [StarRing R] (J : Matrix (Fin n) (Fin n) R)
    (C : GL (Fin n) R) : U J ≃* U (C.val * J * C.valᴴ) where
  toFun g := ⟨C * g.1 * C⁻¹, unitaryCongruence_mem C g.2⟩
  invFun h := ⟨C⁻¹ * h.1 * C, by
    simpa only [inv_mul_conj_cancel C J, inv_inv] using unitaryCongruence_mem C⁻¹ h.2⟩
  left_inv _ := Subtype.ext (by group)
  right_inv _ := Subtype.ext (by group)
  map_mul' g₁ g₂ := Subtype.ext (by
    change C * (g₁.1 * g₂.1) * C⁻¹ = (C * g₁.1 * C⁻¹) * (C * g₂.1 * C⁻¹); group)
@[simp]
theorem coe_unitaryCongruenceEquiv {R : Type*} [CommRing R] [StarRing R]
    (J : Matrix (Fin n) (Fin n) R) (C : GL (Fin n) R) (g : U J) :
    ((unitaryCongruenceEquiv J C g : U (C.val * J * C.valᴴ)) : GL (Fin n) R) = C * g.1 * C⁻¹ := by
  rfl

end TotallyDefiniteHermitian

/-! ### 2. Adelic CM Unitary Groups, Place-Embedding Commutativity, and Split Companions -/

section AdelicCMUnitary

/-- Determinant-norm-one identity: if $\det J \in R^\times$, then $\det(g)\det(g)^* = 1$. -/
theorem det_mul_star_det_of_mem_unitary {n : ℕ} {R : Type*} [CommRing R] [StarRing R]
    {J : Matrix (Fin n) (Fin n) R} (hJ : IsUnit J.det) {g : GL (Fin n) R} (hg : g ∈ U J) :
    g.val.det * star g.val.det = 1 := by
  have hdet := congrArg Matrix.det (mem_U_iff.mp hg)
  rw [det_mul, det_mul, det_conjTranspose] at hdet
  exact hJ.mul_right_cancel (by
    calc (g.val.det * star g.val.det) * J.det = g.val.det * J.det * star g.val.det := by ring
      _ = 1 * J.det := by rw [hdet, one_mul])

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- Exposed `StarRing` structure on $E \otimes_{E^+} A$ induced by $c \otimes \mathrm{id}_A$. -/
@[instance_reducible]
def adelicCMStarRing (A : Type*) [CommRing A] [Algebra (maximalRealSubfield E) A] :
    StarRing (TensorProduct (maximalRealSubfield E) E A) where
  star := Algebra.TensorProduct.map
    (IsCMField.complexConj E).toAlgHom (AlgHom.id (maximalRealSubfield E) A)
  star_involutive z := by
    have hcomp := (Algebra.TensorProduct.map_comp
      (IsCMField.complexConj E).toAlgHom (IsCMField.complexConj E).toAlgHom
      (AlgHom.id (maximalRealSubfield E) A) (AlgHom.id (maximalRealSubfield E) A)).symm
    have hinv : (IsCMField.complexConj E).toAlgHom.comp (IsCMField.complexConj E).toAlgHom =
        AlgHom.id (maximalRealSubfield E) E := by ext x; exact IsCMField.complexConj_apply_apply E x
    rw [hinv, AlgHom.id_comp, Algebra.TensorProduct.map_id] at hcomp
    exact DFunLike.congr_fun hcomp z
  star_mul _ _ := by rw [map_mul, mul_comm]
  star_add x y := map_add _ x y
/-- The left inclusion $E \hookrightarrow E \otimes_{E^+} A$ is star-equivariant. -/
theorem adelicCMStarRing_includeLeft (A : Type*) [CommRing A] [Algebra (maximalRealSubfield E) A]
    (x : E) :
    (adelicCMStarRing E A).star ((includeLeft : E →ₐ[maximalRealSubfield E]
      TensorProduct (maximalRealSubfield E) E A) x) =
      (includeLeft : E →ₐ[maximalRealSubfield E]
        TensorProduct (maximalRealSubfield E) E A) (star x) := by rfl
/-- Exposed CM unitary group $\mathrm{U}(J)(E \otimes_{E^+} A)$. -/
@[expose]
def adelicUnitaryGroup {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (A : Type*) [CommRing A]
    [Algebra (maximalRealSubfield E) A] :
    Subgroup (GL (Fin n) (TensorProduct (maximalRealSubfield E) E A)) :=
  @U (Fin n) _ _ (TensorProduct (maximalRealSubfield E) E A) _ (adelicCMStarRing E A)
    (J.map (includeLeft : E →ₐ[maximalRealSubfield E] _).toRingHom)
theorem mem_adelicUnitaryGroup_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (A : Type*) [CommRing A]
    [Algebra (maximalRealSubfield E) A]
    (g : GL (Fin n) (TensorProduct (maximalRealSubfield E) E A)) :
    g ∈ adelicUnitaryGroup E J A ↔
      g.val * J.map (includeLeft : E →ₐ[maximalRealSubfield E] _).toRingHom *
        @Matrix.conjTranspose _ _ _ (adelicCMStarRing E A).toStar g.val =
      J.map (includeLeft : E →ₐ[maximalRealSubfield E] _).toRingHom := by
  let _ := adelicCMStarRing E A; exact mem_U_iff
/-- Congruence isomorphism between adelic CM unitary groups for $J$ and $C J C^{\mathsf{H}}$. -/
def adelicUnitaryCongruenceEquiv {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (C : GL (Fin n) E)
    (A : Type*) [CommRing A] [Algebra (maximalRealSubfield E) A] :
    adelicUnitaryGroup E J A ≃* adelicUnitaryGroup E (C.val * J * C.valᴴ) A := by
  let _ := adelicCMStarRing E A
  let inc : E →+* TensorProduct (maximalRealSubfield E) E A :=
    (includeLeft : E →ₐ[maximalRealSubfield E] _).toRingHom
  let CA := Matrix.GeneralLinearGroup.map inc C
  have hCstar : (C.valᴴ).map inc = CA.valᴴ := by
    ext i j; exact (adelicCMStarRing_includeLeft E A (C.val j i)).symm
  exact (unitaryCongruenceEquiv (J.map inc) CA).trans (MulEquiv.subgroupCongr (by
    change U (CA.val * J.map inc * CA.valᴴ) = U ((C.val * J * C.valᴴ).map inc)
    rw [Matrix.map_mul, Matrix.map_mul, hCstar]; rfl))
/-- Determinant-norm-one identity in `adelicUnitaryGroup E J A` whenever $\det J \in E^\times$. -/
theorem adelicUnitary_det_mul_star_det {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (hJ : IsUnit J.det)
    (A : Type*) [CommRing A] [Algebra (maximalRealSubfield E) A] (g : adelicUnitaryGroup E J A) :
    g.1.val.det * (adelicCMStarRing E A).star g.1.val.det = 1 := by
  let _ := adelicCMStarRing E A
  let inc : E →+* TensorProduct (maximalRealSubfield E) E A :=
    (includeLeft : E →ₐ[maximalRealSubfield E] _).toRingHom
  have hmd : inc J.det = (J.map inc).det := RingHom.map_det inc J
  exact det_mul_star_det_of_mem_unitary (by rw [← hmd]; exact hJ.map inc.toMonoidHom) g.2
/-- Star-equivariant pushforward $\mathrm{U}(J_0)(R) \to \mathrm{U}(J)(E \otimes_{E^+} A)$. -/
def adelicUnitaryMap {n : ℕ} {R A : Type*} [CommRing R] [StarRing R] [CommRing A]
    [Algebra (maximalRealSubfield E) A] (J₀ : Matrix (Fin n) (Fin n) R)
    (J : Matrix (Fin n) (Fin n) E) (ψ : R →+* TensorProduct (maximalRealSubfield E) E A)
    (hψ_star : ∀ r : R, ψ (star r) = (adelicCMStarRing E A).star (ψ r))
    (hJ : J₀.map ψ = J.map (includeLeft : E →ₐ[maximalRealSubfield E] _).toRingHom) :
    U J₀ →* adelicUnitaryGroup E J A where
  toFun g := ⟨Matrix.GeneralLinearGroup.map ψ g.1, by
    let _ := adelicCMStarRing E A; rw [mem_adelicUnitaryGroup_iff, ← hJ]
    have hH : (Matrix.GeneralLinearGroup.map ψ g.1).valᴴ = g.1.valᴴ.map ψ := by
      ext i j; exact (hψ_star (g.1.val j i)).symm
    change g.1.val.map ψ * J₀.map ψ * (Matrix.GeneralLinearGroup.map ψ g.1).valᴴ = J₀.map ψ
    rw [hH, ← Matrix.map_mul, ← Matrix.map_mul, mem_U_iff.mp g.2]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)
private def tensorLiftNonUnital {R₀ E₀ B₁ B₂ : Type*}
    [CommRing R₀] [CommRing E₀] [Algebra R₀ E₀]
    [CommRing B₁] [Algebra R₀ B₁] [CommRing B₂] [Algebra R₀ B₂] (e : B₁ →ₙ+* B₂)
    (he : ∀ (r : R₀) (b : B₁), e (algebraMap R₀ B₁ r * b) = algebraMap R₀ B₂ r * e b) :
    TensorProduct R₀ E₀ B₁ →ₙ+* TensorProduct R₀ E₀ B₂ where
  toFun := TensorProduct.map (LinearMap.id : E₀ →ₗ[R₀] E₀)
    { toFun := e, map_add' := map_add e,
      map_smul' := fun r b ↦ by rw [Algebra.smul_def, Algebra.smul_def]; exact he r b }
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' z₁ z₂ := TensorProduct.inductionOn z₁ (fun x₁ b₁ ↦ TensorProduct.inductionOn z₂
    (fun x₂ b₂ ↦ by
      rw [tmul_mul_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
      change (x₁ * x₂) ⊗ₜ[R₀] e (b₁ * b₂) = (x₁ ⊗ₜ[R₀] e b₁) * (x₂ ⊗ₜ[R₀] e b₂)
      rw [tmul_mul_tmul, map_mul])
    (fun _ _ hu hv ↦ by rw [mul_add, map_add, hu, hv, map_add, mul_add]))
    (fun _ _ hu hv ↦ by rw [add_mul, map_add, hu, hv, map_add, add_mul])
private lemma tensorLiftNonUnital_tmul {R₀ E₀ B₁ B₂ : Type*} [CommRing R₀] [CommRing E₀]
    [Algebra R₀ E₀] [CommRing B₁] [Algebra R₀ B₁] [CommRing B₂] [Algebra R₀ B₂] (e : B₁ →ₙ+* B₂)
    (he : ∀ (r : R₀) (b : B₁), e (algebraMap R₀ B₁ r * b) = algebraMap R₀ B₂ r * e b)
    (x : E₀) (b : B₁) : tensorLiftNonUnital e he (x ⊗ₜ[R₀] b) = x ⊗ₜ[R₀] e b :=
  TensorProduct.map_tmul _ _ x b
private lemma map_one_add_mul {n : ℕ} {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (φ : R₁ →ₙ+* R₂) (A B : Matrix (Fin n) (Fin n) R₁) :
    1 + (A * B - 1).map φ = (1 + (A - 1).map φ) * (1 + (B - 1).map φ) := by
  have h1 : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by
    rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]; abel
  have h2 : (1 + (A - 1).map φ) * (1 + (B - 1).map φ) =
      1 + ((A - 1).map φ * (B - 1).map φ + (A - 1).map φ + (B - 1).map φ) := by
    rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]; abel
  rw [h2]; congr 1; ext i j
  rw [h1, Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, map_add, map_add]
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
private def glLiftNonUnital {R₀ E₀ B₁ B₂ : Type*} {n : ℕ}
    [CommRing R₀] [CommRing E₀] [Algebra R₀ E₀]
    [CommRing B₁] [Algebra R₀ B₁] [CommRing B₂] [Algebra R₀ B₂] (e : B₁ →ₙ+* B₂)
    (he : ∀ r b, e (algebraMap R₀ B₁ r * b) = algebraMap R₀ B₂ r * e b) :
    GL (Fin n) (TensorProduct R₀ E₀ B₁) →* GL (Fin n) (TensorProduct R₀ E₀ B₂) where
  toFun g :=
    { val := 1 + (g.val - 1).map (tensorLiftNonUnital (E₀ := E₀) e he)
      inv := 1 + ((g⁻¹).val - 1).map (tensorLiftNonUnital (E₀ := E₀) e he)
      val_inv := by rw [← map_one_add_mul, Units.mul_inv]; ext i j; simp
      inv_val := by rw [← map_one_add_mul, Units.inv_mul]; ext i j; simp }
  map_one' := Units.ext (by ext i j; simp)
  map_mul' g h := Units.ext (map_one_add_mul _ g.val h.val)
private lemma ring_one_add_mul_expand {R : Type*} [Ring R] (D J Dt : R) :
    (1 + D) * J * (1 + Dt) = J + (D * J + J * Dt + D * J * Dt) := by noncomm_ring
private lemma matrix_map_add3_zero {n : ℕ} {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (φ : R₁ →ₙ+* R₂) {A B C : Matrix (Fin n) (Fin n) R₁} (h : A + B + C = 0) :
    A.map φ + B.map φ + C.map φ = 0 := by
  ext i j; change φ (A i j) + φ (B i j) + φ (C i j) = 0
  rw [← map_add, ← map_add, ← Matrix.add_apply, ← Matrix.add_apply, h, Matrix.zero_apply, map_zero]
private lemma glLift_mem_U_of_nonUnital {n : ℕ} {R₁ R₂ : Type*} [CommRing R₁] [StarRing R₁]
    [CommRing R₂] [StarRing R₂] (J₁ : Matrix (Fin n) (Fin n) R₁) (J₂ : Matrix (Fin n) (Fin n) R₂)
    (φ : R₁ →ₙ+* R₂) (hstar : ∀ z, φ (star z) = star (φ z))
    (hL : ∀ i j z, φ (J₁ i j * z) = J₂ i j * φ z)
    (hR : ∀ z i j, φ (z * J₁ i j) = φ z * J₂ i j)
    (g : GL (Fin n) R₁) (hg : g ∈ U J₁) :
    (⟨1 + (g.val - 1).map φ, 1 + ((g⁻¹).val - 1).map φ,
      by rw [← map_one_add_mul, Units.mul_inv]; ext i j; simp,
      by rw [← map_one_add_mul, Units.inv_mul]; ext i j; simp⟩ : GL (Fin n) R₂) ∈ U J₂ := by
  rw [mem_U_iff]; set δ := g.val - 1
  have hrel₁ : δ * J₁ + J₁ * δᴴ + δ * J₁ * δᴴ = 0 := by
    have hg' := mem_U_iff.mp hg
    rw [show g.val = 1 + δ by simp [δ], conjTranspose_add, conjTranspose_one,
      ring_one_add_mul_expand] at hg'
    exact add_left_cancel (hg'.trans (add_zero _).symm)
  have hct : (δ.map φ)ᴴ = δᴴ.map φ := by ext i j; simp [conjTranspose_apply, hstar]
  have hmR : (δ * J₁).map φ = δ.map φ * J₂ := by ext i j; simp [Matrix.mul_apply, map_sum, hR]
  have hmL : (J₁ * δᴴ).map φ = J₂ * (δ.map φ)ᴴ := by
    rw [hct]; ext i j; simp [Matrix.mul_apply, map_sum, hL]
  have hm3 : (δ * J₁ * δᴴ).map φ = δ.map φ * J₂ * (δ.map φ)ᴴ := by
    rw [hct, ← hmR]; ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hrel₂ : δ.map φ * J₂ + J₂ * (δ.map φ)ᴴ + δ.map φ * J₂ * (δ.map φ)ᴴ = 0 := by
    rw [← hm3, ← hmR, ← hmL]; exact matrix_map_add3_zero φ hrel₁
  change (1 + δ.map φ) * J₂ * (1 + δ.map φ)ᴴ = J₂
  rw [conjTranspose_add, conjTranspose_one, ring_one_add_mul_expand, hrel₂, add_zero]
private lemma glLiftNonUnital_mem_adelicUnitaryGroup {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    {B₁ B₂ : Type*} [CommRing B₁] [Algebra (maximalRealSubfield E) B₁]
    [CommRing B₂] [Algebra (maximalRealSubfield E) B₂] (e : B₁ →ₙ+* B₂)
    (he : ∀ r b, e (algebraMap (maximalRealSubfield E) B₁ r * b) =
      algebraMap (maximalRealSubfield E) B₂ r * e b) (g : adelicUnitaryGroup E J B₁) :
    glLiftNonUnital (E₀ := E) e he g.1 ∈ adelicUnitaryGroup E J B₂ := by
  let _ := adelicCMStarRing E B₁; let _ := adelicCMStarRing E B₂
  let eT := tensorLiftNonUnital (E₀ := E) e he
  let inc₁ : E →+* TensorProduct (maximalRealSubfield E) E B₁ :=
    (includeLeft : E →ₐ[maximalRealSubfield E] _).toRingHom
  let inc₂ : E →+* TensorProduct (maximalRealSubfield E) E B₂ :=
    (includeLeft : E →ₐ[maximalRealSubfield E] _).toRingHom
  have hstar : ∀ z, eT (star z) = star (eT z) := fun z ↦
    TensorProduct.inductionOn z (fun x b ↦ by
        change eT (Algebra.TensorProduct.map _ _ (x ⊗ₜ[maximalRealSubfield E] b)) =
          Algebra.TensorProduct.map _ _ (eT (x ⊗ₜ[maximalRealSubfield E] b))
        rw [Algebra.TensorProduct.map_tmul, tensorLiftNonUnital_tmul, tensorLiftNonUnital_tmul,
          Algebra.TensorProduct.map_tmul]; rfl)
      (fun _ _ hu hv ↦ by rw [star_add, map_add, hu, hv, map_add, star_add])
  have hleft : ∀ x z, eT (inc₁ x * z) = inc₂ x * eT z := fun x z ↦
    TensorProduct.inductionOn z (fun y b ↦ by
      change eT ((x ⊗ₜ[maximalRealSubfield E] (1 : B₁)) * (y ⊗ₜ[maximalRealSubfield E] b)) =
        (x ⊗ₜ[maximalRealSubfield E] (1 : B₂)) * eT (y ⊗ₜ[maximalRealSubfield E] b)
      rw [tmul_mul_tmul, one_mul, tensorLiftNonUnital_tmul, tensorLiftNonUnital_tmul,
        tmul_mul_tmul, one_mul])
      (fun _ _ hu hv ↦ by rw [mul_add, map_add, hu, hv, map_add, mul_add])
  exact glLift_mem_U_of_nonUnital (J.map inc₁) (J.map inc₂) eT hstar
    (fun i j z ↦ by rw [Matrix.map_apply, Matrix.map_apply]; exact hleft (J i j) z)
    (fun z i j ↦ by rw [mul_comm z, Matrix.map_apply, Matrix.map_apply, hleft, mul_comm]) g.1 g.2
private def adelicUnitaryNonUnitalLift {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    {B₁ B₂ : Type*} [CommRing B₁] [Algebra (maximalRealSubfield E) B₁]
    [CommRing B₂] [Algebra (maximalRealSubfield E) B₂] (e : B₁ →ₙ+* B₂)
    (he : ∀ r b, e (algebraMap (maximalRealSubfield E) B₁ r * b) =
      algebraMap (maximalRealSubfield E) B₂ r * e b) :
    adelicUnitaryGroup E J B₁ →* adelicUnitaryGroup E J B₂ where
  toFun g := ⟨glLiftNonUnital (E₀ := E) e he g.1, glLiftNonUnital_mem_adelicUnitaryGroup E J e he g⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)
private lemma adelicUnitaryNonUnitalLift_comm {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    {B₁ B₂ B : Type*} [CommRing B₁] [Algebra (maximalRealSubfield E) B₁]
    [CommRing B₂] [Algebra (maximalRealSubfield E) B₂]
    [CommRing B] [Algebra (maximalRealSubfield E) B]
    (e₁ : B₁ →ₙ+* B) (he₁ : ∀ r b, e₁ (algebraMap _ B₁ r * b) = algebraMap _ B r * e₁ b)
    (e₂ : B₂ →ₙ+* B) (he₂ : ∀ r b, e₂ (algebraMap _ B₂ r * b) = algebraMap _ B r * e₂ b)
    (horth : ∀ b₁ b₂, e₁ b₁ * e₂ b₂ = 0)
    (g₁ : adelicUnitaryGroup E J B₁) (g₂ : adelicUnitaryGroup E J B₂) :
    adelicUnitaryNonUnitalLift E J e₁ he₁ g₁ * adelicUnitaryNonUnitalLift E J e₂ he₂ g₂ =
      adelicUnitaryNonUnitalLift E J e₂ he₂ g₂ * adelicUnitaryNonUnitalLift E J e₁ he₁ g₁ := by
  have hz : ∀ (z₁ : TensorProduct (maximalRealSubfield E) E B₁)
      (z₂ : TensorProduct (maximalRealSubfield E) E B₂),
      tensorLiftNonUnital (E₀ := E) e₁ he₁ z₁ * tensorLiftNonUnital (E₀ := E) e₂ he₂ z₂ = 0 :=
    fun z₁ z₂ ↦ TensorProduct.inductionOn z₁ (fun x₁ b₁ ↦ TensorProduct.inductionOn z₂
      (fun x₂ b₂ ↦ by
        rw [tensorLiftNonUnital_tmul, tensorLiftNonUnital_tmul, tmul_mul_tmul, horth,
          TensorProduct.tmul_zero])
      (fun _ _ hu hv ↦ by rw [map_add, mul_add, hu, hv, add_zero]))
      (fun _ _ hu hv ↦ by rw [map_add, add_mul, hu, hv, add_zero])
  apply Subtype.ext; apply Units.ext
  set A₁ := (g₁.1.val - 1).map (tensorLiftNonUnital (E₀ := E) e₁ he₁)
  set A₂ := (g₂.1.val - 1).map (tensorLiftNonUnital (E₀ := E) e₂ he₂)
  have h12 : A₁ * A₂ = 0 := by
    ext i j; simp only [A₁, A₂, Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun _ _ ↦ hz _ _
  have h21 : A₂ * A₁ = 0 := by
    ext i j; simp only [A₁, A₂, Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [mul_comm]; exact hz _ _
  change (1 + A₁) * (1 + A₂) = (1 + A₂) * (1 + A₁)
  rw [show (1 + A₁) * (1 + A₂) = 1 + A₁ + A₂ + A₁ * A₂ by noncomm_ring,
    show (1 + A₂) * (1 + A₁) = 1 + A₂ + A₁ + A₂ * A₁ by noncomm_ring, h12, h21, add_zero, add_zero,
    add_right_comm]
private lemma adelicUnitaryNonUnitalLift_inj {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    {B₁ B₂ : Type*} [CommRing B₁] [Algebra (maximalRealSubfield E) B₁]
    [CommRing B₂] [Algebra (maximalRealSubfield E) B₂]
    (e : B₁ →ₙ+* B₂) (he : ∀ r b, e (algebraMap _ B₁ r * b) = algebraMap _ B₂ r * e b)
    (p : B₂ →ₗ[maximalRealSubfield E] B₁) (hp : ∀ b, p (e b) = b) :
    Function.Injective (adelicUnitaryNonUnitalLift E J e he) := by
  let pT := TensorProduct.map (LinearMap.id : E →ₗ[maximalRealSubfield E] E) p
  have hleft_inv : ∀ z, pT (tensorLiftNonUnital (E₀ := E) e he z) = z := fun z ↦
    TensorProduct.inductionOn z (fun x b ↦ by
        rw [tensorLiftNonUnital_tmul]; dsimp only [pT]
        rw [TensorProduct.map_tmul, LinearMap.id_apply, hp])
      (fun _ _ hu hv ↦ by rw [map_add, map_add, hu, hv])
  intro g₁ g₂ h
  have hsub := add_left_cancel (show 1 + (g₁.1.val - 1).map (tensorLiftNonUnital (E₀ := E) e he) =
    1 + (g₂.1.val - 1).map (tensorLiftNonUnital (E₀ := E) e he) from congrArg (fun u ↦ u.1.val) h)
  apply Subtype.ext; apply Units.ext; ext i j
  have hij := congrArg pT (congrFun (congrFun hsub i) j)
  simp only [Matrix.map_apply, hleft_inv, Matrix.sub_apply] at hij; exact sub_left_inj.mp hij
private lemma adele_fst_mul {F : Type*} [Field F] [NumberField F] (a b : AdeleRing (𝓞 F) F)
    (u : InfinitePlace F) : (a * b).1 u = a.1 u * b.1 u := rfl
private lemma adele_snd_mul {F : Type*} [Field F] [NumberField F] (a b : AdeleRing (𝓞 F) F)
    (w : HeightOneSpectrum (𝓞 F)) : (a * b).2 w = a.2 w * b.2 w := rfl
private lemma adele_fst_add {F : Type*} [Field F] [NumberField F] (a b : AdeleRing (𝓞 F) F)
    (u : InfinitePlace F) : (a + b).1 u = a.1 u + b.1 u := rfl
private lemma adele_snd_add {F : Type*} [Field F] [NumberField F] (a b : AdeleRing (𝓞 F) F)
    (w : HeightOneSpectrum (𝓞 F)) : (a + b).2 w = a.2 w + b.2 w := rfl
private lemma adele_eq_fin {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {a b : AdeleRing (𝓞 F) F} (h1 : ∀ u, a.1 u = b.1 u) (hs : a.2 v = b.2 v)
    (hn : ∀ w ≠ v, a.2 w = b.2 w) : a = b := by
  classical
  exact Prod.ext (_root_.funext h1)
    (FiniteAdeleRing.ext F fun w ↦ if h : w = v then h ▸ hs else hn w h)
private lemma adele_eq_inf {F : Type*} [Field F] [NumberField F] (v : InfinitePlace F)
    {a b : AdeleRing (𝓞 F) F} (hs : a.1 v = b.1 v) (hn : ∀ w ≠ v, a.1 w = b.1 w)
    (h2 : ∀ u, a.2 u = b.2 u) : a = b := by
  classical
  exact Prod.ext (_root_.funext fun w ↦ if h : w = v then h ▸ hs else hn w h)
    (FiniteAdeleRing.ext F h2)
private lemma finSub_fst {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) (u : InfinitePlace F) :
    (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1).1 u = 0 := sub_self (1 : u.Completion)
private lemma finSub_snd_same {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1).2 v = x := by
  change (@RestrictedProduct.mulSingle _ _ _ _ (fun u ↦ u.adicCompletionIntegers F)
    (Classical.decEq _) _ _ v (x + 1)) v - 1 = x
  rw [@RestrictedProduct.mulSingle_eq_same _ _ _ _ (fun u ↦ u.adicCompletionIntegers F)
    (Classical.decEq _) _ _ v (x + 1), add_sub_cancel_right]
private lemma finSub_snd_ne {F : Type*} [Field F] [NumberField F]
    {v w : HeightOneSpectrum (𝓞 F)} (hw : w ≠ v) (x : v.adicCompletion F) :
    (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1).2 w = 0 := by
  change (@RestrictedProduct.mulSingle _ _ _ _ (fun u ↦ u.adicCompletionIntegers F)
    (Classical.decEq _) _ _ v (x + 1)) w - 1 = 0
  rw [@RestrictedProduct.mulSingle_eq_of_ne _ _ _ _ (fun u ↦ u.adicCompletionIntegers F)
    (Classical.decEq _) _ _ v w (x + 1) hw, sub_self]
private def finNonUnital (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : v.adicCompletion F →ₙ+* AdeleRing (𝓞 F) F where
  toFun x := AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1
  map_mul' _ _ := adele_eq_fin v (fun _ ↦ by simp only [adele_fst_mul, finSub_fst, mul_zero])
    (by simp only [adele_snd_mul, finSub_snd_same])
    (fun _ hw ↦ by simp only [adele_snd_mul, finSub_snd_ne hw, mul_zero])
  map_zero' := adele_eq_fin v (finSub_fst v 0) (finSub_snd_same v 0) (fun _ hw ↦ finSub_snd_ne hw 0)
  map_add' _ _ := adele_eq_fin v (fun _ ↦ by simp only [adele_fst_add, finSub_fst, add_zero])
    (by simp only [adele_snd_add, finSub_snd_same])
    (fun _ hw ↦ by simp only [adele_snd_add, finSub_snd_ne hw, add_zero])
private lemma finNonUnital_apply {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    finNonUnital F v x = AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1 := rfl
private lemma finNonUnital_lin (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (r : F) (b : v.adicCompletion F) :
    finNonUnital F v (algebraMap F (v.adicCompletion F) r * b) =
      algebraMap F (AdeleRing (𝓞 F) F) r * finNonUnital F v b :=
  adele_eq_fin v
    (fun _ ↦ by rw [adele_fst_mul, finNonUnital_apply, finNonUnital_apply, finSub_fst, finSub_fst,
      mul_zero])
    (by rw [adele_snd_mul, finNonUnital_apply, finNonUnital_apply, finSub_snd_same, finSub_snd_same,
      AdeleRing.algebraMap_snd_apply]; rfl)
    (fun _ hw ↦ by rw [adele_snd_mul, finNonUnital_apply, finNonUnital_apply, finSub_snd_ne hw,
      finSub_snd_ne hw, mul_zero])
private lemma infSub_fst_same {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) (x : v.Completion) :
    (AdeleRing.ofCompletion (𝓞 F) F v (x + 1) - 1).1 v = x := by
  classical
  change (InfiniteAdeleRing.ofCompletion v (x + 1)) v - 1 = x
  rw [InfiniteAdeleRing.ofCompletion_apply, Pi.mulSingle_eq_same, add_sub_cancel_right]
private lemma infSub_fst_ne {F : Type*} [Field F] [NumberField F]
    {v w : InfinitePlace F} (hw : w ≠ v) (x : v.Completion) :
    (AdeleRing.ofCompletion (𝓞 F) F v (x + 1) - 1).1 w = 0 := by
  classical
  change (InfiniteAdeleRing.ofCompletion v (x + 1)) w - 1 = 0
  rw [InfiniteAdeleRing.ofCompletion_apply, Pi.mulSingle_eq_of_ne hw, sub_self]
private lemma infSub_snd {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) (x : v.Completion) (u : HeightOneSpectrum (𝓞 F)) :
    (AdeleRing.ofCompletion (𝓞 F) F v (x + 1) - 1).2 u = 0 := sub_self (1 : u.adicCompletion F)
private def infNonUnital (F : Type*) [Field F] [NumberField F]
    (v : InfinitePlace F) : v.Completion →ₙ+* AdeleRing (𝓞 F) F where
  toFun x := AdeleRing.ofCompletion (𝓞 F) F v (x + 1) - 1
  map_mul' _ _ := adele_eq_inf v (by simp only [adele_fst_mul, infSub_fst_same])
    (fun _ hw ↦ by simp only [adele_fst_mul, infSub_fst_ne hw, mul_zero])
    (fun _ ↦ by simp only [adele_snd_mul, infSub_snd, mul_zero])
  map_zero' := adele_eq_inf v (infSub_fst_same v 0) (fun _ hw ↦ infSub_fst_ne hw 0) (infSub_snd v 0)
  map_add' _ _ := adele_eq_inf v (by simp only [adele_fst_add, infSub_fst_same])
    (fun _ hw ↦ by simp only [adele_fst_add, infSub_fst_ne hw, add_zero])
    (fun _ ↦ by simp only [adele_snd_add, infSub_snd, add_zero])
private lemma infNonUnital_apply {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) (x : v.Completion) :
    infNonUnital F v x = AdeleRing.ofCompletion (𝓞 F) F v (x + 1) - 1 := rfl
private lemma infNonUnital_lin (F : Type*) [Field F] [NumberField F]
    (v : InfinitePlace F) (r : F) (b : v.Completion) :
    infNonUnital F v (algebraMap F v.Completion r * b) =
      algebraMap F (AdeleRing (𝓞 F) F) r * infNonUnital F v b :=
  adele_eq_inf v
    (by rw [adele_fst_mul, infNonUnital_apply, infNonUnital_apply, infSub_fst_same,
      infSub_fst_same]; rfl)
    (fun _ hw ↦ by rw [adele_fst_mul, infNonUnital_apply, infNonUnital_apply, infSub_fst_ne hw,
      infSub_fst_ne hw, mul_zero])
    (fun _ ↦ by rw [adele_snd_mul, infNonUnital_apply, infNonUnital_apply, infSub_snd, infSub_snd,
      mul_zero])
/-- Finite-place unitary embedding into `adelicUnitaryGroup E J (AdeleRing ...)`. -/
def uOfAdicPlace {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) :
    adelicUnitaryGroup E J (v.adicCompletion (maximalRealSubfield E)) →*
      adelicUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :=
  adelicUnitaryNonUnitalLift E J (finNonUnital (maximalRealSubfield E) v)
    (finNonUnital_lin (maximalRealSubfield E) v)
/-- Archimedean unitary embedding into `adelicUnitaryGroup E J (AdeleRing ...)`. -/
def uOfCompPlace {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (v : InfinitePlace (maximalRealSubfield E)) :
    adelicUnitaryGroup E J v.Completion →*
      adelicUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :=
  adelicUnitaryNonUnitalLift E J (infNonUnital (maximalRealSubfield E) v)
    (infNonUnital_lin (maximalRealSubfield E) v)
/-- Distinct finite-place unitary embeddings commute. -/
theorem uOfAdicPlace_comm_of_ne {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    {v₁ v₂ : HeightOneSpectrum (𝓞 (maximalRealSubfield E))} (hne : v₁ ≠ v₂)
    (g₁ : adelicUnitaryGroup E J (v₁.adicCompletion (maximalRealSubfield E)))
    (g₂ : adelicUnitaryGroup E J (v₂.adicCompletion (maximalRealSubfield E))) :
    uOfAdicPlace E J v₁ g₁ * uOfAdicPlace E J v₂ g₂ =
      uOfAdicPlace E J v₂ g₂ * uOfAdicPlace E J v₁ g₁ :=
  adelicUnitaryNonUnitalLift_comm E J _ _ _ _ (fun _ _ ↦ adele_eq_fin v₁
    (fun _ ↦ by rw [adele_fst_mul, finNonUnital_apply, finSub_fst, zero_mul]; rfl)
    (by rw [adele_snd_mul, finNonUnital_apply v₂, finSub_snd_ne hne, mul_zero]; rfl)
    (fun _ hw ↦ by rw [adele_snd_mul, finNonUnital_apply, finSub_snd_ne hw, zero_mul]; rfl)) g₁ g₂
/-- Every finite-place unitary embedding commutes with every archimedean unitary embedding. -/
theorem uOfAdicPlace_comm_uOfCompPlace {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (v_inf : InfinitePlace (maximalRealSubfield E))
    (g₁ : adelicUnitaryGroup E J (v.adicCompletion (maximalRealSubfield E)))
    (g₂ : adelicUnitaryGroup E J v_inf.Completion) :
    uOfAdicPlace E J v g₁ * uOfCompPlace E J v_inf g₂ =
      uOfCompPlace E J v_inf g₂ * uOfAdicPlace E J v g₁ :=
  adelicUnitaryNonUnitalLift_comm E J _ _ _ _ (fun _ _ ↦ adele_eq_fin v
    (fun _ ↦ by rw [adele_fst_mul, finNonUnital_apply, finSub_fst, zero_mul]; rfl)
    (by rw [adele_snd_mul, infNonUnital_apply, infSub_snd, mul_zero]; rfl)
    (fun _ _ ↦ by rw [adele_snd_mul, infNonUnital_apply, infSub_snd, mul_zero]; rfl)) g₁ g₂
/-- Distinct archimedean unitary embeddings commute. -/
theorem uOfCompPlace_comm_of_ne {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    {v₁ v₂ : InfinitePlace (maximalRealSubfield E)} (hne : v₁ ≠ v₂)
    (g₁ : adelicUnitaryGroup E J v₁.Completion) (g₂ : adelicUnitaryGroup E J v₂.Completion) :
    uOfCompPlace E J v₁ g₁ * uOfCompPlace E J v₂ g₂ =
      uOfCompPlace E J v₂ g₂ * uOfCompPlace E J v₁ g₁ :=
  adelicUnitaryNonUnitalLift_comm E J _ _ _ _ (fun _ _ ↦ adele_eq_inf v₁
    (by rw [adele_fst_mul, infNonUnital_apply v₂, infSub_fst_ne hne, mul_zero]; rfl)
    (fun _ hw ↦ by rw [adele_fst_mul, infNonUnital_apply, infSub_fst_ne hw, zero_mul]; rfl)
    (fun _ ↦ by rw [adele_snd_mul, infNonUnital_apply, infSub_snd, zero_mul]; rfl)) g₁ g₂
/-- Every finite-place unitary embedding `uOfAdicPlace E J v` is injective. -/
theorem uOfAdicPlace_injective {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) : Function.Injective (uOfAdicPlace E J v) :=
  adelicUnitaryNonUnitalLift_inj E J _ _
    { toFun := fun a ↦ a.2 v, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun r a ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]
        change (algebraMap (maximalRealSubfield E)
          (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) r).2 v * a.2 v = _
        rw [AdeleRing.algebraMap_snd_apply]; rfl } (finSub_snd_same v)
/-- Every archimedean unitary embedding `uOfCompPlace E J v` is injective. -/
theorem uOfCompPlace_injective {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (v : InfinitePlace (maximalRealSubfield E)) : Function.Injective (uOfCompPlace E J v) :=
  adelicUnitaryNonUnitalLift_inj E J _ _
    { toFun := fun a ↦ a.1 v, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ by rw [Algebra.smul_def, Algebra.smul_def]; rfl } (infSub_fst_same v)
variable {E}
section SplitPlaceCompanions

variable {n : ℕ} {R : Type*} [CommRing R]

private def splitHermTransposeGL (g : GL (Fin n) R) : GL (Fin n) R where
  val := g.valᵀ; inv := (g⁻¹ : GL (Fin n) R).valᵀ
  val_inv := by rw [← transpose_mul, Units.inv_mul, transpose_one]
  inv_val := by rw [← transpose_mul, Units.mul_inv, transpose_one]
/-- Split-place companion $J_1^{\mathsf{T}} g_1^{-\mathsf{T}} J_1^{-\mathsf{T}}$. -/
def splitHermCompanion (J₁ g₁ : GL (Fin n) R) : GL (Fin n) R :=
  splitHermTransposeGL J₁ * splitHermTransposeGL g₁⁻¹ * splitHermTransposeGL J₁⁻¹
@[simp]
theorem coe_splitHermCompanion (J₁ g₁ : GL (Fin n) R) :
    (splitHermCompanion J₁ g₁ : Matrix (Fin n) (Fin n) R) =
      J₁.valᵀ * (g₁⁻¹ : GL (Fin n) R).valᵀ * (J₁⁻¹ : GL (Fin n) R).valᵀ := by rfl
/-- Determinant relation: $\det(\mathrm{comp}_{J_1}(g_1)) = \det(g_1^{-1})$. -/
theorem det_splitHermCompanion (J₁ g₁ : GL (Fin n) R) :
    (splitHermCompanion J₁ g₁).val.det = (g₁⁻¹ : GL (Fin n) R).val.det := by
  rw [coe_splitHermCompanion, det_mul, det_mul, det_transpose, det_transpose, det_transpose]
  have hJJ : J₁.val.det * (J₁⁻¹ : GL (Fin n) R).val.det = 1 := by
    rw [← det_mul, Units.mul_inv, det_one]
  calc J₁.val.det * (g₁⁻¹ : GL (Fin n) R).val.det * (J₁⁻¹ : GL (Fin n) R).val.det
      = (J₁.val.det * (J₁⁻¹ : GL (Fin n) R).val.det) * (g₁⁻¹ : GL (Fin n) R).val.det := by ring
    _ = (g₁⁻¹ : GL (Fin n) R).val.det := by rw [hJJ, one_mul]
/-- Split-place isomorphism $\mathrm{U}(J_1, J_1^{\mathsf{T}}) \simeq_* \mathrm{GL}_n(R)$. -/
def splitHermSwapProdEquiv (J₁ : GL (Fin n) R) :
    U (SwapProd.pairMatrix J₁.val J₁.valᵀ) ≃* GL (Fin n) R where
  toFun g := Matrix.GeneralLinearGroup.map (SwapProd.fstRingHom (R := R)) g.1
  invFun g₁ := ⟨SwapProd.pairGL g₁ (splitHermCompanion J₁ g₁), mem_U_iff.mpr (by
    rw [SwapProd.coe_pairGL, SwapProd.pairMatrix_mul, SwapProd.conjTranspose_pairMatrix,
      SwapProd.pairMatrix_mul]
    rw [show g₁.val * J₁.val * (splitHermCompanion J₁ g₁).valᵀ = J₁.val by
      rw [coe_splitHermCompanion, transpose_mul, transpose_mul, transpose_transpose,
        transpose_transpose, transpose_transpose]; simp [Matrix.mul_assoc],
      show (splitHermCompanion J₁ g₁).val * J₁.valᵀ * g₁.valᵀ = J₁.valᵀ by
      rw [coe_splitHermCompanion]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (J₁⁻¹ : GL (Fin n) R).valᵀ, ← transpose_mul, Units.mul_inv,
        transpose_one, Matrix.one_mul, ← transpose_mul, Units.mul_inv, transpose_one,
        Matrix.mul_one]])⟩
  left_inv g := Subtype.ext <| by
    set g₁ := Matrix.GeneralLinearGroup.map (SwapProd.fstRingHom (R := R)) g.1
    set g₂ := Matrix.GeneralLinearGroup.map (SwapProd.sndRingHom (R := R)) g.1
    have hg_pair : g.1 = SwapProd.pairGL g₁ g₂ := Units.ext <| by
      rw [SwapProd.coe_pairGL]; exact Matrix.ext fun i j ↦ SwapProd.ext
        (by rw [SwapProd.fst_pairMatrix]; exact (SwapProd.fstRingHom_apply (g.1.val i j)).symm)
        (by rw [SwapProd.snd_pairMatrix]; exact (SwapProd.sndRingHom_apply (g.1.val i j)).symm)
    have hU := mem_U_iff.mp g.2
    rw [hg_pair, SwapProd.coe_pairGL, SwapProd.pairMatrix_mul, SwapProd.conjTranspose_pairMatrix,
      SwapProd.pairMatrix_mul] at hU
    have hfst : g₁.val * J₁.val * g₂.valᵀ = J₁.val := by
      simpa only [SwapProd.map_fstRingHom_pairMatrix] using
        congrArg (fun M ↦ M.map (SwapProd.fstRingHom (R := R))) hU
    have hg2 : g₂ = splitHermCompanion J₁ g₁ := Units.ext <| by
      have hg2T : g₂.valᵀ = (J₁⁻¹ : GL (Fin n) R).val * (g₁⁻¹ : GL (Fin n) R).val * J₁.val := by
        simpa [Matrix.mul_assoc] using
          congrArg (fun M ↦ (J₁⁻¹ : GL (Fin n) R).val * (g₁⁻¹ : GL (Fin n) R).val * M) hfst
      rw [← transpose_transpose g₂.val, hg2T, transpose_mul, transpose_mul, ← Matrix.mul_assoc]; rfl
    rw [hg2] at hg_pair; exact hg_pair.symm
  right_inv g₁ := SwapProd.map_fstRingHom_pairGL g₁ _
  map_mul' a b := map_mul (Matrix.GeneralLinearGroup.map (SwapProd.fstRingHom (R := R))) a.1 b.1
@[simp]
theorem splitHermSwapProdEquiv_symm_fst (J₁ g₁ : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.map (SwapProd.fstRingHom (R := R))
      ((splitHermSwapProdEquiv J₁).symm g₁).1 = g₁ := SwapProd.map_fstRingHom_pairGL g₁ _
@[simp]
theorem splitHermSwapProdEquiv_symm_snd (J₁ g₁ : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.map (SwapProd.sndRingHom (R := R))
      ((splitHermSwapProdEquiv J₁).symm g₁).1 = splitHermCompanion J₁ g₁ := by
  apply Units.ext; ext i j
  change SwapProd.sndRingHom ((SwapProd.pairGL g₁ (splitHermCompanion J₁ g₁)).val i j) = _
  rw [SwapProd.sndRingHom_apply, SwapProd.coe_pairGL, SwapProd.snd_pairMatrix]
/-- Ring-homomorphism naturality of the split-place companion. -/
theorem map_splitHermCompanion {S : Type*} [CommRing S] (φ : R →+* S) (J₁ g₁ : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.map φ (splitHermCompanion J₁ g₁) =
      splitHermCompanion (Matrix.GeneralLinearGroup.map φ J₁)
        (Matrix.GeneralLinearGroup.map φ g₁) := by
  have hT : ∀ h : GL (Fin n) R, Matrix.GeneralLinearGroup.map φ (splitHermTransposeGL h) =
      splitHermTransposeGL (Matrix.GeneralLinearGroup.map φ h) := fun _ ↦
    Units.ext (Matrix.ext fun _ _ ↦ rfl)
  simp only [splitHermCompanion, map_mul, map_inv, hT]
/-- Ring-homomorphism naturality of `splitHermSwapProdEquiv` along any $\varphi : R \to+* S$. -/
theorem splitHermSwapProdEquiv_naturality {S : Type*} [CommRing S] (φ : R →+* S)
    (J₁ : GL (Fin n) R) (g : U (SwapProd.pairMatrix J₁.val J₁.valᵀ)) :
    let φSwap : SwapProd R →+* SwapProd S := SwapProd.ringEquivProd.symm.toRingHom.comp
      ((RingHom.prodMap φ φ).comp SwapProd.ringEquivProd.toRingHom)
    Matrix.GeneralLinearGroup.map φ (splitHermSwapProdEquiv J₁ g) =
      Matrix.GeneralLinearGroup.map (SwapProd.fstRingHom (R := S))
        (Matrix.GeneralLinearGroup.map φSwap g.1) := by
  intro φSwap; apply Units.ext; ext i j
  change φ (SwapProd.fstRingHom (g.1.val i j)) = SwapProd.fstRingHom (φSwap (g.1.val i j))
  rw [SwapProd.fstRingHom_apply, SwapProd.fstRingHom_apply]
  dsimp only [φSwap, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  have h1 := SwapProd.ringEquivProd_apply (SwapProd.ringEquivProd.symm
    (RingHom.prodMap φ φ (SwapProd.ringEquivProd (g.1.val i j))))
  rw [RingEquiv.apply_symm_apply] at h1
  have h0 : (RingHom.prodMap φ φ (SwapProd.ringEquivProd (g.1.val i j))).1 = φ (g.1.val i j).fst :=
    by rw [SwapProd.ringEquivProd_apply]; rfl
  exact h0.symm.trans (congrArg Prod.fst h1)
/-- Explicit factorization of `(uHermSwapProdMulEquiv J).symm`. -/
theorem uHermSwapProdMulEquiv_symm_eq_splitUnitaryEquivSwapProdU (J g : GL (Fin n) R) :
    (uHermSwapProdMulEquiv J).symm g =
      splitUnitaryEquivSwapProdU J ((splitUnitaryEquivGL J).symm (transposeGL g⁻¹)) := by
  apply (uHermSwapProdMulEquiv J).injective
  rw [MulEquiv.apply_symm_apply, uHermSwapProdMulEquiv_splitUnitaryEquivSwapProdU,
    splitUnitaryEquivGL_symm_apply]
  have hmul : (transposeGL g⁻¹ : GL (Fin n) R) * transposeGL g = 1 := Units.ext <| by
    rw [Units.val_mul, coe_transposeGL, coe_transposeGL, Units.val_one, ← transpose_mul,
      Units.mul_inv, transpose_one]
  change g = transposeGL (transposeGL g⁻¹)⁻¹
  rw [inv_eq_of_mul_eq_one_right hmul, transposeGL_transposeGL]
end SplitPlaceCompanions
end AdelicCMUnitary

/-! ### 3. Regular $C$-Algebraic Weights, Borel Character Calculus, and CM Prime Conjugation -/

section RegularWeightAndBorel

variable {E : Type*} [Field E] {n : ℕ}

/-- Zero weight is regular $C$-algebraic conjugate-self-dual. -/
theorem regularWeight_zero : IsRegularCAlgebraicWeight (0 : (E →+* ℂ) → Fin n → ℤ) :=
  (isRegularCAlgebraicWeight_iff _).mpr ⟨fun _ ↦ antitone_const, fun _ _ ↦ by simp⟩
/-- Pointwise sum of two regular $C$-algebraic weights is regular $C$-algebraic. -/
theorem regularWeight_add {a b : (E →+* ℂ) → Fin n → ℤ}
    (ha : IsRegularCAlgebraicWeight a) (hb : IsRegularCAlgebraicWeight b) :
    IsRegularCAlgebraicWeight (a + b) := by
  rw [isRegularCAlgebraicWeight_iff] at ha hb ⊢
  refine ⟨fun τ _ _ hij ↦ add_le_add (ha.1 τ hij) (hb.1 τ hij), fun τ k ↦ ?_⟩
  change (a ((starRingEnd ℂ).comp τ) (Fin.rev k) + b ((starRingEnd ℂ).comp τ) (Fin.rev k)) +
    (a τ k + b τ k) = 0; linarith [ha.2 τ k, hb.2 τ k]
/-- Nonnegative integer scalar multiple of a regular $C$-algebraic weight is regular. -/
theorem regularWeight_zsmul_of_nonneg {a : (E →+* ℂ) → Fin n → ℤ}
    (ha : IsRegularCAlgebraicWeight a) {c : ℤ} (hc : 0 ≤ c) :
    IsRegularCAlgebraicWeight (c • a) := by
  rw [isRegularCAlgebraicWeight_iff] at ha ⊢
  refine ⟨fun τ _ _ hij ↦ mul_le_mul_of_nonneg_left (ha.1 τ hij) hc, fun τ k ↦ ?_⟩
  change c * a ((starRingEnd ℂ).comp τ) (Fin.rev k) + c * a τ k = 0
  rw [← mul_add, ha.2 τ k, mul_zero]
/-- Conjugate-embedding reflection identity: $a_{\bar{\tau}}(k) = -a_\tau(n - 1 - k)$. -/
theorem regularWeight_conj_rev {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) (k : Fin n) : a ((starRingEnd ℂ).comp τ) k = -a τ (Fin.rev k) := by
  have h := ((isRegularCAlgebraicWeight_iff a).mp ha).2 τ (Fin.rev k)
  rw [Fin.rev_rev] at h; linarith
/-- Reversed negation $k \mapsto -a_\tau(n - 1 - k)$ preserves `IsRegularCAlgebraicWeight`. -/
theorem regularWeight_neg_rev {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a) :
    IsRegularCAlgebraicWeight (fun τ k ↦ -a τ (Fin.rev k)) := by
  rw [isRegularCAlgebraicWeight_iff] at ha ⊢
  refine ⟨fun τ _ _ hij ↦ neg_le_neg (ha.1 τ (Fin.rev_le_rev.mpr hij)), fun τ k ↦ ?_⟩
  have h := ha.2 τ (Fin.rev k); rw [Fin.rev_rev] at h ⊢; linarith
/-- Precomposition with complex conjugation preserves `IsRegularCAlgebraicWeight`. -/
theorem regularWeight_comp_conj {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a) :
    IsRegularCAlgebraicWeight (fun τ ↦ a ((starRingEnd ℂ).comp τ)) := by
  convert regularWeight_neg_rev ha using 1
  exact funext fun τ ↦ funext fun k ↦ regularWeight_conj_rev ha τ k
/-- Diagonal element $\mathrm{diag}(u_0, \dots, u_{n - 1}) \in B_n(\mathbb{C})$. -/
def diagMatrixToBorel (u : Fin n → ℂˣ) : blockParabolicSubgroup ⟨n, id⟩ ℂ :=
  ⟨diagonalGL u, ⟨fun _ _ hij ↦ by rw [coe_diagonalGL]; exact diagonal_apply_ne _ (ne_of_gt hij),
    fun _ _ hij ↦ by
      have hmul : diagonalGL u * diagonalGL (fun k ↦ (u k)⁻¹) = 1 := Units.ext <| by
        rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, diagonal_mul_diagonal]
        ext r s; by_cases hrs : r = s <;> simp [hrs]
      rw [inv_eq_of_mul_eq_one_right hmul, coe_diagonalGL]
      exact diagonal_apply_ne _ (ne_of_gt hij)⟩⟩
@[simp]
theorem val_diagMatrixToBorel (u : Fin n → ℂˣ) :
    (diagMatrixToBorel u).1.val = Matrix.diagonal (fun k ↦ (u k : ℂ)) := by exact coe_diagonalGL u
/-- Central scalar element $z \cdot I_n \in B_n(\mathbb{C})$. -/
def scalarToBorel (z : ℂˣ) : blockParabolicSubgroup ⟨n, id⟩ ℂ :=
  diagMatrixToBorel (fun _ : Fin n ↦ z)
@[simp]
theorem val_scalarToBorel (z : ℂˣ) :
    (scalarToBorel (n := n) z).1.val = (z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j; rw [scalarToBorel, val_diagMatrixToBorel, Matrix.smul_apply]
  by_cases hij : i = j; · subst hij; simp
  · simp [hij]
/-- Exact evaluation of `borelWeightChar` on diagonal matrices. -/
theorem borelWeightChar_eval_diagonal (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (u : Fin n → ℂˣ) :
    (borelWeightChar a τ (diagMatrixToBorel u) : ℂ) =
      ∏ k : Fin n,
        (u k : ℂ) ^ (-a τ k) * (star (u k : ℂ)) ^ (a τ k + ((n : ℤ) - 1 - 2 * (k.1 : ℤ))) := by
  rw [coe_borelWeightChar]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [val_diagMatrixToBorel, diagonal_apply_eq]
private lemma prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {z : ℂ}
    (hz : z ≠ 0) (f : ι → ℤ) : (∏ k ∈ s, z ^ f k) = z ^ ∑ k ∈ s, f k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hz]
private lemma sum_halfModulus_eq_zero (n : ℕ) :
    ∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k.1 : ℤ)) = 0 := by
  have hrev := Equiv.sum_comp Fin.revPerm (fun k : Fin n ↦ ((n : ℤ) - 1 - 2 * (k.1 : ℤ)))
  simp only [Fin.revPerm_apply] at hrev
  have h2 : (∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k.1 : ℤ))) +
      (∑ k : Fin n, ((n : ℤ) - 1 - 2 * ((Fin.rev k).1 : ℤ))) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have hk : (Fin.rev k).1 + k.1 + 1 = n := by simp only [Fin.val_rev]; omega
      omega
  linarith
/-- Central scalar evaluation of `borelWeightChar`. -/
theorem borelWeightChar_eval_scalar (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (z : ℂˣ) :
    (borelWeightChar a τ (scalarToBorel z) : ℂ) =
      (z : ℂ) ^ (-∑ k : Fin n, a τ k) * (star (z : ℂ)) ^ (∑ k : Fin n, a τ k) := by
  rw [scalarToBorel, borelWeightChar_eval_diagonal, Finset.prod_mul_distrib,
    prod_zpow_eq_zpow_sum Finset.univ z.ne_zero,
    prod_zpow_eq_zpow_sum Finset.univ (star_ne_zero.mpr z.ne_zero),
    Finset.sum_neg_distrib, Finset.sum_add_distrib, sum_halfModulus_eq_zero, add_zero]
/-- Real central scalars $r \cdot I_n$ lie in the kernel of `borelWeightChar`. -/
theorem borelWeightChar_eval_real_scalar (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (r : ℝˣ) :
    borelWeightChar a τ (scalarToBorel (Units.map Complex.ofRealHom.toMonoidHom r)) = 1 := by
  apply Units.ext; rw [borelWeightChar_eval_scalar, Units.val_one]
  rw [show star ((Units.map Complex.ofRealHom.toMonoidHom r : ℂˣ) : ℂ) =
      ((Units.map Complex.ofRealHom.toMonoidHom r : ℂˣ) : ℂ) from Complex.conj_ofReal (r : ℝ),
    ← zpow_add₀ (Units.ne_zero _), neg_add_cancel, zpow_zero]
/-- Additivity of `borelWeightChar` in the weight parameter relative to $0$. -/
theorem borelWeightChar_add_weight (a b : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ)
    (x : blockParabolicSubgroup ⟨n, id⟩ ℂ) :
    (borelWeightChar (a + b) τ x : ℂ) * (borelWeightChar 0 τ x : ℂ) =
      (borelWeightChar a τ x : ℂ) * (borelWeightChar b τ x : ℂ) := by
  rw [coe_borelWeightChar, coe_borelWeightChar, coe_borelWeightChar, coe_borelWeightChar,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hxk : x.1.val k k ≠ 0 := by
    have hm : (x.1.val * (x.1⁻¹).val) k k = x.1.val k k * (x.1⁻¹).val k k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · intro m _ hmk; rcases lt_or_gt_of_ne hmk with h | h
        · rw [x.2.1 k m h, zero_mul]
        · rw [x.2.2 m k h, mul_zero]
      · exact fun hk ↦ absurd (Finset.mem_univ k) hk
    rw [Units.mul_inv, one_apply_eq] at hm; exact left_ne_zero_of_mul_eq_one hm.symm
  have hxs := star_ne_zero.mpr hxk; set d : ℤ := (n : ℤ) - 1 - 2 * (k.1 : ℤ)
  have h1 : x.1.val k k ^ (-(a τ k + b τ k)) * x.1.val k k ^ (-(0 : ℤ)) =
      x.1.val k k ^ (-a τ k) * x.1.val k k ^ (-b τ k) := by
    rw [← zpow_add₀ hxk, ← zpow_add₀ hxk]; congr 1; ring
  have h2 : star (x.1.val k k) ^ (a τ k + b τ k + d) * star (x.1.val k k) ^ ((0 : ℤ) + d) =
      star (x.1.val k k) ^ (a τ k + d) * star (x.1.val k k) ^ (b τ k + d) := by
    rw [← zpow_add₀ hxs, ← zpow_add₀ hxs]; congr 1; ring
  change (x.1.val k k ^ (-(a τ k + b τ k)) * star (x.1.val k k) ^ (a τ k + b τ k + d)) *
    (x.1.val k k ^ (-(0 : ℤ)) * star (x.1.val k k) ^ ((0 : ℤ) + d)) = _
  rw [mul_mul_mul_comm, h1, h2, mul_mul_mul_comm]
/-- Conjugate-self-dual diagonal reflection of `borelWeightChar`. -/
theorem borelWeightChar_conj_diagonal {a : (E →+* ℂ) → Fin n → ℤ}
    (ha : IsRegularCAlgebraicWeight a) (τ : E →+* ℂ) (u : Fin n → ℂˣ) :
    borelWeightChar a ((starRingEnd ℂ).comp τ) (diagMatrixToBorel u) =
      (borelWeightChar a τ (diagMatrixToBorel (fun k ↦ u (Fin.rev k))))⁻¹ := by
  apply Units.ext
  rw [Units.val_inv_eq_inv_val, borelWeightChar_eval_diagonal, borelWeightChar_eval_diagonal,
    ← Finset.prod_inv_distrib, ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hrev_k : ((n : ℤ) - 1 - 2 * ((Fin.rev k).1 : ℤ)) = -((n : ℤ) - 1 - 2 * (k.1 : ℤ)) := by
    have := Fin.val_rev k; omega
  have ha_rev : a ((starRingEnd ℂ).comp τ) (Fin.rev k) = -a τ k := by
    have h := regularWeight_conj_rev ha τ (Fin.rev k); rwa [Fin.rev_rev] at h
  change (u (Fin.rev k) : ℂ) ^ (-a ((starRingEnd ℂ).comp τ) (Fin.rev k)) *
      (star (u (Fin.rev k) : ℂ)) ^ (a ((starRingEnd ℂ).comp τ) (Fin.rev k) +
        ((n : ℤ) - 1 - 2 * ((Fin.rev k).1 : ℤ))) =
    ((u (Fin.rev k) : ℂ) ^ (-a τ k) *
      (star (u (Fin.rev k) : ℂ)) ^ (a τ k + ((n : ℤ) - 1 - 2 * (k.1 : ℤ))))⁻¹
  rw [ha_rev, hrev_k, neg_neg, mul_inv, ← _root_.zpow_neg, ← _root_.zpow_neg, neg_neg]
  congr 2; ring
private lemma denseFunctionEmbed_transport {G H₁ H₂ : Type*} [Mul G]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (act₁ : G → H₁ → H₁) (act₂ : G → H₂ → H₂)
    (hU : ∀ g x, U (act₁ g x) = act₂ g (U x)) {W : Submodule ℂ H₁} {ι : W →ₗ[ℂ] (G → ℂ)}
    (hdense : Dense (W : Set H₁)) (hinv : ∀ g (w : W), act₁ g w.1 ∈ W) (hinj : Function.Injective ι)
    (hequiv : ∀ (w : W) h g (hw' : act₁ h w.1 ∈ W), ι ⟨act₁ h w.1, hw'⟩ g = ι w (g * h)) :
    ∃ (W₂ : Submodule ℂ H₂) (ι₂ : W₂ →ₗ[ℂ] (G → ℂ)),
      Dense (W₂ : Set H₂) ∧ (∀ g (y : W₂), act₂ g y.1 ∈ W₂) ∧ Function.Injective ι₂ ∧
      (∀ (y : W₂) h g (hy' : act₂ h y.1 ∈ W₂), ι₂ ⟨act₂ h y.1, hy'⟩ g = ι₂ y (g * h)) ∧
      ∀ y : W₂, ∃ x : W, ι₂ y = ι x := by
  let W₂ : Submodule ℂ H₂ := W.map U.toLinearEquiv.toLinearMap
  have hmem₂ : ∀ y : W₂, U.symm y.1 ∈ W := fun y ↦ by
    rcases y.2 with ⟨x, hx, hxy⟩; change U x = y.1 at hxy; rwa [← hxy, symm_apply_apply]
  refine ⟨W₂,
    { toFun := fun y ↦ ι ⟨U.symm y.1, hmem₂ y⟩
      map_add' := fun y₁ y₂ ↦ by
        rw [show (⟨U.symm (y₁ + y₂).1, hmem₂ (y₁ + y₂)⟩ : W) =
            ⟨U.symm y₁.1, hmem₂ y₁⟩ + ⟨U.symm y₂.1, hmem₂ y₂⟩ from
          Subtype.ext (map_add U.symm y₁.1 y₂.1), map_add]
      map_smul' := fun c y ↦ by
        rw [show (⟨U.symm (c • y).1, hmem₂ (c • y)⟩ : W) = c • ⟨U.symm y.1, hmem₂ y⟩
          from Subtype.ext (map_smul U.symm c y.1), map_smul]; rfl },
    by rw [show (W₂ : Set H₂) = U '' (W : Set H₁) by ext y; simp [W₂]]
       exact U.surjective.denseRange.dense_image U.continuous hdense,
    fun g y ↦ ⟨act₁ g (U.symm y.1), hinv g ⟨U.symm y.1, hmem₂ y⟩, by
      change U (act₁ g (U.symm y.1)) = _; rw [hU, apply_symm_apply]⟩,
    fun _ _ hy ↦ Subtype.ext (U.symm.injective (congrArg Subtype.val (hinj hy))),
    fun y h g hy' ↦ by
      have hsymm : U.symm (act₂ h y.1) = act₁ h (U.symm y.1) := U.injective (by
        rw [apply_symm_apply, hU, apply_symm_apply])
      have hx' := hinv h ⟨U.symm y.1, hmem₂ y⟩
      change ι ⟨U.symm _, hmem₂ ⟨_, hy'⟩⟩ g = ι ⟨U.symm y.1, hmem₂ y⟩ (g * h)
      rw [show (⟨U.symm (act₂ h y.1), hmem₂ ⟨_, hy'⟩⟩ : W) = ⟨act₁ h (U.symm y.1), hx'⟩ from
        Subtype.ext hsymm]; exact hequiv ⟨U.symm y.1, hmem₂ y⟩ h g hx',
    fun y ↦ ⟨⟨U.symm y.1, hmem₂ y⟩, rfl⟩⟩
private lemma isRegularAlgebraicCuspidalOfWeight_of_unitaryEquiv [NumberField E] [IsCMField E]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] {a : (E →+* ℂ) → Fin n → ℤ}
    {π₁ : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H₁}
    {π₂ : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H₂}
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (hU : ∀ g x, U (π₁ g x) = π₂ g (U x))
    (hπ₁ : IsRegularAlgebraicCuspidalOfWeight a π₁) : IsRegularAlgebraicCuspidalOfWeight a π₂ := by
  rw [isRegularAlgebraicCuspidalOfWeight_iff] at hπ₁ ⊢; refine ⟨hπ₁.1, fun w ↦ ?_⟩
  let ew := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
  obtain ⟨Ww, jw, hdense, hinv, hinj, hequiv, hcb⟩ := hπ₁.2 w
  obtain ⟨Ww₂, jw₂, hd₂, hi₂, hj₂, he₂, hrange⟩ := denseFunctionEmbed_transport U
    (fun g x ↦ π₁ (glOfCompletion E n w (Matrix.GeneralLinearGroup.map ew.symm.toRingHom g)) x)
    (fun g y ↦ π₂ (glOfCompletion E n w (Matrix.GeneralLinearGroup.map ew.symm.toRingHom g)) y)
    (fun _ x ↦ hU _ x) hdense hinv hinj hequiv
  exact ⟨Ww₂, jw₂, hd₂, hi₂, hj₂, he₂, fun y ↦ by obtain ⟨x, hx⟩ := hrange y; rw [hx]; exact hcb x⟩
/-- Unitary intertwining invariance of `IsRegularAlgebraicCuspidalOfWeight`. -/
theorem isRegularAlgebraicCuspidalOfWeight_iff_of_unitaryEquiv [NumberField E] [IsCMField E]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] {a : (E →+* ℂ) → Fin n → ℤ}
    {π₁ : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H₁}
    {π₂ : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H₂}
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (hU : ∀ g x, U (π₁ g x) = π₂ g (U x)) :
    IsRegularAlgebraicCuspidalOfWeight a π₁ ↔ IsRegularAlgebraicCuspidalOfWeight a π₂ :=
  ⟨isRegularAlgebraicCuspidalOfWeight_of_unitaryEquiv U hU,
    isRegularAlgebraicCuspidalOfWeight_of_unitaryEquiv U.symm fun g y ↦ U.injective (by
      rw [apply_symm_apply, hU, apply_symm_apply])⟩

end RegularWeightAndBorel

section ConjPrimeProperties

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- CM complex conjugation as an involutive permutation of $\mathrm{Spec}_1(\mathcal{O}_E)$. -/
def conjPrimePerm : Equiv.Perm (HeightOneSpectrum (𝓞 E)) where
  toFun := conjPrime E; invFun := conjPrime E
  left_inv := conjPrime_conjPrime E
  right_inv := conjPrime_conjPrime E
@[simp]
theorem conjPrimePerm_apply (w : HeightOneSpectrum (𝓞 E)) :
    conjPrimePerm E w = conjPrime E w := by rfl
@[simp]
theorem conjPrimePerm_sq : conjPrimePerm E * conjPrimePerm E = 1 :=
  Equiv.ext fun w ↦ conjPrime_conjPrime E w
/-- CM complex conjugation preserves the absolute ideal norm $N(\bar{w}) = N(w)$. -/
theorem conjPrime_absNorm_eq (w : HeightOneSpectrum (𝓞 E)) :
    (conjPrime E w).asIdeal.absNorm = w.asIdeal.absNorm := by
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  let σ : 𝓞 E ≃+* 𝓞 E := (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
  have hσ : ∀ x : 𝓞 E, σ (σ x) = x := fun x ↦ by
    ext; exact IsCMField.complexConj_apply_apply E (x : E)
  refine Nat.card_congr
    { toFun := Ideal.Quotient.lift (conjPrime E w).asIdeal
        ((Ideal.Quotient.mk w.asIdeal).comp σ.toRingHom) (fun x hx ↦
          Ideal.Quotient.eq_zero_iff_mem.mpr
            ((mem_asIdeal_conjPrime_iff E w x).mp hx))
      invFun := Ideal.Quotient.lift w.asIdeal
        ((Ideal.Quotient.mk (conjPrime E w).asIdeal).comp σ.toRingHom)
        (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (by
          rw [mem_asIdeal_conjPrime_iff]; change σ (σ x) ∈ _; rwa [hσ]))
      left_inv := fun q ↦ Quotient.inductionOn' q fun x ↦ by
        change Ideal.Quotient.mk _ (σ (σ x)) = Ideal.Quotient.mk _ x; rw [hσ]
      right_inv := fun q ↦ Quotient.inductionOn' q fun x ↦ by
        change Ideal.Quotient.mk _ (σ (σ x)) = Ideal.Quotient.mk _ x; rw [hσ] }
/-- CM conjugation preserves lying over every height-one prime $v$ of $\mathcal{O}_{E^+}$. -/
theorem conjPrime_liesOver_iff (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (w : HeightOneSpectrum (𝓞 E)) :
    (conjPrime E w).asIdeal.LiesOver v.asIdeal ↔ w.asIdeal.LiesOver v.asIdeal := by
  rw [Ideal.liesOver_iff, Ideal.liesOver_iff,
    show Ideal.under (𝓞 (maximalRealSubfield E)) (conjPrime E w).asIdeal =
      Ideal.under (𝓞 (maximalRealSubfield E)) w.asIdeal by
    ext x; rw [Ideal.mem_under, Ideal.mem_under, mem_asIdeal_conjPrime_iff,
      AlgEquiv.commutes (IsCMField.ringOfIntegersComplexConj E) x]]

end ConjPrimeProperties

/-! ### 4. Definite Unitary Automorphic Invariance, Uniqueness, and Rank-One Base Change -/

section DefiniteRepInvarianceAndRankOne

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- Rational embedding $\mathrm{U}(J)(E) \to \mathrm{U}(J)(E \otimes_{E^+} \mathbb{A}_{E^+})$. -/
def adelicRatToAdelicU {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    U J →*
      adelicUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :=
  adelicUnitaryMap E J J (includeLeft : E →ₐ[maximalRealSubfield E]
    TensorProduct (maximalRealSubfield E) E
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))).toRingHom (fun _ ↦ rfl) rfl

/-- Exposed definite unitary automorphic representation predicate on `adelicUnitaryGroup`. -/
@[expose]
def AdelicDefiniteUnitaryRep {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (a : (E →+* ℂ) → Fin n → ℤ)
    (S₀ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : ContRepresentation ℂ
      (adelicUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) H)
    (α_split : ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (w : HeightOneSpectrum (𝓞 E)),
      w.asIdeal.LiesOver v.asIdeal → w ≠ conjPrime E w → v ∉ S₀ → Fin n → ℂˣ) :
    Prop :=
  let A_pos := AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
  let _ : TopologicalSpace (TensorProduct (maximalRealSubfield E) E A_pos) :=
    @moduleTopology A_pos _ (TensorProduct (maximalRealSubfield E) E A_pos) _
      (includeRight : A_pos →ₐ[maximalRealSubfield E] _).toRingHom.toModule.toSMul
  IsTotallyDefiniteHermitianMatrix J ∧ IsRegularCAlgebraicWeight a ∧
  (∀ g, π g ∈ unitary (H →L[ℂ] H)) ∧ (∀ x : H, Continuous (fun g ↦ π g x)) ∧
  TopologicalGroup.IsTopologicallyIrreducible π ∧
  (∃ (W : Submodule ℂ H) (ι : W →ₗ[ℂ] (adelicUnitaryGroup E J A_pos → ℂ)), Dense (W : Set H) ∧
    (∀ g (w : W), π g w.1 ∈ W) ∧ Function.Injective ι ∧
    (∀ (w : W) h g (hw' : π h w.1 ∈ W), ι ⟨π h w.1, hw'⟩ g = ι w (g * h)) ∧
    ∀ w : W, Continuous (ι w) ∧ ∀ (γ : U J) g, ι w (adelicRatToAdelicU J γ * g) = ι w g) ∧
  (∀ (τ : E →+* ℂ) (v_inf : InfinitePlace (maximalRealSubfield E))
      (ψ_inf : ℂ →+* TensorProduct (maximalRealSubfield E) E v_inf.Completion)
      (hψ_inf : ∀ z : ℂ, ψ_inf (star z) = (adelicCMStarRing E v_inf.Completion).star (ψ_inf z))
      (hJ_eq : (J.map τ).map ψ_inf = J.map (includeLeft : E →ₐ[maximalRealSubfield E] _).toRingHom)
      (C_τ : GL (Fin n) ℂ) (hC_τ : C_τ.val * J.map τ * C_τ.valᴴ = 1),
      ∃ (d : ℕ) (ρ_alg : GL (Fin n) ℂ →* GL (Fin d) ℂ) (j_alg : (Fin d → ℂ) →ₗ[ℂ] H)
        (v_hw : Fin d → ℂ), (∀ p q : Fin d, DifferentiableOn ℂ (fun M : Matrix (Fin n) (Fin n) ℂ ↦
          @dite _ (IsUnit M.det) (Classical.propDecidable _) (fun hM ↦
            (ρ_alg (let _ : Invertible M.det := invertibleOfNonzero hM.ne_zero
              Matrix.unitOfDetInvertible M)).val p q) (fun _ ↦ 0))
          {M : Matrix (Fin n) (Fin n) ℂ | IsUnit M.det}) ∧
        Function.Injective j_alg ∧ v_hw ≠ 0 ∧ (∀ b : blockParabolicSubgroup ⟨n, id⟩ ℂ,
          (ρ_alg b.1).val.mulVec v_hw =
            ((∏ k : Fin n, (b.1.val k k) ^ (-a τ (Fin.rev k)) : ℂ)) • v_hw) ∧
        ∀ (u : U (1 : Matrix (Fin n) (Fin n) ℂ)) (x : Fin d → ℂ),
          let uJ : U (J.map τ) :=
            (unitaryCongruenceEquiv (J.map τ) C_τ).symm ⟨u.1, by rw [hC_τ]; exact u.2⟩
          j_alg ((ρ_alg u.1).val.mulVec x) = π (uOfCompPlace E J v_inf
            (adelicUnitaryMap E (J.map τ) J ψ_inf hψ_inf hJ_eq uJ)) (j_alg x)) ∧
  ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (w : HeightOneSpectrum (𝓞 E))
    (hw : w.asIdeal.LiesOver v.asIdeal) (hsplit : w ≠ conjPrime E w) (hv : v ∉ S₀)
    (J_w : GL (Fin n) (w.adicCompletion E)) (ψ_split : SwapProd (w.adicCompletion E) →+*
      TensorProduct (maximalRealSubfield E) E (v.adicCompletion (maximalRealSubfield E)))
    (hψ_split : ∀ z, ψ_split (star z) =
      (adelicCMStarRing E (v.adicCompletion (maximalRealSubfield E))).star (ψ_split z))
    (hJ_split : (SwapProd.pairMatrix J_w.val J_w.valᵀ).map ψ_split =
      J.map (includeLeft : E →ₐ[maximalRealSubfield E] _).toRingHom),
    let locHom := (uOfAdicPlace E J v).comp ((adelicUnitaryMap E
      (SwapProd.pairMatrix J_w.val J_w.valᵀ) J ψ_split hψ_split hJ_split).comp
        (splitHermSwapProdEquiv J_w).symm.toMonoidHom)
    ∃ (x₀ : H) (hinv : ∀ k ∈ localHyperspecialSubgroup E n w, π (locHom k) x₀ = x₀), x₀ ≠ 0 ∧
      ∀ (ϖ : (w.adicCompletion E)ˣ), TauCeti.IsUniformizer (w.adicCompletion E) ϖ →
        ∀ k : Fin n, ∃ hfin : Finite (localHyperspecialSubgroup E n w ⧸
            sphericalDoubleCosetStab E n w ϖ (k.1 + 1)),
          (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
            (sphericalCosetTerm π locHom x₀ hinv ϖ (k.1 + 1)) = (((Ideal.absNorm w.asIdeal : ℂ) ^
              ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
              MvPolynomial.aeval (fun j : Fin n ↦ (α_split v w hw hsplit hv j : ℂ))
                (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x₀

/-- Topological irreducibility is invariant under isometric intertwining equivalence. -/
theorem isTopologicallyIrreducible_of_unitaryEquiv {G : Type*} [Monoid G] {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂} (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (hU : ∀ g x, U (π₁ g x) = π₂ g (U x)) (hirr : TopologicalGroup.IsTopologicallyIrreducible π₁) :
    TopologicalGroup.IsTopologicallyIrreducible π₂ := by
  let _ : Nontrivial H₁ := hirr.nontrivial
  refine ⟨U.injective.nontrivial, fun W hWclosed hWinv ↦ ?_⟩
  let W₁ : Submodule ℂ H₁ := W.comap U.toLinearEquiv.toLinearMap
  rcases hirr.eq_bot_or_eq_top W₁ (hWclosed.preimage U.continuous) (fun g x hx ↦ by
    change U (π₁ g x) ∈ W; rw [hU]; exact hWinv g (U x) hx) with hbot | htop
  · left; rw [Submodule.eq_bot_iff]; intro y hy
    have hmem : U.symm y ∈ W₁ := by change U (U.symm y) ∈ W; rwa [apply_symm_apply]
    rw [hbot, Submodule.mem_bot] at hmem; exact U.symm.map_eq_zero_iff.mp hmem
  · right; rw [eq_top_iff]; intro y _
    have hmem : U.symm y ∈ W₁ := by rw [htop]; trivial
    change U (U.symm y) ∈ W at hmem; rwa [apply_symm_apply] at hmem

section RepInvariance

variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {a : (E →+* ℂ) → Fin n → ℤ}
  {S₀ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))}

private lemma adelicDefiniteUnitaryRep_of_unitaryEquiv
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : ContRepresentation ℂ
      (adelicUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) H₁}
    {π₂ : ContRepresentation ℂ
      (adelicUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) H₂}
    {α_split : ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (w : HeightOneSpectrum (𝓞 E)),
      w.asIdeal.LiesOver v.asIdeal → w ≠ conjPrime E w → v ∉ S₀ → Fin n → ℂˣ}
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (hU : ∀ g x, U (π₁ g x) = π₂ g (U x))
    (hπ₁ : AdelicDefiniteUnitaryRep J a S₀ π₁ α_split) :
    AdelicDefiniteUnitaryRep J a S₀ π₂ α_split := by
  let A_pos := AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
  let _ : TopologicalSpace (TensorProduct (maximalRealSubfield E) E A_pos) :=
    @moduleTopology A_pos _ (TensorProduct (maximalRealSubfield E) E A_pos) _
      (includeRight : A_pos →ₐ[maximalRealSubfield E] _).toRingHom.toModule.toSMul
  rcases hπ₁ with ⟨hJ, ha, hunit, hcont, hirr, hauto, harch, hsplit⟩
  refine ⟨hJ, ha, ?_, ?_, isTopologicallyIrreducible_of_unitaryEquiv U hU hirr, ?_, ?_, ?_⟩
  · rw [← ContRepresentation.isUnitary_iff_mem_unitary, ContRepresentation.isUnitary_iff_norm_map]
    have hn₁ := (ContRepresentation.isUnitary_iff_norm_map π₁).mp
      ((ContRepresentation.isUnitary_iff_mem_unitary π₁).mpr hunit)
    intro g y; rw [show π₂ g y = U (π₁ g (U.symm y)) by rw [hU, apply_symm_apply],
      U.norm_map, hn₁ g (U.symm y), U.symm.norm_map]
  · intro y; rw [show (fun g ↦ π₂ g y) = fun g ↦ U (π₁ g (U.symm y)) from
      funext fun g ↦ by rw [hU, apply_symm_apply]]; exact U.continuous.comp (hcont (U.symm y))
  · rcases hauto with ⟨W, ι, hdense, hinv, hinj, hequiv, hcr⟩
    obtain ⟨W₂, ι₂, hd₂, hi₂, hj₂, he₂, hrange⟩ := denseFunctionEmbed_transport U
      (fun g x ↦ π₁ g x) (fun g y ↦ π₂ g y) hU hdense hinv hinj hequiv
    exact ⟨W₂, ι₂, hd₂, hi₂, hj₂, he₂, fun y ↦ by obtain ⟨x, hx⟩ := hrange y; rw [hx]; exact hcr x⟩
  · intro τ v_inf ψ_inf hψ_inf hJ_eq C_τ hC_τ
    obtain ⟨d, ρ, j, v, hd, hj, hv, hb, heq⟩ := harch τ v_inf ψ_inf hψ_inf hJ_eq C_τ hC_τ
    refine ⟨d, ρ, U.toLinearEquiv.toLinearMap.comp j, v, hd, U.injective.comp hj, hv, hb,
      fun u x ↦ by change U (j ((ρ u.1).val.mulVec x)) = π₂ _ (U (j x)); rw [heq u x, hU]⟩
  · intro v w hw hsp hv J_w ψ_sp hψ_sp hJ_sp
    obtain ⟨x₀, hinv₀, hx₀, heig⟩ := hsplit v w hw hsp hv J_w ψ_sp hψ_sp hJ_sp
    let locHom := (uOfAdicPlace E J v).comp ((adelicUnitaryMap E
      (SwapProd.pairMatrix J_w.val J_w.valᵀ) J ψ_sp hψ_sp hJ_sp).comp
        (splitHermSwapProdEquiv J_w).symm.toMonoidHom)
    have hinv₂ : ∀ k ∈ localHyperspecialSubgroup E n w, π₂ (locHom k) (U x₀) = U x₀ :=
      fun k hk ↦ by rw [← hU, hinv₀ k hk]
    refine ⟨U x₀, hinv₂, fun h0 ↦ hx₀ (U.map_eq_zero_iff.mp h0), fun ϖ hϖ k ↦ ?_⟩
    obtain ⟨hfin, hsum⟩ := heig ϖ hϖ k
    refine ⟨hfin, ?_⟩
    have hterm : ∀ q, sphericalCosetTerm π₂ locHom (U x₀) hinv₂ ϖ (k.1 + 1) q =
        U (sphericalCosetTerm π₁ locHom x₀ hinv₀ ϖ (k.1 + 1) q) := fun q ↦ by
      obtain ⟨u, rfl⟩ := Quotient.exists_rep q
      rw [sphericalCosetTerm_mk, sphericalCosetTerm_mk, hU]
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, ← map_sum U, hsum, map_smul]

/-- Unitary intertwining invariance of `AdelicDefiniteUnitaryRep`. -/
theorem adelicDefiniteUnitaryRep_iff_of_unitaryEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : ContRepresentation ℂ
      (adelicUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) H₁}
    {π₂ : ContRepresentation ℂ
      (adelicUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) H₂}
    {α_split : ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (w : HeightOneSpectrum (𝓞 E)),
      w.asIdeal.LiesOver v.asIdeal → w ≠ conjPrime E w → v ∉ S₀ → Fin n → ℂˣ}
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (hU : ∀ g x, U (π₁ g x) = π₂ g (U x)) :
    AdelicDefiniteUnitaryRep J a S₀ π₁ α_split ↔ AdelicDefiniteUnitaryRep J a S₀ π₂ α_split :=
  ⟨adelicDefiniteUnitaryRep_of_unitaryEquiv U hU, adelicDefiniteUnitaryRep_of_unitaryEquiv U.symm
    fun g y ↦ U.injective (by rw [apply_symm_apply, hU, apply_symm_apply])⟩

/-- Enlarging $S_0 \subseteq S_1$ preserves `AdelicDefiniteUnitaryRep`. -/
theorem adelicDefiniteUnitaryRep_mono_ramified
    {S₁ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))} (hS : S₀ ⊆ S₁)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ
      (adelicUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) H}
    {α_split : ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (w : HeightOneSpectrum (𝓞 E)),
      w.asIdeal.LiesOver v.asIdeal → w ≠ conjPrime E w → v ∉ S₀ → Fin n → ℂˣ}
    (hπ : AdelicDefiniteUnitaryRep J a S₀ π α_split) :
    AdelicDefiniteUnitaryRep J a S₁ π
      (fun v w hw hsplit hv ↦ α_split v w hw hsplit fun h0 ↦ hv (hS h0)) :=
  ⟨hπ.1, hπ.2.1, hπ.2.2.1, hπ.2.2.2.1, hπ.2.2.2.2.1, hπ.2.2.2.2.2.1, hπ.2.2.2.2.2.2.1,
    fun v w hw hsplit hv ↦ hπ.2.2.2.2.2.2.2 v w hw hsplit (fun h0 ↦ hv (hS h0))⟩
end RepInvariance

/-- A nonzero spherical Hecke eigenvector uniquely determines `unramifiedSatakeInvPoly`. -/
theorem splitSatakeInvPoly_unique_of_common_eigenvec {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) (w : HeightOneSpectrum (𝓞 F))
    (locHom : GL (Fin n) (w.adicCompletion F) →* G) {x₀ : H} (hx₀ : x₀ ≠ 0)
    (hinv : ∀ k ∈ localHyperspecialSubgroup F n w, π (locHom k) x₀ = x₀) {α₁ α₂ : Fin n → ℂˣ}
    (h₁ : ∀ (ϖ : (w.adicCompletion F)ˣ), TauCeti.IsUniformizer (w.adicCompletion F) ϖ →
      ∀ k : Fin n, ∃ hfin : Finite (localHyperspecialSubgroup F n w ⧸
          sphericalDoubleCosetStab F n w ϖ (k.1 + 1)),
        (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
          (sphericalCosetTerm π locHom x₀ hinv ϖ (k.1 + 1)) = (((Ideal.absNorm w.asIdeal : ℂ) ^
            ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
            MvPolynomial.aeval (fun j : Fin n ↦ (α₁ j : ℂ))
              (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x₀)
    (h₂ : ∀ (ϖ : (w.adicCompletion F)ˣ), TauCeti.IsUniformizer (w.adicCompletion F) ϖ →
      ∀ k : Fin n, ∃ hfin : Finite (localHyperspecialSubgroup F n w ⧸
          sphericalDoubleCosetStab F n w ϖ (k.1 + 1)),
        (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
          (sphericalCosetTerm π locHom x₀ hinv ϖ (k.1 + 1)) = (((Ideal.absNorm w.asIdeal : ℂ) ^
            ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
            MvPolynomial.aeval (fun j : Fin n ↦ (α₂ j : ℂ))
              (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x₀) :
    unramifiedSatakeInvPoly (fun j ↦ (α₁ j : ℂ)) =
      unramifiedSatakeInvPoly (fun j ↦ (α₂ j : ℂ)) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (w.adicCompletion F)
  ext m; rw [coeff_unramifiedSatakeInvPoly, coeff_unramifiedSatakeInvPoly]
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  by_cases hmn : m ≤ n
  · let k : Fin n := ⟨m - 1, by omega⟩; have hk : k.1 + 1 = m := by dsimp only [k]; omega
    obtain ⟨hf₁, hs₁⟩ := h₁ ϖ hϖ k; obtain ⟨hf₂, hs₂⟩ := h₂ ϖ hϖ k
    rw [← Subsingleton.elim (@Fintype.ofFinite _ hf₁) (@Fintype.ofFinite _ hf₂), hs₁] at hs₂
    let qpow : ℂ := (Ideal.absNorm w.asIdeal : ℂ) ^
      ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)
    let c₁ : ℂ := qpow * MvPolynomial.aeval (fun j : Fin n ↦ (α₁ j : ℂ))
      (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))
    let c₂ : ℂ := qpow * MvPolynomial.aeval (fun j : Fin n ↦ (α₂ j : ℂ))
      (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))
    have hsc : c₁ = c₂ := sub_eq_zero.mp ((smul_eq_zero.mp
      (show (c₁ - c₂) • x₀ = 0 by rw [sub_smul, hs₂, sub_self])).resolve_right hx₀)
    have hq0 : qpow ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl w.natCast_absNorm_ne_zero)
    rw [← hk, mul_left_cancel₀ hq0 hsc]
  · have hemp : Finset.powersetCard m (Finset.univ : Finset (Fin n)) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simp; omega)
    simp [MvPolynomial.esymm, hemp]

/-- A nonzero Borel eigenvector uniquely determines its integer weight tuple $\mu$. -/
theorem archimedeanHighestWeight_unique {n d : ℕ}
    (ρ_alg : GL (Fin n) ℂ →* GL (Fin d) ℂ) {v_hw : Fin d → ℂ} (hv : v_hw ≠ 0) {μ₁ μ₂ : Fin n → ℤ}
    (h₁ : ∀ b : blockParabolicSubgroup ⟨n, id⟩ ℂ,
      (ρ_alg b.1).val.mulVec v_hw = (∏ k : Fin n, (b.1.val k k) ^ (μ₁ k)) • v_hw)
    (h₂ : ∀ b : blockParabolicSubgroup ⟨n, id⟩ ℂ,
      (ρ_alg b.1).val.mulVec v_hw = (∏ k : Fin n, (b.1.val k k) ^ (μ₂ k)) • v_hw) :
    μ₁ = μ₂ := by
  funext j
  let u2 : ℂˣ := Units.mk0 (2 : ℂ) two_ne_zero
  let b := diagMatrixToBorel (Function.update (fun _ : Fin n ↦ (1 : ℂˣ)) j u2)
  let c₁ : ℂ := ∏ k : Fin n, (b.1.val k k) ^ (μ₁ k)
  let c₂ : ℂ := ∏ k : Fin n, (b.1.val k k) ^ (μ₂ k)
  have hsc : c₁ = c₂ := sub_eq_zero.mp ((smul_eq_zero.mp
    (show (c₁ - c₂) • v_hw = 0 by rw [sub_smul, (h₁ b).symm.trans (h₂ b), sub_self])).resolve_right
      hv)
  have heval : ∀ μ : Fin n → ℤ, (∏ k : Fin n, (b.1.val k k) ^ (μ k)) = (2 : ℂ) ^ (μ j) := fun _ ↦
    Finset.prod_eq_single j (fun _ _ hkj ↦ by simp [b, Function.update_of_ne hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj) |>.trans (by simp [b, u2])
  change (∏ k : Fin n, (b.1.val k k) ^ (μ₁ k)) = ∏ k : Fin n, (b.1.val k k) ^ (μ₂ k) at hsc
  rw [heval μ₁, heval μ₂] at hsc
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    (by simpa [norm_zpow] using congrArg (fun z : ℂ ↦ ‖z‖) hsc)

omit [NumberField E] [IsCMField E] in
/-- Uniqueness of $a_\tau$ from the highest-weight Borel action $k \mapsto -a_\tau(n - 1 - k)$. -/
theorem archimedeanWeight_unique_of_borelHighestWeight {n d : ℕ}
    (ρ_alg : GL (Fin n) ℂ →* GL (Fin d) ℂ) {v_hw : Fin d → ℂ} (hv : v_hw ≠ 0)
    {a₁ a₂ : (E →+* ℂ) → Fin n → ℤ} (τ : E →+* ℂ)
    (h₁ : ∀ b : blockParabolicSubgroup ⟨n, id⟩ ℂ,
      (ρ_alg b.1).val.mulVec v_hw = (∏ k : Fin n, (b.1.val k k) ^ (-a₁ τ (Fin.rev k))) • v_hw)
    (h₂ : ∀ b : blockParabolicSubgroup ⟨n, id⟩ ℂ,
      (ρ_alg b.1).val.mulVec v_hw = (∏ k : Fin n, (b.1.val k k) ^ (-a₂ τ (Fin.rev k))) • v_hw) :
    a₁ τ = a₂ τ := by
  have hμ := archimedeanHighestWeight_unique ρ_alg hv h₁ h₂
  funext k; have hk := congrFun hμ (Fin.rev k); rw [Fin.rev_rev] at hk; exact neg_inj.mp hk

end DefiniteRepInvarianceAndRankOne

/-- Rank-one trivial-representation base change for `isDefiniteUnitaryAutomorphicRep_one E`
under standard Lean axioms. -/
theorem exists_isobaricBaseChange_rankOne_trivial
    (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    IsDefiniteUnitaryAutomorphicRep (1 : Matrix (Fin 1) (Fin 1) E) (fun _ _ ↦ (0 : ℤ)) ∅
      (ContRepresentation.ofMonoidHom 1 : ContRepresentation ℂ
        (cmUnitaryGroup E (1 : Matrix (Fin 1) (Fin 1) E)
          (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) ℂ)
      (fun _ _ _ _ _ _ ↦ (1 : ℂˣ)) ∧
    ∃ (r : ℕ) (m : Fin r → ℕ) (H : Fin r → Type)
      (hNorm : ∀ i, NormedAddCommGroup (H i)) (hInner : ∀ i, InnerProductSpace ℂ (H i))
      (hComp : ∀ i, CompleteSpace (H i)) (ω : Fin r → HeckeCharacter E)
      (πE : ∀ i, let _ := hNorm i; let _ := hInner i
        ContRepresentation ℂ (GL (Fin (m i)) (AdeleRing (𝓞 E) E)) (H i))
      (σ : Fin r → ℝ) (S_E : Finset (HeightOneSpectrum (𝓞 E)))
      (α_E : ∀ i, HeightOneSpectrum (𝓞 E) → Fin (m i) → ℂˣ) (τ_perm : Equiv.Perm (Fin r)),
      (∑ i : Fin r, m i) = 1 ∧
      (∀ i : Fin r, let _ := hNorm i; let _ := hInner i; let _ := hComp i
        IsUnitaryCuspidalAutomorphicRep (ω i) (πE i) ∧
        ∀ w ∉ S_E, HasUnramifiedSatakeParameter (πE i) w (α_E i w)) ∧
      (∀ i : Fin r, m (τ_perm i) = m i ∧ σ (τ_perm i) = -σ i ∧
        ∀ w ∉ S_E, conjPrime E w ∉ S_E →
          unramifiedSatakeInvPoly (fun k ↦ (α_E (τ_perm i) (conjPrime E w) k : ℂ)) =
            unramifiedSatakeInvPoly (fun k ↦ (((α_E i w k)⁻¹ : ℂˣ) : ℂ))) ∧
      (∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (w : HeightOneSpectrum (𝓞 E))
        (_ : w.asIdeal.LiesOver v.asIdeal) (_ : w ≠ conjPrime E w)
        (_ : v ∉ (∅ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E))))), w ∉ S_E →
          (∏ i : Fin r, unramifiedSatakeInvPoly (fun k ↦
            ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ))) * (α_E i w k : ℂ))) =
            unramifiedSatakeInvPoly (fun _ : Fin 1 ↦ ((1 : ℂˣ) : ℂ))) ∧
      (∀ hr1 : r = 1, let i₀ : Fin r := hr1 ▸ (0 : Fin 1); let _ := hNorm i₀; let _ := hInner i₀
        σ i₀ = 0 ∧ ∃ _ : m i₀ = 1,
          IsRegularAlgebraicCuspidalOfWeight (fun _ _ ↦ (0 : ℤ)) (πE i₀)) := by
  refine ⟨isDefiniteUnitaryAutomorphicRep_one E,
    1, fun _ ↦ 1, fun _ ↦ ℂ, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ (1 : HeckeCharacter E), fun _ ↦ heckeGL1Rep (1 : HeckeCharacter E),
    fun _ ↦ 0, ∅, fun _ _ _ ↦ (1 : ℂˣ), 1, by simp, ?_, fun _ ↦ ⟨rfl, by simp, fun _ _ _ ↦ by simp⟩,
    fun _ _ _ _ _ _ ↦ by simp, ?_⟩
  · intro i
    refine ⟨isUnitaryCuspidalAutomorphicRep_heckeGL1Rep HeckeCharacter.shift_one, fun w _ ↦ ?_⟩
    rw [hasUnramifiedSatakeParameter_iff]
    refine ⟨1, fun k _ ↦ by rw [heckeGL1Rep_apply]; simp, one_ne_zero, fun ϖ _ k ↦ ?_⟩
    fin_cases k
    have hsub : Subsingleton (localHyperspecialSubgroup E 1 w ⧸
        sphericalDoubleCosetStab E 1 w ϖ 1) := ⟨fun q₁ q₂ ↦ by
      obtain ⟨u₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨u₂, rfl⟩ := Quotient.exists_rep q₂
      refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
      rw [mem_sphericalDoubleCosetStab_iff]
      have hmul : ∀ a b : GL (Fin 1) (w.adicCompletion E), a * b = b * a := fun a b ↦
        Units.ext <| Matrix.ext fun r s ↦ by
          rw [Subsingleton.elim r 0, Subsingleton.elim s 0]; simp [Matrix.mul_apply, mul_comm]
      rw [hmul _ (u₁⁻¹ * u₂).1, mul_assoc, inv_mul_cancel, mul_one]; exact (u₁⁻¹ * u₂).2⟩
    let q₀ : localHyperspecialSubgroup E 1 w ⧸ sphericalDoubleCosetStab E 1 w ϖ 1 :=
      Quotient.mk (QuotientGroup.leftRel (sphericalDoubleCosetStab E 1 w ϖ 1)) 1
    refine ⟨Finite.of_subsingleton, ?_⟩
    rw [show @Finset.univ _ (@Fintype.ofFinite _ Finite.of_subsingleton) = {q₀} by
      ext q; simp [Subsingleton.elim q q₀], Finset.sum_singleton]
    dsimp only [q₀]; rw [sphericalCosetTerm_mk, heckeGL1Rep_apply]
    rw [show ((((0 + 1 : ℕ) : ℝ) * ((1 - (0 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ) = 0 by norm_num,
      Complex.cpow_zero, one_mul, Units.val_one, show MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℂ))
        (MvPolynomial.esymm (Fin 1) ℂ 1) = 1 by simp [MvPolynomial.esymm], one_smul]; simp
  · intro _; refine ⟨rfl, rfl, (isRegularAlgebraicCuspidalOfWeight_iff _ _).mpr
      ⟨regularWeight_zero, fun w ↦ ⟨⊤,
        { toFun := fun c _ ↦ c.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
        dense_univ, fun _ _ ↦ trivial, fun _ _ h ↦ Subtype.ext (congrFun h 1),
        fun x _ _ _ ↦ by
          change heckeGL1Rep (1 : HeckeCharacter E) _ x.1 = x.1; rw [heckeGL1Rep_apply]; simp,
        fun x ↦ ⟨continuous_const, fun b _ ↦ by
          change x.1 = (borelWeightChar (fun _ _ ↦ (0 : ℤ)) w.embedding b : ℂ) * x.1
          rw [borelWeightChar_one_zero, Units.val_one, one_mul]⟩⟩⟩⟩

/-! ### 5. Non-Vacuity and Sharpness Constructions -/

section NonVacuityAndSharpness

/-- Rank-2 non-vacuity: there exists a totally definite Hermitian matrix with $\det = 2 \ne 1$. -/
theorem exists_definiteHerm_nontrivial_two (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    ∃ J : Matrix (Fin 2) (Fin 2) E, IsTotallyDefiniteHermitianMatrix J ∧ J.det = 2 ∧ J.det ≠ 1 := by
  let d : Fin 2 → E := ![1, 2]
  refine ⟨Matrix.diagonal d, definiteHerm_diagonal (by omega)
    (fun i ↦ by fin_cases i <;> simp [d]) (fun τ i ↦ by
      fin_cases i; · simp [d]
      · change 0 < (τ 2).re; rw [map_ofNat]; norm_num),
    by rw [det_diagonal, Fin.prod_univ_two]; simp [d],
    by rw [det_diagonal, Fin.prod_univ_two]; simp [d]⟩
/-- Rank-2 non-vacuity: for $c > 0$, $a_\tau = (c, -c)$ defines a nonzero regular weight. -/
theorem exists_nontrivial_regularCAlgebraicWeight_two (E : Type*) [Field E] [NumberField E]
    (c : ℤ) (hc : 0 < c) :
    ∃ a : (E →+* ℂ) → Fin 2 → ℤ,
      (∀ τ : E →+* ℂ, a τ = ![c, -c]) ∧ IsRegularCAlgebraicWeight a ∧ a ≠ 0 := by
  let a : (E →+* ℂ) → Fin 2 → ℤ := fun _ ↦ ![c, -c]
  refine ⟨a, fun _ ↦ rfl, (isRegularCAlgebraicWeight_iff a).mpr
    ⟨fun _ i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢; linarith,
     fun _ k ↦ by fin_cases k <;> simp [a, Fin.rev]⟩, fun h0 ↦ ?_⟩
  have hval := congrFun (congrFun h0 (Classical.arbitrary (InfinitePlace E)).embedding) 0
  simp only [a, Matrix.cons_val_zero, Pi.zero_apply] at hval; omega
/-- Sharpness of reversal: some rank-2 regular $C$-algebraic weight $a$ has $-a$ non-regular. -/
theorem exists_regularCAlgebraicWeight_neg_not_regular (E : Type*) [Field E] [NumberField E] :
    ∃ a : (E →+* ℂ) → Fin 2 → ℤ,
      IsRegularCAlgebraicWeight a ∧ ¬ IsRegularCAlgebraicWeight (-a) := by
  let a : (E →+* ℂ) → Fin 2 → ℤ := fun _ ↦ ![1, -1]
  refine ⟨a, (isRegularCAlgebraicWeight_iff a).mpr
    ⟨fun _ i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢,
     fun _ k ↦ by fin_cases k <;> simp [a, Fin.rev]⟩, fun hneg ↦ ?_⟩
  let w₀ : InfinitePlace E := Classical.arbitrary (InfinitePlace E)
  have hle := ((isRegularCAlgebraicWeight_iff (-a)).mp hneg).1 w₀.embedding (Fin.zero_le 1)
  change -a w₀.embedding 1 ≤ -a w₀.embedding 0 at hle; simp [a] at hle
/-- Sharpness of strict positivity: a nonzero singular nonnegative diagonal Hermitian $J$ fails. -/
theorem exists_diagonal_hermitian_singular_not_definite
    (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    ∃ J : Matrix (Fin 2) (Fin 2) E,
      (∃ d : Fin 2 → E, J = Matrix.diagonal d ∧ (∀ i, star (d i) = d i) ∧
        ∀ (τ : E →+* ℂ) (i : Fin 2), 0 ≤ (τ (d i)).re) ∧
      J ≠ 0 ∧ J.det = 0 ∧ J.IsHermitian ∧ ¬ IsTotallyDefiniteHermitianMatrix J := by
  let d : Fin 2 → E := ![1, 0]; let J : Matrix (Fin 2) (Fin 2) E := Matrix.diagonal d
  refine ⟨J, ⟨d, rfl, fun i ↦ by fin_cases i <;> simp [d], fun τ i ↦ by fin_cases i <;> simp [d]⟩,
    fun h0 ↦ by have h := congrFun (congrFun h0 0) 0; simp [J, d] at h,
    by rw [det_diagonal, Fin.prod_univ_two]; simp [d],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [J, d, conjTranspose_apply],
    fun hdef ↦ ((isTotallyDefiniteHermitianMatrix_iff J).mp hdef).2.2.1.ne_zero
      (by rw [det_diagonal, Fin.prod_univ_two]; simp [d])⟩
/-- Sharpness of $v_1 \ne v_2$: at rank $2$, `uOfAdicPlace E 1 v` has non-abelian image. -/
theorem exists_same_place_noncommuting_uOfAdicPlace
    (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) :
    ∃ g₁ g₂ : adelicUnitaryGroup E (1 : Matrix (Fin 2) (Fin 2) E)
        (v.adicCompletion (maximalRealSubfield E)),
      uOfAdicPlace E (1 : Matrix (Fin 2) (Fin 2) E) v g₁ *
        uOfAdicPlace E (1 : Matrix (Fin 2) (Fin 2) E) v g₂ ≠
      uOfAdicPlace E (1 : Matrix (Fin 2) (Fin 2) E) v g₂ *
        uOfAdicPlace E (1 : Matrix (Fin 2) (Fin 2) E) v g₁ := by
  let A := v.adicCompletion (maximalRealSubfield E)
  let R := TensorProduct (maximalRealSubfield E) E A
  let _ := adelicCMStarRing E A
  let M₁ : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = j then 0 else 1
  let M₂ : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
  have h1 : M₁ * M₁ = 1 ∧ M₁ᴴ = M₁ :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, Matrix.mul_apply, Fin.sum_univ_two],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, conjTranspose_apply]⟩
  have h2 : M₂ * M₂ = 1 ∧ M₂ᴴ = M₂ :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [M₂, Matrix.mul_apply],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [M₂, conjTranspose_apply]⟩
  let mkU : ∀ M : Matrix (Fin 2) (Fin 2) R, M * M = 1 ∧ Mᴴ = M →
      adelicUnitaryGroup E (1 : Matrix (Fin 2) (Fin 2) E) A := fun M ⟨hs, hc⟩ ↦
    ⟨⟨M, M, hs, hs⟩, by
      rw [mem_adelicUnitaryGroup_iff, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
      change M * Mᴴ = 1; rw [hc, hs]⟩
  refine ⟨mkU M₁ h1, mkU M₂ h2, fun hcomm ↦ ?_⟩
  rw [← map_mul, ← map_mul] at hcomm
  have h01 := congrFun (congrFun (congrArg (fun u ↦ u.1.val)
    (uOfAdicPlace_injective E (1 : Matrix (Fin 2) (Fin 2) E) v hcomm)) 0) 1
  change (M₁ * M₂) 0 1 = (M₂ * M₁) 0 1 at h01
  simp only [M₁, M₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, ↓reduceIte,
    Fin.reduceEq, mul_zero, add_zero, zero_add, one_mul] at h01
  have h2eq : (1 : E) ⊗ₜ[maximalRealSubfield E] (1 : A) +
      (1 : E) ⊗ₜ[maximalRealSubfield E] (1 : A) = 0 := by
    rw [← Algebra.TensorProduct.one_def]
    exact (congrArg (· + (1 : R)) h01.symm).trans (neg_add_cancel 1)
  have htr := congrArg ((TensorProduct.lid (maximalRealSubfield E) A).toLinearMap.comp
    (TensorProduct.map (Algebra.trace (maximalRealSubfield E) E) LinearMap.id)) h2eq
  simp only [map_add, map_zero, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, Algebra.smul_def, mul_one] at htr
  rw [Algebra.trace_apply, map_one, LinearMap.trace_one, map_natCast, ← Nat.cast_add] at htr
  exact Nat.cast_ne_zero.mpr
    (by have := Module.finrank_pos (R := maximalRealSubfield E) (M := E); omega) htr

end NonVacuityAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
