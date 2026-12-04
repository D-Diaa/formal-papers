/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.MatrixTriple
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.IndexPairing.FredholmIndex
public import PaperLib.Analysis.OperatorAlgebraClassification.OrderedK0

import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Operator.Compact.Pi

/-!
# Matrix Amplification and $K_0$-Pairing Extension for Even Fredholm Modules

Extends the chiral Fredholm index pairing of any even Fredholm module `M : EvenFredholmModule A H`
from projections to matrix projections and the operator-algebraic $K_0$-group
`StarProjection.OrderedK0 A`:

1. **Rectangular block operators (`rectBlockOp`)**: `m → n` block-matrix continuous linear maps on
   `PiLp 2` Hilbert spaces with composition, adjoint, and compactness rules.
2. **Matrix amplification (`evenFredholmMatrixAmplify`)**: lifts `M : EvenFredholmModule A H` to
   an even Fredholm module over `Matrix (Fin r) (Fin r) A` on `PiLp 2 (fun _ : Fin r ↦ H)`.
3. **Stable-equivalence invariance (`indexPairing_evenFredholmMatrixAmplify_of_stablyEquiv`)**:
   if `Vᴴ * V = p` and `V * Vᴴ = q`, the partial isometry `T_V = rectBlockOp (M.rep ∘ V)`
   intertwines the compressed chiral Fredholm operators modulo a compact commutator error, forcing
   equal Fredholm indices.
4. **$K_0$-group homomorphism (`k0IndexPairingHom`)**: additivity on block direct sums descends to
   `StarProjection.ProjectionMonoid A →+ ℤ`, lifts to `StarProjection.OrderedK0 A →+ ℤ`, and
   composes with `Int.castAddHom ℂ` to yield an integer-valued homomorphism
   `StarProjection.OrderedK0 A →+ ℂ`.
-/

public section
noncomputable section

open ContinuousLinearMap PaperLib
open scoped Matrix ComplexStarModule lp InnerProductSpace

namespace TauCeti
namespace ConnesMoscovici

section RectangularBlockOps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Rectangular block-matrix continuous linear map from `PiLp 2 (Fin m ↦ H)` to
`PiLp 2 (Fin n ↦ H)`. -/
def rectBlockOp {m n : ℕ} (F : Fin n → Fin m → (H →L[ℂ] H)) :
    PiLp 2 (fun _ : Fin m ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i ↦
      ∑ j : Fin m, (F i j).comp (PiLp.proj 2 (fun _ : Fin m ↦ H) j)

@[simp] theorem rectBlockOp_apply {m n : ℕ} (F : Fin n → Fin m → (H →L[ℂ] H))
    (x : PiLp 2 (fun _ : Fin m ↦ H)) (i : Fin n) :
    rectBlockOp F x i = ∑ j : Fin m, F i j (x j) := by
  change (∑ j : Fin m, (F i j).comp (PiLp.proj 2 (fun _ : Fin m ↦ H) j)) x = _
  simp

theorem rectBlockOp_comp {m n r : ℕ} (F : Fin r → Fin n → (H →L[ℂ] H))
    (G : Fin n → Fin m → (H →L[ℂ] H)) :
    rectBlockOp F ∘L rectBlockOp G =
      rectBlockOp fun i j ↦ ∑ k : Fin n, F i k * G k j := by
  ext x i
  simp only [comp_apply, rectBlockOp_apply, sum_apply, mul_apply_eq_comp]
  trans ∑ k : Fin n, ∑ j : Fin m, F i k (G k j (x j))
  · exact Finset.sum_congr rfl fun k _ ↦ map_sum (F i k) _ _
  · exact Finset.sum_comm

theorem rectBlockOp_eq_matrixBlockOp {r : ℕ} (F : Fin r → Fin r → (H →L[ℂ] H)) :
    rectBlockOp F = matrixBlockOp F := by
  ext x i
  simp only [rectBlockOp_apply, matrixBlockOp_apply]

theorem rectBlockOp_comp_diag [CompleteSpace H] {m n : ℕ}
    (F : Fin n → Fin m → (H →L[ℂ] H)) (T : H →L[ℂ] H) :
    rectBlockOp F ∘L PiLp.diagStarAlgHom ℂ H (Fin m) T =
      rectBlockOp fun i j ↦ F i j * T := by
  ext x i
  simp [comp_apply, rectBlockOp_apply, mul_apply_eq_comp]

theorem diag_comp_rectBlockOp [CompleteSpace H] {m n : ℕ}
    (T : H →L[ℂ] H) (F : Fin n → Fin m → (H →L[ℂ] H)) :
    PiLp.diagStarAlgHom ℂ H (Fin n) T ∘L rectBlockOp F =
      rectBlockOp fun i j ↦ T * F i j := by
  ext x i
  simp [comp_apply, rectBlockOp_apply, map_sum, mul_apply_eq_comp]

theorem isCompactOperator_rectBlockOp {m n : ℕ} (F : Fin n → Fin m → (H →L[ℂ] H))
    (hF : ∀ i j, IsCompactOperator ⇑(F i j)) :
    IsCompactOperator ⇑(rectBlockOp F) :=
  (IsCompactOperator.pi fun i ↦ Submodule.sum_mem (compactOperator (RingHom.id ℂ) _ _) fun j _ ↦
    (hF i j).comp_clm (PiLp.proj 2 (fun _ : Fin m ↦ H) j)).clm_comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ H)).symm.toContinuousLinearMap

end RectangularBlockOps

section FredholmMatrixAmplification

variable {A H : Type*} [NonUnitalSemiring A] [StarRing A] [Module ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Matrix amplification `π^(r) : M_r(A) →⋆ₙₐ B(PiLp 2 (Fin r ↦ H))` of a `⋆`-representation. -/
def matrixFredholmRep (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (r : ℕ) :
    Matrix (Fin r) (Fin r) A →⋆ₙₐ[ℂ]
      (PiLp 2 (fun _ : Fin r ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin r ↦ H)) where
  toFun X := matrixBlockOp fun i j ↦ π (X i j)
  map_smul' _ _ := by ext x i; simp [Finset.smul_sum]
  map_zero' := by ext x i; simp
  map_add' _ _ := by ext x i; simp [Finset.sum_add_distrib]
  map_mul' X Y := by
    ext x i
    simp only [mul_apply_eq_comp, matrixBlockOp_apply]
    have hL : ∑ j : Fin r, π ((X * Y) i j) (x j) =
        ∑ j : Fin r, ∑ k : Fin r, π (X i k) (π (Y k j) (x j)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp [Matrix.mul_apply, map_sum, map_mul, mul_apply_eq_comp]
    rw [hL, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (map_sum (π (X i k)) _ _).symm
  map_star' X := by
    change matrixBlockOp (fun i j ↦ π ((star X) i j)) =
      star (matrixBlockOp fun i j ↦ π (X i j))
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_matrixBlockOp]
    ext x i
    simp [Matrix.star_apply, map_star, ContinuousLinearMap.star_eq_adjoint]

@[simp] theorem matrixFredholmRep_apply (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (r : ℕ)
    (X : Matrix (Fin r) (Fin r) A) (x : PiLp 2 (fun _ : Fin r ↦ H)) (i : Fin r) :
    matrixFredholmRep π r X x i = ∑ j : Fin r, π (X i j) (x j) :=
  matrixBlockOp_apply _ x i

/-- Matrix amplification `M^(r)` of an even Fredholm module `M : EvenFredholmModule A H` to
`Matrix (Fin r) (Fin r) A` acting on `PiLp 2 (fun _ : Fin r ↦ H)`. -/
def evenFredholmMatrixAmplify (M : EvenFredholmModule A H) (r : ℕ) :
    EvenFredholmModule (Matrix (Fin r) (Fin r) A) (PiLp 2 (fun _ : Fin r ↦ H)) where
  rep := matrixFredholmRep M.rep r
  operator := PiLp.diagStarAlgHom ℂ H (Fin r) M.operator
  isSelfAdjoint_operator := M.isSelfAdjoint_operator.map (PiLp.diagStarAlgHom ℂ H (Fin r))
  isCompactOperator_commutator X := by
    have heq : PiLp.diagStarAlgHom ℂ H (Fin r) M.operator * matrixFredholmRep M.rep r X -
          matrixFredholmRep M.rep r X * PiLp.diagStarAlgHom ℂ H (Fin r) M.operator =
        matrixBlockOp fun i j ↦ M.operator * M.rep (X i j) - M.rep (X i j) * M.operator := by
      ext x i
      simp only [sub_apply, PiLp.sub_apply, mul_apply_eq_comp, PiLp.diagStarAlgHom_apply,
        matrixFredholmRep_apply, matrixBlockOp_apply, map_sum, ← Finset.sum_sub_distrib]
    rw [heq]
    exact isCompactOperator_matrixBlockOp _ fun i j ↦ M.isCompactOperator_commutator (X i j)
  isCompactOperator_mul_self_sub_one_mul X := by
    have heq : (PiLp.diagStarAlgHom ℂ H (Fin r) M.operator *
            PiLp.diagStarAlgHom ℂ H (Fin r) M.operator - 1) *
          matrixFredholmRep M.rep r X =
        matrixBlockOp fun i j ↦ (M.operator * M.operator - 1) * M.rep (X i j) := by
      rw [← map_mul, ← map_one (PiLp.diagStarAlgHom ℂ H (Fin r)), ← map_sub]
      exact diag_mul_matrixBlockOp (M.operator * M.operator - 1) (fun i j ↦ M.rep (X i j))
    rw [heq]
    exact isCompactOperator_matrixBlockOp _ fun i j ↦
      M.isCompactOperator_mul_self_sub_one_mul (X i j)
  grading := PiLp.diagStarAlgHom ℂ H (Fin r) M.grading
  isSelfAdjoint_grading := M.isSelfAdjoint_grading.map (PiLp.diagStarAlgHom ℂ H (Fin r))
  grading_mul_grading := by rw [← map_mul, M.grading_mul_grading, map_one]
  commute_grading_rep X := by
    ext x i
    simp only [mul_apply_eq_comp, PiLp.diagStarAlgHom_apply, matrixFredholmRep_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦
      DFunLike.congr_fun (M.commute_grading_rep (X i j)).eq (x j)
  grading_mul_operator := by
    rw [← map_mul, M.grading_mul_operator, map_neg, map_mul]

@[simp] theorem evenFredholmMatrixAmplify_rep (M : EvenFredholmModule A H) (r : ℕ) :
    (evenFredholmMatrixAmplify M r).rep = matrixFredholmRep M.rep r := by
  rw [evenFredholmMatrixAmplify]

@[simp] theorem evenFredholmMatrixAmplify_operator (M : EvenFredholmModule A H) (r : ℕ) :
    (evenFredholmMatrixAmplify M r).operator = PiLp.diagStarAlgHom ℂ H (Fin r) M.operator := by
  rw [evenFredholmMatrixAmplify]

@[simp] theorem evenFredholmMatrixAmplify_grading (M : EvenFredholmModule A H) (r : ℕ) :
    (evenFredholmMatrixAmplify M r).grading = PiLp.diagStarAlgHom ℂ H (Fin r) M.grading := by
  rw [evenFredholmMatrixAmplify]

private lemma evenFredholmMatrixAmplify_posProj (M : EvenFredholmModule A H) (r : ℕ) :
    (evenFredholmMatrixAmplify M r).posProj = PiLp.diagStarAlgHom ℂ H (Fin r) M.posProj := by
  rw [EvenFredholmModule.posProj_def, EvenFredholmModule.posProj_def,
    evenFredholmMatrixAmplify_grading, map_smul, map_add, map_one]

private lemma evenFredholmMatrixAmplify_negProj (M : EvenFredholmModule A H) (r : ℕ) :
    (evenFredholmMatrixAmplify M r).negProj = PiLp.diagStarAlgHom ℂ H (Fin r) M.negProj := by
  rw [EvenFredholmModule.negProj_def, EvenFredholmModule.negProj_def,
    evenFredholmMatrixAmplify_grading, map_smul, map_sub, map_one]

/-- **Stable-equivalence invariance**: stably equivalent matrix projections have identical
Fredholm index pairings against `evenFredholmMatrixAmplify M`. -/
theorem indexPairing_evenFredholmMatrixAmplify_of_stablyEquiv (M : EvenFredholmModule A H)
    {P Q : StarProjection.MatrixProjection A} (hPQ : StarProjection.StablyEquiv P Q) :
    (evenFredholmMatrixAmplify M P.size).indexPairing P.proj =
      (evenFredholmMatrixAmplify M Q.size).indexPairing Q.proj := by
  rcases hPQ with ⟨V, hVP, hVQ⟩
  let m := P.size
  let n := Q.size
  let M_P := evenFredholmMatrixAmplify M m
  let M_Q := evenFredholmMatrixAmplify M n
  let T : PiLp 2 (fun _ : Fin m ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
    rectBlockOp fun i j ↦ M.rep (V i j)
  let S : PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin m ↦ H) :=
    rectBlockOp fun i j ↦ M.rep (Vᴴ i j)
  have hST : S ∘L T = M_P.rep P.proj := by
    rw [rectBlockOp_comp]
    ext x i
    simp only [rectBlockOp_apply, M_P, evenFredholmMatrixAmplify_rep, matrixFredholmRep_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : ∑ k : Fin n, M.rep (Vᴴ i k) * M.rep (V k j) = M.rep ((Vᴴ * V) i j) := by
      simp [Matrix.mul_apply, map_sum, map_mul]; rfl
    rw [hmul, hVP]
  have hTS : T ∘L S = M_Q.rep Q.proj := by
    rw [rectBlockOp_comp]
    ext x i
    simp only [rectBlockOp_apply, M_Q, evenFredholmMatrixAmplify_rep, matrixFredholmRep_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : ∑ k : Fin m, M.rep (V i k) * M.rep (Vᴴ k j) = M.rep ((V * Vᴴ) i j) := by
      simp [Matrix.mul_apply, map_sum, map_mul]; rfl
    rw [hmul, hVQ]
  have hT_pos : T ∘L M_P.posProj = M_Q.posProj ∘L T := by
    rw [evenFredholmMatrixAmplify_posProj, evenFredholmMatrixAmplify_posProj,
      rectBlockOp_comp_diag, diag_comp_rectBlockOp]
    congr 1; funext i j
    rw [EvenFredholmModule.posProj_def, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
      mul_one, one_mul, (M.commute_grading_rep (V i j)).eq]
  have hT_neg : T ∘L M_P.negProj = M_Q.negProj ∘L T := by
    rw [evenFredholmMatrixAmplify_negProj, evenFredholmMatrixAmplify_negProj,
      rectBlockOp_comp_diag, diag_comp_rectBlockOp]
    congr 1; funext i j
    rw [EvenFredholmModule.negProj_def, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
      mul_one, one_mul, (M.commute_grading_rep (V i j)).eq]
  have hS_pos : S ∘L M_Q.posProj = M_P.posProj ∘L S := by
    rw [evenFredholmMatrixAmplify_posProj, evenFredholmMatrixAmplify_posProj,
      rectBlockOp_comp_diag, diag_comp_rectBlockOp]
    congr 1; funext i j
    rw [EvenFredholmModule.posProj_def, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
      mul_one, one_mul, (M.commute_grading_rep (Vᴴ i j)).eq]
  have hS_neg : S ∘L M_Q.negProj = M_P.negProj ∘L S := by
    rw [evenFredholmMatrixAmplify_negProj, evenFredholmMatrixAmplify_negProj,
      rectBlockOp_comp_diag, diag_comp_rectBlockOp]
    congr 1; funext i j
    rw [EvenFredholmModule.negProj_def, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
      mul_one, one_mul, (M.commute_grading_rep (Vᴴ i j)).eq]
  have hT_projPos : T ∘L M_P.projPos P.proj = M_Q.projPos Q.proj ∘L T := by
    rw [EvenFredholmModule.projPos_def, EvenFredholmModule.projPos_def,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← hST, ← hTS, comp_assoc, hT_pos,
      ← comp_assoc, ← comp_assoc, comp_assoc]
  have hT_projNeg : T ∘L M_P.projNeg P.proj = M_Q.projNeg Q.proj ∘L T := by
    rw [EvenFredholmModule.projNeg_def, EvenFredholmModule.projNeg_def,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← hST, ← hTS, comp_assoc, hT_neg,
      ← comp_assoc, ← comp_assoc, comp_assoc]
  have hS_projPos : S ∘L M_Q.projPos Q.proj = M_P.projPos P.proj ∘L S := by
    rw [EvenFredholmModule.projPos_def, EvenFredholmModule.projPos_def,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← hST, ← hTS, comp_assoc, hS_pos,
      ← comp_assoc, ← comp_assoc, comp_assoc]
  have hS_projNeg : S ∘L M_Q.projNeg Q.proj = M_P.projNeg P.proj ∘L S := by
    rw [EvenFredholmModule.projNeg_def, EvenFredholmModule.projNeg_def,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← hST, ← hTS, comp_assoc, hS_neg,
      ← comp_assoc, ← comp_assoc, comp_assoc]
  have hP_pos_id := (M_P.isStarProjection_projPos P.isStarProjection).isIdempotentElem
  have hQ_pos_id := (M_Q.isStarProjection_projPos Q.isStarProjection).isIdempotentElem
  have hP_neg_id := (M_P.isStarProjection_projNeg P.isStarProjection).isIdempotentElem
  have hQ_neg_id := (M_Q.isStarProjection_projNeg Q.isStarProjection).isIdempotentElem
  have hP_pos_mem : ∀ ξ : M_P.chiralSubspacePos P.proj, M_P.projPos P.proj ξ = ξ := fun ξ ↦ by
    obtain ⟨x, hx⟩ := (M_P.mem_chiralSubspacePos_iff P.proj ξ).1 ξ.2
    rw [← hx, ← mul_apply_eq_comp, hP_pos_id.eq]
  have hQ_pos_mem : ∀ ξ : M_Q.chiralSubspacePos Q.proj, M_Q.projPos Q.proj ξ = ξ := fun ξ ↦ by
    obtain ⟨x, hx⟩ := (M_Q.mem_chiralSubspacePos_iff Q.proj ξ).1 ξ.2
    rw [← hx, ← mul_apply_eq_comp, hQ_pos_id.eq]
  have hP_neg_mem : ∀ η : M_P.chiralSubspaceNeg P.proj, M_P.projNeg P.proj η = η := fun η ↦ by
    obtain ⟨x, hx⟩ := (M_P.mem_chiralSubspaceNeg_iff P.proj η).1 η.2
    rw [← hx, ← mul_apply_eq_comp, hP_neg_id.eq]
  have hQ_neg_mem : ∀ η : M_Q.chiralSubspaceNeg Q.proj, M_Q.projNeg Q.proj η = η := fun η ↦ by
    obtain ⟨x, hx⟩ := (M_Q.mem_chiralSubspaceNeg_iff Q.proj η).1 η.2
    rw [← hx, ← mul_apply_eq_comp, hQ_neg_id.eq]
  have hP_rep_pos : ∀ ξ : M_P.chiralSubspacePos P.proj, M_P.rep P.proj ξ = ξ := fun ξ ↦ by
    have h1 : M_P.rep P.proj * M_P.projPos P.proj = M_P.projPos P.proj := by
      rw [EvenFredholmModule.projPos_def, ← mul_assoc,
        (P.isStarProjection.map M_P.rep).isIdempotentElem.eq]
    calc M_P.rep P.proj ξ = M_P.rep P.proj (M_P.projPos P.proj ξ) := by rw [hP_pos_mem]
      _ = (M_P.rep P.proj * M_P.projPos P.proj) ξ := rfl
      _ = ξ := by rw [h1, hP_pos_mem]
  have hQ_rep_pos : ∀ ξ : M_Q.chiralSubspacePos Q.proj, M_Q.rep Q.proj ξ = ξ := fun ξ ↦ by
    have h1 : M_Q.rep Q.proj * M_Q.projPos Q.proj = M_Q.projPos Q.proj := by
      rw [EvenFredholmModule.projPos_def, ← mul_assoc,
        (Q.isStarProjection.map M_Q.rep).isIdempotentElem.eq]
    calc M_Q.rep Q.proj ξ = M_Q.rep Q.proj (M_Q.projPos Q.proj ξ) := by rw [hQ_pos_mem]
      _ = (M_Q.rep Q.proj * M_Q.projPos Q.proj) ξ := rfl
      _ = ξ := by rw [h1, hQ_pos_mem]
  have hP_rep_neg : ∀ η : M_P.chiralSubspaceNeg P.proj, M_P.rep P.proj η = η := fun η ↦ by
    have h1 : M_P.rep P.proj * M_P.projNeg P.proj = M_P.projNeg P.proj := by
      rw [EvenFredholmModule.projNeg_def, ← mul_assoc,
        (P.isStarProjection.map M_P.rep).isIdempotentElem.eq]
    calc M_P.rep P.proj η = M_P.rep P.proj (M_P.projNeg P.proj η) := by rw [hP_neg_mem]
      _ = (M_P.rep P.proj * M_P.projNeg P.proj) η := rfl
      _ = η := by rw [h1, hP_neg_mem]
  have hQ_rep_neg : ∀ η : M_Q.chiralSubspaceNeg Q.proj, M_Q.rep Q.proj η = η := fun η ↦ by
    have h1 : M_Q.rep Q.proj * M_Q.projNeg Q.proj = M_Q.projNeg Q.proj := by
      rw [EvenFredholmModule.projNeg_def, ← mul_assoc,
        (Q.isStarProjection.map M_Q.rep).isIdempotentElem.eq]
    calc M_Q.rep Q.proj η = M_Q.rep Q.proj (M_Q.projNeg Q.proj η) := by rw [hQ_neg_mem]
      _ = (M_Q.rep Q.proj * M_Q.projNeg Q.proj) η := rfl
      _ = η := by rw [h1, hQ_neg_mem]
  let ePos : M_P.chiralSubspacePos P.proj ≃L[ℂ] M_Q.chiralSubspacePos Q.proj :=
    ContinuousLinearEquiv.equivOfInverse
      ((T ∘L (M_P.chiralSubspacePos P.proj).subtypeL).codRestrict _ fun ξ ↦
        (M_Q.mem_chiralSubspacePos_iff Q.proj _).2 ⟨T ξ, by
          change M_Q.projPos Q.proj (T ξ) = T ξ
          rw [← comp_apply, ← hT_projPos, comp_apply, hP_pos_mem]⟩)
      ((S ∘L (M_Q.chiralSubspacePos Q.proj).subtypeL).codRestrict _ fun ξ ↦
        (M_P.mem_chiralSubspacePos_iff P.proj _).2 ⟨S ξ, by
          change M_P.projPos P.proj (S ξ) = S ξ
          rw [← comp_apply, ← hS_projPos, comp_apply, hQ_pos_mem]⟩)
      (fun ξ ↦ Subtype.ext (by
        change (S ∘L T) ξ = ξ; rw [hST, hP_rep_pos]))
      (fun ξ ↦ Subtype.ext (by
        change (T ∘L S) ξ = ξ; rw [hTS, hQ_rep_pos]))
  let eNeg : M_P.chiralSubspaceNeg P.proj ≃L[ℂ] M_Q.chiralSubspaceNeg Q.proj :=
    ContinuousLinearEquiv.equivOfInverse
      ((T ∘L (M_P.chiralSubspaceNeg P.proj).subtypeL).codRestrict _ fun η ↦
        (M_Q.mem_chiralSubspaceNeg_iff Q.proj _).2 ⟨T η, by
          change M_Q.projNeg Q.proj (T η) = T η
          rw [← comp_apply, ← hT_projNeg, comp_apply, hP_neg_mem]⟩)
      ((S ∘L (M_Q.chiralSubspaceNeg Q.proj).subtypeL).codRestrict _ fun η ↦
        (M_P.mem_chiralSubspaceNeg_iff P.proj _).2 ⟨S η, by
          change M_P.projNeg P.proj (S η) = S η
          rw [← comp_apply, ← hS_projNeg, comp_apply, hQ_neg_mem]⟩)
      (fun η ↦ Subtype.ext (by
        change (S ∘L T) η = η; rw [hST, hP_rep_neg]))
      (fun η ↦ Subtype.ext (by
        change (T ∘L S) η = η; rw [hTS, hQ_rep_neg]))
  let commOp : PiLp 2 (fun _ : Fin m ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
    T ∘L M_P.operator - M_Q.operator ∘L T
  have hcomm_compact : IsCompactOperator ⇑commOp := by
    have heq : commOp = rectBlockOp fun i j ↦
        -(M.operator * M.rep (V i j) - M.rep (V i j) * M.operator) := by
      dsimp only [commOp, T, M_P, M_Q]
      rw [evenFredholmMatrixAmplify_operator, evenFredholmMatrixAmplify_operator,
        rectBlockOp_comp_diag, diag_comp_rectBlockOp]
      ext x i
      simp only [sub_apply, PiLp.sub_apply, rectBlockOp_apply, neg_apply,
        ← Finset.sum_sub_distrib, mul_apply_eq_comp]
      exact Finset.sum_congr rfl fun j _ ↦ (neg_sub _ _).symm
    rw [heq]
    exact isCompactOperator_rectBlockOp _ fun i j ↦
      (M.isCompactOperator_commutator (V i j)).neg
  let C : M_Q.chiralSubspacePos Q.proj →L[ℂ] M_Q.chiralSubspaceNeg Q.proj :=
    (M_Q.projNeg Q.proj ∘L commOp ∘L S ∘L (M_Q.chiralSubspacePos Q.proj).subtypeL).codRestrict
      (M_Q.chiralSubspaceNeg Q.proj) fun ξ ↦
        (M_Q.mem_chiralSubspaceNeg_iff Q.proj _).2 ⟨commOp (S ξ), rfl⟩
  have hC_compact : IsCompactOperator ⇑C :=
    (((hcomm_compact.clm_comp (M_Q.projNeg Q.proj)).comp_clm S).comp_clm
      (M_Q.chiralSubspacePos Q.proj).subtypeL).codRestrict _
      (M_Q.isClosed_chiralSubspaceNeg Q.isStarProjection)
  have hconj : (eNeg : _ →L[ℂ] _) ∘L M_P.chiralCompressionPos P.proj ∘L (ePos.symm : _ →L[ℂ] _) =
      M_Q.chiralCompressionPos Q.proj + C := by
    ext1 ξ
    apply Subtype.ext
    simp only [comp_apply, add_apply, Submodule.coe_add,
      EvenFredholmModule.coe_chiralCompressionPos_apply]
    change T ↑(M_P.chiralCompressionPos P.proj (ePos.symm ξ)) =
      M_Q.projNeg Q.proj (M_Q.operator ξ) + M_Q.projNeg Q.proj (commOp (S ξ))
    rw [EvenFredholmModule.coe_chiralCompressionPos_apply]
    change T (M_P.projNeg P.proj (M_P.operator (S ξ))) =
      M_Q.projNeg Q.proj (M_Q.operator ξ) + M_Q.projNeg Q.proj (commOp (S ξ))
    have hTSξ : T (S ξ) = ξ := by
      change (T ∘L S) ξ = ξ; rw [hTS, hQ_rep_pos]
    calc T (M_P.projNeg P.proj (M_P.operator (S ξ)))
        = (T ∘L M_P.projNeg P.proj) (M_P.operator (S ξ)) := rfl
      _ = M_Q.projNeg Q.proj (T (M_P.operator (S ξ))) := by rw [hT_projNeg]; rfl
      _ = M_Q.projNeg Q.proj (M_Q.operator (T (S ξ)) + commOp (S ξ)) := by
            congr 1; change T (M_P.operator (S ξ)) = M_Q.operator (T (S ξ)) +
              (T (M_P.operator (S ξ)) - M_Q.operator (T (S ξ))); abel
      _ = M_Q.projNeg Q.proj (M_Q.operator ξ) + M_Q.projNeg Q.proj (commOp (S ξ)) := by
            rw [hTSξ, map_add]
  let _ := M_Q.completeSpace_chiralSubspacePos Q.isStarProjection
  let _ := M_Q.completeSpace_chiralSubspaceNeg Q.isStarProjection
  have hidx := congrArg ContinuousLinearMap.index hconj
  rw [index_equiv_comp, index_comp_equiv,
    index_add_of_isCompactOperator (M_Q.isFredholm_chiralCompressionPos Q.isStarProjection)
      hC_compact] at hidx
  rwa [EvenFredholmModule.indexPairing_def, EvenFredholmModule.indexPairing_def]

/-- **Additivity on orthogonal block direct sums**: `M.indexPairing (P ⊕ Q) = M.indexPairing P +
M.indexPairing Q`. -/
theorem indexPairing_evenFredholmMatrixAmplify_blockSum (M : EvenFredholmModule A H)
    (P Q : StarProjection.MatrixProjection A) :
    (evenFredholmMatrixAmplify M (P.blockSum Q).size).indexPairing (P.blockSum Q).proj =
      (evenFredholmMatrixAmplify M P.size).indexPairing P.proj +
        (evenFredholmMatrixAmplify M Q.size).indexPairing Q.proj := by
  set p₁ : Matrix (Fin (P.size + Q.size)) (Fin (P.size + Q.size)) A :=
    Matrix.finBlockDiag P.proj (0 : Matrix (Fin Q.size) (Fin Q.size) A)
  set q₁ : Matrix (Fin (P.size + Q.size)) (Fin (P.size + Q.size)) A :=
    Matrix.finBlockDiag (0 : Matrix (Fin P.size) (Fin P.size) A) Q.proj
  have hp₁ : IsStarProjection p₁ :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag P.isStarProjection (.zero _)
  have hq₁ : IsStarProjection q₁ :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag (.zero _) Q.isStarProjection
  have hpq_sum : (P.blockSum Q).proj = p₁ + q₁ := by
    ext i j
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
      simp [StarProjection.MatrixProjection.proj_blockSum, p₁, q₁]
  have hpq_mul : p₁ * q₁ = 0 := by
    change Matrix.finBlockDiag P.proj 0 * Matrix.finBlockDiag 0 Q.proj = 0
    rw [Matrix.finBlockDiag_mul, mul_zero, zero_mul]
    ext i j
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;> simp
  have hadd := (evenFredholmMatrixAmplify M (P.size + Q.size)).indexPairing_add hp₁ hq₁ hpq_mul
  have hp₁_eq : (evenFredholmMatrixAmplify M (P.size + Q.size)).indexPairing p₁ =
      (evenFredholmMatrixAmplify M P.size).indexPairing P.proj :=
    indexPairing_evenFredholmMatrixAmplify_of_stablyEquiv M
      (StarProjection.stablyEquiv_pad P Q.size).symm
  have hq₁_equiv : StarProjection.StablyEquiv (StarProjection.MatrixProjection.mk q₁ hq₁) Q := by
    have h1 := StarProjection.stablyEquiv_blockSum_comm
      (StarProjection.MatrixProjection.mk (0 : Matrix (Fin P.size) (Fin P.size) A) (.zero _)) Q
    have h2 := (StarProjection.stablyEquiv_pad Q P.size).symm
    exact h1.trans h2
  have hq₁_eq : (evenFredholmMatrixAmplify M (P.size + Q.size)).indexPairing q₁ =
      (evenFredholmMatrixAmplify M Q.size).indexPairing Q.proj :=
    indexPairing_evenFredholmMatrixAmplify_of_stablyEquiv M hq₁_equiv
  change (evenFredholmMatrixAmplify M (P.size + Q.size)).indexPairing (P.blockSum Q).proj = _
  rw [hpq_sum, hadd, hp₁_eq, hq₁_eq]

/-- Additive monoid homomorphism `ProjectionMonoid A →+ ℤ` induced by an even Fredholm module. -/
def projectionMonoidIndexPairing (M : EvenFredholmModule A H) :
    StarProjection.ProjectionMonoid A →+ ℤ where
  toFun := Quotient.lift (fun P : StarProjection.MatrixProjection A ↦
      (evenFredholmMatrixAmplify M P.size).indexPairing P.proj)
    (fun _ _ h ↦ indexPairing_evenFredholmMatrixAmplify_of_stablyEquiv M h)
  map_zero' := (evenFredholmMatrixAmplify M 0).indexPairing_zero
  map_add' x y := Quotient.inductionOn₂ x y fun P Q ↦
    indexPairing_evenFredholmMatrixAmplify_blockSum M P Q

@[simp] theorem projectionMonoidIndexPairing_ofProj (M : EvenFredholmModule A H) {r : ℕ}
    (p : Matrix (Fin r) (Fin r) A) (hp : IsStarProjection p) :
    projectionMonoidIndexPairing M (StarProjection.ProjectionMonoid.ofProj p hp) =
      (evenFredholmMatrixAmplify M r).indexPairing p := by
  rw [projectionMonoidIndexPairing, StarProjection.ProjectionMonoid.ofProj_def,
    StarProjection.ProjectionMonoid.mk_def]
  rfl

/-- Integer-valued additive homomorphism `StarProjection.OrderedK0 A →+ ℤ` induced by an even
Fredholm module `M : EvenFredholmModule A H`. -/
def k0IndexPairingInt (M : EvenFredholmModule A H) : StarProjection.OrderedK0 A →+ ℤ :=
  StarProjection.OrderedK0.lift (projectionMonoidIndexPairing M)

@[simp] theorem k0IndexPairingInt_k0OfProj (M : EvenFredholmModule A H) {r : ℕ}
    (p : Matrix (Fin r) (Fin r) A) (hp : IsStarProjection p) :
    k0IndexPairingInt M (StarProjection.k0OfProj p hp) =
      (evenFredholmMatrixAmplify M r).indexPairing p := by
  rw [k0IndexPairingInt, StarProjection.k0OfProj_def, StarProjection.OrderedK0.lift_toOrderedK0,
    projectionMonoidIndexPairing_ofProj]

/-- Complex-valued (integer-valued in `ℤ ⊆ ℂ`) additive homomorphism
`StarProjection.OrderedK0 A →+ ℂ` induced by an even Fredholm module `M`. -/
def k0IndexPairingHom (M : EvenFredholmModule A H) : StarProjection.OrderedK0 A →+ ℂ :=
  (Int.castAddHom ℂ).comp (k0IndexPairingInt M)

@[simp] theorem k0IndexPairingHom_k0OfProj (M : EvenFredholmModule A H) {r : ℕ}
    (p : Matrix (Fin r) (Fin r) A) (hp : IsStarProjection p) :
    k0IndexPairingHom M (StarProjection.k0OfProj p hp) =
      ((evenFredholmMatrixAmplify M r).indexPairing p : ℂ) := by
  rw [k0IndexPairingHom, AddMonoidHom.comp_apply, k0IndexPairingInt_k0OfProj]
  rfl

theorem k0IndexPairingHom_mem_int (M : EvenFredholmModule A H) (x : StarProjection.OrderedK0 A) :
    ∃ n : ℤ, k0IndexPairingHom M x = (n : ℂ) :=
  ⟨k0IndexPairingInt M x, rfl⟩

end FredholmMatrixAmplification

end ConnesMoscovici
end TauCeti
end
