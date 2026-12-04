module

public import PaperLib.Analysis.InnerProductSpace.PiTensorHilbert.Operators
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin

/-!
# Symmetric and Antisymmetric Completed Hilbert Tensor Powers

Closed symmetric and antisymmetric subspaces, orthogonal projections, pure tensors, induced
bounded tensor operators, and the factorial norm lower bound on finite completed Hilbert tensor
powers $\widehat{\bigotimes}_{r \in \mathrm{Fin}\, n} H$ over any `[RCLike 𝕜]` and inner product
space `H` (without finite-dimensionality or completeness assumptions on `H`): `permOp`,
`symProj`/`altProj`, `symSubspace`/`altSubspace`, `SymTensorHilbert`/`AltTensorHilbert`,
`toSymProj`/`toAltProj`, `symTprod`/`altTprod`, `symAvgOp`, `symTensorOp`/`altTensorOp`,
`factorial_mul_norm_symTprod_sq_succ`, `div_sqrt_factorial_mul_prod_norm_le_norm_symTprod`,
`div_sqrt_factorial_mul_prod_norm_le_norm_symTensorOp`, and
`exists_nontrivial_sym_alt_euclideanFinTwo`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProduct InnerProductSpace Topology

namespace InnerProductSpace

/-! ### 1. Permutation Operators on Completed Tensor Powers -/

section PermOp

variable (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Bounded permutation operator on `CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)`
induced by `σ : Equiv.Perm (Fin n)` via `CompletedPiTensorHilbert.reindexIsometry`. -/
@[no_expose] def permOp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H) →L[𝕜]
      CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H) :=
  (CompletedPiTensorHilbert.reindexIsometry (𝕜 := 𝕜) (H := fun _ : Fin n ↦ H)
    σ).toLinearIsometry.toContinuousLinearMap

/-- Unfolding identity for `InnerProductSpace.permOp`. -/
theorem permOp_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permOp 𝕜 H σ = (CompletedPiTensorHilbert.reindexIsometry (𝕜 := 𝕜)
      (H := fun _ : Fin n ↦ H) σ).toLinearIsometry.toContinuousLinearMap := by rfl

variable {𝕜 H}

/-- Action of `InnerProductSpace.permOp` on a pure tensor. -/
@[simp]
theorem permOp_tprod {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → H) :
    permOp 𝕜 H σ (CompletedPiTensorHilbert.tprod 𝕜 x) =
      CompletedPiTensorHilbert.tprod 𝕜 (fun i ↦ x (σ.symm i)) := by
  rw [permOp_def]; exact CompletedPiTensorHilbert.reindexIsometry_tprod σ x

/-- The identity permutation induces the identity operator. -/
@[simp]
theorem permOp_one {n : ℕ} :
    permOp 𝕜 H (1 : Equiv.Perm (Fin n)) = ContinuousLinearMap.id 𝕜 _ :=
  CompletedPiTensorHilbert.hom_ext fun x ↦ by rw [permOp_tprod, ContinuousLinearMap.id_apply]; rfl

/-- Multiplication of permutations corresponds to composition of `InnerProductSpace.permOp`. -/
theorem permOp_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permOp 𝕜 H (σ * τ) = permOp 𝕜 H σ ∘L permOp 𝕜 H τ :=
  CompletedPiTensorHilbert.hom_ext fun x ↦ by simp [Equiv.Perm.mul_def]

/-- `InnerProductSpace.permOp` acts isometrically. -/
@[simp]
theorem norm_permOp_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) : ‖permOp 𝕜 H σ z‖ = ‖z‖ := by
  rw [permOp_def]
  exact (CompletedPiTensorHilbert.reindexIsometry (𝕜 := 𝕜) (H := fun _ : Fin n ↦ H) σ).norm_map z

/-- Operator-norm bound `‖permOp 𝕜 H σ‖ ≤ 1`. -/
theorem norm_permOp_le {n : ℕ} (σ : Equiv.Perm (Fin n)) : ‖permOp 𝕜 H σ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp

/-- The Hilbert adjoint of `InnerProductSpace.permOp 𝕜 H σ` is `permOp 𝕜 H σ⁻¹`. -/
@[simp]
theorem adjoint_permOp {n : ℕ} (σ : Equiv.Perm (Fin n)) : (permOp 𝕜 H σ)† = permOp 𝕜 H σ⁻¹ := by
  refine CompletedPiTensorHilbert.hom_ext fun y ↦
    CompletedPiTensorHilbert.ext_inner_tprod_left fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, permOp_tprod, permOp_tprod,
    CompletedPiTensorHilbert.inner_tprod_tprod, CompletedPiTensorHilbert.inner_tprod_tprod]
  refine Fintype.prod_equiv σ.symm _ _ fun i ↦ ?_
  have hs : (σ⁻¹).symm (σ.symm i) = i := by simp [Equiv.Perm.inv_def]
  rw [hs]

/-- Intertwining between `InnerProductSpace.permOp` and `CompletedPiTensorHilbert.mapL`. -/
theorem permOp_comp_mapL {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    {n : ℕ} (T : Fin n → (H →L[𝕜] K)) (σ : Equiv.Perm (Fin n)) :
    permOp 𝕜 K σ ∘L CompletedPiTensorHilbert.mapL T =
      CompletedPiTensorHilbert.mapL (fun i ↦ T (σ.symm i)) ∘L permOp 𝕜 H σ :=
  CompletedPiTensorHilbert.hom_ext fun x ↦ by simp

end PermOp

/-! ### 2. Symmetrization and Antisymmetrization Projections and Subspaces -/

section Projections

variable (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Orthogonal symmetrization projection on `CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)`. -/
@[no_expose] def symProj (n : ℕ) :
    CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H) →L[𝕜]
      CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H) :=
  ((n.factorial : 𝕜)⁻¹) • ∑ σ : Equiv.Perm (Fin n), permOp 𝕜 H σ

/-- Orthogonal antisymmetrization projection on
`CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)`. -/
@[no_expose] def altProj (n : ℕ) :
    CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H) →L[𝕜]
      CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H) :=
  ((n.factorial : 𝕜)⁻¹) •
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : 𝕜) • permOp 𝕜 H σ

/-- Unfolding identity for `InnerProductSpace.symProj`. -/
theorem symProj_def (n : ℕ) :
    symProj 𝕜 H n = ((n.factorial : 𝕜)⁻¹) • ∑ σ : Equiv.Perm (Fin n), permOp 𝕜 H σ := by rfl

/-- Unfolding identity for `InnerProductSpace.altProj`. -/
theorem altProj_def (n : ℕ) :
    altProj 𝕜 H n = ((n.factorial : 𝕜)⁻¹) •
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : 𝕜) • permOp 𝕜 H σ := by rfl

variable {𝕜 H}

private lemma factorial_cast_ne_zero (n : ℕ) : (n.factorial : 𝕜) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma inv_factorial_smul_card {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (n : ℕ) (v : E) : ((n.factorial : 𝕜)⁻¹) • ∑ _σ : Equiv.Perm (Fin n), v = v := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ (factorial_cast_ne_zero (𝕜 := 𝕜) n), one_smul]

private lemma norm_inv_factorial_smul_sum_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {n : ℕ} {f : Equiv.Perm (Fin n) → E} {c : ℝ}
    (hc : ∀ σ, ‖f σ‖ ≤ c) :
    ‖((n.factorial : 𝕜)⁻¹) • ∑ σ : Equiv.Perm (Fin n), f σ‖ ≤ c := by
  rw [norm_smul, norm_inv, RCLike.norm_natCast]
  have hsum : ‖∑ σ : Equiv.Perm (Fin n), f σ‖ ≤ (n.factorial : ℝ) * c :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun σ _ ↦ hc σ).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq <| by
    rw [← mul_assoc, inv_mul_cancel₀ (factorial_cast_ne_zero (𝕜 := ℝ) n), one_mul]

private lemma sign_cast_sq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ((Equiv.Perm.sign σ : ℤ) : 𝕜) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma clm_comp_sum {E F G α : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (s : Finset α) (T : F →L[𝕜] G) (f : α → E →L[𝕜] F) :
    T ∘L ∑ a ∈ s, f a = ∑ a ∈ s, T ∘L f a := by ext z; simp [map_sum]

private lemma clm_sum_comp {E F G α : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (s : Finset α) (f : α → F →L[𝕜] G) (T : E →L[𝕜] F) :
    (∑ a ∈ s, f a) ∘L T = ∑ a ∈ s, f a ∘L T := by ext z; simp

private lemma sum_sign_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : 𝕜) = 0 := by
  let s : Equiv.Perm (Fin n) :=
    Equiv.swap ⟨0, lt_of_lt_of_le (by decide) hn⟩ ⟨1, lt_of_lt_of_le (by decide) hn⟩
  have hs : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
  have hsum : ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : 𝕜) =
      -∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : 𝕜) := by
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun σ ↦ by simp [Equiv.Perm.sign_mul, hs]
  have h2 : (2 : 𝕜) * ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : 𝕜) = 0 := by
    rw [two_mul]; nth_rw 2 [hsum]; exact add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Action of `InnerProductSpace.symProj` on a pure tensor. -/
theorem symProj_tprod {n : ℕ} (x : Fin n → H) :
    symProj 𝕜 H n (CompletedPiTensorHilbert.tprod 𝕜 x) = ((n.factorial : 𝕜)⁻¹) •
      ∑ σ : Equiv.Perm (Fin n), CompletedPiTensorHilbert.tprod 𝕜 (x ∘ σ) := by
  rw [symProj_def, smul_apply, sum_apply]; congr 1
  refine (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ ↦ ?_).symm
  rw [Equiv.inv_apply, permOp_tprod]; rfl

/-- Action of `InnerProductSpace.altProj` on a pure tensor. -/
theorem altProj_tprod {n : ℕ} (x : Fin n → H) :
    altProj 𝕜 H n (CompletedPiTensorHilbert.tprod 𝕜 x) =
      ((n.factorial : 𝕜)⁻¹) • ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : 𝕜) • CompletedPiTensorHilbert.tprod 𝕜 (x ∘ σ) := by
  rw [altProj_def, smul_apply, sum_apply]; congr 1
  refine (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ ↦ ?_).symm
  rw [Equiv.inv_apply, smul_apply, permOp_tprod, Equiv.Perm.sign_inv]; rfl

/-- `InnerProductSpace.symProj` absorbs left composition with `InnerProductSpace.permOp`. -/
theorem permOp_comp_symProj {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    permOp 𝕜 H τ ∘L symProj 𝕜 H n = symProj 𝕜 H n := by
  rw [symProj_def, ContinuousLinearMap.comp_smul, clm_comp_sum]; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ (permOp_mul τ σ).symm

/-- `InnerProductSpace.symProj` absorbs right composition with `InnerProductSpace.permOp`. -/
theorem symProj_comp_permOp {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    symProj 𝕜 H n ∘L permOp 𝕜 H τ = symProj 𝕜 H n := by
  rw [symProj_def, ContinuousLinearMap.smul_comp, clm_sum_comp]; congr 1
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ (permOp_mul σ τ).symm

/-- Left composition of `InnerProductSpace.altProj` with `permOp 𝕜 H τ` scales by `sign τ`. -/
theorem permOp_comp_altProj {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    permOp 𝕜 H τ ∘L altProj 𝕜 H n = ((Equiv.Perm.sign τ : ℤ) : 𝕜) • altProj 𝕜 H n := by
  rw [altProj_def, ContinuousLinearMap.comp_smul, clm_comp_sum, smul_comm]; congr 1
  rw [Finset.smul_sum]; refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  change permOp 𝕜 H τ ∘L (((Equiv.Perm.sign σ : ℤ) : 𝕜) • permOp 𝕜 H σ) =
    ((Equiv.Perm.sign τ : ℤ) : 𝕜) • (((Equiv.Perm.sign (τ * σ) : ℤ) : 𝕜) • permOp 𝕜 H (τ * σ))
  rw [ContinuousLinearMap.comp_smul, ← permOp_mul, smul_smul, Equiv.Perm.sign_mul,
    Units.val_mul, Int.cast_mul, ← mul_assoc, sign_cast_sq τ, one_mul]

/-- Right composition of `InnerProductSpace.altProj` with `permOp 𝕜 H τ` scales by `sign τ`. -/
theorem altProj_comp_permOp {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    altProj 𝕜 H n ∘L permOp 𝕜 H τ = ((Equiv.Perm.sign τ : ℤ) : 𝕜) • altProj 𝕜 H n := by
  rw [altProj_def, ContinuousLinearMap.smul_comp, clm_sum_comp, smul_comm]; congr 1
  rw [Finset.smul_sum]; refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ ?_
  change (((Equiv.Perm.sign σ : ℤ) : 𝕜) • permOp 𝕜 H σ) ∘L permOp 𝕜 H τ =
    ((Equiv.Perm.sign τ : ℤ) : 𝕜) • (((Equiv.Perm.sign (σ * τ) : ℤ) : 𝕜) • permOp 𝕜 H (σ * τ))
  rw [ContinuousLinearMap.smul_comp, ← permOp_mul, smul_smul, Equiv.Perm.sign_mul,
    Units.val_mul, Int.cast_mul, mul_left_comm, sign_cast_sq τ, mul_one]

/-- `InnerProductSpace.symProj` is idempotent under composition. -/
theorem symProj_comp_symProj (n : ℕ) : symProj 𝕜 H n ∘L symProj 𝕜 H n = symProj 𝕜 H n := by
  nth_rw 1 [symProj_def]
  rw [ContinuousLinearMap.smul_comp, clm_sum_comp,
    Finset.sum_congr rfl fun σ _ ↦ permOp_comp_symProj σ, inv_factorial_smul_card]

/-- `InnerProductSpace.altProj` is idempotent under composition. -/
theorem altProj_comp_altProj (n : ℕ) : altProj 𝕜 H n ∘L altProj 𝕜 H n = altProj 𝕜 H n := by
  nth_rw 1 [altProj_def]; rw [ContinuousLinearMap.smul_comp, clm_sum_comp]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign σ : ℤ) : 𝕜) • permOp 𝕜 H σ) ∘L altProj 𝕜 H n = altProj 𝕜 H n := fun σ ↦ by
    rw [ContinuousLinearMap.smul_comp, permOp_comp_altProj, smul_smul, sign_cast_sq σ, one_smul]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, inv_factorial_smul_card]

/-- `InnerProductSpace.symProj` is an idempotent element. -/
theorem isIdempotentElem_symProj (n : ℕ) : IsIdempotentElem (symProj 𝕜 H n) :=
  symProj_comp_symProj n

/-- `InnerProductSpace.altProj` is an idempotent element. -/
theorem isIdempotentElem_altProj (n : ℕ) : IsIdempotentElem (altProj 𝕜 H n) :=
  altProj_comp_altProj n

/-- `InnerProductSpace.symProj` is self-adjoint. -/
@[simp]
theorem adjoint_symProj (n : ℕ) : (symProj 𝕜 H n)† = symProj 𝕜 H n := by
  rw [symProj_def, ← ContinuousLinearMap.star_eq_adjoint, star_smul, star_sum, star_inv₀,
    star_natCast]
  simp_rw [ContinuousLinearMap.star_eq_adjoint, adjoint_permOp]
  congr 1; exact (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun _ ↦ rfl).symm

/-- `InnerProductSpace.altProj` is self-adjoint. -/
@[simp]
theorem adjoint_altProj (n : ℕ) : (altProj 𝕜 H n)† = altProj 𝕜 H n := by
  rw [altProj_def, ← ContinuousLinearMap.star_eq_adjoint, star_smul, star_sum, star_inv₀,
    star_natCast]
  simp_rw [star_smul, star_intCast, ContinuousLinearMap.star_eq_adjoint, adjoint_permOp]
  congr 1; refine (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ ↦ ?_).symm
  simp [Equiv.Perm.sign_inv]

/-- `InnerProductSpace.symProj` satisfies `IsSelfAdjoint`. -/
theorem isSelfAdjoint_symProj (n : ℕ) : IsSelfAdjoint (symProj 𝕜 H n) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]; exact adjoint_symProj n

/-- `InnerProductSpace.altProj` satisfies `IsSelfAdjoint`. -/
theorem isSelfAdjoint_altProj (n : ℕ) : IsSelfAdjoint (altProj 𝕜 H n) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]; exact adjoint_altProj n

/-- Operator-norm bound `‖symProj 𝕜 H n‖ ≤ 1`. -/
theorem norm_symProj_le (n : ℕ) : ‖symProj 𝕜 H n‖ ≤ 1 := by
  rw [symProj_def]; exact norm_inv_factorial_smul_sum_le fun σ ↦ norm_permOp_le σ

/-- Operator-norm bound `‖altProj 𝕜 H n‖ ≤ 1`. -/
theorem norm_altProj_le (n : ℕ) : ‖altProj 𝕜 H n‖ ≤ 1 := by
  rw [altProj_def]; refine norm_inv_factorial_smul_sum_le fun σ ↦ ?_
  rw [norm_smul]
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : 𝕜)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul]; exact norm_permOp_le σ

/-- For `2 ≤ n`, `symProj` and `altProj` compose to zero. -/
theorem symProj_comp_altProj {n : ℕ} (hn : 2 ≤ n) : symProj 𝕜 H n ∘L altProj 𝕜 H n = 0 := by
  nth_rw 1 [symProj_def]
  rw [ContinuousLinearMap.smul_comp, clm_sum_comp,
    Finset.sum_congr rfl fun σ _ ↦ permOp_comp_altProj σ, ← Finset.sum_smul,
    sum_sign_eq_zero hn, zero_smul, smul_zero]

/-- For `2 ≤ n`, `altProj` and `symProj` compose to zero. -/
theorem altProj_comp_symProj {n : ℕ} (hn : 2 ≤ n) : altProj 𝕜 H n ∘L symProj 𝕜 H n = 0 := by
  nth_rw 1 [altProj_def]; rw [ContinuousLinearMap.smul_comp, clm_sum_comp]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign σ : ℤ) : 𝕜) • permOp 𝕜 H σ) ∘L symProj 𝕜 H n =
        ((Equiv.Perm.sign σ : ℤ) : 𝕜) • symProj 𝕜 H n := fun σ ↦ by
    rw [ContinuousLinearMap.smul_comp, permOp_comp_symProj]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, ← Finset.sum_smul, sum_sign_eq_zero hn,
    zero_smul, smul_zero]

variable (𝕜 H)

/-- Closed symmetric subspace `ker (id - symProj 𝕜 H n)` of
`CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)`. -/
@[no_expose] def symSubspace (n : ℕ) :
    Submodule 𝕜 (CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) :=
  LinearMap.ker ((ContinuousLinearMap.id 𝕜
    (CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) - symProj 𝕜 H n).toLinearMap)

/-- Closed antisymmetric subspace `ker (id - altProj 𝕜 H n)` of
`CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)`. -/
@[no_expose] def altSubspace (n : ℕ) :
    Submodule 𝕜 (CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) :=
  LinearMap.ker ((ContinuousLinearMap.id 𝕜
    (CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) - altProj 𝕜 H n).toLinearMap)

/-- Unfolding identity for `InnerProductSpace.symSubspace`. -/
theorem symSubspace_def (n : ℕ) : symSubspace 𝕜 H n = LinearMap.ker ((ContinuousLinearMap.id 𝕜
    (CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) - symProj 𝕜 H n).toLinearMap) := by rfl

/-- Unfolding identity for `InnerProductSpace.altSubspace`. -/
theorem altSubspace_def (n : ℕ) : altSubspace 𝕜 H n = LinearMap.ker ((ContinuousLinearMap.id 𝕜
    (CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) - altProj 𝕜 H n).toLinearMap) := by rfl

/-- `InnerProductSpace.symSubspace` is topologically closed. -/
theorem isClosed_symSubspace (n : ℕ) :
    IsClosed (symSubspace 𝕜 H n : Set (CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H))) :=
  (ContinuousLinearMap.id 𝕜 _ - symProj 𝕜 H n).isClosed_ker

/-- `InnerProductSpace.altSubspace` is topologically closed. -/
theorem isClosed_altSubspace (n : ℕ) :
    IsClosed (altSubspace 𝕜 H n : Set (CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H))) :=
  (ContinuousLinearMap.id 𝕜 _ - altProj 𝕜 H n).isClosed_ker

/-- Complete-space instance on `InnerProductSpace.symSubspace`. -/
instance instCompleteSpaceSymSubspace (n : ℕ) : CompleteSpace (symSubspace 𝕜 H n) :=
  (isClosed_symSubspace 𝕜 H n).completeSpace_coe

/-- Complete-space instance on `InnerProductSpace.altSubspace`. -/
instance instCompleteSpaceAltSubspace (n : ℕ) : CompleteSpace (altSubspace 𝕜 H n) :=
  (isClosed_altSubspace 𝕜 H n).completeSpace_coe

variable {𝕜 H}

/-- Membership in `InnerProductSpace.symSubspace` means being fixed by `symProj`. -/
theorem mem_symSubspace_iff {n : ℕ} {z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)} :
    z ∈ symSubspace 𝕜 H n ↔ symProj 𝕜 H n z = z := by
  rw [symSubspace_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
    ContinuousLinearMap.id_apply, sub_eq_zero, eq_comm]

/-- Membership in `InnerProductSpace.symSubspace` means invariance under every `permOp`. -/
theorem mem_symSubspace_iff_permOp {n : ℕ}
    {z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)} :
    z ∈ symSubspace 𝕜 H n ↔ ∀ σ : Equiv.Perm (Fin n), permOp 𝕜 H σ z = z := by
  rw [mem_symSubspace_iff]; refine ⟨fun h σ ↦ ?_, fun h ↦ ?_⟩
  · calc permOp 𝕜 H σ z = (permOp 𝕜 H σ ∘L symProj 𝕜 H n) z := by simp [h]
      _ = z := by rw [permOp_comp_symProj, h]
  · rw [symProj_def, smul_apply, sum_apply, Finset.sum_congr rfl fun σ _ ↦ h σ,
      inv_factorial_smul_card]

/-- Membership in `InnerProductSpace.altSubspace` means being fixed by `altProj`. -/
theorem mem_altSubspace_iff {n : ℕ} {z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)} :
    z ∈ altSubspace 𝕜 H n ↔ altProj 𝕜 H n z = z := by
  rw [altSubspace_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
    ContinuousLinearMap.id_apply, sub_eq_zero, eq_comm]

/-- Membership in `InnerProductSpace.altSubspace` means transforming by `sign σ` under every
`permOp`. -/
theorem mem_altSubspace_iff_permOp {n : ℕ}
    {z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)} :
    z ∈ altSubspace 𝕜 H n ↔
      ∀ σ : Equiv.Perm (Fin n), permOp 𝕜 H σ z = ((Equiv.Perm.sign σ : ℤ) : 𝕜) • z := by
  rw [mem_altSubspace_iff]; refine ⟨fun h σ ↦ ?_, fun h ↦ ?_⟩
  · calc permOp 𝕜 H σ z = (permOp 𝕜 H σ ∘L altProj 𝕜 H n) z := by simp [h]
      _ = ((Equiv.Perm.sign σ : ℤ) : 𝕜) • z := by rw [permOp_comp_altProj, smul_apply, h]
  · rw [altProj_def, smul_apply, sum_apply]
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign σ : ℤ) : 𝕜) • permOp 𝕜 H σ) z = z := fun σ ↦ by
      rw [smul_apply, h σ, smul_smul, sign_cast_sq σ, one_smul]
    rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, inv_factorial_smul_card]

/-- The image of `InnerProductSpace.symProj` lies in `InnerProductSpace.symSubspace`. -/
theorem symProj_mem_symSubspace {n : ℕ} (z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) :
    symProj 𝕜 H n z ∈ symSubspace 𝕜 H n := by
  rw [mem_symSubspace_iff]; exact DFunLike.congr_fun (symProj_comp_symProj n) z

/-- The image of `InnerProductSpace.altProj` lies in `InnerProductSpace.altSubspace`. -/
theorem altProj_mem_altSubspace {n : ℕ} (z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) :
    altProj 𝕜 H n z ∈ altSubspace 𝕜 H n := by
  rw [mem_altSubspace_iff]; exact DFunLike.congr_fun (altProj_comp_altProj n) z

/-- `InnerProductSpace.symProj` is the orthogonal projection onto `symSubspace`. -/
theorem symSubspace_starProjection (n : ℕ) :
    (symSubspace 𝕜 H n).starProjection = symProj 𝕜 H n := by
  refine ContinuousLinearMap.ext fun v ↦
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (symProj_mem_symSubspace v) fun w hw ↦ ?_
  rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right, adjoint_symProj,
    mem_symSubspace_iff.mp hw, sub_self]

/-- `InnerProductSpace.altProj` is the orthogonal projection onto `altSubspace`. -/
theorem altSubspace_starProjection (n : ℕ) :
    (altSubspace 𝕜 H n).starProjection = altProj 𝕜 H n := by
  refine ContinuousLinearMap.ext fun v ↦
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (altProj_mem_altSubspace v) fun w hw ↦ ?_
  rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right, adjoint_altProj,
    mem_altSubspace_iff.mp hw, sub_self]

end Projections

/-! ### 3. Symmetric and Antisymmetric Spaces and Pure Tensors -/

section SymAltSpaces

/-- The symmetric `n`-th completed Hilbert tensor power of `H`. -/
abbrev SymTensorHilbert (𝕜 H : Type*) (n : ℕ) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] := ↥(symSubspace 𝕜 H n)

/-- The antisymmetric `n`-th completed Hilbert tensor power of `H`. -/
abbrev AltTensorHilbert (𝕜 H : Type*) (n : ℕ) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] := ↥(altSubspace 𝕜 H n)

variable (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Orthogonal projection from `CompletedPiTensorHilbert` onto `SymTensorHilbert`. -/
@[no_expose] def toSymProj (n : ℕ) :
    CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H) →L[𝕜] SymTensorHilbert 𝕜 H n :=
  (symProj 𝕜 H n).codRestrict (symSubspace 𝕜 H n) symProj_mem_symSubspace

/-- Orthogonal projection from `CompletedPiTensorHilbert` onto `AltTensorHilbert`. -/
@[no_expose] def toAltProj (n : ℕ) :
    CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H) →L[𝕜] AltTensorHilbert 𝕜 H n :=
  (altProj 𝕜 H n).codRestrict (altSubspace 𝕜 H n) altProj_mem_altSubspace

/-- Unfolding identity for `InnerProductSpace.toSymProj`. -/
theorem toSymProj_def (n : ℕ) : toSymProj 𝕜 H n =
    (symProj 𝕜 H n).codRestrict (symSubspace 𝕜 H n) symProj_mem_symSubspace := by rfl

/-- Unfolding identity for `InnerProductSpace.toAltProj`. -/
theorem toAltProj_def (n : ℕ) : toAltProj 𝕜 H n =
    (altProj 𝕜 H n).codRestrict (altSubspace 𝕜 H n) altProj_mem_altSubspace := by rfl

variable {𝕜 H}

/-- Coercing `toSymProj` back to `CompletedPiTensorHilbert` yields `symProj`. -/
@[simp]
theorem coe_toSymProj {n : ℕ} (z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) :
    (toSymProj 𝕜 H n z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) =
      symProj 𝕜 H n z := by rfl

/-- Coercing `toAltProj` back to `CompletedPiTensorHilbert` yields `altProj`. -/
@[simp]
theorem coe_toAltProj {n : ℕ} (z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) :
    (toAltProj 𝕜 H n z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) =
      altProj 𝕜 H n z := by rfl

/-- `toSymProj` acts as the identity on elements of `SymTensorHilbert`. -/
@[simp]
theorem toSymProj_coe {n : ℕ} (z : SymTensorHilbert 𝕜 H n) :
    toSymProj 𝕜 H n (z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) = z := by
  ext1; rw [coe_toSymProj, mem_symSubspace_iff.mp z.2]

/-- `toAltProj` acts as the identity on elements of `AltTensorHilbert`. -/
@[simp]
theorem toAltProj_coe {n : ℕ} (z : AltTensorHilbert 𝕜 H n) :
    toAltProj 𝕜 H n (z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) = z := by
  ext1; rw [coe_toAltProj, mem_altSubspace_iff.mp z.2]

/-- Operator-norm bound `‖toSymProj 𝕜 H n‖ ≤ 1`. -/
theorem norm_toSymProj_le (n : ℕ) : ‖toSymProj 𝕜 H n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦
    (ContinuousLinearMap.le_opNorm (symProj 𝕜 H n) z).trans
      (by simpa using mul_le_of_le_one_left (norm_nonneg z) (norm_symProj_le n))

/-- Operator-norm bound `‖toAltProj 𝕜 H n‖ ≤ 1`. -/
theorem norm_toAltProj_le (n : ℕ) : ‖toAltProj 𝕜 H n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦
    (ContinuousLinearMap.le_opNorm (altProj 𝕜 H n) z).trans
      (by simpa using mul_le_of_le_one_left (norm_nonneg z) (norm_altProj_le n))

variable (𝕜) in
/-- Symmetric pure tensor `symProj (tprod 𝕜 x)` in `SymTensorHilbert 𝕜 H n`. -/
def symTprod {n : ℕ} (x : Fin n → H) : SymTensorHilbert 𝕜 H n :=
  toSymProj 𝕜 H n (CompletedPiTensorHilbert.tprod 𝕜 x)

variable (𝕜) in
/-- Antisymmetric pure tensor `altProj (tprod 𝕜 x)` in `AltTensorHilbert 𝕜 H n`. -/
def altTprod {n : ℕ} (x : Fin n → H) : AltTensorHilbert 𝕜 H n :=
  toAltProj 𝕜 H n (CompletedPiTensorHilbert.tprod 𝕜 x)

/-- Unfolding identity for `InnerProductSpace.symTprod`. -/
theorem symTprod_def {n : ℕ} (x : Fin n → H) :
    symTprod 𝕜 x = toSymProj 𝕜 H n (CompletedPiTensorHilbert.tprod 𝕜 x) := rfl

/-- Unfolding identity for `InnerProductSpace.altTprod`. -/
theorem altTprod_def {n : ℕ} (x : Fin n → H) :
    altTprod 𝕜 x = toAltProj 𝕜 H n (CompletedPiTensorHilbert.tprod 𝕜 x) := rfl

/-- Coercion of `InnerProductSpace.symTprod` to `CompletedPiTensorHilbert`. -/
@[simp]
theorem coe_symTprod {n : ℕ} (x : Fin n → H) :
    (symTprod 𝕜 x : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) =
      symProj 𝕜 H n (CompletedPiTensorHilbert.tprod 𝕜 x) := by rfl

/-- Coercion of `InnerProductSpace.altTprod` to `CompletedPiTensorHilbert`. -/
@[simp]
theorem coe_altTprod {n : ℕ} (x : Fin n → H) :
    (altTprod 𝕜 x : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) =
      altProj 𝕜 H n (CompletedPiTensorHilbert.tprod 𝕜 x) := by rfl

/-- `InnerProductSpace.symTprod` is invariant under coordinate permutations. -/
theorem symTprod_comp_perm {n : ℕ} (x : Fin n → H) (σ : Equiv.Perm (Fin n)) :
    symTprod 𝕜 (x ∘ σ) = symTprod 𝕜 x := by
  ext1
  rw [coe_symTprod, coe_symTprod, show CompletedPiTensorHilbert.tprod 𝕜 (x ∘ σ) =
    permOp 𝕜 H σ⁻¹ (CompletedPiTensorHilbert.tprod 𝕜 x) from by rw [permOp_tprod]; rfl]
  exact DFunLike.congr_fun (symProj_comp_permOp σ⁻¹) _

/-- `InnerProductSpace.altTprod` scales by `Equiv.Perm.sign σ` under coordinate permutation. -/
theorem altTprod_comp_perm {n : ℕ} (x : Fin n → H) (σ : Equiv.Perm (Fin n)) :
    altTprod 𝕜 (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : 𝕜) • altTprod 𝕜 x := by
  ext1
  rw [coe_altTprod, Submodule.coe_smul, coe_altTprod,
    show CompletedPiTensorHilbert.tprod 𝕜 (x ∘ σ) =
      permOp 𝕜 H σ⁻¹ (CompletedPiTensorHilbert.tprod 𝕜 x) from by rw [permOp_tprod]; rfl]
  change (altProj 𝕜 H n ∘L permOp 𝕜 H σ⁻¹) (CompletedPiTensorHilbert.tprod 𝕜 x) = _
  rw [altProj_comp_permOp, Equiv.Perm.sign_inv, smul_apply]

/-- An antisymmetric pure tensor vanishes whenever two distinct coordinates coincide. -/
theorem altTprod_eq_zero_of_ne {n : ℕ} (x : Fin n → H) {i j : Fin n} (hij : i ≠ j)
    (hx : x i = x j) : altTprod 𝕜 x = 0 := by
  have hcomp : x ∘ Equiv.swap i j = x := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp [Equiv.swap_apply_def, hki, hkj, hx]
  have hneg : altTprod 𝕜 x = -altTprod 𝕜 x := by
    calc altTprod 𝕜 x = altTprod 𝕜 (x ∘ Equiv.swap i j) := by rw [hcomp]
      _ = ((Equiv.Perm.sign (Equiv.swap i j) : ℤ) : 𝕜) • altTprod 𝕜 x :=
            altTprod_comp_perm x (Equiv.swap i j)
      _ = -altTprod 𝕜 x := by simp [Equiv.Perm.sign_swap hij]
  have h2 : (2 : 𝕜) • altTprod 𝕜 x = 0 := by rw [two_smul]; nth_rw 2 [hneg]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- `InnerProductSpace.symTprod` vanishes if any coordinate is zero. -/
theorem symTprod_coord_zero {n : ℕ} (x : Fin n → H) (i : Fin n) (hi : x i = 0) :
    symTprod 𝕜 x = 0 := by
  rw [symTprod_def, CompletedPiTensorHilbert.tprod_coord_zero x i hi, map_zero]

/-- `InnerProductSpace.altTprod` vanishes if any coordinate is zero. -/
theorem altTprod_coord_zero {n : ℕ} (x : Fin n → H) (i : Fin n) (hi : x i = 0) :
    altTprod 𝕜 x = 0 := by
  rw [altTprod_def, CompletedPiTensorHilbert.tprod_coord_zero x i hi, map_zero]

/-- Additivity of `InnerProductSpace.symTprod` in a single coordinate. -/
theorem symTprod_update_add {n : ℕ} (x : Fin n → H) (i : Fin n) (u v : H) :
    symTprod 𝕜 (Function.update x i (u + v)) =
      symTprod 𝕜 (Function.update x i u) + symTprod 𝕜 (Function.update x i v) := by
  rw [symTprod_def, CompletedPiTensorHilbert.tprod_update_add, map_add]; rfl

/-- Scalar homogeneity of `InnerProductSpace.symTprod` in a single coordinate. -/
theorem symTprod_update_smul {n : ℕ} (x : Fin n → H) (i : Fin n) (c : 𝕜) (v : H) :
    symTprod 𝕜 (Function.update x i (c • v)) = c • symTprod 𝕜 (Function.update x i v) := by
  rw [symTprod_def, CompletedPiTensorHilbert.tprod_update_smul, map_smul]; rfl

/-- Additivity of `InnerProductSpace.altTprod` in a single coordinate. -/
theorem altTprod_update_add {n : ℕ} (x : Fin n → H) (i : Fin n) (u v : H) :
    altTprod 𝕜 (Function.update x i (u + v)) =
      altTprod 𝕜 (Function.update x i u) + altTprod 𝕜 (Function.update x i v) := by
  rw [altTprod_def, CompletedPiTensorHilbert.tprod_update_add, map_add]; rfl

/-- Scalar homogeneity of `InnerProductSpace.altTprod` in a single coordinate. -/
theorem altTprod_update_smul {n : ℕ} (x : Fin n → H) (i : Fin n) (c : 𝕜) (v : H) :
    altTprod 𝕜 (Function.update x i (c • v)) = c • altTprod 𝕜 (Function.update x i v) := by
  rw [altTprod_def, CompletedPiTensorHilbert.tprod_update_smul, map_smul]; rfl

/-- Joint continuity of `InnerProductSpace.symTprod 𝕜`. -/
@[fun_prop]
theorem continuous_symTprod {n : ℕ} : Continuous (symTprod 𝕜 (H := H) (n := n)) :=
  (toSymProj 𝕜 H n).continuous.comp CompletedPiTensorHilbert.continuous_tprod

/-- Joint continuity of `InnerProductSpace.altTprod 𝕜`. -/
@[fun_prop]
theorem continuous_altTprod {n : ℕ} : Continuous (altTprod 𝕜 (H := H) (n := n)) :=
  (toAltProj 𝕜 H n).continuous.comp CompletedPiTensorHilbert.continuous_tprod

private lemma dense_span_proj_tprod {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {n : ℕ} (P : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H) →L[𝕜] E)
    (hsurj : Function.Surjective P) :
    Dense (Submodule.span 𝕜 (Set.range fun x : Fin n → H ↦
      P (CompletedPiTensorHilbert.tprod 𝕜 x)) : Set E) := by
  intro z; obtain ⟨w, rfl⟩ := hsurj z
  have hw := CompletedPiTensorHilbert.dense_span_tprod (𝕜 := 𝕜) (H := fun _ : Fin n ↦ H) w
  refine closure_mono ?_ (image_closure_subset_closure_image P.continuous ⟨w, hw, rfl⟩)
  rintro _ ⟨u, hu, rfl⟩
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hu
  · rintro _ ⟨x, rfl⟩; exact Submodule.subset_span ⟨x, rfl⟩
  · intro a b _ _ ha hb; change P (a + b) ∈ _; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; change P (c • a) ∈ _; rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- The linear span of symmetric pure tensors is dense in `SymTensorHilbert 𝕜 H n`. -/
theorem dense_span_symTprod {n : ℕ} : Dense (Submodule.span 𝕜
    (Set.range (symTprod 𝕜 (H := H) (n := n))) : Set (SymTensorHilbert 𝕜 H n)) :=
  dense_span_proj_tprod (toSymProj 𝕜 H n) fun z ↦ ⟨(z : _), toSymProj_coe z⟩

/-- The linear span of antisymmetric pure tensors is dense in `AltTensorHilbert 𝕜 H n`. -/
theorem dense_span_altTprod {n : ℕ} : Dense (Submodule.span 𝕜
    (Set.range (altTprod 𝕜 (H := H) (n := n))) : Set (AltTensorHilbert 𝕜 H n)) :=
  dense_span_proj_tprod (toAltProj 𝕜 H n) fun z ↦ ⟨(z : _), toAltProj_coe z⟩

/-- Two continuous linear maps out of `SymTensorHilbert 𝕜 H n` agree if they agree on all
symmetric pure tensors. -/
@[ext]
theorem sym_hom_ext {n : ℕ} {E : Type*} [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [T2Space E] {S T : SymTensorHilbert 𝕜 H n →L[𝕜] E}
    (h : ∀ x : Fin n → H, S (symTprod 𝕜 x) = T (symTprod 𝕜 x)) : S = T :=
  ContinuousLinearMap.ext fun z ↦ closure_minimal (fun _ hu ↦ Submodule.span_induction
    (fun _ ⟨x, hx⟩ ↦ hx ▸ h x) (by simp)
    (fun _ _ _ _ ha hb ↦ by change S _ = T _; rw [map_add, map_add, ha, hb])
    (fun _ _ _ ha ↦ by change S _ = T _; rw [map_smul, map_smul, ha]) hu)
    (isClosed_eq S.continuous T.continuous) (dense_span_symTprod z)

/-- Two continuous linear maps out of `AltTensorHilbert 𝕜 H n` agree if they agree on all
antisymmetric pure tensors. -/
@[ext]
theorem alt_hom_ext {n : ℕ} {E : Type*} [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [T2Space E] {S T : AltTensorHilbert 𝕜 H n →L[𝕜] E}
    (h : ∀ x : Fin n → H, S (altTprod 𝕜 x) = T (altTprod 𝕜 x)) : S = T :=
  ContinuousLinearMap.ext fun z ↦ closure_minimal (fun _ hu ↦ Submodule.span_induction
    (fun _ ⟨x, hx⟩ ↦ hx ▸ h x) (by simp)
    (fun _ _ _ _ ha hb ↦ by change S _ = T _; rw [map_add, map_add, ha, hb])
    (fun _ _ _ ha ↦ by change S _ = T _; rw [map_smul, map_smul, ha]) hu)
    (isClosed_eq S.continuous T.continuous) (dense_span_altTprod z)

/-- Inner-product extensionality on the left against symmetric pure tensors. -/
theorem ext_inner_symTprod_left {n : ℕ} {u v : SymTensorHilbert 𝕜 H n}
    (h : ∀ x : Fin n → H, ⟪symTprod 𝕜 x, u⟫_𝕜 = ⟪symTprod 𝕜 x, v⟫_𝕜) : u = v :=
  ext_inner_left 𝕜 fun w ↦ closure_minimal (fun _ hy ↦ Submodule.span_induction
    (fun _ ⟨x, hx⟩ ↦ hx ▸ h x) (by simp)
    (fun _ _ _ _ ha hb ↦ by
      simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [inner_add_left, inner_add_left, ha, hb])
    (fun _ _ _ ha ↦ by
      simp only [Set.mem_ofPred_eq] at ha ⊢; rw [inner_smul_left, inner_smul_left, ha]) hy)
    (isClosed_eq (by fun_prop : Continuous fun y : SymTensorHilbert 𝕜 H n ↦ ⟪y, u⟫_𝕜)
      (by fun_prop : Continuous fun y : SymTensorHilbert 𝕜 H n ↦ ⟪y, v⟫_𝕜))
    (dense_span_symTprod w)

/-- Inner-product extensionality on the right against symmetric pure tensors. -/
theorem ext_inner_symTprod_right {n : ℕ} {u v : SymTensorHilbert 𝕜 H n}
    (h : ∀ x : Fin n → H, ⟪u, symTprod 𝕜 x⟫_𝕜 = ⟪v, symTprod 𝕜 x⟫_𝕜) : u = v :=
  ext_inner_symTprod_left fun x ↦ by rw [← inner_conj_symm _ u, ← inner_conj_symm _ v, h x]

/-- Inner-product extensionality on the left against antisymmetric pure tensors. -/
theorem ext_inner_altTprod_left {n : ℕ} {u v : AltTensorHilbert 𝕜 H n}
    (h : ∀ x : Fin n → H, ⟪altTprod 𝕜 x, u⟫_𝕜 = ⟪altTprod 𝕜 x, v⟫_𝕜) : u = v :=
  ext_inner_left 𝕜 fun w ↦ closure_minimal (fun _ hy ↦ Submodule.span_induction
    (fun _ ⟨x, hx⟩ ↦ hx ▸ h x) (by simp)
    (fun _ _ _ _ ha hb ↦ by
      simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [inner_add_left, inner_add_left, ha, hb])
    (fun _ _ _ ha ↦ by
      simp only [Set.mem_ofPred_eq] at ha ⊢; rw [inner_smul_left, inner_smul_left, ha]) hy)
    (isClosed_eq (by fun_prop : Continuous fun y : AltTensorHilbert 𝕜 H n ↦ ⟪y, u⟫_𝕜)
      (by fun_prop : Continuous fun y : AltTensorHilbert 𝕜 H n ↦ ⟪y, v⟫_𝕜))
    (dense_span_altTprod w)

/-- Inner-product extensionality on the right against antisymmetric pure tensors. -/
theorem ext_inner_altTprod_right {n : ℕ} {u v : AltTensorHilbert 𝕜 H n}
    (h : ∀ x : Fin n → H, ⟪u, altTprod 𝕜 x⟫_𝕜 = ⟪v, altTprod 𝕜 x⟫_𝕜) : u = v :=
  ext_inner_altTprod_left fun x ↦ by rw [← inner_conj_symm _ u, ← inner_conj_symm _ v, h x]

/-- Permanent inner-product formula for symmetric pure tensors. -/
theorem inner_symTprod_symTprod {n : ℕ} (x y : Fin n → H) :
    ⟪symTprod 𝕜 x, symTprod 𝕜 y⟫_𝕜 =
      ((n.factorial : 𝕜)⁻¹) * ∑ σ : Equiv.Perm (Fin n), ∏ r, ⟪x r, y (σ r)⟫_𝕜 := by
  change ⟪symProj 𝕜 H n (CompletedPiTensorHilbert.tprod 𝕜 x),
    symProj 𝕜 H n (CompletedPiTensorHilbert.tprod 𝕜 y)⟫_𝕜 = _
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_symProj]
  change ⟪CompletedPiTensorHilbert.tprod 𝕜 x,
    (symProj 𝕜 H n ∘L symProj 𝕜 H n) (CompletedPiTensorHilbert.tprod 𝕜 y)⟫_𝕜 = _
  rw [symProj_comp_symProj, symProj_tprod, inner_smul_right, inner_sum]
  congr 1; exact Finset.sum_congr rfl fun σ _ ↦ CompletedPiTensorHilbert.inner_tprod_tprod _ _

/-- Determinant inner-product formula for antisymmetric pure tensors. -/
theorem inner_altTprod_altTprod {n : ℕ} (x y : Fin n → H) :
    ⟪altTprod 𝕜 x, altTprod 𝕜 y⟫_𝕜 =
      ((n.factorial : 𝕜)⁻¹) * ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ r, ⟪x r, y (σ r)⟫_𝕜 := by
  change ⟪altProj 𝕜 H n (CompletedPiTensorHilbert.tprod 𝕜 x),
    altProj 𝕜 H n (CompletedPiTensorHilbert.tprod 𝕜 y)⟫_𝕜 = _
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_altProj]
  change ⟪CompletedPiTensorHilbert.tprod 𝕜 x,
    (altProj 𝕜 H n ∘L altProj 𝕜 H n) (CompletedPiTensorHilbert.tprod 𝕜 y)⟫_𝕜 = _
  rw [altProj_comp_altProj, altProj_tprod, inner_smul_right, inner_sum]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [inner_smul_right, CompletedPiTensorHilbert.inner_tprod_tprod]; rfl

/-- Norm upper bound for symmetric pure tensors. -/
theorem norm_symTprod_le {n : ℕ} (x : Fin n → H) : ‖symTprod 𝕜 x‖ ≤ ∏ r, ‖x r‖ := by
  rw [symTprod_def]; exact (ContinuousLinearMap.le_opNorm _ _).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) (norm_toSymProj_le n)).trans_eq
      (CompletedPiTensorHilbert.norm_tprod x)

/-- Norm upper bound for antisymmetric pure tensors. -/
theorem norm_altTprod_le {n : ℕ} (x : Fin n → H) : ‖altTprod 𝕜 x‖ ≤ ∏ r, ‖x r‖ := by
  rw [altTprod_def]; exact (ContinuousLinearMap.le_opNorm _ _).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) (norm_toAltProj_le n)).trans_eq
      (CompletedPiTensorHilbert.norm_tprod x)

/-- Exact norm of a constant symmetric pure tensor `symTprod 𝕜 (fun _ ↦ x)`. -/
theorem norm_symTprod_const {n : ℕ} (x : H) : ‖symTprod 𝕜 (fun _ : Fin n ↦ x)‖ = ‖x‖ ^ n := by
  have hcoe : (symTprod 𝕜 (fun _ : Fin n ↦ x) :
      CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) =
      CompletedPiTensorHilbert.tprod 𝕜 (fun _ : Fin n ↦ x) := by
    rw [coe_symTprod, symProj_tprod]
    exact inv_factorial_smul_card (𝕜 := 𝕜) n (CompletedPiTensorHilbert.tprod 𝕜 (fun _ ↦ x))
  calc ‖symTprod 𝕜 (fun _ : Fin n ↦ x)‖
      = ‖(symTprod 𝕜 (fun _ : Fin n ↦ x) : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H))‖ := rfl
    _ = ‖CompletedPiTensorHilbert.tprod 𝕜 (fun _ : Fin n ↦ x)‖ := by rw [hcoe]
    _ = ‖x‖ ^ n := by rw [CompletedPiTensorHilbert.norm_tprod]; simp

private lemma prod_inner_orthonormal {ι : Type*} [DecidableEq ι] {e : ι → H}
    (he : Orthonormal 𝕜 e) {n : ℕ} (a b : Fin n → ι) (σ : Equiv.Perm (Fin n)) :
    ∏ r : Fin n, ⟪e (a r), e (b (σ r))⟫_𝕜 = if ∀ r, a r = b (σ r) then (1 : 𝕜) else 0 := by
  classical
  have hfac : ∀ r, ⟪e (a r), e (b (σ r))⟫_𝕜 = if a r = b (σ r) then (1 : 𝕜) else 0 := fun r ↦
    orthonormal_iff_ite.mp he (a r) (b (σ r))
  simp_rw [hfac]; split_ifs with h
  · exact Finset.prod_eq_one fun r _ ↦ ite_eq_left_iff.mpr fun hr ↦ absurd (h r) hr
  · push Not at h; obtain ⟨r, hr⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right_iff.mpr fun hc ↦ absurd hc hr)

private lemma filter_perm_eq_singleton {ι : Type*} {n : ℕ} {a : Fin n → ι}
    [DecidablePred fun σ : Equiv.Perm (Fin n) ↦ ∀ r, a r = a (σ r)]
    (ha : Function.Injective a) :
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ∀ r, a r = a (σ r)) = {1} := by
  ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h ↦ Equiv.ext fun r ↦ (ha (h r)).symm, fun h r ↦ by simp [h]⟩

/-- Inner product of symmetric pure tensors formed from an orthonormal family. -/
theorem inner_symTprod_orthonormal {ι : Type*} [DecidableEq ι] {e : ι → H}
    (he : Orthonormal 𝕜 e) {n : ℕ} (a b : Fin n → ι) :
    ⟪symTprod 𝕜 (fun r ↦ e (a r)), symTprod 𝕜 (fun r ↦ e (b r))⟫_𝕜 = ((n.factorial : 𝕜)⁻¹) *
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ r, a r = b (σ r)).card : 𝕜) := by
  rw [inner_symTprod_symTprod]; congr 1
  simp_rw [prod_inner_orthonormal he a b]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Squared norm of a symmetric pure tensor formed from an orthonormal family. -/
theorem norm_symTprod_orthonormal_sq {ι : Type*} [DecidableEq ι] {e : ι → H}
    (he : Orthonormal 𝕜 e) {n : ℕ} (a : Fin n → ι) :
    ‖symTprod 𝕜 (fun r ↦ e (a r))‖ ^ 2 = ((n.factorial : ℝ)⁻¹) *
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ r, a r = a (σ r)).card : ℝ) := by
  have hre : ‖symTprod 𝕜 (fun r ↦ e (a r))‖ ^ 2 =
      RCLike.re ⟪symTprod 𝕜 (fun r ↦ e (a r)), symTprod 𝕜 (fun r ↦ e (a r))⟫_𝕜 :=
    (inner_self_eq_norm_sq _).symm
  rw [hre, inner_symTprod_orthonormal he a a, show ((n.factorial : 𝕜)⁻¹) *
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ r, a r = a (σ r)).card : 𝕜) =
    RCLike.ofReal (((n.factorial : ℝ)⁻¹) *
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ r, a r = a (σ r)).card : ℝ)) by simp,
    RCLike.ofReal_re]

/-- Exact norm of an injective symmetric pure tensor formed from an orthonormal family. -/
theorem norm_symTprod_orthonormal_injective {ι : Type*} {e : ι → H}
    (he : Orthonormal 𝕜 e) {n : ℕ} {a : Fin n → ι} (ha : Function.Injective a) :
    ‖symTprod 𝕜 (fun r ↦ e (a r))‖ = (Real.sqrt (n.factorial : ℝ))⁻¹ := by
  classical
  have hsq : ‖symTprod 𝕜 (fun r ↦ e (a r))‖ ^ 2 = (n.factorial : ℝ)⁻¹ := by
    rw [norm_symTprod_orthonormal_sq he a, filter_perm_eq_singleton ha,
      Finset.card_singleton, Nat.cast_one, mul_one]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hsq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Inner product of antisymmetric pure tensors formed from an orthonormal family. -/
theorem inner_altTprod_orthonormal {ι : Type*} [DecidableEq ι] {e : ι → H}
    (he : Orthonormal 𝕜 e) {n : ℕ} (a b : Fin n → ι) :
    ⟪altTprod 𝕜 (fun r ↦ e (a r)), altTprod 𝕜 (fun r ↦ e (b r))⟫_𝕜 = ((n.factorial : 𝕜)⁻¹) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ∀ r, a r = b (σ r)),
        ((Equiv.Perm.sign σ : ℤ) : 𝕜) := by
  rw [inner_altTprod_altTprod]; congr 1
  simp_rw [prod_inner_orthonormal he a b, mul_ite, mul_one, mul_zero]; rw [← Finset.sum_filter]

/-- Self-inner product of an injective antisymmetric pure tensor formed from an orthonormal
family. -/
theorem inner_altTprod_orthonormal_injective {ι : Type*} {e : ι → H}
    (he : Orthonormal 𝕜 e) {n : ℕ} {a : Fin n → ι} (ha : Function.Injective a) :
    ⟪altTprod 𝕜 (fun r ↦ e (a r)), altTprod 𝕜 (fun r ↦ e (a r))⟫_𝕜 = (n.factorial : 𝕜)⁻¹ := by
  classical
  rw [inner_altTprod_orthonormal he a a, filter_perm_eq_singleton ha, Finset.sum_singleton]; simp

/-- Exact norm of an injective antisymmetric pure tensor formed from an orthonormal family. -/
theorem norm_altTprod_orthonormal_injective {ι : Type*} {e : ι → H}
    (he : Orthonormal 𝕜 e) {n : ℕ} {a : Fin n → ι} (ha : Function.Injective a) :
    ‖altTprod 𝕜 (fun r ↦ e (a r))‖ = (Real.sqrt (n.factorial : ℝ))⁻¹ := by
  have hre : ‖altTprod 𝕜 (fun r ↦ e (a r))‖ ^ 2 =
      RCLike.re ⟪altTprod 𝕜 (fun r ↦ e (a r)), altTprod 𝕜 (fun r ↦ e (a r))⟫_𝕜 :=
    (inner_self_eq_norm_sq _).symm
  have hsq : ‖altTprod 𝕜 (fun r ↦ e (a r))‖ ^ 2 = (n.factorial : ℝ)⁻¹ := by
    rw [hre, inner_altTprod_orthonormal_injective he ha,
      show (n.factorial : 𝕜)⁻¹ = RCLike.ofReal (n.factorial : ℝ)⁻¹ by simp, RCLike.ofReal_re]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hsq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

end SymAltSpaces

/-! ### 4. Symmetric and Antisymmetric Tensor Product Operators -/

section TensorOperators

variable {𝕜 H K L : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
  [NormedAddCommGroup L] [InnerProductSpace 𝕜 L]

/-- Symmetrized average of factorwise tensor product operators on `CompletedPiTensorHilbert`. -/
@[no_expose] def symAvgOp {n : ℕ} (A : Fin n → (H →L[𝕜] K)) :
    CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H) →L[𝕜]
      CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ K) :=
  ((n.factorial : 𝕜)⁻¹) • ∑ π : Equiv.Perm (Fin n),
    CompletedPiTensorHilbert.mapL (fun r ↦ A (π r))

/-- Unfolding identity for `InnerProductSpace.symAvgOp`. -/
theorem symAvgOp_def {n : ℕ} (A : Fin n → (H →L[𝕜] K)) :
    symAvgOp A = ((n.factorial : 𝕜)⁻¹) • ∑ π : Equiv.Perm (Fin n),
      CompletedPiTensorHilbert.mapL (fun r ↦ A (π r)) := by rfl

/-- Action of `InnerProductSpace.symAvgOp` on a pure tensor. -/
theorem symAvgOp_tprod {n : ℕ} (A : Fin n → (H →L[𝕜] K)) (x : Fin n → H) :
    symAvgOp A (CompletedPiTensorHilbert.tprod 𝕜 x) = ((n.factorial : 𝕜)⁻¹) •
      ∑ π : Equiv.Perm (Fin n), CompletedPiTensorHilbert.tprod 𝕜 (fun r ↦ A (π r) (x r)) := by
  rw [symAvgOp_def, smul_apply, sum_apply]; congr 1
  exact Finset.sum_congr rfl fun π _ ↦ CompletedPiTensorHilbert.mapL_tprod _ _

/-- Operator-norm upper bound for `InnerProductSpace.symAvgOp`. -/
theorem norm_symAvgOp_le {n : ℕ} (A : Fin n → (H →L[𝕜] K)) : ‖symAvgOp A‖ ≤ ∏ r, ‖A r‖ := by
  rw [symAvgOp_def]
  exact norm_inv_factorial_smul_sum_le fun π ↦
    (CompletedPiTensorHilbert.norm_mapL_le _).trans_eq (Fintype.prod_equiv π _ _ fun _ ↦ rfl)

/-- `InnerProductSpace.symAvgOp` commutes with permutation operators. -/
theorem permOp_comp_symAvgOp {n : ℕ} (A : Fin n → (H →L[𝕜] K)) (σ : Equiv.Perm (Fin n)) :
    permOp 𝕜 K σ ∘L symAvgOp A = symAvgOp A ∘L permOp 𝕜 H σ := by
  rw [symAvgOp_def, ContinuousLinearMap.comp_smul, clm_comp_sum,
    ContinuousLinearMap.smul_comp, clm_sum_comp]
  congr 1; exact Fintype.sum_equiv (Equiv.mulRight σ.symm) _ _ fun π ↦ permOp_comp_mapL _ σ

/-- `InnerProductSpace.symAvgOp` commutes with `InnerProductSpace.symProj`. -/
theorem symProj_comp_symAvgOp {n : ℕ} (A : Fin n → (H →L[𝕜] K)) :
    symProj 𝕜 K n ∘L symAvgOp A = symAvgOp A ∘L symProj 𝕜 H n := by
  rw [symProj_def, symProj_def, ContinuousLinearMap.smul_comp, clm_sum_comp,
    ContinuousLinearMap.comp_smul, clm_comp_sum]
  congr 1; exact Finset.sum_congr rfl fun σ _ ↦ permOp_comp_symAvgOp A σ

/-- `InnerProductSpace.symAvgOp` commutes with `InnerProductSpace.altProj`. -/
theorem altProj_comp_symAvgOp {n : ℕ} (A : Fin n → (H →L[𝕜] K)) :
    altProj 𝕜 K n ∘L symAvgOp A = symAvgOp A ∘L altProj 𝕜 H n := by
  rw [altProj_def, altProj_def, ContinuousLinearMap.smul_comp, clm_sum_comp,
    ContinuousLinearMap.comp_smul, clm_comp_sum]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, permOp_comp_symAvgOp A σ]

/-- `InnerProductSpace.symAvgOp` preserves `InnerProductSpace.symSubspace`. -/
theorem symAvgOp_mem_symSubspace {n : ℕ} (A : Fin n → (H →L[𝕜] K))
    (z : SymTensorHilbert 𝕜 H n) :
    symAvgOp A (z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) ∈ symSubspace 𝕜 K n := by
  rw [mem_symSubspace_iff]
  calc symProj 𝕜 K n (symAvgOp A (z : _)) = (symProj 𝕜 K n ∘L symAvgOp A) (z : _) := rfl
    _ = symAvgOp A (symProj 𝕜 H n (z : _)) := by rw [symProj_comp_symAvgOp]; rfl
    _ = symAvgOp A (z : _) := by rw [mem_symSubspace_iff.mp z.2]

/-- `InnerProductSpace.symAvgOp` preserves `InnerProductSpace.altSubspace`. -/
theorem symAvgOp_mem_altSubspace {n : ℕ} (A : Fin n → (H →L[𝕜] K))
    (z : AltTensorHilbert 𝕜 H n) :
    symAvgOp A (z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) ∈ altSubspace 𝕜 K n := by
  rw [mem_altSubspace_iff]
  calc altProj 𝕜 K n (symAvgOp A (z : _)) = (altProj 𝕜 K n ∘L symAvgOp A) (z : _) := rfl
    _ = symAvgOp A (altProj 𝕜 H n (z : _)) := by rw [altProj_comp_symAvgOp]; rfl
    _ = symAvgOp A (z : _) := by rw [mem_altSubspace_iff.mp z.2]

/-- Bounded symmetric tensor product operator on `SymTensorHilbert` induced by `A`. -/
@[no_expose] def symTensorOp {n : ℕ} (A : Fin n → (H →L[𝕜] K)) :
    SymTensorHilbert 𝕜 H n →L[𝕜] SymTensorHilbert 𝕜 K n :=
  (symAvgOp A ∘L (symSubspace 𝕜 H n).subtypeL).codRestrict (symSubspace 𝕜 K n)
    (symAvgOp_mem_symSubspace A)

/-- Bounded antisymmetric tensor product operator on `AltTensorHilbert` induced by `A`. -/
@[no_expose] def altTensorOp {n : ℕ} (A : Fin n → (H →L[𝕜] K)) :
    AltTensorHilbert 𝕜 H n →L[𝕜] AltTensorHilbert 𝕜 K n :=
  (symAvgOp A ∘L (altSubspace 𝕜 H n).subtypeL).codRestrict (altSubspace 𝕜 K n)
    (symAvgOp_mem_altSubspace A)

/-- Unfolding identity for `InnerProductSpace.symTensorOp`. -/
theorem symTensorOp_def {n : ℕ} (A : Fin n → (H →L[𝕜] K)) :
    symTensorOp A = (symAvgOp A ∘L (symSubspace 𝕜 H n).subtypeL).codRestrict
      (symSubspace 𝕜 K n) (symAvgOp_mem_symSubspace A) := by rfl

/-- Unfolding identity for `InnerProductSpace.altTensorOp`. -/
theorem altTensorOp_def {n : ℕ} (A : Fin n → (H →L[𝕜] K)) :
    altTensorOp A = (symAvgOp A ∘L (altSubspace 𝕜 H n).subtypeL).codRestrict
      (altSubspace 𝕜 K n) (symAvgOp_mem_altSubspace A) := by rfl

/-- Coercion of `InnerProductSpace.symTensorOp` to `CompletedPiTensorHilbert`. -/
@[simp]
theorem coe_symTensorOp {n : ℕ} (A : Fin n → (H →L[𝕜] K)) (z : SymTensorHilbert 𝕜 H n) :
    (symTensorOp A z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ K)) =
      symAvgOp A (z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) := by rfl

/-- Coercion of `InnerProductSpace.altTensorOp` to `CompletedPiTensorHilbert`. -/
@[simp]
theorem coe_altTensorOp {n : ℕ} (A : Fin n → (H →L[𝕜] K)) (z : AltTensorHilbert 𝕜 H n) :
    (altTensorOp A z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ K)) =
      symAvgOp A (z : CompletedPiTensorHilbert 𝕜 (fun _ : Fin n ↦ H)) := by rfl

/-- Action of `InnerProductSpace.symTensorOp` on a symmetric pure tensor. -/
@[simp]
theorem symTensorOp_symTprod {n : ℕ} (A : Fin n → (H →L[𝕜] K)) (x : Fin n → H) :
    symTensorOp A (symTprod 𝕜 x) =
      ((n.factorial : 𝕜)⁻¹) • ∑ π : Equiv.Perm (Fin n), symTprod 𝕜 (fun r ↦ A (π r) (x r)) := by
  ext1
  rw [coe_symTensorOp, coe_symTprod, Submodule.coe_smul, Submodule.coe_sum]
  simp only [coe_symTprod]
  calc symAvgOp A (symProj 𝕜 H n (CompletedPiTensorHilbert.tprod 𝕜 x))
      = symProj 𝕜 K n (symAvgOp A (CompletedPiTensorHilbert.tprod 𝕜 x)) :=
          DFunLike.congr_fun (symProj_comp_symAvgOp A).symm _
    _ = ((n.factorial : 𝕜)⁻¹) • ∑ π : Equiv.Perm (Fin n),
          symProj 𝕜 K n (CompletedPiTensorHilbert.tprod 𝕜 (fun r ↦ A (π r) (x r))) := by
          rw [symAvgOp_tprod, map_smul, map_sum]

/-- Action of `InnerProductSpace.altTensorOp` on an antisymmetric pure tensor. -/
@[simp]
theorem altTensorOp_altTprod {n : ℕ} (A : Fin n → (H →L[𝕜] K)) (x : Fin n → H) :
    altTensorOp A (altTprod 𝕜 x) =
      ((n.factorial : 𝕜)⁻¹) • ∑ π : Equiv.Perm (Fin n), altTprod 𝕜 (fun r ↦ A (π r) (x r)) := by
  ext1
  rw [coe_altTensorOp, coe_altTprod, Submodule.coe_smul, Submodule.coe_sum]
  simp only [coe_altTprod]
  calc symAvgOp A (altProj 𝕜 H n (CompletedPiTensorHilbert.tprod 𝕜 x))
      = altProj 𝕜 K n (symAvgOp A (CompletedPiTensorHilbert.tprod 𝕜 x)) :=
          DFunLike.congr_fun (altProj_comp_symAvgOp A).symm _
    _ = ((n.factorial : 𝕜)⁻¹) • ∑ π : Equiv.Perm (Fin n),
          altProj 𝕜 K n (CompletedPiTensorHilbert.tprod 𝕜 (fun r ↦ A (π r) (x r))) := by
          rw [symAvgOp_tprod, map_smul, map_sum]

/-- Action of `InnerProductSpace.symTensorOp` on a constant symmetric pure tensor. -/
theorem symTensorOp_symTprod_const {n : ℕ} (A : Fin n → (H →L[𝕜] K)) (x : H) :
    symTensorOp A (symTprod 𝕜 (fun _ ↦ x)) = symTprod 𝕜 (fun r ↦ A r x) := by
  have hc : ∀ π : Equiv.Perm (Fin n),
      symTprod 𝕜 (fun r ↦ A (π r) x) = symTprod 𝕜 (fun r ↦ A r x) := fun π ↦
    symTprod_comp_perm (fun r ↦ A r x) π
  rw [symTensorOp_symTprod, Finset.sum_congr rfl fun π _ ↦ hc π, inv_factorial_smul_card]

/-- Operator-norm upper bound for `InnerProductSpace.symTensorOp`. -/
theorem norm_symTensorOp_le {n : ℕ} (A : Fin n → (H →L[𝕜] K)) : ‖symTensorOp A‖ ≤ ∏ r, ‖A r‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) fun z ↦
    (ContinuousLinearMap.le_opNorm (symAvgOp A) (z : _)).trans
      (mul_le_mul_of_nonneg_right (norm_symAvgOp_le A) (norm_nonneg _))

/-- Operator-norm upper bound for `InnerProductSpace.altTensorOp`. -/
theorem norm_altTensorOp_le {n : ℕ} (A : Fin n → (H →L[𝕜] K)) : ‖altTensorOp A‖ ≤ ∏ r, ‖A r‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) fun z ↦
    (ContinuousLinearMap.le_opNorm (symAvgOp A) (z : _)).trans
      (mul_le_mul_of_nonneg_right (norm_symAvgOp_le A) (norm_nonneg _))

/-- `InnerProductSpace.symTensorOp` sends the constant identity family to the identity. -/
@[simp]
theorem symTensorOp_id {n : ℕ} :
    symTensorOp (fun _ : Fin n ↦ ContinuousLinearMap.id 𝕜 H) =
      ContinuousLinearMap.id 𝕜 (SymTensorHilbert 𝕜 H n) :=
  sym_hom_ext fun x ↦ by
    rw [symTensorOp_symTprod, ContinuousLinearMap.id_apply]; exact inv_factorial_smul_card n _

/-- `InnerProductSpace.altTensorOp` sends the constant identity family to the identity. -/
@[simp]
theorem altTensorOp_id {n : ℕ} :
    altTensorOp (fun _ : Fin n ↦ ContinuousLinearMap.id 𝕜 H) =
      ContinuousLinearMap.id 𝕜 (AltTensorHilbert 𝕜 H n) :=
  alt_hom_ext fun x ↦ by
    rw [altTensorOp_altTprod, ContinuousLinearMap.id_apply]; exact inv_factorial_smul_card n _

private lemma symAvgOp_comp_const {n : ℕ} (A : Fin n → (K →L[𝕜] L)) (B : H →L[𝕜] K) :
    symAvgOp (fun r ↦ A r ∘L B) = symAvgOp A ∘L CompletedPiTensorHilbert.mapL (fun _ ↦ B) := by
  rw [symAvgOp_def, symAvgOp_def, ContinuousLinearMap.smul_comp, clm_sum_comp]
  congr 1; exact Finset.sum_congr rfl fun π _ ↦ CompletedPiTensorHilbert.mapL_comp _ _

private lemma symAvgOp_const_comp {n : ℕ} (B : K →L[𝕜] L) (A : Fin n → (H →L[𝕜] K)) :
    symAvgOp (fun r ↦ B ∘L A r) = CompletedPiTensorHilbert.mapL (fun _ ↦ B) ∘L symAvgOp A := by
  rw [symAvgOp_def, symAvgOp_def, ContinuousLinearMap.comp_smul, clm_comp_sum]
  congr 1; exact Finset.sum_congr rfl fun π _ ↦ CompletedPiTensorHilbert.mapL_comp _ _

private lemma symAvgOp_const {n : ℕ} (B : H →L[𝕜] K) :
    symAvgOp (fun _ : Fin n ↦ B) = CompletedPiTensorHilbert.mapL (fun _ ↦ B) := by
  rw [symAvgOp_def]; exact inv_factorial_smul_card n _

/-- Right composition of `InnerProductSpace.symTensorOp` with a constant operator. -/
theorem symTensorOp_comp_const {n : ℕ} (A : Fin n → (K →L[𝕜] L)) (B : H →L[𝕜] K) :
    symTensorOp (fun r ↦ A r ∘L B) = symTensorOp A ∘L symTensorOp (fun _ ↦ B) :=
  ContinuousLinearMap.ext fun z ↦ Subtype.ext <| by
    rw [coe_symTensorOp, ContinuousLinearMap.comp_apply, coe_symTensorOp, coe_symTensorOp,
      symAvgOp_comp_const, ← symAvgOp_const B]; rfl

/-- Left composition of `InnerProductSpace.symTensorOp` with a constant operator. -/
theorem symTensorOp_const_comp {n : ℕ} (B : K →L[𝕜] L) (A : Fin n → (H →L[𝕜] K)) :
    symTensorOp (fun r ↦ B ∘L A r) = symTensorOp (fun _ ↦ B) ∘L symTensorOp A :=
  ContinuousLinearMap.ext fun z ↦ Subtype.ext <| by
    rw [coe_symTensorOp, ContinuousLinearMap.comp_apply, coe_symTensorOp, coe_symTensorOp,
      symAvgOp_const_comp, ← symAvgOp_const B]; rfl

/-- Composition of two constant `InnerProductSpace.symTensorOp` operators. -/
theorem symTensorOp_const_comp_const {n : ℕ} (S : K →L[𝕜] L) (T : H →L[𝕜] K) :
    symTensorOp (fun _ : Fin n ↦ S ∘L T) =
      symTensorOp (fun _ : Fin n ↦ S) ∘L symTensorOp (fun _ : Fin n ↦ T) :=
  symTensorOp_comp_const (fun _ ↦ S) T

/-- Right composition of `InnerProductSpace.altTensorOp` with a constant operator. -/
theorem altTensorOp_comp_const {n : ℕ} (A : Fin n → (K →L[𝕜] L)) (B : H →L[𝕜] K) :
    altTensorOp (fun r ↦ A r ∘L B) = altTensorOp A ∘L altTensorOp (fun _ ↦ B) :=
  ContinuousLinearMap.ext fun z ↦ Subtype.ext <| by
    rw [coe_altTensorOp, ContinuousLinearMap.comp_apply, coe_altTensorOp, coe_altTensorOp,
      symAvgOp_comp_const, ← symAvgOp_const B]; rfl

/-- Left composition of `InnerProductSpace.altTensorOp` with a constant operator. -/
theorem altTensorOp_const_comp {n : ℕ} (B : K →L[𝕜] L) (A : Fin n → (H →L[𝕜] K)) :
    altTensorOp (fun r ↦ B ∘L A r) = altTensorOp (fun _ ↦ B) ∘L altTensorOp A :=
  ContinuousLinearMap.ext fun z ↦ Subtype.ext <| by
    rw [coe_altTensorOp, ContinuousLinearMap.comp_apply, coe_altTensorOp, coe_altTensorOp,
      symAvgOp_const_comp, ← symAvgOp_const B]; rfl

/-- Composition of two constant `InnerProductSpace.altTensorOp` operators. -/
theorem altTensorOp_const_comp_const {n : ℕ} (S : K →L[𝕜] L) (T : H →L[𝕜] K) :
    altTensorOp (fun _ : Fin n ↦ S ∘L T) =
      altTensorOp (fun _ : Fin n ↦ S) ∘L altTensorOp (fun _ : Fin n ↦ T) :=
  altTensorOp_comp_const (fun _ ↦ S) T

private lemma symAvgOp_perm {n : ℕ} (A : Fin n → (H →L[𝕜] K)) (σ : Equiv.Perm (Fin n)) :
    symAvgOp (A ∘ σ) = symAvgOp A := by
  rw [symAvgOp_def, symAvgOp_def]; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl

/-- `InnerProductSpace.symTensorOp` is invariant under permuting the operator tuple. -/
theorem symTensorOp_perm {n : ℕ} (A : Fin n → (H →L[𝕜] K)) (σ : Equiv.Perm (Fin n)) :
    symTensorOp (A ∘ σ) = symTensorOp A :=
  ContinuousLinearMap.ext fun z ↦ Subtype.ext <| by
    rw [coe_symTensorOp, coe_symTensorOp, symAvgOp_perm]

/-- `InnerProductSpace.altTensorOp` is invariant under permuting the operator tuple. -/
theorem altTensorOp_perm {n : ℕ} (A : Fin n → (H →L[𝕜] K)) (σ : Equiv.Perm (Fin n)) :
    altTensorOp (A ∘ σ) = altTensorOp A :=
  ContinuousLinearMap.ext fun z ↦ Subtype.ext <| by
    rw [coe_altTensorOp, coe_altTensorOp, symAvgOp_perm]

private lemma norm_symAvgOp_sub_symAvgOp_le {n : ℕ} (A B : Fin n → (H →L[𝕜] K)) :
    ‖symAvgOp A - symAvgOp B‖ ≤
      ∑ i, ‖A i - B i‖ * ∏ j ∈ Finset.univ.erase i, max ‖A j‖ ‖B j‖ := by
  rw [symAvgOp_def, symAvgOp_def, ← smul_sub, ← Finset.sum_sub_distrib]
  refine norm_inv_factorial_smul_sum_le fun π ↦
    (CompletedPiTensorHilbert.norm_mapL_sub_mapL_le _ _).trans_eq ?_
  refine Fintype.sum_equiv π _ _ fun r ↦ ?_; congr 1
  refine Finset.prod_bij (fun j _ ↦ π j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ π.injective h)
    (fun k hk ↦ ⟨π.symm k, ?_, by simp⟩) (fun _ _ ↦ rfl)
  · rw [Finset.mem_erase] at hj ⊢; exact ⟨fun h ↦ hj.1 (π.injective h), Finset.mem_univ _⟩
  · rw [Finset.mem_erase] at hk ⊢; exact ⟨fun h ↦ hk.1 (π.symm_apply_eq.mp h), Finset.mem_univ _⟩

/-- Telescoping operator-norm difference bound for `InnerProductSpace.symTensorOp`. -/
theorem norm_symTensorOp_sub_symTensorOp_le {n : ℕ} (A B : Fin n → (H →L[𝕜] K)) :
    ‖symTensorOp A - symTensorOp B‖ ≤
      ∑ i, ‖A i - B i‖ * ∏ j ∈ Finset.univ.erase i, max ‖A j‖ ‖B j‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ le_trans (norm_nonneg _) (le_max_left _ _))) fun z ↦
    (ContinuousLinearMap.le_opNorm (symAvgOp A - symAvgOp B) (z : _)).trans
      (mul_le_mul_of_nonneg_right (norm_symAvgOp_sub_symAvgOp_le A B) (norm_nonneg _))

/-- Telescoping operator-norm difference bound for `InnerProductSpace.altTensorOp`. -/
theorem norm_altTensorOp_sub_altTensorOp_le {n : ℕ} (A B : Fin n → (H →L[𝕜] K)) :
    ‖altTensorOp A - altTensorOp B‖ ≤
      ∑ i, ‖A i - B i‖ * ∏ j ∈ Finset.univ.erase i, max ‖A j‖ ‖B j‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ le_trans (norm_nonneg _) (le_max_left _ _))) fun z ↦
    (ContinuousLinearMap.le_opNorm (symAvgOp A - symAvgOp B) (z : _)).trans
      (mul_le_mul_of_nonneg_right (norm_symAvgOp_sub_symAvgOp_le A B) (norm_nonneg _))

private lemma adjoint_symAvgOp [CompleteSpace H] [CompleteSpace K] {n : ℕ}
    (A : Fin n → (H →L[𝕜] K)) : (symAvgOp A)† = symAvgOp (fun r ↦ (A r)†) := by
  refine CompletedPiTensorHilbert.hom_ext fun y ↦
    CompletedPiTensorHilbert.ext_inner_tprod_left fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, symAvgOp_def, symAvgOp_def, smul_apply, smul_apply,
    sum_apply, sum_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  simp only [starRingEnd_apply, star_inv₀, star_natCast]
  congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [← CompletedPiTensorHilbert.adjoint_mapL, ContinuousLinearMap.adjoint_inner_right]

/-- Hilbert adjoint of `InnerProductSpace.symTensorOp`. -/
@[simp]
theorem adjoint_symTensorOp [CompleteSpace H] [CompleteSpace K] {n : ℕ}
    (A : Fin n → (H →L[𝕜] K)) : (symTensorOp A)† = symTensorOp (fun r ↦ (A r)†) :=
  ContinuousLinearMap.ext fun y ↦ ext_inner_left 𝕜 fun x ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (ContinuousLinearMap.adjoint_inner_right (symAvgOp A) (x : _) (y : _)).symm.trans
      (by rw [adjoint_symAvgOp]; rfl)

/-- Hilbert adjoint of `InnerProductSpace.altTensorOp`. -/
@[simp]
theorem adjoint_altTensorOp [CompleteSpace H] [CompleteSpace K] {n : ℕ}
    (A : Fin n → (H →L[𝕜] K)) : (altTensorOp A)† = altTensorOp (fun r ↦ (A r)†) :=
  ContinuousLinearMap.ext fun y ↦ ext_inner_left 𝕜 fun x ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (ContinuousLinearMap.adjoint_inner_right (symAvgOp A) (x : _) (y : _)).symm.trans
      (by rw [adjoint_symAvgOp]; rfl)

end TensorOperators

/-! ### 5. General Symmetric Tensor Norm Lower Bound and Concrete Witness -/

section NormLowerBound

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

private def symDecompEquiv (m : ℕ) (k : Fin (m + 1)) :
    Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.inv _)).trans
    (Equiv.Perm.decomposeFin.symm.trans ((Equiv.inv _).trans (Equiv.mulLeft (Equiv.swap 0 k))))

private lemma symDecompEquiv_apply_self {m : ℕ} (k i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    symDecompEquiv m k (i, τ) i = k := by
  dsimp [symDecompEquiv]
  let d := Equiv.Perm.decomposeFin.symm (i, τ⁻¹)
  have hdi : d⁻¹ i = 0 := d.symm_apply_eq.mpr (Equiv.Perm.decomposeFin_symm_apply_zero i τ⁻¹).symm
  change Equiv.swap 0 k (d⁻¹ i) = k; rw [hdi, Equiv.swap_apply_left]

private lemma symDecompEquiv_apply_swap_succ {m : ℕ} (k i : Fin (m + 1))
    (τ : Equiv.Perm (Fin m)) (t : Fin m) :
    symDecompEquiv m k (i, τ) (Equiv.swap 0 i t.succ) = Equiv.swap 0 k (τ t).succ := by
  dsimp [symDecompEquiv]
  let d := Equiv.Perm.decomposeFin.symm (i, τ⁻¹)
  have hdt : d (τ t).succ = Equiv.swap 0 i t.succ := by
    rw [Equiv.Perm.decomposeFin_symm_apply_succ]; simp
  change Equiv.swap 0 k (d.symm (Equiv.swap 0 i t.succ)) = Equiv.swap 0 k (τ t).succ
  rw [d.symm_apply_eq.mpr hdt.symm]

/-- Exact inner-product decomposition for `((m + 2).factorial : ℝ) * ‖symTprod 𝕜 x‖ ^ 2`. -/
theorem factorial_mul_norm_symTprod_sq_succ {m : ℕ} (x : Fin (m + 2) → H) :
    let y : Fin (m + 1) → Fin m → H := fun i t ↦ x ((Equiv.swap 0 i t.succ).succ)
    let W : SymTensorHilbert 𝕜 H m := ∑ i : Fin (m + 1), ⟪x 0, x i.succ⟫_𝕜 • symTprod 𝕜 (y i)
    ((m + 2).factorial : ℝ) * ‖symTprod 𝕜 x‖ ^ 2 =
      ‖x 0‖ ^ 2 * ((m + 1).factorial : ℝ) * ‖symTprod 𝕜 (Fin.tail x)‖ ^ 2 +
        (m.factorial : ℝ) * ‖W‖ ^ 2 := by
  intro y W
  have hK : ((m + 2).factorial : 𝕜) * ⟪symTprod 𝕜 x, symTprod 𝕜 x⟫_𝕜 =
      ((‖x 0‖ ^ 2 : ℝ) : 𝕜) * ((m + 1).factorial : 𝕜) *
          ⟪symTprod 𝕜 (Fin.tail x), symTprod 𝕜 (Fin.tail x)⟫_𝕜 +
        (m.factorial : 𝕜) * ⟪W, W⟫_𝕜 := by
    have hL : ((m + 2).factorial : 𝕜) * ⟪symTprod 𝕜 x, symTprod 𝕜 x⟫_𝕜 =
        ∑ σ : Equiv.Perm (Fin (m + 2)), ∏ r : Fin (m + 2), ⟪x r, x (σ r)⟫_𝕜 := by
      rw [inner_symTprod_symTprod, ← mul_assoc,
        mul_inv_cancel₀ (factorial_cast_ne_zero (𝕜 := 𝕜) (m + 2)), one_mul]
    have hdecomp : ∑ σ : Equiv.Perm (Fin (m + 2)), ∏ r : Fin (m + 2), ⟪x r, x (σ r)⟫_𝕜 =
        ∑ p : Fin (m + 2), ∑ e : Equiv.Perm (Fin (m + 1)),
          ∏ r : Fin (m + 2), ⟪x r, x (Equiv.Perm.decomposeFin.symm (p, e) r)⟫_𝕜 :=
      (Fintype.sum_equiv Equiv.Perm.decomposeFin.symm _ _ fun _ ↦ rfl).symm.trans
        (Fintype.sum_prod_type _)
    rw [hL, hdecomp, Fin.sum_univ_succ]; congr 1
    · have hp0 : ∑ e : Equiv.Perm (Fin (m + 1)),
            ∏ r : Fin (m + 2), ⟪x r, x (Equiv.Perm.decomposeFin.symm (0, e) r)⟫_𝕜 =
          ⟪x 0, x 0⟫_𝕜 * ∑ e : Equiv.Perm (Fin (m + 1)),
              ∏ r : Fin (m + 1), ⟪Fin.tail x r, Fin.tail x (e r)⟫_𝕜 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero]; congr 1
      rw [hp0, inner_self_eq_norm_sq_to_K, inner_symTprod_symTprod]; push_cast
      rw [mul_assoc ((‖x 0‖ : 𝕜) ^ 2), ← mul_assoc ((m + 1).factorial : 𝕜),
        mul_inv_cancel₀ (factorial_cast_ne_zero (𝕜 := 𝕜) (m + 1)), one_mul]
    · have htail_sum :
          ∑ k : Fin (m + 1), ∑ e : Equiv.Perm (Fin (m + 1)),
              ∏ r : Fin (m + 2), ⟪x r, x (Equiv.Perm.decomposeFin.symm (k.succ, e) r)⟫_𝕜 =
            ∑ k : Fin (m + 1), ∑ i : Fin (m + 1), ⟪x i.succ, x 0⟫_𝕜 * ⟪x 0, x k.succ⟫_𝕜 *
              ∑ τ : Equiv.Perm (Fin m), ∏ t : Fin m, ⟪y i t, y k (τ t)⟫_𝕜 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← (Fintype.sum_equiv (symDecompEquiv m k) _ _ fun _ ↦ rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero]
        have hprod_swap : ∏ r : Fin (m + 1), ⟪x r.succ, x (Equiv.Perm.decomposeFin.symm
              (k.succ, symDecompEquiv m k (i, τ)) r.succ)⟫_𝕜 =
            ⟪x i.succ, x 0⟫_𝕜 * ∏ t : Fin m, ⟪y i t, y k (τ t)⟫_𝕜 := by
          rw [← (Fintype.prod_equiv (Equiv.swap 0 i) _ _ fun _ ↦ rfl), Fin.prod_univ_succ,
            Equiv.swap_apply_left, Equiv.Perm.decomposeFin_symm_apply_succ,
            symDecompEquiv_apply_self, Equiv.swap_apply_right]
          congr 1; refine Finset.prod_congr rfl fun t _ ↦ ?_
          rw [Equiv.Perm.decomposeFin_symm_apply_succ, symDecompEquiv_apply_swap_succ]
          have hne0 : (Equiv.swap 0 k (τ t).succ).succ ≠ 0 := Fin.succ_ne_zero _
          have hnek : (Equiv.swap 0 k (τ t).succ).succ ≠ k.succ := fun heq ↦
            Fin.succ_ne_zero (τ t) <| by
              simpa using congrArg (Equiv.swap 0 k) (Fin.succ_injective _ heq)
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hnek]
        rw [hprod_swap]; ring
      rw [htail_sum]; symm; dsimp only [W]
      rw [sum_inner]; simp_rw [inner_sum]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, inner_conj_symm, inner_symTprod_symTprod]
      calc (m.factorial : 𝕜) * (⟪x i.succ, x 0⟫_𝕜 * (⟪x 0, x k.succ⟫_𝕜 * ((m.factorial : 𝕜)⁻¹ *
            ∑ τ : Equiv.Perm (Fin m), ∏ t : Fin m, ⟪y i t, y k (τ t)⟫_𝕜)))
          = ((m.factorial : 𝕜) * (m.factorial : 𝕜)⁻¹) * (⟪x i.succ, x 0⟫_𝕜 * ⟪x 0, x k.succ⟫_𝕜 *
              ∑ τ : Equiv.Perm (Fin m), ∏ t : Fin m, ⟪y i t, y k (τ t)⟫_𝕜) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (factorial_cast_ne_zero (𝕜 := 𝕜) m), one_mul]
  simpa [RCLike.mul_re, inner_self_eq_norm_sq, mul_assoc] using congrArg RCLike.re hK

/-- General lower bound on the norm of a symmetric pure tensor. -/
theorem div_sqrt_factorial_mul_prod_norm_le_norm_symTprod {n : ℕ} (x : Fin n → H) :
    (Real.sqrt (n.factorial : ℝ))⁻¹ * ∏ r : Fin n, ‖x r‖ ≤ ‖symTprod 𝕜 x‖ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [show x = fun _ : Fin 0 ↦ (0 : H) from Subsingleton.elim _ _, norm_symTprod_const]; simp
    · rw [show x = fun _ : Fin 1 ↦ x 0 from funext fun i ↦ congrArg x (Fin.eq_zero i),
        norm_symTprod_const]; simp
    · have hih_sq : (∏ r : Fin (m + 1), ‖Fin.tail x r‖) ^ 2 ≤
          ((m + 1).factorial : ℝ) * ‖symTprod 𝕜 (Fin.tail x)‖ ^ 2 := by
        have hsq := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr
          (ih (m + 1) (Nat.lt_succ_self _) (Fin.tail x))
        rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
        exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp hsq
      have hdecomp := factorial_mul_norm_symTprod_sq_succ (𝕜 := 𝕜) x
      have hprod_sq : (∏ r : Fin (m + 2), ‖x r‖) ^ 2 ≤
          ((m + 2).factorial : ℝ) * ‖symTprod 𝕜 x‖ ^ 2 := by
        calc (∏ r : Fin (m + 2), ‖x r‖) ^ 2
            = ‖x 0‖ ^ 2 * (∏ r : Fin (m + 1), ‖Fin.tail x r‖) ^ 2 := by
                rw [Fin.prod_univ_succ, mul_pow]; rfl
          _ ≤ ‖x 0‖ ^ 2 * ((m + 1).factorial : ℝ) * ‖symTprod 𝕜 (Fin.tail x)‖ ^ 2 := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hih_sq (sq_nonneg _)
          _ ≤ _ := by exact le_add_of_nonneg_right (by positivity)
          _ = ((m + 2).factorial : ℝ) * ‖symTprod 𝕜 x‖ ^ 2 := hdecomp.symm
      refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr hprod_sq

/-- General lower bound on the operator norm of `InnerProductSpace.symTensorOp`. -/
theorem div_sqrt_factorial_mul_prod_norm_le_norm_symTensorOp {n : ℕ}
    (A : Fin n → (H →L[𝕜] K)) (x : H) :
    (Real.sqrt (n.factorial : ℝ))⁻¹ * ∏ r : Fin n, ‖A r x‖ ≤ ‖symTensorOp A‖ * ‖x‖ ^ n := by
  calc (Real.sqrt (n.factorial : ℝ))⁻¹ * ∏ r : Fin n, ‖A r x‖
      ≤ ‖symTprod 𝕜 (fun r ↦ A r x)‖ :=
        div_sqrt_factorial_mul_prod_norm_le_norm_symTprod (fun r ↦ A r x)
    _ = ‖symTensorOp A (symTprod 𝕜 (fun _ ↦ x))‖ := by rw [symTensorOp_symTprod_const]
    _ ≤ ‖symTensorOp A‖ * ‖symTprod 𝕜 (fun _ ↦ x)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖symTensorOp A‖ * ‖x‖ ^ n := by rw [norm_symTprod_const]

/-- Unit-vector specialization of `div_sqrt_factorial_mul_prod_norm_le_norm_symTensorOp`. -/
theorem div_sqrt_factorial_mul_prod_norm_le_norm_symTensorOp_of_norm_eq_one {n : ℕ}
    (A : Fin n → (H →L[𝕜] K)) {x : H} (hx : ‖x‖ = 1) :
    (Real.sqrt (n.factorial : ℝ))⁻¹ * ∏ r : Fin n, ‖A r x‖ ≤ ‖symTensorOp A‖ := by
  simpa [hx] using div_sqrt_factorial_mul_prod_norm_le_norm_symTensorOp A x

end NormLowerBound

/-- Non-vacuity witness on `EuclideanSpace 𝕜 (Fin 2)`: nontrivial orthogonal symmetric and
antisymmetric tensors with exact factorial norms, together with diagonal rank-one operators. -/
theorem exists_nontrivial_sym_alt_euclideanFinTwo (𝕜 : Type*) [RCLike 𝕜] :
    let E := EuclideanSpace 𝕜 (Fin 2)
    ∃ (s₁ s₂ : SymTensorHilbert 𝕜 E 2) (a : AltTensorHilbert 𝕜 E 2)
      (A : Fin 2 → (E →L[𝕜] E)),
      ‖s₁‖ = 1 ∧ ‖s₂‖ = (Real.sqrt 2)⁻¹ ∧ ‖a‖ = (Real.sqrt 2)⁻¹ ∧ ⟪s₁, s₂⟫_𝕜 = 0 ∧
        ⟪(s₂ : CompletedPiTensorHilbert 𝕜 (fun _ : Fin 2 ↦ E)),
          (a : CompletedPiTensorHilbert 𝕜 (fun _ : Fin 2 ↦ E))⟫_𝕜 = 0 ∧
        symTensorOp A s₂ = (3 : 𝕜) • s₂ ∧ altTensorOp A a = (3 : 𝕜) • a ∧
        symTensorOp A s₁ = 0 := by
  let E := EuclideanSpace 𝕜 (Fin 2)
  let e := EuclideanSpace.basisFun (Fin 2) 𝕜
  let s₁ : SymTensorHilbert 𝕜 E 2 := symTprod 𝕜 (fun _ : Fin 2 ↦ e 0)
  let s₂ : SymTensorHilbert 𝕜 E 2 := symTprod 𝕜 e
  let a : AltTensorHilbert 𝕜 E 2 := altTprod 𝕜 e
  let A : Fin 2 → (E →L[𝕜] E) := fun i ↦
    ((i.val + 2 : ℕ) : 𝕜) • InnerProductSpace.rankOne 𝕜 (e i) (e i)
  have hA00 : A 0 (e 0) = (2 : 𝕜) • e 0 := by
    simp [A, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, e.norm_eq_one]
  have hA11 : A 1 (e 1) = (3 : 𝕜) • e 1 := by
    simp [A, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, e.norm_eq_one]; norm_num
  have hA10 : A 1 (e 0) = 0 := by
    simp [A, InnerProductSpace.rankOne_apply, e.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)]
  have huniv2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne_swap : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  let x₁ : Fin 2 → E := Function.update e 0 ((2 : 𝕜) • e 0)
  have hAe : (fun r : Fin 2 ↦ A r (e r)) = Function.update x₁ 1 ((3 : 𝕜) • e 1) := by
    ext r; fin_cases r <;> simp [x₁, hA00, hA11]
  have hx₁ : Function.update x₁ 1 (e 1) = x₁ := by ext r; fin_cases r <;> simp [x₁]
  refine ⟨s₁, s₂, a, A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ‖symTprod 𝕜 (fun _ : Fin 2 ↦ e 0)‖ = 1
    rw [norm_symTprod_const, e.norm_eq_one 0, one_pow]
  · exact (norm_symTprod_orthonormal_injective (𝕜 := 𝕜) e.orthonormal fun _ _ h ↦ h).trans
      (by norm_num)
  · exact (norm_altTprod_orthonormal_injective (𝕜 := 𝕜) e.orthonormal fun _ _ h ↦ h).trans
      (by norm_num)
  · change ⟪symTprod 𝕜 (fun _ : Fin 2 ↦ e 0), symTprod 𝕜 e⟫_𝕜 = 0
    rw [inner_symTprod_symTprod, huniv2, Finset.sum_pair hne_swap]
    simp [e.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]
  · change ⟪symProj 𝕜 E 2 (CompletedPiTensorHilbert.tprod 𝕜 e),
      altProj 𝕜 E 2 (CompletedPiTensorHilbert.tprod 𝕜 e)⟫_𝕜 = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_symProj]
    change ⟪CompletedPiTensorHilbert.tprod 𝕜 e,
      (symProj 𝕜 E 2 ∘L altProj 𝕜 E 2) (CompletedPiTensorHilbert.tprod 𝕜 e)⟫_𝕜 = 0
    rw [symProj_comp_altProj (le_refl 2), zero_apply, inner_zero_right]
  · change symTensorOp A (symTprod 𝕜 e) = (3 : 𝕜) • symTprod 𝕜 e
    rw [symTensorOp_symTprod, huniv2, Finset.sum_pair hne_swap]; simp only [Equiv.Perm.one_apply]
    rw [show symTprod 𝕜 (fun r : Fin 2 ↦ A (Equiv.swap 0 1 r) (e r)) = 0 from
        symTprod_coord_zero _ 0 (by simp [hA10]),
      add_zero, hAe, symTprod_update_smul, hx₁, symTprod_update_smul,
      Function.update_eq_self, smul_smul, smul_smul]; norm_num
  · change altTensorOp A (altTprod 𝕜 e) = (3 : 𝕜) • altTprod 𝕜 e
    rw [altTensorOp_altTprod, huniv2, Finset.sum_pair hne_swap]; simp only [Equiv.Perm.one_apply]
    rw [show altTprod 𝕜 (fun r : Fin 2 ↦ A (Equiv.swap 0 1 r) (e r)) = 0 from
        altTprod_coord_zero _ 0 (by simp [hA10]),
      add_zero, hAe, altTprod_update_smul, hx₁, altTprod_update_smul,
      Function.update_eq_self, smul_smul, smul_smul]; norm_num
  · change symTensorOp A (symTprod 𝕜 (fun _ : Fin 2 ↦ e 0)) = 0
    rw [symTensorOp_symTprod, Finset.sum_congr rfl fun π _ ↦
        show symTprod 𝕜 (fun r : Fin 2 ↦ A (π r) (e 0)) = 0 from
          symTprod_coord_zero _ (π.symm 1) (by simp [hA10]),
      Finset.sum_const_zero, smul_zero]

end InnerProductSpace
