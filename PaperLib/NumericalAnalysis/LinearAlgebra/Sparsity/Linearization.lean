module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linearization and Maximum Rank of the Factored Inverse Map

This module develops the algebraic linearization of the factored inverse map
$(V, W) \mapsto W V^{-1}$ on square matrices over commutative rings and fields, its exact
nonlinear remainder identity, its restriction to pairs of standard matrix subspaces
(`Matrix.sparsitySubmodule`), and the universal rank upper bound and exact maximum rank
attainment at $(1, 1)$ inside `namespace Matrix`.

## Main declarations

- **Linearization of `(V, W) ↦ W * V⁻¹`**: `Matrix.invProdLinearization`,
  `Matrix.invProdLinearization_def`, `Matrix.invProdLinearization_apply`,
  `Matrix.invProdLinearization_one`, `Matrix.invProdLinearization_eq_mul_sub_mul`,
  `Matrix.invProdLinearization_sub`, `Matrix.invProdLinearization_remainder`.
- **Restriction to standard matrix subspaces and diagonal-scaling kernel**:
  `Matrix.invProdLinearizationSubmodule`, `Matrix.invProdLinearizationSubmodule_def`,
  `Matrix.invProdLinearizationSubmodule_apply`,
  `Matrix.invProdLinearizationSubmodule_one_apply`, `Matrix.invProdLinearizationDiagKernelMap`,
  `Matrix.invProdLinearizationDiagKernelMap_def`,
  `Matrix.invProdLinearizationDiagKernelMap_apply`,
  `Matrix.invProdLinearizationSubmodule_comp_diagKernelMap`,
  `Matrix.invProdLinearizationDiagKernelMap_injective_of_isUnit_left`,
  `Matrix.invProdLinearizationDiagKernelMap_injective_of_isUnit_right`,
  `Matrix.invProdLinearizationDiagKernelMap_injective`.
- **Rank upper bound, exact rank at `(1, 1)`, and maximality**:
  `Matrix.finrank_range_invProdLinearizationSubmodule_le`,
  `Matrix.finrank_range_invProdLinearizationSubmodule_le_ncard`,
  `Matrix.range_invProdLinearizationSubmodule_one`,
  `Matrix.finrank_range_invProdLinearizationSubmodule_one_eq_ncard`,
  `Matrix.finrank_range_invProdLinearizationSubmodule_one`,
  `Matrix.finrank_range_invProdLinearizationSubmodule_le_one`,
  `Matrix.invProdLinearizationSubmodule_fin_two_witness`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Linearization of `(V, W) ↦ W * V⁻¹` and exact remainder identity -/

section LinearizationCommRing
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The linearization of the factored inverse map `(V, W) ↦ W * V⁻¹` at a basepoint
`(V₀, W₀) : Matrix n n R × Matrix n n R`, sending `(dV, dW)` to
`(dW - W₀ * V₀⁻¹ * dV) * V₀⁻¹`. -/
noncomputable def invProdLinearization (R : Type*) [CommRing R] (V₀ W₀ : Matrix n n R) :
    Matrix n n R × Matrix n n R →ₗ[R] Matrix n n R where
  toFun p := (p.2 - W₀ * V₀⁻¹ * p.1) * V₀⁻¹
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add]
    rw [← sub_add_sub_comm, Matrix.add_mul]
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Matrix.mul_smul, ← smul_sub,
      Matrix.smul_mul]

theorem invProdLinearization_def (R : Type*) [CommRing R] (V₀ W₀ : Matrix n n R)
    (p : Matrix n n R × Matrix n n R) :
    invProdLinearization R V₀ W₀ p = (p.2 - W₀ * V₀⁻¹ * p.1) * V₀⁻¹ := rfl

@[simp, grind =] theorem invProdLinearization_apply (R : Type*) [CommRing R]
    (V₀ W₀ dV dW : Matrix n n R) :
    invProdLinearization R V₀ W₀ (dV, dW) = (dW - W₀ * V₀⁻¹ * dV) * V₀⁻¹ := rfl

/-- At the identity basepoint `(1, 1)`, the linearization simplifies to `(dV, dW) ↦ dW - dV`. -/
@[grind =] theorem invProdLinearization_one (R : Type*) [CommRing R]
    (dV dW : Matrix n n R) :
    invProdLinearization R (1 : Matrix n n R) 1 (dV, dW) = dW - dV := by
  simp only [invProdLinearization_apply, inv_one, Matrix.one_mul, Matrix.mul_one]

/-- When `W₀` is invertible, `invProdLinearization R V₀ W₀ (dV, dW)` admits the factored form
`W₀ * (W₀⁻¹ * dW - V₀⁻¹ * dV) * V₀⁻¹`. -/
theorem invProdLinearization_eq_mul_sub_mul {R : Type*} [CommRing R] {V₀ W₀ : Matrix n n R}
    (hW₀ : IsUnit W₀) (dV dW : Matrix n n R) :
    invProdLinearization R V₀ W₀ (dV, dW) = W₀ * (W₀⁻¹ * dW - V₀⁻¹ * dV) * V₀⁻¹ := by
  have hdetW : IsUnit W₀.det := W₀.isUnit_iff_isUnit_det.mp hW₀
  rw [invProdLinearization_apply, Matrix.mul_sub, ← Matrix.mul_assoc W₀,
    mul_nonsing_inv W₀ hdetW, Matrix.one_mul, Matrix.mul_assoc W₀]

/-- Evaluating `invProdLinearization R V₀ W₀` at the finite difference `(V - V₀, W - W₀)` when both
`V₀` and `W₀` are invertible yields `W₀ * (W₀⁻¹ * W - V₀⁻¹ * V) * V₀⁻¹`. -/
theorem invProdLinearization_sub {R : Type*} [CommRing R] {V₀ W₀ : Matrix n n R}
    (hV₀ : IsUnit V₀) (hW₀ : IsUnit W₀) (V W : Matrix n n R) :
    invProdLinearization R V₀ W₀ (V - V₀, W - W₀) =
      W₀ * (W₀⁻¹ * W - V₀⁻¹ * V) * V₀⁻¹ := by
  have hdetV : IsUnit V₀.det := V₀.isUnit_iff_isUnit_det.mp hV₀
  have hdetW : IsUnit W₀.det := W₀.isUnit_iff_isUnit_det.mp hW₀
  rw [invProdLinearization_eq_mul_sub_mul hW₀, Matrix.mul_sub W₀⁻¹, Matrix.mul_sub V₀⁻¹,
    nonsing_inv_mul W₀ hdetW, nonsing_inv_mul V₀ hdetV, sub_sub_sub_cancel_right]

/-- Exact algebraic remainder identity for the factored inverse map `(V, W) ↦ W * V⁻¹`:
whenever `V₀` and `V₀ + dV` are invertible, the error of the linear approximation at `(V₀, W₀)`
satisfies
`(W₀ + dW) * (V₀ + dV)⁻¹ - W₀ * V₀⁻¹ - L (dV, dW) = -(L (dV, dW) * dV * (V₀ + dV)⁻¹)`. -/
theorem invProdLinearization_remainder {R : Type*} [CommRing R] {V₀ : Matrix n n R}
    (W₀ dV dW : Matrix n n R) (hV₀ : IsUnit V₀) (hV : IsUnit (V₀ + dV)) :
    (W₀ + dW) * (V₀ + dV)⁻¹ - W₀ * V₀⁻¹ - invProdLinearization R V₀ W₀ (dV, dW) =
      -(invProdLinearization R V₀ W₀ (dV, dW) * dV * (V₀ + dV)⁻¹) := by
  have hdetV₀ : IsUnit V₀.det := V₀.isUnit_iff_isUnit_det.mp hV₀
  have hdetV : IsUnit (V₀ + dV).det := (V₀ + dV).isUnit_iff_isUnit_det.mp hV
  set L : Matrix n n R := invProdLinearization R V₀ W₀ (dV, dW)
  have hLV₀ : L * V₀ = dW - W₀ * V₀⁻¹ * dV := by
    simp only [L, invProdLinearization_apply, Matrix.mul_assoc, nonsing_inv_mul V₀ hdetV₀,
      Matrix.mul_one]
  have hmul : ((W₀ + dW) * (V₀ + dV)⁻¹ - W₀ * V₀⁻¹ - L) * (V₀ + dV) = -(L * dV) := by
    calc
      ((W₀ + dW) * (V₀ + dV)⁻¹ - W₀ * V₀⁻¹ - L) * (V₀ + dV)
          = (W₀ + dW) * ((V₀ + dV)⁻¹ * (V₀ + dV)) - W₀ * V₀⁻¹ * (V₀ + dV) - L * (V₀ + dV) := by
            simp only [Matrix.sub_mul, Matrix.mul_assoc]
      _ = (W₀ + dW) - (W₀ * (V₀⁻¹ * V₀) + W₀ * V₀⁻¹ * dV) - (L * V₀ + L * dV) := by
            rw [nonsing_inv_mul (V₀ + dV) hdetV, Matrix.mul_one, Matrix.mul_add, Matrix.mul_add,
              Matrix.mul_assoc W₀ V₀⁻¹ V₀]
      _ = (W₀ + dW) - (W₀ + W₀ * V₀⁻¹ * dV) - ((dW - W₀ * V₀⁻¹ * dV) + L * dV) := by
            rw [nonsing_inv_mul V₀ hdetV₀, Matrix.mul_one, hLV₀]
      _ = -(L * dV) := by abel
  calc
    (W₀ + dW) * (V₀ + dV)⁻¹ - W₀ * V₀⁻¹ - L
        = ((W₀ + dW) * (V₀ + dV)⁻¹ - W₀ * V₀⁻¹ - L) * ((V₀ + dV) * (V₀ + dV)⁻¹) := by
          rw [mul_nonsing_inv (V₀ + dV) hdetV, Matrix.mul_one]
    _ = (((W₀ + dW) * (V₀ + dV)⁻¹ - W₀ * V₀⁻¹ - L) * (V₀ + dV)) * (V₀ + dV)⁻¹ := by
          rw [Matrix.mul_assoc]
    _ = -(L * dV) * (V₀ + dV)⁻¹ := by rw [hmul]
    _ = -(L * dV * (V₀ + dV)⁻¹) := by rw [Matrix.neg_mul]

end LinearizationCommRing

/-! ### 2. Restriction to standard matrix subspaces and diagonal-scaling kernel -/

section SubspaceRestriction
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The restriction of `invProdLinearization R V₀ W₀` to a pair of standard matrix subspaces
`sparsitySubmodule R SV × sparsitySubmodule R SW`. -/
noncomputable def invProdLinearizationSubmodule (SV SW : Set (n × n)) (V₀ W₀ : Matrix n n R) :
    sparsitySubmodule R SV × sparsitySubmodule R SW →ₗ[R] Matrix n n R :=
  (invProdLinearization R V₀ W₀).comp
    ((sparsitySubmodule R SV).subtype.prodMap (sparsitySubmodule R SW).subtype)

theorem invProdLinearizationSubmodule_def (SV SW : Set (n × n)) (V₀ W₀ : Matrix n n R)
    (p : sparsitySubmodule R SV × sparsitySubmodule R SW) :
    invProdLinearizationSubmodule SV SW V₀ W₀ p =
      invProdLinearization R V₀ W₀ (p.1.1, p.2.1) := rfl

@[simp, grind =] theorem invProdLinearizationSubmodule_apply (SV SW : Set (n × n))
    (V₀ W₀ : Matrix n n R) (dV : sparsitySubmodule R SV) (dW : sparsitySubmodule R SW) :
    invProdLinearizationSubmodule SV SW V₀ W₀ (dV, dW) =
      (dW.1 - W₀ * V₀⁻¹ * dV.1) * V₀⁻¹ := rfl

/-- At `(1, 1)`, the restricted linearization sends `(dV, dW)` to `dW - dV`. -/
@[grind =] theorem invProdLinearizationSubmodule_one_apply (SV SW : Set (n × n))
    (dV : sparsitySubmodule R SV) (dW : sparsitySubmodule R SW) :
    invProdLinearizationSubmodule SV SW (1 : Matrix n n R) 1 (dV, dW) = dW.1 - dV.1 := by
  rw [invProdLinearizationSubmodule_def, invProdLinearization_one]

/-- The `R`-linear diagonal-scaling map sending a vector `d : n → R` to
`(V₀ * diagonal d, W₀ * diagonal d)` inside `sparsitySubmodule R SV × sparsitySubmodule R SW`. -/
def invProdLinearizationDiagKernelMap {SV SW : Set (n × n)} {V₀ W₀ : Matrix n n R}
    (hV₀ : V₀ ∈ sparsitySubmodule R SV) (hW₀ : W₀ ∈ sparsitySubmodule R SW) :
    (n → R) →ₗ[R] sparsitySubmodule R SV × sparsitySubmodule R SW where
  toFun d :=
    (⟨V₀ * diagonal d, mul_diagonal_mem_sparsitySubmodule hV₀ d⟩,
     ⟨W₀ * diagonal d, mul_diagonal_mem_sparsitySubmodule hW₀ d⟩)
  map_add' d₁ d₂ := by
    apply Prod.ext <;> apply Subtype.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add] <;>
      rw [← Matrix.mul_add, diagonal_add] <;> rfl
  map_smul' c d := by
    apply Prod.ext <;> apply Subtype.ext <;>
      simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, diagonal_smul,
        Matrix.mul_smul]

theorem invProdLinearizationDiagKernelMap_def {SV SW : Set (n × n)} {V₀ W₀ : Matrix n n R}
    (hV₀ : V₀ ∈ sparsitySubmodule R SV) (hW₀ : W₀ ∈ sparsitySubmodule R SW) (d : n → R) :
    invProdLinearizationDiagKernelMap hV₀ hW₀ d =
      (⟨V₀ * diagonal d, mul_diagonal_mem_sparsitySubmodule hV₀ d⟩,
       ⟨W₀ * diagonal d, mul_diagonal_mem_sparsitySubmodule hW₀ d⟩) := rfl

@[simp, grind =] theorem invProdLinearizationDiagKernelMap_apply {SV SW : Set (n × n)}
    {V₀ W₀ : Matrix n n R} (hV₀ : V₀ ∈ sparsitySubmodule R SV)
    (hW₀ : W₀ ∈ sparsitySubmodule R SW) (d : n → R) :
    ((invProdLinearizationDiagKernelMap hV₀ hW₀ d).1.1,
     (invProdLinearizationDiagKernelMap hV₀ hW₀ d).2.1) =
      (V₀ * diagonal d, W₀ * diagonal d) := rfl

/-- Whenever `V₀` is invertible, every diagonal scaling `(V₀ * diagonal d, W₀ * diagonal d)` lies
in the kernel of `invProdLinearizationSubmodule SV SW V₀ W₀`. -/
theorem invProdLinearizationSubmodule_comp_diagKernelMap {SV SW : Set (n × n)}
    {V₀ W₀ : Matrix n n R} (hV₀ : V₀ ∈ sparsitySubmodule R SV)
    (hW₀ : W₀ ∈ sparsitySubmodule R SW) (hV₀_unit : IsUnit V₀) :
    (invProdLinearizationSubmodule SV SW V₀ W₀).comp
      (invProdLinearizationDiagKernelMap hV₀ hW₀) = 0 := by
  have hdetV₀ : IsUnit V₀.det := V₀.isUnit_iff_isUnit_det.mp hV₀_unit
  apply LinearMap.ext
  intro d
  change (W₀ * diagonal d - W₀ * V₀⁻¹ * (V₀ * diagonal d)) * V₀⁻¹ = 0
  have hcancel : W₀ * V₀⁻¹ * (V₀ * diagonal d) = W₀ * diagonal d := by
    calc
      W₀ * V₀⁻¹ * (V₀ * diagonal d)
          = W₀ * (V₀⁻¹ * V₀) * diagonal d := by simp only [Matrix.mul_assoc]
      _ = W₀ * diagonal d := by rw [nonsing_inv_mul V₀ hdetV₀, Matrix.mul_one]
  rw [hcancel, sub_self, Matrix.zero_mul]

/-- When `V₀` is invertible, `invProdLinearizationDiagKernelMap hV₀ hW₀` is injective. -/
theorem invProdLinearizationDiagKernelMap_injective_of_isUnit_left {SV SW : Set (n × n)}
    {V₀ W₀ : Matrix n n R} (hV₀ : V₀ ∈ sparsitySubmodule R SV)
    (hW₀ : W₀ ∈ sparsitySubmodule R SW) (hV₀_unit : IsUnit V₀) :
    Function.Injective (invProdLinearizationDiagKernelMap hV₀ hW₀) := by
  have hdetV₀ : IsUnit V₀.det := V₀.isUnit_iff_isUnit_det.mp hV₀_unit
  intro d₁ d₂ hd
  have h1 : V₀ * diagonal d₁ = V₀ * diagonal d₂ :=
    congrArg (fun p ↦ p.1.1) hd
  have hdiag : diagonal d₁ = diagonal d₂ := by
    calc
      diagonal d₁ = (V₀⁻¹ * V₀) * diagonal d₁ := by rw [nonsing_inv_mul V₀ hdetV₀, Matrix.one_mul]
      _ = V₀⁻¹ * (V₀ * diagonal d₁) := by rw [Matrix.mul_assoc]
      _ = V₀⁻¹ * (V₀ * diagonal d₂) := by rw [h1]
      _ = (V₀⁻¹ * V₀) * diagonal d₂ := by rw [← Matrix.mul_assoc]
      _ = diagonal d₂ := by rw [nonsing_inv_mul V₀ hdetV₀, Matrix.one_mul]
  exact diagonal_injective hdiag

/-- When `W₀` is invertible, `invProdLinearizationDiagKernelMap hV₀ hW₀` is injective. -/
theorem invProdLinearizationDiagKernelMap_injective_of_isUnit_right {SV SW : Set (n × n)}
    {V₀ W₀ : Matrix n n R} (hV₀ : V₀ ∈ sparsitySubmodule R SV)
    (hW₀ : W₀ ∈ sparsitySubmodule R SW) (hW₀_unit : IsUnit W₀) :
    Function.Injective (invProdLinearizationDiagKernelMap hV₀ hW₀) := by
  have hdetW₀ : IsUnit W₀.det := W₀.isUnit_iff_isUnit_det.mp hW₀_unit
  intro d₁ d₂ hd
  have h2 : W₀ * diagonal d₁ = W₀ * diagonal d₂ :=
    congrArg (fun p ↦ p.2.1) hd
  have hdiag : diagonal d₁ = diagonal d₂ := by
    calc
      diagonal d₁ = (W₀⁻¹ * W₀) * diagonal d₁ := by rw [nonsing_inv_mul W₀ hdetW₀, Matrix.one_mul]
      _ = W₀⁻¹ * (W₀ * diagonal d₁) := by rw [Matrix.mul_assoc]
      _ = W₀⁻¹ * (W₀ * diagonal d₂) := by rw [h2]
      _ = (W₀⁻¹ * W₀) * diagonal d₂ := by rw [← Matrix.mul_assoc]
      _ = diagonal d₂ := by rw [nonsing_inv_mul W₀ hdetW₀, Matrix.one_mul]
  exact diagonal_injective hdiag

/-- `invProdLinearizationDiagKernelMap hV₀ hW₀` is injective whenever either `V₀` or `W₀` is
invertible. -/
theorem invProdLinearizationDiagKernelMap_injective {SV SW : Set (n × n)}
    {V₀ W₀ : Matrix n n R} (hV₀ : V₀ ∈ sparsitySubmodule R SV)
    (hW₀ : W₀ ∈ sparsitySubmodule R SW) (hunit : IsUnit V₀ ∨ IsUnit W₀) :
    Function.Injective (invProdLinearizationDiagKernelMap hV₀ hW₀) :=
  hunit.elim
    (invProdLinearizationDiagKernelMap_injective_of_isUnit_left hV₀ hW₀)
    (invProdLinearizationDiagKernelMap_injective_of_isUnit_right hV₀ hW₀)

end SubspaceRestriction

/-! ### 3. Universal rank upper bound and exact maximum rank at `(1, 1)` -/

section RankTheory
variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- Universal rank upper bound for the factored inverse linearization restricted to
`sparsitySubmodule K SV × sparsitySubmodule K SW`: for any basepoint `(V₀, W₀)` in the product
subspace with `V₀` invertible, the rank is at most
`finrank K (sparsitySubmodule K SV) + finrank K (sparsitySubmodule K SW) - Fintype.card n`. -/
theorem finrank_range_invProdLinearizationSubmodule_le {SV SW : Set (n × n)}
    {V₀ W₀ : Matrix n n K} (hV₀ : V₀ ∈ sparsitySubmodule K SV)
    (hW₀ : W₀ ∈ sparsitySubmodule K SW) (hV₀_unit : IsUnit V₀) :
    Module.finrank K ↥(LinearMap.range (invProdLinearizationSubmodule SV SW V₀ W₀)) ≤
      Module.finrank K (sparsitySubmodule K SV) + Module.finrank K (sparsitySubmodule K SW) -
        Fintype.card n := by
  set L := invProdLinearizationSubmodule SV SW V₀ W₀
  let φ := invProdLinearizationDiagKernelMap hV₀ hW₀
  have hrange_le : LinearMap.range φ ≤ LinearMap.ker L := by
    rintro _ ⟨d, rfl⟩
    rw [LinearMap.mem_ker]
    have hcomp :=
      DFunLike.congr_fun (invProdLinearizationSubmodule_comp_diagKernelMap hV₀ hW₀ hV₀_unit) d
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hcomp
  let ψ : (n → K) →ₗ[K] LinearMap.ker L :=
    φ.codRestrict (LinearMap.ker L) fun d ↦ hrange_le ⟨d, rfl⟩
  have hψ_inj : Function.Injective ψ := by
    intro d₁ d₂ h
    exact invProdLinearizationDiagKernelMap_injective_of_isUnit_left hV₀ hW₀ hV₀_unit
      (congrArg Subtype.val h)
  have hker_ge : Fintype.card n ≤ Module.finrank K (LinearMap.ker L) := by
    simpa only [Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hrn :
      Module.finrank K (LinearMap.range L) + Module.finrank K (LinearMap.ker L) =
        Module.finrank K (sparsitySubmodule K SV) + Module.finrank K (sparsitySubmodule K SW) := by
    rw [L.finrank_range_add_finrank_ker, Module.finrank_prod]
  omega

/-- Sparsity-cardinality form of `finrank_range_invProdLinearizationSubmodule_le`. -/
theorem finrank_range_invProdLinearizationSubmodule_le_ncard {SV SW : Set (n × n)}
    {V₀ W₀ : Matrix n n K} (hV₀ : V₀ ∈ sparsitySubmodule K SV)
    (hW₀ : W₀ ∈ sparsitySubmodule K SW) (hV₀_unit : IsUnit V₀) :
    Module.finrank K ↥(LinearMap.range (invProdLinearizationSubmodule SV SW V₀ W₀)) ≤
      SV.ncard + SW.ncard - Fintype.card n := by
  simpa only [finrank_sparsitySubmodule] using
    finrank_range_invProdLinearizationSubmodule_le hV₀ hW₀ hV₀_unit

/-- At `(1, 1)`, the range of `invProdLinearizationSubmodule SV SW 1 1` is exactly the standard
matrix subspace supported on the union pattern `SV ∪ SW`. -/
theorem range_invProdLinearizationSubmodule_one (SV SW : Set (n × n)) :
    LinearMap.range (invProdLinearizationSubmodule SV SW (1 : Matrix n n K) 1) =
      sparsitySubmodule K (SV ∪ SW) := by
  classical
  ext A
  constructor
  · rintro ⟨⟨dV, dW⟩, rfl⟩
    rw [invProdLinearizationSubmodule_one_apply, mem_sparsitySubmodule_iff]
    intro i j hij
    simp only [Set.mem_union, not_or] at hij
    rw [Matrix.sub_apply, (mem_sparsitySubmodule_iff.mp dW.2) i j hij.2,
      (mem_sparsitySubmodule_iff.mp dV.2) i j hij.1, sub_zero]
  · intro hA
    let dV : Matrix n n K := -(sparsityProj SV A)
    let dW : Matrix n n K := sparsityComplProj SV A
    have hdV : dV ∈ sparsitySubmodule K SV :=
      Submodule.neg_mem _ (sparsityProj_mem_sparsitySubmodule SV A)
    have hdW : dW ∈ sparsitySubmodule K SW := by
      rw [mem_sparsitySubmodule_iff]
      intro i j hij
      simp only [dW, sparsityComplProj_apply]
      split_ifs with hSV
      · rfl
      · exact (mem_sparsitySubmodule_iff.mp hA) i j (by simp [hSV, hij])
    refine ⟨(⟨dV, hdV⟩, ⟨dW, hdW⟩), ?_⟩
    rw [invProdLinearizationSubmodule_one_apply]
    change sparsityComplProj SV A - -(sparsityProj SV A) = A
    rw [sub_neg_eq_add, add_comm, sparsityProj_add_sparsityComplProj]

/-- Exact rank of `invProdLinearizationSubmodule SV SW 1 1` in terms of sparsity cardinalities:
`SV.ncard + SW.ncard - (SV ∩ SW).ncard`. -/
theorem finrank_range_invProdLinearizationSubmodule_one_eq_ncard (SV SW : Set (n × n)) :
    Module.finrank K ↥(LinearMap.range (invProdLinearizationSubmodule SV SW (1 : Matrix n n K) 1)) =
      SV.ncard + SW.ncard - (SV ∩ SW).ncard := by
  rw [range_invProdLinearizationSubmodule_one, finrank_sparsitySubmodule]
  have hadd := Set.ncard_union_add_ncard_inter SV SW (Set.toFinite SV) (Set.toFinite SW)
  omega

/-- Exact maximum rank attainment at `(1, 1)`: when `SV` and `SW` both contain `diagSparsity n` and
are disjoint off the diagonal (`(SV \ diagSparsity n) ∩ (SW \ diagSparsity n) = ∅`),
`invProdLinearizationSubmodule SV SW 1 1` attains the exact rank
`finrank K (sparsitySubmodule K SV) + finrank K (sparsitySubmodule K SW) - Fintype.card n`. -/
theorem finrank_range_invProdLinearizationSubmodule_one {SV SW : Set (n × n)}
    (hSV : diagSparsity n ⊆ SV) (hSW : diagSparsity n ⊆ SW)
    (hdisj : (SV \ diagSparsity n) ∩ (SW \ diagSparsity n) = ∅) :
    Module.finrank K ↥(LinearMap.range (invProdLinearizationSubmodule SV SW (1 : Matrix n n K) 1)) =
      Module.finrank K (sparsitySubmodule K SV) + Module.finrank K (sparsitySubmodule K SW) -
        Fintype.card n := by
  have hinter : SV ∩ SW = diagSparsity n := by
    ext p
    constructor
    · rintro ⟨hpV, hpW⟩
      by_contra hpD
      have hmem : p ∈ (SV \ diagSparsity n) ∩ (SW \ diagSparsity n) := ⟨⟨hpV, hpD⟩, ⟨hpW, hpD⟩⟩
      rw [hdisj] at hmem
      exact hmem
    · intro hpD
      exact ⟨hSV hpD, hSW hpD⟩
  rw [finrank_range_invProdLinearizationSubmodule_one_eq_ncard, hinter,
    finrank_sparsitySubmodule K SV, finrank_sparsitySubmodule K SW,
    ← finrank_sparsitySubmodule K (diagSparsity n),
    finrank_sparsitySubmodule_diagSparsity K n]

/-- Maximality of the identity basepoint `(1, 1)`: when `SV` and `SW` contain the diagonal and are
disjoint off the diagonal, no basepoint `(V₀, W₀) ∈ sparsitySubmodule K SV × sparsitySubmodule K SW`
with invertible `V₀` achieves a strictly larger linearization rank than `(1, 1)`. -/
theorem finrank_range_invProdLinearizationSubmodule_le_one {SV SW : Set (n × n)}
    {V₀ W₀ : Matrix n n K} (hSV : diagSparsity n ⊆ SV) (hSW : diagSparsity n ⊆ SW)
    (hdisj : (SV \ diagSparsity n) ∩ (SW \ diagSparsity n) = ∅)
    (hV₀ : V₀ ∈ sparsitySubmodule K SV) (hW₀ : W₀ ∈ sparsitySubmodule K SW)
    (hV₀_unit : IsUnit V₀) :
    Module.finrank K ↥(LinearMap.range (invProdLinearizationSubmodule SV SW V₀ W₀)) ≤
      Module.finrank K
        ↥(LinearMap.range (invProdLinearizationSubmodule SV SW (1 : Matrix n n K) 1)) := by
  rw [finrank_range_invProdLinearizationSubmodule_one hSV hSW hdisj]
  exact finrank_range_invProdLinearizationSubmodule_le hV₀ hW₀ hV₀_unit

end RankTheory

/-- Concrete `Fin 2` witness: taking `SV = upperTriangularSparsity (Fin 2)` (dimension `3`) and
`SW = lowerTriangularSparsity (Fin 2)` (dimension `3`), the linearization at `(1, 1)` attains full
rank `3 + 3 - 2 = 4` (surjecting onto all `2 × 2` matrices), and the upper bound is attained. -/
theorem invProdLinearizationSubmodule_fin_two_witness (K : Type*) [Field K] :
    LinearMap.range
      (invProdLinearizationSubmodule
        (upperTriangularSparsity (Fin 2)) (lowerTriangularSparsity (Fin 2))
        (1 : Matrix (Fin 2) (Fin 2) K) 1) = ⊤ ∧
    Module.finrank K
      ↥(LinearMap.range
        (invProdLinearizationSubmodule
          (upperTriangularSparsity (Fin 2)) (lowerTriangularSparsity (Fin 2))
          (1 : Matrix (Fin 2) (Fin 2) K) 1)) = 4 := by
  have hSV : diagSparsity (Fin 2) ⊆ upperTriangularSparsity (Fin 2) := by
    intro p hp
    rw [mem_upperTriangularSparsity_iff, mem_diagSparsity_iff.mp hp]
  have hSW : diagSparsity (Fin 2) ⊆ lowerTriangularSparsity (Fin 2) := by
    intro p hp
    rw [mem_lowerTriangularSparsity_iff, mem_diagSparsity_iff.mp hp]
  have hunion : upperTriangularSparsity (Fin 2) ∪ lowerTriangularSparsity (Fin 2) = Set.univ := by
    ext ⟨i, j⟩
    simp only [Set.mem_union, mem_upperTriangularSparsity_iff, mem_lowerTriangularSparsity_iff,
      Set.mem_univ, iff_true]
    exact le_total i j
  have htop :
      LinearMap.range
        (invProdLinearizationSubmodule
          (upperTriangularSparsity (Fin 2)) (lowerTriangularSparsity (Fin 2))
          (1 : Matrix (Fin 2) (Fin 2) K) 1) = ⊤ := by
    rw [range_invProdLinearizationSubmodule_one, hunion]
    ext A
    simp only [mem_sparsitySubmodule_iff, Set.mem_univ, not_true_eq_false, IsEmpty.forall_iff,
      implies_true, Submodule.mem_top]
  refine ⟨htop, ?_⟩
  have hdisj :
      (upperTriangularSparsity (Fin 2) \ diagSparsity (Fin 2)) ∩
        (lowerTriangularSparsity (Fin 2) \ diagSparsity (Fin 2)) = ∅ := by
    ext ⟨i, j⟩
    simp only [Set.mem_inter_iff, Set.mem_sdiff, mem_upperTriangularSparsity_iff,
      mem_lowerTriangularSparsity_iff, mem_diagSparsity_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hij, hne⟩, ⟨hji, _⟩⟩
    exact hne (le_antisymm hij hji)
  rw [finrank_range_invProdLinearizationSubmodule_one hSV hSW hdisj,
    finrank_sparsitySubmodule, finrank_sparsitySubmodule]
  have hU : (upperTriangularSparsity (Fin 2)).ncard = 3 := by
    have hset :
        upperTriangularSparsity (Fin 2) =
          ({((0 : Fin 2), (0 : Fin 2)), (0, 1), (1, 1)} : Finset (Fin 2 × Fin 2)) := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp
    rw [hset, Set.ncard_coe_finset]
    decide
  have hL : (lowerTriangularSparsity (Fin 2)).ncard = 3 := by
    have hset :
        lowerTriangularSparsity (Fin 2) =
          ({((0 : Fin 2), (0 : Fin 2)), (1, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp
    rw [hset, Set.ncard_coe_finset]
    decide
  rw [hU, hL, Fintype.card_fin]

end Matrix
