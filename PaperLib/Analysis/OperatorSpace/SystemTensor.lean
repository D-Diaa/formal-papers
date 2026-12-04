/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorSpace.SystemDuality
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Minimal and Maximal Operator System Tensor Products and Nuclearity

This module defines the minimal (`⊗_min`) and maximal (`⊗_max`) matrix positivity cones on the
algebraic tensor product `E ⊗[ℂ] F` of concrete operator subsystems `E : OperatorSubsystem A` and
`F : OperatorSubsystem B` inside unital complex C⋆-algebras:

1. **Tensor evaluation and cones**: `OperatorSubsystem.tensorCStarMatrixMap`, the minimal matrix
   cone `OperatorSubsystem.MinTensorMatrixNonneg`, and the maximal matrix cone
   `OperatorSubsystem.MaxTensorMatrixNonneg`.
2. **Cone structure, symmetry, and functoriality**: closure under `0`, `+`, `ℝ≥0`-scaling,
   diagonal units, positive elementary tensors, swap symmetry
   (`OperatorSubsystem.minTensorMatrixNonneg_comm_iff`,
   `OperatorSubsystem.maxTensorMatrixNonneg_comm_iff`), and functoriality under completely positive
   maps (`OperatorSubsystem.MinTensorMatrixNonneg.map`,
   `OperatorSubsystem.MaxTensorMatrixNonneg.map`).
3. **Max-to-min inclusion and nuclearity**: `OperatorSubsystem.MinTensorMatrixNonneg.of_max`
   (`M_p(E ⊗_max F)_+ ⊆ M_p(E ⊗_min F)_+`) and the nuclearity predicate
   `OperatorSubsystem.IsNuclear`.
4. **Base-case and sharpness witnesses**: nuclearity of `⊤ : OperatorSubsystem ℂ`
   (`OperatorSubsystem.isNuclear_complex`) and non-positivity of `-(1 ⊗ₜ 1)`
   (`OperatorSubsystem.not_minTensorMatrixNonneg_neg_one_tmul_one`).

## Main declarations

- `OperatorSubsystem.tensorCStarMatrixMap`, `OperatorSubsystem.MinTensorMatrixNonneg`,
  `OperatorSubsystem.MaxTensorMatrixNonneg`, `OperatorSubsystem.MinTensorMatrixNonneg.of_max`,
  `OperatorSubsystem.IsNuclear`.
- `OperatorSubsystem.MinTensorMatrixNonneg.map`, `OperatorSubsystem.MaxTensorMatrixNonneg.map`,
  `OperatorSubsystem.minTensorMatrixNonneg_comm_iff`,
  `OperatorSubsystem.maxTensorMatrixNonneg_comm_iff`.
- `OperatorSubsystem.isNuclear_complex`,
  `OperatorSubsystem.not_minTensorMatrixNonneg_neg_one_tmul_one`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix TensorProduct Topology

namespace OperatorSubsystem

universe u v u' v' w

/-! ### 1. Tensor Evaluation, Minimal and Maximal Cones, and Nuclearity -/

section TensorDef
variable {A : Type u} [CStarAlgebra A]
variable {B : Type v} [CStarAlgebra B]

/-- Tensor product of two matrix-valued linear maps `φ : E →ₗ[ℂ] M_k(ℂ)` and
`ψ : F →ₗ[ℂ] M_m(ℂ)` on `E ⊗[ℂ] F`. -/
@[expose] def tensorCStarMatrixMap {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {k m : ℕ} (φ : E →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ)
    (ψ : F →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ) :
    E ⊗[ℂ] F →ₗ[ℂ] CStarMatrix (Fin k × Fin m) (Fin k × Fin m) ℂ :=
  TensorProduct.lift
    { toFun := fun e ↦
        { toFun := fun f ↦
            CStarMatrix.ofMatrix <| Matrix.of fun r s ↦ φ e r.1 s.1 * ψ f r.2 s.2
          map_add' := fun f₁ f₂ ↦ by ext r s; simp [mul_add]
          map_smul' := fun c f ↦ by ext r s; simp [mul_left_comm] }
      map_add' := fun e₁ e₂ ↦ by ext f r s; simp [add_mul]
      map_smul' := fun c e ↦ by ext f r s; simp [mul_assoc] }

theorem tensorCStarMatrixMap_def {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {k m : ℕ} (φ : E →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ)
    (ψ : F →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ) :
    tensorCStarMatrixMap φ ψ =
      TensorProduct.lift
        { toFun := fun e ↦
            { toFun := fun f ↦
                CStarMatrix.ofMatrix <| Matrix.of fun r s ↦ φ e r.1 s.1 * ψ f r.2 s.2
              map_add' := fun f₁ f₂ ↦ by ext r s; simp [mul_add]
              map_smul' := fun c f ↦ by ext r s; simp [mul_left_comm] }
          map_add' := fun e₁ e₂ ↦ by ext f r s; simp [add_mul]
          map_smul' := fun c e ↦ by ext f r s; simp [mul_assoc] } := rfl

@[simp, grind =] theorem tensorCStarMatrixMap_tmul {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} {k m : ℕ} (φ : E →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ)
    (ψ : F →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ) (e : E) (f : F) (r s : Fin k × Fin m) :
    tensorCStarMatrixMap φ ψ (e ⊗ₜ[ℂ] f) r s = φ e r.1 s.1 * ψ f r.2 s.2 := rfl

end TensorDef

section Cones
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {B : Type v} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private def kroneckerCStarMatrix {k m : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) ℂ) (N : CStarMatrix (Fin m) (Fin m) ℂ) :
    CStarMatrix (Fin k × Fin m) (Fin k × Fin m) ℂ :=
  CStarMatrix.ofMatrix <| Matrix.of fun r s ↦ M r.1 s.1 * N r.2 s.2

private lemma kroneckerCStarMatrix_nonneg {k m : ℕ}
    {M : CStarMatrix (Fin k) (Fin k) ℂ} {N : CStarMatrix (Fin m) (Fin m) ℂ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) : 0 ≤ kroneckerCStarMatrix M N := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hN
  let T : CStarMatrix (Fin k × Fin m) (Fin k × Fin m) ℂ :=
    CStarMatrix.ofMatrix <| Matrix.of fun r s ↦ R r.1 s.1 * S r.2 s.2
  have hT : kroneckerCStarMatrix M N = star T * T := by
    ext r s
    have hR' : M r.1 s.1 = ∑ a : Fin k, star (R a r.1) * R a s.1 := by
      simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply] using
        congrArg (fun Z : CStarMatrix (Fin k) (Fin k) ℂ ↦ Z r.1 s.1) hR
    have hS' : N r.2 s.2 = ∑ b : Fin m, star (S b r.2) * S b s.2 := by
      simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply] using
        congrArg (fun Z : CStarMatrix (Fin m) (Fin m) ℂ ↦ Z r.2 s.2) hS
    change M r.1 s.1 * N r.2 s.2 =
      ∑ c : Fin k × Fin m, star (R c.1 r.1 * S c.2 r.2) * (R c.1 s.1 * S c.2 s.2)
    rw [hR', hS', Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [star_mul]; ring
  exact hT ▸ star_mul_self_nonneg T

/-- Minimal operator system tensor positivity cone `M_p(E ⊗_min F)_+`: every pair of completely
positive matrix maps `φ : E → M_k(ℂ)` and `ψ : F → M_m(ℂ)` maps `X` into `M_p(M_{k×m}(ℂ))_+`. -/
@[expose] def MinTensorMatrixNonneg (E : OperatorSubsystem A) (F : OperatorSubsystem B)
    {p : Type*} [Fintype p] (X : CStarMatrix p p (E ⊗[ℂ] F)) : Prop :=
  ∀ (k m : ℕ) (φ : E →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ)
    (ψ : F →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
    (∀ (r : ℕ) (M : CStarMatrix (Fin r) (Fin r) E), 0 ≤ M.map E.subtype → 0 ≤ M.map φ) →
    (∀ (s : ℕ) (N : CStarMatrix (Fin s) (Fin s) F), 0 ≤ N.map F.subtype → 0 ≤ N.map ψ) →
    0 ≤ X.map (tensorCStarMatrixMap φ ψ)

theorem minTensorMatrixNonneg_def (E : OperatorSubsystem A) (F : OperatorSubsystem B)
    {p : Type*} [Fintype p] (X : CStarMatrix p p (E ⊗[ℂ] F)) :
    MinTensorMatrixNonneg E F X =
      ∀ (k m : ℕ) (φ : E →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ)
        (ψ : F →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
        (∀ (r : ℕ) (M : CStarMatrix (Fin r) (Fin r) E), 0 ≤ M.map E.subtype → 0 ≤ M.map φ) →
        (∀ (s : ℕ) (N : CStarMatrix (Fin s) (Fin s) F), 0 ≤ N.map F.subtype → 0 ≤ N.map ψ) →
        0 ≤ X.map (tensorCStarMatrixMap φ ψ) := rfl

@[simp, grind =] theorem minTensorMatrixNonneg_iff (E : OperatorSubsystem A)
    (F : OperatorSubsystem B) {p : Type*} [Fintype p] (X : CStarMatrix p p (E ⊗[ℂ] F)) :
    MinTensorMatrixNonneg E F X ↔
      ∀ (k m : ℕ) (φ : E →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ)
        (ψ : F →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
        (∀ (r : ℕ) (M : CStarMatrix (Fin r) (Fin r) E), 0 ≤ M.map E.subtype → 0 ≤ M.map φ) →
        (∀ (s : ℕ) (N : CStarMatrix (Fin s) (Fin s) F), 0 ≤ N.map F.subtype → 0 ≤ N.map ψ) →
        0 ≤ X.map (tensorCStarMatrixMap φ ψ) := Iff.rfl

theorem minTensorMatrixNonneg_zero (E : OperatorSubsystem A) (F : OperatorSubsystem B)
    {p : Type*} [Fintype p] : MinTensorMatrixNonneg E F (0 : CStarMatrix p p (E ⊗[ℂ] F)) := by
  intro k m φ ψ _ _
  have h0 : (0 : CStarMatrix p p (E ⊗[ℂ] F)).map (tensorCStarMatrixMap φ ψ) = 0 := by
    ext; simp
  rw [h0]

theorem minTensorMatrixNonneg_add {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {p : Type*} [Fintype p] {X Y : CStarMatrix p p (E ⊗[ℂ] F)}
    (hX : MinTensorMatrixNonneg E F X) (hY : MinTensorMatrixNonneg E F Y) :
    MinTensorMatrixNonneg E F (X + Y) := by
  intro k m φ ψ hφ hψ
  have hadd : (X + Y).map (tensorCStarMatrixMap φ ψ) =
      X.map (tensorCStarMatrixMap φ ψ) + Y.map (tensorCStarMatrixMap φ ψ) := by
    ext; simp [map_add]
  rw [hadd]
  exact add_nonneg (hX k m φ ψ hφ hψ) (hY k m φ ψ hφ hψ)

theorem minTensorMatrixNonneg_real_smul {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {p : Type*} [Fintype p] {c : ℝ} (hc : 0 ≤ c) {X : CStarMatrix p p (E ⊗[ℂ] F)}
    (hX : MinTensorMatrixNonneg E F X) :
    MinTensorMatrixNonneg E F (c • X) := by
  intro k m φ ψ hφ hψ
  have hsmul : (c • X).map (tensorCStarMatrixMap φ ψ) =
      c • X.map (tensorCStarMatrixMap φ ψ) := by
    ext i j r s
    change tensorCStarMatrixMap φ ψ ((c : ℂ) • X i j) r s =
      (c : ℂ) * tensorCStarMatrixMap φ ψ (X i j) r s
    rw [map_smul]; rfl
  rw [hsmul]
  exact smul_nonneg hc (hX k m φ ψ hφ hψ)

private lemma cstarMatrix_block_kronecker_nonneg {E : OperatorSubsystem A}
    {F : OperatorSubsystem B} {n q k m : ℕ}
    (a : CStarMatrix (Fin n) (Fin n) E) (b : CStarMatrix (Fin q) (Fin q) F)
    (ha : 0 ≤ a.map E.subtype) (hb : 0 ≤ b.map F.subtype)
    (φ : E →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ)
    (ψ : F →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ)
    (hφ : ∀ (r : ℕ) (M : CStarMatrix (Fin r) (Fin r) E), 0 ≤ M.map E.subtype → 0 ≤ M.map φ)
    (hψ : ∀ (s : ℕ) (N : CStarMatrix (Fin s) (Fin s) F), 0 ≤ N.map F.subtype → 0 ≤ N.map ψ) :
    0 ≤ (CStarMatrix.ofMatrix <| Matrix.of fun (r₁ r₂ : Fin n × Fin q) ↦
      kroneckerCStarMatrix (φ (a r₁.1 r₂.1)) (ψ (b r₁.2 r₂.2))) := by
  have haφ := (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr (hφ n a ha)
  have hbψ := (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr (hψ q b hb)
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp haφ
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hbψ
  let T : CStarMatrix ((Fin n × Fin k) × (Fin q × Fin m))
      ((Fin n × Fin k) × (Fin q × Fin m)) ℂ :=
    CStarMatrix.ofMatrix <| Matrix.of fun x y ↦ R x.1 y.1 * S x.2 y.2
  have hT_nn : 0 ≤ star T * T := star_mul_self_nonneg T
  let e : (Fin n × Fin q) × (Fin k × Fin m) ≃ (Fin n × Fin k) × (Fin q × Fin m) :=
    ⟨fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2)),
     fun y ↦ ((y.1.1, y.2.1), (y.1.2, y.2.2)),
     fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
  have hre : CStarMatrix.blockNonUnitalStarAlgEquiv
      (CStarMatrix.ofMatrix <| Matrix.of fun (r₁ r₂ : Fin n × Fin q) ↦
        kroneckerCStarMatrix (φ (a r₁.1 r₂.1)) (ψ (b r₁.2 r₂.2))) =
      (CStarMatrix.reindexₐ ℂ ℂ e).symm (star T * T) := by
    ext ⟨r₁, u₁⟩ ⟨r₂, u₂⟩
    have hR' : φ (a r₁.1 r₂.1) u₁.1 u₂.1 =
        ∑ α : Fin n × Fin k, star (R α (r₁.1, u₁.1)) * R α (r₂.1, u₂.1) := by
      simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply,
        CStarMatrix.blockNonUnitalStarAlgEquiv_apply] using
        congrArg (fun Z : CStarMatrix (Fin n × Fin k) (Fin n × Fin k) ℂ ↦
          Z (r₁.1, u₁.1) (r₂.1, u₂.1)) hR
    have hS' : ψ (b r₁.2 r₂.2) u₁.2 u₂.2 =
        ∑ β : Fin q × Fin m, star (S β (r₁.2, u₁.2)) * S β (r₂.2, u₂.2) := by
      simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply,
        CStarMatrix.blockNonUnitalStarAlgEquiv_apply] using
        congrArg (fun Z : CStarMatrix (Fin q × Fin m) (Fin q × Fin m) ℂ ↦
          Z (r₁.2, u₁.2) (r₂.2, u₂.2)) hS
    change φ (a r₁.1 r₂.1) u₁.1 u₂.1 * ψ (b r₁.2 r₂.2) u₁.2 u₂.2 =
      ∑ γ : (Fin n × Fin k) × (Fin q × Fin m),
        star (R γ.1 (r₁.1, u₁.1) * S γ.2 (r₁.2, u₁.2)) *
          (R γ.1 (r₂.1, u₂.1) * S γ.2 (r₂.2, u₂.2))
    rw [hR', hS']
    symm
    rw [Fintype.sum_prod_type]
    calc ∑ α : Fin n × Fin k, ∑ β : Fin q × Fin m,
          star (R α (r₁.1, u₁.1) * S β (r₁.2, u₁.2)) *
            (R α (r₂.1, u₂.1) * S β (r₂.2, u₂.2))
        = ∑ α : Fin n × Fin k, ∑ β : Fin q × Fin m,
            (star (R α (r₁.1, u₁.1)) * R α (r₂.1, u₂.1)) *
              (star (S β (r₁.2, u₁.2)) * S β (r₂.2, u₂.2)) := by
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
              rw [star_mul]; ring
      _ = (∑ α : Fin n × Fin k, star (R α (r₁.1, u₁.1)) * R α (r₂.1, u₂.1)) *
            ∑ β : Fin q × Fin m, star (S β (r₁.2, u₁.2)) * S β (r₂.2, u₂.2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hre]
  exact map_nonneg (CStarMatrix.reindexₐ ℂ ℂ e).symm hT_nn

private lemma cstarMatrix_map_one_nonneg_of_cp {E : OperatorSubsystem A} {k : ℕ}
    (φ : E →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ)
    (hφ : ∀ (r : ℕ) (M : CStarMatrix (Fin r) (Fin r) E), 0 ≤ M.map E.subtype → 0 ≤ M.map φ)
    {e : E} (he : 0 ≤ (e : A)) : 0 ≤ φ e := by
  have hM : (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ e)).map E.subtype =
      (CStarMatrix.toOneByOne (Fin 1) ℂ A).toNonUnitalStarAlgHom (e : A) := by ext; rfl
  have hpos := hφ 1 _ (hM.symm ▸
    map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ A).toNonUnitalStarAlgHom he)
  have hres : (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ e)).map φ =
      (CStarMatrix.toOneByOne (Fin 1) ℂ _).toNonUnitalStarAlgHom (φ e) := by ext; rfl
  exact (CStarMatrix.toOneByOne (Fin 1) ℂ _).symm_apply_apply (φ e) ▸
    map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ _).symm.toNonUnitalStarAlgHom (hres ▸ hpos)

theorem minTensorMatrixNonneg_diag_one (E : OperatorSubsystem A) (F : OperatorSubsystem B)
    {p : Type*} [Fintype p] [DecidableEq p] :
    MinTensorMatrixNonneg E F
      (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F))) := by
  intro k m φ ψ hφ hψ
  let diagOne : CStarMatrix p p (CStarMatrix (Fin k × Fin m) (Fin k × Fin m) ℂ) :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦
      kroneckerCStarMatrix (φ 1) (ψ 1))
  have hEq : (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦
      (1 : E) ⊗ₜ[ℂ] (1 : F))).map (tensorCStarMatrixMap φ ψ) = diagOne := by
    ext i j r s
    by_cases hij : i = j <;> simp [diagOne, hij, kroneckerCStarMatrix]
  rw [hEq, ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
    CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro v
  have hk_nn := kroneckerCStarMatrix_nonneg
    (cstarMatrix_map_one_nonneg_of_cp φ hφ (E.coe_one ▸ zero_le_one))
    (cstarMatrix_map_one_nonneg_of_cp ψ hψ (F.coe_one ▸ zero_le_one))
  have hsum : ∑ r : p × (Fin k × Fin m), ∑ s : p × (Fin k × Fin m),
      star (v r) * CStarMatrix.blockNonUnitalStarAlgEquiv diagOne r s * v s =
      ∑ i : p, ∑ u : Fin k × Fin m, ∑ w : Fin k × Fin m,
        star (v (i, u)) * kroneckerCStarMatrix (φ 1) (ψ 1) u w * v (i, w) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_in (u : Fin k × Fin m) :
        ∑ s : p × (Fin k × Fin m),
          star (v (i, u)) * CStarMatrix.blockNonUnitalStarAlgEquiv diagOne (i, u) s * v s =
        ∑ j : p, ∑ w : Fin k × Fin m,
          star (v (i, u)) * CStarMatrix.blockNonUnitalStarAlgEquiv diagOne (i, u) (j, w) *
            v (j, w) :=
      Fintype.sum_prod_type _
    simp_rw [h_in]
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp [diagOne]
    · intro j _ hj; simp [diagOne, Ne.symm hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  exact Finset.sum_nonneg fun i _ ↦
    CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hk_nn (fun u ↦ v (i, u))

theorem minTensorMatrixNonneg_tmul {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {e : E} {f : F} (he : 0 ≤ (e : A)) (hf : 0 ≤ (f : B)) :
    MinTensorMatrixNonneg E F
      (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ e ⊗ₜ[ℂ] f)) := by
  intro k m φ ψ hφ hψ
  have h1 : (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ e ⊗ₜ[ℂ] f)).map
      (tensorCStarMatrixMap φ ψ) =
      (CStarMatrix.toOneByOne (Fin 1) ℂ _).toNonUnitalStarAlgHom
        (kroneckerCStarMatrix (φ e) (ψ f)) := by
    ext i j r s; rfl
  rw [h1]
  exact map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ _).toNonUnitalStarAlgHom
    (kroneckerCStarMatrix_nonneg (cstarMatrix_map_one_nonneg_of_cp φ hφ he)
      (cstarMatrix_map_one_nonneg_of_cp ψ hψ hf))

theorem minTensorMatrixNonneg_comm_iff {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {p : Type*} [Fintype p] (X : CStarMatrix p p (E ⊗[ℂ] F)) :
    MinTensorMatrixNonneg E F X ↔
      MinTensorMatrixNonneg F E (X.map (TensorProduct.comm ℂ E F).toLinearMap) := by
  let sw (k m : ℕ) : Fin k × Fin m ≃ Fin m × Fin k := Equiv.prodComm (Fin k) (Fin m)
  refine ⟨fun h m k ψ φ hψ hφ ↦ ?_, fun h k m φ ψ hφ hψ ↦ ?_⟩
  · have hX := h k m φ ψ hφ hψ
    have heq : (X.map (TensorProduct.comm ℂ E F).toLinearMap).map (tensorCStarMatrixMap ψ φ) =
        (X.map (tensorCStarMatrixMap φ ψ)).map
          (CStarMatrix.reindexₐ ℂ ℂ (sw k m)).toNonUnitalStarAlgHom := by
      ext i j ⟨c, a⟩ ⟨d, b⟩
      change tensorCStarMatrixMap ψ φ (TensorProduct.comm ℂ E F (X i j)) (c, a) (d, b) =
        tensorCStarMatrixMap φ ψ (X i j) (a, c) (b, d)
      induction X i j using TensorProduct.inductionOn with
      | tmul e f => simp [mul_comm]
      | add x y hx hy => simp [map_add, hx, hy]
    rw [heq]
    exact map_nonneg (CStarMatrix.mapₙₐ (CStarMatrix.reindexₐ ℂ ℂ (sw k m)).toNonUnitalStarAlgHom)
      hX
  · have hY := h m k ψ φ hψ hφ
    have heq : X.map (tensorCStarMatrixMap φ ψ) =
        ((X.map (TensorProduct.comm ℂ E F).toLinearMap).map (tensorCStarMatrixMap ψ φ)).map
          (CStarMatrix.reindexₐ ℂ ℂ (sw k m)).symm.toNonUnitalStarAlgHom := by
      ext i j ⟨a, c⟩ ⟨b, d⟩
      change tensorCStarMatrixMap φ ψ (X i j) (a, c) (b, d) =
        tensorCStarMatrixMap ψ φ (TensorProduct.comm ℂ E F (X i j)) (c, a) (d, b)
      induction X i j using TensorProduct.inductionOn with
      | tmul e f => simp [mul_comm]
      | add x y hx hy => simp [map_add, hx, hy]
    rw [heq]
    exact map_nonneg
      (CStarMatrix.mapₙₐ (CStarMatrix.reindexₐ ℂ ℂ (sw k m)).symm.toNonUnitalStarAlgHom) hY

theorem MinTensorMatrixNonneg.map {C : Type u'} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C]
    {D : Type v'} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {E' : OperatorSubsystem C} {F' : OperatorSubsystem D} {p : Type*} [Fintype p]
    {f : E →ₗ[ℂ] E'} {g : F →ₗ[ℂ] F'}
    (hf : IsCompletelyPositive f) (hg : IsCompletelyPositive g)
    {X : CStarMatrix p p (E ⊗[ℂ] F)} (hX : MinTensorMatrixNonneg E F X) :
    MinTensorMatrixNonneg E' F' (X.map (TensorProduct.map f g)) := by
  intro k m φ ψ hφ hψ
  have hφf : ∀ (r : ℕ) (M : CStarMatrix (Fin r) (Fin r) E),
      0 ≤ M.map E.subtype → 0 ≤ M.map (φ.comp f) := fun r M hM ↦ by
    have heq : M.map (φ.comp f) = (M.map f).map φ := by ext; rfl
    rw [heq]; exact hφ r (M.map f) (hf r M hM)
  have hψg : ∀ (s : ℕ) (N : CStarMatrix (Fin s) (Fin s) F),
      0 ≤ N.map F.subtype → 0 ≤ N.map (ψ.comp g) := fun s N hN ↦ by
    have heq : N.map (ψ.comp g) = (N.map g).map ψ := by ext; rfl
    rw [heq]; exact hψ s (N.map g) (hg s N hN)
  have hXfg := hX k m (φ.comp f) (ψ.comp g) hφf hψg
  have heq : (X.map (TensorProduct.map f g)).map (tensorCStarMatrixMap φ ψ) =
      X.map (tensorCStarMatrixMap (φ.comp f) (ψ.comp g)) := by
    ext i j r s
    change tensorCStarMatrixMap φ ψ (TensorProduct.map f g (X i j)) r s =
      tensorCStarMatrixMap (φ.comp f) (ψ.comp g) (X i j) r s
    induction X i j using TensorProduct.inductionOn with
    | tmul e x => simp
    | add u v hu hv => simp [map_add, hu, hv]
  rwa [heq]

private def maxTensorConeGen {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {p : Type*} (n q : ℕ) (a : CStarMatrix (Fin n) (Fin n) E)
    (b : CStarMatrix (Fin q) (Fin q) F) (δ : Matrix (Fin n × Fin q) p ℂ) :
    CStarMatrix p p (E ⊗[ℂ] F) :=
  CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
    ∑ r₁ : Fin n × Fin q, ∑ r₂ : Fin n × Fin q,
      (star (δ r₁ i) * δ r₂ j) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2)

/-- Maximal operator system tensor positivity cone `M_p(E ⊗_max F)_+`. -/
@[expose] def MaxTensorMatrixNonneg (E : OperatorSubsystem A) (F : OperatorSubsystem B)
    {p : Type*} [DecidableEq p] (X : CStarMatrix p p (E ⊗[ℂ] F)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n q : ℕ) (a : CStarMatrix (Fin n) (Fin n) E) (b : CStarMatrix (Fin q) (Fin q) F)
      (δ : Matrix (Fin n × Fin q) p ℂ),
      0 ≤ a.map E.subtype ∧ 0 ≤ b.map F.subtype ∧
      ε • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F)) + X =
        CStarMatrix.ofMatrix (Matrix.of fun i j ↦
          ∑ r₁ : Fin n × Fin q, ∑ r₂ : Fin n × Fin q,
            (star (δ r₁ i) * δ r₂ j) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2))

theorem maxTensorMatrixNonneg_def (E : OperatorSubsystem A) (F : OperatorSubsystem B)
    {p : Type*} [DecidableEq p] (X : CStarMatrix p p (E ⊗[ℂ] F)) :
    MaxTensorMatrixNonneg E F X =
      ∀ ε : ℝ, 0 < ε →
        ∃ (n q : ℕ) (a : CStarMatrix (Fin n) (Fin n) E) (b : CStarMatrix (Fin q) (Fin q) F)
          (δ : Matrix (Fin n × Fin q) p ℂ),
          0 ≤ a.map E.subtype ∧ 0 ≤ b.map F.subtype ∧
          ε • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F)) + X =
            CStarMatrix.ofMatrix (Matrix.of fun i j ↦
              ∑ r₁ : Fin n × Fin q, ∑ r₂ : Fin n × Fin q,
                (star (δ r₁ i) * δ r₂ j) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2)) := rfl

@[simp, grind =] theorem maxTensorMatrixNonneg_iff (E : OperatorSubsystem A)
    (F : OperatorSubsystem B) {p : Type*} [DecidableEq p]
    (X : CStarMatrix p p (E ⊗[ℂ] F)) :
    MaxTensorMatrixNonneg E F X ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ (n q : ℕ) (a : CStarMatrix (Fin n) (Fin n) E) (b : CStarMatrix (Fin q) (Fin q) F)
          (δ : Matrix (Fin n × Fin q) p ℂ),
          0 ≤ a.map E.subtype ∧ 0 ≤ b.map F.subtype ∧
          ε • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F)) + X =
            CStarMatrix.ofMatrix (Matrix.of fun i j ↦
              ∑ r₁ : Fin n × Fin q, ∑ r₂ : Fin n × Fin q,
                (star (δ r₁ i) * δ r₂ j) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2)) := Iff.rfl

private lemma cstarMatrix_sum_blocks_nonneg {n₁ n₂ : ℕ} {A' : Type*}
    [CStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
    {a₁ : CStarMatrix (Fin n₁) (Fin n₁) A'} {a₂ : CStarMatrix (Fin n₂) (Fin n₂) A'}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    0 ≤ (CStarMatrix.ofMatrix <| Matrix.reindex finSumFinEquiv finSumFinEquiv <|
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm a₁) 0 0 (CStarMatrix.ofMatrix.symm a₂) :
      CStarMatrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) A') := by
  let Bmat : CStarMatrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) A' :=
    CStarMatrix.ofMatrix <| Matrix.fromBlocks
      (CStarMatrix.ofMatrix.symm a₁) 0 0 (CStarMatrix.ofMatrix.symm a₂)
  have hB : 0 ≤ Bmat := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro x
    have hsplit : ∑ u : Fin n₁ ⊕ Fin n₂, ∑ v : Fin n₁ ⊕ Fin n₂,
        star (x u) * Bmat u v * x v =
        (∑ i : Fin n₁, ∑ j : Fin n₁, star (x (Sum.inl i)) * a₁ i j * x (Sum.inl j)) +
          ∑ r : Fin n₂, ∑ s : Fin n₂, star (x (Sum.inr r)) * a₂ r s * x (Sum.inr s) := by
      simp [Bmat, Fintype.sum_sum_type, Finset.sum_add_distrib]
    rw [hsplit]
    exact add_nonneg
      (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp ha₁ (fun i ↦ x (Sum.inl i)))
      (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp ha₂ (fun r ↦ x (Sum.inr r)))
  have hre : CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (CStarMatrix.ofMatrix.symm Bmat)) =
      CStarMatrix.reindexₐ ℂ A' finSumFinEquiv Bmat := by ext; rfl
  exact hre ▸ map_nonneg (CStarMatrix.reindexₐ ℂ A' finSumFinEquiv) hB

private lemma maxTensorConeGen_add {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {p : Type*} {n₁ q₁ n₂ q₂ : ℕ}
    {a₁ : CStarMatrix (Fin n₁) (Fin n₁) E} {b₁ : CStarMatrix (Fin q₁) (Fin q₁) F}
    {δ₁ : Matrix (Fin n₁ × Fin q₁) p ℂ}
    {a₂ : CStarMatrix (Fin n₂) (Fin n₂) E} {b₂ : CStarMatrix (Fin q₂) (Fin q₂) F}
    {δ₂ : Matrix (Fin n₂ × Fin q₂) p ℂ}
    (ha₁ : 0 ≤ a₁.map E.subtype) (hb₁ : 0 ≤ b₁.map F.subtype)
    (ha₂ : 0 ≤ a₂.map E.subtype) (hb₂ : 0 ≤ b₂.map F.subtype) :
    ∃ (a : CStarMatrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) E)
      (b : CStarMatrix (Fin (q₁ + q₂)) (Fin (q₁ + q₂)) F)
      (δ : Matrix (Fin (n₁ + n₂) × Fin (q₁ + q₂)) p ℂ),
      0 ≤ a.map E.subtype ∧ 0 ≤ b.map F.subtype ∧
      maxTensorConeGen n₁ q₁ a₁ b₁ δ₁ + maxTensorConeGen n₂ q₂ a₂ b₂ δ₂ =
        maxTensorConeGen (n₁ + n₂) (q₁ + q₂) a b δ := by
  let a : CStarMatrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) E :=
    CStarMatrix.ofMatrix <| Matrix.reindex finSumFinEquiv finSumFinEquiv <|
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm a₁) 0 0 (CStarMatrix.ofMatrix.symm a₂)
  let b : CStarMatrix (Fin (q₁ + q₂)) (Fin (q₁ + q₂)) F :=
    CStarMatrix.ofMatrix <| Matrix.reindex finSumFinEquiv finSumFinEquiv <|
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm b₁) 0 0 (CStarMatrix.ofMatrix.symm b₂)
  let δ : Matrix (Fin (n₁ + n₂) × Fin (q₁ + q₂)) p ℂ := Matrix.of fun r i ↦
    match finSumFinEquiv.symm r.1, finSumFinEquiv.symm r.2 with
    | Sum.inl k₁, Sum.inl m₁ => δ₁ (k₁, m₁) i
    | Sum.inr k₂, Sum.inr m₂ => δ₂ (k₂, m₂) i
    | _, _ => 0
  have ha : 0 ≤ a.map E.subtype := by
    have hmap : a.map E.subtype = CStarMatrix.ofMatrix
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (a₁.map E.subtype)) 0 0
            (CStarMatrix.ofMatrix.symm (a₂.map E.subtype)))) := by
      ext r s
      change (a r s : A) = _
      dsimp only [a, CStarMatrix.ofMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        CStarMatrix.ofMatrix_symm_apply]
      rcases finSumFinEquiv.symm r with r₁ | r₂ <;> rcases finSumFinEquiv.symm s with s₁ | s₂ <;>
        simp [E.subtype_apply]
    exact hmap ▸ cstarMatrix_sum_blocks_nonneg ha₁ ha₂
  have hb : 0 ≤ b.map F.subtype := by
    have hmap : b.map F.subtype = CStarMatrix.ofMatrix
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (b₁.map F.subtype)) 0 0
            (CStarMatrix.ofMatrix.symm (b₂.map F.subtype)))) := by
      ext r s
      change (b r s : B) = _
      dsimp only [b, CStarMatrix.ofMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        CStarMatrix.ofMatrix_symm_apply]
      rcases finSumFinEquiv.symm r with r₁ | r₂ <;> rcases finSumFinEquiv.symm s with s₁ | s₂ <;>
        simp [F.subtype_apply]
    exact hmap ▸ cstarMatrix_sum_blocks_nonneg hb₁ hb₂
  refine ⟨a, b, δ, ha, hb, ?_⟩
  ext i j
  change (∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁,
      (star (δ₁ r₁ i) * δ₁ r₂ j) • (a₁ r₁.1 r₂.1 ⊗ₜ[ℂ] b₁ r₁.2 r₂.2)) +
    (∑ r₁ : Fin n₂ × Fin q₂, ∑ r₂ : Fin n₂ × Fin q₂,
      (star (δ₂ r₁ i) * δ₂ r₂ j) • (a₂ r₁.1 r₂.1 ⊗ₜ[ℂ] b₂ r₁.2 r₂.2)) =
    ∑ r₁ : Fin (n₁ + n₂) × Fin (q₁ + q₂), ∑ r₂ : Fin (n₁ + n₂) × Fin (q₁ + q₂),
      (star (δ r₁ i) * δ r₂ j) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2)
  symm
  rw [Fintype.sum_prod_type, ← finSumFinEquiv.sum_comp]
  simp_rw [← finSumFinEquiv.sum_comp]
  have hterm (u₁ : Fin n₁ ⊕ Fin n₂) :
      ∑ v₁ : Fin q₁ ⊕ Fin q₂, ∑ r₂ : Fin (n₁ + n₂) × Fin (q₁ + q₂),
        (star (δ (finSumFinEquiv u₁, finSumFinEquiv v₁) i) * δ r₂ j) •
          (a (finSumFinEquiv u₁) r₂.1 ⊗ₜ[ℂ] b (finSumFinEquiv v₁) r₂.2) =
      ∑ v₁ : Fin q₁ ⊕ Fin q₂, ∑ u₂ : Fin n₁ ⊕ Fin n₂, ∑ v₂ : Fin q₁ ⊕ Fin q₂,
        (star (δ (finSumFinEquiv u₁, finSumFinEquiv v₁) i) *
          δ (finSumFinEquiv u₂, finSumFinEquiv v₂) j) •
          (a (finSumFinEquiv u₁) (finSumFinEquiv u₂) ⊗ₜ[ℂ]
            b (finSumFinEquiv v₁) (finSumFinEquiv v₂)) := by
    refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
    rw [Fintype.sum_prod_type, ← finSumFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [← finSumFinEquiv.sum_comp]
  simp_rw [hterm, Fintype.sum_sum_type]
  simp only [δ, a, b, Matrix.of_apply, Equiv.symm_apply_apply, CStarMatrix.ofMatrix_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, CStarMatrix.ofMatrix_symm_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, star_zero, zero_mul, mul_zero,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_smul, smul_zero, Finset.sum_const_zero,
    add_zero, zero_add]
  have h1eq : ∑ u₁ : Fin n₁, ∑ v₁ : Fin q₁, ∑ u₂ : Fin n₁, ∑ v₂ : Fin q₁,
      (star (δ₁ (u₁, v₁) i) * δ₁ (u₂, v₂) j) • (a₁ u₁ u₂ ⊗ₜ[ℂ] b₁ v₁ v₂) =
      ∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁,
        (star (δ₁ r₁ i) * δ₁ r₂ j) • (a₁ r₁.1 r₂.1 ⊗ₜ[ℂ] b₁ r₁.2 r₂.2) := by
    simp_rw [Fintype.sum_prod_type]
  have h2eq : ∑ u₁ : Fin n₂, ∑ v₁ : Fin q₂, ∑ u₂ : Fin n₂, ∑ v₂ : Fin q₂,
      (star (δ₂ (u₁, v₁) i) * δ₂ (u₂, v₂) j) • (a₂ u₁ u₂ ⊗ₜ[ℂ] b₂ v₁ v₂) =
      ∑ r₁ : Fin n₂ × Fin q₂, ∑ r₂ : Fin n₂ × Fin q₂,
        (star (δ₂ r₁ i) * δ₂ r₂ j) • (a₂ r₁.1 r₂.1 ⊗ₜ[ℂ] b₂ r₁.2 r₂.2) := by
    simp_rw [Fintype.sum_prod_type]
  rw [← h1eq, ← h2eq]

private lemma maxTensorConeGen_diagonal_tmul (E : OperatorSubsystem A)
    (F : OperatorSubsystem B) {p : Type*} [Finite p] [DecidableEq p]
    (e : E) (f : F) (he : 0 ≤ (e : A)) (hf : 0 ≤ (f : B)) :
    ∃ (n q : ℕ) (a : CStarMatrix (Fin n) (Fin n) E) (b : CStarMatrix (Fin q) (Fin q) F)
      (δ : Matrix (Fin n × Fin q) p ℂ),
      0 ≤ a.map E.subtype ∧ 0 ≤ b.map F.subtype ∧
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ e ⊗ₜ[ℂ] f) =
        maxTensorConeGen n q a b δ := by
  let : Fintype p := Fintype.ofFinite p
  let a : CStarMatrix (Fin (Fintype.card p)) (Fin (Fintype.card p)) E :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun _ ↦ e)
  let b : CStarMatrix (Fin 1) (Fin 1) F := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ f)
  let eqv : p ≃ Fin (Fintype.card p) := Fintype.equivFin p
  let δ : Matrix (Fin (Fintype.card p) × Fin 1) p ℂ :=
    Matrix.of fun r i ↦ if r.1 = eqv i then 1 else 0
  refine ⟨Fintype.card p, 1, a, b, δ, ?_, ?_, ?_⟩
  · have ha' : a.map E.subtype =
        CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin (Fintype.card p) ↦ (e : A)) := by
      ext i j; by_cases hij : i = j <;> simp [a, hij]
    rw [ha', CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro x
    have hsum : ∑ i : Fin (Fintype.card p), ∑ j : Fin (Fintype.card p),
        star (x i) * CStarMatrix.ofMatrix (Matrix.diagonal fun _ ↦ (e : A)) i j * x j =
        ∑ i : Fin (Fintype.card p), star (x i) * (e : A) * x i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    exact Finset.sum_nonneg fun i _ ↦ star_left_conjugate_nonneg he (x i)
  · have hb' : b.map F.subtype =
        (CStarMatrix.toOneByOne (Fin 1) ℂ B).toNonUnitalStarAlgHom (f : B) := by ext; rfl
    exact hb' ▸ map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ B).toNonUnitalStarAlgHom hf
  · ext i j
    simp only [CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply, maxTensorConeGen,
      Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      have h1 : ∑ r₁ : Fin (Fintype.card p) × Fin 1, ∑ r₂ : Fin (Fintype.card p) × Fin 1,
          (star (δ r₁ i) * δ r₂ i) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2) =
          a (eqv i) (eqv i) ⊗ₜ[ℂ] b 0 0 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Fin.sum_univ_one]
        rw [Finset.sum_eq_single (eqv i)]
        · rw [Finset.sum_eq_single (eqv i)]
          · simp [δ]
          · intro y _ hy; simp [δ, hy]
          · intro hy; exact absurd (Finset.mem_univ _) hy
        · intro x _ hx; simp [δ, hx]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      rw [h1]
      simp [a, b]
    · simp only [hij, ↓reduceIte]
      symm
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_one]
      rw [Finset.sum_eq_single (eqv i)]
      · rw [Finset.sum_eq_single (eqv j)]
        · have heij : eqv i ≠ eqv j := eqv.injective.ne hij
          simp [a, heij]
        · intro y _ hy; simp [δ, hy]
        · intro hy; exact absurd (Finset.mem_univ _) hy
      · intro x _ hx; simp [δ, hx]
      · intro hx; exact absurd (Finset.mem_univ _) hx

private lemma maxTensorMatrixNonneg_exists_exact_diag_one (E : OperatorSubsystem A)
    (F : OperatorSubsystem B) {p : Type*} [Finite p] [DecidableEq p] {ε : ℝ} (hε : 0 < ε) :
    ∃ (n q : ℕ) (a : CStarMatrix (Fin n) (Fin n) E) (b : CStarMatrix (Fin q) (Fin q) F)
      (δ : Matrix (Fin n × Fin q) p ℂ),
      0 ≤ a.map E.subtype ∧ 0 ≤ b.map F.subtype ∧
      ε • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F)) =
        maxTensorConeGen n q a b δ := by
  let eε : E := (ε : ℂ) • (1 : E)
  have heε : 0 ≤ (eε : A) := by
    change 0 ≤ (ε : ℂ) • (1 : A)
    rw [Complex.coe_smul]
    exact smul_nonneg hε.le zero_le_one
  obtain ⟨n, q, a, b, δ, ha, hb, hEq⟩ :=
    maxTensorConeGen_diagonal_tmul E F (p := p) eε (1 : F) heε zero_le_one
  refine ⟨n, q, a, b, δ, ha, hb, ?_⟩
  have hdiag : ε • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F)) =
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ eε ⊗ₜ[ℂ] (1 : F)) := by
    ext i j
    by_cases hij : i = j <;> simp [eε, hij, TensorProduct.smul_tmul']
  rwa [hdiag]

theorem maxTensorMatrixNonneg_zero (E : OperatorSubsystem A) (F : OperatorSubsystem B)
    {p : Type*} [Finite p] [DecidableEq p] :
    MaxTensorMatrixNonneg E F (0 : CStarMatrix p p (E ⊗[ℂ] F)) := fun ε hε ↦ by
  simpa only [add_zero, maxTensorConeGen] using
    maxTensorMatrixNonneg_exists_exact_diag_one E F (p := p) hε

theorem maxTensorMatrixNonneg_add {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {p : Type*} [DecidableEq p] {X Y : CStarMatrix p p (E ⊗[ℂ] F)}
    (hX : MaxTensorMatrixNonneg E F X) (hY : MaxTensorMatrixNonneg E F Y) :
    MaxTensorMatrixNonneg E F (X + Y) := by
  intro ε hε
  obtain ⟨n₁, q₁, a₁, b₁, δ₁, ha₁, hb₁, h1⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨n₂, q₂, a₂, b₂, δ₂, ha₂, hb₂, h2⟩ := hY (ε / 2) (half_pos hε)
  obtain ⟨a, b, δ, ha, hb, hadd⟩ := maxTensorConeGen_add ha₁ hb₁ ha₂ hb₂
  refine ⟨n₁ + n₂, q₁ + q₂, a, b, δ, ha, hb, ?_⟩
  have hsum : ε • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F)) +
      (X + Y) =
      ((ε / 2) • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F)) + X) +
        ((ε / 2) • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F)) +
          Y) := by
    have hhalf : ε = ε / 2 + ε / 2 := (add_halves ε).symm
    conv_lhs => rw [hhalf, add_smul]
    abel
  rw [hsum, h1, h2]
  exact hadd

theorem maxTensorMatrixNonneg_real_smul {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {p : Type*} [Finite p] [DecidableEq p] {c : ℝ} (hc : 0 ≤ c)
    {X : CStarMatrix p p (E ⊗[ℂ] F)} (hX : MaxTensorMatrixNonneg E F X) :
    MaxTensorMatrixNonneg E F (c • X) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa using maxTensorMatrixNonneg_zero E F
  · intro ε hε
    obtain ⟨n, q, a, b, δ, ha, hb, hEq⟩ := hX (ε / c) (div_pos hε hc_pos)
    refine ⟨n, q, c • a, b, δ, ?_, hb, ?_⟩
    · have ha' : (c • a).map E.subtype = c • a.map E.subtype := by
        ext i j; simp
      exact ha' ▸ smul_nonneg hc ha
    · have h1 : ε • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F)) +
          c • X = c • ((ε / c) • CStarMatrix.ofMatrix
            (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F)) + X) := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ hc_pos.ne']
      rw [h1, hEq]
      ext i j
      simp only [CStarMatrix.smul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
      change (c : ℂ) • ((star (δ r₁ i) * δ r₂ j) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2)) =
        (star (δ r₁ i) * δ r₂ j) • (((c : ℂ) • a r₁.1 r₂.1) ⊗ₜ[ℂ] b r₁.2 r₂.2)
      rw [smul_smul, mul_comm (c : ℂ), ← smul_smul, TensorProduct.smul_tmul']

theorem maxTensorMatrixNonneg_diag_one (E : OperatorSubsystem A) (F : OperatorSubsystem B)
    {p : Type*} [Finite p] [DecidableEq p] :
    MaxTensorMatrixNonneg E F
      (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F))) := by
  intro ε hε
  have hsum : ε • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F)) +
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F)) =
      (ε + 1) • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F)) := by
    rw [add_smul, one_smul]
  rw [hsum]
  exact maxTensorMatrixNonneg_exists_exact_diag_one E F (p := p) (by linarith)

theorem maxTensorMatrixNonneg_tmul {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {e : E} {f : F} (he : 0 ≤ (e : A)) (hf : 0 ≤ (f : B)) :
    MaxTensorMatrixNonneg E F
      (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ e ⊗ₜ[ℂ] f)) := by
  intro ε hε
  obtain ⟨n₁, q₁, a₁, b₁, δ₁, ha₁, hb₁, h1⟩ :=
    maxTensorMatrixNonneg_exists_exact_diag_one E F (p := Fin 1) hε
  obtain ⟨n₂, q₂, a₂, b₂, δ₂, ha₂, hb₂, h2⟩ :=
    maxTensorConeGen_diagonal_tmul E F (p := Fin 1) e f he hf
  obtain ⟨a, b, δ, ha, hb, hadd⟩ := maxTensorConeGen_add ha₁ hb₁ ha₂ hb₂
  have h2' : CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ e ⊗ₜ[ℂ] f) =
      maxTensorConeGen n₂ q₂ a₂ b₂ δ₂ := by
    rw [← h2]; ext i j; fin_cases i; fin_cases j; simp
  refine ⟨n₁ + n₂, q₁ + q₂, a, b, δ, ha, hb, ?_⟩
  rw [h1, h2']
  exact hadd

private lemma maxTensorMatrixNonneg_comm_forward {p : Type*} [DecidableEq p]
    {A₁ : Type*} [CStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    {B₁ : Type*} [CStarAlgebra B₁] [PartialOrder B₁] [StarOrderedRing B₁]
    {E₁ : OperatorSubsystem A₁} {F₁ : OperatorSubsystem B₁}
    (Z : CStarMatrix p p (E₁ ⊗[ℂ] F₁)) (hZ : MaxTensorMatrixNonneg E₁ F₁ Z) :
    MaxTensorMatrixNonneg F₁ E₁ (Z.map (TensorProduct.comm ℂ E₁ F₁).toLinearMap) := by
  intro ε hε
  obtain ⟨n, q, a, b, δ, ha, hb, hEq⟩ := hZ ε hε
  let δ' : Matrix (Fin q × Fin n) p ℂ := Matrix.of fun r i ↦ δ (r.2, r.1) i
  refine ⟨q, n, b, a, δ', hb, ha, ?_⟩
  have hmap := congrArg (fun M : CStarMatrix p p (E₁ ⊗[ℂ] F₁) ↦
    M.map (TensorProduct.comm ℂ E₁ F₁).toLinearMap) hEq
  have hlhs : (ε • CStarMatrix.ofMatrix
      (Matrix.diagonal fun _ : p ↦ (1 : E₁) ⊗ₜ[ℂ] (1 : F₁)) + Z).map
      (TensorProduct.comm ℂ E₁ F₁).toLinearMap =
      ε • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : F₁) ⊗ₜ[ℂ] (1 : E₁)) +
        Z.map (TensorProduct.comm ℂ E₁ F₁).toLinearMap := by
    ext i j
    change TensorProduct.comm ℂ E₁ F₁ (ε • _ + Z i j) = _
    rw [map_add, LinearMapClass.map_smul_of_tower]
    by_cases hij : i = j <;> simp [hij]
  rw [← hlhs, hmap]
  ext i j
  change TensorProduct.comm ℂ E₁ F₁ _ = _
  simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, map_sum, map_smul,
    TensorProduct.comm_tmul, δ']
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  trans (∑ c : Fin q, ∑ r : Fin n, ∑ d : Fin q, ∑ s : Fin n,
      (star (δ (r, c) i) * δ (s, d) j) • (b c d ⊗ₜ[ℂ] a r s))
  · refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  · symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fintype.sum_prod_type]

theorem maxTensorMatrixNonneg_comm_iff {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {p : Type*} [DecidableEq p] (X : CStarMatrix p p (E ⊗[ℂ] F)) :
    MaxTensorMatrixNonneg E F X ↔
      MaxTensorMatrixNonneg F E (X.map (TensorProduct.comm ℂ E F).toLinearMap) := by
  refine ⟨fun h ↦ maxTensorMatrixNonneg_comm_forward X h, fun h ↦ ?_⟩
  have hback := maxTensorMatrixNonneg_comm_forward
    (X.map (TensorProduct.comm ℂ E F).toLinearMap) h
  have hX : (X.map (TensorProduct.comm ℂ E F).toLinearMap).map
      (TensorProduct.comm ℂ F E).toLinearMap = X := by
    ext i j; simp [TensorProduct.comm_comm]
  rwa [hX] at hback

theorem MaxTensorMatrixNonneg.map {C : Type u'} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C]
    {D : Type v'} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {E' : OperatorSubsystem C} {F' : OperatorSubsystem D} {p : Type*} [Finite p] [DecidableEq p]
    {f : E →ₗ[ℂ] E'} {g : F →ₗ[ℂ] F'}
    (hf : IsCompletelyPositive f) (hg : IsCompletelyPositive g)
    {X : CStarMatrix p p (E ⊗[ℂ] F)} (hX : MaxTensorMatrixNonneg E F X) :
    MaxTensorMatrixNonneg E' F' (X.map (TensorProduct.map f g)) := by
  intro ε hε
  have hf1 : 0 ≤ (f 1 : C) := hf.isPositive 1 zero_le_one
  have hg1 : 0 ≤ (g 1 : D) := hg.isPositive 1 zero_le_one
  let M : ℝ := ‖(f 1 : C)‖ * ‖(g 1 : D)‖ + 1
  have hM_pos : 0 < M := by positivity
  let ε₁ : ℝ := ε / M
  have hε₁ : 0 < ε₁ := div_pos hε hM_pos
  have hε₂ : 0 < ε - ε₁ * (‖(f 1 : C)‖ * ‖(g 1 : D)‖) := by
    dsimp only [ε₁, M]
    have hlt : ‖(f 1 : C)‖ * ‖(g 1 : D)‖ < ‖(f 1 : C)‖ * ‖(g 1 : D)‖ + 1 := by linarith
    have hmul : ε / (‖(f 1 : C)‖ * ‖(g 1 : D)‖ + 1) * (‖(f 1 : C)‖ * ‖(g 1 : D)‖) < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hM_pos]
      nlinarith
    linarith
  obtain ⟨n₁, q₁, a₁, b₁, δ₁, ha₁, hb₁, hX₁⟩ := hX ε₁ hε₁
  let dE : C := ‖(f 1 : C)‖ • (1 : C) - (f 1 : C)
  have hdE_nn : 0 ≤ dE := by
    have hle := (IsSelfAdjoint.of_nonneg hf1).le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one] at hle
    exact sub_nonneg.mpr hle
  let dF : D := ‖(g 1 : D)‖ • (1 : D) - (g 1 : D)
  have hdF_nn : 0 ≤ dF := by
    have hle := (IsSelfAdjoint.of_nonneg hg1).le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one] at hle
    exact sub_nonneg.mpr hle
  let dE' : E' := ⟨dE, sub_mem (E'.real_smul_mem _ E'.one_mem') (f 1).2⟩
  let dF' : F' := ⟨dF, sub_mem (F'.real_smul_mem _ F'.one_mem') (g 1).2⟩
  have hid : ((‖(f 1 : C)‖ * ‖(g 1 : D)‖) : ℂ) • ((1 : E') ⊗ₜ[ℂ] (1 : F')) -
      (f 1 ⊗ₜ[ℂ] g 1) =
      dE' ⊗ₜ[ℂ] (‖(g 1 : D)‖ • (1 : F')) + (f 1) ⊗ₜ[ℂ] dF' := by
    have hf1_eq : (‖(f 1 : C)‖ : ℂ) • (1 : E') = dE' + f 1 := by
      apply Subtype.ext; change (‖(f 1 : C)‖ : ℂ) • (1 : C) = dE + (f 1 : C)
      simp [dE, Complex.coe_smul]
    have hg1_eq : (‖(g 1 : D)‖ : ℂ) • (1 : F') = dF' + g 1 := by
      apply Subtype.ext; change (‖(g 1 : D)‖ : ℂ) • (1 : D) = dF + (g 1 : D)
      simp [dF, Complex.coe_smul]
    calc ((‖(f 1 : C)‖ * ‖(g 1 : D)‖) : ℂ) • ((1 : E') ⊗ₜ[ℂ] (1 : F')) - f 1 ⊗ₜ[ℂ] g 1
        = ((‖(f 1 : C)‖ : ℂ) • (1 : E')) ⊗ₜ[ℂ] ((‖(g 1 : D)‖ : ℂ) • (1 : F')) -
            f 1 ⊗ₜ[ℂ] g 1 := by
            rw [TensorProduct.smul_tmul_smul]
      _ = (dE' + f 1) ⊗ₜ[ℂ] ((‖(g 1 : D)‖ : ℂ) • (1 : F')) - f 1 ⊗ₜ[ℂ] g 1 := by rw [hf1_eq]
      _ = dE' ⊗ₜ[ℂ] (‖(g 1 : D)‖ • (1 : F')) +
            (f 1 ⊗ₜ[ℂ] ((‖(g 1 : D)‖ : ℂ) • (1 : F')) - f 1 ⊗ₜ[ℂ] g 1) := by
            rw [TensorProduct.add_tmul, ← Complex.coe_smul]; abel
      _ = dE' ⊗ₜ[ℂ] (‖(g 1 : D)‖ • (1 : F')) + f 1 ⊗ₜ[ℂ] dF' := by
            congr 1; rw [← TensorProduct.tmul_sub, hg1_eq, add_sub_cancel_right]
  have hrem_le : 0 ≤ (‖(g 1 : D)‖ • (1 : F') : D) := by
    change 0 ≤ ‖(g 1 : D)‖ • (1 : D); exact smul_nonneg (norm_nonneg _) zero_le_one
  obtain ⟨n₀, q₀, a₀, b₀, δ₀, ha₀, hb₀, h0⟩ :=
    maxTensorMatrixNonneg_exists_exact_diag_one E' F' (p := p) hε₂
  obtain ⟨n₂, q₂, a₂, b₂, δ₂, ha₂, hb₂, h2⟩ :=
    maxTensorConeGen_diagonal_tmul E' F' (p := p) (ε₁ • dE') (‖(g 1 : D)‖ • (1 : F'))
      (by change 0 ≤ ε₁ • dE; exact smul_nonneg hε₁.le hdE_nn) hrem_le
  obtain ⟨n₃, q₃, a₃, b₃, δ₃, ha₃, hb₃, h3⟩ :=
    maxTensorConeGen_diagonal_tmul E' F' (p := p) (ε₁ • f 1) dF'
      (by change 0 ≤ ε₁ • (f 1 : C); exact smul_nonneg hε₁.le hf1) hdF_nn
  obtain ⟨a₂₃, b₂₃, δ₂₃, ha₂₃, hb₂₃, h₂₃⟩ := maxTensorConeGen_add ha₂ hb₂ ha₃ hb₃
  obtain ⟨a₀₂₃, b₀₂₃, δ₀₂₃, ha₀₂₃, hb₀₂₃, h₀₂₃⟩ := maxTensorConeGen_add ha₀ hb₀ ha₂₃ hb₂₃
  obtain ⟨a, b, δ, ha, hb, hall⟩ :=
    maxTensorConeGen_add ha₀₂₃ hb₀₂₃ (hf n₁ a₁ ha₁) (hg q₁ b₁ hb₁)
  refine ⟨_, _, a, b, δ, ha, hb, ?_⟩
  have hmap := congrArg (fun Z : CStarMatrix p p (E ⊗[ℂ] F) ↦
    Z.map (TensorProduct.map f g)) hX₁
  have hlhs : (ε₁ • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F)) +
      X).map (TensorProduct.map f g) =
      ε₁ • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ f 1 ⊗ₜ[ℂ] g 1) +
        X.map (TensorProduct.map f g) := by
    ext i j
    change TensorProduct.map f g (ε₁ • _ + X i j) = _
    rw [map_add, LinearMapClass.map_smul_of_tower]
    by_cases hij : i = j <;> simp [hij]
  have hrhs : (CStarMatrix.ofMatrix (Matrix.of fun i j ↦
      ∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁,
        (star (δ₁ r₁ i) * δ₁ r₂ j) • (a₁ r₁.1 r₂.1 ⊗ₜ[ℂ] b₁ r₁.2 r₂.2))).map
      (TensorProduct.map f g) = maxTensorConeGen n₁ q₁ (a₁.map f) (b₁.map g) δ₁ := by
    ext i j
    simp [maxTensorConeGen, map_sum, map_smul, TensorProduct.map_tmul]
  rw [hlhs, hrhs] at hmap
  have hdiag_split :
      ε • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E') ⊗ₜ[ℂ] (1 : F')) =
      (ε - ε₁ * (‖(f 1 : C)‖ * ‖(g 1 : D)‖)) •
        CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E') ⊗ₜ[ℂ] (1 : F')) +
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (ε₁ • dE') ⊗ₜ[ℂ] (‖(g 1 : D)‖ • (1 : F'))) +
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (ε₁ • f 1) ⊗ₜ[ℂ] dF') +
      ε₁ • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ f 1 ⊗ₜ[ℂ] g 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.ofMatrix_apply,
        Matrix.diagonal_apply_eq]
      have h1 : (ε₁ • dE') ⊗ₜ[ℂ] (‖(g 1 : D)‖ • (1 : F')) +
          ((ε₁ • f 1) ⊗ₜ[ℂ] dF' + ε₁ • (f 1 ⊗ₜ[ℂ] g 1)) =
          (ε₁ * (‖(f 1 : C)‖ * ‖(g 1 : D)‖)) • ((1 : E') ⊗ₜ[ℂ] (1 : F')) := by
        calc (ε₁ • dE') ⊗ₜ[ℂ] (‖(g 1 : D)‖ • (1 : F')) +
              ((ε₁ • f 1) ⊗ₜ[ℂ] dF' + ε₁ • (f 1 ⊗ₜ[ℂ] g 1))
            = (ε₁ : ℂ) • (dE' ⊗ₜ[ℂ] (‖(g 1 : D)‖ • (1 : F')) + f 1 ⊗ₜ[ℂ] dF') +
                (ε₁ : ℂ) • (f 1 ⊗ₜ[ℂ] g 1) := by
                simp only [Complex.coe_smul, TensorProduct.smul_tmul', smul_add]; abel
          _ = (ε₁ : ℂ) • ((‖(f 1 : C)‖ * ‖(g 1 : D)‖ : ℂ) • ((1 : E') ⊗ₜ[ℂ] (1 : F')) -
                f 1 ⊗ₜ[ℂ] g 1) + (ε₁ : ℂ) • (f 1 ⊗ₜ[ℂ] g 1) := by rw [← hid]
          _ = (ε₁ * (‖(f 1 : C)‖ * ‖(g 1 : D)‖)) • ((1 : E') ⊗ₜ[ℂ] (1 : F')) := by
                rw [smul_sub, sub_add_cancel, smul_smul, ← Complex.ofReal_mul,
                  ← Complex.ofReal_mul, TensorProduct.smul_tmul', Complex.coe_smul,
                  ← TensorProduct.smul_tmul']
      rw [add_assoc, add_assoc, h1, ← add_smul, sub_add_cancel]
    · simp [hij]
  calc ε • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E') ⊗ₜ[ℂ] (1 : F')) +
        X.map (TensorProduct.map f g)
      = ((ε - ε₁ * (‖(f 1 : C)‖ * ‖(g 1 : D)‖)) •
          CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (1 : E') ⊗ₜ[ℂ] (1 : F')) +
          (CStarMatrix.ofMatrix
            (Matrix.diagonal fun _ : p ↦ (ε₁ • dE') ⊗ₜ[ℂ] (‖(g 1 : D)‖ • (1 : F'))) +
           CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ (ε₁ • f 1) ⊗ₜ[ℂ] dF'))) +
          (ε₁ • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦ f 1 ⊗ₜ[ℂ] g 1) +
            X.map (TensorProduct.map f g)) := by rw [hdiag_split]; abel
    _ = maxTensorConeGen _ _ a₀₂₃ b₀₂₃ δ₀₂₃ + maxTensorConeGen n₁ q₁ (a₁.map f) (b₁.map g) δ₁ := by
          rw [h0, h2, h3, h₂₃, h₀₂₃, hmap]
    _ = maxTensorConeGen _ _ a b δ := hall

theorem MinTensorMatrixNonneg.of_max {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {p : Type*} [Fintype p] [DecidableEq p] {X : CStarMatrix p p (E ⊗[ℂ] F)}
    (hX : MaxTensorMatrixNonneg E F X) : MinTensorMatrixNonneg E F X := by
  intro k m φ ψ hφ hψ
  let t : CStarMatrix (Fin k × Fin m) (Fin k × Fin m) ℂ :=
    tensorCStarMatrixMap φ ψ ((1 : E) ⊗ₜ[ℂ] (1 : F))
  have ht_sa : IsSelfAdjoint t := by
    have h1 : MinTensorMatrixNonneg E F
        (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin 1 ↦ (1 : E) ⊗ₜ[ℂ] (1 : F))) :=
      minTensorMatrixNonneg_diag_one E F
    have hpos := h1 k m φ ψ hφ hψ
    have heq : (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin 1 ↦
        (1 : E) ⊗ₜ[ℂ] (1 : F))).map (tensorCStarMatrixMap φ ψ) =
        (CStarMatrix.toOneByOne (Fin 1) ℂ _).toNonUnitalStarAlgHom t := by
      ext i j r s; fin_cases i; fin_cases j
      change tensorCStarMatrixMap φ ψ ((1 : E) ⊗ₜ[ℂ] (1 : F)) r s = t r s
      rfl
    rw [heq] at hpos
    exact IsSelfAdjoint.of_nonneg <|
      (CStarMatrix.toOneByOne (Fin 1) ℂ _).symm_apply_apply t ▸
        map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ _).symm.toNonUnitalStarAlgHom hpos
  let c : ℝ := ‖t‖
  have hle : t ≤ c • (1 : CStarMatrix (Fin k × Fin m) (Fin k × Fin m) ℂ) := by
    have h := ht_sa.le_algebraMap_norm_self
    rwa [Algebra.algebraMap_eq_smul_one] at h
  have hseq (n : ℕ) : 0 ≤ X.map (tensorCStarMatrixMap φ ψ) +
      ((((n : ℝ) + 1)⁻¹ * c) : ℝ) •
        (1 : CStarMatrix p p (CStarMatrix (Fin k × Fin m) (Fin k × Fin m) ℂ)) := by
    have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨n₁, q₁, a, b, δ, ha, hb, hEq⟩ := hX _ hε
    have hmap := congrArg (fun M : CStarMatrix p p (E ⊗[ℂ] F) ↦
      M.map (tensorCStarMatrixMap φ ψ)) hEq
    have hrhs_nn : 0 ≤ (CStarMatrix.ofMatrix (Matrix.of fun i j ↦
        ∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁,
          (star (δ r₁ i) * δ r₂ j) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2))).map
        (tensorCStarMatrixMap φ ψ) := by
      let Bmat : CStarMatrix (Fin n₁ × Fin q₁) (Fin n₁ × Fin q₁)
          (CStarMatrix (Fin k × Fin m) (Fin k × Fin m) ℂ) :=
        CStarMatrix.ofMatrix <| Matrix.of fun r₁ r₂ ↦
          kroneckerCStarMatrix (φ (a r₁.1 r₂.1)) (ψ (b r₁.2 r₂.2))
      have hBmat : 0 ≤ Bmat := cstarMatrix_block_kronecker_nonneg a b ha hb φ ψ hφ hψ
      rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
        CStarMatrix.nonneg_iff_forall_sum_nonneg]
      intro w
      let y : (Fin n₁ × Fin q₁) × (Fin k × Fin m) → ℂ := fun s ↦
        ∑ i : p, δ s.1 i * w (i, s.2)
      have hy := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
        ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff Bmat).mpr hBmat) y
      have hsum : ∑ u₁ : p × (Fin k × Fin m), ∑ u₂ : p × (Fin k × Fin m),
          star (w u₁) * (CStarMatrix.blockNonUnitalStarAlgEquiv
            ((CStarMatrix.ofMatrix (Matrix.of fun i j ↦
              ∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁,
                (star (δ r₁ i) * δ r₂ j) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2))).map
              (tensorCStarMatrixMap φ ψ)) u₁ u₂) * w u₂ =
          ∑ s₁ : (Fin n₁ × Fin q₁) × (Fin k × Fin m),
            ∑ s₂ : (Fin n₁ × Fin q₁) × (Fin k × Fin m),
              star (y s₁) * CStarMatrix.blockNonUnitalStarAlgEquiv Bmat s₁ s₂ * y s₂ := by
        let F : (Fin n₁ × Fin q₁) → (Fin n₁ × Fin q₁) → p → p →
            (Fin k × Fin m) → (Fin k × Fin m) → ℂ := fun r₁ r₂ i j u v ↦
          star (δ r₁ i * w (i, u)) * Bmat r₁ r₂ u v * (δ r₂ j * w (j, v))
        have hLHS : ∑ u₁ : p × (Fin k × Fin m), ∑ u₂ : p × (Fin k × Fin m),
            star (w u₁) * (CStarMatrix.blockNonUnitalStarAlgEquiv
              ((CStarMatrix.ofMatrix (Matrix.of fun i j ↦
                ∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁,
                  (star (δ r₁ i) * δ r₂ j) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2))).map
                (tensorCStarMatrixMap φ ψ)) u₁ u₂) * w u₂ =
            ∑ u : Fin k × Fin m, ∑ v : Fin k × Fin m,
              ∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁,
                ∑ i : p, ∑ j : p, F r₁ r₂ i j u v := by
          rw [Fintype.sum_prod_type]
          have h_in (i : p) (u : Fin k × Fin m) :
              ∑ u₂ : p × (Fin k × Fin m),
                star (w (i, u)) * (CStarMatrix.blockNonUnitalStarAlgEquiv
                  ((CStarMatrix.ofMatrix (Matrix.of fun i j ↦
                    ∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁,
                      (star (δ r₁ i) * δ r₂ j) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2))).map
                    (tensorCStarMatrixMap φ ψ)) (i, u) u₂) * w u₂ =
              ∑ j : p, ∑ v : Fin k × Fin m,
                star (w (i, u)) * (CStarMatrix.blockNonUnitalStarAlgEquiv
                  ((CStarMatrix.ofMatrix (Matrix.of fun i j ↦
                    ∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁,
                      (star (δ r₁ i) * δ r₂ j) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2))).map
                    (tensorCStarMatrixMap φ ψ)) (i, u) (j, v)) * w (j, v) :=
            Fintype.sum_prod_type _
          simp_rw [h_in]
          have hpt (i : p) (u : Fin k × Fin m) (j : p) (v : Fin k × Fin m) :
              star (w (i, u)) * (CStarMatrix.blockNonUnitalStarAlgEquiv
                ((CStarMatrix.ofMatrix (Matrix.of fun i j ↦
                  ∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁,
                    (star (δ r₁ i) * δ r₂ j) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2))).map
                  (tensorCStarMatrixMap φ ψ)) (i, u) (j, v)) * w (j, v) =
                ∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁, F r₁ r₂ i j u v := by
            simp only [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply,
              CStarMatrix.ofMatrix_apply, Matrix.of_apply, map_sum, map_smul,
              CStarMatrix.sum_apply, CStarMatrix.smul_apply, tensorCStarMatrixMap_tmul,
              smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
            simp only [F, Bmat, kroneckerCStarMatrix, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
              star_mul]
            ring
          simp_rw [hpt]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          trans (∑ i : p, ∑ v : Fin k × Fin m, ∑ j : p,
              ∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁, F r₁ r₂ i j u v)
          · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          trans (∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁, ∑ i : p, ∑ j : p,
              F r₁ r₂ i j u v)
          · trans (∑ i : p, ∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁, ∑ j : p,
                F r₁ r₂ i j u v)
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              trans (∑ r₁ : Fin n₁ × Fin q₁, ∑ j : p, ∑ r₂ : Fin n₁ × Fin q₁, F r₁ r₂ i j u v)
              · exact Finset.sum_comm
              · exact Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_comm
            · trans (∑ r₁ : Fin n₁ × Fin q₁, ∑ i : p, ∑ r₂ : Fin n₁ × Fin q₁, ∑ j : p,
                  F r₁ r₂ i j u v)
              · exact Finset.sum_comm
              · exact Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_comm
          rfl
        have hRHS : ∑ s₁ : (Fin n₁ × Fin q₁) × (Fin k × Fin m),
            ∑ s₂ : (Fin n₁ × Fin q₁) × (Fin k × Fin m),
              star (y s₁) * CStarMatrix.blockNonUnitalStarAlgEquiv Bmat s₁ s₂ * y s₂ =
            ∑ u : Fin k × Fin m, ∑ v : Fin k × Fin m,
              ∑ r₁ : Fin n₁ × Fin q₁, ∑ r₂ : Fin n₁ × Fin q₁,
                ∑ i : p, ∑ j : p, F r₁ r₂ i j u v := by
          rw [Fintype.sum_prod_type]
          have h2_in (r₁ : Fin n₁ × Fin q₁) (u : Fin k × Fin m) :
              ∑ s₂ : (Fin n₁ × Fin q₁) × (Fin k × Fin m),
                star (y (r₁, u)) * CStarMatrix.blockNonUnitalStarAlgEquiv Bmat (r₁, u) s₂ * y s₂ =
              ∑ r₂ : Fin n₁ × Fin q₁, ∑ v : Fin k × Fin m,
                star (y (r₁, u)) * CStarMatrix.blockNonUnitalStarAlgEquiv Bmat (r₁, u) (r₂, v) *
                  y (r₂, v) :=
            Fintype.sum_prod_type _
          simp_rw [h2_in]
          have h2_pt (r₁ : Fin n₁ × Fin q₁) (u : Fin k × Fin m)
              (r₂ : Fin n₁ × Fin q₁) (v : Fin k × Fin m) :
              star (y (r₁, u)) * CStarMatrix.blockNonUnitalStarAlgEquiv Bmat (r₁, u) (r₂, v) *
                y (r₂, v) = ∑ i : p, ∑ j : p, F r₁ r₂ i j u v := by
            simp only [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, y, star_sum,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
          simp_rw [h2_pt]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          trans (∑ r₁ : Fin n₁ × Fin q₁, ∑ v : Fin k × Fin m, ∑ r₂ : Fin n₁ × Fin q₁,
              ∑ i : p, ∑ j : p, F r₁ r₂ i j u v)
          · exact Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_comm
          exact Finset.sum_comm
        exact hLHS.trans hRHS.symm
      rw [hsum]; exact hy
    have hdiag_le : (((n : ℝ) + 1)⁻¹ • CStarMatrix.ofMatrix
        (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F))).map (tensorCStarMatrixMap φ ψ) ≤
        ((((n : ℝ) + 1)⁻¹ * c) : ℝ) •
          (1 : CStarMatrix p p (CStarMatrix (Fin k × Fin m) (Fin k × Fin m) ℂ)) := by
      have hdiff : ((((n : ℝ) + 1)⁻¹ * c) : ℝ) •
          (1 : CStarMatrix p p (CStarMatrix (Fin k × Fin m) (Fin k × Fin m) ℂ)) -
          (((n : ℝ) + 1)⁻¹ • CStarMatrix.ofMatrix
            (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F))).map
            (tensorCStarMatrixMap φ ψ) =
          ((n : ℝ) + 1)⁻¹ • CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦
            c • (1 : CStarMatrix (Fin k × Fin m) (Fin k × Fin m) ℂ) - t) := by
        ext i j r s
        by_cases hij : i = j <;> simp [t, hij, Complex.real_smul]; ring
      rw [← sub_nonneg, hdiff]
      refine smul_nonneg hε.le ?_
      rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
        CStarMatrix.nonneg_iff_forall_sum_nonneg]
      intro v
      have hsum : ∑ u₁ : p × (Fin k × Fin m), ∑ u₂ : p × (Fin k × Fin m),
          star (v u₁) * CStarMatrix.blockNonUnitalStarAlgEquiv
            (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦
              c • (1 : CStarMatrix (Fin k × Fin m) (Fin k × Fin m) ℂ) - t)) u₁ u₂ * v u₂ =
          ∑ i : p, ∑ r : Fin k × Fin m, ∑ s : Fin k × Fin m,
            star (v (i, r)) * (c • (1 : CStarMatrix (Fin k × Fin m) (Fin k × Fin m) ℂ) - t) r s *
              v (i, s) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h3_in (r : Fin k × Fin m) :
            ∑ u₂ : p × (Fin k × Fin m),
              star (v (i, r)) * CStarMatrix.blockNonUnitalStarAlgEquiv
                (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦
                  c • (1 : CStarMatrix (Fin k × Fin m) (Fin k × Fin m) ℂ) - t))
                (i, r) u₂ * v u₂ =
            ∑ j : p, ∑ s : Fin k × Fin m,
              star (v (i, r)) * CStarMatrix.blockNonUnitalStarAlgEquiv
                (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : p ↦
                  c • (1 : CStarMatrix (Fin k × Fin m) (Fin k × Fin m) ℂ) - t))
                (i, r) (j, s) * v (j, s) :=
          Fintype.sum_prod_type _
        simp_rw [h3_in]
        rw [Finset.sum_comm, Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum]
      exact Finset.sum_nonneg fun i _ ↦
        CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (sub_nonneg.mpr hle) (fun r ↦ v (i, r))
    have hsplit : ((((n : ℝ) + 1)⁻¹) • CStarMatrix.ofMatrix
        (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F)) + X).map
        (tensorCStarMatrixMap φ ψ) =
        ((((n : ℝ) + 1)⁻¹) • CStarMatrix.ofMatrix
          (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F))).map
          (tensorCStarMatrixMap φ ψ) + X.map (tensorCStarMatrixMap φ ψ) := by
      ext i j r s
      simp only [CStarMatrix.add_apply, CStarMatrix.map_apply, CStarMatrix.smul_apply, map_add]
    rw [hsplit] at hmap
    have hnn : 0 ≤ ((((n : ℝ) + 1)⁻¹) • CStarMatrix.ofMatrix
        (Matrix.diagonal fun _ : p ↦ (1 : E) ⊗ₜ[ℂ] (1 : F))).map (tensorCStarMatrixMap φ ψ) +
        X.map (tensorCStarMatrixMap φ ψ) := hmap ▸ hrhs_nn
    exact hnn.trans (add_le_add_left hdiag_le _ |>.trans (by rw [add_comm]))
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * c) Filter.atTop (𝓝 0) := by
    have hadd : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h0 := tendsto_inv_atTop_zero.comp hadd
    simpa using h0.mul (tendsto_const_nhds (x := c))
  have htend : Filter.Tendsto (fun n : ℕ ↦ X.map (tensorCStarMatrixMap φ ψ) +
      ((((n : ℝ) + 1)⁻¹ * c) : ℝ) •
        (1 : CStarMatrix p p (CStarMatrix (Fin k × Fin m) (Fin k × Fin m) ℂ)))
      Filter.atTop (𝓝 (X.map (tensorCStarMatrixMap φ ψ))) := by
    simpa using (tendsto_const_nhds (x := X.map (tensorCStarMatrixMap φ ψ))).add
      (hinv.smul (tendsto_const_nhds
        (x := (1 : CStarMatrix p p (CStarMatrix (Fin k × Fin m) (Fin k × Fin m) ℂ)))))
  exact CStarAlgebra.isClosed_nonneg.mem_of_tendsto htend (Filter.Eventually.of_forall hseq)

/-- An operator subsystem `S : OperatorSubsystem A` is **nuclear** (relative to target universe
`Type w`) if `MinTensorMatrixNonneg S T` and `MaxTensorMatrixNonneg S T` coincide for every
operator subsystem `T : OperatorSubsystem B'`. -/
@[expose] def IsNuclear (S : OperatorSubsystem A) : Prop :=
  ∀ {B' : Type w} [CStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
    (T : OperatorSubsystem B') (p : ℕ) (X : CStarMatrix (Fin p) (Fin p) (S ⊗[ℂ] T)),
    MinTensorMatrixNonneg S T X ↔ MaxTensorMatrixNonneg S T X

theorem isNuclear_def (S : OperatorSubsystem A) :
    IsNuclear.{u, w} S =
      ∀ {B' : Type w} [CStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
        (T : OperatorSubsystem B') (p : ℕ) (X : CStarMatrix (Fin p) (Fin p) (S ⊗[ℂ] T)),
        MinTensorMatrixNonneg S T X ↔ MaxTensorMatrixNonneg S T X := rfl

@[simp, grind =] theorem isNuclear_iff (S : OperatorSubsystem A) :
    IsNuclear.{u, w} S ↔
      ∀ {B' : Type w} [CStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
        (T : OperatorSubsystem B') (p : ℕ) (X : CStarMatrix (Fin p) (Fin p) (S ⊗[ℂ] T)),
        MinTensorMatrixNonneg S T X ↔ MaxTensorMatrixNonneg S T X := Iff.rfl

end Cones

/-! ### 2. Base-Case and Sharpness Witnesses -/

section Witnesses

/-- Base-case witness: the scalar operator system `⊤ : OperatorSubsystem ℂ` is nuclear. -/
theorem isNuclear_complex : IsNuclear.{0, w} (⊤ : OperatorSubsystem ℂ) := by
  intro B _ _ _ T p X
  refine ⟨fun hX ε hε ↦ ?_, fun hX ↦ MinTensorMatrixNonneg.of_max hX⟩
  let S : OperatorSubsystem ℂ := ⊤
  let unlift : S ⊗[ℂ] T →ₗ[ℂ] T :=
    TensorProduct.lift
      { toFun := fun s ↦ (s : ℂ) • (LinearMap.id : T →ₗ[ℂ] T)
        map_add' := fun s₁ s₂ ↦ by ext t; simp [add_smul]
        map_smul' := fun c s ↦ by ext t; simp [smul_smul] }
  have hunlift_eq (x : S ⊗[ℂ] T) : (1 : S) ⊗ₜ[ℂ] unlift x = x := by
    induction x using TensorProduct.inductionOn with
    | tmul s t =>
      have hs : s = (s : ℂ) • (1 : S) := Subtype.ext (by simp)
      calc (1 : S) ⊗ₜ[ℂ] ((s : ℂ) • t) = ((s : ℂ) • (1 : S)) ⊗ₜ[ℂ] t := by
            rw [TensorProduct.smul_tmul]
        _ = s ⊗ₜ[ℂ] t := by rw [← hs]
    | add u v hu hv => simp [map_add, TensorProduct.tmul_add, hu, hv]
  let b : CStarMatrix (Fin p) (Fin p) T := X.map unlift
  have hb : 0 ≤ b.map T.subtype := by
    rw [cstarMatrix_nonneg_iff_forall_cp_cstarMatrix]
    intro m ψ hψ
    let φ : S →ₗ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ :=
      { toFun := fun s ↦ CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ (s : ℂ))
        map_add' := fun _ _ ↦ by ext i j; simp
        map_smul' := fun _ _ ↦ by ext i j; simp }
    have hφ : ∀ (r : ℕ) (M : CStarMatrix (Fin r) (Fin r) S),
        0 ≤ M.map S.subtype → 0 ≤ M.map φ := fun r M hM ↦ by
      have heq : M.map φ =
          (M.map S.subtype).map
            (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).toAlgEquiv.toLinearMap := by
        ext i j a b; rfl
      rw [heq]
      exact map_nonneg
        (CStarMatrix.mapₙₐ (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).toNonUnitalStarAlgHom)
        hM
    have hXφψ := hX 1 m φ ψ hφ hψ
    let reidx : Fin p × Fin m ≃ Fin p × (Fin 1 × Fin m) :=
      ⟨fun u ↦ (u.1, (0, u.2)), fun v ↦ (v.1, v.2.2),
       fun ⟨_, _⟩ ↦ rfl, fun ⟨_, ⟨a, _⟩⟩ ↦ by fin_cases a; rfl⟩
    have hEq : CStarMatrix.blockNonUnitalStarAlgEquiv (b.map ψ) =
        (CStarMatrix.reindexₐ ℂ ℂ reidx).symm.toNonUnitalStarAlgHom
          (CStarMatrix.blockNonUnitalStarAlgEquiv (X.map (tensorCStarMatrixMap φ ψ))) := by
      ext ⟨i, c⟩ ⟨j, d⟩
      change ψ (unlift (X i j)) c d = tensorCStarMatrixMap φ ψ (X i j) (0, c) (0, d)
      induction X i j using TensorProduct.inductionOn with
      | tmul s t => simp [unlift, φ, map_smul]
      | add u v hu hv => simp [map_add, hu, hv]
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, hEq]
    exact map_nonneg (CStarMatrix.reindexₐ ℂ ℂ reidx).symm.toNonUnitalStarAlgHom
      ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr hXφψ)
  let a : CStarMatrix (Fin 1) (Fin 1) S := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ (1 : S))
  let δ : Matrix (Fin 1 × Fin p) (Fin p) ℂ :=
    Matrix.of fun r i ↦ if r.2 = i then 1 else 0
  have ha : 0 ≤ a.map S.subtype := by
    have heq : a.map S.subtype =
        (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).toNonUnitalStarAlgHom (1 : ℂ) := by ext; rfl
    exact heq ▸ map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).toNonUnitalStarAlgHom zero_le_one
  obtain ⟨n₀, q₀, a₀, b₀, δ₀, ha₀, hb₀, h0⟩ :=
    maxTensorMatrixNonneg_exists_exact_diag_one S T (p := Fin p) hε
  obtain ⟨a', b', δ', ha', hb', hadd⟩ := maxTensorConeGen_add ha₀ hb₀ ha hb
  refine ⟨n₀ + 1, q₀ + p, a', b', δ', ha', hb', ?_⟩
  have hXeq : X = maxTensorConeGen 1 p a b δ := by
    ext i j
    change X i j = ∑ r₁ : Fin 1 × Fin p, ∑ r₂ : Fin 1 × Fin p,
      (star (δ r₁ i) * δ r₂ j) • (a r₁.1 r₂.1 ⊗ₜ[ℂ] b r₁.2 r₂.2)
    symm
    rw [Fintype.sum_prod_type, Fin.sum_univ_one]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_one]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [δ, a, b, hunlift_eq]
      · intro k _ hk; simp [δ, hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro k _ hk; simp [δ, hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h0, hXeq]
  exact hadd

/-- Sharpness witness: `-(1 ⊗ₜ 1)` fails `MinTensorMatrixNonneg` (and hence `MaxTensorMatrixNonneg`)
on `ℂ ⊗ ℂ`. -/
theorem not_minTensorMatrixNonneg_neg_one_tmul_one :
    let S : OperatorSubsystem ℂ := ⊤
    ¬ MinTensorMatrixNonneg S S
      (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ -((1 : S) ⊗ₜ[ℂ] (1 : S)))) := by
  intro S h
  let φ : S →ₗ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun s ↦ CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ (s : ℂ))
      map_add' := fun _ _ ↦ by ext i j; simp
      map_smul' := fun _ _ ↦ by ext i j; simp }
  have hφ : ∀ (r : ℕ) (M : CStarMatrix (Fin r) (Fin r) S),
      0 ≤ M.map S.subtype → 0 ≤ M.map φ := fun r M hM ↦ by
    have heq : M.map φ =
        (M.map S.subtype).map
          (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).toAlgEquiv.toLinearMap := by
      ext i j a b; rfl
    rw [heq]
    exact map_nonneg (CStarMatrix.mapₙₐ (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).toNonUnitalStarAlgHom)
      hM
  have hpos := h 1 1 φ φ hφ hφ
  have hblock := (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr hpos
  have hquad := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hblock (fun _ ↦ (1 : ℂ))
  simp [φ, tensorCStarMatrixMap_tmul] at hquad
  norm_num at hquad

end Witnesses

end OperatorSubsystem

end
