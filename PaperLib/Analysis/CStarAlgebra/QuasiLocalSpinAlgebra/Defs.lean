module

public import PaperLib.RingTheory.TensorProduct.InfiniteTensorAlgebra
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Local Spin Matrix Algebras and Strict Local Spin $*$-Algebras

This module defines on-site finite-dimensional matrix $C^*$-algebras `CStarAlgebra.LocalSpinMat`,
spin configuration spaces `CStarAlgebra.SpinConfig` and `CStarAlgebra.SpinConfigRest`, finite-subset
tensor identifications `CStarAlgebra.finsetMatrixEquiv`, compatible matrix transition homomorphisms
`CStarAlgebra.finsetMatrixTransition`, and the strict local spin $C^*$-pre-algebra
`CStarAlgebra.StrictSpinAlgebra` equipped with its operator $C^*$-norm, involution, local
embeddings (`CStarAlgebra.strictOfFinset`, `CStarAlgebra.strictSingle`), and normalized trace
`CStarAlgebra.strictTrace`.

## Main declarations

- `CStarAlgebra.LocalSpinMat`, `CStarAlgebra.SpinConfig`, `CStarAlgebra.SpinConfigRest`,
  `CStarAlgebra.splitSpinConfigEquiv`, `CStarAlgebra.finsetMatrixEquiv`,
  `CStarAlgebra.finsetMatrixTransition`: finite-subset matrix algebras and tensor identifications.
- `CStarAlgebra.StrictSpinAlgebra`, `CStarAlgebra.strictOfFinset`, `CStarAlgebra.strictSingle`,
  `CStarAlgebra.strictTrace`: strict local $*$-algebra with $C^*$-norm and normalized trace.

All declarations in this module are proved under standard Lean axioms.
-/

public section

open PaperLib
open scoped ComplexOrder Kronecker Matrix TensorProduct

namespace CStarAlgebra

section LocalConfig

variable {Γ : Type*} (d : Γ → ℕ+)

/-- On-site matrix $C^*$-algebra $M_{d_i}(\mathbb{C})$ at lattice site `i : Γ`. -/
abbrev LocalSpinMat (i : Γ) : Type := CStarMatrix (Fin (d i)) (Fin (d i)) ℂ

private instance instNonemptyFinPNat (i : Γ) : Nonempty (Fin (d i)) := ⟨⟨0, (d i).pos⟩⟩

/-- Spin configuration space $\prod_{i \in J} \{0, \dots, d_i - 1\}$ on a finite subset `J`. -/
abbrev SpinConfig (J : Finset Γ) : Type _ := ∀ i : J, Fin (d i)

/-- Complementary spin configurations on $J_2 \setminus J_1$. -/
abbrev SpinConfigRest [DecidableEq Γ] (J₁ J₂ : Finset Γ) : Type _ :=
  ∀ j : ↥(J₂ \ J₁), Fin (d j)

/-- Canonical bijection splitting a configuration on `J₂` into `J₁` and `J₂ \ J₁`
for `J₁ ⊆ J₂`. -/
def splitSpinConfigEquiv [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂) :
    SpinConfig d J₂ ≃ SpinConfig d J₁ × SpinConfigRest d J₁ J₂ where
  toFun σ := (fun i ↦ σ ⟨i.1, h i.2⟩, fun j ↦ σ ⟨j.1, Finset.sdiff_subset j.2⟩)
  invFun p j :=
    if hj : (j : Γ) ∈ J₁ then p.1 ⟨j, hj⟩ else p.2 ⟨j, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩
  left_inv σ := by ext j; by_cases hj : (j : Γ) ∈ J₁ <;> simp [hj]
  right_inv p := by ext j <;> [simp [j.2]; simp [(Finset.mem_sdiff.mp j.2).2]]

/-- Defining formula for `CStarAlgebra.splitSpinConfigEquiv`. -/
theorem splitSpinConfigEquiv_def [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂) :
    ⇑(splitSpinConfigEquiv d h) =
      fun σ ↦ (fun i ↦ σ ⟨i.1, h i.2⟩, fun j ↦ σ ⟨j.1, Finset.sdiff_subset j.2⟩) := (rfl)

/-- Evaluation of `CStarAlgebra.splitSpinConfigEquiv`. -/
@[simp]
theorem splitSpinConfigEquiv_apply [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂)
    (σ : SpinConfig d J₂) :
    splitSpinConfigEquiv d h σ =
      (fun (i : J₁) ↦ σ ⟨i.1, h i.2⟩,
        fun (j : ↥(J₂ \ J₁)) ↦ σ ⟨j.1, Finset.sdiff_subset j.2⟩) := (rfl)

/-- Evaluation of `(CStarAlgebra.splitSpinConfigEquiv d h).symm`. -/
@[simp]
theorem splitSpinConfigEquiv_symm_apply [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂)
    (p : SpinConfig d J₁ × SpinConfigRest d J₁ J₂) (j : J₂) :
    (splitSpinConfigEquiv d h).symm p j =
      if hj : (j : Γ) ∈ J₁ then p.1 ⟨j, hj⟩ else p.2 ⟨j, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩ := (rfl)

private lemma cstarMatrix_sum_apply {n α : Type*} (s : Finset α)
    (g : α → CStarMatrix n n ℂ) (i j : n) :
    (∑ x ∈ s, g x) i j = ∑ x ∈ s, g x i j := Matrix.sum_apply i j s g

private lemma cstarMatrix_smul_apply {n : Type*} (c : ℂ) (M : CStarMatrix n n ℂ) (i j : n) :
    (c • M) i j = c * M i j := rfl

private lemma prod_update_erase' {ι : Type*} {α : ι → Type*} {β : Type*} [Fintype ι]
    [DecidableEq ι] [CommMonoid β] (m : ∀ i, α i) (i : ι) (g : ∀ j, α j → β) (w : α i) :
    ∏ j ∈ Finset.univ.erase i, g j (Function.update m i w j) =
      ∏ j ∈ Finset.univ.erase i, g j (m j) :=
  Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private def finsetMatrixMultilin (J : Finset Γ) :
    MultilinearMap (RingHom.id ℂ) (fun i : J ↦ LocalSpinMat d i)
      (CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) where
  toFun A := CStarMatrix.ofMatrix <| Matrix.of fun σ τ ↦ ∏ i : J, A i (σ i) (τ i)
  map_update_add' m i u v := CStarMatrix.ext fun σ τ ↦ by
    classical
    change (∏ j : J, Function.update m i (u + v) j (σ j) (τ j)) =
      (∏ j : J, Function.update m i u j (σ j) (τ j)) +
        ∏ j : J, Function.update m i v j (σ j) (τ j)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, Function.update_self, Function.update_self,
      prod_update_erase' m i (fun j M ↦ M (σ j) (τ j)),
      prod_update_erase' m i (fun j M ↦ M (σ j) (τ j)),
      prod_update_erase' m i (fun j M ↦ M (σ j) (τ j))]
    exact add_mul _ _ _
  map_update_smul' m i c u := CStarMatrix.ext fun σ τ ↦ by
    classical
    change (∏ j : J, Function.update m i (c • u) j (σ j) (τ j)) =
      c * ∏ j : J, Function.update m i u j (σ j) (τ j)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, Function.update_self,
      prod_update_erase' m i (fun j M ↦ M (σ j) (τ j)),
      prod_update_erase' m i (fun j M ↦ M (σ j) (τ j))]
    exact mul_assoc _ _ _

private def finsetMatrixHom [DecidableEq Γ] (J : Finset Γ) :
    (⨂[ℂ] i : J, LocalSpinMat d i) →ₐ[ℂ] CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ :=
  PiTensorProduct.liftAlgHom (finsetMatrixMultilin d J)
    (CStarMatrix.ext fun σ τ ↦ by
      change (∏ i : J, (1 : LocalSpinMat d i) (σ i) (τ i)) = if σ = τ then 1 else 0
      split_ifs with h
      · subst h; exact Finset.prod_eq_one fun i _ ↦ CStarMatrix.one_apply_eq _
      · obtain ⟨i, hi⟩ : ∃ i : J, σ i ≠ τ i := by
          by_contra hne; push Not at hne; exact h (funext hne)
        exact Finset.prod_eq_zero (Finset.mem_univ i) (CStarMatrix.one_apply_ne hi))
    (fun A B ↦ CStarMatrix.ext fun σ τ ↦ by
      change (∏ i : J, (A i * B i) (σ i) (τ i)) =
        ((finsetMatrixMultilin d J A) * (finsetMatrixMultilin d J B)) σ τ
      rw [CStarMatrix.mul_apply]
      have hAB (i : J) : (A i * B i) (σ i) (τ i) =
          ∑ k : Fin (d i), A i (σ i) k * B i k (τ i) := CStarMatrix.mul_apply
      simp_rw [hAB, Fintype.prod_sum fun (i : J) (k : Fin (d i)) ↦ A i (σ i) k * B i k (τ i)]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib)

private lemma finsetMatrixHom_tprod [DecidableEq Γ] (J : Finset Γ)
    (A : ∀ i : J, LocalSpinMat d i) :
    finsetMatrixHom d J (PiTensorProduct.tprod ℂ A) =
      CStarMatrix.ofMatrix (Matrix.of fun σ τ ↦ ∏ i : J, A i (σ i) (τ i)) := by
  dsimp [finsetMatrixHom]; rw [PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod]; rfl

private noncomputable def finsetMatrixInv [DecidableEq Γ] (J : Finset Γ) :
    CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ →ₗ[ℂ] (⨂[ℂ] i : J, LocalSpinMat d i) where
  toFun M := ∑ σ : SpinConfig d J, ∑ τ : SpinConfig d J,
    M σ τ • PiTensorProduct.tprod ℂ fun i ↦ CStarMatrix.ofMatrix (Matrix.single (σ i) (τ i) 1)
  map_add' M N := by simp only [CStarMatrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [RingHom.id_apply, CStarMatrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private lemma finsetMatrixEquiv_left_inv [DecidableEq Γ] (J : Finset Γ)
    (x : ⨂[ℂ] i : J, LocalSpinMat d i) : finsetMatrixInv d J (finsetMatrixHom d J x) = x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c A =>
    rw [map_smul, map_smul]; congr 1; rw [finsetMatrixHom_tprod]
    dsimp only [finsetMatrixInv, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    have hdecomp (i : J) : A i = ∑ ab : Fin (d i) × Fin (d i),
        A i ab.1 ab.2 • CStarMatrix.ofMatrix (Matrix.single ab.1 ab.2 (1 : ℂ)) := by
      refine CStarMatrix.ext fun r c ↦ ?_
      rw [cstarMatrix_sum_apply, Finset.sum_eq_single (r, c)]
      · rw [cstarMatrix_smul_apply, CStarMatrix.ofMatrix_apply, Matrix.single_apply_same, mul_one]
      · intro ab _ hab
        have hne : ¬ (ab.1 = r ∧ ab.2 = c) := fun ⟨h1, h2⟩ ↦ hab (Prod.ext h1 h2)
        rw [cstarMatrix_smul_apply, CStarMatrix.ofMatrix_apply, Matrix.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
      · simp
    let ePi : (∀ i : J, Fin (d i) × Fin (d i)) ≃ SpinConfig d J × SpinConfig d J :=
      ⟨fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2), fun p i ↦ (p.1 i, p.2 i),
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    let F : SpinConfig d J × SpinConfig d J → ⨂[ℂ] i : J, LocalSpinMat d i := fun p ↦
      (∏ i : J, A i (p.1 i) (p.2 i)) •
        PiTensorProduct.tprod ℂ fun i ↦ CStarMatrix.ofMatrix (Matrix.single (p.1 i) (p.2 i) 1)
    have hprod : PiTensorProduct.tprod ℂ A =
        ∑ p : (∀ i : J, Fin (d i) × Fin (d i)), F (ePi p) := by
      conv_lhs => arg 2; ext i; rw [hdecomp i]
      rw [MultilinearMap.map_sum_finset]; simp only [Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun p _ ↦
        (PiTensorProduct.tprod ℂ).map_smul_univ (fun i ↦ A i (p i).1 (p i).2) _
    rw [hprod, Fintype.sum_equiv ePi (fun p ↦ F (ePi p)) F (fun _ ↦ rfl),
      Fintype.sum_prod_type F]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

private lemma finsetMatrixEquiv_right_inv [DecidableEq Γ] (J : Finset Γ)
    (M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) :
    finsetMatrixHom d J (finsetMatrixInv d J M) = M := by
  refine CStarMatrix.ext fun σ₀ τ₀ ↦ ?_
  dsimp only [finsetMatrixInv, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [map_sum, map_smul, finsetMatrixHom_tprod, cstarMatrix_sum_apply,
    cstarMatrix_smul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single σ₀, Finset.sum_eq_single τ₀]
  · simp
  · intro τ _ hτ
    obtain ⟨i, hi⟩ : ∃ i : J, τ i ≠ τ₀ i := by by_contra h; push Not at h; exact hτ (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · simp
  · intro σ _ hσ; refine Finset.sum_eq_zero fun τ _ ↦ ?_
    obtain ⟨i, hi⟩ : ∃ i : J, σ i ≠ σ₀ i := by by_contra h; push Not at h; exact hσ (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · simp

/-- Canonical $\mathbb{C}$-algebra equivalence identifying
$\bigotimes_{i \in J} M_{d_i}(\mathbb{C})$ with
`CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ`. -/
noncomputable def finsetMatrixEquiv [DecidableEq Γ] (J : Finset Γ) :
    (⨂[ℂ] i : J, LocalSpinMat d i) ≃ₐ[ℂ] CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ :=
  AlgEquiv.ofLinearEquiv
    { toLinearMap := (finsetMatrixHom d J).toLinearMap
      invFun := finsetMatrixInv d J
      left_inv := finsetMatrixEquiv_left_inv d J
      right_inv := finsetMatrixEquiv_right_inv d J }
    (map_one (finsetMatrixHom d J)) (fun _ _ ↦ map_mul (finsetMatrixHom d J) _ _)

/-- Evaluation of `CStarAlgebra.finsetMatrixEquiv` on a pure tensor. -/
@[simp]
theorem finsetMatrixEquiv_tprod [DecidableEq Γ] (J : Finset Γ)
    (A : ∀ i : J, LocalSpinMat d i) :
    finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ A) =
      CStarMatrix.ofMatrix (Matrix.of fun σ τ ↦ ∏ i : J, A i (σ i) (τ i)) :=
  finsetMatrixHom_tprod d J A

/-- Entrywise defining property of `CStarAlgebra.finsetMatrixEquiv` on pure tensors. -/
theorem finsetMatrixEquiv_def [DecidableEq Γ] (J : Finset Γ) (A : ∀ i : J, LocalSpinMat d i)
    (σ τ : SpinConfig d J) :
    finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ A) σ τ = ∏ i : J, A i (σ i) (τ i) := by
  rw [finsetMatrixEquiv_tprod]; rfl

/-- Inverse of `CStarAlgebra.finsetMatrixEquiv` expands a matrix in matrix units. -/
theorem finsetMatrixEquiv_symm_apply [DecidableEq Γ] (J : Finset Γ)
    (M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) :
    (finsetMatrixEquiv d J).symm M =
      ∑ σ : SpinConfig d J, ∑ τ : SpinConfig d J, M σ τ •
        PiTensorProduct.tprod ℂ fun i ↦ CStarMatrix.ofMatrix (Matrix.single (σ i) (τ i) 1) := (rfl)

/-- Canonical unital $*$-algebra embedding
`CStarMatrix (SpinConfig d J₁) ... →⋆ₐ[ℂ] CStarMatrix (SpinConfig d J₂) ...`
for `J₁ ⊆ J₂`, obtained by tensoring with the identity on `J₂ \ J₁`. -/
noncomputable def finsetMatrixTransition [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂) :
    CStarMatrix (SpinConfig d J₁) (SpinConfig d J₁) ℂ →⋆ₐ[ℂ]
      CStarMatrix (SpinConfig d J₂) (SpinConfig d J₂) ℂ :=
  (CStarMatrix.reindexₐ ℂ ℂ (splitSpinConfigEquiv d h).symm).toStarAlgHom.comp
    (CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp
      ((Matrix.kroneckerOneStarAlgHom ℂ (SpinConfigRest d J₁ J₂)).comp
        CStarMatrix.ofMatrixStarAlgEquiv.symm.toStarAlgHom))

/-- Defining formula for `CStarAlgebra.finsetMatrixTransition`. -/
theorem finsetMatrixTransition_def [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂) :
    finsetMatrixTransition d h =
      (CStarMatrix.reindexₐ ℂ ℂ (splitSpinConfigEquiv d h).symm).toStarAlgHom.comp
        (CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp
          ((Matrix.kroneckerOneStarAlgHom ℂ (SpinConfigRest d J₁ J₂)).comp
            CStarMatrix.ofMatrixStarAlgEquiv.symm.toStarAlgHom)) := (rfl)

/-- Entrywise evaluation of `CStarAlgebra.finsetMatrixTransition`. -/
@[simp]
theorem finsetMatrixTransition_apply [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂)
    (M : CStarMatrix (SpinConfig d J₁) (SpinConfig d J₁) ℂ) (σ τ : SpinConfig d J₂) :
    finsetMatrixTransition d h M σ τ =
      if (splitSpinConfigEquiv d h σ).2 = (splitSpinConfigEquiv d h τ).2 then
        M (splitSpinConfigEquiv d h σ).1 (splitSpinConfigEquiv d h τ).1
      else 0 := by
  rw [finsetMatrixTransition_def]
  simp only [StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply, CStarMatrix.reindexₐ_apply,
    ← CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv, Matrix.kroneckerOneStarAlgHom_apply]
  change (CStarMatrix.ofMatrixStarAlgEquiv.symm M ⊗ₖ
    (1 : Matrix (SpinConfigRest d J₁ J₂) (SpinConfigRest d J₁ J₂) ℂ))
    ((splitSpinConfigEquiv d h σ).1, (splitSpinConfigEquiv d h σ).2)
    ((splitSpinConfigEquiv d h τ).1, (splitSpinConfigEquiv d h τ).2) = _
  rw [Matrix.kronecker_apply, Matrix.one_apply]; split_ifs <;> simp; rfl

/-- `CStarAlgebra.finsetMatrixTransition` is injective because `d i ≥ 1` for every site `i`. -/
theorem finsetMatrixTransition_injective [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂) :
    Function.Injective (finsetMatrixTransition d h) := by
  intro M₁ M₂ hM; let r₀ : SpinConfigRest d J₁ J₂ := fun j ↦ ⟨0, (d j).pos⟩
  refine CStarMatrix.ext fun σ₁ τ₁ ↦ ?_
  simpa using congrArg (fun N : CStarMatrix (SpinConfig d J₂) (SpinConfig d J₂) ℂ ↦
    N ((splitSpinConfigEquiv d h).symm (σ₁, r₀)) ((splitSpinConfigEquiv d h).symm (τ₁, r₀))) hM

/-- `CStarAlgebra.finsetMatrixTransition` is an isometry. -/
theorem finsetMatrixTransition_isometry [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂) :
    Isometry (finsetMatrixTransition d h) :=
  NonUnitalStarAlgHom.isometry (finsetMatrixTransition d h).toNonUnitalStarAlgHom
    (finsetMatrixTransition_injective d h)

/-- `CStarAlgebra.finsetMatrixEquiv` intertwines `PiTensorProduct.finsetTransition` with
`CStarAlgebra.finsetMatrixTransition`. -/
theorem finsetMatrixEquiv_finsetTransition [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂)
    (x : ⨂[ℂ] i : J₁, LocalSpinMat d i) :
    finsetMatrixEquiv d J₂ (PiTensorProduct.finsetTransition ℂ (LocalSpinMat d) h x) =
      finsetMatrixTransition d h (finsetMatrixEquiv d J₁ x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c A =>
    rw [map_smul, map_smul, map_smul, map_smul]; congr 1
    rw [PiTensorProduct.finsetTransition_tprod]
    refine CStarMatrix.ext fun σ τ ↦ ?_
    rw [finsetMatrixEquiv_def, finsetMatrixTransition_apply]; simp_rw [finsetMatrixEquiv_def]
    let e : J₂ ≃ J₁ ⊕ ↥(J₂ \ J₁) :=
      { toFun := fun j ↦ if hj : (j : Γ) ∈ J₁ then Sum.inl ⟨j.1, hj⟩
          else Sum.inr ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩
        invFun := Sum.elim (fun i ↦ ⟨i.1, h i.2⟩) (fun j ↦ ⟨j.1, Finset.sdiff_subset j.2⟩)
        left_inv := fun j ↦ by by_cases hj : (j : Γ) ∈ J₁ <;> simp [hj]
        right_inv := by rintro (i | j) <;> [simp [i.2]; simp [(Finset.mem_sdiff.mp j.2).2]] }
    let f : J₂ → ℂ := fun j ↦
      (if hj : (j : Γ) ∈ J₁ then A ⟨j, hj⟩ else (1 : LocalSpinMat d j)) (σ j) (τ j)
    let g : J₁ ⊕ ↥(J₂ \ J₁) → ℂ := Sum.elim
      (fun i ↦ A i (σ ⟨i.1, h i.2⟩) (τ ⟨i.1, h i.2⟩))
      (fun j ↦ if σ ⟨j.1, Finset.sdiff_subset j.2⟩ = τ ⟨j.1, Finset.sdiff_subset j.2⟩ then 1 else 0)
    have hsplit : (∏ j : J₂, f j) =
        (∏ i : J₁, g (Sum.inl i)) * ∏ j : ↥(J₂ \ J₁), g (Sum.inr j) := by
      rw [Fintype.prod_equiv e f g (fun j ↦ by
        by_cases hj : (j : Γ) ∈ J₁
        · simp [f, g, e, hj]
        · simp [f, g, e, hj, CStarMatrix.one_apply]),
        Fintype.prod_sum_type]
    have hrest : (∏ j : ↥(J₂ \ J₁), g (Sum.inr j)) =
        if (splitSpinConfigEquiv d h σ).2 = (splitSpinConfigEquiv d h τ).2 then 1 else 0 := by
      split_ifs with heq
      · exact Finset.prod_eq_one fun j _ ↦ by simpa [g] using congrFun heq j
      · obtain ⟨j, hj⟩ : ∃ j : ↥(J₂ \ J₁),
            σ ⟨j.1, Finset.sdiff_subset j.2⟩ ≠ τ ⟨j.1, Finset.sdiff_subset j.2⟩ := by
          by_contra hnot; push Not at hnot; exact heq (funext hnot)
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, hj])
    change (∏ j : J₂, f j) = _; rw [hsplit, hrest]; split_ifs <;> simp [g]
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end LocalConfig

section StrictSpinAlgebra

variable {Γ : Type*} (d : Γ → ℕ+)

private instance instNonemptySpinConfig (J : Finset Γ) : Nonempty (SpinConfig d J) :=
  ⟨fun i ↦ ⟨0, (d i).pos⟩⟩

private instance instNonemptySpinConfigRest [DecidableEq Γ] (J₁ J₂ : Finset Γ) :
    Nonempty (SpinConfigRest d J₁ J₂) := ⟨fun j ↦ ⟨0, (d j).pos⟩⟩

/-- Strict local spin $*$-algebra $\bigcup_{J \subseteq_{\mathrm{fin}} \Gamma} \mathcal{A}_J$,
constructed as the algebraic direct limit of finite-subset matrix algebras. -/
@[expose] noncomputable def StrictSpinAlgebra (d : Γ → ℕ+) : Type _ :=
  InfiniteTensorAlgebra ℂ (LocalSpinMat d)

/-- Definitional unfolding of `CStarAlgebra.StrictSpinAlgebra`. -/
theorem strictSpinAlgebra_def (d : Γ → ℕ+) :
    StrictSpinAlgebra d = InfiniteTensorAlgebra ℂ (LocalSpinMat d) := rfl

noncomputable instance instRingStrictSpinAlgebra : Ring (StrictSpinAlgebra d) :=
  inferInstanceAs (Ring (InfiniteTensorAlgebra ℂ (LocalSpinMat d)))

noncomputable instance instAlgebraStrictSpinAlgebra : Algebra ℂ (StrictSpinAlgebra d) :=
  inferInstanceAs (Algebra ℂ (InfiniteTensorAlgebra ℂ (LocalSpinMat d)))

noncomputable instance instStarStrictSpinAlgebra : Star (StrictSpinAlgebra d) where
  star :=
    let _ := Classical.decEq Γ
    _root_.DirectLimit.lift (C := StrictSpinAlgebra d)
      (fun _ _ h ↦ PiTensorProduct.finsetTransition ℂ (LocalSpinMat d) h)
      (fun J x ↦ (InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J
        ((finsetMatrixEquiv d J).symm (star (finsetMatrixEquiv d J x))) : StrictSpinAlgebra d))
      (fun {J₁ J₂} h x ↦ by
        have h1 : finsetMatrixEquiv d J₂ (PiTensorProduct.finsetTransition ℂ (LocalSpinMat d) h
            ((finsetMatrixEquiv d J₁).symm (star (finsetMatrixEquiv d J₁ x)))) =
            star (finsetMatrixEquiv d J₂
              (PiTensorProduct.finsetTransition ℂ (LocalSpinMat d) h x)) := by
          rw [finsetMatrixEquiv_finsetTransition, AlgEquiv.apply_symm_apply,
            finsetMatrixEquiv_finsetTransition, map_star]
        have h2 := congrArg (finsetMatrixEquiv d J₂).symm h1
        rw [AlgEquiv.symm_apply_apply] at h2
        rw [← h2, InfiniteTensorAlgebra.ofFinset_finsetTransition_apply])

private lemma strictStar_ofTensor [DecidableEq Γ] (J : Finset Γ)
    (x : ⨂[ℂ] i : J, LocalSpinMat d i) :
    @star (StrictSpinAlgebra d) _ (InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J x) =
      InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J
        ((finsetMatrixEquiv d J).symm (star (finsetMatrixEquiv d J x))) := by
  have hdec : Classical.decEq Γ = ‹DecidableEq Γ› := Subsingleton.elim _ _
  exact congrArg (fun dec : DecidableEq Γ ↦
    (InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J
      ((@finsetMatrixEquiv Γ d dec J).symm
        (star (@finsetMatrixEquiv Γ d dec J x))) : StrictSpinAlgebra d)) hdec

private lemma strictStar_tprod [DecidableEq Γ] (J : Finset Γ) (A : ∀ i : J, LocalSpinMat d i) :
    (finsetMatrixEquiv d J).symm (star (finsetMatrixEquiv d J (PiTensorProduct.tprod ℂ A))) =
      PiTensorProduct.tprod ℂ (fun i ↦ star (A i)) := by
  apply (finsetMatrixEquiv d J).injective; rw [AlgEquiv.apply_symm_apply]
  refine CStarMatrix.ext fun σ τ ↦ ?_
  rw [CStarMatrix.star_apply, finsetMatrixEquiv_def, finsetMatrixEquiv_def]
  change (starRingEnd ℂ) (∏ i : J, A i (τ i) (σ i)) = _
  rw [map_prod]; exact Finset.prod_congr rfl fun i _ ↦ CStarMatrix.star_apply.symm

/-- Canonical unital $*$-algebra embedding
`CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ →⋆ₐ[ℂ] StrictSpinAlgebra d`. -/
noncomputable def strictOfFinset [DecidableEq Γ] (J : Finset Γ) :
    CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ →⋆ₐ[ℂ] StrictSpinAlgebra d where
  toAlgHom := (InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J).comp
    (finsetMatrixEquiv d J).symm.toAlgHom
  map_star' M := by
    change (InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J
        ((finsetMatrixEquiv d J).symm (star M)) : StrictSpinAlgebra d) =
      @star (StrictSpinAlgebra d) _ (InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J
        ((finsetMatrixEquiv d J).symm M))
    rw [strictStar_ofTensor, AlgEquiv.apply_symm_apply]

/-- Defining formula for `CStarAlgebra.strictOfFinset`. -/
theorem strictOfFinset_def [DecidableEq Γ] (J : Finset Γ) :
    (strictOfFinset d J : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ → StrictSpinAlgebra d) =
      fun M ↦ InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J
        ((finsetMatrixEquiv d J).symm M) := (rfl)

/-- Evaluation of `CStarAlgebra.strictOfFinset`. -/
theorem strictOfFinset_apply [DecidableEq Γ] (J : Finset Γ)
    (M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) :
    strictOfFinset d J M =
      InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J ((finsetMatrixEquiv d J).symm M) := (rfl)

/-- Applying `CStarAlgebra.strictOfFinset` to `finsetMatrixEquiv d J x` recovers `ofFinset`. -/
@[simp]
theorem strictOfFinset_finsetMatrixEquiv [DecidableEq Γ] (J : Finset Γ)
    (x : ⨂[ℂ] i : J, LocalSpinMat d i) :
    strictOfFinset d J (finsetMatrixEquiv d J x) =
      InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J x := by
  rw [strictOfFinset_apply, AlgEquiv.symm_apply_apply]

/-- `CStarAlgebra.strictOfFinset` intertwines `finsetMatrixTransition`. -/
@[simp]
theorem strictOfFinset_finsetMatrixTransition [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂)
    (M : CStarMatrix (SpinConfig d J₁) (SpinConfig d J₁) ℂ) :
    strictOfFinset d J₂ (finsetMatrixTransition d h M) = strictOfFinset d J₁ M := by
  obtain ⟨x, rfl⟩ := (finsetMatrixEquiv d J₁).surjective M
  rw [← finsetMatrixEquiv_finsetTransition, strictOfFinset_finsetMatrixEquiv,
    strictOfFinset_finsetMatrixEquiv, InfiniteTensorAlgebra.ofFinset_finsetTransition_apply]

/-- Induction principle for `StrictSpinAlgebra d` along finite-subset matrix algebras. -/
theorem strictSpinAlgebra_induction_on [DecidableEq Γ] {C : StrictSpinAlgebra d → Prop}
    (z : StrictSpinAlgebra d)
    (ih : ∀ (J : Finset Γ) (M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ),
      C (strictOfFinset d J M)) : C z := by
  obtain ⟨J, x, hx⟩ := InfiniteTensorAlgebra.exists_ofFinset ℂ (LocalSpinMat d) z
  exact (strictOfFinset_finsetMatrixEquiv d J x).trans hx ▸ ih J (finsetMatrixEquiv d J x)

private lemma exists_pair_strictOfFinset [DecidableEq Γ] (x y : StrictSpinAlgebra d) :
    ∃ (J : Finset Γ) (M₁ M₂ : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ),
      strictOfFinset d J M₁ = x ∧ strictOfFinset d J M₂ = y := by
  classical
  let x' : InfiniteTensorAlgebra ℂ (LocalSpinMat d) := x
  let y' : InfiniteTensorAlgebra ℂ (LocalSpinMat d) := y
  obtain ⟨J, hJ⟩ := InfiniteTensorAlgebra.exists_mem_range_ofFinset ℂ (LocalSpinMat d) {x', y'}
  obtain ⟨a, ha⟩ := hJ x' (Finset.mem_insert_self _ _)
  obtain ⟨b, hb⟩ := hJ y' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact ⟨J, finsetMatrixEquiv d J a, finsetMatrixEquiv d J b,
    (strictOfFinset_finsetMatrixEquiv d J a).trans ha,
    (strictOfFinset_finsetMatrixEquiv d J b).trans hb⟩

noncomputable instance instStarRingStrictSpinAlgebra : StarRing (StrictSpinAlgebra d) where
  toStar := instStarStrictSpinAlgebra d
  star_involutive x := by
    classical
    refine strictSpinAlgebra_induction_on d (C := fun y ↦ star (star y) = y) x fun J M ↦ ?_
    rw [← map_star, ← map_star, star_star]
  star_mul x y := by
    classical
    obtain ⟨J, M₁, M₂, rfl, rfl⟩ := exists_pair_strictOfFinset d x y
    rw [← map_mul, ← map_star, star_mul, map_mul, map_star, map_star]
  star_add x y := by
    classical
    obtain ⟨J, M₁, M₂, rfl, rfl⟩ := exists_pair_strictOfFinset d x y
    rw [← map_add, ← map_star, star_add, map_add, map_star, map_star]

noncomputable instance instStarModuleStrictSpinAlgebra : StarModule ℂ (StrictSpinAlgebra d) where
  star_smul c x := by
    classical
    refine strictSpinAlgebra_induction_on d (C := fun y ↦ star (c • y) = star c • star y) x
      fun J M ↦ ?_
    rw [← map_smul, ← map_star, star_smul, map_smul, map_star]

/-- Every finite subset of `StrictSpinAlgebra d` lies in the range of `strictOfFinset d J`
for some finite subset `J : Finset Γ`. -/
theorem exists_mem_range_strictOfFinset [DecidableEq Γ] (S : Finset (StrictSpinAlgebra d)) :
    ∃ J : Finset Γ, ∀ z ∈ S, z ∈ (strictOfFinset d J).range := by
  let S' : Finset (InfiniteTensorAlgebra ℂ (LocalSpinMat d)) := S
  obtain ⟨J, hJ⟩ := InfiniteTensorAlgebra.exists_mem_range_ofFinset ℂ (LocalSpinMat d) S'
  refine ⟨J, fun z hz ↦ ?_⟩; obtain ⟨x, rfl⟩ := hJ z hz
  exact ⟨finsetMatrixEquiv d J x, strictOfFinset_finsetMatrixEquiv d J x⟩

noncomputable instance instNormedRingStrictSpinAlgebra : NormedRing (StrictSpinAlgebra d) :=
  let normFun : StrictSpinAlgebra d → ℝ :=
    let _ := Classical.decEq Γ
    _root_.DirectLimit.lift
      (fun _ _ h ↦ PiTensorProduct.finsetTransition ℂ (LocalSpinMat d) h)
      (fun J x ↦ ‖finsetMatrixEquiv d J x‖)
      (fun _ _ h x ↦ by
        rw [finsetMatrixEquiv_finsetTransition]
        exact ((finsetMatrixTransition_isometry d h).norm_map_of_map_zero
          (map_zero _) _).symm)
  let _ : Norm (StrictSpinAlgebra d) := ⟨normFun⟩
  let hnormTensor : ∀ [DecidableEq Γ] (J : Finset Γ) (x : ⨂[ℂ] i : J, LocalSpinMat d i),
      normFun (InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J x) =
        ‖finsetMatrixEquiv d J x‖ := fun [DecidableEq Γ] J x ↦
    congrArg (fun dec : DecidableEq Γ ↦ let _ := dec; ‖finsetMatrixEquiv d J x‖)
      (Subsingleton.elim (Classical.decEq Γ) ‹DecidableEq Γ›)
  let hnorm : ∀ [DecidableEq Γ] (J : Finset Γ)
      (M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ),
      normFun (strictOfFinset d J M) = ‖M‖ := fun [DecidableEq Γ] J M ↦ by
    let x := (finsetMatrixEquiv d J).symm M
    change normFun (InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J x) = ‖M‖
    rw [hnormTensor]; dsimp only [x]; rw [AlgEquiv.apply_symm_apply]
  let core : NormedSpace.Core ℂ (StrictSpinAlgebra d) :=
    { norm_nonneg := fun x ↦ by
        classical
        refine strictSpinAlgebra_induction_on d (C := fun y ↦ 0 ≤ normFun y) x fun J M ↦ ?_
        rw [hnorm]; exact norm_nonneg _
      norm_smul := fun c x ↦ by
        classical
        refine strictSpinAlgebra_induction_on d
          (C := fun y ↦ normFun (c • y) = ‖c‖ * normFun y) x fun J M ↦ ?_
        rw [← map_smul, hnorm, hnorm, norm_smul]
      norm_triangle := fun x y ↦ by
        classical
        obtain ⟨J, M₁, M₂, rfl, rfl⟩ := exists_pair_strictOfFinset d x y
        change normFun (strictOfFinset d J M₁ + strictOfFinset d J M₂) ≤
          normFun (strictOfFinset d J M₁) + normFun (strictOfFinset d J M₂)
        rw [← map_add, hnorm, hnorm, hnorm]
        exact norm_add_le _ _
      norm_eq_zero_iff := fun x ↦ by
        classical
        refine strictSpinAlgebra_induction_on d (C := fun y ↦ normFun y = 0 ↔ y = 0) x
          fun J M ↦ ?_
        rw [hnorm, norm_eq_zero]
        exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ by
          have h' : InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J
              ((finsetMatrixEquiv d J).symm M) =
              InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J 0 := by
            rw [map_zero]; exact h
          have hinj := InfiniteTensorAlgebra.ofFinset_injective ℂ (LocalSpinMat d) J h'
          exact (finsetMatrixEquiv d J).symm.injective (hinj.trans (map_zero _).symm)⟩ }
  let nacg : NormedAddCommGroup (StrictSpinAlgebra d) := NormedAddCommGroup.ofCore core
  { toNorm := ⟨normFun⟩
    toRing := instRingStrictSpinAlgebra d
    toMetricSpace := nacg.toMetricSpace
    dist_eq _ _ := rfl
    norm_mul_le x y := by
      classical
      obtain ⟨J, M₁, M₂, rfl, rfl⟩ := exists_pair_strictOfFinset d x y
      change normFun (strictOfFinset d J M₁ * strictOfFinset d J M₂) ≤
        normFun (strictOfFinset d J M₁) * normFun (strictOfFinset d J M₂)
      rw [← map_mul, hnorm, hnorm, hnorm]
      exact norm_mul_le _ _ }

/-- `CStarAlgebra.strictOfFinset` preserves norms. -/
@[simp]
theorem norm_strictOfFinset [DecidableEq Γ] (J : Finset Γ)
    (M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) : ‖strictOfFinset d J M‖ = ‖M‖ := by
  let x := (finsetMatrixEquiv d J).symm M
  let z : StrictSpinAlgebra d := InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J x
  have h1 : ‖z‖ = ‖finsetMatrixEquiv d J x‖ :=
    congrArg (fun dec : DecidableEq Γ ↦ let _ := dec; ‖finsetMatrixEquiv d J x‖)
      (Subsingleton.elim (Classical.decEq Γ) ‹DecidableEq Γ›)
  change ‖z‖ = ‖M‖
  rw [h1]; dsimp only [x]; rw [AlgEquiv.apply_symm_apply]

noncomputable instance instNormedAlgebraStrictSpinAlgebra :
    NormedAlgebra ℂ (StrictSpinAlgebra d) where
  toAlgebra := instAlgebraStrictSpinAlgebra d
  norm_smul_le c x := by
    classical
    refine strictSpinAlgebra_induction_on d
      (C := fun y : StrictSpinAlgebra d ↦ ‖c • y‖ ≤ ‖c‖ * ‖y‖) x fun J M ↦ ?_
    rw [← map_smul, norm_strictOfFinset, norm_strictOfFinset]
    exact norm_smul_le c M

noncomputable instance instNormedStarGroupStrictSpinAlgebra :
    NormedStarGroup (StrictSpinAlgebra d) where
  norm_star_le x := by
    classical
    refine strictSpinAlgebra_induction_on d
      (C := fun y : StrictSpinAlgebra d ↦ ‖star y‖ ≤ ‖y‖) x fun J M ↦ ?_
    rw [← map_star, norm_strictOfFinset, norm_strictOfFinset]
    exact (norm_star M).le

noncomputable instance instCStarRingStrictSpinAlgebra : CStarRing (StrictSpinAlgebra d) where
  norm_mul_self_le x := by
    classical
    refine strictSpinAlgebra_induction_on d
      (C := fun y : StrictSpinAlgebra d ↦ ‖y‖ * ‖y‖ ≤ ‖star y * y‖) x fun J M ↦ ?_
    rw [← map_star, ← map_mul, norm_strictOfFinset, norm_strictOfFinset]
    exact CStarRing.norm_star_mul_self.ge

instance instNontrivialStrictSpinAlgebra : Nontrivial (StrictSpinAlgebra d) := by
  classical
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h' : (1 : InfiniteTensorAlgebra ℂ (LocalSpinMat d)) = 0 := h
  rw [← map_one (InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) ∅),
    ← map_zero (InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) ∅)] at h'
  have hinj := InfiniteTensorAlgebra.ofFinset_injective ℂ (LocalSpinMat d) ∅ h'
  have ht := congrArg (finsetMatrixEquiv d ∅) hinj
  rw [map_one, map_zero] at ht; exact one_ne_zero ht

noncomputable instance instNormOneClassStrictSpinAlgebra : NormOneClass (StrictSpinAlgebra d) where
  norm_one := by
    classical
    rw [← map_one (strictOfFinset d ∅), norm_strictOfFinset, norm_one]

/-- `CStarAlgebra.strictOfFinset` is an isometry. -/
theorem strictOfFinset_isometry [DecidableEq Γ] (J : Finset Γ) : Isometry (strictOfFinset d J) :=
  AddMonoidHomClass.isometry_of_norm (strictOfFinset d J) (norm_strictOfFinset d J)

/-- `CStarAlgebra.strictOfFinset` is injective. -/
theorem strictOfFinset_injective [DecidableEq Γ] (J : Finset Γ) :
    Function.Injective (strictOfFinset d J) := (strictOfFinset_isometry d J).injective

/-- Transitivity of `CStarAlgebra.finsetMatrixTransition` across nested finite subsets. -/
theorem finsetMatrixTransition_trans [DecidableEq Γ] {J₁ J₂ J₃ : Finset Γ}
    (h₁₂ : J₁ ⊆ J₂) (h₂₃ : J₂ ⊆ J₃) (M : CStarMatrix (SpinConfig d J₁) (SpinConfig d J₁) ℂ) :
    finsetMatrixTransition d h₂₃ (finsetMatrixTransition d h₁₂ M) =
      finsetMatrixTransition d (h₁₂.trans h₂₃) M :=
  strictOfFinset_injective d J₃ (by simp only [strictOfFinset_finsetMatrixTransition])

/-- Canonical unital $*$-algebra embedding of the single-site algebra `LocalSpinMat d i`
into `StrictSpinAlgebra d`. -/
noncomputable def strictSingle (i : Γ) : LocalSpinMat d i →⋆ₐ[ℂ] StrictSpinAlgebra d where
  toAlgHom := InfiniteTensorAlgebra.single ℂ (LocalSpinMat d) i
  map_star' a := by
    classical
    have hi : i ∈ ({i} : Finset Γ) := Finset.mem_singleton_self i
    have h (x : LocalSpinMat d i) :
        (InfiniteTensorAlgebra.single ℂ (LocalSpinMat d) i x : StrictSpinAlgebra d) =
          strictOfFinset d {i}
            (finsetMatrixEquiv d {i} (PiTensorProduct.singleAlgHom ⟨i, hi⟩ x)) := by
      rw [strictOfFinset_finsetMatrixEquiv, InfiniteTensorAlgebra.ofFinset_singleAlgHom]
    change (InfiniteTensorAlgebra.single ℂ (LocalSpinMat d) i (star a) : StrictSpinAlgebra d) =
      @star (StrictSpinAlgebra d) _ (InfiniteTensorAlgebra.single ℂ (LocalSpinMat d) i a)
    rw [h a, h (star a), ← map_star]; congr 1
    apply (finsetMatrixEquiv d {i}).symm.injective
    simp only [PiTensorProduct.singleAlgHom_apply]
    rw [strictStar_tprod, AlgEquiv.symm_apply_apply]; congr 1
    funext j; have hj : j = ⟨i, hi⟩ := Subtype.ext (Finset.mem_singleton.mp j.2); subst hj; simp

/-- Defining formula for `CStarAlgebra.strictSingle`. -/
theorem strictSingle_def (i : Γ) :
    (strictSingle d i : LocalSpinMat d i → StrictSpinAlgebra d) =
      InfiniteTensorAlgebra.single ℂ (LocalSpinMat d) i := (rfl)

/-- Evaluation of `CStarAlgebra.strictSingle`. -/
theorem strictSingle_apply (i : Γ) (a : LocalSpinMat d i) :
    strictSingle d i a = InfiniteTensorAlgebra.single ℂ (LocalSpinMat d) i a := (rfl)

/-- Operators at distinct sites commute in `StrictSpinAlgebra d`. -/
theorem commute_strictSingle {i j : Γ} (hij : i ≠ j)
    (a : LocalSpinMat d i) (b : LocalSpinMat d j) :
    Commute (strictSingle d i a) (strictSingle d j b) :=
  InfiniteTensorAlgebra.commute_single ℂ (LocalSpinMat d) hij a b

/-- Every single-site operator at `i ∈ J` lies in the range of `strictOfFinset d J`. -/
theorem strictSingle_mem_range_strictOfFinset [DecidableEq Γ] {i : Γ} {J : Finset Γ}
    (hi : i ∈ J) (a : LocalSpinMat d i) : strictSingle d i a ∈ (strictOfFinset d J).range := by
  refine ⟨finsetMatrixEquiv d J (PiTensorProduct.singleAlgHom ⟨i, hi⟩ a), ?_⟩
  change strictOfFinset d J (finsetMatrixEquiv d J (PiTensorProduct.singleAlgHom ⟨i, hi⟩ a)) =
    strictSingle d i a
  rw [strictOfFinset_finsetMatrixEquiv, strictSingle_apply]
  exact InfiniteTensorAlgebra.ofFinset_singleAlgHom ℂ (LocalSpinMat d) hi a

/-- `CStarAlgebra.strictSingle` preserves norms. -/
@[simp]
theorem norm_strictSingle (i : Γ) (a : LocalSpinMat d i) : ‖strictSingle d i a‖ = ‖a‖ := by
  classical
  have hi : i ∈ ({i} : Finset Γ) := Finset.mem_singleton_self i
  have hmem : strictSingle d i a =
      strictOfFinset d {i} (finsetMatrixEquiv d {i} (PiTensorProduct.singleAlgHom ⟨i, hi⟩ a)) := by
    rw [strictOfFinset_finsetMatrixEquiv, strictSingle_apply,
      InfiniteTensorAlgebra.ofFinset_singleAlgHom]
  rw [hmem, norm_strictOfFinset]
  let eSingle : Fin (d i) ≃ SpinConfig d {i} :=
    { toFun := fun k j ↦
        Fin.cast (congrArg (fun m ↦ (d m : ℕ)) (Finset.mem_singleton.mp j.2).symm) k
      invFun := fun σ ↦ σ ⟨i, hi⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun σ ↦ by
        ext j; have hj : j = ⟨i, hi⟩ := Subtype.ext (Finset.mem_singleton.mp j.2); subst hj; rfl }
  have hsingle : finsetMatrixEquiv d {i} (PiTensorProduct.singleAlgHom ⟨i, hi⟩ a) =
      CStarMatrix.reindexₐ ℂ ℂ eSingle a := by
    refine CStarMatrix.ext fun σ τ ↦ ?_
    rw [PiTensorProduct.singleAlgHom_apply, finsetMatrixEquiv_def]
    let _ : Unique ↥({i} : Finset Γ) :=
      ⟨⟨i, hi⟩, fun j ↦ Subtype.ext (Finset.mem_singleton.mp j.2)⟩
    rw [Fintype.prod_unique]
    have hd : (default : ↥({i} : Finset Γ)) = ⟨i, hi⟩ := Subsingleton.elim _ _
    rw [hd, CStarMatrix.reindexₐ_apply]
    simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]; rfl
  rw [hsingle]
  exact (NonUnitalStarAlgHom.isometry (CStarMatrix.reindexₐ ℂ ℂ eSingle).toNonUnitalStarAlgHom
    (CStarMatrix.reindexₐ ℂ ℂ eSingle).injective).norm_map_of_map_zero (map_zero _) a

/-- `CStarAlgebra.strictSingle` is an isometry. -/
theorem strictSingle_isometry (i : Γ) : Isometry (strictSingle d i) :=
  AddMonoidHomClass.isometry_of_norm (strictSingle d i) (norm_strictSingle d i)

/-- `CStarAlgebra.strictSingle` is injective. -/
theorem strictSingle_injective (i : Γ) : Function.Injective (strictSingle d i) :=
  (strictSingle_isometry d i).injective

private lemma trace_finsetMatrixTransition [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂)
    (M : CStarMatrix (SpinConfig d J₁) (SpinConfig d J₁) ℂ) :
    (CStarMatrix.ofMatrix.symm (finsetMatrixTransition d h M)).trace =
      (Fintype.card (SpinConfigRest d J₁ J₂) : ℂ) * (CStarMatrix.ofMatrix.symm M).trace := by
  have htr : (CStarMatrix.ofMatrix.symm (finsetMatrixTransition d h M)).trace =
      ∑ σ : SpinConfig d J₂,
        M (splitSpinConfigEquiv d h σ).1 (splitSpinConfigEquiv d h σ).1 :=
    Finset.sum_congr rfl fun σ _ ↦ by
      change finsetMatrixTransition d h M σ σ = _; simp [finsetMatrixTransition_apply]
  rw [htr, Fintype.sum_equiv (splitSpinConfigEquiv d h) _
    (fun p : SpinConfig d J₁ × SpinConfigRest d J₁ J₂ ↦ M p.1 p.1) fun _ ↦ rfl,
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; rfl

private lemma trace_finsetMatrixEquiv_compat [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂)
    (x : ⨂[ℂ] i : J₁, LocalSpinMat d i) :
    (Fintype.card (SpinConfig d J₁) : ℂ)⁻¹ *
        (CStarMatrix.ofMatrix.symm (finsetMatrixEquiv d J₁ x)).trace =
      (Fintype.card (SpinConfig d J₂) : ℂ)⁻¹ *
        (CStarMatrix.ofMatrix.symm (finsetMatrixEquiv d J₂
          (PiTensorProduct.finsetTransition ℂ (LocalSpinMat d) h x))).trace := by
  have htr := trace_finsetMatrixTransition d h (finsetMatrixEquiv d J₁ x)
  rw [← finsetMatrixEquiv_finsetTransition] at htr
  have hcard : Fintype.card (SpinConfig d J₂) =
      Fintype.card (SpinConfig d J₁) * Fintype.card (SpinConfigRest d J₁ J₂) := by
    rw [Fintype.card_congr (splitSpinConfigEquiv d h), Fintype.card_prod]
  have hc₁ : (Fintype.card (SpinConfig d J₁) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcRest : (Fintype.card (SpinConfigRest d J₁ J₂) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [htr, hcard, Nat.cast_mul]; field_simp

/-- Canonical normalized tracial linear functional on `StrictSpinAlgebra d`. -/
noncomputable def strictTrace : StrictSpinAlgebra d →ₗ[ℂ] ℂ where
  toFun :=
    let _ := Classical.decEq Γ
    _root_.DirectLimit.lift
      (fun _ _ h ↦ PiTensorProduct.finsetTransition ℂ (LocalSpinMat d) h)
      (fun J x ↦ (Fintype.card (SpinConfig d J) : ℂ)⁻¹ *
        (CStarMatrix.ofMatrix.symm (finsetMatrixEquiv d J x)).trace)
      (fun _ _ h x ↦ trace_finsetMatrixEquiv_compat d h x)
  map_add' x y := by
    let _ := Classical.decEq Γ
    obtain ⟨J, M₁, M₂, rfl, rfl⟩ := exists_pair_strictOfFinset d x y
    rw [← map_add (strictOfFinset d J)]
    let f : StrictSpinAlgebra d → ℂ :=
      _root_.DirectLimit.lift
        (fun _ _ h ↦ PiTensorProduct.finsetTransition ℂ (LocalSpinMat d) h)
        (fun K y ↦ (Fintype.card (SpinConfig d K) : ℂ)⁻¹ *
          (CStarMatrix.ofMatrix.symm (finsetMatrixEquiv d K y)).trace)
        (fun _ _ h u ↦ trace_finsetMatrixEquiv_compat d h u)
    have hof (M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) :
        f (strictOfFinset d J M) =
          (Fintype.card (SpinConfig d J) : ℂ)⁻¹ * (CStarMatrix.ofMatrix.symm M).trace := by
      let u := (finsetMatrixEquiv d J).symm M
      change f (InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J u) = _
      have h1 : f (InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J u) =
          (Fintype.card (SpinConfig d J) : ℂ)⁻¹ *
            (CStarMatrix.ofMatrix.symm (finsetMatrixEquiv d J u)).trace := rfl
      rw [h1]; dsimp only [u]; rw [AlgEquiv.apply_symm_apply]
    change f (strictOfFinset d J (M₁ + M₂)) =
      f (strictOfFinset d J M₁) + f (strictOfFinset d J M₂)
    rw [hof (M₁ + M₂), hof M₁, hof M₂]
    change _ * ((CStarMatrix.ofMatrix.symm M₁ + CStarMatrix.ofMatrix.symm M₂).trace) = _
    rw [Matrix.trace_add, mul_add]
  map_smul' c x := by
    let _ := Classical.decEq Γ
    let f : StrictSpinAlgebra d → ℂ :=
      _root_.DirectLimit.lift
        (fun _ _ h ↦ PiTensorProduct.finsetTransition ℂ (LocalSpinMat d) h)
        (fun K y ↦ (Fintype.card (SpinConfig d K) : ℂ)⁻¹ *
          (CStarMatrix.ofMatrix.symm (finsetMatrixEquiv d K y)).trace)
        (fun _ _ h u ↦ trace_finsetMatrixEquiv_compat d h u)
    refine strictSpinAlgebra_induction_on d (C := fun y ↦ f (c • y) = (RingHom.id ℂ) c • f y) x
      fun J M ↦ ?_
    have hof (N : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) :
        f (strictOfFinset d J N) =
          (Fintype.card (SpinConfig d J) : ℂ)⁻¹ * (CStarMatrix.ofMatrix.symm N).trace := by
      let u := (finsetMatrixEquiv d J).symm N
      change f (InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J u) = _
      have h1 : f (InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J u) =
          (Fintype.card (SpinConfig d J) : ℂ)⁻¹ *
            (CStarMatrix.ofMatrix.symm (finsetMatrixEquiv d J u)).trace := rfl
      rw [h1]; dsimp only [u]; rw [AlgEquiv.apply_symm_apply]
    rw [← map_smul, RingHom.id_apply]
    change f (strictOfFinset d J (c • M)) = c * f (strictOfFinset d J M)
    rw [hof (c • M), hof M]
    change _ * ((c • CStarMatrix.ofMatrix.symm M).trace) = _
    rw [Matrix.trace_smul, smul_eq_mul]; ring

/-- Defining formula for `CStarAlgebra.strictTrace` on `strictOfFinset`. -/
@[simp]
theorem strictTrace_strictOfFinset [DecidableEq Γ] (J : Finset Γ)
    (M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) :
    strictTrace d (strictOfFinset d J M) =
      (Fintype.card (SpinConfig d J) : ℂ)⁻¹ * (CStarMatrix.ofMatrix.symm M).trace := by
  let x := (finsetMatrixEquiv d J).symm M
  have h1 : strictTrace d (InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J x) =
      (let _ := Classical.decEq Γ;
        (Fintype.card (SpinConfig d J) : ℂ)⁻¹ *
          (CStarMatrix.ofMatrix.symm (finsetMatrixEquiv d J x)).trace) := rfl
  have h2 := h1.trans (congrArg (fun dec : DecidableEq Γ ↦ let _ := dec;
    (Fintype.card (SpinConfig d J) : ℂ)⁻¹ *
      (CStarMatrix.ofMatrix.symm (finsetMatrixEquiv d J x)).trace)
    (Subsingleton.elim (Classical.decEq Γ) ‹DecidableEq Γ›))
  change strictTrace d (InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J x) = _
  rw [h2]; dsimp only [x]; rw [AlgEquiv.apply_symm_apply]

/-- `CStarAlgebra.strictTrace` is unital. -/
@[simp]
theorem strictTrace_one : strictTrace d 1 = 1 := by
  classical
  rw [← map_one (strictOfFinset d ∅), strictTrace_strictOfFinset]
  change (Fintype.card (SpinConfig d ∅) : ℂ)⁻¹ * (1 : Matrix _ _ ℂ).trace = 1
  rw [Matrix.trace_one]; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- `CStarAlgebra.strictTrace` is tracial. -/
theorem strictTrace_mul_comm (x y : StrictSpinAlgebra d) :
    strictTrace d (x * y) = strictTrace d (y * x) := by
  classical
  obtain ⟨J, M₁, M₂, rfl, rfl⟩ := exists_pair_strictOfFinset d x y
  rw [← map_mul, ← map_mul, strictTrace_strictOfFinset, strictTrace_strictOfFinset,
    CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul, Matrix.trace_mul_comm]

/-- `CStarAlgebra.strictTrace` is nonnegative on elements of the form `star x * x`. -/
theorem strictTrace_star_mul_self_nonneg (x : StrictSpinAlgebra d) :
    0 ≤ strictTrace d (star x * x) := by
  classical
  refine strictSpinAlgebra_induction_on d (C := fun y ↦ 0 ≤ strictTrace d (star y * y)) x
    fun J M ↦ ?_
  rw [← map_star, ← map_mul, strictTrace_strictOfFinset]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
  change 0 ≤ ∑ σ : SpinConfig d J, ∑ ρ : SpinConfig d J, star (M ρ σ) * M ρ σ
  exact Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun ρ _ ↦ star_mul_self_nonneg (M ρ σ)

/-- `CStarAlgebra.strictTrace` is contractive: `‖strictTrace d x‖ ≤ ‖x‖`. -/
theorem strictTrace_norm_le (x : StrictSpinAlgebra d) : ‖strictTrace d x‖ ≤ ‖x‖ := by
  classical
  refine strictSpinAlgebra_induction_on d (C := fun y ↦ ‖strictTrace d y‖ ≤ ‖y‖) x fun J M ↦ ?_
  rw [strictTrace_strictOfFinset, norm_strictOfFinset, norm_mul, norm_inv]
  have htr : ‖(CStarMatrix.ofMatrix.symm M).trace‖ ≤
      (Fintype.card (SpinConfig d J) : ℝ) * ‖M‖ := by
    calc ‖∑ σ : SpinConfig d J, M σ σ‖
      _ ≤ ∑ σ : SpinConfig d J, ‖M σ σ‖ := norm_sum_le _ _
      _ ≤ ∑ _ : SpinConfig d J, ‖M‖ := Finset.sum_le_sum fun _ _ ↦ CStarMatrix.norm_entry_le_norm
      _ = (Fintype.card (SpinConfig d J) : ℝ) * ‖M‖ := by simp
  have hc_pos : (0 : ℝ) < Fintype.card (SpinConfig d J) := by positivity
  calc ‖(Fintype.card (SpinConfig d J) : ℂ)‖⁻¹ * ‖(CStarMatrix.ofMatrix.symm M).trace‖
    _ = (Fintype.card (SpinConfig d J) : ℝ)⁻¹ * ‖(CStarMatrix.ofMatrix.symm M).trace‖ := by simp
    _ ≤ (Fintype.card (SpinConfig d J) : ℝ)⁻¹ *
          ((Fintype.card (SpinConfig d J) : ℝ) * ‖M‖) := by gcongr
    _ = ‖M‖ := by field_simp

end StrictSpinAlgebra

end CStarAlgebra
