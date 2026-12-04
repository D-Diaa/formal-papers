module

public import PaperLib.RepresentationTheory.Rep.TowerCategory
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Classical Group Witt Towers and Block Levi Embeddings

This module constructs the classical group Witt towers over arbitrary commutative rings and fields
in all characteristics (including characteristic two), together with their block-diagonal Levi
embeddings and finite-dimensional tower representation categories:

1. **General linear tower (`glGroupTower`) and block Levi embedding (`glLeviEmbed`)**:
   The injective block-diagonal homomorphism `GL_r(F) × GL_d(F) ↪ GL_{r+d}(F)` and the step-one
   embedding `GL_n(F) ↪ GL_{n+1}(F)` sending `g ↦ diag(g, 1)`.
2. **Symplectic Witt tower (`spGroupTower`) and block Levi embedding (`symplecticLeviEmbed`)**:
   The injective Witt Levi homomorphism `Sp_{2r}(F) × GL_d(F) ↪ Sp_{2(r+d)}(F)` acting on the
   added hyperbolic summand by `(A, (A⁻¹)ᵀ)` and the step-one embedding `Sp_{2n}(F) ↪ Sp_{2n+2}(F)`.
3. **Orthogonal Witt towers (`orthogonalWittTower`) and block Levi embeddings
   (`orthogonalLeviEmbed`)**: For any quadratic form `Qₐ` on a kernel module `Vₐ` over a
   commutative ring `F`, we define `hyperbolicQuadraticForm` on `Fⁿ ⊕ Fⁿ`, the Witt space
   `WittSpace Vₐ F n = Vₐ × (Fⁿ ⊕ Fⁿ)` equipped with `wittQuadraticForm Qₐ n`, the injective Levi
   homomorphism `O(V_r) × GL_d(F) ↪ O(V_{r+d})` acting as `(g, A, (A⁻¹)ᵀ)`, and the step-one Witt
   tower `orthogonalWittTower Qₐ` using `TauCeti.QuadraticMap.orthogonalGroup` uniformly in every
   characteristic. We also provide the standard anisotropic kernels for `O_{2n}^+`, `O_{2n+1}`,
   odd-characteristic `O_{2n}^-`, and characteristic-two Artin--Schreier `O_{2n}^-`.
4. **Unitary Witt towers (`unitaryWittTower`) and block Levi embeddings (`unitaryLeviEmbed`)**:
   For an involutive ring automorphism `σ : F ≃+* F` and a `σ`-sesquilinear kernel form `hₐ` on
   `Vₐ`, we define `HermitianIsometryGroup σ H`, `hyperbolicHermitianForm`, `wittHermitianForm`,
   the injective Witt embedding `unitaryWittEmbed`, and the injective Levi embedding
   `unitaryLeviEmbed` acting as `(g, A, (σ(A⁻¹))ᵀ)`.
5. **Tower representation categories and non-vacuity**: We instantiate `TowerFDRepCat R T` for
   all four classical Witt towers and exhibit non-zero trivial objects in every degree together
   with concrete `ZMod 3`, `ZMod 2`, and `ℚ` witnesses.
-/

public section

universe u v w

namespace ClassicalGroups.WittTower

open CategoryTheory
open CategoryTheory.TowerRep
open Matrix

/-! ### 1. General linear Witt tower and block Levi embeddings -/

section GeneralLinear

private def glBlockDiag (F : Type u) [CommRing F] (r d : ℕ) :
    GL (Fin r) F × GL (Fin d) F →* GL (Fin r ⊕ Fin d) F where
  toFun p :=
    { val := Matrix.fromBlocks p.1.val 0 0 p.2.val
      inv := Matrix.fromBlocks p.1.inv 0 0 p.2.inv
      val_inv := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
      inv_val := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one] }
  map_one' := by apply Units.ext; exact Matrix.fromBlocks_one
  map_mul' p q := by
    apply Units.ext
    change Matrix.fromBlocks (p.1.val * q.1.val) 0 0 (p.2.val * q.2.val) =
      Matrix.fromBlocks p.1.val 0 0 p.2.val * Matrix.fromBlocks q.1.val 0 0 q.2.val
    rw [Matrix.fromBlocks_multiply]; simp

/-- The block-diagonal Levi embedding `GL (Fin r) F × GL (Fin d) F →* GL (Fin (r + d)) F`
placing the two blocks along the diagonal via `finSumFinEquiv`. -/
def glLeviEmbed (F : Type u) [CommRing F] (r d : ℕ) :
    GL (Fin r) F × GL (Fin d) F →* GL (Fin (r + d)) F :=
  (Matrix.GeneralLinearGroup.reindex F (finSumFinEquiv (m := r) (n := d))).toMonoidHom.comp
    (glBlockDiag F r d)

/-- Unfolding lemma for the underlying matrix of `glLeviEmbed`. -/
theorem glLeviEmbed_coe (F : Type u) [CommRing F] (r d : ℕ)
    (g : GL (Fin r) F) (A : GL (Fin d) F) :
    (glLeviEmbed F r d (g, A)).val =
      Matrix.reindex (finSumFinEquiv (m := r) (n := d)) (finSumFinEquiv (m := r) (n := d))
        (Matrix.fromBlocks g.val 0 0 A.val) := by
  rfl

/-- Top-left block entry of `glLeviEmbed`. -/
@[simp]
theorem glLeviEmbed_apply_castAdd_castAdd (F : Type u) [CommRing F] (r d : ℕ)
    (g : GL (Fin r) F) (A : GL (Fin d) F) (i j : Fin r) :
    (glLeviEmbed F r d (g, A)).val (Fin.castAdd d i) (Fin.castAdd d j) = g.val i j := by
  rw [glLeviEmbed_coe, Matrix.reindex_apply]
  change Matrix.fromBlocks g.val 0 0 A.val
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = g.val i j
  simp

/-- Top-right block entry of `glLeviEmbed`. -/
@[simp]
theorem glLeviEmbed_apply_castAdd_natAdd (F : Type u) [CommRing F] (r d : ℕ)
    (g : GL (Fin r) F) (A : GL (Fin d) F) (i : Fin r) (j : Fin d) :
    (glLeviEmbed F r d (g, A)).val (Fin.castAdd d i) (Fin.natAdd r j) = 0 := by
  rw [glLeviEmbed_coe, Matrix.reindex_apply]
  change Matrix.fromBlocks g.val 0 0 A.val
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = 0
  simp

/-- Bottom-left block entry of `glLeviEmbed`. -/
@[simp]
theorem glLeviEmbed_apply_natAdd_castAdd (F : Type u) [CommRing F] (r d : ℕ)
    (g : GL (Fin r) F) (A : GL (Fin d) F) (i : Fin d) (j : Fin r) :
    (glLeviEmbed F r d (g, A)).val (Fin.natAdd r i) (Fin.castAdd d j) = 0 := by
  rw [glLeviEmbed_coe, Matrix.reindex_apply]
  change Matrix.fromBlocks g.val 0 0 A.val
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = 0
  simp

/-- Bottom-right block entry of `glLeviEmbed`. -/
@[simp]
theorem glLeviEmbed_apply_natAdd_natAdd (F : Type u) [CommRing F] (r d : ℕ)
    (g : GL (Fin r) F) (A : GL (Fin d) F) (i j : Fin d) :
    (glLeviEmbed F r d (g, A)).val (Fin.natAdd r i) (Fin.natAdd r j) = A.val i j := by
  rw [glLeviEmbed_coe, Matrix.reindex_apply]
  change Matrix.fromBlocks g.val 0 0 A.val
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = A.val i j
  simp

/-- The general linear block Levi embedding `glLeviEmbed F r d` is injective. -/
theorem glLeviEmbed_injective (F : Type u) [CommRing F] (r d : ℕ) :
    Function.Injective (glLeviEmbed F r d) := by
  rintro ⟨g₁, A₁⟩ ⟨g₂, A₂⟩ h
  have hmat := congrArg Units.val h
  apply Prod.ext
  · apply Matrix.GeneralLinearGroup.ext; intro i j
    have hij := congrFun (congrFun hmat (Fin.castAdd d i)) (Fin.castAdd d j)
    simpa only [glLeviEmbed_apply_castAdd_castAdd] using hij
  · apply Matrix.GeneralLinearGroup.ext; intro i j
    have hij := congrFun (congrFun hmat (Fin.natAdd r i)) (Fin.natAdd r j)
    simpa only [glLeviEmbed_apply_natAdd_natAdd] using hij

/-- The canonical step-one embedding `GL (Fin n) F →* GL (Fin (n + 1)) F` sending
`g ↦ diag(g, 1)`. -/
def glEmbed (F : Type u) [CommRing F] (n : ℕ) : GL (Fin n) F →* GL (Fin (n + 1)) F :=
  (glLeviEmbed F n 1).comp (MonoidHom.inl (GL (Fin n) F) (GL (Fin 1) F))

/-- Unfolding lemma for `glEmbed`. -/
theorem glEmbed_def (F : Type u) [CommRing F] (n : ℕ) :
    glEmbed F n = (glLeviEmbed F n 1).comp (MonoidHom.inl (GL (Fin n) F) (GL (Fin 1) F)) := by
  rfl

/-- Action of `glEmbed` on a matrix element `g`. -/
@[simp]
theorem glEmbed_apply (F : Type u) [CommRing F] (n : ℕ) (g : GL (Fin n) F) :
    glEmbed F n g = glLeviEmbed F n 1 (g, 1) := by
  rfl

/-- Upper-left entry of `glEmbed`. -/
theorem glEmbed_apply_castSucc_castSucc (F : Type u) [CommRing F] (n : ℕ)
    (g : GL (Fin n) F) (i j : Fin n) :
    (glEmbed F n g).val i.castSucc j.castSucc = g.val i j :=
  glLeviEmbed_apply_castAdd_castAdd F n 1 g 1 i j

/-- Bottom-right entry of `glEmbed`. -/
theorem glEmbed_apply_last_last (F : Type u) [CommRing F] (n : ℕ) (g : GL (Fin n) F) :
    (glEmbed F n g).val (Fin.last n) (Fin.last n) = 1 := by
  have h := glLeviEmbed_apply_natAdd_natAdd F n 1 g 1 0 0
  have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n := by ext; simp
  rw [hlast] at h
  simpa using h

/-- The step-one embedding `glEmbed F n` is injective. -/
theorem glEmbed_injective (F : Type u) [CommRing F] (n : ℕ) :
    Function.Injective (glEmbed F n) := fun _ _ h ↦
  congrArg Prod.fst (glLeviEmbed_injective F n 1 h)

/-- The general linear group tower `GL_0(F) ↪ GL_1(F) ↪ GL_2(F) ↪ ⋯`. -/
@[expose] def glGroupTower (F : Type u) [CommRing F] : GroupTower.{u} where
  group n := GL (Fin n) F
  instGroup _ := inferInstance
  embed n := glEmbed F n
  embed_injective n := glEmbed_injective F n

/-- The `n`-th group in `glGroupTower F` is `GL (Fin n) F`. -/
@[simp]
theorem glGroupTower_group (F : Type u) [CommRing F] (n : ℕ) :
    (glGroupTower F).group n = GL (Fin n) F := rfl

/-- The `n`-th transition homomorphism in `glGroupTower F` is `glEmbed F n`. -/
@[simp]
theorem glGroupTower_embed (F : Type u) [CommRing F] (n : ℕ) :
    (glGroupTower F).embed n = glEmbed F n := rfl

end GeneralLinear

/-! ### 2. Symplectic Witt tower and block Levi embeddings -/

section Symplectic

private theorem reindex_transpose {m n α : Type*} (e : m ≃ n) (M : Matrix m m α) :
    (Matrix.reindex e e M)ᵀ = Matrix.reindex e e Mᵀ := by
  ext i j; simp [Matrix.reindex_apply]

private theorem reindex_mul {m n α : Type*} [Fintype m] [Fintype n] [NonUnitalNonAssocSemiring α]
    (e : m ≃ n) (M N : Matrix m m α) :
    Matrix.reindex e e M * Matrix.reindex e e N = Matrix.reindex e e (M * N) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun k ↦ M (e.symm i) k * N k (e.symm j))

private theorem reindex_add {m n α : Type*} [Add α] (e : m ≃ n) (M N : Matrix m m α) :
    Matrix.reindex e e M + Matrix.reindex e e N = Matrix.reindex e e (M + N) := by
  ext i j; simp [Matrix.reindex_apply]

private theorem reindex_sub {m n α : Type*} [Sub α] (e : m ≃ n) (M N : Matrix m m α) :
    Matrix.reindex e e M - Matrix.reindex e e N = Matrix.reindex e e (M - N) := by
  ext i j; simp [Matrix.reindex_apply]

private theorem reindex_one {m n α : Type*} [DecidableEq m] [DecidableEq n] [Zero α] [One α]
    (e : m ≃ n) :
    Matrix.reindex e e (1 : Matrix m m α) = 1 := by
  ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]

private theorem reindex_zero {m n α : Type*} [Zero α] (e : m ≃ n) :
    Matrix.reindex e e (0 : Matrix m m α) = 0 := by
  ext i j; simp [Matrix.reindex_apply]

private def spLeviMatrix {F : Type u} [CommRing F] {r d : ℕ}
    (g : Matrix.symplecticGroup (Fin r) F) (A : GL (Fin d) F) :
    Matrix (Fin (r + d) ⊕ Fin (r + d)) (Fin (r + d) ⊕ Fin (r + d)) F :=
  let e := finSumFinEquiv (m := r) (n := d)
  Matrix.fromBlocks
    (Matrix.reindex e e (Matrix.fromBlocks g.1.toBlocks₁₁ 0 0 A.val))
    (Matrix.reindex e e (Matrix.fromBlocks g.1.toBlocks₁₂ 0 0 0))
    (Matrix.reindex e e (Matrix.fromBlocks g.1.toBlocks₂₁ 0 0 0))
    (Matrix.reindex e e (Matrix.fromBlocks g.1.toBlocks₂₂ 0 0 A.invᵀ))

private theorem spLeviMatrix_mem {F : Type u} [CommRing F] {r d : ℕ}
    (g : Matrix.symplecticGroup (Fin r) F) (A : GL (Fin d) F) :
    spLeviMatrix g A ∈ Matrix.symplecticGroup (Fin (r + d)) F := by
  have hg : Matrix.fromBlocks g.1.toBlocks₁₁ g.1.toBlocks₁₂ g.1.toBlocks₂₁ g.1.toBlocks₂₂ ∈
      Matrix.symplecticGroup (Fin r) F := by
    rw [Matrix.fromBlocks_toBlocks]; exact g.2
  rcases (SymplecticGroup.fromBlocks_mem_iff).mp hg with ⟨h1, h2, h3⟩
  rw [spLeviMatrix, SymplecticGroup.fromBlocks_mem_iff]
  have hAt : A.valᵀ * A.invᵀ = 1 := by
    rw [← Matrix.transpose_mul, A.inv_val, Matrix.transpose_one]
  refine ⟨?_, ?_, ?_⟩
  · simp only [reindex_transpose, Matrix.fromBlocks_transpose, Matrix.transpose_zero, reindex_mul,
      Matrix.fromBlocks_multiply]
    simp [h1]
  · simp only [reindex_transpose, Matrix.fromBlocks_transpose, Matrix.transpose_zero, reindex_mul,
      Matrix.fromBlocks_multiply]
    simp [h2]
  · simp only [reindex_transpose, Matrix.fromBlocks_transpose, Matrix.transpose_zero, reindex_mul,
      Matrix.fromBlocks_multiply, reindex_sub, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add]
    rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp only [neg_zero, add_zero]
    rw [← sub_eq_add_neg, h3, hAt, Matrix.fromBlocks_one, reindex_one]

/-- The symplectic Witt Levi embedding
`Matrix.symplecticGroup (Fin r) F × GL (Fin d) F →* Matrix.symplecticGroup (Fin (r + d)) F`
acting as `g` on `F^{2r}`, `A` on `V_d^+`, and `(A⁻¹)ᵀ` on `V_d^-`. -/
def symplecticLeviEmbed (F : Type u) [CommRing F] (r d : ℕ) :
    Matrix.symplecticGroup (Fin r) F × GL (Fin d) F →*
      Matrix.symplecticGroup (Fin (r + d)) F where
  toFun p := ⟨spLeviMatrix p.1 p.2, spLeviMatrix_mem p.1 p.2⟩
  map_one' := by
    apply Subtype.ext
    change spLeviMatrix (1 : Matrix.symplecticGroup (Fin r) F) (1 : GL (Fin d) F) = 1
    have h1 : (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) = Matrix.fromBlocks 1 0 0 1 :=
      Matrix.fromBlocks_one.symm
    have h11 : (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F).toBlocks₁₁ = 1 := by
      rw [h1]; exact Matrix.toBlocks_fromBlocks₁₁ _ _ _ _
    have h12 : (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F).toBlocks₁₂ = 0 := by
      rw [h1]; exact Matrix.toBlocks_fromBlocks₁₂ _ _ _ _
    have h21 : (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F).toBlocks₂₁ = 0 := by
      rw [h1]; exact Matrix.toBlocks_fromBlocks₂₁ _ _ _ _
    have h22 : (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F).toBlocks₂₂ = 1 := by
      rw [h1]; exact Matrix.toBlocks_fromBlocks₂₂ _ _ _ _
    dsimp only [spLeviMatrix]
    change Matrix.fromBlocks
      (Matrix.reindex _ _ (Matrix.fromBlocks (1 : Matrix _ _ F).toBlocks₁₁ 0 0 1))
      (Matrix.reindex _ _ (Matrix.fromBlocks (1 : Matrix _ _ F).toBlocks₁₂ 0 0 0))
      (Matrix.reindex _ _ (Matrix.fromBlocks (1 : Matrix _ _ F).toBlocks₂₁ 0 0 0))
      (Matrix.reindex _ _ (Matrix.fromBlocks (1 : Matrix _ _ F).toBlocks₂₂ 0 0 1ᵀ)) = 1
    rw [h11, h12, h21, h22, Matrix.transpose_one, Matrix.fromBlocks_one, Matrix.fromBlocks_zero,
      reindex_one, reindex_zero, Matrix.fromBlocks_one]
  map_mul' p q := by
    apply Subtype.ext
    change spLeviMatrix (p.1 * q.1) (p.2 * q.2) = spLeviMatrix p.1 p.2 * spLeviMatrix q.1 q.2
    have hmul : p.1.1 * q.1.1 =
        Matrix.fromBlocks
          (p.1.1.toBlocks₁₁ * q.1.1.toBlocks₁₁ + p.1.1.toBlocks₁₂ * q.1.1.toBlocks₂₁)
          (p.1.1.toBlocks₁₁ * q.1.1.toBlocks₁₂ + p.1.1.toBlocks₁₂ * q.1.1.toBlocks₂₂)
          (p.1.1.toBlocks₂₁ * q.1.1.toBlocks₁₁ + p.1.1.toBlocks₂₂ * q.1.1.toBlocks₂₁)
          (p.1.1.toBlocks₂₁ * q.1.1.toBlocks₁₂ + p.1.1.toBlocks₂₂ * q.1.1.toBlocks₂₂) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks p.1.1, ← Matrix.fromBlocks_toBlocks q.1.1]
      exact Matrix.fromBlocks_multiply _ _ _ _ _ _ _ _
    have hinvT : (p.2 * q.2).invᵀ = p.2.invᵀ * q.2.invᵀ := by
      rw [← Matrix.transpose_mul]; rfl
    have hcoe : (p.1 * q.1 : Matrix.symplecticGroup (Fin r) F).1 = p.1.1 * q.1.1 := rfl
    dsimp only [spLeviMatrix]
    rw [Matrix.fromBlocks_multiply, reindex_mul, reindex_mul, reindex_mul, reindex_mul,
      reindex_mul, reindex_mul, reindex_mul, reindex_mul,
      reindex_add, reindex_add, reindex_add, reindex_add,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add, Matrix.fromBlocks_add, Matrix.fromBlocks_add, Matrix.fromBlocks_add,
      hcoe, hmul, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, hinvT]
    simp

/-- Unfolding lemma for the underlying matrix of `symplecticLeviEmbed`. -/
theorem symplecticLeviEmbed_coe (F : Type u) [CommRing F] (r d : ℕ)
    (g : Matrix.symplecticGroup (Fin r) F) (A : GL (Fin d) F) :
    (symplecticLeviEmbed F r d (g, A)).1 =
      let e := finSumFinEquiv (m := r) (n := d)
      Matrix.fromBlocks
        (Matrix.reindex e e (Matrix.fromBlocks g.1.toBlocks₁₁ 0 0 A.val))
        (Matrix.reindex e e (Matrix.fromBlocks g.1.toBlocks₁₂ 0 0 0))
        (Matrix.reindex e e (Matrix.fromBlocks g.1.toBlocks₂₁ 0 0 0))
        (Matrix.reindex e e (Matrix.fromBlocks g.1.toBlocks₂₂ 0 0 A.invᵀ)) := by
  rfl

/-- Top-left symplectic block entry of `symplecticLeviEmbed` on `Fin r`. -/
@[simp]
theorem symplecticLeviEmbed_apply_inl_inl_castAdd (F : Type u) [CommRing F] (r d : ℕ)
    (g : Matrix.symplecticGroup (Fin r) F) (A : GL (Fin d) F) (i j : Fin r) :
    (symplecticLeviEmbed F r d (g, A)).1
        (Sum.inl (Fin.castAdd d i)) (Sum.inl (Fin.castAdd d j)) =
      g.1 (Sum.inl i) (Sum.inl j) := by
  rw [symplecticLeviEmbed_coe]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.reindex_apply, Matrix.submatrix_apply]
  change Matrix.fromBlocks g.1.toBlocks₁₁ 0 0 A.val
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = _
  simp [Matrix.toBlocks₁₁]

/-- Top-right symplectic block entry of `symplecticLeviEmbed` on `Fin r`. -/
@[simp]
theorem symplecticLeviEmbed_apply_inl_inr_castAdd (F : Type u) [CommRing F] (r d : ℕ)
    (g : Matrix.symplecticGroup (Fin r) F) (A : GL (Fin d) F) (i j : Fin r) :
    (symplecticLeviEmbed F r d (g, A)).1
        (Sum.inl (Fin.castAdd d i)) (Sum.inr (Fin.castAdd d j)) =
      g.1 (Sum.inl i) (Sum.inr j) := by
  rw [symplecticLeviEmbed_coe]
  simp only [Matrix.fromBlocks_apply₁₂, Matrix.reindex_apply, Matrix.submatrix_apply]
  change Matrix.fromBlocks g.1.toBlocks₁₂ 0 0 0
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = _
  simp [Matrix.toBlocks₁₂]

/-- Bottom-left symplectic block entry of `symplecticLeviEmbed` on `Fin r`. -/
@[simp]
theorem symplecticLeviEmbed_apply_inr_inl_castAdd (F : Type u) [CommRing F] (r d : ℕ)
    (g : Matrix.symplecticGroup (Fin r) F) (A : GL (Fin d) F) (i j : Fin r) :
    (symplecticLeviEmbed F r d (g, A)).1
        (Sum.inr (Fin.castAdd d i)) (Sum.inl (Fin.castAdd d j)) =
      g.1 (Sum.inr i) (Sum.inl j) := by
  rw [symplecticLeviEmbed_coe]
  simp only [Matrix.fromBlocks_apply₂₁, Matrix.reindex_apply, Matrix.submatrix_apply]
  change Matrix.fromBlocks g.1.toBlocks₂₁ 0 0 0
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = _
  simp [Matrix.toBlocks₂₁]

/-- Bottom-right symplectic block entry of `symplecticLeviEmbed` on `Fin r`. -/
@[simp]
theorem symplecticLeviEmbed_apply_inr_inr_castAdd (F : Type u) [CommRing F] (r d : ℕ)
    (g : Matrix.symplecticGroup (Fin r) F) (A : GL (Fin d) F) (i j : Fin r) :
    (symplecticLeviEmbed F r d (g, A)).1
        (Sum.inr (Fin.castAdd d i)) (Sum.inr (Fin.castAdd d j)) =
      g.1 (Sum.inr i) (Sum.inr j) := by
  rw [symplecticLeviEmbed_coe]
  simp only [Matrix.fromBlocks_apply₂₂, Matrix.reindex_apply, Matrix.submatrix_apply]
  change Matrix.fromBlocks g.1.toBlocks₂₂ 0 0 A.invᵀ
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = _
  simp [Matrix.toBlocks₂₂]

/-- Linear block entry of `symplecticLeviEmbed` on `V_d^+`. -/
@[simp]
theorem symplecticLeviEmbed_apply_inl_inl_natAdd (F : Type u) [CommRing F] (r d : ℕ)
    (g : Matrix.symplecticGroup (Fin r) F) (A : GL (Fin d) F) (i j : Fin d) :
    (symplecticLeviEmbed F r d (g, A)).1
        (Sum.inl (Fin.natAdd r i)) (Sum.inl (Fin.natAdd r j)) = A.val i j := by
  rw [symplecticLeviEmbed_coe]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.reindex_apply, Matrix.submatrix_apply]
  change Matrix.fromBlocks g.1.toBlocks₁₁ 0 0 A.val
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
  simp

/-- Dual linear block entry of `symplecticLeviEmbed` on `V_d^-`. -/
@[simp]
theorem symplecticLeviEmbed_apply_inr_inr_natAdd (F : Type u) [CommRing F] (r d : ℕ)
    (g : Matrix.symplecticGroup (Fin r) F) (A : GL (Fin d) F) (i j : Fin d) :
    (symplecticLeviEmbed F r d (g, A)).1
        (Sum.inr (Fin.natAdd r i)) (Sum.inr (Fin.natAdd r j)) = A.inv j i := by
  rw [symplecticLeviEmbed_coe]
  simp only [Matrix.fromBlocks_apply₂₂, Matrix.reindex_apply, Matrix.submatrix_apply]
  change Matrix.fromBlocks g.1.toBlocks₂₂ 0 0 A.invᵀ
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
  simp

/-- The symplectic Witt Levi embedding `symplecticLeviEmbed F r d` is injective. -/
theorem symplecticLeviEmbed_injective (F : Type u) [CommRing F] (r d : ℕ) :
    Function.Injective (symplecticLeviEmbed F r d) := by
  rintro ⟨g₁, A₁⟩ ⟨g₂, A₂⟩ h
  have hmat := congrArg Subtype.val h
  apply Prod.ext
  · apply Subtype.ext; ext x y
    rcases x with i | i <;> rcases y with j | j
    · simpa only [symplecticLeviEmbed_apply_inl_inl_castAdd] using
        congrFun (congrFun hmat (Sum.inl (Fin.castAdd d i))) (Sum.inl (Fin.castAdd d j))
    · simpa only [symplecticLeviEmbed_apply_inl_inr_castAdd] using
        congrFun (congrFun hmat (Sum.inl (Fin.castAdd d i))) (Sum.inr (Fin.castAdd d j))
    · simpa only [symplecticLeviEmbed_apply_inr_inl_castAdd] using
        congrFun (congrFun hmat (Sum.inr (Fin.castAdd d i))) (Sum.inl (Fin.castAdd d j))
    · simpa only [symplecticLeviEmbed_apply_inr_inr_castAdd] using
        congrFun (congrFun hmat (Sum.inr (Fin.castAdd d i))) (Sum.inr (Fin.castAdd d j))
  · apply Matrix.GeneralLinearGroup.ext; intro i j
    simpa only [symplecticLeviEmbed_apply_inl_inl_natAdd] using
      congrFun (congrFun hmat (Sum.inl (Fin.natAdd r i))) (Sum.inl (Fin.natAdd r j))

/-- The canonical step-one symplectic embedding
`Matrix.symplecticGroup (Fin n) F →* Matrix.symplecticGroup (Fin (n + 1)) F`
extending by the identity on an added hyperbolic plane. -/
def spEmbed (F : Type u) [CommRing F] (n : ℕ) :
    Matrix.symplecticGroup (Fin n) F →* Matrix.symplecticGroup (Fin (n + 1)) F :=
  (symplecticLeviEmbed F n 1).comp (MonoidHom.inl (Matrix.symplecticGroup (Fin n) F) (GL (Fin 1) F))

/-- Unfolding lemma for `spEmbed`. -/
theorem spEmbed_def (F : Type u) [CommRing F] (n : ℕ) :
    spEmbed F n =
      (symplecticLeviEmbed F n 1).comp
        (MonoidHom.inl (Matrix.symplecticGroup (Fin n) F) (GL (Fin 1) F)) := by
  rfl

/-- Action of `spEmbed` on an element `g`. -/
@[simp]
theorem spEmbed_apply (F : Type u) [CommRing F] (n : ℕ) (g : Matrix.symplecticGroup (Fin n) F) :
    spEmbed F n g = symplecticLeviEmbed F n 1 (g, 1) := by
  rfl

/-- The step-one symplectic embedding `spEmbed F n` is injective. -/
theorem spEmbed_injective (F : Type u) [CommRing F] (n : ℕ) :
    Function.Injective (spEmbed F n) := fun _ _ h ↦
  congrArg Prod.fst (symplecticLeviEmbed_injective F n 1 h)

/-- The symplectic Witt group tower `Sp_0(F) ↪ Sp_2(F) ↪ Sp_4(F) ↪ ⋯`. -/
@[expose] def spGroupTower (F : Type u) [CommRing F] : GroupTower.{u} where
  group n := Matrix.symplecticGroup (Fin n) F
  instGroup _ := inferInstance
  embed n := spEmbed F n
  embed_injective n := spEmbed_injective F n

/-- The `n`-th group in `spGroupTower F` is `Matrix.symplecticGroup (Fin n) F`. -/
@[simp]
theorem spGroupTower_group (F : Type u) [CommRing F] (n : ℕ) :
    (spGroupTower F).group n = Matrix.symplecticGroup (Fin n) F := rfl

/-- The `n`-th transition homomorphism in `spGroupTower F` is `spEmbed F n`. -/
@[simp]
theorem spGroupTower_embed (F : Type u) [CommRing F] (n : ℕ) :
    (spGroupTower F).embed n = spEmbed F n := rfl

end Symplectic

/-! ### 3. Orthogonal Witt towers, anisotropic kernels, and block Levi embeddings -/

section Orthogonal

/-- The standard hyperbolic quadratic form `Q(x, y) = ∑ i, x i * y i` on `Fin n ⊕ Fin n → F`,
valid in every characteristic (including characteristic two). -/
def hyperbolicQuadraticForm (F : Type u) [CommRing F] (n : ℕ) :
    QuadraticForm F (Fin n ⊕ Fin n → F) where
  toFun v := ∑ i : Fin n, v (Sum.inl i) * v (Sum.inr i)
  toFun_smul a v := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exists_companion' := by
    let B : (Fin n ⊕ Fin n → F) →ₗ[F] (Fin n ⊕ Fin n → F) →ₗ[F] F :=
      LinearMap.mk₂ F
        (fun v w ↦ ∑ i : Fin n,
          (v (Sum.inl i) * w (Sum.inr i) + v (Sum.inr i) * w (Sum.inl i)))
        (fun _ _ _ ↦ by
          simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring)
        (fun _ _ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring)
        (fun _ _ _ ↦ by
          simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring)
        (fun _ _ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    refine ⟨B, fun v w ↦ ?_⟩
    simp only [B, LinearMap.mk₂_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluation of `hyperbolicQuadraticForm`. -/
@[simp]
theorem hyperbolicQuadraticForm_apply (F : Type u) [CommRing F] (n : ℕ)
    (v : Fin n ⊕ Fin n → F) :
    hyperbolicQuadraticForm F n v = ∑ i : Fin n, v (Sum.inl i) * v (Sum.inr i) := by
  rfl

/-- The Witt space `V_n = Vₐ × (Fⁿ ⊕ Fⁿ)` obtained by adjoining `n` hyperbolic planes to a
kernel module `Vₐ`. -/
abbrev WittSpace (Vₐ : Type v) (F : Type u) (n : ℕ) : Type (max v u) :=
  Vₐ × (Fin n ⊕ Fin n → F)

/-- The Witt quadratic form `Qₐ ⊥ H_n` on `WittSpace Vₐ F n`. -/
def wittQuadraticForm {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ] [Module F Vₐ]
    (Qₐ : QuadraticForm F Vₐ) (n : ℕ) : QuadraticForm F (WittSpace Vₐ F n) :=
  Qₐ.prod (hyperbolicQuadraticForm F n)

/-- Unfolding lemma for `wittQuadraticForm`. -/
theorem wittQuadraticForm_def {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (Qₐ : QuadraticForm F Vₐ) (n : ℕ) :
    wittQuadraticForm Qₐ n = Qₐ.prod (hyperbolicQuadraticForm F n) := by
  rfl

/-- Evaluation of `wittQuadraticForm`. -/
@[simp]
theorem wittQuadraticForm_apply {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (Qₐ : QuadraticForm F Vₐ) (n : ℕ) (x : Vₐ) (v : Fin n ⊕ Fin n → F) :
    wittQuadraticForm Qₐ n (x, v) = Qₐ x + ∑ i : Fin n, v (Sum.inl i) * v (Sum.inr i) := by
  rfl

/-- Canonical linear equivalence splitting `WittSpace Vₐ F (r + d)` into
`WittSpace Vₐ F r × (Fin d → F) × (Fin d → F)`. -/
def wittSplitEquiv (Vₐ : Type v) (F : Type u) [CommRing F] [AddCommGroup Vₐ] [Module F Vₐ]
    (r d : ℕ) :
    WittSpace Vₐ F (r + d) ≃ₗ[F] WittSpace Vₐ F r × (Fin d → F) × (Fin d → F) where
  toFun p :=
    ((p.1, fun k ↦ k.elim (fun i ↦ p.2 (Sum.inl (Fin.castAdd d i)))
        (fun i ↦ p.2 (Sum.inr (Fin.castAdd d i)))),
      (fun j ↦ p.2 (Sum.inl (Fin.natAdd r j))),
      (fun j ↦ p.2 (Sum.inr (Fin.natAdd r j))))
  invFun q :=
    (q.1.1, fun k ↦ k.elim
      (fun i ↦ (finSumFinEquiv (m := r) (n := d)).symm i |>.elim
        (fun i₁ ↦ q.1.2 (Sum.inl i₁)) (fun i₂ ↦ q.2.1 i₂))
      (fun i ↦ (finSumFinEquiv (m := r) (n := d)).symm i |>.elim
        (fun i₁ ↦ q.1.2 (Sum.inr i₁)) (fun i₂ ↦ q.2.2 i₂)))
  map_add' _ _ := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rename_i k; cases k <;> rfl
  map_smul' _ _ := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
    rename_i k; cases k <;> rfl
  left_inv p := by
    dsimp only
    apply Prod.ext
    · rfl
    · funext k
      rcases k with i | i
      · change ((finSumFinEquiv (m := r) (n := d)).symm i).elim
          (fun i₁ ↦ p.2 (Sum.inl (Fin.castAdd d i₁)))
          (fun i₂ ↦ p.2 (Sum.inl (Fin.natAdd r i₂))) = p.2 (Sum.inl i)
        cases h : (finSumFinEquiv (m := r) (n := d)).symm i with
        | inl i₁ =>
          have hi : Fin.castAdd d i₁ = i := by
            simpa [finSumFinEquiv_apply_left] using
              (congrArg (finSumFinEquiv (m := r) (n := d)) h).symm
          simp [hi]
        | inr i₂ =>
          have hi : Fin.natAdd r i₂ = i := by
            simpa [finSumFinEquiv_apply_right] using
              (congrArg (finSumFinEquiv (m := r) (n := d)) h).symm
          simp [hi]
      · change ((finSumFinEquiv (m := r) (n := d)).symm i).elim
          (fun i₁ ↦ p.2 (Sum.inr (Fin.castAdd d i₁)))
          (fun i₂ ↦ p.2 (Sum.inr (Fin.natAdd r i₂))) = p.2 (Sum.inr i)
        cases h : (finSumFinEquiv (m := r) (n := d)).symm i with
        | inl i₁ =>
          have hi : Fin.castAdd d i₁ = i := by
            simpa [finSumFinEquiv_apply_left] using
              (congrArg (finSumFinEquiv (m := r) (n := d)) h).symm
          simp [hi]
        | inr i₂ =>
          have hi : Fin.natAdd r i₂ = i := by
            simpa [finSumFinEquiv_apply_right] using
              (congrArg (finSumFinEquiv (m := r) (n := d)) h).symm
          simp [hi]
  right_inv q := by
    rcases q with ⟨⟨x, vr⟩, vp, vm⟩
    dsimp only
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext k
        rcases k with i | i
        · change ((finSumFinEquiv (m := r) (n := d)).symm (finSumFinEquiv (Sum.inl i))).elim
            (fun i₁ ↦ vr (Sum.inl i₁)) (fun i₂ ↦ vp i₂) = vr (Sum.inl i)
          simp
        · change ((finSumFinEquiv (m := r) (n := d)).symm (finSumFinEquiv (Sum.inl i))).elim
            (fun i₁ ↦ vr (Sum.inr i₁)) (fun i₂ ↦ vm i₂) = vr (Sum.inr i)
          simp
    · apply Prod.ext
      · funext j
        change ((finSumFinEquiv (m := r) (n := d)).symm (finSumFinEquiv (Sum.inr j))).elim
          (fun i₁ ↦ vr (Sum.inl i₁)) (fun i₂ ↦ vp i₂) = vp j
        simp
      · funext j
        change ((finSumFinEquiv (m := r) (n := d)).symm (finSumFinEquiv (Sum.inr j))).elim
          (fun i₁ ↦ vr (Sum.inr i₁)) (fun i₂ ↦ vm i₂) = vm j
        simp

/-- First component of `wittSplitEquiv` on the kernel `Vₐ`. -/
@[simp]
theorem wittSplitEquiv_apply_fst_fst {Vₐ : Type v} {F : Type u} [CommRing F]
    [AddCommGroup Vₐ] [Module F Vₐ] (r d : ℕ) (p : WittSpace Vₐ F (r + d)) :
    (wittSplitEquiv Vₐ F r d p).1.1 = p.1 := by rfl

/-- Positive `Fin d` component of `wittSplitEquiv`. -/
@[simp]
theorem wittSplitEquiv_apply_snd_fst {Vₐ : Type v} {F : Type u} [CommRing F]
    [AddCommGroup Vₐ] [Module F Vₐ] (r d : ℕ) (p : WittSpace Vₐ F (r + d)) (j : Fin d) :
    (wittSplitEquiv Vₐ F r d p).2.1 j = p.2 (Sum.inl (Fin.natAdd r j)) := by rfl

/-- Negative `Fin d` component of `wittSplitEquiv`. -/
@[simp]
theorem wittSplitEquiv_apply_snd_snd {Vₐ : Type v} {F : Type u} [CommRing F]
    [AddCommGroup Vₐ] [Module F Vₐ] (r d : ℕ) (p : WittSpace Vₐ F (r + d)) (j : Fin d) :
    (wittSplitEquiv Vₐ F r d p).2.2 j = p.2 (Sum.inr (Fin.natAdd r j)) := by rfl

@[simp]
theorem wittSplitEquiv_apply_fst_snd_inl {Vₐ : Type v} {F : Type u} [CommRing F]
    [AddCommGroup Vₐ] [Module F Vₐ] (r d : ℕ) (p : WittSpace Vₐ F (r + d)) (i : Fin r) :
    (wittSplitEquiv Vₐ F r d p).1.2 (Sum.inl i) = p.2 (Sum.inl (Fin.castAdd d i)) := by rfl

@[simp]
theorem wittSplitEquiv_apply_fst_snd_inr {Vₐ : Type v} {F : Type u} [CommRing F]
    [AddCommGroup Vₐ] [Module F Vₐ] (r d : ℕ) (p : WittSpace Vₐ F (r + d)) (i : Fin r) :
    (wittSplitEquiv Vₐ F r d p).1.2 (Sum.inr i) = p.2 (Sum.inr (Fin.castAdd d i)) := by rfl

@[simp]
theorem wittSplitEquiv_symm_apply_fst {Vₐ : Type v} {F : Type u} [CommRing F] [AddCommGroup Vₐ]
    [Module F Vₐ] (r d : ℕ) (q : WittSpace Vₐ F r × (Fin d → F) × (Fin d → F)) :
    ((wittSplitEquiv Vₐ F r d).symm q).1 = q.1.1 := by rfl

@[simp]
theorem wittSplitEquiv_symm_apply_snd_inl_castAdd {Vₐ : Type v} {F : Type u} [CommRing F]
    [AddCommGroup Vₐ] [Module F Vₐ] (r d : ℕ)
    (q : WittSpace Vₐ F r × (Fin d → F) × (Fin d → F)) (i : Fin r) :
    ((wittSplitEquiv Vₐ F r d).symm q).2 (Sum.inl (Fin.castAdd d i)) = q.1.2 (Sum.inl i) := by
  change ((finSumFinEquiv (m := r) (n := d)).symm (finSumFinEquiv (Sum.inl i))).elim _ _ = _
  simp

@[simp]
theorem wittSplitEquiv_symm_apply_snd_inl_natAdd {Vₐ : Type v} {F : Type u} [CommRing F]
    [AddCommGroup Vₐ] [Module F Vₐ] (r d : ℕ)
    (q : WittSpace Vₐ F r × (Fin d → F) × (Fin d → F)) (j : Fin d) :
    ((wittSplitEquiv Vₐ F r d).symm q).2 (Sum.inl (Fin.natAdd r j)) = q.2.1 j := by
  change ((finSumFinEquiv (m := r) (n := d)).symm (finSumFinEquiv (Sum.inr j))).elim _ _ = _
  simp

@[simp]
theorem wittSplitEquiv_symm_apply_snd_inr_castAdd {Vₐ : Type v} {F : Type u} [CommRing F]
    [AddCommGroup Vₐ] [Module F Vₐ] (r d : ℕ)
    (q : WittSpace Vₐ F r × (Fin d → F) × (Fin d → F)) (i : Fin r) :
    ((wittSplitEquiv Vₐ F r d).symm q).2 (Sum.inr (Fin.castAdd d i)) = q.1.2 (Sum.inr i) := by
  change ((finSumFinEquiv (m := r) (n := d)).symm (finSumFinEquiv (Sum.inl i))).elim _ _ = _
  simp

@[simp]
theorem wittSplitEquiv_symm_apply_snd_inr_natAdd {Vₐ : Type v} {F : Type u} [CommRing F]
    [AddCommGroup Vₐ] [Module F Vₐ] (r d : ℕ)
    (q : WittSpace Vₐ F r × (Fin d → F) × (Fin d → F)) (j : Fin d) :
    ((wittSplitEquiv Vₐ F r d).symm q).2 (Sum.inr (Fin.natAdd r j)) = q.2.2 j := by
  change ((finSumFinEquiv (m := r) (n := d)).symm (finSumFinEquiv (Sum.inr j))).elim _ _ = _
  simp

/-- Splitting formula for `wittQuadraticForm Qₐ (r + d)` under `wittSplitEquiv`. -/
theorem wittQuadraticForm_eq_split {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (Qₐ : QuadraticForm F Vₐ) (r d : ℕ) (p : WittSpace Vₐ F (r + d)) :
    wittQuadraticForm Qₐ (r + d) p =
      wittQuadraticForm Qₐ r (wittSplitEquiv Vₐ F r d p).1 +
        (wittSplitEquiv Vₐ F r d p).2.1 ⬝ᵥ (wittSplitEquiv Vₐ F r d p).2.2 := by
  rcases p with ⟨x, v⟩
  simp only [wittQuadraticForm_apply, wittSplitEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, dotProduct, add_assoc]
  congr 1
  rw [Fin.sum_univ_add]
  rfl

private def glDualLinEquiv {F : Type u} [CommRing F] {d : ℕ} (A : GL (Fin d) F) :
    (Fin d → F) ≃ₗ[F] (Fin d → F) :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin A.invᵀ) (Matrix.mulVecLin A.valᵀ)
    (by
      ext v i
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        LinearMap.id_apply, ← Matrix.transpose_mul, A.val_inv, Matrix.transpose_one,
        Matrix.one_mulVec])
    (by
      ext v i
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        LinearMap.id_apply, ← Matrix.transpose_mul, A.inv_val, Matrix.transpose_one,
        Matrix.one_mulVec])

private theorem glDualLinEquiv_apply {F : Type u} [CommRing F] {d : ℕ}
    (A : GL (Fin d) F) (v : Fin d → F) :
    glDualLinEquiv A v = A.invᵀ *ᵥ v := rfl

private theorem toLin_toLinearEquiv_apply {F : Type u} [CommRing F] {d : ℕ}
    (A : GL (Fin d) F) (v : Fin d → F) :
    (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv v = A.val *ᵥ v := rfl

private theorem dotProduct_gl_dual {F : Type u} [CommRing F] {d : ℕ}
    (A : GL (Fin d) F) (u v : Fin d → F) :
    (A.val *ᵥ u) ⬝ᵥ (A.invᵀ *ᵥ v) = u ⬝ᵥ v := by
  rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.transpose_mul, A.inv_val, Matrix.transpose_one, Matrix.vecMul_one]

private def orthogonalLeviLinEquiv {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (Qₐ : QuadraticForm F Vₐ) (r d : ℕ)
    (g : TauCeti.QuadraticMap.orthogonalGroup (wittQuadraticForm Qₐ r)) (A : GL (Fin d) F) :
    WittSpace Vₐ F (r + d) ≃ₗ[F] WittSpace Vₐ F (r + d) :=
  (wittSplitEquiv Vₐ F r d).trans
    ((LinearEquiv.prodCongr (g : WittSpace Vₐ F r ≃ₗ[F] WittSpace Vₐ F r)
      (LinearEquiv.prodCongr (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv
        (glDualLinEquiv A))).trans
      (wittSplitEquiv Vₐ F r d).symm)

private theorem wittSplitEquiv_orthogonalLeviLinEquiv {F : Type u} [CommRing F] {Vₐ : Type v}
    [AddCommGroup Vₐ] [Module F Vₐ] (Qₐ : QuadraticForm F Vₐ) (r d : ℕ)
    (g : TauCeti.QuadraticMap.orthogonalGroup (wittQuadraticForm Qₐ r)) (A : GL (Fin d) F)
    (p : WittSpace Vₐ F (r + d)) :
    wittSplitEquiv Vₐ F r d (orthogonalLeviLinEquiv Qₐ r d g A p) =
      ((g : WittSpace Vₐ F r ≃ₗ[F] WittSpace Vₐ F r) (wittSplitEquiv Vₐ F r d p).1,
        A.val *ᵥ (wittSplitEquiv Vₐ F r d p).2.1,
        A.invᵀ *ᵥ (wittSplitEquiv Vₐ F r d p).2.2) := by
  simp only [orthogonalLeviLinEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.prodCongr_apply, toLin_toLinearEquiv_apply, glDualLinEquiv_apply]

private theorem orthogonalLeviLinEquiv_mem {F : Type u} [CommRing F] {Vₐ : Type v}
    [AddCommGroup Vₐ] [Module F Vₐ] (Qₐ : QuadraticForm F Vₐ) (r d : ℕ)
    (g : TauCeti.QuadraticMap.orthogonalGroup (wittQuadraticForm Qₐ r)) (A : GL (Fin d) F) :
    orthogonalLeviLinEquiv Qₐ r d g A ∈
      TauCeti.QuadraticMap.orthogonalGroup (wittQuadraticForm Qₐ (r + d)) := by
  rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
  intro p
  rw [wittQuadraticForm_eq_split, wittQuadraticForm_eq_split,
    wittSplitEquiv_orthogonalLeviLinEquiv]
  have hg := TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup g.2 (wittSplitEquiv Vₐ F r d p).1
  rw [hg, dotProduct_gl_dual]

/-- The orthogonal Witt Levi embedding `O(V_r) × GL_d(F) →* O(V_{r+d})` acting as `g` on `V_r`,
`A` on the isotropic `d`-plane `V_d^+`, and `(A⁻¹)ᵀ` on its dual isotropic `d`-plane `V_d^-`. -/
def orthogonalLeviEmbed {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ] [Module F Vₐ]
    (Qₐ : QuadraticForm F Vₐ) (r d : ℕ) :
    TauCeti.QuadraticMap.orthogonalGroup (wittQuadraticForm Qₐ r) × GL (Fin d) F →*
      TauCeti.QuadraticMap.orthogonalGroup (wittQuadraticForm Qₐ (r + d)) where
  toFun p := ⟨orthogonalLeviLinEquiv Qₐ r d p.1 p.2, orthogonalLeviLinEquiv_mem Qₐ r d p.1 p.2⟩
  map_one' := by
    apply Subtype.ext; apply LinearEquiv.ext; intro p
    apply (wittSplitEquiv Vₐ F r d).injective
    change wittSplitEquiv Vₐ F r d (orthogonalLeviLinEquiv Qₐ r d 1 1 p) = _
    rw [wittSplitEquiv_orthogonalLeviLinEquiv]
    simp
  map_mul' p q := by
    apply Subtype.ext; apply LinearEquiv.ext; intro x
    apply (wittSplitEquiv Vₐ F r d).injective
    change wittSplitEquiv Vₐ F r d (orthogonalLeviLinEquiv Qₐ r d (p.1 * q.1) (p.2 * q.2) x) =
      wittSplitEquiv Vₐ F r d
        (orthogonalLeviLinEquiv Qₐ r d p.1 p.2 (orthogonalLeviLinEquiv Qₐ r d q.1 q.2 x))
    rw [wittSplitEquiv_orthogonalLeviLinEquiv, wittSplitEquiv_orthogonalLeviLinEquiv,
      wittSplitEquiv_orthogonalLeviLinEquiv]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only
      rw [Matrix.mulVec_mulVec]
      rfl
    · dsimp only
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
      rfl

/-- Unfolding lemma for `orthogonalLeviEmbed` in split coordinates. -/
@[simp]
theorem wittSplitEquiv_orthogonalLeviEmbed {F : Type u} [CommRing F] {Vₐ : Type v}
    [AddCommGroup Vₐ] [Module F Vₐ] (Qₐ : QuadraticForm F Vₐ) (r d : ℕ)
    (g : TauCeti.QuadraticMap.orthogonalGroup (wittQuadraticForm Qₐ r)) (A : GL (Fin d) F)
    (p : WittSpace Vₐ F (r + d)) :
    wittSplitEquiv Vₐ F r d
        ((orthogonalLeviEmbed Qₐ r d (g, A) :
          WittSpace Vₐ F (r + d) ≃ₗ[F] WittSpace Vₐ F (r + d)) p) =
      ((g : WittSpace Vₐ F r ≃ₗ[F] WittSpace Vₐ F r) (wittSplitEquiv Vₐ F r d p).1,
        A.val *ᵥ (wittSplitEquiv Vₐ F r d p).2.1,
        A.invᵀ *ᵥ (wittSplitEquiv Vₐ F r d p).2.2) :=
  wittSplitEquiv_orthogonalLeviLinEquiv Qₐ r d g A p

/-- The orthogonal Witt Levi embedding `orthogonalLeviEmbed Qₐ r d` is injective. -/
theorem orthogonalLeviEmbed_injective {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (Qₐ : QuadraticForm F Vₐ) (r d : ℕ) :
    Function.Injective (orthogonalLeviEmbed Qₐ r d) := by
  rintro ⟨g₁, A₁⟩ ⟨g₂, A₂⟩ h
  have hlin : (orthogonalLeviEmbed Qₐ r d (g₁, A₁) :
      WittSpace Vₐ F (r + d) ≃ₗ[F] WittSpace Vₐ F (r + d)) =
      orthogonalLeviEmbed Qₐ r d (g₂, A₂) := congrArg Subtype.val h
  apply Prod.ext
  · apply Subtype.ext; apply LinearEquiv.ext; intro w
    have hw := congrArg (fun f : WittSpace Vₐ F (r + d) ≃ₗ[F] WittSpace Vₐ F (r + d) ↦
      (wittSplitEquiv Vₐ F r d (f ((wittSplitEquiv Vₐ F r d).symm (w, 0, 0)))).1) hlin
    simpa only [wittSplitEquiv_orthogonalLeviEmbed, LinearEquiv.apply_symm_apply] using hw
  · apply Matrix.GeneralLinearGroup.ext; intro i j
    have hv := congrArg (fun f : WittSpace Vₐ F (r + d) ≃ₗ[F] WittSpace Vₐ F (r + d) ↦
      (wittSplitEquiv Vₐ F r d
        (f ((wittSplitEquiv Vₐ F r d).symm (0, Pi.single j (1 : F), 0)))).2.1 i) hlin
    simp only [wittSplitEquiv_orthogonalLeviEmbed, LinearEquiv.apply_symm_apply,
      Matrix.mulVec_single_one] at hv
    exact hv

/-- The step-one orthogonal Witt embedding `O(V_n) →* O(V_{n+1})` extending by the identity on
an added hyperbolic plane. -/
def wittOrthogonalEmbed {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ] [Module F Vₐ]
    (Qₐ : QuadraticForm F Vₐ) (n : ℕ) :
    TauCeti.QuadraticMap.orthogonalGroup (wittQuadraticForm Qₐ n) →*
      TauCeti.QuadraticMap.orthogonalGroup (wittQuadraticForm Qₐ (n + 1)) :=
  (orthogonalLeviEmbed Qₐ n 1).comp
    (MonoidHom.inl (TauCeti.QuadraticMap.orthogonalGroup (wittQuadraticForm Qₐ n)) (GL (Fin 1) F))

/-- Unfolding lemma for `wittOrthogonalEmbed`. -/
theorem wittOrthogonalEmbed_def {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (Qₐ : QuadraticForm F Vₐ) (n : ℕ) :
    wittOrthogonalEmbed Qₐ n =
      (orthogonalLeviEmbed Qₐ n 1).comp
        (MonoidHom.inl
          (TauCeti.QuadraticMap.orthogonalGroup (wittQuadraticForm Qₐ n)) (GL (Fin 1) F)) := by
  rfl

/-- Action of `wittOrthogonalEmbed` on an orthogonal automorphism `g`. -/
@[simp]
theorem wittOrthogonalEmbed_apply {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (Qₐ : QuadraticForm F Vₐ) (n : ℕ)
    (g : TauCeti.QuadraticMap.orthogonalGroup (wittQuadraticForm Qₐ n)) :
    wittOrthogonalEmbed Qₐ n g = orthogonalLeviEmbed Qₐ n 1 (g, 1) := by rfl

/-- The step-one orthogonal Witt embedding `wittOrthogonalEmbed Qₐ n` is injective. -/
theorem wittOrthogonalEmbed_injective {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (Qₐ : QuadraticForm F Vₐ) (n : ℕ) :
    Function.Injective (wittOrthogonalEmbed Qₐ n) := fun _ _ h ↦
  congrArg Prod.fst (orthogonalLeviEmbed_injective Qₐ n 1 h)

/-- The orthogonal Witt group tower `O(V_0) ↪ O(V_1) ↪ O(V_2) ↪ ⋯` attached to an arbitrary
quadratic kernel `(Vₐ, Qₐ)` over a commutative ring `F` in any characteristic. -/
@[expose] def orthogonalWittTower {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (Qₐ : QuadraticForm F Vₐ) : GroupTower.{max v u} where
  group n := TauCeti.QuadraticMap.orthogonalGroup (wittQuadraticForm Qₐ n)
  instGroup _ := inferInstance
  embed n := wittOrthogonalEmbed Qₐ n
  embed_injective n := wittOrthogonalEmbed_injective Qₐ n

/-- The `n`-th group in `orthogonalWittTower Qₐ`. -/
@[simp]
theorem orthogonalWittTower_group {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (Qₐ : QuadraticForm F Vₐ) (n : ℕ) :
    (orthogonalWittTower Qₐ).group n =
      TauCeti.QuadraticMap.orthogonalGroup (wittQuadraticForm Qₐ n) := rfl

/-- The `n`-th transition homomorphism in `orthogonalWittTower Qₐ`. -/
@[simp]
theorem orthogonalWittTower_embed {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (Qₐ : QuadraticForm F Vₐ) (n : ℕ) :
    (orthogonalWittTower Qₐ).embed n = wittOrthogonalEmbed Qₐ n := rfl

/-! #### Standard anisotropic orthogonal kernels (`O_{2n}^+`, `O_{2n+1}`, `O_{2n}^-`) -/

/-- The trivial zero-dimensional kernel quadratic form on `PUnit`, yielding the split even
orthogonal tower `O_{2n}^+(F)` in every characteristic. -/
def plusKernelQuadraticForm (F : Type u) [CommRing F] : QuadraticForm F PUnit.{1} := 0

/-- Evaluation of `plusKernelQuadraticForm`. -/
@[simp]
theorem plusKernelQuadraticForm_apply (F : Type u) [CommRing F] (x : PUnit.{1}) :
    plusKernelQuadraticForm F x = 0 := by rfl

/-- The zero-dimensional kernel `plusKernelQuadraticForm F` is anisotropic. -/
theorem anisotropic_plusKernelQuadraticForm (F : Type u) [CommRing F] :
    (plusKernelQuadraticForm F).Anisotropic := fun x _ ↦ Subsingleton.elim x 0

/-- The split even orthogonal Witt tower `O_0^+(F) ↪ O_2^+(F) ↪ O_4^+(F) ↪ ⋯`. -/
@[expose] def orthogonalPlusTower (F : Type u) [CommRing F] : GroupTower.{u} :=
  orthogonalWittTower (plusKernelQuadraticForm F)

/-- The one-dimensional kernel quadratic form `Q(x) = x ^ 2` on `F`, yielding the odd
orthogonal tower `O_{2n+1}(F)` in odd characteristic. -/
def oddKernelQuadraticForm (F : Type u) [CommRing F] : QuadraticForm F F := QuadraticMap.sq

/-- Evaluation of `oddKernelQuadraticForm`. -/
@[simp]
theorem oddKernelQuadraticForm_apply (F : Type u) [CommRing F] (x : F) :
    oddKernelQuadraticForm F x = x * x := by rfl

/-- The one-dimensional kernel `oddKernelQuadraticForm F` is anisotropic over any ring with
no zero divisors. -/
theorem anisotropic_oddKernelQuadraticForm (F : Type u) [CommRing F] [NoZeroDivisors F] :
    (oddKernelQuadraticForm F).Anisotropic := fun _ hx ↦ mul_self_eq_zero.mp hx

/-- The odd orthogonal Witt tower `O_1(F) ↪ O_3(F) ↪ O_5(F) ↪ ⋯`. -/
@[expose] def orthogonalOddTower (F : Type u) [CommRing F] : GroupTower.{u} :=
  orthogonalWittTower (oddKernelQuadraticForm F)

/-- The two-dimensional odd-characteristic minus kernel quadratic form `Q(x, y) = x^2 - δ y^2`
on `F × F`. -/
def minusOddCharKernelForm (F : Type u) [CommRing F] (δ : F) : QuadraticForm F (F × F) :=
  (QuadraticMap.sq (R := F)).prod ((-δ) • (QuadraticMap.sq (R := F)))

/-- Evaluation of `minusOddCharKernelForm`. -/
@[simp]
theorem minusOddCharKernelForm_apply (F : Type u) [CommRing F] (δ : F) (x y : F) :
    minusOddCharKernelForm F δ (x, y) = x * x - δ * (y * y) := by
  simp [minusOddCharKernelForm, sub_eq_add_neg]

/-- When `δ` is a nonsquare in a field `F`, `minusOddCharKernelForm F δ` is anisotropic. -/
theorem anisotropic_minusOddCharKernelForm {F : Type u} [Field F] {δ : F} (hδ : ¬ IsSquare δ) :
    (minusOddCharKernelForm F δ).Anisotropic := by
  rintro ⟨x, y⟩ hxy
  rw [minusOddCharKernelForm_apply] at hxy
  by_cases hy : y = 0
  · subst hy; simp only [mul_zero, sub_zero, mul_self_eq_zero] at hxy; exact Prod.ext hxy rfl
  · exfalso; apply hδ; refine ⟨x / y, ?_⟩
    have hsq : x * x = δ * (y * y) := sub_eq_zero.mp hxy
    field_simp [hy]
    simpa only [sq] using hsq.symm

/-- The odd-characteristic minus even orthogonal Witt tower `O_2^-(F) ↪ O_4^-(F) ↪ ⋯`. -/
@[expose] def orthogonalMinusOddCharTower (F : Type u) [CommRing F] (δ : F) : GroupTower.{u} :=
  orthogonalWittTower (minusOddCharKernelForm F δ)

/-- The two-dimensional characteristic-two Artin--Schreier minus kernel quadratic form
`Q(x, y) = x^2 + x y + c y^2` on `F × F`. -/
def minusCharTwoKernelForm (F : Type u) [CommRing F] (c : F) : QuadraticForm F (F × F) where
  toFun p := p.1 * p.1 + p.1 * p.2 + c * (p.2 * p.2)
  toFun_smul a p := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  exists_companion' := by
    let B : (F × F) →ₗ[F] (F × F) →ₗ[F] F :=
      LinearMap.mk₂ F
        (fun p q ↦ 2 * (p.1 * q.1) + (p.1 * q.2 + p.2 * q.1) + 2 * c * (p.2 * q.2))
        (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    refine ⟨B, fun p q ↦ ?_⟩
    simp only [B, LinearMap.mk₂_apply, Prod.fst_add, Prod.snd_add]; ring

/-- Evaluation of `minusCharTwoKernelForm`. -/
@[simp]
theorem minusCharTwoKernelForm_apply (F : Type u) [CommRing F] (c : F) (x y : F) :
    minusCharTwoKernelForm F c (x, y) = x * x + x * y + c * (y * y) := by rfl

/-- When the Artin--Schreier polynomial `t^2 + t + c` has no root in a field `F`,
`minusCharTwoKernelForm F c` is anisotropic. -/
theorem anisotropic_minusCharTwoKernelForm {F : Type u} [Field F] {c : F}
    (hc : ∀ t : F, t * t + t + c ≠ 0) :
    (minusCharTwoKernelForm F c).Anisotropic := by
  rintro ⟨x, y⟩ hxy
  rw [minusCharTwoKernelForm_apply] at hxy
  by_cases hy : y = 0
  · subst hy; simp only [mul_zero, add_zero, mul_self_eq_zero] at hxy; exact Prod.ext hxy rfl
  · exfalso; apply hc (x / y)
    have hy2 : y * y ≠ 0 := mul_ne_zero hy hy
    apply (mul_left_inj' hy2).mp
    calc
      (x / y * (x / y) + x / y + c) * (y * y) = x * x + x * y + c * (y * y) := by
        field_simp [hy]
      _ = 0 := hxy
      _ = 0 * (y * y) := (zero_mul _).symm

/-- The characteristic-two minus even orthogonal Witt tower `O_2^-(F) ↪ O_4^-(F) ↪ ⋯`. -/
@[expose] def orthogonalMinusCharTwoTower (F : Type u) [CommRing F] (c : F) : GroupTower.{u} :=
  orthogonalWittTower (minusCharTwoKernelForm F c)

end Orthogonal

/-! ### 4. Unitary Witt towers and block Levi embeddings -/

section Unitary

/-- A `σ`-sesquilinear form `H` is `σ`-Hermitian if `H y x = σ (H x y)` for all `x, y`. -/
def IsHermitianForm {F : Type u} [CommRing F] {V : Type v} [AddCommGroup V] [Module F V]
    (σ : F ≃+* F) (H : V →ₗ[F] V →ₛₗ[σ.toRingHom] F) : Prop :=
  ∀ x y : V, H y x = σ (H x y)

/-- Unfolding lemma for `IsHermitianForm`. -/
theorem isHermitianForm_iff {F : Type u} [CommRing F] {V : Type v} [AddCommGroup V] [Module F V]
    (σ : F ≃+* F) (H : V →ₗ[F] V →ₛₗ[σ.toRingHom] F) :
    IsHermitianForm σ H ↔ ∀ x y : V, H y x = σ (H x y) := Iff.rfl

/-- The isometry subgroup of a `σ`-sesquilinear (in particular `σ`-Hermitian) form `H` on `V`:
the group of `F`-linear automorphisms `f : V ≃ₗ[F] V` preserving `H`. -/
def HermitianIsometryGroup {F : Type u} [CommRing F] {V : Type v} [AddCommGroup V] [Module F V]
    (σ : F ≃+* F) (H : V →ₗ[F] V →ₛₗ[σ.toRingHom] F) : Subgroup (V ≃ₗ[F] V) where
  carrier := {f | ∀ x y, H (f x) (f y) = H x y}
  one_mem' _ _ := rfl
  mul_mem' hf hg x y := (hf _ _).trans (hg x y)
  inv_mem' {f} hf x y := by
    have h := hf (f.symm x) (f.symm y)
    rwa [f.apply_symm_apply, f.apply_symm_apply, eq_comm] at h

/-- Membership criterion for `HermitianIsometryGroup`. -/
@[simp]
theorem mem_hermitianIsometryGroup_iff {F : Type u} [CommRing F] {V : Type v} [AddCommGroup V]
    [Module F V] (σ : F ≃+* F) (H : V →ₗ[F] V →ₛₗ[σ.toRingHom] F) (f : V ≃ₗ[F] V) :
    f ∈ HermitianIsometryGroup σ H ↔ ∀ x y, H (f x) (f y) = H x y := Iff.rfl

/-- The standard hyperbolic `σ`-Hermitian form on `Fin n ⊕ Fin n → F`, given by
`H(v, w) = ∑ i, (v (inl i) * σ (w (inr i)) + v (inr i) * σ (w (inl i)))`. -/
def hyperbolicHermitianForm {F : Type u} [CommRing F] (σ : F ≃+* F) (n : ℕ) :
    (Fin n ⊕ Fin n → F) →ₗ[F] (Fin n ⊕ Fin n → F) →ₛₗ[σ.toRingHom] F where
  toFun v :=
    { toFun := fun w ↦ ∑ i : Fin n,
        (v (Sum.inl i) * σ (w (Sum.inr i)) + v (Sum.inr i) * σ (w (Sum.inl i)))
      map_add' := fun _ _ ↦ by
        simp only [Pi.add_apply, map_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_add' _ _ := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, LinearMap.add_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' _ _ := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, LinearMap.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluation of `hyperbolicHermitianForm`. -/
theorem hyperbolicHermitianForm_apply {F : Type u} [CommRing F] (σ : F ≃+* F) (n : ℕ)
    (v w : Fin n ⊕ Fin n → F) :
    hyperbolicHermitianForm σ n v w =
      ∑ i : Fin n, (v (Sum.inl i) * σ (w (Sum.inr i)) + v (Sum.inr i) * σ (w (Sum.inl i))) := by
  rfl

/-- `hyperbolicHermitianForm σ n` is `σ`-Hermitian whenever `σ` is an involution. -/
theorem isHermitianForm_hyperbolicHermitianForm {F : Type u} [CommRing F] (σ : F ≃+* F)
    (hσ : Function.Involutive σ) (n : ℕ) :
    IsHermitianForm σ (hyperbolicHermitianForm σ n) := by
  intro v w
  simp only [hyperbolicHermitianForm_apply, map_sum, map_add, map_mul, hσ _]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The orthogonal sum `σ`-sesquilinear form `hₐ ⊥ H_n` on `WittSpace Vₐ F n`. -/
def wittHermitianForm {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ] [Module F Vₐ]
    (σ : F ≃+* F) (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) (n : ℕ) :
    WittSpace Vₐ F n →ₗ[F] WittSpace Vₐ F n →ₛₗ[σ.toRingHom] F where
  toFun p :=
    { toFun := fun q ↦ hₐ p.1 q.1 + hyperbolicHermitianForm σ n p.2 q.2
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun a q ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd]
        rw [(hₐ p.1).map_smulₛₗ, (hyperbolicHermitianForm σ n p.2).map_smulₛₗ]
        simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, smul_eq_mul]; ring }
  map_add' _ _ := by
    ext q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, map_add,
      LinearMap.add_apply]; ring
  map_smul' _ _ := by
    ext q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd, map_smul,
      RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Evaluation of `wittHermitianForm`. -/
theorem wittHermitianForm_apply {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (σ : F ≃+* F) (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) (n : ℕ)
    (p q : WittSpace Vₐ F n) :
    wittHermitianForm σ hₐ n p q = hₐ p.1 q.1 + hyperbolicHermitianForm σ n p.2 q.2 := by rfl

/-- `wittHermitianForm σ hₐ n` is `σ`-Hermitian whenever `σ` is an involution and `hₐ` is
`σ`-Hermitian. -/
theorem isHermitianForm_wittHermitianForm {F : Type u} [CommRing F] {Vₐ : Type v}
    [AddCommGroup Vₐ] [Module F Vₐ] (σ : F ≃+* F) (hσ : Function.Involutive σ)
    (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) (hhₐ : IsHermitianForm σ hₐ) (n : ℕ) :
    IsHermitianForm σ (wittHermitianForm σ hₐ n) := by
  intro p q
  rw [wittHermitianForm_apply, wittHermitianForm_apply, map_add, hhₐ,
    isHermitianForm_hyperbolicHermitianForm σ hσ n]

/-- Splitting formula for `wittHermitianForm σ hₐ (r + d)` under `wittSplitEquiv`. -/
theorem wittHermitianForm_eq_split {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (σ : F ≃+* F) (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) (r d : ℕ)
    (p q : WittSpace Vₐ F (r + d)) :
    wittHermitianForm σ hₐ (r + d) p q =
      wittHermitianForm σ hₐ r (wittSplitEquiv Vₐ F r d p).1 (wittSplitEquiv Vₐ F r d q).1 +
        ((wittSplitEquiv Vₐ F r d p).2.1 ⬝ᵥ (fun j ↦ σ ((wittSplitEquiv Vₐ F r d q).2.2 j)) +
          (wittSplitEquiv Vₐ F r d p).2.2 ⬝ᵥ (fun j ↦ σ ((wittSplitEquiv Vₐ F r d q).2.1 j))) := by
  rcases p with ⟨x, v⟩
  rcases q with ⟨y, w⟩
  simp only [wittHermitianForm_apply, hyperbolicHermitianForm_apply, wittSplitEquiv,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, add_assoc]
  congr 1
  rw [Fin.sum_univ_add]
  congr 1
  exact Finset.sum_add_distrib

private def glSigmaDualLinEquiv {F : Type u} [CommRing F] {d : ℕ}
    (σ : F ≃+* F) (A : GL (Fin d) F) : (Fin d → F) ≃ₗ[F] (Fin d → F) :=
  glDualLinEquiv (Matrix.GeneralLinearGroup.map σ.toRingHom A)

private theorem glSigmaDualLinEquiv_apply {F : Type u} [CommRing F] {d : ℕ}
    (σ : F ≃+* F) (A : GL (Fin d) F) (v : Fin d → F) :
    glSigmaDualLinEquiv σ A v = (Matrix.GeneralLinearGroup.map σ.toRingHom A).invᵀ *ᵥ v := rfl

private theorem glSigmaDualLinEquiv_one {F : Type u} [CommRing F] {d : ℕ}
    (σ : F ≃+* F) (v : Fin d → F) :
    glSigmaDualLinEquiv σ (1 : GL (Fin d) F) v = v := by
  rw [glSigmaDualLinEquiv_apply, map_one]
  simp

private theorem sigma_mulVec {F : Type u} [CommRing F] {d : ℕ}
    (σ : F ≃+* F) (M : Matrix (Fin d) (Fin d) F) (v : Fin d → F) :
    (fun i ↦ σ ((M *ᵥ v) i)) = M.map σ *ᵥ (fun j ↦ σ (v j)) := by
  funext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

private theorem dotProduct_gl_sigma_dual_left {F : Type u} [CommRing F] {d : ℕ}
    (σ : F ≃+* F) (hσ : Function.Involutive σ) (A : GL (Fin d) F) (u v : Fin d → F) :
    (A.val *ᵥ u) ⬝ᵥ (fun j ↦ σ (glSigmaDualLinEquiv σ A v j)) = u ⬝ᵥ (fun j ↦ σ (v j)) := by
  have hmap : ((Matrix.GeneralLinearGroup.map σ.toRingHom A).invᵀ).map σ = A.invᵀ := by
    ext i j
    have hinv : (Matrix.GeneralLinearGroup.map σ.toRingHom A).inv =
        (Matrix.GeneralLinearGroup.map σ.toRingHom A⁻¹).val := by
      change ((Matrix.GeneralLinearGroup.map σ.toRingHom A)⁻¹).val = _
      rw [map_inv]
    rw [Matrix.map_apply, Matrix.transpose_apply, hinv, Matrix.GeneralLinearGroup.map_apply]
    exact hσ _
  change (A.val *ᵥ u) ⬝ᵥ
      (fun j ↦ σ (((Matrix.GeneralLinearGroup.map σ.toRingHom A).invᵀ *ᵥ v) j)) =
    u ⬝ᵥ (fun j ↦ σ (v j))
  rw [sigma_mulVec, hmap]
  exact dotProduct_gl_dual A u (fun j ↦ σ (v j))

private theorem dotProduct_gl_sigma_dual_right {F : Type u} [CommRing F] {d : ℕ}
    (σ : F ≃+* F) (A : GL (Fin d) F) (u v : Fin d → F) :
    (glSigmaDualLinEquiv σ A u) ⬝ᵥ (fun j ↦ σ ((A.val *ᵥ v) j)) = u ⬝ᵥ (fun j ↦ σ (v j)) := by
  rw [glSigmaDualLinEquiv_apply, sigma_mulVec]
  have hmapA : A.val.map σ = (Matrix.GeneralLinearGroup.map σ.toRingHom A).val := by
    ext i j; simp [Matrix.GeneralLinearGroup.map_apply]
  rw [hmapA, ← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, (Matrix.GeneralLinearGroup.map σ.toRingHom A).inv_val, Matrix.vecMul_one]

private def unitaryLeviLinEquiv {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (σ : F ≃+* F) (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) (r d : ℕ)
    (g : HermitianIsometryGroup σ (wittHermitianForm σ hₐ r)) (A : GL (Fin d) F) :
    WittSpace Vₐ F (r + d) ≃ₗ[F] WittSpace Vₐ F (r + d) :=
  (wittSplitEquiv Vₐ F r d).trans
    ((LinearEquiv.prodCongr (g : WittSpace Vₐ F r ≃ₗ[F] WittSpace Vₐ F r)
      (LinearEquiv.prodCongr (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv
        (glSigmaDualLinEquiv σ A))).trans
      (wittSplitEquiv Vₐ F r d).symm)

private theorem wittSplitEquiv_unitaryLeviLinEquiv {F : Type u} [CommRing F] {Vₐ : Type v}
    [AddCommGroup Vₐ] [Module F Vₐ] (σ : F ≃+* F) (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) (r d : ℕ)
    (g : HermitianIsometryGroup σ (wittHermitianForm σ hₐ r)) (A : GL (Fin d) F)
    (p : WittSpace Vₐ F (r + d)) :
    wittSplitEquiv Vₐ F r d (unitaryLeviLinEquiv σ hₐ r d g A p) =
      ((g : WittSpace Vₐ F r ≃ₗ[F] WittSpace Vₐ F r) (wittSplitEquiv Vₐ F r d p).1,
        A.val *ᵥ (wittSplitEquiv Vₐ F r d p).2.1,
        glSigmaDualLinEquiv σ A (wittSplitEquiv Vₐ F r d p).2.2) := by
  simp only [unitaryLeviLinEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.prodCongr_apply, toLin_toLinearEquiv_apply]

private theorem unitaryLeviLinEquiv_mem {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (σ : F ≃+* F) (hσ : Function.Involutive σ)
    (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) (r d : ℕ)
    (g : HermitianIsometryGroup σ (wittHermitianForm σ hₐ r)) (A : GL (Fin d) F) :
    unitaryLeviLinEquiv σ hₐ r d g A ∈
      HermitianIsometryGroup σ (wittHermitianForm σ hₐ (r + d)) := by
  rw [mem_hermitianIsometryGroup_iff]
  intro p q
  rw [wittHermitianForm_eq_split, wittHermitianForm_eq_split,
    wittSplitEquiv_unitaryLeviLinEquiv, wittSplitEquiv_unitaryLeviLinEquiv,
    g.2, dotProduct_gl_sigma_dual_left σ hσ A, dotProduct_gl_sigma_dual_right σ A]

/-- The unitary Witt Levi embedding `GU(V_r) × GL_d(F) →* GU(V_{r+d})` for an involutive ring
automorphism `σ : F ≃+* F`, acting as `g` on `V_r`, `A` on `V_d^+`, and `(σ(A⁻¹))ᵀ` on `V_d^-`. -/
def unitaryLeviEmbed {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ] [Module F Vₐ]
    (σ : F ≃+* F) (hσ : Function.Involutive σ) (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) (r d : ℕ) :
    HermitianIsometryGroup σ (wittHermitianForm σ hₐ r) × GL (Fin d) F →*
      HermitianIsometryGroup σ (wittHermitianForm σ hₐ (r + d)) where
  toFun p := ⟨unitaryLeviLinEquiv σ hₐ r d p.1 p.2, unitaryLeviLinEquiv_mem σ hσ hₐ r d p.1 p.2⟩
  map_one' := by
    apply Subtype.ext; apply LinearEquiv.ext; intro p
    apply (wittSplitEquiv Vₐ F r d).injective
    change wittSplitEquiv Vₐ F r d (unitaryLeviLinEquiv σ hₐ r d 1 1 p) = _
    rw [wittSplitEquiv_unitaryLeviLinEquiv, glSigmaDualLinEquiv_one]
    simp
  map_mul' p q := by
    apply Subtype.ext; apply LinearEquiv.ext; intro x
    apply (wittSplitEquiv Vₐ F r d).injective
    change wittSplitEquiv Vₐ F r d (unitaryLeviLinEquiv σ hₐ r d (p.1 * q.1) (p.2 * q.2) x) =
      wittSplitEquiv Vₐ F r d
        (unitaryLeviLinEquiv σ hₐ r d p.1 p.2 (unitaryLeviLinEquiv σ hₐ r d q.1 q.2 x))
    rw [wittSplitEquiv_unitaryLeviLinEquiv, wittSplitEquiv_unitaryLeviLinEquiv,
      wittSplitEquiv_unitaryLeviLinEquiv, glSigmaDualLinEquiv_apply, glSigmaDualLinEquiv_apply,
      glSigmaDualLinEquiv_apply]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only
      rw [Matrix.mulVec_mulVec]
      rfl
    · dsimp only
      rw [Matrix.mulVec_mulVec, map_mul, ← Matrix.transpose_mul]
      rfl

/-- Unfolding lemma for `unitaryLeviEmbed` in split coordinates. -/
@[simp]
theorem wittSplitEquiv_unitaryLeviEmbed {F : Type u} [CommRing F] {Vₐ : Type v}
    [AddCommGroup Vₐ] [Module F Vₐ] (σ : F ≃+* F) (hσ : Function.Involutive σ)
    (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) (r d : ℕ)
    (g : HermitianIsometryGroup σ (wittHermitianForm σ hₐ r)) (A : GL (Fin d) F)
    (p : WittSpace Vₐ F (r + d)) :
    wittSplitEquiv Vₐ F r d
        ((unitaryLeviEmbed σ hσ hₐ r d (g, A) :
          WittSpace Vₐ F (r + d) ≃ₗ[F] WittSpace Vₐ F (r + d)) p) =
      ((g : WittSpace Vₐ F r ≃ₗ[F] WittSpace Vₐ F r) (wittSplitEquiv Vₐ F r d p).1,
        A.val *ᵥ (wittSplitEquiv Vₐ F r d p).2.1,
        (Matrix.GeneralLinearGroup.map σ.toRingHom A).invᵀ *ᵥ
          (wittSplitEquiv Vₐ F r d p).2.2) :=
  wittSplitEquiv_unitaryLeviLinEquiv σ hₐ r d g A p

/-- The unitary Witt Levi embedding `unitaryLeviEmbed σ hσ hₐ r d` is injective. -/
theorem unitaryLeviEmbed_injective {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (σ : F ≃+* F) (hσ : Function.Involutive σ)
    (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) (r d : ℕ) :
    Function.Injective (unitaryLeviEmbed σ hσ hₐ r d) := by
  rintro ⟨g₁, A₁⟩ ⟨g₂, A₂⟩ h
  have hlin : (unitaryLeviEmbed σ hσ hₐ r d (g₁, A₁) :
      WittSpace Vₐ F (r + d) ≃ₗ[F] WittSpace Vₐ F (r + d)) =
      unitaryLeviEmbed σ hσ hₐ r d (g₂, A₂) := congrArg Subtype.val h
  apply Prod.ext
  · apply Subtype.ext; apply LinearEquiv.ext; intro w
    have hw := congrArg (fun f : WittSpace Vₐ F (r + d) ≃ₗ[F] WittSpace Vₐ F (r + d) ↦
      (wittSplitEquiv Vₐ F r d (f ((wittSplitEquiv Vₐ F r d).symm (w, 0, 0)))).1) hlin
    simpa only [wittSplitEquiv_unitaryLeviEmbed, LinearEquiv.apply_symm_apply] using hw
  · apply Matrix.GeneralLinearGroup.ext; intro i j
    have hv := congrArg (fun f : WittSpace Vₐ F (r + d) ≃ₗ[F] WittSpace Vₐ F (r + d) ↦
      (wittSplitEquiv Vₐ F r d
        (f ((wittSplitEquiv Vₐ F r d).symm (0, Pi.single j (1 : F), 0)))).2.1 i) hlin
    simp only [wittSplitEquiv_unitaryLeviEmbed, LinearEquiv.apply_symm_apply,
      Matrix.mulVec_single_one] at hv
    exact hv

/-- The step-one unitary Witt embedding `GU(V_n) →* GU(V_{n+1})` extending by the identity on
an added hyperbolic plane. -/
def unitaryWittEmbed {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ] [Module F Vₐ]
    (σ : F ≃+* F) (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) (n : ℕ) :
    HermitianIsometryGroup σ (wittHermitianForm σ hₐ n) →*
      HermitianIsometryGroup σ (wittHermitianForm σ hₐ (n + 1)) where
  toFun g :=
    ⟨unitaryLeviLinEquiv σ hₐ n 1 g 1, by
      rw [mem_hermitianIsometryGroup_iff]; intro p q
      rw [wittHermitianForm_eq_split, wittHermitianForm_eq_split,
        wittSplitEquiv_unitaryLeviLinEquiv, wittSplitEquiv_unitaryLeviLinEquiv,
        glSigmaDualLinEquiv_one, glSigmaDualLinEquiv_one, g.2]
      simp⟩
  map_one' := by
    apply Subtype.ext; apply LinearEquiv.ext; intro p
    apply (wittSplitEquiv Vₐ F n 1).injective
    change wittSplitEquiv Vₐ F n 1 (unitaryLeviLinEquiv σ hₐ n 1 1 1 p) = _
    rw [wittSplitEquiv_unitaryLeviLinEquiv, glSigmaDualLinEquiv_one]; simp
  map_mul' g₁ g₂ := by
    apply Subtype.ext; apply LinearEquiv.ext; intro p
    apply (wittSplitEquiv Vₐ F n 1).injective
    change wittSplitEquiv Vₐ F n 1 (unitaryLeviLinEquiv σ hₐ n 1 (g₁ * g₂) 1 p) =
      wittSplitEquiv Vₐ F n 1
        (unitaryLeviLinEquiv σ hₐ n 1 g₁ 1 (unitaryLeviLinEquiv σ hₐ n 1 g₂ 1 p))
    rw [wittSplitEquiv_unitaryLeviLinEquiv, wittSplitEquiv_unitaryLeviLinEquiv,
      wittSplitEquiv_unitaryLeviLinEquiv, glSigmaDualLinEquiv_one, glSigmaDualLinEquiv_one]
    simp

/-- Unfolding lemma for `unitaryWittEmbed` in split coordinates. -/
@[simp]
theorem wittSplitEquiv_unitaryWittEmbed {F : Type u} [CommRing F] {Vₐ : Type v}
    [AddCommGroup Vₐ] [Module F Vₐ] (σ : F ≃+* F) (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F)
    (n : ℕ) (g : HermitianIsometryGroup σ (wittHermitianForm σ hₐ n))
    (p : WittSpace Vₐ F (n + 1)) :
    wittSplitEquiv Vₐ F n 1
        ((unitaryWittEmbed σ hₐ n g :
          WittSpace Vₐ F (n + 1) ≃ₗ[F] WittSpace Vₐ F (n + 1)) p) =
      ((g : WittSpace Vₐ F n ≃ₗ[F] WittSpace Vₐ F n) (wittSplitEquiv Vₐ F n 1 p).1,
        (wittSplitEquiv Vₐ F n 1 p).2.1, (wittSplitEquiv Vₐ F n 1 p).2.2) := by
  change wittSplitEquiv Vₐ F n 1 (unitaryLeviLinEquiv σ hₐ n 1 g 1 p) = _
  rw [wittSplitEquiv_unitaryLeviLinEquiv, glSigmaDualLinEquiv_one]; simp

/-- Compatibility between `unitaryWittEmbed` and `unitaryLeviEmbed` at `d = 1, A = 1`. -/
theorem unitaryWittEmbed_eq_unitaryLeviEmbed {F : Type u} [CommRing F] {Vₐ : Type v}
    [AddCommGroup Vₐ] [Module F Vₐ] (σ : F ≃+* F) (hσ : Function.Involutive σ)
    (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) (n : ℕ)
    (g : HermitianIsometryGroup σ (wittHermitianForm σ hₐ n)) :
    unitaryWittEmbed σ hₐ n g = unitaryLeviEmbed σ hσ hₐ n 1 (g, 1) := by rfl

/-- The step-one unitary Witt embedding `unitaryWittEmbed σ hₐ n` is injective. -/
theorem unitaryWittEmbed_injective {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (σ : F ≃+* F) (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) (n : ℕ) :
    Function.Injective (unitaryWittEmbed σ hₐ n) := by
  intro g₁ g₂ h
  have hlin : (unitaryWittEmbed σ hₐ n g₁ :
      WittSpace Vₐ F (n + 1) ≃ₗ[F] WittSpace Vₐ F (n + 1)) =
      unitaryWittEmbed σ hₐ n g₂ := congrArg Subtype.val h
  apply Subtype.ext; apply LinearEquiv.ext; intro w
  have hw := congrArg (fun f : WittSpace Vₐ F (n + 1) ≃ₗ[F] WittSpace Vₐ F (n + 1) ↦
    (wittSplitEquiv Vₐ F n 1 (f ((wittSplitEquiv Vₐ F n 1).symm (w, 0, 0)))).1) hlin
  simpa only [wittSplitEquiv_unitaryWittEmbed, LinearEquiv.apply_symm_apply] using hw

/-- The unitary Witt group tower `GU(V_0) ↪ GU(V_1) ↪ GU(V_2) ↪ ⋯` attached to an involutive
automorphism `σ : F ≃+* F` and kernel sesquilinear form `(Vₐ, hₐ)`. -/
@[expose] def unitaryWittTower {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (σ : F ≃+* F) (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) :
    GroupTower.{max v u} where
  group n := HermitianIsometryGroup σ (wittHermitianForm σ hₐ n)
  instGroup _ := inferInstance
  embed n := unitaryWittEmbed σ hₐ n
  embed_injective n := unitaryWittEmbed_injective σ hₐ n

/-- The `n`-th group in `unitaryWittTower σ hₐ`. -/
@[simp]
theorem unitaryWittTower_group {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (σ : F ≃+* F) (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) (n : ℕ) :
    (unitaryWittTower σ hₐ).group n =
      HermitianIsometryGroup σ (wittHermitianForm σ hₐ n) := rfl

/-- The `n`-th transition homomorphism in `unitaryWittTower σ hₐ`. -/
@[simp]
theorem unitaryWittTower_embed {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ]
    [Module F Vₐ] (σ : F ≃+* F) (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) (n : ℕ) :
    (unitaryWittTower σ hₐ).embed n = unitaryWittEmbed σ hₐ n := rfl

end Unitary

/-! ### 5. Tower representation categories and non-vacuity witnesses -/

section TowerRepresentations

/-- The finite-dimensional tower representation category of the general linear tower `GL_•(F)`. -/
abbrev glTowerFDRepCat (R : Type w) [CommRing R] (F : Type u) [CommRing F] :=
  TowerFDRepCat R (glGroupTower F)

/-- The finite-dimensional tower representation category of the symplectic Witt tower
`Sp_{2•}(F)`. -/
abbrev spTowerFDRepCat (R : Type w) [CommRing R] (F : Type u) [CommRing F] :=
  TowerFDRepCat R (spGroupTower F)

/-- The finite-dimensional tower representation category of an orthogonal Witt tower. -/
abbrev orthogonalWittTowerFDRepCat (R : Type w) [CommRing R] {F : Type u} [CommRing F]
    {Vₐ : Type v} [AddCommGroup Vₐ] [Module F Vₐ] (Qₐ : QuadraticForm F Vₐ) :=
  TowerFDRepCat R (orthogonalWittTower Qₐ)

/-- The finite-dimensional tower representation category of a unitary Witt tower. -/
abbrev unitaryWittTowerFDRepCat (R : Type w) [CommRing R] {F : Type u} [CommRing F]
    {Vₐ : Type v} [AddCommGroup Vₐ] [Module F Vₐ]
    (σ : F ≃+* F) (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) :=
  TowerFDRepCat R (unitaryWittTower σ hₐ)

/-- Non-vacuity of the general linear tower representation category in every degree. -/
theorem not_isZero_trivialGLObj (R : Type w) [CommRing R] [IsNoetherianRing R] [Nontrivial R]
    (F : Type u) [CommRing F] (n : ℕ) :
    ¬ Limits.IsZero (trivialTowerObj R (glGroupTower F) n) :=
  not_isZero_trivialTowerObj R (glGroupTower F) n

/-- Non-vacuity of the symplectic Witt tower representation category in every degree. -/
theorem not_isZero_trivialSpObj (R : Type w) [CommRing R] [IsNoetherianRing R] [Nontrivial R]
    (F : Type u) [CommRing F] (n : ℕ) :
    ¬ Limits.IsZero (trivialTowerObj R (spGroupTower F) n) :=
  not_isZero_trivialTowerObj R (spGroupTower F) n

/-- Non-vacuity of any orthogonal Witt tower representation category in every degree. -/
theorem not_isZero_trivialOrthogonalWittObj (R : Type w) [CommRing R] [IsNoetherianRing R]
    [Nontrivial R] {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ] [Module F Vₐ]
    (Qₐ : QuadraticForm F Vₐ) (n : ℕ) :
    ¬ Limits.IsZero (trivialTowerObj R (orthogonalWittTower Qₐ) n) :=
  not_isZero_trivialTowerObj R (orthogonalWittTower Qₐ) n

/-- Non-vacuity of any unitary Witt tower representation category in every degree. -/
theorem not_isZero_trivialUnitaryWittObj (R : Type w) [CommRing R] [IsNoetherianRing R]
    [Nontrivial R] {F : Type u} [CommRing F] {Vₐ : Type v} [AddCommGroup Vₐ] [Module F Vₐ]
    (σ : F ≃+* F) (hₐ : Vₐ →ₗ[F] Vₐ →ₛₗ[σ.toRingHom] F) (n : ℕ) :
    ¬ Limits.IsZero (trivialTowerObj R (unitaryWittTower σ hₐ) n) :=
  not_isZero_trivialTowerObj R (unitaryWittTower σ hₐ) n

/-- Concrete odd-characteristic witness over `ZMod 3`: `2` is a nonsquare, so the minus kernel
`x^2 - 2 y^2` is anisotropic and its tower representation category over `ℚ` is non-zero in every
degree. -/
theorem witness_zmod3_minus_anisotropic (n : ℕ) :
    (minusOddCharKernelForm (ZMod 3) 2).Anisotropic ∧
      ¬ Limits.IsZero (trivialTowerObj ℚ (orthogonalMinusOddCharTower (ZMod 3) 2) n) := by
  have h2 : ¬ IsSquare (2 : ZMod 3) := by
    rintro ⟨a, ha⟩
    exact (by decide : ∀ x : ZMod 3, (2 : ZMod 3) ≠ x * x) a ha
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨anisotropic_minusOddCharKernelForm h2,
    not_isZero_trivialOrthogonalWittObj ℚ (minusOddCharKernelForm (ZMod 3) 2) n⟩

/-- Concrete characteristic-two witness over `ZMod 2`: `t^2 + t + 1` has no root in `ZMod 2`, so
the Artin--Schreier minus kernel `x^2 + x y + y^2` is anisotropic and its tower representation
category over `ℚ` is non-zero in every degree. -/
theorem witness_zmod2_minus_anisotropic (n : ℕ) :
    (minusCharTwoKernelForm (ZMod 2) 1).Anisotropic ∧
      ¬ Limits.IsZero (trivialTowerObj ℚ (orthogonalMinusCharTwoTower (ZMod 2) 1) n) := by
  have h1 : ∀ t : ZMod 2, t * t + t + 1 ≠ 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨anisotropic_minusCharTwoKernelForm h1,
    not_isZero_trivialOrthogonalWittObj ℚ (minusCharTwoKernelForm (ZMod 2) 1) n⟩

/-- Concrete unitary Witt tower witness over `ℚ` with a zero-dimensional kernel and trivial
involution, together with `GL_n(ZMod 3)` and `Sp_{2n}(ZMod 2)` non-vacuity in every degree. -/
theorem witness_rat_unitary_nontrivial (n : ℕ) :
    ¬ Limits.IsZero
        (trivialTowerObj ℚ
          (unitaryWittTower (RingEquiv.refl ℚ)
            (0 : PUnit.{1} →ₗ[ℚ] PUnit.{1} →ₛₗ[(RingEquiv.refl ℚ).toRingHom] ℚ)) n) ∧
      ¬ Limits.IsZero (trivialTowerObj ℚ (glGroupTower (ZMod 3)) n) ∧
      ¬ Limits.IsZero (trivialTowerObj ℚ (spGroupTower (ZMod 2)) n) :=
  ⟨not_isZero_trivialUnitaryWittObj ℚ (RingEquiv.refl ℚ) 0 n,
    not_isZero_trivialGLObj ℚ (ZMod 3) n,
    not_isZero_trivialSpObj ℚ (ZMod 2) n⟩

end TowerRepresentations

end ClassicalGroups.WittTower
