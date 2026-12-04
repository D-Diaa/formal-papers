module

public import PaperLib.Analysis.VonNeumannAlgebra.BoundedProduct
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.ULift

/-!
# Hereditarily Atomic Von Neumann Algebras

This module develops concrete building blocks of von Neumann algebras (`matrixVN`, `complexVN`,
`qbitVN`, `ellInftyVN`) and the class of hereditarily atomic von Neumann algebras
(`VonNeumannAlgebra.IsHereditarilyAtomic`, `VonNeumannAlgebra.HAObject`), proving invariance
under `⋆`-algebra isomorphisms, closure under arbitrary bounded direct products
(`isHereditarilyAtomic_piProduct`, `HAObject.piProductHA`), and noncommutative versus commutative
witnesses (`HAObject.witness_commutativity_dichotomy`). All proofs use standard Lean axioms only.

## Main declarations

- `VonNeumannAlgebra.matrixVN`, `VonNeumannAlgebra.matrixVNEquiv`, `VonNeumannAlgebra.complexVN`,
  `VonNeumannAlgebra.qbitVN`, `VonNeumannAlgebra.ellInftyVN`: finite matrix algebras, qubit
  algebra, and `ℓ^∞(X)` as bundled concrete von Neumann algebras.
- `VonNeumannAlgebra.IsHereditarilyAtomic`, `VonNeumannAlgebra.isHereditarilyAtomic_piProduct`:
  hereditarily atomic von Neumann algebras and their closure under bounded direct products.
- `VonNeumannAlgebra.HAObject`, `VonNeumannAlgebra.HAObject.matrixHA`,
  `VonNeumannAlgebra.HAObject.complexHA`, `VonNeumannAlgebra.HAObject.qbitHA`,
  `VonNeumannAlgebra.HAObject.ellInftyHA`, `VonNeumannAlgebra.HAObject.piProductHA`,
  `VonNeumannAlgebra.HAObject.witness_commutativity_dichotomy`: bundled hereditarily atomic
  von Neumann algebras and concrete witnesses.
-/

public section

open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal

universe u

namespace VonNeumannAlgebra

/-! ### 1. Matrix, Scalar, Qubit, and `ℓ^∞(X)` Von Neumann Algebras -/

section ConcreteAlgebras

/-- The finite matrix von Neumann algebra `Mₙ(ℂ) ≅ B(EuclideanSpace ℂ (ULift (Fin n)))` at
universe `u`. -/
@[expose] noncomputable def matrixVN (n : ℕ) : VNObject.{u} :=
  VNObject.ofHilbert (EuclideanSpace ℂ (ULift.{u} (Fin n)))

theorem matrixVN_def (n : ℕ) :
    matrixVN.{u} n = VNObject.ofHilbert (EuclideanSpace ℂ (ULift.{u} (Fin n))) := rfl

theorem matrixVN_H (n : ℕ) : (matrixVN.{u} n).H = EuclideanSpace ℂ (ULift.{u} (Fin n)) := rfl

theorem matrixVN_alg (n : ℕ) :
    (matrixVN.{u} n).alg = (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (ULift.{u} (Fin n)))) := rfl

/-- Canonical `⋆`-algebra isomorphism between `Matrix (Fin n) (Fin n) ℂ` and
`(matrixVN n).alg`. -/
@[expose] noncomputable def matrixVNEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] (matrixVN.{u} n).alg :=
  let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
  let eMat : Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ]
      Matrix (ULift.{u} (Fin n)) (ULift.{u} (Fin n)) ℂ :=
    { toEquiv := Matrix.reindex e e
      map_mul' := fun A B ↦ by
        ext ⟨i⟩ ⟨j⟩
        simp only [Matrix.mul_apply]
        exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c A ↦ by
        ext ⟨i⟩ ⟨j⟩
        simp [Matrix.reindex_apply]
      map_star' := fun A ↦ by
        ext ⟨i⟩ ⟨j⟩
        simp [Matrix.star_apply] }
  let eTop : (EuclideanSpace ℂ (ULift.{u} (Fin n)) →L[ℂ]
      EuclideanSpace ℂ (ULift.{u} (Fin n))) ≃⋆ₐ[ℂ] (matrixVN.{u} n).alg :=
    { toFun := fun T ↦ ⟨T, mem_top⟩
      invFun := fun T ↦ T.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  (eMat.trans Matrix.toEuclideanCLM).trans eTop

@[simp]
theorem coe_matrixVNEquiv_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (matrixVNEquiv.{u} n A).1 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ULift.{u} (Fin n))
        (Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm A) := rfl

/-- The scalar von Neumann algebra `ℂ ≅ M₁(ℂ)` at universe `u`. -/
@[expose] noncomputable def complexVN : VNObject.{u} := matrixVN.{u} 1

theorem complexVN_def : complexVN.{u} = matrixVN.{u} 1 := rfl

theorem complexVN_H : complexVN.{u}.H = EuclideanSpace ℂ (ULift.{u} (Fin 1)) := rfl

theorem complexVN_alg :
    complexVN.{u}.alg = (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (ULift.{u} (Fin 1)))) := rfl

/-- Canonical `⋆`-algebra isomorphism `ℂ ≃⋆ₐ[ℂ] complexVN.alg`. -/
@[expose] noncomputable def complexVNEquiv : ℂ ≃⋆ₐ[ℂ] complexVN.{u}.alg :=
  let e1 : ℂ ≃⋆ₐ[ℂ] Matrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun c ↦ Matrix.of (fun _ _ ↦ c)
      invFun := fun A ↦ A 0 0
      left_inv := fun _ ↦ rfl
      right_inv := fun A ↦ by ext i j; fin_cases i; fin_cases j; rfl
      map_mul' := fun a b ↦ by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
      map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl
      map_star' := fun _ ↦ by ext i j; rfl }
  e1.trans (matrixVNEquiv.{u} 1)

@[simp]
theorem complexVNEquiv_symm_apply (x : complexVN.{u}.alg) :
    complexVNEquiv.{u}.symm x =
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ULift.{u} (Fin 1))).symm x.1) ⟨0⟩ ⟨0⟩ := rfl

/-- The qubit von Neumann algebra `M₂(ℂ)` at universe `u`. -/
@[expose] noncomputable def qbitVN : VNObject.{u} := matrixVN.{u} 2

theorem qbitVN_def : qbitVN.{u} = matrixVN.{u} 2 := rfl

theorem qbitVN_H : qbitVN.{u}.H = EuclideanSpace ℂ (ULift.{u} (Fin 2)) := rfl

theorem qbitVN_alg :
    qbitVN.{u}.alg = (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (ULift.{u} (Fin 2)))) := rfl

/-- The commutative von Neumann algebra `ℓ^∞(X)` acting by diagonal multiplication on
`ℓ²(X, ℂ)`, realized canonically as the bounded product of copies of `complexVN`. -/
@[expose] noncomputable def ellInftyVN (X : Type u) : VNObject.{u} :=
  piProduct (fun _ : X ↦ complexVN.{u})

theorem ellInftyVN_def (X : Type u) :
    ellInftyVN X = piProduct (fun _ : X ↦ complexVN.{u}) := rfl

theorem ellInftyVN_H (X : Type u) :
    (ellInftyVN X).H = lp (fun _ : X ↦ complexVN.{u}.H) 2 := rfl

/-- `complexVN.alg` is commutative. -/
theorem complexVN_mul_comm (x y : complexVN.{u}.alg) : x * y = y * x := by
  apply complexVNEquiv.{u}.symm.injective
  rw [map_mul, map_mul, mul_comm]

/-- `ellInftyVN X` is commutative. -/
theorem ellInftyVN_mul_comm (X : Type u) (x y : (ellInftyVN X).alg) : x * y = y * x := by
  let x' : (piProduct (fun _ : X ↦ complexVN.{u})).alg := x
  let y' : (piProduct (fun _ : X ↦ complexVN.{u})).alg := y
  change x' * y' = y' * x'
  apply piProduct.ext_proj (fun _ : X ↦ complexVN.{u})
  intro i
  rw [piProduct.proj_mul, piProduct.proj_mul]
  exact complexVN_mul_comm _ _

/-- `qbitVN` is noncommutative. -/
theorem qbitVN_not_comm : ∃ x y : qbitVN.{u}.alg, x * y ≠ y * x := by
  let e := matrixVNEquiv.{u} 2
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  refine ⟨e A, e B, fun h ↦ ?_⟩
  have hAB : A * B = B * A :=
    e.injective ((map_mul e A B).trans (h.trans (map_mul e B A).symm))
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hAB
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01

end ConcreteAlgebras

/-! ### 2. Hereditarily Atomic Von Neumann Algebras -/

section HereditarilyAtomic

/-- A concrete von Neumann algebra `M : VNObject.{u}` is **hereditarily atomic** if it is
`⋆`-algebra isomorphic to a bounded direct product `∏ i : ι, M_{dim i}(ℂ)` of finite-dimensional
full matrix algebras. -/
@[expose] def IsHereditarilyAtomic (M : VNObject.{u}) : Prop :=
  ∃ (ι : Type u) (dim : ι → ℕ),
    Nonempty (M.alg ≃⋆ₐ[ℂ] (piProduct (fun i ↦ matrixVN.{u} (dim i))).alg)

theorem isHereditarilyAtomic_def (M : VNObject.{u}) :
    IsHereditarilyAtomic M =
      ∃ (ι : Type u) (dim : ι → ℕ),
        Nonempty (M.alg ≃⋆ₐ[ℂ] (piProduct (fun i ↦ matrixVN.{u} (dim i))).alg) := rfl

theorem isHereditarilyAtomic_iff {M : VNObject.{u}} :
    IsHereditarilyAtomic M ↔
      ∃ (ι : Type u) (dim : ι → ℕ),
        Nonempty (M.alg ≃⋆ₐ[ℂ] (piProduct (fun i ↦ matrixVN.{u} (dim i))).alg) := Iff.rfl

/-- Hereditary atomicity is invariant under `⋆`-algebra isomorphism. -/
theorem IsHereditarilyAtomic.of_starAlgEquiv {M N : VNObject.{u}}
    (e : M.alg ≃⋆ₐ[ℂ] N.alg) (hN : IsHereditarilyAtomic N) : IsHereditarilyAtomic M := by
  rcases hN with ⟨ι, dim, ⟨φ⟩⟩
  exact ⟨ι, dim, ⟨e.trans φ⟩⟩

/-- Canonical `⋆`-isomorphism between a single matrix algebra `matrixVN n` and the singleton
bounded product indexed by `PUnit`. -/
@[expose] noncomputable def matrixVNStarAlgEquivPiPUnit (n : ℕ) :
    (matrixVN.{u} n).alg ≃⋆ₐ[ℂ] (piProduct (fun _ : PUnit.{u + 1} ↦ matrixVN.{u} n)).alg where
  toFun a := piProduct.mk (fun _ : PUnit.{u + 1} ↦ matrixVN.{u} n) (fun _ ↦ a)
    (norm_nonneg (a.1 : _ →L[ℂ] _)) (fun _ ↦ le_rfl)
  invFun x := piProduct.proj (fun _ : PUnit.{u + 1} ↦ matrixVN.{u} n) PUnit.unit x
  left_inv a := piProduct.proj_mk _ _ _ _ PUnit.unit
  right_inv x := by
    apply piProduct.ext_proj
    rintro ⟨⟩
    exact piProduct.proj_mk _ _ _ _ PUnit.unit
  map_mul' a b := by
    apply piProduct.ext_proj; rintro ⟨⟩
    rw [piProduct.proj_mul, piProduct.proj_mk, piProduct.proj_mk, piProduct.proj_mk]
  map_add' a b := by
    apply piProduct.ext_proj; rintro ⟨⟩
    rw [piProduct.proj_add, piProduct.proj_mk, piProduct.proj_mk, piProduct.proj_mk]
  map_smul' c a := by
    apply piProduct.ext_proj; rintro ⟨⟩
    rw [piProduct.proj_smul, piProduct.proj_mk, piProduct.proj_mk]
  map_star' a := by
    apply piProduct.ext_proj; rintro ⟨⟩
    rw [piProduct.proj_star, piProduct.proj_mk, piProduct.proj_mk]

@[simp]
theorem proj_matrixVNStarAlgEquivPiPUnit (n : ℕ) (a : (matrixVN.{u} n).alg)
    (u₀ : PUnit.{u + 1}) :
    piProduct.proj (fun _ : PUnit.{u + 1} ↦ matrixVN.{u} n) u₀
      (matrixVNStarAlgEquivPiPUnit n a) = a := by
  cases u₀
  exact piProduct.proj_mk _ _ _ _ PUnit.unit

@[simp]
theorem matrixVNStarAlgEquivPiPUnit_symm_apply (n : ℕ)
    (x : (piProduct (fun _ : PUnit.{u + 1} ↦ matrixVN.{u} n)).alg) :
    (matrixVNStarAlgEquivPiPUnit n).symm x =
      piProduct.proj (fun _ : PUnit.{u + 1} ↦ matrixVN.{u} n) PUnit.unit x := rfl

/-- Every finite matrix algebra `matrixVN n` is hereditarily atomic. -/
theorem isHereditarilyAtomic_matrixVN (n : ℕ) : IsHereditarilyAtomic (matrixVN.{u} n) :=
  ⟨PUnit.{u + 1}, fun _ ↦ n, ⟨matrixVNStarAlgEquivPiPUnit n⟩⟩

/-- `complexVN` is hereditarily atomic. -/
theorem isHereditarilyAtomic_complexVN : IsHereditarilyAtomic complexVN.{u} :=
  isHereditarilyAtomic_matrixVN 1

/-- `qbitVN` is hereditarily atomic. -/
theorem isHereditarilyAtomic_qbitVN : IsHereditarilyAtomic qbitVN.{u} :=
  isHereditarilyAtomic_matrixVN 2

/-- `ellInftyVN X` is hereditarily atomic for every index type `X : Type u`. -/
theorem isHereditarilyAtomic_ellInftyVN (X : Type u) : IsHereditarilyAtomic (ellInftyVN X) :=
  ⟨X, fun _ ↦ 1, ⟨StarAlgEquiv.refl ℂ _⟩⟩

private lemma starAlgEquiv_norm_map {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (M₁ : VonNeumannAlgebra H₁) (M₂ : VonNeumannAlgebra H₂)
    (φ : M₁ ≃⋆ₐ[ℂ] M₂) (a : M₁) : ‖φ a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map φ.toStarAlgHom φ.injective a

private lemma sigmaPiToFunNorm {ι : Type u} (M : ι → VNObject.{u})
    (κ : ι → Type u) (dim : ∀ i, κ i → ℕ)
    (e : ∀ i, (M i).alg ≃⋆ₐ[ℂ] (piProduct (fun k : κ i ↦ matrixVN.{u} (dim i k))).alg)
    (x : (piProduct M).alg) (p : Σ i, κ i) :
    ‖(piProduct.proj (fun k ↦ matrixVN.{u} (dim p.1 k)) p.2
        (e p.1 (piProduct.proj M p.1 x)) :
      (matrixVN.{u} (dim p.1 p.2)).H →L[ℂ] (matrixVN.{u} (dim p.1 p.2)).H)‖ ≤
      ‖(x.1 : (piProduct M).H →L[ℂ] (piProduct M).H)‖ := by
  have h1 := piProduct.norm_proj_le (fun k ↦ matrixVN.{u} (dim p.1 k))
    (e p.1 (piProduct.proj M p.1 x)) p.2
  have h2 : ‖e p.1 (piProduct.proj M p.1 x)‖ = ‖piProduct.proj M p.1 x‖ :=
    starAlgEquiv_norm_map _ _ (e p.1) (piProduct.proj M p.1 x)
  have h3 := piProduct.norm_proj_le M x p.1
  exact h1.trans (h2.le.trans h3)

private noncomputable def sigmaPiInvPiece {ι : Type u}
    (κ : ι → Type u) (dim : ∀ i, κ i → ℕ)
    (y : (piProduct (fun p : Σ i, κ i ↦ matrixVN.{u} (dim p.1 p.2))).alg) (i : ι) :
    (piProduct (fun k : κ i ↦ matrixVN.{u} (dim i k))).alg :=
  piProduct.mk (fun k ↦ matrixVN.{u} (dim i k))
    (fun k ↦ piProduct.proj (fun p : Σ j, κ j ↦ matrixVN.{u} (dim p.1 p.2)) ⟨i, k⟩ y)
    (norm_nonneg (y.1 :
      (piProduct (fun p : Σ j, κ j ↦ matrixVN.{u} (dim p.1 p.2))).H →L[ℂ]
      (piProduct (fun p : Σ j, κ j ↦ matrixVN.{u} (dim p.1 p.2))).H))
    (fun k ↦ piProduct.norm_proj_le (fun p : Σ j, κ j ↦ matrixVN.{u} (dim p.1 p.2)) y ⟨i, k⟩)

private lemma sigmaPiInvNorm {ι : Type u} (M : ι → VNObject.{u})
    (κ : ι → Type u) (dim : ∀ i, κ i → ℕ)
    (e : ∀ i, (M i).alg ≃⋆ₐ[ℂ] (piProduct (fun k : κ i ↦ matrixVN.{u} (dim i k))).alg)
    (y : (piProduct (fun p : Σ i, κ i ↦ matrixVN.{u} (dim p.1 p.2))).alg) (i : ι) :
    ‖((e i).symm (sigmaPiInvPiece κ dim y i) : (M i).H →L[ℂ] (M i).H)‖ ≤
      ‖(y.1 :
        (piProduct (fun p : Σ j, κ j ↦ matrixVN.{u} (dim p.1 p.2))).H →L[ℂ]
        (piProduct (fun p : Σ j, κ j ↦ matrixVN.{u} (dim p.1 p.2))).H)‖ := by
  have h2 : ‖(e i).symm (sigmaPiInvPiece κ dim y i)‖ = ‖sigmaPiInvPiece κ dim y i‖ :=
    starAlgEquiv_norm_map _ _ (e i).symm (sigmaPiInvPiece κ dim y i)
  change ‖(e i).symm (sigmaPiInvPiece κ dim y i)‖ ≤ _
  rw [h2]
  have hnorm : ‖sigmaPiInvPiece κ dim y i‖ =
      ‖lp.mapCLM 2
        (fun k ↦ ((piProduct.proj (fun p : Σ j, κ j ↦ matrixVN.{u} (dim p.1 p.2)) ⟨i, k⟩ y :
          (matrixVN.{u} (dim i k)).alg) :
          (matrixVN.{u} (dim i k)).H →L[ℂ] (matrixVN.{u} (dim i k)).H))
        (norm_nonneg (y.1 :
          (piProduct (fun p : Σ j, κ j ↦ matrixVN.{u} (dim p.1 p.2))).H →L[ℂ]
          (piProduct (fun p : Σ j, κ j ↦ matrixVN.{u} (dim p.1 p.2))).H))
        (fun k ↦ piProduct.norm_proj_le
          (fun p : Σ j, κ j ↦ matrixVN.{u} (dim p.1 p.2)) y ⟨i, k⟩)‖ := rfl
  rw [hnorm, lp.norm_mapCLM]
  exact Real.iSup_le
    (fun k ↦ piProduct.norm_proj_le (fun p : Σ j, κ j ↦ matrixVN.{u} (dim p.1 p.2)) y ⟨i, k⟩)
    (norm_nonneg _)

private noncomputable def sigmaPiEquiv {ι : Type u} (M : ι → VNObject.{u})
    (κ : ι → Type u) (dim : ∀ i, κ i → ℕ)
    (e : ∀ i, (M i).alg ≃⋆ₐ[ℂ] (piProduct (fun k : κ i ↦ matrixVN.{u} (dim i k))).alg) :
    (piProduct M).alg ≃⋆ₐ[ℂ]
      (piProduct (fun p : Σ i, κ i ↦ matrixVN.{u} (dim p.1 p.2))).alg where
  toFun x := piProduct.mk (fun p : Σ i, κ i ↦ matrixVN.{u} (dim p.1 p.2))
    (fun p ↦ piProduct.proj (fun k ↦ matrixVN.{u} (dim p.1 k)) p.2
      (e p.1 (piProduct.proj M p.1 x)))
    (norm_nonneg (x.1 : (piProduct M).H →L[ℂ] (piProduct M).H))
    (sigmaPiToFunNorm M κ dim e x)
  invFun y := piProduct.mk M
    (fun i ↦ (e i).symm (sigmaPiInvPiece κ dim y i))
    (norm_nonneg (y.1 :
      (piProduct (fun p : Σ j, κ j ↦ matrixVN.{u} (dim p.1 p.2))).H →L[ℂ]
      (piProduct (fun p : Σ j, κ j ↦ matrixVN.{u} (dim p.1 p.2))).H))
    (sigmaPiInvNorm M κ dim e y)
  left_inv x := by
    apply piProduct.ext_proj; intro i
    rw [piProduct.proj_mk]
    have h : sigmaPiInvPiece κ dim (piProduct.mk (fun p : Σ j, κ j ↦ matrixVN.{u} (dim p.1 p.2))
        (fun p ↦ piProduct.proj (fun k ↦ matrixVN.{u} (dim p.1 k)) p.2
          (e p.1 (piProduct.proj M p.1 x)))
        (norm_nonneg (x.1 : (piProduct M).H →L[ℂ] (piProduct M).H))
        (sigmaPiToFunNorm M κ dim e x)) i = e i (piProduct.proj M i x) := by
      apply piProduct.ext_proj; intro k
      dsimp only [sigmaPiInvPiece]
      rw [piProduct.proj_mk, piProduct.proj_mk]
    dsimp only
    rw [h, (e i).symm_apply_apply]
  right_inv y := by
    apply piProduct.ext_proj; rintro ⟨i, k⟩
    rw [piProduct.proj_mk]
    change piProduct.proj (fun k₁ ↦ matrixVN.{u} (dim i k₁)) k
      (e i (piProduct.proj M i (piProduct.mk M
        (fun i₁ ↦ (e i₁).symm (sigmaPiInvPiece κ dim y i₁))
        (norm_nonneg (y.1 :
          (piProduct (fun p : Σ j, κ j ↦ matrixVN.{u} (dim p.1 p.2))).H →L[ℂ]
          (piProduct (fun p : Σ j, κ j ↦ matrixVN.{u} (dim p.1 p.2))).H))
        (sigmaPiInvNorm M κ dim e y)))) =
      piProduct.proj (fun p : Σ j, κ j ↦ matrixVN.{u} (dim p.1 p.2)) ⟨i, k⟩ y
    rw [piProduct.proj_mk, (e i).apply_symm_apply]
    dsimp only [sigmaPiInvPiece]
    exact piProduct.proj_mk (fun k₁ ↦ matrixVN.{u} (dim i k₁)) _ _ _ k
  map_mul' x y := by
    apply piProduct.ext_proj; rintro ⟨i, k⟩
    rw [piProduct.proj_mul, piProduct.proj_mk, piProduct.proj_mk, piProduct.proj_mk]
    have hmul : e i (piProduct.proj M i (x * y)) =
        e i (piProduct.proj M i x) * e i (piProduct.proj M i y) := by
      rw [piProduct.proj_mul]; exact map_mul (e i).toStarAlgHom _ _
    change piProduct.proj (fun k₁ ↦ matrixVN.{u} (dim i k₁)) k
        (e i (piProduct.proj M i (x * y))) =
      piProduct.proj (fun k₁ ↦ matrixVN.{u} (dim i k₁)) k
        (e i (piProduct.proj M i x)) *
      piProduct.proj (fun k₁ ↦ matrixVN.{u} (dim i k₁)) k
        (e i (piProduct.proj M i y))
    rw [hmul, piProduct.proj_mul]
  map_add' x y := by
    apply piProduct.ext_proj; rintro ⟨i, k⟩
    rw [piProduct.proj_add, piProduct.proj_mk, piProduct.proj_mk, piProduct.proj_mk]
    have hadd : e i (piProduct.proj M i (x + y)) =
        e i (piProduct.proj M i x) + e i (piProduct.proj M i y) := by
      rw [piProduct.proj_add]; exact map_add (e i).toStarAlgHom _ _
    change piProduct.proj (fun k₁ ↦ matrixVN.{u} (dim i k₁)) k
        (e i (piProduct.proj M i (x + y))) =
      piProduct.proj (fun k₁ ↦ matrixVN.{u} (dim i k₁)) k
        (e i (piProduct.proj M i x)) +
      piProduct.proj (fun k₁ ↦ matrixVN.{u} (dim i k₁)) k
        (e i (piProduct.proj M i y))
    rw [hadd, piProduct.proj_add]
  map_smul' c x := by
    apply piProduct.ext_proj; rintro ⟨i, k⟩
    rw [piProduct.proj_smul, piProduct.proj_mk, piProduct.proj_mk]
    have hsmul : e i (piProduct.proj M i (c • x)) =
        c • e i (piProduct.proj M i x) := by
      rw [piProduct.proj_smul]; exact map_smul (e i).toStarAlgHom _ _
    change piProduct.proj (fun k₁ ↦ matrixVN.{u} (dim i k₁)) k
        (e i (piProduct.proj M i (c • x))) =
      c • piProduct.proj (fun k₁ ↦ matrixVN.{u} (dim i k₁)) k
        (e i (piProduct.proj M i x))
    rw [hsmul, piProduct.proj_smul]
  map_star' x := by
    apply piProduct.ext_proj; rintro ⟨i, k⟩
    rw [piProduct.proj_star, piProduct.proj_mk, piProduct.proj_mk]
    have hstar : e i (piProduct.proj M i (star x)) =
        star (e i (piProduct.proj M i x)) := by
      rw [piProduct.proj_star]; exact map_star (e i).toStarAlgHom _
    change piProduct.proj (fun k₁ ↦ matrixVN.{u} (dim i k₁)) k
        (e i (piProduct.proj M i (star x))) =
      star (piProduct.proj (fun k₁ ↦ matrixVN.{u} (dim i k₁)) k
        (e i (piProduct.proj M i x)))
    rw [hstar, piProduct.proj_star]

/-- Bounded products of hereditarily atomic von Neumann algebras are hereditarily atomic. -/
theorem isHereditarilyAtomic_piProduct {ι : Type u} (M : ι → VNObject.{u})
    (hM : ∀ i, IsHereditarilyAtomic (M i)) : IsHereditarilyAtomic (piProduct M) := by
  classical
  choose κ dim e using fun i ↦ hM i
  exact ⟨Σ i, κ i, fun p ↦ dim p.1 p.2, ⟨sigmaPiEquiv M κ dim fun i ↦ Classical.choice (e i)⟩⟩

/-- Bundled hereditarily atomic concrete von Neumann algebra. -/
structure HAObject : Type (u + 1) extends VNObject.{u} where
  /-- Proof that the underlying von Neumann algebra is hereditarily atomic. -/
  isHA : IsHereditarilyAtomic toVNObject

namespace HAObject

/-- Finite matrix algebra `Mₙ(ℂ)` as an `HAObject`. -/
@[expose] noncomputable def matrixHA (n : ℕ) : HAObject.{u} :=
  ⟨matrixVN.{u} n, isHereditarilyAtomic_matrixVN n⟩

/-- Scalar algebra `ℂ` as an `HAObject`. -/
@[expose] noncomputable def complexHA : HAObject.{u} :=
  ⟨complexVN.{u}, isHereditarilyAtomic_complexVN⟩

/-- Qubit algebra `M₂(ℂ)` as an `HAObject`. -/
@[expose] noncomputable def qbitHA : HAObject.{u} :=
  ⟨qbitVN.{u}, isHereditarilyAtomic_qbitVN⟩

/-- Commutative algebra `ℓ^∞(X)` as an `HAObject`. -/
@[expose] noncomputable def ellInftyHA (X : Type u) : HAObject.{u} :=
  ⟨ellInftyVN X, isHereditarilyAtomic_ellInftyVN X⟩

/-- Bounded direct product of hereditarily atomic von Neumann algebras. -/
@[expose] noncomputable def piProductHA {ι : Type u} (M : ι → HAObject.{u}) : HAObject.{u} :=
  ⟨piProduct (fun i ↦ (M i).toVNObject),
    isHereditarilyAtomic_piProduct (fun i ↦ (M i).toVNObject) (fun i ↦ (M i).isHA)⟩

theorem matrixHA_def (n : ℕ) :
    matrixHA.{u} n = ⟨matrixVN.{u} n, isHereditarilyAtomic_matrixVN n⟩ := rfl

theorem complexHA_def :
    complexHA.{u} = ⟨complexVN.{u}, isHereditarilyAtomic_complexVN⟩ := rfl

theorem qbitHA_def :
    qbitHA.{u} = ⟨qbitVN.{u}, isHereditarilyAtomic_qbitVN⟩ := rfl

theorem ellInftyHA_def (X : Type u) :
    ellInftyHA X = ⟨ellInftyVN X, isHereditarilyAtomic_ellInftyVN X⟩ := rfl

theorem piProductHA_def {ι : Type u} (M : ι → HAObject.{u}) :
    piProductHA M = ⟨piProduct (fun i ↦ (M i).toVNObject),
      isHereditarilyAtomic_piProduct (fun i ↦ (M i).toVNObject) (fun i ↦ (M i).isHA)⟩ := rfl

@[grind =]
theorem matrixHA_toVNObject (n : ℕ) : (matrixHA.{u} n).toVNObject = matrixVN.{u} n := rfl

@[grind =]
theorem complexHA_toVNObject : complexHA.{u}.toVNObject = complexVN.{u} := rfl

@[grind =]
theorem qbitHA_toVNObject : qbitHA.{u}.toVNObject = qbitVN.{u} := rfl

@[grind =]
theorem ellInftyHA_toVNObject (X : Type u) : (ellInftyHA X).toVNObject = ellInftyVN X := rfl

@[grind =]
theorem piProductHA_toVNObject {ι : Type u} (M : ι → HAObject.{u}) :
    (piProductHA M).toVNObject = piProduct (fun i ↦ (M i).toVNObject) := rfl

/-- Nontriviality and noncommutativity witness for `qbitHA` versus commutativity of `complexHA`
and `ellInftyHA (ULift Bool)`. -/
theorem witness_commutativity_dichotomy :
    (∃ x y : qbitHA.{u}.alg, x * y ≠ y * x) ∧
      (∀ x y : complexHA.{u}.alg, x * y = y * x) ∧
      (∀ x y : (ellInftyHA (ULift.{u} Bool)).alg, x * y = y * x) :=
  ⟨qbitVN_not_comm, complexVN_mul_comm, ellInftyVN_mul_comm (ULift.{u} Bool)⟩

end HAObject

end HereditarilyAtomic

end VonNeumannAlgebra
