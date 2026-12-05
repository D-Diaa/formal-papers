module

public import PaperLib.Algebra.Bialgebra.Infinitesimal
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Commutative Associative Matched Pairs and Commutative Infinitesimal Bialgebras

Coordinate-free theory of commutative associative bilinear multiplications, representations,
contragredient duals, semi-direct products, Bai matched pairs, cocommutative coassociative
coalgebras, and commutative and cocommutative infinitesimal bialgebras over any commutative
ring `R`:
1. **Commutative associative multiplications** (`LinearMap.IsCommAssocMul`,
   `LinearMap.prodCommAssocMul`, `LinearMap.tensorCommAssocMul`) and bridges to `NonUnitalCommRing`.
2. **Representations, duals, coadjoints & semi-direct products** (`LinearMap.IsCommAssocRep`,
   `LinearMap.commAssocDualMap`, `LinearMap.commAssocDualRep`, `LinearMap.commAssocAdjoint`,
   `LinearMap.commAssocCoadjoint`, `LinearMap.semidirectCommAssocMul`).
3. **Matched pairs & bicrossed sums** (`LinearMap.IsCommAssocMatchedPair`,
   `LinearMap.matchedPairCommAssocMul`, `LinearMap.isCommAssocMul_matchedPairCommAssocMul_iff`).
4. **Cocommutative coassociative coalgebras & commutative infinitesimal bialgebras**
   (`TensorProduct.evalPair₂`, `TensorProduct.ext_of_evalPair₂`,
   `LinearMap.IsCocommCoassocCoalgebra`, `LinearMap.dualCommAssocMul`,
   `LinearMap.IsCommInfinitesimalBialgebra`, `LinearMap.evalCommAssocCoadjoint`,
   `LinearMap.isCommInfinitesimalBialgebra_iff_isCommAssocMatchedPair`) and Joni–Rota bridge.

## Main declarations

- `LinearMap.IsCommAssocMul`, `LinearMap.isCommAssocMul_mul`, `LinearMap.prodCommAssocMul`,
  `LinearMap.isCommAssocMul_prodCommAssocMul_iff`, `LinearMap.tensorCommAssocMul`,
  `LinearMap.IsCommAssocMul.tensor`.
- `LinearMap.IsCommAssocRep`, `LinearMap.commAssocDualMap`,
  `LinearMap.IsCommAssocRep.neg_commAssocDualMap`, `LinearMap.commAssocDualRep`,
  `LinearMap.IsCommAssocRep.dual`, `LinearMap.commAssocAdjoint`, `LinearMap.commAssocCoadjoint`,
  `LinearMap.semidirectCommAssocMul`, `LinearMap.isCommAssocMul_semidirectCommAssocMul_iff`.
- `LinearMap.IsCommAssocMatchedPair`, `LinearMap.matchedPairCommAssocMul`,
  `LinearMap.isCommAssocMul_matchedPairCommAssocMul_iff`.
- `TensorProduct.evalPair₂`, `TensorProduct.evalPair₂_def`, `TensorProduct.ext_of_evalPair₂`,
  `LinearMap.IsCocommCoassocCoalgebra`, `LinearMap.dualCommAssocMul`,
  `LinearMap.isCocommCoassocCoalgebra_iff_dualCommAssocMul`,
  `LinearMap.isCocommCoassocCoalgebra_iff_of_dual`, `LinearMap.IsCommInfinitesimalBialgebra`,
  `LinearMap.isCommInfinitesimalBialgebra_mul_iff`, `LinearMap.evalCommAssocCoadjoint`,
  `LinearMap.isCommInfinitesimalBialgebra_iff_isCommAssocMatchedPair`,
  `LinearMap.not_isCommAssocRep_commAssocDualMap_mul`,
  `LinearMap.exists_nontrivial_isCommInfinitesimalBialgebra`.
-/

public section

open scoped TensorProduct

namespace LinearMap

/-! ### 1. Commutative associative multiplications -/

section CommAssocMul
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- An `R`-bilinear map `mul : A →ₗ[R] A →ₗ[R] A` is a commutative associative multiplication if
`mul x y = mul y x` and `mul (mul x y) z = mul x (mul y z)` hold for all `x, y, z : A`. -/
@[expose] def IsCommAssocMul (mul : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y : A, mul x y = mul y x) ∧ (∀ x y z : A, mul (mul x y) z = mul x (mul y z))

/-- Definitional unfolding of `LinearMap.IsCommAssocMul`. -/
theorem isCommAssocMul_def (mul : A →ₗ[R] A →ₗ[R] A) :
    mul.IsCommAssocMul =
      ((∀ x y : A, mul x y = mul y x) ∧ (∀ x y z : A, mul (mul x y) z = mul x (mul y z))) := rfl

/-- Characterization of `LinearMap.IsCommAssocMul` as commutativity and associativity. -/
theorem isCommAssocMul_iff (mul : A →ₗ[R] A →ₗ[R] A) :
    mul.IsCommAssocMul ↔
      (∀ x y : A, mul x y = mul y x) ∧ (∀ x y z : A, mul (mul x y) z = mul x (mul y z)) := Iff.rfl

/-- Commutativity `mul x y = mul y x` extracted from `LinearMap.IsCommAssocMul`. -/
theorem IsCommAssocMul.comm {mul : A →ₗ[R] A →ₗ[R] A} (h : mul.IsCommAssocMul) (x y : A) :
    mul x y = mul y x := h.1 x y

/-- Associativity `mul (mul x y) z = mul x (mul y z)` extracted from `LinearMap.IsCommAssocMul`. -/
theorem IsCommAssocMul.assoc {mul : A →ₗ[R] A →ₗ[R] A} (h : mul.IsCommAssocMul) (x y z : A) :
    mul (mul x y) z = mul x (mul y z) := h.2 x y z

/-- Left commutativity `mul x (mul y z) = mul y (mul x z)` for `LinearMap.IsCommAssocMul`. -/
theorem IsCommAssocMul.left_comm {mul : A →ₗ[R] A →ₗ[R] A} (h : mul.IsCommAssocMul) (x y z : A) :
    mul x (mul y z) = mul y (mul x z) := by rw [← h.assoc, h.comm x y, h.assoc]

/-- Right commutativity `mul (mul x y) z = mul (mul x z) y` for `LinearMap.IsCommAssocMul`. -/
theorem IsCommAssocMul.right_comm {mul : A →ₗ[R] A →ₗ[R] A} (h : mul.IsCommAssocMul) (x y z : A) :
    mul (mul x y) z = mul (mul x z) y := by rw [h.assoc, h.comm y z, ← h.assoc]

/-- Fourfold interchange `mul (mul w x) (mul y z) = mul (mul w y) (mul x z)`. -/
theorem IsCommAssocMul.mul_mul_mul_comm {mul : A →ₗ[R] A →ₗ[R] A} (h : mul.IsCommAssocMul)
    (w x y z : A) : mul (mul w x) (mul y z) = mul (mul w y) (mul x z) := by
  rw [h.assoc, h.left_comm x y z, ← h.assoc]

/-- The zero `R`-bilinear map on `A` is a commutative associative multiplication. -/
theorem isCommAssocMul_zero : (0 : A →ₗ[R] A →ₗ[R] A).IsCommAssocMul :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- Scalar multiples of a commutative associative multiplication remain commutative associative. -/
theorem IsCommAssocMul.smul {mul : A →ₗ[R] A →ₗ[R] A} (h : mul.IsCommAssocMul) (c : R) :
    (c • mul).IsCommAssocMul :=
  ⟨fun x y ↦ by simp [h.comm x y], fun x y z ↦ by simp [h.assoc x y z, smul_smul]⟩

/-- Negating a commutative associative multiplication preserves `LinearMap.IsCommAssocMul`. -/
theorem IsCommAssocMul.neg {mul : A →ₗ[R] A →ₗ[R] A} (h : mul.IsCommAssocMul) :
    (-mul).IsCommAssocMul :=
  ⟨fun x y ↦ by simp [h.comm x y], fun x y z ↦ by simp [h.assoc x y z]⟩

end CommAssocMul

section CommAssocMulRingBridge
variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- For any nonunital commutative `R`-algebra `A`, `LinearMap.mul R A` satisfies
`LinearMap.IsCommAssocMul`. -/
theorem isCommAssocMul_mul : (LinearMap.mul R A).IsCommAssocMul := ⟨mul_comm, mul_assoc⟩

end CommAssocMulRingBridge

section ProdAndTensorCommAssocMul
variable {R A₁ A₂ : Type*} [CommRing R]
  [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]

/-- Componentwise `R`-bilinear multiplication `(x₁, y₁) ↦ (x₂, y₂) ↦ (mul₁ x₁ x₂, mul₂ y₁ y₂)` on
the direct sum `A₁ × A₂`. -/
@[expose] def prodCommAssocMul (mul₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (mul₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    (A₁ × A₂) →ₗ[R] (A₁ × A₂) →ₗ[R] A₁ × A₂ :=
  LinearMap.mk₂ R (fun p₁ p₂ ↦ (mul₁ p₁.1 p₂.1, mul₂ p₁.2 p₂.2))
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)

/-- Definitional unfolding of `LinearMap.prodCommAssocMul`. -/
theorem prodCommAssocMul_def (mul₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (mul₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    prodCommAssocMul mul₁ mul₂ = LinearMap.mk₂ R (fun p₁ p₂ ↦ (mul₁ p₁.1 p₂.1, mul₂ p₁.2 p₂.2))
      (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)
      (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp) := rfl

@[simp, grind =] theorem prodCommAssocMul_apply
    (mul₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (mul₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (p₁ p₂ : A₁ × A₂) :
    prodCommAssocMul mul₁ mul₂ p₁ p₂ = (mul₁ p₁.1 p₂.1, mul₂ p₁.2 p₂.2) := rfl

/-- Direct-sum multiplication `prodCommAssocMul mul₁ mul₂` preserves `LinearMap.IsCommAssocMul`. -/
theorem IsCommAssocMul.prod {mul₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {mul₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂}
    (h₁ : mul₁.IsCommAssocMul) (h₂ : mul₂.IsCommAssocMul) :
    (prodCommAssocMul mul₁ mul₂).IsCommAssocMul :=
  ⟨fun p₁ p₂ ↦ Prod.ext (h₁.comm p₁.1 p₂.1) (h₂.comm p₁.2 p₂.2),
    fun p₁ p₂ p₃ ↦ Prod.ext (h₁.assoc p₁.1 p₂.1 p₃.1) (h₂.assoc p₁.2 p₂.2 p₃.2)⟩

/-- `prodCommAssocMul mul₁ mul₂` is commutative and associative if and only if both `mul₁` and
`mul₂` are commutative and associative. -/
theorem isCommAssocMul_prodCommAssocMul_iff
    {mul₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {mul₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} :
    (prodCommAssocMul mul₁ mul₂).IsCommAssocMul ↔ mul₁.IsCommAssocMul ∧ mul₂.IsCommAssocMul :=
  ⟨fun h ↦ ⟨⟨fun x y ↦ congrArg Prod.fst (h.comm (x, 0) (y, 0)),
      fun x y z ↦ congrArg Prod.fst (h.assoc (x, 0) (y, 0) (z, 0))⟩,
    ⟨fun x y ↦ congrArg Prod.snd (h.comm (0, x) (0, y)),
      fun x y z ↦ congrArg Prod.snd (h.assoc (0, x) (0, y) (0, z))⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.prod h₂⟩

/-- Tensor-product `R`-bilinear multiplication sending `(x₁ ⊗ₜ y₁)` and `(x₂ ⊗ₜ y₂)` to
`mul₁ x₁ x₂ ⊗ₜ mul₂ y₁ y₂` on `A₁ ⊗[R] A₂`. -/
@[expose] def tensorCommAssocMul (mul₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (mul₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) →ₗ[R] A₁ ⊗[R] A₂ := TensorProduct.map₂ mul₁ mul₂

/-- Definitional unfolding of `LinearMap.tensorCommAssocMul`. -/
theorem tensorCommAssocMul_def (mul₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (mul₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    tensorCommAssocMul mul₁ mul₂ = TensorProduct.map₂ mul₁ mul₂ := rfl

@[simp, grind =] theorem tensorCommAssocMul_tmul
    (mul₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (mul₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (x₁ x₂ : A₁) (y₁ y₂ : A₂) :
    tensorCommAssocMul mul₁ mul₂ (x₁ ⊗ₜ[R] y₁) (x₂ ⊗ₜ[R] y₂) = mul₁ x₁ x₂ ⊗ₜ[R] mul₂ y₁ y₂ := rfl

/-- If `mul₁` and `mul₂` are commutative and associative, then `tensorCommAssocMul mul₁ mul₂` is
commutative and associative on `A₁ ⊗[R] A₂`. -/
theorem IsCommAssocMul.tensor {mul₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {mul₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂}
    (h₁ : mul₁.IsCommAssocMul) (h₂ : mul₂.IsCommAssocMul) :
    (tensorCommAssocMul mul₁ mul₂).IsCommAssocMul := by
  refine ⟨fun t₁ t₂ ↦ ?_, fun t₁ t₂ t₃ ↦ ?_⟩
  · have hcomm : tensorCommAssocMul mul₁ mul₂ = (tensorCommAssocMul mul₁ mul₂).flip :=
      TensorProduct.ext' fun x₁ y₁ ↦ TensorProduct.ext' fun x₂ y₂ ↦ by
        simp [h₁.comm x₁ x₂, h₂.comm y₁ y₂]
    exact DFunLike.congr_fun (DFunLike.congr_fun hcomm t₁) t₂
  · refine TensorProduct.inductionOn t₁ (fun x₁ y₁ ↦ ?_) (fun u v hu hv ↦ by simp [map_add, hu, hv])
    have hassoc :
        tensorCommAssocMul mul₁ mul₂ ∘ₗ tensorCommAssocMul mul₁ mul₂ (x₁ ⊗ₜ[R] y₁) =
          (tensorCommAssocMul mul₁ mul₂).compr₂ (tensorCommAssocMul mul₁ mul₂ (x₁ ⊗ₜ[R] y₁)) :=
      TensorProduct.ext' fun x₂ y₂ ↦ TensorProduct.ext' fun x₃ y₃ ↦ by
        simp [h₁.assoc x₁ x₂ x₃, h₂.assoc y₁ y₂ y₃]
    exact DFunLike.congr_fun (DFunLike.congr_fun hassoc t₂) t₃

end ProdAndTensorCommAssocMul

/-! ### 2. Representations, dual representations, coadjoints, and semi-direct products -/

section CommAssocRep
variable {R A V W : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- A linear map `μ : A →ₗ[R] Module.End R V` is a representation of `(A, mul)` on `V` if
`μ (mul x y) = μ x ∘ₗ μ y` for all `x, y : A`. -/
@[expose] def IsCommAssocRep (mul : A →ₗ[R] A →ₗ[R] A) (μ : A →ₗ[R] Module.End R V) : Prop :=
  ∀ x y : A, μ (mul x y) = μ x ∘ₗ μ y

/-- Definitional unfolding of `LinearMap.IsCommAssocRep`. -/
theorem isCommAssocRep_def (mul : A →ₗ[R] A →ₗ[R] A) (μ : A →ₗ[R] Module.End R V) :
    IsCommAssocRep mul μ = (∀ x y : A, μ (mul x y) = μ x ∘ₗ μ y) := rfl

/-- Characterization of `LinearMap.IsCommAssocRep` via operator multiplicativity. -/
theorem isCommAssocRep_iff (mul : A →ₗ[R] A →ₗ[R] A) (μ : A →ₗ[R] Module.End R V) :
    IsCommAssocRep mul μ ↔ ∀ x y : A, μ (mul x y) = μ x ∘ₗ μ y := Iff.rfl

/-- Operator multiplicativity `μ (mul x y) = μ x ∘ₗ μ y` of a representation. -/
theorem IsCommAssocRep.map_mul {mul : A →ₗ[R] A →ₗ[R] A} {μ : A →ₗ[R] Module.End R V}
    (hμ : IsCommAssocRep mul μ) (x y : A) : μ (mul x y) = μ x ∘ₗ μ y := hμ x y

/-- Pointwise multiplicativity `μ (mul x y) v = μ x (μ y v)` of a representation. -/
theorem IsCommAssocRep.map_mul_apply {mul : A →ₗ[R] A →ₗ[R] A} {μ : A →ₗ[R] Module.End R V}
    (hμ : IsCommAssocRep mul μ) (x y : A) (v : V) : μ (mul x y) v = μ x (μ y v) :=
  DFunLike.congr_fun (hμ x y) v

/-- Representation operators of a commutative associative multiplication commute:
`μ x ∘ₗ μ y = μ y ∘ₗ μ x`. -/
theorem IsCommAssocRep.comm {mul : A →ₗ[R] A →ₗ[R] A} {μ : A →ₗ[R] Module.End R V}
    (hmul : mul.IsCommAssocMul) (hμ : IsCommAssocRep mul μ) (x y : A) :
    μ x ∘ₗ μ y = μ y ∘ₗ μ x := by rw [← hμ.map_mul, hmul.comm x y, hμ.map_mul]

/-- Pointwise commutativity `μ x (μ y v) = μ y (μ x v)` when `mul` is commutative. -/
theorem IsCommAssocRep.comm_apply {mul : A →ₗ[R] A →ₗ[R] A} {μ : A →ₗ[R] Module.End R V}
    (hmul : mul.IsCommAssocMul) (hμ : IsCommAssocRep mul μ) (x y : A) (v : V) :
    μ x (μ y v) = μ y (μ x v) := DFunLike.congr_fun (hμ.comm hmul x y) v

/-- The zero operator family `0 : A →ₗ[R] Module.End R V` is a representation of any `(A, mul)`. -/
theorem isCommAssocRep_zero (mul : A →ₗ[R] A →ₗ[R] A) :
    IsCommAssocRep mul (0 : A →ₗ[R] Module.End R V) := fun _ _ ↦ by ext; simp

/-- Conjugating `μ : A →ₗ[R] Module.End R V` by `e : V ≃ₗ[R] W` preserves `IsCommAssocRep`. -/
theorem IsCommAssocRep.conj {mul : A →ₗ[R] A →ₗ[R] A} {μ : A →ₗ[R] Module.End R V}
    (hμ : IsCommAssocRep mul μ) (e : V ≃ₗ[R] W) :
    IsCommAssocRep mul (e.conj.toLinearMap ∘ₗ μ) := by
  intro x y; ext w; simp [LinearEquiv.conj_apply, hμ.map_mul_apply]

/-- Signed transpose map `μ* : A →ₗ[R] Module.End R (Module.Dual R V)` given by
`⟨μ*(x) ξ, v⟩ = -⟨ξ, μ(x) v⟩`. -/
@[expose] def commAssocDualMap (μ : A →ₗ[R] Module.End R V) :
    A →ₗ[R] Module.End R (Module.Dual R V) :=
  -(Module.Dual.transpose ∘ₗ μ)

/-- Definitional unfolding of `LinearMap.commAssocDualMap`. -/
theorem commAssocDualMap_def (μ : A →ₗ[R] Module.End R V) :
    commAssocDualMap μ = -(Module.Dual.transpose ∘ₗ μ) := rfl

/-- Evaluation of `commAssocDualMap μ` at `x : A` as `-Module.Dual.transpose (μ x)`. -/
theorem commAssocDualMap_eq_neg_transpose (μ : A →ₗ[R] Module.End R V) (x : A) :
    commAssocDualMap μ x = -Module.Dual.transpose (μ x) := rfl

@[simp, grind =] theorem commAssocDualMap_apply (μ : A →ₗ[R] Module.End R V)
    (x : A) (ξ : Module.Dual R V) (v : V) : commAssocDualMap μ x ξ v = -ξ (μ x v) := rfl

@[simp, grind =] theorem commAssocDualMap_zero :
    commAssocDualMap (0 : A →ₗ[R] Module.End R V) = 0 := by ext; simp

@[simp, grind =] theorem commAssocDualMap_add (μ₁ μ₂ : A →ₗ[R] Module.End R V) :
    commAssocDualMap (μ₁ + μ₂) = commAssocDualMap μ₁ + commAssocDualMap μ₂ := by
  ext; simp [add_comm]

@[simp, grind =] theorem commAssocDualMap_neg (μ : A →ₗ[R] Module.End R V) :
    commAssocDualMap (-μ) = -commAssocDualMap μ := by ext; simp

@[simp, grind =] theorem commAssocDualMap_smul (c : R) (μ : A →ₗ[R] Module.End R V) :
    commAssocDualMap (c • μ) = c • commAssocDualMap μ := by ext; simp

/-- If `(V, μ)` is a representation of a commutative associative algebra `(A, mul)`, then
`-commAssocDualMap μ` (`-μ*`) is a representation of `(A, mul)` on `Module.Dual R V`. -/
theorem IsCommAssocRep.neg_commAssocDualMap {mul : A →ₗ[R] A →ₗ[R] A}
    {μ : A →ₗ[R] Module.End R V} (hmul : mul.IsCommAssocMul) (hμ : IsCommAssocRep mul μ) :
    IsCommAssocRep mul (-commAssocDualMap μ) := by
  intro x y; ext ξ v; simp [hmul.comm x y, hμ.map_mul_apply]

/-- Dual representation `-μ* : A →ₗ[R] Module.End R (Module.Dual R V)` of a commutative associative
algebra representation `μ`, satisfying `⟨(-μ*)(x) ξ, v⟩ = ⟨ξ, μ(x) v⟩`. -/
@[expose] def commAssocDualRep (μ : A →ₗ[R] Module.End R V) :
    A →ₗ[R] Module.End R (Module.Dual R V) :=
  -commAssocDualMap μ

/-- Definitional unfolding of `LinearMap.commAssocDualRep` as `-commAssocDualMap μ`. -/
theorem commAssocDualRep_def (μ : A →ₗ[R] Module.End R V) :
    commAssocDualRep μ = -commAssocDualMap μ := rfl

@[simp, grind =] theorem commAssocDualRep_apply (μ : A →ₗ[R] Module.End R V)
    (x : A) (ξ : Module.Dual R V) (v : V) :
    commAssocDualRep μ x ξ v = ξ (μ x v) := by simp [commAssocDualRep_def]

@[simp, grind =] theorem commAssocDualRep_zero :
    commAssocDualRep (0 : A →ₗ[R] Module.End R V) = 0 := by ext; simp

@[simp, grind =] theorem commAssocDualRep_add (μ₁ μ₂ : A →ₗ[R] Module.End R V) :
    commAssocDualRep (μ₁ + μ₂) = commAssocDualRep μ₁ + commAssocDualRep μ₂ := by ext; simp

@[simp, grind =] theorem commAssocDualRep_neg (μ : A →ₗ[R] Module.End R V) :
    commAssocDualRep (-μ) = -commAssocDualRep μ := by ext; simp

@[simp, grind =] theorem commAssocDualRep_smul (c : R) (μ : A →ₗ[R] Module.End R V) :
    commAssocDualRep (c • μ) = c • commAssocDualRep μ := by ext; simp

/-- If `(V, μ)` is a representation of a commutative associative algebra `(A, mul)`, then
`commAssocDualRep μ` is a representation of `(A, mul)` on `Module.Dual R V`. -/
theorem IsCommAssocRep.dual {mul : A →ₗ[R] A →ₗ[R] A} {μ : A →ₗ[R] Module.End R V}
    (hmul : mul.IsCommAssocMul) (hμ : IsCommAssocRep mul μ) :
    IsCommAssocRep mul (commAssocDualRep μ) := hμ.neg_commAssocDualMap hmul

/-- Left-multiplication (adjoint) operator family `𝓛 : A →ₗ[R] Module.End R A` sending `x` to
`y ↦ mul x y`. -/
@[expose] def commAssocAdjoint (mul : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] Module.End R A := mul

/-- Definitional unfolding of `LinearMap.commAssocAdjoint`. -/
theorem commAssocAdjoint_def (mul : A →ₗ[R] A →ₗ[R] A) : commAssocAdjoint mul = mul := rfl

@[simp, grind =] theorem commAssocAdjoint_apply (mul : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    commAssocAdjoint mul x y = mul x y := rfl

/-- Left multiplication `commAssocAdjoint mul` is a representation of any commutative associative
multiplication `mul` on `A`. -/
theorem IsCommAssocMul.isCommAssocRep_adjoint {mul : A →ₗ[R] A →ₗ[R] A}
    (hmul : mul.IsCommAssocMul) : IsCommAssocRep mul (commAssocAdjoint mul) :=
  fun x y ↦ LinearMap.ext fun z ↦ hmul.assoc x y z

/-- Coadjoint representation `-𝓛* : A →ₗ[R] Module.End R (Module.Dual R A)` of `(A, mul)` on
`Module.Dual R A`, satisfying `⟨(-𝓛*)(x) ξ, y⟩ = ⟨ξ, mul x y⟩`. -/
@[expose] def commAssocCoadjoint (mul : A →ₗ[R] A →ₗ[R] A) :
    A →ₗ[R] Module.End R (Module.Dual R A) :=
  commAssocDualRep mul

/-- Definitional unfolding of `LinearMap.commAssocCoadjoint`. -/
theorem commAssocCoadjoint_def (mul : A →ₗ[R] A →ₗ[R] A) :
    commAssocCoadjoint mul = commAssocDualRep mul := rfl

@[simp, grind =] theorem commAssocCoadjoint_apply (mul : A →ₗ[R] A →ₗ[R] A)
    (x : A) (ξ : Module.Dual R A) (y : A) :
    commAssocCoadjoint mul x ξ y = ξ (mul x y) := commAssocDualRep_apply mul x ξ y

/-- The coadjoint operator family `commAssocCoadjoint mul` is a representation of any commutative
associative multiplication `mul` on `Module.Dual R A`. -/
theorem IsCommAssocMul.isCommAssocRep_coadjoint {mul : A →ₗ[R] A →ₗ[R] A}
    (hmul : mul.IsCommAssocMul) : IsCommAssocRep mul (commAssocCoadjoint mul) :=
  hmul.isCommAssocRep_adjoint.dual hmul

/-- Semi-direct product `R`-bilinear multiplication on `A × V` given by
`(x₁, v₁) ·_μ (x₂, v₂) = (mul x₁ x₂, μ x₁ v₂ + μ x₂ v₁)`. -/
@[expose] def semidirectCommAssocMul (mul : A →ₗ[R] A →ₗ[R] A) (μ : A →ₗ[R] Module.End R V) :
    (A × V) →ₗ[R] (A × V) →ₗ[R] A × V :=
  LinearMap.mk₂ R (fun p₁ p₂ ↦ (mul p₁.1 p₂.1, μ p₁.1 p₂.2 + μ p₂.1 p₁.2))
    (fun _ _ _ ↦ by ext <;> simp [add_add_add_comm]) (fun _ _ _ ↦ by ext <;> simp [smul_add])
    (fun _ _ _ ↦ by ext <;> simp [add_add_add_comm]) (fun _ _ _ ↦ by ext <;> simp [smul_add])

/-- Definitional unfolding of `LinearMap.semidirectCommAssocMul`. -/
theorem semidirectCommAssocMul_def (mul : A →ₗ[R] A →ₗ[R] A) (μ : A →ₗ[R] Module.End R V) :
    semidirectCommAssocMul mul μ =
      LinearMap.mk₂ R (fun p₁ p₂ ↦ (mul p₁.1 p₂.1, μ p₁.1 p₂.2 + μ p₂.1 p₁.2))
        (fun _ _ _ ↦ by ext <;> simp [add_add_add_comm]) (fun _ _ _ ↦ by ext <;> simp [smul_add])
        (fun _ _ _ ↦ by ext <;> simp [add_add_add_comm])
        (fun _ _ _ ↦ by ext <;> simp [smul_add]) := rfl

@[simp, grind =] theorem semidirectCommAssocMul_apply
    (mul : A →ₗ[R] A →ₗ[R] A) (μ : A →ₗ[R] Module.End R V) (p₁ p₂ : A × V) :
    semidirectCommAssocMul mul μ p₁ p₂ = (mul p₁.1 p₂.1, μ p₁.1 p₂.2 + μ p₂.1 p₁.2) := rfl

/-- If `mul` is commutative and associative and `μ` is a representation of `(A, mul)` on `V`, then
`semidirectCommAssocMul mul μ` is commutative and associative on `A × V`. -/
theorem IsCommAssocRep.isCommAssocMul_semidirectCommAssocMul
    {mul : A →ₗ[R] A →ₗ[R] A} {μ : A →ₗ[R] Module.End R V}
    (hmul : mul.IsCommAssocMul) (hμ : IsCommAssocRep mul μ) :
    (semidirectCommAssocMul mul μ).IsCommAssocMul := by
  refine ⟨fun p₁ p₂ ↦ Prod.ext (hmul.comm p₁.1 p₂.1) (add_comm _ _),
    fun p₁ p₂ p₃ ↦ Prod.ext (hmul.assoc p₁.1 p₂.1 p₃.1) ?_⟩
  simp only [semidirectCommAssocMul_apply, map_add, hμ.map_mul_apply, hmul.comm p₂.1 p₃.1]
  rw [hμ.comm_apply hmul p₃.1 p₁.1 p₂.2]; abel

/-- For a commutative associative multiplication `mul` on `A`, `semidirectCommAssocMul mul μ` on
`A × V` is commutative and associative if and only if `μ` is a representation of `(A, mul)`. -/
theorem isCommAssocMul_semidirectCommAssocMul_iff
    {mul : A →ₗ[R] A →ₗ[R] A} {μ : A →ₗ[R] Module.End R V} (hmul : mul.IsCommAssocMul) :
    (semidirectCommAssocMul mul μ).IsCommAssocMul ↔ IsCommAssocRep mul μ := by
  refine ⟨fun h x y ↦ ?_, fun hμ ↦ hμ.isCommAssocMul_semidirectCommAssocMul hmul⟩
  ext v; simpa using congrArg Prod.snd (h.assoc (x, 0) (y, 0) (0, v))

end CommAssocRep

/-! ### 3. Matched pairs of commutative associative algebras -/

section CommAssocMatchedPair
variable {R A B : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Four-tuple condition making `(A, B, μA, μB)` a matched pair of commutative associative algebras
`(A, mulA)` and `(B, mulB)`. -/
@[expose] def IsCommAssocMatchedPair (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (μA : A →ₗ[R] Module.End R B) (μB : B →ₗ[R] Module.End R A) : Prop :=
  IsCommAssocRep mulA μA ∧ IsCommAssocRep mulB μB ∧
    (∀ x : A, ∀ a b : B, μA x (mulB a b) = mulB (μA x a) b + μA (μB a x) b) ∧
    (∀ a : B, ∀ x y : A, μB a (mulA x y) = mulA (μB a x) y + μB (μA x a) y)

/-- Definitional unfolding of `LinearMap.IsCommAssocMatchedPair`. -/
theorem isCommAssocMatchedPair_def (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (μA : A →ₗ[R] Module.End R B) (μB : B →ₗ[R] Module.End R A) :
    IsCommAssocMatchedPair mulA mulB μA μB =
      (IsCommAssocRep mulA μA ∧ IsCommAssocRep mulB μB ∧
        (∀ x : A, ∀ a b : B, μA x (mulB a b) = mulB (μA x a) b + μA (μB a x) b) ∧
        (∀ a : B, ∀ x y : A, μB a (mulA x y) = mulA (μB a x) y + μB (μA x a) y)) := rfl

/-- Characterization of `LinearMap.IsCommAssocMatchedPair`. -/
theorem isCommAssocMatchedPair_iff
    (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (μA : A →ₗ[R] Module.End R B) (μB : B →ₗ[R] Module.End R A) :
    IsCommAssocMatchedPair mulA mulB μA μB ↔
      IsCommAssocRep mulA μA ∧ IsCommAssocRep mulB μB ∧
        (∀ x : A, ∀ a b : B, μA x (mulB a b) = mulB (μA x a) b + μA (μB a x) b) ∧
        (∀ a : B, ∀ x y : A, μB a (mulA x y) = mulA (μB a x) y + μB (μA x a) y) := Iff.rfl

/-- Representation property of `μA` extracted from `LinearMap.IsCommAssocMatchedPair`. -/
theorem IsCommAssocMatchedPair.rep_left {mulA : A →ₗ[R] A →ₗ[R] A} {mulB : B →ₗ[R] B →ₗ[R] B}
    {μA : A →ₗ[R] Module.End R B} {μB : B →ₗ[R] Module.End R A}
    (h : IsCommAssocMatchedPair mulA mulB μA μB) : IsCommAssocRep mulA μA := h.1

/-- Representation property of `μB` extracted from `LinearMap.IsCommAssocMatchedPair`. -/
theorem IsCommAssocMatchedPair.rep_right {mulA : A →ₗ[R] A →ₗ[R] A} {mulB : B →ₗ[R] B →ₗ[R] B}
    {μA : A →ₗ[R] Module.End R B} {μB : B →ₗ[R] Module.End R A}
    (h : IsCommAssocMatchedPair mulA mulB μA μB) : IsCommAssocRep mulB μB := h.2.1

/-- Mixed compatibility of `μA` with `mulB` extracted from `LinearMap.IsCommAssocMatchedPair`. -/
theorem IsCommAssocMatchedPair.compat_left {mulA : A →ₗ[R] A →ₗ[R] A} {mulB : B →ₗ[R] B →ₗ[R] B}
    {μA : A →ₗ[R] Module.End R B} {μB : B →ₗ[R] Module.End R A}
    (h : IsCommAssocMatchedPair mulA mulB μA μB) (x : A) (a b : B) :
    μA x (mulB a b) = mulB (μA x a) b + μA (μB a x) b := h.2.2.1 x a b

/-- Mixed compatibility of `μB` with `mulA` extracted from `LinearMap.IsCommAssocMatchedPair`. -/
theorem IsCommAssocMatchedPair.compat_right {mulA : A →ₗ[R] A →ₗ[R] A} {mulB : B →ₗ[R] B →ₗ[R] B}
    {μA : A →ₗ[R] Module.End R B} {μB : B →ₗ[R] Module.End R A}
    (h : IsCommAssocMatchedPair mulA mulB μA μB) (a : B) (x y : A) :
    μB a (mulA x y) = mulA (μB a x) y + μB (μA x a) y := h.2.2.2 a x y

/-- Swapping `(A, mulA, μA)` and `(B, mulB, μB)` preserves `LinearMap.IsCommAssocMatchedPair`. -/
theorem IsCommAssocMatchedPair.symm {mulA : A →ₗ[R] A →ₗ[R] A} {mulB : B →ₗ[R] B →ₗ[R] B}
    {μA : A →ₗ[R] Module.End R B} {μB : B →ₗ[R] Module.End R A}
    (h : IsCommAssocMatchedPair mulA mulB μA μB) :
    IsCommAssocMatchedPair mulB mulA μB μA :=
  ⟨h.rep_right, h.rep_left, h.compat_right, h.compat_left⟩

/-- Trivial zero actions always form a matched pair of commutative associative algebras. -/
theorem isCommAssocMatchedPair_zero (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B) :
    IsCommAssocMatchedPair mulA mulB 0 0 :=
  ⟨isCommAssocRep_zero mulA, isCommAssocRep_zero mulB, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Matched-pair `R`-bilinear multiplication `A ⋈ B` on `A × B` defined by
`((x, a), (y, b)) ↦ (mulA x y + μB a y + μB b x, mulB a b + μA x b + μA y a)`. -/
@[expose] def matchedPairCommAssocMul (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (μA : A →ₗ[R] Module.End R B) (μB : B →ₗ[R] Module.End R A) :
    (A × B) →ₗ[R] (A × B) →ₗ[R] A × B :=
  LinearMap.mk₂ R
    (fun p₁ p₂ ↦ (mulA p₁.1 p₂.1 + μB p₁.2 p₂.1 + μB p₂.2 p₁.1,
      mulB p₁.2 p₂.2 + μA p₁.1 p₂.2 + μA p₂.1 p₁.2))
    (fun _ _ _ ↦ by ext <;> simp <;> abel) (fun _ _ _ ↦ by ext <;> simp [smul_add])
    (fun _ _ _ ↦ by ext <;> simp <;> abel) (fun _ _ _ ↦ by ext <;> simp [smul_add])

/-- Definitional unfolding of `LinearMap.matchedPairCommAssocMul`. -/
theorem matchedPairCommAssocMul_def (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (μA : A →ₗ[R] Module.End R B) (μB : B →ₗ[R] Module.End R A) :
    matchedPairCommAssocMul mulA mulB μA μB =
      LinearMap.mk₂ R
        (fun p₁ p₂ ↦ (mulA p₁.1 p₂.1 + μB p₁.2 p₂.1 + μB p₂.2 p₁.1,
          mulB p₁.2 p₂.2 + μA p₁.1 p₂.2 + μA p₂.1 p₁.2))
        (fun _ _ _ ↦ by ext <;> simp <;> abel) (fun _ _ _ ↦ by ext <;> simp [smul_add])
        (fun _ _ _ ↦ by ext <;> simp <;> abel) (fun _ _ _ ↦ by ext <;> simp [smul_add]) := rfl

@[simp, grind =] theorem matchedPairCommAssocMul_apply
    (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B)
    (μA : A →ₗ[R] Module.End R B) (μB : B →ₗ[R] Module.End R A) (p₁ p₂ : A × B) :
    matchedPairCommAssocMul mulA mulB μA μB p₁ p₂ =
      (mulA p₁.1 p₂.1 + μB p₁.2 p₂.1 + μB p₂.2 p₁.1,
        mulB p₁.2 p₂.2 + μA p₁.1 p₂.2 + μA p₂.1 p₁.2) := rfl

/-- With trivial mutual actions `μA = 0` and `μB = 0`, `matchedPairCommAssocMul` reduces to
`prodCommAssocMul`. -/
theorem matchedPairCommAssocMul_zero_zero
    (mulA : A →ₗ[R] A →ₗ[R] A) (mulB : B →ₗ[R] B →ₗ[R] B) :
    matchedPairCommAssocMul mulA mulB 0 0 = prodCommAssocMul mulA mulB := by ext <;> simp

/-- When `mulB = 0` and `μB = 0`, `matchedPairCommAssocMul` reduces to `semidirectCommAssocMul`. -/
theorem matchedPairCommAssocMul_zero_right
    (mulA : A →ₗ[R] A →ₗ[R] A) (μA : A →ₗ[R] Module.End R B) :
    matchedPairCommAssocMul mulA 0 μA 0 = semidirectCommAssocMul mulA μA := by ext <;> simp

private lemma matchedPairCommAssocMul_assoc_fst
    {mulA : A →ₗ[R] A →ₗ[R] A} {mulB : B →ₗ[R] B →ₗ[R] B}
    {μA : A →ₗ[R] Module.End R B} {μB : B →ₗ[R] Module.End R A}
    (hA : mulA.IsCommAssocMul) (hB : mulB.IsCommAssocMul)
    (hmp : IsCommAssocMatchedPair mulA mulB μA μB) (p₁ p₂ p₃ : A × B) :
    (matchedPairCommAssocMul mulA mulB μA μB
      (matchedPairCommAssocMul mulA mulB μA μB p₁ p₂) p₃).1 =
    (matchedPairCommAssocMul mulA mulB μA μB p₁
      (matchedPairCommAssocMul mulA mulB μA μB p₂ p₃)).1 := by
  rcases p₁ with ⟨x, a⟩; rcases p₂ with ⟨y, b⟩; rcases p₃ with ⟨z, c⟩
  simp only [matchedPairCommAssocMul_apply, map_add, LinearMap.add_apply]
  have h9 : μB c (μB b x) = μB (mulB b c) x := by
    rw [← hmp.rep_right.map_mul_apply c b x, hB.comm c b]
  have h7 : μB c (mulA x y) = mulA x (μB c y) + μB (μA y c) x := by
    rw [hA.comm x y, hmp.compat_right c y x, hA.comm (μB c y) x]
  have h35 : mulA (μB b x) z = mulA x (μB b z) + μB (μA z b) x - μB (μA x b) z :=
    eq_sub_of_add_eq <| by
      rw [← hmp.compat_right b x z, hA.comm x z, hmp.compat_right b z x, hA.comm (μB b z) x]
  rw [hA.assoc x y z, hmp.rep_right.map_mul_apply a b z, hmp.rep_right.comm_apply hB c a y,
    h9, h7, hmp.compat_right a y z, h35]
  abel

/-- If `(A, B, μA, μB)` is a matched pair of commutative associative algebras, then
`matchedPairCommAssocMul mulA mulB μA μB` is commutative and associative on `A × B`. -/
theorem IsCommAssocMatchedPair.isCommAssocMul_matchedPairCommAssocMul
    {mulA : A →ₗ[R] A →ₗ[R] A} {mulB : B →ₗ[R] B →ₗ[R] B}
    {μA : A →ₗ[R] Module.End R B} {μB : B →ₗ[R] Module.End R A}
    (hA : mulA.IsCommAssocMul) (hB : mulB.IsCommAssocMul)
    (hmp : IsCommAssocMatchedPair mulA mulB μA μB) :
    (matchedPairCommAssocMul mulA mulB μA μB).IsCommAssocMul := by
  have hswap : ∀ q₁ q₂ : A × B,
      (matchedPairCommAssocMul mulA mulB μA μB q₁ q₂).swap =
        matchedPairCommAssocMul mulB mulA μB μA q₁.swap q₂.swap := fun _ _ ↦ rfl
  refine ⟨fun p₁ p₂ ↦ Prod.ext ?_ ?_, fun p₁ p₂ p₃ ↦ Prod.ext
    (matchedPairCommAssocMul_assoc_fst hA hB hmp p₁ p₂ p₃) ?_⟩
  · simp only [matchedPairCommAssocMul_apply, hA.comm p₁.1 p₂.1]; abel
  · simp only [matchedPairCommAssocMul_apply, hB.comm p₁.2 p₂.2]; abel
  · change ((matchedPairCommAssocMul mulA mulB μA μB
        (matchedPairCommAssocMul mulA mulB μA μB p₁ p₂) p₃).swap).1 =
      ((matchedPairCommAssocMul mulA mulB μA μB p₁
        (matchedPairCommAssocMul mulA mulB μA μB p₂ p₃)).swap).1
    rw [hswap, hswap, hswap, hswap]
    exact matchedPairCommAssocMul_assoc_fst hB hA hmp.symm p₁.swap p₂.swap p₃.swap

/-- Given commutative associative multiplications `mulA` on `A` and `mulB` on `B`, the bilinear
operation `matchedPairCommAssocMul mulA mulB μA μB` on `A × B` is commutative and associative if
and only if `(A, B, μA, μB)` is a matched pair of commutative associative algebras. -/
theorem isCommAssocMul_matchedPairCommAssocMul_iff
    {mulA : A →ₗ[R] A →ₗ[R] A} {mulB : B →ₗ[R] B →ₗ[R] B}
    {μA : A →ₗ[R] Module.End R B} {μB : B →ₗ[R] Module.End R A}
    (hA : mulA.IsCommAssocMul) (hB : mulB.IsCommAssocMul) :
    (matchedPairCommAssocMul mulA mulB μA μB).IsCommAssocMul ↔
      IsCommAssocMatchedPair mulA mulB μA μB := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_, fun a b ↦ ?_, fun x a b ↦ ?_, fun a x y ↦ ?_⟩,
    fun hmp ↦ hmp.isCommAssocMul_matchedPairCommAssocMul hA hB⟩
  · ext c; simpa using congrArg Prod.snd (h.assoc (x, 0) (y, 0) (0, c))
  · ext z; simpa using congrArg Prod.fst (h.assoc (0, a) (0, b) (z, 0))
  · have hx := congrArg Prod.snd (h.assoc (0, b) (0, a) (x, 0))
    simp only [matchedPairCommAssocMul_apply, map_zero, LinearMap.zero_apply,
      add_zero, zero_add] at hx
    rw [hB.comm a b, hx, hB.comm (μA x a) b]
  · have ha := congrArg Prod.fst (h.assoc (y, 0) (x, 0) (0, a))
    simp only [matchedPairCommAssocMul_apply, map_zero, LinearMap.zero_apply,
      add_zero, zero_add] at ha
    rw [hA.comm x y, ha, hA.comm (μB a x) y]

end CommAssocMatchedPair

end LinearMap

/-! ### 4. Dual tensor evaluation pairing -/

namespace TensorProduct

section EvalPair
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Bilinear evaluation pairing `Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] (A ⊗[R] A →ₗ[R] R)`
sending `ξ`, `η`, and `x ⊗ₜ y` to `ξ x * η y`. -/
@[expose] def evalPair₂ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] (A ⊗[R] A →ₗ[R] R) :=
  LinearMap.mk₂ R (fun ξ η ↦ TensorProduct.lift ((LinearMap.mul R R).compl₁₂ ξ η))
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mul_left_comm])

/-- Definitional unfolding of `TensorProduct.evalPair₂`. -/
theorem evalPair₂_def :
    evalPair₂ (R := R) (A := A) =
      LinearMap.mk₂ R (fun ξ η ↦ TensorProduct.lift ((LinearMap.mul R R).compl₁₂ ξ η))
        (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp)
        (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mul_assoc])
        (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mul_add])
        (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mul_left_comm]) := rfl

@[simp, grind =] theorem evalPair₂_tmul (ξ η : Module.Dual R A) (x y : A) :
    evalPair₂ ξ η (x ⊗ₜ[R] y) = ξ x * η y := rfl

/-- Pairing `ξ` and `η` against `TensorProduct.comm R A A t` swaps `ξ` and `η`. -/
@[grind =] theorem evalPair₂_comm (ξ η : Module.Dual R A) (t : A ⊗[R] A) :
    evalPair₂ ξ η (TensorProduct.comm R A A t) = evalPair₂ η ξ t :=
  TensorProduct.inductionOn t (fun _ _ ↦ by simp [mul_comm])
    (fun _ _ hu hv ↦ by simp [map_add, hu, hv])

/-- Pairing `ξ` and `η` against `f.rTensor A t` pulls `ξ` back along `f`. -/
@[grind =] theorem evalPair₂_rTensor (f : A →ₗ[R] A) (ξ η : Module.Dual R A) (t : A ⊗[R] A) :
    evalPair₂ ξ η (f.rTensor A t) = evalPair₂ (ξ ∘ₗ f) η t :=
  TensorProduct.inductionOn t (fun _ _ ↦ rfl) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])

/-- Pairing `ξ` and `η` against `f.lTensor A t` pulls `η` back along `f`. -/
@[grind =] theorem evalPair₂_lTensor (f : A →ₗ[R] A) (ξ η : Module.Dual R A) (t : A ⊗[R] A) :
    evalPair₂ ξ η (f.lTensor A t) = evalPair₂ ξ (η ∘ₗ f) t :=
  TensorProduct.inductionOn t (fun _ _ ↦ rfl) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])

/-- Over a free `R`-module `A`, the pure dual pairings `evalPair₂ ξ η` separate points of
`A ⊗[R] A`. -/
theorem ext_of_evalPair₂ [Module.Free R A] {t₁ t₂ : A ⊗[R] A}
    (h : ∀ ξ η : Module.Dual R A, evalPair₂ ξ η t₁ = evalPair₂ ξ η t₂) : t₁ = t₂ := by
  let b := Module.Free.chooseBasis R A
  have hcoord : ∀ i j, (b.tensorProduct b).coord (i, j) = evalPair₂ (b.coord i) (b.coord j) :=
    fun i j ↦ TensorProduct.ext' fun x y ↦ by simp [Module.Basis.coord_apply, mul_comm]
  refine (b.tensorProduct b).ext_elem fun ⟨i, j⟩ ↦ ?_
  change (b.tensorProduct b).coord (i, j) t₁ = (b.tensorProduct b).coord (i, j) t₂
  rw [hcoord i j, h]

end EvalPair

end TensorProduct

/-! ### 5. Cocommutative coassociative coalgebras and commutative infinitesimal bialgebras -/

namespace LinearMap

section CoalgebraAndBialgebra
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private def evalPair₃Assoc (ξ η ζ : Module.Dual R A) : A ⊗[R] (A ⊗[R] A) →ₗ[R] R :=
  TensorProduct.lift ((LinearMap.mul R R).compl₁₂ ξ (TensorProduct.evalPair₂ η ζ))

private lemma ext_of_evalPair₃Assoc [Module.Free R A] {w₁ w₂ : A ⊗[R] (A ⊗[R] A)}
    (h : ∀ ξ η ζ : Module.Dual R A, evalPair₃Assoc ξ η ζ w₁ = evalPair₃Assoc ξ η ζ w₂) :
    w₁ = w₂ := by
  let b := Module.Free.chooseBasis R A
  let b₂ := b.tensorProduct b
  let b₃ := b.tensorProduct b₂
  have hcoord₂ : ∀ j k, b₂.coord (j, k) = TensorProduct.evalPair₂ (b.coord j) (b.coord k) :=
    fun j k ↦ TensorProduct.ext' fun x y ↦ by simp [b₂, Module.Basis.coord_apply, mul_comm]
  have hcoord₃ : ∀ i j k,
      b₃.coord (i, (j, k)) = evalPair₃Assoc (b.coord i) (b.coord j) (b.coord k) :=
    fun i j k ↦ TensorProduct.ext' fun x t ↦ by
      simp [b₃, evalPair₃Assoc, Module.Basis.coord_apply, mul_comm, ← hcoord₂ j k]
  refine b₃.ext_elem fun ⟨i, j, k⟩ ↦ ?_
  change b₃.coord (i, (j, k)) w₁ = b₃.coord (i, (j, k)) w₂
  rw [hcoord₃ i j k, h]

/-- A linear map `Δ : A →ₗ[R] A ⊗[R] A` defines a cocommutative coassociative coalgebra on `A` if
`TensorProduct.comm R A A (Δ x) = Δ x` for all `x : A` and `Δ` is coassociative. -/
@[expose] def IsCocommCoassocCoalgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  (∀ x : A, TensorProduct.comm R A A (Δ x) = Δ x) ∧ InfinitesimalBialgebra.IsCoassociativeComul Δ

/-- Definitional unfolding of `LinearMap.IsCocommCoassocCoalgebra`. -/
theorem isCocommCoassocCoalgebra_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsCocommCoassocCoalgebra Δ =
      ((∀ x : A, TensorProduct.comm R A A (Δ x) = Δ x) ∧
        InfinitesimalBialgebra.IsCoassociativeComul Δ) := rfl

/-- Characterization of `LinearMap.IsCocommCoassocCoalgebra`. -/
theorem isCocommCoassocCoalgebra_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsCocommCoassocCoalgebra Δ ↔
      (∀ x : A, TensorProduct.comm R A A (Δ x) = Δ x) ∧
        InfinitesimalBialgebra.IsCoassociativeComul Δ := Iff.rfl

/-- Cocommutativity `TensorProduct.comm R A A (Δ x) = Δ x` from `IsCocommCoassocCoalgebra`. -/
theorem IsCocommCoassocCoalgebra.cocomm {Δ : A →ₗ[R] A ⊗[R] A}
    (hΔ : IsCocommCoassocCoalgebra Δ) (x : A) : TensorProduct.comm R A A (Δ x) = Δ x := hΔ.1 x

/-- Coassociativity `InfinitesimalBialgebra.IsCoassociativeComul Δ` from
`IsCocommCoassocCoalgebra`. -/
theorem IsCocommCoassocCoalgebra.coassoc {Δ : A →ₗ[R] A ⊗[R] A}
    (hΔ : IsCocommCoassocCoalgebra Δ) : InfinitesimalBialgebra.IsCoassociativeComul Δ := hΔ.2

/-- The zero map `0 : A →ₗ[R] A ⊗[R] A` defines a cocommutative coassociative coalgebra. -/
theorem isCocommCoassocCoalgebra_zero : IsCocommCoassocCoalgebra (0 : A →ₗ[R] A ⊗[R] A) :=
  ⟨fun _ ↦ by simp, InfinitesimalBialgebra.isCoassociativeComul_zero⟩

/-- Negating `Δ : A →ₗ[R] A ⊗[R] A` preserves `LinearMap.IsCocommCoassocCoalgebra`. -/
theorem isCocommCoassocCoalgebra_neg_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsCocommCoassocCoalgebra (-Δ) ↔ IsCocommCoassocCoalgebra Δ := by
  rw [isCocommCoassocCoalgebra_iff, isCocommCoassocCoalgebra_iff,
    InfinitesimalBialgebra.isCoassociativeComul_neg_iff]; simp

/-- Dual `R`-bilinear multiplication `Δ*` on `Module.Dual R A` induced by `Δ : A →ₗ[R] A ⊗[R] A`,
defined by `⟨Δ*(ξ, η), x⟩ = evalPair₂ ξ η (Δ x)`. -/
@[expose] def dualCommAssocMul (Δ : A →ₗ[R] A ⊗[R] A) :
    Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A :=
  (TensorProduct.evalPair₂ (R := R) (A := A)).compr₂ (Module.Dual.transpose Δ)

/-- Definitional unfolding of `LinearMap.dualCommAssocMul`. -/
theorem dualCommAssocMul_def (Δ : A →ₗ[R] A ⊗[R] A) :
    dualCommAssocMul Δ =
      (TensorProduct.evalPair₂ (R := R) (A := A)).compr₂ (Module.Dual.transpose Δ) := rfl

@[simp, grind =] theorem dualCommAssocMul_apply (Δ : A →ₗ[R] A ⊗[R] A)
    (ξ η : Module.Dual R A) (x : A) :
    dualCommAssocMul Δ ξ η x = TensorProduct.evalPair₂ ξ η (Δ x) := rfl

@[simp, grind =] theorem dualCommAssocMul_zero :
    dualCommAssocMul (0 : A →ₗ[R] A ⊗[R] A) = 0 := by ext; simp

@[simp, grind =] theorem dualCommAssocMul_add (Δ₁ Δ₂ : A →ₗ[R] A ⊗[R] A) :
    dualCommAssocMul (Δ₁ + Δ₂) = dualCommAssocMul Δ₁ + dualCommAssocMul Δ₂ := by ext; simp

@[simp, grind =] theorem dualCommAssocMul_neg (Δ : A →ₗ[R] A ⊗[R] A) :
    dualCommAssocMul (-Δ) = -dualCommAssocMul Δ := by ext; simp

@[simp, grind =] theorem dualCommAssocMul_smul (c : R) (Δ : A →ₗ[R] A ⊗[R] A) :
    dualCommAssocMul (c • Δ) = c • dualCommAssocMul Δ := by ext; simp

private lemma evalPair₂_dualCommAssocMul_left (Δ : A →ₗ[R] A ⊗[R] A)
    (ξ η ζ : Module.Dual R A) (t : A ⊗[R] A) :
    TensorProduct.evalPair₂ (dualCommAssocMul Δ ξ η) ζ t =
      evalPair₃Assoc ξ η ζ (TensorProduct.assoc R A A A (Δ.rTensor A t)) := by
  have hmap : TensorProduct.evalPair₂ (dualCommAssocMul Δ ξ η) ζ =
      evalPair₃Assoc ξ η ζ ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A := by
    refine TensorProduct.ext' fun a b ↦ ?_
    have inner : LinearMap.mulRight R (ζ b) ∘ₗ TensorProduct.evalPair₂ ξ η =
        evalPair₃Assoc ξ η ζ ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
          (TensorProduct.mk R (A ⊗[R] A) A).flip b :=
      TensorProduct.ext' fun u v ↦ by simp [evalPair₃Assoc, mul_assoc]
    exact DFunLike.congr_fun inner (Δ a)
  exact DFunLike.congr_fun hmap t

private lemma evalPair₂_dualCommAssocMul_right (Δ : A →ₗ[R] A ⊗[R] A)
    (ξ η ζ : Module.Dual R A) (t : A ⊗[R] A) :
    TensorProduct.evalPair₂ ξ (dualCommAssocMul Δ η ζ) t =
      evalPair₃Assoc ξ η ζ (Δ.lTensor A t) := by
  have hmap : TensorProduct.evalPair₂ ξ (dualCommAssocMul Δ η ζ) =
      evalPair₃Assoc ξ η ζ ∘ₗ Δ.lTensor A := TensorProduct.ext' fun _ _ ↦ rfl
  exact DFunLike.congr_fun hmap t

/-- Any cocommutative coassociative coalgebra `(A, Δ)` induces a commutative associative
multiplication `dualCommAssocMul Δ` on `Module.Dual R A`. -/
theorem IsCocommCoassocCoalgebra.isCommAssocMul_dualCommAssocMul {Δ : A →ₗ[R] A ⊗[R] A}
    (hΔ : IsCocommCoassocCoalgebra Δ) : (dualCommAssocMul Δ).IsCommAssocMul := by
  refine ⟨fun ξ η ↦ ?_, fun ξ η ζ ↦ ?_⟩
  · ext x
    rw [dualCommAssocMul_apply, dualCommAssocMul_apply, ← TensorProduct.evalPair₂_comm,
      hΔ.cocomm x]
  · ext x
    rw [dualCommAssocMul_apply, evalPair₂_dualCommAssocMul_left, dualCommAssocMul_apply,
      evalPair₂_dualCommAssocMul_right, hΔ.coassoc.apply x]

/-- Over a free `R`-module `A`, `(A, Δ)` is a cocommutative coassociative coalgebra if and only if
the dual multiplication `dualCommAssocMul Δ` on `Module.Dual R A` is commutative and associative. -/
theorem isCocommCoassocCoalgebra_iff_dualCommAssocMul [Module.Free R A]
    {Δ : A →ₗ[R] A ⊗[R] A} :
    IsCocommCoassocCoalgebra Δ ↔ (dualCommAssocMul Δ).IsCommAssocMul := by
  refine ⟨IsCocommCoassocCoalgebra.isCommAssocMul_dualCommAssocMul, fun h ↦ ⟨fun x ↦ ?_, ?_⟩⟩
  · refine TensorProduct.ext_of_evalPair₂ fun ξ η ↦ ?_
    rw [TensorProduct.evalPair₂_comm, ← dualCommAssocMul_apply, ← dualCommAssocMul_apply,
      h.comm η ξ]
  · rw [InfinitesimalBialgebra.isCoassociativeComul_iff]
    ext x
    refine ext_of_evalPair₃Assoc fun ξ η ζ ↦ ?_
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← evalPair₂_dualCommAssocMul_left,
      ← evalPair₂_dualCommAssocMul_right, ← dualCommAssocMul_apply] using
      DFunLike.congr_fun (h.assoc ξ η ζ) x

/-- Over a free `R`-module `A`, if `mulDual` on `Module.Dual R A` satisfies
`⟨mulDual ξ η, x⟩ = evalPair₂ ξ η (Δ x)` for all `ξ, η` and `x`, then `(A, Δ)` is a cocommutative
coassociative coalgebra if and only if `mulDual` is commutative and associative. -/
theorem isCocommCoassocCoalgebra_iff_of_dual [Module.Free R A]
    {Δ : A →ₗ[R] A ⊗[R] A}
    {mulDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    (hmulDual : ∀ (ξ η : Module.Dual R A) (x : A),
      mulDual ξ η x = TensorProduct.evalPair₂ ξ η (Δ x)) :
    IsCocommCoassocCoalgebra Δ ↔ mulDual.IsCommAssocMul := by
  have heq : mulDual = dualCommAssocMul Δ := by ext ξ η x; exact hmulDual ξ η x
  rw [heq, isCocommCoassocCoalgebra_iff_dualCommAssocMul]

/-- A triple `(A, mul, Δ)` is a commutative and cocommutative infinitesimal bialgebra over `R` if
`mul` is commutative and associative, `Δ` is cocommutative and coassociative, and
`Δ (mul x y) = (mul x).rTensor A (Δ y) + (mul y).lTensor A (Δ x)` holds for all `x, y : A`. -/
@[expose] def IsCommInfinitesimalBialgebra (mul : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A) :
    Prop :=
  mul.IsCommAssocMul ∧ IsCocommCoassocCoalgebra Δ ∧
    ∀ x y : A, Δ (mul x y) = (mul x).rTensor A (Δ y) + (mul y).lTensor A (Δ x)

/-- Definitional unfolding of `LinearMap.IsCommInfinitesimalBialgebra`. -/
theorem isCommInfinitesimalBialgebra_def (mul : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A) :
    IsCommInfinitesimalBialgebra mul Δ =
      (mul.IsCommAssocMul ∧ IsCocommCoassocCoalgebra Δ ∧
        ∀ x y : A, Δ (mul x y) = (mul x).rTensor A (Δ y) + (mul y).lTensor A (Δ x)) := rfl

/-- Characterization of `LinearMap.IsCommInfinitesimalBialgebra`. -/
theorem isCommInfinitesimalBialgebra_iff
    (mul : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A) :
    IsCommInfinitesimalBialgebra mul Δ ↔
      mul.IsCommAssocMul ∧ IsCocommCoassocCoalgebra Δ ∧
        ∀ x y : A, Δ (mul x y) = (mul x).rTensor A (Δ y) + (mul y).lTensor A (Δ x) := Iff.rfl

/-- Underlying `IsCommAssocMul` from `IsCommInfinitesimalBialgebra`. -/
theorem IsCommInfinitesimalBialgebra.isCommAssocMul
    {mul : A →ₗ[R] A →ₗ[R] A} {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsCommInfinitesimalBialgebra mul Δ) : mul.IsCommAssocMul := h.1

/-- Underlying `IsCocommCoassocCoalgebra` from `IsCommInfinitesimalBialgebra`. -/
theorem IsCommInfinitesimalBialgebra.isCocommCoassocCoalgebra
    {mul : A →ₗ[R] A →ₗ[R] A} {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsCommInfinitesimalBialgebra mul Δ) : IsCocommCoassocCoalgebra Δ := h.2.1

/-- Infinitesimal derivation compatibility of `Δ` with `mul` from `IsCommInfinitesimalBialgebra`. -/
theorem IsCommInfinitesimalBialgebra.comul_mul
    {mul : A →ₗ[R] A →ₗ[R] A} {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsCommInfinitesimalBialgebra mul Δ) (x y : A) :
    Δ (mul x y) = (mul x).rTensor A (Δ y) + (mul y).lTensor A (Δ x) := h.2.2 x y

/-- Any commutative associative multiplication `mul` forms a commutative and cocommutative
infinitesimal bialgebra with the zero coproduct `0`. -/
theorem IsCommAssocMul.isCommInfinitesimalBialgebra_zero {mul : A →ₗ[R] A →ₗ[R] A}
    (hmul : mul.IsCommAssocMul) : IsCommInfinitesimalBialgebra mul 0 :=
  ⟨hmul, isCocommCoassocCoalgebra_zero, fun _ _ ↦ by simp⟩

/-- Any cocommutative coassociative coalgebra `(A, Δ)` forms a commutative and cocommutative
infinitesimal bialgebra with the zero multiplication `0`. -/
theorem IsCocommCoassocCoalgebra.isCommInfinitesimalBialgebra_zero {Δ : A →ₗ[R] A ⊗[R] A}
    (hΔ : IsCocommCoassocCoalgebra Δ) : IsCommInfinitesimalBialgebra 0 Δ :=
  ⟨isCommAssocMul_zero, hΔ, fun _ _ ↦ by simp⟩

/-- Coadjoint action `-L* : Module.Dual R A →ₗ[R] Module.End R A` of a dual multiplication
`mulDual` transferred from `Module.Dual R (Module.Dual R A)` onto a reflexive module `A` via
`Module.evalEquiv R A`. -/
@[expose] noncomputable def evalCommAssocCoadjoint [Module.IsReflexive R A]
    (mulDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    Module.Dual R A →ₗ[R] Module.End R A :=
  (Module.evalEquiv R A).symm.conj.toLinearMap ∘ₗ commAssocCoadjoint mulDual

/-- Definitional unfolding of `LinearMap.evalCommAssocCoadjoint`. -/
theorem evalCommAssocCoadjoint_def [Module.IsReflexive R A]
    (mulDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    evalCommAssocCoadjoint mulDual =
      (Module.evalEquiv R A).symm.conj.toLinearMap ∘ₗ commAssocCoadjoint mulDual := rfl

@[simp, grind =] theorem pair_evalCommAssocCoadjoint [Module.IsReflexive R A]
    (mulDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (ξ η : Module.Dual R A) (x : A) :
    η (evalCommAssocCoadjoint mulDual ξ x) = mulDual ξ η x := by
  simp [evalCommAssocCoadjoint_def, LinearEquiv.conj_apply]

variable (R) in
private lemma eq_of_forall_dual_apply_eq [Module.IsReflexive R A] {x₁ x₂ : A}
    (h : ∀ η : Module.Dual R A, η x₁ = η x₂) : x₁ = x₂ :=
  (Module.evalEquiv R A).injective (LinearMap.ext h)

@[simp, grind =] theorem evalCommAssocCoadjoint_zero [Module.IsReflexive R A] :
    evalCommAssocCoadjoint
      (0 : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) = 0 := by
  ext ξ x; exact eq_of_forall_dual_apply_eq R fun η ↦ by simp

@[simp, grind =] theorem evalCommAssocCoadjoint_add [Module.IsReflexive R A]
    (m₁ m₂ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    evalCommAssocCoadjoint (m₁ + m₂) = evalCommAssocCoadjoint m₁ + evalCommAssocCoadjoint m₂ := by
  ext ξ x; exact eq_of_forall_dual_apply_eq R fun η ↦ by simp

@[simp, grind =] theorem evalCommAssocCoadjoint_neg [Module.IsReflexive R A]
    (mulDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    evalCommAssocCoadjoint (-mulDual) = -evalCommAssocCoadjoint mulDual := by
  ext ξ x; exact eq_of_forall_dual_apply_eq R fun η ↦ by simp

@[simp, grind =] theorem evalCommAssocCoadjoint_smul [Module.IsReflexive R A]
    (c : R) (mulDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    evalCommAssocCoadjoint (c • mulDual) = c • evalCommAssocCoadjoint mulDual := by
  ext ξ x; exact eq_of_forall_dual_apply_eq R fun η ↦ by simp

/-- When `mulDual` is a commutative associative multiplication on `Module.Dual R A` and `A` is
reflexive, `evalCommAssocCoadjoint mulDual` is a representation of `(Module.Dual R A, mulDual)` on
`A`. -/
theorem IsCommAssocMul.isCommAssocRep_evalCommAssocCoadjoint [Module.IsReflexive R A]
    {mulDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    (hmulDual : mulDual.IsCommAssocMul) :
    IsCommAssocRep mulDual (evalCommAssocCoadjoint mulDual) :=
  hmulDual.isCommAssocRep_coadjoint.conj (Module.evalEquiv R A).symm

private lemma commAssocCoadjoint_eq_comp (mul : A →ₗ[R] A →ₗ[R] A)
    (x : A) (ξ : Module.Dual R A) : commAssocCoadjoint mul x ξ = ξ ∘ₗ mul x := by ext z; simp

private lemma evalPair₂_comul_mul_rhs (mul : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A)
    (x y : A) (ξ η : Module.Dual R A) :
    TensorProduct.evalPair₂ ξ η ((mul x).rTensor A (Δ y) + (mul y).lTensor A (Δ x)) =
      dualCommAssocMul Δ (commAssocCoadjoint mul x ξ) η y +
        dualCommAssocMul Δ ξ (commAssocCoadjoint mul y η) x := by
  rw [map_add, TensorProduct.evalPair₂_rTensor, TensorProduct.evalPair₂_lTensor,
    ← commAssocCoadjoint_eq_comp, ← commAssocCoadjoint_eq_comp]; rfl

/-- Over a finitely generated free `R`-module `A`, given a commutative associative multiplication
`mul` on `A` and a cocommutative coassociative coproduct `Δ` on `A`, `(A, mul, Δ)` is a commutative
and cocommutative infinitesimal bialgebra if and only if
`(A, Module.Dual R A, commAssocCoadjoint mul, evalCommAssocCoadjoint (dualCommAssocMul Δ))` is a
matched pair of commutative associative algebras. -/
theorem isCommInfinitesimalBialgebra_iff_isCommAssocMatchedPair
    [Module.Free R A] [Module.Finite R A]
    {mul : A →ₗ[R] A →ₗ[R] A} {Δ : A →ₗ[R] A ⊗[R] A}
    (hmul : mul.IsCommAssocMul) (hΔ : IsCocommCoassocCoalgebra Δ) :
    IsCommInfinitesimalBialgebra mul Δ ↔
      IsCommAssocMatchedPair mul (dualCommAssocMul Δ) (commAssocCoadjoint mul)
        (evalCommAssocCoadjoint (dualCommAssocMul Δ)) := by
  have hmulB : (dualCommAssocMul Δ).IsCommAssocMul := hΔ.isCommAssocMul_dualCommAssocMul
  have hterm : ∀ (x y : A) (ξ η : Module.Dual R A),
      η (mul (evalCommAssocCoadjoint (dualCommAssocMul Δ) ξ x) y) =
        dualCommAssocMul Δ ξ (commAssocCoadjoint mul y η) x := fun x y ξ η ↦ by
    rw [hmul.comm (evalCommAssocCoadjoint (dualCommAssocMul Δ) ξ x) y, ← commAssocCoadjoint_apply,
      pair_evalCommAssocCoadjoint]
  refine ⟨fun hbi ↦ ⟨hmul.isCommAssocRep_coadjoint, hmulB.isCommAssocRep_evalCommAssocCoadjoint,
    fun x ξ η ↦ ?_, fun ξ x y ↦ ?_⟩, fun hmp ↦ ⟨hmul, hΔ, fun x y ↦ ?_⟩⟩
  · ext y
    simp only [LinearMap.add_apply, commAssocCoadjoint_apply, dualCommAssocMul_apply, hterm x y ξ η]
    rw [hbi.comul_mul x y, evalPair₂_comul_mul_rhs]; rfl
  · refine eq_of_forall_dual_apply_eq R fun η ↦ ?_
    simp only [map_add, pair_evalCommAssocCoadjoint, dualCommAssocMul_apply, hterm x y ξ η]
    rw [hbi.comul_mul x y, evalPair₂_comul_mul_rhs, dualCommAssocMul_apply, dualCommAssocMul_apply,
      add_comm]
  · refine TensorProduct.ext_of_evalPair₂ fun ξ η ↦ ?_
    have hxy := DFunLike.congr_fun (hmp.compat_left x ξ η) y
    simp only [LinearMap.add_apply, commAssocCoadjoint_apply, dualCommAssocMul_apply,
      hterm x y ξ η] at hxy
    rw [evalPair₂_comul_mul_rhs]; exact hxy

/-- Variant of `LinearMap.isCommInfinitesimalBialgebra_iff_isCommAssocMatchedPair` for any dual
multiplication `mulDual` satisfying `⟨mulDual ξ η, x⟩ = evalPair₂ ξ η (Δ x)`. -/
theorem isCommInfinitesimalBialgebra_iff_isCommAssocMatchedPair_of_dual
    [Module.Free R A] [Module.Finite R A]
    {mul : A →ₗ[R] A →ₗ[R] A} {Δ : A →ₗ[R] A ⊗[R] A}
    {mulDual : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    (hmul : mul.IsCommAssocMul) (hΔ : IsCocommCoassocCoalgebra Δ)
    (hmulDual : ∀ (ξ η : Module.Dual R A) (x : A),
      mulDual ξ η x = TensorProduct.evalPair₂ ξ η (Δ x)) :
    IsCommInfinitesimalBialgebra mul Δ ↔
      IsCommAssocMatchedPair mul mulDual (commAssocCoadjoint mul)
        (evalCommAssocCoadjoint mulDual) := by
  have heq : mulDual = dualCommAssocMul Δ := by ext ξ η x; exact hmulDual ξ η x
  rw [heq, isCommInfinitesimalBialgebra_iff_isCommAssocMatchedPair hmul hΔ]

end CoalgebraAndBialgebra

section JoniRotaBridge
variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- On a nonunital commutative `R`-algebra `A`, `IsCommInfinitesimalBialgebra (LinearMap.mul R A) Δ`
holds if and only if `Δ` is cocommutative and satisfies
`InfinitesimalBialgebra.IsJoniRotaInfinitesimalBialgebra Δ`. -/
theorem isCommInfinitesimalBialgebra_mul_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsCommInfinitesimalBialgebra (LinearMap.mul R A) Δ ↔
      (∀ x : A, TensorProduct.comm R A A (Δ x) = Δ x) ∧
        InfinitesimalBialgebra.IsJoniRotaInfinitesimalBialgebra Δ := by
  have hl : ∀ x : A, LinearMap.mul R A x = LinearMap.mulLeft R x := fun _ ↦ rfl
  have hr : ∀ y : A, LinearMap.mul R A y = LinearMap.mulRight R y :=
    fun y ↦ LinearMap.ext fun x ↦ mul_comm y x
  refine ⟨fun ⟨_, ⟨hcocomm, hcoassoc⟩, hder⟩ ↦ ⟨hcocomm, hcoassoc, fun a b ↦ ?_⟩,
    fun ⟨hcocomm, hcoassoc, hder⟩ ↦ ⟨isCommAssocMul_mul, ⟨hcocomm, hcoassoc⟩, fun a b ↦ ?_⟩⟩
  · simpa only [LinearMap.mul_apply', hl a, hr b, LinearMap.mulLeft_apply] using hder a b
  · simpa only [LinearMap.mul_apply', hl a, hr b, LinearMap.mulLeft_apply] using hder a b

/-- Any commutative and cocommutative infinitesimal bialgebra structure on `(A, LinearMap.mul R A)`
is a Joni–Rota infinitesimal bialgebra. -/
theorem IsCommInfinitesimalBialgebra.isJoniRotaInfinitesimalBialgebra {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsCommInfinitesimalBialgebra (LinearMap.mul R A) Δ) :
    InfinitesimalBialgebra.IsJoniRotaInfinitesimalBialgebra Δ :=
  ((isCommInfinitesimalBialgebra_mul_iff Δ).mp h).2

end JoniRotaBridge

/-! ### 6. Sign-sharpness and non-vacuity witnesses -/

section Witnesses

/-- Unnegated `commAssocDualMap` (`μ*`) fails to be a representation of `(ℚ, LinearMap.mul ℚ ℚ)` for
the adjoint representation `μ = commAssocAdjoint (LinearMap.mul ℚ ℚ)`, witnessing the necessity of
the minus sign in `-commAssocDualMap μ`. -/
theorem not_isCommAssocRep_commAssocDualMap_mul :
    ¬ IsCommAssocRep (LinearMap.mul ℚ ℚ)
        (commAssocDualMap (commAssocAdjoint (LinearMap.mul ℚ ℚ))) := by
  intro h
  have h11 := DFunLike.congr_fun (DFunLike.congr_fun (h 1 1) LinearMap.id) (1 : ℚ)
  simp at h11; linarith

/-- There exist a nonzero commutative associative multiplication `mul` and a nonzero cocommutative
coassociative coproduct `Δ` on the finite-dimensional `ℚ`-vector space `ℚ × ℚ` forming a
commutative and cocommutative infinitesimal bialgebra (and hence a matched pair with its dual). -/
theorem exists_nontrivial_isCommInfinitesimalBialgebra :
    ∃ (mul : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ)
      (Δ : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)),
      mul ≠ 0 ∧ Δ ≠ 0 ∧ IsCommInfinitesimalBialgebra mul Δ ∧
        IsCommAssocMatchedPair mul (dualCommAssocMul Δ) (commAssocCoadjoint mul)
          (evalCommAssocCoadjoint (dualCommAssocMul Δ)) := by
  let mul₀ := LinearMap.mul ℚ ℚ
  let mul : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ :=
    semidirectCommAssocMul mul₀ (commAssocAdjoint mul₀)
  let e₂ : ℚ × ℚ := (0, 1)
  let Δ : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) :=
    LinearMap.toSpanSingleton ℚ _ (e₂ ⊗ₜ[ℚ] e₂) ∘ₗ LinearMap.snd ℚ ℚ ℚ
  have hmul₀ : mul₀.IsCommAssocMul := isCommAssocMul_mul
  have hmul : mul.IsCommAssocMul :=
    hmul₀.isCommAssocRep_adjoint.isCommAssocMul_semidirectCommAssocMul hmul₀
  have hΔe₂ : Δ e₂ = e₂ ⊗ₜ[ℚ] e₂ := by simp [Δ, e₂]
  have hmule₂ : ∀ p : ℚ × ℚ, mul p e₂ = p.1 • e₂ := fun p ↦ by ext <;> simp [mul, mul₀, e₂]
  have hΔ : IsCocommCoassocCoalgebra Δ := by
    refine ⟨fun p ↦ by simp [Δ], ?_⟩
    rw [InfinitesimalBialgebra.isCoassociativeComul_iff]
    exact LinearMap.ext fun p ↦ by simp [Δ, hΔe₂]
  have hbi : IsCommInfinitesimalBialgebra mul Δ := by
    refine ⟨hmul, hΔ, fun p q ↦ ?_⟩
    simp only [Δ, mul, mul₀, semidirectCommAssocMul_apply, commAssocAdjoint_apply,
      LinearMap.mul_apply', LinearMap.comp_apply, LinearMap.snd_apply,
      LinearMap.toSpanSingleton_apply, map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
    change ((p.1 * q.2 + q.1 * p.2) • e₂) ⊗ₜ[ℚ] e₂ =
      q.2 • (mul p e₂ ⊗ₜ[ℚ] e₂) + p.2 • (e₂ ⊗ₜ[ℚ] mul q e₂)
    rw [hmule₂ p, hmule₂ q]
    simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    rw [add_smul, TensorProduct.add_tmul, mul_comm q.2 p.1, mul_comm p.2 q.1]
  have hmul_ne : mul ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Prod.fst (DFunLike.congr_fun (DFunLike.congr_fun h0 (1, 0)) (1, 0))
    simp [mul, mul₀] at h1
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (TensorProduct.evalPair₂ (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ))
      (DFunLike.congr_fun h0 e₂)
    simp [hΔe₂, e₂] at h1
  exact ⟨mul, Δ, hmul_ne, hΔ_ne, hbi,
    (isCommInfinitesimalBialgebra_iff_isCommAssocMatchedPair hmul hΔ).mp hbi⟩

end Witnesses

end LinearMap
