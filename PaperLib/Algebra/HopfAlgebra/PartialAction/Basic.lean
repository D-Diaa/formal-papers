module

public import PaperLib.RingTheory.OreLocalization.HopfModuleAlgebra
public import Mathlib.RingTheory.HopfAlgebra.GroupLike

import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Partial Actions of Bialgebras and Hopf Algebras on Algebras

This module develops the general theory of partial actions, symmetric partial actions, and global
actions of a $k$-bialgebra (or Hopf algebra) $H$ on a $k$-algebra $A$ over an arbitrary commutative
semiring $k$, modeled canonically as $k$-linear maps $\alpha : H \to_k A \to_k A$ (equivalently
$H \otimes_k A \to_k A$).

## Main declarations

- `Bialgebra.partialActionTensorEquiv`: canonical $k$-linear equivalence between
  `H →ₗ[k] A →ₗ[k] A` and `H ⊗[k] A →ₗ[k] A`.
- `Bialgebra.partialActMul`, `Bialgebra.partialActComp`, `Bialgebra.partialActCompSymm`,
  `Bialgebra.partialActMulComp`, `Bialgebra.partialActMulCompSymm`: basis-free tensor contraction
  operators encoding measuring, partial associativity, and symmetry.
- `Bialgebra.IsPartialAction`, `Bialgebra.IsSymmetricPartialAction`, `Bialgebra.IsGlobalAction`:
  partial, symmetric partial, and global $H$-action predicates with `_def`, `_iff`, and
  Sweedler-sum expansion lemmas.
- `Bialgebra.isPartialAction_iff_act_mul_act`,
  `Bialgebra.IsPartialAction.isSymmetricPartialAction_iff_act_act_mul`,
  `Bialgebra.isSymmetricPartialAction_iff_act_act_mul`: equivalence with the combined axioms
  (PA.2') and symmetric (PA.2'').
- `Bialgebra.IsGlobalAction.isSymmetricPartialAction`,
  `Bialgebra.isGlobalAction_iff_isPartialAction_and_act_one`, `Bialgebra.trivialAction`,
  `Bialgebra.actionOfModule`, `Bialgebra.isGlobalAction_actionOfModule_iff`,
  `Bialgebra.IsGlobalAction.toLeftModuleAlgebra`: characterization of global actions and
  bidirectional bridge with `Bialgebra.LeftModuleAlgebra`.
- `Bialgebra.IsPartialAction.compBialgHom`, `Bialgebra.IsSymmetricPartialAction.compBialgHom`,
  `Bialgebra.IsGlobalAction.compBialgHom`: pullback along bialgebra homomorphisms and equivalence
  invariance.
- `IsGroupLikeElem.act_mul`, `IsGroupLikeElem.act_act`, `IsGroupLikeElem.act_act_symm`,
  `Coalgebra.IsSkewPrimitiveElem.act_mul`, `Coalgebra.IsSkewPrimitiveElem.act_act`,
  `Coalgebra.IsSkewPrimitiveElem.act_act_symm`: formulas for group-like and skew-primitive elements.
- `Bialgebra.IsPartialAction.isIdempotentElem_act_one`,
  `Bialgebra.IsPartialAction.act_one_mul_mul_act_one`,
  `Bialgebra.IsPartialAction.act_one_mul_eq_mul_act_one`,
  `Bialgebra.IsPartialAction.act_eq_zero_of_act_one_eq_zero`,
  `Bialgebra.IsPartialAction.act_inv_one_eq_zero_of_act_one_eq_zero`,
  `Bialgebra.IsPartialAction.act_inv_eq_zero_of_act_one_eq_zero`,
  `Bialgebra.IsPartialAction.act_zpow_one_mul_act_zpow_succ_one_eq_zero`: group-like idempotent,
  centrality, and vanishing lemmas, together with Hopf algebra specializations.
- `Bialgebra.zmod2RatPartialAction`, `Bialgebra.upperTriangularRat`,
  `Bialgebra.zmod2UpperTriangularPartialAction`: nontrivial witnesses separating global actions,
  symmetric partial actions, non-symmetric partial actions, and non-partial maps.
-/

@[expose] public section

open scoped Coalgebra TensorProduct

namespace Bialgebra

section TensorCarrier

variable (k H A : Type*) [CommSemiring k] [AddCommMonoid H] [Module k H]
  [AddCommMonoid A] [Module k A]

/-- Canonical $k$-linear equivalence identifying curried candidate actions
$\alpha : H \to_k A \to_k A$ with linear maps $H \otimes_k A \to_k A$. -/
noncomputable def partialActionTensorEquiv :
    (H →ₗ[k] A →ₗ[k] A) ≃ₗ[k] (H ⊗[k] A →ₗ[k] A) :=
  _root_.TensorProduct.lift.equiv (RingHom.id k) H A A

/-- Definitional characterization of `Bialgebra.partialActionTensorEquiv`. -/
theorem partialActionTensorEquiv_def :
    partialActionTensorEquiv k H A = _root_.TensorProduct.lift.equiv (RingHom.id k) H A A := rfl

variable {k H A}

/-- Evaluating `partialActionTensorEquiv` on a pure tensor `h ⊗ₜ a` recovers `α h a`. -/
@[simp, grind =]
theorem partialActionTensorEquiv_apply_tmul (α : H →ₗ[k] A →ₗ[k] A) (h : H) (a : A) :
    partialActionTensorEquiv k H A α (h ⊗ₜ[k] a) = α h a :=
  _root_.TensorProduct.lift.equiv_apply (RingHom.id k) H A A α h a

/-- Evaluating `(partialActionTensorEquiv).symm` at `h` and `a` applies the map to `h ⊗ₜ a`. -/
@[simp, grind =]
theorem partialActionTensorEquiv_symm_apply (f : H ⊗[k] A →ₗ[k] A) (h : H) (a : A) :
    (partialActionTensorEquiv k H A).symm f h a = f (h ⊗ₜ[k] a) :=
  _root_.TensorProduct.lift.equiv_symm_apply (RingHom.id k) H A A f h a

end TensorCarrier

section ContractionMaps

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Algebra k H]
  [Semiring A] [Algebra k A]

/-- The $k$-linear tensor contraction $(H \otimes_k H) \to_k A \to_k A \to_k A$ sending
$h_1 \otimes h_2$ to $(a, b) \mapsto \alpha(h_1)(a) \cdot \alpha(h_2)(b)$. -/
noncomputable def partialActMul (α : H →ₗ[k] A →ₗ[k] A) :
    (H ⊗[k] H) →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun h₁ h₂ ↦ LinearMap.mk₂ k (fun a b ↦ α h₁ a * α h₂ b)
      (fun _ _ _ ↦ by rw [map_add, add_mul]) (fun _ _ _ ↦ by rw [map_smul, smul_mul_assoc])
      (fun _ _ _ ↦ by rw [map_add, mul_add]) (fun _ _ _ ↦ by rw [map_smul, mul_smul_comm]))
    (fun _ _ _ ↦ by ext; simp [add_mul]) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp [mul_add]) (fun _ _ _ ↦ by ext; simp)

/-- Definitional unfolding of `Bialgebra.partialActMul` on pure tensors. -/
theorem partialActMul_def (α : H →ₗ[k] A →ₗ[k] A) (h₁ h₂ : H) (a b : A) :
    partialActMul α (h₁ ⊗ₜ[k] h₂) a b = α h₁ a * α h₂ b := by simp [partialActMul]

/-- Evaluation of `Bialgebra.partialActMul` on a pure tensor `h₁ ⊗ₜ[k] h₂`. -/
@[simp, grind =]
theorem partialActMul_tmul (α : H →ₗ[k] A →ₗ[k] A) (h₁ h₂ : H) (a b : A) :
    partialActMul α (h₁ ⊗ₜ[k] h₂) a b = α h₁ a * α h₂ b :=
  partialActMul_def α h₁ h₂ a b

/-- The $k$-linear tensor contraction $(H \otimes_k H) \to_k H \to_k A \to_k A$ sending
$h_1 \otimes h_2$ to $(g, a) \mapsto \alpha(h_1)(1) \cdot \alpha(h_2 g)(a)$. -/
noncomputable def partialActComp (α : H →ₗ[k] A →ₗ[k] A) :
    (H ⊗[k] H) →ₗ[k] H →ₗ[k] A →ₗ[k] A :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun h₁ h₂ ↦ LinearMap.mk₂ k (fun g a ↦ α h₁ 1 * α (h₂ * g) a)
      (fun _ _ _ ↦ by rw [mul_add, map_add, LinearMap.add_apply, mul_add])
      (fun _ _ _ ↦ by rw [mul_smul_comm, map_smul, LinearMap.smul_apply, mul_smul_comm])
      (fun _ _ _ ↦ by rw [map_add, mul_add]) (fun _ _ _ ↦ by rw [map_smul, mul_smul_comm]))
    (fun _ _ _ ↦ by ext; simp [add_mul]) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp [add_mul, mul_add]) (fun _ _ _ ↦ by ext; simp)

/-- Definitional unfolding of `Bialgebra.partialActComp` on pure tensors. -/
theorem partialActComp_def (α : H →ₗ[k] A →ₗ[k] A) (h₁ h₂ g : H) (a : A) :
    partialActComp α (h₁ ⊗ₜ[k] h₂) g a = α h₁ 1 * α (h₂ * g) a := by simp [partialActComp]

/-- Evaluation of `Bialgebra.partialActComp` on a pure tensor `h₁ ⊗ₜ[k] h₂`. -/
@[simp, grind =]
theorem partialActComp_tmul (α : H →ₗ[k] A →ₗ[k] A) (h₁ h₂ g : H) (a : A) :
    partialActComp α (h₁ ⊗ₜ[k] h₂) g a = α h₁ 1 * α (h₂ * g) a :=
  partialActComp_def α h₁ h₂ g a

/-- The symmetric $k$-linear tensor contraction $(H \otimes_k H) \to_k H \to_k A \to_k A$ sending
$h_1 \otimes h_2$ to $(g, a) \mapsto \alpha(h_1 g)(a) \cdot \alpha(h_2)(1)$. -/
noncomputable def partialActCompSymm (α : H →ₗ[k] A →ₗ[k] A) :
    (H ⊗[k] H) →ₗ[k] H →ₗ[k] A →ₗ[k] A :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun h₁ h₂ ↦ LinearMap.mk₂ k (fun g a ↦ α (h₁ * g) a * α h₂ 1)
      (fun _ _ _ ↦ by rw [mul_add, map_add, LinearMap.add_apply, add_mul])
      (fun _ _ _ ↦ by rw [mul_smul_comm, map_smul, LinearMap.smul_apply, smul_mul_assoc])
      (fun _ _ _ ↦ by rw [map_add, add_mul]) (fun _ _ _ ↦ by rw [map_smul, smul_mul_assoc]))
    (fun _ _ _ ↦ by ext; simp [add_mul]) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp [mul_add]) (fun _ _ _ ↦ by ext; simp)

/-- Definitional unfolding of `Bialgebra.partialActCompSymm` on pure tensors. -/
theorem partialActCompSymm_def (α : H →ₗ[k] A →ₗ[k] A) (h₁ h₂ g : H) (a : A) :
    partialActCompSymm α (h₁ ⊗ₜ[k] h₂) g a = α (h₁ * g) a * α h₂ 1 := by
  simp [partialActCompSymm]

/-- Evaluation of `Bialgebra.partialActCompSymm` on a pure tensor `h₁ ⊗ₜ[k] h₂`. -/
@[simp, grind =]
theorem partialActCompSymm_tmul (α : H →ₗ[k] A →ₗ[k] A) (h₁ h₂ g : H) (a : A) :
    partialActCompSymm α (h₁ ⊗ₜ[k] h₂) g a = α (h₁ * g) a * α h₂ 1 :=
  partialActCompSymm_def α h₁ h₂ g a

/-- The combined $k$-linear tensor contraction $(H \otimes_k H) \to_k A \to_k H \to_k A \to_k A$
sending $h_1 \otimes h_2$ to $(a, g, b) \mapsto \alpha(h_1)(a) \cdot \alpha(h_2 g)(b)$. -/
noncomputable def partialActMulComp (α : H →ₗ[k] A →ₗ[k] A) :
    (H ⊗[k] H) →ₗ[k] A →ₗ[k] H →ₗ[k] A →ₗ[k] A :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun h₁ h₂ ↦ LinearMap.mk₂ k
      (fun a g ↦ LinearMap.mulLeft k (α h₁ a) ∘ₗ α (h₂ * g))
      (fun _ _ _ ↦ by ext; simp [add_mul]) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp [mul_add]) (fun _ _ _ ↦ by ext; simp))
    (fun _ _ _ ↦ by ext; simp [add_mul]) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp [add_mul, mul_add]) (fun _ _ _ ↦ by ext; simp)

/-- Definitional unfolding of `Bialgebra.partialActMulComp` on pure tensors. -/
theorem partialActMulComp_def (α : H →ₗ[k] A →ₗ[k] A) (h₁ h₂ : H) (a : A) (g : H) (b : A) :
    partialActMulComp α (h₁ ⊗ₜ[k] h₂) a g b = α h₁ a * α (h₂ * g) b := by
  simp [partialActMulComp]

/-- Evaluation of `Bialgebra.partialActMulComp` on a pure tensor `h₁ ⊗ₜ[k] h₂`. -/
@[simp, grind =]
theorem partialActMulComp_tmul (α : H →ₗ[k] A →ₗ[k] A) (h₁ h₂ : H) (a : A) (g : H) (b : A) :
    partialActMulComp α (h₁ ⊗ₜ[k] h₂) a g b = α h₁ a * α (h₂ * g) b :=
  partialActMulComp_def α h₁ h₂ a g b

/-- The symmetric combined $k$-linear tensor contraction
$(H \otimes_k H) \to_k H \to_k A \to_k A \to_k A$ sending $h_1 \otimes h_2$ to
$(g, a, b) \mapsto \alpha(h_1 g)(a) \cdot \alpha(h_2)(b)$. -/
noncomputable def partialActMulCompSymm (α : H →ₗ[k] A →ₗ[k] A) :
    (H ⊗[k] H) →ₗ[k] H →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun h₁ h₂ ↦ LinearMap.mk₂ k
      (fun g a ↦ LinearMap.mulLeft k (α (h₁ * g) a) ∘ₗ α h₂)
      (fun _ _ _ ↦ by ext; simp [mul_add, add_mul]) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp [add_mul]) (fun _ _ _ ↦ by ext; simp))
    (fun _ _ _ ↦ by ext; simp [add_mul]) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp [mul_add]) (fun _ _ _ ↦ by ext; simp)

/-- Definitional unfolding of `Bialgebra.partialActMulCompSymm` on pure tensors. -/
theorem partialActMulCompSymm_def (α : H →ₗ[k] A →ₗ[k] A) (h₁ h₂ g : H) (a b : A) :
    partialActMulCompSymm α (h₁ ⊗ₜ[k] h₂) g a b = α (h₁ * g) a * α h₂ b := by
  simp [partialActMulCompSymm]

/-- Evaluation of `Bialgebra.partialActMulCompSymm` on a pure tensor `h₁ ⊗ₜ[k] h₂`. -/
@[simp, grind =]
theorem partialActMulCompSymm_tmul (α : H →ₗ[k] A →ₗ[k] A) (h₁ h₂ g : H) (a b : A) :
    partialActMulCompSymm α (h₁ ⊗ₜ[k] h₂) g a b = α (h₁ * g) a * α h₂ b :=
  partialActMulCompSymm_def α h₁ h₂ g a b

@[simp]
theorem partialActMulComp_one_right (α : H →ₗ[k] A →ₗ[k] A) (z : H ⊗[k] H) (a b : A) :
    partialActMulComp α z a 1 b = partialActMul α z a b := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ => simp
  | add x y hx hy => simp [hx, hy]

@[simp]
theorem partialActMulComp_one_left (α : H →ₗ[k] A →ₗ[k] A) (z : H ⊗[k] H) (g : H) (b : A) :
    partialActMulComp α z 1 g b = partialActComp α z g b := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ => simp
  | add x y hx hy => simp [hx, hy]

@[simp]
theorem partialActMulCompSymm_one_left (α : H →ₗ[k] A →ₗ[k] A) (z : H ⊗[k] H) (a b : A) :
    partialActMulCompSymm α z 1 a b = partialActMul α z a b := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ => simp
  | add x y hx hy => simp [hx, hy]

@[simp]
theorem partialActMulCompSymm_one_right (α : H →ₗ[k] A →ₗ[k] A) (z : H ⊗[k] H) (g : H) (a : A) :
    partialActMulCompSymm α z g a 1 = partialActCompSymm α z g a := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ => simp
  | add x y hx hy => simp [hx, hy]

end ContractionMaps

section Predicates

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A]

/-- A $k$-linear map $\alpha : H \to_k A \to_k A$ is a **partial action** of the $k$-bialgebra
$H$ on the $k$-algebra $A$ if:
- (PA.1) $\alpha(1)(a) = a$,
- (PA.2) $\alpha(h)(ab) = \sum_{(h)} \alpha(h_{(1)})(a)\,\alpha(h_{(2)})(b)$, and
- (PA.3) $\alpha(h)(\alpha(g)(a)) = \sum_{(h)} \alpha(h_{(1)})(1)\,\alpha(h_{(2)} g)(a)$. -/
structure IsPartialAction (α : H →ₗ[k] A →ₗ[k] A) : Prop where
  /-- Unitality (PA.1): `1` acts as the identity on `A`. -/
  one_act : ∀ a : A, α 1 a = a
  /-- Measuring of multiplication (PA.2): `α h (a * b) = ∑ α h₁ a * α h₂ b`. -/
  act_mul : ∀ (h : H) (a b : A), α h (a * b) = partialActMul α (Coalgebra.comul h) a b
  /-- Partial associativity (PA.3): `α h (α g a) = ∑ α h₁ 1 * α (h₂ * g) a`. -/
  act_act : ∀ (h g : H) (a : A), α h (α g a) = partialActComp α (Coalgebra.comul h) g a

/-- Propositional unfolding of `Bialgebra.IsPartialAction`. -/
theorem isPartialAction_def (α : H →ₗ[k] A →ₗ[k] A) :
    IsPartialAction α =
      ((∀ a : A, α 1 a = a) ∧
        (∀ (h : H) (a b : A), α h (a * b) = partialActMul α (Coalgebra.comul h) a b) ∧
        (∀ (h g : H) (a : A), α h (α g a) = partialActComp α (Coalgebra.comul h) g a)) :=
  propext ⟨fun h ↦ ⟨h.one_act, h.act_mul, h.act_act⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Characterization of `Bialgebra.IsPartialAction` by its three defining axioms. -/
@[grind =]
theorem isPartialAction_iff (α : H →ₗ[k] A →ₗ[k] A) :
    IsPartialAction α ↔
      (∀ a : A, α 1 a = a) ∧
      (∀ (h : H) (a b : A), α h (a * b) = partialActMul α (Coalgebra.comul h) a b) ∧
      (∀ (h g : H) (a : A), α h (α g a) = partialActComp α (Coalgebra.comul h) g a) :=
  ⟨fun h ↦ ⟨h.one_act, h.act_mul, h.act_act⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- A partial action $\alpha : H \to_k A \to_k A$ is **symmetric** if in addition
- (PA.S) $\alpha(h)(\alpha(g)(a)) = \sum_{(h)} \alpha(h_{(1)} g)(a)\,\alpha(h_{(2)})(1)$. -/
structure IsSymmetricPartialAction (α : H →ₗ[k] A →ₗ[k] A) : Prop extends IsPartialAction α where
  /-- Symmetry axiom (PA.S): `α h (α g a) = ∑ α (h₁ * g) a * α h₂ 1`. -/
  act_act_symm : ∀ (h g : H) (a : A),
    α h (α g a) = partialActCompSymm α (Coalgebra.comul h) g a

/-- Propositional unfolding of `Bialgebra.IsSymmetricPartialAction`. -/
theorem isSymmetricPartialAction_def (α : H →ₗ[k] A →ₗ[k] A) :
    IsSymmetricPartialAction α =
      (IsPartialAction α ∧
        ∀ (h g : H) (a : A), α h (α g a) = partialActCompSymm α (Coalgebra.comul h) g a) :=
  propext ⟨fun h ↦ ⟨h.toIsPartialAction, h.act_act_symm⟩,
    fun ⟨h₁, h₂⟩ ↦ { h₁ with act_act_symm := h₂ }⟩

/-- Characterization of `Bialgebra.IsSymmetricPartialAction` as a partial action satisfying
(PA.S). -/
@[grind =]
theorem isSymmetricPartialAction_iff (α : H →ₗ[k] A →ₗ[k] A) :
    IsSymmetricPartialAction α ↔
      IsPartialAction α ∧
      ∀ (h g : H) (a : A), α h (α g a) = partialActCompSymm α (Coalgebra.comul h) g a :=
  ⟨fun h ↦ ⟨h.toIsPartialAction, h.act_act_symm⟩,
    fun ⟨h₁, h₂⟩ ↦ { h₁ with act_act_symm := h₂ }⟩

/-- A $k$-linear map $\alpha : H \to_k A \to_k A$ is a **global action** (equivalently a left
$H$-module algebra structure on $A$) if it is unital, associative, measures multiplication, and
satisfies $\alpha(h)(1) = \varepsilon(h) \cdot 1$. -/
structure IsGlobalAction (α : H →ₗ[k] A →ₗ[k] A) : Prop where
  /-- Unitality: `1` acts as the identity on `A`. -/
  one_act : ∀ a : A, α 1 a = a
  /-- Associativity: `α (h * g) a = α h (α g a)`. -/
  mul_act : ∀ (h g : H) (a : A), α (h * g) a = α h (α g a)
  /-- Measuring of multiplication: `α h (a * b) = ∑ α h₁ a * α h₂ b`. -/
  act_mul : ∀ (h : H) (a b : A), α h (a * b) = partialActMul α (Coalgebra.comul h) a b
  /-- Measuring of the unit: `α h 1 = ε(h) • 1`. -/
  act_one : ∀ h : H, α h 1 = Coalgebra.counit (R := k) h • (1 : A)

/-- Propositional unfolding of `Bialgebra.IsGlobalAction`. -/
theorem isGlobalAction_def (α : H →ₗ[k] A →ₗ[k] A) :
    IsGlobalAction α =
      ((∀ a : A, α 1 a = a) ∧
        (∀ (h g : H) (a : A), α (h * g) a = α h (α g a)) ∧
        (∀ (h : H) (a b : A), α h (a * b) = partialActMul α (Coalgebra.comul h) a b) ∧
        (∀ h : H, α h 1 = Coalgebra.counit (R := k) h • (1 : A))) :=
  propext ⟨fun h ↦ ⟨h.one_act, h.mul_act, h.act_mul, h.act_one⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Characterization of `Bialgebra.IsGlobalAction` by its four defining axioms. -/
@[grind =]
theorem isGlobalAction_iff (α : H →ₗ[k] A →ₗ[k] A) :
    IsGlobalAction α ↔
      (∀ a : A, α 1 a = a) ∧
      (∀ (h g : H) (a : A), α (h * g) a = α h (α g a)) ∧
      (∀ (h : H) (a b : A), α h (a * b) = partialActMul α (Coalgebra.comul h) a b) ∧
      (∀ h : H, α h 1 = Coalgebra.counit (R := k) h • (1 : A)) :=
  ⟨fun h ↦ ⟨h.one_act, h.mul_act, h.act_mul, h.act_one⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

end Predicates

section SweedlerSums

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A]

/-- Sweedler-sum expansion of `partialActMul α (Coalgebra.comul h) a b`. -/
theorem partialActMul_comul_eq_sum (α : H →ₗ[k] A →ₗ[k] A) {ι : Type*} {h : H}
    (𝓡 : Coalgebra.Repr k h ι) (a b : A) :
    partialActMul α (Coalgebra.comul h) a b =
      ∑ i ∈ 𝓡.index, α (𝓡.left i) a * α (𝓡.right i) b := by
  rw [← 𝓡.eq, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ partialActMul_tmul α _ _ a b

/-- Sweedler-sum expansion of `partialActComp α (Coalgebra.comul h) g a`. -/
theorem partialActComp_comul_eq_sum (α : H →ₗ[k] A →ₗ[k] A) {ι : Type*} {h : H}
    (𝓡 : Coalgebra.Repr k h ι) (g : H) (a : A) :
    partialActComp α (Coalgebra.comul h) g a =
      ∑ i ∈ 𝓡.index, α (𝓡.left i) 1 * α (𝓡.right i * g) a := by
  rw [← 𝓡.eq, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ partialActComp_tmul α _ _ g a

/-- Sweedler-sum expansion of `partialActCompSymm α (Coalgebra.comul h) g a`. -/
theorem partialActCompSymm_comul_eq_sum (α : H →ₗ[k] A →ₗ[k] A) {ι : Type*} {h : H}
    (𝓡 : Coalgebra.Repr k h ι) (g : H) (a : A) :
    partialActCompSymm α (Coalgebra.comul h) g a =
      ∑ i ∈ 𝓡.index, α (𝓡.left i * g) a * α (𝓡.right i) 1 := by
  rw [← 𝓡.eq, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ partialActCompSymm_tmul α _ _ g a

/-- Sweedler-sum expansion of `partialActMulComp α (Coalgebra.comul h) a g b`. -/
theorem partialActMulComp_comul_eq_sum (α : H →ₗ[k] A →ₗ[k] A) {ι : Type*} {h : H}
    (𝓡 : Coalgebra.Repr k h ι) (a : A) (g : H) (b : A) :
    partialActMulComp α (Coalgebra.comul h) a g b =
      ∑ i ∈ 𝓡.index, α (𝓡.left i) a * α (𝓡.right i * g) b := by
  rw [← 𝓡.eq, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ partialActMulComp_tmul α _ _ a g b

/-- Sweedler-sum expansion of `partialActMulCompSymm α (Coalgebra.comul h) g a b`. -/
theorem partialActMulCompSymm_comul_eq_sum (α : H →ₗ[k] A →ₗ[k] A) {ι : Type*} {h : H}
    (𝓡 : Coalgebra.Repr k h ι) (g : H) (a b : A) :
    partialActMulCompSymm α (Coalgebra.comul h) g a b =
      ∑ i ∈ 𝓡.index, α (𝓡.left i * g) a * α (𝓡.right i) b := by
  rw [← 𝓡.eq, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ partialActMulCompSymm_tmul α _ _ g a b

/-- Sweedler-sum expansion of (PA.2) for any coproduct representation `𝓡` of `Δ(h)`. -/
theorem IsPartialAction.act_mul_eq_sum {α : H →ₗ[k] A →ₗ[k] A} (hα : IsPartialAction α)
    {ι : Type*} {h : H} (𝓡 : Coalgebra.Repr k h ι) (a b : A) :
    α h (a * b) = ∑ i ∈ 𝓡.index, α (𝓡.left i) a * α (𝓡.right i) b := by
  rw [hα.act_mul, partialActMul_comul_eq_sum α 𝓡]

/-- Sweedler-sum expansion of (PA.3) for any coproduct representation `𝓡` of `Δ(h)`. -/
theorem IsPartialAction.act_act_eq_sum {α : H →ₗ[k] A →ₗ[k] A} (hα : IsPartialAction α)
    {ι : Type*} {h : H} (𝓡 : Coalgebra.Repr k h ι) (g : H) (a : A) :
    α h (α g a) = ∑ i ∈ 𝓡.index, α (𝓡.left i) 1 * α (𝓡.right i * g) a := by
  rw [hα.act_act, partialActComp_comul_eq_sum α 𝓡]

/-- Sweedler-sum expansion of (PA.S) for any coproduct representation `𝓡` of `Δ(h)`. -/
theorem IsSymmetricPartialAction.act_act_symm_eq_sum {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsSymmetricPartialAction α) {ι : Type*} {h : H} (𝓡 : Coalgebra.Repr k h ι)
    (g : H) (a : A) :
    α h (α g a) = ∑ i ∈ 𝓡.index, α (𝓡.left i * g) a * α (𝓡.right i) 1 := by
  rw [hα.act_act_symm, partialActCompSymm_comul_eq_sum α 𝓡]

end SweedlerSums

section Equivalences

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A]

private noncomputable def tripleActLeft (α : H →ₗ[k] A →ₗ[k] A) (a : A) (g : H) (b : A) :
    (H ⊗[k] H) ⊗[k] H →ₗ[k] A :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun z h₃ ↦ partialActMul α z a 1 * α (h₃ * g) b)
    (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, LinearMap.add_apply, add_mul])
    (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_mul_assoc])
    (fun _ _ _ ↦ by rw [add_mul, map_add, LinearMap.add_apply, mul_add])
    (fun _ _ _ ↦ by rw [smul_mul_assoc, map_smul, LinearMap.smul_apply, mul_smul_comm])

private lemma tripleActLeft_tmul_tmul (α : H →ₗ[k] A →ₗ[k] A) (a : A) (g : H) (b : A)
    (h₁ h₂ h₃ : H) :
    tripleActLeft α a g b ((h₁ ⊗ₜ[k] h₂) ⊗ₜ[k] h₃) =
      (α h₁ a * α h₂ 1) * α (h₃ * g) b := by simp [tripleActLeft]

private noncomputable def tripleActRight (α : H →ₗ[k] A →ₗ[k] A) (g : H) (a b : A) :
    (H ⊗[k] H) ⊗[k] H →ₗ[k] A :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun z h₃ ↦ partialActCompSymm α z g a * α h₃ b)
    (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, LinearMap.add_apply, add_mul])
    (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_mul_assoc])
    (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, mul_add])
    (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, mul_smul_comm])

private lemma tripleActRight_tmul_tmul (α : H →ₗ[k] A →ₗ[k] A) (g : H) (a b : A)
    (h₁ h₂ h₃ : H) :
    tripleActRight α g a b ((h₁ ⊗ₜ[k] h₂) ⊗ₜ[k] h₃) =
      (α (h₁ * g) a * α h₂ 1) * α h₃ b := by simp [tripleActRight]

/-- Combined axiom (PA.2') for a partial action:
$\alpha(h)(a\,\alpha(g)(b)) = \sum_{(h)} \alpha(h_{(1)})(a)\,\alpha(h_{(2)} g)(b)$. -/
theorem IsPartialAction.act_mul_act {α : H →ₗ[k] A →ₗ[k] A} (hα : IsPartialAction α)
    (h : H) (a : A) (g : H) (b : A) :
    α h (a * α g b) = partialActMulComp α (Coalgebra.comul h) a g b := by
  have hr : ∀ z : H ⊗[k] H,
      tripleActLeft α a g b ((Coalgebra.comul (R := k) (A := H)).rTensor H z) =
        partialActMulComp α z a g b := fun z ↦ by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul x y =>
      rw [LinearMap.rTensor_tmul, tripleActLeft, _root_.TensorProduct.lift.tmul]
      simp only [LinearMap.mk₂_apply, ← hα.act_mul x a 1, mul_one, partialActMulComp_tmul]
    | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
  have hl : ∀ z : H ⊗[k] H,
      tripleActLeft α a g b
          ((_root_.TensorProduct.assoc k H H H).symm
            ((Coalgebra.comul (R := k) (A := H)).lTensor H z)) =
        partialActMul α z a (α g b) := fun z ↦ by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul x y =>
      rw [LinearMap.lTensor_tmul, partialActMul_tmul, hα.act_act y g b]
      generalize Coalgebra.comul (R := k) y = w
      induction w using _root_.TensorProduct.inductionOn with
      | tmul y₁ y₂ =>
        rw [_root_.TensorProduct.assoc_symm_tmul, tripleActLeft_tmul_tmul, partialActComp_tmul,
          mul_assoc]
      | add w₁ w₂ hw₁ hw₂ =>
        simp only [_root_.TensorProduct.tmul_add, map_add, LinearMap.add_apply, mul_add, hw₁, hw₂]
    | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
  have hcoassoc :
      (_root_.TensorProduct.assoc k H H H).symm
          ((Coalgebra.comul (R := k) (A := H)).lTensor H (Coalgebra.comul h)) =
        (Coalgebra.comul (R := k) (A := H)).rTensor H (Coalgebra.comul h) := by
    rw [← Coalgebra.coassoc_apply (R := k) h, LinearEquiv.symm_apply_apply]
  rw [hα.act_mul, ← hl (Coalgebra.comul h), hcoassoc, hr]

/-- Equivalence of `Bialgebra.IsPartialAction` with unitality (PA.1) and the combined axiom
(PA.2'): $\alpha(h)(a\,\alpha(g)(b)) = \sum_{(h)} \alpha(h_{(1)})(a)\,\alpha(h_{(2)} g)(b)$. -/
theorem isPartialAction_iff_act_mul_act (α : H →ₗ[k] A →ₗ[k] A) :
    IsPartialAction α ↔
      (∀ a : A, α 1 a = a) ∧
      (∀ (h : H) (a : A) (g : H) (b : A),
        α h (a * α g b) = partialActMulComp α (Coalgebra.comul h) a g b) := by
  refine ⟨fun hα ↦ ⟨hα.one_act, hα.act_mul_act⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, ?_, ?_⟩⟩
  · intro h a b; simpa [h₁] using h₂ h a 1 b
  · intro h g a; simpa using h₂ h 1 g a

/-- Symmetric combined axiom (PA.2'') for a symmetric partial action:
$\alpha(h)(\alpha(g)(a)\,b) = \sum_{(h)} \alpha(h_{(1)} g)(a)\,\alpha(h_{(2)})(b)$. -/
theorem IsSymmetricPartialAction.act_act_mul {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsSymmetricPartialAction α) (h g : H) (a b : A) :
    α h (α g a * b) = partialActMulCompSymm α (Coalgebra.comul h) g a b := by
  have hr : ∀ z : H ⊗[k] H,
      tripleActRight α g a b ((Coalgebra.comul (R := k) (A := H)).rTensor H z) =
        partialActMul α z (α g a) b := fun z ↦ by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul x y =>
      rw [LinearMap.rTensor_tmul, tripleActRight, _root_.TensorProduct.lift.tmul]
      simp only [LinearMap.mk₂_apply, ← hα.act_act_symm x g a, partialActMul_tmul]
    | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
  have hl : ∀ z : H ⊗[k] H,
      tripleActRight α g a b
          ((_root_.TensorProduct.assoc k H H H).symm
            ((Coalgebra.comul (R := k) (A := H)).lTensor H z)) =
        partialActMulCompSymm α z g a b := fun z ↦ by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul x y =>
      rw [LinearMap.lTensor_tmul, partialActMulCompSymm_tmul]
      have hy : α y b = partialActMul α (Coalgebra.comul y) 1 b := by
        simpa [one_mul] using hα.act_mul y 1 b
      rw [hy]
      generalize Coalgebra.comul (R := k) y = w
      induction w using _root_.TensorProduct.inductionOn with
      | tmul y₁ y₂ =>
        rw [_root_.TensorProduct.assoc_symm_tmul, tripleActRight_tmul_tmul, partialActMul_tmul,
          mul_assoc]
      | add w₁ w₂ hw₁ hw₂ =>
        simp only [_root_.TensorProduct.tmul_add, map_add, LinearMap.add_apply, mul_add, hw₁, hw₂]
    | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
  have hcoassoc :
      (_root_.TensorProduct.assoc k H H H).symm
          ((Coalgebra.comul (R := k) (A := H)).lTensor H (Coalgebra.comul h)) =
        (Coalgebra.comul (R := k) (A := H)).rTensor H (Coalgebra.comul h) := by
    rw [← Coalgebra.coassoc_apply (R := k) h, LinearEquiv.symm_apply_apply]
  rw [hα.act_mul, ← hr (Coalgebra.comul h), ← hcoassoc, hl]

/-- A partial action is symmetric if and only if it satisfies the symmetric combined axiom
$\alpha(h)(\alpha(g)(a)\,b) = \sum_{(h)} \alpha(h_{(1)} g)(a)\,\alpha(h_{(2)})(b)$. -/
theorem IsPartialAction.isSymmetricPartialAction_iff_act_act_mul {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsPartialAction α) :
    IsSymmetricPartialAction α ↔
      ∀ (h g : H) (a b : A),
        α h (α g a * b) = partialActMulCompSymm α (Coalgebra.comul h) g a b := by
  refine ⟨fun hS ↦ hS.act_act_mul, fun h ↦ { hα with act_act_symm := fun x g a ↦ ?_ }⟩
  simpa using h x g a 1

/-- Characterization of `Bialgebra.IsSymmetricPartialAction` via `IsPartialAction` and the
symmetric combined axiom (PA.2''). -/
theorem isSymmetricPartialAction_iff_act_act_mul (α : H →ₗ[k] A →ₗ[k] A) :
    IsSymmetricPartialAction α ↔
      IsPartialAction α ∧
      ∀ (h g : H) (a b : A),
        α h (α g a * b) = partialActMulCompSymm α (Coalgebra.comul h) g a b :=
  ⟨fun hS ↦ ⟨hS.toIsPartialAction, hS.act_act_mul⟩,
    fun ⟨hα, h⟩ ↦ (hα.isSymmetricPartialAction_iff_act_act_mul).mpr h⟩

end Equivalences

section GlobalActions

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A]

private lemma partialActComp_eq_of_act_one {α : H →ₗ[k] A →ₗ[k] A}
    (h1 : ∀ h : H, α h 1 = Coalgebra.counit (R := k) h • (1 : A)) (z : H ⊗[k] H) (g : H)
    (a : A) :
    partialActComp α z g a =
      α (_root_.TensorProduct.lid k H
        ((Coalgebra.counit (R := k) (A := H)).rTensor H z) * g) a := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ =>
    rw [partialActComp_tmul, h1 h₁, LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul,
      smul_mul_assoc, one_mul, smul_mul_assoc, map_smul, LinearMap.smul_apply]
  | add z₁ z₂ hz₁ hz₂ => simp [add_mul, hz₁, hz₂]

private lemma partialActCompSymm_eq_of_act_one {α : H →ₗ[k] A →ₗ[k] A}
    (h1 : ∀ h : H, α h 1 = Coalgebra.counit (R := k) h • (1 : A)) (z : H ⊗[k] H) (g : H)
    (a : A) :
    partialActCompSymm α z g a =
      α (_root_.TensorProduct.rid k H
        ((Coalgebra.counit (R := k) (A := H)).lTensor H z) * g) a := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ =>
    rw [partialActCompSymm_tmul, h1 h₂, LinearMap.lTensor_tmul, _root_.TensorProduct.rid_tmul,
      mul_smul_comm, mul_one, smul_mul_assoc, map_smul, LinearMap.smul_apply]
  | add z₁ z₂ hz₁ hz₂ => simp [add_mul, hz₁, hz₂]

/-- Every global $H$-action on $A$ is a symmetric partial $H$-action. -/
theorem IsGlobalAction.isSymmetricPartialAction {α : H →ₗ[k] A →ₗ[k] A} (hα : IsGlobalAction α) :
    IsSymmetricPartialAction α where
  one_act := hα.one_act
  act_mul := hα.act_mul
  act_act h g a := by
    rw [partialActComp_eq_of_act_one hα.act_one, Coalgebra.rTensor_counit_comul,
      _root_.TensorProduct.lid_tmul, one_smul, hα.mul_act]
  act_act_symm h g a := by
    rw [partialActCompSymm_eq_of_act_one hα.act_one, Coalgebra.lTensor_counit_comul,
      _root_.TensorProduct.rid_tmul, one_smul, hα.mul_act]

/-- A $k$-linear map $\alpha : H \to_k A \to_k A$ is a global action if and only if it is a partial
action satisfying $\alpha(h)(1) = \varepsilon(h) \cdot 1$ for all $h \in H$. -/
theorem isGlobalAction_iff_isPartialAction_and_act_one (α : H →ₗ[k] A →ₗ[k] A) :
    IsGlobalAction α ↔
      IsPartialAction α ∧ ∀ h : H, α h 1 = Coalgebra.counit (R := k) h • (1 : A) := by
  refine ⟨fun hα ↦ ⟨hα.isSymmetricPartialAction.toIsPartialAction, hα.act_one⟩,
    fun ⟨hα, h1⟩ ↦ ⟨hα.one_act, fun h g a ↦ ?_, hα.act_mul, h1⟩⟩
  rw [hα.act_act, partialActComp_eq_of_act_one h1, Coalgebra.rTensor_counit_comul,
    _root_.TensorProduct.lid_tmul, one_smul]

variable (k H A) in
/-- The **trivial (counit) global action** of a $k$-bialgebra $H$ on a $k$-algebra $A$, given by
$h \cdot a = \varepsilon(h) \cdot a$. -/
noncomputable def trivialAction : H →ₗ[k] A →ₗ[k] A :=
  (LinearMap.lsmul k (A →ₗ[k] A)).flip LinearMap.id ∘ₗ Coalgebra.counit (R := k) (A := H)

/-- Definitional characterization of `Bialgebra.trivialAction`. -/
theorem trivialAction_def :
    trivialAction k H A =
      (LinearMap.lsmul k (A →ₗ[k] A)).flip LinearMap.id ∘ₗ Coalgebra.counit (R := k) (A := H) :=
  rfl

/-- Evaluating `Bialgebra.trivialAction` applies scalar multiplication by `ε(h)`. -/
@[simp, grind =]
theorem trivialAction_apply (h : H) (a : A) :
    trivialAction k H A h a = Coalgebra.counit (R := k) h • a := rfl

/-- The trivial counit action is a global action of $H$ on $A$. -/
theorem isGlobalAction_trivialAction : IsGlobalAction (trivialAction k H A) where
  one_act a := by simp
  mul_act h g a := by rw [trivialAction_apply, trivialAction_apply, trivialAction_apply,
    Bialgebra.counit_mul, mul_smul]
  act_mul h a b := by
    have hmul : ∀ z : H ⊗[k] H,
        partialActMul (trivialAction k H A) z a b =
          Coalgebra.counit (R := k)
            (_root_.TensorProduct.lid k H
              ((Coalgebra.counit (R := k) (A := H)).rTensor H z)) • (a * b) := fun z ↦ by
      induction z using _root_.TensorProduct.inductionOn with
      | tmul h₁ h₂ =>
        rw [partialActMul_tmul, trivialAction_apply, trivialAction_apply, LinearMap.rTensor_tmul,
          _root_.TensorProduct.lid_tmul, map_smul, smul_eq_mul, smul_mul_smul_comm]
      | add z₁ z₂ hz₁ hz₂ => simp [add_smul, hz₁, hz₂]
    rw [hmul, Coalgebra.rTensor_counit_comul, _root_.TensorProduct.lid_tmul, one_smul,
      trivialAction_apply]
  act_one h := rfl

section LeftModuleAlgebraBridge

variable (k H A) in
/-- The $k$-linear action map $H \to_k A \to_k A$ associated to a compatible left $H$-module
structure on a $k$-algebra $A$. -/
def actionOfModule [Module H A] [IsScalarTower k H A] : H →ₗ[k] A →ₗ[k] A where
  toFun h :=
    { toFun := fun a ↦ h • a
      map_add' := smul_add h
      map_smul' := fun c a ↦ by
        have h1 : ∀ x : A, c • x = algebraMap k H c • x := fun x ↦ by
          rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
        rw [RingHom.id_apply, h1 a, ← mul_smul, ← Algebra.commutes, mul_smul, ← h1 (h • a)] }
  map_add' h₁ h₂ := LinearMap.ext fun a ↦ add_smul h₁ h₂ a
  map_smul' c h := LinearMap.ext fun a ↦ smul_assoc c h a

/-- Definitional characterization of `Bialgebra.actionOfModule`. -/
theorem actionOfModule_def [Module H A] [IsScalarTower k H A] (h : H) (a : A) :
    actionOfModule k H A h a = h • a := rfl

/-- Evaluating `Bialgebra.actionOfModule` applies scalar multiplication `h • a`. -/
@[simp, grind =]
theorem actionOfModule_apply [Module H A] [IsScalarTower k H A] (h : H) (a : A) :
    actionOfModule k H A h a = h • a := rfl

/-- `partialActMul` of `actionOfModule` agrees with `Bialgebra.actMulLinearMap`. -/
theorem partialActMul_actionOfModule [Module H A] [IsScalarTower k H A] :
    partialActMul (actionOfModule k H A) = actMulLinearMap k H A := by
  apply _root_.TensorProduct.ext'
  intro h₁ h₂; ext a b; simp

/-- A compatible left $H$-module structure on $A$ makes $A$ a left $H$-module algebra if and only
if `actionOfModule k H A` is a global $H$-action. -/
theorem isGlobalAction_actionOfModule_iff [Module H A] [IsScalarTower k H A] :
    IsGlobalAction (actionOfModule k H A) ↔ LeftModuleAlgebra k H A := by
  rw [isGlobalAction_iff, leftModuleAlgebra_iff, partialActMul_actionOfModule]
  refine ⟨fun ⟨_, _, hmul, hone⟩ ↦ ⟨hmul, hone⟩, fun ⟨hmul, hone⟩ ↦ ⟨?_, ?_, hmul, hone⟩⟩
  · intro a; simp
  · intro h g a; simp [mul_smul]

/-- Every `Bialgebra.LeftModuleAlgebra` induces a global $H$-action via `actionOfModule`. -/
theorem LeftModuleAlgebra.isGlobalAction [Module H A] [IsScalarTower k H A]
    [LeftModuleAlgebra k H A] : IsGlobalAction (actionOfModule k H A) :=
  isGlobalAction_actionOfModule_iff.mpr inferInstance

/-- The left $H$-module structure on $A$ induced by a global $H$-action $\alpha$. -/
@[implicit_reducible]
def IsGlobalAction.toModule {α : H →ₗ[k] A →ₗ[k] A} (hα : IsGlobalAction α) : Module H A where
  smul h a := α h a
  one_smul := hα.one_act
  mul_smul := hα.mul_act
  smul_zero h := map_zero (α h)
  smul_add h := map_add (α h)
  add_smul h₁ h₂ a := by change α (h₁ + h₂) a = α h₁ a + α h₂ a; simp
  zero_smul a := by change α 0 a = 0; simp

/-- Scalar multiplication in `hα.toModule` is evaluation of `α`. -/
@[simp]
theorem IsGlobalAction.toModule_smul {α : H →ₗ[k] A →ₗ[k] A} (hα : IsGlobalAction α)
    (h : H) (a : A) : hα.toModule.smul h a = α h a := rfl

/-- Scalar tower compatibility for the left $H$-module induced by a global $H$-action. -/
theorem IsGlobalAction.toIsScalarTower {α : H →ₗ[k] A →ₗ[k] A} (hα : IsGlobalAction α) :
    @IsScalarTower k H A _ hα.toModule.toSMul _ :=
  let _ : Module H A := hα.toModule
  ⟨fun c h a ↦ by change α (c • h) a = c • α h a; rw [map_smul, LinearMap.smul_apply]⟩

/-- Every global $H$-action $\alpha$ equips $A$ with a `Bialgebra.LeftModuleAlgebra` structure. -/
theorem IsGlobalAction.toLeftModuleAlgebra {α : H →ₗ[k] A →ₗ[k] A} (hα : IsGlobalAction α) :
    @LeftModuleAlgebra k H A _ _ _ _ _ hα.toModule hα.toIsScalarTower := by
  let _ : Module H A := hα.toModule
  let _ : IsScalarTower k H A := hα.toIsScalarTower
  have hEq : actionOfModule k H A = α := LinearMap.ext fun h ↦ LinearMap.ext fun a ↦ rfl
  exact isGlobalAction_actionOfModule_iff.mp (hEq.symm ▸ hα)

end LeftModuleAlgebraBridge

end GlobalActions

section Functoriality

variable {k H H' A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring H'] [Bialgebra k H'] [Semiring A] [Algebra k A]

private lemma partialActMul_comp (α : H →ₗ[k] A →ₗ[k] A) (f : H' →ₐc[k] H) (z : H' ⊗[k] H')
    (a b : A) :
    partialActMul (α.comp (f : H' →ₗ[k] H)) z a b =
      partialActMul α (_root_.TensorProduct.map (f : H' →ₗ[k] H) (f : H' →ₗ[k] H) z) a b := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ => simp
  | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]

private lemma partialActComp_comp (α : H →ₗ[k] A →ₗ[k] A) (f : H' →ₐc[k] H) (z : H' ⊗[k] H')
    (g : H') (a : A) :
    partialActComp (α.comp (f : H' →ₗ[k] H)) z g a =
      partialActComp α (_root_.TensorProduct.map (f : H' →ₗ[k] H) (f : H' →ₗ[k] H) z) (f g) a := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ => simp [map_mul]
  | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]

private lemma partialActCompSymm_comp (α : H →ₗ[k] A →ₗ[k] A) (f : H' →ₐc[k] H) (z : H' ⊗[k] H')
    (g : H') (a : A) :
    partialActCompSymm (α.comp (f : H' →ₗ[k] H)) z g a =
      partialActCompSymm α
        (_root_.TensorProduct.map (f : H' →ₗ[k] H) (f : H' →ₗ[k] H) z) (f g) a := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ => simp [map_mul]
  | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]

/-- Pullback of a partial action along a bialgebra homomorphism $f : H' \to_{\mathrm{bialg}} H$. -/
theorem IsPartialAction.compBialgHom {α : H →ₗ[k] A →ₗ[k] A} (hα : IsPartialAction α)
    (f : H' →ₐc[k] H) : IsPartialAction (α.comp (f : H' →ₗ[k] H)) where
  one_act a := by
    change α (f 1) a = a
    rw [map_one, hα.one_act]
  act_mul h a b := by
    change α (f h) (a * b) = _
    rw [hα.act_mul, partialActMul_comp, ← CoalgHomClass.map_comp_comul_apply (R := k) f h]
  act_act h g a := by
    change α (f h) (α (f g) a) = _
    rw [hα.act_act, partialActComp_comp, ← CoalgHomClass.map_comp_comul_apply (R := k) f h]

/-- Pullback of a symmetric partial action along a bialgebra homomorphism. -/
theorem IsSymmetricPartialAction.compBialgHom {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsSymmetricPartialAction α) (f : H' →ₐc[k] H) :
    IsSymmetricPartialAction (α.comp (f : H' →ₗ[k] H)) where
  __ := hα.toIsPartialAction.compBialgHom f
  act_act_symm h g a := by
    change α (f h) (α (f g) a) = _
    rw [hα.act_act_symm, partialActCompSymm_comp,
      ← CoalgHomClass.map_comp_comul_apply (R := k) f h]

/-- Pullback of a global action along a bialgebra homomorphism. -/
theorem IsGlobalAction.compBialgHom {α : H →ₗ[k] A →ₗ[k] A} (hα : IsGlobalAction α)
    (f : H' →ₐc[k] H) : IsGlobalAction (α.comp (f : H' →ₗ[k] H)) where
  one_act a := by change α (f 1) a = a; rw [map_one, hα.one_act]
  mul_act h g a := by change α (f (h * g)) a = α (f h) (α (f g) a); rw [map_mul, hα.mul_act]
  act_mul h a b := (hα.isSymmetricPartialAction.toIsPartialAction.compBialgHom f).act_mul h a b
  act_one h := by
    change α (f h) 1 = _
    rw [hα.act_one, CoalgHomClass.counit_comp_apply (R := k) f h]

private lemma comp_bialgEquiv_symm (α : H →ₗ[k] A →ₗ[k] A) (e : H' ≃ₐc[k] H) :
    (α.comp ((e : H' →ₐc[k] H) : H' →ₗ[k] H)).comp ((e.symm : H →ₐc[k] H') : H →ₗ[k] H') = α := by
  ext x a
  change α (e (e.symm x)) a = α x a
  rw [BialgEquiv.apply_symm_apply]

/-- Partial actions are invariant under precomposition with a bialgebra isomorphism. -/
theorem isPartialAction_compBialgEquiv_iff {α : H →ₗ[k] A →ₗ[k] A} (e : H' ≃ₐc[k] H) :
    IsPartialAction (α.comp ((e : H' →ₐc[k] H) : H' →ₗ[k] H)) ↔ IsPartialAction α :=
  ⟨fun h ↦ comp_bialgEquiv_symm α e ▸ h.compBialgHom (e.symm : H →ₐc[k] H'),
    fun h ↦ h.compBialgHom (e : H' →ₐc[k] H)⟩

/-- Symmetric partial actions are invariant under precomposition with a bialgebra isomorphism. -/
theorem isSymmetricPartialAction_compBialgEquiv_iff {α : H →ₗ[k] A →ₗ[k] A} (e : H' ≃ₐc[k] H) :
    IsSymmetricPartialAction (α.comp ((e : H' →ₐc[k] H) : H' →ₗ[k] H)) ↔
      IsSymmetricPartialAction α :=
  ⟨fun h ↦ comp_bialgEquiv_symm α e ▸ h.compBialgHom (e.symm : H →ₐc[k] H'),
    fun h ↦ h.compBialgHom (e : H' →ₐc[k] H)⟩

/-- Global actions are invariant under precomposition with a bialgebra isomorphism. -/
theorem isGlobalAction_compBialgEquiv_iff {α : H →ₗ[k] A →ₗ[k] A} (e : H' ≃ₐc[k] H) :
    IsGlobalAction (α.comp ((e : H' →ₐc[k] H) : H' →ₗ[k] H)) ↔ IsGlobalAction α :=
  ⟨fun h ↦ comp_bialgEquiv_symm α e ▸ h.compBialgHom (e.symm : H →ₐc[k] H'),
    fun h ↦ h.compBialgHom (e : H' →ₐc[k] H)⟩

end Functoriality

end Bialgebra

section GroupLikeAndSkewPrimitive

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A]

/-- Multiplicativity of a group-like element under a partial action:
$\alpha(g)(ab) = \alpha(g)(a)\,\alpha(g)(b)$. -/
theorem IsGroupLikeElem.act_mul {α : H →ₗ[k] A →ₗ[k] A} {g : H} (hg : IsGroupLikeElem k g)
    (hα : Bialgebra.IsPartialAction α) (a b : A) :
    α g (a * b) = α g a * α g b := by
  rw [hα.act_mul, hg.comul_eq_tmul_self, Bialgebra.partialActMul_tmul]

/-- Partial associativity of a group-like element:
$\alpha(g)(\alpha(h)(a)) = \alpha(g)(1)\,\alpha(g h)(a)$. -/
theorem IsGroupLikeElem.act_act {α : H →ₗ[k] A →ₗ[k] A} {g : H} (hg : IsGroupLikeElem k g)
    (hα : Bialgebra.IsPartialAction α) (h : H) (a : A) :
    α g (α h a) = α g 1 * α (g * h) a := by
  rw [hα.act_act, hg.comul_eq_tmul_self, Bialgebra.partialActComp_tmul]

/-- Symmetric partial associativity of a group-like element:
$\alpha(g)(\alpha(h)(a)) = \alpha(g h)(a)\,\alpha(g)(1)$. -/
theorem IsGroupLikeElem.act_act_symm {α : H →ₗ[k] A →ₗ[k] A} {g : H} (hg : IsGroupLikeElem k g)
    (hα : Bialgebra.IsSymmetricPartialAction α) (h : H) (a : A) :
    α g (α h a) = α (g * h) a * α g 1 := by
  rw [hα.act_act_symm, hg.comul_eq_tmul_self, Bialgebra.partialActCompSymm_tmul]

/-- Twisted Leibniz rule for a $(g_1, g_2)$-skew-primitive element ($\Delta(x) = g_1 \otimes x +
x \otimes g_2$) under a partial action:
$\alpha(x)(ab) = \alpha(g_1)(a)\,\alpha(x)(b) + \alpha(x)(a)\,\alpha(g_2)(b)$. -/
theorem Coalgebra.IsSkewPrimitiveElem.act_mul {α : H →ₗ[k] A →ₗ[k] A} {g₁ g₂ x : H}
    (hx : Coalgebra.IsSkewPrimitiveElem k g₁ g₂ x) (hα : Bialgebra.IsPartialAction α) (a b : A) :
    α x (a * b) = α g₁ a * α x b + α x a * α g₂ b := by
  rw [hα.act_mul, hx.comul_eq_tmul_add_tmul, map_add, LinearMap.add_apply, LinearMap.add_apply,
    Bialgebra.partialActMul_tmul, Bialgebra.partialActMul_tmul]

/-- Partial associativity for a $(g_1, g_2)$-skew-primitive element ($\Delta(x) = g_1 \otimes x +
x \otimes g_2$):
$\alpha(x)(\alpha(h)(a)) = \alpha(g_1)(1)\,\alpha(x h)(a) + \alpha(x)(1)\,\alpha(g_2 h)(a)$. -/
theorem Coalgebra.IsSkewPrimitiveElem.act_act {α : H →ₗ[k] A →ₗ[k] A} {g₁ g₂ x : H}
    (hx : Coalgebra.IsSkewPrimitiveElem k g₁ g₂ x) (hα : Bialgebra.IsPartialAction α) (h : H)
    (a : A) :
    α x (α h a) = α g₁ 1 * α (x * h) a + α x 1 * α (g₂ * h) a := by
  rw [hα.act_act, hx.comul_eq_tmul_add_tmul, map_add, LinearMap.add_apply, LinearMap.add_apply,
    Bialgebra.partialActComp_tmul, Bialgebra.partialActComp_tmul]

/-- Symmetric partial associativity for a $(g_1, g_2)$-skew-primitive element
($\Delta(x) = g_1 \otimes x + x \otimes g_2$):
$\alpha(x)(\alpha(h)(a)) = \alpha(g_1 h)(a)\,\alpha(x)(1) + \alpha(x h)(a)\,\alpha(g_2)(1)$. -/
theorem Coalgebra.IsSkewPrimitiveElem.act_act_symm {α : H →ₗ[k] A →ₗ[k] A} {g₁ g₂ x : H}
    (hx : Coalgebra.IsSkewPrimitiveElem k g₁ g₂ x) (hα : Bialgebra.IsSymmetricPartialAction α)
    (h : H) (a : A) :
    α x (α h a) = α (g₁ * h) a * α x 1 + α (x * h) a * α g₂ 1 := by
  rw [hα.act_act_symm, hx.comul_eq_tmul_add_tmul, map_add, LinearMap.add_apply, LinearMap.add_apply,
    Bialgebra.partialActCompSymm_tmul, Bialgebra.partialActCompSymm_tmul]

end GroupLikeAndSkewPrimitive

namespace Bialgebra

section GroupLikeIdempotent

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A]

/-- For any group-like element $g \in H$ under a partial action $\alpha$, the element $\alpha(g)(1)$
is idempotent in $A$. -/
theorem IsPartialAction.isIdempotentElem_act_one {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsPartialAction α) {g : H} (hg : IsGroupLikeElem k g) :
    IsIdempotentElem (α g 1) := by
  change α g 1 * α g 1 = α g 1
  rw [← hg.act_mul hα, mul_one]

/-- Left absorption of $\alpha(g)(1)$ on $\alpha(g)(a)$ for a group-like element $g$. -/
theorem IsPartialAction.act_one_mul_act {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsPartialAction α) {g : H} (hg : IsGroupLikeElem k g) (a : A) :
    α g 1 * α g a = α g a := by rw [← hg.act_mul hα, one_mul]

/-- Right absorption of $\alpha(g)(1)$ on $\alpha(g)(a)$ for a group-like element $g$. -/
theorem IsPartialAction.act_mul_act_one {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsPartialAction α) {g : H} (hg : IsGroupLikeElem k g) (a : A) :
    α g a * α g 1 = α g a := by rw [← hg.act_mul hα, mul_one]

/-- For any group-like unit $u \in H^\times$ under a partial action $\alpha$,
$\alpha(u)(1)\,a\,\alpha(u)(1) = \alpha(u)(1)\,a$ for every $a \in A$. -/
theorem IsPartialAction.act_one_mul_mul_act_one {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsPartialAction α) {u : Hˣ} (hu : IsGroupLikeElem k (u : H)) (a : A) :
    α (u : H) 1 * a * α (u : H) 1 = α (u : H) 1 * a := by
  have h1 : α (u : H) (α (↑u⁻¹ : H) a) = α (u : H) 1 * a := by
    rw [hu.act_act hα, Units.mul_inv, hα.one_act]
  rw [← h1, hα.act_mul_act_one hu]

/-- If a partial action $\alpha$ satisfies the symmetry condition (PA.S) on a group-like unit
$u \in H^\times$, then the idempotent $\alpha(u)(1)$ is central in $A$. -/
theorem IsPartialAction.act_one_mul_eq_mul_act_one {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsPartialAction α) {u : Hˣ} (hu : IsGroupLikeElem k (u : H))
    (hS : ∀ (g : H) (a : A), α (u : H) (α g a) = partialActCompSymm α (Coalgebra.comul (u : H)) g a)
    (a : A) :
    α (u : H) 1 * a = a * α (u : H) 1 := by
  have hL : α (u : H) (α (↑u⁻¹ : H) a) = α (u : H) 1 * a := by
    rw [hu.act_act hα, Units.mul_inv, hα.one_act]
  have hR : α (u : H) (α (↑u⁻¹ : H) a) = a * α (u : H) 1 := by
    rw [hS, hu.comul_eq_tmul_self, partialActCompSymm_tmul, Units.mul_inv, hα.one_act]
  rw [← hL, hR]

/-- Under a symmetric partial action, $\alpha(u)(1)$ is central in $A$ for every group-like unit
$u \in H^\times$. -/
theorem IsSymmetricPartialAction.act_one_mul_eq_mul_act_one {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsSymmetricPartialAction α) {u : Hˣ} (hu : IsGroupLikeElem k (u : H)) (a : A) :
    α (u : H) 1 * a = a * α (u : H) 1 :=
  hα.toIsPartialAction.act_one_mul_eq_mul_act_one hu (hα.act_act_symm (u : H)) a

/-- If a group-like element $g \in H$ satisfies $\alpha(g)(1) = 0$, then $\alpha(g)(a) = 0$ for
every $a \in A$. -/
theorem IsPartialAction.act_eq_zero_of_act_one_eq_zero {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsPartialAction α) {g : H} (hg : IsGroupLikeElem k g) (h0 : α g 1 = 0) (a : A) :
    α g a = 0 := by rw [← hα.act_one_mul_act hg, h0, zero_mul]

/-- If a group-like unit $u \in H^\times$ satisfies $\alpha(u)(1) = 0$, then
$\alpha(u^{-1})(1) = 0$. -/
theorem IsPartialAction.act_inv_one_eq_zero_of_act_one_eq_zero {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsPartialAction α) {u : Hˣ} (hu : IsGroupLikeElem k (u : H))
    (h0 : α (u : H) 1 = 0) :
    α (↑u⁻¹ : H) 1 = 0 := by
  have h := hu.unitsInv.act_act hα (u : H) 1
  rw [h0, map_zero, Units.inv_mul, hα.one_act, mul_one] at h
  exact h.symm

/-- If a group-like unit $u \in H^\times$ satisfies $\alpha(u)(1) = 0$, then
$\alpha(u^{-1})(a) = 0$ for every $a \in A$. -/
theorem IsPartialAction.act_inv_eq_zero_of_act_one_eq_zero {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsPartialAction α) {u : Hˣ} (hu : IsGroupLikeElem k (u : H))
    (h0 : α (u : H) 1 = 0) (a : A) :
    α (↑u⁻¹ : H) a = 0 :=
  hα.act_eq_zero_of_act_one_eq_zero hu.unitsInv
    (hα.act_inv_one_eq_zero_of_act_one_eq_zero hu h0) a

private lemma isGroupLikeElem_units_zpow {u : Hˣ} (hu : IsGroupLikeElem k (u : H)) (i : ℤ) :
    IsGroupLikeElem k ((u ^ i : Hˣ) : H) := by
  cases i with
  | ofNat n => simpa [Units.val_pow_eq_pow_val] using hu.pow (n := n)
  | negSucc n =>
    rw [zpow_negSucc]
    have hpow : IsGroupLikeElem k (((u ^ (n + 1) : Hˣ) : H)) := by
      simpa [Units.val_pow_eq_pow_val] using hu.pow (n := n + 1)
    exact hpow.unitsInv

/-- If a group-like unit $u \in H^\times$ satisfies $\alpha(u)(1) = 0$, then consecutive integer
powers satisfy $\alpha(u^i)(1)\,\alpha(u^{i+1})(1) = 0$ for all $i \in \mathbb{Z}$. -/
theorem IsPartialAction.act_zpow_one_mul_act_zpow_succ_one_eq_zero {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsPartialAction α) {u : Hˣ} (hu : IsGroupLikeElem k (u : H))
    (h0 : α (u : H) 1 = 0) (i : ℤ) :
    α ((u ^ i : Hˣ) : H) 1 * α ((u ^ (i + 1) : Hˣ) : H) 1 = 0 := by
  have h := (isGroupLikeElem_units_zpow hu i).act_act hα (u : H) 1
  rw [h0, map_zero, ← Units.val_mul, ← zpow_add_one] at h
  exact h.symm

end GroupLikeIdempotent

section HopfGroupLike

variable {k H A : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
  [Semiring A] [Algebra k A]

/-- In a Hopf algebra, $\alpha(g)(1)\,a\,\alpha(g)(1) = \alpha(g)(1)\,a$ holds for every
group-like element $g \in H$. -/
theorem IsPartialAction.act_one_mul_mul_act_one_hopf {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsPartialAction α) {g : H} (hg : IsGroupLikeElem k g) (a : A) :
    α g 1 * a * α g 1 = α g 1 * a :=
  hα.act_one_mul_mul_act_one (u := GroupLike.toUnits k ⟨g, hg⟩) hg a

/-- In a Hopf algebra, if a partial action satisfies (PA.S) on a group-like element $g \in H$, then
$\alpha(g)(1)$ is central in $A$. -/
theorem IsPartialAction.act_one_mul_eq_mul_act_one_hopf {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsPartialAction α) {g : H} (hg : IsGroupLikeElem k g)
    (hS : ∀ (x : H) (a : A), α g (α x a) = partialActCompSymm α (Coalgebra.comul g) x a)
    (a : A) :
    α g 1 * a = a * α g 1 :=
  hα.act_one_mul_eq_mul_act_one (u := GroupLike.toUnits k ⟨g, hg⟩) hg hS a

/-- In a Hopf algebra, under a symmetric partial action, $\alpha(g)(1)$ is central in $A$ for every
group-like element $g \in H$. -/
theorem IsSymmetricPartialAction.act_one_mul_eq_mul_act_one_hopf {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsSymmetricPartialAction α) {g : H} (hg : IsGroupLikeElem k g) (a : A) :
    α g 1 * a = a * α g 1 :=
  hα.act_one_mul_eq_mul_act_one (u := GroupLike.toUnits k ⟨g, hg⟩) hg a

/-- In a Hopf algebra, if a group-like element $g \in H$ satisfies $\alpha(g)(1) = 0$, then
$\alpha(S(g))(1) = 0$. -/
theorem IsPartialAction.act_antipode_one_eq_zero_of_act_one_eq_zero {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsPartialAction α) {g : H} (hg : IsGroupLikeElem k g) (h0 : α g 1 = 0) :
    α (HopfAlgebra.antipode k g) 1 = 0 :=
  hα.act_inv_one_eq_zero_of_act_one_eq_zero (u := GroupLike.toUnits k ⟨g, hg⟩) hg h0

/-- In a Hopf algebra, if a group-like element $g \in H$ satisfies $\alpha(g)(1) = 0$, then
$\alpha(S(g))(a) = 0$ for every $a \in A$. -/
theorem IsPartialAction.act_antipode_eq_zero_of_act_one_eq_zero {α : H →ₗ[k] A →ₗ[k] A}
    (hα : IsPartialAction α) {g : H} (hg : IsGroupLikeElem k g) (h0 : α g 1 = 0) (a : A) :
    α (HopfAlgebra.antipode k g) a = 0 :=
  hα.act_inv_eq_zero_of_act_one_eq_zero (u := GroupLike.toUnits k ⟨g, hg⟩) hg h0 a

end HopfGroupLike

section Witnesses

private lemma zmod2_mul_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hx : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := by
    generalize Multiplicative.toAdd x = y
    fin_cases y
    · left; rfl
    · right; rfl
  rcases hx with h | h
  · left; exact Multiplicative.toAdd.injective (by simpa using h)
  · right; exact Multiplicative.toAdd.injective (by simpa using h)

private lemma comul_single_zmod2 (x : Multiplicative (ZMod 2)) (c : ℚ) :
    Coalgebra.comul (R := ℚ) (MonoidAlgebra.single x c) =
      c • (MonoidAlgebra.single x (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single x (1 : ℚ)) := by
  have hsc : MonoidAlgebra.single x c = c • MonoidAlgebra.single x (1 : ℚ) := by
    rw [MonoidAlgebra.smul_single', mul_one]
  rw [hsc, map_smul, MonoidAlgebra.comul_single, Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, _root_.TensorProduct.map_tmul]
  rfl

/-- Canonical symmetric, non-global partial action of $\mathbb{Q}[C_2]$ on $\mathbb{Q}$ sending
$1 \mapsto \mathrm{id}_{\mathbb{Q}}$ and the nontrivial group element $g \mapsto 0$. -/
noncomputable def zmod2RatPartialAction :
    MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ :=
  (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ).constr ℚ fun x ↦
    if x = 1 then LinearMap.id else 0

/-- Evaluation of `zmod2RatPartialAction` on a single group-algebra term `single x c`. -/
@[simp]
theorem zmod2RatPartialAction_single (x : Multiplicative (ZMod 2)) (c a : ℚ) :
    zmod2RatPartialAction (MonoidAlgebra.single x c) a = if x = 1 then c * a else 0 := by
  have hsc : MonoidAlgebra.single x c =
      c • MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ x := by
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.smul_single', mul_one]
  rw [hsc, map_smul, LinearMap.smul_apply]
  change c * ((MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ).constr ℚ
    (fun y : Multiplicative (ZMod 2) ↦ if y = 1 then (LinearMap.id : ℚ →ₗ[ℚ] ℚ) else 0)
    (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ x) a) = _
  rw [Module.Basis.constr_basis]; split_ifs <;> simp

/-- `zmod2RatPartialAction` is a symmetric partial action of $\mathbb{Q}[C_2]$ on $\mathbb{Q}$. -/
theorem isSymmetricPartialAction_zmod2RatPartialAction :
    IsSymmetricPartialAction zmod2RatPartialAction := by
  have hone : ∀ a : ℚ, zmod2RatPartialAction 1 a = a := fun a ↦ by
    rw [MonoidAlgebra.one_def, zmod2RatPartialAction_single]; simp
  have hmul : ∀ (h : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) (a b : ℚ),
      zmod2RatPartialAction h (a * b) =
        partialActMul zmod2RatPartialAction (Coalgebra.comul h) a b := fun h a b ↦ by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add h₁ h₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | single x c =>
      rw [comul_single_zmod2, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        partialActMul_tmul, zmod2RatPartialAction_single, zmod2RatPartialAction_single,
        zmod2RatPartialAction_single]
      split_ifs <;> simp
  have hact : ∀ (h g : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) (a : ℚ),
      zmod2RatPartialAction h (zmod2RatPartialAction g a) =
        partialActComp zmod2RatPartialAction (Coalgebra.comul h) g a := fun h g a ↦ by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add h₁ h₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | single x c =>
      rw [comul_single_zmod2, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        partialActComp_tmul, zmod2RatPartialAction_single, zmod2RatPartialAction_single]
      split_ifs with hx
      · subst hx; rw [← MonoidAlgebra.one_def, one_mul]; simp
      · simp
  refine ⟨⟨hone, hmul, hact⟩, fun h g a ↦ ?_⟩
  rw [hact]
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single x c =>
    rw [comul_single_zmod2, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, LinearMap.smul_apply, LinearMap.smul_apply, partialActComp_tmul,
      partialActCompSymm_tmul, mul_comm]

/-- `zmod2RatPartialAction` is not a global action, witnessing strictness of
`IsGlobalAction ⊂ IsSymmetricPartialAction` on nontrivial carriers. -/
theorem not_isGlobalAction_zmod2RatPartialAction :
    ¬ IsGlobalAction zmod2RatPartialAction := fun h ↦ by
  have hg := h.act_one (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ))
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [zmod2RatPartialAction_single, h10] at hg

/-- The zero linear map is not a partial action on a nontrivial algebra, giving a negative
witness for `Bialgebra.IsPartialAction`. -/
theorem not_isPartialAction_zero_zmod2Rat :
    ¬ IsPartialAction (0 : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) := fun h ↦ by
  have := h.one_act 1; simp at this

/-- The $\mathbb{Q}$-subalgebra of $2 \times 2$ upper-triangular matrices over $\mathbb{Q}$. -/
def upperTriangularRat : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {M | M 1 0 = 0}
  mul_mem' {A B} hA hB := by
    change A 1 0 = 0 at hA; change B 1 0 = 0 at hB
    change (A * B) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
  one_mem' := by simp
  add_mem' {A B} hA hB := by
    change A 1 0 = 0 at hA; change B 1 0 = 0 at hB
    change A 1 0 + B 1 0 = 0
    rw [hA, hB, add_zero]
  zero_mem' := by simp
  algebraMap_mem' r := by simp [Algebra.algebraMap_eq_smul_one]

/-- Membership in `upperTriangularRat` is vanishing of the lower-left entry `M 1 0`. -/
@[simp, grind =]
theorem mem_upperTriangularRat_iff (M : Matrix (Fin 2) (Fin 2) ℚ) :
    M ∈ upperTriangularRat ↔ M 1 0 = 0 := Iff.rfl

instance : Nontrivial upperTriangularRat :=
  ⟨⟨1, 0, fun h ↦ by have := congrArg (fun x : upperTriangularRat ↦ x.1 0 0) h; simp at this⟩⟩

/-- The non-central idempotent $e_{22} = \mathrm{diag}(0, 1)$ in `upperTriangularRat`. -/
def upperTriangularE22 : upperTriangularRat :=
  ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (1 : ℚ) else 0, by simp⟩

private lemma upperTriangularE22_mul_mul (M : upperTriangularRat) :
    upperTriangularE22 * M * upperTriangularE22 = upperTriangularE22 * M := by
  apply Subtype.ext; ext i j
  have hM : M.1 1 0 = 0 := M.2
  fin_cases i <;> fin_cases j <;> simp [upperTriangularE22, Matrix.mul_apply, hM]

private lemma upperTriangularE22_mul_self :
    upperTriangularE22 * upperTriangularE22 = upperTriangularE22 := by
  simpa using upperTriangularE22_mul_mul 1

/-- Partial action of $\mathbb{Q}[C_2]$ on `upperTriangularRat` sending $1 \mapsto \mathrm{id}$
and $g \mapsto (M \mapsto e_{22} M)$; this partial action is genuinely non-symmetric. -/
noncomputable def zmod2UpperTriangularPartialAction :
    MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ]
      upperTriangularRat →ₗ[ℚ] upperTriangularRat :=
  (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ).constr ℚ fun x ↦
    if x = 1 then LinearMap.id else LinearMap.mulLeft ℚ upperTriangularE22

/-- Evaluation of `zmod2UpperTriangularPartialAction` on `single x c`. -/
@[simp]
theorem zmod2UpperTriangularPartialAction_single (x : Multiplicative (ZMod 2)) (c : ℚ)
    (M : upperTriangularRat) :
    zmod2UpperTriangularPartialAction (MonoidAlgebra.single x c) M =
      if x = 1 then c • M else c • (upperTriangularE22 * M) := by
  have hsc : MonoidAlgebra.single x c =
      c • MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ x := by
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.smul_single', mul_one]
  rw [hsc, map_smul, LinearMap.smul_apply]
  change c • ((MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ).constr ℚ
    (fun y : Multiplicative (ZMod 2) ↦
      if y = 1 then (LinearMap.id : upperTriangularRat →ₗ[ℚ] upperTriangularRat)
      else LinearMap.mulLeft ℚ upperTriangularE22)
    (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ x) M) = _
  rw [Module.Basis.constr_basis]; split_ifs <;> simp

/-- `zmod2UpperTriangularPartialAction` is a valid partial action of $\mathbb{Q}[C_2]$ on
`upperTriangularRat`. -/
theorem isPartialAction_zmod2UpperTriangularPartialAction :
    IsPartialAction zmod2UpperTriangularPartialAction where
  one_act M := by rw [MonoidAlgebra.one_def, zmod2UpperTriangularPartialAction_single]; simp
  act_mul h M N := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add h₁ h₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | single x c =>
      rw [comul_single_zmod2, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        partialActMul_tmul, zmod2UpperTriangularPartialAction_single,
        zmod2UpperTriangularPartialAction_single, zmod2UpperTriangularPartialAction_single]
      split_ifs
      · simp
      · simp only [one_smul]
        rw [← mul_assoc (upperTriangularE22 * M), upperTriangularE22_mul_mul, mul_assoc]
  act_act h g M := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add h₁ h₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | single x c =>
      rw [comul_single_zmod2, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        partialActComp_tmul, zmod2UpperTriangularPartialAction_single,
        zmod2UpperTriangularPartialAction_single]
      split_ifs with hx
      · subst hx; rw [← MonoidAlgebra.one_def, one_mul]; simp
      · simp only [one_smul, mul_one]
        induction g using MonoidAlgebra.induction_linear with
        | zero => simp
        | add g₁ g₂ ih₁ ih₂ => simp [mul_add, ih₁, ih₂]
        | single y d =>
          rw [MonoidAlgebra.single_mul_single, one_mul, zmod2UpperTriangularPartialAction_single,
            zmod2UpperTriangularPartialAction_single]
          rcases zmod2_mul_cases x with rfl | rfl
          · exact absurd rfl hx
          · rcases zmod2_mul_cases y with rfl | rfl
            · simp [hx, ← mul_assoc, upperTriangularE22_mul_self]
            · have hmul1 :
                  Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
                Multiplicative.toAdd.injective
                  (by simp only [toAdd_mul, toAdd_ofAdd, toAdd_one]; decide)
              simp [hx, hmul1, ← mul_assoc, upperTriangularE22_mul_self]

/-- `zmod2UpperTriangularPartialAction` is not symmetric, witnessing strictness of
`IsSymmetricPartialAction ⊂ IsPartialAction` on nontrivial carriers. -/
theorem not_isSymmetricPartialAction_zmod2UpperTriangularPartialAction :
    ¬ IsSymmetricPartialAction zmod2UpperTriangularPartialAction := fun hS ↦ by
  let g : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) :=
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1
  let e12 : upperTriangularRat :=
    ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℚ) else 0, by simp⟩
  have hgg : g * g = 1 := by
    change MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ) *
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ) = 1
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.one_def]
    congr 1
  have h := hS.act_act_symm g g e12
  rw [comul_single_zmod2, one_smul, partialActCompSymm_tmul, hgg] at h
  have hval := congrArg (fun x : upperTriangularRat ↦ x.1 0 1) h
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [g, e12, upperTriangularE22, h10, MonoidAlgebra.one_def, Matrix.mul_apply] at hval

end Witnesses

end Bialgebra
