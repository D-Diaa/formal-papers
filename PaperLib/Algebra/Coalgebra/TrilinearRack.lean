module

public import PaperLib.Algebra.Coalgebra.Basic
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.Coalgebra.Hom
public import Mathlib.RingTheory.Coalgebra.TensorProduct

import TauCeti.Algebra.Coalgebra.Basic

/-!
# Trilinear Shelves and Trilinear Racks on Coalgebras

This module develops the coalgebraic theory of trilinear (ternary) shelves and trilinear racks
over arbitrary commutative semirings:

1. **Trilinear shelves and trilinear racks (`Coalgebra.IsTrilinearShelf`,
   `Coalgebra.IsTrilinearRack`, `Coalgebra.IsTrilinearRackHom`)**: coalgebraic ternary
   self-distributivity
   `T(T(x, y, z), u, v) = T(T(x, u_{(1)}, v_{(1)}), T(y, u_{(2)}, v_{(2)}),`
   `T(z, u_{(3)}, v_{(3)}))`, twisted trilinear rack invertibility
   `invT(T(x, y_{(2)}, z_{(2)}), z_{(1)}, y_{(1)}) = (ε y * ε z) • x =
   T(invT(x, y_{(2)}, z_{(2)}), z_{(1)}, y_{(1)})`, automatic preservation of `invT` by trilinear
   rack homomorphisms (`Coalgebra.IsTrilinearRackHom.invT`), and uniqueness of `invT`
   (`Coalgebra.IsTrilinearRack.invT_unique`).
2. **Canonical models and `[Nontrivial]` witnesses**: the trivial trilinear rack on any coalgebra
   (`Coalgebra.trivialTrilinearRackAct`), permutation trilinear racks on set-like coalgebras
   `X →₀ R` (`Finsupp.permTrilinearRackAct`), and the right-projection trilinear shelf
   (`Coalgebra.rightProjTrilinearShelfAct`) witnessing on `Fin 2 →₀ R` (for `[Nontrivial R]` and
   in particular over `ℚ`) that `Coalgebra.IsTrilinearShelf` is strictly weaker than
   `Coalgebra.IsTrilinearRack`.

All declarations in this module hold under standard Lean axioms.

## Main declarations

- `Coalgebra.IsTrilinearShelf`, `Coalgebra.isTrilinearShelf_def`, `Coalgebra.isTrilinearShelf_iff`,
  `Coalgebra.isTrilinearShelf_iff_tmul`, `Coalgebra.IsTrilinearShelf.self_distrib₃_repr_right`,
  `Coalgebra.IsTrilinearShelf.self_distrib₃_repr_left`,
  `Coalgebra.IsTrilinearShelf.self_distrib₃_of_isGroupLikeElem`.
- `Coalgebra.IsTrilinearRack`, `Coalgebra.isTrilinearRack_def`, `Coalgebra.isTrilinearRack_iff`,
  `Coalgebra.isTrilinearRack_iff_tmul`, `Coalgebra.IsTrilinearRack.isTrilinearShelf_left`,
  `Coalgebra.IsTrilinearRack.isTrilinearShelf_right`, `Coalgebra.IsTrilinearRack.symm`,
  `Coalgebra.IsTrilinearRack.invT_T_repr`, `Coalgebra.IsTrilinearRack.T_invT_repr`.
- `Coalgebra.IsTrilinearRackHom`, `Coalgebra.isTrilinearRackHom_def`,
  `Coalgebra.isTrilinearRackHom_iff`, `Coalgebra.isTrilinearRackHom_iff_tmul`,
  `Coalgebra.IsTrilinearRackHom.id`, `Coalgebra.IsTrilinearRackHom.map_tmul`,
  `Coalgebra.IsTrilinearRackHom.comp`, `Coalgebra.IsTrilinearRackHom.invT`,
  `Coalgebra.IsTrilinearRack.invT_unique`.
- `Coalgebra.trivialTrilinearRackAct`, `Coalgebra.isTrilinearShelf_trivial`,
  `Coalgebra.isTrilinearRack_trivial`, `Finsupp.permTrilinearRackAct`,
  `Finsupp.isTrilinearShelf_permTrilinearRackAct`, `Finsupp.isTrilinearRack_permTrilinearRackAct`,
  `Finsupp.permTrilinearRackAct_swap_fin_two_ne_trivial`,
  `Coalgebra.rightProjTrilinearShelfAct`, `Coalgebra.isTrilinearShelf_rightProjTrilinearShelfAct`,
  `Finsupp.not_exists_isTrilinearRack_rightProjTrilinearShelfAct_fin_two`,
  `Finsupp.not_exists_isTrilinearRack_rightProjTrilinearShelfAct_fin_two_rat`.
-/

public section

open scoped TensorProduct

namespace Coalgebra

section TrilinearShelfAndRack

variable (R C : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- A coalgebra homomorphism `T : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C` is a trilinear shelf on the
`R`-coalgebra `C` if it satisfies the coalgebraic ternary self-distributivity identity
`T(T(x, y, z), u, v) = T(T(x, u_{(1)}, v_{(1)}), T(y, u_{(2)}, v_{(2)}), T(z, u_{(3)}, v_{(3)}))`
as `R`-linear maps `((C ⊗[R] (C ⊗[R] C)) ⊗[R] (C ⊗[R] C)) →ₗ[R] C`. -/
def IsTrilinearShelf (T : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C) : Prop :=
  T.toLinearMap ∘ₗ _root_.TensorProduct.map T.toLinearMap LinearMap.id =
    T.toLinearMap ∘ₗ _root_.TensorProduct.map T.toLinearMap
        (_root_.TensorProduct.map T.toLinearMap T.toLinearMap) ∘ₗ
      _root_.TensorProduct.map LinearMap.id
        (_root_.TensorProduct.tensorTensorTensorComm R C C (C ⊗[R] C) (C ⊗[R] C)).toLinearMap ∘ₗ
      (_root_.TensorProduct.tensorTensorTensorComm R C (C ⊗[R] C) (C ⊗[R] C)
        ((C ⊗[R] C) ⊗[R] (C ⊗[R] C))).toLinearMap ∘ₗ
      _root_.TensorProduct.map LinearMap.id
        (_root_.TensorProduct.map LinearMap.id
            (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap ∘ₗ
          (_root_.TensorProduct.tensorTensorTensorComm
            R C (C ⊗[R] C) C (C ⊗[R] C)).toLinearMap ∘ₗ
          _root_.TensorProduct.map
            ((comul (R := R) (A := C)).lTensor C ∘ₗ comul (R := R) (A := C))
            ((comul (R := R) (A := C)).lTensor C ∘ₗ comul (R := R) (A := C)))

/-- Definitional unfolding of `Coalgebra.IsTrilinearShelf`. -/
theorem isTrilinearShelf_def (T : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C) :
    IsTrilinearShelf R C T =
      (T.toLinearMap ∘ₗ _root_.TensorProduct.map T.toLinearMap LinearMap.id =
        T.toLinearMap ∘ₗ _root_.TensorProduct.map T.toLinearMap
            (_root_.TensorProduct.map T.toLinearMap T.toLinearMap) ∘ₗ
          _root_.TensorProduct.map LinearMap.id
            (_root_.TensorProduct.tensorTensorTensorComm R C C (C ⊗[R] C) (C ⊗[R] C)).toLinearMap ∘ₗ
          (_root_.TensorProduct.tensorTensorTensorComm R C (C ⊗[R] C) (C ⊗[R] C)
            ((C ⊗[R] C) ⊗[R] (C ⊗[R] C))).toLinearMap ∘ₗ
          _root_.TensorProduct.map LinearMap.id
            (_root_.TensorProduct.map LinearMap.id
                (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap ∘ₗ
              (_root_.TensorProduct.tensorTensorTensorComm
                R C (C ⊗[R] C) C (C ⊗[R] C)).toLinearMap ∘ₗ
              _root_.TensorProduct.map
                ((comul (R := R) (A := C)).lTensor C ∘ₗ comul (R := R) (A := C))
                ((comul (R := R) (A := C)).lTensor C ∘ₗ comul (R := R) (A := C)))) := (rfl)

/-- Equivalence characterization of `Coalgebra.IsTrilinearShelf`. -/
theorem isTrilinearShelf_iff (T : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C) :
    IsTrilinearShelf R C T ↔
      T.toLinearMap ∘ₗ _root_.TensorProduct.map T.toLinearMap LinearMap.id =
        T.toLinearMap ∘ₗ _root_.TensorProduct.map T.toLinearMap
            (_root_.TensorProduct.map T.toLinearMap T.toLinearMap) ∘ₗ
          _root_.TensorProduct.map LinearMap.id
            (_root_.TensorProduct.tensorTensorTensorComm R C C (C ⊗[R] C) (C ⊗[R] C)).toLinearMap ∘ₗ
          (_root_.TensorProduct.tensorTensorTensorComm R C (C ⊗[R] C) (C ⊗[R] C)
            ((C ⊗[R] C) ⊗[R] (C ⊗[R] C))).toLinearMap ∘ₗ
          _root_.TensorProduct.map LinearMap.id
            (_root_.TensorProduct.map LinearMap.id
                (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap ∘ₗ
              (_root_.TensorProduct.tensorTensorTensorComm
                R C (C ⊗[R] C) C (C ⊗[R] C)).toLinearMap ∘ₗ
              _root_.TensorProduct.map
                ((comul (R := R) (A := C)).lTensor C ∘ₗ comul (R := R) (A := C))
                ((comul (R := R) (A := C)).lTensor C ∘ₗ comul (R := R) (A := C))) := (Iff.rfl)

private lemma fourfold_tmul_ext {M₁ M₂ M₃ M₄ M₅ N : Type*}
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid M₄] [Module R M₄]
    [AddCommMonoid M₅] [Module R M₅] [AddCommMonoid N] [Module R N]
    {f g : ((M₁ ⊗[R] (M₂ ⊗[R] M₃)) ⊗[R] (M₄ ⊗[R] M₅)) →ₗ[R] N}
    (h : ∀ x y z u v, f ((x ⊗ₜ[R] (y ⊗ₜ[R] z)) ⊗ₜ[R] (u ⊗ₜ[R] v)) =
      g ((x ⊗ₜ[R] (y ⊗ₜ[R] z)) ⊗ₜ[R] (u ⊗ₜ[R] v))) : f = g := by
  refine _root_.TensorProduct.ext' fun a b ↦ ?_
  induction a using _root_.TensorProduct.inductionOn with
  | tmul x yz =>
    induction yz using _root_.TensorProduct.inductionOn with
    | tmul y z =>
      induction b using _root_.TensorProduct.inductionOn with
      | tmul u v => exact h x y z u v
      | add b₁ b₂ hb₁ hb₂ =>
        simp [_root_.TensorProduct.tmul_add, hb₁, hb₂]
    | add p₁ p₂ hp₁ hp₂ =>
      simp [_root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul, hp₁, hp₂]
  | add a₁ a₂ ha₁ ha₂ =>
    simp [_root_.TensorProduct.add_tmul, ha₁, ha₂]

/-- Pure-tensor characterization of `Coalgebra.IsTrilinearShelf`. -/
theorem isTrilinearShelf_iff_tmul (T : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C) :
    IsTrilinearShelf R C T ↔
      ∀ x y z u v : C,
        T (T (x ⊗ₜ[R] (y ⊗ₜ[R] z)) ⊗ₜ[R] (u ⊗ₜ[R] v)) =
          (T.toLinearMap ∘ₗ _root_.TensorProduct.map T.toLinearMap
              (_root_.TensorProduct.map T.toLinearMap T.toLinearMap) ∘ₗ
            _root_.TensorProduct.map LinearMap.id
              (_root_.TensorProduct.tensorTensorTensorComm
                R C C (C ⊗[R] C) (C ⊗[R] C)).toLinearMap ∘ₗ
            (_root_.TensorProduct.tensorTensorTensorComm R C (C ⊗[R] C) (C ⊗[R] C)
              ((C ⊗[R] C) ⊗[R] (C ⊗[R] C))).toLinearMap ∘ₗ
            _root_.TensorProduct.map LinearMap.id
              (_root_.TensorProduct.map LinearMap.id
                  (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap ∘ₗ
                (_root_.TensorProduct.tensorTensorTensorComm R C (C ⊗[R] C) C
                  (C ⊗[R] C)).toLinearMap))
          ((x ⊗ₜ[R] (y ⊗ₜ[R] z)) ⊗ₜ[R]
            ((comul (R := R) (A := C)).lTensor C (comul (R := R) u) ⊗ₜ[R]
              (comul (R := R) (A := C)).lTensor C (comul (R := R) v))) := by
  rw [isTrilinearShelf_iff]
  exact ⟨fun h x y z u v ↦ DFunLike.congr_fun h ((x ⊗ₜ[R] (y ⊗ₜ[R] z)) ⊗ₜ[R] (u ⊗ₜ[R] v)),
    fun h ↦ fourfold_tmul_ext R h⟩

/-- A pair of coalgebra homomorphisms `T invT : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C` forms a trilinear
rack on `C` if both `T` and `invT` are trilinear shelves and satisfy the twisted inverse identities
`invT(T(x, y_{(2)}, z_{(2)}), z_{(1)}, y_{(1)}) = (ε y * ε z) • x =
T(invT(x, y_{(2)}, z_{(2)}), z_{(1)}, y_{(1)})`. -/
def IsTrilinearRack (T invT : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C) : Prop :=
  IsTrilinearShelf R C T ∧
    IsTrilinearShelf R C invT ∧
    invT.toLinearMap ∘ₗ _root_.TensorProduct.map T.toLinearMap LinearMap.id ∘ₗ
        (_root_.TensorProduct.assoc R C (C ⊗[R] C) (C ⊗[R] C)).symm.toLinearMap ∘ₗ
        _root_.TensorProduct.map LinearMap.id
          (_root_.TensorProduct.map LinearMap.id (_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ
            (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap ∘ₗ
            _root_.TensorProduct.map
              ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C))
              ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C))) =
      (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ
        _root_.TensorProduct.map LinearMap.id
          ((_root_.TensorProduct.lid R R).toLinearMap ∘ₗ
            _root_.TensorProduct.map (counit (R := R) (A := C)) (counit (R := R) (A := C))) ∧
    T.toLinearMap ∘ₗ _root_.TensorProduct.map invT.toLinearMap LinearMap.id ∘ₗ
        (_root_.TensorProduct.assoc R C (C ⊗[R] C) (C ⊗[R] C)).symm.toLinearMap ∘ₗ
        _root_.TensorProduct.map LinearMap.id
          (_root_.TensorProduct.map LinearMap.id (_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ
            (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap ∘ₗ
            _root_.TensorProduct.map
              ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C))
              ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C))) =
      (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ
        _root_.TensorProduct.map LinearMap.id
          ((_root_.TensorProduct.lid R R).toLinearMap ∘ₗ
            _root_.TensorProduct.map (counit (R := R) (A := C)) (counit (R := R) (A := C)))

/-- Definitional unfolding of `Coalgebra.IsTrilinearRack`. -/
theorem isTrilinearRack_def (T invT : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C) :
    IsTrilinearRack R C T invT =
      (IsTrilinearShelf R C T ∧
        IsTrilinearShelf R C invT ∧
        invT.toLinearMap ∘ₗ _root_.TensorProduct.map T.toLinearMap LinearMap.id ∘ₗ
            (_root_.TensorProduct.assoc R C (C ⊗[R] C) (C ⊗[R] C)).symm.toLinearMap ∘ₗ
            _root_.TensorProduct.map LinearMap.id
              (_root_.TensorProduct.map LinearMap.id
                  (_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ
                (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap ∘ₗ
                _root_.TensorProduct.map
                  ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C))
                  ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C))) =
          (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ
            _root_.TensorProduct.map LinearMap.id
              ((_root_.TensorProduct.lid R R).toLinearMap ∘ₗ
                _root_.TensorProduct.map (counit (R := R) (A := C))
                  (counit (R := R) (A := C))) ∧
        T.toLinearMap ∘ₗ _root_.TensorProduct.map invT.toLinearMap LinearMap.id ∘ₗ
            (_root_.TensorProduct.assoc R C (C ⊗[R] C) (C ⊗[R] C)).symm.toLinearMap ∘ₗ
            _root_.TensorProduct.map LinearMap.id
              (_root_.TensorProduct.map LinearMap.id
                  (_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ
                (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap ∘ₗ
                _root_.TensorProduct.map
                  ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C))
                  ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C))) =
          (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ
            _root_.TensorProduct.map LinearMap.id
              ((_root_.TensorProduct.lid R R).toLinearMap ∘ₗ
                _root_.TensorProduct.map (counit (R := R) (A := C))
                  (counit (R := R) (A := C)))) := (rfl)

/-- Equivalence characterization of `Coalgebra.IsTrilinearRack`. -/
theorem isTrilinearRack_iff (T invT : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C) :
    IsTrilinearRack R C T invT ↔
      IsTrilinearShelf R C T ∧
        IsTrilinearShelf R C invT ∧
        invT.toLinearMap ∘ₗ _root_.TensorProduct.map T.toLinearMap LinearMap.id ∘ₗ
            (_root_.TensorProduct.assoc R C (C ⊗[R] C) (C ⊗[R] C)).symm.toLinearMap ∘ₗ
            _root_.TensorProduct.map LinearMap.id
              (_root_.TensorProduct.map LinearMap.id
                  (_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ
                (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap ∘ₗ
                _root_.TensorProduct.map
                  ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C))
                  ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C))) =
          (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ
            _root_.TensorProduct.map LinearMap.id
              ((_root_.TensorProduct.lid R R).toLinearMap ∘ₗ
                _root_.TensorProduct.map (counit (R := R) (A := C))
                  (counit (R := R) (A := C))) ∧
        T.toLinearMap ∘ₗ _root_.TensorProduct.map invT.toLinearMap LinearMap.id ∘ₗ
            (_root_.TensorProduct.assoc R C (C ⊗[R] C) (C ⊗[R] C)).symm.toLinearMap ∘ₗ
            _root_.TensorProduct.map LinearMap.id
              (_root_.TensorProduct.map LinearMap.id
                  (_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ
                (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap ∘ₗ
                _root_.TensorProduct.map
                  ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C))
                  ((_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ comul (R := R) (A := C))) =
          (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ
            _root_.TensorProduct.map LinearMap.id
              ((_root_.TensorProduct.lid R R).toLinearMap ∘ₗ
                _root_.TensorProduct.map (counit (R := R) (A := C))
                  (counit (R := R) (A := C))) := (Iff.rfl)

/-- Pure-tensor characterization of `Coalgebra.IsTrilinearRack`. -/
theorem isTrilinearRack_iff_tmul (T invT : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C) :
    IsTrilinearRack R C T invT ↔
      IsTrilinearShelf R C T ∧
        IsTrilinearShelf R C invT ∧
        (∀ x y z : C,
          (invT.toLinearMap ∘ₗ _root_.TensorProduct.map T.toLinearMap LinearMap.id ∘ₗ
              (_root_.TensorProduct.assoc R C (C ⊗[R] C) (C ⊗[R] C)).symm.toLinearMap ∘ₗ
              _root_.TensorProduct.map LinearMap.id
                (_root_.TensorProduct.map LinearMap.id
                    (_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ
                  (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap))
            (x ⊗ₜ[R] (_root_.TensorProduct.comm R C C (comul (R := R) y) ⊗ₜ[R]
              _root_.TensorProduct.comm R C C (comul (R := R) z))) =
            (counit (R := R) y * counit (R := R) z) • x) ∧
        (∀ x y z : C,
          (T.toLinearMap ∘ₗ _root_.TensorProduct.map invT.toLinearMap LinearMap.id ∘ₗ
              (_root_.TensorProduct.assoc R C (C ⊗[R] C) (C ⊗[R] C)).symm.toLinearMap ∘ₗ
              _root_.TensorProduct.map LinearMap.id
                (_root_.TensorProduct.map LinearMap.id
                    (_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ
                  (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap))
            (x ⊗ₜ[R] (_root_.TensorProduct.comm R C C (comul (R := R) y) ⊗ₜ[R]
              _root_.TensorProduct.comm R C C (comul (R := R) z))) =
            (counit (R := R) y * counit (R := R) z) • x) := by
  rw [isTrilinearRack_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_ <;>
  · refine ⟨fun h x y z ↦ ?_, fun h ↦ _root_.TensorProduct.ext_threefold' fun x y z ↦ ?_⟩
    · simpa [smul_eq_mul] using DFunLike.congr_fun h (x ⊗ₜ[R] (y ⊗ₜ[R] z))
    · simpa [smul_eq_mul] using h x y z

variable {R C}

private lemma lTensor_comul_repr {u : C} {ι₁ ι₂ : Type*}
    (ru : Repr R u ι₁) (rur : ∀ i, Repr R (ru.right i) ι₂) :
    (comul (R := R) (A := C)).lTensor C (comul (R := R) u) =
      ∑ i ∈ ru.index, ∑ j ∈ (rur i).index,
        ru.left i ⊗ₜ[R] ((rur i).left j ⊗ₜ[R] (rur i).right j) := by
  rw [← ru.eq, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.lTensor_tmul, ← (rur i).eq, _root_.TensorProduct.tmul_sum]

private lemma map_repr_double_sum {M : Type*} [AddCommMonoid M] [Module R M]
    (Ψ : ((C ⊗[R] (C ⊗[R] C)) ⊗[R]
      ((C ⊗[R] (C ⊗[R] C)) ⊗[R] (C ⊗[R] (C ⊗[R] C)))) →ₗ[R] M)
    (t : C ⊗[R] (C ⊗[R] C)) {u v : C} {ι₁ ι₂ ι₃ ι₄ : Type*}
    (ru : Repr R u ι₁) (rur : ∀ i, Repr R (ru.right i) ι₂)
    (rv : Repr R v ι₃) (rvr : ∀ a, Repr R (rv.right a) ι₄) :
    Ψ (t ⊗ₜ[R]
        ((∑ i ∈ ru.index, ∑ j ∈ (rur i).index,
            ru.left i ⊗ₜ[R] ((rur i).left j ⊗ₜ[R] (rur i).right j)) ⊗ₜ[R]
          (∑ a ∈ rv.index, ∑ b ∈ (rvr a).index,
            rv.left a ⊗ₜ[R] ((rvr a).left b ⊗ₜ[R] (rvr a).right b)))) =
      ∑ i ∈ ru.index, ∑ j ∈ (rur i).index, ∑ a ∈ rv.index, ∑ b ∈ (rvr a).index,
        Ψ (t ⊗ₜ[R]
          ((ru.left i ⊗ₜ[R] ((rur i).left j ⊗ₜ[R] (rur i).right j)) ⊗ₜ[R]
            (rv.left a ⊗ₜ[R] ((rvr a).left b ⊗ₜ[R] (rvr a).right b)))) := by
  rw [_root_.TensorProduct.sum_tmul, _root_.TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.TensorProduct.sum_tmul, _root_.TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [_root_.TensorProduct.tmul_sum, _root_.TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [_root_.TensorProduct.tmul_sum, _root_.TensorProduct.tmul_sum, map_sum]

private lemma shelf_eq_of_double_sum {T : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C}
    {x y z u v : C} {ι₁ ι₂ ι₃ ι₄ : Type*}
    (ru : Repr R u ι₁) (rur : ∀ i, Repr R (ru.right i) ι₂)
    (rv : Repr R v ι₃) (rvr : ∀ a, Repr R (rv.right a) ι₄) (w : C)
    (h1 : (∑ i ∈ ru.index, ∑ j ∈ (rur i).index, ∑ a ∈ rv.index, ∑ b ∈ (rvr a).index,
      T (T (x ⊗ₜ[R] (ru.left i ⊗ₜ[R] rv.left a)) ⊗ₜ[R]
        (T (y ⊗ₜ[R] ((rur i).left j ⊗ₜ[R] (rvr a).left b)) ⊗ₜ[R]
          T (z ⊗ₜ[R] ((rur i).right j ⊗ₜ[R] (rvr a).right b))))) = w)
    (h2 : T (T (x ⊗ₜ[R] (y ⊗ₜ[R] z)) ⊗ₜ[R] (u ⊗ₜ[R] v)) = w) :
    T (T (x ⊗ₜ[R] (y ⊗ₜ[R] z)) ⊗ₜ[R] (u ⊗ₜ[R] v)) =
      (T.toLinearMap ∘ₗ _root_.TensorProduct.map T.toLinearMap
          (_root_.TensorProduct.map T.toLinearMap T.toLinearMap) ∘ₗ
        _root_.TensorProduct.map LinearMap.id
          (_root_.TensorProduct.tensorTensorTensorComm
            R C C (C ⊗[R] C) (C ⊗[R] C)).toLinearMap ∘ₗ
        (_root_.TensorProduct.tensorTensorTensorComm R C (C ⊗[R] C) (C ⊗[R] C)
          ((C ⊗[R] C) ⊗[R] (C ⊗[R] C))).toLinearMap ∘ₗ
        _root_.TensorProduct.map LinearMap.id
          (_root_.TensorProduct.map LinearMap.id
              (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap ∘ₗ
            (_root_.TensorProduct.tensorTensorTensorComm R C (C ⊗[R] C) C
              (C ⊗[R] C)).toLinearMap))
      ((x ⊗ₜ[R] (y ⊗ₜ[R] z)) ⊗ₜ[R]
        ((comul (R := R) (A := C)).lTensor C (comul (R := R) u) ⊗ₜ[R]
          (comul (R := R) (A := C)).lTensor C (comul (R := R) v))) := by
  rw [lTensor_comul_repr ru rur, lTensor_comul_repr rv rvr, map_repr_double_sum _ _ ru rur rv rvr]
  exact h2.trans h1.symm

/-- Sweedler `Coalgebra.Repr` evaluation of the ternary self-distributive law using right-iterated
coproduct representations `(id ⊗ Δ) ∘ Δ` on `u` and `v`. -/
theorem IsTrilinearShelf.self_distrib₃_repr_right {T : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C}
    (h : IsTrilinearShelf R C T) (x y z : C) {u v : C} {ι₁ ι₂ ι₃ ι₄ : Type*}
    (ru : Repr R u ι₁) (rur : ∀ i, Repr R (ru.right i) ι₂)
    (rv : Repr R v ι₃) (rvr : ∀ a, Repr R (rv.right a) ι₄) :
    T (T (x ⊗ₜ[R] (y ⊗ₜ[R] z)) ⊗ₜ[R] (u ⊗ₜ[R] v)) =
      ∑ i ∈ ru.index, ∑ j ∈ (rur i).index, ∑ a ∈ rv.index, ∑ b ∈ (rvr a).index,
        T (T (x ⊗ₜ[R] (ru.left i ⊗ₜ[R] rv.left a)) ⊗ₜ[R]
          (T (y ⊗ₜ[R] ((rur i).left j ⊗ₜ[R] (rvr a).left b)) ⊗ₜ[R]
            T (z ⊗ₜ[R] ((rur i).right j ⊗ₜ[R] (rvr a).right b)))) := by
  have h1 := (isTrilinearShelf_iff_tmul R C T).mp h x y z u v
  rw [lTensor_comul_repr ru rur, lTensor_comul_repr rv rvr] at h1
  exact h1.trans (map_repr_double_sum _ _ ru rur rv rvr)

/-- Sweedler `Coalgebra.Repr` evaluation of the ternary self-distributive law using left-iterated
coproduct representations `(Δ ⊗ id) ∘ Δ` on `u` and `v`. -/
theorem IsTrilinearShelf.self_distrib₃_repr_left {T : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C}
    (h : IsTrilinearShelf R C T) (x y z : C) {u v : C} {ι₁ ι₂ ι₃ ι₄ : Type*}
    (ru : Repr R u ι₁) (rul : ∀ i, Repr R (ru.left i) ι₂)
    (rv : Repr R v ι₃) (rvl : ∀ a, Repr R (rv.left a) ι₄) :
    T (T (x ⊗ₜ[R] (y ⊗ₜ[R] z)) ⊗ₜ[R] (u ⊗ₜ[R] v)) =
      ∑ i ∈ ru.index, ∑ j ∈ (rul i).index, ∑ a ∈ rv.index, ∑ b ∈ (rvl a).index,
        T (T (x ⊗ₜ[R] ((rul i).left j ⊗ₜ[R] (rvl a).left b)) ⊗ₜ[R]
          (T (y ⊗ₜ[R] ((rul i).right j ⊗ₜ[R] (rvl a).right b)) ⊗ₜ[R]
            T (z ⊗ₜ[R] (ru.right i ⊗ₜ[R] rv.right a)))) := by
  let rur := fun i ↦ Repr.arbitrary R (ru.right i)
  let rvr := fun a ↦ Repr.arbitrary R (rv.right a)
  have h1 := h.self_distrib₃_repr_right x y z ru rur rv rvr
  let Φ : ((C ⊗[R] (C ⊗[R] C)) ⊗[R] (C ⊗[R] (C ⊗[R] C))) →ₗ[R] C :=
    T.toLinearMap ∘ₗ
      _root_.TensorProduct.map
        (T.toLinearMap ∘ₗ _root_.TensorProduct.mk R C (C ⊗[R] C) x)
        (_root_.TensorProduct.map
          (T.toLinearMap ∘ₗ _root_.TensorProduct.mk R C (C ⊗[R] C) y)
          (T.toLinearMap ∘ₗ _root_.TensorProduct.mk R C (C ⊗[R] C) z)) ∘ₗ
      _root_.TensorProduct.map LinearMap.id
        (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap ∘ₗ
      (_root_.TensorProduct.tensorTensorTensorComm R C (C ⊗[R] C) C (C ⊗[R] C)).toLinearMap
  have hΦ (u₁ u₂ u₃ v₁ v₂ v₃ : C) :
      Φ ((u₁ ⊗ₜ[R] (u₂ ⊗ₜ[R] u₃)) ⊗ₜ[R] (v₁ ⊗ₜ[R] (v₂ ⊗ₜ[R] v₃))) =
        T (T (x ⊗ₜ[R] (u₁ ⊗ₜ[R] v₁)) ⊗ₜ[R]
          (T (y ⊗ₜ[R] (u₂ ⊗ₜ[R] v₂)) ⊗ₜ[R] T (z ⊗ₜ[R] (u₃ ⊗ₜ[R] v₃)))) := rfl
  have hco :
      Φ ((∑ i ∈ ru.index, ∑ j ∈ (rur i).index,
            ru.left i ⊗ₜ[R] ((rur i).left j ⊗ₜ[R] (rur i).right j)) ⊗ₜ[R]
          ∑ a ∈ rv.index, ∑ b ∈ (rvr a).index,
            rv.left a ⊗ₜ[R] ((rvr a).left b ⊗ₜ[R] (rvr a).right b)) =
        Φ ((∑ i ∈ ru.index, ∑ j ∈ (rul i).index,
              (rul i).left j ⊗ₜ[R] ((rul i).right j ⊗ₜ[R] ru.right i)) ⊗ₜ[R]
            ∑ a ∈ rv.index, ∑ b ∈ (rvl a).index,
              (rvl a).left b ⊗ₜ[R] ((rvl a).right b ⊗ₜ[R] rv.right a)) :=
    congrArg Φ (congrArg₂ (fun p q ↦ p ⊗ₜ[R] q)
      (Coalgebra.sum_tmul_tmul_eq ru rul rur).symm
      (Coalgebra.sum_tmul_tmul_eq rv rvl rvr).symm)
  have hL :
      Φ ((∑ i ∈ ru.index, ∑ j ∈ (rur i).index,
            ru.left i ⊗ₜ[R] ((rur i).left j ⊗ₜ[R] (rur i).right j)) ⊗ₜ[R]
          ∑ a ∈ rv.index, ∑ b ∈ (rvr a).index,
            rv.left a ⊗ₜ[R] ((rvr a).left b ⊗ₜ[R] (rvr a).right b)) =
        ∑ i ∈ ru.index, ∑ j ∈ (rur i).index, ∑ a ∈ rv.index, ∑ b ∈ (rvr a).index,
          T (T (x ⊗ₜ[R] (ru.left i ⊗ₜ[R] rv.left a)) ⊗ₜ[R]
            (T (y ⊗ₜ[R] ((rur i).left j ⊗ₜ[R] (rvr a).left b)) ⊗ₜ[R]
              T (z ⊗ₜ[R] ((rur i).right j ⊗ₜ[R] (rvr a).right b)))) := by
    rw [_root_.TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [_root_.TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [_root_.TensorProduct.tmul_sum, map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ hΦ ..
  have hR :
      Φ ((∑ i ∈ ru.index, ∑ j ∈ (rul i).index,
            (rul i).left j ⊗ₜ[R] ((rul i).right j ⊗ₜ[R] ru.right i)) ⊗ₜ[R]
          ∑ a ∈ rv.index, ∑ b ∈ (rvl a).index,
            (rvl a).left b ⊗ₜ[R] ((rvl a).right b ⊗ₜ[R] rv.right a)) =
        ∑ i ∈ ru.index, ∑ j ∈ (rul i).index, ∑ a ∈ rv.index, ∑ b ∈ (rvl a).index,
          T (T (x ⊗ₜ[R] ((rul i).left j ⊗ₜ[R] (rvl a).left b)) ⊗ₜ[R]
            (T (y ⊗ₜ[R] ((rul i).right j ⊗ₜ[R] (rvl a).right b)) ⊗ₜ[R]
              T (z ⊗ₜ[R] (ru.right i ⊗ₜ[R] rv.right a)))) := by
    rw [_root_.TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [_root_.TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [_root_.TensorProduct.tmul_sum, map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ hΦ ..
  exact h1.trans (hL.symm.trans (hco.trans hR))

/-- On group-like elements `u` and `v`, a trilinear shelf satisfies the classical ternary
self-distributivity identity
`T(T(x, y, z), u, v) = T(T(x, u, v), T(y, u, v), T(z, u, v))`. -/
theorem IsTrilinearShelf.self_distrib₃_of_isGroupLikeElem {T : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C}
    (h : IsTrilinearShelf R C T) (x y z : C) {u v : C}
    (hu : IsGroupLikeElem R u) (hv : IsGroupLikeElem R v) :
    T (T (x ⊗ₜ[R] (y ⊗ₜ[R] z)) ⊗ₜ[R] (u ⊗ₜ[R] v)) =
      T (T (x ⊗ₜ[R] (u ⊗ₜ[R] v)) ⊗ₜ[R]
        (T (y ⊗ₜ[R] (u ⊗ₜ[R] v)) ⊗ₜ[R] T (z ⊗ₜ[R] (u ⊗ₜ[R] v)))) := by
  have h1 := (isTrilinearShelf_iff_tmul R C T).mp h x y z u v
  rw [hu.comul_eq_tmul_self, LinearMap.lTensor_tmul, hu.comul_eq_tmul_self,
    hv.comul_eq_tmul_self, LinearMap.lTensor_tmul, hv.comul_eq_tmul_self] at h1
  exact h1

/-- Forward trilinear shelf projection from `Coalgebra.IsTrilinearRack`. -/
theorem IsTrilinearRack.isTrilinearShelf_left {T invT : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C}
    (h : IsTrilinearRack R C T invT) : IsTrilinearShelf R C T := h.1

/-- Inverse trilinear shelf projection from `Coalgebra.IsTrilinearRack`. -/
theorem IsTrilinearRack.isTrilinearShelf_right {T invT : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C}
    (h : IsTrilinearRack R C T invT) : IsTrilinearShelf R C invT := h.2.1

/-- Symmetry of `Coalgebra.IsTrilinearRack` under exchanging `T` and `invT`. -/
theorem IsTrilinearRack.symm {T invT : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C}
    (h : IsTrilinearRack R C T invT) : IsTrilinearRack R C invT T :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Left twisted inverse identity `invT(T(x, y_{(2)}, z_{(2)}), z_{(1)}, y_{(1)}) = (ε y * ε z) • x`
along arbitrary `Coalgebra.Repr` representations for `y` and `z`. -/
theorem IsTrilinearRack.invT_T_repr {T invT : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C}
    (h : IsTrilinearRack R C T invT) (x : C) {y z : C} {ι₁ ι₂ : Type*}
    (ry : Repr R y ι₁) (rz : Repr R z ι₂) :
    ∑ i ∈ ry.index, ∑ j ∈ rz.index,
      invT (T (x ⊗ₜ[R] (ry.right i ⊗ₜ[R] rz.right j)) ⊗ₜ[R] (rz.left j ⊗ₜ[R] ry.left i)) =
        (counit (R := R) y * counit (R := R) z) • x := by
  have h1 := ((isTrilinearRack_iff_tmul R C T invT).mp h).2.2.1 x y z
  rw [← ry.eq, ← rz.eq, map_sum, map_sum, _root_.TensorProduct.sum_tmul,
    _root_.TensorProduct.tmul_sum, map_sum] at h1
  refine h1.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_) |>.symm
  rw [_root_.TensorProduct.tmul_sum, _root_.TensorProduct.tmul_sum, map_sum]; rfl

/-- Right twisted inverse identity
`T(invT(x, y_{(2)}, z_{(2)}), z_{(1)}, y_{(1)}) = (ε y * ε z) • x` along arbitrary
`Coalgebra.Repr` representations for `y` and `z`. -/
theorem IsTrilinearRack.T_invT_repr {T invT : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C}
    (h : IsTrilinearRack R C T invT) (x : C) {y z : C} {ι₁ ι₂ : Type*}
    (ry : Repr R y ι₁) (rz : Repr R z ι₂) :
    ∑ i ∈ ry.index, ∑ j ∈ rz.index,
      T (invT (x ⊗ₜ[R] (ry.right i ⊗ₜ[R] rz.right j)) ⊗ₜ[R] (rz.left j ⊗ₜ[R] ry.left i)) =
        (counit (R := R) y * counit (R := R) z) • x :=
  h.symm.invT_T_repr x ry rz

end TrilinearShelfAndRack

section TrilinearRackHom

variable (R C₁ C₂ : Type*) [CommSemiring R]
  [AddCommMonoid C₁] [Module R C₁] [Coalgebra R C₁]
  [AddCommMonoid C₂] [Module R C₂] [Coalgebra R C₂]

/-- A coalgebra homomorphism `f : C₁ →ₗc[R] C₂` is a trilinear rack (or trilinear shelf)
homomorphism from `(C₁, T₁)` to `(C₂, T₂)` if `f ∘ T₁ = T₂ ∘ (f ⊗ (f ⊗ f))`. -/
def IsTrilinearRackHom (T₁ : (C₁ ⊗[R] (C₁ ⊗[R] C₁)) →ₗc[R] C₁)
    (T₂ : (C₂ ⊗[R] (C₂ ⊗[R] C₂)) →ₗc[R] C₂) (f : C₁ →ₗc[R] C₂) : Prop :=
  f.toLinearMap ∘ₗ T₁.toLinearMap =
    T₂.toLinearMap ∘ₗ
      _root_.TensorProduct.map f.toLinearMap (_root_.TensorProduct.map f.toLinearMap f.toLinearMap)

/-- Definitional unfolding of `Coalgebra.IsTrilinearRackHom`. -/
theorem isTrilinearRackHom_def (T₁ : (C₁ ⊗[R] (C₁ ⊗[R] C₁)) →ₗc[R] C₁)
    (T₂ : (C₂ ⊗[R] (C₂ ⊗[R] C₂)) →ₗc[R] C₂) (f : C₁ →ₗc[R] C₂) :
    IsTrilinearRackHom R C₁ C₂ T₁ T₂ f =
      (f.toLinearMap ∘ₗ T₁.toLinearMap =
        T₂.toLinearMap ∘ₗ
          _root_.TensorProduct.map f.toLinearMap
            (_root_.TensorProduct.map f.toLinearMap f.toLinearMap)) := (rfl)

/-- Equivalence characterization of `Coalgebra.IsTrilinearRackHom`. -/
theorem isTrilinearRackHom_iff (T₁ : (C₁ ⊗[R] (C₁ ⊗[R] C₁)) →ₗc[R] C₁)
    (T₂ : (C₂ ⊗[R] (C₂ ⊗[R] C₂)) →ₗc[R] C₂) (f : C₁ →ₗc[R] C₂) :
    IsTrilinearRackHom R C₁ C₂ T₁ T₂ f ↔
      f.toLinearMap ∘ₗ T₁.toLinearMap =
        T₂.toLinearMap ∘ₗ
          _root_.TensorProduct.map f.toLinearMap
            (_root_.TensorProduct.map f.toLinearMap f.toLinearMap) := (Iff.rfl)

/-- Pure-tensor characterization of `Coalgebra.IsTrilinearRackHom`. -/
theorem isTrilinearRackHom_iff_tmul (T₁ : (C₁ ⊗[R] (C₁ ⊗[R] C₁)) →ₗc[R] C₁)
    (T₂ : (C₂ ⊗[R] (C₂ ⊗[R] C₂)) →ₗc[R] C₂) (f : C₁ →ₗc[R] C₂) :
    IsTrilinearRackHom R C₁ C₂ T₁ T₂ f ↔
      ∀ x y z : C₁, f (T₁ (x ⊗ₜ[R] (y ⊗ₜ[R] z))) = T₂ (f x ⊗ₜ[R] (f y ⊗ₜ[R] f z)) := by
  rw [isTrilinearRackHom_iff]
  exact ⟨fun h x y z ↦ DFunLike.congr_fun h (x ⊗ₜ[R] (y ⊗ₜ[R] z)),
    fun h ↦ _root_.TensorProduct.ext_threefold' h⟩

/-- The identity coalgebra homomorphism is a trilinear rack homomorphism. -/
@[simp] theorem IsTrilinearRackHom.id (T : (C₁ ⊗[R] (C₁ ⊗[R] C₁)) →ₗc[R] C₁) :
    IsTrilinearRackHom R C₁ C₁ T T (CoalgHom.id R C₁) := by
  simp [isTrilinearRackHom_iff]

variable {R C₁ C₂}

/-- Pointwise evaluation `f (T₁ (x ⊗ₜ (y ⊗ₜ z))) = T₂ (f x ⊗ₜ (f y ⊗ₜ f z))` of a trilinear rack
homomorphism. -/
theorem IsTrilinearRackHom.map_tmul {T₁ : (C₁ ⊗[R] (C₁ ⊗[R] C₁)) →ₗc[R] C₁}
    {T₂ : (C₂ ⊗[R] (C₂ ⊗[R] C₂)) →ₗc[R] C₂} {f : C₁ →ₗc[R] C₂}
    (hf : IsTrilinearRackHom R C₁ C₂ T₁ T₂ f) (x y z : C₁) :
    f (T₁ (x ⊗ₜ[R] (y ⊗ₜ[R] z))) = T₂ (f x ⊗ₜ[R] (f y ⊗ₜ[R] f z)) :=
  (isTrilinearRackHom_iff_tmul R C₁ C₂ T₁ T₂ f).mp hf x y z

/-- Composition of trilinear rack homomorphisms. -/
theorem IsTrilinearRackHom.comp {C₃ : Type*} [AddCommMonoid C₃] [Module R C₃] [Coalgebra R C₃]
    {T₁ : (C₁ ⊗[R] (C₁ ⊗[R] C₁)) →ₗc[R] C₁} {T₂ : (C₂ ⊗[R] (C₂ ⊗[R] C₂)) →ₗc[R] C₂}
    {T₃ : (C₃ ⊗[R] (C₃ ⊗[R] C₃)) →ₗc[R] C₃} {g : C₂ →ₗc[R] C₃} {f : C₁ →ₗc[R] C₂}
    (hg : IsTrilinearRackHom R C₂ C₃ T₂ T₃ g) (hf : IsTrilinearRackHom R C₁ C₂ T₁ T₂ f) :
    IsTrilinearRackHom R C₁ C₃ T₁ T₃ (g.comp f) := by
  rw [isTrilinearRackHom_iff_tmul]; intro x y z; simp [hg.map_tmul, hf.map_tmul]

/-- Every trilinear rack homomorphism `f : C₁ →ₗc[R] C₂` automatically preserves the twisted
inverse operations `invT₁` and `invT₂`. -/
theorem IsTrilinearRackHom.invT {T₁ invT₁ : (C₁ ⊗[R] (C₁ ⊗[R] C₁)) →ₗc[R] C₁}
    {T₂ invT₂ : (C₂ ⊗[R] (C₂ ⊗[R] C₂)) →ₗc[R] C₂} {f : C₁ →ₗc[R] C₂}
    (h₁ : IsTrilinearRack R C₁ T₁ invT₁) (h₂ : IsTrilinearRack R C₂ T₂ invT₂)
    (hf : IsTrilinearRackHom R C₁ C₂ T₁ T₂ f) :
    IsTrilinearRackHom R C₁ C₂ invT₁ invT₂ f := by
  rw [isTrilinearRackHom_iff_tmul]
  intro x y z
  let ry := Repr.arbitrary R y
  let ryl := fun i ↦ Repr.arbitrary R (ry.left i)
  let ryr := fun i ↦ Repr.arbitrary R (ry.right i)
  let rz := Repr.arbitrary R z
  let rzl := fun a ↦ Repr.arbitrary R (rz.left a)
  let rzr := fun a ↦ Repr.arbitrary R (rz.right a)
  let Φ : ((C₁ ⊗[R] (C₁ ⊗[R] C₁)) ⊗[R] (C₁ ⊗[R] (C₁ ⊗[R] C₁))) →ₗ[R] C₂ :=
    invT₂.toLinearMap ∘ₗ (_root_.TensorProduct.comm R (C₂ ⊗[R] C₂) C₂).toLinearMap ∘ₗ
      _root_.TensorProduct.map LinearMap.id
        (f.toLinearMap ∘ₗ T₁.toLinearMap ∘ₗ
          (_root_.TensorProduct.comm R (C₁ ⊗[R] C₁) C₁).toLinearMap ∘ₗ
          _root_.TensorProduct.map (_root_.TensorProduct.comm R C₁ C₁).toLinearMap
            (invT₁.toLinearMap ∘ₗ _root_.TensorProduct.mk R C₁ (C₁ ⊗[R] C₁) x)) ∘ₗ
      _root_.TensorProduct.map (_root_.TensorProduct.map f.toLinearMap f.toLinearMap)
        (_root_.TensorProduct.tensorTensorTensorComm R C₁ C₁ C₁ C₁).toLinearMap ∘ₗ
      (_root_.TensorProduct.tensorTensorTensorComm R C₁ (C₁ ⊗[R] C₁) C₁ (C₁ ⊗[R] C₁)).toLinearMap
  have hΦ (y₁ y₂ y₃ z₁ z₂ z₃ : C₁) :
      Φ ((y₁ ⊗ₜ[R] (y₂ ⊗ₜ[R] y₃)) ⊗ₜ[R] (z₁ ⊗ₜ[R] (z₂ ⊗ₜ[R] z₃))) =
        invT₂ (f (T₁ (invT₁ (x ⊗ₜ[R] (y₃ ⊗ₜ[R] z₃)) ⊗ₜ[R] (z₂ ⊗ₜ[R] y₂))) ⊗ₜ[R]
          (f y₁ ⊗ₜ[R] f z₁)) := rfl
  have hcoassoc :=
    congrArg Φ (congrArg₂ (fun p q ↦ p ⊗ₜ[R] q)
      (Coalgebra.sum_tmul_tmul_eq ry ryl ryr) (Coalgebra.sum_tmul_tmul_eq rz rzl rzr))
  have hL :
      Φ ((∑ i ∈ ry.index, ∑ j ∈ (ryl i).index,
            (ryl i).left j ⊗ₜ[R] ((ryl i).right j ⊗ₜ[R] ry.right i)) ⊗ₜ[R]
          ∑ a ∈ rz.index, ∑ b ∈ (rzl a).index,
            (rzl a).left b ⊗ₜ[R] ((rzl a).right b ⊗ₜ[R] rz.right a)) =
        f (invT₁ (x ⊗ₜ[R] (y ⊗ₜ[R] z))) := by
    calc
      Φ ((∑ i ∈ ry.index, ∑ j ∈ (ryl i).index,
            (ryl i).left j ⊗ₜ[R] ((ryl i).right j ⊗ₜ[R] ry.right i)) ⊗ₜ[R]
          ∑ a ∈ rz.index, ∑ b ∈ (rzl a).index,
            (rzl a).left b ⊗ₜ[R] ((rzl a).right b ⊗ₜ[R] rz.right a))
        = ∑ i ∈ ry.index, ∑ j ∈ (ryl i).index, ∑ a ∈ rz.index, ∑ b ∈ (rzl a).index,
            invT₂ (T₂ (f (invT₁ (x ⊗ₜ[R] (ry.right i ⊗ₜ[R] rz.right a))) ⊗ₜ[R]
                (((rzl a).induced f).right b ⊗ₜ[R] ((ryl i).induced f).right j)) ⊗ₜ[R]
              (((ryl i).induced f).left j ⊗ₜ[R] ((rzl a).induced f).left b)) := by
            rw [_root_.TensorProduct.sum_tmul, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [_root_.TensorProduct.sum_tmul, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [_root_.TensorProduct.tmul_sum, map_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [_root_.TensorProduct.tmul_sum, map_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by rw [hΦ, hf.map_tmul]; rfl
      _ = ∑ i ∈ ry.index, ∑ a ∈ rz.index, ∑ b ∈ (rzl a).index, ∑ j ∈ (ryl i).index,
            invT₂ (T₂ (f (invT₁ (x ⊗ₜ[R] (ry.right i ⊗ₜ[R] rz.right a))) ⊗ₜ[R]
                (((rzl a).induced f).right b ⊗ₜ[R] ((ryl i).induced f).right j)) ⊗ₜ[R]
              (((ryl i).induced f).left j ⊗ₜ[R] ((rzl a).induced f).left b)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ i ∈ ry.index, ∑ a ∈ rz.index,
            (counit (R := R) (f (rz.left a)) * counit (R := R) (f (ry.left i))) •
              f (invT₁ (x ⊗ₜ[R] (ry.right i ⊗ₜ[R] rz.right a))) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
              h₂.invT_T_repr _ ((rzl a).induced f) ((ryl i).induced f)
      _ = f (invT₁ (x ⊗ₜ[R]
            ((∑ i ∈ ry.index, counit (R := R) (ry.left i) • ry.right i) ⊗ₜ[R]
              ∑ a ∈ rz.index, counit (R := R) (rz.left a) • rz.right a))) := by
            rw [_root_.TensorProduct.sum_tmul, _root_.TensorProduct.tmul_sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [_root_.TensorProduct.tmul_sum, _root_.TensorProduct.tmul_sum, map_sum, map_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by
              simp only [CoalgHomClass.counit_comp_apply, _root_.TensorProduct.smul_tmul,
                _root_.TensorProduct.tmul_smul, map_smul, smul_smul]
      _ = f (invT₁ (x ⊗ₜ[R] (y ⊗ₜ[R] z))) := by
            rw [Coalgebra.sum_counit_smul ry, Coalgebra.sum_counit_smul rz]
  have hR :
      Φ ((∑ i ∈ ry.index, ∑ j ∈ (ryr i).index,
            ry.left i ⊗ₜ[R] ((ryr i).left j ⊗ₜ[R] (ryr i).right j)) ⊗ₜ[R]
          ∑ a ∈ rz.index, ∑ b ∈ (rzr a).index,
            rz.left a ⊗ₜ[R] ((rzr a).left b ⊗ₜ[R] (rzr a).right b)) =
        invT₂ (f x ⊗ₜ[R] (f y ⊗ₜ[R] f z)) := by
    calc
      Φ ((∑ i ∈ ry.index, ∑ j ∈ (ryr i).index,
            ry.left i ⊗ₜ[R] ((ryr i).left j ⊗ₜ[R] (ryr i).right j)) ⊗ₜ[R]
          ∑ a ∈ rz.index, ∑ b ∈ (rzr a).index,
            rz.left a ⊗ₜ[R] ((rzr a).left b ⊗ₜ[R] (rzr a).right b))
        = ∑ i ∈ ry.index, ∑ a ∈ rz.index,
            invT₂ (f (∑ j ∈ (ryr i).index, ∑ b ∈ (rzr a).index,
                T₁ (invT₁ (x ⊗ₜ[R] ((ryr i).right j ⊗ₜ[R] (rzr a).right b)) ⊗ₜ[R]
                  ((rzr a).left b ⊗ₜ[R] (ryr i).left j))) ⊗ₜ[R]
              (f (ry.left i) ⊗ₜ[R] f (rz.left a))) := by
            rw [_root_.TensorProduct.sum_tmul, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [_root_.TensorProduct.tmul_sum, map_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [_root_.TensorProduct.sum_tmul, map_sum, map_sum, _root_.TensorProduct.sum_tmul,
              map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [_root_.TensorProduct.tmul_sum, map_sum, map_sum, _root_.TensorProduct.sum_tmul,
              map_sum]
            exact Finset.sum_congr rfl fun b _ ↦ hΦ ..
      _ = ∑ i ∈ ry.index, ∑ a ∈ rz.index,
            invT₂ (f ((counit (R := R) (ry.right i) * counit (R := R) (rz.right a)) • x) ⊗ₜ[R]
              (f (ry.left i) ⊗ₜ[R] f (rz.left a))) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by
              rw [h₁.T_invT_repr x (ryr i) (rzr a)]
      _ = invT₂ (f x ⊗ₜ[R]
            (f (∑ i ∈ ry.index, counit (R := R) (ry.right i) • ry.left i) ⊗ₜ[R]
              f (∑ a ∈ rz.index, counit (R := R) (rz.right a) • rz.left a))) := by
            rw [map_sum, _root_.TensorProduct.sum_tmul, _root_.TensorProduct.tmul_sum, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_sum, _root_.TensorProduct.tmul_sum, _root_.TensorProduct.tmul_sum, map_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by
              simp only [map_smul, _root_.TensorProduct.smul_tmul, _root_.TensorProduct.tmul_smul,
                smul_smul]
              rw [mul_comm]
      _ = invT₂ (f x ⊗ₜ[R] (f y ⊗ₜ[R] f z)) := by
            rw [Coalgebra.sum_smul_counit ry, Coalgebra.sum_smul_counit rz]
  exact hL.symm.trans (hcoassoc.trans hR)

/-- In any trilinear rack `(C₁, T, invT)`, the twisted inverse coalgebra morphism `invT` is
uniquely determined by `T`. -/
theorem IsTrilinearRack.invT_unique {T invT₁ invT₂ : (C₁ ⊗[R] (C₁ ⊗[R] C₁)) →ₗc[R] C₁}
    (h₁ : IsTrilinearRack R C₁ T invT₁) (h₂ : IsTrilinearRack R C₁ T invT₂) :
    invT₁ = invT₂ := by
  have hid := (IsTrilinearRackHom.id R C₁ T).invT h₁ h₂
  apply CoalgHom.linearMapOfClass_injective
  refine _root_.TensorProduct.ext_threefold' fun x y z ↦ ?_
  simpa using hid.map_tmul x y z

end TrilinearRackHom

section CanonicalModels

variable (R C : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The trivial trilinear rack coalgebra homomorphism `x ⊗ₜ (y ⊗ₜ z) ↦ (ε y * ε z) • x` on
any `R`-coalgebra `C` (in particular on `R` itself). -/
noncomputable def trivialTrilinearRackAct : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C :=
  (Coalgebra.TensorProduct.rid R R C).toCoalgHom.comp
    ((Coalgebra.TensorProduct.map (CoalgHom.id R C)
        (Coalgebra.TensorProduct.lid R R).toCoalgHom).comp
      (Coalgebra.TensorProduct.map (CoalgHom.id R C)
        (Coalgebra.TensorProduct.map (counitCoalgHom R C) (counitCoalgHom R C))))

/-- Definitional unfolding of `Coalgebra.trivialTrilinearRackAct`. -/
theorem trivialTrilinearRackAct_def :
    trivialTrilinearRackAct R C =
      (Coalgebra.TensorProduct.rid R R C).toCoalgHom.comp
        ((Coalgebra.TensorProduct.map (CoalgHom.id R C)
            (Coalgebra.TensorProduct.lid R R).toCoalgHom).comp
          (Coalgebra.TensorProduct.map (CoalgHom.id R C)
            (Coalgebra.TensorProduct.map (counitCoalgHom R C) (counitCoalgHom R C)))) := (rfl)

@[simp, grind =] theorem trivialTrilinearRackAct_tmul (x y z : C) :
    trivialTrilinearRackAct R C (x ⊗ₜ[R] (y ⊗ₜ[R] z)) =
      (counit (R := R) y * counit (R := R) z) • x := (rfl)

private lemma sum_counit_mul_counit {v : C} {ι : Type*} (rv : Repr R v ι) :
    ∑ i ∈ rv.index, counit (R := R) (rv.left i) * counit (R := R) (rv.right i) =
      counit (R := R) v := by
  calc
    ∑ i ∈ rv.index, counit (R := R) (rv.left i) * counit (R := R) (rv.right i)
      = counit (R := R) (∑ i ∈ rv.index, counit (R := R) (rv.left i) • rv.right i) := by
          rw [map_sum]; simp [smul_eq_mul]
    _ = counit (R := R) v := by rw [Coalgebra.sum_counit_smul rv]

private lemma sum_counit_mul_counit₃ {u : C} {ι₁ ι₂ : Type*}
    (ru : Repr R u ι₁) (rur : ∀ i, Repr R (ru.right i) ι₂) :
    ∑ i ∈ ru.index, ∑ j ∈ (rur i).index,
        counit (R := R) (ru.left i) *
          (counit (R := R) ((rur i).left j) * counit (R := R) ((rur i).right j)) =
      counit (R := R) u := by
  calc
    ∑ i ∈ ru.index, ∑ j ∈ (rur i).index,
        counit (R := R) (ru.left i) *
          (counit (R := R) ((rur i).left j) * counit (R := R) ((rur i).right j))
      = ∑ i ∈ ru.index,
          counit (R := R) (ru.left i) *
            counit (R := R) (∑ j ∈ (rur i).index,
              counit (R := R) ((rur i).left j) • (rur i).right j) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [map_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul]
    _ = ∑ i ∈ ru.index, counit (R := R) (ru.left i) * counit (R := R) (ru.right i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Coalgebra.sum_counit_smul (rur i)]
    _ = counit (R := R) (∑ i ∈ ru.index, counit (R := R) (ru.left i) • ru.right i) := by
          rw [map_sum]; simp [smul_eq_mul]
    _ = counit (R := R) u := by rw [Coalgebra.sum_counit_smul ru]

/-- `trivialTrilinearRackAct R C` is a trilinear shelf on every `R`-coalgebra `C`. -/
@[simp] theorem isTrilinearShelf_trivial :
    IsTrilinearShelf R C (trivialTrilinearRackAct R C) := by
  rw [isTrilinearShelf_iff_tmul]
  intro x y z u v
  let ru := Repr.arbitrary R u
  let rur := fun i ↦ Repr.arbitrary R (ru.right i)
  let rv := Repr.arbitrary R v
  let rvr := fun a ↦ Repr.arbitrary R (rv.right a)
  refine shelf_eq_of_double_sum ru rur rv rvr _ ?_ rfl
  have hinner : ∀ i j,
      (∑ a ∈ rv.index, ∑ b ∈ (rvr a).index,
          ((counit (R := R) (ru.left i) *
              (counit (R := R) ((rur i).left j) * counit (R := R) ((rur i).right j))) *
            (counit (R := R) (rv.left a) *
              (counit (R := R) ((rvr a).left b) * counit (R := R) ((rvr a).right b)))) •
            trivialTrilinearRackAct R C (x ⊗ₜ[R] (y ⊗ₜ[R] z))) =
        ((counit (R := R) (ru.left i) *
            (counit (R := R) ((rur i).left j) * counit (R := R) ((rur i).right j))) *
          counit (R := R) v) • trivialTrilinearRackAct R C (x ⊗ₜ[R] (y ⊗ₜ[R] z)) := by
    intro i j
    simp_rw [← Finset.sum_smul]
    congr 1
    rw [Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm, ← Finset.mul_sum,
      sum_counit_mul_counit₃ R C rv rvr]
  calc
    _ = ∑ i ∈ ru.index, ∑ j ∈ (rur i).index, ∑ a ∈ rv.index, ∑ b ∈ (rvr a).index,
          ((counit (R := R) (ru.left i) *
              (counit (R := R) ((rur i).left j) * counit (R := R) ((rur i).right j))) *
            (counit (R := R) (rv.left a) *
              (counit (R := R) ((rvr a).left b) * counit (R := R) ((rvr a).right b)))) •
            trivialTrilinearRackAct R C (x ⊗ₜ[R] (y ⊗ₜ[R] z)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [trivialTrilinearRackAct_tmul, map_smul, smul_eq_mul, smul_smul]
          congr 1
          ring
    _ = ∑ i ∈ ru.index, ∑ j ∈ (rur i).index,
          ((counit (R := R) (ru.left i) *
              (counit (R := R) ((rur i).left j) * counit (R := R) ((rur i).right j))) *
            counit (R := R) v) • trivialTrilinearRackAct R C (x ⊗ₜ[R] (y ⊗ₜ[R] z)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hinner i j
    _ = ((∑ i ∈ ru.index, ∑ j ∈ (rur i).index,
            counit (R := R) (ru.left i) *
              (counit (R := R) ((rur i).left j) * counit (R := R) ((rur i).right j))) *
          counit (R := R) v) • trivialTrilinearRackAct R C (x ⊗ₜ[R] (y ⊗ₜ[R] z)) := by
          simp_rw [← Finset.sum_smul, ← Finset.sum_mul]
    _ = (counit (R := R) u * counit (R := R) v) •
          trivialTrilinearRackAct R C (x ⊗ₜ[R] (y ⊗ₜ[R] z)) := by
          rw [sum_counit_mul_counit₃ R C ru rur]
    _ = trivialTrilinearRackAct R C
          (trivialTrilinearRackAct R C (x ⊗ₜ[R] (y ⊗ₜ[R] z)) ⊗ₜ[R] (u ⊗ₜ[R] v)) := rfl

/-- `trivialTrilinearRackAct R C` is a self-inverse trilinear rack on every `R`-coalgebra `C`. -/
@[simp] theorem isTrilinearRack_trivial :
    IsTrilinearRack R C (trivialTrilinearRackAct R C) (trivialTrilinearRackAct R C) := by
  rw [isTrilinearRack_iff_tmul]
  refine ⟨isTrilinearShelf_trivial R C, isTrilinearShelf_trivial R C, ?_, ?_⟩ <;>
  · intro x y z
    let ry := Repr.arbitrary R y
    let rz := Repr.arbitrary R z
    rw [← ry.eq, ← rz.eq, map_sum, map_sum, _root_.TensorProduct.sum_tmul,
      _root_.TensorProduct.tmul_sum, map_sum]
    calc
      ∑ i ∈ ry.index,
          ((trivialTrilinearRackAct R C).toLinearMap ∘ₗ
              _root_.TensorProduct.map (trivialTrilinearRackAct R C).toLinearMap LinearMap.id ∘ₗ
              (_root_.TensorProduct.assoc R C (C ⊗[R] C) (C ⊗[R] C)).symm.toLinearMap ∘ₗ
              _root_.TensorProduct.map LinearMap.id
                (_root_.TensorProduct.map LinearMap.id
                    (_root_.TensorProduct.comm R C C).toLinearMap ∘ₗ
                  (_root_.TensorProduct.tensorTensorTensorComm R C C C C).toLinearMap))
            (x ⊗ₜ[R] (_root_.TensorProduct.comm R C C (ry.left i ⊗ₜ[R] ry.right i) ⊗ₜ[R]
              ∑ j ∈ rz.index, _root_.TensorProduct.comm R C C (rz.left j ⊗ₜ[R] rz.right j)))
        = ∑ i ∈ ry.index, ∑ j ∈ rz.index,
            ((counit (R := R) (ry.left i) * counit (R := R) (ry.right i)) *
              (counit (R := R) (rz.left j) * counit (R := R) (rz.right j))) • x := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [_root_.TensorProduct.tmul_sum, _root_.TensorProduct.tmul_sum, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              _root_.TensorProduct.tensorTensorTensorComm_tmul, _root_.TensorProduct.map_tmul,
              LinearMap.id_apply, _root_.TensorProduct.comm_tmul,
              _root_.TensorProduct.assoc_symm_tmul, CoalgHom.toLinearMap_eq_ofClass,
              CoalgHom.coe_linearMapOfClass, trivialTrilinearRackAct_tmul, smul_smul]
            congr 1
            ring
      _ = (counit (R := R) y * counit (R := R) z) • x := by
            simp_rw [← Finset.sum_smul, ← Finset.mul_sum, sum_counit_mul_counit R C rz,
              ← Finset.sum_mul, sum_counit_mul_counit R C ry]

/-- The right-projection trilinear shelf coalgebra homomorphism
`x ⊗ₜ (y ⊗ₜ z) ↦ (ε x * ε y) • z` on any `R`-coalgebra `C`, which is a trilinear shelf whose
inverse fails to exist on nontrivial coalgebras of rank `≥ 2`. -/
noncomputable def rightProjTrilinearShelfAct : (C ⊗[R] (C ⊗[R] C)) →ₗc[R] C :=
  (Coalgebra.TensorProduct.lid R C).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (counitCoalgHom R C)
      ((Coalgebra.TensorProduct.lid R C).toCoalgHom.comp
        (Coalgebra.TensorProduct.map (counitCoalgHom R C) (CoalgHom.id R C))))

/-- Definitional unfolding of `Coalgebra.rightProjTrilinearShelfAct`. -/
theorem rightProjTrilinearShelfAct_def :
    rightProjTrilinearShelfAct R C =
      (Coalgebra.TensorProduct.lid R C).toCoalgHom.comp
        (Coalgebra.TensorProduct.map (counitCoalgHom R C)
          ((Coalgebra.TensorProduct.lid R C).toCoalgHom.comp
            (Coalgebra.TensorProduct.map (counitCoalgHom R C) (CoalgHom.id R C)))) := (rfl)

@[simp, grind =] theorem rightProjTrilinearShelfAct_tmul (x y z : C) :
    rightProjTrilinearShelfAct R C (x ⊗ₜ[R] (y ⊗ₜ[R] z)) =
      (counit (R := R) x * counit (R := R) y) • z :=
  smul_smul _ _ z

/-- `rightProjTrilinearShelfAct R C` is a trilinear shelf on every `R`-coalgebra `C`. -/
@[simp] theorem isTrilinearShelf_rightProjTrilinearShelfAct :
    IsTrilinearShelf R C (rightProjTrilinearShelfAct R C) := by
  rw [isTrilinearShelf_iff_tmul]
  intro x y z u v
  let ru := Repr.arbitrary R u
  let rur := fun i ↦ Repr.arbitrary R (ru.right i)
  let rv := Repr.arbitrary R v
  let rvr := fun a ↦ Repr.arbitrary R (rv.right a)
  refine shelf_eq_of_double_sum ru rur rv rvr _ ?_ rfl
  have hv_sum :
      (∑ a ∈ rv.index, ∑ b ∈ (rvr a).index,
          (counit (R := R) (rv.left a) * counit (R := R) ((rvr a).left b)) • (rvr a).right b) =
        v := by
    calc
      ∑ a ∈ rv.index, ∑ b ∈ (rvr a).index,
          (counit (R := R) (rv.left a) * counit (R := R) ((rvr a).left b)) • (rvr a).right b
        = ∑ a ∈ rv.index, counit (R := R) (rv.left a) •
            (∑ b ∈ (rvr a).index, counit (R := R) ((rvr a).left b) • (rvr a).right b) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun b _ ↦ (smul_smul ..).symm
      _ = ∑ a ∈ rv.index, counit (R := R) (rv.left a) • rv.right a :=
            Finset.sum_congr rfl fun a _ ↦ by rw [Coalgebra.sum_counit_smul (rvr a)]
      _ = v := Coalgebra.sum_counit_smul rv
  calc
    _ = ∑ i ∈ ru.index, ∑ j ∈ (rur i).index, ∑ a ∈ rv.index, ∑ b ∈ (rvr a).index,
          ((counit (R := R) x * counit (R := R) y * counit (R := R) z) *
            (counit (R := R) (ru.left i) *
              (counit (R := R) ((rur i).left j) * counit (R := R) ((rur i).right j)))) •
            ((counit (R := R) (rv.left a) * counit (R := R) ((rvr a).left b)) •
              (rvr a).right b) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [rightProjTrilinearShelfAct_tmul, map_smul, smul_eq_mul, smul_smul]
          congr 1
          ring
    _ = ∑ i ∈ ru.index, ∑ j ∈ (rur i).index,
          ((counit (R := R) x * counit (R := R) y * counit (R := R) z) *
            (counit (R := R) (ru.left i) *
              (counit (R := R) ((rur i).left j) * counit (R := R) ((rur i).right j)))) •
            ∑ a ∈ rv.index, ∑ b ∈ (rvr a).index,
              (counit (R := R) (rv.left a) * counit (R := R) ((rvr a).left b)) •
                (rvr a).right b := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.smul_sum]
    _ = ∑ i ∈ ru.index, ∑ j ∈ (rur i).index,
          ((counit (R := R) x * counit (R := R) y * counit (R := R) z) *
            (counit (R := R) (ru.left i) *
              (counit (R := R) ((rur i).left j) * counit (R := R) ((rur i).right j)))) • v := by
          simp_rw [hv_sum]
    _ = ((counit (R := R) x * counit (R := R) y * counit (R := R) z) *
          ∑ i ∈ ru.index, ∑ j ∈ (rur i).index,
            counit (R := R) (ru.left i) *
              (counit (R := R) ((rur i).left j) * counit (R := R) ((rur i).right j))) • v := by
          simp_rw [← Finset.sum_smul, ← Finset.mul_sum]
    _ = ((counit (R := R) x * counit (R := R) y * counit (R := R) z) * counit (R := R) u) • v := by
          rw [sum_counit_mul_counit₃ R C ru rur]
    _ = rightProjTrilinearShelfAct R C
          (rightProjTrilinearShelfAct R C (x ⊗ₜ[R] (y ⊗ₜ[R] z)) ⊗ₜ[R] (u ⊗ₜ[R] v)) := by
          rw [rightProjTrilinearShelfAct_tmul, rightProjTrilinearShelfAct_tmul, map_smul,
            smul_eq_mul, mul_assoc]

end CanonicalModels

end Coalgebra

namespace Finsupp

section SetLikeTrilinearRacks

variable (R : Type*) [CommSemiring R]

/-- Any permutation `σ : X ≃ X` induces a trilinear rack coalgebra homomorphism
`permTrilinearRackAct R σ : ((X →₀ R) ⊗[R] ((X →₀ R) ⊗[R] (X →₀ R))) →ₗc[R] (X →₀ R)` on the
set-like coalgebra `X →₀ R`, sending `x ⊗ₜ (y ⊗ₜ z)` to `(ε y * ε z) • mapDomain σ x`. -/
noncomputable def permTrilinearRackAct {X : Type*} (σ : X ≃ X) :
    ((X →₀ R) ⊗[R] ((X →₀ R) ⊗[R] (X →₀ R))) →ₗc[R] (X →₀ R) :=
  (Finsupp.mapDomainCoalgHom R σ).comp (Coalgebra.trivialTrilinearRackAct R (X →₀ R))

/-- Definitional unfolding of `Finsupp.permTrilinearRackAct`. -/
theorem permTrilinearRackAct_def {X : Type*} (σ : X ≃ X) :
    permTrilinearRackAct R σ =
      (Finsupp.mapDomainCoalgHom R σ).comp (Coalgebra.trivialTrilinearRackAct R (X →₀ R)) := (rfl)

@[simp, grind =] theorem permTrilinearRackAct_tmul {X : Type*} (σ : X ≃ X) (x y z : X →₀ R) :
    permTrilinearRackAct R σ (x ⊗ₜ[R] (y ⊗ₜ[R] z)) =
      (Coalgebra.counit (R := R) y * Coalgebra.counit (R := R) z) • Finsupp.mapDomain σ x := by
  simp [permTrilinearRackAct_def]

/-- For every permutation `σ : X ≃ X`, `permTrilinearRackAct R σ` is a trilinear shelf on
`X →₀ R`. -/
theorem isTrilinearShelf_permTrilinearRackAct {X : Type*} (σ : X ≃ X) :
    Coalgebra.IsTrilinearShelf R (X →₀ R) (permTrilinearRackAct R σ) := by
  rw [Coalgebra.isTrilinearShelf_iff_tmul]
  intro x y z u v
  let ru := Coalgebra.Repr.arbitrary R u
  let rur := fun i ↦ Coalgebra.Repr.arbitrary R (ru.right i)
  let rv := Coalgebra.Repr.arbitrary R v
  let rvr := fun a ↦ Coalgebra.Repr.arbitrary R (rv.right a)
  have hcounit_map (f : X →₀ R) :
      Coalgebra.counit (R := R) (Finsupp.mapDomain σ f) = Coalgebra.counit (R := R) f := by
    simpa using CoalgHomClass.counit_comp_apply (Finsupp.mapDomainCoalgHom R σ) f
  have hcounit₃ (w : X →₀ R) (rw : Coalgebra.Repr R w ((X →₀ R) × (X →₀ R)))
      (rwr : ∀ i, Coalgebra.Repr R (rw.right i) ((X →₀ R) × (X →₀ R))) :
      ∑ i ∈ rw.index, ∑ j ∈ (rwr i).index,
          Coalgebra.counit (R := R) (rw.left i) *
            (Coalgebra.counit (R := R) ((rwr i).left j) *
              Coalgebra.counit (R := R) ((rwr i).right j)) =
        Coalgebra.counit (R := R) w := by
    calc
      ∑ i ∈ rw.index, ∑ j ∈ (rwr i).index,
          Coalgebra.counit (R := R) (rw.left i) *
            (Coalgebra.counit (R := R) ((rwr i).left j) *
              Coalgebra.counit (R := R) ((rwr i).right j))
        = ∑ i ∈ rw.index, Coalgebra.counit (R := R) (rw.left i) *
            Coalgebra.counit (R := R) (∑ j ∈ (rwr i).index,
              Coalgebra.counit (R := R) ((rwr i).left j) • (rwr i).right j) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [map_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul]
      _ = ∑ i ∈ rw.index,
            Coalgebra.counit (R := R) (rw.left i) * Coalgebra.counit (R := R) (rw.right i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Coalgebra.sum_counit_smul (rwr i)]
      _ = Coalgebra.counit (R := R)
            (∑ i ∈ rw.index, Coalgebra.counit (R := R) (rw.left i) • rw.right i) := by
            rw [map_sum]; simp [smul_eq_mul]
      _ = Coalgebra.counit (R := R) w := by rw [Coalgebra.sum_counit_smul rw]
  refine Coalgebra.shelf_eq_of_double_sum ru rur rv rvr _ ?_ rfl
  have hinner : ∀ i j,
      (∑ a ∈ rv.index, ∑ b ∈ (rvr a).index,
          ((Coalgebra.counit (R := R) (ru.left i) *
              (Coalgebra.counit (R := R) ((rur i).left j) *
                Coalgebra.counit (R := R) ((rur i).right j))) *
            (Coalgebra.counit (R := R) (rv.left a) *
              (Coalgebra.counit (R := R) ((rvr a).left b) *
                Coalgebra.counit (R := R) ((rvr a).right b)))) •
            Finsupp.mapDomain σ (permTrilinearRackAct R σ (x ⊗ₜ[R] (y ⊗ₜ[R] z)))) =
        ((Coalgebra.counit (R := R) (ru.left i) *
            (Coalgebra.counit (R := R) ((rur i).left j) *
              Coalgebra.counit (R := R) ((rur i).right j))) *
          Coalgebra.counit (R := R) v) •
            Finsupp.mapDomain σ (permTrilinearRackAct R σ (x ⊗ₜ[R] (y ⊗ₜ[R] z))) := by
    intro i j
    simp_rw [← Finset.sum_smul]
    congr 1
    rw [Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm, ← Finset.mul_sum,
      hcounit₃ v rv rvr]
  calc
    _ = ∑ i ∈ ru.index, ∑ j ∈ (rur i).index, ∑ a ∈ rv.index, ∑ b ∈ (rvr a).index,
          ((Coalgebra.counit (R := R) (ru.left i) *
              (Coalgebra.counit (R := R) ((rur i).left j) *
                Coalgebra.counit (R := R) ((rur i).right j))) *
            (Coalgebra.counit (R := R) (rv.left a) *
              (Coalgebra.counit (R := R) ((rvr a).left b) *
                Coalgebra.counit (R := R) ((rvr a).right b)))) •
            Finsupp.mapDomain σ (permTrilinearRackAct R σ (x ⊗ₜ[R] (y ⊗ₜ[R] z))) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [permTrilinearRackAct_tmul, map_smul, smul_eq_mul, hcounit_map,
            Finsupp.mapDomain_smul, smul_smul]
          congr 1
          ring
    _ = ∑ i ∈ ru.index, ∑ j ∈ (rur i).index,
          ((Coalgebra.counit (R := R) (ru.left i) *
              (Coalgebra.counit (R := R) ((rur i).left j) *
                Coalgebra.counit (R := R) ((rur i).right j))) *
            Coalgebra.counit (R := R) v) •
              Finsupp.mapDomain σ (permTrilinearRackAct R σ (x ⊗ₜ[R] (y ⊗ₜ[R] z))) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hinner i j
    _ = ((∑ i ∈ ru.index, ∑ j ∈ (rur i).index,
            Coalgebra.counit (R := R) (ru.left i) *
              (Coalgebra.counit (R := R) ((rur i).left j) *
                Coalgebra.counit (R := R) ((rur i).right j))) *
          Coalgebra.counit (R := R) v) •
            Finsupp.mapDomain σ (permTrilinearRackAct R σ (x ⊗ₜ[R] (y ⊗ₜ[R] z))) := by
          simp_rw [← Finset.sum_smul, ← Finset.sum_mul]
    _ = (Coalgebra.counit (R := R) u * Coalgebra.counit (R := R) v) •
          Finsupp.mapDomain σ (permTrilinearRackAct R σ (x ⊗ₜ[R] (y ⊗ₜ[R] z))) := by
          rw [hcounit₃ u ru rur]
    _ = permTrilinearRackAct R σ
          (permTrilinearRackAct R σ (x ⊗ₜ[R] (y ⊗ₜ[R] z)) ⊗ₜ[R] (u ⊗ₜ[R] v)) := by
          conv_rhs => rw [permTrilinearRackAct_tmul]

/-- For every permutation `σ : X ≃ X`, `(permTrilinearRackAct R σ, permTrilinearRackAct R σ.symm)`
is a trilinear rack on the cocommutative set-like coalgebra `X →₀ R`. -/
theorem isTrilinearRack_permTrilinearRackAct {X : Type*} (σ : X ≃ X) :
    Coalgebra.IsTrilinearRack R (X →₀ R)
      (permTrilinearRackAct R σ) (permTrilinearRackAct R σ.symm) := by
  have haux {τ₁ τ₂ : X ≃ X}
      (hτ : ∀ f : X →₀ R, Finsupp.mapDomain τ₂ (Finsupp.mapDomain τ₁ f) = f)
      (x y z : X →₀ R) :
      ((permTrilinearRackAct R τ₂).toLinearMap ∘ₗ
          _root_.TensorProduct.map (permTrilinearRackAct R τ₁).toLinearMap LinearMap.id ∘ₗ
          (_root_.TensorProduct.assoc R (X →₀ R) ((X →₀ R) ⊗[R] (X →₀ R))
            ((X →₀ R) ⊗[R] (X →₀ R))).symm.toLinearMap ∘ₗ
          _root_.TensorProduct.map LinearMap.id
            (_root_.TensorProduct.map LinearMap.id
                (_root_.TensorProduct.comm R (X →₀ R) (X →₀ R)).toLinearMap ∘ₗ
              (_root_.TensorProduct.tensorTensorTensorComm R (X →₀ R) (X →₀ R)
                (X →₀ R) (X →₀ R)).toLinearMap))
        (x ⊗ₜ[R] (_root_.TensorProduct.comm R (X →₀ R) (X →₀ R) (Coalgebra.comul (R := R) y) ⊗ₜ[R]
          _root_.TensorProduct.comm R (X →₀ R) (X →₀ R) (Coalgebra.comul (R := R) z))) =
        (Coalgebra.counit (R := R) y * Coalgebra.counit (R := R) z) • x := by
    let ry := Coalgebra.Repr.arbitrary R y
    let rz := Coalgebra.Repr.arbitrary R z
    have hcounit₂ (w : X →₀ R) (rw : Coalgebra.Repr R w ((X →₀ R) × (X →₀ R))) :
        ∑ i ∈ rw.index,
            Coalgebra.counit (R := R) (rw.left i) * Coalgebra.counit (R := R) (rw.right i) =
          Coalgebra.counit (R := R) w := by
      calc
        ∑ i ∈ rw.index,
            Coalgebra.counit (R := R) (rw.left i) * Coalgebra.counit (R := R) (rw.right i)
          = Coalgebra.counit (R := R)
              (∑ i ∈ rw.index, Coalgebra.counit (R := R) (rw.left i) • rw.right i) := by
              rw [map_sum]; simp [smul_eq_mul]
        _ = Coalgebra.counit (R := R) w := by rw [Coalgebra.sum_counit_smul rw]
    rw [← ry.eq, ← rz.eq, map_sum, map_sum, _root_.TensorProduct.sum_tmul,
      _root_.TensorProduct.tmul_sum, map_sum]
    calc
      ∑ i ∈ ry.index,
          ((permTrilinearRackAct R τ₂).toLinearMap ∘ₗ
              _root_.TensorProduct.map (permTrilinearRackAct R τ₁).toLinearMap LinearMap.id ∘ₗ
              (_root_.TensorProduct.assoc R (X →₀ R) ((X →₀ R) ⊗[R] (X →₀ R))
                ((X →₀ R) ⊗[R] (X →₀ R))).symm.toLinearMap ∘ₗ
              _root_.TensorProduct.map LinearMap.id
                (_root_.TensorProduct.map LinearMap.id
                    (_root_.TensorProduct.comm R (X →₀ R) (X →₀ R)).toLinearMap ∘ₗ
                  (_root_.TensorProduct.tensorTensorTensorComm R (X →₀ R) (X →₀ R)
                    (X →₀ R) (X →₀ R)).toLinearMap))
            (x ⊗ₜ[R]
              (_root_.TensorProduct.comm R (X →₀ R) (X →₀ R) (ry.left i ⊗ₜ[R] ry.right i) ⊗ₜ[R]
                ∑ j ∈ rz.index,
                  _root_.TensorProduct.comm R (X →₀ R) (X →₀ R) (rz.left j ⊗ₜ[R] rz.right j)))
        = ∑ i ∈ ry.index, ∑ j ∈ rz.index,
            ((Coalgebra.counit (R := R) (ry.left i) * Coalgebra.counit (R := R) (ry.right i)) *
              (Coalgebra.counit (R := R) (rz.left j) * Coalgebra.counit (R := R) (rz.right j))) •
              x := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [_root_.TensorProduct.tmul_sum, _root_.TensorProduct.tmul_sum, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              _root_.TensorProduct.tensorTensorTensorComm_tmul, _root_.TensorProduct.map_tmul,
              LinearMap.id_apply, _root_.TensorProduct.comm_tmul,
              _root_.TensorProduct.assoc_symm_tmul, CoalgHom.toLinearMap_eq_ofClass,
              CoalgHom.coe_linearMapOfClass, permTrilinearRackAct_tmul, Finsupp.mapDomain_smul, hτ,
              smul_smul]
            congr 1
            ring
      _ = (Coalgebra.counit (R := R) y * Coalgebra.counit (R := R) z) • x := by
            simp_rw [← Finset.sum_smul, ← Finset.mul_sum, hcounit₂ z rz, ← Finset.sum_mul,
              hcounit₂ y ry]
  rw [Coalgebra.isTrilinearRack_iff_tmul]
  refine ⟨isTrilinearShelf_permTrilinearRackAct R σ,
    isTrilinearShelf_permTrilinearRackAct R σ.symm, haux (fun f ↦ ?_) , haux (fun f ↦ ?_)⟩
  · rw [← Finsupp.mapDomain_comp, σ.symm_comp_self, Finsupp.mapDomain_id]
  · rw [← Finsupp.mapDomain_comp, σ.self_comp_symm, Finsupp.mapDomain_id]

/-- Over any nontrivial commutative semiring `R`, the transposition `Equiv.swap 0 1` on `Fin 2 →₀ R`
yields a genuine non-trivial trilinear rack distinct from `Coalgebra.trivialTrilinearRackAct`. -/
theorem permTrilinearRackAct_swap_fin_two_ne_trivial [Nontrivial R] :
    permTrilinearRackAct R (Equiv.swap (0 : Fin 2) 1) ≠
      Coalgebra.trivialTrilinearRackAct R (Fin 2 →₀ R) := by
  intro h
  have happ := CoalgHom.congr_fun h
    (Finsupp.single (0 : Fin 2) 1 ⊗ₜ[R]
      (Finsupp.single (0 : Fin 2) 1 ⊗ₜ[R] Finsupp.single (0 : Fin 2) 1))
  simp only [permTrilinearRackAct_tmul, Coalgebra.trivialTrilinearRackAct_tmul,
    Finsupp.counit_single, CommSemiring.counit_apply, one_mul, one_smul, Finsupp.mapDomain_single,
    Equiv.swap_apply_left] at happ
  have hval := congrArg (fun f : Fin 2 →₀ R ↦ f 0) happ
  simp at hval

/-- Sharpness witness on the rank-`2` cocommutative coalgebra `Fin 2 →₀ R` over any nontrivial
commutative semiring `R`: `Coalgebra.rightProjTrilinearShelfAct R (Fin 2 →₀ R)` is a trilinear
shelf, yet admits no trilinear rack inverse `invT`. -/
theorem not_exists_isTrilinearRack_rightProjTrilinearShelfAct_fin_two [Nontrivial R] :
    ¬ ∃ invT : ((Fin 2 →₀ R) ⊗[R] ((Fin 2 →₀ R) ⊗[R] (Fin 2 →₀ R))) →ₗc[R] (Fin 2 →₀ R),
      Coalgebra.IsTrilinearRack R (Fin 2 →₀ R)
        (Coalgebra.rightProjTrilinearShelfAct R (Fin 2 →₀ R)) invT := by
  rintro ⟨invT, hrack⟩
  let e₀ : Fin 2 →₀ R := Finsupp.single 0 1
  let e₁ : Fin 2 →₀ R := Finsupp.single 1 1
  let r0 : Coalgebra.Repr R e₀ Unit :=
    { index := {()}
      left := fun _ ↦ e₀
      right := fun _ ↦ e₀
      eq := by simp [e₀] }
  have h0 := hrack.invT_T_repr e₀ r0 r0
  have h1 := hrack.invT_T_repr e₁ r0 r0
  have hc0 : Coalgebra.counit (R := R) e₀ = 1 := by simp [e₀]
  have hc1 : Coalgebra.counit (R := R) e₁ = 1 := by simp [e₁]
  simp only [r0, Finset.sum_singleton, Coalgebra.rightProjTrilinearShelfAct_tmul, hc0, hc1, one_mul,
    one_smul] at h0 h1
  have hval := congrArg (fun f : Fin 2 →₀ R ↦ f 0) (h0.symm.trans h1)
  simp [e₀, e₁] at hval

/-- Concrete zero-parameter sharpness witness over `ℚ`:
`Coalgebra.rightProjTrilinearShelfAct ℚ (Fin 2 →₀ ℚ)` is a trilinear shelf that admits no
trilinear rack inverse `invT`. -/
theorem not_exists_isTrilinearRack_rightProjTrilinearShelfAct_fin_two_rat :
    ¬ ∃ invT : ((Fin 2 →₀ ℚ) ⊗[ℚ] ((Fin 2 →₀ ℚ) ⊗[ℚ] (Fin 2 →₀ ℚ))) →ₗc[ℚ] (Fin 2 →₀ ℚ),
      Coalgebra.IsTrilinearRack ℚ (Fin 2 →₀ ℚ)
        (Coalgebra.rightProjTrilinearShelfAct ℚ (Fin 2 →₀ ℚ)) invT :=
  not_exists_isTrilinearRack_rightProjTrilinearShelfAct_fin_two ℚ

end SetLikeTrilinearRacks

end Finsupp

end
