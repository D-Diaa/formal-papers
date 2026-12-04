module

public import PaperLib.Algebra.TensorProduct.Twisted
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Logic.Equiv.Defs
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Comodule Algebras and Twisted Tensor Products

Given a $k$-bialgebra $H$, two right $H$-comodule algebras $A$ and $B$, and a twisting map
$R : B \otimes_k A \to A \otimes_k B$, the diagonal tensor coaction
$\rho_{A \otimes B} = (\mathrm{id}_{A \otimes B} \otimes \mu_H) \circ
(\mathrm{id}_A \otimes \tau_{H, B} \otimes \mathrm{id}_H) \circ (\rho_A \otimes \rho_B)$
conjugates across `Algebra.TwistedTensorProduct.toTensorLinearEquiv` to a right $H$-comodule
structure `twistedTensorComodule` on $A \otimes_R B$ for every twisting map $R$.

This module establishes the fundamental equivariance characterization
`comoduleAlgebra_twistedTensor_coactCompat`: the conjugated diagonal coaction on $A \otimes_R B$
is multiplicative (equivalently, makes $A \otimes_R B$ into a right $H$-comodule algebra
`twistedTensorComoduleAlgebra`) if and only if $R$ is $H$-colinear with respect to the diagonal
tensor coactions on $B \otimes_k A$ and $A \otimes_k B$ (`IsEquivariantTwistingMap`).

All results are proved under standard Lean axioms without extra axioms.

## Main declarations

- `Algebra.HopfIdealComodTwistInterop.IsEquivariantTwistingMap`: predicate asserting that a
  twisting map $R : B \otimes_k A \to A \otimes_k B$ commutes with the diagonal $H$-coactions.
- `Algebra.HopfIdealComodTwistInterop.twistedTensorCoact`,
  `Algebra.HopfIdealComodTwistInterop.twistedTensorComodule`: the right $H$-comodule structure
  on $A \otimes_R B$ for an arbitrary twisting map $R$.
- `Algebra.HopfIdealComodTwistInterop.comoduleAlgebra_twistedTensor_coactCompat`: exact
  equivalence between multiplicativity of `twistedTensorComodule` and equivariance of $R$.
- `Algebra.HopfIdealComodTwistInterop.twistedTensorComoduleAlgebra`: the right $H$-comodule
  algebra structure on $A \otimes_R B$ for an equivariant twisting map $R$, together with
  equivariant factor inclusions, universal lift, flip isomorphism, and coinvariant compatibility.
- `Algebra.HopfIdealComodTwistInterop.exists_noncomm_equivariantTwistedTensor_coinvariant`,
  `Algebra.HopfIdealComodTwistInterop.exists_not_equivariant_flip_twistedTensor`: concrete
  positive and negative sharpness witnesses.
-/

public section

open scoped TensorProduct

namespace Algebra.HopfIdealComodTwistInterop

section EquivariantTwistingMap

variable (k H A B : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A] [TauCeti.ComoduleAlgebra k H A]
  [Semiring B] [Algebra k B] [TauCeti.ComoduleAlgebra k H B]

/-- A $k$-linear map $R : B \otimes_k A \to A \otimes_k B$ is an **equivariant twisting map**
with respect to a $k$-bialgebra $H$ and right $H$-comodule algebras $A, B$ if it is a twisting
map and intertwines the diagonal $H$-coactions on $B \otimes_k A$ and $A \otimes_k B$. -/
def IsEquivariantTwistingMap (R : B ⊗[k] A →ₗ[k] A ⊗[k] B) : Prop :=
  Algebra.IsTwistingMap k A B R ∧
    TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A)

/-- Unapplied definitional equation for `IsEquivariantTwistingMap`. -/
theorem isEquivariantTwistingMap_def :
    IsEquivariantTwistingMap k H A B = fun R ↦
      Algebra.IsTwistingMap k A B R ∧
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
          _root_.TensorProduct.map R LinearMap.id ∘ₗ
            TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A) :=
  (rfl)

variable {k H A B}

/-- Characterization of `IsEquivariantTwistingMap`. -/
@[simp]
theorem isEquivariantTwistingMap_iff (R : B ⊗[k] A →ₗ[k] A ⊗[k] B) :
    IsEquivariantTwistingMap k H A B R ↔
      Algebra.IsTwistingMap k A B R ∧
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
          _root_.TensorProduct.map R LinearMap.id ∘ₗ
            TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A) :=
  Iff.rfl

/-- An equivariant twisting map is in particular a twisting map. -/
theorem IsEquivariantTwistingMap.isTwistingMap {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : IsEquivariantTwistingMap k H A B R) :
    Algebra.IsTwistingMap k A B R :=
  hR.1

/-- An equivariant twisting map commutes with the diagonal tensor coactions. -/
theorem IsEquivariantTwistingMap.coact_comp {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : IsEquivariantTwistingMap k H A B R) :
    TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A) :=
  hR.2

section TensorHom

attribute [local instance] TauCeti.Comodule.tensor

/-- Package an equivariant twisting map $R : B \otimes_k A \to A \otimes_k B$ as a morphism of
right $H$-comodules for the diagonal tensor comodule structures. -/
noncomputable def IsEquivariantTwistingMap.toComoduleHom {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : IsEquivariantTwistingMap k H A B R) :
    TauCeti.Comodule.Hom k H (B ⊗[k] A) (A ⊗[k] B) where
  toLinearMap := R
  map_coact := hR.2.symm

@[simp]
theorem IsEquivariantTwistingMap.toComoduleHom_toLinearMap {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : IsEquivariantTwistingMap k H A B R) :
    hR.toComoduleHom.toLinearMap = R :=
  (rfl)

@[simp]
theorem IsEquivariantTwistingMap.toComoduleHom_apply {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : IsEquivariantTwistingMap k H A B R) (x : B ⊗[k] A) :
    hR.toComoduleHom x = R x :=
  (rfl)

end TensorHom

end EquivariantTwistingMap

section FlipEquivariant

variable (k H A B : Type*) [CommSemiring k] [CommSemiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A] [TauCeti.ComoduleAlgebra k H A]
  [Semiring B] [Algebra k B] [TauCeti.ComoduleAlgebra k H B]

/-- When $H$ is commutative, the canonical tensor flip $B \otimes_k A \to A \otimes_k B$ is an
equivariant twisting map. -/
theorem flip_isEquivariantTwistingMap :
    IsEquivariantTwistingMap k H A B (_root_.TensorProduct.comm k B A).toLinearMap := by
  refine ⟨Algebra.flip_isTwistingMap k A B, ?_⟩
  apply _root_.TensorProduct.ext'
  intro b a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, _root_.TensorProduct.comm_tmul,
    TauCeti.Comodule.tensorCoact_tmul]
  exact (TauCeti.Comodule.tensorCombine_comm (R := k) (C := H) (M := B) (N := A)
    (TauCeti.Comodule.coact (R := k) (C := H) b)
    (TauCeti.Comodule.coact (R := k) (C := H) a)).symm

end FlipEquivariant

section TwistedComodule

variable {k H A B : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A] [TauCeti.Comodule k H A]
  [Semiring B] [Algebra k B] [TauCeti.Comodule k H B]

/-- Diagonal right $H$-coaction on the twisted tensor product $A \otimes_R B$, obtained by
conjugating `TauCeti.Comodule.tensorCoact` through `toTensorLinearEquiv hR`. -/
noncomputable def twistedTensorCoact {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) :
    Algebra.TwistedTensorProduct hR →ₗ[k] Algebra.TwistedTensorProduct hR ⊗[k] H :=
  ((Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).symm.toLinearMap).rTensor H ∘ₗ
    TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ
    (Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).toLinearMap

/-- Unfolding formula for `twistedTensorCoact`. -/
theorem twistedTensorCoact_def {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) :
    twistedTensorCoact (k := k) (H := H) hR =
      ((Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).symm.toLinearMap).rTensor H ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ
        (Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).toLinearMap :=
  (rfl)

/-- Action of `twistedTensorCoact` on pure twisted tensors. -/
@[simp]
theorem twistedTensorCoact_tmul {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) (a : A) (b : B) :
    twistedTensorCoact (k := k) (H := H) hR (Algebra.TwistedTensorProduct.tmul hR a b) =
      ((Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).symm.toLinearMap).rTensor H
        (TauCeti.Comodule.tensorCombine (R := k) (C := H) (M := A) (N := B)
          (TauCeti.Comodule.coact (R := k) (C := H) a ⊗ₜ[k]
            TauCeti.Comodule.coact (R := k) (C := H) b)) := by
  rw [twistedTensorCoact_def, LinearMap.comp_apply, LinearMap.comp_apply]
  change ((Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).symm.toLinearMap).rTensor H
    (TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) (a ⊗ₜ[k] b)) = _
  rw [TauCeti.Comodule.tensorCoact_tmul]

/-- `toTensorLinearEquiv hR` intertwines `twistedTensorCoact hR` with
`TauCeti.Comodule.tensorCoact`. -/
theorem toTensorLinearEquiv_comp_twistedTensorCoact {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) :
    ((Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).toLinearMap).rTensor H ∘ₗ
        twistedTensorCoact (k := k) (H := H) hR =
      TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ
        (Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).toLinearMap := by
  ext z
  simp [twistedTensorCoact_def, ← LinearMap.rTensor_comp_apply]

/-- Applied form of `toTensorLinearEquiv_comp_twistedTensorCoact`. -/
@[simp]
theorem toTensorLinearEquiv_rTensor_twistedTensorCoact {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) (x : Algebra.TwistedTensorProduct hR) :
    ((Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).toLinearMap).rTensor H
        (twistedTensorCoact (k := k) (H := H) hR x) =
      TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B)
        (Algebra.TwistedTensorProduct.toTensorLinearEquiv hR x) :=
  LinearMap.congr_fun (toTensorLinearEquiv_comp_twistedTensorCoact (k := k) (H := H) hR) x

/-- Coassociativity of `twistedTensorCoact`. -/
theorem twistedTensorCoact_coassoc {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) :
    _root_.TensorProduct.assoc k (Algebra.TwistedTensorProduct hR) H H ∘ₗ
        (twistedTensorCoact (k := k) (H := H) hR).rTensor H ∘ₗ
          twistedTensorCoact (k := k) (H := H) hR =
      Coalgebra.comul.lTensor (Algebra.TwistedTensorProduct hR) ∘ₗ
        twistedTensorCoact (k := k) (H := H) hR := by
  let e := Algebra.TwistedTensorProduct.toTensorLinearEquiv hR
  let eHH' := _root_.TensorProduct.congr e (.refl k (H ⊗[k] H))
  have hL : eHH'.toLinearMap ∘ₗ
      (_root_.TensorProduct.assoc k (Algebra.TwistedTensorProduct hR) H H).toLinearMap =
      (_root_.TensorProduct.assoc k (A ⊗[k] B) H H).toLinearMap ∘ₗ
        ((e.toLinearMap).rTensor H).rTensor H := by
    apply _root_.TensorProduct.ext_threefold; intro _ _ _; rfl
  have hM : eHH'.toLinearMap ∘ₗ Coalgebra.comul.lTensor (Algebra.TwistedTensorProduct hR) =
      Coalgebra.comul.lTensor (A ⊗[k] B) ∘ₗ (e.toLinearMap).rTensor H := by
    apply _root_.TensorProduct.ext'; intro _ _; simp [eHH']
  ext x; apply eHH'.injective
  have h1 := LinearMap.congr_fun hL ((twistedTensorCoact (k := k) (H := H) hR).rTensor H
    (twistedTensorCoact (k := k) (H := H) hR x))
  have h2 := LinearMap.congr_fun hM (twistedTensorCoact (k := k) (H := H) hR x)
  have hCo := LinearMap.congr_fun
    (TauCeti.Comodule.tensorCoact_coassoc (R := k) (C := H) (M := A) (N := B)) (e x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2 hCo ⊢
  rw [h1, h2, ← LinearMap.rTensor_comp_apply,
    toTensorLinearEquiv_comp_twistedTensorCoact, LinearMap.rTensor_comp_apply,
    toTensorLinearEquiv_rTensor_twistedTensorCoact, hCo]

/-- Counit law for `twistedTensorCoact`. -/
theorem twistedTensorCoact_counit {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) :
    Coalgebra.counit.lTensor (Algebra.TwistedTensorProduct hR) ∘ₗ
        twistedTensorCoact (k := k) (H := H) hR =
      (_root_.TensorProduct.mk k (Algebra.TwistedTensorProduct hR) k).flip 1 := by
  let e := Algebra.TwistedTensorProduct.toTensorLinearEquiv hR
  let eR := _root_.TensorProduct.congr e (.refl k k)
  have hM : eR.toLinearMap ∘ₗ Coalgebra.counit.lTensor (Algebra.TwistedTensorProduct hR) =
      Coalgebra.counit.lTensor (A ⊗[k] B) ∘ₗ (e.toLinearMap).rTensor H := by
    apply _root_.TensorProduct.ext'; intro _ _; simp [eR]
  ext x; apply eR.injective
  have h1 := LinearMap.congr_fun hM (twistedTensorCoact (k := k) (H := H) hR x)
  have hCo := LinearMap.congr_fun
    (TauCeti.Comodule.tensorCoact_counit (R := k) (C := H) (M := A) (N := B)) (e x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 hCo ⊢
  rw [h1, toTensorLinearEquiv_rTensor_twistedTensorCoact, hCo]
  simp [eR, e]

/-- The twisted tensor product $A \otimes_R B$ carries a canonical right $H$-comodule structure
for any twisting map $R : B \otimes_k A \to A \otimes_k B$. Registered via a definition rather than
a global instance to avoid conflicting `Comodule` instances on `TwistedTensorProduct`. -/
@[expose, instance_reducible]
noncomputable def twistedTensorComodule {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) :
    TauCeti.Comodule k H (Algebra.TwistedTensorProduct hR) where
  coact := twistedTensorCoact (k := k) (H := H) hR
  coassoc := twistedTensorCoact_coassoc (k := k) (H := H) hR
  lTensor_counit_comp_coact := twistedTensorCoact_counit (k := k) (H := H) hR

/-- The underlying coaction linear map of `twistedTensorComodule hR`. -/
theorem twistedTensorComodule_coact {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) :
    (twistedTensorComodule (k := k) (H := H) hR).coact =
      twistedTensorCoact (k := k) (H := H) hR :=
  rfl

/-- Evaluation of the coaction of `twistedTensorComodule hR`. -/
@[simp]
theorem twistedTensorComodule_coact_apply {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) (x : Algebra.TwistedTensorProduct hR) :
    (twistedTensorComodule (k := k) (H := H) hR).coact x =
      twistedTensorCoact (k := k) (H := H) hR x :=
  rfl

end TwistedComodule

section TwistedActionHelpers

private noncomputable def twistedTensorLeftActA (k H A B : Type*) [CommSemiring k] [Semiring H]
    [Module k H] [SMulCommClass k H H] [IsScalarTower k H H] [Semiring A] [Algebra k A]
    [AddCommMonoid B] [Module k B] :
    A ⊗[k] H →ₗ[k] ((A ⊗[k] B) ⊗[k] H) →ₗ[k] (A ⊗[k] B) ⊗[k] H :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun a₀ h₀ ↦
      _root_.TensorProduct.map ((LinearMap.mulLeft k a₀).rTensor B) (LinearMap.mulLeft k h₀))
    (fun _ _ _ ↦ by apply _root_.TensorProduct.ext_threefold; intro _ _ _; simp [add_mul,
      _root_.TensorProduct.add_tmul])
    (fun _ _ _ ↦ by apply _root_.TensorProduct.ext_threefold; intro _ _ _; simp
      [_root_.TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ by apply _root_.TensorProduct.ext_threefold; intro _ _ _; simp [add_mul,
      _root_.TensorProduct.tmul_add])
    (fun _ _ _ ↦ by apply _root_.TensorProduct.ext_threefold; intro _ _ _; simp [smul_mul_assoc])

private noncomputable def twistedTensorRightActB (k H A B : Type*) [CommSemiring k] [Semiring H]
    [Module k H] [SMulCommClass k H H] [IsScalarTower k H H] [AddCommMonoid A] [Module k A]
    [Semiring B] [Algebra k B] :
    B ⊗[k] H →ₗ[k] ((A ⊗[k] B) ⊗[k] H) →ₗ[k] (A ⊗[k] B) ⊗[k] H :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun b₀ g₀ ↦
      _root_.TensorProduct.map ((LinearMap.mulRight k b₀).lTensor A) (LinearMap.mulRight k g₀))
    (fun _ _ _ ↦ by apply _root_.TensorProduct.ext_threefold; intro _ _ _; simp [mul_add,
      _root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul])
    (fun _ _ _ ↦ by apply _root_.TensorProduct.ext_threefold; intro _ _ _; simp
      [_root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ by apply _root_.TensorProduct.ext_threefold; intro _ _ _; simp [mul_add,
      _root_.TensorProduct.tmul_add])
    (fun _ _ _ ↦ by apply _root_.TensorProduct.ext_threefold; intro _ _ _; simp [mul_smul_comm])

end TwistedActionHelpers

section ComoduleAlgebraBridge

variable {k H A B : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A] [TauCeti.ComoduleAlgebra k H A]
  [Semiring B] [Algebra k B] [TauCeti.ComoduleAlgebra k H B]

/-- `twistedTensorCoact` preserves the multiplicative identity `1` for any twisting map `R`. -/
theorem twistedTensorCoact_one {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) :
    twistedTensorCoact (k := k) (H := H) hR 1 = 1 := by
  change twistedTensorCoact (k := k) (H := H) hR (Algebra.TwistedTensorProduct.tmul hR 1 1) = 1
  rw [twistedTensorCoact_tmul, TauCeti.ComoduleAlgebra.coact_one,
    TauCeti.ComoduleAlgebra.coact_one, Algebra.TensorProduct.one_def,
    Algebra.TensorProduct.one_def, TauCeti.Comodule.tensorCombine_tmul_tmul, mul_one]
  rfl

/-- The canonical inclusion $A \to A \otimes_R B$ intertwines the right $H$-coactions for any
twisting map $R$. -/
theorem twistedTensor_includeLeft_coact {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) (a : A) :
    twistedTensorCoact (k := k) (H := H) hR (Algebra.TwistedTensorProduct.includeLeft hR a) =
      _root_.TensorProduct.map (Algebra.TwistedTensorProduct.includeLeft hR).toLinearMap
        LinearMap.id (TauCeti.Comodule.coact (R := k) (C := H) a) := by
  rw [Algebra.TwistedTensorProduct.includeLeft_apply, twistedTensorCoact_tmul,
    TauCeti.ComoduleAlgebra.coact_one, Algebra.TensorProduct.one_def]
  induction TauCeti.Comodule.coact (R := k) (C := H) a using _root_.TensorProduct.inductionOn with
  | add p q hp hq => simp only [_root_.TensorProduct.add_tmul, map_add, hp, hq]
  | tmul a₀ h₀ =>
    simp [Algebra.TwistedTensorProduct.includeLeft_apply]
    rfl

/-- The canonical inclusion $B \to A \otimes_R B$ intertwines the right $H$-coactions for any
twisting map $R$. -/
theorem twistedTensor_includeRight_coact {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) (b : B) :
    twistedTensorCoact (k := k) (H := H) hR (Algebra.TwistedTensorProduct.includeRight hR b) =
      _root_.TensorProduct.map (Algebra.TwistedTensorProduct.includeRight hR).toLinearMap
        LinearMap.id (TauCeti.Comodule.coact (R := k) (C := H) b) := by
  rw [Algebra.TwistedTensorProduct.includeRight_apply, twistedTensorCoact_tmul,
    TauCeti.ComoduleAlgebra.coact_one, Algebra.TensorProduct.one_def]
  induction TauCeti.Comodule.coact (R := k) (C := H) b using _root_.TensorProduct.inductionOn with
  | add p q hp hq => simp only [_root_.TensorProduct.tmul_add, map_add, hp, hq]
  | tmul b₀ g₀ =>
    simp [Algebra.TwistedTensorProduct.includeRight_apply]
    rfl

omit [TauCeti.ComoduleAlgebra k H A] [TauCeti.ComoduleAlgebra k H B] in
private lemma includeRight_mul_includeLeft_coact_rTensor {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) (p : B ⊗[k] H) (q : A ⊗[k] H) :
    ((Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).toLinearMap).rTensor H
        (_root_.TensorProduct.map (Algebra.TwistedTensorProduct.includeRight hR).toLinearMap
            LinearMap.id p *
          _root_.TensorProduct.map (Algebra.TwistedTensorProduct.includeLeft hR).toLinearMap
            LinearMap.id q) =
      _root_.TensorProduct.map R LinearMap.id
        (TauCeti.Comodule.tensorCombine (R := k) (C := H) (M := B) (N := A) (p ⊗ₜ[k] q)) := by
  induction p using _root_.TensorProduct.inductionOn with
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, add_mul, _root_.TensorProduct.add_tmul, hp₁, hp₂]
  | tmul b₀ g₀ =>
    induction q using _root_.TensorProduct.inductionOn with
    | add q₁ q₂ hq₁ hq₂ => simp only [map_add, mul_add, _root_.TensorProduct.tmul_add, hq₁, hq₂]
    | tmul a₀ h₀ =>
      simp only [_root_.TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
        TauCeti.Comodule.tensorCombine_tmul_tmul]
      change (Algebra.TwistedTensorProduct.includeRight hR b₀ *
          Algebra.TwistedTensorProduct.includeLeft hR a₀).toTensor ⊗ₜ[k] (g₀ * h₀) = _
      rw [Algebra.TwistedTensorProduct.includeRight_mul_includeLeft]

omit [TauCeti.ComoduleAlgebra k H A] [TauCeti.ComoduleAlgebra k H B] in
private lemma includeLeft_mul_includeRight_coact {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) (p : A ⊗[k] H) (q : B ⊗[k] H) :
    _root_.TensorProduct.map (Algebra.TwistedTensorProduct.includeLeft hR).toLinearMap
        LinearMap.id p *
      _root_.TensorProduct.map (Algebra.TwistedTensorProduct.includeRight hR).toLinearMap
        LinearMap.id q =
      ((Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).symm.toLinearMap).rTensor H
        (TauCeti.Comodule.tensorCombine (R := k) (C := H) (M := A) (N := B) (p ⊗ₜ[k] q)) := by
  induction p using _root_.TensorProduct.inductionOn with
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, add_mul, _root_.TensorProduct.add_tmul, hp₁, hp₂]
  | tmul a₀ h₀ =>
    induction q using _root_.TensorProduct.inductionOn with
    | add q₁ q₂ hq₁ hq₂ => simp only [map_add, mul_add, _root_.TensorProduct.tmul_add, hq₁, hq₂]
    | tmul b₀ g₀ =>
      simp only [_root_.TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TwistedTensorProduct.includeLeft_apply,
        Algebra.TwistedTensorProduct.includeRight_apply,
        ← Algebra.TwistedTensorProduct.tmul_eq_mul,
        TauCeti.Comodule.tensorCombine_tmul_tmul, LinearMap.rTensor_tmul]
      rfl

/-- **Headline equivariance characterization**: the diagonal comodule structure
`twistedTensorComodule hR` makes $A \otimes_R B$ a right $H$-comodule algebra if and only if
the twisting map $R : B \otimes_k A \to A \otimes_k B$ commutes with the diagonal tensor
coactions. -/
theorem comoduleAlgebra_twistedTensor_coactCompat
    {R : B ⊗[k] A →ₗ[k] A ⊗[k] B} (hR : Algebra.IsTwistingMap k A B R) :
    (∀ x y : Algebra.TwistedTensorProduct hR,
      (twistedTensorComodule (k := k) (H := H) hR).coact (x * y) =
        (twistedTensorComodule (k := k) (H := H) hR).coact x *
          (twistedTensorComodule (k := k) (H := H) hR).coact y) ↔
      TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
        _root_.TensorProduct.map R LinearMap.id ∘ₗ
          TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A) := by
  constructor
  · intro hmul
    apply _root_.TensorProduct.ext'; intro b a
    have hba := hmul (Algebra.TwistedTensorProduct.includeRight hR b)
      (Algebra.TwistedTensorProduct.includeLeft hR a)
    simp only [twistedTensorComodule_coact_apply] at hba
    have hEqba := congrArg
      (((Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).toLinearMap).rTensor H) hba
    rw [toTensorLinearEquiv_rTensor_twistedTensorCoact] at hEqba
    change TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B)
      (Algebra.TwistedTensorProduct.includeRight hR b *
        Algebra.TwistedTensorProduct.includeLeft hR a).toTensor = _ at hEqba
    rw [Algebra.TwistedTensorProduct.includeRight_mul_includeLeft,
      twistedTensor_includeRight_coact, twistedTensor_includeLeft_coact,
      includeRight_mul_includeLeft_coact_rTensor] at hEqba
    simpa only [LinearMap.comp_apply, TauCeti.Comodule.tensorCoact_tmul] using hEqba
  · intro hEq
    let fA : A →ₐ[k] Algebra.TwistedTensorProduct hR ⊗[k] H :=
      (Algebra.TensorProduct.map (Algebra.TwistedTensorProduct.includeLeft hR)
        (AlgHom.id k H)).comp (TauCeti.ComoduleAlgebra.coactAlgHom k H A)
    let fB : B →ₐ[k] Algebra.TwistedTensorProduct hR ⊗[k] H :=
      (Algebra.TensorProduct.map (Algebra.TwistedTensorProduct.includeRight hR)
        (AlgHom.id k H)).comp (TauCeti.ComoduleAlgebra.coactAlgHom k H B)
    have hfA_eq (a : A) : fA a = _root_.TensorProduct.map
        (Algebra.TwistedTensorProduct.includeLeft hR).toLinearMap LinearMap.id
        (TauCeti.Comodule.coact (R := k) (C := H) a) := by simp [fA]; rfl
    have hfB_eq (b : B) : fB b = _root_.TensorProduct.map
        (Algebra.TwistedTensorProduct.includeRight hR).toLinearMap LinearMap.id
        (TauCeti.Comodule.coact (R := k) (C := H) b) := by simp [fB]; rfl
    have hcompat :
        LinearMap.mul' k (Algebra.TwistedTensorProduct hR ⊗[k] H) ∘ₗ
            _root_.TensorProduct.map fB.toLinearMap fA.toLinearMap =
          LinearMap.mul' k (Algebra.TwistedTensorProduct hR ⊗[k] H) ∘ₗ
            _root_.TensorProduct.map fA.toLinearMap fB.toLinearMap ∘ₗ R := by
      apply _root_.TensorProduct.ext'; intro b a
      simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        LinearMap.mul'_apply]
      have hLiftLHS :
          fB b * fA a = twistedTensorCoact (k := k) (H := H) hR ⟨R (b ⊗ₜ[k] a)⟩ := by
        apply (_root_.TensorProduct.congr
          (Algebra.TwistedTensorProduct.toTensorLinearEquiv hR) (.refl k H)).injective
        change ((Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).toLinearMap).rTensor H
            (fB b * fA a) =
          ((Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).toLinearMap).rTensor H
            (twistedTensorCoact (k := k) (H := H) hR ⟨R (b ⊗ₜ[k] a)⟩)
        rw [hfB_eq, hfA_eq, includeRight_mul_includeLeft_coact_rTensor,
          ← TauCeti.Comodule.tensorCoact_tmul]
        have hE := LinearMap.congr_fun hEq (b ⊗ₜ[k] a)
        simp only [LinearMap.comp_apply] at hE
        rw [← hE, toTensorLinearEquiv_rTensor_twistedTensorCoact]; rfl
      have hPhi (w : A ⊗[k] B) :
          LinearMap.mul' k (Algebra.TwistedTensorProduct hR ⊗[k] H)
            (_root_.TensorProduct.map fA.toLinearMap fB.toLinearMap w) =
            twistedTensorCoact (k := k) (H := H) hR ⟨w⟩ := by
        induction w using _root_.TensorProduct.inductionOn with
        | add u v hu hv =>
          rw [show (⟨u + v⟩ : Algebra.TwistedTensorProduct hR) = ⟨u⟩ + ⟨v⟩ from rfl,
            map_add, map_add, map_add, hu, hv]
        | tmul x y =>
          simp only [_root_.TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
            LinearMap.mul'_apply, hfA_eq, hfB_eq, includeLeft_mul_includeRight_coact]
          exact (twistedTensorCoact_tmul (k := k) (H := H) hR x y).symm
      rw [hLiftLHS, ← hPhi (R (b ⊗ₜ[k] a))]
    let liftCoact := Algebra.TwistedTensorProduct.lift (hR := hR) fA fB hcompat
    intro x y
    have hLiftEq (z : Algebra.TwistedTensorProduct hR) :
        liftCoact z = twistedTensorCoact (k := k) (H := H) hR z := by
      induction z using Algebra.TwistedTensorProduct.inductionOn with
      | add _ _ hu hv => rw [map_add, map_add, hu, hv]
      | tmul a b =>
        rw [Algebra.TwistedTensorProduct.lift_tmul, hfA_eq, hfB_eq,
          includeLeft_mul_includeRight_coact, twistedTensorCoact_tmul]
    simp only [twistedTensorComodule_coact_apply, ← hLiftEq]
    exact map_mul liftCoact x y

/-- Given an equivariant twisting map $R : B \otimes_k A \to A \otimes_k B$, equip the twisted
tensor product $A \otimes_R B$ with the structure of a right $H$-comodule algebra. -/
@[expose, instance_reducible]
noncomputable def twistedTensorComoduleAlgebra {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R)
    (hEq : TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A)) :
    TauCeti.ComoduleAlgebra k H (Algebra.TwistedTensorProduct hR) where
  toComodule := twistedTensorComodule (k := k) (H := H) hR
  coact_one := twistedTensorCoact_one (k := k) (H := H) hR
  coact_mul := (comoduleAlgebra_twistedTensor_coactCompat (k := k) (H := H) hR).mpr hEq

@[simp]
theorem twistedTensorComoduleAlgebra_toComodule {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R)
    (hEq : TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A)) :
    (twistedTensorComoduleAlgebra (k := k) (H := H) hR hEq).toComodule =
      twistedTensorComodule (k := k) (H := H) hR :=
  rfl

/-- Evaluation of `coactAlgHom` on `TwistedTensorProduct hR`. -/
theorem twistedTensorComoduleAlgebra_coactAlgHom_apply {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R)
    (hEq : TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A))
    (x : Algebra.TwistedTensorProduct hR) :
    let _ := twistedTensorComoduleAlgebra (k := k) (H := H) hR hEq
    TauCeti.ComoduleAlgebra.coactAlgHom k H (Algebra.TwistedTensorProduct hR) x =
      twistedTensorCoact (k := k) (H := H) hR x := by
  intro _
  rw [TauCeti.ComoduleAlgebra.coactAlgHom_apply]
  rfl

private lemma tensorCoact_mulMap_core {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hEq : TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A))
    (u v : A ⊗[k] B) :
    TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B)
        (Algebra.TwistedTensorProduct.mulMap R (u ⊗ₜ[k] v)) =
      (Algebra.TwistedTensorProduct.mulMap R).rTensor H
        (TauCeti.Comodule.tensorCombine (R := k) (C := H) (M := A ⊗[k] B) (N := A ⊗[k] B)
          (TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) u ⊗ₜ[k]
            TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) v)) := by
  have hCoactSandwich (a : A) (b' : B) (w : A ⊗[k] B) :
      TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B)
          (((LinearMap.mulLeft k a).rTensor B) (((LinearMap.mulRight k b').lTensor A) w)) =
        twistedTensorLeftActA k H A B (TauCeti.Comodule.coact (R := k) (C := H) a)
          (twistedTensorRightActB k H A B (TauCeti.Comodule.coact (R := k) (C := H) b')
            (TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) w)) := by
    induction w using _root_.TensorProduct.inductionOn with
    | add _ _ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
    | tmul x y =>
      simp only [LinearMap.lTensor_tmul, LinearMap.mulRight_apply, LinearMap.rTensor_tmul,
        LinearMap.mulLeft_apply, TauCeti.Comodule.tensorCoact_tmul,
        TauCeti.ComoduleAlgebra.coact_mul]
      induction TauCeti.Comodule.coact (R := k) (C := H) a using
          _root_.TensorProduct.inductionOn with
      | add _ _ h₁ h₂ =>
        simp only [add_mul, _root_.TensorProduct.add_tmul, map_add, LinearMap.add_apply, h₁, h₂]
      | tmul a₀ h₀ =>
        induction TauCeti.Comodule.coact (R := k) (C := H) x using
            _root_.TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [mul_add, _root_.TensorProduct.add_tmul, map_add, h₁, h₂]
        | tmul x₀ k₁ =>
          induction TauCeti.Comodule.coact (R := k) (C := H) y using
              _root_.TensorProduct.inductionOn with
          | add _ _ h₁ h₂ => simp only [add_mul, _root_.TensorProduct.tmul_add, map_add, h₁, h₂]
          | tmul y₀ k₂ =>
            induction TauCeti.Comodule.coact (R := k) (C := H) b' using
                _root_.TensorProduct.inductionOn with
            | add _ _ h₁ h₂ => simp only [mul_add, _root_.TensorProduct.tmul_add, map_add,
              LinearMap.add_apply, h₁, h₂]
            | tmul b'₀ g'₀ =>
              simp only [Algebra.TensorProduct.tmul_mul_tmul,
                TauCeti.Comodule.tensorCombine_tmul_tmul, twistedTensorLeftActA,
                twistedTensorRightActB, _root_.TensorProduct.lift.tmul, LinearMap.mk₂_apply,
                _root_.TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
                LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]
  have hApplySandwich (a₀ : A) (h₀ : H) (b'₀ : B) (g'₀ : H) (w : A ⊗[k] B) (m : H) :
      twistedTensorLeftActA k H A B (a₀ ⊗ₜ[k] h₀)
          (twistedTensorRightActB k H A B (b'₀ ⊗ₜ[k] g'₀) (w ⊗ₜ[k] m)) =
        (((LinearMap.mulLeft k a₀).rTensor B)
            (((LinearMap.mulRight k b'₀).lTensor A) w)) ⊗ₜ[k] (h₀ * (m * g'₀)) := by
    induction w using _root_.TensorProduct.inductionOn with
    | add _ _ hw₁ hw₂ => simp only [_root_.TensorProduct.add_tmul, map_add, hw₁, hw₂]
    | tmul _ _ => simp [twistedTensorLeftActA, twistedTensorRightActB]
  induction u using _root_.TensorProduct.inductionOn with
  | add _ _ hu₁ hu₂ => simp only [_root_.TensorProduct.add_tmul, map_add, hu₁, hu₂]
  | tmul a b =>
    induction v using _root_.TensorProduct.inductionOn with
    | add _ _ hv₁ hv₂ => simp only [_root_.TensorProduct.tmul_add, map_add, hv₁, hv₂]
    | tmul a' b' =>
      rw [Algebra.TwistedTensorProduct.mulMap_tmul_tmul, hCoactSandwich a b' (R (b ⊗ₜ[k] a'))]
      have hEqba := LinearMap.congr_fun hEq (b ⊗ₜ[k] a')
      simp only [LinearMap.comp_apply] at hEqba
      rw [hEqba, TauCeti.Comodule.tensorCoact_tmul, TauCeti.Comodule.tensorCoact_tmul,
        TauCeti.Comodule.tensorCoact_tmul]
      induction TauCeti.Comodule.coact (R := k) (C := H) a using
          _root_.TensorProduct.inductionOn with
      | add _ _ h₁ h₂ =>
        simp only [map_add, LinearMap.add_apply, _root_.TensorProduct.add_tmul, h₁, h₂]
      | tmul a₀ h₀ =>
        induction TauCeti.Comodule.coact (R := k) (C := H) b using
            _root_.TensorProduct.inductionOn with
        | add _ _ h₁ h₂ =>
          simp only [_root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul, map_add, h₁, h₂]
        | tmul b₀ g₀ =>
          induction TauCeti.Comodule.coact (R := k) (C := H) a' using
              _root_.TensorProduct.inductionOn with
          | add _ _ h₁ h₂ =>
            simp only [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add, map_add, h₁,
              h₂]
          | tmul a'₀ h'₀ =>
            induction TauCeti.Comodule.coact (R := k) (C := H) b' using
                _root_.TensorProduct.inductionOn with
            | add _ _ h₁ h₂ =>
              simp only [map_add, LinearMap.add_apply, _root_.TensorProduct.tmul_add, h₁, h₂]
            | tmul b'₀ g'₀ =>
              simp only [TauCeti.Comodule.tensorCombine_tmul_tmul, _root_.TensorProduct.map_tmul,
                LinearMap.id_apply, hApplySandwich, LinearMap.rTensor_tmul,
                Algebra.TwistedTensorProduct.mulMap_tmul_tmul, mul_assoc]

/-- Compatibility of `TauCeti.Comodule.tensorCoact` with `Algebra.TwistedTensorProduct.mulMap`
for an equivariant twisting map. -/
theorem twistedTensor_tensorCoact_mulMap {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hEq : TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A))
    (u v : A ⊗[k] B) :
    TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B)
        (Algebra.TwistedTensorProduct.mulMap R (u ⊗ₜ[k] v)) =
      (Algebra.TwistedTensorProduct.mulMap R).rTensor H
        (TauCeti.Comodule.tensorCombine (R := k) (C := H) (M := A ⊗[k] B) (N := A ⊗[k] B)
          (TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) u ⊗ₜ[k]
            TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) v)) :=
  tensorCoact_mulMap_core (k := k) (H := H) hEq u v

/-- Compatibility between `coactAlgHom k H (TwistedTensorProduct hR)`,
`Algebra.TwistedTensorProduct.mulMap R`, and `Algebra.TwistedTensorProduct.toTensorLinearEquiv`. -/
theorem twistedTensor_coactAlgHom_mulMap {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R)
    (hEq : TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A))
    (x y : Algebra.TwistedTensorProduct hR) :
    let _ := twistedTensorComoduleAlgebra (k := k) (H := H) hR hEq
    ((Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).toLinearMap).rTensor H
        (TauCeti.ComoduleAlgebra.coactAlgHom k H (Algebra.TwistedTensorProduct hR) (x * y)) =
      (Algebra.TwistedTensorProduct.mulMap R).rTensor H
        (TauCeti.Comodule.tensorCombine (R := k) (C := H) (M := A ⊗[k] B) (N := A ⊗[k] B)
          (((Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).toLinearMap).rTensor H
              (TauCeti.ComoduleAlgebra.coactAlgHom k H (Algebra.TwistedTensorProduct hR) x) ⊗ₜ[k]
            ((Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).toLinearMap).rTensor H
              (TauCeti.ComoduleAlgebra.coactAlgHom k H (Algebra.TwistedTensorProduct hR) y))) := by
  intro _
  simp only [twistedTensorComoduleAlgebra_coactAlgHom_apply,
    toTensorLinearEquiv_rTensor_twistedTensorCoact]
  change TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B)
      (Algebra.TwistedTensorProduct.mulMap R (x.toTensor ⊗ₜ[k] y.toTensor)) = _
  exact tensorCoact_mulMap_core (k := k) (H := H) hEq x.toTensor y.toTensor

section ComoduleHomBridge

attribute [local instance] twistedTensorComodule

/-- Left factor inclusion $A \to A \otimes_R B$ as a morphism of right $H$-comodules. -/
noncomputable def twistedTensorIncludeLeftComoduleHom {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) :
    TauCeti.Comodule.Hom k H A (Algebra.TwistedTensorProduct hR) where
  toLinearMap := (Algebra.TwistedTensorProduct.includeLeft hR).toLinearMap
  map_coact := by ext a; exact (twistedTensor_includeLeft_coact (k := k) (H := H) hR a).symm

@[simp]
theorem twistedTensorIncludeLeftComoduleHom_toLinearMap {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) :
    (twistedTensorIncludeLeftComoduleHom (k := k) (H := H) hR).toLinearMap =
      (Algebra.TwistedTensorProduct.includeLeft hR).toLinearMap :=
  (rfl)

@[simp]
theorem twistedTensorIncludeLeftComoduleHom_apply {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) (a : A) :
    twistedTensorIncludeLeftComoduleHom (k := k) (H := H) hR a =
      Algebra.TwistedTensorProduct.includeLeft hR a :=
  (rfl)

/-- Right factor inclusion $B \to A \otimes_R B$ as a morphism of right $H$-comodules. -/
noncomputable def twistedTensorIncludeRightComoduleHom {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) :
    TauCeti.Comodule.Hom k H B (Algebra.TwistedTensorProduct hR) where
  toLinearMap := (Algebra.TwistedTensorProduct.includeRight hR).toLinearMap
  map_coact := by ext b; exact (twistedTensor_includeRight_coact (k := k) (H := H) hR b).symm

@[simp]
theorem twistedTensorIncludeRightComoduleHom_toLinearMap {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) :
    (twistedTensorIncludeRightComoduleHom (k := k) (H := H) hR).toLinearMap =
      (Algebra.TwistedTensorProduct.includeRight hR).toLinearMap :=
  (rfl)

@[simp]
theorem twistedTensorIncludeRightComoduleHom_apply {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R) (b : B) :
    twistedTensorIncludeRightComoduleHom (k := k) (H := H) hR b =
      Algebra.TwistedTensorProduct.includeRight hR b :=
  (rfl)

/-- The universal algebra lift $A \otimes_R B \to X$ is a morphism of right $H$-comodules whenever
the component algebra homomorphisms $f_A : A \to X$ and $f_B : B \to X$ are $H$-comodule
morphisms. -/
noncomputable def twistedTensorLiftComoduleHom {X : Type*} [Semiring X] [Algebra k X]
    [TauCeti.ComoduleAlgebra k H X]
    {R : B ⊗[k] A →ₗ[k] A ⊗[k] B} (hR : Algebra.IsTwistingMap k A B R)
    (fA : A →ₐ[k] X) (fB : B →ₐ[k] X)
    (hcompat : LinearMap.mul' k X ∘ₗ _root_.TensorProduct.map fB.toLinearMap fA.toLinearMap =
      LinearMap.mul' k X ∘ₗ _root_.TensorProduct.map fA.toLinearMap fB.toLinearMap ∘ₗ R)
    (hfA : _root_.TensorProduct.map fA.toLinearMap LinearMap.id ∘ₗ
        TauCeti.Comodule.coact (R := k) (C := H) (M := A) =
      TauCeti.Comodule.coact (R := k) (C := H) (M := X) ∘ₗ fA.toLinearMap)
    (hfB : _root_.TensorProduct.map fB.toLinearMap LinearMap.id ∘ₗ
        TauCeti.Comodule.coact (R := k) (C := H) (M := B) =
      TauCeti.Comodule.coact (R := k) (C := H) (M := X) ∘ₗ fB.toLinearMap) :
    TauCeti.Comodule.Hom k H (Algebra.TwistedTensorProduct hR) X where
  toLinearMap := (Algebra.TwistedTensorProduct.lift (hR := hR) fA fB hcompat).toLinearMap
  map_coact := by
    ext z
    induction z using Algebra.TwistedTensorProduct.inductionOn with
    | add _ _ hu hv => simp only [LinearMap.comp_apply, map_add] at hu hv ⊢; rw [hu, hv]
    | tmul a b =>
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Algebra.TwistedTensorProduct.lift_tmul, TauCeti.ComoduleAlgebra.coact_mul,
        twistedTensorComodule_coact_apply, twistedTensorCoact_tmul]
      have ha := LinearMap.congr_fun hfA a; have hb := LinearMap.congr_fun hfB b
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at ha hb
      rw [← ha, ← hb]
      induction TauCeti.Comodule.coact (R := k) (C := H) a using
          _root_.TensorProduct.inductionOn with
      | add _ _ hp₁ hp₂ => simp only [_root_.TensorProduct.add_tmul, map_add, add_mul, hp₁, hp₂]
      | tmul a₀ h₀ =>
        induction TauCeti.Comodule.coact (R := k) (C := H) b using
            _root_.TensorProduct.inductionOn with
        | add _ _ hq₁ hq₂ => simp only [_root_.TensorProduct.tmul_add, map_add, mul_add, hq₁, hq₂]
        | tmul b₀ g₀ =>
          simp only [TauCeti.Comodule.tensorCombine_tmul_tmul, LinearMap.rTensor_tmul,
            _root_.TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply,
            Algebra.TensorProduct.tmul_mul_tmul]
          change Algebra.TwistedTensorProduct.lift (hR := hR) fA fB hcompat
            (Algebra.TwistedTensorProduct.tmul hR a₀ b₀) ⊗ₜ[k] (h₀ * g₀) = _
          rw [Algebra.TwistedTensorProduct.lift_tmul]

@[simp]
theorem twistedTensorLiftComoduleHom_toLinearMap {X : Type*} [Semiring X] [Algebra k X]
    [TauCeti.ComoduleAlgebra k H X]
    {R : B ⊗[k] A →ₗ[k] A ⊗[k] B} (hR : Algebra.IsTwistingMap k A B R)
    (fA : A →ₐ[k] X) (fB : B →ₐ[k] X)
    (hcompat : LinearMap.mul' k X ∘ₗ _root_.TensorProduct.map fB.toLinearMap fA.toLinearMap =
      LinearMap.mul' k X ∘ₗ _root_.TensorProduct.map fA.toLinearMap fB.toLinearMap ∘ₗ R)
    (hfA : _root_.TensorProduct.map fA.toLinearMap LinearMap.id ∘ₗ
        TauCeti.Comodule.coact (R := k) (C := H) (M := A) =
      TauCeti.Comodule.coact (R := k) (C := H) (M := X) ∘ₗ fA.toLinearMap)
    (hfB : _root_.TensorProduct.map fB.toLinearMap LinearMap.id ∘ₗ
        TauCeti.Comodule.coact (R := k) (C := H) (M := B) =
      TauCeti.Comodule.coact (R := k) (C := H) (M := X) ∘ₗ fB.toLinearMap) :
    (twistedTensorLiftComoduleHom (k := k) (H := H) hR fA fB hcompat hfA hfB).toLinearMap =
      (Algebra.TwistedTensorProduct.lift (hR := hR) fA fB hcompat).toLinearMap :=
  (rfl)

@[simp]
theorem twistedTensorLiftComoduleHom_apply {X : Type*} [Semiring X] [Algebra k X]
    [TauCeti.ComoduleAlgebra k H X]
    {R : B ⊗[k] A →ₗ[k] A ⊗[k] B} (hR : Algebra.IsTwistingMap k A B R)
    (fA : A →ₐ[k] X) (fB : B →ₐ[k] X)
    (hcompat : LinearMap.mul' k X ∘ₗ _root_.TensorProduct.map fB.toLinearMap fA.toLinearMap =
      LinearMap.mul' k X ∘ₗ _root_.TensorProduct.map fA.toLinearMap fB.toLinearMap ∘ₗ R)
    (hfA : _root_.TensorProduct.map fA.toLinearMap LinearMap.id ∘ₗ
        TauCeti.Comodule.coact (R := k) (C := H) (M := A) =
      TauCeti.Comodule.coact (R := k) (C := H) (M := X) ∘ₗ fA.toLinearMap)
    (hfB : _root_.TensorProduct.map fB.toLinearMap LinearMap.id ∘ₗ
        TauCeti.Comodule.coact (R := k) (C := H) (M := B) =
      TauCeti.Comodule.coact (R := k) (C := H) (M := X) ∘ₗ fB.toLinearMap)
    (x : Algebra.TwistedTensorProduct hR) :
    twistedTensorLiftComoduleHom (k := k) (H := H) hR fA fB hcompat hfA hfB x =
      Algebra.TwistedTensorProduct.lift (hR := hR) fA fB hcompat x :=
  (rfl)

end ComoduleHomBridge

end ComoduleAlgebraBridge

section FlipComoduleHom

variable (k H A B : Type*) [CommSemiring k] [CommSemiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A] [TauCeti.ComoduleAlgebra k H A]
  [Semiring B] [Algebra k B] [TauCeti.ComoduleAlgebra k H B]

/-- When $H$ is commutative, `Algebra.TwistedTensorProduct.flipAlgEquiv` commutes with the
comodule-algebra coaction and the diagonal tensor coaction. -/
theorem twistedTensor_flipAlgEquiv_coact :
    let _ := twistedTensorComoduleAlgebra (k := k) (H := H)
      (Algebra.flip_isTwistingMap k A B)
      (flip_isEquivariantTwistingMap k H A B).coact_comp
    _root_.TensorProduct.map (Algebra.TwistedTensorProduct.flipAlgEquiv k A B).toLinearMap
        LinearMap.id ∘ₗ
      (TauCeti.ComoduleAlgebra.coactAlgHom k H
        (Algebra.TwistedTensorProduct (Algebra.flip_isTwistingMap k A B))).toLinearMap =
      TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ
        (Algebra.TwistedTensorProduct.flipAlgEquiv k A B).toLinearMap := by
  intro _
  ext x
  have h1 := toTensorLinearEquiv_rTensor_twistedTensorCoact (k := k) (H := H)
    (Algebra.flip_isTwistingMap k A B) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TauCeti.ComoduleAlgebra.toLinearMap_coactAlgHom]
  exact h1

section FlipHom

attribute [local instance] TauCeti.Comodule.tensor
attribute [local instance] twistedTensorComodule

/-- When $H$ is commutative, `Algebra.TwistedTensorProduct.flipAlgEquiv` is an isomorphism of
right $H$-comodules from the flip twisted tensor product to $A \otimes_k B$. -/
noncomputable def twistedTensorFlipComoduleHom :
    TauCeti.Comodule.Hom k H
      (Algebra.TwistedTensorProduct (Algebra.flip_isTwistingMap k A B)) (A ⊗[k] B) where
  toLinearMap := (Algebra.TwistedTensorProduct.flipAlgEquiv k A B).toLinearMap
  map_coact := by
    have h := twistedTensor_flipAlgEquiv_coact k H A B
    dsimp only at h
    rw [TauCeti.ComoduleAlgebra.toLinearMap_coactAlgHom] at h
    exact h

@[simp]
theorem twistedTensorFlipComoduleHom_toLinearMap :
    (twistedTensorFlipComoduleHom k H A B).toLinearMap =
      (Algebra.TwistedTensorProduct.flipAlgEquiv k A B).toLinearMap :=
  (rfl)

@[simp]
theorem twistedTensorFlipComoduleHom_apply
    (x : Algebra.TwistedTensorProduct (Algebra.flip_isTwistingMap k A B)) :
    twistedTensorFlipComoduleHom k H A B x =
      Algebra.TwistedTensorProduct.flipAlgEquiv k A B x :=
  (rfl)

end FlipHom

end FlipComoduleHom

section Coinvariants

variable {k H A B : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A] [TauCeti.ComoduleAlgebra k H A]
  [Semiring B] [Algebra k B] [TauCeti.ComoduleAlgebra k H B]

/-- Pure twisted tensors of coinvariants are coinvariants in $A \otimes_R B$. -/
theorem twistedTensor_tmul_mem_coinvariants {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R)
    (hEq : TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A))
    {a : A} {b : B}
    (ha : a ∈ TauCeti.ComoduleAlgebra.coinvariants k H A)
    (hb : b ∈ TauCeti.ComoduleAlgebra.coinvariants k H B) :
    let _ := twistedTensorComoduleAlgebra (k := k) (H := H) hR hEq
    Algebra.TwistedTensorProduct.tmul hR a b ∈
      TauCeti.ComoduleAlgebra.coinvariants k H (Algebra.TwistedTensorProduct hR) := by
  intro _
  rw [TauCeti.ComoduleAlgebra.mem_coinvariants] at ha hb ⊢
  change twistedTensorCoact (k := k) (H := H) hR (Algebra.TwistedTensorProduct.tmul hR a b) = _
  rw [twistedTensorCoact_tmul, ha, hb, TauCeti.Comodule.tensorCombine_tmul_tmul, mul_one]
  rfl

/-- The left factor inclusion preserves coinvariants. -/
theorem twistedTensor_includeLeft_mem_coinvariants {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R)
    (hEq : TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A))
    {a : A} (ha : a ∈ TauCeti.ComoduleAlgebra.coinvariants k H A) :
    let _ := twistedTensorComoduleAlgebra (k := k) (H := H) hR hEq
    Algebra.TwistedTensorProduct.includeLeft hR a ∈
      TauCeti.ComoduleAlgebra.coinvariants k H (Algebra.TwistedTensorProduct hR) := by
  rw [Algebra.TwistedTensorProduct.includeLeft_apply]
  exact twistedTensor_tmul_mem_coinvariants (k := k) (H := H) hR hEq ha (one_mem _)

/-- The right factor inclusion preserves coinvariants. -/
theorem twistedTensor_includeRight_mem_coinvariants {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R)
    (hEq : TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A))
    {b : B} (hb : b ∈ TauCeti.ComoduleAlgebra.coinvariants k H B) :
    let _ := twistedTensorComoduleAlgebra (k := k) (H := H) hR hEq
    Algebra.TwistedTensorProduct.includeRight hR b ∈
      TauCeti.ComoduleAlgebra.coinvariants k H (Algebra.TwistedTensorProduct hR) := by
  rw [Algebra.TwistedTensorProduct.includeRight_apply]
  exact twistedTensor_tmul_mem_coinvariants (k := k) (H := H) hR hEq (one_mem _) hb

section FixedMulMap

attribute [local instance] TauCeti.Comodule.tensor

/-- For an equivariant linear map $R$, the twisted multiplication `mulMap R` preserves the fixed
subcomodule of $A \otimes_k B$. -/
theorem twistedTensor_mulMap_mem_fixedSubcomodule {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hEq : TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A))
    {u v : A ⊗[k] B}
    (hu : u ∈ TauCeti.Comodule.fixedSubcomodule k H (A ⊗[k] B))
    (hv : v ∈ TauCeti.Comodule.fixedSubcomodule k H (A ⊗[k] B)) :
    Algebra.TwistedTensorProduct.mulMap R (u ⊗ₜ[k] v) ∈
      TauCeti.Comodule.fixedSubcomodule k H (A ⊗[k] B) := by
  rw [TauCeti.Comodule.mem_fixedSubcomodule] at hu hv ⊢
  change TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B)
    (Algebra.TwistedTensorProduct.mulMap R (u ⊗ₜ[k] v)) = _
  rw [tensorCoact_mulMap_core (k := k) (H := H) hEq]
  change (Algebra.TwistedTensorProduct.mulMap R).rTensor H
    (TauCeti.Comodule.tensorCombine (R := k) (C := H) (M := A ⊗[k] B) (N := A ⊗[k] B)
      (TauCeti.Comodule.coact (R := k) (C := H) u ⊗ₜ[k]
        TauCeti.Comodule.coact (R := k) (C := H) v)) = _
  rw [hu, hv, TauCeti.Comodule.tensorCombine_tmul_tmul, mul_one, LinearMap.rTensor_tmul]

end FixedMulMap

/-- Simplification rule for the diagonal coaction on a `mulMap R` product of pure tensors of
coinvariants. -/
@[simp]
theorem twistedTensor_mulMap_coinvariant_simp (R : B ⊗[k] A →ₗ[k] A ⊗[k] B)
    (hEq : TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A))
    {a a' : A} {b b' : B}
    (ha : a ∈ TauCeti.ComoduleAlgebra.coinvariants k H A)
    (hb : b ∈ TauCeti.ComoduleAlgebra.coinvariants k H B)
    (ha' : a' ∈ TauCeti.ComoduleAlgebra.coinvariants k H A)
    (hb' : b' ∈ TauCeti.ComoduleAlgebra.coinvariants k H B) :
    TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B)
        (Algebra.TwistedTensorProduct.mulMap R ((a ⊗ₜ[k] b) ⊗ₜ[k] (a' ⊗ₜ[k] b'))) =
      Algebra.TwistedTensorProduct.mulMap R ((a ⊗ₜ[k] b) ⊗ₜ[k] (a' ⊗ₜ[k] b')) ⊗ₜ[k] (1 : H) := by
  let _ := TauCeti.Comodule.tensor k H A B
  rw [TauCeti.ComoduleAlgebra.mem_coinvariants] at ha hb ha' hb'
  have hfix : ∀ {x : A} {y : B},
      TauCeti.Comodule.coact (R := k) (C := H) x = x ⊗ₜ[k] 1 →
      TauCeti.Comodule.coact (R := k) (C := H) y = y ⊗ₜ[k] 1 →
      x ⊗ₜ[k] y ∈ TauCeti.Comodule.fixedSubcomodule k H (A ⊗[k] B) := by
    intro x y hx hy
    rw [TauCeti.Comodule.mem_fixedSubcomodule]
    change TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) (x ⊗ₜ[k] y) = _
    rw [TauCeti.Comodule.tensorCoact_tmul, hx, hy, TauCeti.Comodule.tensorCombine_tmul_tmul,
      mul_one]
  exact TauCeti.Comodule.mem_fixedSubcomodule.mp
    (twistedTensor_mulMap_mem_fixedSubcomodule (k := k) (H := H) hEq (hfix ha hb) (hfix ha' hb'))

end Coinvariants

section Witnesses

private def zmod2Sign (a b : ZMod 2) : ℚ := if a = 1 ∧ b = 1 then -1 else 1

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod2Sign_zero_left (b : ZMod 2) : zmod2Sign 0 b = 1 := by
  rcases zmod2_cases b with rfl | rfl <;> norm_num [zmod2Sign]

private lemma zmod2Sign_zero_right (a : ZMod 2) : zmod2Sign a 0 = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> norm_num [zmod2Sign]

private lemma zmod2Sign_add_left (a₁ a₂ b : ZMod 2) :
    zmod2Sign (a₁ + a₂) b = zmod2Sign a₁ b * zmod2Sign a₂ b := by
  rcases zmod2_cases a₁ with rfl | rfl <;> rcases zmod2_cases a₂ with rfl | rfl <;>
    rcases zmod2_cases b with rfl | rfl <;> norm_num [zmod2Sign]; decide

private lemma zmod2Sign_add_right (a b₁ b₂ : ZMod 2) :
    zmod2Sign a (b₁ + b₂) = zmod2Sign a b₁ * zmod2Sign a b₂ := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b₁ with rfl | rfl <;>
    rcases zmod2_cases b₂ with rfl | rfl <;> norm_num [zmod2Sign]; decide

private abbrev ZMod2GroupAlg : Type := MonoidAlgebra ℚ (Multiplicative (ZMod 2))

private noncomputable def zmod2InnerTwist (g : Multiplicative (ZMod 2)) :
    ZMod2GroupAlg →ₗ[ℚ] ZMod2GroupAlg ⊗[ℚ] ZMod2GroupAlg :=
  Finsupp.lsum ℚ (fun h : Multiplicative (ZMod 2) ↦
    LinearMap.toSpanSingleton ℚ (ZMod2GroupAlg ⊗[ℚ] ZMod2GroupAlg)
      (zmod2Sign (Multiplicative.toAdd g) (Multiplicative.toAdd h) •
        (MonoidAlgebra.single h (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single g (1 : ℚ)))) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

private noncomputable def zmod2SignTwist :
    ZMod2GroupAlg ⊗[ℚ] ZMod2GroupAlg →ₗ[ℚ] ZMod2GroupAlg ⊗[ℚ] ZMod2GroupAlg :=
  _root_.TensorProduct.lift <|
    Finsupp.lsum ℚ (fun g : Multiplicative (ZMod 2) ↦
      LinearMap.toSpanSingleton ℚ (ZMod2GroupAlg →ₗ[ℚ] ZMod2GroupAlg ⊗[ℚ] ZMod2GroupAlg)
        (zmod2InnerTwist g)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

private lemma zmod2SignTwist_single (g h : Multiplicative (ZMod 2)) (r s : ℚ) :
    zmod2SignTwist (MonoidAlgebra.single g r ⊗ₜ[ℚ] MonoidAlgebra.single h s) =
      (r * s * zmod2Sign (Multiplicative.toAdd g) (Multiplicative.toAdd h)) •
        (MonoidAlgebra.single h (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single g (1 : ℚ)) := by
  simp only [zmod2SignTwist, _root_.TensorProduct.lift.tmul, LinearMap.comp_apply,
    LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply,
    zmod2InnerTwist, smul_smul]
  ring_nf

private lemma rat_comul_one : Coalgebra.comul (R := ℚ) (1 : ℚ) = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) := by
  rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]

private lemma zmod2_apply_eq {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : ZMod2GroupAlg →ₗ[ℚ] M)
    (h : ∀ x, f (MonoidAlgebra.single x 1) = g (MonoidAlgebra.single x 1))
    (a : ZMod2GroupAlg) : f a = g a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hu hv => simp [hu, hv]
  | single x r =>
    rw [show MonoidAlgebra.single x r = r • MonoidAlgebra.single x (1 : ℚ) by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul, map_smul, h x]

private lemma zmod2_apply₂ {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : ZMod2GroupAlg ⊗[ℚ] ZMod2GroupAlg →ₗ[ℚ] M)
    (h : ∀ x y, f (MonoidAlgebra.single x 1 ⊗ₜ[ℚ] MonoidAlgebra.single y 1) =
      g (MonoidAlgebra.single x 1 ⊗ₜ[ℚ] MonoidAlgebra.single y 1))
    (z : ZMod2GroupAlg ⊗[ℚ] ZMod2GroupAlg) : f z = g z := by
  induction z using _root_.TensorProduct.inductionOn with
  | add _ _ hu hv => simp [hu, hv]
  | tmul a b =>
    refine zmod2_apply_eq (f ∘ₗ (_root_.TensorProduct.mk ℚ _ _).flip b)
      (g ∘ₗ (_root_.TensorProduct.mk ℚ _ _).flip b) (fun x ↦ ?_) a
    exact zmod2_apply_eq (f ∘ₗ _root_.TensorProduct.mk ℚ _ _ (MonoidAlgebra.single x 1))
      (g ∘ₗ _root_.TensorProduct.mk ℚ _ _ (MonoidAlgebra.single x 1)) (h x) b

private lemma zmod2_ext₂ {M : Type*} [AddCommMonoid M] [Module ℚ M]
    {f g : ZMod2GroupAlg ⊗[ℚ] ZMod2GroupAlg →ₗ[ℚ] M}
    (h : ∀ x y, f (MonoidAlgebra.single x 1 ⊗ₜ[ℚ] MonoidAlgebra.single y 1) =
      g (MonoidAlgebra.single x 1 ⊗ₜ[ℚ] MonoidAlgebra.single y 1)) : f = g :=
  LinearMap.ext (zmod2_apply₂ f g h)

private lemma zmod2_ext₃' {M : Type*} [AddCommMonoid M] [Module ℚ M]
    {f g : ZMod2GroupAlg ⊗[ℚ] (ZMod2GroupAlg ⊗[ℚ] ZMod2GroupAlg) →ₗ[ℚ] M}
    (h : ∀ x y z,
      f (MonoidAlgebra.single x 1 ⊗ₜ[ℚ] (MonoidAlgebra.single y 1 ⊗ₜ[ℚ]
        MonoidAlgebra.single z 1)) =
      g (MonoidAlgebra.single x 1 ⊗ₜ[ℚ] (MonoidAlgebra.single y 1 ⊗ₜ[ℚ]
        MonoidAlgebra.single z 1))) : f = g := by
  apply _root_.TensorProduct.ext'; intro a w
  refine zmod2_apply_eq (f ∘ₗ (_root_.TensorProduct.mk ℚ _ _).flip w)
    (g ∘ₗ (_root_.TensorProduct.mk ℚ _ _).flip w) (fun x ↦ ?_) a
  exact zmod2_apply₂ (f ∘ₗ _root_.TensorProduct.mk ℚ _ _ (MonoidAlgebra.single x 1))
    (g ∘ₗ _root_.TensorProduct.mk ℚ _ _ (MonoidAlgebra.single x 1)) (h x) w

private lemma zmod2_ext₃ {M : Type*} [AddCommMonoid M] [Module ℚ M]
    {f g : (ZMod2GroupAlg ⊗[ℚ] ZMod2GroupAlg) ⊗[ℚ] ZMod2GroupAlg →ₗ[ℚ] M}
    (h : ∀ x y z,
      f ((MonoidAlgebra.single x 1 ⊗ₜ[ℚ] MonoidAlgebra.single y 1) ⊗ₜ[ℚ]
        MonoidAlgebra.single z 1) =
      g ((MonoidAlgebra.single x 1 ⊗ₜ[ℚ] MonoidAlgebra.single y 1) ⊗ₜ[ℚ]
        MonoidAlgebra.single z 1)) : f = g := by
  apply _root_.TensorProduct.ext'; intro w c
  refine zmod2_apply_eq (f ∘ₗ _root_.TensorProduct.mk ℚ _ _ w)
    (g ∘ₗ _root_.TensorProduct.mk ℚ _ _ w) (fun z ↦ ?_) c
  exact zmod2_apply₂ (f ∘ₗ (_root_.TensorProduct.mk ℚ _ _).flip (MonoidAlgebra.single z 1))
    (g ∘ₗ (_root_.TensorProduct.mk ℚ _ _).flip (MonoidAlgebra.single z 1)) (fun x y ↦ h x y z) w

private lemma zmod2SignTwist_isTwistingMap :
    Algebra.IsTwistingMap ℚ ZMod2GroupAlg ZMod2GroupAlg zmod2SignTwist where
  map_one_tmul a := by
    refine zmod2_apply_eq (zmod2SignTwist ∘ₗ _root_.TensorProduct.mk ℚ _ _ 1)
      ((_root_.TensorProduct.mk ℚ _ _).flip 1) (fun h ↦ ?_) a
    change zmod2SignTwist (MonoidAlgebra.single 1 1 ⊗ₜ[ℚ] MonoidAlgebra.single h 1) =
      MonoidAlgebra.single h 1 ⊗ₜ[ℚ] (1 : ZMod2GroupAlg)
    rw [zmod2SignTwist_single,
      show Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 from rfl,
      zmod2Sign_zero_left, one_mul, one_mul, one_smul, MonoidAlgebra.one_def]
  map_tmul_one b := by
    refine zmod2_apply_eq (zmod2SignTwist ∘ₗ (_root_.TensorProduct.mk ℚ _ _).flip 1)
      (_root_.TensorProduct.mk ℚ _ _ 1) (fun g ↦ ?_) b
    change zmod2SignTwist (MonoidAlgebra.single g 1 ⊗ₜ[ℚ] MonoidAlgebra.single 1 1) =
      (1 : ZMod2GroupAlg) ⊗ₜ[ℚ] MonoidAlgebra.single g 1
    rw [zmod2SignTwist_single,
      show Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 from rfl,
      zmod2Sign_zero_right, one_mul, one_mul, one_smul, MonoidAlgebra.one_def]
  comp_lTensor_mul := by
    refine zmod2_ext₃' fun g h₁ h₂ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
      MonoidAlgebra.single_mul_single, LinearEquiv.coe_coe, _root_.TensorProduct.assoc_symm_tmul,
      LinearMap.rTensor_tmul, _root_.TensorProduct.assoc_tmul, zmod2SignTwist_single,
      _root_.TensorProduct.smul_tmul, _root_.TensorProduct.tmul_smul, map_smul, mul_one, one_mul,
      smul_smul]
    rw [show Multiplicative.toAdd (h₁ * h₂) =
      Multiplicative.toAdd h₁ + Multiplicative.toAdd h₂ from rfl, zmod2Sign_add_right, mul_comm]
  comp_rTensor_mul := by
    refine zmod2_ext₃ fun g₁ g₂ h ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      MonoidAlgebra.single_mul_single, LinearEquiv.coe_coe, _root_.TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, _root_.TensorProduct.assoc_symm_tmul, zmod2SignTwist_single,
      _root_.TensorProduct.smul_tmul, _root_.TensorProduct.tmul_smul, map_smul, mul_one, one_mul,
      smul_smul]
    rw [show Multiplicative.toAdd (g₁ * g₂) =
      Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ from rfl, zmod2Sign_add_left, mul_comm]

private lemma zmod2SignTwist_isEquivariant :
    IsEquivariantTwistingMap ℚ ZMod2GroupAlg ZMod2GroupAlg ZMod2GroupAlg zmod2SignTwist := by
  refine ⟨zmod2SignTwist_isTwistingMap, zmod2_ext₂ fun g h ↦ ?_⟩
  simp only [LinearMap.comp_apply, zmod2SignTwist_single, one_mul, map_smul,
    TauCeti.Comodule.tensorCoact_tmul, TauCeti.Comodule.instSelf_coact,
    MonoidAlgebra.comul_single, rat_comul_one, _root_.TensorProduct.map_tmul,
    MonoidAlgebra.lsingle_apply, LinearMap.id_apply, TauCeti.Comodule.tensorCombine_tmul_tmul,
    MonoidAlgebra.single_mul_single, _root_.TensorProduct.smul_tmul',
    show g * h = h * g from mul_comm g h]

/-- **Positive sharpness witness**: over `ℚ`, the group bialgebra $H = \mathbb{Q}[\mathbb{Z}/2]$
admits a nontrivial equivariant twisting map $R \neq \tau$ on $A = B = H$ such that the
twisted tensor product $A \otimes_R B$ is nontrivial, noncommutative, and contains a non-scalar
coinvariant $\sigma \otimes_R \sigma$. -/
theorem exists_noncomm_equivariantTwistedTensor_coinvariant :
    ∃ (k : Type) (hk : CommRing k), let _ := hk
      ∃ (H : Type) (hH : CommRing H), let _ := hH
        ∃ (hb : Bialgebra k H), let _ := hb
          ∃ (A : Type) (hA : CommRing A), let _ := hA
            ∃ (haA : Algebra k A), let _ := haA
              ∃ (hcA : TauCeti.ComoduleAlgebra k H A), let _ := hcA
                ∃ (B : Type) (hB : CommRing B), let _ := hB
                  ∃ (haB : Algebra k B), let _ := haB
                    ∃ (hcB : TauCeti.ComoduleAlgebra k H B), let _ := hcB
                      ∃ (R : B ⊗[k] A →ₗ[k] A ⊗[k] B)
                        (hEq : IsEquivariantTwistingMap k H A B R),
                        R ≠ (_root_.TensorProduct.comm k B A).toLinearMap ∧
                          Nontrivial (Algebra.TwistedTensorProduct hEq.isTwistingMap) ∧
                          (∃ x y : Algebra.TwistedTensorProduct hEq.isTwistingMap,
                            x * y ≠ y * x) ∧
                          (let _ := twistedTensorComoduleAlgebra (k := k) (H := H)
                            hEq.isTwistingMap hEq.coact_comp
                          ∃ z : Algebra.TwistedTensorProduct hEq.isTwistingMap,
                            z ∈ TauCeti.ComoduleAlgebra.coinvariants k H
                              (Algebra.TwistedTensorProduct hEq.isTwistingMap) ∧
                              z ∉ (⊥ : Subalgebra k
                                (Algebra.TwistedTensorProduct hEq.isTwistingMap))) := by
  refine ⟨ℚ, inferInstance, ZMod2GroupAlg, inferInstance, inferInstance,
    ZMod2GroupAlg, inferInstance, inferInstance, inferInstance,
    ZMod2GroupAlg, inferInstance, inferInstance, inferInstance,
    zmod2SignTwist, zmod2SignTwist_isEquivariant, ?_⟩
  let σg : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let σ : ZMod2GroupAlg := MonoidAlgebra.single σg (1 : ℚ)
  let evalCou : ZMod2GroupAlg ⊗[ℚ] ZMod2GroupAlg →ₗ[ℚ] ℚ :=
    Coalgebra.counit (R := ℚ) ∘ₗ LinearMap.mul' ℚ ZMod2GroupAlg
  let iL := Algebra.TwistedTensorProduct.includeLeft zmod2SignTwist_isTwistingMap
  let iR := Algebra.TwistedTensorProduct.includeRight zmod2SignTwist_isTwistingMap
  have hσ_mul : σ * σ = 1 := by
    simp only [σ, MonoidAlgebra.single_mul_single, mul_one]
    rw [show σg * σg = 1 from congrArg Multiplicative.ofAdd (by decide), MonoidAlgebra.one_def]
  have hevTwist : evalCou (zmod2SignTwist (σ ⊗ₜ[ℚ] σ)) = -1 := by
    have hsgn : zmod2Sign (Multiplicative.toAdd σg) (Multiplicative.toAdd σg) = -1 := by
      simp [σg, zmod2Sign]
    change evalCou (zmod2SignTwist (MonoidAlgebra.single σg 1 ⊗ₜ[ℚ]
      MonoidAlgebra.single σg 1)) = -1
    rw [zmod2SignTwist_single, one_mul, one_mul, hsgn, map_smul]
    simp [evalCou, hσ_mul, σ]
  have hR_ne :
      zmod2SignTwist ≠ (_root_.TensorProduct.comm ℚ ZMod2GroupAlg ZMod2GroupAlg).toLinearMap := by
    intro h
    have hev := congrArg evalCou (LinearMap.congr_fun h (σ ⊗ₜ[ℚ] σ))
    simp only [hevTwist, LinearEquiv.coe_coe, _root_.TensorProduct.comm_tmul, evalCou,
      LinearMap.comp_apply, LinearMap.mul'_apply, hσ_mul, Bialgebra.counit_one] at hev
    norm_num at hev
  have hNontriv : Nontrivial (Algebra.TwistedTensorProduct zmod2SignTwist_isTwistingMap) :=
    ⟨⟨1, 0, fun h ↦ by
      have hev := congrArg (fun z : _ ↦ evalCou z.toTensor) h
      simp [evalCou] at hev⟩⟩
  have hNoncomm :
      ∃ x y : Algebra.TwistedTensorProduct zmod2SignTwist_isTwistingMap, x * y ≠ y * x := by
    refine ⟨iL σ, iR σ, fun h ↦ ?_⟩
    have hev := congrArg (fun z : _ ↦ evalCou z.toTensor) h
    have hL : evalCou (iL σ * iR σ).toTensor = 1 := by
      rw [Algebra.TwistedTensorProduct.includeLeft_apply,
        Algebra.TwistedTensorProduct.includeRight_apply,
        ← Algebra.TwistedTensorProduct.tmul_eq_mul, Algebra.TwistedTensorProduct.toTensor_tmul]
      simp [evalCou, hσ_mul]
    have hR' : evalCou (iR σ * iL σ).toTensor = -1 := by
      rw [Algebra.TwistedTensorProduct.includeRight_mul_includeLeft]
      exact hevTwist
    rw [hL, hR'] at hev
    norm_num at hev
  refine ⟨hR_ne, hNontriv, hNoncomm, ?_⟩
  let _ := twistedTensorComoduleAlgebra (k := ℚ) (H := ZMod2GroupAlg)
    zmod2SignTwist_isTwistingMap zmod2SignTwist_isEquivariant.coact_comp
  refine ⟨Algebra.TwistedTensorProduct.tmul zmod2SignTwist_isTwistingMap σ σ, ?_, ?_⟩
  · rw [TauCeti.ComoduleAlgebra.mem_coinvariants]
    change twistedTensorCoact (k := ℚ) (H := ZMod2GroupAlg) zmod2SignTwist_isTwistingMap
      (Algebra.TwistedTensorProduct.tmul zmod2SignTwist_isTwistingMap σ σ) = _
    rw [twistedTensorCoact_tmul]
    simp [σ, TauCeti.Comodule.instSelf_coact, hσ_mul]
    rfl
  · intro hz
    rcases Algebra.mem_bot.mp hz with ⟨q, hq⟩
    have hto := congrArg Algebra.TwistedTensorProduct.toTensor hq
    rw [Algebra.TwistedTensorProduct.toTensor_algebraMap,
      Algebra.TwistedTensorProduct.toTensor_tmul] at hto
    have hq1 : q = 1 := by
      have hev := congrArg evalCou hto
      simpa [evalCou, hσ_mul] using hev
    let ψ : ZMod2GroupAlg →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ (Multiplicative (ZMod 2))
      { toFun := fun g ↦ zmod2Sign (Multiplicative.toAdd g) 1
        map_one' := zmod2Sign_zero_left 1
        map_mul' := fun g₁ g₂ ↦ zmod2Sign_add_left (Multiplicative.toAdd g₁)
          (Multiplicative.toAdd g₂) 1 }
    let evalAlt : ZMod2GroupAlg ⊗[ℚ] ZMod2GroupAlg →ₗ[ℚ] ℚ :=
      (_root_.TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
        _root_.TensorProduct.map (Coalgebra.counit (R := ℚ)) ψ.toLinearMap
    have hψσ : ψ σ = -1 := by simp [ψ, σ, σg, zmod2Sign]
    have hq2 : q = -1 := by
      have hev := congrArg evalAlt hto
      simp only [map_smul, evalAlt, LinearMap.comp_apply, LinearEquiv.coe_coe,
        _root_.TensorProduct.map_tmul, Bialgebra.counit_one, AlgHom.toLinearMap_apply,
        map_one, _root_.TensorProduct.lid_tmul, smul_eq_mul, mul_one, hψσ,
        show Coalgebra.counit (R := ℚ) σ = 1 by simp [σ]] at hev
      norm_num at hev
      exact hev
    rw [hq1] at hq2
    norm_num at hq2

private abbrev S3GroupAlg : Type := MonoidAlgebra ℚ (Equiv.Perm (Fin 3))

/-- **Negative sharpness witness**: over `ℚ`, for the noncommutative group bialgebra
$H = \mathbb{Q}[S_3]$ acting on itself, the tensor flip $\tau$ fails `IsEquivariantTwistingMap`
and its conjugated diagonal coaction on $H \otimes_\tau H$ fails multiplicativity. -/
theorem exists_not_equivariant_flip_twistedTensor :
    ∃ (k : Type) (hk : CommRing k), let _ := hk
      ∃ (H : Type) (hH : Ring H), let _ := hH
        ∃ (hb : Bialgebra k H), let _ := hb
          ∃ (A : Type) (hA : Ring A), let _ := hA
            ∃ (haA : Algebra k A), let _ := haA
              ∃ (hcA : TauCeti.ComoduleAlgebra k H A), let _ := hcA
                ∃ (B : Type) (hB : Ring B), let _ := hB
                  ∃ (haB : Algebra k B), let _ := haB
                    ∃ (hcB : TauCeti.ComoduleAlgebra k H B), let _ := hcB
                      ¬ IsEquivariantTwistingMap k H A B
                          (_root_.TensorProduct.comm k B A).toLinearMap ∧
                        ∃ x y : Algebra.TwistedTensorProduct
                            (Algebra.flip_isTwistingMap k A B),
                          (twistedTensorComodule (k := k) (H := H)
                            (Algebra.flip_isTwistingMap k A B)).coact (x * y) ≠
                            (twistedTensorComodule (k := k) (H := H)
                              (Algebra.flip_isTwistingMap k A B)).coact x *
                              (twistedTensorComodule (k := k) (H := H)
                                (Algebra.flip_isTwistingMap k A B)).coact y := by
  refine ⟨ℚ, inferInstance, S3GroupAlg, inferInstance, inferInstance,
    S3GroupAlg, inferInstance, inferInstance, inferInstance,
    S3GroupAlg, inferInstance, inferInstance, inferInstance, ?_⟩
  let hR := Algebra.flip_isTwistingMap ℚ S3GroupAlg S3GroupAlg
  let s : S3GroupAlg := MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ)
  let t : S3GroupAlg := MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : ℚ)
  let x := Algebra.TwistedTensorProduct.includeRight hR s
  let y := Algebra.TwistedTensorProduct.includeLeft hR t
  have hxy_fail :
      (twistedTensorComodule (k := ℚ) (H := S3GroupAlg) hR).coact (x * y) ≠
        (twistedTensorComodule (k := ℚ) (H := S3GroupAlg) hR).coact x *
          (twistedTensorComodule (k := ℚ) (H := S3GroupAlg) hR).coact y := by
    intro h
    let φ : Algebra.TwistedTensorProduct hR ⊗[ℚ] S3GroupAlg →ₗ[ℚ] S3GroupAlg :=
      (_root_.TensorProduct.lid ℚ S3GroupAlg).toLinearMap ∘ₗ
        _root_.TensorProduct.map (Coalgebra.counit (R := ℚ) ∘ₗ LinearMap.mul' ℚ S3GroupAlg ∘ₗ
          (Algebra.TwistedTensorProduct.toTensorLinearEquiv hR).toLinearMap) LinearMap.id
    have hev := congrArg (fun z ↦ (φ z).coeff (Equiv.swap 1 2 * Equiv.swap 0 1)) h
    have hxy : x * y = Algebra.TwistedTensorProduct.tmul hR t s := by
      ext; rw [Algebra.TwistedTensorProduct.includeRight_mul_includeLeft]; rfl
    have hx : (twistedTensorComodule (k := ℚ) (H := S3GroupAlg) hR).coact x = x ⊗ₜ[ℚ] s := by
      rw [twistedTensorComodule_coact_apply, twistedTensor_includeRight_coact]
      simp [x, s, TauCeti.Comodule.instSelf_coact]
    have hy : (twistedTensorComodule (k := ℚ) (H := S3GroupAlg) hR).coact y = y ⊗ₜ[ℚ] t := by
      rw [twistedTensorComodule_coact_apply, twistedTensor_includeLeft_coact]
      simp [y, t, TauCeti.Comodule.instSelf_coact]
    have hLHS : (φ ((twistedTensorComodule (k := ℚ) (H := S3GroupAlg) hR).coact (x * y))).coeff
        (Equiv.swap 1 2 * Equiv.swap 0 1) = 1 := by
      rw [hxy, twistedTensorComodule_coact_apply, twistedTensorCoact_tmul]
      simp [t, s, TauCeti.Comodule.instSelf_coact, φ,
        Algebra.TwistedTensorProduct.toTensorLinearEquiv_apply, LinearMap.mul'_apply]
    have hRHS : (φ ((twistedTensorComodule (k := ℚ) (H := S3GroupAlg) hR).coact x *
        (twistedTensorComodule (k := ℚ) (H := S3GroupAlg) hR).coact y)).coeff
        (Equiv.swap 1 2 * Equiv.swap 0 1) = 0 := by
      rw [hx, hy, Algebra.TensorProduct.tmul_mul_tmul, hxy]
      have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
          Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
      simp [φ, s, t, hne]
    rw [hLHS, hRHS] at hev
    norm_num at hev
  exact ⟨fun hEq ↦ hxy_fail
    ((comoduleAlgebra_twistedTensor_coactCompat (k := ℚ) (H := S3GroupAlg) hR).mpr
      hEq.coact_comp x y), ⟨x, y, hxy_fail⟩⟩

end Witnesses

end Algebra.HopfIdealComodTwistInterop
