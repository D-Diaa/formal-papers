module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.SymmetricAlgebra
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial

import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.HopfAlgebra.SymmetricAlgebra.Basic

/-!
# Molnar Smash Coproducts of Comodule Coalgebras, Bialgebras, and Hopf Algebras

This module develops right comodule coalgebras (`Bialgebra.ComoduleCoalgebra`), right comodule
bialgebras (`Bialgebra.ComoduleBialgebra`), and Molnar's semidirect (smash) coproduct
$H \ltimes C$ (`Bialgebra.SmashCoproduct R H C`) over a commutative semiring $R$.

Given an $R$-bialgebra $H$ and a right $H$-comodule coalgebra $C$, the smash coproduct
$H \ltimes C$ carries a coassociative, counital $R$-coalgebra structure with comultiplication
$\Delta_{\ltimes}(h \ltimes c) =
  \sum (h_{(1)} \ltimes c_{(1)(0)}) \otimes (h_{(2)} c_{(1)(1)} \ltimes c_{(2)})$
and counit $\varepsilon_{\ltimes}(h \ltimes c) = \varepsilon_H(h)\,\varepsilon_C(c)$.
When $H$ is commutative and $B$ is a (possibly noncommutative) right $H$-comodule bialgebra, the
tensor-product multiplication makes $H \ltimes B$ an $R$-bialgebra with split bialgebra projection
onto $H$ and bialgebra projection onto $B$. When both $H$ (commutative) and $B$ are $R$-Hopf
algebras, $H \ltimes B$ is an $R$-Hopf algebra with antipode
$S_{\ltimes}(h \ltimes b) = \sum S_H(h\, b_{(1)}) \ltimes S_B(b_{(0)})$.
For any commutative $R$-algebra $A$, the character convolution monoid
`WithConv (SmashCoproduct R H B →ₐ[R] A)` splits as the semidirect product of
`WithConv (H →ₐ[R] A)` and `WithConv (B →ₐ[R] A)` twisted by the coaction.

## Main declarations

- `Bialgebra.ComoduleCoalgebra`, `Bialgebra.ComoduleBialgebra`: right $H$-comodule coalgebras and
  right $H$-comodule bialgebras over `TauCeti.Comodule` and `TauCeti.ComoduleAlgebra`.
- `Bialgebra.SmashCoproduct`, `Bialgebra.SmashCoproduct.smash`,
  `Bialgebra.SmashCoproduct.toTensorLinearEquiv`, `Bialgebra.SmashCoproduct.toTensorAlgEquiv`:
  Molnar smash coproduct carrier and tensor identifications.
- `Bialgebra.SmashCoproduct.instCoalgebra`, `Bialgebra.SmashCoproduct.projLeftCoalgHom`,
  `Bialgebra.SmashCoproduct.projRightCoalgHom`, `Bialgebra.SmashCoproduct.includeLeftCoalgHom`:
  Molnar smash coalgebra structure and canonical coalgebra morphisms.
- `Bialgebra.SmashCoproduct.instBialgebra`, `Bialgebra.SmashCoproduct.includeLeftBialgHom`,
  `Bialgebra.SmashCoproduct.includeRightAlgHom`, `Bialgebra.SmashCoproduct.projLeftBialgHom`,
  `Bialgebra.SmashCoproduct.projRightBialgHom`: Molnar bialgebra structure and splitting.
- `Bialgebra.SmashCoproduct.instHopfAlgebra`, `Bialgebra.SmashCoproduct.antipode_smash`:
  Molnar Hopf algebra structure and explicit antipode formula.
- `Bialgebra.SmashCoproduct.algHomEquiv`, `Bialgebra.SmashCoproduct.coactTwist`,
  `Bialgebra.SmashCoproduct.convMul_smash`: semidirect product character convolution law.
- `Bialgebra.ComoduleBialgebra.symmetricAlgebra`, `Bialgebra.ComoduleCoalgebra.exists_nontrivial`,
  `Bialgebra.ComoduleCoalgebra.exists_not_comoduleCoalgebra`: symmetric-algebra comodule bialgebras
  and `[Nontrivial]` positive and negative witnesses.
-/

@[expose] public section

open scoped Coalgebra TensorProduct

namespace Bialgebra

universe u v w

/-! ## Right comodule coalgebras and comodule bialgebras -/

/-- A right **$H$-comodule coalgebra** over a commutative semiring $R$: an $R$-coalgebra $C$
equipped with a right $H$-comodule structure whose comultiplication $\Delta_C$ and counit
$\varepsilon_C$ are morphisms of right $H$-comodules. -/
class ComoduleCoalgebra (R : Type u) (H : Type v) (C : Type w) [CommSemiring R] [Semiring H]
    [Bialgebra R H] [AddCommMonoid C] [Module R C] [Coalgebra R C] [TauCeti.Comodule R H C] :
    Prop where
  /-- Comultiplication intertwines the coaction with the diagonal tensor coaction. -/
  comul_coact :
    TauCeti.Comodule.tensorCoact (R := R) (C := H) (M := C) (N := C) ∘ₗ
        Coalgebra.comul (R := R) (A := C) =
      (Coalgebra.comul (R := R) (A := C)).rTensor H ∘ₗ
        TauCeti.Comodule.coact (R := R) (C := H) (M := C)
  /-- Counit intertwines the coaction with the trivial coaction on $R$. -/
  counit_coact :
    (Coalgebra.counit (R := R) (A := C)).rTensor H ∘ₗ
        TauCeti.Comodule.coact (R := R) (C := H) (M := C) =
      (_root_.TensorProduct.mk R R H).flip (1 : H) ∘ₗ Coalgebra.counit (R := R) (A := C)

namespace ComoduleCoalgebra

section Basic
variable {R : Type u} {H : Type v} {C : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [TauCeti.Comodule R H C]
variable (R H C) in
/-- Characterization of `Bialgebra.ComoduleCoalgebra` by its two comodule-homomorphism axioms. -/
theorem iff :
    ComoduleCoalgebra R H C ↔
      TauCeti.Comodule.tensorCoact (R := R) (C := H) (M := C) (N := C) ∘ₗ
          Coalgebra.comul (R := R) (A := C) =
        (Coalgebra.comul (R := R) (A := C)).rTensor H ∘ₗ
          TauCeti.Comodule.coact (R := R) (C := H) (M := C) ∧
      (Coalgebra.counit (R := R) (A := C)).rTensor H ∘ₗ
          TauCeti.Comodule.coact (R := R) (C := H) (M := C) =
        (_root_.TensorProduct.mk R R H).flip (1 : H) ∘ₗ Coalgebra.counit (R := R) (A := C) :=
  ⟨fun h ↦ ⟨h.comul_coact, h.counit_coact⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
variable [ComoduleCoalgebra R H C]
@[simp] theorem comul_coact_apply (c : C) :
    TauCeti.Comodule.tensorCoact (R := R) (C := H) (M := C) (N := C)
        (Coalgebra.comul (R := R) c) =
      (Coalgebra.comul (R := R) (A := C)).rTensor H (TauCeti.Comodule.coact (R := R) (C := H) c) :=
  LinearMap.congr_fun (comul_coact (R := R) (H := H) (C := C)) c
@[simp] theorem counit_coact_apply (c : C) :
    (Coalgebra.counit (R := R) (A := C)).rTensor H (TauCeti.Comodule.coact (R := R) (C := H) c) =
      Coalgebra.counit (R := R) c ⊗ₜ[R] (1 : H) :=
  LinearMap.congr_fun (counit_coact (R := R) (H := H) (C := C)) c

/-- Contracted counit-coaction identity in $H$:
$\sum \varepsilon_C(c_{(0)}) \cdot c_{(1)} = \varepsilon_C(c) \cdot 1_H$. -/
theorem lid_counit_coact (c : C) :
    _root_.TensorProduct.lid R H
        ((Coalgebra.counit (R := R) (A := C)).rTensor H
          (TauCeti.Comodule.coact (R := R) (C := H) c)) =
      Coalgebra.counit (R := R) c • (1 : H) := by
  rw [counit_coact_apply, _root_.TensorProduct.lid_tmul]
end Basic

/-- Every $R$-coalgebra is a right $H$-comodule coalgebra under the trivial coaction
$c \mapsto c \otimes 1_H$. -/
theorem ofTrivial (R : Type u) (H : Type v) (C : Type w) [CommSemiring R] [Semiring H]
    [Bialgebra R H] [AddCommMonoid C] [Module R C] [Coalgebra R C] :
    let : TauCeti.Comodule R H C := TauCeti.Comodule.trivial (R := R) (C := H) (M := C)
    ComoduleCoalgebra R H C := by
  let : TauCeti.Comodule R H C := TauCeti.Comodule.trivial (R := R) (C := H) (M := C)
  refine ⟨LinearMap.ext fun c ↦ ?_, LinearMap.ext fun c ↦ ?_⟩
  · simp only [LinearMap.comp_apply, TauCeti.Comodule.trivial_coact_apply, LinearMap.rTensor_tmul]
    induction Coalgebra.comul (R := R) c using _root_.TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ hx hy => simp only [map_add, _root_.TensorProduct.add_tmul, hx, hy]
  · simp
end ComoduleCoalgebra

/-- A right **$H$-comodule bialgebra** over a commutative semiring $R$: an $R$-bialgebra $B$
equipped with a right $H$-comodule structure making $B$ simultaneously a right $H$-comodule algebra
and a right $H$-comodule coalgebra. -/
class ComoduleBialgebra (R : Type u) (H : Type v) (B : Type w) [CommSemiring R] [Semiring H]
    [Bialgebra R H] [Semiring B] [Bialgebra R B] extends
    TauCeti.ComoduleAlgebra R H B, ComoduleCoalgebra R H B

private theorem rTensor_toLinearMap_eq_algMap {R A B C : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
    (f : A →ₐ[R] B) (u : A ⊗[R] C) :
    f.toLinearMap.rTensor C u = Algebra.TensorProduct.map f (AlgHom.id R C) u := by
  induction u using _root_.TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hx hy => simp only [map_add, hx, hy]

namespace ComoduleBialgebra

/-- The trivial right $H$-comodule bialgebra structure on any $R$-bialgebra $B$, with coaction
$b \mapsto b \otimes 1_H$. Not registered as a global instance so nontrivial coactions are never
shadowed. -/
@[implicit_reducible]
def trivial (R : Type u) (H : Type v) (B : Type w) [CommSemiring R] [Semiring H] [Bialgebra R H]
    [Semiring B] [Bialgebra R B] : ComoduleBialgebra R H B where
  toComodule := TauCeti.Comodule.trivial (R := R) (C := H) (M := B)
  coact_one := rfl
  coact_mul _ _ := by simp [Algebra.TensorProduct.tmul_mul_tmul]
  comul_coact := (ComoduleCoalgebra.ofTrivial R H B).comul_coact
  counit_coact := (ComoduleCoalgebra.ofTrivial R H B).counit_coact
@[simp] theorem trivial_coact_apply {R : Type u} {H : Type v} {B : Type w} [CommSemiring R]
    [Semiring H] [Bialgebra R H] [Semiring B] [Bialgebra R B] (b : B) :
    let : ComoduleBialgebra R H B := trivial R H B
    TauCeti.Comodule.coact (R := R) (C := H) (M := B) b = b ⊗ₜ[R] (1 : H) := rfl

section SymmetricAlgebra
variable (R : Type u) (H : Type v) (M : Type w) [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [AddCommMonoid M] [Module R M] [TauCeti.Comodule R H M]

private noncomputable def tensorCombineAlgHom {A B : Type*} [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] : (A ⊗[R] H) ⊗[R] (B ⊗[R] H) →ₐ[R] (A ⊗[R] B) ⊗[R] H :=
  (Algebra.TensorProduct.map (AlgHom.id R (A ⊗[R] B)) (Algebra.TensorProduct.lmul' R (S := H))).comp
    (Algebra.TensorProduct.tensorTensorTensorComm R R R R A H B H).toAlgHom

/-- For a commutative $R$-bialgebra $H$ and any right $H$-comodule $M$, the symmetric algebra
$\mathrm{Sym}_R(M)$ is a right $H$-comodule bialgebra under its multiplicative coaction
`TauCeti.Comodule.symmetricAlgebraCoact`. Not registered as a global instance. -/
@[implicit_reducible]
noncomputable def symmetricAlgebra : ComoduleBialgebra R H (SymmetricAlgebra R M) where
  toComoduleAlgebra := TauCeti.ComoduleAlgebra.symmetricAlgebra R H M
  comul_coact := by
    let : TauCeti.ComoduleAlgebra R H (SymmetricAlgebra R M) :=
      TauCeti.ComoduleAlgebra.symmetricAlgebra R H M
    have halg :
        (tensorCombineAlgHom R H).comp
            ((Algebra.TensorProduct.map (TauCeti.Comodule.symmetricAlgebraCoact R H M)
                (TauCeti.Comodule.symmetricAlgebraCoact R H M)).comp
              (Bialgebra.comulAlgHom R (SymmetricAlgebra R M))) =
          (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (SymmetricAlgebra R M))
              (AlgHom.id R H)).comp (TauCeti.Comodule.symmetricAlgebraCoact R H M) := by
      ext m
      change tensorCombineAlgHom R H (Algebra.TensorProduct.map
          (TauCeti.Comodule.symmetricAlgebraCoact R H M)
          (TauCeti.Comodule.symmetricAlgebraCoact R H M)
          (Bialgebra.comulAlgHom R (SymmetricAlgebra R M) (SymmetricAlgebra.ι R M m))) =
        Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (SymmetricAlgebra R M)) (AlgHom.id R H)
          (TauCeti.Comodule.symmetricAlgebraCoact R H M (SymmetricAlgebra.ι R M m))
      simp only [Bialgebra.comulAlgHom_apply, SymmetricAlgebra.comul_ι, map_add,
        Algebra.TensorProduct.map_tmul, map_one, TauCeti.Comodule.symmetricAlgebraCoact_ι]
      induction TauCeti.Comodule.coact (R := R) (C := H) m using
          _root_.TensorProduct.inductionOn with
      | tmul _ _ =>
        simp [tensorCombineAlgHom, Algebra.TensorProduct.one_def, SymmetricAlgebra.comul_ι,
          _root_.TensorProduct.add_tmul]
      | add _ _ hx hy =>
        simp only [map_add, _root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul]
        rw [add_add_add_comm, hx, hy]
    have hL : ∀ u : SymmetricAlgebra R M ⊗[R] SymmetricAlgebra R M,
        TauCeti.Comodule.tensorCoact (R := R) (C := H) u =
          tensorCombineAlgHom R H (Algebra.TensorProduct.map
            (TauCeti.Comodule.symmetricAlgebraCoact R H M)
            (TauCeti.Comodule.symmetricAlgebraCoact R H M) u) := fun u ↦ by
      induction u using _root_.TensorProduct.inductionOn with
      | add _ _ hx hy => simp only [map_add, hx, hy]
      | tmul a b =>
        simp only [TauCeti.Comodule.tensorCoact_tmul, Algebra.TensorProduct.map_tmul,
          TauCeti.ComoduleAlgebra.symmetricAlgebra_coact, AlgHom.toLinearMap_apply]
        induction TauCeti.Comodule.symmetricAlgebraCoact R H M a using
            _root_.TensorProduct.inductionOn with
        | add _ _ hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
        | tmul _ _ =>
          induction TauCeti.Comodule.symmetricAlgebraCoact R H M b using
              _root_.TensorProduct.inductionOn with
          | add _ _ hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
          | tmul _ _ => simp [tensorCombineAlgHom]
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hL,
      show (Coalgebra.comul (R := R) (A := SymmetricAlgebra R M)).rTensor H _ = _ from
        rTensor_toLinearMap_eq_algMap (Bialgebra.comulAlgHom R (SymmetricAlgebra R M)) _,
      TauCeti.ComoduleAlgebra.symmetricAlgebra_coact]
    exact AlgHom.congr_fun halg x
  counit_coact := by
    let : TauCeti.ComoduleAlgebra R H (SymmetricAlgebra R M) :=
      TauCeti.ComoduleAlgebra.symmetricAlgebra R H M
    have halg :
        (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R (SymmetricAlgebra R M))
            (AlgHom.id R H)).comp (TauCeti.Comodule.symmetricAlgebraCoact R H M) =
          (Algebra.TensorProduct.includeLeft : R →ₐ[R] R ⊗[R] H).comp
            (Bialgebra.counitAlgHom R (SymmetricAlgebra R M)) := by
      ext m
      change Algebra.TensorProduct.map (Bialgebra.counitAlgHom R (SymmetricAlgebra R M))
          (AlgHom.id R H)
          (TauCeti.Comodule.symmetricAlgebraCoact R H M (SymmetricAlgebra.ι R M m)) =
        (Algebra.TensorProduct.includeLeft : R →ₐ[R] R ⊗[R] H)
          (Bialgebra.counitAlgHom R (SymmetricAlgebra R M) (SymmetricAlgebra.ι R M m))
      simp only [TauCeti.Comodule.symmetricAlgebraCoact_ι, Bialgebra.counitAlgHom_apply,
        SymmetricAlgebra.counit_ι, map_zero]
      induction TauCeti.Comodule.coact (R := R) (C := H) m using
          _root_.TensorProduct.inductionOn with
      | tmul _ _ =>
        simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul,
          Bialgebra.counitAlgHom_apply, SymmetricAlgebra.counit_ι, _root_.TensorProduct.zero_tmul]
      | add _ _ hx hy => simp only [map_add, hx, hy, add_zero]
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      show (Coalgebra.counit (R := R) (A := SymmetricAlgebra R M)).rTensor H _ = _ from
        rTensor_toLinearMap_eq_algMap (Bialgebra.counitAlgHom R (SymmetricAlgebra R M)) _,
      TauCeti.ComoduleAlgebra.symmetricAlgebra_coact]
    exact AlgHom.congr_fun halg x

theorem symmetricAlgebra_coact (x : SymmetricAlgebra R M) :
    let : ComoduleBialgebra R H (SymmetricAlgebra R M) := symmetricAlgebra R H M
    TauCeti.Comodule.coact (R := R) (C := H) (M := SymmetricAlgebra R M) x =
      TauCeti.Comodule.symmetricAlgebraCoact R H M x :=
  LinearMap.congr_fun (TauCeti.ComoduleAlgebra.symmetricAlgebra_coact (R := R) (H := H) (M := M)) x
end SymmetricAlgebra
end ComoduleBialgebra

/-! ## Molnar smash coproduct carrier -/

/-- The **Molnar smash coproduct** $H \ltimes C$ of an $R$-module $H$ and an $R$-module $C$,
realized on the underlying tensor product $H \otimes_R C$. -/
def SmashCoproduct (R H C : Type*) [CommSemiring R] [AddCommMonoid H] [Module R H]
    [AddCommMonoid C] [Module R C] : Type _ := H ⊗[R] C

namespace SmashCoproduct

section Module
variable {R H C : Type*} [CommSemiring R] [AddCommMonoid H] [Module R H]
  [AddCommMonoid C] [Module R C]

/-- Additive commutative monoid structure on `Bialgebra.SmashCoproduct R H C`. -/
instance instAddCommMonoid : AddCommMonoid (SmashCoproduct R H C) :=
  inferInstanceAs (AddCommMonoid (H ⊗[R] C))

/-- Left scalar module structure on `Bialgebra.SmashCoproduct R H C` inherited from $H$. -/
instance instModule {S : Type*} [Semiring S] [Module S H] [SMulCommClass R S H] :
    Module S (SmashCoproduct R H C) := inferInstanceAs (Module S (H ⊗[R] C))

/-- Scalar-tower compatibility on `Bialgebra.SmashCoproduct R H C`. -/
instance instIsScalarTower {S T : Type*} [Semiring S] [Semiring T] [Module S T]
    [Module S H] [Module T H] [SMulCommClass R S H] [SMulCommClass R T H] [IsScalarTower S T H] :
    IsScalarTower S T (SmashCoproduct R H C) := inferInstanceAs (IsScalarTower S T (H ⊗[R] C))
variable (R H C) in
/-- Canonical $R$-linear equivalence `SmashCoproduct R H C ≃ₗ[R] H ⊗[R] C`. -/
def toTensorLinearEquiv : SmashCoproduct R H C ≃ₗ[R] H ⊗[R] C := LinearEquiv.refl R (H ⊗[R] C)
theorem toTensorLinearEquiv_def :
    toTensorLinearEquiv R H C = LinearEquiv.refl R (H ⊗[R] C) := rfl
variable (R) in
/-- Pure smash tensor $h \ltimes c \in H \ltimes C$ corresponding to $h \otimes_R c$. -/
def smash (h : H) (c : C) : SmashCoproduct R H C := (toTensorLinearEquiv R H C).symm (h ⊗ₜ[R] c)
theorem smash_def (h : H) (c : C) :
    smash R h c = (toTensorLinearEquiv R H C).symm (h ⊗ₜ[R] c) := rfl
@[simp, grind =] theorem toTensorLinearEquiv_smash (h : H) (c : C) :
    toTensorLinearEquiv R H C (smash R h c) = h ⊗ₜ[R] c := rfl
@[simp, grind =] theorem toTensorLinearEquiv_symm_tmul (h : H) (c : C) :
    (toTensorLinearEquiv R H C).symm (h ⊗ₜ[R] c) = smash R h c := rfl
/-- Pure-tensor and additive induction principle on `SmashCoproduct R H C`. -/
@[elab_as_elim]
theorem inductionOn {motive : SmashCoproduct R H C → Prop} (z : SmashCoproduct R H C)
    (hsmash : ∀ (h : H) (c : C), motive (smash R h c))
    (hadd : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  (toTensorLinearEquiv R H C).symm_apply_apply z ▸
    _root_.TensorProduct.inductionOn (toTensorLinearEquiv R H C z) hsmash fun _ _ hx hy ↦
      (map_add (toTensorLinearEquiv R H C).symm _ _).symm ▸ hadd _ _ hx hy

/-- Two $R$-linear maps out of `SmashCoproduct R H C` agree iff they agree on `smash R h c`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : SmashCoproduct R H C →ₗ[R] M}
    (h : ∀ (x : H) (c : C), f (smash R x c) = g (smash R x c)) : f = g :=
  LinearMap.ext fun z ↦ inductionOn z h fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy]
@[simp, grind =] theorem smash_add (h : H) (c₁ c₂ : C) :
    smash R h (c₁ + c₂) = smash R h c₁ + smash R h c₂ := _root_.TensorProduct.tmul_add h c₁ c₂
@[simp, grind =] theorem add_smash (h₁ h₂ : H) (c : C) :
    smash R (h₁ + h₂) c = smash R h₁ c + smash R h₂ c := _root_.TensorProduct.add_tmul h₁ h₂ c
@[simp, grind =] theorem zero_smash (c : C) : smash R (0 : H) c = 0 := by simp [smash_def]
@[simp, grind =] theorem smash_zero (h : H) : smash R h (0 : C) = 0 := by simp [smash_def]
@[simp, grind =] theorem smul_smash (r : R) (h : H) (c : C) :
    r • smash R h c = smash R (r • h) c := _root_.TensorProduct.smul_tmul' r h c
@[simp, grind =] theorem smash_smul (h : H) (r : R) (c : C) :
    smash R h (r • c) = smash R (r • h) c := _root_.TensorProduct.tmul_smul r h c
theorem sum_smash {ι : Type*} (s : Finset ι) (f : ι → H) (c : C) :
    smash R (∑ i ∈ s, f i) c = ∑ i ∈ s, smash R (f i) c := _root_.TensorProduct.sum_tmul s f c
theorem smash_sum {ι : Type*} (h : H) (s : Finset ι) (f : ι → C) :
    smash R h (∑ i ∈ s, f i) = ∑ i ∈ s, smash R h (f i) := _root_.TensorProduct.tmul_sum h s f
end Module
section AddCommGroup
variable {R H C : Type*} [CommSemiring R] [AddCommGroup H] [Module R H]
  [AddCommGroup C] [Module R C]

/-- Additive commutative group structure on `Bialgebra.SmashCoproduct R H C`. -/
instance instAddCommGroup : AddCommGroup (SmashCoproduct R H C) :=
  inferInstanceAs (AddCommGroup (H ⊗[R] C))
@[simp, grind =] theorem neg_smash (h : H) (c : C) : -smash R h c = smash R (-h) c :=
  (_root_.TensorProduct.neg_tmul h c).symm
@[simp, grind =] theorem smash_neg (h : H) (c : C) : smash R h (-c) = smash R (-h) c :=
  (_root_.TensorProduct.tmul_neg h c).trans (_root_.TensorProduct.neg_tmul h c).symm
end AddCommGroup

/-! ## Coalgebra structure on `SmashCoproduct R H C` -/

section ComulAux
variable {R H C : Type*} [CommSemiring R] [Semiring H] [Algebra R H]
  [AddCommMonoid C] [Module R C]

private theorem ext_comulDomain {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : (H ⊗[R] H) ⊗[R] ((C ⊗[R] H) ⊗[R] C) →ₗ[R] M}
    (h : ∀ h₁ h₂ c₀ g' c₂,
      f ((h₁ ⊗ₜ[R] h₂) ⊗ₜ[R] ((c₀ ⊗ₜ[R] g') ⊗ₜ[R] c₂)) =
        g ((h₁ ⊗ₜ[R] h₂) ⊗ₜ[R] ((c₀ ⊗ₜ[R] g') ⊗ₜ[R] c₂))) : f = g := by
  refine _root_.TensorProduct.ext' fun hh cc ↦ ?_
  induction hh using _root_.TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
  | tmul h₁ h₂ =>
    induction cc using _root_.TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
    | tmul z c₂ =>
      induction z using _root_.TensorProduct.inductionOn with
      | add _ _ hx hy =>
        simp only [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add, map_add, hx, hy]
      | tmul c₀ g' => exact h h₁ h₂ c₀ g' c₂

/-- Basis-free contraction map sending $(h_1 \otimes h_2) \otimes ((c_0 \otimes g) \otimes c_2)$
to $(h_1 \ltimes c_0) \otimes ((h_2 g) \ltimes c_2)$. -/
noncomputable def smashComulAux :
    (H ⊗[R] H) ⊗[R] ((C ⊗[R] H) ⊗[R] C) →ₗ[R] SmashCoproduct R H C ⊗[R] SmashCoproduct R H C :=
  _root_.TensorProduct.map (toTensorLinearEquiv R H C).symm.toLinearMap
      (toTensorLinearEquiv R H C).symm.toLinearMap ∘ₗ
    _root_.TensorProduct.map LinearMap.id
      (((LinearMap.mul' R H ∘ₗ (_root_.TensorProduct.comm R H H).toLinearMap).rTensor C) ∘ₗ
        (_root_.TensorProduct.assoc R H H C).symm.toLinearMap) ∘ₗ
    (_root_.TensorProduct.assoc R (H ⊗[R] C) H (H ⊗[R] C)).toLinearMap ∘ₗ
    _root_.TensorProduct.map (_root_.TensorProduct.assoc R H C H).symm.toLinearMap LinearMap.id ∘ₗ
    (_root_.TensorProduct.tensorTensorTensorComm R H H (C ⊗[R] H) C).toLinearMap
@[simp, grind =] theorem smashComulAux_tmul (h₁ h₂ : H) (c₀ : C) (g : H) (c₂ : C) :
    smashComulAux (R := R) (H := H) (C := C) ((h₁ ⊗ₜ[R] h₂) ⊗ₜ[R] ((c₀ ⊗ₜ[R] g) ⊗ₜ[R] c₂)) =
      smash R h₁ c₀ ⊗ₜ[R] smash R (h₂ * g) c₂ := by simp [smashComulAux]

private noncomputable def coassocContract :
    (H ⊗[R] (H ⊗[R] H)) ⊗[R] ((C ⊗[R] (H ⊗[R] H)) ⊗[R] ((C ⊗[R] H) ⊗[R] C)) →ₗ[R]
      SmashCoproduct R H C ⊗[R] (SmashCoproduct R H C ⊗[R] SmashCoproduct R H C) :=
  _root_.TensorProduct.map (toTensorLinearEquiv R H C).symm.toLinearMap
      (smashComulAux (R := R) (H := H) (C := C) ∘ₗ
        (LinearMap.mul' R (H ⊗[R] H) ∘ₗ
          (_root_.TensorProduct.comm R (H ⊗[R] H) (H ⊗[R] H)).toLinearMap).rTensor
            ((C ⊗[R] H) ⊗[R] C) ∘ₗ
        (_root_.TensorProduct.assoc R (H ⊗[R] H) (H ⊗[R] H)
          ((C ⊗[R] H) ⊗[R] C)).symm.toLinearMap) ∘ₗ
    (_root_.TensorProduct.assoc R (H ⊗[R] C) (H ⊗[R] H)
      ((H ⊗[R] H) ⊗[R] ((C ⊗[R] H) ⊗[R] C))).toLinearMap ∘ₗ
    _root_.TensorProduct.map (_root_.TensorProduct.assoc R H C (H ⊗[R] H)).symm.toLinearMap
      LinearMap.id ∘ₗ
    (_root_.TensorProduct.tensorTensorTensorComm R H (H ⊗[R] H) (C ⊗[R] (H ⊗[R] H))
      ((C ⊗[R] H) ⊗[R] C)).toLinearMap

private theorem coassocContract_tmul (h₁ h₂ h₃ g₁ g₂ k : H) (c₁₀ c₂₀ c₃ : C) :
    coassocContract (R := R) (H := H) (C := C)
        ((h₁ ⊗ₜ[R] (h₂ ⊗ₜ[R] h₃)) ⊗ₜ[R]
          ((c₁₀ ⊗ₜ[R] (g₁ ⊗ₜ[R] g₂)) ⊗ₜ[R] ((c₂₀ ⊗ₜ[R] k) ⊗ₜ[R] c₃))) =
      smash R h₁ c₁₀ ⊗ₜ[R] (smash R (h₂ * g₁) c₂₀ ⊗ₜ[R] smash R (h₃ * g₂ * k) c₃) := by
  simp [coassocContract, Algebra.TensorProduct.tmul_mul_tmul]
end ComulAux
section CounitDef
variable {R H C : Type*} [CommSemiring R] [AddCommMonoid H] [Module R H] [CoalgebraStruct R H]
  [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]

/-- Molnar smash counit $\varepsilon_{\ltimes}(h \ltimes c) = \varepsilon_H(h)\varepsilon_C(c)$. -/
noncomputable def counitLinearMap : SmashCoproduct R H C →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ
    _root_.TensorProduct.map (Coalgebra.counit (R := R) (A := H))
      (Coalgebra.counit (R := R) (A := C)) ∘ₗ
    (toTensorLinearEquiv R H C).toLinearMap
theorem counitLinearMap_def :
    (counitLinearMap : SmashCoproduct R H C →ₗ[R] R) =
      LinearMap.mul' R R ∘ₗ
        _root_.TensorProduct.map (Coalgebra.counit (R := R) (A := H))
          (Coalgebra.counit (R := R) (A := C)) ∘ₗ
        (toTensorLinearEquiv R H C).toLinearMap := rfl
end CounitDef
section CoalgebraDef
variable {R H C : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [TauCeti.Comodule R H C]

/-- Molnar smash comultiplication
$\Delta_{\ltimes}(h \ltimes c) =
  \sum (h_{(1)} \ltimes c_{(1)(0)}) \otimes (h_{(2)} c_{(1)(1)} \ltimes c_{(2)})$. -/
noncomputable def comulLinearMap :
    SmashCoproduct R H C →ₗ[R] SmashCoproduct R H C ⊗[R] SmashCoproduct R H C :=
  smashComulAux (R := R) (H := H) (C := C) ∘ₗ
    _root_.TensorProduct.map (Coalgebra.comul (R := R) (A := H))
      ((TauCeti.Comodule.coact (R := R) (C := H) (M := C)).rTensor C ∘ₗ
        Coalgebra.comul (R := R) (A := C)) ∘ₗ
    (toTensorLinearEquiv R H C).toLinearMap
theorem comulLinearMap_def :
    (comulLinearMap : SmashCoproduct R H C →ₗ[R] SmashCoproduct R H C ⊗[R] SmashCoproduct R H C) =
      smashComulAux (R := R) (H := H) (C := C) ∘ₗ
        _root_.TensorProduct.map (Coalgebra.comul (R := R) (A := H))
          ((TauCeti.Comodule.coact (R := R) (C := H) (M := C)).rTensor C ∘ₗ
            Coalgebra.comul (R := R) (A := C)) ∘ₗ
        (toTensorLinearEquiv R H C).toLinearMap := rfl
/-- Coalgebra data structure on `Bialgebra.SmashCoproduct R H C`. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (SmashCoproduct R H C) where
  comul := comulLinearMap
  counit := counitLinearMap
@[simp, grind =] theorem counit_smash (h : H) (c : C) :
    Coalgebra.counit (R := R) (smash R h c) =
      Coalgebra.counit (R := R) h * Coalgebra.counit (R := R) c := rfl
/-- Evaluation of the smash comultiplication on a pure smash tensor `smash R h c`. -/
theorem comul_smash (h : H) (c : C) :
    Coalgebra.comul (R := R) (smash R h c) =
      smashComulAux (R := R) (H := H) (C := C)
        (Coalgebra.comul (R := R) h ⊗ₜ[R]
          ((TauCeti.Comodule.coact (R := R) (C := H) (M := C)).rTensor C
            (Coalgebra.comul (R := R) c))) := rfl
/-- Sweedler-sum evaluation of `comul (smash R h c)` when `coact (rc.left j)` equals a pure
tensor `c₀ j ⊗ₜ g j`. -/
theorem comul_smash_eq_sum {ι κ : Type*} {h : H} {c : C}
    (rh : Coalgebra.Repr R h ι) (rc : Coalgebra.Repr R c κ) (c₀ : κ → C) (g : κ → H)
    (hco : ∀ j ∈ rc.index,
      TauCeti.Comodule.coact (R := R) (C := H) (rc.left j) = c₀ j ⊗ₜ[R] g j) :
    Coalgebra.comul (R := R) (smash R h c) =
      ∑ i ∈ rh.index, ∑ j ∈ rc.index,
        smash R (rh.left i) (c₀ j) ⊗ₜ[R] smash R (rh.right i * g j) (rc.right j) := by
  rw [comul_smash, ← rh.eq, ← rc.eq, map_sum, _root_.TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.TensorProduct.tmul_sum, map_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [LinearMap.rTensor_tmul, hco j hj, smashComulAux_tmul]

/-- Canonical coalgebra projection $\pi_C \colon H \ltimes C \to_R C$, sending
$h \ltimes c \mapsto \varepsilon_H(h) \cdot c$. -/
noncomputable def projRightCoalgHom : SmashCoproduct R H C →ₗc[R] C where
  toLinearMap :=
    (_root_.TensorProduct.lid R C).toLinearMap ∘ₗ
      (Coalgebra.counit (R := R) (A := H)).rTensor C ∘ₗ (toTensorLinearEquiv R H C).toLinearMap
  counit_comp := linearMap_ext fun _ _ ↦ by simp
  map_comp_comul := linearMap_ext fun h c ↦ by
    simp only [LinearMap.comp_apply, toTensorLinearEquiv_smash, LinearMap.rTensor_tmul,
      LinearEquiv.coe_toLinearMap, _root_.TensorProduct.lid_tmul, map_smul, comul_smash]
    let q : SmashCoproduct R H C →ₗ[R] C :=
      (_root_.TensorProduct.lid R C).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R) (A := H)).rTensor C ∘ₗ (toTensorLinearEquiv R H C).toLinearMap
    let G : (R ⊗[R] R) ⊗[R] ((C ⊗[R] R) ⊗[R] C) →ₗ[R] C ⊗[R] C :=
      (_root_.TensorProduct.lid R (C ⊗[R] C)).toLinearMap ∘ₗ
        _root_.TensorProduct.map (LinearMap.mul' R R)
          ((_root_.TensorProduct.rid R C).toLinearMap.rTensor C)
    have hG : _root_.TensorProduct.map q q ∘ₗ smashComulAux (R := R) (H := H) (C := C) =
        G ∘ₗ _root_.TensorProduct.map
          (_root_.TensorProduct.map (Coalgebra.counit (R := R) (A := H))
            (Coalgebra.counit (R := R) (A := H)))
          (((Coalgebra.counit (R := R) (A := H)).lTensor C).rTensor C) :=
      ext_comulDomain fun _ _ _ _ _ ↦ by
        simp only [LinearMap.comp_apply, smashComulAux_tmul, _root_.TensorProduct.map_tmul, q, G,
          toTensorLinearEquiv_smash, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
          _root_.TensorProduct.lid_tmul, Bialgebra.counit_mul, LinearMap.mul'_apply,
          LinearMap.lTensor_tmul, _root_.TensorProduct.rid_tmul, _root_.TensorProduct.smul_tmul',
          _root_.TensorProduct.tmul_smul, smul_smul]
        congr 2; ring
    have hH :
        _root_.TensorProduct.map (Coalgebra.counit (R := R) (A := H))
            (Coalgebra.counit (R := R) (A := H)) (Coalgebra.comul (R := R) h) =
          (1 : R) ⊗ₜ[R] Coalgebra.counit (R := R) h := by
      have hc : _root_.TensorProduct.map (Coalgebra.counit (R := R) (A := H))
            (Coalgebra.counit (R := R) (A := H)) =
          (Coalgebra.counit (R := R) (A := H)).lTensor R ∘ₗ
            (Coalgebra.counit (R := R) (A := H)).rTensor H :=
        _root_.TensorProduct.ext' fun _ _ ↦ by simp
      rw [hc, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]; simp
    change (_root_.TensorProduct.map q q ∘ₗ smashComulAux (R := R) (H := H) (C := C)) _ = _
    rw [hG, LinearMap.comp_apply, _root_.TensorProduct.map_tmul, hH, ← LinearMap.comp_apply,
      ← LinearMap.rTensor_comp, TauCeti.Comodule.lTensor_counit_comp_coact]
    induction Coalgebra.comul (R := R) c using _root_.TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, smul_add, hx, hy]
    | tmul _ _ => simp [G]
@[simp, grind =] theorem projRightCoalgHom_smash (h : H) (c : C) :
    projRightCoalgHom (R := R) (H := H) (C := C) (smash R h c) =
      Coalgebra.counit (R := R) h • c := rfl
end CoalgebraDef
section CoalgebraProof
variable {R H C : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [TauCeti.Comodule R H C]
  [ComoduleCoalgebra R H C]

private noncomputable def leftCounitContract :
    (R ⊗[R] H) ⊗[R] ((R ⊗[R] H) ⊗[R] C) →ₗ[R] R ⊗[R] SmashCoproduct R H C :=
  (_root_.TensorProduct.lid R (SmashCoproduct R H C)).symm.toLinearMap ∘ₗ
    (toTensorLinearEquiv R H C).symm.toLinearMap ∘ₗ (LinearMap.mul' R H).rTensor C ∘ₗ
    (_root_.TensorProduct.assoc R H H C).symm.toLinearMap ∘ₗ
    _root_.TensorProduct.map (_root_.TensorProduct.lid R H).toLinearMap
      ((_root_.TensorProduct.lid R H).toLinearMap.rTensor C)

private noncomputable def rightCounitContract :
    (H ⊗[R] R) ⊗[R] ((C ⊗[R] R) ⊗[R] R) →ₗ[R] SmashCoproduct R H C ⊗[R] R :=
  (_root_.TensorProduct.rid R (SmashCoproduct R H C)).symm.toLinearMap ∘ₗ
    (toTensorLinearEquiv R H C).symm.toLinearMap ∘ₗ
    _root_.TensorProduct.map (_root_.TensorProduct.rid R H).toLinearMap
      ((_root_.TensorProduct.rid R C).toLinearMap ∘ₗ
        (_root_.TensorProduct.rid R (C ⊗[R] R)).toLinearMap)

private noncomputable def coassocMiddle :
    (H ⊗[R] (H ⊗[R] H)) ⊗[R] (C ⊗[R] (C ⊗[R] C)) →ₗ[R]
      SmashCoproduct R H C ⊗[R] (SmashCoproduct R H C ⊗[R] SmashCoproduct R H C) :=
  coassocContract (R := R) (H := H) (C := C) ∘ₗ
    _root_.TensorProduct.map LinearMap.id
      (_root_.TensorProduct.map
        ((Coalgebra.comul (R := R) (A := H)).lTensor C ∘ₗ
          TauCeti.Comodule.coact (R := R) (C := H) (M := C))
        (_root_.TensorProduct.map (TauCeti.Comodule.coact (R := R) (C := H) (M := C))
          LinearMap.id))

private theorem coassoc_lhs_eq (h : H) (c : C) :
    _root_.TensorProduct.assoc R (SmashCoproduct R H C) (SmashCoproduct R H C)
        (SmashCoproduct R H C)
        ((Coalgebra.comul (R := R) (A := SmashCoproduct R H C)).rTensor (SmashCoproduct R H C)
          (Coalgebra.comul (R := R) (smash R h c))) =
      coassocMiddle (R := R) (H := H) (C := C)
        ((_root_.TensorProduct.assoc R H H H ((Coalgebra.comul (R := R) (A := H)).rTensor H
            (Coalgebra.comul (R := R) h))) ⊗ₜ[R]
          (_root_.TensorProduct.assoc R C C C ((Coalgebra.comul (R := R) (A := C)).rTensor C
            (Coalgebra.comul (R := R) c)))) := by
  rw [comul_smash]
  induction Coalgebra.comul (R := R) h using _root_.TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
  | tmul h₁ h₂ =>
    induction Coalgebra.comul (R := R) c using _root_.TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
    | tmul c₁ c₂ =>
      simp only [LinearMap.rTensor_tmul]
      let stepMap : (H ⊗[R] H) ⊗[R] ((C ⊗[R] C) ⊗[R] H) →ₗ[R]
          SmashCoproduct R H C ⊗[R] (SmashCoproduct R H C ⊗[R] SmashCoproduct R H C) :=
        (_root_.TensorProduct.assoc R (SmashCoproduct R H C) (SmashCoproduct R H C)
            (SmashCoproduct R H C)).toLinearMap ∘ₗ
          _root_.TensorProduct.map (smashComulAux (R := R) (H := H) (C := C))
            ((toTensorLinearEquiv R H C).symm.toLinearMap ∘ₗ
              ((LinearMap.mulLeft R h₂).rTensor C ∘ₗ (_root_.TensorProduct.mk R H C).flip c₂)) ∘ₗ
          (_root_.TensorProduct.assoc R (H ⊗[R] H) ((C ⊗[R] H) ⊗[R] C) H).symm.toLinearMap ∘ₗ
          _root_.TensorProduct.map LinearMap.id
            (((TauCeti.Comodule.coact (R := R) (C := H) (M := C)).rTensor C).rTensor H)
      have hstep : ∀ u : C ⊗[R] H,
          _root_.TensorProduct.assoc R (SmashCoproduct R H C) (SmashCoproduct R H C)
              (SmashCoproduct R H C)
            ((Coalgebra.comul (R := R) (A := SmashCoproduct R H C)).rTensor (SmashCoproduct R H C)
              (smashComulAux (R := R) (H := H) (C := C) ((h₁ ⊗ₜ[R] h₂) ⊗ₜ[R] (u ⊗ₜ[R] c₂)))) =
          stepMap (Coalgebra.comul (R := R) h₁ ⊗ₜ[R]
            ((Coalgebra.comul (R := R) (A := C)).rTensor H u)) := fun u ↦ by
        induction u using _root_.TensorProduct.inductionOn with
        | add _ _ hx hy =>
          simp only [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add, map_add, hx, hy]
        | tmul _ _ => simp [stepMap, comul_smash]
      rw [hstep, ← ComoduleCoalgebra.comul_coact_apply]
      induction Coalgebra.comul (R := R) h₁ using _root_.TensorProduct.inductionOn with
      | add _ _ hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
      | tmul h₁₁ h₁₂ =>
        induction Coalgebra.comul (R := R) c₁ using _root_.TensorProduct.inductionOn with
        | add _ _ hx hy =>
          simp only [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add, map_add, hx, hy]
        | tmul c₁₁ c₁₂ =>
          simp only [TauCeti.Comodule.tensorCoact_tmul, _root_.TensorProduct.assoc_tmul,
            coassocMiddle, LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.id_apply]
          induction TauCeti.Comodule.coact (R := R) (C := H) c₁₂ using
              _root_.TensorProduct.inductionOn with
          | add _ _ hx hy =>
            simp only [_root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul, map_add,
              hx, hy]
          | tmul c₁₂₀ k =>
            have hco11 : ∀ w : C ⊗[R] H,
                stepMap ((h₁₁ ⊗ₜ[R] h₁₂) ⊗ₜ[R]
                  TauCeti.Comodule.tensorCombine (R := R) (C := H) (M := C) (N := C)
                    (w ⊗ₜ[R] (c₁₂₀ ⊗ₜ[R] k))) =
                coassocContract (R := R) (H := H) (C := C)
                  ((h₁₁ ⊗ₜ[R] (h₁₂ ⊗ₜ[R] h₂)) ⊗ₜ[R]
                    ((_root_.TensorProduct.assoc R C H H
                        ((TauCeti.Comodule.coact (R := R) (C := H) (M := C)).rTensor H w)) ⊗ₜ[R]
                      ((c₁₂₀ ⊗ₜ[R] k) ⊗ₜ[R] c₂))) := fun w ↦ by
              induction w using _root_.TensorProduct.inductionOn with
              | add _ _ hx hy =>
                simp only [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add, map_add,
                  hx, hy]
              | tmul a₀ g =>
                simp only [TauCeti.Comodule.tensorCombine_tmul_tmul, stepMap, LinearMap.comp_apply,
                  _root_.TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul,
                  _root_.TensorProduct.assoc_symm_tmul, LinearEquiv.coe_toLinearMap]
                induction TauCeti.Comodule.coact (R := R) (C := H) a₀ using
                    _root_.TensorProduct.inductionOn with
                | add _ _ hx hy =>
                  simp only [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add, map_add,
                    hx, hy]
                | tmul _ _ => simp [coassocContract_tmul, mul_assoc]
            rw [hco11, TauCeti.Comodule.coassoc_apply]
omit [ComoduleCoalgebra R H C] in
private theorem coassoc_rhs_eq (h : H) (c : C) :
    (Coalgebra.comul (R := R) (A := SmashCoproduct R H C)).lTensor (SmashCoproduct R H C)
        (Coalgebra.comul (R := R) (smash R h c)) =
      coassocMiddle (R := R) (H := H) (C := C)
        (((Coalgebra.comul (R := R) (A := H)).lTensor H (Coalgebra.comul (R := R) h)) ⊗ₜ[R]
          ((Coalgebra.comul (R := R) (A := C)).lTensor C (Coalgebra.comul (R := R) c))) := by
  rw [comul_smash]
  induction Coalgebra.comul (R := R) h using _root_.TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
  | tmul h₁ h₂ =>
    induction Coalgebra.comul (R := R) c using _root_.TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
    | tmul c₁ c₂ =>
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, coassocMiddle,
        LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.id_apply]
      induction TauCeti.Comodule.coact (R := R) (C := H) c₁ using
          _root_.TensorProduct.inductionOn with
      | add _ _ hx hy =>
        simp only [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add, map_add, hx, hy]
      | tmul c₁₀ g =>
        simp only [smashComulAux_tmul, LinearMap.lTensor_tmul, comul_smash, Bialgebra.comul_mul]
        induction Coalgebra.comul (R := R) h₂ using _root_.TensorProduct.inductionOn with
        | add _ _ hx hy =>
          simp only [add_mul, _root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add,
            map_add, hx, hy]
        | tmul h₂₁ h₂₂ =>
          induction Coalgebra.comul (R := R) g using _root_.TensorProduct.inductionOn with
          | add _ _ hx hy =>
            simp only [mul_add, _root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add,
              map_add, hx, hy]
          | tmul g₁ g₂ =>
            induction Coalgebra.comul (R := R) c₂ using _root_.TensorProduct.inductionOn with
            | add _ _ hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
            | tmul c₂₁ c₂₂ =>
              simp only [LinearMap.rTensor_tmul, _root_.TensorProduct.map_tmul, LinearMap.id_apply]
              induction TauCeti.Comodule.coact (R := R) (C := H) c₂₁ using
                  _root_.TensorProduct.inductionOn with
              | add _ _ hx hy =>
                simp only [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add, map_add,
                  hx, hy]
              | tmul _ _ => simp [coassocContract_tmul, Algebra.TensorProduct.tmul_mul_tmul]

/-- **Molnar's smash coalgebra theorem**: for any $R$-bialgebra $H$ and right $H$-comodule
coalgebra $C$, `Bialgebra.SmashCoproduct R H C` is a coassociative, counital $R$-coalgebra. -/
noncomputable instance instCoalgebra : Coalgebra R (SmashCoproduct R H C) where
  coassoc := linearMap_ext fun h c ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [coassoc_lhs_eq, coassoc_rhs_eq, Coalgebra.coassoc_apply, Coalgebra.coassoc_apply]
  rTensor_counit_comp_comul := linearMap_ext fun h c ↦ by
    have haux :
        (Coalgebra.counit (R := R) (A := SmashCoproduct R H C)).rTensor (SmashCoproduct R H C) ∘ₗ
            smashComulAux (R := R) (H := H) (C := C) =
          leftCounitContract (R := R) (H := H) (C := C) ∘ₗ
            _root_.TensorProduct.map ((Coalgebra.counit (R := R) (A := H)).rTensor H)
              (((Coalgebra.counit (R := R) (A := C)).rTensor H).rTensor C) :=
      ext_comulDomain fun _ _ _ _ _ ↦ by
        simp [leftCounitContract, Algebra.smul_mul_assoc, ← smul_smash,
          _root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul', smul_smul, mul_comm]
    simp only [LinearMap.comp_apply]; rw [comul_smash]
    change ((Coalgebra.counit (R := R) (A := SmashCoproduct R H C)).rTensor
        (SmashCoproduct R H C) ∘ₗ smashComulAux (R := R) (H := H) (C := C)) _ = _
    rw [haux, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
      Coalgebra.rTensor_counit_comul, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      ComoduleCoalgebra.counit_coact, LinearMap.rTensor_comp, LinearMap.comp_apply,
      Coalgebra.rTensor_counit_comul, LinearMap.rTensor_tmul, LinearMap.flip_apply,
      _root_.TensorProduct.mk_apply]
    simp [leftCounitContract]
  lTensor_counit_comp_comul := linearMap_ext fun h c ↦ by
    have haux :
        (Coalgebra.counit (R := R) (A := SmashCoproduct R H C)).lTensor (SmashCoproduct R H C) ∘ₗ
            smashComulAux (R := R) (H := H) (C := C) =
          rightCounitContract (R := R) (H := H) (C := C) ∘ₗ
            _root_.TensorProduct.map ((Coalgebra.counit (R := R) (A := H)).lTensor H)
              (_root_.TensorProduct.map ((Coalgebra.counit (R := R) (A := H)).lTensor C)
                (Coalgebra.counit (R := R) (A := C))) :=
      ext_comulDomain fun _ _ _ _ _ ↦ by
        simp only [LinearMap.comp_apply, smashComulAux_tmul, LinearMap.lTensor_tmul, counit_smash,
          Bialgebra.counit_mul, _root_.TensorProduct.map_tmul, rightCounitContract,
          LinearEquiv.coe_toLinearMap, _root_.TensorProduct.rid_tmul,
          _root_.TensorProduct.rid_symm_apply, toTensorLinearEquiv_symm_tmul, smash_smul,
          ← smul_smash, _root_.TensorProduct.smul_tmul', smul_smul]
        rw [← mul_one (_ * _ * _), ← smul_eq_mul, _root_.TensorProduct.tmul_smul,
          _root_.TensorProduct.smul_tmul', mul_assoc, mul_comm (Coalgebra.counit (R := R) _)]
    have hcomp :
        _root_.TensorProduct.map ((Coalgebra.counit (R := R) (A := H)).lTensor C)
            (Coalgebra.counit (R := R) (A := C)) ∘ₗ
          (TauCeti.Comodule.coact (R := R) (C := H) (M := C)).rTensor C =
        ((_root_.TensorProduct.mk R C R).flip (1 : R)).rTensor R ∘ₗ
          (Coalgebra.counit (R := R) (A := C)).lTensor C :=
      _root_.TensorProduct.ext' fun _ _ ↦ by simp
    simp only [LinearMap.comp_apply]; rw [comul_smash]
    change ((Coalgebra.counit (R := R) (A := SmashCoproduct R H C)).lTensor
        (SmashCoproduct R H C) ∘ₗ smashComulAux (R := R) (H := H) (C := C)) _ = _
    rw [haux, LinearMap.comp_apply, _root_.TensorProduct.map_tmul, Coalgebra.lTensor_counit_comul,
      ← LinearMap.comp_apply, hcomp, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul]
    simp [rightCounitContract]

/-- Canonical coalgebra projection $\pi_H \colon H \ltimes C \to_R H$, sending
$h \ltimes c \mapsto \varepsilon_C(c) \cdot h$. -/
noncomputable def projLeftCoalgHom : SmashCoproduct R H C →ₗc[R] H where
  toLinearMap :=
    (_root_.TensorProduct.rid R H).toLinearMap ∘ₗ
      (Coalgebra.counit (R := R) (A := C)).lTensor H ∘ₗ (toTensorLinearEquiv R H C).toLinearMap
  counit_comp := linearMap_ext fun _ _ ↦ by simp [mul_comm]
  map_comp_comul := linearMap_ext fun h c ↦ by
    simp only [LinearMap.comp_apply, toTensorLinearEquiv_smash, LinearMap.lTensor_tmul,
      LinearEquiv.coe_toLinearMap, _root_.TensorProduct.rid_tmul, map_smul, comul_smash]
    let p : SmashCoproduct R H C →ₗ[R] H :=
      (_root_.TensorProduct.rid R H).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R) (A := C)).lTensor H ∘ₗ (toTensorLinearEquiv R H C).toLinearMap
    let F : (H ⊗[R] H) ⊗[R] ((R ⊗[R] H) ⊗[R] R) →ₗ[R] H ⊗[R] H :=
      (LinearMap.mul' R H).lTensor H ∘ₗ (_root_.TensorProduct.assoc R H H H).toLinearMap ∘ₗ
        _root_.TensorProduct.map LinearMap.id
          ((_root_.TensorProduct.rid R H).toLinearMap ∘ₗ
            (_root_.TensorProduct.lid R H).toLinearMap.rTensor R)
    have hF : _root_.TensorProduct.map p p ∘ₗ smashComulAux (R := R) (H := H) (C := C) =
        F ∘ₗ _root_.TensorProduct.map LinearMap.id
          (_root_.TensorProduct.map ((Coalgebra.counit (R := R) (A := C)).rTensor H)
            (Coalgebra.counit (R := R) (A := C))) :=
      ext_comulDomain fun _ _ _ _ _ ↦ by
        simp [p, F, _root_.TensorProduct.smul_tmul', _root_.TensorProduct.tmul_smul, smul_smul,
          mul_comm]
    have hcomp :
        _root_.TensorProduct.map ((Coalgebra.counit (R := R) (A := C)).rTensor H)
            (Coalgebra.counit (R := R) (A := C)) ∘ₗ
          (TauCeti.Comodule.coact (R := R) (C := H) (M := C)).rTensor C =
        _root_.TensorProduct.map ((_root_.TensorProduct.mk R R H).flip (1 : H))
            (Coalgebra.counit (R := R) (A := C)) ∘ₗ
          (Coalgebra.counit (R := R) (A := C)).rTensor C :=
      _root_.TensorProduct.ext' fun _ _ ↦ by simp
    change (_root_.TensorProduct.map p p ∘ₗ smashComulAux (R := R) (H := H) (C := C)) _ = _
    rw [hF, LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.id_apply,
      ← LinearMap.comp_apply, hcomp]
    simp only [LinearMap.comp_apply, Coalgebra.rTensor_counit_comul, _root_.TensorProduct.map_tmul,
      LinearMap.flip_apply, _root_.TensorProduct.mk_apply]
    induction Coalgebra.comul (R := R) h using _root_.TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, smul_add, hx, hy]
    | tmul _ _ => simp [F, _root_.TensorProduct.tmul_smul]
@[simp, grind =] theorem projLeftCoalgHom_smash (h : H) (c : C) :
    projLeftCoalgHom (R := R) (H := H) (C := C) (smash R h c) =
      Coalgebra.counit (R := R) c • h := rfl
end CoalgebraProof

/-! ## Algebra, bialgebra, and Hopf algebra structures on `SmashCoproduct R H B` -/

section Algebra
variable {R H B : Type*} [CommSemiring R] [Semiring H] [Algebra R H] [Semiring B] [Algebra R B]

/-- Semiring structure on `Bialgebra.SmashCoproduct R H B`, inherited from $H \otimes_R B$. -/
noncomputable instance instSemiring : Semiring (SmashCoproduct R H B) :=
  inferInstanceAs (Semiring (H ⊗[R] B))

/-- $R$-algebra structure on `Bialgebra.SmashCoproduct R H B`, inherited from $H \otimes_R B$. -/
noncomputable instance instAlgebra : Algebra R (SmashCoproduct R H B) :=
  inferInstanceAs (Algebra R (H ⊗[R] B))
variable (R H B) in
/-- Canonical $R$-algebra equivalence `SmashCoproduct R H B ≃ₐ[R] H ⊗[R] B`. -/
noncomputable def toTensorAlgEquiv : SmashCoproduct R H B ≃ₐ[R] H ⊗[R] B := AlgEquiv.refl
theorem toTensorAlgEquiv_def :
    toTensorAlgEquiv R H B = (AlgEquiv.refl : SmashCoproduct R H B ≃ₐ[R] H ⊗[R] B) := rfl
@[simp, grind =] theorem toTensorAlgEquiv_smash (h : H) (b : B) :
    toTensorAlgEquiv R H B (smash R h b) = h ⊗ₜ[R] b := rfl
@[simp, grind =] theorem toTensorAlgEquiv_symm_tmul (h : H) (b : B) :
    (toTensorAlgEquiv R H B).symm (h ⊗ₜ[R] b) = smash R h b := rfl
theorem one_def : (1 : SmashCoproduct R H B) = smash R 1 1 := rfl
@[simp, grind =] theorem smash_mul_smash (h₁ h₂ : H) (b₁ b₂ : B) :
    smash R h₁ b₁ * smash R h₂ b₂ = smash R (h₁ * h₂) (b₁ * b₂) :=
  Algebra.TensorProduct.tmul_mul_tmul h₁ h₂ b₁ b₂
@[simp] theorem algebraMap_apply (r : R) :
    algebraMap R (SmashCoproduct R H B) r = smash R (algebraMap R H r) 1 := rfl
/-- Canonical left-factor $R$-algebra homomorphism $\iota_H \colon H \to_R H \ltimes B$. -/
noncomputable def includeLeftAlgHom : H →ₐ[R] SmashCoproduct R H B :=
  (toTensorAlgEquiv R H B).symm.toAlgHom.comp Algebra.TensorProduct.includeLeft
@[simp, grind =] theorem includeLeftAlgHom_apply (h : H) :
    includeLeftAlgHom (R := R) (B := B) h = smash R h 1 := rfl
/-- Canonical right-factor $R$-algebra homomorphism $\iota_B \colon B \to_R H \ltimes B$. -/
noncomputable def includeRightAlgHom : B →ₐ[R] SmashCoproduct R H B :=
  (toTensorAlgEquiv R H B).symm.toAlgHom.comp Algebra.TensorProduct.includeRight
@[simp, grind =] theorem includeRightAlgHom_apply (b : B) :
    includeRightAlgHom (R := R) (H := H) b = smash R 1 b := rfl
theorem includeLeftAlgHom_mul_includeRightAlgHom (h : H) (b : B) :
    includeLeftAlgHom (R := R) (B := B) h * includeRightAlgHom (R := R) (H := H) b =
      smash R h b := by simp
/-- Two $R$-algebra homomorphisms out of `SmashCoproduct R H B` agree iff they agree on both
factors $H$ and $B$. -/
@[ext] theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A]
    {φ ψ : SmashCoproduct R H B →ₐ[R] A}
    (hH : φ.comp includeLeftAlgHom = ψ.comp includeLeftAlgHom)
    (hB : φ.comp includeRightAlgHom = ψ.comp includeRightAlgHom) : φ = ψ := by
  apply AlgHom.toLinearMap_injective; refine linearMap_ext fun h b ↦ ?_
  change φ (smash R h b) = ψ (smash R h b)
  rw [← includeLeftAlgHom_mul_includeRightAlgHom, map_mul, map_mul]
  exact congrArg₂ (· * ·) (AlgHom.congr_fun hH h) (AlgHom.congr_fun hB b)

/-- Universal lift of $(f, g)$ into a commutative $R$-algebra $A$, sending
$h \ltimes b \mapsto f(h) g(b)$. -/
noncomputable def algHomLift {A : Type*} [CommSemiring A] [Algebra R A]
    (f : H →ₐ[R] A) (g : B →ₐ[R] A) : SmashCoproduct R H B →ₐ[R] A :=
  (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _).comp (toTensorAlgEquiv R H B).toAlgHom
@[simp, grind =] theorem algHomLift_smash {A : Type*} [CommSemiring A] [Algebra R A]
    (f : H →ₐ[R] A) (g : B →ₐ[R] A) (h : H) (b : B) :
    algHomLift f g (smash R h b) = f h * g b := by simp [algHomLift]

/-- Canonical bijection `(SmashCoproduct R H B →ₐ[R] A) ≃ (H →ₐ[R] A) × (B →ₐ[R] A)` for any
commutative $R$-algebra $A$. -/
noncomputable def algHomEquiv {A : Type*} [CommSemiring A] [Algebra R A] :
    (SmashCoproduct R H B →ₐ[R] A) ≃ (H →ₐ[R] A) × (B →ₐ[R] A) where
  toFun φ := (φ.comp includeLeftAlgHom, φ.comp includeRightAlgHom)
  invFun fg := algHomLift fg.1 fg.2
  left_inv _ := algHom_ext
    (AlgHom.ext fun _ ↦ by simp [← one_def]) (AlgHom.ext fun _ ↦ by simp [← one_def])
  right_inv _ := Prod.ext (AlgHom.ext fun _ ↦ by simp) (AlgHom.ext fun _ ↦ by simp)
@[simp, grind =] theorem algHomEquiv_apply {A : Type*} [CommSemiring A] [Algebra R A]
    (φ : SmashCoproduct R H B →ₐ[R] A) :
    algHomEquiv φ = (φ.comp includeLeftAlgHom, φ.comp includeRightAlgHom) := rfl
@[simp, grind =] theorem algHomEquiv_symm_apply {A : Type*} [CommSemiring A] [Algebra R A]
    (fg : (H →ₐ[R] A) × (B →ₐ[R] A)) : algHomEquiv.symm fg = algHomLift fg.1 fg.2 := rfl
end Algebra
section RingInstances

/-- Ring structure on `Bialgebra.SmashCoproduct R H B`. -/
noncomputable instance instRing {R H B : Type*} [CommRing R] [Ring H] [Algebra R H]
    [Ring B] [Algebra R B] : Ring (SmashCoproduct R H B) := inferInstanceAs (Ring (H ⊗[R] B))

/-- Commutative semiring structure on `Bialgebra.SmashCoproduct R H B`. -/
noncomputable instance instCommSemiring {R H B : Type*} [CommSemiring R] [CommSemiring H]
    [Algebra R H] [CommSemiring B] [Algebra R B] : CommSemiring (SmashCoproduct R H B) :=
  inferInstanceAs (CommSemiring (H ⊗[R] B))

/-- Commutative ring structure on `Bialgebra.SmashCoproduct R H B`. -/
noncomputable instance instCommRing {R H B : Type*} [CommRing R] [CommRing H]
    [Algebra R H] [CommRing B] [Algebra R B] : CommRing (SmashCoproduct R H B) :=
  inferInstanceAs (CommRing (H ⊗[R] B))
end RingInstances
section IncludeLeftCoalg
variable {R H B : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring B] [Bialgebra R B] [ComoduleBialgebra R H B]
@[simp, grind =] theorem comul_smash_one (h : H) :
    Coalgebra.comul (R := R) (smash R h (1 : B)) =
      _root_.TensorProduct.map (includeLeftAlgHom (R := R) (B := B)).toLinearMap
          (includeLeftAlgHom (R := R) (B := B)).toLinearMap
        (Coalgebra.comul (R := R) h) := by
  rw [comul_smash, Bialgebra.comul_one, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul,
    TauCeti.ComoduleAlgebra.coact_one, Algebra.TensorProduct.one_def]
  induction Coalgebra.comul (R := R) h using _root_.TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]

/-- Canonical coalgebra inclusion $\iota_H \colon H \to_R H \ltimes B$, valid for any $H$. -/
noncomputable def includeLeftCoalgHom : H →ₗc[R] SmashCoproduct R H B where
  toLinearMap := (includeLeftAlgHom (R := R) (B := B)).toLinearMap
  counit_comp := LinearMap.ext fun _ ↦ by simp
  map_comp_comul := LinearMap.ext fun _ ↦ by simp
@[simp, grind =] theorem includeLeftCoalgHom_apply (h : H) :
    includeLeftCoalgHom (R := R) (B := B) h = smash R h 1 := rfl
@[simp] theorem projLeftCoalgHom_comp_includeLeftCoalgHom :
    (projLeftCoalgHom (R := R) (H := H) (C := B)).comp
        (includeLeftCoalgHom (R := R) (B := B)) = CoalgHom.id R H := by ext h; simp
end IncludeLeftCoalg
section BialgebraStructure
variable {R H B : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [Semiring B] [Bialgebra R B] [ComoduleBialgebra R H B]
omit [ComoduleBialgebra R H B] in
/-- When $H$ is commutative, `smashComulAux` is multiplicative on tensor products. -/
theorem smashComulAux_mul (p q : (H ⊗[R] H) ⊗[R] ((B ⊗[R] H) ⊗[R] B)) :
    smashComulAux (R := R) (H := H) (C := B) (p * q) =
      smashComulAux (R := R) (H := H) (C := B) p *
        smashComulAux (R := R) (H := H) (C := B) q := by
  let L := smashComulAux (R := R) (H := H) (C := B) ∘ₗ
    LinearMap.mul' R ((H ⊗[R] H) ⊗[R] ((B ⊗[R] H) ⊗[R] B))
  let R' := LinearMap.mul' R (SmashCoproduct R H B ⊗[R] SmashCoproduct R H B) ∘ₗ
    _root_.TensorProduct.map (smashComulAux (R := R) (H := H) (C := B))
      (smashComulAux (R := R) (H := H) (C := B))
  have hlin : L = R' := _root_.TensorProduct.ext' fun x y ↦ by
    have h1 := LinearMap.congr_fun (ext_comulDomain (R := R) (H := H) (C := B)
      (f := L.comp ((_root_.TensorProduct.mk R _ _).flip y))
      (g := R'.comp ((_root_.TensorProduct.mk R _ _).flip y))
      (fun a₁ a₂ x₀ g x₂ ↦ LinearMap.congr_fun (ext_comulDomain (R := R) (H := H) (C := B)
        (f := L.comp (_root_.TensorProduct.mk R _ _ ((a₁ ⊗ₜ[R] a₂) ⊗ₜ[R] ((x₀ ⊗ₜ[R] g) ⊗ₜ[R] x₂))))
        (g := R'.comp (_root_.TensorProduct.mk R _ _ ((a₁ ⊗ₜ[R] a₂) ⊗ₜ[R] ((x₀ ⊗ₜ[R] g) ⊗ₜ[R] x₂))))
        (fun a₁' a₂' x₀' g' x₂' ↦ by
          simp only [L, R', LinearMap.comp_apply, _root_.TensorProduct.mk_apply,
            LinearMap.mul'_apply, _root_.TensorProduct.map_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, smashComulAux_tmul, smash_mul_smash]
          rw [mul_mul_mul_comm a₂ a₂' g g'])) y)) x
    simpa only [LinearMap.comp_apply, LinearMap.flip_apply, _root_.TensorProduct.mk_apply] using h1
  simpa only [L, R', LinearMap.comp_apply, LinearMap.mul'_apply,
    _root_.TensorProduct.map_tmul] using LinearMap.congr_fun hlin (p ⊗ₜ[R] q)

/-- **Molnar's smash bialgebra theorem**: when $H$ is a commutative $R$-bialgebra and $B$ is a
(possibly noncommutative) right $H$-comodule bialgebra, `Bialgebra.SmashCoproduct R H B` is an
$R$-bialgebra. -/
noncomputable instance instBialgebra : Bialgebra R (SmashCoproduct R H B) := by
  refine Bialgebra.mk' R (SmashCoproduct R H B) (by simp [one_def]) (fun {x y} ↦ ?_) ?_
    (fun {x y} ↦ ?_)
  · induction x using inductionOn with
    | hadd _ _ hx hy => simp only [add_mul, map_add, hx, hy]
    | hsmash h₁ b₁ =>
      induction y using inductionOn with
      | hadd _ _ hx hy => simp only [mul_add, map_add, hx, hy]
      | hsmash h₂ b₂ =>
        simp only [smash_mul_smash, counit_smash, Bialgebra.counit_mul]
        exact mul_mul_mul_comm _ _ _ _
  · rw [one_def, comul_smash_one, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      _root_.TensorProduct.map_tmul]
    rfl
  · induction x using inductionOn with
    | hadd _ _ hx hy => simp only [add_mul, map_add, hx, hy]
    | hsmash h₁ b₁ =>
      induction y using inductionOn with
      | hadd _ _ hx hy => simp only [mul_add, map_add, hx, hy]
      | hsmash h₂ b₂ =>
        rw [smash_mul_smash, comul_smash, comul_smash, comul_smash, Bialgebra.comul_mul,
          Bialgebra.comul_mul]
        have hf : ∀ u : B ⊗[R] B,
            (TauCeti.Comodule.coact (R := R) (C := H) (M := B)).rTensor B u =
              Algebra.TensorProduct.map (TauCeti.ComoduleAlgebra.coactAlgHom R H B)
                (AlgHom.id R B) u := fun u ↦ by
          induction u using _root_.TensorProduct.inductionOn with
          | tmul _ _ => simp
          | add _ _ hx hy => simp only [map_add, hx, hy]
        change smashComulAux _ = smashComulAux _ * smashComulAux _
        rw [hf, hf, hf, map_mul, ← Algebra.TensorProduct.tmul_mul_tmul, smashComulAux_mul]

/-- Canonical split bialgebra inclusion $\iota_H \colon H \to_R H \ltimes B$. -/
noncomputable def includeLeftBialgHom : H →ₐc[R] SmashCoproduct R H B where
  toCoalgHom := includeLeftCoalgHom
  map_one' := rfl
  map_mul' _ _ := by simp
@[simp, grind =] theorem includeLeftBialgHom_apply (h : H) :
    includeLeftBialgHom (R := R) (B := B) h = smash R h 1 := rfl
@[simp] theorem includeLeftBialgHom_toAlgHom :
    (includeLeftBialgHom (R := R) (H := H) (B := B)).toAlgHom = includeLeftAlgHom := rfl
/-- Canonical bialgebra projection $\pi_H \colon H \ltimes B \to_R H$, sending
$h \ltimes b \mapsto \varepsilon_B(b) \cdot h$. -/
noncomputable def projLeftBialgHom : SmashCoproduct R H B →ₐc[R] H where
  toCoalgHom := projLeftCoalgHom
  map_one' := by simp [one_def]
  map_mul' x y := by
    change projLeftCoalgHom (x * y) = projLeftCoalgHom x * projLeftCoalgHom y
    induction x using inductionOn with
    | hadd _ _ hx hy => simp only [add_mul, map_add, hx, hy]
    | hsmash h₁ b₁ =>
      induction y using inductionOn with
      | hadd _ _ hx hy => simp only [mul_add, map_add, hx, hy]
      | hsmash h₂ b₂ => simp [Bialgebra.counit_mul, Algebra.mul_smul_comm, smul_smul, mul_comm]
@[simp, grind =] theorem projLeftBialgHom_smash (h : H) (b : B) :
    projLeftBialgHom (R := R) (H := H) (B := B) (smash R h b) =
      Coalgebra.counit (R := R) b • h := rfl
/-- Canonical bialgebra projection $\pi_B \colon H \ltimes B \to_R B$, sending
$h \ltimes b \mapsto \varepsilon_H(h) \cdot b$. -/
noncomputable def projRightBialgHom : SmashCoproduct R H B →ₐc[R] B where
  toCoalgHom := projRightCoalgHom
  map_one' := by simp [one_def]
  map_mul' x y := by
    change projRightCoalgHom (x * y) = projRightCoalgHom x * projRightCoalgHom y
    induction x using inductionOn with
    | hadd _ _ hx hy => simp only [add_mul, map_add, hx, hy]
    | hsmash h₁ b₁ =>
      induction y using inductionOn with
      | hadd _ _ hx hy => simp only [mul_add, map_add, hx, hy]
      | hsmash h₂ b₂ => simp [Bialgebra.counit_mul, Algebra.mul_smul_comm, smul_smul, mul_comm]
@[simp, grind =] theorem projRightBialgHom_smash (h : H) (b : B) :
    projRightBialgHom (R := R) (H := H) (B := B) (smash R h b) =
      Coalgebra.counit (R := R) h • b := rfl
/-- Splitting identity `projLeftBialgHom.comp includeLeftBialgHom = BialgHom.id R H`. -/
@[simp] theorem projLeft_comp_includeLeft :
    (projLeftBialgHom (R := R) (H := H) (B := B)).comp
        (includeLeftBialgHom (R := R) (B := B)) = BialgHom.id R H := by ext h; simp
theorem projRightBialgHom_includeRightAlgHom (b : B) :
    projRightBialgHom (R := R) (H := H) (B := B) (includeRightAlgHom (R := R) (H := H) b) = b := by
  simp

/-- Injectivity of `includeLeftBialgHom`. -/
theorem includeLeftBialgHom_injective :
    Function.Injective (includeLeftBialgHom (R := R) (H := H) (B := B)) :=
  Function.LeftInverse.injective (g := projLeftBialgHom (R := R) (H := H) (B := B))
    fun _ ↦ by simp
/-- Surjectivity of `projLeftBialgHom`. -/
theorem projLeftBialgHom_surjective :
    Function.Surjective (projLeftBialgHom (R := R) (H := H) (B := B)) :=
  fun h ↦ ⟨includeLeftBialgHom h, by simp⟩

/-- Surjectivity of `projRightBialgHom`. -/
theorem projRightBialgHom_surjective :
    Function.Surjective (projRightBialgHom (R := R) (H := H) (B := B)) :=
  fun b ↦ ⟨includeRightAlgHom b, by simp⟩
end BialgebraStructure

/-! ## Hopf algebra structure on `SmashCoproduct R H B` -/

section AntipodeAux
variable {R H B : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [Semiring B] [HopfAlgebra R B]

/-- Auxiliary contraction for Molnar's antipode sending $h \otimes (b_0 \otimes g)$ to
$S_H(h g) \ltimes S_B(b_0)$. -/
noncomputable def smashAntipodeAux : H ⊗[R] (B ⊗[R] H) →ₗ[R] SmashCoproduct R H B :=
  (toTensorLinearEquiv R H B).symm.toLinearMap ∘ₗ
    _root_.TensorProduct.map (HopfAlgebra.antipode R ∘ₗ LinearMap.mul' R H)
      (HopfAlgebra.antipode R) ∘ₗ
    (_root_.TensorProduct.assoc R H H B).symm.toLinearMap ∘ₗ
    _root_.TensorProduct.map LinearMap.id (_root_.TensorProduct.comm R B H).toLinearMap
@[simp, grind =] theorem smashAntipodeAux_tmul (h : H) (b₀ : B) (g : H) :
    smashAntipodeAux (R := R) (H := H) (B := B) (h ⊗ₜ[R] (b₀ ⊗ₜ[R] g)) =
      smash R (HopfAlgebra.antipode R (h * g)) (HopfAlgebra.antipode R b₀) := by
  simp [smashAntipodeAux]
end AntipodeAux
section HopfStructure
variable {R H B : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [Semiring B] [HopfAlgebra R B] [ComoduleBialgebra R H B]

/-- Molnar's explicit antipode on `Bialgebra.SmashCoproduct R H B`:
$S_{\ltimes}(h \ltimes b) = \sum S_H(h\, b_{(1)}) \ltimes S_B(b_{(0)})$. -/
noncomputable def antipodeLinearMap : SmashCoproduct R H B →ₗ[R] SmashCoproduct R H B :=
  smashAntipodeAux (R := R) (H := H) (B := B) ∘ₗ
    (TauCeti.Comodule.coact (R := R) (C := H) (M := B)).lTensor H ∘ₗ
    (toTensorLinearEquiv R H B).toLinearMap
theorem antipodeLinearMap_def :
    (antipodeLinearMap : SmashCoproduct R H B →ₗ[R] SmashCoproduct R H B) =
      smashAntipodeAux (R := R) (H := H) (B := B) ∘ₗ
        (TauCeti.Comodule.coact (R := R) (C := H) (M := B)).lTensor H ∘ₗ
        (toTensorLinearEquiv R H B).toLinearMap := rfl

private theorem mul_antipode_rTensor_comul_smash (h : H) (b : B) :
    LinearMap.mul' R (SmashCoproduct R H B)
        ((antipodeLinearMap (R := R) (H := H) (B := B)).rTensor (SmashCoproduct R H B)
          (Coalgebra.comul (R := R) (smash R h b))) =
      algebraMap R (SmashCoproduct R H B) (Coalgebra.counit (R := R) (smash R h b)) := by
  rw [comul_smash]
  have h1 : ∀ (hh : H ⊗[R] H) (cc : B ⊗[R] B),
      LinearMap.mul' R (SmashCoproduct R H B)
        ((antipodeLinearMap (R := R) (H := H) (B := B)).rTensor (SmashCoproduct R H B)
          (smashComulAux (R := R) (H := H) (C := B)
            (hh ⊗ₜ[R] ((TauCeti.Comodule.coact (R := R) (C := H) (M := B)).rTensor B cc)))) =
      smash R (LinearMap.mul' R H ((HopfAlgebra.antipode R).rTensor H hh))
        (LinearMap.mul' R B ((HopfAlgebra.antipode R).rTensor B cc)) := fun hh cc ↦ by
    induction hh using _root_.TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, add_smash, hx, hy]
    | tmul h₁ h₂ =>
      induction cc using _root_.TensorProduct.inductionOn with
      | add _ _ hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, smash_add, hx, hy]
      | tmul b₁ b₂ =>
        simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply]
        let K : B ⊗[R] (H ⊗[R] H) →ₗ[R] SmashCoproduct R H B :=
          (toTensorLinearEquiv R H B).symm.toLinearMap ∘ₗ
            (_root_.TensorProduct.comm R B H).toLinearMap ∘ₗ
            _root_.TensorProduct.map (LinearMap.mulRight R b₂ ∘ₗ HopfAlgebra.antipode R)
              (LinearMap.mulLeft R (HopfAlgebra.antipode R h₁ * h₂) ∘ₗ
                LinearMap.mul' R H ∘ₗ (HopfAlgebra.antipode R).rTensor H)
        have hstep : ∀ u : B ⊗[R] H,
            LinearMap.mul' R (SmashCoproduct R H B)
              ((antipodeLinearMap (R := R) (H := H) (B := B)).rTensor (SmashCoproduct R H B)
                (smashComulAux (R := R) (H := H) (C := B)
                  ((h₁ ⊗ₜ[R] h₂) ⊗ₜ[R] (u ⊗ₜ[R] b₂)))) =
            K (_root_.TensorProduct.assoc R B H H
              ((TauCeti.Comodule.coact (R := R) (C := H) (M := B)).rTensor H u)) := fun u ↦ by
          induction u using _root_.TensorProduct.inductionOn with
          | add _ _ hx hy =>
            simp only [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add, map_add,
              hx, hy]
          | tmul b₀ g =>
            simp only [smashComulAux_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
              antipodeLinearMap_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              toTensorLinearEquiv_smash, LinearMap.lTensor_tmul]
            induction TauCeti.Comodule.coact (R := R) (C := H) b₀ using
                _root_.TensorProduct.inductionOn with
            | add _ _ hx hy =>
              simp only [_root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul, map_add,
                add_mul, hx, hy]
            | tmul _ _ =>
              simp only [smashAntipodeAux_tmul, smash_mul_smash, _root_.TensorProduct.assoc_tmul,
                K, LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.rTensor_tmul,
                LinearMap.mul'_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
                LinearEquiv.coe_toLinearMap, _root_.TensorProduct.comm_tmul,
                toTensorLinearEquiv_symm_tmul]
              rw [HopfAlgebra.antipode_mul_distrib, mul_mul_mul_comm]
        rw [hstep, TauCeti.Comodule.coassoc_apply]
        have hK : ∀ v : B ⊗[R] H,
            K ((Coalgebra.comul (R := R) (A := H)).lTensor B v) =
              ((toTensorLinearEquiv R H B).symm.toLinearMap ∘ₗ
                (_root_.TensorProduct.comm R B H).toLinearMap ∘ₗ
                _root_.TensorProduct.map (LinearMap.mulRight R b₂ ∘ₗ HopfAlgebra.antipode R)
                  (LinearMap.mulLeft R (HopfAlgebra.antipode R h₁ * h₂) ∘ₗ
                    Algebra.linearMap R H))
                ((Coalgebra.counit (R := R) (A := H)).lTensor B v) := fun v ↦ by
          induction v using _root_.TensorProduct.inductionOn with
          | add _ _ hx hy => simp only [map_add, hx, hy]
          | tmul _ _ => simp [K, HopfAlgebra.mul_antipode_rTensor_comul_apply]
        rw [hK, TauCeti.Comodule.lTensor_counit_coact]; simp
  rw [h1, HopfAlgebra.mul_antipode_rTensor_comul_apply,
    HopfAlgebra.mul_antipode_rTensor_comul_apply, counit_smash, algebraMap_apply,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    smash_smul, smul_smul, mul_comm]

private theorem mul_antipode_lTensor_comul_smash (h : H) (b : B) :
    LinearMap.mul' R (SmashCoproduct R H B)
        ((antipodeLinearMap (R := R) (H := H) (B := B)).lTensor (SmashCoproduct R H B)
          (Coalgebra.comul (R := R) (smash R h b))) =
      algebraMap R (SmashCoproduct R H B) (Coalgebra.counit (R := R) (smash R h b)) := by
  rw [comul_smash]
  let L : H ⊗[R] ((B ⊗[R] B) ⊗[R] H) →ₗ[R] SmashCoproduct R H B :=
    (toTensorLinearEquiv R H B).symm.toLinearMap ∘ₗ
      _root_.TensorProduct.map (LinearMap.mul' R H)
        (LinearMap.mul' R B ∘ₗ (HopfAlgebra.antipode R).lTensor B) ∘ₗ
      (_root_.TensorProduct.assoc R H H (B ⊗[R] B)).symm.toLinearMap ∘ₗ
      _root_.TensorProduct.map LinearMap.id
        ((_root_.TensorProduct.comm R (B ⊗[R] B) H).toLinearMap ∘ₗ
          (HopfAlgebra.antipode R).lTensor (B ⊗[R] B))
  have h1 : ∀ (hh : H ⊗[R] H) (cc : B ⊗[R] B),
      LinearMap.mul' R (SmashCoproduct R H B)
        ((antipodeLinearMap (R := R) (H := H) (B := B)).lTensor (SmashCoproduct R H B)
          (smashComulAux (R := R) (H := H) (C := B)
            (hh ⊗ₜ[R] ((TauCeti.Comodule.coact (R := R) (C := H) (M := B)).rTensor B cc)))) =
      L (LinearMap.mul' R H ((HopfAlgebra.antipode R).lTensor H hh) ⊗ₜ[R]
          TauCeti.Comodule.tensorCoact (R := R) (C := H) (M := B) (N := B) cc) := fun hh cc ↦ by
    induction hh using _root_.TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
    | tmul h₁ h₂ =>
      induction cc using _root_.TensorProduct.inductionOn with
      | add _ _ hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
      | tmul b₁ b₂ =>
        simp only [LinearMap.rTensor_tmul, TauCeti.Comodule.tensorCoact_tmul]
        induction TauCeti.Comodule.coact (R := R) (C := H) b₁ using
            _root_.TensorProduct.inductionOn with
        | add _ _ hx hy =>
          simp only [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add, map_add, hx, hy]
        | tmul b₁₀ g =>
          simp only [smashComulAux_tmul, LinearMap.lTensor_tmul, antipodeLinearMap_def,
            LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, toTensorLinearEquiv_smash,
            LinearMap.mul'_apply]
          induction TauCeti.Comodule.coact (R := R) (C := H) b₂ using
              _root_.TensorProduct.inductionOn with
          | add _ _ hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, mul_add, hx, hy]
          | tmul _ _ =>
            simp only [smashAntipodeAux_tmul, smash_mul_smash,
              TauCeti.Comodule.tensorCombine_tmul_tmul, L, LinearMap.comp_apply,
              _root_.TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.lTensor_tmul,
              LinearEquiv.coe_toLinearMap, _root_.TensorProduct.comm_tmul,
              _root_.TensorProduct.assoc_symm_tmul, LinearMap.mul'_apply,
              toTensorLinearEquiv_symm_tmul]
            rw [mul_assoc h₂ g, HopfAlgebra.antipode_mul_distrib, mul_assoc]
  rw [h1, HopfAlgebra.mul_antipode_lTensor_comul_apply, ComoduleCoalgebra.comul_coact_apply]
  have h2 : ∀ (h' : H) (u : B ⊗[R] H),
      L (h' ⊗ₜ[R] ((Coalgebra.comul (R := R) (A := B)).rTensor H u)) =
        ((toTensorLinearEquiv R H B).symm.toLinearMap ∘ₗ
          _root_.TensorProduct.map (LinearMap.mulLeft R h' ∘ₗ HopfAlgebra.antipode R)
            (Algebra.linearMap R B) ∘ₗ
          (_root_.TensorProduct.comm R R H).toLinearMap)
          ((Coalgebra.counit (R := R) (A := B)).rTensor H u) := fun h' u ↦ by
    induction u using _root_.TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
    | tmul _ _ => simp [L, HopfAlgebra.mul_antipode_lTensor_comul_apply]
  rw [h2, ComoduleCoalgebra.counit_coact_apply, counit_smash]
  simp [one_def, Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]

/-- **Molnar's smash Hopf algebra theorem**: when $H$ is a commutative $R$-Hopf algebra and $B$
is a (possibly noncommutative) $R$-Hopf algebra which is a right $H$-comodule bialgebra,
`Bialgebra.SmashCoproduct R H B` is an $R$-Hopf algebra with antipode
$S_{\ltimes}(h \ltimes b) = \sum S_H(h\, b_{(1)}) \ltimes S_B(b_{(0)})$. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (SmashCoproduct R H B) where
  toHopfAlgebraStruct := { antipode := antipodeLinearMap }
  mul_antipode_rTensor_comul := by exact linearMap_ext mul_antipode_rTensor_comul_smash
  mul_antipode_lTensor_comul := by exact linearMap_ext mul_antipode_lTensor_comul_smash

/-- Evaluation of the Hopf antipode on a pure smash tensor `smash R h b`. -/
theorem antipode_smash (h : H) (b : B) :
    HopfAlgebra.antipode R (smash R h b) =
      smashAntipodeAux (R := R) (H := H) (B := B)
        (h ⊗ₜ[R] TauCeti.Comodule.coact (R := R) (C := H) b) := rfl
@[simp, grind =] theorem antipode_smash_one (h : H) :
    HopfAlgebra.antipode R (smash R h (1 : B)) = smash R (HopfAlgebra.antipode R h) 1 := by
  rw [antipode_smash, TauCeti.ComoduleAlgebra.coact_one, Algebra.TensorProduct.one_def,
    smashAntipodeAux_tmul, mul_one, HopfAlgebra.antipode_one]
end HopfStructure

/-! ## Character semidirect product convolution law -/

section CharacterConvolution
variable {R H B A : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [Semiring B] [Bialgebra R B] [ComoduleBialgebra R H B] [CommSemiring A] [Algebra R A]

/-- The **coaction-twisted character** $\varphi_B \triangleleft \psi_H \colon B \to_R A$, defined
by $b \mapsto (\varphi_B \otimes \psi_H)(\rho(b)) = \sum \varphi_B(b_{(0)})\,\psi_H(b_{(1)})$. -/
noncomputable def coactTwist (φB : B →ₐ[R] A) (ψH : H →ₐ[R] A) : B →ₐ[R] A :=
  (Algebra.TensorProduct.lift φB ψH fun _ _ ↦ Commute.all _ _).comp
    (TauCeti.ComoduleAlgebra.coactAlgHom R H B)
theorem coactTwist_def (φB : B →ₐ[R] A) (ψH : H →ₐ[R] A) :
    coactTwist (R := R) (H := H) (B := B) φB ψH =
      (Algebra.TensorProduct.lift φB ψH fun _ _ ↦ Commute.all _ _).comp
        (TauCeti.ComoduleAlgebra.coactAlgHom R H B) := rfl
@[simp] theorem coactTwist_apply (φB : B →ₐ[R] A) (ψH : H →ₐ[R] A) (b : B) :
    coactTwist (R := R) (H := H) (B := B) φB ψH b =
      Algebra.TensorProduct.lift φB ψH (fun _ _ ↦ Commute.all _ _)
        (TauCeti.Comodule.coact (R := R) (C := H) b) := by simp [coactTwist]
@[simp] theorem coactTwist_one_right (φB : B →ₐ[R] A) :
    coactTwist (R := R) (H := H) (B := B) φB (1 : WithConv (H →ₐ[R] A)).ofConv = φB := by
  ext b; rw [coactTwist_apply]
  have h : ∀ u : B ⊗[R] H,
      Algebra.TensorProduct.lift φB (1 : WithConv (H →ₐ[R] A)).ofConv
          (fun _ _ ↦ Commute.all _ _) u =
        ((_root_.TensorProduct.rid R A).toLinearMap ∘ₗ φB.toLinearMap.rTensor R)
          ((Coalgebra.counit (R := R) (A := H)).lTensor B u) := fun u ↦ by
    induction u using _root_.TensorProduct.inductionOn with
    | tmul _ _ => simp [AlgHom.convOne_def, mul_comm, Algebra.smul_def]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  rw [h, TauCeti.Comodule.lTensor_counit_coact]; simp
@[simp] theorem coactTwist_one_left (ψH : H →ₐ[R] A) :
    coactTwist (R := R) (H := H) (B := B) (1 : WithConv (B →ₐ[R] A)).ofConv ψH =
      (1 : WithConv (B →ₐ[R] A)).ofConv := by
  ext b; rw [coactTwist_apply]
  have h : ∀ u : B ⊗[R] H,
      Algebra.TensorProduct.lift (1 : WithConv (B →ₐ[R] A)).ofConv ψH
          (fun _ _ ↦ Commute.all _ _) u =
        ((_root_.TensorProduct.lid R A).toLinearMap ∘ₗ ψH.toLinearMap.lTensor R)
          ((Coalgebra.counit (R := R) (A := B)).rTensor H u) := fun u ↦ by
    induction u using _root_.TensorProduct.inductionOn with
    | tmul _ _ => simp [AlgHom.convOne_def, Algebra.smul_def]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  rw [h, ComoduleCoalgebra.counit_coact_apply]; simp [AlgHom.convOne_def, Algebra.smul_def]

/-- Right action associativity:
$(\varphi_B \triangleleft \psi_1) \triangleleft \psi_2 =
  \varphi_B \triangleleft (\psi_1 * \psi_2)$. -/
theorem coactTwist_coactTwist (φB : B →ₐ[R] A) (ψ₁ ψ₂ : WithConv (H →ₐ[R] A)) :
    coactTwist (R := R) (H := H) (B := B)
        (coactTwist (R := R) (H := H) (B := B) φB ψ₁.ofConv) ψ₂.ofConv =
      coactTwist (R := R) (H := H) (B := B) φB (ψ₁ * ψ₂).ofConv := by
  ext b; rw [coactTwist_apply, coactTwist_apply]
  let T : B ⊗[R] (H ⊗[R] H) →ₗ[R] A :=
    (Algebra.TensorProduct.lift φB
      (Algebra.TensorProduct.lift ψ₁.ofConv ψ₂.ofConv fun _ _ ↦ Commute.all _ _)
      fun _ _ ↦ Commute.all _ _).toLinearMap
  have hL : ∀ u : B ⊗[R] H,
      Algebra.TensorProduct.lift (coactTwist (R := R) (H := H) (B := B) φB ψ₁.ofConv) ψ₂.ofConv
          (fun _ _ ↦ Commute.all _ _) u =
        T (_root_.TensorProduct.assoc R B H H
          ((TauCeti.Comodule.coact (R := R) (C := H) (M := B)).rTensor H u)) := fun u ↦ by
    induction u using _root_.TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | tmul b₀ _ =>
      simp only [Algebra.TensorProduct.lift_tmul, coactTwist_apply, LinearMap.rTensor_tmul]
      induction TauCeti.Comodule.coact (R := R) (C := H) b₀ using
          _root_.TensorProduct.inductionOn with
      | tmul _ _ => simp [T, mul_assoc]
      | add _ _ hx hy => simp only [map_add, add_mul, _root_.TensorProduct.add_tmul, hx, hy]
  have hR : ∀ u : B ⊗[R] H,
      Algebra.TensorProduct.lift φB (ψ₁ * ψ₂).ofConv (fun _ _ ↦ Commute.all _ _) u =
        T ((Coalgebra.comul (R := R) (A := H)).lTensor B u) := fun u ↦ by
    induction u using _root_.TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | tmul _ _ => simp [AlgHom.convMul_apply, T]
  rw [hL, TauCeti.Comodule.coassoc_apply, ← hR]

/-- Multiplicativity in the $B$-character argument:
$(\varphi_1 * \varphi_2) \triangleleft \psi =
  (\varphi_1 \triangleleft \psi) * (\varphi_2 \triangleleft \psi)$. -/
theorem coactTwist_convMul_left (φ₁ φ₂ : WithConv (B →ₐ[R] A)) (ψ : H →ₐ[R] A) :
    coactTwist (R := R) (H := H) (B := B) (φ₁ * φ₂).ofConv ψ =
      (WithConv.toConv (coactTwist (R := R) (H := H) (B := B) φ₁.ofConv ψ) *
        WithConv.toConv (coactTwist (R := R) (H := H) (B := B) φ₂.ofConv ψ)).ofConv := by
  ext b; rw [coactTwist_apply, AlgHom.convMul_apply]
  let T : (B ⊗[R] B) ⊗[R] H →ₗ[R] A :=
    (Algebra.TensorProduct.lift
      (Algebra.TensorProduct.lift φ₁.ofConv φ₂.ofConv fun _ _ ↦ Commute.all _ _) ψ
      fun _ _ ↦ Commute.all _ _).toLinearMap
  have hL : ∀ u : B ⊗[R] H,
      Algebra.TensorProduct.lift (φ₁ * φ₂).ofConv ψ (fun _ _ ↦ Commute.all _ _) u =
        T ((Coalgebra.comul (R := R) (A := B)).rTensor H u) := fun u ↦ by
    induction u using _root_.TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | tmul _ _ => simp [AlgHom.convMul_apply, T]
  have hR : ∀ w : B ⊗[R] B,
      Algebra.TensorProduct.lift
          (coactTwist (R := R) (H := H) (B := B) φ₁.ofConv ψ)
          (coactTwist (R := R) (H := H) (B := B) φ₂.ofConv ψ)
          (fun _ _ ↦ Commute.all _ _) w =
        T (TauCeti.Comodule.tensorCoact (R := R) (C := H) (M := B) (N := B) w) := fun w ↦ by
    induction w using _root_.TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | tmul b₁ b₂ =>
      simp only [Algebra.TensorProduct.lift_tmul, coactTwist_apply,
        TauCeti.Comodule.tensorCoact_tmul]
      induction TauCeti.Comodule.coact (R := R) (C := H) b₁ using
          _root_.TensorProduct.inductionOn with
      | add _ _ hx hy => simp only [map_add, add_mul, _root_.TensorProduct.add_tmul, hx, hy]
      | tmul _ _ =>
        induction TauCeti.Comodule.coact (R := R) (C := H) b₂ using
            _root_.TensorProduct.inductionOn with
        | add _ _ hx hy => simp only [map_add, mul_add, _root_.TensorProduct.tmul_add, hx, hy]
        | tmul _ _ =>
          simp only [Algebra.TensorProduct.lift_tmul, TauCeti.Comodule.tensorCombine_tmul_tmul, T,
            AlgHom.toLinearMap_apply, map_mul]
          exact mul_mul_mul_comm _ _ _ _
  rw [hL, ← ComoduleCoalgebra.comul_coact_apply, ← hR]

/-- Left-factor component of the convolution product: $(\varphi * \psi)_H = \varphi_H * \psi_H$. -/
theorem convMul_comp_includeLeftAlgHom (φ ψ : WithConv (SmashCoproduct R H B →ₐ[R] A)) :
    (φ * ψ).ofConv.comp (includeLeftAlgHom (R := R) (B := B)) =
      (WithConv.toConv (φ.ofConv.comp includeLeftAlgHom) *
        WithConv.toConv (ψ.ofConv.comp includeLeftAlgHom)).ofConv := by
  simpa using AlgHom.convMul_comp_bialgHom_distrib φ ψ (includeLeftBialgHom (R := R) (B := B))

/-- Right-factor component of the convolution product:
$(\varphi * \psi)_B = (\varphi_B \triangleleft \psi_H) * \psi_B$. -/
theorem convMul_comp_includeRightAlgHom (φ ψ : WithConv (SmashCoproduct R H B →ₐ[R] A)) :
    (φ * ψ).ofConv.comp (includeRightAlgHom (R := R) (H := H)) =
      (WithConv.toConv
          (coactTwist (R := R) (H := H) (B := B)
            (φ.ofConv.comp includeRightAlgHom) (ψ.ofConv.comp includeLeftAlgHom)) *
        WithConv.toConv (ψ.ofConv.comp includeRightAlgHom)).ofConv := by
  ext b
  simp only [AlgHom.comp_apply, includeRightAlgHom_apply, AlgHom.convMul_apply, comul_smash,
    Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  induction Coalgebra.comul (R := R) b using _root_.TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
  | tmul b₁ b₂ =>
    simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.lift_tmul, coactTwist_apply]
    induction TauCeti.Comodule.coact (R := R) (C := H) b₁ using
        _root_.TensorProduct.inductionOn with
    | add _ _ hx hy =>
      simp only [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add, map_add, add_mul,
        hx, hy]
    | tmul _ g =>
      simp only [smashComulAux_tmul, one_mul, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
        includeLeftAlgHom_apply, includeRightAlgHom_apply]
      rw [← includeLeftAlgHom_mul_includeRightAlgHom g b₂, map_mul, mul_assoc]; rfl

/-- **Semidirect product character convolution formula**: for any characters
$\varphi, \psi \in \mathrm{WithConv}(H \ltimes B \to_R A)$,
$(\varphi * \psi)(h \ltimes b) =
  (\varphi_H * \psi_H)(h) \cdot ((\varphi_B \triangleleft \psi_H) * \psi_B)(b)$. -/
theorem convMul_smash (φ ψ : WithConv (SmashCoproduct R H B →ₐ[R] A)) (h : H) (b : B) :
    (φ * ψ) (smash R h b) =
      (WithConv.toConv (φ.ofConv.comp includeLeftAlgHom) *
          WithConv.toConv (ψ.ofConv.comp includeLeftAlgHom)) h *
        (WithConv.toConv
            (coactTwist (R := R) (H := H) (B := B)
              (φ.ofConv.comp includeRightAlgHom) (ψ.ofConv.comp includeLeftAlgHom)) *
          WithConv.toConv (ψ.ofConv.comp includeRightAlgHom)) b := by
  have hsplit : (φ * ψ) (smash R h b) =
      (φ * ψ).ofConv (includeLeftAlgHom h) * (φ * ψ).ofConv (includeRightAlgHom b) := by
    change (φ * ψ).ofConv (smash R h b) = _
    rw [← includeLeftAlgHom_mul_includeRightAlgHom, map_mul]
  rw [hsplit]
  exact congrArg₂ (· * ·) (AlgHom.congr_fun (convMul_comp_includeLeftAlgHom φ ψ) h)
    (AlgHom.congr_fun (convMul_comp_includeRightAlgHom φ ψ) b)
end CharacterConvolution
end SmashCoproduct

/-! ## Nontrivial positive and negative witnesses -/

section Witnesses
private noncomputable def evalTwoChar : MonoidAlgebra ℚ (Multiplicative ℤ) →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ (Multiplicative ℤ)
    { toFun := fun m ↦ (2 : ℚ) ^ (Multiplicative.toAdd m)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [zpow_add₀ (show (2 : ℚ) ≠ 0 by norm_num)] }

/-- Positive `[Nontrivial]` witness for `ComoduleCoalgebra`, `ComoduleBialgebra`, and a nontrivial
Hopf algebra smash coproduct: $\mathbb{Q}[\mathbb{Z}] \ltimes \mathrm{Sym}_{\mathbb{Q}}(\mathbb{Q})$
with nontrivial group-like degree coaction $\iota(1) \mapsto \iota(1) \otimes t$. -/
theorem ComoduleCoalgebra.exists_nontrivial :
    ∃ (H B : Type) (_ : CommRing H) (_ : Nontrivial H) (_ : HopfAlgebra ℚ H)
      (_ : CommRing B) (_ : Nontrivial B) (_ : HopfAlgebra ℚ B)
      (hcb : ComoduleBialgebra ℚ H B),
      @Nontrivial (SmashCoproduct ℚ H B) ∧
        ∃ b : B, @TauCeti.Comodule.coact ℚ H B _ _ _ _ _ _ hcb.toComodule b ≠
          b ⊗ₜ[ℚ] (1 : H) := by
  let H := MonoidAlgebra ℚ (Multiplicative ℤ)
  let t : H := MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1
  let g : GroupLike ℚ H := ⟨t, MonoidAlgebra.isGroupLikeElem_single_one _⟩
  let : TauCeti.Comodule ℚ H ℚ := TauCeti.Comodule.groupLike (R := ℚ) (C := H) (M := ℚ) g
  let : ComoduleBialgebra ℚ H (SymmetricAlgebra ℚ ℚ) := ComoduleBialgebra.symmetricAlgebra ℚ H ℚ
  have hB_nontriv : Nontrivial (SymmetricAlgebra ℚ ℚ) :=
    ⟨⟨0, 1, fun h01 ↦ by
      have h := congrArg (Coalgebra.counit (R := ℚ) (A := SymmetricAlgebra ℚ ℚ)) h01; simp at h⟩⟩
  refine ⟨H, SymmetricAlgebra ℚ ℚ, inferInstance, inferInstance, inferInstance,
    inferInstance, hB_nontriv, inferInstance, inferInstance,
    (SmashCoproduct.includeLeftBialgHom_injective (R := ℚ) (H := H)
      (B := SymmetricAlgebra ℚ ℚ)).nontrivial, SymmetricAlgebra.ι ℚ ℚ 1, ?_⟩
  intro heq
  have h1 : TauCeti.Comodule.coact (R := ℚ) (C := H) (SymmetricAlgebra.ι ℚ ℚ 1) =
      SymmetricAlgebra.ι ℚ ℚ 1 ⊗ₜ[ℚ] t := by
    rw [ComoduleBialgebra.symmetricAlgebra_coact]
    simp [TauCeti.Comodule.symmetricAlgebraCoact_ι, g]
  rw [h1] at heq
  let eval : SymmetricAlgebra ℚ ℚ ⊗[ℚ] H →ₗ[ℚ] H :=
    (_root_.TensorProduct.lid ℚ H).toLinearMap ∘ₗ
      (SymmetricAlgebra.lift (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).toLinearMap.rTensor H
  have hχ := congrArg (evalTwoChar ∘ eval) heq
  simp [eval, evalTwoChar, t, MonoidAlgebra.lift_single] at hχ

/-- Negative `[Nontrivial]` witness for `ComoduleCoalgebra`: the regular right comodule algebra
$H = \mathbb{Q}[\mathbb{Z}]$ over itself fails `ComoduleCoalgebra ℚ H H` because its counit is not
$H$-colinear. -/
theorem ComoduleCoalgebra.exists_not_comoduleCoalgebra :
    ∃ (H : Type) (_ : CommRing H) (_ : Nontrivial H) (_ : HopfAlgebra ℚ H)
      (hca : TauCeti.ComoduleAlgebra ℚ H H),
      ¬ @ComoduleCoalgebra ℚ H H _ _ _ _ _ _ hca.toComodule := by
  let H := MonoidAlgebra ℚ (Multiplicative ℤ)
  refine ⟨H, inferInstance, inferInstance, inferInstance, TauCeti.ComoduleAlgebra.instSelf ℚ H,
    fun hcc ↦ ?_⟩
  let x : H := MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1
  have hcou := @ComoduleCoalgebra.lid_counit_coact ℚ H H _ _ _ _ _ _ _ hcc x
  change _root_.TensorProduct.lid ℚ H
      ((Coalgebra.counit (R := ℚ) (A := H)).rTensor H (Coalgebra.comul (R := ℚ) x)) =
    Coalgebra.counit (R := ℚ) x • (1 : H) at hcou
  rw [Coalgebra.rTensor_counit_comul, _root_.TensorProduct.lid_tmul, one_smul] at hcou
  have hχ := congrArg evalTwoChar hcou
  simp [evalTwoChar, x, H, MonoidAlgebra.lift_single] at hχ
end Witnesses
end Bialgebra
