module

public import PaperLib.Algebra.Bialgebra.SkewPairing
public import PaperLib.Algebra.HopfAlgebra.PartialAction.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Functoriality

import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Partial Coactions and Finite Projective Action–Coaction Duality

This module develops partial right coactions, symmetric partial right coactions, and global right
coactions of a $k$-bialgebra $H$ on a $k$-algebra $A$, their bridge with `TauCeti.ComoduleAlgebra`,
pushforward along bialgebra homomorphisms, dual bialgebra pairings, finite projective
action–coaction duality via `TauCeti.ConvolutionDual`, and self-dual transport along bialgebra
isomorphisms $H \simeq_{\mathrm{bialg}} H^*$.

## Main declarations

- `Bialgebra.IsPartialCoaction`, `Bialgebra.IsSymmetricPartialCoaction`,
  `Bialgebra.IsGlobalCoaction`, `Bialgebra.trivialCoaction`,
  `Bialgebra.IsGlobalCoaction.toComoduleAlgebra`, `Bialgebra.IsPartialCoaction.compBialgHom`:
  partial/symmetric/global right coactions, `ComoduleAlgebra` bridge, and pushforward functoriality.
- `Bialgebra.IsDualBialgPairing`, `Bialgebra.partialActionOfPairing`, `Bialgebra.evalDualPairing`:
  dual bialgebra pairings and induced partial actions.
- `Bialgebra.partialActionOfCoaction`, `Bialgebra.coactionOfPartialAction`,
  `Bialgebra.coactionEquivDualAction`, `Bialgebra.coactionDualOfPartialAction`,
  `Bialgebra.actionEquivDualCoaction`, `Bialgebra.isPartialCoaction_iff_isPartialAction_dual`,
  `Bialgebra.isPartialAction_iff_isPartialCoaction_dual`,
  `Bialgebra.partialActionOfCoaction_compBialgHom`: finite projective duality and naturality.
- `Bialgebra.actionOfCoactionEquiv`, `Bialgebra.coactionOfActionEquiv`,
  `Bialgebra.actionOfCoactionEquiv_compBialgHom`, `Bialgebra.zmod2RatPartialCoaction`,
  `Bialgebra.isPartialCoaction_coactionDual_upperTriangular`: self-dual transport and witnesses.
-/

@[expose] public section

open scoped Coalgebra TensorProduct

namespace Bialgebra

section PartialCoactions

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A]

/-- A $k$-linear map $\rho : A \to_k A \otimes_k H$ is a **partial right coaction** of the
$k$-bialgebra $H$ on the $k$-algebra $A$ if:
- (PC.1) $(\mathrm{id}_A \otimes \varepsilon) \circ \rho = (a \mapsto a \otimes 1_k)$,
- (PC.2) $\rho(ab) = \rho(a)\,\rho(b)$, and
- (PC.3) $(\rho \otimes \mathrm{id}_H)(\rho(a)) = (\rho(1) \otimes 1_H)\,
  \mathrm{assoc}^{-1}((\mathrm{id}_A \otimes \Delta)(\rho(a)))$. -/
structure IsPartialCoaction (ρ : A →ₗ[k] A ⊗[k] H) : Prop where
  /-- Right counitality (PC.1). -/
  counit_coact :
    (Coalgebra.counit (R := k) (A := H)).lTensor A ∘ₗ ρ = (_root_.TensorProduct.mk k A k).flip 1
  /-- Multiplicativity (PC.2). -/
  coact_mul : ∀ a b : A, ρ (a * b) = ρ a * ρ b
  /-- Partial coassociativity (PC.3). -/
  coassoc_partial : ∀ a : A,
    ρ.rTensor H (ρ a) =
      (ρ 1 ⊗ₜ[k] (1 : H)) *
        (_root_.TensorProduct.assoc k A H H).symm
          ((Coalgebra.comul (R := k) (A := H)).lTensor A (ρ a))

/-- Propositional unfolding of `Bialgebra.IsPartialCoaction`. -/
theorem isPartialCoaction_def (ρ : A →ₗ[k] A ⊗[k] H) :
    IsPartialCoaction ρ =
      (((Coalgebra.counit (R := k) (A := H)).lTensor A ∘ₗ ρ =
          (_root_.TensorProduct.mk k A k).flip 1) ∧
        (∀ a b : A, ρ (a * b) = ρ a * ρ b) ∧
        (∀ a : A, ρ.rTensor H (ρ a) = (ρ 1 ⊗ₜ[k] (1 : H)) *
          (_root_.TensorProduct.assoc k A H H).symm
            ((Coalgebra.comul (R := k) (A := H)).lTensor A (ρ a)))) :=
  propext ⟨fun h ↦ ⟨h.counit_coact, h.coact_mul, h.coassoc_partial⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Characterization of `Bialgebra.IsPartialCoaction` by its three defining axioms. -/
@[grind =]
theorem isPartialCoaction_iff (ρ : A →ₗ[k] A ⊗[k] H) :
    IsPartialCoaction ρ ↔
      ((Coalgebra.counit (R := k) (A := H)).lTensor A ∘ₗ ρ =
        (_root_.TensorProduct.mk k A k).flip 1) ∧
      (∀ a b : A, ρ (a * b) = ρ a * ρ b) ∧
      (∀ a : A, ρ.rTensor H (ρ a) = (ρ 1 ⊗ₜ[k] (1 : H)) *
        (_root_.TensorProduct.assoc k A H H).symm
          ((Coalgebra.comul (R := k) (A := H)).lTensor A (ρ a))) :=
  ⟨fun h ↦ ⟨h.counit_coact, h.coact_mul, h.coassoc_partial⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- A partial right coaction $\rho : A \to_k A \otimes_k H$ is **symmetric** if in addition
$(\rho \otimes \mathrm{id}_H)(\rho(a)) =
\mathrm{assoc}^{-1}((\mathrm{id}_A \otimes \Delta)(\rho(a)))\,(\rho(1) \otimes 1_H)$. -/
structure IsSymmetricPartialCoaction (ρ : A →ₗ[k] A ⊗[k] H) : Prop extends
    IsPartialCoaction ρ where
  /-- Symmetry axiom (PC.S). -/
  coassoc_partial_symm : ∀ a : A, ρ.rTensor H (ρ a) =
    (_root_.TensorProduct.assoc k A H H).symm
      ((Coalgebra.comul (R := k) (A := H)).lTensor A (ρ a)) * (ρ 1 ⊗ₜ[k] (1 : H))

/-- Propositional unfolding of `Bialgebra.IsSymmetricPartialCoaction`. -/
theorem isSymmetricPartialCoaction_def (ρ : A →ₗ[k] A ⊗[k] H) :
    IsSymmetricPartialCoaction ρ =
      (IsPartialCoaction ρ ∧ ∀ a : A, ρ.rTensor H (ρ a) =
        (_root_.TensorProduct.assoc k A H H).symm
          ((Coalgebra.comul (R := k) (A := H)).lTensor A (ρ a)) * (ρ 1 ⊗ₜ[k] (1 : H))) :=
  propext ⟨fun h ↦ ⟨h.toIsPartialCoaction, h.coassoc_partial_symm⟩,
    fun ⟨h₁, h₂⟩ ↦ { h₁ with coassoc_partial_symm := h₂ }⟩

/-- Characterization of `Bialgebra.IsSymmetricPartialCoaction` as a partial coaction satisfying
(PC.S). -/
@[grind =]
theorem isSymmetricPartialCoaction_iff (ρ : A →ₗ[k] A ⊗[k] H) :
    IsSymmetricPartialCoaction ρ ↔
      IsPartialCoaction ρ ∧ ∀ a : A, ρ.rTensor H (ρ a) =
        (_root_.TensorProduct.assoc k A H H).symm
          ((Coalgebra.comul (R := k) (A := H)).lTensor A (ρ a)) * (ρ 1 ⊗ₜ[k] (1 : H)) :=
  ⟨fun h ↦ ⟨h.toIsPartialCoaction, h.coassoc_partial_symm⟩,
    fun ⟨h₁, h₂⟩ ↦ { h₁ with coassoc_partial_symm := h₂ }⟩

/-- A $k$-linear map $\rho : A \to_k A \otimes_k H$ is a **global right coaction** (equivalently
a right $H$-comodule algebra structure on $A$) if it is counital, unital, multiplicative, and
coassociative. -/
structure IsGlobalCoaction (ρ : A →ₗ[k] A ⊗[k] H) : Prop where
  /-- Right counitality. -/
  counit_coact :
    (Coalgebra.counit (R := k) (A := H)).lTensor A ∘ₗ ρ = (_root_.TensorProduct.mk k A k).flip 1
  /-- Unitality: `ρ 1 = 1`. -/
  coact_one : ρ 1 = 1
  /-- Multiplicativity: `ρ (a * b) = ρ a * ρ b`. -/
  coact_mul : ∀ a b : A, ρ (a * b) = ρ a * ρ b
  /-- Coassociativity. -/
  coassoc :
    (_root_.TensorProduct.assoc k A H H).toLinearMap ∘ₗ ρ.rTensor H ∘ₗ ρ =
      (Coalgebra.comul (R := k) (A := H)).lTensor A ∘ₗ ρ

/-- Propositional unfolding of `Bialgebra.IsGlobalCoaction`. -/
theorem isGlobalCoaction_def (ρ : A →ₗ[k] A ⊗[k] H) :
    IsGlobalCoaction ρ =
      (((Coalgebra.counit (R := k) (A := H)).lTensor A ∘ₗ ρ =
          (_root_.TensorProduct.mk k A k).flip 1) ∧
        (ρ 1 = 1) ∧ (∀ a b : A, ρ (a * b) = ρ a * ρ b) ∧
        ((_root_.TensorProduct.assoc k A H H).toLinearMap ∘ₗ ρ.rTensor H ∘ₗ ρ =
          (Coalgebra.comul (R := k) (A := H)).lTensor A ∘ₗ ρ)) :=
  propext ⟨fun h ↦ ⟨h.counit_coact, h.coact_one, h.coact_mul, h.coassoc⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Characterization of `Bialgebra.IsGlobalCoaction` by its four defining axioms. -/
@[grind =]
theorem isGlobalCoaction_iff (ρ : A →ₗ[k] A ⊗[k] H) :
    IsGlobalCoaction ρ ↔
      ((Coalgebra.counit (R := k) (A := H)).lTensor A ∘ₗ ρ =
        (_root_.TensorProduct.mk k A k).flip 1) ∧
      (ρ 1 = 1) ∧ (∀ a b : A, ρ (a * b) = ρ a * ρ b) ∧
      ((_root_.TensorProduct.assoc k A H H).toLinearMap ∘ₗ ρ.rTensor H ∘ₗ ρ =
        (Coalgebra.comul (R := k) (A := H)).lTensor A ∘ₗ ρ) :=
  ⟨fun h ↦ ⟨h.counit_coact, h.coact_one, h.coact_mul, h.coassoc⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Pointwise counitality of a partial coaction: `(id ⊗ ε)(ρ a) = a ⊗ₜ 1`. -/
theorem IsPartialCoaction.lTensor_counit_coact {ρ : A →ₗ[k] A ⊗[k] H}
    (hρ : IsPartialCoaction ρ) (a : A) :
    (Coalgebra.counit (R := k) (A := H)).lTensor A (ρ a) = a ⊗ₜ[k] (1 : k) :=
  LinearMap.congr_fun hρ.counit_coact a

/-- Contracting a partial coaction against the counit recovers the identity on $A$. -/
@[simp]
theorem IsPartialCoaction.tensorComponent_counit {ρ : A →ₗ[k] A ⊗[k] H}
    (hρ : IsPartialCoaction ρ) (a : A) :
    LinearMap.tensorComponent (Coalgebra.counit (R := k) (A := H)) (ρ a) = a := by
  rw [LinearMap.tensorComponent_def, LinearMap.comp_apply, hρ.lTensor_counit_coact,
    LinearEquiv.coe_coe, _root_.TensorProduct.rid_tmul, one_smul]

/-- Every partial right coaction is injective. -/
theorem IsPartialCoaction.injective {ρ : A →ₗ[k] A ⊗[k] H} (hρ : IsPartialCoaction ρ) :
    Function.Injective ρ := fun a b h ↦ by
  simpa [hρ.tensorComponent_counit] using
    congrArg (LinearMap.tensorComponent (Coalgebra.counit (R := k) (A := H))) h

/-- For any partial right coaction $\rho$, the element $\rho(1)$ is idempotent in
$A \otimes_k H$. -/
theorem IsPartialCoaction.isIdempotentElem_coact_one {ρ : A →ₗ[k] A ⊗[k] H}
    (hρ : IsPartialCoaction ρ) : IsIdempotentElem (ρ 1) := by
  change ρ 1 * ρ 1 = ρ 1
  rw [← hρ.coact_mul, mul_one]

/-- Every global right coaction is a symmetric partial right coaction. -/
theorem IsGlobalCoaction.isSymmetricPartialCoaction {ρ : A →ₗ[k] A ⊗[k] H}
    (hρ : IsGlobalCoaction ρ) : IsSymmetricPartialCoaction ρ where
  counit_coact := hρ.counit_coact
  coact_mul := hρ.coact_mul
  coassoc_partial a := by
    rw [hρ.coact_one, ← Algebra.TensorProduct.one_def, one_mul]
    have h := LinearMap.congr_fun hρ.coassoc a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    rw [← h, LinearEquiv.symm_apply_apply]
  coassoc_partial_symm a := by
    rw [hρ.coact_one, ← Algebra.TensorProduct.one_def, mul_one]
    have h := LinearMap.congr_fun hρ.coassoc a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    rw [← h, LinearEquiv.symm_apply_apply]

/-- A $k$-linear map $\rho : A \to_k A \otimes_k H$ is a global right coaction if and only if it is
a partial right coaction satisfying $\rho(1) = 1$. -/
theorem isGlobalCoaction_iff_isPartialCoaction_and_coact_one (ρ : A →ₗ[k] A ⊗[k] H) :
    IsGlobalCoaction ρ ↔ IsPartialCoaction ρ ∧ ρ 1 = 1 := by
  refine ⟨fun h ↦ ⟨h.isSymmetricPartialCoaction.toIsPartialCoaction, h.coact_one⟩,
    fun ⟨hρ, h1⟩ ↦ ⟨hρ.counit_coact, h1, hρ.coact_mul, LinearMap.ext fun a ↦ ?_⟩⟩
  have h := hρ.coassoc_partial a
  rw [h1, ← Algebra.TensorProduct.one_def, one_mul] at h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h, LinearEquiv.apply_symm_apply]

variable (k H A) in
/-- The **trivial global right coaction** $a \mapsto a \otimes 1_H$ of a $k$-bialgebra $H$ on a
$k$-algebra $A$. -/
noncomputable def trivialCoaction : A →ₗ[k] A ⊗[k] H :=
  (Algebra.TensorProduct.includeLeft (R := k) (A := A) (B := H)).toLinearMap

/-- Definitional characterization of `Bialgebra.trivialCoaction`. -/
theorem trivialCoaction_def :
    trivialCoaction k H A =
      (Algebra.TensorProduct.includeLeft (R := k) (A := A) (B := H)).toLinearMap := rfl

/-- Evaluating `Bialgebra.trivialCoaction` at `a` produces `a ⊗ₜ 1`. -/
@[simp, grind =]
theorem trivialCoaction_apply (a : A) : trivialCoaction k H A a = a ⊗ₜ[k] (1 : H) := rfl

/-- The trivial coaction is a global right coaction of $H$ on $A$. -/
theorem isGlobalCoaction_trivialCoaction : IsGlobalCoaction (trivialCoaction k H A) where
  counit_coact := LinearMap.ext fun a ↦ by simp
  coact_one := by simp [Algebra.TensorProduct.one_def]
  coact_mul a b := by simp
  coassoc := LinearMap.ext fun a ↦ by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]

section ComoduleAlgebraBridge

/-- The coaction of any `TauCeti.ComoduleAlgebra k H A` is a global right coaction. -/
theorem isGlobalCoaction_comoduleAlgebra_coact [TauCeti.ComoduleAlgebra k H A] :
    IsGlobalCoaction (TauCeti.Comodule.coact (R := k) (C := H) (M := A)) where
  counit_coact := TauCeti.Comodule.lTensor_counit_comp_coact
  coact_one := TauCeti.ComoduleAlgebra.coact_one
  coact_mul := TauCeti.ComoduleAlgebra.coact_mul
  coassoc := TauCeti.Comodule.coassoc

/-- The right `TauCeti.Comodule` structure induced by a global right coaction. -/
@[implicit_reducible]
def IsGlobalCoaction.toComodule {ρ : A →ₗ[k] A ⊗[k] H} (hρ : IsGlobalCoaction ρ) :
    TauCeti.Comodule k H A where
  coact := ρ
  coassoc := hρ.coassoc
  lTensor_counit_comp_coact := hρ.counit_coact

/-- The coaction of `hρ.toComodule` is `ρ`. -/
@[simp]
theorem IsGlobalCoaction.toComodule_coact {ρ : A →ₗ[k] A ⊗[k] H} (hρ : IsGlobalCoaction ρ) :
    hρ.toComodule.coact = ρ := rfl

/-- The `TauCeti.ComoduleAlgebra` structure induced by a global right coaction. -/
@[implicit_reducible]
def IsGlobalCoaction.toComoduleAlgebra {ρ : A →ₗ[k] A ⊗[k] H} (hρ : IsGlobalCoaction ρ) :
    TauCeti.ComoduleAlgebra k H A where
  toComodule := hρ.toComodule
  coact_one := hρ.coact_one
  coact_mul := hρ.coact_mul

/-- The coaction of `hρ.toComoduleAlgebra` is `ρ`. -/
@[simp]
theorem IsGlobalCoaction.toComoduleAlgebra_coact {ρ : A →ₗ[k] A ⊗[k] H} (hρ : IsGlobalCoaction ρ) :
    hρ.toComoduleAlgebra.coact = ρ := rfl

end ComoduleAlgebraBridge

section Pushforward

variable {H' : Type*} [Semiring H'] [Bialgebra k H']

private lemma lTensor_bialgHom_eq_algMap (π : H →ₐc[k] H') :
    (π : H →ₗ[k] H').lTensor A =
      (Algebra.TensorProduct.map (AlgHom.id k A) (π : H →ₐ[k] H')).toLinearMap :=
  _root_.TensorProduct.ext' fun _ _ ↦ rfl

private lemma pushforward_triple_map (π : H →ₐc[k] H') (ρ : A →ₗ[k] A ⊗[k] H) :
    let Φ : (A ⊗[k] H) ⊗[k] H →ₐ[k] (A ⊗[k] H') ⊗[k] H' :=
      Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) (π : H →ₐ[k] H'))
        (π : H →ₐ[k] H')
    (∀ z : A ⊗[k] H,
      Φ (ρ.rTensor H z) = ((π : H →ₗ[k] H').lTensor A ∘ₗ ρ).rTensor H'
        ((π : H →ₗ[k] H').lTensor A z)) ∧
    (∀ z : A ⊗[k] H,
      Φ ((_root_.TensorProduct.assoc k A H H).symm
          ((Coalgebra.comul (R := k) (A := H)).lTensor A z)) =
        (_root_.TensorProduct.assoc k A H' H').symm
          ((Coalgebra.comul (R := k) (A := H')).lTensor A ((π : H →ₗ[k] H').lTensor A z))) ∧
    Φ (ρ 1 ⊗ₜ[k] (1 : H)) = (((π : H →ₗ[k] H').lTensor A ∘ₗ ρ) 1) ⊗ₜ[k] (1 : H') := by
  intro Φ
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, ?_⟩
  · induction z using _root_.TensorProduct.inductionOn with
    | tmul a h =>
      rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
        LinearMap.comp_apply]
      change Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) (π : H →ₐ[k] H'))
        (π : H →ₐ[k] H') (ρ a ⊗ₜ[k] h) = _
      rw [Algebra.TensorProduct.map_tmul]
      exact congrArg (· ⊗ₜ[k] (π : H →ₐ[k] H') h)
        (LinearMap.congr_fun (lTensor_bialgHom_eq_algMap (A := A) π) (ρ a)).symm
    | add x y hx hy => simp [hx, hy]
  · induction z using _root_.TensorProduct.inductionOn with
    | tmul a h =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
      have hcom : Coalgebra.comul (R := k) ((π : H →ₗ[k] H') h) =
          _root_.TensorProduct.map (π : H →ₗ[k] H') (π : H →ₗ[k] H') (Coalgebra.comul h) :=
        (CoalgHomClass.map_comp_comul_apply (R := k) π h).symm
      rw [hcom]
      generalize Coalgebra.comul (R := k) h = w
      induction w using _root_.TensorProduct.inductionOn with
      | tmul h₁ h₂ =>
        rw [_root_.TensorProduct.map_tmul, _root_.TensorProduct.assoc_symm_tmul,
          _root_.TensorProduct.assoc_symm_tmul]
        change Algebra.TensorProduct.map
          (Algebra.TensorProduct.map (AlgHom.id k A) (π : H →ₐ[k] H')) (π : H →ₐ[k] H')
          ((a ⊗ₜ[k] h₁) ⊗ₜ[k] h₂) = _
        simp [Algebra.TensorProduct.map_tmul]
      | add w₁ w₂ hw₁ hw₂ => simp only [_root_.TensorProduct.tmul_add, map_add, hw₁, hw₂]
    | add x y hx hy => simp [hx, hy]
  · change Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) (π : H →ₐ[k] H'))
      (π : H →ₐ[k] H') (ρ 1 ⊗ₜ[k] (1 : H)) = _
    rw [Algebra.TensorProduct.map_tmul, map_one (π : H →ₐ[k] H'), LinearMap.comp_apply]
    have hl1 := (LinearMap.congr_fun (lTensor_bialgHom_eq_algMap (A := A) π) (ρ 1)).symm
    exact congrArg (· ⊗ₜ[k] (1 : H')) hl1

/-- Pushforward of a partial right coaction along a bialgebra homomorphism
$\pi : H \to_{\mathrm{bialg}} H'$. -/
theorem IsPartialCoaction.compBialgHom {ρ : A →ₗ[k] A ⊗[k] H} (hρ : IsPartialCoaction ρ)
    (π : H →ₐc[k] H') : IsPartialCoaction ((π : H →ₗ[k] H').lTensor A ∘ₗ ρ) where
  counit_coact := by
    rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, CoalgHomClass.counit_comp (R := k) π,
      hρ.counit_coact]
  coact_mul a b := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hρ.coact_mul,
      lTensor_bialgHom_eq_algMap π]
    exact map_mul (Algebra.TensorProduct.map (AlgHom.id k A) (π : H →ₐ[k] H')) (ρ a) (ρ b)
  coassoc_partial a := by
    obtain ⟨hL, hR, h1⟩ := pushforward_triple_map (A := A) π ρ
    have h := congrArg (Algebra.TensorProduct.map
      (Algebra.TensorProduct.map (AlgHom.id k A) (π : H →ₐ[k] H')) (π : H →ₐ[k] H'))
      (hρ.coassoc_partial a)
    rw [map_mul, hL (ρ a), hR (ρ a), h1] at h
    exact h

/-- Pushforward of a symmetric partial right coaction along a bialgebra homomorphism. -/
theorem IsSymmetricPartialCoaction.compBialgHom {ρ : A →ₗ[k] A ⊗[k] H}
    (hρ : IsSymmetricPartialCoaction ρ) (π : H →ₐc[k] H') :
    IsSymmetricPartialCoaction ((π : H →ₗ[k] H').lTensor A ∘ₗ ρ) where
  __ := hρ.toIsPartialCoaction.compBialgHom π
  coassoc_partial_symm a := by
    obtain ⟨hL, hR, h1⟩ := pushforward_triple_map (A := A) π ρ
    have h := congrArg (Algebra.TensorProduct.map
      (Algebra.TensorProduct.map (AlgHom.id k A) (π : H →ₐ[k] H')) (π : H →ₐ[k] H'))
      (hρ.coassoc_partial_symm a)
    rw [map_mul, hL (ρ a), hR (ρ a), h1] at h
    exact h

/-- Pushforward of a global right coaction along a bialgebra homomorphism. -/
theorem IsGlobalCoaction.compBialgHom {ρ : A →ₗ[k] A ⊗[k] H} (hρ : IsGlobalCoaction ρ)
    (π : H →ₐc[k] H') : IsGlobalCoaction ((π : H →ₗ[k] H').lTensor A ∘ₗ ρ) := by
  rw [isGlobalCoaction_iff_isPartialCoaction_and_coact_one]
  refine ⟨hρ.isSymmetricPartialCoaction.toIsPartialCoaction.compBialgHom π, ?_⟩
  rw [LinearMap.comp_apply, hρ.coact_one, lTensor_bialgHom_eq_algMap π]
  exact map_one (Algebra.TensorProduct.map (AlgHom.id k A) (π : H →ₐ[k] H'))

private lemma lTensor_bialgEquiv_symm (ρ : A →ₗ[k] A ⊗[k] H) (e : H ≃ₐc[k] H') :
    ((e.symm : H' →ₐc[k] H) : H' →ₗ[k] H).lTensor A ∘ₗ
      (((e : H →ₐc[k] H') : H →ₗ[k] H').lTensor A ∘ₗ ρ) = ρ := by
  rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp]
  have hid : ((e.symm : H' →ₐc[k] H) : H' →ₗ[k] H) ∘ₗ ((e : H →ₐc[k] H') : H →ₗ[k] H') =
      LinearMap.id := LinearMap.ext fun x ↦ by
    change e.symm (e x) = x; exact BialgEquiv.symm_apply_apply e x
  rw [hid, LinearMap.lTensor_id, LinearMap.id_comp]

/-- Partial right coactions are invariant under pushforward along a bialgebra isomorphism. -/
theorem isPartialCoaction_compBialgEquiv_iff {ρ : A →ₗ[k] A ⊗[k] H} (e : H ≃ₐc[k] H') :
    IsPartialCoaction (((e : H →ₐc[k] H') : H →ₗ[k] H').lTensor A ∘ₗ ρ) ↔ IsPartialCoaction ρ :=
  ⟨fun h ↦ lTensor_bialgEquiv_symm ρ e ▸ h.compBialgHom (e.symm : H' →ₐc[k] H),
    fun h ↦ h.compBialgHom (e : H →ₐc[k] H')⟩

/-- Symmetric partial coactions are invariant under pushforward along a bialgebra isomorphism. -/
theorem isSymmetricPartialCoaction_compBialgEquiv_iff {ρ : A →ₗ[k] A ⊗[k] H} (e : H ≃ₐc[k] H') :
    IsSymmetricPartialCoaction (((e : H →ₐc[k] H') : H →ₗ[k] H').lTensor A ∘ₗ ρ) ↔
      IsSymmetricPartialCoaction ρ :=
  ⟨fun h ↦ lTensor_bialgEquiv_symm ρ e ▸ h.compBialgHom (e.symm : H' →ₐc[k] H),
    fun h ↦ h.compBialgHom (e : H →ₐc[k] H')⟩

/-- Global right coactions are invariant under pushforward along a bialgebra isomorphism. -/
theorem isGlobalCoaction_compBialgEquiv_iff {ρ : A →ₗ[k] A ⊗[k] H} (e : H ≃ₐc[k] H') :
    IsGlobalCoaction (((e : H →ₐc[k] H') : H →ₗ[k] H').lTensor A ∘ₗ ρ) ↔ IsGlobalCoaction ρ :=
  ⟨fun h ↦ lTensor_bialgEquiv_symm ρ e ▸ h.compBialgHom (e.symm : H' →ₐc[k] H),
    fun h ↦ h.compBialgHom (e : H →ₐc[k] H')⟩

end Pushforward

end PartialCoactions

section DualPairings

variable {k K H A : Type*} [CommSemiring k] [Semiring K] [Bialgebra k K]
  [Semiring H] [Bialgebra k H] [Semiring A] [Algebra k A]

/-- A $k$-bilinear map $P : K \to_k H \to_k k$ between two $k$-bialgebras $K$ and $H$ is a
**dual bialgebra pairing** if multiplication in $H$ is dual to $\Delta_K$, multiplication in $K$
is dual to $\Delta_H$, and units are dual to counits. -/
structure IsDualBialgPairing (P : K →ₗ[k] H →ₗ[k] k) : Prop where
  /-- Right multiplication–comultiplication duality:
  $P(x, h_1 h_2) = (P \otimes P)(\Delta_K(x), h_1 \otimes h_2)$. -/
  pair_mul_right (x : K) (h₁ h₂ : H) :
    P x (h₁ * h₂) = tensorPairing P P (Coalgebra.comul x) (h₁ ⊗ₜ[k] h₂)
  /-- Left multiplication–comultiplication duality:
  $P(x_1 x_2, h) = (P \otimes P)(x_1 \otimes x_2, \Delta_H(h))$. -/
  pair_mul_left (x₁ x₂ : K) (h : H) :
    P (x₁ * x₂) h = tensorPairing P P (x₁ ⊗ₜ[k] x₂) (Coalgebra.comul h)
  /-- Left unit–counit duality: $P(1_K, h) = \varepsilon_H(h)$. -/
  pair_one_left (h : H) : P 1 h = Coalgebra.counit (R := k) h
  /-- Right unit–counit duality: $P(x, 1_H) = \varepsilon_K(x)$. -/
  pair_one_right (x : K) : P x 1 = Coalgebra.counit (R := k) x

/-- Propositional unfolding of `Bialgebra.IsDualBialgPairing`. -/
theorem isDualBialgPairing_def (P : K →ₗ[k] H →ₗ[k] k) :
    IsDualBialgPairing P =
      ((∀ (x : K) (h₁ h₂ : H),
          P x (h₁ * h₂) = tensorPairing P P (Coalgebra.comul x) (h₁ ⊗ₜ[k] h₂)) ∧
        (∀ (x₁ x₂ : K) (h : H),
          P (x₁ * x₂) h = tensorPairing P P (x₁ ⊗ₜ[k] x₂) (Coalgebra.comul h)) ∧
        (∀ h : H, P 1 h = Coalgebra.counit (R := k) h) ∧
        (∀ x : K, P x 1 = Coalgebra.counit (R := k) x)) :=
  propext ⟨fun h ↦ ⟨h.pair_mul_right, h.pair_mul_left, h.pair_one_left, h.pair_one_right⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Characterization of `Bialgebra.IsDualBialgPairing` by its four defining identities. -/
@[grind =]
theorem isDualBialgPairing_iff (P : K →ₗ[k] H →ₗ[k] k) :
    IsDualBialgPairing P ↔
      (∀ (x : K) (h₁ h₂ : H),
        P x (h₁ * h₂) = tensorPairing P P (Coalgebra.comul x) (h₁ ⊗ₜ[k] h₂)) ∧
      (∀ (x₁ x₂ : K) (h : H),
        P (x₁ * x₂) h = tensorPairing P P (x₁ ⊗ₜ[k] x₂) (Coalgebra.comul h)) ∧
      (∀ h : H, P 1 h = Coalgebra.counit (R := k) h) ∧
      (∀ x : K, P x 1 = Coalgebra.counit (R := k) x) :=
  ⟨fun h ↦ ⟨h.pair_mul_right, h.pair_mul_left, h.pair_one_left, h.pair_one_right⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- The candidate left $H$-action on $A$ induced by a $k$-linear map $\rho : A \to_k A \otimes_k K$
and a $k$-bilinear pairing $P : K \to_k H \to_k k$, given by
$h \cdot a = \mathrm{tensorComponent}(P(-, h))(\rho(a))$. -/
noncomputable def partialActionOfPairing (P : K →ₗ[k] H →ₗ[k] k) (ρ : A →ₗ[k] A ⊗[k] K) :
    H →ₗ[k] A →ₗ[k] A :=
  ((LinearMap.lcomp k A ρ).comp LinearMap.tensorComponent).comp P.flip

/-- Definitional characterization of `Bialgebra.partialActionOfPairing`. -/
theorem partialActionOfPairing_def (P : K →ₗ[k] H →ₗ[k] k) (ρ : A →ₗ[k] A ⊗[k] K) :
    partialActionOfPairing P ρ =
      ((LinearMap.lcomp k A ρ).comp LinearMap.tensorComponent).comp P.flip := rfl

/-- Evaluating `partialActionOfPairing P ρ` contracts `ρ a` against the functional `P.flip h`. -/
@[simp, grind =]
theorem partialActionOfPairing_apply (P : K →ₗ[k] H →ₗ[k] k) (ρ : A →ₗ[k] A ⊗[k] K) (h : H)
    (a : A) :
    partialActionOfPairing P ρ h a = LinearMap.tensorComponent (P.flip h) (ρ a) := rfl

private noncomputable def contractProd (P : K →ₗ[k] H →ₗ[k] k) :
    (H ⊗[k] H) →ₗ[k] (A ⊗[k] K) →ₗ[k] (A ⊗[k] K) →ₗ[k] A :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun h₁ h₂ ↦ LinearMap.mk₂ k
      (fun u v ↦ LinearMap.tensorComponent (P.flip h₁) u *
        LinearMap.tensorComponent (P.flip h₂) v)
      (fun _ _ _ ↦ by rw [map_add, add_mul]) (fun _ _ _ ↦ by rw [map_smul, smul_mul_assoc])
      (fun _ _ _ ↦ by rw [map_add, mul_add]) (fun _ _ _ ↦ by rw [map_smul, mul_smul_comm]))
    (fun _ _ _ ↦ by ext; simp [add_mul]) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp [mul_add]) (fun _ _ _ ↦ by ext; simp)

private lemma contractProd_tmul (P : K →ₗ[k] H →ₗ[k] k) (h₁ h₂ : H) (u v : A ⊗[k] K) :
    contractProd P (h₁ ⊗ₜ[k] h₂) u v =
      LinearMap.tensorComponent (P.flip h₁) u * LinearMap.tensorComponent (P.flip h₂) v := by
  simp [contractProd]

private lemma contractProd_pure (P : K →ₗ[k] H →ₗ[k] k) (z : H ⊗[k] H) (c b : A) (x y : K) :
    contractProd P z (c ⊗ₜ[k] x) (b ⊗ₜ[k] y) =
      tensorPairing P P (x ⊗ₜ[k] y) z • (c * b) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ =>
    rw [contractProd_tmul, LinearMap.tensorComponent_tmul, LinearMap.tensorComponent_tmul,
      LinearMap.flip_apply, LinearMap.flip_apply, tensorPairing_tmul, smul_mul_smul_comm]
  | add z₁ z₂ hz₁ hz₂ => simp [add_smul, hz₁, hz₂]

private lemma contractProd_eq_partialActMul (P : K →ₗ[k] H →ₗ[k] k) (ρ : A →ₗ[k] A ⊗[k] K)
    (z : H ⊗[k] H) (a b : A) :
    contractProd P z (ρ a) (ρ b) = partialActMul (partialActionOfPairing P ρ) z a b := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ => simp [contractProd_tmul]
  | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]

private lemma contractProd_lTensor_mulRight (P : K →ₗ[k] H →ₗ[k] k) (ρ : A →ₗ[k] A ⊗[k] K)
    (z : H ⊗[k] H) (g : H) (a : A) :
    contractProd P ((LinearMap.mulRight k g).lTensor H z) (ρ 1) (ρ a) =
      partialActComp (partialActionOfPairing P ρ) z g a := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ => simp [contractProd_tmul]
  | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]

private lemma contractProd_rTensor_mulRight (P : K →ₗ[k] H →ₗ[k] k) (ρ : A →ₗ[k] A ⊗[k] K)
    (z : H ⊗[k] H) (g : H) (a : A) :
    contractProd P ((LinearMap.mulRight k g).rTensor H z) (ρ a) (ρ 1) =
      partialActCompSymm (partialActionOfPairing P ρ) z g a := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ => simp [contractProd_tmul]
  | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]

/-- Under a dual bialgebra pairing $P : K \to_k H \to_k k$, contracting a product $\rho(a)\rho(b)
\in A \otimes_k K$ against $P(-, h)$ splits over $\Delta_H(h)$. -/
theorem IsDualBialgPairing.tensorComponent_mul {P : K →ₗ[k] H →ₗ[k] k}
    (hP : IsDualBialgPairing P) (ρ : A →ₗ[k] A ⊗[k] K) (h : H) (a b : A) :
    LinearMap.tensorComponent (P.flip h) (ρ a * ρ b) =
      partialActMul (partialActionOfPairing P ρ) (Coalgebra.comul h) a b := by
  rw [← contractProd_eq_partialActMul]
  generalize ρ a = u; generalize ρ b = v
  induction u using _root_.TensorProduct.inductionOn with
  | tmul c x =>
    induction v using _root_.TensorProduct.inductionOn with
    | tmul d y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.tensorComponent_tmul,
        LinearMap.flip_apply, hP.pair_mul_left, contractProd_pure]
    | add v₁ v₂ hv₁ hv₂ => simp [mul_add, hv₁, hv₂]
  | add u₁ u₂ hu₁ hu₂ => simp [add_mul, hu₁, hu₂]

private noncomputable def doubleLiftLeft (P : K →ₗ[k] H →ₗ[k] k) (g : H) (x : K) :
    (K ⊗[k] K) →ₗ[k] (H ⊗[k] H) →ₗ[k] k :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun y₁ y₂ ↦ _root_.TensorProduct.lift <| LinearMap.mk₂ k
      (fun h₁ h₂ ↦ P x h₁ * (P y₁ h₂ * P y₂ g))
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [add_mul, mul_add])
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring))
    (fun _ _ _ ↦ by apply _root_.TensorProduct.ext'; intro h₁ h₂; simp [add_mul, mul_add])
    (fun _ _ _ ↦ by
      apply _root_.TensorProduct.ext'; intro h₁ h₂
      simp only [LinearMap.smul_apply, _root_.TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_smul, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by apply _root_.TensorProduct.ext'; intro h₁ h₂; simp [mul_add])
    (fun _ _ _ ↦ by apply _root_.TensorProduct.ext'; intro h₁ h₂; simp [mul_left_comm])

private lemma doubleLiftLeft_tmul_tmul (P : K →ₗ[k] H →ₗ[k] k) (g : H) (x y₁ y₂ : K)
    (h₁ h₂ : H) :
    doubleLiftLeft P g x (y₁ ⊗ₜ[k] y₂) (h₁ ⊗ₜ[k] h₂) = P x h₁ * (P y₁ h₂ * P y₂ g) := by
  simp [doubleLiftLeft]

private lemma doubleLiftLeft_tmul_right (P : K →ₗ[k] H →ₗ[k] k) (g : H) (x : K) (w : K ⊗[k] K)
    (h₁ h₂ : H) :
    doubleLiftLeft P g x w (h₁ ⊗ₜ[k] h₂) = P x h₁ * tensorPairing P P w (h₂ ⊗ₜ[k] g) := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul y₁ y₂ => simp [doubleLiftLeft_tmul_tmul]
  | add w₁ w₂ hw₁ hw₂ => simp [mul_add, hw₁, hw₂]

private noncomputable def doubleLiftRight (P : K →ₗ[k] H →ₗ[k] k) (g : H) (x : K) :
    (K ⊗[k] K) →ₗ[k] (H ⊗[k] H) →ₗ[k] k :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun y₁ y₂ ↦ _root_.TensorProduct.lift <| LinearMap.mk₂ k
      (fun h₁ h₂ ↦ (P y₁ h₁ * P y₂ g) * P x h₂)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))
    (fun _ _ _ ↦ by apply _root_.TensorProduct.ext'; intro h₁ h₂; simp [add_mul])
    (fun _ _ _ ↦ by
      apply _root_.TensorProduct.ext'; intro h₁ h₂
      simp only [LinearMap.smul_apply, _root_.TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_smul, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by apply _root_.TensorProduct.ext'; intro h₁ h₂; simp [mul_add, add_mul])
    (fun _ _ _ ↦ by
      apply _root_.TensorProduct.ext'; intro h₁ h₂
      simp only [LinearMap.smul_apply, _root_.TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_smul, smul_eq_mul]; ring)

private lemma doubleLiftRight_tmul_tmul (P : K →ₗ[k] H →ₗ[k] k) (g : H) (x y₁ y₂ : K)
    (h₁ h₂ : H) :
    doubleLiftRight P g x (y₁ ⊗ₜ[k] y₂) (h₁ ⊗ₜ[k] h₂) = (P y₁ h₁ * P y₂ g) * P x h₂ := by
  simp [doubleLiftRight]

private lemma doubleLiftRight_tmul_right (P : K →ₗ[k] H →ₗ[k] k) (g : H) (x : K) (w : K ⊗[k] K)
    (h₁ h₂ : H) :
    doubleLiftRight P g x w (h₁ ⊗ₜ[k] h₂) = tensorPairing P P w (h₁ ⊗ₜ[k] g) * P x h₂ := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul y₁ y₂ => simp [doubleLiftRight_tmul_tmul]
  | add w₁ w₂ hw₁ hw₂ => simp [add_mul, hw₁, hw₂]

private lemma contractProd_lTensor_pure_eq {P : K →ₗ[k] H →ₗ[k] k} (hP : IsDualBialgPairing P)
    (h g : H) (c b : A) (x : K) (w : K ⊗[k] K) :
    LinearMap.tensorComponent (P.flip h)
        (LinearMap.tensorComponent (P.flip g)
          (((c ⊗ₜ[k] x) ⊗ₜ[k] (1 : K)) *
            (_root_.TensorProduct.assoc k A K K).symm (b ⊗ₜ[k] w))) =
      doubleLiftLeft P g x w (Coalgebra.comul h) • (c * b) := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul y₁ y₂ =>
    rw [_root_.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.tensorComponent_tmul, map_smul,
      LinearMap.tensorComponent_tmul, smul_smul, LinearMap.flip_apply, LinearMap.flip_apply,
      mul_comm (P y₂ g), hP.pair_mul_left]
    generalize Coalgebra.comul (R := k) h = z
    induction z using _root_.TensorProduct.inductionOn with
    | tmul h₁ h₂ => simp [doubleLiftLeft_tmul_tmul, mul_assoc]
    | add z₁ z₂ hz₁ hz₂ => simp [add_mul, add_smul, hz₁, hz₂]
  | add w₁ w₂ hw₁ hw₂ =>
    simp only [_root_.TensorProduct.tmul_add, map_add, mul_add, LinearMap.add_apply, add_smul,
      hw₁, hw₂]

private lemma contractProd_rTensor_pure_eq {P : K →ₗ[k] H →ₗ[k] k} (hP : IsDualBialgPairing P)
    (h g : H) (c b : A) (x : K) (w : K ⊗[k] K) :
    LinearMap.tensorComponent (P.flip h)
        (LinearMap.tensorComponent (P.flip g)
          ((_root_.TensorProduct.assoc k A K K).symm (b ⊗ₜ[k] w) *
            ((c ⊗ₜ[k] x) ⊗ₜ[k] (1 : K)))) =
      doubleLiftRight P g x w (Coalgebra.comul h) • (b * c) := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul y₁ y₂ =>
    rw [_root_.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.tensorComponent_tmul, map_smul,
      LinearMap.tensorComponent_tmul, smul_smul, LinearMap.flip_apply, LinearMap.flip_apply,
      mul_comm (P y₂ g), hP.pair_mul_left]
    generalize Coalgebra.comul (R := k) h = z
    induction z using _root_.TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      simp only [tensorPairing_tmul, doubleLiftRight_tmul_tmul]
      rw [mul_assoc, mul_comm (P x h₂) (P y₂ g), ← mul_assoc]
    | add z₁ z₂ hz₁ hz₂ => simp [add_mul, add_smul, hz₁, hz₂]
  | add w₁ w₂ hw₁ hw₂ =>
    simp only [_root_.TensorProduct.tmul_add, map_add, add_mul, LinearMap.add_apply, add_smul,
      hw₁, hw₂]

/-- Double contraction of the left-multiplied partial coassociativity RHS under a dual bialgebra
pairing recovers `partialActComp`. -/
theorem IsDualBialgPairing.tensorComponent_mul_left_assoc_symm_lTensor_comul
    {P : K →ₗ[k] H →ₗ[k] k} (hP : IsDualBialgPairing P) (ρ : A →ₗ[k] A ⊗[k] K)
    (h g : H) (a : A) :
    LinearMap.tensorComponent (P.flip h)
        (LinearMap.tensorComponent (P.flip g)
          ((ρ 1 ⊗ₜ[k] (1 : K)) *
            (_root_.TensorProduct.assoc k A K K).symm
              ((Coalgebra.comul (R := k) (A := K)).lTensor A (ρ a)))) =
      partialActComp (partialActionOfPairing P ρ) (Coalgebra.comul h) g a := by
  rw [← contractProd_lTensor_mulRight]
  generalize ρ 1 = u; generalize ρ a = v
  induction u using _root_.TensorProduct.inductionOn with
  | tmul c x =>
    induction v using _root_.TensorProduct.inductionOn with
    | tmul b y =>
      rw [LinearMap.lTensor_tmul, contractProd_lTensor_pure_eq hP h g c b x (Coalgebra.comul y)]
      generalize Coalgebra.comul (R := k) h = z
      induction z using _root_.TensorProduct.inductionOn with
      | tmul h₁ h₂ =>
        rw [LinearMap.lTensor_tmul, contractProd_tmul, LinearMap.mulRight_apply,
          LinearMap.tensorComponent_tmul, LinearMap.tensorComponent_tmul, LinearMap.flip_apply,
          LinearMap.flip_apply, hP.pair_mul_right, doubleLiftLeft_tmul_right, smul_mul_smul_comm]
      | add z₁ z₂ hz₁ hz₂ => simp [add_smul, hz₁, hz₂]
    | add v₁ v₂ hv₁ hv₂ => simp [mul_add, hv₁, hv₂]
  | add u₁ u₂ hu₁ hu₂ => simp [_root_.TensorProduct.add_tmul, add_mul, hu₁, hu₂]

/-- Double contraction of the right-multiplied symmetric partial coassociativity RHS under a dual
bialgebra pairing recovers `partialActCompSymm`. -/
theorem IsDualBialgPairing.tensorComponent_mul_right_assoc_symm_lTensor_comul
    {P : K →ₗ[k] H →ₗ[k] k} (hP : IsDualBialgPairing P) (ρ : A →ₗ[k] A ⊗[k] K)
    (h g : H) (a : A) :
    LinearMap.tensorComponent (P.flip h)
        (LinearMap.tensorComponent (P.flip g)
          ((_root_.TensorProduct.assoc k A K K).symm
              ((Coalgebra.comul (R := k) (A := K)).lTensor A (ρ a)) *
            (ρ 1 ⊗ₜ[k] (1 : K)))) =
      partialActCompSymm (partialActionOfPairing P ρ) (Coalgebra.comul h) g a := by
  rw [← contractProd_rTensor_mulRight]
  generalize ρ 1 = u; generalize ρ a = v
  induction u using _root_.TensorProduct.inductionOn with
  | tmul c x =>
    induction v using _root_.TensorProduct.inductionOn with
    | tmul b y =>
      rw [LinearMap.lTensor_tmul, contractProd_rTensor_pure_eq hP h g c b x (Coalgebra.comul y)]
      generalize Coalgebra.comul (R := k) h = z
      induction z using _root_.TensorProduct.inductionOn with
      | tmul h₁ h₂ =>
        rw [LinearMap.rTensor_tmul, contractProd_tmul, LinearMap.mulRight_apply,
          LinearMap.tensorComponent_tmul, LinearMap.tensorComponent_tmul, LinearMap.flip_apply,
          LinearMap.flip_apply, hP.pair_mul_right, doubleLiftRight_tmul_right, smul_mul_smul_comm]
      | add z₁ z₂ hz₁ hz₂ => simp [add_smul, hz₁, hz₂]
    | add v₁ v₂ hv₁ hv₂ => simp [add_mul, hv₁, hv₂]
  | add u₁ u₂ hu₁ hu₂ => simp [_root_.TensorProduct.add_tmul, mul_add, hu₁, hu₂]

/-- A partial right $K$-coaction induces a partial left $H$-action via any dual bialgebra pairing
$P : K \to_k H \to_k k$. -/
theorem IsPartialCoaction.partialActionOfPairing {P : K →ₗ[k] H →ₗ[k] k}
    (hP : IsDualBialgPairing P) {ρ : A →ₗ[k] A ⊗[k] K} (hρ : IsPartialCoaction ρ) :
    IsPartialAction (partialActionOfPairing P ρ) where
  one_act a := by
    rw [partialActionOfPairing_apply]
    have h1 : P.flip 1 = Coalgebra.counit (R := k) (A := K) :=
      LinearMap.ext fun x ↦ hP.pair_one_right x
    rw [h1, hρ.tensorComponent_counit]
  act_mul h a b := by rw [partialActionOfPairing_apply, hρ.coact_mul, hP.tensorComponent_mul]
  act_act h g a := by
    rw [partialActionOfPairing_apply, partialActionOfPairing_apply,
      ← LinearMap.tensorComponent_rTensor, hρ.coassoc_partial,
      hP.tensorComponent_mul_left_assoc_symm_lTensor_comul]

/-- A symmetric partial right $K$-coaction induces a symmetric partial left $H$-action via any dual
bialgebra pairing $P : K \to_k H \to_k k$. -/
theorem IsSymmetricPartialCoaction.partialActionOfPairing {P : K →ₗ[k] H →ₗ[k] k}
    (hP : IsDualBialgPairing P) {ρ : A →ₗ[k] A ⊗[k] K} (hρ : IsSymmetricPartialCoaction ρ) :
    IsSymmetricPartialAction (partialActionOfPairing P ρ) where
  __ := hρ.toIsPartialCoaction.partialActionOfPairing hP
  act_act_symm h g a := by
    rw [partialActionOfPairing_apply, partialActionOfPairing_apply,
      ← LinearMap.tensorComponent_rTensor, hρ.coassoc_partial_symm,
      hP.tensorComponent_mul_right_assoc_symm_lTensor_comul]

/-- A global right $K$-coaction induces a global left $H$-action via any dual bialgebra pairing
$P : K \to_k H \to_k k$. -/
theorem IsGlobalCoaction.partialActionOfPairing {P : K →ₗ[k] H →ₗ[k] k}
    (hP : IsDualBialgPairing P) {ρ : A →ₗ[k] A ⊗[k] K} (hρ : IsGlobalCoaction ρ) :
    IsGlobalAction (partialActionOfPairing P ρ) := by
  rw [isGlobalAction_iff_isPartialAction_and_act_one]
  refine ⟨hρ.isSymmetricPartialCoaction.toIsPartialCoaction.partialActionOfPairing hP, fun h ↦ ?_⟩
  rw [partialActionOfPairing_apply, hρ.coact_one, Algebra.TensorProduct.one_def,
    LinearMap.tensorComponent_tmul, LinearMap.flip_apply, hP.pair_one_left]

end DualPairings

section FiniteDuality

section LinearPart

variable {k H A : Type*} [CommSemiring k] [AddCommMonoid H] [Module k H]
  [AddCommMonoid A] [Module k A]

variable (k H) in
/-- Canonical evaluation bilinear pairing $H \to_k H^* \to_k k$, sending $(x, \varphi) \mapsto
\varphi(x)$. -/
def evalDualPairing : H →ₗ[k] TauCeti.ConvolutionDual k H →ₗ[k] k :=
  (WithConv.linearEquiv k (Module.Dual k H)).toLinearMap.flip

/-- Definitional characterization of `Bialgebra.evalDualPairing`. -/
theorem evalDualPairing_def :
    evalDualPairing k H = (WithConv.linearEquiv k (Module.Dual k H)).toLinearMap.flip := rfl

/-- Evaluating `Bialgebra.evalDualPairing` at `x` and `φ` yields `φ.ofConv x`. -/
@[simp, grind =]
theorem evalDualPairing_apply (x : H) (φ : TauCeti.ConvolutionDual k H) :
    evalDualPairing k H x φ = φ.ofConv x := rfl

/-- The candidate left $H^*$-action induced by a $k$-linear map $\rho : A \to_k A \otimes_k H$,
given by $\varphi \cdot a = \mathrm{tensorComponent}(\varphi)(\rho(a))$. -/
noncomputable def partialActionOfCoaction (ρ : A →ₗ[k] A ⊗[k] H) :
    TauCeti.ConvolutionDual k H →ₗ[k] A →ₗ[k] A :=
  ((LinearMap.lcomp k A ρ).comp LinearMap.tensorComponent).comp
    (WithConv.linearEquiv k (Module.Dual k H)).toLinearMap

/-- Definitional characterization of `Bialgebra.partialActionOfCoaction`. -/
theorem partialActionOfCoaction_def (ρ : A →ₗ[k] A ⊗[k] H) :
    partialActionOfCoaction ρ =
      ((LinearMap.lcomp k A ρ).comp LinearMap.tensorComponent).comp
        (WithConv.linearEquiv k (Module.Dual k H)).toLinearMap := rfl

/-- Evaluating `partialActionOfCoaction ρ` at `φ` and `a` contracts `ρ a` against `φ.ofConv`. -/
@[simp, grind =]
theorem partialActionOfCoaction_apply (ρ : A →ₗ[k] A ⊗[k] H)
    (φ : TauCeti.ConvolutionDual k H) (a : A) :
    partialActionOfCoaction ρ φ a = LinearMap.tensorComponent φ.ofConv (ρ a) := rfl

variable [Module.Finite k H] [Module.Projective k H]

/-- Reconstruct a $k$-linear map $A \to_k A \otimes_k H$ from a candidate action
$H^* \to_k A \to_k A$ of the finite dual, via `LinearMap.tensorComponentEquiv.symm`. -/
noncomputable def coactionOfPartialAction (α : TauCeti.ConvolutionDual k H →ₗ[k] A →ₗ[k] A) :
    A →ₗ[k] A ⊗[k] H :=
  LinearMap.tensorComponentEquiv.symm.toLinearMap ∘ₗ
    (α ∘ₗ (WithConv.linearEquiv k (Module.Dual k H)).symm.toLinearMap).flip

/-- Definitional characterization of `Bialgebra.coactionOfPartialAction`. -/
theorem coactionOfPartialAction_def (α : TauCeti.ConvolutionDual k H →ₗ[k] A →ₗ[k] A) :
    coactionOfPartialAction α =
      LinearMap.tensorComponentEquiv.symm.toLinearMap ∘ₗ
        (α ∘ₗ (WithConv.linearEquiv k (Module.Dual k H)).symm.toLinearMap).flip := rfl

/-- Contracting `coactionOfPartialAction α a` against `φ` recovers `α (toConv φ) a`. -/
@[simp, grind =]
theorem tensorComponent_coactionOfPartialAction
    (α : TauCeti.ConvolutionDual k H →ₗ[k] A →ₗ[k] A) (φ : Module.Dual k H) (a : A) :
    LinearMap.tensorComponent φ (coactionOfPartialAction α a) = α (WithConv.toConv φ) a := by
  rw [← LinearMap.tensorComponentEquiv_apply]
  simp [coactionOfPartialAction]

/-- Basis expansion of `coactionOfPartialAction`: in any finite basis `b` of `H`,
`coactionOfPartialAction α a = ∑ i, α (toConv (b.coord i)) a ⊗ₜ b i`. -/
theorem coactionOfPartialAction_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
    (α : TauCeti.ConvolutionDual k H →ₗ[k] A →ₗ[k] A) (a : A) :
    coactionOfPartialAction α a =
      ∑ i, α (WithConv.toConv (b.coord i)) a ⊗ₜ[k] b i := by
  classical
  apply _root_.TensorProduct.tensor_eq_of_forall_tensorComponent_eq
  intro φ
  have hφ : (∑ i, φ (b i) • WithConv.toConv (b.coord i)) = WithConv.toConv φ :=
    WithConv.ofConv_injective (by simp)
  rw [tensorComponent_coactionOfPartialAction, ← hφ, map_sum]
  simp

/-- Taking the dual action of `coactionOfPartialAction α` recovers `α`. -/
@[simp]
theorem partialActionOfCoaction_coactionOfPartialAction
    (α : TauCeti.ConvolutionDual k H →ₗ[k] A →ₗ[k] A) :
    partialActionOfCoaction (coactionOfPartialAction α) = α := by
  ext φ a
  rw [partialActionOfCoaction_apply, tensorComponent_coactionOfPartialAction,
    WithConv.toConv_ofConv]

/-- Reconstructing a coaction from `partialActionOfCoaction ρ` recovers `ρ`. -/
@[simp]
theorem coactionOfPartialAction_partialActionOfCoaction (ρ : A →ₗ[k] A ⊗[k] H) :
    coactionOfPartialAction (partialActionOfCoaction ρ) = ρ := by
  ext a
  apply _root_.TensorProduct.tensor_eq_of_forall_tensorComponent_eq
  intro φ
  rw [tensorComponent_coactionOfPartialAction, partialActionOfCoaction_apply,
    WithConv.ofConv_toConv]

variable (k H A) in
/-- Canonical $k$-linear equivalence between candidate right $H$-coactions
`A →ₗ[k] A ⊗[k] H` and candidate left $H^*$-actions `ConvolutionDual k H →ₗ[k] A →ₗ[k] A`
for a finite projective $k$-module $H$. -/
noncomputable def coactionEquivDualAction :
    (A →ₗ[k] A ⊗[k] H) ≃ₗ[k] (TauCeti.ConvolutionDual k H →ₗ[k] A →ₗ[k] A) where
  toFun := partialActionOfCoaction
  invFun := coactionOfPartialAction
  map_add' ρ₁ ρ₂ := by ext φ a; simp
  map_smul' c ρ := by ext φ a; simp
  left_inv := coactionOfPartialAction_partialActionOfCoaction
  right_inv := partialActionOfCoaction_coactionOfPartialAction

/-- Definitional characterization of `Bialgebra.coactionEquivDualAction`. -/
theorem coactionEquivDualAction_def (ρ : A →ₗ[k] A ⊗[k] H) :
    coactionEquivDualAction k H A ρ = partialActionOfCoaction ρ := rfl

/-- Applying `coactionEquivDualAction` yields `partialActionOfCoaction`. -/
@[simp]
theorem coactionEquivDualAction_apply (ρ : A →ₗ[k] A ⊗[k] H) :
    coactionEquivDualAction k H A ρ = partialActionOfCoaction ρ := rfl

/-- Applying `(coactionEquivDualAction).symm` yields `coactionOfPartialAction`. -/
@[simp]
theorem coactionEquivDualAction_symm_apply (α : TauCeti.ConvolutionDual k H →ₗ[k] A →ₗ[k] A) :
    (coactionEquivDualAction k H A).symm α = coactionOfPartialAction α := rfl

end LinearPart

section BialgebraPart

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Module.Finite k H] [Module.Projective k H] [Semiring A] [Algebra k A]

/-- For a finite projective $k$-bialgebra $H$, the canonical evaluation pairing between $H$ and
`TauCeti.ConvolutionDual k H` is a dual bialgebra pairing. -/
theorem isDualBialgPairing_evalDualPairing :
    IsDualBialgPairing (evalDualPairing k H) where
  pair_mul_right x φ₁ φ₂ := by
    change (φ₁ * φ₂).ofConv x = _
    rw [LinearMap.convMul_apply]
    generalize Coalgebra.comul (R := k) x = z
    induction z using _root_.TensorProduct.inductionOn with
    | tmul x₁ x₂ => simp
    | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
  pair_mul_left x₁ x₂ φ := by
    change φ.ofConv (x₁ * x₂) = _
    rw [← TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply k H φ x₁ x₂]
    generalize Coalgebra.comul (R := k) φ = w
    induction w using _root_.TensorProduct.inductionOn with
    | tmul φ₁ φ₂ => simp
    | add w₁ w₂ hw₁ hw₂ => simp [hw₁, hw₂]
  pair_one_left φ := (TauCeti.ConvolutionDual.counit_apply k H φ).symm
  pair_one_right x := by
    change (1 : TauCeti.ConvolutionDual k H).ofConv x = _
    rw [LinearMap.ofConv_one_eq_counit]

/-- `partialActionOfCoaction ρ` coincides with `partialActionOfPairing (evalDualPairing k H) ρ`. -/
theorem partialActionOfCoaction_eq_partialActionOfPairing (ρ : A →ₗ[k] A ⊗[k] H) :
    partialActionOfCoaction ρ = partialActionOfPairing (evalDualPairing k H) ρ := rfl

/-- A $k$-linear map $\rho : A \to_k A \otimes_k H$ is a partial right $H$-coaction if and only if
`partialActionOfCoaction ρ` is a partial left $H^*$-action. -/
theorem isPartialCoaction_iff_isPartialAction_dual (ρ : A →ₗ[k] A ⊗[k] H) :
    IsPartialCoaction ρ ↔ IsPartialAction (partialActionOfCoaction ρ) := by
  have hP := isDualBialgPairing_evalDualPairing (k := k) (H := H)
  refine ⟨fun hρ ↦ hρ.partialActionOfPairing hP, fun hα ↦ ⟨?_, ?_, ?_⟩⟩
  · ext a
    apply (_root_.TensorProduct.rid k A).injective
    have h1 := hα.one_act a
    rw [partialActionOfCoaction_apply, LinearMap.ofConv_one_eq_counit,
      LinearMap.tensorComponent_def] at h1
    simpa using h1
  · intro a b
    apply _root_.TensorProduct.tensor_eq_of_forall_tensorComponent_eq; intro φ
    have h := hα.act_mul (WithConv.toConv φ) a b
    rw [partialActionOfCoaction_apply, WithConv.ofConv_toConv,
      partialActionOfCoaction_eq_partialActionOfPairing] at h
    rw [h, ← hP.tensorComponent_mul ρ (WithConv.toConv φ) a b]; rfl
  · intro a
    apply _root_.TensorProduct.tensor_eq_of_forall_tensorComponent_eq; intro ψ
    apply _root_.TensorProduct.tensor_eq_of_forall_tensorComponent_eq; intro φ
    have h := hα.act_act (WithConv.toConv φ) (WithConv.toConv ψ) a
    rw [partialActionOfCoaction_apply, partialActionOfCoaction_apply, WithConv.ofConv_toConv,
      WithConv.ofConv_toConv, partialActionOfCoaction_eq_partialActionOfPairing] at h
    rw [LinearMap.tensorComponent_rTensor, h,
      ← hP.tensorComponent_mul_left_assoc_symm_lTensor_comul ρ (WithConv.toConv φ)
        (WithConv.toConv ψ) a]; rfl

/-- A $k$-linear map $\rho : A \to_k A \otimes_k H$ is a symmetric partial right $H$-coaction if
and only if `partialActionOfCoaction ρ` is a symmetric partial left $H^*$-action. -/
theorem isSymmetricPartialCoaction_iff_isSymmetricPartialAction_dual (ρ : A →ₗ[k] A ⊗[k] H) :
    IsSymmetricPartialCoaction ρ ↔ IsSymmetricPartialAction (partialActionOfCoaction ρ) := by
  have hP := isDualBialgPairing_evalDualPairing (k := k) (H := H)
  refine ⟨fun hρ ↦ hρ.partialActionOfPairing hP, fun hα ↦
    { (isPartialCoaction_iff_isPartialAction_dual ρ).mpr hα.toIsPartialAction with
      coassoc_partial_symm := fun a ↦ ?_ }⟩
  apply _root_.TensorProduct.tensor_eq_of_forall_tensorComponent_eq; intro ψ
  apply _root_.TensorProduct.tensor_eq_of_forall_tensorComponent_eq; intro φ
  have h := hα.act_act_symm (WithConv.toConv φ) (WithConv.toConv ψ) a
  rw [partialActionOfCoaction_apply, partialActionOfCoaction_apply, WithConv.ofConv_toConv,
    WithConv.ofConv_toConv, partialActionOfCoaction_eq_partialActionOfPairing] at h
  rw [LinearMap.tensorComponent_rTensor, h,
    ← hP.tensorComponent_mul_right_assoc_symm_lTensor_comul ρ (WithConv.toConv φ)
      (WithConv.toConv ψ) a]; rfl

/-- A $k$-linear map $\rho : A \to_k A \otimes_k H$ is a global right $H$-coaction if and only if
`partialActionOfCoaction ρ` is a global left $H^*$-action. -/
theorem isGlobalCoaction_iff_isGlobalAction_dual (ρ : A →ₗ[k] A ⊗[k] H) :
    IsGlobalCoaction ρ ↔ IsGlobalAction (partialActionOfCoaction ρ) := by
  rw [isGlobalCoaction_iff_isPartialCoaction_and_coact_one,
    isGlobalAction_iff_isPartialAction_and_act_one,
    isPartialCoaction_iff_isPartialAction_dual]
  refine and_congr_right fun _ ↦ ⟨fun h1 φ ↦ ?_, fun h1 ↦ ?_⟩
  · rw [partialActionOfCoaction_apply, h1, Algebra.TensorProduct.one_def,
      LinearMap.tensorComponent_tmul, TauCeti.ConvolutionDual.counit_apply]
  · apply _root_.TensorProduct.tensor_eq_of_forall_tensorComponent_eq
    intro φ
    have h := h1 (WithConv.toConv φ)
    rw [partialActionOfCoaction_apply, WithConv.ofConv_toConv,
      TauCeti.ConvolutionDual.counit_apply, WithConv.ofConv_toConv] at h
    rw [h, Algebra.TensorProduct.one_def, LinearMap.tensorComponent_tmul]

/-- A candidate $H^*$-action `α` is a partial action iff `coactionOfPartialAction α` is a partial
right $H$-coaction. -/
theorem isPartialAction_iff_isPartialCoaction_ofPartialAction
    (α : TauCeti.ConvolutionDual k H →ₗ[k] A →ₗ[k] A) :
    IsPartialAction α ↔ IsPartialCoaction (coactionOfPartialAction α) := by
  rw [isPartialCoaction_iff_isPartialAction_dual, partialActionOfCoaction_coactionOfPartialAction]

/-- A candidate $H^*$-action `α` is a symmetric partial action iff `coactionOfPartialAction α` is
a symmetric partial right $H$-coaction. -/
theorem isSymmetricPartialAction_iff_isSymmetricPartialCoaction_ofPartialAction
    (α : TauCeti.ConvolutionDual k H →ₗ[k] A →ₗ[k] A) :
    IsSymmetricPartialAction α ↔ IsSymmetricPartialCoaction (coactionOfPartialAction α) := by
  rw [isSymmetricPartialCoaction_iff_isSymmetricPartialAction_dual,
    partialActionOfCoaction_coactionOfPartialAction]

/-- A candidate $H^*$-action `α` is a global action iff `coactionOfPartialAction α` is a global
right $H$-coaction. -/
theorem isGlobalAction_iff_isGlobalCoaction_ofPartialAction
    (α : TauCeti.ConvolutionDual k H →ₗ[k] A →ₗ[k] A) :
    IsGlobalAction α ↔ IsGlobalCoaction (coactionOfPartialAction α) := by
  rw [isGlobalCoaction_iff_isGlobalAction_dual, partialActionOfCoaction_coactionOfPartialAction]

/-- Dual coaction `A →ₗ[k] A ⊗[k] ConvolutionDual k H` associated to a candidate action
`α : H →ₗ[k] A →ₗ[k] A` of a finite projective $k$-bialgebra $H$. -/
noncomputable def coactionDualOfPartialAction (α : H →ₗ[k] A →ₗ[k] A) :
    A →ₗ[k] A ⊗[k] TauCeti.ConvolutionDual k H :=
  coactionOfPartialAction (α.comp (((TauCeti.ConvolutionDual.evalBialgEquiv k H).symm :
    TauCeti.ConvolutionDual k (TauCeti.ConvolutionDual k H) →ₐc[k] H) :
      TauCeti.ConvolutionDual k (TauCeti.ConvolutionDual k H) →ₗ[k] H))

/-- Definitional characterization of `Bialgebra.coactionDualOfPartialAction`. -/
theorem coactionDualOfPartialAction_def (α : H →ₗ[k] A →ₗ[k] A) :
    coactionDualOfPartialAction α = coactionOfPartialAction (α.comp
      (((TauCeti.ConvolutionDual.evalBialgEquiv k H).symm :
        TauCeti.ConvolutionDual k (TauCeti.ConvolutionDual k H) →ₐc[k] H) :
          TauCeti.ConvolutionDual k (TauCeti.ConvolutionDual k H) →ₗ[k] H)) := rfl

/-- Contracting `coactionDualOfPartialAction α a` against evaluation at `h` yields `α h a`. -/
@[simp, grind =]
theorem tensorComponent_eval_coactionDualOfPartialAction (α : H →ₗ[k] A →ₗ[k] A) (h : H) (a : A) :
    LinearMap.tensorComponent (TauCeti.ConvolutionDual.evalBialgEquiv k H h).ofConv
        (coactionDualOfPartialAction α a) = α h a := by
  rw [coactionDualOfPartialAction_def, tensorComponent_coactionOfPartialAction,
    WithConv.toConv_ofConv, LinearMap.comp_apply]
  change α ((TauCeti.ConvolutionDual.evalBialgEquiv k H).symm
    (TauCeti.ConvolutionDual.evalBialgEquiv k H h)) a = α h a
  rw [BialgEquiv.symm_apply_apply]

/-- Equality in $A \otimes_k H^*$ is detected by contracting against evaluation functionals
`evalBialgEquiv k H g` for all `g : H`. -/
theorem tensor_eq_of_forall_eval {x y : A ⊗[k] TauCeti.ConvolutionDual k H}
    (h : ∀ g : H, LinearMap.tensorComponent (TauCeti.ConvolutionDual.evalBialgEquiv k H g).ofConv x
      = LinearMap.tensorComponent (TauCeti.ConvolutionDual.evalBialgEquiv k H g).ofConv y) :
    x = y := by
  apply _root_.TensorProduct.tensor_eq_of_forall_tensorComponent_eq; intro Φ
  let g : H := (TauCeti.ConvolutionDual.evalBialgEquiv k H).symm (WithConv.toConv Φ)
  have hΦ : Φ = (TauCeti.ConvolutionDual.evalBialgEquiv k H g).ofConv := by simp [g]
  rw [hΦ]; exact h g

/-- Basis expansion of `coactionDualOfPartialAction`: for any finite basis `b` of `H`,
`coactionDualOfPartialAction α a = ∑ i, α (b i) a ⊗ₜ WithConv.toConv (b.coord i)`. -/
theorem coactionDualOfPartialAction_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
    (α : H →ₗ[k] A →ₗ[k] A) (a : A) :
    coactionDualOfPartialAction α a = ∑ i, α (b i) a ⊗ₜ[k] WithConv.toConv (b.coord i) := by
  classical
  apply tensor_eq_of_forall_eval; intro h
  rw [tensorComponent_eval_coactionDualOfPartialAction, map_sum]
  simp only [LinearMap.tensorComponent_tmul, TauCeti.ConvolutionDual.evalBialgEquiv_apply_apply]
  conv_lhs => rw [← b.sum_repr h]
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, LinearMap.smul_apply, Module.Basis.coord_apply]

variable (k H A) in
/-- Canonical $k$-linear equivalence between candidate left $H$-actions `H →ₗ[k] A →ₗ[k] A` and
candidate right $H^*$-coactions `A →ₗ[k] A ⊗[k] ConvolutionDual k H`. -/
noncomputable def actionEquivDualCoaction :
    (H →ₗ[k] A →ₗ[k] A) ≃ₗ[k] (A →ₗ[k] A ⊗[k] TauCeti.ConvolutionDual k H) where
  toFun := coactionDualOfPartialAction
  invFun ρ := (partialActionOfCoaction ρ).comp
    ((TauCeti.ConvolutionDual.evalBialgEquiv k H :
      H →ₐc[k] TauCeti.ConvolutionDual k (TauCeti.ConvolutionDual k H)) :
        H →ₗ[k] TauCeti.ConvolutionDual k (TauCeti.ConvolutionDual k H))
  map_add' α₁ α₂ := LinearMap.ext fun a ↦ tensor_eq_of_forall_eval fun h ↦ by simp
  map_smul' c α := LinearMap.ext fun a ↦ tensor_eq_of_forall_eval fun h ↦ by simp
  left_inv α := by
    ext h a
    change partialActionOfCoaction (coactionDualOfPartialAction α)
      (TauCeti.ConvolutionDual.evalBialgEquiv k H h) a = α h a
    rw [partialActionOfCoaction_apply, tensorComponent_eval_coactionDualOfPartialAction]
  right_inv ρ := LinearMap.ext fun a ↦ tensor_eq_of_forall_eval fun h ↦ by
    rw [tensorComponent_eval_coactionDualOfPartialAction]; rfl

/-- Applying `actionEquivDualCoaction` yields `coactionDualOfPartialAction`. -/
@[simp]
theorem actionEquivDualCoaction_apply (α : H →ₗ[k] A →ₗ[k] A) :
    actionEquivDualCoaction k H A α = coactionDualOfPartialAction α := rfl

/-- Applying `(actionEquivDualCoaction).symm` evaluates `ρ` against `evalBialgEquiv k H h`. -/
@[simp]
theorem actionEquivDualCoaction_symm_apply (ρ : A →ₗ[k] A ⊗[k] TauCeti.ConvolutionDual k H)
    (h : H) (a : A) :
    (actionEquivDualCoaction k H A).symm ρ h a =
      LinearMap.tensorComponent (TauCeti.ConvolutionDual.evalBialgEquiv k H h).ofConv (ρ a) := rfl

/-- A candidate left $H$-action `α` is a partial action if and only if
`coactionDualOfPartialAction α` is a partial right $H^*$-coaction. -/
theorem isPartialAction_iff_isPartialCoaction_dual (α : H →ₗ[k] A →ₗ[k] A) :
    IsPartialAction α ↔ IsPartialCoaction (coactionDualOfPartialAction α) := by
  rw [isPartialCoaction_iff_isPartialAction_dual, coactionDualOfPartialAction_def,
    partialActionOfCoaction_coactionOfPartialAction, isPartialAction_compBialgEquiv_iff]

/-- A candidate left $H$-action `α` is a symmetric partial action if and only if
`coactionDualOfPartialAction α` is a symmetric partial right $H^*$-coaction. -/
theorem isSymmetricPartialAction_iff_isSymmetricPartialCoaction_dual (α : H →ₗ[k] A →ₗ[k] A) :
    IsSymmetricPartialAction α ↔ IsSymmetricPartialCoaction (coactionDualOfPartialAction α) := by
  rw [isSymmetricPartialCoaction_iff_isSymmetricPartialAction_dual, coactionDualOfPartialAction_def,
    partialActionOfCoaction_coactionOfPartialAction, isSymmetricPartialAction_compBialgEquiv_iff]

/-- A candidate left $H$-action `α` is a global action if and only if
`coactionDualOfPartialAction α` is a global right $H^*$-coaction. -/
theorem isGlobalAction_iff_isGlobalCoaction_dual (α : H →ₗ[k] A →ₗ[k] A) :
    IsGlobalAction α ↔ IsGlobalCoaction (coactionDualOfPartialAction α) := by
  rw [isGlobalCoaction_iff_isGlobalAction_dual, coactionDualOfPartialAction_def,
    partialActionOfCoaction_coactionOfPartialAction, isGlobalAction_compBialgEquiv_iff]

/-- Contravariant naturality: pushing a coaction forward along a bialgebra morphism
$\pi : H \to_{\mathrm{bialg}} H'$ corresponds to pulling back its dual action along
$\pi^* : (H')^* \to_{\mathrm{bialg}} H^*$. -/
theorem partialActionOfCoaction_compBialgHom {H' : Type*} [Semiring H'] [Bialgebra k H']
    [Module.Finite k H'] [Module.Projective k H'] (π : H →ₐc[k] H') (ρ : A →ₗ[k] A ⊗[k] H) :
    partialActionOfCoaction ((π : H →ₗ[k] H').lTensor A ∘ₗ ρ) =
      (partialActionOfCoaction ρ).comp
        ((TauCeti.ConvolutionDual.map k π :
          TauCeti.ConvolutionDual k H' →ₐc[k] TauCeti.ConvolutionDual k H) :
            TauCeti.ConvolutionDual k H' →ₗ[k] TauCeti.ConvolutionDual k H) := by
  ext φ a
  rw [partialActionOfCoaction_apply, LinearMap.comp_apply, LinearMap.lTensor_def,
    LinearMap.tensorComponent_map, LinearMap.id_apply]
  have hfn : φ.ofConv.comp (π : H →ₗ[k] H') = (TauCeti.ConvolutionDual.map k π φ).ofConv :=
    LinearMap.ext fun x ↦ (TauCeti.ConvolutionDual.map_apply_apply k π φ x).symm
  rw [hfn]; rfl

end BialgebraPart

section SelfDualTransport

variable {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Module.Finite k H] [Module.Projective k H] [Semiring A] [Algebra k A]

/-- Self-dual transport equivalence `(A →ₗ[k] A ⊗[k] H) ≃ₗ[k] (H →ₗ[k] A →ₗ[k] A)` induced by a
bialgebra isomorphism $\psi : H \simeq_{\mathrm{bialg}} H^*$, sending $\rho$ to
$h \mapsto \mathrm{tensorComponent}(\psi(h)) \circ \rho$. -/
noncomputable def actionOfCoactionEquiv (ψ : H ≃ₐc[k] TauCeti.ConvolutionDual k H) :
    (A →ₗ[k] A ⊗[k] H) ≃ₗ[k] (H →ₗ[k] A →ₗ[k] A) where
  toFun ρ := (partialActionOfCoaction ρ).comp
    ((ψ : H →ₐc[k] TauCeti.ConvolutionDual k H) : H →ₗ[k] TauCeti.ConvolutionDual k H)
  invFun α := coactionOfPartialAction
    (α.comp ((ψ.symm : TauCeti.ConvolutionDual k H →ₐc[k] H) :
      TauCeti.ConvolutionDual k H →ₗ[k] H))
  map_add' ρ₁ ρ₂ := by ext h a; simp
  map_smul' c ρ := by ext h a; simp
  left_inv ρ := by
    ext a
    apply _root_.TensorProduct.tensor_eq_of_forall_tensorComponent_eq
    intro φ
    rw [tensorComponent_coactionOfPartialAction, LinearMap.comp_apply, LinearMap.comp_apply]
    change partialActionOfCoaction ρ (ψ (ψ.symm (WithConv.toConv φ))) a = _
    rw [BialgEquiv.apply_symm_apply, partialActionOfCoaction_apply, WithConv.ofConv_toConv]
  right_inv α := by
    ext h a
    rw [LinearMap.comp_apply, partialActionOfCoaction_apply,
      tensorComponent_coactionOfPartialAction, WithConv.toConv_ofConv, LinearMap.comp_apply]
    change α (ψ.symm (ψ h)) a = α h a
    rw [BialgEquiv.symm_apply_apply]

/-- Evaluating `actionOfCoactionEquiv ψ ρ` contracts `ρ a` against `(ψ h).ofConv`. -/
@[simp, grind =]
theorem actionOfCoactionEquiv_apply (ψ : H ≃ₐc[k] TauCeti.ConvolutionDual k H)
    (ρ : A →ₗ[k] A ⊗[k] H) (h : H) (a : A) :
    actionOfCoactionEquiv ψ ρ h a = LinearMap.tensorComponent (ψ h).ofConv (ρ a) := rfl

/-- General basis formula for `(actionOfCoactionEquiv ψ).symm` in any finite basis `b` of `H`. -/
theorem actionOfCoactionEquiv_symm_eq_sum (ψ : H ≃ₐc[k] TauCeti.ConvolutionDual k H)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) (α : H →ₗ[k] A →ₗ[k] A) (a : A) :
    (actionOfCoactionEquiv ψ).symm α a =
      ∑ i, α (ψ.symm (WithConv.toConv (b.coord i))) a ⊗ₜ[k] b i :=
  coactionOfPartialAction_eq_sum b _ a

/-- Pushforward self-dual transport equivalence `(H →ₗ[k] A →ₗ[k] A) ≃ₗ[k] (A →ₗ[k] A ⊗[k] H)`
sending $\alpha \mapsto (\mathrm{id}_A \otimes \psi^{-1}) \circ \mathrm{coactionDual}(\alpha)$,
which satisfies the basis formula $\sum_i \alpha(b_i)(a) \otimes \psi^{-1}(b_i^*)$ for every
bialgebra isomorphism $\psi : H \simeq_{\mathrm{bialg}} H^*$. -/
noncomputable def coactionOfActionEquiv (ψ : H ≃ₐc[k] TauCeti.ConvolutionDual k H) :
    (H →ₗ[k] A →ₗ[k] A) ≃ₗ[k] (A →ₗ[k] A ⊗[k] H) where
  toFun α := ((ψ.symm : TauCeti.ConvolutionDual k H →ₐc[k] H) :
    TauCeti.ConvolutionDual k H →ₗ[k] H).lTensor A ∘ₗ coactionDualOfPartialAction α
  invFun ρ := (actionEquivDualCoaction k H A).symm
    (((ψ : H →ₐc[k] TauCeti.ConvolutionDual k H) :
      H →ₗ[k] TauCeti.ConvolutionDual k H).lTensor A ∘ₗ ρ)
  map_add' α₁ α₂ := LinearMap.ext fun a ↦ by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, ← actionEquivDualCoaction_apply, map_add]
  map_smul' c α := LinearMap.ext fun a ↦ by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply,
      ← actionEquivDualCoaction_apply, map_smul]
  left_inv α := by
    dsimp only
    have hcomp :
        (((ψ : H →ₐc[k] TauCeti.ConvolutionDual k H) :
          H →ₗ[k] TauCeti.ConvolutionDual k H).lTensor A ∘ₗ
          (((ψ.symm : TauCeti.ConvolutionDual k H →ₐc[k] H) :
            TauCeti.ConvolutionDual k H →ₗ[k] H).lTensor A ∘ₗ
            coactionDualOfPartialAction α)) = coactionDualOfPartialAction α :=
      lTensor_bialgEquiv_symm (coactionDualOfPartialAction α) ψ.symm
    rw [hcomp]; exact (actionEquivDualCoaction k H A).symm_apply_apply α
  right_inv ρ := by
    dsimp only
    have hact := (actionEquivDualCoaction k H A).apply_symm_apply
      (((ψ : H →ₐc[k] TauCeti.ConvolutionDual k H) :
        H →ₗ[k] TauCeti.ConvolutionDual k H).lTensor A ∘ₗ ρ)
    rw [actionEquivDualCoaction_apply] at hact
    rw [hact]; exact lTensor_bialgEquiv_symm ρ ψ

/-- Basis formula for `coactionOfActionEquiv ψ`: for every finite basis `b` of `H`,
`coactionOfActionEquiv ψ α a = ∑ i, α (b i) a ⊗ₜ ψ.symm (WithConv.toConv (b.coord i))`. -/
theorem coactionOfActionEquiv_eq_sum (ψ : H ≃ₐc[k] TauCeti.ConvolutionDual k H)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) (α : H →ₗ[k] A →ₗ[k] A) (a : A) :
    coactionOfActionEquiv ψ α a =
      ∑ i, α (b i) a ⊗ₜ[k] ψ.symm (WithConv.toConv (b.coord i)) := by
  change (((ψ.symm : TauCeti.ConvolutionDual k H →ₐc[k] H) :
    TauCeti.ConvolutionDual k H →ₗ[k] H).lTensor A) (coactionDualOfPartialAction α a) = _
  rw [coactionDualOfPartialAction_eq_sum b α a, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.lTensor_tmul]; rfl

/-- When `ψ : H ≃ₐc[k] H*` is symmetric (`(ψ x).ofConv y = (ψ y).ofConv x`),
`coactionOfActionEquiv ψ` coincides with `(actionOfCoactionEquiv ψ).symm`. -/
theorem coactionOfActionEquiv_eq_actionOfCoactionEquiv_symm_of_symm
    (ψ : H ≃ₐc[k] TauCeti.ConvolutionDual k H)
    (hψ : ∀ x y : H, (ψ x).ofConv y = (ψ y).ofConv x) :
    coactionOfActionEquiv (A := A) ψ = (actionOfCoactionEquiv (A := A) ψ).symm := by
  apply LinearEquiv.ext; intro α; apply LinearMap.ext; intro a
  apply _root_.TensorProduct.tensor_eq_of_forall_tensorComponent_eq; intro φ
  let h : H := ψ.symm (WithConv.toConv φ)
  have hφ : φ = (ψ h).ofConv := by simp [h]
  rw [hφ]
  have hR : LinearMap.tensorComponent (ψ h).ofConv
      ((actionOfCoactionEquiv ψ).symm α a) = α h a := by
    simpa only [actionOfCoactionEquiv_apply] using
      LinearMap.congr_fun (LinearMap.congr_fun ((actionOfCoactionEquiv ψ).apply_symm_apply α) h) a
  rw [hR]
  change LinearMap.tensorComponent (ψ h).ofConv
    ((((ψ.symm : TauCeti.ConvolutionDual k H →ₐc[k] H) :
      TauCeti.ConvolutionDual k H →ₗ[k] H).lTensor A) (coactionDualOfPartialAction α a)) = α h a
  rw [LinearMap.lTensor_def, LinearMap.tensorComponent_map, LinearMap.id_apply]
  have heq : (ψ h).ofConv.comp ((ψ.symm : TauCeti.ConvolutionDual k H →ₐc[k] H) :
      TauCeti.ConvolutionDual k H →ₗ[k] H) =
      (TauCeti.ConvolutionDual.evalBialgEquiv k H h).ofConv := LinearMap.ext fun ξ ↦ by
    rw [LinearMap.comp_apply, TauCeti.ConvolutionDual.evalBialgEquiv_apply_apply]
    change (ψ h).ofConv (ψ.symm ξ) = ξ.ofConv h
    rw [hψ h (ψ.symm ξ), BialgEquiv.apply_symm_apply]
  rw [heq, tensorComponent_eval_coactionDualOfPartialAction]

/-- Symmetric basis formula for `(actionOfCoactionEquiv ψ).symm`: when `ψ` is symmetric
(`(ψ x).ofConv y = (ψ y).ofConv x`), `(actionOfCoactionEquiv ψ).symm α a =
∑ i, α (b i) a ⊗ₜ ψ.symm (WithConv.toConv (b.coord i))`. -/
theorem actionOfCoactionEquiv_symm_eq_sum_of_symm (ψ : H ≃ₐc[k] TauCeti.ConvolutionDual k H)
    (hψ : ∀ x y : H, (ψ x).ofConv y = (ψ y).ofConv x) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k H) (α : H →ₗ[k] A →ₗ[k] A) (a : A) :
    (actionOfCoactionEquiv ψ).symm α a =
      ∑ i, α (b i) a ⊗ₜ[k] ψ.symm (WithConv.toConv (b.coord i)) := by
  rw [← coactionOfActionEquiv_eq_actionOfCoactionEquiv_symm_of_symm (A := A) ψ hψ,
    coactionOfActionEquiv_eq_sum ψ b]

/-- Under a self-duality isomorphism $\psi : H \simeq_{\mathrm{bialg}} H^*$, $\rho$ is a partial
right $H$-coaction iff `actionOfCoactionEquiv ψ ρ` is a partial left $H$-action. -/
theorem isPartialCoaction_iff_isPartialAction_selfDual (ψ : H ≃ₐc[k] TauCeti.ConvolutionDual k H)
    (ρ : A →ₗ[k] A ⊗[k] H) :
    IsPartialCoaction ρ ↔ IsPartialAction (actionOfCoactionEquiv ψ ρ) :=
  (isPartialCoaction_iff_isPartialAction_dual ρ).trans (isPartialAction_compBialgEquiv_iff ψ).symm

/-- Under a self-duality isomorphism $\psi$, $\rho$ is a symmetric partial right $H$-coaction iff
`actionOfCoactionEquiv ψ ρ` is a symmetric partial left $H$-action. -/
theorem isSymmetricPartialCoaction_iff_isSymmetricPartialAction_selfDual
    (ψ : H ≃ₐc[k] TauCeti.ConvolutionDual k H) (ρ : A →ₗ[k] A ⊗[k] H) :
    IsSymmetricPartialCoaction ρ ↔ IsSymmetricPartialAction (actionOfCoactionEquiv ψ ρ) :=
  (isSymmetricPartialCoaction_iff_isSymmetricPartialAction_dual ρ).trans
    (isSymmetricPartialAction_compBialgEquiv_iff ψ).symm

/-- Under a self-duality isomorphism $\psi$, $\rho$ is a global right $H$-coaction iff
`actionOfCoactionEquiv ψ ρ` is a global left $H$-action. -/
theorem isGlobalCoaction_iff_isGlobalAction_selfDual (ψ : H ≃ₐc[k] TauCeti.ConvolutionDual k H)
    (ρ : A →ₗ[k] A ⊗[k] H) :
    IsGlobalCoaction ρ ↔ IsGlobalAction (actionOfCoactionEquiv ψ ρ) :=
  (isGlobalCoaction_iff_isGlobalAction_dual ρ).trans (isGlobalAction_compBialgEquiv_iff ψ).symm

/-- Inverse form: $\alpha$ is a partial left $H$-action iff `(actionOfCoactionEquiv ψ).symm α` is
a partial right $H$-coaction. -/
theorem isPartialAction_iff_isPartialCoaction_selfDual (ψ : H ≃ₐc[k] TauCeti.ConvolutionDual k H)
    (α : H →ₗ[k] A →ₗ[k] A) :
    IsPartialAction α ↔ IsPartialCoaction ((actionOfCoactionEquiv ψ).symm α) := by
  rw [isPartialCoaction_iff_isPartialAction_selfDual ψ, LinearEquiv.apply_symm_apply]

/-- Inverse form: $\alpha$ is a symmetric partial left $H$-action iff
`(actionOfCoactionEquiv ψ).symm α` is a symmetric partial right $H$-coaction. -/
theorem isSymmetricPartialAction_iff_isSymmetricPartialCoaction_selfDual
    (ψ : H ≃ₐc[k] TauCeti.ConvolutionDual k H) (α : H →ₗ[k] A →ₗ[k] A) :
    IsSymmetricPartialAction α ↔
      IsSymmetricPartialCoaction ((actionOfCoactionEquiv ψ).symm α) := by
  rw [isSymmetricPartialCoaction_iff_isSymmetricPartialAction_selfDual ψ,
    LinearEquiv.apply_symm_apply]

/-- Inverse form: $\alpha$ is a global left $H$-action iff `(actionOfCoactionEquiv ψ).symm α` is
a global right $H$-coaction. -/
theorem isGlobalAction_iff_isGlobalCoaction_selfDual (ψ : H ≃ₐc[k] TauCeti.ConvolutionDual k H)
    (α : H →ₗ[k] A →ₗ[k] A) :
    IsGlobalAction α ↔ IsGlobalCoaction ((actionOfCoactionEquiv ψ).symm α) := by
  rw [isGlobalCoaction_iff_isGlobalAction_selfDual ψ, LinearEquiv.apply_symm_apply]

/-- Naturality of self-dual transport for a compatible pair of bialgebra morphisms
$\iota : K \to_{\mathrm{bialg}} H$ and $\pi : H \to_{\mathrm{bialg}} K$ satisfying
$\psi \circ \iota = \pi^* \circ \psi_K$. -/
theorem actionOfCoactionEquiv_compBialgHom {K : Type*} [Semiring K] [Bialgebra k K]
    [Module.Finite k K] [Module.Projective k K]
    (ψ : H ≃ₐc[k] TauCeti.ConvolutionDual k H) (ψK : K ≃ₐc[k] TauCeti.ConvolutionDual k K)
    (ι : K →ₐc[k] H) (π : H →ₐc[k] K)
    (hcompat : (ψ : H →ₐc[k] _).comp ι = (TauCeti.ConvolutionDual.map k π).comp (ψK : K →ₐc[k] _))
    (ρ : A →ₗ[k] A ⊗[k] H) :
    (actionOfCoactionEquiv ψ ρ).comp (ι : K →ₗ[k] H) =
      actionOfCoactionEquiv ψK ((π : H →ₗ[k] K).lTensor A ∘ₗ ρ) := by
  ext x a
  have hx := BialgHom.congr_fun hcompat x
  change LinearMap.tensorComponent (ψ (ι x)).ofConv (ρ a) =
    LinearMap.tensorComponent (ψK x).ofConv (((π : H →ₗ[k] K).lTensor A) (ρ a))
  rw [LinearMap.lTensor_def, LinearMap.tensorComponent_map, LinearMap.id_apply]
  have hfn : (ψ (ι x)).ofConv = (ψK x).ofConv.comp (π : H →ₗ[k] K) := LinearMap.ext fun y ↦ by
    change (ψ (ι x)).ofConv y = (ψK x).ofConv (π y)
    rw [← TauCeti.ConvolutionDual.map_apply_apply k π (ψK x) y]
    exact congrArg (fun f : TauCeti.ConvolutionDual k H ↦ f.ofConv y) hx
  rw [hfn]

/-- `coactionOfActionEquiv ψ` preserves and reflects partial (co)actions. -/
theorem isPartialAction_iff_isPartialCoaction_coactionOfAction
    (ψ : H ≃ₐc[k] TauCeti.ConvolutionDual k H) (α : H →ₗ[k] A →ₗ[k] A) :
    IsPartialAction α ↔ IsPartialCoaction (coactionOfActionEquiv ψ α) :=
  (isPartialAction_iff_isPartialCoaction_dual α).trans
    (isPartialCoaction_compBialgEquiv_iff ψ.symm).symm

/-- `coactionOfActionEquiv ψ` preserves and reflects symmetric partial (co)actions. -/
theorem isSymmetricPartialAction_iff_isSymmetricPartialCoaction_coactionOfAction
    (ψ : H ≃ₐc[k] TauCeti.ConvolutionDual k H) (α : H →ₗ[k] A →ₗ[k] A) :
    IsSymmetricPartialAction α ↔ IsSymmetricPartialCoaction (coactionOfActionEquiv ψ α) :=
  (isSymmetricPartialAction_iff_isSymmetricPartialCoaction_dual α).trans
    (isSymmetricPartialCoaction_compBialgEquiv_iff ψ.symm).symm

/-- `coactionOfActionEquiv ψ` preserves and reflects global (co)actions. -/
theorem isGlobalAction_iff_isGlobalCoaction_coactionOfAction
    (ψ : H ≃ₐc[k] TauCeti.ConvolutionDual k H) (α : H →ₗ[k] A →ₗ[k] A) :
    IsGlobalAction α ↔ IsGlobalCoaction (coactionOfActionEquiv ψ α) :=
  (isGlobalAction_iff_isGlobalCoaction_dual α).trans
    (isGlobalCoaction_compBialgEquiv_iff ψ.symm).symm

end SelfDualTransport

end FiniteDuality

section Witnesses

/-- The canonical averaging idempotent $\frac{1 + g}{2}$ in $\mathbb{Q}[C_2]$. -/
noncomputable def zmod2Idemp : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) :=
  (1 / 2 : ℚ) • (1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ))

private lemma zmod2Gen_mul_self :
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ) *
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ) = 1 := by
  rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.one_def]; congr 1

private lemma zmod2Idemp_mul_self : zmod2Idemp * zmod2Idemp = zmod2Idemp := by
  rw [zmod2Idemp, smul_mul_smul_comm, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
    zmod2Gen_mul_self]
  have hsum : (1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) +
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ) +
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ) + 1) =
      (2 : ℚ) • (1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ)) := by
    rw [two_smul]; abel
  rw [hsum, smul_smul]; norm_num

private lemma zmod2Idemp_mul_gen :
    zmod2Idemp * MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ) =
      zmod2Idemp := by
  simp only [zmod2Idemp, Algebra.smul_mul_assoc, add_mul, one_mul, zmod2Gen_mul_self, add_comm]

private lemma zmod2Idemp_counit : Coalgebra.counit (R := ℚ) zmod2Idemp = 1 := by
  simp [zmod2Idemp]; norm_num

private lemma zmod2Idemp_comul :
    Coalgebra.comul (R := ℚ) zmod2Idemp =
      (1 / 2 : ℚ) • ((1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ⊗ₜ[ℚ] 1 +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ) ⊗ₜ[ℚ]
          MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ)) := by
  simp only [zmod2Idemp, map_smul, map_add, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    MonoidAlgebra.comul_single]; rfl

/-- Symmetric, non-global partial right coaction of $\mathbb{Q}[C_2]$ on $\mathbb{Q}$ given by
$a \mapsto a \otimes \frac{1 + g}{2}$. -/
noncomputable def zmod2RatPartialCoaction :
    ℚ →ₗ[ℚ] ℚ ⊗[ℚ] MonoidAlgebra ℚ (Multiplicative (ZMod 2)) :=
  (_root_.TensorProduct.mk ℚ ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).flip zmod2Idemp

/-- Evaluation of `zmod2RatPartialCoaction` at `a : ℚ`. -/
@[simp]
theorem zmod2RatPartialCoaction_apply (a : ℚ) :
    zmod2RatPartialCoaction a = a ⊗ₜ[ℚ] zmod2Idemp := rfl

/-- `zmod2RatPartialCoaction` is a symmetric partial right coaction of $\mathbb{Q}[C_2]$ on
$\mathbb{Q}$. -/
theorem isSymmetricPartialCoaction_zmod2RatPartialCoaction :
    IsSymmetricPartialCoaction zmod2RatPartialCoaction := by
  have hcoassoc : ∀ a : ℚ,
      zmod2RatPartialCoaction.rTensor _ (zmod2RatPartialCoaction a) =
        (zmod2RatPartialCoaction 1 ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) *
          (_root_.TensorProduct.assoc ℚ ℚ _ _).symm
            ((Coalgebra.comul (R := ℚ)).lTensor ℚ (zmod2RatPartialCoaction a)) := fun a ↦ by
    rw [zmod2RatPartialCoaction_apply, zmod2RatPartialCoaction_apply, LinearMap.rTensor_tmul,
      zmod2RatPartialCoaction_apply, LinearMap.lTensor_tmul, zmod2Idemp_comul,
      _root_.TensorProduct.tmul_smul, _root_.TensorProduct.tmul_add, map_smul, map_add,
      _root_.TensorProduct.assoc_symm_tmul, _root_.TensorProduct.assoc_symm_tmul,
      mul_smul_comm, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, one_mul, mul_one,
      zmod2Idemp_mul_gen, ← _root_.TensorProduct.tmul_add, ← _root_.TensorProduct.tmul_smul]
    rfl
  refine ⟨⟨LinearMap.ext fun a ↦ by simp [zmod2Idemp_counit], fun a b ↦ by
    simp [zmod2Idemp_mul_self], hcoassoc⟩, fun a ↦ ?_⟩
  rw [hcoassoc a, mul_comm]

/-- `zmod2RatPartialCoaction` is not a global coaction, witnessing strictness of
`IsGlobalCoaction ⊂ IsSymmetricPartialCoaction` on nontrivial carriers. -/
theorem not_isGlobalCoaction_zmod2RatPartialCoaction :
    ¬ IsGlobalCoaction zmod2RatPartialCoaction := fun h ↦ by
  let b := MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ
  let gIdx : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have h1 := congrArg (LinearMap.tensorComponent (b.coord gIdx)) h.coact_one
  rw [zmod2RatPartialCoaction_apply, Algebra.TensorProduct.one_def,
    LinearMap.tensorComponent_tmul, LinearMap.tensorComponent_tmul] at h1
  have hcoord : ∀ y : Multiplicative (ZMod 2),
      b.coord gIdx (MonoidAlgebra.single y (1 : ℚ)) = if y = gIdx then 1 else 0 := fun y ↦ by
    rw [← MonoidAlgebra.basis_apply (R := Multiplicative (ZMod 2)) (k := ℚ) y,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hne : (1 : Multiplicative (ZMod 2)) ≠ gIdx := fun heq ↦ by
    have h0 : (0 : ZMod 2) = 1 := by simpa [gIdx] using congrArg Multiplicative.toAdd heq
    exact absurd h0 (by decide)
  have hL : b.coord gIdx zmod2Idemp = (1 / 2 : ℚ) := by
    rw [zmod2Idemp, map_smul, map_add, MonoidAlgebra.one_def, hcoord 1, hcoord gIdx]
    simp [hne]
  have hR : b.coord gIdx (1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) = 0 := by
    rw [MonoidAlgebra.one_def, hcoord 1]
    simp [hne]
  rw [hL, hR] at h1
  norm_num at h1

/-- The zero linear map is not a partial coaction on a nontrivial algebra. -/
theorem not_isPartialCoaction_zero_zmod2Rat :
    ¬ IsPartialCoaction (0 : ℚ →ₗ[ℚ] ℚ ⊗[ℚ] MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :=
  fun h ↦ by have := h.tensorComponent_counit 1; simp at this

/-- The dual coaction of `zmod2UpperTriangularPartialAction` is a valid partial right coaction on
the nontrivial algebra `upperTriangularRat`. -/
theorem isPartialCoaction_coactionDual_upperTriangular :
    IsPartialCoaction (coactionDualOfPartialAction zmod2UpperTriangularPartialAction) :=
  (isPartialAction_iff_isPartialCoaction_dual zmod2UpperTriangularPartialAction).mp
    isPartialAction_zmod2UpperTriangularPartialAction

/-- The dual coaction of `zmod2UpperTriangularPartialAction` is not symmetric, witnessing
strictness of `IsSymmetricPartialCoaction ⊂ IsPartialCoaction` on nontrivial carriers. -/
theorem not_isSymmetricPartialCoaction_coactionDual_upperTriangular :
    ¬ IsSymmetricPartialCoaction
      (coactionDualOfPartialAction zmod2UpperTriangularPartialAction) := fun h ↦
  not_isSymmetricPartialAction_zmod2UpperTriangularPartialAction
    ((isSymmetricPartialAction_iff_isSymmetricPartialCoaction_dual
      zmod2UpperTriangularPartialAction).mpr h)

/-- The zero bilinear map is not a dual bialgebra pairing on $\mathbb{Q}[C_2]$. -/
theorem not_isDualBialgPairing_zero_zmod2 :
    ¬ IsDualBialgPairing (0 : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ]
      MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ) := fun h ↦ by
  have := h.pair_one_left 1; simp at this

end Witnesses

end Bialgebra
