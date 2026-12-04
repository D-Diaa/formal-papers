module

public import PaperLib.Algebra.BrauerGroup.Azumaya
public import TauCeti.Algebra.BrauerGroup.BaseChange
public import TauCeti.Algebra.BrauerGroup.Real

/-!
# The Azumaya-Auslander-Goldman Brauer Group of a Commutative Ring

Following Auslander and Goldman, this module constructs the Brauer group of an arbitrary commutative
ring `R` from bundled Azumaya `R`-algebras modulo Morita-type endomorphism stabilization, proves its
abelian group laws and scalar-extension functoriality, establishes the canonical group isomorphism
with the classical Brauer group `BrauerGroup K` over any field `K`, and exhibits Hamilton's real
quaternions `ℍ[ℝ]` as a nontrivial order-`2` generator over `ℝ`.

## Main declarations

* `AzumayaAlg`: bundled Azumaya `R`-algebras (`AzumayaAlg.{u, v} R`), with constructors
  `AzumayaAlg.of`, `AzumayaAlg.base`, `AzumayaAlg.op`, `AzumayaAlg.tensorProduct`,
  `AzumayaAlg.baseChange`, `AzumayaAlg.moduleEnd`, and `AzumayaAlg.matrix`.
* `IsAzumayaBrauerEquivalent`: Azumaya Brauer equivalence `A ~_Az B` witnessed by finitely
  generated, projective, faithful `R`-modules `P, Q` and an `R`-algebra isomorphism
  `A ⊗[R] Module.End R P ≃ₐ[R] B ⊗[R] Module.End R Q`, together with `AzumayaAlg.brauerSetoid`.
* `AzumayaBrauerGroup`: the quotient of `AzumayaAlg.{u, u} R` by `IsAzumayaBrauerEquivalent`,
  equipped with `AzumayaBrauerGroup.mk`, `AzumayaBrauerGroup.inductionOn`,
  `AzumayaBrauerGroup.mk_eq_mk_iff`, and `CommGroup (AzumayaBrauerGroup R)`.
* `AzumayaBrauerGroup.mk_tensorProduct`, `AzumayaBrauerGroup.mk_base`, `AzumayaBrauerGroup.mk_op`,
  `AzumayaBrauerGroup.mk_tensorProduct_moduleEnd`, `AzumayaBrauerGroup.mk_moduleEnd`,
  `AzumayaBrauerGroup.mk_matrix`, `AzumayaBrauerGroup.mk_eq_one_iff`: group-law evaluations and
  triviality of projective endomorphism and matrix algebras.
* `AzumayaBrauerGroup.baseChange`, `AzumayaBrauerGroup.baseChange_mk`,
  `AzumayaBrauerGroup.baseChange_self`, `AzumayaBrauerGroup.baseChange_comp`: scalar-extension
  group homomorphism `AzumayaBrauerGroup R →* AzumayaBrauerGroup S` and functoriality laws.
* `AzumayaAlg.toCSA`, `AzumayaAlg.ofCSA`, `AzumayaAlg.equivCSA`,
  `isAzumayaBrauerEquivalent_iff_isBrauerEquivalent`, `AzumayaBrauerGroup.equivBrauerGroup`,
  `AzumayaBrauerGroup.baseChange_equivBrauerGroup`: canonical equivalence `AzumayaAlg K ≃ CSA K`,
  equivalence of Brauer relations, group isomorphism `AzumayaBrauerGroup K ≃* BrauerGroup K`, and
  naturality under field extensions.
* `isAzumaya_quaternion_real`, `AzumayaAlg.realQuaternion`,
  `AzumayaBrauerGroup.mk_realQuaternion_ne_one`, `AzumayaBrauerGroup.orderOf_mk_realQuaternion`,
  `AzumayaBrauerGroup.zpowers_mk_realQuaternion_eq_top`, `AzumayaBrauerGroup.realMulEquivZModTwo`:
  active nontrivial order-`2` generator witness over `ℝ`.
-/

public section

open scoped TensorProduct Quaternion

universe u v w

/-! ### Bundled Azumaya algebras over a commutative ring -/

/-- The type of bundled Azumaya algebras in universe `v` over a commutative ring `R` in universe
`u`, extending `AlgCat.{v} R` with an `IsAzumaya R carrier` instance in parallel with Mathlib's
`CSA.{u, v} K` over a field. -/
structure AzumayaAlg (R : Type u) [CommRing R] extends AlgCat.{v} R where
  /-- Every bundled `AzumayaAlg R` is an Azumaya `R`-algebra. -/
  [isAzumaya : IsAzumaya R carrier]

attribute [instance] AzumayaAlg.isAzumaya

namespace AzumayaAlg

/-- Coerce a bundled `AzumayaAlg R` to its underlying `Type v` carrier. -/
instance instCoeSort {R : Type u} [CommRing R] : CoeSort (AzumayaAlg.{u, v} R) (Type v) :=
  ⟨(·.carrier)⟩

section Constructors

variable (R : Type u) [CommRing R]

/-- Bundle an unbundled Azumaya `R`-algebra `A : Type v` as a term of `AzumayaAlg.{u, v} R`. -/
abbrev of (A : Type v) [Ring A] [Algebra R A] [IsAzumaya R A] : AzumayaAlg.{u, v} R where
  toAlgCat := AlgCat.of R A

/-- The underlying type of `AzumayaAlg.of R A` is definitionally `A`. -/
theorem coe_of (A : Type v) [Ring A] [Algebra R A] [IsAzumaya R A] :
    (of R A : Type v) = A :=
  rfl

/-- The commutative base ring `R` bundled as an Azumaya algebra over itself. -/
abbrev base : AzumayaAlg.{u, u} R :=
  of R R

variable {R} in
/-- The opposite algebra `Aᵐᵒᵖ` of a bundled Azumaya `R`-algebra `A`. -/
abbrev op (A : AzumayaAlg.{u, v} R) : AzumayaAlg.{u, v} R :=
  of R (A : Type v)ᵐᵒᵖ

variable {R} in
/-- The tensor product `A ⊗[R] B` of two bundled Azumaya `R`-algebras in the same universe. -/
abbrev tensorProduct (A B : AzumayaAlg.{u, v} R) : AzumayaAlg.{u, v} R :=
  of R (A ⊗[R] B)

variable {R} in
/-- Scalar extension `S ⊗[R] A` of a bundled Azumaya `R`-algebra `A` along a commutative
`R`-algebra `S`. -/
abbrev baseChange (S : Type w) [CommRing S] [Algebra R S] (A : AzumayaAlg.{u, v} R) :
    AzumayaAlg.{w, max w v} S :=
  of S (S ⊗[R] A)

/-- The endomorphism algebra `Module.End R P` of a finitely generated, projective, faithful
`R`-module `P` bundled as an Azumaya `R`-algebra. -/
abbrev moduleEnd (P : Type v) [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] [FaithfulSMul R P] : AzumayaAlg.{u, v} R :=
  let _ : IsAzumaya R (Module.End R P) := IsAzumaya.moduleEnd R P
  of R (Module.End R P)

/-- The `n × n` matrix algebra `Matrix (Fin n) (Fin n) R` (`n ≠ 0`) bundled as an Azumaya
`R`-algebra. -/
abbrev matrix (n : ℕ) [NeZero n] : AzumayaAlg.{u, u} R :=
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  let _ : IsAzumaya R (Matrix (Fin n) (Fin n) R) := IsAzumaya.matrix R (Fin n)
  of R (Matrix (Fin n) (Fin n) R)

end Constructors

end AzumayaAlg

/-! ### Azumaya Brauer equivalence and the Azumaya Brauer quotient -/

section Equivalence

variable {R : Type u} [CommRing R]

/-- Two bundled Azumaya `R`-algebras `A` and `B` in universe `v` are Azumaya Brauer equivalent if
there exist finitely generated, projective, faithful `R`-modules `P` and `Q` in universe `v` and an
`R`-algebra isomorphism `A ⊗[R] Module.End R P ≃ₐ[R] B ⊗[R] Module.End R Q`. -/
def IsAzumayaBrauerEquivalent (A B : AzumayaAlg.{u, v} R) : Prop :=
  ∃ (P Q : Type v) (_ : AddCommGroup P) (_ : Module R P) (_ : Module.Finite R P)
    (_ : Module.Projective R P) (_ : FaithfulSMul R P)
    (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module.Finite R Q)
    (_ : Module.Projective R Q) (_ : FaithfulSMul R Q),
    Nonempty (A ⊗[R] Module.End R P ≃ₐ[R] B ⊗[R] Module.End R Q)

/-- Defining characterization of `IsAzumayaBrauerEquivalent`. -/
theorem isAzumayaBrauerEquivalent_iff {A B : AzumayaAlg.{u, v} R} :
    IsAzumayaBrauerEquivalent A B ↔
      ∃ (P Q : Type v) (_ : AddCommGroup P) (_ : Module R P) (_ : Module.Finite R P)
        (_ : Module.Projective R P) (_ : FaithfulSMul R P)
        (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module.Finite R Q)
        (_ : Module.Projective R Q) (_ : FaithfulSMul R Q),
        Nonempty (A ⊗[R] Module.End R P ≃ₐ[R] B ⊗[R] Module.End R Q) :=
  Iff.rfl

namespace IsAzumayaBrauerEquivalent

/-- Any `R`-algebra isomorphism `A ≃ₐ[R] B` between Azumaya `R`-algebras induces an Azumaya Brauer
equivalence. -/
theorem of_algEquiv {A B : AzumayaAlg.{u, v} R} (e : A ≃ₐ[R] B) :
    IsAzumayaBrauerEquivalent A B :=
  ⟨A, A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨Algebra.TensorProduct.congr e AlgEquiv.refl⟩⟩

/-- Reflexivity of `IsAzumayaBrauerEquivalent`, witnessed on `A : Type v` (and at `v ≥ u`, also
witnessed on the universe lift `ULift.{v} R` of the unit `R`-module `R`). -/
@[refl]
theorem refl (A : AzumayaAlg.{u, v} R) : IsAzumayaBrauerEquivalent A A :=
  of_algEquiv AlgEquiv.refl

/-- Symmetry of `IsAzumayaBrauerEquivalent`. -/
@[symm]
theorem symm {A B : AzumayaAlg.{u, v} R} (h : IsAzumayaBrauerEquivalent A B) :
    IsAzumayaBrauerEquivalent B A := by
  obtain ⟨P, Q, _, _, _, _, _, _, _, _, _, _, ⟨e⟩⟩ := h
  exact ⟨Q, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ⟨e.symm⟩⟩

/-- Transitivity of `IsAzumayaBrauerEquivalent`, combining module witnesses by tensor product via
`LinearMap.tensorProductEndAlgEquiv` and `Module.Projective.faithfulSMul_tensorProduct`. -/
@[trans]
theorem trans {A B C : AzumayaAlg.{u, v} R} (hAB : IsAzumayaBrauerEquivalent A B)
    (hBC : IsAzumayaBrauerEquivalent B C) :
    IsAzumayaBrauerEquivalent A C := by
  obtain ⟨P₁, Q₁, _, _, _, _, _, _, _, _, _, _, ⟨e₁⟩⟩ := hAB
  obtain ⟨P₂, Q₂, _, _, _, _, _, _, _, _, _, _, ⟨e₂⟩⟩ := hBC
  let _ : FaithfulSMul R (P₁ ⊗[R] P₂) := Module.Projective.faithfulSMul_tensorProduct R P₁ P₂
  let _ : FaithfulSMul R (Q₂ ⊗[R] Q₁) := Module.Projective.faithfulSMul_tensorProduct R Q₂ Q₁
  refine ⟨P₁ ⊗[R] P₂, Q₂ ⊗[R] Q₁, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  let lhs : A ⊗[R] Module.End R (P₁ ⊗[R] P₂) ≃ₐ[R]
      (A ⊗[R] Module.End R P₁) ⊗[R] Module.End R P₂ :=
    (Algebra.TensorProduct.congr AlgEquiv.refl
      (LinearMap.tensorProductEndAlgEquiv R P₁ P₂).symm).trans
      (Algebra.TensorProduct.assoc R R R A (Module.End R P₁) (Module.End R P₂)).symm
  let mid : (B ⊗[R] Module.End R Q₁) ⊗[R] Module.End R P₂ ≃ₐ[R]
      (B ⊗[R] Module.End R P₂) ⊗[R] Module.End R Q₁ :=
    (Algebra.TensorProduct.assoc R R R B (Module.End R Q₁) (Module.End R P₂)).trans <|
      (Algebra.TensorProduct.congr AlgEquiv.refl
        (Algebra.TensorProduct.comm R (Module.End R Q₁) (Module.End R P₂))).trans
        (Algebra.TensorProduct.assoc R R R B (Module.End R P₂) (Module.End R Q₁)).symm
  let rhs : (C ⊗[R] Module.End R Q₂) ⊗[R] Module.End R Q₁ ≃ₐ[R]
      C ⊗[R] Module.End R (Q₂ ⊗[R] Q₁) :=
    (Algebra.TensorProduct.assoc R R R C (Module.End R Q₂) (Module.End R Q₁)).trans
      (Algebra.TensorProduct.congr AlgEquiv.refl (LinearMap.tensorProductEndAlgEquiv R Q₂ Q₁))
  exact lhs.trans ((Algebra.TensorProduct.congr e₁ AlgEquiv.refl).trans
    (mid.trans ((Algebra.TensorProduct.congr e₂ AlgEquiv.refl).trans rhs)))

variable (R) in
/-- `IsAzumayaBrauerEquivalent` is an equivalence relation on `AzumayaAlg.{u, v} R`. -/
theorem equivalence : Equivalence (IsAzumayaBrauerEquivalent.{u, v} (R := R)) :=
  ⟨refl, symm, trans⟩

/-- Tensor product of Azumaya `R`-algebras respects `IsAzumayaBrauerEquivalent`. -/
theorem tensorProduct_congr {A₁ B₁ A₂ B₂ : AzumayaAlg.{u, v} R}
    (h₁ : IsAzumayaBrauerEquivalent A₁ B₁) (h₂ : IsAzumayaBrauerEquivalent A₂ B₂) :
    IsAzumayaBrauerEquivalent (AzumayaAlg.tensorProduct A₁ A₂)
      (AzumayaAlg.tensorProduct B₁ B₂) := by
  obtain ⟨P₁, Q₁, _, _, _, _, _, _, _, _, _, _, ⟨e₁⟩⟩ := h₁
  obtain ⟨P₂, Q₂, _, _, _, _, _, _, _, _, _, _, ⟨e₂⟩⟩ := h₂
  let _ : FaithfulSMul R (P₁ ⊗[R] P₂) := Module.Projective.faithfulSMul_tensorProduct R P₁ P₂
  let _ : FaithfulSMul R (Q₁ ⊗[R] Q₂) := Module.Projective.faithfulSMul_tensorProduct R Q₁ Q₂
  refine ⟨P₁ ⊗[R] P₂, Q₁ ⊗[R] Q₂, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  let swapL : (A₁ ⊗[R] A₂) ⊗[R] Module.End R (P₁ ⊗[R] P₂) ≃ₐ[R]
      (A₁ ⊗[R] Module.End R P₁) ⊗[R] (A₂ ⊗[R] Module.End R P₂) :=
    (Algebra.TensorProduct.congr AlgEquiv.refl
      (LinearMap.tensorProductEndAlgEquiv R P₁ P₂).symm).trans
      (Algebra.TensorProduct.tensorTensorTensorComm R R R R A₁ A₂
        (Module.End R P₁) (Module.End R P₂))
  let swapR : (B₁ ⊗[R] Module.End R Q₁) ⊗[R] (B₂ ⊗[R] Module.End R Q₂) ≃ₐ[R]
      (B₁ ⊗[R] B₂) ⊗[R] Module.End R (Q₁ ⊗[R] Q₂) :=
    (Algebra.TensorProduct.tensorTensorTensorComm R R R R B₁ (Module.End R Q₁)
      B₂ (Module.End R Q₂)).trans
      (Algebra.TensorProduct.congr AlgEquiv.refl (LinearMap.tensorProductEndAlgEquiv R Q₁ Q₂))
  exact swapL.trans ((Algebra.TensorProduct.congr e₁ e₂).trans swapR)

/-- Passing to opposite Azumaya algebras respects `IsAzumayaBrauerEquivalent`, using dual modules
via `LinearMap.endMulOppositeAlgEquivDualEnd` and `Module.Projective.faithfulSMul_dual` (and
`dualTensorHomEquiv` with `A` and `B` to keep module witnesses in universe `v`). -/
theorem op_congr {A B : AzumayaAlg.{u, v} R} (h : IsAzumayaBrauerEquivalent A B) :
    IsAzumayaBrauerEquivalent A.op B.op := by
  obtain ⟨P, Q, _, _, _, _, _, _, _, _, _, _, ⟨e⟩⟩ := h
  let _ : FaithfulSMul R (Module.Dual R P) := Module.Projective.faithfulSMul_dual R P
  let _ : FaithfulSMul R (Module.Dual R Q) := Module.Projective.faithfulSMul_dual R Q
  let P' : Type v := P →ₗ[R] A
  let Q' : Type v := Q →ₗ[R] B
  let eP' : Module.Dual R P ⊗[R] A ≃ₗ[R] P' := dualTensorHomEquiv R P A
  let eQ' : Module.Dual R Q ⊗[R] B ≃ₗ[R] Q' := dualTensorHomEquiv R Q B
  let _ : FaithfulSMul R (Module.Dual R P ⊗[R] A) :=
    Module.Projective.faithfulSMul_tensorProduct R (Module.Dual R P) A
  let _ : FaithfulSMul R (Module.Dual R Q ⊗[R] B) :=
    Module.Projective.faithfulSMul_tensorProduct R (Module.Dual R Q) B
  let _ : Module.Finite R P' := Module.Finite.equiv eP'
  let _ : Module.Projective R P' := Module.Projective.of_equiv eP'
  let _ : FaithfulSMul R P' :=
    ⟨fun {r₁ r₂} hr ↦ eq_of_smul_eq_smul (α := Module.Dual R P ⊗[R] A) fun z ↦
      eP'.injective (by simpa using hr (eP' z))⟩
  let _ : Module.Finite R Q' := Module.Finite.equiv eQ'
  let _ : Module.Projective R Q' := Module.Projective.of_equiv eQ'
  let _ : FaithfulSMul R Q' :=
    ⟨fun {r₁ r₂} hr ↦ eq_of_smul_eq_smul (α := Module.Dual R Q ⊗[R] B) fun z ↦
      eQ'.injective (by simpa using hr (eQ' z))⟩
  let endP' : Module.End R P' ≃ₐ[R] Module.End R (Module.Dual R P) ⊗[R] Module.End R A :=
    eP'.symm.conjAlgEquiv R |>.trans
      (LinearMap.tensorProductEndAlgEquiv R (Module.Dual R P) A).symm
  let endQ' : Module.End R (Module.Dual R Q) ⊗[R] Module.End R B ≃ₐ[R] Module.End R Q' :=
    (LinearMap.tensorProductEndAlgEquiv R (Module.Dual R Q) B).trans (eQ'.conjAlgEquiv R)
  let opP : A.op ⊗[R] Module.End R (Module.Dual R P) ≃ₐ[R] (A ⊗[R] Module.End R P)ᵐᵒᵖ :=
    (Algebra.TensorProduct.congr AlgEquiv.refl
      (LinearMap.endMulOppositeAlgEquivDualEnd R P).symm).trans
      (Algebra.TensorProduct.opAlgEquiv R R A (Module.End R P))
  let opQ : (B ⊗[R] Module.End R Q)ᵐᵒᵖ ≃ₐ[R] B.op ⊗[R] Module.End R (Module.Dual R Q) :=
    (Algebra.TensorProduct.opAlgEquiv R R B (Module.End R Q)).symm.trans
      (Algebra.TensorProduct.congr AlgEquiv.refl (LinearMap.endMulOppositeAlgEquivDualEnd R Q))
  let s1 : A.op ⊗[R] Module.End R P' ≃ₐ[R]
      (A.op ⊗[R] Module.End R (Module.Dual R P)) ⊗[R] Module.End R A :=
    (Algebra.TensorProduct.congr AlgEquiv.refl endP').trans
      (Algebra.TensorProduct.assoc R R R A.op (Module.End R (Module.Dual R P))
        (Module.End R A)).symm
  let s12 : (A.op ⊗[R] Module.End R P') ⊗[R] Module.End R B ≃ₐ[R]
      (A.op ⊗[R] Module.End R (Module.Dual R P)) ⊗[R] (Module.End R A ⊗[R] Module.End R B) :=
    (Algebra.TensorProduct.congr s1 AlgEquiv.refl).trans
      (Algebra.TensorProduct.assoc R R R (A.op ⊗[R] Module.End R (Module.Dual R P))
        (Module.End R A) (Module.End R B))
  let sMid : (A.op ⊗[R] Module.End R (Module.Dual R P)) ⊗[R]
        (Module.End R A ⊗[R] Module.End R B) ≃ₐ[R]
      (B.op ⊗[R] Module.End R (Module.Dual R Q)) ⊗[R]
        (Module.End R B ⊗[R] Module.End R A) :=
    Algebra.TensorProduct.congr (opP.trans ((AlgEquiv.op e).trans opQ))
      (Algebra.TensorProduct.comm R (Module.End R A) (Module.End R B))
  let s3 : (B.op ⊗[R] Module.End R (Module.Dual R Q)) ⊗[R] Module.End R B ≃ₐ[R]
      B.op ⊗[R] Module.End R Q' :=
    (Algebra.TensorProduct.assoc R R R B.op (Module.End R (Module.Dual R Q))
      (Module.End R B)).trans (Algebra.TensorProduct.congr AlgEquiv.refl endQ')
  let s23 : (B.op ⊗[R] Module.End R (Module.Dual R Q)) ⊗[R]
        (Module.End R B ⊗[R] Module.End R A) ≃ₐ[R]
      (B.op ⊗[R] Module.End R Q') ⊗[R] Module.End R A :=
    (Algebra.TensorProduct.assoc R R R (B.op ⊗[R] Module.End R (Module.Dual R Q))
      (Module.End R B) (Module.End R A)).symm.trans
      (Algebra.TensorProduct.congr s3 AlgEquiv.refl)
  let stepAB : (A.op ⊗[R] Module.End R P') ⊗[R] Module.End R B ≃ₐ[R]
      (B.op ⊗[R] Module.End R Q') ⊗[R] Module.End R A :=
    s12.trans (sMid.trans s23)
  let _ : FaithfulSMul R (P' ⊗[R] B) := Module.Projective.faithfulSMul_tensorProduct R P' B
  let _ : FaithfulSMul R (Q' ⊗[R] A) := Module.Projective.faithfulSMul_tensorProduct R Q' A
  refine ⟨P' ⊗[R] B, Q' ⊗[R] A, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  let wrapL : A.op ⊗[R] Module.End R (P' ⊗[R] B) ≃ₐ[R]
      (A.op ⊗[R] Module.End R P') ⊗[R] Module.End R B :=
    (Algebra.TensorProduct.congr AlgEquiv.refl
      (LinearMap.tensorProductEndAlgEquiv R P' B).symm).trans
      (Algebra.TensorProduct.assoc R R R A.op (Module.End R P') (Module.End R B)).symm
  let wrapR : (B.op ⊗[R] Module.End R Q') ⊗[R] Module.End R A ≃ₐ[R]
      B.op ⊗[R] Module.End R (Q' ⊗[R] A) :=
    (Algebra.TensorProduct.assoc R R R B.op (Module.End R Q') (Module.End R A)).trans
      (Algebra.TensorProduct.congr AlgEquiv.refl (LinearMap.tensorProductEndAlgEquiv R Q' A))
  exact wrapL.trans (stepAB.trans wrapR)

/-- Scalar extension along any commutative `R`-algebra `S` respects `IsAzumayaBrauerEquivalent`. -/
theorem baseChange_congr (S : Type w) [CommRing S] [Algebra R S] {A B : AzumayaAlg.{u, v} R}
    (h : IsAzumayaBrauerEquivalent A B) :
    IsAzumayaBrauerEquivalent (A.baseChange S) (B.baseChange S) := by
  obtain ⟨P, Q, _, _, _, _, _, _, _, _, _, _, ⟨e⟩⟩ := h
  let _ : FaithfulSMul S (S ⊗[R] P) := Module.Projective.faithfulSMul_baseChange R P S
  let _ : FaithfulSMul S (S ⊗[R] Q) := Module.Projective.faithfulSMul_baseChange R Q S
  refine ⟨S ⊗[R] P, S ⊗[R] Q, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  let lhs : (S ⊗[R] A) ⊗[S] Module.End S (S ⊗[R] P) ≃ₐ[S] S ⊗[R] (A ⊗[R] Module.End R P) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : S ⊗[R] A ≃ₐ[S] S ⊗[R] A)
      (LinearMap.baseChangeEndAlgEquiv R S P).symm).trans
      (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv R S A (Module.End R P)).symm
  let rhs : S ⊗[R] (B ⊗[R] Module.End R Q) ≃ₐ[S] (S ⊗[R] B) ⊗[S] Module.End S (S ⊗[R] Q) :=
    (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv R S B (Module.End R Q)).trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : S ⊗[R] B ≃ₐ[S] S ⊗[R] B)
        (LinearMap.baseChangeEndAlgEquiv R S Q))
  exact lhs.trans ((Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e).trans rhs)

/-- Tensoring an Azumaya `R`-algebra `A` with `Module.End R P` for any finitely generated,
projective, faithful `R`-module `P` preserves its Azumaya Brauer equivalence class. -/
theorem tensorProduct_moduleEnd (A : AzumayaAlg.{u, v} R) (P : Type v) [AddCommGroup P]
    [Module R P] [Module.Finite R P] [Module.Projective R P] [FaithfulSMul R P] :
    IsAzumayaBrauerEquivalent (AzumayaAlg.tensorProduct A (AzumayaAlg.moduleEnd R P)) A := by
  let _ : FaithfulSMul R (P ⊗[R] A) := Module.Projective.faithfulSMul_tensorProduct R P A
  refine ⟨A, P ⊗[R] A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  exact (Algebra.TensorProduct.assoc R R R A (Module.End R P) (Module.End R A)).trans
    (Algebra.TensorProduct.congr AlgEquiv.refl (LinearMap.tensorProductEndAlgEquiv R P A))

/-- For any Azumaya `R`-algebra `A` in the universe of `R`, `Aᵐᵒᵖ ⊗[R] A` is Azumaya Brauer
equivalent to `R`, via `A ⊗[R] Aᵐᵒᵖ ≃ₐ[R] Module.End R A`. -/
theorem op_tensorProduct_self (A : AzumayaAlg.{u, u} R) :
    IsAzumayaBrauerEquivalent (AzumayaAlg.tensorProduct A.op A) (AzumayaAlg.base R) := by
  refine ⟨R, A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  let endSelf : Module.End R R ≃ₐ[R] R :=
    (AlgEquiv.moduleEndSelf R).symm.trans (AlgEquiv.toOpposite R R).symm
  let e1 : (A.op ⊗[R] A) ⊗[R] Module.End R R ≃ₐ[R] A ⊗[R] (A : Type u)ᵐᵒᵖ :=
    (Algebra.TensorProduct.congr (Algebra.TensorProduct.comm R A.op A) endSelf).trans
      (Algebra.TensorProduct.rid R R (A ⊗[R] (A : Type u)ᵐᵒᵖ))
  let e2 : A ⊗[R] (A : Type u)ᵐᵒᵖ ≃ₐ[R] R ⊗[R] Module.End R A :=
    (TauCeti.Algebra.tensorOpAlgEquivEnd R A).trans
      (Algebra.TensorProduct.lid R (Module.End R A)).symm
  exact e1.trans e2

end IsAzumayaBrauerEquivalent

variable (R) in
/-- The `Setoid` on `AzumayaAlg.{u, v} R` defined by `IsAzumayaBrauerEquivalent`. -/
@[instance_reducible]
def AzumayaAlg.brauerSetoid : Setoid (AzumayaAlg.{u, v} R) where
  r := IsAzumayaBrauerEquivalent
  iseqv := IsAzumayaBrauerEquivalent.equivalence R

/-- Two bundled Azumaya `R`-algebras are related by `AzumayaAlg.brauerSetoid R` if and only if
they satisfy `IsAzumayaBrauerEquivalent`. -/
@[simp, grind =]
theorem AzumayaAlg.brauerSetoid_rel_iff {A B : AzumayaAlg.{u, v} R} :
    (AzumayaAlg.brauerSetoid R).r A B ↔ IsAzumayaBrauerEquivalent A B :=
  Iff.rfl

variable (R) in
/-- The Azumaya-Auslander-Goldman Brauer group `Br_Az(R)` of a commutative ring `R : Type u`,
defined as the quotient of bundled Azumaya `R`-algebras in universe `u` modulo
`IsAzumayaBrauerEquivalent` (matching Mathlib's `BrauerGroup`). -/
abbrev AzumayaBrauerGroup : Type (u + 1) :=
  Quotient (AzumayaAlg.brauerSetoid.{u, u} R)

end Equivalence

/-! ### Abelian group structure and scalar-extension functoriality -/

namespace AzumayaBrauerGroup

section GroupStructure

variable {R : Type u} [CommRing R]

/-- The Azumaya Brauer class `[A]_Az` of a bundled Azumaya `R`-algebra `A : AzumayaAlg.{u, u} R`
(matching `TauCeti.BrauerGroup.mk`). -/
@[expose]
def mk (A : AzumayaAlg.{u, u} R) : AzumayaBrauerGroup R :=
  Quotient.mk (AzumayaAlg.brauerSetoid.{u, u} R) A

/-- Definitional unfolding of `AzumayaBrauerGroup.mk`. -/
theorem mk_def (A : AzumayaAlg.{u, u} R) :
    mk A = Quotient.mk (AzumayaAlg.brauerSetoid.{u, u} R) A :=
  rfl

/-- Quotient induction principle for `AzumayaBrauerGroup R`. -/
@[elab_as_elim]
protected theorem inductionOn {motive : AzumayaBrauerGroup R → Prop} (x : AzumayaBrauerGroup R)
    (h : ∀ A : AzumayaAlg.{u, u} R, motive (mk A)) : motive x :=
  Quotient.inductionOn x h

/-- Two Azumaya `R`-algebras define the same class in `AzumayaBrauerGroup R` if and only if they
are Azumaya Brauer equivalent. -/
@[simp, grind =]
theorem mk_eq_mk_iff {A B : AzumayaAlg.{u, u} R} :
    mk A = mk B ↔ IsAzumayaBrauerEquivalent A B :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

/-- Isomorphic Azumaya `R`-algebras define equal classes in `AzumayaBrauerGroup R`. -/
theorem mk_eq_mk_of_algEquiv {A B : AzumayaAlg.{u, u} R} (e : A ≃ₐ[R] B) :
    mk A = mk B :=
  mk_eq_mk_iff.mpr (IsAzumayaBrauerEquivalent.of_algEquiv e)

/-- Abelian group structure on `AzumayaBrauerGroup R`: multiplication is induced by `⊗[R]`, the
identity element is `[R]_Az`, and inversion is induced by passing to the opposite algebra `Aᵐᵒᵖ`. -/
instance instCommGroup : CommGroup (AzumayaBrauerGroup R) where
  mul x y := Quotient.liftOn₂ x y (fun A B ↦ mk (AzumayaAlg.tensorProduct A B))
    fun _ _ _ _ h₁ h₂ ↦ mk_eq_mk_iff.mpr (IsAzumayaBrauerEquivalent.tensorProduct_congr
      ((AzumayaAlg.brauerSetoid_rel_iff).mp h₁) ((AzumayaAlg.brauerSetoid_rel_iff).mp h₂))
  one := mk (AzumayaAlg.base R)
  inv x := Quotient.liftOn x (fun A : AzumayaAlg.{u, u} R ↦ mk A.op)
    fun _ _ h ↦ mk_eq_mk_iff.mpr
      (IsAzumayaBrauerEquivalent.op_congr ((AzumayaAlg.brauerSetoid_rel_iff).mp h))
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun A B C ↦
    mk_eq_mk_of_algEquiv
      (A := AzumayaAlg.tensorProduct (AzumayaAlg.tensorProduct A B) C)
      (B := AzumayaAlg.tensorProduct A (AzumayaAlg.tensorProduct B C))
      (Algebra.TensorProduct.assoc R R R A B C)
  mul_comm x y := Quotient.inductionOn₂ x y fun A B ↦
    mk_eq_mk_of_algEquiv
      (A := AzumayaAlg.tensorProduct A B) (B := AzumayaAlg.tensorProduct B A)
      (Algebra.TensorProduct.comm R A B)
  one_mul x := Quotient.inductionOn x fun A ↦
    mk_eq_mk_of_algEquiv
      (A := AzumayaAlg.tensorProduct (AzumayaAlg.base R) A) (B := A)
      (Algebra.TensorProduct.lid R A)
  mul_one x := Quotient.inductionOn x fun A ↦
    mk_eq_mk_of_algEquiv
      (A := AzumayaAlg.tensorProduct A (AzumayaAlg.base R)) (B := A)
      (Algebra.TensorProduct.rid R R A)
  inv_mul_cancel x := Quotient.inductionOn x fun A ↦
    mk_eq_mk_iff.mpr (IsAzumayaBrauerEquivalent.op_tensorProduct_self A)

/-- Multiplication in `AzumayaBrauerGroup R` is induced by `AzumayaAlg.tensorProduct`. -/
@[simp]
theorem mk_tensorProduct (A B : AzumayaAlg.{u, u} R) :
    mk (AzumayaAlg.tensorProduct A B) = mk A * mk B :=
  rfl

/-- The class of the base ring `R` is the identity `1` of `AzumayaBrauerGroup R`. -/
@[simp]
theorem mk_base : mk (AzumayaAlg.base R) = 1 :=
  rfl

/-- The class of the opposite Azumaya algebra `Aᵐᵒᵖ` is `(mk A)⁻¹` in `AzumayaBrauerGroup R`. -/
@[simp]
theorem mk_op (A : AzumayaAlg.{u, u} R) : mk A.op = (mk A)⁻¹ :=
  rfl

/-- Tensoring an Azumaya `R`-algebra `A` with `Module.End R P` for any finitely generated,
projective, faithful `R`-module `P` leaves its class in `AzumayaBrauerGroup R` unchanged. -/
theorem mk_tensorProduct_moduleEnd (A : AzumayaAlg.{u, u} R) (P : Type u) [AddCommGroup P]
    [Module R P] [Module.Finite R P] [Module.Projective R P] [FaithfulSMul R P] :
    mk (AzumayaAlg.tensorProduct A (AzumayaAlg.moduleEnd R P)) = mk A :=
  mk_eq_mk_iff.mpr (IsAzumayaBrauerEquivalent.tensorProduct_moduleEnd A P)

variable (R) in
/-- For any finitely generated, projective, faithful `R`-module `P`, the endomorphism algebra
`Module.End R P` represents the trivial class `1` in `AzumayaBrauerGroup R`. -/
@[simp]
theorem mk_moduleEnd (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] [FaithfulSMul R P] :
    mk (AzumayaAlg.moduleEnd R P) = 1 := by
  have h := mk_tensorProduct_moduleEnd (AzumayaAlg.base R) P
  rwa [mk_tensorProduct, mk_base, one_mul] at h

variable (R) in
/-- Every positive-size matrix algebra `Matrix (Fin n) (Fin n) R` (`[NeZero n]`) represents the
trivial class `1` in `AzumayaBrauerGroup R`. -/
@[simp]
theorem mk_matrix (n : ℕ) [NeZero n] : mk (AzumayaAlg.matrix R n) = 1 := by
  have i0 : Fin n := ⟨0, NeZero.pos n⟩
  let _ : FaithfulSMul R (Fin n → R) :=
    ⟨fun {r₁ r₂} h ↦ by simpa using congrFun (h (fun _ ↦ 1)) i0⟩
  rw [mk_eq_mk_of_algEquiv (A := AzumayaAlg.matrix R n)
    (B := AzumayaAlg.moduleEnd R (Fin n → R)) Matrix.toLinAlgEquiv', mk_moduleEnd]

/-- An Azumaya `R`-algebra `A` represents `1` in `AzumayaBrauerGroup R` if and only if `A` is
Azumaya Brauer equivalent to `R`, equivalently if `A ⊗[R] Module.End R P ≃ₐ[R] Module.End R Q` for
some finitely generated, projective, faithful `R`-modules `P, Q`. -/
theorem mk_eq_one_iff {A : AzumayaAlg.{u, u} R} :
    mk A = 1 ↔
      ∃ (P Q : Type u) (_ : AddCommGroup P) (_ : Module R P) (_ : Module.Finite R P)
        (_ : Module.Projective R P) (_ : FaithfulSMul R P)
        (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module.Finite R Q)
        (_ : Module.Projective R Q) (_ : FaithfulSMul R Q),
        Nonempty (A ⊗[R] Module.End R P ≃ₐ[R] Module.End R Q) := by
  rw [← mk_base, mk_eq_mk_iff, isAzumayaBrauerEquivalent_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨P, Q, _, _, _, _, _, _, _, _, _, _, ⟨e⟩⟩
    exact ⟨P, Q, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
      ⟨e.trans (Algebra.TensorProduct.lid R (Module.End R Q))⟩⟩
  · rintro ⟨P, Q, _, _, _, _, _, _, _, _, _, _, ⟨e⟩⟩
    exact ⟨P, Q, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
      ⟨e.trans (Algebra.TensorProduct.lid R (Module.End R Q)).symm⟩⟩

end GroupStructure

section Functoriality

/-- Scalar extension `A ↦ S ⊗[R] A` descends to a group homomorphism
`AzumayaBrauerGroup R →* AzumayaBrauerGroup S` for any commutative `R`-algebra `S` in the same
universe. -/
def baseChange (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    AzumayaBrauerGroup R →* AzumayaBrauerGroup S where
  toFun x := Quotient.liftOn x (fun A ↦ mk (A.baseChange S))
    fun _ _ h ↦ Quotient.sound (IsAzumayaBrauerEquivalent.baseChange_congr S h)
  map_one' :=
    mk_eq_mk_of_algEquiv (A := (AzumayaAlg.base R).baseChange S) (B := AzumayaAlg.base S)
      (Algebra.TensorProduct.rid R S S)
  map_mul' x y := Quotient.inductionOn₂ x y fun A B ↦
    mk_eq_mk_of_algEquiv
      (A := (AzumayaAlg.tensorProduct A B).baseChange S)
      (B := AzumayaAlg.tensorProduct (A.baseChange S) (B.baseChange S))
      (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv R S A B)

/-- `AzumayaBrauerGroup.baseChange R S` sends the class of `A` to the class of `S ⊗[R] A`. -/
@[simp]
theorem baseChange_mk (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (A : AzumayaAlg.{u, u} R) :
    baseChange R S (mk A) = mk (A.baseChange S) :=
  (rfl)

/-- Base change along the identity `R`-algebra `R` is the identity homomorphism. -/
@[simp, grind =]
theorem baseChange_self (R : Type u) [CommRing R] :
    baseChange R R = MonoidHom.id (AzumayaBrauerGroup R) := by
  ext x
  induction x using AzumayaBrauerGroup.inductionOn with
  | h A =>
    simp only [baseChange_mk, MonoidHom.id_apply]
    exact mk_eq_mk_of_algEquiv (A := A.baseChange R) (B := A) (Algebra.TensorProduct.lid R A)

/-- Base change composes functorially along any scalar tower `R → S → T` of commutative rings. -/
@[simp, grind =]
theorem baseChange_comp (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] :
    (baseChange S T).comp (baseChange R S) = baseChange R T := by
  ext x
  induction x using AzumayaBrauerGroup.inductionOn with
  | h A =>
    simp only [MonoidHom.comp_apply, baseChange_mk]
    exact mk_eq_mk_of_algEquiv (A := (A.baseChange S).baseChange T) (B := A.baseChange T)
      (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R S A T)

end Functoriality

end AzumayaBrauerGroup

/-! ### Canonical comparison `AzumayaBrauerGroup K ≃* BrauerGroup K` over a field -/

section FieldComparison

namespace AzumayaAlg

variable {K : Type u} [Field K]

/-- View a bundled Azumaya algebra over a field `K` as a bundled finite-dimensional central simple
`K`-algebra (`CSA.{u, v} K`). -/
abbrev toCSA (A : AzumayaAlg.{u, v} K) : CSA.{u, v} K :=
  let h := (isAzumaya_iff_isCentral_and_isSimpleRing_and_finiteDimensional (K := K) (A := A)).mp
    inferInstance
  let _ : Algebra.IsCentral K A := h.1
  let _ : IsSimpleRing A := h.2.1
  let _ : FiniteDimensional K A := h.2.2
  { toAlgCat := A.toAlgCat }

/-- View a bundled finite-dimensional central simple `K`-algebra (`CSA.{u, v} K`) as a bundled
Azumaya `K`-algebra (`AzumayaAlg.{u, v} K`). -/
abbrev ofCSA (B : CSA.{u, v} K) : AzumayaAlg.{u, v} K :=
  let _ : IsAzumaya K B :=
    (isAzumaya_iff_isCentral_and_isSimpleRing_and_finiteDimensional (K := K) (A := B)).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  { toAlgCat := B.toAlgCat }

/-- Underlying carrier of `AzumayaAlg.toCSA A` is `A`. -/
theorem coe_toCSA (A : AzumayaAlg.{u, v} K) : (A.toCSA : Type v) = A :=
  rfl

/-- Underlying carrier of `AzumayaAlg.ofCSA B` is `B`. -/
theorem coe_ofCSA (B : CSA.{u, v} K) : (ofCSA B : Type v) = B :=
  rfl

/-- `AzumayaAlg.ofCSA` is a left inverse to `AzumayaAlg.toCSA`. -/
theorem ofCSA_toCSA (A : AzumayaAlg.{u, v} K) : ofCSA A.toCSA = A := by
  cases A
  rfl

/-- `AzumayaAlg.toCSA` is a left inverse to `AzumayaAlg.ofCSA`. -/
theorem toCSA_ofCSA (B : CSA.{u, v} K) : (ofCSA B).toCSA = B := by
  cases B
  rfl

variable (K) in
/-- Bundled Azumaya `K`-algebras in universe `v` are canonically in bijection with bundled
finite-dimensional central simple `K`-algebras `CSA.{u, v} K`. -/
def equivCSA : AzumayaAlg.{u, v} K ≃ CSA.{u, v} K where
  toFun := toCSA
  invFun := ofCSA
  left_inv := ofCSA_toCSA
  right_inv := toCSA_ofCSA

/-- Forward direction of `AzumayaAlg.equivCSA` is `AzumayaAlg.toCSA`. -/
@[simp]
theorem equivCSA_apply (A : AzumayaAlg.{u, v} K) : equivCSA K A = A.toCSA :=
  (rfl)

/-- Inverse direction of `AzumayaAlg.equivCSA` is `AzumayaAlg.ofCSA`. -/
@[simp]
theorem equivCSA_symm_apply (B : CSA.{u, v} K) : (equivCSA K).symm B = ofCSA B :=
  (rfl)

end AzumayaAlg

private lemma nontrivial_of_faithfulSMul {K P : Type*} [Field K] [AddCommGroup P] [Module K P]
    [FaithfulSMul K P] : Nontrivial P := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact one_ne_zero (α := K) (eq_of_smul_eq_smul (α := P) fun _ ↦ Subsingleton.elim _ _)

private noncomputable abbrev finDimVectorSpaceInUniv {K : Type u} [Field K]
    (A : AzumayaAlg.{u, v} K) (m : ℕ) : Type v :=
  let _ : Nontrivial A := (IsAzumaya.nontrivial_iff (R := K) (A := A)).mpr inferInstance
  Fin m → ↥(Submodule.span K {(Classical.choose (exists_ne (0 : A)))})

private noncomputable def finDimVectorSpaceBasis {K : Type u} [Field K] (A : AzumayaAlg.{u, v} K)
    (m : ℕ) : Module.Basis (Fin m) K (finDimVectorSpaceInUniv A m) :=
  let _ : Nontrivial A := (IsAzumaya.nontrivial_iff (R := K) (A := A)).mpr inferInstance
  let a₀ : A := Classical.choose (exists_ne (0 : A))
  have ha₀ : a₀ ≠ 0 := Classical.choose_spec (exists_ne (0 : A))
  let e1 : K ≃ₗ[K] ↥(Submodule.span K {a₀}) :=
    LinearEquiv.toSpanNonzeroSingleton K A a₀ ha₀
  (Pi.basisFun K (Fin m)).map (LinearEquiv.piCongrRight fun _ : Fin m ↦ e1)

/-- Over a field `K`, two Azumaya `K`-algebras in universe `v` are Azumaya Brauer equivalent if and
only if their corresponding central simple `K`-algebras are Brauer equivalent. -/
theorem isAzumayaBrauerEquivalent_iff_isBrauerEquivalent {K : Type u} [Field K]
    {A B : AzumayaAlg.{u, v} K} :
    IsAzumayaBrauerEquivalent A B ↔ IsBrauerEquivalent A.toCSA B.toCSA := by
  refine ⟨?_, ?_⟩
  · rintro ⟨P, Q, _, _, _, _, _, _, _, _, _, _, ⟨e⟩⟩
    let _ : Nontrivial P := nontrivial_of_faithfulSMul (K := K) (P := P)
    let _ : Nontrivial Q := nontrivial_of_faithfulSMul (K := K) (P := Q)
    have hm : Module.finrank K P ≠ 0 := Module.finrank_pos.ne'
    have hn : Module.finrank K Q ≠ 0 := Module.finrank_pos.ne'
    let eP : Matrix (Fin (Module.finrank K P)) (Fin (Module.finrank K P)) A ≃ₐ[K]
        A ⊗[K] Module.End K P :=
      (matrixEquivTensor (Fin (Module.finrank K P)) K A).trans
        (Algebra.TensorProduct.congr AlgEquiv.refl (TauCeti.Algebra.endAlgEquivMatrix K P rfl).symm)
    let eQ : B ⊗[K] Module.End K Q ≃ₐ[K]
        Matrix (Fin (Module.finrank K Q)) (Fin (Module.finrank K Q)) B :=
      (Algebra.TensorProduct.congr AlgEquiv.refl (TauCeti.Algebra.endAlgEquivMatrix K Q rfl)).trans
        (matrixEquivTensor (Fin (Module.finrank K Q)) K B).symm
    exact ⟨Module.finrank K P, Module.finrank K Q, hm, hn, ⟨eP.trans (e.trans eQ)⟩⟩
  · rintro ⟨m, n, hm, hn, ⟨iso⟩⟩
    let P : Type v := finDimVectorSpaceInUniv A m
    let bP : Module.Basis (Fin m) K P := finDimVectorSpaceBasis A m
    let Q : Type v := finDimVectorSpaceInUniv A n
    let bQ : Module.Basis (Fin n) K Q := finDimVectorSpaceBasis A n
    let _ : Module.Finite K P := Module.Finite.of_basis bP
    let _ : Module.Projective K P := Module.Projective.of_basis bP
    let iP : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    let _ : FaithfulSMul K P :=
      ⟨fun {k₁ k₂} hk ↦ by
        have h := congrArg (fun v ↦ bP.repr v iP) (hk (bP iP))
        simpa using h⟩
    let _ : Module.Finite K Q := Module.Finite.of_basis bQ
    let _ : Module.Projective K Q := Module.Projective.of_basis bQ
    let iQ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let _ : FaithfulSMul K Q :=
      ⟨fun {k₁ k₂} hk ↦ by
        have h := congrArg (fun v ↦ bQ.repr v iQ) (hk (bQ iQ))
        simpa using h⟩
    refine ⟨P, Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
    let lhs : A ⊗[K] Module.End K P ≃ₐ[K] Matrix (Fin m) (Fin m) A :=
      (Algebra.TensorProduct.congr AlgEquiv.refl (algEquivMatrix bP)).trans
        (matrixEquivTensor (Fin m) K A).symm
    let rhs : Matrix (Fin n) (Fin n) B ≃ₐ[K] B ⊗[K] Module.End K Q :=
      (matrixEquivTensor (Fin n) K B).trans
        (Algebra.TensorProduct.congr AlgEquiv.refl (algEquivMatrix bQ).symm)
    exact lhs.trans (iso.trans rhs)

namespace AzumayaBrauerGroup

/-- Over any field `K : Type u`, the identity correspondence on algebras descends to a canonical
group isomorphism `AzumayaBrauerGroup K ≃* BrauerGroup.{u, u} K`. -/
def equivBrauerGroup (K : Type u) [Field K] :
    AzumayaBrauerGroup K ≃* BrauerGroup.{u, u} K where
  toFun x := Quotient.liftOn x (fun A ↦ TauCeti.BrauerGroup.mk A.toCSA)
    fun _ _ h ↦ (TauCeti.BrauerGroup.mk_eq_mk_iff).mpr
      (isAzumayaBrauerEquivalent_iff_isBrauerEquivalent.mp h)
  invFun y := Quotient.liftOn y (fun B ↦ mk (AzumayaAlg.ofCSA B))
    fun B₁ B₂ h ↦ mk_eq_mk_iff.mpr <| by
      rw [isAzumayaBrauerEquivalent_iff_isBrauerEquivalent, AzumayaAlg.toCSA_ofCSA,
        AzumayaAlg.toCSA_ofCSA]
      exact h
  left_inv x := Quotient.inductionOn x fun A ↦ congrArg mk (AzumayaAlg.ofCSA_toCSA A)
  right_inv y := Quotient.inductionOn y fun B ↦
    congrArg TauCeti.BrauerGroup.mk (AzumayaAlg.toCSA_ofCSA B)
  map_mul' x y := Quotient.inductionOn₂ x y fun A B ↦
    TauCeti.BrauerGroup.mk_tensorProduct A.toCSA B.toCSA

/-- `AzumayaBrauerGroup.equivBrauerGroup K` sends `[A]_Az` to `[A.toCSA]`. -/
@[simp]
theorem equivBrauerGroup_mk (K : Type u) [Field K] (A : AzumayaAlg.{u, u} K) :
    equivBrauerGroup K (mk A) = TauCeti.BrauerGroup.mk A.toCSA :=
  (rfl)

/-- `(AzumayaBrauerGroup.equivBrauerGroup K).symm` sends `[B]` to `[AzumayaAlg.ofCSA B]_Az`. -/
@[simp]
theorem equivBrauerGroup_symm_mk (K : Type u) [Field K] (B : CSA.{u, u} K) :
    (equivBrauerGroup K).symm (TauCeti.BrauerGroup.mk B) = mk (AzumayaAlg.ofCSA B) :=
  (rfl)

/-- The canonical comparison `AzumayaBrauerGroup K ≃* BrauerGroup K` commutes pointwise with scalar
extension along any field extension `L / K` in the same universe. -/
@[simp, grind =]
theorem baseChange_equivBrauerGroup (K L : Type u) [Field K] [Field L] [Algebra K L]
    (x : AzumayaBrauerGroup K) :
    TauCeti.BrauerGroup.baseChange K L (equivBrauerGroup K x) =
      equivBrauerGroup L (baseChange K L x) := by
  induction x using AzumayaBrauerGroup.inductionOn with
  | h A => simp only [equivBrauerGroup_mk, TauCeti.BrauerGroup.baseChange_mk, baseChange_mk]

/-- Bundled homomorphism naturality of `AzumayaBrauerGroup.equivBrauerGroup` with respect to field
extensions `K → L`. -/
theorem baseChange_comp_equivBrauerGroup (K L : Type u) [Field K] [Field L] [Algebra K L] :
    (TauCeti.BrauerGroup.baseChange K L).comp (equivBrauerGroup K).toMonoidHom =
      (equivBrauerGroup L).toMonoidHom.comp (baseChange K L) := by
  ext x
  exact baseChange_equivBrauerGroup K L x

end AzumayaBrauerGroup

end FieldComparison

/-! ### Active nontrivial witness over `ℝ`: Hamilton's quaternions `ℍ[ℝ]` -/

section RealWitness

/-- Hamilton's quaternion algebra `ℍ[ℝ]` is an Azumaya `ℝ`-algebra. -/
theorem isAzumaya_quaternion_real : IsAzumaya ℝ ℍ[ℝ] :=
  (isAzumaya_iff_isCentral_and_isSimpleRing_and_finiteDimensional (K := ℝ) (A := ℍ[ℝ])).mpr
    ⟨inferInstance, inferInstance, inferInstance⟩

/-- Hamilton's quaternion algebra `ℍ[ℝ]` bundled as a term of `AzumayaAlg.{0, 0} ℝ`. -/
abbrev AzumayaAlg.realQuaternion : AzumayaAlg.{0, 0} ℝ :=
  let _ : IsAzumaya ℝ ℍ[ℝ] := isAzumaya_quaternion_real
  AzumayaAlg.of ℝ ℍ[ℝ]

/-- Converting `AzumayaAlg.realQuaternion` to `CSA ℝ` yields `TauCeti.CSA.of ℝ ℍ[ℝ]`. -/
theorem AzumayaAlg.toCSA_realQuaternion :
    AzumayaAlg.realQuaternion.toCSA = TauCeti.CSA.of ℝ ℍ[ℝ] :=
  rfl

namespace AzumayaBrauerGroup

/-- The Azumaya Brauer class `[ℍ[ℝ]]_Az` in `AzumayaBrauerGroup ℝ` is nontrivial (`≠ 1`). -/
theorem mk_realQuaternion_ne_one : mk AzumayaAlg.realQuaternion ≠ 1 := by
  intro h
  have hbr := congrArg (equivBrauerGroup ℝ) h
  simp only [equivBrauerGroup_mk, AzumayaAlg.toCSA_realQuaternion, map_one] at hbr
  exact TauCeti.Quaternion.mk_ne_one hbr

/-- `AzumayaAlg.realQuaternion` (`ℍ[ℝ]`) and `AzumayaAlg.matrix ℝ 2` (`M₂(ℝ)`) are non-equivalent
Azumaya `ℝ`-algebras (active negative witness for `IsAzumayaBrauerEquivalent`). -/
theorem not_isAzumayaBrauerEquivalent_real :
    ¬ IsAzumayaBrauerEquivalent AzumayaAlg.realQuaternion (AzumayaAlg.matrix ℝ 2) := by
  rw [← mk_eq_mk_iff, mk_matrix]
  exact mk_realQuaternion_ne_one

/-- The Azumaya Brauer class `[ℍ[ℝ]]_Az` has order `2` in `AzumayaBrauerGroup ℝ`. -/
@[grind =]
theorem orderOf_mk_realQuaternion : orderOf (mk AzumayaAlg.realQuaternion) = 2 := by
  rw [← MulEquiv.orderOf_eq (equivBrauerGroup ℝ) (mk AzumayaAlg.realQuaternion),
    equivBrauerGroup_mk, AzumayaAlg.toCSA_realQuaternion, TauCeti.Quaternion.orderOf_mk_eq_two]

/-- The Azumaya Brauer class `[ℍ[ℝ]]_Az` generates `AzumayaBrauerGroup ℝ`. -/
theorem zpowers_mk_realQuaternion_eq_top :
    Subgroup.zpowers (mk AzumayaAlg.realQuaternion) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (TauCeti.Quaternion.zpowers_mk_eq_top ▸ Subgroup.mem_top (equivBrauerGroup ℝ x))
  refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
  apply (equivBrauerGroup ℝ).injective
  simpa [map_zpow] using hk

/-- `AzumayaBrauerGroup ℝ` is canonically isomorphic to `Multiplicative (ZMod 2)` via
`AzumayaBrauerGroup.equivBrauerGroup ℝ` and `TauCeti.Quaternion.brauerGroupMulEquiv`. -/
noncomputable def realMulEquivZModTwo :
    AzumayaBrauerGroup ℝ ≃* Multiplicative (ZMod 2) :=
  (equivBrauerGroup ℝ).trans TauCeti.Quaternion.brauerGroupMulEquiv

/-- Definitional formula for `AzumayaBrauerGroup.realMulEquivZModTwo`. -/
theorem realMulEquivZModTwo_def :
    realMulEquivZModTwo = (equivBrauerGroup ℝ).trans TauCeti.Quaternion.brauerGroupMulEquiv :=
  (rfl)

/-- `AzumayaBrauerGroup.realMulEquivZModTwo` maps `[ℍ[ℝ]]_Az` to the generator
`Multiplicative.ofAdd 1`. -/
@[grind =]
theorem realMulEquivZModTwo_mk_realQuaternion :
    realMulEquivZModTwo (mk AzumayaAlg.realQuaternion) = Multiplicative.ofAdd 1 := by
  simp [realMulEquivZModTwo, AzumayaAlg.toCSA_realQuaternion]

/-- Inverse of `AzumayaBrauerGroup.realMulEquivZModTwo` on `Multiplicative.ofAdd 1`. -/
@[grind =]
theorem realMulEquivZModTwo_symm_ofAdd_one :
    realMulEquivZModTwo.symm (Multiplicative.ofAdd 1) = mk AzumayaAlg.realQuaternion := by
  rw [← realMulEquivZModTwo_mk_realQuaternion, MulEquiv.symm_apply_apply]

end AzumayaBrauerGroup

end RealWitness
