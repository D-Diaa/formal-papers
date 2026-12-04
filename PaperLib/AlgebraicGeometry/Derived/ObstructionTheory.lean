module

public import PaperLib.AlgebraicGeometry.Derived.VirtualDimension
public import PaperLib.RingTheory.Smooth.Exal.CotangentClassification

/-!
# Algebraic `[-1, 0]`-Obstruction Theories, `Exal` Obstructions, and Double-Point Witnesses

Building on `PaperLib.AlgebraicGeometry.Derived.VirtualDimension`, this module develops
Behrend–Fantechi-style algebraic `[-1, 0]`-obstruction theories over naive cotangent complexes of
surjective `R`-algebra presentations `P : Algebra.Extension R B`, finite polynomial presentation
models of virtual dimension `r₀ - r₁`, the tangent isomorphism and injective `Exal` obstruction map,
formal smoothness under vanishing obstructions, and the obstructed affine double point
`k[X] ⧸ (X²)` over any field `k`.

## Main declarations

- `Algebra.Extension.cotangentTwoTermComplex`, `Algebra.Extension.cotangentH0EquivKaehler`,
  `Algebra.Extension.derivationEquivCotangentTangentModule`
- `Algebra.Presentation.finiteFreeTwoTermComplex`, `Algebra.Presentation.toCotangentTwoTermHom`,
  `Algebra.Presentation.virtualDim_finiteFreeTwoTermComplex`
- `Module.TwoTermHom.exalObstructionMap`, `Module.TwoTermHom.IsObstructionTheory.tangentEquiv`,
  `Module.TwoTermHom.IsObstructionTheory.exalObstructionMap_injective`,
  `Module.TwoTermHom.IsObstructionTheory.nonempty_splitting_iff_exalObstructionMap_eq_zero`,
  `Module.TwoTermHom.IsObstructionTheory.formallySmooth_of_forall_subsingleton_obstructionModule`,
  `Module.TwoTermHom.IsObstructionTheory.formallySmooth_of_subsingleton_negOne`
- `Algebra.DoublePoint`, `Algebra.TriplePoint`, `Algebra.doublePointTwoTermComplex`,
  `Algebra.doublePointObstructionHom`, `Algebra.doublePointTripleSquareZeroExtension`,
  `Algebra.finrank_tangentModule_doublePoint`, `Algebra.finrank_obstructionModule_doublePoint`,
  `Algebra.finrank_exal_doublePoint`, `Algebra.bijective_exalObstructionMap_doublePoint`,
  `Algebra.exalObstructionMap_doublePointTriple_ne_zero`,
  `Algebra.isEmpty_splitting_doublePointTriple`, `Algebra.not_formallySmooth_doublePoint`
-/

public section

universe w w' u v v₁ v₀ t

open TensorProduct KaehlerDifferential TauCeti
open scoped PaperLib.Exal PaperLib.SquareZeroExtension

/-! ### 1. Naive cotangent two-term complexes, presentations, and `Exal` obstructions -/

namespace Algebra.Extension
open Module

variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]

/-- The naive cotangent two-term `[-1, 0]`-complex `I / I² →^{d_{P/R}} B ⊗_P Ω¹_{P/R}` associated
to a surjective `R`-algebra presentation `P : Algebra.Extension R B`. -/
@[expose] noncomputable def cotangentTwoTermComplex (P : Algebra.Extension.{w} R B) :
    TwoTermComplex.{v, w, max w v} B :=
  { negOne := P.Cotangent, zero := P.CotangentSpace, d := P.cotangentComplex }

/-- Differential of `P.cotangentTwoTermComplex` is `P.cotangentComplex`. -/
@[simp, grind =]
theorem cotangentTwoTermComplex_d (P : Algebra.Extension.{w} R B) :
    P.cotangentTwoTermComplex.d = P.cotangentComplex := by rfl

/-- Canonical `B`-linear isomorphism `coker(d_{P/R}) ≃ₗ[B] Ω[B⁄R]`. -/
noncomputable def cotangentH0EquivKaehler (P : Algebra.Extension.{w} R B) :
    P.cotangentTwoTermComplex.h0 ≃ₗ[B] Ω[B⁄R] :=
  (Submodule.quotEquivOfEq _ _
    (LinearMap.exact_iff.1 P.exact_cotangentComplex_toKaehler).symm).trans
    (P.toKaehler.quotKerEquivOfSurjective P.toKaehler_surjective)

/-- Evaluation of `P.cotangentH0EquivKaehler` on a quotient class in `H^0`. -/
@[simp, grind =]
theorem cotangentH0EquivKaehler_mk (P : Algebra.Extension.{w} R B) (ω : P.CotangentSpace) :
    P.cotangentH0EquivKaehler (Submodule.Quotient.mk ω) = P.toKaehler ω := by rfl

/-- Canonical `B`-linear isomorphism identifying `Derivation R B M` with `ker(d_{P/R}^*)`. -/
noncomputable def derivationEquivCotangentTangentModule (P : Algebra.Extension.{w} R B)
    (M : Type t) [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M] :
    Derivation R B M ≃ₗ[B] P.cotangentTwoTermComplex.tangentModule M :=
  let eDer : (Ω[B⁄R] →ₗ[B] M) ≃ₗ[B] Derivation R B M :=
    { KaehlerDifferential.linearMapEquivDerivation R B with map_smul' := fun _ _ ↦ rfl }
  let eDual : (Ω[B⁄R] →ₗ[B] M) ≃ₗ[B] (P.cotangentTwoTermComplex.h0 →ₗ[B] M) :=
    LinearEquiv.ofLinearMap (LinearMap.lcomp B M P.cotangentH0EquivKaehler.toLinearMap)
      (LinearMap.lcomp B M P.cotangentH0EquivKaehler.symm.toLinearMap)
      (LinearMap.ext fun g ↦ LinearMap.ext fun x ↦
        congrArg g (P.cotangentH0EquivKaehler.symm_apply_apply x))
      (LinearMap.ext fun g ↦ LinearMap.ext fun y ↦
        congrArg g (P.cotangentH0EquivKaehler.apply_symm_apply y))
  eDer.symm.trans (eDual.trans (P.cotangentTwoTermComplex.h0DualEquivTangentModule M))

/-- Evaluation of `P.derivationEquivCotangentTangentModule M D` on a pure tensor
`b ⊗ₜ KaehlerDifferential.D R P.Ring p`. -/
@[simp, grind =]
theorem derivationEquivCotangentTangentModule_apply_tmul (P : Algebra.Extension.{w} R B)
    {M : Type t} [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M]
    (D : Derivation R B M) (b : B) (p : P.Ring) :
    (P.derivationEquivCotangentTangentModule M D).1
      (b ⊗ₜ[P.Ring] KaehlerDifferential.D R P.Ring p) = b • D (algebraMap P.Ring B p) := by
  change D.liftKaehlerDifferential (P.toKaehler (b ⊗ₜ[P.Ring] KaehlerDifferential.D R P.Ring p)) = _
  rw [KaehlerDifferential.mapBaseChange_tmul, map_smul, KaehlerDifferential.map_D,
    Derivation.liftKaehlerDifferential_comp_D]

end Algebra.Extension

namespace Algebra.Presentation
open Module

variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B] {r₀ r₁ : ℕ}

private theorem smulCommClass_cotangent (P : Algebra.Presentation R B (Fin r₀) (Fin r₁)) :
    SMulCommClass B B P.toExtension.Cotangent :=
  ⟨fun a b c ↦ by rw [← mul_smul, mul_comm, mul_smul]⟩

private noncomputable def relationCotangentHom (P : Algebra.Presentation R B (Fin r₀) (Fin r₁)) :
    (Fin r₁ → B) →ₗ[B] P.toExtension.Cotangent :=
  have : SMulCommClass B B P.toExtension.Cotangent := smulCommClass_cotangent P
  (Pi.basisFun B (Fin r₁)).constr B fun j ↦
    Algebra.Extension.Cotangent.mk ⟨P.relation j, P.relation_mem_ker j⟩

private theorem relationCotangentHom_surjective (P : Algebra.Presentation R B (Fin r₀) (Fin r₁)) :
    Function.Surjective (relationCotangentHom P) := by
  have : SMulCommClass B B P.toExtension.Cotangent := smulCommClass_cotangent P
  rw [← LinearMap.range_eq_top, _root_.eq_top_iff]
  have hspan := Algebra.Extension.Cotangent.span_eq_top_of_span_eq_ker
    (P := P.toExtension) P.relation P.span_range_relation_eq_ker
  refine hspan.symm.trans_le (Submodule.span_le.2 ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨Pi.basisFun B (Fin r₁) j, by rw [relationCotangentHom, Module.Basis.constr_basis]⟩

private noncomputable def cotangentSpaceCoordEquiv
    (P : Algebra.Presentation R B (Fin r₀) (Fin r₁)) :
    (Fin r₀ → B) ≃ₗ[B] P.toExtension.CotangentSpace :=
  (P.toGenerators.cotangentSpaceBasis.repr.trans
    (Finsupp.linearEquivFunOnFinite B B (Fin r₀))).symm

private noncomputable def jacobianDiff (P : Algebra.Presentation R B (Fin r₀) (Fin r₁)) :
    (Fin r₁ → B) →ₗ[B] (Fin r₀ → B) :=
  (Pi.basisFun B (Fin r₁)).constr B fun j i ↦
    MvPolynomial.aeval P.val (MvPolynomial.pderiv i (P.relation j))

private theorem cotangentComplex_comp_relationCotangentHom
    (P : Algebra.Presentation R B (Fin r₀) (Fin r₁)) :
    P.toExtension.cotangentComplex ∘ₗ relationCotangentHom P =
      (cotangentSpaceCoordEquiv P).toLinearMap ∘ₗ jacobianDiff P := by
  have : SMulCommClass B B P.toExtension.Cotangent := smulCommClass_cotangent P
  apply (Pi.basisFun B (Fin r₁)).ext; intro j
  apply (cotangentSpaceCoordEquiv P).symm.injective; ext i
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hrel : relationCotangentHom P (Pi.basisFun B (Fin r₁) j) =
      Algebra.Extension.Cotangent.mk ⟨P.relation j, P.relation_mem_ker j⟩ := by
    rw [relationCotangentHom, Module.Basis.constr_basis]
  have hjac : jacobianDiff P (Pi.basisFun B (Fin r₁) j) i =
      MvPolynomial.aeval P.val (MvPolynomial.pderiv i (P.relation j)) := by
    rw [jacobianDiff, Module.Basis.constr_basis]
  rw [hrel, hjac, Algebra.Extension.cotangentComplex_mk]
  exact P.toGenerators.cotangentSpaceBasis_repr_one_tmul (P.relation j) i

/-- Canonical finite-free two-term `[-1, 0]`-complex `(Fin r₁ → B) → (Fin r₀ → B)` with Jacobian
differential associated to `P : Presentation R B (Fin r₀) (Fin r₁)`. -/
noncomputable def finiteFreeTwoTermComplex
    (P : Algebra.Presentation R B (Fin r₀) (Fin r₁)) : TwoTermComplex.{v, v, v} B :=
  { negOne := Fin r₁ → B, zero := Fin r₀ → B, d := jacobianDiff P }

/-- `P.finiteFreeTwoTermComplex` is finite free over `B`. -/
instance instIsFiniteFreePresentationComplex (P : Algebra.Presentation R B (Fin r₀) (Fin r₁)) :
    P.finiteFreeTwoTermComplex.IsFiniteFree :=
  { free_negOne := show Module.Free B (Fin r₁ → B) from inferInstance
    finite_negOne := show Module.Finite B (Fin r₁ → B) from inferInstance
    free_zero := show Module.Free B (Fin r₀ → B) from inferInstance
    finite_zero := show Module.Finite B (Fin r₀ → B) from inferInstance }

/-- Over a nontrivial commutative `R`-algebra `B`, `P.finiteFreeTwoTermComplex` has virtual
dimension `(r₀ : ℤ) - (r₁ : ℤ)`. -/
@[simp, grind =]
theorem virtualDim_finiteFreeTwoTermComplex [Nontrivial B]
    (P : Algebra.Presentation R B (Fin r₀) (Fin r₁)) :
    P.finiteFreeTwoTermComplex.virtualDim = (r₀ : ℤ) - (r₁ : ℤ) := by
  rw [TwoTermComplex.virtualDim_def]
  have h0 : Module.finrank B P.finiteFreeTwoTermComplex.zero = r₀ :=
    show Module.finrank B (Fin r₀ → B) = r₀ from Module.finrank_fin_fun B
  have h1 : Module.finrank B P.finiteFreeTwoTermComplex.negOne = r₁ :=
    show Module.finrank B (Fin r₁ → B) = r₁ from Module.finrank_fin_fun B
  rw [h0, h1]

/-- Canonical two-term morphism from `P.finiteFreeTwoTermComplex` to `P.toExtension`'s cotangent
complex. -/
noncomputable def toCotangentTwoTermHom (P : Algebra.Presentation R B (Fin r₀) (Fin r₁)) :
    TwoTermHom P.finiteFreeTwoTermComplex P.toExtension.cotangentTwoTermComplex :=
  ⟨relationCotangentHom P, (cotangentSpaceCoordEquiv P).toLinearMap,
    cotangentComplex_comp_relationCotangentHom P⟩

/-- Every finite polynomial presentation defines a perfect `[-1, 0]`-obstruction theory. -/
instance instIsObstructionTheoryToCotangent (P : Algebra.Presentation R B (Fin r₀) (Fin r₁)) :
    P.toCotangentTwoTermHom.IsObstructionTheory :=
  (P.toCotangentTwoTermHom.isObstructionTheory_iff_surjective_of_bijective
    (show Function.Bijective (cotangentSpaceCoordEquiv P).toLinearMap from
      (cotangentSpaceCoordEquiv P).bijective)).2 (relationCotangentHom_surjective P)

/-- `P.toCotangentTwoTermHom` is a perfect `[-1, 0]`-obstruction theory. -/
instance instIsPerfectObstructionTheoryToCotangent
    (P : Algebra.Presentation R B (Fin r₀) (Fin r₁)) :
    P.toCotangentTwoTermHom.IsPerfectObstructionTheory :=
  { toIsPerfect := inferInstance, toIsObstructionTheory := inferInstance }

end Algebra.Presentation

namespace Module.TwoTermHom

section ExalObstructionMap

variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
  {P : Algebra.Extension.{w} R B} {E : TwoTermComplex.{v, v₁, v₀} B}

private theorem range_cotangentComplexDual_eq (P : Algebra.Extension.{w} R B)
    (M : Type t) [AddCommGroup M] [Module B M] :
    LinearMap.range (PaperLib.Algebra.Extension.cotangentComplexDual (M := M) P) =
      LinearMap.range (P.cotangentTwoTermComplex.dualDiff M) := by
  ext α
  simp only [LinearMap.mem_range, PaperLib.Algebra.Extension.cotangentComplexDual_def]
  rfl

private noncomputable def cotangentCokerEquivObstructionModule (P : Algebra.Extension.{w} R B)
    (M : Type t) [AddCommGroup M] [Module B M] :
    ((P.Cotangent →ₗ[B] M) ⧸
        LinearMap.range (PaperLib.Algebra.Extension.cotangentComplexDual (M := M) P)) ≃ₗ[B]
      P.cotangentTwoTermComplex.obstructionModule M :=
  Submodule.quotEquivOfEq
    (LinearMap.range (PaperLib.Algebra.Extension.cotangentComplexDual (M := M) P))
    (LinearMap.range (P.cotangentTwoTermComplex.dualDiff M)) (range_cotangentComplexDual_eq P M)

/-- Canonical `B`-linear obstruction homomorphism `ob_φ : Exal R B M →ₗ[B] Ob(E, M)` induced by a
morphism `φ : E → P.cotangentTwoTermComplex` over a formally smooth presentation `P`. -/
noncomputable def exalObstructionMap [Algebra.FormallySmooth R P.Ring]
    (φ : TwoTermHom E P.cotangentTwoTermComplex) (M : Type t) [AddCommGroup M] [Module B M]
    [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [Module R M] [IsScalarTower R B M]
    [IsScalarTower R Bᵐᵒᵖ M] : Exal R B M →ₗ[B] E.obstructionModule M :=
  φ.obstructionMap M ∘ₗ (cotangentCokerEquivObstructionModule P M).toLinearMap ∘ₗ
    (PaperLib.Algebra.Extension.cokerCotangentComplexDualEquivExal (M := M) P).symm.toLinearMap

/-- Evaluation of `exalObstructionMap` on `PaperLib.Algebra.Extension.exalClassifyingMap P α`. -/
@[grind =]
theorem exalObstructionMap_exalClassifyingMap [Algebra.FormallySmooth R P.Ring]
    (φ : TwoTermHom E P.cotangentTwoTermComplex) {M : Type t} [AddCommGroup M] [Module B M]
    [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [Module R M] [IsScalarTower R B M]
    [IsScalarTower R Bᵐᵒᵖ M] (α : P.Cotangent →ₗ[B] M) :
    φ.exalObstructionMap M (PaperLib.Algebra.Extension.exalClassifyingMap P α) =
      E.obstructionMk M (α ∘ₗ φ.homNegOne) := by
  have hsymm :
      (PaperLib.Algebra.Extension.cokerCotangentComplexDualEquivExal (M := M) P).symm
          (PaperLib.Algebra.Extension.exalClassifyingMap P α) =
        Submodule.Quotient.mk α :=
    (PaperLib.Algebra.Extension.cokerCotangentComplexDualEquivExal (M := M) P).symm_apply_eq.2
      (PaperLib.Algebra.Extension.cokerCotangentComplexDualEquivExal_mk P α).symm
  simp only [exalObstructionMap, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm,
    cotangentCokerEquivObstructionModule]
  exact φ.obstructionMap_mk α

/-- Evaluation of `exalObstructionMap` on the pushout class of
`PaperLib.Algebra.Extension.infinitesimalSquareZero P` along `α : P.Cotangent →ₗ[B] M`. -/
@[simp, grind =]
theorem exalObstructionMap_pushout_generalExtensionClass [Algebra.FormallySmooth R P.Ring]
    (φ : TwoTermHom E P.cotangentTwoTermComplex) {M : Type t} [AddCommGroup M] [Module B M]
    [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [Module R M] [IsScalarTower R B M]
    [IsScalarTower R Bᵐᵒᵖ M] (α : P.Cotangent →ₗ[B] M) :
    φ.exalObstructionMap M
        (PaperLib.SquareZeroExtension.generalExtensionClass
          ((PaperLib.Algebra.Extension.infinitesimalSquareZero P).pushout α)) =
      E.obstructionMk M (α ∘ₗ φ.homNegOne) := by
  rw [← PaperLib.Algebra.Extension.exalClassifyingMap_apply P α,
    φ.exalObstructionMap_exalClassifyingMap]

end ExalObstructionMap

namespace IsObstructionTheory

section TangentAndExalSequence

variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
  {P : Algebra.Extension.{w} R B} {E : TwoTermComplex.{v, v₁, v₀} B}
  (φ : TwoTermHom E P.cotangentTwoTermComplex) [φ.IsObstructionTheory]

/-- Canonical `B`-linear tangent isomorphism `Derivation R B M ≃ₗ[B] E.tangentModule M`. -/
noncomputable def tangentEquiv (M : Type t) [AddCommGroup M] [Module B M] [Module R M]
    [IsScalarTower R B M] : Derivation R B M ≃ₗ[B] E.tangentModule M :=
  (P.derivationEquivCotangentTangentModule M).trans (tangentModuleEquiv φ M)

/-- Pointwise evaluation of `IsObstructionTheory.tangentEquiv φ M`. -/
@[simp, grind =]
theorem tangentEquiv_apply_coe {M : Type t} [AddCommGroup M] [Module B M] [Module R M]
    [IsScalarTower R B M] (D : Derivation R B M) (x : E.zero) :
    (tangentEquiv φ M D).1 x = (P.derivationEquivCotangentTangentModule M D).1 (φ.homZero x) := by
  simp [tangentEquiv]

section FormallySmoothPresentation

variable [Algebra.FormallySmooth R P.Ring]

/-- Injectivity of `ob_φ : Exal R B M →ₗ[B] Ob(E, M)` over a formally smooth presentation `P`. -/
theorem exalObstructionMap_injective (M : Type t) [AddCommGroup M] [Module B M]
    [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [Module R M] [IsScalarTower R B M]
    [IsScalarTower R Bᵐᵒᵖ M] : Function.Injective (φ.exalObstructionMap M) :=
  (obstructionMap_injective φ M).comp <|
    (cotangentCokerEquivObstructionModule P M).injective.comp
      (PaperLib.Algebra.Extension.cokerCotangentComplexDualEquivExal (M := M) P).symm.injective

/-- A square-zero extension `F` splits over `R` iff `φ.exalObstructionMap M [F] = 0`. -/
theorem nonempty_splitting_iff_exalObstructionMap_eq_zero {M : Type t} [AddCommGroup M]
    [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [Module R M] [IsScalarTower R B M]
    [IsScalarTower R Bᵐᵒᵖ M] (F : SquareZeroExtension.{w'} R B M) :
    Nonempty F.Splitting ↔
      φ.exalObstructionMap M (PaperLib.SquareZeroExtension.generalExtensionClass F) = 0 := by
  rw [← PaperLib.SquareZeroExtension.generalExtensionClass_eq_zero_iff F]
  exact ⟨fun h ↦ h ▸ (φ.exalObstructionMap M).map_zero,
    fun h ↦ exalObstructionMap_injective φ M (h.trans (φ.exalObstructionMap M).map_zero.symm)⟩

include φ in
/-- Universal vanishing of `Ob(E, N)` implies vanishing of `Exal R B M` for every `B`-module `M`. -/
theorem subsingleton_exal_of_forall_subsingleton_obstruction
    (hOb : ∀ (N : Type v₁) [AddCommGroup N] [Module B N], Subsingleton (E.obstructionModule N))
    (M : Type t) [AddCommGroup M] [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M]
    [Module R M] [IsScalarTower R B M] [IsScalarTower R Bᵐᵒᵖ M] :
    Subsingleton (Exal R B M) := by
  obtain ⟨r, hr⟩ := E.forall_subsingleton_obstructionModule_iff_exists_retraction.1 hOb
  have : Subsingleton (E.obstructionModule M) := ⟨fun x y ↦ by
    obtain ⟨α, rfl⟩ := E.obstructionMk_surjective M x
    obtain ⟨β, rfl⟩ := E.obstructionMk_surjective M y
    have hα := (E.obstructionMk_eq_zero_iff α).2
      ⟨α ∘ₗ r, by rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]⟩
    have hβ := (E.obstructionMk_eq_zero_iff β).2
      ⟨β ∘ₗ r, by rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]⟩
    rw [hα, hβ]⟩
  exact (exalObstructionMap_injective φ M).subsingleton

include φ in
/-- Unobstructed smoothness theorem: if `Ob(E, N) = 0` for all `B`-modules `N : Type v₁`, then `B`
is formally smooth over `R`. -/
theorem formallySmooth_of_forall_subsingleton_obstructionModule
    (hOb : ∀ (N : Type v₁) [AddCommGroup N] [Module B N], Subsingleton (E.obstructionModule N)) :
    Algebra.FormallySmooth R B := by
  let _ : Module Bᵐᵒᵖ P.Cotangent := PaperLib.SquareZeroExtension.symmModuleOp B P.Cotangent
  have : IsCentralScalar B P.Cotangent :=
    PaperLib.SquareZeroExtension.isCentralScalar_symmModuleOp B P.Cotangent
  have : IsScalarTower R Bᵐᵒᵖ P.Cotangent :=
    PaperLib.SquareZeroExtension.isScalarTower_symmModuleOp R B P.Cotangent
  have : Subsingleton (Exal R B P.Cotangent) :=
    subsingleton_exal_of_forall_subsingleton_obstruction φ hOb P.Cotangent
  exact P.formallySmooth_iff_split_injection.2
    ((PaperLib.Algebra.Extension.nonempty_splitting_infinitesimalSquareZero_iff P).1
      ((PaperLib.SquareZeroExtension.generalExtensionClass_eq_zero_iff
        (PaperLib.Algebra.Extension.infinitesimalSquareZero P)).1 (Subsingleton.elim _ 0)))

include φ in
/-- Whenever `E^{-1} = 0` (`[Subsingleton E.negOne]`), `B` is formally smooth over `R`. -/
theorem formallySmooth_of_subsingleton_negOne [Subsingleton E.negOne] :
    Algebra.FormallySmooth R B :=
  formallySmooth_of_forall_subsingleton_obstructionModule φ fun N _ _ ↦
    E.subsingleton_obstructionModule_of_subsingleton_negOne N

end FormallySmoothPresentation

end TangentAndExalSequence

end IsObstructionTheory

end Module.TwoTermHom

/-! ### 2. The obstructed double point `k[X] / (X²)` and non-split extension `k[X] / (X³)` -/

namespace Algebra

section DoublePointObstruction

open Polynomial TauCeti

variable (k : Type u) [Field k]

/-- Coordinate ring `k[X] ⧸ Ideal.span {X ^ 2}` of the affine double point over a field `k`. -/
abbrev DoublePoint : Type u := k[X] ⧸ Ideal.span ({X ^ 2} : Set k[X])

/-- Coordinate ring `k[X] ⧸ Ideal.span {X ^ 3}` of the third-order infinitesimal point over `k`. -/
abbrev TriplePoint : Type u := k[X] ⧸ Ideal.span ({X ^ 3} : Set k[X])

/-- `DoublePoint k` is a nontrivial commutative `k`-algebra. -/
scoped instance instNontrivialDoublePoint : Nontrivial (DoublePoint k) := by
  refine Ideal.Quotient.nontrivial_iff.2 fun h ↦ ?_
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (h ▸ Submodule.mem_top : (1 : k[X]) ∈ _)
  by_cases hq0 : q = 0
  · simp [hq0] at hq
  · have hdeg := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_one, Polynomial.natDegree_mul (pow_ne_zero 2 X_ne_zero) hq0,
      Polynomial.natDegree_X_pow] at hdeg; omega

/-- Residue class `x̄` of `X` in `DoublePoint k`. -/
noncomputable def doublePointX : DoublePoint k :=
  Ideal.Quotient.mk (Ideal.span ({X ^ 2} : Set k[X])) X

/-- The generator `doublePointX k` of `DoublePoint k` squares to zero. -/
@[simp, grind =]
theorem doublePointX_sq : (doublePointX k) ^ 2 = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

/-- Canonical formally smooth polynomial presentation `k[X] ↠ k[X] / (X²)` of `DoublePoint k`. -/
noncomputable abbrev doublePointExtension : Algebra.Extension.{u} k (DoublePoint k) :=
  { Ring := k[X], σ := Function.surjInv Ideal.Quotient.mk_surjective
    algebraMap_σ := Function.surjInv_eq Ideal.Quotient.mk_surjective }

/-- The polynomial presentation `k[X]` of `DoublePoint k` is formally smooth over `k`. -/
scoped instance instFormallySmoothDoublePointExtension :
    Algebra.FormallySmooth k (doublePointExtension k).Ring :=
  inferInstanceAs (Algebra.FormallySmooth k k[X])

private theorem ker_doublePointExtension :
    (doublePointExtension k).ker = Ideal.span ({X ^ 2} : Set k[X]) := by
  ext p; exact Ideal.Quotient.eq_zero_iff_mem

private noncomputable def doublePointConormalGen : (doublePointExtension k).Cotangent :=
  Algebra.Extension.Cotangent.mk
    ⟨X ^ 2, (ker_doublePointExtension k).symm ▸ Ideal.subset_span rfl⟩

private noncomputable def doublePointHomNegOne :
    DoublePoint k →ₗ[DoublePoint k] (doublePointExtension k).Cotangent :=
  LinearMap.toSpanSingleton (DoublePoint k) (doublePointExtension k).Cotangent
    (doublePointConormalGen k)

private theorem doublePointHomNegOne_bijective : Function.Bijective (doublePointHomNegOne k) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun b hb ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    change algebraMap k[X] (DoublePoint k) p • doublePointConormalGen k = 0 at hb
    rw [algebraMap_smul, doublePointConormalGen, ← map_smul,
      Algebra.Extension.Cotangent.mk_eq_zero_iff] at hb
    change p * X ^ 2 ∈ (doublePointExtension k).ker ^ 2 at hb
    rw [ker_doublePointExtension, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hb
    obtain ⟨q, hq⟩ := hb
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨q, ?_⟩)
    have hmul : X ^ 2 * (p - X ^ 2 * q) = 0 := by linear_combination hq
    exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left (pow_ne_zero 2 X_ne_zero))
  · obtain ⟨⟨y, hy⟩, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective c
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hy)
    refine ⟨Ideal.Quotient.mk (Ideal.span ({X ^ 2} : Set k[X])) q, ?_⟩
    change algebraMap k[X] (DoublePoint k) q • doublePointConormalGen k = _
    rw [algebraMap_smul, doublePointConormalGen, ← map_smul]
    exact congrArg Algebra.Extension.Cotangent.mk (Subtype.ext (by rw [hq]; ring : q * X ^ 2 = y))

private noncomputable def doublePointHomZero :
    DoublePoint k →ₗ[DoublePoint k] (doublePointExtension k).CotangentSpace :=
  LinearMap.toSpanSingleton (DoublePoint k) (doublePointExtension k).CotangentSpace
    ((1 : DoublePoint k) ⊗ₜ[k[X]] KaehlerDifferential.D k k[X] X)

private noncomputable def doublePointInvZero :
    (doublePointExtension k).CotangentSpace →ₗ[DoublePoint k] DoublePoint k :=
  LinearMap.liftBaseChange (DoublePoint k)
    ((Algebra.ofId k[X] (DoublePoint k)).toLinearMap.comp
      (KaehlerDifferential.polynomialEquiv k).toLinearMap)

private theorem doublePointHomZero_bijective : Function.Bijective (doublePointHomZero k) := by
  refine Function.bijective_iff_has_inverse.2 ⟨doublePointInvZero k, fun b ↦ ?_, fun v ↦ ?_⟩
  · have hcomp : doublePointInvZero k ∘ₗ doublePointHomZero k = LinearMap.id := by
      apply LinearMap.ext_ring
      rw [LinearMap.comp_apply, LinearMap.id_apply, doublePointHomZero,
        LinearMap.toSpanSingleton_apply, one_smul, doublePointInvZero,
        LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
        LinearEquiv.coe_coe, KaehlerDifferential.polynomialEquiv_D, derivative_X,
        AlgHom.toLinearMap_apply, map_one]
    exact LinearMap.congr_fun hcomp b
  · refine @TensorProduct.inductionOn k[X] _ (DoublePoint k) Ω[k[X]⁄k] _ _ _ _
        (fun z ↦ doublePointHomZero k (doublePointInvZero k z) = z) v
        (fun b ω ↦ ?_) (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy])
    obtain ⟨p, rfl⟩ := (KaehlerDifferential.polynomialEquiv k).symm.surjective ω
    rw [doublePointInvZero, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, AlgHom.toLinearMap_apply,
      doublePointHomZero, LinearMap.toSpanSingleton_apply,
      KaehlerDifferential.polynomialEquiv_symm, tmul_smul,
      TensorProduct.smul_tmul' (R := k[X]) p b (KaehlerDifferential.D k k[X] X),
      TensorProduct.smul_tmul' (R := k[X])
        (b • (Algebra.ofId k[X] (DoublePoint k)) p) (1 : DoublePoint k)
        (KaehlerDifferential.D k k[X] X),
      smul_eq_mul, smul_eq_mul, mul_one]
    congr 1; exact mul_comm b (algebraMap k[X] (DoublePoint k) p)

/-- Canonical finite-free `[-1, 0]`-complex `B →^{· 2x̄} B` of rank `(1, 1)` for `DoublePoint k`. -/
@[expose] noncomputable def doublePointTwoTermComplex :
    Module.TwoTermComplex.{u, u, u} (DoublePoint k) :=
  { negOne := DoublePoint k, zero := DoublePoint k
    d := LinearMap.lsmul (DoublePoint k) (DoublePoint k) ((2 : DoublePoint k) * doublePointX k) }

/-- `doublePointTwoTermComplex k` is a finite free two-term complex over `DoublePoint k`. -/
instance instIsFiniteFreeDoublePointComplex : (doublePointTwoTermComplex k).IsFiniteFree :=
  { free_negOne := show Module.Free (DoublePoint k) (DoublePoint k) from inferInstance
    finite_negOne := show Module.Finite (DoublePoint k) (DoublePoint k) from inferInstance
    free_zero := show Module.Free (DoublePoint k) (DoublePoint k) from inferInstance
    finite_zero := show Module.Finite (DoublePoint k) (DoublePoint k) from inferInstance }

/-- Virtual dimension of `doublePointTwoTermComplex k` is `1 - 1 = 0`. -/
@[simp, grind =]
theorem virtualDim_doublePointTwoTermComplex : (doublePointTwoTermComplex k).virtualDim = 0 :=
  ((doublePointTwoTermComplex k).virtualDim_def).trans
    (sub_self (Module.finrank (DoublePoint k) (DoublePoint k) : ℤ))

/-- Canonical isomorphism `doublePointTwoTermComplex k → cotangentTwoTermComplex`. -/
noncomputable def doublePointObstructionHom :
    Module.TwoTermHom (doublePointTwoTermComplex k)
      (doublePointExtension k).cotangentTwoTermComplex where
  homNegOne := doublePointHomNegOne k
  homZero := doublePointHomZero k
  comm := by
    change (doublePointExtension k).cotangentComplex ∘ₗ doublePointHomNegOne k =
      doublePointHomZero k ∘ₗ
        LinearMap.lsmul (DoublePoint k) (DoublePoint k) ((2 : DoublePoint k) * doublePointX k)
    apply LinearMap.ext_ring
    rw [LinearMap.comp_apply, LinearMap.comp_apply, doublePointHomNegOne,
      LinearMap.toSpanSingleton_apply, one_smul, doublePointConormalGen,
      Algebra.Extension.cotangentComplex_mk, KaehlerDifferential.polynomial_D_apply k (X ^ 2),
      derivative_X_pow, show (2 : ℕ) - 1 = 1 from rfl, pow_one, LinearMap.lsmul_apply,
      smul_eq_mul, mul_one, doublePointHomZero, LinearMap.toSpanSingleton_apply]
    change (1 : DoublePoint k) ⊗ₜ[k[X]] ((C (2 : k) * X) • KaehlerDifferential.D k k[X] X) = _
    rw [tmul_smul, TensorProduct.smul_tmul' (R := k[X]) (C (2 : k) * X) (1 : DoublePoint k)
      (KaehlerDifferential.D k k[X] X),
      TensorProduct.smul_tmul' (R := k[X]) (2 * doublePointX k) (1 : DoublePoint k)
      (KaehlerDifferential.D k k[X] X)]
    have hscalar : ((C (2 : k) * X : k[X]) • (1 : DoublePoint k)) =
        (2 * doublePointX k) • (1 : DoublePoint k) := by
      change algebraMap k[X] (DoublePoint k) (C (2 : k) * X) * 1 = (2 * doublePointX k) * 1
      rw [mul_one, mul_one, map_mul]
      have hC2 : algebraMap k[X] (DoublePoint k) (C (2 : k)) = 2 := by
        change Ideal.Quotient.mk _ (algebraMap k k[X] 2) = 2; rw [map_ofNat, map_ofNat]
      rw [hC2]; rfl
    rw [hscalar]

/-- `doublePointObstructionHom k` is a perfect `[-1, 0]`-obstruction theory for `DoublePoint k`. -/
instance instIsObstructionTheoryDoublePoint : (doublePointObstructionHom k).IsObstructionTheory :=
  ((doublePointObstructionHom k).isObstructionTheory_iff_surjective_of_bijective
    (show Function.Bijective (doublePointHomZero k) from doublePointHomZero_bijective k)).2
    (doublePointHomNegOne_bijective k).2

/-- `doublePointObstructionHom k` is a perfect `[-1, 0]`-obstruction theory. -/
instance instIsPerfectObstructionTheoryDoublePoint :
    (doublePointObstructionHom k).IsPerfectObstructionTheory :=
  { toIsPerfect := inferInstance, toIsObstructionTheory := inferInstance }

/-- Central-fiber augmentation `k[X] / (X²) →ₐ[k] k` sending `x̄ ↦ 0`. -/
noncomputable def doublePointAugmentation : DoublePoint k →ₐ[k] k :=
  Ideal.Quotient.liftₐ (Ideal.span ({X ^ 2} : Set k[X])) (Polynomial.aeval (0 : k)) fun a ha ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 ha; simp

/-- The augmentation map `doublePointAugmentation k` sends `doublePointX k` to `0`. -/
@[simp, grind =]
theorem doublePointAugmentation_doublePointX : doublePointAugmentation k (doublePointX k) = 0 := by
  change Polynomial.aeval (0 : k) X = 0; simp

/-- Evaluation of `doublePointAugmentation k` on a polynomial residue class gives its constant
term. -/
@[simp, grind =]
theorem doublePointAugmentation_mk (p : k[X]) :
    doublePointAugmentation k (Ideal.Quotient.mk (Ideal.span ({X ^ 2} : Set k[X])) p) =
      p.coeff 0 := by
  change Polynomial.aeval (0 : k) p = p.coeff 0
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Algebra.algebraMap_self, RingHom.id_apply]

/-- Central-fiber `DoublePoint k`-module structure on `k` via `doublePointAugmentation k`. -/
noncomputable scoped instance instModuleDoublePointField : Module (DoublePoint k) k :=
  Module.compHom k (doublePointAugmentation k).toRingHom

/-- Opposite `DoublePoint k`-module structure on `k` via `doublePointAugmentation k`. -/
noncomputable scoped instance instModuleOpDoublePointField : Module (DoublePoint k)ᵐᵒᵖ k :=
  Module.compHom k ((doublePointAugmentation k).toRingHom.comp
    ((RingHom.id (DoublePoint k)).fromOpposite fun x y ↦ .all x y))

/-- Central `DoublePoint k`-scalar action on the central fiber `k`. -/
scoped instance instIsCentralScalarDoublePointField : IsCentralScalar (DoublePoint k) k :=
  ⟨fun _ _ ↦ rfl⟩

/-- Compatibility of `k`- and `DoublePoint k`-actions on `k`. -/
scoped instance instIsScalarTowerDoublePointField : IsScalarTower k (DoublePoint k) k where
  smul_assoc a b x := by
    change doublePointAugmentation k (a • b) * x = a * (doublePointAugmentation k b * x)
    rw [AlgHom.map_smul_of_tower, smul_eq_mul, mul_assoc]

/-- Compatibility of `k`- and `(DoublePoint k)ᵐᵒᵖ`-actions on `k`. -/
scoped instance instIsScalarTowerOpDoublePointField : IsScalarTower k (DoublePoint k)ᵐᵒᵖ k where
  smul_assoc _ b _ := by
    rw [← MulOpposite.op_unop b, op_smul_eq_smul, ← MulOpposite.op_smul, op_smul_eq_smul,
      smul_assoc]

/-- Commutativity of `DoublePoint k`- and `k`-scalar actions on `k`. -/
scoped instance instSMulCommClassDoublePointField : SMulCommClass (DoublePoint k) k k where
  smul_comm b a x := by
    change doublePointAugmentation k b * (a * x) = a * (doublePointAugmentation k b * x); ring

private theorem dualDiff_doublePoint_field_eq_zero :
    (doublePointTwoTermComplex k).dualDiff k = 0 :=
  LinearMap.ext fun (f : DoublePoint k →ₗ[DoublePoint k] k) ↦
    LinearMap.ext fun (b : DoublePoint k) ↦ by
      change f (((2 : DoublePoint k) * doublePointX k) • b) = 0; rw [f.map_smul]
      change doublePointAugmentation k (2 * doublePointX k) * f b = 0
      rw [map_mul, doublePointAugmentation_doublePointX, mul_zero, zero_mul]

private noncomputable def homDoublePointFieldEquiv :
    (DoublePoint k →ₗ[DoublePoint k] k) ≃ₗ[k] k where
  toFun f := f 1
  invFun c :=
    { toFun b := doublePointAugmentation k b * c
      map_add' b₁ b₂ := by rw [map_add, add_mul]
      map_smul' b₁ b₂ := by
        change doublePointAugmentation k (b₁ * b₂) * c =
          doublePointAugmentation k b₁ * (doublePointAugmentation k b₂ * c)
        rw [map_mul, mul_assoc] }
  left_inv f := LinearMap.ext fun b ↦ by
    conv_rhs => rw [← mul_one b, show b * 1 = b • (1 : DoublePoint k) from rfl, f.map_smul]
    rfl
  right_inv c := by change doublePointAugmentation k 1 * c = c; rw [map_one, one_mul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical `k`-linear isomorphism `T^0(E, k) ≃ₗ[k] k` at the central fiber of `DoublePoint k`. -/
noncomputable def doublePointTangentEquivField :
    (doublePointTwoTermComplex k).tangentModule k ≃ₗ[k] k :=
  LinearEquiv.ofLinearMap
    { toFun f := homDoublePointFieldEquiv k f.1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    { toFun c := ⟨(homDoublePointFieldEquiv k).symm c, by
        change (doublePointTwoTermComplex k).dualDiff k ((homDoublePointFieldEquiv k).symm c) = 0
        rw [dualDiff_doublePoint_field_eq_zero]; rfl⟩
      map_add' c₁ c₂ := Subtype.ext (map_add (homDoublePointFieldEquiv k).symm c₁ c₂)
      map_smul' a c := Subtype.ext (map_smul (homDoublePointFieldEquiv k).symm a c) }
    (LinearMap.ext fun c ↦ (homDoublePointFieldEquiv k).apply_symm_apply c)
    (LinearMap.ext fun f ↦ Subtype.ext ((homDoublePointFieldEquiv k).symm_apply_apply f.1))

/-- Finite-dimensionality of `T^0(E, k)` over `k` for `DoublePoint k`. -/
scoped instance instFiniteDoublePointTangent :
    Module.Finite k ((doublePointTwoTermComplex k).tangentModule k) :=
  Module.Finite.equiv (doublePointTangentEquivField k).symm

/-- `dim_k T^0(E, k) = 1` for the double point `B = k[X] / (X²)` over any field `k`. -/
@[simp, grind =]
theorem finrank_tangentModule_doublePoint :
    Module.finrank k ((doublePointTwoTermComplex k).tangentModule k) = 1 :=
  (doublePointTangentEquivField k).finrank_eq.trans (Module.finrank_self k)

private noncomputable def homDoublePointFieldLinearMap :
    (DoublePoint k →ₗ[DoublePoint k] k) →ₗ[DoublePoint k] k :=
  { toFun := fun f ↦ f 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Canonical `k`-linear isomorphism `Ob(E, k) ≃ₗ[k] k` at the central fiber of `DoublePoint k`. -/
noncomputable def doublePointObstructionEquivField :
    (doublePointTwoTermComplex k).obstructionModule k ≃ₗ[k] k :=
  have hle : LinearMap.range ((doublePointTwoTermComplex k).dualDiff k) ≤
      LinearMap.ker (homDoublePointFieldLinearMap k) := by
    rw [dualDiff_doublePoint_field_eq_zero, LinearMap.range_zero]; exact bot_le
  LinearEquiv.ofLinearMap
    ((Submodule.liftQ (LinearMap.range ((doublePointTwoTermComplex k).dualDiff k))
      (homDoublePointFieldLinearMap k) hle).restrictScalars k)
    ((((doublePointTwoTermComplex k).obstructionMk k).restrictScalars k) ∘ₗ
      (homDoublePointFieldEquiv k).symm.toLinearMap)
    (LinearMap.ext fun c ↦ (homDoublePointFieldEquiv k).apply_symm_apply c)
    (LinearMap.ext fun q ↦ by
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact congrArg ((doublePointTwoTermComplex k).obstructionMk k)
        ((homDoublePointFieldEquiv k).symm_apply_apply f))

/-- Finite-dimensionality of `Ob(E, k)` over `k` for `DoublePoint k`. -/
scoped instance instFiniteDoublePointObstruction :
    Module.Finite k ((doublePointTwoTermComplex k).obstructionModule k) :=
  Module.Finite.equiv (doublePointObstructionEquivField k).symm

/-- `dim_k Ob(E, k) = 1` for the double point `B = k[X] / (X²)` over any field `k`. -/
@[simp, grind =]
theorem finrank_obstructionModule_doublePoint :
    Module.finrank k ((doublePointTwoTermComplex k).obstructionModule k) = 1 :=
  (doublePointObstructionEquivField k).finrank_eq.trans (Module.finrank_self k)

/-- At the central fiber `M = k`, `exalObstructionMap : Exal k (DoublePoint k) k → Ob(E, k)` is
bijective. -/
theorem bijective_exalObstructionMap_doublePoint :
    Function.Bijective ((doublePointObstructionHom k).exalObstructionMap k) := by
  refine ⟨Module.TwoTermHom.IsObstructionTheory.exalObstructionMap_injective
    (doublePointObstructionHom k) k, fun y ↦ ?_⟩
  obtain ⟨α, rfl⟩ := (doublePointTwoTermComplex k).obstructionMk_surjective k y
  let eNeg : (doublePointTwoTermComplex k).negOne ≃ₗ[DoublePoint k]
      (doublePointExtension k).Cotangent :=
    LinearEquiv.ofBijective (doublePointHomNegOne k) (doublePointHomNegOne_bijective k)
  refine ⟨PaperLib.Algebra.Extension.exalClassifyingMap
    (doublePointExtension k) (α ∘ₗ eNeg.symm.toLinearMap), ?_⟩
  rw [Module.TwoTermHom.exalObstructionMap_exalClassifyingMap]
  congr 1; exact LinearMap.ext fun b ↦ congrArg α (eNeg.symm_apply_apply b)

/-- Canonical `k`-linear isomorphism `Exal k (DoublePoint k) k ≃ₗ[k] k`. -/
noncomputable def doublePointExalEquivField : Exal k (DoublePoint k) k ≃ₗ[k] k :=
  (LinearEquiv.ofBijective (((doublePointObstructionHom k).exalObstructionMap k).restrictScalars k)
    (bijective_exalObstructionMap_doublePoint k)).trans (doublePointObstructionEquivField k)

/-- Finite-dimensionality of `Exal k (DoublePoint k) k` over `k`. -/
scoped instance instFiniteDoublePointExal : Module.Finite k (Exal k (DoublePoint k) k) :=
  Module.Finite.equiv (doublePointExalEquivField k).symm

/-- `dim_k Exal_k(k[X] / (X²), k) = 1` over any field `k`. -/
@[simp, grind =]
theorem finrank_exal_doublePoint : Module.finrank k (Exal k (DoublePoint k) k) = 1 :=
  (doublePointExalEquivField k).finrank_eq.trans (Module.finrank_self k)

private noncomputable def tripleToDoubleAlgHom : TriplePoint k →ₐ[k] DoublePoint k :=
  Ideal.Quotient.liftₐ (Ideal.span ({X ^ 3} : Set k[X]))
    (Ideal.Quotient.mkₐ k (Ideal.span ({X ^ 2} : Set k[X]))) fun a ha ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 ha
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨X * q, by ring⟩)

private noncomputable def fieldToTripleAddHom : k →+ TriplePoint k :=
  { toFun := fun c ↦ Ideal.Quotient.mk (Ideal.span ({X ^ 3} : Set k[X])) (C c * X ^ 2)
    map_zero' := by simp, map_add' := fun a b ↦ by simp [add_mul] }

private theorem fieldToTripleAddHom_injective : Function.Injective (fieldToTripleAddHom k) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hc)
  by_contra hc0
  have hq0 : q ≠ 0 := fun h ↦ hc0 <| C_eq_zero.1 <|
    (mul_eq_zero.1 (by simpa [h] using hq : C c * X ^ 2 = 0)).resolve_right
      (pow_ne_zero 2 X_ne_zero)
  have hdeg := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_mul (C_ne_zero.2 hc0) (pow_ne_zero 2 X_ne_zero),
    Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow,
    Polynomial.natDegree_mul (pow_ne_zero 3 X_ne_zero) hq0, Polynomial.natDegree_X_pow] at hdeg
  omega

private theorem exact_fieldToTriple_tripleToDouble :
    Function.Exact (fieldToTripleAddHom k) (tripleToDoubleAlgHom k) := fun z ↦ by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨fun hp ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hp)
    refine ⟨q.coeff 0, Ideal.Quotient.eq.2 <| Ideal.mem_span_singleton.2 ?_⟩
    exact ⟨-q.divX, by have hq := X_mul_divX_add q; linear_combination X ^ 2 * hq⟩
  · rw [← hc]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨C c, by ring⟩)

/-- Canonical non-split square-zero `k`-algebra extension
`0 → k → k[X] / (X³) → k[X] / (X²) → 0` of `DoublePoint k` by `k`. -/
noncomputable def doublePointTripleSquareZeroExtension :
    SquareZeroExtension.{u} k (DoublePoint k) k where
  Ring := TriplePoint k
  π := tripleToDoubleAlgHom k
  π_surjective b := let ⟨p, hp⟩ := Ideal.Quotient.mk_surjective b; ⟨Ideal.Quotient.mk _ p, hp⟩
  ι := fieldToTripleAddHom k
  ι_injective := fieldToTripleAddHom_injective k
  exact := exact_fieldToTriple_tripleToDouble k
  mul_ι z c := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ (C c * X ^ 2) =
      Ideal.Quotient.mk _ (C (doublePointAugmentation k (Ideal.Quotient.mk _ p) * c) * X ^ 2)
    rw [← map_mul, doublePointAugmentation_mk, C_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨p.divX * C c, by have hp := X_mul_divX_add p; linear_combination -(C c * X ^ 2) * hp⟩

private theorem no_algHom_section_tripleToDouble (f : DoublePoint k →ₐ[k] TriplePoint k)
    (hf : ∀ b, tripleToDoubleAlgHom k (f b) = b) : False := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (f (doublePointX k))
  have hπ : tripleToDoubleAlgHom k (Ideal.Quotient.mk _ y) = doublePointX k :=
    hy.symm ▸ hf (doublePointX k)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hπ)
  have hy_eq : y = X + X ^ 2 * q := eq_add_of_sub_eq' hq
  have hsq0 : Ideal.Quotient.mk (Ideal.span ({X ^ 3} : Set k[X])) (y ^ 2) = 0 := by
    rw [map_pow, hy, ← map_pow, doublePointX_sq, map_zero]
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hsq0)
  have hx2 : X ^ 2 = X ^ 3 * (r - 2 * q - X * q ^ 2) := by
    linear_combination hr - (y + X + X ^ 2 * q) * hy_eq
  have hc := congrArg (fun p : k[X] ↦ p.coeff 2) hx2
  simp [pow_succ, mul_assoc] at hc

/-- `0 → k → k[X] / (X³) → k[X] / (X²) → 0` admits no `k`-algebra splitting over any field `k`. -/
theorem isEmpty_splitting_doublePointTriple :
    IsEmpty (doublePointTripleSquareZeroExtension k).Splitting :=
  ⟨fun s ↦ no_algHom_section_tripleToDouble k s.toAlgHom s.π_toAlgHom⟩

/-- The obstruction class of `0 → k → k[X] / (X³) → k[X] / (X²) → 0` in `Ob(E, k)` is nonzero,
witnessing nontrivial obstructedness of `DoublePoint k` over every field `k`. -/
theorem exalObstructionMap_doublePointTriple_ne_zero :
    (doublePointObstructionHom k).exalObstructionMap k
      (PaperLib.SquareZeroExtension.generalExtensionClass
        (doublePointTripleSquareZeroExtension k)) ≠ 0 := fun h0 ↦
  (isEmpty_splitting_doublePointTriple k).false
    ((Module.TwoTermHom.IsObstructionTheory.nonempty_splitting_iff_exalObstructionMap_eq_zero
      (doublePointObstructionHom k) (doublePointTripleSquareZeroExtension k)).2 h0).some

/-- Consequently, `DoublePoint k = k[X] / (X²)` is not formally smooth over `k`. -/
theorem not_formallySmooth_doublePoint : ¬ Algebra.FormallySmooth k (DoublePoint k) := fun hsm ↦ by
  have : Algebra.FormallySmooth k (DoublePoint k) := hsm
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective k (DoublePoint k)
    (RingHom.ker (doublePointTripleSquareZeroExtension k).π)
    (doublePointTripleSquareZeroExtension k).sq_ker_π
    (Ideal.quotientKerAlgEquivOfSurjective
      (doublePointTripleSquareZeroExtension k).π_surjective).symm.toAlgHom
  refine (isEmpty_splitting_doublePointTriple k).false ⟨g, fun b ↦ ?_⟩
  let eqv := Ideal.quotientKerAlgEquivOfSurjective
    (doublePointTripleSquareZeroExtension k).π_surjective
  exact (congrArg eqv (AlgHom.congr_fun hg b)).trans (eqv.apply_symm_apply b)

end DoublePointObstruction

end Algebra
