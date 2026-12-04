/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.SkewBrace.RegularSubgroup
public import PaperLib.FieldTheory.Galois.HopfGalois.GreitherPareigis
public import PaperLib.FieldTheory.Galois.HopfGalois.NoetherGeneric

import Mathlib.Algebra.Ring.ULift
import Mathlib.RingTheory.Flat.Basic

/-!
# Greither–Pareigis Correspondence for Group-Typed Hopf–Galois Structures and Orbit Counting

This module wraps `PaperLib.HopfAlgebra.IsFieldHopfGalois` and
`PaperLib.HopfAlgebra.FieldHopfGaloisEquiv` into universe-polymorphic Hopf–Galois structures
`PaperLib.HopfGaloisStructure.{w} F E`, isomorphism classes `PaperLib.HopfGaloisIsoClass.{w} F E`,
and group-typed isomorphism classes `PaperLib.HopfGaloisIsoClass.OfType.{w} F E M`, and
establishes:

1. **Endomorphism-range smallness**: canonical universe reduction
   `PaperLib.HopfGaloisIsoClass.OfType.{max v w'} F E M ≃`
   `PaperLib.HopfGaloisIsoClass.OfType.{v} F E M` via
   `LinearMap.range (PaperLib.HopfGalois.actionMap F S.HopfAlg E)` inside `E →ₗ[F] E : Type v`.
2. **Greither–Pareigis subgroup & normalized regular subgroup bijections**:
   `PaperLib.HopfGaloisIsoClass.OfType.equivGreitherPareigisSubgroup`,
   `PaperLib.HopfGaloisIsoClass.OfType.equivNormalizedRegularSubgroup`, and
   `PaperLib.HopfGaloisIsoClass.OfType.equivNormalizedRegularSubgroupOfGal` on any finite Galois
   extension `E / F` with `eGal : (E ≃ₐ[F] E) ≃* Γ`.
3. **Koch–Truman / Nejabati-Zenouz orbit–stabilizer enumeration formula**:
   `PaperLib.HopfGaloisIsoClass.OfType.card_eq_sum_skewLeftBrace` expressing
   `Nat.card (PaperLib.HopfGaloisIsoClass.OfType.{max v w} F E M)` as
   `∑ i : ι, Nat.card (MulAut (R i)) / Nat.card (SkewLeftBraceEquiv (R i) (R i))` over any
   complete family `R : ι → Type` of pairwise non-isomorphic skew left braces with multiplicative
   group `Γ` and additive group `M`.
4. **Classical Galois structure & generic non-vacuity**:
   `PaperLib.HopfGaloisStructure.classical`, `PaperLib.HopfGaloisStructure.isOfType_classical`,
   `PaperLib.HopfGalois.isOfType_classical_generic`, and
   `PaperLib.HopfGalois.instNonemptyOfTypeGeneric`.

## Main definitions

- `PaperLib.HopfGalois.actionMap`: `F`-linear action map `H →ₗ[F] (E →ₗ[F] E)` built from
  `PaperLib.HopfAlgebra.fieldGaloisMap`.
- `PaperLib.HopfGaloisStructure`, `PaperLib.HopfGaloisStructure.Equiv`,
  `PaperLib.HopfGaloisStructure.ofAlgEquiv`, `PaperLib.HopfGaloisStructure.ofAlgEquivEquiv`,
  `PaperLib.HopfGaloisStructure.ulift`, `PaperLib.HopfGaloisStructure.uliftEquiv`,
  `PaperLib.HopfGaloisStructure.endRange`, `PaperLib.HopfGaloisStructure.endRangeEquiv`,
  `PaperLib.HopfGaloisStructure.isoSetoid`, `PaperLib.HopfGaloisIsoClass`,
  `PaperLib.HopfGaloisStructure.toIsoClass`, `PaperLib.HopfGaloisStructure.IsOfType`,
  `PaperLib.HopfGaloisIsoClass.IsOfType`, `PaperLib.HopfGaloisIsoClass.OfType`,
  `PaperLib.HopfGaloisIsoClass.OfType.smallEquivEnd`.
- `PaperLib.NormalizedRegularSubgroup.congr`,
  `PaperLib.NormalizedRegularSubgroup.subgroupMulEquivCongr`,
  `PaperLib.NormalizedRegularSubgroup.subtypeCongr`,
  `PaperLib.Equiv.Perm.IsGreitherPareigisSubgroup.equivNormalizedRegularSubgroup`.
- `PaperLib.HopfGaloisStructure.classical`,
  `PaperLib.HopfGaloisStructure.classicalBaseChangeBialgEquiv`.

## Main results

- `PaperLib.HopfGalois.actionMap_apply`, `PaperLib.HopfGalois.actionMap_one`,
  `PaperLib.HopfGalois.actionMap_mul`, `PaperLib.HopfGaloisStructure.actionMap_injective`.
- `PaperLib.Equiv.Perm.isGreitherPareigisSubgroup_iff_normalized`,
  `PaperLib.HopfGaloisIsoClass.OfType.equivGreitherPareigisSubgroup`,
  `PaperLib.HopfGaloisIsoClass.OfType.equivNormalizedRegularSubgroup`,
  `PaperLib.HopfGaloisIsoClass.OfType.equivNormalizedRegularSubgroupOfGal`,
  `PaperLib.HopfGaloisIsoClass.OfType.card_eq_sum_skewLeftBrace`.
- `PaperLib.HopfGaloisStructure.isOfType_classical`,
  `PaperLib.HopfGalois.isOfType_classical_generic`,
  `PaperLib.HopfGalois.instNonemptyOfTypeGeneric`.

## References

- C. Greither and B. Pareigis, *Hopf Galois theory for separable field extensions*,
  J. Algebra 106 (1987), 239–258, doi:10.1016/0021-8693(87)90029-9.
- N. P. Byott, *Uniqueness of Hopf Galois structure for separable field extensions*,
  Comm. Algebra 24 (1996), 3217–3228, doi:10.1080/00927879608825743.
- L. N. Childs, *Taming Wild Extensions: Hopf Algebras and Local Galois Module Theory*,
  Math. Surveys Monogr. 80, AMS, 2000, doi:10.1090/surv/080.
- A. Smoktunowicz and L. Vendramin, *On skew braces* (with an appendix by N. Byott and
  L. Vendramin), J. Comb. Algebra 2 (2018), 47–86, doi:10.4171/jca/2-1-3.
- K. Nejabati Zenouz, *Skew braces and Hopf–Galois structures of Heisenberg type*,
  J. Algebra 524 (2019), 187–225, doi:10.1016/j.jalgebra.2019.01.012.
- A. Koch and P. J. Truman, *Opposite skew left braces and applications*,
  J. Algebra 546 (2020), 218–235, doi:10.1016/j.jalgebra.2019.10.033.
- L. N. Childs, C. Greither, K. Keating, A. Koch, T. Kohl, P. J. Truman, and R. G. Underwood,
  *Hopf Algebras and Galois Module Theory*, Math. Surveys Monogr. 260, AMS, 2021,
  doi:10.1090/surv/260.
-/

public section

open scoped Coalgebra TensorProduct

namespace PaperLib

/-! ### 1. Action map, bundled Hopf–Galois structures, isomorphism classes, and universe smallness
-/

namespace HopfGalois

section ActionMap

universe u v w

variable (F : Type u) (H : Type w) (E : Type v)
  [Field F] [Field E] [Algebra F E] [Ring H] [HopfAlgebra F H]
  [Module H E] [IsScalarTower F H E] [Bialgebra.LeftModuleAlgebra F H E]

/-- The `F`-linear action map `H →ₗ[F] (E →ₗ[F] E)` obtained by restricting
`PaperLib.HopfAlgebra.fieldGaloisMap F E H` along `h ↦ (1 : E) ⊗ₜ[F] h`. -/
noncomputable def actionMap : H →ₗ[F] (E →ₗ[F] E) :=
  (HopfAlgebra.fieldGaloisMap F E H).comp (_root_.TensorProduct.mk F E H 1)

variable {F H E} in
omit [Bialgebra.LeftModuleAlgebra F H E] in
@[simp, grind =]
theorem actionMap_apply (h : H) (x : E) : actionMap F H E h x = h • x := by
  simp [actionMap, HopfAlgebra.fieldGaloisMap_tmul_apply]

variable {F H E} in
omit [Bialgebra.LeftModuleAlgebra F H E] in
@[simp]
theorem actionMap_one : actionMap F H E (1 : H) = 1 :=
  LinearMap.ext fun x ↦ by simp

variable {F H E} in
omit [Bialgebra.LeftModuleAlgebra F H E] in
/-- `PaperLib.HopfGalois.actionMap` converts multiplication in `H` into composition in
`E →ₗ[F] E`. -/
theorem actionMap_mul (h₁ h₂ : H) :
    actionMap F H E (h₁ * h₂) = actionMap F H E h₁ * actionMap F H E h₂ :=
  LinearMap.ext fun x ↦ by simp [mul_smul]

end ActionMap

end HopfGalois

/-- A bundled **Hopf–Galois structure** on a field extension `E / F`, packaging an `F`-Hopf
algebra `HopfAlg` in universe `w` together with
`[PaperLib.HopfAlgebra.IsFieldHopfGalois F E HopfAlg]`. -/
structure HopfGaloisStructure.{w, u, v} (F : Type u) (E : Type v)
    [Field F] [Field E] [Algebra F E] : Type (max u v (w + 1)) where
  /-- Underlying carrier of the acting `F`-Hopf algebra. -/
  HopfAlg : Type w
  /-- Ring structure on `HopfAlg`. -/
  [instRing : Ring HopfAlg]
  /-- `F`-Hopf algebra structure on `HopfAlg`. -/
  [instHopfAlgebra : HopfAlgebra F HopfAlg]
  /-- Left `HopfAlg`-module structure on `E`. -/
  [instModule : Module HopfAlg E]
  /-- Scalar-tower compatibility between `F`, `HopfAlg`, and `E`. -/
  [instIsScalarTower : IsScalarTower F HopfAlg E]
  /-- Left `HopfAlg`-module algebra measuring axioms on `E`. -/
  [instLeftModuleAlgebra : Bialgebra.LeftModuleAlgebra F HopfAlg E]
  /-- Field Hopf–Galois witness on `HopfAlg`. -/
  [instIsFieldHopfGalois : HopfAlgebra.IsFieldHopfGalois F E HopfAlg]

attribute [instance]
  HopfGaloisStructure.instRing
  HopfGaloisStructure.instHopfAlgebra
  HopfGaloisStructure.instModule
  HopfGaloisStructure.instIsScalarTower
  HopfGaloisStructure.instLeftModuleAlgebra
  HopfGaloisStructure.instIsFieldHopfGalois

namespace HopfGaloisStructure

section Core

universe w w₁ w₂ u v

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]

/-- Canonical equivalence between
`PaperLib.HopfAlgebra.FieldHopfGaloisEquiv F E S₁.HopfAlg S₂.HopfAlg` types across universes `w₁`
and `w₂`. -/
abbrev Equiv (S₁ : HopfGaloisStructure.{w₁} F E) (S₂ : HopfGaloisStructure.{w₂} F E) :
    Type (max w₁ w₂) :=
  HopfAlgebra.FieldHopfGaloisEquiv F E S₁.HopfAlg S₂.HopfAlg

private lemma one_tmul_injective (M : Type w) [AddCommGroup M] [Module F M] :
    Function.Injective (_root_.TensorProduct.mk F E M 1) := by
  intro m₁ m₂ hm
  have hflat : Function.Injective (LinearMap.rTensor M (Algebra.linearMap F E)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (Algebra.linearMap F E)
      (RingHom.injective (algebraMap F E))
  apply (_root_.TensorProduct.lid F M).symm.injective
  apply hflat
  simpa using hm

/-- Over a field extension `E / F`, `PaperLib.HopfGalois.actionMap F S.HopfAlg E` is injective. -/
theorem actionMap_injective (S : HopfGaloisStructure.{w} F E) :
    Function.Injective (HopfGalois.actionMap F S.HopfAlg E) := by
  intro h₁ h₂ hh
  apply one_tmul_injective (F := F) (E := E) S.HopfAlg
  exact S.instIsFieldHopfGalois.bijective_fieldGaloisMap.injective
    (LinearMap.ext fun x ↦ by
      have hx := LinearMap.congr_fun hh x
      simpa [HopfGalois.actionMap_apply, HopfAlgebra.fieldGaloisMap_tmul_apply] using hx)

end Core

section IsoSetoid

/-- Equivalence `Setoid` on `PaperLib.HopfGaloisStructure.{w'} F E` given by
`Nonempty (PaperLib.HopfAlgebra.FieldHopfGaloisEquiv F E S₁.HopfAlg S₂.HopfAlg)`. -/
def isoSetoid.{w', u, v} (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E] :
    Setoid (HopfGaloisStructure.{w'} F E) where
  r S₁ S₂ := Nonempty (HopfAlgebra.FieldHopfGaloisEquiv F E S₁.HopfAlg S₂.HopfAlg)
  iseqv :=
    { refl := fun S ↦ ⟨HopfAlgebra.FieldHopfGaloisEquiv.refl F E S.HopfAlg⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁₂⟩ ⟨e₂₃⟩ ↦ ⟨e₁₂.trans e₂₃⟩ }

@[simp, grind =]
theorem isoSetoid_rel.{w, u, v} {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    {S₁ S₂ : HopfGaloisStructure.{w} F E} :
    (isoSetoid.{w} F E).r S₁ S₂ ↔
      Nonempty (HopfAlgebra.FieldHopfGaloisEquiv F E S₁.HopfAlg S₂.HopfAlg) :=
  Iff.rfl

end IsoSetoid

end HopfGaloisStructure

/-- Quotient type of **isomorphism classes of Hopf–Galois structures** on `E / F` at carrier
universe `w`. -/
@[expose]
def HopfGaloisIsoClass.{w, u, v} (F : Type u) (E : Type v)
    [Field F] [Field E] [Algebra F E] : Type (max u v (w + 1)) :=
  Quotient (HopfGaloisStructure.isoSetoid.{w} F E)

namespace HopfGaloisStructure

section TypeAndTransport

universe w w' w₁ w₂ u v uM uM₁ uM₂

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]

/-- Canonical projection sending `S : PaperLib.HopfGaloisStructure.{w} F E` to its isomorphism
class in `PaperLib.HopfGaloisIsoClass.{w} F E`. -/
@[expose]
def toIsoClass (S : HopfGaloisStructure.{w} F E) : HopfGaloisIsoClass.{w} F E :=
  Quotient.mk (isoSetoid.{w} F E) S

@[simp, grind =]
theorem toIsoClass_eq_iff {S₁ S₂ : HopfGaloisStructure.{w} F E} :
    S₁.toIsoClass = S₂.toIsoClass ↔
      Nonempty (HopfAlgebra.FieldHopfGaloisEquiv F E S₁.HopfAlg S₂.HopfAlg) :=
  Quotient.eq

/-- Predicate asserting that `S` has **type `M`**, i.e., `(E ⊗[F] S.HopfAlg) ≃ₐc[E]
MonoidAlgebra E M`. -/
def IsOfType (S : HopfGaloisStructure.{w} F E) (M : Type uM) [Monoid M] : Prop :=
  Nonempty ((E ⊗[F] S.HopfAlg) ≃ₐc[E] MonoidAlgebra E M)

@[grind =]
theorem isOfType_iff (S : HopfGaloisStructure.{w} F E) (M : Type uM) [Monoid M] :
    S.IsOfType M ↔ Nonempty ((E ⊗[F] S.HopfAlg) ≃ₐc[E] MonoidAlgebra E M) :=
  Iff.rfl

/-- `PaperLib.HopfGaloisStructure.IsOfType` is invariant under monoid isomorphisms `M₁ ≃* M₂`. -/
theorem isOfType_congr_monoid (S : HopfGaloisStructure.{w} F E)
    {M₁ : Type uM₁} {M₂ : Type uM₂} [Monoid M₁] [Monoid M₂] (eM : M₁ ≃* M₂) :
    S.IsOfType M₁ ↔ S.IsOfType M₂ :=
  ⟨fun ⟨e⟩ ↦ ⟨e.trans (MonoidAlgebra.domCongrBialgEquiv E E eM)⟩,
    fun ⟨e⟩ ↦ ⟨e.trans (MonoidAlgebra.domCongrBialgEquiv E E eM.symm)⟩⟩

private noncomputable def baseChangeBialgEquiv
    {S₁ : HopfGaloisStructure.{w₁} F E} {S₂ : HopfGaloisStructure.{w₂} F E}
    (e : HopfAlgebra.FieldHopfGaloisEquiv F E S₁.HopfAlg S₂.HopfAlg) :
    (E ⊗[F] S₁.HopfAlg) ≃ₐc[E] (E ⊗[F] S₂.HopfAlg) :=
  BialgEquiv.ofBialgHom
    (Bialgebra.TensorProduct.map (BialgHom.id E E) e.toBialgEquiv.toBialgHom)
    (Bialgebra.TensorProduct.map (BialgHom.id E E) e.toBialgEquiv.symm.toBialgHom)
    (BialgHom.coe_toAlgHom_injective <| by
      apply Algebra.TensorProduct.ext
      · ext
      · ext y
        change (1 : E) ⊗ₜ[F] e (e.symm y) = 1 ⊗ₜ[F] y
        rw [HopfAlgebra.FieldHopfGaloisEquiv.apply_symm_apply])
    (BialgHom.coe_toAlgHom_injective <| by
      apply Algebra.TensorProduct.ext
      · ext
      · ext x
        change (1 : E) ⊗ₜ[F] e.symm (e x) = 1 ⊗ₜ[F] x
        rw [HopfAlgebra.FieldHopfGaloisEquiv.symm_apply_apply])

/-- `PaperLib.HopfGaloisStructure.IsOfType` transfers across any
`PaperLib.HopfAlgebra.FieldHopfGaloisEquiv`. -/
theorem isOfType_iff_of_equiv
    {S₁ : HopfGaloisStructure.{w₁} F E} {S₂ : HopfGaloisStructure.{w₂} F E}
    (e : HopfAlgebra.FieldHopfGaloisEquiv F E S₁.HopfAlg S₂.HopfAlg)
    (M : Type uM) [Monoid M] :
    S₁.IsOfType M ↔ S₂.IsOfType M :=
  ⟨fun ⟨φ⟩ ↦ ⟨(baseChangeBialgEquiv e).symm.trans φ⟩,
    fun ⟨ψ⟩ ↦ ⟨(baseChangeBialgEquiv e).trans ψ⟩⟩

private lemma assoc_map_three {H : Type w} {H' : Type w'} [AddCommGroup H] [Module F H]
    [AddCommGroup H'] [Module F H'] (f : H →ₗ[F] H') (z : (H ⊗[F] H) ⊗[F] H) :
    _root_.TensorProduct.assoc F H' H' H'
        (_root_.TensorProduct.map (_root_.TensorProduct.map f f) f z) =
      _root_.TensorProduct.map f (_root_.TensorProduct.map f f)
        (_root_.TensorProduct.assoc F H H H z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul u c =>
    induction u using _root_.TensorProduct.inductionOn with
    | tmul a b => rfl
    | add u₁ u₂ hu₁ hu₂ =>
      rw [_root_.TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hu₁, hu₂]
  | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]

private lemma map_comp_rTensor {A₀ A₁ A₂ B₁ B₂ : Type*} [AddCommGroup A₀] [Module F A₀]
    [AddCommGroup A₁] [Module F A₁] [AddCommGroup A₂] [Module F A₂]
    [AddCommGroup B₁] [Module F B₁] [AddCommGroup B₂] [Module F B₂]
    (p : A₁ →ₗ[F] B₁) (q : A₂ →ₗ[F] B₂) (r : A₀ →ₗ[F] A₁) (z : A₀ ⊗[F] A₂) :
    _root_.TensorProduct.map (p ∘ₗ r) q z =
      _root_.TensorProduct.map p q (r.rTensor A₂ z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b => rfl
  | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, hz₁, hz₂]

private lemma map_comp_lTensor {A₀ A₁ A₂ B₁ B₂ : Type*} [AddCommGroup A₀] [Module F A₀]
    [AddCommGroup A₁] [Module F A₁] [AddCommGroup A₂] [Module F A₂]
    [AddCommGroup B₁] [Module F B₁] [AddCommGroup B₂] [Module F B₂]
    (p : A₁ →ₗ[F] B₁) (q : A₂ →ₗ[F] B₂) (r : A₀ →ₗ[F] A₂) (z : A₁ ⊗[F] A₀) :
    _root_.TensorProduct.map p (q ∘ₗ r) z =
      _root_.TensorProduct.map p q (r.lTensor A₁ z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b => rfl
  | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, hz₁, hz₂]

@[instance_reducible]
private noncomputable def transportCoalgebra {H : Type w} [Ring H] [HopfAlgebra F H]
    {H' : Type w'} [Ring H'] [Algebra F H'] (e : H ≃ₐ[F] H') : Coalgebra F H' where
  comul := _root_.TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ
    Coalgebra.comul ∘ₗ e.symm.toLinearMap
  counit := Coalgebra.counit ∘ₗ e.symm.toLinearMap
  coassoc := by
    ext x
    have hgf : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := by ext y; simp
    have hL : (_root_.TensorProduct.map
        (_root_.TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ
          Coalgebra.comul ∘ₗ e.symm.toLinearMap) LinearMap.id)
          (_root_.TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul (e.symm x))) =
        _root_.TensorProduct.map (_root_.TensorProduct.map e.toLinearMap e.toLinearMap)
          e.toLinearMap ((Coalgebra.comul.rTensor H) (Coalgebra.comul (e.symm x))) := by
      rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, LinearMap.comp_assoc,
        LinearMap.comp_assoc, hgf, LinearMap.comp_id, LinearMap.id_comp, map_comp_rTensor]
    have hR : (_root_.TensorProduct.map LinearMap.id
        (_root_.TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ
          Coalgebra.comul ∘ₗ e.symm.toLinearMap))
          (_root_.TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul (e.symm x))) =
        _root_.TensorProduct.map e.toLinearMap
          (_root_.TensorProduct.map e.toLinearMap e.toLinearMap)
          ((Coalgebra.comul.lTensor H) (Coalgebra.comul (e.symm x))) := by
      rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, LinearMap.comp_assoc,
        LinearMap.comp_assoc, hgf, LinearMap.comp_id, LinearMap.id_comp, map_comp_lTensor]
    simp only [LinearMap.comp_apply, LinearMap.rTensor_def, LinearMap.lTensor_def,
      AlgEquiv.toLinearMap_apply]
    rw [hL, hR, LinearEquiv.coe_coe, assoc_map_three]
    congr 1
    exact Coalgebra.coassoc_apply (e.symm x)
  rTensor_counit_comp_comul := by
    ext x
    change (_root_.TensorProduct.map (Coalgebra.counit ∘ₗ e.symm.toLinearMap) LinearMap.id)
        (_root_.TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul (e.symm x))) =
      1 ⊗ₜ[F] x
    rw [← (ℛ F (e.symm x)).eq, map_sum, map_sum]
    simp only [_root_.TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
      AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply]
    conv_rhs => rw [← AlgEquiv.apply_symm_apply e x, ← Coalgebra.sum_counit_smul (ℛ F (e.symm x)),
      map_sum, _root_.TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [map_smul, ← _root_.TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  lTensor_counit_comp_comul := by
    ext x
    change (_root_.TensorProduct.map LinearMap.id (Coalgebra.counit ∘ₗ e.symm.toLinearMap))
        (_root_.TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul (e.symm x))) =
      x ⊗ₜ[F] 1
    rw [← (ℛ F (e.symm x)).eq, map_sum, map_sum]
    simp only [_root_.TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
      AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply]
    conv_rhs => rw [← AlgEquiv.apply_symm_apply e x, ← Coalgebra.sum_smul_counit (ℛ F (e.symm x)),
      map_sum, _root_.TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [map_smul, _root_.TensorProduct.smul_tmul, smul_eq_mul, mul_one]

@[instance_reducible]
private noncomputable def transportBialgebra {H : Type w} [Ring H] [HopfAlgebra F H]
    {H' : Type w'} [Ring H'] [Algebra F H'] (e : H ≃ₐ[F] H') : Bialgebra F H' :=
  let _ : Coalgebra F H' := transportCoalgebra e
  have he_map : (_root_.TensorProduct.map e.toLinearMap e.toLinearMap :
      H ⊗[F] H →ₗ[F] H' ⊗[F] H') =
      (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).toLinearMap := by ext a b; rfl
  Bialgebra.mk' F H'
    (by change Coalgebra.counit (R := F) (e.symm 1) = 1; rw [map_one, Bialgebra.counit_one])
    (fun {x y} ↦ by
      change Coalgebra.counit (R := F) (e.symm (x * y)) =
        Coalgebra.counit (R := F) (e.symm x) * Coalgebra.counit (R := F) (e.symm y)
      rw [map_mul, Bialgebra.counit_mul])
    (by
      change _root_.TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul (e.symm 1)) = 1
      rw [map_one, he_map, Bialgebra.comul_one, AlgHom.toLinearMap_apply, map_one])
    (fun {x y} ↦ by
      change _root_.TensorProduct.map e.toLinearMap e.toLinearMap
          (Coalgebra.comul (e.symm (x * y))) =
        _root_.TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul (e.symm x)) *
        _root_.TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul (e.symm y))
      rw [map_mul, he_map, Bialgebra.comul_mul, AlgHom.toLinearMap_apply, map_mul]; rfl)

private noncomputable def transportBialgEquiv {H : Type w} [Ring H] [HopfAlgebra F H]
    {H' : Type w'} [Ring H'] [instB : Bialgebra F H'] (e : H ≃ₐ[F] H')
    (hcomul : ∀ x : H', Coalgebra.comul (R := F) x =
      _root_.TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul (e.symm x)))
    (hcounit : ∀ x : H', Coalgebra.counit (R := F) x = Coalgebra.counit (e.symm x)) :
    H ≃ₐc[F] H' := by
  refine BialgEquiv.ofAlgEquiv e ?_ ?_
  · apply AlgHom.toLinearMap_injective; ext h
    change Coalgebra.counit (R := F) (e h) = Coalgebra.counit (R := F) h
    rw [hcounit, AlgEquiv.symm_apply_apply]
  · apply AlgHom.toLinearMap_injective; ext h
    change (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) (Coalgebra.comul h) =
      Coalgebra.comul (R := F) (e h)
    rw [hcomul, AlgEquiv.symm_apply_apply]
    have he_map : (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).toLinearMap =
        _root_.TensorProduct.map e.toLinearMap e.toLinearMap := by ext a b; rfl
    exact LinearMap.congr_fun he_map (Coalgebra.comul h)

@[instance_reducible]
private noncomputable def transportHopfAlgebra {H : Type w} [Ring H] [HopfAlgebra F H]
    {H' : Type w'} [Ring H'] [Algebra F H'] (e : H ≃ₐ[F] H') : HopfAlgebra F H' :=
  let _ : Bialgebra F H' := transportBialgebra e
  let _ : HopfAlgebraStruct F H' :=
    { toBialgebra := transportBialgebra e
      antipode := e.toLinearMap ∘ₗ HopfAlgebra.antipode F ∘ₗ e.symm.toLinearMap }
  let eb : H ≃ₐc[F] H' := transportBialgEquiv e (fun _ ↦ rfl) (fun _ ↦ rfl)
  HopfAlgebra.ofSurjective eb.toBialgHom eb.surjective fun a ↦ by
    change e (HopfAlgebra.antipode F a) =
      e (HopfAlgebra.antipode F (e.symm (e a)))
    rw [AlgEquiv.symm_apply_apply]

private lemma ofAlgEquiv_leftModuleAlgebra (S : HopfGaloisStructure.{w} F E) {H' : Type w'}
    [Ring H'] [instH : HopfAlgebra F H'] [instM : Module H' E] [instST : IsScalarTower F H' E]
    (e : S.HopfAlg ≃ₐ[F] H')
    (hcomul : ∀ x : H', Coalgebra.comul (R := F) x =
      _root_.TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul (e.symm x)))
    (hcounit : ∀ x : H', Coalgebra.counit (R := F) x = Coalgebra.counit (e.symm x))
    (hsmul : ∀ (h' : H') (x : E), h' • x = (e.symm h') • x) :
    Bialgebra.LeftModuleAlgebra F H' E where
  smul_mul_eq h' a b := by
    rw [hsmul, Bialgebra.LeftModuleAlgebra.smul_mul (k := F) (e.symm h') a b, hcomul]
    rw [← (ℛ F (e.symm h')).eq, map_sum, map_sum, map_sum, LinearMap.sum_apply,
      LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.TensorProduct.map_tmul, Bialgebra.actMulLinearMap_tmul,
      Bialgebra.actMulLinearMap_tmul, AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
      hsmul, hsmul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  smul_one_eq h' := by rw [hsmul, hcounit, Bialgebra.LeftModuleAlgebra.smul_one (k := F)]

private lemma ofAlgEquiv_bijective_galoisMap (S : HopfGaloisStructure.{w} F E) {H' : Type w'}
    [Ring H'] [instH : HopfAlgebra F H'] [instM : Module H' E] [instST : IsScalarTower F H' E]
    (e : S.HopfAlg ≃ₐ[F] H')
    (hsmul : ∀ (h' : H') (x : E), h' • x = (e.symm h') • x) :
    Function.Bijective (HopfAlgebra.fieldGaloisMap F E H') := by
  have hcomp : ⇑(HopfAlgebra.fieldGaloisMap F E H') =
      ⇑(HopfAlgebra.fieldGaloisMap F E S.HopfAlg) ∘
        ⇑(LinearEquiv.lTensor E e.symm.toLinearEquiv) := by
    ext z x
    change HopfAlgebra.fieldGaloisMap F E H' z x =
      HopfAlgebra.fieldGaloisMap F E S.HopfAlg (LinearEquiv.lTensor E e.symm.toLinearEquiv z) x
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a h' =>
      simp [HopfAlgebra.fieldGaloisMap_tmul_apply, hsmul]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hz₁, hz₂]
  rw [hcomp]
  exact S.instIsFieldHopfGalois.bijective_fieldGaloisMap.comp
    (LinearEquiv.lTensor E e.symm.toLinearEquiv).bijective

/-- Transport a `PaperLib.HopfGaloisStructure` along any `F`-algebra equivalence
`e : S.HopfAlg ≃ₐ[F] H'`. -/
noncomputable def ofAlgEquiv (S : HopfGaloisStructure.{w} F E) {H' : Type w'}
    [Ring H'] [Algebra F H'] (e : S.HopfAlg ≃ₐ[F] H') : HopfGaloisStructure.{w'} F E :=
  let instH : HopfAlgebra F H' := transportHopfAlgebra e
  let instM : Module H' E := Module.compHom E e.symm.toAlgHom.toRingHom
  let instST : @IsScalarTower F H' E _ instM.toSMul _ :=
    @IsScalarTower.mk F H' E _ instM.toSMul _ fun c h' x ↦ by
      change (e.symm (c • h')) • x = c • ((e.symm h') • x)
      rw [map_smul, smul_assoc]
  let instLMA : @Bialgebra.LeftModuleAlgebra F H' E _ _ instH.toBialgebra _ _ instM instST :=
    @ofAlgEquiv_leftModuleAlgebra F E _ _ _ S H' _ instH instM instST e
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  let instHFG : @HopfAlgebra.IsFieldHopfGalois F E H' _ _ _ _ instH instM instST instLMA :=
    @HopfAlgebra.IsFieldHopfGalois.mk F E H' _ _ _ _ instH instM instST instLMA
      (@ofAlgEquiv_bijective_galoisMap F E _ _ _ S H' _ instH instM instST e (fun _ _ ↦ rfl))
  { HopfAlg := H'
    instRing := inferInstance
    instHopfAlgebra := instH
    instModule := instM
    instIsScalarTower := instST
    instLeftModuleAlgebra := instLMA
    instIsFieldHopfGalois := instHFG }

/-- Canonical `PaperLib.HopfAlgebra.FieldHopfGaloisEquiv` from `S` to `S.ofAlgEquiv e`. -/
noncomputable def ofAlgEquivEquiv (S : HopfGaloisStructure.{w} F E) {H' : Type w'}
    [Ring H'] [Algebra F H'] (e : S.HopfAlg ≃ₐ[F] H') :
    HopfAlgebra.FieldHopfGaloisEquiv F E S.HopfAlg (S.ofAlgEquiv e).HopfAlg where
  toBialgEquiv := transportBialgEquiv (instB := (S.ofAlgEquiv e).instHopfAlgebra.toBialgebra)
    e (fun _ ↦ rfl) (fun _ ↦ rfl)
  map_smul' h x := by
    change (e.symm (e h)) • x = h • x
    rw [AlgEquiv.symm_apply_apply]

end TypeAndTransport

section ULiftTransport

@[instance_reducible]
private def uliftAlgebra.{w', u', w} {F : Type u'} [CommRing F] {H : Type w} [Ring H]
    [Algebra F H] : Algebra F (ULift.{w'} H) where
  algebraMap :=
    { toFun := fun c ↦ ULift.up (algebraMap F H c)
      map_one' := ULift.ext (map_one (algebraMap F H))
      map_mul' := fun a b ↦ ULift.ext (map_mul (algebraMap F H) a b)
      map_zero' := ULift.ext (map_zero (algebraMap F H))
      map_add' := fun a b ↦ ULift.ext (map_add (algebraMap F H) a b) }
  commutes' c x := ULift.ext (Algebra.commutes c x.down)
  smul_def' c x := ULift.ext (Algebra.smul_def c x.down)

private def uliftAlgEquiv.{w', u', w} {F : Type u'} [CommRing F] {H : Type w} [Ring H]
    [Algebra F H] [Algebra F (ULift.{w'} H)]
    (halg : ∀ c : F, algebraMap F (ULift.{w'} H) c = ULift.up (algebraMap F H c)) :
    H ≃ₐ[F] ULift.{w'} H :=
  { toFun := ULift.up
    invFun := ULift.down
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    commutes' := fun c ↦ (halg c).symm }

/-- Universe-lifted copy of `S : PaperLib.HopfGaloisStructure.{w} F E` on `ULift.{w'} S.HopfAlg`. -/
noncomputable def ulift.{w', w, u, v} {F : Type u} {E : Type v}
    [Field F] [Field E] [Algebra F E] (S : HopfGaloisStructure.{w} F E) :
    HopfGaloisStructure.{max w w'} F E :=
  let _ := uliftAlgebra (F := F) (H := S.HopfAlg)
  @ofAlgEquiv F E _ _ _ S (ULift.{w'} S.HopfAlg) _ uliftAlgebra
    (uliftAlgEquiv fun _ ↦ rfl)

/-- Canonical `PaperLib.HopfAlgebra.FieldHopfGaloisEquiv` from `S` to `S.ulift.{w'}`. -/
noncomputable def uliftEquiv.{w', w, u, v} {F : Type u} {E : Type v}
    [Field F] [Field E] [Algebra F E] (S : HopfGaloisStructure.{w} F E) :
    HopfAlgebra.FieldHopfGaloisEquiv F E S.HopfAlg (S.ulift.{w'}).HopfAlg :=
  let _ := uliftAlgebra (F := F) (H := S.HopfAlg)
  @ofAlgEquivEquiv F E _ _ _ S (ULift.{w'} S.HopfAlg) _ uliftAlgebra
    (uliftAlgEquiv fun _ ↦ rfl)

@[simp, grind =]
theorem isOfType_ulift_iff.{w', w, u, v, uM} {F : Type u} {E : Type v}
    [Field F] [Field E] [Algebra F E] (S : HopfGaloisStructure.{w} F E)
    (M : Type uM) [Monoid M] :
    (S.ulift.{w'}).IsOfType M ↔ S.IsOfType M :=
  (isOfType_iff_of_equiv (S.uliftEquiv.{w'}) M).symm

end ULiftTransport

section EndRangeTransport

universe w u v uM

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]

private noncomputable def actionAlgHom (S : HopfGaloisStructure.{w} F E) :
    S.HopfAlg →ₐ[F] (E →ₗ[F] E) :=
  AlgHom.ofLinearMap (HopfGalois.actionMap F S.HopfAlg E)
    HopfGalois.actionMap_one HopfGalois.actionMap_mul

@[instance_reducible]
private noncomputable def endRangeRing (S : HopfGaloisStructure.{w} F E) :
    Ring (LinearMap.range (HopfGalois.actionMap F S.HopfAlg E)) where
  __ := (LinearMap.range (HopfGalois.actionMap F S.HopfAlg E)).addCommGroup
  one := ⟨1, ⟨1, HopfGalois.actionMap_one⟩⟩
  mul u v := ⟨u.1 * v.1, by
    obtain ⟨h₁, hh₁⟩ := u.2; obtain ⟨h₂, hh₂⟩ := v.2
    exact ⟨h₁ * h₂, by rw [HopfGalois.actionMap_mul, hh₁, hh₂]⟩⟩
  npow n u := ⟨u.1 ^ n, by
    obtain ⟨h, hh⟩ := u.2
    exact ⟨h ^ n, by
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, HopfGalois.actionMap_mul, ih, hh]⟩⟩
  natCast n := ⟨n, ⟨n, map_natCast S.actionAlgHom n⟩⟩
  intCast z := ⟨z, ⟨z, map_intCast S.actionAlgHom z⟩⟩
  left_distrib a b c := Subtype.ext (mul_add a.1 b.1 c.1)
  right_distrib a b c := Subtype.ext (add_mul a.1 b.1 c.1)
  zero_mul a := Subtype.ext (zero_mul a.1)
  mul_zero a := Subtype.ext (mul_zero a.1)
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  npow_zero a := Subtype.ext (pow_zero a.1)
  npow_succ n a := Subtype.ext (pow_succ a.1 n)
  natCast_zero := Subtype.ext Nat.cast_zero
  natCast_succ n := Subtype.ext (Nat.cast_succ n)
  intCast_ofNat n := Subtype.ext (Int.cast_natCast n)
  intCast_negSucc n := Subtype.ext (Int.cast_negSucc n)

@[instance_reducible]
private noncomputable def endRangeAlgebra (S : HopfGaloisStructure.{w} F E) :
    @Algebra F (LinearMap.range (HopfGalois.actionMap F S.HopfAlg E)) _
      S.endRangeRing.toSemiring :=
  @Algebra.ofModule F (LinearMap.range (HopfGalois.actionMap F S.HopfAlg E)) _
    S.endRangeRing.toSemiring (LinearMap.range (HopfGalois.actionMap F S.HopfAlg E)).module
    (fun r u v ↦ Subtype.ext (smul_mul_assoc r u.1 v.1))
    (fun r u v ↦ Subtype.ext (mul_smul_comm r u.1 v.1))

private noncomputable def endRangeAlgEquiv (S : HopfGaloisStructure.{w} F E) :
    @AlgEquiv F S.HopfAlg (LinearMap.range (HopfGalois.actionMap F S.HopfAlg E))
      _ _ S.endRangeRing.toSemiring _ S.endRangeAlgebra :=
  let eqv :=
    (LinearEquiv.ofInjective (HopfGalois.actionMap F S.HopfAlg E) S.actionMap_injective).toEquiv
  @AlgEquiv.mk F S.HopfAlg (LinearMap.range (HopfGalois.actionMap F S.HopfAlg E))
    _ _ S.endRangeRing.toSemiring _ S.endRangeAlgebra eqv
    (fun h₁ h₂ ↦ Subtype.ext (HopfGalois.actionMap_mul h₁ h₂))
    (fun h₁ h₂ ↦ Subtype.ext (map_add (HopfGalois.actionMap F S.HopfAlg E) h₁ h₂))
    (fun c ↦ Subtype.ext (by
      change HopfGalois.actionMap F S.HopfAlg E (algebraMap F S.HopfAlg c) = c • (1 : E →ₗ[F] E)
      rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfGalois.actionMap_one]))

/-- Canonical small realization of `S : PaperLib.HopfGaloisStructure.{w} F E` directly on
`LinearMap.range (PaperLib.HopfGalois.actionMap F S.HopfAlg E)` inside `E →ₗ[F] E : Type v`. -/
noncomputable def endRange (S : HopfGaloisStructure.{w} F E) :
    HopfGaloisStructure.{v} F E :=
  @ofAlgEquiv F E _ _ _ S (LinearMap.range (HopfGalois.actionMap F S.HopfAlg E))
    S.endRangeRing S.endRangeAlgebra S.endRangeAlgEquiv

/-- Canonical `PaperLib.HopfAlgebra.FieldHopfGaloisEquiv` from `S` to `S.endRange`. -/
noncomputable def endRangeEquiv (S : HopfGaloisStructure.{w} F E) :
    HopfAlgebra.FieldHopfGaloisEquiv F E S.HopfAlg S.endRange.HopfAlg :=
  @ofAlgEquivEquiv F E _ _ _ S (LinearMap.range (HopfGalois.actionMap F S.HopfAlg E))
    S.endRangeRing S.endRangeAlgebra S.endRangeAlgEquiv

@[simp, grind =]
theorem isOfType_endRange_iff (S : HopfGaloisStructure.{w} F E) (M : Type uM) [Monoid M] :
    S.endRange.IsOfType M ↔ S.IsOfType M :=
  (isOfType_iff_of_equiv S.endRangeEquiv M).symm

end EndRangeTransport

end HopfGaloisStructure

namespace HopfGaloisIsoClass

section TypeAPI

universe w u v uM uM₁ uM₂

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]

/-- Group/monoid type predicate `IsOfType M` descended to `PaperLib.HopfGaloisIsoClass.{w} F E`. -/
def IsOfType (c : HopfGaloisIsoClass.{w} F E) (M : Type uM) [Monoid M] : Prop :=
  Quotient.liftOn c (fun S : HopfGaloisStructure.{w} F E ↦ S.IsOfType M)
    (fun _ _ ⟨e⟩ ↦ propext (HopfGaloisStructure.isOfType_iff_of_equiv e M))

@[simp, grind =]
theorem isOfType_toIsoClass (S : HopfGaloisStructure.{w} F E) (M : Type uM) [Monoid M] :
    S.toIsoClass.IsOfType M ↔ S.IsOfType M :=
  Iff.rfl

/-- `PaperLib.HopfGaloisIsoClass.IsOfType` is invariant under monoid isomorphisms `M₁ ≃* M₂`. -/
theorem isOfType_congr_monoid (c : HopfGaloisIsoClass.{w} F E)
    {M₁ : Type uM₁} {M₂ : Type uM₂} [Monoid M₁] [Monoid M₂] (eM : M₁ ≃* M₂) :
    c.IsOfType M₁ ↔ c.IsOfType M₂ :=
  Quotient.inductionOn c fun S ↦ S.isOfType_congr_monoid eM

end TypeAPI

/-- Subtype of isomorphism classes of Hopf–Galois structures on `E / F` having type `M`. -/
abbrev OfType.{w, u, v, uM} (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]
    (M : Type uM) [Monoid M] : Type (max u v (w + 1)) :=
  { c : HopfGaloisIsoClass.{w} F E // c.IsOfType M }

section SmallEquivEnd

private noncomputable def smallEquivEndFwd.{w', u, v} (F : Type u) (E : Type v)
    [Field F] [Field E] [Algebra F E] :
    HopfGaloisIsoClass.{max v w'} F E → HopfGaloisIsoClass.{v} F E :=
  Quotient.lift (fun S : HopfGaloisStructure.{max v w'} F E ↦ S.endRange.toIsoClass)
    (fun _ _ ⟨e⟩ ↦ HopfGaloisStructure.toIsoClass_eq_iff.mpr
      ⟨(PaperLib.HopfGaloisStructure.endRangeEquiv _).symm.trans
        (e.trans (PaperLib.HopfGaloisStructure.endRangeEquiv _))⟩)

private noncomputable def smallEquivEndInv.{w', u, v} (F : Type u) (E : Type v)
    [Field F] [Field E] [Algebra F E] :
    HopfGaloisIsoClass.{v} F E → HopfGaloisIsoClass.{max v w'} F E :=
  Quotient.lift (fun T : HopfGaloisStructure.{v} F E ↦ (T.ulift.{w'}).toIsoClass)
    (fun T₁ T₂ ⟨e⟩ ↦ HopfGaloisStructure.toIsoClass_eq_iff.mpr
      ⟨(T₁.uliftEquiv.{w'}).symm.trans (e.trans (T₂.uliftEquiv.{w'}))⟩)

/-- Canonical universe-reduction equivalence on typed isomorphism classes
`PaperLib.HopfGaloisIsoClass.OfType.{max v w'} F E M ≃ PaperLib.HopfGaloisIsoClass.OfType.{v} F E M`
into the endomorphism carrier universe `v`. -/
noncomputable def OfType.smallEquivEnd.{w', u, v, uM} (F : Type u) (E : Type v)
    [Field F] [Field E] [Algebra F E] (M : Type uM) [Monoid M] :
    OfType.{max v w'} F E M ≃ OfType.{v} F E M where
  toFun c := ⟨smallEquivEndFwd.{w'} F E c.1, by
    obtain ⟨c₁, hc₁⟩ := c
    induction c₁ using Quotient.ind with
    | _ S =>
      change S.toIsoClass.IsOfType M at hc₁
      change S.endRange.toIsoClass.IsOfType M
      rw [isOfType_toIsoClass] at hc₁ ⊢
      exact (S.isOfType_endRange_iff M).mpr hc₁⟩
  invFun d := ⟨smallEquivEndInv.{w'} F E d.1, by
    obtain ⟨d₁, hd₁⟩ := d
    induction d₁ using Quotient.ind with
    | _ T =>
      change T.toIsoClass.IsOfType M at hd₁
      change (T.ulift.{w'}).toIsoClass.IsOfType M
      rw [isOfType_toIsoClass] at hd₁ ⊢
      exact (T.isOfType_ulift_iff M).mpr hd₁⟩
  left_inv c := Subtype.ext <| by
    obtain ⟨c₁, _⟩ := c
    induction c₁ using Quotient.ind with
    | _ S =>
      exact HopfGaloisStructure.toIsoClass_eq_iff.mpr
        ⟨(S.endRange.uliftEquiv.{w'}).symm.trans S.endRangeEquiv.symm⟩
  right_inv d := Subtype.ext <| by
    obtain ⟨d₁, _⟩ := d
    induction d₁ using Quotient.ind with
    | _ T =>
      exact HopfGaloisStructure.toIsoClass_eq_iff.mpr
        ⟨(T.ulift.{w'}).endRangeEquiv.symm.trans (T.uliftEquiv.{w'}).symm⟩

end SmallEquivEnd

end HopfGaloisIsoClass

/-! ### 2. Normalized regular subgroups & Greither–Pareigis subgroup bridge -/

namespace NormalizedRegularSubgroup

section Congr

variable {Γ₁ Γ₂ Γ₃ M : Type*} [Group Γ₁] [Group Γ₂] [Group Γ₃] [Group M]

private lemma permCongrHom_symm_cancel {α β : Type*} (e₁ : α ≃ β) (e₂ : β ≃ α)
    (h12 : ∀ x, e₂ (e₁ x) = x) (τ : Equiv.Perm α) :
    Equiv.permCongrHom e₂ (Equiv.permCongrHom e₁ τ) = τ := by
  ext x
  have h12' : e₁.symm (e₂.symm x) = x := e₁.injective <| by
    rw [e₁.apply_symm_apply]
    exact e₂.injective (by rw [e₂.apply_symm_apply, h12])
  change e₂ (e₁ (τ (e₁.symm (e₂.symm x)))) = τ x
  rw [h12', h12]

private def mapOfMulEquiv (e : Γ₁ ≃* Γ₂) (N : NormalizedRegularSubgroup Γ₁) :
    NormalizedRegularSubgroup Γ₂ where
  subgroup := N.subgroup.map (Equiv.permCongrHom e.toEquiv).toMonoidHom
  existsUnique_apply_one y := by
    obtain ⟨η, hη, huniq⟩ := N.existsUnique_apply_one (e.symm y)
    refine ⟨⟨Equiv.permCongrHom e.toEquiv η, ⟨η, η.2, rfl⟩⟩, ?_, ?_⟩
    · change e ((η : Equiv.Perm Γ₁) (e.symm 1)) = y
      rw [map_one, hη, e.apply_symm_apply]
    · rintro ⟨_, ⟨τ, hτ, rfl⟩⟩ hτy
      exact Subtype.ext <| congrArg (fun u : N.subgroup ↦ Equiv.permCongrHom e.toEquiv u.1) <|
        huniq ⟨τ, hτ⟩ <| by
          change e (τ (e.symm 1)) = y at hτy
          rw [map_one] at hτy
          exact (e.symm_apply_eq.mpr hτy.symm).symm
  mulLeft_conj_mem g := by
    rintro _ ⟨η, hη, rfl⟩
    refine ⟨Equiv.mulLeft (e.symm g) * η * (Equiv.mulLeft (e.symm g))⁻¹,
      N.mulLeft_conj_mem (e.symm g) hη, ?_⟩
    ext x
    change e (e.symm g * η ((e.symm g)⁻¹ * e.symm x)) = g * e (η (e.symm (g⁻¹ * x)))
    rw [map_mul, e.apply_symm_apply, ← map_inv, ← map_mul]

private lemma mem_mapOfMulEquiv_iff (e : Γ₁ ≃* Γ₂) (N : NormalizedRegularSubgroup Γ₁)
    (τ : Equiv.Perm Γ₂) :
    τ ∈ mapOfMulEquiv e N ↔ Equiv.permCongrHom e.symm.toEquiv τ ∈ N := by
  change τ ∈ N.subgroup.map (Equiv.permCongrHom e.toEquiv).toMonoidHom ↔ _
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    _root_.NormalizedRegularSubgroup.mem_subgroup]
  exact ⟨fun ⟨_, _, he⟩ ↦ he ▸ by
      rwa [permCongrHom_symm_cancel e.toEquiv e.symm.toEquiv e.symm_apply_apply],
    fun h ↦ ⟨Equiv.permCongrHom e.symm.toEquiv τ, h,
      permCongrHom_symm_cancel e.symm.toEquiv e.toEquiv e.apply_symm_apply τ⟩⟩

/-- Transport of `NormalizedRegularSubgroup` along `e : Γ₁ ≃* Γ₂` by permutation conjugation. -/
def congr (e : Γ₁ ≃* Γ₂) : NormalizedRegularSubgroup Γ₁ ≃ NormalizedRegularSubgroup Γ₂ where
  toFun := mapOfMulEquiv e
  invFun := mapOfMulEquiv e.symm
  left_inv _ := _root_.NormalizedRegularSubgroup.ext fun _ ↦ by
    simp only [mem_mapOfMulEquiv_iff]
    exact permCongrHom_symm_cancel _ _ e.symm_apply_apply _ ▸ Iff.rfl
  right_inv _ := _root_.NormalizedRegularSubgroup.ext fun _ ↦ by
    simp only [mem_mapOfMulEquiv_iff]
    exact permCongrHom_symm_cancel _ _ e.apply_symm_apply _ ▸ Iff.rfl

@[simp, grind =] theorem mem_congr_iff (e : Γ₁ ≃* Γ₂) (N : NormalizedRegularSubgroup Γ₁)
    (τ : Equiv.Perm Γ₂) : τ ∈ congr e N ↔ Equiv.permCongrHom e.symm.toEquiv τ ∈ N :=
  mem_mapOfMulEquiv_iff e N τ

@[simp] theorem congr_symm (e : Γ₁ ≃* Γ₂) : (congr e).symm = congr e.symm := by
  ext _ _; rfl

@[simp, grind =] theorem congr_refl (Γ : Type*) [Group Γ] :
    congr (MulEquiv.refl Γ) = Equiv.refl (NormalizedRegularSubgroup Γ) := by
  ext _ _; rw [Equiv.refl_apply, mem_congr_iff]; rfl

/-- Functoriality of `PaperLib.NormalizedRegularSubgroup.congr` under composition of group
isomorphisms. -/
theorem congr_trans (e₁₂ : Γ₁ ≃* Γ₂) (e₂₃ : Γ₂ ≃* Γ₃) :
    congr (e₁₂.trans e₂₃) = (congr e₁₂).trans (congr e₂₃) := by
  ext N τ; simp only [Equiv.trans_apply, mem_congr_iff]
  rw [show Equiv.permCongrHom (e₁₂.trans e₂₃).symm.toEquiv τ =
      Equiv.permCongrHom e₁₂.symm.toEquiv (Equiv.permCongrHom e₂₃.symm.toEquiv τ) by
    ext _; simp [Equiv.permCongrHom]]

/-- Group isomorphism `N.subgroup ≃* (congr e N).subgroup` induced by `Equiv.permCongrHom`. -/
noncomputable def subgroupMulEquivCongr (e : Γ₁ ≃* Γ₂) (N : NormalizedRegularSubgroup Γ₁) :
    N.subgroup ≃* (congr e N).subgroup where
  toFun η := ⟨Equiv.permCongrHom e.toEquiv η.1, (mem_congr_iff e N _).mpr <| by
    rw [permCongrHom_symm_cancel e.toEquiv e.symm.toEquiv e.symm_apply_apply]; exact η.2⟩
  invFun τ := ⟨Equiv.permCongrHom e.symm.toEquiv τ.1, (mem_congr_iff e N τ.1).mp τ.2⟩
  left_inv η := Subtype.ext (permCongrHom_symm_cancel _ _ e.symm_apply_apply η.1)
  right_inv τ := Subtype.ext (permCongrHom_symm_cancel _ _ e.apply_symm_apply τ.1)
  map_mul' η₁ η₂ := Subtype.ext (map_mul (Equiv.permCongrHom e.toEquiv) η₁.1 η₂.1)

/-- Transporting `N` along `e : Γ₁ ≃* Γ₂` preserves the group isomorphism type of `N.subgroup`. -/
theorem nonempty_subgroup_mulEquiv_congr_iff (e : Γ₁ ≃* Γ₂) (N : NormalizedRegularSubgroup Γ₁) :
    Nonempty ((congr e N).subgroup ≃* M) ↔ Nonempty (N.subgroup ≃* M) :=
  ⟨fun ⟨f⟩ ↦ ⟨(subgroupMulEquivCongr e N).trans f⟩,
    fun ⟨f⟩ ↦ ⟨(subgroupMulEquivCongr e N).symm.trans f⟩⟩

/-- Transport bijection on type-filtered normalized regular subgroups along `e : Γ₁ ≃* Γ₂`. -/
def subtypeCongr (e : Γ₁ ≃* Γ₂) :
    { N : NormalizedRegularSubgroup Γ₁ // Nonempty (N.subgroup ≃* M) } ≃
      { N : NormalizedRegularSubgroup Γ₂ // Nonempty (N.subgroup ≃* M) } :=
  Equiv.subtypeEquiv (congr e) fun N ↦ (nonempty_subgroup_mulEquiv_congr_iff e N).symm

end Congr

end NormalizedRegularSubgroup

namespace Equiv.Perm

/-- `PaperLib.Equiv.Perm.IsGreitherPareigisSubgroup N` is equivalent to pointed regularity at `1`
together with left-translation normalization, matching `NormalizedRegularSubgroup`. -/
theorem isGreitherPareigisSubgroup_iff_normalized {Γ : Type*} [Group Γ]
    (N : Subgroup (Equiv.Perm Γ)) :
    IsGreitherPareigisSubgroup N ↔
      (∀ y : Γ, ∃! η : N, (η : Equiv.Perm Γ) 1 = y) ∧
        ∀ (g : Γ) {η : Equiv.Perm Γ}, η ∈ N → Equiv.mulLeft g * η * (Equiv.mulLeft g)⁻¹ ∈ N := by
  rw [isGreitherPareigisSubgroup_iff,
    _root_.NormalizedRegularSubgroup.forall_existsUnique_apply_one_iff]

/-- Canonical equivalence between Greither–Pareigis subgroups
`{N // PaperLib.Equiv.Perm.IsGreitherPareigisSubgroup N}` and `NormalizedRegularSubgroup Γ`. -/
def IsGreitherPareigisSubgroup.equivNormalizedRegularSubgroup (Γ : Type*) [Group Γ] :
    { N : Subgroup (Equiv.Perm Γ) // IsGreitherPareigisSubgroup N } ≃
      NormalizedRegularSubgroup Γ where
  toFun N :=
    ⟨N.1, ((isGreitherPareigisSubgroup_iff_normalized N.1).mp N.2).1,
      ((isGreitherPareigisSubgroup_iff_normalized N.1).mp N.2).2⟩
  invFun N :=
    ⟨N.subgroup, (isGreitherPareigisSubgroup_iff_normalized N.subgroup).mpr
      ⟨N.existsUnique_apply_one, N.mulLeft_conj_mem⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := _root_.NormalizedRegularSubgroup.ext fun _ ↦ Iff.rfl

end Equiv.Perm

/-! ### 3. Greither–Pareigis enumeration bijection and Koch–Truman orbit-counting theorem -/

namespace HopfGaloisIsoClass.OfType

section Enumeration

universe w u v uM

variable (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [IsGalois F E] (M : Type uM) [Group M]

/-- Canonical Greither–Pareigis bijection identifying isomorphism classes of `M`-typed
Hopf–Galois structures on `E / F` (at carrier universe `v` or `max v w`) with Greither–Pareigis
subgroups of `Equiv.Perm (E ≃ₐ[F] E)` isomorphic to `M`. -/
noncomputable def equivGreitherPareigisSubgroup :
    OfType.{max v w} F E M ≃
      { N : Subgroup (Equiv.Perm (E ≃ₐ[F] E)) //
        Equiv.Perm.IsGreitherPareigisSubgroup N ∧ Nonempty (N ≃* M) } := by
  let toGPFun : HopfGaloisStructure.{v} F E →
      { N : Subgroup (Equiv.Perm (E ≃ₐ[F] E)) // Equiv.Perm.IsGreitherPareigisSubgroup N } :=
    fun S ↦ ⟨HopfAlgebra.greitherPareigisSubgroup F E S.HopfAlg,
      HopfAlgebra.isGreitherPareigisSubgroup_greitherPareigisSubgroup F E S.HopfAlg⟩
  let toGPSub : HopfGaloisIsoClass.{v} F E →
      { N : Subgroup (Equiv.Perm (E ≃ₐ[F] E)) // Equiv.Perm.IsGreitherPareigisSubgroup N } :=
    Quotient.lift toGPFun fun _ _ ⟨e⟩ ↦ Subtype.ext <|
      HopfAlgebra.greitherPareigisSubgroup_eq_of_fieldHopfGaloisEquiv e
  let toGP_isom : ∀ c : OfType.{v} F E M, Nonempty ((toGPSub c.1).1 ≃* M) := by
    rintro ⟨c, hc⟩
    induction c using Quotient.ind with
    | _ S =>
      change S.IsOfType M at hc
      let eGP := HopfAlgebra.fieldHopfGaloisEquivGreitherPareigis F E S.HopfAlg
      let N := HopfAlgebra.greitherPareigisSubgroup F E S.HopfAlg
      let SN : HopfGaloisStructure.{v} F E :=
        { HopfAlg := HopfAlgebra.GreitherPareigisHopfAlgebra F E N }
      have hM : SN.IsOfType M :=
        (HopfGaloisStructure.isOfType_iff_of_equiv eGP M).mp hc
      have hGP : SN.IsOfType N :=
        ⟨HopfAlgebra.GreitherPareigisHopfAlgebra.baseChangeBialgEquiv F E N⟩
      obtain ⟨ψ₁⟩ := hGP
      obtain ⟨ψ₂⟩ := hM
      let ψ : MonoidAlgebra E N ≃ₐc[E] MonoidAlgebra E M := ψ₁.symm.trans ψ₂
      refine ⟨(MonoidHom.toMulEquiv
        (MonoidAlgebra.mapDomainOfBialgHom ψ.toBialgHom)
        (MonoidAlgebra.mapDomainOfBialgHom ψ.symm.toBialgHom) ?_ ?_ : ↥N ≃* M)⟩
      · have hc' : ψ.symm.toBialgHom.comp ψ.toBialgHom =
            BialgHom.id E (MonoidAlgebra E N) := ψ.symm_comp
        rw [← MonoidAlgebra.mapDomainOfBialgHom_comp, hc',
          MonoidAlgebra.mapDomainOfBialgHom_id]
      · have hc' : ψ.toBialgHom.comp ψ.symm.toBialgHom =
            BialgHom.id E (MonoidAlgebra E M) := ψ.comp_symm
        rw [← MonoidAlgebra.mapDomainOfBialgHom_comp, hc',
          MonoidAlgebra.mapDomainOfBialgHom_id]
  refine (smallEquivEnd.{w} F E M).trans
    ⟨fun c ↦ ⟨(toGPSub c.1).1, (toGPSub c.1).2, toGP_isom c⟩,
     fun N ↦
      let _ : Equiv.Perm.IsGreitherPareigisSubgroup N.1 := N.2.1
      ⟨({ HopfAlg := HopfAlgebra.GreitherPareigisHopfAlgebra F E N.1 } :
        HopfGaloisStructure.{v} F E).toIsoClass, by
      rw [isOfType_toIsoClass, HopfGaloisStructure.isOfType_iff]
      obtain ⟨eM⟩ := N.2.2
      exact ⟨(HopfAlgebra.GreitherPareigisHopfAlgebra.baseChangeBialgEquiv F E N.1).trans
        (MonoidAlgebra.domCongrBialgEquiv E E eM)⟩⟩, ?_, ?_⟩
  · intro c
    obtain ⟨c₁, hc₁⟩ := c
    induction c₁ using Quotient.ind with
    | _ S =>
      apply Subtype.ext
      let S' : HopfGaloisStructure.{v} F E :=
        { HopfAlg := HopfAlgebra.GreitherPareigisHopfAlgebra F E
            (HopfAlgebra.greitherPareigisSubgroup F E S.HopfAlg) }
      change S'.toIsoClass = S.toIsoClass
      rw [HopfGaloisStructure.toIsoClass_eq_iff]
      exact ⟨(HopfAlgebra.fieldHopfGaloisEquivGreitherPareigis F E S.HopfAlg).symm⟩
  · intro N
    have _ : Equiv.Perm.IsGreitherPareigisSubgroup N.1 := N.2.1
    apply Subtype.ext
    exact HopfAlgebra.greitherPareigisSubgroup_greitherPareigisHopfAlgebra F E N.1

/-- Canonical bijection identifying isomorphism classes of `M`-typed Hopf–Galois structures on
`E / F` with normalized regular subgroups of `Equiv.Perm (E ≃ₐ[F] E)` isomorphic to `M`. -/
noncomputable def equivNormalizedRegularSubgroup :
    OfType.{max v w} F E M ≃
      { N : NormalizedRegularSubgroup (E ≃ₐ[F] E) // Nonempty (N.subgroup ≃* M) } :=
  (equivGreitherPareigisSubgroup.{w} F E M).trans
    { toFun := fun ⟨N, hGP, hM⟩ ↦
        ⟨Equiv.Perm.IsGreitherPareigisSubgroup.equivNormalizedRegularSubgroup (E ≃ₐ[F] E)
          ⟨N, hGP⟩, hM⟩
      invFun := fun ⟨N, hM⟩ ↦
        ⟨N.subgroup,
          ((Equiv.Perm.IsGreitherPareigisSubgroup.equivNormalizedRegularSubgroup
            (E ≃ₐ[F] E)).symm N).2, hM⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (_root_.NormalizedRegularSubgroup.ext fun _ ↦ Iff.rfl) }

/-- Canonical bijection identifying isomorphism classes of `M`-typed Hopf–Galois structures on
`E / F` with normalized regular subgroups of `Equiv.Perm Γ` isomorphic to `M`, along a Galois
group isomorphism `eGal : (E ≃ₐ[F] E) ≃* Γ`. -/
noncomputable def equivNormalizedRegularSubgroupOfGal
    {Γ : Type*} [Group Γ] (eGal : (E ≃ₐ[F] E) ≃* Γ) :
    OfType.{max v w} F E M ≃
      { N : NormalizedRegularSubgroup Γ // Nonempty (N.subgroup ≃* M) } :=
  (equivNormalizedRegularSubgroup.{w} F E M).trans (NormalizedRegularSubgroup.subtypeCongr eGal)

universe uΓ in
/-- **Koch–Truman / Nejabati-Zenouz Hopf–Galois Enumeration Formula**: on any finite Galois
extension `E / F` with Galois group identified via `eGal : (E ≃ₐ[F] E) ≃* Γ`, for any group `M`
and any finite family `R : ι → Type` of pairwise non-isomorphic skew left braces representing all
skew left braces (in the universe of `Γ`) with multiplicative group `Γ` and additive group `M`,
the number of isomorphism classes of Hopf–Galois structures of type `M` on `E / F` equals
`∑ i : ι, Nat.card (MulAut (R i)) / Nat.card (SkewLeftBraceEquiv (R i) (R i))`. -/
theorem card_eq_sum_skewLeftBrace {Γ : Type uΓ} [Group Γ] (eGal : (E ≃ₐ[F] E) ≃* Γ)
    {ι : Type*} [Fintype ι] (R : ι → Type) [∀ i, SkewLeftBrace (R i)]
    (hmul : ∀ i : ι, Nonempty (R i ≃* Γ))
    (hadd : ∀ i : ι, Nonempty (Multiplicative (R i) ≃* M))
    (hpair : Pairwise fun i j ↦ IsEmpty (SkewLeftBraceEquiv (R i) (R j)))
    (hcomp : ∀ (A : Type uΓ) [SkewLeftBrace A],
      Nonempty (A ≃* Γ) → Nonempty (Multiplicative A ≃* M) →
        ∃ i : ι, Nonempty (SkewLeftBraceEquiv A (R i))) :
    Nat.card (OfType.{max v w} F E M) =
      ∑ i : ι, Nat.card (MulAut (R i)) / Nat.card (SkewLeftBraceEquiv (R i) (R i)) := by
  have hfin : Finite Γ := Finite.of_equiv (E ≃ₐ[F] E) eGal.toEquiv
  rw [Nat.card_congr (equivNormalizedRegularSubgroupOfGal.{w} F E M eGal)]
  exact _root_.NormalizedRegularSubgroup.card_subtype_mulEquiv M R hmul hadd hpair hcomp

end Enumeration

end HopfGaloisIsoClass.OfType

/-! ### 4. Classical Galois structure and generic non-vacuity -/

namespace HopfGaloisStructure

section ClassicalGalois

universe u v uM

variable (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [IsGalois F E]

/-- The **classical Galois Hopf–Galois structure** on a finite Galois extension `E / F`, backed by
`PaperLib.HopfAlgebra.ClassicalHopfAlgebra F E`. -/
noncomputable def classical : HopfGaloisStructure.{max u v} F E where
  HopfAlg := HopfAlgebra.ClassicalHopfAlgebra F E

/-- Canonical `E`-bialgebra equivalence
`(E ⊗[F] (classical F E).HopfAlg) ≃ₐc[E] MonoidAlgebra E (E ≃ₐ[F] E)`. -/
noncomputable def classicalBaseChangeBialgEquiv :
    (E ⊗[F] (classical F E).HopfAlg) ≃ₐc[E] MonoidAlgebra E (E ≃ₐ[F] E) :=
  (BialgEquiv.ofBialgHom
    (Bialgebra.TensorProduct.map (BialgHom.id E E)
      (HopfAlgebra.ClassicalHopfAlgebra.toMonoidAlgebraBialgEquiv F E).toBialgHom)
    (Bialgebra.TensorProduct.map (BialgHom.id E E)
      (HopfAlgebra.ClassicalHopfAlgebra.toMonoidAlgebraBialgEquiv F E).symm.toBialgHom)
    (BialgHom.coe_toAlgHom_injective <| by
      apply Algebra.TensorProduct.ext
      · ext
      · apply AlgHom.ext
        intro y
        change (1 : E) ⊗ₜ[F]
          (HopfAlgebra.ClassicalHopfAlgebra.toMonoidAlgebraBialgEquiv F E)
            ((HopfAlgebra.ClassicalHopfAlgebra.toMonoidAlgebraBialgEquiv F E).symm y) =
          1 ⊗ₜ[F] y
        rw [BialgEquiv.apply_symm_apply])
    (BialgHom.coe_toAlgHom_injective <| by
      apply Algebra.TensorProduct.ext
      · ext
      · apply AlgHom.ext
        intro x
        change (1 : E) ⊗ₜ[F]
          (HopfAlgebra.ClassicalHopfAlgebra.toMonoidAlgebraBialgEquiv F E).symm
            ((HopfAlgebra.ClassicalHopfAlgebra.toMonoidAlgebraBialgEquiv F E) x) =
          1 ⊗ₜ[F] x
        rw [BialgEquiv.symm_apply_apply])).trans
    (HopfGalois.monoidAlgebraBaseChangeBialgEquiv F E (E ≃ₐ[F] E))

/-- The classical Galois Hopf–Galois structure `PaperLib.HopfGaloisStructure.classical F E` has
type `E ≃ₐ[F] E`. -/
@[simp]
theorem isOfType_classical : (classical F E).IsOfType (E ≃ₐ[F] E) :=
  ⟨classicalBaseChangeBialgEquiv F E⟩

end ClassicalGalois

end HopfGaloisStructure

namespace HopfGalois

section GenericNonempty

universe u w

variable (K : Type u) (G : Type w) [Field K] [Group G] [Finite G]

/-- For every field `K` and finite group `G`, the classical Galois structure on
`PaperLib.HopfGalois.GenericExt K G / PaperLib.HopfGalois.GenericBase K G` is a Hopf–Galois
structure of type `G`. -/
theorem isOfType_classical_generic :
    (HopfGaloisStructure.classical (GenericBase K G) (GenericExt K G)).IsOfType G :=
  ((HopfGaloisStructure.classical (GenericBase K G) (GenericExt K G)).isOfType_congr_monoid
    (genericGalMulEquiv K G).symm).mp
    (HopfGaloisStructure.isOfType_classical (GenericBase K G) (GenericExt K G))

/-- Non-vacuity witness: for every field `K` and finite group `G`, the type of isomorphism classes
of Hopf–Galois structures of type `G` on
`PaperLib.HopfGalois.GenericExt K G / PaperLib.HopfGalois.GenericBase K G` is inhabited. -/
instance instNonemptyOfTypeGeneric :
    Nonempty (HopfGaloisIsoClass.OfType.{max u w} (GenericBase K G) (GenericExt K G) G) :=
  ⟨⟨(HopfGaloisStructure.classical (GenericBase K G) (GenericExt K G)).toIsoClass,
    isOfType_classical_generic K G⟩⟩

end GenericNonempty

end HopfGalois

end PaperLib
