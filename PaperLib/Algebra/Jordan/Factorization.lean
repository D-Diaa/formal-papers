/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Jordan.MatchedPair
public import Mathlib.LinearAlgebra.Projection

import Mathlib.Tactic.Abel

/-!
# Jordan Algebra Factorizations, Canonical Matched Pairs, and Bicrossed Morphisms

Over an arbitrary commutative ring `R`, this module formalizes factorizations of commutative
Jordan algebras into complementary subalgebras, induced canonical matched pairs, and the
classification of morphisms between bicrossed products under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `CommJordan.canonicalRightAction`, `CommJordan.canonicalLeftAction`,
  `CommJordan.canonicalBicrossedEquiv`: canonical matched-pair actions and algebra equivalence
  `S ⋈ T ≃ₙₐ[R] E` induced by complementary non-unital subalgebras `S` and `T` of `E`.
- `NonUnitalAlgHom.rangeEquivOfInjective`, `CommJordan.inducedRightAction`,
  `CommJordan.inducedLeftAction`, `CommJordan.inducedBicrossedEquiv`: matched-pair actions and
  algebra equivalence transported along injective embeddings with complementary ranges.
- `CommJordan.FactorizesThrough`: predicate asserting that `E` decomposes as a direct sum of
  complementary non-unital subalgebras isomorphic to `A` and `V`.
- `CommJordan.IsBicrossedHomQuadruple`: compatibility conditions `(C1)`–`(C6)` for a quadruple of
  linear maps `(r, s, t, q)`.
- `CommJordan.Bicrossed.homOfQuadruple`, `CommJordan.Bicrossed.quadrupleOfHom`,
  `CommJordan.Bicrossed.homEquiv`: canonical bijection between bicrossed-product algebra
  homomorphisms and compatible quadruples of linear maps.

## Main results

- `CommJordan.isMatchedPair_canonical`,
  `CommJordan.existsUnique_isMatchedPair_of_isCompl_subalgebra`: existence and uniqueness of the
  canonical matched pair associated to complementary subalgebras.
- `CommJordan.isMatchedPair_induced`, `CommJordan.existsUnique_isMatchedPair_of_isCompl_range`:
  existence and uniqueness of the induced matched pair for injective embeddings with complementary
  ranges.
- `CommJordan.factorizesThrough_bicrossed`,
  `CommJordan.factorizesThrough_iff_exists_bicrossedEquiv`: factorization theorem characterizing
  decompositions of a commutative Jordan algebra through bicrossed products.
- `CommJordan.Bicrossed.isBicrossedHomQuadruple_quadrupleOfHom`,
  `CommJordan.Bicrossed.nonempty_algEquiv_iff_exists_quadruple`: morphism and isomorphism
  classification for bicrossed products of Jordan algebras.
- `CommJordan.exists_nontrivial_bicrossedHom_rat`,
  `CommJordan.exists_quadruple_not_isBicrossedHom_rat`: examples and counterexamples over `ℚ`.

## References

- N. Jacobson, *Structure and Representations of Jordan Algebras*, Amer. Math. Soc. Colloq. Publ.
  **39**, American Mathematical Society, 1968, `doi:10.1090/coll/039`.
- K. McCrimmon, *A Taste of Jordan Algebras*, Universitext, Springer, 2004,
  `doi:10.1007/b97489`.
- M. Takeuchi, *Matched pairs of groups and bismash products of Hopf algebras*, Comm. Algebra
  **9** (1981), 841–882, `doi:10.1080/00927878108822621`.
- S. Majid, *Matched pairs of Lie groups associated to solutions of the Yang–Baxter equations*,
  Pacific J. Math. **141** (1990), 311–332, `doi:10.2140/pjm.1990.141.311`.
- A. L. Agore and G. Militaru, *Extending structures for Lie algebras*, Monatsh. Math. **174**
  (2013), 169–193, `doi:10.1007/s00605-013-0537-7`.

## Tags

Jordan algebra, factorization, matched pair, bicrossed product, algebra morphism
-/

public section

open scoped NonUnitalAlgEquiv

namespace CommJordan

open PaperLib.CommJordan
open scoped PaperLib.CommJordan

private lemma isCommJordan_of_injective {R A E : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing A] [Module R A]
    [NonUnitalNonAssocCommRing E] [Module R E] [IsCommJordan E]
    (f : A →ₙₐ[R] E) (hf : Function.Injective f) : IsCommJordan A :=
  ⟨fun a b ↦ hf <| by
    simpa only [map_mul] using IsCommJordan.lmul_comm_rmul_rmul (f a) (f b)⟩

private lemma eq_of_add_eq_of_disjoint {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    {p q : Submodule R E} (hdisj : Disjoint p q)
    {x₁ x₂ y₁ y₂ : E} (hx₁ : x₁ ∈ p) (hx₂ : x₂ ∈ p) (hy₁ : y₁ ∈ q) (hy₂ : y₂ ∈ q)
    (h : x₁ + y₁ = x₂ + y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hdiff : x₁ - x₂ = y₂ - y₁ := eq_sub_of_add_eq <| by
    calc x₁ - x₂ + y₁ = (x₁ + y₁) - x₂ := by abel
      _ = (x₂ + y₂) - x₂ := by rw [h]
      _ = y₂ := by abel
  have hzero : x₁ - x₂ = 0 :=
    Submodule.disjoint_def.mp hdisj _ (p.sub_mem hx₁ hx₂) (hdiff ▸ q.sub_mem hy₂ hy₁)
  exact ⟨sub_eq_zero.mp hzero, (sub_eq_zero.mp (hdiff.symm.trans hzero)).symm⟩

/-! ### 1. Canonical Matched Pair from Complementary Subalgebras -/

section ComplementarySubalgebras

variable {R E : Type*} [CommRing R] [NonUnitalNonAssocCommRing E] [Module R E]
  [IsScalarTower R E E] [SMulCommClass R E E]

/-- Canonical right action `T →ₗ[R] S →ₗ[R] T` induced by complementary non-unital subalgebras
`S` and `T` of `E`, projecting `(x : E) * (a : E)` onto `T` along `S`. -/
@[expose] noncomputable def canonicalRightAction (S T : NonUnitalSubalgebra R E)
    (hST : IsCompl S.toSubmodule T.toSubmodule) :
    T →ₗ[R] S →ₗ[R] T where
  toFun x :=
    { toFun := fun a ↦ T.toSubmodule.projectionOnto S.toSubmodule hST.symm ((x : E) * a)
      map_add' := fun a₁ a₂ ↦ by simp [mul_add]
      map_smul' := fun r a ↦ by simp [mul_smul_comm] }
  map_add' x₁ x₂ := LinearMap.ext fun a ↦ by simp [add_mul]
  map_smul' r x := LinearMap.ext fun a ↦ by simp [smul_mul_assoc]

/-- Canonical left action `T →ₗ[R] S →ₗ[R] S` induced by complementary non-unital subalgebras
`S` and `T` of `E`, projecting `(x : E) * (a : E)` onto `S` along `T`. -/
@[expose] noncomputable def canonicalLeftAction (S T : NonUnitalSubalgebra R E)
    (hST : IsCompl S.toSubmodule T.toSubmodule) :
    T →ₗ[R] S →ₗ[R] S where
  toFun x :=
    { toFun := fun a ↦ S.toSubmodule.projectionOnto T.toSubmodule hST ((x : E) * a)
      map_add' := fun a₁ a₂ ↦ by simp [mul_add]
      map_smul' := fun r a ↦ by simp [mul_smul_comm] }
  map_add' x₁ x₂ := LinearMap.ext fun a ↦ by simp [add_mul]
  map_smul' r x := LinearMap.ext fun a ↦ by simp [smul_mul_assoc]

@[simp, grind =]
theorem coe_canonicalLeftAction_apply (S T : NonUnitalSubalgebra R E)
    (hST : IsCompl S.toSubmodule T.toSubmodule) (x : T) (a : S) :
    (canonicalLeftAction S T hST x a : E) =
      S.toSubmodule.projection T.toSubmodule hST ((x : E) * a) :=
  rfl

@[simp, grind =]
theorem coe_canonicalRightAction_apply (S T : NonUnitalSubalgebra R E)
    (hST : IsCompl S.toSubmodule T.toSubmodule) (x : T) (a : S) :
    (canonicalRightAction S T hST x a : E) =
      T.toSubmodule.projection S.toSubmodule hST.symm ((x : E) * a) :=
  rfl

/-- Decomposition `(x ▷ a) + (x ◁ a) = x * a` for the canonical actions of complementary
subalgebras `S` and `T`. -/
theorem coe_canonicalLeftAction_add_canonicalRightAction (S T : NonUnitalSubalgebra R E)
    (hST : IsCompl S.toSubmodule T.toSubmodule) (x : T) (a : S) :
    (canonicalLeftAction S T hST x a : E) + (canonicalRightAction S T hST x a : E) =
      (x : E) * a :=
  Submodule.projection_add_projection_eq_self hST ((x : E) * a)

/-- Explicit subtraction formula `x ◁ a = x * a - (x ▷ a)` inside `E`. -/
theorem coe_canonicalRightAction_eq_sub (S T : NonUnitalSubalgebra R E)
    (hST : IsCompl S.toSubmodule T.toSubmodule) (x : T) (a : S) :
    (canonicalRightAction S T hST x a : E) =
      (x : E) * a - (canonicalLeftAction S T hST x a : E) :=
  eq_sub_of_add_eq' (coe_canonicalLeftAction_add_canonicalRightAction S T hST x a)

/-- Canonical non-unital `R`-algebra equivalence between `Bicrossed (canonicalRightAction S T hST)
(canonicalLeftAction S T hST)` and `E`, given by `(a, x) ↦ a + x`. -/
@[expose] noncomputable def canonicalBicrossedEquiv (S T : NonUnitalSubalgebra R E)
    (hST : IsCompl S.toSubmodule T.toSubmodule) :
    Bicrossed (canonicalRightAction S T hST) (canonicalLeftAction S T hST) ≃ₙₐ[R] E where
  toFun u := (u.fst : E) + (u.snd : E)
  invFun e :=
    ⟨S.toSubmodule.projectionOnto T.toSubmodule hST e,
     T.toSubmodule.projectionOnto S.toSubmodule hST.symm e⟩
  left_inv u := Bicrossed.ext
    (by
      dsimp only
      rw [map_add, Submodule.projectionOnto_apply_left hST u.fst,
        Submodule.projectionOnto_apply_right hST u.snd, add_zero])
    (by
      dsimp only
      rw [map_add, Submodule.projectionOnto_apply_right hST.symm u.fst,
        Submodule.projectionOnto_apply_left hST.symm u.snd, zero_add])
  right_inv e := Submodule.projection_add_projection_eq_self hST e
  map_add' u v := by
    simp only [Bicrossed.add_fst, Bicrossed.add_snd, NonUnitalSubalgebra.coe_add]
    abel
  map_smul' r u := by
    simp only [Bicrossed.smul_fst, Bicrossed.smul_snd, SetLike.val_smul, smul_add]
  map_mul' u v := by
    simp only [Bicrossed.mul_fst, Bicrossed.mul_snd, NonUnitalSubalgebra.coe_add,
      NonUnitalSubalgebra.coe_mul]
    have hl1 := coe_canonicalLeftAction_add_canonicalRightAction S T hST u.snd v.fst
    have hl2 := coe_canonicalLeftAction_add_canonicalRightAction S T hST v.snd u.fst
    rw [add_mul, mul_add, mul_add, mul_comm (u.fst : E) (v.snd : E), ← hl1, ← hl2]
    abel

@[simp, grind =]
theorem canonicalBicrossedEquiv_apply (S T : NonUnitalSubalgebra R E)
    (hST : IsCompl S.toSubmodule T.toSubmodule)
    (u : Bicrossed (canonicalRightAction S T hST) (canonicalLeftAction S T hST)) :
    canonicalBicrossedEquiv S T hST u = (u.fst : E) + (u.snd : E) :=
  rfl

/-- Evaluation of `canonicalBicrossedEquiv` on `Bicrossed.inl`. -/
@[grind =]
theorem canonicalBicrossedEquiv_inl (S T : NonUnitalSubalgebra R E)
    (hST : IsCompl S.toSubmodule T.toSubmodule) (a : S) :
    canonicalBicrossedEquiv S T hST
      (Bicrossed.inl (canonicalRightAction S T hST) (canonicalLeftAction S T hST) a) = a := by
  simp

/-- Evaluation of `canonicalBicrossedEquiv` on `Bicrossed.inr`. -/
@[grind =]
theorem canonicalBicrossedEquiv_inr (S T : NonUnitalSubalgebra R E)
    (hST : IsCompl S.toSubmodule T.toSubmodule) (x : T) :
    canonicalBicrossedEquiv S T hST
      (Bicrossed.inr (canonicalRightAction S T hST) (canonicalLeftAction S T hST) x) = x := by
  simp

/-- Complementary subalgebras `S` and `T` of a commutative Jordan algebra `E` yield a matched
pair `(canonicalRightAction S T hST, canonicalLeftAction S T hST)`. -/
theorem isMatchedPair_canonical [IsCommJordan E] (S T : NonUnitalSubalgebra R E)
    (hST : IsCompl S.toSubmodule T.toSubmodule) :
    IsMatchedPair (canonicalRightAction S T hST) (canonicalLeftAction S T hST) := by
  rw [isMatchedPair_iff_isCommJordan_bicrossed]
  let e := canonicalBicrossedEquiv S T hST
  exact isCommJordan_of_injective e.toNonUnitalAlgHom e.injective

/-- Uniqueness of the canonical matched pair on complementary subalgebras `S` and `T`: there is
a unique matched pair `(actR, actL)` satisfying `(x ▷ a) + (x ◁ a) = x * a` inside `E`. -/
theorem existsUnique_isMatchedPair_of_isCompl_subalgebra [IsCommJordan E]
    (S T : NonUnitalSubalgebra R E) (hST : IsCompl S.toSubmodule T.toSubmodule) :
    ∃! p : (T →ₗ[R] S →ₗ[R] T) × (T →ₗ[R] S →ₗ[R] S),
      IsMatchedPair p.1 p.2 ∧
      ∀ (a : S) (x : T), (p.2 x a : E) + (p.1 x a : E) = (x : E) * (a : E) := by
  refine ⟨⟨canonicalRightAction S T hST, canonicalLeftAction S T hST⟩,
    ⟨isMatchedPair_canonical S T hST,
      fun a x ↦ coe_canonicalLeftAction_add_canonicalRightAction S T hST x a⟩, ?_⟩
  rintro ⟨actR, actL⟩ ⟨_, hsum⟩
  have hcomp : ∀ x a,
      (actL x a : E) = (canonicalLeftAction S T hST x a : E) ∧
      (actR x a : E) = (canonicalRightAction S T hST x a : E) := fun x a ↦
    eq_of_add_eq_of_disjoint hST.disjoint (actL x a).2 (canonicalLeftAction S T hST x a).2
      (actR x a).2 (canonicalRightAction S T hST x a).2
      ((hsum a x).trans (coe_canonicalLeftAction_add_canonicalRightAction S T hST x a).symm)
  ext x a
  · exact (hcomp x a).2
  · exact (hcomp x a).1

end ComplementarySubalgebras

/-! ### 2. Induced Matched Pair from Injective Embeddings with Complementary Ranges -/

section ComplementaryRanges

variable {R A V E : Type*} [CommRing R]
  [NonUnitalNonAssocCommRing A] [Module R A]
  [NonUnitalNonAssocCommRing V] [Module R V]
  [NonUnitalNonAssocCommRing E] [Module R E]

/-- Non-unital `R`-algebra isomorphism `A ≃ₙₐ[R] i.range` induced by an injective non-unital
algebra homomorphism `i : A →ₙₐ[R] E`. -/
@[expose] noncomputable def _root_.NonUnitalAlgHom.rangeEquivOfInjective {i : A →ₙₐ[R] E}
    (hi : Function.Injective i) : A ≃ₙₐ[R] i.range :=
  let f := NonUnitalAlgHom.rangeRestrict i
  let inv : i.range → A := fun y ↦ Classical.choose y.2
  { toFun := f
    invFun := inv
    left_inv := fun a ↦ hi (Classical.choose_spec (f a).2)
    right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2)
    map_add' := map_add f
    map_mul' := map_mul f
    map_smul' := map_smul f }

@[simp, grind =]
theorem _root_.NonUnitalAlgHom.coe_rangeEquivOfInjective_apply {i : A →ₙₐ[R] E}
    (hi : Function.Injective i) (a : A) :
    ((NonUnitalAlgHom.rangeEquivOfInjective hi a : i.range) : E) = i a :=
  rfl

@[simp, grind =]
theorem _root_.NonUnitalAlgHom.apply_rangeEquivOfInjective_symm {i : A →ₙₐ[R] E}
    (hi : Function.Injective i) (y : i.range) :
    i ((NonUnitalAlgHom.rangeEquivOfInjective hi).symm y) = y :=
  Classical.choose_spec y.2

variable [IsScalarTower R E E] [SMulCommClass R E E]

/-- Right action `V →ₗ[R] A →ₗ[R] V` induced by injective algebra homomorphisms `iA : A →ₙₐ[R] E`,
`iV : V →ₙₐ[R] E` whose linear ranges are complementary in `E`. -/
@[expose] noncomputable def inducedRightAction {iA : A →ₙₐ[R] E} {iV : V →ₙₐ[R] E}
    (hiA : Function.Injective iA) (hiV : Function.Injective iV)
    (hcompl : IsCompl (LinearMap.range (iA : A →ₗ[R] E)) (LinearMap.range (iV : V →ₗ[R] E))) :
    V →ₗ[R] A →ₗ[R] V where
  toFun x :=
    let eA := NonUnitalAlgHom.rangeEquivOfInjective hiA
    let eV := NonUnitalAlgHom.rangeEquivOfInjective hiV
    (NonAssocAlgebra.toLinearEquiv eV).symm.toLinearMap ∘ₗ
      canonicalRightAction iA.range iV.range hcompl (eV x) ∘ₗ
      (NonAssocAlgebra.toLinearEquiv eA).toLinearMap
  map_add' x₁ x₂ := LinearMap.ext fun a ↦ by simp [map_add]
  map_smul' r x := LinearMap.ext fun a ↦ by simp [map_smul]

/-- Left action `V →ₗ[R] A →ₗ[R] A` induced by injective algebra homomorphisms `iA : A →ₙₐ[R] E`,
`iV : V →ₙₐ[R] E` whose linear ranges are complementary in `E`. -/
@[expose] noncomputable def inducedLeftAction {iA : A →ₙₐ[R] E} {iV : V →ₙₐ[R] E}
    (hiA : Function.Injective iA) (hiV : Function.Injective iV)
    (hcompl : IsCompl (LinearMap.range (iA : A →ₗ[R] E)) (LinearMap.range (iV : V →ₗ[R] E))) :
    V →ₗ[R] A →ₗ[R] A where
  toFun x :=
    let eA := NonUnitalAlgHom.rangeEquivOfInjective hiA
    let eV := NonUnitalAlgHom.rangeEquivOfInjective hiV
    (NonAssocAlgebra.toLinearEquiv eA).symm.toLinearMap ∘ₗ
      canonicalLeftAction iA.range iV.range hcompl (eV x) ∘ₗ
      (NonAssocAlgebra.toLinearEquiv eA).toLinearMap
  map_add' x₁ x₂ := LinearMap.ext fun a ↦ by simp [map_add]
  map_smul' r x := LinearMap.ext fun a ↦ by simp [map_smul]

/-- Decomposition `iA (x ▷ a) + iV (x ◁ a) = iV x * iA a` for the induced actions. -/
theorem map_inducedLeftAction_add_map_inducedRightAction {iA : A →ₙₐ[R] E} {iV : V →ₙₐ[R] E}
    (hiA : Function.Injective iA) (hiV : Function.Injective iV)
    (hcompl : IsCompl (LinearMap.range (iA : A →ₗ[R] E)) (LinearMap.range (iV : V →ₗ[R] E)))
    (x : V) (a : A) :
    iA (inducedLeftAction hiA hiV hcompl x a) + iV (inducedRightAction hiA hiV hcompl x a) =
      iV x * iA a := by
  simp only [inducedLeftAction, inducedRightAction, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    NonAssocAlgebra.toLinearEquiv_apply, NonAssocAlgebra.toLinearEquiv_symm_apply,
    NonUnitalAlgHom.apply_rangeEquivOfInjective_symm]
  exact coe_canonicalLeftAction_add_canonicalRightAction iA.range iV.range hcompl
    (NonUnitalAlgHom.rangeEquivOfInjective hiV x)
    (NonUnitalAlgHom.rangeEquivOfInjective hiA a)

/-- Non-unital algebra isomorphism `Bicrossed (inducedRightAction ...) (inducedLeftAction ...)
≃ₙₐ[R] E` given by `(a, x) ↦ iA a + iV x`. -/
@[expose] noncomputable def inducedBicrossedEquiv {iA : A →ₙₐ[R] E} {iV : V →ₙₐ[R] E}
    (hiA : Function.Injective iA) (hiV : Function.Injective iV)
    (hcompl : IsCompl (LinearMap.range (iA : A →ₗ[R] E)) (LinearMap.range (iV : V →ₗ[R] E))) :
    Bicrossed (inducedRightAction hiA hiV hcompl) (inducedLeftAction hiA hiV hcompl) ≃ₙₐ[R] E :=
  let eA : A ≃ₙₐ[R] iA.range := NonUnitalAlgHom.rangeEquivOfInjective hiA
  let eV : V ≃ₙₐ[R] iV.range := NonUnitalAlgHom.rangeEquivOfInjective hiV
  let mid : Bicrossed (inducedRightAction hiA hiV hcompl) (inducedLeftAction hiA hiV hcompl)
      ≃ₙₐ[R] Bicrossed (canonicalRightAction iA.range iV.range hcompl)
        (canonicalLeftAction iA.range iV.range hcompl) :=
    { toFun := fun u ↦ ⟨eA u.fst, eV u.snd⟩
      invFun := fun v ↦ ⟨eA.symm v.fst, eV.symm v.snd⟩
      left_inv := fun u ↦ Bicrossed.ext (eA.symm_apply_apply _) (eV.symm_apply_apply _)
      right_inv := fun v ↦ Bicrossed.ext (eA.apply_symm_apply _) (eV.apply_symm_apply _)
      map_add' := fun u v ↦ Bicrossed.ext (map_add eA _ _) (map_add eV _ _)
      map_smul' := fun r u ↦ Bicrossed.ext (map_smul eA r _) (map_smul eV r _)
      map_mul' := fun u v ↦ Bicrossed.ext
        (by
          simp only [Bicrossed.mul_fst, map_add, map_mul]
          congr 1
          · congr 1
            · exact eA.apply_symm_apply _
          · exact eA.apply_symm_apply _)
        (by
          simp only [Bicrossed.mul_snd, map_add, map_mul]
          congr 1
          · congr 1
            · exact eV.apply_symm_apply _
            · exact eV.apply_symm_apply _) }
  mid.trans (canonicalBicrossedEquiv iA.range iV.range hcompl)

@[simp, grind =]
theorem inducedBicrossedEquiv_apply {iA : A →ₙₐ[R] E} {iV : V →ₙₐ[R] E}
    (hiA : Function.Injective iA) (hiV : Function.Injective iV)
    (hcompl : IsCompl (LinearMap.range (iA : A →ₗ[R] E)) (LinearMap.range (iV : V →ₗ[R] E)))
    (u : Bicrossed (inducedRightAction hiA hiV hcompl) (inducedLeftAction hiA hiV hcompl)) :
    inducedBicrossedEquiv hiA hiV hcompl u = iA u.fst + iV u.snd :=
  rfl

/-- Matched pair property for `(inducedRightAction hiA hiV hcompl, inducedLeftAction hiA hiV
hcompl)` when `E` is a commutative Jordan algebra. -/
theorem isMatchedPair_induced [IsCommJordan E] {iA : A →ₙₐ[R] E} {iV : V →ₙₐ[R] E}
    (hiA : Function.Injective iA) (hiV : Function.Injective iV)
    (hcompl : IsCompl (LinearMap.range (iA : A →ₗ[R] E)) (LinearMap.range (iV : V →ₗ[R] E))) :
    IsMatchedPair (inducedRightAction hiA hiV hcompl) (inducedLeftAction hiA hiV hcompl) := by
  have _ : IsCommJordan A := isCommJordan_of_injective iA hiA
  have _ : IsCommJordan V := isCommJordan_of_injective iV hiV
  rw [isMatchedPair_iff_isCommJordan_bicrossed]
  let e := inducedBicrossedEquiv hiA hiV hcompl
  exact isCommJordan_of_injective e.toNonUnitalAlgHom e.injective

/-- Uniqueness of the matched pair `(actR, actL)` on `(A, V)` realizing a complementary range
factorization `(iA, iV)` into `E`. -/
theorem existsUnique_isMatchedPair_of_isCompl_range [IsCommJordan E]
    {iA : A →ₙₐ[R] E} {iV : V →ₙₐ[R] E}
    (hiA : Function.Injective iA) (hiV : Function.Injective iV)
    (hcompl : IsCompl (LinearMap.range (iA : A →ₗ[R] E)) (LinearMap.range (iV : V →ₗ[R] E))) :
    ∃! p : (V →ₗ[R] A →ₗ[R] V) × (V →ₗ[R] A →ₗ[R] A),
      IsMatchedPair p.1 p.2 ∧
      ∀ (a : A) (x : V), iA (p.2 x a) + iV (p.1 x a) = iV x * iA a := by
  refine ⟨⟨inducedRightAction hiA hiV hcompl, inducedLeftAction hiA hiV hcompl⟩,
    ⟨isMatchedPair_induced hiA hiV hcompl,
      fun a x ↦ map_inducedLeftAction_add_map_inducedRightAction hiA hiV hcompl x a⟩, ?_⟩
  rintro ⟨actR, actL⟩ ⟨_, hsum⟩
  have hcomp : ∀ x a,
      iA (actL x a) = iA (inducedLeftAction hiA hiV hcompl x a) ∧
      iV (actR x a) = iV (inducedRightAction hiA hiV hcompl x a) := fun x a ↦
    eq_of_add_eq_of_disjoint hcompl.disjoint ⟨actL x a, rfl⟩ ⟨_, rfl⟩ ⟨actR x a, rfl⟩ ⟨_, rfl⟩
      ((hsum a x).trans
        (map_inducedLeftAction_add_map_inducedRightAction hiA hiV hcompl x a).symm)
  ext x a
  · exact hiV (hcomp x a).2
  · exact hiA (hcomp x a).1

end ComplementaryRanges

/-! ### 3. The Factorization Theorem for Jordan Algebras -/

section FactorizationTheorem

variable (R A V E : Type*) [CommRing R]
  [NonUnitalNonAssocCommRing A] [Module R A]
  [NonUnitalNonAssocCommRing V] [Module R V]
  [NonUnitalNonAssocCommRing E] [Module R E]

/-- A Jordan algebra `E` *factorizes through* `A` and `V` if `E` contains complementary
non-unital `R`-subalgebras `S` and `T` isomorphic to `A` and `V` respectively. -/
@[expose] def FactorizesThrough : Prop :=
  ∃ (S T : NonUnitalSubalgebra R E),
    Nonempty (A ≃ₙₐ[R] S) ∧ Nonempty (V ≃ₙₐ[R] T) ∧ IsCompl S.toSubmodule T.toSubmodule

/-- Definitional unfolding of `CommJordan.FactorizesThrough`. -/
theorem factorizesThrough_def :
    FactorizesThrough R A V E =
      (∃ (S T : NonUnitalSubalgebra R E),
        Nonempty (A ≃ₙₐ[R] S) ∧ Nonempty (V ≃ₙₐ[R] T) ∧ IsCompl S.toSubmodule T.toSubmodule) :=
  rfl

/-- Characterization of `CommJordan.FactorizesThrough`. -/
theorem factorizesThrough_iff :
    FactorizesThrough R A V E ↔
      ∃ (S T : NonUnitalSubalgebra R E),
        Nonempty (A ≃ₙₐ[R] S) ∧ Nonempty (V ≃ₙₐ[R] T) ∧ IsCompl S.toSubmodule T.toSubmodule :=
  Iff.rfl

variable {R A V E}

private lemma range_subtype_comp_algEquiv {B : Type*} [NonUnitalNonAssocCommRing B] [Module R B]
    (S : NonUnitalSubalgebra R E) (e : B ≃ₙₐ[R] S) :
    LinearMap.range ((((NonUnitalSubalgebraClass.subtype S).comp e.toNonUnitalAlgHom) :
      B →ₙₐ[R] E) : B →ₗ[R] E) = S.toSubmodule := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.coe_ofClass, NonUnitalAlgHom.coe_comp,
    NonUnitalSubalgebraClass.coe_subtype, NonUnitalAlgEquiv.coe_toNonUnitalAlgHom,
    Function.comp_apply, NonUnitalSubalgebra.mem_toSubmodule]
  exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ (e b).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩

/-- Any bicrossed product `Bicrossed actR actL` factorizes through `A` and `V`. -/
theorem factorizesThrough_bicrossed (actR : V →ₗ[R] A →ₗ[R] V) (actL : V →ₗ[R] A →ₗ[R] A) :
    FactorizesThrough R A V (Bicrossed actR actL) := by
  let iA := Bicrossed.inl actR actL
  let iV := Bicrossed.inr actR actL
  refine ⟨iA.range, iV.range, ⟨NonUnitalAlgHom.rangeEquivOfInjective Bicrossed.inl_injective⟩,
    ⟨NonUnitalAlgHom.rangeEquivOfInjective Bicrossed.inr_injective⟩, ?_⟩
  exact Bicrossed.isCompl_range_inl_range_inr

/-- **Factorization theorem**: a commutative Jordan `R`-algebra `E` factorizes through `A` and `V`
if and only if there exists a matched pair `(actR, actL)` on `(A, V)` such that
`Bicrossed actR actL ≃ₙₐ[R] E`. -/
theorem factorizesThrough_iff_exists_bicrossedEquiv
    [IsScalarTower R E E] [SMulCommClass R E E] [IsCommJordan E] :
    FactorizesThrough R A V E ↔
      ∃ (actR : V →ₗ[R] A →ₗ[R] V) (actL : V →ₗ[R] A →ₗ[R] A),
        IsMatchedPair actR actL ∧ Nonempty (Bicrossed actR actL ≃ₙₐ[R] E) := by
  constructor
  · rintro ⟨S, T, ⟨eA⟩, ⟨eV⟩, hST⟩
    let iA : A →ₙₐ[R] E := (NonUnitalSubalgebraClass.subtype S).comp eA.toNonUnitalAlgHom
    let iV : V →ₙₐ[R] E := (NonUnitalSubalgebraClass.subtype T).comp eV.toNonUnitalAlgHom
    have hiA : Function.Injective iA := Subtype.coe_injective.comp eA.injective
    have hiV : Function.Injective iV := Subtype.coe_injective.comp eV.injective
    have hcompl : IsCompl (LinearMap.range (iA : A →ₗ[R] E)) (LinearMap.range (iV : V →ₗ[R] E)) :=
      range_subtype_comp_algEquiv S eA ▸ range_subtype_comp_algEquiv T eV ▸ hST
    exact ⟨inducedRightAction hiA hiV hcompl, inducedLeftAction hiA hiV hcompl,
      isMatchedPair_induced hiA hiV hcompl, ⟨inducedBicrossedEquiv hiA hiV hcompl⟩⟩
  · rintro ⟨actR, actL, _, ⟨e⟩⟩
    let iA : A →ₙₐ[R] E := e.toNonUnitalAlgHom.comp (Bicrossed.inl actR actL)
    let iV : V →ₙₐ[R] E := e.toNonUnitalAlgHom.comp (Bicrossed.inr actR actL)
    have hiA : Function.Injective iA := e.injective.comp Bicrossed.inl_injective
    have hiV : Function.Injective iV := e.injective.comp Bicrossed.inr_injective
    refine ⟨iA.range, iV.range, ⟨NonUnitalAlgHom.rangeEquivOfInjective hiA⟩,
      ⟨NonUnitalAlgHom.rangeEquivOfInjective hiV⟩, disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rw [Submodule.eq_bot_iff]
      rintro y ⟨⟨a, rfl⟩, ⟨x, hx⟩⟩
      have ha0 : a = 0 := by simpa using (congrArg Bicrossed.fst (e.injective hx)).symm
      simp [iA, ha0]
    · rw [eq_top_iff]
      rintro y _
      have hy : y = iA (e.symm y).fst + iV (e.symm y).snd := by
        calc y = e (e.symm y) := (e.apply_symm_apply y).symm
          _ = e (Bicrossed.inl actR actL (e.symm y).fst +
              Bicrossed.inr actR actL (e.symm y).snd) := congrArg e (Bicrossed.eq_inl_add_inr _)
          _ = iA (e.symm y).fst + iV (e.symm y).snd := map_add e _ _
      rw [hy]
      exact Submodule.add_mem_sup ⟨(e.symm y).fst, rfl⟩ ⟨(e.symm y).snd, rfl⟩

end FactorizationTheorem

/-! ### 4. Morphisms of Bicrossed Products -/

section BicrossedMorphisms

variable {R A V A' V' : Type*} [CommRing R]
  [NonUnitalNonAssocCommRing A] [Module R A]
  [NonUnitalNonAssocCommRing V] [Module R V]
  [NonUnitalNonAssocCommRing A'] [Module R A']
  [NonUnitalNonAssocCommRing V'] [Module R V']

/-- Compatibility conditions `(C1)`–`(C6)` characterizing morphisms `Bicrossed actR actL →ₙₐ[R]
Bicrossed actR' actL'` via a quadruple of `R`-linear maps `(r, s, t, q)`. -/
@[expose] def IsBicrossedHomQuadruple
    (actR : V →ₗ[R] A →ₗ[R] V) (actL : V →ₗ[R] A →ₗ[R] A)
    (actR' : V' →ₗ[R] A' →ₗ[R] V') (actL' : V' →ₗ[R] A' →ₗ[R] A')
    (r : A →ₗ[R] A') (s : A →ₗ[R] V') (t : V →ₗ[R] A') (q : V →ₗ[R] V') : Prop :=
  (∀ a b : A, r (a * b) - r a * r b = actL' (s a) (r b) + actL' (s b) (r a)) ∧
  (∀ a b : A, s (a * b) - s a * s b = actR' (s a) (r b) + actR' (s b) (r a)) ∧
  (∀ x y : V, t (x * y) - t x * t y = actL' (q x) (t y) + actL' (q y) (t x)) ∧
  (∀ x y : V, q (x * y) - q x * q y = actR' (q x) (t y) + actR' (q y) (t x)) ∧
  (∀ (a : A) (x : V), r (actL x a) + t (actR x a) =
    r a * t x + actL' (s a) (t x) + actL' (q x) (r a)) ∧
  (∀ (a : A) (x : V), s (actL x a) + q (actR x a) =
    s a * q x + actR' (s a) (t x) + actR' (q x) (r a))

/-- Definitional unfolding of `CommJordan.IsBicrossedHomQuadruple`. -/
theorem isBicrossedHomQuadruple_def
    (actR : V →ₗ[R] A →ₗ[R] V) (actL : V →ₗ[R] A →ₗ[R] A)
    (actR' : V' →ₗ[R] A' →ₗ[R] V') (actL' : V' →ₗ[R] A' →ₗ[R] A')
    (r : A →ₗ[R] A') (s : A →ₗ[R] V') (t : V →ₗ[R] A') (q : V →ₗ[R] V') :
    IsBicrossedHomQuadruple actR actL actR' actL' r s t q =
      ((∀ a b : A, r (a * b) - r a * r b = actL' (s a) (r b) + actL' (s b) (r a)) ∧
       (∀ a b : A, s (a * b) - s a * s b = actR' (s a) (r b) + actR' (s b) (r a)) ∧
       (∀ x y : V, t (x * y) - t x * t y = actL' (q x) (t y) + actL' (q y) (t x)) ∧
       (∀ x y : V, q (x * y) - q x * q y = actR' (q x) (t y) + actR' (q y) (t x)) ∧
       (∀ (a : A) (x : V), r (actL x a) + t (actR x a) =
         r a * t x + actL' (s a) (t x) + actL' (q x) (r a)) ∧
       (∀ (a : A) (x : V), s (actL x a) + q (actR x a) =
         s a * q x + actR' (s a) (t x) + actR' (q x) (r a))) :=
  rfl

/-- Characterization of `CommJordan.IsBicrossedHomQuadruple`. -/
theorem isBicrossedHomQuadruple_iff
    {actR : V →ₗ[R] A →ₗ[R] V} {actL : V →ₗ[R] A →ₗ[R] A}
    {actR' : V' →ₗ[R] A' →ₗ[R] V'} {actL' : V' →ₗ[R] A' →ₗ[R] A'}
    {r : A →ₗ[R] A'} {s : A →ₗ[R] V'} {t : V →ₗ[R] A'} {q : V →ₗ[R] V'} :
    IsBicrossedHomQuadruple actR actL actR' actL' r s t q ↔
      (∀ a b : A, r (a * b) - r a * r b = actL' (s a) (r b) + actL' (s b) (r a)) ∧
      (∀ a b : A, s (a * b) - s a * s b = actR' (s a) (r b) + actR' (s b) (r a)) ∧
      (∀ x y : V, t (x * y) - t x * t y = actL' (q x) (t y) + actL' (q y) (t x)) ∧
      (∀ x y : V, q (x * y) - q x * q y = actR' (q x) (t y) + actR' (q y) (t x)) ∧
      (∀ (a : A) (x : V), r (actL x a) + t (actR x a) =
        r a * t x + actL' (s a) (t x) + actL' (q x) (r a)) ∧
      (∀ (a : A) (x : V), s (actL x a) + q (actR x a) =
        s a * q x + actR' (s a) (t x) + actR' (q x) (r a)) :=
  Iff.rfl

section QuadrupleAccessors

variable {actR : V →ₗ[R] A →ₗ[R] V} {actL : V →ₗ[R] A →ₗ[R] A}
  {actR' : V' →ₗ[R] A' →ₗ[R] V'} {actL' : V' →ₗ[R] A' →ₗ[R] A'}
  {r : A →ₗ[R] A'} {s : A →ₗ[R] V'} {t : V →ₗ[R] A'} {q : V →ₗ[R] V'}

/-- First compatibility condition `(C1)`: `r (a * b) - r a * r b = s a ▷' r b + s b ▷' r a`. -/
theorem IsBicrossedHomQuadruple.c1 (h : IsBicrossedHomQuadruple actR actL actR' actL' r s t q)
    (a b : A) : r (a * b) - r a * r b = actL' (s a) (r b) + actL' (s b) (r a) := h.1 a b

/-- Second compatibility condition `(C2)`: `s (a * b) - s a * s b = s a ◁' r b + s b ◁' r a`. -/
theorem IsBicrossedHomQuadruple.c2 (h : IsBicrossedHomQuadruple actR actL actR' actL' r s t q)
    (a b : A) : s (a * b) - s a * s b = actR' (s a) (r b) + actR' (s b) (r a) := h.2.1 a b

/-- Third compatibility condition `(C3)`: `t (x * y) - t x * t y = q x ▷' t y + q y ▷' t x`. -/
theorem IsBicrossedHomQuadruple.c3 (h : IsBicrossedHomQuadruple actR actL actR' actL' r s t q)
    (x y : V) : t (x * y) - t x * t y = actL' (q x) (t y) + actL' (q y) (t x) := h.2.2.1 x y

/-- Fourth compatibility condition `(C4)`: `q (x * y) - q x * q y = q x ◁' t y + q y ◁' t x`. -/
theorem IsBicrossedHomQuadruple.c4 (h : IsBicrossedHomQuadruple actR actL actR' actL' r s t q)
    (x y : V) : q (x * y) - q x * q y = actR' (q x) (t y) + actR' (q y) (t x) := h.2.2.2.1 x y

/-- Fifth compatibility condition `(C5)`:
`r (x ▷ a) + t (x ◁ a) = r a * t x + s a ▷' t x + q x ▷' r a`. -/
theorem IsBicrossedHomQuadruple.c5 (h : IsBicrossedHomQuadruple actR actL actR' actL' r s t q)
    (a : A) (x : V) :
    r (actL x a) + t (actR x a) = r a * t x + actL' (s a) (t x) + actL' (q x) (r a) :=
  h.2.2.2.2.1 a x

/-- Sixth compatibility condition `(C6)`:
`s (x ▷ a) + q (x ◁ a) = s a * q x + s a ◁' t x + q x ◁' r a`. -/
theorem IsBicrossedHomQuadruple.c6 (h : IsBicrossedHomQuadruple actR actL actR' actL' r s t q)
    (a : A) (x : V) :
    s (actL x a) + q (actR x a) = s a * q x + actR' (s a) (t x) + actR' (q x) (r a) :=
  h.2.2.2.2.2 a x

end QuadrupleAccessors

/-- Non-unital algebra homomorphism `Bicrossed actR actL →ₙₐ[R] Bicrossed actR' actL'` built
from a compatible quadruple `(r, s, t, q)` via `(a, x) ↦ (r a + t x, s a + q x)`. -/
@[expose] def Bicrossed.homOfQuadruple
    (actR : V →ₗ[R] A →ₗ[R] V) (actL : V →ₗ[R] A →ₗ[R] A)
    (actR' : V' →ₗ[R] A' →ₗ[R] V') (actL' : V' →ₗ[R] A' →ₗ[R] A')
    {r : A →ₗ[R] A'} {s : A →ₗ[R] V'} {t : V →ₗ[R] A'} {q : V →ₗ[R] V'}
    (h : IsBicrossedHomQuadruple actR actL actR' actL' r s t q) :
    Bicrossed actR actL →ₙₐ[R] Bicrossed actR' actL' where
  toFun u := ⟨r u.fst + t u.snd, s u.fst + q u.snd⟩
  map_zero' := by ext <;> simp
  map_add' u v := by
    ext <;> (simp only [Bicrossed.add_fst, Bicrossed.add_snd, map_add]; abel)
  map_smul' c u := by ext <;> simp [map_smul, smul_add]
  map_mul' u v := by
    have hsumF := congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (sub_eq_zero.mpr (h.c1 u.fst v.fst))
        (sub_eq_zero.mpr (h.c3 u.snd v.snd)))
      (congrArg₂ (· + ·)
        (sub_eq_zero.mpr (h.c5 v.fst u.snd))
        (sub_eq_zero.mpr (h.c5 u.fst v.snd)))
    have hsumS := congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (sub_eq_zero.mpr (h.c2 u.fst v.fst))
        (sub_eq_zero.mpr (h.c4 u.snd v.snd)))
      (congrArg₂ (· + ·)
        (sub_eq_zero.mpr (h.c6 v.fst u.snd))
        (sub_eq_zero.mpr (h.c6 u.fst v.snd)))
    simp only [add_zero] at hsumF hsumS
    ext
    · simp only [Bicrossed.mul_fst, Bicrossed.mul_snd, map_add, LinearMap.add_apply,
        add_mul, mul_add]
      apply eq_of_sub_eq_zero
      rw [← hsumF, mul_comm (t u.snd) (r v.fst)]
      abel
    · simp only [Bicrossed.mul_fst, Bicrossed.mul_snd, map_add, LinearMap.add_apply,
        add_mul, mul_add]
      apply eq_of_sub_eq_zero
      rw [← hsumS, mul_comm (q u.snd) (s v.fst)]
      abel

@[simp, grind =]
theorem Bicrossed.homOfQuadruple_apply
    {actR : V →ₗ[R] A →ₗ[R] V} {actL : V →ₗ[R] A →ₗ[R] A}
    {actR' : V' →ₗ[R] A' →ₗ[R] V'} {actL' : V' →ₗ[R] A' →ₗ[R] A'}
    {r : A →ₗ[R] A'} {s : A →ₗ[R] V'} {t : V →ₗ[R] A'} {q : V →ₗ[R] V'}
    (h : IsBicrossedHomQuadruple actR actL actR' actL' r s t q)
    (u : Bicrossed actR actL) :
    Bicrossed.homOfQuadruple actR actL actR' actL' h u =
      ⟨r u.fst + t u.snd, s u.fst + q u.snd⟩ :=
  rfl

/-- Extract the quadruple of linear maps `(r, s, t, q)` associated to a non-unital algebra
homomorphism `ψ : Bicrossed actR actL →ₙₐ[R] Bicrossed actR' actL'`. -/
@[expose] def Bicrossed.quadrupleOfHom
    {actR : V →ₗ[R] A →ₗ[R] V} {actL : V →ₗ[R] A →ₗ[R] A}
    {actR' : V' →ₗ[R] A' →ₗ[R] V'} {actL' : V' →ₗ[R] A' →ₗ[R] A'}
    (ψ : Bicrossed actR actL →ₙₐ[R] Bicrossed actR' actL') :
    (A →ₗ[R] A') × (A →ₗ[R] V') × (V →ₗ[R] A') × (V →ₗ[R] V') :=
  ({ toFun := fun a ↦ (ψ (Bicrossed.inl actR actL a)).fst
     map_add' := fun _ _ ↦ by simp [map_add]
     map_smul' := fun _ _ ↦ by simp [map_smul] },
   { toFun := fun a ↦ (ψ (Bicrossed.inl actR actL a)).snd
     map_add' := fun _ _ ↦ by simp [map_add]
     map_smul' := fun _ _ ↦ by simp [map_smul] },
   { toFun := fun x ↦ (ψ (Bicrossed.inr actR actL x)).fst
     map_add' := fun _ _ ↦ by simp [map_add]
     map_smul' := fun _ _ ↦ by simp [map_smul] },
   { toFun := fun x ↦ (ψ (Bicrossed.inr actR actL x)).snd
     map_add' := fun _ _ ↦ by simp [map_add]
     map_smul' := fun _ _ ↦ by simp [map_smul] })

@[simp, grind =]
theorem Bicrossed.quadrupleOfHom_fst
    {actR : V →ₗ[R] A →ₗ[R] V} {actL : V →ₗ[R] A →ₗ[R] A}
    {actR' : V' →ₗ[R] A' →ₗ[R] V'} {actL' : V' →ₗ[R] A' →ₗ[R] A'}
    (ψ : Bicrossed actR actL →ₙₐ[R] Bicrossed actR' actL') (a : A) :
    (Bicrossed.quadrupleOfHom ψ).1 a = (ψ (Bicrossed.inl actR actL a)).fst :=
  rfl

@[simp, grind =]
theorem Bicrossed.quadrupleOfHom_snd_fst
    {actR : V →ₗ[R] A →ₗ[R] V} {actL : V →ₗ[R] A →ₗ[R] A}
    {actR' : V' →ₗ[R] A' →ₗ[R] V'} {actL' : V' →ₗ[R] A' →ₗ[R] A'}
    (ψ : Bicrossed actR actL →ₙₐ[R] Bicrossed actR' actL') (a : A) :
    (Bicrossed.quadrupleOfHom ψ).2.1 a = (ψ (Bicrossed.inl actR actL a)).snd :=
  rfl

@[simp, grind =]
theorem Bicrossed.quadrupleOfHom_snd_snd_fst
    {actR : V →ₗ[R] A →ₗ[R] V} {actL : V →ₗ[R] A →ₗ[R] A}
    {actR' : V' →ₗ[R] A' →ₗ[R] V'} {actL' : V' →ₗ[R] A' →ₗ[R] A'}
    (ψ : Bicrossed actR actL →ₙₐ[R] Bicrossed actR' actL') (x : V) :
    (Bicrossed.quadrupleOfHom ψ).2.2.1 x = (ψ (Bicrossed.inr actR actL x)).fst :=
  rfl

@[simp, grind =]
theorem Bicrossed.quadrupleOfHom_snd_snd_snd
    {actR : V →ₗ[R] A →ₗ[R] V} {actL : V →ₗ[R] A →ₗ[R] A}
    {actR' : V' →ₗ[R] A' →ₗ[R] V'} {actL' : V' →ₗ[R] A' →ₗ[R] A'}
    (ψ : Bicrossed actR actL →ₙₐ[R] Bicrossed actR' actL') (x : V) :
    (Bicrossed.quadrupleOfHom ψ).2.2.2 x = (ψ (Bicrossed.inr actR actL x)).snd :=
  rfl

/-- The quadruple extracted from an algebra homomorphism `ψ : Bicrossed actR actL →ₙₐ[R]
Bicrossed actR' actL'` satisfies `(C1)`–`(C6)`. -/
theorem Bicrossed.isBicrossedHomQuadruple_quadrupleOfHom
    {actR : V →ₗ[R] A →ₗ[R] V} {actL : V →ₗ[R] A →ₗ[R] A}
    {actR' : V' →ₗ[R] A' →ₗ[R] V'} {actL' : V' →ₗ[R] A' →ₗ[R] A'}
    (ψ : Bicrossed actR actL →ₙₐ[R] Bicrossed actR' actL') :
    IsBicrossedHomQuadruple actR actL actR' actL'
      (Bicrossed.quadrupleOfHom ψ).1 (Bicrossed.quadrupleOfHom ψ).2.1
      (Bicrossed.quadrupleOfHom ψ).2.2.1 (Bicrossed.quadrupleOfHom ψ).2.2.2 := by
  have h12 : ∀ a b : A,
      ψ (Bicrossed.inl actR actL (a * b)) =
        ψ (Bicrossed.inl actR actL a) * ψ (Bicrossed.inl actR actL b) :=
    fun a b ↦ by simp only [map_mul]
  have h34 : ∀ x y : V,
      ψ (Bicrossed.inr actR actL (x * y)) =
        ψ (Bicrossed.inr actR actL x) * ψ (Bicrossed.inr actR actL y) :=
    fun x y ↦ by simp only [map_mul]
  have h56 : ∀ (a : A) (x : V),
      ψ (Bicrossed.inl actR actL (actL x a) + Bicrossed.inr actR actL (actR x a)) =
        ψ (Bicrossed.inl actR actL a) * ψ (Bicrossed.inr actR actL x) :=
    fun a x ↦ by
      rw [← map_mul ψ]
      congr 1
      ext <;> simp
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun a x ↦ ?_, fun a x ↦ ?_⟩
  · have h := congrArg Bicrossed.fst (h12 a b)
    simp only [Bicrossed.mul_fst] at h
    simp only [Bicrossed.quadrupleOfHom_fst, Bicrossed.quadrupleOfHom_snd_fst]
    rw [sub_eq_iff_eq_add, h]
    abel
  · have h := congrArg Bicrossed.snd (h12 a b)
    simp only [Bicrossed.mul_snd] at h
    simp only [Bicrossed.quadrupleOfHom_fst, Bicrossed.quadrupleOfHom_snd_fst]
    rw [sub_eq_iff_eq_add, h]
  · have h := congrArg Bicrossed.fst (h34 x y)
    simp only [Bicrossed.mul_fst] at h
    simp only [Bicrossed.quadrupleOfHom_snd_snd_fst, Bicrossed.quadrupleOfHom_snd_snd_snd]
    rw [sub_eq_iff_eq_add, h]
    abel
  · have h := congrArg Bicrossed.snd (h34 x y)
    simp only [Bicrossed.mul_snd] at h
    simp only [Bicrossed.quadrupleOfHom_snd_snd_fst, Bicrossed.quadrupleOfHom_snd_snd_snd]
    rw [sub_eq_iff_eq_add, h]
  · have h := congrArg Bicrossed.fst (h56 a x)
    simp only [map_add, Bicrossed.add_fst, Bicrossed.mul_fst] at h
    simp only [Bicrossed.quadrupleOfHom_fst, Bicrossed.quadrupleOfHom_snd_fst,
      Bicrossed.quadrupleOfHom_snd_snd_fst, Bicrossed.quadrupleOfHom_snd_snd_snd, h]
  · have h := congrArg Bicrossed.snd (h56 a x)
    simp only [map_add, Bicrossed.add_snd, Bicrossed.mul_snd] at h
    simp only [Bicrossed.quadrupleOfHom_fst, Bicrossed.quadrupleOfHom_snd_fst,
      Bicrossed.quadrupleOfHom_snd_snd_fst, Bicrossed.quadrupleOfHom_snd_snd_snd, h]
    abel

/-- **Morphism bijection theorem**: algebra homomorphisms `Bicrossed actR actL →ₙₐ[R]
Bicrossed actR' actL'` are in canonical bijection with quadruples `(r, s, t, q)` of linear maps
satisfying `(C1)`–`(C6)`. -/
@[expose] def Bicrossed.homEquiv
    (actR : V →ₗ[R] A →ₗ[R] V) (actL : V →ₗ[R] A →ₗ[R] A)
    (actR' : V' →ₗ[R] A' →ₗ[R] V') (actL' : V' →ₗ[R] A' →ₗ[R] A') :
    (Bicrossed actR actL →ₙₐ[R] Bicrossed actR' actL') ≃
      { quad : (A →ₗ[R] A') × (A →ₗ[R] V') × (V →ₗ[R] A') × (V →ₗ[R] V') //
        IsBicrossedHomQuadruple actR actL actR' actL'
          quad.1 quad.2.1 quad.2.2.1 quad.2.2.2 } where
  toFun ψ := ⟨Bicrossed.quadrupleOfHom ψ, Bicrossed.isBicrossedHomQuadruple_quadrupleOfHom ψ⟩
  invFun q := Bicrossed.homOfQuadruple actR actL actR' actL' q.2
  left_inv ψ := NonUnitalAlgHom.ext fun u ↦ by
    have hdec := congrArg ψ (Bicrossed.eq_inl_add_inr u)
    rw [map_add] at hdec
    exact Bicrossed.ext
      (by simpa [Bicrossed.homOfQuadruple_apply] using congrArg Bicrossed.fst hdec.symm)
      (by simpa [Bicrossed.homOfQuadruple_apply] using congrArg Bicrossed.snd hdec.symm)
  right_inv q := by
    rcases q with ⟨⟨r, s, t, q⟩, hq⟩
    ext a <;> simp

@[simp, grind =]
theorem Bicrossed.homEquiv_apply
    (actR : V →ₗ[R] A →ₗ[R] V) (actL : V →ₗ[R] A →ₗ[R] A)
    (actR' : V' →ₗ[R] A' →ₗ[R] V') (actL' : V' →ₗ[R] A' →ₗ[R] A')
    (ψ : Bicrossed actR actL →ₙₐ[R] Bicrossed actR' actL') :
    (Bicrossed.homEquiv actR actL actR' actL' ψ).1 = Bicrossed.quadrupleOfHom ψ :=
  rfl

@[simp, grind =]
theorem Bicrossed.homEquiv_symm_apply
    (actR : V →ₗ[R] A →ₗ[R] V) (actL : V →ₗ[R] A →ₗ[R] A)
    (actR' : V' →ₗ[R] A' →ₗ[R] V') (actL' : V' →ₗ[R] A' →ₗ[R] A')
    (q : { quad : (A →ₗ[R] A') × (A →ₗ[R] V') × (V →ₗ[R] A') × (V →ₗ[R] V') //
      IsBicrossedHomQuadruple actR actL actR' actL'
        quad.1 quad.2.1 quad.2.2.1 quad.2.2.2 }) :
    (Bicrossed.homEquiv actR actL actR' actL').symm q =
      Bicrossed.homOfQuadruple actR actL actR' actL' q.2 :=
  rfl

/-- Two bicrossed products `Bicrossed actR actL` and `Bicrossed actR' actL'` are isomorphic as
non-unital `R`-algebras if and only if there exists a quadruple `(r, s, t, q)` satisfying
`(C1)`–`(C6)` whose induced map `(a, x) ↦ (r a + t x, s a + q x)` is bijective. -/
theorem Bicrossed.nonempty_algEquiv_iff_exists_quadruple
    (actR : V →ₗ[R] A →ₗ[R] V) (actL : V →ₗ[R] A →ₗ[R] A)
    (actR' : V' →ₗ[R] A' →ₗ[R] V') (actL' : V' →ₗ[R] A' →ₗ[R] A') :
    Nonempty (Bicrossed actR actL ≃ₙₐ[R] Bicrossed actR' actL') ↔
      ∃ (r : A →ₗ[R] A') (s : A →ₗ[R] V') (t : V →ₗ[R] A') (q : V →ₗ[R] V'),
        IsBicrossedHomQuadruple actR actL actR' actL' r s t q ∧
        Function.Bijective (fun u : Bicrossed actR actL ↦
          (⟨r u.fst + t u.snd, s u.fst + q u.snd⟩ : Bicrossed actR' actL')) := by
  constructor
  · rintro ⟨e⟩
    let quad := Bicrossed.quadrupleOfHom e.toNonUnitalAlgHom
    have hq := Bicrossed.isBicrossedHomQuadruple_quadrupleOfHom e.toNonUnitalAlgHom
    have hfun : (fun u : Bicrossed actR actL ↦
        (⟨quad.1 u.fst + quad.2.2.1 u.snd,
          quad.2.1 u.fst + quad.2.2.2 u.snd⟩ : Bicrossed actR' actL')) = e :=
      funext fun u ↦ DFunLike.congr_fun
        ((Bicrossed.homEquiv actR actL actR' actL').symm_apply_apply e.toNonUnitalAlgHom) u
    exact ⟨quad.1, quad.2.1, quad.2.2.1, quad.2.2.2, hq, hfun ▸ e.bijective⟩
  · rintro ⟨r, s, t, q, hq, hbij⟩
    let φ := Bicrossed.homOfQuadruple actR actL actR' actL' hq
    let eqv := Equiv.ofBijective φ hbij
    exact ⟨{ toEquiv := eqv
             map_mul' := map_mul φ
             map_add' := map_add φ
             map_smul' := map_smul φ }⟩

end BicrossedMorphisms

/-! ### 5. Examples over `ℚ` -/

section Examples

/-- Example over `ℚ`: on the nonassociative simple Jordan algebra `S = SpinFactor (dotBilin ℚ)`,
the bicrossed product `S ⋈ S` factorizes through `S` and `S` and admits the off-diagonal swap
morphism quadruple `(0, id, id, 0)`. -/
theorem exists_nontrivial_bicrossedHom_rat :
    let S := SpinFactor (dotBilin ℚ)
    FactorizesThrough ℚ S S (Bicrossed (0 : S →ₗ[ℚ] S →ₗ[ℚ] S) 0) ∧
    ∃ (r t : S →ₗ[ℚ] S) (s q : S →ₗ[ℚ] S),
      s ≠ 0 ∧ t ≠ 0 ∧
      IsBicrossedHomQuadruple (0 : S →ₗ[ℚ] S →ₗ[ℚ] S) 0 (0 : S →ₗ[ℚ] S →ₗ[ℚ] S) 0 r s t q :=
  ⟨factorizesThrough_bicrossed 0 0,
    ⟨0, LinearMap.id, LinearMap.id, 0,
      fun h ↦ one_ne_zero (congrArg SpinFactor.scalar (LinearMap.congr_fun h 1)),
      fun h ↦ one_ne_zero (congrArg SpinFactor.scalar (LinearMap.congr_fun h 1)),
      by simp [isBicrossedHomQuadruple_iff]⟩⟩

/-- Counterexample over `ℚ`: a quadruple `(r, s, t, q)` of linear maps need not satisfy `(C5)`
(hence need not define a bicrossed algebra homomorphism), and identical subalgebras fail
`IsCompl`. -/
theorem exists_quadruple_not_isBicrossedHom_rat :
    (∃ (r s t q : ℚ →ₗ[ℚ] ℚ),
      ¬ IsBicrossedHomQuadruple (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) (LinearMap.mul ℚ ℚ)
        (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) 0 r s t q) ∧
    ¬ IsCompl (⊤ : NonUnitalSubalgebra ℚ ℚ).toSubmodule
        (⊤ : NonUnitalSubalgebra ℚ ℚ).toSubmodule := by
  refine ⟨⟨LinearMap.id, 0, 0, LinearMap.id, fun h ↦ ?_⟩, fun hcompl ↦ ?_⟩
  · have hc5 := h.c5 1 1
    simp at hc5
  · have hdisj : (⊤ : Submodule ℚ ℚ) ⊓ ⊤ = ⊥ := hcompl.disjoint.eq_bot
    have h1 : (1 : ℚ) ∈ (⊥ : Submodule ℚ ℚ) := hdisj ▸ ⟨trivial, trivial⟩
    exact one_ne_zero ((Submodule.mem_bot ℚ).mp h1)

end Examples

end CommJordan
