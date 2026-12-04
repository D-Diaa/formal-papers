/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.RingTheory.Artinian.Defs
public import TauCeti.Algebra.Category.ModuleCat.RepresentationFinite
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
public import TauCeti.RingTheory.Jacobson.Semiprimary

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.CategoryTheory.Skeletal

/-!
# Radical Quotients, Additive Generators, and Quotient Scalar Restriction

Foundational infrastructure in standard Lean axioms for radical quotients of Artin algebras,
Jacobson radicals of modules over semiprimary rings, additive generators of finitely generated
module categories, and scalar restriction along quotient homomorphisms `A →+* A ⧸ I`.

## Main definitions

* `PaperLib.ModuleCat.IsAdditiveGenerator`: predicate for a finitely generated `C`-module `V` whose
  additive closure contains every finitely generated `C`-module.
* `PaperLib.ModuleCat.restrictQuotient`: scalar restriction functor
  `ModuleCat (A ⧸ I) ⥤ ModuleCat A` along `Ideal.Quotient.mk I` for a two-sided ideal `I`.

## Main results

1. **Radical quotients of Artin algebras**:
   * `PaperLib.Ring.isTwoSided_jacobson_pow`: powers `Ring.jacobson A ^ m` are two-sided ideals.
   * `PaperLib.Ideal.finite_quotient_of_finite`, `PaperLib.Ring.finite_quotient_jacobson_pow`:
     quotients of a finite `R`-algebra by a two-sided ideal (in particular `Ring.jacobson A ^ m`)
     are finitely generated over `R`.
   * `PaperLib.Ideal.isArtinianRing_quotient`,
     `PaperLib.Ring.isArtinianRing_quotient_jacobson_pow`: quotients of Artinian rings (and of
     Artin algebras by `Ring.jacobson A ^ m`) are Artinian.
2. **Jacobson radical and annihilation over semiprimary rings**:
   * `PaperLib.Module.jacobson_eq_smul_top`: over a semiprimary ring `A`,
     `Module.jacobson A M = Ring.jacobson A • (⊤ : Submodule A M)` for every `A`-module `M`.
   * `PaperLib.IsProjectiveCover.ker_le_jacobson_smul_top`: the kernel of a projective cover over
     a semiprimary ring lies in `Ring.jacobson A • ⊤`.
   * `PaperLib.Ideal.le_annihilator_iff_smul_top_eq_bot`,
     `PaperLib.Ideal.smul_top_eq_bot_iff_forall_smul_eq_zero`,
     `PaperLib.Ideal.pow_two_mul_smul_eq_bot`, `PaperLib.Ideal.pow_two_mul_forall_smul_eq_zero`,
     `PaperLib.Ideal.pow_smul_top_smul_eq_bot`, `PaperLib.Ideal.le_annihilator_quotient_smul_top`,
     `PaperLib.IsProjectiveCover.pow_two_mul_smul_top_ker_eq_bot`,
     `PaperLib.IsProjectiveCover.pow_le_annihilator_pow_smul_ker`: submodule action and
     annihilation identities when `I ^ (2 * m + 1) = ⊥` and `X ≤ I • ⊤`.
3. **Additive generators and representation-finiteness**:
   * `PaperLib.ModuleCat.isAdditiveGenerator_iff`,
     `PaperLib.ModuleCat.IsAdditiveGenerator.of_iso`,
     `PaperLib.ModuleCat.isAdditiveGenerator_congr`: characterization and isomorphism invariance.
   * `PaperLib.IsRepresentationFinite.exists_isAdditiveGenerator`: every representation-finite
     Artinian ring admits an additive generator.
   * `PaperLib.Ring.isRepresentationFinite_of_isSemisimpleRing`,
     `PaperLib.Ring.isSemisimpleRing_quotient_jacobson_pow_one`,
     `PaperLib.Ring.isRepresentationFinite_quotient_jacobson_pow_one`,
     `PaperLib.ModuleCat.isAdditiveGenerator_self_of_isSemisimpleRing`: semisimple rings (in
     particular `A ⧸ Ring.jacobson A ^ 1` over a semiprimary ring) are representation-finite with
     `C` itself as an additive generator.
4. **Scalar restriction along `A →+* A ⧸ I`**:
   * `PaperLib.CategoryTheory.Functor.additiveClosure_map`: additive functors between preadditive
     categories with finite biproducts preserve additive closures.
   * `PaperLib.ModuleCat.shortExact_map_restrictQuotient`,
     `PaperLib.ModuleCat.finite_restrictQuotient_obj_iff`,
     `PaperLib.ModuleCat.additiveClosure_restrictQuotient_obj`: exact, faithful, full, and additive
     scalar restriction along `Ideal.Quotient.mk I`, preserving and reflecting finite generation
     and preserving additive closures.
   * `PaperLib.ModuleCat.exists_iso_restrictQuotient_of_le_annihilator`,
     `PaperLib.ModuleCat.exists_iso_restrictQuotient_of_smul_eq_bot`,
     `PaperLib.ModuleCat.additiveClosure_restrictQuotient_of_isAdditiveGenerator`: every finitely
     generated `A`-module annihilated by `I` descends to a finitely generated `(A ⧸ I)`-module
     and lies in the additive closure of the restriction of any additive generator of `A ⧸ I`.

## References

* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge Studies in Advanced Mathematics, Vol. 36, Cambridge University Press, 1995.
  doi:10.1017/cbo9780511623608, ISBN 978-0-521-41134-9.
* I. Assem, D. Simson, and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1: Techniques of Representation Theory*, London Mathematical Society Student
  Texts, Vol. 65, Cambridge University Press, 2006. ISBN 978-0-521-58423-4.
* N. Jacobson, *Structure of Rings*, American Mathematical Society Colloquium Publications,
  Vol. 37, American Mathematical Society, 1956. Zbl 0073.02002.
* K. Igusa and G. Todorov, *On the finitistic global dimension conjecture for Artin algebras*,
  in *Representations of Algebras and Related Topics*, Fields Institute Communications, Vol. 45,
  American Mathematical Society, 2005, pp. 201–204. doi:10.1090/fic/045/15,
  ISBN 978-0-8218-3415-2.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti

universe u v w

namespace PaperLib

/-! ### 1. Radical quotients of Artin algebras -/

namespace Ideal

/-- Any quotient of a finite `R`-algebra by a two-sided ideal is finitely generated over `R`. -/
theorem finite_quotient_of_finite {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    [Module.Finite R A] (I : Ideal A) [I.IsTwoSided] : Module.Finite R (A ⧸ I) :=
  Module.Finite.of_surjective (Ideal.Quotient.mkₐ R I).toLinearMap Ideal.Quotient.mk_surjective

/-- A quotient of an Artinian ring by a two-sided ideal is Artinian. -/
theorem isArtinianRing_quotient {A : Type v} [Ring A] [IsArtinianRing A] (I : Ideal A)
    [I.IsTwoSided] : IsArtinianRing (A ⧸ I) :=
  (Ideal.Quotient.mk_surjective (I := I)).isArtinianRing

end Ideal

namespace Ring

/-- Any power of the Jacobson radical of a ring is a two-sided ideal. -/
theorem isTwoSided_jacobson_pow (A : Type v) [Ring A] (m : ℕ) :
    (Ring.jacobson A ^ m).IsTwoSided :=
  inferInstance

/-- For a finite `R`-algebra `A`, the quotient `A ⧸ Ring.jacobson A ^ m` is finitely generated over
`R`. -/
theorem finite_quotient_jacobson_pow (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]
    [Module.Finite R A] (m : ℕ) : Module.Finite R (A ⧸ Ring.jacobson A ^ m) :=
  Ideal.finite_quotient_of_finite (R := R) (Ring.jacobson A ^ m)

/-- For an Artin `R`-algebra `A`, the radical quotient `A ⧸ Ring.jacobson A ^ m` is an Artinian
ring. -/
theorem isArtinianRing_quotient_jacobson_pow (R : Type u) (A : Type v) [CommRing R]
    [IsArtinianRing R] [Ring A] [Algebra R A] [Module.Finite R A] (m : ℕ) :
    IsArtinianRing (A ⧸ Ring.jacobson A ^ m) :=
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  Ideal.isArtinianRing_quotient (Ring.jacobson A ^ m)

end Ring

/-! ### 2. Jacobson radical and annihilation over semiprimary rings -/

namespace Module

/-- Over a semiprimary ring, the Jacobson radical of any module equals `Ring.jacobson A • ⊤`. -/
theorem jacobson_eq_smul_top {A : Type u} [Ring A] [IsSemiprimaryRing A] (M : Type v)
    [AddCommGroup M] [Module A M] :
    Module.jacobson A M = Ring.jacobson A • (⊤ : Submodule A M) := by
  refine le_antisymm ?_ ?_
  · have := TauCeti.isSemisimpleModule_quotient_jacobson_smul_top A M
    exact Module.jacobson_le_of_eq_bot (IsSemisimpleModule.jacobson_eq_bot A _)
  · exact (TauCeti.isSuperfluous_smul_top_of_isNilpotent IsSemiprimaryRing.isNilpotent).le_jacobson

end Module

namespace IsProjectiveCover

/-- Over a semiprimary ring, the kernel of any projective cover lies in `Ring.jacobson A • ⊤`. -/
theorem ker_le_jacobson_smul_top {A : Type u} [Ring A] [IsSemiprimaryRing A]
    {P : Type w} {M : Type v} [AddCommGroup M] [Module A M] [AddCommGroup P] [Module A P]
    {f : P →ₗ[A] M} (hf : IsProjectiveCover f) :
    LinearMap.ker f ≤ Ring.jacobson A • (⊤ : Submodule A P) :=
  hf.ker_le_jacobson.trans (Module.jacobson_eq_smul_top P).le

end IsProjectiveCover

namespace Ideal

section Annihilation

variable {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]

/-- An ideal `I` annihilates `M` if and only if `I • (⊤ : Submodule A M) = ⊥`. -/
theorem le_annihilator_iff_smul_top_eq_bot (I : Ideal A) :
    I ≤ Module.annihilator A M ↔ I • (⊤ : Submodule A M) = ⊥ := by
  rw [← Submodule.annihilator_top, Submodule.le_annihilator_iff]

private theorem le_annihilator_iff_forall_smul_eq_zero (I : Ideal A) :
    I ≤ Module.annihilator A M ↔ ∀ a ∈ I, ∀ x : M, a • x = 0 := by
  simp only [IsConcreteLE.le_iff, Module.mem_annihilator]

/-- `I • (⊤ : Submodule A M) = ⊥` holds if and only if every `a ∈ I` kills every `x : M`. -/
theorem smul_top_eq_bot_iff_forall_smul_eq_zero (I : Ideal A) :
    I • (⊤ : Submodule A M) = ⊥ ↔ ∀ a ∈ I, ∀ x : M, a • x = 0 :=
  (le_annihilator_iff_smul_top_eq_bot I).symm.trans (le_annihilator_iff_forall_smul_eq_zero I)

/-- For a submodule `X : Submodule A M`, `I • (⊤ : Submodule A X) = ⊥` holds if and only if
`I • X = ⊥` in `M`. -/
theorem smul_top_subtype_eq_bot_iff (I : Ideal A) (X : Submodule A M) :
    I • (⊤ : Submodule A X) = ⊥ ↔ I • X = ⊥ := by
  have hmap : Submodule.map X.subtype (I • (⊤ : Submodule A X)) = I • X := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
  constructor
  · intro h
    rw [← hmap, h, Submodule.map_bot]
  · intro h
    have hle : I • (⊤ : Submodule A X) ≤ (⊥ : Submodule A M).comap X.subtype :=
      Submodule.map_le_iff_le_comap.mp (by rw [hmap, h])
    rw [Submodule.comap_bot, Submodule.ker_subtype] at hle
    exact le_bot_iff.mp hle

/-- For a submodule `X : Submodule A M`, `I ≤ Module.annihilator A X` if and only if `I • X = ⊥`. -/
theorem le_annihilator_submodule_iff (I : Ideal A) (X : Submodule A M) :
    I ≤ Module.annihilator A X ↔ I • X = ⊥ :=
  (le_annihilator_iff_smul_top_eq_bot I).trans (smul_top_subtype_eq_bot_iff I X)

/-- Twice-power ideal action on a submodule: `(I ^ m) • (I ^ m • N) = I ^ (2 * m) • N`. -/
private theorem pow_smul_pow_smul (I : Ideal A) (m : ℕ) (N : Submodule A M) :
    I ^ m • (I ^ m • N) = I ^ (2 * m) • N := by
  cases m with
  | zero => simp [Submodule.pow_zero]
  | succ m =>
    rw [← Submodule.mul_smul, ← Submodule.pow_add _ (Nat.succ_ne_zero m), two_mul]

/-- If `I ^ (2 * m + 1) = ⊥` and `X ≤ I • (⊤ : Submodule A P)`, then `I ^ (2 * m) • X = ⊥`. -/
theorem pow_two_mul_smul_eq_bot {P : Type w} [AddCommGroup P] [Module A P] {I : Ideal A}
    {m : ℕ} (hI : I ^ (2 * m + 1) = ⊥) {X : Submodule A P} (hX : X ≤ I • (⊤ : Submodule A P)) :
    I ^ (2 * m) • X = ⊥ := by
  rw [← le_bot_iff]
  calc
    I ^ (2 * m) • X ≤ I ^ (2 * m) • (I • (⊤ : Submodule A P)) := Submodule.smul_mono le_rfl hX
    _ = (I ^ (2 * m) * I) • (⊤ : Submodule A P) := (Submodule.mul_smul ..).symm
    _ = I ^ (2 * m + 1) • (⊤ : Submodule A P) := by rw [Submodule.pow_succ]
    _ = ⊥ := by rw [hI, Submodule.bot_smul]

/-- Under `I ^ (2 * m + 1) = ⊥` and `X ≤ I • ⊤`, `I ^ (2 * m) • (⊤ : Submodule A X) = ⊥`. -/
theorem pow_two_mul_smul_top_eq_bot {P : Type w} [AddCommGroup P] [Module A P] {I : Ideal A}
    {m : ℕ} (hI : I ^ (2 * m + 1) = ⊥) {X : Submodule A P} (hX : X ≤ I • (⊤ : Submodule A P)) :
    I ^ (2 * m) • (⊤ : Submodule A X) = ⊥ :=
  (smul_top_subtype_eq_bot_iff _ X).mpr (pow_two_mul_smul_eq_bot hI hX)

/-- Under `I ^ (2 * m + 1) = ⊥` and `X ≤ I • ⊤`, `I ^ (2 * m)` annihilates `X`. -/
theorem pow_two_mul_le_annihilator {P : Type w} [AddCommGroup P] [Module A P] {I : Ideal A}
    {m : ℕ} (hI : I ^ (2 * m + 1) = ⊥) {X : Submodule A P} (hX : X ≤ I • (⊤ : Submodule A P)) :
    I ^ (2 * m) ≤ Module.annihilator A X :=
  (le_annihilator_submodule_iff _ X).mpr (pow_two_mul_smul_eq_bot hI hX)

/-- Under `I ^ (2 * m + 1) = ⊥` and `X ≤ I • ⊤`, every element of `I ^ (2 * m)` annihilates every
element of `X`. -/
theorem pow_two_mul_forall_smul_eq_zero {P : Type w} [AddCommGroup P] [Module A P] {I : Ideal A}
    {m : ℕ} (hI : I ^ (2 * m + 1) = ⊥) {X : Submodule A P} (hX : X ≤ I • (⊤ : Submodule A P)) :
    ∀ a ∈ I ^ (2 * m), ∀ x ∈ X, a • x = 0 := by
  intro a ha x hx
  exact Submodule.mem_annihilator.mp
    ((Submodule.le_annihilator_iff.mpr (pow_two_mul_smul_eq_bot hI hX)) ha) x hx

/-- Under `I ^ (2 * m + 1) = ⊥` and `X ≤ I • ⊤`, the submodule `I ^ m • (⊤ : Submodule A X)` is
annihilated by `I ^ m` (equivalently `I ^ m • (⊤ : Submodule A (I ^ m • ⊤)) = ⊥`). -/
theorem pow_smul_top_smul_eq_bot {P : Type w} [AddCommGroup P] [Module A P] {I : Ideal A}
    {m : ℕ} (hI : I ^ (2 * m + 1) = ⊥) {X : Submodule A P} (hX : X ≤ I • (⊤ : Submodule A P)) :
    I ^ m • (⊤ : Submodule A ↥(I ^ m • (⊤ : Submodule A X))) = ⊥ := by
  rw [smul_top_subtype_eq_bot_iff, pow_smul_pow_smul]
  exact pow_two_mul_smul_top_eq_bot hI hX

/-- Under `I ^ (2 * m + 1) = ⊥` and `X ≤ I • ⊤`, `I ^ m` lies in the annihilator of
`I ^ m • (⊤ : Submodule A X)`. -/
theorem pow_le_annihilator_pow_smul_top {P : Type w} [AddCommGroup P] [Module A P] {I : Ideal A}
    {m : ℕ} (hI : I ^ (2 * m + 1) = ⊥) {X : Submodule A P} (hX : X ≤ I • (⊤ : Submodule A P)) :
    I ^ m ≤ Module.annihilator A ↥(I ^ m • (⊤ : Submodule A X)) :=
  (le_annihilator_iff_smul_top_eq_bot _).mpr (pow_smul_top_smul_eq_bot hI hX)

/-- For any ideal `J` and module `M`, `J` annihilates the quotient `M ⧸ (J • ⊤)`. -/
theorem le_annihilator_quotient_smul_top (J : Ideal A) (N : Type w) [AddCommGroup N] [Module A N] :
    J ≤ Module.annihilator A (N ⧸ J • (⊤ : Submodule A N)) :=
  (Module.isTorsionBySet_iff_subset_annihilator A _).mp
    (Module.isTorsionBySet_quotient_ideal_smul N J)

/-- For any ideal `J` and module `M`, `J • (⊤ : Submodule A (M ⧸ J • ⊤)) = ⊥`. -/
theorem smul_top_quotient_smul_top_eq_bot (J : Ideal A) (N : Type w) [AddCommGroup N]
    [Module A N] : J • (⊤ : Submodule A (N ⧸ J • (⊤ : Submodule A N))) = ⊥ :=
  (le_annihilator_iff_smul_top_eq_bot J).mp (le_annihilator_quotient_smul_top J N)

end Annihilation

end Ideal

namespace IsProjectiveCover

/-- Over a semiprimary ring with `Ring.jacobson A ^ (2 * m + 1) = ⊥`, the syzygy `LinearMap.ker f`
of a projective cover `f : P →ₗ[A] M` satisfies `J ^ (2 * m) • (⊤ : Submodule A (ker f)) = ⊥`. -/
theorem pow_two_mul_smul_top_ker_eq_bot {A : Type u} [Ring A] [IsSemiprimaryRing A]
    {P : Type w} {N : Type v} [AddCommGroup P] [Module A P] [AddCommGroup N] [Module A N]
    {f : P →ₗ[A] N} (hf : IsProjectiveCover f) {m : ℕ}
    (hJ : Ring.jacobson A ^ (2 * m + 1) = ⊥) :
    Ring.jacobson A ^ (2 * m) • (⊤ : Submodule A (LinearMap.ker f)) = ⊥ :=
  Ideal.pow_two_mul_smul_top_eq_bot hJ (IsProjectiveCover.ker_le_jacobson_smul_top hf)

/-- Over a semiprimary ring with `Ring.jacobson A ^ (2 * m + 1) = ⊥`, `J ^ m` annihilates
`J ^ m • (⊤ : Submodule A (LinearMap.ker f))` for any projective cover `f`. -/
theorem pow_le_annihilator_pow_smul_ker {A : Type u} [Ring A] [IsSemiprimaryRing A]
    {P : Type w} {N : Type v} [AddCommGroup P] [Module A P] [AddCommGroup N] [Module A N]
    {f : P →ₗ[A] N} (hf : IsProjectiveCover f) {m : ℕ}
    (hJ : Ring.jacobson A ^ (2 * m + 1) = ⊥) :
    Ring.jacobson A ^ m ≤
      Module.annihilator A ↥(Ring.jacobson A ^ m • (⊤ : Submodule A (LinearMap.ker f))) :=
  Ideal.pow_le_annihilator_pow_smul_top hJ (IsProjectiveCover.ker_le_jacobson_smul_top hf)

end IsProjectiveCover

/-! ### 3. Additive generators and representation-finiteness -/

namespace ModuleCat

section AdditiveGenerator

variable {C : Type v} [Ring C]

/-- A finitely generated `C`-module `V` is an **additive generator** of finitely generated
`C`-modules if every finitely generated `C`-module lies in the additive closure `add V`. -/
def IsAdditiveGenerator (V : ModuleCat.{u} C) : Prop :=
  Module.Finite C V ∧ ∀ M : ModuleCat.{u} C, Module.Finite C M → TauCeti.additiveClosure V M

/-- Logical characterization of `PaperLib.ModuleCat.IsAdditiveGenerator`. -/
@[grind =]
theorem isAdditiveGenerator_iff (V : ModuleCat.{u} C) :
    IsAdditiveGenerator V ↔
      Module.Finite C V ∧ ∀ M : ModuleCat.{u} C, Module.Finite C M → TauCeti.additiveClosure V M :=
  Iff.rfl

/-- An additive generator is finitely generated. -/
theorem IsAdditiveGenerator.finite {V : ModuleCat.{u} C} (hV : IsAdditiveGenerator V) :
    Module.Finite C V :=
  hV.1

/-- Every finitely generated module lies in the additive closure of an additive generator. -/
theorem IsAdditiveGenerator.additiveClosure {V : ModuleCat.{u} C} (hV : IsAdditiveGenerator V)
    {M : ModuleCat.{u} C} (hM : Module.Finite C M) : TauCeti.additiveClosure V M :=
  hV.2 M hM

/-- Being an additive generator is preserved under module isomorphism. -/
theorem IsAdditiveGenerator.of_iso {V W : ModuleCat.{u} C} (hV : IsAdditiveGenerator V)
    (e : V ≅ W) : IsAdditiveGenerator W := by
  have : Module.Finite C V := hV.1
  refine ⟨Module.Finite.equiv e.toLinearEquiv, fun M hM ↦ ?_⟩
  obtain ⟨n, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp (hV.2 M hM)
  exact TauCeti.additiveClosure_iff.mpr ⟨n, ⟨r.trans
    (biproduct.mapIso (fun _ : Fin n ↦ e)).retract⟩⟩

/-- Being an additive generator is invariant under module isomorphism. -/
theorem isAdditiveGenerator_congr {V W : ModuleCat.{u} C} (e : V ≅ W) :
    IsAdditiveGenerator V ↔ IsAdditiveGenerator W :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

end AdditiveGenerator

/-- Over a semisimple ring `C`, the regular module `C` is an additive generator of finitely
generated `C`-modules. -/
theorem isAdditiveGenerator_self_of_isSemisimpleRing (C : Type u) [Ring C] [IsSemisimpleRing C] :
    IsAdditiveGenerator (ModuleCat.of C C) := by
  refine ⟨Module.Finite.self C, fun M hM ↦ ?_⟩
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' C M
  obtain ⟨i, hi⟩ := IsSemisimpleModule.lifting_property g hg LinearMap.id
  let b : (⨁ fun _ : Fin n ↦ ModuleCat.of C C) ≅ ModuleCat.of C (Fin n → C) :=
    ModuleCat.biproductIsoPi (fun _ : Fin n ↦ ModuleCat.of C C)
  let r : Retract M (⨁ fun _ : Fin n ↦ ModuleCat.of C C) :=
    { i := ModuleCat.ofHom i ≫ b.inv
      r := b.hom ≫ ModuleCat.ofHom g
      retract := by
        rw [Category.assoc, Iso.inv_hom_id_assoc, ← ModuleCat.ofHom_comp, hi]
        rfl }
  exact TauCeti.additiveClosure_iff.mpr ⟨n, ⟨r⟩⟩

end ModuleCat

namespace IsRepresentationFinite

/-- Every representation-finite Artinian ring admits an additive generator for finitely generated
modules. -/
theorem exists_isAdditiveGenerator {C : Type v} [Ring C] [IsArtinianRing C]
    (h : IsRepresentationFinite.{u} C) :
    ∃ V : ModuleCat.{u} C, ModuleCat.IsAdditiveGenerator V := by
  classical
  rw [isRepresentationFinite_iff] at h
  let Q : ObjectProperty (ModuleCat.{u} C) := fun M ↦ Module.Finite C M ∧ Indecomposable M
  let S := Q.FullSubcategory
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Skeleton S)
  let P : Fin m → ModuleCat.{u} C := fun i ↦ ((fromSkeleton S).obj (e.symm i)).obj
  have hPfin : ∀ i, Module.Finite C (P i) := fun i ↦
    ((fromSkeleton S).obj (e.symm i)).property.1
  have hPrep : ∀ X : ModuleCat.{u} C, Module.Finite C X → Indecomposable X →
      ∃ i, Nonempty (X ≅ P i) := by
    intro X hXf hXi
    let Y : S := ⟨X, hXf, hXi⟩
    refine ⟨e (toSkeleton Y), ⟨(Q.ι.mapIso (fromSkeletonToSkeletonIso Y)).symm.trans ?_⟩⟩
    change ((fromSkeleton S).obj (toSkeleton Y)).obj ≅ P (e (toSkeleton Y))
    simp only [P, Equiv.symm_apply_apply]
    exact Iso.refl _
  let V : ModuleCat.{u} C := ⨁ P
  have hVfin : Module.Finite C V := by
    have : ∀ i, Module.Finite C (P i) := hPfin
    exact Module.Finite.equiv (ModuleCat.biproductIsoPi P).toLinearEquiv.symm
  refine ⟨V, hVfin, fun M hM ↦ ?_⟩
  have : IsArtinian C M := inferInstance
  obtain ⟨n, R, hRind, ⟨d⟩⟩ := exists_indecomposable_iso_biproduct M
  have hRadd : ∀ j, additiveClosure V (R j) := by
    intro j
    have hRjfin : Module.Finite C (R j) := by
      refine Module.Finite.of_surjective (d.hom ≫ biproduct.π R j).hom fun y ↦
        ⟨(biproduct.ι R j ≫ d.inv).hom y, ?_⟩
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp]
      simp
    obtain ⟨i, ⟨iso⟩⟩ := hPrep (R j) hRjfin (hRind j)
    refine additiveClosure_iff.mpr ⟨1, ⟨?_⟩⟩
    have b0 : Retract (P i) (⨁ fun _ : Fin 1 ↦ V) :=
      { i := biproduct.ι P i ≫ biproduct.ι (fun _ : Fin 1 ↦ V) 0
        r := biproduct.π (fun _ : Fin 1 ↦ V) 0 ≫ biproduct.π P i
        retract := by simp }
    exact iso.retract.trans b0
  have hBadd : additiveClosure V (biproduct R) :=
    (additiveClosure V).prop_of_isLimit (biproduct.isLimit R) fun j ↦ hRadd j.as
  exact (additiveClosure V).prop_of_retract d.retract hBadd

end IsRepresentationFinite

namespace Ring

/-- Every semisimple ring is representation-finite in any module universe. -/
theorem isRepresentationFinite_of_isSemisimpleRing (C : Type v) [Ring C] [IsSemisimpleRing C] :
    IsRepresentationFinite.{u} C := by
  classical
  rw [isRepresentationFinite_iff]
  obtain ⟨n, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp C C
  let Q : ObjectProperty (ModuleCat.{u} C) := fun M ↦ Module.Finite C M ∧ Indecomposable M
  have hrep (x : Skeleton Q.FullSubcategory) :
      ∃ i : Fin n, Nonempty (((fromSkeleton Q.FullSubcategory).obj x).obj ≃ₗ[C] S i) := by
    let M : ModuleCat.{u} C := ((fromSkeleton Q.FullSubcategory).obj x).obj
    have hMind : Indecomposable M := ((fromSkeleton Q.FullSubcategory).obj x).property.2
    have hMnt : Nontrivial M :=
      not_subsingleton_iff_nontrivial.mp (hMind.1 ∘ ModuleCat.isZero_iff_subsingleton.mpr)
    obtain ⟨m, hm⟩ := IsSemisimpleModule.exists_simple_submodule C M
    obtain ⟨k, hmk⟩ := exists_isCompl m
    have iso : M ≅ ModuleCat.of C m ⊞ ModuleCat.of C k :=
      (Submodule.prodEquivOfIsCompl m k hmk).symm.toModuleIso ≪≫
        (ModuleCat.biprodIsoProd (ModuleCat.of C m) (ModuleCat.of C k)).symm
    have hkzero : IsZero (ModuleCat.of C k) := by
      rcases hMind.2 (ModuleCat.of C m) (ModuleCat.of C k) iso with hmzero | hkzero
      · exfalso
        have : Nontrivial m := IsSimpleModule.nontrivial C m
        exact not_subsingleton m (ModuleCat.isZero_iff_subsingleton.mp hmzero)
      · exact hkzero
    have hktop : m = ⊤ := by
      have hksub : Subsingleton k := ModuleCat.isZero_iff_subsingleton.mp hkzero
      have hkbot : k = ⊥ := Submodule.subsingleton_iff_eq_bot.mp hksub
      simpa [hkbot] using hmk.sup_eq_top
    have hMsimple : IsSimpleModule C M := by
      have : IsSimpleModule C (⊤ : Submodule C M) := hktop ▸ hm
      exact IsSimpleModule.congr Submodule.topEquiv.symm
    obtain ⟨y, hy⟩ := exists_ne (0 : M)
    let g : (Π₀ i : Fin n, S i) →ₗ[C] M :=
      (LinearMap.toSpanSingleton C M y) ∘ₗ e.symm.toLinearMap
    have hgne : g ≠ 0 := by
      intro h0
      have h1 : LinearMap.toSpanSingleton C M y 1 = 0 := by
        simpa [g] using DFunLike.congr_fun h0 (e 1)
      exact hy (by simpa using h1)
    have hex : ∃ i : Fin n, g ∘ₗ DFinsupp.lsingle i ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hgne
      ext i a
      simpa using DFunLike.congr_fun (hnone i) a
    obtain ⟨i, hi⟩ := hex
    have hbij : Function.Bijective (g ∘ₗ DFinsupp.lsingle i) :=
      LinearMap.bijective_of_ne_zero hi
    exact ⟨i, ⟨(LinearEquiv.ofBijective _ hbij).symm⟩⟩
  choose f hf using hrep
  refine Finite.of_injective f fun x y hxy ↦ ?_
  obtain ⟨ex⟩ := hf x
  obtain ⟨ey⟩ := hf y
  have he : ((fromSkeleton Q.FullSubcategory).obj x).obj ≅
      ((fromSkeleton Q.FullSubcategory).obj y).obj :=
    (ex.trans (by rw [hxy]; exact ey.symm)).toModuleIso
  exact skeleton_skeletal _ ⟨(fromSkeleton _).preimageIso (Q.fullyFaithfulι.preimageIso he)⟩

/-- Over a semiprimary ring `A`, `A ⧸ Ring.jacobson A ^ 1` is semisimple. -/
theorem isSemisimpleRing_quotient_jacobson_pow_one (A : Type v) [Ring A] [IsSemiprimaryRing A] :
    IsSemisimpleRing (A ⧸ Ring.jacobson A ^ 1) :=
  (Ideal.quotEquivOfEq (Submodule.pow_one (Ring.jacobson A))).symm.isSemisimpleRing

/-- Over a semiprimary ring `A`, `A ⧸ Ring.jacobson A ^ 1` is representation-finite. -/
theorem isRepresentationFinite_quotient_jacobson_pow_one (A : Type v) [Ring A]
    [IsSemiprimaryRing A] : IsRepresentationFinite.{u} (A ⧸ Ring.jacobson A ^ 1) :=
  have : IsSemisimpleRing (A ⧸ Ring.jacobson A ^ 1) :=
    isSemisimpleRing_quotient_jacobson_pow_one A
  isRepresentationFinite_of_isSemisimpleRing _

end Ring

/-! ### 4. Scalar restriction along quotient homomorphisms -/

namespace CategoryTheory.Functor

/-- Additive functors between preadditive categories with finite biproducts preserve additive
closures. -/
theorem additiveClosure_map {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Additive] {V M : C} (hM : additiveClosure V M) :
    additiveClosure (F.obj V) (F.obj M) := by
  obtain ⟨n, ⟨r⟩⟩ := additiveClosure_iff.mp hM
  exact additiveClosure_iff.mpr ⟨n, ⟨(r.map F).trans
    (F.mapBiproduct (fun _ : Fin n ↦ V)).retract⟩⟩

end CategoryTheory.Functor

namespace ModuleCat

section RestrictQuotient

variable {A : Type v} [Ring A]

/-- Scalar restriction along `Ideal.Quotient.mk I : A →+* A ⧸ I` for a two-sided ideal `I`. -/
@[expose] noncomputable def restrictQuotient (I : Ideal A) [I.IsTwoSided] :
    ModuleCat.{u} (A ⧸ I) ⥤ ModuleCat.{u} A :=
  ModuleCat.restrictScalars (Ideal.Quotient.mk I)

/-- Scalar action on `(restrictQuotient I).obj M` acts via `Ideal.Quotient.mk I`. -/
@[simp]
theorem restrictQuotient_smul (I : Ideal A) [I.IsTwoSided] (M : ModuleCat.{u} (A ⧸ I))
    (a : A) (m : (restrictQuotient I).obj M) :
    a • m = Ideal.Quotient.mk I a • show M from m :=
  rfl

/-- Morphism application under `restrictQuotient I` leaves the underlying map unchanged. -/
@[simp]
theorem restrictQuotient_map_apply (I : Ideal A) [I.IsTwoSided] {M N : ModuleCat.{u} (A ⧸ I)}
    (f : M ⟶ N) (x : (restrictQuotient I).obj M) : (restrictQuotient I).map f x = f x :=
  rfl

instance (I : Ideal A) [I.IsTwoSided] : (restrictQuotient.{u} I).Additive :=
  inferInstanceAs ((ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk I)).Additive)

instance (I : Ideal A) [I.IsTwoSided] : (restrictQuotient.{u} I).Faithful where
  map_injective {M N} f g h := by
    ext x
    exact congrArg (fun k : (restrictQuotient.{u} I).obj M ⟶
      (restrictQuotient.{u} I).obj N ↦ k x) h

instance (I : Ideal A) [I.IsTwoSided] : (restrictQuotient.{u} I).Full where
  map_surjective {M N} f := by
    refine ⟨ModuleCat.ofHom
      { toFun := fun x ↦ f x
        map_add' := fun x y ↦ f.hom.map_add x y
        map_smul' := fun c x ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
          exact f.hom.map_smul a x }, ?_⟩
    ext x
    rfl

instance (I : Ideal A) [I.IsTwoSided] :
    Limits.PreservesFiniteLimits (restrictQuotient.{u} I) :=
  inferInstanceAs
    (Limits.PreservesFiniteLimits (ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk I)))

instance (I : Ideal A) [I.IsTwoSided] :
    Limits.PreservesFiniteColimits (restrictQuotient.{u} I) :=
  inferInstanceAs
    (Limits.PreservesFiniteColimits (ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk I)))

/-- Scalar restriction along `Ideal.Quotient.mk I` preserves short exact sequences. -/
theorem shortExact_map_restrictQuotient (I : Ideal A) [I.IsTwoSided]
    {S : ShortComplex (ModuleCat.{u} (A ⧸ I))} (hS : S.ShortExact) :
    (S.map (restrictQuotient I)).ShortExact :=
  have := hS.mono_f
  have := hS.epi_g
  have hS' : (S.map (ModuleCat.restrictScalars (Ideal.Quotient.mk I))).ShortExact :=
    hS.map (ModuleCat.restrictScalars (Ideal.Quotient.mk I))
  { exact := hS'.exact
    mono_f := hS'.mono_f
    epi_g := hS'.epi_g }

/-- Restriction along `Ideal.Quotient.mk I` preserves and reflects finite generation. -/
theorem finite_restrictQuotient_obj_iff (I : Ideal A) [I.IsTwoSided] (M : ModuleCat.{u} (A ⧸ I)) :
    Module.Finite A ((restrictQuotient I).obj M) ↔ Module.Finite (A ⧸ I) M :=
  (Ideal.Quotient.mk I).finite_restrictScalars_iff Ideal.Quotient.mk_surjective M

/-- Restriction along `Ideal.Quotient.mk I` preserves finite generation. -/
theorem finite_restrictQuotient_obj (I : Ideal A) [I.IsTwoSided] {M : ModuleCat.{u} (A ⧸ I)}
    (hM : Module.Finite (A ⧸ I) M) : Module.Finite A ((restrictQuotient I).obj M) :=
  (finite_restrictQuotient_obj_iff I M).mpr hM

/-- Scalar restriction along `Ideal.Quotient.mk I` preserves additive closures. -/
theorem additiveClosure_restrictQuotient_obj (I : Ideal A) [I.IsTwoSided]
    {V M : ModuleCat.{u} (A ⧸ I)} (hM : TauCeti.additiveClosure V M) :
    TauCeti.additiveClosure ((restrictQuotient I).obj V) ((restrictQuotient I).obj M) :=
  CategoryTheory.Functor.additiveClosure_map (restrictQuotient I) hM

/-- Every finitely generated `A`-module annihilated by `I` descends along `restrictQuotient I` to
a finitely generated `(A ⧸ I)`-module. -/
theorem exists_iso_restrictQuotient_of_le_annihilator (I : Ideal A) [I.IsTwoSided]
    {M : ModuleCat.{u} A} [Module.Finite A M] (hI : I ≤ Module.annihilator A M) :
    ∃ M' : ModuleCat.{u} (A ⧸ I),
      Module.Finite (A ⧸ I) M' ∧ Nonempty (M ≅ (restrictQuotient I).obj M') := by
  have htors : Module.IsTorsionBySet A M I :=
    (Module.isTorsionBySet_iff_subset_annihilator A M).mpr hI
  let : Module (A ⧸ I) M := htors.module
  let M' : ModuleCat.{u} (A ⧸ I) := ModuleCat.of (A ⧸ I) M
  let e : M ≃ₗ[A] (restrictQuotient I).obj M' :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfinA : Module.Finite A ((restrictQuotient I).obj M') := Module.Finite.equiv e
  have hfinQ : Module.Finite (A ⧸ I) M' := (finite_restrictQuotient_obj_iff I M').mp hfinA
  exact ⟨M', hfinQ, ⟨e.toModuleIso⟩⟩

/-- Variant of `PaperLib.ModuleCat.exists_iso_restrictQuotient_of_le_annihilator` taking
`I • (⊤ : Submodule A M) = ⊥`. -/
theorem exists_iso_restrictQuotient_of_smul_eq_bot (I : Ideal A) [I.IsTwoSided]
    {M : ModuleCat.{u} A} [Module.Finite A M] (hI : I • (⊤ : Submodule A M) = ⊥) :
    ∃ M' : ModuleCat.{u} (A ⧸ I),
      Module.Finite (A ⧸ I) M' ∧ Nonempty (M ≅ (restrictQuotient I).obj M') :=
  exists_iso_restrictQuotient_of_le_annihilator I
    ((Ideal.le_annihilator_iff_smul_top_eq_bot I).mpr hI)

/-- Variant of `PaperLib.ModuleCat.exists_iso_restrictQuotient_of_le_annihilator` taking
`∀ a ∈ I, ∀ x : M, a • x = 0`. -/
theorem exists_iso_restrictQuotient_of_forall_smul_eq_zero (I : Ideal A) [I.IsTwoSided]
    {M : ModuleCat.{u} A} [Module.Finite A M] (hI : ∀ a ∈ I, ∀ x : M, a • x = 0) :
    ∃ M' : ModuleCat.{u} (A ⧸ I),
      Module.Finite (A ⧸ I) M' ∧ Nonempty (M ≅ (restrictQuotient I).obj M') :=
  exists_iso_restrictQuotient_of_le_annihilator I fun _ ha ↦
    Module.mem_annihilator.mpr (hI _ ha)

/-- If `V` is an additive generator of finitely generated `(A ⧸ I)`-modules, then every finitely
generated `A`-module annihilated by `I` belongs to the additive closure of
`(restrictQuotient I).obj V`. -/
theorem additiveClosure_restrictQuotient_of_isAdditiveGenerator (I : Ideal A) [I.IsTwoSided]
    {V : ModuleCat.{u} (A ⧸ I)} (hV : IsAdditiveGenerator V) {M : ModuleCat.{u} A}
    [Module.Finite A M] (hI : I ≤ Module.annihilator A M) :
    TauCeti.additiveClosure ((restrictQuotient I).obj V) M := by
  obtain ⟨M', hM', ⟨e⟩⟩ := exists_iso_restrictQuotient_of_le_annihilator I hI
  exact (TauCeti.additiveClosure _).prop_of_retract e.retract
    (additiveClosure_restrictQuotient_obj I (hV.2 M' hM'))

/-- Variant of `PaperLib.ModuleCat.additiveClosure_restrictQuotient_of_isAdditiveGenerator` taking
`I • (⊤ : Submodule A M) = ⊥`. -/
theorem additiveClosure_restrictQuotient_of_smul_eq_bot (I : Ideal A) [I.IsTwoSided]
    {V : ModuleCat.{u} (A ⧸ I)} (hV : IsAdditiveGenerator V) {M : ModuleCat.{u} A}
    [Module.Finite A M] (hI : I • (⊤ : Submodule A M) = ⊥) :
    TauCeti.additiveClosure ((restrictQuotient I).obj V) M :=
  additiveClosure_restrictQuotient_of_isAdditiveGenerator I hV
    ((Ideal.le_annihilator_iff_smul_top_eq_bot I).mpr hI)

end RestrictQuotient

end ModuleCat

end PaperLib
