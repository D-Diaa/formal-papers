/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Abelianization.Defs

import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Conjugation on Subgroup Conjugacy Classes and the Relation Module Isomorphism

For a group homomorphism `φ : E →* G` with kernel `N = φ.ker`, ambient conjugation in `E` induces a
well-defined action of `G` on the `N`-conjugacy classes `conjugatesOf n` (`n : N`), independent of
the choice of lift in `φ ⁻¹' {g}`. Factoring `φ` through `E ⧸ Subgroup.normalClosure W` for
`W ⊆ φ.ker` yields a quotient extension whose kernel is canonically isomorphic to
`N ⧸ ((Subgroup.normalClosure W).subgroupOf N)`. For any group `N` and normal subgroup `K ◁ N`,
`Group.Abelianization (N ⧸ K)` is canonically isomorphic to the commutative quotient
`N ⧸ (K ⊔ commutator N)`, recovering absolute and relative Gruenberg–Lyndon relation modules of
group presentations when `E` is free.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Subgroup.normalSubgroupConjOrbit`: the ambient `E`-conjugate orbit of `W : Set N`
  inside a normal subgroup `N ◁ E`.
* `PaperLib.MonoidHom.quotientExtensionProj`, `PaperLib.MonoidHom.quotientKerMulEquiv`: the induced
  quotient extension projection `E ⧸ Subgroup.normalClosure W →* G` and kernel quotient
  isomorphism
  `φ.ker ⧸ (Subgroup.normalClosure W).subgroupOf φ.ker ≃* (quotientExtensionProj φ hW).ker`.
* `PaperLib.QuotientGroup.instIsMulCommutativeSupCommutator`: commutativity of
  `N ⧸ (K ⊔ commutator N)` for any normal subgroup `K ◁ N` (scoped under
  `PaperLib.QuotientGroup`).
* `PaperLib.Abelianization.quotientToMod`, `PaperLib.Abelianization.modToQuotient`,
  `PaperLib.Abelianization.quotientMulEquiv`: the relation module isomorphism
  `Group.Abelianization (N ⧸ K) ≃* N ⧸ (K ⊔ commutator N)`.

## Main results

* `PaperLib.Subgroup.conj_image_conjugatesOf_eq_image`,
  `PaperLib.Subgroup.conjugatesOf_conjNormal_eq_of_apply_eq`,
  `PaperLib.Subgroup.conj_image_conjugatesOf_eq_of_apply_eq`: coset-lift invariance of ambient
  conjugation on subgroup conjugacy classes `conjugatesOf n` along `φ : E →* G`.
* `PaperLib.Subgroup.conjNormal_image_normalSubgroupConjOrbit`,
  `PaperLib.Subgroup.normalClosure_image_eq_map_normalClosure_orbit`: conjugation invariance of
  ambient conjugate orbits and normal-closure identity `normalClosure (N.subtype '' W) = ...`.
* `PaperLib.MonoidHom.quotientExtensionProj_comp_mk'`,
  `PaperLib.MonoidHom.surjective_quotientExtensionProj_iff`,
  `PaperLib.MonoidHom.ker_quotientExtensionProj_eq_map`: universal factorization, surjectivity,
  and kernel characterization for the induced quotient extension projection.
* `PaperLib.Abelianization.subsingleton_quotient_iff_sup_commutator_eq_top`,
  `PaperLib.Abelianization.nontrivial_quotient_iff_sup_commutator_ne_top`: triviality criteria for
  `Group.Abelianization (N ⧸ K)`.

## References

* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory* (1977), Springer-Verlag, Ch. II & IV,
  ISBN 3-540-07642-5.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. I, Sections 2–5,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer, Ch.
  3, ISBN 1-85233-587-4, Zbl 1003.00001.

## Tags

relation module, subgroup conjugacy class, normal closure, quotient extension, abelianization,
commutator
-/

public section

open scoped commutatorElement

namespace PaperLib

namespace Subgroup

section ConjClass

variable {E : Type*} [Group E]

/-- For a normal subgroup `N ◁ E`, conjugating the ambient image of `conjugatesOf n` by `g₀ : E`
equals the ambient image of `conjugatesOf (MulAut.conjNormal g₀ n)`. -/
theorem conj_image_conjugatesOf_eq_image (N : _root_.Subgroup E) [N.Normal] (g₀ : E) (n : N) :
    MulAut.conj g₀ '' (N.subtype '' conjugatesOf n) =
      N.subtype '' conjugatesOf (MulAut.conjNormal g₀ n) := by
  have himg :
      MulAut.conjNormal g₀ '' conjugatesOf n = conjugatesOf (MulAut.conjNormal g₀ n) := by
    ext y
    simp only [Set.mem_image, conjugatesOf, Set.mem_ofPred_eq]
    refine ⟨?_, fun hy ↦ ⟨(MulAut.conjNormal g₀).symm y, ?_, by simp⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact (MulAut.conjNormal g₀).toMonoidHom.map_isConj hx
    · simpa using (MulAut.conjNormal g₀).symm.toMonoidHom.map_isConj hy
  have hcomp : (MulAut.conj g₀ : E → E) ∘ N.subtype = N.subtype ∘ MulAut.conjNormal g₀ := by
    funext x
    simp [MulAut.conj_apply]
  rw [← Set.image_comp, hcomp, Set.image_comp, himg]

end ConjClass

section KernelConj

variable {E G : Type*} [Group E] [Group G]

/-- If `φ : E →* G` identifies `g₁` and `g₂`, then `MulAut.conjNormal g₁ n` and
`MulAut.conjNormal g₂ n` have the same conjugacy class `conjugatesOf` in `φ.ker` for every
`n : φ.ker`. -/
theorem conjugatesOf_conjNormal_eq_of_apply_eq (φ : E →* G) {g₁ g₂ : E} (hφ : φ g₁ = φ g₂)
    (n : φ.ker) :
    conjugatesOf (MulAut.conjNormal g₁ n) = conjugatesOf (MulAut.conjNormal g₂ n) := by
  have hu : g₁ * g₂⁻¹ ∈ φ.ker := by
    rw [_root_.MonoidHom.mem_ker, map_mul, map_inv, hφ, mul_inv_cancel]
  let u : φ.ker := ⟨g₁ * g₂⁻¹, hu⟩
  have hconj : MulAut.conjNormal g₁ n = u * MulAut.conjNormal g₂ n * u⁻¹ := by
    have hg : g₁ = (u : E) * g₂ := by simp [u]
    calc
      MulAut.conjNormal g₁ n = MulAut.conjNormal ((u : E) * g₂) n := by rw [hg]
      _ = MulAut.conjNormal (u : E) (MulAut.conjNormal g₂ n) := by rw [map_mul, MulAut.mul_apply]
      _ = u * MulAut.conjNormal g₂ n * u⁻¹ := by rw [MulAut.conjNormal_val, MulAut.conj_apply]
  exact (isConj_iff.mpr ⟨u, hconj.symm⟩).conjugatesOf_eq.symm

/-- If `φ g₁ = φ g₂` for a homomorphism `φ : E →* G`, then ambient conjugation by `g₁` and by `g₂`
induce the exact same image on `φ.ker.subtype '' conjugatesOf n` for every `n : φ.ker`. -/
theorem conj_image_conjugatesOf_eq_of_apply_eq (φ : E →* G) {g₁ g₂ : E} (hφ : φ g₁ = φ g₂)
    (n : φ.ker) :
    MulAut.conj g₁ '' (φ.ker.subtype '' conjugatesOf n) =
      MulAut.conj g₂ '' (φ.ker.subtype '' conjugatesOf n) := by
  rw [conj_image_conjugatesOf_eq_image, conj_image_conjugatesOf_eq_image,
    conjugatesOf_conjNormal_eq_of_apply_eq φ hφ n]

end KernelConj

section ConjOrbit

variable {E : Type*} [Group E] (N : _root_.Subgroup E) [N.Normal]

/-- For a normal subgroup `N ◁ E` and a subset `W : Set N`, the ambient `E`-conjugate orbit of `W`
inside `N` consists of all `MulAut.conjNormal g₀ w` with `g₀ : E` and `w ∈ W`. -/
def normalSubgroupConjOrbit (W : Set N) : Set N :=
  {x : N | ∃ (g₀ : E), ∃ w ∈ W, x = MulAut.conjNormal g₀ w}

/-- Membership characterization for the ambient `E`-conjugate orbit
`PaperLib.Subgroup.normalSubgroupConjOrbit N W`. -/
theorem mem_normalSubgroupConjOrbit_iff {W : Set N} {x : N} :
    x ∈ normalSubgroupConjOrbit N W ↔ ∃ (g₀ : E), ∃ w ∈ W, x = MulAut.conjNormal g₀ w := by rfl

/-- Every subset `W : Set N` is contained in its ambient `E`-conjugate orbit
`PaperLib.Subgroup.normalSubgroupConjOrbit N W`. -/
theorem subset_normalSubgroupConjOrbit (W : Set N) :
    W ⊆ normalSubgroupConjOrbit N W :=
  fun w hw ↦ ⟨1, w, hw, by simp⟩

section
variable {N}

/-- The ambient `E`-conjugate orbit `PaperLib.Subgroup.normalSubgroupConjOrbit N W` is invariant
under `MulAut.conjNormal g₀` for every `g₀ : E`. -/
theorem conjNormal_mem_normalSubgroupConjOrbit {W : Set N} (g₀ : E) {x : N}
    (hx : x ∈ normalSubgroupConjOrbit N W) :
    MulAut.conjNormal g₀ x ∈ normalSubgroupConjOrbit N W := by
  rcases hx with ⟨h₀, w, hw, rfl⟩
  exact ⟨g₀ * h₀, w, hw, by rw [map_mul, MulAut.mul_apply]⟩

end

/-- Acting by `MulAut.conjNormal g₀` permutes `PaperLib.Subgroup.normalSubgroupConjOrbit N W` onto
itself. -/
@[simp]
theorem conjNormal_image_normalSubgroupConjOrbit (g₀ : E) (W : Set N) :
    MulAut.conjNormal g₀ '' normalSubgroupConjOrbit N W = normalSubgroupConjOrbit N W := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ conjNormal_mem_normalSubgroupConjOrbit g₀ hx, fun hy ↦ ?_⟩
  refine ⟨MulAut.conjNormal g₀⁻¹ y, conjNormal_mem_normalSubgroupConjOrbit g₀⁻¹ hy, ?_⟩
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

private lemma normal_map_subtype_normalClosure_orbit (W : Set N) :
    ((_root_.Subgroup.normalClosure (normalSubgroupConjOrbit N W)).map N.subtype).Normal := by
  let L := _root_.Subgroup.normalClosure (normalSubgroupConjOrbit N W)
  have hconj : ∀ g₀ : E, L ≤ L.comap (MulAut.conjNormal g₀).toMonoidHom := fun g₀ ↦
    _root_.Subgroup.normalClosure_le_normal fun _ hx ↦
      _root_.Subgroup.subset_normalClosure (conjNormal_mem_normalSubgroupConjOrbit g₀ hx)
  refine ⟨fun y hy g₀ ↦ ?_⟩
  rcases _root_.Subgroup.mem_map.mp hy with ⟨z, hz, rfl⟩
  exact _root_.Subgroup.mem_map.mpr
    ⟨MulAut.conjNormal g₀ z, hconj g₀ hz, MulAut.conjNormal_apply g₀ z⟩

/-- For a normal subgroup `N ◁ E` and `W : Set N`, the ambient normal closure of `N.subtype '' W`
in `E` coincides with the image under `N.subtype` of the normal closure in `N` of
`PaperLib.Subgroup.normalSubgroupConjOrbit N W`. -/
theorem normalClosure_image_eq_map_normalClosure_orbit (W : Set N) :
    _root_.Subgroup.normalClosure (N.subtype '' W) =
      (_root_.Subgroup.normalClosure (normalSubgroupConjOrbit N W)).map N.subtype := by
  refine le_antisymm ?_ ?_
  · have hNorm :
        ((_root_.Subgroup.normalClosure (normalSubgroupConjOrbit N W)).map N.subtype).Normal :=
      normal_map_subtype_normalClosure_orbit N W
    refine _root_.Subgroup.normalClosure_le_normal ?_
    rintro y ⟨w, hw, rfl⟩
    exact _root_.Subgroup.mem_map.mpr
      ⟨w, _root_.Subgroup.subset_normalClosure (subset_normalSubgroupConjOrbit N W hw), rfl⟩
  · rw [_root_.Subgroup.map_le_iff_le_comap]
    refine _root_.Subgroup.normalClosure_le_normal ?_
    rintro x ⟨g₀, w, hw, rfl⟩
    rw [SetLike.mem_coe, _root_.Subgroup.mem_comap, _root_.Subgroup.subtype_apply,
      MulAut.conjNormal_apply]
    exact _root_.Subgroup.normalClosure_normal.conj_mem (w : E)
      (_root_.Subgroup.subset_normalClosure (Set.mem_image_of_mem N.subtype hw)) g₀

end ConjOrbit

end Subgroup

namespace MonoidHom

variable {E G : Type*} [Group E] [Group G]

/-- The induced quotient extension projection `(E ⧸ Subgroup.normalClosure W) →* G` obtained by
factoring `φ : E →* G` through `Subgroup.normalClosure W` whenever `W ⊆ φ.ker`. -/
def quotientExtensionProj (φ : E →* G) {W : Set E} (hW : W ⊆ φ.ker) :
    E ⧸ _root_.Subgroup.normalClosure W →* G :=
  QuotientGroup.lift (_root_.Subgroup.normalClosure W) φ
    (_root_.Subgroup.normalClosure_le_normal hW)

/-- Evaluating `PaperLib.MonoidHom.quotientExtensionProj` on a coset `QuotientGroup.mk x` yields
`φ x`. -/
@[simp, grind =]
theorem quotientExtensionProj_mk (φ : E →* G) {W : Set E} (hW : W ⊆ φ.ker) (x : E) :
    quotientExtensionProj φ hW (QuotientGroup.mk x) = φ x := by rfl

/-- Composing `PaperLib.MonoidHom.quotientExtensionProj φ hW` with the canonical quotient
homomorphism `QuotientGroup.mk' (Subgroup.normalClosure W)` recovers `φ`. -/
@[simp]
theorem quotientExtensionProj_comp_mk' (φ : E →* G) {W : Set E} (hW : W ⊆ φ.ker) :
    (quotientExtensionProj φ hW).comp (QuotientGroup.mk' (_root_.Subgroup.normalClosure W)) =
      φ := by
  ext x
  rfl

/-- If `φ : E →* G` is surjective, then `PaperLib.MonoidHom.quotientExtensionProj φ hW` is
surjective. -/
theorem quotientExtensionProj_surjective (φ : E →* G) {W : Set E} (hW : W ⊆ φ.ker)
    (hφ : Function.Surjective φ) :
    Function.Surjective (quotientExtensionProj φ hW) :=
  QuotientGroup.lift_surjective_of_surjective (_root_.Subgroup.normalClosure W) φ hφ
    (_root_.Subgroup.normalClosure_le_normal hW)

/-- `PaperLib.MonoidHom.quotientExtensionProj φ hW` is surjective if and only if `φ` is
surjective. -/
@[simp]
theorem surjective_quotientExtensionProj_iff (φ : E →* G) {W : Set E} (hW : W ⊆ φ.ker) :
    Function.Surjective (quotientExtensionProj φ hW) ↔ Function.Surjective φ := by
  refine ⟨fun h g ↦ ?_, quotientExtensionProj_surjective φ hW⟩
  obtain ⟨q, rfl⟩ := h g
  induction q using QuotientGroup.induction_on with
  | H e => exact ⟨e, rfl⟩

/-- A coset `QuotientGroup.mk x` belongs to `(PaperLib.MonoidHom.quotientExtensionProj φ hW).ker`
if and only if `x ∈ φ.ker`. -/
theorem mk_mem_ker_quotientExtensionProj_iff (φ : E →* G) {W : Set E} (hW : W ⊆ φ.ker) (x : E) :
    (QuotientGroup.mk x : E ⧸ _root_.Subgroup.normalClosure W) ∈
        (quotientExtensionProj φ hW).ker ↔ x ∈ φ.ker := by
  rw [_root_.MonoidHom.mem_ker, quotientExtensionProj_mk, _root_.MonoidHom.mem_ker]

/-- The kernel of `PaperLib.MonoidHom.quotientExtensionProj φ hW` equals the image of `φ.ker` under
the canonical projection `QuotientGroup.mk' (Subgroup.normalClosure W)`. -/
theorem ker_quotientExtensionProj_eq_map (φ : E →* G) {W : Set E} (hW : W ⊆ φ.ker) :
    (quotientExtensionProj φ hW).ker =
      φ.ker.map (QuotientGroup.mk' (_root_.Subgroup.normalClosure W)) :=
  QuotientGroup.ker_lift (_root_.Subgroup.normalClosure W) φ
    (_root_.Subgroup.normalClosure_le_normal hW)

/-- For `W ⊆ φ.ker`, restricting the projection `E →* E ⧸ Subgroup.normalClosure W` to `φ.ker`
induces a canonical group isomorphism from `φ.ker ⧸ (Subgroup.normalClosure W).subgroupOf φ.ker`
onto `(PaperLib.MonoidHom.quotientExtensionProj φ hW).ker`. -/
noncomputable def quotientKerMulEquiv (φ : E →* G) {W : Set E} (hW : W ⊆ φ.ker) :
    (φ.ker ⧸ (_root_.Subgroup.normalClosure W).subgroupOf φ.ker) ≃*
      (quotientExtensionProj φ hW).ker := by
  let f : φ.ker →* (quotientExtensionProj φ hW).ker :=
    ((QuotientGroup.mk' (_root_.Subgroup.normalClosure W)).domRestrict φ.ker).codRestrict
      (quotientExtensionProj φ hW).ker fun x ↦
        (mk_mem_ker_quotientExtensionProj_iff φ hW x).mpr x.2
  have hker : f.ker = (_root_.Subgroup.normalClosure W).subgroupOf φ.ker := by
    ext x
    rw [_root_.MonoidHom.mem_ker, Subtype.ext_iff]
    change (QuotientGroup.mk (x : E) : E ⧸ _root_.Subgroup.normalClosure W) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff, _root_.Subgroup.mem_subgroupOf]
  have hsurj : Function.Surjective f := by
    rintro ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with
    | H e => exact ⟨⟨e, (mk_mem_ker_quotientExtensionProj_iff φ hW e).mp hq⟩, rfl⟩
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)

/-- The underlying coset of `PaperLib.MonoidHom.quotientKerMulEquiv` on `QuotientGroup.mk x`
(`x : φ.ker`) is `QuotientGroup.mk (x : E)`. -/
@[simp, grind =]
theorem coe_quotientKerMulEquiv_mk (φ : E →* G) {W : Set E} (hW : W ⊆ φ.ker) (x : φ.ker) :
    (quotientKerMulEquiv φ hW (QuotientGroup.mk x) : E ⧸ _root_.Subgroup.normalClosure W) =
      QuotientGroup.mk (x : E) := by rfl

/-- Evaluating `(PaperLib.MonoidHom.quotientKerMulEquiv φ hW).symm` on the coset of `x : φ.ker`
yields `QuotientGroup.mk x`. -/
@[simp, grind =]
theorem quotientKerMulEquiv_symm_mk (φ : E →* G) {W : Set E} (hW : W ⊆ φ.ker) (x : φ.ker)
    {hx : (QuotientGroup.mk (x : E) : E ⧸ _root_.Subgroup.normalClosure W) ∈
      (quotientExtensionProj φ hW).ker} :
    (quotientKerMulEquiv φ hW).symm ⟨QuotientGroup.mk (x : E), hx⟩ = QuotientGroup.mk x := by
  apply (MulEquiv.symm_apply_eq _).mpr
  ext
  exact (coe_quotientKerMulEquiv_mk φ hW x).symm

end MonoidHom

namespace QuotientGroup

/-- For any group `N` and normal subgroup `K ◁ N`, the quotient `N ⧸ (K ⊔ commutator N)` has
commutative multiplication. -/
theorem instIsMulCommutativeSupCommutator {N : Type*} [Group N] (K : _root_.Subgroup N)
    [K.Normal] : IsMulCommutative (N ⧸ (K ⊔ commutator N)) :=
  _root_.Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_sup_right

scoped[PaperLib.QuotientGroup] attribute [instance]
  PaperLib.QuotientGroup.instIsMulCommutativeSupCommutator

end QuotientGroup

namespace Abelianization

section RelationModule

open scoped PaperLib.QuotientGroup

variable {N : Type*} [Group N] (K : _root_.Subgroup N) [K.Normal]

/-- The canonical forward homomorphism `Group.Abelianization (N ⧸ K) →* N ⧸ (K ⊔ commutator N)` of
the relation module isomorphism, factoring `N →* N ⧸ (K ⊔ commutator N)` through `N ⧸ K` and its
abelianization. -/
def quotientToMod : Group.Abelianization (N ⧸ K) →* N ⧸ (K ⊔ commutator N) :=
  Group.Abelianization.lift <|
    _root_.QuotientGroup.lift K (_root_.QuotientGroup.mk' (K ⊔ commutator N)) <| by
      rw [_root_.QuotientGroup.ker_mk']
      exact le_sup_left

/-- Evaluating `PaperLib.Abelianization.quotientToMod K` on `of (QuotientGroup.mk x)` yields the
coset `QuotientGroup.mk x` in `N ⧸ (K ⊔ commutator N)`. -/
@[simp, grind =]
theorem quotientToMod_of_mk (x : N) :
    quotientToMod K (Group.Abelianization.of (_root_.QuotientGroup.mk x)) =
      _root_.QuotientGroup.mk x := by rfl

/-- The canonical inverse homomorphism `N ⧸ (K ⊔ commutator N) →* Group.Abelianization (N ⧸ K)` of
the relation module isomorphism, induced by the composite
`N →* N ⧸ K →* Group.Abelianization (N ⧸ K)`. -/
def modToQuotient : N ⧸ (K ⊔ commutator N) →* Group.Abelianization (N ⧸ K) :=
  _root_.QuotientGroup.lift (K ⊔ commutator N)
    (Group.Abelianization.of.comp (_root_.QuotientGroup.mk' K)) <|
    sup_le
      (fun x hx ↦ by simp [(_root_.QuotientGroup.eq_one_iff x).mpr hx])
      (Group.Abelianization.commutator_le_ker
        (Group.Abelianization.of.comp (_root_.QuotientGroup.mk' K)))

/-- Evaluating `PaperLib.Abelianization.modToQuotient K` on `QuotientGroup.mk x` yields
`of (QuotientGroup.mk x)`. -/
@[simp, grind =]
theorem modToQuotient_mk (x : N) :
    modToQuotient K (_root_.QuotientGroup.mk x) =
      Group.Abelianization.of (_root_.QuotientGroup.mk x) := by rfl

/-- `PaperLib.Abelianization.modToQuotient K` is a left inverse to
`PaperLib.Abelianization.quotientToMod K`. -/
@[simp]
theorem modToQuotient_comp_quotientToMod :
    (modToQuotient K).comp (quotientToMod K) =
      _root_.MonoidHom.id (Group.Abelianization (N ⧸ K)) := by
  apply Group.Abelianization.hom_ext
  ext x
  rfl

/-- `PaperLib.Abelianization.quotientToMod K` is a left inverse to
`PaperLib.Abelianization.modToQuotient K`. -/
@[simp]
theorem quotientToMod_comp_modToQuotient :
    (quotientToMod K).comp (modToQuotient K) = _root_.MonoidHom.id (N ⧸ (K ⊔ commutator N)) := by
  ext x
  rfl

/-- **Relation module isomorphism**: for any group `N` and normal subgroup `K ◁ N`, the
abelianization `Group.Abelianization (N ⧸ K)` is canonically isomorphic to
`N ⧸ (K ⊔ commutator N)`. -/
def quotientMulEquiv : Group.Abelianization (N ⧸ K) ≃* N ⧸ (K ⊔ commutator N) :=
  _root_.MonoidHom.toMulEquiv (quotientToMod K) (modToQuotient K)
    (modToQuotient_comp_quotientToMod K) (quotientToMod_comp_modToQuotient K)

/-- Evaluating `PaperLib.Abelianization.quotientMulEquiv K` on `of (QuotientGroup.mk x)` yields
`QuotientGroup.mk x`. -/
@[simp, grind =]
theorem quotientMulEquiv_of_mk (x : N) :
    quotientMulEquiv K (Group.Abelianization.of (_root_.QuotientGroup.mk x)) =
      _root_.QuotientGroup.mk x := by
  rfl

/-- Evaluating `(PaperLib.Abelianization.quotientMulEquiv K).symm` on `QuotientGroup.mk x` yields
`of (QuotientGroup.mk x)`. -/
@[simp, grind =]
theorem quotientMulEquiv_symm_mk (x : N) :
    (quotientMulEquiv K).symm (_root_.QuotientGroup.mk x) =
      Group.Abelianization.of (_root_.QuotientGroup.mk x) := by rfl

/-- For any normal subgroup `K ◁ N`, the abelianization `Group.Abelianization (N ⧸ K)` is trivial
if and only if `K ⊔ commutator N = ⊤`. -/
theorem subsingleton_quotient_iff_sup_commutator_eq_top :
    Subsingleton (Group.Abelianization (N ⧸ K)) ↔ K ⊔ commutator N = ⊤ :=
  (quotientMulEquiv K).toEquiv.subsingleton_congr.trans _root_.QuotientGroup.subsingleton_iff

/-- For any normal subgroup `K ◁ N`, the abelianization `Group.Abelianization (N ⧸ K)` is
nontrivial if and only if `K ⊔ commutator N ≠ ⊤`. -/
theorem nontrivial_quotient_iff_sup_commutator_ne_top :
    Nontrivial (Group.Abelianization (N ⧸ K)) ↔ K ⊔ commutator N ≠ ⊤ :=
  (quotientMulEquiv K).toEquiv.nontrivial_congr.trans _root_.QuotientGroup.nontrivial_iff

end RelationModule

end Abelianization

end PaperLib

end
