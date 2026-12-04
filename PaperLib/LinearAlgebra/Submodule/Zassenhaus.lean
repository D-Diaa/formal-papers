/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Subquotients and the Zassenhaus Butterfly Isomorphism

For any pair `(P, Q)` of submodules of an `R`-module `M`, the relative subquotient of `P` modulo
`Q` is modeled directly on Mathlib's canonical quotient `P ⧸ Q.submoduleOf P`, i.e. the quotient of
`P` by `P ⊓ Q` viewed inside `P`. We provide functoriality of relative subquotients under
compatible linear maps, identify the disjoint and trivial cases, and establish the Zassenhaus
projection isomorphism onto the common intersection quotient together with the symmetric Zassenhaus
butterfly isomorphism. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Submodule.subquotientMap`: functorial linear map
  `(P₁ ⧸ Q₁.submoduleOf P₁) →ₗ[R] (P₂ ⧸ Q₂.submoduleOf P₂)` induced by `f : M →ₗ[R] N` when
  `P₁.map f ≤ P₂` and `Q₁.map f ≤ Q₂`.
* `PaperLib.Submodule.subquotientEquivOfDisjoint`: canonical linear equivalence
  `(P ⧸ Q.submoduleOf P) ≃ₗ[R] P` when `Disjoint P Q` (and `PaperLib.Submodule.subquotientBotEquiv`
  for `Q = ⊥`).
* `PaperLib.Submodule.zassenhausLeftEquiv`: canonical linear isomorphism
  `((A' ⊔ A ⊓ B) ⧸ (A' ⊔ A ⊓ B').submoduleOf (A' ⊔ A ⊓ B)) ≃ₗ[R]
  ((A ⊓ B) ⧸ (A' ⊓ B ⊔ A ⊓ B').submoduleOf (A ⊓ B))` for `B' ≤ B`.
* `PaperLib.Submodule.zassenhausEquiv`: the Zassenhaus butterfly linear isomorphism
  `((A' ⊔ A ⊓ B) ⧸ (A' ⊔ A ⊓ B').submoduleOf (A' ⊔ A ⊓ B)) ≃ₗ[R]
  ((B' ⊔ B ⊓ A) ⧸ (B' ⊔ B ⊓ A').submoduleOf (B' ⊔ B ⊓ A))` for `A' ≤ A` and `B' ≤ B`.

## Main results

* `PaperLib.Submodule.subquotientMap_mk`, `PaperLib.Submodule.subquotientMap_id`,
  `PaperLib.Submodule.subquotientMap_comp`: representative formula and functoriality laws for
  `PaperLib.Submodule.subquotientMap`.
* `PaperLib.Submodule.zassenhausLeftEquiv_mk_add`,
  `PaperLib.Submodule.zassenhausLeftEquiv_symm_mk`,
  `PaperLib.Submodule.zassenhausLeftEquiv_mk_of_mem`,
  `PaperLib.Submodule.eq_zassenhausLeftEquiv_of_mk_add`: action and uniqueness characterization for
  the Zassenhaus projection.
* `PaperLib.Submodule.zassenhausEquiv_mk_add`, `PaperLib.Submodule.zassenhausEquiv_mk_of_mem`,
  `PaperLib.Submodule.zassenhausEquiv_symm`,
  `PaperLib.Submodule.exists_nontrivial_zassenhausEquiv_int_prod`: representative formulas,
  symmetry `(zassenhausEquiv hA hB).symm = zassenhausEquiv hB hA`, and nontriviality over `ℤ × ℤ`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. I, §4
  & Ch. II, §1, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. I, §3 & Ch.
  III, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

submodule, subquotient, Zassenhaus, butterfly lemma
-/

public section

open Submodule

namespace PaperLib.Submodule

section SubquotientMap

variable {R M N L : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]

/-- A linear map `f : M →ₗ[R] N` sending `P₁` into `P₂` and `Q₁` into `Q₂` induces a canonical
linear map between the relative subquotients `P₁ ⧸ Q₁.submoduleOf P₁` and
`P₂ ⧸ Q₂.submoduleOf P₂`. -/
def subquotientMap {P₁ Q₁ : Submodule R M} {P₂ Q₂ : Submodule R N} (f : M →ₗ[R] N)
    (hP : P₁.map f ≤ P₂) (hQ : Q₁.map f ≤ Q₂) :
    (P₁ ⧸ Q₁.submoduleOf P₁) →ₗ[R] (P₂ ⧸ Q₂.submoduleOf P₂) :=
  (Q₁.submoduleOf P₁).mapQ (Q₂.submoduleOf P₂)
    ((f.comp P₁.subtype).codRestrict P₂ fun x ↦ hP (mem_map_of_mem x.2))
    fun _ hx ↦ hQ (mem_map_of_mem hx)

/-- `PaperLib.Submodule.subquotientMap` sends a quotient representative `Submodule.Quotient.mk x`
(`x : P₁`) to the quotient class of `f x` in `P₂ ⧸ Q₂.submoduleOf P₂`. -/
@[simp, grind =]
theorem subquotientMap_mk {P₁ Q₁ : Submodule R M} {P₂ Q₂ : Submodule R N} (f : M →ₗ[R] N)
    (hP : P₁.map f ≤ P₂) (hQ : Q₁.map f ≤ Q₂) (x : P₁) :
    subquotientMap f hP hQ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨f x, hP (mem_map_of_mem x.2)⟩ := by
  rfl

/-- Functoriality of `PaperLib.Submodule.subquotientMap` on the identity linear map. -/
@[simp, grind =]
theorem subquotientMap_id (P Q : Submodule R M)
    (hP : P.map LinearMap.id ≤ P := by simp) (hQ : Q.map LinearMap.id ≤ Q := by simp) :
    subquotientMap LinearMap.id hP hQ = LinearMap.id := by
  ext ⟨x, hx⟩
  rfl

/-- Functoriality of `PaperLib.Submodule.subquotientMap` under composition of compatible linear
maps. -/
theorem subquotientMap_comp {P₁ Q₁ : Submodule R M} {P₂ Q₂ : Submodule R N}
    {P₃ Q₃ : Submodule R L} (f : M →ₗ[R] N) (g : N →ₗ[R] L)
    (hPf : P₁.map f ≤ P₂) (hQf : Q₁.map f ≤ Q₂)
    (hPg : P₂.map g ≤ P₃) (hQg : Q₂.map g ≤ Q₃)
    (hPgf : P₁.map (g.comp f) ≤ P₃ :=
      (Submodule.map_comp f g P₁).symm ▸ (Submodule.map_mono hPf).trans hPg)
    (hQgf : Q₁.map (g.comp f) ≤ Q₃ :=
      (Submodule.map_comp f g Q₁).symm ▸ (Submodule.map_mono hQf).trans hQg) :
    subquotientMap (g.comp f) hPgf hQgf =
      (subquotientMap g hPg hQg).comp (subquotientMap f hPf hQf) := by
  ext ⟨x, hx⟩
  rfl

/-- When `P` and `Q` are disjoint submodules, the relative subquotient `P ⧸ Q.submoduleOf P` is
canonically isomorphic to `P`. -/
def subquotientEquivOfDisjoint {P Q : Submodule R M} (h : Disjoint P Q) :
    (P ⧸ Q.submoduleOf P) ≃ₗ[R] P :=
  (Q.submoduleOf P).quotEquivOfEqBot (disjoint_iff_comap_eq_bot.mp h)

/-- `PaperLib.Submodule.subquotientEquivOfDisjoint` sends the quotient class of `x : P` to
`x`. -/
@[simp, grind =]
theorem subquotientEquivOfDisjoint_mk {P Q : Submodule R M} (h : Disjoint P Q) (x : P) :
    subquotientEquivOfDisjoint h (Submodule.Quotient.mk x) = x := by
  rfl

/-- The inverse of `PaperLib.Submodule.subquotientEquivOfDisjoint` sends `x : P` to its quotient
class. -/
@[simp, grind =]
theorem subquotientEquivOfDisjoint_symm_apply {P Q : Submodule R M} (h : Disjoint P Q) (x : P) :
    (subquotientEquivOfDisjoint h).symm x = Submodule.Quotient.mk x := by
  rfl

/-- The relative subquotient `P ⧸ (⊥ : Submodule R M).submoduleOf P` modulo `⊥` is canonically
isomorphic to `P`. -/
def subquotientBotEquiv (P : Submodule R M) :
    (P ⧸ (⊥ : Submodule R M).submoduleOf P) ≃ₗ[R] P :=
  subquotientEquivOfDisjoint disjoint_bot_right

/-- `PaperLib.Submodule.subquotientBotEquiv` sends the quotient class of `x : P` to `x`. -/
@[simp, grind =]
theorem subquotientBotEquiv_mk (P : Submodule R M) (x : P) :
    subquotientBotEquiv P (Submodule.Quotient.mk x) = x := by
  rfl

/-- The inverse of `PaperLib.Submodule.subquotientBotEquiv` sends `x : P` to its quotient
class. -/
@[simp, grind =]
theorem subquotientBotEquiv_symm_apply (P : Submodule R M) (x : P) :
    (subquotientBotEquiv P).symm x = Submodule.Quotient.mk x := by
  rfl

end SubquotientMap

section Zassenhaus

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private def zassenhausProjMap (A' A B' B : Submodule R M) :
    (A ⊓ B : Submodule R M) →ₗ[R]
      (A' ⊔ A ⊓ B : Submodule R M) ⧸ (A' ⊔ A ⊓ B').submoduleOf (A' ⊔ A ⊓ B) :=
  ((A' ⊔ A ⊓ B').submoduleOf (A' ⊔ A ⊓ B)).mkQ ∘ₗ
    inclusion (le_sup_right : A ⊓ B ≤ A' ⊔ A ⊓ B)

private theorem zassenhausProjMap_surjective (A' A B' B : Submodule R M) :
    Function.Surjective (zassenhausProjMap A' A B' B) := by
  intro q
  refine Submodule.Quotient.induction_on _ q fun ⟨u, hu⟩ ↦ ?_
  obtain ⟨a', ha', x, hx, rfl⟩ := mem_sup.mp hu
  refine ⟨⟨x, hx⟩, ?_⟩
  rw [zassenhausProjMap, LinearMap.comp_apply, mkQ_apply, Submodule.Quotient.eq]
  simp only [submoduleOf, mem_comap, map_sub, coe_subtype, inclusion_apply]
  rw [sub_add_cancel_right]
  exact mem_sup_left (neg_mem ha')

private theorem ker_zassenhausProjMap (A' A : Submodule R M) {B' B : Submodule R M}
    (hB : B' ≤ B) :
    LinearMap.ker (zassenhausProjMap A' A B' B) =
      (A' ⊓ B ⊔ A ⊓ B').submoduleOf (A ⊓ B) := by
  rw [zassenhausProjMap, LinearMap.ker_comp, ker_mkQ]
  ext ⟨x, hx⟩
  simp only [submoduleOf, mem_comap, coe_subtype, inclusion_apply]
  constructor
  · intro hxK
    obtain ⟨a', ha', y, hy, hxy⟩ := mem_sup.mp hxK
    have ha'B : a' ∈ B := by
      rw [← add_sub_cancel_right a' y, hxy]
      exact sub_mem hx.2 (hB hy.2)
    exact mem_sup.mpr ⟨a', ⟨ha', ha'B⟩, y, hy, hxy⟩
  · exact fun hxD ↦ (sup_le_sup (inf_le_left : A' ⊓ B ≤ A') le_rfl) hxD

/-- **Zassenhaus projection onto the common quotient**: for submodules `A', A, B', B` of `M` with
`B' ≤ B`, the subquotient `(A' + A ∩ B) / (A' + A ∩ B')` is canonically linearly isomorphic to
`(A ∩ B) / ((A' ∩ B + A ∩ B') ∩ (A ∩ B))` (which equals `(A ∩ B) / (A' ∩ B + A ∩ B')` whenever
`A' ≤ A`). -/
noncomputable def zassenhausLeftEquiv (A' A : Submodule R M) {B' B : Submodule R M}
    (hB : B' ≤ B) :
    ((A' ⊔ A ⊓ B : Submodule R M) ⧸ (A' ⊔ A ⊓ B').submoduleOf (A' ⊔ A ⊓ B)) ≃ₗ[R]
      ((A ⊓ B : Submodule R M) ⧸ (A' ⊓ B ⊔ A ⊓ B').submoduleOf (A ⊓ B)) :=
  ((zassenhausProjMap A' A B' B).quotKerEquivOfSurjective
    (zassenhausProjMap_surjective A' A B' B)).symm.trans
    (quotEquivOfEq _ _ (ker_zassenhausProjMap A' A hB))

/-- The inverse of `PaperLib.Submodule.zassenhausLeftEquiv` sends the class of `x ∈ A ⊓ B` to the
class of `x` in `(A' ⊔ A ⊓ B) ⧸ (A' ⊔ A ⊓ B')`. -/
@[simp, grind =]
theorem zassenhausLeftEquiv_symm_mk (A' : Submodule R M) {A B' B : Submodule R M} (hB : B' ≤ B)
    (x : (A ⊓ B : Submodule R M)) :
    (zassenhausLeftEquiv A' A hB).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x, mem_sup_right x.2⟩ := by
  rw [zassenhausLeftEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  have hq :
      (quotEquivOfEq _ _ (ker_zassenhausProjMap A' A hB)).symm (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq _).2 (quotEquivOfEq_mk _ _ (ker_zassenhausProjMap A' A hB) x)
  rw [hq]
  rfl

/-- `PaperLib.Submodule.zassenhausLeftEquiv` sends the class of `a' + x` (with `a' ∈ A'` and
`x ∈ A ⊓ B`) to the class of `x` modulo `(A' ⊓ B ⊔ A ⊓ B').submoduleOf (A ⊓ B)`. -/
@[simp]
theorem zassenhausLeftEquiv_mk_add {A' A B' B : Submodule R M} (hB : B' ≤ B)
    {a' x : M} (ha' : a' ∈ A') (hx : x ∈ A ⊓ B)
    (hax : a' + x ∈ A' ⊔ A ⊓ B := add_mem_sup ha' hx) :
    zassenhausLeftEquiv A' A hB (Submodule.Quotient.mk ⟨a' + x, hax⟩) =
      Submodule.Quotient.mk ⟨x, hx⟩ := by
  apply (zassenhausLeftEquiv A' A hB).symm.injective
  rw [LinearEquiv.symm_apply_apply, zassenhausLeftEquiv_symm_mk, Submodule.Quotient.eq]
  simp only [submoduleOf, mem_comap, map_sub, coe_subtype]
  rw [add_sub_cancel_right]
  exact mem_sup_left ha'

/-- `PaperLib.Submodule.zassenhausLeftEquiv` sends the class of `x ∈ A ⊓ B` to the class of
`x`. -/
@[simp]
theorem zassenhausLeftEquiv_mk_of_mem (A' : Submodule R M) {A B' B : Submodule R M} (hB : B' ≤ B)
    {x : M} (hx : x ∈ A ⊓ B) (hxU : x ∈ A' ⊔ A ⊓ B := mem_sup_right hx) :
    zassenhausLeftEquiv A' A hB (Submodule.Quotient.mk ⟨x, hxU⟩) =
      Submodule.Quotient.mk ⟨x, hx⟩ := by
  have h0 := zassenhausLeftEquiv_mk_add hB (zero_mem A') hx
    (by simpa only [zero_add] using hxU)
  simpa only [zero_add] using h0

/-- Uniqueness of the Zassenhaus projection: any linear map out of
`(A' ⊔ A ⊓ B) ⧸ (A' ⊔ A ⊓ B').submoduleOf (A' ⊔ A ⊓ B)` sending the class of `a' + x`
(`a' ∈ A'`, `x ∈ A ⊓ B`) to the class of `x` coincides with
`PaperLib.Submodule.zassenhausLeftEquiv`. -/
theorem eq_zassenhausLeftEquiv_of_mk_add {A' A B' B : Submodule R M} (hB : B' ≤ B)
    (f : ((A' ⊔ A ⊓ B : Submodule R M) ⧸ (A' ⊔ A ⊓ B').submoduleOf (A' ⊔ A ⊓ B)) →ₗ[R]
      ((A ⊓ B : Submodule R M) ⧸ (A' ⊓ B ⊔ A ⊓ B').submoduleOf (A ⊓ B)))
    (hf : ∀ a' (ha' : a' ∈ A') x (hx : x ∈ A ⊓ B),
      f (Submodule.Quotient.mk ⟨a' + x, add_mem_sup ha' hx⟩) = Submodule.Quotient.mk ⟨x, hx⟩) :
    f = (zassenhausLeftEquiv A' A hB).toLinearMap := by
  ext ⟨u, hu⟩
  obtain ⟨a', ha', x, hx, rfl⟩ := mem_sup.mp hu
  simpa only [mkQ_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
    (hf a' ha' x hx).trans (zassenhausLeftEquiv_mk_add hB ha' hx).symm

private def zassenhausMidEquiv (A' A B' B : Submodule R M) :
    ((A ⊓ B : Submodule R M) ⧸ (A' ⊓ B ⊔ A ⊓ B').submoduleOf (A ⊓ B)) ≃ₗ[R]
      ((B ⊓ A : Submodule R M) ⧸ (B' ⊓ A ⊔ B ⊓ A').submoduleOf (B ⊓ A)) :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq (A ⊓ B) (B ⊓ A) (inf_comm A B)) <| by
    ext ⟨x, hx⟩
    simp only [mem_map_equiv, submoduleOf, mem_comap, coe_subtype]
    have hD : A' ⊓ B ⊔ A ⊓ B' = B' ⊓ A ⊔ B ⊓ A' := by ac_rfl
    change x ∈ A' ⊓ B ⊔ A ⊓ B' ↔ x ∈ B' ⊓ A ⊔ B ⊓ A'
    rw [hD]

@[simp]
private theorem zassenhausMidEquiv_mk (A' A B' B : Submodule R M) {x : M} (hx : x ∈ A ⊓ B) :
    zassenhausMidEquiv A' A B' B (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨x, inf_comm A B ▸ hx⟩ :=
  rfl

/-- **Zassenhaus butterfly lemma**: given submodules `A', A, B', B` of `M` with `A' ≤ A` and
`B' ≤ B`, there is a canonical linear isomorphism between `(A' + A ∩ B) / (A' + A ∩ B')` and
`(B' + B ∩ A) / (B' + B ∩ A')`. -/
noncomputable def zassenhausEquiv {A' A B' B : Submodule R M} (hA : A' ≤ A) (hB : B' ≤ B) :
    ((A' ⊔ A ⊓ B : Submodule R M) ⧸ (A' ⊔ A ⊓ B').submoduleOf (A' ⊔ A ⊓ B)) ≃ₗ[R]
      ((B' ⊔ B ⊓ A : Submodule R M) ⧸ (B' ⊔ B ⊓ A').submoduleOf (B' ⊔ B ⊓ A)) :=
  (zassenhausLeftEquiv A' A hB).trans <|
    (zassenhausMidEquiv A' A B' B).trans
      (zassenhausLeftEquiv B' B hA).symm

/-- On representatives `a' + x` with `a' ∈ A'` and `x ∈ A ⊓ B`, the Zassenhaus butterfly
isomorphism agrees with `b' + x` modulo `B' ⊔ B ⊓ A'` for any `b' ∈ B'`. -/
theorem zassenhausEquiv_mk_add {A' A B' B : Submodule R M} (hA : A' ≤ A) (hB : B' ≤ B)
    {a' b' x : M} (ha' : a' ∈ A') (hb' : b' ∈ B') (hx : x ∈ A ⊓ B)
    (hax : a' + x ∈ A' ⊔ A ⊓ B := add_mem_sup ha' hx)
    (hbx : b' + x ∈ B' ⊔ B ⊓ A := add_mem_sup hb' (mem_inf.mpr ⟨hx.2, hx.1⟩)) :
    zassenhausEquiv hA hB (Submodule.Quotient.mk ⟨a' + x, hax⟩) =
      Submodule.Quotient.mk ⟨b' + x, hbx⟩ := by
  simp only [zassenhausEquiv, LinearEquiv.trans_apply, zassenhausLeftEquiv_mk_add hB ha' hx hax,
    zassenhausMidEquiv_mk, zassenhausLeftEquiv_symm_mk]
  rw [Submodule.Quotient.eq]
  simp only [submoduleOf, mem_comap, map_sub, coe_subtype]
  rw [sub_add_cancel_right]
  exact mem_sup_left (neg_mem hb')

/-- On representatives `x ∈ A ⊓ B`, the Zassenhaus butterfly isomorphism sends the class of `x`
to the class of `x`. -/
@[simp]
theorem zassenhausEquiv_mk_of_mem {A' A B' B : Submodule R M} (hA : A' ≤ A) (hB : B' ≤ B)
    {x : M} (hx : x ∈ A ⊓ B)
    (hxL : x ∈ A' ⊔ A ⊓ B := mem_sup_right hx) :
    zassenhausEquiv hA hB (Submodule.Quotient.mk ⟨x, hxL⟩) =
      Submodule.Quotient.mk ⟨x, mem_sup_right (mem_inf.mpr ⟨hx.2, hx.1⟩)⟩ := by
  have h0 := zassenhausEquiv_mk_add hA hB (zero_mem A') (zero_mem B') hx
    (by simpa only [zero_add] using hxL)
    (by simpa only [zero_add] using mem_sup_right (mem_inf.mpr ⟨hx.2, hx.1⟩))
  simpa only [zero_add] using h0

/-- The inverse of the Zassenhaus butterfly isomorphism for `(A', A, B', B)` is the Zassenhaus
butterfly isomorphism for `(B', B, A', A)`. -/
@[simp, grind =]
theorem zassenhausEquiv_symm {A' A B' B : Submodule R M} (hA : A' ≤ A) (hB : B' ≤ B) :
    (zassenhausEquiv hA hB).symm = zassenhausEquiv hB hA := by
  ext q
  refine Submodule.Quotient.induction_on _ q fun ⟨u, hu⟩ ↦ ?_
  obtain ⟨b', hb', x, hx, rfl⟩ := mem_sup.mp hu
  apply (zassenhausEquiv hA hB).injective
  rw [LinearEquiv.apply_symm_apply]
  have hxAB : x ∈ A ⊓ B := ⟨hx.2, hx.1⟩
  have hrhs : zassenhausEquiv hB hA (Submodule.Quotient.mk ⟨b' + x, hu⟩) =
      Submodule.Quotient.mk ⟨x, mem_sup_right hxAB⟩ := by
    have h0 := zassenhausEquiv_mk_add hB hA hb' (zero_mem A') hx hu
      (by simpa only [zero_add] using (mem_sup_right hxAB : x ∈ A' ⊔ A ⊓ B))
    simpa only [zero_add] using h0
  rw [hrhs]
  symm
  have hlhs := zassenhausEquiv_mk_add hA hB (zero_mem A') hb' hxAB
    (by simpa only [zero_add] using (mem_sup_right hxAB : x ∈ A' ⊔ A ⊓ B)) hu
  simpa only [zero_add] using hlhs

/-- Existence of a nontrivial Zassenhaus butterfly isomorphism over `ℤ × ℤ`: there exist
submodules `A' ≤ A` and `B' ≤ B` of `ℤ × ℤ` and an element `u ∈ A' ⊔ A ⊓ B` whose image under
`PaperLib.Submodule.zassenhausEquiv hA hB` is nonzero (realized by `A' = ℤ × {0} ≤ A = ⊤` and
`B' = ⊥ ≤ B = {0} × ℤ` at `u = (1, 0) + (0, 1)`). -/
theorem exists_nontrivial_zassenhausEquiv_int_prod :
    ∃ (A' A B' B : Submodule ℤ (ℤ × ℤ)) (hA : A' ≤ A) (hB : B' ≤ B)
      (u : (A' ⊔ A ⊓ B : Submodule ℤ (ℤ × ℤ))),
      zassenhausEquiv hA hB (Submodule.Quotient.mk u) ≠ 0 := by
  let A' : Submodule ℤ (ℤ × ℤ) := LinearMap.ker (LinearMap.snd ℤ ℤ ℤ)
  let A : Submodule ℤ (ℤ × ℤ) := ⊤
  let B' : Submodule ℤ (ℤ × ℤ) := ⊥
  let B : Submodule ℤ (ℤ × ℤ) := LinearMap.ker (LinearMap.fst ℤ ℤ ℤ)
  have hA : A' ≤ A := le_top
  have hB : B' ≤ B := bot_le
  have ha' : ((1 : ℤ), (0 : ℤ)) ∈ A' := rfl
  have hx : ((0 : ℤ), (1 : ℤ)) ∈ A ⊓ B := ⟨trivial, rfl⟩
  refine ⟨A', A, B', B, hA, hB, ⟨(1, 0) + (0, 1), add_mem_sup ha' hx⟩, ?_⟩
  rw [zassenhausEquiv_mk_add hA hB ha' (zero_mem B') hx]
  intro hzero
  rw [Submodule.Quotient.mk_eq_zero] at hzero
  change ((0, 1) : ℤ × ℤ) ∈ B' ⊔ B ⊓ A' at hzero
  have hbot : B' ⊔ B ⊓ A' = ⊥ := by
    rw [eq_bot_iff]
    refine sup_le bot_le fun p hp ↦ ?_
    exact Prod.ext hp.1 hp.2
  rw [hbot, mem_bot] at hzero
  exact one_ne_zero (congrArg Prod.snd hzero)

end Zassenhaus

end PaperLib.Submodule
