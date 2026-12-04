/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Submodule.CauchyRiemannSubspace

import PaperLib.LinearAlgebra.Grassmannian.TotallyRealExtension
import TauCeti.Geometry.Symplectic.Finrank

/-!
# Cauchy--Riemann Edge Subquotient Reduction, Codimension Balance, and Real Hyperplane Genericity

Building directly on `PaperLib.Submodule.complexCore` (`H_J(M) := M ⊓ M.map J`),
`PaperLib.Submodule.complexHull` (`S_J(M) := M ⊔ M.map J`), `PaperLib.Submodule.IsGenericSubspace`,
and `TauCeti.IsTotallyReal` from `PaperLib.LinearAlgebra.Submodule.CauchyRiemannSubspace`, together
with the division-ring modular rank identity
`PaperLib.Submodule.finrank_complexCore_add_finrank_complexHull` from
`PaperLib.LinearAlgebra.Grassmannian.TotallyRealExtension`, this module develops the Cauchy--Riemann
subquotient and codimension theory of submodules relative to `J : E →ₗ[R] E`:

1. **Product, surjectivity, and intertwining transport**: product splitting of `complexCore` and
   `complexHull`, `PaperLib.Submodule.complexCore_top_of_surjective`,
   `PaperLib.Submodule.complexCore_le_complexHull`, and transport of `complexCore`, `complexHull`,
   and `TauCeti.IsTotallyReal` under intertwining `R`-linear equivalences.
2. **Preimage symmetry and `J`-invariant submodule obstruction**: under `J ∘ₗ J = -LinearMap.id`,
   `M.map J = M.comap J`, `complexCore J M = M ⊓ M.comap J`, and `TauCeti.IsTotallyReal J M` is
   equivalent to vanishing of every `J`-invariant submodule contained in `M`.
3. **Cauchy--Riemann edge subquotient reduction**: passing to the subquotient
   `crEdgeQuotient J M := (complexHull J M) ⧸ (complexCore J M).submoduleOf (complexHull J M)`
   kills all complex tangencies: `J` descends to `crEdgeEnd J M hJ` satisfying
   `(crEdgeEnd J M hJ) ∘ₗ (crEdgeEnd J M hJ) = -LinearMap.id`, the image `crEdgeSubmodule J M` of
   `M` is maximal totally real for `crEdgeEnd J M hJ`, and Mathlib's second isomorphism theorem
   yields canonical linear equivalences `M / H_J(M) ≃ₗ[R] S_J(M) / J(M)`,
   `J(M) / H_J(M) ≃ₗ[R] S_J(M) / M`, and `M / H_J(M) ≃ₗ[R] crEdgeSubmodule J M`.
4. **Cauchy--Riemann codimension balance and real hyperplane genericity**: over a division ring in
   finite dimension, `finrank R (crEdgeQuotient J M) = 2 * finrank R (crEdgeSubmodule J M)` is
   even, `finrank R (complexCore J M) + 2 * (finrank R E - finrank R M) = finrank R E +
   (finrank R E - finrank R (complexHull J M))`, any subspace of dimension exceeding half the
   ambient dimension has nontrivial complex core and fails to be totally real, and over `ℝ` every
   real hyperplane is `J`-generic with codimension-two complex core.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Submodule.crEdgeQuotient`, `PaperLib.Submodule.crEdgeEnd`,
  `PaperLib.Submodule.crEdgeSubmodule`: Cauchy--Riemann edge subquotient `S_J(M) / H_J(M)`,
  descended endomorphism, and edge image submodule `M / H_J(M)`.
* `PaperLib.Submodule.crQuotientEquivSupQuotientMap`,
  `PaperLib.Submodule.crMapQuotientEquivSupQuotient`,
  `PaperLib.Submodule.crQuotientEquivEdgeSubmodule`: second-isomorphism linear equivalences
  identifying `M / H_J(M) ≃ₗ[R] S_J(M) / J(M)`, `J(M) / H_J(M) ≃ₗ[R] S_J(M) / M`, and
  `M / H_J(M) ≃ₗ[R] crEdgeSubmodule J M`.

## Main results

* `PaperLib.Submodule.complexCore_top_of_surjective`,
  `PaperLib.Submodule.complexCore_le_complexHull`,
  `PaperLib.Submodule.complexCore_prod`, `PaperLib.Submodule.complexHull_prod`: supplementary
  lattice identities for `PaperLib.Submodule.complexCore` and `PaperLib.Submodule.complexHull`.
* `PaperLib.Submodule.map_complexCore_equiv`, `PaperLib.Submodule.map_complexHull_equiv`,
  `PaperLib.LinearEquiv.isTotallyReal_map_iff`: transport of `complexCore`, `complexHull`, and
  `TauCeti.IsTotallyReal` under intertwining `R`-linear equivalences.
* `PaperLib.Submodule.map_eq_comap_of_comp_eq_neg_id`,
  `PaperLib.Submodule.complexCore_eq_inf_comap`,
  `PaperLib.Submodule.isTotallyReal_iff_forall_map_le_eq_bot`: `comap` identification and
  `J`-invariant submodule characterization of total reality under `J ∘ₗ J = -LinearMap.id`.
* `PaperLib.Submodule.crEdgeEnd_comp_self`,
  `PaperLib.Submodule.isMaximalTotallyReal_crEdgeSubmodule`: subquotient edge reduction showing
  `crEdgeSubmodule J M` is maximal totally real for `crEdgeEnd J M hJ`.
* `PaperLib.Submodule.finrank_crEdgeQuotient`, `PaperLib.Submodule.even_finrank_crEdgeQuotient`,
  `PaperLib.Submodule.finrank_complexCore_add_two_mul_codim`,
  `PaperLib.Submodule.finrank_le_finrank_complexCore_add_two_mul_codim`,
  `PaperLib.Submodule.finrank_complexCore_add_two_mul_codim_eq_iff`,
  `PaperLib.Submodule.complexCore_ne_bot_of_lt_two_mul_finrank`,
  `PaperLib.Submodule.not_isTotallyReal_of_lt_two_mul_finrank`: Cauchy--Riemann dimension
  identities and half-dimension obstructions to total reality.
* `PaperLib.Submodule.even_finrank_real_of_map_le`, `PaperLib.Submodule.even_finrank_real_ambient`,
  `PaperLib.Submodule.even_finrank_real_complexHull`,
  `PaperLib.Submodule.even_finrank_real_complexCore`,
  `PaperLib.Submodule.isGenericSubspace_of_finrank_add_one_eq`,
  `PaperLib.Submodule.finrank_complexCore_add_two_eq_of_finrank_add_one_eq`: real parity laws and
  unconditional `J`-genericity of real hyperplanes.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. I, §4
  & Ch. II, §1, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Springer New York,
  NY, Ch. III, §§1–2 & Ch. IV, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [S. Axler, *Linear Algebra Done Right*][axler2024] (2024), 4th ed., Undergraduate Texts in
  Mathematics, Springer, Ch. 9, ISBN 978-3-031-41025-3.

## Tags

Cauchy--Riemann subspace, subquotient reduction, totally real subspace, generic subspace,
codimension balance, real hyperplane
-/

public section

open Module
open Submodule

namespace PaperLib

/-! ### 1. Supplementary lattice laws and intertwining transport -/

section Semiring

variable {R E F : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid F] [Module R F]

namespace Submodule

/-- When `J` is surjective, the `J`-complex core of the top submodule is top. -/
theorem complexCore_top_of_surjective {J : E →ₗ[R] E} (hJ : Function.Surjective J) :
    complexCore J (⊤ : _root_.Submodule R E) = ⊤ := by
  rw [complexCore_def, top_inf_eq, _root_.Submodule.map_top, LinearMap.range_eq_top.mpr hJ]

/-- The `J`-complex core of a submodule is contained in its `J`-complex hull. -/
theorem complexCore_le_complexHull (J : E →ₗ[R] E) (M : _root_.Submodule R E) :
    complexCore J M ≤ complexHull J M :=
  (complexCore_le J M).trans (le_complexHull J M)

/-- The complex core of a product submodule under `LinearMap.prodMap` splits as a product. -/
theorem complexCore_prod (J : E →ₗ[R] E) (K : F →ₗ[R] F)
    (M : _root_.Submodule R E) (N : _root_.Submodule R F) :
    complexCore (LinearMap.prodMap J K) (M.prod N) =
      (complexCore J M).prod (complexCore K N) := by
  rw [complexCore_def, complexCore_def, complexCore_def,
    LinearMap.prodMap_map_prod, prod_inf_prod]

/-- The complex hull of a product submodule under `LinearMap.prodMap` splits as a product. -/
theorem complexHull_prod (J : E →ₗ[R] E) (K : F →ₗ[R] F)
    (M : _root_.Submodule R E) (N : _root_.Submodule R F) :
    complexHull (LinearMap.prodMap J K) (M.prod N) =
      (complexHull J M).prod (complexHull K N) := by
  rw [complexHull_def, complexHull_def, complexHull_def,
    LinearMap.prodMap_map_prod, prod_sup_prod]

/-- An `R`-linear equivalence `e : E ≃ₗ[R] F` intertwining `J` and `K` (`K ∘ₗ e = e ∘ₗ J`) maps
`complexCore J M` onto `complexCore K (M.map e.toLinearMap)`. -/
theorem map_complexCore_equiv {J : E →ₗ[R] E} {K : F →ₗ[R] F}
    (M : _root_.Submodule R E) (e : E ≃ₗ[R] F) (he : K ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ J) :
    (complexCore J M).map e.toLinearMap = complexCore K (M.map e.toLinearMap) := by
  rw [complexCore_def, complexCore_def, map_inf e.toLinearMap e.injective,
    ← map_comp, ← he, map_comp]

/-- An `R`-linear equivalence `e : E ≃ₗ[R] F` intertwining `J` and `K` (`K ∘ₗ e = e ∘ₗ J`) maps
`complexHull J M` onto `complexHull K (M.map e.toLinearMap)`. -/
theorem map_complexHull_equiv {J : E →ₗ[R] E} {K : F →ₗ[R] F}
    (M : _root_.Submodule R E) (e : E ≃ₗ[R] F) (he : K ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ J) :
    (complexHull J M).map e.toLinearMap = complexHull K (M.map e.toLinearMap) := by
  rw [complexHull_def, complexHull_def, _root_.Submodule.map_sup, ← map_comp, ← he, map_comp]

end Submodule

namespace LinearEquiv

/-- An `R`-linear equivalence intertwining `J` and `K` identifies `J`-totally real submodules of `E`
with `K`-totally real submodules of `F`. -/
theorem isTotallyReal_map_iff {J : E →ₗ[R] E} {K : F →ₗ[R] F}
    {M : _root_.Submodule R E} (e : E ≃ₗ[R] F) (he : K ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ J) :
    TauCeti.IsTotallyReal K (M.map e.toLinearMap) ↔ TauCeti.IsTotallyReal J M := by
  rw [Submodule.isTotallyReal_iff_complexCore_eq_bot,
    Submodule.isTotallyReal_iff_complexCore_eq_bot, ← Submodule.map_complexCore_equiv M e he]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [eq_bot_iff] at h ⊢
  intro x hx
  exact e.injective (by simpa using h (_root_.Submodule.mem_map_of_mem hx))

end LinearEquiv

end Semiring

/-! ### 2. Preimage symmetry and `J`-invariant submodule characterization under `J² = -id` -/

namespace Submodule

section AlmostComplexRing

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- If `J ∘ₗ J = -LinearMap.id`, the image `M.map J` coincides with the preimage `M.comap J`. -/
theorem map_eq_comap_of_comp_eq_neg_id (M : _root_.Submodule R E) {J : E →ₗ[R] E}
    (hJ : J ∘ₗ J = -LinearMap.id) :
    M.map J = M.comap J := by
  ext x
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [mem_comap, show J (J m) = -m from LinearMap.congr_fun hJ m]
    exact M.neg_mem hm
  · intro hx
    refine ⟨-J x, M.neg_mem hx, ?_⟩
    rw [map_neg, show J (J x) = -x from LinearMap.congr_fun hJ x, neg_neg]

/-- If `J ∘ₗ J = -LinearMap.id`, `complexCore J M` equals `M ⊓ M.comap J`. -/
theorem complexCore_eq_inf_comap (M : _root_.Submodule R E) {J : E →ₗ[R] E}
    (hJ : J ∘ₗ J = -LinearMap.id) :
    complexCore J M = M ⊓ M.comap J := by
  rw [complexCore_def, map_eq_comap_of_comp_eq_neg_id M hJ]

/-- Under `J ∘ₗ J = -LinearMap.id`, `M` is totally real for `J` if and only if every `J`-invariant
submodule `P ≤ M` vanishes. -/
theorem isTotallyReal_iff_forall_map_le_eq_bot {M : _root_.Submodule R E}
    {J : E →ₗ[R] E} (hJ : J ∘ₗ J = -LinearMap.id) :
    TauCeti.IsTotallyReal J M ↔ ∀ P : _root_.Submodule R E, P.map J ≤ P → P ≤ M → P = ⊥ := by
  rw [isTotallyReal_iff_complexCore_eq_bot]
  refine ⟨fun hbot P hP hPM ↦
      le_bot_iff.mp (hbot ▸ (le_complexCore_iff hJ hP).mpr hPM),
    fun hall ↦ hall (complexCore J M) (map_complexCore_of_sq_eq_neg hJ M).le (complexCore_le J M)⟩

end AlmostComplexRing

/-! ### 3. Cauchy--Riemann subquotient edge reduction and second-isomorphism equivalences -/

section SubquotientReduction

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- The **Cauchy--Riemann edge subquotient** `S_J(M) / H_J(M)` of a submodule `M ≤ E` with respect
to `J : E →ₗ[R] E`, modeled on
`(complexHull J M) ⧸ (complexCore J M).submoduleOf (complexHull J M)`. -/
abbrev crEdgeQuotient (J : E →ₗ[R] E) (M : _root_.Submodule R E) : Type _ :=
  ↥(complexHull J M) ⧸ (complexCore J M).submoduleOf (complexHull J M)

/-- When `J ∘ₗ J = -LinearMap.id`, `J` restricts to `complexHull J M` and descends modulo
`complexCore J M` to a canonical linear endomorphism `crEdgeEnd J M hJ` of
`crEdgeQuotient J M`. -/
def crEdgeEnd (J : E →ₗ[R] E) (M : _root_.Submodule R E) (hJ : J ∘ₗ J = -LinearMap.id) :
    crEdgeQuotient J M →ₗ[R] crEdgeQuotient J M :=
  ((complexCore J M).submoduleOf (complexHull J M)).mapQ
    ((complexCore J M).submoduleOf (complexHull J M))
    (J.restrict fun _ hx ↦ (map_complexHull_of_sq_eq_neg hJ M).le (mem_map_of_mem hx))
    fun _ hx ↦ (map_complexCore_of_sq_eq_neg hJ M).le (mem_map_of_mem hx)

/-- Explicit `_root_.Submodule.mapQ` formula for `PaperLib.Submodule.crEdgeEnd`. -/
theorem crEdgeEnd_def (J : E →ₗ[R] E) (M : _root_.Submodule R E) (hJ : J ∘ₗ J = -LinearMap.id) :
    crEdgeEnd J M hJ =
      ((complexCore J M).submoduleOf (complexHull J M)).mapQ
        ((complexCore J M).submoduleOf (complexHull J M))
        (J.restrict fun _ hx ↦ (map_complexHull_of_sq_eq_neg hJ M).le (mem_map_of_mem hx))
        fun _ hx ↦ (map_complexCore_of_sq_eq_neg hJ M).le (mem_map_of_mem hx) := by
  rfl

/-- Evaluation of the induced endomorphism `crEdgeEnd J M hJ` on a quotient class
`Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem crEdgeEnd_mk (J : E →ₗ[R] E) (M : _root_.Submodule R E) (hJ : J ∘ₗ J = -LinearMap.id)
    (x : ↥(complexHull J M)) :
    crEdgeEnd J M hJ (_root_.Submodule.Quotient.mk x) =
      _root_.Submodule.Quotient.mk
        ⟨J x, (map_complexHull_of_sq_eq_neg hJ M).le (mem_map_of_mem x.2)⟩ := by
  rfl

/-- The image submodule `M / H_J(M)` of `M` inside the Cauchy--Riemann edge subquotient
`crEdgeQuotient J M`. -/
def crEdgeSubmodule (J : E →ₗ[R] E) (M : _root_.Submodule R E) :
    _root_.Submodule R (crEdgeQuotient J M) :=
  (M.submoduleOf (complexHull J M)).map
    ((complexCore J M).submoduleOf (complexHull J M)).mkQ

/-- Explicit formula for `PaperLib.Submodule.crEdgeSubmodule`. -/
theorem crEdgeSubmodule_def (J : E →ₗ[R] E) (M : _root_.Submodule R E) :
    crEdgeSubmodule J M =
      (M.submoduleOf (complexHull J M)).map
        ((complexCore J M).submoduleOf (complexHull J M)).mkQ := by
  rfl

/-- A quotient class `Submodule.Quotient.mk x` (`x : complexHull J M`) belongs to
`crEdgeSubmodule J M` if and only if `(x : E) ∈ M`. -/
@[simp, grind =]
theorem mem_crEdgeSubmodule_mk_iff (J : E →ₗ[R] E) (M : _root_.Submodule R E)
    (x : ↥(complexHull J M)) :
    _root_.Submodule.Quotient.mk x ∈ crEdgeSubmodule J M ↔ (x : E) ∈ M := by
  rw [crEdgeSubmodule_def, mem_map]
  constructor
  · rintro ⟨y, hyM, hyx⟩
    rw [mkQ_apply, _root_.Submodule.Quotient.eq] at hyx
    have hyM' : (y : E) ∈ M := hyM
    have hsub : (y : E) - x ∈ M := complexCore_le J M hyx
    simpa only [sub_sub_cancel] using M.sub_mem hyM' hsub
  · intro hxM
    exact ⟨x, hxM, rfl⟩

/-- The induced endomorphism `crEdgeEnd J M hJ` on `S_J(M) / H_J(M)` still squares to
`-LinearMap.id`. -/
theorem crEdgeEnd_comp_self (J : E →ₗ[R] E) (M : _root_.Submodule R E)
    (hJ : J ∘ₗ J = -LinearMap.id) :
    crEdgeEnd J M hJ ∘ₗ crEdgeEnd J M hJ = -LinearMap.id := by
  rw [crEdgeEnd_def]
  exact mapQ_comp_self_eq_neg_id (LinearMap.restrict_comp_self_eq_neg_id hJ _) _

/-- **Subquotient edge reduction**: modulo the complex core `complexCore J M`, the image
`crEdgeSubmodule J M` of `M` is maximal totally real inside `crEdgeQuotient J M` with respect to
`crEdgeEnd J M hJ`. -/
theorem isMaximalTotallyReal_crEdgeSubmodule (J : E →ₗ[R] E) (M : _root_.Submodule R E)
    (hJ : J ∘ₗ J = -LinearMap.id) :
    TauCeti.IsMaximalTotallyReal (crEdgeEnd J M hJ) (crEdgeSubmodule J M) := by
  have hmap : (crEdgeSubmodule J M).map (crEdgeEnd J M hJ) =
      ((M.map J).submoduleOf (complexHull J M)).map
        ((complexCore J M).submoduleOf (complexHull J M)).mkQ := by
    ext q
    constructor
    · rintro ⟨_, ⟨⟨x, hxS⟩, hxM, rfl⟩, rfl⟩
      exact ⟨⟨J x, (map_complexHull_of_sq_eq_neg hJ M).le (mem_map_of_mem hxS)⟩,
        ⟨x, hxM, rfl⟩, rfl⟩
    · rintro ⟨⟨y, hyS⟩, ⟨x, hxM, rfl⟩, rfl⟩
      exact ⟨_root_.Submodule.Quotient.mk ⟨x, le_complexHull J M hxM⟩,
        ⟨⟨x, le_complexHull J M hxM⟩, hxM, rfl⟩, rfl⟩
  rw [TauCeti.isMaximalTotallyReal_iff, hmap, crEdgeSubmodule_def, isCompl_map_mkQ_iff]
  constructor
  · rintro ⟨x, hxS⟩ ⟨hx1, hx2⟩
    obtain ⟨⟨a, haS⟩, haH, ⟨b, hbS⟩, hbM, hab⟩ := mem_sup.mp hx1
    obtain ⟨⟨c, hcS⟩, hcH, ⟨d, hdS⟩, hdJ, hcd⟩ := mem_sup.mp hx2
    have h1 : a + b = x := congrArg Subtype.val hab
    have h2 : c + d = x := congrArg Subtype.val hcd
    exact mem_complexCore_iff.mpr
      ⟨h1 ▸ M.add_mem (complexCore_le J M haH) hbM,
        h2 ▸ (M.map J).add_mem (complexCore_le_map J M hcH) hdJ⟩
  · rw [eq_top_iff]
    rintro ⟨x, hxS⟩ _
    obtain ⟨m, hm, n, hn, rfl⟩ := mem_sup.mp (complexHull_def J M ▸ hxS)
    exact mem_sup_right (mem_sup.mpr
      ⟨⟨m, le_complexHull J M hm⟩, hm, ⟨n, map_le_complexHull J M hn⟩, hn, rfl⟩)

/-- Canonical second-isomorphism linear equivalence `M / H_J(M) ≃ₗ[R] S_J(M) / J(M)`. -/
noncomputable def crQuotientEquivSupQuotientMap (J : E →ₗ[R] E) (M : _root_.Submodule R E) :
    (M ⧸ (complexCore J M).submoduleOf M) ≃ₗ[R]
      (complexHull J M) ⧸ (M.map J).submoduleOf (complexHull J M) :=
  (quotEquivOfEq _ _ (by rw [complexCore_def, submoduleOf, comap_inf])).trans
    ((LinearMap.quotientInfEquivSupQuotient M (M.map J)).trans
      (_root_.Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (complexHull_def J M).symm) (by
        ext ⟨x, hx⟩
        simp [submoduleOf])))

/-- Evaluation of `crQuotientEquivSupQuotientMap J M` on a quotient class
`Submodule.Quotient.mk x` (`x : M`). -/
@[simp, grind =]
theorem crQuotientEquivSupQuotientMap_mk (J : E →ₗ[R] E) (M : _root_.Submodule R E) (x : M) :
    crQuotientEquivSupQuotientMap J M (_root_.Submodule.Quotient.mk x) =
      _root_.Submodule.Quotient.mk ⟨x, le_complexHull J M x.2⟩ := by
  simp only [crQuotientEquivSupQuotientMap, LinearEquiv.trans_apply, quotEquivOfEq_mk,
    LinearMap.quotientInfEquivSupQuotient_apply_mk]
  rfl

/-- Evaluation of `(crQuotientEquivSupQuotientMap J M).symm` on a quotient class represented by an
element `x : complexHull J M` with `(x : E) ∈ M`. -/
@[simp]
theorem crQuotientEquivSupQuotientMap_symm_mk_of_mem (J : E →ₗ[R] E) (M : _root_.Submodule R E)
    (x : complexHull J M) (hx : (x : E) ∈ M) :
    (crQuotientEquivSupQuotientMap J M).symm (_root_.Submodule.Quotient.mk x) =
      _root_.Submodule.Quotient.mk ⟨x, hx⟩ :=
  (crQuotientEquivSupQuotientMap J M).injective (by simp)

/-- Canonical second-isomorphism linear equivalence `J(M) / H_J(M) ≃ₗ[R] S_J(M) / M`. -/
noncomputable def crMapQuotientEquivSupQuotient (J : E →ₗ[R] E) (M : _root_.Submodule R E) :
    ((M.map J) ⧸ (complexCore J M).submoduleOf (M.map J)) ≃ₗ[R]
      (complexHull J M) ⧸ M.submoduleOf (complexHull J M) :=
  (quotEquivOfEq _ _ (by rw [complexCore_def, inf_comm, submoduleOf, comap_inf])).trans
    ((LinearMap.quotientInfEquivSupQuotient (M.map J) M).trans
      (_root_.Submodule.Quotient.equiv _ _
        (LinearEquiv.ofEq _ _ ((sup_comm (M.map J) M).trans (complexHull_def J M).symm)) (by
          ext ⟨x, hx⟩
          simp [submoduleOf])))

/-- Evaluation of `crMapQuotientEquivSupQuotient J M` on a quotient class
`Submodule.Quotient.mk x` (`x : M.map J`). -/
@[simp, grind =]
theorem crMapQuotientEquivSupQuotient_mk (J : E →ₗ[R] E) (M : _root_.Submodule R E)
    (x : M.map J) :
    crMapQuotientEquivSupQuotient J M (_root_.Submodule.Quotient.mk x) =
      _root_.Submodule.Quotient.mk ⟨x, map_le_complexHull J M x.2⟩ := by
  simp only [crMapQuotientEquivSupQuotient, LinearEquiv.trans_apply, quotEquivOfEq_mk,
    LinearMap.quotientInfEquivSupQuotient_apply_mk]
  rfl

/-- Evaluation of `(crMapQuotientEquivSupQuotient J M).symm` on a quotient class represented by an
element `x : complexHull J M` with `(x : E) ∈ M.map J`. -/
@[simp]
theorem crMapQuotientEquivSupQuotient_symm_mk_of_mem (J : E →ₗ[R] E) (M : _root_.Submodule R E)
    (x : complexHull J M) (hx : (x : E) ∈ M.map J) :
    (crMapQuotientEquivSupQuotient J M).symm (_root_.Submodule.Quotient.mk x) =
      _root_.Submodule.Quotient.mk ⟨x, hx⟩ :=
  (crMapQuotientEquivSupQuotient J M).injective (by simp)

private def toCrEdgeSubmodule (J : E →ₗ[R] E) (M : _root_.Submodule R E) :
    M →ₗ[R] crEdgeSubmodule J M :=
  (((complexCore J M).submoduleOf (complexHull J M)).mkQ ∘ₗ
    inclusion (le_complexHull J M)).codRestrict (crEdgeSubmodule J M) fun x ↦
      mem_map.mpr ⟨⟨x, le_complexHull J M x.2⟩, x.2, rfl⟩

private theorem ker_toCrEdgeSubmodule (J : E →ₗ[R] E) (M : _root_.Submodule R E) :
    LinearMap.ker (toCrEdgeSubmodule J M) = (complexCore J M).submoduleOf M := by
  ext x
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  change _root_.Submodule.Quotient.mk
      (p := (complexCore J M).submoduleOf (complexHull J M)) ⟨x, le_complexHull J M x.2⟩ = 0 ↔ _
  rw [_root_.Submodule.Quotient.mk_eq_zero]
  simp [submoduleOf, mem_complexCore_iff, x.2]

private theorem toCrEdgeSubmodule_surjective (J : E →ₗ[R] E) (M : _root_.Submodule R E) :
    Function.Surjective (toCrEdgeSubmodule J M) := by
  rintro ⟨q, hq⟩
  obtain ⟨⟨m, hmS⟩, hmM, rfl⟩ := mem_map.mp hq
  exact ⟨⟨m, hmM⟩, rfl⟩

/-- The quotient `M ⧸ (complexCore J M).submoduleOf M` is canonically linearly isomorphic to
`crEdgeSubmodule J M`. -/
noncomputable def crQuotientEquivEdgeSubmodule (J : E →ₗ[R] E) (M : _root_.Submodule R E) :
    (M ⧸ (complexCore J M).submoduleOf M) ≃ₗ[R] crEdgeSubmodule J M :=
  (quotEquivOfEq _ _ (ker_toCrEdgeSubmodule J M).symm).trans
    ((toCrEdgeSubmodule J M).quotKerEquivOfSurjective (toCrEdgeSubmodule_surjective J M))

/-- Evaluation of `crQuotientEquivEdgeSubmodule J M` on a quotient class
`Submodule.Quotient.mk x` (`x : M`). -/
theorem crQuotientEquivEdgeSubmodule_mk (J : E →ₗ[R] E) (M : _root_.Submodule R E) (x : M) :
    crQuotientEquivEdgeSubmodule J M (_root_.Submodule.Quotient.mk x) =
      ⟨_root_.Submodule.Quotient.mk ⟨x, le_complexHull J M x.2⟩,
        (mem_crEdgeSubmodule_mk_iff J M ⟨x, le_complexHull J M x.2⟩).mpr x.2⟩ := by
  rfl

/-- Coerced evaluation of `crQuotientEquivEdgeSubmodule J M` on a quotient class
`Submodule.Quotient.mk x` (`x : M`). -/
@[simp]
theorem coe_crQuotientEquivEdgeSubmodule_mk (J : E →ₗ[R] E) (M : _root_.Submodule R E) (x : M) :
    (crQuotientEquivEdgeSubmodule J M (_root_.Submodule.Quotient.mk x) : crEdgeQuotient J M) =
      _root_.Submodule.Quotient.mk ⟨x, le_complexHull J M x.2⟩ := by
  rfl

/-- Inverse evaluation of `crQuotientEquivEdgeSubmodule J M` on an element of
`crEdgeSubmodule J M` represented by `x : complexHull J M`. -/
@[simp]
theorem crQuotientEquivEdgeSubmodule_symm_mk (J : E →ₗ[R] E) (M : _root_.Submodule R E)
    (x : complexHull J M) (hx : _root_.Submodule.Quotient.mk x ∈ crEdgeSubmodule J M) :
    (crQuotientEquivEdgeSubmodule J M).symm ⟨_root_.Submodule.Quotient.mk x, hx⟩ =
      _root_.Submodule.Quotient.mk ⟨x, (mem_crEdgeSubmodule_mk_iff J M x).mp hx⟩ :=
  (crQuotientEquivEdgeSubmodule J M).injective (Subtype.ext (by simp))

end SubquotientReduction

/-! ### 4. Cauchy--Riemann rank-codimension balance and real hyperplane genericity -/

section DivisionRingEdgeFinrank

variable {R E : Type*} [DivisionRing R] [AddCommGroup E] [Module R E]

/-- The dimension of the Cauchy--Riemann edge subquotient `crEdgeQuotient J M` is twice the
dimension of `crEdgeSubmodule J M`. -/
theorem finrank_crEdgeQuotient (M : _root_.Submodule R E) {J : E →ₗ[R] E}
    (hJ : J ∘ₗ J = -LinearMap.id) :
    finrank R (crEdgeQuotient J M) = 2 * finrank R (crEdgeSubmodule J M) := by
  have hinj :
      Function.Injective ((crEdgeEnd J M hJ).domRestrict (crEdgeSubmodule J M)) :=
    (LinearMap.injective_of_comp_self_eq_neg_id (crEdgeEnd_comp_self J M hJ)).comp
      (crEdgeSubmodule J M).subtype_injective
  exact ((isMaximalTotallyReal_crEdgeSubmodule J M hJ).two_mul_finrank_eq hinj).symm

/-- The Cauchy--Riemann edge subquotient `crEdgeQuotient J M` always has even `R`-dimension. -/
theorem even_finrank_crEdgeQuotient (M : _root_.Submodule R E) {J : E →ₗ[R] E}
    (hJ : J ∘ₗ J = -LinearMap.id) :
    Even (finrank R (crEdgeQuotient J M)) := by
  rw [finrank_crEdgeQuotient M hJ]
  exact even_two_mul _

end DivisionRingEdgeFinrank

section DivisionRingFinrank

variable {R E : Type*} [DivisionRing R] [AddCommGroup E] [Module R E] [FiniteDimensional R E]

/-- **Cauchy--Riemann rank-codimension balance**: writing `finrank R E - finrank R M` for the
codimension of `M` and `finrank R E - finrank R (complexHull J M)` for the complexified defect,
`finrank R (complexCore J M) + 2 * (finrank R E - finrank R M) = finrank R E +
(finrank R E - finrank R (complexHull J M))`. -/
theorem finrank_complexCore_add_two_mul_codim (M : _root_.Submodule R E) {J : E →ₗ[R] E}
    (hJ : J ∘ₗ J = -LinearMap.id) :
    finrank R (complexCore J M) + 2 * (finrank R E - finrank R M) =
      finrank R E + (finrank R E - finrank R (complexHull J M)) := by
  have hbal := finrank_complexCore_add_finrank_complexHull
    ((LinearMap.injective_of_comp_self_eq_neg_id hJ).comp M.subtype_injective)
  have hM : finrank R M ≤ finrank R E := M.finrank_le
  have hS : finrank R (complexHull J M) ≤ finrank R E := (complexHull J M).finrank_le
  omega

/-- Unconditional lower bound on the dimension of the complex core in terms of codimension:
`finrank R E ≤ finrank R (complexCore J M) + 2 * (finrank R E - finrank R M)`. -/
theorem finrank_le_finrank_complexCore_add_two_mul_codim (M : _root_.Submodule R E) {J : E →ₗ[R] E}
    (hJ : J ∘ₗ J = -LinearMap.id) :
    finrank R E ≤ finrank R (complexCore J M) + 2 * (finrank R E - finrank R M) := by
  rw [finrank_complexCore_add_two_mul_codim M hJ]
  exact Nat.le_add_right _ _

/-- Equality `finrank R (complexCore J M) + 2 * (finrank R E - finrank R M) = finrank R E`
holds if and only if `M` is `J`-generic (`complexHull J M = ⊤`). -/
theorem finrank_complexCore_add_two_mul_codim_eq_iff (M : _root_.Submodule R E) {J : E →ₗ[R] E}
    (hJ : J ∘ₗ J = -LinearMap.id) :
    finrank R (complexCore J M) + 2 * (finrank R E - finrank R M) = finrank R E ↔
      IsGenericSubspace J M := by
  have hbal := finrank_complexCore_add_two_mul_codim M hJ
  have hS : finrank R (complexHull J M) ≤ finrank R E := (complexHull J M).finrank_le
  rw [isGenericSubspace_iff_complexHull_eq_top]
  refine ⟨fun h ↦ eq_top_of_finrank_eq (by omega), fun h ↦ ?_⟩
  rw [h, finrank_top] at hbal
  omega

/-- Any subspace `M` with `finrank R E < 2 * finrank R M` has a nontrivial complex core
`complexCore J M ≠ ⊥`. -/
theorem complexCore_ne_bot_of_lt_two_mul_finrank {M : _root_.Submodule R E} {J : E →ₗ[R] E}
    (hJ : J ∘ₗ J = -LinearMap.id) (hdim : finrank R E < 2 * finrank R M) :
    complexCore J M ≠ ⊥ := by
  intro hbot
  have hbal := finrank_complexCore_add_finrank_complexHull
    ((LinearMap.injective_of_comp_self_eq_neg_id hJ).comp M.subtype_injective)
  have hS : finrank R (complexHull J M) ≤ finrank R E := (complexHull J M).finrank_le
  rw [hbot, finrank_bot] at hbal
  omega

/-- No subspace `M` of dimension strictly exceeding half the ambient dimension (`finrank R E <
2 * finrank R M`) is totally real for `J` when `J ∘ₗ J = -LinearMap.id`. -/
theorem not_isTotallyReal_of_lt_two_mul_finrank {M : _root_.Submodule R E} {J : E →ₗ[R] E}
    (hJ : J ∘ₗ J = -LinearMap.id) (hdim : finrank R E < 2 * finrank R M) :
    ¬ TauCeti.IsTotallyReal J M := by
  rw [isTotallyReal_iff_complexCore_eq_bot]
  exact complexCore_ne_bot_of_lt_two_mul_finrank hJ hdim

end DivisionRingFinrank

section RealHyperplane

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Over `ℝ`, every `J`-invariant subspace `P ≤ E` of a module carrying `J : E →ₗ[ℝ] E` with
`J ∘ₗ J = -LinearMap.id` has even real `finrank`. -/
theorem even_finrank_real_of_map_le {P : _root_.Submodule ℝ E} {J : E →ₗ[ℝ] E}
    (hJ : J ∘ₗ J = -LinearMap.id) (hP : P.map J ≤ P) :
    Even (finrank ℝ P) :=
  (TauCeti.AlmostComplexStructure.mk J hJ).even_finrank_of_forall_mem fun _ hv ↦
    hP (mem_map_of_mem hv)

/-- Over `ℝ`, any module `E` carrying an endomorphism `J` with `J ∘ₗ J = -LinearMap.id` has even
real `finrank`. -/
theorem even_finrank_real_ambient {J : E →ₗ[ℝ] E} (hJ : J ∘ₗ J = -LinearMap.id) :
    Even (finrank ℝ E) :=
  (TauCeti.AlmostComplexStructure.mk J hJ).even_finrank_real

/-- Over `ℝ`, for any submodule `M ≤ E` and `J` with `J ∘ₗ J = -LinearMap.id`,
`complexHull J M` has even real `finrank`. -/
theorem even_finrank_real_complexHull (M : _root_.Submodule ℝ E) {J : E →ₗ[ℝ] E}
    (hJ : J ∘ₗ J = -LinearMap.id) :
    Even (finrank ℝ (complexHull J M)) :=
  even_finrank_real_of_map_le hJ (map_complexHull_of_sq_eq_neg hJ M).le

/-- Over `ℝ`, for any submodule `M ≤ E` and `J` with `J ∘ₗ J = -LinearMap.id`,
`complexCore J M` has even real `finrank`. -/
theorem even_finrank_real_complexCore (M : _root_.Submodule ℝ E) {J : E →ₗ[ℝ] E}
    (hJ : J ∘ₗ J = -LinearMap.id) :
    Even (finrank ℝ (complexCore J M)) :=
  even_finrank_real_of_map_le hJ (map_complexCore_of_sq_eq_neg hJ M).le

variable [FiniteDimensional ℝ E]

/-- **Real hyperplane genericity**: in a finite-dimensional real vector space equipped with
`J ∘ₗ J = -LinearMap.id`, every real hyperplane `M` (`finrank ℝ M + 1 = finrank ℝ E`) is
`J`-generic (`PaperLib.Submodule.IsGenericSubspace J M`). -/
theorem isGenericSubspace_of_finrank_add_one_eq {M : _root_.Submodule ℝ E} {J : E →ₗ[ℝ] E}
    (hJ : J ∘ₗ J = -LinearMap.id) (hM : finrank ℝ M + 1 = finrank ℝ E) :
    IsGenericSubspace J M := by
  obtain ⟨k, hk⟩ := even_finrank_real_ambient hJ
  obtain ⟨m, hm⟩ := even_finrank_real_complexHull M hJ
  have hle1 : finrank ℝ M ≤ finrank ℝ (complexHull J M) :=
    _root_.Submodule.finrank_mono (le_complexHull J M)
  have hle2 : finrank ℝ (complexHull J M) ≤ finrank ℝ E :=
    (complexHull J M).finrank_le
  rw [isGenericSubspace_iff_complexHull_eq_top]
  exact eq_top_of_finrank_eq (by omega)

/-- Every real hyperplane `M` (`finrank ℝ M + 1 = finrank ℝ E`) in a finite-dimensional real
vector space with `J ∘ₗ J = -LinearMap.id` has complex core of codimension `2` in `E`
(`finrank ℝ (complexCore J M) + 2 = finrank ℝ E`). -/
theorem finrank_complexCore_add_two_eq_of_finrank_add_one_eq {M : _root_.Submodule ℝ E}
    {J : E →ₗ[ℝ] E} (hJ : J ∘ₗ J = -LinearMap.id) (hM : finrank ℝ M + 1 = finrank ℝ E) :
    finrank ℝ (complexCore J M) + 2 = finrank ℝ E := by
  have hgen := isGenericSubspace_of_finrank_add_one_eq hJ hM
  have heq := (finrank_complexCore_add_two_mul_codim_eq_iff M hJ).mpr hgen
  omega

end RealHyperplane

/-! ### 5. Non-vacuity and sharpness check on `ℂ × ℂ` -/

section Witnesses

example :
    let J : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ) := (LinearMap.lsmul ℂ (ℂ × ℂ) Complex.I).restrictScalars ℝ
    let M : _root_.Submodule ℝ (ℂ × ℂ) := fstReZeroSubspace
    IsGenericSubspace J M ∧
      finrank ℝ (complexCore J M) + 2 = finrank ℝ (ℂ × ℂ) ∧
      ¬ TauCeti.IsTotallyReal J M ∧
      Even (finrank ℝ (crEdgeQuotient J M)) := by
  intro J M
  have hJ : J ∘ₗ J = -LinearMap.id := TauCeti.lsmul_I_comp_lsmul_I (ℂ × ℂ)
  have hE : finrank ℝ (ℂ × ℂ) = 4 := by
    rw [Module.finrank_prod, Complex.finrank_real_complex]
  have hM : finrank ℝ M + 1 = finrank ℝ (ℂ × ℂ) := by
    rw [hE, finrank_real_fstReZeroSubspace]
  refine ⟨isGenericSubspace_of_finrank_add_one_eq hJ hM,
    finrank_complexCore_add_two_eq_of_finrank_add_one_eq hJ hM,
    not_isTotallyReal_of_lt_two_mul_finrank hJ (by rw [hE]; omega),
    even_finrank_crEdgeQuotient M hJ⟩

end Witnesses

end Submodule

end PaperLib
