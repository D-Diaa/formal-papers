/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Huber.CanonicalReduction.Henselian
public import PaperLib.RingTheory.Huber.Prod
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Plus

import PaperLib.AlgebraicGeometry.AdicSpace.Coproduct.Gluing
import PaperLib.AlgebraicGeometry.AdicSpace.Coproduct.Product
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Hom
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Emptiness
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.NormedField
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.PadicInt
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.Topology.Sheaves.DisjointGluing

/-!
# Idempotent-Clopen Boolean Duality and Connectedness for Adic Spaces

This module establishes the Boolean-algebra order isomorphism between global idempotent sections
and clopen subsets on sheafy pre-adic spaces, adic spaces, and complete Hausdorff sheafy affinoid
adic spectra, together with the resulting characterizations of connectedness (including the 4-way
`TFAE` via `CanonicalReduction`) and concrete `p`-adic connectedness and separation results.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.PreAdicSpace.nonvanishingLocus`, `PaperLib.PreAdicSpace.idempotentOrderIsoClopens`,
  `PaperLib.PreAdicSpace.idempotentEquivClopens`: stalk nonvanishing loci and Boolean order
  isomorphisms between idempotent global sections and `Clopens` on sheafy pre-adic spaces.
* `PaperLib.AdicSpace.idempotentOrderIsoClopens`, `PaperLib.AdicSpace.idempotentEquivClopens`:
  Boolean order isomorphism and bijection between idempotent global sections and `Clopens` on
  adic spaces.
* `PaperLib.ValuationSpectrum.spaNonvanishingLocus`,
  `PaperLib.ValuationSpectrum.pairPlusIdempotentOrderIso`,
  `PaperLib.ValuationSpectrum.pairPlusIdempotentEquiv`,
  `PaperLib.ValuationSpectrum.spaIdempotentOrderIsoClopens`,
  `PaperLib.ValuationSpectrum.spaIdempotentEquivClopens`,
  `PaperLib.ValuationSpectrum.spaCanonicalReductionIdempotentEquivClopens`: nonvanishing loci on
  `spa`, idempotent transport between `S.plus`, `A`, and `CanonicalReduction A`, and clopen
  duality on complete Hausdorff sheafy affinoid adic spectra.

## Main results

* `PaperLib.IsIdempotentElem.mem_of_isIntegrallyClosedIn`,
  `PaperLib.IsIdempotentElem.mem_plus`: idempotents lie in every integrally closed subring and
  in the Huber-pair plus subring `S.plus`.
* `PaperLib.PreAdicSpace.nonempty_iff_nontrivial_globalSections`,
  `PaperLib.PreAdicSpace.connectedSpace_iff`, `PaperLib.AdicSpace.connectedSpace_iff`:
  nonemptiness and connectedness criteria for sheafy pre-adic spaces and adic spaces in terms of
  global sections and idempotents.
* `PaperLib.ValuationSpectrum.nontrivial_iff_nontrivial_canonicalReduction`,
  `PaperLib.ValuationSpectrum.connectedSpace_spa_tfae`: Hausdorff nontriviality equivalence and
  4-way connectedness `TFAE` for complete Hausdorff sheafy Huber pairs via `CanonicalReduction`.
* `PaperLib.ValuationSpectrum.connectedSpace_spa_padic`,
  `PaperLib.ValuationSpectrum.connectedSpace_spa_padicInt`,
  `PaperLib.ValuationSpectrum.nonempty_spa_padic_prod`,
  `PaperLib.ValuationSpectrum.not_connectedSpace_spa_padic_prod`: connectedness of
  `Spa(ℚ_[p], ℤ_[p])` and `Spa(ℤ_[p], ℤ_[p])`, and nonemptiness and disconnectedness of
  `Spa(ℚ_[p] × ℚ_[p], ℤ_[p] × ℤ_[p])`.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Mathematische
  Zeitschrift **217** (1994), §2.
* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics **E30** (1996), §1.1.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (2019), arXiv:1910.05934, §§7–8.
* [P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*][MR4446467] (2020),
  Annals of Mathematics Studies **207**, Princeton University Press, ISBN 978-0-691-20209-9,
  MR4446467.
* [N. Bourbaki, *Commutative Algebra, Chapters 1–7*][bourbaki1989b] (1989), Elements of
  Mathematics, Springer-Verlag, ISBN 3-540-19371-5.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tag 00EE.

## Tags

adic space, valuation spectrum, idempotent, clopen, connected space, canonical reduction
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Topology

namespace PaperLib

/-- Every idempotent element of a commutative ring belongs to every integrally closed subring. -/
theorem IsIdempotentElem.mem_of_isIntegrallyClosedIn {A : Type*} [CommRing A] (S : Subring A)
    [IsIntegrallyClosedIn S A] {e : A} (he : IsIdempotentElem e) : e ∈ S := by
  refine Subring.isIntegrallyClosedIn_iff.mp inferInstance ⟨Polynomial.X ^ 2 - Polynomial.X, ?_, ?_⟩
  · rcases subsingleton_or_nontrivial S with _ | _
    · exact Subsingleton.elim _ _
    · exact Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2)
        (by rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr (by decide))
  · simp [sq, he.eq]

/-- Every idempotent element of a Huber ring `A` lies in `S.plus` for every `S : Huber.Pair A`. -/
theorem IsIdempotentElem.mem_plus {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [TauCeti.Huber.IsHuberRing A] (S : TauCeti.Huber.Pair A) {e : A}
    (he : IsIdempotentElem e) : e ∈ S.plus :=
  have := S.isRingOfIntegralElements.isIntegrallyClosedIn
  IsIdempotentElem.mem_of_isIntegrallyClosedIn S.plus he

private theorem forall_isClopen_iff_forall_isIdempotentElem {Y R : Type*} [TopologicalSpace Y]
    [CommRing R] (eqv : {e : R // IsIdempotentElem e} ≃o Clopens Y) :
    (∀ s : Set Y, IsClopen s → s = ∅ ∨ s = Set.univ) ↔
      ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 :=
  ⟨fun hcl e he ↦ (hcl (eqv ⟨e, he⟩) (eqv ⟨e, he⟩).isClopen).imp
    (fun h0 ↦ congrArg Subtype.val <| eqv.injective <| Clopens.ext (h0.trans (congrArg SetLike.coe
      (map_bot eqv)).symm))
    (fun h1 ↦ congrArg Subtype.val <| eqv.injective <| Clopens.ext (h1.trans (congrArg SetLike.coe
      (map_top eqv)).symm)),
   fun hidem s hs ↦ by
    obtain ⟨⟨e, he⟩, hC⟩ := eqv.surjective ⟨s, hs⟩
    have hs_eq : (eqv ⟨e, he⟩ : Set Y) = s := congrArg SetLike.coe hC
    exact (hidem e he).imp
      (fun h0 ↦ hs_eq ▸ (show (⟨e, he⟩ : {e : R // IsIdempotentElem e}) = ⊥ from Subtype.ext h0) ▸
        congrArg SetLike.coe (map_bot eqv))
      (fun h1 ↦ hs_eq ▸ (show (⟨e, he⟩ : {e : R // IsIdempotentElem e}) = ⊤ from Subtype.ext h1) ▸
        congrArg SetLike.coe (map_top eqv))⟩

universe u

namespace PreAdicSpace
open TauCeti.PreAdicSpace
section NonvanishingAndIdempotents
variable (X : TauCeti.PreAdicSpace.{u})

/-- The stalk nonvanishing locus `D_X(f) = {x ∈ X | f_x ∉ 𝔪_{X, x}}` of `f ∈ 𝒪_X(X)`. -/
@[expose] def nonvanishingLocus (f : X.toRingPresheafedSpace.presheaf.obj (op ⊤)) : Set X :=
  {x : X | X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) f ∉
    IsLocalRing.maximalIdeal _}

/-- Definitional unfolding of `PreAdicSpace.nonvanishingLocus`. -/
theorem nonvanishingLocus_def (f : X.toRingPresheafedSpace.presheaf.obj (op ⊤)) :
    nonvanishingLocus X f = {x : X | X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) f ∉
      IsLocalRing.maximalIdeal _} := (rfl)

/-- Membership criterion for `PreAdicSpace.nonvanishingLocus`. -/
@[simp, grind =]
theorem mem_nonvanishingLocus_iff {f : X.toRingPresheafedSpace.presheaf.obj (op ⊤)} {x : X} :
    x ∈ nonvanishingLocus X f ↔
      X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) f ∉ IsLocalRing.maximalIdeal _ :=
  Iff.rfl

/-- A point `x` lies in `nonvanishingLocus X f` iff the germ of `f` at `x` is a unit. -/
theorem mem_nonvanishingLocus_iff_isUnit {f : X.toRingPresheafedSpace.presheaf.obj (op ⊤)} {x : X} :
    x ∈ nonvanishingLocus X f ↔
      IsUnit (X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) f) :=
  IsLocalRing.notMem_maximalIdeal

/-- A point `x` lies in `nonvanishingLocus X f` iff its germ lies outside
`(X.stalkValuation x).supp`. -/
theorem mem_nonvanishingLocus_iff_notMem_supp
    {f : X.toRingPresheafedSpace.presheaf.obj (op ⊤)} {x : X} :
    x ∈ nonvanishingLocus X f ↔
      X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) f ∉ (X.stalkValuation x).supp :=
  by rw [mem_nonvanishingLocus_iff X, X.supp_stalkValuation x]

private noncomputable def germTopHom (x : X) :
    X.toRingPresheafedSpace.presheaf.obj (op ⊤) →+* X.toRingPresheafedSpace.presheaf.stalk x :=
  (X.toRingPresheafedSpace.presheaf.germ ⊤ (x : X.toRingPresheafedSpace) (Opens.mem_top _)).hom

/-- The stalk nonvanishing locus of `0` is empty. -/
@[simp, grind =] theorem nonvanishingLocus_zero : nonvanishingLocus X 0 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    not_isUnit_zero (M₀ := X.toRingPresheafedSpace.presheaf.stalk x)
      ((map_zero (germTopHom X x)) ▸ ((mem_nonvanishingLocus_iff_isUnit X).mp hx))

/-- The stalk nonvanishing locus of `1` is the whole space. -/
@[simp, grind =] theorem nonvanishingLocus_one : nonvanishingLocus X 1 = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    (mem_nonvanishingLocus_iff_isUnit X).mpr ((map_one (germTopHom X x)).symm ▸ isUnit_one)

/-- The stalk nonvanishing locus of `f * g` is the intersection of the loci of `f` and `g`. -/
@[simp, grind =] theorem nonvanishingLocus_mul (f g : X.toRingPresheafedSpace.presheaf.obj (op ⊤)) :
    nonvanishingLocus X (f * g) = nonvanishingLocus X f ∩ nonvanishingLocus X g :=
  Set.ext fun x ↦ by
    simp only [Set.mem_inter_iff, mem_nonvanishingLocus_iff_isUnit]
    exact (Iff.of_eq (congrArg IsUnit (map_mul (germTopHom X x) f g))).trans IsUnit.mul_iff

/-- At every point `x : X`, the germ of an idempotent global section `e` is `0` or `1`. -/
theorem germ_eq_zero_or_eq_one_of_isIdempotentElem
    {e : X.toRingPresheafedSpace.presheaf.obj (op ⊤)} (he : IsIdempotentElem e) (x : X) :
    X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) e = 0 ∨
      X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) e = 1 :=
  (he.map (germTopHom X x)).eq_zero_or_eq_one_of_isLocalRing

/-- Every idempotent global section `e ∈ 𝒪_X(X)` of a pre-adic space belongs to `𝒪_X⁺(X)`. -/
theorem mem_plusSubring_top_of_isIdempotentElem
    {e : X.toRingPresheafedSpace.presheaf.obj (op ⊤)} (he : IsIdempotentElem e) :
    e ∈ X.plusSubring ⊤ := by
  refine mem_plusSubring_iff.mpr fun x hx ↦ ?_
  cases Subsingleton.elim hx (Opens.mem_top x)
  exact (germ_eq_zero_or_eq_one_of_isIdempotentElem X he x).elim
    (fun h0 ↦ h0 ▸ (X.stalkValuation x).toValuativeRel.zero_vle 1)
    (fun h1 ↦ h1 ▸ (X.stalkValuation x).toValuativeRel.vle_refl 1)

/-- The germ of an idempotent global section `e` at `x` is `1` iff `x ∈ nonvanishingLocus X e`. -/
theorem germ_eq_one_iff_mem_nonvanishingLocus
    {e : X.toRingPresheafedSpace.presheaf.obj (op ⊤)} (he : IsIdempotentElem e) (x : X) :
    X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) e = 1 ↔
      x ∈ nonvanishingLocus X e := by
  rw [mem_nonvanishingLocus_iff_isUnit]
  rcases germ_eq_zero_or_eq_one_of_isIdempotentElem X he x with h0 | h1
  · rw [h0]; exact ⟨fun h ↦ (zero_ne_one h).elim, fun h ↦ (not_isUnit_zero h).elim⟩
  · rw [h1]; exact ⟨fun _ ↦ isUnit_one, fun _ ↦ rfl⟩

/-- The germ of an idempotent global section `e` at `x` is `0` iff `x ∉ nonvanishingLocus X e`. -/
theorem germ_eq_zero_iff_notMem_nonvanishingLocus
    {e : X.toRingPresheafedSpace.presheaf.obj (op ⊤)} (he : IsIdempotentElem e) (x : X) :
    X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) e = 0 ↔
      x ∉ nonvanishingLocus X e := by
  rw [mem_nonvanishingLocus_iff_isUnit]
  rcases germ_eq_zero_or_eq_one_of_isIdempotentElem X he x with h0 | h1
  · rw [h0]; exact ⟨fun _ ↦ not_isUnit_zero, fun _ ↦ rfl⟩
  · rw [h1]; exact ⟨fun h ↦ (one_ne_zero h).elim, fun h ↦ (h isUnit_one).elim⟩

private theorem isOpen_setOf_germ_eq_zero (s : X.toRingPresheafedSpace.presheaf.obj (op ⊤)) :
    IsOpen {x : X | X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) s = 0} := by
  rw [isOpen_iff_forall_mem_open]; intro x hx
  let x' : X.toRingPresheafedSpace := x
  obtain ⟨W, hxW, i₁, _, hres⟩ := X.toRingPresheafedSpace.presheaf.germ_eq x' (Opens.mem_top x')
    (Opens.mem_top x') s 0 (hx.trans (map_zero (germTopHom X x)).symm)
  refine ⟨{y : X | (y : X.toRingPresheafedSpace) ∈ W}, fun y hyW ↦ ?_, W.isOpen, hxW⟩
  let y' : X.toRingPresheafedSpace := y
  exact (X.toRingPresheafedSpace.presheaf.germ_res_apply i₁ y' hyW s).symm.trans
    ((congrArg _ hres).trans ((congrArg _ (map_zero _)).trans (map_zero _)))

/-- For idempotent `e ∈ 𝒪_X(X)`, `nonvanishingLocus X (1 - e) = (nonvanishingLocus X e)ᶜ`. -/
theorem nonvanishingLocus_one_sub_of_isIdempotentElem
    {e : X.toRingPresheafedSpace.presheaf.obj (op ⊤)} (he : IsIdempotentElem e) :
    nonvanishingLocus X (1 - e) = (nonvanishingLocus X e)ᶜ :=
  Set.ext fun x ↦ by
    rw [Set.mem_compl_iff, ← germ_eq_one_iff_mem_nonvanishingLocus X he.one_sub,
      ← germ_eq_zero_iff_notMem_nonvanishingLocus X he]
    exact (Iff.of_eq (congrArg (· = 1) (map_sub (germTopHom X x) 1 e))).trans
      (by rw [map_one, sub_eq_self]; rfl)

/-- For every idempotent global section `e ∈ 𝒪_X(X)`, `nonvanishingLocus X e` is clopen in `X`. -/
theorem isClopen_nonvanishingLocus_of_isIdempotentElem
    {e : X.toRingPresheafedSpace.presheaf.obj (op ⊤)} (he : IsIdempotentElem e) :
    IsClopen (nonvanishingLocus X e) := by
  have hclosed : ∀ {f : X.toRingPresheafedSpace.presheaf.obj (op ⊤)}, IsIdempotentElem f →
      IsClosed (nonvanishingLocus X f) := fun {f} hf ↦ isOpen_compl_iff.mp <| by
    have hc : (nonvanishingLocus X f)ᶜ =
        {x : X | X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) f = 0} :=
      Set.ext fun x ↦ (germ_eq_zero_iff_notMem_nonvanishingLocus X hf x).symm
    exact hc ▸ isOpen_setOf_germ_eq_zero X f
  exact ⟨hclosed he, isClosed_compl_iff.mp <|
    nonvanishingLocus_one_sub_of_isIdempotentElem X he ▸ hclosed he.one_sub⟩

variable {X}

section Sheafy
variable (hX : X.isSheafy)

/-- On a sheafy pre-adic space `X`, `e ↦ nonvanishingLocus X e` is an order isomorphism of Boolean
algebras `{e : 𝒪_X(X) // IsIdempotentElem e} ≃o Clopens X`. -/
noncomputable def idempotentOrderIsoClopens :
    {e : X.toRingPresheafedSpace.presheaf.obj (op ⊤) // IsIdempotentElem e} ≃o Clopens X := by
  let F : TopCat.Sheaf CommRingCat.{u} X.toRingPresheafedSpace.carrier :=
    ⟨X.toRingPresheafedSpace.presheaf, Presheaf.isSheaf_comp_of_isSheaf _ _ _ hX⟩
  -- Step 1: Inclusion of stalk nonvanishing loci characterizes the idempotent order.
  have hle (e₁ e₂ : {e : X.toRingPresheafedSpace.presheaf.obj (op ⊤) // IsIdempotentElem e}) :
      nonvanishingLocus X e₁.1 ⊆ nonvanishingLocus X e₂.1 ↔ e₁ ≤ e₂ := by
    change nonvanishingLocus X e₁.1 ⊆ nonvanishingLocus X e₂.1 ↔ e₁.1 * e₂.1 = e₁.1
    refine ⟨fun hsub ↦ TopCat.Presheaf.section_ext F ⊤ (e₁.1 * e₂.1) e₁.1 fun x _ ↦ ?_,
      fun hmul x hx ↦ ((hmul ▸ nonvanishingLocus_mul X e₁.1 e₂.1) ▸ hx).2⟩
    refine (map_mul (germTopHom X x) e₁.1 e₂.1).trans ?_
    change X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) e₁.1 *
        X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) e₂.1 = _
    by_cases hx : (x : X) ∈ nonvanishingLocus X e₁.1
    · rw [(germ_eq_one_iff_mem_nonvanishingLocus X e₁.2 x).mpr hx,
        (germ_eq_one_iff_mem_nonvanishingLocus X e₂.2 x).mpr (hsub hx), mul_one]
    · rw [(germ_eq_zero_iff_notMem_nonvanishingLocus X e₁.2 x).mpr hx, zero_mul]
  -- Step 2: Every clopen lifts by gluing `1` on `C` and `0` on `Cᶜ` via sheafiness.
  have hsurj : Function.Surjective (fun e :
      {e : X.toRingPresheafedSpace.presheaf.obj (op ⊤) // IsIdempotentElem e} ↦
      (⟨nonvanishingLocus X e.1, isClopen_nonvanishingLocus_of_isIdempotentElem X e.2⟩ :
        Clopens X)) := fun C ↦ by
    let A : Opens X.toRingPresheafedSpace.carrier := ⟨(C : Set X), C.isClopen.isOpen⟩
    let B : Opens X.toRingPresheafedSpace.carrier := ⟨(C : Set X)ᶜ, C.isClopen.compl.isOpen⟩
    have hsup : A ⊔ B = ⊤ := Opens.ext (Set.union_compl_self (C : Set X))
    obtain ⟨τ, hτ1, hτ0⟩ := TopCat.Sheaf.exists_section_sup_of_disjoint F
      (fun _ hWA hWB x hxW ↦ hWB hxW (hWA hxW) : Disjoint A B) 1 0
    let e : X.toRingPresheafedSpace.presheaf.obj (op ⊤) := F.obj.map (eqToHom hsup.symm).op τ
    have hgerms : ∀ {W : Opens X.toRingPresheafedSpace.carrier} (hWle : W ≤ A ⊔ B)
        {s₀ : F.obj.obj (op W)} (hW : F.obj.map (homOfLE hWle).op τ = s₀)
        (x : X.toRingPresheafedSpace.carrier) (hx : x ∈ W),
        F.presheaf.germ ⊤ x (Opens.mem_top x) e = F.presheaf.germ W x hx s₀ :=
      fun {_} _ {_} hW x hx ↦ by
        rw [← F.presheaf.germ_res_apply (homOfLE (le_top : _ ≤ ⊤)) x hx e]
        congr 1; dsimp only [e]; rw [← Functor.map_comp_apply]
        exact (congrArg (F.obj.map · τ) (Subsingleton.elim _ _)).trans hW
    have he1 (x : X.toRingPresheafedSpace.carrier) (hx : x ∈ A) :
        F.presheaf.germ ⊤ x (Opens.mem_top x) e = 1 :=
      (hgerms le_sup_left hτ1 x hx).trans (map_one _)
    have he0 (x : X.toRingPresheafedSpace.carrier) (hx : x ∈ B) :
        F.presheaf.germ ⊤ x (Opens.mem_top x) e = 0 :=
      (hgerms le_sup_right hτ0 x hx).trans (map_zero _)
    have he_idem : IsIdempotentElem e :=
      TopCat.Presheaf.section_ext F ⊤ (e * e) e fun x _ ↦ by
        change (F.presheaf.germ ⊤ x (Opens.mem_top x)).hom (e * e) = _
        rw [map_mul]
        change F.presheaf.germ ⊤ x (Opens.mem_top x) e *
            F.presheaf.germ ⊤ x (Opens.mem_top x) e = _
        by_cases hx : (x : X) ∈ C
        · rw [he1 x hx, mul_one]
        · rw [he0 x hx, mul_zero]
    refine ⟨⟨e, he_idem⟩, Clopens.ext <| Set.ext fun x ↦ ?_⟩
    change x ∈ nonvanishingLocus X e ↔ x ∈ C
    rw [← germ_eq_one_iff_mem_nonvanishingLocus X he_idem x]
    by_cases hx : x ∈ C
    · rw [he1 x hx]; exact ⟨fun _ ↦ hx, fun _ ↦ rfl⟩
    · rw [he0 x hx]; exact ⟨fun h ↦ (zero_ne_one h).elim, fun hxc ↦ (hx hxc).elim⟩
  exact
    { toEquiv := Equiv.ofBijective _
        ⟨fun e₁ e₂ h ↦ le_antisymm ((hle e₁ e₂).mp (congrArg SetLike.coe h).le)
          ((hle e₂ e₁).mp (congrArg SetLike.coe h).ge), hsurj⟩
      map_rel_iff' := fun {e₁ e₂} ↦ hle e₁ e₂ }

/-- Bijection `{e : 𝒪_X(X) // IsIdempotentElem e} ≃ Clopens X`. -/
noncomputable def idempotentEquivClopens :
    {e : X.toRingPresheafedSpace.presheaf.obj (op ⊤) // IsIdempotentElem e} ≃ Clopens X :=
  (idempotentOrderIsoClopens hX).toEquiv

/-- Underlying set of `idempotentOrderIsoClopens hX e` is `nonvanishingLocus X e.1`. -/
@[grind =] theorem coe_idempotentOrderIsoClopens_apply
    (e : {e : X.toRingPresheafedSpace.presheaf.obj (op ⊤) // IsIdempotentElem e}) :
    (idempotentOrderIsoClopens hX e : Set X) = nonvanishingLocus X e.1 := (rfl)

/-- Underlying set of `idempotentEquivClopens hX e` is `nonvanishingLocus X e.1`. -/
@[grind =] theorem coe_idempotentEquivClopens_apply
    (e : {e : X.toRingPresheafedSpace.presheaf.obj (op ⊤) // IsIdempotentElem e}) :
    (idempotentEquivClopens hX e : Set X) = nonvanishingLocus X e.1 := (rfl)

/-- `idempotentEquivClopens hX` maps `0` to the empty clopen `⊥`. -/
@[grind =] theorem idempotentEquivClopens_zero : idempotentEquivClopens hX 0 = ⊥ :=
  map_bot (idempotentOrderIsoClopens hX)

/-- `idempotentEquivClopens hX` maps `1` to the whole space `⊤`. -/
@[grind =] theorem idempotentEquivClopens_one : idempotentEquivClopens hX 1 = ⊤ :=
  map_top (idempotentOrderIsoClopens hX)

/-- `idempotentEquivClopens hX` sends products of idempotents to intersections of clopens. -/
@[grind =] theorem idempotentEquivClopens_mul
    (e₁ e₂ : {e : X.toRingPresheafedSpace.presheaf.obj (op ⊤) // IsIdempotentElem e}) :
    idempotentEquivClopens hX ⟨e₁.1 * e₂.1, e₁.2.mul e₂.2⟩ =
      idempotentEquivClopens hX e₁ ⊓ idempotentEquivClopens hX e₂ :=
  map_inf (idempotentOrderIsoClopens hX) e₁ e₂

/-- `idempotentEquivClopens hX` sends `1 - e` to the complement clopen. -/
@[grind =] theorem idempotentEquivClopens_one_sub
    (e : {e : X.toRingPresheafedSpace.presheaf.obj (op ⊤) // IsIdempotentElem e}) :
    idempotentEquivClopens hX ⟨1 - e.1, e.2.one_sub⟩ = (idempotentEquivClopens hX e)ᶜ :=
  map_compl (idempotentOrderIsoClopens hX) e

include hX in
/-- A sheafy pre-adic space `X` is nonempty iff `𝒪_X(X)` is nontrivial. -/
theorem nonempty_iff_nontrivial_globalSections :
    Nonempty X ↔ Nontrivial (X.toRingPresheafedSpace.presheaf.obj (op ⊤)) := by
  refine ⟨fun ⟨x⟩ ↦ ⟨⟨0, 1, fun h01 ↦ zero_ne_one (α := X.toRingPresheafedSpace.presheaf.stalk x) <|
    (map_zero (germTopHom X x)).symm.trans ((congrArg _ h01).trans (map_one _))⟩⟩, fun _ ↦ ?_⟩
  by_contra! hemp
  have hsub0 : Subsingleton (X.toPresheafedSpace.presheaf.obj (op (⊤ : Opens X))).obj.α := by
    rw [show (⊤ : Opens X) = ⊥ from Opens.ext (Set.eq_empty_of_isEmpty _)]
    exact hX.subsingleton_presheaf_bot
  exact not_subsingleton (X.toRingPresheafedSpace.presheaf.obj (op ⊤)) hsub0

include hX in
/-- `X` is connected iff `𝒪_X(X)` is nontrivial and every idempotent of `𝒪_X(X)` is `0` or `1`. -/
theorem connectedSpace_iff :
    ConnectedSpace X ↔
      Nontrivial (X.toRingPresheafedSpace.presheaf.obj (op ⊤)) ∧
        ∀ e : X.toRingPresheafedSpace.presheaf.obj (op ⊤),
          IsIdempotentElem e → e = 0 ∨ e = 1 := by
  rw [connectedSpace_iff_clopen, nonempty_iff_nontrivial_globalSections hX,
    forall_isClopen_iff_forall_isIdempotentElem (idempotentOrderIsoClopens hX)]
end Sheafy
end NonvanishingAndIdempotents
end PreAdicSpace

namespace AdicSpace
variable (X : TauCeti.AdicSpace.{u})

/-- Order isomorphism `{e : 𝒪_X(X) // IsIdempotentElem e} ≃o Clopens X.obj` on `X : AdicSpace`. -/
noncomputable def idempotentOrderIsoClopens :
    {e : X.obj.toRingPresheafedSpace.presheaf.obj (op ⊤) // IsIdempotentElem e} ≃o Clopens X.obj :=
  PreAdicSpace.idempotentOrderIsoClopens X.property.isSheafy

/-- Bijection `{e : 𝒪_X(X) // IsIdempotentElem e} ≃ Clopens X.obj` on `X : AdicSpace`. -/
noncomputable def idempotentEquivClopens :
    {e : X.obj.toRingPresheafedSpace.presheaf.obj (op ⊤) // IsIdempotentElem e} ≃ Clopens X.obj :=
  PreAdicSpace.idempotentEquivClopens X.property.isSheafy

/-- Underlying set of `idempotentOrderIsoClopens X e` is
`PreAdicSpace.nonvanishingLocus X.obj e.1`. -/
@[grind =] theorem coe_idempotentOrderIsoClopens_apply
    (e : {e : X.obj.toRingPresheafedSpace.presheaf.obj (op ⊤) // IsIdempotentElem e}) :
    (idempotentOrderIsoClopens X e : Set X.obj) =
      PreAdicSpace.nonvanishingLocus X.obj e.1 := (rfl)

/-- Underlying set of `idempotentEquivClopens X e` is
`PreAdicSpace.nonvanishingLocus X.obj e.1`. -/
@[grind =] theorem coe_idempotentEquivClopens_apply
    (e : {e : X.obj.toRingPresheafedSpace.presheaf.obj (op ⊤) // IsIdempotentElem e}) :
    (idempotentEquivClopens X e : Set X.obj) =
      PreAdicSpace.nonvanishingLocus X.obj e.1 := (rfl)

/-- `X : AdicSpace` is connected iff `𝒪_X(X)` is nontrivial with only idempotents `0` and `1`. -/
theorem connectedSpace_iff :
    ConnectedSpace X.obj ↔
      Nontrivial (X.obj.toRingPresheafedSpace.presheaf.obj (op ⊤)) ∧
        ∀ e : X.obj.toRingPresheafedSpace.presheaf.obj (op ⊤),
          IsIdempotentElem e → e = 0 ∨ e = 1 :=
  PreAdicSpace.connectedSpace_iff X.property.isSheafy
end AdicSpace

namespace ValuationSpectrum
open TauCeti.Huber TauCeti.ValuationSpectrum
section SpaNonvanishing
variable {A : Type*} [CommRing A] [TopologicalSpace A] (Aplus : Subring A)

/-- The nonvanishing locus `C_{A, A⁺}(f) = {v ∈ Spa(A, A⁺) | f ∉ supp(v)}` in `spa Aplus`. -/
def spaNonvanishingLocus (f : A) : Set ↥(spa Aplus) := {v : ↥(spa Aplus) | f ∉ v.1.supp}

/-- Definitional unfolding of `spaNonvanishingLocus`. -/
theorem spaNonvanishingLocus_def (f : A) :
    spaNonvanishingLocus Aplus f = {v : ↥(spa Aplus) | f ∉ v.1.supp} := (rfl)

/-- Membership criterion for `spaNonvanishingLocus`. -/
@[simp, grind =]
theorem mem_spaNonvanishingLocus_iff {Aplus : Subring A} {f : A} {v : ↥(spa Aplus)} :
    v ∈ spaNonvanishingLocus Aplus f ↔ f ∉ v.1.supp := Iff.rfl

/-- `spaNonvanishingLocus Aplus f` is the subtype preimage of `basicOpen f f`. -/
theorem spaNonvanishingLocus_eq_preimage_basicOpen (f : A) :
    spaNonvanishingLocus Aplus f = Subtype.val ⁻¹' basicOpen f f := by ext v; simp [basicOpen_self]

/-- For every `f : A`, `spaNonvanishingLocus Aplus f` is open in `spa Aplus`. -/
theorem isOpen_spaNonvanishingLocus (f : A) : IsOpen (spaNonvanishingLocus Aplus f) :=
  isOpen_setOf_notMem_supp Aplus f

/-- The nonvanishing locus of `0` in `spa Aplus` is empty. -/
@[simp, grind =] theorem spaNonvanishingLocus_zero : spaNonvanishingLocus Aplus 0 = ∅ := by
  ext v; simp [v.1.supp.zero_mem]

/-- The nonvanishing locus of `1` in `spa Aplus` is the whole space. -/
@[simp, grind =] theorem spaNonvanishingLocus_one : spaNonvanishingLocus Aplus 1 = Set.univ := by
  ext v; simp [(Ideal.ne_top_iff_one _).mp (inferInstance : v.1.supp.IsPrime).ne_top]

/-- The nonvanishing locus of `f * g` in `spa Aplus` is the intersection of the loci of `f` and
`g`. -/
@[simp, grind =] theorem spaNonvanishingLocus_mul (f g : A) :
    spaNonvanishingLocus Aplus (f * g) =
      spaNonvanishingLocus Aplus f ∩ spaNonvanishingLocus Aplus g := by
  ext v; simp only [Set.mem_inter_iff, mem_spaNonvanishingLocus_iff]
  exact ⟨fun hfg ↦ ⟨fun hf ↦ hfg (v.1.supp.mul_mem_right g hf),
    fun hg ↦ hfg (v.1.supp.mul_mem_left f hg)⟩,
    fun ⟨hf, hg⟩ hfg ↦ ((inferInstance : v.1.supp.IsPrime).mem_or_mem hfg).elim hf hg⟩

/-- For an idempotent `e : A`, `spaNonvanishingLocus Aplus (1 - e)` is the complement of
`spaNonvanishingLocus Aplus e`. -/
theorem spaNonvanishingLocus_one_sub_of_isIdempotentElem {e : A} (he : IsIdempotentElem e) :
    spaNonvanishingLocus Aplus (1 - e) = (spaNonvanishingLocus Aplus e)ᶜ := by
  ext v; simp only [Set.mem_compl_iff, mem_spaNonvanishingLocus_iff, not_not]
  refine ⟨fun h1e_not ↦ ?_, fun he_mem h1e_mem ↦ (inferInstance : v.1.supp.IsPrime).ne_top
    ((Ideal.eq_top_iff_one _).mpr ((add_sub_cancel e 1).symm ▸ v.1.supp.add_mem he_mem h1e_mem))⟩
  by_contra he_not
  exact ((inferInstance : v.1.supp.IsPrime).mem_or_mem
    (he.mul_one_sub_self ▸ v.1.supp.zero_mem : e * (1 - e) ∈ v.1.supp)).elim he_not h1e_not

/-- For every idempotent `e : A`, `spaNonvanishingLocus Aplus e` is clopen in `spa Aplus`. -/
theorem isClopen_spaNonvanishingLocus {e : A} (he : IsIdempotentElem e) :
    IsClopen (spaNonvanishingLocus Aplus e) :=
  ⟨isOpen_compl_iff.mp <| spaNonvanishingLocus_one_sub_of_isIdempotentElem Aplus he ▸
    isOpen_spaNonvanishingLocus Aplus (1 - e), isOpen_spaNonvanishingLocus Aplus e⟩
end SpaNonvanishing

section PairPlusIdempotent
variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  (S : Pair B)

/-- Order isomorphism between idempotents of `S.plus` and idempotents of `B` for `S : Pair B`. -/
def pairPlusIdempotentOrderIso :
    {e : S.plus // IsIdempotentElem e} ≃o {e : B // IsIdempotentElem e} where
  toFun e := ⟨e.1.1, congrArg Subtype.val e.2.eq⟩
  invFun e := ⟨⟨e.1, IsIdempotentElem.mem_plus S e.2⟩, Subtype.ext e.2.eq⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩

/-- Underlying element of `pairPlusIdempotentOrderIso S e`. -/
@[simp, grind =]
theorem coe_pairPlusIdempotentOrderIso_apply (e : {e : S.plus // IsIdempotentElem e}) :
    (pairPlusIdempotentOrderIso S e).1 = (e.1 : B) := (rfl)

/-- Underlying element of `(pairPlusIdempotentOrderIso S).symm e`. -/
@[simp, grind =]
theorem coe_pairPlusIdempotentOrderIso_symm_apply (e : {e : B // IsIdempotentElem e}) :
    (((pairPlusIdempotentOrderIso S).symm e).1 : B) = e.1 := (rfl)

/-- Equivalence `{e : S.plus // IsIdempotentElem e} ≃ {e : B // IsIdempotentElem e}`. -/
def pairPlusIdempotentEquiv : {e : S.plus // IsIdempotentElem e} ≃ {e : B // IsIdempotentElem e} :=
  (pairPlusIdempotentOrderIso S).toEquiv

/-- Underlying element of `pairPlusIdempotentEquiv S e`. -/
@[simp, grind =]
theorem coe_pairPlusIdempotentEquiv_apply (e : {e : S.plus // IsIdempotentElem e}) :
    (pairPlusIdempotentEquiv S e).1 = (e.1 : B) := (rfl)

/-- Underlying element of `(pairPlusIdempotentEquiv S).symm e`. -/
@[simp, grind =]
theorem coe_pairPlusIdempotentEquiv_symm_apply (e : {e : B // IsIdempotentElem e}) :
    (((pairPlusIdempotentEquiv S).symm e).1 : B) = e.1 := (rfl)
end PairPlusIdempotent

section HausdorffCanonicalReduction
variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T0Space A]
  [IsHuberRing A]

/-- For a Hausdorff Huber ring `A`, `A` is nontrivial iff `CanonicalReduction A` is nontrivial. -/
theorem nontrivial_iff_nontrivial_canonicalReduction :
    Nontrivial A ↔ Nontrivial (CanonicalReduction A) := by
  have : T2Space A := inferInstance
  refine ⟨fun _ ↦ ⟨⟨0, 1, fun h01 ↦ zero_ne_one (α := A) ?_⟩⟩, fun ⟨x, y, hxy⟩ ↦ ?_⟩
  · have hnil : IsTopologicallyNilpotent (1 : A) := by
      simpa using CanonicalReduction.mk_eq_zero_iff.mp
        ((map_one (CanonicalReduction.mk A)).trans h01.symm)
    have htend : Filter.Tendsto (fun _ : ℕ ↦ (1 : A)) Filter.atTop (𝓝 0) := by
      simpa only [IsTopologicallyNilpotent, one_pow] using hnil
    exact (tendsto_nhds_unique tendsto_const_nhds htend).symm
  · obtain ⟨a, rfl⟩ := CanonicalReduction.mk_surjective A x
    obtain ⟨b, rfl⟩ := CanonicalReduction.mk_surjective A y
    exact ⟨⟨(a : A), (b : A), fun hab ↦ hxy (congrArg (CanonicalReduction.mk A) (Subtype.ext hab))⟩⟩
end HausdorffCanonicalReduction

section CompleteSheafyPair
variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsHuberRing A]

private noncomputable def affinoidGlobalSectionsRingEquiv (S : Pair A) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus) : A ≃+* (presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP
      ).toRingPresheafedSpace.presheaf.obj (op ⊤) :=
  ((forget₂ _root_.TopCommRingCat CommRingCat).mapIso (presentationLimitPreAdicSpaceTopIso P S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hP).symm).commRingCatIsoToRingEquiv

private theorem mem_nonvanishingLocus_affinoidGlobalSectionsRingEquiv_iff (S : Pair A)
    (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus) (a : A)
    (x : presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP) :
    x ∈ PreAdicSpace.nonvanishingLocus (presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP)
      (affinoidGlobalSectionsRingEquiv S P hP a) ↔ a ∉ (x : spa S.plus).1.supp := by
  let X := presentationLimitPreAdicSpace P S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hP
  have happ : presentationLimitAppTop P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP (𝟙 X) =
      (affinoidGlobalSectionsRingEquiv S P hP).toRingHom := by
    rw [presentationLimitAppTop_def]
    have hid := (TauCeti.PreAdicSpace.forgetToPresheafedSpace.op ⋙ PresheafedSpace.Γ ⋙
      TauCeti.TopCommRingCat.isCompleteSeparated.ι).map_id (op X)
    exact congrArg
      (fun k ↦ CommRingCat.Hom.hom ((forget₂ _root_.TopCommRingCat CommRingCat).map k))
      ((congrArg ((presentationLimitPreAdicSpaceTopIso P S.plus
        S.isRingOfIntegralElements.isPowerBounded_of_mem hP).inv ≫ ·) hid).trans
        (Category.comp_id _))
  have hsupp := congrArg (a ∉ ·.supp) (base_eq_comap_presentationLimitAppTop P S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hP (𝟙 X) x).symm
  dsimp only at hsupp; rw [supp_comap, Ideal.mem_comap, happ] at hsupp
  let x' : X.toRingPresheafedSpace := x
  have hsupp2 : (X.toRingPresheafedSpace.presheaf.germ ⊤ x' (Opens.mem_top x')).hom
      (affinoidGlobalSectionsRingEquiv S P hP a) ∉ (X.stalkValuation x).supp ↔
      affinoidGlobalSectionsRingEquiv S P hP a ∉
        (comap (X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)).hom
          (X.stalkValuation x)).supp := by rw [supp_comap, Ideal.mem_comap]
  rw [X.supp_stalkValuation x] at hsupp2
  exact hsupp2.trans (Iff.of_eq hsupp)

private theorem primeSpectrum_connectedSpace_iff (R : Type*) [CommRing R] :
    ConnectedSpace (PrimeSpectrum R) ↔
      Nontrivial R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  rw [connectedSpace_iff_clopen, PrimeSpectrum.nonempty_iff_nontrivial,
    forall_isClopen_iff_forall_isIdempotentElem PrimeSpectrum.isIdempotentElemEquivClopens]

section SheafyPair
variable (S : Pair A) (hS : IsSheafyForEveryPresentation S.plus)

/-- Order isomorphism `{e : A // IsIdempotentElem e} ≃o Clopens ↥(spa S.plus)` sending `e` to
`⟨spaNonvanishingLocus S.plus e.1, ...⟩` for complete Hausdorff sheafy `S : Pair A`. -/
noncomputable def spaIdempotentOrderIsoClopens :
    {e : A // IsIdempotentElem e} ≃o Clopens ↥(spa S.plus) := by
  let P := hS.exists_compatible_isSheaf.choose
  let hP := hS.exists_compatible_isSheaf.choose_spec.1
  let X := presentationLimitPreAdicSpace P S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hP
  let φ := affinoidGlobalSectionsRingEquiv S P hP
  let hh : X ≃ₜ ↥(spa S.plus) := TopCat.homeoOfIso (eqToIso
    (presentationLimitPreAdicSpace_carrier P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP))
  -- Step 1: Transport idempotents and clopens across the presentation isomorphism to `X`.
  let isoIdem : {e : A // IsIdempotentElem e} ≃o
      {e : X.toRingPresheafedSpace.presheaf.obj (op ⊤) // IsIdempotentElem e} :=
    { toFun := fun e ↦ ⟨φ e.1, e.2.map φ.toRingHom⟩
      invFun := fun e ↦ ⟨φ.symm e.1, e.2.map φ.symm.toRingHom⟩
      left_inv := fun e ↦ Subtype.ext (φ.symm_apply_apply e.1)
      right_inv := fun e ↦ Subtype.ext (φ.apply_symm_apply e.1)
      map_rel_iff' := fun {e₁ e₂} ↦ by
        change φ e₁.1 * φ e₂.1 = φ e₁.1 ↔ e₁.1 * e₂.1 = e₁.1
        rw [← map_mul, φ.injective.eq_iff] }
  let isoClop : Clopens X ≃o Clopens ↥(spa S.plus) :=
    { toFun := fun C ↦ ⟨hh.symm ⁻¹' (C : Set X), C.isClopen.preimage hh.symm.continuous⟩
      invFun := fun D ↦ ⟨hh ⁻¹' (D : Set ↥(spa S.plus)), D.isClopen.preimage hh.continuous⟩
      left_inv := fun C ↦ Clopens.ext <| Set.ext fun _ ↦ by simp
      right_inv := fun D ↦ Clopens.ext <| Set.ext fun _ ↦ by simp
      map_rel_iff' := ⟨fun h x hx ↦ by
        simpa using h (by simpa using hx : hh x ∈ hh.symm ⁻¹' (_ : Set X)),
        fun h _ hv ↦ h hv⟩ }
  let compIso := (isoIdem.trans (PreAdicSpace.idempotentOrderIsoClopens
    hS.exists_compatible_isSheaf.choose_spec.2)).trans isoClop
  -- Step 2: Re-index `compIso` to `spaNonvanishingLocus` via germ support pullback.
  have heq (e : {e : A // IsIdempotentElem e}) :
      (⟨spaNonvanishingLocus S.plus e.1,
        isClopen_spaNonvanishingLocus S.plus e.2⟩ : Clopens ↥(spa S.plus)) = compIso e := by
    ext v; change e.1 ∉ v.1.supp ↔ hh.symm v ∈ PreAdicSpace.nonvanishingLocus X (φ e.1)
    have hv : (hh.symm v : spa S.plus) = v := hh.apply_symm_apply v
    exact ((mem_nonvanishingLocus_affinoidGlobalSectionsRingEquiv_iff S P hP e.1
      (hh.symm v)).trans (by rw [hv])).symm
  exact
    { toEquiv :=
        { toFun := fun e ↦ ⟨spaNonvanishingLocus S.plus e.1,
            isClopen_spaNonvanishingLocus S.plus e.2⟩
          invFun := compIso.symm
          left_inv := fun e ↦ (congrArg compIso.symm (heq e)).trans (compIso.symm_apply_apply e)
          right_inv := fun D ↦ (heq (compIso.symm D)).trans (compIso.apply_symm_apply D) }
      map_rel_iff' := fun {e₁ e₂} ↦ by
        change (⟨spaNonvanishingLocus S.plus e₁.1, _⟩ : Clopens ↥(spa S.plus)) ≤
          ⟨spaNonvanishingLocus S.plus e₂.1, _⟩ ↔ e₁ ≤ e₂
        rw [heq e₁, heq e₂]; exact compIso.le_iff_le }

/-- Bijection `{e : A // IsIdempotentElem e} ≃ Clopens ↥(spa S.plus)`. -/
noncomputable def spaIdempotentEquivClopens :
    {e : A // IsIdempotentElem e} ≃ Clopens ↥(spa S.plus) :=
  (spaIdempotentOrderIsoClopens S hS).toEquiv

/-- Underlying set of `spaIdempotentOrderIsoClopens S hS e`. -/
@[simp, grind =]
theorem coe_spaIdempotentOrderIsoClopens_apply (e : {e : A // IsIdempotentElem e}) :
    (spaIdempotentOrderIsoClopens S hS e : Set ↥(spa S.plus)) = spaNonvanishingLocus S.plus e.1 :=
  (rfl)

/-- Underlying set of `spaIdempotentEquivClopens S hS e`. -/
@[simp, grind =] theorem coe_spaIdempotentEquivClopens_apply (e : {e : A // IsIdempotentElem e}) :
    (spaIdempotentEquivClopens S hS e : Set ↥(spa S.plus)) = spaNonvanishingLocus S.plus e.1 :=
  (rfl)

/-- `spaIdempotentEquivClopens S hS` maps `0` to `⊥`. -/
@[simp, grind =] theorem spaIdempotentEquivClopens_zero : spaIdempotentEquivClopens S hS 0 = ⊥ :=
  map_bot (spaIdempotentOrderIsoClopens S hS)

/-- `spaIdempotentEquivClopens S hS` maps `1` to `⊤`. -/
@[simp, grind =] theorem spaIdempotentEquivClopens_one : spaIdempotentEquivClopens S hS 1 = ⊤ :=
  map_top (spaIdempotentOrderIsoClopens S hS)

/-- `spaIdempotentEquivClopens S hS` maps products of idempotents to intersections of clopens. -/
@[simp, grind =] theorem spaIdempotentEquivClopens_mul (e₁ e₂ : {e : A // IsIdempotentElem e}) :
    spaIdempotentEquivClopens S hS ⟨e₁.1 * e₂.1, e₁.2.mul e₂.2⟩ =
      spaIdempotentEquivClopens S hS e₁ ⊓ spaIdempotentEquivClopens S hS e₂ :=
  map_inf (spaIdempotentOrderIsoClopens S hS) e₁ e₂

/-- `spaIdempotentEquivClopens S hS` maps `1 - e` to the complement clopen. -/
@[simp, grind =] theorem spaIdempotentEquivClopens_one_sub (e : {e : A // IsIdempotentElem e}) :
    spaIdempotentEquivClopens S hS ⟨1 - e.1, e.2.one_sub⟩ = (spaIdempotentEquivClopens S hS e)ᶜ :=
  map_compl (spaIdempotentOrderIsoClopens S hS) e

/-- Equivalence `{ē : CanonicalReduction A // IsIdempotentElem ē} ≃ Clopens ↥(spa S.plus)`. -/
noncomputable def spaCanonicalReductionIdempotentEquivClopens :
    {ē : CanonicalReduction A // IsIdempotentElem ē} ≃ Clopens ↥(spa S.plus) :=
  (CanonicalReduction.idempotentEquiv A).symm.trans (spaIdempotentEquivClopens S hS)

/-- Underlying set of `spaCanonicalReductionIdempotentEquivClopens S hS ē`. -/
@[simp, grind =] theorem coe_spaCanonicalReductionIdempotentEquivClopens_apply
    (ē : {ē : CanonicalReduction A // IsIdempotentElem ē}) :
    (spaCanonicalReductionIdempotentEquivClopens S hS ē : Set ↥(spa S.plus)) =
      spaNonvanishingLocus S.plus ((CanonicalReduction.idempotentEquiv A).symm ē).1 := (rfl)

include hS
/-- `spa S.plus` is connected iff `A` is nontrivial and every idempotent of `A` is `0` or `1`. -/
theorem connectedSpace_spa_iff_idempotent :
    ConnectedSpace ↥(spa S.plus) ↔
      Nontrivial A ∧ ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  have : T2Space A := inferInstance
  rw [connectedSpace_iff_clopen, Set.nonempty_coe_sort, Set.nonempty_iff_ne_empty, Ne,
    spa_eq_empty_iff_subsingleton S.plus S.isRingOfIntegralElements,
    not_subsingleton_iff_nontrivial,
    forall_isClopen_iff_forall_isIdempotentElem (spaIdempotentOrderIsoClopens S hS)]

/-- `spa S.plus` is connected iff `CanonicalReduction A` has nontrivial `0 ≠ 1` and no other
idempotents. -/
theorem connectedSpace_spa_iff_canonicalReduction :
    ConnectedSpace ↥(spa S.plus) ↔
      Nontrivial (CanonicalReduction A) ∧
        ∀ ē : CanonicalReduction A, IsIdempotentElem ē → ē = 0 ∨ ē = 1 := by
  rw [connectedSpace_spa_iff_idempotent S hS, nontrivial_iff_nontrivial_canonicalReduction]
  refine and_congr_right fun _ ↦ ⟨fun h ē hē ↦ ?_, fun h e he ↦ ?_⟩
  · let e := (CanonicalReduction.idempotentEquiv A).symm ⟨ē, hē⟩
    have hmk : CanonicalReduction.mk A ⟨e.1, mem_powerBoundedSubring.mpr e.2.isPowerBounded⟩ = ē :=
      CanonicalReduction.mk_idempotentEquiv_symm_apply (A := A) ⟨ē, hē⟩
    exact (h e.1 e.2).imp
      (fun he0 ↦ hmk.symm.trans ((congrArg _ (Subtype.ext he0)).trans (map_zero _)))
      (fun he1 ↦ hmk.symm.trans ((congrArg _ (Subtype.ext he1)).trans (map_one _)))
  · exact (h _ (CanonicalReduction.idempotentEquiv A ⟨e, he⟩).2).imp
      (fun h0 ↦ congrArg Subtype.val <| (CanonicalReduction.idempotentEquiv A).injective <|
        Subtype.ext <| h0.trans ((CanonicalReduction.coe_idempotentEquiv_apply
          ⟨0, IsIdempotentElem.zero⟩).trans (map_zero (CanonicalReduction.mk A))).symm)
      (fun h1 ↦ congrArg Subtype.val <| (CanonicalReduction.idempotentEquiv A).injective <|
        Subtype.ext <| h1.trans ((CanonicalReduction.coe_idempotentEquiv_apply
          ⟨1, IsIdempotentElem.one⟩).trans (map_one (CanonicalReduction.mk A))).symm)

/-- `spa S.plus` is connected iff `PrimeSpectrum (CanonicalReduction A)` is connected. -/
theorem connectedSpace_spa_iff_primeSpectrum_canonicalReduction :
    ConnectedSpace ↥(spa S.plus) ↔ ConnectedSpace (PrimeSpectrum (CanonicalReduction A)) :=
  (connectedSpace_spa_iff_canonicalReduction S hS).trans
    (primeSpectrum_connectedSpace_iff (CanonicalReduction A)).symm

/-- **4-way connectedness TFAE for complete Hausdorff sheafy Huber pairs**. -/
theorem connectedSpace_spa_tfae : [ConnectedSpace ↥(spa S.plus),
    Nontrivial A ∧ ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1,
    Nontrivial (CanonicalReduction A) ∧
      ∀ ē : CanonicalReduction A, IsIdempotentElem ē → ē = 0 ∨ ē = 1,
    ConnectedSpace (PrimeSpectrum (CanonicalReduction A))].TFAE := by
  tfae_have 1 ↔ 2 := connectedSpace_spa_iff_idempotent S hS
  tfae_have 1 ↔ 3 := connectedSpace_spa_iff_canonicalReduction S hS
  tfae_have 1 ↔ 4 := connectedSpace_spa_iff_primeSpectrum_canonicalReduction S hS
  tfae_finish
end SheafyPair
end CompleteSheafyPair

section PadicWitnesses
variable (p : ℕ) [Fact p.Prime]

/-- `Spa(ℚ_[p], ℤ_[p])` is a connected topological space. -/
theorem connectedSpace_spa_padic : ConnectedSpace ↥(spa (powerBoundedSubring ℚ_[p])) := by
  have hne : Nonempty ↥(spa (powerBoundedSubring ℚ_[p])) := by
    rw [Set.nonempty_coe_sort, Set.nonempty_iff_ne_empty, Ne,
      spa_eq_empty_iff_subsingleton (powerBoundedSubring ℚ_[p])
        (isRingOfIntegralElements_powerBoundedSubring ℚ_[p]), not_subsingleton_iff_nontrivial]
    infer_instance
  have hsub : Subsingleton ↥(spa (powerBoundedSubring ℚ_[p])) :=
    ⟨fun v w ↦ Subtype.ext <| ext' fun x y ↦ by
      rw [vle_iff_norm_le_of_mem_spa v.2, vle_iff_norm_le_of_mem_spa w.2]⟩
  exact connectedSpace_iff_clopen.mpr ⟨hne, fun s _ ↦ s.eq_empty_or_nonempty.imp id
    fun ⟨x, hx⟩ ↦ Set.eq_univ_of_forall fun y ↦ hsub.elim x y ▸ hx⟩

/-- `Spa(ℤ_[p], ℤ_[p])` is a connected topological space (two points linked by specialization). -/
theorem connectedSpace_spa_padicInt : ConnectedSpace ↥(spa (⊤ : Subring ℤ_[p])) := by
  let η' : ↥(spa (⊤ : Subring ℤ_[p])) :=
    ⟨ofValuation (_root_.IsDiscreteValuationRing.maximalIdeal ℤ_[p]).intValuation,
      by rw [spa_padicInt]; exact .inl rfl⟩
  let s₀' : ↥(spa (⊤ : Subring ℤ_[p])) :=
    ⟨trivialSection (⊤ : PrimeSpectrum ℤ_[p]), by rw [spa_padicInt]; exact .inr rfl⟩
  have hcases (v : ↥(spa (⊤ : Subring ℤ_[p]))) : v = η' ∨ v = s₀' :=
    (Set.mem_insert_iff.mp ((Set.ext_iff.mp (spa_padicInt (p := p) ⊤) v.1).mp v.2)).imp Subtype.ext
      fun h ↦ Subtype.ext (Set.mem_singleton_iff.mp h)
  have hspec : η' ⤳ s₀' := by
    rw [← IsInducing.subtypeVal.specializes_iff]
    exact TauCeti.IsDiscreteValuationRing.ofValuation_intValuation_specializes_trivialSection_top
  refine connectedSpace_iff_clopen.mpr ⟨⟨η'⟩, fun U hU ↦ ?_⟩
  by_cases hmem : η' ∈ U
  · exact .inr <| Set.eq_univ_of_forall fun v ↦
      (hcases v).elim (· ▸ hmem) (· ▸ hspec.mem_closed hU.isClosed hmem)
  · exact .inl <| Set.eq_empty_iff_forall_notMem.mpr fun v hvU ↦ hmem <|
      (hcases v).elim (· ▸ hvU) (fun h ↦ hspec.mem_open hU.isOpen (h ▸ hvU))

private theorem nonempty_spa_pair_powerBounded_padic :
    Nonempty ↥(spa (Pair.powerBounded ℚ_[p]).plus) := by
  rw [Pair.powerBounded_plus]; have := connectedSpace_spa_padic p; infer_instance

/-- `Spa(ℚ_[p] × ℚ_[p], ℤ_[p] × ℤ_[p])` is nonempty. -/
theorem nonempty_spa_padic_prod :
    Nonempty ↥(spa ((Pair.powerBounded ℚ_[p]).prod (Pair.powerBounded ℚ_[p])).plus) :=
  ⟨(spaPairProdHomeomorph _ _).symm (.inl (nonempty_spa_pair_powerBounded_padic p).some)⟩

/-- `Spa(ℚ_[p] × ℚ_[p], ℤ_[p] × ℤ_[p])` is disconnected. -/
theorem not_connectedSpace_spa_padic_prod :
    ¬ ConnectedSpace ↥(spa ((Pair.powerBounded ℚ_[p]).prod (Pair.powerBounded ℚ_[p])).plus) := by
  intro hconn
  obtain ⟨x⟩ := nonempty_spa_pair_powerBounded_padic p
  let X := ↥(spa (Pair.powerBounded ℚ_[p]).plus)
  have hsum : ConnectedSpace (X ⊕ X) := (spaPairProdHomeomorph (Pair.powerBounded ℚ_[p])
    (Pair.powerBounded ℚ_[p])).connectedSpace_iff.mp hconn
  rcases (connectedSpace_iff_clopen.mp hsum).2 (Set.range (Sum.inl : X → X ⊕ X))
      isClopen_range_inl with hemp | huniv
  · exact Set.notMem_empty (Sum.inl x) (hemp ▸ Set.mem_range_self x)
  · obtain ⟨_, hy⟩ : (Sum.inr x : X ⊕ X) ∈ Set.range Sum.inl := huniv.symm ▸ Set.mem_univ _
    exact Sum.inl_ne_inr hy
end PadicWitnesses
end ValuationSpectrum
end PaperLib
end
