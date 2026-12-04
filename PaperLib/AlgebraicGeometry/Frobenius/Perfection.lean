/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection

import TauCeti.AlgebraicGeometry.Scheme.ToSpecZMod

/-!
# Functoriality of Perfection, Coreflective Adjunction, and Base-Change Isomorphisms

For a prime `p`, `TauCeti.AlgebraicGeometry.Frobenius.Perfection` constructs the glued perfection
`X.perfection p hX` and structure morphism `X.fromPerfection p hX : X.perfection p hX ⟶ X` for
every scheme `X` in which `p` vanishes (`hX : (p : Γ(X, ⊤)) = 0`). Under standard Lean axioms,
this module (in namespace `PaperLib.AlgebraicGeometry.Frobenius`) develops:

* The functorial calculus `perfectionMap` on morphisms of schemes in characteristic `p`,
  preservation of identities, composition, and isomorphisms, and unique characterization by
  intertwining `fromPerfection`.
* The coreflective adjunction between the full subcategory `PerfectOver p` of `p`-perfect schemes
  over `Spec 𝔽_p` and all schemes over `Spec 𝔽_p` (`perfectionAdjunction` and
  `instCoreflectivePerfectOver`), with counit `fromPerfection` and invertible unit, together with
  idempotence of perfection and nontriviality/sharpness on `Spec 𝔽_p` and `𝔸¹_{𝔽_p}`.
* Intertwining and invertibility of `n`-fold absolute Frobenii on `X.perfection p hX`, together
  with canonical factorization of `X.fromPerfection p hX` through `X.iterateFrobenius p hX n`.
* Base-change isomorphisms of perfection: the cartesian perfection square for étale morphisms,
  preservation of étale morphisms and open immersions, invertibility on perfection for morphisms
  invertible up to iterated Frobenius (including Frobenius twist projections and iterated relative
  Frobenii), and the canonical fiber-product isomorphism
  `(X ×_S Y)^perf ≅ X^perf ×_{S^perf} Y^perf`.

## Main definitions

* `PaperLib.AlgebraicGeometry.Frobenius.perfectionMap`: the morphism
  `X.perfection p hX ⟶ Y.perfection p hY` induced by `f : X ⟶ Y`, uniquely characterized by
  intertwining `fromPerfection`.
* `PaperLib.AlgebraicGeometry.Frobenius.perfectionCongr`: the isomorphism
  `X.perfection p hX ≅ Y.perfection p hY` induced by an isomorphism `e : X ≅ Y`.
* `PaperLib.AlgebraicGeometry.Frobenius.perfectionPullbackComparison` and
  `PaperLib.AlgebraicGeometry.Frobenius.perfectionPullbackIso`: the canonical comparison morphism
  and isomorphism `(X ×_S Y)^perf ≅ X^perf ×_{S^perf} Y^perf`.
* `PaperLib.AlgebraicGeometry.Frobenius.isPerfectOverProp` and
  `PaperLib.AlgebraicGeometry.Frobenius.PerfectOver`: the object property and full subcategory of
  `p`-perfect schemes over `Spec 𝔽_p`.
* `PaperLib.AlgebraicGeometry.Frobenius.perfectionOverEndofunctor` and
  `PaperLib.AlgebraicGeometry.Frobenius.perfectionFunctor`: the perfection endofunctor on
  `Over (Spec 𝔽_p)` and functor `Over (Spec 𝔽_p) ⥤ PerfectOver p`.
* `PaperLib.AlgebraicGeometry.Frobenius.perfectionAdjunction`: the coreflective adjunction
  `(isPerfectOverProp p).ι ⊣ perfectionFunctor p`.

## Main results

* `PaperLib.AlgebraicGeometry.Frobenius.isIso_iterateFrobenius_of_isPerfect` and
  `PaperLib.AlgebraicGeometry.Frobenius.isIso_perfection_iterateFrobenius`: every iterate `F_X^n`
  on a `p`-perfect scheme (and in particular on `X.perfection p hX`) is an isomorphism.
* `PaperLib.AlgebraicGeometry.Frobenius.perfectionMap_fromPerfection`,
  `PaperLib.AlgebraicGeometry.Frobenius.perfectionMap_eq_iff`,
  `PaperLib.AlgebraicGeometry.Frobenius.perfectionMap_id`,
  `PaperLib.AlgebraicGeometry.Frobenius.perfectionMap_comp`,
  `PaperLib.AlgebraicGeometry.Frobenius.isIso_perfectionMap`,
  `PaperLib.AlgebraicGeometry.Frobenius.inv_perfectionMap`: functorial calculus of `perfectionMap`.
* `PaperLib.AlgebraicGeometry.Frobenius.iterateFrobenius_perfectionMap`,
  `PaperLib.AlgebraicGeometry.Frobenius.frobenius_perfectionMap`,
  `inv_perfection_iterateFrobenius_fromPerfection_iterateFrobenius`,
  `PaperLib.AlgebraicGeometry.Frobenius.fromPerfection_perfectionMap_eq`,
  `PaperLib.AlgebraicGeometry.Frobenius.isIso_fromPerfection_perfectionMap`: absorption and
  invertibility of iterated Frobenius on perfection, and idempotence of perfection.
* `PaperLib.AlgebraicGeometry.Frobenius.isPullback_perfectionMap_of_etale`,
  `PaperLib.AlgebraicGeometry.Frobenius.etale_perfectionMap`,
  `PaperLib.AlgebraicGeometry.Frobenius.isOpenImmersion_perfectionMap`: cartesian perfection square
  for étale morphisms and preservation of étale morphisms and open immersions.
* `PaperLib.AlgebraicGeometry.Frobenius.isIso_perfectionMap_of_comp_eq_iterateFrobenius`,
  `PaperLib.AlgebraicGeometry.Frobenius.isIso_perfectionMap_iterateFrobeniusTwist_fst`,
  `PaperLib.AlgebraicGeometry.Frobenius.isIso_perfectionMap_iterateRelativeFrobenius`,
  `PaperLib.AlgebraicGeometry.Frobenius.isIso_perfectionMap_frobeniusTwist_fst`,
  `PaperLib.AlgebraicGeometry.Frobenius.isIso_perfectionMap_relativeFrobenius`: invertibility on
  perfection for morphisms invertible up to Frobenius, twist projections, and relative Frobenii.
* `PaperLib.AlgebraicGeometry.Frobenius.perfectionPullbackComparison_fst`,
  `PaperLib.AlgebraicGeometry.Frobenius.perfectionPullbackComparison_snd`,
  `PaperLib.AlgebraicGeometry.Frobenius.perfectionPullbackComparison_eq_iff`,
  `PaperLib.AlgebraicGeometry.Frobenius.isIso_perfectionPullbackComparison`: projections,
  uniqueness, and invertibility showing perfection commutes with fiber products.
* `PaperLib.AlgebraicGeometry.Frobenius.natCast_over_spec_zmod_eq_zero`,
  `PaperLib.AlgebraicGeometry.Frobenius.isIso_perfectionAdjunction_unit_app`,
  `PaperLib.AlgebraicGeometry.Frobenius.instCoreflectivePerfectOver`,
  `PaperLib.AlgebraicGeometry.Frobenius.exists_isPerfectOverProp_and_not_isPerfectOverProp`:
  vanishing of `p` over `Spec 𝔽_p`, coreflectivity of `PerfectOver p`, and non-vacuity/sharpness
  witnesses over `Spec 𝔽_p`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  **209** (2017), Section 3, Definitions 3.1–3.2, Lemma 3.4, and Proposition 3.13.
* [B. Bhatt and P. Scholze, *The pro-étale topology for schemes*][proetale2015] (2015),
  Astérisque, 99–201, ISBN 978-2-85629-805-3, Zbl 1351.19001.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, doi:10.1007/3-540-27950-4.
* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der mathematischen Wissenschaften 166, ISBN
  978-3-540-05113-8.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tags 0CC6 (Frobenii) and
  0EBS (relative Frobenius of an étale morphism).

## Tags

perfection, Frobenius, coreflective adjunction, étale morphism, base change
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace PaperLib.AlgebraicGeometry.Frobenius

noncomputable section

private theorem isIso_of_comp_isIso {C : Type*} [Category* C] {X Y : C} (u : X ⟶ Y) (v : Y ⟶ X)
    [IsIso (u ≫ v)] [IsIso (v ≫ u)] : IsIso u := by
  have hv : Mono v := mono_of_mono v u
  exact ⟨⟨v ≫ inv (u ≫ v), by rw [← Category.assoc, IsIso.hom_inv_id],
    by rw [← cancel_mono v, Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]⟩⟩

/-! ### Functoriality of perfection on morphisms of schemes -/

section Map

variable {X Y Z : Scheme.{u}}

/-- On a `p`-perfect scheme `X`, every iterate `F_X^n` (`n : ℕ`) of the absolute Frobenius is an
isomorphism of schemes. -/
theorem isIso_iterateFrobenius_of_isPerfect (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    [Scheme.IsPerfect X p] (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    IsIso (X.iterateFrobenius p hX n) := by
  induction n with
  | zero =>
    rw [Scheme.iterateFrobenius_zero]
    infer_instance
  | succ n ih =>
    rw [Scheme.iterateFrobenius_succ]
    have : IsIso (X.frobenius p hX) := (Scheme.isPerfect_iff_isIso (p := p) hX).1 inferInstance
    exact IsIso.comp_isIso

/-- Every iterate `F_{X^perf}^n` of the absolute Frobenius on the perfection `X.perfection p hX`
is an isomorphism of schemes (scoped in `PaperLib.AlgebraicGeometry.Frobenius`). -/
scoped instance isIso_perfection_iterateFrobenius (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    IsIso ((X.perfection p hX).iterateFrobenius p (X.natCast_perfection_eq_zero p hX) n) :=
  isIso_iterateFrobenius_of_isPerfect (X.perfection p hX) p _ n

section
open scoped PaperLib.AlgebraicGeometry.Frobenius

/-- The morphism `f^perf : X^perf ⟶ Y^perf` on perfections induced by a morphism of schemes
`f : X ⟶ Y` between schemes in which the prime `p` vanishes: the unique lift of
`X.fromPerfection p hX ≫ f` along `Y.fromPerfection p hY`. -/
def perfectionMap (f : X ⟶ Y) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0) :
    X.perfection p hX ⟶ Y.perfection p hY :=
  (Y.homPerfectionEquiv p hY (X.perfection p hX)).symm (X.fromPerfection p hX ≫ f)

/-- The induced morphism `f^perf : X^perf ⟶ Y^perf` intertwines the perfection structure
morphisms `fromPerfection`. -/
@[reassoc (attr := simp), grind =]
theorem perfectionMap_fromPerfection (f : X ⟶ Y) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) :
    perfectionMap f p hX hY ≫ Y.fromPerfection p hY = X.fromPerfection p hX ≫ f :=
  Y.homPerfectionEquiv_symm_comp _

/-- Uniqueness characterization of `perfectionMap`: a morphism `g : X^perf ⟶ Y^perf` equals
`perfectionMap f p hX hY` if and only if it intertwines `fromPerfection` with `f`. -/
theorem perfectionMap_eq_iff (f : X ⟶ Y) (p : ℕ) [Fact p.Prime]
    {hX : (p : Γ(X, ⊤)) = 0} {hY : (p : Γ(Y, ⊤)) = 0}
    {g : X.perfection p hX ⟶ Y.perfection p hY} :
    g = perfectionMap f p hX hY ↔
      g ≫ Y.fromPerfection p hY = X.fromPerfection p hX ≫ f :=
  ⟨fun h ↦ h ▸ perfectionMap_fromPerfection f p hX hY,
    fun h ↦ Scheme.perfection_hom_ext (h.trans (perfectionMap_fromPerfection f p hX hY).symm)⟩

/-- Perfection preserves identity morphisms: `(𝟙 X)^perf = 𝟙 (X^perf)`. -/
@[simp, grind =]
theorem perfectionMap_id (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) :
    perfectionMap (𝟙 X) p hX hX = 𝟙 (X.perfection p hX) := by
  symm
  rw [perfectionMap_eq_iff, Category.id_comp, Category.comp_id]

/-- Perfection preserves composition of morphisms: `(f ≫ g)^perf = f^perf ≫ g^perf`. -/
@[simp, reassoc, grind =]
theorem perfectionMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) (hZ : (p : Γ(Z, ⊤)) = 0) :
    perfectionMap (f ≫ g) p hX hZ = perfectionMap f p hX hY ≫ perfectionMap g p hY hZ := by
  symm
  rw [perfectionMap_eq_iff, Category.assoc, perfectionMap_fromPerfection,
    perfectionMap_fromPerfection_assoc]

/-- Perfection carries isomorphisms of schemes to isomorphisms of schemes. -/
instance isIso_perfectionMap (f : X ⟶ Y) [IsIso f] (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) : IsIso (perfectionMap f p hX hY) :=
  ⟨⟨perfectionMap (inv f) p hY hX,
    by rw [← perfectionMap_comp, IsIso.hom_inv_id, perfectionMap_id],
    by rw [← perfectionMap_comp, IsIso.inv_hom_id, perfectionMap_id]⟩⟩

/-- The inverse of `perfectionMap f` for an isomorphism `f` is `perfectionMap (inv f)`. -/
@[simp, grind =]
theorem inv_perfectionMap (f : X ⟶ Y) [IsIso f] (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) :
    inv (perfectionMap f p hX hY) = perfectionMap (inv f) p hY hX :=
  (IsIso.eq_inv_of_hom_inv_id (by
    rw [← perfectionMap_comp f (inv f) p hX hY hX, IsIso.hom_inv_id, perfectionMap_id])).symm

/-- The morphism induced on `X^perf` by an isomorphism `e : X ≅ Y`, packaged as an isomorphism
`X^perf ≅ Y^perf`. -/
@[expose]
def perfectionCongr (e : X ≅ Y) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0) :
    X.perfection p hX ≅ Y.perfection p hY where
  hom := perfectionMap e.hom p hX hY
  inv := perfectionMap e.inv p hY hX
  hom_inv_id := by rw [← perfectionMap_comp, e.hom_inv_id, perfectionMap_id]
  inv_hom_id := by rw [← perfectionMap_comp, e.inv_hom_id, perfectionMap_id]

/-- The forward morphism of `perfectionCongr e` is `perfectionMap e.hom`. -/
@[simp, grind =]
theorem perfectionCongr_hom (e : X ≅ Y) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0) :
    (perfectionCongr e p hX hY).hom = perfectionMap e.hom p hX hY :=
  rfl

/-- The inverse morphism of `perfectionCongr e` is `perfectionMap e.inv`. -/
@[simp, grind =]
theorem perfectionCongr_inv (e : X ≅ Y) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0) :
    (perfectionCongr e p hX hY).inv = perfectionMap e.inv p hY hX :=
  rfl

/-- The morphism induced on perfection by the `n`-fold absolute Frobenius `F_X^n` is the `n`-fold
absolute Frobenius `F_{X^perf}^n` of `X^perf`. -/
@[simp, grind =]
theorem iterateFrobenius_perfectionMap (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    perfectionMap (X.iterateFrobenius p hX n) p hX hX =
      (X.perfection p hX).iterateFrobenius p (X.natCast_perfection_eq_zero p hX) n := by
  symm
  rw [perfectionMap_eq_iff]
  exact Scheme.iterateFrobenius_naturality _ hX (X.fromPerfection p hX) n

/-- The morphism induced on perfection by the absolute Frobenius `F_X` is the absolute Frobenius
`F_{X^perf}` of `X^perf`. -/
@[simp, grind =]
theorem frobenius_perfectionMap (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) :
    perfectionMap (X.frobenius p hX) p hX hX =
      (X.perfection p hX).frobenius p (X.natCast_perfection_eq_zero p hX) := by
  simpa using iterateFrobenius_perfectionMap X p hX 1

/-- Perfection renders every iterate `(F_X^n)^perf` of the absolute Frobenius invertible. -/
instance isIso_iterateFrobenius_perfectionMap (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    IsIso (perfectionMap (X.iterateFrobenius p hX n) p hX hX) := by
  rw [iterateFrobenius_perfectionMap]
  exact isIso_iterateFrobenius_of_isPerfect _ p _ n

/-- Perfection renders the absolute Frobenius `(F_X)^perf` invertible. -/
instance isIso_frobenius_perfectionMap (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) :
    IsIso (perfectionMap (X.frobenius p hX) p hX hX) := by
  rw [frobenius_perfectionMap]
  exact (Scheme.isPerfect_iff_isIso (p := p) _).1 (X.isPerfect_perfection p hX)

/-- The structure morphism `X.fromPerfection p hX : X^perf ⟶ X` factors canonically through every
iterate `F_X^n` via `(F_{X^perf}^n)⁻¹ ≫ fromPerfection` (simp-scoped in
`PaperLib.AlgebraicGeometry.Frobenius`). -/
@[reassoc (attr := scoped simp, scoped grind =)]
theorem inv_perfection_iterateFrobenius_fromPerfection_iterateFrobenius
    (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    inv ((X.perfection p hX).iterateFrobenius p (X.natCast_perfection_eq_zero p hX) n) ≫
        X.fromPerfection p hX ≫ X.iterateFrobenius p hX n =
      X.fromPerfection p hX := by
  rw [← Scheme.iterateFrobenius_naturality (X.natCast_perfection_eq_zero p hX) hX
    (X.fromPerfection p hX) n, IsIso.inv_hom_id_assoc]

/-- Idempotence of perfection: the morphism induced on perfection by `X.fromPerfection p hX`
equals the perfection structure morphism `(X^perf)^perf ⟶ X^perf` of `X^perf`. -/
@[simp, grind =]
theorem fromPerfection_perfectionMap_eq (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) :
    perfectionMap (X.fromPerfection p hX) p (X.natCast_perfection_eq_zero p hX) hX =
      (X.perfection p hX).fromPerfection p (X.natCast_perfection_eq_zero p hX) :=
  (perfectionMap_eq_iff (X.fromPerfection p hX) p).2 rfl |>.symm

/-- Idempotence of perfection: `(X.fromPerfection p hX)^perf : (X^perf)^perf ⟶ X^perf` is an
isomorphism of schemes. -/
instance isIso_fromPerfection_perfectionMap (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) :
    IsIso (perfectionMap (X.fromPerfection p hX) p (X.natCast_perfection_eq_zero p hX) hX) := by
  rw [fromPerfection_perfectionMap_eq]
  infer_instance

/-! ### Perfection of étale morphisms, relative Frobenii, and fiber products -/

/-- **Cartesian perfection square for étale morphisms.** If `f : Y ⟶ X` is étale between schemes
in which `p` vanishes, then the naturality square formed by `Y.fromPerfection`,
`perfectionMap f`, `f`, and `X.fromPerfection` is a pullback square in `Scheme`. -/
theorem isPullback_perfectionMap_of_etale {Y X : Scheme.{u}} (f : Y ⟶ X) [Etale f]
    (p : ℕ) [Fact p.Prime] (hY : (p : Γ(Y, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0) :
    IsPullback (Y.fromPerfection p hY) (perfectionMap f p hY hX) f (X.fromPerfection p hX) := by
  -- Step 1: The base change `P := Y ×_X X^perf` is étale over `X^perf`, hence `p`-perfect,
  -- giving a unique lift `ψ : P ⟶ Y^perf` of `pullback.fst`.
  let P := Limits.pullback f (X.fromPerfection p hX)
  have hPerfP : Scheme.IsPerfect P p :=
    Scheme.IsPerfect.of_etale (pullback.snd f (X.fromPerfection p hX))
  let ψ : P ⟶ Y.perfection p hY :=
    (Y.homPerfectionEquiv p hY P).symm (pullback.fst f (X.fromPerfection p hX))
  have hψ : ψ ≫ Y.fromPerfection p hY = pullback.fst f (X.fromPerfection p hX) :=
    Y.homPerfectionEquiv_symm_comp _
  -- Step 2: Construct the comparison morphism `φ : Y^perf ⟶ P` and check both composites.
  let φ : Y.perfection p hY ⟶ P :=
    pullback.lift (Y.fromPerfection p hY) (perfectionMap f p hY hX)
      (perfectionMap_fromPerfection f p hY hX).symm
  have hφψ : φ ≫ ψ = 𝟙 (Y.perfection p hY) := by
    refine Scheme.perfection_hom_ext ?_
    rw [Category.assoc, hψ, Category.id_comp]
    exact pullback.lift_fst _ _ _
  have hψφ : ψ ≫ φ = 𝟙 P := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, hψ]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      refine Scheme.perfection_hom_ext ?_
      rw [Category.assoc, perfectionMap_fromPerfection, reassoc_of% hψ, pullback.condition]
  have hsq : CommSq (Y.fromPerfection p hY) (perfectionMap f p hY hX) f
      (X.fromPerfection p hX) := ⟨(perfectionMap_fromPerfection f p hY hX).symm⟩
  exact IsPullback.of_iso_pullback hsq ⟨φ, ψ, hφψ, hψφ⟩ (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)

/-- Perfection preserves étale morphisms: if `f : Y ⟶ X` is étale, then `perfectionMap f` is
étale. -/
instance etale_perfectionMap {Y X : Scheme.{u}} (f : Y ⟶ X) [Etale f]
    (p : ℕ) [Fact p.Prime] (hY : (p : Γ(Y, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0) :
    Etale (perfectionMap f p hY hX) :=
  MorphismProperty.of_isPullback (P := @Etale)
    (isPullback_perfectionMap_of_etale f p hY hX) inferInstance

/-- Perfection preserves open immersions: if `f : Y ⟶ X` is an open immersion, then
`perfectionMap f` is an open immersion. -/
instance isOpenImmersion_perfectionMap {Y X : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (p : ℕ) [Fact p.Prime] (hY : (p : Γ(Y, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0) :
    IsOpenImmersion (perfectionMap f p hY hX) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_perfectionMap_of_etale f p hY hX) inferInstance

/-- If morphisms `f : X ⟶ Y` and `g : Y ⟶ X` compose in both orders to `n`-fold iterates of the
absolute Frobenius, then `perfectionMap f p hX hY` is an isomorphism of schemes. -/
theorem isIso_perfectionMap_of_comp_eq_iterateFrobenius {X Y : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    {hX : (p : Γ(X, ⊤)) = 0} {hY : (p : Γ(Y, ⊤)) = 0} (f : X ⟶ Y) (g : Y ⟶ X) (n : ℕ)
    (hfg : f ≫ g = X.iterateFrobenius p hX n) (hgf : g ≫ f = Y.iterateFrobenius p hY n) :
    IsIso (perfectionMap f p hX hY) := by
  have h1 : perfectionMap f p hX hY ≫ perfectionMap g p hY hX =
      (X.perfection p hX).iterateFrobenius p (X.natCast_perfection_eq_zero p hX) n := by
    rw [← perfectionMap_comp, hfg, iterateFrobenius_perfectionMap]
  have h2 : perfectionMap g p hY hX ≫ perfectionMap f p hX hY =
      (Y.perfection p hY).iterateFrobenius p (Y.natCast_perfection_eq_zero p hY) n := by
    rw [← perfectionMap_comp, hgf, iterateFrobenius_perfectionMap]
  have : IsIso (perfectionMap f p hX hY ≫ perfectionMap g p hY hX) := by
    rw [h1]; exact isIso_iterateFrobenius_of_isPerfect _ p _ n
  have : IsIso (perfectionMap g p hY hX ≫ perfectionMap f p hX hY) := by
    rw [h2]; exact isIso_iterateFrobenius_of_isPerfect _ p _ n
  exact isIso_of_comp_isIso (perfectionMap f p hX hY) (perfectionMap g p hY hX)

/-- The projection `X^{(p^n)} ⟶ X` from the `n`-th Frobenius twist of `X` over `S` induces an
isomorphism `(X^{(p^n)})^perf ⟶ X^perf` on perfections. -/
instance isIso_perfectionMap_iterateFrobeniusTwist_fst {X S : Scheme.{u}} (π : X ⟶ S)
    (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ) :
    IsIso (perfectionMap (pullback.fst π (S.iterateFrobenius p hS n)) p
      (Scheme.natCast_eq_zero_of_hom (pullback.snd π (S.iterateFrobenius p hS n)) hS)
      (Scheme.natCast_eq_zero_of_hom π hS)) :=
  isIso_perfectionMap_of_comp_eq_iterateFrobenius _ (π.iterateRelativeFrobenius p hS n) n
    (Scheme.Hom.fst_iterateRelativeFrobenius π p hS n)
    (Scheme.Hom.iterateRelativeFrobenius_fst π p hS n)

/-- The `n`-fold iterated relative Frobenius `F_{X/S}^n : X ⟶ X^{(p^n)}` induces an isomorphism
`X^perf ⟶ (X^{(p^n)})^perf` on perfections. -/
instance isIso_perfectionMap_iterateRelativeFrobenius {X S : Scheme.{u}} (π : X ⟶ S)
    (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ) :
    IsIso (perfectionMap (π.iterateRelativeFrobenius p hS n) p
      (Scheme.natCast_eq_zero_of_hom π hS)
      (Scheme.natCast_eq_zero_of_hom (pullback.snd π (S.iterateFrobenius p hS n)) hS)) :=
  isIso_perfectionMap_of_comp_eq_iterateFrobenius _ (pullback.fst π (S.iterateFrobenius p hS n)) n
    (Scheme.Hom.iterateRelativeFrobenius_fst π p hS n)
    (Scheme.Hom.fst_iterateRelativeFrobenius π p hS n)

/-- The projection `X^{(p)} ⟶ X` from the Frobenius twist induces an isomorphism on
perfections. -/
instance isIso_perfectionMap_frobeniusTwist_fst {X S : Scheme.{u}} (π : X ⟶ S)
    (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) :
    IsIso (perfectionMap (pullback.fst π (S.frobenius p hS)) p
      (Scheme.natCast_eq_zero_of_hom (pullback.snd π (S.frobenius p hS)) hS)
      (Scheme.natCast_eq_zero_of_hom π hS)) :=
  isIso_perfectionMap_of_comp_eq_iterateFrobenius _ (π.relativeFrobenius p hS) 1
    (by simp [Scheme.iterateFrobenius_one])
    (by simp [Scheme.iterateFrobenius_one])

/-- The relative Frobenius `F_{X/S} : X ⟶ X^{(p)}` induces an isomorphism on perfections. -/
instance isIso_perfectionMap_relativeFrobenius {X S : Scheme.{u}} (π : X ⟶ S)
    (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) :
    IsIso (perfectionMap (π.relativeFrobenius p hS) p
      (Scheme.natCast_eq_zero_of_hom π hS)
      (Scheme.natCast_eq_zero_of_hom (pullback.snd π (S.frobenius p hS)) hS)) :=
  isIso_perfectionMap_of_comp_eq_iterateFrobenius _ (pullback.fst π (S.frobenius p hS)) 1
    (by simp [Scheme.iterateFrobenius_one])
    (by simp [Scheme.iterateFrobenius_one])

/-- The canonical comparison morphism `(X ×_S Y)^perf ⟶ X^perf ×_{S^perf} Y^perf` induced by
`(pullback.fst f g)^perf` and `(pullback.snd f g)^perf`. -/
def perfectionPullbackComparison {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
    (hS : (p : Γ(S, ⊤)) = 0) :
    (Limits.pullback f g).perfection p (Scheme.natCast_eq_zero_of_hom (pullback.fst f g) hX) ⟶
      Limits.pullback (perfectionMap f p hX hS) (perfectionMap g p hY hS) :=
  pullback.lift
    (perfectionMap (pullback.fst f g) p (Scheme.natCast_eq_zero_of_hom (pullback.fst f g) hX) hX)
    (perfectionMap (pullback.snd f g) p (Scheme.natCast_eq_zero_of_hom (pullback.fst f g) hX) hY)
    (by rw [← perfectionMap_comp, ← perfectionMap_comp, pullback.condition])

/-- Postcomposing `perfectionPullbackComparison f g` with the first pullback projection yields
`perfectionMap (pullback.fst f g)`. -/
@[reassoc (attr := simp), grind =]
theorem perfectionPullbackComparison_fst {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
    (hS : (p : Γ(S, ⊤)) = 0) :
    perfectionPullbackComparison f g p hX hY hS ≫
        pullback.fst (perfectionMap f p hX hS) (perfectionMap g p hY hS) =
      perfectionMap (pullback.fst f g) p
        (Scheme.natCast_eq_zero_of_hom (pullback.fst f g) hX) hX :=
  pullback.lift_fst _ _ _

/-- Postcomposing `perfectionPullbackComparison f g` with the second pullback projection yields
`perfectionMap (pullback.snd f g)`. -/
@[reassoc (attr := simp), grind =]
theorem perfectionPullbackComparison_snd {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
    (hS : (p : Γ(S, ⊤)) = 0) :
    perfectionPullbackComparison f g p hX hY hS ≫
        pullback.snd (perfectionMap f p hX hS) (perfectionMap g p hY hS) =
      perfectionMap (pullback.snd f g) p
        (Scheme.natCast_eq_zero_of_hom (pullback.fst f g) hX) hY :=
  pullback.lift_snd _ _ _

/-- Uniqueness characterization of `perfectionPullbackComparison`: a morphism into
`X^perf ×_{S^perf} Y^perf` equals `perfectionPullbackComparison f g` if and only if its
projections equal `perfectionMap (pullback.fst f g)` and `perfectionMap (pullback.snd f g)`. -/
theorem perfectionPullbackComparison_eq_iff {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (p : ℕ) [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0} {hY : (p : Γ(Y, ⊤)) = 0}
    {hS : (p : Γ(S, ⊤)) = 0}
    {h : (Limits.pullback f g).perfection p
        (Scheme.natCast_eq_zero_of_hom (pullback.fst f g) hX) ⟶
      Limits.pullback (perfectionMap f p hX hS) (perfectionMap g p hY hS)} :
    h = perfectionPullbackComparison f g p hX hY hS ↔
      h ≫ pullback.fst (perfectionMap f p hX hS) (perfectionMap g p hY hS) =
        perfectionMap (pullback.fst f g) p
          (Scheme.natCast_eq_zero_of_hom (pullback.fst f g) hX) hX ∧
      h ≫ pullback.snd (perfectionMap f p hX hS) (perfectionMap g p hY hS) =
        perfectionMap (pullback.snd f g) p
          (Scheme.natCast_eq_zero_of_hom (pullback.fst f g) hX) hY :=
  ⟨fun e ↦ ⟨e ▸ perfectionPullbackComparison_fst f g p hX hY hS,
      e ▸ perfectionPullbackComparison_snd f g p hX hY hS⟩,
    fun ⟨h₁, h₂⟩ ↦ pullback.hom_ext
      (h₁.trans (perfectionPullbackComparison_fst f g p hX hY hS).symm)
      (h₂.trans (perfectionPullbackComparison_snd f g p hX hY hS).symm)⟩

/-- **Perfection commutes with fiber products.** For morphisms `f : X ⟶ S` and `g : Y ⟶ S` of
schemes in which `p` vanishes, the comparison morphism
`(X ×_S Y)^perf ⟶ X^perf ×_{S^perf} Y^perf` is an isomorphism of schemes. -/
instance isIso_perfectionPullbackComparison {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
    (hS : (p : Γ(S, ⊤)) = 0) :
    IsIso (perfectionPullbackComparison f g p hX hY hS) := by
  -- Step 1: `Q := X^perf ×_{S^perf} Y^perf` is `p`-perfect, so the natural map `Q ⟶ X ×_S Y`
  -- lifts uniquely to `invMap : Q ⟶ (X ×_S Y)^perf`.
  let hP := Scheme.natCast_eq_zero_of_hom (pullback.fst f g) hX
  let Q := Limits.pullback (perfectionMap f p hX hS) (perfectionMap g p hY hS)
  have hQ : Scheme.IsPerfect Q p := inferInstance
  let toP : Q ⟶ Limits.pullback f g :=
    pullback.lift
      (pullback.fst (perfectionMap f p hX hS) (perfectionMap g p hY hS) ≫ X.fromPerfection p hX)
      (pullback.snd (perfectionMap f p hX hS) (perfectionMap g p hY hS) ≫ Y.fromPerfection p hY)
      (by
        rw [Category.assoc, Category.assoc, ← perfectionMap_fromPerfection f p hX hS,
          ← perfectionMap_fromPerfection g p hY hS, pullback.condition_assoc])
  let invMap : Q ⟶ (Limits.pullback f g).perfection p hP :=
    ((Limits.pullback f g).homPerfectionEquiv p hP Q).symm toP
  have hinv : invMap ≫ (Limits.pullback f g).fromPerfection p hP = toP :=
    (Limits.pullback f g).homPerfectionEquiv_symm_comp toP
  -- Step 2: Check both inverse equations via universal properties of perfection and pullback.
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · refine Scheme.perfection_hom_ext ?_
    rw [Category.assoc, hinv, Category.id_comp]
    apply pullback.hom_ext
    · simp only [toP, Category.assoc, pullback.lift_fst, perfectionPullbackComparison_fst_assoc,
        perfectionMap_fromPerfection]
    · simp only [toP, Category.assoc, pullback.lift_snd, perfectionPullbackComparison_snd_assoc,
        perfectionMap_fromPerfection]
  · apply pullback.hom_ext
    · simp only [Category.assoc, Category.id_comp, perfectionPullbackComparison_fst]
      refine Scheme.perfection_hom_ext ?_
      rw [Category.assoc, perfectionMap_fromPerfection, reassoc_of% hinv]
      simp only [toP, pullback.lift_fst]
    · simp only [Category.assoc, Category.id_comp, perfectionPullbackComparison_snd]
      refine Scheme.perfection_hom_ext ?_
      rw [Category.assoc, perfectionMap_fromPerfection, reassoc_of% hinv]
      simp only [toP, pullback.lift_snd]

/-- The canonical isomorphism `(X ×_S Y)^perf ≅ X^perf ×_{S^perf} Y^perf`. -/
@[expose]
def perfectionPullbackIso {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
    (hS : (p : Γ(S, ⊤)) = 0) :
    (Limits.pullback f g).perfection p (Scheme.natCast_eq_zero_of_hom (pullback.fst f g) hX) ≅
      Limits.pullback (perfectionMap f p hX hS) (perfectionMap g p hY hS) :=
  asIso (perfectionPullbackComparison f g p hX hY hS)

/-- The forward morphism of `perfectionPullbackIso f g` is `perfectionPullbackComparison f g`. -/
@[simp, grind =]
theorem perfectionPullbackIso_hom {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
    (hS : (p : Γ(S, ⊤)) = 0) :
    (perfectionPullbackIso f g p hX hY hS).hom = perfectionPullbackComparison f g p hX hY hS :=
  rfl

/-- The inverse morphism of `perfectionPullbackIso f g` is
`inv (perfectionPullbackComparison f g)`. -/
@[simp, grind =]
theorem perfectionPullbackIso_inv {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
    (hS : (p : Γ(S, ⊤)) = 0) :
    (perfectionPullbackIso f g p hX hY hS).inv =
      inv (perfectionPullbackComparison f g p hX hY hS) :=
  rfl

end

end Map

/-! ### The coreflective adjunction on schemes over `Spec 𝔽_p` -/

section OverFp

open scoped PaperLib.AlgebraicGeometry.Frobenius

variable (p : ℕ) [Fact p.Prime]

/-- The object property on `Over (Spec 𝔽_p)` cutting out `p`-perfect schemes over `Spec 𝔽_p`. -/
@[expose]
def isPerfectOverProp : ObjectProperty (Over (Spec (.of (ULift.{u} (ZMod p))))) :=
  fun X ↦ Scheme.IsPerfect X.left p

/-- An `𝔽_p`-scheme satisfies `isPerfectOverProp p` if and only if its underlying scheme is
`p`-perfect. -/
@[simp, grind =]
theorem isPerfectOverProp_iff (X : Over (Spec (.of (ULift.{u} (ZMod p))))) :
    isPerfectOverProp.{u} p X ↔ Scheme.IsPerfect X.left p :=
  Iff.rfl

/-- The full subcategory `PerfSch_{𝔽_p}` of `p`-perfect schemes over `Spec 𝔽_p`. -/
abbrev PerfectOver : Type (u + 1) :=
  (isPerfectOverProp.{u} p).FullSubcategory

/-- Every object of `PerfectOver p` has a `p`-perfect underlying scheme. -/
instance isPerfect_perfectOver_left (T : PerfectOver.{u} p) : Scheme.IsPerfect T.obj.left p :=
  T.property

/-- The inclusion functor `(isPerfectOverProp p).ι` lands on schemes whose underlying scheme is
`p`-perfect. -/
instance isPerfect_perfectOver_ι_left (T : PerfectOver.{u} p) :
    Scheme.IsPerfect ((isPerfectOverProp.{u} p).ι.obj T).left p :=
  T.property

/-- On any scheme over `Spec 𝔽_p`, the prime `p` vanishes in global sections. -/
theorem natCast_over_spec_zmod_eq_zero (X : Over (Spec (.of (ULift.{u} (ZMod p))))) :
    (p : Γ(X.left, ⊤)) = 0 :=
  Scheme.natCast_eq_zero_of_hom X.hom
    (Scheme.natCast_spec_eq_zero (p := p) (.of (ULift.{u} (ZMod p))))

/-- The perfection endofunctor on `Over (Spec 𝔽_p)`, sending `X ⟶ Spec 𝔽_p` to
`X^perf ⟶ X ⟶ Spec 𝔽_p` and `f : X ⟶ Y` to `perfectionMap f`. -/
@[expose]
def perfectionOverEndofunctor :
    Over (Spec (.of (ULift.{u} (ZMod p)))) ⥤ Over (Spec (.of (ULift.{u} (ZMod p)))) where
  obj X := Over.mk (X.left.fromPerfection p (natCast_over_spec_zmod_eq_zero p X) ≫ X.hom)
  map {X Y} f := Over.homMk
    (perfectionMap f.left p (natCast_over_spec_zmod_eq_zero p X)
      (natCast_over_spec_zmod_eq_zero p Y))
    (by simp only [Over.mk_left, Over.mk_hom, perfectionMap_fromPerfection_assoc, Over.w f])
  map_id X := by ext1; exact perfectionMap_id X.left p _
  map_comp f g := by ext1; exact perfectionMap_comp f.left g.left p _ _ _

/-- The underlying scheme of `(perfectionOverEndofunctor p).obj X` is `X.left.perfection p _`. -/
@[simp, grind =]
theorem perfectionOverEndofunctor_obj_left
    (X : Over (Spec (.of (ULift.{u} (ZMod p))))) :
    ((perfectionOverEndofunctor.{u} p).obj X).left =
      X.left.perfection p (natCast_over_spec_zmod_eq_zero p X) :=
  rfl

/-- The structure morphism of `(perfectionOverEndofunctor p).obj X` over `Spec 𝔽_p` is
`X.left.fromPerfection p _ ≫ X.hom`. -/
@[simp, grind =]
theorem perfectionOverEndofunctor_obj_hom
    (X : Over (Spec (.of (ULift.{u} (ZMod p))))) :
    ((perfectionOverEndofunctor.{u} p).obj X).hom =
      X.left.fromPerfection p (natCast_over_spec_zmod_eq_zero p X) ≫ X.hom :=
  rfl

/-- The underlying scheme morphism of `(perfectionOverEndofunctor p).map f` is
`perfectionMap f.left`. -/
@[simp, grind =]
theorem perfectionOverEndofunctor_map_left
    {X Y : Over (Spec (.of (ULift.{u} (ZMod p))))} (f : X ⟶ Y) :
    ((perfectionOverEndofunctor.{u} p).map f).left =
      perfectionMap f.left p (natCast_over_spec_zmod_eq_zero p X)
        (natCast_over_spec_zmod_eq_zero p Y) :=
  rfl

/-- The perfection functor `(-)^perf : Over (Spec 𝔽_p) ⥤ PerfectOver p` from schemes over
`Spec 𝔽_p` to the full subcategory of `p`-perfect schemes over `Spec 𝔽_p`. -/
@[expose]
def perfectionFunctor :
    Over (Spec (.of (ULift.{u} (ZMod p)))) ⥤ PerfectOver.{u} p :=
  (isPerfectOverProp.{u} p).lift (perfectionOverEndofunctor.{u} p)
    (fun X ↦ X.left.isPerfect_perfection p (natCast_over_spec_zmod_eq_zero p X))

/-- The underlying scheme of `(perfectionFunctor p).obj X` is `X.left.perfection p _`. -/
@[simp, grind =]
theorem perfectionFunctor_obj_left (X : Over (Spec (.of (ULift.{u} (ZMod p))))) :
    ((perfectionFunctor.{u} p).obj X).obj.left =
      X.left.perfection p (natCast_over_spec_zmod_eq_zero p X) :=
  rfl

/-- The structure morphism of `(perfectionFunctor p).obj X` over `Spec 𝔽_p` is
`X.left.fromPerfection p _ ≫ X.hom`. -/
@[simp, grind =]
theorem perfectionFunctor_obj_hom (X : Over (Spec (.of (ULift.{u} (ZMod p))))) :
    ((perfectionFunctor.{u} p).obj X).obj.hom =
      X.left.fromPerfection p (natCast_over_spec_zmod_eq_zero p X) ≫ X.hom :=
  rfl

/-- The underlying scheme morphism of `(perfectionFunctor p).map f` is
`perfectionMap f.left`. -/
@[simp, grind =]
theorem perfectionFunctor_map_left {X Y : Over (Spec (.of (ULift.{u} (ZMod p))))}
    (f : X ⟶ Y) :
    ((perfectionFunctor.{u} p).map f).hom.left =
      perfectionMap f.left p (natCast_over_spec_zmod_eq_zero p X)
        (natCast_over_spec_zmod_eq_zero p Y) :=
  rfl

/-- **The coreflective adjunction of perfection**: the inclusion `(isPerfectOverProp p).ι` of
`p`-perfect `𝔽_p`-schemes into `Over (Spec 𝔽_p)` is left adjoint to `perfectionFunctor p`, with
counit `fromPerfection` and invertible unit `(fromPerfection)⁻¹`. -/
@[expose]
def perfectionAdjunction :
    (isPerfectOverProp.{u} p).ι ⊣ perfectionFunctor.{u} p where
  unit :=
    { app T := ObjectProperty.homMk <| Over.homMk
        ((T.obj.left.homPerfectionEquiv p (natCast_over_spec_zmod_eq_zero p T.obj)
          T.obj.left).symm (𝟙 T.obj.left))
        (by
          dsimp
          rw [Scheme.homPerfectionEquiv_symm_comp_assoc, Category.id_comp])
      naturality {T₁ T₂} f := by
        ext1
        ext1
        refine Scheme.perfection_hom_ext ?_
        change (f.hom.left ≫ (T₂.obj.left.homPerfectionEquiv p _ T₂.obj.left).symm (𝟙 _)) ≫
          T₂.obj.left.fromPerfection p _ =
          ((T₁.obj.left.homPerfectionEquiv p _ T₁.obj.left).symm (𝟙 _) ≫
            perfectionMap f.hom.left p _ _) ≫ T₂.obj.left.fromPerfection p _
        rw [Category.assoc, Scheme.homPerfectionEquiv_symm_comp, Category.comp_id,
          Category.assoc, perfectionMap_fromPerfection, Scheme.homPerfectionEquiv_symm_comp_assoc,
          Category.id_comp] }
  counit :=
    { app X := Over.homMk
        (X.left.fromPerfection p (natCast_over_spec_zmod_eq_zero p X))
        rfl
      naturality {X Y} f := by
        ext1
        exact perfectionMap_fromPerfection f.left p _ _ }
  left_triangle_components T := by
    ext1
    change ((T.obj.left.homPerfectionEquiv p _ T.obj.left).symm (𝟙 T.obj.left)) ≫
      T.obj.left.fromPerfection p _ = 𝟙 T.obj.left
    exact T.obj.left.homPerfectionEquiv_symm_comp _
  right_triangle_components X := by
    ext1
    ext1
    refine Scheme.perfection_hom_ext ?_
    let hX := natCast_over_spec_zmod_eq_zero p X
    let hXp : (p : Γ(X.left.perfection p hX, ⊤)) = 0 :=
      natCast_over_spec_zmod_eq_zero p ((perfectionFunctor p).obj X).obj
    have h1 : (((X.left.perfection p hX).homPerfectionEquiv p hXp
        (X.left.perfection p hX)).symm (𝟙 (X.left.perfection p hX)) ≫
        perfectionMap (X.left.fromPerfection p hX) p hXp hX) ≫
        X.left.fromPerfection p hX =
        X.left.fromPerfection p hX := by
      rw [Category.assoc, perfectionMap_fromPerfection,
        Scheme.homPerfectionEquiv_symm_comp_assoc, Category.id_comp]
    exact h1.trans (Category.id_comp _).symm

/-- The underlying scheme morphism of the counit `(perfectionAdjunction p).counit.app X` is
`X.left.fromPerfection p _`. -/
@[simp, grind =]
theorem perfectionAdjunction_counit_app_left
    (X : Over (Spec (.of (ULift.{u} (ZMod p))))) :
    ((perfectionAdjunction.{u} p).counit.app X).left =
      X.left.fromPerfection p (natCast_over_spec_zmod_eq_zero p X) :=
  rfl

/-- The underlying scheme morphism of the unit `(perfectionAdjunction p).unit.app T` is the
inverse of `T.obj.left.fromPerfection p _`. -/
@[simp, grind =]
theorem perfectionAdjunction_unit_app_hom_left (T : PerfectOver.{u} p) :
    (((perfectionAdjunction.{u} p).unit.app T).hom).left =
      inv (T.obj.left.fromPerfection p (natCast_over_spec_zmod_eq_zero p T.obj)) := by
  let hT := natCast_over_spec_zmod_eq_zero p T.obj
  have : IsIso (T.obj.left.fromPerfection p hT) := Scheme.isIso_fromPerfection T.obj.left p hT
  have h : T.obj.left.fromPerfection p hT ≫
      (((perfectionAdjunction.{u} p).unit.app T).hom).left =
      𝟙 (T.obj.left.perfection p hT) := by
    refine Scheme.perfection_hom_ext ?_
    change (T.obj.left.fromPerfection p hT ≫
      (T.obj.left.homPerfectionEquiv p hT T.obj.left).symm (𝟙 T.obj.left)) ≫
      T.obj.left.fromPerfection p hT = 𝟙 _ ≫ T.obj.left.fromPerfection p hT
    rw [Category.assoc, Scheme.homPerfectionEquiv_symm_comp, Category.comp_id, Category.id_comp]
  exact @IsIso.eq_inv_of_hom_inv_id _ _ _ _ (T.obj.left.fromPerfection p hT) this _ h

/-- The unit of `perfectionAdjunction p` is an isomorphism at every `p`-perfect `𝔽_p`-scheme. -/
instance isIso_perfectionAdjunction_unit_app (T : PerfectOver.{u} p) :
    IsIso ((perfectionAdjunction.{u} p).unit.app T) := by
  rw [← ObjectProperty.isIso_hom_iff]
  have : IsIso (T.obj.left.fromPerfection p (natCast_over_spec_zmod_eq_zero p T.obj)) :=
    Scheme.isIso_fromPerfection (p := p) T.obj.left _
  let u : T.obj.left ⟶ T.obj.left.perfection p (natCast_over_spec_zmod_eq_zero p T.obj) :=
    (T.obj.left.homPerfectionEquiv p (natCast_over_spec_zmod_eq_zero p T.obj)
      T.obj.left).symm (𝟙 T.obj.left)
  have hu₁ : u ≫ T.obj.left.fromPerfection p (natCast_over_spec_zmod_eq_zero p T.obj) =
      𝟙 T.obj.left :=
    T.obj.left.homPerfectionEquiv_symm_comp _
  have hu₂ : T.obj.left.fromPerfection p (natCast_over_spec_zmod_eq_zero p T.obj) ≫ u =
      𝟙 (T.obj.left.perfection p (natCast_over_spec_zmod_eq_zero p T.obj)) := by
    rw [← cancel_mono (T.obj.left.fromPerfection p (natCast_over_spec_zmod_eq_zero p T.obj)),
      Category.assoc, hu₁, Category.comp_id, Category.id_comp]
  let invOver : ((perfectionFunctor.{u} p).obj T.obj).obj ⟶ T.obj :=
    Over.homMk (T.obj.left.fromPerfection p (natCast_over_spec_zmod_eq_zero p T.obj)) rfl
  exact ⟨⟨invOver, Over.OverMorphism.ext hu₁, Over.OverMorphism.ext hu₂⟩⟩

/-- The full subcategory `PerfectOver p` of `p`-perfect schemes over `Spec 𝔽_p` is coreflective
in `Over (Spec 𝔽_p)`. -/
instance instCoreflectivePerfectOver : Coreflective (isPerfectOverProp.{u} p).ι where
  R := perfectionFunctor.{u} p
  adj := perfectionAdjunction.{u} p

end OverFp

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

open Polynomial

/-- Positive and negative witnesses on nontrivial `𝔽_p`-schemes in universe `u`: `Spec 𝔽_p`
defines a `p`-perfect object of `Over (Spec 𝔽_p)` (`isPerfectOverProp`), whereas the affine line
`𝔸¹_{𝔽_p} = Spec 𝔽_p[X]` is a nontrivial object of `Over (Spec 𝔽_p)` that does not satisfy
`isPerfectOverProp` (yet its Frobenius becomes an isomorphism after applying
`perfectionFunctor`). -/
theorem exists_isPerfectOverProp_and_not_isPerfectOverProp (p : ℕ) [Fact p.Prime] :
    (∃ T : Over (Spec (.of (ULift.{u} (ZMod p)))),
        Nonempty T.left ∧ isPerfectOverProp.{u} p T) ∧
      (∃ X : Over (Spec (.of (ULift.{u} (ZMod p)))),
        Nonempty X.left ∧ ¬ isPerfectOverProp.{u} p X ∧
          ∃ fF : X ⟶ X,
            fF.left = X.left.frobenius p (natCast_over_spec_zmod_eq_zero p X) ∧
            IsIso (((perfectionFunctor.{u} p).map fF).hom.left)) := by
  refine ⟨⟨Over.mk (𝟙 (Spec (.of (ULift.{u} (ZMod p))))), ?_, ?_⟩, ?_⟩
  · exact inferInstanceAs (Nonempty (PrimeSpectrum (ULift.{u} (ZMod p))))
  · rw [isPerfectOverProp_iff]
    exact inferInstanceAs (Scheme.IsPerfect (Spec (.of (ULift.{u} (ZMod p)))) p)
  · let A := Spec (.of (ULift.{u} (ZMod p))[X])
    have hA : (p : Γ(A, ⊤)) = 0 :=
      Scheme.natCast_spec_eq_zero (p := p) (.of (ULift.{u} (ZMod p))[X])
    refine ⟨Over.mk (A.toSpecZMod hA),
      inferInstanceAs (Nonempty (PrimeSpectrum (ULift.{u} (ZMod p))[X])), ?_, ?_⟩
    · rw [isPerfectOverProp_iff]
      exact Scheme.not_isPerfect_Spec_polynomial (ULift.{u} (ZMod p))
    · refine ⟨Over.homMk (A.frobenius p hA) (Subsingleton.elim _ _), rfl, ?_⟩
      rw [perfectionFunctor_map_left]
      exact inferInstanceAs (IsIso (perfectionMap (A.frobenius p hA) p _ _))

end Witnesses

end

end PaperLib.AlgebraicGeometry.Frobenius
