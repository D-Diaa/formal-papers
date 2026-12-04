module

public import TauCeti.AlgebraicGeometry.Birational.RationalMap
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import TauCeti.Topology.KrullDimension.Basic

/-!
# Indeterminacy Loci, Maximal Representatives, and Codimension-Two Valuative Extension

This module develops the topological and scheme-theoretic theory of indeterminacy loci of rational
maps between schemes, the generic-point and glued maximal-representative characterizations of
partial and rational morphisms, projective coordinate normalization over valuation domains,
pointwise valuative extension into universally closed locally finite-type targets, the resulting
codimension-two bound on indeterminacy loci over normal locally Noetherian integral schemes, and
explicit separation witnesses on the rational affine line `Spec ℚ[X]`.

At arbitrary scheme generality, the indeterminacy locus `f.indeterminacyLocus` of `f : X ⤏ Y` is
the complement `(f.domain : Set X)ᶜ` of its domain of definition; it is closed with empty
topological interior (nowhere dense). When `X` is integral, partial-map equivalence and rational
maps are detected on `Spec K(X)` via `PartialMap.equiv_iff_fromFunctionField_eq`,
`PartialMap.toRationalMap_eq_iff_fromFunctionField_eq`, and `RationalMap.fromFunctionField_inj`,
complementing Mathlib's relative generic-point equivalence
`AlgebraicGeometry.Scheme.RationalMap.equivFunctionFieldOver`. When `X` is reduced and `Y` is
separated, `f.toPartialMap` is the unique representative with domain `f.domain`, and `f.toHom`
identifies rational maps of empty indeterminacy locus with global morphisms `X ⟶ Y` (and relative
`S`-morphisms when `S` is separated). Over a normal locally Noetherian integral `S`-scheme `X`,
every point of specialization coheight at most `1` has valuation-ring stalk and therefore lies in
`f.domain` whenever `Y ↘ S` is universally closed and locally of finite type, forcing every point
of `f.indeterminacyLocus` to have specialization coheight at least `2`.

## Main declarations

* `AlgebraicGeometry.Scheme.RationalMap.indeterminacyLocus`: the closed nowhere-dense indeterminacy
  locus `(f.domain : Set X)ᶜ` of a rational map `f : X ⤏ Y`.
* `AlgebraicGeometry.Scheme.PartialMap.equiv_iff_fromFunctionField_eq` and
  `AlgebraicGeometry.Scheme.PartialMap.toRationalMap_eq_iff_fromFunctionField_eq`: two partial maps
  out of an integral scheme are equivalent (and determine the same rational map) if and only if
  they induce the same morphism `Spec K(X) ⟶ Y`.
* `AlgebraicGeometry.Scheme.RationalMap.fromFunctionField_injective` and
  `AlgebraicGeometry.Scheme.RationalMap.fromFunctionField_inj`: injectivity of generic-point
  restriction `Spec K(X) ⟶ Y` on rational maps out of an integral scheme.
* `AlgebraicGeometry.Scheme.RationalMap.eq_toPartialMap_iff` and
  `AlgebraicGeometry.Scheme.RationalMap.toRationalMap_eq_iff_restrict_eq`: uniqueness and
  universal restriction property of the glued maximal representative `f.toPartialMap` from a
  reduced scheme to a separated scheme.
* `AlgebraicGeometry.Scheme.RationalMap.toRationalMap_toHom_of_isReduced` and
  `AlgebraicGeometry.Scheme.RationalMap.indeterminacyLocus_eq_empty_iff_existsUnique_hom`:
  bijective recovery of global morphisms (and relative `S`-morphisms) from rational maps with
  empty indeterminacy locus.
* `ValuationRing.exists_unit_smul_mem_and_isUnit`: projective coordinate normalization rescaling a
  nonzero finite tuple over `Frac(R)` into `R` with at least one unit entry.
* `AlgebraicGeometry.Scheme.RationalMap.mem_domain_of_valuationRing_stalk`: pointwise valuative
  extension at any point `x : X` whose stalk `𝒪_{X, x}` is a valuation ring.
* `TauCeti.AlgebraicGeometry.IsNormalScheme.valuationRing_stalk_of_coheight_le_one`: stalks of
  points of specialization coheight at most `1` on a locally Noetherian normal scheme are
  valuation rings.
* `AlgebraicGeometry.Scheme.RationalMap.two_le_coheight_of_mem_indeterminacyLocus` and
  `AlgebraicGeometry.Scheme.RationalMap.indeterminacyLocus_eq_empty_of_topologicalKrullDim_le_one`:
  codimension-two bound on indeterminacy loci and global extension in Krull dimension at most `1`.
* `AlgebraicGeometry.Scheme.RationalMap.affineLineReciprocal`,
  `AlgebraicGeometry.Scheme.RationalMap.exists_indeterminacyLocus_eq_empty`, and
  `AlgebraicGeometry.Scheme.RationalMap.exists_indeterminacyLocus_nonempty`: separation of empty
  and nonempty indeterminacy loci on `Spec ℚ[X]`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Topology Polynomial

universe u

/-! ### Projective coordinate normalization over valuation rings -/

section ValuationRingTuple

/-- Given a valuation domain `R` with fraction field `K` and a finite family `f : ι → K` with at
least one nonzero coordinate, there exist a unit `c : Kˣ` and a family `g : ι → R` such that
`algebraMap R K (g i) = c * f i` for every `i : ι` and `g i₀` is a unit of `R` for some `i₀ : ι`. -/
theorem ValuationRing.exists_unit_smul_mem_and_isUnit
    {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {ι : Type*} [Finite ι] (f : ι → K) (hf : ∃ j, f j ≠ 0) :
    ∃ (c : Kˣ) (g : ι → R), (∀ i, algebraMap R K (g i) = (c : K) * f i) ∧
      ∃ i₀, IsUnit (g i₀) := by
  cases nonempty_fintype ι
  obtain ⟨j, hfj⟩ := hf
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨j, Finset.mem_univ j⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ ValuationRing.valuation R K (f i)) hne
  have hle : ∀ i, ∃ g : R, g • f i₀ = f i := fun i ↦ hi₀ i (Finset.mem_univ i)
  have hfi₀ : f i₀ ≠ 0 := by
    intro h0
    obtain ⟨g, hg⟩ := hle j
    rw [h0, smul_zero] at hg
    exact hfj hg.symm
  let gFun : ι → R := fun i ↦ (hle i).choose
  refine ⟨(Units.mk0 (f i₀) hfi₀)⁻¹, gFun, fun i ↦ ?_, i₀, ?_⟩
  · have hg : algebraMap R K (gFun i) * f i₀ = f i := by
      simpa [gFun, Algebra.smul_def] using (hle i).choose_spec
    calc
      algebraMap R K (gFun i) = (f i₀)⁻¹ * (algebraMap R K (gFun i) * f i₀) := by
        rw [mul_comm (algebraMap R K (gFun i)), inv_mul_cancel_left₀ hfi₀]
      _ = ((Units.mk0 (f i₀) hfi₀)⁻¹ : Kˣ) * f i := by simp [hg]
  · have hg : algebraMap R K (gFun i₀) * f i₀ = f i₀ := by
      simpa [gFun, Algebra.smul_def] using (hle i₀).choose_spec
    have h1 : algebraMap R K (gFun i₀) = algebraMap R K 1 := by
      apply mul_right_cancel₀ hfi₀
      rw [hg, map_one, one_mul]
    rw [IsFractionRing.injective R K h1]
    exact isUnit_one

end ValuationRingTuple

/-! ### Valuation-ring stalks at specialization coheight at most one -/

namespace TauCeti.AlgebraicGeometry

/-- On a locally Noetherian normal scheme `X`, the stalk `𝒪_{X, x}` at every point `x : X` of
specialization coheight `Order.coheight x ≤ 1` is a valuation ring (a field in coheight `0` and a
discrete valuation ring in coheight `1`). -/
theorem IsNormalScheme.valuationRing_stalk_of_coheight_le_one {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormalScheme X] {x : X} (hx : Order.coheight x ≤ 1) :
    ValuationRing (X.presheaf.stalk x) := by
  have hdim : ringKrullDim (X.presheaf.stalk x) ≤ 1 := by
    rw [ringKrullDim_stalk_eq_coheight]
    exact_mod_cast hx
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := Ring.krullDimLE_iff.mpr hdim
  have : IsPrincipalIdealRing (X.presheaf.stalk x) := .of_krullDimLE_one
  infer_instance

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

/-! ### Indeterminacy locus of a rational map -/

section IndeterminacyLocus

variable {X Y : Scheme.{u}}

/-- The indeterminacy locus of a rational map `f : X ⤏ Y`, defined as the complement in `X` of
its domain of definition `f.domain`. -/
def RationalMap.indeterminacyLocus (f : X ⤏ Y) : Set X :=
  (f.domain : Set X)ᶜ

/-- Unfolding lemma for the indeterminacy locus of a rational map `f : X ⤏ Y` as the complement
`(f.domain : Set X)ᶜ`. -/
theorem RationalMap.indeterminacyLocus_def (f : X ⤏ Y) :
    f.indeterminacyLocus = (f.domain : Set X)ᶜ := by
  rfl

/-- A point `x : X` belongs to `f.indeterminacyLocus` if and only if `x ∉ f.domain`. -/
@[simp, grind =]
theorem RationalMap.mem_indeterminacyLocus {f : X ⤏ Y} {x : X} :
    x ∈ f.indeterminacyLocus ↔ x ∉ f.domain := by
  rfl

/-- A point `x : X` does not belong to `f.indeterminacyLocus` if and only if `x ∈ f.domain`. -/
theorem RationalMap.notMem_indeterminacyLocus {f : X ⤏ Y} {x : X} :
    x ∉ f.indeterminacyLocus ↔ x ∈ f.domain := by
  rw [RationalMap.mem_indeterminacyLocus, not_not]

/-- The complement of the indeterminacy locus of `f : X ⤏ Y` is the underlying set of `f.domain`. -/
@[simp, grind =]
theorem RationalMap.compl_indeterminacyLocus (f : X ⤏ Y) :
    f.indeterminacyLocusᶜ = (f.domain : Set X) := by
  rw [RationalMap.indeterminacyLocus_def, compl_compl]

/-- The indeterminacy locus of any rational map `f : X ⤏ Y` is closed in `X`. -/
theorem RationalMap.isClosed_indeterminacyLocus (f : X ⤏ Y) :
    IsClosed f.indeterminacyLocus := by
  rw [RationalMap.indeterminacyLocus_def]
  exact f.domain.isOpen.isClosed_compl

/-- Because `f.domain` is topologically dense in `X`, the indeterminacy locus of `f : X ⤏ Y` has
empty interior (it is nowhere dense in `X`). -/
@[simp, grind =]
theorem RationalMap.interior_indeterminacyLocus_eq_empty (f : X ⤏ Y) :
    interior f.indeterminacyLocus = ∅ := by
  rw [RationalMap.indeterminacyLocus_def, interior_compl, f.dense_domain.closure_eq,
    Set.compl_univ]

/-- The indeterminacy locus of `f : X ⤏ Y` is empty if and only if `f` is defined on all of `X`. -/
@[simp, grind =]
theorem RationalMap.indeterminacyLocus_eq_empty_iff {f : X ⤏ Y} :
    f.indeterminacyLocus = ∅ ↔ f.domain = ⊤ := by
  rw [RationalMap.indeterminacyLocus_def, Set.compl_empty_iff, ← TopologicalSpace.Opens.coe_top,
    SetLike.coe_set_eq]

/-- Every global morphism `φ : X ⟶ Y` has domain of definition `⊤` when viewed as a rational map. -/
@[simp, grind =]
theorem RationalMap.domain_toRationalMap_eq_top (φ : X ⟶ Y) :
    φ.toRationalMap.domain = ⊤ :=
  top_unique φ.toPartialMap.le_domain_toRationalMap

/-- Every global morphism `φ : X ⟶ Y` has empty indeterminacy locus as a rational map. -/
@[simp, grind =]
theorem RationalMap.indeterminacyLocus_toRationalMap_eq_empty (φ : X ⟶ Y) :
    φ.toRationalMap.indeterminacyLocus = ∅ :=
  RationalMap.indeterminacyLocus_eq_empty_iff.mpr (RationalMap.domain_toRationalMap_eq_top φ)

/-- On a nonempty scheme `X`, the domain of definition of any rational map `f : X ⤏ Y` is
nonempty. -/
theorem RationalMap.domain_nonempty [Nonempty X] (f : X ⤏ Y) :
    (f.domain : Set X).Nonempty :=
  f.dense_domain.nonempty

/-- On a nonempty scheme `X`, the indeterminacy locus of any rational map `f : X ⤏ Y` is a proper
subset of `X`. -/
theorem RationalMap.indeterminacyLocus_ne_univ [Nonempty X] (f : X ⤏ Y) :
    f.indeterminacyLocus ≠ Set.univ := by
  rw [RationalMap.indeterminacyLocus_def, ne_eq, Set.compl_univ_iff]
  exact f.domain_nonempty.ne_empty

/-- On an irreducible scheme `X`, the generic point `genericPoint X` lies in the domain of
definition of every rational map `f : X ⤏ Y`. -/
theorem RationalMap.genericPoint_mem_domain [IrreducibleSpace X] (f : X ⤏ Y) :
    genericPoint X ∈ f.domain := by
  obtain ⟨x, hx⟩ := f.domain_nonempty
  exact (genericPoint_specializes x).mem_open f.domain.isOpen hx

/-- On an irreducible scheme `X`, the generic point `genericPoint X` never belongs to the
indeterminacy locus of `f : X ⤏ Y`. -/
theorem RationalMap.genericPoint_notMem_indeterminacyLocus [IrreducibleSpace X] (f : X ⤏ Y) :
    genericPoint X ∉ f.indeterminacyLocus :=
  RationalMap.notMem_indeterminacyLocus.mpr f.genericPoint_mem_domain

end IndeterminacyLocus

/-! ### Generic-point characterization of partial and rational maps out of integral schemes -/

section GenericPoint

variable {X Y S : Scheme.{u}} [IsIntegral X]

/-- Two partial maps out of an integral scheme `X` are equivalent if and only if they induce the
same morphism `Spec K(X) ⟶ Y` from the function field. -/
@[simp, grind =]
theorem PartialMap.equiv_iff_fromFunctionField_eq {g₁ g₂ : X.PartialMap Y} :
    g₁.equiv g₂ ↔ g₁.fromFunctionField = g₂.fromFunctionField := by
  refine ⟨fun h ↦ ?_, fun h ↦ PartialMap.equiv_of_fromSpecStalkOfMem_eq g₁ g₂ _ _ h⟩
  rw [← RationalMap.fromFunctionField_toRationalMap, ← RationalMap.fromFunctionField_toRationalMap,
    PartialMap.toRationalMap_eq_iff.mpr h]

/-- Two partial maps out of an integral scheme `X` determine the same rational map if and only if
they induce the same morphism `Spec K(X) ⟶ Y`. -/
theorem PartialMap.toRationalMap_eq_iff_fromFunctionField_eq {g₁ g₂ : X.PartialMap Y} :
    g₁.toRationalMap = g₂.toRationalMap ↔ g₁.fromFunctionField = g₂.fromFunctionField :=
  PartialMap.toRationalMap_eq_iff.trans PartialMap.equiv_iff_fromFunctionField_eq

/-- Restricting a rational map out of an integral scheme `X` to the generic point `Spec K(X)` is
injective. -/
theorem RationalMap.fromFunctionField_injective :
    Function.Injective (@RationalMap.fromFunctionField X Y _) :=
  fun f₁ f₂ h ↦ RationalMap.eq_of_fromFunctionField_eq f₁ f₂ h

/-- Two rational maps out of an integral scheme `X` induce the same morphism `Spec K(X) ⟶ Y` if
and only if they are equal. -/
@[simp, grind =]
theorem RationalMap.fromFunctionField_inj {f₁ f₂ : X ⤏ Y} :
    f₁.fromFunctionField = f₂.fromFunctionField ↔ f₁ = f₂ :=
  RationalMap.fromFunctionField_injective.eq_iff

/-- Evaluating `RationalMap.equivFunctionFieldOver` on an `S`-morphism `Spec K(X) ⟶ Y` recovers
`RationalMap.ofFunctionField`. -/
@[simp, grind =]
theorem RationalMap.coe_equivFunctionFieldOver_apply [Scheme.Over X S] [Scheme.Over Y S]
    [LocallyOfFiniteType (Y ↘ S)]
    (φ : { φ : Spec X.functionField ⟶ Y // φ ≫ Y ↘ S = X.fromSpecStalk _ ≫ X ↘ S }) :
    (RationalMap.equivFunctionFieldOver (X ↘ S) (Y ↘ S) φ : X ⤏ Y) =
      RationalMap.ofFunctionField (X ↘ S) (Y ↘ S) φ.1 φ.2 := by
  rfl

/-- Evaluating `RationalMap.equivFunctionFieldOver.symm` on an `S`-rational map `X ⤏ Y` recovers
its generic-point restriction `fromFunctionField`. -/
@[simp, grind =]
theorem RationalMap.coe_equivFunctionFieldOver_symm_apply [Scheme.Over X S] [Scheme.Over Y S]
    [LocallyOfFiniteType (Y ↘ S)] (f : { f : X ⤏ Y // f.IsOver (X ↘ S) (Y ↘ S) }) :
    ((RationalMap.equivFunctionFieldOver (X ↘ S) (Y ↘ S)).symm f : Spec X.functionField ⟶ Y) =
      f.1.fromFunctionField := by
  rfl

end GenericPoint

/-! ### Glued maximal representatives and global morphism recovery -/

section GluedMaximalRepresentative

variable {X Y S : Scheme.{u}} [IsReduced X] [Y.IsSeparated]

/-- From a reduced scheme `X` to a separated scheme `Y`, a partial map `g` has domain `f.domain`
and represents `f : X ⤏ Y` if and only if `g = f.toPartialMap`. -/
theorem RationalMap.eq_toPartialMap_iff {f : X ⤏ Y} {g : X.PartialMap Y} :
    g.domain = f.domain ∧ g.toRationalMap = f ↔ g = f.toPartialMap := by
  refine ⟨fun ⟨hdom, hrat⟩ ↦ ?_, fun h ↦
    ⟨h ▸ f.toPartialMap_domain, h ▸ f.toRationalMap_toPartialMap⟩⟩
  refine (PartialMap.equiv_iff_of_domain_eq_of_isSeparated (X ↘ ⊤_ Scheme) (Y ↘ ⊤_ Scheme)
    (hdom.trans f.toPartialMap_domain.symm)).mp ?_
  rw [← PartialMap.toRationalMap_eq_iff, hrat, f.toRationalMap_toPartialMap]

/-- Every rational map `f : X ⤏ Y` from a reduced scheme `X` to a separated scheme `Y` admits a
unique representative partial map whose domain equals `f.domain`, namely `f.toPartialMap`. -/
theorem RationalMap.existsUnique_partialMap_domain_eq (f : X ⤏ Y) :
    ∃! g : X.PartialMap Y, g.domain = f.domain ∧ g.toRationalMap = f :=
  ⟨f.toPartialMap, ⟨f.toPartialMap_domain, f.toRationalMap_toPartialMap⟩,
    fun _ hg ↦ RationalMap.eq_toPartialMap_iff.mp hg⟩

/-- A partial map `g : X.PartialMap Y` from a reduced scheme `X` to a separated scheme `Y`
represents `f : X ⤏ Y` if and only if `g.domain ≤ f.domain` and the restriction of `f.toPartialMap`
to `g.domain` agrees with `g`. -/
theorem RationalMap.toRationalMap_eq_iff_restrict_eq (f : X ⤏ Y) (g : X.PartialMap Y) :
    g.toRationalMap = f ↔
      ∃ hle : g.domain ≤ f.domain,
        (f.toPartialMap.restrict g.domain g.dense_domain
          (hle.trans_eq f.toPartialMap_domain.symm)).hom = g.hom := by
  constructor
  · intro hgf
    refine ⟨hgf ▸ g.le_domain_toRationalMap, ?_⟩
    subst hgf
    exact g.toPartialMap_toRationalMap_restrict
  · rintro ⟨hle, hhom⟩
    let hle' : g.domain ≤ f.toPartialMap.domain := hle.trans_eq f.toPartialMap_domain.symm
    have heqv : (f.toPartialMap.restrict g.domain g.dense_domain hle').equiv g :=
      ⟨g.domain, g.dense_domain, le_rfl, le_rfl, by
        rw [PartialMap.restrict_restrict_hom, PartialMap.restrict_id_hom]
        exact hhom⟩
    rw [← PartialMap.toRationalMap_eq_iff.mpr heqv, PartialMap.restrict_toRationalMap,
      f.toRationalMap_toPartialMap]

private lemma toRationalMap_injective_of_isReduced :
    Function.Injective (Hom.toRationalMap : (X ⟶ Y) → (X ⤏ Y)) := by
  intro φ₁ φ₂ h
  have heq : φ₁.toPartialMap.equiv φ₂.toPartialMap := PartialMap.toRationalMap_eq_iff.mp h
  have hhom : X.topIso.hom ≫ φ₁ = X.topIso.hom ≫ φ₂ := by
    have h1 : φ₁.toPartialMap.hom = φ₁.toPartialMap.domain.ι ≫ φ₂ :=
      (PartialMap.equiv_toPartialMap_iff_of_isSeparated (X ↘ ⊤_ Scheme) (Y ↘ ⊤_ Scheme)
        (Limits.terminal.hom_ext _ _)).mp heq
    have h2 : (⊤ : X.Opens).ι ≫ φ₂ = X.topIso.hom ≫ φ₂ := congrArg (· ≫ φ₂) X.topIso_hom.symm
    exact (Hom.toPartialMap_hom φ₁).symm.trans (h1.trans h2)
  exact (cancel_epi X.topIso.hom).mp hhom

/-- For a rational map `f : X ⤏ Y` from a reduced scheme `X` to a separated scheme `Y` with
`f.domain = ⊤`, the global morphism `f.toHom hf : X ⟶ Y` represents `f`. -/
@[simp, grind =]
theorem RationalMap.toRationalMap_toHom_of_isReduced (f : X ⤏ Y) (hf : f.domain = ⊤) :
    (f.toHom hf).toRationalMap = f := by
  let hle : (⊤ : X.Opens) ≤ f.toPartialMap.domain := (f.toPartialMap_domain.trans hf).ge
  let g : X.PartialMap Y := ⟨⊤, dense_univ, X.homOfLE hle ≫ f.toPartialMap.hom⟩
  have hg_eq : g = f.toPartialMap.restrict ⊤ dense_univ hle := rfl
  have hg1 : g.toRationalMap = f := by
    rw [hg_eq, PartialMap.restrict_toRationalMap, f.toRationalMap_toPartialMap]
  suffices hg2 : g.equiv (f.toHom hf).toPartialMap by
    rw [Hom.toRationalMap, ← PartialMap.toRationalMap_eq_iff.mpr hg2, hg1]
  refine (PartialMap.equiv_toPartialMap_iff_of_isSeparated (X ↘ ⊤_ Scheme) (Y ↘ ⊤_ Scheme)
    (Limits.terminal.hom_ext _ _)).mpr ?_
  change X.homOfLE hle ≫ f.toPartialMap.hom = (⊤ : X.Opens).ι ≫ f.toHom hf
  let ι : (∐ fun x : X ↦ Spec (X.presheaf.stalk x)) ⟶ X :=
    Sigma.desc fun x ↦ X.fromSpecStalk x
  have htop : X.topIso.inv ≫ (⊤ : X.Opens).ι = 𝟙 X := by
    rw [← cancel_epi X.topIso.hom, Iso.hom_inv_id_assoc]
    exact X.topIso_hom
  have hsurj : Function.Surjective (ι ≫ X.topIso.inv) := fun z ↦ by
    let p : Spec (X.presheaf.stalk z.1) := IsLocalRing.closedPoint (X.presheaf.stalk z.1)
    refine ⟨Sigma.ι (fun y : X ↦ Spec (X.presheaf.stalk y)) z.1 p, ?_⟩
    have hcomp : (Sigma.ι (fun y : X ↦ Spec (X.presheaf.stalk y)) z.1 ≫ ι ≫ X.topIso.inv) ≫
        (⊤ : X.Opens).ι = X.fromSpecStalk z.1 := by
      rw [← Category.assoc, Sigma.ι_comp_desc, Category.assoc, htop, Category.comp_id]
    apply Subtype.ext
    change ((Sigma.ι (fun y : X ↦ Spec (X.presheaf.stalk y)) z.1 ≫ ι ≫ X.topIso.inv) ≫
      (⊤ : X.Opens).ι) p = z.1
    rw [hcomp]
    exact Scheme.fromSpecStalk_closedPoint
  have hdom : IsDominant (ι ≫ X.topIso.inv) := ⟨hsurj.denseRange⟩
  refine @ext_of_isDominant _ _ _ _ _ _ _ (ι ≫ X.topIso.inv) hdom ?_
  ext x
  have hxtop : x ∈ (⊤ : X.Opens) := TopologicalSpace.Opens.mem_top x
  have hmem : X.fromSpecStalk x ≫ X.topIso.inv = (⊤ : X.Opens).fromSpecStalkOfMem x hxtop := by
    apply (cancel_mono (⊤ : X.Opens).ι).mp
    exact (Category.assoc _ _ _).trans
      ((congrArg (X.fromSpecStalk x ≫ ·) htop).trans
        ((Category.comp_id _).trans (Opens.fromSpecStalkOfMem_ι (⊤ : X.Opens) x hxtop).symm))
  calc
    Sigma.ι (fun y : X ↦ Spec (X.presheaf.stalk y)) x ≫ (ι ≫ X.topIso.inv) ≫
        (X.homOfLE hle ≫ f.toPartialMap.hom)
      = ((Sigma.ι (fun y : X ↦ Spec (X.presheaf.stalk y)) x ≫ ι) ≫ X.topIso.inv) ≫
          (X.homOfLE hle ≫ f.toPartialMap.hom) := by
        simp only [Category.assoc]
    _ = (f.toPartialMap.restrict ⊤ dense_univ hle).fromSpecStalkOfMem hxtop := by
        rw [Sigma.ι_comp_desc, hmem]
        rfl
    _ = f.toPartialMap.fromSpecStalkOfMem (hle (Set.mem_univ x)) :=
        f.toPartialMap.fromSpecStalkOfMem_restrict dense_univ hle hxtop
    _ = X.fromSpecStalk x ≫ f.toHom hf := (f.fromSpecStalk_toHom hf x).symm
    _ = (Sigma.ι (fun y : X ↦ Spec (X.presheaf.stalk y)) x ≫ ι) ≫
          (X.topIso.inv ≫ (⊤ : X.Opens).ι) ≫ f.toHom hf := by
        rw [Sigma.ι_comp_desc, htop, Category.id_comp]
    _ = Sigma.ι (fun y : X ↦ Spec (X.presheaf.stalk y)) x ≫ (ι ≫ X.topIso.inv) ≫
          (⊤ : X.Opens).ι ≫ f.toHom hf := by
        simp only [Category.assoc]

namespace RationalMap

/-- When `S` is separated and `f : X ⤏ Y` is an `S`-rational map from a reduced `S`-scheme `X` to
a separated `S`-scheme `Y` with `f.domain = ⊤`, the global morphism `f.toHom hf : X ⟶ Y` is an
`S`-morphism. -/
instance isOver_toHom [S.IsSeparated] [Scheme.Over X S] [Scheme.Over Y S]
    (f : X ⤏ Y) [f.IsOver (X ↘ S) (Y ↘ S)] (hf : f.domain = ⊤) : (f.toHom hf).IsOver S := by
  have hrat : (f.toHom hf).toPartialMap.toRationalMap.IsOver (X ↘ S) (Y ↘ S) := by
    change (f.toHom hf).toRationalMap.IsOver (X ↘ S) (Y ↘ S)
    rw [f.toRationalMap_toHom_of_isReduced hf]
    infer_instance
  have hpart : (f.toHom hf).toPartialMap.IsOver (X ↘ S) (Y ↘ S) :=
    (PartialMap.isOver_toRationalMap_iff_of_isSeparated (sX := X ↘ S) (sY := Y ↘ S)).mp hrat
  rw [Hom.isOver_iff]
  have hcomp : X.topIso.hom ≫ f.toHom hf ≫ Y ↘ S = X.topIso.hom ≫ X ↘ S := by
    have h1 : ((f.toHom hf).toPartialMap.compHom (Y ↘ S)).hom =
        (f.toHom hf).toPartialMap.domain.ι ≫ X ↘ S :=
      PartialMap.isOver_iff.mp hpart
    have h2 : (⊤ : X.Opens).ι ≫ X ↘ S = X.topIso.hom ≫ X ↘ S :=
      congrArg (· ≫ X ↘ S) X.topIso_hom.symm
    exact (Category.assoc X.topIso.hom (f.toHom hf) (Y ↘ S)).symm.trans (h1.trans h2)
  exact (cancel_epi X.topIso.hom).mp hcomp

end RationalMap

/-- A rational map `f : X ⤏ Y` from a reduced scheme `X` to a separated scheme `Y` has empty
indeterminacy locus if and only if it arises from some global morphism `φ : X ⟶ Y`. -/
theorem RationalMap.indeterminacyLocus_eq_empty_iff_exists_hom {f : X ⤏ Y} :
    f.indeterminacyLocus = ∅ ↔ ∃ φ : X ⟶ Y, φ.toRationalMap = f := by
  rw [RationalMap.indeterminacyLocus_eq_empty_iff]
  exact ⟨fun hf ↦ ⟨f.toHom hf, f.toRationalMap_toHom_of_isReduced hf⟩,
    fun ⟨φ, hφ⟩ ↦ hφ ▸ RationalMap.domain_toRationalMap_eq_top φ⟩

/-- A rational map `f : X ⤏ Y` from a reduced scheme `X` to a separated scheme `Y` has empty
indeterminacy locus if and only if it arises from a unique global morphism `φ : X ⟶ Y`. -/
theorem RationalMap.indeterminacyLocus_eq_empty_iff_existsUnique_hom {f : X ⤏ Y} :
    f.indeterminacyLocus = ∅ ↔ ∃! φ : X ⟶ Y, φ.toRationalMap = f := by
  rw [RationalMap.indeterminacyLocus_eq_empty_iff_exists_hom]
  exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, hφ, fun ψ hψ ↦ toRationalMap_injective_of_isReduced (hψ.trans hφ.symm)⟩,
    fun ⟨φ, hφ, _⟩ ↦ ⟨φ, hφ⟩⟩

/-- Over a separated base `S`, an `S`-rational map `f : X ⤏ Y` from a reduced `S`-scheme `X` to a
separated `S`-scheme `Y` has empty indeterminacy locus if and only if it arises from a unique
`S`-morphism `φ : X ⟶ Y`. -/
theorem RationalMap.indeterminacyLocus_eq_empty_iff_existsUnique_hom_over
    [S.IsSeparated] [Scheme.Over X S] [Scheme.Over Y S] (f : X ⤏ Y) [f.IsOver (X ↘ S) (Y ↘ S)] :
    f.indeterminacyLocus = ∅ ↔ ∃! φ : X ⟶ Y, φ.IsOver S ∧ φ.toRationalMap = f := by
  rw [RationalMap.indeterminacyLocus_eq_empty_iff]
  refine ⟨fun hf ↦ ⟨f.toHom hf, ⟨inferInstance, f.toRationalMap_toHom_of_isReduced hf⟩,
      fun ψ ⟨_, hψ⟩ ↦ toRationalMap_injective_of_isReduced
        (hψ.trans (f.toRationalMap_toHom_of_isReduced hf).symm)⟩,
    fun ⟨φ, ⟨_, hφ⟩, _⟩ ↦ hφ ▸ RationalMap.domain_toRationalMap_eq_top φ⟩

end GluedMaximalRepresentative

/-! ### Pointwise valuative extension and codimension-two indeterminacy -/

section PointwiseValuative

variable {X Y S : Scheme.{u}} [Scheme.Over X S] [Scheme.Over Y S] [IsIntegral X]
  [UniversallyClosed (Y ↘ S)] [LocallyOfFiniteType (Y ↘ S)]

/-- **Pointwise valuative extension**: for an `S`-rational map `f : X ⤏ Y` from an integral
`S`-scheme `X` to an `S`-scheme `Y` universally closed and locally of finite type over `S`, every
point `x : X` whose local ring `𝒪_{X, x}` is a valuation ring belongs to `f.domain`. -/
theorem RationalMap.mem_domain_of_valuationRing_stalk (f : X ⤏ Y) [f.IsOver (X ↘ S) (Y ↘ S)]
    {x : X} (hx : ValuationRing (X.presheaf.stalk x)) :
    x ∈ f.domain := by
  obtain ⟨g₀, hg₀, rfl⟩ := f.exists_partialMap_over (X ↘ S) (Y ↘ S)
  have hφ : g₀.fromFunctionField ≫ Y ↘ S = X.fromSpecStalk (genericPoint X) ≫ X ↘ S := by
    rw [PartialMap.fromFunctionField, PartialMap.fromSpecStalkOfMem, Category.assoc,
      g₀.over (X ↘ S) (Y ↘ S), Opens.fromSpecStalkOfMem_ι_assoc]
  have hηx : genericPoint X ⤳ x := (genericPoint_spec X).specializes (Set.mem_univ x)
  have hsq : CommSq g₀.fromFunctionField
      (Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)))
      (Y ↘ S) (X.fromSpecStalk x ≫ X ↘ S) :=
    ⟨by rw [hφ, ← SpecMap_stalkSpecializes_fromSpecStalk_assoc hηx]; rfl⟩
  obtain ⟨l, hl₁, hl₂⟩ := (UniversallyClosed.eq_valuativeCriterion.le _ _ (Y ↘ S) ‹_›).1
    { R := X.presheaf.stalk x, K := X.functionField, i₁ := g₀.fromFunctionField, i₂ := _,
      commSq := hsq } |>.exists_lift
  dsimp only at hl₁ hl₂
  let g := PartialMap.ofFromSpecStalk (X ↘ S) (Y ↘ S) l hl₂
  refine RationalMap.mem_domain.mpr ⟨g, PartialMap.mem_domain_ofFromSpecStalk _ _ _ _, ?_⟩
  refine RationalMap.eq_of_fromFunctionField_eq _ _ ?_
  rw [fromFunctionField_toRationalMap, fromFunctionField_toRationalMap, ← hl₁,
    ← PartialMap.fromSpecStalkOfMem_ofFromSpecStalk (X ↘ S) (Y ↘ S) l hl₂,
    ← g.SpecMap_stalkSpecializes_fromSpecStalkOfMem]
  rfl

/-- Any point `x : X` whose stalk `𝒪_{X, x}` is a valuation ring lies outside the indeterminacy
locus of `f : X ⤏ Y` when `Y ↘ S` is universally closed and locally of finite type. -/
theorem RationalMap.notMem_indeterminacyLocus_of_valuationRing_stalk (f : X ⤏ Y)
    [f.IsOver (X ↘ S) (Y ↘ S)] {x : X} (hx : ValuationRing (X.presheaf.stalk x)) :
    x ∉ f.indeterminacyLocus :=
  RationalMap.notMem_indeterminacyLocus.mpr (f.mem_domain_of_valuationRing_stalk (S := S) hx)

/-- If `𝒪_{X, x}` is a valuation ring, then the irreducible closed subset `closure {x}` is not
contained in the indeterminacy locus of `f : X ⤏ Y`. -/
theorem RationalMap.not_closure_singleton_subset_indeterminacyLocus_of_valuationRing_stalk
    (f : X ⤏ Y) [f.IsOver (X ↘ S) (Y ↘ S)] {x : X} (hx : ValuationRing (X.presheaf.stalk x)) :
    ¬ closure ({x} : Set X) ⊆ f.indeterminacyLocus :=
  fun hsub ↦ f.notMem_indeterminacyLocus_of_valuationRing_stalk (S := S) hx
    (hsub (subset_closure (Set.mem_singleton x)))

end PointwiseValuative

section CodimensionTwo

open TauCeti.AlgebraicGeometry

variable {X Y S : Scheme.{u}} [Scheme.Over X S] [Scheme.Over Y S] [IsIntegral X]
  [IsNormalScheme X] [IsLocallyNoetherian X] [UniversallyClosed (Y ↘ S)]
  [LocallyOfFiniteType (Y ↘ S)]

/-- On a normal locally Noetherian integral `S`-scheme `X`, every point `x : X` of specialization
coheight `Order.coheight x ≤ 1` lies in the domain of definition of any `S`-rational map
`f : X ⤏ Y` into a universally closed locally finite-type `S`-scheme `Y`. -/
theorem RationalMap.mem_domain_of_coheight_le_one (f : X ⤏ Y) [f.IsOver (X ↘ S) (Y ↘ S)] {x : X}
    (hx : Order.coheight x ≤ 1) :
    x ∈ f.domain :=
  f.mem_domain_of_valuationRing_stalk (S := S)
    (IsNormalScheme.valuationRing_stalk_of_coheight_le_one hx)

/-- **Codimension-two indeterminacy bound**: for an `S`-rational map `f : X ⤏ Y` from a normal
locally Noetherian integral `S`-scheme `X` into a universally closed locally finite-type `S`-scheme
`Y`, every point `x ∈ f.indeterminacyLocus` has specialization coheight `2 ≤ Order.coheight x`. -/
theorem RationalMap.two_le_coheight_of_mem_indeterminacyLocus (f : X ⤏ Y)
    [f.IsOver (X ↘ S) (Y ↘ S)] {x : X} (hx : x ∈ f.indeterminacyLocus) :
    2 ≤ Order.coheight x := by
  by_contra hlt
  have hle : Order.coheight x ≤ 1 := by
    rcases hx_top : Order.coheight x with _ | n
    · exact absurd (hx_top ▸ le_top) hlt
    · have h2 : ¬ (2 : ℕ∞) ≤ (n : ℕ∞) := fun h2n ↦ hlt (hx_top ▸ h2n)
      have hn2 : ¬ 2 ≤ n := fun h2n ↦ h2 (ENat.natCast_le_natCast.mpr h2n)
      exact ENat.natCast_le_natCast.mpr (Nat.lt_succ_iff.mp (not_le.mp hn2))
  exact (RationalMap.mem_indeterminacyLocus.mp hx) (f.mem_domain_of_coheight_le_one (S := S) hle)

/-- If a normal locally Noetherian integral `S`-scheme `X` has topological Krull dimension at most
`1`, then every `S`-rational map `f : X ⤏ Y` into a universally closed locally finite-type
`S`-scheme `Y` has empty indeterminacy locus. -/
theorem RationalMap.indeterminacyLocus_eq_empty_of_topologicalKrullDim_le_one
    (f : X ⤏ Y) [f.IsOver (X ↘ S) (Y ↘ S)] (hdim : topologicalKrullDim X ≤ 1) :
    f.indeterminacyLocus = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have h2 : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X :=
    (WithBot.coe_le_coe.mpr (f.two_le_coheight_of_mem_indeterminacyLocus (S := S) hx)).trans
      (TauCeti.coheight_le_topologicalKrullDim x)
  have hbad : (2 : WithBot ℕ∞) ≤ 1 := h2.trans hdim
  exact absurd hbad (by decide)

/-- If a normal locally Noetherian integral `S`-scheme `X` has topological Krull dimension at most
`1`, then every `S`-rational map `f : X ⤏ Y` into a universally closed locally finite-type
`S`-scheme `Y` is defined everywhere (`f.domain = ⊤`). -/
theorem RationalMap.domain_eq_top_of_topologicalKrullDim_le_one
    (f : X ⤏ Y) [f.IsOver (X ↘ S) (Y ↘ S)] (hdim : topologicalKrullDim X ≤ 1) :
    f.domain = ⊤ :=
  RationalMap.indeterminacyLocus_eq_empty_iff.mp
    (f.indeterminacyLocus_eq_empty_of_topologicalKrullDim_le_one (S := S) hdim)

end CodimensionTwo

/-! ### Separation witnesses on the rational affine line `Spec ℚ[X]` -/

section AffineLineWitnesses

/-- The closed origin `(X) ∈ Spec ℚ[X]` of the affine line over `ℚ`. -/
noncomputable def affineLineOrigin : Spec (.of ℚ[X]) :=
  ⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩

private lemma mem_basicOpen_X_iff (x : Spec (.of ℚ[X])) :
    x ∈ (Spec.map (CommRingCat.ofHom
      (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X]))))).opensRange ↔
      x ≠ affineLineOrigin := by
  let x' : PrimeSpectrum ℚ[X] := x
  let o' : PrimeSpectrum ℚ[X] :=
    ⟨Ideal.span {Polynomial.X},
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩
  have hmem : x ∈ (Spec.map (CommRingCat.ofHom
      (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X]))))).opensRange ↔
      x' ∈ PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X]) := by
    change x ∈ Set.range (Spec.map (CommRingCat.ofHom
      (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X]))))).base ↔ _
    have hrange := PrimeSpectrum.localization_away_comap_range
      (Localization.Away (Polynomial.X : ℚ[X])) (Polynomial.X : ℚ[X])
    exact Set.ext_iff.mp hrange x'
  have hne : (x ≠ affineLineOrigin) ↔ (x' ≠ o') := Iff.rfl
  refine hmem.trans ((PrimeSpectrum.mem_basicOpen (Polynomial.X : ℚ[X]) x').trans ?_)
  refine (not_iff_not.mpr ?_).trans hne.symm
  rw [PrimeSpectrum.ext_iff, ← Ideal.span_singleton_le_iff_mem]
  have hmax : (Ideal.span {Polynomial.X} : Ideal ℚ[X]).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  exact ⟨fun h ↦ (hmax.eq_of_le x'.isPrime.ne_top h).symm, fun h ↦ h.ge⟩

private lemma dense_basicOpen_X :
    Dense (((Spec.map (CommRingCat.ofHom
      (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X]))))).opensRange :
        (Spec (.of ℚ[X])).Opens) : Set (Spec (.of ℚ[X]))) := by
  refine (Spec.map (CommRingCat.ofHom
    (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X]))))).opensRange.isOpen.dense ?_
  let η : Spec (.of ℚ[X]) := ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨η, (mem_basicOpen_X_iff η).mpr ?_⟩
  intro h
  have hX : (Polynomial.X : ℚ[X]) ∈ (⊥ : Ideal ℚ[X]) := by
    have := congrArg (fun p : PrimeSpectrum ℚ[X] ↦ p.asIdeal) h
    dsimp [η, affineLineOrigin] at this
    rw [this]
    exact Ideal.mem_span_singleton_self Polynomial.X
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX)

private noncomputable def affineLineReciprocalPartialMap :
    (Spec (.of ℚ[X])).PartialMap (Spec (.of ℚ[X])) where
  domain := (Spec.map (CommRingCat.ofHom
    (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X]))))).opensRange
  dense_domain := dense_basicOpen_X
  hom := (IsOpenImmersion.isoOfRangeEq
      (Spec.map (CommRingCat.ofHom
        (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X]))))).opensRange.ι
      (Spec.map (CommRingCat.ofHom
        (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X])))))
      (Scheme.Opens.range_ι _)).hom ≫
    Spec.map (CommRingCat.ofHom
      (Polynomial.aeval (IsLocalization.Away.invSelf
        (S := Localization.Away (Polynomial.X : ℚ[X])) (Polynomial.X : ℚ[X]))).toRingHom)

/-- The reciprocal rational map `X ↦ X⁻¹` on the rational affine line `Spec ℚ[X]`, defined on the
dense basic open `D(X) = Spec ℚ[X, X⁻¹]`. -/
noncomputable def RationalMap.affineLineReciprocal : Spec (.of ℚ[X]) ⤏ Spec (.of ℚ[X]) :=
  affineLineReciprocalPartialMap.toRationalMap

private lemma affineLineOrigin_notMem_domain_affineLineReciprocal :
    affineLineOrigin ∉ RationalMap.affineLineReciprocal.domain := by
  intro hmem
  have hdom : RationalMap.affineLineReciprocal.domain = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = affineLineOrigin
    · exact hx ▸ hmem
    · exact affineLineReciprocalPartialMap.le_domain_toRationalMap ((mem_basicOpen_X_iff x).mpr hx)
  let Φ : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ[X]) :=
    RationalMap.affineLineReciprocal.toHom hdom
  have heq : Φ.toRationalMap = RationalMap.affineLineReciprocal :=
    RationalMap.toRationalMap_toHom RationalMap.affineLineReciprocal hdom
  have hhom : affineLineReciprocalPartialMap.hom =
      affineLineReciprocalPartialMap.domain.ι ≫ Φ := by
    refine (PartialMap.equiv_toPartialMap_iff_of_isSeparated (_ ↘ ⊤_ Scheme) (_ ↘ ⊤_ Scheme)
      (Limits.terminal.hom_ext _ _)).mp ?_
    exact PartialMap.toRationalMap_eq_iff.mp heq.symm
  obtain ⟨ψ, hψ⟩ : ∃ ψ : CommRingCat.of ℚ[X] ⟶ CommRingCat.of ℚ[X], Spec.map ψ = Φ :=
    ⟨Spec.preimage Φ, Spec.map_preimage Φ⟩
  let isoAway := IsOpenImmersion.isoOfRangeEq
    affineLineReciprocalPartialMap.domain.ι
    (Spec.map (CommRingCat.ofHom
      (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X])))))
    (Scheme.Opens.range_ι _)
  have hfac : isoAway.hom ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X])))) =
      affineLineReciprocalPartialMap.domain.ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hmap : Spec.map (CommRingCat.ofHom
      (Polynomial.aeval (IsLocalization.Away.invSelf
        (S := Localization.Away (Polynomial.X : ℚ[X])) (Polynomial.X : ℚ[X]))).toRingHom) =
      Spec.map (ψ ≫ CommRingCat.ofHom
        (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X])))) := by
    rw [Spec.map_comp, hψ, ← cancel_epi isoAway.hom, ← Category.assoc, hfac]
    exact hhom
  have hring := Spec.map_injective hmap
  have heval := congr($(hring).hom (Polynomial.X : ℚ[X]))
  simp only [CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
    CommRingCat.hom_comp, RingHom.comp_apply] at heval
  have hmul : algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X])) 1 =
      algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X]))
        (Polynomial.X * ψ.hom Polynomial.X) := by
    rw [map_one, map_mul, ← heval, IsLocalization.Away.mul_invSelf]
  have hinj : Function.Injective (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X]))) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))
  have hunit : IsUnit (Polynomial.X : ℚ[X]) :=
    isUnit_iff_exists_inv.mpr ⟨ψ.hom Polynomial.X, (hinj hmul).symm⟩
  exact Polynomial.not_isUnit_X hunit

private lemma opensRange_away_X_eq_basicOpen :
    (Spec.map (CommRingCat.ofHom
      (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X]))))).opensRange =
      (Spec (.of ℚ[X])).basicOpen ((Scheme.ΓSpecIso (.of ℚ[X])).inv Polynomial.X) := by
  refine SetLike.ext' ?_
  change Set.range (Spec.map (CommRingCat.ofHom
    (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X]))))).base = _
  refine (PrimeSpectrum.localization_away_comap_range
    (Localization.Away (Polynomial.X : ℚ[X])) (Polynomial.X : ℚ[X])).trans ?_
  exact congrArg SetLike.coe (basicOpen_eq_of_affine (R := .of ℚ[X]) Polynomial.X).symm

/-- The domain of definition of the reciprocal rational map `X ↦ X⁻¹` on `Spec ℚ[X]` is the basic
open `(Spec ℚ[X]).basicOpen ((ΓSpecIso ℚ[X]).inv X)` where `X` is invertible. -/
theorem RationalMap.domain_affineLineReciprocal :
    RationalMap.affineLineReciprocal.domain =
      (Spec (.of ℚ[X])).basicOpen ((Scheme.ΓSpecIso (.of ℚ[X])).inv Polynomial.X) := by
  refine le_antisymm ?_
    (opensRange_away_X_eq_basicOpen ▸ affineLineReciprocalPartialMap.le_domain_toRationalMap)
  intro x hx
  rw [← opensRange_away_X_eq_basicOpen, mem_basicOpen_X_iff]
  rintro rfl
  exact affineLineOrigin_notMem_domain_affineLineReciprocal hx

/-- The indeterminacy locus of the reciprocal rational map `X ↦ X⁻¹` on `Spec ℚ[X]` consists
precisely of the closed origin `(X)`. -/
@[simp, grind =]
theorem RationalMap.indeterminacyLocus_affineLineReciprocal :
    RationalMap.affineLineReciprocal.indeterminacyLocus = {affineLineOrigin} := by
  ext x
  rw [RationalMap.mem_indeterminacyLocus, RationalMap.domain_affineLineReciprocal,
    ← opensRange_away_X_eq_basicOpen, mem_basicOpen_X_iff, not_not, Set.mem_singleton_iff]

/-- The reciprocal rational map on `Spec ℚ[X]` has nonempty indeterminacy locus (showing that
universal closedness of the target cannot be omitted in valuative extension on curves). -/
theorem RationalMap.indeterminacyLocus_affineLineReciprocal_nonempty :
    RationalMap.affineLineReciprocal.indeterminacyLocus.Nonempty := by
  rw [RationalMap.indeterminacyLocus_affineLineReciprocal]
  exact Set.singleton_nonempty affineLineOrigin

/-- There exists a rational self-map of `Spec ℚ[X]` with empty indeterminacy locus. -/
theorem RationalMap.exists_indeterminacyLocus_eq_empty :
    ∃ f : Spec (.of ℚ[X]) ⤏ Spec (.of ℚ[X]), f.indeterminacyLocus = ∅ :=
  ⟨Hom.toRationalMap (𝟙 (Spec (.of ℚ[X]))), RationalMap.indeterminacyLocus_toRationalMap_eq_empty _⟩

/-- There exists a rational self-map of `Spec ℚ[X]` with nonempty indeterminacy locus. -/
theorem RationalMap.exists_indeterminacyLocus_nonempty :
    ∃ f : Spec (.of ℚ[X]) ⤏ Spec (.of ℚ[X]), f.indeterminacyLocus.Nonempty :=
  ⟨RationalMap.affineLineReciprocal, RationalMap.indeterminacyLocus_affineLineReciprocal_nonempty⟩

end AffineLineWitnesses

end AlgebraicGeometry.Scheme

end
