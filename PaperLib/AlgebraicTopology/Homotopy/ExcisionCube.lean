module

public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import TauCeti.Algebra.Homology.Cube.Basic
public import TauCeti.Algebra.Homology.Cube.MappingCone

/-!
# Cubical Diagrams, `n`-Excisive Functors, and Eilenberg–MacLane Cross-Effects

This module develops Goodwillie's cubical diagrams, Cartesian and split strongly coCartesian cubes
(in the sense of Johnson–McCarthy), `n`-excisive and reduced functors, Eilenberg–MacLane
cross-effects, the `0`-excisive constant characterization, and the `n`-excisive to
`(n + 1)`-excisive hierarchy, built on `CategoryTheory.Functor.cubeComplex` and
`CategoryTheory.Functor.cubeComplexMappingConeIsoAt`.

## Main declarations

* `GoodwillieCalculus.Cube`, `GoodwillieCalculus.IsCartesianCube`,
  `GoodwillieCalculus.IsCocartesianCube`, `GoodwillieCalculus.IsStronglyCocartesianCube`:
  `ι`-cubes `Finset ι ⥤ C`, cubically exact Cartesian cubes, punctured colimit coCartesian cubes,
  and split strongly coCartesian cubes.
* `GoodwillieCalculus.IsExcisive`, `GoodwillieCalculus.IsReducedFunctor`: `n`-excisive and reduced
  functors from an additive category with finite biproducts to an abelian category.
* `GoodwillieCalculus.crossEffectProjector`, `GoodwillieCalculus.crossEffect`: the `m`-th
  cross-effect idempotent projector and cross-effect object $\mathrm{cr}_m F(B_0, \dots, B_{m-1})$.
* `GoodwillieCalculus.crossEffect_vanishes_of_isExcisive`,
  `GoodwillieCalculus.isExcisive_iff_crossEffect_isZero`: `n`-excisiveness is equivalent to
  vanishing of the `(n + 1)`-st cross-effect.
* `GoodwillieCalculus.isExcisive_zero_iff_const`: a functor is `0`-excisive if and only if it is
  essentially constant.
* `GoodwillieCalculus.isExcisive_succ_of_isExcisive`: every `n`-excisive functor is
  `(n + 1)`-excisive.

## References

* T. G. Goodwillie, *Calculus II: Analytic functors*, K-Theory 5 (1991/92), no. 4, 295–332.
* T. G. Goodwillie, *Calculus III: Taylor series*, Geom. Topol. 7 (2003), 645–711.
* B. Johnson and R. McCarthy, *Derivatives of functors of additive categories*, Trans. Amer. Math.
  Soc. 356 (2004), no. 2, 757–803.
* S. Eilenberg and S. MacLane, *On the groups $H(\Pi, n)$, II*, Ann. of Math. (2) 60 (1954),
  49–139.
-/
@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Finset

namespace GoodwillieCalculus

universe v₁ v₂ u₁ u₂
private theorem hasBinaryBiproductsOfFinite {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] : HasBinaryBiproducts C :=
  hasBinaryBiproducts_of_finite_biproducts C

attribute [local instance] CategoryTheory.Limits.HasFiniteBiproducts.of_hasFiniteProducts
  hasBinaryBiproductsOfFinite

/-! ### 1. Cubes, Cartesian Cubes, CoCartesian Cubes, and Split Strongly CoCartesian Cubes -/

/-- An `ι`-cube in a category `C` is a functor from the subset poset `Finset ι` to `C`. -/
abbrev Cube (ι : Type*) (C : Type*) [Category* C] := Finset ι ⥤ C

/-- Canonical cocone on `{U : Finset ι // U ≠ Finset.univ}` with nadir `X.obj Finset.univ` induced
by an `ι`-cube `X : Cube ι C`. -/
def puncturedMaxCocone {ι : Type*} [Fintype ι] {C : Type*} [Category* C]
    (X : Cube ι C) : Cocone (ObjectProperty.ι (· ≠ (Finset.univ : Finset ι)) ⋙ X) where
  pt := X.obj Finset.univ
  ι :=
    { app U := X.map (homOfLE (Finset.subset_univ U.1))
      naturality _ _ _ := by
        dsimp
        rw [Category.comp_id, ← X.map_comp]
        rfl }

/-- An `ι`-cube `Y` in an abelian category `D` is **Cartesian** (derived/cubically exact) when its
signed cubical totalization `Y.cubeComplex` is acyclic in every cohomological degree. -/
def IsCartesianCube {ι : Type*} [Fintype ι] [LinearOrder ι] {D : Type*} [Category* D] [Abelian D]
    (Y : Cube ι D) : Prop :=
  Y.cubeComplex.Acyclic

@[grind =]
theorem isCartesianCube_iff {ι : Type*} [Fintype ι] [LinearOrder ι] {D : Type*} [Category* D]
    [Abelian D] (Y : Cube ι D) :
    IsCartesianCube Y ↔ Y.cubeComplex.Acyclic :=
  Iff.rfl

/-- An `ι`-cube `X` in `C` is **coCartesian** when `X(univ)` is a colimit of the punctured cube on
`{U : Finset ι // U ≠ Finset.univ}`. -/
def IsCocartesianCube {ι : Type*} [Fintype ι] {C : Type*} [Category* C] (X : Cube ι C) : Prop :=
  Nonempty (IsColimit (puncturedMaxCocone X))

@[grind =]
theorem isCocartesianCube_iff {ι : Type*} [Fintype ι] {C : Type*} [Category* C] (X : Cube ι C) :
    IsCocartesianCube X ↔ Nonempty (IsColimit (puncturedMaxCocone X)) := Iff.rfl

/-- Index type for the summands of a split strongly coCartesian cube at vertex `U : Finset ι`:
`none` indexes the base object `X₀` and `some a` (`a ∈ U`) indexes the `a`-th cofiber `B a`. -/
abbrev SplitCubeIdx {ι : Type*} (U : Finset ι) :=
  {o : Option ι // ∀ a : ι, o = some a → a ∈ U}

/-- Reducible summand selector sending `none` to `X₀` and `some a` to `B a`. -/
abbrev splitCubeSummand {ι : Type*} {C : Type*} (X₀ : C) (B : ι → C) (o : Option ι) : C :=
  Option.casesOn o X₀ B

/-- Underlying biproduct vertex $X_0 \oplus \bigoplus_{a \in U} B_a$ of `splitCube X₀ B` at `U`. -/
abbrev splitCubeObj {ι : Type*} [Fintype ι] {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] (X₀ : C) (B : ι → C) (U : Finset ι) : C :=
  ⨁ fun o : SplitCubeIdx U ↦ splitCubeSummand X₀ B o.1

/-- Canonical split strongly coCartesian `ι`-cube $U \mapsto X_0 \oplus \bigoplus_{a \in U} B_a$
generated by a base object `X₀ : C` and directional increments `B : ι → C`. -/
@[simps]
abbrev splitCube {ι : Type*} [Fintype ι] {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] (X₀ : C) (B : ι → C) : Cube ι C where
  obj U := splitCubeObj X₀ B U
  map {U V} h := biproduct.desc fun o ↦
    biproduct.ι (fun o' : SplitCubeIdx V ↦ splitCubeSummand X₀ B o'.1)
      ⟨o.1, fun a ha ↦ leOfHom h (o.2 a ha)⟩
  map_id _ := biproduct.hom_ext' _ _ fun _ ↦ by simp
  map_comp _ _ := biproduct.hom_ext' _ _ fun _ ↦ by simp

/-- An `ι`-cube `X` in an additive category `C` with finite biproducts is **split strongly
coCartesian** (with respect to split cofibrations, Johnson–McCarthy, *Trans. Amer. Math. Soc.*
356 (2004), §1) when it is naturally isomorphic to `splitCube X₀ B` for some base object `X₀` and
directional cofibers `B : ι → C`. This is the additive split-cofibration analogue of Goodwillie's
general 2-face strongly coCartesian cubes. -/
def IsStronglyCocartesianCube {ι : Type*} [Fintype ι] {C : Type*} [Category* C]
    [Preadditive C] [HasFiniteBiproducts C] (X : Cube ι C) : Prop :=
  ∃ (X₀ : C) (B : ι → C), Nonempty (X ≅ splitCube X₀ B)

theorem isStronglyCocartesianCube_iff {ι : Type*} [Fintype ι] {C : Type*}
    [Category* C] [Preadditive C] [HasFiniteBiproducts C] (X : Cube ι C) :
    IsStronglyCocartesianCube X ↔ ∃ (X₀ : C) (B : ι → C), Nonempty (X ≅ splitCube X₀ B) :=
  Iff.rfl
theorem isStronglyCocartesianCube_splitCube {ι : Type*} [Fintype ι] {C : Type*}
    [Category* C] [Preadditive C] [HasFiniteBiproducts C] (X₀ : C) (B : ι → C) :
    IsStronglyCocartesianCube (splitCube X₀ B) :=
  ⟨X₀, B, ⟨Iso.refl _⟩⟩
theorem IsStronglyCocartesianCube.of_iso {ι : Type*} [Fintype ι] {C : Type*}
    [Category* C] [Preadditive C] [HasFiniteBiproducts C] {X X' : Cube ι C}
    (hX : IsStronglyCocartesianCube X) (e : X ≅ X') : IsStronglyCocartesianCube X' := by
  obtain ⟨X₀, B, ⟨e₀⟩⟩ := hX
  exact ⟨X₀, B, ⟨e.symm ≪≫ e₀⟩⟩
theorem IsCartesianCube.of_iso {ι : Type*} [Fintype ι] [LinearOrder ι] {D : Type*} [Category* D]
    [Abelian D] {Y Y' : Cube ι D} (hY : IsCartesianCube Y) (e : Y ≅ Y') : IsCartesianCube Y' := by
  rw [IsCartesianCube, ← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at hY ⊢
  exact ObjectProperty.prop_of_iso (HomotopyCategory.subcategoryAcyclic D)
    ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).mapIso
      ((CategoryTheory.cubeComplexFunctor D ι).mapIso e)) hY

/-- Canonical zero object of an additive category `C` with finite biproducts, constructed as the
empty biproduct. -/
def canonicalZeroObj (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] : C :=
  ⨁ fun e : PEmpty.{1} ↦ PEmpty.elim e
theorem isZero_canonicalZeroObj (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] : IsZero (canonicalZeroObj C) := by
  rw [IsZero.iff_id_eq_zero]
  exact biproduct.hom_ext' _ _ fun e ↦ PEmpty.elim e

/-! ### 2. Retractions on `splitCube` and Explicit Cubical Contracting Homotopy -/

/-- Canonical inclusion of `splitCubeObj X₀ B U` into `splitCubeObj X₀ B Finset.univ`. -/
def splitIncl {ι : Type*} [Fintype ι] {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [HasFiniteBiproducts C] (X₀ : C) (B : ι → C) (U : Finset ι) :
    splitCubeObj X₀ B U ⟶ splitCubeObj X₀ B Finset.univ :=
  (splitCube X₀ B).map (homOfLE (Finset.subset_univ U))
theorem splitIncl_def {ι : Type*} [Fintype ι] {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [HasFiniteBiproducts C] (X₀ : C) (B : ι → C) (U : Finset ι) :
    splitIncl X₀ B U = biproduct.desc fun o : SplitCubeIdx U ↦
      biproduct.ι (fun o' : SplitCubeIdx (Finset.univ : Finset ι) ↦ splitCubeSummand X₀ B o'.1)
        ⟨o.1, fun a _ ↦ Finset.mem_univ a⟩ := rfl

/-- Canonical projection from `splitCubeObj X₀ B Finset.univ` onto `splitCubeObj X₀ B U`. -/
def splitProj {ι : Type*} [DecidableEq ι] [Fintype ι] {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [HasFiniteBiproducts C] (X₀ : C) (B : ι → C) (U : Finset ι) :
    splitCubeObj X₀ B Finset.univ ⟶ splitCubeObj X₀ B U :=
  biproduct.desc fun o ↦
    if h : ∀ a : ι, o.1 = some a → a ∈ U then
      biproduct.ι (fun o' : SplitCubeIdx U ↦ splitCubeSummand X₀ B o'.1) ⟨o.1, h⟩
    else (0 : splitCubeSummand X₀ B o.1 ⟶ splitCubeObj X₀ B U)
theorem splitProj_def {ι : Type*} [DecidableEq ι] [Fintype ι] {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [HasFiniteBiproducts C] (X₀ : C) (B : ι → C) (U : Finset ι) :
    splitProj X₀ B U = biproduct.desc fun o : SplitCubeIdx (Finset.univ : Finset ι) ↦
      if h : ∀ a : ι, o.1 = some a → a ∈ U then
        biproduct.ι (fun o' : SplitCubeIdx U ↦ splitCubeSummand X₀ B o'.1) ⟨o.1, h⟩
      else (0 : splitCubeSummand X₀ B o.1 ⟶ splitCubeObj X₀ B U) := rfl

/-- Idempotent retraction endomorphism `splitProj X₀ B U ≫ splitIncl X₀ B U` on
`splitCubeObj X₀ B Finset.univ` keeping summands in `U` and zeroing summands outside `U`. -/
def splitRetEndo {ι : Type*} [DecidableEq ι] [Fintype ι] {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [HasFiniteBiproducts C] (X₀ : C) (B : ι → C) (U : Finset ι) :
    splitCubeObj X₀ B Finset.univ ⟶ splitCubeObj X₀ B Finset.univ :=
  splitProj X₀ B U ≫ splitIncl X₀ B U
theorem splitRetEndo_def {ι : Type*} [DecidableEq ι] [Fintype ι] {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [HasFiniteBiproducts C] (X₀ : C) (B : ι → C) (U : Finset ι) :
    splitRetEndo X₀ B U = splitProj X₀ B U ≫ splitIncl X₀ B U := rfl

/-- Partial product of complementary coordinate-killing idempotents
$\prod_{j < k} (\mathbb{1} - F(\mathrm{splitRetEndo}(\mathrm{univ} \setminus \{j\})))$ on the top
vertex $F(\mathrm{splitCubeObj}\; X_0\; B\; \mathrm{univ})$. -/
def prefixKillProd (m : ℕ) {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasFiniteBiproducts C]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] (X₀ : C) (B : Fin m → C) (F : C ⥤ D) :
    ℕ → (F.obj (splitCubeObj X₀ B Finset.univ) ⟶ F.obj (splitCubeObj X₀ B Finset.univ))
  | 0 => 𝟙 _
  | k + 1 =>
    prefixKillProd m X₀ B F k ≫
      if hk : k < m then
        𝟙 _ - F.map (splitRetEndo X₀ B (Finset.univ.erase ⟨k, hk⟩))
      else 𝟙 _
@[simp]
theorem prefixKillProd_zero (m : ℕ) {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
    (X₀ : C) (B : Fin m → C) (F : C ⥤ D) : prefixKillProd m X₀ B F 0 = 𝟙 _ := rfl
theorem prefixKillProd_succ (m : ℕ) {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
    (X₀ : C) (B : Fin m → C) (F : C ⥤ D) (k : ℕ) :
    prefixKillProd m X₀ B F (k + 1) = prefixKillProd m X₀ B F k ≫
      if hk : k < m then 𝟙 _ - F.map (splitRetEndo X₀ B (Finset.univ.erase ⟨k, hk⟩)) else 𝟙 _ := rfl

section SplitCubeHomotopy

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasFiniteBiproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
@[reassoc]
theorem splitIncl_proj {ι : Type*} [DecidableEq ι] [Fintype ι] (X₀ : C) (B : ι → C)
    (U : Finset ι) :
    splitIncl X₀ B U ≫ splitProj X₀ B U = 𝟙 (splitCubeObj X₀ B U) :=
  biproduct.hom_ext' _ _ fun o ↦ by
    dsimp only [splitIncl, splitCube_map, splitProj]
    rw [biproduct.ι_desc_assoc, biproduct.ι_desc, dite_eq_left o.2, Category.comp_id]
@[reassoc]
theorem splitCube_map_eq_incl_proj {ι : Type*} [DecidableEq ι] [Fintype ι] (X₀ : C) (B : ι → C)
    {U V : Finset ι} (h : U ⊆ V) :
    (splitCube X₀ B).map (homOfLE h) = splitIncl X₀ B U ≫ splitProj X₀ B V := by
  have hcomp : (splitCube X₀ B).map (homOfLE h) ≫ splitIncl X₀ B V = splitIncl X₀ B U :=
    ((splitCube X₀ B).map_comp (homOfLE h) (homOfLE (Finset.subset_univ V))).symm
  rw [← hcomp, Category.assoc, splitIncl_proj, Category.comp_id]
@[reassoc]
theorem splitIncl_retEndo_of_subset {ι : Type*} [DecidableEq ι] [Fintype ι] (X₀ : C) (B : ι → C)
    {U V : Finset ι} (h : U ⊆ V) :
    splitIncl X₀ B U ≫ splitRetEndo X₀ B V = splitIncl X₀ B U := by
  rw [splitRetEndo, ← splitCube_map_eq_incl_proj_assoc X₀ B h]
  exact ((splitCube X₀ B).map_comp (homOfLE h) (homOfLE (Finset.subset_univ V))).symm
@[reassoc]
theorem splitRetEndo_proj_of_subset {ι : Type*} [DecidableEq ι] [Fintype ι] (X₀ : C) (B : ι → C)
    {U V : Finset ι} (h : V ⊆ U) :
    splitRetEndo X₀ B U ≫ splitProj X₀ B V = splitProj X₀ B V := by
  refine biproduct.hom_ext' _ _ fun o ↦ ?_
  dsimp only [splitRetEndo, splitProj, splitIncl, splitCube_map]
  rw [Category.assoc, biproduct.ι_desc_assoc]
  by_cases ho : ∀ a : ι, o.1 = some a → a ∈ U
  · rw [dite_eq_left ho, biproduct.ι_desc_assoc, biproduct.ι_desc]
  · rw [dite_eq_right ho, zero_comp, biproduct.ι_desc,
      dite_eq_right (fun hv ↦ ho fun b hb ↦ h (hv b hb))]

@[reassoc]
theorem splitRetEndo_comp {ι : Type*} [DecidableEq ι] [Fintype ι] (X₀ : C) (B : ι → C)
    (U V : Finset ι) :
    splitRetEndo X₀ B U ≫ splitRetEndo X₀ B V = splitRetEndo X₀ B (U ∩ V) := by
  refine biproduct.hom_ext' _ _ fun o ↦ ?_
  dsimp only [splitRetEndo, splitProj, splitIncl, splitCube_map]
  simp only [Category.assoc, biproduct.ι_desc_assoc]
  by_cases hU : ∀ a, o.1 = some a → a ∈ U
  · rw [dite_eq_left hU, biproduct.ι_desc_assoc, biproduct.ι_desc_assoc]
    by_cases hV : ∀ a, o.1 = some a → a ∈ V
    · have hUV : ∀ a, o.1 = some a → a ∈ U ∩ V :=
        fun a ha ↦ Finset.mem_inter.mpr ⟨hU a ha, hV a ha⟩
      rw [dite_eq_left hV, dite_eq_left hUV, biproduct.ι_desc, biproduct.ι_desc]
    · have hUV : ¬ ∀ a, o.1 = some a → a ∈ U ∩ V :=
        fun h ↦ hV fun a ha ↦ (Finset.mem_inter.mp (h a ha)).2
      rw [dite_eq_right hV, dite_eq_right hUV, zero_comp, zero_comp]
  · have hUV : ¬ ∀ a, o.1 = some a → a ∈ U ∩ V :=
      fun h ↦ hU fun a ha ↦ (Finset.mem_inter.mp (h a ha)).1
    rw [dite_eq_right hU, dite_eq_right hUV, zero_comp, zero_comp]
theorem prefixKillProd_comm_map_retEndo (m : ℕ) (X₀ : C) (B : Fin m → C) (F : C ⥤ D)
    (k : ℕ) (U : Finset (Fin m)) :
    prefixKillProd m X₀ B F k ≫ F.map (splitRetEndo X₀ B U) =
      F.map (splitRetEndo X₀ B U) ≫ prefixKillProd m X₀ B F k := by
  induction k with
  | zero => simp [prefixKillProd]
  | succ k ih =>
    dsimp only [prefixKillProd]
    split_ifs with hk
    · have hcomm_step : (𝟙 _ - F.map (splitRetEndo X₀ B (Finset.univ.erase ⟨k, hk⟩))) ≫
          F.map (splitRetEndo X₀ B U) =
          F.map (splitRetEndo X₀ B U) ≫
            (𝟙 _ - F.map (splitRetEndo X₀ B (Finset.univ.erase ⟨k, hk⟩))) := by
        rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
          ← F.map_comp, ← F.map_comp, splitRetEndo_comp, Finset.inter_comm, ← splitRetEndo_comp]
      rw [Category.assoc, hcomm_step, ← Category.assoc, ih, Category.assoc]
    · simpa using ih
private theorem prefixKillProd_telescope (m : ℕ) (X₀ : C) (B : Fin m → C) (F : C ⥤ D) :
    (∑ a : Fin m,
        prefixKillProd m X₀ B F a.1 ≫ F.map (splitRetEndo X₀ B (Finset.univ.erase a))) +
      prefixKillProd m X₀ B F m = 𝟙 _ := by
  suffices h : ∀ k : ℕ, k ≤ m →
      (∑ j ∈ Finset.range k,
        if hj : j < m then
          prefixKillProd m X₀ B F j ≫ F.map (splitRetEndo X₀ B (Finset.univ.erase ⟨j, hj⟩))
        else 0) + prefixKillProd m X₀ B F k = 𝟙 _ by
    have hm := h m le_rfl
    have hsum : (∑ j ∈ Finset.range m,
        if hj : j < m then
          prefixKillProd m X₀ B F j ≫ F.map (splitRetEndo X₀ B (Finset.univ.erase ⟨j, hj⟩))
        else 0) =
        ∑ a : Fin m,
          prefixKillProd m X₀ B F a.1 ≫ F.map (splitRetEndo X₀ B (Finset.univ.erase a)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun a _ ↦ dite_eq_left a.2
    rwa [hsum] at hm
  intro k hk
  induction k with
  | zero => simp [prefixKillProd]
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    rw [Finset.sum_range_succ, dite_eq_left hk_lt]
    dsimp only [prefixKillProd]
    rw [dite_eq_left hk_lt, Preadditive.comp_sub, Category.comp_id, ← ih (Nat.le_of_lt hk_lt)]
    abel
private theorem cubeOffDiagSign_cancel {m : ℕ} (U : Finset (Fin m)) {a a' : Fin m}
    (ha : a ∉ U) (ha' : a' ∉ U) (hne : a ≠ a') :
    ((-1 : ℤ) ^ #{b ∈ insert a' U | b < a}) * ((-1 : ℤ) ^ #{b ∈ insert a U | b < a'}) +
      ((-1 : ℤ) ^ #{b ∈ U | b < a'}) * ((-1 : ℤ) ^ #{b ∈ U | b < a}) = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hf₁ : {b ∈ insert a' U | b < a} = {b ∈ U | b < a} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hb, hba⟩ ↦ ⟨hb.resolve_left (by omega), hba⟩,
        fun ⟨hb, hba⟩ ↦ ⟨Or.inr hb, hba⟩⟩
    have hf₂ : {b ∈ insert a U | b < a'} = insert a {b ∈ U | b < a'} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hb, hba'⟩ ↦ hb.elim Or.inl (fun h ↦ Or.inr ⟨h, hba'⟩),
        fun hb ↦ hb.elim (fun h ↦ ⟨Or.inl h, h ▸ hlt⟩) (fun ⟨h, hba'⟩ ↦ ⟨Or.inr h, hba'⟩)⟩
    have ha_not : a ∉ {b ∈ U | b < a'} := fun h ↦ ha (Finset.mem_filter.mp h).1
    rw [hf₁, hf₂, Finset.card_insert_of_notMem ha_not, pow_succ]
    ring
  · have hf₁ : {b ∈ insert a' U | b < a} = insert a' {b ∈ U | b < a} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hb, hba⟩ ↦ hb.elim Or.inl (fun h ↦ Or.inr ⟨h, hba⟩),
        fun hb ↦ hb.elim (fun h ↦ ⟨Or.inl h, h ▸ hgt⟩) (fun ⟨h, hba⟩ ↦ ⟨Or.inr h, hba⟩)⟩
    have hf₂ : {b ∈ insert a U | b < a'} = {b ∈ U | b < a'} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hb, hba'⟩ ↦ ⟨hb.resolve_left (by omega), hba'⟩,
        fun ⟨hb, hba'⟩ ↦ ⟨Or.inr hb, hba'⟩⟩
    have ha'_not : a' ∉ {b ∈ U | b < a} := fun h ↦ ha' (Finset.mem_filter.mp h).1
    rw [hf₁, hf₂, Finset.card_insert_of_notMem ha'_not, pow_succ]
    ring
private def splitCubeHomotopyFun (m : ℕ) (X₀ : C) (B : Fin m → C) (F : C ⥤ D) (i j : ℤ) :
    ((splitCube X₀ B ⋙ F).cubeComplex).X i ⟶ ((splitCube X₀ B ⋙ F).cubeComplex).X j :=
  if hij : j + 1 = i then
    ((splitCube X₀ B ⋙ F).cubeComplexDesc fun T ↦
      ∑ a : T.1, ((-1 : ℤ) ^ #{b ∈ T.1.erase a.1 | b < a.1}) •
        (F.map (splitIncl X₀ B T.1) ≫ prefixKillProd m X₀ B F a.1.1 ≫
          F.map (splitProj X₀ B (T.1.erase a.1)) ≫
          (splitCube X₀ B ⋙ F).cubeComplexι ⟨T.1.erase a.1, by
            have hc : #(T.1.erase a.1) + 1 = #T.1 := Finset.card_erase_add_one a.2
            have hT : (#T.1 : ℤ) = i := T.2
            omega⟩))
  else 0
omit [Abelian D] in
private theorem map_splitProj_comp_eqToHom {m : ℕ} (X₀ : C) (B : Fin m → C) (F : C ⥤ D)
    {U V : Finset (Fin m)} (h : U = V) :
    F.map (splitProj X₀ B U) ≫ eqToHom (congrArg (splitCube X₀ B ⋙ F).obj h) =
      F.map (splitProj X₀ B V) := by
  subst h
  exact Category.comp_id _
private theorem splitCube_homotopy_comm (m : ℕ) (X₀ : C) (B : Fin m → C) (F : C ⥤ D)
    (hzero : prefixKillProd m X₀ B F m = 0) (r : ℤ) :
    HomologicalComplex.Hom.f (𝟙 ((splitCube X₀ B ⋙ F).cubeComplex)) r =
      dNext r (splitCubeHomotopyFun m X₀ B F) +
        prevD r (splitCubeHomotopyFun m X₀ B F) +
        HomologicalComplex.Hom.f
          (0 : (splitCube X₀ B ⋙ F).cubeComplex ⟶ (splitCube X₀ B ⋙ F).cubeComplex) r := by
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, q + 1 = r := ⟨r - 1, sub_add_cancel r 1⟩
  let Y : Cube (Fin m) D := splitCube X₀ B ⋙ F
  rw [HomologicalComplex.zero_f_apply, add_zero, HomologicalComplex.id_f,
    dNext_eq _ (rfl : (ComplexShape.up ℤ).Rel (q + 1) ((q + 1) + 1)),
    prevD_eq _ (rfl : (ComplexShape.up ℤ).Rel q (q + 1))]
  refine Y.cubeComplex_hom_ext fun S ↦ ?_
  refine Y.cubeComplex_hom_ext' fun S' ↦ ?_
  change (Y.cubeComplexι S ≫ 𝟙 (Y.cubeComplex.X (q + 1))) ≫ Y.cubeComplexπ S' =
    (Y.cubeComplexι S ≫
      (Y.cubeComplex.d (q + 1) ((q + 1) + 1) ≫
          splitCubeHomotopyFun m X₀ B F ((q + 1) + 1) (q + 1) +
        splitCubeHomotopyFun m X₀ B F (q + 1) q ≫ Y.cubeComplex.d q (q + 1))) ≫
      Y.cubeComplexπ S'
  rw [Category.comp_id, Preadditive.comp_add, Preadditive.add_comp]
  simp only [Category.assoc]
  have hcard_ei : ∀ (a : (S.1ᶜ : Finset (Fin m))) (a' : (insert a.1 S.1 : Finset (Fin m))),
      (#((insert a.1 S.1).erase a'.1) : ℤ) = q + 1 := fun a a' ↦ by
    have ha_not : a.1 ∉ S.1 := Finset.mem_compl.mp a.2
    have hcard1 : #(insert a.1 S.1) = #S.1 + 1 := Finset.card_insert_of_notMem ha_not
    have hcard2 : #((insert a.1 S.1).erase a'.1) + 1 = #(insert a.1 S.1) :=
      Finset.card_erase_add_one a'.2
    have hS : (#S.1 : ℤ) = q + 1 := S.2
    omega
  have hcard_ie : ∀ (a' : S.1) (a : ((S.1.erase a'.1)ᶜ : Finset (Fin m))),
      (#(insert a.1 (S.1.erase a'.1)) : ℤ) = q + 1 := fun a' a ↦ by
    have ha_not : a.1 ∉ S.1.erase a'.1 := Finset.mem_compl.mp a.2
    have hcard1 : #(insert a.1 (S.1.erase a'.1)) = #(S.1.erase a'.1) + 1 :=
      Finset.card_insert_of_notMem ha_not
    have hcard2 : #(S.1.erase a'.1) + 1 = #S.1 := Finset.card_erase_add_one a'.2
    have hS : (#S.1 : ℤ) = q + 1 := S.2
    omega
  have hdNext : Y.cubeComplexι S ≫
      Y.cubeComplex.d (q + 1) ((q + 1) + 1) ≫
        splitCubeHomotopyFun m X₀ B F ((q + 1) + 1) (q + 1) ≫
        Y.cubeComplexπ S' =
      ∑ a : (S.1ᶜ : Finset (Fin m)), ∑ a' : (insert a.1 S.1 : Finset (Fin m)),
        (((-1 : ℤ) ^ #{b ∈ S.1 | b < a.1}) *
          ((-1 : ℤ) ^ #{b ∈ (insert a.1 S.1).erase a'.1 | b < a'.1})) •
          (F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F a'.1.1 ≫
            F.map (splitProj X₀ B ((insert a.1 S.1).erase a'.1)) ≫
            Y.cubeComplexι ⟨(insert a.1 S.1).erase a'.1, hcard_ei a a'⟩ ≫
              Y.cubeComplexπ S') := by
    rw [Y.ι_cubeComplex_d_assoc, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Preadditive.zsmul_comp, Category.assoc, splitCubeHomotopyFun]
    change (-1 : ℤ) ^ #{b ∈ S.1 | b < a.1} •
      (Y.map (homOfLE (S.1.subset_insert a.1)) ≫
        Y.cubeComplexι ⟨insert a.1 S.1, _⟩ ≫
        (Y.cubeComplexDesc fun T ↦ _) ≫ Y.cubeComplexπ S') = _
    rw [Y.ι_cubeComplexDesc_assoc]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_smul, Category.assoc]
    congr 1
    have hmap : Y.map (homOfLE (S.1.subset_insert a.1)) ≫
        F.map (splitIncl X₀ B (insert a.1 S.1)) = F.map (splitIncl X₀ B S.1) := by
      change F.map ((splitCube X₀ B).map (homOfLE (S.1.subset_insert a.1))) ≫
          F.map (splitIncl X₀ B (insert a.1 S.1)) = F.map (splitIncl X₀ B S.1)
      rw [← F.map_comp]
      exact congrArg F.map
        (((splitCube X₀ B).map_comp (homOfLE (S.1.subset_insert a.1))
          (homOfLE (Finset.subset_univ (insert a.1 S.1)))).symm)
    rw [reassoc_of% hmap]
  have hprevD : Y.cubeComplexι S ≫
      splitCubeHomotopyFun m X₀ B F (q + 1) q ≫ Y.cubeComplex.d q (q + 1) ≫
        Y.cubeComplexπ S' =
      ∑ a' : S.1, ∑ a : ((S.1.erase a'.1)ᶜ : Finset (Fin m)),
        (((-1 : ℤ) ^ #{b ∈ S.1.erase a'.1 | b < a'.1}) *
          ((-1 : ℤ) ^ #{b ∈ S.1.erase a'.1 | b < a.1})) •
          (F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F a'.1.1 ≫
            F.map (splitRetEndo X₀ B (S.1.erase a'.1)) ≫
            F.map (splitProj X₀ B (insert a.1 (S.1.erase a'.1))) ≫
            Y.cubeComplexι ⟨insert a.1 (S.1.erase a'.1), hcard_ie a' a⟩ ≫
              Y.cubeComplexπ S') := by
    rw [splitCubeHomotopyFun, dite_eq_left (rfl : q + 1 = q + 1)]
    change Y.cubeComplexι S ≫
      (Y.cubeComplexDesc fun T ↦
        ∑ a : T.1, ((-1 : ℤ) ^ #{b ∈ T.1.erase a.1 | b < a.1}) •
          (F.map (splitIncl X₀ B T.1) ≫ prefixKillProd m X₀ B F a.1.1 ≫
            F.map (splitProj X₀ B (T.1.erase a.1)) ≫
            Y.cubeComplexι ⟨T.1.erase a.1, _⟩)) ≫
      Y.cubeComplex.d q (q + 1) ≫ Y.cubeComplexπ S' = _
    rw [Y.ι_cubeComplexDesc_assoc, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    simp only [Preadditive.zsmul_comp, Category.assoc]
    rw [Y.ι_cubeComplex_d_assoc]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_smul, Category.assoc]
    congr 1
    have hmap : F.map (splitProj X₀ B (S.1.erase a'.1)) ≫
        Y.map (homOfLE ((S.1.erase a'.1).subset_insert a.1)) =
        F.map (splitRetEndo X₀ B (S.1.erase a'.1)) ≫
          F.map (splitProj X₀ B (insert a.1 (S.1.erase a'.1))) := by
      change F.map (splitProj X₀ B (S.1.erase a'.1)) ≫
          F.map ((splitCube X₀ B).map (homOfLE ((S.1.erase a'.1).subset_insert a.1))) = _
      rw [← F.map_comp, ← F.map_comp, splitCube_map_eq_incl_proj, ← Category.assoc, splitRetEndo]
    rw [reassoc_of% hmap]
  rw [hdNext, hprevD]
  by_cases hSS' : S = S'
  · subst hSS'
    rw [Y.cubeComplexι_π_self]
    have hd_diag :
        (∑ a : (S.1ᶜ : Finset (Fin m)), ∑ a' : (insert a.1 S.1 : Finset (Fin m)),
          (((-1 : ℤ) ^ #{b ∈ S.1 | b < a.1}) *
            ((-1 : ℤ) ^ #{b ∈ (insert a.1 S.1).erase a'.1 | b < a'.1})) •
            (F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F a'.1.1 ≫
              F.map (splitProj X₀ B ((insert a.1 S.1).erase a'.1)) ≫
              Y.cubeComplexι ⟨(insert a.1 S.1).erase a'.1, hcard_ei a a'⟩ ≫
                Y.cubeComplexπ S)) =
        ∑ a : (S.1ᶜ : Finset (Fin m)),
          F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F a.1.1 ≫
            F.map (splitRetEndo X₀ B (Finset.univ.erase a.1)) ≫ F.map (splitProj X₀ B S.1) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha_not : a.1 ∉ S.1 := Finset.mem_compl.mp a.2
      rw [Finset.sum_eq_single ⟨a.1, Finset.mem_insert_self a.1 S.1⟩]
      · dsimp only
        have herase : (insert a.1 S.1).erase a.1 = S.1 := Finset.erase_insert ha_not
        have hsign : ((-1 : ℤ) ^ #{b ∈ S.1 | b < a.1}) *
            ((-1 : ℤ) ^ #{b ∈ (insert a.1 S.1).erase a.1 | b < a.1}) = 1 := by
          rw [herase, ← pow_add, ← two_mul, pow_mul]; norm_num
        rw [hsign, one_smul]
        have hπ : Y.cubeComplexι ⟨(insert a.1 S.1).erase a.1,
            hcard_ei a ⟨a.1, Finset.mem_insert_self a.1 S.1⟩⟩ ≫ Y.cubeComplexπ S =
            eqToHom (congrArg Y.obj herase) := by
          rw [Y.cubeComplexι_π, dite_eq_left (Subtype.ext herase)]
        rw [hπ, map_splitProj_comp_eqToHom X₀ B F herase]
        have hret_proj : F.map (splitRetEndo X₀ B (Finset.univ.erase a.1)) ≫
            F.map (splitProj X₀ B S.1) = F.map (splitProj X₀ B S.1) := by
          rw [← F.map_comp, splitRetEndo_proj_of_subset X₀ B
            (Finset.subset_erase.mpr ⟨Finset.subset_univ S.1, ha_not⟩)]
        rw [hret_proj]
      · intro a' _ hne
        rw [Y.cubeComplexι_π_of_ne, comp_zero, comp_zero, comp_zero, smul_zero]
        intro heq
        have hset : (insert a.1 S.1).erase a'.1 = S.1 := congrArg Subtype.val heq
        have ha_mem : a.1 ∈ (insert a.1 S.1).erase a'.1 :=
          Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h.symm), Finset.mem_insert_self a.1 S.1⟩
        rw [hset] at ha_mem
        exact ha_not ha_mem
      · intro hfalse; exact absurd (Finset.mem_univ _) hfalse
    have hp_diag :
        (∑ a' : S.1, ∑ a : ((S.1.erase a'.1)ᶜ : Finset (Fin m)),
          (((-1 : ℤ) ^ #{b ∈ S.1.erase a'.1 | b < a'.1}) *
            ((-1 : ℤ) ^ #{b ∈ S.1.erase a'.1 | b < a.1})) •
            (F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F a'.1.1 ≫
              F.map (splitRetEndo X₀ B (S.1.erase a'.1)) ≫
              F.map (splitProj X₀ B (insert a.1 (S.1.erase a'.1))) ≫
              Y.cubeComplexι ⟨insert a.1 (S.1.erase a'.1), hcard_ie a' a⟩ ≫
                Y.cubeComplexπ S)) =
        ∑ a' : S.1,
          F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F a'.1.1 ≫
            F.map (splitRetEndo X₀ B (Finset.univ.erase a'.1)) ≫ F.map (splitProj X₀ B S.1) := by
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_eq_single ⟨a'.1, Finset.mem_compl.mpr (Finset.notMem_erase a'.1 S.1)⟩]
      · dsimp only
        have hins : insert a'.1 (S.1.erase a'.1) = S.1 := Finset.insert_erase a'.2
        have hsign : ((-1 : ℤ) ^ #{b ∈ S.1.erase a'.1 | b < a'.1}) *
            ((-1 : ℤ) ^ #{b ∈ S.1.erase a'.1 | b < a'.1}) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        rw [hsign, one_smul]
        have hπ : Y.cubeComplexι ⟨insert a'.1 (S.1.erase a'.1),
            hcard_ie a' ⟨a'.1, Finset.mem_compl.mpr (Finset.notMem_erase a'.1 S.1)⟩⟩ ≫
              Y.cubeComplexπ S = eqToHom (congrArg Y.obj hins) := by
          rw [Y.cubeComplexι_π, dite_eq_left (Subtype.ext hins)]
        rw [hπ, map_splitProj_comp_eqToHom X₀ B F hins]
        have hret_eq : F.map (splitRetEndo X₀ B (S.1.erase a'.1)) ≫ F.map (splitProj X₀ B S.1) =
            F.map (splitRetEndo X₀ B (Finset.univ.erase a'.1)) ≫ F.map (splitProj X₀ B S.1) := by
          have hinter : Finset.univ.erase a'.1 ∩ S.1 = S.1.erase a'.1 := by
            ext x; simp
          rw [← F.map_comp, ← F.map_comp]
          conv_rhs =>
            rw [← splitRetEndo_proj_of_subset X₀ B (subset_refl S.1), ← Category.assoc,
              splitRetEndo_comp, hinter]
        rw [hret_eq]
      · intro a _ hne
        rw [Y.cubeComplexι_π_of_ne, comp_zero, comp_zero, comp_zero, comp_zero, smul_zero]
        intro heq
        have hset : insert a.1 (S.1.erase a'.1) = S.1 := congrArg Subtype.val heq
        have ha'_mem : a'.1 ∈ insert a.1 (S.1.erase a'.1) := by rw [hset]; exact a'.2
        rcases Finset.mem_insert.mp ha'_mem with heq_a | hmem_er
        · exact hne (Subtype.ext heq_a.symm)
        · exact Finset.notMem_erase a'.1 S.1 hmem_er
      · intro hfalse; exact absurd (Finset.mem_univ _) hfalse
    rw [hd_diag, hp_diag]
    have hcomb :
        (∑ a : (S.1ᶜ : Finset (Fin m)),
          F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F a.1.1 ≫
            F.map (splitRetEndo X₀ B (Finset.univ.erase a.1)) ≫ F.map (splitProj X₀ B S.1)) +
        (∑ a' : S.1,
          F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F a'.1.1 ≫
            F.map (splitRetEndo X₀ B (Finset.univ.erase a'.1)) ≫ F.map (splitProj X₀ B S.1)) =
        F.map (splitIncl X₀ B S.1) ≫
          (∑ c : Fin m,
            prefixKillProd m X₀ B F c.1 ≫ F.map (splitRetEndo X₀ B (Finset.univ.erase c))) ≫
          F.map (splitProj X₀ B S.1) := by
      let term : Fin m → (Y.obj S.1 ⟶ Y.obj S.1) := fun c ↦
        F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F c.1 ≫
          F.map (splitRetEndo X₀ B (Finset.univ.erase c)) ≫ F.map (splitProj X₀ B S.1)
      change (∑ a : (S.1ᶜ : Finset (Fin m)), term a.1) + (∑ a' : S.1, term a'.1) = _
      rw [Finset.sum_coe_sort S.1ᶜ term, Finset.sum_coe_sort S.1 term,
        add_comm (∑ i ∈ S.1ᶜ, term i) (∑ i ∈ S.1, term i),
        Finset.sum_add_sum_compl, Preadditive.sum_comp, Preadditive.comp_sum]
      simp only [term, Category.assoc]
    rw [hcomb]
    have htel := prefixKillProd_telescope m X₀ B F
    rw [hzero, add_zero] at htel
    rw [htel, Category.id_comp, ← F.map_comp, splitIncl_proj, F.map_id]
    rfl
  · rw [Y.cubeComplexι_π_of_ne hSS']
    by_cases hswap : ∃ (a : Fin m) (a' : Fin m),
        a ∉ S.1 ∧ a' ∈ S.1 ∧ insert a (S.1.erase a') = S'.1
    · obtain ⟨a₀, a'₀, ha₀_not, ha'₀_mem, hS'_eq⟩ := hswap
      have hne₀ : a₀ ≠ a'₀ := fun h ↦ ha₀_not (h ▸ ha'₀_mem)
      have herase_ins : (insert a₀ S.1).erase a'₀ = insert a₀ (S.1.erase a'₀) :=
        Finset.erase_insert_of_ne hne₀
      have hd_off :
          (∑ a : (S.1ᶜ : Finset (Fin m)), ∑ a' : (insert a.1 S.1 : Finset (Fin m)),
            (((-1 : ℤ) ^ #{b ∈ S.1 | b < a.1}) *
              ((-1 : ℤ) ^ #{b ∈ (insert a.1 S.1).erase a'.1 | b < a'.1})) •
              (F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F a'.1.1 ≫
                F.map (splitProj X₀ B ((insert a.1 S.1).erase a'.1)) ≫
                Y.cubeComplexι ⟨(insert a.1 S.1).erase a'.1, hcard_ei a a'⟩ ≫
                  Y.cubeComplexπ S')) =
          (((-1 : ℤ) ^ #{b ∈ S.1 | b < a₀}) *
            ((-1 : ℤ) ^ #{b ∈ insert a₀ (S.1.erase a'₀) | b < a'₀})) •
            (F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F a'₀.1 ≫
              F.map (splitProj X₀ B S'.1)) := by
        rw [Finset.sum_eq_single ⟨a₀, Finset.mem_compl.mpr ha₀_not⟩]
        · dsimp only
          rw [Finset.sum_eq_single ⟨a'₀, Finset.mem_insert_of_mem ha'₀_mem⟩]
          · dsimp only
            have hT : (insert a₀ S.1).erase a'₀ = S'.1 := herase_ins.trans hS'_eq
            have hπ : Y.cubeComplexι ⟨(insert a₀ S.1).erase a'₀,
                hcard_ei ⟨a₀, Finset.mem_compl.mpr ha₀_not⟩
                  ⟨a'₀, Finset.mem_insert_of_mem ha'₀_mem⟩⟩ ≫ Y.cubeComplexπ S' =
                eqToHom (congrArg Y.obj hT) := by
              rw [Y.cubeComplexι_π, dite_eq_left (Subtype.ext hT)]
            rw [hπ, map_splitProj_comp_eqToHom X₀ B F hT, herase_ins]
          · intro a' _ hne'
            rw [Y.cubeComplexι_π_of_ne, comp_zero, comp_zero, comp_zero, smul_zero]
            intro heq
            have hset : (insert a₀ S.1).erase a'.1 = (insert a₀ S.1).erase a'₀ :=
              (congrArg Subtype.val heq).trans (herase_ins.trans hS'_eq).symm
            have ha'₀_in : a'₀ ∈ (insert a₀ S.1).erase a'.1 :=
              Finset.mem_erase.mpr ⟨fun h ↦ hne' (Subtype.ext h.symm),
                Finset.mem_insert_of_mem ha'₀_mem⟩
            rw [hset] at ha'₀_in
            exact Finset.notMem_erase a'₀ _ ha'₀_in
          · intro hf; exact absurd (Finset.mem_univ _) hf
        · intro a _ hne_a
          refine Finset.sum_eq_zero fun a' _ ↦ ?_
          rw [Y.cubeComplexι_π_of_ne, comp_zero, comp_zero, comp_zero, smul_zero]
          intro heq
          have hset : (insert a.1 S.1).erase a'.1 = insert a₀ (S.1.erase a'₀) :=
            (congrArg Subtype.val heq).trans hS'_eq.symm
          have ha₀_in : a₀ ∈ (insert a.1 S.1).erase a'.1 := by
            rw [hset]; exact Finset.mem_insert_self a₀ _
          have ha₀_ins : a₀ ∈ insert a.1 S.1 := Finset.mem_of_mem_erase ha₀_in
          rcases Finset.mem_insert.mp ha₀_ins with heq_a | hmemS
          · exact hne_a (Subtype.ext heq_a.symm)
          · exact ha₀_not hmemS
        · intro hf; exact absurd (Finset.mem_univ _) hf
      have hp_off :
          (∑ a' : S.1, ∑ a : ((S.1.erase a'.1)ᶜ : Finset (Fin m)),
            (((-1 : ℤ) ^ #{b ∈ S.1.erase a'.1 | b < a'.1}) *
              ((-1 : ℤ) ^ #{b ∈ S.1.erase a'.1 | b < a.1})) •
              (F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F a'.1.1 ≫
                F.map (splitRetEndo X₀ B (S.1.erase a'.1)) ≫
                F.map (splitProj X₀ B (insert a.1 (S.1.erase a'.1))) ≫
                Y.cubeComplexι ⟨insert a.1 (S.1.erase a'.1), hcard_ie a' a⟩ ≫
                  Y.cubeComplexπ S')) =
          (((-1 : ℤ) ^ #{b ∈ S.1.erase a'₀ | b < a'₀}) *
            ((-1 : ℤ) ^ #{b ∈ S.1.erase a'₀ | b < a₀})) •
            (F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F a'₀.1 ≫
              F.map (splitProj X₀ B S'.1)) := by
        rw [Finset.sum_eq_single ⟨a'₀, ha'₀_mem⟩]
        · dsimp only
          have ha₀_not_er : a₀ ∉ S.1.erase a'₀ := fun h ↦ ha₀_not (Finset.mem_of_mem_erase h)
          rw [Finset.sum_eq_single ⟨a₀, Finset.mem_compl.mpr ha₀_not_er⟩]
          · dsimp only
            have hπ : Y.cubeComplexι ⟨insert a₀ (S.1.erase a'₀),
                hcard_ie ⟨a'₀, ha'₀_mem⟩ ⟨a₀, Finset.mem_compl.mpr ha₀_not_er⟩⟩ ≫
                  Y.cubeComplexπ S' = eqToHom (congrArg Y.obj hS'_eq) := by
              rw [Y.cubeComplexι_π, dite_eq_left (Subtype.ext hS'_eq)]
            rw [hπ, map_splitProj_comp_eqToHom X₀ B F hS'_eq]
            congr 1
            have habsorb : F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F a'₀.1 ≫
                F.map (splitRetEndo X₀ B (S.1.erase a'₀)) ≫ F.map (splitProj X₀ B S'.1) =
                F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F a'₀.1 ≫
                  F.map (splitProj X₀ B S'.1) := by
              have hsub_S : S.1.erase a'₀ = S.1 ∩ Finset.univ.erase a'₀ := by
                ext x
                simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_univ, true_and, and_comm]
              have ha'₀_not_S' : a'₀ ∉ S'.1 := by
                rw [← hS'_eq]
                intro hmem
                rcases Finset.mem_insert.mp hmem with heq_a | hmem_er
                · exact hne₀ heq_a.symm
                · exact Finset.notMem_erase a'₀ S.1 hmem_er
              have hsub_S' : S'.1 ⊆ Finset.univ.erase a'₀ :=
                Finset.subset_erase.mpr ⟨Finset.subset_univ S'.1, ha'₀_not_S'⟩
              rw [hsub_S, ← splitRetEndo_comp, F.map_comp, Category.assoc,
                reassoc_of% (prefixKillProd_comm_map_retEndo m X₀ B F a'₀.1 S.1)]
              have hfixL : F.map (splitIncl X₀ B S.1) ≫ F.map (splitRetEndo X₀ B S.1) =
                  F.map (splitIncl X₀ B S.1) := by
                rw [← F.map_comp, splitIncl_retEndo_of_subset X₀ B (subset_refl S.1)]
              have hfixR : F.map (splitRetEndo X₀ B (Finset.univ.erase a'₀)) ≫
                  F.map (splitProj X₀ B S'.1) = F.map (splitProj X₀ B S'.1) := by
                rw [← F.map_comp, splitRetEndo_proj_of_subset X₀ B hsub_S']
              rw [reassoc_of% hfixL, hfixR]
            exact habsorb
          · intro a _ hne_a
            rw [Y.cubeComplexι_π_of_ne, comp_zero, comp_zero, comp_zero, comp_zero, smul_zero]
            intro heq
            have hset : insert a.1 (S.1.erase a'₀) = insert a₀ (S.1.erase a'₀) :=
              (congrArg Subtype.val heq).trans hS'_eq.symm
            have ha_in : a.1 ∈ insert a₀ (S.1.erase a'₀) := by
              rw [← hset]; exact Finset.mem_insert_self a.1 _
            rcases Finset.mem_insert.mp ha_in with heq_a | hmem_er
            · exact hne_a (Subtype.ext heq_a)
            · exact (Finset.mem_compl.mp a.2) hmem_er
          · intro hf; exact absurd (Finset.mem_univ _) hf
        · intro a' _ hne_a'
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [Y.cubeComplexι_π_of_ne, comp_zero, comp_zero, comp_zero, comp_zero, smul_zero]
          intro heq
          have hset : insert a.1 (S.1.erase a'.1) = S'.1 := congrArg Subtype.val heq
          have ha'₀_not_S' : a'₀ ∉ S'.1 := by
            rw [← hS'_eq]
            intro hmem
            rcases Finset.mem_insert.mp hmem with heq_a | hmem_er
            · exact hne₀ heq_a.symm
            · exact Finset.notMem_erase a'₀ S.1 hmem_er
          have ha'₀_er : a'₀ ∈ S.1.erase a'.1 :=
            Finset.mem_erase.mpr ⟨fun h ↦ hne_a' (Subtype.ext h.symm), ha'₀_mem⟩
          have ha'₀_in : a'₀ ∈ S'.1 := by
            rw [← hset]; exact Finset.mem_insert_of_mem ha'₀_er
          exact ha'₀_not_S' ha'₀_in
        · intro hf; exact absurd (Finset.mem_univ _) hf
      rw [hd_off, hp_off, ← add_smul]
      have hsign0 := cubeOffDiagSign_cancel (S.1.erase a'₀)
        (fun h ↦ ha₀_not (Finset.mem_of_mem_erase h)) (Finset.notMem_erase _ _) hne₀
      rw [Finset.insert_erase ha'₀_mem] at hsign0
      rw [hsign0, zero_smul]
    · push Not at hswap
      have hd0 :
          (∑ a : (S.1ᶜ : Finset (Fin m)), ∑ a' : (insert a.1 S.1 : Finset (Fin m)),
            (((-1 : ℤ) ^ #{b ∈ S.1 | b < a.1}) *
              ((-1 : ℤ) ^ #{b ∈ (insert a.1 S.1).erase a'.1 | b < a'.1})) •
              (F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F a'.1.1 ≫
                F.map (splitProj X₀ B ((insert a.1 S.1).erase a'.1)) ≫
                Y.cubeComplexι ⟨(insert a.1 S.1).erase a'.1, hcard_ei a a'⟩ ≫
                  Y.cubeComplexπ S')) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
        rw [Y.cubeComplexι_π_of_ne, comp_zero, comp_zero, comp_zero, smul_zero]
        intro heq
        have hset : (insert a.1 S.1).erase a'.1 = S'.1 := congrArg Subtype.val heq
        have ha_not : a.1 ∉ S.1 := Finset.mem_compl.mp a.2
        rcases Finset.mem_insert.mp a'.2 with heq_a | ha'_S
        · rw [heq_a, Finset.erase_insert ha_not] at hset
          exact hSS' (Subtype.ext hset)
        · have hne_aa' : a.1 ≠ a'.1 := fun h ↦ ha_not (by rw [h]; exact ha'_S)
          rw [Finset.erase_insert_of_ne hne_aa'] at hset
          exact hswap a.1 a'.1 ha_not ha'_S hset
      have hp0 :
          (∑ a' : S.1, ∑ a : ((S.1.erase a'.1)ᶜ : Finset (Fin m)),
            (((-1 : ℤ) ^ #{b ∈ S.1.erase a'.1 | b < a'.1}) *
              ((-1 : ℤ) ^ #{b ∈ S.1.erase a'.1 | b < a.1})) •
              (F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F a'.1.1 ≫
                F.map (splitRetEndo X₀ B (S.1.erase a'.1)) ≫
                F.map (splitProj X₀ B (insert a.1 (S.1.erase a'.1))) ≫
                Y.cubeComplexι ⟨insert a.1 (S.1.erase a'.1), hcard_ie a' a⟩ ≫
                  Y.cubeComplexπ S')) = 0 := by
        refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
        rw [Y.cubeComplexι_π_of_ne, comp_zero, comp_zero, comp_zero, comp_zero, smul_zero]
        intro heq
        have hset : insert a.1 (S.1.erase a'.1) = S'.1 := congrArg Subtype.val heq
        by_cases ha_eq : a.1 = a'.1
        · rw [ha_eq, Finset.insert_erase a'.2] at hset
          exact hSS' (Subtype.ext hset)
        · have ha_not : a.1 ∉ S.1 := fun hS ↦
            (Finset.mem_compl.mp a.2) (Finset.mem_erase.mpr ⟨ha_eq, hS⟩)
          exact hswap a.1 a'.1 ha_not a'.2 hset
      rw [hd0, hp0, add_zero]
private theorem acyclic_of_homotopy_id_zero {K : CochainComplex D ℤ}
    (h : Homotopy (𝟙 K) 0) : K.Acyclic := by
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic,
    HomotopyCategory.mem_subcategoryAcyclic_iff]
  have hz : IsZero ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).obj K) := by
    rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
      ← CategoryTheory.Functor.map_zero]
    exact HomotopyCategory.eq_of_homotopy _ _ h
  intro q
  exact (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) q).map_isZero hz
theorem splitCube_isCartesianCube_of_prefixKillProd_zero (m : ℕ) (X₀ : C) (B : Fin m → C)
    (F : C ⥤ D) (hzero : prefixKillProd m X₀ B F m = 0) :
    IsCartesianCube (splitCube X₀ B ⋙ F) :=
  acyclic_of_homotopy_id_zero
    { hom := splitCubeHomotopyFun m X₀ B F
      zero := fun i j hij ↦ by
        change splitCubeHomotopyFun m X₀ B F i j = 0
        have hne : ¬ j + 1 = i := hij
        rw [splitCubeHomotopyFun, dite_eq_right hne]
      comm := splitCube_homotopy_comm m X₀ B F hzero }
theorem prefixKillProd_zero_of_splitCube_isCartesianCube (m : ℕ) (X₀ : C) (B : Fin m → C)
    (F : C ⥤ D) (hcart : IsCartesianCube (splitCube X₀ B ⋙ F)) :
    prefixKillProd m X₀ B F m = 0 := by
  let Y : Cube (Fin m) D := splitCube X₀ B ⋙ F
  have hm_eq : (((m : ℤ) - 1) + 1) = (m : ℤ) := sub_add_cancel (m : ℤ) 1
  have hexact : Y.cubeComplex.ExactAt (((m : ℤ) - 1) + 1) := by
    rw [hm_eq]; exact hcart (m : ℤ)
  have hzero_next : IsZero (Y.cubeComplex.X ((((m : ℤ) - 1) + 1) + 1)) :=
    Y.isZero_cubeComplex_X_of_card_lt (by simp)
  have hepi : Epi (Y.cubeComplex.d ((m : ℤ) - 1) (((m : ℤ) - 1) + 1)) := by
    rw [Y.cubeComplex.exactAt_iff' ((m : ℤ) - 1) (((m : ℤ) - 1) + 1)
      ((((m : ℤ) - 1) + 1) + 1) (by simp) (by simp)] at hexact
    have hg0 : (Y.cubeComplex.sc' ((m : ℤ) - 1) (((m : ℤ) - 1) + 1)
        ((((m : ℤ) - 1) + 1) + 1)).g = 0 :=
      hzero_next.eq_of_tgt _ _
    exact hexact.epi_f hg0
  let univVert : {S : Finset (Fin m) // (#S : ℤ) = ((m : ℤ) - 1) + 1} :=
    ⟨Finset.univ, by simp⟩
  have hsplit : SplitEpi (Y.cubeComplexπ univVert) :=
    ⟨Y.cubeComplexι univVert, Y.cubeComplexι_π_self univVert⟩
  have : Epi (Y.cubeComplexπ univVert) := hsplit.epi
  have hι_epi : Epi (Y.cubeComplex.d ((m : ℤ) - 1) (((m : ℤ) - 1) + 1) ≫
      Y.cubeComplexπ univVert) :=
    epi_comp _ _
  have hcomp0 : (Y.cubeComplex.d ((m : ℤ) - 1) (((m : ℤ) - 1) + 1) ≫
      Y.cubeComplexπ univVert) ≫ prefixKillProd m X₀ B F m = 0 := by
    refine Y.cubeComplex_hom_ext fun S ↦ ?_
    rw [comp_zero]
    have hlt : #S.1 < Fintype.card (Fin m) := by
      have := S.2
      simp only [Fintype.card_fin]
      omega
    obtain ⟨c, -, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [← Category.assoc, ← Category.assoc, Y.ι_cubeComplex_d, Preadditive.sum_comp,
      Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp only [Preadditive.zsmul_comp, Category.assoc]
    by_cases hU : insert a.1 S.1 = Finset.univ
    · have hπ : Y.cubeComplexι ⟨insert a.1 S.1, by rw [hU]; simp⟩ ≫ Y.cubeComplexπ univVert =
          eqToHom (congrArg Y.obj hU) := by
        rw [Y.cubeComplexι_π, dite_eq_left (Subtype.ext hU)]
      rw [reassoc_of% hπ]
      have hmap_incl : Y.map (homOfLE (S.1.subset_insert a.1)) ≫ eqToHom (congrArg Y.obj hU) =
          F.map (splitIncl X₀ B S.1) := by
        rw [← CategoryTheory.eqToHom_map Y hU, ← Y.map_comp,
          Subsingleton.elim (homOfLE (S.1.subset_insert a.1) ≫ eqToHom hU)
            (homOfLE (Finset.subset_univ S.1))]
        rfl
      rw [reassoc_of% hmap_incl]
      have hkill : F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F m = 0 := by
        suffices ∀ k : ℕ, c.1 < k → k ≤ m →
            F.map (splitIncl X₀ B S.1) ≫ prefixKillProd m X₀ B F k = 0 from
          this m c.2 le_rfl
        intro k hck hkm
        induction k with
        | zero => omega
        | succ k ih =>
          dsimp only [prefixKillProd]
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hck) with hlt' | rfl
          · rw [← Category.assoc, ih hlt' (Nat.le_of_succ_le hkm), zero_comp]
          · rw [dite_eq_left c.2]
            have hcomm : prefixKillProd m X₀ B F c.1 ≫
                (𝟙 _ - F.map (splitRetEndo X₀ B (Finset.univ.erase c))) =
                (𝟙 _ - F.map (splitRetEndo X₀ B (Finset.univ.erase c))) ≫
                  prefixKillProd m X₀ B F c.1 := by
              simp [Preadditive.comp_sub, Preadditive.sub_comp,
                prefixKillProd_comm_map_retEndo m X₀ B F c.1]
            rw [← Category.assoc, Category.assoc (F.map _), hcomm, ← Category.assoc]
            have hfix : F.map (splitIncl X₀ B S.1) ≫
                (𝟙 _ - F.map (splitRetEndo X₀ B (Finset.univ.erase c))) = 0 := by
              rw [Preadditive.comp_sub, Category.comp_id, ← F.map_comp,
                splitIncl_retEndo_of_subset X₀ B
                  (Finset.subset_erase.mpr ⟨Finset.subset_univ S.1, hc_not⟩),
                sub_self]
            rw [hfix, zero_comp]
      rw [hkill, smul_zero]
    · rw [Y.cubeComplexι_π_of_ne_assoc (fun h ↦ hU (congrArg Subtype.val h)),
        zero_comp, comp_zero, smul_zero]
  exact (cancel_epi (Y.cubeComplex.d ((m : ℤ) - 1) (((m : ℤ) - 1) + 1) ≫
    Y.cubeComplexπ univVert)).mp (hcomp0.trans comp_zero.symm)
theorem splitCube_isCartesianCube_iff (m : ℕ) (X₀ : C) (B : Fin m → C) (F : C ⥤ D) :
    IsCartesianCube (splitCube X₀ B ⋙ F) ↔ prefixKillProd m X₀ B F m = 0 :=
  ⟨prefixKillProd_zero_of_splitCube_isCartesianCube m X₀ B F,
    splitCube_isCartesianCube_of_prefixKillProd_zero m X₀ B F⟩

end SplitCubeHomotopy

/-! ### 3. `n`-Excisive Functors, Reduced Functors, Cross-Effects, and Closure Laws -/

/-- A functor `F : C ⥤ D` from an additive category with finite biproducts to an abelian category
is **`n`-excisive** when it sends every strongly coCartesian `(n + 1)`-cube in `C` to a Cartesian
`(n + 1)`-cube in `D`. -/
def IsExcisive (n : ℕ) {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasFiniteBiproducts C]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] (F : C ⥤ D) : Prop :=
  ∀ X : Cube (Fin (n + 1)) C, IsStronglyCocartesianCube X → IsCartesianCube (X ⋙ F)

@[simp, grind =]
theorem isExcisive_iff (n : ℕ) {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type u₂} [Category.{v₂} D] [Abelian D] (F : C ⥤ D) :
    IsExcisive n F ↔
      ∀ X : Cube (Fin (n + 1)) C, IsStronglyCocartesianCube X → IsCartesianCube (X ⋙ F) :=
  Iff.rfl

/-- A functor `F : C ⥤ D` is **reduced** when it sends zero objects of `C` to zero objects of
`D`. -/
def IsReducedFunctor {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : Prop :=
  ∀ Z : C, IsZero Z → IsZero (F.obj Z)

@[simp, grind =]
theorem isReducedFunctor_iff {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) :
    IsReducedFunctor F ↔ ∀ Z : C, IsZero Z → IsZero (F.obj Z) := Iff.rfl

/-- The idempotent projector $\prod_{i \in \mathrm{Fin}\, m} (\mathbb{1} - F(e_{\hat{i}}))$ onto the
`m`-th cross-effect summand inside $F(0 \oplus \bigoplus_{i : \mathrm{Fin}\, m} B_i)$. -/
def crossEffectProjector (m : ℕ) {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
    (F : C ⥤ D) (B : Fin m → C) :
    F.obj (splitCubeObj (canonicalZeroObj C) B Finset.univ) ⟶
      F.obj (splitCubeObj (canonicalZeroObj C) B Finset.univ) :=
  prefixKillProd m (canonicalZeroObj C) B F m
theorem crossEffectProjector_def (m : ℕ) {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
    (F : C ⥤ D) (B : Fin m → C) :
    crossEffectProjector m F B = prefixKillProd m (canonicalZeroObj C) B F m := rfl

/-- The **`m`-th Eilenberg–MacLane–Goodwillie cross-effect** $\mathrm{cr}_m F(B_0, \dots, B_{m-1})$
of `F : C ⥤ D`, realized as the image of `crossEffectProjector m F B` inside
$F(\bigoplus_{i : \mathrm{Fin}\, m} B_i)$. -/
def crossEffect (m : ℕ) {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasFiniteBiproducts C]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] (F : C ⥤ D) (B : Fin m → C) : D :=
  Limits.image (crossEffectProjector m F B)
theorem crossEffect_def (m : ℕ) {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
    (F : C ⥤ D) (B : Fin m → C) :
    crossEffect m F B = Limits.image (crossEffectProjector m F B) := rfl

theorem isZero_crossEffect_iff (m : ℕ) {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
    (F : C ⥤ D) (B : Fin m → C) :
    IsZero (crossEffect m F B) ↔ crossEffectProjector m F B = 0 := by
  dsimp only [crossEffect]
  refine ⟨fun hz ↦ ?_, fun h0 ↦ ?_⟩
  · rw [← Limits.image.fac (crossEffectProjector m F B),
      hz.eq_of_tgt (Limits.factorThruImage (crossEffectProjector m F B)) 0, zero_comp]
  · rw [IsZero.iff_id_eq_zero, ← cancel_mono (Limits.image.ι (crossEffectProjector m F B)),
      Category.id_comp, zero_comp]
    have hfac : Limits.factorThruImage (crossEffectProjector m F B) ≫
        Limits.image.ι (crossEffectProjector m F B) = 0 :=
      (Limits.image.fac (crossEffectProjector m F B)).trans h0
    exact (cancel_epi (Limits.factorThruImage (crossEffectProjector m F B))).mp
      (hfac.trans comp_zero.symm)

/-- **Cross-effect vanishing for `n`-excisive functors**: if `F : C ⥤ D` is `n`-excisive, then its
`(n + 1)`-st cross-effect vanishes identically on every `(n + 1)`-tuple of objects in `C`. -/
theorem crossEffect_vanishes_of_isExcisive {n : ℕ} {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
    {F : C ⥤ D} (hF : IsExcisive n F) (B : Fin (n + 1) → C) :
    IsZero (crossEffect (n + 1) F B) := by
  rw [isZero_crossEffect_iff, crossEffectProjector, ← splitCube_isCartesianCube_iff]
  exact hF (splitCube (canonicalZeroObj C) B) (isStronglyCocartesianCube_splitCube _ _)
private abbrev absorbBaseB {n : ℕ} {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] (X₀ : C) (B : Fin (n + 1) → C) : Fin (n + 1) → C :=
  fun i ↦ if i = 0 then Limits.biprod X₀ (B 0) else B i
private def absorbBaseInclLeg {n : ℕ} {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] (X₀ : C) (B : Fin (n + 1) → C) :
    ∀ o : SplitCubeIdx (Finset.univ : Finset (Fin (n + 1))),
      splitCubeSummand X₀ B o.1 ⟶
        splitCubeObj (canonicalZeroObj C) (absorbBaseB X₀ B) Finset.univ
  | ⟨none, _⟩ =>
      (biprod.inl : X₀ ⟶ biprod X₀ (B 0)) ≫
        eqToHom (ite_eq_left rfl).symm ≫
        biproduct.ι
          (fun o' : SplitCubeIdx (Finset.univ : Finset (Fin (n + 1))) ↦
            splitCubeSummand (canonicalZeroObj C) (absorbBaseB X₀ B) o'.1)
          ⟨some 0, fun a _ ↦ Finset.mem_univ a⟩
  | ⟨some i, _⟩ =>
      (if hi : i = 0 then
        eqToHom (congrArg B hi) ≫ (biprod.inr : B 0 ⟶ biprod X₀ (B 0)) ≫
          eqToHom (ite_eq_left hi).symm
      else eqToHom (ite_eq_right hi).symm) ≫
        biproduct.ι
          (fun o' : SplitCubeIdx (Finset.univ : Finset (Fin (n + 1))) ↦
            splitCubeSummand (canonicalZeroObj C) (absorbBaseB X₀ B) o'.1)
          ⟨some i, fun a _ ↦ Finset.mem_univ a⟩
private def absorbBaseProjLeg {n : ℕ} {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] (X₀ : C) (B : Fin (n + 1) → C) :
    ∀ o' : SplitCubeIdx (Finset.univ : Finset (Fin (n + 1))),
      splitCubeSummand (canonicalZeroObj C) (absorbBaseB X₀ B) o'.1 ⟶
        splitCubeObj X₀ B Finset.univ
  | ⟨none, _⟩ => 0
  | ⟨some i, _⟩ =>
      if hi : i = 0 then
        eqToHom (ite_eq_left hi) ≫
          biprod.desc
            (biproduct.ι
              (fun o : SplitCubeIdx (Finset.univ : Finset (Fin (n + 1))) ↦
                splitCubeSummand X₀ B o.1)
              ⟨none, fun a _ ↦ Finset.mem_univ a⟩)
            (biproduct.ι
              (fun o : SplitCubeIdx (Finset.univ : Finset (Fin (n + 1))) ↦
                splitCubeSummand X₀ B o.1)
              ⟨some 0, fun a _ ↦ Finset.mem_univ a⟩)
      else
        eqToHom (ite_eq_right hi) ≫
          biproduct.ι
            (fun o : SplitCubeIdx (Finset.univ : Finset (Fin (n + 1))) ↦ splitCubeSummand X₀ B o.1)
            ⟨some i, fun a _ ↦ Finset.mem_univ a⟩
private def absorbBaseIncl {n : ℕ} {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] (X₀ : C) (B : Fin (n + 1) → C) :
    splitCubeObj X₀ B Finset.univ ⟶
      splitCubeObj (canonicalZeroObj C) (absorbBaseB X₀ B) Finset.univ :=
  biproduct.desc (absorbBaseInclLeg X₀ B)
private def absorbBaseProj {n : ℕ} {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] (X₀ : C) (B : Fin (n + 1) → C) :
    splitCubeObj (canonicalZeroObj C) (absorbBaseB X₀ B) Finset.univ ⟶
      splitCubeObj X₀ B Finset.univ :=
  biproduct.desc (absorbBaseProjLeg X₀ B)

/-- **Cross-effect degree characterization** (Eilenberg–MacLane, *Ann. of Math.* 60 (1954), Theorem
9.1; Johnson–McCarthy, *Trans. Amer. Math. Soc.* 356 (2004), Lemma 1.5): `F : C ⥤ D` is
`n`-excisive if and only if $\mathrm{cr}_{n+1} F(B_0, \dots, B_n) = 0$ for all `B`. -/
theorem isExcisive_iff_crossEffect_isZero (n : ℕ) {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type u₂} [Category.{v₂} D] [Abelian D] (F : C ⥤ D) :
    IsExcisive n F ↔ ∀ B : Fin (n + 1) → C, IsZero (crossEffect (n + 1) F B) := by
  refine ⟨fun hF B ↦ crossEffect_vanishes_of_isExcisive hF B, fun hcr X ⟨X₀, B, ⟨e⟩⟩ ↦ ?_⟩
  refine IsCartesianCube.of_iso ?_ (Functor.isoWhiskerRight e.symm F)
  rw [splitCube_isCartesianCube_iff]
  have hιπ : absorbBaseIncl X₀ B ≫ absorbBaseProj X₀ B = 𝟙 (splitCubeObj X₀ B Finset.univ) := by
    refine biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ ?_
    dsimp only [absorbBaseIncl, absorbBaseProj]
    rw [biproduct.ι_desc_assoc, Category.comp_id]
    cases o with
    | none =>
      dsimp only [absorbBaseInclLeg]
      rw [Category.assoc, Category.assoc, biproduct.ι_desc]
      dsimp only [absorbBaseProjLeg]
      rw [dite_eq_left rfl, ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl,
        Category.id_comp, biprod.inl_desc]
    | some i =>
      dsimp only [absorbBaseInclLeg]
      by_cases hi : i = 0
      · subst hi
        rw [dite_eq_left rfl, eqToHom_refl, Category.id_comp, Category.assoc, Category.assoc,
          biproduct.ι_desc]
        dsimp only [absorbBaseProjLeg]
        rw [dite_eq_left rfl, ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl,
          Category.id_comp, biprod.inr_desc]
      · rw [dite_eq_right hi, Category.assoc, biproduct.ι_desc]
        dsimp only [absorbBaseProjLeg]
        rw [dite_eq_right hi, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hcr0 : crossEffectProjector (n + 1) F (absorbBaseB X₀ B) = 0 :=
    (isZero_crossEffect_iff (n + 1) F (absorbBaseB X₀ B)).mp (hcr (absorbBaseB X₀ B))
  have hret0 : splitRetEndo (canonicalZeroObj C) (absorbBaseB X₀ B) (Finset.univ.erase 0) ≫
      absorbBaseProj X₀ B =
      splitRetEndo (canonicalZeroObj C) (absorbBaseB X₀ B) (Finset.univ.erase 0) ≫
        absorbBaseProj X₀ B ≫ splitRetEndo X₀ B (Finset.univ.erase 0) := by
    refine biproduct.hom_ext' _ _ fun ⟨o', ho'⟩ ↦ ?_
    cases o' with
    | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
    | some i =>
      by_cases hi : i = 0
      · subst hi
        have hnot : ¬ ∀ a : Fin (n + 1), (some (0 : Fin (n + 1)) : Option (Fin (n + 1))) = some a →
            a ∈ Finset.univ.erase 0 := fun h ↦
          Finset.notMem_erase 0 Finset.univ (h 0 rfl)
        dsimp only [splitRetEndo, splitProj]
        simp only [Category.assoc, biproduct.ι_desc_assoc, dite_eq_right hnot, zero_comp]
      · have hmem : ∀ a : Fin (n + 1), (some i : Option (Fin (n + 1))) = some a →
            a ∈ Finset.univ.erase 0 := by
          intro a ha; cases ha; exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        dsimp only [splitRetEndo, splitProj, splitIncl, splitCube_map, absorbBaseProj]
        simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.ι_desc, dite_eq_left hmem,
          absorbBaseProjLeg, dite_eq_right hi]
  have hkill0 : F.map (absorbBaseProj X₀ B) ≫
      (𝟙 _ - F.map (splitRetEndo X₀ B (Finset.univ.erase 0))) =
      (𝟙 _ - F.map (splitRetEndo (canonicalZeroObj C) (absorbBaseB X₀ B) (Finset.univ.erase 0))) ≫
        F.map (absorbBaseProj X₀ B) ≫
          (𝟙 _ - F.map (splitRetEndo X₀ B (Finset.univ.erase 0))) := by
    symm
    rw [Preadditive.sub_comp, Category.id_comp, sub_eq_self, ← Category.assoc, ← F.map_comp,
      hret0, F.map_comp, F.map_comp, Category.assoc, Category.assoc, Preadditive.comp_sub,
      Category.comp_id, ← F.map_comp, splitRetEndo_comp, Finset.inter_self, sub_self, comp_zero,
      comp_zero]
  have hret_pos : ∀ j : Fin (n + 1), j ≠ 0 →
      splitRetEndo (canonicalZeroObj C) (absorbBaseB X₀ B) (Finset.univ.erase j) ≫
        absorbBaseProj X₀ B =
        absorbBaseProj X₀ B ≫ splitRetEndo X₀ B (Finset.univ.erase j) := by
    intro j hj
    refine biproduct.hom_ext' _ _ fun ⟨o', ho'⟩ ↦ ?_
    cases o' with
    | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
    | some i =>
      by_cases hi0 : i = 0
      · subst hi0
        have hmem0 : ∀ a : Fin (n + 1), (some (0 : Fin (n + 1)) : Option (Fin (n + 1))) = some a →
            a ∈ Finset.univ.erase j := by
          intro a ha; cases ha; exact Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ 0⟩
        have hnone : ∀ a : Fin (n + 1), (none : Option (Fin (n + 1))) = some a →
            a ∈ Finset.univ.erase j := fun _ h ↦ nomatch h
        dsimp only [splitRetEndo, splitProj, splitIncl, splitCube_map, absorbBaseProj]
        simp only [Category.assoc]
        rw [biproduct.ι_desc_assoc, dite_eq_left hmem0, biproduct.ι_desc_assoc, biproduct.ι_desc,
          biproduct.ι_desc_assoc]
        dsimp only [absorbBaseProjLeg]
        rw [dite_eq_left rfl, Category.assoc]
        congr 1
        refine biprod.hom_ext' _ _ ?_ ?_
        · rw [biprod.inl_desc, biprod.inl_desc_assoc, biproduct.ι_desc_assoc,
            dite_eq_left hnone, biproduct.ι_desc]
        · rw [biprod.inr_desc, biprod.inr_desc_assoc, biproduct.ι_desc_assoc,
            dite_eq_left hmem0, biproduct.ι_desc]
      · by_cases hij : i = j
        · subst hij
          have hnot : ¬ ∀ a : Fin (n + 1), (some i : Option (Fin (n + 1))) = some a →
              a ∈ Finset.univ.erase i := fun h ↦
            Finset.notMem_erase i Finset.univ (h i rfl)
          dsimp only [splitRetEndo, splitProj, splitIncl, splitCube_map, absorbBaseProj]
          simp only [Category.assoc, biproduct.ι_desc_assoc, dite_eq_right hnot, zero_comp,
            absorbBaseProjLeg, dite_eq_right hi0, comp_zero]
        · have hmem : ∀ a : Fin (n + 1), (some i : Option (Fin (n + 1))) = some a →
              a ∈ Finset.univ.erase j := by
            intro a ha; cases ha; exact Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
          dsimp only [splitRetEndo, splitProj, splitIncl, splitCube_map, absorbBaseProj]
          simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.ι_desc, dite_eq_left hmem,
            absorbBaseProjLeg, dite_eq_right hi0]
  have hfac : ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 →
      F.map (absorbBaseProj X₀ B) ≫ prefixKillProd (n + 1) X₀ B F k =
        prefixKillProd (n + 1) (canonicalZeroObj C) (absorbBaseB X₀ B) F k ≫
          F.map (absorbBaseProj X₀ B) ≫
            (𝟙 _ - F.map (splitRetEndo X₀ B (Finset.univ.erase 0))) := by
    intro k hk1 hkle
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk1 with h0 | hk_gt
      · have hk0 : k = 0 := by omega
        subst hk0
        dsimp only [prefixKillProd]
        rw [dite_eq_left (Nat.zero_lt_succ n), dite_eq_left (Nat.zero_lt_succ n),
          Category.id_comp, Category.id_comp]
        exact hkill0
      · have hk_lt : k < n + 1 := Nat.lt_of_succ_le hkle
        have hk_ne0 : (⟨k, hk_lt⟩ : Fin (n + 1)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        dsimp only [prefixKillProd]
        rw [dite_eq_left hk_lt, dite_eq_left hk_lt, ← Category.assoc,
          ih (Nat.le_of_lt_succ hk_gt) (Nat.le_of_lt hk_lt)]
        have hcomm0k : (𝟙 _ - F.map (splitRetEndo X₀ B (Finset.univ.erase 0))) ≫
            (𝟙 _ - F.map (splitRetEndo X₀ B (Finset.univ.erase ⟨k, hk_lt⟩))) =
            (𝟙 _ - F.map (splitRetEndo X₀ B (Finset.univ.erase ⟨k, hk_lt⟩))) ≫
              (𝟙 _ - F.map (splitRetEndo X₀ B (Finset.univ.erase 0))) := by
          simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
            ← F.map_comp, splitRetEndo_comp, Finset.inter_comm]
          abel
        have hcommπ : F.map (absorbBaseProj X₀ B) ≫
            (𝟙 _ - F.map (splitRetEndo X₀ B (Finset.univ.erase ⟨k, hk_lt⟩))) =
            (𝟙 _ - F.map (splitRetEndo (canonicalZeroObj C) (absorbBaseB X₀ B)
              (Finset.univ.erase ⟨k, hk_lt⟩))) ≫
              F.map (absorbBaseProj X₀ B) := by
          rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
            ← F.map_comp, ← F.map_comp, hret_pos ⟨k, hk_lt⟩ hk_ne0]
        rw [Category.assoc, Category.assoc, hcomm0k,
          ← Category.assoc (F.map (absorbBaseProj X₀ B)), hcommπ, ← Category.assoc]
        simp only [Category.assoc]
  have htop := hfac (n + 1) (Nat.succ_pos n) le_rfl
  rw [crossEffectProjector] at hcr0
  rw [hcr0, zero_comp] at htop
  calc
    prefixKillProd (n + 1) X₀ B F (n + 1)
        = 𝟙 _ ≫ prefixKillProd (n + 1) X₀ B F (n + 1) := (Category.id_comp _).symm
    _ = F.map (absorbBaseIncl X₀ B ≫ absorbBaseProj X₀ B) ≫
        prefixKillProd (n + 1) X₀ B F (n + 1) := by rw [hιπ, F.map_id]
    _ = F.map (absorbBaseIncl X₀ B) ≫
        (F.map (absorbBaseProj X₀ B) ≫ prefixKillProd (n + 1) X₀ B F (n + 1)) := by
        rw [F.map_comp, Category.assoc]
    _ = 0 := by rw [htop, comp_zero]

/-- **`0`-excisive functors are essentially constant** (Goodwillie, *K-Theory* 5 (1991/92),
Proposition 3.1; Lurie, *Higher Algebra*, 2017, Remark 6.1.1.11): `F : C ⥤ D` is `0`-excisive if
and only if `F` is naturally isomorphic to a constant functor `(Functor.const C).obj Y`. -/
theorem isExcisive_zero_iff_const {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type u₂} [Category.{v₂} D] [Abelian D] (F : C ⥤ D) :
    IsExcisive 0 F ↔ ∃ Y : D, Nonempty (F ≅ (Functor.const C).obj Y) := by
  rw [isExcisive_iff_crossEffect_isZero]
  refine ⟨fun h0 ↦ ?_, fun ⟨Y, ⟨e⟩⟩ B ↦ ?_⟩
  · let Z₀ := canonicalZeroObj C
    have hZ₀ : IsZero Z₀ := isZero_canonicalZeroObj C
    have hiso : ∀ X : C, F.map (0 : X ⟶ Z₀) ≫ F.map (0 : Z₀ ⟶ X) = 𝟙 (F.obj X) ∧
        F.map (0 : Z₀ ⟶ X) ≫ F.map (0 : X ⟶ Z₀) = 𝟙 (F.obj Z₀) := fun X ↦ by
      have hleft : F.map (0 : Z₀ ⟶ X) ≫ F.map (0 : X ⟶ Z₀) = 𝟙 (F.obj Z₀) := by
        rw [← F.map_comp, hZ₀.eq_of_src ((0 : Z₀ ⟶ X) ≫ (0 : X ⟶ Z₀)) (𝟙 Z₀), F.map_id]
      let B₁ : Fin 1 → C := fun _ ↦ X
      have hcr := (isZero_crossEffect_iff 1 F B₁).mp (h0 B₁)
      dsimp only [crossEffectProjector, prefixKillProd] at hcr
      rw [dite_eq_left (Nat.zero_lt_one), Category.id_comp, sub_eq_zero] at hcr
      change 𝟙 (F.obj (splitCubeObj Z₀ B₁ Finset.univ)) =
        F.map (splitRetEndo Z₀ B₁ (Finset.univ.erase 0)) at hcr
      let W := splitCubeObj Z₀ B₁ Finset.univ
      let ιX : X ⟶ W := biproduct.ι (fun o : SplitCubeIdx (Finset.univ : Finset (Fin 1)) ↦
        splitCubeSummand Z₀ B₁ o.1) ⟨some 0, fun _ _ ↦ Finset.mem_univ _⟩
      let πX : W ⟶ X := biproduct.desc fun o ↦ Option.casesOn o.1 0 (fun _ ↦ 𝟙 X)
      have hιπX : ιX ≫ πX = 𝟙 X := by simp [W, B₁, ιX, πX]
      have hret_zero : ιX ≫ splitRetEndo Z₀ B₁ (Finset.univ.erase 0) ≫ πX =
          (0 : X ⟶ Z₀) ≫ (0 : Z₀ ⟶ X) := by
        have hnot : ¬ ∀ a : Fin 1, (some (0 : Fin 1) : Option (Fin 1)) = some a →
            a ∈ Finset.univ.erase 0 := fun h ↦
          Finset.notMem_erase 0 Finset.univ (h 0 rfl)
        dsimp only [W, B₁, ιX, splitRetEndo, splitProj]
        simp only [Category.assoc, biproduct.ι_desc_assoc, dite_eq_right hnot, zero_comp]
      have hidX : 𝟙 (F.obj X) = F.map (0 : X ⟶ Z₀) ≫ F.map (0 : Z₀ ⟶ X) := by
        calc
          𝟙 (F.obj X) = F.map (ιX ≫ πX) := by rw [hιπX, F.map_id]
          _ = F.map ιX ≫ 𝟙 _ ≫ F.map πX := by rw [F.map_comp, Category.id_comp]
          _ = F.map ιX ≫ F.map (splitRetEndo Z₀ B₁ (Finset.univ.erase 0)) ≫ F.map πX := by
              rw [← hcr]
          _ = F.map (ιX ≫ splitRetEndo Z₀ B₁ (Finset.univ.erase 0) ≫ πX) := by
              rw [F.map_comp, F.map_comp]
          _ = F.map (0 : X ⟶ Z₀) ≫ F.map (0 : Z₀ ⟶ X) := by rw [hret_zero, F.map_comp]
      exact ⟨hidX.symm, hleft⟩
    refine ⟨F.obj Z₀, ⟨NatIso.ofComponents
      (fun X ↦
        { hom := F.map (0 : X ⟶ Z₀)
          inv := F.map (0 : Z₀ ⟶ X)
          hom_inv_id := (hiso X).1
          inv_hom_id := (hiso X).2 })
      fun {X₁ X₂} f ↦ ?_⟩⟩
    dsimp
    rw [Category.comp_id, ← F.map_comp, hZ₀.eq_of_tgt (f ≫ 0) 0]
  · rw [isZero_crossEffect_iff, crossEffectProjector]
    dsimp only [prefixKillProd]
    rw [dite_eq_left (Nat.zero_lt_one), Category.id_comp, sub_eq_zero]
    have hnat := e.hom.naturality (splitRetEndo (canonicalZeroObj C) B (Finset.univ.erase 0))
    dsimp at hnat
    rw [Category.comp_id] at hnat
    exact (cancel_mono (e.hom.app _)).mp (by rw [Category.id_comp]; exact hnat.symm)
private def faceZeroHomLeg {n : ℕ} {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] (X₀ : C) (B : Fin (n + 1) → C) (c : Fin (n + 1))
    (S : Finset (Fin n)) :
    ∀ o : SplitCubeIdx (S.map c.succAboveEmb),
      splitCubeSummand X₀ B o.1 ⟶ splitCubeObj X₀ (B ∘ c.succAbove) S
  | ⟨none, _⟩ =>
      biproduct.ι (fun o' : SplitCubeIdx S ↦ splitCubeSummand X₀ (B ∘ c.succAbove) o'.1)
        ⟨none, fun _ ha ↦ nomatch ha⟩
  | ⟨some j, ho⟩ =>
      let hj : j ∈ S.map c.succAboveEmb := ho j rfl
      let i : Fin n := Classical.choose (Finset.mem_map.mp hj)
      let hi : i ∈ S ∧ c.succAboveEmb i = j := Classical.choose_spec (Finset.mem_map.mp hj)
      let hij : c.succAbove i = j := hi.2
      eqToHom (congrArg B hij.symm) ≫
        biproduct.ι (fun o' : SplitCubeIdx S ↦ splitCubeSummand X₀ (B ∘ c.succAbove) o'.1)
          ⟨some i, fun _ ha ↦ by cases ha; exact hi.1⟩
private def faceZeroInvLeg {n : ℕ} {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] (X₀ : C) (B : Fin (n + 1) → C) (c : Fin (n + 1))
    (S : Finset (Fin n)) :
    ∀ o : SplitCubeIdx S,
      splitCubeSummand X₀ (B ∘ c.succAbove) o.1 ⟶ splitCubeObj X₀ B (S.map c.succAboveEmb)
  | ⟨none, _⟩ =>
      biproduct.ι (fun o' : SplitCubeIdx (S.map c.succAboveEmb) ↦ splitCubeSummand X₀ B o'.1)
        ⟨none, fun _ ha ↦ nomatch ha⟩
  | ⟨some i, ho⟩ =>
      biproduct.ι (fun o' : SplitCubeIdx (S.map c.succAboveEmb) ↦ splitCubeSummand X₀ B o'.1)
        ⟨some (c.succAbove i), fun _ ha ↦ by
          cases ha; exact Finset.mem_map_of_mem c.succAboveEmb (ho i rfl)⟩
private theorem eqToHom_comp_biproduct_ι_some {ι : Type*} [Finite ι] {C : Type u₁}
    [Category.{v₁} C] [Preadditive C] [HasFiniteBiproducts C] (X₀ : C) (B : ι → C)
    {U : Finset ι} {i j : ι} (h : B j = B i) (hij : i = j)
    (hi : ∀ a, some i = some a → a ∈ U) (hj : ∀ a, some j = some a → a ∈ U) :
    eqToHom h ≫ biproduct.ι (fun o : SplitCubeIdx U ↦ splitCubeSummand X₀ B o.1) ⟨some i, hi⟩ =
      biproduct.ι (fun o : SplitCubeIdx U ↦ splitCubeSummand X₀ B o.1) ⟨some j, hj⟩ := by
  subst hij
  simp
private theorem eqToHom_comp_biproduct_ι_congr {ι : Type*} [Finite ι] {C : Type u₁}
    [Category.{v₁} C] [Preadditive C] [HasFiniteBiproducts C] {A : C} (X₀ : C) (B : ι → C)
    {U : Finset ι} {i₁ i₂ : ι} (h₁ : A = B i₁) (h₂ : A = B i₂) (h : i₁ = i₂)
    (hi₁ : ∀ a, some i₁ = some a → a ∈ U) (hi₂ : ∀ a, some i₂ = some a → a ∈ U) :
    eqToHom h₁ ≫ biproduct.ι (fun o : SplitCubeIdx U ↦ splitCubeSummand X₀ B o.1) ⟨some i₁, hi₁⟩ =
      eqToHom h₂ ≫
        biproduct.ι (fun o : SplitCubeIdx U ↦ splitCubeSummand X₀ B o.1) ⟨some i₂, hi₂⟩ := by
  subst h
  rfl
private theorem cubeFaceZeroAt_eq {n : ℕ} {C : Type*} [Category* C] (X : Cube (Fin (n + 1)) C)
    (c : Fin (n + 1)) : X.cubeFaceZeroAt c =
      (show Monotone (Finset.map c.succAboveEmb) from fun _ _ ↦ Finset.map_subset_map.2).functor ⋙
        X := rfl
private theorem cubeFaceOneAt_eq {n : ℕ} {C : Type*} [Category* C] (X : Cube (Fin (n + 1)) C)
    (c : Fin (n + 1)) : X.cubeFaceOneAt c =
      (show Monotone fun S : Finset (Fin n) ↦ insert c (S.map c.succAboveEmb) from
        fun _ _ h ↦ Finset.insert_subset_insert c (Finset.map_subset_map.2 h)).functor ⋙ X := rfl
private theorem isStronglyCocartesianCube_cubeFaceZeroAt {n : ℕ} {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [HasFiniteBiproducts C] {X : Cube (Fin (n + 1)) C}
    (hX : IsStronglyCocartesianCube X) (c : Fin (n + 1)) :
    IsStronglyCocartesianCube (X.cubeFaceZeroAt c) := by
  obtain ⟨X₀, B, ⟨e⟩⟩ := hX
  refine ⟨X₀, B ∘ c.succAbove, ⟨Functor.isoWhiskerLeft _ e ≪≫ ?_⟩⟩
  exact NatIso.ofComponents
    (fun S ↦
      { hom := biproduct.desc (faceZeroHomLeg X₀ B c S)
        inv := biproduct.desc (faceZeroInvLeg X₀ B c S)
        hom_inv_id := biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ by
          dsimp only [cubeFaceZeroAt_eq, Functor.comp_obj, splitCube_obj, splitCubeObj]
          cases o with
          | none => simp [faceZeroHomLeg, faceZeroInvLeg]
          | some j =>
            rw [biproduct.ι_desc_assoc]
            dsimp only [faceZeroHomLeg]
            rw [Category.assoc, biproduct.ι_desc, Category.comp_id]
            dsimp only [faceZeroInvLeg]
            exact eqToHom_comp_biproduct_ι_some X₀ B _
              (Classical.choose_spec (Finset.mem_map.mp (ho j rfl))).2 _ ho
        inv_hom_id := biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ by
          dsimp only [splitCube_obj, splitCubeObj]
          cases o with
          | none => simp [faceZeroHomLeg, faceZeroInvLeg]
          | some i =>
            rw [biproduct.ι_desc_assoc]
            dsimp only [faceZeroInvLeg]
            rw [biproduct.ι_desc, Category.comp_id]
            dsimp only [faceZeroHomLeg]
            exact eqToHom_comp_biproduct_ι_some X₀ (B ∘ c.succAbove) _
              (c.succAbove_right_injective
                (Classical.choose_spec
                  (Finset.mem_map.mp (Finset.mem_map_of_mem c.succAboveEmb (ho i rfl)))).2)
              _ ho })
    fun {S T} f ↦ biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ by
      dsimp only [cubeFaceZeroAt_eq, Functor.comp_obj, Functor.comp_map, splitCube_obj,
        splitCube_map, splitCubeObj]
      cases o with
      | none => simp [faceZeroHomLeg]
      | some j =>
        rw [biproduct.ι_desc_assoc, biproduct.ι_desc_assoc, biproduct.ι_desc]
        dsimp only [faceZeroHomLeg]
        rw [Category.assoc, biproduct.ι_desc]
        have hiS := Classical.choose_spec (Finset.mem_map.mp (ho j rfl))
        have hiT := Classical.choose_spec
          (Finset.mem_map.mp (Finset.map_subset_map.mpr (leOfHom f) (ho j rfl)))
        have hii : Classical.choose (Finset.mem_map.mp
            (Finset.map_subset_map.mpr (leOfHom f) (ho j rfl))) =
            Classical.choose (Finset.mem_map.mp (ho j rfl)) :=
          c.succAbove_right_injective (hiT.2.trans hiS.2.symm)
        exact eqToHom_comp_biproduct_ι_congr X₀ (B ∘ c.succAbove) _ _ hii _ _
private def faceOneHomLeg {n : ℕ} {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] (X₀ : C) (B : Fin (n + 1) → C) (c : Fin (n + 1))
    (S : Finset (Fin n)) :
    ∀ o : SplitCubeIdx (insert c (S.map c.succAboveEmb)),
      splitCubeSummand X₀ B o.1 ⟶ splitCubeObj (biprod X₀ (B c)) (B ∘ c.succAbove) S
  | ⟨none, _⟩ =>
      (biprod.inl : X₀ ⟶ biprod X₀ (B c)) ≫
        biproduct.ι
          (fun o' : SplitCubeIdx S ↦ splitCubeSummand (biprod X₀ (B c)) (B ∘ c.succAbove) o'.1)
          ⟨none, fun _ ha ↦ nomatch ha⟩
  | ⟨some j, ho⟩ =>
      if hcj : j = c then
        eqToHom (congrArg B hcj) ≫ (biprod.inr : B c ⟶ biprod X₀ (B c)) ≫
          biproduct.ι
            (fun o' : SplitCubeIdx S ↦ splitCubeSummand (biprod X₀ (B c)) (B ∘ c.succAbove) o'.1)
            ⟨none, fun _ ha ↦ nomatch ha⟩
      else
        let hj_ins : j ∈ insert c (S.map c.succAboveEmb) := ho j rfl
        let hj : j ∈ S.map c.succAboveEmb := (Finset.mem_insert.mp hj_ins).resolve_left hcj
        let i : Fin n := Classical.choose (Finset.mem_map.mp hj)
        let hi : i ∈ S ∧ c.succAboveEmb i = j := Classical.choose_spec (Finset.mem_map.mp hj)
        let hij : c.succAbove i = j := hi.2
        eqToHom (congrArg B hij.symm) ≫
          biproduct.ι
            (fun o' : SplitCubeIdx S ↦ splitCubeSummand (biprod X₀ (B c)) (B ∘ c.succAbove) o'.1)
            ⟨some i, fun _ ha ↦ by cases ha; exact hi.1⟩
private def faceOneInvLeg {n : ℕ} {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] (X₀ : C) (B : Fin (n + 1) → C) (c : Fin (n + 1))
    (S : Finset (Fin n)) :
    ∀ o : SplitCubeIdx S,
      splitCubeSummand (biprod X₀ (B c)) (B ∘ c.succAbove) o.1 ⟶
        splitCubeObj X₀ B (insert c (S.map c.succAboveEmb))
  | ⟨none, _⟩ =>
      biprod.desc
        (biproduct.ι
          (fun o' : SplitCubeIdx (insert c (S.map c.succAboveEmb)) ↦ splitCubeSummand X₀ B o'.1)
          ⟨none, fun _ ha ↦ nomatch ha⟩)
        (biproduct.ι
          (fun o' : SplitCubeIdx (insert c (S.map c.succAboveEmb)) ↦ splitCubeSummand X₀ B o'.1)
          ⟨some c, fun _ ha ↦ by cases ha; exact Finset.mem_insert_self c _⟩)
  | ⟨some i, ho⟩ =>
      biproduct.ι
        (fun o' : SplitCubeIdx (insert c (S.map c.succAboveEmb)) ↦ splitCubeSummand X₀ B o'.1)
        ⟨some (c.succAbove i), fun _ ha ↦ by
          cases ha
          exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem c.succAboveEmb (ho i rfl))⟩
private theorem isStronglyCocartesianCube_cubeFaceOneAt {n : ℕ} {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [HasFiniteBiproducts C] {X : Cube (Fin (n + 1)) C}
    (hX : IsStronglyCocartesianCube X) (c : Fin (n + 1)) :
    IsStronglyCocartesianCube (X.cubeFaceOneAt c) := by
  obtain ⟨X₀, B, ⟨e⟩⟩ := hX
  refine ⟨biprod X₀ (B c), B ∘ c.succAbove, ⟨Functor.isoWhiskerLeft _ e ≪≫ ?_⟩⟩
  exact NatIso.ofComponents
    (fun S ↦
      { hom := biproduct.desc (faceOneHomLeg X₀ B c S)
        inv := biproduct.desc (faceOneInvLeg X₀ B c S)
        hom_inv_id := biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ by
          dsimp only [cubeFaceOneAt_eq, Functor.comp_obj, splitCube_obj, splitCubeObj]
          cases o with
          | none => simp [faceOneHomLeg, faceOneInvLeg]
          | some j =>
            rw [biproduct.ι_desc_assoc]
            dsimp only [faceOneHomLeg]
            split_ifs with hcj
            · subst hcj; simp [faceOneInvLeg]
            · rw [Category.assoc, biproduct.ι_desc, Category.comp_id]
              dsimp only [faceOneInvLeg]
              exact eqToHom_comp_biproduct_ι_some X₀ B _
                (Classical.choose_spec
                  (Finset.mem_map.mp ((Finset.mem_insert.mp (ho j rfl)).resolve_left hcj))).2
                _ ho
        inv_hom_id := biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ by
          dsimp only [splitCube_obj, splitCubeObj]
          cases o with
          | none =>
            rw [biproduct.ι_desc_assoc]
            dsimp only [faceOneInvLeg]
            refine biprod.hom_ext' _ _ ?_ ?_
            · simp [faceOneHomLeg]
            · rw [biprod.inr_desc_assoc, biproduct.ι_desc]
              simp [faceOneHomLeg]
          | some i =>
            rw [biproduct.ι_desc_assoc]
            dsimp only [faceOneInvLeg]
            rw [biproduct.ι_desc, Category.comp_id]
            dsimp only [faceOneHomLeg]
            have hne : c.succAbove i ≠ c := Fin.succAbove_ne c i
            rw [dite_eq_right hne]
            exact eqToHom_comp_biproduct_ι_some (biprod X₀ (B c)) (B ∘ c.succAbove) _
              (c.succAbove_right_injective
                (Classical.choose_spec (Finset.mem_map.mp
                  ((Finset.mem_insert.mp
                    (Finset.mem_insert_of_mem
                      (Finset.mem_map_of_mem c.succAboveEmb (ho i rfl)))).resolve_left hne))).2)
              _ ho })
    fun {S T} f ↦ biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ by
      dsimp only [cubeFaceOneAt_eq, Functor.comp_obj, Functor.comp_map, splitCube_obj,
        splitCube_map, splitCubeObj]
      cases o with
      | none => simp [faceOneHomLeg]
      | some j =>
        rw [biproduct.ι_desc_assoc, biproduct.ι_desc_assoc, biproduct.ι_desc]
        dsimp only [faceOneHomLeg]
        split_ifs with hcj
        · subst hcj; simp
        · rw [Category.assoc, biproduct.ι_desc]
          have hjS : j ∈ S.map c.succAboveEmb := (Finset.mem_insert.mp (ho j rfl)).resolve_left hcj
          have hjT : j ∈ T.map c.succAboveEmb := Finset.map_subset_map.mpr (leOfHom f) hjS
          have hiS := Classical.choose_spec (Finset.mem_map.mp hjS)
          have hiT := Classical.choose_spec (Finset.mem_map.mp hjT)
          have hii : Classical.choose (Finset.mem_map.mp hjT) =
              Classical.choose (Finset.mem_map.mp hjS) :=
            c.succAbove_right_injective (hiT.2.trans hiS.2.symm)
          exact eqToHom_comp_biproduct_ι_congr (biprod X₀ (B c)) (B ∘ c.succAbove) _ _ hii _ _

/-- **Hierarchy of `n`-excisive functors** (Goodwillie, *K-Theory* 5 (1991/92), Proposition 3.2;
Lurie, *Higher Algebra*, 2017, Proposition 6.1.1.14): every `n`-excisive functor is
`(n + 1)`-excisive, proved by slicing any `(n + 2)`-cube along direction `0` via
`CategoryTheory.Functor.cubeComplexMappingConeIsoAt`. -/
theorem isExcisive_succ_of_isExcisive {n : ℕ} {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
    {F : C ⥤ D} (hF : IsExcisive n F) : IsExcisive (n + 1) F := by
  intro X hX
  have h0 : IsCartesianCube ((X.cubeFaceZeroAt 0) ⋙ F) :=
    hF (X.cubeFaceZeroAt 0) (isStronglyCocartesianCube_cubeFaceZeroAt hX 0)
  have h1 : IsCartesianCube ((X.cubeFaceOneAt 0) ⋙ F) :=
    hF (X.cubeFaceOneAt 0) (isStronglyCocartesianCube_cubeFaceOneAt hX 0)
  let Y : Cube (Fin (n + 2)) D := X ⋙ F
  have hY0 : (Y.cubeFaceZeroAt 0).cubeComplex.Acyclic := h0
  have hY1 : (Y.cubeFaceOneAt 0).cubeComplex.Acyclic := h1
  let φ := NatTrans.cubeComplexMap (Y.cubeFaceMapAt 0)
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at hY0 hY1
  have hcone : HomotopyCategory.subcategoryAcyclic D
      ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).obj (CochainComplex.mappingCone φ)) :=
    ObjectProperty.ext_of_isTriangulatedClosed₃ (HomotopyCategory.subcategoryAcyclic D) _
      (HomotopyCategory.mappingCone_triangleh_distinguished φ) hY0 hY1
  have hshift : HomotopyCategory.subcategoryAcyclic D
      ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).obj (Y.cubeComplex⟦(1 : ℤ)⟧)) :=
    ObjectProperty.prop_of_iso (HomotopyCategory.subcategoryAcyclic D)
      ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).mapIso (Y.cubeComplexMappingConeIsoAt 0))
      hcone
  rw [IsCartesianCube, ← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  have hshift_comm := ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).commShiftIso (1 : ℤ)).app
    Y.cubeComplex
  have hshift' : HomotopyCategory.subcategoryAcyclic D
      (((HomotopyCategory.quotient D (ComplexShape.up ℤ)).obj Y.cubeComplex)⟦(1 : ℤ)⟧) :=
    ObjectProperty.prop_of_iso (HomotopyCategory.subcategoryAcyclic D) hshift_comm hshift
  exact (ObjectProperty.prop_shift_iff_of_isStableUnderShift
    (HomotopyCategory.subcategoryAcyclic D)
    ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).obj Y.cubeComplex) (1 : ℤ)).mp hshift'

end GoodwillieCalculus
