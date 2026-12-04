module

public import PaperLib.AlgebraicGeometry.Birational.RationalMap
public import PaperLib.AlgebraicGeometry.WeilDivisor.FinitePushforward
public import TauCeti.AlgebraicGeometry.Birational.RationalMap

/-!
# Dominant Rational Maps, Function-Field Equivalence, Birationality, and Degree

Develops unconditionally under standard Lean axioms:
1. **Dominant rational maps and function-field functoriality**
   (`PaperLib.AlgebraicGeometry.Scheme.Hom`, `PaperLib.AlgebraicGeometry.Scheme.RationalMap`):
   generic-point dominance criteria, contravariant function-field pullbacks `functionFieldMap` and
   `functionFieldAlgHom`, and the contravariant equivalence
   `dominantRationalMapEquivFunctionFieldAlgHom` with function-field $k$-algebra homomorphisms.
2. **Birationality and degree**: two-sided inverse and function-field bijectivity
   characterizations of birationality, and rational-map degree `degree` with multiplicativity under
   composition and birationality at degree `1`.
3. **Private witness** (`cremonaInvolution_rat_witness`): the Cremona involution
   $t \mapsto 1/t$ on $\mathbb{A}^1_{\mathbb{Q}}$, birational of degree `1` with domain $D(X)$
   strictly smaller than $\top$.

## Main definitions

* `PaperLib.AlgebraicGeometry.Scheme.RationalMap.functionFieldMap`, `functionFieldAlgHom`, and
  `dominantRationalMapEquivFunctionFieldAlgHom`.
* `PaperLib.AlgebraicGeometry.Scheme.RationalMap.degree`.

## Main results

* `PaperLib.AlgebraicGeometry.Scheme.RationalMap.dominantRationalMapEquivFunctionFieldAlgHom_apply`.
* `PaperLib.AlgebraicGeometry.Scheme.RationalMap.isBirational_iff_exists_twoSided_inv`.
* `PaperLib.AlgebraicGeometry.Scheme.RationalMap.degree_comp` and
  `degree_eq_one_iff_isBirational`.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  doi:10.1007/978-1-4757-3849-0.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002,
  doi:10.1093/oso/9780198502845.001.0001.
* I. R. Shafarevich, *Basic Algebraic Geometry 1: Varieties in Projective Space*, Springer, 1994,
  doi:10.1007/978-3-642-57908-0.
* J. Harris, *Algebraic Geometry: A First Course*, Graduate Texts in Mathematics 133, Springer,
  1992, doi:10.1007/978-1-4757-2189-8.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Polynomial

universe u

namespace PaperLib.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry.Scheme

section DominantAndFunctionField

variable {X Y Z S : Scheme.{u}}

/-- A scheme morphism `f : X ⟶ Y` is dominant iff its induced rational map is dominant. -/
@[grind =]
theorem Hom.isDominant_toRationalMap_iff (f : X ⟶ Y) :
    f.toRationalMap.IsDominant ↔ IsDominant f := by
  rw [Hom.toRationalMap, PartialMap.isDominant_toRationalMap_iff, Hom.toPartialMap_hom]
  refine ⟨fun h ↦ IsDominant.of_comp X.topIso.hom f (H := h), fun hf ↦ ?_⟩
  have : IsDominant X.topIso.hom := inferInstance
  exact (IsDominant.comp_iff (f := X.topIso.hom) (g := f)).mpr hf

namespace RationalMap

open _root_.AlgebraicGeometry.Scheme.RationalMap
  (eq_of_fromFunctionField_eq fromFunctionField_toRationalMap isOver_comp toRationalMap_comp)

private lemma genericPoint_mem_dense {W : Scheme.{u}} [IrreducibleSpace W] (U : W.Opens)
    (hU : Dense (U : Set W)) : genericPoint W ∈ U := by
  obtain ⟨x, hx⟩ := hU.nonempty
  exact (genericPoint_specializes x).mem_open U.isOpen hx

private lemma subsingleton_spec_field {K : Type u} [Field K] :
    Subsingleton (Spec (.of K)) :=
  ⟨fun p q ↦ PrimeSpectrum.ext <|
    ((Ideal.eq_bot_or_top p.asIdeal).resolve_right p.isPrime.ne_top).trans
      ((Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top).symm⟩

/-- A rational map `f : X ⤏ Y` is dominant iff it admits a dominant partial-map representative. -/
theorem isDominant_iff_exists_partialMap (f : X ⤏ Y) :
    f.IsDominant ↔ ∃ g : X.PartialMap Y, g.toRationalMap = f ∧ IsDominant g.hom := by
  refine ⟨fun _ ↦ ⟨f.representative, f.toRationalMap_representative, inferInstance⟩, ?_⟩
  rintro ⟨g, rfl, _⟩
  exact g.isDominant_toRationalMap_iff.mpr inferInstance

/-- A rational map `f : X ⤏ Y` is dominant iff every representing partial map is dominant. -/
theorem isDominant_iff_forall_partialMap (f : X ⤏ Y) :
    f.IsDominant ↔ ∀ g : X.PartialMap Y, g.toRationalMap = f → IsDominant g.hom := by
  refine ⟨fun _ g hg ↦ g.isDominant_toRationalMap_iff.mp (hg.symm ▸ ‹f.IsDominant›), fun h ↦ ?_⟩
  have := h f.representative f.toRationalMap_representative
  rw [← f.toRationalMap_representative]
  infer_instance

private lemma fromSpecStalkOfMem_eq_inv_functionFieldMap [IrreducibleSpace X]
    (U : X.Opens) [IrreducibleSpace U.toScheme] (hU : Dense (U : Set X)) :
    have : IsDominant U.ι := Opens.isDominant_ι hU
    have : IsIso U.ι.functionFieldMap := IsBirational.isIso_functionFieldMap U.ι
    U.fromSpecStalkOfMem (genericPoint X) (genericPoint_mem_dense U hU) =
      Spec.map (CategoryTheory.inv U.ι.functionFieldMap) ≫
        U.toScheme.fromSpecStalk (genericPoint U.toScheme) := by
  have : IsDominant U.ι := Opens.isDominant_ι hU
  have : IsIso U.ι.functionFieldMap := IsBirational.isIso_functionFieldMap U.ι
  rw [← cancel_mono U.ι, Scheme.Opens.fromSpecStalkOfMem_ι, Category.assoc,
    ← Hom.SpecMap_functionFieldMap_fromSpecStalk, ← Spec.map_comp_assoc, IsIso.hom_inv_id,
    Spec.map_id, Category.id_comp]

private lemma partialMap_fromFunctionField_closedPoint [IrreducibleSpace X]
    (g : X.PartialMap Y) [IrreducibleSpace g.domain.toScheme] :
    g.fromFunctionField (IsLocalRing.closedPoint X.functionField) =
      g.hom (genericPoint g.domain.toScheme) := by
  have : IsDominant g.domain.ι := Opens.isDominant_ι g.dense_domain
  have : IsIso g.domain.ι.functionFieldMap := IsBirational.isIso_functionFieldMap g.domain.ι
  have hfac : g.fromFunctionField = Spec.map (CategoryTheory.inv g.domain.ι.functionFieldMap) ≫
      g.domain.toScheme.fromSpecStalk (genericPoint g.domain.toScheme) ≫ g.hom := by
    rw [PartialMap.fromFunctionField, PartialMap.fromSpecStalkOfMem,
      fromSpecStalkOfMem_eq_inv_functionFieldMap g.domain g.dense_domain, Category.assoc]
  have hcomp : (Spec.map (CategoryTheory.inv g.domain.ι.functionFieldMap) ≫
        g.domain.toScheme.fromSpecStalk (genericPoint g.domain.toScheme) ≫ g.hom)
      (IsLocalRing.closedPoint X.functionField) =
      g.hom (g.domain.toScheme.fromSpecStalk (genericPoint g.domain.toScheme)
        ((Spec.map (CategoryTheory.inv g.domain.ι.functionFieldMap))
          (IsLocalRing.closedPoint X.functionField))) := rfl
  have hloc : IsLocalHom (CategoryTheory.inv g.domain.ι.functionFieldMap).hom := inferInstance
  have hpt : (Spec.map (CategoryTheory.inv g.domain.ι.functionFieldMap))
      (IsLocalRing.closedPoint X.functionField) =
      IsLocalRing.closedPoint g.domain.toScheme.functionField :=
    PrimeSpectrum.ext (IsLocalRing.maximalIdeal_comap _)
  rw [hfac, hcomp]
  exact (congrArg (fun p ↦ g.hom (g.domain.toScheme.fromSpecStalk
    (genericPoint g.domain.toScheme) p)) hpt).trans
    (congrArg g.hom Scheme.fromSpecStalk_closedPoint)

/-- Between irreducible schemes, a rational map `f : X ⤏ Y` is dominant iff its generic-point
morphism `f.fromFunctionField : Spec K(X) ⟶ Y` maps the closed point to `genericPoint Y`. -/
theorem isDominant_iff_fromFunctionField_closedPoint [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⤏ Y) :
    f.IsDominant ↔ f.fromFunctionField (IsLocalRing.closedPoint X.functionField) =
      genericPoint Y := by
  obtain ⟨g, rfl⟩ := f.exists_rep
  have : Nonempty g.domain.toScheme := g.dense_domain.nonempty.to_subtype
  have : IrreducibleSpace g.domain.toScheme := g.domain.ι.isOpenEmbedding.irreducibleSpace
  rw [PartialMap.isDominant_toRationalMap_iff, isDominant_iff_genericPoint_eq,
    fromFunctionField_toRationalMap, partialMap_fromFunctionField_closedPoint]

/-- The contravariant ring homomorphism `f^* : K(Y) →+* K(X)` on generic stalks (function fields
when `X` and `Y` are integral) induced by a dominant rational map `f : X ⤏ Y`. -/
noncomputable def functionFieldMap [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⤏ Y) [f.IsDominant] : Y.functionField →+* X.functionField :=
  have : Nonempty f.representative.domain := f.representative.dense_domain.nonempty.to_subtype
  have : IrreducibleSpace f.representative.domain :=
    f.representative.domain.ι.isOpenEmbedding.irreducibleSpace
  have : IsDominant f.representative.domain.ι := Opens.isDominant_ι f.representative.dense_domain
  have : IsIso f.representative.domain.ι.functionFieldMap :=
    IsBirational.isIso_functionFieldMap f.representative.domain.ι
  (f.representative.hom.functionFieldMap ≫
    CategoryTheory.inv f.representative.domain.ι.functionFieldMap).hom

/-- Characteristic identity of `RationalMap.functionFieldMap`: `Spec f^*` followed by
`Spec K(Y) ⟶ Y` equals `f.fromFunctionField : Spec K(X) ⟶ Y`. -/
@[reassoc (attr := simp)]
theorem SpecMap_functionFieldMap_fromSpecStalk [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⤏ Y) [f.IsDominant] :
    Spec.map (CommRingCat.ofHom (functionFieldMap f)) ≫ Y.fromSpecStalk (genericPoint Y) =
      f.fromFunctionField := by
  have : Nonempty f.representative.domain := f.representative.dense_domain.nonempty.to_subtype
  have : IrreducibleSpace f.representative.domain :=
    f.representative.domain.ι.isOpenEmbedding.irreducibleSpace
  have : IsDominant f.representative.domain.ι := Opens.isDominant_ι f.representative.dense_domain
  have : IsIso f.representative.domain.ι.functionFieldMap :=
    IsBirational.isIso_functionFieldMap f.representative.domain.ι
  have hrep : f.fromFunctionField = f.representative.fromFunctionField := by
    conv_lhs => rw [← f.toRationalMap_representative, fromFunctionField_toRationalMap]
  rw [hrep, functionFieldMap, CommRingCat.ofHom_hom, Spec.map_comp_assoc,
    Hom.SpecMap_functionFieldMap_fromSpecStalk, ← Category.assoc,
    ← fromSpecStalkOfMem_eq_inv_functionFieldMap _ f.representative.dense_domain]
  rfl

/-- Uniqueness characterization of `RationalMap.functionFieldMap`. -/
theorem eq_functionFieldMap_iff [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⤏ Y) [f.IsDominant] (φ : Y.functionField →+* X.functionField) :
    φ = functionFieldMap f ↔
      Spec.map (CommRingCat.ofHom φ) ≫ Y.fromSpecStalk (genericPoint Y) = f.fromFunctionField := by
  rw [← SpecMap_functionFieldMap_fromSpecStalk f, cancel_mono, Spec.map_inj]
  exact ⟨fun h ↦ by rw [h], fun h ↦ congrArg CommRingCat.Hom.hom h⟩

/-- Congruence of `RationalMap.functionFieldMap` under equality of dominant rational maps. -/
theorem functionFieldMap_congr [IrreducibleSpace X] [IrreducibleSpace Y]
    {f g : X ⤏ Y} [f.IsDominant] [g.IsDominant] (h : f = g) :
    functionFieldMap f = functionFieldMap g := by
  subst h; rfl

/-- The identity rational map induces the identity on the function field. -/
@[grind =]
theorem functionFieldMap_id [IrreducibleSpace X] :
    functionFieldMap (RationalMap.id X) = RingHom.id X.functionField := by
  symm
  rw [eq_functionFieldMap_iff, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp,
    RationalMap.id, fromFunctionField_toRationalMap, PartialMap.fromFunctionField,
    PartialMap.id, PartialMap.fromSpecStalkOfMem_toPartialMap, Category.comp_id]

/-- `RationalMap.functionFieldMap` agrees with `Scheme.Hom.functionFieldMap` on morphisms. -/
@[simp, grind =]
theorem functionFieldMap_toRationalMap [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) [IsDominant f] :
    functionFieldMap f.toRationalMap = f.functionFieldMap.hom := by
  symm
  rw [eq_functionFieldMap_iff, CommRingCat.ofHom_hom, Hom.SpecMap_functionFieldMap_fromSpecStalk,
    Hom.toRationalMap, fromFunctionField_toRationalMap, PartialMap.fromFunctionField,
    PartialMap.fromSpecStalkOfMem_toPartialMap]

/-- The generic-point morphism of a composition `f.comp g` factors through `Spec f^*`. -/
@[simp, reassoc]
theorem fromFunctionField_comp [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⤏ Y) [f.IsDominant] (g : Y ⤏ Z) :
    (f.comp g).fromFunctionField =
      Spec.map (CommRingCat.ofHom (functionFieldMap f)) ≫ g.fromFunctionField := by
  obtain ⟨f₀, rfl⟩ := f.exists_rep
  obtain ⟨g₀, rfl⟩ := g.exists_rep
  have : IsDominant f₀.hom := f₀.isDominant_toRationalMap_iff.mp inferInstance
  have : Nonempty f₀.domain := f₀.dense_domain.nonempty.to_subtype
  have : IrreducibleSpace f₀.domain := f₀.domain.ι.isOpenEmbedding.irreducibleSpace
  have : Nonempty g₀.domain := g₀.dense_domain.nonempty.to_subtype
  have : IrreducibleSpace g₀.domain := g₀.domain.ι.isOpenEmbedding.irreducibleSpace
  rw [toRationalMap_comp f₀ g₀, fromFunctionField_toRationalMap, fromFunctionField_toRationalMap]
  let W : f₀.domain.toScheme.Opens := f₀.hom ⁻¹ᵁ g₀.domain
  have hηf := genericPoint_mem_dense f₀.domain f₀.dense_domain
  have hηg := genericPoint_mem_dense g₀.domain g₀.dense_domain
  have hηW : genericPoint X ∈ f₀.domain.ι ''ᵁ W :=
    (PartialMap.comp_domain f₀ g₀) ▸ genericPoint_mem_dense _ (f₀.comp g₀).dense_domain
  have h1 : (f₀.domain.ι ''ᵁ W).fromSpecStalkOfMem (genericPoint X) hηW ≫
      (f₀.domain.ι.isoImage W).inv ≫ W.ι = f₀.domain.fromSpecStalkOfMem (genericPoint X) hηf := by
    rw [← cancel_mono f₀.domain.ι, Category.assoc, Category.assoc, Scheme.Hom.isoImage_inv_ι,
      Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.Opens.fromSpecStalkOfMem_ι]
  have h2 : (f₀.domain.ι ''ᵁ W).fromSpecStalkOfMem (genericPoint X) hηW ≫
      (f₀.domain.ι.isoImage W).inv ≫ (f₀.hom ∣_ g₀.domain) =
      Spec.map (CommRingCat.ofHom (functionFieldMap f₀.toRationalMap)) ≫
        g₀.domain.fromSpecStalkOfMem (genericPoint Y) hηg := by
    rw [← cancel_mono g₀.domain.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, SpecMap_functionFieldMap_fromSpecStalk,
      fromFunctionField_toRationalMap, PartialMap.fromFunctionField, PartialMap.fromSpecStalkOfMem]
    exact congrArg (· ≫ f₀.hom) ((Category.assoc _ _ _).trans h1)
  have hcomp : (f₀.comp g₀).fromFunctionField =
      ((f₀.domain.ι ''ᵁ W).fromSpecStalkOfMem (genericPoint X) hηW ≫
        (f₀.domain.ι.isoImage W).inv ≫ (f₀.hom ∣_ g₀.domain)) ≫ g₀.hom := by
    rw [PartialMap.fromFunctionField, PartialMap.fromSpecStalkOfMem]; rfl
  rw [hcomp, h2, Category.assoc, PartialMap.fromFunctionField, PartialMap.fromSpecStalkOfMem]

/-- Contravariant functoriality `(f.comp g)^* = f^* ∘ g^*` on function fields. -/
@[simp, grind =]
theorem functionFieldMap_comp [IrreducibleSpace X] [IrreducibleSpace Y] [IrreducibleSpace Z]
    (f : X ⤏ Y) [f.IsDominant] (g : Y ⤏ Z) [g.IsDominant] :
    functionFieldMap (f.comp g) = (functionFieldMap f).comp (functionFieldMap g) := by
  symm
  rw [eq_functionFieldMap_iff]
  change Spec.map (CommRingCat.ofHom (functionFieldMap g) ≫
      CommRingCat.ofHom (functionFieldMap f)) ≫
    Z.fromSpecStalk (genericPoint Z) = _
  rw [Spec.map_comp_assoc, SpecMap_functionFieldMap_fromSpecStalk, fromFunctionField_comp]

/-- The identity rational map on `X` is a map over any structure morphism `sX : X ⟶ S`. -/
scoped instance instIsOverId (X : Scheme.{u}) (sX : X ⟶ S) : (RationalMap.id X).IsOver sX sX :=
  ⟨⟨PartialMap.id X, Hom.isOver_toPartialMap (Category.id_comp sX), rfl⟩⟩

/-- An `S`-morphism `f : X ⟶ Y` induces an `S`-rational map `X ⤏ Y`. -/
scoped instance instIsOverToRationalMap [Scheme.Over X S] [Scheme.Over Y S] (f : X ⟶ Y)
    [Hom.IsOver f S] : f.toRationalMap.IsOver (X ↘ S) (Y ↘ S) :=
  have := f.isOver_toPartialMap (comp_over f S)
  inferInstance

/-- Composition of dominant `S`-rational maps is an `S`-rational map. -/
scoped instance instIsOverComp [PreirreducibleSpace X] [IrreducibleSpace Y] [Nonempty Z]
    [Scheme.Over X S] [Scheme.Over Y S] [Scheme.Over Z S]
    (f : X ⤏ Y) [f.IsDominant] [f.IsOver (X ↘ S) (Y ↘ S)]
    (g : Y ⤏ Z) [g.IsDominant] [g.IsOver (Y ↘ S) (Z ↘ S)] :
    (f.comp g).IsOver (X ↘ S) (Z ↘ S) :=
  isOver_comp f ‹_› g ‹_›

section OverBaseRing

variable (k : Type u) [CommRing k]

/-- The function-field pullback `f^*` along a dominant `k`-rational map preserves `k`-scalars. -/
theorem functionFieldMap_algebraMap [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [IsIntegral X] [IsIntegral Y] (f : X ⤏ Y) [f.IsDominant]
    [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))] (c : k) :
    functionFieldMap f (algebraMap k Y.functionField c) = algebraMap k X.functionField c := by
  obtain ⟨g, _, rfl⟩ := f.exists_partialMap_over (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))
  have : IsDominant g.hom := g.isDominant_toRationalMap_iff.mp inferInstance
  have : Nonempty g.domain := g.dense_domain.nonempty.to_subtype
  have h1 : g.fromFunctionField ≫ (Y ↘ Spec (.of k)) =
      X.fromSpecStalk (genericPoint X) ≫ (X ↘ Spec (.of k)) := by
    rw [PartialMap.fromFunctionField, PartialMap.fromSpecStalkOfMem, Category.assoc,
      g.over (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)), Scheme.Opens.fromSpecStalkOfMem_ι_assoc]
  have h : Spec.map (CommRingCat.ofHom (algebraMap k Y.functionField) ≫
      CommRingCat.ofHom (functionFieldMap g.toRationalMap)) =
      Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)) := by
    rw [Spec.map_comp, ← Scheme.fromSpecStalk_genericPoint_comp_over,
      ← Scheme.fromSpecStalk_genericPoint_comp_over,
      SpecMap_functionFieldMap_fromSpecStalk_assoc, fromFunctionField_toRationalMap, h1]
  exact congr($(Spec.map_injective h) c)

/-- The `k`-algebra homomorphism `Y.functionField →ₐ[k] X.functionField` induced by a dominant
`k`-rational map `f : X ⤏ Y` between integral `k`-schemes. -/
noncomputable def functionFieldAlgHom [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [IsIntegral X] [IsIntegral Y] (f : X ⤏ Y) [f.IsDominant]
    [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))] :
    Y.functionField →ₐ[k] X.functionField where
  __ := functionFieldMap f
  commutes' := functionFieldMap_algebraMap k f

/-- Evaluating `RationalMap.functionFieldAlgHom` agrees with `RationalMap.functionFieldMap`. -/
@[simp, grind =]
theorem functionFieldAlgHom_apply [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [IsIntegral X] [IsIntegral Y] (f : X ⤏ Y) [f.IsDominant]
    [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))] (a : Y.functionField) :
    functionFieldAlgHom k f a = functionFieldMap f a := by rfl

/-- The identity rational map induces the identity `k`-algebra map on `X.functionField`. -/
@[grind =]
theorem functionFieldAlgHom_id [Scheme.Over X (Spec (.of k))] [IsIntegral X] :
    functionFieldAlgHom k (RationalMap.id X) = AlgHom.id k X.functionField := by
  ext a; simp

/-- `RationalMap.functionFieldAlgHom` is contravariantly functorial under composition. -/
@[simp, grind =]
theorem functionFieldAlgHom_comp [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [Scheme.Over Z (Spec (.of k))] [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (f : X ⤏ Y) [f.IsDominant] [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))]
    (g : Y ⤏ Z) [g.IsDominant] [g.IsOver (Y ↘ Spec (.of k)) (Z ↘ Spec (.of k))] :
    functionFieldAlgHom k (f.comp g) =
      (functionFieldAlgHom k f).comp (functionFieldAlgHom k g) := by
  ext a; simp

/-- `RationalMap.functionFieldAlgHom` agrees with `Scheme.Hom.functionFieldAlgHom` on morphisms. -/
@[simp, grind =]
theorem functionFieldAlgHom_toRationalMap [Scheme.Over X (Spec (.of k))]
    [Scheme.Over Y (Spec (.of k))] [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] [Hom.IsOver f (Spec (.of k))] :
    functionFieldAlgHom k f.toRationalMap = f.functionFieldAlgHom k := by
  ext a; simp

private lemma specMap_fromSpecStalk_closedPoint [IsIntegral X] [IsIntegral Y]
    (ψ : Y.functionField →+* X.functionField) :
    (Spec.map (CommRingCat.ofHom ψ) ≫ Y.fromSpecStalk (genericPoint Y))
      (IsLocalRing.closedPoint X.functionField) = genericPoint Y := by
  have : Subsingleton (Spec Y.functionField) := subsingleton_spec_field
  calc (Spec.map (CommRingCat.ofHom ψ) ≫ Y.fromSpecStalk (genericPoint Y))
        (IsLocalRing.closedPoint X.functionField)
      = Y.fromSpecStalk (genericPoint Y)
          ((Spec.map (CommRingCat.ofHom ψ)) (IsLocalRing.closedPoint X.functionField)) := rfl
    _ = Y.fromSpecStalk (genericPoint Y) (IsLocalRing.closedPoint Y.functionField) :=
        congrArg (Y.fromSpecStalk (genericPoint Y)) (Subsingleton.elim _ _)
    _ = genericPoint Y := Scheme.fromSpecStalk_closedPoint

/-- **Contravariant equivalence between dominant `k`-rational maps and `k`-algebra homomorphisms
of function fields.** For integral `k`-schemes `X` and `Y` with `Y` locally of finite type over
`Spec k` (in particular any two `k`-varieties), dominant `k`-rational maps `X ⤏ Y` correspond
bijectively to `k`-algebra homomorphisms `Y.functionField →ₐ[k] X.functionField`. -/
noncomputable def dominantRationalMapEquivFunctionFieldAlgHom
    (X Y : Scheme.{u}) [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [IsIntegral X] [IsIntegral Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] :
    { f : X ⤏ Y // f.IsDominant ∧ f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) } ≃
      (Y.functionField →ₐ[k] X.functionField) where
  toFun f :=
    have := f.2.1; have := f.2.2
    functionFieldAlgHom k f.1
  invFun ψ := by
    let φ : Spec X.functionField ⟶ Y :=
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Y.fromSpecStalk (genericPoint Y)
    have hφ : φ ≫ (Y ↘ Spec (.of k)) = X.fromSpecStalk (genericPoint X) ≫ (X ↘ Spec (.of k)) :=
      Scheme.specMap_comp_fromSpecStalk_genericPoint_comp_over k
        (CommRingCat.ofHom ψ.toRingHom) ψ.commutes
    let r := RationalMap.equivFunctionField (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ⟨φ, hφ⟩
    have hff : r.1.fromFunctionField = φ :=
      RationalMap.fromFunctionField_ofFunctionField (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) φ hφ
    have hdom : r.1.IsDominant := by
      rw [isDominant_iff_fromFunctionField_closedPoint, hff]
      exact specMap_fromSpecStalk_closedPoint ψ.toRingHom
    exact ⟨r.1, hdom, RationalMap.isOver_iff.mpr r.2⟩
  left_inv f := by
    have := f.2.1; have := f.2.2
    refine Subtype.ext (RationalMap.eq_of_fromFunctionField_eq _ _ ?_)
    exact (RationalMap.fromFunctionField_ofFunctionField _ _ _ _).trans
      (SpecMap_functionFieldMap_fromSpecStalk f.1)
  right_inv ψ := by
    let φ : Spec X.functionField ⟶ Y :=
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Y.fromSpecStalk (genericPoint Y)
    have hφ : φ ≫ (Y ↘ Spec (.of k)) = X.fromSpecStalk (genericPoint X) ≫ (X ↘ Spec (.of k)) :=
      Scheme.specMap_comp_fromSpecStalk_genericPoint_comp_over k
        (CommRingCat.ofHom ψ.toRingHom) ψ.commutes
    let f := RationalMap.ofFunctionField (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) φ hφ
    have hff : f.fromFunctionField = φ :=
      RationalMap.fromFunctionField_ofFunctionField (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) φ hφ
    have : f.IsDominant :=
      (isDominant_iff_fromFunctionField_closedPoint f).mpr
        (hff.symm ▸ specMap_fromSpecStalk_closedPoint ψ.toRingHom)
    ext a
    exact (RingHom.congr_fun ((eq_functionFieldMap_iff f ψ.toRingHom).mpr hff.symm) a).symm

/-- Forward evaluation of `dominantRationalMapEquivFunctionFieldAlgHom`. -/
@[simp]
theorem dominantRationalMapEquivFunctionFieldAlgHom_apply
    (X Y : Scheme.{u}) [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [IsIntegral X] [IsIntegral Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (f : { f : X ⤏ Y // f.IsDominant ∧ f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) }) :
    have := f.2.1; have := f.2.2
    dominantRationalMapEquivFunctionFieldAlgHom k X Y f = functionFieldAlgHom k f.1 := by rfl

end OverBaseRing

section BirationalityAndDegree

private lemma partialMap_twoSided_lift {A B : Scheme.{u}} [IrreducibleSpace A] [Nonempty B]
    (f₀ : A.PartialMap B) (g₀ : B.PartialMap A) [IsDominant f₀.hom]
    (hcomp : (f₀.comp g₀).toRationalMap = RationalMap.id A) :
    ∃ (W : A.Opens) (_hW : Dense (W : Set A)) (hWf : W ≤ f₀.domain)
      (hIm : Set.range (A.homOfLE hWf ≫ f₀.hom) ⊆ (g₀.domain : Set B)),
      IsOpenImmersion.lift g₀.domain.ι (A.homOfLE hWf ≫ f₀.hom)
        (by simpa [Scheme.Opens.range_ι] using hIm) ≫ g₀.hom = W.ι := by
  rw [RationalMap.id, PartialMap.toRationalMap_eq_iff] at hcomp
  rcases hcomp with ⟨W, hW, hWl, hWr, he⟩
  have hWf : W ≤ f₀.domain := hWl.trans ((Set.image_subset_range _ _).trans_eq Subtype.range_val)
  have hIm : Set.range (A.homOfLE hWf ≫ f₀.hom) ⊆ (g₀.domain : Set B) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu, hux⟩ := hWl x.2
    have hx : A.homOfLE hWf x = u := f₀.domain.ι.isOpenEmbedding.injective <|
      (by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; rfl :
        f₀.domain.ι (A.homOfLE hWf x) = x.1).trans hux.symm
    change f₀.hom (A.homOfLE hWf x) ∈ g₀.domain
    rw [hx]; exact hu
  refine ⟨W, hW, hWf, hIm, ?_⟩
  let D : A.Opens := f₀.domain.ι ''ᵁ (f₀.hom ⁻¹ᵁ g₀.domain)
  have hWl' : W ≤ D := hWl.trans_eq (PartialMap.comp_domain f₀ g₀)
  have hlift : IsOpenImmersion.lift g₀.domain.ι (A.homOfLE hWf ≫ f₀.hom)
      (by simpa [Scheme.Opens.range_ι] using hIm) =
      A.homOfLE hWl' ≫ (f₀.domain.ι.isoImage _).inv ≫ (f₀.hom ∣_ g₀.domain) := by
    rw [← cancel_mono g₀.domain.ι, IsOpenImmersion.lift_fac, Category.assoc, Category.assoc,
      morphismRestrict_ι, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← cancel_mono f₀.domain.ι, Category.assoc, Category.assoc, Scheme.Hom.isoImage_inv_ι,
      Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  have he' : A.homOfLE hWl ≫ (f₀.comp g₀).hom = A.homOfLE hWr ≫ (PartialMap.id A).hom := he
  have hcomp_hom : A.homOfLE hWl' ≫ (f₀.domain.ι.isoImage _).inv ≫
      (f₀.hom ∣_ g₀.domain) ≫ g₀.hom = A.homOfLE hWl ≫ (f₀.comp g₀).hom := by
    simp only [PartialMap.comp]
  have hid_hom : A.homOfLE hWr ≫ (PartialMap.id A).hom = W.ι := by
    dsimp only [PartialMap.id]
    rw [Hom.toPartialMap_hom, Category.comp_id]
    exact Scheme.homOfLE_ι A hWr
  rw [hlift, Category.assoc, Category.assoc, hcomp_hom, he', hid_hom]

/-- **Two-sided inverse characterization of birationality.** Between irreducible schemes, a
rational map `f : X ⤏ Y` is birational iff it is dominant and admits a dominant two-sided
rational inverse `g : Y ⤏ X`. -/
theorem isBirational_iff_exists_twoSided_inv [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⤏ Y) :
    f.IsBirational ↔
      ∃ (_ : f.IsDominant) (g : Y ⤏ X) (_ : g.IsDominant),
        f.comp g = RationalMap.id X ∧ g.comp f = RationalMap.id Y := by
  refine ⟨fun _ ↦ ⟨inferInstance, f.inv, inferInstance, f.comp_inv, f.inv_comp⟩, ?_⟩
  rintro ⟨hfdom, g, hgdom, hfg, hgf⟩
  obtain ⟨f₀, rfl⟩ := f.exists_rep
  obtain ⟨g₀, rfl⟩ := g.exists_rep
  have : IsDominant f₀.hom := f₀.isDominant_toRationalMap_iff.mp hfdom
  have : IsDominant g₀.hom := g₀.isDominant_toRationalMap_iff.mp hgdom
  rw [toRationalMap_comp] at hfg hgf
  obtain ⟨W₁, hW₁, hW₁f, hIm₁, hfg₁⟩ := partialMap_twoSided_lift f₀ g₀ hfg
  obtain ⟨W₂, hW₂, hW₂g, hIm₂, hgf₁⟩ := partialMap_twoSided_lift g₀ f₀ hgf
  let f₁ : W₁.toScheme ⟶ Y := X.homOfLE hW₁f ≫ f₀.hom
  let g₁ : W₂.toScheme ⟶ X := Y.homOfLE hW₂g ≫ g₀.hom
  have hf₁_dom : IsDominant f₁ :=
    have : IsDominant (X.homOfLE hW₁f) := Opens.isDominant_homOfLE hW₁ hW₁f; inferInstance
  have hg₁_dom : IsDominant g₁ :=
    have : IsDominant (Y.homOfLE hW₂g) := Opens.isDominant_homOfLE hW₂ hW₂g; inferInstance
  let U : X.Opens := W₁.ι ''ᵁ (f₁ ⁻¹ᵁ W₂)
  let V : Y.Opens := W₂.ι ''ᵁ (g₁ ⁻¹ᵁ W₁)
  have hU_dense : Dense (U : Set X) := U.2.dense <| by
    obtain ⟨_, hx₂, x, rfl⟩ := hf₁_dom.denseRange.inter_open_nonempty W₂ W₂.2 hW₂.nonempty
    exact ⟨W₁.ι x, x, hx₂, rfl⟩
  have hV_dense : Dense (V : Set Y) := V.2.dense <| by
    obtain ⟨_, hy₁, y, rfl⟩ := hg₁_dom.denseRange.inter_open_nonempty W₁ W₁.2 hW₁.nonempty
    exact ⟨W₂.ι y, y, hy₁, rfl⟩
  have hUW : U ≤ W₁ := (Set.image_subset_range _ _).trans_eq Subtype.range_val
  have hVW : V ≤ W₂ := (Set.image_subset_range _ _).trans_eq Subtype.range_val
  let fU : U.toScheme ⟶ Y := X.homOfLE hUW ≫ f₁
  let gV : V.toScheme ⟶ X := Y.homOfLE hVW ≫ g₁
  have hIm₁' : Set.range f₁ ⊆ (g₀.domain : Set Y) := hIm₁
  have hIm₂' : Set.range g₁ ⊆ (f₀.domain : Set X) := hIm₂
  have hfgU : ∀ x : U.toScheme, fU x ∈ V := fun x ↦ by
    obtain ⟨x₁, hx₁, hxx₁⟩ := x.2
    have hx₁' : f₁ x₁ ∈ W₂ := hx₁
    let y₂ : W₂.toScheme := ⟨f₁ x₁, hx₁'⟩
    have hx : X.homOfLE hUW x = x₁ := W₁.ι.isOpenEmbedding.injective <|
      (by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; rfl :
        W₁.ι (X.homOfLE hUW x) = x.1).trans hxx₁.symm
    have hlift_eq : IsOpenImmersion.lift g₀.domain.ι f₁
        (by simpa [Scheme.Opens.range_ι] using hIm₁') x₁ =
        Y.homOfLE hW₂g y₂ := g₀.domain.ι.isOpenEmbedding.injective (by
      calc g₀.domain.ι (IsOpenImmersion.lift g₀.domain.ι f₁ _ x₁)
          = (IsOpenImmersion.lift g₀.domain.ι f₁ _ ≫ g₀.domain.ι) x₁ := by
              rw [Scheme.Hom.comp_apply]
        _ = f₁ x₁ := by rw [IsOpenImmersion.lift_fac]
        _ = W₂.ι y₂ := rfl
        _ = (Y.homOfLE hW₂g ≫ g₀.domain.ι) y₂ := by rw [Scheme.homOfLE_ι]
        _ = g₀.domain.ι (Y.homOfLE hW₂g y₂) := by rw [Scheme.Hom.comp_apply])
    have hmem : g₁ y₂ ∈ W₁ := by
      change g₀.hom (Y.homOfLE hW₂g y₂) ∈ W₁
      rw [← hlift_eq, ← Scheme.Hom.comp_apply, hfg₁]; exact x₁.2
    refine ⟨y₂, hmem, ?_⟩
    change W₂.ι y₂ = fU x
    rw [show fU x = f₁ (X.homOfLE hUW x) from rfl, hx]; rfl
  have hgfV : ∀ y : V.toScheme, gV y ∈ U := fun y ↦ by
    obtain ⟨y₂, hy₂, hyy₂⟩ := y.2
    have hy₂' : g₁ y₂ ∈ W₁ := hy₂
    let x₁ : W₁.toScheme := ⟨g₁ y₂, hy₂'⟩
    have hy : Y.homOfLE hVW y = y₂ := W₂.ι.isOpenEmbedding.injective <|
      (by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; rfl :
        W₂.ι (Y.homOfLE hVW y) = y.1).trans hyy₂.symm
    have hlift_eq : IsOpenImmersion.lift f₀.domain.ι g₁
        (by simpa [Scheme.Opens.range_ι] using hIm₂') y₂ =
        X.homOfLE hW₁f x₁ := f₀.domain.ι.isOpenEmbedding.injective (by
      calc f₀.domain.ι (IsOpenImmersion.lift f₀.domain.ι g₁ _ y₂)
          = (IsOpenImmersion.lift f₀.domain.ι g₁ _ ≫ f₀.domain.ι) y₂ := by
              rw [Scheme.Hom.comp_apply]
        _ = g₁ y₂ := by rw [IsOpenImmersion.lift_fac]
        _ = W₁.ι x₁ := rfl
        _ = (X.homOfLE hW₁f ≫ f₀.domain.ι) x₁ := by rw [Scheme.homOfLE_ι]
        _ = f₀.domain.ι (X.homOfLE hW₁f x₁) := by rw [Scheme.Hom.comp_apply])
    have hmem : f₁ x₁ ∈ W₂ := by
      change f₀.hom (X.homOfLE hW₁f x₁) ∈ W₂
      rw [← hlift_eq, ← Scheme.Hom.comp_apply, hgf₁]; exact y₂.2
    refine ⟨x₁, hmem, ?_⟩
    change W₁.ι x₁ = gV y
    rw [show gV y = g₁ (Y.homOfLE hVW y) from rfl, hy]; rfl
  let α : U.toScheme ⟶ V.toScheme :=
    IsOpenImmersion.lift V.ι fU (by rintro _ ⟨x, rfl⟩; simpa [Scheme.Opens.range_ι] using hfgU x)
  let β : V.toScheme ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι gV (by rintro _ ⟨y, rfl⟩; simpa [Scheme.Opens.range_ι] using hgfV y)
  have hα_fac : α ≫ V.ι = fU := IsOpenImmersion.lift_fac _ _ _
  have hβ_fac : β ≫ U.ι = gV := IsOpenImmersion.lift_fac _ _ _
  have hαβ : α ≫ β = 𝟙 U.toScheme := by
    rw [← cancel_mono U.ι, Category.id_comp, Category.assoc, hβ_fac]
    have h1 : α ≫ Y.homOfLE hVW ≫ Y.homOfLE hW₂g =
        X.homOfLE hUW ≫ IsOpenImmersion.lift g₀.domain.ι f₁
          (by simpa [Scheme.Opens.range_ι] using hIm₁') := by
      rw [← cancel_mono g₀.domain.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
        Scheme.homOfLE_ι, hα_fac, Category.assoc, IsOpenImmersion.lift_fac]
    calc α ≫ gV = (α ≫ Y.homOfLE hVW ≫ Y.homOfLE hW₂g) ≫ g₀.hom := by simp [gV, g₁]
      _ = X.homOfLE hUW ≫ (IsOpenImmersion.lift g₀.domain.ι f₁ _ ≫ g₀.hom) := by
        rw [h1, Category.assoc]
      _ = U.ι := by rw [hfg₁, Scheme.homOfLE_ι]
  have hβα : β ≫ α = 𝟙 V.toScheme := by
    rw [← cancel_mono V.ι, Category.id_comp, Category.assoc, hα_fac]
    have h1 : β ≫ X.homOfLE hUW ≫ X.homOfLE hW₁f =
        Y.homOfLE hVW ≫ IsOpenImmersion.lift f₀.domain.ι g₁
          (by simpa [Scheme.Opens.range_ι] using hIm₂') := by
      rw [← cancel_mono f₀.domain.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
        Scheme.homOfLE_ι, hβ_fac, Category.assoc, IsOpenImmersion.lift_fac]
    calc β ≫ fU = (β ≫ X.homOfLE hUW ≫ X.homOfLE hW₁f) ≫ f₀.hom := by simp [fU, f₁]
      _ = Y.homOfLE hVW ≫ (IsOpenImmersion.lift f₀.domain.ι g₁ _ ≫ f₀.hom) := by
        rw [h1, Category.assoc]
      _ = V.ι := by rw [hgf₁, Scheme.homOfLE_ι]
  refine ⟨⟨⟨U, hU_dense, V, hV_dense, ⟨α, β, hαβ, hβα⟩⟩,
    PartialMap.toRationalMap_eq_iff.mpr ⟨U, hU_dense, le_rfl, hUW.trans hW₁f, ?_⟩⟩⟩
  dsimp only [PartialMap.restrict, PartialIso.toPartialMap]
  rw [Scheme.homOfLE_rfl, Category.id_comp, hα_fac]
  simp only [fU, f₁, ← Category.assoc, Scheme.homOfLE_homOfLE]

/-- A birational rational map between irreducible schemes induces a bijection on function fields. -/
theorem bijective_functionFieldMap_of_isBirational [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⤏ Y) [f.IsBirational] : Function.Bijective (functionFieldMap f) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨functionFieldMap f.inv, fun a ↦ ?_, fun b ↦ ?_⟩
  · exact RingHom.congr_fun ((functionFieldMap_comp f.inv f).symm.trans
      ((functionFieldMap_congr f.inv_comp).trans functionFieldMap_id)) a
  · exact RingHom.congr_fun ((functionFieldMap_comp f f.inv).symm.trans
      ((functionFieldMap_congr f.comp_inv).trans functionFieldMap_id)) b

/-- **Function-field criterion for birationality.** For dominant `S`-rational maps between integral
`S`-schemes with `X` locally of finite type over `S`, `f : X ⤏ Y` is birational iff
`f^* : K(Y) →+* K(X)` is bijective. -/
theorem isBirational_iff_bijective_functionFieldMap [Scheme.Over X S] [Scheme.Over Y S]
    [IsIntegral X] [IsIntegral Y] [LocallyOfFiniteType (X ↘ S)]
    (f : X ⤏ Y) [f.IsDominant] [f.IsOver (X ↘ S) (Y ↘ S)] :
    f.IsBirational ↔ Function.Bijective (functionFieldMap f) := by
  refine ⟨fun _ ↦ bijective_functionFieldMap_of_isBirational f, fun hbij ↦ ?_⟩
  let e := RingEquiv.ofBijective (functionFieldMap f) hbij
  let ψ : X.functionField →+* Y.functionField := e.symm.toRingHom
  let φ : Spec Y.functionField ⟶ X :=
    Spec.map (CommRingCat.ofHom ψ) ≫ X.fromSpecStalk (genericPoint X)
  have hfOver : f.fromFunctionField ≫ (Y ↘ S) = X.fromSpecStalk (genericPoint X) ≫ (X ↘ S) := by
    obtain ⟨f₀, _, rfl⟩ := f.exists_partialMap_over (X ↘ S) (Y ↘ S)
    rw [fromFunctionField_toRationalMap, PartialMap.fromFunctionField,
      PartialMap.fromSpecStalkOfMem, Category.assoc, f₀.over (X ↘ S) (Y ↘ S),
      Scheme.Opens.fromSpecStalkOfMem_ι_assoc]
  have hcomp₁ : Spec.map (CommRingCat.ofHom ψ) ≫
      Spec.map (CommRingCat.ofHom (functionFieldMap f)) = 𝟙 (Spec Y.functionField) := by
    rw [← Spec.map_comp]
    have h1 : CommRingCat.ofHom (functionFieldMap f) ≫ CommRingCat.ofHom ψ = 𝟙 Y.functionField := by
      ext a; exact e.symm_apply_apply a
    rw [h1]; exact Scheme.Spec.map_id _
  have hcomp₂ : Spec.map (CommRingCat.ofHom (functionFieldMap f)) ≫
      Spec.map (CommRingCat.ofHom ψ) = 𝟙 (Spec X.functionField) := by
    rw [← Spec.map_comp]
    have h1 : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom (functionFieldMap f) = 𝟙 X.functionField := by
      ext b; exact e.apply_symm_apply b
    rw [h1]; exact Scheme.Spec.map_id _
  have hφ : φ ≫ (X ↘ S) = Y.fromSpecStalk (genericPoint Y) ≫ (Y ↘ S) := by
    dsimp only [φ]
    rw [Category.assoc, ← hfOver, ← SpecMap_functionFieldMap_fromSpecStalk_assoc,
      ← Category.assoc, ← Category.assoc]
    erw [hcomp₁, Category.id_comp]
  let g : Y ⤏ X := RationalMap.ofFunctionField (Y ↘ S) (X ↘ S) φ hφ
  have hgff : g.fromFunctionField = φ := RationalMap.fromFunctionField_ofFunctionField _ _ φ hφ
  have hgdom : g.IsDominant :=
    (isDominant_iff_fromFunctionField_closedPoint g).mpr
      (hgff.symm ▸ specMap_fromSpecStalk_closedPoint ψ)
  have hgmap : functionFieldMap g = ψ := ((eq_functionFieldMap_iff g ψ).mpr hgff.symm).symm
  refine (isBirational_iff_exists_twoSided_inv f).mpr ⟨inferInstance, g, hgdom, ?_, ?_⟩
  · refine eq_of_fromFunctionField_eq _ _ ?_
    rw [fromFunctionField_comp, hgff]
    dsimp only [φ]
    erw [← Category.assoc, hcomp₂, Category.id_comp]
    rw [RationalMap.id, fromFunctionField_toRationalMap,
      PartialMap.fromFunctionField, PartialMap.id, PartialMap.fromSpecStalkOfMem_toPartialMap,
      Category.comp_id]
  · refine eq_of_fromFunctionField_eq _ _ ?_
    rw [fromFunctionField_comp, ← SpecMap_functionFieldMap_fromSpecStalk, hgmap]
    erw [← Category.assoc, hcomp₁, Category.id_comp]
    rw [RationalMap.id, fromFunctionField_toRationalMap,
      PartialMap.fromFunctionField, PartialMap.id, PartialMap.fromSpecStalkOfMem_toPartialMap,
      Category.comp_id]

/-- The **degree** `[K(X) : f^* K(Y)]` of a dominant rational map `f : X ⤏ Y` between integral
schemes. (Returns `0` if the function-field extension is infinite-dimensional; guard with
`FiniteDimensional (functionFieldMap f).fieldRange X.functionField`.) -/
noncomputable def degree [IsIntegral X] [IsIntegral Y] (f : X ⤏ Y) [f.IsDominant] : ℕ :=
  Module.finrank (functionFieldMap f).fieldRange X.functionField

/-- Definitional unfolding of `RationalMap.degree`. -/
theorem degree_def [IsIntegral X] [IsIntegral Y] (f : X ⤏ Y) [f.IsDominant] :
    degree f = Module.finrank (functionFieldMap f).fieldRange X.functionField := by rfl

/-- The identity rational map has degree `1`. -/
@[simp, grind =]
theorem degree_id [IsIntegral X] : degree (RationalMap.id X) = 1 := by
  rw [degree_def, functionFieldMap_id]
  let eL : (RingHom.id X.functionField).fieldRange ≃ₗ[(RingHom.id X.functionField).fieldRange]
      X.functionField :=
    { toFun := Subtype.val, invFun := fun x ↦ ⟨x, x, rfl⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact eL.finrank_eq.symm.trans (Module.finrank_self _)

/-- The degree of `f.toRationalMap` equals `Module.finrank f.functionFieldMap.hom.fieldRange _`. -/
theorem degree_toRationalMap [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] :
    degree f.toRationalMap = Module.finrank f.functionFieldMap.hom.fieldRange X.functionField := by
  rw [degree_def, functionFieldMap_toRationalMap]

/-- Under finite-dimensionality of the function-field extension, `degree f` is strictly positive. -/
theorem degree_pos_of_finiteDimensional [IsIntegral X] [IsIntegral Y] (f : X ⤏ Y) [f.IsDominant]
    [FiniteDimensional (functionFieldMap f).fieldRange X.functionField] : 0 < degree f :=
  Module.finrank_pos

/-- **Multiplicativity of degree under composition** of dominant rational maps with finite
function-field extensions. -/
theorem degree_comp [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (f : X ⤏ Y) [f.IsDominant] (g : Y ⤏ Z) [g.IsDominant]
    [FiniteDimensional (functionFieldMap f).fieldRange X.functionField]
    [FiniteDimensional (functionFieldMap g).fieldRange Y.functionField] :
    degree (f.comp g) = degree f * degree g := by
  rw [degree_def, degree_def, degree_def, functionFieldMap_comp]
  let F := ((functionFieldMap f).comp (functionFieldMap g)).fieldRange
  let E := (functionFieldMap f).fieldRange
  have hFE : F ≤ E := by rintro _ ⟨z, rfl⟩; exact ⟨functionFieldMap g z, rfl⟩
  let _ : Algebra F E := (Subfield.inclusion hFE).toAlgebra
  have : IsScalarTower F E X.functionField := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let φF : (functionFieldMap g).fieldRange →+* F :=
    { toFun := fun y ↦ ⟨functionFieldMap f y.1, y.2.elim fun z hz ↦ ⟨z, by simp [hz]⟩⟩
      map_one' := Subtype.ext (map_one (functionFieldMap f))
      map_mul' := fun a b ↦ Subtype.ext (map_mul (functionFieldMap f) a.1 b.1)
      map_zero' := Subtype.ext (map_zero (functionFieldMap f))
      map_add' := fun a b ↦ Subtype.ext (map_add (functionFieldMap f) a.1 b.1) }
  have hφF_bij : Function.Bijective φF :=
    ⟨fun a b h ↦ Subtype.ext ((functionFieldMap f).injective (congrArg Subtype.val h)),
      fun ⟨_, z, hz⟩ ↦ ⟨⟨functionFieldMap g z, z, rfl⟩, Subtype.ext hz⟩⟩
  let eF : (functionFieldMap g).fieldRange ≃+* F := RingEquiv.ofBijective φF hφF_bij
  let eE : Y.functionField ≃+* E :=
    RingEquiv.ofBijective (functionFieldMap f).rangeRestrict
      ⟨fun a b h ↦ (functionFieldMap f).injective (congrArg Subtype.val h),
        fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩
  have hsmul : ∀ (c : F) (y : Y.functionField), c • eE y = eE (eF.symm c • y) := by
    intro c y
    apply Subtype.ext
    have hcy : (eF (eF.symm c)).1 = c.1 := congrArg Subtype.val (eF.apply_symm_apply c)
    change c.1 * functionFieldMap f y =
      functionFieldMap f ((eF.symm c).1 * y)
    rw [map_mul, ← hcy]
    rfl
  let b := Module.finBasis (functionFieldMap g).fieldRange Y.functionField
  let v : Fin (Module.finrank (functionFieldMap g).fieldRange Y.functionField) → E :=
    fun i ↦ eE (b i)
  have hli : LinearIndependent F v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have hsum : (∑ j, c j • v j) = eE (∑ j, eF.symm (c j) • b j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ hsmul (c j) (b j)
    have hz : (∑ j, eF.symm (c j) • b j) = 0 :=
      eE.injective (hsum.symm.trans (hc.trans (map_zero eE).symm))
    have hci : eF.symm (c i) = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hz i
    exact eF.symm.injective (hci.trans (map_zero eF.symm).symm)
  have hsp : ⊤ ≤ Submodule.span F (Set.range v) := by
    intro x _
    let y := eE.symm x
    have hx : x = ∑ i, eF (b.repr y i) • v i := by
      calc x = eE y := (eE.apply_symm_apply x).symm
        _ = eE (∑ i, b.repr y i • b i) := by rw [b.sum_repr y]
        _ = ∑ i, eE (b.repr y i • b i) := map_sum eE _ _
        _ = ∑ i, eE (eF.symm (eF (b.repr y i)) • b i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [eF.symm_apply_apply]
        _ = ∑ i, eF (b.repr y i) • v i :=
            Finset.sum_congr rfl fun i _ ↦ (hsmul _ (b i)).symm
    rw [hx]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b' := Module.Basis.mk hli hsp
  have hfin : Module.finrank F E =
      Module.finrank (functionFieldMap g).fieldRange Y.functionField := by
    rw [Module.finrank_eq_card_basis b', Fintype.card_fin]
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (hfin ▸ Module.finrank_pos)
  rw [← Module.finrank_mul_finrank F E X.functionField, hfin, mul_comm]

/-- For a finite function-field extension, `degree f = 1` iff `f^*` is bijective. -/
theorem degree_eq_one_iff_bijective_functionFieldMap [IsIntegral X] [IsIntegral Y]
    (f : X ⤏ Y) [f.IsDominant]
    [FiniteDimensional (functionFieldMap f).fieldRange X.functionField] :
    degree f = 1 ↔ Function.Bijective (functionFieldMap f) := by
  let F := (functionFieldMap f).fieldRange
  rw [degree_def]
  constructor
  · intro h1
    refine ⟨(functionFieldMap f).injective, fun x ↦ ?_⟩
    have htop : Submodule.span F ({(1 : X.functionField)} : Set X.functionField) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton one_ne_zero, h1])
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : x ∈ _)
    obtain ⟨y, hy⟩ := c.2
    exact ⟨y, by rw [hy, ← mul_one (c : X.functionField), ← smul_eq_mul]; exact hc⟩
  · intro hbij
    let e : F ≃ₗ[F] X.functionField :=
      { toFun := Subtype.val, invFun := fun x ↦ ⟨x, (hbij.2 x).choose, (hbij.2 x).choose_spec⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact e.finrank_eq.symm.trans (Module.finrank_self F)

/-- **Birationality equals degree one.** For a dominant `S`-rational map between integral
`S`-schemes with `X` locally of finite type over `S` and finite function-field extension,
`degree f = 1` iff `f` is birational. -/
theorem degree_eq_one_iff_isBirational [Scheme.Over X S] [Scheme.Over Y S]
    [IsIntegral X] [IsIntegral Y] [LocallyOfFiniteType (X ↘ S)]
    (f : X ⤏ Y) [f.IsDominant] [f.IsOver (X ↘ S) (Y ↘ S)]
    [FiniteDimensional (functionFieldMap f).fieldRange X.functionField] :
    degree f = 1 ↔ f.IsBirational :=
  (degree_eq_one_iff_bijective_functionFieldMap f).trans
    (isBirational_iff_bijective_functionFieldMap f (S := S)).symm

end BirationalityAndDegree

end RationalMap

end DominantAndFunctionField

end PaperLib.AlgebraicGeometry.Scheme

/-! ### Non-Degenerate Birational Rational-Map Witness -/

namespace PaperLib.AlgebraicGeometry.RationalMaps

open _root_.AlgebraicGeometry.Scheme
open PaperLib.AlgebraicGeometry.Scheme.RationalMap

/-- **Birational non-global rational map witness**: the Cremona involution `t ↦ 1/t` on `𝔸¹_ℚ` is
dominant and birational of degree `1`, defined on `D(X)`, yet misses the origin so its domain of
definition is strictly smaller than `⊤`. -/
private theorem cremonaInvolution_rat_witness :
    let f := PartialIso.cremonaInvolution.toRationalMap
    f.IsDominant ∧
      f.IsBirational ∧
      degree f = 1 ∧
      PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X]) ≤ f.domain ∧
      f.domain < ⊤ ∧
      SchemeWeilDivisor.originPointSpecPoly ℚ ∉ f.domain := by
  let f := PartialIso.cremonaInvolution.toRationalMap
  have hbir : f.IsBirational := inferInstance
  have hdom : f.IsDominant := inferInstance
  have hbij : Function.Bijective (functionFieldMap f) :=
    bijective_functionFieldMap_of_isBirational f
  have hdeg : degree f = 1 := by
    rw [degree_def]
    let e : (functionFieldMap f).fieldRange ≃ₗ[(functionFieldMap f).fieldRange]
        (Spec (.of ℚ[X])).functionField :=
      { toFun := Subtype.val, invFun := fun x ↦ ⟨x, (hbij.2 x).choose, (hbij.2 x).choose_spec⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact e.finrank_eq.symm.trans (Module.finrank_self _)
  have hle : PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X]) ≤ f.domain := by
    rw [← PartialIso.cremonaInvolution_source]
    exact PartialIso.cremonaInvolution.toPartialMap.le_domain_toRationalMap
  have hnotTop : f.domain ≠ ⊤ := fun htop ↦
    PartialIso.cremonaInvolution_toRationalMap_ne_toRationalMap (f.toHom htop)
      (f.toRationalMap_toHom htop).symm
  have horig : SchemeWeilDivisor.originPointSpecPoly ℚ ∉ f.domain := fun hmem ↦ hnotTop <|
    eq_top_iff.mpr fun p _ ↦ by
      by_cases hX : (Polynomial.X : ℚ[X]) ∈ p.asIdeal
      · have hp : p = SchemeWeilDivisor.originPointSpecPoly ℚ := PrimeSpectrum.ext
          ((PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X).eq_of_le
            p.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hX)).symm
        exact hp ▸ hmem
      · exact hle hX
  exact ⟨hdom, hbir, hdeg, hle, lt_top_iff_ne_top.mpr hnotTop, horig⟩

end PaperLib.AlgebraicGeometry.RationalMaps
