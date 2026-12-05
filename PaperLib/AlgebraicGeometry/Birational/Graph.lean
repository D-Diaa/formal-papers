/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Graphs of Rational Maps and Their Behavior Under Restriction

Under standard Lean axioms, this module (in namespace `PaperLib.AlgebraicGeometry.Birational.Graph`)
defines the Zariski-closed graph `graph` of an `S`-rational map `φ : X ⤏ Y` in `X ×_S Y` and the
restriction `restrict` of `φ` along an `S`-morphism `ι : Z ⟶ X` whose preimage of `φ.domain` is
dense in `Z`.

We establish the general inclusion
`(ι ×_S id_Y) '' (graph S (restrict φ ι hZ)) ⊆ graph S φ ∩ π₁⁻¹(Set.range ι)`
for any separated base `S`, reduced `S`-schemes `X` and `Z`, and separated `S`-scheme `Y`,
verify equality when `ι = 𝟙 X`, and construct an explicit counterexample over an arbitrary field
`k` showing that the inclusion can be strict: the projection `(x, y) ↦ [x : y]` from
`Spec k[x, y]` to `ℙ¹_k = Proj k[T₀, T₁]` restricted along the closed immersion
`Spec k[x] ↪ Spec k[x, y]` cutting out `{y = 0}`.

## Main definitions

* `PaperLib.AlgebraicGeometry.Birational.Graph.restrictPartialMap`: the partial map on `Z`
  obtained by restricting `φ.toPartialMap` along `ι : Z ⟶ X`.
* `PaperLib.AlgebraicGeometry.Birational.Graph.restrict`: the restricted `S`-rational map
  `φ|_Z : Z ⤏ Y`.
* `PaperLib.AlgebraicGeometry.Birational.Graph.graphOnDomain`: the graph morphism
  `φ.domain ⟶ pullback (X ↘ S) (Y ↘ S)`.
* `PaperLib.AlgebraicGeometry.Birational.Graph.graph`: the Zariski closure of the image of
  `graphOnDomain` in `X ×_S Y`.
* `PaperLib.AlgebraicGeometry.Birational.Graph.prodMapLeft`: the morphism
  `ι ×_S id_Y : pullback (Z ↘ S) (Y ↘ S) ⟶ pullback (X ↘ S) (Y ↘ S)`.
* `PaperLib.AlgebraicGeometry.Birational.Graph.a2OverSpec`, `projLineOverSpec`, `a1OverSpec`:
  canonical `Spec k`-scheme structures on `𝔸²_k = Spec k[x, y]`, `ℙ¹_k = Proj k[T₀, T₁]`, and
  `𝔸¹_k = Spec k[x]`.
* `PaperLib.AlgebraicGeometry.Birational.Graph.yZeroRingHom`, `yZeroImmersion`:
  the closed immersion `𝔸¹_k ↪ 𝔸²_k` cutting out `{y = 0}`.
* `PaperLib.AlgebraicGeometry.Birational.Graph.a2ToProjLinePartialMap`,
  `a2ToProjLineRationalMap`: the projection rational map `(x, y) ↦ [x : y]` from `𝔸²_k` to `ℙ¹_k`
  (regular on `D(x)`).

## Main results

* `PaperLib.AlgebraicGeometry.Birational.Graph.graph_restrict_subset`: the general inclusion
  `(ι ×_S id_Y)(Γ_{φ|_Z}) ⊆ Γ_φ ∩ π₁⁻¹(im ι)`.
* `PaperLib.AlgebraicGeometry.Birational.Graph.graph_restrict_id`: equality for `ι = 𝟙 X`.
* `PaperLib.AlgebraicGeometry.Birational.Graph.isClosedImmersion_yZeroImmersion`:
  closed-immersion property for `{y = 0} ↪ 𝔸²_k`.
* `PaperLib.AlgebraicGeometry.Birational.Graph.graph_restrict_a2ToProjLine_ssubset`: strict
  inclusion `(ι ×_k id)(Γ_{φ|_Z}) ⊂ Γ_φ ∩ π₁⁻¹(im ι)` for `a2ToProjLineRationalMap k` and
  `yZeroImmersion k` over any field `k`.
* `PaperLib.AlgebraicGeometry.Birational.Graph.exists_graph_restrict_ssubset`: existential
  strict-inclusion corollary over any field `k`.

## References

* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52,
  Springer-Verlag, New York–Heidelberg, Ch. I, §4 and Ch. II, §4, ISBN 0-387-90244-9, MR463157.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tags 01RS, 0A1X, 0A1Y.

## Tags

rational map, graph of a rational map, restriction, separated scheme, projective line
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Limits HomogeneousLocalization

universe u

namespace PaperLib.AlgebraicGeometry.Birational.Graph

/-! ### Restriction and Zariski-closed graphs of rational maps -/

section RestrictDefs

variable {X Y Z : Scheme.{u}} [IsReduced X] [Y.IsSeparated]

/-- The partial map on `Z` obtained by restricting the maximal representative of `φ : X ⤏ Y` to
`ι ⁻¹ᵁ φ.domain`. -/
@[expose]
noncomputable def restrictPartialMap (φ : X ⤏ Y) (ι : Z ⟶ X)
    (hZ : Dense ((ι ⁻¹ᵁ φ.domain : Z.Opens) : Set Z)) : Z.PartialMap Y where
  domain := ι ⁻¹ᵁ φ.domain
  dense_domain := hZ
  hom := (ι ∣_ φ.domain) ≫ φ.toPartialMap.hom

/-- The domain of definition of `restrictPartialMap φ ι hZ` is the preimage `ι ⁻¹ᵁ φ.domain`. -/
@[simp, grind =]
theorem restrictPartialMap_domain (φ : X ⤏ Y) (ι : Z ⟶ X)
    (hZ : Dense ((ι ⁻¹ᵁ φ.domain : Z.Opens) : Set Z)) :
    (restrictPartialMap φ ι hZ).domain = ι ⁻¹ᵁ φ.domain := by
  rfl

/-- The underlying morphism of `restrictPartialMap φ ι hZ` is the composition of `ι ∣_ φ.domain`
with `φ.toPartialMap.hom`. -/
@[simp, grind =]
theorem restrictPartialMap_hom (φ : X ⤏ Y) (ι : Z ⟶ X)
    (hZ : Dense ((ι ⁻¹ᵁ φ.domain : Z.Opens) : Set Z)) :
    (restrictPartialMap φ ι hZ).hom = (ι ∣_ φ.domain) ≫ φ.toPartialMap.hom := by
  rfl

/-- The restriction `φ|_Z : Z ⤏ Y` of a rational map `φ : X ⤏ Y` along `ι : Z ⟶ X` when
`ι ⁻¹ᵁ φ.domain` is dense in `Z`. -/
noncomputable def restrict (φ : X ⤏ Y) (ι : Z ⟶ X)
    (hZ : Dense ((ι ⁻¹ᵁ φ.domain : Z.Opens) : Set Z)) : Z ⤏ Y :=
  (restrictPartialMap φ ι hZ).toRationalMap

/-- Definitional unfolding of `restrict` as the rational map associated to
`restrictPartialMap φ ι hZ`. -/
theorem restrict_def (φ : X ⤏ Y) (ι : Z ⟶ X)
    (hZ : Dense ((ι ⁻¹ᵁ φ.domain : Z.Opens) : Set Z)) :
    restrict φ ι hZ = (restrictPartialMap φ ι hZ).toRationalMap := by
  rfl

/-- Restricting an `S`-rational map `φ : X ⤏ Y` along an `S`-morphism `ι : Z ⟶ X` yields a
partial map over `S`. -/
instance instIsOverRestrictPartialMap {S : Scheme.{u}} [S.IsSeparated]
    [Scheme.Over X S] [Scheme.Over Y S] [Scheme.Over Z S]
    (φ : X ⤏ Y) [RationalMap.IsOver φ (X ↘ S) (Y ↘ S)] (ι : Z ⟶ X) [Hom.IsOver ι S]
    (hZ : Dense ((ι ⁻¹ᵁ φ.domain : Z.Opens) : Set Z)) :
    (restrictPartialMap φ ι hZ).IsOver (Z ↘ S) (Y ↘ S) := by
  let f : φ.domain.toScheme ⟶ Y := φ.toPartialMap.hom
  have hφ : f ≫ (Y ↘ S) = φ.domain.ι ≫ (X ↘ S) := φ.toPartialMap.over (X ↘ S) (Y ↘ S)
  rw [PartialMap.isOver_iff]
  change ((ι ∣_ φ.domain) ≫ f) ≫ (Y ↘ S) = (ι ⁻¹ᵁ φ.domain).ι ≫ (Z ↘ S)
  rw [Category.assoc, hφ]
  simp only [morphismRestrict_ι_assoc, comp_over ι]

/-- Restricting an `S`-rational map `φ : X ⤏ Y` along an `S`-morphism `ι : Z ⟶ X` yields a
rational map over `S`. -/
instance instIsOverRestrict {S : Scheme.{u}} [S.IsSeparated]
    [Scheme.Over X S] [Scheme.Over Y S] [Scheme.Over Z S]
    (φ : X ⤏ Y) [RationalMap.IsOver φ (X ↘ S) (Y ↘ S)] (ι : Z ⟶ X) [Hom.IsOver ι S]
    (hZ : Dense ((ι ⁻¹ᵁ φ.domain : Z.Opens) : Set Z)) :
    (restrict φ ι hZ).IsOver (Z ↘ S) (Y ↘ S) := by
  rw [restrict_def]
  infer_instance

end RestrictDefs

section GraphDefs

variable (S : Scheme.{u}) {X Y Z : Scheme.{u}} [Scheme.Over X S] [Scheme.Over Y S]

/-- The graph morphism `(ι_U, φ_U) : U ⟶ X ×_S Y` of an `S`-rational map `φ : X ⤏ Y` on its
maximal domain of definition `U = φ.domain`. -/
noncomputable def graphOnDomain [S.IsSeparated] [IsReduced X] [Y.IsSeparated]
    (φ : X ⤏ Y) [RationalMap.IsOver φ (X ↘ S) (Y ↘ S)] :
    (φ.domain : Scheme.{u}) ⟶ pullback (X ↘ S) (Y ↘ S) :=
  pullback.lift φ.domain.ι φ.toPartialMap.hom (φ.toPartialMap.over (X ↘ S) (Y ↘ S)).symm

/-- Definitional unfolding of `graphOnDomain` as a pullback lift into `X ×_S Y`. -/
theorem graphOnDomain_def [S.IsSeparated] [IsReduced X] [Y.IsSeparated]
    (φ : X ⤏ Y) [RationalMap.IsOver φ (X ↘ S) (Y ↘ S)] :
    graphOnDomain S φ =
      pullback.lift φ.domain.ι φ.toPartialMap.hom
        (φ.toPartialMap.over (X ↘ S) (Y ↘ S)).symm := by
  rfl

/-- Composing `graphOnDomain S φ` with the first projection `X ×_S Y ⟶ X` recovers the open
immersion `φ.domain.ι`. -/
@[reassoc (attr := simp, grind =)]
theorem graphOnDomain_fst [S.IsSeparated] [IsReduced X] [Y.IsSeparated]
    (φ : X ⤏ Y) [RationalMap.IsOver φ (X ↘ S) (Y ↘ S)] :
    graphOnDomain S φ ≫ pullback.fst (X ↘ S) (Y ↘ S) = φ.domain.ι :=
  pullback.lift_fst _ _ _

/-- Composing `graphOnDomain S φ` with the second projection `X ×_S Y ⟶ Y` recovers the maximal
representative `φ.toPartialMap.hom`. -/
@[reassoc (attr := simp, grind =)]
theorem graphOnDomain_snd [S.IsSeparated] [IsReduced X] [Y.IsSeparated]
    (φ : X ⤏ Y) [RationalMap.IsOver φ (X ↘ S) (Y ↘ S)] :
    graphOnDomain S φ ≫ pullback.snd (X ↘ S) (Y ↘ S) = φ.toPartialMap.hom :=
  pullback.lift_snd _ _ _

/-- The Zariski-closed graph `Γ_φ ⊆ X ×_S Y` of an `S`-rational map `φ : X ⤏ Y`, defined as the
closure of the image of `graphOnDomain S φ`. -/
noncomputable def graph [S.IsSeparated] [IsReduced X] [Y.IsSeparated]
    (φ : X ⤏ Y) [RationalMap.IsOver φ (X ↘ S) (Y ↘ S)] :
    Set ↑(pullback (X ↘ S) (Y ↘ S)) :=
  closure (Set.range (graphOnDomain S φ))

/-- Definitional unfolding of `graph` as the closure of the range of `graphOnDomain S φ`. -/
theorem graph_def [S.IsSeparated] [IsReduced X] [Y.IsSeparated]
    (φ : X ⤏ Y) [RationalMap.IsOver φ (X ↘ S) (Y ↘ S)] :
    graph S φ = closure (Set.range (graphOnDomain S φ)) := by
  rfl

/-- Congruence for `graph` across equality of `S`-rational maps. -/
theorem graph_congr [S.IsSeparated] [IsReduced X] [Y.IsSeparated]
    {φ₁ φ₂ : X ⤏ Y} [RationalMap.IsOver φ₁ (X ↘ S) (Y ↘ S)]
    [RationalMap.IsOver φ₂ (X ↘ S) (Y ↘ S)] (h : φ₁ = φ₂) :
    graph S φ₁ = graph S φ₂ := by
  subst h
  rfl

/-- The graph `graph S φ` of any `S`-rational map `φ : X ⤏ Y` is closed in `X ×_S Y`. -/
theorem isClosed_graph [S.IsSeparated] [IsReduced X] [Y.IsSeparated]
    (φ : X ⤏ Y) [RationalMap.IsOver φ (X ↘ S) (Y ↘ S)] : IsClosed (graph S φ) :=
  isClosed_closure

/-- Every point of the image of `graphOnDomain S φ` lies in the closed graph `graph S φ`. -/
theorem range_graphOnDomain_subset_graph [S.IsSeparated] [IsReduced X] [Y.IsSeparated]
    (φ : X ⤏ Y) [RationalMap.IsOver φ (X ↘ S) (Y ↘ S)] :
    Set.range (graphOnDomain S φ) ⊆ graph S φ :=
  subset_closure

variable (Y) in
/-- The induced morphism `ι ×_S id_Y : Z ×_S Y ⟶ X ×_S Y` on fiber products over `S`. -/
noncomputable def prodMapLeft [Scheme.Over Z S] (ι : Z ⟶ X) [Hom.IsOver ι S] :
    pullback (Z ↘ S) (Y ↘ S) ⟶ pullback (X ↘ S) (Y ↘ S) :=
  pullback.map (Z ↘ S) (Y ↘ S) (X ↘ S) (Y ↘ S) ι (𝟙 Y) (𝟙 S)
    (by simp only [Category.comp_id, comp_over]) (by simp only [Category.comp_id, comp_over])

variable (Y) in
/-- Definitional unfolding of `prodMapLeft` as a pullback morphism `ι ×_S id_Y`. -/
theorem prodMapLeft_def [Scheme.Over Z S] (ι : Z ⟶ X) [Hom.IsOver ι S] :
    prodMapLeft S Y ι =
      pullback.map (Z ↘ S) (Y ↘ S) (X ↘ S) (Y ↘ S) ι (𝟙 Y) (𝟙 S)
        (by simp only [Category.comp_id, comp_over])
        (by simp only [Category.comp_id, comp_over]) := by
  rfl

/-- Composing `prodMapLeft S Y ι` with the first projection `X ×_S Y ⟶ X` equals the first
projection `Z ×_S Y ⟶ Z` followed by `ι`. -/
@[reassoc (attr := simp, grind =)]
theorem prodMapLeft_fst [Scheme.Over Z S] (ι : Z ⟶ X) [Hom.IsOver ι S] :
    prodMapLeft S Y ι ≫ pullback.fst (X ↘ S) (Y ↘ S) =
      pullback.fst (Z ↘ S) (Y ↘ S) ≫ ι := by
  simp only [prodMapLeft, limit.lift_π, PullbackCone.mk_π_app]

/-- Composing `prodMapLeft S Y ι` with the second projection `X ×_S Y ⟶ Y` equals the second
projection `Z ×_S Y ⟶ Y`. -/
@[reassoc (attr := simp, grind =)]
theorem prodMapLeft_snd [Scheme.Over Z S] (ι : Z ⟶ X) [Hom.IsOver ι S] :
    prodMapLeft S Y ι ≫ pullback.snd (X ↘ S) (Y ↘ S) =
      pullback.snd (Z ↘ S) (Y ↘ S) := by
  simp only [prodMapLeft, limit.lift_π, PullbackCone.mk_π_app, Category.comp_id]

/-- The fiber-product map `prodMapLeft S Y (𝟙 X)` is the identity on `X ×_S Y`. -/
@[simp, grind =]
theorem prodMapLeft_id :
    prodMapLeft S Y (𝟙 X) = 𝟙 (pullback (X ↘ S) (Y ↘ S)) := by
  apply pullback.hom_ext <;> simp

/-- Under `ι ×_S id_Y : Z ×_S Y ⟶ X ×_S Y`, the image of the graph of the restricted rational map
`restrict φ ι hZ` is contained in `graph S φ ∩ π₁⁻¹(Set.range ι)`. -/
theorem graph_restrict_subset [S.IsSeparated] [Scheme.Over Z S] [IsReduced X]
    [IsReduced Z] [Y.IsSeparated] (φ : X ⤏ Y) [RationalMap.IsOver φ (X ↘ S) (Y ↘ S)]
    (ι : Z ⟶ X) [Hom.IsOver ι S] (hZ : Dense ((ι ⁻¹ᵁ φ.domain : Z.Opens) : Set Z)) :
    prodMapLeft S Y ι '' graph S (restrict φ ι hZ) ⊆
      graph S φ ∩ (pullback.fst (X ↘ S) (Y ↘ S) ⁻¹' Set.range ι) := by
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨?_, ?_⟩
  · -- Step 1: reduce to the graph morphism on the maximal domain `η.domain` of `η := restrict φ ι`
    set fZ := restrictPartialMap φ ι hZ
    set η := restrict φ ι hZ
    have hη : η = fZ.toRationalMap := restrict_def φ ι hZ
    have hclosed : IsClosed (prodMapLeft S Y ι ⁻¹' graph S φ) :=
      isClosed_closure.preimage (prodMapLeft S Y ι).continuous
    refine closure_minimal ?_ hclosed hw
    rintro _ ⟨x, rfl⟩
    -- Step 2: on `ι ⁻¹ᵁ φ.domain ≤ η.domain`, the restricted graph maps into `graphOnDomain S φ`
    have hle : ι ⁻¹ᵁ φ.domain ≤ η.domain := by
      simpa only [fZ, hη, restrictPartialMap_domain] using fZ.le_domain_toRationalMap
    let g : (ι ⁻¹ᵁ φ.domain).toScheme ⟶ η.domain.toScheme := Z.homOfLE hle
    have hfac : g ≫ graphOnDomain S η ≫ prodMapLeft S Y ι =
        (ι ∣_ φ.domain) ≫ graphOnDomain S φ := by
      apply pullback.hom_ext
      · simp only [Category.assoc, prodMapLeft_fst, graphOnDomain_fst_assoc, graphOnDomain_fst]
        rw [← Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι]
      · simp only [Category.assoc, prodMapLeft_snd, graphOnDomain_snd]
        have hhom := fZ.toPartialMap_toRationalMap_restrict
        dsimp only [PartialMap.restrict, fZ, restrictPartialMap] at hhom
        exact hhom
    -- Step 3: conclude by density of `ι ⁻¹ᵁ φ.domain` inside `η.domain`
    have hclosed_dom :
        IsClosed ((graphOnDomain S η ≫ prodMapLeft S Y ι) ⁻¹' graph S φ) :=
      isClosed_closure.preimage (graphOnDomain S η ≫ prodMapLeft S Y ι).continuous
    have hdense_g : Dense (Set.range g) := by
      have hd : Dense (η.domain.ι ⁻¹' ((ι ⁻¹ᵁ φ.domain : Z.Opens) : Set Z)) :=
        hZ.preimage η.domain.ι.isOpenEmbedding.isOpenMap
      refine hd.mono fun y hy ↦ ?_
      refine ⟨⟨y.val, hy⟩, η.domain.ι.isOpenEmbedding.injective ?_⟩
      have hgι : g ≫ η.domain.ι = (ι ⁻¹ᵁ φ.domain).ι := Scheme.homOfLE_ι _ _
      change (g ≫ η.domain.ι) ⟨y.val, hy⟩ = η.domain.ι y
      rw [hgι]
      rfl
    have hsub_dom :
        Set.range g ⊆ (graphOnDomain S η ≫ prodMapLeft S Y ι) ⁻¹' graph S φ := by
      rintro _ ⟨u, rfl⟩
      change (g ≫ graphOnDomain S η ≫ prodMapLeft S Y ι) u ∈ graph S φ
      rw [hfac]
      exact subset_closure ⟨(ι ∣_ φ.domain) u, rfl⟩
    exact closure_minimal hsub_dom hclosed_dom (hdense_g x)
  · change (prodMapLeft S Y ι ≫ pullback.fst (X ↘ S) (Y ↘ S)) w ∈ Set.range ι
    rw [prodMapLeft_fst]
    exact ⟨pullback.fst (Z ↘ S) (Y ↘ S) w, rfl⟩

/-- Positive equality witness: restricting along the identity morphism `ι = 𝟙 X` yields exact
equality of graphs. -/
theorem graph_restrict_id [S.IsSeparated] [IsReduced X] [Y.IsSeparated]
    (φ : X ⤏ Y) [RationalMap.IsOver φ (X ↘ S) (Y ↘ S)]
    (hX : Dense ((𝟙 X ⁻¹ᵁ φ.domain : X.Opens) : Set X)) :
    prodMapLeft S Y (𝟙 X) '' graph S (restrict φ (𝟙 X) hX) =
      graph S φ ∩ (pullback.fst (X ↘ S) (Y ↘ S) ⁻¹' Set.range (𝟙 X)) := by
  have hpm : restrictPartialMap φ (𝟙 X) hX = φ.toPartialMap := by
    have hdom : (𝟙 X ⁻¹ᵁ φ.domain : X.Opens) = φ.domain := rfl
    refine PartialMap.ext _ _ hdom ?_
    have h1 : (𝟙 X ∣_ φ.domain) = (X.isoOfEq hdom).hom := by
      rw [← cancel_mono φ.domain.ι, morphismRestrict_ι, Category.comp_id, Scheme.isoOfEq_hom_ι]
    let fφ : φ.domain.toScheme ⟶ Y := φ.toPartialMap.hom
    exact congrArg (· ≫ fφ) h1
  have hres : restrict φ (𝟙 X) hX = φ := by
    rw [restrict_def, hpm, φ.toRationalMap_toPartialMap]
  have hgraph : graph S (restrict φ (𝟙 X) hX) = graph S φ := graph_congr S hres
  have hrange : Set.range (𝟙 X : X ⟶ X) = Set.univ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩
  rw [hgraph, prodMapLeft_id, hrange, Set.preimage_univ, Set.inter_univ]
  change (𝟙 (pullback (X ↘ S) (Y ↘ S))) '' graph S φ = graph S φ
  exact Set.image_id _

end GraphDefs

/-! ### Strict-inclusion counterexample over an arbitrary field -/

section StrictInclusionCounterexample

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev A2Ring (k : Type u) [Field k] := MvPolynomial (Fin 2) k

private abbrev A2Grading (k : Type u) [Field k] := MvPolynomial.homogeneousSubmodule (Fin 2) k

private noncomputable abbrev X0 (k : Type u) [Field k] : A2Ring k := MvPolynomial.X 0

private noncomputable abbrev X1 (k : Type u) [Field k] : A2Ring k := MvPolynomial.X 1

private abbrev AwayX0 (k : Type u) [Field k] := HomogeneousLocalization.Away (A2Grading k) (X0 k)

private lemma X0_mem_grading (k : Type u) [Field k] : X0 k ∈ A2Grading k 1 :=
  MvPolynomial.isHomogeneous_X k 0

private lemma X1_mem_grading (k : Type u) [Field k] : X1 k ∈ A2Grading k 1 :=
  MvPolynomial.isHomogeneous_X k 1

private noncomputable def descAway (k : Type u) [Field k] {R : Type u} [CommRing R]
    (φ : A2Ring k →+* R) (hu : IsUnit (φ (X0 k))) : AwayX0 k →+* R :=
  (IsLocalization.Away.lift (X0 k) hu).comp (algebraMap (AwayX0 k) (Localization.Away (X0 k)))

private lemma comp_descAway (k : Type u) [Field k] {R T : Type u} [CommRing R] [CommRing T]
    (φ : A2Ring k →+* R) (hu : IsUnit (φ (X0 k))) (ρ : R →+* T) :
    ρ.comp (descAway k φ hu) = descAway k (ρ.comp φ) (hu.map ρ) := by
  ext b
  rw [descAway, descAway, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
  have hcomp : ρ.comp (IsLocalization.Away.lift (X0 k) hu) =
      IsLocalization.Away.lift (S := Localization.Away (X0 k)) (g := ρ.comp φ) (X0 k)
        (hu.map ρ) := by
    refine IsLocalization.ringHom_ext (.powers (X0 k)) (RingHom.ext fun r ↦ ?_)
    simp only [RingHom.coe_comp, Function.comp_apply, IsLocalization.Away.lift_eq,
      IsLocalization.Away.lift_comp]
  exact DFunLike.congr_fun hcomp _

private lemma descAway_mk (k : Type u) [Field k] {R : Type u} [CommRing R]
    (φ : A2Ring k →+* R) (hu : IsUnit (φ (X0 k))) (n : ℕ) (x : A2Ring k)
    (hx : x ∈ A2Grading k (n • 1)) :
    descAway k φ hu (Away.mk (A2Grading k) (X0_mem_grading k) n x hx) =
      φ x * ↑(hu.unit⁻¹ ^ n) := by
  rw [descAway, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec, map_pow]
  calc
    φ x = φ x * ↑(hu.unit ^ n * hu.unit⁻¹ ^ n) := by
      simp only [inv_pow, mul_inv_cancel, Units.val_one, mul_one]
    _ = φ (X0 k) ^ n * (φ x * ↑(hu.unit⁻¹ ^ n)) := by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
      ring

private noncomputable def elemB (k : Type u) [Field k] : AwayX0 k :=
  Away.isLocalizationElem (X0_mem_grading k) (X1_mem_grading k)

private lemma descAway_elemB_eq_zero (k : Type u) [Field k] {R : Type u} [CommRing R]
    (φ : A2Ring k →+* R) (hu : IsUnit (φ (X0 k))) (h1 : φ (X1 k) = 0) :
    descAway k φ hu (elemB k) = 0 := by
  rw [elemB, Away.isLocalizationElem, descAway_mk]
  simp only [pow_one, h1, zero_mul]

private lemma descAway_elemB_eq_one (k : Type u) [Field k] {R : Type u} [CommRing R]
    (φ : A2Ring k →+* R) (h0 : φ (X0 k) = 1) (h1 : φ (X1 k) = 1) :
    descAway k φ (h0 ▸ isUnit_one) (elemB k) = 1 := by
  have hu : IsUnit (φ (X0 k)) := h0 ▸ isUnit_one
  rw [elemB, Away.isLocalizationElem, descAway_mk]
  have hu_inv : (↑(hu.unit⁻¹) : R) = 1 :=
    congrArg Units.val (inv_eq_one.mpr (Units.ext h0))
  simp only [pow_one, h1, hu_inv, mul_one]

private lemma descAway_eq_of_homog_scale (k : Type u) [Field k] {R : Type u} [CommRing R]
    (φ₁ φ₂ : A2Ring k →+* R) (hu₁ : IsUnit (φ₁ (X0 k))) (hu₂ : IsUnit (φ₂ (X0 k)))
    (t : Rˣ) (hc : ∀ c : k, φ₂ (MvPolynomial.C c) = φ₁ (MvPolynomial.C c))
    (hvar : ∀ i : Fin 2, φ₂ (MvPolynomial.X i) = ↑t * φ₁ (MvPolynomial.X i)) :
    descAway k φ₂ hu₂ = descAway k φ₁ hu₁ := by
  ext b
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective (A2Grading k) (X0_mem_grading k) b
  rw [descAway_mk, descAway_mk]
  have hxn : x.IsHomogeneous (n • 1) := hx
  have hscale : φ₂ x = ↑(t ^ n) * φ₁ x := by
    conv_lhs => rw [x.as_sum]
    conv_rhs => rw [x.as_sum]
    simp only [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd' : d 0 + d 1 = n := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
        hxn (MvPolynomial.mem_support_iff.mp hd)
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp only [pow_zero, implies_true]),
      Fin.prod_univ_two]
    simp only [map_mul, map_pow, hc, hvar, ← hd', pow_add, mul_pow, Units.val_mul,
      Units.val_pow_eq_pow_val]
    ring
  have hunit : ↑(hu₂.unit⁻¹ ^ n) = (↑(t⁻¹ ^ n) : R) * ↑(hu₁.unit⁻¹ ^ n) := by
    have heq : hu₂.unit = t * hu₁.unit := Units.ext (hvar 0)
    rw [heq, mul_inv_rev, mul_pow, Units.val_mul, mul_comm]
  rw [hscale, hunit]
  calc
    (↑(t ^ n) * φ₁ x) * (↑(t⁻¹ ^ n) * ↑(hu₁.unit⁻¹ ^ n)) =
        ↑(t ^ n * t⁻¹ ^ n) * (φ₁ x * ↑(hu₁.unit⁻¹ ^ n)) := by
      rw [Units.val_mul]
      ring
    _ = φ₁ x * ↑(hu₁.unit⁻¹ ^ n) := by
      simp only [inv_pow, mul_inv_cancel, Units.val_one, Units.inv_pow_eq_pow_inv, one_mul]

private noncomputable def toProjAway (k : Type u) [Field k] {R : Type u} [CommRing R]
    (φ : A2Ring k →+* R) (hu : IsUnit (φ (X0 k))) :
    Spec (.of R) ⟶ Proj (A2Grading k) :=
  Spec.map (CommRingCat.ofHom (descAway k φ hu)) ≫
    Proj.awayι (A2Grading k) (X0 k) (X0_mem_grading k) Nat.one_pos

private lemma toProjAway_comp_toSpecZero (k : Type u) [Field k] {R : Type u} [CommRing R]
    [Algebra k R] (φ : A2Ring k →+* R) (hu : IsUnit (φ (X0 k)))
    (hφ : ∀ c : k, φ (MvPolynomial.C c) = algebraMap k R c) :
    toProjAway k φ hu ≫
        (Proj.toSpecZero (A2Grading k) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (A2Grading k 0)))) =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
  rw [toProjAway, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext c
  have hval : algebraMap (AwayX0 k) (Localization.Away (X0 k))
      (fromZeroRingHom (A2Grading k) (.powers (X0 k)) (algebraMap k (A2Grading k 0) c)) =
      algebraMap (A2Ring k) (Localization.Away (X0 k)) (MvPolynomial.C c) := by
    rw [← Localization.mk_one_eq_algebraMap]
    rfl
  change (IsLocalization.Away.lift (X0 k) hu)
      (algebraMap (AwayX0 k) (Localization.Away (X0 k))
        (fromZeroRingHom (A2Grading k) (.powers (X0 k)) (algebraMap k (A2Grading k 0) c))) =
    algebraMap k R c
  rw [hval, IsLocalization.Away.lift_eq]
  exact hφ c

private lemma toProjAway_preimage_basicOpen_X1 (k : Type u) [Field k] {R : Type u} [CommRing R]
    (φ : A2Ring k →+* R) (hu : IsUnit (φ (X0 k))) :
    toProjAway k φ hu ⁻¹ᵁ Proj.basicOpen (A2Grading k) (X1 k) =
      PrimeSpectrum.basicOpen (descAway k φ hu (elemB k)) := by
  rw [toProjAway, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen (𝒜 := A2Grading k) (X0_mem_grading k) Nat.one_pos
      (X1_mem_grading k) Nat.one_pos]
  exact PrimeSpectrum.comap_basicOpen _ _

private lemma basicOpenIsoSpecAway_inv_ι {R : Type u} [CommRing R] (f : R) :
    (AlgebraicGeometry.basicOpenIsoSpecAway (R := CommRingCat.of R) f).inv ≫
        Scheme.Opens.ι (X := Spec (.of R)) (PrimeSpectrum.basicOpen f) =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) :=
  (Iso.inv_comp_eq _).mpr
    (AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of R) f).symm

private lemma dense_specBasicOpen {R : Type u} [CommRing R] [IsDomain R] (f : R) (hf : f ≠ 0) :
    Dense ((@id ((Spec (.of R)).Opens) (PrimeSpectrum.basicOpen f) :
      (Spec (.of R)).Opens) : Set (Spec (.of R))) :=
  PrimeSpectrum.dense_basicOpen_of_mem_nonZeroDivisors (R := R) (mem_nonZeroDivisors_of_ne_zero hf)

/-- Canonical `Spec k`-scheme structure on `𝔸²_k = Spec k[x, y]`. -/
@[expose, instance_reducible]
noncomputable def a2OverSpec (k : Type u) [Field k] :
    (Spec (.of (MvPolynomial (Fin 2) k))).Over (Spec (.of k)) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k)))⟩

/-- The structure morphism of `a2OverSpec k` is induced by
`algebraMap k (MvPolynomial (Fin 2) k)`. -/
@[simp, grind =]
theorem a2OverSpec_hom (k : Type u) [Field k] :
    (a2OverSpec k).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k))) :=
  rfl

/-- Canonical `Spec k`-scheme structure on `ℙ¹_k = Proj k[T₀, T₁]`. -/
@[expose, instance_reducible]
noncomputable def projLineOverSpec (k : Type u) [Field k] :
    (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)).Over (Spec (.of k)) :=
  ⟨Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) k) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin 2) k 0)))⟩

/-- The structure morphism of `projLineOverSpec k` factors through `Proj.toSpecZero` followed by
the `Spec k`-structure on degree-`0` homogeneous polynomials. -/
@[simp, grind =]
theorem projLineOverSpec_hom (k : Type u) [Field k] :
    (projLineOverSpec k).hom =
      Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) k) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin 2) k 0))) :=
  rfl

/-- Canonical `Spec k`-scheme structure on `𝔸¹_k = Spec k[x]`. -/
@[expose, instance_reducible]
noncomputable def a1OverSpec (k : Type u) [Field k] :
    (Spec (.of (Polynomial k))).Over (Spec (.of k)) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))⟩

/-- The structure morphism of `a1OverSpec k` is induced by `algebraMap k (Polynomial k)`. -/
@[simp, grind =]
theorem a1OverSpec_hom (k : Type u) [Field k] :
    (a1OverSpec k).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) :=
  rfl

/-- The quotient ring homomorphism `k[x, y] → k[x]` sending `(x, y) ↦ (x, 0)`, cutting out the
coordinate line `{y = 0} ⊆ 𝔸²_k`. -/
@[expose]
noncomputable def yZeroRingHom (k : Type u) [Field k] :
    MvPolynomial (Fin 2) k →+* Polynomial k :=
  MvPolynomial.eval₂Hom (Polynomial.C (R := k)) (fun i ↦ if i = 0 then Polynomial.X else 0)

/-- Definitional unfolding of `yZeroRingHom`. -/
theorem yZeroRingHom_def (k : Type u) [Field k] :
    yZeroRingHom k =
      MvPolynomial.eval₂Hom (Polynomial.C (R := k)) (fun i ↦ if i = 0 then Polynomial.X else 0) :=
  rfl

/-- `yZeroRingHom k` maps a constant polynomial `MvPolynomial.C c` to `Polynomial.C c`. -/
@[simp, grind =]
theorem yZeroRingHom_C (k : Type u) [Field k] (c : k) :
    yZeroRingHom k (MvPolynomial.C c) = Polynomial.C c := by
  simp [yZeroRingHom]

/-- `yZeroRingHom k` maps the first variable `MvPolynomial.X 0` to `Polynomial.X`. -/
@[simp, grind =]
theorem yZeroRingHom_X_zero (k : Type u) [Field k] :
    yZeroRingHom k (MvPolynomial.X 0) = Polynomial.X := by
  simp [yZeroRingHom]

/-- `yZeroRingHom k` annihilates the second variable `MvPolynomial.X 1`. -/
@[simp, grind =]
theorem yZeroRingHom_X_one (k : Type u) [Field k] :
    yZeroRingHom k (MvPolynomial.X 1) = 0 := by
  simp [yZeroRingHom]

/-- The closed immersion `ι : 𝔸¹_k = Spec k[x] ↪ 𝔸²_k = Spec k[x, y]` cutting out `{y = 0}`. -/
@[expose]
noncomputable def yZeroImmersion (k : Type u) [Field k] :
    Spec (.of (Polynomial k)) ⟶ Spec (.of (MvPolynomial (Fin 2) k)) :=
  Spec.map (CommRingCat.ofHom (yZeroRingHom k))

/-- Definitional unfolding of `yZeroImmersion`. -/
theorem yZeroImmersion_def (k : Type u) [Field k] :
    yZeroImmersion k =
      Spec.map (CommRingCat.ofHom (yZeroRingHom k)) :=
  rfl

private noncomputable abbrev α₀ (k : Type u) [Field k] : A2Ring k →+* Polynomial k :=
  yZeroRingHom k

private noncomputable def α₁ (k : Type u) [Field k] : A2Ring k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)

private noncomputable def φconst (k : Type u) [Field k] : A2Ring k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ 1)

private lemma α₀_surjective (k : Type u) [Field k] : Function.Surjective (α₀ k) := by
  intro p
  refine ⟨Polynomial.eval₂ MvPolynomial.C (X0 k) p, ?_⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.eval₂_monomial, map_mul, map_pow]
    simp only [α₀, yZeroRingHom, Fin.isValue, MvPolynomial.eval₂Hom_C, X0,
      MvPolynomial.eval₂Hom_X', ↓reduceIte, Polynomial.C_mul_X_pow_eq_monomial]

/-- The morphism `yZeroImmersion k : 𝔸¹_k ↪ 𝔸²_k` is a closed immersion. -/
theorem isClosedImmersion_yZeroImmersion (k : Type u) [Field k] :
    IsClosedImmersion (yZeroImmersion k) :=
  IsClosedImmersion.spec_of_surjective _ (α₀_surjective k)

/-- `yZeroImmersion k` is a morphism over `Spec k` with respect to `a1OverSpec k` and
`a2OverSpec k`. -/
theorem yZeroImmersion_isOver (k : Type u) [Field k] :
    let _ := a1OverSpec k
    let _ := a2OverSpec k
    (yZeroImmersion k).IsOver (Spec (.of k)) := by
  let _ := a1OverSpec k
  let _ := a2OverSpec k
  refine ⟨?_⟩
  change Spec.map (CommRingCat.ofHom (yZeroRingHom k)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (A2Ring k))) =
    Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun c ↦ by simp [yZeroRingHom]

/-- The ring homomorphism from the homogeneous localization of `k[T₀, T₁]` at `T₀` into
`k[x, y][x⁻¹]` sending `T₁ / T₀ ↦ y / x`. -/
@[expose]
noncomputable def a2ToProjLineAwayHom (k : Type u) [Field k] :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) k)
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) →+*
      Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) :=
  algebraMap
    (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) k)
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) k))
    (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k))

/-- Definitional unfolding of `a2ToProjLineAwayHom`. -/
theorem a2ToProjLineAwayHom_def (k : Type u) [Field k] :
    a2ToProjLineAwayHom k =
      algebraMap
        (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) k)
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) k))
        (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) :=
  rfl

/-- The partial map `𝔸²_k ⤏ ℙ¹_k`, `(x, y) ↦ [x : y]`, defined on the dense open `D(x) ⊆ 𝔸²_k`. -/
noncomputable def a2ToProjLinePartialMap (k : Type u) [Field k] :
    (Spec (.of (MvPolynomial (Fin 2) k))).PartialMap
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)) where
  domain := PrimeSpectrum.basicOpen (X0 k)
  dense_domain := dense_specBasicOpen (X0 k) (MvPolynomial.X_ne_zero 0)
  hom :=
    (AlgebraicGeometry.basicOpenIsoSpecAway (R := CommRingCat.of (A2Ring k)) (X0 k)).hom ≫
      toProjAway k (algebraMap (A2Ring k) (Localization.Away (X0 k)))
        (IsLocalization.map_units (Localization.Away (X0 k)) ⟨X0 k, Submonoid.mem_powers _⟩)

/-- The domain of definition of `a2ToProjLinePartialMap k` is the basic open
`D(x) = PrimeSpectrum.basicOpen (MvPolynomial.X 0)`. -/
@[simp, grind =]
theorem a2ToProjLinePartialMap_domain (k : Type u) [Field k] :
    (a2ToProjLinePartialMap k).domain =
      PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) := by
  rfl

/-- The morphism of `a2ToProjLinePartialMap k` on `D(x)` is induced by `a2ToProjLineAwayHom k`
composed with the chart inclusion `Proj.awayι` of `D₊(T₀) ⊆ ℙ¹_k`. -/
theorem a2ToProjLinePartialMap_hom (k : Type u) [Field k] :
    (a2ToProjLinePartialMap k).hom =
      (IsOpenImmersion.isoOfRangeEq
        (a2ToProjLinePartialMap k).domain.ι
        (Spec.map (CommRingCat.ofHom
          (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)))))
        (by
          rw [Scheme.Opens.range_ι, a2ToProjLinePartialMap_domain]
          exact (PrimeSpectrum.localization_away_comap_range _ _).symm)).hom ≫
      Spec.map (CommRingCat.ofHom (a2ToProjLineAwayHom k)) ≫
      Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) k)
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)
        (MvPolynomial.isHomogeneous_X k 0) Nat.one_pos := by
  dsimp only [a2ToProjLinePartialMap, toProjAway, AlgebraicGeometry.basicOpenIsoSpecAway]
  congr 2
  congr 1
  apply CommRingCat.hom_ext
  ext b
  change (IsLocalization.Away.lift (S := Localization.Away (X0 k)) (X0 k)
      (IsLocalization.map_units (Localization.Away (X0 k)) ⟨X0 k, Submonoid.mem_powers _⟩))
      (a2ToProjLineAwayHom k b) = a2ToProjLineAwayHom k b
  have hid : IsLocalization.Away.lift (S := Localization.Away (X0 k)) (X0 k)
      (IsLocalization.map_units (Localization.Away (X0 k)) ⟨X0 k, Submonoid.mem_powers _⟩) =
      RingHom.id _ := by
    refine IsLocalization.ringHom_ext (.powers (X0 k)) (RingHom.ext fun r ↦ ?_)
    simp
  exact DFunLike.congr_fun hid _

private noncomputable abbrev projPartialMap (k : Type u) [Field k] :=
  a2ToProjLinePartialMap k

/-- The projection rational map `φ : 𝔸²_k ⤏ ℙ¹_k`, `(x, y) ↦ [x : y]`. -/
@[expose]
noncomputable def a2ToProjLineRationalMap (k : Type u) [Field k] :
    Spec (.of (MvPolynomial (Fin 2) k)) ⤏
      Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k) :=
  (a2ToProjLinePartialMap k).toRationalMap

/-- Definitional unfolding of `a2ToProjLineRationalMap`. -/
theorem a2ToProjLineRationalMap_def (k : Type u) [Field k] :
    a2ToProjLineRationalMap k =
      (a2ToProjLinePartialMap k).toRationalMap :=
  rfl

private lemma projPartialMap_isOver (k : Type u) [Field k]
    (hX : (Spec (.of (A2Ring k))).Over (Spec (.of k)))
    (hY : (Proj (A2Grading k)).Over (Spec (.of k)))
    (hXeq : (Spec (.of (A2Ring k)) ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (A2Ring k))))
    (hYeq : (Proj (A2Grading k) ↘ Spec (.of k)) =
      Proj.toSpecZero (A2Grading k) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (A2Grading k 0)))) :
    (projPartialMap k).IsOver (Spec (.of (A2Ring k)) ↘ Spec (.of k))
      (Proj (A2Grading k) ↘ Spec (.of k)) := by
  rw [PartialMap.isOver_iff]
  dsimp only [PartialMap.compHom, projPartialMap, a2ToProjLinePartialMap]
  rw [← cancel_epi
    (AlgebraicGeometry.basicOpenIsoSpecAway (R := CommRingCat.of (A2Ring k)) (X0 k)).inv,
    hXeq, hYeq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [toProjAway_comp_toSpecZero k (R := Localization.Away (X0 k)) _ _ (fun _ ↦ rfl)]
  rw [reassoc_of% (basicOpenIsoSpecAway_inv_ι (X0 k)), ← Spec.map_comp, ← CommRingCat.ofHom_comp]

private lemma dense_preimage_projDomain (k : Type u) [Field k] :
    Dense (((Spec.map (CommRingCat.ofHom (α₀ k)) ⁻¹ᵁ (projPartialMap k).toRationalMap.domain :
      (Spec (.of (Polynomial k))).Opens) : Set (Spec (.of (Polynomial k))))) := by
  have hUT_dense :
      Dense ((@id ((Spec (.of (Polynomial k))).Opens)
        (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k)) :
          (Spec (.of (Polynomial k))).Opens) : Set (Spec (.of (Polynomial k)))) :=
    dense_specBasicOpen (Polynomial.X : Polynomial k) Polynomial.X_ne_zero
  refine hUT_dense.mono fun z hz ↦ (projPartialMap k).le_domain_toRationalMap ?_
  change α₀ k (X0 k) ∉ z.asIdeal
  have hz' : (Polynomial.X : Polynomial k) ∉ z.asIdeal := hz
  simpa [α₀, X0] using hz'

private lemma eval0_ι_eq (k : Type u) [Field k] :
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))) ≫
        Spec.map (CommRingCat.ofHom (α₁ k)) =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))) ≫
        Spec.map (CommRingCat.ofHom (α₀ k)) := by
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext c
  · simp only [α₁, α₀, yZeroRingHom, RingHom.coe_comp, Polynomial.coe_evalRingHom,
      MvPolynomial.coe_eval₂Hom, Function.comp_apply, MvPolynomial.eval₂_C, Polynomial.eval_C]
  · fin_cases c <;>
      simp only [α₁, α₀, yZeroRingHom, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        RingHom.coe_comp, Polynomial.coe_evalRingHom, MvPolynomial.coe_eval₂Hom,
        Function.comp_apply, MvPolynomial.eval₂_X, Polynomial.eval_X, one_ne_zero, ↓reduceIte,
        Polynomial.eval_zero]

private abbrev PolyAway (k : Type u) [Field k] :=
  Localization.Away (Polynomial.X : Polynomial k)

private noncomputable def polyBasicOpen (k : Type u) [Field k]
    : (Spec (.of (Polynomial k))).Opens :=
  PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k)

private noncomputable def polyAwayInclusion (k : Type u) [Field k] :
    Spec (.of (PolyAway k)) ⟶ Spec (.of (Polynomial k)) :=
  (AlgebraicGeometry.basicOpenIsoSpecAway
    (R := CommRingCat.of (Polynomial k)) (Polynomial.X : Polynomial k)).inv ≫
    (polyBasicOpen k).ι

private lemma polyAwayInclusion_eq (k : Type u) [Field k] :
    polyAwayInclusion k =
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) (PolyAway k))) :=
  basicOpenIsoSpecAway_inv_ι (Polynomial.X : Polynomial k)

private lemma dense_range_polyAwayInclusion (k : Type u) [Field k] :
    Dense (Set.range (polyAwayInclusion k)) := by
  have hsurj : Function.Surjective
      (AlgebraicGeometry.basicOpenIsoSpecAway
        (R := CommRingCat.of (Polynomial k)) (Polynomial.X : Polynomial k)).inv :=
    (AlgebraicGeometry.basicOpenIsoSpecAway
      (R := CommRingCat.of (Polynomial k)) (Polynomial.X : Polynomial k)).inv.homeomorph.surjective
  have hrange : Set.range (polyAwayInclusion k) = Set.range (polyBasicOpen k).ι := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨(AlgebraicGeometry.basicOpenIsoSpecAway
        (R := CommRingCat.of (Polynomial k)) (Polynomial.X : Polynomial k)).inv q, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨q, rfl⟩ := hsurj y
      exact ⟨q, rfl⟩
  rw [hrange, Scheme.Opens.range_ι]
  exact dense_specBasicOpen (Polynomial.X : Polynomial k) Polynomial.X_ne_zero

private noncomputable def polyAwayComp (k : Type u) [Field k] (α : A2Ring k →+* Polynomial k) :
    A2Ring k →+* PolyAway k :=
  (algebraMap (Polynomial k) (PolyAway k)).comp α

private lemma isUnit_polyAwayComp_X0 (k : Type u) [Field k]
    (α : A2Ring k →+* Polynomial k) (hα0 : α (X0 k) = Polynomial.X) :
    IsUnit (polyAwayComp k α (X0 k)) := by
  have huT : IsUnit (algebraMap (Polynomial k) (PolyAway k) Polynomial.X) :=
    IsLocalization.map_units (PolyAway k) ⟨Polynomial.X, Submonoid.mem_powers _⟩
  simpa [polyAwayComp, hα0] using huT

private noncomputable def liftPolyAway (k : Type u) [Field k]
    (α : A2Ring k →+* Polynomial k) (hα0 : α (X0 k) = Polynomial.X) :
    Spec (.of (PolyAway k)) ⟶ (projPartialMap k).domain.toScheme :=
  Spec.map (CommRingCat.ofHom
      (IsLocalization.Away.lift (X0 k) (isUnit_polyAwayComp_X0 k α hα0))) ≫
    (AlgebraicGeometry.basicOpenIsoSpecAway (R := CommRingCat.of (A2Ring k)) (X0 k)).inv

private lemma liftPolyAway_ι (k : Type u) [Field k]
    (α : A2Ring k →+* Polynomial k) (hα0 : α (X0 k) = Polynomial.X) :
    liftPolyAway k α hα0 ≫ (projPartialMap k).domain.ι =
      polyAwayInclusion k ≫ Spec.map (CommRingCat.ofHom α) := by
  have hτX :
      (AlgebraicGeometry.basicOpenIsoSpecAway (R := CommRingCat.of (A2Ring k)) (X0 k)).inv ≫
        Scheme.Opens.ι (X := Spec (.of (A2Ring k))) (PrimeSpectrum.basicOpen (X0 k)) =
      Spec.map (CommRingCat.ofHom (algebraMap (A2Ring k) (Localization.Away (X0 k)))) :=
    basicOpenIsoSpecAway_inv_ι (X0 k)
  dsimp only [liftPolyAway, projPartialMap, a2ToProjLinePartialMap]
  rw [Category.assoc, hτX, polyAwayInclusion_eq, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact IsLocalization.Away.lift_comp (X0 k) (isUnit_polyAwayComp_X0 k α hα0)

private lemma liftPolyAway_hom (k : Type u) [Field k]
    (α : A2Ring k →+* Polynomial k) (hα0 : α (X0 k) = Polynomial.X) :
    liftPolyAway k α hα0 ≫ (projPartialMap k).hom =
      toProjAway k (polyAwayComp k α) (isUnit_polyAwayComp_X0 k α hα0) := by
  simp only [liftPolyAway, projPartialMap, a2ToProjLinePartialMap, Category.assoc,
    Iso.inv_hom_id_assoc, toProjAway, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  congr 3
  refine (comp_descAway k _ _ _).trans ?_
  congr 1
  exact IsLocalization.Away.lift_comp (X0 k) (isUnit_polyAwayComp_X0 k α hα0)

private lemma diagonal_point_witness (k : Type u) [Field k]
    (hX : (Spec (.of (A2Ring k))).Over (Spec (.of k)))
    (hY : (Proj (A2Grading k)).Over (Spec (.of k)))
    (hZ : (Spec (.of (Polynomial k))).Over (Spec (.of k)))
    (hYeq : (Proj (A2Grading k) ↘ Spec (.of k)) =
      Proj.toSpecZero (A2Grading k) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (A2Grading k 0))))
    (hZeq : (Spec (.of (Polynomial k)) ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))
    (hφOver : (projPartialMap k).toRationalMap.IsOver
      (Spec (.of (A2Ring k)) ↘ Spec (.of k)) (Proj (A2Grading k) ↘ Spec (.of k)))
    (hι₁Over : (Spec.map (CommRingCat.ofHom (α₁ k))).IsOver (Spec (.of k))) :
    ∃ ystar : ↑(pullback (Spec (.of (A2Ring k)) ↘ Spec (.of k))
        (Proj (A2Grading k) ↘ Spec (.of k))),
      ystar ∈ graph (Spec (.of k)) (projPartialMap k).toRationalMap ∧
      ystar ∈ pullback.fst (Spec (.of (A2Ring k)) ↘ Spec (.of k))
        (Proj (A2Grading k) ↘ Spec (.of k)) ⁻¹'
          Set.range (Spec.map (CommRingCat.ofHom (α₀ k))) ∧
      pullback.snd (Spec (.of (A2Ring k)) ↘ Spec (.of k))
        (Proj (A2Grading k) ↘ Spec (.of k)) ystar ∈ Proj.basicOpen (A2Grading k) (X1 k) := by
  let S := Spec (.of k)
  let X := Spec (.of (A2Ring k))
  let Y := Proj (A2Grading k)
  let Z := Spec (.of (Polynomial k))
  let φ : X ⤏ Y := (projPartialMap k).toRationalMap
  have hα₁0 : α₁ k (X0 k) = Polynomial.X := by simp [α₁, X0]
  -- Step 1: lift the diagonal curve `y = x` (`α₁`) together with constant value `[1 : 1]`
  -- (`φconst`)
  let μ₁ := liftPolyAway k (α₁ k) hα₁0
  have huT : IsUnit (algebraMap (Polynomial k) (PolyAway k) Polynomial.X) :=
    IsLocalization.map_units (PolyAway k) ⟨Polynomial.X, Submonoid.mem_powers _⟩
  have huconst : IsUnit (φconst k (X0 k)) := by simp [φconst, X0]
  let Ψ₁ : Z ⟶ Y := toProjAway k (φconst k) huconst
  have hΨ₁_over : Ψ₁ ≫ (Y ↘ S) = (Z ↘ S) := by
    rw [hYeq, hZeq]
    exact toProjAway_comp_toSpecZero k (φconst k) huconst
      (fun c ↦ by simp [φconst, Polynomial.algebraMap_eq])
  let s₁ : Z ⟶ pullback (X ↘ S) (Y ↘ S) :=
    pullback.lift (Spec.map (CommRingCat.ofHom (α₁ k))) Ψ₁
      (by rw [hΨ₁_over, comp_over (Spec.map (CommRingCat.ofHom (α₁ k)))])
  -- Step 2: show `s₁` agrees with `graphOnDomain S φ` over `D(x) ⊆ Z` and lands in `graph S φ`
  have h0 : (projPartialMap k).domain ≤ φ.domain := (projPartialMap k).le_domain_toRationalMap
  have hφ_res : X.homOfLE h0 ≫ φ.toPartialMap.hom = (projPartialMap k).hom := by
    have h := (projPartialMap k).toPartialMap_toRationalMap_restrict
    dsimp only [PartialMap.restrict] at h
    exact h
  have hτZ_s₁ : polyAwayInclusion k ≫ s₁ = μ₁ ≫ X.homOfLE h0 ≫ graphOnDomain S φ := by
    apply pullback.hom_ext
    · simp only [s₁, Category.assoc, pullback.lift_fst, graphOnDomain_fst,
        Scheme.homOfLE_ι, μ₁, liftPolyAway_ι]
    · simp only [s₁, Category.assoc, pullback.lift_snd, graphOnDomain_snd]
      rw [hφ_res, liftPolyAway_hom]
      change (polyAwayInclusion k ≫
          Spec.map (CommRingCat.ofHom (descAway k (φconst k) huconst))) ≫
          Proj.awayι (A2Grading k) (X0 k) (X0_mem_grading k) Nat.one_pos =
        Spec.map (CommRingCat.ofHom
            (descAway k (polyAwayComp k (α₁ k)) (isUnit_polyAwayComp_X0 k (α₁ k) hα₁0))) ≫
          Proj.awayι (A2Grading k) (X0 k) (X0_mem_grading k) Nat.one_pos
      rw [polyAwayInclusion_eq, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3
      rw [comp_descAway]
      refine (descAway_eq_of_homog_scale k
        ((algebraMap (Polynomial k) (PolyAway k)).comp (φconst k))
        (polyAwayComp k (α₁ k)) (huconst.map (algebraMap (Polynomial k) (PolyAway k)))
        (isUnit_polyAwayComp_X0 k (α₁ k) hα₁0) huT.unit
        (fun c ↦ by simp [polyAwayComp, α₁, φconst]) (fun i ↦ ?_)).symm
      change algebraMap (Polynomial k) (PolyAway k) (α₁ k (MvPolynomial.X i)) =
        ↑huT.unit * algebraMap (Polynomial k) (PolyAway k) (φconst k (MvPolynomial.X i))
      simp [α₁, φconst, IsUnit.unit_spec]
  have hs₁_mem : ∀ z : Z, s₁ z ∈ graph S φ := fun z ↦ by
    refine closure_minimal ?_ (isClosed_closure.preimage s₁.continuous)
      (dense_range_polyAwayInclusion k z)
    rintro _ ⟨q, rfl⟩
    change (polyAwayInclusion k ≫ s₁) q ∈ graph S φ
    rw [hτZ_s₁]
    exact subset_closure ⟨(μ₁ ≫ X.homOfLE h0) q, rfl⟩
  -- Step 3: evaluate `s₁` at `x = 0` to obtain `((0, 0), [1 : 1])` with `[1 : 1] ∈ D₊(T₁)`
  let o : S ⟶ Z := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))
  obtain ⟨pt0⟩ : Nonempty S := inferInstance
  refine ⟨s₁ (o pt0), hs₁_mem (o pt0), ?_, ?_⟩
  · change (s₁ ≫ pullback.fst (X ↘ S) (Y ↘ S)) (o pt0) ∈
      Set.range (Spec.map (CommRingCat.ofHom (α₀ k)))
    simp only [s₁, pullback.lift_fst]
    change (o ≫ Spec.map (CommRingCat.ofHom (α₁ k))) pt0 ∈ _
    rw [eval0_ι_eq]
    exact ⟨o pt0, rfl⟩
  · have hsnd : pullback.snd (X ↘ S) (Y ↘ S) (s₁ (o pt0)) = Ψ₁ (o pt0) := by
      change (s₁ ≫ pullback.snd (X ↘ S) (Y ↘ S)) (o pt0) = Ψ₁ (o pt0)
      simp only [s₁, pullback.lift_snd]
    rw [hsnd]
    change o pt0 ∈ toProjAway k (φconst k) huconst ⁻¹ᵁ Proj.basicOpen (A2Grading k) (X1 k)
    rw [toProjAway_preimage_basicOpen_X1]
    have h1 : descAway k (φconst k) huconst (elemB k) = 1 :=
      descAway_elemB_eq_one k (φconst k) (by simp [φconst, X0]) (by simp [φconst, X1])
    rw [h1, PrimeSpectrum.basicOpen_one]
    trivial

private lemma restricted_graph_subset_compl_X1 (k : Type u) [Field k]
    (hX : (Spec (.of (A2Ring k))).Over (Spec (.of k)))
    (hY : (Proj (A2Grading k)).Over (Spec (.of k)))
    (hZ : (Spec (.of (Polynomial k))).Over (Spec (.of k)))
    (hφOver : (projPartialMap k).toRationalMap.IsOver
      (Spec (.of (A2Ring k)) ↘ Spec (.of k)) (Proj (A2Grading k) ↘ Spec (.of k)))
    (hι₀Over : (Spec.map (CommRingCat.ofHom (α₀ k))).IsOver (Spec (.of k))) :
    graph (Spec (.of k))
        (restrict (projPartialMap k).toRationalMap (Spec.map (CommRingCat.ofHom (α₀ k)))
          (dense_preimage_projDomain k)) ⊆
      pullback.snd (Spec (.of (Polynomial k)) ↘ Spec (.of k))
        (Proj (A2Grading k) ↘ Spec (.of k)) ⁻¹'
          ((Proj.basicOpen (A2Grading k) (X1 k) : (Proj (A2Grading k)).Opens) :
            Set (Proj (A2Grading k)))ᶜ := by
  let S := Spec (.of k)
  let X := Spec (.of (A2Ring k))
  let Y := Proj (A2Grading k)
  let Z := Spec (.of (Polynomial k))
  let φ : X ⤏ Y := (projPartialMap k).toRationalMap
  let ι₀ : Z ⟶ X := Spec.map (CommRingCat.ofHom (α₀ k))
  let hDom := dense_preimage_projDomain k
  let fZ := restrictPartialMap φ ι₀ hDom
  let η : Z ⤏ Y := restrict φ ι₀ hDom
  have hη : η = fZ.toRationalMap := restrict_def φ ι₀ hDom
  have hα₀0 : α₀ k (X0 k) = Polynomial.X := by simp [α₀, X0]
  -- Step 1: factor `D(x) ⊆ Z` into the restricted domain `ι₀ ⁻¹ᵁ φ.domain ≤ η.domain`
  let μ₀ := liftPolyAway k (α₀ k) hα₀0
  let UT : Z.Opens := polyBasicOpen k
  have hUT_le : UT ≤ ι₀ ⁻¹ᵁ φ.domain := fun z hz ↦ by
    refine (projPartialMap k).le_domain_toRationalMap ?_
    change α₀ k (X0 k) ∉ z.asIdeal
    have hz' : (Polynomial.X : Polynomial k) ∉ z.asIdeal := hz
    simpa [α₀, X0] using hz'
  let θ₀ : Spec (.of (PolyAway k)) ⟶ (ι₀ ⁻¹ᵁ φ.domain).toScheme :=
    (AlgebraicGeometry.basicOpenIsoSpecAway
      (R := CommRingCat.of (Polynomial k)) (Polynomial.X : Polynomial k)).inv ≫ Z.homOfLE hUT_le
  have hle_η : ι₀ ⁻¹ᵁ φ.domain ≤ η.domain := by
    simpa only [fZ, hη, restrictPartialMap_domain] using fZ.le_domain_toRationalMap
  let gη : (ι₀ ⁻¹ᵁ φ.domain).toScheme ⟶ η.domain.toScheme := Z.homOfLE hle_η
  -- Step 2: compute the second projection on `D(x) ⊆ Z` via `toProjAway` and show `T₁ / T₀ = 0`
  let fφ : φ.domain.toScheme ⟶ Y := φ.toPartialMap.hom
  have h0 : (projPartialMap k).domain ≤ φ.domain := (projPartialMap k).le_domain_toRationalMap
  have hφ_res : X.homOfLE h0 ≫ fφ = (projPartialMap k).hom := by
    have h := (projPartialMap k).toPartialMap_toRationalMap_restrict
    dsimp only [PartialMap.restrict] at h
    exact h
  have hθ₀_ι : θ₀ ≫ (ι₀ ⁻¹ᵁ φ.domain).ι = polyAwayInclusion k := by
    dsimp only [θ₀, polyAwayInclusion]
    rw [Category.assoc]
    congr 1
    exact Scheme.homOfLE_ι Z hUT_le
  have hθ₀_restrict : θ₀ ≫ (ι₀ ∣_ φ.domain) = μ₀ ≫ X.homOfLE h0 := by
    rw [← cancel_mono φ.domain.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hθ₀_ι,
      Category.assoc, Scheme.homOfLE_ι, liftPolyAway_ι]
  have hθ₀_snd : θ₀ ≫ gη ≫ graphOnDomain S η ≫ pullback.snd (Z ↘ S) (Y ↘ S) =
      toProjAway k (polyAwayComp k (α₀ k)) (isUnit_polyAwayComp_X0 k (α₀ k) hα₀0) := by
    simp only [graphOnDomain_snd]
    have hhom : gη ≫ (η.toPartialMap.hom : η.domain.toScheme ⟶ Y) = (ι₀ ∣_ φ.domain) ≫ fφ := by
      have h := fZ.toPartialMap_toRationalMap_restrict
      dsimp only [PartialMap.restrict, fZ, restrictPartialMap] at h
      exact h
    change θ₀ ≫ gη ≫ (η.toPartialMap.hom : η.domain.toScheme ⟶ Y) = _
    rw [hhom, ← Category.assoc, hθ₀_restrict, Category.assoc, hφ_res, liftPolyAway_hom]
  -- Step 3: conclude by density of `D(x)` in `η.domain` and closedness of `D₊(T₁)ᶜ`
  have hdense_θg : Dense (Set.range (θ₀ ≫ gη)) := by
    have hd : Dense (η.domain.ι ⁻¹' (UT : Set Z)) :=
      (dense_specBasicOpen (Polynomial.X : Polynomial k) Polynomial.X_ne_zero).preimage
        η.domain.ι.isOpenEmbedding.isOpenMap
    have hsurj : Function.Surjective
        (AlgebraicGeometry.basicOpenIsoSpecAway
          (R := CommRingCat.of (Polynomial k)) (Polynomial.X : Polynomial k)).inv :=
      (AlgebraicGeometry.basicOpenIsoSpecAway
        (R := CommRingCat.of (Polynomial k))
          (Polynomial.X : Polynomial k)).inv.homeomorph.surjective
    refine hd.mono fun y hy ↦ ?_
    obtain ⟨q, hq⟩ := hsurj ⟨y.val, hy⟩
    refine ⟨q, η.domain.ι.isOpenEmbedding.injective ?_⟩
    change (θ₀ ≫ gη ≫ η.domain.ι) q = η.domain.ι y
    have hι : θ₀ ≫ gη ≫ η.domain.ι = polyAwayInclusion k := by
      rw [Scheme.homOfLE_ι, hθ₀_ι]
    rw [hι]
    change UT.ι ((AlgebraicGeometry.basicOpenIsoSpecAway
      (R := CommRingCat.of (Polynomial k)) (Polynomial.X : Polynomial k)).inv q) = y.val
    rw [hq]
    rfl
  let C : Set Y := ((Proj.basicOpen (A2Grading k) (X1 k) : Y.Opens) : Set Y)ᶜ
  have hC_closed : IsClosed C := (Proj.basicOpen (A2Grading k) (X1 k)).isOpen.isClosed_compl
  have hsub_C : Set.range (θ₀ ≫ gη) ⊆ (graphOnDomain S η ≫ pullback.snd (Z ↘ S) (Y ↘ S)) ⁻¹' C := by
    rintro _ ⟨q, rfl⟩
    change (θ₀ ≫ gη ≫ graphOnDomain S η ≫ pullback.snd (Z ↘ S) (Y ↘ S)) q ∈ C
    rw [hθ₀_snd, Set.mem_compl_iff]
    change q ∉ toProjAway k (polyAwayComp k (α₀ k)) (isUnit_polyAwayComp_X0 k (α₀ k) hα₀0) ⁻¹ᵁ
      Proj.basicOpen (A2Grading k) (X1 k)
    rw [toProjAway_preimage_basicOpen_X1]
    have h0_elemB :
        descAway k (polyAwayComp k (α₀ k)) (isUnit_polyAwayComp_X0 k (α₀ k) hα₀0) (elemB k) = 0 :=
      descAway_elemB_eq_zero k _ _ (by simp [polyAwayComp, α₀, X1])
    rw [h0_elemB, PrimeSpectrum.basicOpen_zero]
    exact Set.notMem_empty _
  refine closure_minimal ?_ (hC_closed.preimage (pullback.snd (Z ↘ S) (Y ↘ S)).continuous)
  rintro _ ⟨x, rfl⟩
  exact closure_minimal hsub_C
    (hC_closed.preimage (graphOnDomain S η ≫ pullback.snd (Z ↘ S) (Y ↘ S)).continuous)
    (hdense_θg x)

/-- The projection rational map `a2ToProjLineRationalMap k : 𝔸²_k ⤏ ℙ¹_k` is a rational map over
`Spec k` with respect to `a2OverSpec k` and `projLineOverSpec k`. -/
theorem a2ToProjLineRationalMap_isOver (k : Type u) [Field k] :
    let _ := a2OverSpec k
    let _ := projLineOverSpec k
    (a2ToProjLineRationalMap k).IsOver
      (Spec (.of (MvPolynomial (Fin 2) k)) ↘ Spec (.of k))
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k) ↘ Spec (.of k)) := by
  let _ := a2OverSpec k
  let _ := projLineOverSpec k
  rw [a2ToProjLineRationalMap_def]
  have : (a2ToProjLinePartialMap k).IsOver
      (Spec (.of (MvPolynomial (Fin 2) k)) ↘ Spec (.of k))
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k) ↘ Spec (.of k)) :=
    projPartialMap_isOver k (a2OverSpec k) (projLineOverSpec k) rfl rfl
  exact inferInstance

/-- The preimage of `(a2ToProjLineRationalMap k).domain` under `yZeroImmersion k` is dense in
`𝔸¹_k = Spec k[x]`. -/
theorem dense_preimage_a2ToProjLine_domain (k : Type u) [Field k] :
    Dense (((yZeroImmersion k ⁻¹ᵁ (a2ToProjLineRationalMap k).domain :
      (Spec (.of (Polynomial k))).Opens) : Set (Spec (.of (Polynomial k))))) :=
  dense_preimage_projDomain k

/-- Over any field `k`, the inclusion in `graph_restrict_subset` is strict for the canonical
`Spec k`-structures (`a2OverSpec k`, `projLineOverSpec k`, `a1OverSpec k`), the closed immersion
`yZeroImmersion k : 𝔸¹_k ↪ 𝔸²_k` cutting out `{y = 0}`, and the projection rational map
`a2ToProjLineRationalMap k : 𝔸²_k ⤏ ℙ¹_k`, `(x, y) ↦ [x : y]`. -/
theorem graph_restrict_a2ToProjLine_ssubset (k : Type u) [Field k] :
    let _ := a2OverSpec k
    let _ := projLineOverSpec k
    let _ := a1OverSpec k
    have := a2ToProjLineRationalMap_isOver k
    have := yZeroImmersion_isOver k
    prodMapLeft (Spec (.of k))
        (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)) (yZeroImmersion k) ''
        graph (Spec (.of k))
          (restrict (a2ToProjLineRationalMap k) (yZeroImmersion k)
            (dense_preimage_a2ToProjLine_domain k)) ⊂
      graph (Spec (.of k)) (a2ToProjLineRationalMap k) ∩
        (pullback.fst (Spec (.of (MvPolynomial (Fin 2) k)) ↘ Spec (.of k))
          (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k) ↘ Spec (.of k)) ⁻¹'
            Set.range (yZeroImmersion k)) := by
  let S := Spec (.of k)
  let X := Spec (.of (A2Ring k))
  let Y := Proj (A2Grading k)
  let Z := Spec (.of (Polynomial k))
  let _ : X.Over S := a2OverSpec k
  let _ : Y.Over S := projLineOverSpec k
  let _ : Z.Over S := a1OverSpec k
  have hφOver : (a2ToProjLineRationalMap k).IsOver (X ↘ S) (Y ↘ S) :=
    a2ToProjLineRationalMap_isOver k
  have hι₀Over : (yZeroImmersion k).IsOver S := yZeroImmersion_isOver k
  have hι₁Over : (Spec.map (CommRingCat.ofHom (α₁ k))).IsOver S := by
    refine ⟨?_⟩
    change Spec.map (CommRingCat.ofHom (α₁ k)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (A2Ring k))) =
      Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun c ↦ by simp [α₁]
  refine ⟨graph_restrict_subset S (a2ToProjLineRationalMap k)
      (yZeroImmersion k) (dense_preimage_a2ToProjLine_domain k), ?_⟩
  intro hsub
  obtain ⟨ystar, hgraph, hfst, hsnd⟩ :=
    diagonal_point_witness k (a2OverSpec k) (projLineOverSpec k)
      (a1OverSpec k) rfl rfl hφOver hι₁Over
  obtain ⟨w, hw, hw_eq⟩ := hsub ⟨hgraph, hfst⟩
  have hwC := restricted_graph_subset_compl_X1 k (a2OverSpec k)
    (projLineOverSpec k) (a1OverSpec k) hφOver hι₀Over hw
  have hwsnd : pullback.snd (X ↘ S) (Y ↘ S) ystar = pullback.snd (Z ↘ S) (Y ↘ S) w := by
    rw [← hw_eq]
    change (prodMapLeft S Y (yZeroImmersion k) ≫
      pullback.snd (X ↘ S) (Y ↘ S)) w = _
    rw [prodMapLeft_snd]
  exact hwC (hwsnd ▸ hsnd)

/-- Existential strict-inclusion corollary over any field `k`: there exist `Spec k`-structures on
`𝔸²_k`, `ℙ¹_k`, `𝔸¹_k`, a `Spec k`-rational map `φ : 𝔸²_k ⤏ ℙ¹_k`, and a closed immersion
`ι : 𝔸¹_k ↪ 𝔸²_k` over `Spec k` with dense `ι ⁻¹ᵁ φ.domain` for which the inclusion in
`graph_restrict_subset` is strict (witnessed by `a2ToProjLineRationalMap k` and
`yZeroImmersion k`). -/
theorem exists_graph_restrict_ssubset (k : Type u) [Field k] :
    ∃ (_ : (Spec (.of (MvPolynomial (Fin 2) k))).Over (Spec (.of k)))
      (_ : (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)).Over (Spec (.of k)))
      (_ : (Spec (.of (Polynomial k))).Over (Spec (.of k)))
      (φ : Spec (.of (MvPolynomial (Fin 2) k)) ⤏
        Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k))
      (_ : φ.IsOver (Spec (.of (MvPolynomial (Fin 2) k)) ↘ Spec (.of k))
        (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k) ↘ Spec (.of k)))
      (ι : Spec (.of (Polynomial k)) ⟶ Spec (.of (MvPolynomial (Fin 2) k)))
      (_ : ι.IsOver (Spec (.of k))) (_ : IsClosedImmersion ι)
      (hZ : Dense ((ι ⁻¹ᵁ φ.domain : (Spec (.of (Polynomial k))).Opens) :
        Set (Spec (.of (Polynomial k))))),
      prodMapLeft (Spec (.of k))
          (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)) ι ''
          graph (Spec (.of k)) (restrict φ ι hZ) ⊂
        graph (Spec (.of k)) φ ∩
          (pullback.fst (Spec (.of (MvPolynomial (Fin 2) k)) ↘ Spec (.of k))
            (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k) ↘ Spec (.of k)) ⁻¹'
              Set.range ι) :=
  ⟨a2OverSpec k, projLineOverSpec k, a1OverSpec k,
   a2ToProjLineRationalMap k, a2ToProjLineRationalMap_isOver k,
   yZeroImmersion k, yZeroImmersion_isOver k,
   isClosedImmersion_yZeroImmersion k,
   dense_preimage_a2ToProjLine_domain k,
   graph_restrict_a2ToProjLine_ssubset k⟩

end StrictInclusionCounterexample

end PaperLib.AlgebraicGeometry.Birational.Graph
