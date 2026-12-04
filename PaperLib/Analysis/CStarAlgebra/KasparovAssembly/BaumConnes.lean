/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.KasparovAssembly.ClassifyingSpace
public import PaperLib.Analysis.KasparovAssembly.GroupCStar
public import PaperLib.Analysis.KasparovAssembly.KKProductUCT
public import PaperLib.Analysis.KasparovAssembly.ProperAssembly.Cutoff
public import Mathlib.Topology.Instances.ZMod

import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Baum--Connes Equivariant Assembly, Higson--Kasparov, Lafforgue, and Kadison--Kaplansky

This module formalizes the Baum--Connes conjecture (with trivial and general separable
$G$-$C^*$-algebra coefficients) as canonical `Prop` predicates on `Mathlib`, `TauCeti`, and
`PaperLib` carriers under standard Lean axioms, establishes the conditional Kadison--Kaplansky
idempotent theorems from `PaperLib.BaumConnes.BaumConnesConjecture` and
`PaperLib.BaumConnes.AtiyahL2TraceCompatibility`, registers the two unconditionally proved
canonical `megatheorem` pillars (**Higson--Kasparov** for a-T-menable groups, covering
Baum--Connes with all separable coefficients and canonical-quotient $K$-amenability; and
**Lafforgue** for discrete word-hyperbolic groups), derives their `@[megatheorem_corollary]`
trivial-coefficient specializations, and supplies unmarked base-case witnesses (including
universe-polymorphic joint-hypothesis non-vacuity checks) and hypothesis-sharpness counterexamples
under standard Lean axioms.

## Main definitions

* Representable equivariant $K$-homology and Mishchenko--Kasparov assembly:
  `PaperLib.BaumConnes.c0PullbackStarHom`,
  `PaperLib.BaumConnes.projectionStarHom`,
  `PaperLib.BaumConnes.projectionKKClass`,
  `PaperLib.BaumConnes.RepresentableKKInclusion`,
  `PaperLib.BaumConnes.IsRepresentableKKColimit`,
  `PaperLib.BaumConnes.IsBaumConnesAssemblyMap`,
  `PaperLib.BaumConnes.IsProperGCStarAlgebra`,
  `PaperLib.BaumConnes.HasDiracDualDiracFactorization`,
  `PaperLib.BaumConnes.IsCanonicalQuotientKKEquivalence`.
* Open conjecture predicates (`Prop`, never `megatheorem`):
  `PaperLib.BaumConnes.BaumConnesWithCoefficientsConjecture`,
  `PaperLib.BaumConnes.BaumConnesConjecture`,
  `PaperLib.BaumConnes.BaumConnesFullWithCoefficientsConjecture`,
  `PaperLib.BaumConnes.AtiyahL2TraceCompatibility`.

## Main results

All results below are declared in namespace `PaperLib.BaumConnes`:

* Unmarked conditional theorems under standard Lean axioms:
  `PaperLib.BaumConnes.baumConnesConjecture_of_fullWithCoefficients`,
  `PaperLib.BaumConnes.kadison_kaplansky_reducedGroupCStar_of_baumConnesConjecture`,
  `PaperLib.BaumConnes.kadison_kaplansky_groupRing_of_baumConnesConjecture`.
* Canonical proved `megatheorem` pillars:
  `PaperLib.BaumConnes.higson_kasparov_baum_connes`,
  `PaperLib.BaumConnes.lafforgue_baum_connes_hyperbolic`.
* Standard `@[megatheorem_corollary]` consequences:
  `PaperLib.BaumConnes.baumConnesConjecture_of_isATMenablyProper`,
  `PaperLib.BaumConnes.baumConnesConjecture_of_isWordHyperbolicGroup`.
* Unmarked base-case witnesses and sharpness counterexamples under standard Lean axioms:
  `PaperLib.BaumConnes.properSMul_intTranslation`, `PaperLib.BaumConnes.properSMul_punit`,
  `PaperLib.BaumConnes.isProperGCStarAlgebra_zeroAtInfty_real_int_pureZFC`,
  `PaperLib.BaumConnes.isProperGCStarAlgebra_punitComplex_punit_pureZFC`,
  `PaperLib.BaumConnes.not_isProperGCStarAlgebra_trivial_punitComplex_int_pureZFC`,
  `PaperLib.BaumConnes.baumConnes_base_witnesses_pureZFC`,
  `PaperLib.BaumConnes.sharpness_torsion_kadison_kaplansky_zmod_two_pureZFC`,
  `PaperLib.BaumConnes.sharpness_baumConnes_group_classes_pureZFC`.

## References

* P. Baum, A. Connes, and N. Higson, *Classifying space for proper actions and $K$-theory of group
  $C^*$-algebras*, Contemp. Math. 167 (1994), 240--291. DOI: `10.1090/conm/167/1292018`.
* N. Higson and G. Kasparov, *E-theory and KK-theory for groups which act properly and isometrically
  on Hilbert space*, Invent. Math. 144(1) (2001), 23--74. DOI: `10.1007/s002220000118`.
* J.-L. Tu, *La conjecture de Baum--Connes pour les groupoïdes moyennables*, K-Theory 17(3) (1999),
  215--264. DOI: `10.1023/A:1007744304422`.
* N. Higson, V. Lafforgue, and G. Skandalis, *Counterexamples to the Baum--Connes conjecture*,
  Geom. Funct. Anal. 12(2) (2002), 330--354. DOI: `10.1007/s00039-002-8249-5`.
* I. Mineyev and G. Yu, *The Baum--Connes conjecture for hyperbolic groups*, Invent. Math. 149(1)
  (2002), 97--122. DOI: `10.1007/s002220200214`.
* V. Lafforgue, *La conjecture de Baum--Connes à coefficients pour les groupes hyperboliques*,
  J. Noncommut. Geom. 6(1) (2012), 1--197. DOI: `10.4171/jncg/89`.
* R. Willett and G. Yu, *Higher Index Theory*, Cambridge University Press (2020).
  DOI: `10.1017/9781108867351`.
-/

public section

open MeasureTheory Topology TauCeti PaperLib.ClassifyingSpace
open PaperLib
open PaperLib.ProperSMul (IsProperCutoff)
open PaperLib.CStarAction (ofZeroAtInfty ofZeroAtInfty_apply_apply regularCutoffProjection
  isStarProjection_regularCutoffProjection)
open scoped ZeroAtInfty ComplexOrder CompactlySupported MultiplierAlgebra

namespace PaperLib.BaumConnes

universe u

/-! ## Section 1: Representable Equivariant $K$-Homology and Assembly Predicates -/

section RepresentableAssembly

/-- Contravariant $*$-homomorphism $\varphi^* : C_0(Y_2, \mathbb{C}) \to C_0(Y_1, \mathbb{C})$
induced by a continuous proper (`CocompactMap`) map $\varphi : Y_1 \to Y_2$. -/
noncomputable def c0PullbackStarHom {Y₁ Y₂ : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (φ : CocompactMap Y₁ Y₂) : C₀(Y₂, ℂ) →⋆ₙₐ[ℂ] C₀(Y₁, ℂ) where
  toFun f := f.comp φ
  map_smul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_star' _ := by ext; rfl

@[simp]
lemma c0PullbackStarHom_apply {Y₁ Y₂ : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (φ : CocompactMap Y₁ Y₂) (f : C₀(Y₂, ℂ)) (y : Y₁) :
    c0PullbackStarHom φ f y = f (φ y) := by rfl

/-- When $\varphi : Y_1 \to Y_2$ is $G$-equivariant,
`PaperLib.BaumConnes.c0PullbackStarHom φ` is a $G$-equivariant degree-$0$ $*$-homomorphism between
`ofZeroAtInfty` actions. -/
theorem isEquivariantDegreeZeroStarHom_c0PullbackStarHom {G : Type*} {Y₁ Y₂ : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G]
    [TopologicalSpace Y₁] [MulAction G Y₁] [ContinuousSMul G Y₁]
    [TopologicalSpace Y₂] [MulAction G Y₂] [ContinuousSMul G Y₂]
    (φ : CocompactMap Y₁ Y₂) (hφ : ∀ (g : G) (y : Y₁), φ (g • y) = g • φ y) :
    IsEquivariantDegreeZeroStarHom
      (GradedCStarAction.ofCStarAction (ofZeroAtInfty G Y₂))
      (GradedCStarAction.ofCStarAction (ofZeroAtInfty G Y₁))
      (c0PullbackStarHom φ) :=
  ⟨fun _ ↦ rfl, fun g f ↦ by
    ext y
    change c0PullbackStarHom φ (ofZeroAtInfty G Y₂ g f) y =
      ofZeroAtInfty G Y₁ g (c0PullbackStarHom φ f) y
    rw [c0PullbackStarHom_apply, ofZeroAtInfty_apply_apply,
      ofZeroAtInfty_apply_apply, c0PullbackStarHom_apply, hφ g⁻¹ y]⟩

/-- Scalar $*$-homomorphism `PUnitComplex.{u} →⋆ₙₐ[ℂ] B` sending `z ↦ z.down • p` attached to a
self-adjoint projection `p : B`. -/
noncomputable def projectionStarHom {B : Type u} [NonUnitalCStarAlgebra B]
    {p : B} (hp : IsStarProjection p) : PUnitComplex.{u} →⋆ₙₐ[ℂ] B where
  toFun z := z.down • p
  map_smul' c z := by
    change (c * z.down) • p = c • (z.down • p)
    rw [mul_smul]
  map_zero' := zero_smul ℂ p
  map_add' z w := add_smul z.down w.down p
  map_mul' z w := by
    change (z.down * w.down) • p = (z.down • p) * (w.down • p)
    rw [smul_mul_smul_comm, hp.isIdempotentElem.eq]
  map_star' z := by
    change (star z.down) • p = star (z.down • p)
    rw [star_smul, hp.isSelfAdjoint.star_eq]

@[simp]
lemma projectionStarHom_apply {B : Type u} [NonUnitalCStarAlgebra B]
    {p : B} (hp : IsStarProjection p) (z : PUnitComplex.{u}) :
    projectionStarHom hp z = z.down • p := by rfl

/-- Canonical $K_0$-class `[p] ∈ OperatorKTheory 0 B` attached to a self-adjoint projection `p` in
a $\sigma$-unital $C^*$-algebra `B`. -/
@[expose]
noncomputable def projectionKKClass {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (hB : IsSigmaUnitalCStarAlgebra B) {p : B} (hp : IsStarProjection p) :
    OperatorKTheory 0 B :=
  KasparovKK.ofStarHom hB (f := projectionStarHom hp)
    ⟨fun _ ↦ rfl, fun g x ↦ by
      change projectionStarHom hp (CStarAction.trivial g x) =
        CStarAction.trivial g (projectionStarHom hp x)
      rw [CStarAction.trivial_apply, CStarAction.trivial_apply]⟩

lemma projectionKKClass_def {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (hB : IsSigmaUnitalCStarAlgebra B) {p : B} (hp : IsStarProjection p) :
    projectionKKClass hB hp =
      KasparovKK.ofStarHom hB (f := projectionStarHom hp)
        ⟨fun _ ↦ rfl, fun g x ↦ by
          change projectionStarHom hp (CStarAction.trivial g x) =
            CStarAction.trivial g (projectionStarHom hp x)
          rw [CStarAction.trivial_apply, CStarAction.trivial_apply]⟩ := rfl

/-- Family of equivariant $K$-homology inclusions
$\iota_Y : \mathrm{KK}_i^G(C_0(Y, \mathbb{C}), A) \to_+ \mathrm{RK}_i^G(E; A)$
indexed over $G$-compact proper closed $G$-subspaces $Y \hookrightarrow E$ with separable
$C_0(Y, \mathbb{C})$. -/
abbrev RepresentableKKInclusion {G E A : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [TopologicalSpace E] [MulAction G E]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : CStarAction G A) (rk : Fin 2 → Type (u + 1)) [∀ i, AddCommGroup (rk i)] :=
  ∀ (i : Fin 2) (Y : Type u) [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    [MulAction G Y] [ProperSMul G Y] [CompactSpace (MulAction.orbitRel.Quotient G Y)]
    [TopologicalSpace.SeparableSpace C₀(Y, ℂ)]
    (emb : Y → E),
    Topology.IsClosedEmbedding emb →
    (∀ (g : G) (y : Y), emb (g • y) = g • emb y) →
    KasparovKKDeg i
      (GradedCStarAction.ofCStarAction (ofZeroAtInfty G Y))
      (GradedCStarAction.ofCStarAction α) →+ rk i

/-- Predicate asserting that `(rk, incl)` realizes the representable equivariant $K$-homology
colimit $\mathrm{RK}_i^G(\underline{E}G; A) = \varinjlim_{Y \subseteq \underline{E}G}
\mathrm{KK}_i^G(C_0(Y, \mathbb{C}), A)$ over a proper classifying space $E = \underline{E}G$:
the maps `incl` commute with $G$-equivariant proper maps $\varphi : Y_1 \to Y_2$ over $E$,
jointly exhaust `rk i`, and satisfy the colimit universal property into arbitrary abelian groups
`M : Type (u + 1)`. -/
@[expose]
def IsRepresentableKKColimit {G E A : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [TopologicalSpace E] [MulAction G E]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : CStarAction G A) (rk : Fin 2 → Type (u + 1)) [∀ i, AddCommGroup (rk i)]
    (incl : RepresentableKKInclusion (E := E) α rk) : Prop :=
  IsProperClassifyingGSpace G E ∧
    (∀ (i : Fin 2) (Y₁ Y₂ : Type u) [TopologicalSpace Y₁] [LocallyCompactSpace Y₁] [T2Space Y₁]
      [MulAction G Y₁] [ProperSMul G Y₁] [CompactSpace (MulAction.orbitRel.Quotient G Y₁)]
      [TopologicalSpace.SeparableSpace C₀(Y₁, ℂ)]
      [TopologicalSpace Y₂] [LocallyCompactSpace Y₂] [T2Space Y₂]
      [MulAction G Y₂] [ProperSMul G Y₂] [CompactSpace (MulAction.orbitRel.Quotient G Y₂)]
      [TopologicalSpace.SeparableSpace C₀(Y₂, ℂ)]
      (emb₁ : Y₁ → E) (emb₂ : Y₂ → E)
      (he₁ : Topology.IsClosedEmbedding emb₁)
      (heq₁ : ∀ (g : G) (y : Y₁), emb₁ (g • y) = g • emb₁ y)
      (he₂ : Topology.IsClosedEmbedding emb₂)
      (heq₂ : ∀ (g : G) (y : Y₂), emb₂ (g • y) = g • emb₂ y)
      (φ : CocompactMap Y₁ Y₂) (hφ : ∀ (g : G) (y : Y₁), φ (g • y) = g • φ y),
      emb₂ ∘ φ = emb₁ →
      (incl i Y₂ emb₂ he₂ heq₂).comp
          (kasparovKKDegComapLeft i
            (isEquivariantDegreeZeroStarHom_c0PullbackStarHom φ hφ)) =
        incl i Y₁ emb₁ he₁ heq₁) ∧
    (∀ (i : Fin 2) (z : rk i),
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : LocallyCompactSpace Y) (_ : T2Space Y)
        (_ : MulAction G Y) (_ : ProperSMul G Y)
        (_ : CompactSpace (MulAction.orbitRel.Quotient G Y))
        (_ : TopologicalSpace.SeparableSpace C₀(Y, ℂ))
        (emb : Y → E) (he : Topology.IsClosedEmbedding emb)
        (heq : ∀ (g : G) (y : Y), emb (g • y) = g • emb y),
        z ∈ Set.range (incl i Y emb he heq)) ∧
    (∀ (i : Fin 2) (M : Type (u + 1)) [AddCommGroup M]
      (cocone : ∀ (Y : Type u) [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
        [MulAction G Y] [ProperSMul G Y] [CompactSpace (MulAction.orbitRel.Quotient G Y)]
        [TopologicalSpace.SeparableSpace C₀(Y, ℂ)]
        (emb : Y → E),
        Topology.IsClosedEmbedding emb →
        (∀ (g : G) (y : Y), emb (g • y) = g • emb y) →
        KasparovKKDeg i
          (GradedCStarAction.ofCStarAction (ofZeroAtInfty G Y))
          (GradedCStarAction.ofCStarAction α) →+ M),
      (∀ (Y₁ Y₂ : Type u) [TopologicalSpace Y₁] [LocallyCompactSpace Y₁] [T2Space Y₁]
        [MulAction G Y₁] [ProperSMul G Y₁] [CompactSpace (MulAction.orbitRel.Quotient G Y₁)]
        [TopologicalSpace.SeparableSpace C₀(Y₁, ℂ)]
        [TopologicalSpace Y₂] [LocallyCompactSpace Y₂] [T2Space Y₂]
        [MulAction G Y₂] [ProperSMul G Y₂] [CompactSpace (MulAction.orbitRel.Quotient G Y₂)]
        [TopologicalSpace.SeparableSpace C₀(Y₂, ℂ)]
        (emb₁ : Y₁ → E) (emb₂ : Y₂ → E)
        (he₁ : Topology.IsClosedEmbedding emb₁)
        (heq₁ : ∀ (g : G) (y : Y₁), emb₁ (g • y) = g • emb₁ y)
        (he₂ : Topology.IsClosedEmbedding emb₂)
        (heq₂ : ∀ (g : G) (y : Y₂), emb₂ (g • y) = g • emb₂ y)
        (φ : CocompactMap Y₁ Y₂) (hφ : ∀ (g : G) (y : Y₁), φ (g • y) = g • φ y),
        emb₂ ∘ φ = emb₁ →
        (cocone Y₂ emb₂ he₂ heq₂).comp
            (kasparovKKDegComapLeft i
              (isEquivariantDegreeZeroStarHom_c0PullbackStarHom φ hφ)) =
          cocone Y₁ emb₁ he₁ heq₁) →
      ∃! Φ : rk i →+ M,
        ∀ (Y : Type u) [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
          [MulAction G Y] [ProperSMul G Y] [CompactSpace (MulAction.orbitRel.Quotient G Y)]
          [TopologicalSpace.SeparableSpace C₀(Y, ℂ)]
          (emb : Y → E) (he : Topology.IsClosedEmbedding emb)
          (heq : ∀ (g : G) (y : Y), emb (g • y) = g • emb y),
          Φ.comp (incl i Y emb he heq) = cocone Y emb he heq)

/-- Predicate asserting that `asm` is the **Mishchenko--Kasparov Baum--Connes assembly map**
$$\mu_{r, A}^G : \mathrm{RK}_i^G(\underline{E}G; A) \longrightarrow K_i(A \rtimes_r G),
  \qquad \mu_{r, A}^G(\iota_Y(w)) = [p_{c_Y}] \otimes_{C_0(Y) \rtimes_r G} j_r^G(w)$$
on the concrete regular crossed product `CStarAction.regularAlgebra α ρA μ`, where $p_{c_Y}$ is
the canonical cutoff projection `regularCutoffProjection G μ ρY cY` for a proper
cutoff function $c_Y \in C_c(Y, \mathbb{R})$ and $j_r^G$ is Kasparov's reduced descent. -/
def IsBaumConnesAssemblyMap {G E A HA : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] [TopologicalSpace E] [MulAction G E]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [TopologicalSpace.SeparableSpace A]
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
    (α : CStarAction G A) (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)) (hρA : Function.Injective ρA)
    (rk : Fin 2 → Type (u + 1)) [∀ i, AddCommGroup (rk i)]
    (incl : RepresentableKKInclusion (E := E) α rk)
    (asm : ∀ i : Fin 2, rk i →+
      @OperatorKTheory.{u} i (CStarAction.regularAlgebra α ρA μ) _
        (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)) : Prop :=
  IsRepresentableKKColimit α rk incl ∧
    ∃ (prod : KKProductFamily.{u, u} G) (prod_r : KKProductFamily.{u, 0} PUnit.{1})
      (jr : ReducedDescentFamily.{u, u} G μ),
      IsKasparovProduct prod ∧ IsKasparovProduct prod_r ∧ IsReducedDescent μ prod prod_r jr ∧
      ∀ (Y : Type u) [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
        [MulAction G Y] [ProperSMul G Y] [CompactSpace (MulAction.orbitRel.Quotient G Y)]
        [TopologicalSpace.SeparableSpace C₀(Y, ℂ)]
        (emb : Y → E) (he : Topology.IsClosedEmbedding emb)
        (heq : ∀ (g : G) (y : Y), emb (g • y) = g • emb y)
        (cY : C_c(Y, ℝ)) (hcY : IsProperCutoff G μ cY)
        {HY : Type u} [NormedAddCommGroup HY] [InnerProductSpace ℂ HY] [CompleteSpace HY]
        (ρY : C₀(Y, ℂ) →⋆ₙₐ[ℂ] (HY →L[ℂ] HY)) (hρY : Function.Injective ρY),
        ∃ hYr : @IsSigmaUnitalCStarAlgebra
            (CStarAction.regularAlgebra (ofZeroAtInfty G Y) ρY μ) _
            (CStarAlgebra.spectralOrder _),
          ∀ (i : Fin 2)
            (w : KasparovKKDeg i
              (GradedCStarAction.ofCStarAction (ofZeroAtInfty G Y))
              (GradedCStarAction.ofCStarAction α)),
            asm i (incl i Y emb he heq w) =
              @kasparovKKDegCast.{u, 0} PUnit.{1} PUnitComplex.{u}
                (CStarAction.regularAlgebra α ρA μ) _ _ _ _
                (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
                (GradedCStarAction.trivialGroup PUnitComplex.{u})
                (@GradedCStarAction.trivialGroup (CStarAction.regularAlgebra α ρA μ) _)
                (0 + i) i (zero_add i)
                (@ungradedKKProduct.{u} prod_r PUnitComplex.{u}
                  (CStarAction.regularAlgebra (ofZeroAtInfty G Y) ρY μ)
                  (CStarAction.regularAlgebra α ρA μ)
                  _ _ _
                  _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
                  _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
                  0 i
                  (@projectionKKClass.{u}
                    (CStarAction.regularAlgebra (ofZeroAtInfty G Y) ρY μ) _
                    (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
                    hYr (regularCutoffProjection G μ ρY cY)
                    (isStarProjection_regularCutoffProjection ρY hcY))
                  (@jr C₀(Y, ℂ) A _ (CStarAlgebra.spectralOrder _)
                    (CStarAlgebra.spectralOrderedRing _) _ _ _ _ _
                    (ofZeroAtInfty G Y) α HY HA _ _ _ _ _ _ ρY ρA hρY hρA i w))

lemma isBaumConnesAssemblyMap_iff {G E A HA : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] [TopologicalSpace E] [MulAction G E]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [TopologicalSpace.SeparableSpace A]
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
    (α : CStarAction G A) (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)) (hρA : Function.Injective ρA)
    (rk : Fin 2 → Type (u + 1)) [∀ i, AddCommGroup (rk i)]
    (incl : RepresentableKKInclusion (E := E) α rk)
    (asm : ∀ i : Fin 2, rk i →+
      @OperatorKTheory.{u} i (CStarAction.regularAlgebra α ρA μ) _
        (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)) :
    IsBaumConnesAssemblyMap μ α ρA hρA rk incl asm ↔
      IsRepresentableKKColimit α rk incl ∧
        ∃ (prod : KKProductFamily.{u, u} G) (prod_r : KKProductFamily.{u, 0} PUnit.{1})
          (jr : ReducedDescentFamily.{u, u} G μ),
          IsKasparovProduct prod ∧ IsKasparovProduct prod_r ∧ IsReducedDescent μ prod prod_r jr ∧
          ∀ (Y : Type u) [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
            [MulAction G Y] [ProperSMul G Y] [CompactSpace (MulAction.orbitRel.Quotient G Y)]
            [TopologicalSpace.SeparableSpace C₀(Y, ℂ)]
            (emb : Y → E) (he : Topology.IsClosedEmbedding emb)
            (heq : ∀ (g : G) (y : Y), emb (g • y) = g • emb y)
            (cY : C_c(Y, ℝ)) (hcY : IsProperCutoff G μ cY)
            {HY : Type u} [NormedAddCommGroup HY] [InnerProductSpace ℂ HY] [CompleteSpace HY]
            (ρY : C₀(Y, ℂ) →⋆ₙₐ[ℂ] (HY →L[ℂ] HY)) (hρY : Function.Injective ρY),
            ∃ hYr : @IsSigmaUnitalCStarAlgebra
                (CStarAction.regularAlgebra (ofZeroAtInfty G Y) ρY μ) _
                (CStarAlgebra.spectralOrder _),
              ∀ (i : Fin 2)
                (w : KasparovKKDeg i
                  (GradedCStarAction.ofCStarAction (ofZeroAtInfty G Y))
                  (GradedCStarAction.ofCStarAction α)),
                asm i (incl i Y emb he heq w) =
                  @kasparovKKDegCast.{u, 0} PUnit.{1} PUnitComplex.{u}
                    (CStarAction.regularAlgebra α ρA μ) _ _ _ _
                    (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
                    (GradedCStarAction.trivialGroup PUnitComplex.{u})
                    (@GradedCStarAction.trivialGroup (CStarAction.regularAlgebra α ρA μ) _)
                    (0 + i) i (zero_add i)
                    (@ungradedKKProduct.{u} prod_r PUnitComplex.{u}
                      (CStarAction.regularAlgebra (ofZeroAtInfty G Y) ρY μ)
                      (CStarAction.regularAlgebra α ρA μ)
                      _ _ _
                      _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
                      _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
                      0 i
                      (@projectionKKClass.{u}
                        (CStarAction.regularAlgebra (ofZeroAtInfty G Y) ρY μ) _
                        (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
                        hYr (regularCutoffProjection G μ ρY cY)
                        (isStarProjection_regularCutoffProjection ρY hcY))
                      (@jr C₀(Y, ℂ) A _ (CStarAlgebra.spectralOrder _)
                        (CStarAlgebra.spectralOrderedRing _) _ _ _ _ _
                        (ofZeroAtInfty G Y) α HY HA _ _ _ _ _ _
                        ρY ρA hρY hρA i w)) :=
  Iff.rfl

/-- A graded $G$-$C^*$-algebra `(P, αP)` is a **proper $G$-$C^*$-algebra** (Kasparov 1988,
Definition 1.5; Guentner--Higson--Trout 2000, Definition 1.2) if it admits a locally compact
Hausdorff proper $G$-space `X` (`ProperSMul G X`) and a degree-$0$, $G$-equivariant, central
$*$-homomorphism $\theta : C_0(X, \mathbb{C}) \to \mathcal{Z}\mathcal{M}(\mathbb{C}, P)$ into the
central multiplier algebra of `P` that is nondegenerate on `P` (so $\theta(C_0(X, \mathbb{C})) P$
has dense linear span in `P`). -/
def IsProperGCStarAlgebra (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [WeaklyLocallyCompactSpace G] {P : Type u} [NonUnitalCStarAlgebra P]
    (αP : GradedCStarAction G P) : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X) (_ : LocallyCompactSpace X) (_ : T2Space X)
    (_ : MulAction G X) (_ : ProperSMul G X) (θ : C₀(X, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, P)),
    (∀ (f : C₀(X, ℂ)) (p : P), (θ f).fst (αP.grading p) = αP.grading ((θ f).fst p)) ∧
    (∀ (g : G) (f : C₀(X, ℂ)) (p : P),
      (θ (ofZeroAtInfty G X g f)).fst p =
        αP.toCStarAction g ((θ f).fst (αP.toCStarAction g⁻¹ p))) ∧
    (∀ (f : C₀(X, ℂ)) (p : P), (θ f).fst p = (θ f).snd p) ∧
    Dense (Submodule.span ℂ { q : P | ∃ (f : C₀(X, ℂ)) (p : P), q = (θ f).fst p } : Set P)

lemma isProperGCStarAlgebra_def (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [WeaklyLocallyCompactSpace G] {P : Type u} [NonUnitalCStarAlgebra P]
    (αP : GradedCStarAction G P) :
    IsProperGCStarAlgebra G αP =
      (∃ (X : Type u) (_ : TopologicalSpace X) (_ : LocallyCompactSpace X) (_ : T2Space X)
        (_ : MulAction G X) (_ : ProperSMul G X) (θ : C₀(X, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, P)),
        (∀ (f : C₀(X, ℂ)) (p : P), (θ f).fst (αP.grading p) = αP.grading ((θ f).fst p)) ∧
        (∀ (g : G) (f : C₀(X, ℂ)) (p : P),
          (θ (ofZeroAtInfty G X g f)).fst p =
            αP.toCStarAction g ((θ f).fst (αP.toCStarAction g⁻¹ p))) ∧
        (∀ (f : C₀(X, ℂ)) (p : P), (θ f).fst p = (θ f).snd p) ∧
        Dense
          (Submodule.span ℂ { q : P | ∃ (f : C₀(X, ℂ)) (p : P), q = (θ f).fst p } : Set P)) := by
  rfl

@[grind =]
theorem isProperGCStarAlgebra_iff (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [WeaklyLocallyCompactSpace G] {P : Type u} [NonUnitalCStarAlgebra P]
    (αP : GradedCStarAction G P) :
    IsProperGCStarAlgebra G αP ↔
      ∃ (X : Type u) (_ : TopologicalSpace X) (_ : LocallyCompactSpace X) (_ : T2Space X)
        (_ : MulAction G X) (_ : ProperSMul G X) (θ : C₀(X, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, P)),
        (∀ (f : C₀(X, ℂ)) (p : P), (θ f).fst (αP.grading p) = αP.grading ((θ f).fst p)) ∧
        (∀ (g : G) (f : C₀(X, ℂ)) (p : P),
          (θ (ofZeroAtInfty G X g f)).fst p =
            αP.toCStarAction g ((θ f).fst (αP.toCStarAction g⁻¹ p))) ∧
        (∀ (f : C₀(X, ℂ)) (p : P), (θ f).fst p = (θ f).snd p) ∧
        Dense
          (Submodule.span ℂ { q : P | ∃ (f : C₀(X, ℂ)) (p : P), q = (θ f).fst p } : Set P) :=
  Iff.rfl

/-- Kasparov's **Dirac--dual-Dirac ($\gamma = 1$)** factorization predicate for a locally compact
topological group `G`: there exist a `σ`-unital **proper** graded $G$-$C^*$-algebra `(P, αP)`
(`PaperLib.BaumConnes.IsProperGCStarAlgebra G αP`), an associative Kasparov intersection product
`prod`, and equivariant dual-Dirac / Dirac classes `η ∈ KK_0^G(ℂ, P)` and `D ∈ KK_0^G(P, ℂ)` whose
Kasparov product `η ⊗_P D` equals the unit `1_ℂ ∈ KK_0^G(ℂ, ℂ)`. -/
def HasDiracDualDiracFactorization (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] : Prop :=
  ∃ (P : Type u) (_ : NonUnitalCStarAlgebra P) (_ : PartialOrder P) (_ : StarOrderedRing P)
    (αP : GradedCStarAction G P) (prod : KKProductFamily.{u, u} G)
    (η : KasparovKKDeg 0 (GradedCStarAction.trivial G PUnitComplex.{u}) αP)
    (dirac : KasparovKKDeg 0 αP (GradedCStarAction.trivial G PUnitComplex.{u})),
    IsSigmaUnitalCStarAlgebra P ∧
      IsProperGCStarAlgebra G αP ∧
      IsKasparovProduct prod ∧
      prod (GradedCStarAction.trivial G PUnitComplex.{u}) αP
        (GradedCStarAction.trivial G PUnitComplex.{u}) 0 0 η dirac =
        KasparovKK.idClass (GradedCStarAction.trivial G PUnitComplex.{u})
          (isSigmaUnitalCStarAlgebra_of_unital PUnitComplex.{u})

lemma hasDiracDualDiracFactorization_def (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] :
    HasDiracDualDiracFactorization G =
      (∃ (P : Type u) (_ : NonUnitalCStarAlgebra P) (_ : PartialOrder P) (_ : StarOrderedRing P)
        (αP : GradedCStarAction G P) (prod : KKProductFamily.{u, u} G)
        (η : KasparovKKDeg 0 (GradedCStarAction.trivial G PUnitComplex.{u}) αP)
        (dirac : KasparovKKDeg 0 αP (GradedCStarAction.trivial G PUnitComplex.{u})),
        IsSigmaUnitalCStarAlgebra P ∧
          IsProperGCStarAlgebra G αP ∧
          IsKasparovProduct prod ∧
          prod (GradedCStarAction.trivial G PUnitComplex.{u}) αP
            (GradedCStarAction.trivial G PUnitComplex.{u}) 0 0 η dirac =
            KasparovKK.idClass (GradedCStarAction.trivial G PUnitComplex.{u})
              (isSigmaUnitalCStarAlgebra_of_unital PUnitComplex.{u})) := by rfl

@[grind =]
theorem hasDiracDualDiracFactorization_iff (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] :
    HasDiracDualDiracFactorization G ↔
      ∃ (P : Type u) (_ : NonUnitalCStarAlgebra P) (_ : PartialOrder P) (_ : StarOrderedRing P)
        (αP : GradedCStarAction G P) (prod : KKProductFamily.{u, u} G)
        (η : KasparovKKDeg 0 (GradedCStarAction.trivial G PUnitComplex.{u}) αP)
        (dirac : KasparovKKDeg 0 αP (GradedCStarAction.trivial G PUnitComplex.{u})),
        IsSigmaUnitalCStarAlgebra P ∧
          IsProperGCStarAlgebra G αP ∧
          IsKasparovProduct prod ∧
          prod (GradedCStarAction.trivial G PUnitComplex.{u}) αP
            (GradedCStarAction.trivial G PUnitComplex.{u}) 0 0 η dirac =
            KasparovKK.idClass (GradedCStarAction.trivial G PUnitComplex.{u})
              (isSigmaUnitalCStarAlgebra_of_unital PUnitComplex.{u}) := Iff.rfl

/-- Canonical-quotient **$K$-amenability** predicate for a $G$-$C^*$-algebra `(A, α)`: the
canonical quotient $*$-homomorphism `CStarAction.RegularCrossedProduct.fromFull α μ ρA :
A ⋊_max G →⋆ₙₐ[ℂ] A ⋊_r G` induces an invertible element in `KK_0(A ⋊_max G, A ⋊_r G)`. -/
def IsCanonicalQuotientKKEquivalence {G A HA : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
    (α : CStarAction G A) (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)) : Prop :=
  ∃ (prod : KKProductFamily.{u, 0} PUnit.{1})
    (hFull : @IsSigmaUnitalCStarAlgebra (CStarAction.FullCrossedProduct α μ) _
      (CStarAlgebra.spectralOrder _))
    (hReg : @IsSigmaUnitalCStarAlgebra (CStarAction.regularAlgebra α ρA μ) _
      (CStarAlgebra.spectralOrder _)),
    IsKasparovProduct prod ∧
      @IsKasparovInvertible.{u} prod
        (CStarAction.FullCrossedProduct α μ) (CStarAction.regularAlgebra α ρA μ)
        _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
        _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
        hFull hReg
        (@KasparovKK.ofStarHom.{u, 0} PUnit.{1}
          (CStarAction.FullCrossedProduct α μ) (CStarAction.regularAlgebra α ρA μ)
          _ _ _ _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
          (@GradedCStarAction.trivialGroup (CStarAction.FullCrossedProduct α μ) _)
          (@GradedCStarAction.trivialGroup (CStarAction.regularAlgebra α ρA μ) _)
          hReg (CStarAction.RegularCrossedProduct.fromFull α μ ρA)
          ⟨fun _ ↦ rfl, fun g a ↦
            (congrArg (CStarAction.RegularCrossedProduct.fromFull α μ ρA)
              (CStarAction.trivial_apply g a)).trans (CStarAction.trivial_apply g _).symm⟩)

lemma isCanonicalQuotientKKEquivalence_def {G A HA : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
    (α : CStarAction G A) (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)) :
    IsCanonicalQuotientKKEquivalence μ α ρA =
      (∃ (prod : KKProductFamily.{u, 0} PUnit.{1})
        (hFull : @IsSigmaUnitalCStarAlgebra (CStarAction.FullCrossedProduct α μ) _
          (CStarAlgebra.spectralOrder _))
        (hReg : @IsSigmaUnitalCStarAlgebra (CStarAction.regularAlgebra α ρA μ) _
          (CStarAlgebra.spectralOrder _)),
        IsKasparovProduct prod ∧
          @IsKasparovInvertible.{u} prod
            (CStarAction.FullCrossedProduct α μ) (CStarAction.regularAlgebra α ρA μ)
            _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
            _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
            hFull hReg
            (@KasparovKK.ofStarHom.{u, 0} PUnit.{1}
              (CStarAction.FullCrossedProduct α μ) (CStarAction.regularAlgebra α ρA μ)
              _ _ _ _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
              (@GradedCStarAction.trivialGroup (CStarAction.FullCrossedProduct α μ) _)
              (@GradedCStarAction.trivialGroup (CStarAction.regularAlgebra α ρA μ) _)
              hReg (CStarAction.RegularCrossedProduct.fromFull α μ ρA)
              ⟨fun _ ↦ rfl, fun g a ↦
                (congrArg (CStarAction.RegularCrossedProduct.fromFull α μ ρA)
                  (CStarAction.trivial_apply g a)).trans
                  (CStarAction.trivial_apply g _).symm⟩)) := by rfl

@[grind =]
theorem isCanonicalQuotientKKEquivalence_iff {G A HA : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
    (α : CStarAction G A) (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)) :
    IsCanonicalQuotientKKEquivalence μ α ρA ↔
      ∃ (prod : KKProductFamily.{u, 0} PUnit.{1})
        (hFull : @IsSigmaUnitalCStarAlgebra (CStarAction.FullCrossedProduct α μ) _
          (CStarAlgebra.spectralOrder _))
        (hReg : @IsSigmaUnitalCStarAlgebra (CStarAction.regularAlgebra α ρA μ) _
          (CStarAlgebra.spectralOrder _)),
        IsKasparovProduct prod ∧
          @IsKasparovInvertible.{u} prod
            (CStarAction.FullCrossedProduct α μ) (CStarAction.regularAlgebra α ρA μ)
            _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
            _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
            hFull hReg
            (@KasparovKK.ofStarHom.{u, 0} PUnit.{1}
              (CStarAction.FullCrossedProduct α μ) (CStarAction.regularAlgebra α ρA μ)
              _ _ _ _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
              (@GradedCStarAction.trivialGroup (CStarAction.FullCrossedProduct α μ) _)
              (@GradedCStarAction.trivialGroup (CStarAction.regularAlgebra α ρA μ) _)
              hReg (CStarAction.RegularCrossedProduct.fromFull α μ ρA)
              ⟨fun _ ↦ rfl, fun g a ↦
                (congrArg (CStarAction.RegularCrossedProduct.fromFull α μ ρA)
                  (CStarAction.trivial_apply g a)).trans
                  (CStarAction.trivial_apply g _).symm⟩) := Iff.rfl

/-- Under standard Lean axioms, canonical-quotient Kasparov invertibility implies `IsKKEquivalent`
between $A \rtimes_{\max} G$ and $A \rtimes_r G$. -/
theorem IsCanonicalQuotientKKEquivalence.isKKEquivalent {G A HA : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
    {α : CStarAction G A} {ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)}
    (h : IsCanonicalQuotientKKEquivalence μ α ρA) :
    @IsKKEquivalent.{u} (CStarAction.FullCrossedProduct α μ)
      (CStarAction.regularAlgebra α ρA μ)
      _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
      _ (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _) := by
  obtain ⟨prod, hFull, hReg, hprod, hinv⟩ := h
  exact ⟨prod, hFull, hReg, _, hprod, hinv⟩

end RepresentableAssembly

/-! ## Section 2: Open Conjecture Predicates and Conditional Theorems (Standard Lean Axioms) -/

section OpenConjecturesAndConditional

/-- **Baum--Connes Conjecture with Coefficients `(A, α)`** (open conjecture for arbitrary
second-countable locally compact Hausdorff groups `G`, indeed false in general with arbitrary
coefficients by Higson--Lafforgue--Skandalis; canonical `Prop` under standard Lean axioms, never
`megatheorem`).

Asserts that for every Haar measure `μ` on `G` and every faithful representation `ρA` of `A`,
there exist a proper classifying space `E = E̲G`, a representable equivariant $K$-homology colimit
`(rk, incl)`, and a Mishchenko--Kasparov assembly map `asm : RK_i^G(E; A) →+ K_i(A ⋊_r G)` which
is bijective in both degrees `i ∈ {0, 1}`. -/
def BaumConnesWithCoefficientsConjecture (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [TopologicalSpace.SeparableSpace A] (α : CStarAction G A) : Prop :=
  ∀ (_ : MeasurableSpace G) (_ : BorelSpace G) (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop]
    {HA : Type u} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
    (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)) (hρA : Function.Injective ρA),
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : MulAction G E)
      (rk : Fin 2 → Type (u + 1)) (_ : ∀ i, AddCommGroup (rk i))
      (incl : RepresentableKKInclusion (E := E) α rk)
      (asm : ∀ i : Fin 2, rk i →+
        @OperatorKTheory.{u} i (CStarAction.regularAlgebra α ρA μ) _
          (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)),
      IsBaumConnesAssemblyMap μ α ρA hρA rk incl asm ∧
        ∀ i : Fin 2, Function.Bijective (asm i)

lemma baumConnesWithCoefficientsConjecture_def (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [TopologicalSpace.SeparableSpace A] (α : CStarAction G A) :
    BaumConnesWithCoefficientsConjecture G α =
      (∀ (_ : MeasurableSpace G) (_ : BorelSpace G) (μ : Measure G) [μ.IsHaarMeasure]
        [μ.InnerRegularCompactLTTop]
        {HA : Type u} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
        (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)) (hρA : Function.Injective ρA),
        ∃ (E : Type u) (_ : TopologicalSpace E) (_ : MulAction G E)
          (rk : Fin 2 → Type (u + 1)) (_ : ∀ i, AddCommGroup (rk i))
          (incl : RepresentableKKInclusion (E := E) α rk)
          (asm : ∀ i : Fin 2, rk i →+
            @OperatorKTheory.{u} i (CStarAction.regularAlgebra α ρA μ) _
              (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)),
          IsBaumConnesAssemblyMap μ α ρA hρA rk incl asm ∧
            ∀ i : Fin 2, Function.Bijective (asm i)) := by rfl

@[grind =]
theorem baumConnesWithCoefficientsConjecture_iff (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [TopologicalSpace.SeparableSpace A] (α : CStarAction G A) :
    BaumConnesWithCoefficientsConjecture G α ↔
      ∀ (_ : MeasurableSpace G) (_ : BorelSpace G) (μ : Measure G) [μ.IsHaarMeasure]
        [μ.InnerRegularCompactLTTop]
        {HA : Type u} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
        (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)) (hρA : Function.Injective ρA),
        ∃ (E : Type u) (_ : TopologicalSpace E) (_ : MulAction G E)
          (rk : Fin 2 → Type (u + 1)) (_ : ∀ i, AddCommGroup (rk i))
          (incl : RepresentableKKInclusion (E := E) α rk)
          (asm : ∀ i : Fin 2, rk i →+
            @OperatorKTheory.{u} i (CStarAction.regularAlgebra α ρA μ) _
              (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)),
          IsBaumConnesAssemblyMap μ α ρA hρA rk incl asm ∧
            ∀ i : Fin 2, Function.Bijective (asm i) := Iff.rfl

/-- **Baum--Connes Conjecture (trivial coefficients $\mathbb{C}$)** (open conjecture for arbitrary
locally compact topological groups `G`; canonical `Prop` under standard Lean axioms, never
`megatheorem`). -/
def BaumConnesConjecture (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] : Prop :=
  BaumConnesWithCoefficientsConjecture G (CStarAction.trivial (G := G) (A := PUnitComplex.{u}))

lemma baumConnesConjecture_def (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] :
    BaumConnesConjecture G =
      BaumConnesWithCoefficientsConjecture G
        (CStarAction.trivial (G := G) (A := PUnitComplex.{u})) := by rfl

@[simp, grind =]
theorem baumConnesConjecture_iff (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] :
    BaumConnesConjecture G ↔
      BaumConnesWithCoefficientsConjecture G
        (CStarAction.trivial (G := G) (A := PUnitComplex.{u})) := Iff.rfl

/-- **Baum--Connes Conjecture with All Separable Coefficients** (open/false in general for
Gromov-monster groups by Higson--Lafforgue--Skandalis; canonical `Prop` under standard Lean axioms,
never `megatheorem`). -/
def BaumConnesFullWithCoefficientsConjecture (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [TopologicalSpace.SeparableSpace A] (α : CStarAction G A),
    BaumConnesWithCoefficientsConjecture G α

lemma baumConnesFullWithCoefficientsConjecture_def (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] :
    BaumConnesFullWithCoefficientsConjecture G =
      (∀ (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        [TopologicalSpace.SeparableSpace A] (α : CStarAction G A),
        BaumConnesWithCoefficientsConjecture G α) := by rfl

@[grind =]
theorem baumConnesFullWithCoefficientsConjecture_iff (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] :
    BaumConnesFullWithCoefficientsConjecture G ↔
      ∀ (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        [TopologicalSpace.SeparableSpace A] (α : CStarAction G A),
        BaumConnesWithCoefficientsConjecture G α := Iff.rfl

/-- Specialization under standard Lean axioms: Baum--Connes with all separable coefficients implies
Baum--Connes with trivial coefficients $\mathbb{C}$. -/
theorem baumConnesConjecture_of_fullWithCoefficients {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] :
    BaumConnesFullWithCoefficientsConjecture G → BaumConnesConjecture G :=
  fun h ↦ h PUnitComplex.{u} (CStarAction.trivial (G := G) (A := PUnitComplex.{u}))

/-- **Atiyah $L^2$-Index Trace Compatibility Predicate** for a discrete group `G`:
for every Haar measure `μ`, faithful representation `ρC` of `PUnitComplex.{u}`, and
Baum--Connes assembly map `asm` for trivial coefficients, there exist an isomorphism
`eK0 : K_0(ℂ ⋊_r G) ≃+ K_0(C^*_r(G))` and a surjective integer-valued augmentation homomorphism
`cAug : RK_0^G(EG; ℂ) →+ ℤ` such that $\tau_{G, *}(e_{K_0}(\mu_0(z))) = c_*(z) \in \mathbb{Z}$. -/
def AtiyahL2TraceCompatibility (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    Prop :=
  ∀ (_ : MeasurableSpace G) (_ : BorelSpace G) (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop]
    {HC : Type u} [NormedAddCommGroup HC] [InnerProductSpace ℂ HC] [CompleteSpace HC]
    (ρC : PUnitComplex.{u} →⋆ₙₐ[ℂ] (HC →L[ℂ] HC)) (hρC : Function.Injective ρC)
    {E : Type u} [TopologicalSpace E] [MulAction G E]
    (rk : Fin 2 → Type (u + 1)) [∀ i, AddCommGroup (rk i)]
    (incl : RepresentableKKInclusion (E := E)
      (CStarAction.trivial (G := G) (A := PUnitComplex.{u})) rk)
    (asm : ∀ i : Fin 2, rk i →+
      @OperatorKTheory.{u} i
        (CStarAction.regularAlgebra
          (CStarAction.trivial (G := G) (A := PUnitComplex.{u})) ρC μ) _
        (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)),
    IsBaumConnesAssemblyMap μ
      (CStarAction.trivial (G := G) (A := PUnitComplex.{u})) ρC hρC rk incl asm →
      ∃ (eK0 : @OperatorKTheory.{u} 0
            (CStarAction.regularAlgebra
              (CStarAction.trivial (G := G) (A := PUnitComplex.{u})) ρC μ) _
            (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _) ≃+
          StarProjection.OrderedK0 (ReducedGroupCStar G))
        (cAug : rk 0 →+ ℤ),
        Function.Surjective cAug ∧
        (∀ z : rk 0, canonicalGroupTraceK0 G (eK0 (asm 0 z)) = (cAug z : ℝ)) ∧
        Set.range (fun z : rk 0 ↦ canonicalGroupTraceK0 G (eK0 (asm 0 z))) =
          Set.range ((↑) : ℤ → ℝ)

lemma atiyahL2TraceCompatibility_iff (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    AtiyahL2TraceCompatibility G ↔
      ∀ (_ : MeasurableSpace G) (_ : BorelSpace G) (μ : Measure G) [μ.IsHaarMeasure]
        [μ.InnerRegularCompactLTTop]
        {HC : Type u} [NormedAddCommGroup HC] [InnerProductSpace ℂ HC] [CompleteSpace HC]
        (ρC : PUnitComplex.{u} →⋆ₙₐ[ℂ] (HC →L[ℂ] HC)) (hρC : Function.Injective ρC)
        {E : Type u} [TopologicalSpace E] [MulAction G E]
        (rk : Fin 2 → Type (u + 1)) [∀ i, AddCommGroup (rk i)]
        (incl : RepresentableKKInclusion (E := E)
          (CStarAction.trivial (G := G) (A := PUnitComplex.{u})) rk)
        (asm : ∀ i : Fin 2, rk i →+
          @OperatorKTheory.{u} i
            (CStarAction.regularAlgebra
              (CStarAction.trivial (G := G) (A := PUnitComplex.{u})) ρC μ) _
            (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)),
        IsBaumConnesAssemblyMap μ
          (CStarAction.trivial (G := G) (A := PUnitComplex.{u})) ρC hρC rk incl asm →
          ∃ (eK0 : @OperatorKTheory.{u} 0
                (CStarAction.regularAlgebra
                  (CStarAction.trivial (G := G) (A := PUnitComplex.{u})) ρC μ) _
                (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _) ≃+
              StarProjection.OrderedK0 (ReducedGroupCStar G))
            (cAug : rk 0 →+ ℤ),
            Function.Surjective cAug ∧
            (∀ z : rk 0, canonicalGroupTraceK0 G (eK0 (asm 0 z)) = (cAug z : ℝ)) ∧
            Set.range (fun z : rk 0 ↦ canonicalGroupTraceK0 G (eK0 (asm 0 z))) =
              Set.range ((↑) : ℤ → ℝ) :=
  Iff.rfl

/-- Canonical faithful representation of `PUnitComplex.{u}` by scalar multiplication on the
1-dimensional Hilbert space `lp (fun _ : ULift.{u} Unit ↦ ℂ) 2` in universe `u`. -/
@[expose]
noncomputable def punitComplexFaithfulRep :
    PUnitComplex.{u} →⋆ₙₐ[ℂ]
      (lp (fun _ : ULift.{u} Unit ↦ ℂ) 2 →L[ℂ] lp (fun _ : ULift.{u} Unit ↦ ℂ) 2) where
  toFun z := z.down • ContinuousLinearMap.id ℂ (lp (fun _ : ULift.{u} Unit ↦ ℂ) 2)
  map_smul' c z := ContinuousLinearMap.ext fun w ↦ by
    change (c * z.down) • w = c • (z.down • w); rw [mul_smul]
  map_zero' := ContinuousLinearMap.ext fun w ↦ by
    change (0 : ℂ) • w = 0; exact zero_smul ℂ w
  map_add' z₁ z₂ := ContinuousLinearMap.ext fun w ↦ by
    change (z₁.down + z₂.down) • w = z₁.down • w + z₂.down • w; exact add_smul z₁.down z₂.down w
  map_mul' z₁ z₂ := ContinuousLinearMap.ext fun w ↦ by
    change (z₁.down * z₂.down) • w = z₁.down • (z₂.down • w); rw [mul_smul]
  map_star' z := ContinuousLinearMap.ext fun w ↦ by
    change (star z.down) • w =
      ContinuousLinearMap.adjoint
        (z.down • ContinuousLinearMap.id ℂ (lp (fun _ : ULift.{u} Unit ↦ ℂ) 2)) w
    rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id, starRingEnd_apply]
    rfl

lemma punitComplexFaithfulRep_apply (z : PUnitComplex.{u}) :
    punitComplexFaithfulRep z =
      z.down • ContinuousLinearMap.id ℂ (lp (fun _ : ULift.{u} Unit ↦ ℂ) 2) :=
  rfl

/-- The scalar multiplication representation `punitComplexFaithfulRep` is injective. -/
lemma punitComplexFaithfulRep_injective : Function.Injective punitComplexFaithfulRep.{u} := by
  intro z₁ z₂ h
  let e₀ : lp (fun _ : ULift.{u} Unit ↦ ℂ) 2 := lp.single 2 (ULift.up ()) (1 : ℂ)
  have h1 := DFunLike.congr_fun h e₀
  have h2 := congrArg (fun v : lp (fun _ : ULift.{u} Unit ↦ ℂ) 2 ↦ v (ULift.up ())) h1
  exact ULift.ext (by simpa [punitComplexFaithfulRep, e₀, lp.single_apply] using h2)

/-- Every countable discrete space is second-countable. -/
lemma secondCountableTopology_of_countable_discrete (G : Type u) [TopologicalSpace G]
    [DiscreteTopology G] [Countable G] : SecondCountableTopology G := by
  refine ⟨⟨Set.range (fun g : G ↦ ({g} : Set G)), Set.countable_range _, ?_⟩⟩
  refine TopologicalSpace.ext_iff.mpr fun s ↦ ?_
  simp only [isOpen_discrete, true_iff]
  have hs : s = ⋃ g ∈ s, ({g} : Set G) := by ext x; simp
  rw [hs]
  exact @isOpen_biUnion G G (TopologicalSpace.generateFrom _) s (fun g ↦ {g}) fun g _ ↦
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨g, rfl⟩

/-- **Unmarked Conditional Kadison--Kaplansky Theorem on $C^*_r(G)$** (under standard Lean axioms):
under `BaumConnesConjecture G` and `AtiyahL2TraceCompatibility G` for a discrete group `G`,
$C^*_r(G)$ contains no idempotents other than $0$ and $1$. -/
theorem kadison_kaplansky_reducedGroupCStar_of_baumConnesConjecture {G : Type u} [Group G]
    [TopologicalSpace G] [DiscreteTopology G]
    (hBC : BaumConnesConjecture G) (hAt : AtiyahL2TraceCompatibility G) :
    HasNoNontrivialIdempotents (ReducedGroupCStar G) := by
  let _ : MeasurableSpace G := borel G
  have hBorel : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := WeaklyLocallyCompactSpace.locallyCompactSpace
  let K₀ : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨{1}, isCompact_singleton⟩, by simp [(isOpen_discrete _).interior_eq]⟩
  let μ : Measure G := Measure.haarMeasure K₀
  obtain ⟨E, _, _, rk, _, incl, asm, hMap, hBij⟩ :=
    hBC (borel G) hBorel μ punitComplexFaithfulRep.{u} punitComplexFaithfulRep_injective
  obtain ⟨eK0, cAug, -, htr, -⟩ :=
    hAt (borel G) hBorel μ punitComplexFaithfulRep.{u} punitComplexFaithfulRep_injective
      rk incl asm hMap
  exact hasNoNontrivialIdempotents_reducedGroupCStar_of_surjective_k0
    (eK0.toAddMonoidHom.comp (asm 0)) (eK0.surjective.comp (hBij 0).2) (fun z ↦ ⟨cAug z, htr z⟩)

/-- **Unmarked Conditional Kaplansky Idempotent Theorem on $\mathbb{C}[G]$** (under standard Lean
axioms): under `BaumConnesConjecture G` and `AtiyahL2TraceCompatibility G` for a discrete group `G`,
$\mathbb{C}[G]$ contains no idempotents other than $0$ and $1$. -/
theorem kadison_kaplansky_groupRing_of_baumConnesConjecture {G : Type u} [Group G]
    [TopologicalSpace G] [DiscreteTopology G]
    (hBC : BaumConnesConjecture G) (hAt : AtiyahL2TraceCompatibility G) :
    HasNoNontrivialIdempotents (MonoidAlgebra ℂ G) :=
  hasNoNontrivialIdempotents_of_injective
    (f := (groupAlgebraToReducedGroupCStar G).toRingHom)
    (groupAlgebraToReducedGroupCStar_injective G)
    (kadison_kaplansky_reducedGroupCStar_of_baumConnesConjecture hBC hAt)

end OpenConjecturesAndConditional

/-! ## Section 3: Canonical Proved `megatheorem` Pillars -/

section Megatheorems

/-- **Higson--Kasparov Theorem (canonical proved megatheorem)**:
Every second-countable locally compact Hausdorff **a-T-menable (Haagerup)** group `G`
(`PaperLib.ClassifyingSpace.IsATMenablyProper G`) satisfies:
1. the Baum--Connes assembly isomorphism with arbitrary separable $G$-$C^*$-algebra coefficients
   (`PaperLib.BaumConnes.BaumConnesFullWithCoefficientsConjecture G`);
   and
2. $K$-amenability: for every separable $G$-$C^*$-algebra `(A, α)`, Haar measure `μ`, and faithful
   representation `ρA`, the canonical quotient $*$-homomorphism
   `CStarAction.RegularCrossedProduct.fromFull α μ ρA : A ⋊_max G →⋆ₙₐ[ℂ] A ⋊_r G` induces an
   invertible element in `KK_0(A ⋊_max G, A ⋊_r G)`
   (`PaperLib.BaumConnes.IsCanonicalQuotientKKEquivalence`).

References: N. Higson and G. Kasparov, *E-theory and KK-theory for groups which act properly and
isometrically on Hilbert space*, Invent. Math. 144(1) (2001), 23--74 (Theorems 1.1 & 1.2);
J.-L. Tu, *La conjecture de Baum--Connes pour les groupoïdes moyennables*, K-Theory 17(3) (1999),
215--264 (Proposition 3.8, Theorems 0.1 & 9.3). -/
megatheorem higson_kasparov_baum_connes (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (hG : IsATMenablyProper G) :
    BaumConnesFullWithCoefficientsConjecture G ∧
      ∀ (A : Type u) [NonUnitalCStarAlgebra A]
        [TopologicalSpace.SeparableSpace A] (α : CStarAction G A)
        [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
        [μ.InnerRegularCompactLTTop]
        {HA : Type u} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA] [CompleteSpace HA]
        (ρA : A →⋆ₙₐ[ℂ] (HA →L[ℂ] HA)), Function.Injective ρA →
        IsCanonicalQuotientKKEquivalence μ α ρA

/-- **Lafforgue Theorem for Word-Hyperbolic Groups (canonical proved megatheorem)**:
Every discrete finitely generated Gromov **word-hyperbolic** group `G`
(`PaperLib.ClassifyingSpace.IsWordHyperbolicGroup G`) satisfies the Baum--Connes assembly
isomorphism with arbitrary separable $G$-$C^*$-algebra coefficients
(`PaperLib.BaumConnes.BaumConnesFullWithCoefficientsConjecture G`).

References: V. Lafforgue, *La conjecture de Baum--Connes à coefficients pour les groupes
hyperboliques*, J. Noncommut. Geom. 6(1) (2012), 1--197; I. Mineyev and G. Yu,
*The Baum--Connes conjecture for hyperbolic groups*, Invent. Math. 149 (2002), 97--122. -/
megatheorem lafforgue_baum_connes_hyperbolic (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (hG : IsWordHyperbolicGroup G) :
    BaumConnesFullWithCoefficientsConjecture G

end Megatheorems

/-! ## Section 4: Standard `@[megatheorem_corollary]` Consequences -/

section Corollaries

/-- Every a-T-menable group satisfies the Baum--Connes conjecture with trivial coefficients. -/
@[megatheorem_corollary]
theorem baumConnesConjecture_of_isATMenablyProper (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (hG : IsATMenablyProper G) : BaumConnesConjecture G :=
  baumConnesConjecture_of_fullWithCoefficients (higson_kasparov_baum_connes G hG).1

/-- Every discrete word-hyperbolic group satisfies the Baum--Connes conjecture with trivial
coefficients. -/
@[megatheorem_corollary]
theorem baumConnesConjecture_of_isWordHyperbolicGroup (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (hG : IsWordHyperbolicGroup G) :
    BaumConnesConjecture G :=
  baumConnesConjecture_of_fullWithCoefficients (lafforgue_baum_connes_hyperbolic G hG)

end Corollaries

/-! ## Section 5: Unmarked Base Cases and Hypothesis-Sharpness Counterexamples (Standard Lean
Axioms) -/

section StandardAxiomsWitnesses

/-- Properness of the integer translation action of `Multiplicative ℤ` on `ℝ`. -/
theorem properSMul_intTranslation :
    @ProperSMul (Multiplicative ℤ) ℝ _ _ _ intTranslationMulAction :=
  ((@isProperClassifyingGSpace_iff (Multiplicative ℤ) ℝ _ _ _ intTranslationMulAction).mp
    isProperClassifyingGSpace_real_int).1

/-- Properness of the trivial action of `PUnit.{u + 1}` on `PUnit.{u + 1}`. -/
theorem properSMul_punit :
    @ProperSMul PUnit.{u + 1} PUnit.{u + 1} _ _ _ (punitTrivialMulAction PUnit.{u + 1}) :=
  ((@isProperClassifyingGSpace_iff PUnit.{u + 1} PUnit.{u + 1} _ _ _
      (punitTrivialMulAction PUnit.{u + 1})).mp
    (isProperClassifyingGSpace_punit_of_compactSpace PUnit.{u + 1})).1

/-- Unmarked positive witness (under standard Lean axioms): `C₀(ℝ, ℂ)` with integer translations is
a proper `ℤ`-`C*`-algebra (`PaperLib.BaumConnes.IsProperGCStarAlgebra`), witnessed by `X = ℝ` and
`θ = id`. -/
theorem isProperGCStarAlgebra_zeroAtInfty_real_int_pureZFC :
    let _ : MulAction (Multiplicative ℤ) ℝ := intTranslationMulAction
    let _ : ContinuousSMul (Multiplicative ℤ) ℝ := properSMul_intTranslation.toContinuousSMul
    IsProperGCStarAlgebra (Multiplicative ℤ)
      (GradedCStarAction.ofCStarAction (ofZeroAtInfty (Multiplicative ℤ) ℝ)) := by
  let _ : MulAction (Multiplicative ℤ) ℝ := intTranslationMulAction
  let _ : ProperSMul (Multiplicative ℤ) ℝ := properSMul_intTranslation
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, intTranslationMulAction,
    properSMul_intTranslation, DoubleCentralizer.coeHom,
    fun _ _ ↦ rfl, fun g f p ↦ by
      change ofZeroAtInfty (Multiplicative ℤ) ℝ g f * p =
        ofZeroAtInfty (Multiplicative ℤ) ℝ g
          (f * ofZeroAtInfty (Multiplicative ℤ) ℝ g⁻¹ p)
      rw [map_mul, ← CStarAction.mul_apply, mul_inv_cancel, CStarAction.one_apply],
    fun f p ↦ mul_comm f p, ?_⟩
  rw [Metric.dense_iff]
  intro f ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨K, hKcomp, hKsub⟩ := Filter.mem_cocompact.mp
    ((Metric.tendsto_nhds.mp (zero_at_infty f) (ε / 2) hε2).mono
      fun x hx ↦ by simpa [dist_eq_norm] using hx)
  obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall 0
  let R0 : ℝ := max R 0
  let bumpFun : ℝ → ℂ := fun x ↦
    ((max (0 : ℝ) (min 1 (R0 + 1 - |x|)) : ℝ) : ℂ)
  have hbump_cont : Continuous bumpFun :=
    Complex.continuous_ofReal.comp
      (continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs)))
  have hbump_zero : Filter.Tendsto bumpFun (Filter.cocompact ℝ) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    refine Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 (R0 + 1), isCompact_closedBall _ _, ?_⟩
    intro x hx
    have hgt : R0 + 1 < |x| := by
      have hx' : ¬ |x| ≤ R0 + 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
      linarith
    have hle0 : R0 + 1 - |x| ≤ 0 := by linarith
    have hmin : min (1 : ℝ) (R0 + 1 - |x|) = R0 + 1 - |x| := min_eq_right (by linarith)
    change (0 : ℂ) = bumpFun x
    simp [bumpFun, hmin, max_eq_left hle0]
  let bump : C₀(ℝ, ℂ) := ⟨⟨bumpFun, hbump_cont⟩, hbump_zero⟩
  refine ⟨bump * f, ?_, Submodule.subset_span ⟨bump, f, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hpt : ∀ x : ℝ, ‖(bump * f - f) x‖ ≤ ε / 2 := fun x ↦ by
    change ‖bumpFun x * f x - f x‖ ≤ ε / 2
    rw [← sub_one_mul, norm_mul]
    by_cases hx : |x| ≤ R0
    · have h1 : min (1 : ℝ) (R0 + 1 - |x|) = 1 := min_eq_left (by linarith)
      have hb1 : bumpFun x = 1 := by simp [bumpFun, h1]
      rw [hb1, sub_self, norm_zero, zero_mul]
      exact hε2.le
    · have hxK : x ∉ K := fun hmem ↦ by
        have hle : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hmem
        exact hx (hle.trans (le_max_left R 0))
      have hfx : ‖f x‖ ≤ ε / 2 := (hKsub hxK).le
      let t : ℝ := max (0 : ℝ) (min 1 (R0 + 1 - |x|))
      have ht0 : 0 ≤ t := le_max_left _ _
      have ht1 : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hnorm_sub : ‖bumpFun x - 1‖ ≤ 1 := by
        have hEq : bumpFun x - 1 = ((t - 1 : ℝ) : ℂ) := by simp [bumpFun, t]
        rw [hEq, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      exact (mul_le_mul_of_nonneg_right hnorm_sub (norm_nonneg _)).trans (by linarith)
  exact ((ZeroAtInftyContinuousMap.norm_le hε2.le).mpr hpt).trans_lt (half_lt_self hε)

/-- Unmarked positive witness (under standard Lean axioms): `PUnitComplex.{u}` is a proper
`PUnit.{u + 1}`-`C*`-algebra (`PaperLib.BaumConnes.IsProperGCStarAlgebra`), witnessed by
`X = PUnit.{u + 1}`. -/
theorem isProperGCStarAlgebra_punitComplex_punit_pureZFC :
    IsProperGCStarAlgebra PUnit.{u + 1}
      (GradedCStarAction.trivial PUnit.{u + 1} PUnitComplex.{u}) := by
  let _ : MulAction PUnit.{u + 1} PUnit.{u + 1} := punitTrivialMulAction PUnit.{u + 1}
  let _ : ProperSMul PUnit.{u + 1} PUnit.{u + 1} := properSMul_punit.{u}
  let θ₀ : C₀(PUnit.{u + 1}, ℂ) →⋆ₙₐ[ℂ] PUnitComplex.{u} :=
    { toFun := fun f ↦ ULift.up (f PUnit.unit)
      map_smul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  let θ : C₀(PUnit.{u + 1}, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, PUnitComplex.{u}) := DoubleCentralizer.coeHom.comp θ₀
  refine ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance,
    punitTrivialMulAction PUnit.{u + 1}, properSMul_punit.{u}, θ, fun _ _ ↦ rfl, fun g f p ↦ by
      simp only [GradedCStarAction.trivial_toCStarAction, CStarAction.trivial_apply]
      change θ₀ (ofZeroAtInfty PUnit.{u + 1} PUnit.{u + 1} g f) * p = θ₀ f * p
      exact congrArg (· * p)
        (ULift.ext (ofZeroAtInfty_apply_apply g f PUnit.unit)),
    fun f p ↦ ULift.ext (mul_comm (f PUnit.unit) p.down), ?_⟩
  let c1 : C₀(PUnit.{u + 1}, ℂ) := ⟨⟨fun _ ↦ (1 : ℂ), continuous_const⟩, by
    rw [Filter.cocompact_eq_bot]; exact Filter.tendsto_bot⟩
  have htop : (Submodule.span ℂ { q : PUnitComplex.{u} |
      ∃ (f : C₀(PUnit.{u + 1}, ℂ)) (p : PUnitComplex.{u}), q = (θ f).fst p } :
      Set PUnitComplex.{u}) = Set.univ := by
    ext q
    refine ⟨fun _ ↦ trivial, fun _ ↦ Submodule.subset_span ⟨c1, q, ?_⟩⟩
    exact ULift.ext (one_mul q.down).symm
  rw [htop]
  exact dense_univ

/-- Unmarked sharpness witness (under standard Lean axioms): `PUnitComplex.{0}` with the trivial
`ℤ`-action is **not** a proper `ℤ`-`C*`-algebra (unlike compact groups, an infinite discrete group
cannot act properly on the character space of `ℂ`). This rules out trivial `P = ℂ` witnesses in
`HasDiracDualDiracFactorization (Multiplicative ℤ)`. -/
theorem not_isProperGCStarAlgebra_trivial_punitComplex_int_pureZFC :
    ¬ IsProperGCStarAlgebra (Multiplicative ℤ)
        (GradedCStarAction.trivial (Multiplicative ℤ) PUnitComplex.{0}) := by
  rintro ⟨X, _, _, _, _, hprop, θ, -, heq, -, hdense⟩
  have hne_zero : ∃ f : C₀(X, ℂ), θ f ≠ 0 := by
    by_contra hall
    push Not at hall
    have hspan : (Submodule.span ℂ { q : PUnitComplex.{0} |
        ∃ (f : C₀(X, ℂ)) (p : PUnitComplex.{0}), q = (θ f).fst p } :
        Set PUnitComplex.{0}) ⊆ {0} := by
      intro q hq
      have hsub : { r : PUnitComplex.{0} |
          ∃ (f : C₀(X, ℂ)) (p : PUnitComplex.{0}), r = (θ f).fst p } ⊆
          ((⊥ : Submodule ℂ PUnitComplex.{0}) : Set PUnitComplex.{0}) := by
        rintro _ ⟨f, p, rfl⟩
        simp [hall f]
      exact (Submodule.span_le.mpr hsub) hq
    have hcl : closure (Submodule.span ℂ { q : PUnitComplex.{0} |
        ∃ (f : C₀(X, ℂ)) (p : PUnitComplex.{0}), q = (θ f).fst p } :
        Set PUnitComplex.{0}) ⊆ {0} :=
      (closure_minimal hspan isClosed_singleton)
    have h1 : (ULift.up (1 : ℂ) : PUnitComplex.{0}) ∈ ({0} : Set PUnitComplex.{0}) :=
      hcl (hdense (ULift.up (1 : ℂ)))
    exact one_ne_zero (congrArg ULift.down h1)
  obtain ⟨f₀, hf₀⟩ := hne_zero
  have hpos : 0 < ‖θ f₀‖ := norm_pos_iff.mpr hf₀
  have hnorm_le : ∀ g : C₀(X, ℂ), ‖θ g‖ ≤ ‖g‖ := fun g ↦ NonUnitalStarAlgHom.norm_apply_le θ g
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖f₀‖ / ‖θ f₀‖)
  have hN_pos : 0 < N := by
    have h0 : (0 : ℝ) ≤ 2 * ‖f₀‖ / ‖θ f₀‖ := by positivity
    exact_mod_cast h0.trans_lt hN
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hε : 0 < ‖θ f₀‖ / 2 := half_pos hpos
  have hev : ∀ᶠ x in Filter.cocompact X, ‖f₀ x‖ < ‖θ f₀‖ / 2 :=
    (Metric.tendsto_nhds.mp (zero_at_infty f₀) (‖θ f₀‖ / 2) hε).mono
      fun x hx ↦ by simpa [dist_eq_norm] using hx
  obtain ⟨K, hKcomp, hKsub⟩ := Filter.mem_cocompact.mp hev
  have hfin_set : Set.Finite { g : Multiplicative ℤ | (((g • ·) '' K) ∩ K).Nonempty } :=
    (ProperSMul.isCompact_setOfPred_inter_nonempty hKcomp hKcomp).finite_of_discrete
  have hex_seq : ∀ m : ℕ, ∃ g : Fin m → Multiplicative ℤ,
      ∀ i j : Fin m, i ≠ j → Disjoint ((g i • ·) '' K) ((g j • ·) '' K) := by
    intro m
    induction m with
    | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      obtain ⟨g, hg⟩ := ih
      let bad : Set (Multiplicative ℤ) :=
        ⋃ i : Fin k, (fun h ↦ g i * h) ''
          { h : Multiplicative ℤ | (((h • ·) '' K) ∩ K).Nonempty }
      have hbad_fin : bad.Finite :=
        Set.finite_iUnion fun i ↦ hfin_set.image (fun h ↦ g i * h)
      obtain ⟨gn, -, hgn⟩ :=
        ((Set.infinite_univ (α := Multiplicative ℤ)).sdiff hbad_fin).nonempty
      refine ⟨Fin.snoc g gn, fun i j ↦ ?_⟩
      have hpair : ∀ a : Fin k, Disjoint ((g a • ·) '' K) ((gn • ·) '' K) := fun a ↦ by
        rw [Set.disjoint_iff_inter_eq_empty]
        by_contra hne
        obtain ⟨y, ⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have hmem : (g a)⁻¹ * gn ∈ { h : Multiplicative ℤ | (((h • ·) '' K) ∩ K).Nonempty } := by
          refine ⟨x₁, ⟨x₂, hx₂, ?_⟩, hx₁⟩
          dsimp only at hy₁ hy₂ ⊢
          rw [mul_smul, hy₂, ← hy₁, inv_smul_smul]
        exact hgn (Set.mem_iUnion.mpr ⟨a, (g a)⁻¹ * gn, hmem, mul_inv_cancel_left _ _⟩)
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · intro hij; exact (hij rfl).elim
      · intro _; simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact (hpair j').symm
      · intro _; simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact hpair i'
      · intro hij; simp only [Fin.snoc_castSucc]
        exact hg i' j' (fun h ↦ hij (congrArg Fin.castSucc h))
  obtain ⟨g, hg⟩ := hex_seq N
  let avg : C₀(X, ℂ) :=
    ((N : ℂ)⁻¹) • ∑ i : Fin N, ofZeroAtInfty (Multiplicative ℤ) X (g i) f₀
  have hθ_eq : θ avg = θ f₀ := by
    have hterm : ∀ i : Fin N,
        θ (ofZeroAtInfty (Multiplicative ℤ) X (g i) f₀) = θ f₀ := fun i ↦
      DoubleCentralizer.ext_fst fun q ↦ by
        simpa [GradedCStarAction.trivial_toCStarAction] using heq (g i) f₀ q
    simp only [avg, map_smul, map_sum, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne'),
      one_smul]
  have havg_lt : ‖avg‖ < ‖θ f₀‖ := by
    have hpt : ∀ x : X, ‖avg x‖ ≤ ‖f₀‖ / N + ‖θ f₀‖ / 2 := fun x ↦ by
      have havg_x : avg x = (N : ℂ)⁻¹ * ∑ i : Fin N, f₀ ((g i)⁻¹ • x) := by
        simp [avg, ofZeroAtInfty_apply_apply]
      rw [havg_x, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum : ‖∑ i : Fin N, f₀ ((g i)⁻¹ • x)‖ ≤ ‖f₀‖ + N * (‖θ f₀‖ / 2) := by
        by_cases hex : ∃ i₀ : Fin N, x ∈ (g i₀ • ·) '' K
        · obtain ⟨i₀, hi₀⟩ := hex
          have hother : ∀ i : Fin N, i ≠ i₀ → ‖f₀ ((g i)⁻¹ • x)‖ ≤ ‖θ f₀‖ / 2 := fun i hne ↦ by
            have hnot : (g i)⁻¹ • x ∉ K := fun hK ↦
              Set.disjoint_left.mp (hg i i₀ hne) ⟨(g i)⁻¹ • x, hK, smul_inv_smul _ _⟩ hi₀
            exact (hKsub hnot).le
          calc ‖∑ i : Fin N, f₀ ((g i)⁻¹ • x)‖
              ≤ ∑ i : Fin N, ‖f₀ ((g i)⁻¹ • x)‖ := norm_sum_le _ _
            _ = ‖f₀ ((g i₀)⁻¹ • x)‖ +
                ∑ i ∈ Finset.univ.erase i₀, ‖f₀ ((g i)⁻¹ • x)‖ :=
                (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
            _ ≤ ‖f₀‖ + ∑ _i ∈ Finset.univ.erase i₀, (‖θ f₀‖ / 2) := by
                refine add_le_add (ZeroAtInftyContinuousMap.norm_coe_le_norm f₀ _)
                  (Finset.sum_le_sum fun i hi ↦ hother i (Finset.ne_of_mem_erase hi))
            _ ≤ ‖f₀‖ + N * (‖θ f₀‖ / 2) := by
                simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hle : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
                nlinarith
        · push Not at hex
          calc ‖∑ i : Fin N, f₀ ((g i)⁻¹ • x)‖
              ≤ ∑ i : Fin N, ‖f₀ ((g i)⁻¹ • x)‖ := norm_sum_le _ _
            _ ≤ ∑ _i : Fin N, (‖θ f₀‖ / 2) := Finset.sum_le_sum fun i _ ↦ by
                have hnot : (g i)⁻¹ • x ∉ K := fun hK ↦
                  hex i ⟨(g i)⁻¹ • x, hK, smul_inv_smul _ _⟩
                exact (hKsub hnot).le
            _ = N * (‖θ f₀‖ / 2) := by simp
            _ ≤ ‖f₀‖ + N * (‖θ f₀‖ / 2) := le_add_of_nonneg_left (norm_nonneg f₀)
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, f₀ ((g i)⁻¹ • x)‖
          ≤ (N : ℝ)⁻¹ * (‖f₀‖ + N * (‖θ f₀‖ / 2)) := by gcongr
        _ = ‖f₀‖ / N + ‖θ f₀‖ / 2 := by field_simp
    have hnorm_le_bound : ‖avg‖ ≤ ‖f₀‖ / N + ‖θ f₀‖ / 2 :=
      (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr hpt
    have hfrac : ‖f₀‖ / N < ‖θ f₀‖ / 2 := by
      rw [div_lt_iff₀ hN_real]
      have h1 := (div_lt_iff₀ hpos).mp hN
      linarith
    linarith
  have hcontr : ‖θ f₀‖ ≤ ‖avg‖ := hθ_eq ▸ hnorm_le avg
  linarith

/-- Unmarked base-case witnesses for Baum--Connes assembly (under standard Lean axioms):
1. Trivial group `PUnit`: $\underline{E}\{1\} = \{*\}$, a-T-menable, proper `PUnit`-`C*`-algebra
   `PUnitComplex`, and both $C^*_r(\{1\})$ and $\mathbb{C}[\{1\}]$ have no nontrivial idempotents
   under standard Lean axioms.
2. Infinite cyclic group $\mathbb{Z}$: $\underline{E}\mathbb{Z} = \mathbb{R}$, both a-T-menable
   and word-hyperbolic, with proper `ℤ`-`C*`-algebra `C₀(ℝ, ℂ)` (while trivial `ℂ` is NOT proper).
3. Real line $\mathbb{R}$ and $\mathrm{GL}_2(\mathbb{R})$: almost-connected real Lie and reductive
   local-field linear group witnesses. -/
theorem baumConnes_base_witnesses_pureZFC :
    IsProperClassifyingGSpace PUnit PUnit ∧
    IsATMenablyProper PUnit ∧
    IsProperGCStarAlgebra PUnit.{1} (GradedCStarAction.trivial PUnit.{1} PUnitComplex.{0}) ∧
    HasNoNontrivialIdempotents (ReducedGroupCStar PUnit) ∧
    HasNoNontrivialIdempotents (MonoidAlgebra ℂ PUnit) ∧
    @IsProperClassifyingGSpace (Multiplicative ℤ) ℝ _ _ _ intTranslationMulAction ∧
    IsATMenablyProper (Multiplicative ℤ) ∧
    IsWordHyperbolicGroup (Multiplicative ℤ) ∧
    IsAlmostConnectedRealLieGroup (Multiplicative ℝ) ∧
    IsReductiveLocalFieldGroup (Matrix.GeneralLinearGroup (Fin 2) ℝ) :=
  ⟨isProperClassifyingGSpace_punit_of_compactSpace PUnit,
   isATMenablyProper_of_compactSpace PUnit,
   isProperGCStarAlgebra_punitComplex_punit_pureZFC,
   hasNoNontrivialIdempotents_reducedGroupCStar_punit,
   hasNoNontrivialIdempotents_groupRing_punit,
   isProperClassifyingGSpace_real_int,
   isATMenablyProper_multiplicative_int,
   isWordHyperbolicGroup_multiplicative_int,
   isAlmostConnectedRealLieGroup_multiplicative_real,
   isReductiveLocalFieldGroup_gl ℝ 2⟩

/-- Unmarked hypothesis-sharpness counterexample for the torsion-free assumption in
Kadison--Kaplansky (under standard Lean axioms): `Multiplicative (ZMod 2)` is finite (hence both
a-T-menable and word-hyperbolic), yet both $C^*_r(\mathbb{Z}/2\mathbb{Z})$ and
$\mathbb{C}[\mathbb{Z}/2\mathbb{Z}]$ contain the nontrivial projection
$p = \frac{1}{2}(1 + \lambda_1)$ of trace $\frac{1}{2} \notin \mathbb{Z}$. -/
theorem sharpness_torsion_kadison_kaplansky_zmod_two_pureZFC :
    IsATMenablyProper (Multiplicative (ZMod 2)) ∧
    IsWordHyperbolicGroup (Multiplicative (ZMod 2)) ∧
    ¬ HasNoNontrivialIdempotents (ReducedGroupCStar (Multiplicative (ZMod 2))) ∧
    ¬ HasNoNontrivialIdempotents (MonoidAlgebra ℂ (Multiplicative (ZMod 2))) ∧
    canonicalGroupTrace (Multiplicative (ZMod 2)) zmodTwoHalfProj = (2 : ℂ)⁻¹ :=
  ⟨isATMenablyProper_of_compactSpace (Multiplicative (ZMod 2)),
   isWordHyperbolicGroup_of_finite (Multiplicative (ZMod 2)),
   not_hasNoNontrivialIdempotents_reducedGroupCStar_zmod_two,
   not_hasNoNontrivialIdempotents_groupRing_zmod_two,
   canonicalGroupTrace_zmodTwoHalfProj⟩

/-- Unmarked hypothesis-sharpness witnesses separating the Baum--Connes group classes and proper
$G$-$C^*$-algebras (under standard Lean axioms): $\ell^2(\mathbb{N}, \mathbb{R})$ is neither
a-T-menable nor reductive local-field linear, discrete $\mathrm{SL}_3(\mathbb{Z})$ is not a
reductive local-field linear group, $\mathbb{Q}$ is not word-hyperbolic, discrete $\mathbb{Z}$ is
not an almost-connected real Lie group, and trivial $\mathbb{C}$ is not a proper
$\mathbb{Z}$-$C^*$-algebra. -/
theorem sharpness_baumConnes_group_classes_pureZFC :
    ¬ IsATMenablyProper (Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
    ¬ IsReductiveLocalFieldGroup (Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
    ¬ IsReductiveLocalFieldGroup (Matrix.SpecialLinearGroup (Fin 3) ℤ) ∧
    ¬ IsWordHyperbolicGroup (Multiplicative ℚ) ∧
    ¬ IsAlmostConnectedRealLieGroup (Multiplicative ℤ) ∧
    ¬ IsProperGCStarAlgebra (Multiplicative ℤ)
        (GradedCStarAction.trivial (Multiplicative ℤ) PUnitComplex.{0}) :=
  ⟨not_isATMenablyProper_multiplicative_ell2_real,
   not_isReductiveLocalFieldGroup_multiplicative_ell2_real,
   not_isReductiveLocalFieldGroup_sl3_int,
   not_isWordHyperbolicGroup_multiplicative_rat,
   not_isAlmostConnectedRealLieGroup_multiplicative_int,
   not_isProperGCStarAlgebra_trivial_punitComplex_int_pureZFC⟩

/-- Universe-polymorphic (`Type u`) non-degenerate joint-hypothesis witness under standard Lean
axioms: the infinite discrete group `ULift.{u} (Multiplicative ℤ)` simultaneously satisfies all
hypotheses of `higson_kasparov_baum_connes.{u}` and `lafforgue_baum_connes_hyperbolic.{u}`. -/
example :
    ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G) (_ : DiscreteTopology G)
      (_ : IsTopologicalGroup G) (_ : LocallyCompactSpace G) (_ : T2Space G)
      (_ : SecondCountableTopology G),
      Nontrivial G ∧ IsATMenablyProper G ∧ IsWordHyperbolicGroup G := by
  let G := ULift.{u} (Multiplicative ℤ)
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : Countable G := Function.Injective.countable (f := ULift.down) ULift.down_injective
  have : SecondCountableTopology G := secondCountableTopology_of_countable_discrete G
  have hNontriv : Nontrivial G :=
    ⟨⟨ULift.up (Multiplicative.ofAdd (0 : ℤ)), ULift.up (Multiplicative.ofAdd (1 : ℤ)),
      fun h ↦ zero_ne_one (congrArg (fun x : G ↦ Multiplicative.toAdd x.down) h)⟩⟩
  have hATM : IsATMenablyProper G := by
    obtain ⟨H, _, _, _, _, π, b, hcont, hcoc, hcomp⟩ :=
      (isATMenablyProper_iff _).mp isATMenablyProper_multiplicative_int
    let eDown : G ≃* Multiplicative ℤ := MulEquiv.ulift (α := Multiplicative ℤ)
    refine (isATMenablyProper_iff G).mpr
      ⟨H, inferInstance, inferInstance, inferInstance, inferInstance,
      π.comp eDown.toMonoidHom, fun g ↦ b g.down,
      hcont.comp ((continuous_of_discreteTopology (f := ULift.down)).prodMap continuous_id),
      fun g k ↦ hcoc g.down k.down, fun R ↦ ?_⟩
    have hset : {g : G | ‖b g.down‖ ≤ R} = ULift.up '' {z : Multiplicative ℤ | ‖b z‖ ≤ R} := by
      ext g
      constructor
      · intro hg; exact ⟨g.down, hg, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact hz
    rw [hset]
    exact (hcomp R).image continuous_of_discreteTopology
  have hHyp : IsWordHyperbolicGroup G := by
    obtain ⟨_, S, hS, hGromov⟩ :=
      (isWordHyperbolicGroup_iff _).mp isWordHyperbolicGroup_multiplicative_int
    let e : Multiplicative ℤ ≃* G := (MulEquiv.ulift (α := Multiplicative ℤ)).symm
    have hS' : Group.IsFiniteSymmGenSet (e '' S) := by
      refine ⟨hS.1.image e, ⟨1, hS.2.1, map_one e⟩, ?_, ?_⟩
      · ext x
        simp only [Set.mem_inv, Set.mem_image]
        constructor
        · rintro ⟨s, hs, hEq⟩
          refine ⟨s⁻¹, ?_, by rw [map_inv, hEq, inv_inv]⟩
          rw [← hS.2.2.1] at hs
          simpa using hs
        · rintro ⟨s, hs, rfl⟩
          refine ⟨s⁻¹, ?_, by rw [map_inv]⟩
          rw [← hS.2.2.1]
          simpa using hs
      · rw [Subgroup.eq_top_iff']
        intro x
        have hx : e.symm x ∈ Subgroup.closure S := by
          rw [hS.2.2.2]; trivial
        have hmap : e (e.symm x) ∈ Subgroup.map e.toMonoidHom (Subgroup.closure S) :=
          ⟨e.symm x, hx, rfl⟩
        rw [MonoidHom.map_closure, MulEquiv.apply_symm_apply] at hmap
        exact hmap
    have hball : ∀ (n : ℕ) (x : Multiplicative ℤ),
        e x ∈ Group.cayleyBall (e '' S) n ↔ x ∈ Group.cayleyBall S n := by
      intro n
      induction n with
      | zero =>
        intro x
        simp only [Group.cayleyBall_zero, Set.mem_singleton_iff]
        exact ⟨fun h ↦ e.injective (h.trans (map_one e).symm), fun h ↦ h ▸ map_one e⟩
      | succ n ih =>
        intro x
        simp only [Group.cayleyBall_succ, Set.mem_mul, Set.mem_image]
        constructor
        · rintro ⟨a, ha, b, ⟨s, hs, rfl⟩, hEq⟩
          refine ⟨e.symm a, (ih (e.symm a)).mp (by simpa using ha), s, hs, ?_⟩
          apply e.injective
          rw [map_mul, MulEquiv.apply_symm_apply, hEq]
        · rintro ⟨a, ha, s, hs, rfl⟩
          exact ⟨e a, (ih a).mpr ha, e s, ⟨s, hs, rfl⟩, (map_mul e a s).symm⟩
    have hlen : ∀ x : Multiplicative ℤ,
        Group.cayleyWordLength (e '' S) (e x) = Group.cayleyWordLength S x := by
      intro x
      rw [Group.cayleyWordLength_def, Group.cayleyWordLength_def]
      congr 1
      ext n
      exact hball n x
    have hdist : ∀ x y : G,
        @dist G hS'.wordMetricSpace.toDist x y =
          @dist (Multiplicative ℤ) hS.wordMetricSpace.toDist (e.symm x) (e.symm y) := by
      intro x y
      change (Group.cayleyWordDist (e '' S) x y : ℝ) =
        (Group.cayleyWordDist S (e.symm x) (e.symm y) : ℝ)
      rw [Group.cayleyWordDist_def, Group.cayleyWordDist_def]
      have harg : (e.symm x)⁻¹ * e.symm y = e.symm (x⁻¹ * y) := by rw [map_mul, map_inv]
      rw [harg, ← hlen (e.symm (x⁻¹ * y)), MulEquiv.apply_symm_apply]
    refine (isWordHyperbolicGroup_iff G).mpr ⟨hS'.fg, e '' S, hS', ?_⟩
    obtain ⟨δ, hδ⟩ := hGromov
    have ⟨hδ0, h4⟩ := (@Metric.isGromovHyperbolicWith_iff_four_point δ (Multiplicative ℤ)
      hS.wordMetricSpace.toPseudoMetricSpace).mp hδ
    have hHypG : @Metric.IsGromovHyperbolicWith δ G hS'.wordMetricSpace.toPseudoMetricSpace :=
      (@Metric.isGromovHyperbolicWith_iff_four_point δ G
        hS'.wordMetricSpace.toPseudoMetricSpace).mpr
        ⟨hδ0, fun x y z w ↦ by
          simpa only [hdist] using h4 (e.symm x) (e.symm y) (e.symm z) (e.symm w)⟩
    exact @Metric.IsGromovHyperbolicWith.isGromovHyperbolic δ G
      hS'.wordMetricSpace.toPseudoMetricSpace hHypG
  exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hNontriv, hATM, hHyp⟩

end StandardAxiomsWitnesses

end PaperLib.BaumConnes
