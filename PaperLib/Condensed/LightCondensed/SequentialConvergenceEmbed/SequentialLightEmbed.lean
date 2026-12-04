/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Condensed.Light.AB

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Denumerable
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.PiProd
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Limits.Shapes.SequentialProduct
import Mathlib.CategoryTheory.Sites.Coherent.SequentialLimit
import Mathlib.Condensed.Light.EffectiveEpi
import Mathlib.Topology.Category.LightProfinite.EffectiveEpi
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Sequences

/-!
# Light Condensed Sequential Embeddings and Countable Product Exactness

This module develops three foundational properties of the category `LightCondSet.{u}` of light
condensed sets at an arbitrary universe level `u`, working entirely under standard Lean axioms:

1. **The convergent-sequence probe `ℕ_∞` at arbitrary universe level `u`**:
   We construct the universe-polymorphic light profinite set
   `natUnionInfty.{u} : LightProfinite.{u}` modeled on `ULift.{u} (OnePoint ℕ)`, prove its
   identification `natUnionInftyIso : natUnionInfty.{0} ≅ LightProfinite.NatUnionInfty`, and
   establish the natural equivalence `onePointNatConvergentSequenceProbe` identifying continuous
   maps `C(OnePoint ℕ, X)` into an arbitrary topological space `X` with pairs `(u, x)` consisting
   of a sequence `u : ℕ → X` and a limit `x : X` with `Filter.Tendsto u Filter.atTop (𝓝 x)`.
   We derive the corresponding light condensed evaluation equivalence on `X.toLightCondSet` and
   the simplified Hausdorff (`T2Space`) equivalence dropping the unique limit.

2. **Universe-polymorphic fully faithful embedding of sequential spaces**:
   Mathlib's `LightCondSet.fullyFaithfulSequentialToLightCondSet` is restricted to universe `0`
   because `LightProfinite.NatUnionInfty` lives in `LightProfinite.{0}`. Using
   `natUnionInfty.{u}` and the unit of `LightCondSet.topCatAdjunction`, we prove that the counit
   `lightCondSetToTopCat.obj X.toLightCondSet ⟶ X` is a homeomorphism for every sequential space
   `X : TopCat.{u}` (`sequentialSpaceCounitHomeo`), that `LightCondSet.sequentialAdjunction.{u}`
   has an isomorphism counit (`sequentialSpace_counit_isIso`), and that
   `LightCondSet.sequentialToLightCondSet.{u}` is fully faithful at all universes `u`
   (`sequentialSpaceLightYonedaFullyFaithful`). We deduce full faithfulness on first-countable,
   Fréchet–Urysohn, and `T1Space` sequential spaces, together with a morphism equivalence
   `C(X, Y) ≃ (X.toLightCondSet ⟶ Y.toLightCondSet)` for sequential `X` and arbitrary `Y`.

3. **Exactness of countable products of epimorphisms in `LightCondSet.{u}`**:
   We show that epimorphisms and effective epimorphisms coincide in `LightCondSet.{u}`
   (`lightCondensed_effectiveEpi_iff_epi`) and match locally surjective morphisms on
   `LightProfinite.{u}` (`lightCondensed_effectiveEpi_iff_locallySurjective`), that binary
   products preserve epimorphisms in `LightCondSet.{u}`, and that sequential inverse limits of
   epimorphisms have epimorphic projections (`lightCondensed_sequentialLimit_epi`). Combining this
   with the sequential-product tower `CategoryTheory.Limits.SequentialProduct`, we prove that
   countable products of epimorphisms (and effective epimorphisms) in `LightCondSet.{u}` are
   epimorphisms (and effective epimorphisms) (`lightCondensed_countableProduct_exact`), deduce
   the `Countable`-index version, the `lim`-preservation statement, and the `LightCondMod` /
   `LightCondAb` countable `AB4*` corollaries, along with concrete non-vacuity witnesses.

## References

* [P. Scholze, *Lectures on Condensed Mathematics*][scholze2019condensed] (2019),
  Lecture I, https://www.math.uni-bonn.de/people/scholze/Condensed.pdf.
* [R. Engelking, *General Topology*][engelking1989] (1989), 2nd ed., Heldermann Verlag, Berlin,
  Ch. 4, ISBN 3-88538-006-4, MR1039321.
-/

public section

universe u v

open CategoryTheory Limits Opposite Filter Topology TopologicalSpace

namespace PaperLib.Condensed.QcqsSequentialPyknotic

/-! ## Section 1: The Universe-Polymorphic Convergent-Sequence Probe `ℕ_∞` -/

/-- The one-point compactification of `ℕ` lifted to universe `u` as a light profinite set. -/
@[expose]
def natUnionInfty : LightProfinite.{u} :=
  have : CompactSpace (ULift.{u} (OnePoint ℕ)) := Homeomorph.ulift.{u, 0}.symm.compactSpace
  have : T2Space (ULift.{u} (OnePoint ℕ)) := Homeomorph.ulift.{u, 0}.symm.t2Space
  have : TotallyDisconnectedSpace (ULift.{u} (OnePoint ℕ)) :=
    Homeomorph.ulift.{u, 0}.symm.totallyDisconnectedSpace
  have : SecondCountableTopology (ULift.{u} (OnePoint ℕ)) :=
    Homeomorph.ulift.{u, 0}.isInducing.secondCountableTopology
  LightProfinite.of (ULift.{u} (OnePoint ℕ))

/-- The canonical homeomorphism between `natUnionInfty.{u}` and `OnePoint ℕ`. -/
@[expose]
def natUnionInftyHomeo : natUnionInfty.{u} ≃ₜ OnePoint ℕ :=
  Homeomorph.ulift.{u, 0}

/-- The point corresponding to `n : ℕ` in `natUnionInfty.{u}`. -/
@[expose]
def natUnionInftyPt (n : ℕ) : natUnionInfty.{u} :=
  ULift.up (n : OnePoint ℕ)

/-- The point at infinity in `natUnionInfty.{u}`. -/
@[expose]
def natUnionInftyInfty : natUnionInfty.{u} :=
  ULift.up (OnePoint.infty : OnePoint ℕ)

@[simp]
theorem natUnionInftyHomeo_pt (n : ℕ) :
    natUnionInftyHomeo (natUnionInftyPt.{u} n) = (n : OnePoint ℕ) :=
  rfl

@[simp]
theorem natUnionInftyHomeo_infty :
    natUnionInftyHomeo natUnionInftyInfty.{u} = (OnePoint.infty : OnePoint ℕ) :=
  rfl

@[simp]
theorem natUnionInftyHomeo_symm_coe (n : ℕ) :
    natUnionInftyHomeo.symm (n : OnePoint ℕ) = natUnionInftyPt.{u} n :=
  rfl

@[simp]
theorem natUnionInftyHomeo_symm_infty :
    natUnionInftyHomeo.symm (OnePoint.infty : OnePoint ℕ) = natUnionInftyInfty.{u} :=
  rfl

/-- At universe `0`, `natUnionInfty.{0}` is isomorphic in `LightProfinite.{0}` to Mathlib's
`LightProfinite.NatUnionInfty`. -/
def natUnionInftyIso : natUnionInfty.{0} ≅ LightProfinite.NatUnionInfty where
  hom := ConcreteCategory.ofHom ⟨natUnionInftyHomeo.{0}, natUnionInftyHomeo.{0}.continuous⟩
  inv := ConcreteCategory.ofHom
    ⟨natUnionInftyHomeo.{0}.symm, natUnionInftyHomeo.{0}.symm.continuous⟩
  hom_inv_id := by
    ext x
    exact natUnionInftyHomeo.{0}.symm_apply_apply x
  inv_hom_id := by
    ext x
    exact natUnionInftyHomeo.{0}.apply_symm_apply x

@[simp]
theorem natUnionInftyIso_hom_pt (n : ℕ) :
    natUnionInftyIso.hom (natUnionInftyPt.{0} n) = (n : OnePoint ℕ) := by
  rfl

@[simp]
theorem natUnionInftyIso_hom_infty :
    natUnionInftyIso.hom natUnionInftyInfty.{0} = (OnePoint.infty : OnePoint ℕ) := by
  rfl

@[simp]
theorem natUnionInftyIso_inv_coe (n : ℕ) :
    natUnionInftyIso.inv (n : OnePoint ℕ) = natUnionInftyPt.{0} n := by
  rfl

@[simp]
theorem natUnionInftyIso_inv_infty :
    natUnionInftyIso.inv (OnePoint.infty : OnePoint ℕ) = natUnionInftyInfty.{0} := by
  rfl

/-- For any topological space `X` (not necessarily Hausdorff), continuous maps `OnePoint ℕ → X`
correspond canonically to pairs `(u, x)` consisting of a sequence `u : ℕ → X` and a limit point
`x : X` with `Tendsto u atTop (𝓝 x)`. -/
def onePointNatConvergentSequenceProbe (X : Type u) [TopologicalSpace X] :
    C(OnePoint ℕ, X) ≃ { p : (ℕ → X) × X // Tendsto p.1 atTop (𝓝 p.2) } where
  toFun f :=
    ⟨(fun n : ℕ ↦ f n, f OnePoint.infty),
      (OnePoint.continuous_iff_from_nat f).mp f.continuous⟩
  invFun p := OnePoint.continuousMapMkNat p.1.1 p.1.2 p.2
  left_inv f := by
    ext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe n => rfl
  right_inv p := by
    ext
    · rfl
    · rfl

@[simp]
theorem onePointNat_convergentSequence_probe_apply_fst {X : Type u} [TopologicalSpace X]
    (f : C(OnePoint ℕ, X)) (n : ℕ) :
    (onePointNatConvergentSequenceProbe X f).1.1 n = f n := by
  rfl

@[simp]
theorem onePointNat_convergentSequence_probe_apply_snd {X : Type u} [TopologicalSpace X]
    (f : C(OnePoint ℕ, X)) :
    (onePointNatConvergentSequenceProbe X f).1.2 = f OnePoint.infty := by
  rfl

@[simp]
theorem onePointNat_convergentSequence_probe_symm_coe {X : Type u} [TopologicalSpace X]
    (p : { p : (ℕ → X) × X // Tendsto p.1 atTop (𝓝 p.2) }) (n : ℕ) :
    (onePointNatConvergentSequenceProbe X).symm p n = p.1.1 n := by
  rfl

@[simp]
theorem onePointNat_convergentSequence_probe_symm_infty {X : Type u} [TopologicalSpace X]
    (p : { p : (ℕ → X) × X // Tendsto p.1 atTop (𝓝 p.2) }) :
    (onePointNatConvergentSequenceProbe X).symm p OnePoint.infty = p.1.2 := by
  rfl

/-- Naturality of `onePointNatConvergentSequenceProbe` with respect to continuous maps. -/
theorem onePointNat_convergentSequence_probe_naturality {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y)) (f : C(OnePoint ℕ, X)) :
    (onePointNatConvergentSequenceProbe Y (g.comp f)).1 =
      (g ∘ (onePointNatConvergentSequenceProbe X f).1.1,
        g (onePointNatConvergentSequenceProbe X f).1.2) := by
  rfl

/-- Naturality of the inverse of `onePointNatConvergentSequenceProbe` under continuous maps. -/
theorem onePointNat_convergentSequence_probe_symm_naturality {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y))
    (p : { p : (ℕ → X) × X // Tendsto p.1 atTop (𝓝 p.2) }) :
    g.comp ((onePointNatConvergentSequenceProbe X).symm p) =
      (onePointNatConvergentSequenceProbe Y).symm
        ⟨(g ∘ p.1.1, g p.1.2), (g.continuous.tendsto p.1.2).comp p.2⟩ := by
  ext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe n => rfl

/-- Evaluating the light condensed set `X.toLightCondSet` at `natUnionInfty.{u}` recovers
convergent sequences with chosen limits in `X`. -/
def onePointNatLightCondSetEvalEquiv (X : TopCat.{u}) :
    X.toLightCondSet.obj.obj (op natUnionInfty.{u}) ≃
      { p : (ℕ → X) × X // Tendsto p.1 atTop (𝓝 p.2) } :=
  let toOnePoint : C(natUnionInfty.{u}, OnePoint ℕ) :=
    ⟨natUnionInftyHomeo.{u}, natUnionInftyHomeo.{u}.continuous⟩
  let fromOnePoint : C(OnePoint ℕ, natUnionInfty.{u}) :=
    ⟨natUnionInftyHomeo.{u}.symm, natUnionInftyHomeo.{u}.symm.continuous⟩
  let e : C(natUnionInfty.{u}, X) ≃ C(OnePoint ℕ, X) :=
    { toFun := fun f ↦ f.comp fromOnePoint
      invFun := fun f ↦ f.comp toOnePoint
      left_inv := fun f ↦ by
        ext x
        exact congrArg f (natUnionInftyHomeo.{u}.symm_apply_apply x)
      right_inv := fun f ↦ by
        ext x
        exact congrArg f (natUnionInftyHomeo.{u}.apply_symm_apply x) }
  e.trans (onePointNatConvergentSequenceProbe X)

@[simp]
theorem onePointNat_lightCondSet_eval_equiv_apply_fst (X : TopCat.{u})
    (f : X.toLightCondSet.obj.obj (op natUnionInfty.{u})) (n : ℕ) :
    (onePointNatLightCondSetEvalEquiv X f).1.1 n = f.toFun (natUnionInftyPt n) := by
  rfl

@[simp]
theorem onePointNat_lightCondSet_eval_equiv_apply_snd (X : TopCat.{u})
    (f : X.toLightCondSet.obj.obj (op natUnionInfty.{u})) :
    (onePointNatLightCondSetEvalEquiv X f).1.2 = f.toFun natUnionInftyInfty := by
  rfl

@[simp]
theorem onePointNat_lightCondSet_eval_equiv_symm_pt (X : TopCat.{u})
    (p : { p : (ℕ → X) × X // Tendsto p.1 atTop (𝓝 p.2) }) (n : ℕ) :
    ((onePointNatLightCondSetEvalEquiv X).symm p).toFun (natUnionInftyPt n) = p.1.1 n := by
  rfl

@[simp]
theorem onePointNat_lightCondSet_eval_equiv_symm_infty (X : TopCat.{u})
    (p : { p : (ℕ → X) × X // Tendsto p.1 atTop (𝓝 p.2) }) :
    ((onePointNatLightCondSetEvalEquiv X).symm p).toFun natUnionInftyInfty = p.1.2 := by
  rfl

/-- Naturality of the light condensed `ℕ_∞`-evaluation equivalence under morphisms in `TopCat`. -/
theorem onePointNat_lightCondSet_eval_equiv_naturality {X Y : TopCat.{u}} (g : X ⟶ Y)
    (f : X.toLightCondSet.obj.obj (op natUnionInfty.{u})) :
    (onePointNatLightCondSetEvalEquiv Y
      ((topCatToLightCondSet.map g).hom.app (op natUnionInfty.{u}) f)).1 =
      (g ∘ (onePointNatLightCondSetEvalEquiv X f).1.1,
        g (onePointNatLightCondSetEvalEquiv X f).1.2) := by
  rfl

/-- In a Hausdorff space, two continuous maps `OnePoint ℕ → X` that agree on `ℕ` are equal. -/
theorem onePointNat_ext_of_t2 {X : Type u} [TopologicalSpace X] [T2Space X]
    {f g : C(OnePoint ℕ, X)} (h : ∀ n : ℕ, f n = g n) : f = g := by
  ext x
  induction x using OnePoint.rec with
  | coe n => exact h n
  | infty =>
    have hf : Tendsto (fun n : ℕ ↦ f n) atTop (𝓝 (f OnePoint.infty)) :=
      (OnePoint.continuous_iff_from_nat f).mp f.continuous
    have hg : Tendsto (fun n : ℕ ↦ f n) atTop (𝓝 (g OnePoint.infty)) := by
      simpa only [h] using (OnePoint.continuous_iff_from_nat g).mp g.continuous
    exact tendsto_nhds_unique hf hg

/-- For a Hausdorff space `X`, continuous maps `OnePoint ℕ → X` correspond bijectively to
convergent sequences `ℕ → X` without specifying the unique limit. -/
noncomputable def onePointNatConvergentSequenceT2Equiv (X : Type u) [TopologicalSpace X]
    [T2Space X] :
    C(OnePoint ℕ, X) ≃ { u : ℕ → X // ∃ x : X, Tendsto u atTop (𝓝 x) } :=
  (onePointNatConvergentSequenceProbe X).trans
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun u ↦ ⟨(u.1, u.2.choose), u.2.choose_spec⟩
      left_inv := fun p ↦ by
        ext1
        refine Prod.ext rfl ?_
        exact tendsto_nhds_unique
          (⟨p.1.2, p.2⟩ : ∃ x, Tendsto p.1.1 atTop (𝓝 x)).choose_spec p.2
      right_inv := fun u ↦ by
        ext n
        rfl }

@[simp]
theorem onePointNat_convergentSequence_t2_equiv_apply {X : Type u} [TopologicalSpace X]
    [T2Space X] (f : C(OnePoint ℕ, X)) (n : ℕ) :
    (onePointNatConvergentSequenceT2Equiv X f).1 n = f n := by
  rfl

@[simp]
theorem onePointNat_convergentSequence_t2_equiv_symm_coe {X : Type u} [TopologicalSpace X]
    [T2Space X] (u : { u : ℕ → X // ∃ x : X, Tendsto u atTop (𝓝 x) }) (n : ℕ) :
    (onePointNatConvergentSequenceT2Equiv X).symm u n = u.1 n := by
  rfl

/-- For a Hausdorff space `X : TopCat.{u}`, sections of `X.toLightCondSet` over `natUnionInfty`
correspond bijectively to convergent sequences in `X`. -/
noncomputable def onePointNatLightCondSetEvalT2Equiv (X : TopCat.{u}) [T2Space X] :
    X.toLightCondSet.obj.obj (op natUnionInfty.{u}) ≃
      { u : ℕ → X // ∃ x : X, Tendsto u atTop (𝓝 x) } :=
  (onePointNatLightCondSetEvalEquiv X).trans
    ((onePointNatConvergentSequenceProbe X).symm.trans
      (onePointNatConvergentSequenceT2Equiv X))

/-- Concrete non-vacuity example: the constant sequence `n ↦ x` in any topological space. -/
def onePointNatConstSequenceProbe {X : Type u} [TopologicalSpace X] (x : X) :
    C(OnePoint ℕ, X) :=
  (onePointNatConvergentSequenceProbe X).symm ⟨(fun _ ↦ x, x), tendsto_const_nhds⟩

@[simp]
theorem onePointNat_const_sequence_probe_apply {X : Type u} [TopologicalSpace X] (x : X)
    (z : OnePoint ℕ) : onePointNatConstSequenceProbe x z = x := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe n => rfl

/-- Concrete non-vacuity example: the genuinely non-constant convergent sequence
`n ↦ 1 / (n + 1)` tending to `0` in `ℝ`. -/
noncomputable def onePointNatReciprocalSequenceProbe : C(OnePoint ℕ, ℝ) :=
  (onePointNatConvergentSequenceProbe ℝ).symm
    ⟨(fun n : ℕ ↦ (1 : ℝ) / (n + 1), 0), tendsto_one_div_add_atTop_nhds_zero_nat⟩

theorem onePointNat_reciprocal_sequence_probe_eq_embedding :
    onePointNatReciprocalSequenceProbe = LightProfinite.natUnionInftyEmbedding := by
  ext z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe n => rfl

theorem onePointNat_reciprocal_sequence_probe_nonconst :
    onePointNatReciprocalSequenceProbe (0 : ℕ) ≠
      onePointNatReciprocalSequenceProbe (1 : ℕ) := by
  simp [onePointNatReciprocalSequenceProbe]

/-! ## Section 2: Fully Faithful Embedding of Sequential Spaces at All Universes -/

/-- Auxiliary continuous map from `OnePoint ℕ` to `lightCondSetToTopCat.obj X.toLightCondSet`
produced by the unit of `LightCondSet.topCatAdjunction` applied to a section over
`natUnionInfty.{u}`. -/
private noncomputable def sequentialSpace_probeLift (X : TopCat.{u})
    (f : ℕ → X) (p : X) (h : Tendsto f atTop (𝓝 p)) :
    C(OnePoint ℕ, lightCondSetToTopCat.obj X.toLightCondSet) :=
  let s : X.toLightCondSet.obj.obj (op natUnionInfty.{u}) :=
    (onePointNatLightCondSetEvalEquiv X).symm ⟨(f, p), h⟩
  let g : C(natUnionInfty.{u}, lightCondSetToTopCat.obj X.toLightCondSet) :=
    (LightCondSet.topCatAdjunctionUnit X.toLightCondSet).hom.app (op natUnionInfty.{u}) s
  g.comp ⟨natUnionInftyHomeo.{u}.symm, natUnionInftyHomeo.{u}.symm.continuous⟩

private theorem sequentialSpace_probeLift_apply_coe (X : TopCat.{u})
    (f : ℕ → X) (p : X) (h : Tendsto f atTop (𝓝 p)) (n : ℕ) :
    sequentialSpace_probeLift X f p h n =
      (LightCondSet.topCatAdjunctionCounitEquiv X).symm (f n) := by
  change ContinuousMap.mk _ _ = ContinuousMap.const _ (f n)
  ext ⟨⟩
  rfl

private theorem sequentialSpace_probeLift_apply_infty (X : TopCat.{u})
    (f : ℕ → X) (p : X) (h : Tendsto f atTop (𝓝 p)) :
    sequentialSpace_probeLift X f p h OnePoint.infty =
      (LightCondSet.topCatAdjunctionCounitEquiv X).symm p := by
  change ContinuousMap.mk _ _ = ContinuousMap.const _ p
  ext ⟨⟩
  rfl

/-- For any topological space `X : TopCat.{u}`, the inverse of the counit bijection
`X → lightCondSetToTopCat.obj X.toLightCondSet` is sequentially continuous. -/
theorem sequentialSpace_counit_symm_seqContinuous (X : TopCat.{u}) :
    SeqContinuous (Y := lightCondSetToTopCat.obj X.toLightCondSet)
      (LightCondSet.topCatAdjunctionCounitEquiv X).symm := by
  intro f p h
  have hcont : Continuous (sequentialSpace_probeLift X f p h) :=
    (sequentialSpace_probeLift X f p h).continuous
  have htend : Tendsto (fun n : ℕ ↦ sequentialSpace_probeLift X f p h n) atTop
      (𝓝 (sequentialSpace_probeLift X f p h OnePoint.infty)) :=
    (OnePoint.continuous_iff_from_nat _).mp hcont
  simp only [sequentialSpace_probeLift_apply_coe,
    sequentialSpace_probeLift_apply_infty] at htend
  exact htend

/-- The counit map `lightCondSetToTopCat.obj X.toLightCondSet ⟶ X` carries closed sets to
sequentially closed sets in any topological space `X : TopCat.{u}`. -/
theorem sequentialSpace_counit_image_isSeqClosed (X : TopCat.{u})
    {s : Set (lightCondSetToTopCat.obj X.toLightCondSet)} (hs : IsClosed s) :
    IsSeqClosed (LightCondSet.topCatAdjunction.counit.app X '' s) := by
  intro u x hu hx
  have hpre :
      (LightCondSet.topCatAdjunctionCounitEquiv X).symm ''
        (LightCondSet.topCatAdjunction.counit.app X '' s) = s := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hzy :
          (LightCondSet.topCatAdjunctionCounitEquiv X).symm
            (LightCondSet.topCatAdjunction.counit.app X z) = z :=
        (LightCondSet.topCatAdjunctionCounitEquiv X).symm_apply_apply z
      rwa [hzy]
    · intro hy
      exact ⟨LightCondSet.topCatAdjunction.counit.app X y, ⟨y, hy, rfl⟩,
        (LightCondSet.topCatAdjunctionCounitEquiv X).symm_apply_apply y⟩
  have hu' : ∀ n, (LightCondSet.topCatAdjunctionCounitEquiv X).symm (u n) ∈ s := by
    intro n
    rw [← hpre]
    exact Set.mem_image_of_mem _ (hu n)
  have hx' : (LightCondSet.topCatAdjunctionCounitEquiv X).symm x ∈ s :=
    hs.isSeqClosed hu' (sequentialSpace_counit_symm_seqContinuous X hx)
  exact ⟨(LightCondSet.topCatAdjunctionCounitEquiv X).symm x, hx',
    (LightCondSet.topCatAdjunctionCounitEquiv X).apply_symm_apply x⟩

/-- Universe-polymorphic counit homeomorphism: for every sequential topological space
`X : TopCat.{u}`, the counit `lightCondSetToTopCat.obj X.toLightCondSet ⟶ X` is a
homeomorphism. -/
noncomputable def sequentialSpaceCounitHomeo (X : TopCat.{u}) [SequentialSpace X] :
    lightCondSetToTopCat.obj X.toLightCondSet ≃ₜ X where
  toEquiv := LightCondSet.topCatAdjunctionCounitEquiv X
  continuous_toFun := (LightCondSet.topCatAdjunction.counit.app X).hom.continuous
  continuous_invFun := (sequentialSpace_counit_symm_seqContinuous X).continuous

@[simp]
theorem sequentialSpace_counit_homeo_apply (X : TopCat.{u}) [SequentialSpace X]
    (x : lightCondSetToTopCat.obj X.toLightCondSet) :
    sequentialSpaceCounitHomeo X x = LightCondSet.topCatAdjunction.counit.app X x := by
  rfl

@[simp]
theorem sequentialSpace_counit_homeo_symm_apply (X : TopCat.{u}) [SequentialSpace X] (x : X) :
    (sequentialSpaceCounitHomeo X).symm x =
      (LightCondSet.topCatAdjunctionCounitEquiv X).symm x := by
  rfl

/-- For every sequential space `X : Sequential.{u}`, the component of the counit of
`LightCondSet.sequentialAdjunction.{u}` at `X` is an isomorphism in `Sequential.{u}`. -/
noncomputable def sequentialSpaceCounitIso (X : Sequential.{u}) :
    LightCondSet.lightCondSetToSequential.obj (LightCondSet.sequentialToLightCondSet.obj X) ≅ X :=
  Sequential.isoOfHomeo (sequentialSpaceCounitHomeo X.toTop)

theorem sequentialSpace_counit_iso_hom (X : Sequential.{u}) :
    (sequentialSpaceCounitIso X).hom = LightCondSet.sequentialAdjunction.counit.app X := by
  rfl

/-- The counit of `LightCondSet.sequentialAdjunction.{u}` is a natural isomorphism at every
universe level `u`. -/
theorem sequentialSpace_counit_isIso :
    IsIso LightCondSet.sequentialAdjunction.{u}.counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  rw [← sequentialSpace_counit_iso_hom X]
  infer_instance

/-- The light condensed Yoneda embedding `Sequential.{u} ⥤ LightCondSet.{u}` is fully faithful
at every universe level `u`. -/
noncomputable def sequentialSpaceLightYonedaFullyFaithful :
    LightCondSet.sequentialToLightCondSet.{u}.FullyFaithful :=
  have : IsIso LightCondSet.sequentialAdjunction.{u}.counit := sequentialSpace_counit_isIso
  LightCondSet.sequentialAdjunction.{u}.fullyFaithfulROfIsIsoCounit

theorem sequentialSpace_lightYoneda_full :
    LightCondSet.sequentialToLightCondSet.{u}.Full :=
  sequentialSpaceLightYonedaFullyFaithful.full

theorem sequentialSpace_lightYoneda_faithful :
    LightCondSet.sequentialToLightCondSet.{u}.Faithful :=
  sequentialSpaceLightYonedaFullyFaithful.faithful

/-- Morphism characterization: for any sequential space `X : TopCat.{u}` and any topological
space `Y : TopCat.{u}` (not necessarily sequential), morphisms `X.toLightCondSet ⟶ Y.toLightCondSet`
correspond bijectively to continuous maps `C(X, Y)`. -/
noncomputable def sequentialSpaceLightYonedaHomEquiv (X Y : TopCat.{u}) [SequentialSpace X] :
    C(X, Y) ≃ (X.toLightCondSet ⟶ Y.toLightCondSet) where
  toFun f := topCatToLightCondSet.map (TopCat.ofHom f)
  invFun φ :=
    ((LightCondSet.topCatAdjunction.homEquiv X.toLightCondSet Y).symm φ).hom.comp
      ⟨(sequentialSpaceCounitHomeo X).symm, (sequentialSpaceCounitHomeo X).symm.continuous⟩
  left_inv f := by
    ext x
    have h := Adjunction.homEquiv_counit LightCondSet.topCatAdjunction
      (X := X.toLightCondSet) (Y := Y) (g := topCatToLightCondSet.map (TopCat.ofHom f))
    change ((LightCondSet.topCatAdjunction.homEquiv X.toLightCondSet Y).symm
      (topCatToLightCondSet.map (TopCat.ofHom f)))
        ((sequentialSpaceCounitHomeo X).symm x) = f x
    rw [h]
    change f (LightCondSet.topCatAdjunction.counit.app X
      ((LightCondSet.topCatAdjunctionCounitEquiv X).symm x)) = f x
    exact congrArg f ((LightCondSet.topCatAdjunctionCounitEquiv X).apply_symm_apply x)
  right_inv φ := by
    apply (LightCondSet.topCatAdjunction.homEquiv X.toLightCondSet Y).symm.injective
    ext x
    have hx : (sequentialSpaceCounitHomeo X).symm
        (LightCondSet.topCatAdjunction.counit.app X x) = x :=
      (sequentialSpaceCounitHomeo X).symm_apply_apply x
    exact congrArg ((LightCondSet.topCatAdjunction.homEquiv X.toLightCondSet Y).symm φ) hx

@[simp]
theorem sequentialSpace_lightYoneda_homEquiv_apply (X Y : TopCat.{u}) [SequentialSpace X]
    (f : C(X, Y)) :
    sequentialSpaceLightYonedaHomEquiv X Y f = topCatToLightCondSet.map (TopCat.ofHom f) := by
  rfl

/-- Every Fréchet–Urysohn space embeds fully faithfully via `topCatToLightCondSet`. -/
noncomputable def frechetLightYonedaHomEquiv (X Y : TopCat.{u}) [FrechetUrysohnSpace X] :
    C(X, Y) ≃ (X.toLightCondSet ⟶ Y.toLightCondSet) :=
  sequentialSpaceLightYonedaHomEquiv X Y

/-- Every first-countable space (in particular every pseudometric, metric, normed, or Fréchet
space) has a counit homeomorphism `lightCondSetToTopCat.obj X.toLightCondSet ≃ₜ X`. -/
noncomputable def firstCountableCounitHomeo (X : TopCat.{u}) [FirstCountableTopology X] :
    lightCondSetToTopCat.obj X.toLightCondSet ≃ₜ X :=
  sequentialSpaceCounitHomeo X

/-- Every first-countable space `X : TopCat.{u}` (including all metric, normed, and Fréchet
spaces) satisfies `C(X, Y) ≃ (X.toLightCondSet ⟶ Y.toLightCondSet)` for arbitrary `Y`. -/
noncomputable def firstCountableLightYonedaHomEquiv (X Y : TopCat.{u})
    [FirstCountableTopology X] :
    C(X, Y) ≃ (X.toLightCondSet ⟶ Y.toLightCondSet) :=
  sequentialSpaceLightYonedaHomEquiv X Y

/-- The full subcategory of `T1Space` sequential spaces embeds fully faithfully into
`LightCondSet.{u}` at every universe level `u`. -/
noncomputable def t1SequentialLightYonedaFullyFaithful :
    (ObjectProperty.ι (fun X : Sequential.{u} ↦ T1Space X) ⋙
      LightCondSet.sequentialToLightCondSet.{u}).FullyFaithful :=
  (ObjectProperty.fullyFaithfulι (fun X : Sequential.{u} ↦ T1Space X)).comp
    sequentialSpaceLightYonedaFullyFaithful

/-- The full subcategory of first-countable `T2Space` spaces embeds fully faithfully into
`LightCondSet.{u}` at every universe level `u`. -/
noncomputable def firstCountableT2LightYonedaFullyFaithful :
    (ObjectProperty.ι (fun X : Sequential.{u} ↦ FirstCountableTopology X ∧ T2Space X) ⋙
      LightCondSet.sequentialToLightCondSet.{u}).FullyFaithful :=
  (ObjectProperty.fullyFaithfulι
    (fun X : Sequential.{u} ↦ FirstCountableTopology X ∧ T2Space X)).comp
    sequentialSpaceLightYonedaFullyFaithful

/-- Concrete non-vacuity witness: `ℝ` is a sequential (first-countable) space with counit
homeomorphism `lightCondSetToTopCat.obj (TopCat.of ℝ).toLightCondSet ≃ₜ ℝ`. -/
noncomputable def sequentialSpaceRealCounitHomeo :
    lightCondSetToTopCat.obj (TopCat.of ℝ).toLightCondSet ≃ₜ ℝ :=
  firstCountableCounitHomeo (TopCat.of ℝ)

/-- Concrete non-vacuity witness: `OnePoint ℕ` is a sequential (metrizable) space with counit
homeomorphism `lightCondSetToTopCat.obj (TopCat.of (OnePoint ℕ)).toLightCondSet ≃ₜ OnePoint ℕ`. -/
noncomputable def sequentialSpaceOnePointNatCounitHomeo :
    lightCondSetToTopCat.obj (TopCat.of (OnePoint ℕ)).toLightCondSet ≃ₜ OnePoint ℕ :=
  sequentialSpaceCounitHomeo (TopCat.of (OnePoint ℕ))

/-- Concrete non-vacuity witness: every discrete space at any universe level `u` is sequential
with counit homeomorphism `lightCondSetToTopCat.obj (TopCat.of α).toLightCondSet ≃ₜ α`. -/
noncomputable def sequentialSpaceDiscreteCounitHomeo (α : Type u) [TopologicalSpace α]
    [DiscreteTopology α] :
    lightCondSetToTopCat.obj (TopCat.of α).toLightCondSet ≃ₜ α :=
  sequentialSpaceCounitHomeo (TopCat.of α)

/-- Concrete non-vacuity witness: round-tripping the non-constant closed embedding
`OnePoint ℕ → ℝ` through `sequentialSpaceLightYonedaHomEquiv`. -/
theorem sequentialSpace_real_homEquiv_nonconst :
    (sequentialSpaceLightYonedaHomEquiv (TopCat.of (OnePoint ℕ)) (TopCat.of ℝ)).symm
      (sequentialSpaceLightYonedaHomEquiv (TopCat.of (OnePoint ℕ)) (TopCat.of ℝ)
        onePointNatReciprocalSequenceProbe) =
      onePointNatReciprocalSequenceProbe :=
  (sequentialSpaceLightYonedaHomEquiv (TopCat.of (OnePoint ℕ)) (TopCat.of ℝ)).symm_apply_apply _

/-! ## Section 3: Exactness of Countable Products in `LightCondSet.{u}` -/

/-- In `LightCondSet.{u}`, a morphism is an effective epimorphism if and only if it is an
epimorphism. -/
theorem lightCondensed_effectiveEpi_iff_epi {X Y : LightCondSet.{u}} (f : X ⟶ Y) :
    EffectiveEpi f ↔ Epi f := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  rw [← isRegularEpi_iff_effectiveEpi]
  exact IsRegularEpiCategory.regularEpiOfEpi f

/-- Effective epimorphisms in `LightCondSet.{u}` are precisely the locally surjective morphisms
on `LightProfinite.{u}`. -/
theorem lightCondensed_effectiveEpi_iff_locallySurjective {X Y : LightCondSet.{u}} (f : X ⟶ Y) :
    EffectiveEpi f ↔
      ∀ (S : LightProfinite.{u}) (y : Y.obj.obj (op S)),
        ∃ (S' : LightProfinite.{u}) (φ : S' ⟶ S) (_ : Function.Surjective φ)
          (x : X.obj.obj (op S')), f.hom.app (op S') x = Y.obj.map (op φ) y := by
  rw [lightCondensed_effectiveEpi_iff_epi, LightCondSet.epi_iff_locallySurjective_on_lightProfinite]

/-- Binary products in `LightCondSet.{u}` preserve epimorphisms. -/
theorem lightCondensed_prod_map_epi {X₁ X₂ Y₁ Y₂ : LightCondSet.{u}}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (hf : Epi f) (hg : Epi g) :
    Epi (Limits.prod.map f g) := by
  rw [LightCondSet.epi_iff_locallySurjective_on_lightProfinite] at hf hg ⊢
  intro S y
  let J := coherentTopology LightProfinite.{u}
  let p₁ : Y₁ ⨯ Y₂ ⟶ Y₁ := Limits.prod.fst
  let p₂ : Y₁ ⨯ Y₂ ⟶ Y₂ := Limits.prod.snd
  let y₁ : Y₁.obj.obj (op S) := p₁.hom.app (op S) y
  let y₂ : Y₂.obj.obj (op S) := p₂.hom.app (op S) y
  obtain ⟨S₁, φ₁, hφ₁, x₁, hx₁⟩ := hf S y₁
  obtain ⟨S₂, φ₂, hφ₂, x₂, hx₂⟩ := hg S₁ (Y₂.obj.map (op φ₁) y₂)
  let φ : S₂ ⟶ S := φ₂ ≫ φ₁
  have hφ : Function.Surjective φ := hφ₁.comp hφ₂
  let m₁ : J.yoneda.obj S₂ ⟶ X₁ := J.yonedaEquiv.symm (X₁.obj.map (op φ₂) x₁)
  let m₂ : J.yoneda.obj S₂ ⟶ X₂ := J.yonedaEquiv.symm x₂
  let m : J.yoneda.obj S₂ ⟶ X₁ ⨯ X₂ := Limits.prod.lift m₁ m₂
  let x : (X₁ ⨯ X₂).obj.obj (op S₂) := J.yonedaEquiv m
  refine ⟨S₂, φ, hφ, x, ?_⟩
  apply J.yonedaEquiv.symm.injective
  have h_lhs :
      J.yonedaEquiv.symm ((Limits.prod.map f g).hom.app (op S₂) x) =
      m ≫ Limits.prod.map f g := by
    rw [← GrothendieckTopology.yonedaEquiv_symm_naturality_right]
    simp [x]
  have h_rhs :
      J.yonedaEquiv.symm ((Y₁ ⨯ Y₂).obj.map (op φ) y) =
      J.yoneda.map φ ≫ J.yonedaEquiv.symm y := by
    rw [GrothendieckTopology.yonedaEquiv_symm_naturality_left (J := J)]
    rfl
  rw [h_lhs, h_rhs]
  apply Limits.prod.hom_ext
  · simp only [m, Limits.prod.lift_map, Limits.prod.lift_fst]
    have h1 : f.hom.app (op S₂) (X₁.obj.map (op φ₂) x₁) = Y₁.obj.map (op φ) y₁ := by
      rw [NatTrans.naturality_apply f.hom (op φ₂) x₁, hx₁]
      change Y₁.obj.map φ₂.op (Y₁.obj.map φ₁.op y₁) = Y₁.obj.map (φ₂ ≫ φ₁).op y₁
      rw [op_comp, Functor.map_comp]
      rfl
    have hleft : m₁ ≫ f = J.yonedaEquiv.symm (f.hom.app (op S₂) (X₁.obj.map (op φ₂) x₁)) := by
      rw [GrothendieckTopology.yonedaEquiv_symm_naturality_right]
    have hright : (J.yoneda.map φ ≫ J.yonedaEquiv.symm y) ≫ p₁ =
        J.yonedaEquiv.symm (Y₁.obj.map (op φ) y₁) := by
      rw [Category.assoc, GrothendieckTopology.yonedaEquiv_symm_naturality_right (J := J),
        GrothendieckTopology.yonedaEquiv_symm_naturality_left (J := J)]
      rfl
    exact hleft.trans ((congrArg J.yonedaEquiv.symm h1).trans hright.symm)
  · simp only [m, Limits.prod.lift_map, Limits.prod.lift_snd]
    have h2 : g.hom.app (op S₂) x₂ = Y₂.obj.map (op φ) y₂ := by
      rw [hx₂]
      change Y₂.obj.map φ₂.op (Y₂.obj.map φ₁.op y₂) = Y₂.obj.map (φ₂ ≫ φ₁).op y₂
      rw [op_comp, Functor.map_comp]
      rfl
    have hleft : m₂ ≫ g = J.yonedaEquiv.symm (g.hom.app (op S₂) x₂) := by
      rw [GrothendieckTopology.yonedaEquiv_symm_naturality_right]
    have hright : (J.yoneda.map φ ≫ J.yonedaEquiv.symm y) ≫ p₂ =
        J.yonedaEquiv.symm (Y₂.obj.map (op φ) y₂) := by
      rw [Category.assoc, GrothendieckTopology.yonedaEquiv_symm_naturality_right (J := J),
        GrothendieckTopology.yonedaEquiv_symm_naturality_left (J := J)]
      rfl
    exact hleft.trans ((congrArg J.yonedaEquiv.symm h2).trans hright.symm)

/-- Binary products in `LightCondSet.{u}` preserve effective epimorphisms. -/
theorem lightCondensed_prod_map_effectiveEpi {X₁ X₂ Y₁ Y₂ : LightCondSet.{u}}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (hf : EffectiveEpi f) (hg : EffectiveEpi g) :
    EffectiveEpi (Limits.prod.map f g) := by
  rw [lightCondensed_effectiveEpi_iff_epi] at hf hg ⊢
  exact lightCondensed_prod_map_epi f g hf hg

/-- König–Tychonoff surjectivity in `LightProfinite.{u}`: for an inverse tower of effective
epimorphisms (continuous surjections) of light profinite sets, the projection from the limit to
the `0`-th stage is an effective epimorphism. -/
theorem lightCondensed_lightProfinite_limit_π_zero_effectiveEpi
    (G : ℕᵒᵖ ⥤ LightProfinite.{u})
    (hG : ∀ n, EffectiveEpi (G.map (homOfLE (Nat.le_succ n)).op)) :
    EffectiveEpi (limit.π G (op 0)) := by
  simp only [LightProfinite.effectiveEpi_iff_surjective] at hG ⊢
  exact Concrete.surjective_π_app_zero_of_surjective_map (limit.isLimit G) hG

/-- Sequential inverse limit exactness in `LightCondSet.{u}`: for any inverse tower
`F : ℕᵒᵖ ⥤ LightCondSet.{u}` whose transition maps are epimorphisms and any limit cone `c`,
the projection `c.π.app (op 0)` is an epimorphism. -/
theorem lightCondensed_sequentialLimit_epi
    {F : ℕᵒᵖ ⥤ LightCondSet.{u}} {c : Cone F} (hc : IsLimit c)
    (hF : ∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op)) :
    Epi (c.π.app (op 0)) := by
  apply coherentTopology.epi_π_app_zero_of_epi _ hc hF
  exact lightCondensed_lightProfinite_limit_π_zero_effectiveEpi

/-- For an inverse tower `F : ℕᵒᵖ ⥤ LightCondSet.{u}` with epimorphic transitions, the canonical
limit projection `limit.π F (op 0)` is an epimorphism. -/
theorem lightCondensed_limit_π_zero_epi
    (F : ℕᵒᵖ ⥤ LightCondSet.{u})
    (hF : ∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op)) :
    Epi (limit.π F (op 0)) :=
  lightCondensed_sequentialLimit_epi (limit.isLimit F) hF

/-- For an inverse tower `F : ℕᵒᵖ ⥤ LightCondSet.{u}` with effective epimorphic transitions, the
canonical limit projection `limit.π F (op 0)` is an effective epimorphism. -/
theorem lightCondensed_limit_π_zero_effectiveEpi
    (F : ℕᵒᵖ ⥤ LightCondSet.{u})
    (hF : ∀ n, EffectiveEpi (F.map (homOfLE (Nat.le_succ n)).op)) :
    EffectiveEpi (limit.π F (op 0)) := by
  rw [lightCondensed_effectiveEpi_iff_epi]
  exact lightCondensed_limit_π_zero_epi F fun n ↦ (lightCondensed_effectiveEpi_iff_epi _).mp (hF n)

/-- Shifting an inverse tower `ℕᵒᵖ ⥤ C` upward by `k` places stage `k` at index `0` definitionally
(`k + 0 = k` and `k + (n + 1) = (k + n) + 1`). -/
private def shiftOpNat (k : ℕ) : ℕᵒᵖ ⥤ ℕᵒᵖ :=
  (Monotone.functor (f := fun n : ℕ ↦ k + n) (fun _ _ h ↦ Nat.add_le_add_left h k)).op

private theorem shiftOpNat_initial (k : ℕ) : (shiftOpNat k).Initial := by
  apply Functor.initial_of_exists_of_isCofiltered
  · intro d
    exact ⟨op d.unop, ⟨(homOfLE (Nat.le_add_left d.unop k)).op⟩⟩
  · intro d c s s'
    exact ⟨c, 𝟙 c, Subsingleton.elim _ _⟩

/-- For an inverse tower `F : ℕᵒᵖ ⥤ LightCondSet.{u}` with epimorphic transitions, every
projection `limit.π F (op k)` is an epimorphism. -/
theorem lightCondensed_limit_π_epi
    (F : ℕᵒᵖ ⥤ LightCondSet.{u})
    (hF : ∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op)) (k : ℕ) :
    Epi (limit.π F (op k)) := by
  have : (shiftOpNat k).Initial := shiftOpNat_initial k
  let c : Cone (shiftOpNat k ⋙ F) := (limit.cone F).whisker (shiftOpNat k)
  have hc : IsLimit c :=
    (Functor.Initial.isLimitWhiskerEquiv (shiftOpNat k) (limit.cone F)).symm (limit.isLimit F)
  have hF' : ∀ n, Epi ((shiftOpNat k ⋙ F).map (homOfLE (Nat.le_succ n)).op) := fun n ↦ hF (k + n)
  exact lightCondensed_sequentialLimit_epi hc hF'

/-- Helper: transporting a product projection along an equality of indices. -/
private theorem pi_π_comp_eqToHom {ι : Type*}
    (X : ι → LightCondSet.{u}) [HasProduct X] {i j : ι} (h : i = j) :
    Pi.π X i ≫ eqToHom (congrArg X h) = Pi.π X j := by
  cases h
  simp

/-- A product indexed by a `Unique` type is isomorphic to the single factor; hence `Pi.map` on a
`Unique` index type preserves epimorphisms. -/
private theorem lightCondensed_pi_map_epi_of_unique {ι : Type} [Unique ι]
    {X Y : ι → LightCondSet.{u}} (f : (i : ι) → (X i ⟶ Y i))
    (hf : Epi (f default)) : Epi (Limits.Pi.map f) := by
  have hIsoX : IsIso (Pi.π X default) := by
    refine ⟨⟨Pi.lift (fun i ↦ eqToHom (congrArg X (Unique.eq_default i).symm)), ?_, ?_⟩⟩
    · apply Pi.hom_ext
      intro i
      rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
      exact pi_π_comp_eqToHom X (Unique.eq_default i).symm
    · simp
  have hIsoY : IsIso (Pi.π Y default) := by
    refine ⟨⟨Pi.lift (fun i ↦ eqToHom (congrArg Y (Unique.eq_default i).symm)), ?_, ?_⟩⟩
    · apply Pi.hom_ext
      intro i
      rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
      exact pi_π_comp_eqToHom Y (Unique.eq_default i).symm
    · simp
  have hfac : Limits.Pi.map f = Pi.π X default ≫ f default ≫ inv (Pi.π Y default) := by
    rw [← Category.assoc, IsIso.eq_comp_inv]
    exact Pi.map_π f default
  rw [hfac]
  exact epi_comp' inferInstance (epi_comp' hf inferInstance)

private theorem epi_iso_hom {C : Type*} [Category* C] {X Y : C} (e : X ≅ Y) : Epi e.hom :=
  IsIso.epi_of_iso e.hom

private theorem epi_iso_inv {C : Type*} [Category* C] {X Y : C} (e : X ≅ Y) : Epi e.inv :=
  IsIso.epi_of_iso e.inv

/-- Each transition map in the sequential-product tower for `LightCondSet.{u}` is an epimorphism
when every component `f n : X n ⟶ Y n` is an epimorphism. -/
private theorem lightCondensed_sequentialProduct_functorMap_epi
    {X Y : ℕ → LightCondSet.{u}} (f : (n : ℕ) → (X n ⟶ Y n))
    (hf : ∀ n, Epi (f n)) (n : ℕ) :
    Epi (SequentialProduct.functorMap f n) := by
  let g : (m : ℕ) →
      (if _ : m < n + 1 then X m else Y m) ⟶ (if _ : m < n then X m else Y m) :=
    fun m ↦ if h : m < n then
      eqToHom (by rw [dite_eq_left (Nat.lt_succ_of_lt h), dite_eq_left h])
    else if h' : m < n + 1 then
      eqToHom (by rw [dite_eq_left h']) ≫ f m ≫ eqToHom (by rw [dite_eq_right h])
    else
      eqToHom (by rw [dite_eq_right h', dite_eq_right h])
  have hfg : SequentialProduct.functorMap f n = Limits.Pi.map g := by
    apply Pi.hom_ext
    intro m
    simp only [SequentialProduct.functorMap, g]
  rw [hfg, Pi.map_eq_prod_map (P := fun m : ℕ ↦ m = n)]
  have hLeft : Epi (Limits.Pi.map (fun i : {m : ℕ // m = n} ↦ g i.1)) := by
    let _ : Unique {m : ℕ // m = n} := ⟨⟨⟨n, rfl⟩⟩, fun ⟨m, hm⟩ ↦ Subtype.ext hm⟩
    apply lightCondensed_pi_map_epi_of_unique
    change Epi (g n)
    simp only [g, Nat.lt_irrefl, ↓reduceDIte, Nat.lt_succ_self]
    exact epi_comp' inferInstance (epi_comp' (hf n) inferInstance)
  have hRight : Epi (Limits.Pi.map (fun i : {m : ℕ // ¬ (m = n)} ↦ g i.1)) := by
    have : ∀ i : {m : ℕ // ¬ (m = n)}, IsIso (g i.1) := by
      intro ⟨m, hm⟩
      by_cases h1 : m < n
      · simp only [g, h1, ↓reduceDIte]
        infer_instance
      · have h2 : ¬ (m < n + 1) := by omega
        simp only [g, h1, h2, ↓reduceDIte]
        infer_instance
    have : IsIso (Limits.Pi.map (fun i : {m : ℕ // ¬ (m = n)} ↦ g i.1)) := Pi.map_isIso _
    infer_instance
  have hProd := lightCondensed_prod_map_epi _ _ hLeft hRight
  exact epi_comp' (epi_iso_hom _) (epi_comp' hProd (epi_iso_inv _))

/-- **Countable product exactness in `LightCondSet.{u}`**: for any family of epimorphisms
`f n : X n ⟶ Y n` indexed by `ℕ` in `LightCondSet.{u}`, the product morphism
`Limits.Pi.map f : (∏ᶜ X) ⟶ (∏ᶜ Y)` is an epimorphism. -/
theorem lightCondensed_countableProduct_exact
    {X Y : ℕ → LightCondSet.{u}} (f : (n : ℕ) → (X n ⟶ Y n))
    (hf : ∀ n, Epi (f n)) :
    Epi (Limits.Pi.map f) := by
  have hstep : ∀ n,
      Epi ((Functor.ofOpSequence (SequentialProduct.functorMap f)).map
        (homOfLE (Nat.le_succ n)).op) := by
    intro n
    simp only [Nat.succ_eq_add_one, homOfLE_leOfHom,
      Functor.ofOpSequence_map_homOfLE_succ]
    exact lightCondensed_sequentialProduct_functorMap_epi f hf n
  have h0 : Epi ((SequentialProduct.cone f).π.app (op 0)) :=
    lightCondensed_sequentialLimit_epi (SequentialProduct.isLimit f) hstep
  have heq : (SequentialProduct.cone f).π.app (op 0) = Limits.Pi.map f := by
    apply Pi.hom_ext
    intro m
    simp [SequentialProduct.cone_π_app]
  rwa [heq] at h0

/-- Countable products of effective epimorphisms in `LightCondSet.{u}` are effective
epimorphisms. -/
theorem lightCondensed_countableProduct_effectiveEpi
    {X Y : ℕ → LightCondSet.{u}} (f : (n : ℕ) → (X n ⟶ Y n))
    (hf : ∀ n, EffectiveEpi (f n)) :
    EffectiveEpi (Limits.Pi.map f) := by
  rw [lightCondensed_effectiveEpi_iff_epi]
  exact lightCondensed_countableProduct_exact f fun n ↦
    (lightCondensed_effectiveEpi_iff_epi (f n)).mp (hf n)

/-- Reindexing `Pi.map` along an equivalence `e : α ≃ β` of countable types preserves
epimorphisms. -/
private theorem lightCondensed_pi_map_epi_of_equiv {α β : Type} [Countable α] [Countable β]
    (e : α ≃ β) {X Y : β → LightCondSet.{u}} (f : (b : β) → (X b ⟶ Y b))
    (h : Epi (Limits.Pi.map (fun a : α ↦ f (e a)))) :
    Epi (Limits.Pi.map f) := by
  let eX : (∏ᶜ X) ≅ (∏ᶜ fun a : α ↦ X (e a)) :=
    { hom := Pi.lift fun a ↦ Pi.π X (e a)
      inv := Pi.lift fun b ↦
        Pi.π (fun a ↦ X (e a)) (e.symm b) ≫ eqToHom (congrArg X (e.apply_symm_apply b))
      hom_inv_id := by
        apply Pi.hom_ext
        intro b
        rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Category.id_comp]
        exact pi_π_comp_eqToHom X (e.apply_symm_apply b)
      inv_hom_id := by
        apply Pi.hom_ext
        intro a
        rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Category.id_comp]
        exact pi_π_comp_eqToHom (fun x ↦ X (e x)) (e.symm_apply_apply a) }
  let eY : (∏ᶜ Y) ≅ (∏ᶜ fun a : α ↦ Y (e a)) :=
    { hom := Pi.lift fun a ↦ Pi.π Y (e a)
      inv := Pi.lift fun b ↦
        Pi.π (fun a ↦ Y (e a)) (e.symm b) ≫ eqToHom (congrArg Y (e.apply_symm_apply b))
      hom_inv_id := by
        apply Pi.hom_ext
        intro b
        rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Category.id_comp]
        exact pi_π_comp_eqToHom Y (e.apply_symm_apply b)
      inv_hom_id := by
        apply Pi.hom_ext
        intro a
        rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Category.id_comp]
        exact pi_π_comp_eqToHom (fun x ↦ Y (e x)) (e.symm_apply_apply a) }
  have hcomm : Limits.Pi.map f = eX.hom ≫ Limits.Pi.map (fun a : α ↦ f (e a)) ≫ eY.inv := by
    apply Pi.hom_ext
    intro b
    rw [Pi.map_π, Category.assoc, Category.assoc]
    change Pi.π X b ≫ f b =
      (Pi.lift fun a ↦ Pi.π X (e a)) ≫
        (Limits.Pi.map fun a ↦ f (e a)) ≫
          (Pi.lift fun b' ↦
            Pi.π (fun a ↦ Y (e a)) (e.symm b') ≫ eqToHom (congrArg Y (e.apply_symm_apply b'))) ≫
            Pi.π Y b
    rw [Pi.lift_comp_π, Pi.map_π_assoc, Pi.lift_comp_π_assoc]
    have hnat : ∀ b₁ b₂ (hb : b₁ = b₂),
        Pi.π X b₁ ≫ f b₁ ≫ eqToHom (congrArg Y hb) = Pi.π X b₂ ≫ f b₂ := by
      rintro b₁ _ rfl
      simp
    exact (hnat (e (e.symm b)) b (e.apply_symm_apply b)).symm
  rw [hcomm]
  have : IsIso eX.hom := eX.isIso_hom
  have : IsIso eY.inv := eY.isIso_inv
  exact epi_comp' inferInstance (epi_comp' h inferInstance)

/-- Finite products indexed by `Fin n` preserve epimorphisms in `LightCondSet.{u}`. -/
private theorem lightCondensed_fin_pi_map_epi :
    ∀ (n : ℕ) {X Y : Fin n → LightCondSet.{u}} (f : (i : Fin n) → (X i ⟶ Y i)),
      (∀ i, Epi (f i)) → Epi (Limits.Pi.map f)
  | 0, _, _, f, _ => by
    have : ∀ i : Fin 0, IsIso (f i) := fun i ↦ Fin.elim0 i
    have : IsIso (Limits.Pi.map f) := Pi.map_isIso f
    infer_instance
  | n + 1, _, _, f, hf => by
    rw [Pi.map_eq_prod_map (P := fun i : Fin (n + 1) ↦ i = Fin.last n)]
    have hLeft : Epi (Limits.Pi.map fun i : {j : Fin (n + 1) // j = Fin.last n} ↦ f i.1) := by
      let _ : Unique {j : Fin (n + 1) // j = Fin.last n} :=
        ⟨⟨⟨Fin.last n, rfl⟩⟩, fun ⟨j, hj⟩ ↦ Subtype.ext hj⟩
      exact lightCondensed_pi_map_epi_of_unique _ (hf (Fin.last n))
    have hRight : Epi (Limits.Pi.map fun i : {j : Fin (n + 1) // ¬ (j = Fin.last n)} ↦ f i.1) := by
      let e : Fin n ≃ {j : Fin (n + 1) // ¬ (j = Fin.last n)} :=
        { toFun := fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩
          invFun := fun ⟨j, hj⟩ ↦ j.castPred hj
          left_inv := fun _ ↦ Fin.castPred_castSucc
          right_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (Fin.castSucc_castPred j hj) }
      exact lightCondensed_pi_map_epi_of_equiv e _
        (lightCondensed_fin_pi_map_epi n (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc))
    have hProd := lightCondensed_prod_map_epi _ _ hLeft hRight
    exact epi_comp' (epi_iso_hom _) (epi_comp' hProd (epi_iso_inv _))

/-- General countable product exactness in `LightCondSet.{u}`: for any countable index type
`ι : Type`, products indexed by `ι` preserve epimorphisms. -/
theorem lightCondensed_countableProduct_exact_of_countable {ι : Type} [Countable ι]
    {X Y : ι → LightCondSet.{u}} (f : (i : ι) → (X i ⟶ Y i))
    (hf : ∀ i, Epi (f i)) :
    Epi (Limits.Pi.map f) := by
  by_cases hfin : Finite ι
  · cases nonempty_fintype ι
    exact lightCondensed_pi_map_epi_of_equiv (Fintype.equivFin ι).symm f
      (lightCondensed_fin_pi_map_epi (Fintype.card ι) _ fun i ↦ hf _)
  · have : Infinite ι := not_finite_iff_infinite.mp hfin
    let _ : Encodable ι := Encodable.ofCountable ι
    let _ : Denumerable ι := Denumerable.ofEncodableOfInfinite ι
    exact lightCondensed_pi_map_epi_of_equiv (Denumerable.eqv ι).symm f
      (lightCondensed_countableProduct_exact _ fun n ↦ hf _)

/-- Componentwise epimorphism lemma for natural transformations on a discrete category. -/
private theorem discrete_epi_app_of_epi {J : Type} {C : Type*} [Category* C]
    {F G : Discrete J ⥤ C} (f : F ⟶ G) [Epi f] (j : J) :
    Epi (f.app (Discrete.mk j)) := by
  classical
  refine ⟨fun {Z} g₁ g₂ hg ↦ ?_⟩
  let H : Discrete J ⥤ C := Discrete.functor fun i ↦ if i = j then Z else G.obj (Discrete.mk i)
  let h₁ : G ⟶ H := Discrete.natTrans fun ⟨i⟩ ↦
    if hij : i = j then eqToHom (congrArg (fun k ↦ G.obj (Discrete.mk k)) hij) ≫
      g₁ ≫ eqToHom (by simp [H, hij])
    else eqToHom (by simp [H, hij])
  let h₂ : G ⟶ H := Discrete.natTrans fun ⟨i⟩ ↦
    if hij : i = j then eqToHom (congrArg (fun k ↦ G.obj (Discrete.mk k)) hij) ≫
      g₂ ≫ eqToHom (by simp [H, hij])
    else eqToHom (by simp [H, hij])
  have hfh : f ≫ h₁ = f ≫ h₂ := by
    ext ⟨i⟩
    by_cases hij : i = j
    · subst hij
      simp only [NatTrans.comp_app, h₁, h₂, Discrete.natTrans_app, ↓reduceDIte, eqToHom_refl,
        Category.id_comp, ← Category.assoc, hg]
    · simp [h₁, h₂, hij]
  have hh : h₁ = h₂ := (cancel_epi f).mp hfh
  have happ := congrArg (fun (η : G ⟶ H) ↦ η.app (Discrete.mk j)) hh
  simp only [h₁, h₂, Discrete.natTrans_app, ↓reduceDIte, eqToHom_refl, Category.id_comp] at happ
  exact (cancel_mono (eqToHom (by simp [H]))).mp happ

/-- The countable product functor `lim : (Discrete ℕ ⥤ LightCondSet.{u}) ⥤ LightCondSet.{u}`
preserves epimorphisms. -/
theorem lightCondensed_lim_preservesEpimorphisms :
    (lim (J := Discrete ℕ) (C := LightCondSet.{u})).PreservesEpimorphisms where
  preserves {F G} f hf := by
    have hcomp : ∀ n : ℕ, Epi (f.app (Discrete.mk n)) := fun n ↦
      discrete_epi_app_of_epi f n
    have hpi : Epi (Limits.Pi.map (fun n : ℕ ↦ f.app (Discrete.mk n))) :=
      lightCondensed_countableProduct_exact _ hcomp
    let isoF : (∏ᶜ fun n : ℕ ↦ F.obj (Discrete.mk n)) ≅ limit F :=
      HasLimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)
    let isoG : (∏ᶜ fun n : ℕ ↦ G.obj (Discrete.mk n)) ≅ limit G :=
      HasLimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)
    have hlim : lim.map f =
        isoF.inv ≫ Limits.Pi.map (fun n : ℕ ↦ f.app (Discrete.mk n)) ≫ isoG.hom := by
      apply limit.hom_ext
      intro ⟨n⟩
      simp [isoF, isoG]
    rw [hlim]
    have : IsIso isoF.inv := isoF.isIso_inv
    have : IsIso isoG.hom := isoG.isIso_hom
    exact epi_comp' inferInstance (epi_comp' hpi inferInstance)

/-- Countable product exactness in `LightCondMod.{u} R`: countable products of epimorphisms of
light condensed `R`-modules are epimorphisms. -/
theorem lightCondensed_lightCondMod_countableProduct_exact (R : Type u) [Ring R]
    {M N : ℕ → LightCondMod.{u} R} (f : (n : ℕ) → (M n ⟶ N n))
    (hf : ∀ n, Epi (f n)) :
    Epi (Limits.Pi.map f) := by
  have : ∀ n, Epi (f n) := hf
  infer_instance

/-- Countable product exactness in `LightCondAb`: countable products of epimorphisms of light
condensed abelian groups are epimorphisms. -/
theorem lightCondensed_lightCondAb_countableProduct_exact
    {A B : ℕ → LightCondAb} (f : (n : ℕ) → (A n ⟶ B n))
    (hf : ∀ n, Epi (f n)) :
    Epi (Limits.Pi.map f) :=
  lightCondensed_lightCondMod_countableProduct_exact ℤ f hf

/-- Countable `AB4*` axiom for `LightCondMod.{u} R`: countable products form an exact functor. -/
theorem lightCondensed_lightCondMod_countableAB4Star (R : Type u) [Ring R] :
    CountableAB4Star (LightCondMod.{u} R) :=
  inferInstance

/-- Countable `AB4*` axiom for `LightCondAb`: countable products of light condensed abelian
groups are exact. -/
theorem lightCondensed_lightCondAb_countableAB4Star :
    CountableAB4Star LightCondAb :=
  inferInstance

/-- Concrete non-vacuity example: countable product of nontrivial surjective maps
`Bool → PUnit` lifted to `LightCondSet.{u}` is an effective epimorphism. -/
theorem lightCondensed_countableProduct_twoPoint_exact :
    let X : LightProfinite.{u} :=
      have : CompactSpace (ULift.{u} Bool) := Homeomorph.ulift.{u, 0}.symm.compactSpace
      have : T2Space (ULift.{u} Bool) := Homeomorph.ulift.{u, 0}.symm.t2Space
      have : TotallyDisconnectedSpace (ULift.{u} Bool) :=
        Homeomorph.ulift.{u, 0}.symm.totallyDisconnectedSpace
      have : SecondCountableTopology (ULift.{u} Bool) :=
        Homeomorph.ulift.{u, 0}.isInducing.secondCountableTopology
      LightProfinite.of (ULift.{u} Bool)
    let Y : LightProfinite.{u} := LightProfinite.of PUnit.{u + 1}
    let q : X ⟶ Y := ConcreteCategory.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩
    EffectiveEpi (Limits.Pi.map (fun _ : ℕ ↦ lightProfiniteToLightCondSet.map q)) := by
  intro X Y q
  have hq : Function.Surjective q := fun ⟨⟩ ↦ ⟨ULift.up true, rfl⟩
  have hq_epi : Epi q := (LightProfinite.epi_iff_surjective q).mpr hq
  have hcond_epi : Epi (lightProfiniteToLightCondSet.map q) :=
    lightProfiniteToLightCondSet.map_epi q
  exact lightCondensed_countableProduct_effectiveEpi _ fun _ ↦
    (lightCondensed_effectiveEpi_iff_epi _).mpr hcond_epi

/-- Concrete non-vacuity example: countable product of identity morphisms on
`natUnionInfty.{u}.toCondensed` is an effective epimorphism. -/
theorem lightCondensed_countableProduct_id_exact :
    EffectiveEpi
      (Limits.Pi.map (fun _ : ℕ ↦ 𝟙 (natUnionInfty.{u}.toCondensed))) :=
  lightCondensed_countableProduct_effectiveEpi _ fun _ ↦
    (lightCondensed_effectiveEpi_iff_epi _).mpr inferInstance

end PaperLib.Condensed.QcqsSequentialPyknotic
