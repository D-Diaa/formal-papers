/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.Condensed.Light.EffectiveEpi
public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.Condensed.Light.AB
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Sequences

/-!
# Convergent Sequences, Sequential Spaces, Countable Products, and the Cantor Surjection

This module develops foundational results for light condensed sets and light condensed modules
(`LightProfinite`, `LightCondSet`, `LightCondMod`) under standard Lean axioms:

* Characterization of the convergent-sequence light profinite space `ℕ ∪ {∞}` at all universe
  levels as the sequential limit `lim_n Fin (n + 1)` and as the classifying object for convergent
  sequences in any topological space.
* Universe-polymorphic full faithfulness of the embedding of sequential, first-countable,
  pseudometric/metrizable, and countably-seminormed locally convex spaces (including Fréchet
  spaces) into `LightCondSet`.
* Exactness of countable products in `LightProfinite`, `LightCondSet` (epimorphism preservation),
  and `LightCondMod R` (short exact sequences).
* Construction of the binary expansion surjection from Cantor space `ℕ → Bool` onto `[0, 1]` via
  `Real.fromBinary`, exhibiting an effective epimorphism in `LightCondSet` from a light profinite
  set onto a non-totally-disconnected compact Hausdorff space.

## Main definitions

- `PaperLib.Condensed.LightCondensed.finTruncDiagram`: inverse system `n ↦ Fin (n + 1)` in
  `LightProfinite.{u}`.
- `PaperLib.Condensed.LightCondensed.natUnionInftyObj`,
  `PaperLib.Condensed.LightCondensed.natUnionInftyCone`,
  `PaperLib.Condensed.LightCondensed.natUnionInftyIsLimit`: universe-polymorphic `ℕ ∪ {∞}` as the
  inverse limit of `finTruncDiagram`.
- `PaperLib.Condensed.LightCondensed.natUnionInftyConvergentSeqEquiv`,
  `PaperLib.Condensed.LightCondensed.natUnionInftyConvergentSeqEquivT2`: canonical classification
  of morphisms `natUnionInftyObj.{u}.toCondensed ⟶ X.toLightCondSet` as convergent sequences.
- `PaperLib.Condensed.LightCondensed.FirstCountableTop`,
  `PaperLib.Condensed.LightCondensed.firstCountableTopToLightCondSet`,
  `PaperLib.Condensed.LightCondensed.sequentialToLightCondSetHomEquiv`,
  `PaperLib.Condensed.LightCondensed.pseudoMetricSpaceToLightCondSetHomEquiv`,
  `PaperLib.Condensed.LightCondensed.withSeminormsCountableToLightCondSetHomEquiv`: full
  faithfulness embeddings and morphism bijections on sequential, first-countable, pseudometric, and
  countably-seminormed spaces.
- `PaperLib.Condensed.LightCondensed.lightProfinitePiObj`,
  `PaperLib.Condensed.LightCondensed.lightProfinitePiCone`,
  `PaperLib.Condensed.LightCondensed.lightProfinitePiIso`: explicit countable product model in
  `LightProfinite.{u}`.
- `PaperLib.Condensed.LightCondensed.cantorSpace`,
  `PaperLib.Condensed.LightCondensed.cantorSpaceIsoPiBool`,
  `PaperLib.Condensed.LightCondensed.cantorToUnitInterval`: universe-polymorphic Cantor space
  and its binary expansion morphism onto the unit interval.

## Main results

- `PaperLib.Condensed.LightCondensed.onePointNat_lightProfinite_convergentSeqRep`: bijection
  between condensed maps out of `natUnionInftyObj.{u}` and convergent pairs in any space `X`.
- `PaperLib.Condensed.LightCondensed.fullyFaithfulSequentialToLightCondSetUniv`,
  `PaperLib.Condensed.LightCondensed.firstCountableTop_toLightCondensed_fullyFaithful`:
  universe-polymorphic full faithfulness on sequential and first-countable spaces.
- `PaperLib.Condensed.LightCondensed.lightProfinite_pi_map_epi`,
  `PaperLib.Condensed.LightCondensed.lightProfiniteToLightCondSet_preservesCountableProducts`,
  `PaperLib.Condensed.LightCondensed.lightCondSet_pi_map_epi`,
  `PaperLib.Condensed.LightCondensed.lightCondSet_lim_preservesEpimorphisms`,
  `PaperLib.Condensed.LightCondensed.lightCondMod_hasExactCountableProducts`,
  `PaperLib.Condensed.LightCondensed.lightCondensed_countableProduct_exactness`,
  `PaperLib.Condensed.LightCondensed.lightCondMod_lim_shortExact`: exactness of countable products
  in `LightProfinite`, `LightCondSet`, and `LightCondMod`.
- `PaperLib.Condensed.LightCondensed.epi_and_effectiveEpi_cantorToUnitInterval`,
  `PaperLib.Condensed.LightCondensed.unitInterval_not_totallyDisconnected`: effective epimorphism
  from `cantorSpace.{u}` onto the non-totally-disconnected unit interval.

## References

- R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics **6**, Heldermann
  Verlag, Berlin, 1989, ISBN 3-88538-006-4, MR1039321.
- W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, New York, 1991, ISBN 0-07-054236-8,
  Zbl 0867.46001.
- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque **369** (2015),
  99–201, ISBN 978-2-85629-805-3, Zbl 1351.19001.
- P. Scholze, *Lectures on Condensed Mathematics*, 2019,
  https://www.math.uni-bonn.de/people/scholze/Condensed.pdf.

## Tags

condensed mathematics, light condensed sets, light profinite sets, sequential spaces,
Fréchet spaces, countable products, Cantor space
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace Topology Filter

namespace PaperLib.Condensed.LightCondensed

/-! ## Section 1: Convergent-sequence test object and sequence classification -/

section ConvergentSequence

private def finTruncMap {m n : ℕ} (_ : m ≤ n) :
    ULift.{u} (Fin (n + 1)) → ULift.{u} (Fin (m + 1)) :=
  fun k ↦ ⟨⟨min k.down.1 m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩⟩

private lemma finTruncMap_comp {p m n : ℕ} (hpm : p ≤ m) (hmn : m ≤ n)
    (k : ULift.{u} (Fin (n + 1))) :
    finTruncMap hpm (finTruncMap hmn k) = finTruncMap (hpm.trans hmn) k := by
  ext
  simp [finTruncMap, Nat.min_assoc, Nat.min_eq_right hpm]

private lemma finTruncMap_id (n : ℕ) (k : ULift.{u} (Fin (n + 1))) :
    finTruncMap (le_refl n) k = k := by
  ext
  simp [finTruncMap, Nat.min_eq_left (Nat.le_of_lt_succ k.down.2)]

/-- The inverse system `n ↦ Fin (n + 1)` in `LightProfinite.{u}` with truncation transition maps
`k ↦ min k m` for `m ≤ n`. -/
@[expose] noncomputable def finTruncDiagram : ℕᵒᵖ ⥤ LightProfinite.{u} where
  obj n := LightProfinite.of (ULift.{u} (Fin (n.unop + 1)))
  map _ := CompHausLike.ofHom _
    ⟨fun k ↦ ⟨⟨min k.down.1 _, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩⟩,
      continuous_of_discreteTopology⟩
  map_id n := by
    ext k
    exact congrArg Fin.val (congrArg ULift.down (finTruncMap_id n.unop k))
  map_comp f g := by
    ext k
    exact congrArg Fin.val
      (congrArg ULift.down (finTruncMap_comp (leOfHom g.unop) (leOfHom f.unop) k).symm)

/-- Object evaluation of `finTruncDiagram`. -/
theorem finTruncDiagram_obj (n : ℕᵒᵖ) :
    finTruncDiagram.{u}.obj n = LightProfinite.of (ULift.{u} (Fin (n.unop + 1))) :=
  rfl

@[simp]
theorem finTruncDiagram_map_apply {m n : ℕᵒᵖ} (f : m ⟶ n) (k : finTruncDiagram.{u}.obj m) :
    ((finTruncDiagram.{u}.map f) k).down.1 = min k.down.1 n.unop :=
  rfl

/-- The universe-polymorphic one-point compactification `ℕ ∪ {∞}` in `LightProfinite.{u}`. -/
@[expose] def natUnionInftyObj : LightProfinite.{u} :=
  let _ : CompactSpace (ULift.{u} (OnePoint ℕ)) := Homeomorph.ulift.{u, 0}.symm.compactSpace
  let _ : T2Space (ULift.{u} (OnePoint ℕ)) := Homeomorph.ulift.{u, 0}.symm.t2Space
  let _ : TotallyDisconnectedSpace (ULift.{u} (OnePoint ℕ)) :=
    Homeomorph.ulift.{u, 0}.symm.totallyDisconnectedSpace
  let _ : SecondCountableTopology (ULift.{u} (OnePoint ℕ)) :=
    Homeomorph.ulift.{u, 0}.isInducing.secondCountableTopology
  LightProfinite.of (ULift.{u} (OnePoint ℕ))

/-- Comparison isomorphism identifying `natUnionInftyObj.{0}` with
`LightProfinite.NatUnionInfty`. -/
def natUnionInftyObjZeroIso : natUnionInftyObj.{0} ≅ LightProfinite.NatUnionInfty :=
  CompHausLike.isoOfHomeo (Homeomorph.ulift : ULift.{0} (OnePoint ℕ) ≃ₜ OnePoint ℕ)

theorem natUnionInftyObjZeroIso_hom_apply (x : natUnionInftyObj.{0}) :
    natUnionInftyObjZeroIso.hom x = x.down := by
  rfl

theorem natUnionInftyObjZeroIso_inv_apply (x : LightProfinite.NatUnionInfty) :
    natUnionInftyObjZeroIso.inv x = ⟨x⟩ := by
  rfl

private def natUnionInftyProjFun (n : ℕ) : ULift.{u} (OnePoint ℕ) → ULift.{u} (Fin (n + 1)) :=
  fun x ↦ ⟨match x.down with
    | OnePoint.infty => Fin.last n
    | OnePoint.some k => ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩⟩

/-- The cone from `natUnionInftyObj.{u}` over `finTruncDiagram.{u}`. -/
@[expose] noncomputable def natUnionInftyCone : Cone (finTruncDiagram.{u}) where
  pt := natUnionInftyObj.{u}
  π :=
    { app n := ConcreteCategory.ofHom
        (ContinuousMap.mk
          (fun x : ULift.{u} (OnePoint ℕ) ↦ ⟨match x.down with
            | OnePoint.infty => Fin.last n.unop
            | OnePoint.some k =>
              ⟨min k n.unop, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩⟩)
          (by
            refine continuous_uliftUp.comp ?_
            have hcont : Continuous fun z : OnePoint ℕ ↦
                (match z with
                  | OnePoint.infty => Fin.last n.unop
                  | OnePoint.some k =>
                    ⟨min k n.unop, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
                    Fin (n.unop + 1)) := by
              rw [OnePoint.continuous_iff_from_nat]
              refine tendsto_atTop_of_eventually_const (i₀ := n.unop) fun k hk ↦ ?_
              ext
              simp [Nat.min_eq_right hk]
            exact hcont.comp continuous_uliftDown) :
          C(natUnionInftyObj.{u}, finTruncDiagram.obj n))
      naturality m n f := by
        ext ⟨x⟩
        apply ULift.ext
        apply Fin.ext
        induction x using OnePoint.rec with
        | infty =>
          change (natUnionInftyProjFun.{u} n.unop ⟨OnePoint.infty⟩).down.1 =
            (finTruncMap.{u} (leOfHom f.unop)
              (natUnionInftyProjFun.{u} m.unop ⟨OnePoint.infty⟩)).down.1
          simp [finTruncMap, natUnionInftyProjFun, Nat.min_eq_right (leOfHom f.unop)]
        | coe k =>
          change (natUnionInftyProjFun.{u} n.unop ⟨(k : OnePoint ℕ)⟩).down.1 =
            (finTruncMap.{u} (leOfHom f.unop)
              (natUnionInftyProjFun.{u} m.unop ⟨(k : OnePoint ℕ)⟩)).down.1
          simp [finTruncMap, natUnionInftyProjFun, Nat.min_assoc,
            Nat.min_eq_right (leOfHom f.unop)] }

/-- The cone point of `natUnionInftyCone.{u}` is `natUnionInftyObj.{u}`. -/
theorem natUnionInftyCone_pt : natUnionInftyCone.{u}.pt = natUnionInftyObj.{u} :=
  rfl

/-- Evaluation of `natUnionInftyCone` projections at finite natural numbers `k : ℕ`. -/
theorem natUnionInftyCone_π_app_coe (n : ℕᵒᵖ) (k : ℕ) :
    ((natUnionInftyCone.{u}.π.app n) ⟨(k : OnePoint ℕ)⟩).down.1 = min k n.unop :=
  rfl

/-- Evaluation of `natUnionInftyCone` projections at `OnePoint.infty`. -/
theorem natUnionInftyCone_π_app_infty (n : ℕᵒᵖ) :
    ((natUnionInftyCone.{u}.π.app n) ⟨OnePoint.infty⟩).down = Fin.last n.unop :=
  rfl

private lemma natUnionInftyCone_lift_injective :
    let L := LightProfinite.limitCone (finTruncDiagram.{u})
    let hL : IsLimit L := LightProfinite.limitConeIsLimit (finTruncDiagram.{u})
    Function.Injective (hL.lift natUnionInftyCone.{u}) := by
  intro L hL ⟨x⟩ ⟨y⟩ hxy
  let φ : natUnionInftyCone.{u}.pt ⟶ L.pt := hL.lift natUnionInftyCone.{u}
  have hcomp (n : ℕ) :
      (natUnionInftyProjFun.{u} n ⟨x⟩).down = (natUnionInftyProjFun.{u} n ⟨y⟩).down := by
    have h : (L.π.app ⟨n⟩ (φ ⟨x⟩)).down = (L.π.app ⟨n⟩ (φ ⟨y⟩)).down :=
      congrArg (fun p : L.pt ↦ (L.π.app ⟨n⟩ p).down) hxy
    have hfac : φ ≫ L.π.app ⟨n⟩ = natUnionInftyCone.π.app ⟨n⟩ :=
      hL.fac natUnionInftyCone.{u} ⟨n⟩
    have hfn := congrArg ULift.down (ConcreteCategory.congr_hom hfac ⟨x⟩)
    have hfn' := congrArg ULift.down (ConcreteCategory.congr_hom hfac ⟨y⟩)
    exact hfn.symm.trans (h.trans hfn')
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe m =>
      have hm := congrArg Fin.val (hcomp (m + 1))
      simp only [natUnionInftyProjFun, Nat.min_eq_left (Nat.le_succ m), Fin.val_last] at hm
      omega
  | coe k =>
    induction y using OnePoint.rec with
    | infty =>
      have hk := congrArg Fin.val (hcomp (k + 1))
      simp only [natUnionInftyProjFun, Nat.min_eq_left (Nat.le_succ k), Fin.val_last] at hk
      omega
    | coe m =>
      have hkm := congrArg Fin.val (hcomp (max k m))
      simp only [natUnionInftyProjFun, Nat.min_eq_left (le_max_left k m),
        Nat.min_eq_left (le_max_right k m)] at hkm
      rw [hkm]

private lemma natUnionInftyCone_lift_surjective :
    let L := LightProfinite.limitCone (finTruncDiagram.{u})
    let hL : IsLimit L := LightProfinite.limitConeIsLimit (finTruncDiagram.{u})
    Function.Surjective (hL.lift natUnionInftyCone.{u}) := by
  intro L hL p
  let φ : natUnionInftyCone.{u}.pt ⟶ L.pt := hL.lift natUnionInftyCone.{u}
  have hp (m n : ℕ) (hmn : m ≤ n) :
      min ((L.π.app ⟨n⟩ p).down.1) m = (L.π.app ⟨m⟩ p).down.1 := by
    have hw := ConcreteCategory.congr_hom (L.w (homOfLE hmn).op) p
    exact congrArg (fun z : ULift (Fin (m + 1)) ↦ z.down.1) hw
  by_cases h : ∃ n : ℕ, (L.π.app ⟨n⟩ p).down.1 < n
  · obtain ⟨n₀, hn₀⟩ := h
    let k : ℕ := (L.π.app ⟨n₀⟩ p).down.1
    refine ⟨⟨(k : OnePoint ℕ)⟩, Subtype.ext (funext fun ⟨n⟩ ↦ ULift.ext (Fin.ext ?_))⟩
    have hfac : φ ≫ L.π.app ⟨n⟩ = natUnionInftyCone.π.app ⟨n⟩ :=
      hL.fac natUnionInftyCone.{u} ⟨n⟩
    have hfn := congrArg (fun z : ULift (Fin (n + 1)) ↦ z.down.1)
      (ConcreteCategory.congr_hom hfac ⟨(k : OnePoint ℕ)⟩)
    have hval : (natUnionInftyProjFun.{u} n ⟨(k : OnePoint ℕ)⟩).down.1 =
        (L.π.app ⟨n⟩ p).down.1 := by
      rcases le_total n n₀ with hle | hle
      · dsimp only [natUnionInftyProjFun]
        exact hp n n₀ hle
      · have heq : (L.π.app ⟨n⟩ p).down.1 = k := by
          have := hp n₀ n hle
          omega
        have hk_le : k ≤ n := (hn₀.trans_le hle).le
        dsimp only [natUnionInftyProjFun]
        rw [heq, Nat.min_eq_left hk_le]
    exact hfn.trans hval
  · push Not at h
    refine ⟨⟨OnePoint.infty⟩, Subtype.ext (funext fun ⟨n⟩ ↦ ULift.ext (Fin.ext ?_))⟩
    have hlt : (L.π.app ⟨n⟩ p).down.1 < n + 1 := (L.π.app ⟨n⟩ p).down.2
    have hge : n ≤ (L.π.app ⟨n⟩ p).down.1 := h n
    have heq : (L.π.app ⟨n⟩ p).down.1 = n := by omega
    have hfac : φ ≫ L.π.app ⟨n⟩ = natUnionInftyCone.π.app ⟨n⟩ :=
      hL.fac natUnionInftyCone.{u} ⟨n⟩
    have hfn := congrArg (fun z : ULift (Fin (n + 1)) ↦ z.down.1)
      (ConcreteCategory.congr_hom hfac ⟨OnePoint.infty⟩)
    exact hfn.trans heq.symm

/-- `natUnionInftyCone.{u}` exhibits `natUnionInftyObj.{u}` as the inverse limit of
`finTruncDiagram.{u}` in `LightProfinite.{u}`. -/
noncomputable def natUnionInftyIsLimit : IsLimit (natUnionInftyCone.{u}) := by
  -- Step 1: Compare `natUnionInftyCone` with the canonical limit cone `LightProfinite.limitCone`.
  let L := LightProfinite.limitCone (finTruncDiagram.{u})
  let hL : IsLimit L := LightProfinite.limitConeIsLimit (finTruncDiagram.{u})
  let φ : natUnionInftyCone.{u}.pt ⟶ L.pt := hL.lift natUnionInftyCone.{u}
  -- Step 2: Conclude `φ` is an isomorphism in `LightProfinite` from continuous bijectivity.
  have hbij : Function.Bijective φ :=
    ⟨natUnionInftyCone_lift_injective, natUnionInftyCone_lift_surjective⟩
  have : IsIso φ := CompHausLike.isIso_of_bijective φ hbij
  -- Step 3: Transport the limit property along `(asIso φ).symm`.
  refine IsLimit.ofIsoLimit hL ?_
  refine Cone.ext (asIso φ).symm fun ⟨n⟩ ↦ ?_
  have hfac : φ ≫ L.π.app ⟨n⟩ = natUnionInftyCone.π.app ⟨n⟩ :=
    hL.fac natUnionInftyCone.{u} ⟨n⟩
  change L.π.app ⟨n⟩ = (asIso φ).inv ≫ natUnionInftyCone.π.app ⟨n⟩
  rw [Iso.eq_inv_comp]
  exact hfac.symm

/-- Continuous map underlying a section of `X.toLightCondSet` over `natUnionInftyObj.{u}`. -/
@[expose] noncomputable def natUnionInftySectionToMap {X : TopCat.{u}}
    (φ : natUnionInftyObj.{u}.toCondensed ⟶ X.toLightCondSet) :
    C(ULift.{u} (OnePoint ℕ), X) :=
  (coherentTopology LightProfinite.{u}).yonedaEquiv φ

/-- Embed a continuous map `OnePoint ℕ → X` as a `natUnionInftyObj.{u}`-section of
`X.toLightCondSet`. -/
@[expose] def natUnionInftyMapToSection {X : TopCat.{u}} (f : C(OnePoint ℕ, X)) :
    X.toLightCondSet.obj.obj ⟨natUnionInftyObj.{u}⟩ :=
  (f.comp ⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} (OnePoint ℕ), X))

/-- Canonical equivalence classifying morphisms
`natUnionInftyObj.{u}.toCondensed ⟶ X.toLightCondSet` for any topological space `X : TopCat.{u}`
as pairs `((u, x), hu)` where `u : ℕ → X` converges to `x : X`. -/
noncomputable def natUnionInftyConvergentSeqEquiv (X : TopCat.{u}) :
    (natUnionInftyObj.{u}.toCondensed ⟶ X.toLightCondSet) ≃
      { p : (ℕ → X) × X // Tendsto p.1 atTop (𝓝 p.2) } where
  toFun φ :=
    let f : C(ULift.{u} (OnePoint ℕ), X) := natUnionInftySectionToMap φ
    ⟨(fun n : ℕ ↦ f ⟨(n : OnePoint ℕ)⟩, f ⟨OnePoint.infty⟩),
      (OnePoint.continuous_iff_from_nat (fun z : OnePoint ℕ ↦ f ⟨z⟩)).mp
        (f.continuous.comp continuous_uliftUp)⟩
  invFun p :=
    (coherentTopology LightProfinite.{u}).yonedaEquiv.symm
      (natUnionInftyMapToSection (OnePoint.continuousMapMkNat p.1.1 p.1.2 p.2))
  left_inv φ := by
    apply (coherentTopology LightProfinite.{u}).yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change _ = natUnionInftySectionToMap φ
    ext ⟨z⟩
    induction z using OnePoint.rec with
    | infty => rfl
    | coe n => rfl
  right_inv p := by
    rcases p with ⟨⟨u, x⟩, h⟩
    exact Subtype.ext (Prod.ext rfl rfl)

/-- Map sending a light condensed morphism `natUnionInftyObj.{u}.toCondensed ⟶ X.toLightCondSet`
to its underlying convergent sequence and limit point in `X`. -/
noncomputable def natUnionInftyConvergentSeqMap (X : TopCat.{u})
    (φ : natUnionInftyObj.{u}.toCondensed ⟶ X.toLightCondSet) :
    { p : (ℕ → X) × X // Tendsto p.1 atTop (𝓝 p.2) } :=
  natUnionInftyConvergentSeqEquiv X φ

/-- Evaluation identity relating `natUnionInftyConvergentSeqMap` and
`natUnionInftyConvergentSeqEquiv`. -/
theorem natUnionInftyConvergentSeqMap_apply (X : TopCat.{u})
    (φ : natUnionInftyObj.{u}.toCondensed ⟶ X.toLightCondSet) :
    natUnionInftyConvergentSeqMap X φ = natUnionInftyConvergentSeqEquiv X φ := by
  rfl

/-- Morphisms `natUnionInftyObj.{u}.toCondensed ⟶ X.toLightCondSet` classify convergent sequences
in any topological space `X : TopCat.{u}`. -/
theorem onePointNat_lightProfinite_convergentSeqRep (X : TopCat.{u}) :
    Function.Bijective (natUnionInftyConvergentSeqMap X) :=
  (natUnionInftyConvergentSeqEquiv X).bijective

@[simp]
theorem natUnionInftyConvergentSeqEquiv_apply (X : TopCat.{u})
    (φ : natUnionInftyObj.{u}.toCondensed ⟶ X.toLightCondSet) :
    (natUnionInftyConvergentSeqEquiv X φ).1 =
      (fun n : ℕ ↦ natUnionInftySectionToMap φ ⟨(n : OnePoint ℕ)⟩,
        natUnionInftySectionToMap φ ⟨OnePoint.infty⟩) := by
  rfl

@[simp]
theorem natUnionInftyConvergentSeqEquiv_symm_apply (X : TopCat.{u})
    (p : { p : (ℕ → X) × X // Tendsto p.1 atTop (𝓝 p.2) }) :
    (natUnionInftyConvergentSeqEquiv X).symm p =
      (coherentTopology LightProfinite.{u}).yonedaEquiv.symm
        (natUnionInftyMapToSection (OnePoint.continuousMapMkNat p.1.1 p.1.2 p.2)) := by
  rfl

/-- Canonical equivalence classifying morphisms
`natUnionInftyObj.{u}.toCondensed ⟶ X.toLightCondSet` for any Hausdorff topological space
`X : TopCat.{u}` as convergent sequences in `X`. -/
noncomputable def natUnionInftyConvergentSeqEquivT2
    (X : TopCat.{u}) [T2Space X] :
    (natUnionInftyObj.{u}.toCondensed ⟶ X.toLightCondSet) ≃
      { f : ℕ → X // ∃ L, Tendsto f atTop (𝓝 L) } :=
  (natUnionInftyConvergentSeqEquiv X).trans
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun f ↦ ⟨(f.1, f.2.choose), f.2.choose_spec⟩
      left_inv := fun ⟨⟨u, x⟩, h⟩ ↦ by
        refine Subtype.ext (Prod.ext rfl ?_)
        have h' : Tendsto u atTop (𝓝 (Exists.choose (⟨x, h⟩ : ∃ L, Tendsto u atTop (𝓝 L)))) :=
          Exists.choose_spec (⟨x, h⟩ : ∃ L, Tendsto u atTop (𝓝 L))
        exact tendsto_nhds_unique h' h
      right_inv := fun ⟨f, hf⟩ ↦ rfl }

@[simp]
theorem natUnionInftyConvergentSeqEquivT2_apply (X : TopCat.{u}) [T2Space X]
    (φ : natUnionInftyObj.{u}.toCondensed ⟶ X.toLightCondSet) (n : ℕ) :
    (natUnionInftyConvergentSeqEquivT2 X φ).1 n =
      natUnionInftySectionToMap φ ⟨(n : OnePoint ℕ)⟩ := by
  rfl

@[simp]
theorem natUnionInftyConvergentSeqEquivT2_symm_apply (X : TopCat.{u}) [T2Space X]
    (f : { f : ℕ → X // ∃ L, Tendsto f atTop (𝓝 L) }) :
    (natUnionInftyConvergentSeqEquivT2 X).symm f =
      (natUnionInftyConvergentSeqEquiv X).symm ⟨(f.1, f.2.choose), f.2.choose_spec⟩ := by
  rfl

end ConvergentSequence

/-! ## Section 2: Full faithfulness for sequential, first-countable, and Fréchet spaces -/

section SequentialEmbeddings

/-- Universe-polymorphic homeomorphism `X.toLightCondSet.toTopCat ≃ₜ X` for any sequential
topological space `X : TopCat.{u}`. -/
noncomputable def sequentialAdjunctionHomeoUniv (X : TopCat.{u}) [SequentialSpace X] :
    lightCondSetToTopCat.obj X.toLightCondSet ≃ₜ X where
  toEquiv := LightCondSet.topCatAdjunctionCounitEquiv X
  continuous_toFun :=
    @ContinuousMap.continuous_toFun (lightCondSetToTopCat.obj X.toLightCondSet) X
      (lightCondSetToTopCat.obj X.toLightCondSet).str X.str
      (LightCondSet.topCatAdjunctionCounit X).hom'
  continuous_invFun := by
    apply SeqContinuous.continuous
    intro f p h
    let x : X.toLightCondSet.obj.obj ⟨natUnionInftyObj.{u}⟩ :=
      natUnionInftyMapToSection (OnePoint.continuousMapMkNat f p h)
    let η : C(natUnionInftyObj.{u}, lightCondSetToTopCat.obj X.toLightCondSet) :=
      (LightCondSet.topCatAdjunctionUnit X.toLightCondSet).hom.app ⟨natUnionInftyObj.{u}⟩ x
    have hc : Continuous (fun z : OnePoint ℕ ↦ η ⟨z⟩) :=
      η.continuous.comp continuous_uliftUp
    rw [OnePoint.continuous_iff_from_nat] at hc
    exact hc

@[simp]
theorem sequentialAdjunctionHomeoUniv_apply (X : TopCat.{u}) [SequentialSpace X]
    (x : lightCondSetToTopCat.obj X.toLightCondSet) :
    sequentialAdjunctionHomeoUniv X x = LightCondSet.topCatAdjunction.counit.app X x := by
  rfl

@[simp]
theorem sequentialAdjunctionHomeoUniv_symm_apply (X : TopCat.{u}) [SequentialSpace X] (x : X) :
    (sequentialAdjunctionHomeoUniv X).symm x =
      (LightCondSet.topCatAdjunctionCounitEquiv X).symm x := by
  rfl

/-- Universe-polymorphic counit isomorphism for `LightCondSet.sequentialAdjunction.{u}`. -/
noncomputable def sequentialAdjunctionCounitIsoUniv (X : Sequential.{u}) :
    LightCondSet.lightCondSetToSequential.obj
      (LightCondSet.sequentialToLightCondSet.obj X) ≅ X :=
  Sequential.isoOfHomeo (sequentialAdjunctionHomeoUniv X.toTop)

/-- The `.hom` component of `sequentialAdjunctionCounitIsoUniv` coincides with the counit of
`LightCondSet.sequentialAdjunction.{u}`. -/
theorem sequentialAdjunctionCounitIsoUniv_hom (X : Sequential.{u}) :
    (sequentialAdjunctionCounitIsoUniv X).hom =
      LightCondSet.sequentialAdjunction.{u}.counit.app X := by
  ext x
  rfl

/-- The counit of `LightCondSet.sequentialAdjunction.{u}` is a natural isomorphism in every
universe `u`. -/
theorem isIso_sequentialAdjunction_counit_univ :
    IsIso LightCondSet.sequentialAdjunction.{u}.counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  rw [← sequentialAdjunctionCounitIsoUniv_hom X]
  infer_instance

/-- Universe-polymorphic full faithfulness of `Sequential.{u} ⥤ LightCondSet.{u}`. -/
noncomputable def fullyFaithfulSequentialToLightCondSetUniv :
    LightCondSet.sequentialToLightCondSet.{u}.FullyFaithful :=
  have : IsIso LightCondSet.sequentialAdjunction.{u}.counit :=
    isIso_sequentialAdjunction_counit_univ.{u}
  LightCondSet.sequentialAdjunction.{u}.fullyFaithfulROfIsIsoCounit

/-- The full subcategory of `TopCat.{u}` spanned by first-countable topological spaces. -/
abbrev FirstCountableTop : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun X : TopCat.{u} ↦ FirstCountableTopology X)

/-- The canonical embedding `FirstCountableTop.{u} ⥤ LightCondSet.{u}` factoring through
`TopCat.{u}`. -/
@[expose] noncomputable def firstCountableTopToLightCondSet :
    FirstCountableTop.{u} ⥤ LightCondSet.{u} :=
  ObjectProperty.ι _ ⋙ topCatToLightCondSet.{u}

@[simp]
theorem firstCountableTopToLightCondSet_obj (X : FirstCountableTop.{u}) :
    firstCountableTopToLightCondSet.obj X = X.obj.toLightCondSet :=
  rfl

@[simp]
theorem firstCountableTopToLightCondSet_map {X Y : FirstCountableTop.{u}} (f : X ⟶ Y) :
    firstCountableTopToLightCondSet.map f = topCatToLightCondSet.map f.hom :=
  rfl

private def firstCountableToSequential : FirstCountableTop.{u} ⥤ Sequential.{u} where
  obj X :=
    have : FirstCountableTopology X.obj := X.property
    Sequential.of X.obj
  map f := InducedCategory.homMk f.hom

private def fullyFaithfulFirstCountableToSequential :
    firstCountableToSequential.{u}.FullyFaithful where
  preimage f := ObjectProperty.homMk f.hom

/-- Full faithfulness witness for `firstCountableTopToLightCondSet.{u} : FirstCountableTop.{u} ⥤
LightCondSet.{u}` across all universes `u`. -/
noncomputable def firstCountableTopToLightCondSetFullyFaithful :
    firstCountableTopToLightCondSet.{u}.FullyFaithful :=
  (fullyFaithfulFirstCountableToSequential.{u}.comp
    fullyFaithfulSequentialToLightCondSetUniv.{u}).ofIso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _))

/-- Full faithfulness of `firstCountableTopToLightCondSet.{u} : FirstCountableTop.{u} ⥤
LightCondSet.{u}` across all universes `u`. -/
theorem firstCountableTop_toLightCondensed_fullyFaithful :
    ∀ (X Y : FirstCountableTop.{u}),
      Function.Bijective (firstCountableTopToLightCondSet.{u}.map (X := X) (Y := Y)) :=
  fun _ _ ↦ ⟨fun _ _ h ↦ firstCountableTopToLightCondSetFullyFaithful.map_injective h,
    fun g ↦ ⟨firstCountableTopToLightCondSetFullyFaithful.preimage g,
      firstCountableTopToLightCondSetFullyFaithful.map_preimage g⟩⟩

/-- Embed a point `x : X` as a section of `X.toLightCondSet` over `LightProfinite.of PUnit`. -/
@[expose] def pointToPUnitSection {X : TopCat.{u}} (x : X) :
    X.toLightCondSet.obj.obj ⟨LightProfinite.of PUnit.{u + 1}⟩ :=
  (ContinuousMap.const _ x : C(LightProfinite.of PUnit.{u + 1}, X))

/-- Evaluate a section of `Y.toLightCondSet` over `LightProfinite.of PUnit` at `PUnit.unit`. -/
@[expose] def punitSectionToPoint {Y : TopCat.{u}}
    (s : Y.toLightCondSet.obj.obj ⟨LightProfinite.of PUnit.{u + 1}⟩) : Y :=
  let f : C(LightProfinite.of PUnit.{u + 1}, Y) := s
  f PUnit.unit

@[simp]
theorem punitSectionToPoint_pointToPUnitSection {X : TopCat.{u}} (x : X) :
    punitSectionToPoint (pointToPUnitSection x) = x :=
  rfl

private lemma topCatToLightCondSet_map_sequentialAdjunctionHomeoUniv_inv
    (X : TopCat.{u}) [SequentialSpace X] :
    let e : lightCondSetToTopCat.obj (topCatToLightCondSet.obj X) ≅ X :=
      TopCat.isoOfHomeo (sequentialAdjunctionHomeoUniv X)
    e.hom = LightCondSet.topCatAdjunction.counit.app X ∧
      topCatToLightCondSet.map e.inv =
        LightCondSet.topCatAdjunction.unit.app (topCatToLightCondSet.obj X) := by
  let e : lightCondSetToTopCat.obj (topCatToLightCondSet.obj X) ≅ X :=
    TopCat.isoOfHomeo (sequentialAdjunctionHomeoUniv X)
  have he : e.hom = LightCondSet.topCatAdjunction.counit.app X := by
    ext x
    rfl
  refine ⟨he, ?_⟩
  have htri : LightCondSet.topCatAdjunction.unit.app (topCatToLightCondSet.obj X) ≫
      topCatToLightCondSet.map e.hom = 𝟙 (topCatToLightCondSet.obj X) := by
    rw [he]
    exact LightCondSet.topCatAdjunction.right_triangle_components X
  calc topCatToLightCondSet.map e.inv
      = 𝟙 (topCatToLightCondSet.obj X) ≫ topCatToLightCondSet.map e.inv := by
        rw [Category.id_comp]
    _ = (LightCondSet.topCatAdjunction.unit.app (topCatToLightCondSet.obj X) ≫
          topCatToLightCondSet.map e.hom) ≫ topCatToLightCondSet.map e.inv := by
        rw [← htri]
    _ = LightCondSet.topCatAdjunction.unit.app (topCatToLightCondSet.obj X) ≫
          topCatToLightCondSet.map (e.hom ≫ e.inv) := by
        rw [Category.assoc, CategoryTheory.Functor.map_comp]
    _ = LightCondSet.topCatAdjunction.unit.app (topCatToLightCondSet.obj X) := by
        rw [e.hom_inv_id, CategoryTheory.Functor.map_id]
        exact Category.comp_id _

/-- Morphism bijection `(X.toLightCondSet ⟶ Y.toLightCondSet) ≃ C(X, Y)` whenever `X` is a
sequential space, for any topological space `Y : TopCat.{u}`. -/
noncomputable def sequentialToLightCondSetHomEquiv (X : TopCat.{u}) [SequentialSpace X]
    (Y : TopCat.{u}) : (X.toLightCondSet ⟶ Y.toLightCondSet) ≃ C(X, Y) where
  toFun φ :=
    ((TopCat.isoOfHomeo (sequentialAdjunctionHomeoUniv X)).inv ≫
      (LightCondSet.topCatAdjunction.homEquiv X.toLightCondSet Y).symm φ).hom
  invFun f := topCatToLightCondSet.map (TopCat.ofHom f)
  left_inv φ := by
    let e : lightCondSetToTopCat.obj (topCatToLightCondSet.obj X) ≅ X :=
      TopCat.isoOfHomeo (sequentialAdjunctionHomeoUniv X)
    have hunit := (topCatToLightCondSet_map_sequentialAdjunctionHomeoUniv_inv X).2
    let φ' : topCatToLightCondSet.obj X ⟶ topCatToLightCondSet.obj Y := φ
    change topCatToLightCondSet.map (e.inv ≫
      (LightCondSet.topCatAdjunction.homEquiv (topCatToLightCondSet.obj X) Y).symm φ') = φ'
    rw [CategoryTheory.Functor.map_comp, hunit, ← Adjunction.homEquiv_unit,
      Equiv.apply_symm_apply]
  right_inv f := by
    let e : lightCondSetToTopCat.obj (topCatToLightCondSet.obj X) ≅ X :=
      TopCat.isoOfHomeo (sequentialAdjunctionHomeoUniv X)
    have he := (topCatToLightCondSet_map_sequentialAdjunctionHomeoUniv_inv X).1
    have htri : LightCondSet.topCatAdjunction.unit.app (topCatToLightCondSet.obj X) ≫
        topCatToLightCondSet.map e.hom = 𝟙 (topCatToLightCondSet.obj X) := by
      rw [he]
      exact LightCondSet.topCatAdjunction.right_triangle_components X
    have hsymm : (LightCondSet.topCatAdjunction.homEquiv (topCatToLightCondSet.obj X) Y).symm
        (topCatToLightCondSet.map (TopCat.ofHom f)) = e.hom ≫ TopCat.ofHom f := by
      apply (LightCondSet.topCatAdjunction.homEquiv (topCatToLightCondSet.obj X) Y).injective
      rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp,
        ← Category.assoc, htri, Category.id_comp]
    ext x
    change (e.inv ≫
      (LightCondSet.topCatAdjunction.homEquiv (topCatToLightCondSet.obj X) Y).symm
        (topCatToLightCondSet.map (TopCat.ofHom f))) x = f x
    rw [hsymm, ← Category.assoc, e.inv_hom_id, Category.id_comp]
    rfl

@[simp]
theorem sequentialToLightCondSetHomEquiv_symm_apply (X : TopCat.{u}) [SequentialSpace X]
    (Y : TopCat.{u}) (f : C(X, Y)) :
    (sequentialToLightCondSetHomEquiv X Y).symm f =
      topCatToLightCondSet.map (TopCat.ofHom f) := by
  rfl

@[simp]
theorem sequentialToLightCondSetHomEquiv_apply (X : TopCat.{u}) [SequentialSpace X]
    (Y : TopCat.{u}) (φ : X.toLightCondSet ⟶ Y.toLightCondSet) (x : X) :
    (sequentialToLightCondSetHomEquiv X Y φ) x =
      punitSectionToPoint
        (φ.hom.app ⟨LightProfinite.of PUnit.{u + 1}⟩ (pointToPUnitSection x)) := by
  rfl

/-- Full faithfulness on all pseudometric (and hence metrizable) topological spaces into
`LightCondSet.{u}`, for arbitrary target spaces `Y : TopCat.{u}`. -/
noncomputable def pseudoMetricSpaceToLightCondSetHomEquiv (X : Type u) [PseudoMetricSpace X]
    (Y : TopCat.{u}) : ((TopCat.of X).toLightCondSet ⟶ Y.toLightCondSet) ≃ C(X, Y) :=
  sequentialToLightCondSetHomEquiv (TopCat.of X) Y

@[simp]
theorem pseudoMetricSpaceToLightCondSetHomEquiv_symm_apply (X : Type u) [PseudoMetricSpace X]
    (Y : TopCat.{u}) (f : C(X, Y)) :
    (pseudoMetricSpaceToLightCondSetHomEquiv X Y).symm f =
      topCatToLightCondSet.map (TopCat.ofHom f) := by
  rfl

@[simp]
theorem pseudoMetricSpaceToLightCondSetHomEquiv_apply (X : Type u) [PseudoMetricSpace X]
    (Y : TopCat.{u}) (φ : (TopCat.of X).toLightCondSet ⟶ Y.toLightCondSet) (x : X) :
    (pseudoMetricSpaceToLightCondSetHomEquiv X Y φ) x =
      punitSectionToPoint
        (φ.hom.app ⟨LightProfinite.of PUnit.{u + 1}⟩ (pointToPUnitSection x)) := by
  rfl

/-- Full faithfulness on all countably-seminormed locally convex spaces (in particular all Fréchet
spaces) into `LightCondSet.{u}`, via `WithSeminorms.firstCountableTopology`. -/
noncomputable def withSeminormsCountableToLightCondSetHomEquiv
    {𝕜 : Type*} {E : Type u} {ι : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [Countable ι] {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) (Y : TopCat.{u}) :
    ((TopCat.of E).toLightCondSet ⟶ Y.toLightCondSet) ≃ C(E, Y) :=
  have : FirstCountableTopology E := hp.firstCountableTopology
  sequentialToLightCondSetHomEquiv (TopCat.of E) Y

@[simp]
theorem withSeminormsCountableToLightCondSetHomEquiv_symm_apply
    {𝕜 : Type*} {E : Type u} {ι : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [Countable ι] {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) (Y : TopCat.{u})
    (f : C(E, Y)) :
    (withSeminormsCountableToLightCondSetHomEquiv hp Y).symm f =
      topCatToLightCondSet.map (TopCat.ofHom f) := by
  rfl

@[simp]
theorem withSeminormsCountableToLightCondSetHomEquiv_apply
    {𝕜 : Type*} {E : Type u} {ι : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [Countable ι] {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) (Y : TopCat.{u})
    (φ : (TopCat.of E).toLightCondSet ⟶ Y.toLightCondSet) (x : E) :
    (withSeminormsCountableToLightCondSetHomEquiv hp Y φ) x =
      punitSectionToPoint
        (φ.hom.app ⟨LightProfinite.of PUnit.{u + 1}⟩ (pointToPUnitSection x)) := by
  rfl

end SequentialEmbeddings

/-! ## Section 3: Countable product exactness in `LightProfinite`, `LightCondSet`,
  and `LightCondMod` -/

section CountableProducts

/-- Explicit object computing a countable product `∏ i, S i` in `LightProfinite.{u}`. -/
abbrev lightProfinitePiObj {ι : Type} [Countable ι] (S : ι → LightProfinite.{u}) :
    LightProfinite.{u} :=
  LightProfinite.of (∀ i : ι, S i)

/-- Explicit product fan over `S : ι → LightProfinite.{u}` with cone point
`LightProfinite.of (∀ i : ι, S i)`. -/
@[expose] noncomputable def lightProfinitePiCone {ι : Type} [Countable ι]
    (S : ι → LightProfinite.{u}) : Fan S :=
  Fan.mk (lightProfinitePiObj S) fun i ↦
    CompHausLike.ofHom _ ⟨fun x ↦ x i, continuous_apply i⟩

/-- The cone point of `lightProfinitePiCone S` is `lightProfinitePiObj S`. -/
theorem lightProfinitePiCone_pt {ι : Type} [Countable ι] (S : ι → LightProfinite.{u}) :
    (lightProfinitePiCone S).pt = lightProfinitePiObj S :=
  rfl

@[simp]
theorem lightProfinitePiCone_proj_apply {ι : Type} [Countable ι] (S : ι → LightProfinite.{u})
    (i : ι) (x : lightProfinitePiObj S) :
    ((lightProfinitePiCone S).proj i) x = x i :=
  rfl

/-- `lightProfinitePiCone S` is a limit cone in `LightProfinite.{u}`. -/
noncomputable def lightProfinitePiIsLimit {ι : Type} [Countable ι] (S : ι → LightProfinite.{u}) :
    IsLimit (lightProfinitePiCone S) :=
  Fan.IsLimit.mk _
    (fun c ↦ ConcreteCategory.ofHom
      (ContinuousMap.mk (fun (x : c.pt) i ↦ c.proj i x)
        (continuous_pi fun i ↦ (c.proj i).hom.hom.continuous) :
          C(c.pt, lightProfinitePiObj S)))
    (fun _ _ ↦ rfl)
    (fun _ _ hm ↦ by
      ext x
      funext i
      exact ConcreteCategory.congr_hom (hm i) x)

/-- Canonical isomorphism `(∏ᶜ S) ≅ LightProfinite.of (∀ i : ι, S i)` for any countable family
`S : ι → LightProfinite.{u}`. -/
noncomputable def lightProfinitePiIso {ι : Type} [Countable ι] (S : ι → LightProfinite.{u}) :
    (∏ᶜ S) ≅ lightProfinitePiObj S :=
  (limit.isLimit _).conePointUniqueUpToIso (lightProfinitePiIsLimit S)

theorem lightProfinitePiIso_hom_apply {ι : Type} [Countable ι] (S : ι → LightProfinite.{u})
    (x : (∏ᶜ S : LightProfinite.{u})) (i : ι) :
    ((lightProfinitePiIso S).hom x) i = (Pi.π S i) x :=
  ConcreteCategory.congr_hom
    (IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) (lightProfinitePiIsLimit S) ⟨i⟩) x

@[reassoc (attr := simp)]
theorem lightProfinitePiIso_inv_pi {ι : Type} [Countable ι] (S : ι → LightProfinite.{u})
    (i : ι) :
    (lightProfinitePiIso S).inv ≫ Pi.π S i =
      (lightProfinitePiCone S).proj i :=
  IsLimit.conePointUniqueUpToIso_inv_comp (limit.isLimit _) (lightProfinitePiIsLimit S) ⟨i⟩

private lemma pi_map_eq_reindex {C : Type*} [Category* C] {ι κ : Type*}
    [HasProductsOfShape ι C] [HasProductsOfShape κ C] (e : κ ≃ ι) {X Y : ι → C}
    (f : ∀ i, X i ⟶ Y i) :
    Limits.Pi.map f = (Pi.reindex e X).inv ≫
      (Limits.Pi.map fun k : κ ↦ f (e k)) ≫ (Pi.reindex e Y).hom := by
  rw [Iso.eq_inv_comp]
  apply Pi.hom_ext
  intro i
  obtain ⟨k, rfl⟩ := e.surjective i
  simp only [Category.assoc, Pi.map_π, Pi.reindex_hom_π]
  rw [← Category.assoc, Pi.reindex_hom_π]
  exact (Pi.map_π (fun k ↦ f (e k)) k).symm

private lemma epi_pi_map_of_equiv {C : Type*} [Category* C] {ι κ : Type*}
    [HasProductsOfShape ι C] [HasProductsOfShape κ C] (e : κ ≃ ι) {X Y : ι → C}
    (f : ∀ i, X i ⟶ Y i) (h : Epi (Limits.Pi.map fun k : κ ↦ f (e k))) :
    Epi (Limits.Pi.map f) := by
  rw [pi_map_eq_reindex e f]
  infer_instance

private lemma lightProfinite_pi_map_surjective_typeZero {ι : Type} [Countable ι]
    {S' S : ι → LightProfinite.{u}} (φ : ∀ i, S' i ⟶ S i)
    (hφ : ∀ i, Function.Surjective (φ i)) :
    Function.Surjective (Limits.Pi.map φ) := by
  let g : lightProfinitePiObj S' ⟶ lightProfinitePiObj S :=
    CompHausLike.ofHom _
      ⟨fun x i ↦ φ i (x i),
        continuous_pi fun i ↦ (φ i).hom.hom.continuous.comp (continuous_apply i)⟩
  have hg : Function.Surjective g := by
    intro y
    refine ⟨fun i ↦ (hφ i (y i)).choose, ?_⟩
    funext i
    exact (hφ i (y i)).choose_spec
  have hfac : Limits.Pi.map φ =
      (lightProfinitePiIso S').hom ≫ g ≫ (lightProfinitePiIso S).inv := by
    apply Pi.hom_ext
    intro i
    rw [Pi.map_π, Category.assoc, Category.assoc, lightProfinitePiIso_inv_pi]
    ext x
    change φ i ((Pi.π S' i) x) = φ i (((lightProfinitePiIso S').hom x) i)
    rw [lightProfinitePiIso_hom_apply]
  rw [hfac]
  have hbij1 : Function.Bijective (lightProfinitePiIso S').hom :=
    ConcreteCategory.bijective_of_isIso (lightProfinitePiIso S').hom
  have hbij2 : Function.Bijective (lightProfinitePiIso S).inv :=
    ConcreteCategory.bijective_of_isIso (lightProfinitePiIso S).inv
  exact hbij2.2.comp (hg.comp hbij1.2)

/-- Countable products of surjective morphisms in `LightProfinite.{u}` are surjective. -/
theorem lightProfinite_pi_map_surjective {ι : Type*} [Countable ι]
    {S' S : ι → LightProfinite.{u}} (φ : ∀ i, S' i ⟶ S i)
    (hφ : ∀ i, Function.Surjective (φ i)) :
    Function.Surjective (Limits.Pi.map φ) := by
  have : Countable (Shrink.{0} ι) := Countable.of_equiv _ (equivShrink.{0} ι)
  rw [pi_map_eq_reindex (equivShrink.{0} ι).symm φ]
  have hsurj : Function.Surjective
      (Limits.Pi.map fun k : Shrink.{0} ι ↦ φ ((equivShrink.{0} ι).symm k)) :=
    lightProfinite_pi_map_surjective_typeZero _ fun k ↦ hφ _
  have hbij1 : Function.Bijective (Pi.reindex (equivShrink.{0} ι).symm S').inv :=
    ConcreteCategory.bijective_of_isIso _
  have hbij2 : Function.Bijective (Pi.reindex (equivShrink.{0} ι).symm S).hom :=
    ConcreteCategory.bijective_of_isIso _
  exact hbij2.2.comp (hsurj.comp hbij1.2)

/-- Countable products of epimorphisms in `LightProfinite.{u}` are epimorphisms. -/
theorem lightProfinite_pi_map_epi {ι : Type*} [Countable ι]
    {S' S : ι → LightProfinite.{u}} (φ : ∀ i, S' i ⟶ S i) [∀ i, Epi (φ i)] :
    Epi (Limits.Pi.map φ) := by
  rw [LightProfinite.epi_iff_surjective]
  exact lightProfinite_pi_map_surjective φ fun i ↦
    (LightProfinite.epi_iff_surjective (φ i)).mp inferInstance

/-- `lightProfiniteToLightCondSet.{u}` preserves countable products for any countable index type
`ι : Type*`. -/
theorem lightProfiniteToLightCondSet_preservesCountableProducts
    {ι : Type*} [Countable ι] :
    PreservesLimitsOfShape (Discrete ι) lightProfiniteToLightCondSet.{u} := by
  have : Countable (Shrink.{0} ι) := Countable.of_equiv _ (equivShrink.{0} ι)
  exact preservesLimitsOfShape_of_equiv (Discrete.equivalence (equivShrink.{0} ι)).symm
    lightProfiniteToLightCondSet.{u}

private lemma lightCondSet_pi_map_epi_typeZero {ι : Type} [Countable ι]
    {X Y : ι → LightCondSet.{u}} (f : ∀ i, X i ⟶ Y i) [∀ i, Epi (f i)] :
    Epi (Limits.Pi.map f) := by
  rw [LightCondSet.epi_iff_locallySurjective_on_lightProfinite]
  intro S y
  -- Step 1: Choose local surjections `φi : S'i ⟶ S` and lifts `xi` for each coordinate `i`.
  let yHom : (coherentTopology LightProfinite.{u}).yoneda.obj S ⟶ ∏ᶜ Y :=
    (coherentTopology LightProfinite.{u}).yonedaEquiv.symm y
  let yi (i : ι) : (Y i).obj.obj ⟨S⟩ :=
    (coherentTopology LightProfinite.{u}).yonedaEquiv (yHom ≫ Pi.π Y i)
  have hloc (i : ι) : ∃ (S'i : LightProfinite.{u}) (φi : S'i ⟶ S) (_ : Function.Surjective φi)
      (xi : (X i).obj.obj ⟨S'i⟩), (f i).hom.app ⟨S'i⟩ xi = (Y i).obj.map ⟨φi⟩ (yi i) :=
    (LightCondSet.epi_iff_locallySurjective_on_lightProfinite (f i)).mp inferInstance S (yi i)
  let S'i : ι → LightProfinite.{u} := fun i ↦ (hloc i).choose
  let φi : ∀ i, S'i i ⟶ S := fun i ↦ (hloc i).choose_spec.choose
  let hφi : ∀ i, Function.Surjective (φi i) := fun i ↦ (hloc i).choose_spec.choose_spec.choose
  let xi : ∀ i, (X i).obj.obj ⟨S'i i⟩ :=
    fun i ↦ (hloc i).choose_spec.choose_spec.choose_spec.choose
  have hxi (i : ι) : (f i).hom.app ⟨S'i i⟩ (xi i) = (Y i).obj.map ⟨φi i⟩ (yi i) :=
    (hloc i).choose_spec.choose_spec.choose_spec.choose_spec
  -- Step 2: Form the countable closed fiber product `S'` over `S` inside `S × Π i, S'i i`.
  let Fset : Set (S × (∀ i : ι, S'i i)) := { p | ∀ i : ι, φi i (p.2 i) = p.1 }
  have hFclosed : IsClosed Fset := by
    have hset : Fset = ⋂ i : ι, { p : S × (∀ j : ι, S'i j) | φi i (p.2 i) = p.1 } := by
      ext p
      simp [Fset]
    rw [hset]
    refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_fst
    exact (φi i).hom.hom.continuous.comp ((continuous_apply i).comp continuous_snd)
  have : CompactSpace Fset := isCompact_iff_compactSpace.mp hFclosed.isCompact
  have : SecondCountableTopology Fset := IsInducing.subtypeVal.secondCountableTopology
  let S' : LightProfinite.{u} := LightProfinite.of Fset
  let φ : S' ⟶ S := CompHausLike.ofHom _ ⟨fun p ↦ p.1.1, continuous_fst.comp continuous_subtype_val⟩
  have hφ : Function.Surjective φ := by
    intro s
    refine ⟨⟨(s, fun i ↦ (hφi i s).choose), fun i ↦ (hφi i s).choose_spec⟩, rfl⟩
  let ψ (i : ι) : S' ⟶ S'i i :=
    CompHausLike.ofHom _ ⟨fun p ↦ p.1.2 i,
      (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)⟩
  have hcomm (i : ι) : ψ i ≫ φi i = φ := by
    ext p
    exact p.2 i
  -- Step 3: Pull back `xi` along `ψ i` and verify `xHom ≫ Pi.map f = yoneda.map φ ≫ yHom`.
  let xHom : (coherentTopology LightProfinite.{u}).yoneda.obj S' ⟶ ∏ᶜ X :=
    Pi.lift fun i ↦ (coherentTopology LightProfinite.{u}).yonedaEquiv.symm
      ((X i).obj.map ⟨ψ i⟩ (xi i))
  have hcommHom : xHom ≫ Limits.Pi.map f =
      (coherentTopology LightProfinite.{u}).yoneda.map φ ≫ yHom := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.map_π, ← Category.assoc, limit.lift_π, Fan.mk_π_app]
    apply (coherentTopology LightProfinite.{u}).yonedaEquiv.injective
    rw [GrothendieckTopology.yonedaEquiv_comp, Equiv.apply_symm_apply,
      NatTrans.naturality_apply, hxi i, ← Functor.map_comp_apply]
    have hcompop : (φi i).op ≫ (ψ i).op = φ.op := by
      rw [← op_comp, hcomm i]
    have hcomp' : (Y i).obj.map ((φi i).op ≫ (ψ i).op) (yi i) =
        (Y i).obj.map φ.op (yi i) := by
      rw [hcompop]
    change (Y i).obj.map ((φi i).op ≫ (ψ i).op) (yi i) = _
    rw [hcomp']
    have hyi : yi i = (coherentTopology LightProfinite.{u}).yonedaEquiv (yHom ≫ Pi.π Y i) := rfl
    rw [hyi, GrothendieckTopology.yonedaEquiv_naturality, Category.assoc]
  refine ⟨S', φ, hφ, (coherentTopology LightProfinite.{u}).yonedaEquiv xHom, ?_⟩
  rw [← GrothendieckTopology.yonedaEquiv_comp, hcommHom,
    ← GrothendieckTopology.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  rfl

/-- Countable products of epimorphisms in `LightCondSet.{u}` are epimorphisms. -/
theorem lightCondSet_pi_map_epi {ι : Type*} [Countable ι]
    {X Y : ι → LightCondSet.{u}} (f : ∀ i, X i ⟶ Y i) [∀ i, Epi (f i)] :
    Epi (Limits.Pi.map f) := by
  have : Countable (Shrink.{0} ι) := Countable.of_equiv _ (equivShrink.{0} ι)
  exact epi_pi_map_of_equiv (equivShrink.{0} ι).symm f (lightCondSet_pi_map_epi_typeZero _)

/-- Countable product functors `lim : (Discrete ι ⥤ LightCondSet.{u}) ⥤ LightCondSet.{u}` preserve
epimorphisms. -/
theorem lightCondSet_lim_preservesEpimorphisms (ι : Type*) [Countable ι]
    [HasLimitsOfShape (Discrete ι) LightCondSet.{u}] :
    (Limits.lim (J := Discrete ι) (C := LightCondSet.{u})).PreservesEpimorphisms where
  preserves {F G} f _ := by
    have hfac : Limits.lim.map f =
        (Pi.isoLimit F).inv ≫ Limits.Pi.map (fun i ↦ f.app ⟨i⟩) ≫ (Pi.isoLimit G).hom := by
      apply limit.hom_ext
      intro ⟨i⟩
      simp
    rw [hfac]
    have (i : ι) : Epi (f.app ⟨i⟩) := inferInstance
    have : Epi (Limits.Pi.map (fun i ↦ f.app ⟨i⟩)) := lightCondSet_pi_map_epi _
    infer_instance

/-- Sequential (`Discrete ℕ`) product functor on `LightCondSet.{u}` preserves epimorphisms. -/
theorem lightCondSet_lim_nat_preservesEpimorphisms :
    (Limits.lim (J := Discrete ℕ) (C := LightCondSet.{u})).PreservesEpimorphisms :=
  lightCondSet_lim_preservesEpimorphisms ℕ

/-- `LightCondMod.{u} R` has exact countable products of any countable shape `Discrete ι`. -/
theorem lightCondMod_hasExactCountableProducts {R : Type u} [Ring R] {ι : Type*} [Countable ι] :
    HasExactLimitsOfShape (Discrete ι) (LightCondMod.{u} R) := by
  have : Countable (Shrink.{0} ι) := Countable.of_equiv _ (equivShrink.{0} ι)
  have : HasExactLimitsOfShape (Discrete (Shrink.{0} ι)) (LightCondMod.{u} R) :=
    CountableAB4Star.ofShape (Shrink.{0} ι)
  exact HasExactLimitsOfShape.of_domain_equivalence (LightCondMod.{u} R)
    (Discrete.equivalence (equivShrink.{0} ι)).symm

private lemma funCat_shortComplex_exact {J : Type*} [Category* J] {C : Type*} [Category* C]
    [Abelian C] (S : ShortComplex (J ⥤ C))
    (hS : ∀ j : J, (S.map ((evaluation J C).obj j)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  ext j
  have hj := (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).mp (hS j)
  let ev := (evaluation J C).obj j
  have h1 : kernel.ι (ev.map S.g) =
      (PreservesKernel.iso ev S.g).inv ≫ ev.map (kernel.ι S.g) :=
    (PreservesKernel.iso_inv_ι ev S.g).symm
  have h2 : cokernel.π (ev.map S.f) =
      ev.map (cokernel.π S.f) ≫ (PreservesCokernel.iso ev S.f).hom :=
    (PreservesCokernel.π_iso_hom ev S.f).symm
  have hzero : ev.map (kernel.ι S.g) ≫ ev.map (cokernel.π S.f) = 0 := by
    change kernel.ι (ev.map S.g) ≫ cokernel.π (ev.map S.f) = 0 at hj
    rw [h1, h2] at hj
    have hmul : (PreservesKernel.iso ev S.g).inv ≫
        (ev.map (kernel.ι S.g) ≫ ev.map (cokernel.π S.f)) ≫
        (PreservesCokernel.iso ev S.f).hom = 0 := by
      simpa only [Category.assoc] using hj
    have hmul' : (ev.map (kernel.ι S.g) ≫ ev.map (cokernel.π S.f)) ≫
        (PreservesCokernel.iso ev S.f).hom = 0 := by
      rw [← cancel_epi (PreservesKernel.iso ev S.g).inv, comp_zero]
      exact hmul
    rw [← cancel_mono (PreservesCokernel.iso ev S.f).hom, zero_comp]
    exact hmul'
  rw [← ev.map_comp] at hzero
  exact hzero

private lemma discrete_piIsoLimit_inv_natTrans {C : Type*} [Category* C]
    {ι : Type*} [HasLimitsOfShape (Discrete ι) C]
    {A B : ι → C} (h : ∀ i, A i ⟶ B i)
    [HasProduct A] [HasProduct B] :
    (Pi.isoLimit (Discrete.functor A)).inv ≫ Limits.Pi.map h =
      limMap (Discrete.natTrans fun ⟨i⟩ ↦ h i) ≫
        (Pi.isoLimit (Discrete.functor B)).inv := by
  apply Pi.hom_ext
  intro i
  dsimp only
  rw [Category.assoc, Pi.map_π, Category.assoc, ← Category.assoc]
  change ((Pi.isoLimit (Discrete.functor A)).inv ≫
      Pi.π (fun j ↦ (Discrete.functor A).obj ⟨j⟩) i) ≫ h i =
    limMap (Discrete.natTrans fun x ↦ h x.as) ≫
      ((Pi.isoLimit (Discrete.functor B)).inv ≫
        Pi.π (fun j ↦ (Discrete.functor B).obj ⟨j⟩) i)
  rw [Pi.isoLimit_inv_π, Pi.isoLimit_inv_π, limMap_π]
  rfl

/-- **Countable product exactness in `LightCondMod.{u} R`**: the countable product of any
family of short exact sequences in `LightCondMod.{u} R` is short exact. -/
theorem lightCondensed_countableProduct_exactness {R : Type u} [Ring R]
    {ι : Type*} [Countable ι] (S : ι → ShortComplex (LightCondMod.{u} R))
    (hS : ∀ i, (S i).ShortExact) :
    (ShortComplex.mk (Limits.Pi.map fun i ↦ (S i).f) (Limits.Pi.map fun i ↦ (S i).g)
      (by
        apply Pi.hom_ext
        intro i
        simp [(S i).zero])).ShortExact := by
  -- Step 1: Assemble the family `S` as a short complex in the functor category `Discrete ι ⥤ ...`.
  have : HasExactLimitsOfShape (Discrete ι) (LightCondMod.{u} R) :=
    lightCondMod_hasExactCountableProducts
  let X₁ : Discrete ι ⥤ LightCondMod.{u} R := Discrete.functor fun i ↦ (S i).X₁
  let X₂ : Discrete ι ⥤ LightCondMod.{u} R := Discrete.functor fun i ↦ (S i).X₂
  let X₃ : Discrete ι ⥤ LightCondMod.{u} R := Discrete.functor fun i ↦ (S i).X₃
  let fNat : X₁ ⟶ X₂ := Discrete.natTrans fun ⟨i⟩ ↦ (S i).f
  let gNat : X₂ ⟶ X₃ := Discrete.natTrans fun ⟨i⟩ ↦ (S i).g
  let Sfun : ShortComplex (Discrete ι ⥤ LightCondMod.{u} R) :=
    ShortComplex.mk fNat gNat
      (NatTrans.ext (funext fun ⟨i⟩ ↦ by
        simp only [NatTrans.comp_app, NatTrans.app_zero, fNat, gNat, Discrete.natTrans_app]
        exact (S i).zero))
  -- Step 2: Verify `Sfun` is short exact componentwise and apply exactness of `Limits.lim`.
  have (x : Discrete ι) : Mono (fNat.app x) := (hS x.as).mono_f
  have (x : Discrete ι) : Epi (gNat.app x) := (hS x.as).epi_g
  have hmono : Mono Sfun.f := NatTrans.mono_of_mono_app fNat
  have hepi : Epi Sfun.g := NatTrans.epi_of_epi_app gNat
  have hexact : Sfun.Exact := funCat_shortComplex_exact Sfun fun ⟨i⟩ ↦
    ShortComplex.exact_of_iso
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)) (hS i).exact
  have hSfun : Sfun.ShortExact := { exact := hexact, mono_f := hmono, epi_g := hepi }
  have hlim : (Sfun.map (Limits.lim (J := Discrete ι))).ShortExact :=
    hSfun.map_of_exact Limits.lim
  -- Step 3: Transport short exactness along `Pi.isoLimit` to `Limits.Pi.map`.
  refine ShortComplex.shortExact_of_iso ?_ hlim
  exact ShortComplex.isoMk
    (Pi.isoLimit X₁).symm
    (Pi.isoLimit X₂).symm
    (Pi.isoLimit X₃).symm
    (discrete_piIsoLimit_inv_natTrans fun i ↦ (S i).f)
    (discrete_piIsoLimit_inv_natTrans fun i ↦ (S i).g)

/-- Countable limits preserve short exactness of short complexes of diagrams
`Discrete ι ⥤ LightCondMod.{u} R`. -/
theorem lightCondMod_lim_shortExact {R : Type u} [Ring R] {ι : Type*} [Countable ι]
    (S : ShortComplex (Discrete ι ⥤ LightCondMod.{u} R)) (hS : S.ShortExact) :
    (S.map (Limits.lim (J := Discrete ι))).ShortExact := by
  have : HasExactLimitsOfShape (Discrete ι) (LightCondMod.{u} R) :=
    lightCondMod_hasExactCountableProducts
  exact hS.map_of_exact Limits.lim

end CountableProducts

/-! ## Section 4: Binary expansion surjection from Cantor space to the unit interval -/

section CantorSurjection

/-- Cantor space `ℕ → Bool` as a universe-polymorphic light profinite space. -/
@[expose] def cantorSpace : LightProfinite.{u} :=
  let _ : CompactSpace (ULift.{u} (ℕ → Bool)) := Homeomorph.ulift.{u, 0}.symm.compactSpace
  let _ : T2Space (ULift.{u} (ℕ → Bool)) := Homeomorph.ulift.{u, 0}.symm.t2Space
  let _ : TotallyDisconnectedSpace (ULift.{u} (ℕ → Bool)) :=
    Homeomorph.ulift.{u, 0}.symm.totallyDisconnectedSpace
  let _ : SecondCountableTopology (ULift.{u} (ℕ → Bool)) :=
    Homeomorph.ulift.{u, 0}.isInducing.secondCountableTopology
  LightProfinite.of (ULift.{u} (ℕ → Bool))

/-- Canonical isomorphism identifying `cantorSpace.{u}` with the countable product
`∏ᶜ (fun _ : ℕ ↦ LightProfinite.of (ULift.{u} Bool))` in `LightProfinite.{u}`. -/
noncomputable def cantorSpaceIsoPiBool :
    cantorSpace.{u} ≅ ∏ᶜ (fun _ : ℕ ↦ LightProfinite.of (ULift.{u} Bool)) :=
  (CompHausLike.isoOfHomeo
    { toFun := fun x n ↦ ⟨x.down n⟩
      invFun := fun y ↦ ⟨fun n ↦ (y n).down⟩
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun n ↦
        continuous_uliftUp.comp ((continuous_apply n).comp continuous_uliftDown)
      continuous_invFun := continuous_uliftUp.comp
        (continuous_pi fun n ↦ continuous_uliftDown.comp (continuous_apply n)) }) ≪≫
    (lightProfinitePiIso (fun _ : ℕ ↦ LightProfinite.of (ULift.{u} Bool))).symm

theorem cantorSpaceIsoPiBool_hom_apply (x : cantorSpace.{u}) (n : ℕ) :
    (Pi.π (fun _ : ℕ ↦ LightProfinite.of (ULift.{u} Bool)) n
      (cantorSpaceIsoPiBool.hom x)).down = x.down n := by
  let S : ℕ → LightProfinite.{u} := fun _ ↦ LightProfinite.of (ULift.{u} Bool)
  change (Pi.π S n ((lightProfinitePiIso S).inv (fun m ↦ ⟨x.down m⟩))).down = x.down n
  rw [← CategoryTheory.comp_apply, lightProfinitePiIso_inv_pi]
  rfl

@[simp]
theorem cantorSpaceIsoPiBool_inv_apply
    (y : (∏ᶜ (fun _ : ℕ ↦ LightProfinite.of (ULift.{u} Bool)) : LightProfinite.{u})) (n : ℕ) :
    (cantorSpaceIsoPiBool.inv y).down n =
      (Pi.π (fun _ : ℕ ↦ LightProfinite.of (ULift.{u} Bool)) n y).down := by
  let S : ℕ → LightProfinite.{u} := fun _ ↦ LightProfinite.of (ULift.{u} Bool)
  change ((lightProfinitePiIso S).hom y n).down = (Pi.π S n y).down
  rw [lightProfinitePiIso_hom_apply]

/-- The continuous map `cantorSpace.{u} → ULift.{u} unitInterval` induced by `Real.fromBinary`. -/
@[expose] noncomputable def cantorToUnitIntervalMap :
    C(cantorSpace.{u}, ULift.{u} unitInterval) where
  toFun b := ⟨Real.fromBinary b.down⟩
  continuous_toFun :=
    continuous_uliftUp.comp (Real.fromBinary_continuous.comp continuous_uliftDown)

@[simp]
theorem cantorToUnitIntervalMap_apply (b : cantorSpace.{u}) :
    cantorToUnitIntervalMap b = ⟨Real.fromBinary b.down⟩ :=
  rfl

/-- The canonical morphism
`cantorSpace.{u}.toCondensed ⟶ (TopCat.of (ULift.{u} unitInterval)).toLightCondSet`
induced by binary expansion. -/
noncomputable def cantorToUnitInterval :
    cantorSpace.{u}.toCondensed ⟶ (TopCat.of (ULift.{u} unitInterval)).toLightCondSet :=
  (coherentTopology LightProfinite.{u}).yonedaEquiv.symm cantorToUnitIntervalMap

@[simp]
theorem cantorToUnitInterval_yonedaEquiv :
    (coherentTopology LightProfinite.{u}).yonedaEquiv cantorToUnitInterval.{u} =
      cantorToUnitIntervalMap.{u} := by
  dsimp only [cantorToUnitInterval]
  exact Equiv.apply_symm_apply _ _

/-- `cantorToUnitInterval.{u}` is both an epimorphism and an effective epimorphism in
`LightCondSet.{u}` from a light profinite set onto the compact Hausdorff unit interval `[0, 1]`. -/
theorem epi_and_effectiveEpi_cantorToUnitInterval :
    Epi (cantorToUnitInterval.{u}) ∧ EffectiveEpi (cantorToUnitInterval.{u}) := by
  have hepi : Epi (cantorToUnitInterval.{u}) := by
    rw [LightCondSet.epi_iff_locallySurjective_on_lightProfinite]
    intro T g
    let gMap : C(T, ULift.{u} unitInterval) := g
    let Fset : Set (T × cantorSpace.{u}) :=
      { p | gMap p.1 = ⟨Real.fromBinary p.2.down⟩ }
    have hFclosed : IsClosed Fset :=
      isClosed_eq (gMap.continuous.comp continuous_fst)
        (cantorToUnitIntervalMap.continuous.comp continuous_snd)
    have : TotallyDisconnectedSpace (ULift.{u} (ℕ → Bool)) :=
      cantorSpace.{u}.prop.1
    have : SecondCountableTopology (ULift.{u} (ℕ → Bool)) :=
      cantorSpace.{u}.prop.2
    have : CompactSpace Fset := isCompact_iff_compactSpace.mp hFclosed.isCompact
    have : SecondCountableTopology Fset := IsInducing.subtypeVal.secondCountableTopology
    let T' : LightProfinite.{u} := LightProfinite.of Fset
    let φ : T' ⟶ T :=
      CompHausLike.ofHom _ ⟨fun p ↦ p.1.1, continuous_fst.comp continuous_subtype_val⟩
    have hφ : Function.Surjective φ := by
      intro t
      obtain ⟨b, hb⟩ := Real.fromBinary_surjective (gMap t).down
      refine ⟨⟨(t, ⟨b⟩), ?_⟩, rfl⟩
      exact ULift.ext hb.symm
    let ψ : T' ⟶ cantorSpace.{u} :=
      CompHausLike.ofHom _ ⟨fun p ↦ p.1.2, continuous_snd.comp continuous_subtype_val⟩
    refine ⟨T', φ, hφ, ψ, ?_⟩
    have hcomp : cantorToUnitInterval.{u}.hom.app ⟨T'⟩ ψ =
        (TopCat.of (ULift.{u} unitInterval)).toLightCondSet.obj.map ⟨φ⟩ g := by
      change cantorToUnitIntervalMap.comp ψ.hom.hom = gMap.comp φ.hom.hom
      exact DFunLike.ext _ _ fun p ↦ p.2.symm
    exact hcomp
  exact ⟨hepi, (CategoryTheory.regularEpiOfEpi (cantorToUnitInterval.{u})).effectiveEpi⟩

/-- The unit interval `[0, 1]` is not totally disconnected. -/
theorem unitInterval_not_totallyDisconnected : ¬ TotallyDisconnectedSpace unitInterval := by
  intro _
  have : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  have : Subsingleton unitInterval := subsingleton_of_preconnected_totallyDisconnected
  have h01 : (0 : unitInterval) = 1 := Subsingleton.elim _ _
  exact zero_ne_one (congrArg Subtype.val h01)

section Examples

-- Non-vacuity check: `cantorSpace.{u}` and `natUnionInftyObj.{u}` are nonempty.
example : Nonempty cantorSpace.{u} := ⟨⟨fun _ ↦ false⟩⟩

example : Nonempty natUnionInftyObj.{u} := ⟨⟨OnePoint.infty⟩⟩

-- Concrete convergent-sequence example in `ℝ`: the harmonic sequence `n ↦ (n + 1 : ℝ)⁻¹ → 0`.
example :
    ∃ φ : natUnionInftyObj.{u}.toCondensed ⟶ (TopCat.of (ULift.{u} ℝ)).toLightCondSet,
      (natUnionInftyConvergentSeqEquiv (TopCat.of (ULift.{u} ℝ)) φ).1 =
        (fun n : ℕ ↦ ⟨(n + 1 : ℝ)⁻¹⟩, ⟨0⟩) := by
  have htend : Tendsto (fun n : ℕ ↦ (⟨(n + 1 : ℝ)⁻¹⟩ : ULift.{u} ℝ)) atTop (𝓝 ⟨0⟩) := by
    refine (continuous_uliftUp.tendsto (0 : ℝ)).comp ?_
    have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [one_div] using h
  refine ⟨(natUnionInftyConvergentSeqEquiv (TopCat.of (ULift.{u} ℝ))).symm
    ⟨(fun n : ℕ ↦ ⟨(n + 1 : ℝ)⁻¹⟩, ⟨0⟩), htend⟩, ?_⟩
  exact congrArg Subtype.val
    ((natUnionInftyConvergentSeqEquiv (TopCat.of (ULift.{u} ℝ))).apply_symm_apply
      ⟨(fun n : ℕ ↦ ⟨(n + 1 : ℝ)⁻¹⟩, ⟨0⟩), htend⟩)

end Examples

end CantorSurjection

end PaperLib.Condensed.LightCondensed
