/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarModelTheory.FullGroupAlgebra
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import TauCeti.Algebra.MonoidAlgebra.Augmentation
public import TauCeti.Analysis.Semigroups.Generation.LimitSemigroup
public import TauCeti.GroupTheory.PropertyT.KazhdanPair
public import TauCeti.RepresentationTheory.Continuous.SpectralGap
public import TauCeti.RepresentationTheory.Continuous.Unitary.OneParameter

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.CStarAlgebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.Dissipative.Basic
import TauCeti.Analysis.Semigroups.Dissipative.SkewSelfAdjoint
import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Limit
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generation.Yosida.Basic
import TauCeti.Analysis.Semigroups.Generator.Basic
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Analysis.Semigroups.Group.Generator
import TauCeti.Analysis.Semigroups.Group.InverseSemigroups
import TauCeti.Analysis.Semigroups.Group.Stone.Basic
import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.RepresentationTheory.Continuous.AlmostInvariant
import TauCeti.RepresentationTheory.Continuous.InvariantComplement
import TauCeti.RepresentationTheory.Continuous.Invariants
import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

/-!
# Full Group C⋆-Algebras, ℓ¹-Seminorm Contraction, One-Parameter Yosida Limits, and Spectral Gap

This module bridges the universal full group C⋆-algebra `CStarAlgebra.GroupCStarAlgebra` and
complex group ⋆-algebra `CStarAlgebra.GroupAlgebra`
(`PaperLib.Analysis.CStarModelTheory.FullGroupAlgebra`) with strongly continuous one-parameter
unitary groups, Stone's self-adjoint generator, Yosida limit contraction semigroups
(`TauCeti.Analysis.Semigroups`), and spectral-gap / Kazhdan-pair criteria
(`TauCeti.RepresentationTheory.Continuous`, `TauCeti.GroupTheory.PropertyT.KazhdanPair`), proved
completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.Analysis.HilleYosidaGroupCStarInterop.fullGroupCStarRep`
* `PaperLib.Analysis.HilleYosidaGroupCStarInterop.fullGroupCStar_cstarSeminorm_l1Contraction_simp`
* `PaperLib.Analysis.HilleYosidaGroupCStarInterop.realGroupHom_yosidaOneParam_toFullGroupCStar`
* `PaperLib.Analysis.HilleYosidaGroupCStarInterop.stoneSelfAdjoint_toFullGroupCStar`
* `PaperLib.Analysis.HilleYosidaGroupCStarInterop.fullGroupCStarCounit`
* `PaperLib.Analysis.HilleYosidaGroupCStarInterop.groupAlgebraLaplacian`
* `PaperLib.Analysis.HilleYosidaGroupCStarInterop.fullGroupCStar_denseSubalgebra_spectralGap_crit`
* `PaperLib.Analysis.HilleYosidaGroupCStarInterop.subgroupIsKazhdanPair_fullGroupCStar_spectralGap`
-/

public section

noncomputable section

open Filter NormedSpace Topology
open scoped CStarAlgebra InnerProductSpace NNReal Topology

namespace PaperLib.Analysis.HilleYosidaGroupCStarInterop

open TauCeti.Semigroups

universe u v w

/-! ### 1. Group-Algebra ℓ¹-Norm API, Full Group C⋆-Reps, and C⋆-Seminorm Contraction -/

section L1Contraction

private lemma mem_support_groupAlgebra_iff {G : Type*} (a : CStarAlgebra.GroupAlgebra G) (g : G) :
    g ∈ a.support ↔ a.coeff g ≠ 0 :=
  Finsupp.mem_support_iff

private lemma notMem_support_groupAlgebra_iff {G : Type*} (a : CStarAlgebra.GroupAlgebra G)
    (g : G) : g ∉ a.support ↔ a.coeff g = 0 :=
  Finsupp.notMem_support_iff

private lemma groupAlgebra_l1Norm_eq_sum_subset {G : Type*} (a : CStarAlgebra.GroupAlgebra G)
    {s : Finset G} (hsub : a.support ⊆ s) : a.l1Norm = ∑ g ∈ s, ‖a.coeff g‖ :=
  Finset.sum_subset hsub fun g _ hg ↦ by
    rw [(notMem_support_groupAlgebra_iff a g).mp hg, norm_zero]

/-- Definitional unfolding of `CStarAlgebra.GroupAlgebra.l1Norm`. -/
theorem groupAlgebra_l1Norm_def {G : Type*} (a : CStarAlgebra.GroupAlgebra G) :
    a.l1Norm = ∑ g ∈ a.support, ‖a.coeff g‖ := rfl

/-- The `ℓ¹`-norm of `0 : CStarAlgebra.GroupAlgebra G` is `0`. -/
@[simp, grind =]
theorem groupAlgebra_l1Norm_zero {G : Type*} [Group G] :
    (0 : CStarAlgebra.GroupAlgebra G).l1Norm = 0 := by
  rw [groupAlgebra_l1Norm_def]
  exact Finset.sum_eq_zero fun g _ ↦ by rw [CStarAlgebra.GroupAlgebra.coeff_zero, norm_zero]

/-- The `ℓ¹`-norm of a monomial `CStarAlgebra.GroupAlgebra.single g c` is `‖c‖`. -/
@[simp, grind =]
theorem groupAlgebra_l1Norm_single {G : Type*} [Group G] (g : G) (c : ℂ) :
    (CStarAlgebra.GroupAlgebra.single g c).l1Norm = ‖c‖ := by
  by_cases hc : c = 0
  · simp [hc]
  · have hsub : (CStarAlgebra.GroupAlgebra.single g c).support ⊆ ({g} : Finset G) := fun x hx ↦ by
      by_contra hne
      have hx' : x ≠ g := by simpa [Finset.mem_singleton] using hne
      rw [mem_support_groupAlgebra_iff] at hx
      exact hx (CStarAlgebra.GroupAlgebra.coeff_single_ne hx'.symm c)
    rw [groupAlgebra_l1Norm_eq_sum_subset _ hsub, Finset.sum_singleton,
      CStarAlgebra.GroupAlgebra.coeff_single_self]

/-- The `ℓ¹`-norm of `1 : CStarAlgebra.GroupAlgebra G` is `1`. -/
@[simp, grind =]
theorem groupAlgebra_l1Norm_one {G : Type*} [Group G] :
    (1 : CStarAlgebra.GroupAlgebra G).l1Norm = 1 := by
  rw [CStarAlgebra.GroupAlgebra.one_def, groupAlgebra_l1Norm_single, norm_one]

/-- Homogeneity of `CStarAlgebra.GroupAlgebra.l1Norm`. -/
@[simp, grind =]
theorem groupAlgebra_l1Norm_smul {G : Type*} [Group G] (c : ℂ)
    (a : CStarAlgebra.GroupAlgebra G) : (c • a).l1Norm = ‖c‖ * a.l1Norm := by
  have hsub : (c • a).support ⊆ a.support := fun g hg ↦ by
    rw [mem_support_groupAlgebra_iff, CStarAlgebra.GroupAlgebra.coeff_smul] at hg
    exact (mem_support_groupAlgebra_iff a g).mpr (right_ne_zero_of_mul hg)
  rw [groupAlgebra_l1Norm_eq_sum_subset (c • a) hsub, groupAlgebra_l1Norm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [CStarAlgebra.GroupAlgebra.coeff_smul, norm_mul]

/-- Negation invariance of `CStarAlgebra.GroupAlgebra.l1Norm`. -/
@[simp, grind =]
theorem groupAlgebra_l1Norm_neg {G : Type*} [Group G] (a : CStarAlgebra.GroupAlgebra G) :
    (-a).l1Norm = a.l1Norm := by
  simpa using groupAlgebra_l1Norm_smul (-1 : ℂ) a

/-- Triangle inequality for `CStarAlgebra.GroupAlgebra.l1Norm`. -/
theorem groupAlgebra_l1Norm_add_le {G : Type*} [Group G] (a b : CStarAlgebra.GroupAlgebra G) :
    (a + b).l1Norm ≤ a.l1Norm + b.l1Norm := by
  classical
  have hsub : (a + b).support ⊆ a.support ∪ b.support := fun g hg ↦ by
    rw [mem_support_groupAlgebra_iff, CStarAlgebra.GroupAlgebra.coeff_add] at hg
    by_contra hnot
    simp only [Finset.mem_union, not_or] at hnot
    have ha0 := (notMem_support_groupAlgebra_iff a g).mp hnot.1
    have hb0 := (notMem_support_groupAlgebra_iff b g).mp hnot.2
    exact hg (by rw [ha0, hb0, add_zero])
  rw [groupAlgebra_l1Norm_eq_sum_subset (a + b) hsub,
    groupAlgebra_l1Norm_eq_sum_subset a Finset.subset_union_left,
    groupAlgebra_l1Norm_eq_sum_subset b Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun g _ ↦ by
    rw [CStarAlgebra.GroupAlgebra.coeff_add]
    exact norm_add_le (a.coeff g) (b.coeff g)

/-- Finite-sum triangle inequality for `CStarAlgebra.GroupAlgebra.l1Norm`. -/
theorem groupAlgebra_l1Norm_sum_le {G ι : Type*} [Group G] (s : Finset ι)
    (f : ι → CStarAlgebra.GroupAlgebra G) :
    (∑ i ∈ s, f i).l1Norm ≤ ∑ i ∈ s, (f i).l1Norm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (groupAlgebra_l1Norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Characterization of `a.l1Norm = 0` on `CStarAlgebra.GroupAlgebra G`. -/
@[simp, grind =]
theorem groupAlgebra_l1Norm_eq_zero_iff {G : Type*} [Group G] (a : CStarAlgebra.GroupAlgebra G) :
    a.l1Norm = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, groupAlgebra_l1Norm_zero]⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _).mp h
  apply CStarAlgebra.GroupAlgebra.ext
  intro g
  by_cases hg : g ∈ a.support
  · exact norm_eq_zero.mp (hall g hg)
  · rw [(notMem_support_groupAlgebra_iff a g).mp hg, CStarAlgebra.GroupAlgebra.coeff_zero]

private lemma groupAlgebra_eq_sum_single {G : Type*} [Group G]
    (a : CStarAlgebra.GroupAlgebra G) :
    a = ∑ g ∈ a.support, CStarAlgebra.GroupAlgebra.single g (a.coeff g) := by
  conv_lhs => rw [CStarAlgebra.GroupAlgebra.eq_sum_support_smul_single_one a]
  exact Finset.sum_congr rfl fun g _ ↦ by
    rw [CStarAlgebra.GroupAlgebra.smul_single, mul_one]

/-- Submultiplicativity of `CStarAlgebra.GroupAlgebra.l1Norm`. -/
theorem groupAlgebra_l1Norm_mul_le {G : Type*} [Group G] (a b : CStarAlgebra.GroupAlgebra G) :
    (a * b).l1Norm ≤ a.l1Norm * b.l1Norm := by
  conv_lhs => rw [groupAlgebra_eq_sum_single a, Finset.sum_mul]
  refine (groupAlgebra_l1Norm_sum_le _ _).trans ?_
  rw [groupAlgebra_l1Norm_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  conv_lhs => rw [groupAlgebra_eq_sum_single b, Finset.mul_sum]
  refine (groupAlgebra_l1Norm_sum_le _ _).trans ?_
  rw [groupAlgebra_l1Norm_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun h _ ↦ by
    rw [CStarAlgebra.GroupAlgebra.single_mul_single, groupAlgebra_l1Norm_single, norm_mul]

/-- Involution invariance of `CStarAlgebra.GroupAlgebra.l1Norm`. -/
@[simp, grind =]
theorem groupAlgebra_l1Norm_star {G : Type*} [Group G] (a : CStarAlgebra.GroupAlgebra G) :
    (star a).l1Norm = a.l1Norm := by
  have hle : ∀ x : CStarAlgebra.GroupAlgebra G, (star x).l1Norm ≤ x.l1Norm := fun x ↦ by
    have hstar : star x = ∑ g ∈ x.support,
        CStarAlgebra.GroupAlgebra.single g⁻¹ (star (x.coeff g)) := by
      conv_lhs => rw [groupAlgebra_eq_sum_single x, star_sum]
      exact Finset.sum_congr rfl fun g _ ↦ CStarAlgebra.GroupAlgebra.star_single g (x.coeff g)
    rw [hstar]
    refine (groupAlgebra_l1Norm_sum_le _ _).trans ?_
    rw [groupAlgebra_l1Norm_def]
    exact Finset.sum_le_sum fun g _ ↦ by rw [groupAlgebra_l1Norm_single, norm_star]
  exact le_antisymm (hle a) (by simpa [star_star] using hle (star a))

/-- Contraction of `CStarAlgebra.GroupAlgebra.l1Norm` under group homomorphisms `f : G →* K`. -/
theorem groupAlgebra_l1Norm_map_le {G : Type u} {K : Type v} [Group G] [Group K]
    (f : G →* K) (a : CStarAlgebra.GroupAlgebra G) :
    (CStarAlgebra.GroupAlgebra.lift
        ((CStarAlgebra.GroupAlgebra.ofGroup K).comp f) a).l1Norm ≤ a.l1Norm := by
  conv_lhs => rw [groupAlgebra_eq_sum_single a, map_sum]
  refine (groupAlgebra_l1Norm_sum_le _ _).trans ?_
  rw [groupAlgebra_l1Norm_def]
  exact Finset.sum_le_sum fun g _ ↦ by
    rw [CStarAlgebra.GroupAlgebra.lift_single, MonoidHom.comp_apply,
      CStarAlgebra.GroupAlgebra.coe_ofGroup, CStarAlgebra.GroupAlgebra.smul_single, mul_one,
      groupAlgebra_l1Norm_single]

/-- Unitary group homomorphism `G →* unitary (H →L[ℂ] H)` underlying a unitary representation. -/
@[expose]
def repUnitaryHom {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) : G →* unitary (H →L[ℂ] H) where
  toFun g := ⟨π g, hπ.mem_unitary g⟩
  map_one' := Subtype.ext (map_one π)
  map_mul' g k := Subtype.ext (map_mul π g k)

/-- Definitional unfolding of `repUnitaryHom`. -/
theorem repUnitaryHom_def {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) :
    repUnitaryHom π hπ =
      { toFun := fun g ↦ ⟨π g, hπ.mem_unitary g⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun g k ↦ Subtype.ext (map_mul π g k) } := rfl

/-- Underlying bounded linear operator of `repUnitaryHom π hπ g` is `π g`. -/
@[simp, grind =]
theorem coe_repUnitaryHom_apply {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (g : G) :
    (repUnitaryHom π hπ g : H →L[ℂ] H) = π g := rfl

/-- Integrated ⋆-representation `CStarAlgebra.GroupCStarAlgebra G →⋆ₐ[ℂ] (H →L[ℂ] H)` lifting a
unitary continuous representation `π : ContRepresentation ℂ G H`. -/
@[expose]
def fullGroupCStarRep {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) :
    CStarAlgebra.GroupCStarAlgebra G →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  CStarAlgebra.GroupCStarAlgebra.lift (repUnitaryHom π hπ)

/-- Definitional unfolding of `fullGroupCStarRep`. -/
theorem fullGroupCStarRep_def {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) :
    fullGroupCStarRep π hπ = CStarAlgebra.GroupCStarAlgebra.lift (repUnitaryHom π hπ) := rfl

/-- Evaluation of `fullGroupCStarRep π hπ` on a generating unitary
`CStarAlgebra.GroupCStarAlgebra.ofGroup G g`. -/
@[simp, grind =]
theorem fullGroupCStarRep_ofGroup {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (g : G) :
    fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroup G g) = π g := by
  rw [fullGroupCStarRep_def, CStarAlgebra.GroupCStarAlgebra.lift_ofGroup, coe_repUnitaryHom_apply]

/-- Evaluation of `fullGroupCStarRep π hπ` on the image of `GroupAlgebra.single g c`. -/
@[simp, grind =]
theorem fullGroupCStarRep_ofGroupAlgebra_single {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (g : G) (c : ℂ) :
    fullGroupCStarRep π hπ
        (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G
          (CStarAlgebra.GroupAlgebra.single g c)) =
      c • π g := by
  rw [fullGroupCStarRep_def, CStarAlgebra.GroupCStarAlgebra.lift_ofGroupAlgebra,
    CStarAlgebra.GroupAlgebra.lift_single, coe_repUnitaryHom_apply]

/-- Pullback of `fullGroupCStarRep π hπ` along `GroupCStarAlgebra.ofGroupAlgebra G` equals
`GroupAlgebra.lift (repUnitaryHom π hπ)`. -/
theorem fullGroupCStarRep_ofGroupAlgebra_eq_lift {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (a : CStarAlgebra.GroupAlgebra G) :
    fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) =
      CStarAlgebra.GroupAlgebra.lift (repUnitaryHom π hπ) a := by
  rw [fullGroupCStarRep_def, CStarAlgebra.GroupCStarAlgebra.lift_ofGroupAlgebra]

/-- Pullback of `fullGroupCStarRep π hπ` along `GroupCStarAlgebra.map φ` equals
`fullGroupCStarRep (π.restrict φ) (hπ.restrict φ)`. -/
theorem fullGroupCStarRep_comp_map {G' : Type u} {G : Type w} [Group G'] [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (φ : G' →* G) :
    (fullGroupCStarRep π hπ).comp (CStarAlgebra.GroupCStarAlgebra.map φ) =
      fullGroupCStarRep (π.restrict φ) (hπ.restrict φ) := by
  ext g
  simp [ContRepresentation.restrict_apply]

/-- Every generating unitary `GroupCStarAlgebra.ofGroup G g` has norm `1` in
`CStarAlgebra.GroupCStarAlgebra G`. -/
@[grind =]
theorem norm_fullGroupCStar_ofGroup (G : Type u) [Group G] (g : G) :
    ‖(CStarAlgebra.GroupCStarAlgebra.ofGroup G g : CStarAlgebra.GroupCStarAlgebra G)‖ = 1 :=
  CStarRing.norm_coe_unitary (CStarAlgebra.GroupCStarAlgebra.ofGroup G g)

/-- The canonical dense embedding `GroupCStarAlgebra.ofGroupAlgebra G` is isometric on
monomials `GroupAlgebra.single g c`. -/
@[simp, grind =]
theorem norm_ofGroupAlgebra_single (G : Type u) [Group G] (g : G) (c : ℂ) :
    ‖CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G
        (CStarAlgebra.GroupAlgebra.single g c)‖ = ‖c‖ := by
  have hup : ‖CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G
      (CStarAlgebra.GroupAlgebra.single g c)‖ ≤ ‖c‖ := by
    rw [CStarAlgebra.GroupCStarAlgebra.norm_ofGroupAlgebra]
    exact (CStarAlgebra.fullGroupCStarSeminorm_le_l1Norm _).trans_eq
      (groupAlgebra_l1Norm_single g c)
  have hlo : ‖c‖ ≤ ‖CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G
      (CStarAlgebra.GroupAlgebra.single g c)‖ := by
    let triv : CStarAlgebra.GroupCStarAlgebra G →⋆ₐ[ℂ] ℂ :=
      CStarAlgebra.GroupCStarAlgebra.lift (1 : G →* unitary ℂ)
    have hnorm := NonUnitalStarAlgHom.norm_apply_le triv
      (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G
        (CStarAlgebra.GroupAlgebra.single g c))
    have hval : triv (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G
        (CStarAlgebra.GroupAlgebra.single g c)) = c := by
      simp [triv]
    simpa [hval] using hnorm
  exact le_antisymm hup hlo

/-- `ℓ¹`-contraction bound for `CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G`. -/
theorem norm_ofGroupAlgebra_le_l1 (G : Type u) [Group G] (a : CStarAlgebra.GroupAlgebra G) :
    ‖CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a‖ ≤ a.l1Norm := by
  rw [CStarAlgebra.GroupCStarAlgebra.norm_ofGroupAlgebra]
  exact CStarAlgebra.fullGroupCStarSeminorm_le_l1Norm a

/-- Every integrated unitary representation `fullGroupCStarRep π hπ` is norm-contractive. -/
theorem norm_fullGroupCStarRep_le {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (x : CStarAlgebra.GroupCStarAlgebra G) :
    ‖fullGroupCStarRep π hπ x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (fullGroupCStarRep π hπ) x

/-- Every integrated unitary representation satisfies the `ℓ¹`-contraction bound on
`CStarAlgebra.GroupAlgebra G`. -/
theorem norm_fullGroupCStarRep_ofGroupAlgebra_le_l1 {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (a : CStarAlgebra.GroupAlgebra G) :
    ‖fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a)‖ ≤ a.l1Norm :=
  (norm_fullGroupCStarRep_le π hπ _).trans (norm_ofGroupAlgebra_le_l1 G a)

/-- **Full group C⋆-algebra `ℓ¹`-seminorm contraction theorem**: for any group `G`, any unitary
representation `π` on a complex Hilbert space `H`, any C⋆-seminorm `p` on `GroupAlgebra G`, and
any C⋆-seminorm `q` on `GroupCStarAlgebra G`, `p` is bounded by `l1Norm`, `ofGroupAlgebra G` is
`ℓ¹`-contractive and isometric on singletons, `q ∘ ofGroupAlgebra G` is dominated by the C⋆-norm,
and `fullGroupCStarRep π hπ (ofGroupAlgebra G a)` is dominated by both `‖ofGroupAlgebra G a‖` and
`a.l1Norm`. -/
theorem fullGroupCStar_cstarSeminorm_l1Contraction_simp {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    {p : CStarAlgebra.GroupAlgebra G → ℝ} (hp : CStarAlgebra.IsCStarSeminorm p)
    {q : CStarAlgebra.GroupCStarAlgebra G → ℝ} (hq : CStarAlgebra.IsCStarSeminorm q)
    (a : CStarAlgebra.GroupAlgebra G) (g : G) (c : ℂ) :
    p a ≤ a.l1Norm ∧
      ‖CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a‖ ≤ a.l1Norm ∧
      q (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) ≤
        ‖CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a‖ ∧
      ‖CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G
          (CStarAlgebra.GroupAlgebra.single g c)‖ = ‖c‖ ∧
      ‖fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a)‖ ≤
        ‖CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a‖ ∧
      ‖fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a)‖ ≤
        a.l1Norm := by
  have hq_le : q (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) ≤
      ‖CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a‖ := by
    rw [CStarAlgebra.GroupCStarAlgebra.norm_ofGroupAlgebra]
    exact (hq.comp (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G)).le_fullGroupCStarSeminorm a
  exact ⟨hp.le_l1Norm a, norm_ofGroupAlgebra_le_l1 G a, hq_le,
    norm_ofGroupAlgebra_single G g c, norm_fullGroupCStarRep_le π hπ _,
    norm_fullGroupCStarRep_ofGroupAlgebra_le_l1 π hπ a⟩

/-- Any element `x : GroupCStarAlgebra G` can be approximated arbitrarily closely by the image of
an element of the dense subalgebra `CStarAlgebra.GroupAlgebra G`. -/
theorem fullGroupCStar_approx_by_groupAlgebra {G : Type u} [Group G]
    (x : CStarAlgebra.GroupCStarAlgebra G) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : CStarAlgebra.GroupAlgebra G,
      ‖CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a - x‖ < ε := by
  simpa only [dist_eq_norm, norm_sub_rev] using
    (CStarAlgebra.GroupCStarAlgebra.denseRange_ofGroupAlgebra (Γ := G)).exists_dist_lt x hε

/-- Continuous functions out of `GroupCStarAlgebra G` into a `T2Space` are uniquely determined
on the dense group algebra `CStarAlgebra.GroupAlgebra G`. -/
theorem fullGroupCStar_continuous_ext {G : Type u} [Group G] {E : Type*}
    [TopologicalSpace E] [T2Space E] {f g : CStarAlgebra.GroupCStarAlgebra G → E}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a : CStarAlgebra.GroupAlgebra G,
      f (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) =
        g (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a)) :
    f = g :=
  (CStarAlgebra.GroupCStarAlgebra.denseRange_ofGroupAlgebra (Γ := G)).equalizer hf hg (funext h)

/-- A bounded operator `T : H →L[ℂ] H` commutes with `fullGroupCStarRep π hπ` on all of
`GroupCStarAlgebra G` iff it commutes on the dense subalgebra `GroupAlgebra G` iff it commutes
with every group element `π g`. -/
theorem fullGroupCStarRep_commute_iff {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (T : H →L[ℂ] H) :
    ((∀ x : CStarAlgebra.GroupCStarAlgebra G,
        T.comp (fullGroupCStarRep π hπ x) = (fullGroupCStarRep π hπ x).comp T) ↔
      (∀ a : CStarAlgebra.GroupAlgebra G,
        T.comp (fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a)) =
          (fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a)).comp T)) ∧
    ((∀ x : CStarAlgebra.GroupCStarAlgebra G,
        T.comp (fullGroupCStarRep π hπ x) = (fullGroupCStarRep π hπ x).comp T) ↔
      (∀ g : G, T.comp (π g) = (π g).comp T)) := by
  have hgrp : (∀ x : CStarAlgebra.GroupCStarAlgebra G,
      T.comp (fullGroupCStarRep π hπ x) = (fullGroupCStarRep π hπ x).comp T) ↔
      (∀ g : G, T.comp (π g) = (π g).comp T) := by
    refine ⟨fun h g ↦ by simpa using h (CStarAlgebra.GroupCStarAlgebra.ofGroup G g), fun hg x ↦ ?_⟩
    have hcont_l : Continuous fun y : CStarAlgebra.GroupCStarAlgebra G ↦
        T.comp (fullGroupCStarRep π hπ y) :=
      (ContinuousLinearMap.compL ℂ H H H T).continuous.comp
        (map_continuous (fullGroupCStarRep π hπ))
    have hcont_r : Continuous fun y : CStarAlgebra.GroupCStarAlgebra G ↦
        (fullGroupCStarRep π hπ y).comp T :=
      ((ContinuousLinearMap.compL ℂ H H H).flip T).continuous.comp
        (map_continuous (fullGroupCStarRep π hπ))
    have heq : (fun y : CStarAlgebra.GroupCStarAlgebra G ↦ T.comp (fullGroupCStarRep π hπ y)) =
        fun y ↦ (fullGroupCStarRep π hπ y).comp T := by
      refine (CStarAlgebra.GroupCStarAlgebra.denseRange_ofGroupAlgebra (Γ := G)).equalizer
        hcont_l hcont_r (funext fun a ↦ ?_)
      dsimp only [Function.comp_apply]
      induction a using CStarAlgebra.GroupAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv =>
        rw [map_add, map_add]
        ext w
        simp only [ContinuousLinearMap.comp_apply, add_apply, map_add]
        rw [← ContinuousLinearMap.comp_apply T, ← ContinuousLinearMap.comp_apply T, hu, hv]
        simp
      | single_case g c =>
        ext w
        simp only [ContinuousLinearMap.comp_apply, fullGroupCStarRep_ofGroupAlgebra_single,
          smul_apply, map_smul]
        rw [← ContinuousLinearMap.comp_apply T (π g) w, hg g, ContinuousLinearMap.comp_apply]
    exact congrFun heq x
  refine ⟨⟨fun h a ↦ h _, fun ha ↦ hgrp.mpr fun g ↦ ?_⟩, hgrp⟩
  simpa using ha (CStarAlgebra.GroupAlgebra.single g (1 : ℂ))

end L1Contraction

/-! ### 2. One-Parameter Unitary Groups, Stone's Generator, and Yosida Limits -/

section OneParamYosida

/-- A strongly continuous unitary representation `π` of `Multiplicative ℝ` gives a unitary
`StronglyContinuousGroup` via `ContRepresentation.toStronglyContinuousGroup`. -/
theorem isUnitary_toStronglyContinuousGroup {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (Multiplicative ℝ) H) (hπ : π.IsUnitary)
    (hcont : ∀ v : H, Continuous fun g : Multiplicative ℝ ↦ π g v) :
    (π.toStronglyContinuousGroup hcont).IsUnitary := hπ.isUnitary_toStronglyContinuousGroup hcont

private def unitaryContractionSemigroup {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : StronglyContinuousGroup H) (hU : U.IsUnitary) : ContractionSemigroup H where
  toStronglyContinuousSemigroup := U.toSemigroup
  contracting t := by
    change ‖U.toSemigroup t‖ ≤ 1
    rw [U.toSemigroup_apply]
    exact hU.opNorm_le_one _

private lemma unitaryContractionSemigroup_toSCS {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : StronglyContinuousGroup H) (hU : U.IsUnitary) :
    (unitaryContractionSemigroup U hU).toStronglyContinuousSemigroup = U.toSemigroup := rfl

/-- The infinitesimal generator of `π.toStronglyContinuousGroup hcont` is densely defined,
m-dissipative, and equal to `(Complex.I • U.stoneGenerator hU).restrictScalars ℝ`. -/
theorem isMDissipative_toStronglyContinuousGroup_generator {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ (Multiplicative ℝ) H) (hπ : π.IsUnitary)
    (hcont : ∀ v : H, Continuous fun g : Multiplicative ℝ ↦ π g v) :
    let U := π.toStronglyContinuousGroup hcont
    let hU := isUnitary_toStronglyContinuousGroup π hπ hcont
    Dense (U.domain : Set H) ∧ IsMDissipative U.generator ∧
      IsSelfAdjoint (U.stoneGenerator hU) ∧
      U.generator = (Complex.I • U.stoneGenerator hU).restrictScalars ℝ := by
  intro U hU
  exact ⟨by rw [← U.coe_complexDomain hU]; exact U.dense_complexDomain hU,
    by rw [U.generator_def, ← unitaryContractionSemigroup_toSCS U hU]
       exact (unitaryContractionSemigroup U hU).isMDissipative_generator,
    U.isSelfAdjoint_stoneGenerator hU,
    by rw [← U.complexGenerator_restrictScalars hU, U.complexGenerator_eq_I_smul_stoneGenerator hU]⟩

private lemma semigroup_fixed_iff_generator_and_stone_eq_zero {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : StronglyContinuousGroup H) (hU : U.IsUnitary) (v : H) :
    ((∀ t : ℝ≥0, U.toSemigroup t v = v) ↔
      ∃ hv : v ∈ U.domain, U.generator ⟨v, U.generator_domain.symm ▸ hv⟩ = 0) ∧
    ((∃ hv : v ∈ U.domain, U.generator ⟨v, U.generator_domain.symm ▸ hv⟩ = 0) ↔
      ∃ hv : v ∈ (U.stoneGenerator hU).domain, U.stoneGenerator hU ⟨v, hv⟩ = 0) := by
  have hfix_gen : (∀ t : ℝ≥0, U.toSemigroup t v = v) ↔
      ∃ hv : v ∈ U.domain, U.generator ⟨v, U.generator_domain.symm ▸ hv⟩ = 0 := by
    refine ⟨fun hv ↦ ?_, fun ⟨hvdom, hvgen⟩ t ↦ ?_⟩
    · have htend : Tendsto (fun t : ℝ ↦ (1 / t) • (U.toSemigroup.realOperator t v - v))
          (𝓝[>] (0 : ℝ)) (𝓝 (0 : H)) := tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with t _
        rw [StronglyContinuousSemigroup.realOperator_def, hv t.toNNReal, sub_self, smul_zero]
      have hvdom : v ∈ U.toSemigroup.domain :=
        (U.toSemigroup.mem_domain_iff_tendsto v).mpr ⟨0, htend⟩
      refine ⟨U.domain_def.symm ▸ hvdom, ?_⟩
      rw [LinearPMap.congr_fun U.generator_def (U.generator_domain.symm ▸ U.domain_def.symm ▸ hvdom)
        (U.toSemigroup.generator_domain ▸ hvdom)]
      exact U.toSemigroup.generator_eq_of_tendsto hvdom htend
    · have hvdom' : v ∈ U.toSemigroup.domain := U.domain_def ▸ hvdom
      have hvgen' : U.toSemigroup.generator ⟨v, U.toSemigroup.generator_domain ▸ hvdom'⟩ = 0 :=
        (LinearPMap.congr_fun U.generator_def (U.generator_domain.symm ▸ hvdom)
          (U.toSemigroup.generator_domain ▸ hvdom')).symm.trans hvgen
      have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun u : ℝ ↦ U.toSemigroup.realOperator u v) (0 : H)
            (Set.Ici 0) s := fun s hs ↦ by
        have hd := U.toSemigroup.realOperator_hasDerivWithinAt_Ici ⟨v, hvdom'⟩ hs
        rw [U.toSemigroup.realOperator_generator_map ⟨v, hvdom'⟩] at hd
        simpa [hvgen'] using hd
      have hconst : U.toSemigroup.realOperator (t : ℝ) v = U.toSemigroup.realOperator 0 v :=
        Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Ici (0 : ℝ))
          (fun s hs ↦ (hderiv s hs).differentiableWithinAt) (fun s hs ↦ by
            rw [(hderiv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]; ext; simp)
          t.2 (le_rfl : (0 : ℝ) ∈ Set.Ici (0 : ℝ))
      rw [← U.toSemigroup.realOperator_coe t, hconst, U.toSemigroup.realOperator_zero_apply]
  have hgen_stone : U.generator = (Complex.I • U.stoneGenerator hU).restrictScalars ℝ := by
    rw [← U.complexGenerator_restrictScalars hU, U.complexGenerator_eq_I_smul_stoneGenerator hU]
  have hdom_iff : v ∈ U.domain ↔ v ∈ (U.stoneGenerator hU).domain := by
    rw [U.stoneGenerator_domain hU, U.mem_complexDomain_iff hU]
  have hdom_r : v ∈ (U.stoneGenerator hU).domain →
      v ∈ ((Complex.I • U.stoneGenerator hU).restrictScalars ℝ).domain := fun hvs ↦ by
    rw [LinearPMap.mem_restrictScalars_domain, LinearPMap.smul_domain]; exact hvs
  refine ⟨hfix_gen, ⟨fun ⟨hv, hgv⟩ ↦ ?_, fun ⟨hvs, hsg⟩ ↦ ?_⟩⟩
  · have hvs := hdom_iff.mp hv
    have hrel := LinearPMap.congr_fun hgen_stone (U.generator_domain.symm ▸ hv) (hdom_r hvs)
    rw [hgv, LinearPMap.restrictScalars_apply, LinearPMap.smul_apply] at hrel
    exact ⟨hvs, (smul_eq_zero.mp hrel.symm).resolve_left Complex.I_ne_zero⟩
  · have hv := hdom_iff.mpr hvs
    have hrel := LinearPMap.congr_fun hgen_stone (U.generator_domain.symm ▸ hv) (hdom_r hvs)
    rw [LinearPMap.restrictScalars_apply, LinearPMap.smul_apply, hsg, smul_zero] at hrel
    exact ⟨hv, hrel⟩

private lemma tendsto_yosidaLimit_reflect {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (hdense : Dense (U.generator.domain : Set H)) {t : ℝ} (ht : t ≤ 0) (v : H) :
    Tendsto (fun lambda : ℝ ↦ exp ((-t) • LinearPMap.yosidaApproximation (-U.generator) lambda) v)
      atTop (𝓝 (U t v)) := by
  have hnt : 0 ≤ -t := neg_nonneg.mpr ht
  have hneg_dense : Dense ((-U.generator).domain : Set H) := by
    rw [LinearPMap.neg_domain]; exact hdense
  have hneg_mdiss : IsMDissipative (-U.generator) := by
    rw [← U.reflect_generator, U.reflect.generator_def,
      ← unitaryContractionSemigroup_toSCS U.reflect hU.reflect]
    exact (unitaryContractionSemigroup U.reflect hU.reflect).isMDissipative_generator
  have hY_refl_eq : (hneg_mdiss.yosidaLimitSemigroup hneg_dense).toStronglyContinuousSemigroup =
      U.reflect.toSemigroup := StronglyContinuousSemigroup.eq_of_generator_eq <| by
    rw [hneg_mdiss.yosidaLimitSemigroup_generator hneg_dense, ← U.reflect_generator,
      U.reflect.generator_def]
  have heq : yosidaLimit (-U.generator) (-t) v = U t v := by
    have h1 := congrArg (fun T : StronglyContinuousSemigroup H ↦ T (-t).toNNReal v) hY_refl_eq
    change (hneg_mdiss.yosidaLimitSemigroup hneg_dense) (-t).toNNReal v =
      U.reflect.toSemigroup (-t).toNNReal v at h1
    rwa [hneg_mdiss.yosidaLimitSemigroup_apply hneg_dense (-t).toNNReal v,
      Real.coe_toNNReal (-t) hnt, U.reflect.toSemigroup_apply,
      Real.coe_toNNReal (-t) hnt, U.reflect_apply, neg_neg] at h1
  rw [← heq]
  exact hneg_mdiss.tendsto_yosidaLimit hneg_dense hnt v

/-- **One-parameter unitary group homomorphism bridge to `GroupCStarAlgebra` and Yosida limit
semigroups**: given `φ : Multiplicative ℝ →* G` and a unitary representation
`π : ContRepresentation ℂ G H` strongly continuous along `t ↦ π (φ (Multiplicative.ofAdd t)) v`,
the associated group `U := (π.restrict φ).toStronglyContinuousGroup hcont'` has densely defined
m-dissipative generator `U.generator = (Complex.I • U.stoneGenerator hU).restrictScalars ℝ`, its
Yosida limit semigroup recovers `fullGroupCStarRep π hπ`, Yosida exponentials converge strongly and
uniformly on compact intervals `[0, T]` (with reflected convergence for `t ≤ 0`), and `φ`-invariance
coincides with semigroup fixation, `ker U.generator`, and `ker (U.stoneGenerator hU)`. -/
theorem realGroupHom_yosidaOneParam_toFullGroupCStar {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (φ : Multiplicative ℝ →* G)
    (hcont : ∀ v : H, Continuous fun t : ℝ ↦ π (φ (Multiplicative.ofAdd t)) v) :
    let hcont' : ∀ v : H, Continuous fun g : Multiplicative ℝ ↦ (π.restrict φ) g v :=
      fun v ↦ (hcont v).comp continuous_toAdd
    let U := (π.restrict φ).toStronglyContinuousGroup hcont'
    let hU := isUnitary_toStronglyContinuousGroup (π.restrict φ) (hπ.restrict φ) hcont'
    ∃ (hdense : Dense (U.generator.domain : Set H)) (hmdiss : IsMDissipative U.generator),
      IsSelfAdjoint (U.stoneGenerator hU) ∧
      U.generator = (Complex.I • U.stoneGenerator hU).restrictScalars ℝ ∧
      (∀ t : ℝ, 0 ≤ t →
        (hmdiss.yosidaLimitSemigroup hdense) t.toNNReal =
          (fullGroupCStarRep π hπ
            (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G
              (CStarAlgebra.GroupAlgebra.single (φ (Multiplicative.ofAdd t))
                (1 : ℂ)))).restrictScalars ℝ) ∧
      (∀ (t : ℝ) (v : H), 0 ≤ t →
        fullGroupCStarRep π hπ
          (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G
            (CStarAlgebra.GroupAlgebra.single (φ (Multiplicative.ofAdd t)) (1 : ℂ))) v =
          yosidaLimit U.generator t v) ∧
      (∀ (t : ℝ) (v : H), 0 ≤ t →
        Tendsto (fun lambda : ℝ ↦ exp (t • LinearPMap.yosidaApproximation U.generator lambda) v)
          atTop
          (𝓝 (fullGroupCStarRep π hπ
            (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G
              (CStarAlgebra.GroupAlgebra.single (φ (Multiplicative.ofAdd t)) (1 : ℂ))) v))) ∧
      (∀ (v : H) (T : ℝ),
        TendstoUniformlyOn
          (fun lambda t : ℝ ↦ exp (t • LinearPMap.yosidaApproximation U.generator lambda) v)
          (fun t : ℝ ↦ fullGroupCStarRep π hπ
            (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G
              (CStarAlgebra.GroupAlgebra.single (φ (Multiplicative.ofAdd t)) (1 : ℂ))) v)
          atTop (Set.Icc 0 T)) ∧
      (∀ (t : ℝ) (v : H), t ≤ 0 →
        Tendsto
          (fun lambda : ℝ ↦
            exp ((-t) • LinearPMap.yosidaApproximation (-U.generator) lambda) v)
          atTop
          (𝓝 (fullGroupCStarRep π hπ
            (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G
              (CStarAlgebra.GroupAlgebra.single (φ (Multiplicative.ofAdd t)) (1 : ℂ))) v))) ∧
      (∀ v : H,
        (v ∈ (π.restrict φ).invariants ↔
          ∀ t : ℝ≥0, (hmdiss.yosidaLimitSemigroup hdense) t v = v) ∧
        (v ∈ (π.restrict φ).invariants ↔
          ∃ hv : v ∈ U.domain, U.generator ⟨v, U.generator_domain.symm ▸ hv⟩ = 0) ∧
        (v ∈ (π.restrict φ).invariants ↔
          ∃ hv : v ∈ (U.stoneGenerator hU).domain, U.stoneGenerator hU ⟨v, hv⟩ = 0)) := by
  intro hcont' U hU
  obtain ⟨hdenseU, hmdiss, hsa, hgen_stone⟩ :=
    isMDissipative_toStronglyContinuousGroup_generator (π.restrict φ) (hπ.restrict φ) hcont'
  have hdense : Dense (U.generator.domain : Set H) := by rw [U.generator_domain]; exact hdenseU
  have hY_eq : (hmdiss.yosidaLimitSemigroup hdense).toStronglyContinuousSemigroup =
      U.toSemigroup := StronglyContinuousSemigroup.eq_of_generator_eq <| by
    rw [hmdiss.yosidaLimitSemigroup_generator hdense, U.generator_def]
  have hU_rep : ∀ (t : ℝ) (v : H), U t v =
      fullGroupCStarRep π hπ
        (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G
          (CStarAlgebra.GroupAlgebra.single (φ (Multiplicative.ofAdd t)) (1 : ℂ))) v :=
    fun t v ↦ by
      rw [ContRepresentation.toStronglyContinuousGroup_apply, ContRepresentation.restrict_apply,
        fullGroupCStarRep_ofGroupAlgebra_single, one_smul]
  have hyos_eq : ∀ (t : ℝ) (v : H), 0 ≤ t →
      fullGroupCStarRep π hπ
          (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G
            (CStarAlgebra.GroupAlgebra.single (φ (Multiplicative.ofAdd t)) (1 : ℂ))) v =
        yosidaLimit U.generator t v := fun t v ht ↦ by
    have h1 := congrArg (fun T : StronglyContinuousSemigroup H ↦ T t.toNNReal v) hY_eq
    change (hmdiss.yosidaLimitSemigroup hdense) t.toNNReal v = U.toSemigroup t.toNNReal v at h1
    rw [hmdiss.yosidaLimitSemigroup_apply hdense t.toNNReal v, U.toSemigroup_apply,
      Real.coe_toNNReal t ht, hU_rep t v] at h1
    exact h1.symm
  refine ⟨hdense, hmdiss, hsa, hgen_stone,
    fun t ht ↦ ContinuousLinearMap.ext fun v ↦ by
      have h1 := congrArg (fun T : StronglyContinuousSemigroup H ↦ T t.toNNReal v) hY_eq
      change (hmdiss.yosidaLimitSemigroup hdense) t.toNNReal v = U.toSemigroup t.toNNReal v at h1
      rw [h1, U.toSemigroup_apply, Real.coe_toNNReal t ht,
        ContRepresentation.toStronglyContinuousGroup_apply, ContRepresentation.restrict_apply,
        fullGroupCStarRep_ofGroupAlgebra_single, one_smul]
      rfl,
    hyos_eq,
    fun t v ht ↦ by rw [hyos_eq t v ht]; exact hmdiss.tendsto_yosidaLimit hdense ht v,
    fun v T ↦ (hmdiss.tendstoUniformlyOn_exp_yosidaApproximation hdense v (T := T)).congr_right
      fun t ht ↦ (hyos_eq t v ht.1).symm,
    fun t v ht ↦ by rw [← hU_rep t v]; exact tendsto_yosidaLimit_reflect U hU hdense ht v,
    fun v ↦ ?_⟩
  have hfix_inv : v ∈ (π.restrict φ).invariants ↔ ∀ t : ℝ≥0, U.toSemigroup t v = v := by
    refine ⟨fun hv t ↦ ?_, fun hv g ↦ ?_⟩
    · rw [U.toSemigroup_apply, ContRepresentation.toStronglyContinuousGroup_apply]
      exact hv (Multiplicative.ofAdd (t : ℝ))
    · obtain ⟨t, rfl⟩ : ∃ t : ℝ, Multiplicative.ofAdd t = g := ⟨g.toAdd, rfl⟩
      have hpos : ∀ s : ℝ, 0 ≤ s → U s v = v := fun s hs ↦ by
        simpa [U.toSemigroup_apply, Real.coe_toNNReal s hs] using hv s.toNNReal
      rcases le_total 0 t with ht0 | ht0
      · simpa [U, ContRepresentation.toStronglyContinuousGroup_apply] using hpos t ht0
      · have hback := U.map_add_apply t (-t) v
        rw [add_neg_cancel, U.map_zero_apply, hpos (-t) (neg_nonneg.mpr ht0)] at hback
        simpa [U, ContRepresentation.toStronglyContinuousGroup_apply] using hback.symm
  have hY_fix : (∀ t : ℝ≥0, (hmdiss.yosidaLimitSemigroup hdense) t v = v) ↔
      ∀ t : ℝ≥0, U.toSemigroup t v = v := forall_congr' fun t ↦ by
    have h1 := congrArg (fun T : StronglyContinuousSemigroup H ↦ T t v) hY_eq
    change (hmdiss.yosidaLimitSemigroup hdense) t v = U.toSemigroup t v at h1
    rw [h1]
  obtain ⟨hfix_gen, hgen_stone_iff⟩ := semigroup_fixed_iff_generator_and_stone_eq_zero U hU v
  exact ⟨hfix_inv.trans hY_fix.symm, hfix_inv.trans hfix_gen,
    hfix_inv.trans (hfix_gen.trans hgen_stone_iff)⟩

/-- **Stone's theorem converse into `CStarAlgebra.GroupCStarAlgebra (Multiplicative ℝ)`**: every
self-adjoint operator `S : H →ₗ.[ℂ] H` induces a strongly continuous unitary representation `π` of
`Multiplicative ℝ` on `H` whose complex generator is `Complex.I • S` and whose integrated
group-C⋆ monomials recover the Yosida limit semigroup of `(Complex.I • S).restrictScalars ℝ`. -/
theorem stoneSelfAdjoint_toFullGroupCStar {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : H →ₗ.[ℂ] H} (hS : IsSelfAdjoint S) :
    ∃ (π : ContRepresentation ℂ (Multiplicative ℝ) H) (hπ : π.IsUnitary)
      (hcont : ∀ v : H, Continuous fun g : Multiplicative ℝ ↦ π g v),
      Dense (((Complex.I • S).restrictScalars ℝ).domain : Set H) ∧
      IsMDissipative ((Complex.I • S).restrictScalars ℝ) ∧
      (π.toStronglyContinuousGroup hcont).complexGenerator
          (isUnitary_toStronglyContinuousGroup π hπ hcont) = Complex.I • S ∧
      ∀ (t : ℝ) (v : H), 0 ≤ t →
        fullGroupCStarRep π hπ
          (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra (Multiplicative ℝ)
            (CStarAlgebra.GroupAlgebra.single (Multiplicative.ofAdd t) (1 : ℂ))) v =
          yosidaLimit ((Complex.I • S).restrictScalars ℝ) t v := by
  obtain ⟨U, hU, hUcgen⟩ := hS.exists_isUnitary_complexGenerator_eq_I_smul
  let π : ContRepresentation ℂ (Multiplicative ℝ) H := ContRepresentation.ofMonoidHom
    { toFun := fun g ↦
        { toFun := fun x ↦ U g.toAdd x
          map_add' := fun x y ↦ (U g.toAdd).map_add x y
          map_smul' := fun c x ↦ hU.map_smul g.toAdd c x
          cont := (U g.toAdd).continuous }
      map_one' := by ext x; exact U.map_zero_apply x
      map_mul' := fun g k ↦ by ext x; exact U.map_add_apply g.toAdd k.toAdd x }
  have hπ : π.IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map π).mpr fun g v ↦ hU.norm_map g.toAdd v
  have hcont : ∀ v : H, Continuous fun g : Multiplicative ℝ ↦ π g v := fun v ↦
    (U.continuous_orbit v).comp continuous_toAdd
  have hU_eq : π.toStronglyContinuousGroup hcont = U := by
    ext t v
    exact ContRepresentation.toStronglyContinuousGroup_apply π hcont t v
  have hdense : Dense (((Complex.I • S).restrictScalars ℝ).domain : Set H) := by
    have hset : (((Complex.I • S).restrictScalars ℝ).domain : Set H) = (S.domain : Set H) :=
      Set.ext fun x ↦ by
        rw [SetLike.mem_coe, SetLike.mem_coe, (Complex.I • S).mem_restrictScalars_domain ℝ,
          LinearPMap.smul_domain]
    rw [hset]
    exact hS.dense_domain
  have hmdiss : IsMDissipative ((Complex.I • S).restrictScalars ℝ) := by
    rw [LinearPMap.restrictScalars_smul]
    exact hS.isMDissipative_smul_restrictScalars Complex.I_re Complex.I_ne_zero
  have hgen_eq : U.generator = (Complex.I • S).restrictScalars ℝ := by
    rw [← U.complexGenerator_restrictScalars hU, hUcgen]
  have hY_eq : (hmdiss.yosidaLimitSemigroup hdense).toStronglyContinuousSemigroup =
      U.toSemigroup := StronglyContinuousSemigroup.eq_of_generator_eq <| by
    rw [hmdiss.yosidaLimitSemigroup_generator hdense, ← U.generator_def, hgen_eq]
  refine ⟨π, hπ, hcont, hdense, hmdiss,
    (π.toStronglyContinuousGroup hcont).complexGenerator_eq_of_generator_eq_restrictScalars
      (isUnitary_toStronglyContinuousGroup π hπ hcont) (by rw [hU_eq, hgen_eq]),
    fun t v ht ↦ ?_⟩
  rw [fullGroupCStarRep_ofGroupAlgebra_single, one_smul]
  have h1 := congrArg (fun T : StronglyContinuousSemigroup H ↦ T t.toNNReal v) hY_eq
  change (hmdiss.yosidaLimitSemigroup hdense) t.toNNReal v = U.toSemigroup t.toNNReal v at h1
  rw [hmdiss.yosidaLimitSemigroup_apply hdense t.toNNReal v, Real.coe_toNNReal t ht,
    U.toSemigroup_apply, Real.coe_toNNReal t ht] at h1
  exact h1.symm

end OneParamYosida

/-! ### 3. Counit, Group-Algebra Laplacian, and Dense-Subalgebra Spectral Gap Criteria -/

section SpectralGap

/-- Canonical augmentation/counit ⋆-homomorphism `CStarAlgebra.GroupCStarAlgebra G →⋆ₐ[ℂ] ℂ`
lifting the trivial unitary character `G →* unitary ℂ`. -/
@[expose]
def fullGroupCStarCounit (G : Type u) [Group G] :
    CStarAlgebra.GroupCStarAlgebra G →⋆ₐ[ℂ] ℂ :=
  CStarAlgebra.GroupCStarAlgebra.lift (1 : G →* unitary ℂ)

/-- Definitional unfolding of `fullGroupCStarCounit`. -/
theorem fullGroupCStarCounit_def (G : Type u) [Group G] :
    fullGroupCStarCounit G = CStarAlgebra.GroupCStarAlgebra.lift (1 : G →* unitary ℂ) := rfl

/-- `fullGroupCStarCounit G` sends every generating unitary `GroupCStarAlgebra.ofGroup G g`
to `1`. -/
@[simp, grind =]
theorem fullGroupCStarCounit_ofGroup (G : Type u) [Group G] (g : G) :
    fullGroupCStarCounit G (CStarAlgebra.GroupCStarAlgebra.ofGroup G g) = 1 := by
  rw [fullGroupCStarCounit_def, CStarAlgebra.GroupCStarAlgebra.lift_ofGroup]
  rfl

/-- `fullGroupCStarCounit G` evaluates on `ofGroupAlgebra G (single g c)` to `c`. -/
@[simp, grind =]
theorem fullGroupCStarCounit_ofGroupAlgebra_single (G : Type u) [Group G] (g : G) (c : ℂ) :
    fullGroupCStarCounit G
        (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G
          (CStarAlgebra.GroupAlgebra.single g c)) = c := by
  rw [fullGroupCStarCounit_def, CStarAlgebra.GroupCStarAlgebra.lift_ofGroupAlgebra,
    CStarAlgebra.GroupAlgebra.lift_single]
  simp

/-- `fullGroupCStarCounit G` pulls back along `GroupCStarAlgebra.ofGroupAlgebra G` to
`MonoidAlgebra.augmentation ℂ G`. -/
theorem fullGroupCStarCounit_ofGroupAlgebra_eq_augmentation (G : Type u) [Group G]
    (a : CStarAlgebra.GroupAlgebra G) :
    fullGroupCStarCounit G (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) =
      MonoidAlgebra.augmentation ℂ G a := by
  induction a using CStarAlgebra.GroupAlgebra.induction_linear with
  | zero =>
    change fullGroupCStarCounit G (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G 0) =
      MonoidAlgebra.augmentation ℂ G 0
    rw [map_zero, map_zero, map_zero]
  | add x y hx hy =>
    calc fullGroupCStarCounit G (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G (x + y))
        = fullGroupCStarCounit G (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G x) +
            fullGroupCStarCounit G (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G y) := by
          rw [map_add, map_add]
      _ = MonoidAlgebra.augmentation ℂ G x + MonoidAlgebra.augmentation ℂ G y := by rw [hx, hy]
      _ = MonoidAlgebra.augmentation ℂ G (x + y) :=
          (map_add (MonoidAlgebra.augmentation ℂ G)
            (x : MonoidAlgebra ℂ G) (y : MonoidAlgebra ℂ G)).symm
  | single_case g c =>
    rw [fullGroupCStarCounit_ofGroupAlgebra_single]
    exact (MonoidAlgebra.augmentation_single ℂ g c).symm

/-- Functoriality of `fullGroupCStarCounit` under group homomorphisms. -/
@[simp]
theorem fullGroupCStarCounit_comp_map {G : Type u} {K : Type v} [Group G] [Group K]
    (f : G →* K) :
    (fullGroupCStarCounit K).comp (CStarAlgebra.GroupCStarAlgebra.map f) =
      fullGroupCStarCounit G := by
  ext g
  simp

/-- Norm-contractivity of `fullGroupCStarCounit`. -/
theorem norm_fullGroupCStarCounit_le (G : Type u) [Group G]
    (x : CStarAlgebra.GroupCStarAlgebra G) :
    ‖fullGroupCStarCounit G x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (fullGroupCStarCounit G) x

/-- Group-algebra Laplacian `∑ g ∈ F, star (single g 1 - 1) * (single g 1 - 1)` in
`CStarAlgebra.GroupAlgebra G`. -/
@[expose]
def groupAlgebraLaplacian {G : Type u} [Group G] (F : Finset G) :
    CStarAlgebra.GroupAlgebra G :=
  ∑ g ∈ F,
    star (CStarAlgebra.GroupAlgebra.single g (1 : ℂ) - 1) *
      (CStarAlgebra.GroupAlgebra.single g (1 : ℂ) - 1)

/-- Definitional unfolding of `groupAlgebraLaplacian`. -/
theorem groupAlgebraLaplacian_def {G : Type u} [Group G] (F : Finset G) :
    groupAlgebraLaplacian F =
      ∑ g ∈ F,
        star (CStarAlgebra.GroupAlgebra.single g (1 : ℂ) - 1) *
          (CStarAlgebra.GroupAlgebra.single g (1 : ℂ) - 1) := rfl

/-- `groupAlgebraLaplacian F` is self-adjoint in `CStarAlgebra.GroupAlgebra G`. -/
theorem isSelfAdjoint_groupAlgebraLaplacian {G : Type u} [Group G] (F : Finset G) :
    IsSelfAdjoint (groupAlgebraLaplacian F) := by
  rw [IsSelfAdjoint, groupAlgebraLaplacian_def, star_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [star_mul, star_star]

/-- The image of `groupAlgebraLaplacian F` in `CStarAlgebra.GroupCStarAlgebra G` is
self-adjoint. -/
theorem isSelfAdjoint_ofGroupAlgebra_groupAlgebraLaplacian {G : Type u} [Group G]
    (F : Finset G) :
    IsSelfAdjoint
      (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G (groupAlgebraLaplacian F)) := by
  rw [IsSelfAdjoint, ← map_star, isSelfAdjoint_groupAlgebraLaplacian F]

/-- The counit `fullGroupCStarCounit G` vanishes on the image of `groupAlgebraLaplacian F`. -/
@[simp, grind =]
theorem fullGroupCStarCounit_groupAlgebraLaplacian {G : Type u} [Group G] (F : Finset G) :
    fullGroupCStarCounit G
        (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G (groupAlgebraLaplacian F)) = 0 := by
  rw [groupAlgebraLaplacian_def, map_sum, map_sum]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  rw [map_mul, map_mul, map_sub, map_sub, map_one, map_one,
    fullGroupCStarCounit_ofGroupAlgebra_single, sub_self, mul_zero]

/-- `ℓ¹`-bound `(groupAlgebraLaplacian F).l1Norm ≤ 4 * F.card`. -/
theorem groupAlgebra_l1Norm_groupAlgebraLaplacian_le {G : Type u} [Group G] (F : Finset G) :
    (groupAlgebraLaplacian F).l1Norm ≤ 4 * (F.card : ℝ) := by
  rw [groupAlgebraLaplacian_def]
  refine (groupAlgebra_l1Norm_sum_le _ _).trans ?_
  calc ∑ g ∈ F,
          (star (CStarAlgebra.GroupAlgebra.single g (1 : ℂ) - 1) *
            (CStarAlgebra.GroupAlgebra.single g (1 : ℂ) - 1)).l1Norm
      ≤ ∑ _g ∈ F, (4 : ℝ) := Finset.sum_le_sum fun g _ ↦ by
        have hsub : (CStarAlgebra.GroupAlgebra.single g (1 : ℂ) - 1).l1Norm ≤ 2 := by
          rw [sub_eq_add_neg]
          exact (groupAlgebra_l1Norm_add_le _ _).trans_eq (by simp; norm_num)
        have hstar : (star (CStarAlgebra.GroupAlgebra.single g (1 : ℂ) - 1)).l1Norm ≤ 2 := by
          rwa [groupAlgebra_l1Norm_star]
        exact ((groupAlgebra_l1Norm_mul_le _ _).trans
          (mul_le_mul hstar hsub (CStarAlgebra.GroupAlgebra.l1Norm_nonneg _)
            (by norm_num))).trans_eq (by norm_num)
    _ = 4 * (F.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Quadratic form identity for the integrated group-algebra Laplacian in `GroupCStarAlgebra G`:
`⟪v, fullGroupCStarRep π hπ (ofGroupAlgebra G (groupAlgebraLaplacian F)) v⟫_ℂ =`
`∑ g ∈ F, ‖π g v - v‖ ^ 2`. -/
theorem inner_fullGroupCStarRep_groupAlgebraLaplacian {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (F : Finset G) (v : H) :
    ⟪v, fullGroupCStarRep π hπ
        (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G (groupAlgebraLaplacian F)) v⟫_ℂ =
      ((∑ g ∈ F, ‖π g v - v‖ ^ 2 : ℝ) : ℂ) := by
  rw [groupAlgebraLaplacian_def, map_sum, map_sum, sum_apply, inner_sum]
  push_cast
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hsub : fullGroupCStarRep π hπ
      (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G
        (CStarAlgebra.GroupAlgebra.single g (1 : ℂ) - 1)) = π g - 1 := by
    rw [map_sub, map_sub, map_one, map_one, fullGroupCStarRep_ofGroupAlgebra_single, one_smul]
  rw [map_mul, map_mul, map_star, map_star, hsub, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp

/-- Characterization of `π.invariants` via `GroupCStarAlgebra G` and the dense subalgebra
`GroupAlgebra G`. -/
theorem mem_invariants_iff_forall_fullGroupCStarRep {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (v : H) :
    (v ∈ π.invariants ↔
      ∀ x : CStarAlgebra.GroupCStarAlgebra G,
        fullGroupCStarRep π hπ x v = fullGroupCStarCounit G x • v) ∧
    (v ∈ π.invariants ↔
      ∀ a : CStarAlgebra.GroupAlgebra G,
        fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) v =
          fullGroupCStarCounit G (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) • v) := by
  have hdense : v ∈ π.invariants ↔
      ∀ a : CStarAlgebra.GroupAlgebra G,
        fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) v =
          fullGroupCStarCounit G (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) • v := by
    refine ⟨fun hv a ↦ ?_, fun h ↦ (ContRepresentation.mem_invariants _).mpr fun g ↦ ?_⟩
    · induction a using CStarAlgebra.GroupAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, add_apply, ha, hb, add_smul]
      | single_case g c =>
        rw [fullGroupCStarRep_ofGroupAlgebra_single, fullGroupCStarCounit_ofGroupAlgebra_single,
          smul_apply, (ContRepresentation.mem_invariants _).mp hv g]
    · simpa using h (CStarAlgebra.GroupAlgebra.single g (1 : ℂ))
  have hfull : v ∈ π.invariants ↔
      ∀ x : CStarAlgebra.GroupCStarAlgebra G,
        fullGroupCStarRep π hπ x v = fullGroupCStarCounit G x • v := by
    refine ⟨fun hv x ↦ ?_, fun h ↦ hdense.mpr fun a ↦ h _⟩
    have hcont_l : Continuous fun y : CStarAlgebra.GroupCStarAlgebra G ↦
        fullGroupCStarRep π hπ y v :=
      (ContinuousLinearMap.apply ℂ H v).continuous.comp (map_continuous (fullGroupCStarRep π hπ))
    have hcont_r : Continuous fun y : CStarAlgebra.GroupCStarAlgebra G ↦
        fullGroupCStarCounit G y • v :=
      (map_continuous (fullGroupCStarCounit G)).smul continuous_const
    have heq : (fun y : CStarAlgebra.GroupCStarAlgebra G ↦ fullGroupCStarRep π hπ y v) =
        fun y ↦ fullGroupCStarCounit G y • v :=
      (CStarAlgebra.GroupCStarAlgebra.denseRange_ofGroupAlgebra (Γ := G)).equalizer
        hcont_l hcont_r (funext (hdense.mp hv))
    exact congrFun heq x
  exact ⟨hfull, hdense⟩

private lemma fullGroupCStarRep_sub_counit_eq {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (a : CStarAlgebra.GroupAlgebra G) (v : H) :
    fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) v -
        fullGroupCStarCounit G (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) • v =
      ∑ g ∈ a.support, a.coeff g • (π g v - v) := by
  conv_lhs =>
    rw [groupAlgebra_eq_sum_single a]
    simp only [map_sum, sum_apply, Finset.sum_smul, ← Finset.sum_sub_distrib,
      fullGroupCStarRep_ofGroupAlgebra_single, fullGroupCStarCounit_ofGroupAlgebra_single,
      smul_apply, ← smul_sub]

/-- Characterization of almost-invariant vectors via the dense subalgebra `GroupAlgebra G` and
`GroupCStarAlgebra G`. -/
theorem hasAlmostInvariantVectors_iff_fullGroupCStar {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) :
    π.HasAlmostInvariantVectors ↔
      ∀ (S : Finset (CStarAlgebra.GroupAlgebra G)) (ε : ℝ), 0 < ε →
        ∃ v : H, ‖v‖ = 1 ∧
          ∀ a ∈ S,
            ‖fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) v -
              fullGroupCStarCounit G
                (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) • v‖ < ε := by
  classical
  refine ⟨fun hai S ε hε ↦ ?_, fun h ↦ ?_⟩
  · let F : Finset G := S.biUnion fun a ↦ a.support
    let M : ℝ := 1 + ∑ a ∈ S, a.l1Norm
    have hMpos : 0 < M := add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun a _ ↦ CStarAlgebra.GroupAlgebra.l1Norm_nonneg a)
    obtain ⟨v, hv1, hvF⟩ := (ContRepresentation.hasAlmostInvariantVectors_def π).mp hai F (ε / M)
      (div_pos hε hMpos)
    refine ⟨v, hv1, fun a ha ↦ ?_⟩
    rw [fullGroupCStarRep_sub_counit_eq π hπ a v]
    refine (norm_sum_le _ _).trans_lt ?_
    calc ∑ g ∈ a.support, ‖a.coeff g • (π g v - v)‖
        = ∑ g ∈ a.support, ‖a.coeff g‖ * ‖π g v - v‖ :=
          Finset.sum_congr rfl fun g _ ↦ norm_smul _ _
      _ ≤ ∑ g ∈ a.support, ‖a.coeff g‖ * (ε / M) := Finset.sum_le_sum fun g hg ↦
          mul_le_mul_of_nonneg_left (hvF g (Finset.mem_biUnion.mpr ⟨a, ha, hg⟩)).le
            (norm_nonneg _)
      _ = a.l1Norm * (ε / M) := by rw [← Finset.sum_mul, groupAlgebra_l1Norm_def]
      _ < M * (ε / M) := mul_lt_mul_of_pos_right (by
          have := Finset.single_le_sum
            (fun y _ ↦ CStarAlgebra.GroupAlgebra.l1Norm_nonneg y) ha
          linarith) (div_pos hε hMpos)
      _ = ε := mul_div_cancel₀ _ hMpos.ne'
  · rw [ContRepresentation.hasAlmostInvariantVectors_def]
    intro F ε hε
    obtain ⟨v, hv1, hvF⟩ := h (F.image fun g ↦ CStarAlgebra.GroupAlgebra.single g (1 : ℂ)) ε hε
    exact ⟨v, hv1, fun g hg ↦ by
      simpa using hvF (CStarAlgebra.GroupAlgebra.single g (1 : ℂ))
        (Finset.mem_image_of_mem _ hg)⟩

private lemma fullGroupCStar_spectralGap_bwd {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (S : Finset (CStarAlgebra.GroupAlgebra G)) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ v ∈ π.invariantsᗮ, c * ‖v‖ ^ 2 ≤
      ∑ a ∈ S,
        ‖fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) v -
          fullGroupCStarCounit G (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) • v‖ ^ 2) :
    π.HasSpectralGap := by
  classical
  rw [ContRepresentation.hasSpectralGap_def]
  let F : Finset G := S.biUnion fun a ↦ a.support
  let M : ℝ := 1 + ∑ a ∈ S, a.l1Norm ^ 2
  have hMpos : 0 < M :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨F, M / c, div_pos hMpos hc, fun v hv ↦ ?_⟩
  have hsingle : ∀ a ∈ S,
      ‖fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) v -
          fullGroupCStarCounit G (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) • v‖ ^ 2 ≤
        a.l1Norm ^ 2 * ∑ g ∈ F, ‖π g v - v‖ ^ 2 := fun a ha ↦ by
    have hnorm_le :
        ‖fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) v -
            fullGroupCStarCounit G (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) • v‖ ≤
          ∑ g ∈ a.support, ‖a.coeff g‖ * ‖π g v - v‖ := by
      rw [fullGroupCStarRep_sub_counit_eq π hπ a v]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ ↦ by rw [norm_smul])
    have hsq_le : ∑ g ∈ a.support, ‖a.coeff g‖ ^ 2 ≤ a.l1Norm ^ 2 := by
      rw [groupAlgebra_l1Norm_def]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    calc ‖fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) v -
            fullGroupCStarCounit G (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) • v‖ ^ 2
        ≤ (∑ g ∈ a.support, ‖a.coeff g‖ * ‖π g v - v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ (∑ g ∈ a.support, ‖a.coeff g‖ ^ 2) *
            (∑ g ∈ a.support, ‖π g v - v‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ a.l1Norm ^ 2 * ∑ g ∈ F, ‖π g v - v‖ ^ 2 :=
          mul_le_mul hsq_le (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_biUnion_of_mem (fun x : CStarAlgebra.GroupAlgebra G ↦ x.support) ha)
            fun _ _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  have htot := (hgap v hv).trans (Finset.sum_le_sum hsingle)
  rw [← Finset.sum_mul] at htot
  have hres := htot.trans (mul_le_mul_of_nonneg_right (by linarith : ∑ a ∈ S, a.l1Norm ^ 2 ≤ M)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm (‖v‖ ^ 2) c]
  exact hres

/-- **Dense-subalgebra spectral-gap criterion in `CStarAlgebra.GroupCStarAlgebra G`**: `List.TFAE`
relating `π.HasSpectralGap`, absence of almost-invariant vectors on `π.invariantsᗮ`, coercivity of
the integrated Laplacian `fullGroupCStarRep π hπ (ofGroupAlgebra G (groupAlgebraLaplacian F))`, and
coercivity over a finite subset `S ⊆ GroupAlgebra G` relative to `fullGroupCStarCounit`. -/
theorem fullGroupCStar_denseSubalgebra_spectralGap_crit {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) :
    List.TFAE
      [π.HasSpectralGap,
       ¬ hπ.invariantsOrthogonal.HasAlmostInvariantVectors,
       ∃ (F : Finset G) (c : ℝ), 0 < c ∧ ∀ v ∈ π.invariantsᗮ,
         c * ‖v‖ ^ 2 ≤ (⟪v, fullGroupCStarRep π hπ
           (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G (groupAlgebraLaplacian F)) v⟫_ℂ).re,
       ∃ (S : Finset (CStarAlgebra.GroupAlgebra G)) (c : ℝ), 0 < c ∧ ∀ v ∈ π.invariantsᗮ,
         c * ‖v‖ ^ 2 ≤
           ∑ a ∈ S,
             ‖fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) v -
               fullGroupCStarCounit G
                 (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) • v‖ ^ 2] := by
  have h12 := π.hasSpectralGap_iff_not_hasAlmostInvariantVectors hπ
  have h13 : π.HasSpectralGap ↔
      ∃ (F : Finset G) (c : ℝ), 0 < c ∧ ∀ v ∈ π.invariantsᗮ,
        c * ‖v‖ ^ 2 ≤ (⟪v, fullGroupCStarRep π hπ
          (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G (groupAlgebraLaplacian F)) v⟫_ℂ).re := by
    rw [ContRepresentation.hasSpectralGap_def]
    refine ⟨fun ⟨F, C, hC, hgap⟩ ↦ ⟨F, C⁻¹, inv_pos.mpr hC, fun v hv ↦ ?_⟩,
        fun ⟨F, c, hc, hgap⟩ ↦ ⟨F, c⁻¹, inv_pos.mpr hc, fun v hv ↦ ?_⟩⟩
    · rw [inner_fullGroupCStarRep_groupAlgebraLaplacian π hπ F v, Complex.ofReal_re]
      exact (inv_mul_le_iff₀ hC).mpr (hgap v hv)
    · have h := hgap v hv
      rw [inner_fullGroupCStarRep_groupAlgebraLaplacian π hπ F v, Complex.ofReal_re] at h
      calc ‖v‖ ^ 2 = c⁻¹ * (c * ‖v‖ ^ 2) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * ∑ g ∈ F, ‖π g v - v‖ ^ 2 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)
  have h14 : π.HasSpectralGap ↔
      ∃ (S : Finset (CStarAlgebra.GroupAlgebra G)) (c : ℝ), 0 < c ∧ ∀ v ∈ π.invariantsᗮ,
        c * ‖v‖ ^ 2 ≤
          ∑ a ∈ S,
            ‖fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) v -
              fullGroupCStarCounit G
                (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) • v‖ ^ 2 := by
    classical
    refine ⟨fun hsp ↦ ?_, fun ⟨S, c, hc, hgap⟩ ↦ fullGroupCStar_spectralGap_bwd π hπ S hc hgap⟩
    obtain ⟨F, C, hC, hgap⟩ := (ContRepresentation.hasSpectralGap_def π).mp hsp
    refine ⟨F.image fun g ↦ CStarAlgebra.GroupAlgebra.single g (1 : ℂ), C⁻¹,
      inv_pos.mpr hC, fun v hv ↦ ?_⟩
    have hsum_eq : ∑ a ∈ F.image (fun g ↦ CStarAlgebra.GroupAlgebra.single g (1 : ℂ)),
          ‖fullGroupCStarRep π hπ (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) v -
            fullGroupCStarCounit G
              (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G a) • v‖ ^ 2 =
        ∑ g ∈ F, ‖π g v - v‖ ^ 2 := by
      rw [Finset.sum_image fun g₁ _ g₂ _ h ↦ by
        have hc := congrArg (fun x : CStarAlgebra.GroupAlgebra G ↦ x.coeff g₁) h
        by_contra hne
        simp [CStarAlgebra.GroupAlgebra.coeff_single_ne (Ne.symm hne)] at hc]
      exact Finset.sum_congr rfl fun g _ ↦ by simp
    rw [hsum_eq]
    exact (inv_mul_le_iff₀ hC).mpr (hgap v hv)
  tfae_finish

/-- **Kazhdan pair quantitative Laplacian spectral-gap theorem** in `GroupCStarAlgebra G`:
if `(Q, ε)` is a Kazhdan pair for `⊤ : Subgroup G` with `0 < ε`, then every unitary
representation `π` on `H : Type u` has spectral gap with Laplacian coercivity constant `ε ^ 2`. -/
theorem subgroupIsKazhdanPair_fullGroupCStar_spectralGap {G : Type v} [Group G]
    {Q : Finset G} {ε : ℝ} (hε : 0 < ε) (hK : (⊤ : Subgroup G).IsKazhdanPair.{u} Q ε)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) :
    π.HasSpectralGap ∧
      ∀ v ∈ π.invariantsᗮ,
        ε ^ 2 * ‖v‖ ^ 2 ≤ (⟪v, fullGroupCStarRep π hπ
          (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G (groupAlgebraLaplacian Q)) v⟫_ℂ).re := by
  have hlap : ∀ v ∈ π.invariantsᗮ,
      ε ^ 2 * ‖v‖ ^ 2 ≤ (⟪v, fullGroupCStarRep π hπ
        (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra G (groupAlgebraLaplacian Q)) v⟫_ℂ).re :=
    fun v hv ↦ by
      rw [inner_fullGroupCStarRep_groupAlgebraLaplacian π hπ Q v, Complex.ofReal_re]
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let ξ : π.invariantsᗮ := (‖v‖⁻¹ : ℂ) • ⟨v, hv⟩
        have hξnorm : ‖ξ‖ = 1 := by
          rw [← Submodule.norm_coe, SetLike.val_smul, norm_smul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg v), inv_mul_cancel₀ hvpos.ne']
        have hnot : ¬ (∃ η : π.invariantsᗮ,
            ‖η‖ = 1 ∧ ∀ q ∈ Q, ‖hπ.invariantsOrthogonal q η - η‖ < ε) := fun hex ↦ by
          obtain ⟨w, hw0, hwinv⟩ := (Subgroup.isKazhdanPair_def _ _ _).mp hK
            (π.invariantsᗮ) hπ.invariantsOrthogonal hπ.isUnitary_invariantsOrthogonal hex
          rw [ContRepresentation.invariants_restrict_top, hπ.invariants_invariantsOrthogonal]
            at hwinv
          exact hw0 ((Submodule.mem_bot ℂ).mp hwinv)
        push Not at hnot
        obtain ⟨q, hqQ, hqle⟩ := hnot ξ hξnorm
        have hqnorm : ε * ‖v‖ ≤ ‖π q v - v‖ := by
          have hstep : ‖hπ.invariantsOrthogonal q ξ - ξ‖ = ‖v‖⁻¹ * ‖π q v - v‖ := by
            rw [← Submodule.norm_coe, Submodule.coe_sub, hπ.coe_invariantsOrthogonal_apply,
              SetLike.val_smul, map_smul, ← smul_sub, norm_smul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg (norm_nonneg v)]
          rw [hstep] at hqle
          exact (le_mul_inv_iff₀ hvpos).mp (by rwa [mul_comm])
        calc ε ^ 2 * ‖v‖ ^ 2 = (ε * ‖v‖) ^ 2 := (mul_pow _ _ _).symm
          _ ≤ ‖π q v - v‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hε.le (norm_nonneg v)) hqnorm 2
          _ ≤ ∑ g ∈ Q, ‖π g v - v‖ ^ 2 :=
              Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖π i v - v‖) hqQ
  have hcrit := (fullGroupCStar_denseSubalgebra_spectralGap_crit π hπ).out 1 3
  exact ⟨hcrit.mpr ⟨Q, ε ^ 2, sq_pos_of_pos hε, hlap⟩, hlap⟩

end SpectralGap

/-! ### 4. Concrete Non-Vacuity Witness on `EuclideanSpace ℂ (Fin 2)` -/

section Witness

private lemma norm_sq_eucTwoComplex (z : EuclideanSpace ℂ (Fin 2)) :
    ‖z‖ ^ 2 = ‖z.ofLp 0‖ ^ 2 + ‖z.ofLp 1‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

private def complexDiagOneZero : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    ({ toFun := fun z : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 ![z.ofLp 0, 0]
       map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
       map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp } :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) 1 fun z ↦ by
      change ‖(WithLp.toLp 2 ![z.ofLp 0, 0] : EuclideanSpace ℂ (Fin 2))‖ ≤ 1 * ‖z‖
      rw [one_mul]
      have hsq : ‖(WithLp.toLp 2 ![z.ofLp 0, 0] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [norm_sq_eucTwoComplex, norm_sq_eucTwoComplex]
        simp
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg z) (by simpa only [sq] using hsq)

private lemma complexDiagOneZero_apply (z : EuclideanSpace ℂ (Fin 2)) :
    complexDiagOneZero z = WithLp.toLp 2 ![z.ofLp 0, 0] := rfl

private lemma complexDiagOneZero_isSelfAdjoint : IsSelfAdjoint complexDiagOneZero := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [complexDiagOneZero_apply]

/-- **Non-vacuity witness** on `EuclideanSpace ℂ (Fin 2)` realizing a nonzero m-dissipative real
generator, spectral gap, Yosida limit semigroup recovery through `GroupCStarAlgebra`, sharp
`ℓ¹`-equality, and strict contraction. -/
private theorem boundedDissipative_groupCStar_witness :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : H →ₗ.[ℝ] H) (hA : IsMDissipative A) (hdense : Dense (A.domain : Set H))
      (π : ContRepresentation ℂ (Multiplicative ℝ) H) (hπ : π.IsUnitary)
      (v₀ v₁ : H) (a : CStarAlgebra.GroupAlgebra (Multiplicative ℝ)),
      A ≠ 0 ∧ ‖v₀‖ = 1 ∧ ‖v₁‖ = 1 ∧
      v₁ ∈ π.invariants ∧ v₀ ∉ π.invariants ∧
      π.HasSpectralGap ∧
      (∀ (t : ℝ) (x : H), 0 ≤ t →
        (hA.yosidaLimitSemigroup hdense) t.toNNReal x =
          fullGroupCStarRep π hπ
            (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra (Multiplicative ℝ)
              (CStarAlgebra.GroupAlgebra.single (Multiplicative.ofAdd t) (1 : ℂ))) x ∧
        Tendsto (fun lambda : ℝ ↦ exp (t • LinearPMap.yosidaApproximation A lambda) x) atTop
          (𝓝 (fullGroupCStarRep π hπ
            (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra (Multiplicative ℝ)
              (CStarAlgebra.GroupAlgebra.single (Multiplicative.ofAdd t) (1 : ℂ))) x))) ∧
      ‖CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra (Multiplicative ℝ) a‖ ≤ a.l1Norm ∧
      ‖fullGroupCStarRep π hπ
        (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra (Multiplicative ℝ) a) v₀‖ < a.l1Norm ∧
      ‖fullGroupCStarRep π hπ
        (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra (Multiplicative ℝ) a) v₁‖ = a.l1Norm := by
  let H := EuclideanSpace ℂ (Fin 2)
  let B : H →L[ℂ] H := Complex.I • complexDiagOneZero
  let A : H →ₗ.[ℝ] H := (B.restrictScalars ℝ : H →ₗ[ℝ] H).toPMap ⊤
  let e₀ : H := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : H := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have hBstar : star B = -B := by
    change ContinuousLinearMap.adjoint B = -B
    rw [map_smulₛₗ, Complex.conj_I, complexDiagOneZero_isSelfAdjoint.adjoint_eq, neg_smul]
  let π : ContRepresentation ℂ (Multiplicative ℝ) H := ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ exp ((g.toAdd : ℂ) • B)
      map_one' := by
        change exp (((1 : Multiplicative ℝ).toAdd : ℂ) • B) = 1
        rw [toAdd_one, Complex.ofReal_zero, zero_smul ℂ B, NormedSpace.exp_zero]
      map_mul' := fun g k ↦ by
        change exp (((g.toAdd + k.toAdd : ℝ) : ℂ) • B) = _ * _
        push_cast; exact ContinuousLinearMap.exp_add_smul B (g.toAdd : ℂ) (k.toAdd : ℂ) }
  have hπ : π.IsUnitary := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr fun g ↦ by
    rw [Unitary.mem_iff]
    have hst : star (exp ((g.toAdd : ℂ) • B)) = exp ((-(g.toAdd : ℂ)) • B) := by
      rw [NormedSpace.star_exp, star_smul, hBstar, Complex.star_def, Complex.conj_ofReal,
        smul_neg, ← neg_smul]
    change star (exp ((g.toAdd : ℂ) • B)) * exp ((g.toAdd : ℂ) • B) = 1 ∧
      exp ((g.toAdd : ℂ) • B) * star (exp ((g.toAdd : ℂ) • B)) = 1
    rw [hst, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.exp_add_smul, ← ContinuousLinearMap.exp_add_smul,
      neg_add_cancel, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    exact ⟨rfl, rfl⟩
  have hcont' : ∀ v : H, Continuous fun g : Multiplicative ℝ ↦ π g v := fun v ↦
    (((ContinuousLinearMap.apply ℂ H v).continuous).comp (((differentiable_exp_smul_const
      (𝕂 := ℂ) B).continuous).comp Complex.continuous_ofReal)).comp continuous_toAdd
  let U := π.toStronglyContinuousGroup hcont'
  have hU_eq : U = StronglyContinuousGroup.ofBoundedExp complexDiagOneZero := by
    ext t v; rw [ContRepresentation.toStronglyContinuousGroup_apply,
      StronglyContinuousGroup.ofBoundedExp_apply]; rfl
  have hUgen : U.generator = A := by rw [hU_eq, StronglyContinuousGroup.ofBoundedExp_generator]
  have hU_unit := isUnitary_toStronglyContinuousGroup π hπ hcont'
  have hdense : Dense (A.domain : Set H) := by
    rw [← hUgen, U.generator_domain, ← U.coe_complexDomain hU_unit]
    exact U.dense_complexDomain hU_unit
  have hA : IsMDissipative A := by
    rw [← hUgen, U.generator_def, ← unitaryContractionSemigroup_toSCS U hU_unit]
    exact (unitaryContractionSemigroup U hU_unit).isMDissipative_generator
  have hB_e0 : B e₀ = Complex.I • e₀ := by
    change (Complex.I • complexDiagOneZero) e₀ = Complex.I • e₀
    rw [smul_apply]; congr 1; ext i; fin_cases i <;> simp [e₀, complexDiagOneZero_apply]
  have he0_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [norm_sq_eucTwoComplex]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have he1_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by rw [norm_sq_eucTwoComplex]; simp [e₁]
    nlinarith [norm_nonneg e₁]
  have hAne : A ≠ 0 := fun h0 ↦ by
    have hval := LinearPMap.congr_fun h0 (show e₀ ∈ A.domain by trivial)
      (show e₀ ∈ (0 : H →ₗ.[ℝ] H).domain by simp)
    change B e₀ = 0 at hval; rw [hB_e0, smul_eq_zero] at hval
    rcases hval with hI | he0
    · exact Complex.I_ne_zero hI
    · rw [he0, norm_zero] at he0_norm; norm_num at he0_norm
  have hπ_e1 : ∀ g : Multiplicative ℝ, π g e₁ = e₁ := fun g ↦ by
    change exp ((g.toAdd : ℂ) • B) e₁ = e₁
    refine ContinuousLinearMap.exp_apply_of_apply_eq_zero ?_
    change ((g.toAdd : ℂ) • (Complex.I • complexDiagOneZero)) e₁ = 0
    rw [smul_apply, smul_apply, show complexDiagOneZero e₁ = 0 by
      ext i; fin_cases i <;> simp [e₁, complexDiagOneZero_apply], smul_zero, smul_zero]
  have hv1_inv : e₁ ∈ π.invariants := (ContRepresentation.mem_invariants _).mpr hπ_e1
  have hpi_first : ∀ v : H, v.ofLp 1 = 0 → π (Multiplicative.ofAdd Real.pi) v = (-1 : ℂ) • v :=
    fun v hv1 ↦ by
      have hB_v : B v = Complex.I • v := by
        ext i; fin_cases i
        · rfl
        · change Complex.I * 0 = Complex.I * v.ofLp 1; rw [hv1]
      have hsmul : ((Real.pi : ℂ) • B) v = (Real.pi * Complex.I) • v := by
        rw [smul_apply, hB_v, smul_smul]
      change exp ((Real.pi : ℂ) • B) v = (-1 : ℂ) • v
      rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ hsmul, ← Complex.exp_eq_exp_ℂ,
        Complex.exp_pi_mul_I]
  have hπ_pi_e0 : π (Multiplicative.ofAdd Real.pi) e₀ = (-1 : ℂ) • e₀ :=
    hpi_first e₀ (by simp [e₀])
  have hv0_ninv : e₀ ∉ π.invariants := fun hmem ↦ by
    have hpi := (ContRepresentation.mem_invariants _).mp hmem (Multiplicative.ofAdd Real.pi)
    rw [hπ_pi_e0] at hpi
    have hsub : (-2 : ℂ) • e₀ = 0 := by
      rw [show (-2 : ℂ) • e₀ = (-1 : ℂ) • e₀ - e₀ by module, sub_eq_zero.mpr hpi]
    rcases smul_eq_zero.mp hsub with h2 | he0
    · norm_num at h2
    · rw [he0, norm_zero] at he0_norm; norm_num at he0_norm
  have hgap : π.HasSpectralGap := by
    rw [ContRepresentation.hasSpectralGap_def]
    refine ⟨{Multiplicative.ofAdd Real.pi}, (1 / 4 : ℝ), by norm_num, fun v hv ↦ ?_⟩
    have hv1_0 : v.ofLp 1 = 0 := by
      have hperp := (π.invariants.mem_orthogonal v).mp hv e₁ hv1_inv
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hperp; simpa [e₁] using hperp
    have hnorm2 : ‖(-1 : ℂ) • v - v‖ = 2 * ‖v‖ := by
      rw [show (-1 : ℂ) • v - v = (-2 : ℂ) • v by module, norm_smul]; norm_num
    simp only [Finset.sum_singleton]; rw [hpi_first v hv1_0, hnorm2]
    linarith [mul_self_nonneg ‖v‖, show (‖v‖ ^ 2 : ℝ) = (1 / 4 : ℝ) * (2 * ‖v‖) ^ 2 by ring]
  have hY_eq : (hA.yosidaLimitSemigroup hdense).toStronglyContinuousSemigroup = U.toSemigroup :=
    StronglyContinuousSemigroup.eq_of_generator_eq <| by
      rw [hA.yosidaLimitSemigroup_generator hdense, ← hUgen, U.generator_def]
  have hyos : ∀ (t : ℝ) (x : H), 0 ≤ t →
      (hA.yosidaLimitSemigroup hdense) t.toNNReal x =
        fullGroupCStarRep π hπ
          (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra (Multiplicative ℝ)
            (CStarAlgebra.GroupAlgebra.single (Multiplicative.ofAdd t) (1 : ℂ))) x ∧
      Tendsto (fun lambda : ℝ ↦ exp (t • LinearPMap.yosidaApproximation A lambda) x) atTop
        (𝓝 (fullGroupCStarRep π hπ
          (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra (Multiplicative ℝ)
            (CStarAlgebra.GroupAlgebra.single (Multiplicative.ofAdd t) (1 : ℂ))) x)) :=
    fun t x ht ↦ by
      have h1 := congrArg (fun T : StronglyContinuousSemigroup H ↦ T t.toNNReal x) hY_eq
      change (hA.yosidaLimitSemigroup hdense) t.toNNReal x = U.toSemigroup t.toNNReal x at h1
      rw [U.toSemigroup_apply, Real.coe_toNNReal t ht,
        ContRepresentation.toStronglyContinuousGroup_apply] at h1
      have hsem := h1.trans (show (π (Multiplicative.ofAdd t)) x =
          fullGroupCStarRep π hπ
            (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra (Multiplicative ℝ)
              (CStarAlgebra.GroupAlgebra.single (Multiplicative.ofAdd t) (1 : ℂ))) x by
        rw [fullGroupCStarRep_ofGroupAlgebra_single, one_smul])
      refine ⟨hsem, ?_⟩
      rw [← hsem, hA.yosidaLimitSemigroup_apply hdense t.toNNReal x, Real.coe_toNNReal t ht]
      exact hA.tendsto_yosidaLimit hdense ht x
  let a : CStarAlgebra.GroupAlgebra (Multiplicative ℝ) :=
    1 + CStarAlgebra.GroupAlgebra.single (Multiplicative.ofAdd Real.pi) (1 : ℂ)
  have ha_e0 : fullGroupCStarRep π hπ
      (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra (Multiplicative ℝ) a) e₀ = 0 := by
    simp only [a, map_add, map_one, add_apply, one_apply_eq_self,
      fullGroupCStarRep_ofGroupAlgebra_single, one_smul, hπ_pi_e0]; module
  have ha_e1 : fullGroupCStarRep π hπ
      (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra (Multiplicative ℝ) a) e₁ = (2 : ℂ) • e₁ := by
    simp only [a, map_add, map_one, add_apply, one_apply_eq_self,
      fullGroupCStarRep_ofGroupAlgebra_single, one_smul, hπ_e1]; module
  have ha_l1 : a.l1Norm = 2 := by
    have hle : a.l1Norm ≤ 2 := (groupAlgebra_l1Norm_add_le _ _).trans_eq (by simp; norm_num)
    have hge : 2 ≤ a.l1Norm := by
      have hnorm : ‖fullGroupCStarRep π hπ
          (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra (Multiplicative ℝ) a) e₁‖ ≤
          a.l1Norm := (ContinuousLinearMap.le_opNorm _ _).trans <| by
        rw [he1_norm, mul_one]; exact norm_fullGroupCStarRep_ofGroupAlgebra_le_l1 π hπ a
      rw [ha_e1, norm_smul, he1_norm, mul_one] at hnorm; simpa using hnorm
    linarith
  refine ⟨H, inferInstance, inferInstance, inferInstance, A, hA, hdense, π, hπ, e₀, e₁, a,
    hAne, he0_norm, he1_norm, hv1_inv, hv0_ninv, hgap, hyos,
    norm_ofGroupAlgebra_le_l1 (Multiplicative ℝ) a, ?_, ?_⟩
  · rw [ha_e0, norm_zero, ha_l1]; norm_num
  · rw [ha_e1, norm_smul, he1_norm, mul_one, ha_l1]; norm_num

end Witness

end PaperLib.Analysis.HilleYosidaGroupCStarInterop

end
