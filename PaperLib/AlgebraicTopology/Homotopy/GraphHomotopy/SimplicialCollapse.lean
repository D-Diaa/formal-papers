module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex

import PaperLib.AlgebraicTopology.Homotopy.GraphHomotopy.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Deformation
import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Simplicial Collapse to Graphs, Free Fundamental Groups, and Vanishing Higher Homology

This module bridges Whitehead's simplicial collapse relation with the cellular homotopy theory of
one-dimensional CW complexes from `PaperLib.AlgebraicTopology.Homotopy.GraphHomotopy.Basic`,
deriving both fundamental-group freeness and universal vanishing of higher singular and ordered
simplicial homology in degrees `n ≥ 2`, together with positive and negative simplicial benchmark
witnesses:

1. **Subcomplex polyhedron homeomorphism and collapse homotopy equivalence
   (`prop:gh-collapse-polyhedron-homeomorph`, `thm:gh-collapse-homotopy-equiv`)**:
   `polyhedronHomeomorphRealization` identifies `Realization G` for any subcomplex `G ≤ Y` with the
   support-defined polyhedron `{x : Realization Y // x.1.support ∈ G}` without finiteness
   assumptions, `collapsesToHomotopyEquiv` proves homotopy equivalence of polyhedra along any finite
   collapse sequence `PreAbstractSimplicialComplex.CollapsesTo K L` by induction via
   `IsFreePair.exists_strong_deformation_retraction`, and `collapsesToRealizationHomotopyEquiv`
   deduces `Nonempty (Realization Y ≃ₕ Realization G)` whenever `Y` collapses to `G ≤ Y`.
2. **Freeness of `π₁` (`thm:gh-collapse-free-pi1`)**: on any finite vertex type `[Finite ι]`,
   `isFreeGroup_fundamentalGroup_realization_of_dimension_le_one` proves that every `G` of dimension
   at most `1` has free fundamental group at every basepoint `x₀ : Realization G`, and
   `isFreeGroup_fundamentalGroup_of_collapsesTo_dimension_le_one` transfers freeness across
   simplicial collapse `Y ↘ G`.
3. **Vanishing higher homology in degrees `n ≥ 2` (`thm:gh-collapse-vanishing-homology`)**: over any
   linearly ordered vertex type `[LinearOrder ι]` and any coefficient ring `[Ring R]`, if `Y`
   collapses to `G ≤ Y` with `G.dimension ≤ 1` and `2 ≤ n`, both the singular homology module of
   `Realization Y` in degree `n` and `(TauCeti.orderedSimplicialChainComplex Y R).homology n` are
   `Subsingleton` (specialized at `n = 2`, `R = ℤ` in
   `subsingleton_singularHomology_two_int_of_collapsesTo_dimension_le_one` and
   `subsingleton_orderedSimplicialHomology_two_int_of_collapsesTo_dimension_le_one`).
4. **Simplicial benchmark witnesses (`prop:gh-collapse-witnesses`)**: positive witnesses on `Fin 3`
   (the hollow triangle `standardSuccSimplexBoundary 1` and the filled triangle `⊤` collapsing
   across dimension `2 → 1` to its `0`-horn `triangleHornComplex`) versus the negative witness on
   `Fin 4` (the hollow tetrahedron `standardSuccSimplexBoundary 2`, which has `Nontrivial`
   `H₂(∂Δ₃; ℤ)` in both singular and ordered simplicial homology and therefore cannot collapse to
   any subcomplex of dimension `≤ 1`).

## Main definitions

- `PaperLib.GraphHomotopy.polyhedronHomeomorphRealization`: homeomorphism
  `Realization G ≃ₜ {x : Realization Y // x.1.support ∈ G}` for `G ≤ Y`.
- `PaperLib.GraphHomotopy.triangleHornComplex`: the `1`-dimensional `0`-horn subcomplex `Λ²₀` on
  `Fin 3`.

## Main results

- `PaperLib.GraphHomotopy.collapsesToHomotopyEquiv`,
  `PaperLib.GraphHomotopy.collapsesToRealizationHomotopyEquiv`: homotopy equivalences of polyhedra
  and weak geometric realizations induced by `CollapsesTo`.
- `PaperLib.GraphHomotopy.isFreeGroup_fundamentalGroup_realization_of_dimension_le_one`,
  `PaperLib.GraphHomotopy.isFreeGroup_fundamentalGroup_of_collapsesTo_dimension_le_one`:
  `IsFreeGroup (FundamentalGroup (Realization _) x₀)` for complexes of dimension `≤ 1` and complexes
  collapsing to them.
- `PaperLib.GraphHomotopy.subsingleton_singularHomology_of_collapsesTo_dimension_le_one`,
  `PaperLib.GraphHomotopy.subsingleton_orderedSimplicialHomology_of_collapsesTo_dimension_le_one`:
  triviality of higher singular and ordered simplicial homology in degrees `n ≥ 2` (with integral
  degree-`2` specializations).
- `PaperLib.GraphHomotopy.dimension_standardSuccSimplexBoundary_one`,
  `PaperLib.GraphHomotopy.isFreeGroup_fundamentalGroup_hollowTriangle`,
  `PaperLib.GraphHomotopy.collapsesTo_filledTriangle_triangleHornComplex`,
  `PaperLib.GraphHomotopy.nontrivial_singularHomology_two_hollowTetrahedron`,
  `PaperLib.GraphHomotopy.nontrivial_orderedSimplicialHomology_two_hollowTetrahedron`,
  `PaperLib.GraphHomotopy.not_exists_collapsesTo_dimension_le_one_hollowTetrahedron`: concrete
  positive and negative simplicial witnesses on `Fin 3` and `Fin 4`.

## References

- J. H. C. Whitehead, *Simplicial Spaces, Nuclei and m-Groups*, Proc. London Math. Soc. (2)
  **45** (1939), 243–327, doi:10.1112/plms/s2-45.1.243.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002.
- E. H. Spanier, *Algebraic Topology*, Springer, 1981, doi:10.1007/978-1-4684-9322-1.
-/

public section

noncomputable section

open AbstractSimplicialComplex CategoryTheory PreAbstractSimplicialComplex Set Topology
open scoped ContinuousMap

universe u v w

namespace PaperLib.GraphHomotopy

/-! ### 1. Subcomplex Polyhedron Homeomorphism and Simplicial Collapse Homotopy Equivalence -/

section SimplicialCollapse

variable {ι : Type u}

/-- **Polyhedron homeomorphism for subcomplexes.** For any subcomplex `G ≤ Y` of abstract simplicial
complexes on `ι`, the realization inclusion `realizationMap h` restricts in codomain to a
homeomorphism between `Realization G` and `{x : Realization Y // x.1.support ∈ G}`. -/
def polyhedronHomeomorphRealization {G Y : AbstractSimplicialComplex ι} (h : G ≤ Y) :
    Realization G ≃ₜ {x : Realization Y // x.1.support ∈ G} :=
  (isClosedEmbedding_realizationMap h).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (t := {x : Realization Y | x.1.support ∈ G})
      (Set.ext fun x ↦ mem_range_realizationMap h x))

/-- Definitional equation for `polyhedronHomeomorphRealization`. -/
theorem polyhedronHomeomorphRealization_def {G Y : AbstractSimplicialComplex ι} (h : G ≤ Y) :
    polyhedronHomeomorphRealization h =
      (isClosedEmbedding_realizationMap h).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (t := {x : Realization Y | x.1.support ∈ G})
          (Set.ext fun x ↦ mem_range_realizationMap h x)) :=
  (rfl)

/-- The forward map of `polyhedronHomeomorphRealization h` coincides in `Realization Y` with
`realizationMap h`. -/
@[simp, grind =]
theorem polyhedronHomeomorphRealization_apply {G Y : AbstractSimplicialComplex ι} (h : G ≤ Y)
    (x : Realization G) :
    (polyhedronHomeomorphRealization h x : Realization Y) = realizationMap h x :=
  Topology.IsEmbedding.toHomeomorph_apply_coe (isClosedEmbedding_realizationMap h).isEmbedding x

/-- One elementary simplicial collapse induces a homotopy equivalence between support-defined
polyhedra inside any containing weak realization `Realization A`. -/
private theorem elementaryCollapsesToHomotopyEquiv {K L : PreAbstractSimplicialComplex ι}
    {A : AbstractSimplicialComplex ι} (hK : K ≤ A.toPreAbstractSimplicialComplex)
    (h : ElementaryCollapsesTo K L) :
    Nonempty ({x : Realization A // x.1.support ∈ K} ≃ₕ
      {x : Realization A // x.1.support ∈ L}) := by
  obtain ⟨σ, τ, hfree, _, hL⟩ := h.exists_pair
  have heq : L = deletion K σ := SetLike.ext fun ω ↦ by
    rw [hL, mem_deletion]
    exact (mem_deletion_of_isFreePair K hfree).symm
  subst heq
  obtain ⟨r, hr, ⟨H⟩⟩ := hfree.exists_strong_deformation_retraction hK
  let PK : Set (Realization A) := {x | x.1.support ∈ K}
  let PL : Set (Realization A) := {x | x.1.support ∈ deletion K σ}
  have hsub : PL ⊆ PK := fun _ hx ↦ deletion_le hx
  let rFlat : C(PK, PL) :=
    ⟨fun x ↦ ⟨(r x).1.1, (r x).2⟩,
      (continuous_subtype_val.comp (continuous_subtype_val.comp r.continuous)).subtype_mk _⟩
  have hrFlat (a : PL) : rFlat (ContinuousMap.inclusion hsub a) = a :=
    Subtype.ext (congrArg (fun y ↦ y.1.1) (hr ⟨ContinuousMap.inclusion hsub a, a.2⟩))
  have hcomp : (ContinuousMap.inclusion hsub).comp rFlat =
      (ContinuousMap.subtypeVal {x : PK | x.1.1.support ∈ deletion K σ}).comp r := by
    ext x
    rfl
  let G : ((ContinuousMap.inclusion hsub).comp rFlat).Homotopy (ContinuousMap.id PK) :=
    (H.toHomotopy.cast rfl hcomp.symm).symm
  exact ⟨(ContinuousMap.HomotopyEquiv.ofRetraction hsub rFlat hrFlat G).symm⟩

/-- **Homotopy equivalence of polyhedra along a finite simplicial collapse.** If `K` and `L` are
pre-abstract simplicial complexes inside an ambient complex `A` (`K ≤ A`) and `K` collapses to `L`,
then `{x : Realization A // x.1.support ∈ K}` is homotopy equivalent to
`{x : Realization A // x.1.support ∈ L}`. -/
theorem collapsesToHomotopyEquiv {K L : PreAbstractSimplicialComplex ι}
    {A : AbstractSimplicialComplex ι} (hK : K ≤ A.toPreAbstractSimplicialComplex)
    (h : CollapsesTo K L) :
    Nonempty ({x : Realization A // x.1.support ∈ K} ≃ₕ
      {x : Realization A // x.1.support ∈ L}) := by
  induction h using CollapsesTo.trans_induction_on with
  | refl K =>
    exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
  | @single K L hstep =>
    exact elementaryCollapsesToHomotopyEquiv hK hstep
  | @trans K P L hKP _ ihKP ihPL =>
    obtain ⟨e₁⟩ := ihKP hK
    obtain ⟨e₂⟩ := ihPL (hKP.le.trans hK)
    exact ⟨e₁.trans e₂⟩

/-- **Homotopy equivalence of weak geometric realizations from simplicial collapse.** If `G ≤ Y` are
abstract simplicial complexes and `Y` simplicially collapses to `G`, then `Realization Y` and
`Realization G` are homotopy equivalent. -/
theorem collapsesToRealizationHomotopyEquiv {G Y : AbstractSimplicialComplex ι} (hGY : G ≤ Y)
    (h : CollapsesTo Y.toPreAbstractSimplicialComplex G.toPreAbstractSimplicialComplex) :
    Nonempty (Realization Y ≃ₕ Realization G) := by
  obtain ⟨e⟩ := collapsesToHomotopyEquiv (A := Y) le_rfl h
  have huniv : {x : Realization Y | x.1.support ∈ Y.toPreAbstractSimplicialComplex} = univ :=
    eq_univ_of_forall fun x ↦ support_mem Y x
  let eY : Realization Y ≃ₜ {x : Realization Y // x.1.support ∈ Y.toPreAbstractSimplicialComplex} :=
    (Homeomorph.Set.univ (Realization Y)).symm.trans (Homeomorph.setCongr huniv.symm)
  let eG : {x : Realization Y // x.1.support ∈ G} ≃ₜ Realization G :=
    (polyhedronHomeomorphRealization hGY).symm
  exact ⟨eY.toHomotopyEquiv.trans (e.trans eG.toHomotopyEquiv)⟩

end SimplicialCollapse

/-! ### 2. Free Fundamental Groups for Complexes of Dimension at Most One and Collapse Targets -/

section FreeFundamentalGroupRealization

/-- If `G.dimension ≤ 1`, then `G` has no `m`-cells (`RealizationCell G m`) for `m ≥ 2`. -/
private lemma isEmpty_realizationCell_of_dimension_le_one {ι : Type u}
    {G : AbstractSimplicialComplex ι} (hdim : G.dimension ≤ 1) {m : ℕ} (hm : 2 ≤ m) :
    IsEmpty (G.RealizationCell m) := by
  refine ⟨fun c ↦ ?_⟩
  have hle : ((c.1.1.card - 1 : ℕ) : WithBot ℕ∞) ≤ (1 : WithBot ℕ∞) :=
    (G.dimension_le_iff.mp hdim) c.1.1 c.1.2
  have hcard : c.1.1.card - 1 ≤ 1 := by exact_mod_cast hle
  have := c.2
  omega

/-- **Freeness of the fundamental group of any finite abstract simplicial complex of dimension at
most `1`.** On a finite vertex type `[Finite ι]`, if `G.dimension ≤ 1`, then for every basepoint
`x₀ : Realization G`, `FundamentalGroup (Realization G) x₀` is a free group. -/
theorem isFreeGroup_fundamentalGroup_realization_of_dimension_le_one {ι : Type u} [Finite ι]
    (G : AbstractSimplicialComplex ι) (hdim : G.dimension ≤ 1) (x₀ : Realization G) :
    IsFreeGroup (FundamentalGroup (Realization G) x₀) := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let : Fintype ι := Fintype.ofFinite ι
  have hfin_faces : G.faces.Finite := Set.toFinite G.faces
  have : Finite (TauCeti.SetLike.Face G) := hfin_faces.to_subtype
  have : T2Space (Realization G) :=
    (G.isClosedEmbedding_realization_coe hfin_faces).isEmbedding.t2Space
  let := realizationCWComplex G
  have : RelCWComplex.Finite (univ : Set (Realization G)) := finite_realizationCWComplex G
  have hdim_cw : ∀ n, IsEmpty (RelCWComplex.cell (univ : Set (Realization G)) (n + 2)) := fun n ↦ by
    have : IsEmpty (G.RealizationCell (n + 2)) :=
      isEmpty_realizationCell_of_dimension_le_one hdim (Nat.le_add_left 2 n)
    exact (realizationCellEquiv G (n + 2)).isEmpty_congr.2 inferInstance
  let u₀ : (univ : Set (Realization G)) := ⟨x₀, trivial⟩
  have hfree_univ : IsFreeGroup (FundamentalGroup (univ : Set (Realization G)) u₀) :=
    isFreeGroup_fundamentalGroup_of_oneDim_cwComplex (univ : Set (Realization G)) hdim_cw u₀
  obtain ⟨κ, ⟨b⟩⟩ := hfree_univ.nonempty_basis
  let iso : FundamentalGroup (univ : Set (Realization G)) u₀ ≃*
      FundamentalGroup (Realization G) x₀ :=
    FundamentalGroup.homeomorphMulEquivOfEq (Homeomorph.Set.univ (Realization G)) rfl
  exact (b.map iso).isFreeGroup

/-- **Freeness of the fundamental group under simplicial collapse to a graph.** On a finite vertex
type `[Finite ι]`, if `Y` simplicially collapses to a subcomplex `G ≤ Y` with `G.dimension ≤ 1`,
then `FundamentalGroup (Realization Y) x₀` is a free group at every basepoint `x₀`. -/
theorem isFreeGroup_fundamentalGroup_of_collapsesTo_dimension_le_one {ι : Type u} [Finite ι]
    {Y G : AbstractSimplicialComplex ι} (hGY : G ≤ Y)
    (hcol : CollapsesTo Y.toPreAbstractSimplicialComplex G.toPreAbstractSimplicialComplex)
    (hdim : G.dimension ≤ 1) (x₀ : Realization Y) :
    IsFreeGroup (FundamentalGroup (Realization Y) x₀) := by
  obtain ⟨e⟩ := collapsesToRealizationHomotopyEquiv hGY hcol
  have hfreeG : IsFreeGroup (FundamentalGroup (Realization G) (e.toFun x₀)) :=
    isFreeGroup_fundamentalGroup_realization_of_dimension_le_one G hdim (e.toFun x₀)
  obtain ⟨κ, ⟨b⟩⟩ := hfreeG.nonempty_basis
  exact (b.map (e.fundamentalGroupMulEquiv x₀).symm).isFreeGroup

end FreeFundamentalGroupRealization

/-! ### 3. Vanishing Higher Singular and Ordered Simplicial Homology under Collapse to Graphs -/

section VanishingHigherHomology

variable {ι : Type u} [LinearOrder ι]

/-- If `G.dimension ≤ 1` and `2 ≤ n`, the `n`-th ordered simplicial homology of `G` over any ring
`R` is `Subsingleton`. -/
private lemma subsingleton_orderedSimplicialHomology_of_dimension_le_one
    (G : AbstractSimplicialComplex ι) (R : Type v) [Ring R] {n : ℕ}
    (hdim : G.dimension ≤ 1) (hn : 2 ≤ n) :
    Subsingleton ((TauCeti.orderedSimplicialChainComplex G R).homology n) := by
  have : IsEmpty (G.RealizationCell n) := isEmpty_realizationCell_of_dimension_le_one hdim hn
  have : Subsingleton (TauCeti.OrderedSimplicialChain G R n) := inferInstance
  have : Subsingleton (G.SimplicialHomology R n) := inferInstance
  exact (G.orderedSimplicialChainComplexHomologyEquiv R n).injective.subsingleton

/-- **Vanishing of higher singular homology under simplicial collapse to a graph.** For any linearly
ordered vertex type `ι : Type u`, any ring `R : Type u`, any subcomplex `G ≤ Y` such that `Y`
collapses to `G` with `G.dimension ≤ 1`, and any degree `n ≥ 2`, the `n`-th singular homology of
`Realization Y` with coefficients in `R` is `Subsingleton`. -/
theorem subsingleton_singularHomology_of_collapsesTo_dimension_le_one
    {Y G : AbstractSimplicialComplex ι} (R : Type u) [Ring R] {n : ℕ}
    (hGY : G ≤ Y)
    (hcol : CollapsesTo Y.toPreAbstractSimplicialComplex G.toPreAbstractSimplicialComplex)
    (hdim : G.dimension ≤ 1) (hn : 2 ≤ n) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).obj (TopCat.of (Realization Y))) := by
  have : Subsingleton ((TauCeti.orderedSimplicialChainComplex G R).homology n) :=
    subsingleton_orderedSimplicialHomology_of_dimension_le_one G R hdim hn
  obtain ⟨e⟩ := collapsesToRealizationHomotopyEquiv hGY hcol
  let isoG := TauCeti.orderedSimplicialHomologyIsoSingularHomology G R n
  let isoHE := e.singularHomologyIso (C := ModuleCat.{u} R) (ModuleCat.of R R) n
  exact (isoHE ≪≫ isoG.symm).toLinearEquiv.injective.subsingleton

private lemma subsingleton_orderedSimplicialHomology_same_univ
    {Y G : AbstractSimplicialComplex ι} (R : Type u) [Ring R] {n : ℕ}
    (hGY : G ≤ Y)
    (hcol : CollapsesTo Y.toPreAbstractSimplicialComplex G.toPreAbstractSimplicialComplex)
    (hdim : G.dimension ≤ 1) (hn : 2 ≤ n) :
    Subsingleton ((TauCeti.orderedSimplicialChainComplex Y R).homology n) := by
  have : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).obj (TopCat.of (Realization Y))) :=
    subsingleton_singularHomology_of_collapsesTo_dimension_le_one R hGY hcol hdim hn
  have hIso :=
    (TauCeti.orderedSimplicialHomologyIsoSingularHomology Y R n).toLinearEquiv
  exact hIso.injective.subsingleton

private lemma subsingleton_orderedSimplicialHomology_of_ringEquiv
    (K : AbstractSimplicialComplex ι) {R : Type v} {S : Type w} [Ring R] [Ring S]
    (e : R ≃+* S) (n : ℕ)
    (hS : Subsingleton ((TauCeti.orderedSimplicialChainComplex K S).homology n)) :
    Subsingleton ((TauCeti.orderedSimplicialChainComplex K R).homology n) := by
  let eChain : ∀ m, TauCeti.OrderedSimplicialChain K R m ≃+ TauCeti.OrderedSimplicialChain K S m :=
    fun _ ↦ Finsupp.mapRange.addEquiv e.toAddEquiv
  have hbd : ∀ m (x : TauCeti.OrderedSimplicialChain K R (m + 1)),
      eChain m (TauCeti.OrderedSimplicialChain.boundary R m x) =
        TauCeti.OrderedSimplicialChain.boundary S m (eChain (m + 1) x) := by
    intro m x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single c r =>
      rw [TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
      change (∑ j : Fin (m + 2), Finsupp.mapRange e.toAddEquiv e.map_zero
          ((-1 : R) ^ (j : ℕ) • Finsupp.single (c.face j) r)) =
        TauCeti.OrderedSimplicialChain.boundary S m
          (Finsupp.mapRange e.toAddEquiv e.map_zero (Finsupp.single c r))
      rw [Finsupp.mapRange_single, TauCeti.OrderedSimplicialChain.boundary_single]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.smul_single, smul_eq_mul, Finsupp.mapRange_single, Finsupp.smul_single,
        smul_eq_mul]
      simp [map_mul, map_pow]
  have hout : ∀ x ∈ LinearMap.ker (K.orderedOutBoundary R n),
      eChain n x ∈ LinearMap.ker (K.orderedOutBoundary S n) := by
    intro x hx
    cases n with
    | zero => exact LinearMap.mem_ker.mpr rfl
    | succ m =>
      rw [LinearMap.mem_ker, K.orderedOutBoundary_succ] at hx
      rw [LinearMap.mem_ker, K.orderedOutBoundary_succ]
      change TauCeti.OrderedSimplicialChain.boundary S m (eChain (m + 1) x) = 0
      rw [← hbd m, show TauCeti.OrderedSimplicialChain.boundary R m x = 0 from hx, map_zero]
  have hS_sim : Subsingleton (K.SimplicialHomology S n) :=
    (K.orderedSimplicialChainComplexHomologyEquiv S n).toEquiv.symm.injective.subsingleton
  have hR_sim : Subsingleton (K.SimplicialHomology R n) := by
    refine ⟨fun a b ↦ ?_⟩
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    have hab : (Submodule.Quotient.mk ⟨eChain n a.1, hout a.1 a.2⟩ : K.SimplicialHomology S n) =
        Submodule.Quotient.mk ⟨eChain n b.1, hout b.1 b.2⟩ := Subsingleton.elim _ _
    rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
      LinearMap.mem_range] at hab
    obtain ⟨z, hz⟩ := hab
    change (Submodule.Quotient.mk a : K.SimplicialHomology R n) = Submodule.Quotient.mk b
    rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
      LinearMap.mem_range]
    refine ⟨(eChain (n + 1)).symm z, ?_⟩
    apply (eChain n).injective
    rw [hbd n, AddEquiv.apply_symm_apply, map_sub, hz]
  exact (K.orderedSimplicialChainComplexHomologyEquiv R n).toEquiv.injective.subsingleton

end VanishingHigherHomology

section VanishingHigherHomologyPoly

private def uliftPreComplex {α : Type u} (A : PreAbstractSimplicialComplex α) :
    PreAbstractSimplicialComplex (ULift.{v} α) where
  faces := {σ : Finset (ULift.{v} α) | σ.map Equiv.ulift.toEmbedding ∈ A}
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨Finset.map_nonempty.mp (A.isRelLowerSet_faces hσ).1, fun _ hτσ hτ ↦
      (A.isRelLowerSet_faces hσ).2 (Finset.map_subset_map.mpr hτσ) (Finset.map_nonempty.mpr hτ)⟩

private def uliftComplex {α : Type u} (K : AbstractSimplicialComplex α) :
    AbstractSimplicialComplex (ULift.{v} α) where
  toPreAbstractSimplicialComplex := uliftPreComplex K.toPreAbstractSimplicialComplex
  singleton_mem x := by
    change ({x} : Finset (ULift.{v} α)).map Equiv.ulift.toEmbedding ∈ K
    rw [Finset.map_singleton]
    exact K.singleton_mem x.down

private lemma uliftPreComplex_collapsesTo {α : Type u}
    {A B : PreAbstractSimplicialComplex α} (h : CollapsesTo A B) :
    CollapsesTo (uliftPreComplex.{u, v} A) (uliftPreComplex.{u, v} B) := by
  refine h.trans_induction_on (fun K ↦ CollapsesTo.refl (uliftPreComplex.{u, v} K))
    (fun {C D} hel ↦ CollapsesTo.single ?_) fun _ _ h₁ h₂ ↦ h₁.trans h₂
  obtain ⟨σ, τ, hfree, _, hD⟩ := hel.exists_pair
  have hD_del : D = deletion C σ := SetLike.ext fun ω ↦ by
    rw [hD, PreAbstractSimplicialComplex.mem_deletion]
    exact (mem_deletion_of_isFreePair C hfree).symm
  subst hD_del
  let σ' : Finset (ULift.{v} α) := σ.map Equiv.ulift.symm.toEmbedding
  let τ' : Finset (ULift.{v} α) := τ.map Equiv.ulift.symm.toEmbedding
  have hmapσ : σ'.map Equiv.ulift.toEmbedding = σ := by ext x; simp [σ']
  have hmapτ : τ'.map Equiv.ulift.toEmbedding = τ := by ext x; simp [τ']
  have hsub_iff : ∀ ω' : Finset (ULift.{v} α),
      σ' ⊆ ω' ↔ σ ⊆ ω'.map Equiv.ulift.toEmbedding := fun ω' ↦ by
    constructor
    · intro hsub x hx
      exact Finset.mem_map.mpr ⟨Equiv.ulift.symm x, hsub (Finset.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
    · intro hsub x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp (hsub hy)
      have hzeq : z = Equiv.ulift.symm y := Equiv.ulift.injective hzy
      exact hzeq ▸ hz
  refine ElementaryCollapsesTo.of_isFreePair (σ := σ') (τ := τ') ⟨?_, ?_, ?_, ?_⟩ ?_
  · change σ'.map Equiv.ulift.toEmbedding ∈ C; rw [hmapσ]; exact hfree.lower_mem
  · change τ'.map Equiv.ulift.toEmbedding ∈ C; rw [hmapτ]; exact hfree.upper_mem
  · rw [Finset.ssubset_iff_of_subset (Finset.map_subset_map.mpr hfree.lower_ssubset_upper.subset)]
    obtain ⟨x, hxτ, hxσ⟩ := Finset.exists_of_ssubset hfree.lower_ssubset_upper
    exact ⟨Equiv.ulift.symm x, Finset.mem_map.mpr ⟨x, hxτ, rfl⟩, by simpa [σ'] using hxσ⟩
  · intro ω' hω' hσω'
    have hω : ω'.map Equiv.ulift.toEmbedding ∈ C := hω'
    rcases hfree.eq_lower_or_eq_upper hω ((hsub_iff ω').mp hσω') with heq | heq
    · left; exact Finset.map_injective Equiv.ulift.toEmbedding (heq.trans hmapσ.symm)
    · right; exact Finset.map_injective Equiv.ulift.toEmbedding (heq.trans hmapτ.symm)
  · apply SetLike.ext
    intro ω'
    change ω'.map Equiv.ulift.toEmbedding ∈ deletion C σ ↔
      ω' ∈ deletion (uliftPreComplex.{u, v} C) σ'
    rw [PreAbstractSimplicialComplex.mem_deletion, PreAbstractSimplicialComplex.mem_deletion,
      hsub_iff ω']
    rfl

/-- **Vanishing of higher ordered simplicial homology under simplicial collapse to a graph.** For
any linearly ordered vertex type `ι : Type u`, any ring `R : Type v`, any subcomplex `G ≤ Y` such
that `Y` collapses to `G` with `G.dimension ≤ 1`, and any degree `n ≥ 2`, the `n`-th homology of
`TauCeti.orderedSimplicialChainComplex Y R` is `Subsingleton`. -/
theorem subsingleton_orderedSimplicialHomology_of_collapsesTo_dimension_le_one
    {ι : Type u} [LinearOrder ι] {Y G : AbstractSimplicialComplex ι} (R : Type v) [Ring R]
    {n : ℕ} (hGY : G ≤ Y)
    (hcol : CollapsesTo Y.toPreAbstractSimplicialComplex G.toPreAbstractSimplicialComplex)
    (hdim : G.dimension ≤ 1) (hn : 2 ≤ n) :
    Subsingleton ((TauCeti.orderedSimplicialChainComplex Y R).homology n) := by
  let instLO : LinearOrder (ULift.{v} ι) := LinearOrder.lift' ULift.down ULift.down_injective
  let Y' : AbstractSimplicialComplex (ULift.{v} ι) := uliftComplex.{u, v} Y
  let G' : AbstractSimplicialComplex (ULift.{v} ι) := uliftComplex.{u, v} G
  have hG'Y' : G' ≤ Y' := fun _ h ↦ hGY h
  have hdim' : G'.dimension ≤ 1 := by
    rw [AbstractSimplicialComplex.dimension_le_iff]
    intro σ hσ
    have hcard := (G.dimension_le_iff.mp hdim) (σ.map Equiv.ulift.toEmbedding) hσ
    simpa [Finset.card_map] using hcard
  have hS : Subsingleton ((TauCeti.orderedSimplicialChainComplex Y' (ULift.{u} R)).homology n) :=
    subsingleton_orderedSimplicialHomology_same_univ (ULift.{u} R) hG'Y'
      (uliftPreComplex_collapsesTo.{u, v} hcol) hdim' hn
  have hR' : Subsingleton ((TauCeti.orderedSimplicialChainComplex Y' R).homology n) :=
    subsingleton_orderedSimplicialHomology_of_ringEquiv Y' ULift.ringEquiv.symm n hS
  have hY'_sim : Subsingleton (Y'.SimplicialHomology R n) :=
    (Y'.orderedSimplicialChainComplexHomologyEquiv R n).toEquiv.symm.injective.subsingleton
  let f : @SimplicialMap ι (ULift.{v} ι) instLO.toDecidableEq
      Y.toPreAbstractSimplicialComplex Y'.toPreAbstractSimplicialComplex :=
    ⟨ULift.up, fun σ hσ ↦ by
      change (σ.image ULift.up).map Equiv.ulift.toEmbedding ∈ Y
      have himg : (σ.image ULift.up).map Equiv.ulift.toEmbedding = σ := by ext x; simp
      rwa [himg]⟩
  let g : SimplicialMap Y'.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex :=
    ⟨ULift.down, fun σ hσ ↦ by
      have himg : σ.image ULift.down = σ.map Equiv.ulift.toEmbedding := by ext x; simp
      rw [himg]
      exact hσ⟩
  have hgf_map : ∀ w : TauCeti.OrderedSimplicialChain Y R n,
      TauCeti.OrderedSimplicialChain.map R g n
        (TauCeti.OrderedSimplicialChain.map R f n w) = w := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single c r =>
      have hc : Finset.univ.image c.vertexEmbedding ∈ Y := c.image_vertexEmbedding ▸ c.1.2
      have hfc : Finset.univ.image (f ∘ c.vertexEmbedding) ∈ Y' :=
        PreAbstractSimplicialComplex.SimplicialMap.image_comp_mem f hc
      rw [TauCeti.OrderedSimplicialChain.map_single, map_smul,
        TauCeti.OrderedSimplicialChain.map_tupleChain g hfc]
      have hcomp : g ∘ f ∘ c.vertexEmbedding = c.vertexEmbedding := rfl
      rw [hcomp, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding, Finsupp.smul_single,
        smul_eq_mul, mul_one]
  have hout : ∀ x ∈ LinearMap.ker (Y.orderedOutBoundary R n),
      TauCeti.OrderedSimplicialChain.map R f n x ∈ LinearMap.ker (Y'.orderedOutBoundary R n) := by
    intro x hx
    cases n with
    | zero => exact LinearMap.mem_ker.mpr rfl
    | succ m =>
      rw [LinearMap.mem_ker, Y.orderedOutBoundary_succ] at hx
      rw [LinearMap.mem_ker, Y'.orderedOutBoundary_succ]
      change TauCeti.OrderedSimplicialChain.boundary R m
        (TauCeti.OrderedSimplicialChain.map R f (m + 1) x) = 0
      have hcomm :=
        LinearMap.ext_iff.mp (TauCeti.OrderedSimplicialChain.boundary_comp_map (R := R) f m) x
      have hx' : TauCeti.OrderedSimplicialChain.boundary R m x = 0 := hx
      simpa [hx'] using hcomm
  have hY_sim : Subsingleton (Y.SimplicialHomology R n) := by
    refine ⟨fun a b ↦ ?_⟩
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    have hab : (Submodule.Quotient.mk ⟨TauCeti.OrderedSimplicialChain.map R f n a.1,
          hout a.1 a.2⟩ : Y'.SimplicialHomology R n) =
        Submodule.Quotient.mk ⟨TauCeti.OrderedSimplicialChain.map R f n b.1, hout b.1 b.2⟩ :=
      Subsingleton.elim _ _
    rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
      LinearMap.mem_range] at hab
    obtain ⟨z, hz⟩ := hab
    change (Submodule.Quotient.mk a : Y.SimplicialHomology R n) = Submodule.Quotient.mk b
    rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
      LinearMap.mem_range]
    refine ⟨TauCeti.OrderedSimplicialChain.map R g (n + 1) z, ?_⟩
    have h1 :=
      LinearMap.ext_iff.mp (TauCeti.OrderedSimplicialChain.boundary_comp_map (R := R) g n) z
    simp only [LinearMap.comp_apply] at h1
    rw [h1, hz, ← map_sub, hgf_map]
  exact (Y.orderedSimplicialChainComplexHomologyEquiv R n).toEquiv.injective.subsingleton

end VanishingHigherHomologyPoly

section VanishingHigherHomologyInt

/-- Integral degree-`2` specialization: if `Y` collapses to `G ≤ Y` with `G.dimension ≤ 1` (for `ι :
Type`), then `H₂(|Y|; ℤ)` is `Subsingleton`. -/
theorem subsingleton_singularHomology_two_int_of_collapsesTo_dimension_le_one
    {ι : Type} [LinearOrder ι] {Y G : AbstractSimplicialComplex ι} (hGY : G ≤ Y)
    (hcol : CollapsesTo Y.toPreAbstractSimplicialComplex G.toPreAbstractSimplicialComplex)
    (hdim : G.dimension ≤ 1) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization Y))) :=
  subsingleton_singularHomology_of_collapsesTo_dimension_le_one ℤ hGY hcol hdim (Nat.le_refl 2)

/-- Integral degree-`2` specialization: if `Y` collapses to `G ≤ Y` with `G.dimension ≤ 1` (for `ι :
Type u`), then `H₂(C_•^ord(Y; ℤ))` is `Subsingleton`. -/
theorem subsingleton_orderedSimplicialHomology_two_int_of_collapsesTo_dimension_le_one
    {ι : Type u} [LinearOrder ι] {Y G : AbstractSimplicialComplex ι} (hGY : G ≤ Y)
    (hcol : CollapsesTo Y.toPreAbstractSimplicialComplex G.toPreAbstractSimplicialComplex)
    (hdim : G.dimension ≤ 1) :
    Subsingleton ((TauCeti.orderedSimplicialChainComplex Y ℤ).homology 2) :=
  subsingleton_orderedSimplicialHomology_of_collapsesTo_dimension_le_one ℤ hGY hcol hdim
    (Nat.le_refl 2)

end VanishingHigherHomologyInt

/-! ### 4. Positive and Negative Simplicial Benchmark Witnesses (`Fin 3` vs `Fin 4`) -/

section Witnesses

/-- The hollow triangle `standardSuccSimplexBoundary 1` on `Fin 3` has simplicial dimension `1`. -/
theorem dimension_standardSuccSimplexBoundary_one :
    (standardSuccSimplexBoundary 1).dimension = 1 := by
  rw [← dimension_toPreAbstractSimplicialComplex,
    standardSuccSimplexBoundary_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.dimension_simplexBoundary (by decide)]
  rfl

/-- Positive witness (`Fin 3`, hollow triangle `∂Δ₂`): `standardSuccSimplexBoundary 1` has free
fundamental group at every basepoint, trivial integral `H₂`, and positive rational first Betti
number (`β₁ = 1`). -/
theorem isFreeGroup_fundamentalGroup_hollowTriangle
    (x₀ : Realization (standardSuccSimplexBoundary 1)) :
    IsFreeGroup (FundamentalGroup (Realization (standardSuccSimplexBoundary 1)) x₀) ∧
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization (standardSuccSimplexBoundary 1)))) ∧
    (standardSuccSimplexBoundary 1).bettiNumber ℚ 1 = 1 :=
  ⟨isFreeGroup_fundamentalGroup_realization_of_dimension_le_one (standardSuccSimplexBoundary 1)
      (by rw [dimension_standardSuccSimplexBoundary_one]) x₀,
    subsingleton_singularHomology_two_int_of_collapsesTo_dimension_le_one le_rfl
      (CollapsesTo.refl _) (by rw [dimension_standardSuccSimplexBoundary_one]),
    bettiNumber_standardSuccSimplexBoundary_one_one ℚ⟩

/-- The `1`-dimensional `0`-horn subcomplex `Λ²₀` on `Fin 3`, obtained from the full `2`-simplex `⊤`
by deleting the free edge `{1, 2}` and the `2`-simplex `{0, 1, 2}`. -/
def triangleHornComplex : AbstractSimplicialComplex (Fin 3) where
  faces := (deletion (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex
    ({1, 2} : Finset (Fin 3))).faces
  isRelLowerSet_faces := (deletion _ _).isRelLowerSet_faces
  singleton_mem v := by
    change ({v} : Finset (Fin 3)) ∈ deletion _ ({1, 2} : Finset (Fin 3))
    rw [mem_deletion, mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_top_iff]
    refine ⟨Finset.singleton_nonempty v, fun hsub ↦ ?_⟩
    have hcard := Finset.card_le_card hsub
    have hc12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    rw [hc12, Finset.card_singleton] at hcard
    omega

/-- Definitional equation for the face set of `triangleHornComplex`. -/
theorem triangleHornComplex_def :
    triangleHornComplex.faces =
      (deletion (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex
        ({1, 2} : Finset (Fin 3))).faces :=
  (rfl)

/-- Face membership characterization for `triangleHornComplex`. -/
@[simp, grind =]
theorem mem_triangleHornComplex_iff {σ : Finset (Fin 3)} :
    σ ∈ triangleHornComplex ↔ σ.Nonempty ∧ ¬ ({1, 2} : Finset (Fin 3)) ⊆ σ := by
  change σ ∈ deletion (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex
    ({1, 2} : Finset (Fin 3)) ↔ _
  rw [mem_deletion, mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_top_iff]

/-- `triangleHornComplex` has dimension at most `1`. -/
theorem dimension_triangleHornComplex_le_one :
    triangleHornComplex.dimension ≤ 1 := by
  rw [AbstractSimplicialComplex.dimension_le_iff]
  intro σ hσ
  have hdel : σ ∈ deletion (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex
      ({1, 2} : Finset (Fin 3)) := hσ
  rw [mem_deletion] at hdel
  have hne_univ : σ ≠ Finset.univ := fun huniv ↦ hdel.2 (huniv ▸ Finset.subset_univ _)
  have hlt : σ.card < (Finset.univ : Finset (Fin 3)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ σ, hne_univ⟩)
  rw [Finset.card_fin] at hlt
  exact_mod_cast (by omega : σ.card - 1 ≤ 1)

/-- Non-vacuity witness (`Fin 3`, genuine `2 → 1` collapse): the filled triangle `⊤` on `Fin 3`
has dimension `2` and collapses to the `1`-dimensional subcomplex `triangleHornComplex ≤ ⊤`. -/
theorem collapsesTo_filledTriangle_triangleHornComplex :
    triangleHornComplex ≤ (⊤ : AbstractSimplicialComplex (Fin 3)) ∧
    (⊤ : AbstractSimplicialComplex (Fin 3)).dimension = 2 ∧
    triangleHornComplex.dimension ≤ 1 ∧
    CollapsesTo (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex
      triangleHornComplex.toPreAbstractSimplicialComplex := by
  have hle : triangleHornComplex ≤ (⊤ : AbstractSimplicialComplex (Fin 3)) := fun σ hσ ↦ by
    have hdel : σ ∈ deletion (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex
        ({1, 2} : Finset (Fin 3)) := hσ
    exact mem_toPreAbstractSimplicialComplex.1 (deletion_le hdel)
  have hdim_top : (⊤ : AbstractSimplicialComplex (Fin 3)).dimension = 2 := by
    rw [← dimension_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
      ← PreAbstractSimplicialComplex.simplex_univ,
      PreAbstractSimplicialComplex.dimension_simplex Finset.univ_nonempty]
    rfl
  have hfree : IsFreePair
      (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex
      ({1, 2} : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_toPreAbstractSimplicialComplex, TauCeti.AbstractSimplicialComplex.mem_top_iff]
      decide
    · rw [mem_toPreAbstractSimplicialComplex, TauCeti.AbstractSimplicialComplex.mem_top_iff]
      exact Finset.univ_nonempty
    · exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, by decide⟩
    · intro ω _ hsub
      have hcases : ∀ τ : Finset (Fin 3), ({1, 2} : Finset (Fin 3)) ⊆ τ →
          τ = {1, 2} ∨ τ = Finset.univ := by decide
      exact hcases ω hsub
  have helem : ElementaryCollapsesTo
      (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex
      triangleHornComplex.toPreAbstractSimplicialComplex :=
    ElementaryCollapsesTo.of_isFreePair hfree rfl
  exact ⟨hle, hdim_top, dimension_triangleHornComplex_le_one, CollapsesTo.single helem⟩

/-- Negative benchmark witness (`Fin 4`, hollow tetrahedron `∂Δ₃ = standardSuccSimplexBoundary 2`):
its second integral singular homology `H₂(|∂Δ₃|; ℤ)` is `Nontrivial`. -/
theorem nontrivial_singularHomology_two_hollowTetrahedron :
    Nontrivial ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (Realization (standardSuccSimplexBoundary 2))) : ModuleCat.{0} ℤ)) := by
  let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hfinrank : Module.finrank ℤ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of S2)) = 1 := by
    rw [ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ
      (k := ℤ) (M := ModuleCat.of ℤ ℤ) (d := 2) (finrank_euclideanSpace_fin (𝕜 := ℝ)) 2]
    simp [Module.finrank_self]
  let hHomeo := realizationStandardSuccSimplexBoundaryHomeomorphSphere 2
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  let eIso := F.mapIso (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of S2) hHomeo)
  have hfinrank_tet : Module.finrank ℤ
      (F.obj (TopCat.of (Realization (standardSuccSimplexBoundary 2)))) = 1 :=
    eIso.toLinearEquiv.finrank_eq.trans hfinrank
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have hzero : Module.finrank ℤ
      (F.obj (TopCat.of (Realization (standardSuccSimplexBoundary 2)))) = 0 :=
    Module.finrank_zero_of_subsingleton
  omega

/-- Negative benchmark witness (`Fin 4`, hollow tetrahedron `∂Δ₃ = standardSuccSimplexBoundary 2`):
its second integral ordered simplicial homology `H₂(C_•^ord(∂Δ₃; ℤ))` is `Nontrivial`. -/
theorem nontrivial_orderedSimplicialHomology_two_hollowTetrahedron :
    Nontrivial (((TauCeti.orderedSimplicialChainComplex (standardSuccSimplexBoundary 2) ℤ).homology
      2 : ModuleCat.{0} ℤ)) := by
  have hnt := nontrivial_singularHomology_two_hollowTetrahedron
  let eqv := (TauCeti.orderedSimplicialHomologyIsoSingularHomology
    (standardSuccSimplexBoundary 2) ℤ 2).toLinearEquiv.toEquiv
  exact @Equiv.nontrivial _ _ eqv hnt

/-- Obstruction witness (`Fin 4`, hollow tetrahedron `∂Δ₃`): `standardSuccSimplexBoundary 2` does
not simplicially collapse to any subcomplex `G ≤ standardSuccSimplexBoundary 2` of dimension at most
`1`. -/
theorem not_exists_collapsesTo_dimension_le_one_hollowTetrahedron :
    ¬ ∃ G : AbstractSimplicialComplex (Fin 4),
      G ≤ standardSuccSimplexBoundary 2 ∧
      CollapsesTo (standardSuccSimplexBoundary 2).toPreAbstractSimplicialComplex
        G.toPreAbstractSimplicialComplex ∧
      G.dimension ≤ 1 := by
  rintro ⟨G, hGY, hcol, hdim⟩
  have hnt := nontrivial_singularHomology_two_hollowTetrahedron
  have hsub : Subsingleton ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (Realization (standardSuccSimplexBoundary 2))) : ModuleCat.{0} ℤ)) :=
    subsingleton_singularHomology_two_int_of_collapsesTo_dimension_le_one hGY hcol hdim
  exact @false_of_nontrivial_of_subsingleton _ hnt hsub

end Witnesses

end PaperLib.GraphHomotopy
