module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.UpperTriangular.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.Topology.Algebra.PointTopology.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointTopology.Separation

import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Instances.Rat
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.Finite
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Semisimple.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.UpperTriangular.Borel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Semisimple Algebraic Groups over Local Fields: Foundations

This module provides foundational definitions and structural results for semisimple algebraic groups
over local fields under standard Lean axioms, built on TauCeti's finite-type commutative Hopf
algebra framework (`TauCeti.FiniteTypeCommHopfAlgCat`), its point topology
(`TauCeti.PointTopology`), and Mathlib's normed field and topological group libraries.

## Main definitions

* `PaperLib.RepresentationTheory.SemisimpleLocal.IsLocalField`: class for complete, locally
  compact, nontrivially normed fields (unifying archimedean local fields `ℝ`, `ℂ` and
  nonarchimedean local fields `ℚ_[p]`, finite extensions, and `𝔽_q((t))`).
* `PaperLib.RepresentationTheory.SemisimpleLocal.RationalPoints`: the topological group
  `G(F) = WithConv (G.obj →ₐ[F] F)` of `F`-rational points of a finite-type affine group scheme
  `G`.
* `PaperLib.RepresentationTheory.SemisimpleLocal.subgroupPoints`: the subgroup `H(F) ≤ G(F)` of
  `F`-rational points cut out by a Hopf ideal `I` of `G.obj`.
* `PaperLib.RepresentationTheory.SemisimpleLocal.IsMinimalParabolic`: predicate for maximal
  elements among parabolic Hopf ideals (contravariantly, minimal parabolic `F`-subgroups).
* `PaperLib.RepresentationTheory.SemisimpleLocal.IsMaximalCompactSubgroup`: predicate for maximal
  compact subgroups of a topological group.

## Main results

* `PaperLib.RepresentationTheory.SemisimpleLocal.isLocalField_iff`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.IsLocalField.properSpace`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.IsLocalField.secondCountableTopology`:
  characterization and metric properties (`ProperSpace`, `SecondCountableTopology`) of local
  fields.
* `PaperLib.RepresentationTheory.SemisimpleLocal.instIsLocalFieldReal`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.instIsLocalFieldComplex`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.instIsLocalFieldPadic`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.not_isLocalField_rat`: positive examples (`ℝ`,
  `ℂ`, `ℚ_[p]`) and negative example (`ℚ`).
* `PaperLib.RepresentationTheory.SemisimpleLocal.instIsTopologicalGroupRationalPoints`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.instT2SpaceRationalPoints`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.instLocallyCompactSpaceRationalPoints`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.instSecondCountableTopologyRationalPoints`: locally
  compact, second-countable, Hausdorff topological group structure on `G(F)` over a local field
  `F`.
* `PaperLib.RepresentationTheory.SemisimpleLocal.mem_subgroupPoints_iff`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.subgroupPoints_bot`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.subgroupPoints_augmentation`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.isClosed_subgroupPoints`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.t2Space_quotient_subgroupPoints`: membership,
  zero-ideal and augmentation-ideal specializations, closedness of `H(F) ≤ G(F)`, and
  Hausdorffness of the coset space `G(F) ⧸ H(F)`.
* `PaperLib.RepresentationTheory.SemisimpleLocal.isMinimalParabolic_iff`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.IsMinimalParabolic.isParabolic`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.IsMinimalParabolic.smooth`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.IsMinimalParabolic.eq_of_le`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.isMinimalParabolic_of_isBorel`: structural API
  for minimal parabolic `F`-subgroups and the theorem that every Borel `F`-subgroup is minimal
  parabolic.
* `PaperLib.RepresentationTheory.SemisimpleLocal.isMaximalCompactSubgroup_iff`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.IsMaximalCompactSubgroup.isCompact`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.IsMaximalCompactSubgroup.isClosed`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.IsMaximalCompactSubgroup.compactSpace`: basic
  topological properties of maximal compact subgroups.
* `PaperLib.RepresentationTheory.SemisimpleLocal.finite_centerPoints_of_semisimple`: finiteness of
  the group of `F`-rational points of the scheme-theoretic center of a semisimple group `G`.
* `PaperLib.RepresentationTheory.SemisimpleLocal.semisimpleCommHopfAlgProperty_sl2`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.isMinimalParabolic_sl2_borel`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.not_compactSpace_rationalPoints_sl2`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.not_semisimple_gm`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.exists_isCompact_iwasawa_sl2Real`: explicit
  structure results for `SL₂` and `𝔾ₘ` and the compact Iwasawa decomposition
  `SL₂(ℝ) = SO(2) · B(ℝ)`.

## References

* A. Borel and J. Tits, *Groupes réductifs* (1965), Publications Mathématiques de l'IHÉS 27, 55-150,
  §§4–5, doi:10.1007/bf02684375, MR207712.
* J.-P. Serre, *Local Fields* (1979), Graduate Texts in Mathematics 67, Ch. I–II, ISBN
  978-0-387-90424-5.
* A. Borel, *Linear Algebraic Groups* (1991), Graduate Texts in Mathematics 126, Ch. IV–V (§§11,
  20), doi:10.1007/978-1-4612-0941-6, ISBN 978-0-387-97370-8.
* A. W. Knapp, *Lie Groups Beyond an Introduction* (2002), Progress in Mathematics 140, Ch. VI (§4),
  ISBN 978-0-8176-4259-4, MR1920389.
* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field* (2017),
  Cambridge Studies in Advanced Mathematics 170, Ch. 1, 17, 21, doi:10.1017/9781316711736, ISBN
  978-1-107-16748-3.

## Tags

local field, semisimple algebraic group, rational points, parabolic subgroup,
maximal compact subgroup, Iwasawa decomposition
-/

public section

namespace PaperLib.RepresentationTheory.SemisimpleLocal

open CategoryTheory WithConv TauCeti.PointTopology
open scoped Topology
open TauCeti

/-! ### Local fields -/

section LocalField

/-- A *local field* is a complete, locally compact, nontrivially normed field.

This unified predicate encompasses both archimedean local fields (`ℝ`, `ℂ`) and nonarchimedean local
fields (finite extensions of `ℚ_[p]` and `𝔽_q((t))`). -/
class IsLocalField (F : Type*) [NontriviallyNormedField F] : Prop where
  /-- A local field is complete as a metric space. -/
  complete : CompleteSpace F
  /-- A local field is locally compact. -/
  locallyCompact : LocallyCompactSpace F

/-- Every local field is complete. -/
scoped instance IsLocalField.completeSpace (F : Type*) [NontriviallyNormedField F]
    [h : IsLocalField F] : CompleteSpace F :=
  h.complete

/-- Every local field is locally compact. -/
scoped instance IsLocalField.locallyCompactSpace (F : Type*) [NontriviallyNormedField F]
    [h : IsLocalField F] : LocallyCompactSpace F :=
  h.locallyCompact

/-- A nontrivially normed field is a local field if and only if it is complete and locally
compact. -/
theorem isLocalField_iff (F : Type*) [NontriviallyNormedField F] :
    IsLocalField F ↔ CompleteSpace F ∧ LocallyCompactSpace F :=
  ⟨fun h ↦ ⟨h.complete, h.locallyCompact⟩, fun ⟨hc, hl⟩ ↦ ⟨hc, hl⟩⟩

/-- Every local field is a proper metric space. -/
scoped instance IsLocalField.properSpace (F : Type*) [NontriviallyNormedField F]
    [hF : IsLocalField F] : ProperSpace F := by
  have := hF.complete
  have := hF.locallyCompact
  exact ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

/-- Every local field is second countable. -/
scoped instance IsLocalField.secondCountableTopology (F : Type*) [NontriviallyNormedField F]
    [IsLocalField F] : SecondCountableTopology F := by
  have := IsLocalField.properSpace F
  exact secondCountable_of_proper

/-- The real field `ℝ` is a local field. -/
instance instIsLocalFieldReal : IsLocalField ℝ :=
  ⟨inferInstance, inferInstance⟩

/-- The complex field `ℂ` is a local field. -/
instance instIsLocalFieldComplex : IsLocalField ℂ :=
  ⟨inferInstance, inferInstance⟩

/-- Every `p`-adic field `ℚ_[p]` (`p` prime) is a local field. -/
instance instIsLocalFieldPadic (p : ℕ) [Fact p.Prime] : IsLocalField ℚ_[p] :=
  ⟨inferInstance, inferInstance⟩

/-- The rational field `ℚ` with its Euclidean norm is not a local field, since it is not
complete. -/
theorem not_isLocalField_rat : ¬ IsLocalField ℚ := by
  intro h
  have := h.complete
  have hclosed : IsClosed (Set.range ((↑) : ℚ → ℝ)) :=
    Rat.isUniformEmbedding_coe_real.isComplete_range.isClosed
  have huniv : Set.range ((↑) : ℚ → ℝ) = Set.univ := by
    rw [← hclosed.closure_eq, Rat.denseRange_cast.closure_eq]
  have hmem : √2 ∈ Set.range ((↑) : ℚ → ℝ) := huniv ▸ Set.mem_univ _
  exact irrational_sqrt_two hmem

end LocalField

/-! ### Rational points and closed Hopf-ideal subgroups -/

section RationalPoints

universe u

/-- The group `G(F)` of `F`-rational points of a finite-type affine group scheme `G` over a field
`F`, modeled as the convolution group of `F`-algebra homomorphisms `G.obj →ₐ[F] F`. -/
abbrev RationalPoints (F : Type u) [Field F] (G : FiniteTypeCommHopfAlgCat.{u, u} F) : Type u :=
  WithConv (G.obj →ₐ[F] F)

/-- Over any nontrivially normed field `F`, the rational points `G(F)` of any finite-type affine
group `G` form a topological group in the point topology. -/
scoped instance instIsTopologicalGroupRationalPoints (F : Type u) [NontriviallyNormedField F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F) :
    IsTopologicalGroup (RationalPoints F G) :=
  inferInstance

/-- Over any nontrivially normed field `F`, the rational points `G(F)` of any finite-type affine
group `G` form a Hausdorff space. -/
scoped instance instT2SpaceRationalPoints (F : Type u) [NontriviallyNormedField F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F) : T2Space (RationalPoints F G) :=
  inferInstance

/-- Over a local field `F`, the rational points `G(F)` of any finite-type affine group `G` form a
locally compact space. -/
instance instLocallyCompactSpaceRationalPoints (F : Type u) [NontriviallyNormedField F]
    [hF : IsLocalField F] (G : FiniteTypeCommHopfAlgCat.{u, u} F) :
    LocallyCompactSpace (RationalPoints F G) := by
  have := hF.locallyCompact
  exact inferInstance

/-- Over a local field `F`, the rational points `G(F)` of any finite-type affine group `G` form a
second-countable space. -/
instance instSecondCountableTopologyRationalPoints (F : Type u) [NontriviallyNormedField F]
    [IsLocalField F] (G : FiniteTypeCommHopfAlgCat.{u, u} F) :
    SecondCountableTopology (RationalPoints F G) := by
  have := IsLocalField.secondCountableTopology F
  exact inferInstance

/-- The subgroup `H(F) ≤ G(F)` of `F`-rational points cut out by a Hopf ideal `I` of `G.obj`. -/
@[expose]
noncomputable def subgroupPoints (F : Type u) [Field F] (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (I : HopfIdeal F G.obj) : Subgroup (RationalPoints F G) :=
  CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F)

/-- An `F`-rational point of `G` belongs to `subgroupPoints F G I` if and only if it vanishes on
every element of the Hopf ideal `I`. -/
theorem mem_subgroupPoints_iff (F : Type u) [Field F] (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (I : HopfIdeal F G.obj) (g : RationalPoints F G) :
    g ∈ subgroupPoints F G I ↔ ∀ h : G.obj, h ∈ I → g.ofConv h = 0 :=
  CommHopfAlgCat.mem_quotientPointsSubgroup_iff G.obj I (CommAlgCat.of F F) g

/-- The zero Hopf ideal cuts out the full group `G(F)` of rational points. -/
@[simp]
theorem subgroupPoints_bot (F : Type u) [Field F] (G : FiniteTypeCommHopfAlgCat.{u, u} F) :
    subgroupPoints F G (⊥ : HopfIdeal F G.obj) = ⊤ := by
  ext g
  simp only [mem_subgroupPoints_iff, HopfIdeal.mem_bot, Subgroup.mem_top, iff_true]
  intro h hh
  rw [hh, map_zero]

/-- The augmentation ideal cuts out the trivial subgroup `{1}` of rational points. -/
@[simp]
theorem subgroupPoints_augmentation (F : Type u) [Field F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F) :
    subgroupPoints F G (HopfIdeal.augmentation F G.obj) = ⊥ := by
  ext g
  simp only [Subgroup.mem_bot]
  dsimp only [subgroupPoints]
  exact CommHopfAlgCat.mem_quotientPointsSubgroup_augmentation_iff G.obj (CommAlgCat.of F F) g

/-- Over any `T1` topological field `F`, the subgroup `subgroupPoints F G I` of `F`-rational
points cut out by a Hopf ideal `I` is closed in the point topology. -/
theorem isClosed_subgroupPoints (F : Type u) [Field F] [TopologicalSpace F] [T1Space F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F) (I : HopfIdeal F G.obj) :
    IsClosed (subgroupPoints F G I : Set (RationalPoints F G)) := by
  have hset : (subgroupPoints F G I : Set (RationalPoints F G)) =
      ⋂ h ∈ (I : Set G.obj), (fun g : RationalPoints F G ↦ g.ofConv h) ⁻¹' {0} := by
    ext g
    simp [mem_subgroupPoints_iff]
  rw [hset]
  exact isClosed_biInter fun h _ ↦ isClosed_singleton.preimage (continuous_eval_ofConv h)

/-- Over a topological semiring field `F` with closed points (`T1Space`), the coset space
`G(F) ⧸ H(F)` of `F`-rational points modulo any Hopf-ideal subgroup `H(F)` is Hausdorff. -/
theorem t2Space_quotient_subgroupPoints (F : Type u) [Field F] [TopologicalSpace F]
    [IsTopologicalSemiring F] [T1Space F] (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (I : HopfIdeal F G.obj) :
    T2Space (RationalPoints F G ⧸ subgroupPoints F G I) := by
  have : IsClosed (subgroupPoints F G I : Set (RationalPoints F G)) :=
    isClosed_subgroupPoints F G I
  exact QuotientGroup.instT2Space

end RationalPoints

/-! ### Minimal parabolic subgroups -/

section MinimalParabolic

universe u

/-- A Hopf ideal `I` of `G` defines a *minimal parabolic `F`-subgroup* when `I` is maximal
(in the contravariant Hopf-ideal order) among parabolic Hopf ideals of `G`. -/
@[expose]
def IsMinimalParabolic (F : Type u) [Field F] (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (I : HopfIdeal F G.obj) : Prop :=
  Maximal (fun J : HopfIdeal F G.obj ↦ HopfIdeal.IsParabolic F G.obj J) I

/-- A Hopf ideal `I` defines a minimal parabolic `F`-subgroup if and only if `I` is parabolic and
every parabolic Hopf ideal `J` with `I ≤ J` satisfies `J ≤ I`. -/
theorem isMinimalParabolic_iff (F : Type u) [Field F] (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (I : HopfIdeal F G.obj) :
    IsMinimalParabolic F G I ↔
      HopfIdeal.IsParabolic F G.obj I ∧
        ∀ J : HopfIdeal F G.obj, HopfIdeal.IsParabolic F G.obj J → I ≤ J → J ≤ I :=
  Iff.rfl

/-- Every minimal parabolic `F`-subgroup is parabolic. -/
theorem IsMinimalParabolic.isParabolic {F : Type u} [Field F]
    {G : FiniteTypeCommHopfAlgCat.{u, u} F} {I : HopfIdeal F G.obj}
    (hI : IsMinimalParabolic F G I) : HopfIdeal.IsParabolic F G.obj I :=
  hI.prop

/-- Every minimal parabolic `F`-subgroup is smooth over `F`. -/
theorem IsMinimalParabolic.smooth {F : Type u} [Field F]
    {G : FiniteTypeCommHopfAlgCat.{u, u} F} {I : HopfIdeal F G.obj}
    (hI : IsMinimalParabolic F G I) :
    smoothCommHopfAlgProperty F (CommHopfAlgCat.quotient G.obj I) :=
  hI.isParabolic.smooth

/-- Any parabolic `F`-subgroup contained in a minimal parabolic `F`-subgroup coincides with it
(in the contravariant Hopf-ideal order, `I ≤ J` implies `J = I`). -/
theorem IsMinimalParabolic.eq_of_le {F : Type u} [Field F]
    {G : FiniteTypeCommHopfAlgCat.{u, u} F} {I J : HopfIdeal F G.obj}
    (hI : IsMinimalParabolic F G I) (hJ : HopfIdeal.IsParabolic F G.obj J) (hIJ : I ≤ J) :
    J = I :=
  le_antisymm (hI.le_of_ge hJ hIJ) hIJ

/-- **Every Borel `F`-subgroup is a minimal parabolic `F`-subgroup.**

If `I` is a Borel Hopf ideal of `G`, then its base change `I_K` to `K = AlgebraicClosure F` is a
Borel subgroup of `G_K`. Any parabolic Hopf ideal `J` with `I ≤ J` base-changes to `J_K ≥ I_K`
containing some Borel `B` of `G_K`, so `I_K ≤ J_K ≤ B`. By minimality of `B` among Borel
candidates, `I_K ≤ B` forces `B ≤ I_K`, hence `J_K ≤ I_K`, and faithfully flat descent reflects
`J ≤ I`. -/
theorem isMinimalParabolic_of_isBorel {F : Type u} [Field F]
    {G : FiniteTypeCommHopfAlgCat.{u, u} F} {I : HopfIdeal F G.obj}
    (hI : HopfIdeal.IsBorel F G.obj I) : IsMinimalParabolic F G I := by
  refine (isMinimalParabolic_iff F G I).mpr ⟨hI.isParabolic, fun J hJ hIJ ↦ ?_⟩
  let K := AlgebraicClosure F
  have hI_cand : HopfIdeal.IsBorelCandidate K
      (FiniteTypeCommHopfAlgCat.baseChange (K := K) G)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) :=
    ((HopfIdeal.isBorelOverAlgClosed_iff K _ _).mp
      ((HopfIdeal.isBorel_iff_isBorelOverAlgClosed_baseChange F G.obj I).mp hI)).2.prop
  obtain ⟨B, hB, hJB⟩ := hJ.exists_le_isBorelOverAlgClosed
  have hIK_le_JK :
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) I ≤
        CommHopfAlgCat.baseChangeHopfIdeal (K := K) J :=
    CommHopfAlgCat.baseChangeHopfIdeal_mono hIJ
  have hB_le_IK : B ≤ CommHopfAlgCat.baseChangeHopfIdeal (K := K) I :=
    ((HopfIdeal.isBorelOverAlgClosed_iff K _ B).mp hB).2.le_of_le hI_cand (hIK_le_JK.trans hJB)
  have hJK_le_IK :
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) J ≤
        CommHopfAlgCat.baseChangeHopfIdeal (K := K) I :=
    hJB.trans hB_le_IK
  exact (CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat (K := K) J I).mp hJK_le_IK

end MinimalParabolic

/-! ### Maximal compact subgroups -/

section MaximalCompact

/-- A subgroup `K` of a topological group `G` is a *maximal compact subgroup* if `K` is maximal
under inclusion among subgroups of `G` with compact underlying set. -/
@[expose]
def IsMaximalCompactSubgroup {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) : Prop :=
  Maximal (fun H : Subgroup G ↦ IsCompact (H : Set G)) K

/-- A subgroup `K` is maximal compact if and only if `K` is compact and every compact subgroup
containing `K` is contained in `K`. -/
theorem isMaximalCompactSubgroup_iff {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) :
    IsMaximalCompactSubgroup K ↔
      IsCompact (K : Set G) ∧ ∀ H : Subgroup G, IsCompact (H : Set G) → K ≤ H → H ≤ K :=
  Iff.rfl

/-- A maximal compact subgroup is compact. -/
theorem IsMaximalCompactSubgroup.isCompact {G : Type*} [Group G] [TopologicalSpace G]
    {K : Subgroup G} (hK : IsMaximalCompactSubgroup K) : IsCompact (K : Set G) :=
  hK.prop

/-- In a Hausdorff topological group, every maximal compact subgroup is closed. -/
theorem IsMaximalCompactSubgroup.isClosed {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    {K : Subgroup G} (hK : IsMaximalCompactSubgroup K) : IsClosed (K : Set G) :=
  hK.isCompact.isClosed

/-- Every maximal compact subgroup is a compact topological space in the subspace topology. -/
theorem IsMaximalCompactSubgroup.compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    {K : Subgroup G} (hK : IsMaximalCompactSubgroup K) : CompactSpace K :=
  isCompact_iff_compactSpace.mp hK.isCompact

end MaximalCompact

/-! ### Finiteness of the scheme-theoretic center -/

section Center

universe u

/-- **Finiteness of rational central points of a semisimple group.**

For any semisimple finite-type affine group `G` over a field `F`, the group of `F`-rational
points of its scheme-theoretic center `Z(G)` is finite. This combines finiteness of the center's
coordinate algebra (`semisimpleCommHopfAlgProperty.moduleFinite_centerCoordinate`) with Dedekind's
linear independence of distinct `F`-algebra homomorphisms (`Finite.algHom`). -/
theorem finite_centerPoints_of_semisimple {F : Type u} [Field F]
    {G : FiniteTypeCommHopfAlgCat.{u, u} F} (hG : semisimpleCommHopfAlgProperty F G) :
    Finite (WithConv (CommHopfAlgCat.centerCoordinateHopfAlgebra G.obj →ₐ[F] F)) := by
  have : Module.Finite F (CommHopfAlgCat.centerCoordinateHopfAlgebra G.obj) :=
    hG.moduleFinite_centerCoordinate
  have : Finite (CommHopfAlgCat.centerCoordinateHopfAlgebra G.obj →ₐ[F] F) :=
    Finite.algHom F (CommHopfAlgCat.centerCoordinateHopfAlgebra G.obj) F
  exact Finite.of_equiv _ (WithConv.equiv _).symm

end Center

/-! ### Concrete examples on `SL₂` and `𝔾ₘ` -/

section Examples

universe u

private lemma finiteTypeCoordinateHopfAlgebra_eq_of (F : Type u) [Field F] (n : ℕ) :
    SpecialLinear.finiteTypeCoordinateHopfAlgebra F n =
      FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F n) := by
  apply CategoryTheory.ObjectProperty.FullSubcategory.ext
  exact SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj F n

/-- The special linear group `SL₂` is semisimple over every field `F`. -/
theorem semisimpleCommHopfAlgProperty_sl2 (F : Type u) [Field F] :
    semisimpleCommHopfAlgProperty F
      (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2)) := by
  rw [← finiteTypeCoordinateHopfAlgebra_eq_of F 2]
  exact SpecialLinear.semisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra F 2

/-- The upper-triangular Borel subgroup of `SL₂` is a minimal parabolic `F`-subgroup over
every field `F`. -/
theorem isMinimalParabolic_sl2_borel (F : Type u) [Field F] :
    IsMinimalParabolic F
      (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))
      (SpecialLinear.UpperTriangular.definingHopfIdeal F 2) :=
  isMinimalParabolic_of_isBorel (SpecialLinear.UpperTriangular.isBorel_definingHopfIdeal F 2)

/-- Over every nontrivially normed field `F` (in particular, every local field), the
group `SL₂(F)` of `F`-rational points of `SL₂` is not compact. -/
theorem not_compactSpace_rationalPoints_sl2 (F : Type u) [NontriviallyNormedField F] :
    ¬ CompactSpace
        (RationalPoints F
          (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))) := by
  intro hcomp
  let x01 : SpecialLinear.coordinateHopfAlgebra F 2 :=
    (GeneralLinear.genericMatrix F 2).map (SpecialLinear.coordinateMap F 2).hom 0 1
  have hcont : Continuous
      (fun g : RationalPoints F
          (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2)) ↦
        ‖g.ofConv x01‖) :=
    continuous_norm.comp (continuous_eval_ofConv x01)
  have hbdd : BddAbove (Set.range
      (fun g : RationalPoints F
          (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2)) ↦
        ‖g.ofConv x01‖)) :=
    (isCompact_univ.image hcont).bddAbove.mono
      (by rintro y ⟨g, rfl⟩; exact ⟨g, Set.mem_univ g, rfl⟩)
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm F M
  let uMat : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦
    if i = j then 1 else if i = 0 ∧ j = 1 then t else 0
  have hdet : uMat.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [uMat]
  let g : RationalPoints F
      (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2)) :=
    (SpecialLinear.pointsMulEquiv (R := F) (A := F) 2).symm ⟨uMat, hdet⟩
  have hval : g.ofConv x01 = t := by
    simpa [g, x01, uMat] using
      SpecialLinear.ofConv_pointsMulEquiv_symm_genericMatrix (R := F) (A := F) 2 ⟨uMat, hdet⟩ 0 1
  have hle : ‖g.ofConv x01‖ ≤ M := hM ⟨g, rfl⟩
  rw [hval] at hle
  exact ht.not_ge hle

/-- The rank-`1` split torus `𝔾ₘ` is not semisimple over any field `F` (its geometric
fibre is commutative, hence solvable, yet its augmentation ideal is not `⊥`). -/
theorem not_semisimple_gm (F : Type u) [Field F] :
    ¬ semisimpleCommHopfAlgProperty F
        (DiagonalizableGroup.coordinateRing F (SplitTorus.characterGroup (ULift.{u} (Fin 1)))) := by
  intro hss
  let K := AlgebraicClosure F
  let G := SplitTorus.characterGroup (ULift.{u} (Fin 1))
  let e : (FiniteTypeCommHopfAlgCat.baseChange (K := K)
      (DiagonalizableGroup.coordinateRing F G)).obj ≅
        (DiagonalizableGroup.coordinateRing K G).obj :=
    DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso F K G
  have hsolvK : geometricallySolvablePointsCommHopfAlgProperty K
      (DiagonalizableGroup.coordinateRing K G).obj :=
    geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm K _
  have hsolv : geometricallySolvablePointsCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.baseChange (K := K)
        (DiagonalizableGroup.coordinateRing F G)).obj :=
    (geometricallySolvablePointsCommHopfAlgProperty K).prop_of_iso e.symm hsolvK
  have hbot := hss.bot_eq_augmentation hsolv
  let g0 : Multiplicative (ULift.{u} (Fin 1) →₀ ℤ) :=
    Multiplicative.ofAdd (Finsupp.single (ULift.up (0 : Fin 1)) 1)
  let x : (DiagonalizableGroup.coordinateRing K G).obj :=
    MonoidAlgebra.single g0 (1 : K) - 1
  have hx_aug : e.inv.hom x ∈ HopfIdeal.augmentation K
      (FiniteTypeCommHopfAlgCat.baseChange (K := K) (DiagonalizableGroup.coordinateRing F G)) := by
    rw [HopfIdeal.mem_augmentation, CoalgHomClass.counit_comp_apply]
    simp only [x, map_sub, MonoidAlgebra.counit_single, Bialgebra.counit_one, sub_self]
  rw [← hbot] at hx_aug
  have hx0 : x = 0 := by
    have hinv0 : e.inv.hom x = 0 := (HopfIdeal.mem_bot.mp hx_aug)
    exact (ConcreteCategory.bijective_of_isIso e.inv).1 (by rw [hinv0, map_zero])
  have h10 : MonoidAlgebra.single g0 (1 : K) = (1 : MonoidAlgebra K G) := sub_eq_zero.mp hx0
  have hcoeff := congrArg (fun f : MonoidAlgebra K G ↦ f.coeff g0) h10
  have hne : g0 ≠ (1 : Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)) := by
    intro h
    have hadd : Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ) = 0 := by
      simpa [g0] using congrArg Multiplicative.toAdd h
    have h0 := congrArg (fun f : ULift.{u} (Fin 1) →₀ ℤ ↦ f (ULift.up 0)) hadd
    simp at h0
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single] at hcoeff
  simp [hne.symm] at hcoeff

private lemma continuous_pointsMulEquiv_sl (n : ℕ) :
    Continuous (SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℝ) n) := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j ↦ ?_)
  exact (continuous_eval_ofConv
    ((GeneralLinear.genericMatrix ℝ n).map (SpecialLinear.coordinateMap ℝ n).hom i j)).congr
    fun g ↦ (SpecialLinear.coe_pointsMulEquiv_apply ℝ n g i j).symm

private lemma isEmbedding_pointsMulEquiv_sl (n : ℕ) :
    Topology.IsEmbedding (SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℝ) n) := by
  let a : Fin n × Fin n → SpecialLinear.coordinateHopfAlgebra ℝ n := fun ij ↦
    (GeneralLinear.genericMatrix ℝ n).map (SpecialLinear.coordinateMap ℝ n).hom ij.1 ij.2
  have ha : Algebra.adjoin ℝ (Set.range a) = ⊤ :=
    SpecialLinear.adjoin_range_map_genericMatrix ℝ n
  let g : Matrix.SpecialLinearGroup (Fin n) ℝ → Fin n × Fin n → ℝ :=
    fun M ij ↦ (M : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2
  have hg : Continuous g :=
    continuous_pi fun ij ↦ continuous_subtype_val.matrix_elem ij.1 ij.2
  have hcomp : g ∘ SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℝ) n =
      (fun x ij ↦ x (a ij)) ∘ WithConv.ofConv := by
    funext x ij
    exact SpecialLinear.coe_pointsMulEquiv_apply ℝ n x ij.1 ij.2
  refine .of_comp (continuous_pointsMulEquiv_sl n) hg ?_
  rw [hcomp]
  exact (isEmbedding_eval_generators ha).comp isHomeomorph_ofConv.isEmbedding

private noncomputable def slPointsHomeomorph (n : ℕ) :
    RationalPoints ℝ
        (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ n)) ≃ₜ
      Matrix.SpecialLinearGroup (Fin n) ℝ where
  toEquiv := (SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℝ) n).toEquiv
  continuous_toFun := continuous_pointsMulEquiv_sl n
  continuous_invFun := (isEmbedding_pointsMulEquiv_sl n).continuous_iff.mpr <|
    continuous_id.congr fun M ↦
      ((SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℝ) n).apply_symm_apply M).symm

private def so2SubgroupSL2 : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ) where
  carrier := {M | (M : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℝ}
  one_mem' := (Matrix.specialUnitaryGroup (Fin 2) ℝ).one_mem
  mul_mem' := fun hA hB ↦ (Matrix.specialUnitaryGroup (Fin 2) ℝ).mul_mem hA hB
  inv_mem' := fun {M} hM ↦ by
    have hM_unit : (M : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.unitaryGroup (Fin 2) ℝ :=
      (Matrix.mem_specialUnitaryGroup_iff.mp hM).1
    have hinv_eq : ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        star (M : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hmul : (M : Matrix (Fin 2) (Fin 2) ℝ) *
          ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one]
      have hstar : star (M : Matrix (Fin 2) (Fin 2) ℝ) * (M : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hM_unit
      calc
        ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
            = 1 * ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) :=
              (Matrix.one_mul _).symm
        _ = (star (M : Matrix (Fin 2) (Fin 2) ℝ) * M) *
              ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
              rw [hstar]
        _ = star (M : Matrix (Fin 2) (Fin 2) ℝ) *
              (M * ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) :=
              Matrix.mul_assoc _ _ _
        _ = star (M : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hmul, Matrix.mul_one]
    rw [Set.mem_ofPred_eq, hinv_eq]
    exact Matrix.mem_specialUnitaryGroup_iff.mpr
      ⟨Unitary.star_mem hM_unit, by rw [← hinv_eq]; exact M⁻¹.det_coe⟩

private lemma isCompact_so2SubgroupSL2 :
    IsCompact (so2SubgroupSL2 : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ)) := by
  have hpre : (so2SubgroupSL2 : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ)) =
      Subtype.val ⁻¹'
        (Matrix.specialUnitaryGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) := rfl
  rw [hpre]
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isProperMap.isCompact_preimage
    TauCeti.Matrix.isCompact_specialUnitaryGroup

private lemma exists_so2_mul_upperTriangular_sl2 (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ∃ k ∈ so2SubgroupSL2,
      ∃ p : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        (p : Matrix (Fin 2) (Fin 2) ℝ).IsUpperTriangular ∧ k * p = M := by
  let a : ℝ := M 0 0
  let b : ℝ := M 0 1
  let c : ℝ := M 1 0
  let d : ℝ := M 1 1
  have hdetM : a * d - b * c = 1 := by
    have h := M.det_coe
    rw [Matrix.det_fin_two] at h
    exact h
  let r : ℝ := √(a ^ 2 + c ^ 2)
  have hr_sq : r ^ 2 = a ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hac_pos : 0 < a ^ 2 + c ^ 2 := by
    by_contra hle
    have h0 : a ^ 2 + c ^ 2 = 0 := le_antisymm (le_of_not_gt hle) (by positivity)
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    have hc0 : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    rw [ha0, hc0] at hdetM
    norm_num at hdetM
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hac_pos).ne'
  let kMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => a / r
    | ⟨0, _⟩, ⟨1, _⟩ => -c / r
    | ⟨1, _⟩, ⟨0, _⟩ => c / r
    | ⟨1, _⟩, ⟨1, _⟩ => a / r
  have hk_det : kMat.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [kMat, Matrix.of_apply]
    field_simp
    linarith
  let kSL : Matrix.SpecialLinearGroup (Fin 2) ℝ := ⟨kMat, hk_det⟩
  have hk_mem : kSL ∈ so2SubgroupSL2 := by
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, hk_det⟩
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kSL, kMat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] <;>
      field_simp <;> linarith
  let pMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => r
    | ⟨0, _⟩, ⟨1, _⟩ => (a * b + c * d) / r
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => 1 / r
  have hp_det : pMat.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [pMat, Matrix.of_apply]
    field_simp
    ring
  let pSL : Matrix.SpecialLinearGroup (Fin 2) ℝ := ⟨pMat, hp_det⟩
  have hmul : kSL * pSL = M := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [kSL, pSL, kMat, pMat, Matrix.mul_apply, Matrix.of_apply,
        Fin.sum_univ_two]
    · change a / r * r + -c / r * 0 = a
      field_simp; ring
    · change a / r * ((a * b + c * d) / r) + -c / r * (1 / r) = b
      field_simp; linear_combination -b * hr_sq + c * hdetM
    · change c / r * r + a / r * 0 = c
      field_simp; ring
    · change c / r * ((a * b + c * d) / r) + a / r * (1 / r) = d
      field_simp; linear_combination -d * hr_sq - a * hdetM
  have hp_upper : (pSL : Matrix (Fin 2) (Fin 2) ℝ).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · rfl
    · exact absurd hij (by decide)
  exact ⟨kSL, hk_mem, pSL, hp_upper, hmul⟩

/-- **Compact Iwasawa decomposition for `SL₂(ℝ)`**: there exists a compact subgroup `K`
(the image of `SO(2)`) of `SL₂(ℝ)` such that every `g ∈ SL₂(ℝ)` factors as `g = k * p` with
`k ∈ K` and `p` in the upper-triangular Borel subgroup `B(ℝ)`. -/
theorem exists_isCompact_iwasawa_sl2Real :
    ∃ K : Subgroup
        (RationalPoints ℝ
          (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))),
      IsCompact
          (K : Set (RationalPoints ℝ
            (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2)))) ∧
        ∀ g : RationalPoints ℝ
            (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2)),
          ∃ k ∈ K,
            ∃ p ∈ subgroupPoints ℝ
              (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))
              (SpecialLinear.UpperTriangular.definingHopfIdeal ℝ 2),
            g = k * p := by
  let e := SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℝ) 2
  let K : Subgroup
      (RationalPoints ℝ
        (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))) :=
    so2SubgroupSL2.comap e.toMonoidHom
  refine ⟨K, ?_, fun g ↦ ?_⟩
  · have hK_eq :
        (K : Set (RationalPoints ℝ
          (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2)))) =
        (slPointsHomeomorph 2) ⁻¹'
          (so2SubgroupSL2 : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ)) := rfl
    rw [hK_eq]
    exact (slPointsHomeomorph 2).isClosedEmbedding.isProperMap.isCompact_preimage
      isCompact_so2SubgroupSL2
  · obtain ⟨kSL, hk_mem, pSL, hp_upper, hmul⟩ := exists_so2_mul_upperTriangular_sl2 (e g)
    refine ⟨e.symm kSL, ?_, e.symm pSL, ?_, ?_⟩
    · change e (e.symm kSL) ∈ so2SubgroupSL2
      simpa using hk_mem
    · dsimp only [subgroupPoints]
      rw [SpecialLinear.UpperTriangular.mem_definingPointsSubgroup_iff]
      change e (e.symm pSL) ∈
        (upperTriangularGroup (Fin 2) ℝ).comap Matrix.SpecialLinearGroup.toGL
      rw [MulEquiv.apply_symm_apply, UpperTriangularGroup.mem_comap_toGL_iff]
      exact hp_upper
    · apply e.injective
      rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      exact hmul.symm

end Examples

end PaperLib.RepresentationTheory.SemisimpleLocal
