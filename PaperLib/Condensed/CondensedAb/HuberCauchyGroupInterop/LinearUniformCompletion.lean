/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Condensed.TopComparison
public import Mathlib.Topology.Category.Profinite.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.RingTheory.Huber.LocalizationTopology.CompleteSeparated.RefinementCategory

import Mathlib.Condensed.Explicit
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Linear-Uniform Abelian Completion and Profinite Sheaf Bridge for Huber Localizations

This module develops the nonarchimedean linear-uniform abelian group structure, null-sequence
convergent-sum duality, and profinite continuous-map sheaf exactness for Huber rational
localizations `Aₛ` (equipped with `locUniformSpace`) and their separated completions
`A⟨T/s⟩ = UniformSpace.Completion S` and `Presentation.completionLocObj`, proved under standard
Lean axioms.

## Main definitions

- `PaperLib.Condensed.CondensedAb.locOpenAddSubgroupBasis`,
  `PaperLib.Condensed.CondensedAb.completionLocOpenAddSubgroupBasis`: antitone `ℕ`-indexed
  bases of open additive subgroups of `S` and `UniformSpace.Completion S` built from the
  localization ideal-image filtrations.
- `PaperLib.Condensed.CondensedAb.completionLocNullSeqSubgroup`,
  `PaperLib.Condensed.CondensedAb.completionLocNullSeqSmul`,
  `PaperLib.Condensed.CondensedAb.completionLocNullSeqDualityPairing`,
  `PaperLib.Condensed.CondensedAb.nullSeqDelta`: the subgroup `c₀(A⟨T/s⟩)` of null sequences, its
  `D̂`-action, the convergent-sum duality pairing `⟨c, u⟩ = ∑' n, c n * u n`, and Kronecker delta
  null sequences.
- `PaperLib.Condensed.CondensedAb.nullSeqOnePointExt`,
  `PaperLib.Condensed.CondensedAb.nullSeqOnePointProfinite`: extension of sequences `ℕ → G` to
  `OnePoint ℕ` sending `∞ ↦ 0` and the profinite object `OnePoint ℕ`.
- `PaperLib.Condensed.CondensedAb.profiniteContSumAddEquiv`,
  `PaperLib.Condensed.CondensedAb.profiniteContDiffHom`,
  `PaperLib.Condensed.CondensedAb.profiniteContRestrictionHomMap`: finite coproduct splitting,
  equalizer difference homomorphism `p₁^* - p₂^*`, and functorial restriction pushforward on
  spaces of continuous maps `C(X, G)`.

## Main results

- `PaperLib.Condensed.CondensedAb.locUniformSpace_nonarchimedeanRing`,
  `PaperLib.Condensed.CondensedAb.locUniformSpace_hasBasis_nhds_zero`,
  `PaperLib.Condensed.CondensedAb.locUniformSpace_uniformity_hasBasis`,
  `PaperLib.Condensed.CondensedAb.completionLoc_nonarchimedeanRing`,
  `PaperLib.Condensed.CondensedAb.completionLoc_isClopen_idealImage`,
  `PaperLib.Condensed.CondensedAb.completionLoc_uniformity_hasBasis`,
  `PaperLib.Condensed.CondensedAb.completionLoc_cauchySeq_iff_tendsto_diff_zero`: nonarchimedean
  open-subgroup bases, clopenness, fundamental uniformity bases, `D̂`-linearity, and the
  consecutive-difference Cauchy sequence criterion on `S` and `A⟨T/s⟩`.
- `PaperLib.Condensed.CondensedAb.completionLoc_summable_iff_tendsto_zero`,
  `PaperLib.Condensed.CondensedAb.completionLoc_summable_ringOfDef_mul`,
  `PaperLib.Condensed.CondensedAb.completionLocNullSeqDualityPairing_eq_zero_of_forall_right`,
  `PaperLib.Condensed.CondensedAb.completionLocNullSeqDualityPairing_eq_zero_of_forall_left`,
  `PaperLib.Condensed.CondensedAb.completionLoc_tsum_mem_idealImage`,
  `PaperLib.Condensed.CondensedAb.completionLoc_map_tsum`,
  `PaperLib.Condensed.CondensedAb.nullSeq_iff_continuous_onePoint`: characterization of
  summability in `A⟨T/s⟩` as nullity, `D̂`-bilinear faithfulness and closed-subgroup stability of
  the duality pairing, continuous-homomorphism commutation, and the `OnePoint ℕ` bridge.
- `PaperLib.Condensed.CondensedAb.profiniteCont_pullback_injective`,
  `PaperLib.Condensed.CondensedAb.profiniteCont_equalizer_exact_iff`,
  `PaperLib.Condensed.CondensedAb.profiniteCont_sheaf_exact_sequence`,
  `PaperLib.Condensed.CondensedAb.profiniteCont_isLocallyConstant_mod_idealImage`,
  `PaperLib.Condensed.CondensedAb.profiniteCont_finite_range_mod_idealImage`,
  `PaperLib.Condensed.CondensedAb.condensedLoc_equalizerCondition`,
  `PaperLib.Condensed.CondensedAb.condensedLoc_completionLocObj_equalizerCondition`: surjective
  compact-Hausdorff cover equalizer exactness, local constancy and finiteness modulo `Îₙ`, and
  condensed Yoneda sheaf equalizer conditions.
- `PaperLib.Condensed.CondensedAb.locUniformSpace_discreteInt_nonarchimedeanAddGroup`:
  nonarchimedean localization uniformity on discrete `ℤ`.

## References

- [N. Bourbaki, *Elements of mathematics. General topology. Part 1*][bourbaki1966] (1966),
  Hermann / Addison-Wesley, Ch. III, MR205210.
- [R. Engelking, *General Topology*][engelking1989] (1989), 2nd ed., Heldermann Verlag,
  ISBN 3-88538-006-4, MR1039321.
- [M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4, Tome 1*][sga-4-tome-1] (1972),
  Lecture Notes in Mathematics 269, Springer, doi:10.1007/BFb0081551, Zbl 0234.00007.
- [P. Scholze, *Lectures on Condensed Mathematics*][scholze2019condensed] (2019), Lectures I–II,
  https://www.math.uni-bonn.de/people/scholze/Condensed.pdf.
- [P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*][MR4446467] (2020),
  Annals of Mathematics Studies 207, Princeton University Press, ISBN 978-0-691-20209-9, MR4446467.
- [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (2019), arXiv:1910.05934, §5.6 (Prop. & Def. 5.51),
  Remark 6.8, §§8.1–8.2.

## Tags

condensed abelian groups, Huber rings, rational localization, nonarchimedean completion,
null sequences, profinite sheaf exactness
-/

public section

open Filter Topology UniformSpace CategoryTheory
open TauCeti.Huber TauCeti.Huber.PairOfDefinition

namespace PaperLib.Condensed.CondensedAb

/-! ### Section 1: Linear-topological open-subgroup bases for `locUniformSpace` and `A⟨T/s⟩` -/

section LinearUniformBasis

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
variable (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*)
variable [CommRing S] [Algebra A S] [IsLocalization.Away s S]
variable (hden : P.HasDenominatorPower T s S)

/-- The rational localization `S` equipped with `locUniformSpace` is a nonarchimedean ring. -/
theorem locUniformSpace_nonarchimedeanRing :
    let _ := P.locUniformSpace T s S hden
    NonarchimedeanRing S := by
  have h := P.nonarchimedeanRing_locTopology T s S hden
  rwa [← P.locUniformSpace_toTopologicalSpace T s S hden] at h

/-- The rational localization `S` equipped with `locUniformSpace` is a nonarchimedean additive
group. -/
theorem locUniformSpace_nonarchimedeanAddGroup :
    let _ := P.locUniformSpace T s S hden
    NonarchimedeanAddGroup S := by
  intro _
  have _ := locUniformSpace_nonarchimedeanRing P T s S hden
  infer_instance

/-- The `n`-th basic open additive subgroup of `S` for `locUniformSpace`, given by
`locIdealImage P T s S n`. -/
noncomputable def locOpenAddSubgroupBasis (n : ℕ) :
    let _ := P.locUniformSpace T s S hden
    OpenAddSubgroup S :=
  let _ := P.locUniformSpace T s S hden
  ⟨P.locIdealImage T s S n, by
    have h := P.isOpen_locIdealImage T s S hden n
    rwa [← P.locUniformSpace_toTopologicalSpace T s S hden] at h⟩

/-- The underlying additive subgroup of `locOpenAddSubgroupBasis n` is
`locIdealImage P T s S n`. -/
@[simp]
theorem locOpenAddSubgroupBasis_toAddSubgroup (n : ℕ) :
    let _ := P.locUniformSpace T s S hden
    (locOpenAddSubgroupBasis P T s S hden n).toAddSubgroup =
      P.locIdealImage T s S n := by
  rw [locOpenAddSubgroupBasis]

/-- Membership in `locOpenAddSubgroupBasis n` is membership in `locIdealImage P T s S n`. -/
@[simp]
theorem mem_locOpenAddSubgroupBasis_iff (n : ℕ) (x : S) :
    let _ := P.locUniformSpace T s S hden
    x ∈ locOpenAddSubgroupBasis P T s S hden n ↔
      x ∈ P.locIdealImage T s S n := by
  rw [locOpenAddSubgroupBasis]
  rfl

/-- The basic open additive subgroups of `locUniformSpace` form an antitone filtration. -/
theorem locOpenAddSubgroupBasis_antitone :
    let _ := P.locUniformSpace T s S hden
    Antitone (locOpenAddSubgroupBasis P T s S hden) := by
  intro _ m n hmn x hx
  exact (mem_locOpenAddSubgroupBasis_iff P T s S hden m x).mpr
    (P.locIdealImage_antitone T s S hmn
      ((mem_locOpenAddSubgroupBasis_iff P T s S hden n x).mp hx))

/-- The basic open additive subgroups `locOpenAddSubgroupBasis n` form a neighborhood
basis of `0` in `S` for `locUniformSpace`. -/
theorem locUniformSpace_hasBasis_nhds_zero :
    let _ := P.locUniformSpace T s S hden
    (𝓝 (0 : S)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (locOpenAddSubgroupBasis P T s S hden n : Set S) := by
  intro _
  have h := P.hasBasis_nhds_zero_locTopology T s S hden
  rw [← P.locUniformSpace_toTopologicalSpace T s S hden] at h
  convert h using 2 with n
  ext x
  exact mem_locOpenAddSubgroupBasis_iff P T s S hden n x

/-- Fundamental uniformity basis for `locUniformSpace`: entourages of the form
`{(x, y) | y - x ∈ locIdealImage n}`. -/
theorem locUniformSpace_uniformity_hasBasis :
    let _ := P.locUniformSpace T s S hden
    (uniformity S).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ {p : S × S | p.2 - p.1 ∈ P.locIdealImage T s S n} := by
  intro _
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  rw [uniformity_eq_comap_nhds_zero S]
  have h := (locUniformSpace_hasBasis_nhds_zero P T s S hden).comap (fun p : S × S ↦ p.2 - p.1)
  convert h using 2 with n
  ext p
  exact (mem_locOpenAddSubgroupBasis_iff P T s S hden n (p.2 - p.1)).symm

/-- The completed rational localization `UniformSpace.Completion S` is a nonarchimedean ring. -/
theorem completionLoc_nonarchimedeanRing :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    NonarchimedeanRing (UniformSpace.Completion S) := by
  intro _ _ _
  have _ := locUniformSpace_nonarchimedeanRing P T s S hden
  infer_instance

/-- The completed rational localization `UniformSpace.Completion S` is a nonarchimedean additive
group. -/
theorem completionLoc_nonarchimedeanAddGroup :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    NonarchimedeanAddGroup (UniformSpace.Completion S) := by
  intro _ _
  have _ := locUniformSpace_nonarchimedeanAddGroup P T s S hden
  infer_instance

/-- The `n`-th basic open additive subgroup of `UniformSpace.Completion S`, given by
`(P.localizationUniform T s S hden).completionIdealImage n`. -/
noncomputable def completionLocOpenAddSubgroupBasis (n : ℕ) :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    OpenAddSubgroup (UniformSpace.Completion S) :=
  let _ := P.locUniformSpace T s S hden
  let _ := P.isUniformAddGroup_locUniformSpace T s S hden
  let _ := P.isTopologicalRing_locUniformSpace T s S hden
  ⟨(P.localizationUniform T s S hden).completionIdealImage n,
    (P.localizationUniform T s S hden).isOpen_completionIdealImage n⟩

/-- The underlying additive subgroup of `completionLocOpenAddSubgroupBasis n` is
`completionIdealImage n`. -/
@[simp]
theorem completionLocOpenAddSubgroupBasis_toAddSubgroup (n : ℕ) :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    (completionLocOpenAddSubgroupBasis P T s S hden n).toAddSubgroup =
      (P.localizationUniform T s S hden).completionIdealImage n := by
  rw [completionLocOpenAddSubgroupBasis]

/-- Membership in `completionLocOpenAddSubgroupBasis n` is membership in
`completionIdealImage n`. -/
@[simp]
theorem mem_completionLocOpenAddSubgroupBasis_iff (n : ℕ) :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ x : UniformSpace.Completion S,
      x ∈ completionLocOpenAddSubgroupBasis P T s S hden n ↔
        x ∈ (P.localizationUniform T s S hden).completionIdealImage n := by
  intro _ _ _ x
  rw [completionLocOpenAddSubgroupBasis]
  rfl

/-- The basic open additive subgroups of `UniformSpace.Completion S` form an antitone
filtration. -/
theorem completionLocOpenAddSubgroupBasis_antitone :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    Antitone (completionLocOpenAddSubgroupBasis P T s S hden) := by
  intro _ _ _ m n hmn x hx
  rw [mem_completionLocOpenAddSubgroupBasis_iff] at hx ⊢
  exact (P.localizationUniform T s S hden).completionIdealImage_anti hmn hx

/-- The basic open additive subgroups `completionIdealImage n` form a neighborhood
basis of `0` in `UniformSpace.Completion S`. -/
theorem completionLoc_hasBasis_nhds_zero :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    (𝓝 (0 : UniformSpace.Completion S)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ ((P.localizationUniform T s S hden).completionIdealImage n :
        Set (UniformSpace.Completion S)) := by
  intro _ _ _
  exact (P.localizationUniform T s S hden).hasBasis_nhds_zero_completion

/-- Every basic subgroup `completionIdealImage n` of `UniformSpace.Completion S` is clopen. -/
theorem completionLoc_isClopen_idealImage (n : ℕ) :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    IsClopen ((P.localizationUniform T s S hden).completionIdealImage n :
      Set (UniformSpace.Completion S)) := by
  intro _ _ _
  convert (completionLocOpenAddSubgroupBasis P T s S hden n).isClopen using 1
  ext x
  exact (mem_completionLocOpenAddSubgroupBasis_iff P T s S hden n x).symm

/-- Fundamental uniformity basis for `UniformSpace.Completion S`: entourages of the form
`{(x, y) | y - x ∈ completionIdealImage n}`. -/
theorem completionLoc_uniformity_hasBasis :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    (uniformity (UniformSpace.Completion S)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ {p : UniformSpace.Completion S × UniformSpace.Completion S |
        p.2 - p.1 ∈ (P.localizationUniform T s S hden).completionIdealImage n} := by
  intro _ _ _
  rw [uniformity_eq_comap_nhds_zero (UniformSpace.Completion S)]
  exact (completionLoc_hasBasis_nhds_zero P T s S hden).comap
    (fun p : UniformSpace.Completion S × UniformSpace.Completion S ↦ p.2 - p.1)

/-- Nonarchimedean Cauchy sequence criterion in `UniformSpace.Completion S`: a sequence is Cauchy
if and only if its consecutive differences `f (n + 1) - f n` converge to `0`. -/
theorem completionLoc_cauchySeq_iff_tendsto_diff_zero :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    ∀ f : ℕ → UniformSpace.Completion S,
      CauchySeq f ↔ Tendsto (fun n ↦ f (n + 1) - f n) atTop (𝓝 0) := by
  intro _ _ f
  have _ := completionLoc_nonarchimedeanAddGroup P T s S hden
  constructor
  · intro hf
    have h1 := hf.tendsto_uniformity
    rw [uniformity_eq_comap_nhds_zero (UniformSpace.Completion S), tendsto_comap_iff,
      ← prod_atTop_atTop_eq] at h1
    exact h1.comp (tendsto_id.prodMk (tendsto_add_atTop_nat 1))
  · exact NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero

/-- The open ring of definition `D̂` of `UniformSpace.Completion S` is clopen. -/
theorem completionLoc_ringOfDef_isClopen :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    IsClopen ((P.localizationUniform T s S hden).completionRingOfDefinition :
      Set (UniformSpace.Completion S)) := by
  intro _ _ _
  let U : OpenAddSubgroup (UniformSpace.Completion S) :=
    ⟨(P.localizationUniform T s S hden).completionRingOfDefinition.toAddSubgroup,
      (P.localizationUniform T s S hden).isOpen_completionRingOfDefinition⟩
  exact U.isClopen

/-- Left `D̂`-linearity of the basic open additive subgroups `completionIdealImage n`. -/
theorem completionLoc_ringOfDef_mul_mem_idealImage (n : ℕ) :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ {d x : UniformSpace.Completion S},
      d ∈ (P.localizationUniform T s S hden).completionRingOfDefinition →
      x ∈ (P.localizationUniform T s S hden).completionIdealImage n →
      d * x ∈ (P.localizationUniform T s S hden).completionIdealImage n := by
  intro _ _ _ d x hd hx
  exact (P.localizationUniform T s S hden).mul_mem_completionIdealImage hd hx

/-- Right `D̂`-linearity of the basic open additive subgroups `completionIdealImage n`. -/
theorem completionLoc_mul_ringOfDef_mem_idealImage (n : ℕ) :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ {x d : UniformSpace.Completion S},
      x ∈ (P.localizationUniform T s S hden).completionIdealImage n →
      d ∈ (P.localizationUniform T s S hden).completionRingOfDefinition →
      x * d ∈ (P.localizationUniform T s S hden).completionIdealImage n := by
  intro _ _ _ x d hx hd
  rw [mul_comm]
  exact (P.localizationUniform T s S hden).mul_mem_completionIdealImage hd hx

end LinearUniformBasis

/-! ### Section 2: Null-sequence convergent-sum duality over open rings of definition -/

section NullSeqDuality

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
variable (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*)
variable [CommRing S] [Algebra A S] [IsLocalization.Away s S]
variable (hden : P.HasDenominatorPower T s S)

/-- In `UniformSpace.Completion S`, a sequence is unconditionally summable if and only if it
converges to `0`. -/
theorem completionLoc_summable_iff_tendsto_zero :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    ∀ u : ℕ → UniformSpace.Completion S, Summable u ↔ Tendsto u atTop (𝓝 0) := by
  intro _ _ u
  have _ := completionLoc_nonarchimedeanAddGroup P T s S hden
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]

/-- Multiplying a null sequence in `UniformSpace.Completion S` pointwise by any sequence in the
open ring of definition `D̂` yields a null sequence. -/
theorem completionLoc_tendsto_ringOfDef_mul_zero :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ (c : ℕ → (P.localizationUniform T s S hden).completionRingOfDefinition)
      {u : ℕ → UniformSpace.Completion S},
      Tendsto u atTop (𝓝 0) →
      Tendsto (fun n ↦ (c n : UniformSpace.Completion S) * u n) atTop (𝓝 0) := by
  intro _ _ _ c u hu
  rw [(completionLoc_hasBasis_nhds_zero P T s S hden).tendsto_right_iff]
  intro m _
  have hmu : ∀ᶠ n in atTop, u n ∈ (P.localizationUniform T s S hden).completionIdealImage m :=
    ((completionLoc_hasBasis_nhds_zero P T s S hden).tendsto_right_iff.mp hu) m trivial
  filter_upwards [hmu] with n hn
  exact (P.localizationUniform T s S hden).mul_mem_completionIdealImage (c n).2 hn

/-- Multiplying a null sequence in `UniformSpace.Completion S` pointwise by any sequence in the
open ring of definition `D̂` yields a summable sequence. -/
theorem completionLoc_summable_ringOfDef_mul :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ (c : ℕ → (P.localizationUniform T s S hden).completionRingOfDefinition)
      {u : ℕ → UniformSpace.Completion S},
      Tendsto u atTop (𝓝 0) →
      Summable (fun n ↦ (c n : UniformSpace.Completion S) * u n) := by
  intro _ _ _ c u hu
  exact (completionLoc_summable_iff_tendsto_zero P T s S hden _).mpr
    (completionLoc_tendsto_ringOfDef_mul_zero P T s S hden c hu)

/-- The additive subgroup of null sequences (`c₀`) in `UniformSpace.Completion S`. -/
noncomputable def completionLocNullSeqSubgroup :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    AddSubgroup (ℕ → UniformSpace.Completion S) :=
  let _ := P.locUniformSpace T s S hden
  let _ := P.isUniformAddGroup_locUniformSpace T s S hden
  { carrier := {u | Tendsto u atTop (𝓝 0)}
    zero_mem' := tendsto_const_nhds
    add_mem' := fun {u v} hu hv ↦ by
      change Tendsto (fun n ↦ u n + v n) atTop (𝓝 0)
      simpa only [add_zero] using hu.add hv
    neg_mem' := fun {u} hu ↦ by
      change Tendsto (fun n ↦ -u n) atTop (𝓝 0)
      simpa only [neg_zero] using hu.neg }

/-- Membership in `completionLocNullSeqSubgroup` is convergence to `0` along `atTop`. -/
@[simp]
theorem mem_completionLocNullSeqSubgroup_iff :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    ∀ u : ℕ → UniformSpace.Completion S,
      u ∈ completionLocNullSeqSubgroup P T s S hden ↔ Tendsto u atTop (𝓝 0) := by
  intro _ _ u
  rw [completionLocNullSeqSubgroup]
  rfl

/-- Every element of `completionLocNullSeqSubgroup` converges to `0`. -/
theorem completionLocNullSeqSubgroup_tendsto_zero :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    ∀ u : completionLocNullSeqSubgroup P T s S hden,
      Tendsto (u : ℕ → UniformSpace.Completion S) atTop (𝓝 0) := by
  intro _ _ u
  exact (mem_completionLocNullSeqSubgroup_iff P T s S hden u.1).mp u.2

/-- Constant-scalar multiplication of a null sequence by an element of the open ring of
definition `D̂` stays in `completionLocNullSeqSubgroup`. -/
noncomputable def completionLocNullSeqSmul :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    (P.localizationUniform T s S hden).completionRingOfDefinition →
      completionLocNullSeqSubgroup P T s S hden →
      completionLocNullSeqSubgroup P T s S hden :=
  let _ := P.locUniformSpace T s S hden
  let _ := P.isUniformAddGroup_locUniformSpace T s S hden
  let _ := P.isTopologicalRing_locUniformSpace T s S hden
  fun d u ↦ ⟨fun n ↦ (d : UniformSpace.Completion S) * u.1 n,
    (mem_completionLocNullSeqSubgroup_iff P T s S hden _).mpr <|
      completionLoc_tendsto_ringOfDef_mul_zero P T s S hden (fun _ ↦ d)
        (completionLocNullSeqSubgroup_tendsto_zero P T s S hden u)⟩

/-- Pointwise evaluation of `completionLocNullSeqSmul`. -/
@[simp]
theorem completionLocNullSeqSmul_apply :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ (d : (P.localizationUniform T s S hden).completionRingOfDefinition)
      (u : completionLocNullSeqSubgroup P T s S hden) (n : ℕ),
      (completionLocNullSeqSmul P T s S hden d u).1 n =
        (d : UniformSpace.Completion S) * u.1 n := by
  intro _ _ _ d u n
  rw [completionLocNullSeqSmul]

/-- The convergent-sum duality pairing between bounded sequences `ℕ → D̂` and null sequences
`u ∈ c₀(A⟨T/s⟩)`, given by `⟨c, u⟩ = ∑' n, (c n : A⟨T/s⟩) * u n`. -/
noncomputable def completionLocNullSeqDualityPairing :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    (ℕ → (P.localizationUniform T s S hden).completionRingOfDefinition) →
      completionLocNullSeqSubgroup P T s S hden →
      UniformSpace.Completion S :=
  let _ := P.locUniformSpace T s S hden
  let _ := P.isUniformAddGroup_locUniformSpace T s S hden
  let _ := P.isTopologicalRing_locUniformSpace T s S hden
  fun c u ↦ ∑' n, (c n : UniformSpace.Completion S) * u.1 n

/-- Evaluation formula for `completionLocNullSeqDualityPairing`. -/
theorem completionLocNullSeqDualityPairing_apply :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ c u,
      completionLocNullSeqDualityPairing P T s S hden c u =
        ∑' n, (c n : UniformSpace.Completion S) * u.1 n := by
  intro _ _ _ c u
  rw [completionLocNullSeqDualityPairing]

/-- Zero on the left of `completionLocNullSeqDualityPairing`. -/
@[simp]
theorem completionLocNullSeqDualityPairing_zero_left :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ u : completionLocNullSeqSubgroup P T s S hden,
      completionLocNullSeqDualityPairing P T s S hden 0 u = 0 := by
  intro _ _ _ u
  rw [completionLocNullSeqDualityPairing_apply]
  simp

/-- Zero on the right of `completionLocNullSeqDualityPairing`. -/
@[simp]
theorem completionLocNullSeqDualityPairing_zero_right :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ c : ℕ → (P.localizationUniform T s S hden).completionRingOfDefinition,
      completionLocNullSeqDualityPairing P T s S hden c 0 = 0 := by
  intro _ _ _ c
  rw [completionLocNullSeqDualityPairing_apply]
  simp

/-- Left additivity of `completionLocNullSeqDualityPairing`. -/
@[simp]
theorem completionLocNullSeqDualityPairing_add_left :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ (c₁ c₂ : ℕ → (P.localizationUniform T s S hden).completionRingOfDefinition)
      (u : completionLocNullSeqSubgroup P T s S hden),
      completionLocNullSeqDualityPairing P T s S hden (c₁ + c₂) u =
        completionLocNullSeqDualityPairing P T s S hden c₁ u +
          completionLocNullSeqDualityPairing P T s S hden c₂ u := by
  intro _ _ _ c₁ c₂ u
  simp only [completionLocNullSeqDualityPairing_apply]
  have hu := completionLocNullSeqSubgroup_tendsto_zero P T s S hden u
  have h1 := completionLoc_summable_ringOfDef_mul P T s S hden c₁ hu
  have h2 := completionLoc_summable_ringOfDef_mul P T s S hden c₂ hu
  rw [← h1.tsum_add h2]
  congr 1
  ext n
  simp [add_mul]

/-- Right additivity of `completionLocNullSeqDualityPairing`. -/
@[simp]
theorem completionLocNullSeqDualityPairing_add_right :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ (c : ℕ → (P.localizationUniform T s S hden).completionRingOfDefinition)
      (u v : completionLocNullSeqSubgroup P T s S hden),
      completionLocNullSeqDualityPairing P T s S hden c (u + v) =
        completionLocNullSeqDualityPairing P T s S hden c u +
          completionLocNullSeqDualityPairing P T s S hden c v := by
  intro _ _ _ c u v
  simp only [completionLocNullSeqDualityPairing_apply]
  have h1 := completionLoc_summable_ringOfDef_mul P T s S hden c
    (completionLocNullSeqSubgroup_tendsto_zero P T s S hden u)
  have h2 := completionLoc_summable_ringOfDef_mul P T s S hden c
    (completionLocNullSeqSubgroup_tendsto_zero P T s S hden v)
  rw [← h1.tsum_add h2]
  congr 1
  ext n
  simp [mul_add]

/-- Left negation of `completionLocNullSeqDualityPairing`. -/
@[simp]
theorem completionLocNullSeqDualityPairing_neg_left :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ c u,
      completionLocNullSeqDualityPairing P T s S hden (-c) u =
        -completionLocNullSeqDualityPairing P T s S hden c u := by
  intro _ _ _ c u
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← completionLocNullSeqDualityPairing_add_left, neg_add_cancel,
    completionLocNullSeqDualityPairing_zero_left]

/-- Right negation of `completionLocNullSeqDualityPairing`. -/
@[simp]
theorem completionLocNullSeqDualityPairing_neg_right :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ c u,
      completionLocNullSeqDualityPairing P T s S hden c (-u) =
        -completionLocNullSeqDualityPairing P T s S hden c u := by
  intro _ _ _ c u
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← completionLocNullSeqDualityPairing_add_right, neg_add_cancel,
    completionLocNullSeqDualityPairing_zero_right]

/-- Left `D̂`-linearity of `completionLocNullSeqDualityPairing`. -/
@[simp]
theorem completionLocNullSeqDualityPairing_smul_left :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ (d : (P.localizationUniform T s S hden).completionRingOfDefinition)
      (c : ℕ → (P.localizationUniform T s S hden).completionRingOfDefinition)
      (u : completionLocNullSeqSubgroup P T s S hden),
      completionLocNullSeqDualityPairing P T s S hden (fun n ↦ d * c n) u =
        (d : UniformSpace.Completion S) *
          completionLocNullSeqDualityPairing P T s S hden c u := by
  intro _ _ _ d c u
  simp only [completionLocNullSeqDualityPairing_apply]
  have hsum := (completionLoc_summable_ringOfDef_mul P T s S hden c
    (completionLocNullSeqSubgroup_tendsto_zero P T s S hden u)).hasSum
  have hmul : HasSum (fun n ↦ ((d * c n : _) : UniformSpace.Completion S) * u.1 n)
      ((d : UniformSpace.Completion S) * ∑' n, (c n : UniformSpace.Completion S) * u.1 n) := by
    convert hsum.mul_left (d : UniformSpace.Completion S) using 1
    ext n
    simp [mul_assoc]
  exact hmul.tsum_eq

/-- Right `D̂`-linearity of `completionLocNullSeqDualityPairing`. -/
@[simp]
theorem completionLocNullSeqDualityPairing_smul_right :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ (d : (P.localizationUniform T s S hden).completionRingOfDefinition)
      (c : ℕ → (P.localizationUniform T s S hden).completionRingOfDefinition)
      (u : completionLocNullSeqSubgroup P T s S hden),
      completionLocNullSeqDualityPairing P T s S hden c
          (completionLocNullSeqSmul P T s S hden d u) =
        (d : UniformSpace.Completion S) *
          completionLocNullSeqDualityPairing P T s S hden c u := by
  intro _ _ _ d c u
  simp only [completionLocNullSeqDualityPairing_apply]
  have hsum := (completionLoc_summable_ringOfDef_mul P T s S hden c
    (completionLocNullSeqSubgroup_tendsto_zero P T s S hden u)).hasSum
  have hmul : HasSum
      (fun n ↦ (c n : UniformSpace.Completion S) *
        (completionLocNullSeqSmul P T s S hden d u).1 n)
      ((d : UniformSpace.Completion S) * ∑' n, (c n : UniformSpace.Completion S) * u.1 n) := by
    convert hsum.mul_left (d : UniformSpace.Completion S) using 1
    ext n
    simp [mul_left_comm]
  exact hmul.tsum_eq

/-- The Kronecker delta null sequence concentrated at index `k` with value `x`. -/
noncomputable def nullSeqDelta :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    ℕ → UniformSpace.Completion S → completionLocNullSeqSubgroup P T s S hden :=
  let _ := P.locUniformSpace T s S hden
  let _ := P.isUniformAddGroup_locUniformSpace T s S hden
  fun k x ↦
    ⟨fun n ↦ if n = k then x else 0, by
      rw [mem_completionLocNullSeqSubgroup_iff]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop k] with n hn
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hn)).symm⟩

/-- Pointwise evaluation of the Kronecker delta null sequence. -/
@[simp]
theorem nullSeqDelta_apply :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    ∀ (k : ℕ) (x : UniformSpace.Completion S) (n : ℕ),
      (nullSeqDelta P T s S hden k x).1 n = if n = k then x else 0 := by
  intro _ _ k x n
  rw [nullSeqDelta]

/-- Pairing any sequence `c : ℕ → D̂` with the Kronecker delta sequence at `(k, x)` evaluates to
`(c k : A⟨T/s⟩) * x`. -/
@[simp]
theorem completionLocNullSeqDualityPairing_delta :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ (c : ℕ → (P.localizationUniform T s S hden).completionRingOfDefinition)
      (k : ℕ) (x : UniformSpace.Completion S),
      completionLocNullSeqDualityPairing P T s S hden c (nullSeqDelta P T s S hden k x) =
        (c k : UniformSpace.Completion S) * x := by
  intro _ _ _ c k x
  rw [completionLocNullSeqDualityPairing_apply]
  rw [tsum_eq_single k]
  · simp
  · intro n hn
    simp [hn]

/-- Left faithfulness (non-degeneracy) of the convergent-sum duality pairing: if `⟨c, u⟩ = 0`
for all null sequences `u`, then `c = 0`. -/
theorem completionLocNullSeqDualityPairing_eq_zero_of_forall_right :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ {c : ℕ → (P.localizationUniform T s S hden).completionRingOfDefinition},
      (∀ u : completionLocNullSeqSubgroup P T s S hden,
        completionLocNullSeqDualityPairing P T s S hden c u = 0) →
      c = 0 := by
  intro _ _ _ c hc
  ext k
  have hk := hc (nullSeqDelta P T s S hden k 1)
  rw [completionLocNullSeqDualityPairing_delta, mul_one] at hk
  exact hk

/-- Right faithfulness (non-degeneracy) of the convergent-sum duality pairing: if `⟨c, u⟩ = 0`
for all bounded sequences `c : ℕ → D̂`, then `u = 0`. -/
theorem completionLocNullSeqDualityPairing_eq_zero_of_forall_left :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ {u : completionLocNullSeqSubgroup P T s S hden},
      (∀ c : ℕ → (P.localizationUniform T s S hden).completionRingOfDefinition,
        completionLocNullSeqDualityPairing P T s S hden c u = 0) →
      u = 0 := by
  intro _ _ _ u hu
  ext k
  classical
  let e : ℕ → (P.localizationUniform T s S hden).completionRingOfDefinition :=
    fun n ↦ if n = k then 1 else 0
  have hk := hu e
  rw [completionLocNullSeqDualityPairing_apply] at hk
  rw [tsum_eq_single k] at hk
  · simpa [e] using hk
  · intro n hn
    simp [e, hn]

/-- Closed-subgroup preservation of `tsum`: if every term of a null sequence lies in
`completionIdealImage m`, then its infinite sum lies in `completionIdealImage m`. -/
theorem completionLoc_tsum_mem_idealImage (m : ℕ) :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ {u : ℕ → UniformSpace.Completion S},
      Tendsto u atTop (𝓝 0) →
      (∀ n, u n ∈ (P.localizationUniform T s S hden).completionIdealImage m) →
      (∑' n, u n) ∈ (P.localizationUniform T s S hden).completionIdealImage m := by
  intro _ _ _ u hu hm
  exact ((completionLoc_summable_iff_tendsto_zero P T s S hden u).mpr hu).hasSum.mem
    (completionLoc_isClopen_idealImage P T s S hden m).isClosed hm

/-- `completionIdealImage m` preservation for `completionLocNullSeqDualityPairing`: if every
term of `u` lies in `completionIdealImage m`, then `⟨c, u⟩ ∈ completionIdealImage m`. -/
theorem completionLocNullSeqDualityPairing_mem_idealImage (m : ℕ) :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ (c : ℕ → (P.localizationUniform T s S hden).completionRingOfDefinition)
      {u : completionLocNullSeqSubgroup P T s S hden},
      (∀ n, u.1 n ∈ (P.localizationUniform T s S hden).completionIdealImage m) →
      completionLocNullSeqDualityPairing P T s S hden c u ∈
        (P.localizationUniform T s S hden).completionIdealImage m := by
  intro _ _ _ c u hm
  rw [completionLocNullSeqDualityPairing_apply]
  exact completionLoc_tsum_mem_idealImage P T s S hden m
    (completionLoc_tendsto_ringOfDef_mul_zero P T s S hden c
      (completionLocNullSeqSubgroup_tendsto_zero P T s S hden u))
    (fun n ↦ (P.localizationUniform T s S hden).mul_mem_completionIdealImage (c n).2 (hm n))

/-- Continuous additive homomorphisms out of `UniformSpace.Completion S` into a Hausdorff
topological abelian group commute with convergent sums of null sequences. -/
theorem completionLoc_map_tsum {H : Type*} [AddCommGroup H] [TopologicalSpace H] [T2Space H] :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    ∀ (φ : UniformSpace.Completion S →+ H) (_ : Continuous φ)
      {u : ℕ → UniformSpace.Completion S},
      Tendsto u atTop (𝓝 0) →
      φ (∑' n, u n) = ∑' n, φ (u n) := by
  intro _ _ φ hφ u hu
  exact ((completionLoc_summable_iff_tendsto_zero P T s S hden u).mpr hu).map_tsum φ hφ

/-- Continuous additive homomorphisms commute with `completionLocNullSeqDualityPairing`. -/
theorem completionLoc_map_nullSeqDualityPairing {H : Type*} [AddCommGroup H]
    [TopologicalSpace H] [T2Space H] :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ (φ : UniformSpace.Completion S →+ H) (_ : Continuous φ)
      (c : ℕ → (P.localizationUniform T s S hden).completionRingOfDefinition)
      (u : completionLocNullSeqSubgroup P T s S hden),
      φ (completionLocNullSeqDualityPairing P T s S hden c u) =
        ∑' n, φ ((c n : UniformSpace.Completion S) * u.1 n) := by
  intro _ _ _ φ hφ c u
  rw [completionLocNullSeqDualityPairing_apply]
  exact completionLoc_map_tsum P T s S hden φ hφ
    (completionLoc_tendsto_ringOfDef_mul_zero P T s S hden c
      (completionLocNullSeqSubgroup_tendsto_zero P T s S hden u))

end NullSeqDuality

section OnePointBridge

/-- Extend a sequence `u : ℕ → G` to `OnePoint ℕ → G` by sending `∞ ↦ 0`. -/
def nullSeqOnePointExt {G : Type*} [Zero G] (u : ℕ → G) (x : OnePoint ℕ) : G :=
  x.elim 0 u

/-- The `OnePoint ℕ` extension evaluates to `0` at `∞`. -/
@[simp]
theorem nullSeqOnePointExt_infty {G : Type*} [Zero G] (u : ℕ → G) :
    nullSeqOnePointExt u OnePoint.infty = 0 := by
  rw [nullSeqOnePointExt]
  rfl

/-- The `OnePoint ℕ` extension agrees with `u` on `ℕ`. -/
@[simp]
theorem nullSeqOnePointExt_coe {G : Type*} [Zero G] (u : ℕ → G) (n : ℕ) :
    nullSeqOnePointExt u (n : OnePoint ℕ) = u n := by
  rw [nullSeqOnePointExt]
  rfl

/-- The `OnePoint ℕ` profinite bridge: a sequence `u : ℕ → G` converges to `0` if and only if
its extension to `OnePoint ℕ` sending `∞ ↦ 0` is continuous. -/
theorem nullSeq_iff_continuous_onePoint {G : Type*} [TopologicalSpace G] [Zero G] (u : ℕ → G) :
    Tendsto u atTop (𝓝 0) ↔ Continuous (nullSeqOnePointExt u) := by
  rw [OnePoint.continuous_iff_from_nat]
  simp only [nullSeqOnePointExt_coe, nullSeqOnePointExt_infty]

/-- The `OnePoint ℕ` extension of a null sequence is continuous. -/
@[fun_prop]
theorem continuous_nullSeqOnePointExt {G : Type*} [TopologicalSpace G] [Zero G] {u : ℕ → G}
    (hu : Tendsto u atTop (𝓝 0)) : Continuous (nullSeqOnePointExt u) :=
  (nullSeq_iff_continuous_onePoint u).mp hu

/-- Specialization of the `OnePoint ℕ` bridge to `UniformSpace.Completion S`: membership in
`completionLocNullSeqSubgroup` is equivalent to continuity of the `OnePoint ℕ` extension. -/
theorem completionLoc_nullSeq_iff_continuous_onePoint {A : Type*} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : P.HasDenominatorPower T s S) :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    ∀ u : ℕ → UniformSpace.Completion S,
      u ∈ completionLocNullSeqSubgroup P T s S hden ↔
        Continuous (nullSeqOnePointExt u) := by
  intro _ _ u
  rw [mem_completionLocNullSeqSubgroup_iff]
  exact nullSeq_iff_continuous_onePoint u

/-- `OnePoint ℕ` is a profinite space (compact, Hausdorff, totally disconnected). -/
@[expose]
def nullSeqOnePointProfinite : Profinite.{0} :=
  Profinite.of (OnePoint ℕ)

end OnePointBridge

/-! ### Section 3: Profinite continuous-map Yoneda sheaf exactness -/

section ProfiniteSheafExactness

section GeneralContinuousAdd

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pullback along the identity continuous map is the identity homomorphism. -/
theorem compAddMonoidHom'_id {G : Type*} [TopologicalSpace G] [AddZeroClass G]
    [ContinuousAdd G] :
    (ContinuousMap.id X).compAddMonoidHom' (γ := G) = AddMonoidHom.id C(X, G) := by
  ext f x
  simp

/-- Pullback is contravariantly functorial in continuous maps. -/
theorem compAddMonoidHom'_comp {G : Type*} [TopologicalSpace G] [AddZeroClass G]
    [ContinuousAdd G] (π₂ : C(Y, Z)) (π₁ : C(X, Y)) :
    (π₁.compAddMonoidHom' (γ := G)).comp (π₂.compAddMonoidHom' (γ := G)) =
      (π₂.comp π₁).compAddMonoidHom' (γ := G) := by
  ext f x
  simp

/-- Finite coproduct / product exactness: `C(X ⊕ Y, G) ≃+ C(X, G) × C(Y, G)`. -/
def profiniteContSumAddEquiv {G : Type*} [TopologicalSpace G] [Add G] [ContinuousAdd G] :
    C(X ⊕ Y, G) ≃+ C(X, G) × C(Y, G) where
  toFun f := (f.comp ⟨Sum.inl, continuous_inl⟩, f.comp ⟨Sum.inr, continuous_inr⟩)
  invFun fg := ⟨Sum.elim fg.1 fg.2, fg.1.continuous.sumElim fg.2.continuous⟩
  left_inv f := by
    ext x
    cases x <;> rfl
  right_inv fg := by
    ext x <;> rfl
  map_add' f g := by
    ext x <;> rfl

/-- Evaluation of `profiniteContSumAddEquiv`. -/
@[simp]
theorem profiniteContSumAddEquiv_apply {G : Type*} [TopologicalSpace G] [Add G] [ContinuousAdd G]
    (f : C(X ⊕ Y, G)) :
    profiniteContSumAddEquiv f =
      (f.comp ⟨Sum.inl, continuous_inl⟩, f.comp ⟨Sum.inr, continuous_inr⟩) := by
  rw [profiniteContSumAddEquiv]
  rfl

/-- Evaluation of the inverse of `profiniteContSumAddEquiv` on `Sum.inl`. -/
@[simp]
theorem profiniteContSumAddEquiv_symm_apply_inl {G : Type*} [TopologicalSpace G] [Add G]
    [ContinuousAdd G] (fg : C(X, G) × C(Y, G)) (x : X) :
    profiniteContSumAddEquiv.symm fg (Sum.inl x) = fg.1 x := by
  rw [profiniteContSumAddEquiv]
  rfl

/-- Evaluation of the inverse of `profiniteContSumAddEquiv` on `Sum.inr`. -/
@[simp]
theorem profiniteContSumAddEquiv_symm_apply_inr {G : Type*} [TopologicalSpace G] [Add G]
    [ContinuousAdd G] (fg : C(X, G) × C(Y, G)) (y : Y) :
    profiniteContSumAddEquiv.symm fg (Sum.inr y) = fg.2 y := by
  rw [profiniteContSumAddEquiv]
  rfl

/-- Pullback along a surjective continuous map is injective. -/
theorem profiniteCont_pullback_injective {G : Type*} [TopologicalSpace G] [AddZeroClass G]
    [ContinuousAdd G] (π : C(X, Y)) (hπ : Function.Surjective π) :
    Function.Injective (π.compAddMonoidHom' (γ := G)) := by
  intro f₁ f₂ h
  ext y
  obtain ⟨x, rfl⟩ := hπ y
  exact DFunLike.congr_fun h x

/-- Surjective compact-Hausdorff / profinite cover equalizer exactness: `f : C(X, G)` descends
along a continuous surjection `π : C(X, Y)` (with `X` compact and `Y` Hausdorff) if and only if
`f` agrees on the fiber product `X ×_Y X`. -/
theorem profiniteCont_equalizer_exact_iff {G : Type*} [TopologicalSpace G] [AddZeroClass G]
    [ContinuousAdd G] [CompactSpace X] [T2Space Y] (π : C(X, Y))
    (hπ : Function.Surjective π) (f : C(X, G)) :
    f ∈ Set.range (π.compAddMonoidHom' (γ := G)) ↔
      ∀ p : {p : X × X // π p.1 = π p.2}, f p.1.1 = f p.1.2 := by
  constructor
  · rintro ⟨g, rfl⟩ p
    simp [p.2]
  · intro hf
    have hq : Topology.IsQuotientMap π :=
      Topology.IsQuotientMap.of_surjective_continuous hπ π.continuous
    have hfac : Function.FactorsThrough f π := fun a b hab ↦ hf ⟨(a, b), hab⟩
    exact ⟨hq.lift f hfac, hq.lift_comp f hfac⟩

end GeneralContinuousAdd

section GeneralTopAddGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- The equalizer difference homomorphism `p₁^* - p₂^* : C(X, G) →+ C(X ×_Y X, G)` attached to a
continuous map `π : C(X, Y)`. -/
def profiniteContDiffHom (π : C(X, Y)) :
    C(X, G) →+ C({p : X × X // π p.1 = π p.2}, G) :=
  (⟨fun p ↦ p.1.1, continuous_fst.comp continuous_subtype_val⟩ :
      C({p : X × X // π p.1 = π p.2}, X)).compAddMonoidHom' -
    (⟨fun p ↦ p.1.2, continuous_snd.comp continuous_subtype_val⟩ :
      C({p : X × X // π p.1 = π p.2}, X)).compAddMonoidHom'

/-- Evaluation of `profiniteContDiffHom`. -/
@[simp]
theorem profiniteContDiffHom_apply (π : C(X, Y)) (f : C(X, G))
    (p : {p : X × X // π p.1 = π p.2}) :
    profiniteContDiffHom π f p = f p.1.1 - f p.1.2 := by
  rw [profiniteContDiffHom]
  rfl

/-- Exactness at `C(X, G)` of `0 → C(Y, G) → C(X, G) → C(X ×_Y X, G)`: the kernel of
`p₁^* - p₂^*` equals the range of `π^*`. -/
theorem profiniteCont_sheaf_exact_sequence [CompactSpace X] [T2Space Y] (π : C(X, Y))
    (hπ : Function.Surjective π) :
    (profiniteContDiffHom (G := G) π).ker = (π.compAddMonoidHom' (γ := G)).range := by
  ext f
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  rw [← Set.mem_range, profiniteCont_equalizer_exact_iff π hπ f]
  constructor
  · intro h p
    exact sub_eq_zero.mp (DFunLike.congr_fun h p)
  · intro h
    ext p
    exact sub_eq_zero.mpr (h p)

end GeneralTopAddGroup

section HuberInstances

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
variable (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*)
variable [CommRing S] [Algebra A S] [IsLocalization.Away s S]
variable (hden : P.HasDenominatorPower T s S)

/-- Sheaf equalizer exactness for `S` equipped with `locUniformSpace`. -/
theorem profiniteCont_locUniformSpace_sheaf_exact {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] (π : C(X, Y))
    (hπ : Function.Surjective π) :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    (profiniteContDiffHom (G := S) π).ker = (π.compAddMonoidHom' (γ := S)).range := by
  intro _ _
  exact profiniteCont_sheaf_exact_sequence (G := S) π hπ

/-- Sheaf equalizer exactness for `UniformSpace.Completion S`. -/
theorem profiniteCont_completionLoc_sheaf_exact {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] (π : C(X, Y))
    (hπ : Function.Surjective π) :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    (profiniteContDiffHom (G := UniformSpace.Completion S) π).ker =
      (π.compAddMonoidHom' (γ := UniformSpace.Completion S)).range := by
  intro _ _ _
  exact profiniteCont_sheaf_exact_sequence (G := UniformSpace.Completion S) π hπ

/-- Sheaf equalizer exactness for `p.completionLocObj`. -/
theorem profiniteCont_completionLocObj_sheaf_exact {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] (p : P.Presentation) (π : C(X, Y))
    (hπ : Function.Surjective π) :
    (profiniteContDiffHom (G := p.completionLocObj.obj) π).ker =
      (π.compAddMonoidHom' (γ := p.completionLocObj.obj)).range :=
  profiniteCont_sheaf_exact_sequence (G := p.completionLocObj.obj) π hπ

/-- Every continuous map `f : C(X, A⟨T/s⟩)` is locally constant modulo every basic open subgroup
`completionIdealImage n`. -/
theorem profiniteCont_isLocallyConstant_mod_idealImage {X : Type*} [TopologicalSpace X] (n : ℕ) :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ f : C(X, UniformSpace.Completion S),
      IsLocallyConstant (fun x ↦ (QuotientAddGroup.mk (f x) :
        UniformSpace.Completion S ⧸
          (P.localizationUniform T s S hden).completionIdealImage n)) := by
  intro _ _ _ f
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  let H := (P.localizationUniform T s S hden).completionIdealImage n
  have hHopen : IsOpen (H : Set (UniformSpace.Completion S)) :=
    (P.localizationUniform T s S hden).isOpen_completionIdealImage n
  let U : Set X := {x' | f x' - f x ∈ H}
  have hUopen : IsOpen U := hHopen.preimage (f.continuous.sub continuous_const)
  refine ⟨U, hUopen, ?_, fun x' hx' ↦ ?_⟩
  · change f x - f x ∈ H
    rw [sub_self]
    exact H.zero_mem
  · exact (QuotientAddGroup.eq).mpr
      (by simpa only [neg_add_eq_sub, neg_sub] using H.neg_mem hx')

/-- For a compact space `X`, every continuous map `f : C(X, A⟨T/s⟩)` takes finitely many values
modulo every basic open subgroup `completionIdealImage n`. -/
theorem profiniteCont_finite_range_mod_idealImage {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (n : ℕ) :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ f : C(X, UniformSpace.Completion S),
      (Set.range (fun x ↦ (QuotientAddGroup.mk (f x) :
        UniformSpace.Completion S ⧸
          (P.localizationUniform T s S hden).completionIdealImage n))).Finite := by
  intro _ _ _ f
  exact (profiniteCont_isLocallyConstant_mod_idealImage P T s S hden n f).range_finite

/-- Pushforward of continuous maps `C(X, p.completionLocObj) →+ C(X, q.completionLocObj)` along
`Presentation.restrictionHom h` for a refinement `h : p ≤ q`. -/
noncomputable def profiniteContRestrictionHomMap (X : Type*) [TopologicalSpace X]
    {p q : P.Presentation} (h : p ≤ q) :
    C(X, p.completionLocObj.obj) →+ C(X, q.completionLocObj.obj) :=
  (Presentation.restrictionHom h).hom.val.toAddMonoidHom.compLeftContinuous X
    (Presentation.restrictionHom h).hom.property

/-- Pointwise evaluation of `profiniteContRestrictionHomMap`. -/
@[simp]
theorem profiniteContRestrictionHomMap_apply (X : Type*) [TopologicalSpace X]
    {p q : P.Presentation} (h : p ≤ q) (f : C(X, p.completionLocObj.obj)) (x : X) :
    profiniteContRestrictionHomMap P X h f x = (Presentation.restrictionHom h).hom.val (f x) := by
  rw [profiniteContRestrictionHomMap]
  rfl

/-- Pushforward along the trivial refinement `p ≤ p` is the identity homomorphism. -/
@[simp]
theorem profiniteContRestrictionHomMap_id (X : Type*) [TopologicalSpace X] (p : P.Presentation) :
    profiniteContRestrictionHomMap P X (le_refl p) =
      AddMonoidHom.id C(X, p.completionLocObj.obj) := by
  ext f x
  rw [profiniteContRestrictionHomMap_apply, Presentation.restrictionHom_refl]
  rfl

/-- Pushforward along restriction morphisms is covariantly functorial in refinements. -/
@[simp]
theorem profiniteContRestrictionHomMap_comp (X : Type*) [TopologicalSpace X]
    {p q w : P.Presentation} (h₁ : p ≤ q) (h₂ : q ≤ w) :
    (profiniteContRestrictionHomMap P X h₂).comp (profiniteContRestrictionHomMap P X h₁) =
      profiniteContRestrictionHomMap P X (h₁.trans h₂) := by
  ext f x
  simp only [AddMonoidHom.comp_apply, profiniteContRestrictionHomMap_apply]
  rw [← Presentation.restrictionHom_comp h₁ h₂]
  rfl

/-- Naturality of `profiniteContRestrictionHomMap` with respect to continuous pullbacks
`ContinuousMap.compAddMonoidHom'`. -/
theorem profiniteContRestrictionHomMap_naturality {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (π : C(X, Y)) {p q : P.Presentation} (h : p ≤ q) :
    (profiniteContRestrictionHomMap P X h).comp
        (π.compAddMonoidHom' (γ := p.completionLocObj.obj)) =
      (π.compAddMonoidHom' (γ := q.completionLocObj.obj)).comp
        (profiniteContRestrictionHomMap P Y h) := by
  ext f x
  simp

end HuberInstances

section CondensedYonedaBridge

universe u

variable {A : Type (u + 1)} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
variable (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type (u + 1))
variable [CommRing S] [Algebra A S] [IsLocalization.Away s S]
variable (hden : P.HasDenominatorPower T s S)

/-- `TopCat.toCondensedSet` applied to `UniformSpace.Completion S` satisfies the condensed sheaf
`EqualizerCondition`. -/
theorem condensedLoc_equalizerCondition :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    CategoryTheory.regularTopology.EqualizerCondition
      (TopCat.toCondensedSet (TopCat.of (UniformSpace.Completion S))).obj := by
  intro _ _ _
  exact Condensed.equalizerCondition
    (TopCat.toCondensedSet (TopCat.of (UniformSpace.Completion S)))

/-- `TopCat.toCondensedSet` applied to `p.completionLocObj` satisfies the condensed sheaf
`EqualizerCondition`. -/
theorem condensedLoc_completionLocObj_equalizerCondition (p : P.Presentation) :
    CategoryTheory.regularTopology.EqualizerCondition
      (TopCat.toCondensedSet (TopCat.of p.completionLocObj.obj)).obj :=
  Condensed.equalizerCondition (TopCat.toCondensedSet (TopCat.of p.completionLocObj.obj))

end CondensedYonedaBridge

end ProfiniteSheafExactness

/-! ### Section 4: Discrete integer specialization and non-vacuity witnesses -/

section ConcreteWitnesses

/-- The localization uniformity on discrete `ℤ` with `PairOfDefinition.discrete ℤ`, numerator set
`{1}`, and denominator `1` equips `ℤ` with a nonarchimedean additive group topology. -/
theorem locUniformSpace_discreteInt_nonarchimedeanAddGroup :
    let _ : TopologicalSpace ℤ := ⊥
    have _ : DiscreteTopology ℤ := ⟨rfl⟩
    let P := PairOfDefinition.discrete ℤ
    let T : Set ℤ := (({1} : Finset ℤ) : Set ℤ)
    let hden : P.HasDenominatorPower T 1 ℤ :=
      hasDenominatorPower_denom_one P ({1} : Finset ℤ) ℤ
    @NonarchimedeanAddGroup ℤ _ (P.locUniformSpace T 1 ℤ hden).toTopologicalSpace := by
  intro _ _ P T hden
  exact locUniformSpace_nonarchimedeanAddGroup P T 1 ℤ hden

-- Non-vacuity witness on discrete `ℤ`: exhibits a constant sequence `c : ℕ → D̂` and a null
-- sequence `u` with continuous `OnePoint ℕ` extension whose duality pairing equals `7`.
example :
    let _ : TopologicalSpace ℤ := ⊥
    have _ : DiscreteTopology ℤ := ⟨rfl⟩
    let P := PairOfDefinition.discrete ℤ
    let T : Set ℤ := (({1} : Finset ℤ) : Set ℤ)
    let hden : P.HasDenominatorPower T 1 ℤ :=
      hasDenominatorPower_denom_one P ({1} : Finset ℤ) ℤ
    let _ := P.locUniformSpace T 1 ℤ hden
    let _ := P.isUniformAddGroup_locUniformSpace T 1 ℤ hden
    let _ := P.isTopologicalRing_locUniformSpace T 1 ℤ hden
    ∃ (c : ℕ → (P.localizationUniform T 1 ℤ hden).completionRingOfDefinition)
      (u : completionLocNullSeqSubgroup P T 1 ℤ hden),
      Continuous (nullSeqOnePointExt u.1) ∧
      completionLocNullSeqDualityPairing P T 1 ℤ hden c u = (7 : ℤ) := by
  intro _ _ P T hden _ _ _
  let c : ℕ → (P.localizationUniform T 1 ℤ hden).completionRingOfDefinition := fun _ ↦ 1
  let u := nullSeqDelta P T 1 ℤ hden 0 (7 : ℤ)
  refine ⟨c, u, (nullSeq_iff_continuous_onePoint u.1).mp
    (completionLocNullSeqSubgroup_tendsto_zero P T 1 ℤ hden u), ?_⟩
  rw [completionLocNullSeqDualityPairing_delta]
  simp [c]

-- Non-vacuity witness on the 2-point profinite cover `Bool → Unit` with discrete `ℤ`: verifies
-- pullback injectivity, kernel-range equalizer exactness, and a non-constant indicator outside
-- the pullback range.
example :
    let _ : TopologicalSpace ℤ := ⊥
    have _ : DiscreteTopology ℤ := ⟨rfl⟩
    let π : C(Bool, Unit) := ⟨fun _ ↦ (), continuous_const⟩
    Function.Injective (π.compAddMonoidHom' (γ := ℤ)) ∧
      (profiniteContDiffHom (G := ℤ) π).ker =
        (π.compAddMonoidHom' (γ := ℤ)).range ∧
      ∃ f : C(Bool, ℤ), f ∉ (π.compAddMonoidHom' (γ := ℤ)).range := by
  intro _ _ π
  have hsurj : Function.Surjective π := fun u ↦ ⟨true, Subsingleton.elim _ u⟩
  refine ⟨profiniteCont_pullback_injective (G := ℤ) π hsurj,
    profiniteCont_sheaf_exact_sequence (G := ℤ) π hsurj, ?_⟩
  refine ⟨⟨fun b ↦ if b then 1 else 0, continuous_of_discreteTopology⟩, ?_⟩
  rintro ⟨g, hg⟩
  have h1 := DFunLike.congr_fun hg true
  have h2 := DFunLike.congr_fun hg false
  change g () = 1 at h1
  change g () = 0 at h2
  exact one_ne_zero (h1.symm.trans h2)

end ConcreteWitnesses

end PaperLib.Condensed.CondensedAb
