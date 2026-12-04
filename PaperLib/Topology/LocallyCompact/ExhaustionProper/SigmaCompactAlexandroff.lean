/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization

import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Topology.Compactification.OnePoint.Map
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.OnePoint
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Locally Compact Exhaustions, Proper Maps, and Alexandroff Extensions

This module develops the structural theory connecting nested compact exhaustions of σ-compact
weakly locally compact spaces, proper continuous maps, pointed continuous extensions to Alexandroff
one-point compactifications, and the vanishing-at-infinity algebra $C_0(X, \mathbb{R})$, reusing
upstream `CompactExhaustion`, `OnePoint`, `IsProperMap`, and `ZeroAtInftyContinuousMap` APIs from
Mathlib and TauCeti.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Topology.LocallyCompact.compactExhaustionProd`: coordinatewise product of compact
  exhaustions on `X × Y`.
* `PaperLib.Topology.LocallyCompact.compactExhaustionPreimage`: pullback of a compact exhaustion
  along a proper map.
* `PaperLib.Topology.LocallyCompact.properToOnePointContinuousMap`: pointed continuous extension
  `C(OnePoint X, OnePoint Y)` associated to a proper map.
* `PaperLib.Topology.LocallyCompact.vanishingAtInftySubalgebra`: the closed non-unital
  `ℝ`-subalgebra of `C(OnePoint X, ℝ)` consisting of functions vanishing at `OnePoint.infty`.
* `PaperLib.Topology.LocallyCompact.zeroAtInftyEquivVanishingAtInfty`: isometric non-unital
  `ℝ`-algebra isomorphism `ZeroAtInftyContinuousMap X ℝ ≃ₙₐ[ℝ] vanishingAtInftySubalgebra X` for
  Hausdorff `X`.
* `PaperLib.Topology.LocallyCompact.pullbackZeroAtInfty`,
  `PaperLib.Topology.LocallyCompact.pullbackVanishingAtInfty`: contravariant pullbacks along
  proper maps on `C₀(-, ℝ)` and `vanishingAtInftySubalgebra`.
* `PaperLib.Topology.LocallyCompact.realCompactExhaustion`: explicit compact exhaustion
  `n ↦ Set.Icc (-(n : ℝ)) (n : ℝ)` of `ℝ`.

## Main results

* `PaperLib.Topology.LocallyCompact.exists_compactExhaustion_of_locallyCompact_sigmaCompact`,
  `PaperLib.Topology.LocallyCompact.exists_compactExhaustion_struct`,
  `PaperLib.Topology.LocallyCompact.exists_precompactOpenExhaustion_of_locallyCompact_sigmaCompact`:
  existence of compact exhaustions and precompact open exhaustions.
* `PaperLib.Topology.LocallyCompact.exists_subset_interior_of_isCompact`,
  `PaperLib.Topology.LocallyCompact.exists_subset_interior_of_isCompact_seq`,
  `PaperLib.Topology.LocallyCompact.hasBasis_cocompact_of_exhaustion`,
  `PaperLib.Topology.LocallyCompact.isCountablyGenerated_cocompact_of_exhaustion`,
  `PaperLib.Topology.LocallyCompact.tendsto_cocompact_iff_of_exhaustion`,
  `PaperLib.Topology.LocallyCompact.exists_countable_subcover_of_exhaustion`: compact absorption,
  countable filter basis for `Filter.cocompact X`, and countable open subcovers.
* `PaperLib.Topology.LocallyCompact.exists_compactExhaustion_iff`,
  `PaperLib.Topology.LocallyCompact.exists_compactExhaustion_iff_locallyCompact_of_t2`,
  `PaperLib.Topology.LocallyCompact.exists_compactExhaustion_of_locallyCompact_secondCountable`,
  `PaperLib.Topology.LocallyCompact.exists_compactExhaustion_of_isProperMap`,
  `PaperLib.Topology.LocallyCompact.weaklyLocallyCompact_and_sigmaCompact_of_isProperMap`:
  characterizations of spaces admitting compact exhaustions and pullback along proper maps.
* `PaperLib.Topology.LocallyCompact.eq_onePointMap_of_pointed_eq`,
  `PaperLib.Topology.LocallyCompact.onePointMap_surjective_iff`,
  `PaperLib.Topology.LocallyCompact.tendsto_cocompact_of_isProperMap`,
  `PaperLib.Topology.LocallyCompact.isProperMap_iff_continuous_onePointMap`,
  `PaperLib.Topology.LocallyCompact.isProperMap_iff_extendsToOnePoint`,
  `PaperLib.Topology.LocallyCompact.isProperMap_tfae_of_locallyCompact_t2`: six-way
  characterization of proper maps into weakly locally compact Hausdorff spaces and functoriality
  of `properToOnePointContinuousMap`.
* `PaperLib.Topology.LocallyCompact.isClosed_vanishingAtInftySubalgebra`,
  `PaperLib.Topology.LocallyCompact.norm_zeroAtInftyEquivVanishingAtInfty`,
  `PaperLib.Topology.LocallyCompact.norm_pullbackZeroAtInfty_le`,
  `PaperLib.Topology.LocallyCompact.norm_pullbackZeroAtInfty_eq_of_surjective`,
  `PaperLib.Topology.LocallyCompact.toOnePoint_pullbackZeroAtInfty`,
  `PaperLib.Topology.LocallyCompact.zeroAtInftyEquivVanishingAtInfty_naturality`,
  `PaperLib.Topology.LocallyCompact.zeroAtInftyEquivVanishingAtInfty_naturality_hom`:
  closedness, norm preservation, and naturality of the isomorphism between `C₀(X, ℝ)` and
  `vanishingAtInftySubalgebra X`.

## References

* N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann / Addison-Wesley,
  1966, Ch. I, §§9–10, MR205210.
* R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics 6, Heldermann
  Verlag, Berlin, 1989, §§3.3, 3.5, 3.7, 3.8, ISBN 3-88538-006-4, MR1039321.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, New York, 1987, Ch. 3,
  ISBN 0-07-100276-6.

## Tags

compact exhaustion, proper map, Alexandroff compactification, vanishing at infinity, locally compact
-/

public section

open Filter Set Topology
open scoped OnePoint ZeroAtInfty

namespace PaperLib.Topology.LocallyCompact

universe u v w

/-! ### Section 1: Nested Compact and Precompact Open Exhaustions -/

section Exhaustion

variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Every weakly locally compact σ-compact topological space admits a nested sequence of compact
sets `K n` with `K n ⊆ interior (K (n + 1))` and `⋃ n, K n = Set.univ`. -/
theorem exists_compactExhaustion_of_locallyCompact_sigmaCompact
    [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧
      (∀ n, K n ⊆ interior (K (n + 1))) ∧ (⋃ n, K n = Set.univ) := by
  let K := CompactExhaustion.choice X
  exact ⟨K, K.isCompact, K.subset_interior_succ, K.iUnion_eq⟩

/-- Every weakly locally compact σ-compact space admits a `CompactExhaustion`. -/
theorem exists_compactExhaustion_struct
    [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] :
    Nonempty (CompactExhaustion X) :=
  ⟨CompactExhaustion.choice X⟩

/-- Every locally compact σ-compact Hausdorff space admits an increasing exhaustion by precompact
open sets `U n` satisfying `closure (U n) ⊆ U (n + 1)`. -/
theorem exists_precompactOpenExhaustion_of_locallyCompact_sigmaCompact
    [LocallyCompactSpace X] [SigmaCompactSpace X] [T2Space X] :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (∀ n, IsCompact (closure (U n))) ∧
      (∀ n, closure (U n) ⊆ U (n + 1)) ∧ (⋃ n, U n = Set.univ) := by
  let K := CompactExhaustion.choice X
  have hcl (n : ℕ) : closure (interior (K (n + 1))) ⊆ K (n + 1) :=
    closure_minimal interior_subset (K.isCompact (n + 1)).isClosed
  refine ⟨fun n ↦ interior (K (n + 1)), fun _ ↦ isOpen_interior, ?_, ?_, ?_⟩
  · intro n
    exact (K.isCompact (n + 1)).of_isClosed_subset isClosed_closure (hcl n)
  · intro n
    exact (hcl n).trans (K.subset_interior_succ (n + 1))
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨n, hn⟩ := K.exists_mem x
    exact Set.mem_iUnion.mpr ⟨n, K.subset_interior_succ n hn⟩

/-- Every compact subset of a space with a compact exhaustion is contained in the interior of
some stage `K n`. -/
theorem exists_subset_interior_of_isCompact (K : CompactExhaustion X)
    {s : Set X} (hs : IsCompact s) :
    ∃ n, s ⊆ interior (K n) := by
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hs
  exact ⟨n + 1, hn.trans (K.subset_interior_succ n)⟩

/-- Direct sequence-form absorption: if `K : ℕ → Set X` satisfies `K n ⊆ interior (K (n + 1))`
and `⋃ n, K n = Set.univ`, then every compact subset is contained in `interior (K n)` for some
`n`. -/
theorem exists_subset_interior_of_isCompact_seq {K : ℕ → Set X}
    (hstep : ∀ n, K n ⊆ interior (K (n + 1))) (hcov : ⋃ n, K n = Set.univ)
    {s : Set X} (hs : IsCompact s) :
    ∃ n, s ⊆ interior (K n) := by
  have hmono : Monotone fun n ↦ interior (K n) :=
    monotone_nat_of_le_succ fun n ↦ interior_subset.trans (hstep n)
  have hs_cov : s ⊆ ⋃ n, interior (K (n + 1)) := by
    intro x _
    have hx : x ∈ ⋃ n, K n := by
      rw [hcov]
      trivial
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hstep n hn⟩
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover (fun n ↦ interior (K (n + 1)))
    (fun _ ↦ isOpen_interior) hs_cov
  refine ⟨t.sup id + 1, fun x hx ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (ht hx) with ⟨m, hm, hxm⟩
  have hle : m + 1 ≤ t.sup id + 1 := Nat.add_le_add_right (Finset.le_sup (f := id) hm) 1
  exact hmono hle hxm

/-- Given a compact exhaustion `K`, the complements `(K n)ᶜ` form a countable filter basis for
the cocompact filter `Filter.cocompact X`. -/
theorem hasBasis_cocompact_of_exhaustion (K : CompactExhaustion X) :
    (Filter.cocompact X).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ (K n)ᶜ) := by
  refine Filter.hasBasis_iff.mpr fun t ↦ ?_
  rw [Filter.mem_cocompact]
  constructor
  · rintro ⟨s, hs, hst⟩
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hs
    exact ⟨n, trivial, (Set.compl_subset_compl.mpr hn).trans hst⟩
  · rintro ⟨n, -, hnt⟩
    exact ⟨K n, K.isCompact n, hnt⟩

/-- A space carrying a compact exhaustion has a countably generated cocompact filter. -/
theorem isCountablyGenerated_cocompact_of_exhaustion (K : CompactExhaustion X) :
    (Filter.cocompact X).IsCountablyGenerated :=
  (hasBasis_cocompact_of_exhaustion K).isCountablyGenerated

/-- Convergence to `Filter.cocompact X` along a filter `l` is equivalent to eventually leaving
every stage `K n` of a compact exhaustion. -/
theorem tendsto_cocompact_iff_of_exhaustion {α : Type*} {l : Filter α} {f : α → X}
    (K : CompactExhaustion X) :
    Tendsto f l (Filter.cocompact X) ↔ ∀ n, ∀ᶠ a in l, f a ∉ K n := by
  rw [(hasBasis_cocompact_of_exhaustion K).tendsto_right_iff]
  simp only [Set.mem_compl_iff, true_implies]

/-- Every open cover of a space admitting a compact exhaustion has a countable subcover. -/
theorem exists_countable_subcover_of_exhaustion {ι : Type*} (K : CompactExhaustion X)
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) :
    ∃ s : Set ι, s.Countable ∧ ⋃ i ∈ s, U i = Set.univ := by
  have hfin : ∀ n : ℕ, ∃ t : Finset ι, K n ⊆ ⋃ i ∈ t, U i := fun n ↦
    (K.isCompact n).elim_finite_subcover U hU (by rw [hcov]; exact Set.subset_univ _)
  choose t ht using hfin
  refine ⟨⋃ n : ℕ, (t n : Set ι), Set.countable_iUnion fun n ↦ (t n).countable_toSet, ?_⟩
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  obtain ⟨n, hxn⟩ := K.exists_mem x
  rcases Set.mem_iUnion₂.mp (ht n hxn) with ⟨i, hi, hxi⟩
  exact Set.mem_iUnion₂.mpr ⟨i, Set.mem_iUnion.mpr ⟨n, hi⟩, hxi⟩

/-- A topological space admits a `CompactExhaustion` if and only if it is weakly locally compact
and σ-compact. -/
theorem exists_compactExhaustion_iff :
    Nonempty (CompactExhaustion X) ↔ WeaklyLocallyCompactSpace X ∧ SigmaCompactSpace X := by
  constructor
  · rintro ⟨K⟩
    refine ⟨?_, ?_⟩
    · refine ⟨fun x ↦ ?_⟩
      obtain ⟨n, hn⟩ := K.exists_mem_nhds x
      exact ⟨K n, K.isCompact n, hn⟩
    · exact SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨K, K.isCompact, K.iUnion_eq⟩
  · rintro ⟨hW, hS⟩
    exact ⟨CompactExhaustion.choice X⟩

/-- A Hausdorff topological space admits a `CompactExhaustion` if and only if it is locally compact
and σ-compact. -/
theorem exists_compactExhaustion_iff_locallyCompact_of_t2 [T2Space X] :
    Nonempty (CompactExhaustion X) ↔ LocallyCompactSpace X ∧ SigmaCompactSpace X := by
  rw [exists_compactExhaustion_iff]
  exact ⟨fun ⟨_, hS⟩ ↦ ⟨WeaklyLocallyCompactSpace.locallyCompactSpace, hS⟩,
    fun ⟨_, hS⟩ ↦ ⟨inferInstance, hS⟩⟩

/-- Every locally compact second-countable space admits a `CompactExhaustion`. -/
theorem exists_compactExhaustion_of_locallyCompact_secondCountable
    [LocallyCompactSpace X] [SecondCountableTopology X] :
    Nonempty (CompactExhaustion X) :=
  exists_compactExhaustion_struct

/-- The coordinatewise product of compact exhaustions of `X` and `Y` is a compact exhaustion
of `X × Y`. -/
def compactExhaustionProd (K : CompactExhaustion X) (L : CompactExhaustion Y) :
    CompactExhaustion (X × Y) where
  toFun n := K n ×ˢ L n
  isCompact' n := (K.isCompact n).prod (L.isCompact n)
  subset_interior_succ' n := by
    rw [interior_prod_eq]
    exact Set.prod_mono (K.subset_interior_succ n) (L.subset_interior_succ n)
  iUnion_eq' := by
    refine Set.eq_univ_iff_forall.mpr fun p ↦ ?_
    obtain ⟨m, hm⟩ := K.exists_mem p.1
    obtain ⟨n, hn⟩ := L.exists_mem p.2
    exact Set.mem_iUnion.mpr
      ⟨max m n, K.subset (le_max_left m n) hm, L.subset (le_max_right m n) hn⟩

/-- Evaluation of `compactExhaustionProd` at stage `n`. -/
@[simp]
theorem compactExhaustionProd_apply (K : CompactExhaustion X) (L : CompactExhaustion Y) (n : ℕ) :
    compactExhaustionProd K L n = K n ×ˢ L n := by
  rfl

/-- Pulling back a compact exhaustion along a proper continuous map yields a compact exhaustion
of the domain. -/
def compactExhaustionPreimage {f : X → Y} (hf : IsProperMap f) (K : CompactExhaustion Y) :
    CompactExhaustion X where
  toFun n := f ⁻¹' K n
  isCompact' n := hf.isCompact_preimage (K.isCompact n)
  subset_interior_succ' n := by
    have h1 : f ⁻¹' K n ⊆ f ⁻¹' interior (K (n + 1)) :=
      Set.preimage_mono (K.subset_interior_succ n)
    have h2 : f ⁻¹' interior (K (n + 1)) ⊆ interior (f ⁻¹' K (n + 1)) :=
      interior_maximal (Set.preimage_mono interior_subset)
        (isOpen_interior.preimage hf.continuous)
    exact h1.trans h2
  iUnion_eq' := by
    rw [← Set.preimage_iUnion, K.iUnion_eq, Set.preimage_univ]

/-- Evaluation of the pulled-back compact exhaustion at stage `n`. -/
@[simp]
theorem compactExhaustionPreimage_apply {f : X → Y} (hf : IsProperMap f)
    (K : CompactExhaustion Y) (n : ℕ) :
    compactExhaustionPreimage hf K n = f ⁻¹' K n := by
  rfl

/-- If the codomain of a proper map admits a compact exhaustion, then so does the domain. -/
theorem exists_compactExhaustion_of_isProperMap {f : X → Y} (hf : IsProperMap f)
    (hY : Nonempty (CompactExhaustion Y)) :
    Nonempty (CompactExhaustion X) :=
  hY.map (compactExhaustionPreimage hf)

/-- The domain of a proper map into a weakly locally compact σ-compact space is again weakly
locally compact and σ-compact. -/
theorem weaklyLocallyCompact_and_sigmaCompact_of_isProperMap {f : X → Y} (hf : IsProperMap f)
    [WeaklyLocallyCompactSpace Y] [SigmaCompactSpace Y] :
    WeaklyLocallyCompactSpace X ∧ SigmaCompactSpace X :=
  ⟨(exists_compactExhaustion_iff.mp
    (exists_compactExhaustion_of_isProperMap hf ⟨CompactExhaustion.choice Y⟩)).1,
    hf.sigmaCompactSpace⟩

end Exhaustion

/-! ### Section 2: Proper Maps and Alexandroff One-Point Compactifications -/

section OnePointMapAPI

variable {X : Type u} {Y : Type v}

/-- A pointed map `OnePoint X → OnePoint Y` extending `f` on `X` is uniquely determined and
equals `OnePoint.map f`. -/
theorem eq_onePointMap_of_pointed_eq {f : X → Y} {g : OnePoint X → OnePoint Y}
    (hinfty : g (∞ : OnePoint X) = (∞ : OnePoint Y))
    (hcoe : ∀ x : X, g (x : OnePoint X) = (f x : OnePoint Y)) :
    g = OnePoint.map f := by
  funext p
  cases p with
  | infty => exact hinfty
  | coe x => exact hcoe x

/-- `OnePoint.map f` is surjective if and only if `f` is surjective. -/
theorem onePointMap_surjective_iff {f : X → Y} :
    Function.Surjective (OnePoint.map f) ↔ Function.Surjective f := by
  constructor
  · intro hsurj y
    rcases hsurj (y : OnePoint Y) with ⟨p, hp⟩
    cases p with
    | infty => exact absurd hp (OnePoint.infty_ne_coe y)
    | coe x => exact ⟨x, OnePoint.coe_eq_coe.mp hp⟩
  · intro hsurj q
    cases q with
    | infty => exact ⟨∞, rfl⟩
    | coe y =>
      rcases hsurj y with ⟨x, rfl⟩
      exact ⟨x, rfl⟩

end OnePointMapAPI

section ProperAlexandroff

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Every proper map tends to `Filter.cocompact Y` along `Filter.cocompact X`. -/
theorem tendsto_cocompact_of_isProperMap {f : X → Y} (hf : IsProperMap f) :
    Tendsto f (Filter.cocompact X) (Filter.cocompact Y) :=
  CocompactMap.tendsto_of_forall_preimage fun _ hK ↦ hf.isCompact_preimage hK

private lemma isCompact_preimage_of_tendsto_coclosedCompact [T2Space Y] {f : X → Y}
    (hf : Continuous f) (ht : Tendsto f (Filter.coclosedCompact X) (Filter.coclosedCompact Y))
    {K : Set Y} (hK : IsCompact K) :
    IsCompact (f ⁻¹' K) := by
  have hKc : Kᶜ ∈ Filter.coclosedCompact Y := by
    rw [Filter.compl_mem_coclosedCompact, hK.isClosed.closure_eq]
    exact hK
  have hpre : (f ⁻¹' K)ᶜ ∈ Filter.coclosedCompact X := ht hKc
  rw [Filter.hasBasis_coclosedCompact.mem_iff] at hpre
  rcases hpre with ⟨C, ⟨_, hC_cp⟩, hC_sub⟩
  have hsub : f ⁻¹' K ⊆ C := Set.compl_subset_compl.mp hC_sub
  exact hC_cp.of_isClosed_subset (hK.isClosed.preimage hf) hsub

private lemma isCompact_preimage_of_tendsto_cocompact [T2Space Y] {f : X → Y}
    (hf : Continuous f) (ht : Tendsto f (Filter.cocompact X) (Filter.cocompact Y))
    {K : Set Y} (hK : IsCompact K) :
    IsCompact (f ⁻¹' K) := by
  have hKc : Kᶜ ∈ Filter.cocompact Y := Filter.mem_cocompact.mpr ⟨K, hK, Set.Subset.rfl⟩
  have hpre : (f ⁻¹' K)ᶜ ∈ Filter.cocompact X := ht hKc
  rw [Filter.mem_cocompact] at hpre
  rcases hpre with ⟨C, hC_cp, hC_sub⟩
  have hsub : f ⁻¹' K ⊆ C := Set.compl_subset_compl.mp hC_sub
  exact hC_cp.of_isClosed_subset (hK.isClosed.preimage hf) hsub

/-- For a map into a weakly locally compact Hausdorff space, properness is equivalent to
continuity of `OnePoint.map f`. -/
theorem isProperMap_iff_continuous_onePointMap [WeaklyLocallyCompactSpace Y] [T2Space Y]
    {f : X → Y} :
    IsProperMap f ↔ Continuous (OnePoint.map f) := by
  constructor
  · exact TauCeti.continuous_onePointMap_of_isProperMap
  · intro hcont
    rw [OnePoint.continuous_map_iff] at hcont
    rw [isProperMap_iff_isCompact_preimage]
    exact ⟨hcont.1, fun _ hK ↦ isCompact_preimage_of_tendsto_coclosedCompact hcont.1 hcont.2 hK⟩

/-- For a map into a weakly locally compact Hausdorff space, properness is equivalent to the
existence of a pointed continuous extension `C(OnePoint X, OnePoint Y)`. -/
theorem isProperMap_iff_extendsToOnePoint [WeaklyLocallyCompactSpace Y] [T2Space Y]
    {f : X → Y} :
    IsProperMap f ↔
      ∃ g : C(OnePoint X, OnePoint Y),
        g (∞ : OnePoint X) = (∞ : OnePoint Y) ∧
          ∀ x : X, g (x : OnePoint X) = (f x : OnePoint Y) := by
  rw [isProperMap_iff_continuous_onePointMap]
  constructor
  · intro hcont
    exact ⟨⟨OnePoint.map f, hcont⟩, rfl, fun _ ↦ rfl⟩
  · rintro ⟨g, hinfty, hcoe⟩
    have hEq : (g : OnePoint X → OnePoint Y) = OnePoint.map f :=
      eq_onePointMap_of_pointed_eq hinfty hcoe
    rw [← hEq]
    exact g.continuous

/-- Six-way characterization of proper maps into a weakly locally compact Hausdorff space. -/
theorem isProperMap_tfae_of_locallyCompact_t2 [WeaklyLocallyCompactSpace Y] [T2Space Y]
    (f : X → Y) :
    List.TFAE
      [ IsProperMap f,
        Continuous f ∧ ∀ K : Set Y, IsCompact K → IsCompact (f ⁻¹' K),
        Continuous f ∧ IsClosedMap f ∧ ∀ y : Y, IsCompact (f ⁻¹' {y}),
        Continuous (OnePoint.map f),
        ∃ g : C(OnePoint X, OnePoint Y),
          g (∞ : OnePoint X) = (∞ : OnePoint Y) ∧
            ∀ x : X, g (x : OnePoint X) = (f x : OnePoint Y),
        Continuous f ∧ Filter.Tendsto f (Filter.cocompact X) (Filter.cocompact Y) ] := by
  tfae_have 1 ↔ 2 := by
    simp only [isProperMap_iff_isCompact_preimage]
  tfae_have 1 ↔ 3 := isProperMap_iff_isClosedMap_and_compact_fibers
  tfae_have 1 ↔ 4 := isProperMap_iff_continuous_onePointMap
  tfae_have 1 ↔ 5 := isProperMap_iff_extendsToOnePoint
  tfae_have 1 ↔ 6 := by
    constructor
    · intro hf
      exact ⟨hf.continuous, tendsto_cocompact_of_isProperMap hf⟩
    · rintro ⟨hcont, ht⟩
      rw [isProperMap_iff_isCompact_preimage]
      exact ⟨hcont, fun _ hK ↦ isCompact_preimage_of_tendsto_cocompact hcont ht hK⟩
  tfae_finish

/-- The pointed continuous extension `C(OnePoint X, OnePoint Y)` associated to a proper map
`f : X → Y`. -/
def properToOnePointContinuousMap {f : X → Y} (hf : IsProperMap f) :
    C(OnePoint X, OnePoint Y) :=
  ⟨OnePoint.map f, TauCeti.continuous_onePointMap_of_isProperMap hf⟩

/-- Evaluation of `properToOnePointContinuousMap` agrees with `OnePoint.map f`. -/
@[simp]
theorem properToOnePointContinuousMap_apply {f : X → Y} (hf : IsProperMap f) (p : OnePoint X) :
    properToOnePointContinuousMap hf p = OnePoint.map f p := by
  rfl

/-- `properToOnePointContinuousMap` fixes the point at infinity. -/
theorem properToOnePointContinuousMap_infty {f : X → Y} (hf : IsProperMap f) :
    properToOnePointContinuousMap hf (∞ : OnePoint X) = (∞ : OnePoint Y) := by
  rfl

/-- `properToOnePointContinuousMap` restricts to `f` on finite points. -/
theorem properToOnePointContinuousMap_coe {f : X → Y} (hf : IsProperMap f) (x : X) :
    properToOnePointContinuousMap hf (x : OnePoint X) = (f x : OnePoint Y) := by
  rfl

/-- The pointed extension of the identity map is the identity continuous map on `OnePoint X`. -/
@[simp]
theorem properToOnePointContinuousMap_id :
    properToOnePointContinuousMap (isProperMap_id (X := X)) = ContinuousMap.id (OnePoint X) := by
  ext p
  cases p <;> rfl

/-- The pointed extension functor preserves composition of proper maps. -/
@[simp]
theorem properToOnePointContinuousMap_comp {f : X → Y} {g : Y → Z}
    (hg : IsProperMap g) (hf : IsProperMap f) :
    properToOnePointContinuousMap (hg.comp hf) =
      (properToOnePointContinuousMap hg).comp (properToOnePointContinuousMap hf) := by
  ext p
  cases p <;> rfl

/-- For a homeomorphism `e : X ≃ₜ Y`, the pointed extension agrees with `e.onePointCongr`. -/
theorem properToOnePointContinuousMap_homeomorph (e : X ≃ₜ Y) :
    properToOnePointContinuousMap e.isProperMap =
      (e.onePointCongr : C(OnePoint X, OnePoint Y)) := by
  ext p
  cases p <;> rfl

end ProperAlexandroff

/-! ### Section 3: Vanishing-at-Infinity Algebra `C₀(X, ℝ)` and Pointed Continuous Functions -/

section VanishingAtInfty

/-- The non-unital `ℝ`-subalgebra of `C(OnePoint X, ℝ)` consisting of continuous functions
vanishing at `OnePoint.infty`. -/
def vanishingAtInftySubalgebra (X : Type u) [TopologicalSpace X] :
    NonUnitalSubalgebra ℝ C(OnePoint X, ℝ) where
  carrier := {g : C(OnePoint X, ℝ) | g (∞ : OnePoint X) = 0}
  add_mem' {f g} hf hg := by
    change f (∞ : OnePoint X) = 0 at hf
    change g (∞ : OnePoint X) = 0 at hg
    change f (∞ : OnePoint X) + g (∞ : OnePoint X) = 0
    rw [hf, hg, add_zero]
  zero_mem' := rfl
  mul_mem' {f g} hf hg := by
    change f (∞ : OnePoint X) = 0 at hf
    change f (∞ : OnePoint X) * g (∞ : OnePoint X) = 0
    rw [hf, zero_mul]
  smul_mem' r {f} hf := by
    change f (∞ : OnePoint X) = 0 at hf
    change r * f (∞ : OnePoint X) = 0
    rw [hf, mul_zero]

/-- For a Hausdorff space `X`, `C₀(X, ℝ)` is isomorphic as a non-unital `ℝ`-algebra to
`vanishingAtInftySubalgebra X`. -/
def zeroAtInftyEquivVanishingAtInfty (X : Type u) [TopologicalSpace X] [T2Space X] :
    ZeroAtInftyContinuousMap X ℝ ≃ₙₐ[ℝ] vanishingAtInftySubalgebra X where
  toFun f := ⟨ZeroAtInftyContinuousMap.toOnePointNonUnitalAlgHom X ℝ ℝ f, f.toOnePoint_infty⟩
  invFun g := g.1.toZeroAtInfty
  left_inv f := by
    ext x
    simp only [ZeroAtInftyContinuousMap.toOnePointNonUnitalAlgHom_apply,
      ContinuousMap.toZeroAtInfty_apply, ZeroAtInftyContinuousMap.toOnePoint_coe,
      ZeroAtInftyContinuousMap.toOnePoint_infty, sub_zero]
  right_inv g := by
    apply Subtype.ext
    ext p
    cases p with
    | infty =>
      change (g.1.toZeroAtInfty).toOnePoint (∞ : OnePoint X) = g.1 (∞ : OnePoint X)
      rw [ZeroAtInftyContinuousMap.toOnePoint_infty, g.2]
    | coe x =>
      change (g.1.toZeroAtInfty).toOnePoint (x : OnePoint X) = g.1 (x : OnePoint X)
      rw [ZeroAtInftyContinuousMap.toOnePoint_coe, ContinuousMap.toZeroAtInfty_apply, g.2, sub_zero]
  map_mul' f₁ f₂ := by
    apply Subtype.ext
    exact map_mul (ZeroAtInftyContinuousMap.toOnePointNonUnitalAlgHom X ℝ ℝ) f₁ f₂
  map_add' f₁ f₂ := by
    apply Subtype.ext
    exact map_add (ZeroAtInftyContinuousMap.toOnePointNonUnitalAlgHom X ℝ ℝ) f₁ f₂
  map_smul' r f := by
    apply Subtype.ext
    exact map_smul (ZeroAtInftyContinuousMap.toOnePointNonUnitalAlgHom X ℝ ℝ) r f

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Membership in `vanishingAtInftySubalgebra X` is characterized by vanishing at infinity. -/
@[simp]
theorem mem_vanishingAtInftySubalgebra_iff {g : C(OnePoint X, ℝ)} :
    g ∈ vanishingAtInftySubalgebra X ↔ g (∞ : OnePoint X) = 0 := by
  rfl

/-- The underlying set of `vanishingAtInftySubalgebra X`. -/
theorem vanishingAtInftySubalgebra_coe :
    (vanishingAtInftySubalgebra X : Set C(OnePoint X, ℝ)) =
      {g : C(OnePoint X, ℝ) | g (∞ : OnePoint X) = 0} := by
  rfl

/-- `vanishingAtInftySubalgebra X` is a closed subset of `C(OnePoint X, ℝ)` in the uniform
topology. -/
theorem isClosed_vanishingAtInftySubalgebra :
    IsClosed (vanishingAtInftySubalgebra X : Set C(OnePoint X, ℝ)) :=
  isClosed_singleton.preimage (continuous_eval_const (∞ : OnePoint X))

/-- The underlying continuous function on `OnePoint X` of `zeroAtInftyEquivVanishingAtInfty X f`
is `f.toOnePoint`. -/
theorem zeroAtInftyEquivVanishingAtInfty_coe [T2Space X] (f : ZeroAtInftyContinuousMap X ℝ) :
    (zeroAtInftyEquivVanishingAtInfty X f : C(OnePoint X, ℝ)) = f.toOnePoint := by
  rfl

/-- Forward evaluation of `zeroAtInftyEquivVanishingAtInfty` on finite points `x : X`. -/
@[simp]
theorem zeroAtInftyEquivVanishingAtInfty_apply_coe [T2Space X]
    (f : ZeroAtInftyContinuousMap X ℝ) (x : X) :
    (zeroAtInftyEquivVanishingAtInfty X f : C(OnePoint X, ℝ)) (x : OnePoint X) = f x :=
  f.toOnePoint_coe x

/-- Forward evaluation of `zeroAtInftyEquivVanishingAtInfty` at `∞`. -/
@[simp]
theorem zeroAtInftyEquivVanishingAtInfty_apply_infty [T2Space X]
    (f : ZeroAtInftyContinuousMap X ℝ) :
    (zeroAtInftyEquivVanishingAtInfty X f : C(OnePoint X, ℝ)) (∞ : OnePoint X) = 0 :=
  f.toOnePoint_infty

/-- Backward evaluation of `zeroAtInftyEquivVanishingAtInfty` on finite points `x : X`. -/
@[simp]
theorem zeroAtInftyEquivVanishingAtInfty_symm_apply [T2Space X]
    (g : vanishingAtInftySubalgebra X) (x : X) :
    (zeroAtInftyEquivVanishingAtInfty X).symm g x = (g : C(OnePoint X, ℝ)) (x : OnePoint X) := by
  change g.1.toZeroAtInfty x = g.1 (x : OnePoint X)
  rw [ContinuousMap.toZeroAtInfty_apply, g.2, sub_zero]

/-- `zeroAtInftyEquivVanishingAtInfty` is an isometry for the supremum norms. -/
theorem norm_zeroAtInftyEquivVanishingAtInfty [T2Space X]
    (f : ZeroAtInftyContinuousMap X ℝ) :
    ‖(zeroAtInftyEquivVanishingAtInfty X f : C(OnePoint X, ℝ))‖ = ‖f‖ :=
  ZeroAtInftyContinuousMap.norm_toOnePoint f

/-- The inverse of `zeroAtInftyEquivVanishingAtInfty` preserves the supremum norm. -/
theorem norm_zeroAtInftyEquivVanishingAtInfty_symm [T2Space X]
    (g : vanishingAtInftySubalgebra X) :
    ‖(zeroAtInftyEquivVanishingAtInfty X).symm g‖ = ‖(g : C(OnePoint X, ℝ))‖ := by
  have h := norm_zeroAtInftyEquivVanishingAtInfty ((zeroAtInftyEquivVanishingAtInfty X).symm g)
  rw [(zeroAtInftyEquivVanishingAtInfty X).apply_symm_apply] at h
  exact h.symm

/-- Contravariant pullback of vanishing-at-infinity continuous functions along a proper map
`f : X → Y`, as a non-unital `ℝ`-algebra homomorphism. -/
def pullbackZeroAtInfty {f : X → Y} (hf : IsProperMap f) :
    ZeroAtInftyContinuousMap Y ℝ →ₙₐ[ℝ] ZeroAtInftyContinuousMap X ℝ :=
  ZeroAtInftyContinuousMap.compNonUnitalAlgHom
    ⟨⟨f, hf.continuous⟩, tendsto_cocompact_of_isProperMap hf⟩

/-- Pointwise evaluation of `pullbackZeroAtInfty`. -/
@[simp]
theorem pullbackZeroAtInfty_apply {f : X → Y} (hf : IsProperMap f)
    (g : ZeroAtInftyContinuousMap Y ℝ) (x : X) :
    pullbackZeroAtInfty hf g x = g (f x) := by
  rfl

/-- Pulling back along the identity proper map is the identity homomorphism on `C₀(X, ℝ)`. -/
@[simp]
theorem pullbackZeroAtInfty_id :
    pullbackZeroAtInfty (isProperMap_id (X := X)) =
      NonUnitalAlgHom.id ℝ (ZeroAtInftyContinuousMap X ℝ) := by
  ext g x
  rfl

/-- Pullback of `C₀(-, ℝ)` is contravariantly functorial in proper maps. -/
@[simp]
theorem pullbackZeroAtInfty_comp {f : X → Y} {g : Y → Z}
    (hg : IsProperMap g) (hf : IsProperMap f) :
    pullbackZeroAtInfty (hg.comp hf) =
      (pullbackZeroAtInfty hf).comp (pullbackZeroAtInfty hg) := by
  ext h x
  rfl

/-- Pullback along a proper map is a norm contraction on `C₀(-, ℝ)`. -/
theorem norm_pullbackZeroAtInfty_le {f : X → Y} (hf : IsProperMap f)
    (g : ZeroAtInftyContinuousMap Y ℝ) :
    ‖pullbackZeroAtInfty hf g‖ ≤ ‖g‖ := by
  rw [ZeroAtInftyContinuousMap.norm_le (norm_nonneg g)]
  intro x
  exact ZeroAtInftyContinuousMap.norm_coe_le_norm g (f x)

/-- Pullback along a surjective proper map is an isometry on `C₀(-, ℝ)`. -/
theorem norm_pullbackZeroAtInfty_eq_of_surjective {f : X → Y} (hf : IsProperMap f)
    (hsurj : Function.Surjective f) (g : ZeroAtInftyContinuousMap Y ℝ) :
    ‖pullbackZeroAtInfty hf g‖ = ‖g‖ := by
  apply le_antisymm (norm_pullbackZeroAtInfty_le hf g)
  rw [ZeroAtInftyContinuousMap.norm_le (norm_nonneg (pullbackZeroAtInfty hf g))]
  intro y
  rcases hsurj y with ⟨x, rfl⟩
  exact ZeroAtInftyContinuousMap.norm_coe_le_norm (pullbackZeroAtInfty hf g) x

/-- Pullback on `vanishingAtInftySubalgebra` induced by precomposition with the pointed
extension `properToOnePointContinuousMap hf`. -/
def pullbackVanishingAtInfty {f : X → Y} (hf : IsProperMap f) :
    vanishingAtInftySubalgebra Y →ₙₐ[ℝ] vanishingAtInftySubalgebra X where
  toFun g := ⟨g.1.comp (properToOnePointContinuousMap hf), by
    change g.1 (properToOnePointContinuousMap hf (∞ : OnePoint X)) = 0
    rw [properToOnePointContinuousMap_infty, g.2]⟩
  map_zero' := by
    apply Subtype.ext
    ext p
    rfl
  map_add' g₁ g₂ := by
    apply Subtype.ext
    ext p
    rfl
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    ext p
    rfl
  map_smul' r g := by
    apply Subtype.ext
    ext p
    rfl

/-- Evaluation of `pullbackVanishingAtInfty` at any point of `OnePoint X`. -/
@[simp]
theorem pullbackVanishingAtInfty_apply {f : X → Y} (hf : IsProperMap f)
    (g : vanishingAtInftySubalgebra Y) (p : OnePoint X) :
    (pullbackVanishingAtInfty hf g : C(OnePoint X, ℝ)) p =
      (g : C(OnePoint Y, ℝ)) (OnePoint.map f p) := by
  rfl

/-- Pulling back `vanishingAtInftySubalgebra` along `id` is the identity homomorphism. -/
@[simp]
theorem pullbackVanishingAtInfty_id :
    pullbackVanishingAtInfty (isProperMap_id (X := X)) =
      NonUnitalAlgHom.id ℝ (vanishingAtInftySubalgebra X) := by
  ext g p
  cases p <;> rfl

/-- Pullback on `vanishingAtInftySubalgebra` is contravariantly functorial in proper maps. -/
@[simp]
theorem pullbackVanishingAtInfty_comp {f : X → Y} {g : Y → Z}
    (hg : IsProperMap g) (hf : IsProperMap f) :
    pullbackVanishingAtInfty (hg.comp hf) =
      (pullbackVanishingAtInfty hf).comp (pullbackVanishingAtInfty hg) := by
  ext h p
  cases p <;> rfl

/-- Extending a pulled-back `C₀` function to `OnePoint X` agrees with precomposing the extension
by `OnePoint.map f`. -/
theorem toOnePoint_pullbackZeroAtInfty [R1Space X] [R1Space Y]
    {f : X → Y} (hf : IsProperMap f) (g : ZeroAtInftyContinuousMap Y ℝ) :
    (pullbackZeroAtInfty hf g).toOnePoint =
      g.toOnePoint.comp (properToOnePointContinuousMap hf) := by
  ext p
  cases p with
  | infty =>
    change (pullbackZeroAtInfty hf g).toOnePoint (∞ : OnePoint X) =
      g.toOnePoint (properToOnePointContinuousMap hf (∞ : OnePoint X))
    rw [ZeroAtInftyContinuousMap.toOnePoint_infty, properToOnePointContinuousMap_infty,
      ZeroAtInftyContinuousMap.toOnePoint_infty]
  | coe x =>
    change (pullbackZeroAtInfty hf g).toOnePoint (x : OnePoint X) =
      g.toOnePoint (properToOnePointContinuousMap hf (x : OnePoint X))
    rw [ZeroAtInftyContinuousMap.toOnePoint_coe, properToOnePointContinuousMap_coe,
      ZeroAtInftyContinuousMap.toOnePoint_coe, pullbackZeroAtInfty_apply]

/-- Naturality of `zeroAtInftyEquivVanishingAtInfty` with respect to proper maps (elementwise). -/
theorem zeroAtInftyEquivVanishingAtInfty_naturality [T2Space X] [T2Space Y]
    {f : X → Y} (hf : IsProperMap f) (g : ZeroAtInftyContinuousMap Y ℝ) :
    zeroAtInftyEquivVanishingAtInfty X (pullbackZeroAtInfty hf g) =
      pullbackVanishingAtInfty hf (zeroAtInftyEquivVanishingAtInfty Y g) := by
  apply Subtype.ext
  exact toOnePoint_pullbackZeroAtInfty hf g

/-- Naturality square of `zeroAtInftyEquivVanishingAtInfty` as an equality of non-unital
`ℝ`-algebra homomorphisms. -/
theorem zeroAtInftyEquivVanishingAtInfty_naturality_hom [T2Space X] [T2Space Y]
    {f : X → Y} (hf : IsProperMap f) :
    (zeroAtInftyEquivVanishingAtInfty X).toNonUnitalAlgHom.comp (pullbackZeroAtInfty hf) =
      (pullbackVanishingAtInfty hf).comp
        (zeroAtInftyEquivVanishingAtInfty Y).toNonUnitalAlgHom := by
  ext g p
  exact congrArg (fun h : vanishingAtInftySubalgebra X ↦ (h : C(OnePoint X, ℝ)) p)
    (zeroAtInftyEquivVanishingAtInfty_naturality hf g)

end VanishingAtInfty

/-! ### Section 4: Concrete Exhaustion and Sanity Examples on `ℝ` -/

section RealExamples

/-- The explicit compact exhaustion `n ↦ [-n, n]` of `ℝ`. -/
def realCompactExhaustion : CompactExhaustion ℝ where
  toFun n := Set.Icc (-(n : ℝ)) (n : ℝ)
  isCompact' _ := isCompact_Icc
  subset_interior_succ' n := by
    have hsub : Set.Icc (-(n : ℝ)) (n : ℝ) ⊆
        Set.Ioo (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) := by
      intro x hx
      push_cast
      constructor <;> linarith [hx.1, hx.2]
    exact hsub.trans (interior_maximal Set.Ioo_subset_Icc_self isOpen_Ioo)
  iUnion_eq' := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, neg_le.mp (le_trans (neg_le_abs x) hn), le_trans (le_abs_self x) hn⟩

/-- Stage `n` of `realCompactExhaustion` is the closed interval `[-n, n]`. -/
@[simp]
theorem realCompactExhaustion_apply (n : ℕ) :
    realCompactExhaustion n = Set.Icc (-(n : ℝ)) (n : ℝ) := by
  rfl

-- Concrete exhaustion and properness checks on `ℝ`.
example :
    (∀ n : ℕ, IsCompact (Set.Icc (-(n : ℝ)) (n : ℝ))) ∧
      (∀ n : ℕ, Set.Icc (-(n : ℝ)) (n : ℝ) ⊆
        interior (Set.Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ))) ∧
      (⋃ n : ℕ, Set.Icc (-(n : ℝ)) (n : ℝ)) = Set.univ :=
  ⟨realCompactExhaustion.isCompact, realCompactExhaustion.subset_interior_succ,
    realCompactExhaustion.iUnion_eq⟩

example :
    (∀ n : ℕ, IsOpen (Set.Ioo (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ))) ∧
      (∀ n : ℕ, IsCompact (closure (Set.Ioo (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)))) ∧
      (∀ n : ℕ, closure (Set.Ioo (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) ⊆
        Set.Ioo (-((n + 2 : ℕ) : ℝ)) ((n + 2 : ℕ) : ℝ)) ∧
      (⋃ n : ℕ, Set.Ioo (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) = Set.univ := by
  have hcl (n : ℕ) :
      closure (Set.Ioo (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) =
        Set.Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) := by
    apply closure_Ioo
    push_cast
    linarith
  refine ⟨fun _ ↦ isOpen_Ioo, fun n ↦ by rw [hcl n]; exact isCompact_Icc, ?_, ?_⟩
  · intro n x hx
    rw [hcl n] at hx
    push_cast at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    refine ⟨n, ?_⟩
    push_cast
    have habs := abs_le.mp hn
    constructor <;> linarith [habs.1, habs.2]

example :
    IsProperMap (id : ℝ → ℝ) ∧
      properToOnePointContinuousMap (isProperMap_id (X := ℝ)) = ContinuousMap.id (OnePoint ℝ) :=
  ⟨isProperMap_id, properToOnePointContinuousMap_id⟩

private lemma tendsto_invOneAddSq_cocompact :
    Tendsto (fun x : ℝ ↦ (1 : ℝ) / (1 + x ^ 2)) (Filter.cocompact ℝ) (𝓝 0) := by
  rw [(hasBasis_cocompact_of_exhaustion realCompactExhaustion).tendsto_iff Metric.nhds_basis_ball]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, trivial, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [abs_of_pos (div_pos one_pos hpos)]
  have hNx : (N : ℝ) < |x| := by
    by_contra hle
    push Not at hle
    exact hx (Set.mem_Icc.mpr (abs_le.mp hle))
  have hN1 : (1 : ℝ) / ε < 1 + x ^ 2 := by
    by_cases hN0 : (N : ℝ) ≤ 1
    · nlinarith [sq_nonneg x]
    · push Not at hN0
      have habs : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith [habs, hNx]
  have h1 : 1 < ε * (1 + x ^ 2) := by
    have := (div_lt_iff₀ hε).mp hN1
    linarith
  exact (div_lt_iff₀ hpos).mpr (by linarith)

private noncomputable def invOneAddSqZeroAtInfty : ZeroAtInftyContinuousMap ℝ ℝ where
  toFun x := 1 / (1 + x ^ 2)
  continuous_toFun := by
    refine continuous_const.div (continuous_const.add (continuous_pow 2)) fun x ↦ ?_
    positivity
  zero_at_infty' := tendsto_invOneAddSq_cocompact

private theorem invOneAddSqZeroAtInfty_ne_zero : invOneAddSqZeroAtInfty ≠ 0 := by
  intro h
  have h0 : invOneAddSqZeroAtInfty 0 = 0 :=
    congrArg (fun f : ZeroAtInftyContinuousMap ℝ ℝ ↦ f 0) h
  change (1 : ℝ) / (1 + (0 : ℝ) ^ 2) = 0 at h0
  norm_num at h0

private theorem norm_invOneAddSqZeroAtInfty : ‖invOneAddSqZeroAtInfty‖ = 1 := by
  apply le_antisymm
  · rw [ZeroAtInftyContinuousMap.norm_le zero_le_one]
    intro x
    have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
    change ‖(1 : ℝ) / (1 + x ^ 2)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos hpos)]
    exact (div_le_one hpos).mpr (by linarith [sq_nonneg x])
  · have h0 := ZeroAtInftyContinuousMap.norm_coe_le_norm invOneAddSqZeroAtInfty (0 : ℝ)
    change ‖(1 : ℝ) / (1 + (0 : ℝ) ^ 2)‖ ≤ ‖invOneAddSqZeroAtInfty‖ at h0
    simpa using h0

-- Non-vacuity sanity checks on `C₀(ℝ, ℝ)`, `vanishingAtInftySubalgebra ℝ`, and non-properness.
example :
    invOneAddSqZeroAtInfty ≠ 0 ∧
      ‖invOneAddSqZeroAtInfty‖ = 1 ∧
      (zeroAtInftyEquivVanishingAtInfty ℝ invOneAddSqZeroAtInfty : C(OnePoint ℝ, ℝ))
          (∞ : OnePoint ℝ) = 0 ∧
      ‖(zeroAtInftyEquivVanishingAtInfty ℝ invOneAddSqZeroAtInfty : C(OnePoint ℝ, ℝ))‖ = 1 ∧
      pullbackZeroAtInfty (Homeomorph.neg ℝ).isProperMap invOneAddSqZeroAtInfty =
        invOneAddSqZeroAtInfty := by
  refine ⟨invOneAddSqZeroAtInfty_ne_zero, norm_invOneAddSqZeroAtInfty,
    zeroAtInftyEquivVanishingAtInfty_apply_infty invOneAddSqZeroAtInfty, ?_, ?_⟩
  · rw [norm_zeroAtInftyEquivVanishingAtInfty, norm_invOneAddSqZeroAtInfty]
  · ext x
    change 1 / (1 + (-x) ^ 2) = 1 / (1 + x ^ 2)
    rw [neg_sq]

example :
    Continuous (fun _ : ℝ ↦ (0 : ℝ)) ∧
      ¬ IsProperMap (fun _ : ℝ ↦ (0 : ℝ)) ∧
      ¬ ∃ g : C(OnePoint ℝ, OnePoint ℝ),
          g (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) ∧
            ∀ x : ℝ, g (x : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
  have hnot : ¬ IsProperMap (fun _ : ℝ ↦ (0 : ℝ)) := by
    rw [isProperMap_const_iff (0 : ℝ)]
    exact not_compactSpace_iff.mpr inferInstance
  exact ⟨continuous_const, hnot, by rwa [← isProperMap_iff_extendsToOnePoint]⟩

end RealExamples

end PaperLib.Topology.LocallyCompact
