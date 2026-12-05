/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
public import TauCeti.Topology.Algebra.RestrictedProduct.Congr.Basic

import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Places.Semilocal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.RestrictedProduct.Away.Decomposition

/-!
# The adele ring of a number field and restricted products of LCA groups

This module develops the topological-group theory of restricted products of locally compact
Hausdorff abelian groups and connects it directly to the adele ring `𝔸[F] = F∞ × 𝔸ᶠ[F]` of a
number field `F` (`NumberField.AdeleRing`, `NumberField.InfiniteAdeleRing`,
`IsDedekindDomain.FiniteAdeleRing`). All results are proved under standard Lean axioms.

## Main declarations

### Restricted products of topological groups

* `RestrictedProduct.hasBasis_nhds_one` / `RestrictedProduct.hasBasis_nhds_zero`:
  the basic neighbourhoods of the identity in a restricted product `Πʳ i, [G i, K i]`
  (with `K i` open at all but finitely many indices) are the boxes `∏ i, U i` where
  `U i ∈ 𝓝 1` for every `i` and `U i = K i` for all but finitely many `i`.
* `RestrictedProduct.isTopologicalGroup_of_eventually_isOpen` /
  `RestrictedProduct.isTopologicalAddGroup_of_eventually_isOpen`:
  a restricted product of topological groups whose reference subgroups are open at all but
  finitely many indices (e.g. `K i = ⊥` on a finite set `I₀` and `K i` compact open on `I₁`)
  is a topological group, and Hausdorff locally compact when each `G i` is Hausdorff locally
  compact and `K i` is compact open at all but finitely many indices
  (`RestrictedProduct.locallyCompactSpace_of_eventually_compact_open` /
  `RestrictedProduct.add_locallyCompactSpace_of_eventually_compact_open`).
* `RestrictedProduct.continuousMulEquivCongr` / `RestrictedProduct.continuousAddEquivCongr`:
  changing the reference family at finitely many indices yields a canonical topological group
  isomorphism `Πʳ i, [G i, K i] ≃ₜ* Πʳ i, [G i, K' i]`.
* `RestrictedProduct.isCompact_closure_iff` / `RestrictedProduct.add_isCompact_closure_iff`:
  a subset `H` of `Πʳ i, [G i, K i]` (for Hausdorff `G i` with `K i` compact and open for all but
  finitely many `i`) has compact closure if and only if `H` is contained in a product box
  `∏ i, B i` with each `B i ⊆ G i` compact and `B i = K i` for all but finitely many `i`.
* `RestrictedProduct.continuousMulEquivAwayDecomposition` /
  `RestrictedProduct.continuousAddEquivAwayDecomposition`:
  for any finite subset `J₁ ⊆ ι`, the canonical map
  `(∀ j : J₁, G j) × (Πʳ j : {j // j ∉ J₁}, [G j, K j]) ≃ₜ* Πʳ i, [G i, K i]`
  is an isomorphism of topological groups whenever `K i` is open for all but finitely many `i`.
* `RestrictedProduct.isOpen_box_of_finite` / `RestrictedProduct.add_isOpen_box_of_finite`:
  for any finite subset `J₁ ⊆ ι` and open sets `U j ⊆ G j` (`j ∈ J₁`), the box
  `{x | (∀ j ∈ J₁, x j ∈ U j) ∧ (∀ j ∉ J₁, x j ∈ K j)}` is open in `Πʳ i, [G i, K i]`
  whenever `K j` is open for all `j ∉ J₁`.

### The adele ring of a number field

* `NumberField.InfiniteAdeleRing.realTensorEquiv`:
  for a number field `F`, the canonical continuous `ℝ`-algebra isomorphism
  `ℝ ⊗[ℚ] F ≃A[ℝ] InfiniteAdeleRing F`, together with uniqueness of the Hausdorff `ℝ`-linear
  topology on `ℝ ⊗[ℚ] F` (`NumberField.InfiniteAdeleRing.unique_topology_realTensor`).
* `NumberField.AdeleRing.equivRestrictedProduct`:
  the canonical continuous `F`-algebra (hence topological ring and topological additive group)
  isomorphism identifying the adele ring `𝔸[F] = F∞ × 𝔸ᶠ[F]` with the restricted product over
  all places `TauCeti.GlobalNumberFields.Place F` of the local completions `v.Completion`
  relative to the valuation rings `𝒪_v` at finite places and `F_v` at Archimedean places.
* `NumberField.AdeleRing.diagonalEmbedding`:
  the diagonal ring embedding `F →+* 𝔸[F]` (bridging `algebraMap F 𝔸[F]`), together with its
  injectivity and componentwise evaluation on the all-places restricted product.
-/

public section

open Filter Set Topology
open scoped RestrictedProduct TensorProduct

namespace RestrictedProduct

/-! ## Restricted products with eventually open reference subgroups -/

section EventuallyOpen

universe u v

variable {ι : Type u} {G : ι → Type v} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]

/-- Modifying a family of reference subgroups to `⊤` at the finitely many indices where they fail
to be open yields a family of everywhere-open reference subgroups that agrees with the original
family on a cofinite set. -/
@[to_additive /-- Modifying a family of additive reference subgroups to `⊤` at the finitely many
indices where they fail to be open yields a family of everywhere-open reference subgroups that
agrees with the original family on a cofinite set. -/]
private noncomputable def openifySubgroup (K : ∀ i, Subgroup (G i)) : ∀ i, Subgroup (G i) :=
  fun i ↦ by
    classical
    exact if IsOpen (K i : Set (G i)) then K i else ⊤

@[to_additive]
private theorem isOpen_openifySubgroup (K : ∀ i, Subgroup (G i)) (i : ι) :
    IsOpen (openifySubgroup K i : Set (G i)) := by
  classical
  simp only [openifySubgroup]
  split_ifs with h
  · exact h
  · simp

@[to_additive]
private theorem eventually_eq_openifySubgroup {K : ∀ i, Subgroup (G i)}
    (hK : ∀ᶠ i in cofinite, IsOpen (K i : Set (G i))) :
    ∀ᶠ i in cofinite, K i = openifySubgroup K i := by
  classical
  filter_upwards [hK] with i hi
  simp [openifySubgroup, hi]

/-- **Change of reference family as a topological group isomorphism.**
If two families of reference subgroups `K` and `K'` agree at all but finitely many indices, the
coordinatewise identity map is a continuous group isomorphism between the restricted products. -/
@[to_additive /-- **Change of reference family as a topological additive group isomorphism.**
If two families of reference additive subgroups `K` and `K'` agree at all but finitely many
indices, the coordinatewise identity map is a continuous additive group isomorphism between the
restricted products. -/]
def continuousMulEquivCongr (K K' : ∀ i, Subgroup (G i)) (h : ∀ᶠ i in cofinite, K i = K' i) :
    (Πʳ i, [G i, (K i : Set (G i))]) ≃ₜ* Πʳ i, [G i, (K' i : Set (G i))] where
  __ := TauCeti.restrictedProductCongr K K' h
  continuous_toFun := TauCeti.continuous_restrictedProductCongr K K' h
  continuous_invFun := TauCeti.continuous_restrictedProductCongr_symm K K' h

@[to_additive (attr := simp)]
theorem continuousMulEquivCongr_apply (K K' : ∀ i, Subgroup (G i))
    (h : ∀ᶠ i in cofinite, K i = K' i) (x : Πʳ i, [G i, (K i : Set (G i))]) (i : ι) :
    continuousMulEquivCongr K K' h x i = x i :=
  TauCeti.restrictedProductCongr_apply K K' h x i

@[to_additive (attr := simp)]
theorem continuousMulEquivCongr_symm_apply (K K' : ∀ i, Subgroup (G i))
    (h : ∀ᶠ i in cofinite, K i = K' i) (y : Πʳ i, [G i, (K' i : Set (G i))]) (i : ι) :
    (continuousMulEquivCongr K K' h).symm y i = y i :=
  TauCeti.restrictedProductCongr_symm_apply K K' h y i

/-- A restricted product of topological groups is a topological group whenever its reference
subgroups are open at all but finitely many indices (allowing, for instance, `K i = ⊥` on a finite
subset and `K i` open on the complement). -/
@[to_additive /-- A restricted product of topological additive groups is a topological additive
group whenever its reference subgroups are open at all but finitely many indices. -/]
theorem isTopologicalGroup_of_eventually_isOpen [∀ i, IsTopologicalGroup (G i)]
    (K : ∀ i, Subgroup (G i)) (hK : ∀ᶠ i in cofinite, IsOpen (K i : Set (G i))) :
    IsTopologicalGroup (Πʳ i, [G i, (K i : Set (G i))]) := by
  let K' := openifySubgroup K
  have hopen : Fact (∀ i, IsOpen (K' i : Set (G i))) := ⟨isOpen_openifySubgroup K⟩
  let e := continuousMulEquivCongr K K' (eventually_eq_openifySubgroup hK)
  have hmul : ContinuousMul (Πʳ i, [G i, (K i : Set (G i))]) :=
    e.toHomeomorph.isInducing.continuousMul e.toMulEquiv.toMulHom
  have hinv : ContinuousInv (Πʳ i, [G i, (K i : Set (G i))]) := inferInstance
  exact {}

/-- **Local compactness of a restricted product.**
If each `G i` is a locally compact topological group and `K i` is compact and open at all but
finitely many indices, then `Πʳ i, [G i, K i]` is a locally compact topological group (and
Hausdorff whenever every `G i` is Hausdorff). -/
@[to_additive add_locallyCompactSpace_of_eventually_compact_open /-- **Local compactness of an
additive restricted product.** If each `G i` is a locally compact topological additive group and
`K i` is compact and open at all but finitely many indices, then `Πʳ i, [G i, K i]` is a locally
compact topological additive group. -/]
theorem locallyCompactSpace_of_eventually_compact_open [∀ i, IsTopologicalGroup (G i)]
    [∀ i, LocallyCompactSpace (G i)] (K : ∀ i, Subgroup (G i))
    (hopen : ∀ᶠ i in cofinite, IsOpen (K i : Set (G i)))
    (hcomp : ∀ᶠ i in cofinite, IsCompact (K i : Set (G i))) :
    LocallyCompactSpace (Πʳ i, [G i, (K i : Set (G i))]) := by
  let K' := openifySubgroup K
  have _ : Fact (∀ i, IsOpen (K' i : Set (G i))) := ⟨isOpen_openifySubgroup K⟩
  have hcomp' : ∀ᶠ i in cofinite, IsCompact (K' i : Set (G i)) := by
    filter_upwards [hcomp, eventually_eq_openifySubgroup hopen] with i hci heq
    change IsCompact (openifySubgroup K i : Set (G i))
    rwa [← heq]
  have _ : LocallyCompactSpace (Πʳ i, [G i, (K' i : Set (G i))]) :=
    RestrictedProduct.locallyCompactSpace_of_group _ hcomp'
  exact (continuousMulEquivCongr K K' (eventually_eq_openifySubgroup hopen)).toHomeomorph
    |>.isClosedEmbedding.locallyCompactSpace

/-- **Openness of finite-support boxes.**
For any finite subset `J₁ ⊆ ι` and open subsets `U j ⊆ G j` (`j ∈ J₁`), the subset
`{x | (∀ j ∈ J₁, x j ∈ U j) ∧ (∀ j ∉ J₁, x j ∈ K j)}` is open in `Πʳ i, [G i, K i]` whenever
`K j` is open for all `j ∉ J₁`. -/
@[to_additive add_isOpen_box_of_finite /-- **Openness of finite-support boxes.**
For any finite subset `J₁ ⊆ ι` and open subsets `U j ⊆ G j` (`j ∈ J₁`), the subset
`{x | (∀ j ∈ J₁, x j ∈ U j) ∧ (∀ j ∉ J₁, x j ∈ K j)}` is open in `Πʳ i, [G i, K i]` whenever
`K j` is open for all `j ∉ J₁`. -/]
theorem isOpen_box_of_finite (K : ∀ i, Subgroup (G i)) {J₁ : Set ι} (hJ₁ : J₁.Finite)
    (hK : ∀ j ∉ J₁, IsOpen (K j : Set (G j)))
    {U : ∀ i, Set (G i)} (hU : ∀ j ∈ J₁, IsOpen (U j)) :
    IsOpen {x : Πʳ i, [G i, (K i : Set (G i))] |
      (∀ j ∈ J₁, x j ∈ U j) ∧ (∀ j ∉ J₁, x j ∈ K j)} := by
  classical
  rw [TauCeti.isOpen_restrictedProduct_iff]
  intro S hS
  have hSc : Sᶜ.Finite := mem_cofinite.mp (le_principal_iff.mp hS)
  have hfin : (J₁ ∪ (Sᶜ \ J₁)).Finite := hJ₁.union hSc.sdiff
  have hopen : IsOpen ((J₁ ∪ (Sᶜ \ J₁)).pi fun i ↦ if i ∈ J₁ then U i else (K i : Set (G i))) := by
    refine isOpen_set_pi hfin fun i _ ↦ ?_
    by_cases hiJ : i ∈ J₁
    · simp only [hiJ, ↓reduceIte]
      exact hU i hiJ
    · simp only [hiJ, ↓reduceIte]
      exact hK i hiJ
  convert hopen.preimage RestrictedProduct.continuous_coe using 1
  ext x
  simp only [mem_preimage, Set.mem_ofPred_eq, inclusion_apply, Set.mem_pi]
  constructor
  · rintro ⟨h1, h2⟩ i _
    by_cases hiJ : i ∈ J₁
    · simp only [hiJ, ↓reduceIte]
      exact h1 i hiJ
    · simp only [hiJ, ↓reduceIte]
      exact h2 i hiJ
  · intro h
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hj' := h j (Or.inl hj)
      simpa [hj] using hj'
    · by_cases hjS : j ∈ S
      · exact eventually_principal.mp x.2 j hjS
      · have hj' := h j (Or.inr ⟨hjS, hj⟩)
        simpa [hj] using hj'

/-- **Neighbourhood base at the identity.**
When `K i` is open for all but finitely many `i`, the boxes `∏ i, U i` with `U i ∈ 𝓝 1` for every
`i` and `U i = K i` for all but finitely many `i` form a neighbourhood basis at `1` in
`Πʳ i, [G i, K i]`. -/
@[to_additive /-- **Neighbourhood base at `0`.**
When `K i` is open for all but finitely many `i`, the boxes `∏ i, U i` with `U i ∈ 𝓝 0` for every
`i` and `U i = K i` for all but finitely many `i` form a neighbourhood basis at `0` in
`Πʳ i, [G i, K i]`. -/]
theorem hasBasis_nhds_one (K : ∀ i, Subgroup (G i))
    (hK : ∀ᶠ i in cofinite, IsOpen (K i : Set (G i))) :
    (𝓝 (1 : Πʳ i, [G i, (K i : Set (G i))])).HasBasis
      (fun U : ∀ i, Set (G i) ↦
        (∀ i, U i ∈ 𝓝 (1 : G i)) ∧ ∀ᶠ i in cofinite, U i = (K i : Set (G i)))
      (fun U ↦ {x : Πʳ i, [G i, (K i : Set (G i))] | ∀ i, x i ∈ U i}) := by
  classical
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, fun ⟨U, ⟨hU1, hUK⟩, hUs⟩ ↦ ?_⟩⟩
  · -- Restrict to the principal stage `S = {i | IsOpen (K i : Set (G i))}`, which is an open
    -- neighbourhood of `1` carrying the product topology.
    let S : Set ι := {i | IsOpen (K i : Set (G i))}
    have hS : cofinite ≤ 𝓟 S := le_principal_iff.mpr hK
    have hSopen : IsOpen {x : Πʳ i, [G i, (K i : Set (G i))] | ∀ i ∈ S, x i ∈ K i} := by
      have hSc : Sᶜ.Finite := mem_cofinite.mp hK
      have hbox := isOpen_box_of_finite K hSc (fun j hj ↦ by simpa [S] using hj)
        (U := fun _ ↦ Set.univ) (fun _ _ ↦ isOpen_univ)
      convert hbox using 1
      ext x
      simp [S]
    let x1 : Πʳ i, [G i, (K i : Set (G i))]_[𝓟 S] := 1
    have hx1_eq : inclusion G (fun i ↦ (K i : Set (G i))) hS x1 = 1 := by
      ext i; rfl
    have hopenEmb : IsOpenEmbedding (inclusion G (fun i ↦ (K i : Set (G i))) hS) := by
      refine ⟨isEmbedding_inclusion_principal hS, ?_⟩
      rw [range_inclusion]
      exact hSopen
    have hs' : inclusion G (fun i ↦ (K i : Set (G i))) hS ⁻¹' s ∈ 𝓝 x1 := by
      have hnhds : Filter.map (inclusion G (fun i ↦ (K i : Set (G i))) hS) (𝓝 x1) =
          𝓝 (1 : Πʳ i, [G i, (K i : Set (G i))]) := by
        rw [← hx1_eq]
        exact hopenEmb.map_nhds_eq x1
      rw [← hnhds, Filter.mem_map] at hs
      exact hs
    rw [isEmbedding_coe_of_principal.nhds_eq_comap, Filter.mem_comap] at hs'
    obtain ⟨t, ht, hts⟩ := hs'
    rw [nhds_pi, Filter.mem_pi] at ht
    obtain ⟨I, hI, V, hV, hIVt⟩ := ht
    let J : Set ι := I ∪ Sᶜ
    have hJ : J.Finite := hI.union (mem_cofinite.mp hK)
    let U : ∀ i, Set (G i) := fun i ↦
      if i ∈ J then (if i ∈ S then V i ∩ (K i : Set (G i)) else V i)
      else (K i : Set (G i))
    refine ⟨U, ⟨fun i ↦ ?_, ?_⟩, fun x hx ↦ ?_⟩
    · by_cases hiJ : i ∈ J
      · simp only [U, hiJ, ↓reduceIte]
        by_cases hiS : i ∈ S
        · simp only [hiS, ↓reduceIte]
          exact Filter.inter_mem (hV i) (hiS.mem_nhds (one_mem (K i)))
        · simp only [hiS, ↓reduceIte]
          exact hV i
      · simp only [U, hiJ, ↓reduceIte]
        have hiS : i ∈ S := by
          by_contra hiSc
          exact hiJ (Or.inr hiSc)
        exact hiS.mem_nhds (one_mem (K i))
    · filter_upwards [hJ.compl_mem_cofinite] with i hi
      have hi' : i ∉ J := hi
      simp [U, hi']
    · have hxS : ∀ i ∈ S, x i ∈ K i := by
        intro i hiS
        have hxi := hx i
        by_cases hiJ : i ∈ J
        · simp only [U, hiJ, hiS, ↓reduceIte, mem_inter_iff] at hxi
          exact hxi.2
        · simp only [U, hiJ, ↓reduceIte] at hxi
          exact hxi
      have hx' : inclusion G (fun i ↦ (K i : Set (G i))) hS
          (mk x (eventually_principal.mpr hxS)) = x := by
        ext i; rfl
      rw [← hx']
      exact hts (hIVt fun i hiI ↦ by
        have hxi := hx i
        have hiJ : i ∈ J := Or.inl hiI
        simp only [U, hiJ, ↓reduceIte] at hxi
        split_ifs at hxi with hiS
        · exact hxi.1
        · exact hxi)
  · -- Reverse direction: a box `∏ i, U i` contains an open box around `1`.
    let J₁ : Set ι := {i | U i ≠ (K i : Set (G i))} ∪ {i | ¬ IsOpen (K i : Set (G i))}
    have hJ₁ : J₁.Finite := (mem_cofinite.mp hUK).union (mem_cofinite.mp hK)
    have hUopen : ∀ j ∈ J₁, ∃ W : Set (G j), W ⊆ U j ∧ IsOpen W ∧ (1 : G j) ∈ W :=
      fun j _ ↦ mem_nhds_iff.mp (hU1 j)
    choose W hWU hWopen hW1 using hUopen
    let W' : ∀ i, Set (G i) := fun i ↦ if h : i ∈ J₁ then W i h else Set.univ
    have hbox_open := isOpen_box_of_finite K hJ₁
      (fun j hj ↦ by
        have : ¬ ¬ IsOpen (K j : Set (G j)) := fun h ↦ hj (Or.inr h)
        exact not_not.mp this)
      (U := W') (fun j hj ↦ by simp only [W', hj, ↓reduceDIte]; exact hWopen j hj)
    refine Filter.mem_of_superset (hbox_open.mem_nhds ⟨fun j hj ↦ ?_, fun j _ ↦ one_mem _⟩)
      fun x hx ↦ hUs fun i ↦ ?_
    · simp only [W', hj, ↓reduceDIte]
      exact hW1 j hj
    · by_cases hiJ : i ∈ J₁
      · have hxi := hx.1 i hiJ
        simp only [W', hiJ, ↓reduceDIte] at hxi
        exact hWU i hiJ hxi
      · have hEq : U i = (K i : Set (G i)) := by
          by_contra hne
          exact hiJ (Or.inl hne)
        rw [hEq]
        exact hx.2 i hiJ

/-- **Decomposition along an arbitrary finite subset.**
For any finite subset `J₁ ⊆ ι` and any family of reference subgroups `K` that are open at all but
finitely many indices, the canonical map
`(∀ j : J₁, G j) × (Πʳ j : {j // j ∉ J₁}, [G j, K j]) ≃ₜ* Πʳ i, [G i, K i]`
is an isomorphism of topological groups. -/
@[to_additive /-- **Decomposition along an arbitrary finite subset.**
For any finite subset `J₁ ⊆ ι` and any family of additive reference subgroups `K` that are open at
all but finitely many indices, the canonical map
`(∀ j : J₁, G j) × (Πʳ j : {j // j ∉ J₁}, [G j, K j]) ≃ₜ+ Πʳ i, [G i, K i]`
is an isomorphism of topological additive groups. -/]
noncomputable def continuousMulEquivAwayDecomposition (K : ∀ i, Subgroup (G i))
    {J₁ : Set ι} (hJ₁ : J₁.Finite) (hK : ∀ᶠ i in cofinite, IsOpen (K i : Set (G i))) :
    ((∀ j : J₁, G j) × (Πʳ j : {j // j ∉ J₁}, [G j, (K j : Set (G j))])) ≃ₜ*
      (Πʳ i, [G i, (K i : Set (G i))]) where
  __ := (TauCeti.awayDecomposition J₁ hJ₁ K).symm
  continuous_toFun := by
    let K' := openifySubgroup K
    have hK' : ∀ j ∉ J₁, IsOpen (K' j : Set (G j)) := fun j _ ↦ isOpen_openifySubgroup K j
    have heq : ∀ᶠ i in cofinite, K i = K' i := eventually_eq_openifySubgroup hK
    have heq₂ : ∀ᶠ j : {j // j ∉ J₁} in cofinite, K j.1 = K' j.1 :=
      Subtype.val_injective.tendsto_cofinite.eventually heq
    let e₁ := continuousMulEquivCongr (fun j : {j // j ∉ J₁} ↦ K j.1)
      (fun j : {j // j ∉ J₁} ↦ K' j.1) heq₂
    let e₂ := continuousMulEquivCongr K' K (heq.mono fun _ h ↦ h.symm)
    have hcomp : ⇑(TauCeti.awayDecomposition J₁ hJ₁ K).symm =
        ⇑e₂ ∘ ⇑(TauCeti.awayDecomposition J₁ hJ₁ K').symm ∘ Prod.map id ⇑e₁ := by
      funext y
      ext i
      by_cases hi : i ∈ J₁
      · simp [e₁, e₂, TauCeti.awayDecomposition_symm_apply_of_mem _ _ _ _ _ hi]
      · simp [e₁, e₂, TauCeti.awayDecomposition_symm_apply_of_notMem _ _ _ _ _ hi]
    change Continuous ⇑(TauCeti.awayDecomposition J₁ hJ₁ K).symm
    rw [hcomp]
    exact e₂.continuous.comp
      ((TauCeti.continuous_awayDecomposition_symm J₁ hJ₁ K' hK').comp
        (continuous_id.prodMap e₁.continuous))
  continuous_invFun := TauCeti.continuous_awayDecomposition J₁ hJ₁ K

@[to_additive (attr := simp)]
theorem continuousMulEquivAwayDecomposition_apply_of_mem (K : ∀ i, Subgroup (G i))
    {J₁ : Set ι} (hJ₁ : J₁.Finite) (hK : ∀ᶠ i in cofinite, IsOpen (K i : Set (G i)))
    (y : (∀ j : J₁, G j) × (Πʳ j : {j // j ∉ J₁}, [G j, (K j : Set (G j))]))
    {i : ι} (hi : i ∈ J₁) :
    continuousMulEquivAwayDecomposition K hJ₁ hK y i = y.1 ⟨i, hi⟩ :=
  TauCeti.awayDecomposition_symm_apply_of_mem J₁ hJ₁ K y i hi

@[to_additive (attr := simp)]
theorem continuousMulEquivAwayDecomposition_apply_of_notMem (K : ∀ i, Subgroup (G i))
    {J₁ : Set ι} (hJ₁ : J₁.Finite) (hK : ∀ᶠ i in cofinite, IsOpen (K i : Set (G i)))
    (y : (∀ j : J₁, G j) × (Πʳ j : {j // j ∉ J₁}, [G j, (K j : Set (G j))]))
    {i : ι} (hi : i ∉ J₁) :
    continuousMulEquivAwayDecomposition K hJ₁ hK y i = y.2 ⟨i, hi⟩ :=
  TauCeti.awayDecomposition_symm_apply_of_notMem J₁ hJ₁ K y i hi

@[to_additive (attr := simp)]
theorem continuousMulEquivAwayDecomposition_symm_fst (K : ∀ i, Subgroup (G i))
    {J₁ : Set ι} (hJ₁ : J₁.Finite) (hK : ∀ᶠ i in cofinite, IsOpen (K i : Set (G i)))
    (x : Πʳ i, [G i, (K i : Set (G i))]) (j : J₁) :
    ((continuousMulEquivAwayDecomposition K hJ₁ hK).symm x).1 j = x j :=
  TauCeti.awayDecomposition_fst J₁ hJ₁ K x j

@[to_additive (attr := simp)]
theorem continuousMulEquivAwayDecomposition_symm_snd (K : ∀ i, Subgroup (G i))
    {J₁ : Set ι} (hJ₁ : J₁.Finite) (hK : ∀ᶠ i in cofinite, IsOpen (K i : Set (G i)))
    (x : Πʳ i, [G i, (K i : Set (G i))]) (j : {j // j ∉ J₁}) :
    ((continuousMulEquivAwayDecomposition K hJ₁ hK).symm x).2 j = x j :=
  TauCeti.awayDecomposition_snd J₁ hJ₁ K x j

/-- **Characterization of relatively compact subsets.**
Let `G i` be Hausdorff topological groups with reference subgroups `K i` that are compact and open
for all but finitely many `i`. A subset `H ⊆ Πʳ i, [G i, K i]` has compact closure if and only if
there exists a family of compact subsets `B i ⊆ G i` such that `B i = K i` for all but finitely
many `i` and `H ⊆ {x | ∀ i, x i ∈ B i}`. -/
@[to_additive add_isCompact_closure_iff /-- **Characterization of relatively compact subsets.**
Let `G i` be Hausdorff topological additive groups with reference subgroups `K i` that are compact
and open for all but finitely many `i`. A subset `H ⊆ Πʳ i, [G i, K i]` has compact closure if and
only if there exists a family of compact subsets `B i ⊆ G i` such that `B i = K i` for all but
finitely many `i` and `H ⊆ {x | ∀ i, x i ∈ B i}`. -/]
theorem isCompact_closure_iff [∀ i, T2Space (G i)]
    (K : ∀ i, Subgroup (G i))
    (hopen : ∀ᶠ i in cofinite, IsOpen (K i : Set (G i)))
    (hcomp : ∀ᶠ i in cofinite, IsCompact (K i : Set (G i)))
    (H : Set (Πʳ i, [G i, (K i : Set (G i))])) :
    IsCompact (closure H) ↔
      ∃ (B : ∀ i, Set (G i)), (∀ i, IsCompact (B i)) ∧
        (∀ᶠ i in cofinite, B i = (K i : Set (G i))) ∧
        H ⊆ {x : Πʳ i, [G i, (K i : Set (G i))] | ∀ i, x i ∈ B i} := by
  classical
  constructor
  · intro hHc
    -- Cover the compact set `closure H` by the open principal stages `Πʳ i, [G i, K i]_[𝓟 S]`,
    -- where `S` ranges over cofinite sets contained in `S₀ = {i | IsOpen (K i) ∧ IsCompact (K i)}`.
    let S₀ : Set ι := {i | IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))}
    have hS₀ : S₀ ∈ cofinite := hopen.and hcomp
    let U : Finset ι → Set (Πʳ i, [G i, (K i : Set (G i))]) := fun F ↦
      {x | ∀ i ∈ S₀, i ∉ F → x i ∈ K i}
    have hUopen (F : Finset ι) : IsOpen (U F) := by
      have hJ : (S₀ᶜ ∪ (F : Set ι)).Finite := (mem_cofinite.mp hS₀).union F.finite_toSet
      have hbox := isOpen_box_of_finite K hJ
        (fun j hj ↦ by
          have hjS₀ : j ∈ S₀ := by
            by_contra h
            exact hj (Or.inl h)
          exact hjS₀.1)
        (U := fun _ ↦ Set.univ) (fun _ _ ↦ isOpen_univ)
      convert hbox using 1
      ext x
      simp only [Set.mem_ofPred_eq, mem_union, mem_compl_iff, Finset.mem_coe, not_or, not_not,
        mem_univ, implies_true, true_and, U]
      exact ⟨fun h j hj ↦ h j hj.1 hj.2, fun h j hjS hjF ↦ h j ⟨hjS, hjF⟩⟩
    have hcover : closure H ⊆ ⋃ F : Finset ι, U F := by
      intro x _
      have hfin : {i : ι | x i ∉ K i}.Finite := mem_cofinite.mp x.2
      refine mem_iUnion.mpr ⟨hfin.toFinset, fun i _ hiF ↦ ?_⟩
      by_contra hxi
      exact hiF (hfin.mem_toFinset.mpr hxi)
    obtain ⟨ℱ, hℱ⟩ := hHc.elim_finite_subcover U hUopen hcover
    let F₀ : Finset ι := ℱ.biUnion id
    have hH_sub : closure H ⊆ U F₀ := by
      intro x hx
      obtain ⟨F, hFℱ, hxF⟩ := mem_iUnion₂.mp (hℱ hx)
      intro i hiS hiF₀
      exact hxF i hiS fun hiF ↦ hiF₀ (Finset.mem_biUnion.mpr ⟨F, hFℱ, hiF⟩)
    let J₁ : Set ι := S₀ᶜ ∪ (F₀ : Set ι)
    have hJ₁ : J₁.Finite := (mem_cofinite.mp hS₀).union F₀.finite_toSet
    let B : ∀ i, Set (G i) := fun i ↦
      if i ∈ J₁ then (fun x : Πʳ j, [G j, (K j : Set (G j))] ↦ x i) '' closure H
      else (K i : Set (G i))
    refine ⟨B, fun i ↦ ?_, ?_, fun x hx i ↦ ?_⟩
    · by_cases hi : i ∈ J₁
      · simp only [B, hi, ↓reduceIte]
        exact hHc.image (RestrictedProduct.continuous_eval i)
      · simp only [B, hi, ↓reduceIte]
        have hiS₀ : i ∈ S₀ := by
          by_contra h
          exact hi (Or.inl h)
        exact hiS₀.2
    · filter_upwards [hJ₁.compl_mem_cofinite] with i hi
      have hi' : i ∉ J₁ := hi
      simp [B, hi']
    · by_cases hi : i ∈ J₁
      · simp only [B, hi, ↓reduceIte]
        exact ⟨x, subset_closure hx, rfl⟩
      · simp only [B, hi, ↓reduceIte]
        have hiS₀ : i ∈ S₀ := by
          by_contra h
          exact hi (Or.inl h)
        have hiF₀ : i ∉ F₀ := fun h ↦ hi (Or.inr h)
        exact hH_sub (subset_closure hx) i hiS₀ hiF₀
  · rintro ⟨B, hBcomp, hBK, hHB⟩
    let S : Set ι := {i | B i = (K i : Set (G i))}
    have hS : cofinite ≤ 𝓟 S := le_principal_iff.mpr hBK
    let Q : Set (∀ i, G i) := Set.univ.pi B
    have hQcomp : IsCompact (((↑) : Πʳ i, [G i, (K i : Set (G i))]_[𝓟 S] → ∀ i, G i) ⁻¹' Q) := by
      refine isEmbedding_coe_of_principal.isCompact_preimage' (isCompact_univ_pi hBcomp) ?_
      rw [range_coe_principal]
      intro x hx i hiS
      have hxi : x i ∈ B i := hx i trivial
      rwa [show B i = (K i : Set (G i)) from hiS] at hxi
    let C : Set (Πʳ i, [G i, (K i : Set (G i))]) :=
      inclusion G (fun i ↦ (K i : Set (G i))) hS ''
        (((↑) : Πʳ i, [G i, (K i : Set (G i))]_[𝓟 S] → ∀ i, G i) ⁻¹' Q)
    have hCcomp : IsCompact C := hQcomp.image (continuous_inclusion hS)
    have hHC : H ⊆ C := by
      intro x hx
      have hxS : ∀ i ∈ S, x i ∈ K i := fun i hiS ↦ by
        have hxi := hHB hx i
        rwa [show B i = (K i : Set (G i)) from hiS] at hxi
      refine ⟨mk x (eventually_principal.mpr hxS), fun i _ ↦ hHB hx i, ?_⟩
      ext i
      rfl
    exact hCcomp.of_isClosed_subset isClosed_closure (hCcomp.isClosed.closure_subset_iff.mpr hHC)

end EventuallyOpen

end RestrictedProduct

/-! ## The adele ring of a number field -/

namespace NumberField

open IsDedekindDomain TauCeti.GlobalNumberFields

section InfiniteAdeleRealTensor

variable (F : Type*) [Field F] [NumberField F]

/-- The canonical `ℝ`-algebra structure on `InfiniteAdeleRing F = ∏_{v ∣ ∞} F_v`, given
componentwise by `NumberField.InfinitePlace.Completion.ofReal`. -/
noncomputable instance InfiniteAdeleRing.instAlgebraReal :
    Algebra ℝ (InfiniteAdeleRing F) :=
  (RingHom.pi fun v : InfinitePlace F ↦ InfinitePlace.Completion.ofReal v).toAlgebra

omit [NumberField F] in
@[simp]
theorem InfiniteAdeleRing.algebraMap_real_apply (r : ℝ) (v : InfinitePlace F) :
    algebraMap ℝ (InfiniteAdeleRing F) r v = InfinitePlace.Completion.ofReal v r :=
  rfl

/-- Scalar multiplication by `ℝ` on `InfiniteAdeleRing F` is continuous. -/
instance InfiniteAdeleRing.instContinuousSMulReal :
    ContinuousSMul ℝ (InfiniteAdeleRing F) :=
  continuousSMul_of_algebraMap ℝ (InfiniteAdeleRing F)
    (continuous_pi fun v ↦
      (InfinitePlace.Completion.continuous_ofReal v).congr fun _ ↦ rfl)

noncomputable section

private local instance (priority := 50) instAlgebraRatInfiniteAdeleRing :
    Algebra ℚ (InfiniteAdeleRing F) :=
  inferInstanceAs (Algebra ℚ ((v : InfinitePlace F) → v.Completion))

private local instance (priority := 50) instIsScalarTowerRatRealInfiniteAdeleRing :
    IsScalarTower ℚ ℝ (InfiniteAdeleRing F) :=
  IsScalarTower.of_algebraMap_eq fun q ↦ by
    funext v
    change algebraMap ℚ v.Completion q = InfinitePlace.Completion.ofReal v (algebraMap ℚ ℝ q)
    apply (InfinitePlace.Completion.extensionEmbedding v).injective
    rw [InfinitePlace.Completion.extensionEmbedding_ofReal]
    have h1 : algebraMap ℚ v.Completion q = (q : v.Completion) := by simp
    have h2 : algebraMap ℚ ℝ q = (q : ℝ) := by simp
    rw [h1, h2, map_ratCast, Complex.ofReal_ratCast]

/-- The canonical `ℝ`-algebra homomorphism `ℝ ⊗[ℚ] F →ₐ[ℝ] InfiniteAdeleRing F` sending
`r ⊗ x` to `r · ι_∞(x)`. -/
def InfiniteAdeleRing.realTensorHom :
    ℝ ⊗[ℚ] F →ₐ[ℝ] InfiniteAdeleRing F :=
  Algebra.TensorProduct.lift (Algebra.ofId ℝ (InfiniteAdeleRing F))
    { toRingHom := algebraMap F (InfiniteAdeleRing F)
      commutes' := fun q ↦ by
        funext v
        change algebraMap F v.Completion (algebraMap ℚ F q) = algebraMap ℚ v.Completion q
        rw [← IsScalarTower.algebraMap_apply ℚ F v.Completion] }
    fun _ _ ↦ .all _ _

@[simp]
theorem InfiniteAdeleRing.realTensorHom_tmul (r : ℝ) (x : F) :
    InfiniteAdeleRing.realTensorHom F (r ⊗ₜ[ℚ] x) =
      algebraMap ℝ (InfiniteAdeleRing F) r * algebraMap F (InfiniteAdeleRing F) x := by
  simp [InfiniteAdeleRing.realTensorHom]

section SemilocalBridge

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

/-- `InfiniteAdeleRing.realTensorHom F` is bijective: it coincides (up to identifying `ℝ` with
the completion of `ℚ` at its unique infinite place) with the archimedean semilocal equivalence
`TauCeti.GlobalNumberFields.infiniteSemilocalEquiv F Rat.infinitePlace`. -/
theorem InfiniteAdeleRing.realTensorHom_bijective :
    Function.Bijective (InfiniteAdeleRing.realTensorHom F) := by
  let v₀ : InfinitePlace ℚ := Rat.infinitePlace
  have hv₀ : v₀.IsReal := Rat.isReal_infinitePlace
  let eR : ℝ ≃+* v₀.Completion := (InfinitePlace.Completion.ringEquivRealOfIsReal hv₀).symm
  let eRAlg : ℝ ≃ₐ[ℚ] v₀.Completion :=
    { toRingEquiv := eR
      commutes' := fun q ↦ by
        apply (InfinitePlace.Completion.ringEquivRealOfIsReal hv₀).injective
        simp [eR] }
  let e1 : (ℝ ⊗[ℚ] F) ≃ₐ[ℚ] (v₀.Completion ⊗[ℚ] F) :=
    Algebra.TensorProduct.congr eRAlg (AlgEquiv.refl : F ≃ₐ[ℚ] F)
  have hlo (w : InfinitePlace F) : w.LiesOver v₀ :=
    ⟨by
      have hsub : w.comap (algebraMap ℚ F) = v₀ := Subsingleton.elim _ _
      exact congrArg Subtype.val hsub⟩
  let e2 : ((w : {w : InfinitePlace F // w.LiesOver v₀}) → w.1.Completion) ≃
      InfiniteAdeleRing F :=
    { toFun := fun f w ↦ f ⟨w, hlo w⟩
      invFun := fun f w ↦ f w.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcomp : ⇑(InfiniteAdeleRing.realTensorHom F) =
      ⇑e2 ∘ ⇑(TauCeti.GlobalNumberFields.infiniteSemilocalEquiv F v₀) ∘ ⇑e1 := by
    let e2Lin : ((w : {w : InfinitePlace F // w.LiesOver v₀}) → w.1.Completion) →ₗ[ℚ]
        InfiniteAdeleRing F :=
      { toFun := e2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hlin : (InfiniteAdeleRing.realTensorHom F).toLinearMap.restrictScalars ℚ =
        e2Lin.comp
          (((TauCeti.GlobalNumberFields.infiniteSemilocalEquiv F v₀).toLinearMap.restrictScalars ℚ)
            |>.comp e1.toLinearMap) := by
      apply TensorProduct.ext'
      intro r x
      funext w
      have he1 : e1 (r ⊗ₜ[ℚ] x) = eR r ⊗ₜ[ℚ] x := rfl
      change InfiniteAdeleRing.realTensorHom F (r ⊗ₜ[ℚ] x) w =
        TauCeti.GlobalNumberFields.infiniteSemilocalEquiv F v₀ (e1 (r ⊗ₜ[ℚ] x)) ⟨w, hlo w⟩
      rw [InfiniteAdeleRing.realTensorHom_tmul, he1,
        TauCeti.GlobalNumberFields.infiniteSemilocalEquiv_tmul]
      change InfinitePlace.Completion.ofReal w r * algebraMap F w.Completion x =
        algebraMap v₀.Completion w.Completion (eR r) * algebraMap F w.Completion x
      congr 1
      have _ : w.LiesOver v₀ := hlo w
      have hcomm : InfinitePlace.Completion.extensionEmbedding w
          (algebraMap v₀.Completion w.Completion (eR r)) = r := by
        have _ : ComplexEmbedding.LiesOver
            (InfinitePlace.Completion.extensionEmbedding w)
            (InfinitePlace.Completion.extensionEmbedding v₀) :=
          InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal w hv₀
        rw [InfinitePlace.Completion.liesOver_extensionEmbedding_apply (v := v₀) (w := w),
          ← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv₀,
          ← InfinitePlace.Completion.ringEquivRealOfIsReal_apply hv₀]
        simp [eR]
      exact ((InfinitePlace.Completion.eq_ofReal_iff w).mpr hcomm).symm
    exact funext fun t ↦ DFunLike.congr_fun hlin t
  rw [hcomp]
  exact e2.bijective.comp ((TauCeti.GlobalNumberFields.infiniteSemilocalEquiv F v₀).bijective.comp
    e1.bijective)

end SemilocalBridge

/-- **Topological `ℝ`-algebra isomorphism `ℝ ⊗[ℚ] F ≃A[ℝ] F∞`.**
When `ℝ ⊗[ℚ] F` is equipped with any Hausdorff `ℝ`-linear vector-space topology (in particular,
its `ℝ`-module topology induced by the Euclidean topology on `ℝ`), the canonical map
`r ⊗ x ↦ r · ι_∞(x)` is a continuous `ℝ`-algebra isomorphism onto `InfiniteAdeleRing F`. -/
def InfiniteAdeleRing.realTensorEquiv
    [TopologicalSpace (ℝ ⊗[ℚ] F)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] F)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] F)] [T2Space (ℝ ⊗[ℚ] F)] :
    (ℝ ⊗[ℚ] F) ≃A[ℝ] InfiniteAdeleRing F :=
  let e : (ℝ ⊗[ℚ] F) ≃ₐ[ℝ] InfiniteAdeleRing F :=
    AlgEquiv.ofBijective (InfiniteAdeleRing.realTensorHom F)
      (InfiniteAdeleRing.realTensorHom_bijective F)
  have _ : FiniteDimensional ℝ (InfiniteAdeleRing F) :=
    Module.Finite.equiv e.toLinearEquiv
  { toAlgEquiv := e
    continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }

@[simp]
theorem InfiniteAdeleRing.realTensorEquiv_tmul
    [TopologicalSpace (ℝ ⊗[ℚ] F)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] F)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] F)] [T2Space (ℝ ⊗[ℚ] F)] (r : ℝ) (x : F) :
    InfiniteAdeleRing.realTensorEquiv F (r ⊗ₜ[ℚ] x) =
      algebraMap ℝ (InfiniteAdeleRing F) r * algebraMap F (InfiniteAdeleRing F) x := by
  change InfiniteAdeleRing.realTensorHom F (r ⊗ₜ[ℚ] x) = _
  exact InfiniteAdeleRing.realTensorHom_tmul F r x

/-- **Uniqueness of the Hausdorff `ℝ`-linear topology on `ℝ ⊗[ℚ] F`.**
Any two Hausdorff topological `ℝ`-vector-space topologies on `ℝ ⊗[ℚ] F` coincide (and agree with
the `ℝ`-module topology induced by the Euclidean topology on `ℝ`). -/
theorem InfiniteAdeleRing.unique_topology_realTensor
    (t₁ t₂ : TopologicalSpace (ℝ ⊗[ℚ] F))
    (hg₁ : @IsTopologicalAddGroup (ℝ ⊗[ℚ] F) t₁ _)
    (hs₁ : @ContinuousSMul ℝ (ℝ ⊗[ℚ] F) _ _ t₁)
    (ht₁ : @T2Space (ℝ ⊗[ℚ] F) t₁)
    (hg₂ : @IsTopologicalAddGroup (ℝ ⊗[ℚ] F) t₂ _)
    (hs₂ : @ContinuousSMul ℝ (ℝ ⊗[ℚ] F) _ _ t₂)
    (ht₂ : @T2Space (ℝ ⊗[ℚ] F) t₂) : t₁ = t₂ := by
  have h1 : t₁ = moduleTopology ℝ (ℝ ⊗[ℚ] F) := by
    let _ : TopologicalSpace (ℝ ⊗[ℚ] F) := t₁
    have _ : IsModuleTopology ℝ (ℝ ⊗[ℚ] F) := isModuleTopologyOfFiniteDimensional
    exact eq_moduleTopology ℝ (ℝ ⊗[ℚ] F)
  have h2 : t₂ = moduleTopology ℝ (ℝ ⊗[ℚ] F) := by
    let _ : TopologicalSpace (ℝ ⊗[ℚ] F) := t₂
    have _ : IsModuleTopology ℝ (ℝ ⊗[ℚ] F) := isModuleTopologyOfFiniteDimensional
    exact eq_moduleTopology ℝ (ℝ ⊗[ℚ] F)
  exact h1.trans h2.symm

end

end InfiniteAdeleRealTensor

/-! ## The adele ring as a restricted product over all places -/

section AllPlacesAdele

variable (F : Type*) [Field F] [NumberField F]

/-- The topological space instance on the completion `v.Completion` at any place `v : Place F`. -/
noncomputable instance Place.instTopologicalSpaceCompletion (v : Place F) :
    TopologicalSpace v.Completion := by
  cases v <;> exact inferInstance

/-- Each completion `v.Completion` at a place `v : Place F` is a Hausdorff space. -/
instance Place.instT2SpaceCompletion (v : Place F) : T2Space v.Completion := by
  cases v <;> exact inferInstance

/-- Each completion `v.Completion` at a place `v : Place F` is a topological ring. -/
instance Place.instIsTopologicalRingCompletion (v : Place F) :
    IsTopologicalRing v.Completion := by
  cases v <;> exact inferInstance

/-- Each completion `v.Completion` at a place `v : Place F` is locally compact. -/
instance Place.instLocallyCompactSpaceCompletion (v : Place F) :
    LocallyCompactSpace v.Completion := by
  cases v with
  | inl v =>
    have _ : IsNonarchimedeanLocalField (v.adicCompletion F) := inferInstance
    exact inferInstance
  | inr w => exact inferInstance

/-- The reference subring `R_v ⊆ F_v` at a place `v : Place F`:
the valuation ring `𝒪_v` at a finite place `v`, and the full local field `F_v` at an
Archimedean place `v`. -/
noncomputable def Place.localIntegerSubring : (v : Place F) → Subring v.Completion
  | .inl v => (v.adicCompletionIntegers F).toSubring
  | .inr _ => ⊤

/-- The additive subgroup underlying `Place.localIntegerSubring F v`. -/
noncomputable def Place.localIntegerAddSubgroup (v : Place F) : AddSubgroup v.Completion :=
  (Place.localIntegerSubring F v).toAddSubgroup

theorem Place.isOpen_localIntegerSubring (v : Place F) :
    IsOpen (Place.localIntegerSubring F v : Set v.Completion) := by
  cases v with
  | inl v => exact Valued.isOpen_valuationSubring _
  | inr _ => exact isOpen_univ

theorem Place.isCompact_localIntegerSubring_of_finite (v : HeightOneSpectrum (𝓞 F)) :
    IsCompact (Place.localIntegerSubring F (.inl v) : Set (Place.Completion (.inl v))) := by
  have _ : IsNonarchimedeanLocalField (v.adicCompletion F) := inferInstance
  exact isCompact_iff_compactSpace.mpr
    (inferInstance : CompactSpace (v.adicCompletionIntegers F))

theorem Place.eventually_isCompact_localIntegerSubring :
    ∀ᶠ v : Place F in cofinite, IsCompact (Place.localIntegerSubring F v : Set v.Completion) := by
  have hfin : (Set.range (Sum.inr : InfinitePlace F → Place F)).Finite := Set.toFinite _
  filter_upwards [hfin.compl_mem_cofinite] with v hv
  cases v with
  | inl v => exact Place.isCompact_localIntegerSubring_of_finite F v
  | inr w => exact False.elim (hv ⟨w, rfl⟩)

/-- The restricted product of all completions `F_v` of a number field `F` with respect to the
local subrings `R_v` (`𝒪_v` at finite places, `F_v` at Archimedean places). -/
abbrev AdeleRestrictedProduct : Type _ :=
  Πʳ v : Place F, [v.Completion, (Place.localIntegerSubring F v : Set v.Completion)]

instance : Fact (∀ v : Place F, IsOpen (Place.localIntegerSubring F v : Set v.Completion)) :=
  ⟨Place.isOpen_localIntegerSubring F⟩

/-- `AdeleRestrictedProduct F` is a Hausdorff locally compact topological ring. -/
instance AdeleRestrictedProduct.instLocallyCompactSpace :
    LocallyCompactSpace (AdeleRestrictedProduct F) :=
  RestrictedProduct.locallyCompactSpace_of_addGroup _
    (Place.eventually_isCompact_localIntegerSubring F)

/-- The diagonal `F`-algebra structure on `AdeleRestrictedProduct F`, sending `ξ ∈ F` to the
family `(ι_v(ξ))_v`. -/
noncomputable instance AdeleRestrictedProduct.instAlgebra :
    Algebra F (AdeleRestrictedProduct F) :=
  let φ : F →+* AdeleRestrictedProduct F :=
    { toFun := fun ξ ↦
        ⟨fun v ↦ algebraMap F v.Completion ξ, by
          rw [← map_comap_inl_sup_map_comap_inr cofinite, eventually_sup, eventually_map,
            eventually_map, Sum.inl_injective.comap_cofinite_eq,
            Sum.inr_injective.comap_cofinite_eq]
          exact ⟨(algebraMap F (FiniteAdeleRing (𝓞 F) F) ξ).2, .of_forall fun _ ↦ trivial⟩⟩
      map_one' := by ext v; exact map_one (algebraMap F v.Completion)
      map_mul' := fun x y ↦ by ext v; exact map_mul (algebraMap F v.Completion) x y
      map_zero' := by ext v; exact map_zero (algebraMap F v.Completion)
      map_add' := fun x y ↦ by ext v; exact map_add (algebraMap F v.Completion) x y }
  φ.toAlgebra

@[simp]
theorem AdeleRestrictedProduct.algebraMap_apply (ξ : F) (v : Place F) :
    algebraMap F (AdeleRestrictedProduct F) ξ v = algebraMap F v.Completion ξ :=
  rfl

/-- **Equivalence between `𝔸[F] = F∞ × 𝔸ᶠ[F]` and the all-places restricted product.**
This is a continuous `F`-algebra (hence topological ring and topological additive group)
isomorphism identifying `NumberField.AdeleRing (𝓞 F) F` with `AdeleRestrictedProduct F`. -/
noncomputable def AdeleRing.equivRestrictedProduct :
    AdeleRing (𝓞 F) F ≃A[F] AdeleRestrictedProduct F :=
  let eSum := TauCeti.addRestrictedProductSum (G := Place.Completion (K := F))
    (Place.localIntegerSubring F)
    Sum.inl_injective.comap_cofinite_eq Sum.inr_injective.comap_cofinite_eq
  let eInf := TauCeti.addRestrictedProductOfFinite (G := fun w : InfinitePlace F ↦ w.Completion)
    (fun w ↦ (Place.localIntegerSubring F (.inr w)).toAddSubgroup)
  have hopen : ∀ v : Place F, IsOpen (Place.localIntegerSubring F v : Set v.Completion) :=
    Place.isOpen_localIntegerSubring F
  let toFun : AdeleRing (𝓞 F) F → AdeleRestrictedProduct F :=
    fun a ↦ eSum.symm (a.2, eInf.symm a.1)
  let invFun : AdeleRestrictedProduct F → AdeleRing (𝓞 F) F :=
    fun x ↦ (eInf (eSum x).2, (eSum x).1)
  { toFun := toFun
    invFun := invFun
    left_inv := fun a ↦ by
      apply Prod.ext
      · funext w
        change eInf (eSum (eSum.symm (a.2, eInf.symm a.1))).2 w = a.1 w
        rw [eSum.apply_symm_apply, eInf.apply_symm_apply]
      · apply RestrictedProduct.ext
        intro v
        change (eSum (eSum.symm (a.2, eInf.symm a.1))).1 v = a.2 v
        rw [eSum.apply_symm_apply]
        rfl
    right_inv := fun x ↦ by
      change eSum.symm ((eSum x).1, eInf.symm (eInf (eSum x).2)) = x
      rw [eInf.symm_apply_apply, Prod.mk.eta, eSum.symm_apply_apply]
    map_mul' := fun a b ↦ by
      apply RestrictedProduct.ext
      rintro (v | w)
      · change (eSum.symm ((a * b).2, eInf.symm (a * b).1)) (.inl v) =
          (eSum.symm (a.2, eInf.symm a.1)) (.inl v) * (eSum.symm (b.2, eInf.symm b.1)) (.inl v)
        simp only [eSum, TauCeti.addRestrictedProductSum_symm_apply_inl]
        rfl
      · change (eSum.symm ((a * b).2, eInf.symm (a * b).1)) (.inr w) =
          (eSum.symm (a.2, eInf.symm a.1)) (.inr w) * (eSum.symm (b.2, eInf.symm b.1)) (.inr w)
        simp only [eSum, eInf, TauCeti.addRestrictedProductSum_symm_apply_inr,
          TauCeti.addRestrictedProductOfFinite_symm_apply]
        rfl
    map_add' := fun a b ↦ by
      apply RestrictedProduct.ext
      rintro (v | w)
      · change (eSum.symm ((a + b).2, eInf.symm (a + b).1)) (.inl v) =
          (eSum.symm (a.2, eInf.symm a.1)) (.inl v) + (eSum.symm (b.2, eInf.symm b.1)) (.inl v)
        simp only [eSum, TauCeti.addRestrictedProductSum_symm_apply_inl]
        rfl
      · change (eSum.symm ((a + b).2, eInf.symm (a + b).1)) (.inr w) =
          (eSum.symm (a.2, eInf.symm a.1)) (.inr w) + (eSum.symm (b.2, eInf.symm b.1)) (.inr w)
        simp only [eSum, eInf, TauCeti.addRestrictedProductSum_symm_apply_inr,
          TauCeti.addRestrictedProductOfFinite_symm_apply]
        rfl
    commutes' := fun c ↦ by
      apply RestrictedProduct.ext
      rintro (v | w)
      · change (eSum.symm ((algebraMap F (AdeleRing (𝓞 F) F) c).2,
          eInf.symm (algebraMap F (AdeleRing (𝓞 F) F) c).1)) (.inl v) =
          algebraMap F (Place.Completion (.inl v)) c
        simp only [eSum, TauCeti.addRestrictedProductSum_symm_apply_inl]
        rfl
      · change (eSum.symm ((algebraMap F (AdeleRing (𝓞 F) F) c).2,
          eInf.symm (algebraMap F (AdeleRing (𝓞 F) F) c).1)) (.inr w) =
          algebraMap F w.Completion c
        simp only [eSum, eInf, TauCeti.addRestrictedProductSum_symm_apply_inr,
          TauCeti.addRestrictedProductOfFinite_symm_apply]
        rw [AdeleRing.algebraMap_fst_apply, InfinitePlace.Completion.algebraMap_apply_eq_coe]
    continuous_toFun :=
      (TauCeti.continuous_addRestrictedProductSum_symm (Place.localIntegerSubring F) hopen).comp
        (continuous_snd.prodMk
          ((TauCeti.continuous_addRestrictedProductOfFinite_symm _).comp continuous_fst))
    continuous_invFun :=
      let hSum := TauCeti.continuous_addRestrictedProductSum (Place.localIntegerSubring F)
        Sum.inl_injective.comap_cofinite_eq Sum.inr_injective.comap_cofinite_eq
      ((TauCeti.continuous_addRestrictedProductOfFinite _).comp
        (continuous_snd.comp hSum)).prodMk (continuous_fst.comp hSum) }

@[simp]
theorem AdeleRing.equivRestrictedProduct_apply_inl (a : AdeleRing (𝓞 F) F)
    (v : HeightOneSpectrum (𝓞 F)) :
    AdeleRing.equivRestrictedProduct F a (.inl v) = a.2 v := by
  change (TauCeti.addRestrictedProductSum (G := Place.Completion (K := F))
    (Place.localIntegerSubring F)
    Sum.inl_injective.comap_cofinite_eq Sum.inr_injective.comap_cofinite_eq).symm
      (a.2, (TauCeti.addRestrictedProductOfFinite
        (G := fun w : InfinitePlace F ↦ w.Completion)
        (fun w ↦ (Place.localIntegerSubring F (.inr w)).toAddSubgroup)).symm a.1) (.inl v) = a.2 v
  exact TauCeti.addRestrictedProductSum_symm_apply_inl _ _ _ _ v

@[simp]
theorem AdeleRing.equivRestrictedProduct_apply_inr (a : AdeleRing (𝓞 F) F)
    (w : InfinitePlace F) :
    AdeleRing.equivRestrictedProduct F a (.inr w) = a.1 w := by
  change (TauCeti.addRestrictedProductSum (G := Place.Completion (K := F))
    (Place.localIntegerSubring F)
    Sum.inl_injective.comap_cofinite_eq Sum.inr_injective.comap_cofinite_eq).symm
      (a.2, (TauCeti.addRestrictedProductOfFinite
        (G := fun w : InfinitePlace F ↦ w.Completion)
        (fun w ↦ (Place.localIntegerSubring F (.inr w)).toAddSubgroup)).symm a.1) (.inr w) = a.1 w
  rw [TauCeti.addRestrictedProductSum_symm_apply_inr,
    TauCeti.addRestrictedProductOfFinite_symm_apply]

@[simp]
theorem AdeleRing.equivRestrictedProduct_symm_fst (x : AdeleRestrictedProduct F)
    (w : InfinitePlace F) :
    ((AdeleRing.equivRestrictedProduct F).symm x).1 w = x (.inr w) := by
  change (TauCeti.addRestrictedProductOfFinite (G := fun w : InfinitePlace F ↦ w.Completion)
    (fun w ↦ (Place.localIntegerSubring F (.inr w)).toAddSubgroup))
      ((TauCeti.addRestrictedProductSum (G := Place.Completion (K := F))
        (Place.localIntegerSubring F)
        Sum.inl_injective.comap_cofinite_eq Sum.inr_injective.comap_cofinite_eq) x).2 w =
      x (.inr w)
  rw [TauCeti.addRestrictedProductOfFinite_apply, TauCeti.addRestrictedProductSum_apply_inr]

@[simp]
theorem AdeleRing.equivRestrictedProduct_symm_snd (x : AdeleRestrictedProduct F)
    (v : HeightOneSpectrum (𝓞 F)) :
    ((AdeleRing.equivRestrictedProduct F).symm x).2 v = x (.inl v) := by
  change ((TauCeti.addRestrictedProductSum (G := Place.Completion (K := F))
    (Place.localIntegerSubring F)
    Sum.inl_injective.comap_cofinite_eq Sum.inr_injective.comap_cofinite_eq) x).1 v = x (.inl v)
  exact TauCeti.addRestrictedProductSum_apply_inl _ _ _ x v

/-- **The diagonal embedding `ι : F → 𝔸_F`**, sending `ξ ∈ F` to the adele whose local component
at every place `v` is the completion image `ι_v(ξ)`. -/
noncomputable abbrev AdeleRing.diagonalEmbedding : F →+* AdeleRing (𝓞 F) F :=
  algebraMap F (AdeleRing (𝓞 F) F)

/-- The diagonal embedding `ι : F → 𝔸_F` is injective. -/
theorem AdeleRing.diagonalEmbedding_injective :
    Function.Injective (AdeleRing.diagonalEmbedding F) :=
  AdeleRing.algebraMap_injective (𝓞 F) F

/-- At every place `v`, the `v`-component of `ι(ξ)` under the all-places restricted product
identification is the local completion embedding `algebraMap F v.Completion ξ`. -/
@[simp]
theorem AdeleRing.equivRestrictedProduct_diagonalEmbedding (ξ : F) (v : Place F) :
    AdeleRing.equivRestrictedProduct F (AdeleRing.diagonalEmbedding F ξ) v =
      algebraMap F v.Completion ξ := by
  cases v with
  | inl v =>
    rw [AdeleRing.equivRestrictedProduct_apply_inl]
    rfl
  | inr w =>
    rw [AdeleRing.equivRestrictedProduct_apply_inr, AdeleRing.algebraMap_fst_apply,
      InfinitePlace.Completion.algebraMap_apply_eq_coe]

end AllPlacesAdele

end NumberField

/-! ## Examples -/

section Examples

/-- The rational adele ring `𝔸[ℚ]` is a Hausdorff locally compact topological ring, is
topologically isomorphic as a `ℚ`-algebra to the all-places restricted product over `Place ℚ`, and
`ℝ ⊗[ℚ] ℚ` (with the `ℝ`-module topology) is topologically isomorphic to `ℚ∞`. -/
example :
    T2Space (NumberField.AdeleRing (NumberField.RingOfIntegers ℚ) ℚ) ∧
    LocallyCompactSpace (NumberField.AdeleRing (NumberField.RingOfIntegers ℚ) ℚ) ∧
    IsTopologicalRing (NumberField.AdeleRing (NumberField.RingOfIntegers ℚ) ℚ) ∧
    Nonempty (NumberField.AdeleRing (NumberField.RingOfIntegers ℚ) ℚ ≃A[ℚ]
      NumberField.AdeleRestrictedProduct ℚ) ∧
    Nonempty (let _ : TopologicalSpace (ℝ ⊗[ℚ] ℚ) := moduleTopology ℝ (ℝ ⊗[ℚ] ℚ);
      (ℝ ⊗[ℚ] ℚ) ≃A[ℝ] NumberField.InfiniteAdeleRing ℚ) :=
  ⟨inferInstance, inferInstance, inferInstance, ⟨NumberField.AdeleRing.equivRestrictedProduct ℚ⟩,
    by
      let _ : TopologicalSpace (ℝ ⊗[ℚ] ℚ) := moduleTopology ℝ (ℝ ⊗[ℚ] ℚ)
      have _ : IsModuleTopology ℝ (ℝ ⊗[ℚ] ℚ) := ⟨rfl⟩
      have _ : IsTopologicalAddGroup (ℝ ⊗[ℚ] ℚ) :=
        { continuous_add := (IsModuleTopology.toContinuousAdd ℝ (ℝ ⊗[ℚ] ℚ)).1
          continuous_neg := IsModuleTopology.continuous_neg ℝ (ℝ ⊗[ℚ] ℚ) }
      have _ : ContinuousSMul ℝ (ℝ ⊗[ℚ] ℚ) := inferInstance
      have _ : T2Space (ℝ ⊗[ℚ] ℚ) :=
        T2Space.of_injective_continuous (NumberField.InfiniteAdeleRing.realTensorHom_bijective ℚ).1
          (IsModuleTopology.continuous_of_linearMap
            (NumberField.InfiniteAdeleRing.realTensorHom ℚ).toLinearMap)
      exact ⟨NumberField.InfiniteAdeleRing.realTensorEquiv ℚ⟩⟩

private abbrev witnessFamily : Unit ⊕ ℕ → Type
  | .inl _ => ℝ
  | .inr _ => ZMod 2

private local instance instTopologicalSpaceZMod2 : TopologicalSpace (ZMod 2) := ⊥

private local instance instDiscreteTopologyZMod2 : DiscreteTopology (ZMod 2) := ⟨rfl⟩

private instance instAddGroupWitnessFamily : ∀ i, AddGroup (witnessFamily i)
  | .inl _ => inferInstanceAs (AddGroup ℝ)
  | .inr _ => inferInstanceAs (AddGroup (ZMod 2))

private instance instTopologicalSpaceWitnessFamily : ∀ i, TopologicalSpace (witnessFamily i)
  | .inl _ => inferInstanceAs (TopologicalSpace ℝ)
  | .inr _ => inferInstanceAs (TopologicalSpace (ZMod 2))

private instance instIsTopologicalAddGroupWitnessFamily :
    ∀ i, IsTopologicalAddGroup (witnessFamily i)
  | .inl _ => inferInstanceAs (IsTopologicalAddGroup ℝ)
  | .inr _ => inferInstanceAs (IsTopologicalAddGroup (ZMod 2))

private instance instLocallyCompactSpaceWitnessFamily :
    ∀ i, LocallyCompactSpace (witnessFamily i)
  | .inl _ => inferInstanceAs (LocallyCompactSpace ℝ)
  | .inr _ => inferInstanceAs (LocallyCompactSpace (ZMod 2))

private instance instT2SpaceWitnessFamily : ∀ i, T2Space (witnessFamily i)
  | .inl _ => inferInstanceAs (T2Space ℝ)
  | .inr _ => inferInstanceAs (T2Space (ZMod 2))

private def witnessSubgroup : ∀ i : Unit ⊕ ℕ, AddSubgroup (witnessFamily i)
  | .inl _ => ⊥
  | .inr _ => ⊤

/-- Example of a restricted product with non-open trivial reference subgroup on a finite set `I₀`
and compact open reference subgroups on `I₁`: the restricted product of `ℝ` (at `I₀ = Unit`, with
`K = ⊥`) and copies of `ZMod 2` (at `I₁ = ℕ`, with `K = ⊤`) is a Hausdorff locally compact
topological additive group. -/
example :
    IsTopologicalAddGroup
      (Πʳ i : Unit ⊕ ℕ, [witnessFamily i, (witnessSubgroup i : Set (witnessFamily i))]) ∧
    LocallyCompactSpace
      (Πʳ i : Unit ⊕ ℕ, [witnessFamily i, (witnessSubgroup i : Set (witnessFamily i))]) ∧
    T2Space
      (Πʳ i : Unit ⊕ ℕ, [witnessFamily i, (witnessSubgroup i : Set (witnessFamily i))]) := by
  have hopen :
      ∀ᶠ i : Unit ⊕ ℕ in cofinite, IsOpen (witnessSubgroup i : Set (witnessFamily i)) := by
    filter_upwards [(Set.finite_singleton (Sum.inl ())).compl_mem_cofinite] with i hi
    cases i with
    | inl u => exact False.elim (hi (by cases u; rfl))
    | inr n => exact isOpen_univ
  have hcomp :
      ∀ᶠ i : Unit ⊕ ℕ in cofinite, IsCompact (witnessSubgroup i : Set (witnessFamily i)) := by
    filter_upwards [(Set.finite_singleton (Sum.inl ())).compl_mem_cofinite] with i hi
    cases i with
    | inl u => exact False.elim (hi (by cases u; rfl))
    | inr n => exact isCompact_univ
  exact ⟨RestrictedProduct.isTopologicalAddGroup_of_eventually_isOpen witnessSubgroup hopen,
    RestrictedProduct.add_locallyCompactSpace_of_eventually_compact_open
      witnessSubgroup hopen hcomp,
    RestrictedProduct.instT2Space⟩

end Examples
