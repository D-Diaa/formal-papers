/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.Operations
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology

import Mathlib.LinearAlgebra.Countable
import Mathlib.Topology.Separation.Regular
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact

/-!
# $D$-, $D'$-, and $D''$-Sequences on Locally Profinite and Adelic Groups

This module constructs open symmetric $D$-, $D'$-, and $D''$-sequences on locally profinite
topological groups and their concrete arithmetic instances:

1. **Antitone sequences of compact open subgroups**: any antitone sequence of compact open
   subgroups forms an open symmetric $D$-sequence (with doubling constant $2$) for every Haar
   measure, and a $D'$- and $D''$-sequence (with $V_k = U_k$, ratio constant $1$) whenever it
   forms a neighborhood basis of the identity.
2. **First-countable locally profinite groups**: we prove van Dantzig's theorem (every identity
   neighborhood in a locally compact Hausdorff totally disconnected group contains a compact open
   subgroup) in both multiplicative and additive forms, extract an antitone neighborhood basis of
   compact open subgroups under first countability, and deduce the existence of open symmetric
   $D'$- and $D''$-sequences.
3. **Discrete groups**: the constant sequence $\{1\}$ (or $\{0\}$) gives an open symmetric $D'$-
   and $D''$-sequence for any Haar measure.
4. **Nonarchimedean local fields, finite adeles, and finite ideles of number fields**: we establish
   second countability and total disconnectedness of `FiniteAdeleRing (𝓞 K) K` and
   `(FiniteAdeleRing (𝓞 K) K)ˣ`, and deduce the existence of open symmetric $D'$- and
   $D''$-sequences on nonarchimedean local fields $K$ and $K^\times$, on finite adele rings, on
   finite idele groups, and on $S$-integral finite idele groups
   `IsDedekindDomain.FiniteAdeleRing.sIntegralUnits (𝓞 K) K S`.

## Main declarations

- `MeasureTheory.isDSequence_of_compact_openSubgroup` (`isAddDSequence_of_compact_openAddSubgroup`)
- `MeasureTheory.isDPrimeSequence_of_compact_openSubgroup_basis`
  (`isAddDPrimeSequence_of_compact_openAddSubgroup_basis`)
- `MeasureTheory.isDDoublePrimeSequence_of_compact_openSubgroup_basis`
  (`isAddDDoublePrimeSequence_of_compact_openAddSubgroup_basis`)
- `MeasureTheory.exists_compact_openSubgroup_subset_nhds_one`
  (`exists_compact_openAddSubgroup_subset_nhds_zero`)
- `MeasureTheory.exists_antitone_compact_openSubgroup_basis`
  (`exists_antitone_compact_openAddSubgroup_basis`)
- `MeasureTheory.exists_open_symmetric_isDPrimeSequence_of_totallyDisconnected`
  (`exists_open_symmetric_isAddDPrimeSequence_of_totallyDisconnected`)
- `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_of_totallyDisconnected`
  (`exists_open_symmetric_isAddDDoublePrimeSequence_of_totallyDisconnected`)
- `MeasureTheory.isDPrimeSequence_singleton_one` (`isAddDPrimeSequence_singleton_zero`)
- `MeasureTheory.isDDoublePrimeSequence_singleton_one` (`isAddDDoublePrimeSequence_singleton_zero`)
- `MeasureTheory.exists_open_symmetric_isDPrimeSequence_discrete`
  (`exists_open_symmetric_isAddDPrimeSequence_discrete`)
- `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_discrete`
  (`exists_open_symmetric_isAddDDoublePrimeSequence_discrete`)
- `MeasureTheory.exists_open_symmetric_isAddDPrimeSequence_nonarchimedeanLocalField`,
  `MeasureTheory.exists_open_symmetric_isAddDDoublePrimeSequence_nonarchimedeanLocalField`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_nonarchimedeanLocalField_units`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_nonarchimedeanLocalField_units`
- `MeasureTheory.secondCountableTopology_finiteAdeleRing`,
  `MeasureTheory.totallyDisconnectedSpace_finiteAdeleRing`,
  `MeasureTheory.secondCountableTopology_finiteIdeleGroup`,
  `MeasureTheory.totallyDisconnectedSpace_finiteIdeleGroup`
- `MeasureTheory.exists_open_symmetric_isAddDPrimeSequence_finiteAdeleRing`,
  `MeasureTheory.exists_open_symmetric_isAddDDoublePrimeSequence_finiteAdeleRing`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_finiteIdeleGroup`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_finiteIdeleGroup`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_sIntegralUnits`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_sIntegralUnits`

## References

- E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis I & II*, Springer, 1979 / 1970.
- D. van Dantzig, *Studien over topologische algebra*, 1931.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise NumberField

namespace MeasureTheory

/-! ### Antitone sequences of compact open subgroups -/

section CompactOpenSubgroups

variable {G : Type*} [Group G] [TopologicalSpace G]

@[to_additive]
private lemma openSubgroup_mul_inv_eq (K : OpenSubgroup G) :
    (K : Set G) * (K : Set G)⁻¹ = (K : Set G) := by
  ext x
  simp only [Set.mem_mul, Set.mem_inv, SetLike.mem_coe]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact K.mul_mem ha (by simpa using K.inv_mem hb)
  · intro hx
    exact ⟨x, hx, 1, by simp, mul_one x⟩

@[to_additive]
private lemma openSubgroup_inv_eq (K : OpenSubgroup G) : (K : Set G)⁻¹ = (K : Set G) := by
  ext x
  simp only [Set.mem_inv, SetLike.mem_coe, inv_mem_iff]

variable [MeasurableSpace G] [OpensMeasurableSpace G]

/-- An antitone sequence of compact open subgroups of a topological group forms a $D$-sequence
for every Haar measure $\mu$ (with doubling constant $2$). -/
@[to_additive
/-- An antitone sequence of compact open additive subgroups of a topological additive group forms
an additive $D$-sequence for every additive Haar measure $\mu$ (with doubling constant $2$). -/]
theorem isDSequence_of_compact_openSubgroup {μ : Measure G} [μ.IsHaarMeasure]
    {K : ℕ → OpenSubgroup G} (hanti : Antitone K) (hcomp : ∀ k, IsCompact (K k : Set G)) :
    IsDSequence μ (fun k ↦ (K k : Set G)) := by
  refine ⟨fun k ↦ (K k).one_mem,
    fun k ↦ (K k).isOpen.measurableSet.nullMeasurableSet,
    fun k ↦ (K k).isOpen.measure_pos μ ⟨1, (K k).one_mem⟩,
    fun k ↦ (hcomp k).measure_lt_top,
    fun _ _ h ↦ hanti h,
    ⟨2, by norm_num, fun k ↦ ?_⟩⟩
  rw [openSubgroup_mul_inv_eq]
  have hpos : 0 < μ (K k : Set G) := (K k).isOpen.measure_pos μ ⟨1, (K k).one_mem⟩
  have htop : μ (K k : Set G) < ⊤ := (hcomp k).measure_lt_top
  calc
    μ (K k : Set G) = (1 : ℝ≥0∞) * μ (K k : Set G) := (one_mul _).symm
    _ < ((2 : ℝ≥0) : ℝ≥0∞) * μ (K k : Set G) :=
      ENNReal.mul_lt_mul_left hpos.ne' htop.ne (by norm_num)

/-- An antitone sequence of compact open subgroups forming a neighborhood basis at $1$ is a
$D'$-sequence for every Haar measure $\mu$. -/
@[to_additive
/-- An antitone sequence of compact open additive subgroups forming a neighborhood basis at $0$ is
an additive $D'$-sequence for every additive Haar measure $\mu$. -/]
theorem isDPrimeSequence_of_compact_openSubgroup_basis {μ : Measure G} [μ.IsHaarMeasure]
    {K : ℕ → OpenSubgroup G} (hanti : Antitone K) (hcomp : ∀ k, IsCompact (K k : Set G))
    (hbasis : ∀ V ∈ 𝓝 (1 : G), ∃ k, (K k : Set G) ⊆ V) :
    IsDPrimeSequence μ (fun k ↦ (K k : Set G)) :=
  ⟨isDSequence_of_compact_openSubgroup hanti hcomp, hbasis⟩

/-- An antitone sequence of compact open subgroups forming a neighborhood basis at $1$ is a
self-paired $D''$-sequence (with $V_k = U_k$ and ratio constant $1$) for every Haar measure
$\mu$. -/
@[to_additive
/-- An antitone sequence of compact open additive subgroups forming a neighborhood basis at $0$ is
a self-paired additive $D''$-sequence (with $V_k = U_k$ and ratio constant $1$) for every additive
Haar measure $\mu$. -/]
theorem isDDoublePrimeSequence_of_compact_openSubgroup_basis {μ : Measure G} [μ.IsHaarMeasure]
    {K : ℕ → OpenSubgroup G} (hanti : Antitone K) (hcomp : ∀ k, IsCompact (K k : Set G))
    (hbasis : ∀ V ∈ 𝓝 (1 : G), ∃ k, (K k : Set G) ⊆ V) :
    IsDDoublePrimeSequence μ (fun k ↦ (K k : Set G)) (fun k ↦ (K k : Set G)) := by
  refine ⟨isDPrimeSequence_of_compact_openSubgroup_basis hanti hcomp hbasis,
    fun k ↦ (K k).isOpen.measurableSet.nullMeasurableSet,
    fun k ↦ by rw [openSubgroup_mul_inv_eq],
    ⟨1, by norm_num, fun k ↦ by simp⟩⟩

end CompactOpenSubgroups

/-! ### Van Dantzig's theorem and first-countable locally profinite groups -/

section LocallyProfinite

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Van Dantzig's theorem**: in a locally compact Hausdorff totally disconnected topological
group, every neighborhood of $1$ contains a compact open subgroup. -/
@[to_additive
/-- **Van Dantzig's theorem (additive)**: in a locally compact Hausdorff totally disconnected
topological additive group, every neighborhood of $0$ contains a compact open additive
subgroup. -/]
theorem exists_compact_openSubgroup_subset_nhds_one [LocallyCompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ (K : Set G) ⊆ U := by
  obtain ⟨O, hOU, hOopen, h1O⟩ := mem_nhds_iff.mp hU
  obtain ⟨L, hLcomp, h1intL, hLO⟩ := exists_compact_subset hOopen h1O
  have hclopen := (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mp
    (inferInstance : ZeroDimensionalSpace G)).exists_subset_of_mem_open h1intL isOpen_interior
  obtain ⟨V, hVclopen, h1V, hVintL⟩ := hclopen
  have hVL : V ⊆ L := hVintL.trans interior_subset
  have hVcomp : IsCompact V := hLcomp.of_isClosed_subset hVclopen.isClosed hVL
  have hVopen : IsOpen V := hVclopen.isOpen
  have hmul_open : IsOpen ((fun p : G × G ↦ p.1 * p.2) ⁻¹' V) :=
    hVopen.preimage continuous_mul
  have hprod_sub : ({(1 : G)} : Set G) ×ˢ V ⊆ (fun p : G × G ↦ p.1 * p.2) ⁻¹' V := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only [Set.mem_singleton_iff] at ha
    simpa [ha] using hb
  obtain ⟨N, M, hNopen, _, h1N, hVM, hNMsub⟩ :=
    generalized_tube_lemma isCompact_singleton hVcomp hmul_open hprod_sub
  let W : Set G := {g : G | ∀ x ∈ V, g * x ∈ V}
  have h1W : (1 : G) ∈ W := fun x hx ↦ by simpa using hx
  have hNW : N ⊆ W := fun g hg x hx ↦ hNMsub (Set.mk_mem_prod hg (hVM hx))
  have hWV : W ⊆ V := fun g hg ↦ by simpa using hg 1 h1V
  have hWmul : ∀ {a b : G}, a ∈ W → b ∈ W → a * b ∈ W := fun ha hb x hx ↦ by
    rw [mul_assoc]
    exact ha _ (hb x hx)
  let H : Subgroup G :=
    { carrier := W ∩ W⁻¹
      one_mem' := ⟨h1W, by simpa [Set.mem_inv] using h1W⟩
      mul_mem' := fun {a b} ha hb ↦
        ⟨hWmul ha.1 hb.1, by
          simp only [Set.mem_inv, mul_inv_rev] at ha hb ⊢
          exact hWmul hb.2 ha.2⟩
      inv_mem' := fun {a} ha ↦
        ⟨by simpa [Set.mem_inv] using ha.2, by simpa [Set.mem_inv] using ha.1⟩ }
  have hNsymm_sub : N ∩ N⁻¹ ⊆ (H : Set G) := fun g ⟨hg1, hg2⟩ ↦
    ⟨hNW hg1, hNW (Set.mem_inv.mp hg2)⟩
  have h1N' : (1 : G) ∈ N := h1N (Set.mem_singleton (1 : G))
  have hHnhds : (H : Set G) ∈ 𝓝 (1 : G) := by
    refine Filter.mem_of_superset ?_ hNsymm_sub
    exact (hNopen.inter hNopen.inv).mem_nhds
      ⟨h1N', by simpa [Set.mem_inv] using h1N'⟩
  have hHopen : IsOpen (H : Set G) := Subgroup.isOpen_of_mem_nhds H hHnhds
  let K : OpenSubgroup G := ⟨H, hHopen⟩
  have hKV : (K : Set G) ⊆ V := fun g hg ↦ hWV hg.1
  exact ⟨K, hVcomp.of_isClosed_subset K.isClosed hKV, hKV.trans (hVL.trans (hLO.trans hOU))⟩

/-- A first-countable locally compact Hausdorff totally disconnected topological group admits an
antitone neighborhood basis at $1$ consisting of compact open subgroups. -/
@[to_additive
/-- A first-countable locally compact Hausdorff totally disconnected topological additive group
admits an antitone neighborhood basis at $0$ consisting of compact open additive subgroups. -/]
theorem exists_antitone_compact_openSubgroup_basis [LocallyCompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [FirstCountableTopology G] :
    ∃ K : ℕ → OpenSubgroup G, Antitone K ∧ (∀ k, IsCompact (K k : Set G)) ∧
      ∀ V ∈ 𝓝 (1 : G), ∃ k, (K k : Set G) ⊆ V := by
  obtain ⟨B, hB⟩ := (𝓝 (1 : G)).exists_antitone_basis
  have hex : ∀ n : ℕ, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ (L : Set G) ⊆ B n :=
    fun n ↦ exists_compact_openSubgroup_subset_nhds_one (hB.mem n)
  choose L hLcomp hLB using hex
  let K : ℕ → OpenSubgroup G := fun n ↦
    OpenSubgroup.iInfOfFinite (fun i : Fin (n + 1) ↦ L i)
  have hKanti : Antitone K := by
    intro m n hmn x hx
    rw [← OpenSubgroup.mem_toSubgroup] at hx ⊢
    change x ∈ ⨅ i : Fin (n + 1), (L i : Subgroup G) at hx
    change x ∈ ⨅ i : Fin (m + 1), (L i : Subgroup G)
    rw [Subgroup.mem_iInf] at hx ⊢
    intro i
    exact hx ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hmn)⟩
  have hK_le_L : ∀ n, K n ≤ L n := fun n ↦
    OpenSubgroup.iInfOfFinite_le (fun i : Fin (n + 1) ↦ L i) (Fin.last n)
  have hKcomp : ∀ n, IsCompact (K n : Set G) := fun n ↦
    (hLcomp n).of_isClosed_subset (K n).isClosed (SetLike.coe_subset_coe.mpr (hK_le_L n))
  refine ⟨K, hKanti, hKcomp, fun V hV ↦ ?_⟩
  obtain ⟨n, -, hn⟩ := hB.toHasBasis.mem_iff.mp hV
  exact ⟨n, (SetLike.coe_subset_coe.mpr (hK_le_L n)).trans ((hLB n).trans hn)⟩

/-- Every first-countable locally compact Hausdorff totally disconnected group equipped with a
Haar measure admits an open symmetric $D'$-sequence. -/
@[to_additive exists_open_symmetric_isAddDPrimeSequence_of_totallyDisconnected
/-- Every first-countable locally compact Hausdorff totally disconnected additive group equipped
with an additive Haar measure admits an open symmetric additive $D'$-sequence. -/]
theorem exists_open_symmetric_isDPrimeSequence_of_totallyDisconnected
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [FirstCountableTopology G]
    [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set G, IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k := by
  obtain ⟨K, hanti, hcomp, hbasis⟩ := exists_antitone_compact_openSubgroup_basis (G := G)
  exact ⟨fun k ↦ (K k : Set G),
    isDPrimeSequence_of_compact_openSubgroup_basis hanti hcomp hbasis,
    fun k ↦ (K k).isOpen,
    fun k ↦ openSubgroup_inv_eq (K k)⟩

/-- Every first-countable locally compact Hausdorff totally disconnected group equipped with a
Haar measure admits an open symmetric $D''$-sequence whose auxiliary sets contain $1$. -/
@[to_additive exists_open_symmetric_isAddDDoublePrimeSequence_of_totallyDisconnected
/-- Every first-countable locally compact Hausdorff totally disconnected additive group equipped
with an additive Haar measure admits an open symmetric additive $D''$-sequence whose auxiliary
sets contain $0$. -/]
theorem exists_open_symmetric_isDDoublePrimeSequence_of_totallyDisconnected
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [FirstCountableTopology G]
    [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set G, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G) ∈ V k := by
  obtain ⟨K, hanti, hcomp, hbasis⟩ := exists_antitone_compact_openSubgroup_basis (G := G)
  exact ⟨fun k ↦ (K k : Set G), fun k ↦ (K k : Set G),
    isDDoublePrimeSequence_of_compact_openSubgroup_basis hanti hcomp hbasis,
    fun k ↦ (K k).isOpen, fun k ↦ openSubgroup_inv_eq (K k),
    fun k ↦ (K k).isOpen, fun k ↦ openSubgroup_inv_eq (K k),
    fun k ↦ (K k).one_mem⟩

end LocallyProfinite

/-! ### Discrete groups -/

section DiscreteGroups

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [OpensMeasurableSpace G]

/-- In a discrete group, the constant sequence $\{1\}$ is a $D'$-sequence for every Haar
measure. -/
@[to_additive
/-- In a discrete additive group, the constant sequence $\{0\}$ is an additive $D'$-sequence for
every additive Haar measure. -/]
theorem isDPrimeSequence_singleton_one (μ : Measure G) [μ.IsHaarMeasure] :
    IsDPrimeSequence μ (fun _ : ℕ ↦ ({(1 : G)} : Set G)) := by
  let K : OpenSubgroup G := ⟨⊥, isOpen_discrete _⟩
  have hcoe : (K : Set G) = {(1 : G)} := rfl
  have h := isDPrimeSequence_of_compact_openSubgroup_basis (μ := μ)
    (K := fun _ : ℕ ↦ K) antitone_const (fun _ ↦ by rw [hcoe]; exact isCompact_singleton)
    (fun V hV ↦ ⟨0, by rw [hcoe]; exact Set.singleton_subset_iff.mpr (mem_of_mem_nhds hV)⟩)
  simpa [hcoe] using h

/-- In a discrete group, the constant pair $(\{1\}, \{1\})$ is a $D''$-sequence for every Haar
measure. -/
@[to_additive
/-- In a discrete additive group, the constant pair $(\{0\}, \{0\})$ is an additive
$D''$-sequence for every additive Haar measure. -/]
theorem isDDoublePrimeSequence_singleton_one (μ : Measure G) [μ.IsHaarMeasure] :
    IsDDoublePrimeSequence μ (fun _ : ℕ ↦ ({(1 : G)} : Set G))
      (fun _ : ℕ ↦ ({(1 : G)} : Set G)) := by
  let K : OpenSubgroup G := ⟨⊥, isOpen_discrete _⟩
  have hcoe : (K : Set G) = {(1 : G)} := rfl
  have h := isDDoublePrimeSequence_of_compact_openSubgroup_basis (μ := μ)
    (K := fun _ : ℕ ↦ K) antitone_const (fun _ ↦ by rw [hcoe]; exact isCompact_singleton)
    (fun V hV ↦ ⟨0, by rw [hcoe]; exact Set.singleton_subset_iff.mpr (mem_of_mem_nhds hV)⟩)
  simpa [hcoe] using h

/-- Every discrete group equipped with a Haar measure admits an open symmetric $D'$-sequence. -/
@[to_additive exists_open_symmetric_isAddDPrimeSequence_discrete
/-- Every discrete additive group equipped with an additive Haar measure admits an open symmetric
additive $D'$-sequence. -/]
theorem exists_open_symmetric_isDPrimeSequence_discrete (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set G, IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  ⟨fun _ ↦ {(1 : G)}, isDPrimeSequence_singleton_one μ,
    fun _ ↦ isOpen_discrete _, fun _ ↦ by simp⟩

/-- Every discrete group equipped with a Haar measure admits an open symmetric $D''$-sequence
whose auxiliary sets contain $1$. -/
@[to_additive exists_open_symmetric_isAddDDoublePrimeSequence_discrete
/-- Every discrete additive group equipped with an additive Haar measure admits an open symmetric
additive $D''$-sequence whose auxiliary sets contain $0$. -/]
theorem exists_open_symmetric_isDDoublePrimeSequence_discrete (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set G, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G) ∈ V k :=
  ⟨fun _ ↦ {(1 : G)}, fun _ ↦ {(1 : G)}, isDDoublePrimeSequence_singleton_one μ,
    fun _ ↦ isOpen_discrete _, fun _ ↦ by simp,
    fun _ ↦ isOpen_discrete _, fun _ ↦ by simp,
    fun _ ↦ Set.mem_singleton (1 : G)⟩

end DiscreteGroups

/-! ### Helper lemmas for units and open subgroups -/

section TopologyHelpers

private lemma secondCountableTopology_units {M : Type*} [Monoid M] [TopologicalSpace M]
    [SecondCountableTopology M] : SecondCountableTopology Mˣ := by
  have _ : SecondCountableTopology Mᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

private lemma totallyDisconnectedSpace_units {M : Type*} [Monoid M] [TopologicalSpace M]
    [TotallyDisconnectedSpace M] : TotallyDisconnectedSpace Mˣ := by
  have _ : TotallyDisconnectedSpace Mᵐᵒᵖ := MulOpposite.opHomeomorph.totallyDisconnectedSpace
  exact ⟨Units.isEmbedding_embedProduct.isTotallyDisconnected
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

@[to_additive]
private lemma totallyDisconnectedSpace_of_openSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : OpenSubgroup G) [TotallyDisconnectedSpace H] :
    TotallyDisconnectedSpace G := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨mem_connectedComponent, fun y hy ↦ ?_⟩
  have hsub : connectedComponent (1 : G) ⊆ (H : Set G) :=
    IsClopen.connectedComponent_subset H.isClopen H.one_mem
  have hpre : IsPreconnected (((↑) : H → G) ⁻¹' connectedComponent (1 : G)) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have himg : ((↑) : H → G) '' (((↑) : H → G) ⁻¹' connectedComponent (1 : G)) =
        connectedComponent (1 : G) := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨a, ha, haz⟩ ↦ haz ▸ ha, fun hz ↦ ⟨⟨z, hsub hz⟩, hz, rfl⟩⟩
    exact himg.symm ▸ isPreconnected_connectedComponent
  have hsub_single : (((↑) : H → G) ⁻¹' connectedComponent (1 : G)).Subsingleton :=
    isTotallyDisconnected_of_totallyDisconnectedSpace _ _ (Set.subset_univ _) hpre
  have h1 : (1 : H) ∈ ((↑) : H → G) ⁻¹' connectedComponent (1 : G) := mem_connectedComponent
  have hy' : (⟨y, hsub hy⟩ : H) ∈ ((↑) : H → G) ⁻¹' connectedComponent (1 : G) := hy
  exact congrArg Subtype.val (hsub_single hy' h1)

@[to_additive]
private lemma secondCountableTopology_of_openSubgroup_of_countable_quotient {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : OpenSubgroup G)
    [SecondCountableTopology H] [Countable (G ⧸ H.toSubgroup)] :
    SecondCountableTopology G := by
  have hrep : ∀ q : G ⧸ H.toSubgroup, ∃ g : G, (g : G ⧸ H.toSubgroup) = q :=
    QuotientGroup.mk_surjective
  choose r hr using hrep
  let U : (G ⧸ H.toSubgroup) → Set G := fun q ↦ r q • (H : Set G)
  have hUopen : ∀ q, IsOpen (U q) := fun q ↦ H.isOpen.smul (r q)
  have hUcover : ⋃ q, U q = Set.univ := by
    refine Set.eq_univ_of_forall fun g ↦ Set.mem_iUnion.mpr ⟨(g : G ⧸ H.toSubgroup), ?_⟩
    have hmem : (r (g : G ⧸ H.toSubgroup))⁻¹ * g ∈ H := by
      exact QuotientGroup.eq.mp (hr (g : G ⧸ H.toSubgroup))
    exact ⟨(r (g : G ⧸ H.toSubgroup))⁻¹ * g, hmem, by simp⟩
  have hUsc : ∀ q, SecondCountableTopology (U q) := fun q ↦ by
    let e : H ≃ₜ U q :=
      { toFun := fun x ↦ ⟨r q * (x : G), ⟨(x : G), x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨(r q)⁻¹ * (y : G), by
          obtain ⟨h, hh, hy⟩ := y.2
          simpa [← hy] using hh⟩
        left_inv := fun x ↦ by ext; simp
        right_inv := fun y ↦ by ext; simp
        continuous_toFun :=
          Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
        continuous_invFun :=
          Continuous.subtype_mk (continuous_const.mul continuous_subtype_val)
            (fun y ↦ by
              obtain ⟨h, hh, hy⟩ := y.2
              simpa [← hy] using hh) }
    exact e.symm.isEmbedding.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover hUopen hUcover

end TopologyHelpers

/-! ### Nonarchimedean local fields -/

section NonarchimedeanLocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Every nonarchimedean local field equipped with an additive Haar measure admits an open
symmetric additive $D'$-sequence. -/
theorem exists_open_symmetric_isAddDPrimeSequence_nonarchimedeanLocalField
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ : Measure K) [μ.IsAddHaarMeasure] :
    ∃ U : ℕ → Set K, IsAddDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, -U k = U k :=
  exists_open_symmetric_isAddDPrimeSequence_of_totallyDisconnected μ

/-- Every nonarchimedean local field equipped with an additive Haar measure admits an open
symmetric additive $D''$-sequence whose auxiliary sets contain $0$. -/
theorem exists_open_symmetric_isAddDDoublePrimeSequence_nonarchimedeanLocalField
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ : Measure K) [μ.IsAddHaarMeasure] :
    ∃ U V : ℕ → Set K, IsAddDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, -U k = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, -V k = V k) ∧ ∀ k, (0 : K) ∈ V k :=
  exists_open_symmetric_isAddDDoublePrimeSequence_of_totallyDisconnected μ

/-- The multiplicative group $K^\times$ of a nonarchimedean local field equipped with a Haar
measure admits an open symmetric $D'$-sequence. -/
theorem exists_open_symmetric_isDPrimeSequence_nonarchimedeanLocalField_units
    [MeasurableSpace Kˣ] [OpensMeasurableSpace Kˣ] (μ : Measure Kˣ) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set Kˣ, IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k := by
  have _ : SecondCountableTopology Kˣ := secondCountableTopology_units
  have _ : TotallyDisconnectedSpace Kˣ := totallyDisconnectedSpace_units
  exact exists_open_symmetric_isDPrimeSequence_of_totallyDisconnected μ

/-- The multiplicative group $K^\times$ of a nonarchimedean local field equipped with a Haar
measure admits an open symmetric $D''$-sequence whose auxiliary sets contain $1$. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_nonarchimedeanLocalField_units
    [MeasurableSpace Kˣ] [OpensMeasurableSpace Kˣ] (μ : Measure Kˣ) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set Kˣ, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : Kˣ) ∈ V k := by
  have _ : SecondCountableTopology Kˣ := secondCountableTopology_units
  have _ : TotallyDisconnectedSpace Kˣ := totallyDisconnectedSpace_units
  exact exists_open_symmetric_isDDoublePrimeSequence_of_totallyDisconnected μ

end NonarchimedeanLocalField

/-! ### Finite adeles and finite ideles of number fields -/

section NumberFieldFiniteAdeles

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped nonZeroDivisors

private lemma countable_numberField (K : Type*) [Field K] [NumberField K] : Countable K :=
  Countable.of_moduleFinite (R := ℚ)

private lemma countable_ringOfIntegers (K : Type*) [Field K] [NumberField K] :
    Countable (𝓞 K) :=
  Countable.of_moduleFinite (R := ℤ)

private lemma countable_ideal_of_isNoetherianRing (R : Type*) [CommRing R] [IsNoetherianRing R]
    [Countable R] : Countable (Ideal R) := by
  have hsurj : Function.Surjective (fun s : Finset R ↦ Ideal.span (s : Set R)) := fun I ↦ by
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
    exact ⟨s, hs⟩
  exact hsurj.countable

private lemma countable_heightOneSpectrum_numberField (K : Type*) [Field K] [NumberField K] :
    Countable (HeightOneSpectrum (𝓞 K)) := by
  have _ : Countable (𝓞 K) := countable_ringOfIntegers K
  have _ : Countable (Ideal (𝓞 K)) := countable_ideal_of_isNoetherianRing (𝓞 K)
  exact Function.Injective.countable (f := HeightOneSpectrum.asIdeal) fun v w h ↦ by
    cases v
    cases w
    cases h
    rfl

variable (K : Type*) [Field K] [NumberField K]

/-- The finite adele ring of a number field is second countable. -/
theorem secondCountableTopology_finiteAdeleRing :
    SecondCountableTopology (FiniteAdeleRing (𝓞 K) K) := by
  have _ : Countable K := countable_numberField K
  have _ : Countable (HeightOneSpectrum (𝓞 K)) := countable_heightOneSpectrum_numberField K
  have _ : ∀ v : HeightOneSpectrum (𝓞 K), Finite (𝓞 K ⧸ v.asIdeal) :=
    fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have _ : ∀ v : HeightOneSpectrum (𝓞 K), SecondCountableTopology (v.adicCompletionIntegers K) :=
    fun v ↦ inferInstance
  let H : OpenAddSubgroup (FiniteAdeleRing (𝓞 K) K) :=
    ⟨(integralAdeles (𝓞 K) K).toSubmodule.toAddSubgroup, isOpen_integralAdeles (𝓞 K) K⟩
  have hHcoe : (H : Set (FiniteAdeleRing (𝓞 K) K)) = (integralAdeles (𝓞 K) K : Set _) := rfl
  have hHsc : SecondCountableTopology H := by
    let e : (∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletionIntegers K) ≃ₜ H :=
      (isEmbedding_integralEmbedding (R := 𝓞 K) (K := K)).toHomeomorph.trans
        (Homeomorph.setCongr ((range_integralEmbedding (R := 𝓞 K) (K := K)).trans hHcoe.symm))
    exact e.symm.secondCountableTopology
  have hquot : Countable (FiniteAdeleRing (𝓞 K) K ⧸ H.toAddSubgroup) := by
    let e := (quotientEquivQuotientIntegralAdeles (𝓞 K) K).toEquiv
    have _ : Countable (K ⧸ (1 : Submodule (𝓞 K) K)) :=
      (Submodule.mkQ_surjective (1 : Submodule (𝓞 K) K)).countable
    exact (Equiv.countable_iff e).mp inferInstance
  exact secondCountableTopology_of_openAddSubgroup_of_countable_quotient H

/-- The finite adele ring of a number field is totally disconnected. -/
theorem totallyDisconnectedSpace_finiteAdeleRing :
    TotallyDisconnectedSpace (FiniteAdeleRing (𝓞 K) K) := by
  have _ : ∀ v : HeightOneSpectrum (𝓞 K), Finite (𝓞 K ⧸ v.asIdeal) :=
    fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have _ : ∀ v : HeightOneSpectrum (𝓞 K), TotallyDisconnectedSpace (v.adicCompletionIntegers K) :=
    fun v ↦ inferInstance
  let H : OpenAddSubgroup (FiniteAdeleRing (𝓞 K) K) :=
    ⟨(integralAdeles (𝓞 K) K).toSubmodule.toAddSubgroup, isOpen_integralAdeles (𝓞 K) K⟩
  have hHcoe : (H : Set (FiniteAdeleRing (𝓞 K) K)) = (integralAdeles (𝓞 K) K : Set _) := rfl
  have hHtd : TotallyDisconnectedSpace H := by
    let e : (∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletionIntegers K) ≃ₜ H :=
      (isEmbedding_integralEmbedding (R := 𝓞 K) (K := K)).toHomeomorph.trans
        (Homeomorph.setCongr ((range_integralEmbedding (R := 𝓞 K) (K := K)).trans hHcoe.symm))
    exact e.totallyDisconnectedSpace
  exact totallyDisconnectedSpace_of_openAddSubgroup H

/-- The finite idele group of a number field is second countable. -/
theorem secondCountableTopology_finiteIdeleGroup :
    SecondCountableTopology (FiniteAdeleRing (𝓞 K) K)ˣ := by
  have _ : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K) :=
    secondCountableTopology_finiteAdeleRing K
  exact secondCountableTopology_units

/-- The finite idele group of a number field is totally disconnected. -/
theorem totallyDisconnectedSpace_finiteIdeleGroup :
    TotallyDisconnectedSpace (FiniteAdeleRing (𝓞 K) K)ˣ := by
  have _ : TotallyDisconnectedSpace (FiniteAdeleRing (𝓞 K) K) :=
    totallyDisconnectedSpace_finiteAdeleRing K
  exact totallyDisconnectedSpace_units

/-- The finite adele ring of a number field equipped with an additive Haar measure admits an open
symmetric additive $D'$-sequence. -/
theorem exists_open_symmetric_isAddDPrimeSequence_finiteAdeleRing
    [MeasurableSpace (FiniteAdeleRing (𝓞 K) K)] [OpensMeasurableSpace (FiniteAdeleRing (𝓞 K) K)]
    (μ : Measure (FiniteAdeleRing (𝓞 K) K)) [μ.IsAddHaarMeasure] :
    ∃ U : ℕ → Set (FiniteAdeleRing (𝓞 K) K),
      IsAddDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, -U k = U k := by
  have _ : ∀ v : HeightOneSpectrum (𝓞 K), Finite (𝓞 K ⧸ v.asIdeal) :=
    fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have _ : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K) :=
    secondCountableTopology_finiteAdeleRing K
  have _ : TotallyDisconnectedSpace (FiniteAdeleRing (𝓞 K) K) :=
    totallyDisconnectedSpace_finiteAdeleRing K
  exact exists_open_symmetric_isAddDPrimeSequence_of_totallyDisconnected μ

/-- The finite adele ring of a number field equipped with an additive Haar measure admits an open
symmetric additive $D''$-sequence whose auxiliary sets contain $0$. -/
theorem exists_open_symmetric_isAddDDoublePrimeSequence_finiteAdeleRing
    [MeasurableSpace (FiniteAdeleRing (𝓞 K) K)] [OpensMeasurableSpace (FiniteAdeleRing (𝓞 K) K)]
    (μ : Measure (FiniteAdeleRing (𝓞 K) K)) [μ.IsAddHaarMeasure] :
    ∃ U V : ℕ → Set (FiniteAdeleRing (𝓞 K) K), IsAddDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, -U k = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, -V k = V k) ∧ ∀ k, (0 : FiniteAdeleRing (𝓞 K) K) ∈ V k := by
  have _ : ∀ v : HeightOneSpectrum (𝓞 K), Finite (𝓞 K ⧸ v.asIdeal) :=
    fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have _ : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K) :=
    secondCountableTopology_finiteAdeleRing K
  have _ : TotallyDisconnectedSpace (FiniteAdeleRing (𝓞 K) K) :=
    totallyDisconnectedSpace_finiteAdeleRing K
  exact exists_open_symmetric_isAddDDoublePrimeSequence_of_totallyDisconnected μ

/-- The finite idele group of a number field equipped with a Haar measure admits an open
symmetric $D'$-sequence. -/
theorem exists_open_symmetric_isDPrimeSequence_finiteIdeleGroup
    [MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ]
    [OpensMeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ]
    (μ : Measure (FiniteAdeleRing (𝓞 K) K)ˣ) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set (FiniteAdeleRing (𝓞 K) K)ˣ,
      IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k := by
  have _ : ∀ v : HeightOneSpectrum (𝓞 K), Finite (𝓞 K ⧸ v.asIdeal) :=
    fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have _ : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K)ˣ :=
    secondCountableTopology_finiteIdeleGroup K
  have _ : TotallyDisconnectedSpace (FiniteAdeleRing (𝓞 K) K)ˣ :=
    totallyDisconnectedSpace_finiteIdeleGroup K
  exact exists_open_symmetric_isDPrimeSequence_of_totallyDisconnected μ

/-- The finite idele group of a number field equipped with a Haar measure admits an open
symmetric $D''$-sequence whose auxiliary sets contain $1$. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_finiteIdeleGroup
    [MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ]
    [OpensMeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ]
    (μ : Measure (FiniteAdeleRing (𝓞 K) K)ˣ) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set (FiniteAdeleRing (𝓞 K) K)ˣ, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : (FiniteAdeleRing (𝓞 K) K)ˣ) ∈ V k := by
  have _ : ∀ v : HeightOneSpectrum (𝓞 K), Finite (𝓞 K ⧸ v.asIdeal) :=
    fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have _ : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K)ˣ :=
    secondCountableTopology_finiteIdeleGroup K
  have _ : TotallyDisconnectedSpace (FiniteAdeleRing (𝓞 K) K)ˣ :=
    totallyDisconnectedSpace_finiteIdeleGroup K
  exact exists_open_symmetric_isDDoublePrimeSequence_of_totallyDisconnected μ

/-- The group of $S$-integral finite ideles of a number field equipped with a Haar measure admits
an open symmetric $D'$-sequence. -/
theorem exists_open_symmetric_isDPrimeSequence_sIntegralUnits
    (S : Set (HeightOneSpectrum (𝓞 K)))
    [MeasurableSpace (sIntegralUnits (𝓞 K) K S)]
    [OpensMeasurableSpace (sIntegralUnits (𝓞 K) K S)]
    (μ : Measure (sIntegralUnits (𝓞 K) K S)) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set (sIntegralUnits (𝓞 K) K S),
      IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k := by
  have _ : ∀ v : HeightOneSpectrum (𝓞 K), Finite (𝓞 K ⧸ v.asIdeal) :=
    fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have _ : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K)ˣ :=
    secondCountableTopology_finiteIdeleGroup K
  have _ : SecondCountableTopology (sIntegralUnits (𝓞 K) K S) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : TotallyDisconnectedSpace (FiniteAdeleRing (𝓞 K) K)ˣ :=
    totallyDisconnectedSpace_finiteIdeleGroup K
  have _ : LocallyCompactSpace (sIntegralUnits (𝓞 K) K S) :=
    (TauCeti.isOpen_sIntegralUnits (𝓞 K) K S).locallyCompactSpace
  exact exists_open_symmetric_isDPrimeSequence_of_totallyDisconnected μ

/-- The group of $S$-integral finite ideles of a number field equipped with a Haar measure admits
an open symmetric $D''$-sequence whose auxiliary sets contain $1$. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_sIntegralUnits
    (S : Set (HeightOneSpectrum (𝓞 K)))
    [MeasurableSpace (sIntegralUnits (𝓞 K) K S)]
    [OpensMeasurableSpace (sIntegralUnits (𝓞 K) K S)]
    (μ : Measure (sIntegralUnits (𝓞 K) K S)) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set (sIntegralUnits (𝓞 K) K S), IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧
      ∀ k, (1 : sIntegralUnits (𝓞 K) K S) ∈ V k := by
  have _ : ∀ v : HeightOneSpectrum (𝓞 K), Finite (𝓞 K ⧸ v.asIdeal) :=
    fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have _ : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K)ˣ :=
    secondCountableTopology_finiteIdeleGroup K
  have _ : SecondCountableTopology (sIntegralUnits (𝓞 K) K S) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : TotallyDisconnectedSpace (FiniteAdeleRing (𝓞 K) K)ˣ :=
    totallyDisconnectedSpace_finiteIdeleGroup K
  have _ : LocallyCompactSpace (sIntegralUnits (𝓞 K) K S) :=
    (TauCeti.isOpen_sIntegralUnits (𝓞 K) K S).locallyCompactSpace
  exact exists_open_symmetric_isDDoublePrimeSequence_of_totallyDisconnected μ

end NumberFieldFiniteAdeles

end MeasureTheory
