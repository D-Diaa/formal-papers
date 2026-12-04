module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Real.Cardinality

/-!
# $\omega^{\omega}$-Bases, Gabriyelyan–Kąkol–Leiderman Slices, and Local $cs^*$-Character

This module develops the general-topological theory of $\omega^{\omega}$-bases (also known as
$\mathfrak{G}$-bases), the index-slice intersections $I_k(\alpha)$ and $D_k(\alpha)$ together
with the Gabriyelyan–Kąkol–Leiderman (GKL) dominance lemma, local $cs^*$-networks and local
$cs^*$-character, and domain-authentic positive and negative witnesses.

## Main definitions

- `PaperLib.TopologicalSpace.HasOmegaOmegaBaseAt`, `PaperLib.TopologicalSpace.HasOmegaOmegaBase`:
  local and global $\omega^{\omega}$-bases indexed by the pointwise order on
  $\mathbb{N} \to \mathbb{N}$.
- `PaperLib.TopologicalSpace.omegaBaseIndexSlice`, `PaperLib.TopologicalSpace.omegaBaseSliceInter`:
  index slices $I_k(\alpha) = \{\beta \mid \forall i < k,\, \beta(i) = \alpha(i)\}$ and slice
  intersections $D_k(\alpha) = \bigcap_{\beta \in I_k(\alpha)} U(\beta)$.
- `PaperLib.TopologicalSpace.IsCsStarNetworkAt`, `PaperLib.TopologicalSpace.csStarCharacterAt`,
  `PaperLib.TopologicalSpace.HasCountableCsStarCharacterAt`: local $cs^*$-networks, the local
  $cs^*$-character cardinal invariant, and countable local $cs^*$-character.

## Main results

- Filter-basis and open-neighborhood characterizations
  (`PaperLib.TopologicalSpace.hasOmegaOmegaBaseAt_iff_exists_hasAntitoneBasis`,
  `PaperLib.TopologicalSpace.hasOmegaOmegaBaseAt_iff_exists_isOpen`,
  `PaperLib.TopologicalSpace.hasOmegaOmegaBaseAt_iff_exists_isOpen_subset`), inducing-map pullback
  (`PaperLib.Topology.IsInducing.hasOmegaOmegaBaseAt`,
  `PaperLib.Topology.IsInducing.hasOmegaOmegaBase`), subspace heredity
  (`PaperLib.TopologicalSpace.HasOmegaOmegaBaseAt.subtype`,
  `PaperLib.TopologicalSpace.HasOmegaOmegaBase.subtype`), homeomorphism invariance
  (`PaperLib.Homeomorph.hasOmegaOmegaBaseAt_iff`, `PaperLib.Homeomorph.hasOmegaOmegaBase_iff`),
  and existence on first-countable spaces
  (`PaperLib.TopologicalSpace.HasOmegaOmegaBaseAt.of_firstCountableTopology`,
  `PaperLib.TopologicalSpace.HasOmegaOmegaBase.of_firstCountableTopology`).
- Slice monotonicity (`PaperLib.TopologicalSpace.omegaBaseSliceInter_mono`), inclusion
  (`PaperLib.TopologicalSpace.omegaBaseSliceInter_subset`), countability of the slice family
  (`PaperLib.TopologicalSpace.countable_range_omegaBaseSliceInter`,
  `PaperLib.TopologicalSpace.countable_range_omegaBaseSliceInter_pos`,
  `PaperLib.TopologicalSpace.countable_setOf_omegaBaseSliceInter_succ`), and the GKL dominance
  lemma (`PaperLib.TopologicalSpace.exists_le_of_forall_pos_mem_omegaBaseIndexSlice`,
  `PaperLib.TopologicalSpace.exists_le_of_forall_mem_omegaBaseIndexSlice`).
- Local $cs^*$-character bounds and invariance: `BddBelow` and `Nonempty` guards
  (`PaperLib.TopologicalSpace.bddBelow_csStarCharacterAt_set`,
  `PaperLib.TopologicalSpace.nonempty_csStarCharacterAt_set`), attainment
  (`PaperLib.TopologicalSpace.exists_isCsStarNetworkAt_card_eq`), positivity
  (`PaperLib.TopologicalSpace.one_le_csStarCharacterAt`,
  `PaperLib.TopologicalSpace.csStarCharacterAt_pos`), inducing-map and homeomorphism invariance
  (`PaperLib.Topology.IsInducing.isCsStarNetworkAt_preimage`,
  `PaperLib.Topology.IsInducing.csStarCharacterAt_le`,
  `PaperLib.Topology.IsInducing.hasCountableCsStarCharacterAt`,
  `PaperLib.Homeomorph.csStarCharacterAt_eq`), first-countable existence
  (`PaperLib.TopologicalSpace.HasCountableCsStarCharacterAt.of_firstCountableTopology`), and
  countable $cs^*$-character from an $\omega^{\omega}$-base
  (`PaperLib.TopologicalSpace.isCsStarNetworkAt_omegaBaseSliceInter`,
  `PaperLib.TopologicalSpace.csStarCharacterAt_le_aleph0_of_hasOmegaOmegaBaseAt`,
  `PaperLib.TopologicalSpace.HasOmegaOmegaBaseAt.hasCountableCsStarCharacterAt`).
- Positive and negative witnesses:
  `PaperLib.TopologicalSpace.hasOmegaOmegaBase_real`,
  `PaperLib.TopologicalSpace.hasCountableCsStarCharacterAt_real`,
  `PaperLib.TopologicalSpace.isCsStarNetworkAt_univ_real`,
  `PaperLib.TopologicalSpace.not_isCsStarNetworkAt_singleton_Ioo_real`,
  `PaperLib.TopologicalSpace.not_hasOmegaOmegaBaseAt_onePoint_infty`,
  `PaperLib.TopologicalSpace.not_hasOmegaOmegaBase_onePoint`,
  `PaperLib.TopologicalSpace.not_hasOmegaOmegaBaseAt_onePoint_discrete_set_real`,
  `PaperLib.TopologicalSpace.not_hasOmegaOmegaBase_onePoint_discrete_set_real`,
  `PaperLib.TopologicalSpace.not_hasOmegaOmegaBaseAt_cofiniteTopology`,
  `PaperLib.TopologicalSpace.not_hasOmegaOmegaBase_cofiniteTopology_set_real`.

## References

- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN 3-88538-006-4.
- A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*,
  Atlantis Press, Paris, 2008, DOI 10.2991/978-94-91216-35-0.
- S. Gabriyelyan, J. Kąkol, and A. Leiderman, *On topological groups with a small base and
  metrizability*, Fundamenta Mathematicae **229** (2015), no. 2, 129–158,
  DOI 10.4064/fm229-2-3.
- T. Banakh, *Topological spaces with an $\omega^{\omega}$-base*, Dissertationes Mathematicae
  **538** (2019), 1–141, DOI 10.4064/dm762-4-2018.
-/

public section

namespace PaperLib

open Filter Set Topology

namespace TopologicalSpace

section OmegaOmegaBase

/-- A topological space $X$ has an *$\omega^{\omega}$-base* (or *local $\mathfrak{G}$-base*) at
$x \in X$ if there exists an antitone family $\{U(\alpha)\}_{\alpha \in \mathbb{N}^{\mathbb{N}}}$ of
neighborhoods of $x$ forming a neighborhood base at $x$. -/
def HasOmegaOmegaBaseAt (X : Type*) [TopologicalSpace X] (x : X) : Prop :=
  ∃ U : (ℕ → ℕ) → Set X, (∀ α, U α ∈ 𝓝 x) ∧ Antitone U ∧ ∀ V ∈ 𝓝 x, ∃ α, U α ⊆ V

/-- Definitional unfolding of `PaperLib.TopologicalSpace.HasOmegaOmegaBaseAt`. -/
lemma hasOmegaOmegaBaseAt_def (X : Type*) [TopologicalSpace X] (x : X) :
    HasOmegaOmegaBaseAt X x =
      ∃ U : (ℕ → ℕ) → Set X, (∀ α, U α ∈ 𝓝 x) ∧ Antitone U ∧ ∀ V ∈ 𝓝 x, ∃ α, U α ⊆ V := by
  rfl

/-- Unfolding equivalence for `PaperLib.TopologicalSpace.HasOmegaOmegaBaseAt`. -/
@[grind =]
lemma hasOmegaOmegaBaseAt_iff {X : Type*} [TopologicalSpace X] {x : X} :
    HasOmegaOmegaBaseAt X x ↔
      ∃ U : (ℕ → ℕ) → Set X, (∀ α, U α ∈ 𝓝 x) ∧ Antitone U ∧ ∀ V ∈ 𝓝 x, ∃ α, U α ⊆ V :=
  Iff.rfl

/-- A topological space $X$ has an *$\omega^{\omega}$-base* (or *$\mathfrak{G}$-base*) if it has a
neighborhood $\omega^{\omega}$-base at every point $x \in X$. -/
def HasOmegaOmegaBase (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, HasOmegaOmegaBaseAt X x

/-- Definitional unfolding of `PaperLib.TopologicalSpace.HasOmegaOmegaBase`. -/
lemma hasOmegaOmegaBase_def (X : Type*) [TopologicalSpace X] :
    HasOmegaOmegaBase X = ∀ x : X, HasOmegaOmegaBaseAt X x := by
  rfl

/-- Unfolding equivalence for `PaperLib.TopologicalSpace.HasOmegaOmegaBase`. -/
@[grind =]
lemma hasOmegaOmegaBase_iff {X : Type*} [TopologicalSpace X] :
    HasOmegaOmegaBase X ↔ ∀ x : X, HasOmegaOmegaBaseAt X x :=
  Iff.rfl

/-- Filter-basis characterization of `PaperLib.TopologicalSpace.HasOmegaOmegaBaseAt`: $X$ has an
$\omega^{\omega}$-base at $x$ if and only if $\mathcal{N}_x$ admits an antitone basis indexed by
$\mathbb{N} \to \mathbb{N}$. -/
theorem hasOmegaOmegaBaseAt_iff_exists_hasAntitoneBasis {X : Type*} [TopologicalSpace X] {x : X} :
    HasOmegaOmegaBaseAt X x ↔ ∃ U : (ℕ → ℕ) → Set X, (𝓝 x).HasAntitoneBasis U := by
  refine ⟨fun ⟨U, hnhds, hanti, hbase⟩ ↦ ?_, fun ⟨U, hU⟩ ↦ ?_⟩
  · refine ⟨U, ⟨⟨fun V ↦ ?_⟩, hanti⟩⟩
    exact ⟨fun hV ↦ let ⟨α, hα⟩ := hbase V hV; ⟨α, trivial, hα⟩,
      fun ⟨α, _, hα⟩ ↦ mem_of_superset (hnhds α) hα⟩
  · exact ⟨U, fun α ↦ hU.mem α, hU.antitone, fun V hV ↦ hU.mem_iff.mp hV⟩

/-- Open-neighborhood characterization of `PaperLib.TopologicalSpace.HasOmegaOmegaBaseAt`: without
loss of generality, every member $U(\alpha)$ of a neighborhood $\omega^{\omega}$-base at $x$ may be
chosen open (by replacing $U(\alpha)$ with its interior). -/
theorem hasOmegaOmegaBaseAt_iff_exists_isOpen {X : Type*} [TopologicalSpace X] {x : X} :
    HasOmegaOmegaBaseAt X x ↔
      ∃ U : (ℕ → ℕ) → Set X,
        (∀ α, IsOpen (U α) ∧ x ∈ U α) ∧ Antitone U ∧ ∀ V ∈ 𝓝 x, ∃ α, U α ⊆ V := by
  refine ⟨fun ⟨U, hnhds, hanti, hbase⟩ ↦ ?_, fun ⟨U, hopen, hanti, hbase⟩ ↦ ?_⟩
  · refine ⟨fun α ↦ interior (U α), fun α ↦ ⟨isOpen_interior, mem_interior_iff_mem_nhds.mpr
      (hnhds α)⟩, fun _ _ hle ↦ interior_mono (hanti hle), fun V hV ↦ ?_⟩
    obtain ⟨α, hα⟩ := hbase V hV
    exact ⟨α, interior_subset.trans hα⟩
  · exact ⟨U, fun α ↦ (hopen α).1.mem_nhds (hopen α).2, hanti, hbase⟩

/-- Open-set containment formulation of `PaperLib.TopologicalSpace.HasOmegaOmegaBaseAt`. -/
theorem hasOmegaOmegaBaseAt_iff_exists_isOpen_subset {X : Type*} [TopologicalSpace X] {x : X} :
    HasOmegaOmegaBaseAt X x ↔
      ∃ U : (ℕ → ℕ) → Set X,
        (∀ α, IsOpen (U α) ∧ x ∈ U α) ∧ Antitone U ∧
          ∀ V : Set X, IsOpen V → x ∈ V → ∃ α, U α ⊆ V := by
  rw [hasOmegaOmegaBaseAt_iff_exists_isOpen]
  refine ⟨fun ⟨U, hopen, hanti, hbase⟩ ↦ ⟨U, hopen, hanti, fun V hVo hxV ↦
      hbase V (hVo.mem_nhds hxV)⟩,
    fun ⟨U, hopen, hanti, hbase⟩ ↦ ⟨U, hopen, hanti, fun V hV ↦ ?_⟩⟩
  obtain ⟨α, hα⟩ := hbase (interior V) isOpen_interior (mem_interior_iff_mem_nhds.mpr hV)
  exact ⟨α, hα.trans interior_subset⟩

end OmegaOmegaBase

end TopologicalSpace

section OmegaOmegaBaseInducing

open PaperLib.TopologicalSpace

/-- Pullback along a topological inducing map: if $f : X \to Y$ is inducing and $Y$ has an
$\omega^{\omega}$-base at $f(x)$, then $X$ has an $\omega^{\omega}$-base at $x$. -/
theorem Topology.IsInducing.hasOmegaOmegaBaseAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsInducing f) {x : X}
    (hy : HasOmegaOmegaBaseAt Y (f x)) : HasOmegaOmegaBaseAt X x := by
  obtain ⟨U, hnhds, hanti, hbase⟩ := hy
  refine ⟨fun α ↦ f ⁻¹' U α, fun α ↦ ?_, fun _ _ hle ↦ preimage_mono (hanti hle), fun V hV ↦ ?_⟩
  · rw [hf.nhds_eq_comap x]
    exact preimage_mem_comap (hnhds α)
  · rw [hf.nhds_eq_comap x, mem_comap] at hV
    obtain ⟨W, hW, hWV⟩ := hV
    obtain ⟨α, hα⟩ := hbase W hW
    exact ⟨α, (preimage_mono hα).trans hWV⟩

/-- Pullback along a topological inducing map: if $f : X \to Y$ is inducing and $Y$ has an
$\omega^{\omega}$-base, then $X$ has an $\omega^{\omega}$-base. -/
theorem Topology.IsInducing.hasOmegaOmegaBase {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsInducing f) (hY : HasOmegaOmegaBase Y) :
    HasOmegaOmegaBase X :=
  fun x ↦ PaperLib.Topology.IsInducing.hasOmegaOmegaBaseAt hf (hY (f x))

end OmegaOmegaBaseInducing

namespace TopologicalSpace

section OmegaOmegaBaseSubtype

/-- Subspace heredity at a point: if $X$ has an $\omega^{\omega}$-base at $x.1$ for $x \in S$,
then the subspace $S \subseteq X$ has an $\omega^{\omega}$-base at $x$. -/
theorem HasOmegaOmegaBaseAt.subtype {X : Type*} [TopologicalSpace X] {S : Set X} {x : S}
    (hx : HasOmegaOmegaBaseAt X x.1) : HasOmegaOmegaBaseAt S x :=
  PaperLib.Topology.IsInducing.hasOmegaOmegaBaseAt IsInducing.subtypeVal hx

/-- Subspace heredity: every subspace $S \subseteq X$ of a space with an $\omega^{\omega}$-base
has an $\omega^{\omega}$-base. -/
theorem HasOmegaOmegaBase.subtype {X : Type*} [TopologicalSpace X] (hX : HasOmegaOmegaBase X)
    (S : Set X) : HasOmegaOmegaBase S :=
  PaperLib.Topology.IsInducing.hasOmegaOmegaBase IsInducing.subtypeVal hX

/-- Every point whose neighborhood filter is countably generated admits an $\omega^{\omega}$-base
at that point. -/
theorem HasOmegaOmegaBaseAt.of_isCountablyGenerated {X : Type*} [TopologicalSpace X] (x : X)
    [(𝓝 x).IsCountablyGenerated] : HasOmegaOmegaBaseAt X x := by
  obtain ⟨s, hs⟩ := Filter.exists_antitone_basis (𝓝 x)
  refine ⟨fun α ↦ s (α 0), fun α ↦ hs.mem (α 0), fun _ _ hle ↦ hs.antitone (hle 0),
    fun V hV ↦ ?_⟩
  obtain ⟨n, hn⟩ := hs.mem_iff.mp hV
  exact ⟨fun _ ↦ n, hn⟩

/-- Every first-countable topological space has an $\omega^{\omega}$-base at every point. -/
theorem HasOmegaOmegaBaseAt.of_firstCountableTopology {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (x : X) : HasOmegaOmegaBaseAt X x :=
  HasOmegaOmegaBaseAt.of_isCountablyGenerated x

/-- Every first-countable topological space has an $\omega^{\omega}$-base. -/
theorem HasOmegaOmegaBase.of_firstCountableTopology {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] : HasOmegaOmegaBase X :=
  fun x ↦ HasOmegaOmegaBaseAt.of_firstCountableTopology x

end OmegaOmegaBaseSubtype

section SlicesAndGKL

/-- The index slice $I_k(\alpha) = \{\beta \in \mathbb{N}^{\mathbb{N}} \mid
\forall i < k,\, \beta(i) = \alpha(i)\}$ of sequences agreeing with $\alpha$ on coordinates below
$k$. -/
def omegaBaseIndexSlice (k : ℕ) (α : ℕ → ℕ) : Set (ℕ → ℕ) :=
  {β : ℕ → ℕ | ∀ i < k, β i = α i}

/-- Definitional unfolding of `PaperLib.TopologicalSpace.omegaBaseIndexSlice`. -/
lemma omegaBaseIndexSlice_def (k : ℕ) (α : ℕ → ℕ) :
    omegaBaseIndexSlice k α = {β : ℕ → ℕ | ∀ i < k, β i = α i} := by
  rfl

/-- Membership characterization for `PaperLib.TopologicalSpace.omegaBaseIndexSlice`. -/
@[grind =]
lemma mem_omegaBaseIndexSlice_iff {k : ℕ} {α β : ℕ → ℕ} :
    β ∈ omegaBaseIndexSlice k α ↔ ∀ i < k, β i = α i :=
  Iff.rfl

/-- Every sequence $\alpha$ belongs to its own index slice $I_k(\alpha)$. -/
lemma self_mem_omegaBaseIndexSlice (k : ℕ) (α : ℕ → ℕ) : α ∈ omegaBaseIndexSlice k α :=
  fun _ _ ↦ rfl

/-- The $0$-th index slice $I_0(\alpha)$ is all of $\mathbb{N}^{\mathbb{N}}$. -/
lemma omegaBaseIndexSlice_zero (α : ℕ → ℕ) : omegaBaseIndexSlice 0 α = Set.univ := by
  ext β
  simp [mem_omegaBaseIndexSlice_iff]

/-- Index slices are antitone in $k$: if $k \le m$, then $I_m(\alpha) \subseteq I_k(\alpha)$. -/
lemma omegaBaseIndexSlice_antitone (α : ℕ → ℕ) :
    Antitone (fun k ↦ omegaBaseIndexSlice k α) :=
  fun _ _ hkm _ hβ i hi ↦ hβ i (hi.trans_le hkm)

/-- Index slices depend only on the first $k$ coordinates of $\alpha$. -/
lemma omegaBaseIndexSlice_eq_of_eq_lt {k : ℕ} {α₁ α₂ : ℕ → ℕ} (h : ∀ i < k, α₁ i = α₂ i) :
    omegaBaseIndexSlice k α₁ = omegaBaseIndexSlice k α₂ := by
  ext β
  simp only [mem_omegaBaseIndexSlice_iff]
  exact ⟨fun hβ i hi ↦ (hβ i hi).trans (h i hi), fun hβ i hi ↦ (hβ i hi).trans (h i hi).symm⟩

/-- Given a family $U : \mathbb{N}^{\mathbb{N}} \to \mathcal{P}(X)$, the slice intersection
$D_k(\alpha) = \bigcap_{\beta \in I_k(\alpha)} U(\beta)$. -/
def omegaBaseSliceInter {X : Type*} (U : (ℕ → ℕ) → Set X) (k : ℕ) (α : ℕ → ℕ) : Set X :=
  ⋂ β ∈ omegaBaseIndexSlice k α, U β

/-- Definitional unfolding of `PaperLib.TopologicalSpace.omegaBaseSliceInter`. -/
lemma omegaBaseSliceInter_def {X : Type*} (U : (ℕ → ℕ) → Set X) (k : ℕ) (α : ℕ → ℕ) :
    omegaBaseSliceInter U k α = ⋂ β ∈ omegaBaseIndexSlice k α, U β := by
  rfl

/-- Membership characterization for `PaperLib.TopologicalSpace.omegaBaseSliceInter`. -/
@[grind =]
lemma mem_omegaBaseSliceInter_iff {X : Type*} {U : (ℕ → ℕ) → Set X} {k : ℕ} {α : ℕ → ℕ}
    {x : X} : x ∈ omegaBaseSliceInter U k α ↔ ∀ β ∈ omegaBaseIndexSlice k α, x ∈ U β :=
  Set.mem_iInter₂

/-- Monotonicity of slice intersections: if $k \le m$, then
$D_k(\alpha) \subseteq D_m(\alpha)$. -/
lemma omegaBaseSliceInter_mono {X : Type*} {U : (ℕ → ℕ) → Set X} {k m : ℕ} (hkm : k ≤ m)
    {α : ℕ → ℕ} : omegaBaseSliceInter U k α ⊆ omegaBaseSliceInter U m α :=
  Set.biInter_subset_biInter_left (omegaBaseIndexSlice_antitone α hkm)

/-- Monotonicity of $k \mapsto D_k(\alpha)$ as a `Monotone` function. -/
lemma monotone_omegaBaseSliceInter {X : Type*} (U : (ℕ → ℕ) → Set X) (α : ℕ → ℕ) :
    Monotone (fun k ↦ omegaBaseSliceInter U k α) :=
  fun _ _ hkm ↦ omegaBaseSliceInter_mono hkm

/-- Every slice intersection $D_k(\alpha)$ is contained in $U(\alpha)$. -/
lemma omegaBaseSliceInter_subset {X : Type*} {U : (ℕ → ℕ) → Set X} {k : ℕ} {α : ℕ → ℕ} :
    omegaBaseSliceInter U k α ⊆ U α :=
  Set.biInter_subset_of_mem (self_mem_omegaBaseIndexSlice k α)

/-- Slice intersections $D_k(\alpha)$ depend only on the first $k$ coordinates of $\alpha$. -/
lemma omegaBaseSliceInter_eq_of_eq_lt {X : Type*} (U : (ℕ → ℕ) → Set X) {k : ℕ}
    {α₁ α₂ : ℕ → ℕ} (h : ∀ i < k, α₁ i = α₂ i) :
    omegaBaseSliceInter U k α₁ = omegaBaseSliceInter U k α₂ := by
  simp only [omegaBaseSliceInter_def, omegaBaseIndexSlice_eq_of_eq_lt h]

/-- Countability of the full family $\{D_k(\alpha) \mid k \in \mathbb{N},\,
\alpha \in \mathbb{N}^{\mathbb{N}}\}$ (including $k = 0$). -/
theorem countable_range_omegaBaseSliceInter {X : Type*} (U : (ℕ → ℕ) → Set X) :
    ({S : Set X | ∃ k : ℕ, ∃ α : ℕ → ℕ, S = omegaBaseSliceInter U k α}).Countable := by
  let pad : (Σ k : ℕ, Fin k → ℕ) → (ℕ → ℕ) :=
    fun p i ↦ if h : i < p.1 then p.2 ⟨i, h⟩ else 0
  have hsub : {S : Set X | ∃ k : ℕ, ∃ α : ℕ → ℕ, S = omegaBaseSliceInter U k α} ⊆
      Set.range (fun p : (Σ k : ℕ, Fin k → ℕ) ↦ omegaBaseSliceInter U p.1 (pad p)) := by
    rintro _ ⟨k, α, rfl⟩
    refine ⟨⟨k, fun i ↦ α i.1⟩, ?_⟩
    symm
    exact omegaBaseSliceInter_eq_of_eq_lt U fun i hi ↦ by simp [pad, hi]
  exact (Set.countable_range _).mono hsub

/-- Countability of the positive-index slice family $\{D_k(\alpha) \mid k \ge 1,\,
\alpha \in \mathbb{N}^{\mathbb{N}}\}$. -/
theorem countable_range_omegaBaseSliceInter_pos {X : Type*} (U : (ℕ → ℕ) → Set X) :
    ({S : Set X | ∃ k ≥ 1, ∃ α : ℕ → ℕ, S = omegaBaseSliceInter U k α}).Countable := by
  refine (countable_range_omegaBaseSliceInter U).mono ?_
  rintro _ ⟨k, -, α, rfl⟩
  exact ⟨k, α, rfl⟩

/-- Countability of the shifted slice family $\{D_{k+1}(\alpha) \mid k \in \mathbb{N},\,
\alpha \in \mathbb{N}^{\mathbb{N}}\}$. -/
theorem countable_setOf_omegaBaseSliceInter_succ {X : Type*} (U : (ℕ → ℕ) → Set X) :
    ({S : Set X | ∃ k : ℕ, ∃ α : ℕ → ℕ, S = omegaBaseSliceInter U (k + 1) α}).Countable := by
  refine (countable_range_omegaBaseSliceInter U).mono ?_
  rintro _ ⟨k, α, rfl⟩
  exact ⟨k + 1, α, rfl⟩

/-- Gabriyelyan–Kąkol–Leiderman (GKL) dominance lemma ($1 \le k$ indexed version): if
$\alpha \in \mathbb{N}^{\mathbb{N}}$ and $\beta_k \in I_k(\alpha)$ for every $k \ge 1$, then
there exists $\gamma \in \mathbb{N}^{\mathbb{N}}$ dominating $\alpha$ and every $\beta_k$. -/
theorem exists_le_of_forall_pos_mem_omegaBaseIndexSlice {α : ℕ → ℕ} {β : ℕ → ℕ → ℕ}
    (hβ : ∀ k ≥ 1, β k ∈ omegaBaseIndexSlice k α) :
    ∃ γ : ℕ → ℕ, α ≤ γ ∧ ∀ k : ℕ, β k ≤ γ := by
  refine ⟨fun i ↦ max (α i) ((Finset.range (i + 1)).sup (fun k ↦ β k i)),
    fun i ↦ le_max_left _ _, fun k i ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact (Finset.le_sup (f := fun j ↦ β j i) (Finset.mem_range.mpr (Nat.zero_lt_succ i))).trans
      (le_max_right _ _)
  · rcases lt_or_ge i k with hik | hki
    · exact ((hβ k hkpos i hik).trans_le (le_max_left _ _))
    · exact (Finset.le_sup (f := fun j ↦ β j i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hki))).trans (le_max_right _ _)

/-- Gabriyelyan–Kąkol–Leiderman (GKL) dominance lemma: if $\alpha \in \mathbb{N}^{\mathbb{N}}$
and $\beta_k \in I_{k+1}(\alpha)$ for every $k \in \mathbb{N}$, then there exists
$\gamma \in \mathbb{N}^{\mathbb{N}}$ with $\alpha \le \gamma$ and $\beta_k \le \gamma$ for all
$k \in \mathbb{N}$. -/
theorem exists_le_of_forall_mem_omegaBaseIndexSlice {α : ℕ → ℕ} {β : ℕ → ℕ → ℕ}
    (hβ : ∀ k : ℕ, β k ∈ omegaBaseIndexSlice (k + 1) α) :
    ∃ γ : ℕ → ℕ, α ≤ γ ∧ ∀ k : ℕ, β k ≤ γ :=
  exists_le_of_forall_pos_mem_omegaBaseIndexSlice fun k _ ↦
    omegaBaseIndexSlice_antitone α (Nat.le_succ k) (hβ k)

end SlicesAndGKL

section CsStarNetwork

open Cardinal

/-- A family $\mathcal{N}$ of subsets of a topological space $X$ is a *$cs^*$-network at $x$* if
for every sequence $u : \mathbb{N} \to X$ converging to $x$ and every neighborhood
$O \in \mathcal{N}_x$, there exists $N \in \mathcal{N}$ with $x \in N \subseteq O$ such that
$\{n \in \mathbb{N} \mid u(n) \in N\}$ is infinite. -/
def IsCsStarNetworkAt {X : Type*} [TopologicalSpace X] (x : X) (𝒩 : Set (Set X)) : Prop :=
  ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → ∀ O ∈ 𝓝 x,
    ∃ N ∈ 𝒩, x ∈ N ∧ N ⊆ O ∧ {n : ℕ | u n ∈ N}.Infinite

/-- Definitional unfolding of `PaperLib.TopologicalSpace.IsCsStarNetworkAt`. -/
lemma isCsStarNetworkAt_def {X : Type*} [TopologicalSpace X] (x : X) (𝒩 : Set (Set X)) :
    IsCsStarNetworkAt x 𝒩 =
      ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → ∀ O ∈ 𝓝 x,
        ∃ N ∈ 𝒩, x ∈ N ∧ N ⊆ O ∧ {n : ℕ | u n ∈ N}.Infinite := by
  rfl

/-- Unfolding equivalence for `PaperLib.TopologicalSpace.IsCsStarNetworkAt`. -/
@[grind =]
lemma isCsStarNetworkAt_iff {X : Type*} [TopologicalSpace X] {x : X} {𝒩 : Set (Set X)} :
    IsCsStarNetworkAt x 𝒩 ↔
      ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → ∀ O ∈ 𝓝 x,
        ∃ N ∈ 𝒩, x ∈ N ∧ N ⊆ O ∧ {n : ℕ | u n ∈ N}.Infinite :=
  Iff.rfl

/-- Upward monotonicity of `PaperLib.TopologicalSpace.IsCsStarNetworkAt` under family
inclusion. -/
lemma IsCsStarNetworkAt.mono {X : Type*} [TopologicalSpace X] {x : X} {𝒩 ℳ : Set (Set X)}
    (h𝒩 : IsCsStarNetworkAt x 𝒩) (hsub : 𝒩 ⊆ ℳ) : IsCsStarNetworkAt x ℳ := by
  intro u hu O hO
  obtain ⟨N, hN𝒩, hxN, hNO, hinf⟩ := h𝒩 u hu O hO
  exact ⟨N, hsub hN𝒩, hxN, hNO, hinf⟩

/-- The full power set `Set.univ : Set (Set X)` is a $cs^*$-network at every point $x \in X$. -/
theorem isCsStarNetworkAt_univ {X : Type*} [TopologicalSpace X] (x : X) :
    IsCsStarNetworkAt x (Set.univ : Set (Set X)) := by
  intro u hu O hO
  refine ⟨O, trivial, mem_of_mem_nhds hO, Subset.rfl, ?_⟩
  exact Nat.frequently_atTop_iff_infinite.mp (Filter.Eventually.frequently (hu hO))

universe u

/-- The *local $cs^*$-character* of a topological space $X$ at $x \in X$, defined as the infimum
of the cardinalities of all $cs^*$-networks at $x$. -/
noncomputable def csStarCharacterAt (X : Type u) [TopologicalSpace X] (x : X) : Cardinal.{u} :=
  sInf {#𝒩 | (𝒩 : Set (Set X)) (_ : IsCsStarNetworkAt x 𝒩)}

/-- Definitional unfolding of `PaperLib.TopologicalSpace.csStarCharacterAt`. -/
lemma csStarCharacterAt_def (X : Type u) [TopologicalSpace X] (x : X) :
    csStarCharacterAt X x = sInf {#𝒩 | (𝒩 : Set (Set X)) (_ : IsCsStarNetworkAt x 𝒩)} := by
  rfl

/-- The defining cardinal set for `PaperLib.TopologicalSpace.csStarCharacterAt` is bounded
below. -/
theorem bddBelow_csStarCharacterAt_set (X : Type u) [TopologicalSpace X] (x : X) :
    BddBelow {#𝒩 | (𝒩 : Set (Set X)) (_ : IsCsStarNetworkAt x 𝒩)} :=
  OrderBot.bddBelow _

/-- The defining cardinal set for `PaperLib.TopologicalSpace.csStarCharacterAt` is nonempty,
witnessed by `Set.univ`. -/
theorem nonempty_csStarCharacterAt_set (X : Type u) [TopologicalSpace X] (x : X) :
    {#𝒩 | (𝒩 : Set (Set X)) (_ : IsCsStarNetworkAt x 𝒩)}.Nonempty :=
  ⟨#(Set.univ : Set (Set X)), Set.univ, isCsStarNetworkAt_univ x, rfl⟩

/-- Any $cs^*$-network $\mathcal{N}$ at $x \in X$ bounds
`PaperLib.TopologicalSpace.csStarCharacterAt X x` from above by $\#\mathcal{N}$. -/
lemma csStarCharacterAt_le_card_of_isCsStarNetworkAt {X : Type u} [TopologicalSpace X] {x : X}
    {𝒩 : Set (Set X)} (h𝒩 : IsCsStarNetworkAt x 𝒩) : csStarCharacterAt X x ≤ #𝒩 :=
  csInf_le (bddBelow_csStarCharacterAt_set X x) ⟨𝒩, h𝒩, rfl⟩

/-- Every point $x$ in a topological space $X$ admits a $cs^*$-network at $x$ whose cardinality
equals `PaperLib.TopologicalSpace.csStarCharacterAt X x`. -/
theorem exists_isCsStarNetworkAt_card_eq (X : Type u) [TopologicalSpace X] (x : X) :
    ∃ 𝒩 : Set (Set X), IsCsStarNetworkAt x 𝒩 ∧ #𝒩 = csStarCharacterAt X x :=
  let ⟨𝒩, h𝒩, hcard⟩ := csInf_mem (nonempty_csStarCharacterAt_set X x)
  ⟨𝒩, h𝒩, hcard⟩

/-- Threshold characterization of `PaperLib.TopologicalSpace.csStarCharacterAt`. -/
theorem csStarCharacterAt_le_iff {X : Type u} [TopologicalSpace X] {x : X}
    {κ : Cardinal.{u}} :
    csStarCharacterAt X x ≤ κ ↔ ∃ 𝒩 : Set (Set X), IsCsStarNetworkAt x 𝒩 ∧ #𝒩 ≤ κ := by
  refine ⟨fun h ↦ ?_, fun ⟨𝒩, h𝒩, hcard⟩ ↦
    (csStarCharacterAt_le_card_of_isCsStarNetworkAt h𝒩).trans hcard⟩
  obtain ⟨𝒩, h𝒩, hcard⟩ := exists_isCsStarNetworkAt_card_eq X x
  exact ⟨𝒩, h𝒩, hcard.trans_le h⟩

/-- Every $cs^*$-network at $x \in X$ is nonempty, so
`1 ≤ PaperLib.TopologicalSpace.csStarCharacterAt X x`. -/
theorem one_le_csStarCharacterAt (X : Type u) [TopologicalSpace X] (x : X) :
    1 ≤ csStarCharacterAt X x := by
  refine le_csInf (nonempty_csStarCharacterAt_set X x) ?_
  rintro _ ⟨𝒩, h𝒩, rfl⟩
  obtain ⟨N, hN, -⟩ := h𝒩 (fun _ ↦ x) tendsto_const_nhds Set.univ Filter.univ_mem
  exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨N, hN⟩⟩)

/-- For any topological space $X$ and point $x \in X$,
`0 < PaperLib.TopologicalSpace.csStarCharacterAt X x`. -/
theorem csStarCharacterAt_pos (X : Type u) [TopologicalSpace X] (x : X) :
    0 < csStarCharacterAt X x :=
  zero_lt_one.trans_le (one_le_csStarCharacterAt X x)

/-- A topological space $X$ has *countable $cs^*$-character at $x \in X$* if
`PaperLib.TopologicalSpace.csStarCharacterAt X x ≤ Cardinal.aleph0`. -/
def HasCountableCsStarCharacterAt (X : Type u) [TopologicalSpace X] (x : X) : Prop :=
  csStarCharacterAt X x ≤ Cardinal.aleph0

/-- Definitional unfolding of `PaperLib.TopologicalSpace.HasCountableCsStarCharacterAt`. -/
lemma hasCountableCsStarCharacterAt_def (X : Type u) [TopologicalSpace X] (x : X) :
    HasCountableCsStarCharacterAt X x = (csStarCharacterAt X x ≤ Cardinal.aleph0) := by
  rfl

/-- Unfolding equivalence for `PaperLib.TopologicalSpace.HasCountableCsStarCharacterAt`. -/
@[simp, grind =]
lemma hasCountableCsStarCharacterAt_iff {X : Type u} [TopologicalSpace X] {x : X} :
    HasCountableCsStarCharacterAt X x ↔ csStarCharacterAt X x ≤ Cardinal.aleph0 :=
  Iff.rfl

/-- Equivalence between `PaperLib.TopologicalSpace.HasCountableCsStarCharacterAt` and admitting a
countable $cs^*$-network at $x$. -/
theorem hasCountableCsStarCharacterAt_iff_exists_countable {X : Type u} [TopologicalSpace X]
    {x : X} :
    HasCountableCsStarCharacterAt X x ↔
      ∃ 𝒩 : Set (Set X), IsCsStarNetworkAt x 𝒩 ∧ 𝒩.Countable := by
  rw [hasCountableCsStarCharacterAt_iff, csStarCharacterAt_le_iff]
  refine ⟨fun ⟨𝒩, h𝒩, hcard⟩ ↦ ⟨𝒩, h𝒩, Cardinal.le_aleph0_iff_set_countable.mp hcard⟩,
    fun ⟨𝒩, h𝒩, hcnt⟩ ↦ ⟨𝒩, h𝒩, Cardinal.le_aleph0_iff_set_countable.mpr hcnt⟩⟩

/-- Given an $\omega^{\omega}$-base $\{U(\alpha)\}_{\alpha \in \mathbb{N}^{\mathbb{N}}}$ at
$x \in X$, the shifted slice intersections $\{D_{k+1}(\alpha) \mid k \in \mathbb{N},\,
\alpha \in \mathbb{N}^{\mathbb{N}}\}$ form a $cs^*$-network at $x$. -/
theorem isCsStarNetworkAt_omegaBaseSliceInter {X : Type*} [TopologicalSpace X] {x : X}
    {U : (ℕ → ℕ) → Set X} (hU_nhds : ∀ α, U α ∈ 𝓝 x) (hU_anti : Antitone U)
    (hU_base : ∀ V ∈ 𝓝 x, ∃ α, U α ⊆ V) :
    IsCsStarNetworkAt x
      {S : Set X | ∃ k : ℕ, ∃ α : ℕ → ℕ, S = omegaBaseSliceInter U (k + 1) α} := by
  intro u hu O hO
  obtain ⟨α, hαO⟩ := hU_base O hO
  have h_exists_inf : ∃ k : ℕ, {n : ℕ | u n ∈ omegaBaseSliceInter U (k + 1) α}.Infinite := by
    by_contra! hfin
    have hcomp_inf : ∀ k : ℕ, {n : ℕ | u n ∉ omegaBaseSliceInter U (k + 1) α}.Infinite :=
      fun k ↦ (hfin k).infinite_compl
    choose n hnu hnk using fun k ↦ (hcomp_inf k).exists_gt k
    have hβ_ex : ∀ k : ℕ, ∃ β ∈ omegaBaseIndexSlice (k + 1) α, u (n k) ∉ U β := by
      intro k
      have hnot : ¬ ∀ β ∈ omegaBaseIndexSlice (k + 1) α, u (n k) ∈ U β := by
        simpa only [mem_ofPred_eq, mem_omegaBaseSliceInter_iff] using hnu k
      push Not at hnot
      exact hnot
    choose β hβ_slice hβ_notMem using hβ_ex
    obtain ⟨γ, -, hγ_ge⟩ := exists_le_of_forall_mem_omegaBaseIndexSlice hβ_slice
    have hn_tendsto : Tendsto n atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hnk k).le) tendsto_id
    have hev : ∀ᶠ k in atTop, u (n k) ∈ U γ := (hu.comp hn_tendsto) (hU_nhds γ)
    obtain ⟨k, hk⟩ := hev.exists
    exact hβ_notMem k (hU_anti (hγ_ge k) hk)
  obtain ⟨k, hk⟩ := h_exists_inf
  refine ⟨omegaBaseSliceInter U (k + 1) α, ⟨k, α, rfl⟩, ?_,
    omegaBaseSliceInter_subset.trans hαO, hk⟩
  rw [mem_omegaBaseSliceInter_iff]
  intro β _
  exact mem_of_mem_nhds (hU_nhds β)

/-- If a topological space $X$ has an $\omega^{\omega}$-base at $x$, then its local
$cs^*$-character at $x$ is at most $\aleph_0$. -/
theorem csStarCharacterAt_le_aleph0_of_hasOmegaOmegaBaseAt {X : Type u} [TopologicalSpace X]
    {x : X} (hx : HasOmegaOmegaBaseAt X x) : csStarCharacterAt X x ≤ Cardinal.aleph0 := by
  obtain ⟨U, hU_nhds, hU_anti, hU_base⟩ := hx
  let 𝒟 : Set (Set X) :=
    {S : Set X | ∃ k : ℕ, ∃ α : ℕ → ℕ, S = omegaBaseSliceInter U (k + 1) α}
  have hnet : IsCsStarNetworkAt x 𝒟 :=
    isCsStarNetworkAt_omegaBaseSliceInter hU_nhds hU_anti hU_base
  have hcnt : 𝒟.Countable := countable_setOf_omegaBaseSliceInter_succ U
  exact (csStarCharacterAt_le_card_of_isCsStarNetworkAt hnet).trans
    (Cardinal.le_aleph0_iff_set_countable.mpr hcnt)

/-- Every point of a topological space with an $\omega^{\omega}$-base at that point has countable
$cs^*$-character. -/
theorem HasOmegaOmegaBaseAt.hasCountableCsStarCharacterAt {X : Type u} [TopologicalSpace X]
    {x : X} (hx : HasOmegaOmegaBaseAt X x) : HasCountableCsStarCharacterAt X x :=
  csStarCharacterAt_le_aleph0_of_hasOmegaOmegaBaseAt hx

/-- Every point of a first-countable topological space has countable $cs^*$-character. -/
theorem HasCountableCsStarCharacterAt.of_firstCountableTopology {X : Type u} [TopologicalSpace X]
    [FirstCountableTopology X] (x : X) : HasCountableCsStarCharacterAt X x :=
  (HasOmegaOmegaBaseAt.of_firstCountableTopology x).hasCountableCsStarCharacterAt

end CsStarNetwork

end TopologicalSpace

section CsStarInducing

open Cardinal PaperLib.TopologicalSpace

universe u

/-- Pullback of a local $cs^*$-network along a topological inducing map. -/
theorem Topology.IsInducing.isCsStarNetworkAt_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsInducing f) {x : X} {𝒩 : Set (Set Y)}
    (h𝒩 : IsCsStarNetworkAt (f x) 𝒩) :
    IsCsStarNetworkAt x ((fun N : Set Y ↦ f ⁻¹' N) '' 𝒩) := by
  intro u hu O hO
  rw [hf.nhds_eq_comap x, mem_comap] at hO
  obtain ⟨W, hW, hWO⟩ := hO
  have hfu : Tendsto (f ∘ u) atTop (𝓝 (f x)) := (hf.continuous.tendsto x).comp hu
  obtain ⟨N, hN𝒩, hfxN, hNW, hinf⟩ := h𝒩 (f ∘ u) hfu W hW
  exact ⟨f ⁻¹' N, ⟨N, hN𝒩, rfl⟩, hfxN, (preimage_mono hNW).trans hWO, hinf⟩

/-- Monotonicity of local $cs^*$-character under topological inducing maps between spaces in the
same universe. -/
theorem Topology.IsInducing.csStarCharacterAt_le {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsInducing f) (x : X) :
    csStarCharacterAt X x ≤ csStarCharacterAt Y (f x) := by
  obtain ⟨𝒩, h𝒩, hcard⟩ := exists_isCsStarNetworkAt_card_eq Y (f x)
  rw [← hcard]
  exact (csStarCharacterAt_le_card_of_isCsStarNetworkAt
    (PaperLib.Topology.IsInducing.isCsStarNetworkAt_preimage hf h𝒩)).trans mk_image_le

/-- Inducing-map pullback for countable local $cs^*$-character. -/
theorem Topology.IsInducing.hasCountableCsStarCharacterAt {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsInducing f) {x : X}
    (hy : HasCountableCsStarCharacterAt Y (f x)) : HasCountableCsStarCharacterAt X x :=
  (PaperLib.Topology.IsInducing.csStarCharacterAt_le hf x).trans hy

end CsStarInducing

namespace TopologicalSpace

section CsStarSubtype

universe u

/-- Subspace heredity for countable local $cs^*$-character. -/
theorem HasCountableCsStarCharacterAt.subtype {X : Type u} [TopologicalSpace X] {S : Set X}
    {x : S} (hx : HasCountableCsStarCharacterAt X x.1) : HasCountableCsStarCharacterAt S x :=
  PaperLib.Topology.IsInducing.hasCountableCsStarCharacterAt IsInducing.subtypeVal hx

end CsStarSubtype

end TopologicalSpace

namespace Homeomorph

section Transfer

open PaperLib.TopologicalSpace

/-- Homeomorphism invariance of local $\omega^{\omega}$-bases: $X$ has an $\omega^{\omega}$-base
at $x$ if and only if $Y$ has an $\omega^{\omega}$-base at $e(x)$. -/
theorem hasOmegaOmegaBaseAt_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : HasOmegaOmegaBaseAt X x ↔ HasOmegaOmegaBaseAt Y (e x) := by
  refine ⟨fun hx ↦ PaperLib.Topology.IsInducing.hasOmegaOmegaBaseAt e.symm.isInducing ?_,
    fun hy ↦ PaperLib.Topology.IsInducing.hasOmegaOmegaBaseAt e.isInducing hy⟩
  simpa only [e.symm_apply_apply] using hx

/-- Homeomorphism invariance of global $\omega^{\omega}$-bases. -/
theorem hasOmegaOmegaBase_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : HasOmegaOmegaBase X ↔ HasOmegaOmegaBase Y := by
  refine ⟨fun hX y ↦ ?_, fun hY x ↦ (hasOmegaOmegaBaseAt_iff e x).mpr (hY (e x))⟩
  simpa only [e.apply_symm_apply] using (hasOmegaOmegaBaseAt_iff e (e.symm y)).mp (hX _)

/-- Direct image under a homeomorphism $e : X \simeq_t Y$ maps a $cs^*$-network at $x$ to a
$cs^*$-network at $e(x)$. -/
theorem isCsStarNetworkAt_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} {𝒩 : Set (Set X)} (h𝒩 : IsCsStarNetworkAt x 𝒩) :
    IsCsStarNetworkAt (e x) ((Set.image e) '' 𝒩) := by
  intro v hv O hO
  have hev : Tendsto (e.symm ∘ v) atTop (𝓝 x) := by
    simpa only [e.symm_apply_apply] using (e.symm.continuous.tendsto (e x)).comp hv
  have hpre : e ⁻¹' O ∈ 𝓝 x := e.continuous.continuousAt.preimage_mem_nhds hO
  obtain ⟨N, hN𝒩, hxN, hNO, hinf⟩ := h𝒩 (e.symm ∘ v) hev (e ⁻¹' O) hpre
  refine ⟨e '' N, mem_image_of_mem _ hN𝒩, mem_image_of_mem e hxN, image_subset_iff.mpr hNO, ?_⟩
  have hset : {n : ℕ | v n ∈ e '' N} = {n : ℕ | (e.symm ∘ v) n ∈ N} := by
    ext n
    simp [e.image_eq_preimage_symm]
  rwa [hset]

private lemma image_symm_image_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (𝒩 : Set (Set X)) :
    (Set.image e.symm) '' ((Set.image e) '' 𝒩) = 𝒩 := by
  rw [← image_comp, (by ext s; simp : (Set.image e.symm ∘ Set.image e) = id), image_id]

/-- Under a homeomorphism $e : X \simeq_t Y$, `(Set.image e) '' 𝒩` is a $cs^*$-network at $e(x)$
if and only if $\mathcal{N}$ is a $cs^*$-network at $x$. -/
lemma isCsStarNetworkAt_image_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} {𝒩 : Set (Set X)} :
    IsCsStarNetworkAt (e x) ((Set.image e) '' 𝒩) ↔ IsCsStarNetworkAt x 𝒩 := by
  refine ⟨fun h ↦ ?_, isCsStarNetworkAt_image e⟩
  have heq : IsCsStarNetworkAt (e.symm (e x)) ((Set.image e.symm) '' ((Set.image e) '' 𝒩)) :=
    isCsStarNetworkAt_image e.symm h
  rwa [e.symm_apply_apply, image_symm_image_eq] at heq

universe u

/-- Upper bound for local $cs^*$-character under a homeomorphism between spaces in the same
universe. -/
lemma csStarCharacterAt_le {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : csStarCharacterAt Y (e x) ≤ csStarCharacterAt X x := by
  simpa only [e.symm_apply_apply] using
    PaperLib.Topology.IsInducing.csStarCharacterAt_le e.symm.isInducing (e x)

/-- Homeomorphic topological spaces in the same universe have equal local $cs^*$-character at
corresponding points. -/
theorem csStarCharacterAt_eq {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : csStarCharacterAt X x = csStarCharacterAt Y (e x) :=
  le_antisymm
    (by simpa only [e.symm_apply_apply] using csStarCharacterAt_le e.symm (e x))
    (csStarCharacterAt_le e x)

/-- Homeomorphism invariance of countable local $cs^*$-character. -/
theorem hasCountableCsStarCharacterAt_iff {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    HasCountableCsStarCharacterAt X x ↔ HasCountableCsStarCharacterAt Y (e x) := by
  simp only [TopologicalSpace.hasCountableCsStarCharacterAt_iff, csStarCharacterAt_eq e x]

end Transfer

end Homeomorph

namespace TopologicalSpace

section Witnesses

open Cardinal
open scoped OnePoint

/-- Positive witness: the real line $\mathbb{R}$ has an $\omega^{\omega}$-base at every point. -/
theorem hasOmegaOmegaBase_real : HasOmegaOmegaBase ℝ :=
  HasOmegaOmegaBase.of_firstCountableTopology

/-- Positive witness: every point $x \in \mathbb{R}$ has countable local $cs^*$-character. -/
theorem hasCountableCsStarCharacterAt_real (x : ℝ) : HasCountableCsStarCharacterAt ℝ x :=
  (hasOmegaOmegaBase_real x).hasCountableCsStarCharacterAt

/-- Non-vacuity witness: the full power set is a $cs^*$-network at $0 \in \mathbb{R}$. -/
theorem isCsStarNetworkAt_univ_real : IsCsStarNetworkAt (0 : ℝ) (Set.univ : Set (Set ℝ)) :=
  isCsStarNetworkAt_univ 0

/-- Non-tautology witness: the singleton family $\{(-1, 1)\}$ is not a $cs^*$-network at
$0 \in \mathbb{R}$. -/
theorem not_isCsStarNetworkAt_singleton_Ioo_real :
    ¬ IsCsStarNetworkAt (0 : ℝ) ({Set.Ioo (-1 : ℝ) 1} : Set (Set ℝ)) := by
  intro h
  have hO : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
  obtain ⟨N, hN, -, hNO, -⟩ := h (fun _ ↦ 0) tendsto_const_nhds _ hO
  rw [mem_singleton_iff] at hN
  subst hN
  have hmem : (3 / 4 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  linarith [(hNO hmem).2]

universe u

private lemma card_le_continuum_of_hasOmegaOmegaBaseAt {X : Type u} [TopologicalSpace X]
    {x : X} (hx : HasOmegaOmegaBaseAt X x) {S : Set X}
    (havoid : ∀ y ∈ S, ∃ V ∈ 𝓝 x, y ∉ V)
    (hcocount : ∀ U ∈ 𝓝 x, (S \ U).Countable) :
    #S ≤ Cardinal.aleph0 ^ Cardinal.aleph0 := by
  obtain ⟨U, hU_nhds, -, hU_base⟩ := hx
  have hβ : ∀ y : S, ∃ β : ℕ → ℕ, y.1 ∉ U β := fun y ↦ by
    obtain ⟨V, hV, hyV⟩ := havoid y.1 y.2
    obtain ⟨β, hβV⟩ := hU_base V hV
    exact ⟨β, fun hyU ↦ hyV (hβV hyU)⟩
  choose f hf using hβ
  have hcov : S ⊆ ⋃ β : ULift.{u} (ℕ → ℕ), (S \ U β.down) := fun y hy ↦
    mem_iUnion.mpr ⟨ULift.up (f ⟨y, hy⟩), hy, hf ⟨y, hy⟩⟩
  have hfun_card : #(ULift.{u} (ℕ → ℕ)) = Cardinal.aleph0 ^ Cardinal.aleph0 := by
    rw [Cardinal.mk_uLift, Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_nat,
      Cardinal.lift_aleph0, Cardinal.aleph0_power_aleph0, Cardinal.lift_continuum]
    exact Cardinal.aleph0_power_aleph0.symm
  calc
    #S ≤ #(⋃ β : ULift.{u} (ℕ → ℕ), (S \ U β.down)) := Cardinal.mk_le_mk_of_subset hcov
    _ ≤ Cardinal.sum (fun β : ULift.{u} (ℕ → ℕ) ↦ #(↥(S \ U β.down))) :=
      Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : ULift.{u} (ℕ → ℕ) ↦ Cardinal.aleph0) :=
      Cardinal.sum_le_sum _ _ fun β ↦ Cardinal.le_aleph0_iff_set_countable.mpr
        (hcocount (U β.down) (hU_nhds β.down))
    _ = #(ULift.{u} (ℕ → ℕ)) * Cardinal.aleph0 := Cardinal.sum_const' _ _
    _ = (Cardinal.aleph0 ^ Cardinal.aleph0) * Cardinal.aleph0 := by rw [hfun_card]
    _ = Cardinal.aleph0 ^ Cardinal.aleph0 := by
      rw [Cardinal.aleph0_power_aleph0, Cardinal.continuum_mul_aleph0]

/-- Negative witness on Alexandroff one-point compactifications: if $\alpha$ is a discrete space
with $\aleph_0^{\aleph_0} < \#\alpha$, then `OnePoint α` fails to have an
$\omega^{\omega}$-base at $\infty$. -/
theorem not_hasOmegaOmegaBaseAt_onePoint_infty {α : Type u} [TopologicalSpace α]
    [DiscreteTopology α] (hcard : Cardinal.aleph0 ^ Cardinal.aleph0 < #α) :
    ¬ HasOmegaOmegaBaseAt (OnePoint α) (∞ : OnePoint α) := by
  intro hx
  let S : Set (OnePoint α) := Set.range ((↑) : α → OnePoint α)
  have hS_card : #S = #α := Cardinal.mk_range_eq _ OnePoint.coe_injective
  have havoid : ∀ y ∈ S, ∃ V ∈ 𝓝 (∞ : OnePoint α), y ∉ V := by
    rintro _ ⟨a, rfl⟩
    refine ⟨(((↑) : α → OnePoint α) '' {a})ᶜ, ?_, ?_⟩
    · exact (OnePoint.isOpen_compl_image_coe.mpr
        ⟨isClosed_discrete _, isCompact_singleton⟩).mem_nhds
        (mem_compl OnePoint.infty_notMem_image_coe)
    · simp
  have hcocount : ∀ U ∈ 𝓝 (∞ : OnePoint α), (S \ U).Countable := by
    intro U hU
    obtain ⟨s, ⟨-, hs_cpt⟩, hsU⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hU
    have hs_fin : s.Finite := hs_cpt.finite DiscreteTopology.isDiscrete
    refine (hs_fin.image ((↑) : α → OnePoint α)).countable.mono ?_
    rintro _ ⟨⟨a, rfl⟩, haU⟩
    refine ⟨a, ?_, rfl⟩
    by_contra has
    exact haU (hsU (Or.inl ⟨a, has, rfl⟩))
  exact not_lt_of_ge (hS_card ▸ card_le_continuum_of_hasOmegaOmegaBaseAt hx havoid hcocount) hcard

/-- Negative witness: for any discrete space $\alpha$ with $\aleph_0^{\aleph_0} < \#\alpha$, the
one-point compactification `OnePoint α` does not have an $\omega^{\omega}$-base. -/
theorem not_hasOmegaOmegaBase_onePoint {α : Type u} [TopologicalSpace α] [DiscreteTopology α]
    (hcard : Cardinal.aleph0 ^ Cardinal.aleph0 < #α) : ¬ HasOmegaOmegaBase (OnePoint α) :=
  fun h ↦ not_hasOmegaOmegaBaseAt_onePoint_infty hcard (h ∞)

private lemma aleph0_power_aleph0_lt_mk_set_real :
    Cardinal.aleph0 ^ Cardinal.aleph0 < #(Set ℝ) := by
  rw [Cardinal.aleph0_power_aleph0, Cardinal.mk_set, Cardinal.mk_real]
  exact Cardinal.cantor Cardinal.continuum

/-- Concrete negative witness: `OnePoint (WithTopology (Set ℝ) ⊥)` does not have an
$\omega^{\omega}$-base at $\infty$. -/
theorem not_hasOmegaOmegaBaseAt_onePoint_discrete_set_real :
    ¬ HasOmegaOmegaBaseAt (OnePoint (WithTopology (Set ℝ) ⊥))
      (∞ : OnePoint (WithTopology (Set ℝ) ⊥)) := by
  have : DiscreteTopology (WithTopology (Set ℝ) ⊥) :=
    discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ trivial
  have hcard : Cardinal.aleph0 ^ Cardinal.aleph0 < #(WithTopology (Set ℝ) ⊥) := by
    rw [(WithTopology.equiv (Set ℝ) ⊥).cardinal_eq]
    exact aleph0_power_aleph0_lt_mk_set_real
  exact not_hasOmegaOmegaBaseAt_onePoint_infty hcard

/-- Concrete negative witness: `OnePoint (WithTopology (Set ℝ) ⊥)` does not have an
$\omega^{\omega}$-base. -/
theorem not_hasOmegaOmegaBase_onePoint_discrete_set_real :
    ¬ HasOmegaOmegaBase (OnePoint (WithTopology (Set ℝ) ⊥)) :=
  fun h ↦ not_hasOmegaOmegaBaseAt_onePoint_discrete_set_real (h ∞)

/-- Negative witness for the cofinite topology: if $\aleph_0^{\aleph_0} < \#\alpha$, then
`CofiniteTopology α` fails to have an $\omega^{\omega}$-base at every point. -/
theorem not_hasOmegaOmegaBaseAt_cofiniteTopology {α : Type u}
    (hcard : Cardinal.aleph0 ^ Cardinal.aleph0 < #α) (x : CofiniteTopology α) :
    ¬ HasOmegaOmegaBaseAt (CofiniteTopology α) x := by
  intro hx
  let S : Set (CofiniteTopology α) := {x}ᶜ
  have havoid : ∀ y ∈ S, ∃ V ∈ 𝓝 x, y ∉ V := fun y hy ↦
    ⟨{y}ᶜ, CofiniteTopology.mem_nhds_iff.mpr ⟨by simp [Ne.symm hy], by simp⟩, by simp⟩
  have hcocount : ∀ U ∈ 𝓝 x, (S \ U).Countable := fun U hU ↦
    (CofiniteTopology.mem_nhds_iff.mp hU).2.countable.mono fun _ hmem ↦ hmem.2
  have hle_compl : #S ≤ Cardinal.aleph0 ^ Cardinal.aleph0 :=
    card_le_continuum_of_hasOmegaOmegaBaseAt hx havoid hcocount
  have huniv : (Set.univ : Set (CofiniteTopology α)) ⊆ insert x S := fun y _ ↦ by
    rw [mem_insert_iff, mem_compl_iff, mem_singleton_iff]
    exact eq_or_ne y x
  have hle_alpha : #α ≤ Cardinal.aleph0 ^ Cardinal.aleph0 := by
    calc
      #α = #(CofiniteTopology α) := (CofiniteTopology.of).cardinal_eq
      _ = #(Set.univ : Set (CofiniteTopology α)) := Cardinal.mk_univ.symm
      _ ≤ #(insert x S : Set (CofiniteTopology α)) := Cardinal.mk_le_mk_of_subset huniv
      _ ≤ #S + 1 := Cardinal.mk_insert_le
      _ ≤ (Cardinal.aleph0 ^ Cardinal.aleph0) + 1 := by gcongr
      _ = Cardinal.aleph0 ^ Cardinal.aleph0 := by
        rw [Cardinal.aleph0_power_aleph0]
        simpa only [Nat.cast_one] using Cardinal.continuum_add_nat 1
  exact not_lt_of_ge hle_alpha hcard

/-- Concrete negative witness: `CofiniteTopology (Set ℝ)` does not have an
$\omega^{\omega}$-base. -/
theorem not_hasOmegaOmegaBase_cofiniteTopology_set_real :
    ¬ HasOmegaOmegaBase (CofiniteTopology (Set ℝ)) := by
  intro h
  have hcard : Cardinal.aleph0 ^ Cardinal.aleph0 < #(Set ℝ) := aleph0_power_aleph0_lt_mk_set_real
  exact not_hasOmegaOmegaBaseAt_cofiniteTopology hcard (CofiniteTopology.of (∅ : Set ℝ))
    (h (CofiniteTopology.of ∅))

end Witnesses

end TopologicalSpace

end PaperLib
