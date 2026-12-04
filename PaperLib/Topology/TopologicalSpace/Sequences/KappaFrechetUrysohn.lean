module

public import PaperLib.Topology.Compactness.Hemicompact
public import PaperLib.Topology.TopologicalSpace.Sequences.FrechetUrysohn
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.DenseEmbedding

import Mathlib.Topology.Algebra.Group.Neighborhood

/-!
# $\varkappa$-Fréchet–Urysohn, Strongly $\varkappa$-Fréchet–Urysohn, and Sequence Absorption

This module develops $\varkappa$-Fréchet–Urysohn spaces, strongly $\varkappa$-Fréchet–Urysohn
spaces, and families of subsets absorbing convergent sequences, together with their permanence
properties, topological group theorems, inductive-limit and hemicompact absorption criteria, and
Hausdorff separation witnesses.

## Main definitions

- `PaperLib.KappaFrechetUrysohnAt`, `PaperLib.KappaFrechetUrysohnSpace`: pointwise and global
  $\varkappa$-Fréchet–Urysohn properties (approximating closure points of open sets by sequences).
- `PaperLib.StronglyKappaFrechetUrysohnAt`, `PaperLib.StronglyKappaFrechetUrysohnSpace`: pointwise
  and global strongly $\varkappa$-Fréchet–Urysohn properties (diagonalizing antitone sequences of
  open sets).
- `PaperLib.AbsorbsConvergentSeqs`, `PaperLib.AbsorbsConvergentSeqsIndexed`: unindexed and indexed
  families of subsets absorbing all convergent sequences.
- `PaperLib.ArensFort`: the countable Hausdorff Arens–Fort space on $\mathbb{N} \times \mathbb{N}$
  with points `PaperLib.ArensFort.pt`, non-isolated origin `PaperLib.ArensFort.origin`, and
  topology `PaperLib.instTopologicalSpaceArensFort`.

## Main results

- **Implication hierarchy**: `PaperLib.FrechetUrysohnSpace.toKappaFrechetUrysohnSpace`,
  `PaperLib.StronglyFrechetUrysohnSpace.toStronglyKappaFrechetUrysohnSpace`, and
  `PaperLib.StronglyKappaFrechetUrysohnSpace.toKappaFrechetUrysohnSpace`.
- **Permanence**: `PaperLib.Topology.IsInducing.*`,
  `PaperLib.Topology.IsOpenEmbedding.*`, `PaperLib.IsOpen.*`, `PaperLib.IsOpenMap.*`,
  `PaperLib.Topology.IsDenseInducing.*`, and `PaperLib.Homeomorph.*_iff`.
- **Subsequence extraction**: `PaperLib.StronglyKappaFrechetUrysohnAt.exists_strictMono_tendsto`.
- **Topological groups**:
  `PaperLib.TopologicalGroup.stronglyKappaFrechetUrysohnSpace_of_kappaFrechetUrysohnSpace`,
  `PaperLib.TopologicalGroup.stronglyKappaFrechetUrysohnSpace_iff_kappaFrechetUrysohnSpace`, and
  `PaperLib.TopologicalGroup.exists_mem_nhds_one_of_absorbsConvergentSeqs` (with additive
  `PaperLib.TopologicalAddGroup.*` counterparts via `@[to_additive]`).
- **Sequence absorption**: `PaperLib.AbsorbsConvergentSeqs.mono_topology`,
  `PaperLib.AbsorbsConvergentSeqs.inter_subtype`,
  `PaperLib.absorbsConvergentSeqsIndexed_of_inductiveLimit`, and
  `PaperLib.HemicompactSpace.absorbsConvergentSeqsIndexed`.
- **Witnesses**: `PaperLib.kappaFrechetUrysohnSpace_real`,
  `PaperLib.stronglyKappaFrechetUrysohnSpace_real`,
  `PaperLib.CountableIntervalStar.absorbsConvergentSeqsIndexed_finBouquet`,
  `PaperLib.instKappaFrechetUrysohnSpaceSeqFan`,
  `PaperLib.not_stronglyKappaFrechetUrysohnSpace_seqFan`,
  `PaperLib.exists_t2Space_kappaFrechetUrysohnSpace_not_stronglyKappaFrechetUrysohnSpace`,
  `PaperLib.instT2SpaceArensFort`, `PaperLib.not_kappaFrechetUrysohnSpace_arensFort`, and
  `PaperLib.exists_t2Space_countable_not_kappaFrechetUrysohnSpace`.

## References

- A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*,
  Atlantis Press, Paris, 2008, DOI `10.2991/978-94-91216-35-0`.
- M. Sakai, *$\kappa$-Fréchet Urysohn property of $C_k(X)$*,
  Topology and its Applications **154** (2006), no. 7, 1516–1520,
  DOI `10.1016/j.topol.2005.10.014`.
- L. A. Steen and J. A. Seebach, *Counterexamples in Topology*, 2nd ed.,
  Springer-Verlag, New York, 1978, DOI `10.1007/978-1-4612-6290-9`.
-/

public section

open Filter Function Set Topology

namespace PaperLib

section Definitions

/-- A topological space $X$ is **$\varkappa$-Fréchet–Urysohn at $x \in X$** if every open subset
$U \subseteq X$ with $x \in \overline{U}$ contains a sequence converging to $x$. -/
def KappaFrechetUrysohnAt (X : Type*) [TopologicalSpace X] (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ closure U →
    ∃ u : ℕ → X, (∀ n, u n ∈ U) ∧ Tendsto u atTop (𝓝 x)

/-- Definitional unfolding of `KappaFrechetUrysohnAt`. -/
theorem kappaFrechetUrysohnAt_def (X : Type*) [TopologicalSpace X] (x : X) :
    KappaFrechetUrysohnAt X x =
      (∀ U : Set X, IsOpen U → x ∈ closure U →
        ∃ u : ℕ → X, (∀ n, u n ∈ U) ∧ Tendsto u atTop (𝓝 x)) := by
  rfl

/-- Characterization of `KappaFrechetUrysohnAt`. -/
theorem kappaFrechetUrysohnAt_iff {X : Type*} [TopologicalSpace X] {x : X} :
    KappaFrechetUrysohnAt X x ↔
      ∀ U : Set X, IsOpen U → x ∈ closure U →
        ∃ u : ℕ → X, (∀ n, u n ∈ U) ∧ Tendsto u atTop (𝓝 x) :=
  Iff.rfl

/-- A topological space $X$ is a **$\varkappa$-Fréchet–Urysohn space** if it is
$\varkappa$-Fréchet–Urysohn at every point. -/
class KappaFrechetUrysohnSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every point of $X$ satisfies `KappaFrechetUrysohnAt`. -/
  kappaFrechetUrysohnAt : ∀ x : X, KappaFrechetUrysohnAt X x

/-- A space is `KappaFrechetUrysohnSpace` iff it is $\varkappa$-Fréchet–Urysohn at every
point. -/
theorem kappaFrechetUrysohnSpace_iff_forall_kappaFrechetUrysohnAt
    {X : Type*} [TopologicalSpace X] :
    KappaFrechetUrysohnSpace X ↔ ∀ x : X, KappaFrechetUrysohnAt X x :=
  ⟨fun h ↦ h.kappaFrechetUrysohnAt, fun h ↦ ⟨h⟩⟩

/-- Characterization of `KappaFrechetUrysohnSpace`. -/
theorem kappaFrechetUrysohnSpace_iff {X : Type*} [TopologicalSpace X] :
    KappaFrechetUrysohnSpace X ↔
      ∀ (x : X) (U : Set X), IsOpen U → x ∈ closure U →
        ∃ u : ℕ → X, (∀ n, u n ∈ U) ∧ Tendsto u atTop (𝓝 x) :=
  ⟨fun h ↦ h.kappaFrechetUrysohnAt, fun h ↦ ⟨h⟩⟩

/-- A topological space $X$ is **strongly $\varkappa$-Fréchet–Urysohn at $x \in X$** if for every
antitone sequence $(U_n)_{n \in \mathbb{N}}$ of open subsets with
$x \in \bigcap_{n \in \mathbb{N}} \overline{U_n}$, there exists $u_n \in U_n$ converging to $x$. -/
def StronglyKappaFrechetUrysohnAt (X : Type*) [TopologicalSpace X] (x : X) : Prop :=
  ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → Antitone U → (∀ n, x ∈ closure (U n)) →
    ∃ u : ℕ → X, (∀ n, u n ∈ U n) ∧ Tendsto u atTop (𝓝 x)

/-- Definitional unfolding of `StronglyKappaFrechetUrysohnAt`. -/
theorem stronglyKappaFrechetUrysohnAt_def (X : Type*) [TopologicalSpace X] (x : X) :
    StronglyKappaFrechetUrysohnAt X x =
      (∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → Antitone U → (∀ n, x ∈ closure (U n)) →
        ∃ u : ℕ → X, (∀ n, u n ∈ U n) ∧ Tendsto u atTop (𝓝 x)) := by
  rfl

/-- Characterization of `StronglyKappaFrechetUrysohnAt`. -/
theorem stronglyKappaFrechetUrysohnAt_iff {X : Type*} [TopologicalSpace X] {x : X} :
    StronglyKappaFrechetUrysohnAt X x ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → Antitone U → (∀ n, x ∈ closure (U n)) →
        ∃ u : ℕ → X, (∀ n, u n ∈ U n) ∧ Tendsto u atTop (𝓝 x) :=
  Iff.rfl

/-- A topological space $X$ is a **strongly $\varkappa$-Fréchet–Urysohn space** if it is
strongly $\varkappa$-Fréchet–Urysohn at every point. -/
class StronglyKappaFrechetUrysohnSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every point of $X$ satisfies `StronglyKappaFrechetUrysohnAt`. -/
  stronglyKappaFrechetUrysohnAt : ∀ x : X, StronglyKappaFrechetUrysohnAt X x

/-- A space is `StronglyKappaFrechetUrysohnSpace` iff it is strongly
$\varkappa$-Fréchet–Urysohn at every point. -/
theorem stronglyKappaFrechetUrysohnSpace_iff_forall_stronglyKappaFrechetUrysohnAt
    {X : Type*} [TopologicalSpace X] :
    StronglyKappaFrechetUrysohnSpace X ↔ ∀ x : X, StronglyKappaFrechetUrysohnAt X x :=
  ⟨fun h ↦ h.stronglyKappaFrechetUrysohnAt, fun h ↦ ⟨h⟩⟩

/-- Characterization of `StronglyKappaFrechetUrysohnSpace`. -/
theorem stronglyKappaFrechetUrysohnSpace_iff {X : Type*} [TopologicalSpace X] :
    StronglyKappaFrechetUrysohnSpace X ↔
      ∀ (x : X) (U : ℕ → Set X), (∀ n, IsOpen (U n)) → Antitone U →
        (∀ n, x ∈ closure (U n)) → ∃ u : ℕ → X, (∀ n, u n ∈ U n) ∧ Tendsto u atTop (𝓝 x) :=
  ⟨fun h ↦ h.stronglyKappaFrechetUrysohnAt, fun h ↦ ⟨h⟩⟩

/-- A family $\mathcal{F}$ of subsets of a topological space $X$ **absorbs convergent sequences**
if every convergent sequence in $X$ has its range contained in some member $F \in \mathcal{F}$. -/
def AbsorbsConvergentSeqs (X : Type*) [TopologicalSpace X] (ℱ : Set (Set X)) : Prop :=
  ∀ u : ℕ → X, ∀ x : X, Tendsto u atTop (𝓝 x) → ∃ F ∈ ℱ, Set.range u ⊆ F

/-- Definitional unfolding of `AbsorbsConvergentSeqs`. -/
theorem absorbsConvergentSeqs_def (X : Type*) [TopologicalSpace X] (ℱ : Set (Set X)) :
    AbsorbsConvergentSeqs X ℱ =
      (∀ u : ℕ → X, ∀ x : X, Tendsto u atTop (𝓝 x) → ∃ F ∈ ℱ, Set.range u ⊆ F) := by
  rfl

/-- Characterization of `AbsorbsConvergentSeqs`. -/
theorem absorbsConvergentSeqs_iff {X : Type*} [TopologicalSpace X] {ℱ : Set (Set X)} :
    AbsorbsConvergentSeqs X ℱ ↔
      ∀ u : ℕ → X, ∀ x : X, Tendsto u atTop (𝓝 x) → ∃ F ∈ ℱ, Set.range u ⊆ F :=
  Iff.rfl

/-- An indexed family $(F_i)_{i \in \iota}$ of subsets of a topological space $X$ **absorbs
convergent sequences** if every convergent sequence in $X$ has its range contained in $F_i$ for
some $i \in \iota$. -/
def AbsorbsConvergentSeqsIndexed {ι : Type*} (X : Type*) [TopologicalSpace X]
    (F : ι → Set X) : Prop :=
  ∀ u : ℕ → X, ∀ x : X, Tendsto u atTop (𝓝 x) → ∃ i : ι, Set.range u ⊆ F i

/-- Definitional unfolding of `AbsorbsConvergentSeqsIndexed`. -/
theorem absorbsConvergentSeqsIndexed_def {ι : Type*} (X : Type*) [TopologicalSpace X]
    (F : ι → Set X) :
    AbsorbsConvergentSeqsIndexed X F =
      (∀ u : ℕ → X, ∀ x : X, Tendsto u atTop (𝓝 x) → ∃ i : ι, Set.range u ⊆ F i) := by
  rfl

/-- Characterization of `AbsorbsConvergentSeqsIndexed`. -/
theorem absorbsConvergentSeqsIndexed_iff {ι : Type*} {X : Type*} [TopologicalSpace X]
    {F : ι → Set X} :
    AbsorbsConvergentSeqsIndexed X F ↔
      ∀ u : ℕ → X, ∀ x : X, Tendsto u atTop (𝓝 x) → ∃ i : ι, Set.range u ⊆ F i :=
  Iff.rfl

/-- An indexed family absorbs convergent sequences iff its range does. -/
theorem absorbsConvergentSeqsIndexed_iff_absorbsConvergentSeqs_range {ι : Type*} {X : Type*}
    [TopologicalSpace X] {F : ι → Set X} :
    AbsorbsConvergentSeqsIndexed X F ↔ AbsorbsConvergentSeqs X (Set.range F) := by
  simp only [absorbsConvergentSeqsIndexed_iff, absorbsConvergentSeqs_iff, mem_range,
    exists_exists_eq_and]

end Definitions

/-! ### Implication chain -/

section Implications

variable {X : Type*} [TopologicalSpace X]

/-- Fréchet–Urysohn at $x$ implies $\varkappa$-Fréchet–Urysohn at $x$. -/
theorem FrechetUrysohnAt.kappaFrechetUrysohnAt {x : X} (hx : FrechetUrysohnAt X x) :
    KappaFrechetUrysohnAt X x :=
  fun U _ hU ↦ frechetUrysohnAt_iff.mp hx U hU

/-- Every `FrechetUrysohnSpace` is a `KappaFrechetUrysohnSpace`. -/
instance (priority := 100) FrechetUrysohnSpace.toKappaFrechetUrysohnSpace
    [FrechetUrysohnSpace X] : KappaFrechetUrysohnSpace X :=
  ⟨fun x ↦ (FrechetUrysohnSpace.frechetUrysohnAt x).kappaFrechetUrysohnAt⟩

/-- Strongly Fréchet–Urysohn at $x$ implies strongly $\varkappa$-Fréchet–Urysohn at $x$. -/
theorem StronglyFrechetUrysohnAt.stronglyKappaFrechetUrysohnAt {x : X}
    (hx : StronglyFrechetUrysohnAt X x) : StronglyKappaFrechetUrysohnAt X x :=
  fun U _ hU_anti hU_cl ↦ stronglyFrechetUrysohnAt_iff.mp hx U hU_anti hU_cl

/-- Every `StronglyFrechetUrysohnSpace` is a `StronglyKappaFrechetUrysohnSpace`. -/
instance (priority := 100) StronglyFrechetUrysohnSpace.toStronglyKappaFrechetUrysohnSpace
    [StronglyFrechetUrysohnSpace X] : StronglyKappaFrechetUrysohnSpace X :=
  ⟨fun x ↦ (StronglyFrechetUrysohnSpace.stronglyFrechetUrysohnAt x).stronglyKappaFrechetUrysohnAt⟩

/-- Strongly $\varkappa$-Fréchet–Urysohn at $x$ implies $\varkappa$-Fréchet–Urysohn at $x$. -/
theorem StronglyKappaFrechetUrysohnAt.kappaFrechetUrysohnAt {x : X}
    (hx : StronglyKappaFrechetUrysohnAt X x) : KappaFrechetUrysohnAt X x :=
  fun U hUo hUcl ↦ hx (fun _ ↦ U) (fun _ ↦ hUo) antitone_const (fun _ ↦ hUcl)

/-- Every `StronglyKappaFrechetUrysohnSpace` is a `KappaFrechetUrysohnSpace`. -/
instance (priority := 100) StronglyKappaFrechetUrysohnSpace.toKappaFrechetUrysohnSpace
    [StronglyKappaFrechetUrysohnSpace X] : KappaFrechetUrysohnSpace X :=
  ⟨fun x ↦ (StronglyKappaFrechetUrysohnSpace.stronglyKappaFrechetUrysohnAt x).kappaFrechetUrysohnAt⟩

end Implications

/-! ### Open inducing, dense inducing, open maps, and homeomorphism permanence -/

section Permanence

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An open inducing map pulls back `KappaFrechetUrysohnAt`. -/
theorem Topology.IsInducing.kappaFrechetUrysohnAt_of_isOpenMap {f : X → Y}
    (hf : _root_.Topology.IsInducing f) (hf_open : IsOpenMap f) {x : X}
    (hx : KappaFrechetUrysohnAt Y (f x)) : KappaFrechetUrysohnAt X x := by
  intro U hUo hxU
  obtain ⟨v, hv_mem, hv_lim⟩ := hx (f '' U) (hf_open U hUo)
    (image_closure_subset_closure_image hf.continuous ⟨x, hxU, rfl⟩)
  choose u hu_mem huv using hv_mem
  refine ⟨u, hu_mem, hf.tendsto_nhds_iff.mpr ?_⟩
  simpa only [Function.comp_def, huv] using hv_lim

/-- An open inducing map pulls back `KappaFrechetUrysohnSpace`. -/
theorem Topology.IsInducing.kappaFrechetUrysohnSpace_of_isOpenMap [KappaFrechetUrysohnSpace Y]
    {f : X → Y} (hf : _root_.Topology.IsInducing f) (hf_open : IsOpenMap f) :
    KappaFrechetUrysohnSpace X :=
  ⟨fun x ↦ PaperLib.Topology.IsInducing.kappaFrechetUrysohnAt_of_isOpenMap hf hf_open
    (KappaFrechetUrysohnSpace.kappaFrechetUrysohnAt (f x))⟩

/-- An open inducing map pulls back `StronglyKappaFrechetUrysohnAt`. -/
theorem Topology.IsInducing.stronglyKappaFrechetUrysohnAt_of_isOpenMap {f : X → Y}
    (hf : _root_.Topology.IsInducing f) (hf_open : IsOpenMap f) {x : X}
    (hx : StronglyKappaFrechetUrysohnAt Y (f x)) : StronglyKappaFrechetUrysohnAt X x := by
  intro U hUo hU_anti hxU
  obtain ⟨v, hv_mem, hv_lim⟩ := hx (fun n ↦ f '' U n) (fun n ↦ hf_open (U n) (hUo n))
    (fun _ _ hmn ↦ image_mono (hU_anti hmn))
    (fun n ↦ image_closure_subset_closure_image hf.continuous ⟨x, hxU n, rfl⟩)
  choose u hu_mem huv using hv_mem
  refine ⟨u, hu_mem, hf.tendsto_nhds_iff.mpr ?_⟩
  simpa only [Function.comp_def, huv] using hv_lim

/-- An open inducing map pulls back `StronglyKappaFrechetUrysohnSpace`. -/
theorem Topology.IsInducing.stronglyKappaFrechetUrysohnSpace_of_isOpenMap
    [StronglyKappaFrechetUrysohnSpace Y] {f : X → Y} (hf : _root_.Topology.IsInducing f)
    (hf_open : IsOpenMap f) : StronglyKappaFrechetUrysohnSpace X :=
  ⟨fun x ↦ PaperLib.Topology.IsInducing.stronglyKappaFrechetUrysohnAt_of_isOpenMap hf hf_open
    (StronglyKappaFrechetUrysohnSpace.stronglyKappaFrechetUrysohnAt (f x))⟩

/-- A surjective inducing map pushes forward `KappaFrechetUrysohnSpace`. -/
theorem Topology.IsInducing.kappaFrechetUrysohnSpace_of_surjective [KappaFrechetUrysohnSpace X]
    {f : X → Y} (hf : _root_.Topology.IsInducing f) (hsurj : Surjective f) :
    KappaFrechetUrysohnSpace Y :=
  ⟨fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    intro V hVo hfx
    have hx_cl : x ∈ closure (f ⁻¹' V) := by
      rw [hf.closure_eq_preimage_closure_image, mem_preimage]
      refine closure_mono (fun z hz ↦ ?_) hfx
      obtain ⟨w, rfl⟩ := hsurj z
      exact ⟨w, hz, rfl⟩
    obtain ⟨u, hu_mem, hu_lim⟩ := KappaFrechetUrysohnSpace.kappaFrechetUrysohnAt x
      (f ⁻¹' V) (hVo.preimage hf.continuous) hx_cl
    exact ⟨f ∘ u, hu_mem, (hf.continuous.tendsto x).comp hu_lim⟩⟩

/-- A surjective inducing map pushes forward `StronglyKappaFrechetUrysohnSpace`. -/
theorem Topology.IsInducing.stronglyKappaFrechetUrysohnSpace_of_surjective
    [StronglyKappaFrechetUrysohnSpace X] {f : X → Y} (hf : _root_.Topology.IsInducing f)
    (hsurj : Surjective f) : StronglyKappaFrechetUrysohnSpace Y :=
  ⟨fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    intro V hVo hV_anti hfx
    have hx_cl : ∀ n, x ∈ closure (f ⁻¹' V n) := fun n ↦ by
      rw [hf.closure_eq_preimage_closure_image, mem_preimage]
      refine closure_mono (fun z hz ↦ ?_) (hfx n)
      obtain ⟨w, rfl⟩ := hsurj z
      exact ⟨w, hz, rfl⟩
    obtain ⟨u, hu_mem, hu_lim⟩ :=
      StronglyKappaFrechetUrysohnSpace.stronglyKappaFrechetUrysohnAt x
        (fun n ↦ f ⁻¹' V n) (fun n ↦ (hVo n).preimage hf.continuous)
        (fun _ _ hmn ↦ preimage_mono (hV_anti hmn)) hx_cl
    exact ⟨f ∘ u, hu_mem, (hf.continuous.tendsto x).comp hu_lim⟩⟩

/-- Open embeddings pull back `KappaFrechetUrysohnAt`. -/
theorem Topology.IsOpenEmbedding.kappaFrechetUrysohnAt {f : X → Y}
    (hf : _root_.Topology.IsOpenEmbedding f) {x : X} (hx : KappaFrechetUrysohnAt Y (f x)) :
    KappaFrechetUrysohnAt X x :=
  PaperLib.Topology.IsInducing.kappaFrechetUrysohnAt_of_isOpenMap hf.isInducing hf.isOpenMap hx

/-- Open embeddings pull back `KappaFrechetUrysohnSpace`. -/
theorem Topology.IsOpenEmbedding.kappaFrechetUrysohnSpace [KappaFrechetUrysohnSpace Y]
    {f : X → Y} (hf : _root_.Topology.IsOpenEmbedding f) : KappaFrechetUrysohnSpace X :=
  PaperLib.Topology.IsInducing.kappaFrechetUrysohnSpace_of_isOpenMap hf.isInducing hf.isOpenMap

/-- Open embeddings pull back `StronglyKappaFrechetUrysohnAt`. -/
theorem Topology.IsOpenEmbedding.stronglyKappaFrechetUrysohnAt {f : X → Y}
    (hf : _root_.Topology.IsOpenEmbedding f) {x : X} (hx : StronglyKappaFrechetUrysohnAt Y (f x)) :
    StronglyKappaFrechetUrysohnAt X x :=
  PaperLib.Topology.IsInducing.stronglyKappaFrechetUrysohnAt_of_isOpenMap
    hf.isInducing hf.isOpenMap hx

/-- Open embeddings pull back `StronglyKappaFrechetUrysohnSpace`. -/
theorem Topology.IsOpenEmbedding.stronglyKappaFrechetUrysohnSpace
    [StronglyKappaFrechetUrysohnSpace Y] {f : X → Y} (hf : _root_.Topology.IsOpenEmbedding f) :
    StronglyKappaFrechetUrysohnSpace X :=
  PaperLib.Topology.IsInducing.stronglyKappaFrechetUrysohnSpace_of_isOpenMap
    hf.isInducing hf.isOpenMap

/-- Every open subspace of a `KappaFrechetUrysohnSpace` is a `KappaFrechetUrysohnSpace`. -/
theorem IsOpen.kappaFrechetUrysohnSpace [KappaFrechetUrysohnSpace X] {U : Set X}
    (hU : IsOpen U) : KappaFrechetUrysohnSpace U :=
  PaperLib.Topology.IsOpenEmbedding.kappaFrechetUrysohnSpace hU.isOpenEmbedding_subtypeVal

/-- Every open subspace of a `StronglyKappaFrechetUrysohnSpace` is a
`StronglyKappaFrechetUrysohnSpace`. -/
theorem IsOpen.stronglyKappaFrechetUrysohnSpace [StronglyKappaFrechetUrysohnSpace X] {U : Set X}
    (hU : IsOpen U) : StronglyKappaFrechetUrysohnSpace U :=
  PaperLib.Topology.IsOpenEmbedding.stronglyKappaFrechetUrysohnSpace hU.isOpenEmbedding_subtypeVal

/-- A dense inducing map pushes forward `KappaFrechetUrysohnAt` to points in its image. -/
theorem Topology.IsDenseInducing.kappaFrechetUrysohnAt {f : X → Y}
    (hf : _root_.IsDenseInducing f) {x : X} (hx : KappaFrechetUrysohnAt X x) :
    KappaFrechetUrysohnAt Y (f x) := by
  intro V hVo hfx
  have hx_cl : x ∈ closure (f ⁻¹' V) := by
    rw [hf.isInducing.closure_eq_preimage_closure_image, mem_preimage]
    have hcl := closure_mono (hf.dense.subset_closure_image_preimage_of_isOpen hVo) hfx
    rwa [closure_closure] at hcl
  obtain ⟨u, hu_mem, hu_lim⟩ := hx (f ⁻¹' V) (hVo.preimage hf.continuous) hx_cl
  exact ⟨f ∘ u, hu_mem, (hf.continuous.tendsto x).comp hu_lim⟩

/-- A surjective dense inducing map pushes forward `KappaFrechetUrysohnSpace`. -/
theorem Topology.IsDenseInducing.kappaFrechetUrysohnSpace_of_surjective [KappaFrechetUrysohnSpace X]
    {f : X → Y} (hf : _root_.IsDenseInducing f) (hsurj : Surjective f) :
    KappaFrechetUrysohnSpace Y :=
  PaperLib.Topology.IsInducing.kappaFrechetUrysohnSpace_of_surjective hf.isInducing hsurj

/-- A dense inducing map pushes forward `StronglyKappaFrechetUrysohnAt` to points in its
image. -/
theorem Topology.IsDenseInducing.stronglyKappaFrechetUrysohnAt {f : X → Y}
    (hf : _root_.IsDenseInducing f) {x : X} (hx : StronglyKappaFrechetUrysohnAt X x) :
    StronglyKappaFrechetUrysohnAt Y (f x) := by
  intro V hVo hV_anti hfx
  have hx_cl : ∀ n, x ∈ closure (f ⁻¹' V n) := fun n ↦ by
    rw [hf.isInducing.closure_eq_preimage_closure_image, mem_preimage]
    have hcl := closure_mono (hf.dense.subset_closure_image_preimage_of_isOpen (hVo n)) (hfx n)
    rwa [closure_closure] at hcl
  obtain ⟨u, hu_mem, hu_lim⟩ := hx (fun n ↦ f ⁻¹' V n)
    (fun n ↦ (hVo n).preimage hf.continuous) (fun _ _ hmn ↦ preimage_mono (hV_anti hmn)) hx_cl
  exact ⟨f ∘ u, hu_mem, (hf.continuous.tendsto x).comp hu_lim⟩

/-- A surjective dense inducing map pushes forward `StronglyKappaFrechetUrysohnSpace`. -/
theorem Topology.IsDenseInducing.stronglyKappaFrechetUrysohnSpace_of_surjective
    [StronglyKappaFrechetUrysohnSpace X] {f : X → Y} (hf : _root_.IsDenseInducing f)
    (hsurj : Surjective f) : StronglyKappaFrechetUrysohnSpace Y :=
  PaperLib.Topology.IsInducing.stronglyKappaFrechetUrysohnSpace_of_surjective hf.isInducing hsurj

/-- Continuous open maps push forward `KappaFrechetUrysohnAt`. -/
theorem IsOpenMap.kappaFrechetUrysohnAt {f : X → Y} (hf_cont : Continuous f)
    (hf_open : IsOpenMap f) {x : X} (hx : KappaFrechetUrysohnAt X x) :
    KappaFrechetUrysohnAt Y (f x) := by
  intro V hVo hfx
  have hx_cl : x ∈ closure (f ⁻¹' V) := mem_closure_iff_nhds.mpr fun W hW ↦ by
    obtain ⟨W₀, hW₀W, hW₀o, hxW₀⟩ := mem_nhds_iff.mp hW
    obtain ⟨y, hyfW₀, hyV⟩ := mem_closure_iff_nhds.mp hfx (f '' W₀)
      ((hf_open W₀ hW₀o).mem_nhds ⟨x, hxW₀, rfl⟩)
    obtain ⟨z, hzW₀, rfl⟩ := hyfW₀
    exact ⟨z, hW₀W hzW₀, hyV⟩
  obtain ⟨u, hu_mem, hu_lim⟩ := hx (f ⁻¹' V) (hVo.preimage hf_cont) hx_cl
  exact ⟨f ∘ u, hu_mem, (hf_cont.tendsto x).comp hu_lim⟩

/-- Surjective continuous open maps push forward `KappaFrechetUrysohnSpace`. -/
theorem IsOpenMap.kappaFrechetUrysohnSpace_of_surjective [KappaFrechetUrysohnSpace X]
    {f : X → Y} (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hsurj : Surjective f) :
    KappaFrechetUrysohnSpace Y :=
  ⟨fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    exact PaperLib.IsOpenMap.kappaFrechetUrysohnAt hf_cont hf_open
      (KappaFrechetUrysohnSpace.kappaFrechetUrysohnAt x)⟩

/-- Continuous open maps push forward `StronglyKappaFrechetUrysohnAt`. -/
theorem IsOpenMap.stronglyKappaFrechetUrysohnAt {f : X → Y} (hf_cont : Continuous f)
    (hf_open : IsOpenMap f) {x : X} (hx : StronglyKappaFrechetUrysohnAt X x) :
    StronglyKappaFrechetUrysohnAt Y (f x) := by
  intro V hVo hV_anti hfx
  have hx_cl : ∀ n, x ∈ closure (f ⁻¹' V n) := fun n ↦
    mem_closure_iff_nhds.mpr fun W hW ↦ by
      obtain ⟨W₀, hW₀W, hW₀o, hxW₀⟩ := mem_nhds_iff.mp hW
      obtain ⟨y, hyfW₀, hyV⟩ := mem_closure_iff_nhds.mp (hfx n) (f '' W₀)
        ((hf_open W₀ hW₀o).mem_nhds ⟨x, hxW₀, rfl⟩)
      obtain ⟨z, hzW₀, rfl⟩ := hyfW₀
      exact ⟨z, hW₀W hzW₀, hyV⟩
  obtain ⟨u, hu_mem, hu_lim⟩ := hx (fun n ↦ f ⁻¹' V n)
    (fun n ↦ (hVo n).preimage hf_cont) (fun _ _ hmn ↦ preimage_mono (hV_anti hmn)) hx_cl
  exact ⟨f ∘ u, hu_mem, (hf_cont.tendsto x).comp hu_lim⟩

/-- Surjective continuous open maps push forward `StronglyKappaFrechetUrysohnSpace`. -/
theorem IsOpenMap.stronglyKappaFrechetUrysohnSpace_of_surjective
    [StronglyKappaFrechetUrysohnSpace X] {f : X → Y} (hf_cont : Continuous f)
    (hf_open : IsOpenMap f) (hsurj : Surjective f) : StronglyKappaFrechetUrysohnSpace Y :=
  ⟨fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    exact PaperLib.IsOpenMap.stronglyKappaFrechetUrysohnAt hf_cont hf_open
      (StronglyKappaFrechetUrysohnSpace.stronglyKappaFrechetUrysohnAt x)⟩

/-- Homeomorphisms preserve `KappaFrechetUrysohnAt`. -/
theorem Homeomorph.kappaFrechetUrysohnAt_iff (e : X ≃ₜ Y) (x : X) :
    KappaFrechetUrysohnAt X x ↔ KappaFrechetUrysohnAt Y (e x) :=
  ⟨fun hx ↦ PaperLib.IsOpenMap.kappaFrechetUrysohnAt e.continuous e.isOpenMap hx,
    fun hy ↦ PaperLib.Topology.IsInducing.kappaFrechetUrysohnAt_of_isOpenMap
      e.isInducing e.isOpenMap hy⟩

/-- Homeomorphisms preserve `KappaFrechetUrysohnSpace`. -/
theorem Homeomorph.kappaFrechetUrysohnSpace_iff (e : X ≃ₜ Y) :
    KappaFrechetUrysohnSpace X ↔ KappaFrechetUrysohnSpace Y :=
  ⟨fun _ ↦ PaperLib.IsOpenMap.kappaFrechetUrysohnSpace_of_surjective
      e.continuous e.isOpenMap e.surjective,
    fun _ ↦ PaperLib.Topology.IsInducing.kappaFrechetUrysohnSpace_of_isOpenMap
      e.isInducing e.isOpenMap⟩

/-- Homeomorphisms preserve `StronglyKappaFrechetUrysohnAt`. -/
theorem Homeomorph.stronglyKappaFrechetUrysohnAt_iff (e : X ≃ₜ Y) (x : X) :
    StronglyKappaFrechetUrysohnAt X x ↔ StronglyKappaFrechetUrysohnAt Y (e x) :=
  ⟨fun hx ↦ PaperLib.IsOpenMap.stronglyKappaFrechetUrysohnAt e.continuous e.isOpenMap hx,
    fun hy ↦ PaperLib.Topology.IsInducing.stronglyKappaFrechetUrysohnAt_of_isOpenMap
      e.isInducing e.isOpenMap hy⟩

/-- Homeomorphisms preserve `StronglyKappaFrechetUrysohnSpace`. -/
theorem Homeomorph.stronglyKappaFrechetUrysohnSpace_iff (e : X ≃ₜ Y) :
    StronglyKappaFrechetUrysohnSpace X ↔ StronglyKappaFrechetUrysohnSpace Y :=
  ⟨fun _ ↦ PaperLib.IsOpenMap.stronglyKappaFrechetUrysohnSpace_of_surjective
      e.continuous e.isOpenMap e.surjective,
    fun _ ↦ PaperLib.Topology.IsInducing.stronglyKappaFrechetUrysohnSpace_of_isOpenMap
      e.isInducing e.isOpenMap⟩

end Permanence

/-! ### Non-antitone open-sequence subsequence extraction -/

section NonAntitoneSubseq

/-- In a space that is strongly $\varkappa$-Fréchet–Urysohn at $x$, any (not necessarily antitone)
sequence of open sets $(U_n)_{n \in \mathbb{N}}$ with $x \in \overline{U_n}$ for all $n$ admits a
strictly increasing subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ and points
$u_k \in U_{\varphi(k)}$ converging to $x$. -/
theorem StronglyKappaFrechetUrysohnAt.exists_strictMono_tendsto {X : Type*} [TopologicalSpace X]
    {x : X} (hx : StronglyKappaFrechetUrysohnAt X x) (U : ℕ → Set X)
    (hU_open : ∀ n, IsOpen (U n)) (hU_cl : ∀ n, x ∈ closure (U n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℕ → X, (∀ k, u k ∈ U (φ k)) ∧ Tendsto u atTop (𝓝 x) := by
  let V : ℕ → Set X := fun n ↦ ⋃ m : ℕ, ⋃ (_ : n ≤ m), U m
  have hV_open : ∀ n, IsOpen (V n) :=
    fun n ↦ isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ hU_open m
  have hV_anti : Antitone V := fun a b hab y hy ↦ by
    obtain ⟨m, hm, hym⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨m, hab.trans hm, hym⟩
  have hV_cl : ∀ n, x ∈ closure (V n) := fun n ↦
    closure_mono (fun y hy ↦ mem_iUnion₂.mpr ⟨n, le_rfl, hy⟩) (hU_cl n)
  obtain ⟨v, hv_mem, hv_lim⟩ := hx V hV_open hV_anti hV_cl
  have hm_ex : ∀ n, ∃ m : ℕ, n ≤ m ∧ v n ∈ U m := fun n ↦
    let ⟨m, hm, hmem⟩ := mem_iUnion₂.mp (hv_mem n)
    ⟨m, hm, hmem⟩
  choose m hm_ge hm_mem using hm_ex
  let ψ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ m prev + 1
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_succ_of_le (hm_ge (ψ k))
  have hφ_mono : StrictMono (m ∘ ψ) := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self (m (ψ k))) (hm_ge (ψ (k + 1)))
  exact ⟨m ∘ ψ, hφ_mono, v ∘ ψ, fun k ↦ hm_mem (ψ k), hv_lim.comp hψ_mono.tendsto_atTop⟩

end NonAntitoneSubseq

/-! ### $\varkappa$-Fréchet–Urysohn topological groups -/

namespace TopologicalGroup

section GroupHelpers

@[to_additive]
private lemma notMem_closure_singleton_of_open_notMem_one {G : Type*} [TopologicalSpace G]
    [Group G] [IsTopologicalGroup G] {W : Set G} (hWo : IsOpen W) (h1W : (1 : G) ∉ W) {c : G}
    (hcW : c ∈ W) : (1 : G) ∉ closure ({c} : Set G) := by
  intro h1
  let g : G → G := fun x ↦ c * x⁻¹
  have hg_cont : Continuous g := continuous_const.mul continuous_inv
  have hg1 : g 1 ∈ W := by simpa [g] using hcW
  obtain ⟨y, hyW, hyc⟩ :=
    mem_closure_iff_nhds.mp h1 (g ⁻¹' W) ((hWo.preimage hg_cont).mem_nhds hg1)
  rw [mem_singleton_iff] at hyc
  subst hyc
  simp only [mem_preimage, mul_inv_cancel, g] at hyW
  exact h1W hyW

@[to_additive]
private lemma exists_open_nhds_one_closure_subset {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {U : Set G} (hUo : IsOpen U) (h1U : (1 : G) ∈ U) :
    ∃ M : Set G, IsOpen M ∧ (1 : G) ∈ M ∧ closure M ⊆ U := by
  have hpre : (fun p : G × G ↦ p.1 * p.2) ⁻¹' U ∈ 𝓝 ((1, 1) : G × G) :=
    continuous_mul.continuousAt.preimage_mem_nhds (by simpa using hUo.mem_nhds h1U)
  rw [nhds_prod_eq, mem_prod_iff] at hpre
  obtain ⟨A, hA, B, hB, hAB⟩ := hpre
  obtain ⟨A₀, hA₀A, hA₀o, h1A₀⟩ := mem_nhds_iff.mp hA
  obtain ⟨B₀, hB₀B, hB₀o, h1B₀⟩ := mem_nhds_iff.mp hB
  refine ⟨A₀ ∩ B₀, hA₀o.inter hB₀o, ⟨h1A₀, h1B₀⟩, fun z hz ↦ ?_⟩
  let h : G → G := fun x ↦ x⁻¹ * z
  have hh_cont : Continuous h := continuous_inv.mul continuous_const
  have hhz : h z ∈ A₀ ∩ B₀ := by simpa [h] using ⟨h1A₀, h1B₀⟩
  obtain ⟨x, hxM, hxM'⟩ :=
    mem_closure_iff_nhds.mp hz (h ⁻¹' (A₀ ∩ B₀)) (((hA₀o.inter hB₀o).preimage hh_cont).mem_nhds hhz)
  have hmul : x * (x⁻¹ * z) ∈ U := hAB (mk_mem_prod (hA₀A hxM'.1) (hB₀B hxM.2))
  simpa only [mul_inv_cancel_left] using hmul

@[to_additive]
private lemma stronglyKappaFrechetUrysohnAt_one_of_kappaFrechetUrysohnAt_one
    {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (h1 : KappaFrechetUrysohnAt G 1) : StronglyKappaFrechetUrysohnAt G 1 := by
  intro U hU_open hU_anti hU_cl
  by_cases h_all : ∀ n, (1 : G) ∈ U n
  · exact ⟨fun _ ↦ 1, h_all, tendsto_const_nhds⟩
  · push Not at h_all
    obtain ⟨N, hN⟩ := h_all
    let W : ℕ → Set G := fun k ↦ U (N + k)
    have hW_open : ∀ k, IsOpen (W k) := fun k ↦ hU_open (N + k)
    have hW_anti : Antitone W := fun a b hab ↦ hU_anti (Nat.add_le_add_left hab N)
    have hW_cl : ∀ k, (1 : G) ∈ closure (W k) := fun k ↦ hU_cl (N + k)
    have hW_not : ∀ k, (1 : G) ∉ W k :=
      fun k hk ↦ hN (hU_anti (Nat.le_add_right N k) hk)
    obtain ⟨c, hc_mem, hc_lim⟩ := h1 (W 0) (hW_open 0) (hW_cl 0)
    have hc_not_cl : ∀ k, (1 : G) ∉ closure ({c k} : Set G) :=
      fun k ↦ notMem_closure_singleton_of_open_notMem_one (hW_open 0) (hW_not 0) (hc_mem k)
    let S : Type _ := {p : Set G × ℕ // IsOpen p.1 ∧ (1 : G) ∈ p.1}
    have step : ∀ s : S, ∃ s' : S,
        s.1.2 < s'.1.2 ∧ c s'.1.2 ∈ s.1.1 ∧
          closure s'.1.1 ⊆ s.1.1 ∩ (closure ({c s'.1.2} : Set G))ᶜ := by
      rintro ⟨⟨O, n⟩, hOo, h1O⟩
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hc_lim (hOo.mem_nhds h1O))
      let m : ℕ := max M (n + 1)
      have hcm : c m ∈ O := hM m (le_max_left M (n + 1))
      have hU'o : IsOpen (O ∩ (closure ({c m} : Set G))ᶜ) :=
        hOo.inter isClosed_closure.isOpen_compl
      have h1U' : (1 : G) ∈ O ∩ (closure ({c m} : Set G))ᶜ := ⟨h1O, hc_not_cl m⟩
      obtain ⟨O', hO'o, h1O', hO'cl⟩ := exists_open_nhds_one_closure_subset hU'o h1U'
      exact ⟨⟨(O', m), hO'o, h1O'⟩, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right M _),
        hcm, hO'cl⟩
    let seq : ℕ → S := Nat.rec ⟨(Set.univ, 0), isOpen_univ, trivial⟩
      fun _ s ↦ Classical.choose (step s)
    let O : ℕ → Set G := fun k ↦ (seq k).1.1
    let φ : ℕ → ℕ := fun k ↦ (seq (k + 1)).1.2
    have hO_open : ∀ k, IsOpen (O k) := fun k ↦ (seq k).2.1
    have hO_one : ∀ k, (1 : G) ∈ O k := fun k ↦ (seq k).2.2
    have hseq_spec : ∀ k, (seq k).1.2 < φ k ∧ c (φ k) ∈ O k ∧
        closure (O (k + 1)) ⊆ O k ∩ (closure ({c (φ k)} : Set G))ᶜ :=
      fun k ↦ Classical.choose_spec (step (seq k))
    have hO_anti : Antitone O := antitone_nat_of_succ_le fun k ↦
      subset_closure.trans ((hseq_spec k).2.2.trans inter_subset_left)
    have hφ_ge : ∀ k, k ≤ φ k := by
      intro k
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => exact le_trans (Nat.succ_le_succ ih) (hseq_spec (k + 1)).1
    have hcφ_lim : Tendsto (c ∘ φ) atTop (𝓝 1) :=
      hc_lim.comp (tendsto_atTop_mono hφ_ge tendsto_id)
    have hcφ_not_cl : ∀ k, c (φ k) ∉ closure (O (k + 1)) := fun k hcl ↦
      ((hseq_spec k).2.2 hcl).2 (subset_closure (mem_singleton (c (φ k))))
    let V : ℕ → Set G := fun k ↦
      ((_root_.Homeomorph.mulLeft (c (φ k))) '' W k) ∩ (O k \ closure (O (k + 1)))
    have hV_open : ∀ k, IsOpen (V k) := fun k ↦
      ((_root_.Homeomorph.mulLeft (c (φ k))).isOpenMap _ (hW_open k)).inter
        ((hO_open k).sdiff isClosed_closure)
    have hV_cl : (1 : G) ∈ closure (⋃ k, V k) := by
      refine mem_closure_iff_nhds.mpr fun N₁ hN₁ ↦ ?_
      have hpre : (fun p : G × G ↦ p.1 * p.2) ⁻¹' N₁ ∈ 𝓝 ((1, 1) : G × G) :=
        continuous_mul.continuousAt.preimage_mem_nhds (by simpa using hN₁)
      rw [nhds_prod_eq, mem_prod_iff] at hpre
      obtain ⟨A, hA, B, hB, hAB⟩ := hpre
      obtain ⟨k, hkA⟩ := eventually_atTop.mp (hcφ_lim hA)
      let L : G → G := fun w ↦ c (φ k) * w
      have hL_cont : Continuous L := continuous_const.mul continuous_id
      have hL_open : IsOpen (L ⁻¹' (O k \ closure (O (k + 1)))) :=
        ((hO_open k).sdiff isClosed_closure).preimage hL_cont
      have h1L : (1 : G) ∈ L ⁻¹' (O k \ closure (O (k + 1))) := by
        simpa [L] using ⟨(hseq_spec k).2.1, hcφ_not_cl k⟩
      obtain ⟨w, hwM, hwW⟩ :=
        mem_closure_iff_nhds.mp (hW_cl k) (B ∩ L ⁻¹' (O k \ closure (O (k + 1))))
          (Filter.inter_mem hB (hL_open.mem_nhds h1L))
      refine ⟨c (φ k) * w, hAB (mk_mem_prod (hkA k le_rfl) hwM.1), mem_iUnion.mpr ⟨k, ?_, hwM.2⟩⟩
      exact ⟨w, hwW, rfl⟩
    obtain ⟨v, hv_mem, hv_lim⟩ := h1 (⋃ k, V k) (isOpen_iUnion hV_open) hV_cl
    choose k hk_mem using fun m ↦ mem_iUnion.mp (hv_mem m)
    have hk_lim : Tendsto k atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro K
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hv_lim ((hO_open K).mem_nhds (hO_one K)))
      refine ⟨M, fun m hm ↦ ?_⟩
      by_contra! hlt
      exact (hk_mem m).2.2 (subset_closure (hO_anti hlt (hM m hm)))
    let z : ℕ → G := fun m ↦ (c (φ (k m)))⁻¹ * v m
    have hz_mem : ∀ m, z m ∈ W (k m) := fun m ↦ by
      obtain ⟨w, hwW, hw_eq⟩ := (hk_mem m).1
      change c (φ (k m)) * w = v m at hw_eq
      simpa [z, ← hw_eq] using hwW
    have hz_lim : Tendsto z atTop (𝓝 1) := by
      simpa using (hcφ_lim.comp hk_lim).inv.mul hv_lim
    have hge : ∀ n : ℕ, ∃ M : ℕ, ∀ m ≥ M, n ≤ k m :=
      fun n ↦ tendsto_atTop_atTop.mp hk_lim n
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hge 0))
      fun n prev ↦ max (Classical.choose (hge (n + 1))) (prev + 1)
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (ψ n)) (le_max_right _ _)
    have hψ_le : ∀ n, n ≤ k (ψ n) := fun n ↦ by
      cases n with
      | zero => exact Nat.zero_le _
      | succ n => exact Classical.choose_spec (hge (n + 1)) (ψ (n + 1)) (le_max_left _ _)
    let w : ℕ → G := z ∘ ψ
    have hw_mem : ∀ n, w n ∈ W n := fun n ↦ hW_anti (hψ_le n) (hz_mem (ψ n))
    have hw_lim : Tendsto w atTop (𝓝 1) := hz_lim.comp hψ_mono.tendsto_atTop
    have hU_ne : ∀ n : ℕ, (U n).Nonempty := fun n ↦ by
      obtain ⟨y, -, hyU⟩ := mem_closure_iff_nhds.mp (hU_cl n) Set.univ univ_mem
      exact ⟨y, hyU⟩
    refine ⟨fun n ↦ if n < N then Classical.choose (hU_ne n) else w (n - N), fun n ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hn
      · exact Classical.choose_spec (hU_ne n)
      · have hmem := hw_mem (n - N)
        have hadd : N + (n - N) = n := Nat.add_sub_of_le (Nat.not_lt.mp hn)
        simpa [W, hadd] using hmem
    · refine (hw_lim.comp (tendsto_sub_atTop_nat N)).congr'
        (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      simp [Nat.not_lt.mpr hn]

end GroupHelpers

/-- Every $\varkappa$-Fréchet–Urysohn topological group is strongly $\varkappa$-Fréchet–Urysohn. -/
@[to_additive
  PaperLib.TopologicalAddGroup.stronglyKappaFrechetUrysohnSpace_of_kappaFrechetUrysohnSpace
  /-- Every $\varkappa$-Fréchet–Urysohn topological additive group is strongly
  $\varkappa$-Fréchet–Urysohn. -/]
theorem stronglyKappaFrechetUrysohnSpace_of_kappaFrechetUrysohnSpace
    {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [KappaFrechetUrysohnSpace G] : StronglyKappaFrechetUrysohnSpace G := by
  refine ⟨fun x ↦ ?_⟩
  have h1 : StronglyKappaFrechetUrysohnAt G 1 :=
    stronglyKappaFrechetUrysohnAt_one_of_kappaFrechetUrysohnAt_one
      (KappaFrechetUrysohnSpace.kappaFrechetUrysohnAt 1)
  have hx : StronglyKappaFrechetUrysohnAt G ((_root_.Homeomorph.mulLeft x) 1) :=
    (PaperLib.Homeomorph.stronglyKappaFrechetUrysohnAt_iff
      (_root_.Homeomorph.mulLeft x) 1).mp h1
  simpa using hx

/-- For a topological group $G$, `StronglyKappaFrechetUrysohnSpace G` is equivalent to
`KappaFrechetUrysohnSpace G`. -/
@[to_additive
  PaperLib.TopologicalAddGroup.stronglyKappaFrechetUrysohnSpace_iff_kappaFrechetUrysohnSpace
  /-- For a topological additive group $G$, `StronglyKappaFrechetUrysohnSpace G` is equivalent to
  `KappaFrechetUrysohnSpace G`. -/]
theorem stronglyKappaFrechetUrysohnSpace_iff_kappaFrechetUrysohnSpace
    {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    StronglyKappaFrechetUrysohnSpace G ↔ KappaFrechetUrysohnSpace G :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ stronglyKappaFrechetUrysohnSpace_of_kappaFrechetUrysohnSpace⟩

end TopologicalGroup

/-! ### Sequence absorption, inductive limits, and group neighborhoods -/

section SequenceAbsorption

/-- Refining a topology preserves `AbsorbsConvergentSeqs`. -/
theorem AbsorbsConvergentSeqs.mono_topology {X : Type*} {t₁ t₂ : TopologicalSpace X}
    (ht : t₁ ≤ t₂) {ℱ : Set (Set X)} (h : @AbsorbsConvergentSeqs X t₂ ℱ) :
    @AbsorbsConvergentSeqs X t₁ ℱ :=
  fun u x hu ↦ h u x (hu.mono_right (nhds_mono ht))

/-- Refining a topology preserves `AbsorbsConvergentSeqsIndexed`. -/
theorem AbsorbsConvergentSeqsIndexed.mono_topology {ι X : Type*} {t₁ t₂ : TopologicalSpace X}
    (ht : t₁ ≤ t₂) {F : ι → Set X} (h : @AbsorbsConvergentSeqsIndexed ι X t₂ F) :
    @AbsorbsConvergentSeqsIndexed ι X t₁ F :=
  fun u x hu ↦ h u x (hu.mono_right (nhds_mono ht))

/-- Restricting a sequence-absorbing family to a subtype yields a sequence-absorbing family in the
subspace topology. -/
theorem AbsorbsConvergentSeqs.inter_subtype {X : Type*} [TopologicalSpace X]
    {ℱ : Set (Set X)} (hℱ : AbsorbsConvergentSeqs X ℱ) (Y : Set X) :
    AbsorbsConvergentSeqs Y ((fun F : Set X ↦ ((↑) : Y → X) ⁻¹' F) '' ℱ) := by
  intro u y hu
  obtain ⟨F, hF, huF⟩ := hℱ (Subtype.val ∘ u) y ((continuous_subtype_val.tendsto y).comp hu)
  exact ⟨((↑) : Y → X) ⁻¹' F, ⟨F, hF, rfl⟩, fun z hz ↦ by
    obtain ⟨n, rfl⟩ := hz
    exact huF ⟨n, rfl⟩⟩

/-- Restricting an indexed sequence-absorbing family to a subtype yields an indexed
sequence-absorbing family in the subspace topology. -/
theorem AbsorbsConvergentSeqsIndexed.inter_subtype {ι X : Type*} [TopologicalSpace X]
    {F : ι → Set X} (hF : AbsorbsConvergentSeqsIndexed X F) (Y : Set X) :
    AbsorbsConvergentSeqsIndexed Y (fun i ↦ ((↑) : Y → X) ⁻¹' F i) := by
  intro u y hu
  obtain ⟨i, hui⟩ := hF (Subtype.val ∘ u) y ((continuous_subtype_val.tendsto y).comp hu)
  exact ⟨i, fun z hz ↦ by
    obtain ⟨n, rfl⟩ := hz
    exact hui ⟨n, rfl⟩⟩

/-- **Inductive-limit sequence absorption**: in a $T_1$ space $Z = \bigcup_{n \in \mathbb{N}} K_n$
carrying the inductive-limit (coherent) topology with respect to a monotone sequence of closed
subsets $(K_n)_{n \in \mathbb{N}}$, the family $(K_n)_{n \in \mathbb{N}}$ absorbs all convergent
sequences in $Z$. -/
theorem absorbsConvergentSeqsIndexed_of_inductiveLimit {Z : Type*} [TopologicalSpace Z]
    [T1Space Z] {K : ℕ → Set Z} (hK_union : (⋃ n, K n) = Set.univ) (hK_mono : Monotone K)
    (hK_closed : ∀ n, IsClosed (K n))
    (hK_coh : ∀ F : Set Z, IsClosed F ↔ ∀ n, IsClosed ((Subtype.val : K n → Z) ⁻¹' F)) :
    AbsorbsConvergentSeqsIndexed Z K := by
  intro u z hu
  by_contra! hnot
  have hfreq : ∀ n M : ℕ, ∃ m ≥ M, u m ∉ K n := by
    intro n M
    by_contra! hle
    have hfin_ex : ∀ m : ℕ, ∃ k : ℕ, u m ∈ K k :=
      fun m ↦ mem_iUnion.mp (hK_union ▸ mem_univ (u m))
    choose k hk_mem using hfin_ex
    let N : ℕ := max n ((Finset.range M).sup k)
    refine hnot N fun y hy ↦ ?_
    obtain ⟨m, rfl⟩ := hy
    rcases lt_or_ge m M with hm | hm
    · exact hK_mono (le_trans (Finset.le_sup (Finset.mem_range.mpr hm)) (le_max_right _ _))
        (hk_mem m)
    · exact hK_mono (le_max_left _ _) (hle m hm)
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0 0))
    fun n prev ↦ Classical.choose (hfreq (n + 1) (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ n))
      (Classical.choose_spec (hfreq (n + 1) (φ n + 1))).1
  have hφ_not : ∀ n, u (φ n) ∉ K n := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hfreq 0 0)).2
    | succ n => exact (Classical.choose_spec (hfreq (n + 1) (φ n + 1))).2
  let y : ℕ → Z := u ∘ φ
  have hy_lim : Tendsto y atTop (𝓝 z) := hu.comp hφ_mono.tendsto_atTop
  obtain ⟨N, hzN⟩ := mem_iUnion.mp (hK_union ▸ mem_univ z)
  let E : Set Z := {x : Z | ∃ n ≥ N, y n = x}
  have hzE : z ∉ E := by
    rintro ⟨n, hn, rfl⟩
    exact hφ_not n (hK_mono hn hzN)
  have hE_closed : IsClosed E := by
    rw [hK_coh E]
    intro n
    rw [(hK_closed n).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
      Subtype.image_preimage_val]
    have hsub : K n ∩ E ⊆ y '' {m : ℕ | m < max N n} := by
      rintro x ⟨hxK, m, _, rfl⟩
      refine ⟨m, ?_, rfl⟩
      by_contra hlt
      exact hφ_not m (hK_mono (le_trans (le_max_right N n) (Nat.not_lt.mp hlt)) hxK)
    exact (((finite_lt_nat (max N n)).image y).subset hsub).isClosed
  have hy_ev : ∀ᶠ n in atTop, y n ∈ E :=
    eventually_atTop.mpr ⟨N, fun n hn ↦ ⟨n, hn, rfl⟩⟩
  exact hzE (hE_closed.mem_of_tendsto hy_lim hy_ev)

end SequenceAbsorption

namespace TopologicalGroup

/-- **Sequence-absorption neighborhood theorem**: in a $\varkappa$-Fréchet–Urysohn topological
group $G$, if $(F_n)_{n \in \mathbb{N}}$ is a monotone sequence of closed subsets absorbing all
convergent sequences in $G$, then $F_n \in \mathcal{N}(1)$ for some $n \in \mathbb{N}$. -/
@[to_additive
  PaperLib.TopologicalAddGroup.exists_mem_nhds_zero_of_absorbsConvergentSeqs
  /-- **Sequence-absorption neighborhood theorem**: in a $\varkappa$-Fréchet–Urysohn topological
  additive group $G$, if $(F_n)_{n \in \mathbb{N}}$ is a monotone sequence of closed subsets
  absorbing all convergent sequences in $G$, then $F_n \in \mathcal{N}(0)$ for some
  $n \in \mathbb{N}$. -/]
theorem exists_mem_nhds_one_of_absorbsConvergentSeqs
    {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [KappaFrechetUrysohnSpace G] {F : ℕ → Set G} (hF_mono : Monotone F)
    (hF_closed : ∀ n, IsClosed (F n)) (hF_abs : AbsorbsConvergentSeqsIndexed G F) :
    ∃ n, F n ∈ 𝓝 (1 : G) := by
  by_contra! hnot
  have hstrong : StronglyKappaFrechetUrysohnSpace G :=
    stronglyKappaFrechetUrysohnSpace_of_kappaFrechetUrysohnSpace
  have hcl : ∀ n, (1 : G) ∈ closure ((F n)ᶜ) := fun n ↦
    mem_closure_iff_nhds.mpr fun V hV ↦ by
      by_contra hinter
      exact hnot n (mem_of_superset hV (disjoint_compl_right_iff_subset.mp
        (Set.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hinter))))
  obtain ⟨u, hu_mem, hu_lim⟩ :=
    hstrong.stronglyKappaFrechetUrysohnAt (1 : G)
      (fun n ↦ (F n)ᶜ) (fun n ↦ (hF_closed n).isOpen_compl)
      (fun _ _ hmn ↦ compl_subset_compl.mpr (hF_mono hmn)) hcl
  obtain ⟨n, hn⟩ := hF_abs u 1 hu_lim
  exact hu_mem n (hn (mem_range_self n))

end TopologicalGroup

/-! ### Hemicompact sequence absorption -/

section HemicompactAbsorption

/-- If $(K_n)_{n \in \mathbb{N}}$ is a sequence of subsets of $X$ such that every compact subset
of $X$ is contained in some $K_n$, then $(K_n)_{n \in \mathbb{N}}$ absorbs all convergent
sequences in $X$. -/
theorem HemicompactSpace.absorbsConvergentSeqsIndexed {X : Type*} [TopologicalSpace X]
    {K : ℕ → Set X} (hK : ∀ L : Set X, IsCompact L → ∃ n, L ⊆ K n) :
    AbsorbsConvergentSeqsIndexed X K := by
  intro u x hu
  obtain ⟨n, hn⟩ := hK (insert x (Set.range u)) hu.isCompact_insert_range
  exact ⟨n, (Set.subset_insert x (Set.range u)).trans hn⟩

/-- If $\mathcal{F}$ is a family of subsets of $X$ such that every compact subset of $X$ is
contained in some member of $\mathcal{F}$, then $\mathcal{F}$ absorbs all convergent sequences in
$X$. -/
theorem HemicompactSpace.absorbsConvergentSeqs {X : Type*} [TopologicalSpace X]
    {ℱ : Set (Set X)} (hℱ : ∀ L : Set X, IsCompact L → ∃ F ∈ ℱ, L ⊆ F) :
    AbsorbsConvergentSeqs X ℱ := by
  intro u x hu
  obtain ⟨F, hF, hn⟩ := hℱ (insert x (Set.range u)) hu.isCompact_insert_range
  exact ⟨F, hF, (Set.subset_insert x (Set.range u)).trans hn⟩

/-- In a hemicompact space $X$, `compactCofinalSeq X` absorbs all convergent sequences in $X$. -/
theorem HemicompactSpace.absorbsConvergentSeqsIndexed_compactCofinalSeq
    (X : Type*) [TopologicalSpace X] [HemicompactSpace X] :
    AbsorbsConvergentSeqsIndexed X (compactCofinalSeq X) :=
  HemicompactSpace.absorbsConvergentSeqsIndexed fun _ hL ↦ exists_subset_compactCofinalSeq hL

end HemicompactAbsorption

/-! ### Positive witnesses and separation counterexamples -/

section Witnesses

/-- The real line $\mathbb{R}$ is a $\varkappa$-Fréchet–Urysohn space. -/
theorem kappaFrechetUrysohnSpace_real : KappaFrechetUrysohnSpace ℝ :=
  inferInstance

/-- The real line $\mathbb{R}$ is a strongly $\varkappa$-Fréchet–Urysohn space. -/
theorem stronglyKappaFrechetUrysohnSpace_real : StronglyKappaFrechetUrysohnSpace ℝ :=
  inferInstance

/-- The countable bouquet of unit intervals `TopologicalSpace.CountableIntervalStar` absorbs all
convergent sequences along `finBouquet`. -/
theorem CountableIntervalStar.absorbsConvergentSeqsIndexed_finBouquet :
    AbsorbsConvergentSeqsIndexed TopologicalSpace.CountableIntervalStar
      TopologicalSpace.CountableIntervalStar.finBouquet :=
  HemicompactSpace.absorbsConvergentSeqsIndexed fun _ hL ↦
    TopologicalSpace.CountableIntervalStar.exists_subset_finBouquet hL

/-- The sequential fan `SeqFan` is a $\varkappa$-Fréchet–Urysohn space (since it is
Fréchet–Urysohn). -/
instance instKappaFrechetUrysohnSpaceSeqFan : KappaFrechetUrysohnSpace SeqFan :=
  inferInstance

/-- The sequential fan `SeqFan` fails `StronglyKappaFrechetUrysohnAt` at `SeqFan.apex`. -/
theorem SeqFan.not_stronglyKappaFrechetUrysohnAt_apex :
    ¬ StronglyKappaFrechetUrysohnAt SeqFan SeqFan.apex := by
  intro h
  let U : ℕ → Set SeqFan := fun n ↦ {x : SeqFan | ∃ p q, n ≤ p ∧ x = SeqFan.pt p q}
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦
    SeqFan.isOpen_of_apex_notMem fun ⟨p, q, _, heq⟩ ↦ SeqFan.apex_ne_pt p q heq
  have hU_anti : Antitone U := fun a b hab x ⟨p, q, hbp, hxq⟩ ↦
    ⟨p, q, hab.trans hbp, hxq⟩
  have hU_cl : ∀ n, SeqFan.apex ∈ closure (U n) := fun n ↦
    mem_closure_iff_nhds.mpr fun V hV ↦ by
      obtain ⟨f, hf⟩ := SeqFan.mem_nhds_apex_iff.mp hV
      exact ⟨SeqFan.pt n (f n), hf (SeqFan.mem_basicNbhd_pt.mpr le_rfl), n, f n, le_rfl, rfl⟩
  obtain ⟨u, hu_mem, hu_lim⟩ := h U hU_open hU_anti hU_cl
  choose p q hp hpu using hu_mem
  let f : ℕ → ℕ := fun m ↦ 1 + (Finset.range (m + 1)).sup q
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_lim (SeqFan.mem_nhds_apex_iff.mpr ⟨f, Subset.rfl⟩))
  have hmem : SeqFan.pt (p N) (q N) ∈ SeqFan.basicNbhd f := hpu N ▸ hN N le_rfl
  rw [SeqFan.mem_basicNbhd_pt] at hmem
  dsimp only [f] at hmem
  have hle : q N ≤ (Finset.range (p N + 1)).sup q :=
    Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (hp N)))
  omega

/-- The sequential fan `SeqFan` is not a strongly $\varkappa$-Fréchet–Urysohn space. -/
theorem not_stronglyKappaFrechetUrysohnSpace_seqFan :
    ¬ StronglyKappaFrechetUrysohnSpace SeqFan :=
  fun h ↦ SeqFan.not_stronglyKappaFrechetUrysohnAt_apex
    (h.stronglyKappaFrechetUrysohnAt SeqFan.apex)

/-- Combined separation witness: `SeqFan` is Hausdorff and $\varkappa$-Fréchet–Urysohn (in fact
Fréchet–Urysohn), yet fails `StronglyKappaFrechetUrysohnSpace` (and hence admits no compatible
topological group structure). -/
theorem exists_t2Space_kappaFrechetUrysohnSpace_not_stronglyKappaFrechetUrysohnSpace :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ KappaFrechetUrysohnSpace X ∧ ¬ StronglyKappaFrechetUrysohnSpace X :=
  ⟨SeqFan, inferInstance, inferInstance, inferInstance,
    not_stronglyKappaFrechetUrysohnSpace_seqFan⟩

/-- The Arens–Fort space on `ℕ × ℕ`: every point other than `(0, 0)` is isolated, while open
neighborhoods of `(0, 0)` contain all but finitely many points in all but finitely many
columns. -/
@[expose] def ArensFort : Type := ℕ × ℕ

namespace ArensFort

/-- Point `(p, q)` in `ArensFort`. -/
def pt (p q : ℕ) : ArensFort := (p, q)

/-- The non-isolated origin `(0, 0)` in `ArensFort`. -/
def origin : ArensFort := (0, 0)

/-- Definitional unfolding of `ArensFort.pt`. -/
theorem pt_def (p q : ℕ) : pt p q = (p, q) := by rfl

/-- Definitional unfolding of `ArensFort.origin`. -/
theorem origin_def : origin = (0, 0) := by rfl

@[simp, grind =]
theorem pt_inj {p₁ q₁ p₂ q₂ : ℕ} : pt p₁ q₁ = pt p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ :=
  Prod.ext_iff

@[simp]
theorem pt_zero_zero : pt 0 0 = origin := by rfl

end ArensFort

/-- The Arens–Fort topology on `ArensFort`. -/
instance instTopologicalSpaceArensFort : TopologicalSpace ArensFort where
  IsOpen U := ArensFort.origin ∈ U →
    {p : ℕ | ¬ ∀ᶠ q in atTop, ArensFort.pt p q ∈ U}.Finite
  isOpen_univ _ := by simp
  isOpen_inter U V hU hV hUV :=
    ((hU hUV.1).union (hV hUV.2)).subset fun p hp ↦ by
      by_contra h
      rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, not_or, not_not, not_not] at h
      exact hp (h.1.and h.2)
  isOpen_sUnion S hS hmem := by
    obtain ⟨U, hUS, hU⟩ := Set.mem_sUnion.mp hmem
    exact (hS U hUS hU).subset fun p hp hfq ↦
      hp (hfq.mono fun q hq ↦ Set.mem_sUnion.mpr ⟨U, hUS, hq⟩)

/-- `ArensFort` is nontrivial. -/
instance instNontrivialArensFort : Nontrivial ArensFort :=
  ⟨⟨ArensFort.origin, ArensFort.pt 0 1, fun h ↦ by simp [← ArensFort.pt_zero_zero] at h⟩⟩

/-- `ArensFort` is countable. -/
instance instCountableArensFort : Countable ArensFort :=
  inferInstanceAs (Countable (ℕ × ℕ))

/-- `ArensFort` is infinite. -/
instance instInfiniteArensFort : Infinite ArensFort :=
  inferInstanceAs (Infinite (ℕ × ℕ))

namespace ArensFort

/-- Openness characterization in `ArensFort`. -/
theorem isOpen_iff {U : Set ArensFort} :
    IsOpen U ↔ (origin ∈ U → {p : ℕ | ¬ ∀ᶠ q in atTop, pt p q ∈ U}.Finite) :=
  Iff.rfl

/-- Every subset of `ArensFort` not containing `origin` is open. -/
theorem isOpen_of_origin_notMem {U : Set ArensFort} (h : origin ∉ U) : IsOpen U :=
  isOpen_iff.mpr fun ho ↦ False.elim (h ho)

/-- Every singleton `{pt p q}` distinct from `origin` is clopen in `ArensFort`. -/
theorem isClopen_singleton_of_ne_origin {p q : ℕ} (h : pt p q ≠ origin) :
    IsClopen ({pt p q} : Set ArensFort) := by
  refine ⟨isOpen_compl_iff.mp (isOpen_iff.mpr fun _ ↦ ?_),
    isOpen_of_origin_notMem fun hmem ↦ h (mem_singleton_iff.mp hmem).symm⟩
  refine (finite_singleton p).subset fun p' hp' ↦ ?_
  rw [mem_singleton_iff]
  by_contra hne
  exact hp' (Eventually.of_forall fun q' hmem ↦
    hne (pt_inj.mp (mem_singleton_iff.mp hmem)).1)

end ArensFort

/-- The Arens–Fort space `ArensFort` is Hausdorff (`T2Space`). -/
instance instT2SpaceArensFort : T2Space ArensFort := ⟨fun x y hxy ↦ by
  rcases eq_or_ne x ArensFort.origin with rfl | hx <;>
    rcases eq_or_ne y ArensFort.origin with rfl | hy
  · exact False.elim (hxy rfl)
  · rcases y with ⟨p, q⟩
    have hcl := ArensFort.isClopen_singleton_of_ne_origin hy
    exact ⟨({ArensFort.pt p q})ᶜ, {ArensFort.pt p q}, hcl.1.isOpen_compl, hcl.2,
      fun h ↦ hy (mem_singleton_iff.mp h).symm, rfl, disjoint_compl_left⟩
  · rcases x with ⟨p, q⟩
    have hcl := ArensFort.isClopen_singleton_of_ne_origin hx
    exact ⟨{ArensFort.pt p q}, ({ArensFort.pt p q})ᶜ, hcl.2, hcl.1.isOpen_compl,
      rfl, fun h ↦ hx (mem_singleton_iff.mp h).symm, disjoint_compl_right⟩
  · exact ⟨{x}, {y}, ArensFort.isOpen_of_origin_notMem fun h ↦ hx (mem_singleton_iff.mp h).symm,
      ArensFort.isOpen_of_origin_notMem fun h ↦ hy (mem_singleton_iff.mp h).symm, rfl, rfl,
      Set.disjoint_singleton.mpr hxy⟩⟩

/-- `ArensFort` fails `KappaFrechetUrysohnAt` at `ArensFort.origin`. -/
theorem ArensFort.not_kappaFrechetUrysohnAt_origin :
    ¬ KappaFrechetUrysohnAt ArensFort ArensFort.origin := by
  intro h
  let U : Set ArensFort := ({ArensFort.origin} : Set ArensFort)ᶜ
  have hUo : IsOpen U := ArensFort.isOpen_of_origin_notMem (notMem_compl_iff.mpr rfl)
  have hUcl : ArensFort.origin ∈ closure U := mem_closure_iff_nhds.mpr fun W hW ↦ by
    obtain ⟨W₀, hW₀W, hW₀o, h0W₀⟩ := mem_nhds_iff.mp hW
    let F : Set ℕ := {p : ℕ | ¬ ∀ᶠ q in atTop, ArensFort.pt p q ∈ W₀}
    have hF : F.Finite := ArensFort.isOpen_iff.mp hW₀o h0W₀
    let p : ℕ := hF.toFinset.sup id + 1
    have hpF : p ∉ F := fun hpF ↦
      Nat.not_succ_le_self (hF.toFinset.sup id)
        (Finset.le_sup (f := id) (hF.mem_toFinset.mpr hpF))
    have hp : ∀ᶠ q in atTop, ArensFort.pt p q ∈ W₀ := by_contra fun hnp ↦ hpF hnp
    obtain ⟨q, hq⟩ := (hp.and (eventually_ge_atTop 1)).exists
    refine ⟨ArensFort.pt p q, hW₀W hq.1, fun h0 ↦ ?_⟩
    have hq0 : q = 0 := (ArensFort.pt_inj.mp (mem_singleton_iff.mp h0)).2
    omega
  obtain ⟨u, hu_mem, hu_lim⟩ := h U hUo hUcl
  by_cases hcol : ∃ p₀ : ℕ, {n : ℕ | (u n).1 = p₀}.Infinite
  · obtain ⟨p₀, hp₀⟩ := hcol
    let W : Set ArensFort :=
      ({x : ArensFort | ∃ q : ℕ, x = ArensFort.pt p₀ q} \ {ArensFort.origin})ᶜ
    have h0W : ArensFort.origin ∈ W := fun ⟨_, hne⟩ ↦ hne rfl
    have hWo : IsOpen W := ArensFort.isOpen_iff.mpr fun _ ↦
      (finite_singleton p₀).subset fun p hp ↦ by
        rw [mem_singleton_iff]
        by_contra hne
        exact hp (Eventually.of_forall fun q ⟨⟨q', hqq'⟩, _⟩ ↦
          hne (ArensFort.pt_inj.mp hqq').1)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_lim (hWo.mem_nhds h0W))
    obtain ⟨n, hn_eq, hn_gt⟩ := hp₀.exists_gt N
    refine hN n hn_gt.le ⟨⟨(u n).2, Prod.ext hn_eq rfl⟩, fun h0 ↦ ?_⟩
    exact hu_mem n (mem_singleton_iff.mpr h0)
  · push Not at hcol
    let W : Set ArensFort := (Set.range u)ᶜ
    have h0W : ArensFort.origin ∈ W := by
      rintro ⟨n, hn⟩
      exact hu_mem n (mem_singleton_iff.mpr hn)
    have hWo : IsOpen W := ArensFort.isOpen_iff.mpr fun _ ↦ by
      have hemp : {p : ℕ | ¬ ∀ᶠ q in atTop, ArensFort.pt p q ∈ W} = ∅ := by
        ext p
        simp only [mem_ofPred_eq, not_not, mem_empty_iff_false, iff_false]
        let S := {n : ℕ | (u n).1 = p}
        have hS : S.Finite := hcol p
        refine eventually_atTop.mpr ⟨hS.toFinset.sup (fun n ↦ (u n).2) + 1,
          fun q hq ⟨n, hn⟩ ↦ ?_⟩
        have hnS : n ∈ hS.toFinset := hS.mem_toFinset.mpr (congrArg Prod.fst hn)
        have hle : (u n).2 ≤ hS.toFinset.sup (fun m ↦ (u m).2) :=
          Finset.le_sup (f := fun m ↦ (u m).2) hnS
        have hq_eq : (u n).2 = q := congrArg Prod.snd hn
        omega
      rw [hemp]
      exact finite_empty
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_lim (hWo.mem_nhds h0W))
    exact hN N le_rfl (mem_range_self N)

/-- `ArensFort` is not a $\varkappa$-Fréchet–Urysohn space. -/
theorem not_kappaFrechetUrysohnSpace_arensFort : ¬ KappaFrechetUrysohnSpace ArensFort :=
  fun h ↦ ArensFort.not_kappaFrechetUrysohnAt_origin
    (h.kappaFrechetUrysohnAt ArensFort.origin)

/-- `ArensFort` is not a strongly $\varkappa$-Fréchet–Urysohn space. -/
theorem not_stronglyKappaFrechetUrysohnSpace_arensFort :
    ¬ StronglyKappaFrechetUrysohnSpace ArensFort :=
  fun _ ↦ not_kappaFrechetUrysohnSpace_arensFort inferInstance

/-- Combined negative witness: `ArensFort` is a countable, infinite, nontrivial Hausdorff space
that fails `KappaFrechetUrysohnSpace` (and hence also `StronglyKappaFrechetUrysohnSpace`,
`FrechetUrysohnSpace`, and `StronglyFrechetUrysohnSpace`). -/
theorem exists_t2Space_countable_not_kappaFrechetUrysohnSpace :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ Countable X ∧ Infinite X ∧ ¬ KappaFrechetUrysohnSpace X :=
  ⟨ArensFort, inferInstance, inferInstance, inferInstance, inferInstance,
    not_kappaFrechetUrysohnSpace_arensFort⟩

end Witnesses

end PaperLib

end
