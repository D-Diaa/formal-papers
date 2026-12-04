/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Dimension.CoveringDimension
public import PaperLib.Topology.Metrizable.HilbertCube

import PaperLib.Topology.Dimension.EuclideanDimension

/-!
# Covering Dimension of the Hilbert Cube and Open Subsets

This module develops scaled Hilbert cube homeomorphisms, Urysohn embeddings of compact metrizable
spaces, closed finite-cube embeddings into nonempty open subsets of `TopologicalSpace.HilbertCube`,
infinite Lebesgue covering dimension of `TopologicalSpace.HilbertCube` and its nonempty open
subsets, and transfer of infinite covering dimension to Hausdorff spaces and subsets containing a
topologically embedded copy of the Hilbert cube. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `TopologicalSpace.scaledHilbertCubeHomeomorph`: coordinatewise affine homeomorphism
  $\prod_{n \in \mathbb{N}} [a_n, b_n] \simeq_t [0, 1]^{\mathbb{N}}$ for real sequences
  `a n < b n`.

## Main results

* `TopologicalSpace.scaledHilbertCubeHomeomorph_def`,
  `TopologicalSpace.coe_scaledHilbertCubeHomeomorph_apply`,
  `TopologicalSpace.coe_scaledHilbertCubeHomeomorph_symm_apply`: definitional formula and real
  coordinate coercions for `TopologicalSpace.scaledHilbertCubeHomeomorph`.
* `TopologicalSpace.exists_isEmbedding_hilbertCube_of_compact`: every compact metrizable space
  admits a topological embedding into `TopologicalSpace.HilbertCube`.
* `Topology.IsEmbedding.isClosedEmbedding_of_compact`: every topological embedding from a compact
  space into a Hausdorff space is a closed topological embedding.
* `IsOpen.exists_isClosedEmbedding_unitCube_pi`,
  `IsOpen.not_hasCoveringDimLE_hilbertCube`,
  `IsOpen.not_hasFiniteCoveringDim_hilbertCube`,
  `IsOpen.coveringDim_eq_top_hilbertCube`: closed embeddings of $[0, 1]^k$ into nonempty open
  subsets $U \subseteq [0, 1]^{\mathbb{N}}$ and $\dim U = \top$.
* `TopologicalSpace.not_hasCoveringDimLE_hilbertCube`,
  `TopologicalSpace.not_hasFiniteCoveringDim_hilbertCube`,
  `TopologicalSpace.coveringDim_hilbertCube`: infinite Lebesgue covering dimension of
  `TopologicalSpace.HilbertCube` ($\dim([0, 1]^{\mathbb{N}}) = \top$).
* `coveringDim_eq_top_of_exists_isClosedEmbedding_unitCube`,
  `Topology.IsClosedEmbedding.coveringDim_eq_top_of_hilbertCube`,
  `Topology.IsEmbedding.coveringDim_eq_top_of_hilbertCube`,
  `coveringDim_eq_top_of_continuous_injective_hilbertCube`,
  `coveringDim_eq_top_of_isEmbedding_hilbertCube_subset`,
  `coveringDim_subtype_eq_top_of_isEmbedding_hilbertCube`,
  `IsOpen.coveringDim_eq_top_of_inter_hilbertCube`,
  `IsOpen.coveringDim_eq_top_of_isEmbedding_hilbertCube`,
  `IsOpen.coveringDim_eq_top_of_hilbertCube_embedding`: infinite covering dimension for Hausdorff
  spaces and subspaces containing or openly meeting an embedded Hilbert cube.
* `TopologicalSpace.coveringDim_hilbertCube_halfOpen`,
  `TopologicalSpace.coveringDim_singleton_hilbertCube`,
  `coveringDim_unitCube_pi_ne_top`,
  `coveringDim_unitCube_pi_one_ne_top`: nontrivial positive and sharpness examples.

## References

* P. Urysohn, *Zum Metrisationsproblem*, Math. Ann. **94** (1925), 309–315,
  `doi:10.1007/bf01208661`.
* R. D. Anderson, *Topological Properties of the Hilbert Cube and the Infinite Product of Open
  Intervals*, Trans. Amer. Math. Soc. **126** (1967), 200–216,
  `doi:10.1090/s0002-9947-1967-0205212-3`.
* R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics, vol. 6,
  Heldermann Verlag, Berlin, 1989, ISBN 3-88538-006-4, Zbl 0684.54001.
* R. Engelking, *Theory of Dimensions, Finite and Infinite*, Sigma Series in Pure Mathematics,
  vol. 10, Heldermann Verlag, Lemgo, 1995, ISBN 3-88538-010-2, Zbl 0872.54002.
* T. A. Chapman, *Lectures on Hilbert Cube Manifolds*, CBMS Regional Conference Series in
  Mathematics, vol. 28, American Mathematical Society, Providence, RI, 1976,
  `doi:10.1090/cbms/028`.

## Tags

Hilbert cube, covering dimension, Urysohn embedding, closed embedding, infinite dimension
-/

public section

open Function Set Topology

/-! ### 1. Scaled Hilbert cube and compact metrizable embeddings -/

section ScaledHilbertCube

namespace TopologicalSpace

/-- Coordinatewise affine homeomorphism from any countable product $\prod_{n \in \mathbb{N}}
[a_n, b_n]$ with $a_n < b_n$ to `TopologicalSpace.HilbertCube`. -/
@[expose]
noncomputable def scaledHilbertCubeHomeomorph {a b : ℕ → ℝ} (hab : ∀ n, a n < b n) :
    (Π n : ℕ, Set.Icc (a n) (b n)) ≃ₜ HilbertCube :=
  Homeomorph.piCongrRight fun n ↦ iccHomeoI (a n) (b n) (hab n)

/-- Definitional unfolding of `TopologicalSpace.scaledHilbertCubeHomeomorph`. -/
theorem scaledHilbertCubeHomeomorph_def {a b : ℕ → ℝ} (hab : ∀ n, a n < b n) :
    scaledHilbertCubeHomeomorph hab =
      Homeomorph.piCongrRight fun n ↦ iccHomeoI (a n) (b n) (hab n) :=
  rfl

/-- Real coordinate coercion of `TopologicalSpace.scaledHilbertCubeHomeomorph`. -/
@[simp, grind =]
theorem coe_scaledHilbertCubeHomeomorph_apply {a b : ℕ → ℝ} (hab : ∀ n, a n < b n)
    (x : Π n : ℕ, Set.Icc (a n) (b n)) (n : ℕ) :
    (scaledHilbertCubeHomeomorph hab x n : ℝ) = ((x n : ℝ) - a n) / (b n - a n) :=
  iccHomeoI_apply_coe (a n) (b n) (hab n) (x n)

/-- Real coordinate coercion of `(TopologicalSpace.scaledHilbertCubeHomeomorph hab).symm`. -/
@[simp, grind =]
theorem coe_scaledHilbertCubeHomeomorph_symm_apply {a b : ℕ → ℝ} (hab : ∀ n, a n < b n)
    (y : HilbertCube) (n : ℕ) :
    ((scaledHilbertCubeHomeomorph hab).symm y n : ℝ) = (b n - a n) * (y n : ℝ) + a n :=
  iccHomeoI_symm_apply_coe (a n) (b n) (hab n) (y n)

/-- Every compact metrizable topological space admits a topological embedding into
`TopologicalSpace.HilbertCube`. -/
theorem exists_isEmbedding_hilbertCube_of_compact {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] :
    ∃ j : X → HilbertCube, IsEmbedding j := by
  let : MetricSpace X := metrizableSpaceMetric X
  exact exists_isEmbedding_hilbertCube X

end TopologicalSpace

/-- Every topological embedding from a compact space into a Hausdorff space is a closed topological
embedding. -/
theorem Topology.IsEmbedding.isClosedEmbedding_of_compact {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : IsEmbedding f) :
    IsClosedEmbedding f :=
  hf.continuous.isClosedEmbedding hf.injective

end ScaledHilbertCube

/-! ### 2. Finite cube embeddings and infinite dimension of open subsets -/

section HilbertCubeOpenDimension

open TopologicalSpace

/-- Every nonempty open subset $U$ of `TopologicalSpace.HilbertCube` admits a closed topological
embedding of the finite unit cube $[0, 1]^k$ (`Set.Icc (0 : Fin k → ℝ) 1`) for every
$k \in \mathbb{N}$. -/
theorem IsOpen.exists_isClosedEmbedding_unitCube_pi {U : Set HilbertCube} (hUo : IsOpen U)
    (hUne : U.Nonempty) (k : ℕ) :
    ∃ f : Set.Icc (0 : Fin k → ℝ) 1 → U, IsClosedEmbedding f := by
  -- Step 1: Extract a basic open cylinder around `x ∈ U` constraining only indices `< N`.
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp hUo x hxU
  let N : ℕ := I.sup id + 1
  have hi_lt : ∀ i ∈ I, i < N := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  -- Step 2: Embed `[0, 1]^k` into coordinates `N, ..., N + k - 1` while fixing all others to `x`.
  let g : Set.Icc (0 : Fin k → ℝ) 1 → HilbertCube := fun z i ↦
    if h : N ≤ i ∧ i - N < k then ⟨z.1 ⟨i - N, h.2⟩, z.2.1 _, z.2.2 _⟩ else x i
  have hg_mem : ∀ z, g z ∈ U := fun z ↦ hsub fun i hi ↦ by
    have hnot : ¬ (N ≤ i ∧ i - N < k) := fun h ↦ absurd (hi_lt i hi) (not_lt_of_ge h.1)
    simpa only [g, dite_eq_right_of_eq_false (eq_false hnot)] using (ht i hi).2
  have hg_cont : Continuous g := continuous_pi fun i ↦ by
    by_cases h : N ≤ i ∧ i - N < k
    · have hci : Continuous fun z : Set.Icc (0 : Fin k → ℝ) 1 ↦
          (⟨z.1 ⟨i - N, h.2⟩, z.2.1 _, z.2.2 _⟩ : Set.Icc (0 : ℝ) 1) :=
        ((continuous_apply (⟨i - N, h.2⟩ : Fin k)).comp continuous_subtype_val).subtype_mk _
      simpa only [g, dite_eq_left_of_eq_true (eq_true h)] using hci
    · simpa only [g, dite_eq_right_of_eq_false (eq_false h)] using
        (continuous_const : Continuous fun _ : Set.Icc (0 : Fin k → ℝ) 1 ↦ x i)
  have hg_inj : Function.Injective g := fun z₁ z₂ h ↦ Subtype.ext <| funext fun j ↦ by
    have hj : N ≤ N + j.1 ∧ (N + j.1) - N < k :=
      ⟨Nat.le_add_right N j.1, by simp only [add_tsub_cancel_left, Fin.isLt]⟩
    have hcoord := congrArg (fun q : HilbertCube ↦ (q (N + j.1) : ℝ)) h
    simpa only [g, dite_eq_left_of_eq_true (eq_true hj), add_tsub_cancel_left, Fin.eta] using
      hcoord
  let f : Set.Icc (0 : Fin k → ℝ) 1 → U := fun z ↦ ⟨g z, hg_mem z⟩
  have hf_cont : Continuous f := hg_cont.subtype_mk _
  have hf_inj : Function.Injective f := fun z₁ z₂ h ↦ hg_inj (congrArg Subtype.val h)
  have : CompactSpace (Set.Icc (0 : Fin k → ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact ⟨f, hf_cont.isClosedEmbedding hf_inj⟩

/-- No nonempty open subset $U$ of `TopologicalSpace.HilbertCube` satisfies
`HasCoveringDimLE U n` for any $n \in \mathbb{N}$. -/
theorem IsOpen.not_hasCoveringDimLE_hilbertCube {U : Set HilbertCube} (hUo : IsOpen U)
    (hUne : U.Nonempty) (n : ℕ) : ¬ HasCoveringDimLE U n := fun hdim ↦ by
  obtain ⟨f, hf⟩ := hUo.exists_isClosedEmbedding_unitCube_pi hUne (n + 1)
  exact not_hasCoveringDimLT_unitCube_pi (n + 1) (hf.hasCoveringDimLT hdim)

/-- No nonempty open subset $U$ of `TopologicalSpace.HilbertCube` has finite Lebesgue covering
dimension. -/
theorem IsOpen.not_hasFiniteCoveringDim_hilbertCube {U : Set HilbertCube} (hUo : IsOpen U)
    (hUne : U.Nonempty) : ¬ HasFiniteCoveringDim U :=
  fun ⟨n, hn⟩ ↦ hUo.not_hasCoveringDimLE_hilbertCube hUne n hn

/-- Every nonempty open subset $U$ of `TopologicalSpace.HilbertCube` has Lebesgue covering dimension
$\top$. -/
theorem IsOpen.coveringDim_eq_top_hilbertCube {U : Set HilbertCube} (hUo : IsOpen U)
    (hUne : U.Nonempty) : coveringDim U = ⊤ :=
  coveringDim_eq_top_iff.mpr (hUo.not_hasFiniteCoveringDim_hilbertCube hUne)

namespace TopologicalSpace

/-- `TopologicalSpace.HilbertCube` does not satisfy `HasCoveringDimLE HilbertCube n` for any
$n \in \mathbb{N}$. -/
theorem not_hasCoveringDimLE_hilbertCube (n : ℕ) : ¬ HasCoveringDimLE HilbertCube n :=
  fun hdim ↦ isOpen_univ.not_hasCoveringDimLE_hilbertCube Set.univ_nonempty n
    (((Homeomorph.Set.univ HilbertCube).hasCoveringDimLE n).mpr hdim)

/-- `TopologicalSpace.HilbertCube` does not have finite Lebesgue covering dimension. -/
theorem not_hasFiniteCoveringDim_hilbertCube : ¬ HasFiniteCoveringDim HilbertCube :=
  fun ⟨n, hn⟩ ↦ not_hasCoveringDimLE_hilbertCube n hn

/-- The Lebesgue covering dimension of `TopologicalSpace.HilbertCube` is $\top$. -/
@[simp]
theorem coveringDim_hilbertCube : coveringDim HilbertCube = ⊤ :=
  coveringDim_eq_top_iff.mpr not_hasFiniteCoveringDim_hilbertCube

end TopologicalSpace

end HilbertCubeOpenDimension

/-! ### 3. Infinite-dimension transfer along Hilbert cube embeddings -/

section HausdorffHilbertCubeTransfer

open TopologicalSpace

/-- Any topological space admitting closed topological embeddings of $[0, 1]^k$ for every
$k \in \mathbb{N}$ has Lebesgue covering dimension $\top$. -/
theorem coveringDim_eq_top_of_exists_isClosedEmbedding_unitCube {Y : Type*} [TopologicalSpace Y]
    (h : ∀ k : ℕ, ∃ f : Set.Icc (0 : Fin k → ℝ) 1 → Y, IsClosedEmbedding f) :
    coveringDim Y = ⊤ :=
  coveringDim_eq_top_iff.mpr fun ⟨n, hn⟩ ↦
    let ⟨_, hf⟩ := h (n + 1)
    not_hasCoveringDimLT_unitCube_pi (n + 1) (hf.hasCoveringDimLT hn)

/-- Any topological space admitting a closed topological embedding from
`TopologicalSpace.HilbertCube` has Lebesgue covering dimension $\top$. -/
theorem Topology.IsClosedEmbedding.coveringDim_eq_top_of_hilbertCube {Y : Type*}
    [TopologicalSpace Y] {f : HilbertCube → Y} (hf : IsClosedEmbedding f) :
    coveringDim Y = ⊤ :=
  eq_top_iff.mpr (coveringDim_hilbertCube ▸ hf.coveringDim_le)

/-- Any Hausdorff space admitting a topological embedding from `TopologicalSpace.HilbertCube` has
Lebesgue covering dimension $\top$. -/
theorem Topology.IsEmbedding.coveringDim_eq_top_of_hilbertCube {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {f : HilbertCube → Y} (hf : IsEmbedding f) : coveringDim Y = ⊤ :=
  hf.isClosedEmbedding_of_compact.coveringDim_eq_top_of_hilbertCube

/-- Any Hausdorff space admitting a continuous injection from `TopologicalSpace.HilbertCube` has
Lebesgue covering dimension $\top$. -/
theorem coveringDim_eq_top_of_continuous_injective_hilbertCube {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {f : HilbertCube → Y} (hfc : Continuous f) (hfi : Function.Injective f) :
    coveringDim Y = ⊤ :=
  (hfc.isClosedEmbedding hfi).coveringDim_eq_top_of_hilbertCube

/-- Every subset $U$ of a Hausdorff space $Y$ containing the range of a topological embedding of
`TopologicalSpace.HilbertCube` into $Y$ has Lebesgue covering dimension $\top$. -/
theorem coveringDim_eq_top_of_isEmbedding_hilbertCube_subset {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {U : Set Y} {f : HilbertCube → Y} (hf : IsEmbedding f)
    (hsub : Set.range f ⊆ U) : coveringDim U = ⊤ :=
  (hf.codRestrict U fun x ↦ hsub (Set.mem_range_self x)).coveringDim_eq_top_of_hilbertCube

/-- Every subset $U$ of a Hausdorff space $Y$ admitting a topological embedding
`HilbertCube → U` has Lebesgue covering dimension $\top$. -/
theorem coveringDim_subtype_eq_top_of_isEmbedding_hilbertCube {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {U : Set Y} {f : HilbertCube → U} (hf : IsEmbedding f) : coveringDim U = ⊤ :=
  hf.coveringDim_eq_top_of_hilbertCube

/-- Every open subset $U$ of a Hausdorff space $Y$ meeting the range of a topological embedding of
`TopologicalSpace.HilbertCube` into $Y$ has Lebesgue covering dimension $\top$. -/
theorem IsOpen.coveringDim_eq_top_of_inter_hilbertCube {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {U : Set Y} (hUo : IsOpen U) {f : HilbertCube → Y} (hf : IsEmbedding f)
    (hne : (U ∩ Set.range f).Nonempty) : coveringDim U = ⊤ := by
  -- Step 1: Pull `U` back to a nonempty open subset of `HilbertCube`, which has dimension `⊤`.
  obtain ⟨_, hyU, x₀, rfl⟩ := hne
  have hpre_open : IsOpen (f ⁻¹' U) := hUo.preimage hf.continuous
  have hpre_ne : (f ⁻¹' U).Nonempty := ⟨x₀, hyU⟩
  have hdim_pre : coveringDim (f ⁻¹' U) = ⊤ :=
    hpre_open.coveringDim_eq_top_hilbertCube hpre_ne
  -- Step 2: Restrict `f` to a closed embedding `f ⁻¹' U → U` and push forward dimension `⊤`.
  let g : (f ⁻¹' U) → U := fun x ↦ ⟨f x.1, x.2⟩
  have hg_cont : Continuous g := (hf.continuous.comp continuous_subtype_val).subtype_mk _
  have hg_emb : IsEmbedding g :=
    IsEmbedding.of_comp hg_cont continuous_subtype_val (hf.comp IsEmbedding.subtypeVal)
  have hrng : Set.range g = (Subtype.val : U → Y) ⁻¹' Set.range f := by
    ext ⟨y, hy⟩
    simp only [Set.mem_range, Subtype.exists, Set.mem_preimage, g]
    exact ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, congrArg Subtype.val ha⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, ha.symm ▸ hy, Subtype.ext ha⟩⟩
  have hg_closed : IsClosedEmbedding g :=
    ⟨hg_emb, hrng ▸ hf.isClosedEmbedding_of_compact.isClosed_range.preimage
      continuous_subtype_val⟩
  exact eq_top_iff.mpr (hdim_pre ▸ hg_closed.coveringDim_le)

/-- Every open subset $U$ of a Hausdorff space $Y$ containing the range of a topological embedding
of `TopologicalSpace.HilbertCube` into $Y$ has Lebesgue covering dimension $\top$. -/
theorem IsOpen.coveringDim_eq_top_of_isEmbedding_hilbertCube {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {U : Set Y} (hUo : IsOpen U) {f : HilbertCube → Y} (hf : IsEmbedding f)
    (hsub : Set.range f ⊆ U) : coveringDim U = ⊤ :=
  hUo.coveringDim_eq_top_of_inter_hilbertCube hf
    ⟨f hilbertCubeZero, hsub (Set.mem_range_self _), Set.mem_range_self _⟩

/-- Every open subset $U$ of a Hausdorff space $Y$ admitting a topological embedding
`HilbertCube → U` has Lebesgue covering dimension $\top$. -/
theorem IsOpen.coveringDim_eq_top_of_hilbertCube_embedding {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {U : Set Y} (hUo : IsOpen U) {f : HilbertCube → U} (hf : IsEmbedding f) :
    coveringDim U = ⊤ :=
  hUo.coveringDim_eq_top_of_isEmbedding_hilbertCube (IsEmbedding.subtypeVal.comp hf)
    (by rintro _ ⟨x, rfl⟩; exact (f x).2)

end HausdorffHilbertCubeTransfer

/-! ### 4. Positive and sharpness examples -/

section Witnesses

namespace TopologicalSpace

/-- Positive witness: the nonempty open half-space $\{x \in [0, 1]^{\mathbb{N}} \mid x_0 < 1 / 2\}$
in `TopologicalSpace.HilbertCube` has Lebesgue covering dimension $\top$. -/
theorem coveringDim_hilbertCube_halfOpen :
    coveringDim ({x : HilbertCube | (x 0 : ℝ) < 1 / 2} : Set HilbertCube) = ⊤ :=
  (isOpen_lt (continuous_subtype_val.comp (continuous_apply 0))
    continuous_const).coveringDim_eq_top_hilbertCube ⟨hilbertCubeZero, by norm_num⟩

/-- Sharpness witness: openness cannot be omitted from `IsOpen.coveringDim_eq_top_hilbertCube`, as
the nonempty singleton $\{0\} \subseteq [0, 1]^{\mathbb{N}}$ has covering dimension $0$. -/
theorem coveringDim_singleton_hilbertCube :
    coveringDim ({hilbertCubeZero} : Set HilbertCube) = 0 := by
  have : Nonempty ({hilbertCubeZero} : Set HilbertCube) := ⟨⟨hilbertCubeZero, rfl⟩⟩
  have : Subsingleton ({hilbertCubeZero} : Set HilbertCube) :=
    ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
  exact coveringDim_eq_zero_of_hasCoveringDimLE_zero (hasCoveringDimLE_zero_of_subsingleton _)

end TopologicalSpace

/-- Sharpness witness: finite unit cubes $[0, 1]^k$ have finite covering dimension $k \neq \top$. -/
theorem coveringDim_unitCube_pi_ne_top (k : ℕ) :
    coveringDim (Set.Icc (0 : Fin k → ℝ) 1) ≠ ⊤ :=
  coveringDim_eq_top_iff.not.mpr (not_not.mpr (hasCoveringDimLE_unitCube_pi k).hasFiniteCoveringDim)

/-- Sharpness witness: the unit interval $[0, 1]^1$ has covering dimension $1 \neq \top$. -/
theorem coveringDim_unitCube_pi_one_ne_top :
    coveringDim (Set.Icc (0 : Fin 1 → ℝ) 1) ≠ ⊤ :=
  coveringDim_unitCube_pi_ne_top 1

end Witnesses
